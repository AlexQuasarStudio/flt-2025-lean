import Mathlib

/-!
# Натуральные версии лемм Эйлера и LTE для `x^p + y^p`

Файл содержит:

* `odd_add_dvd_pow_add_pow_nat` — для нечётного `n` число `x + y` делит `x^n + y^n`
  в натуральных числах;
* `euler_gcd_nat` — натуральная версия леммы Эйлера: для нечётного простого `p`
  и взаимно простых `x, y` любой общий делитель `S = (x^p + y^p)/(x + y)`
  и `x + y` делит `p`;
* `valuation_one_of_dvd_add` — если дополнительно `p ∣ x + y`, то
  `p ∣ S` и `p^2 ∤ S`.
-/

namespace Mihailescu

open Finset

/-- Если `x` и `y` взаимно просты, то `x + y > 0`. -/
private lemma add_pos_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) : 0 < x + y := by
  rcases x with _ | x
  · have hy : y = 1 := by simpa [Nat.Coprime] using hxy
    omega
  · omega

/-- Тождество для знакопеременной геометрической суммы:
`(∑ i < p, X^i (-Y)^(p-1-i)) * (X + Y) = X^p + Y^p` при нечётном `p`. -/
private lemma geom_sum_neg_mul {p : ℕ} (hpodd : Odd p) (X Y : ℤ) :
    (∑ i ∈ Finset.range p, X ^ i * (-Y) ^ (p - 1 - i)) * (X + Y) = X ^ p + Y ^ p := by
  have h := geom_sum₂_mul X (-Y) p
  rw [show X - (-Y) = X + Y by ring, hpodd.neg_pow Y, sub_neg_eq_add] at h
  exact h

/-- Приведение натуральной дроби `(x^p + y^p)/(x+y)` к целочисленной
геометрической сумме. -/
private lemma div_cofactor_cast_eq {p : ℕ} (hpodd : Odd p) {x y : ℕ}
    (hxy : Nat.Coprime x y) :
    (((x ^ p + y ^ p) / (x + y) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i) := by
  have hsumpos : 0 < x + y := add_pos_of_coprime hxy
  have hMdvd : (x + y) ∣ x ^ p + y ^ p := hpodd.nat_add_dvd_pow_add_pow x y
  apply mul_right_cancel₀
    (show (x : ℤ) + (y : ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hsumpos))
  rw [geom_sum_neg_mul (p := p) hpodd (x : ℤ) (y : ℤ)]
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel hMdvd)
  push_cast at h
  exact h

/-- Для нечётного `n`: `x + y ∣ x^n + y^n` в натуральных числах. -/
theorem odd_add_dvd_pow_add_pow_nat {x y n : ℕ} (hn : Odd n) :
    (x + y) ∣ x ^ n + y ^ n :=
  hn.nat_add_dvd_pow_add_pow x y

/-- Натуральная версия леммы Эйлера. -/
theorem euler_gcd_nat (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℕ)
    (hxy : Nat.Coprime x y) :
    let S := (x ^ p + y ^ p) / (x + y)
    S * (x + y) = x ^ p + y ^ p ∧
      ∀ d : ℕ, d ∣ S → d ∣ x + y → d ∣ p := by
  dsimp only
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hMdvd : (x + y) ∣ x ^ p + y ^ p := hpodd.nat_add_dvd_pow_add_pow x y
  refine ⟨Nat.div_mul_cancel hMdvd, ?_⟩
  intro d hdS hdm
  -- Переходим в целые числа и отождествляем дробь с геометрической суммой.
  have hSU : (((x ^ p + y ^ p) / (x + y) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i) :=
    div_cofactor_cast_eq hpodd hxy
  have hdU : (d : ℤ) ∣
      ∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i) := by
    rw [← hSU]
    exact_mod_cast hdS
  have hdmZ : (d : ℤ) ∣ (x : ℤ) + (y : ℤ) := by exact_mod_cast hdm
  have hdsub : (d : ℤ) ∣ (x : ℤ) - (-(y : ℤ)) := by
    simpa [sub_neg_eq_add] using hdmZ
  -- Из сравнения геометрической суммы с `p * x^(p-1)` по модулю `x + y`.
  have hdpx : (d : ℤ) ∣ (p : ℤ) * (x : ℤ) ^ (p - 1) :=
    (dvd_geom_sum₂_iff_of_dvd_sub' (x := (x : ℤ)) (y := -(y : ℤ))
      (p := (d : ℤ)) (n := p) hdsub).mp hdU
  -- `d` взаимно просто с `x`.
  have hcopXY : IsCoprime (x : ℤ) (y : ℤ) := Nat.isCoprime_iff_coprime.mpr hxy
  have hcopDX : IsCoprime (d : ℤ) (x : ℤ) := by
    obtain ⟨a, b, hab⟩ := hcopXY
    obtain ⟨k, hk⟩ := hdmZ
    refine ⟨b * k, a - b, ?_⟩
    have hy : (y : ℤ) = (d : ℤ) * k - (x : ℤ) := by linarith
    calc
      (b * k) * (d : ℤ) + (a - b) * (x : ℤ) = a * (x : ℤ) + b * (y : ℤ) := by
        rw [hy]; ring
      _ = 1 := hab
  have hcopXpow : IsCoprime (d : ℤ) ((x : ℤ) ^ (p - 1)) := hcopDX.pow_right
  have hdvdPZ : (d : ℤ) ∣ (p : ℤ) :=
    hcopXpow.dvd_of_dvd_mul_left (by rwa [mul_comm] at hdpx)
  exact Int.natCast_dvd_natCast.mp hdvdPZ

/-- Оценка `p`-адического показателя: если `p ∣ x + y`, то `p` делит
`(x^p + y^p)/(x + y)`, но `p^2` его уже не делит. -/
theorem valuation_one_of_dvd_add (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) {x y : ℕ}
    (hxy : Nat.Coprime x y) (h : p ∣ x + y) :
    p ∣ (x ^ p + y ^ p) / (x + y) ∧
      ¬ p ^ 2 ∣ (x ^ p + y ^ p) / (x + y) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  -- `p` не делит ни `x`, ни `y`.
  have hpx : ¬ p ∣ x := by
    intro hx
    have hpy : p ∣ y := (Nat.dvd_add_right hx).mp h
    have hpgcd : p ∣ Nat.gcd x y := Nat.dvd_gcd hx hpy
    rw [hxy] at hpgcd
    exact hp.not_dvd_one hpgcd
  have hpy : ¬ p ∣ y := by
    intro hy
    have hpx' : p ∣ x := (Nat.dvd_add_left hy).mp h
    have hpgcd : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx' hy
    rw [hxy] at hpgcd
    exact hp.not_dvd_one hpgcd
  -- Целочисленные условия для леммы о кратности.
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hxyZ : (p : ℤ) ∣ (x : ℤ) - (-(y : ℤ)) := by
    have hZ : (p : ℤ) ∣ (x : ℤ) + (y : ℤ) := by exact_mod_cast h
    simpa [sub_neg_eq_add] using hZ
  have hxZ : ¬ (p : ℤ) ∣ (x : ℤ) := by
    intro hc
    exact hpx (Int.natCast_dvd_natCast.mp hc)
  -- Кратность `p` в знакопеременной геометрической сумме равна 1.
  have hem : emultiplicity (p : ℤ)
      (∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i)) = 1 :=
    emultiplicity_geom_sum₂_eq_one (p := p) (x := (x : ℤ)) (y := -(y : ℤ))
      hpInt hpodd hxyZ hxZ
  obtain ⟨hU, hU2⟩ := (emultiplicity_eq_coe.mp hem :
    (p : ℤ) ^ 1 ∣
        (∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i)) ∧
      ¬ (p : ℤ) ^ (1 + 1) ∣
        (∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i)))
  have hU' : (p : ℤ) ∣
      ∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i) := by
    simpa using hU
  have hU2' : ¬ (p : ℤ) ^ 2 ∣
      ∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i) := by
    simpa using hU2
  have hSU : (((x ^ p + y ^ p) / (x + y) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range p, (x : ℤ) ^ i * (-(y : ℤ)) ^ (p - 1 - i) :=
    div_cofactor_cast_eq hpodd hxy
  constructor
  · have hS' : (p : ℤ) ∣ (((x ^ p + y ^ p) / (x + y) : ℕ) : ℤ) := by
      rw [hSU]
      exact hU'
    exact Int.natCast_dvd_natCast.mp hS'
  · intro hsq
    have hsqZ : (p : ℤ) ^ 2 ∣ (((x ^ p + y ^ p) / (x + y) : ℕ) : ℤ) := by
      exact_mod_cast hsq
    rw [hSU] at hsqZ
    exact hU2' hsqZ

end Mihailescu
