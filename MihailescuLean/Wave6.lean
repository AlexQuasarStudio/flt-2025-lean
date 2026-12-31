import MihailescuLean.Basic

/-!
# Wave 6: arithmetic consequences around the `gcd1` condition

This file collects elementary arithmetic facts around the quantities
`f = ord_p(r)`, `h = ord_q(r)` and the weak `gcd1` conclusion `h ∣ f`
with `f / h` odd.

It imports `MihailescuLean.Basic` for
`Mihailescu.odd_div_iff_factorization_two_eq`.
-/

namespace MihailescuWave6

open Mihailescu

/-! ## 1. For odd `p, q`, the numbers `p - 1` and `q - 1` are not coprime -/

theorem two_dvd_pred_of_odd {p : ℕ} (hp : Odd p) : 2 ∣ p - 1 := by
  obtain ⟨k, rfl⟩ := hp
  have h : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h]
  exact dvd_mul_right 2 k

theorem not_coprime_pred_of_odd {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ¬ Nat.Coprime (p - 1) (q - 1) := by
  intro hcop
  have hdiv : 2 ∣ Nat.gcd (p - 1) (q - 1) :=
    Nat.dvd_gcd (two_dvd_pred_of_odd hp) (two_dvd_pred_of_odd hq)
  rw [hcop.gcd_eq_one] at hdiv
  have hle : 2 ≤ (1 : ℕ) := Nat.le_of_dvd (by norm_num) hdiv
  omega

theorem not_coprime_pred_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    ¬ Nat.Coprime (p - 1) (q - 1) :=
  not_coprime_pred_of_odd (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2)

/-! ## 2. Coprimality of `f` and `q - 1` forces `h = 1` -/

theorem eq_one_of_coprime_pred {p q f h : ℕ} (hhf : h ∣ f) (hhq : h ∣ q - 1)
    (_hfp : f ∣ p - 1) (hcop : Nat.Coprime f (q - 1)) : h = 1 := by
  have hdiv : h ∣ Nat.gcd f (q - 1) := Nat.dvd_gcd hhf hhq
  rw [hcop.gcd_eq_one] at hdiv
  exact Nat.dvd_one.mp hdiv

/-! ## 3. The consequence of `Nat.gcd (p - 1) (q - 1) = 2` -/

theorem dvd_two_of_gcd_pred_eq_two {p q f h : ℕ} (hhf : h ∣ f) (hhq : h ∣ q - 1)
    (hfp : f ∣ p - 1) (hgcd : Nat.gcd (p - 1) (q - 1) = 2) : h ∣ 2 := by
  have hdiv : h ∣ Nat.gcd (p - 1) (q - 1) :=
    Nat.dvd_gcd (dvd_trans hhf hfp) hhq
  rwa [hgcd] at hdiv

theorem eq_one_or_eq_two_of_gcd_pred_eq_two {p q f h : ℕ} (hhf : h ∣ f)
    (hhq : h ∣ q - 1) (hfp : f ∣ p - 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) = 2) : h = 1 ∨ h = 2 := by
  have h2 : h ∣ 2 := dvd_two_of_gcd_pred_eq_two hhf hhq hfp hgcd
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos h2 (by norm_num)
  have hle : h ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  omega

theorem eq_two_of_gcd_pred_eq_two_of_ne_one {p q f h : ℕ} (hhf : h ∣ f)
    (hhq : h ∣ q - 1) (hfp : f ∣ p - 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) = 2) (h1 : h ≠ 1) : h = 2 := by
  rcases eq_one_or_eq_two_of_gcd_pred_eq_two hhf hhq hfp hgcd with rfl | h
  · exact (h1 rfl).elim
  · exact h

theorem false_of_gcd_pred_eq_two_of_ne_one_of_ne_two {p q f h : ℕ}
    (hhf : h ∣ f) (hhq : h ∣ q - 1) (hfp : f ∣ p - 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) = 2) (h1 : h ≠ 1) (h2 : h ≠ 2) : False :=
  h2 (eq_two_of_gcd_pred_eq_two_of_ne_one hhf hhq hfp hgcd h1)

/-! ## 4. Numerical witness `(p, q, r) = (5, 3, 2)` -/

theorem orderOf_two_zmod_3_eq : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m
    decide

theorem orderOf_two_zmod_5_eq : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

theorem numeric_5_3_2 :
    orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 5) = 4 ∧
      2 ∣ 4 ∧ 4 / 2 = 2 ∧ Even (4 / 2) ∧ ¬ Odd (4 / 2) := by
  rw [orderOf_two_zmod_3_eq, orderOf_two_zmod_5_eq]
  decide

/-! ### The case `r = 2` and `h = 2` -/

/-- If the multiplicative order of `2` modulo a prime `q` equals `2`,
then necessarily `q = 3`. -/
theorem eq_three_of_orderOf_two_zmod_eq_two {q : ℕ} (hq : q.Prime)
    (h : orderOf (2 : ZMod q) = 2) : q = 3 := by
  have hsq : (2 : ZMod q) ^ 2 = 1 := by
    rw [← h]
    exact pow_orderOf_eq_one (2 : ZMod q)
  have h3 : (3 : ZMod q) = 0 := by
    have hsub : (2 : ZMod q) ^ 2 - 1 = 0 := sub_eq_zero.mpr hsq
    have hcalc : (2 : ZMod q) ^ 2 - 1 = (3 : ZMod q) := by norm_num
    rwa [hcalc] at hsub
  have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
  exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hq3

theorem orderOf_two_zmod_eq_two_iff {q : ℕ} (hq : q.Prime) :
    orderOf (2 : ZMod q) = 2 ↔ q = 3 := by
  constructor
  · exact eq_three_of_orderOf_two_zmod_eq_two hq
  · rintro rfl
    exact orderOf_two_zmod_3_eq

/-! ## 5. The example `(p, q, r) = (281, 3, 2)` -/

theorem example_281_3_2 :
    Nat.Prime 281 ∧ 70 ∣ 280 ∧ 70 / 2 = 35 ∧ Odd (70 / 2) ∧
      (2 : ℕ) ^ 70 % 281 = 1 ∧ (2 : ℕ) ^ 35 % 281 = 280 := by
  norm_num

theorem orderOf_two_zmod_281_eq : orderOf (2 : ZMod 281) = 70 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (n := 70)
  · decide
  · intro p hp hp70
    have hp70' : p ∣ 2 * (5 * 7) := by simpa using hp70
    rcases hp.dvd_mul.mp hp70' with h2 | h35
    · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      rw [hp_eq]
      decide
    · rcases hp.dvd_mul.mp h35 with h5 | h7
      · have hp_eq : p = 5 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5
        rw [hp_eq]
        decide
      · have hp_eq : p = 7 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp h7
        rw [hp_eq]
        decide

theorem example_281_3_2_orders :
    orderOf (2 : ZMod 281) = 70 ∧ orderOf (2 : ZMod 3) = 2 ∧
      70 ∣ 280 ∧ 70 / 2 = 35 ∧ Odd (70 / 2) ∧
      (2 : ℕ) ^ 70 % 281 = 1 ∧ (2 : ℕ) ^ 35 % 281 = 280 := by
  rw [orderOf_two_zmod_281_eq, orderOf_two_zmod_3_eq]
  decide

/-! ## 6. Abstract parity criterion when `h ∣ 2` -/

/-- For an even non-zero `f`, `f / 2` is odd exactly when the `2`-adic
valuation of `f` is `1`. -/
theorem odd_div_two_iff_factorization_two_eq_one {f : ℕ} (hf : 2 ∣ f) (hf0 : f ≠ 0) :
    Odd (f / 2) ↔ f.factorization 2 = 1 := by
  rw [odd_div_iff_factorization_two_eq hf hf0, Nat.prime_two.factorization_self]

/-- If `f` is even and `h ∣ 2`, then `f / h` is odd exactly when `h = 2`
and the `2`-adic valuation of `f` is `1`. -/
theorem odd_div_of_dvd_two {f h : ℕ} (_hhf : h ∣ f) (hf : 2 ∣ f)
    (hh2 : h ∣ 2) (hf0 : f ≠ 0) :
    Odd (f / h) ↔ h = 2 ∧ f.factorization 2 = 1 := by
  have hcases : h = 1 ∨ h = 2 := by
    have hpos : 0 < h := Nat.pos_of_dvd_of_pos hh2 (by norm_num)
    have hle : h ≤ 2 := Nat.le_of_dvd (by norm_num) hh2
    omega
  rcases hcases with rfl | rfl
  · constructor
    · intro hodd
      have heven : Even f := even_iff_two_dvd.mpr hf
      rw [Nat.div_one] at hodd
      exact (Nat.not_odd_iff_even.mpr heven hodd).elim
    · rintro ⟨h12, -⟩
      norm_num at h12
  · simpa using odd_div_two_iff_factorization_two_eq_one hf hf0

end MihailescuWave6
