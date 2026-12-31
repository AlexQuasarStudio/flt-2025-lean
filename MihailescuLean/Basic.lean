import Mathlib

/-!
# Elementary formalization around Mihăilescu, arXiv:2509.18275 (2025)

This file formalizes elementary statements from the preprint «The strong
Fermat–Catalan equation» (Preda Mihăilescu, arXiv:2509.18275v1, 22 Sep 2025).

Contents:

* definitions of the Fermat–Catalan equation (fct) and of the strong
  Fermat–Catalan equation (sfct) of the preprint;
* `add_dvd_pow_add_pow_of_odd`: for odd `n`, `x + y ∣ x^n + y^n`;
* `euler_gcd`: the classical Euler lemma (Fact `euler` of the preprint) in the
  integer form needed there: for an odd prime `p` and coprime `x y`,
  every common divisor of `(x^p+y^p)/(x+y)` and `x+y` divides `p`;
* `two_dvd_div_prime_pow`: the parity lemma used in the last line of the
  preprint: for an odd prime `q` and an even `v`, the `q`-free part
  `v / q^(v_q(v))` is still even.
-/

namespace Mihailescu

/-- The Fermat–Catalan equation `x^p + y^p = z^q` (with non-zero variables). -/
def FermatCatalan (x y z : ℤ) (p q : ℕ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ p + y ^ p = z ^ q

/-- The strong Fermat–Catalan equation (sfct):
`(x^p + y^p)/(x + y) = p^e z^q`, with non-zero `x, y, z` and `x + y ≠ 0`. -/
def StrongFermatCatalan (x y z : ℤ) (p q e : ℕ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y ≠ 0 ∧
    (x ^ p + y ^ p) / (x + y) = (p : ℤ) ^ e * z ^ q

/-- For odd `n`: `x + y` divides `x^n + y^n`. -/
lemma add_dvd_pow_add_pow_of_odd {x y : ℤ} {n : ℕ} (hn : Odd n) :
    (x + y) ∣ x ^ n + y ^ n := by
  have h := sub_dvd_pow_sub_pow x (-y) n
  rw [sub_neg_eq_add] at h
  rw [hn.neg_pow y] at h
  simpa [sub_eq_add_neg] using h

/-- Fact `euler` of the preprint, integer case.

Let `p` be an odd prime, `x, y` coprime integers with `x + y ≠ 0`, and
`S = (x^p + y^p)/(x + y)`. Then `S * (x + y) = x^p + y^p`, and every common
divisor `d` of `S` and `x + y` divides `p`. -/
theorem euler_gcd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ)
    (hxy : IsCoprime x y) (hm : x + y ≠ 0) :
    (x ^ p + y ^ p) / (x + y) * (x + y) = x ^ p + y ^ p ∧
      ∀ d : ℤ, d ∣ (x ^ p + y ^ p) / (x + y) → d ∣ x + y → d ∣ (p : ℤ) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hmdvd : (x + y) ∣ x ^ p + y ^ p := add_dvd_pow_add_pow_of_odd hpodd
  have hSm : (x ^ p + y ^ p) / (x + y) * (x + y) = x ^ p + y ^ p :=
    Int.ediv_mul_cancel hmdvd
  refine ⟨hSm, ?_⟩
  intro d hdS hdm
  -- The cofactor as the geometric sum
  --   T = ∑ i < p, x^i * (-y)^(p-1-i),  so  T * (x - (-y)) = x^p - (-y)^p.
  set T : ℤ := ∑ i ∈ Finset.range p, x ^ i * (-y) ^ (p - 1 - i) with hT
  have hTm : T * (x - (-y)) = x ^ p - (-y) ^ p := geom_sum₂_mul x (-y) p
  have hTm' : T * (x + y) = x ^ p + y ^ p := by
    rw [sub_neg_eq_add] at hTm
    rw [hpodd.neg_pow y] at hTm
    simpa [sub_eq_add_neg] using hTm
  -- Since x + y ≠ 0, S = T.
  have hST : (x ^ p + y ^ p) / (x + y) = T := by
    apply mul_right_cancel₀ hm
    rw [hSm, hTm']
  -- T ≡ p * x^(p-1) (mod x + y).
  have hTmod : (x + y) ∣ T - (p : ℤ) * x ^ (p - 1) := by
    have hxsum :
        ∑ i ∈ Finset.range p, x ^ i * x ^ (p - 1 - i) = (p : ℤ) * x ^ (p - 1) := by
      calc ∑ i ∈ Finset.range p, x ^ i * x ^ (p - 1 - i)
          = ∑ _i ∈ Finset.range p, x ^ (p - 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← pow_add]
            congr 1
            have := Finset.mem_range.mp hi
            omega
        _ = (p : ℤ) * x ^ (p - 1) := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdiff :
        T - (p : ℤ) * x ^ (p - 1) =
          ∑ i ∈ Finset.range p,
            x ^ i * ((-y) ^ (p - 1 - i) - x ^ (p - 1 - i)) := by
      rw [← hxsum, hT, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdiff]
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_right
    have h1 : (-y - x) ∣ (-y) ^ (p - 1 - i) - x ^ (p - 1 - i) :=
      sub_dvd_pow_sub_pow (-y) x _
    have h2 : -y - x = -(x + y) := by ring
    rw [h2] at h1
    exact neg_dvd.mp h1
  -- Hence d divides p * x^(p-1).
  have hdT : d ∣ T := by
    rw [← hST]
    exact hdS
  have hdpx : d ∣ (p : ℤ) * x ^ (p - 1) := by
    have hsub := dvd_sub hdT (hdm.trans hTmod)
    have heq : T - (T - (p : ℤ) * x ^ (p - 1)) = (p : ℤ) * x ^ (p - 1) := by ring
    rwa [heq] at hsub
  -- d is coprime to x:
  -- from a*x + b*y = 1, y = (x+y) - x, (x+y) = d*k, get (b*k)*d + (a-b)*x = 1.
  have hcop : IsCoprime d x := by
    obtain ⟨a, b, hab⟩ := hxy
    obtain ⟨k, hk⟩ := hdm
    refine ⟨b * k, a - b, ?_⟩
    have h1 : (b * k) * d + (a - b) * x = a * x + b * y := by
      have hy : y = d * k - x := by linarith [hk]
      rw [hy]
      ring
    rw [h1, hab]
  have hcopx : IsCoprime d (x ^ (p - 1)) := hcop.pow_right
  exact hcopx.dvd_of_dvd_mul_left (by rwa [mul_comm] at hdpx)

/-- A general parity lemma: an odd divisor of an even number divides its half. -/
lemma odd_dvd_half {d v : ℕ} (hd : Odd d) (hdiv : d ∣ v) (h2 : 2 ∣ v) :
    2 ∣ v / d := by
  obtain ⟨m, rfl⟩ := hdiv
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd
  have hm : 2 ∣ m := hcop.dvd_of_dvd_mul_left h2
  rwa [Nat.mul_div_cancel_left m hd.pos]

/-- Parity lemma used in the last line of the preprint: if `q` is odd and `v`
is even, then the `q`-free part `v / q^(v_q(v))` is still even. -/
lemma two_dvd_div_prime_pow {q v : ℕ} (hq : Odd q) (h2 : 2 ∣ v) :
    2 ∣ v / q ^ v.factorization q :=
  odd_dvd_half (hq.pow) (Nat.ordProj_dvd v q) h2

/-- For `h ∣ f` and `f ≠ 0`: the quotient `f / h` is odd exactly when the
2-adic valuations of `f` and `h` agree.  This is the parity form of the
`gcd1` condition `f / h` odd (`f = ord_p(r)`, `h = ord_q(r)`). -/
theorem odd_div_iff_factorization_two_eq {f h : ℕ} (hh : h ∣ f) (hf : f ≠ 0) :
    Odd (f / h) ↔ f.factorization 2 = h.factorization 2 := by
  obtain ⟨m, rfl⟩ := hh
  have hm0 : m ≠ 0 := by
    intro hm
    apply hf
    simp [hm]
  have hh0 : h ≠ 0 := by
    intro h0
    apply hf
    simp [h0]
  have hdiv : h * m / h = m := by
    rw [Nat.mul_div_right _ (Nat.zero_lt_of_ne_zero hh0)]
  have hfac : (h * m).factorization 2 = h.factorization 2 + m.factorization 2 := by
    rw [Nat.factorization_mul hh0 hm0]
    rfl
  have hzero : m.factorization 2 = 0 ↔ Odd m := by
    have hf0 : m.factorization 2 = 0 ↔ ¬ 2 ∣ m := by
      rw [Nat.factorization_eq_zero_iff]
      simp [Nat.prime_two, hm0]
    rw [hf0, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  rw [hdiv, hfac, add_eq_left, hzero]

/-- Consequence: if `f` is even, `h ∣ f`, and `f / h` is odd, then `h` is even. -/
theorem even_of_even_of_odd_div {f h : ℕ} (hh : h ∣ f) (hf : Even f)
    (hodd : Odd (f / h)) : Even h := by
  by_contra hhe
  have hho : Odd h := Nat.not_even_iff_odd.mp hhe
  have hfo : Odd f := by
    rw [← Nat.div_mul_cancel hh]
    exact hodd.mul hho
  exact (Nat.not_even_iff_odd.mpr hfo) hf

end Mihailescu
