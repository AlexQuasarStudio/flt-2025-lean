import Mathlib
import MihailescuLean.Basic

/-!
# Final step, sign error in (twist), and the gap in Lemma `gcd1`

This file collects formal statements about the preprint arXiv:2509.18275v1:

* `final_contradiction`: the arithmetic end (Corollary `thm`) — if `q` is an
  odd prime, `K'` is even, and every prime divisor of `K'` is `1 mod q`
  (the asserted conclusion of Lemma `gcd1`), then a contradiction follows
  by applying the latter to the prime `r = 2`;
* `first_order_expansion`: the general first-order expansion in `λ = 1 - ζ`,
  showing that with the exponent `x/(x+y)` from (twist) the linear coefficient
  is `-2x (mod p)`, and not `0 (mod p)` in general;
* `twist_sign_error`: an explicit counterexample (`p = 5`, `x = y = 1`) to the
  claim `ζ^{x/(x+y)} α = (x + y)(1 + O(λ²))` of (twist) of the preprint;
* `twist_corrected`: with the opposite exponent `-x/(x+y)` the linear
  coefficient vanishes in the same example (the sign typo fix);
* `split_inference_counterexample`: a toy counterexample showing that the
  group-theoretic step of Lemma `gcd1` (`D_r ∩ H' = {1}` ⇒ `r` splits
  completely in `K'`) is invalid.
-/

namespace Mihailescu

open Polynomial

/-- Corollary `thm` of the preprint, reduced to its arithmetic core:
if `q` is an odd prime, `K'` is even, and every prime divisor of `K'`
satisfies `r ≡ 1 (mod q)` (the conclusion claimed in Lemma `gcd1`), then
testing `r = 2` gives a contradiction. -/
theorem final_contradiction (q K' : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : 2 ∣ K') (hsplit : ∀ r : ℕ, r.Prime → r ∣ K' → r % q = 1) : False := by
  have h2 : 2 % q = 1 := hsplit 2 Nat.prime_two heven
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  rw [Nat.mod_eq_of_lt (by omega : 2 < q)] at h2
  omega

/-- General first-order expansion in `λ` modulo `λ²`:

`(1 - L)^n * (A - x L) = A - (n A + x) L + L² Q`.

In the preprint `L = λ = 1 - ζ`, `A = x + y`, `α = y + ζ x = A - x λ`, and
`n` is a lift of the residue `x/(x+y) (mod p)`.  Thus the linear coefficient
is `-(n A + x) ≡ -(x + x) = -2x (mod p)`. -/
lemma first_order_expansion (R : Type*) [CommRing R] (L A x : R) (n : ℕ) :
    ∃ Q : R, (1 - L) ^ n * (A - x * L) = A - ((n : R) * A + x) * L + L ^ 2 * Q := by
  induction n with
  | zero => exact ⟨0, by ring⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Q + (n : R) * A + x - L * Q, ?_⟩
    calc (1 - L) ^ (n + 1) * (A - x * L)
        = (1 - L) * ((1 - L) ^ n * (A - x * L)) := by rw [pow_succ']; ring
      _ = (1 - L) * (A - ((n : R) * A + x) * L + L ^ 2 * Q) := by rw [hQ]
      _ = A - (((n + 1 : ℕ) : R) * A + x) * L
            + L ^ 2 * (Q + (n : R) * A + x - L * Q) := by
          push_cast; ring

/-- Explicit counterexample to the claim (twist) of the preprint:
for `p = 5`, `x = y = 1`, `λ = 1 - ζ`, `α = y + ζ x = 2 - λ`, and
`x/(x + y) ≡ 3 (mod 5)`, so
`ζ^3 α = (1 - λ)^3 (2 - λ) = 2 - 7 λ + 9 λ² - 5 λ³ + λ⁴`,
whose linear coefficient `-7` is not `0 (mod 5)`; therefore
`ζ^3 α ≠ 2 (mod λ²)`, contradicting `ζ^{x/(x+y)} α = (x+y)(1 + O(λ²))`. -/
theorem twist_sign_error :
    let f : Polynomial ℤ := (1 - X) ^ 3 * (2 - X)
    f.coeff 1 = -7 ∧ ((-7 : ℤ) % 5) ≠ 0 := by
  have hf : (1 - X : Polynomial ℤ) ^ 3 * (2 - X) =
      2 - 7 * X + 9 * X ^ 2 - 5 * X ^ 3 + X ^ 4 := by ring
  constructor
  · rw [hf]
    simp
  · decide

/-- With the opposite sign — exponent `-x/(x+y) ≡ 2 (mod 5)` for `p = 5`,
`x = y = 1` — the linear coefficient is `-5`, which is `0 (mod 5)`:
`(1 - λ)^2 (2 - λ) = 2 - 5 λ + 4 λ² - λ³`.  This is the sign typo fix for
(twist): the correct identity is `ζ^{-x/(x+y)} α = (x+y)(1 + O(λ²))`. -/
theorem twist_corrected :
    let f : Polynomial ℤ := (1 - X) ^ 2 * (2 - X)
    f.coeff 1 = -5 ∧ (5 : ℤ) ∣ f.coeff 1 := by
  have hf : (1 - X : Polynomial ℤ) ^ 2 * (2 - X) = 2 - 5 * X + 4 * X ^ 2 - X ^ 3 := by
    ring
  constructor
  · rw [hf]
    simp
  · refine ⟨-1, ?_⟩
    rw [hf]
    simp

/-- Toy counterexample to the group-theoretic inference in the proof of Lemma
`gcd1` of the preprint.

There `D_P ≤ G' × H'` is the decomposition group of a prime `P` above
`R | w'`, and the congruence `β ≡ ξ^a σ(β) (mod P)` (`a ≠ 0`) gives
`D_P ∩ H' = {1}`.  The preprint concludes from this that `P`'s prime `r`
splits completely in `K'`, i.e. that the `H'`-component `h` of a generator
`(g,h)` of `D_P` is trivial.  This does not follow: `D_P ∩ H' = {1}` only
says that the order of `h` divides the order of `g`.

Counterexample: `G' = ZMod 4`, `H' = ZMod 6`, `D = ⟨(1,3)⟩`:
`D ∩ ({0} × H') = {0}`, while the projection of `D` onto `H'` is
`⟨3⟩ = {0,3} ≠ 0` (order of `h = 3` is `2`, order of `g = 1` is `4`). -/
theorem split_inference_counterexample :
    (∀ k : Fin 4, ((k : ℕ) : ZMod 4) = 0 → (3 * (k : ℕ) : ZMod 6) = 0) ∧
      (∃ k : Fin 4, (3 * (k : ℕ) : ZMod 6) ≠ 0) := by
  decide

/-- Numeric counterexample to the group-theoretic inference in Lemma `gcd1`:
`p = 7`, `q = 13`, `r = 107`.  Since `107 = 2 (mod 7)` has order `3` mod `7`
and `107 = 3 (mod 13)` has order `3` mod `13`, we have
`ord_13(107) = 3 | 3 = ord_7(107)`, so `D_P ∩ H' = {1}` holds; but
`107 ≠ 1 (mod 13)`, so `r` does not split completely in `K'`. -/
theorem split_inference_numeric_counterexample :
    (2 : ℕ) ^ 3 % 7 = 1 ∧ (2 : ℕ) ^ 1 % 7 ≠ 1 ∧ (2 : ℕ) ^ 2 % 7 ≠ 1 ∧
    (3 : ℕ) ^ 3 % 13 = 1 ∧ (3 : ℕ) ^ 1 % 13 ≠ 1 ∧ (3 : ℕ) ^ 2 % 13 ≠ 1 ∧
    (107 : ℕ) % 7 = 2 ∧ (107 : ℕ) % 13 = 3 ∧ (107 : ℕ) % 13 ≠ 1 := by
  decide

/-- For `p = 5`, the module `J_1` consists of a single element `Norm`:
writing `θ = n_1 σ_1^{-1} + n_2 σ_2^{-1} + n_3 σ_3^{-1} + n_4 σ_4^{-1}`,
the conditions `θ ∈ I_0^+` with relative weight `2` give `n_1 + n_4 = 2` and
`n_2 + n_3 = 2`, and `φ(θ) = n_1 + 3 n_2 + 2 n_3 + 4 n_4 ≡ 0 (mod 5)` forces
`n_1 = n_2 = n_3 = n_4 = 1`.  This is the combinatorial part of the
`p = 5` counterexample to Remark `e1`. -/
theorem j1_p5_unique (n1 n2 n3 n4 : ℕ)
    (h14 : n1 + n4 = 2) (h23 : n2 + n3 = 2)
    (hphi : (n1 + 3 * n2 + 2 * n3 + 4 * n4) % 5 = 0) :
    n1 = 1 ∧ n2 = 1 ∧ n3 = 1 ∧ n4 = 1 := by
  omega

/-- For `p = 5`, the module `J_2` has exactly five elements: writing
`θ = n_1 σ_1^{-1} + ... + n_4 σ_4^{-1}`, the conditions
`n_c + n_{5-c} = 4` and `φ(θ) = n_1 + 3 n_2 + 2 n_3 + 4 n_4 ≡ 0 (mod 5)`
leave the five tuples listed below (including `2·Norm = (2,2,2,2)`).
This is the combinatorial part of the `p = 5` fix of Remark e1 via `J_2`. -/
theorem j2_p5_enumeration (n1 n2 n3 n4 : ℕ)
    (h1 : n1 ≤ 4) (h2 : n2 ≤ 4) (h3 : n3 ≤ 4) (h4 : n4 ≤ 4)
    (h14 : n1 + n4 = 4) (h23 : n2 + n3 = 4)
    (hphi : (n1 + 3 * n2 + 2 * n3 + 4 * n4) % 5 = 0) :
    (n1 = 0 ∧ n2 = 1 ∧ n3 = 3 ∧ n4 = 4) ∨
    (n1 = 1 ∧ n2 = 4 ∧ n3 = 0 ∧ n4 = 3) ∨
    (n1 = 2 ∧ n2 = 2 ∧ n3 = 2 ∧ n4 = 2) ∨
    (n1 = 3 ∧ n2 = 0 ∧ n3 = 4 ∧ n4 = 1) ∨
    (n1 = 4 ∧ n2 = 3 ∧ n3 = 1 ∧ n4 = 0) := by
  interval_cases n1 <;> interval_cases n2 <;> omega

/-- The test vector `t = (0,1,3,4) ∈ J_2` for `p = 5`: its Fermat quotient
vanishes, while `χ_3(t) = 2 ≠ 0 (mod 5)`; this is the vector that replaces
`J_1 = {Norm}` in the `p = 5` case of the Lemma 6 fix. -/
theorem j2_p5_test_t0134 :
    ((0 : ℕ) + 3 * 1 + 2 * 3 + 4 * 4) % 5 = 0 ∧
      ((0 : ℕ) + 1 * 2 + 3 * 3 + 4 * 4) % 5 = 2 := by
  decide

/-- The explicit coefficient vector from the first wave for `p = 11`
(`n_1 = n_2 = n_3 = 2`, all other coefficients zero) does not have constant
relative weight `2`: at `c = 4` we have `n_4 + n_7 = 0 ≠ 2`. Thus it is not
an element of `J_1` for `p = 11` (the correct construction uses
`ψ_1 + σ_b ψ_2`). -/
theorem old_construction_p11_not_in_J1 :
    (let n : ℕ → ℕ := fun c => if c = 1 ∨ c = 2 ∨ c = 3 then 2 else 0
     n 4 + n 7 ≠ 2) := by
  decide

/-- Numeric obstruction to a weak repair of `gcd1`.

The weak conclusion that survives the proof of Lemma `gcd1` is
`ord_q(r) ∣ ord_p(r)` for `r | K'`.  This does not contradict the
requirement `r ≡ 1 (mod q)` that Corollary `thm` needs:
for `p = 5`, `q = 3`, `r = 2`, `ord_3(2) = 2` divides `ord_5(2) = 4`,
yet `2 % 3 ≠ 1`.  So the weak conclusion, even taken for the prime
`r = 2` that closes the argument, leaves `p = 5`, `q = 3` undecided
(and in fact no `q` is forbidden for `p = 5` among primes `< 100`). -/
theorem weak_gcd1_not_enough :
    (2 : ℕ) ^ 2 % 3 = 1 ∧ (2 : ℕ) ^ 1 % 3 ≠ 1 ∧
    (2 : ℕ) ^ 4 % 5 = 1 ∧ (2 : ℕ) ^ 2 % 5 ≠ 1 ∧ (2 : ℕ) ^ 1 % 5 ≠ 1 ∧
    2 ∣ 4 ∧ (2 : ℕ) % 3 ≠ 1 := by
  decide

/-- The parity input of Corollary `thm`: for coprime non-zero natural `x, y`
and an odd `q`, the `q`-free part
`K' = x' * y' * (x+y)'` (with `v' = v / q^(v_q(v))`) is even. -/
lemma two_dvd_K' (q x y : ℕ) (hq : Odd q) (hx : x ≠ 0) (hy : y ≠ 0) :
    2 ∣ (x / q ^ x.factorization q) * (y / q ^ y.factorization q) *
        ((x + y) / q ^ (x + y).factorization q) := by
  by_cases hx2 : 2 ∣ x
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (two_dvd_div_prime_pow hq hx2) _) _
  · by_cases hy2 : 2 ∣ y
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (two_dvd_div_prime_pow hq hy2) _) _
    · have hxmod : x % 2 ≠ 0 := fun h => hx2 (Nat.dvd_of_mod_eq_zero h)
      have hymod : y % 2 ≠ 0 := fun h => hy2 (Nat.dvd_of_mod_eq_zero h)
      have hxy2 : 2 ∣ x + y := Nat.dvd_of_mod_eq_zero (by omega)
      exact dvd_mul_of_dvd_right (two_dvd_div_prime_pow hq hxy2) _

/-- Counterexample to the primitive version `G_prim` of Lemma G at `p = 5`:
take `t = (0,1,3,4) ∈ J_2` and `θ = (2 − σ₂)t + 5·Norm·2·4`.
The coefficient vector of `(2 − σ₂)t` is `(−1, −2, 6, 5)` (indexed by
`c = 1, 2, 3, 4`), so `θ = (39, 38, 46, 45)`, which is positive and satisfies
`φ(θ) = 0` and `χ₃(θ) = 3 ≠ 0 (mod 5)`.  Hence `θ ∈ J_K` with
`K = 2(1 + 5·4) = 42` and the class of `θ` in `I/(5, Norm)I` is nonzero
(primitive).  Yet in any hypothetical solution with an even
`w ∈ {x, y, x+y}`, one has `2 ∣ w'`, and for `ℜ ∣ 2` the Frobenius `σ₂` gives
`β(θ) = β(t)^{2−σ₂} ≡ 1 (mod ℜ)`, hence `ℜ ∣ D(θ)` and `D(θ) ≠ 1`.
Thus the unrestricted `G_prim` is false. -/
theorem gprim_counterexample_p5 :
    ((2 : ℤ) * 0 - 1 + 40 = 39) ∧ ((2 : ℤ) * 1 - 4 + 40 = 38) ∧
    ((2 : ℤ) * 3 - 0 + 40 = 46) ∧ ((2 : ℤ) * 4 - 3 + 40 = 45) ∧
    (39 + 3 * 38 + 2 * 46 + 4 * 45) % 5 = 0 ∧
    (39 * 1 + 38 * 2 + 46 * 3 + 45 * 4) % 5 = 3 := by
  decide

/-- Simpler witness at `p = 7, k = 1`: the vector `t = (0,0,2,0,2,2)` is
positive, has weight `6 = (p-1)·k` (so relative weight `2`), satisfies
`φ(t) = 0` and `χ₃(t) = 1 ≠ 0 (mod 7)`, hence is primitive and lies in `J_1`.
The nonzero coefficients sit on the orbit `{3,6,5}` of multiplication by `2`,
so `σ₂ t = t` and `t = (2 − σ₂)t`.  Therefore `β(t) = β(t)²/σ₂(β(t)) ≡ 1`
modulo every `ℜ | 2` (Frobenius `x ↦ x²`), so `2 ∣ D(t)`.  This refutes
`G_prim` already at `k = 1 ≤ (p−1)/2`. -/
theorem p7_J1_witness :
    (0 * 1 + 0 * 4 + 2 * 5 + 0 * 2 + 2 * 3 + 2 * 6) % 7 = 0 ∧
    (0 * 1 + 0 * 1 + 2 * 6 + 0 * 1 + 2 * 6 + 2 * 6) % 7 = 1 ∧
    (2 * 3) % 7 = 6 ∧ (2 * 6) % 7 = 5 ∧ (2 * 5) % 7 = 3 := by
  decide

end Mihailescu
