import Mathlib

/-!
# Companion paper arXiv:2108.08572v4: elementary lemmas and counterexamples

This file collects elementary formal statements around the second paper
(B. Bartolomé, P. Mihăilescu, «Beyond and slightly aside of the Fermat desert»,
arXiv:2108.08572v4), its Lemma 6 (`gcd1` analogue), and the defects found there:

* `final_contradiction_pm`: the arithmetic end — if every prime divisor `r` of
  `K'` satisfies `r ≡ ±1 (mod p)` (Lemma 6 / Proposition `pmain`) and `2 ∣ K'`,
  then `p ≤ 3`;
* `orderOf_h_dvd_orderOf_g`: for a cyclic group `D = ⟨(g,h)⟩ ≤ G × H`,
  `D ∩ ({1} × H) = {1}` (written as `g^k = 1 → h^k = 1`) yields only
  `orderOf h ∣ orderOf g`, not `h = 1` (needed for complete splitting);
* `companion_sign_obstruction`: the exponent `ϖ(ν) + ν` from the proof of
  Lemma 6 gives `2aν ≢ 0 (mod p)` for `a, ν ≠ 0`, `p ≠ 2`; the corrected
  combination is `ϖ(ν) − ν` (as in Remark e1, `σ − ϖ(σ)`);
* `coset_no_generator`: in `ZMod 16` (`p = 17`), the subgroup `D = ⟨2⟩`
  contains `ȷ = 8` (unique element of order 2) but no generator of the group
  (element of additive order 16); so when `ȷ ∈ D`, the coset `ȷD = D` contains
  no generator and Remark e1 (proved for a fixed generator) does not apply.
-/

namespace Mihailescu

/-- Arithmetic end of Corollary `thm` of 2108.08572: if `p > 3` is prime,
`K'` is even, and every prime divisor `r` of `K'` satisfies `r ≡ ±1 (mod p)`
(the conclusion of Lemma 6 / Proposition `pmain`), then a contradiction. -/
theorem final_contradiction_pm (p K' : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (heven : 2 ∣ K')
    (hsplit : ∀ r : ℕ, r.Prime → r ∣ K' → r % p = 1 ∨ r % p = p - 1) : False := by
  have h2 := hsplit 2 Nat.prime_two heven
  rw [Nat.mod_eq_of_lt (by omega : 2 < p)] at h2
  omega

/-- For `D = ⟨(g,h)⟩ ≤ G × H`, the condition `D ∩ ({1} × H) = {1}`
(expressed as `g^k = 1 → h^k = 1`) gives only `orderOf h ∣ orderOf g`.
It does not give `h = 1`: see `Mihailescu.split_inference_counterexample`. -/
theorem orderOf_h_dvd_orderOf_g {G H : Type*} [Group G] [Group H]
    (g : G) (h : H) (hD : ∀ k : ℕ, g ^ k = 1 → h ^ k = 1) :
    orderOf h ∣ orderOf g := by
  have hg : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  exact orderOf_dvd_of_pow_eq_one (hD (orderOf g) hg)

/-- Converse to `orderOf_h_dvd_orderOf_g`: for `D = ⟨(g,h)⟩ ≤ G × H`, the
condition `D ∩ ({1} × H) = {1}` is *equivalent* to `orderOf h ∣ orderOf g`.
Thus the intersection condition carries exactly the information
`ord_q(r) ∣ ord_p(r)` and nothing more. -/
theorem orderOf_h_dvd_orderOf_g_iff {G H : Type*} [Group G] [Group H]
    (g : G) (h : H) :
    (∀ k : ℕ, g ^ k = 1 → h ^ k = 1) ↔ orderOf h ∣ orderOf g := by
  constructor
  · intro hD
    exact orderOf_dvd_of_pow_eq_one (hD (orderOf g) (pow_orderOf_eq_one g))
  · intro hdvd k hk
    exact (orderOf_dvd_iff_pow_eq_one (x := h)).mp
      (dvd_trans hdvd ((orderOf_dvd_iff_pow_eq_one (x := g)).mpr hk))

/-- Sign defect in the proof of Lemma 6 of 2108.08572: the paper raises the
congruence to the exponent `ϖ(ν) + ν` and claims `ζ^{a(τ)(ϖ(ν)+ν)} ≡ 1`.
Since `ϖ(ν) ≡ ν (mod p)`, this exponent is `2ν (mod p)`, and for odd `p`
with `a ≠ 0`, `ν ≠ 0` it is nonzero; the correct combination is
`ϖ(ν) − ν`. -/
theorem companion_sign_obstruction (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a ν : ZMod p) (ha : a ≠ 0) (hν : ν ≠ 0) : a * (ν + ν) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp2le : 2 ≤ p := hp.two_le
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have h12 : p = 1 ∨ p = 2 := (Nat.dvd_prime Nat.prime_two).mp h'
    rcases h12 with h1 | h2p
    · omega
    · exact hp2 h2p
  have h2' : a * (ν + ν) = 2 * (a * ν) := by ring
  rw [h2']
  exact mul_ne_zero h2 (mul_ne_zero ha hν)

/-- Counterexample to the choice of `ν` in the proof of Lemma 6
(«By Remark e1 we may choose ν such that θ = (ϖ(ν)+ν)t ∈ J_k \ (p,N)I_+»).

In `G = ZMod 16` (the group `Gal(Q(ζ_17)/Q)` has order `p−1 = 16`), the
subgroup `D = ⟨2⟩` (even residues) contains `ȷ = 8` (the unique element of
additive order 2), but no generator of `G` (element of additive order 16).
When `ȷ ∈ D`, the coset `ȷD = D`; hence the needed `ν` in the coset cannot be
a generator of `G`, and Remark e1 (proved for the fixed generator `σ`) does
not apply. -/
theorem coset_no_generator :
    (8 : ZMod 16) ∈ AddSubgroup.zmultiples (2 : ZMod 16) ∧
    (2 : ZMod 16) ∈ AddSubgroup.zmultiples (2 : ZMod 16) ∧
    (8 : ZMod 16) ≠ 0 ∧
    (2 : ZMod 16) ≠ 0 ∧
    (2 : ZMod 16) ≠ 8 ∧
    (∀ x : ZMod 16, x ∈ AddSubgroup.zmultiples (2 : ZMod 16) →
      addOrderOf x ≠ 16) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_⟩
  · rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨4, by decide⟩
  · rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨1, by decide⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hk : k • (2 : ZMod 16) = (k : ZMod 16) * 2 := by
      rw [zsmul_eq_mul]
    have h8 : (8 : ℕ) • (k • (2 : ZMod 16)) = 0 := by
      rw [hk, nsmul_eq_mul]
      have h8' : ((8 : ℕ) : ZMod 16) = (8 : ZMod 16) := by norm_num
      rw [h8']
      have h2 : ((8 : ZMod 16) * 2) = 0 := by decide
      calc (8 : ZMod 16) * ((k : ZMod 16) * 2)
          = (k : ZMod 16) * ((8 : ZMod 16) * 2) := by ring
        _ = (k : ZMod 16) * 0 := by rw [h2]
        _ = 0 := by ring
    have hdvd : addOrderOf (k • (2 : ZMod 16)) ∣ 8 :=
      addOrderOf_dvd_of_nsmul_eq_zero h8
    intro h
    rw [h] at hdvd
    norm_num at hdvd

/-- Contrapositive witness for `D ∩ ({1} × H) = {1}`: if `orderOf h ∤ orderOf g`,
then `g ^ orderOf g = 1` but `h ^ orderOf g ≠ 1`, so the cyclic subgroup
`⟨(g, h)⟩` meets `{1} × H` nontrivially.  Equivalently, the condition
`D ∩ H = {1}` forces `orderOf h ∣ orderOf g`. -/
theorem exists_pow_eq_one_ne_one_of_not_dvd {G H : Type*} [Group G] [Group H]
    (g : G) (h : H) (hndvd : ¬ orderOf h ∣ orderOf g) :
    ∃ k : ℕ, g ^ k = 1 ∧ h ^ k ≠ 1 := by
  refine ⟨orderOf g, pow_orderOf_eq_one g, ?_⟩
  intro hk
  exact hndvd (orderOf_dvd_of_pow_eq_one hk)

/-- Bridge from the congruence `r ^ f ≡ 1 (mod q)` to divisibility of the
multiplicative order of `r` in `ZMod q`: this is the step turning the
`gcd1` comparison `q ∣ r^f − 1` into `ord_q(r) ∣ f = ord_p(r)`. -/
theorem orderOf_zmod_dvd_of_mod_pow_eq_one {q r f : ℕ} (_hq : q.Prime)
    (h : r ^ f % q = 1) : orderOf (r : ZMod q) ∣ f := by
  rw [orderOf_dvd_iff_pow_eq_one]
  calc
    (r : ZMod q) ^ f = ((r ^ f : ℕ) : ZMod q) := by norm_num
    _ = ((r ^ f % q : ℕ) : ZMod q) := by rw [ZMod.natCast_mod]
    _ = ((1 : ℕ) : ZMod q) := by rw [h]
    _ = 1 := by norm_num

/-- Local model `(p, q, r) = (73, 7, 2)` of the `gcd1` analysis:
`ord_73(2) = 9`, `ord_7(2) = 3`, so `h = 3 ∣ 9 = f` and `f / h = 3` is odd,
while `73 % 7 = 3 ≠ 1` (so `r = 2` is not `1 mod q`-compatible: indeed
`2 % 7 ≠ 1`).  This is the arithmetic core of the linear model showing that
local congruences alone do not force `r ≡ 1 (mod q)`. -/
theorem local_model_73_7_2_orders :
    (2 : ℕ) ^ 9 % 73 = 1 ∧ (2 : ℕ) ^ 3 % 73 ≠ 1 ∧ (2 : ℕ) ^ 1 % 73 ≠ 1 ∧
    (2 : ℕ) ^ 3 % 7 = 1 ∧ (2 : ℕ) ^ 1 % 7 ≠ 1 ∧
    3 ∣ 9 ∧ Odd (9 / 3) ∧ (73 : ℕ) % 7 ≠ 1 ∧ (2 : ℕ) % 7 ≠ 1 := by
  decide

/-- The small weak-`gcd1` witness `(p, q, r) = (5, 3, 2)`: `h = 2 ∣ 4 = f`,
but `f / h = 2` is even (the odd-quotient condition fails). -/
theorem weak_gcd1_even_quotient :
    2 ∣ 4 ∧ ¬ Odd (4 / 2) ∧ (2 : ℕ) % 3 ≠ 1 := by
  decide

end Mihailescu
