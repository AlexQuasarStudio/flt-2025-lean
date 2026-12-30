import Mathlib
import MihailescuLean.Basic

/-!
# Barlow–Abel reduction for Fermat's Last Theorem

If `p > 3` is prime and `a, b, c > 0` are coprime with `a ^ p + b ^ p = c ^ p`,
then there are positive `x, y, z` and `e ≤ 1` such that
`x ^ p + y ^ p = p ^ e * z ^ p * (x + y)` and `z` is coprime to `x`, `y` and `x + y`.
-/

namespace Mihailescu

/-- If `n` has factorization `n = p ^ e * u ^ p` in the sense that all prime
exponents except possibly the one at `p` are divisible by `p`, and the exponent
at `p` minus `e` is divisible by `p`, then the corresponding root `u` exists. -/
private lemma exists_eq_prime_pow_mul_pow_of_factorization
    {n p e : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (he : e ≤ n.factorization p)
    (hpe : p ∣ n.factorization p - e)
    (hdiv : ∀ q, q.Prime → q ≠ p → p ∣ n.factorization q) :
    ∃ u : ℕ, n = p ^ e * u ^ p := by
  let f : ℕ →₀ ℕ :=
    (n.factorization.erase p).mapRange (fun k => k / p) (Nat.zero_div p) +
      Finsupp.single p ((n.factorization p - e) / p)
  have hle : f ≤ n.factorization := by
    rw [Finsupp.le_def]
    intro q
    by_cases hqp : q = p
    · subst q
      have hfq : f p = (n.factorization p - e) / p := by
        simp [f, Finsupp.mapRange_apply, Nat.zero_div]
      rw [hfq]
      exact le_trans (Nat.div_le_self (n.factorization p - e) p) (Nat.sub_le _ _)
    · have hfq : f q = n.factorization q / p := by
        simp [f, Finsupp.mapRange_apply, Finsupp.erase_ne hqp,
          Finsupp.single_eq_of_ne hqp]
      rw [hfq]
      exact Nat.div_le_self _ _
  let u : ℕ := f.prod (fun q k => q ^ k)
  have hu_ne : u ≠ 0 := by
    refine Finsupp.prod_ne_zero_iff.mpr ?_
    intro q hq
    have hqmem : q ∈ (n.factorization).support := Finsupp.support_mono hle hq
    have hqprime : q.Prime :=
      Nat.prime_of_mem_primeFactors (by simpa using hqmem)
    exact pow_ne_zero _ hqprime.ne_zero
  have hfac_u : u.factorization = f := by
    exact Nat.factorization_prod_pow_eq_self_of_le_factorization hle
  have hfac_rhs : (p ^ e * u ^ p).factorization = n.factorization := by
    rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (pow_ne_zero p hu_ne)]
    ext q
    rw [Finsupp.add_apply, hp.factorization_pow, Nat.factorization_pow, hfac_u]
    by_cases hqp : q = p
    · subst q
      rw [Finsupp.single_eq_same]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have hfq : f p = (n.factorization p - e) / p := by
        simp [f, Finsupp.mapRange_apply, Nat.zero_div]
      rw [hfq]
      have h1 : p * ((n.factorization p - e) / p) = n.factorization p - e :=
        Nat.mul_div_cancel' hpe
      omega
    · rw [Finsupp.single_eq_of_ne hqp]
      simp only [zero_add, Finsupp.smul_apply, smul_eq_mul]
      have hfq : f q = n.factorization q / p := by
        simp [f, Finsupp.mapRange_apply, Finsupp.erase_ne hqp,
          Finsupp.single_eq_of_ne hqp]
      rw [hfq]
      by_cases hqprime : q.Prime
      · exact Nat.mul_div_cancel' (hdiv q hqprime hqp)
      · have hz : n.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_prime n hqprime
        rw [hz]
        simp
  have hrhs_ne : p ^ e * u ^ p ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero e hp.ne_zero) (pow_ne_zero p hu_ne)
  have heq : p ^ e * u ^ p = n :=
    Nat.eq_of_factorization_eq hrhs_ne hn (fun q => by rw [hfac_rhs])
  exact ⟨u, heq.symm⟩

/-- Euler's lemma in the form needed below: the gcd of `a + b` and
`(a ^ p + b ^ p) / (a + b)` divides `p`. -/
private lemma gcd_mul_div_dvd_prime {p a b c m S : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hm : m = a + b)
    (heq : a ^ p + b ^ p = c ^ p) (hSm : m * S = c ^ p) :
    Nat.gcd m S ∣ p := by
  have hp2 : p ≠ 2 := by omega
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := hcop.isCoprime
  have hmZ : (a : ℤ) + (b : ℤ) ≠ 0 := by positivity
  obtain ⟨hquot_mul, hquot_dvd⟩ :=
    euler_gcd p hp hp2 (a : ℤ) (b : ℤ) hcopZ hmZ
  let T : ℤ := ((a : ℤ) ^ p + (b : ℤ) ^ p) / ((a : ℤ) + (b : ℤ))
  have hquot_mul' : T * ((a : ℤ) + (b : ℤ)) = (a : ℤ) ^ p + (b : ℤ) ^ p := hquot_mul
  have hS_mul : (S : ℤ) * ((a : ℤ) + (b : ℤ)) = (a : ℤ) ^ p + (b : ℤ) ^ p := by
    calc (S : ℤ) * ((a : ℤ) + (b : ℤ))
        = (S : ℤ) * (m : ℤ) := by
          rw [hm]
          push_cast
          ring
      _ = (m : ℤ) * (S : ℤ) := by ring
      _ = (c : ℤ) ^ p := by exact_mod_cast hSm
      _ = (a : ℤ) ^ p + (b : ℤ) ^ p := by exact_mod_cast heq.symm
  have hTS : T = (S : ℤ) := by
    apply mul_right_cancel₀ hmZ
    rw [hquot_mul', hS_mul]
  have hdS : ((Nat.gcd m S : ℕ) : ℤ) ∣ (S : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right m S
  have hmZ' : (m : ℤ) = (a : ℤ) + (b : ℤ) := by
    rw [hm]
    push_cast
    ring
  have hdM : ((Nat.gcd m S : ℕ) : ℤ) ∣ (a : ℤ) + (b : ℤ) := by
    have : ((Nat.gcd m S : ℕ) : ℤ) ∣ (m : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left m S
    rwa [hmZ'] at this
  have hdT : ((Nat.gcd m S : ℕ) : ℤ) ∣ T := by
    rwa [hTS]
  have hdp : ((Nat.gcd m S : ℕ) : ℤ) ∣ (p : ℤ) := hquot_dvd _ hdT hdM
  exact Int.natCast_dvd_natCast.mp hdp

/-- A prime divisor of `z` gives a prime divisor of `c`; if it also divides `a`
(or `b`), it divides both `a` and `b`, contradicting coprimality. -/
private lemma coprime_z_ab {p a b c m S z : ℕ}
    (hp : p.Prime)
    (hcop : Nat.Coprime a b) (_hm : m = a + b)
    (heq : a ^ p + b ^ p = c ^ p) (hSm : m * S = c ^ p)
    (hzS : z ^ p ∣ S) :
    Nat.Coprime z a ∧ Nat.Coprime z b := by
  have hzS' : ∀ {q : ℕ}, q.Prime → q ∣ z → q ∣ S := by
    intro q hq hqz
    exact dvd_trans (dvd_pow hqz hp.ne_zero) hzS
  constructor
  · refine Nat.coprime_of_dvd ?_
    intro q hq hqz hqa
    have hqS : q ∣ S := hzS' hq hqz
    have hqcp : q ∣ c ^ p := by
      have : q ∣ m * S := dvd_mul_of_dvd_right hqS m
      rwa [hSm] at this
    have hqc : q ∣ c := hq.dvd_of_dvd_pow hqcp
    have hqap : q ∣ a ^ p := dvd_pow hqa hp.ne_zero
    have hqbp : q ∣ b ^ p := by
      have hbpow : b ^ p = c ^ p - a ^ p := by omega
      rw [hbpow]
      exact Nat.dvd_sub (dvd_pow hqc hp.ne_zero) hqap
    have hqb : q ∣ b := hq.dvd_of_dvd_pow hqbp
    have hqgcd : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqgcd
    exact hq.not_dvd_one hqgcd
  · refine Nat.coprime_of_dvd ?_
    intro q hq hqz hqb
    have hqS : q ∣ S := hzS' hq hqz
    have hqcp : q ∣ c ^ p := by
      have : q ∣ m * S := dvd_mul_of_dvd_right hqS m
      rwa [hSm] at this
    have hqc : q ∣ c := hq.dvd_of_dvd_pow hqcp
    have hqbp : q ∣ b ^ p := dvd_pow hqb hp.ne_zero
    have hqap : q ∣ a ^ p := by
      have hapow : a ^ p = c ^ p - b ^ p := by omega
      rw [hapow]
      exact Nat.dvd_sub (dvd_pow hqc hp.ne_zero) hqbp
    have hqa : q ∣ a := hq.dvd_of_dvd_pow hqap
    have hqgcd : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqgcd
    exact hq.not_dvd_one hqgcd

/-- Barlow–Abel reduction for Fermat's Last Theorem. -/
theorem barlow_abel {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Nat.Coprime a b)
    (heq : a ^ p + b ^ p = c ^ p) :
    ∃ x y z e : ℕ, e ≤ 1 ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      Nat.Coprime x y ∧ Nat.Coprime z x ∧ Nat.Coprime z y ∧ Nat.Coprime z (x + y) ∧
      x ^ p + y ^ p = p ^ e * z ^ p * (x + y) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp_pos : 0 < p := hp.pos
  let m : ℕ := a + b
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hmdvd : m ∣ a ^ p + b ^ p := by
    dsimp [m]
    exact hpodd.nat_add_dvd_pow_add_pow a b
  obtain ⟨S, hSdef⟩ := hmdvd
  have hSm_c : m * S = c ^ p := by
    rw [← hSdef, heq]
  have hc_pow_pos : 0 < c ^ p := pow_pos hc p
  have hS_pos : 0 < S := by
    by_contra h
    have hS0 : S = 0 := by omega
    rw [hS0, mul_zero] at hSm_c
    exact (Nat.ne_of_gt hc_pow_pos) hSm_c.symm
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hgcd_dvd_p : Nat.gcd m S ∣ p :=
    gcd_mul_div_dvd_prime hp hp3 ha hb hcop rfl heq hSm_c
  have hfac_sum : ∀ q : ℕ,
      m.factorization q + S.factorization q = p * c.factorization q := by
    intro q
    have hEq : (m * S).factorization = (c ^ p).factorization := by rw [hSm_c]
    rw [Nat.factorization_mul hm_ne hS_ne, Nat.factorization_pow] at hEq
    have := congr_arg (fun f : ℕ →₀ ℕ => f q) hEq
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this
  by_cases hpm : p ∣ m
  · -- Case 2: `p ∣ a + b`.
    have hpa_ndvd : ¬ p ∣ a := by
      intro hpa
      have hpb : p ∣ b := by
        have h1 : p ∣ m - a := Nat.dvd_sub hpm hpa
        simpa [m] using h1
      have hqgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop.gcd_eq_one] at hqgcd
      exact hp.not_dvd_one hqgcd
    have hLTE : multiplicity p (a ^ p + b ^ p) =
        multiplicity p (a + b) + 1 := by
      rw [Nat.multiplicity_pow_add_pow (p := p) hpodd hpm hpa_ndvd hpodd]
      rw [Nat.multiplicity_self hp.one_lt]
    rw [heq, Nat.multiplicity_pow] at hLTE
    have hfac_rel : p * c.factorization p = m.factorization p + 1 := by
      rw [Nat.factorization_def c hp, Nat.factorization_def m hp]
      exact hLTE
    have hS_fac : S.factorization p = 1 := by
      have hsum := hfac_sum p
      omega
    have hpm_S : p ∣ S :=
      (Nat.Prime.dvd_iff_one_le_factorization hp hS_ne).mpr (by omega)
    have hgcd_eq_p : Nat.gcd m S = p := by
      rcases (Nat.dvd_prime hp).mp hgcd_dvd_p with h1 | hp_eq
      · exfalso
        have hpg : p ∣ Nat.gcd m S := Nat.dvd_gcd hpm hpm_S
        rw [h1] at hpg
        exact hp.not_dvd_one hpg
      · exact hp_eq
    have hnot_both : ∀ q : ℕ, q.Prime → q ≠ p → ¬ (q ∣ m ∧ q ∣ S) := by
      intro q hq hqp hboth
      have hqg : q ∣ Nat.gcd m S := Nat.dvd_gcd hboth.1 hboth.2
      rw [hgcd_eq_p] at hqg
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqg)
    have hdiv_S : ∀ q : ℕ, q.Prime → q ≠ p → p ∣ S.factorization q := by
      intro q hq hqp
      by_cases hS0 : S.factorization q = 0
      · rw [hS0]
        exact dvd_zero p
      · have hm0 : m.factorization q = 0 := by
          by_contra hm0ne
          have hqm : q ∣ m :=
            (Nat.Prime.dvd_iff_one_le_factorization hq hm_ne).mpr (by omega)
          have hqS : q ∣ S :=
            (Nat.Prime.dvd_iff_one_le_factorization hq hS_ne).mpr (by omega)
          exact hnot_both q hq hqp ⟨hqm, hqS⟩
        have hsum := hfac_sum q
        rw [hm0, zero_add] at hsum
        exact ⟨c.factorization q, hsum⟩
    obtain ⟨v, hv'⟩ :=
      exists_eq_prime_pow_mul_pow_of_factorization (n := S) (p := p) (e := 1) hp hS_ne
        (by omega) (by
          rw [hS_fac]
          exact dvd_zero p) hdiv_S
    have hv : S = p * v ^ p := by simpa using hv'
    have hv_pos : 0 < v := by
      by_contra h
      have hv0 : v = 0 := by omega
      have : S = 0 := by rw [hv, hv0, zero_pow hp.ne_zero, mul_zero]
      omega
    have hv_ne : v ≠ 0 := hv_pos.ne'
    have hv_fac : v.factorization p = 0 := by
      have h := hS_fac
      rw [hv] at h
      rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero p hv_ne)] at h
      simp only [Finsupp.add_apply, hp.factorization_self, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h
      have hmul : p * v.factorization p = 0 := by omega
      exact Nat.mul_eq_zero.mp hmul |>.resolve_left hp.ne_zero
    have hpv : ¬ p ∣ v := by
      intro hdvd
      have hle1 : 1 ≤ v.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hp hv_ne).mp hdvd
      omega
    have hv_dvd_S : v ^ p ∣ S := ⟨p, by rw [hv, mul_comm]⟩
    obtain ⟨hcop_va, hcop_vb⟩ :=
      coprime_z_ab hp hcop rfl heq hSm_c hv_dvd_S
    have hcop_vm : Nat.Coprime v m := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqv hqm
      have hqS : q ∣ S := dvd_trans (dvd_pow hqv hp.ne_zero) hv_dvd_S
      have hqg : q ∣ Nat.gcd m S := Nat.dvd_gcd hqm hqS
      rw [hgcd_eq_p] at hqg
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqg
      apply hpv
      rwa [← hqp]
    refine ⟨a, b, v, 1, by omega, ha, hb, hv_pos, hcop, hcop_va, hcop_vb, hcop_vm, ?_⟩
    calc a ^ p + b ^ p = m * S := hSdef
      _ = (a + b) * (p * v ^ p) := by rw [hv]
      _ = p ^ 1 * v ^ p * (a + b) := by rw [pow_one]; ring
  · -- Case 1: `p ∤ a + b`.
    have hgcd_eq1 : Nat.gcd m S = 1 := by
      rcases (Nat.dvd_prime hp).mp hgcd_dvd_p with h1 | hp_eq
      · exact h1
      · exfalso
        apply hpm
        rw [← hp_eq]
        exact Nat.gcd_dvd_left m S
    have hdiv_S : ∀ q : ℕ, q.Prime → p ∣ S.factorization q := by
      intro q hq
      have hnot_both : ¬ (q ∣ m ∧ q ∣ S) := by
        rintro ⟨hqm, hqS⟩
        have hqg : q ∣ Nat.gcd m S := Nat.dvd_gcd hqm hqS
        rw [hgcd_eq1] at hqg
        exact hq.not_dvd_one hqg
      by_cases hS0 : S.factorization q = 0
      · rw [hS0]
        exact dvd_zero p
      · have hm0 : m.factorization q = 0 := by
          by_contra hm0ne
          have hqm : q ∣ m :=
            (Nat.Prime.dvd_iff_one_le_factorization hq hm_ne).mpr (by omega)
          have hqS : q ∣ S :=
            (Nat.Prime.dvd_iff_one_le_factorization hq hS_ne).mpr (by omega)
          exact hnot_both ⟨hqm, hqS⟩
        have hsum := hfac_sum q
        rw [hm0, zero_add] at hsum
        exact ⟨c.factorization q, hsum⟩
    obtain ⟨v, hv'⟩ :=
      exists_eq_prime_pow_mul_pow_of_factorization (n := S) (p := p) (e := 0) hp hS_ne
        (Nat.zero_le _) (by simpa using hdiv_S p hp)
        (fun q hq _ => hdiv_S q hq)
    have hv : S = v ^ p := by simpa using hv'
    have hv_pos : 0 < v := by
      by_contra h
      have hv0 : v = 0 := by omega
      have : S = 0 := by rw [hv, hv0, zero_pow hp.ne_zero]
      omega
    have hv_ne : v ≠ 0 := hv_pos.ne'
    have hv_dvd_S : v ^ p ∣ S := by rw [hv]
    obtain ⟨hcop_va, hcop_vb⟩ :=
      coprime_z_ab hp hcop rfl heq hSm_c hv_dvd_S
    have hcop_mS : Nat.Coprime m S :=
      Nat.coprime_iff_gcd_eq_one.mpr hgcd_eq1
    have hcop_mv : Nat.Coprime m v := by
      rw [← Nat.coprime_pow_right_iff hp_pos]
      rwa [← hv]
    have hcop_vm : Nat.Coprime v m := hcop_mv.symm
    refine ⟨a, b, v, 0, by omega, ha, hb, hv_pos, hcop, hcop_va, hcop_vb, hcop_vm, ?_⟩
    calc a ^ p + b ^ p = m * S := hSdef
      _ = (a + b) * v ^ p := by rw [hv]
      _ = p ^ 0 * v ^ p * (a + b) := by rw [pow_zero]; ring

end Mihailescu
