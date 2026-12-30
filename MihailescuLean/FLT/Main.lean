import Mathlib
import MihailescuLean.FLT.Definitions
import MihailescuLean.FLT.Reduction
import MihailescuLean.FLT.BarlowAbel

namespace Mihailescu

/-- Любое нетривиальное решение `a ^ p + b ^ p = c ^ p` можно разделить на общий
делитель `a` и `b`, получив примитивное решение. -/
theorem primitive_pow_eq {p : ℕ} (hp : p.Prime) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ^ p + b ^ p = c ^ p) :
    ∃ a' b' c' : ℕ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧
      Nat.Coprime a' b' ∧ a' ^ p + b' ^ p = c' ^ p := by
  let g := Nat.gcd a b
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a b
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a b
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_a ha
  obtain ⟨a', ha'⟩ := hg_dvd_a
  obtain ⟨b', hb'⟩ := hg_dvd_b
  have hg_dvd_a' : g ∣ a := ⟨a', ha'⟩
  have hg_dvd_b' : g ∣ b := ⟨b', hb'⟩
  have ha'_pos : 0 < a' := by
    by_contra h0
    have h0' : a' = 0 := by omega
    have : a = 0 := by rw [ha', h0', mul_zero]
    omega
  have hb'_pos : 0 < b' := by
    by_contra h0
    have h0' : b' = 0 := by omega
    have : b = 0 := by rw [hb', h0', mul_zero]
    omega
  have hgp_dvd_sum : g ^ p ∣ a ^ p + b ^ p := by
    exact Nat.dvd_add (pow_dvd_pow_of_dvd hg_dvd_a' p) (pow_dvd_pow_of_dvd hg_dvd_b' p)
  have hgp_dvd_cp : g ^ p ∣ c ^ p := by
    rwa [h] at hgp_dvd_sum
  have hg_dvd_c : g ∣ c := by
    exact (Nat.pow_dvd_pow_iff hp.ne_zero).mp hgp_dvd_cp
  obtain ⟨c', hc'⟩ := hg_dvd_c
  have hc'_pos : 0 < c' := by
    by_contra h0
    have h0' : c' = 0 := by omega
    have : c = 0 := by rw [hc', h0', mul_zero]
    omega
  have hpow_eq : g ^ p * (a' ^ p + b' ^ p) = g ^ p * c' ^ p := by
    calc
      g ^ p * (a' ^ p + b' ^ p)
          = g ^ p * a' ^ p + g ^ p * b' ^ p := Nat.mul_add _ _ _
      _ = (g * a') ^ p + (g * b') ^ p := by
        rw [mul_pow, mul_pow]
      _ = a ^ p + b ^ p := by rw [← ha', ← hb']
      _ = c ^ p := h
      _ = (g * c') ^ p := by rw [hc']
      _ = g ^ p * c' ^ p := by rw [mul_pow]
  have hpow_eq' : a' ^ p + b' ^ p = c' ^ p := by
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos p) hpow_eq
  have hgcd_eq : g = g * Nat.gcd a' b' := by
    calc
      g = Nat.gcd a b := rfl
      _ = Nat.gcd (g * a') (g * b') := by rw [ha', hb']
      _ = g * Nat.gcd a' b' := by rw [Nat.gcd_mul_left]
  have hgcd_one : Nat.gcd a' b' = 1 := by
    have h1 : g * Nat.gcd a' b' = g * 1 := by
      rw [mul_one, ← hgcd_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  refine ⟨a', b', c', ha'_pos, hb'_pos, hc'_pos, ?_, hpow_eq'⟩
  exact Nat.coprime_iff_gcd_eq_one.mpr hgcd_one

/-- Редукция Barlow–Abel выполняется безусловно. -/
theorem barlowAbelReduction_holds : BarlowAbelReduction := by
  intro p hp hp3 hnot hSFT
  simp only [FermatLastTheoremFor, FermatLastTheoremWith, not_forall, not_not] at hnot
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := hnot
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
  obtain ⟨a', b', c', ha', hb', hc', hcop', heq'⟩ :=
    primitive_pow_eq hp ha_pos hb_pos hc_pos heq
  obtain ⟨x, y, z, e, he, hx, hy, hz, hxy, hzx, hzy, hzx_y, h_eq⟩ :=
    barlow_abel hp hp3 ha' hb' hc' hcop' heq'
  exact hSFT x y z e he hx hy hz hxy hzx hzy hzx_y h_eq

theorem flt_of_strongFermatStatement (hSFT : StrongFermatStatement) : FermatLastTheorem :=
  flt_of_strongFermat barlowAbelReduction_holds hSFT

theorem flt_of_mihailescu_claims
    (h : StrongFermatStatement ∧ StrongFermatCatalanStatement) : FermatLastTheorem :=
  flt_of_strongFermatStatement h.1

end Mihailescu
