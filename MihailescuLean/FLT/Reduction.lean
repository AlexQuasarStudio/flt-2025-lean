import Mathlib
import MihailescuLean.FLT.Definitions

namespace Mihailescu

/-- Классическая редукция Barlow–Abel (в форме контрпозиции):
если у `a^p + b^p = c^p` есть нетривиальное решение (т.е. ВТФ для p неверна),
то есть и решение уравнения SFT при p. -/
def BarlowAbelReduction : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ¬ FermatLastTheoremFor p → ¬ SFT p

/-- Если верна SFT для всех простых p > 3 и верна редукция Barlow–Abel,
то верна ВТФ (в смысле Mathlib: `FermatLastTheorem`). -/
theorem flt_of_strongFermat (hBA : BarlowAbelReduction) (hSFT : StrongFermatStatement) :
    FermatLastTheorem := by
  apply FermatLastTheorem.of_odd_primes
  intro p hp hodd
  by_cases hp3 : p = 3
  · subst hp3
    exact fermatLastTheoremThree
  · have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      omega
    have hpgt : 3 < p := by
      have := hp.two_le
      omega
    by_contra h
    exact (hBA p hp hpgt h) (hSFT p hp hpgt)

/-- `SFT` — частный случай `SFC` при `q = p`. -/
lemma sfc_self_iff (p : ℕ) : SFC p p ↔ SFT p := Iff.rfl

/-- Прямое следствие `StrongFermatStatement` для одного простого `p > 3`. -/
lemma StrongFermatStatement.sft {p : ℕ} (h : StrongFermatStatement)
    (hp : p.Prime) (hp3 : 3 < p) : SFT p :=
  h p hp hp3

/-- Контрпозиция редукции Barlow–Abel для простого `p > 3`. -/
lemma BarlowAbelReduction.not_flt_of_sft (hBA : BarlowAbelReduction) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hsft : SFT p) : FermatLastTheoremFor p :=
  by_contra fun h => hBA p hp hp3 h hsft

end Mihailescu
