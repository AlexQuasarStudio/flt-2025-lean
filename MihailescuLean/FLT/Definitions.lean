import Mathlib

namespace Mihailescu

/-- Уравнение сильной теоремы Ферма (SFT, arXiv:2108.08572) при показателе `p`,
в освобождённой от знаменателя форме `x^p + y^p = p^e * z^p * (x + y)`.
Переменные — положительные натуральные, `e ≤ 1`; взаимная простота:
`Nat.Coprime x y` и `z` взаимно просто с `x`, `y`, `x+y`. -/
def SFT (p : ℕ) : Prop :=
  ∀ x y z e : ℕ, e ≤ 1 → 0 < x → 0 < y → 0 < z →
    Nat.Coprime x y → Nat.Coprime z x → Nat.Coprime z y → Nat.Coprime z (x + y) →
      x ^ p + y ^ p ≠ p ^ e * z ^ p * (x + y)

/-- Уравнение сильной теоремы Ферма–Каталана (SFC, arXiv:2509.18275) при `p, q`:
`x^p + y^p = p^e * z^q * (x + y)`. -/
def SFC (p q : ℕ) : Prop :=
  ∀ x y z e : ℕ, e ≤ 1 → 0 < x → 0 < y → 0 < z →
    Nat.Coprime x y → Nat.Coprime z x → Nat.Coprime z y → Nat.Coprime z (x + y) →
      x ^ p + y ^ p ≠ p ^ e * z ^ q * (x + y)

/-- Сильная теорема Ферма: SFT верна для всех простых p > 3. -/
def StrongFermatStatement : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → SFT p

/-- Сильная теорема Ферма–Каталана: SFC верна для всех простых p > 3 и q ≠ p. -/
def StrongFermatCatalanStatement : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 3 < p → SFC p q

end Mihailescu
