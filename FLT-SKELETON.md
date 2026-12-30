# Каркас доказательства ВТФ в Lean

Папка `MihailescuLean/FLT/` формализует логический скелет того, как из
заявленных теорем препринтов Михайлеску следует ВТФ, и закрывает все
элементарные шаги этой редукции.

## Что доказано безусловно

| Имя | Файл | Утверждение |
|---|---|---|
| `Mihailescu.odd_add_dvd_pow_add_pow_nat` | `EulerNat.lean` | `x + y ∣ x^n + y^n` при нечётном `n` (в ℕ) |
| `Mihailescu.euler_gcd_nat` | `EulerNat.lean` | лемма Эйлера для `S = (x^p+y^p)/(x+y)`: общий делитель `S` и `x+y` делит `p` |
| `Mihailescu.valuation_one_of_dvd_add` | `EulerNat.lean` | если `p` — нечётное простое и `p ∣ x+y`, то `p ∣ S` и `p² ∤ S` (LTE-случай) |
| `Mihailescu.barlow_abel` | `BarlowAbel.lean` | примитивное решение `a^p+b^p=c^p` (`p>3`, `Coprime a b`) даёт `x,y,z,e` с `e ≤ 1`, `x^p+y^p = p^e z^p (x+y)` и нужными взаимными простостями |
| `Mihailescu.primitive_pow_eq` | `Main.lean` | любое нетривиальное решение `a^p+b^p=c^p` сводится делением на `gcd(a,b)` к примитивному |
| `Mihailescu.barlowAbelReduction_holds` | `Main.lean` | `BarlowAbelReduction` (из `¬ FermatLastTheoremFor p` следует `¬ SFT p`) |
| `Mihailescu.flt_of_strongFermat` | `Reduction.lean` | `BarlowAbelReduction → StrongFermatStatement → FermatLastTheorem` |
| `Mihailescu.flt_of_strongFermatStatement` | `Main.lean` | **`StrongFermatStatement → FermatLastTheorem`** |
| `Mihailescu.flt_of_mihailescu_claims` | `Main.lean` | `StrongFermatStatement ∧ StrongFermatCatalanStatement → FermatLastTheorem` |

Здесь `FermatLastTheorem` — определение из Mathlib (`Mathlib.NumberTheory.FLT.Basic`);
используются также готовые `fermatLastTheoremThree`, `fermatLastTheoremFour`
и `FermatLastTheorem.of_odd_primes`.

## Что НЕ доказано

- `Mihailescu.StrongFermatStatement` — «сильная теорема Ферма» (arXiv:2108.08572,
  случай p = q). Это главное недостающее звено.
- `Mihailescu.StrongFermatCatalanStatement` — «сильная теорема Ферма–Каталана»
  (arXiv:2509.18275, случай p ≠ q). Для вывода ВТФ не нужна (достаточно SFT),
  но это вторая заявленная теорема.

Обе имеют силу гипотез (определения-`Prop`), а не доказанных теорем; в v1
препринтов в соответствующих ключевых леммах (`gcd1` в 2509.18275,
Lemma 6 в 2108.08572) есть пробелы (см. `REVIEW.md` и
`COMPANION-2108.08572.md`).

## Цепочка вывода

```
StrongFermatStatement (заявленная теорема 2108.08572)
        │  (BarlowAbelReduction, доказано: barlow_abel + primitive_pow_eq)
        ▼
FermatLastTheoremFor p для всех простых p > 3
        │  + fermatLastTheoremThree, fermatLastTheoremFour
        ▼  (Mathlib: FermatLastTheorem.of_odd_primes)
FermatLastTheorem
```

## Проверка

```
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean CheckAxioms.lean
```
