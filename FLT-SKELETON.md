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

Активный форсинг (30.12.2026, см. `FORCING-REPORT.md`):
- `gcd1` не доказана и не устраним никаким переносом ȷν-трюка: вывод из
  `D_℘ ∩ H′ = {1}` даёт лишь `ord_q(r) ∣ ord_p(r)` (p = 5, q = 3, r = 2 —
  контрпример, формализован в `Remarks.lean`), а требуемое `r ≡ 1 (mod q)`
  не выводится; доказано необходимое условие `h ∣ f` (`h = ord_q(r)`, `f = ord_p(r)`),
  условие `f/h` нечётно выполнено всегда (снято в пятой волне);
- Lemma 6 (2108.08572): знак ϖ(ν) − ν подтверждён; Remark e1 ложна при p = 5
  (J₁ = {Norm}); исправленная конструкция `t = ψ₁ + σ_b ψ₂ ∈ J₁`, `t ≠ Norm`
  работает для всех простых p ≥ 7 (проверено до p ≤ 293; старая формула с
  n₁ = n₂ = n_{p−d} = 2 неверна при p ≥ 11); лемма G в первой формулировке ложна
  (D(pt) = (w′) ≠ 1), а примитивная G_prim (D(θ) = 1 для θ ∈ J_k с ненулевым
  образом в I/(p, Norm)I) **тоже опровергнута** контрпримером
  θ = (2−σ₂)t + p·Norm·k(p−1) — см. `FORCING-REPORT.md`; шестая волна: `gcd0`
  ложна уже при k = 1 (t = Norm ∈ J₁, D(Norm) = (w′)), истинный пробел —
  взаимная простота β(t₁), β(t₂), а `G_prim` ложна уже при p = 7, k = 1;
- локальная модель `gcd1` (шестая волна): допускает h > 1 (11,3,2) и s₁ = 0
  (5,3,29), поэтому чисто локальный аргумент не даёт r ≡ 1 (mod q);
- новых версий статей в arXiv нет (2509.18275 — v1, 2108.08572 — v4, оба 22.09.2025).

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
