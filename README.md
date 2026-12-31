# flt-2025-lean

Разбор препринта П. Михайлеску «The strong Fermat–Catalan Equation»
(arXiv:2509.18275v1, 22.09.2025), его парной статьи arXiv:2108.08572v4
и частичная формализация в Lean 4.

- Препринт: https://arxiv.org/abs/2509.18275
- Отчёт о разборе: [REVIEW.md](REVIEW.md)
- Парная статья: https://arxiv.org/abs/2108.08572 — разбор:
  [COMPANION-2108.08572.md](COMPANION-2108.08572.md)

## Что в репозитории

- `MihailescuLean/Basic.lean` — определения (fct) и (sfct), лемма
  `add_dvd_pow_add_pow_of_odd`, лемма Эйлера `euler_gcd`,
  `two_dvd_div_prime_pow`.
- `MihailescuLean/Remarks.lean` — `final_contradiction` (арифметический
  финал статьи), `first_order_expansion`, `twist_sign_error` и
  `twist_corrected` (ошибка знака в (twist)), `split_inference_counterexample`,
  `split_inference_numeric_counterexample` (p = 7, q = 13, r = 107),
  `weak_gcd1_not_enough` (ord_q(r) ∣ ord_p(r) недостаточно: p = 5, q = 3, r = 2),
  `j1_p5_unique`, `j2_p5_enumeration`, `j2_p5_test_t0134`,
  `old_construction_p11_not_in_J1` (старая формула для t ∈ J₁ неверна при p = 11),
  `two_dvd_K'`.
- `MihailescuLean/Companion.lean` — парная статья arXiv:2108.08572 (случай
  p = q): `final_contradiction_pm` (финал при r ≡ ±1 mod p),
  `orderOf_h_dvd_orderOf_g` и `orderOf_h_dvd_orderOf_g_iff`
  (D ∩ H′ = {1} равносильно ord(h) ∣ ord(g)),
  `companion_sign_obstruction` (знак ϖ(ν)+ν вместо ϖ(ν)−ν),
  `coset_no_generator` (в ZMod 16 подгруппа ⟨2⟩ содержит ȷ = 8, но не
  содержит генератора G — контрпример к выбору ν из Remark e1).
- `MihailescuLean/FLT/Definitions.lean` — `SFT p`, `SFC p q`,
  `StrongFermatStatement`, `StrongFermatCatalanStatement`.
- `MihailescuLean/FLT/EulerNat.lean` — `odd_add_dvd_pow_add_pow_nat`,
  `euler_gcd_nat`, `valuation_one_of_dvd_add` (p ∣ S и p² ∤ S при p ∣ x+y).
- `MihailescuLean/FLT/BarlowAbel.lean` — `barlow_abel` (полная редукция
  Barlow–Abel: примитивное решение `a^p+b^p=c^p` даёт решение SFT с e ≤ 1).
- `MihailescuLean/FLT/Reduction.lean` — `BarlowAbelReduction`,
  `flt_of_strongFermat`.
- `MihailescuLean/FLT/Main.lean` — `primitive_pow_eq`, `barlowAbelReduction_holds`,
  `flt_of_strongFermatStatement : StrongFermatStatement → FermatLastTheorem`,
  `flt_of_mihailescu_claims : StrongFermatStatement ∧ StrongFermatCatalanStatement → FermatLastTheorem`.
  Подробности: [FLT-SKELETON.md](FLT-SKELETON.md).
- `CheckAxioms.lean` — печать аксиом для всех теорем.
- `REVIEW.md` — разбор: что доказано, найденные ошибки и идеи исправления.
- `FORCING-REPORT.md` — единый отчёт активного форсинга пробелов:
  что доказано, какие контрпримеры найдены, что осталось открытым.
- `razbor-mihailesku-2025.pdf` и `razbor-latex/` — русский обзор обеих статей
  (33 страницы, LaTeX-исходники; каждый шаг доказательств разобран по шагам).

## Сборка

Нужны Lean 4 v4.37.1 (через elan) и Mathlib rev v4.37.1
(см. `lean-toolchain`, `lake-manifest.json`).

```
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean CheckAxioms.lean
```

`lake build` проходит без `sorry`; `CheckAxioms.lean` показывает только
стандартные аксиомы (`propext`, `Classical.choice`, `Quot.sound`).

## Кратко о результатах

1. **Лемма Эйлера** (Fact `euler`): для нечётного простого p и взаимно
   простых x, y общий делитель (x^p + y^p)/(x + y) и x + y делит p —
   доказана в Lean (`Mihailescu.euler_gcd`).
2. **Финальный арифметический шаг** Corollary `thm`: если 2 ∣ K′ и все
   простые r ∣ K′ равны 1 mod q, то противоречие, — доказан
   (`Mihailescu.final_contradiction`).
3. **Ошибка знака в (twist)**: утверждение
   `ζ^{x/(x+y)} α = (x + y)(1 + O(λ²))` неверно; линейный коэффициент
   равен `−2x (mod p)`. Контрпример: p = 5, x = y = 1 (коэффициент −7).
   Исправление — противоположный знак `ζ^{−x/(x+y)}`.
   Формализовано: `twist_sign_error`, `twist_corrected`.
4. **Критический пробел в Lemma `gcd1`**: из `D_℘ ∩ H′ = {1}` не следует
   полная разложимость r в K′ (это даёт лишь `ord_q(r) ∣ ord_p(r)`).
   Контрпример к групповому шагу: G′ = ℤ/4, H′ = ℤ/6, D = ⟨(1,3)⟩.
   Формализовано: `split_inference_counterexample`, `split_inference_numeric_counterexample`.
   Доказано необходимое условие `h ∣ f`, где `h = ord_q(r)`, `f = ord_p(r)`;
   условие `f/h` нечётно выполнено всегда (снято в пятой волне, см. `FORCING-REPORT.md`).
   В v1 теорема 1 не доказана.
5. **Парная статья 2108.08572** (случай p = q): арифметический финал при
   r ≡ ±1 mod p (`final_contradiction_pm`), теорема о порядках
   (`orderOf_h_dvd_orderOf_g`, `orderOf_h_dvd_orderOf_g_iff`), знак
   `ϖ(ν)+ν` вместо `ϖ(ν)−ν` (`companion_sign_obstruction`) и coset-контрпример
   к выбору ν при p = 17 (`coset_no_generator`). Лемма G в первой формулировке
   ложна: при θ = p·t имеем `D(θ) = (w′) ≠ 1`; примитивная `G_prim`
   (`D(θ) = 1` для θ ∈ J_k с ненулевым образом в I/(p, Norm)I) **тоже
   опровергнута** — контрпример θ = (2−σ₂)t + p·Norm·k(p−1)
   (Lean: `gprim_counterexample_p5`).

## Текущее состояние (31.12.2026)

- Обе статьи на arXiv не обновлены: 2509.18275 — v1, 2108.08572 — v4 (оба 22.09.2025);
  автор в переписке подтвердил ошибки и сообщил о готовящейся более слабой версии.
- 2108.08572: `gcd0` ложна уже при k = 1 (t = Norm ∈ J₁, D(Norm) = (w′));
  настоящий пробел доказательства — взаимная простота β(t₁), β(t₂); примитивная
  `G_prim` тоже ложна (уже при p = 7, k = 1, t = (0,0,2,0,2,2), а также
  θ = (2−σ₂)t + p·Norm·k(p−1)); аргумент Lemma 6 через примитивный θ не работает.
- 2509.18275: `gcd1` не доказана; доказано необходимое условие `h ∣ f`, а также
  `f/h` нечётно (безусловно); локальная модель (73,7,2) показывает
  недостаточность одних локальных сравнений.
  Подробности — в [FORCING-REPORT.md](FORCING-REPORT.md).

Глубокая часть статьи (идеал Штикельбергера, якобиевы суммы, поля классов)
не формализована.


## Каркас доказательства ВТФ (`MihailescuLean/FLT/`)

Безусловно доказано: `barlow_abel` (редукция Barlow–Abel), `primitive_pow_eq`,
`barlowAbelReduction_holds` и условная теорема

`theorem flt_of_strongFermatStatement (hSFT : StrongFermatStatement) : FermatLastTheorem`

(и её вариант `flt_of_mihailescu_claims` с `StrongFermatStatement ∧ StrongFermatCatalanStatement`).
Не доказаны сами `StrongFermatStatement` и `StrongFermatCatalanStatement` —
это основные утверждения препринтов. См. [FLT-SKELETON.md](FLT-SKELETON.md).
