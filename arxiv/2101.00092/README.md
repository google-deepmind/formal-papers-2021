# Fuzzy Rate Analysis of Operators and its Applications in Linear Spaces (`arXiv:2101.00092v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Yijin Zhang, Honggang Li, Maoming Jin, and
Zongbing Lin, *"Fuzzy Rate Analysis of Operators and its Applications in Linear Spaces"*
(`arXiv:2101.00092v1`). Several headline claims of the preprint — specifically **Theorem 3.2**,
**Theorem 3.4(1)**, **Lemma 4.1**, and **Theorem 4.3** — do not hold as stated under all
standing and local hypotheses of the paper and are formally refuted under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), while all well-posed definitions, Section 2
computations, and valid Section 3–4 statements (including minor statement repairs for
Theorem 3.4(5) and Theorem 3.4(7)) are formally proved under standard Lean axioms.

## Formalization Notes

Formalization notes for `main.tex` (`arXiv:2101.00092v1`, Yijin
Zhang, Honggang Li, Maoming Jin, and Zongbing Lin, *"Fuzzy Rate Analysis of Operators and its
Applications in Linear Spaces"*).

1. **Example 2.1 and Follow-up Rate (`main.tex:146-152, 216-228`)**
   - In Eq. (2.2) (`main.tex:146-152`), points `(±r, 0)` satisfy
     `x^2 + λ y^2 = r^2` for every `λ > 0`, making case assignment ambiguous at `y = 0, |x| = r`
     unless the `λ = μ` branch takes precedence. All points evaluated in Example 2.1 and
     `main.tex:216-228` satisfy `y ≠ 0` or lie off all curves `c_{(λ, r)}`.
   - In `main.tex:216`, the family is written `{F_{c_{(\mu, r)}} | \mu, r > 0}` while the
     subsequent evaluation at `(0, r)` (`main.tex:219-227`) holds `r > 0` fixed and takes the
     supremum over `\mu > 0` (for any `r, r' > 0`, `(0, r) ∈ c_{((r'/r)^2, r')}` gives
     `F_{c_{(\mu, r')}}(0, r) = exp(-((r'/r)^2 - \mu)^2) > 0`, and when `|b| ≠ 1`, choosing
     `\mu = (r'/(b r))^2` sends the ratio `F_{c_{(\mu, r')}}(0, b r) / F_{c_{(\mu, r')}}(0, r)`
     to `exp((r'/r)^4 (1 - 1/b^2)^2) → +∞` as `r' → +∞`, contradicting `exp(1 - 1/b^4)` for
     `|b| > 1`). Formalized with fixed `r > 0` in `Papers.arxiv_2101_00092.ellipseFamily` and
     `Papers.arxiv_2101_00092.fuzzyRate_diagOperator_eq_top` /
     `Papers.arxiv_2101_00092.fuzzyRateReal_diagOperator_eq`.

2. **Theorem 3.2 (`main.tex:236-286`) — Refuted**
   - The compiled statement asserts that for any nonempty family
     `\mathcal{F}(\mathcal{X}) \subseteq \mathcal{P}(\mathcal{X})` with finite fuzzy rates, there
     exist `F, G ∈ \mathcal{F}(\mathcal{X})` such that `‖B‖_y F(y) = G(B(y))` for all `y ∈ \mathcal{X}`.
   - The proof applies Bolzano–Weierstrass pointwise at each `y` to extract convergent
     subsequences, implicitly assuming `\mathcal{F}(\mathcal{X})` is closed under pointwise limits
     and conflating `y`-dependent limits with a single uniform pair `(F, G) ∈ \mathcal{F}(\mathcal{X})`.
   - Formalized refutation (under `B(x) = 2x` on `ℝ` and strictly positive functions
     `approxHalfMembership n ∈ [1/4, 1/2]`):
     `Papers.arxiv_2101_00092.theorem_3_2_counterexample`,
     `Papers.arxiv_2101_00092.not_theorem_3_2_pointwise`, and
     `Papers.arxiv_2101_00092.not_theorem_3_2`, with standing-hypothesis non-vacuity in
     `Papers.arxiv_2101_00092.theorem_3_2_hypotheses_nonvacuous` (and singleton special case in
     `Papers.arxiv_2101_00092.theorem_3_2_of_singleton`).

3. **Theorem 3.3 (`main.tex:293-303`) — Circular Premise**
   - The premise `‖B‖_y F(y) = G(B(y))` already involves `‖B‖_y`. When `‖B‖_y` denotes the
     extended-real supremum in `[0, +\infty]` (`ℝ≥0∞`) at the same point `y` (or uniformly for
     all `y`), `F(y) ≠ 0` indeed implies `‖B‖_y = G(B(y)) / F(y) < +\infty`
     (`Papers.arxiv_2101_00092.theorem_3_3`, `Papers.arxiv_2101_00092.theorem_3_3_forall`).
   - Replacing `‖B‖_y` in the premise by an arbitrary nonnegative real number `r` does not recover
     `‖B‖_y`, as shown in `Papers.arxiv_2101_00092.not_theorem_3_3_with_arbitrary_const`.

4. **Theorem 3.4 (`main.tex:312-408`) — Part (1) Refuted; Typos in Parts (5) and (7)**
   - **Part (1) (`main.tex:315, 350-351`) — Refuted**: The claim `‖B‖_y > 0` for every operator `B`
     and nonempty `\mathcal{F}(\mathcal{X})` fails because the proof selects a specific function
     `F(z) = 0.5` at `z = B(y)` that need not lie in `\mathcal{F}(\mathcal{X})`. Refuted by
     `Papers.arxiv_2101_00092.theorem_3_4_part1_counterexample` (`B = 0`, `y = 1`,
     `zeroAtZeroMembership`) and `Papers.arxiv_2101_00092.not_theorem_3_4_part1`. Under the
     sufficient hypothesis `∃ F ∈ \mathcal{F}(\mathcal{X}), 0 < F(B(y))`, strict positivity holds
     (`Papers.arxiv_2101_00092.fuzzyRateReal_pos_of_exists_pos`).
   - **Part (5) (`main.tex:324-325, 376-380`) — Amended Statement Typo**: The theorem statement
     prints `‖B₁ + B₂‖_y ≤ ‖B₁‖_y + ‖B₁‖_y` instead of `‖B₁‖_y + ‖B₂‖_y` (as proved at
     `main.tex:380`). The literal statement is shown not to hold as stated by
     `Papers.arxiv_2101_00092.not_theorem_3_4_part5_literal`, and the amended inequality is
     proved in `Papers.arxiv_2101_00092.fuzzyRate_add_le` and
     `Papers.arxiv_2101_00092.fuzzyRateReal_add_le`.
   - **Part (7) (`main.tex:331-332, 399-405`) — Repaired Premise Typo**: Line 331 (and proof line
     404) prints `‖B₁‖_y` in place of `‖B₂‖_y`, whereas the conclusion `‖B₁ B₂‖_y ≤ ‖B₁‖_{B₂(y)} ‖B₂‖_y`
     uses `‖B₂‖_y`. Under the literal premise alone (`HasFuzzyRate B₁ FSet (B₂ y)` and
     `HasFuzzyRate B₁ FSet y`), neither `B₂` nor `B₁ ∘ B₂` need have a finite fuzzy rate at `y`,
     as disproved by `Papers.arxiv_2101_00092.theorem_3_4_part7_literal_counterexample` and
     `Papers.arxiv_2101_00092.not_theorem_3_4_part7_literal`. Formalized with the intended
     `‖B₂‖_y` existence hypothesis in `Papers.arxiv_2101_00092.fuzzyRate_comp_le`,
     `Papers.arxiv_2101_00092.hasFuzzyRate_comp`, and
     `Papers.arxiv_2101_00092.fuzzyRateReal_comp_le`.
   - **Parts (2) and (6) proof typos (`main.tex:355, 397`)**: Proof line 355 repeats `F(I(y))/F(y)`
     and line 397 writes `‖B₁‖_y - ‖B₁‖_y`; the theorem statements themselves hold and are proved in
     `BasicProperties.lean`.

5. **Corollary 3.5 (`main.tex:416-422`) — Positivity Guard for Reciprocation**
   - The iterate product bound `‖B^n‖_y ≤ ∏_{k=1}^n ‖B‖_{B^{k-1}(y)}` holds cleanly
     (`Papers.arxiv_2101_00092.fuzzyRate_iterate_le_prod`,
     `Papers.arxiv_2101_00092.fuzzyRateReal_iterate_le_prod`). Reciprocating to Eq. (3.3) in `ℝ`
     requires `0 < ‖B^n‖_y` (guarded in
     `Papers.arxiv_2101_00092.inv_prod_fuzzyRateReal_le_inv_fuzzyRateReal`), since Theorem 3.4(1)
     is false.

6. **Lemma 4.1 (`main.tex:450-510`) — Refuted**
   - The proof inserts an unsubstantiated left-hand bound `1 ≤ 1 / ∏ ‖B‖_{B^{k-1}(y)}` at
     `main.tex:474`, implicitly assumes `-ln ‖B‖_{B^{k-1}(y)} ≥ 0` at `main.tex:478`, and then lets
     `m → +∞` at `main.tex:504` while keeping `m`-dependent indices `k` and functions `F₀` fixed.
   - Disproved on `ℝ` with linear `B(x) = 2x`, `y = 1`, `δ = 1`, and strictly positive injective
     `strictIncMembership` in `Papers.arxiv_2101_00092.lemma_4_1_counterexample`,
     `Papers.arxiv_2101_00092.not_lemma_4_1`, and
     `Papers.arxiv_2101_00092.not_lemma_4_1_exists` (with standing-hypothesis non-vacuity in
     `Papers.arxiv_2101_00092.lemma_4_1_hypotheses_nonvacuous`).

7. **Theorem 4.3 (`main.tex:528-539`) — Second Conclusion and Unconditioned Claim Refuted**
   - **First conclusion (`B^{n-1}(y)` is a fixed point of `B`)**: Follows unconditionally from
     injectivity of `F₀`, `1 ≤ n`, and explicit assumption of Eq. (4.3) (`F₀(B^n(y)) = F₀(B^{n-1}(y))`),
     proved in `Papers.arxiv_2101_00092.theorem_4_3_first_conclusion`.
   - **Second conclusion (`y` is a fixed point of `B^n` for `n ≥ N`) — Refuted**: Fails even with
     Eq. (4.3), injective `F₀`, `1 ≤ N = 2`, and `δ = 1`, witnessed by `B = 0` at `y = -1` in
     `Papers.arxiv_2101_00092.not_theorem_4_3_second_conclusion` (joint non-vacuity proved in
     `Papers.arxiv_2101_00092.theorem_4_3_hypotheses_nonvacuous`).
   - **Proof-intended fixed-point existence without Eq. (4.3) — Refuted**: The proof at
     `main.tex:539` invokes Eq. (4.2) from the refuted Lemma 4.1 instead of assuming Eq. (4.3)
     independently. Without pre-assuming Eq. (4.3), the hypotheses yield neither a global fixed
     point (`Papers.arxiv_2101_00092.not_theorem_4_3_without_eq`, witnessed by `x ↦ x + 1`) nor
     a fixed point on the orbit for linear operators
     (`Papers.arxiv_2101_00092.not_theorem_4_3_linear_orbit_without_eq`, witnessed by
     `x ↦ 2x`).

8. **Downstream results not formalized (depend on Lemma 4.1)**
   - The unnumbered remark at `main.tex:521` claiming `B^{k-1}(y)` is a quasi-fixed point via
     Lemma 4.1's proof is omitted, and the unconditioned fixed-point existence of Theorem 4.3
     relying on Lemma 4.1 is formally refuted rather than wrapped in a false-lemma hypothesis
     (`Papers.arxiv_2101_00092.not_theorem_4_3_without_eq`).

## Source & Attribution

- **Title**: *Fuzzy Rate Analysis of Operators and its Applications in Linear Spaces*
- **Author(s)**: Yijin Zhang, Honggang Li, Maoming Jin, Zongbing Lin
- **Copyright**: Copyright © 2020 Yijin Zhang, Honggang Li, Maoming Jin, Zongbing Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00092 (`arXiv:2101.00092v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2101_00092.lean`: umbrella export of all four modules below.
- `Papers/arxiv_2101_00092/Defs.lean`: Definition 3.1 (`fuzzyRate` in `ℝ≥0∞`, `HasFuzzyRate`,
  `fuzzyRateReal`, `sSup` and singleton APIs) and Definition 4.2 (`IsQuasiFixedPt`).
- `Papers/arxiv_2101_00092/Example.lean`: Example 2.1 (`main.tex:133-188`, including Eq. (2.2)) and
  the diagonal scaling fuzzy rate evaluation (`main.tex:216-228`) for fixed `r > 0`.
- `Papers/arxiv_2101_00092/BasicProperties.lean`: Theorem 3.2 refutation and non-vacuity,
  Theorem 3.3 (extended-real ratio recovery and non-circular counterexample), Theorem 3.4(1)
  refutation, Theorem 3.4(2)-(8) (with literal-typo refutations and repaired proofs for (5) via
  `not_theorem_3_4_part5_literal` and (7) via `not_theorem_3_4_part7_literal`), and Corollary 3.5.
- `Papers/arxiv_2101_00092/FixedPoint.lean`: Lemma 4.1 refutation and non-vacuity, Theorem 4.3
  first conclusion (from Eq. (4.3) and injectivity), and formal refutations of Theorem 4.3's
  second conclusion (`B^n(y) = y`) and unconditioned fixed-point existence.
