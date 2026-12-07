# Formalization of `arXiv:2103.03630v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Goutam Haldar, *"Value distribution and uniqueness for q-difference of meromorphic functions Sharing Two Sets"* (`arXiv:2103.03630v1`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Value distribution and uniqueness for q-difference of meromorphic functions Sharing Two Sets*
- **Author(s)**: Goutam Haldar
- **Copyright**: Copyright © 2021 Goutam Haldar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03630 (`arXiv:2103.03630`, formalized from `arXiv:2103.03630v1`); arXiv math.CV (2021), published 2021-03-05
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All compiled definitions, intermediate lemmas (Lemmas 2.1–2.7, 2.9–2.11, and 2.13–2.16), main value-distribution and uniqueness theorems (Theorems 2.1–2.5), remarks (Remarks 2.1–2.4), and examples (Examples 2.1–2.2) of `arXiv:2103.03630v1` are formalized on canonical `Mathlib` and `PaperLib` Nevanlinna theory carriers inside `namespace Papers.arxiv_2103_03630`, strictly under standard Lean axioms (`ValueDistribution.IsSmallFunction`, `ValueDistribution.IsLogSmallError`, `ValueDistribution.SharesSetWithWeight`, `ValueDistribution.yiAuxH`, `ValueDistribution.yiAuxV`, `ValueDistribution.nevanlinnaOrder`).

Five literal statement discrepancies in `main.tex` are accompanied by explicit standard-Lean-axiom counterexamples and formal negations on genuine transcendental entire and meromorphic functions (and polynomials) in [`Errata.lean`](Papers/arxiv_2103_03630/Errata.lean), together with sharp repaired theorems in [`Defs.lean`](Papers/arxiv_2103_03630/Defs.lean), [`ShiftLemmas.lean`](Papers/arxiv_2103_03630/ShiftLemmas.lean), [`SharingLemmas.lean`](Papers/arxiv_2103_03630/SharingLemmas.lean), [`ValueDistribution.lean`](Papers/arxiv_2103_03630/ValueDistribution.lean), and [`Uniqueness.lean`](Papers/arxiv_2103_03630/Uniqueness.lean); see `## Formalization Notes` below. Every downstream theorem (`theorem2_1_*`, `theorem2_2_*`, `remark2_1_*`, `remark2_3_*`, `remark2_4`, `example2_1*`, `example2_2*`) holds unconditionally without conditional wrappers. Non-vacuity witnesses inhabiting all standing and local hypotheses of the main theorems are proved in `theorem2_1_nonvacuity`, `theorem2_2_nonvacuity`, `theorem2_3_nonvacuity`, `theorem2_4_nonvacuity`, and `theorem2_5_nonvacuity`, alongside the finite-order check `remark2_2_finiteOrder_witness`.

## Formalization Notes

### Statement Divergences, Refuted Literal Clauses, and Repairs

1. **Theorem 2.3 (`\ref{t3}`, `main.tex:120–122`, proof at `main.tex:226`, `arXiv:2103.03630v1`) — Degree Hypothesis `n > 2m + 1`**:
   - **Source statement vs. proof**: Theorem 2.3 states that if `f` is a zero-order meromorphic function, `q ≠ 0`, and `M(z) = P(f(z))` and `M(qz)` share a nonzero constant `a` and `∞` CM, then `P(f(z)) = P(f(qz))`, without stating a lower bound on `n = deg P` in terms of `m =` the number of distinct zeros of `P`. However, the proof (`main.tex:226`) explicitly appeals to `n > 2m + 1` to obtain a contradiction from `n T(r, f) ≤ (2m + 1) T(r, f) + S(r, f)`.
   - **Formal disproof (`Errata.lean`)**: At `n = 2, m = 1` (`n ≤ 2m + 1`), taking `P(z) = z^2`, `q = -1`, `a = 1`, `g(z) = z * jacobiZeroOrder 2 z` (a zero-order transcendental odd entire function), and `f(z) = (1 + 2 g(z) - g(z)^2) / (1 + g(z)^2)`, `f` is transcendental zero-order meromorphic and `P(f(z)) + P(f(-z)) = 2` off poles, so `P(f(z))` and `P(f(-z))` share `1` and `∞` CM while `P(f(z)) ≢ P(f(-z))`. Formalized in `Papers.arxiv_2103_03630.erratum_theorem2_3_counterexample` and `Papers.arxiv_2103_03630.not_theorem2_3`.
   - **Repaired theorem & dependents (`ValueDistribution.lean`, `Uniqueness.lean`)**: `Papers.arxiv_2103_03630.theorem2_3` and `Papers.arxiv_2103_03630.theorem2_3_of_differentiable` include `2 * distinctZeroCount P + 1 < P.natDegree` (non-vacuity `theorem2_3_nonvacuity` at `P = X^4`, `q = -1`, `f = jacobiZeroOrder 2`). Downstream Remark 2.3 (`remark2_3_theoremE_pow`, `remark2_3_theoremE`, `remark2_4`) uses `P = X^n` with `n ≥ 4`, where `2 * 1 + 1 < n` holds automatically.

2. **Theorems 2.4 & 2.5 (`\ref{t1}`, `\ref{t2}`, `main.tex:125–129`, `arXiv:2103.03630v1`) — The `t ≠ -1` Clause**:
   - **Source statement**: Theorems 2.4 (`n ≥ 7`, sharing `(S₁, 1)` and `(S₂, 0)`) and 2.5 (`n ≥ 6`, sharing `(S₁, 2)` and `(S₂, 0)`) conclude `L_k(f, Δ) ≡ t f` with `t^n = 1` **and** `t ≠ -1` for an arbitrary linear `q`-difference operator `L_k(f, Δ)`.
   - **Refuted literal clause (`Errata.lean`)**: For an unnormalized linear `q`-difference operator (`k ≥ 1`, or `k = 0` with `a₀ ≠ 1`), `L_k(f, Δ)` need not simplify to `f(q₀ z + c₀) - f(z)`. Whenever `L_k(f, Δ) = -f` and `n` is even, `(-1)^n = 1` gives exact equality `S₁`- and `S₂`-sharing with every weight `w ∈ ℕ ∪ {∞}`, leaving `t = -1` as the unique ratio.
     - For every positive even `n` (including `n = 8` for Theorem 2.4 and the sharp threshold `n = 6` for Theorem 2.5) with `k = 1`, `a = (1/2, 1/2)`, `q = (i, -i)`, `c = (0, 0)`, and `f(z) = z * jacobiZeroOrder 4 z`, we have `L₁(f, Δ) = -f`, formally refuting the `t ≠ -1` clause in `Papers.arxiv_2103_03630.erratum_theorems2_4_and_2_5_counterexample`, `Papers.arxiv_2103_03630.not_theorem2_4`, and `Papers.arxiv_2103_03630.not_theorem2_5`.
     - Even for `k = 0` (`a₀ = 1/2, q₀ = -1, c₀ = 0` on `f(z) = z * jacobiZeroOrder 2 z`), `L₀(f, Δ) = -f`: `Papers.arxiv_2103_03630.erratum_theorems2_4_and_2_5_k0_counterexample`.
   - **Repaired theorems & `t ≠ -1` recovery (`Uniqueness.lean`)**: `Papers.arxiv_2103_03630.theorem2_4`, `theorem2_4_of_differentiable`, `theorem2_5`, and `theorem2_5_of_differentiable` establish `t^n = 1` in full generality; `theorem2_4_of_odd` / `theorem2_5_of_odd` (`Odd n`) and `theorem2_4_single` / `theorem2_5_single` (`k = 0, a₀ = 1`, i.e., `qDiff q₀ c₀ f`) recover `t ≠ -1`. Non-vacuity with `t ≠ ±1` is verified in `theorem2_4_nonvacuity` and `theorem2_5_nonvacuity`. Downstream results omitted: None (`example2_1` and `example2_2` specify `ω ≠ -1` explicitly).

3. **Lemma 2.15 (`\ref{lem2.15}`, `main.tex:206`, proof `main.tex:208–210`, `arXiv:2103.03630v1`) — Entire Case for `k ≥ 1`**:
   - **Source statement**: For zero-order transcendental entire `f`, `main.tex:206` displays `T(r, P(f)) L_k(f, E_q) = (n + 1) T(r, f) + S(r, f)` (intended `T(r, P(f) L_k(f, E_q)) = (n + 1) T(r, f) + S(r, f)`).
   - **Refuted literal claim (`Errata.lean`)**: Proof step `(e2.6)` (`main.tex:209`) uses `m(r, f / L_k(f, E_q)) ≤ S(r, f)`. This holds for `k = 0` (`a₀ ≠ 0`) by Lemma 2.1, but fails for `k ≥ 1` when linear combinations cancel the transcendental part so `L_k(f, E_q)` grows slower than `f`. Taking `f(z) = jacobiZeroOrder 2 z + z`, `P(z) = z`, `k = 1`, `a = (-1, 1)`, `q = (1, -1)`, `c = (1, -1)` gives `L₁(f, E_q)(z) = -2(z + 1) ≢ 0` and `T(r, P(f) L₁(f, E_q)) = n T(r, f) + O(log r)`: `Papers.arxiv_2103_03630.erratum_lemma2_15_entire_counterexample` and `Papers.arxiv_2103_03630.not_lemma2_15_entire`.
   - **Repaired theorems & dependents (`ShiftLemmas.lean`, `ValueDistribution.lean`)**: `Papers.arxiv_2103_03630.lemma2_15_entire_zero` proves the exact `(n + 1) T(r, f) + S_log(r, f)` identity for `k = 0` (`a₀ ≠ 0`), while `Papers.arxiv_2103_03630.lemma2_15_entire_repaired` proves the sharp general-`k` bounds `n T(r, f) + S₁ ≤ T(r, P(f) L_k(f, E_q)) ≤ (n + 1) T(r, f) + S₂`. Downstream `theorem2_1_entire` (`n > m + k`) holds unconditionally for all `k : ℕ` via `lemma2_15_entire_zero` (`k = 0`) and `lemma2_15_entire_repaired` (`k ≥ 1`).

4. **Lemma 2.10 (`\ref{lem2.10}`, `main.tex:190–191`, `arXiv:2103.03630v1`) — Zero-Order Requirement in the General Claim**:
   - **Source statement**: Lemma 2.10 states that if `F` and `G` share `(∞, 0)` and `V ≡ 0`, then `F ≡ G`, without stating a growth-order bound on `F` or `G`.
   - **Counterexample & repair (`Errata.lean`, `SharingLemmas.lean`)**: For arbitrary meromorphic `F, G` of positive order, `F(z) = -1 - 2 exp(-z)` and `G(z) = 2 + exp(z)` are transcendental entire functions of order `1` sharing `1` and `∞` CM with `V(z) = 0` everywhere while `F ≢ G`: `Papers.arxiv_2103_03630.erratum_lemma2_10_general_counterexample` and `Papers.arxiv_2103_03630.not_lemma2_10_general`. Adding the zero-order hypothesis `nevanlinnaOrder G = 0` yields `Papers.arxiv_2103_03630.lemma2_10_of_order_zero`, and the paper's zero-order specialization `Papers.arxiv_2103_03630.lemma2_10` holds directly as used in Theorems 2.4–2.5.

5. **Section 1 Constant-Shift Specialization (`main.tex:90`, `arXiv:2103.03630v1`) — `c_j = c` vs `c = 0`**:
   - **Source statement**: `main.tex:90` states that choosing `q_j = q^j`, `c_j = c`, and `a_j = (-1)^{k-j} \binom{k}{j}` reduces `L_k(f, Δ)` to `Δ_{q,c}^k f`.
   - **Counterexample & repair (`Errata.lean`, `Defs.lean`)**: Because iterating `Δ_{q,c}` yields shifts `∑_{i=0}^{j-1} q^i c`, the specialization matches `c_j = c` for `k ≥ 1` only when `c = 0`: `Papers.arxiv_2103_03630.erratum_line90_specialization_counterexample` exhibits `k = 1, q = 2, c = 1, f(z) = z`, while `Papers.arxiv_2103_03630.linearQShift_iterQDiff_zero` (all `k : ℕ`) and `Papers.arxiv_2103_03630.linearQDiff_iterQDiff_zero` (`1 ≤ k`) prove the exact `c = 0` identities.

### Notation, Proof Details, and Tacit Hypotheses

1. **Theorems 2.1 and 2.2 (`main.tex:116, 218`)**: Theorem 2.1 prints `a(z)` for `\alpha(z)` in the display, and the proofs rely on `L_k ≢ 0`; formalized with `¬ (linearQShift/linearQDiff ... =ᶠ[codiscrete ℂ] 0)` and nonzero canonical small function `ValueDistribution.IsSmallFunction f α`.
2. **Remark 2.1 / Theorem D (`main.tex:101–102, 130–132`)**: Recovering Theorem D from Theorem 2.2 (`k = 0, a₀ = 1`) requires `f(qz + η) - f(z) ≢ 0` (for instance, the even zero-order entire function `f(z) = jacobiZeroOrder 2 z` has `f(-z) - f(z) = 0` identically at `q = -1, η = 0`); formalized with `hdiff : ¬ ((fun z ↦ f (q * z + η) - f z) =ᶠ[codiscrete ℂ] 0)` in `remark2_1_theoremD_meromorphic` and `remark2_1_theoremD_entire`.
3. **Examples 2.1 and 2.2 (`main.tex:142–146`)**: For `f(z) = z^m` (`q = (1 + ω)^{1/m}`) and `f(z) = z^{-m}` (`q = (1 + ω)^{-1/m}`), `ω ≠ -1` is placed in the conclusion rather than as an explicit hypothesis ensuring `1 + ω ≠ 0` (`q ≠ 0`), which matters at `n = 6` (`(-1)^6 = 1`). Formalized with `hω1 : ω ≠ -1` in `example2_1` and `example2_2`, plus `example2_1_exists` and `example2_2_exists`.
4. **Equation `(e2.2)` (`main.tex:149`)**: Prints `F'''/F` in the first term of `H`; formalized with Yi's intended `F''/F' - 2 F'/(F - 1)` (`ValueDistribution.yiAuxH`).
5. **Lemma 2.2 (`main.tex:156–159`)**: The RHS omits overbars on `\ol N` in the reduced counting displays and omits `; 0` / `; \infty` inside `N(r, f(z))`; formalized as `lemma2_2_characteristic`, `lemma2_2_logCounting_{top,zero}`, and `lemma2_2_truncatedLogCounting_{top,zero}`.
6. **Lemma 2.7 (`main.tex:175`)**: The statement prints `\ol N(r, 1; F, G)` instead of `\ol N_*(r, 1; F, G)` as used in the proof (`main.tex:177`); formalized with `sharedDiffLogCounting` (`lemma2_7`).
7. **Lemma 2.9 (`main.tex:183`)**: Overloads `k` for both the operator index in `L_k(f, Δ)` and the pole-sharing weight `(∞, k)`; formalized with independent parameters `kOp` and `kWeight` (`lemma2_9`).
8. **Lemma 2.13 (`main.tex:202`)**: Prints `(t - 1/2)` in place of `(m - 1/2)` (`lemma2_13`).
9. **Lemma 2.16 (`main.tex:214`)**: The meromorphic display prints `L_k(f, E_q)` in place of `L_k(f, Δ)`; formalized for `linearQDiff` (`lemma2_16_meromorphic`).
10. **Section 4 proof details (`main.tex:226, 235, 248, 255`)**:
   - `main.tex:226`: `(G_*(z) - 1)/(G_*(qz) - 1) = h` gives `G_*(z) - (1 - h) = h G_*(qz)` (printed as `G_*(z) + 1/h - 1 = G_*(qz)/h`); formalized faithfully in `theorem2_3`.
   - `main.tex:235`: displays an extra factor `n` on the LHS of `(n/2)(T(r, F) + T(r, G))`; formalized using `(1/2)(T(r, F) + T(r, G)) = (n/2)(T(r, f) + T(r, L_k)) + O(1)` in `UniquenessCore.lean`.
   - `main.tex:248`: prints `1 - α` in place of `1 - A` (`A = α/δ`).
   - `main.tex:255`: omits Subcase 2.2.2.2.2 (`C ≠ 1` in `F = 1 / (C G + D)` with `C + D = 1`); the missing subcase `C ≠ 1` is proved in `UniquenessCore.lean`.

Standard Nevanlinna non-degeneracy assumptions tacit in `arXiv:2103.03630v1` (`q_j ≠ 0`, `a₀ ≠ 0`, `P ≠ 0`, `L_k ≢ 0`, `α ≢ 0`, and non-constancy of `f` and `L_k(f, Δ)`) are written explicitly in the Lean signatures.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2103_03630.lean`](Papers/arxiv_2103_03630/) | Top-level module re-exporting the formalization |
| [`Defs.lean`](Papers/arxiv_2103_03630/Defs.lean) | Operators `qShift`, `qDiff`, `iterQDiff`, `linearQShift`, `linearQDiff`, `c = 0` specializations; shared sets `rootSet`, `rootSetTop` (with primitive-root equivalence), `inftySet`; `IsLogSmallFunction` (bridged from `ValueDistribution.IsSmallFunction`); polynomial zero-count bounds and sharing bridges |
| [`ShiftLemmas.lean`](Papers/arxiv_2103_03630/ShiftLemmas.lean) | Zero-order `q`-shift lemma (`lemma2_1`), counting invariance (`lemma2_2_*`), derivative/rational lemmas (`lemma2_3`, `lemma2_4`), small-error transfer (`lemma2_6`), and product estimates (`lemma2_15_*`, `lemma2_16_*`) |
| [`SharingLemmas.lean`](Papers/arxiv_2103_03630/SharingLemmas.lean) | Weighted value-sharing and Yi auxiliary-function estimates (`lemma2_5*`, `lemma2_7`, `lemma2_9`, `lemma2_10*`, `lemma2_11*`, `lemma2_13`, `lemma2_14*`) |
| [`ValueDistribution.lean`](Papers/arxiv_2103_03630/ValueDistribution.lean) | Value distribution theorems (`theorem2_1_meromorphic`, `theorem2_1_entire`, `theorem2_2_meromorphic`, `theorem2_2_entire`), repaired CM uniqueness (`theorem2_3`, `theorem2_3_of_differentiable`), finite-order example (`remark2_2*`), and non-vacuity witnesses (`theorem2_1_nonvacuity`, `theorem2_2_nonvacuity`, `theorem2_3_nonvacuity`) |
| [`UniquenessCore.lean`](Papers/arxiv_2103_03630/UniquenessCore.lean) | Codiscrete `n`-th power constant-multiple extraction (`codiscrete_pow_eq_imp_const_mul`) and unified case analysis (`uniqueness_of_sharesSet_weight`, covering `H ≢ 0` and `H ≡ 0` including `C ≠ 1`) |
| [`Uniqueness.lean`](Papers/arxiv_2103_03630/Uniqueness.lean) | Weighted two-set uniqueness theorems (`theorem2_4*`, `theorem2_5*`), Remarks 2.1, 2.3–2.4 (`remark2_1_*`, `remark2_3_*`, `remark2_4`), sharp examples (`example2_1*`, `example2_2*`), and non-vacuity (`theorem2_4_nonvacuity`, `theorem2_5_nonvacuity`) |
| [`Errata.lean`](Papers/arxiv_2103_03630/Errata.lean) | Counterexamples and formal negations for `main.tex:90`, Lemma 2.10 (order 1), Lemma 2.15 (entire `k ≥ 1`), Theorem 2.3 (`n ≤ 2m + 1`), and the `t ≠ -1` clause of Theorems 2.4–2.5 |

## Source-to-Lean Correspondence

- **Section 1 definitions & `(e1.1a)`–`(e1.1)` (`main.tex:62–91`)**: `qShift`, `qDiff`, `iterQDiff`, `linearQShift`, `linearQDiff`, `linearQDiff_eq_linearQShift_sub`, `iterQDiff_zero_eq_linearQDiff`, `linearQShift_iterQDiff_zero`, `linearQDiff_iterQDiff_zero`, `ValueDistribution.IsSmallFunction`, `IsLogSmallFunction`, `isLogSmallFunction_of_isSmallFunction`, `rootSet`, `rootSetTop`, `rootSet_eq_image_primitiveRoot`, `rootSetTop_eq_image_primitiveRoot`, `inftySet`, `sharesSet_S1_iff`, `sharesSet_S2_iff`, `distinctZeroCount`.
- **Theorem 2.1 (`\ref{t4}`, `main.tex:115–116`)**: `theorem2_1_meromorphic`, `theorem2_1_entire`, witness `theorem2_1_nonvacuity`.
- **Theorem 2.2 (`\ref{t5}`, `main.tex:117–118`)**: `theorem2_2_meromorphic`, `theorem2_2_entire`, witness `theorem2_2_nonvacuity`.
- **Theorem 2.3 (`\ref{t3}`, `main.tex:120–122`)**: repaired as `theorem2_3`, `theorem2_3_of_differentiable` (with `2 * distinctZeroCount P + 1 < P.natDegree`), witness `theorem2_3_nonvacuity`; literal omission counterexample `erratum_theorem2_3_counterexample`, `not_theorem2_3`.
- **Theorem 2.4 (`\ref{t1}`, `main.tex:125–127`)**: repaired as `theorem2_4`, `theorem2_4_of_differentiable` (`t ^ n = 1`), odd/single-difference `t ≠ -1` forms `theorem2_4_of_odd`, `theorem2_4_single`, witness `theorem2_4_nonvacuity`; literal `t ≠ -1` counterexamples `erratum_theorems2_4_and_2_5_counterexample`, `erratum_theorems2_4_and_2_5_k0_counterexample`, `not_theorem2_4`.
- **Theorem 2.5 (`\ref{t2}`, `main.tex:128–129`)**: repaired as `theorem2_5`, `theorem2_5_of_differentiable`, `theorem2_5_of_odd`, `theorem2_5_single`, witness `theorem2_5_nonvacuity`; literal `t ≠ -1` counterexample `not_theorem2_5`.
- **Remark 2.1 (`\ref{r1.1}`, `main.tex:130–132`, recovering Theorems C–D)**: `remark2_1_theoremC_meromorphic`, `remark2_1_theoremC_entire`, `remark2_1_theoremD_meromorphic`, `remark2_1_theoremD_entire`.
- **Remark 2.2 (`\ref{r1.1a}`, `main.tex:133–135`)**: `remark2_2`, `remark2_2_zeroSet_empty`, `remark2_2_finiteOrder_witness`.
- **Remarks 2.3–2.4 (`\ref{r1.2}`–`\ref{r1.3}`, `main.tex:136–139`, recovering Theorem E)**: `remark2_3_theoremE_pow`, `remark2_3_theoremE`, `remark2_4`.
- **Examples 2.1–2.2 (`main.tex:142–146`)**: `example2_1`, `example2_1_exists`, `example2_2`, `example2_2_exists`.
- **Section 3 lemmas (`main.tex:152–215`)**: `lemma2_1`, `lemma2_1_inv`, `lemma2_2_*`, `lemma2_3`, `lemma2_4`, `lemma2_4_poly`, `lemma2_5*`, `lemma2_6*`, `lemma2_7`, `lemma2_9`, `lemma2_10_of_order_zero`, `lemma2_10` (plus order-1 counterexample `erratum_lemma2_10_general_counterexample`, `not_lemma2_10_general`), `lemma2_11*`, `lemma2_13`, `lemma2_14*`, `lemma2_15_meromorphic`, `lemma2_15_entire_zero`, `lemma2_15_entire_repaired` (plus `k ≥ 1` counterexample `erratum_lemma2_15_entire_counterexample`, `not_lemma2_15_entire`), `lemma2_16_meromorphic`, `lemma2_16_entire`, `lemma2_16_entire_le`.
