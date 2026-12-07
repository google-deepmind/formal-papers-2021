# A Homeomorphism Theorem for Sums of Translates (`arXiv:2112.11029v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész,
*A homeomorphism theorem for sums of translates* (`arXiv:2112.11029v3`, compiled source
`homeo-arxiv-revision-final.tex`).

## Source & Attribution

- **Title**: *A homeomorphism theorem for sums of translates*
- **Author(s)**: Bálint Farkas, Béla Nagy, Szilárd Gy. Révész
- **Copyright**: Copyright © 2021 Bálint Farkas, Béla Nagy, Szilárd Gy. Révész (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11029 (`arXiv:2112.11029v3`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and
  examples across Sections 1–10 of `arXiv:2112.11029v3` are formalized in full with zero `sorry`s
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including Examples
  8.1–8.3, Videnskii's theorem (Theorem 9.1), abstract and trigonometric moving-node Lagrange and
  Hermite--Fejér interpolation (Subsections 9.1–9.4), Bojanov's classical and generalized extremal
  theorems (Theorems 10.1–10.2), the intertwining theorem (Theorem 10.3), and the Chebyshev
  corollary (Corollary 10.4, formalized with the tacit distinctness hypothesis `x ≠ y`).
- **Namespace**: All declarations are placed in `namespace Papers.arxiv_2112_11029` and exported by
  `Papers/arxiv_2112_11029.lean`.
- **Minor statement adjustments**: Minor statement discrepancies observed in `arXiv:2112.11029v3`
  are documented with formal counterexamples and sharp repaired statements under
  `## Formalization Notes` below.

## Module Map

| Module | Source sections & main results |
|---|---|
| `Papers/arxiv_2112_11029.lean` | Top-level umbrella exporting all 18 modules. |
| `Kernel.lean` | Sections 2 & 5: one-sided derivatives of concave functions, kernel functions (`IsKernelFunction`), `kernelExt`, monotonicity, strict monotonicity, singularity, strict concavity, and `(PM_c)` (`SatisfiesPM`). |
| `Defs.lean` | Section 2: external `n`-field functions (`IsFieldFunction`), open/closed simplices (`openSimplex`, `closedSimplex`), extended nodes and node intervals, sum-of-translates `F` (`sumTranslates`), interval maxima `m_j` (`intervalMaxEReal`, `intervalMax`), regularity set `Y` (`regularitySet`, `regularitySetOfSet`), and difference map `Φ` (`diffFun`). |
| `BasicProps.lean` | Sections 3 & 4: Lemmas 3.1–3.4 (`lem:preZ0`, `lem:preZ`, `lem:mjcont2`, `lem:Zq`), Remarks 3.5–3.6, openness and path-connectedness of `Y` (Proposition 4.1, `prop:Yconn`), and properness of `Φ` (Proposition 4.2, `prop:proper`). |
| `LipschitzDeriv.lean` | Section 5: local Lipschitz continuity of `m_j` and `Φ` (Proposition 5.1, `prop:Lipschitz`), Demyanov's directional derivative formula (Lemma 5.2, `lem:Demyanov-formula`), repaired derivative estimates (Corollary 5.3, `cor:derivative`, with counterexamples), and Remark 5.4 (`rem:demyanov`). |
| `Homeomorphism.lean` | Sections 6, 2, 1 & 4: diagonally `c`-dominant matrices (`lem:cdiagdom`, `lem:cdomconv`), Clarke generalized Jacobian and inverse theorem bridge (`def:Clarke`, `thm:clarke`, Proposition 6.1 `prop:homeo2`), Ho's global homeomorphism theorem (`thm:ho`), Theorem 2.1 (`thm:homeo3`), Corollary 2.2 (`cor:homeo3`), homeomorphism and simple connectivity of `Y` (remark after `prop:Yconn`), and Theorem 1.1 (`thm:null`). |
| `Periodic.lean` | Section 7: endpoint singularity conditions `(∞_+)`/`(∞_-)`, periodic/torus homeomorphism theorem under `(PM_0)` (Theorem 7.1 `thm:periodic`, Lemmas 7.3–7.4, Remark 7.2), and cusp-field homeomorphism theorem (Theorem 7.5 `thm:Jinftyprime`, Lemma 7.6). |
| `Examples.lean` | Section 8: Example 8.1 (locally bi-Lipschitz non-differentiable `Φ`), Example 8.2 (discontinuity and non-surjectivity without singularity), and Example 8.3 (non-injectivity without monotonicity/`(PM_c)`). |
| `VidenskiiSystem.lean` | Section 9: Videnskii–Chebyshev systems, monomial instance, open convex parameter domain, interpolating coefficients, and counterexamples for `thm:vid`. |
| `VidenskiiNodes.lean` | Section 9: node-map continuity, local injectivity, and boundary/properness analysis for Videnskii's theorem. |
| `Videnskii.lean` | Section 9: repaired Theorem 9.1 (`thm:vid`, moving-node interpolation for Videnskii–Chebyshev systems), all-interior special case, and monomial specialization. |
| `InterpolationFactors.lean` | Subsection 9.1: log-concave base factors, `(PM_c)` derivative characterization, discrete-field regularity (`rem:absint`), and Remark 9.5 helpers. |
| `InterpolationLagrange.lean` | Subsection 9.1: repaired Theorem 9.2 (`thm:abstint`), Sign-restricted and Bojanov–Lagrange remarks, Theorem 9.6 (`thm:abstint2`), and formal counterexamples. |
| `InterpolationTrigLagrange.lean` | Subsection 9.2: trigonometric moving-node Lagrange interpolation (Theorem 9.7, `trigonometric_lagrange_interpolation` and natural-exponent / `< 1`-period variants). |
| `InterpolationHermiteFejer.lean` | Subsection 9.3: `logField`, Mycielski–Paszkowski theorem (Theorem 9.8 `thm:eredetiMP`), abstract Hermite--Fejér theorem (Theorem 9.9 `thm:abstrMP`), Remark 9.10 (`rem:abstMP`, all five parts), weighted algebraic Hermite--Fejér theorem (Theorem 9.11 `thm:weightedMP`), and counterexamples. |
| `InterpolationTrigHermiteFejer.lean` | Subsection 9.4: abstract periodic/trigonometric moving-node Hermite--Fejér theorem (Theorem 9.12), weighted trigonometric corollary (Corollary 9.13, parts (a), (b), and even-degree trigonometric-polynomial periodicity), and counterexamples. |
| `Preview.lean` | Section 10: Intertwining Theorem (Theorem 10.3 `thm:Intertwining`) and Chebyshev extremal corollary (Corollary 10.4 `cor:Chebyshev`, formalized with the tacit distinctness hypothesis `x ≠ y`). |
| `BojanovGeneral.lean` | Section 10: generalized weighted Bojanov extremal theorem (Theorem 10.2 `thm:BojanovGeneral`). |
| `Bojanov.lean` | Section 10: classical Bojanov theorem on `[a, b]` (Theorem 10.1 `thm:bojanov`). |

## Formalization Notes

The items below record minor, repairable mathematical discrepancies observed in compiled statements
of `arXiv:2112.11029v3` (`homeo-arxiv-revision-final.tex`). In each
case, we formalize a concrete counterexample under standard Lean axioms together with the sharp
repaired theorem and all downstream consequences.

### 1. Corollary 5.3 (`cor:derivative`, `homeo-arxiv-revision-final.tex:710-728`)

- **Index slip (`K_j` vs. `K_i`)**: Three displayed inequalities and the final inline formula of
  Corollary 5.3 write `K_j` instead of `K_i` (false as stated, since the second displayed
  inequality and the proof write `K_i`, and for `j = 0` no `K_0` exists; refuted by counterexample
  and proved in repaired form).
  - Counterexample: `Papers.arxiv_2112_11029.counterexample_corollary_derivative_index_typo`
    (`LipschitzDeriv.lean`).
  - Repaired statements: `Papers.arxiv_2112_11029.corollary_partialDini_bounds_zLimitSet`,
    `Papers.arxiv_2112_11029.corollary_partialDini_bounds_singleton`, and
    `Papers.arxiv_2112_11029.hasPartialDerivAt_intervalMax_of_singleton`.
- **Componentwise vs. Fréchet differentiability**: In the final sentence of Corollary 5.3, when
  `Z_j(y) = {z_j}`, differentiability of a single kernel `K_i` at `z_j - y_i` implies existence of
  the `i`-th coordinate derivative of `m_j` at `y`, not full (Fréchet) differentiability of `m_j`
  at `y` (which requires every `K_r`, `r = 1, ..., n`, to be differentiable at `z_j - y_r`;
  refuted as stated by counterexample and proved in both repaired forms).
  - Counterexample: `Papers.arxiv_2112_11029.counterexample_corollary_derivative_not_fderiv`
    (`LipschitzDeriv.lean`).
  - Repaired statements: `Papers.arxiv_2112_11029.hasPartialDerivAt_intervalMax_of_singleton` and
    `Papers.arxiv_2112_11029.hasFDerivAt_intervalMax_of_singleton`.

### 2. Theorem 9.1 (`thm:vid`, `homeo-arxiv-revision-final.tex:1460-1487`)

- **Strict positivity condition on interpolation values (`v_j > 0`)**: The literal statement of
  Theorem 9.1 is false as stated because it allows arbitrary real `v_j` without requiring `v_j > 0`,
  whereas `v_j = 0` or `v_j ≤ 0` breaks existence/uniqueness of the alternating extremal polynomial
  (refuted by formal counterexamples and proved in the sharp repaired statement).
  - Counterexamples: `Papers.arxiv_2112_11029.videnskii_counterexample_zero_values`,
    `Papers.arxiv_2112_11029.videnskii_counterexample_nonpositive_values` (`VidenskiiSystem.lean`).
- **Derivative zero-count bound (`n` on `[a, b]` vs. `n - 1` on `(a, b)`)**: The literal statement of
  Theorem 9.1 is false as stated under the assumption that every non-constant linear combination has
  derivative with at most `n` zeros on `[a, b]`, which allows a non-Chebyshev derivative system
  (e.g., `1, x^3, x^4` on `[-1, 1]` for `n = 2` with `v = (1, 1, 3)`) where uniqueness fails; the
  sharp repaired hypothesis is at most `n - 1` zeros on `(a, b)` (refuted by counterexample and
  proved in full).
  - Counterexample: `Papers.arxiv_2112_11029.videnskii_counterexample_deriv_n_zeros`
    (`VidenskiiSystem.lean`).
- **Index range typo in the `i = 1, r = n - 1` special case**: Line 1486 writes `P'(ξ_k) = 0` for
  `1 ≤ k ≤ n`, whereas `ξ_n = b` is an endpoint where `P'(b)` need not vanish (false as stated;
  refuted by counterexample, with the repaired statement proved for the intended range `1 ≤ k ≤ n - 1`).
  - Counterexample: `Papers.arxiv_2112_11029.videnskii_counterexample_all_interior_index_typo`
    (`VidenskiiSystem.lean`).
- **Repaired statements**: `Papers.arxiv_2112_11029.videnskii_moving_node_interpolation`,
  `Papers.arxiv_2112_11029.videnskii_moving_node_all_interior`, and
  `Papers.arxiv_2112_11029.videnskii_moving_node_monomials` (`Videnskii.lean`).

### 3. Theorem 9.2 (`thm:abstint`, `homeo-arxiv-revision-final.tex:1496-1508`) & Remark 9.5 (`rem:absint`, `:1566`)

- **Right-continuity of `L_i` at `0` (`lim_{t ↓ 0} L_i(t) = 0`)**: The literal statement of Theorem 9.2
  is false as stated because assuming only `L_i(0) = 0` and log-concavity on `[0, 1]` permits a jump
  discontinuity at `0` (such as `L(t) = exp t` for `t > 0`, `L(0) = 0`) for which `log ∘ L_i` is not
  singular and existence fails (refuted by counterexample and proved in the sharp repaired statement).
  - Counterexample: `Papers.arxiv_2112_11029.abstint_counterexample_discontinuous_at_zero`
    (`InterpolationLagrange.lean`).
- **Boundary vanishing at `1` when `η_0 = 0` and `η_n = 1`**: Even when `L_i` is strictly
  log-concave, continuous at `0` with `L_i(0) = 0`, and satisfies `(log(L_i(t) / L_i(1 - t)))' ≥ c > 0`,
  if `L_i(1) = 0` and `η_n - η_0 = 1` then existence fails as stated (e.g., `L(t) = t (1 - t) exp(2 t)`
  on `[0, 1]`, `η = ![0, 1]`, `α = ![1, 100]` yields `G(1)/G(0) = exp(2 - 4 y_1) < e^2 < 100`;
  refuted by counterexample, with the sharp repaired condition `η_n - η_0 < 1 ∨ ∀ i, 0 < L_i(1)` proved).
  - Counterexample: `Papers.arxiv_2112_11029.abstint_counterexample_vanishing_at_one`
    (`InterpolationLagrange.lean`).
- **Subscript typo in Remark 9.5 (`rem:absint`, line 1566)**: The display writes
  `η_0 < y_1 < η_2 < ... < y_n < η_n` instead of `η_0 < y_1 < η_1 < ... < y_n < η_n`.
- **Repaired statement**: `Papers.arxiv_2112_11029.abstract_logConcave_interpolation`
  (`InterpolationLagrange.lean`).

### 4. Theorem 9.6 (`thm:abstint2`, `homeo-arxiv-revision-final.tex:1649-1661`)

- **Right-continuity at `0` and strict log-concavity on `(0, 1)`**: The literal statement of
  Theorem 9.6 is false as stated under `(PM_0)` (rather than `(PM_c)` with `c > 0`), because the
  periodic homeomorphism theorem requires strictly concave kernels, i.e., strict log-concavity of
  `L_i` on `(0, 1)`, in addition to `lim_{t ↓ 0} L_i(t) = 0` (without strict log-concavity,
  piecewise-linear log-concave factors fail uniqueness; refuted by counterexample and proved in the
  sharp repaired statement).
  - Counterexample: `Papers.arxiv_2112_11029.abstint2_counterexample_not_strictly_logConcave`
    (`InterpolationLagrange.lean`).
  - Repaired statement: `Papers.arxiv_2112_11029.abstract_logConcave_interpolation_periodic`
    (`InterpolationLagrange.lean`).

### 5. Theorem 9.9 (`thm:abstrMP`, `homeo-arxiv-revision-final.tex:1732-1747`)

- **Right-continuity of `L_i` at `0` (`lim_{t ↓ 0} L_i(t) = 0`)**: As in Theorem 9.2, the literal
  statement of Theorem 9.9 is false as stated when assuming only `L_i(0) = 0` and log-concavity, which
  permits a discontinuity at `0`, causing `log ∘ L_i` to fail singularity and breaking existence
  (refuted by counterexample and proved in the sharp repaired statement).
  - Counterexample: `Papers.arxiv_2112_11029.abstrMP_counterexample_discontinuous_at_zero`
    (`InterpolationHermiteFejer.lean`).
  - Repaired statement: `Papers.arxiv_2112_11029.abstract_hermiteFejer_interpolation`
    (`InterpolationHermiteFejer.lean`).

### 6. Theorem 9.11 (`thm:weightedMP`, `homeo-arxiv-revision-final.tex:1809-1829`)

- **Global interval maximality (`IsMaxOn`) for uniqueness**: The literal statement of Theorem 9.11 is
  false as stated when requiring only the one-sided derivative conditions `(w p)'_-(z_j) ≥ 0` and
  `(w p)'_+(z_j) ≤ 0`, which alone admit spurious stationary points that are not global maxima on
  `[y_j, y_{j+1}]`, violating uniqueness of `(C, y)` (refuted by counterexample and proved under `IsMaxOn`
  in the repaired statement).
  - Counterexample: `Papers.arxiv_2112_11029.weightedMP_local_extrema_not_unique`
    (`InterpolationHermiteFejer.lean`).
- **Sign-exponent index typo (line 1827)**: For integer exponents `ν_1, ..., ν_n`, the displayed
  equation in Theorem 9.11 writes `w(z_j) p(z_j) = (-1)^{∑_{k=j}^n ν_k} α_j` for `j = 0, ..., n`
  (false as stated, since at `z_j ∈ (y_j, y_{j+1})` the negative factors `(z_j - y_k)` occur precisely
  for `k ≥ j + 1`, so the exponent is `∑_{k=j+1}^n ν_k`, i.e., `j.1 ≤ k.1` in 0-based `Fin n`
  indexing; refuted by counterexample and proved in the repaired statement).
  - Counterexample: `Papers.arxiv_2112_11029.weightedMP_sign_typo_counterexample`
    (`InterpolationHermiteFejer.lean`).
- **Repaired statements**: `Papers.arxiv_2112_11029.weighted_mycielski_paszkowski_interpolation`
  and `Papers.arxiv_2112_11029.weighted_mycielski_paszkowski_interpolation_nat`
  (`InterpolationHermiteFejer.lean`).

### 7. Theorem 9.12 (Subsection 9.4, `homeo-arxiv-revision-final.tex:1839-1851`)

- **Boundary and regularity hypotheses (`lim_{t ↓ 0} L_i(t) = 0`, symmetry/`(PM_0)`, strict log-concavity, and `w(0) = w(1) = 0`)**:
  The literal statement of Theorem 9.12 (Subsection 9.4) is false as stated without right-continuity of
  `L_i` at `0`, evenness / the `(PM_0)` derivative condition, strict log-concavity on `(0, 1)`, and
  endpoint vanishing `w(0) = w(1) = 0` (upper semicontinuity plus `lim_{t ↓ 0} w(t) = lim_{t ↑ 1} w(t) = 0`
  allows positive jumps at `0` and `1`; refuted by four counterexamples and proved in full in the sharp
  repaired statements). Line 1840 also writes `j = 0, 1, ..., n` for `L_j(0) = L_j(1) = 0` although
  only `L_1, ..., L_n` are introduced.
  - Counterexamples (`InterpolationTrigHermiteFejer.lean`):
    - `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_discontinuous_at_zero`
    - `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_not_symmetric_or_PM0`
    - `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_not_strictly_logConcave`
    - `Papers.arxiv_2112_11029.trigAbstrMP_counterexample_nonzero_weight_at_endpoints`
  - Repaired statements: `Papers.arxiv_2112_11029.abstract_trig_hermiteFejer_interpolation` and
    `Papers.arxiv_2112_11029.abstract_periodic_even_hermiteFejer_interpolation`.

### 8. Corollary 9.13 (Subsection 9.4, `homeo-arxiv-revision-final.tex:1859-1880`)

- **Part (a): global interval maximality (`IsMaxOn`) for uniqueness**: Requiring only
  `(w S)'(z_j) = 0` without `IsMaxOn` on `[y_j, y_{j+1}]` admits spurious non-global stationary
  points, breaking uniqueness of `(C, y)` (false as stated; refuted by counterexample and proved
  under `IsMaxOn` in the repaired statement).
  - Counterexample: `Papers.arxiv_2112_11029.trigWeightedMP_local_extrema_not_unique`
    (`InterpolationTrigHermiteFejer.lean`).
- **Part (b): sign-exponent index typo (line 1876)**: As in Theorem 9.11, line 1876 writes
  `w(z_j) T(z_j) = (-1)^{∑_{k=j}^n ν_k} α_j` instead of `(-1)^{∑_{k=j+1}^n ν_k} α_j` (in 0-based
  `Fin n`, `j.1 ≤ k.1`; false as stated, refuted by counterexample, and proved in the repaired statement).
  - Counterexample: `Papers.arxiv_2112_11029.trigWeightedMP_sign_typo_counterexample`
    (`InterpolationTrigHermiteFejer.lean`).
- **Repaired statements**: `Papers.arxiv_2112_11029.trig_weighted_hermiteFejer_interpolation`,
  `Papers.arxiv_2112_11029.trig_weighted_hermiteFejer_interpolation_nat`, and
  `Papers.arxiv_2112_11029.trig_prod_sin_pow_periodic_of_even`.
