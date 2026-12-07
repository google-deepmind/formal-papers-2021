# Minimal Surfaces in Three-Dimensional Kropina Minkowski Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On minimal surfaces immersed in three dimensional Kropina Minkowski
space* by Ranadip Gangopadhyay, Ashok Kumar, and Bankteshwar Tiwari (`arXiv:2102.05834`).

## Source & Attribution

- **Title**: *On minimal surfaces immersed in three dimensional Kropina Minkowski space*
- **Author(s)**: Ranadip Gangopadhyay, Ashok Kumar, Bankteshwar Tiwari
- **Copyright**: Copyright © 2021 Ranadip Gangopadhyay, Ashok Kumar, Bankteshwar Tiwari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.05834 (`arXiv:2102.05834v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization verifies every sound definition, proposition, and theorem in `arXiv:2102.05834`
(specifically Propositions 2.1, 2.2, and 4.1, repaired Theorem 2.1, the entire-domain form of
Remark 4.1, and Theorem 1.3 in full local and global generality) and formally **refutes** the
literal statements of **Theorem 1.1** and **Theorem 1.2** (together with the intermediate
ellipticity/boundedness claims in Section 4 Cases 1–2 and the proper-domain claim of Remark 4.1),
while also proving the sharp repaired theorems (the true Beltrami classification of minimal
surfaces of revolution and the entire-domain Bernstein theorems on $\mathbb{R}^2$); see
[Formalization Notes](#formalization-notes) for full derivations and repaired statements.

All declarations live in `namespace Papers.arxiv_2102_05834` and are verified under **standard
Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic
assumptions.

## Module Structure

- `Papers/arxiv_2102_05834.lean` — Umbrella module re-exporting all seven leaf modules.
- `Papers/arxiv_2102_05834/KropinaMetric.lean` — Conic Kropina norm and metric (`kropinaNorm`,
  `minkowskiKropina3`), strong convexity on the positive half-space cone, Proposition 2.1
  (`proposition_2_1_alphaBeta_bh_volume`), Proposition 2.2 (`proposition_2_2_pullback_kropina`),
  exact Busemann–Hausdorff volume density $4 C^3 / E$
  (`minkowskiBHJetDensity_minkowskiKropina3`), and the Shen mean curvature bridge
  (`isShenMinimalImmersionAt_minkowskiKropina3_iff_normal_sum`).
- `Papers/arxiv_2102_05834/GeneralPDE.lean` — Exact jet derivatives of the area element and
  Matsumoto factor (`eqn1`, `eqn3`), repaired Theorem 2.1 (`theorem_2_1_minimal_iff`,
  `theorem_2_1_minimal_iff_normal`), normal-vector agreement with `eq1`
  (`literalEq1LHS_eq_kropinaPDELHS_of_smul_normal`), and counterexample to the literal sign in
  `eq1` (`literalEq1_counterexample`).
- `Papers/arxiv_2102_05834/RevolutionDisproof.lean` — Exact revolution minimal-surface ODE
  (`isShenMinimalImmersionAt_revImmersion_iff`), cone solutions, refutations of Theorem 1.1
  (`refute_theorem_1_1_claimed_noncone_not_minimal`, `refute_theorem_1_1_negative_cone_omitted`),
  and standing-hypothesis non-vacuity (`theorem_1_1_standing_hypotheses_nonvacuous`).
- `Papers/arxiv_2102_05834/RevolutionClassification.lean` — Beltrami first integral
  (`revBeltramiIntegral_const_of_minimal`), complete cone classification at zero constant
  (`rev_cone_classification_of_beltrami_zero`), explicit non-cone minimal revolution surfaces
  (`exists_noncone_minimal_revImmersion`, `refute_theorem_1_1_true_noncone_not_paper_curve`), and
  radial graph profiles (`exists_radial_minimal_graph_profile`).
- `Papers/arxiv_2102_05834/MinimalGraphs.lean` — Proposition 4.1 minimal graph PDE
  (`proposition_4_1_graph_minimal_iff`), affine graphs, entire Eikonal rigidity for Remark 4.1
  (`remark_4_1_entire_eikonal_isAffine`), and the cone counterexample on $\mathbb{R}^2 \setminus \{0\}$
  (`remark_4_1_proper_domain_counterexample`).
- `Papers/arxiv_2102_05834/BernsteinGraphs.lean` — Section 4 Case 1/Case 2 refutations
  (`refute_sec4_case1_ellipticity_at_W2_eq_3`, `refute_sec4_case2_unbounded_as_W2_to_3`), clamped
  mean-curvature-type coefficients (`isMeanCurvatureTypeCoeffs_kropinaClampedMatrix`), radial
  graph counterexamples to literal Theorem 1.2 (`refute_theorem_1_2_cone_counterexample`,
  `refute_theorem_1_2_strictly_steep_radial_counterexample`), sharp repaired entire Bernstein
  theorems (`repaired_theorem_1_2_entire_strict_grad_bound`,
  `repaired_theorem_1_2_entire_boundary_grad_sq_eq_two`), and non-vacuity
  (`theorem_1_2_standing_hypotheses_nonvacuous`).
- `Papers/arxiv_2102_05834/TranslationSurfaces.lean` — Translation surface minimal PDE
  (`translationGraphFun_minimal_iff`), disproof and correction of `eqn5.24`–`eqn5.024`
  (`paper_eqn5_24_disproof`, `paper_eqn5_25_disproof`, `transK_div_transL_eq`,
  `hasDerivAt_transK_div_transL`), algebraic non-separability (`not_separable_transLambda_transMu`),
  and full proof of Theorem 1.3 locally on any connected open $U \subseteq \mathbb{R}^2$ and
  globally on $\mathbb{R}^2$ (`theorem_1_3_translation_local`, `theorem_1_3_translation_global`,
  `theorem_1_3_nonvacuous`).

## Paper-to-Lean Correspondence

| Paper Claim (`main.tex`) | Status | Primary Lean Declaration(s) |
| --- | --- | --- |
| Proposition 2.1 (``, `main.tex:82`) | Proved | `proposition_2_1_alphaBeta_bh_volume` |
| Proposition 2.2 (``, `main.tex:115`) | Proved | `proposition_2_2_pullback_kropina`, `isConicMinkowskiNormOn_pullback_minkowskiKropina3` |
| `eqn01` (`main.tex:153`) & `eqn3.01`–`eqn3.02` (`main.tex:140–147`) | Proved / Erratum logged | `minkowskiBHJetDensity_minkowskiKropina3`, `alphaBetaBHVolumeFactor_kropina_two` |
| Theorem 2.1 (``, `main.tex:125`, `eq1` at `128`, `eqn3` at `161`) | Repaired (`eq1` sign disproved) | `theorem_2_1_minimal_iff`, `jetPartialDeriv2_kropinaJetDensity`, `literalEq1_counterexample` |
| Theorem 1.1 (``, `main.tex:54`) & Section 3 (`main.tex:216–224`) | Refuted (+ repaired classification) | `refute_theorem_1_1_claimed_noncone_not_minimal`, `refute_theorem_1_1_negative_cone_omitted`, `refute_theorem_1_1_true_noncone_not_paper_curve`, `exists_noncone_minimal_revImmersion` |
| Proposition 4.1 (``, `main.tex:248`) | Proved | `proposition_4_1_graph_minimal_iff` |
| Remark 4.1 (`main.tex:283`) | Refuted on proper $U$; proved on $\mathbb{R}^2$ | `remark_4_1_proper_domain_counterexample`, `remark_4_1_entire_eikonal_isAffine` |
| Theorem 1.2 (``, `main.tex:58`) & Section 4 Cases 1–2 (`main.tex:306–339`) | Refuted (+ repaired entire theorems) | `refute_theorem_1_2_cone_counterexample`, `refute_theorem_1_2_strictly_steep_radial_counterexample`, `refute_sec4_case1_ellipticity_at_W2_eq_3`, `refute_sec4_case2_unbounded_as_W2_to_3`, `repaired_theorem_1_2_entire_strict_grad_bound`, `repaired_theorem_1_2_entire_boundary_grad_sq_eq_two` |
| Theorem 1.3 (``, `main.tex:62`) & `eqn5.24`–`eqn5.024` (`main.tex:474–483`) | Proved (+ algebra errata repaired) | `theorem_1_3_translation_local`, `theorem_1_3_translation_global`, `paper_eqn5_24_disproof`, `paper_eqn5_25_disproof` |

## Formalization Notes

The following mathematical discrepancies were identified while formalizing
`main.tex` (*On minimal surfaces immersed in three dimensional
Kropina Minkowski space*, by Ranadip Gangopadhyay, Ashok Kumar, and Bankteshwar Tiwari,
`arXiv:2102.05834`). Each discrepancy is verified with a formal counterexample (along with
standing-hypothesis non-vacuity proofs where applicable) and, where applicable, a repaired statement
under standard Lean axioms in `namespace Papers.arxiv_2102_05834`.

---

### 1. Theorem 1.1 (``, `main.tex:54`) and Section 3 ODE (`main.tex:216`, `main.tex:220`) — Literal Statement Admits Counterexamples

- **Source statement**: Theorem 1.1 (`main.tex:54`) claims that a smooth surface of revolution
  $\varphi(x^1, x^2) = (f(x^1)\cos x^2, f(x^1)\sin x^2, x^1)$ with $f > 0$ in the 3D Kropina
  Minkowski space $(\mathbb{R}^3, \alpha^2 / (b\,dx^3))$ ($b > 0$) is minimal if and only if either
  $f(x^1) = \tfrac{1}{\sqrt{2}} x^1 + c$ (an open cone) or $x^1 = (-f^{2/3} - 2a)\sqrt{a - f^{2/3}} + d$.
- **Source of the error**: Substituting the exact Section 3 derivatives (`main.tex:193–212`) into
  the minimal surface PDE (`kropinaPDELHS_revImmersion`) produces
  $$-2 b^4 f^5 \bigl[3 f (1 + 2 f'^2) f'' + (2 f'^2 - 1)(1 + f'^2)\bigr] = 0.$$
  At `main.tex:216`, the coefficient of $f f'^2 f''$ was simplified with the wrong sign (yielding
  $-6 f f'^2 f''$ instead of $+6 f f'^2 f''$), producing the incorrect factored ODE
  $(1 - 2 f'^2)(1 + 3 f f'' + f'^2) = 0$. In addition, at `main.tex:220`, solving $1 - 2 f'^2 = 0$
  dropped the negative root $f'(x^1) = -\tfrac{1}{\sqrt{2}}$.
- **Formal disproofs & non-vacuity** (standard Lean axioms):
  - `Papers.arxiv_2102_05834.refute_theorem_1_1_claimed_noncone_not_minimal`: every smooth
    positive curve satisfying the paper's non-cone equation fails to be Shen-minimal at every point.
  - `Papers.arxiv_2102_05834.refute_theorem_1_1_negative_cone_omitted`: the open cone
    $f(x^1) = -\tfrac{1}{\sqrt{2}} x^1 + c$ is Shen-minimal on any interval where $f > 0$.
  - `Papers.arxiv_2102_05834.refute_theorem_1_1_true_noncone_not_paper_curve`: there exist smooth
    positive non-cone Shen-minimal surfaces of revolution not in the paper's claimed family.
  - `Papers.arxiv_2102_05834.theorem_1_1_standing_hypotheses_nonvacuous`: confirms the standing
    hypotheses are jointly satisfiable.
- **True characterization**: The exact ODE admits the Beltrami first integral
  $I(f, f') = f (1 - 2 f'^2) \sqrt{1 + f'^2} = \mathrm{const}$
  (`Papers.arxiv_2102_05834.revBeltramiIntegral_const_of_minimal`). When the constant is $0$, $f$ is one of the two open
  cones $f(x^1) = \pm \tfrac{1}{\sqrt{2}} x^1 + c$ (`Papers.arxiv_2102_05834.rev_cone_classification_of_beltrami_zero`);
  when nonzero, it gives a smooth parametric non-cone minimal family
  (`Papers.arxiv_2102_05834.exists_noncone_minimal_revImmersion`).
- **Downstream results not formalized**: none (Sections 4 and 5 are independent of Theorem 1.1).

---

### 2. Theorem 1.2 (``, `main.tex:58`), Remark 4.1 (`main.tex:283`), and Section 4 Cases 1–2 (`main.tex:306–339`) — Literal Statement Admits Counterexamples on Proper Domains

- **Source statement**: Theorem 1.2 (`main.tex:58`) asserts that any minimal graph of a smooth
  function $f : U \subset \mathbb{R}^2 \to \mathbb{R}$ satisfying $f_{x_1}^2 + f_{x_2}^2 \ge 2$
  is a plane. Remark 4.1 (`main.tex:283`) similarly asserts that constant $W^2 = 1 + |\nabla f|^2$
  forces $f$ to be affine. The Section 4 proof introduces a piecewise coefficient matrix $a_{\epsilon\eta}$
  (`eqn3.1`, `main.tex:303`) and asserts that it satisfies the mean-curvature-type ellipticity
  inequality (`eqn4.03`) at $W^2 = 3$ (Case 1, `main.tex:306`) and uniformly on $W^2 > 3$
  (Case 2, `main.tex:307–339`).
- **Source of the errors**:
  1. **Proper-domain failure**: Simon's Bernstein theorem applies only to *entire* graphs on
     $\mathbb{R}^2$, not proper open subsets $U \subset \mathbb{R}^2$. Even on a connected convex
     open ball $U \subset \mathbb{R}^2 \setminus \{0\}$, the smooth cone graph
     $f(x) = \sqrt{2}\,\|x\|$ satisfies $|\nabla f|^2 = 2$ and the minimal graph PDE everywhere
     without being affine; likewise, on a connected convex open ball inside an annulus in
     $\mathbb{R}^2 \setminus \{0\}$, there exist smooth non-affine minimal radial graphs satisfying
     a uniform strict bound $|\nabla f|^2 > 3$ (so $W^2 > 4$).
  2. **Case 1 ($W^2 = 3$)**: At $W^2 = 3$, $a_{\epsilon\eta} = 6 f_{x^\epsilon} f_{x^\eta} / 3$
     is rank 1, hence singular (vanishing on $\xi \perp \nabla f$) and not elliptic.
  3. **Case 2 ($W^2 > 3$)**: In `eqn5.11` (`main.tex:335`), the denominator contains the factor
     $(W^2 - 3)$ which vanishes as $W^2 \to 3^+$, so the ellipticity ratio diverges to $+\infty$
     along $\xi \parallel \nabla f$ as $|\nabla f|^2 \to 2^+$; no finite constant $\mathcal{C}$
     exists uniformly on $W^2 > 3$.
- **Formal disproofs & non-vacuity** (standard Lean axioms):
  - `Papers.arxiv_2102_05834.refute_theorem_1_2_cone_counterexample`: on a connected convex open
    ball $U \subset \mathbb{R}^2 \setminus \{0\}$, $f(x) = \sqrt{2}\,\|x\|$ is smooth, Shen-minimal,
    satisfies $\|\nabla f\|^2 = 2$, and is not affine.
  - `Papers.arxiv_2102_05834.refute_theorem_1_2_strictly_steep_radial_counterexample`: on a
    connected convex open ball in $\mathbb{R}^2 \setminus \{0\}$, a smooth non-affine Shen-minimal
    radial graph satisfies $\|\nabla f\|^2 > 3$.
  - `Papers.arxiv_2102_05834.refute_sec4_case1_ellipticity_at_W2_eq_3`: the coefficient matrix at
    $W^2 = 3$ is rank 1 and not positive definite.
  - `Papers.arxiv_2102_05834.refute_sec4_case2_unbounded_as_W2_to_3`: the ellipticity ratio
    diverges as $W^2 \to 3^+$.
  - `Papers.arxiv_2102_05834.remark_4_1_proper_domain_counterexample`: constant $\|\nabla f\|^2$
    on $\mathbb{R}^2 \setminus \{0\}$ does not force $f$ to be affine.
  - `Papers.arxiv_2102_05834.theorem_1_2_standing_hypotheses_nonvacuous`: confirms the standing
    hypotheses are jointly satisfiable.
- **Sharp repaired entire-domain theorems** (on all of $\mathbb{R}^2$):
  - `Papers.arxiv_2102_05834.repaired_theorem_1_2_entire_strict_grad_bound`: every entire $C^2$
    Shen-minimal graph $f : \mathbb{R}^2 \to \mathbb{R}$ with a uniform strict gradient lower bound
    $\|\nabla f\|^2 \ge m > 2$ is affine (proved via Simon's theorem on the clamped operator
    `kropinaClampedMatrix (m + 1)`).
  - `Papers.arxiv_2102_05834.repaired_theorem_1_2_entire_boundary_grad_sq_eq_two` and
    `Papers.arxiv_2102_05834.remark_4_1_entire_eikonal_isAffine`: every entire $C^2$ function
    $f : \mathbb{R}^2 \to \mathbb{R}$ with constant $\|\nabla f\|^2 = k$ (in particular $k = 2$)
    is affine.
- **Downstream results not formalized**: none (Section 5 is independent of Theorem 1.2).

---

### 3. Theorem 2.1 (``, `eq1` at `main.tex:128–130`) — Repairable Sign/Factor Discrepancy

- **Source statement**: Equation `eq1` (`main.tex:130`) prints the coefficient of
  $C_{i\epsilon} C_{j\eta}$ as $-6 C E^2$ inside the parenthesized PDE, whereas the proof's own
  second-derivative identity `eqn3` (`main.tex:164`) correctly gives the term
  $+(12 C / E)\,\frac{\partial C}{\partial z^i_\epsilon} \frac{\partial C}{\partial z^j_\eta}$,
  which after factoring out the common overall prefactor $2 C / E^3$ yields
  $+6 E^2 C_{i\epsilon} C_{j\eta}$ (so `eq1` both flipped the sign and inserted a spurious factor
  of $C$).
- **Impact**: When the variation vector $v$ is normal to the surface (as in Sections 3, 4, and 5),
  $\sum_i C_{i\epsilon} v^i = 0$ identically, so the $C_{i\epsilon} C_{j\eta}$ term drops out and
  `eq1` agrees with the exact PDE (`literalEq1LHS_eq_kropinaPDELHS_of_smul_normal`). For a general
  vector $v \in \mathbb{R}^3$ (as quantified in Theorem 2.1), `eq1` differs from the exact PDE by
  $6(C + 1) E^2 (\sum_i C_{i\epsilon} v^i)(\sum_{j,\eta} C_{j\eta} \varphi^j_{\epsilon\eta})$
  (`kropinaPDELHS_sub_literalEq1LHS`).
- **Formal counterexample & repair**:
  - Counterexample on a minimal cone with a tangent variation vector $v$:
    `Papers.arxiv_2102_05834.literalEq1_counterexample`.
  - Exact `eqn3` and repaired Theorem 2.1: `Papers.arxiv_2102_05834.jetPartialDeriv2_kropinaJetDensity`,
    `Papers.arxiv_2102_05834.theorem_2_1_minimal_iff`,
    `Papers.arxiv_2102_05834.theorem_2_1_minimal_iff_normal`.

---

### 4. Section 2 Busemann–Hausdorff Integral Factor (`eqn3.01` at `main.tex:140` and `eqn3.02` at `main.tex:146`) — Repairable Intermediate Discrepancy

- **Source statement**: In `eqn3.01` (`main.tex:140–144`), evaluating the full-range $[0, \pi]$
  ratio $\bigl(\int_0^\pi dt\bigr) / \bigl(\int_0^\pi (b' \cos t)^2\,dt\bigr)$ gives
  $\pi / (\pi b'^2 / 2) = 2 / b'^2$ (`alphaBetaBHVolumeFactor_kropina_two`), whereas the printed
  right-hand side is $4 / b'^2$. The factor $4 / b'^2$ is indeed the exact Busemann–Hausdorff
  density for the conic Kropina metric on the positive half-space $\beta > 0$, because the
  indicatrix is a single ball of radius $b' / 2$ (covering $t \in [0, \pi / 2]$ rather than
  $[0, \pi]$) of area $\pi (b'/2)^2 = \pi b'^2 / 4$ (`busemannHausdorffSigma_kropinaNorm_two`).
  Furthermore, `eqn3.02` (`main.tex:146–148`) writes the expression for
  $\mathrm{vol}(B^n)\,\sigma_F$ in place of
  $\mathrm{vol}(D^n_x) = \mathrm{vol}(B^n) / \sigma_F$, before recovering the exact
  density $\mathcal{F}(x, z) = 4 C^3 / E$ in `eqn01` (`main.tex:153`).
- **Formalization**: Both the exact conic Busemann–Hausdorff volume density
  (`busemannHausdorffSigma_kropinaNorm_two`, `minkowskiBHJetDensity_minkowskiKropina3`) and the
  literal full-range integral evaluation (`alphaBetaBHVolumeFactor_kropina_two`) are proved in
  `KropinaMetric.lean`.

---

### 5. Section 5 Intermediate Algebra (`eqn5.24` at `main.tex:475`, `eqn5.25` at `main.tex:479`, `eqn5.024` at `main.tex:483`) — Repairable Intermediate Discrepancy

- **Source statement**: From `eqn5.201`–`eqn5.202` ($K(p) = \tfrac{1}{2} p^3 + p^2 + 2p$,
  $L(p) = \tfrac{1}{2} p^2 - 2p - 4$), the paper writes
  - `eqn5.24` (`main.tex:475`): $K / L = p + (4p^2 + 12p)/(p^2 - 4p - 8)$ (the exact polynomial
    division is $K / L = p + 6 + (36p + 48)/(p^2 - 4p - 8) = p + (6p^2 + 12p)/(p^2 - 4p - 8)$), and
  - `eqn5.25` (`main.tex:479`): $(K/L)' = 1 - 4(p^2 + 34p + 12)/(p^2 - 4p - 8)^2$ (the exact
    derivative is $1 - 12(3p^2 + 8p + 8)/(p^2 - 4p - 8)^2$, and even differentiating the paper's
    incorrect `eqn5.24` yields a different numerator).
- **Impact**: Theorem 1.3 (``, `main.tex:62`) remains **unconditionally true** (both
  locally on any connected open $U \subseteq \mathbb{R}^2$ and globally on $\mathbb{R}^2$).
- **Formal counterexamples & repairs**:
  - `Papers.arxiv_2102_05834.paper_eqn5_24_disproof`,
    `Papers.arxiv_2102_05834.paper_eqn5_25_disproof`,
    `Papers.arxiv_2102_05834.transK_div_transL_eq`,
    `Papers.arxiv_2102_05834.hasDerivAt_transK_div_transL`.
  - Complete proof of Theorem 1.3: `Papers.arxiv_2102_05834.theorem_1_3_translation_local` and
    `Papers.arxiv_2102_05834.theorem_1_3_translation_global`.
