# Piercing All Translates of a Set of Axis-Parallel Rectangles (`arXiv:2106.07459`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Piercing All Translates of a Set of Axis-Parallel Rectangles*
by Adrian Dumitrescu and Josef Tkadlec (`arXiv:2106.07459`), proved unconditionally with zero
`sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Piercing All Translates of a Set of Axis-Parallel Rectangles*
- **Author(s)**: Adrian Dumitrescu, Josef Tkadlec
- **Copyright**: Copyright © 2021 Adrian Dumitrescu, Josef Tkadlec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07459 (`arXiv:2106.07459v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite family $\mathcal{F}$ of axis-parallel rectangles in $\mathbb{R}^2$, a point set
$P \subset \mathbb{R}^2$ is $\mathcal{F}$-piercing if every translate of every rectangle in
$\mathcal{F}$ contains at least one point of $P$. The translative piercing density
$\pi_T(\mathcal{F})$ (resp. lattice piercing density $\pi_L(\mathcal{F})$) is the infimum of the
asymptotic lower density over all $\mathcal{F}$-piercing point sets (resp. lattices).

All compiled definitions, lemmas, claims, theorems, and corollaries of `arXiv:2106.07459` are
formalized in Lean 4 on canonical `Mathlib` (`EuclideanSpace ℝ (Fin 2)`, `MeasureTheory.volume`,
`IsZLattice`, `ZSpan.fundamentalDomain`, `Real.goldenRatio`) and `Cslib` (`TimeM`) carriers, under
`namespace Papers.arxiv_2106_07459`.

## Modules

- `Papers/arxiv_2106_07459.lean`: package entry point re-exporting all submodules.
- `Papers/arxiv_2106_07459/Defs.lean`: Euclidean plane carrier `Plane`, `AxisRect`, Definitions 1–3
  (`IsPiercing`, `density`/`upperDensity`/`lowerDensity`, `IsLattice`, `piercingDensity`,
  `latticePiercingDensity`), piercing–covering duality (`isCovering_iff_isPiercing_neg`),
  coordinate-swap symmetries, and `LatticeBasis`.
- `Papers/arxiv_2106_07459/LatticeDensity.lean`: covolume-to-density theorem for 2D lattices,
  general area lower bound (`lowerDensity_ge_inv_volume_of_isPiercing`), single-rectangle and
  domination identities, anisotropic scaling reduction (`piercingDensity_scale_pair`,
  `latticePiercingDensity_scale_pair`), and the counterexample `scaling_formula_counterexample`.
- `Papers/arxiv_2106_07459/TwoRectanglesLattices.lean`: explicit piercing lattices `Λ₁`, `Λ₂`, `Λ₃`
  (`lattice1`, `lattice2`, `lattice3`) with area formulas and piercing proofs.
- `Papers/arxiv_2106_07459/TwoRectangles.lean`: zone decomposition (`zoneSet`, `regionX`, `regionW`),
  Claims 1–3 (`claim1`, `claim2`, `claim3`), Theorem 1 (`theorem_two`), equality characterizations
  (`theorem_two_eq_of_k_eq_one`, `theorem_two_eq_of_min_eq_zero`), and the $2 \times 3$ battleship
  density (`battleship_two_by_three_density`).
- `Papers/arxiv_2106_07459/TwoRectanglesApprox.lean`: elementary proof of the sharp supremum
  $(5 - 2\sqrt{2})/2 < 1.086$ (`cor_two_ratio_bound`, `cor_two_ratio_attained`, `cor_two_const_lt`),
  the $O(1)$-step `TimeM`-instrumented algorithm `twoRectApproxAlg`, and Corollary 1
  (`corollary_two`).
- `Papers/arxiv_2106_07459/ManyRectangles.lean`: Lemma 1 (`lemma_identities`), the golden lattice
  $\Lambda_\varphi$ (`goldenLattice`), Lemma 2 (`lemma_area`) and its sharpness witness
  (`lemma_area_sharp`), the $O(n)$-step `TimeM`-instrumented algorithm `approxAlg`, Theorem 2
  (`theorem_approx`), and the dispersion remark (`dispersion_liminf_le`).

## Main Results

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2106_07459.*`) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:248-252`) | `IsPiercing` | Point set piercing all translates of a shape family |
| Definition 2 (`main.tex:254-267`) | `density`, `upperDensity`, `lowerDensity` | Disk densities in `ℝ≥0∞` |
| Definition 3 (`main.tex:269-280`) | `IsLattice`, `piercingDensity`, `latticePiercingDensity` | Translative and lattice piercing densities `π_T(F)`, `π_L(F)` |
| Sec. 1 duality (`main.tex:213-216`) | `isCovering_iff_isPiercing_neg` | `P` covers with `S` iff `P` pierces `-S` |
| Sec. 1 scaling (`main.tex:283-299`) | `piercingDensity_scale_pair`, `latticePiercingDensity_scale_pair` | Anisotropic scaling reduction to `R_{w×1}, R_{1×h}` |
| Sec. 1 battleship (`main.tex:157`) | `battleship_two_by_three_density` | `π_T({R_{2×3}, R_{3×2}}) = 1/5` |
| Claims 1–3 (`main.tex:449-504`) | `claim1`, `claim2`, `claim3` | Integral charging bounds yielding `A_T(w, h) ≤ k + x y` |
| Theorem 1 (`thm:two`, `main.tex:317-324`) | `theorem_two`, `theorem_two_part_i`, `theorem_two_part_ii` | Exact value when `⌊w⌋ ≠ ⌊h⌋` and tight bounds when `⌊w⌋ = ⌊h⌋ = k` |
| Equality remarks (`main.tex:326-329`) | `theorem_two_eq_of_k_eq_one`, `theorem_two_eq_of_min_eq_zero` | Exact equality for `k = 1` or integer side lengths |
| Corollary 1 (`cor:two`, `main.tex:330-334`) | `corollary_two`, `twoRectApproxAlg`, `cor_two_ratio_bound` | `O(1)`-time `(5/2 - √2) < 1.086`-approximation lattice for 2 rectangles |
| Lemma 1 (`lem:identities`, `main.tex:606-613`) | `lemma_identities` | Three Fibonacci–golden-ratio identities |
| Lemma 2 (`lem:area`, `main.tex:624-627`) | `lemma_area`, `lemma_area_sharp`, `goldenLattice_pierces_ge_phi_pow_four` | Every empty open rectangle amidst `Λ_φ` has area `≤ φ⁴` (sharp) |
| Theorem 2 (`thm:approx`, `main.tex:340-344`) | `theorem_approx`, `approxAlg`, `goldenApproxRatio_eq` | `O(n)`-time `(1 + (2/5)√5) < 1.895`-approximation lattice for `n` rectangles |
| Dispersion remark (`main.tex:742-744`) | `dispersion_liminf_le` | `liminf_{n → ∞} n A(n) ≤ φ⁴ / (φ² + 1)` |

## Formalization Notes

- **Scaling factor in the two-rectangle normalization (`main.tex:290-291`, `arXiv:2106.07459`)**:
  In Section 1 (*Preliminaries*), the displayed equation writes
  $\pi_T(\{R_{a \times b}, R_{c \times d}\}) = c \cdot \pi_T(\{R_{(a/c) \times b}, R_{1 \times d}\}) = b c \cdot \pi_T(\{R_{(a/c) \times 1}, R_{1 \times (d/b)}\})$
  (and likewise for $\pi_L$). Stretching horizontally by $c^{-1}$ and vertically by $b^{-1}$
  multiplies point density by $b c$, so the piercing density of the original family scales by the
  reciprocal factor $(b c)^{-1}$ (while the per-point area $A_T = 1/\pi_T$ scales by $b c$).
  - **Counterexample**: `Papers.arxiv_2106_07459.scaling_formula_counterexample` proves under
    standard Lean axioms that at $a = b = c = d = 2$ (satisfying $0 < c \le a$ and $0 < b \le d$),
    $\pi_T(\{R_{2 \times 2}, R_{2 \times 2}\}) = 1/4$ whereas
    $b c \cdot \pi_T(\{R_{1 \times 1}, R_{1 \times 1}\}) = 4 \neq 1/4$.
  - **Repaired statements**: `Papers.arxiv_2106_07459.piercingDensity_scale_pair` and
    `Papers.arxiv_2106_07459.latticePiercingDensity_scale_pair` prove the exact reciprocal
    scaling identities with factor `(b * c)⁻¹`, which are used directly in the proof of
    `Papers.arxiv_2106_07459.corollary_two`.
