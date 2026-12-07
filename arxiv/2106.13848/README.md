# A Generalization of Thorpe's Inequality (`arXiv:2106.13848v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Brian Klatt, *A Generalization of Thorpe's Inequality* (`arXiv:2106.13848v1`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or `sorry`s.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *A Generalization of Thorpe's Inequality*
- **Author(s)**: Brian Klatt
- **Copyright**: Copyright © 2021 Brian Klatt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13848 (`arXiv:2106.13848`, version formalized: `arXiv:2106.13848v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, examples, and proof arguments in `main.tex` (`arXiv:2106.13848v1`), under standard Lean axioms:

- **Section 2 (Preliminaries)**: metric-lowered curvature `R(X, Y, s, t) = ⟪R(X, Y)t, s⟫`, local curvature `2`-form matrices `R^a_b` and `R_{ab}`, the curvature `(2, 2)`-bi-form and its iterated exterior powers `R^p` with explicit double-permutation expansion, curvature-structure symmetry for torsion-free metric-compatible connections, and the two-way / four-way Hodge-star splittings `R^k = (R^k)⁺₊ + (R^k)⁺₋ + (R^k)⁻₊ + (R^k)⁻₋` together with the norm and wedge-square identities.
- **Section 3 (Main Computations & Generalized Thorpe Inequalities)**: `GL(l)`-invariant Pontryagin forms `p_k(\xi)` and `SO(4k)`-invariant Euler form `e(\xi)` via Pfaffians, their Hodge-splitting density formulas, algebraic sum/difference identities, pointwise and compact integrated generalized Thorpe inequalities (`\binom{2k}{k} e(\xi) + p_k(\xi) ≥ 0` when `(R^k)⁻₊ = 0`; `\binom{2k}{k} e(\xi) - p_k(\xi) ≥ 0` when `(R^k)⁺₋ = 0`), Klatt's explicit orthonormal component symmetry `(T⁺₋)^{IJ} = (T⁻₊)^{JI}` for the Levi-Civita specialization, topological Thorpe (`\binom{2k}{k} \chi(M) ≥ |p_k(TM)|`) and Hitchin–Thorpe (`2\chi(M) ≥ |p_1(M)|`) inequalities via Chern–Gauss–Bonnet, non-vacuity witnesses on `ℝ⁴` and `S⁴`, and an explicit rank-`4` oriented Riemannian bundle over `S⁴` separating the two generalized Thorpe inequalities.
- **Section 4 (Antisymmetrization, Counterexample, and Bianchi–Star Identity)**: algebraic antisymmetrization identities (`Lemma \ref{BianchiAlt}` and the reverse implication `\eqref{Bianchi}` ⇒ `\eqref{alt}`), `p = 1` equivalence for `(2, 2)`-curvature structures, `Proposition \eqref{altalt}` (`T_{[i_1...i_{4p}]} = T_{[i_1...i_{4p-1}]i_{4p}}`), Klatt's `(4, 4)` counterexample (`Proposition \ref{ThorpeF}`) in dimension `≥ 8` (plus concrete `ℝ⁸` witness), the basis-free Bianchi operator `b` (`\eqref{BianchiBasis}`), its graded derivation rule, Klatt's Bianchi–Star identity `t * b = (-1)^{p+q-1} b * t`, and the corollary that `* R^k` satisfies the Bianchi identity.

## Module Map

Top-level umbrella: [`Papers/arxiv_2106_13848.lean`](Papers/arxiv_2106_13848/) (all paper declarations reside in `namespace Papers.arxiv_2106_13848`).

| Module | Paper Section | Core Formalized Contents |
|:--- |:--- |:--- |
| `CurvatureObjects.lean` | §§2.1–2.2 | `loweredCurvature`, `curvatureUpperForm`, `curvatureLowerForm`, `curvatureBiForm`, `curvaturePower`, `curvaturePower_eval`, `curvaturePower_isCurvatureStructure` |
| `CurvatureSplittings.lean` | §2.3 | `curvaturePowerPosLeft`/`NegLeft`, four-way `curvaturePower{PosPos,PosNeg,NegPos,NegNeg}`, `curvaturePower_volumeEquiv_wedge_self`, Parseval identities, `ℝ⁴`/`S^{4k}` witnesses |
| `CharacteristicForms.lean` | §§3.1–3.2 | `twoFormToCenter`, `centerToForm`, `formVolumeCoeff`, `pontryaginForm`/`Density`, `eulerForm`/`Density`, Pfaffian and Hodge-splitting norm identities, `TauCeti` matches |
| `ThorpeInequality.lean` | §3.2 | `choose_mul_eulerDensity_{add,sub}_pontryaginDensity`, pointwise `\eqref{GThorpe1}`/`\eqref{GThorpe2}`/`\eqref{Thorpe}`, Klatt's component proof for `TM` |
| `TopologicalThorpe.lean` | §§1, 3.2 | `continuous_eulerDensity`, `continuous_pontryaginDensity`, top-form integrals, global generalized Thorpe inequalities, `thorpe_inequality`, `hitchin_thorpe_inequality` |
| `ThorpeWitnesses.lean` | §§1, 3.2 | `euclideanSpace_four_thorpe_equality`, `sphere_four_hitchin_thorpe_witness`, `s4_bundle_separates_generalized_thorpe` |
| `AntisymmBianchi.lean` | §4.1 | `tensorEval`, `partialAntisymm`, `completeAntisymm`, `bianchiSum`, `partialAntisymm_eq_bianchiSum_div`, `\eqref{Bianchi}` ⇒ `\eqref{alt}`, `SymDoubleTwoForm.bianchiSubmodule` bridge |
| `BianchiCounterexample.lean` | §4.1 | `completeAntisymm_eq_initAntisymm`, `p = 1` equivalence, `klattCounterexample`, `exists_curvatureStructure_completeAntisymm_eq_zero_bianchiSum_ne_zero`, `euclidean8Counterexample` |
| `BianchiStar.lean` | §4.2 | `bianchiOp`, basis formula, `bianchiOp_wedge`, `transpose_hodgeStar_bianchiOp` (`t * b = (-1)^{p+q-1} b * t`), `hodgeStar_curvaturePower_bianchiOp_eq_zero`, `ℝ⁴`/`S⁴` witnesses |

Paper-independent algebraic/geometric double-form infrastructure added in `PaperLib/Geometry/DifferentialGeometry/DoubleForm/`:
`Basic.lean`, `InnerProduct.lean`, `HodgeStar.lean`, `Splitting.lean`, and `Witnesses.lean`.
