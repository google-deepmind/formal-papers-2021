# Formalization of `arXiv:2107.13051v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lauren Engelthaler, Isaac Hellerman, and Tori Hudgins, *"A combinatorial approach to counting primitive periodic and primitive pseudo orbits on circulant graphs"* (`arXiv:2107.13051v2`).

## Formalization Notes

The notes below record minor discrepancies found between the compiled LaTeX text of Lauren Engelthaler, Isaac Hellerman, and Tori Hudgins, *"A combinatorial approach to counting primitive periodic and primitive pseudo orbits on circulant graphs"* (`arXiv:2107.13051v2`), and the Lean 4 verification. Neither discrepancy affects any of the paper's numbered results, Eq. (43), or Tables 1–2.

### 1. Mean of the Top Characteristic-Polynomial Coefficient $\langle a_B \rangle$ (Section 5, line 1053)

- **Compiled source statement (`arXiv:2107.13051v2`, Section 5, line 1053)**:
  In summarizing the mean value of the coefficients $a_l(k)$ of $F_\zeta(k) = \det(\zeta I - S \mathrm{e}^{\mathrm{i} k L}) = \sum_{l=0}^B a_l(k)\zeta^{B-l}$, the background text states:
  > *"The average value of the coefficients can be shown to be zero, except $\langle a_0 \rangle = \langle a_B \rangle = 1$ [BHJ12]."*
- **Mathematical note**:
  For $l = 0$, one indeed has $a_0(k) = 1$ identically, so $\langle a_0 \rangle = 1$ (`Papers.arxiv_2107_13051.tendsto_timeAvg_quantumCharCoeff_zero`). For $l = B$, however,
  $$a_B(k) = (-1)^B \det(S)\,\mathrm{e}^{\mathrm{i} k \sum_{b} L_b}.$$
  Because $S$ is unitary ($\lvert \det(S)\rvert = 1$), whenever $B \ge 1$ and the metric bond lengths satisfy $L_b > 0$ (so $\sum_b L_b > 0$), the phase factor $\mathrm{e}^{\mathrm{i} k \sum_b L_b}$ oscillates with nonzero frequency and has $k$-time average $0$:
  $$\langle a_B \rangle = \lim_{T\to\infty} \frac{1}{T} \int_0^T a_B(k)\,\mathrm{d}k = 0 \neq 1,$$
  whereas the second moment satisfies $\langle \lvert a_B \rvert^2 \rangle = 1$ (`Papers.arxiv_2107_13051.tendsto_timeAvg_norm_quantumCharCoeff_top_sq`). In fact, the original source paper [BHJ12] normalizes the determinant or restricts the statement to $a_0$ (with $\langle |a_B|^2 \rangle = 1$ and $a_0 = 1$). All numbered theorems, Eq. (43), and Tables 1–2 are unaffected by this background remark.
- **Lean 4 theorems and counterexample witness** (`Papers/arxiv_2107_13051/QuantumGraph.lean`):
  - `Papers.arxiv_2107_13051.tendsto_timeAvg_quantumCharCoeff_of_pos`: proves $\langle a_l \rangle = 0$ for all $1 \le l \le B$ whenever all bond lengths are strictly positive ($0 < L_b$) — no $\mathbb{Q}$-linear independence is even required — and `Papers.arxiv_2107_13051.not_tendsto_timeAvg_quantumCharCoeff_of_pos_one` proves $\langle a_B \rangle$ does not converge to $1$.
  - `Papers.arxiv_2107_13051.quantumCharCoeff_top_mean_discrepancy_five`: constructs explicit strictly positive $\mathbb{Q}$-linearly independent bond lengths $L$ on the first circulant graph $C_5^+(1, 2)$ ($B = 10$ bonds) and proves that $\langle a_B \rangle \to 0$, $\langle a_B \rangle \not\to 1$, and $\langle \lvert a_B \rvert^2 \rangle \to 1$.

### 2. Duplicate Self-Intersection-Free Orbits in Appendix B (`n = 6, l = 6`, lines 1613–1640)

- **Compiled source listing (`arXiv:2107.13051v2`, Appendix B, lines 1607–1640)**:
  For $C_6^+(1, 3)$ at length $l = 6$, the subsection lists four orbits under *No self-intersection (4 orbits):* (`(012345)`, `(014523)`, `(034125)`, and `(03, 14, 25)`) and then prints the heading *One 2-encounter of length 0 (24 orbits):* at line 1613. Although Proposition 4.5 indeed yields $\lvert \hat{\mathcal{P}}_1^6 \rvert = 24$ (matching both the heading count `(24 orbits)` and Table 2), the itemized list at lines 1614–1640 prints **27** entries because the three self-intersection-free orbits `(012345)` (line 1614), `(014523)` (line 1620), and `(034125)` (line 1623) from the preceding list are inadvertently repeated there. Removing those three repeated entries leaves the exact 24 primitive pseudo orbits with one $2$-encounter of length $0$.
- **Lean 4 theorems and counterexample witness** (`Papers/arxiv_2107_13051/PseudoOrbitsTwoEncounters.lean` & `Papers/arxiv_2107_13051/QuantumCirculant.lean`):
  - `Papers.arxiv_2107_13051.appendixB_secondFamily_counts` and `Papers.arxiv_2107_13051.table2_secondFamily_variances`: verify the exact counts $\lvert \mathcal{P}_0^6 \rvert = 4$ and $\lvert \hat{\mathcal{P}}_1^6 \rvert = 24$ on $C_6^+(1, 3)$ from Proposition 4.5.
  - `Papers.arxiv_2107_13051.appendixB_n6_l6_noSelfInt_repeat_witness`: constructs the three explicit circuits `(012345)`, `(014523)`, and `(034125)` on `Digraph.twoArcCirculant 6 1 3`, proves that their singleton primitive pseudo orbits are pairwise distinct of length `6`, satisfy `PseudoOrbit.NoSelfIntersection`, and fail `PseudoOrbit.OnlyTwoEncountersOfLengthZero N` for every $N > 0$ (in particular $N = 1$).

## Source & Attribution

- **Title**: *A combinatorial approach to counting primitive periodic and primitive pseudo orbits on circulant graphs*
- **Author(s)**: Lauren Engelthaler, Isaac Hellerman, Tori Hudgins
- **Copyright**: Copyright © 2021 Lauren Engelthaler, Isaac Hellerman, Tori Hudgins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.13051 (`arXiv:2107.13051`, formalized from `arXiv:2107.13051v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Deductive vs. empirical scope**: All mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, Figure 2 combinatorial structure, Tables 1–2 exact symbolic counts/variances, and Appendix A–B counts from `arXiv:2107.13051v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The floating-point MATLAB numerical experiment columns (`Numerics` and `Error` in Tables 1 and 2, computed by averaging over 1.5 million `k`-samples) lie outside the deductive mathematical claims and are not formalized.
- **Formalization notes**: Two minor source discrepancies (in Section 5 line 1053 and Appendix B `n = 6, l = 6` lines 1613–1640) are documented with machine-checked Lean counterexample witnesses in `## Formalization Notes`.

## Canonical Shared Carriers

- `PaperLib.Combinatorics.Digraph.Circulant`: `Digraph.circulant`, `Digraph.circulantZMod`, `Digraph.twoArcCirculant`, looplessness, 2-regularity, vertex-transitivity, and bridges to Cayley digraphs, simple circulant graphs, and circulant matrices.
- `PaperLib.Combinatorics.Digraph.Connectivity`: `Digraph.IsStronglyConnected` (used in the Appendix A connectivity witness).
- `Mathlib`: `ArithmeticFunction.moebius` (`Mathlib.NumberTheory.ArithmeticFunction.Moebius`), `Matrix.charpoly_coeff_eq_sum_minors` (`Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff`), `Matrix.unitaryGroup` (`Mathlib.LinearAlgebra.UnitaryGroup`), and `Real.rank_rat_real` (`Mathlib.LinearAlgebra.Complex.FiniteDimensional`).

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2107_13051.lean`](Papers/arxiv_2107_13051/) | Umbrella | Re-exports all 11 paper modules |
| [`Papers/arxiv_2107_13051/Defs.lean`](Papers/arxiv_2107_13051/Defs.lean) | Section 2 (lines 204–360, Fig. 1) | `Bond`, `Circuit`, `PeriodicOrbit`, `card_primitiveCircuits_eq_length_mul_card_primitivePeriodicOrbits` |
| [`Papers/arxiv_2107_13051/PseudoOrbit.lean`](Papers/arxiv_2107_13051/PseudoOrbit.lean) | Section 2 (Lemmas 2.1–2.2) | `PseudoOrbit`, `NoSelfIntersection`, `OnlyTwoEncountersOfLengthZero`, `circuit_walkSum_mod_eq_zero`, `circuit_passes_eq` |
| [`Papers/arxiv_2107_13051/Basic.lean`](Papers/arxiv_2107_13051/Basic.lean) | Section 2 (Lemma 2.3), §3.2 | `card_pseudoOrbits_of_bonds_eq`, `fracChoose` |
| [`Papers/arxiv_2107_13051/PeriodicOrbits.lean`](Papers/arxiv_2107_13051/PeriodicOrbits.lean) | Section 3 (Prop. 3.1–Thm. 3.5), App. A | `trace_adjMatrix_pow_eq_sum_primitivePeriodicOrbits`, `card_primitivePeriodicOrbits_firstFamily`, `card_primitivePeriodicOrbits_secondFamily`, `card_primitivePeriodicOrbits_twoArcCirculant`, `appendixA_primitivePeriodicOrbit_counts` |
| [`Papers/arxiv_2107_13051/PseudoOrbitsFirstFamily.lean`](Papers/arxiv_2107_13051/PseudoOrbitsFirstFamily.lean) | Section 4.1 (Prop. 4.1, Lemma 4.2, Prop. 4.3) | `firstFamily_primPseudoOrbit_single_orbit_walkSum`, `card_primitivePseudoOrbits_firstFamily`, `firstFamily_primPseudoOrbit_noSelfIntersection`, `card_primitivePseudoOrbits_noSelfIntersection_firstFamily` |
| [`Papers/arxiv_2107_13051/SecondFamilyBonds.lean`](Papers/arxiv_2107_13051/SecondFamilyBonds.lean) | Section 4.2 bond reduction | `validBondSets_walkSum_trichotomy`, `IsValidAbsentRightSet`, `card_validBondSetsWalkSum_two_eq_card_validAbsentRightSets` |
| [`Papers/arxiv_2107_13051/PseudoOrbitsNoSelfInt.lean`](Papers/arxiv_2107_13051/PseudoOrbitsNoSelfInt.lean) | Section 4.2 (Prop. 4.4, Fig. 2) | `IsCategoryThreePair`, `categoryThreePair_progression`, `card_pseudoOrbits_noSelfIntersection_secondFamily`, `card_primitivePseudoOrbits_noSelfIntersection_secondFamily` |
| [`Papers/arxiv_2107_13051/PseudoOrbitsTwoEncounters.lean`](Papers/arxiv_2107_13051/PseudoOrbitsTwoEncounters.lean) | Section 4.2 (Prop. 4.5–Cor. 4.6), App. B | `card_pseudoOrbits_twoEncounters_secondFamily`, `card_primitivePseudoOrbits_twoEncounters_secondFamily`, `max_twoEncounters_secondFamily`, `appendixB_secondFamily_counts` |
| [`Papers/arxiv_2107_13051/QuantumMeanValue.lean`](Papers/arxiv_2107_13051/QuantumMeanValue.lean) | Section 5 scattering & mean value | `dft2`, `tendsto_timeAvg_norm_sum_exp_sq_real`, `norm_det_sq_of_fourRegular_scattering` |
| [`Papers/arxiv_2107_13051/QuantumGraph.lean`](Papers/arxiv_2107_13051/QuantumGraph.lean) | Section 5 quantum graph & Eq. (43) | `FourRegularPortLabeling`, `dftBondScattering`, `quantumCharPoly`, `quantumCharCoeff`, `quantumCharCoeff_eq_top_mul_star`, `exists_pos_linearIndependent_bondLengths`, `tendsto_timeAvg_norm_quantumCharCoeff_sq` |
| [`Papers/arxiv_2107_13051/QuantumCirculant.lean`](Papers/arxiv_2107_13051/QuantumCirculant.lean) | Section 5 Tables 1–2 & App. B witness | `tendsto_timeAvg_norm_quantumCharCoeff_sq_firstFamily`, `tendsto_timeAvg_norm_quantumCharCoeff_sq_secondFamily`, `table1_firstFamily_variances`, `table2_secondFamily_variances`, `appendixB_n6_l6_noSelfInt_repeat_witness` |

## Verification

- Build: `lake build PaperLib.Combinatorics.Digraph.Circulant`
- Linter & module hygiene: `lake exe runLinter --no-build PaperLib.Combinatorics.Digraph.Circulant` and `lake exe module-system Papers.arxiv_2107_13051 PaperLib.Combinatorics.Digraph.Circulant`
- Axiom audit: `lake exe axioms --module Papers.arxiv_2107_13051` and `lake exe axioms --module PaperLib.Combinatorics.Digraph.Circulant`
