# Stabilizer Rank and Higher-Order Fourier Analysis (`arXiv:2107.10551`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Farrokh Labib, *Stabilizer rank and higher-order Fourier analysis*
(`arXiv:2107.10551`, DOI `10.22331/q-2022-02-09-645`).

All definitions, intermediate lemmas, propositions, and theorems in the paper—including the main
linear stabilizer-rank lower bound $\chi(\lvert\psi_U\rangle^{\otimes n}) = \Omega(n)$ for every
prime dimension $p$, the Bravyi–Gosset and Hostens–Dehaene–De Moor / Gross stabilizer-state
representations, the Tao–Ziegler global classification of non-classical polynomials, Lovett's
derivative correlation inequality, Peleg–Shpilka–Volk's large affine subspace claim, and the
Section 6 generalized Williams theorem for `NOR` and `AND`—are formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Stabilizer rank and higher-order Fourier analysis*
- **Author(s)**: Farrokh Labib
- **Copyright**: Copyright © 2021 Farrokh Labib (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10551 (`arXiv:2107.10551v2`); DOI: https://doi.org/10.22331/q-2022-02-09-645
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2107_10551` and are re-exported from
`Papers/arxiv_2107_10551.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2107_10551/Defs.lean` | Core definitions: phase map $e : \mathbb{T} \to \mathbb{C}$, additive derivatives $\Delta_h$, non-classical and classical polynomials, degree, polynomial rank, Fourier rank, inner products and Fourier transform, quadratic forms on affine subspaces, Weyl–Heisenberg group, Pauli and qubit Clifford-circuit stabilizer states, stabilizer rank, magic states ($p = 2, 3, > 3$), and `NOR`/`AND` phase polynomials. |
| `Papers/arxiv_2107_10551/NonclassicalPoly.lean` | Discrete derivative calculus, affine invariance, Example 3.6 (`|x|/2^k`, `|x|/9`, and odd-prime cubic magic polynomials), Lemma 3.8 (degree-1 non-classical polynomials are shifted classical), and shifted `(1/4)ℤ/ℤ` range of `ZMod 8` quadratic forms. |
| `Papers/arxiv_2107_10551/GlobalPoly.lean` | Proposition 3.7 (Tao–Ziegler 2012 global monomial representation and uniqueness of non-classical polynomials) and depth/torsion bounds. |
| `Papers/arxiv_2107_10551/PolyRank.lean` | Polynomial and Fourier rank API, Fourier inversion on $\mathbb{Z}_m^r$, Proposition 3.10 (rank-to-correlation inverse theorem), Lemma 3.11 (affine subspace restriction), Lemmas 3.13–3.14 (`rank_d ≤ frank_d ≤ p^{(1 + ⌈(d-1)/(p-1)⌉) rank_d}`), and Section 6 generalized Williams theorem for `NOR` and `AND` (via Mathlib's Chevalley–Warning theorem). |
| `Papers/arxiv_2107_10551/StabilizerStates.lean` | Unified Weyl–Heisenberg stabilizer-state structure theorem for all primes $p$, Theorem 3.2 (Pauli stabilizer states, $p = 2$), Theorem 3.3 (odd-prime stabilizer states, $p > 2$), and finiteness/positivity of stabilizer rank. |
| `Papers/arxiv_2107_10551/QubitClifford.lean` | Exact (zero-global-phase) Theorem 3.2 (`thm:bravyi2016`) for $n$-qubit Clifford-circuit stabilizer states generated from $\lvert 0^n\rangle$ by $H$, $S$, and $\mathrm{CNOT}$. |
| `Papers/arxiv_2107_10551/QubitCliffordConverse.lean` | Converse of Theorem 3.2 for $p = 2$, inclusion of Clifford-circuit stabilizer states in Pauli stabilizer states, and `stabilizerRank 2 n ψ ≤ qubitCliffordStabilizerRank n ψ`. |
| `Papers/arxiv_2107_10551/MagicStates.lean` | Parseval's identity (Section 2), Lemma 4.1 (Lovett's derivative correlation inequality), and Proposition 4.2 (exponentially small quadratic correlation of the $n$-qudit magic states for $p = 2$, $p = 3$, and every prime $p > 3$). |
| `Papers/arxiv_2107_10551/MainTheorem.lean` | Claim 5.1 (Peleg–Shpilka–Volk large affine subspace lemma), Theorem 1.1 (`thm:main`) for $p = 2$ (Pauli and Clifford-circuit stabilizer ranks), $p = 3$, every prime $p > 3$, unified `main_theorem`, and concrete non-degenerate non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2107_10551` |
| :--- | :--- |
| Theorem 1.1 (`thm:main`, L184) | `main_theorem_p2`, `main_theorem_p2_clifford`, `main_theorem_p3`, `main_theorem_p_gt_3`, `main_theorem` |
| Eqs. (1)–(2) (`eq:property_||`, `eq:property_||_3`, L206, L210) | `val_add_zmod2`, `val_add_zmod3` |
| Section 2 Parseval identity (L239) | `parseval_eq` |
| Definition 3.1 (`def:quadratic-form`, L250) | `IsQuadraticFormOn` |
| Theorem 3.2 (`thm:bravyi2016`, L253) | `stabilizerState_qubit_representation` (Pauli), `qubitCliffordStabilizerState_representation` (exact Clifford-circuit), `isStabilizerState_of_quadraticForm_qubit` (converse) |
| Theorem 3.3 (`thm:stabstates_quadraticPolys`, L264) | `stabilizerState_odd_prime_representation` |
| Definition 3.4 (`def:stab`, L270) | `stabilizerRank`, `qubitCliffordStabilizerRank` |
| Definition 3.5 (`def:non-classical_polynomial`, L284) | `IsNonclassicalPoly`, `IsClassicalPoly`, `nonclassicalDegree` |
| Example 3.6 (`example:cubic_polynomials`, L295) | `isNonclassicalPoly_weight_div_pow_two`, `nonclassicalDegree_weight_div_pow_two`, `weight_div_four_not_classical`, `nonclassicalDegree_magicPoly2`, `nonclassicalDegree_magicPoly3`, `nonclassicalDegree_magicPolyOdd` |
| Proposition 3.7 (`prop:global_nonclassical_poly`, L317) | `global_nonclassical_poly_iff`, `global_nonclassical_poly_unique` |
| Lemma 3.8 (`lem:nonclassical_degree_1_are_classical`, L345) | `nonclassical_degree_one_eq_linear_add_const`, `nonclassical_degree_one_eq_classical_add_const` |
| Definition 3.9 (`def:rank_poly`, L351) | `polyRank`, `rank`, `classicalPolyRank` |
| Proposition 3.10 (`prop:rank_implies_uniform`, L359) | `polyRank_implies_correlation` |
| Lemma 3.11 (`lem:restrict_pol_subspace]`, L393) | `restrict_poly_subspace` |
| Definition 3.12 (`def:frank`, L409) | `fourierRank`, `classicalFourierRank` |
| Lemma 3.13 (`lemma:rank->frank`, L416) | `polyRank_le_fourierRank`, `classicalPolyRank_le_classicalFourierRank` |
| Lemma 3.14 (`lemma:frank->rank`, L434) | `fourierRank_le_pow_polyRank` |
| Section 4.1 magic states (`eq:magicstate_p_2`, `eq:magicstate_p3`, `eq:magicstate_p5`, L482, L499, L509) | `magicPoly2`, `magicState2`, `magicPoly3`, `magicState3`, `magicPolyOdd`, `magicStateOdd` |
| Lemma 4.1 (`lemma:lovett`, L518) | `lovett_derivative_correlation` |
| Proposition 4.2 (`prop:correlation_Tn_with_quadratic`, L532) | `correlation_magicPoly2_pow_four`, `correlation_magicPoly2_exp`, `correlation_magicPoly3_pow_four`, `correlation_magicPoly3_exp`, `correlation_magicPolyOdd_pow_four`, `correlation_magicPolyOdd_exp` |
| Claim 5.1 (`lem:large_affine_subspace`, L590) | `large_affine_subspace` |
| Section 6 Generalized Williams Theorem (L665) & AND corollary (L663) | `williams_nor_classicalPolyRank`, `williams_nor_classicalFourierRank`, `williams_and_classicalFourierRank` |

## Modeling Notes

- **Canonical upstream carriers**: The torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ is represented by
  Mathlib's `UnitAddCircle` (`AddCircle (1 : ℝ)`), with `phase t := (AddCircle.toCircle t : ℂ)`.
  Computational basis states $\lvert x\rangle$ in `EuclideanSpace ℂ (Fin n → ZMod p)` reuse
  `Cslib.Quantum.ket` from `CslibFrontier.Foundations.Quantum.Measurement`. The Section 6
  generalized Williams theorem reuses Mathlib's `ChevalleyWarning.char_dvd_card_solutions_of_fintype_sum_lt`.
- **Global phase in Theorems 3.2 and 3.3**: A Weyl–Heisenberg stabilizer state
  (`IsStabilizerState p n φ`) is a unit vector fixed by a maximal abelian Pauli subgroup, so it is
  determined up to a unit global phase $\gamma \in \mathbb{C}$ ($\lvert \gamma \rvert = 1$),
  which is absorbed into the linear-combination coefficients $c_i \in \mathbb{C}$ in stabilizer
  rank (`stabilizerState_qubit_representation`, `stabilizerState_odd_prime_representation`). For
  qubit Clifford-circuit stabilizer states generated from $\lvert 0^n\rangle$ by $H$, $S$, and
  $\mathrm{CNOT}$ (`IsQubitCliffordStabilizerState`), Theorem 3.2 is also formalized with
  $\gamma = 1$ and unique $(H, Q)$ (`qubitCliffordStabilizerState_representation`), together with
  the rank comparison `stabilizerRank_le_qubitCliffordStabilizerRank`.
- **Shifted `(1/4)ℤ/ℤ` range of `ZMod 8` quadratic forms**: Adding a constant $c \in \frac{1}{8}\mathbb{Z}/\mathbb{Z}$
  to a quadratic form $Q : H \to \frac{1}{8}\mathbb{Z}/\mathbb{Z}$ leaves all second derivatives
  unchanged (and occurs naturally under Hadamard gates such as $H_0 S_0 H_0 \lvert 0\rangle$).
  Accordingly, `quadraticForm_zmod8_range_shifted` proves that $Q(x) - Q(x_0) \in \frac{1}{4}\mathbb{Z}/\mathbb{Z}$
  for all $x, x_0 \in H$.
- **Open problems**: Problem 6.1 (`prob:rank_frank`, asking whether
  $\mathrm{frank}_d(e(P)) \geq \omega(\mathrm{rank}_d(P))$) and the quadratic uncertainty principle
  mentioned in Section 6 are open research problems and are therefore not claimed as theorems.
