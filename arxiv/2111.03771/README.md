# Formalization of `arXiv:2111.03771`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mario DeFranco, *"On the Jacobian Conjecture and ideal membership for degree $d$-linear maps"* (`arXiv:2111.03771`, `arXiv math.AC (2021)`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

- **Conditional Jacobian Conjecture interface**: The Jacobian Conjecture reduction in Section 1 is stated explicitly over the canonical shared predicate `MvPolynomial.JacobianConjectureFor ℂ (Fin n)` (`hasPolyInverse_degLinearPolyMap_of_jacobianConjecture`), alongside the unconditional formal-inverse tree expansion (`formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries`) and finite-support polynomial truncation theorem (`hasPolyInverse_degLinearPolyMap_of_finite_support`).
- **Minor source repairs**: Five minor hypothesis or typographical discrepancies in `main.tex` (explicit $2 \le d$ hypotheses in Lemmas 1 and 3, $(B^k)_{i,j}$ in Theorem 1, $J_{d,n}$ subscripts and the full $6$-element exceptional $S_3$-orbit in Section 5, and ideal sums $J_{d,3} + I_{\mathrm{nil-2}}$ / $J_{d,3} + I_{\mathrm{char}}$ in place of set unions) are established with concrete Lean counterexamples and proved in sharpened form; see [Formalization Notes](#formalization-notes).

## Formalization Notes

This document records verified mathematical and typographical discrepancies observed while formalizing Mario DeFranco, *"On the Jacobian Conjecture and ideal membership for degree $d$-linear maps"* (`arXiv:2111.03771`, `main.tex`, lines 1–542 before `\end{document}`). All formalized counterexamples and amended statements below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2111_03771`.

---

### 1. Lemma 1 (``, Equation ``, `main.tex:134–148`): Missing `2 ≤ d` Hypothesis

- **Source statement (`main.tex:134–148`)**: Definition 1 (`main.tex:61–71`) defines degree $d$-linear maps for all integers $d, n \ge 1$, and Lemma 1 (``) states that the formal compositional inverse $g(x)$ satisfies
  $$g_i(x_1, \ldots, x_n) = \sum_{(T, \lambda),\, \lambda(\mathrm{root}(T)) = i} w(T) \prod_{v \in \mathrm{Leaves}(T)} x_{\lambda(v)}$$
  without restricting $d \ge 2$.
- **Note**: When $d = 1$, internal vertices have degree $1$, so $1$-regular trees of arbitrarily large height $m$ still have exactly one leaf (`numLeaves = 1`). Even when $\mathrm{Jac}(f) = 1$, infinitely many $1$-regular labeled trees contribute nonzero coefficients to the same linear monomial $x_j$, so the tree-summand family at a fixed multi-degree $\alpha$ does not have finite support and the unweighted formal sum over all $(T, \lambda)$ is not well-defined as an algebraic power-series coefficient sum without restricting to $d \ge 2$ (or adding nilpotency/convergence conditions).
- **Formalized counterexample (`Papers/arxiv_2111_03771/FormalInverse.lean`)**:
  - `errataDegOneMatrix : Matrix (Fin 2) (Fin 2) ℂ` is $\begin{pmatrix} -1 & -1 \\ -1 & 0 \end{pmatrix}$.
  - `degLinearJacobian_errataDegOneMatrix` proves `degLinearJacobian errataDegOneMatrix 1 = 1`, and `isFormalCoordAuto_errataDegOneMatrix` proves `MvPowerSeries.IsFormalCoordAuto (degLinearPowerSeries errataDegOneMatrix 1)` (so the formal compositional inverse exists).
  - `infinite_support_degOne_treeSummand` proves that the set of $1$-regular labeled trees `(T, λ)` with root label `0` whose leaf-monomial contribution to the $x_0$-coefficient `Finsupp.single 0 1` is nonzero is infinite.
- **Formalization**: Explicitly require `2 ≤ d`. Under `hd : 2 ≤ d`, `height_lt_numLeaves_of_isDRegular` proves $h(T) < |\mathrm{Leaves}(T)|$, so only finitely many $d$-regular trees contribute to any monomial $\alpha$ (`dRegularTreesLeHeight`), and `formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries` / `coeff_formalCoordInv_degLinearPowerSeries_eq_finsum` hold over every commutative ring `K`.

---

### 2. Lemma 3 (``, `main.tex:217–223`): Missing `2 ≤ d` Hypothesis (and `k = n` Usage)

- **Source statement (`main.tex:217–223`)**: Lemma 3 states that for $1 \le k \le n - 1$ and $1 \le l \le n$, with $\alpha(k, l)_l = k(d-1)$ and $\alpha(k, l)_i = 0$ otherwise,
  $$J_{\alpha(k,l)} = (-d)^k \sum_{(i_1, \ldots, i_k)} |A|_{(i_1, \ldots, i_k)} \prod_{r=1}^k a_{i_r, l}^{d-1}.$$
- **Note**:
  1. The statement omits the hypothesis $d \ge 2$. At $d = 1$, $\alpha(k, l) = 0$ for every $k$, so $J_{\alpha(1, l)} = J_0$ is the constant term of $\det(I - A) \in R$, which has constant term $1$ in $R = \mathbb{Q}[a_{i,j}]$. Meanwhile the right-hand side $(-1)^1 \sum_i |A|_{(i)} = -\operatorname{tr}(A)$ is homogeneous of degree $1$ and has constant term $0$.
  2. The range $1 \le k \le n - 1$ in Lemma 3 excludes $k = n$, even though the proof of Theorem 1 at `main.tex:292` invokes Lemma 3 at $\alpha(n - k, l)$ with $k = 0$ (i.e., index $n$).
- **Formalized counterexample (`Papers/arxiv_2111_03771/IdealMembership.lean`)**:
  - `jacobianCoeff_alphaMultidegree_one_ne` proves `jacobianCoeff 1 2 (alphaMultidegree 1 1 0) ≠ (- (1 : ParamRing 2)) ^ 1 * ∑ S ∈ Finset.univ.powersetCard 1, (genericMatrix 2).principalMinor S * ∏ u ∈ S, paramVar u 0 ^ (1 - 1)`.
- **Formalization**: Require `hd : 2 ≤ d`, under which `jacobianCoeff_alphaMultidegree` establishes the exact principal-minor identity for **all** `k : ℕ` (including `k = n`). For $d = 1$, the ideal `jacobianIdeal 1 n` is instead spanned by positive-degree homogeneous components of $\det(I - A)$, proved in `homogeneousComponent_det_one_sub_genericMatrix` and `charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one`.

---

### 3. Theorem 1 (``, `main.tex:269–277`): `(A^k)_{i,j}` Typo for `(B^k)_{i,j}` and `2 ≤ d` Scope

- **Source statement (`main.tex:269–277`)**: Theorem 1 asserts
  $$z(\mathrm{fern}_{d,n}, \mu(i,j,l)) \in J_{d,n}$$
  and displays
  $$z(\mathrm{fern}_{d,n}, \mu(i,j,l)) = -\sum_{k=0}^{n-1} (A^k)_{i,j} d^{-(n-k)} J_{\alpha(n-k,l)}.$$
- **Note**:
  1. In the displayed equation (`main.tex:275`), $(A^k)_{i,j}$ is a typographical slip for $(B^k)_{i,j}$, where $B_{u,v} = a_{u,v} a_{u,l}^{d-1}$ is the row-scaled matrix from Lemma 4 (`main.tex:254`). Notably, the proof itself writes the correct $(B^k)_{i,j}$ at `main.tex:302`.
  2. The explicit expression in terms of $d^{-(n-k)} J_{\alpha(n-k,l)}$ relies on Lemma 3 and therefore holds for $d \ge 2$ (while ideal membership $z(\mathrm{fern}_{d,n}, \mu(i,j,l)) \in J_{d,n}$ holds for all $d, n \ge 1$).
- **Formalized counterexample (`Papers/arxiv_2111_03771/IdealMembership.lean`)**:
  - `rootLeafSum_fernMu_ne_neg_sum_genericMatrix_pow` proves at `d = 2, n = 2, i = 0, j = 0, l = 0` that `rootLeafSum (genericMatrix 2) (fernTree 2 2) (fernMu 2 2 0 0 0)` does not equal the $(A^k)$ formula (evaluating at `a_{0,0} = 2` and all other entries `0` produces `16 ≠ 8`).
- **Formalization**: `rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff` proves the exact identity with `(rowScaledMatrix (genericMatrix n) d l ^ k) i j` for `2 ≤ d` and `1 ≤ n`, and `rootLeafSum_fernMu_mem_jacobianIdeal` proves `rootLeafSum (genericMatrix n) (fernTree d n) (fernMu d n i j l) ∈ jacobianIdeal d n` for all `1 ≤ d` and `1 ≤ n`.

---

### 4. Section 5 (`main.tex:442, 454, 458–460, 464, 470`): `J_{1,2}`/`J_{1,3}` Subscript Slips and Partial Exceptional Orbit Listing

- **Source statements (`main.tex:442, 454, 458–460, 464, 470`)**:
  - Line 442 writes $z(\mathrm{fern}_{d,2}, \mu) \in J_{1,2}$ for $d = 2, 3$ (instead of $J_{d,2}$).
  - Lines 454, 464, and 470 write $J_{1,3}$ in place of $J_{d,3}$ (at $d = 2$ and in the general $2 \le d \le 4$ statement).
  - Lines 458–460 list only the two exceptional tuples with root label $1$ (in `Fin 3`, index `0`), omitting the four other $S_3$-conjugates with root labels $2$ and $3$, even though $J_{d,3}$ is $S_3$-equivariant under simultaneous permutation of row and column indices. Lines 459–460 also have comma slips `(3,3,)` and `(3,3,,3)`.
- **Formalized counterexamples (`Papers/arxiv_2111_03771/GroebnerNonMemAndIdeals.lean`)**:
  - Using `errataMat2 = !![2, 4; -1, -2]` (`evalMat_jacobianIdeal_one_A2`), `rootLeafSum_fernMu_not_mem_jacobianIdeal_one_two` proves `rootLeafSum (genericMatrix 2) (fernTree d 2) (fernMu d 2 0 0 0) ∉ jacobianIdeal 1 2` for `d = 2, 3`.
  - Using `errataMat3 = !![1, 2, 5; 2, 4, 10; -1, -2, -5]` (`evalMat_jacobianIdeal_one_A3`, satisfying `errataMat3 ^ 2 = 0`), `errata_J13_counterexamples` proves for `d ∈ {2, 3, 4}` that `z₁ ∉ jacobianIdeal 1 3`, `z(fernTree d 3, fernMu d 3 0 0 0) ∉ jacobianIdeal 1 3`, `z₁ + z₂ ∉ jacobianIdeal 1 3`, and `z₁ ^ 2 ∉ jacobianIdeal 1 3`.
  - Using the $S_3$-action `permParamRing` (`permParamRing_mem_jacobianIdeal_iff`) and `dualAnnihilator3`, `exceptional_orbit_not_mem_jacobianIdeal` proves that all $6$ $S_3$-orbit conjugates of `exceptionalTuple d` lie outside `jacobianIdeal d 3` for `d ∈ {2, 3, 4}`.
- **Formalization**: Membership is proved in `jacobianIdeal d 2` for `d = 2, 3` (`GroebnerDeg2AndN2`), in `jacobianIdeal d 3` for all root-leaf labelings outside the full $6$-element $S_3$-orbit for `d = 2, 3, 4` (`GroebnerDeg2AndN2`, `GroebnerDeg3`, `GroebnerDeg4`), and for the sum, product, and square of the canonical exceptional pairs in `jacobianIdeal d 3` (`d = 2, 3, 4`).

---

### 5. Section 5 (`main.tex:480–487`): Set Union `∪` Instead of Ideal Sum `+`

- **Source statements (`main.tex:480–487`)**:
  - Line 481 writes $z(\mathrm{fern}_{d,3}, (1,(2),(3),(1,1))) \in J_{2,3} \cup I_{\mathrm{nil-2}}$ (using $\mathrm{fern}_{d,3}$ with a degree-$2$ tuple and set union `∪`).
  - Line 486 writes $z(\mathrm{fern}_{d,3}, (1,(2),(3),(1,1))) \in J_{2,3} \cup I_{\mathrm{char}}$.
- **Note**: Set union `∪` requires the element to belong to $J_{2,3}$ or to $I_{\mathrm{nil-2}}$ (resp. $I_{\mathrm{char}}$) individually, which fails for all three ideals. The intended statement under the joint assumption $A^2 = 0$ (or vanishing characteristic polynomial coefficients) alongside $\mathrm{Jac}(f) = 1$ is membership in the **ideal sum** $J_{2,3} + I_{\mathrm{nil-2}}$ (resp. $J_{2,3} + I_{\mathrm{char}}$), and similarly at $d = 3$.
- **Formalized counterexamples (`Papers/arxiv_2111_03771/GroebnerNonMemAndIdeals.lean`)**:
  - `errataMatNil = !![1, 1, 1; 0, 0, 0; -1, -1, -1]` satisfies `errataMatNil ^ 2 = 0` and annihilates `charPolyIdeal 3`, while evaluating `z₁(2)` to `4` (`errataMatNil_eval`).
  - `exceptional_not_mem_nil2Ideal_deg2` (`z₁(2) ∉ nil2Ideal 3`) and `exceptional_not_mem_charPolyIdeal_deg2` (`z₁(2) ∉ charPolyIdeal 3`) combine with `permParamRing_exceptional_not_mem_jacobianIdeal` to prove `exceptional_not_mem_jacobianIdeal_union_nil2Ideal_deg2` and `exceptional_not_mem_jacobianIdeal_union_charPolyIdeal_deg2`.
- **Adjusted formulation and non-vacuity (`Papers/arxiv_2111_03771/GroebnerNonMemAndIdeals.lean`)**:
  - `exceptional_mem_jacobianIdeal_sup_nil2Ideal_deg2`, `exceptional_mem_jacobianIdeal_sup_charPolyIdeal_deg2`, `exceptional_mem_jacobianIdeal_sup_nil2Ideal_deg3`, and `exceptional_mem_jacobianIdeal_sup_charPolyIdeal_deg3` prove membership in `jacobianIdeal d 3 ⊔ nil2Ideal 3` and `jacobianIdeal d 3 ⊔ charPolyIdeal 3` for both `d = 2` and `d = 3`.
  - Non-vacuity of the joint hypotheses is witnessed by `nonVacNil2_witness` (nonzero $3 \times 3$ matrix with $M^2 = 0$ and $\mathrm{Jac}(f) = 1$ for $d = 2, 3, 4$), `nonVacChar0_witness` (nonzero matrix with $M^2 \neq 0$, vanishing characteristic coefficients, and $\mathrm{Jac}(f) = 1$ for $d = 2, 3$), and `nonVacCharNz_witness` (nonzero matrix with $\mathrm{Jac}(f) = 1$ at $d = 2$ and $\operatorname{tr}(M) = 2 \neq 0$, confirming $I_{\mathrm{char}} \not\subseteq J_{2,3}$).

---

### Minor Typographical and Notational Notes

- **`main.tex:68`**: Definition 1 writes $f_i(x_1,\ldots,x_n) = x_i - (\sum_{j=1}^n a_{i,j} x_r)^d$, a typographical slip for $x_j$; `degLinearPolyMap` uses $x_j$.
- **`main.tex:77`**: `\ref{g form}` refers to Equation `` (`main.tex:141`) rather than Lemma ``.
- **`main.tex:252`**: `where $B$ is the $\times n$ matrix` omits the leading `n` in `n \times n`.
- **`main.tex:260`**: In the proof of Lemma 4, `a_{k,l}^{d-1}` is a typographical slip for `a_{\lambda_k, l}^{d-1}`; the formalized proof (`rootLeafSum_fernMu`) uses the correct factor `A (lam k) l ^ (d - 1)`.
- **`main.tex:287`**: In the proof of Theorem 1, `\prod_{r=1}^{n-k}k a_{i_r,l}^{d-1}` contains a stray factor `k`.
- **`main.tex:436`**: Section 5 cites Theorem 1 for $z(\mathrm{fern}_{1,n}, \mu) \in J_{1,n}$. Because the explicit formula of Theorem 1 uses $2 \le d$ (Lemma 3), our formalization proves `rootLeafSum_fernTree_one_mem_jacobianIdeal` directly via `homogeneousComponent_det_one_sub_genericMatrix` and `charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one` (matching the proof of `rootLeafSum_fernMu_mem_jacobianIdeal` at $d = 1$).

## Source & Attribution

- **Title**: *On the Jacobian Conjecture and ideal membership for degree $d$-linear maps*
- **Author(s)**: Mario DeFranco
- **Copyright**: Copyright © 2021 Mario DeFranco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03771 (`arXiv:2111.03771v1`); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Reused Shared Carriers (`PaperLib`)

All formalizations operate on canonical shared types and APIs from `Mathlib` and `PaperLib`:

- `PaperLib.Combinatorics.RecursiveTree.LeafHeight`: `OrderedTree Unit` (`PlaneTree`), `OrderedTree.height`, `OrderedTree.numLeaves`.
- `PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent`: `MvPolynomial.jacobianMatrix`.
- `PaperLib.RingTheory.MvPowerSeries.InverseFunction`: `MvPowerSeries.originJacobian`, `IsFormalCoordAuto`, `formalCoordInv`, `substComp`, `eq_formalCoordInv_of_substComp_right`, `substComp_formalCoordInv_left`.
- `PaperLib.RingTheory.Jacobian.Birational`: `MvPolynomial.JacobianConjectureFor`, `HasPolyInverse`, `IsPolyInverse`, `jacobianConjectureFor_iff_det_eq_one`, `isPolyInverse_iff_eval`.
- `PaperLib.LinearAlgebra.Charpoly.PrincipalMinor`: `Matrix.principalMinor`, `Matrix.charpolyRev`, `Matrix.principalMinorSum`, `Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum`.

---

## Module Map

Root umbrella: [`Papers/arxiv_2111_03771.lean`](Papers/arxiv_2111_03771/) (exports the four sink modules below, transitively re-exporting all 27 leaves). Note that the paper indexes coordinates $1, \dots, n$ whereas Lean uses zero-based `Fin n` (`0, \dots, n - 1`).

1. **Core trees, maps, and formal inversion**:
   - `PlaneTrees.lean` — `ParamRing`, `genericMatrix`, `PlaneTree`, vertices/edges/labelings, `rootLeafSum`, `IsDRegular`, `fernTree`, `leftmostPath`, `inducedFernLabeling`, `fern_factorization` (Lemma 2), `rowScaledMatrix`, `tupleScaledMatrix`, `fernTupleRootLeaf`, `fernMu` (Def 8), `rootLeafSum_fernMu` (Lemma 4).
   - `DegreeLinearDefs.lean` — `degLinearPolyMap`, `degLinearEvalMap`, `IsDegLinearPolyMap`, `IsDegLinearMap` (Def 1), `degLinearPowerSeries`, `degLinearJacobian`, `jacobianCoeff`, `jacobianIdeal`, `alphaMultidegree` (Def 7).
   - `FormalInverse.lean` *(Sink 1)* — `height_lt_numLeaves_of_isDRegular`, `dRegularTreesLeHeight`, `degLinearTreeSeries`, `formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries` and `coeff_formalCoordInv_degLinearPowerSeries_eq_finsum` (Lemma 1 for $2 \le d$), `degLinearJacobian_eq_one_iff_eval`, `hasPolyInverse_degLinearPolyMap_of_finite_support`, `hasPolyInverse_degLinearPolyMap_of_jacobianConjecture`, `nonVac_finite_support_and_jacobian`, and the $d = 1$ divergence counterexample (`infinite_support_degOne_treeSummand`).
2. **Combinatorial Cayley–Hamilton and Theorem 1**:
   - `WalkPermConfigurations.lean` — first-repetition indices and cycle strings (`IsFirstRepPair`, `firstRepIndices`, `repSubstring`, Def 9), `charpolyRevCoeff`, `WalkPermTriple`, `tripleEquivSigma`, `tripleSign`, `tripleWeight`.
   - `CombinatorialCayleyHamilton.lean` — `straubingInvolution` (involution, sign reversal, weight preservation) proving `sum_tripleSign_mul_tripleWeight_eq_zero`, `cayleyHamilton_diag`, and `cayleyHamilton_offDiag` (Theorem 2).
   - `IdealMembership.lean` — `principalMinor_rowScaledMatrix`, `jacobianCoeff_alphaMultidegree` (Lemma 3 for $2 \le d$ and all $k$), $d = 1$ homogeneous-component bridge (`homogeneousComponent_det_one_sub_genericMatrix`, `charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one`), Theorem 1 (`pow_apply_eq_neg_sum_charpolyRevCoeff`, `rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff`, `rootLeafSum_fernMu_mem_jacobianIdeal`), and counterexamples `jacobianCoeff_alphaMultidegree_one_ne` and `rootLeafSum_fernMu_ne_neg_sum_genericMatrix_pow`.
3. **Gröbner basis certificates, orbit symmetries, non-membership, and ideal sums**:
   - `SparsePolyVerify.lean` — packed base-64 sparse monomial algebra (`SparsePoly`, `Poly3`), `degLinearJacPoly3`, `jacGenList`, and sound kernel-verified membership checkers (`evalPoly_mem_of_checkIdealCert`, `evalPoly_mem_of_checkIdealBatch`).
   - `FernSymmetry.lean` — $d = 1$ and $n = 0$ ideal membership (`rootLeafSum_fernTree_one_mem_jacobianIdeal`, `rootLeafSum_fernTree_zero`, `not_mem_jacobianIdeal_one`), $S_n$-equivariance `permParamRing`, canonical orbit reduction (`rootLeafSum_fernTree_fin2_orbit_reduce`, `rootLeafSum_fernTree_fin3_orbit_reduce`), and `ParamRing 3 →+* ParamRing 2` projection (`projParam32`).
   - `GroebnerDeg2AndN2.lean` — orbit reduction helpers (`rootLeafSum_fernTree_fin3_mem_jacobianIdeal_except`, `rootLeafSum_fernTree_fin3_mem_of_rep_cover`), complete $n = 2$ ($d = 2, 3$) membership (`rootLeafSum_fernTree_n2_deg2_mem_jacobianIdeal`, `rootLeafSum_fernTree_n2_deg3_mem_jacobianIdeal`), $n = 3, d = 2$ non-exceptional orbit membership (`rootLeafSum_fernTree_n3_deg2_member_orbits`), and $d = 2$ exceptional sum/product/square/radical membership.
   - `GroebnerTailCert.lean` — two-step fern tail factorization (`evalPoly_fernTailProdSparse`, `rootLeafSum_fernTree_fin3_mem_of_tail_or_full_cover`).
   - `GroebnerDeg3Orbits.lean` & `GroebnerDeg3.lean` *(Sink 2)* — certified $n = 3, d = 3$ non-exceptional orbit membership (`rootLeafSum_fernTree_n3_deg3_member_orbits`) and exceptional sum/product/square/radical membership (`fernExceptionalSum_deg3_mem_jacobianIdeal`, `fernExceptionalMul_deg3_mem_jacobianIdeal`, `fernExceptionalSq_deg3_mem_jacobianIdeal`).
   - `GroebnerDeg4Defs.lean`, `GroebnerDeg4Tails.lean`, `GroebnerDeg4Orbits1.lean`–`GroebnerDeg4Orbits10.lean`, `GroebnerDeg4Exceptional.lean`, & `GroebnerDeg4.lean` *(Sink 3)* — certified $n = 3, d = 4$ non-exceptional orbit membership (`rootLeafSum_fernTree_n3_deg4_member_orbits`) and exceptional sum/product/square/radical membership (`fernExceptionalSum_deg4_mem_jacobianIdeal`, `fernExceptionalMul_deg4_mem_jacobianIdeal`, `fernExceptionalSq_deg4_mem_jacobianIdeal`).
   - `GroebnerNonMemAndIdeals.lean` *(Sink 4)* — exact span `jacobianIdeal_three_eq_span_jacGenList`, linear dual annihilators `dualAnnihilator3` proving all $6$ $S_3$-orbit conjugates of `exceptionalTuple d` lie outside `jacobianIdeal d 3` for $d = 2, 3, 4$ (`exceptional_orbit_not_mem_jacobianIdeal`), `nil2Ideal` and `charPolyIdeal` (`charPolyIdeal_eq_jacobianIdeal_one`), ideal-sum certificates (`exceptional_mem_jacobianIdeal_sup_nil2Ideal_deg2`, `exceptional_mem_jacobianIdeal_sup_charPolyIdeal_deg2`, `exceptional_mem_jacobianIdeal_sup_nil2Ideal_deg3`, `exceptional_mem_jacobianIdeal_sup_charPolyIdeal_deg3`), Section 5 formalization notes counterexamples (`rootLeafSum_fernMu_not_mem_jacobianIdeal_one_two`, `errata_J13_counterexamples`, `exceptional_not_mem_jacobianIdeal_union_nil2Ideal_deg2`, `exceptional_not_mem_jacobianIdeal_union_charPolyIdeal_deg2`), and nontrivial matrix non-vacuity witnesses (`nonVacNil2_witness`, `nonVacChar0_witness`, `nonVacCharNz_witness`).

---

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2111_03771`. Compiled scope stops at `\end{document}` (`main.tex:542`); Section 6 (`Further work`, `main.tex:489–502`) contains open research directions only, and the post-`\end{document}` `\begin{comment}` block (`main.tex:544–566`) is excluded from the compiled paper.

| Compiled source item (`main.tex`) | Lean module | Key Lean declaration(s) | Status |
|:--- |:--- |:--- |:--- |
| Sec. 1, Eq. `` & truncation (`50–58`) | `FormalInverse.lean` | `degLinearJacobian_eq_one_iff_eval`, `hasPolyInverse_degLinearPolyMap_of_finite_support`, `hasPolyInverse_degLinearPolyMap_of_jacobianConjecture`, `nonVac_finite_support_and_jacobian` | Faithful (with non-vacuity witness) |
| Def. 1: degree $d$-linear map (`61–71`) | `DegreeLinearDefs.lean` | `degLinearPolyMap`, `degLinearEvalMap`, `IsDegLinearPolyMap`, `IsDegLinearMap`, `degLinearPowerSeries` | Faithful (`x_r` typo repaired to `x_j`) |
| Def. 2: algebra $R$, generic matrix $A$ (`79–84`) | `PlaneTrees.lean` | `ParamRing`, `paramVar`, `genericMatrix` | Faithful |
| Def. 3: plane trees, labelings, $w$, $z(T,\mu)$ (`87–112`) | `PlaneTrees.lean` | `PlaneTree`, `TreeVertex`, `TreeEdge`, `LabeledPlaneTree`, `RootLeafLabeledTree`, `AgreesWithRootLeaf`, `agreeingLabelings`, `edgeWeight`, `treeWeight`, `rootLeafSum` | Faithful |
| Lemma 1 (``, ``, `134–159`) | `FormalInverse.lean` | `degLinearTreeSeries`, `formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries`, `coeff_formalCoordInv_degLinearPowerSeries_eq_finsum`; `infinite_support_degOne_treeSummand` | Repaired (`2 ≤ d`; $d=1$ counterexample in `## Formalization Notes`) |
| Def. 4: height $h(T)$, $LP_n(T)$, $K(T,\lambda)$ (`161–162`) | `PlaneTrees.lean` | `OrderedTree.height`, `leftmostPath`, `interiorLeftmostVertices`, `SameOutsideLeftmostPath` | Faithful |
| Def. 5: $\mathrm{fern}_{d,n}$ (`164–166`) | `PlaneTrees.lean` | `fernTree`, `isDRegular_fernTree`, `height_fernTree` | Faithful |
| Def. 6: $d$-regular, $\lambda_{\mathrm{fern}}$ (`169–171`) | `PlaneTrees.lean` | `IsDRegular`, `inducedFernLabeling` | Faithful |
| Lemma 2 (``, `175–187`) | `PlaneTrees.lean` | `fern_factorization` | Faithful |
| Def. 7: $\mathrm{Jac}(f)$, $J_\alpha$, $J_{d,n}$ (`198–215`) | `DegreeLinearDefs.lean` | `degLinearJacobian`, `jacobianCoeff`, `jacobianIdeal`, `alphaMultidegree` | Faithful |
| Lemma 3 (``, `217–234`) | `IdealMembership.lean` | `coeff_degLinearJacobian_alphaMultidegree`, `jacobianCoeff_alphaMultidegree`, `jacobianCoeff_alphaMultidegree_one_ne` | Repaired (`2 ≤ d`, all `k`; $d=1$ counterexample in `## Formalization Notes`) |
| Def. 8: $\mu(i,j,l)$ (`243–244`) | `PlaneTrees.lean` | `fernMu`, `fernTupleRootLeaf` | Faithful |
| Lemma 4 (``, `248–267`) | `PlaneTrees.lean` | `rowScaledMatrix`, `tupleScaledMatrix`, `rootLeafSum_fernTupleRootLeaf`, `rootLeafSum_fernMu` | Faithful |
| Theorem 1 (``, `269–307`) | `IdealMembership.lean` | `pow_apply_eq_neg_sum_charpolyRevCoeff`, `rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff`, `rootLeafSum_fernMu_mem_jacobianIdeal`, `rootLeafSum_fernMu_ne_neg_sum_genericMatrix_pow` | Repaired (`B^k` & `2 ≤ d` for formula; membership for $1 \le d, n$; counterexample in `## Formalization Notes`) |
| Def. 9: first-rep indices & $C(\lambda)$ (`311–318`) | `WalkPermConfigurations.lean` | `IsFirstRepPair`, `firstRepIndices`, `repSubstring`, `WalkPermTriple`, `tripleEquivSigma`, `tripleSign`, `tripleWeight` | Faithful |
| Theorem 2 (``, ``, ``, `329–424`) | `CombinatorialCayleyHamilton.lean` | `straubingInvolution`, `straubingInvolution_involutive`, `sum_tripleSign_mul_tripleWeight_eq_zero`, `cayleyHamilton_diag`, `cayleyHamilton_offDiag` | Faithful |
| Sec. 5: $d = 1$ membership (`436`) | `FernSymmetry.lean` | `rootLeafSum_fernTree_one_eq_fernMu`, `rootLeafSum_fernTree_one_mem_jacobianIdeal`, `rootLeafSum_fernTree_zero`, `not_mem_jacobianIdeal_one` | Faithful (proved via `charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one`) |
| Sec. 5: $n = 2$, $d = 2, 3$ membership (`440–444`) | `GroebnerDeg2AndN2.lean`, `GroebnerNonMemAndIdeals.lean` | `rootLeafSum_fernTree_n2_deg2_mem_jacobianIdeal`, `rootLeafSum_fernTree_n2_deg3_mem_jacobianIdeal`, `rootLeafSum_fernMu_not_mem_jacobianIdeal_one_two` | Repaired (`J_{d,2}` for `J_{1,2}`; counterexample in `## Formalization Notes`) |
| Sec. 5: $n = 3$, $d = 2, 3, 4$ non-exceptional orbits (`452–461`) | `GroebnerDeg2AndN2.lean`, `GroebnerDeg3.lean`, `GroebnerDeg4.lean`, `GroebnerNonMemAndIdeals.lean` | `rootLeafSum_fernTree_n3_deg2_member_orbits`, `rootLeafSum_fernTree_n3_deg3_member_orbits`, `rootLeafSum_fernTree_n3_deg4_member_orbits`, `exceptional_orbit_not_mem_jacobianIdeal`, `errata_J13_counterexamples` | Repaired (`J_{d,3}` & full $6$-element $S_3$-orbit; counterexamples in `## Formalization Notes`) |
| Sec. 5: exceptional sums, products, squares & radicals (`462–473`) | `GroebnerDeg2AndN2.lean`, `GroebnerDeg3.lean`, `GroebnerDeg4Exceptional.lean` | `fernExceptionalSum_deg{2,3,4}_mem_jacobianIdeal`, `fernExceptionalMul_deg{2,3,4}_mem_jacobianIdeal`, `fernExceptionalSq_deg{2,3,4}_mem_jacobianIdeal` | Repaired (`J_{2,3}` at $d=2$; proves `z₁ * z₂`, `z₁ ^ 2`, and radical membership) |
| Sec. 5: $I_{\mathrm{nil-2}}$ & $I_{\mathrm{char}}$ ideal sums (`475–487`) | `GroebnerNonMemAndIdeals.lean` | `nil2Ideal`, `charPolyIdeal`, `exceptional_mem_jacobianIdeal_sup_nil2Ideal_deg{2,3}`, `exceptional_mem_jacobianIdeal_sup_charPolyIdeal_deg{2,3}`, `exceptional_not_mem_jacobianIdeal_union_nil2Ideal_deg2`, `exceptional_not_mem_jacobianIdeal_union_charPolyIdeal_deg2`, `nonVacNil2_witness`, `nonVacChar0_witness`, `nonVacCharNz_witness` | Repaired (ideal sum `+` for `∪`; counterexamples & non-vacuity in `## Formalization Notes`) |

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2111_03771'
lake exe axioms --module 'Papers.arxiv_2111_03771'
```
