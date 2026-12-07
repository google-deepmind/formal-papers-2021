# Integral Bases and Invariant Vectors for Weil Representations (`arXiv:2106.03247`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sections 1–5 of Shaul Zemel's *Integral Bases and Invariant Vectors for Weil Representations* inside `namespace Papers.arxiv_2106_03247`, built on canonical finite quadratic module, integral lattice, modular/metaplectic, and Weil representation carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

### Formalization and Statement Notes (`arXiv:2106.03247`)

This note documents the three statement/proof discrepancies encountered while formalizing Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations* (`arXiv:2106.03247`, published 2022-12-03, DOI `10.1007/s40993-022-00413-x`), verified against `main.tex`. Each entry below has a compiling counterexample theorem on genuine nondegenerate finite quadratic modules satisfying all standing assumptions of the paper, together with the corresponding sharp amended statement.

### 1. Section 3, Lemma 3.7 (`main.tex:297-300`): Congruence modulus at `p = 2`

- **Compiled source statement**: For any $\eta \in D$ and $\lambda \in D \setminus J^\perp$, the vector $\mathfrak{b}_{\eta,\lambda}^{H,J}$ defined via $l \in \mathbb{Z}$ with $\eta - l\lambda \in J^\perp$ is asserted to depend on $l$ only modulo $p$.
- **Note**: When $p = 2$ and $H^\perp$ contains elements $\tau$ with $2 \cdot \frac{\tau^2}{2} \neq 0 \pmod{\mathbb{Z}}$ (failure of the index-$II$ condition on $H^\perp$), changing $l$ by $p = 2$ shifts $\eta$ in $\mathfrak{a}_{\eta,\lambda}^{H^\perp}$ by $\delta \in H^\perp$ satisfying $(\tau, \delta) \equiv 2 \cdot \frac{\tau^2}{2} \pmod{\mathbb{Z}}$ for $\tau \in H^\perp$, so $\delta \notin H$ and $\mathfrak{b}_{\eta,\lambda}^{H,J}$ can change sign/phase when $l$ is replaced by $l + 2$.
- **Lean counterexample**: `Papers.arxiv_2106_03247.bwelldef_counterexample` (`Papers/arxiv_2106_03247/PrimeQuotient.lean`) on the nondegenerate finite quadratic module $A = u^{(2)}(2) \perp 2_1^{+1}$ (`(dyadicU 1).prod (dyadicCyclic 1 1)`) with $H = J$ isotropic of cardinality $2$, $\tilde{H}^\perp = H^\perp$, $\eta = 0$, and $\lambda = ((0, 1), 0) \notin J^\perp$, where $0 \equiv 2 \pmod{2}$ and $\eta - 0 \cdot \lambda, \eta - 2 \cdot \lambda \in J^\perp$, yet `vecBHJSum hA hc 0 η lam ≠ vecBHJSum hA hc 2 η lam`.
- **Amended statements**:
  - `Papers.arxiv_2106_03247.vecBHJSum_eq_of_modEq_two_mul_prime`: unconditional invariance modulo $2p$.
  - `Papers.arxiv_2106_03247.vecBHJSum_eq_of_modEq_prime`: invariance modulo $p$ under `Odd p ∨ ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0`.

### 2. Section 3, Proposition 3.9 (`main.tex:310-313`): Missing `IsIsotropic J` and dyadic index-$II$ hypotheses

- **Compiled source statement**: Proposition 3.9 states the action of $\rho_D(T)$ and $\rho_D(S)$ on $\mathfrak{b}_{\eta,\lambda}^{H,J}$ for "every such $H$, $J$, $\eta$, and $\lambda$" without explicitly requiring $J$ to be isotropic (a hypothesis deferred until Theorem 3.10) or imposing the index-$II$ condition on $H^\perp$ when $p = 2$.
- **Note**:
  1. If $J$ is not isotropic (even when $p = 2$ and $2 \cdot q(\tau) = 0$ on $H^\perp$), then $\xi_{H,\tilde{H}}$ need not lie in $J^\perp$, so $\eta + \lambda + \xi_{H,\tilde{H}}$ can move $\eta - l\lambda$ out of $J^\perp$ and alter the $l \bmod 2$ compatibility in $\rho_D(T)\mathfrak{b}_{\eta,\lambda}^{H,J}$.
  2. Even when $J$ is isotropic, if $p = 2$ and $2 \cdot q(\tau) \neq 0$ for some $\tau \in H^\perp$, the failure of $p$-periodicity in Lemma 3.7 propagates to the $\rho_D(T)$ formula on $\mathfrak{b}_{\eta,\lambda}^{H,J}$.
- **Lean counterexamples** (`Papers/arxiv_2106_03247/PrimeQuotientBasis.lean`):
  - `Papers.arxiv_2106_03247.formbHJ_counterexample_nonisotropic`: on $A = 4_1^{+1} \perp u^{(2)}(2)$ (`(dyadicCyclic 2 1).prod (dyadicU 1)`), $H = J = \langle (2, (0, 0)) \rangle$ is quasi-isotropic of order $2$ and $2 \cdot q(\tau) = 0$ on $H^\perp$, yet $J$ is not isotropic and the $\rho_D(T)$ formula fails.
  - `Papers.arxiv_2106_03247.formbHJ_counterexample_dyadic`: on $A = u^{(2)}(2) \perp 2_1^{+1}$ (`(dyadicU 1).prod (dyadicCyclic 1 1)`), $H = J$ is isotropic of order $2$, yet $2 \cdot q(\tau) \neq 0$ for $\tau \in H^\perp$ and the $\rho_D(T)$ formula fails.
- **Amended statements**: `Papers.arxiv_2106_03247.formbHJ_T_repaired`, `Papers.arxiv_2106_03247.formbHJ_S_repaired` (`PrimeQuotientAction.lean`), `Papers.arxiv_2106_03247.weilRep_vecBHJ_of_isIsotropic_J` (Theorem 3.10), and the unconditional monomial basis actions `weilRep_vecBHJPerpBasis_monomial`, `weilRep_mpT_vecBHJPerpBasis_monomial`, and `weilRep_mpS_vecBHJPerpBasis_monomial` (`PrimeQuotientBasis.lean`).

### 3. Section 4, proof of Theorem 4.7 (`main.tex:441-443`): Quotient `H/J` in `J⊥/J`

- **Compiled source proof**: In the proof of Theorem 4.7, after reducing to prime-power cardinality and choosing a maximal quasi-isotropic subgroup $H \subseteq D$ with $A = H^\perp / H \neq \{0\}$ and an isotropic subgroup $J \subseteq H$ of cardinality $p$, the final sentence describes $H/J$ as "a maximal isotropic subgroup in $B$" ($B = J^\perp / J$) to apply induction on maximal isotropic cardinality.
- **Note**: When $p = 2$ and $H$ is strictly quasi-isotropic, $H/J$ is maximal quasi-isotropic in $B$, not isotropic (while the maximal isotropic subgroup $H_0/J$ of $H/J$ need not be maximal isotropic in $B$, even though every isotropic subgroup of $B$ still has cardinality at most $|H/J|$ and strictly smaller than the maximal isotropic cardinality of $D$).
- **Lean counterexample**: `Papers.arxiv_2106_03247.fin_proof_quasiIsotropic_not_isotropic_counterexample` (`Papers/arxiv_2106_03247/IntegralBasis.lean`) on the $2$-adic nondegenerate module $D = u^{(2)}(2) \perp 4_1^{+1} \perp 2_1^{+1}$ ($|D| = 2^5$), where $H$ is maximal quasi-isotropic of cardinality $4$ with $H^\perp \neq H$ ($A = H^\perp/H \cong 2_1^{+1} \neq \{0\}$), $J \leq H$ is isotropic of cardinality $2$, and the image $(H \cap J^\perp)/J$ in $J^\perp/J$ is not isotropic.
- **Status of Theorem 4.7**: Theorem 4.7 remains true unconditionally and is formalized under standard Lean axioms in `Papers.arxiv_2106_03247.hasIntegralWeilBasis` (`Papers/arxiv_2106_03247/IntegralBasis.lean`).

## Source & Attribution

- **Title**: *Integral Bases and Invariant Vectors for Weil Representations*
- **Author(s)**: Shaul Zemel
- **Copyright**: Copyright © 2022 Shaul Zemel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03247 (`arXiv:2106.03247v1`); DOI: https://doi.org/10.1007/s40993-022-00413-x; Research in Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom profile**: All declarations across all 27 modules in `Papers/arxiv-2106.03247/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Compiled source coverage**: All formalizable theorems, propositions, lemmas, corollaries, and formal remarks across Sections 1–5 of `main.tex` are formalized:
  - **Section 1** (`Basic.lean`): Eq. (3), Lemmas 1.1, 1.3, 1.5, 1.6, Corollaries 1.4, 1.8, and Remarks 1.2, 1.7, 1.9 (with Eq. (1)–(2) imported from `TauCeti` / `PaperLib`).
  - **Section 2** (`TrivialQuotient.lean`, `CyclicPrelim.lean`, `CyclicDecomp.lean`, `CyclicRepProj.lean`, `CyclicRepDecomp.lean`, `CyclicRepScaling.lean`, `CyclicRep.lean`): Eqs. (4)–(8), Lemma 2.1, Theorem 2.2, Lemma 2.3, Theorem 2.4, Remarks 2.5–2.6, Proposition 2.7, and Theorem 2.8.
  - **Section 3** (`PrimeMilgram.lean`, `PrimeQuotient.lean`, `PrimeQuotientAction.lean`, `PrimeQuotientBasis.lean`): Eq. (9), Lemmas 3.1, 3.2, Proposition 3.3, Remark 3.4, Lemma 3.5, Corollary 3.6, Lemma 3.7 (repaired, with counterexample), Corollary 3.8, Proposition 3.9 (repaired, with dual counterexamples), Theorem 3.10 (repaired), Remark 3.11, and the monomial basis action of Remark 3.12 (`weilRep_vecBHJPerpBasis_monomial`).
  - **Section 4** (`VandermondePoly.lean`, `VandermondeBasis.lean`, `IntegralBasisCore.lean`, `OddCyclotomic.lean`, `OddEigenbasis.lean`, `IntegralBasisOdd.lean`, `IntegralBasisGenerators.lean`, `IntegralBasis.lean`): Lemmas 4.1–4.3, Proposition 4.4, Lemma 4.5, Proposition 4.6, and Theorem 4.7 (`hasIntegralWeilBasis`, together with the proof-step formalization note counterexample).
  - **Section 5** (`InvariantVectorsCore.lean`, `HyperbolicInvariants.lean`, `HyperbolicCyclicInvariants.lean`, `HyperbolicLatticeInvariants.lean`, `PrimeFieldOrbits.lean`, `PrimeFieldSubspaceOrbits.lean`, `PrimeFieldInvariants.lean`): Lemma 5.1, Remark 5.2, Lemma 5.3, Theorem 5.4, Corollary 5.5, Eq. (10), Theorem 5.6 (`finrank_weilInvariantSubspace_prime_field` and `finrank_weilInvariantSubspace_prime_field_qBinom`), plus concrete intended-domain witness theorems (`primeFieldInvariants_witness_odd_d2_r1`, `primeFieldInvariants_witness_dyadic_d1_r2`).
- **Expository remarks left as prose**: Post-remark expository commentary without numbered theorem/lemma status—the finer root-of-unity order reductions in Remark 3.12, the Section 3 concluding remark on $G$-equivariant $\tilde{H}^\perp$, the Section 4 alternative even-polynomial construction for $\mathfrak{a}_{k,0}^{D,+}$, the Section 5 computations for $G_{N,M}$ after Corollary 5.5, and the open questions / $d = 1$ generator formulas after Theorem 5.6—is outside the formal theorem inventory.
- **Discrepancies & repairs**: Three source discrepancies (Lemma 3.7, Proposition 3.9, and the inductive proof sentence of Theorem 4.7) have compiling Lean counterexamples and amended theorems documented in `## Formalization Notes`. In addition, routine presentation typos are handled transparently in the Lean statements: Lemma 4.1 uses `natDegree ≤ 2 * n + 2 * h - 1` (since `P_{1,1} = 0`), Lemma 4.2 writes `N_h` with lower-triangular column-operation indices `j = h ≤ i` (`vdmN`), and Proposition 2.7 uses the character `ψ` consistently across Eq. (7) and its specializations.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2106_03247.*`) |
|:--- |:--- |:--- |
| §1 Eq. (3), Lem. 1.1, Rmk. 1.2 | `Basic.lean` | `vecH`, `weilInner_vecH`, `basisVecH`, `vecH_bot`, `weilRep_mpT_vecH_bot`, `weilRep_mpS_vecH_bot` |
| §1 Lem. 1.3, Cor. 1.4, Lem. 1.5 | `Basic.lean` | `IsQuasiIsotropic`, `xiH`, `xiH_spec`, `isotropicPart`, `index_isotropicPart_of_not_isIsotropic`, `xiLH` |
| §1 Lem. 1.6, Rmk. 1.7, Cor. 1.8, Rmk. 1.9 | `Basic.lean` | `weilRep_mpS_vecH`, `weilRep_mpT_zpow_vecH`, `sl2zVecAct`, `mp2zVecAct`, `arrowOp`, `weilRep_comp_arrowOp`, `arrowOp_comp_arrowOp` |
| §2 Eq. (4), Lem. 2.1, Thm. 2.2 | `TrivialQuotient.lean` | `IsSelfDual`, `cocycleQ`, `cocycleQ_mul`, `weilRep_selfDual_isIsotropic`, `weilRepSL2Z_selfDual_isIsotropic` |
| §2 Lem. 2.3, Eqs. (5)–(6), Thm. 2.4, Rmks. 2.5–2.6 | `TrivialQuotient.lean` | `gammaOdd_structure`, `qisoChar`, `twistAct`, `twistQ`, `weilRep_selfDual_quasiIsotropic`, `qiso_orderFour_dichotomy` |
| §2 Eqs. (7)–(8), Prop. 2.7 | `TrivialQuotient.lean` | `vecHAut`, `vecHSign`, `weilInner_vecHAut`, `weilRep_mpS_vecHAut`, `weilRep_mpT_zpow_vecHAut`, `weilRep_selfDual_isIsotropic_vecHAut`, `weilRep_selfDual_quasiIsotropic_vecHAut` |
| §2 Thm. 2.8 (cyclic subgroups & automorphisms) | `CyclicPrelim.lean`, `CyclicDecomp.lean` | `cyclicSubgroup`, `isIsotropic_cyclicSubgroup_iff`, `orthoGroupEquivPiUnits`, `IsCyclicAdmissible`, `orthoQuotientHom_surjective` |
| §2 Thm. 2.8 (projections, scaling, decomposition) | `CyclicRepProj.lean`, `CyclicRepDecomp.lean`, `CyclicRepScaling.lean`, `CyclicRep.lean` | `arrowProj`, `cyclicIrredSubrep`, `cyclicIrredSubrep_orthogonal`, `iSup_cyclicIrredSubrep_eq_top`, `isIrreducible_cyclicIrredSubrepresentation`, `cyclic_weilRep_decomp` |
| §3 Lems. 3.1–3.2, Prop. 3.3 | `PrimeMilgram.lean` | `vecH_sup_decomposition`, `weilRep_mpT_zpow_vecH_sup`, `quasiIsotropicScaling`, `sum_expCircle_orthogonalQuotient_eq_gaussSum`, `weilRep_mpS_mul_mpT_zpow_vecH_perp` |
| §3 Lem. 3.5, Cor. 3.6, Eq. (9), Lem. 3.7, Cor. 3.8 | `PrimeQuotient.lean` | `exists_complement_orthogonalComplement_mod_isotropicPart`, `IsQuasiIsotropicComplement`, `xiHComp`, `xiLComp`, `vecBHJ`, `vecBHJSum_eq_of_modEq_two_mul_prime`, `vecBHJSum_eq_of_modEq_prime`, `bwelldef_counterexample`, `weilInner_vecBHJ` |
| §3 Rmk. 3.4, Prop. 3.9 (repaired), Thm. 3.10 | `PrimeQuotientAction.lean` | `weilRep_mpS_mul_mpT_zpow_vecHAut_perp`, `weilRep_mpS_mul_mpT_zpow_vecHSign_perp`, `formbHJ_T_repaired`, `formbHJ_S_repaired`, `weilRep_vecBHJ_of_isIsotropic_J` |
| §3 Prop. 3.9 formalization notes, Rmks. 3.11–3.12 | `PrimeQuotientBasis.lean` | `formbHJ_counterexample_nonisotropic`, `formbHJ_counterexample_dyadic`, `VecBHJPerpIdx`, `vecBHJPerpBasis`, `isCompl_range_arrowOp_vecBHJPerpSubmodule`, `weilRep_vecBHJPerpBasis_monomial` |
| §4 Lem. 4.1 | `VandermondePoly.lean` | `oddBinomPoly`, `fPolyRec`, `fRec`, `fRec_order_ge`, `fRec_phiSeries_order_ge` |
| §4 Lems. 4.2–4.3, Prop. 4.4 | `VandermondeBasis.lean` | `vdmL`, `vdmU`, `vandermonde_eq_vdmL_mul_vdmU`, `vdmL_eq_prod_vdmN_vdmD`, `withflhr_step`, `withflhr_L_inv`, `vandermonde_antidiag_system_integral` |
| §4 Lem. 4.5 (`p^{±1}` integral basis) | `OddCyclotomic.lean`, `OddEigenbasis.lean`, `IntegralBasisOdd.lean` | `isIntegral_sqrt_div_prod_one_sub`, `oddEigBasis`, `oddIntBasis`, `oddCyclic_prime_hasIntegralWeilBasis` |
| §4 Structural closure, generators, Prop. 4.6, Thm. 4.7 | `IntegralBasisCore.lean`, `IntegralBasisGenerators.lean`, `IntegralBasis.lean` | `HasIntegralWeilBasis`, `hasIntegralWeilBasis_of_isSelfDual`, `hasIntegralWeilBasis_of_isIsotropic_prime_step`, `anisotropic_primePow_hasIntegralWeilBasis`, `fin_proof_quasiIsotropic_not_isotropic_counterexample`, `hasIntegralWeilBasis` |
| §5 Def., Lem. 5.1, Rmk. 5.2, Lem. 5.3 | `InvariantVectorsCore.lean` | `weilInvariantSubspace`, `weilInvariantSubspace_eq_bot_of_odd_gaussSign`, `weilInvariantSubspace_eq_bot_of_compl_isoSet_surjective`, `sl2_zmod_generatingPair_card_orbits` |
| §5 Thm. 5.4 (`U_G`) | `HyperbolicInvariants.lean` | `finrank_weilInvariantSubspace_hyperbolic` |
| §5 Cor. 5.5 (`U_N`, `II_{1,1}(N)`) | `HyperbolicCyclicInvariants.lean`, `HyperbolicLatticeInvariants.lean` | `finrank_weilInvariantSubspace_hyperbolic_zmod`, `hyperbolicCyclicBasis`, `scaledHyperbolicLattice`, `scaledHyperbolicDiscriminantIsometry`, `finrank_weilInvariantSubspace_scaledHyperbolic`, `scaledHyperbolicCyclicBasis` |
| §5 Eq. (10), Thm. 5.6 (`𝔽_p` invariants) | `PrimeFieldOrbits.lean`, `PrimeFieldSubspaceOrbits.lean`, `PrimeFieldInvariants.lean` | `fpWeilRep`, `perpWeilRep`, `finrank_perpWeilRep_invariants_eq_sum_orbits`, `finrank_perpWeilRep_invariants_prime_field`, `finrank_weilInvariantSubspace_prime_field_qBinom`, `finrank_weilInvariantSubspace_prime_field`, `primeFieldInvariants_witness_odd_d2_r1`, `primeFieldInvariants_witness_dyadic_d1_r2` |
