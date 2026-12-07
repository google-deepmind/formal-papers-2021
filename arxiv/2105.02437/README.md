# Formalization of *The Yang-Baxter paradox* (`arXiv:2105.02437v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jon Links, *The Yang-Baxter paradox* (`arXiv:2105.02437v2`, J. Phys. A: Math. Theor. **54** (2021) 254001), inside `namespace Papers.arxiv_2105_02437`.

## Source & Attribution

- **Title**: *The Yang-Baxter paradox*
- **Author(s)**: Jon Links
- **Copyright**: Copyright © 2021 Jon Links (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02437 (`arXiv:2105.02437v2`); DOI: https://doi.org/10.1088/1751-8121/abfe48; J. Phys. A: Math. Theor. 54 (2021) 254001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, corollaries, remarks, and concrete non-vacuity models in `main.tex` (`arXiv:2105.02437v2`, compiled through `\end{document}` at line 760) are formalized with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using no external axiomatized theorems or open-conjecture axioms.

Two Section 3 Gaudin-parameterization discrepancies in the paper's intermediate transfer-matrix formulas (opposite-sign parameters $\varepsilon_j = -\varepsilon_k$ making $\varepsilon_j^2 - \varepsilon_k^2 = 0$ in $\theta_{jk}$, and the $U = 0$ pole of $2\beta = U^{-1}$ and $H = 2U \sum_j \pi(\mathcal{T}_j)$) are witnessed by formal counterexamples in [Formalization Notes](#formalization-notes) and [Errata.lean](Papers/arxiv_2105_02437/Errata.lean), with sharp `U ≠ 0` and squared-distinctness hypotheses on the direct Gaudin-transfer lemmas (`linksHam_eq_two_mul_U_sum_gaudinOp`, `linksConservedFamily`, `isFunctionallyIndependent_linksConservedFamily`). By unitary sign-flip gauge equivalence and site/cluster grouping (`ModeReduction.lean` and `ClusterIntegrability.lean`), the full headline **Proposition 1** (`isYangBaxterIntegrable_linksHam`), **Corollary 2** (`isCompletelyIntegrable_linksHam`), and **Proposition 2** (`isYangBaxterIntegrable_paradoxHam`) hold without squared-distinctness restrictions across all $U \in \mathbb{R}$. Note also that `GaudinModel.{laxT11,laxT22,transferMatrix}` and `linksTransferMatrix` omit the central scalar term $\sum_{j=1}^L \frac{u^2}{u^2 - \varepsilon_j^2} I$ present in `main.tex` L278–281, L308; this shifts only a central scalar multiple of $1$ in the partial-fraction expansion while leaving all Casimirs, Gaudin operators, and commutators unchanged. Section 1 (Introduction) and Section 5 (Discussion) are expository prose with no numbered mathematical claims.

## Module Architecture

### Paper Formalization (`Papers/arxiv_2105_02437/`)

- [`Papers/arxiv_2105_02437.lean`](Papers/arxiv_2105_02437/): Root umbrella module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2105_02437/Defs.lean): Section 2 boson creation/annihilation operators (`bosonCreate`, `bosonAnnihilate`, `modeNumberOp`), `IsNontrivialPoly`, Definition 1 (`IsBosonicHamiltonian`, `HasDegreesOfFreedom`), Definition 2 (`IsConservedOperator`), Definition 3 & Remark 2 (`ConservesTotalNumber`, sector invariance, factorial dimension identity), Definition 4 (`IsFunctionallyDependent`, `IsFunctionallyIndependent`), Definition 5 (`IsCompletelyIntegrable`), Definition 6 (`IsYangBaxterIntegrable`), and invariance under scalar shifts, mode renaming (`weylRenameEquiv`), and unitary Bogoliubov mode-mixing (`WeylAlgebra.weylUnitaryAlgEquiv`).
- [`BoseHubbard.lean`](Papers/arxiv_2105_02437/BoseHubbard.lean): Remark 1 (`vacuumState`, `vacuumProjector`, and `vacuumProjector_not_mem_range_fockRep` proving $P_0 = |0\rangle\langle 0|$ is not a finite polynomial in the Weyl algebra) and Subsection 2.1 (`boseHubbardHam`, dimer functional independence, complete integrability, and Yang–Baxter integrability).
- [`JordanSchwinger.lean`](Papers/arxiv_2105_02437/JordanSchwinger.lean): Section 3 multi-site Hamiltonian `linksHam`, the Jordan–Schwinger homomorphism `jordanSchwingerHom` from `GaudinModel.MultiSl2UEA ℂ (Fin L)` into `WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m)`, the Gaudin identity `linksHam_eq_two_mul_U_sum_gaudinOp`, the transfer matrix `linksTransferMatrix`, the squared-distinct Gaudin proof `isYangBaxterIntegrable_linksHam_of_sq_ne`, Remark 5 (`weylRenameEquiv_linksHam_dimer`), Corollary 1 (`linksConservedFamily`, `commute_linksConservedFamily`, `isConservedOperator_linksConservedFamily`), and polynomial nontriviality of `jordanSchwingerHom` images (`isNontrivialPoly_jordanSchwinger_{gaudinOp,casimir}`).
- [`ModeReduction.lean`](Papers/arxiv_2105_02437/ModeReduction.lean): Characterization `isBosonicHamiltonian_linksHam`, diagonal unitary sign-flip `signFlipUnitary` (`linksHam_abs_eq_weylUnitaryAlgEquiv`), site/cluster grouping (`exists_linksHam_grouped_of_nonneg`, `exists_linksHam_grouped_of_injective_ne_zero`), and full **Proposition 1 (``, `isYangBaxterIntegrable_linksHam`)** across all $U \in \mathbb{R}$ and arbitrary $\varepsilon$ with $U \neq 0 \lor \exists j, \varepsilon_j \neq 0$.
- [`CompleteIntegrability.lean`](Papers/arxiv_2105_02437/CompleteIntegrability.lean): Section 3 algebraic independence lemma (`isFunctionallyIndependent_linksConservedFamily`, proved rigorously for each fixed $U \neq 0$ via PBW degree-4 homogeneous slices and the Jacobian criterion), the free-boson $U = 0$ construction (`isCompletelyIntegrable_linksHam_of_zero_U`), and the squared-distinct case `isCompletelyIntegrable_linksHam_of_sq_ne`.
- [`ClusterIntegrability.lean`](Papers/arxiv_2105_02437/ClusterIntegrability.lean): Cluster operators (`modeTotalNumber`, `singleModeCasimir`), algebraic independence on size-$1$/$2$ grouped clusters (`isCompletelyIntegrable_linksHam_grouped`), and full **Corollary 2 (``, `isCompletelyIntegrable_linksHam`)** for all $U \in \mathbb{R}$ and arbitrary injective nonzero parameters $\varepsilon$ without $\varepsilon_j^2 \neq \varepsilon_k^2$.
- [`ParadoxModel.lean`](Papers/arxiv_2105_02437/ParadoxModel.lean): Section 4.1 Hermitian-matrix paradox Hamiltonian `paradoxHam`, Bogoliubov diagonalization (`paradoxHam_add_U_eq_weylUnitaryAlgEquiv`), **Proposition 2 (`isYangBaxterIntegrable_paradoxHam`)**, and the one-particle sector unitary block equivalence `fockRepSector_one_paradoxHam_equiv` ($\mathbb{H}(1) \cong A \oplus (-A)$).
- [`ExactSolvabilityParadox.lean`](Papers/arxiv_2105_02437/ExactSolvabilityParadox.lean): Section 4.1–4.2 `HasMultiplicityFreeSpectrum`, `ExactSolvabilityAxioms1`, `ExactSolvabilityAxioms2`, Proposition 3 (`not_isSolved_paradoxHam` under explicit unitary invariance `hU_inv`), Corollary 3 (`not_exists_exactSolvabilityAxioms1_of_yangBaxterIntegrable_imp`), Corollary 4 (`isCompletelyIntegrable_paradoxHam_of_pos_eigs`, `not_isSolved_paradoxHam_of_ax2`), Corollary 5 (`not_exists_exactSolvabilityAxioms2_of_completelyIntegrable_imp`), concrete inhabitation models (`concreteExactSolvabilityPred`, `concreteExactSolvabilityPred_unitary_invariant`, `concreteExactSolvabilityPred_id_solved_dim_two`, `concreteExactSolvabilityAx1`, `concreteExactSolvabilityAx2`), and a concrete $2 \times 2$ non-diagonal Hermitian witness (`concrete_two_by_two_paradoxHam_integrable`).
- [`Errata.lean`](Papers/arxiv_2105_02437/Errata.lean): Formal Section 3 counterexamples for opposite-sign parameters (`erratum_opposite_sign_injective`, `erratum_opposite_sign_denom_zero`) and the $U = 0$ Gaudin formula pole (`erratum_zero_U_formula_mismatch`).

### Supporting Canonical Library Modules (`PaperLib/`)

- `PaperLib.RingTheory.WeylAlgebra.OrderedEval`: Involution `StarRing` on `WeylAlgebra R σ`, subalgebras `supportedIn`, ordered multivariate evaluation `mvEvalOrdered` and `mvEvalCommAlgHom`, degree-slice polynomial equivalence `sliceMvPolyEquiv`, and functional-independence transfer from homogeneous PBW slices.
- `PaperLib.RingTheory.WeylAlgebra.FockSpace`: Bargmann–Fock Hilbert space `BargmannFockSpace σ`, faithful star-representation `fockRep`, unitary mode-mixing `weylUnitaryAlgEquiv` and `fockUnitaryEquiv`, `totalNumberOp`, finite-dimensional sectors `particleSector σ n`, factorial dimension formula, and orthogonal block decomposition.
- `PaperLib.RingTheory.Jacobian.AlgebraicIndependence`: Jacobian determinant criterion over fields of characteristic zero (`MvPolynomial.algebraicIndependent_of_det_jacobian_eval_ne_zero` and two-variable form).
- `PaperLib.Algebra.QuantumGroup.GaudinModel.RMatrix`: Skrypnyk non-skew-symmetric classical $r$-matrix (`skrypnykRMatrix`), classical Yang–Baxter equation (`skrypnykRMatrix_cybe`), and boundary matrix compatibility (`boundaryMat_comm_rMatrix`).
- `PaperLib.Algebra.QuantumGroup.GaudinModel.MultiSl2`: Multi-site universal enveloping algebra `MultiSl2UEA K ι`, generators (`sl2Z`, `sl2Plus`, `sl2Minus`), universal property `liftMultiSl2`, and central Casimir invariants `casimir`.
- `PaperLib.Algebra.QuantumGroup.GaudinModel.LaxTransfer`: Skrypnyk–Gaudin Lax matrix `laxMatrix`, $r$-matrix commutator identity `laxMatrix_comm_rMatrix`, algebraic transfer matrix `transferMatrix`, partial-fraction expansion into Gaudin Hamiltonians `gaudinOp`, mutual commutativity `commute_gaudinOp`, global sum identity `sum_gaudinOp`, and `commute_transferMatrix`.

## Source-to-Lean Correspondence (`main.tex`)

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2105_02437` |
| :--- | :--- |
| Bosonic CCRs (L95–100) | `bosonCreate`, `bosonAnnihilate`, `comm_bosonAnnihilate_bosonCreate_self`, `commute_bosonAnnihilate_bosonCreate_of_ne`, `commute_bosonAnnihilate`, `commute_bosonCreate` |
| Definition 1 (``, L101–104) | `IsNontrivialPoly`, `IsBosonicHamiltonian`, `HasDegreesOfFreedom` |
| Definition 2 (``, L108–113) | `IsConservedOperator` |
| Remark 1 (L115–122) | `vacuumState`, `vacuumProjector`, `vacuumProjector_idem`, `isSymmetric_vacuumProjector`, `vacuumProjector_not_mem_range_fockRep` |
| Definition 3 (``, L124–135) | `WeylAlgebra.totalNumberOp`, `ConservesTotalNumber` |
| Remark 2 (``, L137–149) | `fockRep_preserves_particleSector_and_orthogonal`, `finrank_particleSector_remark2`, `fockRepSector_totalNumberOp_remark2` |
| Definition 4 (L150–153) | `IsFunctionallyDependent`, `IsFunctionallyIndependent` |
| Definition 5 (``, L155–164) | `IsCompletelyIntegrable` |
| Definition 6 (``, L172–178) | `IsYangBaxterIntegrable` |
| Subsec. 2.1 (``, L184–195) | `boseHubbardHam`, `isBosonicHamiltonian_and_dof_boseHubbardHam`, `isFunctionallyIndependent_boseHubbardHam_dimer`, `isCompletelyIntegrable_boseHubbardHam_dimer`, `isYangBaxterIntegrable_boseHubbardHam_dimer` |
| Sec. 3 model (``, ``, L203–220) | `ModeIndex`, `speciesANumberOp`, `speciesBNumberOp`, `linksHam`, `isBosonicHamiltonian_linksHam`, `isBosonicHamiltonian_and_dof_linksHam` |
| Proposition 1 (``, L221–345) & Appendix (L545–644) | `GaudinModel.skrypnykRMatrix_cybe`, `GaudinModel.laxMatrix_comm_rMatrix`, `GaudinModel.commute_gaudinOp`, `GaudinModel.commute_transferMatrix`, `jordanSchwingerHom`, `linksHam_eq_two_mul_U_sum_gaudinOp`, `linksTransferMatrix`, `signFlipUnitary`, `linksHam_abs_eq_weylUnitaryAlgEquiv`, `exists_linksHam_grouped_of_nonneg`, `isYangBaxterIntegrable_linksHam_of_sq_ne`, `isYangBaxterIntegrable_linksHam` |
| Remark 5 (L346–348) | `dimerModeEquiv`, `weylRenameEquiv_linksHam_dimer` |
| Corollary 1 (``, L350–356) | `linksConservedFamily`, `commute_linksConservedFamily`, `isConservedOperator_linksConservedFamily` |
| Sec. 3 Lemma (L358–391) | `isFunctionallyIndependent_linksConservedFamily` |
| Corollary 2 (``, L392–394) | `isCompletelyIntegrable_linksHam_of_zero_U`, `isCompletelyIntegrable_linksHam_of_sq_ne`, `isCompletelyIntegrable_linksHam_grouped`, `isCompletelyIntegrable_linksHam` |
| Axioms 1 (``, L408–415) | `ExactSolvabilityAxioms1` |
| Sec. 4.1 model (``, L421–441) | `speciesCNumberOp`, `speciesDNumberOp`, `paradoxHam`, `isBosonicHamiltonian_and_dof_paradoxHam` |
| Proposition 2 (``, L442–454) | `paradoxHam_add_U_eq_weylUnitaryAlgEquiv`, `isYangBaxterIntegrable_paradoxHam` |
| Proposition 3 (``, L459–486) | `opDirectSum`, `particleSectorBlockDecomposition`, `fockRep_conj_particleSectorBlockDecomposition`, `fockRepSector_one_paradoxHam_equiv`, `not_isSolved_paradoxHam` |
| Corollary 3 (L488–496) | `not_exists_exactSolvabilityAxioms1_of_yangBaxterIntegrable_imp` |
| Axioms 2 (``, L501–509) | `HasMultiplicityFreeSpectrum`, `ExactSolvabilityAxioms2`, `ExactSolvabilityAxioms2.toAxioms1` |
| Corollary 4 (``, L515–518) | `isCompletelyIntegrable_paradoxHam_of_pos_eigs`, `not_isSolved_paradoxHam_of_ax2` |
| Corollary 5 (L520–528) | `not_exists_exactSolvabilityAxioms2_of_completelyIntegrable_imp` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2105_02437'
lake exe axioms --module 'Papers.arxiv_2105_02437'
```

## Formalization Notes

This note documents two Section 3 Gaudin-parameterization discrepancies identified while formalizing Jon Links, *The Yang-Baxter paradox* (`arXiv:2105.02437v2`, J. Phys. A: Math. Theor. **54** (2021) 254001), together with the formal witnessing theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2105_02437/Errata.lean`](Papers/arxiv_2105_02437/Errata.lean).

### 1. Opposite-sign spectral parameters $\varepsilon_j + \varepsilon_k = 0$ (`main.tex` L220, L315, L350–394, L554, L570)

- **Source statement**: Section 3 (`main.tex` L220) introduces $\{\varepsilon_j : j = 1, \dots, L\}$ solely as *"a set of arbitrary, pairwise distinct, real parameters"* (and the independence lemma at `main.tex` L359 and Corollary 2 at `main.tex` L393 add $\varepsilon_j \neq 0$). However, the two-site Gaudin coupling (`main.tex` L315, L554) is defined as
  $$\theta_{jk} = \frac{4\varepsilon_j^2}{\varepsilon_j^2 - \varepsilon_k^2} S_j^z S_k^z + \frac{2\varepsilon_j\varepsilon_k}{\varepsilon_j^2 - \varepsilon_k^2}(S_j^+ S_k^- + S_j^- S_k^+), \qquad j \neq k,$$
  and the Appendix proof (`main.tex` L570) invokes $\theta_{jk} + \theta_{kj} = 4 S_j^z S_k^z$.
- **Discrepancy**: Pairwise distinctness of nonzero real parameters $\varepsilon_j \neq \varepsilon_k$ does not exclude opposite-sign pairs $\varepsilon_j = -\varepsilon_k$, for which $\varepsilon_j^2 - \varepsilon_k^2 = 0$, leaving the direct Gaudin rational coupling $\theta_{jk}$ singular in the Section 3 Gaudin transfer proof formulas (`main.tex` L315, L350–394, L554).
- **Formal witness**: In `Papers.arxiv_2105_02437`:
  - `Papers.arxiv_2105_02437.erratum_opposite_sign_injective` proves `Function.Injective (![1, -1] : Fin 2 → ℝ)`;
  - `Papers.arxiv_2105_02437.erratum_opposite_sign_denom_zero` proves `((![1, -1] : Fin 2 → ℝ) 0 : ℂ) ^ 2 - ((![1, -1] : Fin 2 → ℝ) 1 : ℂ) ^ 2 = 0`.
- **Sharp repair**: Direct Section 3 statements formulated in terms of the Gaudin operators $\mathcal{T}_j$ or the transfer matrix $\tau(u)$ (`linksHam_eq_two_mul_U_sum_gaudinOp`, `isYangBaxterIntegrable_linksHam_of_sq_ne`, `commute_linksConservedFamily`, `isConservedOperator_linksConservedFamily`, `isFunctionallyIndependent_linksConservedFamily`, and `isCompletelyIntegrable_linksHam_of_sq_ne`) include the sharp squared-distinctness condition `∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2`. Meanwhile, the headline theorems **Proposition 1** (`Papers.arxiv_2105_02437.isYangBaxterIntegrable_linksHam`), **Corollary 2** (`Papers.arxiv_2105_02437.isCompletelyIntegrable_linksHam`), and **Proposition 2** (`Papers.arxiv_2105_02437.isYangBaxterIntegrable_paradoxHam`) remain true without any squared-distinctness hypothesis—including for opposite-sign parameters $\pm\lambda$—and are proved unconditionally on the full domain via the unitary sign-flip gauge equivalence `signFlipUnitary` (`linksHam_abs_eq_weylUnitaryAlgEquiv`), site grouping (`exists_linksHam_grouped_of_nonneg`, `exists_linksHam_grouped_of_injective_ne_zero`), and cluster-mode integrability (`isCompletelyIntegrable_linksHam_grouped`).

### 2. Free-boson point $U = 0$ in the Gaudin parameterization (`main.tex` L225, L336–344, L350–356)

- **Source statement**: Proposition 1 (``, `main.tex` L221–228) is stated for all $U \in \mathbb{R}$. Its proof (`main.tex` L336–342) sets $\alpha = 0$ and $2\beta = U^{-1}$ and writes $H = 2U \sum_{j=1}^L \pi(\mathcal{T}_j)$, and Corollary 1 (``, `main.tex` L350–356) defines the conserved operators $K_j = \pi(\mathcal{T}_j)$ ($j = 2, \dots, L$) using the same parameterization.
- **Discrepancy**: At $U = 0$, the coupling parameter $\beta = (2U)^{-1}$ has a pole, and for every $\beta \in \mathbb{C}$ the right-hand side $2U \sum_{j=1}^L \pi(\mathcal{T}_j)$ collapses to $0$, whereas for $L = 1, m_0 = 1, \varepsilon_0 = 1$ the free-boson hopping Hamiltonian `linksHam ![1] 0 ![1]` ($a_{(0,0)}^\dagger b_{(0,0)} + b_{(0,0)}^\dagger a_{(0,0)}$) is nonzero.
- **Formal witness**: `Papers.arxiv_2105_02437.erratum_zero_U_formula_mismatch (β : ℂ)` proves directly that for every $\beta \in \mathbb{C}$,
  `linksHam (![1] : Fin 1 → ℕ) 0 (![1] : Fin 1 → ℝ) ≠ (2 * (0 : ℝ) : ℂ) • ∑ j : Fin 1, jordanSchwingerHom (![1] : Fin 1 → ℕ) (GaudinModel.gaudinOp 0 β (fun l ↦ ((![1] : Fin 1 → ℝ) l : ℂ)) j)`.
- **Sharp repair**: The Jordan–Schwinger Gaudin identity (`linksHam_eq_two_mul_U_sum_gaudinOp`), Corollary 1 (`commute_linksConservedFamily`, `isConservedOperator_linksConservedFamily`), and the Gaudin independence lemma (`isFunctionallyIndependent_linksConservedFamily`) include the explicit hypothesis `U ≠ 0`. Both Proposition 1 (`isYangBaxterIntegrable_linksHam`) and Corollary 2 (`isCompletelyIntegrable_linksHam`, via `isCompletelyIntegrable_linksHam_of_zero_U`) remain true for all $U \in \mathbb{R}$ and are proved separately at $U = 0$ via the total particle-number operator $N$ and commuting quadratic conserved operators.
