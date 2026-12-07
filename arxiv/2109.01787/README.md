# On the Subgroup of $B_4$ Containing the Kernel of the Reduced Burau Representation

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Beridze and L. Davitadze, *"On the subgroup of $B_4$ that contains the kernel of Burau representation"* (`arXiv:2109.01787`, submitted 2021-09-04).

## Formalization Notes

All main numbered statements in A. Beridze and L. Davitadze, *"On the subgroup of $B_4$ that contains the kernel of Burau representation"* (`arXiv:2109.01787`, `main.tex`)—namely Lemma `2.1`, Lemma `2.2`, Theorem `2.3`, Corollary `2.4`, and Corollary `2.5`—hold as stated and are formalized verbatim in `Papers/arxiv_2109_01787/`.

Two typographical discrepancies appear in intermediate braid-relation identities stated inside the proof of Lemma `2.1` (`main.tex`, `lines 286–291`):

### 1. Proof of Lemma `2.1`, Equation `(12.1)` (`line 287`)

- **Compiled statement**: The second identity of `(12.1)` prints
  $$\sigma_{i+1} \sigma_i^{-1} \sigma_{i+1}^{-1} = \sigma_i^{-1} \sigma_{i+1}^{-1} \sigma_{i+1}.$$
- **Note**: Cancelling $\sigma_{i+1}^{-1} \sigma_{i+1} = 1$ on the right-hand side reduces it to $\sigma_i^{-1}$, which does not equal $\sigma_{i+1} \sigma_i^{-1} \sigma_{i+1}^{-1}$ (their underlying permutations in $S_4$ already differ, sending strand $0$ to $1$ on the right versus $2$ on the left for $i = 1$). The intended final factor on the right-hand side is $\sigma_i$ (as used correctly in line 3 of `(14.1)` at `line 295`).
- **Counterexample in `BraidGroup 4`**: `Papers.arxiv_2109_01787.errata_12_1_counterexample` (`BraidRelations.lean`), proving `sigma2 * sigma1⁻¹ * sigma2⁻¹ ≠ sigma1⁻¹ * sigma2⁻¹ * sigma2`.
- **Amended identity**: `Papers.arxiv_2109_01787.errata_12_1_repair` (`BraidRelations.lean`), proving `BraidGroup.sigma j * (BraidGroup.sigma i)⁻¹ * (BraidGroup.sigma j)⁻¹ = (BraidGroup.sigma i)⁻¹ * (BraidGroup.sigma j)⁻¹ * BraidGroup.sigma i` whenever `(i : ℕ) + 1 = j`.

### 2. Proof of Lemma `2.1`, Equation `(13.1)` (`line 290`)

- **Compiled statement**: The second identity of `(13.1)` prints
  $$\sigma_{i+1} \sigma_i \sigma_{i+1}^{-1} = \sigma_i^{-1} \sigma_{i+1} \sigma_{i+1}.$$
- **Note**: For $i = 1$ in $B_4$, the permutations in $S_4$ differ on strand $0$ (sending $0$ to $2$ on the left versus $1$ on the right). The intended final factor on the right-hand side is $\sigma_i$.
- **Counterexample in `BraidGroup 4`**: `Papers.arxiv_2109_01787.errata_13_1_counterexample` (`BraidRelations.lean`), proving `sigma2 * sigma1 * sigma2⁻¹ ≠ sigma1⁻¹ * sigma2 * sigma2`.
- **Amended identity**: `Papers.arxiv_2109_01787.errata_13_1_repair` (`BraidRelations.lean`), proving `BraidGroup.sigma j * BraidGroup.sigma i * (BraidGroup.sigma j)⁻¹ = (BraidGroup.sigma i)⁻¹ * BraidGroup.sigma j * BraidGroup.sigma i` whenever `(i : ℕ) + 1 = j`.

## Source & Attribution

- **Title**: *On the subgroup of $B_4$ that contains the kernel of Burau representation*
- **Author(s)**: A. Beridze, L. Davitadze
- **Copyright**: Copyright © 2021 A. Beridze, L. Davitadze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01787 (`arXiv:2109.01787v4`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, theorem, corollary, and cited background ingredient in `Papers/arxiv_2109_01787/` is formalized completely with zero `sorry`s and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- No extra axioms or megatheorems are used. In particular, the cited external results used by the paper—the Gorin–Lin semidirect decomposition $B_4 \cong F_2 \rtimes B_3$, the freeness of $H = \langle \alpha, \beta \rangle$, and the Bokut–Vesnin / Beridze–Traczyk inclusion $K \le H$—are proved internally under standard Lean axioms in `GorinLinKernel.lean` on top of `TauCeti` and `PaperLib` braid/Burau/modular-quotient modules.
- All declarations reside strictly inside `namespace Papers.arxiv_2109_01787`.

## Module Map

| Module | Summary |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2109_01787/Defs.lean) | Generators $\sigma_1, \sigma_2, \sigma_3$, $\alpha, \beta, \tau, \Delta, \theta$, subgroups $G, Z, H$, left-multiplication reduced Burau map `burauLeftRep` / `rhoPaper`, matrices `(5)`–`(10)`, and normal-form constructors `(15)`–`(16)`. |
| [BraidRelations.lean](Papers/arxiv_2109_01787/BraidRelations.lean) | Matrix identities `(6)`–`(10)`, Lemma `2.1`, Lemma `2.2`, `Z ≤ G`, `H ≤ G`, `τ`-invariance of `H`, and counterexamples/repairs for the two proof-line typos in `(12.1)` and `(13.1)`. |
| [GorinLinKernel.lean](Papers/arxiv_2109_01787/GorinLinKernel.lean) | Gorin–Lin isomorphism `B_4 ≃* FreeGroup (Fin 2) ⋊ B_3`, injectivity and range of `alphaBetaHom`, and kernel inclusion `burauKernel ≤ H` via specialization at $t = -1$ into $\mathrm{SL}(2, \mathbb{Z})$ and $\mathrm{PSL}(2, \mathbb{Z})$. |
| [QuotientStructure.lean](Papers/arxiv_2109_01787/QuotientStructure.lean) | Isomorphisms `G / Z ≃* FreeGroup (Fin 2) ⋊ (ℤ/4ℤ) ≃* (ℤ/4ℤ) ∗ (ℤ/2ℤ)` and presentation `⟨τ, Δ | τ⁴ = Δ² = 1⟩` (Corollary `2.5`), `Z(G) = Z`, and non-triviality `normalFormBraid m is ≠ 1`. |
| [NormalFormAndFaithfulness.lean](Papers/arxiv_2109_01787/NormalFormAndFaithfulness.lean) | Theorem `2.3` (`burauKernel ≤ G` and normal form `(15)`), matrix evaluation `rhoMatrix (normalFormBraid m is) = normalFormMatrix m is.reverse`, Corollary `2.4`, and non-vacuity checks. |
| [../arxiv-2109.01787.lean](Papers/arxiv_2109_01787/) | Public module entrypoint re-exporting all five submodules. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Standard generators & subgroups $G = \langle \tau, \Delta \rangle$, $Z = Z(B_4)$, $H = \langle \alpha, \beta \rangle$ (`lines 178–200`, `250`, `561`) | `sigma1`, `sigma2`, `sigma3`, `alpha`, `beta`, `tau`, `delta`, `theta`, `G`, `Z`, `H`, `Z_in_G`, `tau_eq_torusBraid`, `delta_eq_halfTwist`, `theta_eq_fullTwist` |
| Equations `(5)`–`(10)`: reduced Burau matrices $A, B, T, \bar{T}, D$ and conjugation identities `(1)` / `(9)` | `burauLeftRep`, `rhoPaper`, `rhoMatrix`, `rhoMatrix_sigma1`, `rhoMatrix_sigma2`, `rhoMatrix_sigma3`, `matA`, `matB`, `matT`, `matTBar`, `matD`, `matT_pow_four`, `matA_eq_conj`, `matA_inv_eq_conj`, `matB_inv_eq_conj`, `rhoMatrix_alpha`, `rhoMatrix_beta`, `rhoMatrix_tau`, `rhoMatrix_delta`, `rhoMatrix_theta`, `rhoMatrix_theta_zpow` |
| Gorin–Lin freeness of $\langle \alpha, \beta \rangle$ and Bokut–Vesnin / Beridze–Traczyk inclusion $K \le \langle \alpha, \beta \rangle$ (`lines 173–181`, `710`) | `gorinLinEquiv`, `alphaBetaHom`, `alphaBetaHom_injective`, `alphaBetaHom_range`, `piProj`, `ker_piProj_eq_H`, `exponentSum_eq_one_of_mem_ker_reducedBurauCol`, `reducedBurauCol_ker_le_H`, `burauKernel_le_H` |
| Lemma `2.1` (``), `(2)` / `(10)`–`(11)`, proof steps `(12.1)`–`(15.1)` | `lemma_2_1`, `rhoMatrix_tau`, `alpha_eq_conj_beta`, `alpha_inv_eq_conj_beta`, `beta_inv_eq_conj_beta`, `errata_12_1_counterexample`, `errata_12_1_repair`, `errata_13_1_counterexample`, `errata_13_1_repair` |
| Lemma `2.2` (``), `(12)`–`(13)` | `lemma_2_2`, `beta_eq_delta_inv_mul_tau_sq`, `alpha_eq_tau_inv_delta_inv_tau_cube`, `alpha_inv_eq_tau_delta_inv_tau`, `beta_inv_eq_tau_sq_delta_inv` |
| Theorem `2.3` (``), `(3)`, `(14)`–`(15)` | `theorem_2_3_kernel_le_G`, `reducedBurauCol_ker_le_G`, `beta_zpow_not_mem_burauKernel`, `theorem_2_3_normal_form`, `theorem_2_3` |
| Corollary `2.4` (``), `(4)`, `(16)` | `rhoMatrix_normalFormBraid`, `corollary_2_4`, `corollary_2_4_nonempty`, `corollary_2_4_reducedBurauCol`, `injective_burauLeftRep_iff_rhoPaper`, `injective_burauLeftRep_iff_reducedBurauCol` |
| Corollary `2.5` (``), `(17)`, and abstract claim $G/Z \cong \mathbb{Z}_4 * \mathbb{Z}_2$ | `G_quotient_Z_equiv_semidirect`, `semidirect_equiv_coprod`, `G_quotient_Z_equiv_coprod`, `G_quotient_Z_equiv_presentedGroup`, `corollary_2_5`, `center_G_eq_Z_in_G`, `nontrivial_G_quotient_Z`, `normalFormBraid_not_mem_Z`, `normalFormBraid_ne_one` |

## Conventions

- **Left matrix multiplication**: The source paper adopts left multiplication of Burau matrices, so $\rho(x y) = \rho(y)\rho(x)$. In Lean this is modeled as the group homomorphism `burauLeftRep : BraidGroup 4 →* (GL (Fin 3) ℤ[T;T⁻¹])ᵐᵒᵖ` formed by precomposing `TauCeti.KnotTheory.reducedBurauCol 4 tUnit` with the word-reversal anti-automorphism `wordRev 4` and taking `MulOpposite`. Unwrapping via `rhoPaper` reproduces the paper's explicit matrices `(5)`–`(10)`, and injectivity of `burauLeftRep` is proven equivalent to injectivity of `reducedBurauCol 4 tUnit` (`injective_burauLeftRep_iff_reducedBurauCol`).
- **Normal-form indices**: In `normalFormBraid m is` and `normalFormMatrix m is`, each element `j : Fin 3` encodes the exponent `j.val + 1 ∈ {1, 2, 3}` in `(15)` and `(16)`. Because `rhoMatrix` reverses products, `rhoMatrix (normalFormBraid m is) = normalFormMatrix m is.reverse` (`rhoMatrix_normalFormBraid`). In Section 1 (`line 195`) of the preprint, $D = \rho_4(\delta)$ prints lowercase $\delta$ for $\Delta$ (`line 716`).
