module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_10846.Defs
public import Papers.arxiv_2109_10846.BoundedPointEvaluation
public import Papers.arxiv_2109_10846.ProjectionCharacterization

import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Left-Invertible Bounded Point Evaluations, the $\mathcal{M}^\perp$ Dichotomy, and Density

Formalization under standard Lean axioms of Theorems and Propositions 2.5–2.10 from Section 2 of
Shailesh Trivedi, *Bounded point evaluation for operators with the wandering subspace property*
(`arXiv:2109.10846v2`):

1. **Characterization of $\mathrm{bpe}(T)$ for left-invertible operators** (`partialCyclicSpan`,
   `cauchyDualPartialSum`, `projCauchyDualPartialSum`,
   `IsLeftInvertible.mem_bpe_iff_bddAbove_norm_proj_cauchyDualPartialSum`,
   `IsLeftInvertible.norm_adjoint_bpeEval_eq_iSup`): $w \in \mathrm{bpe}(T)$ if and only if the
   projected Cauchy-dual partial sums $P_{\mathcal{M}_n} S_n(w)|_{\ker T^*}$ are uniformly bounded,
   with $\|E_w^*\| = \sup_{n \in \mathbb{N}} \|P_{\mathcal{M}_n} S_n(w)|_{\ker T^*}\|$.
2. **Open-disc inclusion via local spectral radius** (`invLocalSpectralRadiusInf`,
   `IsLeftInvertible.eball_invLocalSpectralRadiusInf_subset_bpe`,
   `IsLeftInvertible.eball_inv_spectralRadius_subset_bpe`,
   `IsLeftInvertible.hasSum_adjoint_bpeEval_apply`): $\mathbb{D}(0, r) \subseteq \mathrm{bpe}(T)$
   where $r = \inf_{x \in \ker T^*} r_{T'}(x)^{-1} \ge r(T')^{-1}$, with power-series expansion
   $E_w^* x = \sum_{n=0}^\infty \overline{w}^n T'^n x$.
3. **Structure of $\mathcal{M} = \bigvee_{w \in \mathrm{bpe}(T)} E_w^*(\ker T^*)$ and
   $\mathcal{M}^\perp$** (`bpeRangeSubmodule`, `orthogonal_bpeRangeSubmodule_eq_iInf_ker`, and
   properties `(i)`–`(v)`): $T$-invariance of $\mathcal{M}^\perp$, the dichotomy
   $\mathcal{M} = H$ or $\dim \mathcal{M}^\perp = \infty$ for injective analytic $T$, preservation
   of circularity and analyticity under restriction to $\mathcal{M}^\perp$, and
   $P_{\mathcal{M}^\perp}(\ker T^*) \subseteq \ker(T|_{\mathcal{M}^\perp})^*$.
4. **Spectrum of circular analytic operators**
   (`IsCircular.spectrum_eq_closedBall_of_isAnalyticOperator`,
   `HasWanderingSubspaceProperty`
   `.spectrum_restrictSubmodule_bpeRangeSubmodule_orthogonal_eq_closedBall`):
   the spectrum is the closed disc centered at $0$ of radius equal to the spectral radius.
5. **Completeness of eigenspaces for left-invertible analytic operators**
   (`IsLeftInvertible.eq_zero_of_isAnalyticOperator_of_mem_closure_range_eball`,
   `IsLeftInvertible.iSup_range_adjoint_bpeEval_eball_eq_top`,
   `IsLeftInvertible.bpeRangeSubmodule_eq_top`):
   $\bigvee_{w \in \mathbb{D}(0, r(T')^{-1})} E_w^*(\ker T^*) = H$.

## Main declarations

* `Papers.arxiv_2109_10846.partialCyclicSpan`,
  `Papers.arxiv_2109_10846.cauchyDualPartialSum`,
  `Papers.arxiv_2109_10846.projCauchyDualPartialSum`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.mem_bpe_iff_bddAbove_norm_proj_cauchyDualPartialSum`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.norm_adjoint_bpeEval_eq_iSup`
* `Papers.arxiv_2109_10846.invLocalSpectralRadiusInf`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.eball_invLocalSpectralRadiusInf_subset_bpe`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.eball_inv_spectralRadius_subset_bpe`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.hasSum_adjoint_bpeEval_apply`
* `Papers.arxiv_2109_10846.bpeRangeSubmodule`,
  `Papers.arxiv_2109_10846.orthogonal_bpeRangeSubmodule_eq_iInf_ker`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty.bpeRangeSubmodule_orthogonal_invariant`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty`
  `.bpeRangeSubmodule_eq_top_or_not_finiteDimensional_orthogonal`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty`
  `.isCircular_restrictSubmodule_bpeRangeSubmodule_orthogonal`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty`
  `.isAnalyticOperator_restrictSubmodule_bpeRangeSubmodule_orthogonal`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty`
  `.starProjection_bpeRangeSubmodule_orthogonal_mem_ker_adjoint`
* `Papers.arxiv_2109_10846.IsCircular.spectrum_eq_closedBall_of_isAnalyticOperator`,
  `Papers.arxiv_2109_10846.HasWanderingSubspaceProperty`
  `.spectrum_restrictSubmodule_bpeRangeSubmodule_orthogonal_eq_closedBall`,
  `Papers.arxiv_2109_10846.nontrivial_bpeRangeSubmodule_orthogonal_infMultCounterexampleOp`,
  `Papers.arxiv_2109_10846.cor2_8_nontrivial_witness`
* `Papers.arxiv_2109_10846.IsLeftInvertible`
  `.eq_zero_of_isAnalyticOperator_of_mem_closure_range_eball`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.iSup_range_adjoint_bpeEval_eball_eq_top`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.bpeRangeSubmodule_eq_top`

## Source correspondence

* Theorem 2.5 (`arXiv:2109.10846v2`, `main.tex`, lines 567–603):
  `partialCyclicSpan`, `cauchyDualPartialSum`, `projCauchyDualPartialSum`,
  `IsLeftInvertible.mem_bpe_iff_bddAbove_norm_proj_cauchyDualPartialSum`,
  `IsLeftInvertible.norm_adjoint_bpeEval_eq_iSup`.
* Corollary 2.6 (`arXiv:2109.10846v2`, `main.tex`, lines 607–613):
  `invLocalSpectralRadiusInf`, `IsLeftInvertible.eball_invLocalSpectralRadiusInf_subset_bpe`,
  `IsLeftInvertible.eball_inv_spectralRadius_subset_bpe`,
  `IsLeftInvertible.hasSum_adjoint_bpeEval_apply`.
* Proposition 2.7 (`arXiv:2109.10846v2`, `main.tex`, lines 617–663):
  `bpeRangeSubmodule`, `orthogonal_bpeRangeSubmodule_eq_iInf_ker`, and `(i)`–`(v)`.
* Corollary 2.8 (`arXiv:2109.10846v2`, `main.tex`, lines 667–669):
  `IsCircular.spectrum_eq_closedBall_of_isAnalyticOperator`,
  `HasWanderingSubspaceProperty`
  `.spectrum_restrictSubmodule_bpeRangeSubmodule_orthogonal_eq_closedBall`,
  `cor2_8_nontrivial_witness`.
* Proposition 2.10 (`arXiv:2109.10846v2`, `main.tex`, lines 679–701):
  `IsLeftInvertible.eq_zero_of_isAnalyticOperator_of_mem_closure_range_eball`,
  `IsLeftInvertible.iSup_range_adjoint_bpeEval_eball_eq_top`,
  `IsLeftInvertible.bpeRangeSubmodule_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Characterization of $\mathrm{bpe}(T)$ for left-invertible operators (Theorem 2.5) -/

section LeftInvertibleBpeChar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite-stage closed cyclic span $\mathcal{M}_n = \bigvee_{k=0}^n T^k(\ker T^*)$. -/
noncomputable def partialCyclicSpan (T : H →L[ℂ] H) (n : ℕ) : Submodule ℂ H :=
  (⨆ k ∈ Finset.range (n + 1),
    (LinearMap.ker T.adjoint.toLinearMap).map (T ^ k).toLinearMap).topologicalClosure

/-- Unfolding identity for `partialCyclicSpan`. -/
theorem partialCyclicSpan_def (T : H →L[ℂ] H) (n : ℕ) :
    partialCyclicSpan T n =
      (⨆ k ∈ Finset.range (n + 1),
        (LinearMap.ker T.adjoint.toLinearMap).map (T ^ k).toLinearMap).topologicalClosure := by
  rfl

instance instCompleteSpacePartialCyclicSpan (T : H →L[ℂ] H) (n : ℕ) :
    CompleteSpace ↥(partialCyclicSpan T n) := by
  rw [partialCyclicSpan_def]
  exact (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

/-- The Cauchy-dual partial sum $S_n(w) = \sum_{k=0}^n \overline{w}^k T'^k$. -/
noncomputable def cauchyDualPartialSum (T : H →L[ℂ] H) (w : ℂ) (n : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range (n + 1), star w ^ k • (cauchyDual T ^ k)

/-- Unfolding identity for `cauchyDualPartialSum`. -/
theorem cauchyDualPartialSum_def (T : H →L[ℂ] H) (w : ℂ) (n : ℕ) :
    cauchyDualPartialSum T w n =
      ∑ k ∈ Finset.range (n + 1), star w ^ k • (cauchyDual T ^ k) := by
  rfl

/-- Pointwise evaluation formula for `cauchyDualPartialSum`. -/
@[simp, grind =]
theorem cauchyDualPartialSum_apply (T : H →L[ℂ] H) (w : ℂ) (n : ℕ) (x : H) :
    cauchyDualPartialSum T w n x =
      ∑ k ∈ Finset.range (n + 1), star w ^ k • ((cauchyDual T ^ k) x) := by
  rw [cauchyDualPartialSum_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply]

/-- The projected Cauchy-dual partial sum
$P_{\mathcal{M}_n} S_n(w)|_{\ker T^*} : \ker T^* \to \mathcal{M}_n$. -/
noncomputable def projCauchyDualPartialSum (T : H →L[ℂ] H) (w : ℂ) (n : ℕ) :
    ↥(LinearMap.ker T.adjoint.toLinearMap) →L[ℂ] ↥(partialCyclicSpan T n) :=
  ((partialCyclicSpan T n).starProjection.codRestrict (partialCyclicSpan T n)
    (partialCyclicSpan T n).starProjection_apply_mem).comp
    ((cauchyDualPartialSum T w n).comp (LinearMap.ker T.adjoint.toLinearMap).subtypeL)

/-- Unfolding identity for `projCauchyDualPartialSum`. -/
theorem projCauchyDualPartialSum_def (T : H →L[ℂ] H) (w : ℂ) (n : ℕ) :
    projCauchyDualPartialSum T w n =
      ((partialCyclicSpan T n).starProjection.codRestrict (partialCyclicSpan T n)
        (partialCyclicSpan T n).starProjection_apply_mem).comp
        ((cauchyDualPartialSum T w n).comp (LinearMap.ker T.adjoint.toLinearMap).subtypeL) := by
  rfl

/-- Pointwise evaluation formula for `projCauchyDualPartialSum`. -/
@[simp, grind =]
theorem projCauchyDualPartialSum_apply (T : H →L[ℂ] H) (w : ℂ) (n : ℕ)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (projCauchyDualPartialSum T w n x : H) =
      (partialCyclicSpan T n).starProjection (cauchyDualPartialSum T w n (x : H)) := by
  rfl

private lemma evalOpKerPoly_mem_partialCyclicSpan (T : H →L[ℂ] H) {n : ℕ}
    {p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)} (hp : p.support ⊆ Finset.range (n + 1)) :
    evalOpKerPoly T p ∈ partialCyclicSpan T n := by
  rw [partialCyclicSpan_def]
  apply Submodule.le_topologicalClosure
  rw [evalOpKerPoly_def, Finsupp.sum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  refine Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (hp hk) ?_)
  exact ⟨(p k : H), (p k).2, rfl⟩

private lemma inner_cauchyDualPartialSum_evalOpKerPoly {T : H →L[ℂ] H} (hleft : IsLeftInvertible T)
    (w : ℂ) {n : ℕ} (x : ↥(LinearMap.ker T.adjoint.toLinearMap))
    {p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)} (hp : p.support ⊆ Finset.range (n + 1)) :
    ⟪cauchyDualPartialSum T w n (x : H), evalOpKerPoly T p⟫_ℂ =
      ⟪(x : H), (evalKerPoly T w p : H)⟫_ℂ := by
  rw [cauchyDualPartialSum_apply, evalOpKerPoly_def, evalKerPoly_def, Finsupp.sum, Finsupp.sum,
    Submodule.coe_sum, sum_inner, inner_sum]
  have hswap :
      (∑ k ∈ Finset.range (n + 1),
        ⟪star w ^ k • ((cauchyDual T ^ k) (x : H)),
          ∑ j ∈ p.support, (T ^ j) (p j : H)⟫_ℂ) =
      ∑ j ∈ p.support, ∑ k ∈ Finset.range (n + 1),
        ⟪star w ^ k • ((cauchyDual T ^ k) (x : H)), (T ^ j) (p j : H)⟫_ℂ := by
    simp_rw [inner_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Submodule.coe_smul_of_tower, inner_smul_right]
  have hterm :
      (∑ k ∈ Finset.range (n + 1),
        ⟪star w ^ k • ((cauchyDual T ^ k) (x : H)), (T ^ j) (p j : H)⟫_ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        if k = j then w ^ j * ⟪(x : H), (p j : H)⟫_ℂ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_pow, star_star,
      hleft.inner_cauchyDual_pow_pow_mem_ker x.2 (p j).2 k j]
    split_ifs with hkj
    · subst hkj; rfl
    · simp
  rw [hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) j,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (hp hj) hnot]

private lemma inner_cauchyDualPartialSum_eq_inner_adjoint_bpeEval_on_partialCyclicSpan
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {w : ℂ} (hw : w ∈ bpe T) (n : ℕ) (x : ↥(LinearMap.ker T.adjoint.toLinearMap))
    {y : H} (hy : y ∈ partialCyclicSpan T n) :
    ⟪cauchyDualPartialSum T w n (x : H), y⟫_ℂ = ⟪(bpeEval T w).adjoint x, y⟫_ℂ := by
  let φ : H →L[ℂ] ℂ :=
    innerSL ℂ (cauchyDualPartialSum T w n (x : H)) - innerSL ℂ ((bpeEval T w).adjoint x)
  suffices hker : partialCyclicSpan T n ≤ LinearMap.ker φ.toLinearMap by
    have h0 : φ y = 0 := hker hy
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, sub_eq_zero] at h0
    exact h0
  rw [partialCyclicSpan_def]
  refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
  refine iSup₂_le fun k hk ↦ ?_
  rintro _ ⟨z, hz, rfl⟩
  change φ ((T ^ k) z) = 0
  rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, sub_eq_zero]
  let p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap) := Finsupp.single k ⟨z, hz⟩
  have hp : p.support ⊆ Finset.range (n + 1) :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hk)
  have hop : evalOpKerPoly T p = (T ^ k) z := evalOpKerPoly_single T k ⟨z, hz⟩
  rw [← hop, inner_cauchyDualPartialSum_evalOpKerPoly hleft w x hp,
    ← hT.bpeEval_evalOpKerPoly hw p, ← Submodule.coe_inner, ← adjoint_inner_left]

private lemma norm_projCauchyDualPartialSum_apply_le_norm_adjoint_bpeEval
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {w : ℂ} (hw : w ∈ bpe T) (n : ℕ) (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ‖projCauchyDualPartialSum T w n x‖ ≤ ‖(bpeEval T w).adjoint x‖ := by
  by_cases h0 : ‖projCauchyDualPartialSum T w n x‖ = 0
  · rw [h0]; exact norm_nonneg _
  have hpos : 0 < ‖projCauchyDualPartialSum T w n x‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hsq : ‖projCauchyDualPartialSum T w n x‖ ^ 2 ≤
      ‖(bpeEval T w).adjoint x‖ * ‖projCauchyDualPartialSum T w n x‖ := by
    have hinner_self :
        ⟪projCauchyDualPartialSum T w n x, projCauchyDualPartialSum T w n x⟫_ℂ =
          ⟪cauchyDualPartialSum T w n (x : H), (projCauchyDualPartialSum T w n x : H)⟫_ℂ := by
      rw [Submodule.coe_inner, projCauchyDualPartialSum_apply,
        (partialCyclicSpan T n).inner_starProjection_left_eq_right,
        (partialCyclicSpan T n).starProjection_eq_self_iff.mpr
          ((partialCyclicSpan T n).starProjection_apply_mem _)]
    have hnorm_sq : ‖projCauchyDualPartialSum T w n x‖ ^ 2 =
        ‖⟪projCauchyDualPartialSum T w n x, projCauchyDualPartialSum T w n x⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hnorm_sq, hinner_self,
      inner_cauchyDualPartialSum_eq_inner_adjoint_bpeEval_on_partialCyclicSpan hleft hT hw n x
        (projCauchyDualPartialSum T w n x).2]
    calc
      ‖⟪(bpeEval T w).adjoint x, (projCauchyDualPartialSum T w n x : H)⟫_ℂ‖
          ≤ ‖(bpeEval T w).adjoint x‖ * ‖(projCauchyDualPartialSum T w n x : H)‖ :=
        norm_inner_le_norm _ _
      _ = ‖(bpeEval T w).adjoint x‖ * ‖projCauchyDualPartialSum T w n x‖ := by
        rw [Submodule.norm_coe]
  nlinarith

private lemma norm_evalKerPoly_le_norm_projCauchyDualPartialSum
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (w : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ‖evalKerPoly T w p‖ ≤
      ‖projCauchyDualPartialSum T w (p.support.sup id)‖ * ‖evalOpKerPoly T p‖ := by
  by_cases h0 : ‖evalKerPoly T w p‖ = 0
  · rw [h0]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpos : 0 < ‖evalKerPoly T w p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  set n : ℕ := p.support.sup id
  have hp : p.support ⊆ Finset.range (n + 1) := by
    intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := id) hj
  have hmem : evalOpKerPoly T p ∈ partialCyclicSpan T n :=
    evalOpKerPoly_mem_partialCyclicSpan T hp
  have hinner :
      ⟪(evalKerPoly T w p : H), (evalKerPoly T w p : H)⟫_ℂ =
        ⟪(projCauchyDualPartialSum T w n (evalKerPoly T w p) : H), evalOpKerPoly T p⟫_ℂ := by
    rw [← inner_cauchyDualPartialSum_evalOpKerPoly hleft w (evalKerPoly T w p) hp,
      projCauchyDualPartialSum_apply,
      (partialCyclicSpan T n).inner_starProjection_left_eq_right,
      (partialCyclicSpan T n).starProjection_eq_self_iff.mpr hmem]
  have hsq : ‖evalKerPoly T w p‖ ^ 2 ≤
      ‖projCauchyDualPartialSum T w n‖ * ‖evalKerPoly T w p‖ * ‖evalOpKerPoly T p‖ := by
    have hnorm_sq : ‖evalKerPoly T w p‖ ^ 2 =
        ‖⟪(evalKerPoly T w p : H), (evalKerPoly T w p : H)⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K, Submodule.norm_coe]
    rw [hnorm_sq, hinner]
    calc
      ‖⟪(projCauchyDualPartialSum T w n (evalKerPoly T w p) : H), evalOpKerPoly T p⟫_ℂ‖
          ≤ ‖(projCauchyDualPartialSum T w n (evalKerPoly T w p) : H)‖ * ‖evalOpKerPoly T p‖ :=
        norm_inner_le_norm _ _
      _ = ‖projCauchyDualPartialSum T w n (evalKerPoly T w p)‖ * ‖evalOpKerPoly T p‖ := by
        rw [Submodule.norm_coe]
      _ ≤ (‖projCauchyDualPartialSum T w n‖ * ‖evalKerPoly T w p‖) * ‖evalOpKerPoly T p‖ := by
        gcongr
        exact (projCauchyDualPartialSum T w n).le_opNorm _
  nlinarith

/-- **Theorem 2.5 (first part).** For a left-invertible operator $T$ with the wandering subspace
property, $w \in \mathrm{bpe}(T)$ if and only if the operator norms of the projected Cauchy-dual
partial sums $P_{\mathcal{M}_n} S_n(w)|_{\ker T^*}$ are bounded above. -/
theorem IsLeftInvertible.mem_bpe_iff_bddAbove_norm_proj_cauchyDualPartialSum
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) (w : ℂ) :
    w ∈ bpe T ↔ BddAbove (Set.range fun n : ℕ ↦ ‖projCauchyDualPartialSum T w n‖) := by
  constructor
  · intro hw
    refine ⟨‖(bpeEval T w).adjoint‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    exact (norm_projCauchyDualPartialSum_apply_le_norm_adjoint_bpeEval hleft hT hw n x).trans
      ((bpeEval T w).adjoint.le_opNorm x)
  · rintro ⟨M, hM⟩
    let C : ℝ := max 1 M
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    rw [mem_bpe_iff, isBoundedPointEvaluation_def]
    refine ⟨C, hC_pos, fun p ↦ ?_⟩
    have hle_M : ‖projCauchyDualPartialSum T w (p.support.sup id)‖ ≤ M :=
      hM ⟨p.support.sup id, rfl⟩
    have hle_C : ‖projCauchyDualPartialSum T w (p.support.sup id)‖ ≤ C :=
      hle_M.trans (le_max_right 1 M)
    calc
      ‖evalKerPoly T w p‖
          ≤ ‖projCauchyDualPartialSum T w (p.support.sup id)‖ * ‖evalOpKerPoly T p‖ :=
        norm_evalKerPoly_le_norm_projCauchyDualPartialSum hleft w p
      _ ≤ C * ‖evalOpKerPoly T p‖ := by gcongr

/-- **Theorem 2.5 (second part).** For a left-invertible operator $T$ with the wandering subspace
property and $w \in \mathrm{bpe}(T)$, the norm of $E_w^*$ equals the supremum of the operator
norms of $P_{\mathcal{M}_n} S_n(w)|_{\ker T^*}$. -/
theorem IsLeftInvertible.norm_adjoint_bpeEval_eq_iSup
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {w : ℂ} (hw : w ∈ bpe T) :
    ‖(bpeEval T w).adjoint‖ = ⨆ n : ℕ, ‖projCauchyDualPartialSum T w n‖ := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖projCauchyDualPartialSum T w n‖) :=
    (hleft.mem_bpe_iff_bddAbove_norm_proj_cauchyDualPartialSum hT w).mp hw
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.adjoint.norm_map]
    set M : ℝ := ⨆ n : ℕ, ‖projCauchyDualPartialSum T w n‖
    have hM_nonneg : 0 ≤ M :=
      (norm_nonneg (projCauchyDualPartialSum T w 0)).trans (le_ciSup hbdd 0)
    refine opNorm_le_bound _ hM_nonneg fun y ↦ ?_
    have hd : DenseRange (evalOpKerPoly T) := (denseRange_evalOpKerPoly_iff T).mpr hT
    have hclosed : IsClosed {z : H | ‖bpeEval T w z‖ ≤ M * ‖z‖} :=
      isClosed_le (bpeEval T w).continuous.norm (continuous_const.mul continuous_norm)
    refine hd.induction_on y hclosed fun p ↦ ?_
    change ‖bpeEval T w (evalOpKerPoly T p)‖ ≤ M * ‖evalOpKerPoly T p‖
    rw [hT.bpeEval_evalOpKerPoly hw p]
    calc
      ‖evalKerPoly T w p‖
          ≤ ‖projCauchyDualPartialSum T w (p.support.sup id)‖ * ‖evalOpKerPoly T p‖ :=
        norm_evalKerPoly_le_norm_projCauchyDualPartialSum hleft w p
      _ ≤ M * ‖evalOpKerPoly T p‖ := by
        gcongr
        exact le_ciSup hbdd (p.support.sup id)
  · refine ciSup_le fun n ↦ ?_
    refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    exact (norm_projCauchyDualPartialSum_apply_le_norm_adjoint_bpeEval hleft hT hw n x).trans
      ((bpeEval T w).adjoint.le_opNorm x)

end LeftInvertibleBpeChar

/-! ### 2. Open-disc inclusion via local spectral radius (Corollary 2.6) -/

section OpenDiscBpe

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The supremum radius $r = \inf_{x \in \ker T^*} r_{T'}(x)^{-1}$ in $\mathbb{R}_{\ge 0}^\infty$
determined by the local spectral radii of the Cauchy dual $T'$ on $\ker T^*$. -/
noncomputable def invLocalSpectralRadiusInf (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
    (localSpectralRadius (cauchyDual T) (x : H))⁻¹

/-- Unfolding identity for `invLocalSpectralRadiusInf`. -/
theorem invLocalSpectralRadiusInf_def (T : H →L[ℂ] H) :
    invLocalSpectralRadiusInf T =
      ⨅ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
        (localSpectralRadius (cauchyDual T) (x : H))⁻¹ := by
  rfl

private lemma summable_star_pow_smul_cauchyDual_pow
    {T : H →L[ℂ] H} {w : ℂ} (hw : w ∈ Metric.eball (0 : ℂ) (invLocalSpectralRadiusInf T))
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    Summable (fun n : ℕ ↦ star w ^ n • ((cauchyDual T) ^ n) (x : H)) := by
  rw [Metric.mem_eball, edist_zero_right] at hw
  have hlt : (‖star w‖₊ : ℝ≥0∞) < (localSpectralRadius (cauchyDual T) (x : H))⁻¹ := by
    rw [nnNorm_star]
    exact lt_of_lt_of_le hw (iInf_le _ x)
  exact summable_pow_smul_of_nnnorm_lt_inv_localSpectralRadius hlt

/-- **Corollary 2.6 (first part).** For a left-invertible operator $T$ with the wandering subspace
property, the open disc $\mathbb{D}(0, r)$ with $r = \inf_{x \in \ker T^*} r_{T'}(x)^{-1}$ is
contained in $\mathrm{bpe}(T)$. -/
theorem IsLeftInvertible.eball_invLocalSpectralRadiusInf_subset_bpe
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) :
    Metric.eball (0 : ℂ) (invLocalSpectralRadiusInf T) ⊆ bpe T := by
  intro w hw
  rw [hleft.mem_bpe_iff_bddAbove_norm_proj_cauchyDualPartialSum hT w]
  let F : ℕ → ↥(LinearMap.ker T.adjoint.toLinearMap) →L[ℂ] H :=
    fun n ↦ (cauchyDualPartialSum T w n).comp (LinearMap.ker T.adjoint.toLinearMap).subtypeL
  have hpt : ∀ x : ↥(LinearMap.ker T.adjoint.toLinearMap), ∃ C : ℝ, ∀ n : ℕ, ‖F n x‖ ≤ C := by
    intro x
    have hsum : HasSum (fun k : ℕ ↦ star w ^ k • ((cauchyDual T) ^ k) (x : H))
        (∑' k : ℕ, star w ^ k • ((cauchyDual T) ^ k) (x : H)) :=
      (summable_star_pow_smul_cauchyDual_pow hw x).hasSum
    have htend : Tendsto (fun n : ℕ ↦ F n x) atTop
        (𝓝 (∑' k : ℕ, star w ^ k • ((cauchyDual T) ^ k) (x : H))) := by
      have ht := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun n ↦ ?_
      simp [F, cauchyDualPartialSum_apply]
    obtain ⟨C, hC⟩ := htend.norm.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine opNorm_le_bound _ (le_trans (norm_nonneg (F 0)) (hC 0)) fun x ↦ ?_
  calc
    ‖projCauchyDualPartialSum T w n x‖
        = ‖(projCauchyDualPartialSum T w n x : H)‖ := (Submodule.norm_coe _).symm
    _ = ‖(partialCyclicSpan T n).starProjection (F n x)‖ := by
        rw [projCauchyDualPartialSum_apply]; rfl
    _ ≤ ‖(partialCyclicSpan T n).starProjection‖ * ‖F n x‖ :=
        (partialCyclicSpan T n).starProjection.le_opNorm (F n x)
    _ ≤ 1 * ‖F n x‖ := by
        gcongr
        exact (partialCyclicSpan T n).starProjection_norm_le
    _ = ‖F n x‖ := one_mul _
    _ ≤ ‖F n‖ * ‖x‖ := (F n).le_opNorm x
    _ ≤ C * ‖x‖ := by
      gcongr
      exact hC n

/-- **Corollary 2.6 (second part).** In particular,
$\mathbb{D}(0, r(T')^{-1}) \subseteq \mathrm{bpe}(T)$. -/
theorem IsLeftInvertible.eball_inv_spectralRadius_subset_bpe
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) :
    Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ ⊆ bpe T := by
  refine Subset.trans (Metric.eball_subset_eball ?_)
    (hleft.eball_invLocalSpectralRadiusInf_subset_bpe hT)
  refine le_iInf fun x ↦ ?_
  exact ENNReal.inv_le_inv.mpr (localSpectralRadius_le_spectralRadius (cauchyDual T) (x : H))

/-- **Corollary 2.6 (third part).** For every $w \in \mathbb{D}(0, r)$ and $x \in \ker T^*$,
the Neumann series $\sum_{n=0}^\infty \overline{w}^n T'^n x$ converges to $E_w^* x$. -/
theorem IsLeftInvertible.hasSum_adjoint_bpeEval_apply
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {w : ℂ} (hw : w ∈ Metric.eball (0 : ℂ) (invLocalSpectralRadiusInf T))
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    HasSum (fun n : ℕ ↦ star w ^ n • ((cauchyDual T) ^ n) (x : H)) ((bpeEval T w).adjoint x) := by
  have hwbpe : w ∈ bpe T := hleft.eball_invLocalSpectralRadiusInf_subset_bpe hT hw
  have hsumm := summable_star_pow_smul_cauchyDual_pow hw x
  set s : H := ∑' n : ℕ, star w ^ n • ((cauchyDual T) ^ n) (x : H)
  have hs_eq : s = (bpeEval T w).adjoint x := by
    refine ext_inner_right ℂ fun y ↦ ?_
    have hd : DenseRange (evalOpKerPoly T) := (denseRange_evalOpKerPoly_iff T).mpr hT
    have heq : ⇑(innerSL ℂ s) = ⇑(innerSL ℂ ((bpeEval T w).adjoint x)) := by
      refine DenseRange.equalizer hd (innerSL ℂ s).continuous
        (innerSL ℂ ((bpeEval T w).adjoint x)).continuous (funext fun p ↦ ?_)
      simp only [Function.comp_apply, innerSL_apply_apply]
      have htend : Tendsto (fun n : ℕ ↦ ⟪cauchyDualPartialSum T w n (x : H), evalOpKerPoly T p⟫_ℂ)
          atTop (𝓝 ⟪s, evalOpKerPoly T p⟫_ℂ) := by
        have ht := hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have ht' : Tendsto (fun n : ℕ ↦ cauchyDualPartialSum T w n (x : H)) atTop (𝓝 s) := by
          refine ht.congr fun n ↦ ?_
          simp [cauchyDualPartialSum_apply]
        have ht'' := ((innerSL ℂ (evalOpKerPoly T p)).continuous.tendsto s).comp ht'
        have ht''' :
            Tendsto (fun n : ℕ ↦ star ⟪evalOpKerPoly T p, cauchyDualPartialSum T w n (x : H)⟫_ℂ)
              atTop (𝓝 (star ⟪evalOpKerPoly T p, s⟫_ℂ)) :=
          (continuous_star.tendsto _).comp ht''
        simpa [Function.comp_def, innerSL_apply_apply, inner_conj_symm] using ht'''
      have hev : (fun n : ℕ ↦ ⟪cauchyDualPartialSum T w n (x : H), evalOpKerPoly T p⟫_ℂ) =ᶠ[atTop]
          fun _ : ℕ ↦ ⟪(bpeEval T w).adjoint x, evalOpKerPoly T p⟫_ℂ := by
        filter_upwards [eventually_ge_atTop (p.support.sup id)] with n hn
        have hp : p.support ⊆ Finset.range (n + 1) := by
          intro j hj
          rw [Finset.mem_range, Nat.lt_succ_iff]
          exact (Finset.le_sup (f := id) hj).trans hn
        rw [inner_cauchyDualPartialSum_evalOpKerPoly hleft w x hp,
          ← hT.bpeEval_evalOpKerPoly hwbpe p, ← Submodule.coe_inner, ← adjoint_inner_left]
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
    exact congr_fun heq y
  rw [← hs_eq]
  exact hsumm.hasSum

end OpenDiscBpe

/-! ### 3. Structure of $\mathcal{M} = \bigvee_{w \in \mathrm{bpe}(T)} E_w^*(\ker T^*)$
(Proposition 2.7) -/

section BpeRangeSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed subspace $\mathcal{M} = \bigvee_{w \in \mathrm{bpe}(T)} E_w^*(\ker T^*)$. -/
noncomputable def bpeRangeSubmodule (T : H →L[ℂ] H) : Submodule ℂ H :=
  (⨆ w ∈ bpe T, LinearMap.range ((bpeEval T w).adjoint.toLinearMap)).topologicalClosure

/-- Unfolding identity for `bpeRangeSubmodule`. -/
theorem bpeRangeSubmodule_def (T : H →L[ℂ] H) :
    bpeRangeSubmodule T =
      (⨆ w ∈ bpe T, LinearMap.range ((bpeEval T w).adjoint.toLinearMap)).topologicalClosure := by
  rfl

/-- Orthogonal complement characterization:
$\mathcal{M}^\perp = \bigcap_{w \in \mathrm{bpe}(T)} \ker E_w$. -/
theorem orthogonal_bpeRangeSubmodule_eq_iInf_ker (T : H →L[ℂ] H) :
    (bpeRangeSubmodule T)ᗮ = ⨅ w ∈ bpe T, LinearMap.ker (bpeEval T w).toLinearMap := by
  ext y
  simp only [bpeRangeSubmodule_def, Submodule.mem_iInf, LinearMap.mem_ker, coe_coe]
  constructor
  · intro hy w hw
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, inner_eq_zero_symm]
    have hmem : (bpeEval T w).adjoint x ∈
        (⨆ z ∈ bpe T, LinearMap.range ((bpeEval T z).adjoint.toLinearMap)).topologicalClosure :=
      Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ⟨x, rfl⟩))
    exact (Submodule.mem_orthogonal' _ y).mp hy _ hmem
  · intro hy
    rw [Submodule.mem_orthogonal']
    let φ : H →L[ℂ] ℂ := innerSL ℂ y
    have hle :
        (⨆ z ∈ bpe T, LinearMap.range ((bpeEval T z).adjoint.toLinearMap)).topologicalClosure ≤
          LinearMap.ker φ.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
      refine iSup₂_le fun w hw ↦ ?_
      rintro _ ⟨x, rfl⟩
      change ⟪y, (bpeEval T w).adjoint x⟫_ℂ = 0
      rw [ContinuousLinearMap.adjoint_inner_right, hy w hw, inner_zero_left]
    exact fun z hz ↦ hle hz

/-- **Proposition 2.7(i).** $\mathcal{M}^\perp$ is $T$-invariant. -/
theorem HasWanderingSubspaceProperty.bpeRangeSubmodule_orthogonal_invariant
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) :
    ∀ x ∈ (bpeRangeSubmodule T)ᗮ, T x ∈ (bpeRangeSubmodule T)ᗮ := by
  intro x hx
  rw [orthogonal_bpeRangeSubmodule_eq_iInf_ker, Submodule.mem_iInf] at hx ⊢
  intro w
  specialize hx w
  rw [Submodule.mem_iInf] at hx ⊢
  intro hw
  have hxw : bpeEval T w x = 0 := hx hw
  change bpeEval T w (T x) = 0
  rw [hT.bpeEval_apply_apply hw x, hxw, smul_zero]

/-- **Proposition 2.7(ii).** If $T$ is injective and analytic, then either $\mathcal{M} = H$ or
$\mathcal{M}^\perp$ is infinite-dimensional. -/
theorem HasWanderingSubspaceProperty.bpeRangeSubmodule_eq_top_or_not_finiteDimensional_orthogonal
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T)
    (hinj : Function.Injective T) (hana : IsAnalyticOperator T) :
    bpeRangeSubmodule T = ⊤ ∨ ¬ FiniteDimensional ℂ ↥(bpeRangeSubmodule T)ᗮ := by
  by_cases hfin : FiniteDimensional ℂ ↥(bpeRangeSubmodule T)ᗮ
  · left
    have horth_bot : (bpeRangeSubmodule T)ᗮ = ⊥ :=
      hana.eq_bot_of_injective_of_finiteDimensional hinj hT.bpeRangeSubmodule_orthogonal_invariant
    have hcl : (bpeRangeSubmodule T).topologicalClosure = bpeRangeSubmodule T :=
      (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, horth_bot,
      Submodule.bot_orthogonal_eq_top]
  · exact Or.inr hfin

private lemma linearIsometryEquiv_intertwine_ker_adjoint
    {T : H →L[ℂ] H} {θ : ℝ} {U : H ≃ₗᵢ[ℂ] H}
    (hUT : ∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x))
    {x : H} (hx : x ∈ LinearMap.ker T.adjoint.toLinearMap) :
    U x ∈ LinearMap.ker T.adjoint.toLinearMap := by
  change T.adjoint (U x) = 0
  refine ext_inner_right ℂ fun y ↦ ?_
  have h1 := U.inner_map_map x (U.symm (T y))
  rw [U.apply_symm_apply] at h1
  rw [inner_zero_left, adjoint_inner_left, h1,
    symm_intertwine_of_intertwine hUT y, inner_smul_right, ← adjoint_inner_left,
    show T.adjoint x = 0 from hx, inner_zero_left, mul_zero]

omit [CompleteSpace H] in
private lemma linearIsometryEquiv_intertwine_pow
    {T : H →L[ℂ] H} {c : ℂ} {U : H ≃ₗᵢ[ℂ] H}
    (hUT : ∀ x : H, U (T x) = c • T (U x)) (n : ℕ) (x : H) :
    U ((T ^ n) x) = c ^ n • (T ^ n) (U x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, hUT, ih, map_smul, pow_succ', mul_apply_eq_comp, smul_smul]

omit [CompleteSpace H] in
private noncomputable def scaleIsoKerPoly
    {T : H →L[ℂ] H} (c : ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ z ∈ LinearMap.ker T.adjoint.toLinearMap, U z ∈ LinearMap.ker T.adjoint.toLinearMap)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap) :=
  p.sum fun n x ↦ Finsupp.single n
    ⟨c ^ n • U (x : H), (LinearMap.ker T.adjoint.toLinearMap).smul_mem (c ^ n) (hU (x : H) x.2)⟩

private lemma evalKerPoly_sum_finset {T : H →L[ℂ] H} (w : ℂ) (s : Finset ℕ)
    (g : ℕ → ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalKerPoly T w (∑ n ∈ s, g n) = ∑ n ∈ s, evalKerPoly T w (g n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalKerPoly_def]
  | insert n s hn ih =>
    rw [Finset.sum_insert hn, evalKerPoly_add, ih, Finset.sum_insert hn]

private lemma evalOpKerPoly_sum_finset {T : H →L[ℂ] H} (s : Finset ℕ)
    (g : ℕ → ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T (∑ n ∈ s, g n) = ∑ n ∈ s, evalOpKerPoly T (g n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalOpKerPoly_def]
  | insert n s hn ih =>
    rw [Finset.sum_insert hn, evalOpKerPoly_add, ih, Finset.sum_insert hn]

private lemma evalKerPoly_scaleIsoKerPoly
    {T : H →L[ℂ] H} (c w : ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ z ∈ LinearMap.ker T.adjoint.toLinearMap, U z ∈ LinearMap.ker T.adjoint.toLinearMap)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (evalKerPoly T w (scaleIsoKerPoly c U hU p) : H) = U (evalKerPoly T (c * w) p : H) := by
  rw [scaleIsoKerPoly, Finsupp.sum, evalKerPoly_sum_finset, evalKerPoly_def, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [evalKerPoly_single, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    map_smul, smul_smul, mul_pow, mul_comm (w ^ n)]

private lemma evalOpKerPoly_scaleIsoKerPoly
    {T : H →L[ℂ] H} (c : ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hUT : ∀ x : H, U (T x) = c • T (U x))
    (hU : ∀ z ∈ LinearMap.ker T.adjoint.toLinearMap, U z ∈ LinearMap.ker T.adjoint.toLinearMap)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    evalOpKerPoly T (scaleIsoKerPoly c U hU p) = U (evalOpKerPoly T p) := by
  rw [scaleIsoKerPoly, Finsupp.sum, evalOpKerPoly_sum_finset, evalOpKerPoly_def, Finsupp.sum,
    map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [evalOpKerPoly_single, map_smul, linearIsometryEquiv_intertwine_pow hUT n (p n : H)]

private lemma linearIsometryEquiv_intertwine_mem_bpe
    {T : H →L[ℂ] H} {θ : ℝ} {U : H ≃ₗᵢ[ℂ] H}
    (hUT : ∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x))
    {w : ℂ} (hw : w ∈ bpe T) :
    Complex.exp (θ * Complex.I) * w ∈ bpe T := by
  set c : ℂ := Complex.exp (θ * Complex.I)
  rw [mem_bpe_iff, isBoundedPointEvaluation_def] at hw ⊢
  obtain ⟨C, hC0, hC⟩ := hw
  refine ⟨C, hC0, fun p ↦ ?_⟩
  let q := scaleIsoKerPoly c U (fun _ hz ↦ linearIsometryEquiv_intertwine_ker_adjoint hUT hz) p
  have hq_ker : (evalKerPoly T w q : H) = U (evalKerPoly T (c * w) p : H) :=
    evalKerPoly_scaleIsoKerPoly c w U _ p
  have hq_op : evalOpKerPoly T q = U (evalOpKerPoly T p) :=
    evalOpKerPoly_scaleIsoKerPoly c U hUT _ p
  calc
    ‖evalKerPoly T (c * w) p‖ = ‖U (evalKerPoly T (c * w) p : H)‖ := by
      rw [U.norm_map, Submodule.norm_coe]
    _ = ‖evalKerPoly T w q‖ := by
      rw [← hq_ker, Submodule.norm_coe]
    _ ≤ C * ‖evalOpKerPoly T q‖ := hC q
    _ = C * ‖U (evalOpKerPoly T p)‖ := by rw [hq_op]
    _ = C * ‖evalOpKerPoly T p‖ := by rw [U.norm_map]

/-- **Proposition 2.7(iii).** If $T$ is circular, then the restriction $T|_{\mathcal{M}^\perp}$
is circular. -/
theorem HasWanderingSubspaceProperty.isCircular_restrictSubmodule_bpeRangeSubmodule_orthogonal
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hcirc : IsCircular T) :
    IsCircular (restrictSubmodule T hT.bpeRangeSubmodule_orthogonal_invariant) := by
  refine hcirc.restrictSubmodule hT.bpeRangeSubmodule_orthogonal_invariant fun θ U hUT x hx ↦ ?_
  rw [orthogonal_bpeRangeSubmodule_eq_iInf_ker, Submodule.mem_iInf] at hx ⊢
  intro w
  rw [Submodule.mem_iInf]
  intro hw
  set c : ℂ := Complex.exp (θ * Complex.I)
  set c' : ℂ := Complex.exp ((-θ : ℝ) * Complex.I)
  have hUT' : ∀ y : H, U.symm (T y) = c' • T (U.symm y) := symm_intertwine_of_intertwine hUT
  have hc'c : c' * c = 1 := by
    simp only [c, c', ← Complex.exp_add, Complex.ofReal_neg]
    have h0 : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hcw : c * w ∈ bpe T := linearIsometryEquiv_intertwine_mem_bpe hUT hw
  have hxw : bpeEval T (c * w) x = 0 := by
    have h := hx (c * w)
    rw [Submodule.mem_iInf] at h
    exact h hcw
  let V : ↥(LinearMap.ker T.adjoint.toLinearMap) →L[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap) :=
    { toFun := fun z ↦ ⟨U (z : H), linearIsometryEquiv_intertwine_ker_adjoint hUT z.2⟩
      map_add' := fun a b ↦ Subtype.ext (U.map_add a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (U.map_smul r a.1)
      cont := Continuous.subtype_mk (U.continuous.comp continuous_subtype_val) _ }
  let L : H →L[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap) :=
    V.comp ((bpeEval T (c * w)).comp U.symm.toLinearIsometry.toContinuousLinearMap)
  have hL_eq : L = bpeEval T w := by
    refine hT.bpeEval_unique hw L fun p ↦ ?_
    let q := scaleIsoKerPoly c' U.symm
      (fun _ hz ↦ linearIsometryEquiv_intertwine_ker_adjoint hUT' hz) p
    have hq_op : U.symm (evalOpKerPoly T p) = evalOpKerPoly T q :=
      (evalOpKerPoly_scaleIsoKerPoly c' U.symm hUT' _ p).symm
    have hL_apply : L (evalOpKerPoly T p) = V (bpeEval T (c * w) (U.symm (evalOpKerPoly T p))) :=
      rfl
    rw [hL_apply, hq_op, hT.bpeEval_evalOpKerPoly hcw q]
    ext
    change U (evalKerPoly T (c * w) q : H) = (evalKerPoly T w p : H)
    rw [evalKerPoly_scaleIsoKerPoly, U.apply_symm_apply]
    simp only [evalKerPoly_def, Finsupp.sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← mul_assoc, hc'c, one_mul]
  change bpeEval T w (U x) = 0
  rw [← hL_eq]
  have hUx : L (U x) = V (bpeEval T (c * w) (U.symm (U x))) := rfl
  rw [hUx, U.symm_apply_apply, hxw, map_zero]

/-- **Proposition 2.7(iv).** If $T$ is analytic, then the restriction $T|_{\mathcal{M}^\perp}$
is analytic. -/
theorem
  HasWanderingSubspaceProperty.isAnalyticOperator_restrictSubmodule_bpeRangeSubmodule_orthogonal
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hana : IsAnalyticOperator T) :
    IsAnalyticOperator (restrictSubmodule T hT.bpeRangeSubmodule_orthogonal_invariant) :=
  hana.restrictSubmodule hT.bpeRangeSubmodule_orthogonal_invariant

/-- **Proposition 2.7(v).** The orthogonal projection $P_{\mathcal{M}^\perp}$ maps $\ker T^*$
into $\ker(T|_{\mathcal{M}^\perp})^*$. -/
theorem HasWanderingSubspaceProperty.starProjection_bpeRangeSubmodule_orthogonal_mem_ker_adjoint
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T)
    {x : H} (hx : x ∈ LinearMap.ker T.adjoint.toLinearMap) :
    (⟨((bpeRangeSubmodule T)ᗮ).starProjection x,
      ((bpeRangeSubmodule T)ᗮ).starProjection_apply_mem x⟩ :
      ↥(bpeRangeSubmodule T)ᗮ) ∈
        LinearMap.ker
          (restrictSubmodule T hT.bpeRangeSubmodule_orthogonal_invariant).adjoint.toLinearMap := by
  let K : Submodule ℂ H := (bpeRangeSubmodule T)ᗮ
  let S : ↥K →L[ℂ] ↥K := restrictSubmodule T hT.bpeRangeSubmodule_orthogonal_invariant
  change S.adjoint ⟨K.starProjection x, K.starProjection_apply_mem x⟩ = 0
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [inner_zero_left, adjoint_inner_left]
  change ⟪K.starProjection x, (S y : H)⟫_ℂ = 0
  rw [K.inner_starProjection_left_eq_right x (S y : H),
    (K.starProjection_eq_self_iff).mpr (S y).2, coe_restrictSubmodule_apply,
    ← adjoint_inner_left, show T.adjoint x = 0 from hx, inner_zero_left]

end BpeRangeSubmodule

/-! ### 4. Spectrum of circular analytic operators (Corollary 2.8) -/

section CircularAnalyticSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma mem_spectralRadius_of_mem_spectrum {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ spectrum ℂ T) : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
  rw [spectralRadius]
  exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞))
    z (mem_quasispectrum_iff.mpr (Or.inr hz))

private lemma spectrum_subset_closedBall_spectralRadius (T : H →L[ℂ] H) :
    spectrum ℂ T ⊆ Metric.closedBall (0 : ℂ) (spectralRadius ℂ T).toReal := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := mem_spectralRadius_of_mem_spectrum hz
  have htop : spectralRadius ℂ T ≠ ⊤ :=
    (lt_of_le_of_lt (spectralRadius_le_nnNorm T) ENNReal.coe_lt_top).ne
  have hnn : (‖z‖₊ : ℝ≥0) ≤ (spectralRadius ℂ T).toNNReal :=
    (ENNReal.toNNReal_le_toNNReal ENNReal.coe_ne_top htop).mpr hle
  exact_mod_cast hnn

omit [CompleteSpace H] in
private lemma sphere_disjoint_spectrum_of_notMem {T : H →L[ℂ] H} (hcirc : IsCircular T)
    {z : ℂ} (hz0 : z ≠ 0) (hz : z ∉ spectrum ℂ T) :
    Disjoint (Metric.sphere (0 : ℂ) ‖z‖) (spectrum ℂ T) := by
  rw [Set.disjoint_left]
  intro s hs hspec
  rw [Metric.mem_sphere, dist_zero_right] at hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hs
    exact norm_ne_zero_iff.mpr hz0 hs.symm
  have hrot : Complex.exp ((Complex.arg z - Complex.arg s) * Complex.I) * s = z := by
    have h1 : (‖s‖ : ℂ) * Complex.exp (Complex.arg s * Complex.I) = s :=
      Complex.norm_mul_exp_arg_mul_I s
    have h2 : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    calc
      Complex.exp ((Complex.arg z - Complex.arg s) * Complex.I) * s
          = Complex.exp ((Complex.arg z - Complex.arg s) * Complex.I) *
              ((‖s‖ : ℂ) * Complex.exp (Complex.arg s * Complex.I)) := by rw [h1]
      _ = (‖z‖ : ℂ) * (Complex.exp ((Complex.arg z - Complex.arg s) * Complex.I) *
            Complex.exp (Complex.arg s * Complex.I)) := by rw [hs]; ring
      _ = (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) := by
        rw [← Complex.exp_add]
        have harg : (Complex.arg z - Complex.arg s) * Complex.I + Complex.arg s * Complex.I =
            Complex.arg z * Complex.I := by ring
        rw [harg]
      _ = z := h2
  have hz_mem : z ∈ spectrum ℂ T := by
    have hsub : ((Complex.arg z - Complex.arg s : ℝ) : ℂ) = Complex.arg z - Complex.arg s :=
      Complex.ofReal_sub _ _
    rw [← hrot]
    have hmem := hcirc.exp_mul_mem_spectrum (Complex.arg z - Complex.arg s) hspec
    rwa [hsub] at hmem
  exact hz hz_mem

private lemma exists_norm_eq_spectralRadius {T : H →L[ℂ] H} (hne : (spectrum ℂ T).Nonempty) :
    ∃ s₀ ∈ spectrum ℂ T, ‖s₀‖ = (spectralRadius ℂ T).toReal := by
  obtain ⟨s₀, hs₀, hmax⟩ :=
    (spectrum.isCompact T).exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨s₀, hs₀, le_antisymm ?_ ?_⟩
  · have hmem := spectrum_subset_closedBall_spectralRadius T hs₀
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  · have htop : spectralRadius ℂ T ≠ ⊤ :=
      (lt_of_le_of_lt (spectralRadius_le_nnNorm T) ENNReal.coe_lt_top).ne
    have hsup : spectralRadius ℂ T ≤ (‖s₀‖₊ : ℝ≥0∞) := by
      rw [spectralRadius]
      refine iSup₂_le fun s hs ↦ ?_
      rcases mem_quasispectrum_iff.mp hs with rfl | hs
      · simp
      · exact_mod_cast (show ‖s‖ ≤ ‖s₀‖ from hmax hs)
    have hnn : (spectralRadius ℂ T).toNNReal ≤ ‖s₀‖₊ :=
      (ENNReal.toNNReal_le_toNNReal htop ENNReal.coe_ne_top).mpr hsup
    exact_mod_cast hnn

/-- **Corollary 2.8 (general statement).** On a nontrivial complex Hilbert space, the spectrum of
every circular analytic bounded linear operator is the closed disc centered at `0` of radius
`(spectralRadius ℂ T).toReal`. -/
theorem IsCircular.spectrum_eq_closedBall_of_isAnalyticOperator [Nontrivial H]
    {T : H →L[ℂ] H} (hcirc : IsCircular T) (hana : IsAnalyticOperator T) :
    spectrum ℂ T = Metric.closedBall (0 : ℂ) (spectralRadius ℂ T).toReal := by
  refine Subset.antisymm (spectrum_subset_closedBall_spectralRadius T) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0
    exact hana.zero_mem_spectrum
  by_contra hz_not
  have hdisj : Disjoint (Metric.sphere (0 : ℂ) ‖z‖) (spectrum ℂ T) :=
    sphere_disjoint_spectrum_of_notMem hcirc hz0 hz_not
  set ρ : ℝ := ‖z‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hz0
  let A : H →ₗ.[ℂ] H := T.toLinearMap.toPMap ⊤
  have hAspec : A.spectrum = spectrum ℂ T := T.spectrum_toPMap_top
  let W : Set ℂ := A.spectrum ∩ Metric.ball (0 : ℂ) ρ
  let C : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle (0 : ℂ) ρ
  have hC : A.IsSpectralCycle W C := by
    refine
      { isIn_resolventSet := ?_
        subset_spectrum := inter_subset_left
        isCompact := ?_
        isClosed_sdiff := ?_
        windingNumber_eq_one := fun s hs ↦
          TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hs.2
        windingNumber_eq_zero := fun s hs ↦ ?_ }
    · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle,
        abs_of_pos hρ_pos]
      intro s hs
      rw [← not_not (a := s ∈ A.resolventSet), ← LinearPMap.mem_spectrum_iff, hAspec]
      exact Set.disjoint_left.mp hdisj hs
    · have hW_eq : W = A.spectrum ∩ Metric.closedBall (0 : ℂ) ρ := by
        ext s
        simp only [W, Set.mem_inter_iff, and_congr_right_iff]
        intro hs
        rw [Metric.mem_ball, Metric.mem_closedBall]
        refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
        rw [hAspec] at hs
        exact Set.disjoint_left.mp hdisj (Metric.mem_sphere.mpr heq) hs
      rw [hW_eq]
      exact Metric.isCompact_of_isClosed_isBounded
        (A.isClosed_spectrum.inter Metric.isClosed_closedBall)
        (Metric.isBounded_closedBall.subset inter_subset_right)
    · have hsdiff : A.spectrum \ W = A.spectrum ∩ (Metric.ball (0 : ℂ) ρ)ᶜ := by
        ext s
        simp [W]
      rw [hsdiff]
      exact A.isClosed_spectrum.inter Metric.isOpen_ball.isClosed_compl
    · have hnot_ball : s ∉ Metric.ball (0 : ℂ) ρ := fun hb ↦ hs.2 ⟨hs.1, hb⟩
      rw [Metric.mem_ball, not_lt] at hnot_ball
      have hne_dist : ρ ≠ dist s 0 := fun heq ↦ by
        have hs' : s ∈ spectrum ℂ T := hAspec ▸ hs.1
        exact Set.disjoint_left.mp hdisj (Metric.mem_sphere.mpr heq.symm) hs'
      exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ_pos.le
        (lt_of_le_of_ne hnot_ball hne_dist)
  have h0W : (0 : ℂ) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [hAspec]
      exact hana.zero_mem_spectrum
    · simp [hρ_pos]
  obtain ⟨s₀, hs₀_spec, hs₀_norm⟩ := exists_norm_eq_spectralRadius ⟨0, hana.zero_mem_spectrum⟩
  have hs₀_sdiff : s₀ ∈ A.spectrum \ W := by
    refine ⟨hAspec.symm ▸ hs₀_spec, fun hs₀W ↦ ?_⟩
    have hlt : ‖s₀‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hs₀W.2
    have hle : ρ ≤ ‖s₀‖ := by
      rw [hs₀_norm]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  let N : Submodule ℂ H := LinearMap.ker (A.rieszProjection C).toLinearMap
  have hN_closed : IsClosed (N : Set H) := A.isClosed_ker_rieszProjection C
  have hN_comp : CompleteSpace ↥N := hN_closed.isComplete.completeSpace_coe
  have hTN : ∀ x ∈ N, T x ∈ N := by
    intro x hx
    have hinv := (A.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem ⟨x, trivial⟩ hx
    simpa [A, N] using hinv
  set T_N : ↥N →L[ℂ] ↥N := Papers.arxiv_2109_10846.restrictSubmodule T hTN
  have hTN_ana : IsAnalyticOperator T_N := IsAnalyticOperator.restrictSubmodule hana hTN
  have hpart_eq : LinearPMap.spectralPartOnKer hC.isIn_resolventSet = T_N.toLinearMap.toPMap ⊤ := by
    ext x
    · simp [A, LinearPMap.mem_spectralPartOnKer_domain]
    · rw [LinearPMap.coe_spectralPartOnKer_apply]
      simp [A, T_N]
  have hTN_spec : spectrum ℂ T_N = A.spectrum \ W := by
    rw [← T_N.spectrum_toPMap_top, ← hpart_eq, LinearPMap.spectrum_spectralPartOnKer hC]
  have hN_nontriv : Nontrivial ↥N := by
    rw [nontrivial_iff]
    by_contra hsub
    push Not at hsub
    have hunit : IsUnit (algebraMap ℂ (↥N →L[ℂ] ↥N) s₀ - T_N) :=
      spectrum.mem_resolventSet_of_left_right_inverse (b := 0) (c := 0)
        (ContinuousLinearMap.ext fun a ↦ hsub _ _)
        (ContinuousLinearMap.ext fun a ↦ hsub _ _)
    have hs₀N : s₀ ∈ spectrum ℂ T_N := hTN_spec ▸ hs₀_sdiff
    exact hs₀N hunit
  have h0_spec : (0 : ℂ) ∈ A.spectrum \ W := by
    rw [← hTN_spec]
    exact hTN_ana.zero_mem_spectrum
  exact h0_spec.2 h0W

/-- **Corollary 2.8.** For a circular analytic operator $T$ with the wandering subspace property,
if $\mathcal{M}^\perp$ is nontrivial, then the spectrum of $T|_{\mathcal{M}^\perp}$ is the closed
disc centered at $0$ of radius equal to the spectral radius of $T|_{\mathcal{M}^\perp}$. -/
theorem
  HasWanderingSubspaceProperty.spectrum_restrictSubmodule_bpeRangeSubmodule_orthogonal_eq_closedBall
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T)
    (hcirc : IsCircular T) (hana : IsAnalyticOperator T)
    [Nontrivial ↥(bpeRangeSubmodule T)ᗮ] :
    spectrum ℂ (restrictSubmodule T hT.bpeRangeSubmodule_orthogonal_invariant) =
      Metric.closedBall (0 : ℂ)
        (spectralRadius ℂ (restrictSubmodule T hT.bpeRangeSubmodule_orthogonal_invariant)).toReal :=
  (hT.isCircular_restrictSubmodule_bpeRangeSubmodule_orthogonal
    hcirc).spectrum_eq_closedBall_of_isAnalyticOperator
    (hT.isAnalyticOperator_restrictSubmodule_bpeRangeSubmodule_orthogonal hana)

/-- For `infMultCounterexampleOp`, the orthogonal complement
$\mathcal{M}^\perp = (\mathrm{bpeRangeSubmodule}\;T)^\perp$ is nontrivial, witnessing the
`Nontrivial` hypothesis of Corollary 2.8 on a separable Hilbert space. -/
theorem nontrivial_bpeRangeSubmodule_orthogonal_infMultCounterexampleOp :
    Nontrivial ↥(bpeRangeSubmodule infMultCounterexampleOp)ᗮ := by
  let y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 := lp.single 2 (0, 1) (1 : ℂ)
  have hy_mem : y ∈ (bpeRangeSubmodule infMultCounterexampleOp)ᗮ := by
    rw [orthogonal_bpeRangeSubmodule_eq_iInf_ker, Submodule.mem_iInf]
    intro w
    rw [Submodule.mem_iInf, LinearMap.mem_ker, coe_coe]
    intro hw
    have hw0 : w = 0 := by
      by_contra hne
      exact ne_zero_notMem_bpe_infMultCounterexampleOp hne hw
    subst hw0
    rw [hasWanderingSubspaceProperty_infMultCounterexampleOp
      |>.bpeEval_zero_eq_orthogonalProjectionOnto]
    ext1
    change (LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap).starProjection y = 0
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    intro u hu
    have hu01 : u (0, 1) = 0 := (mem_ker_infMultCounterexampleOp_adjoint_iff u).mp hu 0 0
    rw [← inner_conj_symm]
    simp [y, lp.inner_single_left, hu01]
  have hy_ne : (⟨y, hy_mem⟩ : ↥(bpeRangeSubmodule infMultCounterexampleOp)ᗮ) ≠ 0 := by
    intro h0
    have h0' : y = 0 := congrArg Subtype.val h0
    have hcoord := congrArg (fun f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ f (0, 1)) h0'
    simp [y] at hcoord
  exact ⟨⟨⟨y, hy_mem⟩, 0, hy_ne⟩⟩

/-- Concrete nontrivial separable witness for Corollary 2.8 (both global and $\mathcal{M}^\perp$
statements). -/
theorem cor2_8_nontrivial_witness :
    Nontrivial (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ∧
    Nontrivial ↥(bpeRangeSubmodule infMultCounterexampleOp)ᗮ ∧
    spectrum ℂ (restrictSubmodule infMultCounterexampleOp
      hasWanderingSubspaceProperty_infMultCounterexampleOp.bpeRangeSubmodule_orthogonal_invariant) =
      Metric.closedBall (0 : ℂ) (spectralRadius ℂ (restrictSubmodule infMultCounterexampleOp
        hasWanderingSubspaceProperty_infMultCounterexampleOp.bpeRangeSubmodule_orthogonal_invariant
        )).toReal := by
  have : Nontrivial ↥(bpeRangeSubmodule infMultCounterexampleOp)ᗮ :=
    nontrivial_bpeRangeSubmodule_orthogonal_infMultCounterexampleOp
  exact ⟨infMultCounterexampleOp_nontrivial_circular_analytic_wandering.1,
    nontrivial_bpeRangeSubmodule_orthogonal_infMultCounterexampleOp,
    hasWanderingSubspaceProperty_infMultCounterexampleOp
      |>.spectrum_restrictSubmodule_bpeRangeSubmodule_orthogonal_eq_closedBall
        isCircular_infMultCounterexampleOp isAnalyticOperator_infMultCounterexampleOp⟩

end CircularAnalyticSpectrum

/-! ### 5. Completeness of eigenspaces for left-invertible analytic operators (Proposition 2.10) -/

section LeftInvertibleAnalyticDensity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_pow_eq (A : H →L[ℂ] H) (n : ℕ) :
    (A ^ n).adjoint = A.adjoint ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [adjoint_inner_left]
    rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, ih, (Commute.self_pow A.adjoint n).eq]

private lemma spectralRadius_adjoint_eq (A : H →L[ℂ] H) :
    spectralRadius ℂ A.adjoint = spectralRadius ℂ A := by
  have ht1 := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A.adjoint
  have ht2 := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A
  have heq : (fun n : ℕ ↦ (‖A.adjoint ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) =
      fun n : ℕ ↦ (‖A ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
    ext n
    congr 1
    exact ENNReal.coe_inj.mpr (NNReal.eq (by simp [← adjoint_pow_eq]))
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma summable_pow_smul_adjoint_of_eball {A : H →L[ℂ] H}
    {w : ℂ} (hw : w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ A)⁻¹) (x : H) :
    Summable (fun n : ℕ ↦ w ^ n • ((A.adjoint ^ n) x)) := by
  rw [Metric.mem_eball, edist_zero_right] at hw
  have hlt : (‖w‖₊ : ℝ≥0∞) < (localSpectralRadius A.adjoint x)⁻¹ := by
    refine lt_of_lt_of_le hw ?_
    rw [← spectralRadius_adjoint_eq A]
    exact ENNReal.inv_le_inv.mpr (localSpectralRadius_le_spectralRadius A.adjoint x)
  exact summable_pow_smul_of_nnnorm_lt_inv_localSpectralRadius hlt

private lemma isUnit_one_sub_smul_adjoint_of_eball {A : H →L[ℂ] H}
    {w : ℂ} (hw : w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ A)⁻¹) :
    IsUnit (1 - w • A.adjoint) := by
  by_cases hw0 : w = 0
  · subst hw0
    simp
  rw [Metric.mem_eball, edist_zero_right] at hw
  have hwnn : ‖w‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hw0
  have hlt_inv : spectralRadius ℂ A.adjoint < ((‖w‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius_adjoint_eq A, ENNReal.coe_inv hwnn]
    exact ENNReal.lt_inv_iff_lt_inv.mp hw
  have hnot_spec : w⁻¹ ∉ spectrum ℂ A.adjoint := by
    intro hmem
    have hle : (‖w⁻¹‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A.adjoint :=
      mem_spectralRadius_of_mem_spectrum hmem
    rw [nnNorm_inv] at hle
    exact not_lt_of_ge hle hlt_inv
  rw [spectrum.mem_iff, not_not] at hnot_spec
  have heq : 1 - w • A.adjoint =
      (Units.mk0 w hw0 : ℂ) • (algebraMap ℂ (H →L[ℂ] H) w⁻¹ - A.adjoint) := by
    ext y
    simp [smul_sub, smul_smul, mul_inv_cancel₀ hw0]
  rw [heq]
  exact hnot_spec.smul (Units.mk0 w hw0)

private lemma isClosed_range_of_isLeftInvertible {A : H →L[ℂ] H} (hA : IsLeftInvertible A) :
    IsClosed (LinearMap.range A.toLinearMap : Set H) := by
  obtain ⟨L, hL⟩ := isLeftInvertible_iff.mp hA
  change IsClosed (Set.range A)
  rw [← isSeqClosed_iff_isClosed]
  rintro u z hu htend
  choose y hy using hu
  have hbound : ∀ a b : H, ‖a - b‖ ≤ ‖L‖ * ‖A a - A b‖ := by
    intro a b
    have h1 : L (A (a - b)) = a - b := by
      simpa [comp_apply] using DFunLike.congr_fun hL (a - b)
    rw [← h1, map_sub]
    exact L.le_opNorm _
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C : ℝ := max 1 ‖L‖
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    calc
      ‖y m - y n‖ ≤ ‖L‖ * ‖A (y m) - A (y n)‖ := hbound (y m) (y n)
      _ ≤ C * ‖A (y m) - A (y n)‖ := by gcongr; exact le_max_right 1 _
      _ < C * (ε / C) := by
        gcongr
        rw [hy m, hy n]
        exact hN m hm n hn
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨y₀, tendsto_nhds_unique
    (by simpa only [Function.comp_def, hy] using (A.continuous.tendsto y₀).comp hy₀) htend⟩

/-- **Proposition 2.10 (orthogonality step).** If $T$ is left-invertible, analytic, and has the
wandering subspace property, then any vector orthogonal to
$\bigvee_{w \in \mathbb{D}(0, r(T')^{-1})} E_w^*(\ker T^*)$ must vanish. -/
theorem IsLeftInvertible.eq_zero_of_isAnalyticOperator_of_mem_closure_range_eball
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) {x : H}
    (hx : x ∈ (⨆ w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹,
      LinearMap.range (bpeEval T w).adjoint.toLinearMap).topologicalClosureᗮ) :
    x = 0 := by
  by_contra hx0
  let r : ℝ≥0∞ := (spectralRadius ℂ (cauchyDual T))⁻¹
  let G : Set ℂ := Metric.eball (0 : ℂ) r
  have hr_pos : 0 < r := ENNReal.inv_pos.mpr
    (lt_of_le_of_lt (spectralRadius_le_nnNorm (cauchyDual T)) ENNReal.coe_lt_top).ne
  have h0G : (0 : ℂ) ∈ G := by simp [G, hr_pos]
  let T' : H →L[ℂ] H := cauchyDual T
  let f : ℂ → H := fun w ↦ ∑' n : ℕ, w ^ n • ((T'.adjoint ^ (n + 1)) x)
  have hf_ana : AnalyticOnNhd ℂ f G := by
    let p : FormalMultilinearSeries ℂ ℂ H :=
      fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((T'.adjoint ^ (n + 1)) x)
    have hp_rad : r ≤ p.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
      have hsumm_norm : Summable (fun n : ℕ ↦ (ρ : ℝ) ^ n * ‖(T'.adjoint ^ n) x‖) := by
        have hlt : (ρ : ℝ≥0∞) < (localSpectralRadius T'.adjoint x)⁻¹ := by
          refine lt_of_lt_of_le hρ ?_
          change (spectralRadius ℂ T')⁻¹ ≤ (localSpectralRadius T'.adjoint x)⁻¹
          rw [← spectralRadius_adjoint_eq T']
          exact ENNReal.inv_le_inv.mpr (localSpectralRadius_le_spectralRadius T'.adjoint x)
        exact summable_pow_mul_norm_of_lt_inv_localSpectralRadius hlt
      refine FormalMultilinearSeries.le_radius_of_summable_nnNorm p ?_
      have hsumm_real : Summable (fun n : ℕ ↦ (‖p n‖₊ : ℝ) * (ρ : ℝ) ^ n) := by
        refine (hsumm_norm.mul_left ‖T'.adjoint‖).of_nonneg_of_le
          (fun _ ↦ by positivity) fun n ↦ ?_
        have hpn : ‖p n‖ = ‖(T'.adjoint ^ (n + 1)) x‖ :=
          ContinuousMultilinearMap.norm_mkPiRing _
        rw [coe_nnNorm, hpn, pow_succ', mul_apply_eq_comp]
        calc
          ‖T'.adjoint ((T'.adjoint ^ n) x)‖ * (ρ : ℝ) ^ n
              ≤ (‖T'.adjoint‖ * ‖(T'.adjoint ^ n) x‖) * (ρ : ℝ) ^ n := by
            gcongr
            exact T'.adjoint.le_opNorm _
          _ = ‖T'.adjoint‖ * ((ρ : ℝ) ^ n * ‖(T'.adjoint ^ n) x‖) := by ring
      exact NNReal.summable_coe.mp hsumm_real
    have hball := p.hasFPowerSeriesOnBall (lt_of_lt_of_le hr_pos hp_rad)
    have hsum_eq : EqOn p.sum f G := fun w _ ↦ by
      simp [f, p, FormalMultilinearSeries.sum]
    exact (hball.analyticOnNhd.mono (Metric.eball_subset_eball hp_rad)).congr
      Metric.isOpen_eball hsum_eq
  have hfx : ∀ w ∈ G, (w • ContinuousLinearMap.id ℂ H - T) (-f w) = x := by
    intro w hwG
    have hwbpe : w ∈ bpe T := hleft.eball_inv_spectralRadius_subset_bpe hT hwG
    obtain ⟨u, hu⟩ := isUnit_one_sub_smul_adjoint_of_eball hwG
    have hleft_w : IsLeftInvertible (T - w • ContinuousLinearMap.id ℂ H) := by
      rw [isLeftInvertible_iff]
      refine ⟨(u⁻¹ : (H →L[ℂ] H)ˣ).val.comp T'.adjoint, ?_⟩
      have hmul : T'.adjoint.comp (T - w • ContinuousLinearMap.id ℂ H) = 1 - w • T'.adjoint := by
        ext y
        have h1 : T'.adjoint (T y) = y := by
          simpa [comp_apply] using DFunLike.congr_fun hleft.cauchyDual_adjoint_comp y
        simp [h1]
      rw [comp_assoc, hmul, ← hu]
      exact Units.inv_mul u
    have hEw0 : bpeEval T w x = 0 := by
      refine ext_inner_left ℂ fun u ↦ ?_
      rw [inner_zero_right, ← adjoint_inner_left, inner_eq_zero_symm]
      have hmem : (bpeEval T w).adjoint u ∈
          (⨆ z ∈ G, LinearMap.range (bpeEval T z).adjoint.toLinearMap).topologicalClosure := by
        apply Submodule.le_topologicalClosure
        exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hwG ⟨u, rfl⟩)
      exact (Submodule.mem_orthogonal' _ x).mp hx _ hmem
    have hx_ran : x ∈ LinearMap.range (T - w • ContinuousLinearMap.id ℂ H).toLinearMap := by
      have hcl :
          x ∈ (LinearMap.range
            (T - w • ContinuousLinearMap.id ℂ H).toLinearMap).topologicalClosure := by
        rw [← hT.ker_bpeEval_eq_topologicalClosure_range hwbpe]
        exact hEw0
      rwa [(isClosed_range_of_isLeftInvertible hleft_w).submodule_topologicalClosure_eq] at hcl
    rcases hx_ran with ⟨yw, hyw⟩
    have hyw_eq : (1 - w • T'.adjoint) yw = T'.adjoint x := by
      have h1 : T'.adjoint ((T - w • ContinuousLinearMap.id ℂ H) yw) = T'.adjoint x :=
        congrArg T'.adjoint hyw
      have h2 : T'.adjoint (T yw) = yw := by
        simpa [comp_apply] using DFunLike.congr_fun hleft.cauchyDual_adjoint_comp yw
      simpa [h2] using h1
    have hsumm_w : Summable (fun n : ℕ ↦ w ^ n • ((T'.adjoint ^ (n + 1)) x)) :=
      (summable_pow_smul_adjoint_of_eball hwG (T'.adjoint x)).congr fun n ↦ by
        rw [pow_succ, mul_apply_eq_comp]
    have hfw_eq : (1 - w • T'.adjoint) (f w) = T'.adjoint x := by
      rw [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.map_tsum T'.adjoint hsumm_w]
      have hsmul_tsum :
          w • (∑' n : ℕ, T'.adjoint (w ^ n • ((T'.adjoint ^ (n + 1)) x))) =
            ∑' n : ℕ, w • T'.adjoint (w ^ n • ((T'.adjoint ^ (n + 1)) x)) :=
        ContinuousLinearMap.map_tsum (w • ContinuousLinearMap.id ℂ H)
          (hsumm_w.map T'.adjoint T'.adjoint.continuous)
      rw [hsmul_tsum]
      have hshift :
          (∑' n : ℕ, w • T'.adjoint (w ^ n • ((T'.adjoint ^ (n + 1)) x))) =
            ∑' n : ℕ, w ^ (n + 1) • ((T'.adjoint ^ (n + 2)) x) := by
        refine tsum_congr fun n ↦ ?_
        rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', smul_smul, ← pow_succ']
      rw [hshift]
      change (∑' n : ℕ, w ^ n • ((T'.adjoint ^ (n + 1)) x)) -
        ∑' n : ℕ, w ^ (n + 1) • ((T'.adjoint ^ (n + 2)) x) = T'.adjoint x
      rw [hsumm_w.tsum_eq_zero_add]
      simp [add_sub_cancel_right]
    have hfyw : f w = yw := by
      have h1 : (u : H →L[ℂ] H) (f w) = (u : H →L[ℂ] H) yw := by rw [hu, hfw_eq, hyw_eq]
      calc
        f w = ((u⁻¹ * u : (H →L[ℂ] H)ˣ).val) (f w) := by simp
        _ = (u⁻¹ : (H →L[ℂ] H)ˣ).val ((u : H →L[ℂ] H) (f w)) := rfl
        _ = (u⁻¹ : (H →L[ℂ] H)ˣ).val ((u : H →L[ℂ] H) yw) := by rw [h1]
        _ = yw := by change ((u⁻¹ * u : (H →L[ℂ] H)ˣ).val) yw = yw; simp
    rw [hfyw, map_neg, sub_apply, smul_apply, id_apply, ← neg_sub, neg_neg]
    exact hyw
  have h0_res : (0 : ℂ) ∈ localResolvent T x :=
    mem_localResolvent_iff.mpr ⟨G, Metric.isOpen_eball, h0G, fun w ↦ -f w, hf_ana.neg, hfx⟩
  exact (mem_localSpectrum_iff.mp (hana.zero_mem_localSpectrum hx0)) h0_res

/-- **Proposition 2.10.** If $T$ is a left-invertible analytic operator with the wandering
subspace property, then the closed linear span
$\bigvee_{w \in \mathbb{D}(0, r(T')^{-1})} E_w^*(\ker T^*)$ is the whole Hilbert space $H$. -/
theorem IsLeftInvertible.iSup_range_adjoint_bpeEval_eball_eq_top
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) :
    (⨆ w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹,
      LinearMap.range (bpeEval T w).adjoint.toLinearMap).topologicalClosure = ⊤ := by
  set M : Submodule ℂ H :=
    (⨆ w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹,
      LinearMap.range (bpeEval T w).adjoint.toLinearMap).topologicalClosure
  have horth : Mᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact hleft.eq_zero_of_isAnalyticOperator_of_mem_closure_range_eball hT hana hx
  have hcl : M.topologicalClosure = M :=
    (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
  rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]

/-- Consequence of Proposition 2.10: for a left-invertible analytic operator $T$ with the
wandering subspace property, $\mathcal{M} = \bigvee_{w \in \mathrm{bpe}(T)} E_w^*(\ker T^*) = H$. -/
theorem IsLeftInvertible.bpeRangeSubmodule_eq_top
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) :
    bpeRangeSubmodule T = ⊤ := by
  rw [eq_top_iff, ← hleft.iSup_range_adjoint_bpeEval_eball_eq_top hT hana, bpeRangeSubmodule_def]
  refine Submodule.topologicalClosure_mono ?_
  refine iSup₂_le fun w hw ↦ ?_
  exact le_iSup₂ (f := fun z (_ : z ∈ bpe T) ↦ LinearMap.range (bpeEval T z).adjoint.toLinearMap)
    w (hleft.eball_inv_spectralRadius_subset_bpe hT hw)

end LeftInvertibleAnalyticDensity

end Papers.arxiv_2109_10846
