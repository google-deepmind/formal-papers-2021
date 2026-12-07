module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Under-Approximate
   Reachability Analysis for a Class of Linear Systems with Inputs", arXiv:2112.13503 (v5),
   https://arxiv.org/abs/2112.13503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Papers.arxiv_2112_13503.MatrixExpTaylor
public import Papers.arxiv_2112_13503.Reachability

import Mathlib.Topology.Instances.Matrix

/-!
# Under-Approximation Operators, Recursive Algorithm, and Zonotopic Implementation

This module formalizes Section IV and Section V of Mohamed Serry and Jun Liu,
*"Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs"*
(`arXiv:2112.13503v5`), under standard Lean axioms.

## Main declarations

- `alphaMax` and `image_mulVec_subset_of_le_alphaMax`: Lemma 6
  (`lem:UnderApproximatingImageofLinearMap`) for linear-map images of $\mathbb{A}_m$.
- `deflationLambda` and `taylorExp_image_subset_homogReachSet`: deflation coefficient $\lambda$
  (`eq:lambda`) and Corollary 1 (`cor:UnderApproximatingRX`).
- `gammaMax`, `inf_matrixLowerBound_pos_of_continuousOn`,
  `integral_image_subset_setValuedIntegral`, `taylorExpIntegral_image_subset_setValuedIntegral`,
  and `taylorExpIntegral_image_subset_inputReachSet`: $\gamma_m$ (`eq:gamma_m`), Lemma 8
  (`lem:UnderApproximatingSetValuedIntegral`) via Kuratowski–Ryll-Nardzewski measurable selection,
  and Corollary 2 (`cor:UnderApproximatingRU`).
- `taylorTermsKappa`, `taylorTermsEta`, `homogUnderApprox`, `inputUnderApprox`: Taylor term
  selection criteria $\kappa, \eta$ (`eq:Kappa`, `eq:Eta`) and operators $\mathcal{H}$,
  $\mathcal{I}$.
- `approxSeqS`, `approxSeqV`, `approxSeqW`, `approxSeqLambda`, `proposedMethod_underApprox`,
  `approxSeqW_subset_reachSet_zero`, `approxSeqS_subset_reachSet_zero`: Theorem 1
  (`thm:ProposedMethod`) and Remark 2 (`rem:Assumptions`).
- `exists_zonotopeSet_approxSeqS`, `exists_zonotopeSet_approxSeqV`,
  `exists_zonotopeSet_approxSeqW`, `exists_zonotopeSet_approxSeqLambda`,
  `sum_generatorCount_approxSeqLambda`: Section V zonotopic representation and generator counts.
-/

public section

namespace Papers.arxiv_2112_13503

open Filter MeasureTheory Topology
open scoped Matrix Pointwise

noncomputable section

/-! ### Private auxiliary bounds and continuity helpers -/

private lemma div_sub_le_div_sub {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hy₀ : 0 ≤ y₂) (hy : y₂ ≤ y₁) (hyx : y₁ ≤ x₁)
    (hz₀ : 0 ≤ z₂) (hz : z₂ ≤ z₁) :
    (x₁ - y₁) / (x₁ + z₁) ≤ (x₂ - y₂) / (x₂ + z₂) := by
  have hz₁ : 0 ≤ z₁ := hz₀.trans hz
  have hden₁ : 0 < x₁ + z₁ := add_pos_of_pos_of_nonneg hx₁ hz₁
  have hden₂ : 0 < x₂ + z₂ := add_pos_of_pos_of_nonneg (hx₁.trans_le hx) hz₀
  have hstep1 : (x₁ - y₁) / (x₁ + z₁) ≤ (x₂ - y₁) / (x₂ + z₁) := by
    rw [div_le_div_iff₀ hden₁ (add_pos_of_pos_of_nonneg (hx₁.trans_le hx) hz₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (hy₀.trans hy) hz₁)]
  have hstep2 : (x₂ - y₁) / (x₂ + z₁) ≤ (x₂ - y₂) / (x₂ + z₂) :=
    div_le_div₀ (sub_nonneg.mpr (hy.trans (hyx.trans hx))) (sub_le_sub_left hy x₂) hden₂
      (add_le_add le_rfl hz)
  exact hstep1.trans hstep2

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt

open scoped Matrix.Norms.Operator in
private lemma inducedMatrixNorm_le_const_mul_opNorm {n m : Type*} [Fintype n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : Matrix n m ℝ, inducedMatrixNorm νn νm M ≤ K * ‖M‖ := by
  obtain ⟨cm, _, hcm, _, hm_le⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (m → ℝ)) hνm
  obtain ⟨Cn, hCn, hn_le⟩ := seminorm_le_const_mul_norm νn
  refine ⟨Cn * cm⁻¹, mul_nonneg hCn (inv_nonneg.mpr hcm.le), fun M ↦ ?_⟩
  refine inducedMatrixNorm_le_of_mulVec_le νn νm M (mul_nonneg (by positivity) (norm_nonneg M))
    fun x ↦ ?_
  have hx : ‖x‖ ≤ cm⁻¹ * νm x := by
    have h := mul_le_mul_of_nonneg_left (hm_le x).1 (inv_nonneg.mpr hcm.le)
    simpa [← mul_assoc, hcm.ne'] using h
  calc νn (M *ᵥ x) ≤ Cn * ‖M *ᵥ x‖ := hn_le _
    _ ≤ Cn * (‖M‖ * (cm⁻¹ * νm x)) := mul_le_mul_of_nonneg_left
        ((Matrix.linfty_opNorm_mulVec M x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg M)))
        hCn
    _ = Cn * cm⁻¹ * ‖M‖ * νm x := by ring

open scoped Matrix.Norms.Operator in
private lemma continuous_inducedMatrixNorm_local {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite) :
    Continuous fun M : Matrix n m ℝ ↦ inducedMatrixNorm νn νm M := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨K, hK, hbd⟩ := inducedMatrixNorm_le_const_mul_opNorm νn hνm
  have hsub (A B : Matrix n m ℝ) :
      inducedMatrixNorm νn νm A - inducedMatrixNorm νn νm B ≤
        inducedMatrixNorm νn νm (A - B) := by
    have h := inducedMatrixNorm_add_le νn hνm B (A - B); rw [add_sub_cancel] at h; linarith
  have hlip : LipschitzWith ⟨K, hK⟩ (inducedMatrixNorm νn νm) :=
    LipschitzWith.of_dist_le_mul fun N M ↦ by
      have hNM : inducedMatrixNorm νn νm (N - M) ≤ K * dist N M := by
        rw [dist_eq_norm]; exact hbd (N - M)
      have hMN : inducedMatrixNorm νn νm (M - N) ≤ K * dist N M := by
        rw [← neg_sub N M, inducedMatrixNorm_neg, dist_eq_norm]; exact hbd (N - M)
      change |inducedMatrixNorm νn νm N - inducedMatrixNorm νn νm M| ≤ K * dist N M
      rw [abs_le]; exact ⟨by linarith [hsub M N], by linarith [hsub N M]⟩
  exact hlip.continuous

private lemma full_row_rank_mul {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {P : Matrix n m ℝ} {G : Matrix m p ℝ}
    (hP : P.rank = Fintype.card n) (hG : G.rank = Fintype.card m) :
    (P * G).rank = Fintype.card n := by
  refine le_antisymm (P * G).rank_le_card_height ?_
  have hsylv := Matrix.rank_add_rank_le_card_add_rank_mul P G
  rw [hP, hG] at hsylv; omega

private lemma exists_mem_toSet_mulVec_eq_of_err_le {n m : Type*} [Fintype n] [Nonempty n]
    [Fintype m] {νn : Seminorm ℝ (n → ℝ)} (hνn : νn.IsDefinite) (Ω : AffineUnitBall m)
    {M Mtilde : Matrix n m ℝ} (hM : M.rank = Fintype.card n) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {x : Fin Ω.dim → ℝ} (hx : x ∈ Ω.normDom.closedBall 0 1)
    (herr : νn ((Mtilde - M) *ᵥ Ω.center + α • (((Mtilde - M) * Ω.gen) *ᵥ x)) ≤
      (1 - α) * matrixLowerBound νn Ω.normDom (M * Ω.gen)) :
    ∃ u ∈ Ω.toSet, M *ᵥ u = Mtilde *ᵥ (Ω.center + (α • Ω.gen) *ᵥ x) := by
  have hMG := full_row_rank_mul hM Ω.fullRowRank
  have hlb_pos : 0 < matrixLowerBound νn Ω.normDom (M * Ω.gen) :=
    (inv_inducedMatrixNorm_pinv_le_matrixLowerBound hνn Ω.isDefinite_normDom hMG).2.2
  let err : n → ℝ := (Mtilde - M) *ᵥ Ω.center + α • (((Mtilde - M) * Ω.gen) *ᵥ x)
  have herr_mem : ∃ b₁ : Fin Ω.dim → ℝ, Ω.normDom b₁ ≤ 1 ∧
      (1 - α) • ((M * Ω.gen) *ᵥ b₁) = err := by
    by_cases h1α : 1 - α = 0
    · have h0 : νn err ≤ 0 := by simpa [h1α] using herr
      have herr0 : err = 0 := hνn.eq_zero_iff.mp (le_antisymm h0 (apply_nonneg νn err))
      exact ⟨0, by simp, by simp [h1α, herr0]⟩
    · have h1α_pos : 0 < 1 - α := lt_of_le_of_ne (sub_nonneg.mpr hα1) (Ne.symm h1α)
      let scale : ℝ := (1 - α) * matrixLowerBound νn Ω.normDom (M * Ω.gen)
      have hscale : 0 < scale := mul_pos h1α_pos hlb_pos
      have hz_ball : scale⁻¹ • err ∈ νn.closedBall 0 1 := by
        rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
        exact (inv_mul_le_one₀ hscale).mpr herr
      obtain ⟨b₁, hb₁, hb₁_eq⟩ := smul_closedUnitBall_subset_image_mulVec hνn
        Ω.isDefinite_normDom hMG ⟨scale⁻¹ • err, hz_ball, rfl⟩
      rw [Seminorm.mem_closedBall_zero] at hb₁
      refine ⟨b₁, hb₁, ?_⟩
      calc (1 - α) • ((M * Ω.gen) *ᵥ b₁)
          = (1 - α) • (matrixLowerBound νn Ω.normDom (M * Ω.gen) • (scale⁻¹ • err)) := by
            rw [hb₁_eq]
        _ = ((1 - α) * matrixLowerBound νn Ω.normDom (M * Ω.gen) * scale⁻¹) • err := by
            simp only [smul_smul]; ring_nf
        _ = err := by rw [mul_inv_cancel₀ hscale.ne', one_smul]
  obtain ⟨b₁, hb₁, hb₁_eq⟩ := herr_mem
  refine ⟨Ω.center + Ω.gen *ᵥ ((1 - α) • b₁ + α • x), (Ω.mem_toSet_iff _).mpr
    ⟨(1 - α) • b₁ + α • x, ?_, rfl⟩, ?_⟩
  · calc Ω.normDom ((1 - α) • b₁ + α • x)
        ≤ Ω.normDom ((1 - α) • b₁) + Ω.normDom (α • x) := map_add_le_add Ω.normDom _ _
      _ = (1 - α) * Ω.normDom b₁ + α * Ω.normDom x := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr hα1),
            Real.norm_of_nonneg hα0]
      _ ≤ (1 - α) * 1 + α * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hb₁ (sub_nonneg.mpr hα1))
            (mul_le_mul_of_nonneg_left (Seminorm.mem_closedBall_zero Ω.normDom |>.mp hx) hα0)
      _ = 1 := by ring
  · calc M *ᵥ (Ω.center + Ω.gen *ᵥ ((1 - α) • b₁ + α • x))
        = M *ᵥ Ω.center + (1 - α) • ((M * Ω.gen) *ᵥ b₁) + α • ((M * Ω.gen) *ᵥ x) := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]; abel
      _ = M *ᵥ Ω.center + err + α • ((M * Ω.gen) *ᵥ x) := by rw [hb₁_eq]
      _ = Mtilde *ᵥ (Ω.center + (α • Ω.gen) *ᵥ x) := by
          dsimp only [err]
          simp only [Matrix.mulVec_add, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_smul, smul_sub, Matrix.mulVec_mulVec]
          abel

/-! ### Linear-map image under-approximation (Lemma 6) -/

section LinearMapImage

/-- Maximal deflation factor $\alpha_m(\Omega, P, \tilde{P})$ (`eq:alpha_m`) in Lemma 6. -/
def alphaMax {n m p : Type*} [Fintype m] [Fintype p] (νn : Seminorm ℝ (n → ℝ))
    (νp : Seminorm ℝ (p → ℝ)) (c : m → ℝ) (G : Matrix m p ℝ) (P Ptilde : Matrix n m ℝ) : ℝ :=
  (matrixLowerBound νn νp (P * G) - νn ((Ptilde - P) *ᵥ c)) /
    (matrixLowerBound νn νp (P * G) + inducedMatrixNorm νn νp ((Ptilde - P) * G))

/-- Definitional unfolding of `alphaMax`. -/
theorem alphaMax_def {n m p : Type*} [Fintype m] [Fintype p] (νn : Seminorm ℝ (n → ℝ))
    (νp : Seminorm ℝ (p → ℝ)) (c : m → ℝ) (G : Matrix m p ℝ) (P Ptilde : Matrix n m ℝ) :
    alphaMax νn νp c G P Ptilde =
      (matrixLowerBound νn νp (P * G) - νn ((Ptilde - P) *ᵥ c)) /
        (matrixLowerBound νn νp (P * G) + inducedMatrixNorm νn νp ((Ptilde - P) * G)) := by rfl

/-- `alphaMax` is always at most `1`. -/
theorem alphaMax_le_one {n m p : Type*} [Fintype m] [Fintype p] (νn : Seminorm ℝ (n → ℝ))
    (νp : Seminorm ℝ (p → ℝ)) (c : m → ℝ) (G : Matrix m p ℝ) (P Ptilde : Matrix n m ℝ) :
    alphaMax νn νp c G P Ptilde ≤ 1 := by
  rw [alphaMax_def]
  have hlb := matrixLowerBound_nonneg νn νp (P * G)
  have hnorm := inducedMatrixNorm_nonneg νn νp ((Ptilde - P) * G)
  have hc := apply_nonneg νn ((Ptilde - P) *ᵥ c)
  rcases eq_or_lt_of_le (add_nonneg hlb hnorm) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (by linarith)

/-- `alphaMax` is nonnegative whenever $\|(\tilde{P} - P) c\| \le \|P G\|_l$. -/
theorem alphaMax_nonneg {n m p : Type*} [Fintype m] [Fintype p] (νn : Seminorm ℝ (n → ℝ))
    (νp : Seminorm ℝ (p → ℝ)) (c : m → ℝ) (G : Matrix m p ℝ) (P Ptilde : Matrix n m ℝ)
    (hc : νn ((Ptilde - P) *ᵥ c) ≤ matrixLowerBound νn νp (P * G)) :
    0 ≤ alphaMax νn νp c G P Ptilde := by
  rw [alphaMax_def]
  exact div_nonneg (sub_nonneg.mpr hc)
    (add_nonneg (matrixLowerBound_nonneg νn νp (P * G))
      (inducedMatrixNorm_nonneg νn νp ((Ptilde - P) * G)))

/-- **Lemma 6 (`lem:UnderApproximatingImageofLinearMap`)**: for full-row-rank $P$,
$\Omega = c + G \mathbf{B}_p \in \mathbb{A}_m$, and
$\alpha \in [0, \alpha_m(\Omega, P, \tilde{P})]$ (which is nonempty whenever
$\|(\tilde{P} - P) c\| \le \|P G\|_l$ by `alphaMax_nonneg`), we have
$\tilde{P}(c + \alpha G \mathbf{B}_p) \subseteq P \Omega$. -/
theorem image_mulVec_subset_of_le_alphaMax {n m : Type*} [Fintype n] [Nonempty n] [Fintype m]
    {νn : Seminorm ℝ (n → ℝ)} (hνn : νn.IsDefinite) (Ω : AffineUnitBall m)
    {P Ptilde : Matrix n m ℝ} (hP : P.rank = Fintype.card n)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (alphaMax νn Ω.normDom Ω.center Ω.gen P Ptilde)) :
    Ptilde.mulVec '' (Ω.center +ᵥ ((α • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)) ⊆
      P.mulVec '' Ω.toSet := by
  have hPG := full_row_rank_mul hP Ω.fullRowRank
  have hlb_pos : 0 < matrixLowerBound νn Ω.normDom (P * Ω.gen) :=
    (inv_inducedMatrixNorm_pinv_le_matrixLowerBound hνn Ω.isDefinite_normDom hPG).2.2
  have hden_pos : 0 < matrixLowerBound νn Ω.normDom (P * Ω.gen) +
      inducedMatrixNorm νn Ω.normDom ((Ptilde - P) * Ω.gen) :=
    add_pos_of_pos_of_nonneg hlb_pos (inducedMatrixNorm_nonneg νn Ω.normDom _)
  have hα_mul := (le_div_iff₀ hden_pos).mp hα.2
  have hα_err : νn ((Ptilde - P) *ᵥ Ω.center) +
      α * inducedMatrixNorm νn Ω.normDom ((Ptilde - P) * Ω.gen) ≤
      (1 - α) * matrixLowerBound νn Ω.normDom (P * Ω.gen) := by linarith
  have hα_le1 : α ≤ 1 := hα.2.trans (alphaMax_le_one _ _ _ _ _ _)
  rintro _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  dsimp only; rw [vadd_eq_add]
  refine exists_mem_toSet_mulVec_eq_of_err_le hνn Ω hP hα.1 hα_le1 hb ?_
  calc νn ((Ptilde - P) *ᵥ Ω.center + α • (((Ptilde - P) * Ω.gen) *ᵥ b))
      ≤ νn ((Ptilde - P) *ᵥ Ω.center) + νn (α • (((Ptilde - P) * Ω.gen) *ᵥ b)) :=
        map_add_le_add νn _ _
    _ = νn ((Ptilde - P) *ᵥ Ω.center) + α * νn (((Ptilde - P) * Ω.gen) *ᵥ b) := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg hα.1]
    _ ≤ νn ((Ptilde - P) *ᵥ Ω.center) +
          α * (inducedMatrixNorm νn Ω.normDom ((Ptilde - P) * Ω.gen) * Ω.normDom b) := by
        gcongr; exacts [hα.1, apply_mulVec_le_inducedMatrixNorm νn Ω.isDefinite_normDom _ b]
    _ ≤ νn ((Ptilde - P) *ᵥ Ω.center) +
          α * inducedMatrixNorm νn Ω.normDom ((Ptilde - P) * Ω.gen) := by
        gcongr; exacts [hα.1, mul_le_of_le_one_right (inducedMatrixNorm_nonneg _ _ _)
          (Seminorm.mem_closedBall_zero Ω.normDom |>.mp hb)]
    _ ≤ (1 - α) * matrixLowerBound νn Ω.normDom (P * Ω.gen) := hα_err

end LinearMapImage

/-! ### Deflation coefficient and Corollary 1 (`cor:UnderApproximatingRX`) -/

section DeflationAndHomog

/-- Deflation coefficient $\lambda(t, \Omega, k)$ (`eq:lambda`). -/
def deflationLambda {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) (k : ℕ) : ℝ :=
  (1 - Real.exp (t * inducedMatrixNorm ν ν A) *
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * ν Ω.center) /
    (1 + Real.exp (t * inducedMatrixNorm ν ν A) *
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * inducedMatrixNorm ν Ω.normDom Ω.gen)

/-- Definitional unfolding of `deflationLambda`. -/
theorem deflationLambda_def {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) (k : ℕ) :
    deflationLambda ν A t Ω k =
      (1 - Real.exp (t * inducedMatrixNorm ν ν A) *
          expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
          inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * ν Ω.center) /
        (1 + Real.exp (t * inducedMatrixNorm ν ν A) *
          expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
          inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * inducedMatrixNorm ν Ω.normDom Ω.gen) := by
  rfl

/-- For `0 ≤ t`, `deflationLambda ν A t Ω k ≤ 1`. -/
theorem deflationLambda_le_one {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n) (k : ℕ) :
    deflationLambda ν A t Ω k ≤ 1 := by
  rw [deflationLambda_def]
  have hθ := expRemainderTheta_nonneg (mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)) k
  have hE : 0 ≤ Real.exp (t * inducedMatrixNorm ν ν A) *
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hθ) (inducedMatrixNorm_nonneg _ _ _)
  have hc := apply_nonneg ν Ω.center
  have hG := inducedMatrixNorm_nonneg ν Ω.normDom Ω.gen
  have hden : 0 < 1 + Real.exp (t * inducedMatrixNorm ν ν A) *
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * inducedMatrixNorm ν Ω.normDom Ω.gen := by
    have := mul_nonneg hE hG; linarith
  exact (div_le_one hden).mpr (by nlinarith)

/-- As $k \to \infty$, `deflationLambda ν A t Ω k` converges to `1`. -/
theorem tendsto_deflationLambda_atTop {n : Type*} [Fintype n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) :
    Tendsto (fun k : ℕ ↦ deflationLambda ν A t Ω k) atTop (𝓝 1) := by
  have hθ := tendsto_expRemainderTheta_atTop (t * inducedMatrixNorm ν ν A)
  have hnum : Tendsto (fun k : ℕ ↦ 1 - Real.exp (t * inducedMatrixNorm ν ν A) *
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * ν Ω.center) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (((tendsto_const_nhds.mul hθ).mul_const _).mul_const _)
  have hden : Tendsto (fun k : ℕ ↦ 1 + Real.exp (t * inducedMatrixNorm ν ν A) *
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * inducedMatrixNorm ν Ω.normDom Ω.gen)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (((tendsto_const_nhds.mul hθ).mul_const _).mul_const _)
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun k ↦ (deflationLambda_def ν A t Ω k).symm

private lemma deflationLambda_rewrite_inv {n : Type*} [Fintype n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t)
    (Ω : AffineUnitBall n) (k : ℕ) (hlam : 0 ≤ deflationLambda ν A t Ω k) :
    let E := Real.exp (t * inducedMatrixNorm ν ν A) * inducedMatrixNorm Ω.normDom ν Ω.gen.pinv
    let θ := expRemainderTheta (t * inducedMatrixNorm ν ν A) k
    0 < E ∧ θ * ν Ω.center ≤ E⁻¹ ∧
      deflationLambda ν A t Ω k =
        (E⁻¹ - θ * ν Ω.center) / (E⁻¹ + θ * inducedMatrixNorm ν Ω.normDom Ω.gen) := by
  intro E θ
  have hpinv_pos :=
    (inv_inducedMatrixNorm_pinv_le_matrixLowerBound hν Ω.isDefinite_normDom Ω.fullRowRank).2.1
  have hE_pos : 0 < E := mul_pos (Real.exp_pos _) hpinv_pos
  have hθ_nn : 0 ≤ θ :=
    expRemainderTheta_nonneg (mul_nonneg ht (inducedMatrixNorm_nonneg ν ν A)) k
  have hden_lam : 0 < 1 + Real.exp (t * inducedMatrixNorm ν ν A) * θ *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * inducedMatrixNorm ν Ω.normDom Ω.gen := by
    have := mul_nonneg (mul_nonneg hE_pos.le hθ_nn) (inducedMatrixNorm_nonneg ν Ω.normDom Ω.gen)
    linarith
  have hnum_nn : 0 ≤ 1 - E * (θ * ν Ω.center) := by
    rw [deflationLambda_def] at hlam
    have hnum := (div_nonneg_iff.mp hlam).resolve_right (fun h ↦ by linarith [h.1]) |>.1
    have heq : Real.exp (t * inducedMatrixNorm ν ν A) * θ *
        inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * ν Ω.center = E * (θ * ν Ω.center) := by
      dsimp [E]; ring
    linarith
  have hyx : θ * ν Ω.center ≤ E⁻¹ := by
    rw [← one_div, le_div_iff₀ hE_pos]; linarith
  refine ⟨hE_pos, hyx, ?_⟩
  rw [deflationLambda_def]
  have hE_ne : E ≠ 0 := hE_pos.ne'
  calc (1 - Real.exp (t * inducedMatrixNorm ν ν A) * θ *
        inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * ν Ω.center) /
      (1 + Real.exp (t * inducedMatrixNorm ν ν A) * θ *
        inducedMatrixNorm Ω.normDom ν Ω.gen.pinv * inducedMatrixNorm ν Ω.normDom Ω.gen)
      = (1 - E * (θ * ν Ω.center)) /
        (1 + E * (θ * inducedMatrixNorm ν Ω.normDom Ω.gen)) := by dsimp [E]; ring_nf
    _ = _ := by field_simp [hE_ne]

private lemma inv_exp_mul_pinv_le_matrixLowerBound_exp {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ)
    (Ω : AffineUnitBall n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Real.exp (t * inducedMatrixNorm ν ν A) * inducedMatrixNorm Ω.normDom ν Ω.gen.pinv)⁻¹ ≤
      matrixLowerBound ν Ω.normDom (NormedSpace.exp (s • A) * Ω.gen) := by
  have hexp_rank : (NormedSpace.exp (s • A)).rank = Fintype.card n := by
    simpa using rank_mul_eq_of_isUnit_left (G := (1 : Matrix n n ℝ)) (Matrix.isUnit_exp (s • A))
  have h1 := inv_inducedMatrixNorm_pinv_le_matrixLowerBound hν hν hexp_rank
  have h2 := inv_inducedMatrixNorm_pinv_le_matrixLowerBound hν Ω.isDefinite_normDom Ω.fullRowRank
  have h3 := matrixLowerBound_mul_le_matrixLowerBound_mul (νn := ν) hν Ω.isDefinite_normDom
    hexp_rank Ω.fullRowRank
  have hexp_pinv : (NormedSpace.exp (s • A)).pinv = NormedSpace.exp (-(s • A)) := by
    rw [Matrix.IsUnit.pinv_eq_inv (Matrix.isUnit_exp (s • A)), Matrix.exp_neg]
  have hle_prod : inducedMatrixNorm ν ν (NormedSpace.exp (s • A)).pinv *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv ≤
      Real.exp (t * inducedMatrixNorm ν ν A) * inducedMatrixNorm Ω.normDom ν Ω.gen.pinv := by
    rw [hexp_pinv]
    have hexp_le : inducedMatrixNorm ν ν (NormedSpace.exp (-(s • A))) ≤
        Real.exp (t * inducedMatrixNorm ν ν A) :=
      (inducedMatrixNorm_exp_neg_le hν A hs).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (inducedMatrixNorm_nonneg ν ν A)))
    exact mul_le_mul_of_nonneg_right hexp_le (inducedMatrixNorm_nonneg _ _ _)
  calc (Real.exp (t * inducedMatrixNorm ν ν A) * inducedMatrixNorm Ω.normDom ν Ω.gen.pinv)⁻¹
      ≤ (inducedMatrixNorm ν ν (NormedSpace.exp (s • A)).pinv *
          inducedMatrixNorm Ω.normDom ν Ω.gen.pinv)⁻¹ :=
        inv_anti₀ (mul_pos h1.2.1 h2.2.1) hle_prod
    _ = (inducedMatrixNorm ν ν (NormedSpace.exp (s • A)).pinv)⁻¹ *
          (inducedMatrixNorm Ω.normDom ν Ω.gen.pinv)⁻¹ := mul_inv _ _
    _ ≤ matrixLowerBound ν ν (NormedSpace.exp (s • A)) * matrixLowerBound ν Ω.normDom Ω.gen :=
        mul_le_mul h1.1 h2.1 (inv_nonneg.mpr h2.2.1.le) (matrixLowerBound_nonneg _ _ _)
    _ ≤ matrixLowerBound ν Ω.normDom (NormedSpace.exp (s • A) * Ω.gen) := h3

/-- **Corollary 1 (`cor:UnderApproximatingRX`)**: for $\Omega = c + G\mathbf{B}_p \in
\mathbb{A}_n$, $t \ge 0$, and $k \in \mathbb{N}$ with $\lambda(t, \Omega, k) \ge 0$,
$\mathcal{L}(t, k)(c + \lambda(t, \Omega, k) G \mathbf{B}_p) \subseteq \mathcal{R}_h(t)$. -/
theorem taylorExp_image_subset_homogReachSet {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t)
    (Ω : AffineUnitBall n) (k : ℕ) (hlam : 0 ≤ deflationLambda ν A t Ω k) :
    (taylorExp A t k).mulVec ''
        (Ω.center +ᵥ ((deflationLambda ν A t Ω k • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)) ⊆
      homogReachSet A Ω.toSet t := by
  obtain ⟨hE_pos, hyx, hrewrite⟩ := deflationLambda_rewrite_inv hν A ht Ω k hlam
  have hE_inv_le := inv_exp_mul_pinv_le_matrixLowerBound_exp hν A Ω ht le_rfl
  have herr_sub : inducedMatrixNorm ν ν (taylorExp A t k - NormedSpace.exp (t • A)) ≤
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k := by
    rw [← neg_sub (NormedSpace.exp (t • A)), inducedMatrixNorm_neg]
    exact inducedMatrixNorm_exp_sub_taylorExp_le hν A ht k
  have herrC : ν ((taylorExp A t k - NormedSpace.exp (t • A)) *ᵥ Ω.center) ≤
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k * ν Ω.center :=
    (apply_mulVec_le_inducedMatrixNorm ν hν _ Ω.center).trans
      (mul_le_mul_of_nonneg_right herr_sub (apply_nonneg ν Ω.center))
  have herrG :
      inducedMatrixNorm ν Ω.normDom ((taylorExp A t k - NormedSpace.exp (t • A)) * Ω.gen) ≤
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k * inducedMatrixNorm ν Ω.normDom Ω.gen :=
    (inducedMatrixNorm_mul_le ν hν Ω.isDefinite_normDom _ Ω.gen).trans
      (mul_le_mul_of_nonneg_right herr_sub (inducedMatrixNorm_nonneg ν Ω.normDom Ω.gen))
  have hle_alpha : deflationLambda ν A t Ω k ≤
      alphaMax ν Ω.normDom Ω.center Ω.gen (NormedSpace.exp (t • A)) (taylorExp A t k) := by
    rw [hrewrite, alphaMax_def]
    exact div_sub_le_div_sub (inv_pos.mpr hE_pos) hE_inv_le (apply_nonneg ν _) herrC hyx
      (inducedMatrixNorm_nonneg _ _ _) herrG
  have hexp_rank : (NormedSpace.exp (t • A)).rank = Fintype.card n := by
    simpa using rank_mul_eq_of_isUnit_left (G := (1 : Matrix n n ℝ)) (Matrix.isUnit_exp (t • A))
  rw [homogReachSet_def]
  exact image_mulVec_subset_of_le_alphaMax hν Ω hexp_rank ⟨hlam, hle_alpha⟩

end DeflationAndHomog

/-! ### Set-valued integral under-approximation (Lemma 8 and Corollary 2) -/

section SetValuedIntegralApprox

/-- Maximal deflation factor $\gamma_m(\Omega, [a, b], P, \tilde{P})$ (`eq:gamma_m`) in
Lemma 8. -/
def gammaMax {n m p : Type*} [Fintype m] [Fintype p] (νn : Seminorm ℝ (n → ℝ))
    (νp : Seminorm ℝ (p → ℝ)) (c : m → ℝ) (G : Matrix m p ℝ) (a b : ℝ)
    (P Ptilde : ℝ → Matrix n m ℝ) : ℝ :=
  (sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b) -
      sSup ((fun s ↦ νn ((Ptilde s - P s) *ᵥ c)) '' Set.Icc a b)) /
    (sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b) +
      sSup ((fun s ↦ inducedMatrixNorm νn νp ((Ptilde s - P s) * G)) '' Set.Icc a b))

/-- Definitional unfolding of `gammaMax`. -/
theorem gammaMax_def {n m p : Type*} [Fintype m] [Fintype p] (νn : Seminorm ℝ (n → ℝ))
    (νp : Seminorm ℝ (p → ℝ)) (c : m → ℝ) (G : Matrix m p ℝ) (a b : ℝ)
    (P Ptilde : ℝ → Matrix n m ℝ) :
    gammaMax νn νp c G a b P Ptilde =
      (sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b) -
          sSup ((fun s ↦ νn ((Ptilde s - P s) *ᵥ c)) '' Set.Icc a b)) /
        (sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b) +
          sSup ((fun s ↦ inducedMatrixNorm νn νp ((Ptilde s - P s) * G)) '' Set.Icc a b)) := by
  rfl

private lemma continuousOn_matrix_mul_const {n m p : Type*} [Fintype m]
    {P : ℝ → Matrix n m ℝ} {I : Set ℝ} (hP : ContinuousOn P I) (G : Matrix m p ℝ) :
    ContinuousOn (fun s ↦ P s * G) I :=
  (continuous_id.matrix_mul continuous_const).comp_continuousOn hP

private lemma continuousOn_matrix_mulVec_const {n m : Type*} [Fintype m]
    {P : ℝ → Matrix n m ℝ} {I : Set ℝ} (hP : ContinuousOn P I) (c : m → ℝ) :
    ContinuousOn (fun s ↦ P s *ᵥ c) I :=
  (continuous_id.matrix_mulVec continuous_const).comp_continuousOn hP

/-- Positivity of $\inf_{s \in [a, b]} \|P(s) G\|_l$ for continuous full-row-rank $P$ on
$[a, b]$ and full-row-rank $G$. -/
theorem inf_matrixLowerBound_pos_of_continuousOn {n m p : Type*} [Fintype n] [Nonempty n]
    [Fintype m] [Fintype p] {νn : Seminorm ℝ (n → ℝ)} {νp : Seminorm ℝ (p → ℝ)}
    (hνn : νn.IsDefinite) (hνp : νp.IsDefinite) {a b : ℝ} (hab : a ≤ b)
    {P : ℝ → Matrix n m ℝ} (hP : ContinuousOn P (Set.Icc a b))
    (hPrank : ∀ s ∈ Set.Icc a b, (P s).rank = Fintype.card n)
    {G : Matrix m p ℝ} (hG : G.rank = Fintype.card m) :
    0 < sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b) := by
  classical
  let M : ℝ → Matrix n p ℝ := fun s ↦ P s * G
  have hM_cont : ContinuousOn M (Set.Icc a b) := continuousOn_matrix_mul_const hP G
  have hM_rank : ∀ s ∈ Set.Icc a b, (M s).rank = Fintype.card n :=
    fun s hs ↦ full_row_rank_mul (hPrank s hs) hG
  let Q : ℝ → Matrix n n ℝ := fun s ↦ M s * (M s)ᴴ
  have hQ_cont : ContinuousOn Q (Set.Icc a b) :=
    (continuous_fst.matrix_mul continuous_snd.matrix_conjTranspose).comp_continuousOn
      (hM_cont.prodMk hM_cont)
  have hQ_unit : ∀ s ∈ Set.Icc a b, IsUnit (Q s) := fun s hs ↦
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card (M s)).mpr (hM_rank s hs)
  have hQinv_cont : ContinuousOn (fun s ↦ (Q s)⁻¹) (Set.Icc a b) := fun s hs ↦ by
    have hdet_ne : (Q s).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hQ_unit s hs)).ne_zero
    have hrinv : ContinuousAt Ring.inverse (Q s).det := by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne
    exact (continuousAt_matrix_inv (Q s) hrinv).comp_continuousWithinAt (hQ_cont s hs)
  have hpinv_cont : ContinuousOn (fun s ↦ (M s).pinv) (Set.Icc a b) := by
    have heq : Set.EqOn (fun s ↦ (M s).pinv) (fun s ↦ (M s)ᴴ * (Q s)⁻¹) (Set.Icc a b) :=
      fun s hs ↦ Matrix.pinv_eq_of_vecMul_injective
        ((Matrix.rank_eq_card_iff_vecMul_injective (M s)).mp (hM_rank s hs))
    exact ((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).comp_continuousOn
      (hM_cont.prodMk hQinv_cont)).congr heq
  have hnorm_cont : ContinuousOn (fun s ↦ inducedMatrixNorm νp νn (M s).pinv) (Set.Icc a b) :=
    (continuous_inducedMatrixNorm_local νp hνn).comp_continuousOn hpinv_cont
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hnorm_cont
  have hC_pos : 0 < inducedMatrixNorm νp νn (M s₀).pinv :=
    (inv_inducedMatrixNorm_pinv_le_matrixLowerBound hνn hνp (hM_rank s₀ hs₀)).2.1
  refine lt_of_lt_of_le (inv_pos.mpr hC_pos) (le_csInf ((Set.nonempty_Icc.mpr hab).image _) ?_)
  rintro _ ⟨s, hs, rfl⟩
  have h1 := (inv_inducedMatrixNorm_pinv_le_matrixLowerBound hνn hνp (hM_rank s hs)).1
  have h2 := (inv_inducedMatrixNorm_pinv_le_matrixLowerBound hνn hνp (hM_rank s hs)).2.1
  exact (inv_anti₀ h2 (hs₀_max hs)).trans h1

/-- `gammaMax` is at most `1` for continuous `P, Ptilde` on `[a, b]` (`a ≤ b`). -/
theorem gammaMax_le_one {n m p : Type*} [Finite n] [Fintype m] [Fintype p]
    (νn : Seminorm ℝ (n → ℝ)) {νp : Seminorm ℝ (p → ℝ)} (hνp : νp.IsDefinite) (c : m → ℝ)
    (G : Matrix m p ℝ) {a b : ℝ} (hab : a ≤ b) {P Ptilde : ℝ → Matrix n m ℝ}
    (hP : ContinuousOn P (Set.Icc a b)) (hPtilde : ContinuousOn Ptilde (Set.Icc a b)) :
    gammaMax νn νp c G a b P Ptilde ≤ 1 := by
  rw [gammaMax_def]
  have hlb : 0 ≤ sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b) := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨s, _, rfl⟩
    exact matrixLowerBound_nonneg νn νp _
  have hc_nn : 0 ≤ sSup ((fun s ↦ νn ((Ptilde s - P s) *ᵥ c)) '' Set.Icc a b) := by
    have hcont : ContinuousOn (fun s ↦ νn ((Ptilde s - P s) *ᵥ c)) (Set.Icc a b) :=
      (continuous_seminorm νn).comp_continuousOn
        (continuousOn_matrix_mulVec_const (hPtilde.sub hP) c)
    exact (apply_nonneg νn _).trans (le_csSup (isCompact_Icc.bddAbove_image hcont)
      ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  have hG_nn :
      0 ≤ sSup ((fun s ↦ inducedMatrixNorm νn νp ((Ptilde s - P s) * G)) '' Set.Icc a b) := by
    have hcont :
        ContinuousOn (fun s ↦ inducedMatrixNorm νn νp ((Ptilde s - P s) * G)) (Set.Icc a b) :=
      (continuous_inducedMatrixNorm_local νn hνp).comp_continuousOn
        (continuousOn_matrix_mul_const (hPtilde.sub hP) G)
    exact (inducedMatrixNorm_nonneg νn νp _).trans
      (le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  rcases eq_or_lt_of_le (add_nonneg hlb hG_nn) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (by linarith)

/-- `gammaMax` is nonnegative when the uniform center error does not exceed the uniform lower
bound. -/
theorem gammaMax_nonneg {n m p : Type*} [Finite n] [Fintype m] [Fintype p]
    (νn : Seminorm ℝ (n → ℝ)) {νp : Seminorm ℝ (p → ℝ)} (hνp : νp.IsDefinite) (c : m → ℝ)
    (G : Matrix m p ℝ) {a b : ℝ} (hab : a ≤ b) {P Ptilde : ℝ → Matrix n m ℝ}
    (hP : ContinuousOn P (Set.Icc a b)) (hPtilde : ContinuousOn Ptilde (Set.Icc a b))
    (hc : sSup ((fun s ↦ νn ((Ptilde s - P s) *ᵥ c)) '' Set.Icc a b) ≤
      sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b)) :
    0 ≤ gammaMax νn νp c G a b P Ptilde := by
  rw [gammaMax_def]
  have hlb : 0 ≤ sInf ((fun s ↦ matrixLowerBound νn νp (P s * G)) '' Set.Icc a b) := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨s, _, rfl⟩
    exact matrixLowerBound_nonneg νn νp _
  have hG_nn :
      0 ≤ sSup ((fun s ↦ inducedMatrixNorm νn νp ((Ptilde s - P s) * G)) '' Set.Icc a b) := by
    have hcont :
        ContinuousOn (fun s ↦ inducedMatrixNorm νn νp ((Ptilde s - P s) * G)) (Set.Icc a b) :=
      (continuous_inducedMatrixNorm_local νn hνp).comp_continuousOn
        (continuousOn_matrix_mul_const (hPtilde.sub hP) G)
    exact (inducedMatrixNorm_nonneg νn νp _).trans
      (le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  exact div_nonneg (sub_nonneg.mpr hc) (add_nonneg hlb hG_nn)

open scoped Matrix.Norms.Operator in
/-- **Lemma 8 (`lem:UnderApproximatingSetValuedIntegral`)**: for continuous $P, \tilde{P}$ on
$[a, b]$ with $P(s)$ full row rank for all $s \in [a, b]$, $\Omega = c + G\mathbf{B}_p \in
\mathbb{A}_m$, and $\alpha \in [0, \gamma_m(\Omega, [a, b], P, \tilde{P})]$ (which is nonempty
whenever $\sup_{[a,b]} \|(\tilde{P}(s) - P(s)) c\| \le \inf_{[a,b]} \|P(s) G\|_l$ by
`gammaMax_nonneg`), we have $(\int_a^b \tilde{P}(s)\,\mathrm{d}s)(c + \alpha G \mathbf{B}_p)
\subseteq \int_a^b P(s) \Omega\,\mathrm{d}s$. -/
theorem integral_image_subset_setValuedIntegral {n m : Type*} [Fintype n] [Nonempty n]
    [Fintype m] {νn : Seminorm ℝ (n → ℝ)} (hνn : νn.IsDefinite) (Ω : AffineUnitBall m)
    {a b : ℝ} (hab : a ≤ b) {P Ptilde : ℝ → Matrix n m ℝ}
    (hP : ContinuousOn P (Set.Icc a b)) (hPtilde : ContinuousOn Ptilde (Set.Icc a b))
    (hPrank : ∀ s ∈ Set.Icc a b, (P s).rank = Fintype.card n)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (gammaMax νn Ω.normDom Ω.center Ω.gen a b P Ptilde)) :
    (∫ s in a..b, Ptilde s).mulVec ''
        (Ω.center +ᵥ ((α • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)) ⊆
      setValuedIntegral P Ω.toSet a b := by
  classical
  let lbInf := sInf ((fun s ↦ matrixLowerBound νn Ω.normDom (P s * Ω.gen)) '' Set.Icc a b)
  let errCSup := sSup ((fun s ↦ νn ((Ptilde s - P s) *ᵥ Ω.center)) '' Set.Icc a b)
  let errGSup := sSup ((fun s ↦ inducedMatrixNorm νn Ω.normDom
    ((Ptilde s - P s) * Ω.gen)) '' Set.Icc a b)
  have hlb_pos : 0 < lbInf :=
    inf_matrixLowerBound_pos_of_continuousOn hνn Ω.isDefinite_normDom hab hP hPrank Ω.fullRowRank
  have hc_cont : ContinuousOn (fun s ↦ νn ((Ptilde s - P s) *ᵥ Ω.center)) (Set.Icc a b) :=
    (continuous_seminorm νn).comp_continuousOn
      (continuousOn_matrix_mulVec_const (hPtilde.sub hP) Ω.center)
  have hG_cont : ContinuousOn
      (fun s ↦ inducedMatrixNorm νn Ω.normDom ((Ptilde s - P s) * Ω.gen)) (Set.Icc a b) :=
    (continuous_inducedMatrixNorm_local νn Ω.isDefinite_normDom).comp_continuousOn
      (continuousOn_matrix_mul_const (hPtilde.sub hP) Ω.gen)
  have hc_bdd : BddAbove ((fun s ↦ νn ((Ptilde s - P s) *ᵥ Ω.center)) '' Set.Icc a b) :=
    isCompact_Icc.bddAbove_image hc_cont
  have hG_bdd : BddAbove ((fun s ↦ inducedMatrixNorm νn Ω.normDom
      ((Ptilde s - P s) * Ω.gen)) '' Set.Icc a b) :=
    isCompact_Icc.bddAbove_image hG_cont
  have hG_nn : 0 ≤ errGSup := (inducedMatrixNorm_nonneg νn Ω.normDom _).trans
    (le_csSup hG_bdd ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  have hα_err : errCSup + α * errGSup ≤ (1 - α) * lbInf := by
    have hmul := (le_div_iff₀ (add_pos_of_pos_of_nonneg hlb_pos hG_nn)).mp hα.2
    linarith
  have hα_le1 : α ≤ 1 := hα.2.trans (gammaMax_le_one νn Ω.isDefinite_normDom Ω.center Ω.gen
    hab hP hPtilde)
  rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  dsimp only; rw [vadd_eq_add]
  let v : m → ℝ := Ω.center + (α • Ω.gen) *ᵥ x
  let f : ℝ → n → ℝ := fun s ↦ Ptilde s *ᵥ v
  have hf_cont : ContinuousOn f (Set.Icc a b) := continuousOn_matrix_mulVec_const hPtilde v
  let L : Matrix n m ℝ →ₗ[ℝ] (n → ℝ) :=
    { toFun := (· *ᵥ v), map_add' := (Matrix.add_mulVec · · v),
      map_smul' := (Matrix.smul_mulVec · · v) }
  have hL_cont : Continuous L := continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_apply_apply i j).mul continuous_const
  let CL : Matrix n m ℝ →L[ℝ] (n → ℝ) := ⟨L, hL_cont⟩
  have hint_eq : (∫ s in a..b, Ptilde s) *ᵥ v = ∫ s in a..b, f s :=
    (CL.intervalIntegral_comp_comm (hPtilde.intervalIntegrable_of_Icc hab)).symm
  have hmem_point : ∀ s ∈ Set.Icc a b, ∃ u ∈ Ω.toSet, P s *ᵥ u = f s := fun s hs ↦ by
    have hlb_s_ge : lbInf ≤ matrixLowerBound νn Ω.normDom (P s * Ω.gen) :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact matrixLowerBound_nonneg _ _ _⟩ ⟨s, hs, rfl⟩
    refine exists_mem_toSet_mulVec_eq_of_err_le hνn Ω (hPrank s hs) hα.1 hα_le1 hx ?_
    calc νn ((Ptilde s - P s) *ᵥ Ω.center + α • (((Ptilde s - P s) * Ω.gen) *ᵥ x))
        ≤ νn ((Ptilde s - P s) *ᵥ Ω.center) +
            νn (α • (((Ptilde s - P s) * Ω.gen) *ᵥ x)) := map_add_le_add νn _ _
      _ = νn ((Ptilde s - P s) *ᵥ Ω.center) + α * νn (((Ptilde s - P s) * Ω.gen) *ᵥ x) := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg hα.1]
      _ ≤ errCSup + α * (inducedMatrixNorm νn Ω.normDom ((Ptilde s - P s) * Ω.gen) *
            Ω.normDom x) :=
          add_le_add (le_csSup hc_bdd ⟨s, hs, rfl⟩) (mul_le_mul_of_nonneg_left
            (apply_mulVec_le_inducedMatrixNorm νn Ω.isDefinite_normDom _ x) hα.1)
      _ ≤ errCSup + α * errGSup := add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (inducedMatrixNorm_nonneg _ _ _)
            (Seminorm.mem_closedBall_zero Ω.normDom |>.mp hx)).trans
            (le_csSup hG_bdd ⟨s, hs, rfl⟩)) hα.1)
      _ ≤ (1 - α) * lbInf := hα_err
      _ ≤ (1 - α) * matrixLowerBound νn Ω.normDom (P s * Ω.gen) :=
          mul_le_mul_of_nonneg_left hlb_s_ge (sub_nonneg.mpr hα_le1)
  let Φ : ℝ → Set (m → ℝ) := fun s ↦
    if s ∈ Set.Icc a b then {u ∈ Ω.toSet | P s *ᵥ u = f s} else Ω.toSet
  have hΦ_ne : ∀ s, (Φ s).Nonempty := fun s ↦ by
    dsimp only [Φ]; split_ifs with hs
    · obtain ⟨u, hu, hu_eq⟩ := hmem_point s hs; exact ⟨u, hu, hu_eq⟩
    · exact Ω.nonempty_toSet
  have hΦ_closed : ∀ s, IsClosed (Φ s) := fun s ↦ by
    dsimp only [Φ]; split_ifs with hs
    · exact Ω.isCompact_toSet.isClosed.inter
        (isClosed_singleton.preimage (continuous_const.matrix_mulVec continuous_id))
    · exact Ω.isCompact_toSet.isClosed
  have hΦ_meas : IsEffrosMeasurable Φ := by
    intro U hU
    obtain ⟨F, hF_closed, _, hF_union, _⟩ := hU.exists_iUnion_isClosed
    have hsplit : SetValuedMap.preimage Φ U =
        (Set.Icc a b ∩ SetValuedMap.preimage Φ U) ∪
          ((Set.Icc a b)ᶜ ∩ SetValuedMap.preimage Φ U) := by
      ext s; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · have heq : Set.Icc a b ∩ SetValuedMap.preimage Φ U =
          ⋃ j : ℕ, {s ∈ Set.Icc a b | ∃ u ∈ Ω.toSet ∩ F j, P s *ᵥ u = f s} := by
        ext s; simp only [Set.mem_inter_iff, SetValuedMap.mem_preimage_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hs, u, huΦ, huU⟩
          simp only [Φ, hs, ↓reduceIte, Set.mem_ofPred_eq] at huΦ
          rw [← hF_union, Set.mem_iUnion] at huU
          obtain ⟨j, hj⟩ := huU
          exact ⟨j, hs, u, ⟨huΦ.1, hj⟩, huΦ.2⟩
        · rintro ⟨j, hs, u, ⟨huΩ, hj⟩, hu_eq⟩
          refine ⟨hs, u, ?_, hF_union ▸ Set.mem_iUnion.mpr ⟨j, hj⟩⟩
          simp only [Φ, hs, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨huΩ, hu_eq⟩
      rw [heq]
      refine MeasurableSet.iUnion fun j ↦ ?_
      let K : Set (ℝ × (m → ℝ)) := Set.Icc a b ×ˢ (Ω.toSet ∩ F j)
      have hK_comp : IsCompact K :=
        isCompact_Icc.prod (Ω.isCompact_toSet.inter_right (hF_closed j))
      let g : ℝ × (m → ℝ) → n → ℝ := fun q ↦ P q.1 *ᵥ q.2 - f q.1
      have hP_fst : ContinuousOn (fun q : ℝ × (m → ℝ) ↦ P q.1) K :=
        hP.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
      have hf_fst : ContinuousOn (fun q : ℝ × (m → ℝ) ↦ f q.1) K :=
        hf_cont.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
      have hmul_cont : ContinuousOn (fun q : ℝ × (m → ℝ) ↦ P q.1 *ᵥ q.2) K := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum _ fun k _ ↦ ?_
        exact ((continuous_apply_apply i k).comp_continuousOn hP_fst).mul
          ((continuous_apply k).comp continuous_snd).continuousOn
      have hg_cont : ContinuousOn g K := hmul_cont.sub hf_fst
      let S : Set (ℝ × (m → ℝ)) := K ∩ g ⁻¹' {0}
      have hS_closed : IsClosed S :=
        hg_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_singleton
      have hS_comp : IsCompact S := hK_comp.of_isClosed_subset hS_closed Set.inter_subset_left
      have hproj : {s ∈ Set.Icc a b | ∃ u ∈ Ω.toSet ∩ F j, P s *ᵥ u = f s} = Prod.fst '' S := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_image, S, K, Set.mem_inter_iff,
          Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff, g, sub_eq_zero]
        refine ⟨fun ⟨hs, u, hu, heq⟩ ↦ ⟨(s, u), ⟨⟨hs, hu⟩, heq⟩, rfl⟩, ?_⟩
        rintro ⟨⟨s', u⟩, ⟨⟨hs, hu⟩, heq⟩, rfl⟩
        exact ⟨hs, u, hu, heq⟩
      rw [hproj]; exact (hS_comp.image continuous_fst).isClosed.measurableSet
    · by_cases hOU : (Ω.toSet ∩ U).Nonempty
      · have heq : (Set.Icc a b)ᶜ ∩ SetValuedMap.preimage Φ U = (Set.Icc a b)ᶜ := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_compl_iff, SetValuedMap.mem_preimage_iff,
            and_iff_left_iff_imp]
          intro hs; simp only [Φ, hs, ↓reduceIte]; exact hOU
        rw [heq]; exact measurableSet_Icc.compl
      · have heq : (Set.Icc a b)ᶜ ∩ SetValuedMap.preimage Φ U = ∅ := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_compl_iff, SetValuedMap.mem_preimage_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hs; simp only [Φ, hs, ↓reduceIte]; exact hOU
        rw [heq]; exact MeasurableSet.empty
  obtain ⟨w, hw_meas, hw_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΦ_ne hΦ_closed hΦ_meas
  have hw_Icc : ∀ s ∈ Set.Icc a b, w s ∈ Ω.toSet := fun s hs ↦ by
    have h := hw_mem s; simp only [Φ, hs, ↓reduceIte] at h; exact h.1
  have hw_eq : ∀ s ∈ Set.Icc a b, P s *ᵥ w s = f s := fun s hs ↦ by
    have h := hw_mem s; simp only [Φ, hs, ↓reduceIte, Set.mem_ofPred_eq] at h
    exact h.2
  have hw_int := intervalIntegrable_mulVec_of_continuousOn hab hP Ω.isBounded_toSet hw_meas hw_Icc
  rw [mem_setValuedIntegral_iff]
  refine ⟨w, hw_meas, hw_Icc, hw_int, ?_⟩
  exact hint_eq.trans (intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le hab] at hs; exact (hw_eq s hs).symm)

/-- **Corollary 2 (`cor:UnderApproximatingRU`)**: for $\Omega = c + G\mathbf{B}_p \in
\mathbb{A}_n$, $t \ge 0$, and $k \in \mathbb{N}$ with $\lambda(t, \Omega, k) \ge 0$,
$\mathcal{T}(t, k)(c + \lambda(t, \Omega, k) G \mathbf{B}_p) \subseteq
\int_0^t \exp(sA)\Omega\,\mathrm{d}s$. -/
theorem taylorExpIntegral_image_subset_setValuedIntegral {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ}
    (ht : 0 ≤ t) (Ω : AffineUnitBall n) (k : ℕ) (hlam : 0 ≤ deflationLambda ν A t Ω k) :
    (taylorExpIntegral A t k).mulVec ''
        (Ω.center +ᵥ ((deflationLambda ν A t Ω k • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)) ⊆
      setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) Ω.toSet 0 t := by
  let P : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp (s • A)
  let Ptilde : ℝ → Matrix n n ℝ := fun s ↦ taylorExp A s k
  let lbInf := sInf ((fun s ↦ matrixLowerBound ν Ω.normDom (P s * Ω.gen)) '' Set.Icc 0 t)
  let errCSup := sSup ((fun s ↦ ν ((Ptilde s - P s) *ᵥ Ω.center)) '' Set.Icc 0 t)
  let errGSup := sSup ((fun s ↦ inducedMatrixNorm ν Ω.normDom
    ((Ptilde s - P s) * Ω.gen)) '' Set.Icc 0 t)
  have hP_cont : ContinuousOn P (Set.Icc 0 t) := (continuous_exp_smul_matrix A).continuousOn
  have hPt_cont : ContinuousOn Ptilde (Set.Icc 0 t) := (continuous_taylorExp A k).continuousOn
  have hPrank : ∀ s ∈ Set.Icc 0 t, (P s).rank = Fintype.card n := fun s _ ↦ by
    simpa using rank_mul_eq_of_isUnit_left (G := (1 : Matrix n n ℝ)) (Matrix.isUnit_exp (s • A))
  obtain ⟨hE_pos, hyx, hrewrite⟩ := deflationLambda_rewrite_inv hν A ht Ω k hlam
  have hE_inv_le_lb : (Real.exp (t * inducedMatrixNorm ν ν A) *
      inducedMatrixNorm Ω.normDom ν Ω.gen.pinv)⁻¹ ≤ lbInf := by
    refine le_csInf ((Set.nonempty_Icc.mpr ht).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact inv_exp_mul_pinv_le_matrixLowerBound_exp hν A Ω hs.1 hs.2
  have hsub_le : ∀ s ∈ Set.Icc 0 t, inducedMatrixNorm ν ν (Ptilde s - P s) ≤
      expRemainderTheta (t * inducedMatrixNorm ν ν A) k :=
    fun s hs ↦ by
      rw [← neg_sub (P s), inducedMatrixNorm_neg]
      exact (inducedMatrixNorm_exp_sub_taylorExp_le hν A hs.1 k).trans
        (expRemainderTheta_le_of_le (mul_nonneg hs.1 (inducedMatrixNorm_nonneg ν ν A))
          (mul_le_mul_of_nonneg_right hs.2 (inducedMatrixNorm_nonneg ν ν A)) k)
  have herrC_bd : errCSup ≤ expRemainderTheta (t * inducedMatrixNorm ν ν A) k * ν Ω.center := by
    refine csSup_le ((Set.nonempty_Icc.mpr ht).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (apply_mulVec_le_inducedMatrixNorm ν hν _ Ω.center).trans
      (mul_le_mul_of_nonneg_right (hsub_le s hs) (apply_nonneg ν Ω.center))
  have herrG_bd : errGSup ≤ expRemainderTheta (t * inducedMatrixNorm ν ν A) k *
      inducedMatrixNorm ν Ω.normDom Ω.gen := by
    refine csSup_le ((Set.nonempty_Icc.mpr ht).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (inducedMatrixNorm_mul_le ν hν Ω.isDefinite_normDom _ Ω.gen).trans
      (mul_le_mul_of_nonneg_right (hsub_le s hs) (inducedMatrixNorm_nonneg ν Ω.normDom Ω.gen))
  have herrC_nn : 0 ≤ errCSup := by
    have hcont : ContinuousOn (fun s ↦ ν ((Ptilde s - P s) *ᵥ Ω.center)) (Set.Icc 0 t) :=
      (continuous_seminorm ν).comp_continuousOn
        (continuousOn_matrix_mulVec_const (hPt_cont.sub hP_cont) Ω.center)
    exact (apply_nonneg ν _).trans (le_csSup (isCompact_Icc.bddAbove_image hcont)
      ⟨0, Set.left_mem_Icc.mpr ht, rfl⟩)
  have herrG_nn : 0 ≤ errGSup := by
    have hcont : ContinuousOn
        (fun s ↦ inducedMatrixNorm ν Ω.normDom ((Ptilde s - P s) * Ω.gen)) (Set.Icc 0 t) :=
      (continuous_inducedMatrixNorm_local ν Ω.isDefinite_normDom).comp_continuousOn
        (continuousOn_matrix_mul_const (hPt_cont.sub hP_cont) Ω.gen)
    exact (inducedMatrixNorm_nonneg ν Ω.normDom _).trans
      (le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨0, Set.left_mem_Icc.mpr ht, rfl⟩)
  have hle_gamma : deflationLambda ν A t Ω k ≤
      gammaMax ν Ω.normDom Ω.center Ω.gen 0 t P Ptilde := by
    rw [hrewrite, gammaMax_def]
    exact div_sub_le_div_sub (inv_pos.mpr hE_pos) hE_inv_le_lb herrC_nn herrC_bd hyx
      herrG_nn herrG_bd
  rw [← integral_taylorExp_eq A t k]
  exact integral_image_subset_setValuedIntegral hν Ω ht hP_cont hPt_cont hPrank ⟨hlam, hle_gamma⟩

/-- Input-reachable-set version of Corollary 2 (`cor:UnderApproximatingRU`). -/
theorem taylorExpIntegral_image_subset_inputReachSet {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ}
    (ht : 0 ≤ t) (U : AffineUnitBall n) (k : ℕ) (hlam : 0 ≤ deflationLambda ν A t U k) :
    (taylorExpIntegral A t k).mulVec ''
        (U.center +ᵥ ((deflationLambda ν A t U k • U.gen).mulVec '' U.normDom.closedBall 0 1)) ⊆
      inputReachSet A U.toSet t := by
  rw [inputReachSet_def]
  exact taylorExpIntegral_image_subset_setValuedIntegral hν A ht U k hlam

end SetValuedIntegralApprox

/-! ### Taylor order selection (`kappa`, `eta`) and operators `H`, `I` -/

section Operators

/-- Minimum Taylor order $\kappa(t, \Omega, \epsilon)$ (`eq:Kappa`) ensuring $k \ge k_{\min}(t)$,
$k \ge 2$, and $\lambda(t, \Omega, k) > \epsilon$. -/
def taylorTermsKappa {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | kMin A t ≤ k ∧ 2 ≤ k ∧ ε < deflationLambda ν A t Ω k}

/-- Definitional unfolding of `taylorTermsKappa`. -/
theorem taylorTermsKappa_def {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) (ε : ℝ) :
    taylorTermsKappa ν A t Ω ε =
      sInf {k : ℕ | kMin A t ≤ k ∧ 2 ≤ k ∧ ε < deflationLambda ν A t Ω k} := by rfl

private lemma nonempty_taylorTermsKappa_set {n : Type*} [Fintype n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) {ε : ℝ}
    (hε : ε < 1) :
    {k : ℕ | kMin A t ≤ k ∧ 2 ≤ k ∧ ε < deflationLambda ν A t Ω k}.Nonempty := by
  have hev := (tendsto_deflationLambda_atTop ν A t Ω).eventually (lt_mem_nhds hε)
  exact ((eventually_ge_atTop (kMin A t)).and ((eventually_ge_atTop 2).and hev)).exists

/-- `kMin A t ≤ taylorTermsKappa ν A t Ω ε` for `ε < 1`. -/
theorem kMin_le_taylorTermsKappa {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε < 1) :
    kMin A t ≤ taylorTermsKappa ν A t Ω ε :=
  (Nat.sInf_mem (nonempty_taylorTermsKappa_set ν A t Ω hε)).1

/-- `2 ≤ taylorTermsKappa ν A t Ω ε` for `ε < 1`. -/
theorem two_le_taylorTermsKappa {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε < 1) :
    2 ≤ taylorTermsKappa ν A t Ω ε :=
  (Nat.sInf_mem (nonempty_taylorTermsKappa_set ν A t Ω hε)).2.1

/-- `ε < deflationLambda ν A t Ω (taylorTermsKappa ν A t Ω ε)` for `ε < 1`. -/
theorem lt_deflationLambda_taylorTermsKappa {n : Type*} [Fintype n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) {ε : ℝ}
    (hε : ε < 1) :
    ε < deflationLambda ν A t Ω (taylorTermsKappa ν A t Ω ε) :=
  (Nat.sInf_mem (nonempty_taylorTermsKappa_set ν A t Ω hε)).2.2

/-- Strict positivity of `deflationLambda` at `taylorTermsKappa` for `ε ∈ [0, 1)`. -/
theorem pos_deflationLambda_taylorTermsKappa {n : Type*} [Fintype n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) {ε : ℝ}
    (hε : ε ∈ Set.Ico 0 1) :
    0 < deflationLambda ν A t Ω (taylorTermsKappa ν A t Ω ε) :=
  lt_of_le_of_lt hε.1 (lt_deflationLambda_taylorTermsKappa ν A t Ω hε.2)

/-- Invertibility of $\mathcal{L}(t, \kappa(t, \Omega, \epsilon))$ for `0 ≤ t` and `ε < 1`. -/
theorem isUnit_taylorExp_kappa {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε < 1) :
    IsUnit (taylorExp A t (taylorTermsKappa ν A t Ω ε)) :=
  isUnit_taylorExp_of_kMin_le A ht (kMin_le_taylorTermsKappa ν A t Ω hε)

/-- Minimum Taylor order $\eta(\bar{t}, \Omega, \epsilon)$ (`eq:Eta`) ensuring $k > 0$,
$\lambda(\bar{t}, \Omega, k) > \epsilon$, and $\mathcal{T}(\bar{t}, k)$ invertible. -/
def taylorTermsEta {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ε < deflationLambda ν A t Ω k ∧ IsUnit (taylorExpIntegral A t k)}

/-- Definitional unfolding of `taylorTermsEta`. -/
theorem taylorTermsEta_def {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (t : ℝ) (Ω : AffineUnitBall n) (ε : ℝ) :
    taylorTermsEta ν A t Ω ε =
      sInf {k : ℕ | 0 < k ∧ ε < deflationLambda ν A t Ω k ∧
        IsUnit (taylorExpIntegral A t k)} := by rfl

open scoped Matrix.Norms.Operator in
private lemma nonempty_taylorTermsEta_set {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε < 1) :
    {k : ℕ | 0 < k ∧ ε < deflationLambda ν A t Ω k ∧
      IsUnit (taylorExpIntegral A t k)}.Nonempty := by
  let P : Matrix n n ℝ := ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)
  have hlim : Tendsto (fun k : ℕ ↦ ‖P - taylorExpIntegral A t k‖ * ‖P⁻¹‖) atTop (𝓝 0) := by
    convert ((tendsto_const_nhds (x := P).sub (tendsto_taylorExpIntegral A t)).norm.mul_const
      ‖P⁻¹‖) using 2
    simp [P]
  have hunit := ((mem_invertibleIntegralTimes_iff A t).mp ht).2
  have hev_unit : ∀ᶠ k in atTop, IsUnit (taylorExpIntegral A t k) :=
    (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun k hlt ↦
      isUnit_of_norm_sub_mul_lt_one hunit hlt
  have hev_lam := (tendsto_deflationLambda_atTop ν A t Ω).eventually (lt_mem_nhds hε)
  exact ((eventually_ge_atTop 1).and (hev_lam.and hev_unit)).exists

/-- `1 ≤ taylorTermsEta ν A t Ω ε` (equivalently `0 < taylorTermsEta`) for
`t ∈ invertibleIntegralTimes A` and `ε < 1`. -/
theorem one_le_taylorTermsEta {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε < 1) :
    1 ≤ taylorTermsEta ν A t Ω ε :=
  (Nat.sInf_mem (nonempty_taylorTermsEta_set ν A ht Ω hε)).1

/-- `ε < deflationLambda ν A t Ω (taylorTermsEta ν A t Ω ε)` for
`t ∈ invertibleIntegralTimes A` and `ε < 1`. -/
theorem lt_deflationLambda_taylorTermsEta {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε < 1) :
    ε < deflationLambda ν A t Ω (taylorTermsEta ν A t Ω ε) :=
  (Nat.sInf_mem (nonempty_taylorTermsEta_set ν A ht Ω hε)).2.1

/-- Strict positivity of `deflationLambda` at `taylorTermsEta` for
`t ∈ invertibleIntegralTimes A` and `ε ∈ [0, 1)`. -/
theorem pos_deflationLambda_taylorTermsEta {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    0 < deflationLambda ν A t Ω (taylorTermsEta ν A t Ω ε) :=
  lt_of_le_of_lt hε.1 (lt_deflationLambda_taylorTermsEta ν A ht Ω hε.2)

/-- Invertibility of $\mathcal{T}(t, \eta(t, \Omega, \epsilon))$ for
`t ∈ invertibleIntegralTimes A` and `ε < 1`. -/
theorem isUnit_taylorExpIntegral_eta {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε < 1) :
    IsUnit (taylorExpIntegral A t (taylorTermsEta ν A t Ω ε)) :=
  (Nat.sInf_mem (nonempty_taylorTermsEta_set ν A ht Ω hε)).2.2

private lemma affineBall_mulVec_toSet {n : Type*} [Fintype n] (Ω : AffineUnitBall n)
    (L : Matrix n n ℝ) (α : ℝ) :
    (L *ᵥ Ω.center) +ᵥ ((α • (L * Ω.gen)).mulVec '' Ω.normDom.closedBall 0 1) =
      L.mulVec '' (Ω.center +ᵥ ((α • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)) := by
  ext y
  simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨Ω.center + (α • Ω.gen) *ᵥ b, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
    rw [Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
  · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(α • (L * Ω.gen)) *ᵥ b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]

/-- Homogeneous under-approximation operator $\mathcal{H}(t, \Omega, \epsilon)$ (`eq:H`), mapping
$\mathbb{R}_+ \times \mathbb{A}_n \times [0, 1) \to \mathbb{A}_n$. -/
def homogUnderApprox {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n) {ε : ℝ}
    (hε : ε ∈ Set.Ico 0 1) : AffineUnitBall n where
  dim := Ω.dim
  nonempty_dim := Ω.nonempty_dim
  normDom := Ω.normDom
  isDefinite_normDom := Ω.isDefinite_normDom
  center := taylorExp A t (taylorTermsKappa ν A t Ω ε) *ᵥ Ω.center
  gen := deflationLambda ν A t Ω (taylorTermsKappa ν A t Ω ε) •
    (taylorExp A t (taylorTermsKappa ν A t Ω ε) * Ω.gen)
  fullRowRank := by
    rw [rank_smul_eq_of_ne_zero (pos_deflationLambda_taylorTermsKappa ν A t Ω hε).ne',
      rank_mul_eq_of_isUnit_left (isUnit_taylorExp_kappa ν A ht Ω hε.2), Ω.fullRowRank]

/-- Dimension preservation of `homogUnderApprox`. -/
@[simp] theorem homogUnderApprox_dim {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    (homogUnderApprox ν A ht Ω hε).dim = Ω.dim := by rfl

/-- Domain norm preservation of `homogUnderApprox`. -/
theorem homogUnderApprox_normDom {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    HEq (homogUnderApprox ν A ht Ω hε).normDom Ω.normDom := by rfl

/-- Center formula for `homogUnderApprox`. -/
@[simp] theorem homogUnderApprox_center {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    (homogUnderApprox ν A ht Ω hε).center =
      taylorExp A t (taylorTermsKappa ν A t Ω ε) *ᵥ Ω.center := by rfl

/-- Generator matrix formula for `homogUnderApprox`. -/
theorem homogUnderApprox_gen {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    HEq (homogUnderApprox ν A ht Ω hε).gen
      (deflationLambda ν A t Ω (taylorTermsKappa ν A t Ω ε) •
        (taylorExp A t (taylorTermsKappa ν A t Ω ε) * Ω.gen)) := by rfl

/-- Set identity (`eq:H`) for `homogUnderApprox`. -/
theorem homogUnderApprox_toSet {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    (homogUnderApprox ν A ht Ω hε).toSet =
      (taylorExp A t (taylorTermsKappa ν A t Ω ε)).mulVec ''
        (Ω.center +ᵥ ((deflationLambda ν A t Ω (taylorTermsKappa ν A t Ω ε) • Ω.gen).mulVec ''
          Ω.normDom.closedBall 0 1)) := by
  dsimp only [homogUnderApprox]; rw [AffineUnitBall.toSet_def]
  exact affineBall_mulVec_toSet Ω _ _

/-- Under-approximation property $\mathcal{H}(t, \Omega, \epsilon) \subseteq \exp(tA)\Omega$. -/
theorem homogUnderApprox_subset {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    (homogUnderApprox ν A ht Ω hε).toSet ⊆ (NormedSpace.exp (t • A)).mulVec '' Ω.toSet := by
  rw [homogUnderApprox_toSet, ← homogReachSet_def]
  exact taylorExp_image_subset_homogReachSet hν A ht Ω _
    (pos_deflationLambda_taylorTermsKappa ν A t Ω hε).le

/-- Input under-approximation operator $\mathcal{I}(\bar{t}, \Omega, \epsilon)$ (`eq:I`), mapping
$\mathbb{I} \times \mathbb{A}_n \times [0, 1) \to \mathbb{A}_n$. -/
def inputUnderApprox {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) : AffineUnitBall n where
  dim := Ω.dim
  nonempty_dim := Ω.nonempty_dim
  normDom := Ω.normDom
  isDefinite_normDom := Ω.isDefinite_normDom
  center := taylorExpIntegral A t (taylorTermsEta ν A t Ω ε) *ᵥ Ω.center
  gen := deflationLambda ν A t Ω (taylorTermsEta ν A t Ω ε) •
    (taylorExpIntegral A t (taylorTermsEta ν A t Ω ε) * Ω.gen)
  fullRowRank := by
    rw [rank_smul_eq_of_ne_zero (pos_deflationLambda_taylorTermsEta ν A ht Ω hε).ne',
      rank_mul_eq_of_isUnit_left (isUnit_taylorExpIntegral_eta ν A ht Ω hε.2), Ω.fullRowRank]

/-- Dimension preservation of `inputUnderApprox`. -/
@[simp] theorem inputUnderApprox_dim {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    (inputUnderApprox ν A ht Ω hε).dim = Ω.dim := by rfl

/-- Domain norm preservation of `inputUnderApprox`. -/
theorem inputUnderApprox_normDom {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    HEq (inputUnderApprox ν A ht Ω hε).normDom Ω.normDom := by rfl

/-- Center formula for `inputUnderApprox`. -/
@[simp] theorem inputUnderApprox_center {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    (inputUnderApprox ν A ht Ω hε).center =
      taylorExpIntegral A t (taylorTermsEta ν A t Ω ε) *ᵥ Ω.center := by rfl

/-- Generator matrix formula for `inputUnderApprox`. -/
theorem inputUnderApprox_gen {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    HEq (inputUnderApprox ν A ht Ω hε).gen
      (deflationLambda ν A t Ω (taylorTermsEta ν A t Ω ε) •
        (taylorExpIntegral A t (taylorTermsEta ν A t Ω ε) * Ω.gen)) := by rfl

/-- Set identity (`eq:I`) for `inputUnderApprox`. -/
theorem inputUnderApprox_toSet {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) {t : ℝ} (ht : t ∈ invertibleIntegralTimes A)
    (Ω : AffineUnitBall n) {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    (inputUnderApprox ν A ht Ω hε).toSet =
      (taylorExpIntegral A t (taylorTermsEta ν A t Ω ε)).mulVec ''
        (Ω.center +ᵥ ((deflationLambda ν A t Ω (taylorTermsEta ν A t Ω ε) • Ω.gen).mulVec ''
          Ω.normDom.closedBall 0 1)) := by
  dsimp only [inputUnderApprox]; rw [AffineUnitBall.toSet_def]
  exact affineBall_mulVec_toSet Ω _ _

/-- Under-approximation property $\mathcal{I}(t, \Omega, \epsilon) \subseteq
\mathcal{R}_u(t)$ (with input set $\Omega$). -/
theorem inputUnderApprox_subset {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) {t : ℝ}
    (ht : t ∈ invertibleIntegralTimes A) (Ω : AffineUnitBall n) {ε : ℝ}
    (hε : ε ∈ Set.Ico 0 1) :
    (inputUnderApprox ν A ht Ω hε).toSet ⊆ inputReachSet A Ω.toSet t := by
  rw [inputUnderApprox_toSet]
  exact taylorExpIntegral_image_subset_inputReachSet hν A
    ((mem_invertibleIntegralTimes_iff A t).mp ht).1 Ω _
    (pos_deflationLambda_taylorTermsEta ν A ht Ω hε).le

end Operators

/-! ### Recursive under-approximation method (Theorem 1 and Remark 2) -/

section ProposedMethod

/-- Recursive sequence $\mathcal{S}_i^N \in \mathbb{A}_n$ (`eq:MathcalS`). -/
def approxSeqS {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (X₀ : AffineUnitBall n) {τ : ℝ} (hτ : 0 ≤ τ) {εh : ℝ}
    (hεh : εh ∈ Set.Ico 0 1) : ℕ → AffineUnitBall n
  | 0 => X₀
  | i + 1 => homogUnderApprox ν A hτ (approxSeqS ν A X₀ hτ hεh i) hεh

/-- Base case `approxSeqS ν A X₀ hτ hεh 0 = X₀`. -/
@[simp] theorem approxSeqS_zero {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (X₀ : AffineUnitBall n) {τ : ℝ} (hτ : 0 ≤ τ) {εh : ℝ}
    (hεh : εh ∈ Set.Ico 0 1) :
    approxSeqS ν A X₀ hτ hεh 0 = X₀ := by rfl

/-- Step case `approxSeqS ν A X₀ hτ hεh (i + 1) = homogUnderApprox ...`. -/
@[simp] theorem approxSeqS_succ {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (X₀ : AffineUnitBall n) {τ : ℝ} (hτ : 0 ≤ τ) {εh : ℝ}
    (hεh : εh ∈ Set.Ico 0 1) (i : ℕ) :
    approxSeqS ν A X₀ hτ hεh (i + 1) =
      homogUnderApprox ν A hτ (approxSeqS ν A X₀ hτ hεh i) hεh := by rfl

/-- Recursive sequence $\mathcal{V}_i^N \in \mathbb{A}_n$ (`eq:MathcalV`). -/
def approxSeqV {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) : ℕ → AffineUnitBall n
  | 0 => inputUnderApprox ν A hτ U hεu
  | i + 1 => homogUnderApprox ν A ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1
      (approxSeqV ν A U hτ hεh hεu i) hεh

/-- Base case `approxSeqV ... 0 = inputUnderApprox ν A hτ U hεu`. -/
@[simp] theorem approxSeqV_zero {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) :
    approxSeqV ν A U hτ hεh hεu 0 = inputUnderApprox ν A hτ U hεu := by rfl

/-- Step case `approxSeqV ... (i + 1) = homogUnderApprox ...`. -/
@[simp] theorem approxSeqV_succ {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    approxSeqV ν A U hτ hεh hεu (i + 1) =
      homogUnderApprox ν A ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1
        (approxSeqV ν A U hτ hεh hεu i) hεh := by rfl

/-- Recursive sequence $\mathcal{W}_i^N$ (`eq:MathcalW`). -/
def approxSeqW {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) : ℕ → Set (n → ℝ)
  | 0 => {0}
  | i + 1 => approxSeqW ν A U hτ hεh hεu i + (approxSeqV ν A U hτ hεh hεu i).toSet

/-- Base case `approxSeqW ... 0 = {0}`. -/
@[simp] theorem approxSeqW_zero {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) :
    approxSeqW ν A U hτ hεh hεu 0 = {0} := by rfl

/-- Step case `approxSeqW ... (i + 1) = approxSeqW ... i + (approxSeqV ... i).toSet`. -/
@[simp] theorem approxSeqW_succ {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    approxSeqW ν A U hτ hεh hεu (i + 1) =
      approxSeqW ν A U hτ hεh hεu i + (approxSeqV ν A U hτ hεh hεu i).toSet := by rfl

/-- Under-approximation sequence $\Lambda_i^N = \mathcal{S}_i^N + \mathcal{W}_i^N$
(`eq:LambdaUA`). -/
def approxSeqLambda {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) : Set (n → ℝ) :=
  (approxSeqS ν A X₀ ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 hεh i).toSet +
    approxSeqW ν A U hτ hεh hεu i

/-- Definitional unfolding of `approxSeqLambda`. -/
theorem approxSeqLambda_def {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    approxSeqLambda ν A X₀ U hτ hεh hεu i =
      (approxSeqS ν A X₀ ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 hεh i).toSet +
        approxSeqW ν A U hτ hεh hεu i := by rfl

/-- Nonemptiness of `approxSeqW`. -/
theorem approxSeqW_nonempty {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    (approxSeqW ν A U hτ hεh hεu i).Nonempty := by
  induction i with
  | zero => exact Set.singleton_nonempty 0
  | succ i ih => exact ih.add (approxSeqV ν A U hτ hεh hεu i).nonempty_toSet

/-- Boundedness of `approxSeqW`. -/
theorem approxSeqW_isBounded {n : Type*} [Fintype n] [DecidableEq n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    Bornology.IsBounded (approxSeqW ν A U hτ hεh hεu i) := by
  induction i with
  | zero => exact Bornology.isBounded_singleton
  | succ i ih => exact ih.add (approxSeqV ν A U hτ hεh hεu i).isBounded_toSet

/-- Nonemptiness of `approxSeqLambda`. -/
theorem approxSeqLambda_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n) {τ : ℝ}
    (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    (approxSeqLambda ν A X₀ U hτ hεh hεu i).Nonempty :=
  (approxSeqS ν A X₀ ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 hεh i).nonempty_toSet.add
    (approxSeqW_nonempty ν A U hτ hεh hεu i)

/-- Boundedness of `approxSeqLambda`. -/
theorem approxSeqLambda_isBounded {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n) {τ : ℝ}
    (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    Bornology.IsBounded (approxSeqLambda ν A X₀ U hτ hεh hεu i) :=
  (approxSeqS ν A X₀ ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 hεh i).isBounded_toSet.add
    (approxSeqW_isBounded ν A U hτ hεh hεu i)

/-- $\mathcal{S}_i^N \subseteq S_i^N$. -/
theorem approxSeqS_subset_exactSeqS {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (X₀ : AffineUnitBall n)
    {τ : ℝ} (hτ : 0 ≤ τ) {εh : ℝ} (hεh : εh ∈ Set.Ico 0 1) (i : ℕ) :
    (approxSeqS ν A X₀ hτ hεh i).toSet ⊆ exactSeqS A X₀.toSet τ i := by
  induction i with
  | zero => rw [approxSeqS_zero, exactSeqS_zero]
  | succ i ih =>
    rw [approxSeqS_succ, exactSeqS_succ]
    exact (homogUnderApprox_subset hν A hτ _ hεh).trans (Set.image_mono ih)

/-- $\mathcal{V}_i^N \subseteq V_i^N$. -/
theorem approxSeqV_subset_exactSeqV {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (U : AffineUnitBall n)
    {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    (approxSeqV ν A U hτ hεh hεu i).toSet ⊆ exactSeqV A U.toSet τ i := by
  induction i with
  | zero =>
    rw [approxSeqV_zero, exactSeqV_zero]
    exact inputUnderApprox_subset hν A hτ U hεu
  | succ i ih =>
    rw [approxSeqV_succ, exactSeqV_succ]
    exact (homogUnderApprox_subset hν A ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 _
      hεh).trans (Set.image_mono ih)

/-- $\mathcal{W}_i^N \subseteq W_i^N$. -/
theorem approxSeqW_subset_exactSeqW {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (U : AffineUnitBall n)
    {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    approxSeqW ν A U hτ hεh hεu i ⊆ exactSeqW A U.toSet τ i := by
  induction i with
  | zero => rw [approxSeqW_zero, exactSeqW_zero]
  | succ i ih =>
    rw [approxSeqW_succ, exactSeqW_succ]
    exact Set.add_subset_add ih (approxSeqV_subset_exactSeqV hν A U hτ hεh hεu i)

/-- $\Lambda_i^N \subseteq \Gamma_i^N$. -/
theorem approxSeqLambda_subset_exactSeqGamma {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n)
    {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    approxSeqLambda ν A X₀ U hτ hεh hεu i ⊆ exactSeqGamma A X₀.toSet U.toSet τ i := by
  rw [approxSeqLambda_def, exactSeqGamma_def]
  exact Set.add_subset_add
    (approxSeqS_subset_exactSeqS hν A X₀ ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 hεh i)
    (approxSeqW_subset_exactSeqW hν A U hτ hεh hεu i)

/-- **Theorem 1 (`thm:ProposedMethod`)**: under `0 < N`, `0 ≤ T`, `τ = T / N`,
$\tau \in \mathbb{I}$, and $\epsilon_h, \epsilon_u \in [0, 1)$, the sequences
`approxSeqS/V/W/Lambda` under-approximate the exact sequences and reachable sets at every step
`i ≤ N`, and $\bigcup_{i=0}^N \Lambda_i^N \subseteq \mathcal{R}([0, T])$. -/
theorem proposedMethod_underApprox {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N) (hτ : T / N ∈ invertibleIntegralTimes A)
    {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) :
    (∀ i ≤ N,
      (approxSeqS ν A X₀ ((mem_invertibleIntegralTimes_iff A (T / N)).mp hτ).1 hεh i).toSet ⊆
        exactSeqS A X₀.toSet (T / N) i ∧
      exactSeqS A X₀.toSet (T / N) i = homogReachSet A X₀.toSet (i * (T / N)) ∧
      (approxSeqV ν A U hτ hεh hεu i).toSet ⊆ exactSeqV A U.toSet (T / N) i ∧
      approxSeqW ν A U hτ hεh hεu i ⊆ exactSeqW A U.toSet (T / N) i ∧
      exactSeqW A U.toSet (T / N) i = inputReachSet A U.toSet (i * (T / N)) ∧
      approxSeqLambda ν A X₀ U hτ hεh hεu i ⊆ exactSeqGamma A X₀.toSet U.toSet (T / N) i ∧
      exactSeqGamma A X₀.toSet U.toSet (T / N) i =
        reachSet A X₀.toSet U.toSet (i * (T / N))) ∧
    (⋃ i ≤ N, approxSeqLambda ν A X₀ U hτ hεh hεu i) ⊆
      reachTube A X₀.toSet U.toSet (Set.Icc 0 T) := by
  have hτ0 := ((mem_invertibleIntegralTimes_iff A (T / N)).mp hτ).1
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact ⟨approxSeqS_subset_exactSeqS hν A X₀ hτ0 hεh i,
      exactSeqS_eq A X₀.toSet (T / N) i,
      approxSeqV_subset_exactSeqV hν A U hτ hεh hεu i,
      approxSeqW_subset_exactSeqW hν A U hτ hεh hεu i,
      exactSeqW_eq A U.nonempty_toSet U.isBounded_toSet hτ0 i,
      approxSeqLambda_subset_exactSeqGamma hν A X₀ U hτ hεh hεu i,
      exactSeqGamma_eq A X₀.toSet U.nonempty_toSet U.isBounded_toSet hτ0 i⟩
  · refine Set.Subset.trans ?_
      (iUnion_exactSeqGamma_subset_reachTube A X₀.toSet U.nonempty_toSet U.isBounded_toSet hT hN)
    refine Set.iUnion₂_subset fun i hi ↦ ?_
    exact (approxSeqLambda_subset_exactSeqGamma hν A X₀ U hτ hεh hεu i).trans
      (Set.subset_iUnion₂_of_subset i hi Set.Subset.rfl)

/-- **Remark 2 (`rem:Assumptions`, case $X_0 = \{0\}$)**: when $X_0 = \{0\}$,
$\mathcal{W}_i^N \subseteq \mathcal{R}(i \tau)$ for all $i$. -/
theorem approxSeqW_subset_reachSet_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (U : AffineUnitBall n)
    {τ : ℝ} (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    approxSeqW ν A U hτ hεh hεu i ⊆ reachSet A ({0} : Set (n → ℝ)) U.toSet (i * τ) := by
  have hreach : reachSet A ({0} : Set (n → ℝ)) U.toSet (i * τ) =
      inputReachSet A U.toSet (i * τ) := by
    rw [reachSet_def, homogReachSet_def, Set.image_singleton, Matrix.mulVec_zero]
    ext y; simp
  rw [hreach, ← exactSeqW_eq A U.nonempty_toSet U.isBounded_toSet
    ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 i]
  exact approxSeqW_subset_exactSeqW hν A U hτ hεh hεu i

/-- **Remark 2 (`rem:Assumptions`, case $U = \{0\}$)**: when $U = \{0\}$,
$\mathcal{S}_i^N \subseteq \mathcal{R}(i \tau)$ for all $i$. -/
theorem approxSeqS_subset_reachSet_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (X₀ : AffineUnitBall n)
    {τ : ℝ} (hτ : 0 ≤ τ) {εh : ℝ} (hεh : εh ∈ Set.Ico 0 1) (i : ℕ) :
    (approxSeqS ν A X₀ hτ hεh i).toSet ⊆
      reachSet A X₀.toSet ({0} : Set (n → ℝ)) (i * τ) := by
  have hreach : reachSet A X₀.toSet ({0} : Set (n → ℝ)) (i * τ) =
      homogReachSet A X₀.toSet (i * τ) := by
    have h0 : inputReachSet A ({0} : Set (n → ℝ)) (i * τ) = {0} := by
      rw [inputReachSet_def]
      ext y; simp only [mem_setValuedIntegral_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, _, hw0, _, rfl⟩
        have hint0 : (∫ s in (0 : ℝ)..(i * τ), NormedSpace.exp (s • A) *ᵥ w s) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_,
            intervalIntegral.integral_zero]
          rw [Set.uIcc_of_le (mul_nonneg (Nat.cast_nonneg i) hτ)] at hs
          rw [hw0 s hs, Matrix.mulVec_zero]
        exact hint0
      · rintro rfl
        exact ⟨fun _ ↦ 0, measurable_const, fun _ _ ↦ rfl, by simp [intervalIntegrable_const],
          by simp⟩
    rw [reachSet_def, h0]
    ext y; simp
  rw [hreach, ← exactSeqS_eq A X₀.toSet τ i]
  exact approxSeqS_subset_exactSeqS hν A X₀ hτ hεh i

end ProposedMethod

/-! ### Section V: Zonotopic implementation and generator counts -/

section ZonotopicImplementation

private lemma affineUnitBall_toSet_eq_zonotopeSet_of_heq {n : Type*} [Fintype n]
    (Ω : AffineUnitBall n) {p : ℕ} (hp : Ω.dim = p)
    (hnorm : HEq Ω.normDom (normSeminorm ℝ (Fin p → ℝ))) :
    ∃ (c : n → ℝ) (G : Matrix n (Fin p) ℝ), Ω.toSet = zonotopeSet c G := by
  rcases Ω with ⟨dim, _, normDom, _, center, gen, _⟩
  dsimp only at hp hnorm; subst hp; cases hnorm
  exact ⟨center, gen, by rw [AffineUnitBall.toSet_def, zonotopeSet_def, linftyBall_def]⟩

/-- `approxSeqS` preserves `.dim` and `.normDom` across iterations. -/
theorem approxSeqS_dim_and_normDom {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (X₀ : AffineUnitBall n) {τ : ℝ} (hτ : 0 ≤ τ)
    {εh : ℝ} (hεh : εh ∈ Set.Ico 0 1) (i : ℕ) :
    (approxSeqS ν A X₀ hτ hεh i).dim = X₀.dim ∧
      HEq (approxSeqS ν A X₀ hτ hεh i).normDom X₀.normDom := by
  induction i with
  | zero => rw [approxSeqS_zero]; exact ⟨rfl, HEq.rfl⟩
  | succ i ih => rw [approxSeqS_succ]; dsimp only [homogUnderApprox]; exact ih

/-- `approxSeqV` preserves `.dim` and `.normDom` across iterations. -/
theorem approxSeqV_dim_and_normDom {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (U : AffineUnitBall n) {τ : ℝ}
    (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    (approxSeqV ν A U hτ hεh hεu i).dim = U.dim ∧
      HEq (approxSeqV ν A U hτ hεh hεu i).normDom U.normDom := by
  induction i with
  | zero => rw [approxSeqV_zero]; dsimp only [inputUnderApprox]; exact ⟨rfl, HEq.rfl⟩
  | succ i ih => rw [approxSeqV_succ]; dsimp only [homogUnderApprox]; exact ih

/-- When `X₀.normDom = normSeminorm ℝ _`, each `(approxSeqS ... i).toSet` is a zonotope with
`X₀.dim` generators. -/
theorem exists_zonotopeSet_approxSeqS {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (X₀ : AffineUnitBall n)
    (hX₀ : X₀.normDom = normSeminorm ℝ (Fin X₀.dim → ℝ)) {τ : ℝ} (hτ : 0 ≤ τ) {εh : ℝ}
    (hεh : εh ∈ Set.Ico 0 1) (i : ℕ) :
    ∃ (c : n → ℝ) (G : Matrix n (Fin X₀.dim) ℝ),
      (approxSeqS ν A X₀ hτ hεh i).toSet = zonotopeSet c G := by
  obtain ⟨hdim, hnorm⟩ := approxSeqS_dim_and_normDom ν A X₀ hτ hεh i
  exact affineUnitBall_toSet_eq_zonotopeSet_of_heq (approxSeqS ν A X₀ hτ hεh i) hdim
    (hnorm.trans (heq_of_eq hX₀))

/-- When `U.normDom = normSeminorm ℝ _`, each `(approxSeqV ... i).toSet` is a zonotope with
`U.dim` generators. -/
theorem exists_zonotopeSet_approxSeqV {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (U : AffineUnitBall n)
    (hU : U.normDom = normSeminorm ℝ (Fin U.dim → ℝ)) {τ : ℝ}
    (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    ∃ (c : n → ℝ) (G : Matrix n (Fin U.dim) ℝ),
      (approxSeqV ν A U hτ hεh hεu i).toSet = zonotopeSet c G := by
  obtain ⟨hdim, hnorm⟩ := approxSeqV_dim_and_normDom ν A U hτ hεh hεu i
  exact affineUnitBall_toSet_eq_zonotopeSet_of_heq (approxSeqV ν A U hτ hεh hεu i) hdim
    (hnorm.trans (heq_of_eq hU))

private lemma zonotopeSet_cast_dim {n : Type*} {p q : ℕ} (h : p = q) (c : n → ℝ)
    (G : Matrix n (Fin p) ℝ) :
    ∃ G' : Matrix n (Fin q) ℝ, zonotopeSet c G = zonotopeSet c G' := by
  subst h; exact ⟨G, rfl⟩

/-- When `U.normDom = normSeminorm ℝ _`, `approxSeqW ... i` is a zonotope with `i * U.dim`
generators. -/
theorem exists_zonotopeSet_approxSeqW {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (U : AffineUnitBall n)
    (hU : U.normDom = normSeminorm ℝ (Fin U.dim → ℝ)) {τ : ℝ}
    (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    ∃ (c : n → ℝ) (G : Matrix n (Fin (i * U.dim)) ℝ),
      approxSeqW ν A U hτ hεh hεu i = zonotopeSet c G := by
  induction i with
  | zero =>
    refine ⟨0, 0, ?_⟩
    ext x; simp [mem_zonotopeSet_iff, IsEmpty.forall_iff, eq_comm]
  | succ i ih =>
    obtain ⟨cW, GW, hW⟩ := ih
    obtain ⟨cV, GV, hV⟩ := exists_zonotopeSet_approxSeqV ν A U hU hτ hεh hεu i
    rw [approxSeqW_succ, hW, hV, zonotopeSet_add_zonotopeSet]
    obtain ⟨G', hG'⟩ := zonotopeSet_cast_dim (Nat.succ_mul i U.dim).symm (cW + cV)
      (Matrix.of fun r k ↦ (finSumFinEquiv.symm k).elim (GW r) (GV r))
    exact ⟨cW + cV, G', hG'⟩

/-- When `X₀.normDom = normSeminorm ℝ _` and `U.normDom = normSeminorm ℝ _`,
`approxSeqLambda ... i` is a zonotope with `X₀.dim + i * U.dim` generators. -/
theorem exists_zonotopeSet_approxSeqLambda {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n)
    (hX₀ : X₀.normDom = normSeminorm ℝ (Fin X₀.dim → ℝ))
    (hU : U.normDom = normSeminorm ℝ (Fin U.dim → ℝ)) {τ : ℝ}
    (hτ : τ ∈ invertibleIntegralTimes A) {εh εu : ℝ} (hεh : εh ∈ Set.Ico 0 1)
    (hεu : εu ∈ Set.Ico 0 1) (i : ℕ) :
    ∃ (c : n → ℝ) (G : Matrix n (Fin (X₀.dim + i * U.dim)) ℝ),
      approxSeqLambda ν A X₀ U hτ hεh hεu i = zonotopeSet c G := by
  obtain ⟨cS, GS, hS⟩ := exists_zonotopeSet_approxSeqS ν A X₀ hX₀
    ((mem_invertibleIntegralTimes_iff A τ).mp hτ).1 hεh i
  obtain ⟨cW, GW, hW⟩ := exists_zonotopeSet_approxSeqW ν A U hU hτ hεh hεu i
  rw [approxSeqLambda_def, hS, hW, zonotopeSet_add_zonotopeSet]
  exact ⟨cS + cW, _, rfl⟩

/-- Section V total generator count across $\{\Lambda_i^N\}_{i=0}^N$:
$\sum_{i=0}^N (p_{x_0} + i p_u) = (N + 1) p_{x_0} + N(N + 1) p_u / 2$. -/
theorem sum_generatorCount_approxSeqLambda (pX₀ pU N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (pX₀ + i * pU) =
      (N + 1) * pX₀ + N * (N + 1) * pU / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.sum_mul, Finset.sum_range_id, add_tsub_cancel_right]
  congr 1
  have hdvd : 2 ∣ (N + 1) * N := (Nat.even_mul_succ_self N).two_dvd.imp fun k hk ↦ by linarith
  rw [mul_comm N (N + 1), Nat.div_mul_right_comm hdvd]

end ZonotopicImplementation

end

end Papers.arxiv_2112_13503
