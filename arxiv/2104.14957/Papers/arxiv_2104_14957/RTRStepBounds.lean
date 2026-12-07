module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.RTRCompactness
public import Papers.arxiv_2104_14957.Smoothness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Trust-Region Step Ascent and Block-Ascent Bounds

Establishes compact-set Lipschitz bounds for the exponential retraction, single-step Cauchy
predicted reduction and radius-retention bounds (`rtr_step_props`), and multi-step telescoping
block-ascent bounds (`exists_rtr_block_ascent`) used in the proof of **Theorem 5**
(`Chapters/RNTR.tex`, Section 3.1).

## Main declarations

- `exists_rtr_block_ascent`: multi-step objective ascent across small-radius non-stationary blocks.
- `rtr_step_props`: Cauchy predicted reduction, accepted-step ascent, and small-radius acceptance
  along `IsRTRSequence`.

## Source correspondence

- `Chapters/RNTR.tex`: `exists_rtr_block_ascent`, `rtr_step_props`.
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### Exponential Retraction Lipschitz and RTR Step-Ascent Bounds -/

section RTRStepBounds

private lemma hasDerivAt_exp_smul_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  have h1 : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ (s - t) • A) A t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).sub_const t).smul_const A
  have h2 : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ NormedSpace.exp ((s - t) • A))
      ((1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) A) t := by
    refine HasFDerivAt.comp_hasDerivAt t ?_ h1
    rw [sub_self, zero_smul]
    convert hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)
    exact Iff.rfl
  have h3 : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      _ (fun s : ℝ ↦ NormedSpace.exp (t • A) * NormedSpace.exp ((s - t) • A))
      (NormedSpace.exp (t • A) * A) t := by
    simpa only [one_apply_eq_self] using h2.const_mul (NormedSpace.exp (t • A))
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • A)) =
      fun s : ℝ ↦ NormedSpace.exp (t • A) * NormedSpace.exp ((s - t) • A) := by
    funext s
    have hst : s • A = t • A + (s - t) • A := by
      rw [← add_smul, add_sub_cancel]
    rw [hst]
    exact NormedSpace.exp_add_of_commute
      (Commute.smul_right (Commute.smul_left (Commute.refl A) t) (s - t))
  rw [heq]
  exact h3

private lemma expRetraction_lipschitz_on_compact {d K : ℕ}
    {K₀ : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))}
    (hK₀ : IsCompact K₀) (hK₀_pd : ∀ θ ∈ K₀, IsReformulatedParam θ.1) :
    ∃ L_ret > 0, ∀ θ ∈ K₀,
      ∀ u : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ),
      ‖u‖ ≤ 1 → ‖expRetraction θ.1 θ.2 u.1 u.2 - θ‖ ≤ L_ret * ‖u‖ := by
  by_cases hK : K = 0
  · subst hK
    refine ⟨1, zero_lt_one, fun θ _ u _ ↦ ?_⟩
    have hsub : expRetraction θ.1 θ.2 u.1 u.2 - θ = u := by
      ext j
      · exact Fin.elim0 j
      · simp [expRetraction_def]
    rw [hsub, one_mul]
  · have : NeZero K := ⟨hK⟩
    have hS_cont : ∀ j : Fin K,
        ContinuousOn (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          ‖θ.1 j‖) K₀ :=
      fun j ↦ ((continuous_apply j).comp continuous_fst).norm.continuousOn
    have hinv_cont : ∀ j : Fin K,
        ContinuousOn (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
          ‖(θ.1 j)⁻¹‖) K₀ := by
      intro j θ hθ
      have hc : ContinuousAt Inv.inv (θ.1 j) :=
        (contDiffAt_matrix_inv_of_posDef (hK₀_pd θ hθ j)).continuousAt
      have hcoord : ContinuousAt
          (fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦ θ.1 j) θ :=
        ((continuous_apply j).comp continuous_fst).continuousAt
      exact (ContinuousAt.comp (g := Inv.inv)
        (f := fun θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦ θ.1 j)
        hc hcoord).norm.continuousWithinAt
    obtain ⟨B_S, hBS_pos, hBS⟩ : ∃ B_S > 0, ∀ θ ∈ K₀, ∀ j : Fin K, ‖θ.1 j‖ ≤ B_S := by
      refine ⟨(∑ j : Fin K, max (sSup ((fun θ ↦ ‖θ.1 j‖) '' K₀)) 0) + 1, by positivity, ?_⟩
      intro θ hθ j
      have hbdd := (hK₀.image_of_continuousOn (hS_cont j)).bddAbove
      have hle : ‖θ.1 j‖ ≤ max (sSup ((fun θ ↦ ‖θ.1 j‖) '' K₀)) 0 :=
        le_trans (le_csSup hbdd (Set.mem_image_of_mem _ hθ)) (le_max_left _ _)
      have hsum : max (sSup ((fun θ ↦ ‖θ.1 j‖) '' K₀)) 0 ≤
          ∑ l : Fin K, max (sSup ((fun θ ↦ ‖θ.1 l‖) '' K₀)) 0 :=
        Finset.single_le_sum (f := fun l : Fin K ↦ max (sSup ((fun θ ↦ ‖θ.1 l‖) '' K₀)) 0)
          (fun l _ ↦ le_max_right _ _) (Finset.mem_univ j)
      linarith
    obtain ⟨B_inv, hBinv_pos, hBinv⟩ :
        ∃ B_inv > 0, ∀ θ ∈ K₀, ∀ j : Fin K, ‖(θ.1 j)⁻¹‖ ≤ B_inv := by
      refine ⟨(∑ j : Fin K, max (sSup ((fun θ ↦ ‖(θ.1 j)⁻¹‖) '' K₀)) 0) + 1, by positivity, ?_⟩
      intro θ hθ j
      have hbdd := (hK₀.image_of_continuousOn (hinv_cont j)).bddAbove
      have hle : ‖(θ.1 j)⁻¹‖ ≤ max (sSup ((fun θ ↦ ‖(θ.1 j)⁻¹‖) '' K₀)) 0 :=
        le_trans (le_csSup hbdd (Set.mem_image_of_mem _ hθ)) (le_max_left _ _)
      have hsum : max (sSup ((fun θ ↦ ‖(θ.1 j)⁻¹‖) '' K₀)) 0 ≤
          ∑ l : Fin K, max (sSup ((fun θ ↦ ‖(θ.1 l)⁻¹‖) '' K₀)) 0 :=
        Finset.single_le_sum (f := fun l : Fin K ↦ max (sSup ((fun θ ↦ ‖(θ.1 l)⁻¹‖) '' K₀)) 0)
          (fun l _ ↦ le_max_right _ _) (Finset.mem_univ j)
      linarith
    have hexp_cont : Continuous (fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
        ‖(NormedSpace.exp A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)‖) :=
      (AnalyticOnNhd.continuous (fun A _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) A)).norm
    obtain ⟨B_exp_raw, hBexp_raw⟩ :=
      ((isCompact_closedBall (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) B_inv).image_of_continuousOn
        hexp_cont.continuousOn).bddAbove
    set B_exp := max B_exp_raw 1
    have hBexp_pos : 0 < B_exp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set L_ret := max (B_S * (B_exp * B_inv)) 1
    refine ⟨L_ret, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun θ hθ u hu ↦ ?_⟩
    have hsub : expRetraction θ.1 θ.2 u.1 u.2 - θ =
        (fun j ↦ θ.1 j * (NormedSpace.exp ((θ.1 j)⁻¹ * u.1 j) - 1), u.2) := by
      ext j
      · simp [expRetraction_def, mul_sub]
      · simp [expRetraction_def]
    rw [hsub, Prod.norm_def, max_le_iff]
    refine ⟨?_, le_trans (le_max_right _ _) (le_mul_of_one_le_left (norm_nonneg u)
      (le_max_right _ _))⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
      (norm_nonneg _))]
    intro j
    set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (θ.1 j)⁻¹ * u.1 j
    have hu1j : ‖u.1 j‖ ≤ ‖u‖ :=
      le_trans (norm_le_pi_norm u.1 j) (le_max_left _ _)
    have hA_norm : ‖A‖ ≤ B_inv * ‖u.1 j‖ :=
      le_trans (norm_mul_le _ _)
        (mul_le_mul_of_nonneg_right (hBinv θ hθ j) (norm_nonneg _))
    have hA_le_Binv : ‖A‖ ≤ B_inv :=
      le_trans hA_norm (mul_le_of_le_one_right hBinv_pos.le (le_trans hu1j hu))
    have hexp_diff : ‖NormedSpace.exp A - 1‖ ≤ (B_exp * ‖A‖) * ‖(1 : ℝ) - 0‖ := by
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ NormedSpace.exp (s • A))
        (f' := fun s : ℝ ↦ NormedSpace.exp (s • A) * A)
        (fun s _ ↦ (hasDerivAt_exp_smul_matrix A s).hasDerivWithinAt)
        (fun s hs ↦ by
          have hsA_mem : s • A ∈ Metric.closedBall
              (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) B_inv := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg A) hs.2) hA_le_Binv
          have hexp_le : ‖NormedSpace.exp (s • A)‖ ≤ B_exp :=
            le_trans (hBexp_raw (Set.mem_image_of_mem _ hsA_mem)) (le_max_left B_exp_raw 1)
          exact le_trans (norm_mul_le _ _)
            (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg A)))
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      simpa [one_smul, zero_smul, NormedSpace.exp_zero] using hmvt
    rw [sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hexp_diff
    calc ‖θ.1 j * (NormedSpace.exp A - 1)‖
        ≤ ‖θ.1 j‖ * ‖NormedSpace.exp A - 1‖ := norm_mul_le _ _
      _ ≤ B_S * (B_exp * ‖A‖) :=
          mul_le_mul (hBS θ hθ j) hexp_diff (norm_nonneg _) hBS_pos.le
      _ ≤ B_S * (B_exp * (B_inv * ‖u.1 j‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hA_norm hBexp_pos.le) hBS_pos.le
      _ = (B_S * (B_exp * B_inv)) * ‖u.1 j‖ := by ring
      _ ≤ L_ret * ‖u‖ :=
          mul_le_mul (le_max_left _ _) hu1j (norm_nonneg _)
            (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le

/-- Multi-step block-ascent bound along an `IsRTRSequence` whenever infinitely many non-stationary
iterates have small trust-region radius `deltaSeq t ≤ δ_b`. -/
theorem exists_rtr_block_ascent {d K m : ℕ} (hK : 1 ≤ K)
    {p : RTRParams} (homega1_gt : p.rhoPrime < p.omega1)
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq)
    {K₀ : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))}
    (hK₀_compact : IsCompact K₀) (hK₀_pd : ∀ θ ∈ K₀, IsReformulatedParam θ.1)
    (hmem_K₀ : ∀ t : ℕ, (SSeq t, ηSeq t) ∈ K₀)
    {U_upper : ℝ}
    (hU_upper : ∀ (S : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (η : Fin (K - 1) → ℝ),
      IsReformulatedParam S → penalizedLogLik ρ β ζ Ψ x S η ≤ U_upper)
    {c_n : ℝ} (hcn_pos : 0 < c_n)
    (hnorm_equiv : ∀ θ ∈ K₀,
      ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
        IsTangentVec ξS → c_n * ‖(ξS, ξη)‖ ≤ riemNorm θ.1 ξS ξη)
    {εg δ_eucl M_H p_half δ_acc δ_b : ℝ}
    (hεg_pos : 0 < εg) (hδ_eucl_pos : 0 < δ_eucl) (hMH_ge1 : 1 ≤ M_H)
    (hphalf_pos : 0 < p_half) (hδacc_pos : 0 < δ_acc) (hδb_pos : 0 < δ_b)
    (hδacc_le1 : δ_acc ≤ (εg / 2) / M_H)
    (hδb_le_acc : δ_b ≤ δ_acc) (hδb_le_cn : δ_b ≤ c_n)
    (hgnorm_unif_eucl : ∀ θ₁ ∈ K₀, ∀ θ₂ ∈ K₀, ‖θ₁ - θ₂‖ < δ_eucl →
      let g₁ := riemGradPenalized ρ β ζ Ψ x θ₁.1 θ₁.2
      let g₂ := riemGradPenalized ρ β ζ Ψ x θ₂.1 θ₂.2
      |riemNorm θ₁.1 g₁.1 g₁.2 - riemNorm θ₂.1 g₂.1 g₂.2| < εg / 2)
    (hstep_props : ∀ t : ℕ,
      (let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
       εg / 2 ≤ riemNorm (SSeq t) g.1 g.2) →
      let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
      let h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)
      let ms := rtrQuadModel fCur (SSeq t) (fun l ↦ -g.1 l) (fun l ↦ -h.1 l)
        (sSSeq t) (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) (sηSeq t)
      let predRed := fCur - ms
      let nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
      let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
      (p.rhoPrime < rhoT →
        p.rhoPrime * p_half * min (deltaSeq t) ((εg / 2) / M_H) ≤
          penalizedLogLik ρ β ζ Ψ x (SSeq (t + 1)) (ηSeq (t + 1)) -
            penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)) ∧
      (deltaSeq t ≤ δ_acc →
        p.omega1 ≤ rhoT ∧ p.rhoPrime < rhoT ∧ deltaSeq t ≤ deltaSeq (t + 1)))
    (hinf_small : { t : ℕ |
      (let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
       εg ≤ riemNorm (SSeq t) g.1 g.2) ∧ deltaSeq t ≤ δ_b }.Infinite) :
    ∃ C_block > 0, ∀ N : ℕ, ∃ (t u : ℕ), N ≤ t ∧ t < u ∧
      C_block ≤ penalizedLogLik ρ β ζ Ψ x (SSeq u) (ηSeq u) -
        penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) := by
  have : NeZero K := ⟨by omega⟩
  have hS : ∀ t, IsReformulatedParam (SSeq t) := fun t ↦ (hrtr.2.2 t).1
  let gnorm : ℕ → ℝ := fun t ↦
    let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
    riemNorm (SSeq t) g.1 g.2
  obtain ⟨L_ret, hLret_pos, hret_lip⟩ := expRetraction_lipschitz_on_compact hK₀_compact hK₀_pd
  refine ⟨min (p.rhoPrime * p_half * min (δ_b / p.tau2) ((εg / 2) / M_H))
      (p.rhoPrime * p_half * (c_n * δ_eucl / L_ret)), ?_, fun N ↦ ?_⟩
  · refine lt_min (mul_pos (mul_pos p.hrhoPrime_pos hphalf_pos) (lt_min ?_ ?_)) ?_
    · exact div_pos hδb_pos (by linarith [p.htau2_gt_one])
    · exact div_pos (half_pos hεg_pos) (lt_of_lt_of_le zero_lt_one hMH_ge1)
    · exact mul_pos (mul_pos p.hrhoPrime_pos hphalf_pos)
        (div_pos (mul_pos hcn_pos hδ_eucl_pos) hLret_pos)
  · set C_block := min (p.rhoPrime * p_half * min (δ_b / p.tau2) ((εg / 2) / M_H))
      (p.rhoPrime * p_half * (c_n * δ_eucl / L_ret))
    obtain ⟨t, ht_mem, ht_gt⟩ := hinf_small.exists_gt N
    rcases ht_mem with ⟨hg_t, hdelta_t_le⟩
    change εg ≤ gnorm t at hg_t
    have hdelta_t_pos := (deltaSeq_pos_of_isRTRSequence hrtr t).1
    have hex_drop : ∃ k : ℕ, 0 < k ∧ gnorm (t + k) < εg / 2 := by
      by_contra hall_ge
      push Not at hall_ge
      have hge_all : ∀ k : ℕ, εg / 2 ≤ gnorm (t + k) := fun k ↦ by
        by_cases hk0 : k = 0
        · subst hk0; simp; linarith
        · exact hall_ge k (Nat.pos_of_ne_zero hk0)
      set δ_min_t : ℝ := min (deltaSeq t) (p.tau1 * δ_acc)
      have hδmint_pos : 0 < δ_min_t := lt_min hdelta_t_pos (mul_pos p.htau1_pos hδacc_pos)
      have hdelta_lb : ∀ k : ℕ, δ_min_t ≤ deltaSeq (t + k) := by
        intro k
        induction k with
        | zero => exact min_le_left (deltaSeq t) (p.tau1 * δ_acc)
        | succ m ihm =>
          by_cases hdm : deltaSeq (t + m) ≤ δ_acc
          · have hprops := hstep_props (t + m) (hge_all m)
            rcases hprops.2 hdm with ⟨_, _, hdelta_inc⟩
            rw [← Nat.add_assoc]
            exact le_trans ihm hdelta_inc
          · have hdm_gt : δ_acc < deltaSeq (t + m) := not_le.mp hdm
            rcases hrtr.2.2 (t + m) with ⟨_, _, _, _, hdelta_m, _⟩
            rw [← Nat.add_assoc, hdelta_m]
            dsimp only [δ_min_t]
            set rho_m : ℝ :=
              if
                  -penalizedLogLik ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m)) -
                      rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m)))
                        (SSeq (t + m))
                        (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))).1 l)
                        (fun l ↦
                          -(riemHessPenalized β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))
                            (sSSeq (t + m)) (sηSeq (t + m))).1 l)
                        (sSSeq (t + m))
                        (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))).2 r)
                        (fun r ↦
                          -(riemHessPenalized β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))
                            (sSSeq (t + m)) (sηSeq (t + m))).2 r)
                        (sηSeq (t + m)) =
                    0 then
                0
              else
                (-penalizedLogLik ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m)) -
                    -penalizedLogLik ρ β ζ Ψ x
                        (expRetraction (SSeq (t + m)) (ηSeq (t + m))
                          (sSSeq (t + m)) (sηSeq (t + m))).1
                        (expRetraction (SSeq (t + m)) (ηSeq (t + m))
                          (sSSeq (t + m)) (sηSeq (t + m))).2) /
                  (-penalizedLogLik ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m)) -
                    rtrQuadModel (-penalizedLogLik ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m)))
                      (SSeq (t + m))
                      (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))).1 l)
                      (fun l ↦
                        -(riemHessPenalized β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))
                          (sSSeq (t + m)) (sηSeq (t + m))).1 l)
                      (sSSeq (t + m))
                      (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))).2 r)
                      (fun r ↦
                        -(riemHessPenalized β ζ Ψ x (SSeq (t + m)) (ηSeq (t + m))
                          (sSSeq (t + m)) (sηSeq (t + m))).2 r)
                      (sηSeq (t + m)))
            split_ifs
            · exact le_trans (min_le_right _ _)
                (mul_le_mul_of_nonneg_left hdm_gt.le p.htau1_pos.le)
            · exact le_trans (min_le_right _ _) (le_trans
                (mul_le_of_le_one_left hδacc_pos.le (by linarith [p.htau1_le]))
                (le_min (by nlinarith [p.htau2_gt_one])
                  (le_trans hdm_gt.le (deltaSeq_pos_of_isRTRSequence hrtr (t + m)).2)))
            · exact ihm
      have has_step_t : ∀ m : ℕ, ∃ m' ≥ m,
          p.rhoPrime * p_half * δ_min_t ≤
            penalizedLogLik ρ β ζ Ψ x (SSeq (t + m' + 1)) (ηSeq (t + m' + 1)) -
              penalizedLogLik ρ β ζ Ψ x (SSeq (t + m')) (ηSeq (t + m')) := by
        intro m
        have hex_acc_m : ∃ k : ℕ,
            let g := riemGradPenalized ρ β ζ Ψ x (SSeq (t + m + k)) (ηSeq (t + m + k))
            let h := riemHessPenalized β ζ Ψ x (SSeq (t + m + k)) (ηSeq (t + m + k))
              (sSSeq (t + m + k)) (sηSeq (t + m + k))
            let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq (t + m + k)) (ηSeq (t + m + k))
            let ms := rtrQuadModel fCur (SSeq (t + m + k)) (fun l ↦ -g.1 l) (fun l ↦ -h.1 l)
              (sSSeq (t + m + k)) (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) (sηSeq (t + m + k))
            let predRed := fCur - ms
            let nextCand := expRetraction (SSeq (t + m + k)) (ηSeq (t + m + k))
              (sSSeq (t + m + k)) (sηSeq (t + m + k))
            let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
            let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
            p.rhoPrime < rhoT := by
          by_contra hall_rej
          push Not at hall_rej
          have hstay : ∀ k : ℕ, deltaSeq (t + m + k) ≤ (1 / 4 : ℝ) ^ k * deltaSeq (t + m) := by
            intro k
            induction k with
            | zero => simp
            | succ r ihr =>
              have h1 := hall_rej r
              dsimp only at h1
              have hrej_r := not_lt.mp h1
              rcases hrtr.2.2 (t + m + r) with ⟨_, _, _, _, hdelta_r, _⟩
              have hlt_om1 := lt_of_le_of_lt hrej_r homega1_gt
              have hdelta_succ : deltaSeq (t + m + (r + 1)) =
                  p.tau1 * deltaSeq (t + m + r) := by
                rw [← Nat.add_assoc, hdelta_r]
                simp only [hlt_om1, ↓reduceIte]
              rw [hdelta_succ, pow_succ']
              have hdelta_nonneg := (deltaSeq_pos_of_isRTRSequence hrtr (t + m + r)).1.le
              nlinarith [p.htau1_pos, p.htau1_le, ihr]
          have hgeom : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * deltaSeq (t + m)) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
              (by norm_num) (by norm_num)).mul_const (deltaSeq (t + m))
          obtain ⟨k, hk⟩ := ((tendsto_order.mp hgeom).2 δ_min_t hδmint_pos).exists
          have hlb := hdelta_lb (m + k)
          rw [← Nat.add_assoc] at hlb
          linarith [hstay k]
        classical
        let k₁ := Nat.find hex_acc_m
        have hk₁_spec := Nat.find_spec hex_acc_m
        have hidx_eq : t + m + k₁ = t + (m + k₁) := Nat.add_assoc t m k₁
        have hprops := hstep_props (t + m + k₁) (hidx_eq ▸ hge_all (m + k₁))
        have hasc := hprops.1 hk₁_spec
        have hlb := hidx_eq ▸ hdelta_lb (m + k₁)
        have hmin_ge : δ_min_t ≤ min (deltaSeq (t + m + k₁)) ((εg / 2) / M_H) :=
          le_min hlb
            (le_trans (min_le_left _ _) (le_trans hdelta_t_le (le_trans hδb_le_acc hδacc_le1)))
        have hmul_le : p.rhoPrime * p_half * δ_min_t ≤
            p.rhoPrime * p_half * min (deltaSeq (t + m + k₁)) ((εg / 2) / M_H) :=
          mul_le_mul_of_nonneg_left hmin_ge (mul_nonneg p.hrhoPrime_pos.le hphalf_pos.le)
        exact ⟨m + k₁, by omega, by simpa only [hidx_eq] using le_trans hmul_le hasc⟩
      obtain ⟨ψ, hψ0, hψs⟩ : ∃ ψ : ℕ → ℕ,
          ψ 0 = Classical.choose (has_step_t 0) ∧
          ∀ r : ℕ, ψ (r + 1) = Classical.choose (has_step_t (ψ r + 1)) :=
        ⟨Nat.rec (Classical.choose (has_step_t 0))
          (fun _ prev ↦ Classical.choose (has_step_t (prev + 1))), rfl, fun _ ↦ rfl⟩
      have hψ_prop : ∀ n : ℕ,
          penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) +
            ((n + 1 : ℕ) : ℝ) * (p.rhoPrime * p_half * δ_min_t) ≤
            penalizedLogLik ρ β ζ Ψ x (SSeq (t + ψ n + 1)) (ηSeq (t + ψ n + 1)) := by
        intro n
        induction n with
        | zero =>
          have hspec := Classical.choose_spec (has_step_t 0)
          have hmono0 :=
            penalizedLogLik_mono_of_le_of_isRTRSequence hrtr (Nat.le_add_right t (ψ 0))
          rw [hψ0] at hmono0 ⊢
          push_cast
          linarith [hspec.2]
        | succ r ihr =>
          have hspec := Classical.choose_spec (has_step_t (ψ r + 1))
          have hle_idx : t + ψ r + 1 ≤ t + ψ (r + 1) := by
            have := hspec.1; rw [hψs]; omega
          have hmono := penalizedLogLik_mono_of_le_of_isRTRSequence hrtr hle_idx
          rw [hψs] at hmono ⊢
          push_cast at ihr ⊢
          linarith [hspec.2]
      have hc_pos : 0 < p.rhoPrime * p_half * δ_min_t :=
        mul_pos (mul_pos p.hrhoPrime_pos hphalf_pos) hδmint_pos
      obtain ⟨n, hn⟩ := exists_nat_gt
        ((U_upper - penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)) /
          (p.rhoPrime * p_half * δ_min_t))
      have h1 := (div_lt_iff₀ hc_pos).mp hn
      have h2 := hψ_prop n
      have h3 := hU_upper (SSeq (t + ψ n + 1)) (ηSeq (t + ψ n + 1)) (hS (t + ψ n + 1))
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    classical
    let k_drop := Nat.find hex_drop
    have hk_drop_spec := Nat.find_spec hex_drop
    have hk_drop_pos : 0 < k_drop := hk_drop_spec.1
    have hg_drop : gnorm (t + k_drop) < εg / 2 := hk_drop_spec.2
    have hg_before : ∀ j < k_drop, εg / 2 ≤ gnorm (t + j) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp; linarith
      · by_contra hlt
        exact Nat.find_min hex_drop hj ⟨Nat.pos_of_ne_zero hj0, not_le.mp hlt⟩
    by_cases hex_big : ∃ j : ℕ, j < k_drop ∧ δ_b < deltaSeq (t + j)
    · let j₀ := Nat.find hex_big
      have hj₀_spec := Nat.find_spec hex_big
      have hj₀_lt : j₀ < k_drop := hj₀_spec.1
      have hj₀_delta : δ_b < deltaSeq (t + j₀) := hj₀_spec.2
      have hj₀_pos : 0 < j₀ := by
        by_contra h0
        have hj0 : j₀ = 0 := by omega
        rw [hj0, Nat.add_zero] at hj₀_delta
        linarith
      let v := t + (j₀ - 1)
      have hv_succ : v + 1 = t + j₀ := by dsimp only [v]; omega
      have hv_delta_le : deltaSeq v ≤ δ_b := by
        by_contra hgt
        exact Nat.find_min hex_big (by omega : j₀ - 1 < j₀) ⟨by omega, not_le.mp hgt⟩
      have hv_delta_gt : δ_b < deltaSeq (v + 1) := hv_succ ▸ hj₀_delta
      rcases hrtr.2.2 v with ⟨_, _, _, _, hdelta_v, _⟩
      set gv := riemGradPenalized ρ β ζ Ψ x (SSeq v) (ηSeq v)
      set hv := riemHessPenalized β ζ Ψ x (SSeq v) (ηSeq v) (sSSeq v) (sηSeq v)
      set fCurV := -penalizedLogLik ρ β ζ Ψ x (SSeq v) (ηSeq v)
      set msV := rtrQuadModel fCurV (SSeq v) (fun l ↦ -gv.1 l) (fun l ↦ -hv.1 l)
        (sSSeq v) (fun r ↦ -gv.2 r) (fun r ↦ -hv.2 r) (sηSeq v)
      set predRedV := fCurV - msV
      set nextCandV := expRetraction (SSeq v) (ηSeq v) (sSSeq v) (sηSeq v)
      set fNextV := -penalizedLogLik ρ β ζ Ψ x nextCandV.1 nextCandV.2
      set rhoV : ℝ := if predRedV = 0 then 0 else (fCurV - fNextV) / predRedV
      have hv_not_shrink : ¬ (rhoV < p.omega1) := by
        intro hlt
        rw [hdelta_v] at hv_delta_gt
        simp only [hlt, ↓reduceIte] at hv_delta_gt
        have hv_pos := (deltaSeq_pos_of_isRTRSequence hrtr v).1
        nlinarith [p.htau1_pos, p.htau1_le]
      have hv_expand : p.omega2 < rhoV ∧
          riemNorm (SSeq v) (sSSeq v) (sηSeq v) = deltaSeq v := by
        by_contra hnot_exp
        rw [hdelta_v] at hv_delta_gt
        simp only [hv_not_shrink, hnot_exp, ↓reduceIte] at hv_delta_gt
        linarith
      have hv_delta_succ : deltaSeq (v + 1) = min (p.tau2 * deltaSeq v) p.deltaBar := by
        rw [hdelta_v]
        simp only [hv_not_shrink, hv_expand, and_self, ↓reduceIte]
      have hv_lb : δ_b / p.tau2 < deltaSeq v := by
        rw [div_lt_iff₀ (by linarith [p.htau2_gt_one])]
        have h1 : deltaSeq (v + 1) ≤ p.tau2 * deltaSeq v := hv_delta_succ ▸ min_le_left _ _
        linarith
      have hv_acc : p.rhoPrime < rhoV :=
        lt_trans (lt_of_lt_of_le homega1_gt p.homega1_le_omega2) hv_expand.1
      have hprops_v := hstep_props v (hg_before (j₀ - 1) (by omega))
      have hasc_v := hprops_v.1 hv_acc
      have hmin_v : min (δ_b / p.tau2) ((εg / 2) / M_H) ≤
          min (deltaSeq v) ((εg / 2) / M_H) :=
        min_le_min hv_lb.le le_rfl
      have hasc_v_ge : C_block ≤
          penalizedLogLik ρ β ζ Ψ x (SSeq (v + 1)) (ηSeq (v + 1)) -
            penalizedLogLik ρ β ζ Ψ x (SSeq v) (ηSeq v) :=
        le_trans (min_le_left _ _)
          (le_trans (mul_le_mul_of_nonneg_left hmin_v
            (mul_nonneg p.hrhoPrime_pos.le hphalf_pos.le)) hasc_v)
      have hmono_tv :=
        penalizedLogLik_mono_of_le_of_isRTRSequence hrtr (Nat.le_add_right t (j₀ - 1))
      have hmono_vu :=
        penalizedLogLik_mono_of_le_of_isRTRSequence hrtr (by omega : v + 1 ≤ t + k_drop)
      exact ⟨t, t + k_drop, ht_gt.le, by omega, by linarith⟩
    · push Not at hex_big
      have hnorm_ge : δ_eucl ≤ ‖(SSeq (t + k_drop), ηSeq (t + k_drop)) - (SSeq t, ηSeq t)‖ := by
        by_contra hlt
        have hnear := hgnorm_unif_eucl (SSeq (t + k_drop), ηSeq (t + k_drop))
          (hmem_K₀ (t + k_drop)) (SSeq t, ηSeq t) (hmem_K₀ t) (not_le.mp hlt)
        change |gnorm (t + k_drop) - gnorm t| < εg / 2 at hnear
        have h1 : εg / 2 < gnorm t - gnorm (t + k_drop) := by linarith
        linarith [neg_le_abs (gnorm (t + k_drop) - gnorm t)]
      have hstep_disp : ∀ j < k_drop,
          ‖(SSeq (t + j + 1), ηSeq (t + j + 1)) - (SSeq (t + j), ηSeq (t + j))‖ ≤
            (L_ret / c_n) * deltaSeq (t + j) ∧
          p.rhoPrime * p_half * deltaSeq (t + j) ≤
            penalizedLogLik ρ β ζ Ψ x (SSeq (t + j + 1)) (ηSeq (t + j + 1)) -
              penalizedLogLik ρ β ζ Ψ x (SSeq (t + j)) (ηSeq (t + j)) := by
        intro j hj
        have hdj_le_b : deltaSeq (t + j) ≤ δ_b := hex_big j hj
        have hdj_le_acc : deltaSeq (t + j) ≤ δ_acc := le_trans hdj_le_b hδb_le_acc
        have hprops_j := hstep_props (t + j) (hg_before j hj)
        rcases hprops_j.2 hdj_le_acc with ⟨_, hacc_j, _⟩
        have hasc_j := hprops_j.1 hacc_j
        have hmin_j : min (deltaSeq (t + j)) ((εg / 2) / M_H) = deltaSeq (t + j) :=
          min_eq_left (le_trans hdj_le_acc hδacc_le1)
        rw [hmin_j] at hasc_j
        rcases hrtr.2.2 (t + j) with ⟨_, htan_j, hsnorm_j, _, _, hnext_j⟩
        have hnext_eq : (SSeq (t + j + 1), ηSeq (t + j + 1)) =
            expRetraction (SSeq (t + j)) (ηSeq (t + j)) (sSSeq (t + j)) (sηSeq (t + j)) := by
          rw [hnext_j]
          simp only [hacc_j, ↓reduceIte]
        have heucl_le : ‖(sSSeq (t + j), sηSeq (t + j))‖ ≤ deltaSeq (t + j) / c_n := by
          have hle := hnorm_equiv (SSeq (t + j), ηSeq (t + j)) (hmem_K₀ (t + j))
            (sSSeq (t + j)) (sηSeq (t + j)) htan_j
          exact (le_div_iff₀' hcn_pos).mpr (le_trans hle hsnorm_j)
        have heucl_le1 : ‖(sSSeq (t + j), sηSeq (t + j))‖ ≤ 1 :=
          le_trans heucl_le ((div_le_one hcn_pos).mpr (le_trans hdj_le_b hδb_le_cn))
        have hdisp := hret_lip (SSeq (t + j), ηSeq (t + j)) (hmem_K₀ (t + j))
          (sSSeq (t + j), sηSeq (t + j)) heucl_le1
        rw [← hnext_eq] at hdisp
        refine ⟨le_trans hdisp ?_, hasc_j⟩
        calc L_ret * ‖(sSSeq (t + j), sηSeq (t + j))‖
            ≤ L_ret * (deltaSeq (t + j) / c_n) :=
              mul_le_mul_of_nonneg_left heucl_le hLret_pos.le
          _ = (L_ret / c_n) * deltaSeq (t + j) := by ring
      have hnorm_tri : ∀ a b c :
          (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ),
          ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c ↦ by
        have h : a - c = (a - b) + (b - c) := by abel
        rw [h]
        exact norm_add_le _ _
      have htri : ∀ m ≤ k_drop,
          ‖(SSeq (t + m), ηSeq (t + m)) - (SSeq t, ηSeq t)‖ ≤
            ∑ j ∈ Finset.range m,
              ‖(SSeq (t + j + 1), ηSeq (t + j + 1)) - (SSeq (t + j), ηSeq (t + j))‖ := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ← Nat.add_assoc]
          have hstep_tri := hnorm_tri
            (SSeq (t + m + 1), ηSeq (t + m + 1))
            (SSeq (t + m), ηSeq (t + m))
            (SSeq t, ηSeq t)
          have hprev := ihm (Nat.le_of_succ_le hm)
          linarith only [hstep_tri, hprev]
      have hsum_disp : δ_eucl ≤ (L_ret / c_n) * ∑ j ∈ Finset.range k_drop, deltaSeq (t + j) := by
        calc δ_eucl
            ≤ ‖(SSeq (t + k_drop), ηSeq (t + k_drop)) - (SSeq t, ηSeq t)‖ := hnorm_ge
          _ ≤ ∑ j ∈ Finset.range k_drop,
                ‖(SSeq (t + j + 1), ηSeq (t + j + 1)) - (SSeq (t + j), ηSeq (t + j))‖ :=
              htri k_drop le_rfl
          _ ≤ ∑ j ∈ Finset.range k_drop, (L_ret / c_n) * deltaSeq (t + j) :=
              Finset.sum_le_sum fun j hj ↦
                (hstep_disp j (Finset.mem_range.mp hj)).1
          _ = (L_ret / c_n) * ∑ j ∈ Finset.range k_drop, deltaSeq (t + j) := by
              rw [← Finset.mul_sum]
      have hsum_delta : c_n * δ_eucl / L_ret ≤ ∑ j ∈ Finset.range k_drop, deltaSeq (t + j) := by
        rw [div_le_iff₀ hLret_pos]
        have h1 := div_mul_eq_mul_div L_ret c_n (∑ j ∈ Finset.range k_drop, deltaSeq (t + j))
        rw [h1, le_div_iff₀ hcn_pos] at hsum_disp
        linarith only [hsum_disp]
      have htele : (∑ j ∈ Finset.range k_drop,
          (penalizedLogLik ρ β ζ Ψ x (SSeq (t + j + 1)) (ηSeq (t + j + 1)) -
            penalizedLogLik ρ β ζ Ψ x (SSeq (t + j)) (ηSeq (t + j)))) =
          penalizedLogLik ρ β ζ Ψ x (SSeq (t + k_drop)) (ηSeq (t + k_drop)) -
            penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) := by
        have h := Finset.sum_range_sub
          (fun j ↦ penalizedLogLik ρ β ζ Ψ x (SSeq (t + j)) (ηSeq (t + j))) k_drop
        simpa only [Nat.add_assoc, Nat.add_zero] using h
      have hasc_tot : C_block ≤
          penalizedLogLik ρ β ζ Ψ x (SSeq (t + k_drop)) (ηSeq (t + k_drop)) -
            penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) := by
        refine le_trans (min_le_right _ _) ?_
        rw [← htele]
        calc p.rhoPrime * p_half * (c_n * δ_eucl / L_ret)
            ≤ p.rhoPrime * p_half * ∑ j ∈ Finset.range k_drop, deltaSeq (t + j) :=
              mul_le_mul_of_nonneg_left hsum_delta
                (mul_nonneg p.hrhoPrime_pos.le hphalf_pos.le)
          _ = ∑ j ∈ Finset.range k_drop, p.rhoPrime * p_half * deltaSeq (t + j) := by
              rw [Finset.mul_sum]
          _ ≤ ∑ j ∈ Finset.range k_drop,
                (penalizedLogLik ρ β ζ Ψ x (SSeq (t + j + 1)) (ηSeq (t + j + 1)) -
                  penalizedLogLik ρ β ζ Ψ x (SSeq (t + j)) (ηSeq (t + j))) :=
              Finset.sum_le_sum fun j hj ↦
                (hstep_disp j (Finset.mem_range.mp hj)).2
      exact ⟨t, t + k_drop, ht_gt.le, by omega, hasc_tot⟩

/-- Single-step Cauchy predicted reduction, accepted-step ascent, and small-radius acceptance
properties along an `IsRTRSequence` inside a compact iterate region `K₀`. -/
theorem rtr_step_props {d K m : ℕ} (hK : 1 ≤ K)
    {p : RTRParams} (homega1_gt : p.rhoPrime < p.omega1) (homega1_lt : p.omega1 < 1)
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq)
    {K₀ : Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))}
    (hmem_K₀ : ∀ t : ℕ, (SSeq t, ηSeq t) ∈ K₀)
    {c_n r_min M_H L_mod εg : ℝ}
    (hcn_pos : 0 < c_n) (hr_min_pos : 0 < r_min)
    (hMH_ge1 : 1 ≤ M_H) (hLmod_pos : 0 < L_mod) (hεg_pos : 0 < εg)
    (hMH_bound : ∀ θ ∈ K₀, riemHessOpNorm β ζ Ψ x θ.1 θ.2 + 1 ≤ M_H)
    (hmodel_err : ∀ θ ∈ K₀,
      ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
        IsTangentVec ξS → riemNorm θ.1 ξS ξη < c_n * r_min →
        let g := riemGradPenalized ρ β ζ Ψ x θ.1 θ.2
        let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
        let fCur := -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2
        let ms := rtrQuadModel fCur θ.1 (fun l ↦ -g.1 l) (fun l ↦ -h.1 l) ξS
          (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) ξη
        let nextCand := expRetraction θ.1 θ.2 ξS ξη
        let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
        |fNext - ms| ≤ L_mod * riemNorm θ.1 ξS ξη ^ 2) :
    ∀ t : ℕ,
      (let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
       εg / 2 ≤ riemNorm (SSeq t) g.1 g.2) →
      let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
      let h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)
      let ms := rtrQuadModel fCur (SSeq t) (fun l ↦ -g.1 l) (fun l ↦ -h.1 l) (sSSeq t)
        (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) (sηSeq t)
      let predRed := fCur - ms
      let nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
      let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
      let p_half := cCauchy * (εg / 2)
      let δ_acc := min ((εg / 2) / M_H) (min (c_n * r_min / 2) (((1 - p.omega1) * p_half) / L_mod))
      p_half * min (deltaSeq t) ((εg / 2) / M_H) ≤ predRed ∧
      (p.rhoPrime < rhoT →
        p.rhoPrime * p_half * min (deltaSeq t) ((εg / 2) / M_H) ≤
          penalizedLogLik ρ β ζ Ψ x (SSeq (t + 1)) (ηSeq (t + 1)) -
            penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)) ∧
      (deltaSeq t ≤ δ_acc →
        p.omega1 ≤ rhoT ∧ p.rhoPrime < rhoT ∧ deltaSeq t ≤ deltaSeq (t + 1)) := by
  have : NeZero K := ⟨by omega⟩
  intro t hg_ge
  rcases hrtr.2.2 t with ⟨_, htan_t, hsnorm_le, hcauchy_t, hdelta_eq, hnext_eq⟩
  set p_half : ℝ := cCauchy * (εg / 2)
  have hphalf_pos : 0 < p_half := mul_pos hrtr.1 (half_pos hεg_pos)
  set δ_acc : ℝ := min ((εg / 2) / M_H)
    (min (c_n * r_min / 2) (((1 - p.omega1) * p_half) / L_mod))
  set g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
  set negGS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -g.1 l
  set negGη : Fin (K - 1) → ℝ := fun r ↦ -g.2 r
  set h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
  set negHS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -h.1 l
  set negHη : Fin (K - 1) → ℝ := fun r ↦ -h.2 r
  set fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)
  set ms := rtrQuadModel fCur (SSeq t) negGS negHS (sSSeq t) negGη negHη (sηSeq t)
  set predRed := fCur - ms
  set nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
  set fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
  set rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
  have hneg_norm : riemNorm (SSeq t) negGS negGη = riemNorm (SSeq t) g.1 g.2 := by
    simp only [riemNorm_def, riemInner_def, spdInner_def]
    dsimp only [negGS, negGη, g]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmat : (SSeq t j)⁻¹ * -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 j *
          (SSeq t j)⁻¹ * -(riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 j =
          (SSeq t j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 j *
          (SSeq t j)⁻¹ * (riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 j := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      rw [hmat]
    · refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hhNorm_le : riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) + 1 ≤ M_H :=
    hMH_bound (SSeq t, ηSeq t) (hmem_K₀ t)
  have hdiv_ge : (εg / 2) / M_H ≤
      riemNorm (SSeq t) negGS negGη /
        (riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) + 1) := by
    rw [hneg_norm]
    have hmax_pos : 0 < riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) + 1 := by
      linarith [riemHessOpNorm_nonneg β ζ Ψ x (SSeq t) (ηSeq t)]
    have hMH_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one hMH_ge1
    rw [div_le_div_iff₀ hMH_pos hmax_pos]
    nlinarith only [hg_ge, hhNorm_le, hMH_pos, hmax_pos, hεg_pos]
  have hpred_ge : p_half * min (deltaSeq t) ((εg / 2) / M_H) ≤ predRed := by
    have hmin_le : min (deltaSeq t) ((εg / 2) / M_H) ≤
        min (deltaSeq t) (riemNorm (SSeq t) g.1 g.2 /
          (riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) + 1)) := by
      rw [← hneg_norm]
      exact min_le_min le_rfl hdiv_ge
    have hmin_nonneg : 0 ≤ min (deltaSeq t) ((εg / 2) / M_H) :=
      le_min (deltaSeq_pos_of_isRTRSequence hrtr t).1.le
        (div_nonneg (half_pos hεg_pos).le (lt_of_lt_of_le zero_lt_one hMH_ge1).le)
    have h1 : p_half * min (deltaSeq t) ((εg / 2) / M_H) ≤
        cCauchy * riemNorm (SSeq t) negGS negGη *
          min (deltaSeq t) (riemNorm (SSeq t) negGS negGη /
            (riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) + 1)) := by
      rw [hneg_norm]
      dsimp only [p_half]
      have h2 : cCauchy * (εg / 2) ≤ cCauchy * riemNorm (SSeq t) g.1 g.2 :=
        mul_le_mul_of_nonneg_left hg_ge hrtr.1.le
      exact mul_le_mul h2 hmin_le hmin_nonneg
        (mul_nonneg hrtr.1.le (le_trans (half_pos hεg_pos).le hg_ge))
    exact le_trans h1 hcauchy_t
  have hpred_pos : 0 < predRed := by
    have hmin_pos : 0 < min (deltaSeq t) ((εg / 2) / M_H) :=
      lt_min (deltaSeq_pos_of_isRTRSequence hrtr t).1
        (div_pos (half_pos hεg_pos) (lt_of_lt_of_le zero_lt_one hMH_ge1))
    exact lt_of_lt_of_le (mul_pos hphalf_pos hmin_pos) hpred_ge
  refine ⟨hpred_ge, ?_, ?_⟩
  · intro hacc
    have hacc' : p.rhoPrime < rhoT := hacc
    have hS_next : SSeq (t + 1) = nextCand.1 := by
      have h1 := congrArg Prod.fst hnext_eq
      simp only [hacc', ↓reduceIte] at h1
      exact h1
    have hη_next : ηSeq (t + 1) = nextCand.2 := by
      have h1 := congrArg Prod.snd hnext_eq
      simp only [hacc', ↓reduceIte] at h1
      exact h1
    have hdiv_gt : p.rhoPrime < (fCur - fNext) / predRed := by
      have h1 : p.rhoPrime < if predRed = 0 then 0 else (fCur - fNext) / predRed := hacc'
      simp only [hpred_pos.ne', ↓reduceIte] at h1
      exact h1
    have hf_diff : p.rhoPrime * predRed < fCur - fNext :=
      (lt_div_iff₀ hpred_pos).mp hdiv_gt
    rw [hS_next, hη_next]
    have hf_diff' : p.rhoPrime * predRed <
        -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) -
          -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2 := hf_diff
    have hmul_le : p.rhoPrime * (p_half * min (deltaSeq t) ((εg / 2) / M_H)) ≤
        p.rhoPrime * predRed :=
      mul_le_mul_of_nonneg_left hpred_ge p.hrhoPrime_pos.le
    linarith only [hf_diff', hmul_le]
  · intro hdelta_le
    have hdelta_pos := (deltaSeq_pos_of_isRTRSequence hrtr t).1
    have hdelta_bar := (deltaSeq_pos_of_isRTRSequence hrtr t).2
    have hdelta_le1 : deltaSeq t ≤ (εg / 2) / M_H := le_trans hdelta_le (min_le_left _ _)
    have hdelta_le2 : deltaSeq t ≤ c_n * r_min / 2 :=
      le_trans hdelta_le (le_trans (min_le_right _ _) (min_le_left _ _))
    have hdelta_le3 : deltaSeq t ≤ ((1 - p.omega1) * p_half) / L_mod :=
      le_trans hdelta_le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hmin_eq : min (deltaSeq t) ((εg / 2) / M_H) = deltaSeq t := min_eq_left hdelta_le1
    have hpred_ge_delta : p_half * deltaSeq t ≤ predRed := by rwa [hmin_eq] at hpred_ge
    have hsnorm_lt : riemNorm (SSeq t) (sSSeq t) (sηSeq t) < c_n * r_min := by
      have hhalf : c_n * r_min / 2 < c_n * r_min := half_lt_self (mul_pos hcn_pos hr_min_pos)
      linarith only [hsnorm_le, hdelta_le2, hhalf]
    have herr := hmodel_err (SSeq t, ηSeq t) (hmem_K₀ t) (sSSeq t) (sηSeq t) htan_t hsnorm_lt
    have herr_delta : |fNext - ms| ≤ L_mod * deltaSeq t ^ 2 := by
      have hsq : riemNorm (SSeq t) (sSSeq t) (sηSeq t) ^ 2 ≤ deltaSeq t ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (by rw [riemNorm_def]; exact Real.sqrt_nonneg _),
            abs_of_nonneg hdelta_pos.le]
          exact hsnorm_le)
      exact le_trans herr (mul_le_mul_of_nonneg_left hsq hLmod_pos.le)
    have hLmod_mul : L_mod * deltaSeq t ≤ (1 - p.omega1) * p_half := by
      have h1 := (le_div_iff₀ hLmod_pos).mp hdelta_le3
      linarith only [h1, (show L_mod * deltaSeq t = deltaSeq t * L_mod by ring)]
    have herr_le : |fNext - ms| ≤ (1 - p.omega1) * predRed := by
      have h1 : L_mod * deltaSeq t ^ 2 = (L_mod * deltaSeq t) * deltaSeq t := by ring
      have h2 : (L_mod * deltaSeq t) * deltaSeq t ≤ ((1 - p.omega1) * p_half) * deltaSeq t :=
        mul_le_mul_of_nonneg_right hLmod_mul hdelta_pos.le
      have h3 : ((1 - p.omega1) * p_half) * deltaSeq t =
          (1 - p.omega1) * (p_half * deltaSeq t) := by ring
      have h4 : (1 - p.omega1) * (p_half * deltaSeq t) ≤ (1 - p.omega1) * predRed :=
        mul_le_mul_of_nonneg_left hpred_ge_delta (sub_nonneg.mpr homega1_lt.le)
      linarith only [herr_delta, h1, h2, h3, h4]
    have hf_diff_ge : p.omega1 * predRed ≤ fCur - fNext := by
      have h1 : fNext - ms ≤ |fNext - ms| := le_abs_self _
      have h2 : fCur - fNext = predRed - (fNext - ms) := by dsimp only [predRed]; ring
      linarith only [herr_le, h1, h2]
    have hrhoT_ge : p.omega1 ≤ rhoT := by
      have hdiv : p.omega1 ≤ (fCur - fNext) / predRed :=
        (le_div_iff₀ hpred_pos).mpr hf_diff_ge
      change p.omega1 ≤ if predRed = 0 then 0 else (fCur - fNext) / predRed
      simp only [hpred_pos.ne', ↓reduceIte]
      exact hdiv
    refine ⟨hrhoT_ge, lt_of_lt_of_le homega1_gt hrhoT_ge, ?_⟩
    rw [hdelta_eq]
    have hnot_lt : ¬ (rhoT < p.omega1) := not_lt.mpr hrhoT_ge
    simp only [hnot_lt, ↓reduceIte]
    split_ifs
    · exact le_min (by nlinarith only [p.htau2_gt_one, hdelta_pos]) hdelta_bar
    · exact le_rfl

end RTRStepBounds

end Papers.arxiv_2104_14957
