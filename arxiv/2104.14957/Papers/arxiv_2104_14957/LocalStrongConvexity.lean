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

public import Papers.arxiv_2104_14957.GlobalConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local Neighborhood Strong Convexity

This module proves `local_neighborhood_strong_convexity`, establishing uniform metric equivalence
and strong convexity of $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$ on a closed ball inside a
compact iterate region around a nondegenerate stationary point $(S^*, \eta^*)$.
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

/-- Ambient tangent submodule $\{(\xi_S, \xi_\eta) : \forall j,\, \xi_{S_j}^\top = \xi_{S_j}\}$. -/
def tangentSubmodule (d K : ℕ) :
    Submodule ℝ ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) where
  carrier := { ξ | IsTangentVec ξ.1 }
  add_mem' ha hb j := (ha j).add (hb j)
  zero_mem' _ := Matrix.isSymm_zero
  smul_mem' c _ ha j := (ha j).smul c

/-- Local neighborhood strong convexity of $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$ and uniform
metric-equivalence bounds on a compact iterate region containing a nondegenerate critical point
$(S^*, \eta^*)$. -/
theorem local_neighborhood_strong_convexity {d K m : ℕ} (hK : 1 ≤ K)
    (β ζ : ℝ) (Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d))
    {SStar : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hSStar : IsReformulatedParam SStar) (ηStar : Fin (K - 1) → ℝ)
    {μH : ℝ} (hμH : 0 < μH)
    (hnondeg : ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
      IsTangentVec ξS →
      μH * riemNorm SStar ξS ξη ^ 2 ≤
        let h := riemHessPenalized β ζ Ψ x SStar ηStar ξS ξη
        riemInner SStar (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) :
    ∃ (C_l B_S B_η r₀ c_n C_n μ₀ : ℝ),
      0 < C_l ∧ 0 < r₀ ∧ 0 < c_n ∧ 0 < C_n ∧ 0 < μ₀ ∧
      (SStar, ηStar) ∈ rtrIterateRegion d K C_l B_S B_η ∧
      ∀ θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ),
        IsReformulatedParam θ.1 →
        θ ∈ Metric.closedBall (SStar, ηStar) r₀ →
        θ ∈ rtrIterateRegion d K C_l B_S B_η ∧
        (∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
          IsTangentVec ξS →
          c_n * ‖(ξS, ξη)‖ ≤ riemNorm θ.1 ξS ξη ∧
          riemNorm θ.1 ξS ξη ≤ C_n * ‖(ξS, ξη)‖) ∧
        (∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
          IsTangentVec ξS →
          μ₀ * riemNorm θ.1 ξS ξη ^ 2 ≤
            let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
            riemInner θ.1 (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) := by
  have : NeZero K := ⟨by omega⟩
  let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  set cStar : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin K × Fin (d + 1) ↦ (hSStar p.1).isHermitian.eigenvalues p.2)
  have hcStar_pos : 0 < cStar :=
    (Finset.lt_inf'_iff _).mpr fun p _ ↦ (hSStar p.1).eigenvalues_pos p.2
  set C_l : ℝ := cStar / 2
  have hCl_pos : 0 < C_l := half_pos hcStar_pos
  set B_S : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j : Fin K ↦ ‖SStar j‖) + 1
  set B_η : ℝ := ‖ηStar‖ + 1
  set K₀ := rtrIterateRegion d K C_l B_S B_η
  have hK₀_compact : IsCompact K₀ := isCompact_rtrIterateRegion d K C_l B_S B_η
  have hSStar_quad : ∀ (j : Fin K) (v : Fin (d + 1) → ℝ),
      cStar * (v ⬝ᵥ v) ≤ v ⬝ᵥ (SStar j *ᵥ v) := by
    intro j v
    refine (minEigenvalue_ge_iff_quadratic_ge (hSStar j) cStar).mp ?_ v
    rw [Finset.le_inf'_iff]
    intro i _
    exact Finset.inf'_le (fun p : Fin K × Fin (d + 1) ↦
      (hSStar p.1).isHermitian.eigenvalues p.2) (Finset.mem_univ (j, i))
  have hSStar_mem : (SStar, ηStar) ∈ K₀ := by
    change (∀ j, (SStar j)ᵀ = SStar j) ∧ _
    refine ⟨fun j ↦ (hSStar j).isHermitian.eq, fun j v ↦ ?_, fun j ↦ ?_, fun r ↦ ?_⟩
    · dsimp only [C_l]
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      nlinarith [hSStar_quad j v]
    · dsimp only
      have hle : ‖SStar j‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ ‖SStar k‖) :=
        Finset.le_sup' (fun k : Fin K ↦ ‖SStar k‖) (Finset.mem_univ j)
      linarith
    · exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ηStar r) (by linarith)
  set r_a : ℝ := min (C_l / ((d + 1 : ℕ) : ℝ)) 1
  have hra_pos : 0 < r_a := lt_min (div_pos hCl_pos (by positivity)) zero_lt_one
  have hball_sub_K₀ : ∀ θ : Ω, IsReformulatedParam θ.1 →
      θ ∈ Metric.closedBall (SStar, ηStar) r_a → θ ∈ K₀ := by
    intro θ hθ_pd hθ_ball
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ_ball
    change (∀ j, (θ.1 j)ᵀ = θ.1 j) ∧ _
    refine ⟨fun j ↦ (hθ_pd j).isHermitian.eq, fun j v ↦ ?_, fun j ↦ ?_, fun r ↦ ?_⟩
    · have hdiff_le : ‖θ.1 j - SStar j‖ ≤ r_a :=
        le_trans (norm_le_pi_norm (θ.1 - SStar) j) (le_trans (le_max_left _ _) hθ_ball)
      have hquad_diff : |v ⬝ᵥ ((θ.1 j - SStar j) *ᵥ v)| ≤
          ((d + 1 : ℕ) : ℝ) * ‖θ.1 j - SStar j‖ * (v ⬝ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec]
        calc |∑ a : Fin (d + 1), v a * ∑ b : Fin (d + 1), (θ.1 j - SStar j) a b * v b|
            ≤ ∑ a : Fin (d + 1), |v a * ∑ b : Fin (d + 1), (θ.1 j - SStar j) a b * v b| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
                ‖θ.1 j - SStar j‖ * ((1 / 2 : ℝ) * (v a ^ 2 + v b ^ 2)) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [abs_mul]
              refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (abs_nonneg _)) ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun b _ ↦ ?_
              have hent : |(θ.1 j - SStar j) a b| ≤ ‖θ.1 j - SStar j‖ := by
                have hrow : ((θ.1 j - SStar j) *ᵥ Pi.single b (1 : ℝ)) a =
                    (θ.1 j - SStar j) a b := by simp [Matrix.mulVec]
                rw [← hrow]
                have h1 : |((θ.1 j - SStar j) *ᵥ Pi.single b (1 : ℝ)) a| ≤
                    ‖(θ.1 j - SStar j) *ᵥ Pi.single b (1 : ℝ)‖ := by
                  simpa [Real.norm_eq_abs] using
                    norm_le_pi_norm ((θ.1 j - SStar j) *ᵥ Pi.single b (1 : ℝ)) a
                have h2 := Matrix.linfty_opNorm_mulVec (θ.1 j - SStar j) (Pi.single b (1 : ℝ))
                rw [Pi.norm_single, norm_one, mul_one] at h2
                linarith
              have hvab : |v a| * |v b| ≤ (1 / 2 : ℝ) * (v a ^ 2 + v b ^ 2) := by
                nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
              rw [abs_mul]
              calc |v a| * (|(θ.1 j - SStar j) a b| * |v b|)
                  = |(θ.1 j - SStar j) a b| * (|v a| * |v b|) := by ring
                _ ≤ ‖θ.1 j - SStar j‖ * ((1 / 2 : ℝ) * (v a ^ 2 + v b ^ 2)) :=
                    mul_le_mul hent hvab (by positivity) (norm_nonneg _)
          _ = ((d + 1 : ℕ) : ℝ) * ‖θ.1 j - SStar j‖ * ∑ a : Fin (d + 1), v a * v a := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sq]
              ring
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hmul_le : ((d + 1 : ℕ) : ℝ) * ‖θ.1 j - SStar j‖ ≤ C_l := by
        calc ((d + 1 : ℕ) : ℝ) * ‖θ.1 j - SStar j‖
            ≤ ((d + 1 : ℕ) : ℝ) * (C_l / ((d + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_trans hdiff_le (min_le_left _ _)) hd1.le
          _ = C_l := mul_div_cancel₀ _ hd1.ne'
      have hdiff_v : v ⬝ᵥ (θ.1 j *ᵥ v) - v ⬝ᵥ (SStar j *ᵥ v) =
          v ⬝ᵥ ((θ.1 j - SStar j) *ᵥ v) := by
        simp only [Matrix.sub_mulVec, dotProduct_sub]
      have habs_v1 := (abs_le.mp hquad_diff).1
      dsimp only [C_l] at hmul_le ⊢
      nlinarith [hSStar_quad j v, habs_v1, hdiff_v, hmul_le, hvv]
    · have hdiff_le : ‖θ.1 j - SStar j‖ ≤ 1 :=
        le_trans (norm_le_pi_norm (θ.1 - SStar) j)
          (le_trans (le_max_left _ _) (le_trans hθ_ball (min_le_right _ _)))
      have hle : ‖SStar j‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ ‖SStar k‖) :=
        Finset.le_sup' (fun k : Fin K ↦ ‖SStar k‖) (Finset.mem_univ j)
      have htri : ‖θ.1 j‖ ≤ ‖θ.1 j - SStar j‖ + ‖SStar j‖ := by
        simpa using norm_add_le (θ.1 j - SStar j) (SStar j)
      linarith
    · have hdiff_le : |θ.2 r - ηStar r| ≤ 1 := by
        have h1 : |θ.2 r - ηStar r| ≤ ‖θ.2 - ηStar‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ.2 - ηStar) r
        exact le_trans h1 (le_trans (le_max_right _ _) (le_trans hθ_ball (min_le_right _ _)))
      have hη_r : |ηStar r| ≤ ‖ηStar‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm ηStar r
      have habs : |θ.2 r| ≤ |θ.2 r - ηStar r| + |ηStar r| := by
        simpa using abs_add_le (θ.2 r - ηStar r) (ηStar r)
      linarith
  obtain ⟨c_n, C_n, hcn_pos, hCn_pos, hnorm_equiv⟩ :=
    norm_equiv_on_rtrIterateRegion (d := d) (K := K) (B_S := B_S) (B_η := B_η) hK hCl_pos
  let S_unit : Set Ω := { u : Ω | IsTangentVec u.1 ∧ ‖u‖ = 1 }
  have hSunit_compact : IsCompact S_unit := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed (⋂ j : Fin K, { u : Ω | (u.1 j).IsSymm }) := by
        refine isClosed_iInter fun j ↦ ?_
        exact isClosed_eq
          (Continuous.matrix_transpose ((continuous_apply j).comp continuous_fst))
          ((continuous_apply j).comp continuous_fst)
      have h2 : IsClosed { u : Ω | ‖u‖ = 1 } := isClosed_eq continuous_norm continuous_const
      have heq : S_unit = (⋂ j : Fin K, { u : Ω | (u.1 j).IsSymm }) ∩ { u : Ω | ‖u‖ = 1 } := by
        ext u; simp [S_unit, IsTangentVec_def]
      rw [heq]; exact h1.inter h2
    · rw [isBounded_iff_forall_norm_le]
      exact ⟨1, fun u hu ↦ le_of_eq hu.2⟩
  let qForm : Ω × Ω → ℝ := fun q ↦
    let h := riemHessPenalized β ζ Ψ x q.1.1 q.1.2 q.2.1 q.2.2
    riemInner q.1.1 (fun l ↦ -h.1 l) q.2.1 (fun r ↦ -h.2 r) q.2.2
  have hqForm_cont : ContinuousOn qForm (K₀ ×ˢ S_unit) := by
    intro q hq
    have hpd := isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hq.1
    have hhess_cd : ContDiffAt ℝ 1
        (fun w : Ω × Ω ↦ riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2) q :=
      (contDiffAt_riemHessPenalized hK β ζ Ψ x hpd).of_le (by decide)
    let htr_clm := (Matrix.traceLinearMap (Fin (d + 1)) ℝ ℝ).toContinuousLinearMap
    have htr_eq : (Matrix.trace : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) = htr_clm := rfl
    have hquad_cd : ContDiffAt ℝ 1 qForm q := by
      dsimp only [qForm]; simp only [riemInner_def, spdInner_def]
      refine (ContDiffAt.sum fun l _ ↦ ?_).add (ContDiffAt.sum fun r _ ↦ ?_)
      · have hS_l : ContDiffAt ℝ 1 (fun w : Ω × Ω ↦ w.1.1 l) q :=
          (contDiff_apply ℝ
            (fun _ : Fin K ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) l).contDiffAt.comp
            q (contDiffAt_fst.comp q contDiffAt_fst)
        have hinv_l := ((contDiffAt_matrix_inv_of_posDef (hpd l)).of_le (by decide)).comp q hS_l
        have hh1_l : ContDiffAt ℝ 1
            (fun w : Ω × Ω ↦ -(riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2).1 l) q :=
          ((contDiff_apply ℝ (fun _ : Fin K ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) l
            ).contDiffAt.comp q (contDiffAt_fst.comp q hhess_cd)).neg
        have hξ_l : ContDiffAt ℝ 1 (fun w : Ω × Ω ↦ w.2.1 l) q :=
          (contDiff_apply ℝ
            (fun _ : Fin K ↦ Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) l).contDiffAt.comp
            q (contDiffAt_fst.comp q contDiffAt_snd)
        rw [htr_eq]
        exact htr_clm.contDiff.contDiffAt.comp q (((hinv_l.mul hh1_l).mul hinv_l).mul hξ_l)
      · have hh2_r : ContDiffAt ℝ 1
            (fun w : Ω × Ω ↦ -(riemHessPenalized β ζ Ψ x w.1.1 w.1.2 w.2.1 w.2.2).2 r) q :=
          ((contDiff_apply ℝ (fun _ : Fin (K - 1) ↦ ℝ) r).contDiffAt.comp q
            (contDiffAt_snd.comp q hhess_cd)).neg
        have hξ_r : ContDiffAt ℝ 1 (fun w : Ω × Ω ↦ w.2.2 r) q :=
          (contDiff_apply ℝ (fun _ : Fin (K - 1) ↦ ℝ) r).contDiffAt.comp q
            (contDiffAt_snd.comp q contDiffAt_snd)
        exact hh2_r.mul hξ_r
    exact hquad_cd.continuousAt.continuousWithinAt
  set ε_q : ℝ := (1 / 2 : ℝ) * (μH * c_n ^ 2)
  have hεq_pos : 0 < ε_q := by positivity
  obtain ⟨δ_q, hδq_pos, hqForm_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((hK₀_compact.prod hSunit_compact).uniformContinuousOn_of_continuous hqForm_cont)
      ε_q hεq_pos
  set r₀ : ℝ := min r_a (δ_q / 2)
  have hr₀_pos : 0 < r₀ := lt_min hra_pos (half_pos hδq_pos)
  set μ₀ : ℝ := ε_q / C_n ^ 2
  have hμ₀_pos : 0 < μ₀ := by positivity
  refine ⟨C_l, B_S, B_η, r₀, c_n, C_n, μ₀,
    hCl_pos, hr₀_pos, hcn_pos, hCn_pos, hμ₀_pos, hSStar_mem, ?_⟩
  intro θ hθ_pd hθ_ball
  have hθ_ball_ra : θ ∈ Metric.closedBall (SStar, ηStar) r_a :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hθ_ball
  have hθ_K₀ : θ ∈ K₀ := hball_sub_K₀ θ hθ_pd hθ_ball_ra
  refine ⟨hθ_K₀, fun ξS ξη hξS ↦ hnorm_equiv θ hθ_K₀ ξS ξη hξS, fun ξS ξη hξS ↦ ?_⟩
  by_cases hξ0 : (ξS, ξη) = 0
  · have hξS0 : ξS = 0 := congrArg Prod.fst hξ0
    have hξη0 : ξη = 0 := congrArg Prod.snd hξ0
    subst hξS0; subst hξη0
    simp [riemNorm_def, riemInner_def, spdInner_def]
  · have hξ_pos : 0 < ‖(ξS, ξη)‖ := norm_pos_iff.mpr hξ0
    set c : ℝ := ‖(ξS, ξη)‖
    set u : Ω := c⁻¹ • (ξS, ξη)
    have hu_unit : u ∈ S_unit := by
      refine ⟨fun j ↦ (hξS j).smul c⁻¹, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
    have hdist_q : dist (θ, u) ((SStar, ηStar), u) < δ_q := by
      rw [dist_eq_norm]
      have hsub : (θ, u) - ((SStar, ηStar), u) = (θ - (SStar, ηStar), 0) := by ext <;> simp
      rw [hsub, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have hle := Metric.mem_closedBall.mp hθ_ball
      rw [dist_eq_norm] at hle
      exact lt_of_le_of_lt (le_trans hle (min_le_right _ _)) (half_lt_self hδq_pos)
    have hq_diff := hqForm_unif (θ, u) ⟨hθ_K₀, hu_unit⟩ ((SStar, ηStar), u)
      ⟨hSStar_mem, hu_unit⟩ hdist_q
    rw [Real.dist_eq, abs_lt] at hq_diff
    have hqStar_ge : 2 * ε_q ≤ qForm ((SStar, ηStar), u) := by
      have h1 := hnondeg u.1 u.2 hu_unit.1
      have h2 := (hnorm_equiv (SStar, ηStar) hSStar_mem u.1 u.2 hu_unit.1).1
      rw [hu_unit.2, mul_one] at h2
      have h3 : c_n ^ 2 ≤ riemNorm SStar u.1 u.2 ^ 2 := by
        have hnn : 0 ≤ riemNorm SStar u.1 u.2 := by
          rw [riemNorm_def]; exact Real.sqrt_nonneg _
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg hcn_pos.le, abs_of_nonneg hnn])
      dsimp only [qForm, ε_q] at h1 ⊢
      nlinarith
    have hqu_ge : ε_q ≤ qForm (θ, u) := by linarith only [hq_diff.1, hqStar_ge]
    have hhess_smul := riemHessPenalized_smul β ζ Ψ x θ.1 θ.2 c u.1 u.2
    have hξS_eq : ξS = c • u.1 := by
      simp only [u, Prod.smul_fst, smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    have hξη_eq : ξη = c • u.2 := by
      simp only [u, Prod.smul_snd, smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    have hscale : qForm (θ, (ξS, ξη)) = c ^ 2 * qForm (θ, u) := by
      dsimp only [qForm]
      conv_lhs => rw [hξS_eq, hξη_eq]
      rw [hhess_smul]
      simp only [riemInner_def, spdInner_def, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.mul_sum]
      refine congrArg₂ (fun a b : ℝ ↦ a + b)
        (Finset.sum_congr rfl fun l _ ↦ ?_)
        (Finset.sum_congr rfl fun r _ ↦ by ring)
      have hmat : (θ.1 l)⁻¹ * -(c • (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 l) *
          (θ.1 l)⁻¹ * (c • u.1 l) =
          (c * c) • ((θ.1 l)⁻¹ * -(riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 l *
            (θ.1 l)⁻¹ * u.1 l) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hmat, Matrix.trace_smul, smul_eq_mul]
      ring
    have hriem_le : riemNorm θ.1 ξS ξη ^ 2 ≤ C_n ^ 2 * c ^ 2 := by
      have h1 : riemNorm θ.1 ξS ξη ≤ C_n * c := (hnorm_equiv θ hθ_K₀ ξS ξη hξS).2
      have hnn : 0 ≤ riemNorm θ.1 ξS ξη := by
        rw [riemNorm_def]; exact Real.sqrt_nonneg _
      have habs_le : |riemNorm θ.1 ξS ξη| ≤ |C_n * c| := by
        rwa [abs_of_nonneg hnn, abs_of_nonneg (mul_nonneg hCn_pos.le (norm_nonneg (ξS, ξη)))]
      have hsq := sq_le_sq.mpr habs_le
      linarith only [hsq, (show (C_n * c) ^ 2 = C_n ^ 2 * c ^ 2 by ring)]
    have hμ₀_mul : μ₀ * (C_n ^ 2 * c ^ 2) = ε_q * c ^ 2 := by
      dsimp only [μ₀]; field_simp [(sq_pos_of_pos hCn_pos).ne']
    dsimp only [qForm] at hscale ⊢
    rw [hscale]
    nlinarith only [hqu_ge, hriem_le, hμ₀_mul, hμ₀_pos, hεq_pos, sq_nonneg c]


end Papers.arxiv_2104_14957
