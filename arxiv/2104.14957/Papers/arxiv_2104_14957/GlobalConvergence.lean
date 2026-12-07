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

public import Papers.arxiv_2104_14957.RTRStepBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Global Convergence of the Riemannian Newton Trust-Region Method (Theorem 5)

Establishes **Theorem 5** (`\label{Th:global_conv_Lhatpen}`, `Chapters/RNTR.tex`, eq. (11)):
global convergence
$\lim_{t \to \infty} \mathrm{grad} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t) = 0$
for Algorithm 1 (`IsRTRSequence`).

## Main declarations

- `tendsto_riemGradPenalized_norm_zero_of_isRTRSequence`: Riemannian norm global convergence
  $\lim_{t \to \infty}
  \|\mathrm{grad}\, \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t)\|_{\theta^t} = 0$.
- `tendsto_riemGradPenalized_zero_of_isRTRSequence`: vector-valued global convergence
  $\lim_{t \to \infty} \mathrm{grad}\, \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t) = 0$.

## Source correspondence

- `Chapters/RNTR.tex` (`\label{Th:global_conv_Lhatpen}`, eq. (11)):
  `tendsto_riemGradPenalized_norm_zero_of_isRTRSequence`,
  `tendsto_riemGradPenalized_zero_of_isRTRSequence`.
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### Global Convergence of RTR (Theorem 5) -/

section GlobalConvergence

/-- **Theorem 5** (`\label{Th:global_conv_Lhatpen}`, `Chapters/RNTR.tex`, lines 42–153):
Consider the penalized reformulated objective $\hat{\mathcal{L}}_{\mathrm{pen}}$ with $K \ge 1$,
$\Psi \succ 0$, $\rho, \beta, \zeta > 0$. Assume there exist $\epsilon > 0$ and $C > 0$ such that
$\alpha_j^t > \epsilon$ and $\|S_j^t\| \le \tau^t \|\Psi\|$ with $0 < \tau^t < C$ for all
iterations $t = 0, 1, \dots$. Then for any sequence of iterates $\theta^t = (S^t, \eta^t)$ generated
by Algorithm 1 (`IsRTRSequence`, with standard trust-region threshold ordering
$\rho' < \omega_1 < 1$) to minimize $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$,
$$\lim_{t \to \infty}
  \left\|\mathrm{grad}\, \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t)\right\|_{\theta^t}
  = 0.$$ -/
theorem tendsto_riemGradPenalized_norm_zero_of_isRTRSequence {d K m : ℕ} (hK : 1 ≤ K)
    {p : RTRParams} (homega1_gt : p.rhoPrime < p.omega1) (homega1_lt : p.omega1 < 1)
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΨ : Ψ.PosDef) (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 < ζ)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hα : ∀ (t : ℕ) (j : Fin K), ε < softmaxWeight (ηSeq t) j)
    {τSeq : ℕ → ℝ} (hτ_pos : ∀ t : ℕ, 0 < τSeq t) (hτ_lt : ∀ t : ℕ, τSeq t < C)
    (hS_bound : ∀ (t : ℕ) (j : Fin K), ‖SSeq t j‖ ≤ τSeq t * ‖Ψ‖) :
    Tendsto
      (fun t ↦
        let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
        riemNorm (SSeq t) g.1 g.2)
      atTop (𝓝 0) := by
  have : NeZero K := ⟨by omega⟩
  have hS : ∀ t, IsReformulatedParam (SSeq t) := fun t ↦ (hrtr.2.2 t).1
  obtain ⟨C_l, hCl_pos, hCl⟩ :=
    exists_minEigenvalue_lower_bound_of_isRTRSequence hK hΨ hρ hβ hζ.le hrtr
  set B_S : ℝ := C * ‖Ψ‖
  have hBS_nonneg : 0 ≤ B_S := mul_nonneg hC.le (norm_nonneg Ψ)
  set B_η : ℝ := |Real.log ε|
  set K₀ := rtrIterateRegion d K C_l B_S B_η
  have hK₀_compact : IsCompact K₀ := isCompact_rtrIterateRegion d K C_l B_S B_η
  have hmem_K₀ : ∀ t : ℕ, (SSeq t, ηSeq t) ∈ K₀ := by
    intro t
    change (∀ j, (SSeq t j)ᵀ = SSeq t j) ∧ _
    refine ⟨fun j ↦ (hS t j).isHermitian.eq, fun j v ↦ ?_, fun j ↦ ?_, ?_⟩
    · exact (minEigenvalue_ge_iff_quadratic_ge (hS t j) C_l).mp (hCl t j) v
    · have hτ_nonneg : 0 ≤ τSeq t := (hτ_pos t).le
      exact le_trans (hS_bound t j)
        (mul_le_mul_of_nonneg_right (by linarith [hτ_lt t, hτ_nonneg]) (norm_nonneg Ψ))
    · exact abs_eta_le_of_softmaxWeight_gt hε (hα t)
  obtain ⟨U_upper, hU_upper⟩ := penalizedLogLik_le_upperBound hK hΨ hρ hβ hζ.le x
  obtain ⟨c_n, C_n, hcn_pos, hCn_pos, hnorm_equiv⟩ :=
    norm_equiv_on_rtrIterateRegion (d := d) (K := K) (B_S := B_S) (B_η := B_η) hK hCl_pos
  let F : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) → ℝ :=
    fun θ ↦ -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2
  let Φ : (((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
           ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))) → ℝ :=
    fun q ↦ F (expRetraction q.1.1 q.1.2 q.2.1 q.2.2)
  have hΦ_contDiff : ∀ q : (((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
      ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ))),
      IsReformulatedParam q.1.1 → IsTangentVec q.2.1 → ContDiffAt ℝ 2 Φ q := by
    intro q hq1 hq2
    have hret_pd : IsReformulatedParam (expRetraction q.1.1 q.1.2 q.2.1 q.2.2).1 :=
      posDef_expRetraction hq1 q.1.2 hq2 q.2.2
    have hF_cd : ContDiffAt ℝ 2 F (expRetraction q.1.1 q.1.2 q.2.1 q.2.2) :=
      ((contDiffAt_penalizedLogLik hK ρ β ζ Ψ x hret_pd).of_le
        (by decide : (2 : WithTop ℕ∞) ≤ 3)).neg
    exact ContDiffAt.comp (g := F) q hF_cd ((contDiffAt_expRetraction hq1).of_le
      (by decide : (2 : WithTop ℕ∞) ≤ 3))
  have hex_hNorm : ∃ M_H : ℝ, 1 ≤ M_H ∧
      ∀ θ ∈ K₀, riemHessOpNorm β ζ Ψ x θ.1 θ.2 + 1 ≤ M_H := by
    have hnorm_cont := continuousOn_riemHessPenalized_norm hK β ζ Ψ x K₀
      (fun _ hθ ↦ isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ)
    obtain ⟨B_H, hBH⟩ := ((hK₀_compact.prod (isCompact_closedBall 0 1)).image_of_continuousOn
      hnorm_cont).bddAbove
    set M_Hn : ℝ := max B_H 0
    have hMHn_nonneg : 0 ≤ M_Hn := le_max_right _ _
    refine ⟨M_Hn / c_n + 1, by linarith [div_nonneg hMHn_nonneg hcn_pos.le], fun θ hθ ↦ ?_⟩
    suffices hle : riemHessOpNorm β ζ Ψ x θ.1 θ.2 ≤ M_Hn / c_n by linarith
    rw [riemHessOpNorm_def]
    refine csSup_le ⟨0, 0, 0, fun _ ↦ Matrix.isSymm_zero, ?_, ?_⟩ ?_
    · simp [riemNorm_def, riemInner_def, spdInner_def]
    · simp [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def, hessCoeffA_def,
        hessTermC_def, fullEta_def, riemNorm_def, riemInner_def, spdInner_def]
    · rintro v ⟨ξS, ξη, htan, hriem_le, rfl⟩
      by_cases hξ0 : (ξS, ξη) = 0
      · have hξS0 : ξS = 0 := congrArg Prod.fst hξ0
        have hξη0 : ξη = 0 := congrArg Prod.snd hξ0
        subst hξS0; subst hξη0
        have : 0 ≤ M_Hn / c_n := div_nonneg hMHn_nonneg hcn_pos.le
        simpa [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def, hessCoeffA_def,
          hessTermC_def, fullEta_def, riemNorm_def, riemInner_def, spdInner_def]
      · have hc_pos : 0 < ‖(ξS, ξη)‖ := norm_pos_iff.mpr hξ0
        set c : ℝ := ‖(ξS, ξη)‖
        set u := c⁻¹ • (ξS, ξη)
        have hu_mem : u ∈ Metric.closedBall 0 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
        have hu_bound :
            (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2
             riemNorm θ.1 h.1 h.2) ≤ M_Hn :=
          le_trans (hBH ⟨⟨θ, u⟩, ⟨hθ, hu_mem⟩, rfl⟩) (le_max_left _ _)
        have hξS_eq : ξS = c • u.1 := by
          simp only [u, Prod.smul_fst, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
        have hξη_eq : ξη = c • u.2 := by
          simp only [u, Prod.smul_snd, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
        have hscale :
            (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
             riemNorm θ.1 h.1 h.2) =
            c * (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2
                 riemNorm θ.1 h.1 h.2) := by
          conv_lhs => rw [hξS_eq, hξη_eq]
          dsimp only
          rw [riemHessPenalized_smul β ζ Ψ x θ.1 θ.2 c u.1 u.2]
          simp only [riemNorm_def, riemInner_def, spdInner_def]
          have hinner_scale :
              (∑ j : Fin K, ((θ.1 j)⁻¹ * (c • (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j) *
                (θ.1 j)⁻¹ * (c • (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j)).trace +
               ∑ r : Fin (K - 1),
                c * (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).2 r *
                  (c * (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).2 r)) =
              c ^ 2 *
                (∑ j : Fin K, ((θ.1 j)⁻¹ * (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j *
                  (θ.1 j)⁻¹ * (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j).trace +
                 ∑ r : Fin (K - 1),
                  (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).2 r *
                    (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).2 r) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
              (Finset.sum_congr rfl fun r _ ↦ by ring)
            have hmat : (θ.1 j)⁻¹ * (c • (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j) *
                (θ.1 j)⁻¹ * (c • (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j) =
                (c * c) • ((θ.1 j)⁻¹ * (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j *
                  (θ.1 j)⁻¹ * (riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2).1 j) := by
              ext a b
              simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
                Finset.sum_congr rfl fun s _ ↦ by ring
            rw [hmat, Matrix.trace_smul, smul_eq_mul]
            ring
          rw [hinner_scale, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
        dsimp only at hscale ⊢
        rw [hscale]
        have hc_le : c ≤ 1 / c_n := by
          have h1 := (hnorm_equiv θ hθ ξS ξη htan).1
          exact (le_div_iff₀' hcn_pos).mpr (le_trans h1 hriem_le)
        calc c * (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2; riemNorm θ.1 h.1 h.2)
            ≤ (1 / c_n) * M_Hn :=
              mul_le_mul hc_le hu_bound (by rw [riemNorm_def]; exact Real.sqrt_nonneg _)
                (div_nonneg zero_le_one hcn_pos.le)
          _ = M_Hn / c_n := by ring
  obtain ⟨M_H, hMH_ge1, hMH_bound⟩ := hex_hNorm
  have hhess_cont := continuousOn_riemHessPenalized hK β ζ Ψ x K₀
    (fun _ hθ ↦ isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ)
  obtain ⟨B_H2, hBH2⟩ := ((hK₀_compact.prod (isCompact_closedBall 0 1)).image_of_continuousOn
    hhess_cont).bddAbove
  set M_H2 : ℝ := max B_H2 0
  have hMH2_nonneg : 0 ≤ M_H2 := le_max_right _ _
  have hhess_quad_bound : ∀ θ ∈ K₀,
      ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
        let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
        |riemInner θ.1 (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη| ≤ M_H2 * ‖(ξS, ξη)‖ ^ 2 := by
    intro θ hθ ξS ξη
    by_cases hξ0 : (ξS, ξη) = 0
    · have hξS0 : ξS = 0 := congrArg Prod.fst hξ0
      have hξη0 : ξη = 0 := congrArg Prod.snd hξ0
      subst hξS0; subst hξη0
      simp [riemInner_def, spdInner_def]
    · have hnorm_pos : 0 < ‖(ξS, ξη)‖ := norm_pos_iff.mpr hξ0
      set c : ℝ := ‖(ξS, ξη)‖
      set u := c⁻¹ • (ξS, ξη)
      have hu_mem : u ∈ Metric.closedBall 0 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      have hu_in_img :
          (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2
           |riemInner θ.1 (fun l ↦ -h.1 l) u.1 (fun r ↦ -h.2 r) u.2|) ∈
          (fun q : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
                   ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
            let h := riemHessPenalized β ζ Ψ x q.1.1 q.1.2 q.2.1 q.2.2
            |riemInner q.1.1 (fun l ↦ -h.1 l) q.2.1 (fun r ↦ -h.2 r) q.2.2|) ''
          (K₀ ×ˢ Metric.closedBall 0 1) :=
        ⟨⟨θ, u⟩, ⟨hθ, hu_mem⟩, rfl⟩
      have hu_bound :
          (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2
           |riemInner θ.1 (fun l ↦ -h.1 l) u.1 (fun r ↦ -h.2 r) u.2|) ≤ M_H2 :=
        le_trans (hBH2 hu_in_img) (le_max_left _ _)
      have hhess_smul := riemHessPenalized_smul β ζ Ψ x θ.1 θ.2 c u.1 u.2
      have hlin_scale :
          (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
           riemInner θ.1 (fun l ↦ -h.1 l) ξS (fun r ↦ -h.2 r) ξη) =
          c ^ 2 *
          (let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 u.1 u.2
           riemInner θ.1 (fun l ↦ -h.1 l) u.1 (fun r ↦ -h.2 r) u.2) := by
        have hξS_eq : ξS = c • u.1 := by
          simp only [u, Prod.smul_fst, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        have hξη_eq : ξη = c • u.2 := by
          simp only [u, Prod.smul_snd, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        conv_lhs => rw [hξS_eq, hξη_eq]
        dsimp only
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
      dsimp only at hlin_scale ⊢
      rw [hlin_scale, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hu_bound (sq_nonneg _)
  choose r1Fn M1Fn hr1Pos hM1Nonneg hLip1 using fun θ : K₀ ↦
    local_c2_lipschitz (hΦ_contDiff (θ.1, 0)
      (isReformulatedParam_of_mem_rtrIterateRegion hCl_pos θ.2) (fun _ ↦ Matrix.isSymm_zero))
  have hcov : K₀ ⊆ ⋃ θ : K₀, Metric.ball θ.1 (r1Fn θ / 2) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr1Pos ⟨z, hz⟩))⟩
  obtain ⟨sFin, hsFin⟩ := hK₀_compact.elim_finite_subcover
    (fun θ : K₀ ↦ Metric.ball θ.1 (r1Fn θ / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hsFin_ne : sFin.Nonempty := by
    have h0 := hsFin (hmem_K₀ 0)
    rw [Set.mem_iUnion₂] at h0
    obtain ⟨θi, hθi, _⟩ := h0
    exact ⟨θi, hθi⟩
  let r_min : ℝ := sFin.inf' hsFin_ne (fun θ ↦ r1Fn θ / 2)
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun θ _ ↦ half_pos (hr1Pos θ)
  let M1_max : ℝ := sFin.sup' hsFin_ne M1Fn
  have hM1_nonneg : 0 ≤ M1_max := le_trans (hM1Nonneg hsFin_ne.choose)
    (Finset.le_sup' M1Fn hsFin_ne.choose_spec)
  set L_mod : ℝ := (M1_max + (1 / 2 : ℝ) * M_H2) / c_n ^ 2 + 1
  have hLmod_pos : 0 < L_mod := by positivity
  have hmodel_err : ∀ θ ∈ K₀,
      ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
        IsTangentVec ξS → riemNorm θ.1 ξS ξη < c_n * r_min →
        let g := riemGradPenalized ρ β ζ Ψ x θ.1 θ.2
        let h := riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη
        let fCur := -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2
        let ms := rtrQuadModel fCur θ.1 (fun l ↦ -g.1 l) (fun l ↦ -h.1 l) ξS
          (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) ξη
        let nextCand := expRetraction θ.1 θ.2 ξS ξη
        let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
        |fNext - ms| ≤ L_mod * riemNorm θ.1 ξS ξη ^ 2 := by
    intro θ hθ ξS ξη hξS hnorm_lt
    have hξ_norm_lt : ‖(ξS, ξη)‖ < r_min := by
      have h1 := (hnorm_equiv θ hθ ξS ξη hξS).1
      nlinarith
    have hcov_θ := hsFin hθ
    rw [Set.mem_iUnion₂] at hcov_θ
    obtain ⟨θi, hθi_mem, hθ_in_ball⟩ := hcov_θ
    have hr_le1 : r_min ≤ r1Fn θi / 2 := Finset.inf'_le _ hθi_mem
    have hM_le1 : M1Fn θi ≤ M1_max := Finset.le_sup' M1Fn hθi_mem
    have hθ_dist : ‖θ - θi.1‖ < r1Fn θi / 2 := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hθ_in_ball
    have hθ_pd : IsReformulatedParam θ.1 := isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ
    have hF_fderiv : HasFDerivAt F
        (-fderiv ℝ (fun p ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2) θ) θ :=
      ((contDiffAt_penalizedLogLik hK ρ β ζ Ψ x hθ_pd).differentiableAt (by decide)).hasFDerivAt.neg
    have hR0_fderiv : HasFDerivAt (fun w ↦ expRetraction θ.1 θ.2 w.1 w.2)
        (ContinuousLinearMap.id ℝ _) 0 :=
      hasFDerivAt_expRetraction_zero hθ_pd θ.2
    have hΦ0_fderiv : HasFDerivAt (fun w ↦ Φ (θ, w))
        ((-fderiv ℝ (fun p ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2) θ).comp
          (ContinuousLinearMap.id ℝ _)) 0 := by
      have heq : (fun w ↦ Φ (θ, w)) = F ∘ (fun w ↦ expRetraction θ.1 θ.2 w.1 w.2) := rfl
      rw [heq]
      have h0_eq : expRetraction θ.1 θ.2 0 0 = θ := by
        ext <;> simp [expRetraction_def, NormedSpace.exp_zero]
      have hF0 : HasFDerivAt F (-fderiv ℝ (fun p ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2) θ)
          ((fun w : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
            expRetraction θ.1 θ.2 w.1 w.2) 0) := by
        simp only [Prod.fst_zero, Prod.snd_zero]
        rw [h0_eq]
        exact hF_fderiv
      exact HasFDerivAt.comp 0 hF0 hR0_fderiv
    let ξ := (ξS, ξη)
    let L0 : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) →L[ℝ] ℝ :=
      (-fderiv ℝ (fun p ↦ penalizedLogLik ρ β ζ Ψ x p.1 p.2) θ).comp
        (ContinuousLinearMap.id ℝ _)
    have hgrad_inner : L0 ξ =
        riemInner θ.1 (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l) ξS
          (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r) ξη := by
      simp only [L0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, neg_apply]
      rw [← riemInner_riemGradPenalized_eq_fderiv hK ρ β ζ Ψ x hθ_pd θ.2 ξS ξη]
      simp only [riemInner_def, spdInner_def, mul_neg, neg_mul, Matrix.trace_neg,
        Finset.sum_neg_distrib]
      ring
    let ψ : ℝ → ℝ := fun t ↦ Φ (θ, t • ξ) - t * L0 ξ
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ ((fderiv ℝ Φ (θ, t • ξ)) (0, ξ) - L0 ξ) t := by
      intro t ht
      have ht_tan : IsTangentVec (t • ξ).1 := fun j ↦ (hξS j).smul t
      have hΦ_diff_t : DifferentiableAt ℝ Φ (θ, t • ξ) :=
        (hΦ_contDiff (θ, t • ξ) hθ_pd ht_tan).differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
      have hline : HasDerivAt (fun s : ℝ ↦ (θ, s • ξ)) (0, ξ) t := by
        have h2 := by simpa only [one_smul] using (hasDerivAt_id' t).smul_const ξ
        have h3 := ((hasDerivAt_const t θ).hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
        rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul] at h3
        exact h3
      exact (hΦ_diff_t.hasFDerivAt.comp_hasDerivAt t hline).sub
        (by simpa only [one_mul] using (hasDerivAt_id' t).mul_const (L0 ξ))
    have hψ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(fderiv ℝ Φ (θ, t • ξ)) (0, ξ) - L0 ξ‖ ≤ M1_max * ‖ξ‖ ^ 2 := by
      intro t ht
      let z0 : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) := 0
      have ht_ball : (θ, t • ξ) ∈ Metric.ball (θi.1, z0) (r1Fn θi) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (θ, t • ξ) - (θi.1, z0) = (θ - θi.1, t • ξ) := by ext <;> simp [z0]
        rw [hsub, Prod.norm_def, max_lt_iff]
        refine ⟨lt_trans hθ_dist (half_lt_self (hr1Pos θi)), ?_⟩
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        have h1 : t * ‖ξ‖ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg ξ)
        have hr_pos := hr1Pos θi
        linarith only [h1, hξ_norm_lt, hr_le1, hr_pos]
      have h0_ball : (θ, z0) ∈ Metric.ball (θi.1, z0) (r1Fn θi) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (θ, z0) - (θi.1, z0) = (θ - θi.1, z0) := by ext <;> simp [z0]
        rw [hsub, Prod.norm_def, max_lt_iff]
        exact ⟨lt_trans hθ_dist (half_lt_self (hr1Pos θi)), by simp [z0, hr1Pos θi]⟩
      have hL0_eq : L0 ξ = (fderiv ℝ Φ (θ, z0)) (z0, ξ) := by
        have hline0 :
            HasFDerivAt
              (fun w : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) ↦
                (θ, w))
              (ContinuousLinearMap.inr ℝ _ _) z0 := hasFDerivAt_prodMk_right θ z0
        have hcomp0 := ((hΦ_contDiff (θ, z0) hθ_pd (fun _ ↦ Matrix.isSymm_zero)).differentiableAt
          (by decide : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp z0 hline0
        exact DFunLike.congr_fun (hΦ0_fderiv.unique hcomp0) ξ
      rw [hL0_eq, ← sub_apply]
      have hop := ContinuousLinearMap.le_opNorm
        (fderiv ℝ Φ (θ, t • ξ) - fderiv ℝ Φ (θ, z0)) (z0, ξ)
      have hlip := hLip1 θi (θ, z0) h0_ball (θ, t • ξ) ht_ball
      have hdiff_sub : (θ, t • ξ) - (θ, z0) = (0, t • ξ) := by ext <;> simp [z0]
      have hnorm_sub : ‖(θ, t • ξ) - (θ, z0)‖ ≤ ‖ξ‖ := by
        rw [hdiff_sub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
          Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg ξ) ht.2
      have hnorm_0ξ : ‖(z0, ξ)‖ = ‖ξ‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg ξ)]
      rw [hnorm_0ξ] at hop
      have hM_mul : M1Fn θi * ‖(θ, t • ξ) - (θ, z0)‖ ≤ M1_max * ‖ξ‖ :=
        mul_le_mul hM_le1 hnorm_sub (norm_nonneg _) hM1_nonneg
      exact le_trans hop
        (le_trans (mul_le_mul_of_nonneg_right (le_trans hlip hM_mul) (norm_nonneg ξ))
          (by ring_nf; exact le_rfl))
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hψ_deriv t ht).hasDerivWithinAt) hψ_bound
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simp only [ψ, one_smul, zero_smul, one_mul, zero_mul, sub_zero, Real.norm_eq_abs,
      abs_one, mul_one] at hmvt
    have hΦ0_eq : Φ (θ, 0) = F θ := by
      simp [Φ, F, expRetraction_def, NormedSpace.exp_zero]
    rw [hΦ0_eq, hgrad_inner] at hmvt
    have hh_bound := hhess_quad_bound θ hθ ξS ξη
    simp only [rtrQuadModel_def] at hmvt ⊢
    dsimp only [Φ, F] at hmvt ⊢
    have htri : |-penalizedLogLik ρ β ζ Ψ x (expRetraction θ.1 θ.2 ξS ξη).1
          (expRetraction θ.1 θ.2 ξS ξη).2 -
        (-penalizedLogLik ρ β ζ Ψ x θ.1 θ.2 +
          riemInner θ.1 (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l) ξS
            (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r) ξη +
          (1 / 2 : ℝ) *
            riemInner θ.1 (fun l ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l) ξS
              (fun r ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r) ξη)| ≤
        |-penalizedLogLik ρ β ζ Ψ x (expRetraction θ.1 θ.2 ξS ξη).1
            (expRetraction θ.1 θ.2 ξS ξη).2 -
          -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2 -
          riemInner θ.1 (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l) ξS
            (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r) ξη| +
        (1 / 2 : ℝ) *
          |riemInner θ.1 (fun l ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l) ξS
            (fun r ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r) ξη| := by
      have hrew : ∀ a b c d : ℝ, a - (b + c + (1 / 2 : ℝ) * d) = (a - b - c) - (1 / 2 : ℝ) * d :=
        fun a b c d ↦ by ring
      rw [hrew]
      calc |( _ ) - (1 / 2 : ℝ) * _| ≤ |_| + |(1 / 2 : ℝ) * _| := abs_sub _ _
        _ = |_| + (1 / 2 : ℝ) * |_| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hnorm_sq_le : (M1_max + (1 / 2 : ℝ) * M_H2) * ‖(ξS, ξη)‖ ^ 2 ≤
        L_mod * riemNorm θ.1 ξS ξη ^ 2 := by
      have hcn_sq : c_n ^ 2 * ‖(ξS, ξη)‖ ^ 2 ≤ riemNorm θ.1 ξS ξη ^ 2 := by
        have h1 := (hnorm_equiv θ hθ ξS ξη hξS).1
        have h2 : (c_n * ‖(ξS, ξη)‖) ^ 2 ≤ riemNorm θ.1 ξS ξη ^ 2 :=
          sq_le_sq.mpr (by
            rwa [abs_of_nonneg (mul_nonneg hcn_pos.le (norm_nonneg _)),
              abs_of_nonneg (by rw [riemNorm_def]; exact Real.sqrt_nonneg _)])
        linarith only [h2, (show (c_n * ‖(ξS, ξη)‖) ^ 2 = c_n ^ 2 * ‖(ξS, ξη)‖ ^ 2 by ring)]
      have hcn_ne : c_n ^ 2 ≠ 0 := (sq_pos_of_pos hcn_pos).ne'
      have hdiv_eq : ((M1_max + (1 / 2 : ℝ) * M_H2) / c_n ^ 2) * (c_n ^ 2 * ‖(ξS, ξη)‖ ^ 2) =
          (M1_max + (1 / 2 : ℝ) * M_H2) * ‖(ξS, ξη)‖ ^ 2 := by
        field_simp [hcn_ne]
      dsimp only [L_mod]
      have hcoeff_nonneg : 0 ≤ (M1_max + (1 / 2 : ℝ) * M_H2) / c_n ^ 2 :=
        div_nonneg (by linarith only [hM1_nonneg, hMH2_nonneg]) (sq_nonneg c_n)
      have hmul_le : ((M1_max + (1 / 2 : ℝ) * M_H2) / c_n ^ 2) * (c_n ^ 2 * ‖(ξS, ξη)‖ ^ 2) ≤
          ((M1_max + (1 / 2 : ℝ) * M_H2) / c_n ^ 2) * riemNorm θ.1 ξS ξη ^ 2 :=
        mul_le_mul_of_nonneg_left hcn_sq hcoeff_nonneg
      have hsq_nonneg : 0 ≤ riemNorm θ.1 ξS ξη ^ 2 := sq_nonneg _
      nlinarith only [hdiv_eq, hmul_le, hsq_nonneg]
    have hmvt' : |-penalizedLogLik ρ β ζ Ψ x (expRetraction θ.1 θ.2 ξS ξη).1
          (expRetraction θ.1 θ.2 ξS ξη).2 -
        -penalizedLogLik ρ β ζ Ψ x θ.1 θ.2 -
        riemInner θ.1 (fun l ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).1 l) ξS
          (fun r ↦ -(riemGradPenalized ρ β ζ Ψ x θ.1 θ.2).2 r) ξη| ≤
        M1_max * ‖(ξS, ξη)‖ ^ 2 := by
      dsimp only [ξ] at hmvt
      have habc : ∀ a b c : ℝ, |a - b - c| = |a - c - b| := fun a b c ↦ by ring_nf
      rwa [habc] at hmvt
    have hh_bound' : |riemInner θ.1 (fun l ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).1 l) ξS
        (fun r ↦ -(riemHessPenalized β ζ Ψ x θ.1 θ.2 ξS ξη).2 r) ξη| ≤
        M_H2 * ‖(ξS, ξη)‖ ^ 2 := hh_bound
    linarith only [hmvt', hh_bound', htri, hnorm_sq_le]
  let gnorm : ℕ → ℝ := fun t ↦
    let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
    riemNorm (SSeq t) g.1 g.2
  by_contra hnot_tendsto
  rw [Metric.tendsto_atTop] at hnot_tendsto
  push Not at hnot_tendsto
  obtain ⟨εg, hεg_pos, hinf_ge⟩ := hnot_tendsto
  simp only [Real.dist_eq, sub_zero] at hinf_ge
  have hinf_ge' : ∀ N : ℕ, ∃ t ≥ N, εg ≤ gnorm t := by
    intro N
    obtain ⟨t, htN, ht⟩ := hinf_ge N
    refine ⟨t, htN, ?_⟩
    dsimp only [gnorm] at ht ⊢
    simp only [riemNorm_def] at ht ⊢
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  have hgnorm_cont := continuousOn_riemGradPenalized_norm hK ρ β ζ Ψ x K₀
    (fun _ hθ ↦ isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ)
  obtain ⟨δ_eucl, hδ_eucl_pos, hgnorm_unif_eucl⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK₀_compact.uniformContinuousOn_of_continuous hgnorm_cont)
      (εg / 2) (half_pos hεg_pos)
  have hret_cont : ContinuousOn
      (fun q : ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ×
               ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) ↦
        expRetraction q.1.1 q.1.2 q.2.1 q.2.2) (K₀ ×ˢ Metric.closedBall 0 1) := by
    intro q hq
    exact ((contDiffAt_expRetraction
      (isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hq.1)).continuousAt).continuousWithinAt
  obtain ⟨δ_ret, hδ_ret_pos, hret_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((hK₀_compact.prod (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous hret_cont)
      δ_eucl hδ_eucl_pos
  set δ_g : ℝ := c_n * min (δ_ret / 2) 1
  have hδg_pos : 0 < δ_g := mul_pos hcn_pos (lt_min (half_pos hδ_ret_pos) zero_lt_one)
  have hg_norm_unif : ∀ t : ℕ,
      (SSeq (t + 1), ηSeq (t + 1)) =
        expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t) →
      riemNorm (SSeq t) (sSSeq t) (sηSeq t) ≤ δ_g →
      |gnorm (t + 1) - gnorm t| ≤ εg / 2 := by
    intro t hstep_acc hsnorm_le
    have hξ_le : ‖(sSSeq t, sηSeq t)‖ ≤ min (δ_ret / 2) 1 := by
      have h1 := (hnorm_equiv (SSeq t, ηSeq t) (hmem_K₀ t) (sSSeq t) (sηSeq t)
        (hrtr.2.2 t).2.1).1
      nlinarith
    have hq1_mem : ((SSeq t, ηSeq t), (sSSeq t, sηSeq t)) ∈ K₀ ×ˢ Metric.closedBall 0 1 := by
      refine ⟨hmem_K₀ t, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans hξ_le (min_le_right _ _)
    let z0 : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ) := 0
    have hq0_mem : ((SSeq t, ηSeq t), z0) ∈ K₀ ×ˢ Metric.closedBall 0 1 :=
      ⟨hmem_K₀ t, Metric.mem_closedBall_self zero_le_one⟩
    have hdist_q :
        dist ((SSeq t, ηSeq t), (sSSeq t, sηSeq t)) ((SSeq t, ηSeq t), z0) < δ_ret := by
      rw [dist_eq_norm]
      have hsub :
          ((SSeq t, ηSeq t), (sSSeq t, sηSeq t)) - ((SSeq t, ηSeq t), z0) =
            (0, (sSSeq t, sηSeq t)) := by ext <;> simp [z0]
      rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact lt_of_le_of_lt (le_trans hξ_le (min_le_left _ _)) (half_lt_self hδ_ret_pos)
    have hdist_θ : dist (SSeq (t + 1), ηSeq (t + 1)) (SSeq t, ηSeq t) < δ_eucl := by
      have h0 : expRetraction (SSeq t) (ηSeq t) 0 0 = (SSeq t, ηSeq t) :=
        expRetraction_zero (SSeq t) (ηSeq t)
      have heq_dist : dist (SSeq (t + 1), ηSeq (t + 1)) (SSeq t, ηSeq t) =
          dist (expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t))
            (expRetraction (SSeq t) (ηSeq t) 0 0) :=
        congrArg₂ dist hstep_acc h0.symm
      rw [heq_dist]
      exact hret_unif ((SSeq t, ηSeq t), (sSSeq t, sηSeq t)) hq1_mem
        ((SSeq t, ηSeq t), (0 : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)))
        hq0_mem hdist_q
    have hdiff_lt := hgnorm_unif_eucl (SSeq (t + 1), ηSeq (t + 1)) (hmem_K₀ (t + 1))
      (SSeq t, ηSeq t) (hmem_K₀ t) hdist_θ
    rw [Real.dist_eq] at hdiff_lt
    exact hdiff_lt.le
  set p_half : ℝ := cCauchy * (εg / 2)
  have hphalf_pos : 0 < p_half := mul_pos hrtr.1 (half_pos hεg_pos)
  set δ_acc : ℝ := min ((εg / 2) / M_H)
    (min (c_n * r_min / 2) (((1 - p.omega1) * p_half) / L_mod))
  have hδacc_pos : 0 < δ_acc := by
    have h1 : 0 < (εg / 2) / M_H := div_pos (half_pos hεg_pos) (lt_of_lt_of_le zero_lt_one hMH_ge1)
    have h2 : 0 < c_n * r_min / 2 := half_pos (mul_pos hcn_pos hr_min_pos)
    have h3 : 0 < ((1 - p.omega1) * p_half) / L_mod :=
      div_pos (mul_pos (sub_pos.mpr homega1_lt) hphalf_pos) hLmod_pos
    exact lt_min h1 (lt_min h2 h3)
  set δ_b : ℝ := min δ_acc (δ_g / 2)
  have hδb_pos : 0 < δ_b := lt_min hδacc_pos (half_pos hδg_pos)
  have hstep_props := rtr_step_props hK homega1_gt homega1_lt hrtr hmem_K₀
    hcn_pos hr_min_pos hMH_ge1 hLmod_pos hεg_pos hMH_bound hmodel_err
  by_cases hfin_small : { t : ℕ | εg ≤ gnorm t ∧ deltaSeq t ≤ δ_b }.Finite
  · obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ t ≥ N₀, εg ≤ gnorm t → δ_b < deltaSeq t := by
      by_cases hemp : { t : ℕ | εg ≤ gnorm t ∧ deltaSeq t ≤ δ_b }.Nonempty
      · refine ⟨sSup { t : ℕ | εg ≤ gnorm t ∧ deltaSeq t ≤ δ_b } + 1, fun t ht hg ↦ ?_⟩
        by_contra hle
        have hmem : t ∈ { s : ℕ | εg ≤ gnorm s ∧ deltaSeq s ≤ δ_b } := ⟨hg, not_lt.mp hle⟩
        have hle_sup := le_csSup hfin_small.bddAbove hmem
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        refine ⟨0, fun t _ hg ↦ ?_⟩
        by_contra hle
        have hmem : t ∈ { s : ℕ | εg ≤ gnorm s ∧ deltaSeq s ≤ δ_b } := ⟨hg, not_lt.mp hle⟩
        rw [hemp] at hmem
        exact Set.notMem_empty t hmem
    have has_step_ascent : ∀ N : ℕ, ∃ t ≥ N,
        p.rhoPrime * p_half * δ_b ≤
          penalizedLogLik ρ β ζ Ψ x (SSeq (t + 1)) (ηSeq (t + 1)) -
            penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) := by
      intro N
      obtain ⟨t₀, ht₀_ge, hg_t₀⟩ := hinf_ge' (max N N₀)
      have ht₀_N : N ≤ t₀ := le_trans (le_max_left _ _) ht₀_ge
      have ht₀_N₀ : N₀ ≤ t₀ := le_trans (le_max_right _ _) ht₀_ge
      have hex_acc : ∃ k : ℕ,
          let g := riemGradPenalized ρ β ζ Ψ x (SSeq (t₀ + k)) (ηSeq (t₀ + k))
          let h := riemHessPenalized β ζ Ψ x (SSeq (t₀ + k)) (ηSeq (t₀ + k))
            (sSSeq (t₀ + k)) (sηSeq (t₀ + k))
          let fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq (t₀ + k)) (ηSeq (t₀ + k))
          let ms := rtrQuadModel fCur (SSeq (t₀ + k)) (fun l ↦ -g.1 l) (fun l ↦ -h.1 l)
            (sSSeq (t₀ + k)) (fun r ↦ -g.2 r) (fun r ↦ -h.2 r) (sηSeq (t₀ + k))
          let predRed := fCur - ms
          let nextCand := expRetraction (SSeq (t₀ + k)) (ηSeq (t₀ + k))
            (sSSeq (t₀ + k)) (sηSeq (t₀ + k))
          let fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
          let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
          p.rhoPrime < rhoT := by
        by_contra hall_rej
        push Not at hall_rej
        have hstay : ∀ k : ℕ,
            (SSeq (t₀ + k), ηSeq (t₀ + k)) = (SSeq t₀, ηSeq t₀) ∧
            deltaSeq (t₀ + k) ≤ (1 / 4 : ℝ) ^ k * deltaSeq t₀ := by
          intro k
          induction k with
          | zero => simp
          | succ m ihm =>
            have h1 := hall_rej m
            dsimp only at h1
            have hrej_m := not_lt.mp h1
            rcases hrtr.2.2 (t₀ + m) with ⟨_, _, _, _, hdelta_m, hnext_m⟩
            have hnext_eq : (SSeq (t₀ + (m + 1)), ηSeq (t₀ + (m + 1))) =
                (SSeq (t₀ + m), ηSeq (t₀ + m)) := by
              rw [← Nat.add_assoc, hnext_m]
              simp only [h1, ↓reduceIte]
            have hlt_om1 := lt_of_le_of_lt hrej_m homega1_gt
            have hdelta_succ : deltaSeq (t₀ + (m + 1)) = p.tau1 * deltaSeq (t₀ + m) := by
              rw [← Nat.add_assoc, hdelta_m]
              simp only [hlt_om1, ↓reduceIte]
            refine ⟨hnext_eq.trans ihm.1, ?_⟩
            rw [hdelta_succ, pow_succ']
            have hdelta_nonneg := (deltaSeq_pos_of_isRTRSequence hrtr (t₀ + m)).1.le
            nlinarith only [p.htau1_pos, p.htau1_le, ihm.2, hdelta_nonneg]
        have hgeom : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * deltaSeq t₀) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
            (by norm_num) (by norm_num)).mul_const (deltaSeq t₀)
        obtain ⟨k, hk⟩ := ((tendsto_order.mp hgeom).2 δ_b hδb_pos).exists
        have hg_k : gnorm (t₀ + k) = gnorm t₀ := by
          rcases Prod.mk.inj (hstay k).1 with ⟨h1, h2⟩
          dsimp only [gnorm]
          rw [h1, h2]
        have hdelta_gt := hN₀ (t₀ + k) (by omega) (hg_k ▸ hg_t₀)
        have hstay_k := (hstay k).2
        linarith only [hk, hdelta_gt, hstay_k]
      classical
      let k₀ := Nat.find hex_acc
      have hk₀_spec := Nat.find_spec hex_acc
      have hstay_k₀ : (SSeq (t₀ + k₀), ηSeq (t₀ + k₀)) = (SSeq t₀, ηSeq t₀) := by
        have haux : ∀ j ≤ k₀, (SSeq (t₀ + j), ηSeq (t₀ + j)) = (SSeq t₀, ηSeq t₀) := by
          intro j hj
          induction j with
          | zero => simp
          | succ m ihm =>
            have hnot_acc : ¬ (p.rhoPrime < _) :=
              Nat.find_min hex_acc (Nat.lt_of_succ_le hj)
            rcases hrtr.2.2 (t₀ + m) with ⟨_, _, _, _, _, hnext_m⟩
            have hnext_eq : (SSeq (t₀ + (m + 1)), ηSeq (t₀ + (m + 1))) =
                (SSeq (t₀ + m), ηSeq (t₀ + m)) := by
              rw [← Nat.add_assoc, hnext_m]
              simp only [hnot_acc, ↓reduceIte]
            exact hnext_eq.trans (ihm (Nat.le_of_succ_le hj))
        exact haux k₀ le_rfl
      have hg_k₀ : gnorm (t₀ + k₀) = gnorm t₀ := by
        rcases Prod.mk.inj hstay_k₀ with ⟨h1, h2⟩
        dsimp only [gnorm]
        rw [h1, h2]
      have hdelta_k₀ : δ_b < deltaSeq (t₀ + k₀) :=
        hN₀ (t₀ + k₀) (by omega) (hg_k₀ ▸ hg_t₀)
      have hprops := hstep_props (t₀ + k₀) (by linarith only [hg_k₀, hg_t₀, hεg_pos])
      have hasc := hprops.2.1 hk₀_spec
      have hmin_ge : δ_b ≤ min (deltaSeq (t₀ + k₀)) ((εg / 2) / M_H) :=
        le_min hdelta_k₀.le (le_trans (min_le_left _ _) (min_le_left _ _))
      have hmul_le : p.rhoPrime * p_half * δ_b ≤
          p.rhoPrime * p_half * min (deltaSeq (t₀ + k₀)) ((εg / 2) / M_H) :=
        mul_le_mul_of_nonneg_left hmin_ge (mul_nonneg p.hrhoPrime_pos.le hphalf_pos.le)
      exact ⟨t₀ + k₀, by omega, le_trans hmul_le hasc⟩
    obtain ⟨φ, hφ0, hφs⟩ : ∃ φ : ℕ → ℕ,
        φ 0 = Classical.choose (has_step_ascent 0) ∧
        ∀ k : ℕ, φ (k + 1) = Classical.choose (has_step_ascent (φ k + 1)) :=
      ⟨Nat.rec (Classical.choose (has_step_ascent 0))
        (fun _ prev ↦ Classical.choose (has_step_ascent (prev + 1))), rfl, fun _ ↦ rfl⟩
    have hφ_prop : ∀ n : ℕ,
        penalizedLogLik ρ β ζ Ψ x (SSeq 0) (ηSeq 0) +
          ((n + 1 : ℕ) : ℝ) * (p.rhoPrime * p_half * δ_b) ≤
          penalizedLogLik ρ β ζ Ψ x (SSeq (φ n + 1)) (ηSeq (φ n + 1)) := by
      intro n
      induction n with
      | zero =>
        have hspec := Classical.choose_spec (has_step_ascent 0)
        have hmono0 := penalizedLogLik_mono_of_isRTRSequence hrtr (φ 0)
        rw [hφ0] at hmono0 ⊢
        push_cast
        have hspec2 := hspec.2
        linarith only [hmono0, hspec2]
      | succ k ih =>
        have hspec := Classical.choose_spec (has_step_ascent (φ k + 1))
        have hmono := penalizedLogLik_mono_of_le_of_isRTRSequence hrtr hspec.1
        rw [hφs]
        push_cast at ih ⊢
        have hspec2 := hspec.2
        linarith only [ih, hmono, hspec2]
    have hc_pos : 0 < p.rhoPrime * p_half * δ_b :=
      mul_pos (mul_pos p.hrhoPrime_pos hphalf_pos) hδb_pos
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((U_upper - penalizedLogLik ρ β ζ Ψ x (SSeq 0) (ηSeq 0)) / (p.rhoPrime * p_half * δ_b))
    have h1 := (div_lt_iff₀ hc_pos).mp hn
    have h2 := hφ_prop n
    have h3 := hU_upper (SSeq (φ n + 1)) (ηSeq (φ n + 1)) (hS (φ n + 1))
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    nlinarith only [hc_pos, h1, h2, h3, hn_le]
  · have hinf_small : { t : ℕ | εg ≤ gnorm t ∧ deltaSeq t ≤ δ_b }.Infinite := hfin_small
    have hdb_le_cn : δ_b ≤ c_n := le_trans (min_le_right _ _) (by
      have h1 : min (δ_ret / 2) 1 ≤ 1 := min_le_right _ _
      nlinarith only [hcn_pos, h1])
    obtain ⟨C_block, hCblock_pos, has_block_ascent⟩ := exists_rtr_block_ascent hK homega1_gt
      hrtr hK₀_compact
      (fun θ hθ ↦ isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ)
      hmem_K₀ hU_upper hcn_pos
      (fun θ hθ ξS ξη htan ↦ (hnorm_equiv θ hθ ξS ξη htan).1)
      hεg_pos hδ_eucl_pos hMH_ge1 hphalf_pos hδacc_pos hδb_pos
      (min_le_left _ _) (min_le_left _ _) hdb_le_cn
      (fun θ₁ hθ₁ θ₂ hθ₂ hdist ↦ by
        have h := hgnorm_unif_eucl θ₁ hθ₁ θ₂ hθ₂ ((dist_eq_norm (a := θ₁) (b := θ₂)).symm ▸ hdist)
        rwa [Real.dist_eq] at h)
      (fun t hg ↦ ⟨(hstep_props t hg).2.1, (hstep_props t hg).2.2⟩)
      hinf_small
    obtain ⟨blk, hblk0, hblks⟩ : ∃ blk : ℕ → ℕ × ℕ,
        blk 0 = ⟨(has_block_ascent 0).choose, (has_block_ascent 0).choose_spec.choose⟩ ∧
        ∀ r : ℕ, blk (r + 1) =
          ⟨(has_block_ascent (blk r).2).choose, (has_block_ascent (blk r).2).choose_spec.choose⟩ :=
      ⟨Nat.rec ⟨(has_block_ascent 0).choose, (has_block_ascent 0).choose_spec.choose⟩
        (fun _ prev ↦
          ⟨(has_block_ascent prev.2).choose, (has_block_ascent prev.2).choose_spec.choose⟩),
       rfl, fun _ ↦ rfl⟩
    have hblk_prop : ∀ n : ℕ,
        penalizedLogLik ρ β ζ Ψ x (SSeq 0) (ηSeq 0) + ((n + 1 : ℕ) : ℝ) * C_block ≤
          penalizedLogLik ρ β ζ Ψ x (SSeq (blk n).2) (ηSeq (blk n).2) := by
      intro n
      induction n with
      | zero =>
        have hspec := (has_block_ascent 0).choose_spec.choose_spec
        have hmono0 := penalizedLogLik_mono_of_isRTRSequence hrtr (blk 0).1
        rw [hblk0] at hmono0 ⊢
        push_cast
        have hspec2 := hspec.2.2
        linarith only [hmono0, hspec2]
      | succ r ihr =>
        have hspec := (has_block_ascent (blk r).2).choose_spec.choose_spec
        have hmono := penalizedLogLik_mono_of_le_of_isRTRSequence hrtr hspec.1
        rw [hblks]
        push_cast at ihr ⊢
        have hspec2 := hspec.2.2
        linarith only [ihr, hmono, hspec2]
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((U_upper - penalizedLogLik ρ β ζ Ψ x (SSeq 0) (ηSeq 0)) / C_block)
    have h1 := (div_lt_iff₀ hCblock_pos).mp hn
    have h2 := hblk_prop n
    rw [Nat.cast_succ] at h2
    have h3 := hU_upper (SSeq (blk n).2) (ηSeq (blk n).2) (hS (blk n).2)
    have h4 : ((n : ℝ) + 1) * C_block = (n : ℝ) * C_block + C_block := by ring
    linarith only [h1, h2, h3, h4, hCblock_pos]

/-- Vector-valued global convergence (**Theorem 5**,
`Chapters/RNTR.tex`, eq. (11)): under the hypotheses of
`tendsto_riemGradPenalized_norm_zero_of_isRTRSequence`,
$$\lim_{t \to \infty} \mathrm{grad}\, \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t) = 0.$$ -/
theorem tendsto_riemGradPenalized_zero_of_isRTRSequence {d K m : ℕ} (hK : 1 ≤ K)
    {p : RTRParams} (homega1_gt : p.rhoPrime < p.omega1) (homega1_lt : p.omega1 < 1)
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΨ : Ψ.PosDef) (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 < ζ)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hα : ∀ (t : ℕ) (j : Fin K), ε < softmaxWeight (ηSeq t) j)
    {τSeq : ℕ → ℝ} (hτ_pos : ∀ t : ℕ, 0 < τSeq t) (hτ_lt : ∀ t : ℕ, τSeq t < C)
    (hS_bound : ∀ (t : ℕ) (j : Fin K), ‖SSeq t j‖ ≤ τSeq t * ‖Ψ‖) :
    Tendsto (fun t ↦ riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)) atTop (𝓝 0) := by
  have : NeZero K := ⟨by omega⟩
  have hS : ∀ t, IsReformulatedParam (SSeq t) := fun t ↦ (hrtr.2.2 t).1
  obtain ⟨C_l, hCl_pos, hCl⟩ :=
    exists_minEigenvalue_lower_bound_of_isRTRSequence hK hΨ hρ hβ hζ.le hrtr
  set B_S : ℝ := C * ‖Ψ‖
  set B_η : ℝ := |Real.log ε|
  set K₀ := rtrIterateRegion d K C_l B_S B_η
  have hmem_K₀ : ∀ t : ℕ, (SSeq t, ηSeq t) ∈ K₀ := by
    intro t
    change (∀ j, (SSeq t j)ᵀ = SSeq t j) ∧ _
    refine ⟨fun j ↦ (hS t j).isHermitian.eq, fun j v ↦ ?_, fun j ↦ ?_, ?_⟩
    · exact (minEigenvalue_ge_iff_quadratic_ge (hS t j) C_l).mp (hCl t j) v
    · exact le_trans (hS_bound t j) (mul_le_mul_of_nonneg_right (hτ_lt t).le (norm_nonneg Ψ))
    · exact abs_eta_le_of_softmaxWeight_gt hε (hα t)
  obtain ⟨c_n, _, hcn_pos, _, hnorm_equiv⟩ :=
    norm_equiv_on_rtrIterateRegion (d := d) (K := K) (B_S := B_S) (B_η := B_η) hK hCl_pos
  have hnorm_tendsto := tendsto_riemGradPenalized_norm_zero_of_isRTRSequence hK homega1_gt
    homega1_lt hΨ hρ hβ hζ hrtr hε hC hα hτ_pos hτ_lt hS_bound
  have hdiv_tendsto : Tendsto
      (fun t ↦
        (let g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
         riemNorm (SSeq t) g.1 g.2) / c_n) atTop (𝓝 0) := by
    simpa only [zero_div] using hnorm_tendsto.div_const c_n
  have hprod_norm : Tendsto
      (fun t ↦ ‖riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hdiv_tendsto
    have htan_g : IsTangentVec (riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1 :=
      isTangentVec_riemGradPenalized ρ β ζ hΨ.isHermitian.eq x (hS t) (ηSeq t)
    have hle := (hnorm_equiv (SSeq t, ηSeq t) (hmem_K₀ t)
      (riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).1
      (riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)).2 htan_g).1
    exact (le_div_iff₀' hcn_pos).mpr hle
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hprod_norm

end GlobalConvergence

end Papers.arxiv_2104_14957
