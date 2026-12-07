module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.Asymptotics

import Papers.arxiv_2107_06658.ExcessRiskBounds
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Statistical Learning Rates for Model Error (`arXiv:2107.06658`, Theorem 5.2)

Formalizes Theorem 5.2 (`\label{t:erge}`) of Matthew E. Levine and Andrew M. Stuart, *A Framework
for Machine Learning of Model Error in Dynamical Systems* (`arXiv:2107.06658v3`), combining
Lemma 8.1 (`Asymptotics.lean`) and Lemma 8.2 (`ExcessRiskBounds.lean`):

Under Assumptions `\label{asp:1}` (`IsErgodicFlowCLTLIL`) and `\label{asp:2}`
(`IsHolderInvertibleBasis`):
1. there exist random vectors `ℰ_R(T)` in `ℝ^p` and `ℰ_G(T)` in `ℝ^{p + 1}` converging in
   distribution to centered multivariate Gaussians `N(0, MR)` and `N(0, MG)` with positive
   semidefinite covariance matrices such that `√T * R_T ≤ ‖ℰ_R(T)‖` and `√T * |G_T| ≤ ‖ℰ_G(T)‖`
   `μ`-almost surely for all `T > 0`,
2. there exists `C > 0` such that `μ`-almost surely,
   `√(T / log(log T)) * (R_T + |G_T|)` is eventually bounded above with `limsup ≤ C`.

## Main declarations

* `Papers.arxiv_2107_06658.theorem_5_1_excess_risk_gen_error`: Theorem 5.2 (`\label{t:erge}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 5.2 Theorem 5.2 (`\label{t:erge}`, lines 1619–1632): `theorem_5_1_excess_risk_gen_error`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section Theorem51

variable {d p : ℕ}

/-- **Theorem 5.2 (`\label{t:erge}`)**: under Assumptions `\label{asp:1}`
(`IsErgodicFlowCLTLIL Φ 𝒜 μ`) and `\label{asp:2}` (`IsHolderInvertibleBasis μ f mDag`):
1. there exist random vectors `ℰR : ℝ → ℝ^d → ℝ^p`, `ℰG : ℝ → ℝ^d → ℝ^{p + 1}` and symmetric
   positive semidefinite covariance matrices `MR ∈ ℝ^{p × p}`, `MG ∈ ℝ^{(p + 1) × (p + 1)}` such
   that:
   - `ℰR(T) ⇒ N(0, MR)` and `ℰG(T) ⇒ N(0, MG)` as `T → ∞` w.r.t. `x₀ ~ μ`,
   - for `μ`-a.e. `x₀` and every `T > 0`,
     `√T * R_T(x₀) ≤ ‖ℰR(T, x₀)‖` and `√T * |G_T(x₀)| ≤ ‖ℰG(T, x₀)‖`;
2. there exists a constant `C > 0` such that for `μ`-a.e. `x₀`,
   `√(T / log(log T)) * (R_T(x₀) + |G_T(x₀)|)` is bounded above at `∞` and
   `limsup_{T → ∞} √(T / log(log T)) * (R_T(x₀) + |G_T(x₀)|) ≤ C`. -/
theorem theorem_5_1_excess_risk_gen_error
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ]
    [hBas : IsHolderInvertibleBasis μ f mDag] :
    have _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
    (∃ (ℰR : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
       (ℰG : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p + 1)))
       (MR : Matrix (Fin p) (Fin p) ℝ)
       (MG : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ),
      MR.PosSemidef ∧ MG.PosSemidef ∧
      TendstoInDistribution ℰR atTop
        (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (fun _ ↦ μ) (multivariateGaussian 0 MR) ∧
      TendstoInDistribution ℰG atTop
        (id : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (p + 1)))
        (fun _ ↦ μ) (multivariateGaussian 0 MG) ∧
      ∀ᵐ x₀ ∂μ, ∀ T : ℝ, 0 < T →
        Real.sqrt T * excessRisk μ
          (linearModel f (thetaT f mDag (fun t ↦ Φ t x₀) T))
          (linearModel f (thetaInf μ f mDag)) mDag ≤ ‖ℰR T x₀‖ ∧
        Real.sqrt T * |generalizationError μ (fun t ↦ Φ t x₀) T
          (linearModel f (thetaT f mDag (fun t ↦ Φ t x₀) T)) mDag| ≤ ‖ℰG T x₀‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᵐ x₀ ∂μ,
      IsBoundedUnder (· ≤ ·) atTop
        (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          (excessRisk μ (linearModel f (thetaT f mDag (fun t ↦ Φ t x₀) T))
            (linearModel f (thetaInf μ f mDag)) mDag +
          |generalizationError μ (fun t ↦ Φ t x₀) T
            (linearModel f (thetaT f mDag (fun t ↦ Φ t x₀) T)) mDag|)) ∧
      limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
        (excessRisk μ (linearModel f (thetaT f mDag (fun t ↦ Φ t x₀) T))
          (linearModel f (thetaInf μ f mDag)) mDag +
        |generalizationError μ (fun t ↦ Φ t x₀) T
          (linearModel f (thetaT f mDag (fun t ↦ Φ t x₀) T)) mDag|)) atTop ≤ C) := by
  let _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
  obtain ⟨hθ_ae, ⟨Mθ, hMθ_psd, hθ_clt⟩, ⟨C₁, hC₁_pos, hθ_lil⟩⟩ :=
    lemma_A1_theta_asymptotics (Φ := Φ) (𝒜 := 𝒜) (μ := μ) (f := f) (mDag := mDag)
  obtain ⟨C₂, hC₂_pos, hlem2⟩ :=
    lemma_A2_excess_gen_bounds (Φ := Φ) (𝒜 := 𝒜) (μ := μ) (f := f) (mDag := mDag)
  let θInf : EuclideanSpace ℝ (Fin p) := thetaInf μ f mDag
  let mInf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := linearModel f θInf
  let θT : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun T x₀ ↦ thetaT f mDag (fun t ↦ Φ t x₀) T
  let AT : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin p) (Fin p) ℝ :=
    fun T x₀ ↦ empGram f (fun t ↦ Φ t x₀) T
  let bT : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun T x₀ ↦ empRhs f mDag (fun t ↦ Φ t x₀) T
  let AInf : Matrix (Fin p) (Fin p) ℝ := popGram μ f
  let bInf : EuclideanSpace ℝ (Fin p) := popRhs μ f mDag
  let RTplus : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun T x₀ ↦ auxExcessVec (θT T x₀) θInf
  let GTplus : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun T x₀ ↦ auxGenErr μ (fun t ↦ Φ t x₀) T mInf mDag
  let ℰR : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun T x₀ ↦ (C₂ * Real.sqrt T) • RTplus T x₀
  let ℰG : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun T x₀ ↦ WithLp.toLp 2 (Fin.snoc
      ((2 * Real.sqrt 2 * C₂ * Real.sqrt T) • RTplus T x₀).ofLp
      (Real.sqrt 2 * Real.sqrt T * GTplus T x₀))
  have hAT_meas (T : ℝ) : Measurable (AT T) :=
    measurable_empGram_flow (fun ℓ ↦ (hBas.isHolder_basis ℓ).continuous) T
  have hbT_meas (T : ℝ) : Measurable (bT T) :=
    measurable_empRhs_flow (fun ℓ ↦ (hBas.isHolder_basis ℓ).continuous)
      hBas.contDiff_mDag.continuous T
  have hθT_meas (T : ℝ) : AEMeasurable (θT T) μ :=
    (measurable_thetaT_flow (fun ℓ ↦ (hBas.isHolder_basis ℓ).continuous)
      hBas.contDiff_mDag.continuous T).aemeasurable
  let sR : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun T x₀ ↦ C₂ * (‖θT T x₀‖ + ‖θInf‖ + 1)
  let sR₀ : ℝ := C₂ * (2 * ‖θInf‖ + 1)
  have hsR_meas (T : ℝ) : AEMeasurable (sR T) μ := by
    have hc : Continuous (fun θ : EuclideanSpace ℝ (Fin p) ↦ C₂ * (‖θ‖ + ‖θInf‖ + 1)) := by
      fun_prop
    exact hc.measurable.comp_aemeasurable (hθT_meas T)
  have hsR_ae : ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ sR T x₀) atTop (𝓝 sR₀) := by
    have hc : Continuous (fun θ : EuclideanSpace ℝ (Fin p) ↦ C₂ * (‖θ‖ + ‖θInf‖ + 1)) := by
      fun_prop
    have heq : C₂ * (‖θInf‖ + ‖θInf‖ + 1) = sR₀ := by dsimp [sR₀]; ring
    filter_upwards [hθ_ae] with x₀ hx₀
    have h1 := (hc.continuousAt (x := θInf)).tendsto.comp hx₀
    rwa [heq] at h1
  have hℰR_eq : ℰR = fun T x₀ ↦ sR T x₀ • (Real.sqrt T • (θT T x₀ - θInf)) := by
    ext T x₀ i
    simp only [ℰR, RTplus, auxExcessVec_def, sR, PiLp.smul_apply, smul_eq_mul]
    ring
  have hℰR_clt_raw := tendstoInDistribution_smul_of_tendsto_ae_real hθ_clt hsR_meas hsR_ae
  let MR : Matrix (Fin p) (Fin p) ℝ := sR₀ ^ 2 • Mθ
  have hMR_psd : MR.PosSemidef := by
    simpa [MR, Matrix.conjTranspose_eq_transpose_of_trivial, smul_smul, sq] using
      hMθ_psd.mul_mul_conjTranspose_same (sR₀ • (1 : Matrix (Fin p) (Fin p) ℝ))
  have hℰR_clt : TendstoInDistribution ℰR atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun _ ↦ μ) (multivariateGaussian 0 MR) := by
    rw [hℰR_eq]
    have hlaw : (multivariateGaussian 0 Mθ).map (fun z ↦ sR₀ • z) = multivariateGaussian 0 MR := by
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin p)) hMθ_psd 0 sR₀
      simpa [MR] using h
    exact tendstoInDistribution_congr_target hℰR_clt_raw aemeasurable_id
      (hlaw.trans Measure.map_id.symm)
  have hψA_ex : ∀ i j : Fin p, ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsHolderContinuous ψ ∧ ∀ x ∈ 𝒜, ψ x = ⟪f i x, f j x⟫_ℝ := fun i j ↦
    exists_isHolderContinuous_eqOn_inner hErg.isCompact_attractor
      (hBas.isHolder_basis i) (hBas.isHolder_basis j)
  choose ψA hψA_hold hψA_eq using hψA_ex
  obtain ⟨m_hold, hm_hold, hm_eq⟩ := exists_isHolderContinuous_eqOn_of_contDiff
    hErg.isCompact_attractor hBas.contDiff_mDag
  have hψb_ex : ∀ j : Fin p, ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsHolderContinuous ψ ∧ ∀ x ∈ 𝒜, ψ x = ⟪mDag x, f j x⟫_ℝ := fun j ↦ by
    obtain ⟨ψ, hψ_hold, hψ_eq⟩ := exists_isHolderContinuous_eqOn_inner hErg.isCompact_attractor
      hm_hold (hBas.isHolder_basis j)
    exact ⟨ψ, hψ_hold, fun x hx ↦ by rw [hψ_eq x hx, hm_eq x hx]⟩
  choose ψb hψb_hold hψb_eq using hψb_ex
  have hψG_ex : ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsHolderContinuous ψ ∧ ∀ x ∈ 𝒜, ψ x = ‖mInf x - mDag x‖ ^ 2 := by
    obtain ⟨ψm, hψm_hold, hψm_eq⟩ := exists_isHolderContinuous_eqOn_inner hErg.isCompact_attractor
      hm_hold hm_hold
    let idx := Unit ⊕ (Fin p ⊕ (Fin p × Fin p))
    let coeff : idx → ℝ := fun k ↦ match k with
      | Sum.inl () => 1
      | Sum.inr (Sum.inl i) => -2 * θInf.ofLp i
      | Sum.inr (Sum.inr (i, j)) => θInf.ofLp i * θInf.ofLp j
    let obs : idx → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ match k with
      | Sum.inl () => ψm
      | Sum.inr (Sum.inl i) => ψb i
      | Sum.inr (Sum.inr (i, j)) => ψA i j
    have hobs_hold : ∀ k ∈ (Finset.univ : Finset idx), IsHolderContinuous (obs k) := by
      rintro (_ | (i | ⟨i, j⟩)) _
      · exact hψm_hold
      · exact hψb_hold i
      · exact hψA_hold i j
    obtain ⟨ψG, hψG_hold, hψG_eq⟩ := exists_isHolderContinuous_eqOn_finset_sum
      (Finset.univ : Finset idx) hErg.isCompact_attractor coeff hobs_hold
    refine ⟨ψG, hψG_hold, fun x hx ↦ ?_⟩
    rw [hψG_eq x hx, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [coeff, obs, one_mul, hψm_eq x hx, hm_eq x hx, hψb_eq _ x hx, hψA_eq _ _ x hx]
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq]
    have h1 : ‖mInf x‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p,
        θInf.ofLp i * θInf.ofLp j * ⟪f i x, f j x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [mInf, linearModel_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (f j x) (f i x)]
      ring
    have h2 : ⟪mInf x, mDag x⟫_ℝ = ∑ i : Fin p, θInf.ofLp i * ⟪mDag x, f i x⟫_ℝ := by
      simp only [mInf, linearModel_def, sum_inner, inner_smul_left, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    rw [h1, h2]
    have hneg : ∑ i : Fin p, -2 * θInf.ofLp i * ⟪mDag x, f i x⟫_ℝ =
        -2 * ∑ i : Fin p, θInf.ofLp i * ⟪mDag x, f i x⟫_ℝ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg]; ring
  obtain ⟨ψG, hψG_hold, hψG_eq⟩ := hψG_ex
  let W : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) := fun T x₀ ↦
    Real.sqrt T • ((bT T x₀ - bInf) - (AT T x₀ - AInf).toEuclideanLin θInf)
  let U : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p + 1)) := fun T x₀ ↦
    WithLp.toLp 2 (Fin.snoc (W T x₀).ofLp (Real.sqrt T * GTplus T x₀))
  have hGTplus_meas (T : ℝ) : Measurable (GTplus T) := by
    have hcont : Continuous (fun x ↦ ‖mInf x - mDag x‖ ^ 2) := by
      have heq : mInf = fun x ↦ ∑ ℓ : Fin p, θInf.ofLp ℓ • f ℓ x :=
        funext (linearModel_def f θInf)
      have hlin_c : Continuous mInf := by
        rw [heq]
        refine continuous_finsetSum Finset.univ fun ℓ _ ↦ ?_
        have hc := (hBas.isHolder_basis ℓ).continuous
        fun_prop
      exact ((hlin_c.sub hBas.contDiff_mDag.continuous).norm).pow 2
    exact (measurable_const.mul (measurable_intervalIntegral_flow hcont T)).sub measurable_const
  have hW_meas (T : ℝ) : Measurable (W T) := by
    have h1 : Measurable (fun x₀ ↦ bT T x₀ - bInf) := (hbT_meas T).sub measurable_const
    have hAT_sub_meas : Measurable (fun x₀ ↦ AT T x₀ - AInf) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (Matrix.measurable_apply.comp (hAT_meas T)).sub measurable_const
    have h2 : Measurable (fun x₀ ↦ (AT T x₀ - AInf).toEuclideanLin θInf) :=
      (continuous_toEuclideanLin_const θInf).measurable.comp hAT_sub_meas
    exact ((h1.sub h2).const_smul (Real.sqrt T))
  have hU_meas (T : ℝ) : AEMeasurable (U T) μ := by
    have hcoord (i : Fin (p + 1)) : Measurable (fun x₀ ↦ (U T x₀).ofLp i) :=
      Fin.lastCases
        (by
          simp only [U, Fin.snoc_last]
          exact (hGTplus_meas T).const_mul (Real.sqrt T))
        (fun j ↦ by
          simpa [U, Fin.snoc_castSucc, Function.comp_def] using
            (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp (hW_meas T)) i
    have hvec : Measurable (fun x₀ ↦ WithLp.toLp 2 (fun i : Fin (p + 1) ↦ (U T x₀).ofLp i)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (p + 1) ↦ ℝ)).measurable.comp (Measurable.of_eval hcoord)
    exact hvec.aemeasurable
  have hU_1d : ∀ u : EuclideanSpace ℝ (Fin (p + 1)), ∃ σ : ℝ≥0,
      TendstoInDistribution (fun (T : ℝ) x₀ ↦ ⟪U T x₀, u⟫_ℝ) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (gaussianReal 0 (σ ^ 2)) := by
    intro u
    let idx := Unit ⊕ (Fin p ⊕ (Fin p × Fin p))
    let coeff : idx → ℝ := fun k ↦ match k with
      | Sum.inl () => u.ofLp (Fin.last p)
      | Sum.inr (Sum.inl i) => u.ofLp (Fin.castSucc i)
      | Sum.inr (Sum.inr (i, j)) => -(u.ofLp (Fin.castSucc i) * θInf.ofLp j)
    let obs : idx → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ match k with
      | Sum.inl () => ψG
      | Sum.inr (Sum.inl i) => ψb i
      | Sum.inr (Sum.inr (i, j)) => ψA i j
    have hobs_hold : ∀ k : idx, IsHolderContinuous (obs k) := by
      rintro (_ | (i | ⟨i, j⟩))
      · exact hψG_hold
      · exact hψb_hold i
      · exact hψA_hold i j
    obtain ⟨ψu, hψu_hold, hψu_eq⟩ := exists_isHolderContinuous_eqOn_finset_sum
      (Finset.univ : Finset idx) hErg.isCompact_attractor coeff (fun k _ ↦ hobs_hold k)
    obtain ⟨σ, hσ_clt, _⟩ := hErg.exists_clt_lil ψu hψu_hold
    refine ⟨σ, ?_⟩
    have hmatch : ∀ᵐ x₀ ∂μ, ∀ᶠ T : ℝ in atTop,
        ⟪U T x₀, u⟫_ℝ = Real.sqrt T * centeredTimeAvg μ Φ ψu T x₀ := by
      filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x₀ hx₀
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
      have hψu_avg := centeredTimeAvg_finset_sum_of_eqOn (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
        coeff hobs_hold hψu_eq hx₀ hT0
      have hG_eq : GTplus T x₀ = centeredTimeAvg μ Φ ψG T x₀ := by
        have h := centeredTimeAvg_eq_of_eqOn_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
          hψG_eq hx₀ hT0
        simpa [GTplus, auxGenErr_def, empiricalLoss_def, populationLoss_def,
          centeredTimeAvg_def, timeAvg_def] using h.symm
      have hb_coord (i : Fin p) :
          (bT T x₀).ofLp i - bInf.ofLp i = centeredTimeAvg μ Φ (ψb i) T x₀ := by
        have h := centeredTimeAvg_eq_of_eqOn_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
          (hψb_eq i) hx₀ hT0
        simpa [centeredTimeAvg_def, timeAvg_def, bT, bInf, empRhs_apply, popRhs_apply] using h.symm
      have hA_coord (i j : Fin p) :
          AT T x₀ i j - AInf i j = centeredTimeAvg μ Φ (ψA i j) T x₀ := by
        have h := centeredTimeAvg_eq_of_eqOn_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
          (hψA_eq i j) hx₀ hT0
        simpa [centeredTimeAvg_def, timeAvg_def, AT, AInf, empGram_apply, popGram_apply] using
          h.symm
      rw [hψu_avg, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
        Fintype.sum_prod_type, PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp only [U, RCLike.inner_apply, conj_trivial, Fin.snoc_castSucc, Fin.snoc_last, coeff, obs]
      have hW_inner : ∑ i : Fin p, u.ofLp (Fin.castSucc i) * (W T x₀).ofLp i =
          Real.sqrt T *
            ((∑ i : Fin p, u.ofLp (Fin.castSucc i) * centeredTimeAvg μ Φ (ψb i) T x₀) +
              ∑ i : Fin p, ∑ j : Fin p,
                -(u.ofLp (Fin.castSucc i) * θInf.ofLp j) * centeredTimeAvg μ Φ (ψA i j) T x₀) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [W, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply]
        rw [hb_coord i]
        have hsum_eq : ∑ j : Fin p, (AT T x₀ i j - AInf i j) * θInf.ofLp j =
            ∑ j : Fin p, centeredTimeAvg μ Φ (ψA i j) T x₀ * θInf.ofLp j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hA_coord i j]
        rw [hsum_eq, Finset.mul_sum]
        set ui : ℝ := u.ofLp (Fin.castSucc i)
        calc
          ui * (Real.sqrt T * (centeredTimeAvg μ Φ (ψb i) T x₀ -
              ∑ j : Fin p, centeredTimeAvg μ Φ (ψA i j) T x₀ * θInf.ofLp j))
              = Real.sqrt T * (ui * centeredTimeAvg μ Φ (ψb i) T x₀) -
                (Real.sqrt T * ui) * ∑ j : Fin p, centeredTimeAvg μ Φ (ψA i j) T x₀ * θInf.ofLp j :=
            by ring
          _ = Real.sqrt T * (ui * centeredTimeAvg μ Φ (ψb i) T x₀) +
                ∑ j : Fin p,
                  Real.sqrt T * (-(ui * θInf.ofLp j) * centeredTimeAvg μ Φ (ψA i j) T x₀) :=
            by
              rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hW_inner, hG_eq]
      ring
    exact tendstoInDistribution_congr_ae_eventually_eq_real hσ_clt
      (fun T ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hU_meas T))
      hmatch
  obtain ⟨MU, hMU_psd, hU_clt⟩ := exists_multivariateGaussian_of_forall_inner_clt hU_meas hU_1d
  let sG : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun T x₀ ↦ 2 * Real.sqrt 2 * C₂ * (‖θT T x₀‖ + ‖θInf‖ + 1)
  let sG₀ : ℝ := 2 * Real.sqrt 2 * C₂ * (2 * ‖θInf‖ + 1)
  let blk : ℝ → Matrix (Fin p) (Fin p) ℝ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun α A ↦ Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases (Real.sqrt 2) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases 0 (fun j' ↦ α * A i' j') j) i
  let MT : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun T x₀ ↦ blk (sG T x₀) (AT T x₀)⁻¹
  let M₀ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := blk sG₀ AInf⁻¹
  have hsG_meas (T : ℝ) : AEMeasurable (sG T) μ := by
    have hc : Continuous (fun θ : EuclideanSpace ℝ (Fin p) ↦
        2 * Real.sqrt 2 * C₂ * (‖θ‖ + ‖θInf‖ + 1)) := by fun_prop
    exact hc.measurable.comp_aemeasurable (hθT_meas T)
  have hMT_meas (T : ℝ) : AEMeasurable (MT T) μ := by
    have hinv_m : Measurable (fun x₀ ↦ (AT T x₀)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp (hAT_meas T)
    refine AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) j
      · simp [MT, blk]
      · simp [MT, blk]
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [MT, blk]
      · have h1 : AEMeasurable (fun x₀ ↦ (AT T x₀)⁻¹ i' j') μ :=
          (Matrix.measurable_apply.comp hinv_m).aemeasurable
        simp only [MT, blk, Matrix.of_apply, Fin.lastCases_castSucc]
        exact (hsG_meas T).mul h1
  have hAT_ae : ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ AT T x₀) atTop (𝓝 AInf) :=
    ae_tendsto_empGram (Φ := Φ) (𝒜 := 𝒜) (μ := μ) (f := f) (mDag := mDag)
  have hMT_ae : ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ MT T x₀) atTop (𝓝 M₀) := by
    have hc_sG : Continuous (fun θ : EuclideanSpace ℝ (Fin p) ↦
        2 * Real.sqrt 2 * C₂ * (‖θ‖ + ‖θInf‖ + 1)) := by fun_prop
    have heq_sG : 2 * Real.sqrt 2 * C₂ * (‖θInf‖ + ‖θInf‖ + 1) = sG₀ := by dsimp [sG₀]; ring
    filter_upwards [hθ_ae, hAT_ae] with x₀ hθ hA
    have hsG_lim : Tendsto (fun T : ℝ ↦ sG T x₀) atTop (𝓝 sG₀) := by
      have h1 := (hc_sG.continuousAt (x := θInf)).tendsto.comp hθ
      rwa [heq_sG] at h1
    have hinv_lim : Tendsto (fun T : ℝ ↦ (AT T x₀)⁻¹) atTop (𝓝 AInf⁻¹) :=
      tendsto_matrix_inv_of_isUnit hBas.isUnit_popGram hA
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) j
      · simp [MT, M₀, blk]
      · simp [MT, M₀, blk]
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [MT, M₀, blk]
      · simpa [MT, M₀, blk, Function.comp_def] using hsG_lim.mul
          ((Continuous.matrix_elem continuous_id i' j').continuousAt.tendsto.comp hinv_lim)
  have hSlutskyG := tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_ae_real
    hU_clt hMT_meas hMT_ae
  let MG : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := M₀ * MU * M₀ᵀ
  have hMG_psd : MG.PosSemidef := by
    simpa [MG, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hMU_psd.mul_mul_conjTranspose_same M₀
  have hMTU_clt : TendstoInDistribution (fun T x₀ ↦ (MT T x₀).toEuclideanLin (U T x₀))
      atTop (id : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (p + 1)))
      (fun _ ↦ μ) (multivariateGaussian 0 MG) := by
    have hlaw : (multivariateGaussian 0 MU).map (fun z ↦ M₀.toEuclideanLin z) =
        multivariateGaussian 0 MG := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin (p + 1))) hMU_psd M₀ 0
      simpa [MG] using h
    exact tendstoInDistribution_congr_target hSlutskyG aemeasurable_id
      (hlaw.trans Measure.map_id.symm)
  have hℰG_meas (T : ℝ) : AEMeasurable (ℰG T) μ := by
    have hR_m : AEMeasurable (fun x₀ ↦ (2 * Real.sqrt 2 * C₂ * Real.sqrt T) • RTplus T x₀) μ := by
      have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin p) ↦
          (2 * Real.sqrt 2 * C₂ * Real.sqrt T) • auxExcessVec θ θInf) := by
        simp only [auxExcessVec_def]
        fun_prop
      exact hcont.measurable.comp_aemeasurable (hθT_meas T)
    have hcoord (i : Fin (p + 1)) : AEMeasurable (fun x₀ ↦ (ℰG T x₀).ofLp i) μ :=
      Fin.lastCases
        (by
          simp only [ℰG, Fin.snoc_last]
          exact ((hGTplus_meas T).const_mul (Real.sqrt 2 * Real.sqrt T)).aemeasurable)
        (fun j ↦ by
          have hj :=
            (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp_aemeasurable hR_m
          simpa [ℰG, Fin.snoc_castSucc, Function.comp_def] using hj) i
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (p + 1) ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval hcoord)
  have hℰG_eq_ae : ∀ᵐ x₀ ∂μ, ∀ᶠ T : ℝ in atTop, ℰG T x₀ = (MT T x₀).toEuclideanLin (U T x₀) := by
    filter_upwards [hAT_ae] with x₀ hx₀
    filter_upwards [eventually_isUnit_matrix_of_tendsto hBas.isUnit_popGram hx₀] with T hunitT
    have herr := thetaT_sub_thetaInf_eq (mDag := mDag) hBas.isUnit_popGram hunitT
    ext i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [ℰG, MT, U, blk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.snoc_last, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.lastCases_last,
        Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero, zero_add]
      ring
    · simp only [ℰG, MT, U, blk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.snoc_castSucc, Matrix.of_apply, Fin.sum_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
      have hW_eq : (AT T x₀)⁻¹.toEuclideanLin (W T x₀) = Real.sqrt T • (θT T x₀ - θInf) := by
        rw [show θT T x₀ - θInf = (AT T x₀)⁻¹.toEuclideanLin
          ((bT T x₀ - bInf) - (AT T x₀ - AInf).toEuclideanLin θInf) from herr]
        dsimp [W]
        rw [map_smul]
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp i') hW_eq
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.smul_apply, smul_eq_mul] at hcoord
      have hsum : ∑ j : Fin p, sG T x₀ * (AT T x₀)⁻¹ i' j * (W T x₀).ofLp j =
          sG T x₀ * ∑ j : Fin p, (AT T x₀)⁻¹ i' j * (W T x₀).ofLp j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum, hcoord]
      simp only [RTplus, auxExcessVec_def, sG, PiLp.smul_apply, smul_eq_mul]
      ring
  have hℰG_clt : TendstoInDistribution ℰG atTop
      (id : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (p + 1)))
      (fun _ ↦ μ) (multivariateGaussian 0 MG) :=
    tendstoInDistribution_congr_ae_eventually_eq_real hMTU_clt hℰG_meas hℰG_eq_ae
  have hbounds_ae : ∀ᵐ x₀ ∂μ, ∀ T : ℝ, 0 < T →
      Real.sqrt T * excessRisk μ (linearModel f (θT T x₀)) mInf mDag ≤ ‖ℰR T x₀‖ ∧
      Real.sqrt T * |generalizationError μ (fun t ↦ Φ t x₀) T (linearModel f (θT T x₀)) mDag| ≤
        ‖ℰG T x₀‖ := by
    filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x₀ hx₀ T hT
    obtain ⟨hR, hG⟩ := hlem2 x₀ hx₀ T hT
    have hnormR : ‖ℰR T x₀‖ = C₂ * Real.sqrt T * ‖RTplus T x₀‖ := by
      rw [show ℰR T x₀ = (C₂ * Real.sqrt T) • RTplus T x₀ from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hC₂_pos.le (Real.sqrt_nonneg T))]
    have h1 : Real.sqrt T * excessRisk μ (linearModel f (θT T x₀)) mInf mDag ≤ ‖ℰR T x₀‖ := by
      rw [hnormR]
      have := mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg T)
      linarith
    have hnormG_sq : ‖ℰG T x₀‖ ^ 2 =
        2 * (2 * C₂ * Real.sqrt T * ‖RTplus T x₀‖) ^ 2 + 2 * (Real.sqrt T * |GTplus T x₀|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [ℰG, Fin.snoc_castSucc, Fin.snoc_last, PiLp.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      have hpart1 : ∑ i : Fin p, (2 * Real.sqrt 2 * C₂ * Real.sqrt T * (RTplus T x₀).ofLp i) ^ 2 =
          2 * (2 * C₂ * Real.sqrt T * ‖RTplus T x₀‖) ^ 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hnsq : ‖RTplus T x₀‖ ^ 2 = ∑ i : Fin p, ((RTplus T x₀).ofLp i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp_rw [Real.norm_eq_abs, sq_abs]
        have hfact : ∀ i : Fin p,
            (2 * Real.sqrt 2 * C₂ * Real.sqrt T * (RTplus T x₀).ofLp i) ^ 2 =
              (2 * (2 * C₂ * Real.sqrt T) ^ 2) * ((RTplus T x₀).ofLp i) ^ 2 := fun i ↦ by
          calc
            (2 * Real.sqrt 2 * C₂ * Real.sqrt T * (RTplus T x₀).ofLp i) ^ 2
                = Real.sqrt 2 ^ 2 * (2 * C₂ * Real.sqrt T) ^ 2 *
                  ((RTplus T x₀).ofLp i) ^ 2 := by ring
            _ = _ := by rw [hsq2]
        simp_rw [hfact, ← Finset.mul_sum, ← hnsq]
        ring
      have hpart2 : (Real.sqrt 2 * Real.sqrt T * GTplus T x₀) ^ 2 =
          2 * (Real.sqrt T * |GTplus T x₀|) ^ 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc
          (Real.sqrt 2 * Real.sqrt T * GTplus T x₀) ^ 2
              = Real.sqrt 2 ^ 2 * (Real.sqrt T) ^ 2 * (GTplus T x₀) ^ 2 := by ring
          _ = 2 * (Real.sqrt T) ^ 2 * |GTplus T x₀| ^ 2 := by rw [hsq2, sq_abs]
          _ = 2 * (Real.sqrt T * |GTplus T x₀|) ^ 2 := by ring
      rw [hpart1, hpart2]
    have h2 : Real.sqrt T *
        |generalizationError μ (fun t ↦ Φ t x₀) T (linearModel f (θT T x₀)) mDag| ≤ ‖ℰG T x₀‖ := by
      have hab_sq : (2 * C₂ * Real.sqrt T * ‖RTplus T x₀‖ + Real.sqrt T * |GTplus T x₀|) ^ 2 ≤
          ‖ℰG T x₀‖ ^ 2 := by
        rw [hnormG_sq]
        nlinarith [sq_nonneg (2 * C₂ * Real.sqrt T * ‖RTplus T x₀‖ - Real.sqrt T * |GTplus T x₀|)]
      have hab : 2 * C₂ * Real.sqrt T * ‖RTplus T x₀‖ + Real.sqrt T * |GTplus T x₀| ≤ ‖ℰG T x₀‖ :=
        le_of_sq_le_sq hab_sq (norm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg T)
      linarith
    exact ⟨h1, h2⟩
  obtain ⟨CG, hCG_nn, hG_lil⟩ := exists_lil_abs_bound_of_eqOn_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
    (φ := fun x ↦ ‖mInf x - mDag x‖ ^ 2) hψG_hold (fun x hx ↦ (hψG_eq x hx).symm)
  let C_tot : ℝ := 3 * C₂ * (2 * ‖θInf‖ + 2) * (C₁ + 1) + (CG + 1)
  have hC_tot_pos : 0 < C_tot := by
    have : 0 ≤ ‖θInf‖ := norm_nonneg _
    dsimp [C_tot]; positivity
  have htot_lil : ∀ᵐ x₀ ∂μ,
      IsBoundedUnder (· ≤ ·) atTop
        (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          (excessRisk μ (linearModel f (θT T x₀)) mInf mDag +
            |generalizationError μ (fun t ↦ Φ t x₀) T (linearModel f (θT T x₀)) mDag|)) ∧
      limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
        (excessRisk μ (linearModel f (θT T x₀)) mInf mDag +
          |generalizationError μ (fun t ↦ Φ t x₀) T (linearModel f (θT T x₀)) mDag|)) atTop ≤
        C_tot := by
    filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ), hθ_ae, hθ_lil, hG_lil]
      with x₀ hx₀ hθ_lim hθ_l hG_l
    let s : ℝ → ℝ := fun T ↦ Real.sqrt (T / Real.log (Real.log T))
    have hev_norm : ∀ᶠ T : ℝ in atTop, ‖θT T x₀‖ ≤ ‖θInf‖ + 1 := by
      have hn : Tendsto (fun T : ℝ ↦ ‖θT T x₀‖) atTop (𝓝 ‖θInf‖) :=
        continuous_norm.continuousAt.tendsto.comp hθ_lim
      exact (hn.eventually (gt_mem_nhds (by linarith : ‖θInf‖ < ‖θInf‖ + 1))).mono fun _ h ↦ h.le
    have hev_θ : ∀ᶠ T : ℝ in atTop, s T * ‖θT T x₀ - θInf‖ < C₁ + 1 :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hθ_l.2 (by linarith)) hθ_l.1
    have hev_G : ∀ᶠ T : ℝ in atTop, s T * |GTplus T x₀| < CG + 1 := by
      have hG_eq : ∀ T, centeredTimeAvg μ Φ (fun x ↦ ‖mInf x - mDag x‖ ^ 2) T x₀ = GTplus T x₀ :=
        fun _ ↦ rfl
      simpa only [hG_eq] using
        eventually_lt_of_limsup_lt (lt_of_le_of_lt hG_l.2 (by linarith)) hG_l.1
    have hev_tot : ∀ᶠ T : ℝ in atTop,
        s T * (excessRisk μ (linearModel f (θT T x₀)) mInf mDag +
          |generalizationError μ (fun t ↦ Φ t x₀) T (linearModel f (θT T x₀)) mDag|) ≤ C_tot := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev_norm, hev_θ, hev_G] with T hT hnorm hθT hGT
      obtain ⟨hR, hG⟩ := hlem2 x₀ hx₀ T hT
      have hs_nn : 0 ≤ s T := Real.sqrt_nonneg _
      have haux : ‖RTplus T x₀‖ = (‖θT T x₀‖ + ‖θInf‖ + 1) * ‖θT T x₀ - θInf‖ := by
        rw [show RTplus T x₀ = auxExcessVec (θT T x₀) θInf from rfl, auxExcessVec_def, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [norm_nonneg (θT T x₀), norm_nonneg θInf])]
      have haux_le : s T * ‖RTplus T x₀‖ ≤ (2 * ‖θInf‖ + 2) * (C₁ + 1) := by
        rw [haux]
        have h1 : ‖θT T x₀‖ + ‖θInf‖ + 1 ≤ 2 * ‖θInf‖ + 2 := by linarith
        have h2 : s T * ((‖θT T x₀‖ + ‖θInf‖ + 1) * ‖θT T x₀ - θInf‖) =
            (‖θT T x₀‖ + ‖θInf‖ + 1) * (s T * ‖θT T x₀ - θInf‖) := by ring
        rw [h2]
        exact mul_le_mul h1 hθT.le (mul_nonneg hs_nn (norm_nonneg _))
          (by linarith [norm_nonneg θInf])
      have hsum_le : excessRisk μ (linearModel f (θT T x₀)) mInf mDag +
          |generalizationError μ (fun t ↦ Φ t x₀) T (linearModel f (θT T x₀)) mDag| ≤
          3 * C₂ * ‖RTplus T x₀‖ + |GTplus T x₀| := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le hs_nn
      have hC_step : s T * (3 * C₂ * ‖RTplus T x₀‖ + |GTplus T x₀|) =
          3 * C₂ * (s T * ‖RTplus T x₀‖) + s T * |GTplus T x₀| := by ring
      rw [hC_step] at hmul
      have h3C : 3 * C₂ * (s T * ‖RTplus T x₀‖) ≤ 3 * C₂ * ((2 * ‖θInf‖ + 2) * (C₁ + 1)) :=
        mul_le_mul_of_nonneg_left haux_le (by positivity)
      dsimp [C_tot]; linarith
    have hR_nonneg : ∀ T : ℝ, 0 ≤ excessRisk μ (linearModel f (θT T x₀)) mInf mDag := fun T ↦
      excessRisk_nonneg_of_ergodic (Φ := Φ) (𝒜 := 𝒜) (μ := μ) (f := f) (mDag := mDag) (θT T x₀)
    exact ⟨⟨C_tot, hev_tot⟩,
      limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
        (Eventually.frequently (Eventually.of_forall fun T ↦
          mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hR_nonneg T) (abs_nonneg _))))) hev_tot⟩
  exact ⟨⟨ℰR, ℰG, MR, MG, hMR_psd, hMG_psd, hℰR_clt, hℰG_clt, hbounds_ae⟩,
    ⟨C_tot, hC_tot_pos, htot_lil⟩⟩

end Theorem51

end Papers.arxiv_2107_06658
