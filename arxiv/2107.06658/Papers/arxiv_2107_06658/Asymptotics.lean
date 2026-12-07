module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.CramerWold
public import Papers.arxiv_2107_06658.HolderFlow

import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Parameter Asymptotics (`arXiv:2107.06658`, Lemma 8.1)

Formalizes the normal-equation error identity and asymptotic parameter theorem in Section 8.1
(Appendix, `\label{eq:errorth}`, Lemma 8.1 `\label{lem:1}`) of Matthew E. Levine and Andrew M.
Stuart, *A Framework for Machine Learning of Model Error in Dynamical Systems*
(`arXiv:2107.06658v3`):

1. **Normal-equation algebraic error identity** (`thetaT_sub_thetaInf_eq`, `\label{eq:errorth}`):
   whenever `A_T` and `A_∞` are invertible,
   `θ_T* - θ_∞* = A_T⁻¹ ((b_T - b_∞) - (A_T - A_∞) θ_∞*)`.
2. **Lemma 8.1 (`\label{lem:1}`, `lemma_A1_theta_asymptotics`)**: under Assumptions `\label{asp:1}`
   (`IsErgodicFlowCLTLIL`) and `\label{asp:2}` (`IsHolderInvertibleBasis`),
   - `θ_T* → θ_∞*` `μ`-a.s. as `T → ∞`,
   - there exists `M : Matrix (Fin p) (Fin p) ℝ` with `M.PosSemidef` such that
     `√T • (θ_T* - θ_∞*) ⇒ N(0, M)` as `T → ∞`,
   - there exists `C > 0` such that `μ`-a.s., `√(T / log(log T)) * ‖θ_T* - θ_∞*‖` is eventually
     bounded above with `limsup ≤ C`.

## Main declarations

* `Papers.arxiv_2107_06658.tendsto_matrix_inv_of_isUnit`: continuity of matrix inversion on
  invertible matrices along any filter.
* `Papers.arxiv_2107_06658.eventually_isUnit_matrix_of_tendsto`: eventual invertibility of
  matrices converging to an invertible limit.
* `Papers.arxiv_2107_06658.thetaT_sub_thetaInf_eq`: normal-equation error identity
  `\label{eq:errorth}`.
* `Papers.arxiv_2107_06658.centeredTimeAvg_finset_sum_of_eqOn`: linearity of centered Birkhoff
  averages for finite combinations on the attractor `𝒜`.
* `Papers.arxiv_2107_06658.ae_tendsto_empGram`: almost-sure convergence `A_T → A_∞`.
* `Papers.arxiv_2107_06658.lemma_A1_theta_asymptotics`: Lemma 8.1 (`\label{lem:1}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 8.1 (Appendix) equation `\label{eq:errorth}` (line 3023): `thetaT_sub_thetaInf_eq`.
* Section 8.1 (Appendix) Lemma 8.1 (`\label{lem:1}`, lines 3002–3059): `lemma_A1_theta_asymptotics`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section LemmaA1

variable {d p : ℕ}

/-- Matrix inversion is continuous along any filter converging to a `IsUnit` matrix. -/
lemma tendsto_matrix_inv_of_isUnit {α : Type*} {l : Filter α}
    {M_seq : α → Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsUnit M) (hlim : Tendsto M_seq l (𝓝 M)) :
    Tendsto (fun n ↦ (M_seq n)⁻¹) l (𝓝 M⁻¹) := by
  have hdet_ne : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hcont : ContinuousAt Inv.inv M := by
    apply continuousAt_matrix_inv M
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet_ne
  exact hcont.tendsto.comp hlim

/-- Any matrix family converging to a `IsUnit` matrix is eventually `IsUnit`. -/
lemma eventually_isUnit_matrix_of_tendsto {α : Type*} {l : Filter α}
    {M_seq : α → Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsUnit M) (hlim : Tendsto M_seq l (𝓝 M)) :
    ∀ᶠ n in l, IsUnit (M_seq n) := by
  have hdet_ne : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hdet : Tendsto (fun n ↦ (M_seq n).det) l (𝓝 M.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hlim
  filter_upwards [hdet.eventually (isOpen_ne.mem_nhds hdet_ne)] with n hn
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)

/-- **Algebraic error identity `\label{eq:errorth}`**:
whenever `A_T` and `A_∞` are invertible (`IsUnit`),
`θ_T* - θ_∞* = A_T⁻¹ ((b_T - b_∞) - (A_T - A_∞) θ_∞*)`. -/
theorem thetaT_sub_thetaInf_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {traj : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hInf : IsUnit (popGram μ f)) (hAT : IsUnit (empGram f traj T)) :
    thetaT f mDag traj T - thetaInf μ f mDag =
      (empGram f traj T)⁻¹.toEuclideanLin
        ((empRhs f mDag traj T - popRhs μ f mDag) -
          (empGram f traj T - popGram μ f).toEuclideanLin (thetaInf μ f mDag)) := by
  have hdetInf : IsUnit (popGram μ f).det := (Matrix.isUnit_iff_isUnit_det _).mp hInf
  have hdetT : IsUnit (empGram f traj T).det := (Matrix.isUnit_iff_isUnit_det _).mp hAT
  have hAInf : (popGram μ f).toEuclideanLin (thetaInf μ f mDag) = popRhs μ f mDag := by
    rw [thetaInf_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetInf, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hAT_mul : (empGram f traj T).toEuclideanLin (thetaT f mDag traj T - thetaInf μ f mDag) =
      (empRhs f mDag traj T - popRhs μ f mDag) -
        (empGram f traj T - popGram μ f).toEuclideanLin (thetaInf μ f mDag) := by
    rw [map_sub, thetaT_def]
    have h1 : (empGram f traj T).toEuclideanLin
        ((empGram f traj T)⁻¹.toEuclideanLin (empRhs f mDag traj T)) = empRhs f mDag traj T := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec, WithLp.toLp_ofLp]
    rw [h1, map_sub, LinearMap.sub_apply, hAInf]
    abel
  rw [← hAT_mul]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Linearity of `centeredTimeAvg` over finite sums agreeing with `ψu` on the attractor `𝒜`. -/
lemma centeredTimeAvg_finset_sum_of_eqOn {ι : Type*} [Fintype ι]
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ]
    (coeff : ι → ℝ) {obs : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hobs : ∀ k, IsHolderContinuous (obs k))
    {ψu : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψu_eq : ∀ x ∈ 𝒜, ψu x = ∑ k : ι, coeff k * obs k x)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ 𝒜) {T : ℝ} (hT0 : 0 ≤ T) :
    centeredTimeAvg μ Φ ψu T x₀ = ∑ k : ι, coeff k * centeredTimeAvg μ Φ (obs k) T x₀ := by
  let _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
  have hsum_int : ∫ x, ψu x ∂μ = ∑ k : ι, coeff k * ∫ x, obs k x ∂μ := by
    have heq_int : ∫ x, ψu x ∂μ = ∫ x, (∑ k : ι, coeff k * obs k x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
      exact hψu_eq x hx
    rw [heq_int, integral_finsetSum Finset.univ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    · have hcont : Continuous (fun x ↦ coeff k * obs k x) :=
        continuous_const.mul (hobs k).continuous
      obtain ⟨M, hM⟩ := hErg.isCompact_attractor.exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
      filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
      exact hM x hx
  have hsum_time : timeAvg ψu (fun t ↦ Φ t x₀) T =
      ∑ k : ι, coeff k * timeAvg (obs k) (fun t ↦ Φ t x₀) T := by
    rw [timeAvg_def]
    have hcongr : (∫ t in (0 : ℝ)..T, ψu (Φ t x₀)) =
        ∫ t in (0 : ℝ)..T, ∑ k : ι, coeff k * obs k (Φ t x₀) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT0] at ht
      exact hψu_eq (Φ t x₀) (hErg.invariant_attractor x₀ hx₀ t ht.1)
    rw [hcongr, intervalIntegral.integral_finsetSum (f := fun k t ↦ coeff k * obs k (Φ t x₀))
      fun k _ ↦ (continuous_const.mul ((hobs k).continuous.comp
        (Φ.continuous continuous_id continuous_const))).intervalIntegrable 0 T,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [timeAvg_def, intervalIntegral.integral_const_mul]; ring
  rw [centeredTimeAvg_def, hsum_time, hsum_int, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [centeredTimeAvg_def]; ring

/-- Almost-sure convergence of the empirical Gram matrix `A_T(x₀) → A_∞` as `T → ∞`. -/
lemma ae_tendsto_empGram {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {𝒜 : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ] [hBas : IsHolderInvertibleBasis μ f mDag] :
    ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ empGram f (fun t ↦ Φ t x₀) T) atTop (𝓝 (popGram μ f)) := by
  have hentry : ∀ i j : Fin p, ∀ᵐ x₀ ∂μ,
      Tendsto (fun T : ℝ ↦ empGram f (fun t ↦ Φ t x₀) T i j) atTop (𝓝 (popGram μ f i j)) :=
    fun i j ↦ hErg.ae_tendsto_timeAvg
      ((hBas.isHolder_basis i).continuous.inner (hBas.isHolder_basis j).continuous)
  have hall : ∀ᵐ x₀ ∂μ, ∀ i j : Fin p,
      Tendsto (fun T : ℝ ↦ empGram f (fun t ↦ Φ t x₀) T i j) atTop (𝓝 (popGram μ f i j)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j
  exact hall.mono fun x₀ hx₀ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hx₀ i j

/-- **Lemma 8.1 (`\label{lem:1}`)**: under Assumptions `\label{asp:1}` (`IsErgodicFlowCLTLIL Φ 𝒜 μ`)
and `\label{asp:2}` (`IsHolderInvertibleBasis μ f mDag`):
1. `θ_T*(x₀) → θ_∞*` as `T → ∞` for `μ`-a.e. `x₀`;
2. there exists a symmetric positive semidefinite matrix `M ∈ ℝ^{p × p}` such that
   `√T • (θ_T* - θ_∞*) ⇒ N(0, M)` as `T → ∞` with respect to `x₀ ~ μ`;
3. there exists a constant `C > 0` such that for `μ`-a.e. `x₀`,
   `√(T / log(log T)) * ‖θ_T*(x₀) - θ_∞*‖` is bounded above at `∞` and
   `limsup_{T → ∞} √(T / log(log T)) * ‖θ_T*(x₀) - θ_∞*‖ ≤ C`. -/
theorem lemma_A1_theta_asymptotics
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ]
    [hBas : IsHolderInvertibleBasis μ f mDag] :
    have _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
    (∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ thetaT f mDag (fun t ↦ Φ t x₀) T) atTop
      (𝓝 (thetaInf μ f mDag))) ∧
    (∃ M : Matrix (Fin p) (Fin p) ℝ, M.PosSemidef ∧
      TendstoInDistribution
        (fun (T : ℝ) x₀ ↦ Real.sqrt T • (thetaT f mDag (fun t ↦ Φ t x₀) T - thetaInf μ f mDag))
        atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (fun _ ↦ μ) (multivariateGaussian 0 M)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᵐ x₀ ∂μ,
      IsBoundedUnder (· ≤ ·) atTop
        (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          ‖thetaT f mDag (fun t ↦ Φ t x₀) T - thetaInf μ f mDag‖) ∧
      limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
        ‖thetaT f mDag (fun t ↦ Φ t x₀) T - thetaInf μ f mDag‖) atTop ≤ C) := by
  let _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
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
  let AT : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin p) (Fin p) ℝ :=
    fun T x₀ ↦ empGram f (fun t ↦ Φ t x₀) T
  let bT : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun T x₀ ↦ empRhs f mDag (fun t ↦ Φ t x₀) T
  let AInf : Matrix (Fin p) (Fin p) ℝ := popGram μ f
  let bInf : EuclideanSpace ℝ (Fin p) := popRhs μ f mDag
  let θInf : EuclideanSpace ℝ (Fin p) := thetaInf μ f mDag
  have hAT_meas (T : ℝ) : Measurable (AT T) :=
    measurable_empGram_flow (fun ℓ ↦ (hBas.isHolder_basis ℓ).continuous) T
  have hbT_meas (T : ℝ) : Measurable (bT T) :=
    measurable_empRhs_flow (fun ℓ ↦ (hBas.isHolder_basis ℓ).continuous)
      hBas.contDiff_mDag.continuous T
  have hθT_meas (T : ℝ) : Measurable (fun x₀ ↦ thetaT f mDag (fun t ↦ Φ t x₀) T) :=
    measurable_thetaT_flow (fun ℓ ↦ (hBas.isHolder_basis ℓ).continuous)
      hBas.contDiff_mDag.continuous T
  have hAT_ae : ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ AT T x₀) atTop (𝓝 AInf) :=
    ae_tendsto_empGram (Φ := Φ) (𝒜 := 𝒜) (μ := μ) (f := f) (mDag := mDag)
  have hbT_ae : ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ bT T x₀) atTop (𝓝 bInf) := by
    have hentry : ∀ j : Fin p, ∀ᵐ x₀ ∂μ,
        Tendsto (fun T : ℝ ↦ (bT T x₀).ofLp j) atTop (𝓝 (bInf.ofLp j)) := fun j ↦
      hErg.ae_tendsto_timeAvg
        (hBas.contDiff_mDag.continuous.inner (hBas.isHolder_basis j).continuous)
    have hall : ∀ᵐ x₀ ∂μ, ∀ j : Fin p,
        Tendsto (fun T : ℝ ↦ (bT T x₀).ofLp j) atTop (𝓝 (bInf.ofLp j)) :=
      ae_all_iff.mpr hentry
    exact hall.mono fun x₀ hx₀ ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr hx₀)
  have hθT_ae : ∀ᵐ x₀ ∂μ,
      Tendsto (fun T : ℝ ↦ thetaT f mDag (fun t ↦ Φ t x₀) T) atTop (𝓝 θInf) := by
    filter_upwards [hAT_ae, hbT_ae] with x₀ hA hB
    have hinv : Tendsto (fun T : ℝ ↦ (AT T x₀)⁻¹) atTop (𝓝 AInf⁻¹) :=
      tendsto_matrix_inv_of_isUnit hBas.isUnit_popGram hA
    have hcoord (k : Fin p) :
        Tendsto (fun T : ℝ ↦ ∑ j : Fin p, (AT T x₀)⁻¹ k j * (bT T x₀).ofLp j)
          atTop (𝓝 (∑ j : Fin p, AInf⁻¹ k j * bInf.ofLp j)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦
        ((Continuous.matrix_elem continuous_id k j).continuousAt.tendsto.comp hinv).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).continuousAt.tendsto).comp hB)
    have hvec := (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hcoord)
    have heqT : (fun T : ℝ ↦ WithLp.toLp 2
        (fun k : Fin p ↦ ∑ j : Fin p, (AT T x₀)⁻¹ k j * (bT T x₀).ofLp j)) =
        fun T : ℝ ↦ thetaT f mDag (fun t ↦ Φ t x₀) T := by
      ext T k
      simp [thetaT_def, AT, bT, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    have heqInf : WithLp.toLp 2 (fun k : Fin p ↦ ∑ j : Fin p, AInf⁻¹ k j * bInf.ofLp j) = θInf := by
      ext k
      simp [θInf, thetaInf_def, AInf, bInf, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    rw [Function.comp_def, heqT, heqInf] at hvec
    exact hvec
  let W : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) := fun T x₀ ↦
    Real.sqrt T • ((bT T x₀ - bInf) - (AT T x₀ - AInf).toEuclideanLin θInf)
  have hW_meas (T : ℝ) : AEMeasurable (W T) μ := by
    have h1 : Measurable (fun x₀ ↦ bT T x₀ - bInf) := (hbT_meas T).sub measurable_const
    have hAT_sub_meas : Measurable (fun x₀ ↦ AT T x₀ - AInf) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (Matrix.measurable_apply.comp (hAT_meas T)).sub measurable_const
    have h2 : Measurable (fun x₀ ↦ (AT T x₀ - AInf).toEuclideanLin θInf) :=
      (continuous_toEuclideanLin_const θInf).measurable.comp hAT_sub_meas
    exact ((h1.sub h2).const_smul (Real.sqrt T)).aemeasurable
  have hW_1d : ∀ u : EuclideanSpace ℝ (Fin p), ∃ σ : ℝ≥0,
      TendstoInDistribution (fun (T : ℝ) x₀ ↦ ⟪W T x₀, u⟫_ℝ) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (gaussianReal 0 (σ ^ 2)) := by
    intro u
    let idx := Fin p ⊕ (Fin p × Fin p)
    let coeff : idx → ℝ := fun k ↦ match k with
      | Sum.inl i => u.ofLp i
      | Sum.inr (i, j) => -(u.ofLp i * θInf.ofLp j)
    let obs : idx → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ match k with
      | Sum.inl i => ψb i
      | Sum.inr (i, j) => ψA i j
    have hobs_hold : ∀ k : idx, IsHolderContinuous (obs k) := by
      rintro (i | ⟨i, j⟩)
      · exact hψb_hold i
      · exact hψA_hold i j
    obtain ⟨ψu, hψu_hold, hψu_eq⟩ := exists_isHolderContinuous_eqOn_finset_sum
      (Finset.univ : Finset idx) hErg.isCompact_attractor coeff (fun k _ ↦ hobs_hold k)
    obtain ⟨σ, hσ_clt, _⟩ := hErg.exists_clt_lil ψu hψu_hold
    refine ⟨σ, ?_⟩
    have hmatch : ∀ᵐ x₀ ∂μ, ∀ᶠ T : ℝ in atTop,
        ⟪W T x₀, u⟫_ℝ = Real.sqrt T * centeredTimeAvg μ Φ ψu T x₀ := by
      filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x₀ hx₀
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
      have hψu_avg := centeredTimeAvg_finset_sum_of_eqOn (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
        coeff hobs_hold hψu_eq hx₀ hT0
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
      dsimp only [W]
      rw [real_inner_smul_left, hψu_avg]
      congr 1
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, coeff, obs]
      calc
        ∑ i : Fin p, u.ofLp i * ((bT T x₀).ofLp i - bInf.ofLp i -
            ∑ j : Fin p, (AT T x₀ i j - AInf i j) * θInf.ofLp j)
            = (∑ i : Fin p, u.ofLp i * ((bT T x₀).ofLp i - bInf.ofLp i)) +
              ∑ i : Fin p, ∑ j : Fin p, -(u.ofLp i * θInf.ofLp j) * (AT T x₀ i j - AInf i j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ by rw [hb_coord i]
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [hA_coord i j]
    exact tendstoInDistribution_congr_ae_eventually_eq_real hσ_clt
      (fun T ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hW_meas T))
      hmatch
  obtain ⟨MW, hMW_psd, hW_clt⟩ := exists_multivariateGaussian_of_forall_inner_clt hW_meas hW_1d
  let M_lim : Matrix (Fin p) (Fin p) ℝ := AInf⁻¹ * MW * AInf⁻¹ᵀ
  have hM_psd : M_lim.PosSemidef := by
    simpa [M_lim, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hMW_psd.mul_mul_conjTranspose_same AInf⁻¹
  have hATinv_meas (T : ℝ) : AEMeasurable (fun x₀ ↦ (AT T x₀)⁻¹) μ :=
    (TauCeti.measurable_matrix_inv.comp (hAT_meas T)).aemeasurable
  have hATinv_ae : ∀ᵐ x₀ ∂μ, Tendsto (fun T : ℝ ↦ (AT T x₀)⁻¹) atTop (𝓝 AInf⁻¹) :=
    hAT_ae.mono fun x₀ hx₀ ↦ tendsto_matrix_inv_of_isUnit hBas.isUnit_popGram hx₀
  have hSlutsky := tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_ae_real
    hW_clt hATinv_meas hATinv_ae
  have hlaw_target :
      (multivariateGaussian 0 MW).map (fun z ↦ AInf⁻¹.toEuclideanLin z) =
        multivariateGaussian 0 M_lim := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
      hMW_psd AInf⁻¹ 0
    simpa [M_lim] using h
  have hATinvW_clt : TendstoInDistribution (fun T x₀ ↦ (AT T x₀)⁻¹.toEuclideanLin (W T x₀))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun _ ↦ μ) (multivariateGaussian 0 M_lim) :=
    tendstoInDistribution_congr_target hSlutsky aemeasurable_id
      (hlaw_target.trans Measure.map_id.symm)
  have hθ_eq_ae : ∀ᵐ x₀ ∂μ, ∀ᶠ T : ℝ in atTop,
      Real.sqrt T • (thetaT f mDag (fun t ↦ Φ t x₀) T - θInf) =
        (AT T x₀)⁻¹.toEuclideanLin (W T x₀) := by
    filter_upwards [hAT_ae] with x₀ hx₀
    filter_upwards [eventually_isUnit_matrix_of_tendsto hBas.isUnit_popGram hx₀] with T hunitT
    rw [thetaT_sub_thetaInf_eq hBas.isUnit_popGram hunitT]
    dsimp only [W, AT, bT, AInf, bInf, θInf]
    rw [map_smul]
  have hθ_clt : TendstoInDistribution
      (fun (T : ℝ) x₀ ↦ Real.sqrt T • (thetaT f mDag (fun t ↦ Φ t x₀) T - θInf))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun _ ↦ μ) (multivariateGaussian 0 M_lim) :=
    tendstoInDistribution_congr_ae_eventually_eq_real hATinvW_clt
      (fun T ↦ (((hθT_meas T).sub measurable_const).const_smul (Real.sqrt T)).aemeasurable)
      hθ_eq_ae
  have hCA_ex : ∀ i j : Fin p, ∃ Cij : ℝ, 0 ≤ Cij ∧ ∀ᵐ x₀ ∂μ,
      IsBoundedUnder (· ≤ ·) atTop
        (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) * |AT T x₀ i j - AInf i j|) ∧
      limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
        |AT T x₀ i j - AInf i j|) atTop ≤ Cij := fun i j ↦ by
    obtain ⟨Cij, hCij_nn, hae⟩ := exists_lil_abs_bound_of_eqOn_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
      (φ := fun x ↦ ⟪f i x, f j x⟫_ℝ) (hψA_hold i j) (fun x hx ↦ (hψA_eq i j x hx).symm)
    refine ⟨Cij, hCij_nn, hae.mono fun x₀ hx₀ ↦ ?_⟩
    have heq_f : ∀ T,
        centeredTimeAvg μ Φ (fun x ↦ ⟪f i x, f j x⟫_ℝ) T x₀ = AT T x₀ i j - AInf i j :=
      fun _ ↦ rfl
    simpa only [heq_f] using hx₀
  choose CA hCA_nn hCA_ae using hCA_ex
  have hCb_ex : ∀ j : Fin p, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ᵐ x₀ ∂μ,
      IsBoundedUnder (· ≤ ·) atTop
        (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) * |(bT T x₀).ofLp j - bInf.ofLp j|) ∧
      limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
        |(bT T x₀).ofLp j - bInf.ofLp j|) atTop ≤ Cj := fun j ↦ by
    obtain ⟨Cj, hCj_nn, hae⟩ := exists_lil_abs_bound_of_eqOn_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)
      (φ := fun x ↦ ⟪mDag x, f j x⟫_ℝ) (hψb_hold j) (fun x hx ↦ (hψb_eq j x hx).symm)
    refine ⟨Cj, hCj_nn, hae.mono fun x₀ hx₀ ↦ ?_⟩
    have heq_f : ∀ T, centeredTimeAvg μ Φ (fun x ↦ ⟪mDag x, f j x⟫_ℝ) T x₀ =
        (bT T x₀).ofLp j - bInf.ofLp j := fun _ ↦ rfl
    simpa only [heq_f] using hx₀
  choose Cb hCb_nn hCb_ae using hCb_ex
  let opAInf : ℝ := ‖AInf⁻¹.toEuclideanLin.toContinuousLinearMap‖
  let C_vec : ℝ := ∑ i : Fin p, (Cb i + ∑ j : Fin p, CA i j * |θInf.ofLp j|)
  let C_lil : ℝ := (opAInf + 1) * (C_vec + 1)
  have hC_lil_pos : 0 < C_lil := by
    have h1 : 0 ≤ C_vec := Finset.sum_nonneg fun i _ ↦
      add_nonneg (hCb_nn i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCA_nn i j) (abs_nonneg _))
    have h2 : 0 ≤ opAInf := norm_nonneg _
    dsimp [C_lil]; positivity
  have hθ_lil : ∀ᵐ x₀ ∂μ,
      IsBoundedUnder (· ≤ ·) atTop
        (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          ‖thetaT f mDag (fun t ↦ Φ t x₀) T - θInf‖) ∧
      limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
        ‖thetaT f mDag (fun t ↦ Φ t x₀) T - θInf‖) atTop ≤ C_lil := by
    have hCA_all : ∀ᵐ x₀ ∂μ, ∀ i j : Fin p,
        IsBoundedUnder (· ≤ ·) atTop
          (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) * |AT T x₀ i j - AInf i j|) ∧
        limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          |AT T x₀ i j - AInf i j|) atTop ≤ CA i j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hCA_ae i j
    have hCb_all : ∀ᵐ x₀ ∂μ, ∀ j : Fin p,
        IsBoundedUnder (· ≤ ·) atTop
          (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) * |(bT T x₀).ofLp j - bInf.ofLp j|) ∧
        limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          |(bT T x₀).ofLp j - bInf.ofLp j|) atTop ≤ Cb j :=
      ae_all_iff.mpr hCb_ae
    filter_upwards [hAT_ae, hCA_all, hCb_all] with x₀ hx₀ hA_lil hb_lil
    let s : ℝ → ℝ := fun T ↦ Real.sqrt (T / Real.log (Real.log T))
    have hop_tendsto : Tendsto (fun T : ℝ ↦ ‖(AT T x₀)⁻¹.toEuclideanLin.toContinuousLinearMap‖)
        atTop (𝓝 opAInf) := by
      have hinv := tendsto_matrix_inv_of_isUnit hBas.isUnit_popGram hx₀
      have hlin_cont : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦
          M.toEuclideanLin.toContinuousLinearMap) := by
        let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
          { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
            map_add' := fun M N ↦ by ext v i; simp [Matrix.toEuclideanLin]
            map_smul' := fun c M ↦ by ext v i; simp [Matrix.toEuclideanLin] }
        exact L.continuous_of_finiteDimensional
      exact (continuous_norm.comp hlin_cont).continuousAt.tendsto.comp hinv
    have hev_op : ∀ᶠ T : ℝ in atTop,
        ‖(AT T x₀)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ opAInf + 1 :=
      (hop_tendsto.eventually (gt_mem_nhds (by linarith : opAInf < opAInf + 1))).mono fun _ h ↦ h.le
    have hev_bound :
        ∀ᶠ T : ℝ in atTop, s T * ‖thetaT f mDag (fun t ↦ Φ t x₀) T - θInf‖ ≤ C_lil := by
      let δe : ℝ := (1 : ℝ) / (((p : ℝ) + 1) * (1 + ∑ j : Fin p, |θInf.ofLp j|))
      have hδe : 0 < δe := by
        have : 0 ≤ ∑ j : Fin p, |θInf.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [δe]; positivity
      have hev_b : ∀ i : Fin p, ∀ᶠ T : ℝ in atTop,
          s T * |(bT T x₀).ofLp i - bInf.ofLp i| < Cb i + δe := fun i ↦
        eventually_lt_of_limsup_lt (lt_of_le_of_lt (hb_lil i).2 (by linarith)) (hb_lil i).1
      have hev_A : ∀ i j : Fin p, ∀ᶠ T : ℝ in atTop,
          s T * |AT T x₀ i j - AInf i j| < CA i j + δe := fun i j ↦
        eventually_lt_of_limsup_lt (lt_of_le_of_lt (hA_lil i j).2 (by linarith)) (hA_lil i j).1
      have hev_b_all : ∀ᶠ T : ℝ in atTop, ∀ i : Fin p,
          s T * |(bT T x₀).ofLp i - bInf.ofLp i| < Cb i + δe :=
        eventually_all.mpr hev_b
      have hev_A_all : ∀ᶠ T : ℝ in atTop, ∀ i j : Fin p,
          s T * |AT T x₀ i j - AInf i j| < CA i j + δe :=
        eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hev_A i j
      filter_upwards [eventually_isUnit_matrix_of_tendsto hBas.isUnit_popGram hx₀,
        hev_op, hev_b_all, hev_A_all] with T hunitT hop hb_lt hA_lt
      rw [thetaT_sub_thetaInf_eq hBas.isUnit_popGram hunitT]
      set v := (bT T x₀ - bInf) - (AT T x₀ - AInf).toEuclideanLin θInf
      have hv_op : ‖(AT T x₀)⁻¹.toEuclideanLin v‖ ≤ (opAInf + 1) * ‖v‖ := by
        have h1 := ((AT T x₀)⁻¹.toEuclideanLin.toContinuousLinearMap).le_opNorm v
        exact h1.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
      have hl2_l1 : ‖v‖ ≤ ∑ i : Fin p, |v.ofLp i| := by
        rw [EuclideanSpace.norm_eq]
        have hsq : ∑ i : Fin p, ‖v.ofLp i‖ ^ 2 ≤ (∑ i : Fin p, |v.ofLp i|) ^ 2 := by
          simp_rw [Real.norm_eq_abs]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
        exact (Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      have hsv : s T * ‖v‖ ≤ C_vec + 1 := by
        have hs_nn : 0 ≤ s T := Real.sqrt_nonneg _
        have h1 : s T * ‖v‖ ≤ ∑ i : Fin p, s T * |v.ofLp i| := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hl2_l1 hs_nn
        have h2 : ∑ i : Fin p, s T * |v.ofLp i| ≤
            ∑ i : Fin p, ((Cb i + ∑ j : Fin p, CA i j * |θInf.ofLp j|) +
              δe * (1 + ∑ j : Fin p, |θInf.ofLp j|)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hvi : |v.ofLp i| ≤ |(bT T x₀).ofLp i - bInf.ofLp i| +
              ∑ j : Fin p, |AT T x₀ i j - AInf i j| * |θInf.ofLp j| := by
            have heq : v.ofLp i = ((bT T x₀).ofLp i - bInf.ofLp i) -
                ∑ j : Fin p, (AT T x₀ i j - AInf i j) * θInf.ofLp j := by
              simp only [v, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
                Matrix.mulVec, dotProduct, Matrix.sub_apply]
            rw [heq]
            calc
              |((bT T x₀).ofLp i - bInf.ofLp i) -
                  ∑ j : Fin p, (AT T x₀ i j - AInf i j) * θInf.ofLp j|
                  ≤ |(bT T x₀).ofLp i - bInf.ofLp i| +
                    |∑ j : Fin p, (AT T x₀ i j - AInf i j) * θInf.ofLp j| := abs_sub _ _
              _ ≤ |(bT T x₀).ofLp i - bInf.ofLp i| +
                    ∑ j : Fin p, |(AT T x₀ i j - AInf i j) * θInf.ofLp j| := by
                gcongr
                exact Finset.abs_sum_le_sum_abs _ _
              _ = _ := by simp_rw [abs_mul]
          have hmul := mul_le_mul_of_nonneg_left hvi hs_nn
          rw [mul_add, Finset.mul_sum] at hmul
          have hsum_j : ∑ j : Fin p, s T * (|AT T x₀ i j - AInf i j| * |θInf.ofLp j|) ≤
              ∑ j : Fin p, (CA i j + δe) * |θInf.ofLp j| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hA_lt i j).le (abs_nonneg _)
          have hsum_split : ∑ j : Fin p, (CA i j + δe) * |θInf.ofLp j| =
              (∑ j : Fin p, CA i j * |θInf.ofLp j|) + δe * ∑ j : Fin p, |θInf.ofLp j| := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith [hb_lt i]
        have h3 : ∑ i : Fin p, ((Cb i + ∑ j : Fin p, CA i j * |θInf.ofLp j|) +
              δe * (1 + ∑ j : Fin p, |θInf.ofLp j|)) ≤ C_vec + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have htail : (p : ℝ) * (δe * (1 + ∑ j : Fin p, |θInf.ofLp j|)) ≤ 1 := by
            have hpos : 0 < 1 + ∑ j : Fin p, |θInf.ofLp j| := by
              have : 0 ≤ ∑ j : Fin p, |θInf.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
              linarith
            have heq : (p : ℝ) * (δe * (1 + ∑ j : Fin p, |θInf.ofLp j|)) =
                (p : ℝ) / ((p : ℝ) + 1) := by
              dsimp [δe]; field_simp
            rw [heq, div_le_one (by positivity)]; linarith
          dsimp [C_vec]; linarith
        exact h1.trans (h2.trans h3)
      have hs_nn : 0 ≤ s T := Real.sqrt_nonneg _
      have hop_nn : 0 ≤ opAInf + 1 := by dsimp [opAInf]; positivity
      calc
        s T * ‖(AT T x₀)⁻¹.toEuclideanLin v‖ ≤ s T * ((opAInf + 1) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hv_op hs_nn
        _ = (opAInf + 1) * (s T * ‖v‖) := by ring
        _ ≤ (opAInf + 1) * (C_vec + 1) := mul_le_mul_of_nonneg_left hsv hop_nn
    exact ⟨⟨C_lil, hev_bound⟩,
      limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
        (Eventually.frequently (Eventually.of_forall fun T ↦
          mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))) hev_bound⟩
  exact ⟨hθT_ae, ⟨M_lim, hM_psd, hθ_clt⟩, ⟨C_lil, hC_lil_pos, hθ_lil⟩⟩

end LemmaA1

end Papers.arxiv_2107_06658
