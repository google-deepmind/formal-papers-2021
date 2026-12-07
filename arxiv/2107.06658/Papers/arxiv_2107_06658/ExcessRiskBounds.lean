module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06658.HolderFlow

import Papers.arxiv_2107_06658.NormalEquations

/-!
# Deterministic Excess Risk and Generalization Error Bounds (`arXiv:2107.06658`, Lemma 8.2)

Formalizes Lemma 8.2 (`\label{lem:2}`) and excess-risk nonnegativity from Section 8.1 (Appendix)
of Matthew E. Levine and Andrew M. Stuart, *A Framework for Machine Learning of Model Error in
Dynamical Systems* (`arXiv:2107.06658v3`):

1. **Lemma 8.2 (`\label{lem:2}`, `lemma_A2_excess_gen_bounds`)**: deterministic
   Lipschitz–quadratic bounds relating excess risk `R_T` and generalization error `G_T` to the
   auxiliary variables `R_T^+ = (‖θ_T*‖ + ‖θ_∞*‖ + 1) • (θ_T* - θ_∞*)` and
   `G_T^+ = ℐ_T(m_∞*) - ℒ_μ(m_∞*, m†)` for any trajectory starting on the compact invariant
   attractor `𝒜`.
2. **Nonnegativity of excess risk (`excessRisk_nonneg_of_ergodic`)**: under Assumptions
   `\label{asp:1}` and `\label{asp:2}`, `θ_∞*` minimizes the `L²(μ)` population loss, so
   `0 ≤ excessRisk μ (linearModel f θ) (linearModel f (thetaInf μ f mDag)) mDag` for every
   parameter `θ ∈ ℝ^p`.

## Main declarations

* `Papers.arxiv_2107_06658.lemma_A2_excess_gen_bounds`: Lemma 8.2 (`\label{lem:2}`).
* `Papers.arxiv_2107_06658.excessRisk_nonneg_of_ergodic`: nonnegativity of excess risk relative
  to the population normal-equation minimizer `θ_∞*`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 8.1 (Appendix) Lemma 8.2 (`\label{lem:2}`, lines 3067–3104): `lemma_A2_excess_gen_bounds`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section LemmaA2

variable {d p : ℕ}

/-- **Lemma 8.2 (`\label{lem:2}`)**: under Assumptions `\label{asp:1}` (`IsErgodicFlowCLTLIL Φ 𝒜 μ`)
and `\label{asp:2}` (`IsHolderInvertibleBasis μ f mDag`), there exists a constant `C > 0` such that
for every initial condition `x₀ ∈ 𝒜` and every horizon `T > 0`, along the trajectory
`traj(t) = Φ_t(x₀)` with `m_T* = linearModel f θ_T*` and `m_∞* = linearModel f θ_∞*`:
1. `excessRisk μ m_T* m_∞* m† ≤ C * ‖auxExcessVec θ_T* θ_∞*‖`;
2. `|generalizationError μ traj T m_T* m†| ≤
    2 * C * ‖auxExcessVec θ_T* θ_∞*‖ + |auxGenErr μ traj T m_∞* m†|`. -/
theorem lemma_A2_excess_gen_bounds
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ]
    [hBas : IsHolderInvertibleBasis μ f mDag] :
    ∃ C : ℝ, 0 < C ∧ ∀ x₀ ∈ 𝒜, ∀ T : ℝ, 0 < T →
      let traj := fun t : ℝ ↦ Φ t x₀
      let θT := thetaT f mDag traj T
      let θInf := thetaInf μ f mDag
      let mT := linearModel f θT
      let mInf := linearModel f θInf
      excessRisk μ mT mInf mDag ≤ C * ‖auxExcessVec θT θInf‖ ∧
      |generalizationError μ traj T mT mDag| ≤
        2 * C * ‖auxExcessVec θT θInf‖ + |auxGenErr μ traj T mInf mDag| := by
  let _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
  have hf_bdd : ∀ ℓ : Fin p, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ 𝒜, ‖f ℓ x‖ ≤ M := fun ℓ ↦ by
    obtain ⟨M, hM⟩ := hErg.isCompact_attractor.exists_bound_of_continuousOn
      (hBas.isHolder_basis ℓ).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose Mf hMf_nn hMf using hf_bdd
  obtain ⟨Mm_raw, hMm_raw⟩ := hErg.isCompact_attractor.exists_bound_of_continuousOn
    hBas.contDiff_mDag.continuous.continuousOn
  let Mm : ℝ := max Mm_raw 0
  have hMm_nn : 0 ≤ Mm := le_max_right _ _
  have hMm : ∀ x ∈ 𝒜, ‖mDag x‖ ≤ Mm := fun x hx ↦ (hMm_raw x hx).trans (le_max_left _ _)
  let Kf : ℝ := Real.sqrt (∑ ℓ : Fin p, Mf ℓ ^ 2)
  have hKf_nn : 0 ≤ Kf := Real.sqrt_nonneg _
  have hlin_bound : ∀ (θ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ 𝒜 → ‖linearModel f θ x‖ ≤ Kf * ‖θ‖ := by
    intro θ x hx
    rw [linearModel_def]
    calc
      ‖∑ ℓ : Fin p, θ.ofLp ℓ • f ℓ x‖ ≤ ∑ ℓ : Fin p, ‖θ.ofLp ℓ • f ℓ x‖ :=
        norm_sum_le _ _
      _ = ∑ ℓ : Fin p, |θ.ofLp ℓ| * ‖f ℓ x‖ := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ ℓ : Fin p, |θ.ofLp ℓ| * Mf ℓ :=
        Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hMf ℓ x hx) (abs_nonneg _)
      _ ≤ Real.sqrt (∑ ℓ : Fin p, |θ.ofLp ℓ| ^ 2) * Real.sqrt (∑ ℓ : Fin p, Mf ℓ ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
          (fun ℓ ↦ |θ.ofLp ℓ|) Mf
        have hsqrt := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (abs_nonneg _) (hMf_nn ℓ)),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
        exact hsqrt
      _ = Kf * ‖θ‖ := by
        rw [EuclideanSpace.norm_eq]
        simp_rw [Real.norm_eq_abs]
        dsimp [Kf]; ring
  let C : ℝ := max (Kf * (Kf + 2 * Mm)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlin_cont (θ : EuclideanSpace ℝ (Fin p)) : Continuous (linearModel f θ) := by
    have heq : linearModel f θ = fun x ↦ ∑ ℓ : Fin p, θ.ofLp ℓ • f ℓ x :=
      funext (linearModel_def f θ)
    rw [heq]
    refine continuous_finsetSum Finset.univ fun ℓ _ ↦ ?_
    have hc := (hBas.isHolder_basis ℓ).continuous
    fun_prop
  have hpt_bound (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ 𝒜) :
      |‖linearModel f θ₁ x - mDag x‖ ^ 2 - ‖linearModel f θ₂ x - mDag x‖ ^ 2| ≤
        C * ‖auxExcessVec θ₁ θ₂‖ := by
    have hdiff_id : ‖linearModel f θ₁ x - mDag x‖ ^ 2 - ‖linearModel f θ₂ x - mDag x‖ ^ 2 =
        ⟪linearModel f (θ₁ - θ₂) x,
          linearModel f θ₁ x + linearModel f θ₂ x - (2 : ℝ) • mDag x⟫_ℝ := by
      have h1 : linearModel f (θ₁ - θ₂) x =
          (linearModel f θ₁ x - mDag x) - (linearModel f θ₂ x - mDag x) := by
        rw [linearModel_sub]; abel
      have h2 : linearModel f θ₁ x + linearModel f θ₂ x - (2 : ℝ) • mDag x =
          (linearModel f θ₁ x - mDag x) + (linearModel f θ₂ x - mDag x) := by
        rw [two_smul ℝ]; abel
      rw [h1, h2, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (linearModel f θ₂ x - mDag x)]
      ring
    rw [hdiff_id]
    have h1 : ‖linearModel f (θ₁ - θ₂) x‖ ≤ Kf * ‖θ₁ - θ₂‖ := hlin_bound (θ₁ - θ₂) x hx
    have h2 : ‖linearModel f θ₁ x + linearModel f θ₂ x - (2 : ℝ) • mDag x‖ ≤
        (Kf + 2 * Mm) * (‖θ₁‖ + ‖θ₂‖ + 1) := by
      have htri : ‖linearModel f θ₁ x + linearModel f θ₂ x - (2 : ℝ) • mDag x‖ ≤
          ‖linearModel f θ₁ x‖ + ‖linearModel f θ₂ x‖ + 2 * ‖mDag x‖ := by
        calc
          ‖linearModel f θ₁ x + linearModel f θ₂ x - (2 : ℝ) • mDag x‖
              ≤ ‖linearModel f θ₁ x + linearModel f θ₂ x‖ + ‖(2 : ℝ) • mDag x‖ := norm_sub_le _ _
          _ ≤ (‖linearModel f θ₁ x‖ + ‖linearModel f θ₂ x‖) + ‖(2 : ℝ) • mDag x‖ := by
            gcongr; exact norm_add_le _ _
          _ = ‖linearModel f θ₁ x‖ + ‖linearModel f θ₂ x‖ + 2 * ‖mDag x‖ := by
            rw [norm_smul, Real.norm_ofNat]
      have ha := hlin_bound θ₁ x hx
      have hb := hlin_bound θ₂ x hx
      have hm := hMm x hx
      nlinarith [norm_nonneg θ₁, norm_nonneg θ₂]
    have hnorm_aux : ‖auxExcessVec θ₁ θ₂‖ = (‖θ₁‖ + ‖θ₂‖ + 1) * ‖θ₁ - θ₂‖ := by
      rw [auxExcessVec_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [norm_nonneg θ₁, norm_nonneg θ₂])]
    calc
      |⟪linearModel f (θ₁ - θ₂) x,
          linearModel f θ₁ x + linearModel f θ₂ x - (2 : ℝ) • mDag x⟫_ℝ|
          ≤ ‖linearModel f (θ₁ - θ₂) x‖ *
            ‖linearModel f θ₁ x + linearModel f θ₂ x - (2 : ℝ) • mDag x‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (Kf * ‖θ₁ - θ₂‖) * ((Kf + 2 * Mm) * (‖θ₁‖ + ‖θ₂‖ + 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (Kf * (Kf + 2 * Mm)) * ((‖θ₁‖ + ‖θ₂‖ + 1) * ‖θ₁ - θ₂‖) := by ring
      _ ≤ C * ‖auxExcessVec θ₁ θ₂‖ := by
        rw [hnorm_aux]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (by linarith [norm_nonneg θ₁, norm_nonneg θ₂]) (norm_nonneg _))
  refine ⟨C, hC_pos, fun x₀ hx₀ T hT ↦ ?_⟩
  intro traj θT θInf mT mInf
  have hint_pop (θ : EuclideanSpace ℝ (Fin p)) :
      Integrable (fun x ↦ ‖linearModel f θ x - mDag x‖ ^ 2) μ := by
    have hcont : Continuous (fun x ↦ ‖linearModel f θ x - mDag x‖ ^ 2) :=
      (((hlin_cont θ).sub hBas.contDiff_mDag.continuous).norm).pow 2
    obtain ⟨B, hB⟩ := hErg.isCompact_attractor.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable B ?_
    filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
    exact hB x hx
  have hRT_abs : |excessRisk μ mT mInf mDag| ≤ C * ‖auxExcessVec θT θInf‖ := by
    rw [excessRisk_def, populationLoss_def, populationLoss_def,
      ← integral_sub (hint_pop θT) (hint_pop θInf)]
    calc
      |∫ x, (‖mT x - mDag x‖ ^ 2 - ‖mInf x - mDag x‖ ^ 2) ∂μ|
          ≤ ∫ x, |‖mT x - mDag x‖ ^ 2 - ‖mInf x - mDag x‖ ^ 2| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ ‖mT x - mDag x‖ ^ 2 - ‖mInf x - mDag x‖ ^ 2)
      _ ≤ ∫ _x, C * ‖auxExcessVec θT θInf‖ ∂μ := by
        refine integral_mono_ae ((hint_pop θT).sub (hint_pop θInf)).abs (integrable_const _) ?_
        filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
        exact hpt_bound θT θInf hx
      _ = C * ‖auxExcessVec θT θInf‖ := by simp
  have hRT : excessRisk μ mT mInf mDag ≤ C * ‖auxExcessVec θT θInf‖ :=
    (le_abs_self _).trans hRT_abs
  have hIT_abs : |empiricalLoss traj T mT mDag - empiricalLoss traj T mInf mDag| ≤
      C * ‖auxExcessVec θT θInf‖ := by
    have hcont_t (θ : EuclideanSpace ℝ (Fin p)) :
        Continuous (fun t ↦ ‖linearModel f θ (traj t) - mDag (traj t)‖ ^ 2) := by
      have htr : Continuous traj := Φ.continuous continuous_id continuous_const
      exact
        ((((hlin_cont θ).comp htr).sub (hBas.contDiff_mDag.continuous.comp htr)).norm).pow 2
    rw [empiricalLoss_def, empiricalLoss_def, ← mul_sub,
      ← intervalIntegral.integral_sub ((hcont_t θT).intervalIntegrable 0 T)
        ((hcont_t θInf).intervalIntegrable 0 T),
      abs_mul, abs_of_pos (inv_pos.mpr hT)]
    have hnorm_int : |∫ t in (0 : ℝ)..T, (‖mT (traj t) - mDag (traj t)‖ ^ 2 -
          ‖mInf (traj t) - mDag (traj t)‖ ^ 2)| ≤ C * ‖auxExcessVec θT θInf‖ * T := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (C := C * ‖auxExcessVec θT θInf‖) fun t ht ↦ by
          rw [uIoc_of_le hT.le] at ht
          rw [Real.norm_eq_abs]
          exact hpt_bound θT θInf (hErg.invariant_attractor x₀ hx₀ t ht.1.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hle
      exact hle
    calc
      T⁻¹ * |∫ t in (0 : ℝ)..T, (‖mT (traj t) - mDag (traj t)‖ ^ 2 -
          ‖mInf (traj t) - mDag (traj t)‖ ^ 2)|
          ≤ T⁻¹ * (C * ‖auxExcessVec θT θInf‖ * T) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hT.le)
      _ = C * ‖auxExcessVec θT θInf‖ := by field_simp
  have hG_decomp : generalizationError μ traj T mT mDag =
      (empiricalLoss traj T mT mDag - empiricalLoss traj T mInf mDag) +
        auxGenErr μ traj T mInf mDag - excessRisk μ mT mInf mDag := by
    rw [generalizationError_def, auxGenErr_def, excessRisk_def]; ring
  have hGT : |generalizationError μ traj T mT mDag| ≤
      2 * C * ‖auxExcessVec θT θInf‖ + |auxGenErr μ traj T mInf mDag| := by
    rw [hG_decomp]
    calc
      |(empiricalLoss traj T mT mDag - empiricalLoss traj T mInf mDag) +
          auxGenErr μ traj T mInf mDag - excessRisk μ mT mInf mDag|
          ≤ |(empiricalLoss traj T mT mDag - empiricalLoss traj T mInf mDag) +
              auxGenErr μ traj T mInf mDag| + |excessRisk μ mT mInf mDag| := abs_sub _ _
      _ ≤ (|empiricalLoss traj T mT mDag - empiricalLoss traj T mInf mDag| +
            |auxGenErr μ traj T mInf mDag|) + |excessRisk μ mT mInf mDag| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (C * ‖auxExcessVec θT θInf‖ + |auxGenErr μ traj T mInf mDag|) +
            C * ‖auxExcessVec θT θInf‖ := by linarith
      _ = 2 * C * ‖auxExcessVec θT θInf‖ + |auxGenErr μ traj T mInf mDag| := by ring
  exact ⟨hRT, hGT⟩

/-- Under Assumptions `\label{asp:1}` and `\label{asp:2}`, the population excess risk relative to
`thetaInf μ f mDag` is always nonnegative. -/
theorem excessRisk_nonneg_of_ergodic
    {Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))} {𝒜 : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [hErg : IsErgodicFlowCLTLIL Φ 𝒜 μ] [hBas : IsHolderInvertibleBasis μ f mDag]
    (θ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ excessRisk μ (linearModel f θ) (linearModel f (thetaInf μ f mDag)) mDag := by
  let _ : IsProbabilityMeasure μ := hErg.isProbabilityMeasure
  have hf_L2 : ∀ ℓ : Fin p, MemLp (f ℓ) 2 μ := fun ℓ ↦ by
    obtain ⟨M, hM⟩ := hErg.isCompact_attractor.exists_bound_of_continuousOn
      (hBas.isHolder_basis ℓ).continuous.continuousOn
    refine MemLp.of_bound (hBas.isHolder_basis ℓ).continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
    exact hM x hx
  have hm_L2 : MemLp mDag 2 μ := by
    obtain ⟨M, hM⟩ := hErg.isCompact_attractor.exists_bound_of_continuousOn
      hBas.contDiff_mDag.continuous.continuousOn
    refine MemLp.of_bound hBas.contDiff_mDag.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_mem_attractor (Φ := Φ) (𝒜 := 𝒜) (μ := μ)] with x hx
    exact hM x hx
  obtain ⟨θstar, ⟨hmin, _⟩, huniq⟩ :=
    existsUnique_globalMinimizer_populationLoss_linearModel hf_L2 hm_L2 hBas.isUnit_popGram
  have hstar_eq : θstar = thetaInf μ f mDag := by
    have hdet : IsUnit (popGram μ f).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hBas.isUnit_popGram
    have hinf_norm : (popGram μ f).toEuclideanLin (thetaInf μ f mDag) = popRhs μ f mDag := by
      rw [thetaInf_def]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]
    have hinf_min : ∀ θ', populationLoss μ (linearModel f (thetaInf μ f mDag)) mDag ≤
        populationLoss μ (linearModel f θ') mDag := fun θ' ↦ by
      have h := populationLoss_linearModel_add_sub hf_L2 hm_L2
        (thetaInf μ f mDag) (θ' - thetaInf μ f mDag)
      rw [add_sub_cancel, hinf_norm, sub_self, inner_zero_left, mul_zero, zero_add] at h
      have hnn : 0 ≤ ∫ x, ‖linearModel f (θ' - thetaInf μ f mDag) x‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    exact (huniq (thetaInf μ f mDag) ⟨hinf_min, hinf_norm⟩).symm
  rw [hstar_eq] at hmin
  exact sub_nonneg.mpr (hmin θ)

end LemmaA2

end Papers.arxiv_2107_06658
