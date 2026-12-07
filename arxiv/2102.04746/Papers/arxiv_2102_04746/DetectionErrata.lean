module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_04746.Detection
public import Papers.arxiv_2102_04746.MeshPartitions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Section 6.2 Counterexample for Single-Species Nonlinear Estimator

Formalizes the Section 6.2 counterexample on $\Omega = (0, 1)^3$ (`unitCube3D`) showing that
evaluating $\eta_{\Phi,i}^k$ at the single-species density $s_{h,i}^k$ instead of the global
density $s_h^k = \sum_{j=1}^s s_{h,j}^k$ (eq. (6.12c) of `arXiv:2102.04746v2`, line 700) strictly
underestimates the true step-$k$ error when $s \ge 2$ and $\Phi^k$ is nonlinear.

## Main declarations

- `erratum_error_components_nonlinear_phi_split_unitCube3D`: explicit two-species witness on
  $\Omega = (0, 1)^3$ with $\tau_k = 1$, exact linear data, $s_h^{k-1} = n^{k-1}$, and zero
  remainder fluxes satisfying `IsStronglyEquilibratedSpeciesFlux` while the literal species
  estimator sum is strictly less than the true step-$k$ error.

## Source correspondence

- Section 6.2, Theorem 6.3 (`\label{thm:errorcomponents}`, `\label{finalestimate}`, eq. (6.12c)):
  `erratum_error_components_nonlinear_phi_split_unitCube3D`.

## Formalization notes

- Refutes literal eq. (6.12c) when $s \ge 2$ and $\Phi^k$ is nonlinear (see
  `Papers/arxiv-2102.04746/Detection.lean` and `README.md#formalization-notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient ContDiff

variable {d : ℕ} {Ω : Opens (Euc d)} {ι : Type*} [Fintype ι]

/-! ### Benchmark counterexample on $\Omega = (0, 1)^3$ for single-species $\eta_{\Phi,i}^k$ -/

private lemma contDiff_spatialGrad_of_testFunction (φ : 𝓓(Ω, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialGrad (φ : Euc d → ℝ)) := by
  let dφ : 𝓓(Ω, Euc d →L[ℝ] ℝ) := TestFunction.fderivCLM ℝ ⊤ ⊤ φ
  have hdφ : (dφ : Euc d → Euc d →L[ℝ] ℝ) = fderiv ℝ (φ : Euc d → ℝ) :=
    TestFunction.fderivCLM_apply_of_le φ le_top
  have heq : spatialGrad (φ : Euc d → ℝ) = fun x =>
      ∑ j : Fin d, (dφ x (EuclideanSpace.single j 1)) • EuclideanSpace.single j (1 : ℝ) := by
    ext x k; rw [spatialGrad_apply, ← hdφ]; simp [Pi.single_apply]
  rw [heq]
  exact ContDiff.sum fun j _ =>
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff).comp
      dφ.contDiff).smul contDiff_const

private def unitTauLinearCoeff (f : HMinus1 3 unitCube3D) : StepCoeff 3 unitCube3D :=
  { τ := 1, τ_pos := one_pos, r := fun _ => 0, b := fun _ => 0, α := fun _ => 0,
    g := fun _ => 1, f := f, R := 1 / 2, R_pos := by norm_num, R_max := 0,
    R_max_nonneg := by norm_num, B_max := 0, B_max_nonneg := by norm_num, α_max := 0,
    α_max_nonneg := by norm_num, G := 1, G_pos := one_pos, G_max := 1, G_le_G_max := le_rfl,
    r_measurable := aestronglyMeasurable_const, r_bound := fun _ _ => by norm_num,
    r_l2_bound := fun _ => by simp, b_measurable := aestronglyMeasurable_const,
    b_bound := fun _ _ => by norm_num, α_measurable := aestronglyMeasurable_const,
    α_bound := fun _ _ => by norm_num, γ_pos := by norm_num,
    g_measurable := aestronglyMeasurable_const, g_symm := fun _ _ => Matrix.isSymm_one,
    g_elliptic := fun _ _ ζ => by
      have h := real_inner_self_eq_norm_sq ζ
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      rw [Matrix.one_mulVec, one_mul, h],
    g_upper := fun _ _ η ζ => by
      have h := abs_real_inner_le_norm ζ η
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm ‖ζ‖ ‖η‖] at h
      simpa only [Matrix.one_mulVec, one_mul] using h }

private lemma exists_testFunction_pos_mean_unitCube3D :
    ∃ φ : 𝓓(unitCube3D, ℝ),
      h01OfTestFunction φ ∈ H01Nonneg 3 unitCube3D ∧
      0 < ex1MeanFunctional (h01OfTestFunction φ) := by
  have hx₀ : ex1InitialState.meanTrait ∈ (unitCube3D : Set (Euc 3)) :=
    ex1InitialState_meanTrait_mem_unitCube3D
  obtain ⟨g, hgs, hgc, hg, hg_Icc, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (unitCube3D.isOpen.mem_nhds hx₀)
  let φ : 𝓓(unitCube3D, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w : H01 3 unitCube3D := h01OfTestFunction φ
  have hw_ae := h01ValueL_h01OfTestFunction_ae φ
  have hw_cone : w ∈ H01Nonneg 3 unitCube3D := by
    rw [mem_H01Nonneg_iff]
    exact hw_ae.mono fun y hy => hy.symm ▸ (hg_Icc (mem_range_self y)).1
  have hw_ne : w ≠ 0 := h01OfTestFunction_ne_zero (x₀ := ex1InitialState.meanTrait)
    ((show (φ : Euc 3 → ℝ) ex1InitialState.meanTrait = 1 from hgx) ▸ one_ne_zero)
  have hw_val_pos : 0 < ‖h01ValueL w‖ :=
    norm_pos_iff.mpr fun h0 => hw_ne (h01ValueL_injective (h0.trans h01ValueL.map_zero.symm))
  have hw_sq_le_mean : ‖h01ValueL w‖ ^ 2 ≤ ex1MeanFunctional w := by
    have h1 : ⟪h01ValueL w, h01ValueL w⟫_ℝ = ‖h01ValueL w‖ ^ 2 :=
      real_inner_self_eq_norm_sq (h01ValueL w)
    rw [L2.inner_def] at h1; rw [← h1, ex1MeanFunctional_apply]
    have hint2 : Integrable (fun x => h01ValueL w x) (domainMeasure unitCube3D) :=
      ((hg.continuous.integrable_of_hasCompactSupport hgc).mono_measure
        Measure.restrict_le_self).congr (hw_ae.mono fun _ hx => hx.symm)
    refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (h01ValueL w) (h01ValueL w)) hint2 ?_
    refine hw_ae.mono fun x hx => ?_
    dsimp only
    rw [real_inner_self_eq_norm_mul_norm]
    change |h01ValueL w x| * |h01ValueL w x| ≤ h01ValueL w x
    have hφx : (φ : Euc 3 → ℝ) x = g x := rfl
    rw [hx, hφx, abs_mul_abs_self]
    have hgb := hg_Icc (mem_range_self x)
    nlinarith [hgb.1, hgb.2]
  exact ⟨φ, hw_cone, lt_of_lt_of_le (sq_pos_of_pos hw_val_pos) hw_sq_le_mean⟩

private lemma mass_integrand_eq_inner_of_r_zero (τ : ℝ) {r : ℝ} (hr : r = 0) (a b : ℝ) :
    (1 - τ * r) * (a * b) = ⟪a, b⟫_ℝ := by
  rw [hr, RCLike.inner_apply, conj_trivial]; ring

private lemma grad_integral_eq_l2Functional (hΩ : IsBounded (Ω : Set (Euc d)))
    (F : Euc d → Euc d) (hF_c1 : ContDiff ℝ 1 F)
    (c : StepCoeff d Ω) (f_h : L2Scalar d Ω) (u v : H01 d Ω)
    (hg : ∀ x, c.g x = 1)
    (hgrad_ae : (h01GradL u : Euc d → Euc d) =ᵐ[domainMeasure Ω] fun x => -F x)
    (hf_ae : (f_h : Euc d → ℝ) =ᵐ[domainMeasure Ω] spatialDiv F) :
    ∫ x, ⟪matVec (c.g x) (h01GradL u x), h01GradL v x⟫_ℝ ∂(domainMeasure Ω) =
      l2Functional f_h v := by
  let σ : HDiv d Ω := hDivOfContDiff hΩ hF_c1
  have hF_lp := memLp_of_contDiff_on_bounded hΩ hF_c1
  have hdiv_lp := memLp_spatialDiv_of_contDiff_on_bounded hΩ hF_c1
  have hibp := hDiv_integral_inner_grad_add_mul_value_eq_zero σ v
  rw [hDivOfContDiff_field hΩ hF_c1, hDivOfContDiff_div hΩ hF_c1] at hibp
  have hdiv_eq_fh : ∫ x, (hdiv_lp.toLp (spatialDiv F)) x * h01ValueL v x ∂(domainMeasure Ω) =
      l2Functional f_h v :=
    (integral_congr_ae ((hdiv_lp.coeFn_toLp.and hf_ae).mono fun x ⟨h1, h2⟩ =>
      congrArg (· * h01ValueL v x) (h1.trans h2.symm))).trans (l2Functional_integral f_h v).symm
  have h1 : ∫ x, ⟪matVec (c.g x) (h01GradL u x), h01GradL v x⟫_ℝ ∂(domainMeasure Ω) =
      -∫ x, ⟪(hF_lp.toLp F) x, h01GradL v x⟫_ℝ ∂(domainMeasure Ω) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae, hF_lp.coeFn_toLp] with x hgu hFx
    have hmat : matVec (c.g x) (-F x) = -F x := by
      rw [hg x]; ext j; simp [matVec_def]
    rw [hgu, hmat, hFx, inner_neg_left]
  rw [h1, ← hdiv_eq_fh]
  exact neg_eq_iff_add_eq_zero.mpr hibp

private lemma residual_cancel_algebra {R E M F P τ : ℝ}
    (hR : R = τ * F + M) (hE : E = M + τ * F) (hτ : τ = 1) :
    R - E - τ * P = -P := by
  rw [hR, hE, hτ]; ring

private lemma residualFunctional_two_smul_testFunction_apply (hΩ : IsBounded (Ω : Set (Euc d)))
    (φ : 𝓓(Ω, ℝ)) (c : StepCoeff d Ω) (a : NonlinearAssum c) (f_h : L2Scalar d Ω)
    (u : H01 d Ω) (hu : u = (2 : ℝ) • h01OfTestFunction φ)
    (hτ : c.τ = 1) (hr : ∀ x, c.r x = 0) (hg : ∀ x, c.g x = 1) (hf : c.f = l2Functional f_h)
    (hf_ae : (f_h : Euc d → ℝ) =ᵐ[domainMeasure Ω]
      spatialDiv (fun x => (-2 : ℝ) • spatialGrad (φ : Euc d → ℝ) x))
    (v : H01 d Ω) :
    residualFunctional c a u u v = -(a.Φ u u v) := by
  have hF_c1 : ContDiff ℝ 1 (fun x => (-2 : ℝ) • spatialGrad (φ : Euc d → ℝ) x) :=
    ((contDiff_spatialGrad_of_testFunction φ).const_smul (-2 : ℝ)).of_le (by simp)
  have hu_grad : h01GradL u = (2 : ℝ) • h01GradL (h01OfTestFunction φ) :=
    (congrArg h01GradL hu).trans (h01GradL.map_smul (2 : ℝ) (h01OfTestFunction φ))
  have hgrad_ae : (h01GradL u : Euc d → Euc d) =ᵐ[domainMeasure Ω]
      fun x => -((-2 : ℝ) • spatialGrad (φ : Euc d → ℝ) x) :=
    Filter.EventuallyEq.trans
      (Eventually.of_forall (congrFun (congrArg (fun g : L2Vec d Ω => (g : Euc d → Euc d))
        hu_grad)))
      ((Lp.coeFn_smul (2 : ℝ) (h01GradL (h01OfTestFunction φ))).trans
        ((h01GradL_h01OfTestFunction_ae φ).mono fun x hx => by
          rw [Pi.smul_apply, hx]; dsimp only; rw [neg_smul, neg_neg]))
  have hgrad_int := grad_integral_eq_l2Functional hΩ _ hF_c1 c f_h u v hg hgrad_ae hf_ae
  have hmass_int : ∫ x, (1 - c.τ * c.r x) * (h01ValueL u x * h01ValueL v x) ∂(domainMeasure Ω) =
      ⟪h01ValueL u, h01ValueL v⟫_ℝ :=
    (integral_congr_ae (Eventually.of_forall fun x =>
      mass_integrand_eq_inner_of_r_zero c.τ (hr x) (h01ValueL u x) (h01ValueL v x))).trans
      (L2.inner_def (𝕜 := ℝ) (h01ValueL u) (h01ValueL v)).symm
  have hfv : c.f v = l2Functional f_h v := congrArg (fun ξ : HMinus1 d Ω => ξ v) hf
  have hrhs : rhsFunctional c u v = c.τ * l2Functional f_h v + ⟪h01ValueL u, h01ValueL v⟫_ℝ :=
    (rhsFunctional_apply c u v).trans
      (congrArg (fun t => c.τ * t + ⟪h01ValueL u, h01ValueL v⟫_ℝ) hfv)
  have henergy : energyInner c u v = ⟪h01ValueL u, h01ValueL v⟫_ℝ + c.τ * l2Functional f_h v :=
    (energyInner_def c u v).trans
      (congrArg₂ HAdd.hAdd hmass_int (congrArg (c.τ * ·) hgrad_int))
  exact (residualFunctional_apply c a u u v).trans
    (residual_cancel_algebra hrhs henergy hτ)

private lemma residualFunctional_two_smul_testFunction (hΩ : IsBounded (Ω : Set (Euc d)))
    (φ : 𝓓(Ω, ℝ)) (c : StepCoeff d Ω) (a : NonlinearAssum c) (f_h : L2Scalar d Ω)
    (u : H01 d Ω) (hu : u = (2 : ℝ) • h01OfTestFunction φ)
    (hτ : c.τ = 1) (hr : ∀ x, c.r x = 0) (hg : ∀ x, c.g x = 1) (hf : c.f = l2Functional f_h)
    (hf_ae : (f_h : Euc d → ℝ) =ᵐ[domainMeasure Ω]
      spatialDiv (fun x => (-2 : ℝ) • spatialGrad (φ : Euc d → ℝ) x)) :
    residualFunctional c a u u = -a.Φ u u :=
  ContinuousLinearMap.ext fun v =>
    (residualFunctional_two_smul_testFunction_apply hΩ φ c a f_h u hu hτ hr hg hf hf_ae v).trans
      (neg_apply (a.Φ u u) v).symm

private lemma smooth_equilibration_zero_rem_two_identical (φ : 𝓓(unitCube3D, ℝ))
    (c : StepCoeff 3 unitCube3D) (approx : DiscreteStepApprox 3 unitCube3D)
    (s_h : H01 3 unitCube3D) (s_curr : Fin 2 → H01 3 unitCube3D)
    (hτ : c.τ = 1) (hr_h : ∀ x, approx.r_h x = 0) (hg_h : ∀ x, approx.g_h x = 1)
    (hΦ_h : approx.Φ_h (globalDensityRecH01 unitCube3D s_curr)
      (globalDensityRecH01 unitCube3D s_curr) = 0)
    (hf_ae : (approx.f_h : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D]
      spatialDiv (fun x => (-2 : ℝ) • spatialGrad (φ : Euc 3 → ℝ) x))
    (hs_curr : s_curr = fun _ => h01OfTestFunction φ)
    (hs_h : s_h = (2 : ℝ) • h01OfTestFunction φ) :
    ∃ σ_h : HDiv 3 unitCube3D,
      IsStronglyEquilibratedSpeciesFlux c approx s_h s_curr (fun _ => 0) σ_h := by
  subst hs_curr
  let F : Euc 3 → Euc 3 := fun x => (-2 : ℝ) • spatialGrad (φ : Euc 3 → ℝ) x
  have hgrad_c1 : ContDiff ℝ 1 (spatialGrad (φ : Euc 3 → ℝ)) :=
    (contDiff_spatialGrad_of_testFunction φ).of_le (by simp)
  let s_smooth : Fin 2 → Euc 3 → ℝ := fun _ => φ
  have hflux_eq : ∀ i : Fin 2,
      (fun y => matVec (approx.g_h y) (spatialGrad (s_smooth i) y)) =
        spatialGrad (φ : Euc 3 → ℝ) := fun _ => by
    ext y j; dsimp only [s_smooth]; rw [hg_h y]; simp [matVec_def]
  have hdiff_flux : ∀ i : Fin 2,
      ContDiff ℝ 1 (fun y => matVec (approx.g_h y) (spatialGrad (s_smooth i) y)) :=
    fun i => (hflux_eq i).symm ▸ hgrad_c1
  have hF_div : ∀ x, spatialDiv F x = -2 * spatialDiv (spatialGrad (φ : Euc 3 → ℝ)) x := fun x => by
    have hsm : F = fun y => -(spatialGrad (φ : Euc 3 → ℝ) y + spatialGrad (φ : Euc 3 → ℝ) y) := by
      ext y j; dsimp only [F]; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    have hd : ∀ j : Fin 3,
        DifferentiableAt ℝ (fun y => (spatialGrad (φ : Euc 3 → ℝ) y).ofLp j) x := fun j =>
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgrad_c1).differentiable one_ne_zero) x
    rw [hsm, spatialDiv_neg, spatialDiv_add hd hd]; ring
  have hr_eq : ∀ i : Fin 2,
      speciesDiscreteResidual c.τ (spatialDiv F) (fun x => 2 * (φ : Euc 3 → ℝ) x) approx.r_h
        approx.g_h (fun _ _ => 0) s_smooth i = fun _ => 0 := fun i => by
    ext x
    rw [speciesDiscreteResidual_def, hflux_eq i, hF_div x, hr_h x, hτ]
    dsimp only [s_smooth]; ring
  have hr_c1 : ∀ i : Fin 2, ContDiff ℝ 1
      (speciesDiscreteResidual c.τ (spatialDiv F) (fun x => 2 * (φ : Euc 3 → ℝ) x) approx.r_h
        approx.g_h (fun _ _ => 0) s_smooth i) := fun i => (hr_eq i).symm ▸ contDiff_const
  have hprev_ae : (h01ValueL s_h : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D]
      fun x => 2 * (φ : Euc 3 → ℝ) x := by
    rw [hs_h, h01ValueL.map_smul]
    filter_upwards [Lp.coeFn_smul (2 : ℝ) (h01ValueL (h01OfTestFunction φ)),
      h01ValueL_h01OfTestFunction_ae φ] with x hsm hx
    rw [hsm, Pi.smul_apply, smul_eq_mul, hx]
  have hΦ_ae :
      (approx.Φ_h (globalDensityRecH01 unitCube3D (fun _ : Fin 2 => h01OfTestFunction φ))
        (globalDensityRecH01 unitCube3D (fun _ : Fin 2 => h01OfTestFunction φ)) : Euc 3 → ℝ)
      =ᵐ[domainMeasure unitCube3D] fun _ => ∑ _i : Fin 2, (0 : ℝ) := by
    rw [hΦ_h]
    exact (Lp.coeFn_zero ℝ 2 (domainMeasure unitCube3D)).mono fun _ hx => by rw [hx]; simp
  have heq_raw := isStronglyEquilibratedSpeciesFlux_of_smooth (s := 2) (d := 3)
    (by decide) (by decide) isBounded_unitCube3D c approx (spatialDiv F)
    (fun x => 2 * (φ : Euc 3 → ℝ) x) (fun _ => 0) (fun _ _ => 0) s_smooth
    (fun _ => φ.contDiff.of_le (by simp)) hdiff_flux hr_c1 hf_ae hprev_ae
    (fun _ => h01ValueL_h01OfTestFunction_ae φ) (fun _ => h01GradL_h01OfTestFunction_ae φ) hΦ_ae
  let r_hi := speciesDiscreteResidual c.τ (spatialDiv F) (fun x => 2 * (φ : Euc 3 → ℝ) x)
    approx.r_h approx.g_h (fun _ _ => 0) s_smooth
  have hrem_zero_fn : ∀ i : Fin 2,
      remFluxSpecies c.τ (fun _ => 0) r_hi i = fun _ => 0 := fun i => by
    ext x j; rw [remFluxSpecies_apply]
    have hz : ∀ ζ, r_hi i (replaceCoord x j ζ) = 0 := fun ζ => congrFun (hr_eq i) _
    simp [hz]
  have hσ_rem_zero : ∀ i : Fin 2,
      (memLp_of_contDiff_on_bounded isBounded_unitCube3D
        (contDiff_remFluxSpecies c.τ (fun _ => 0) (hr_c1 i))).toLp
        (remFluxSpecies c.τ (fun _ => 0) r_hi i) = (0 : L2Vec 3 unitCube3D) := fun i => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_of_contDiff_on_bounded isBounded_unitCube3D
      (contDiff_remFluxSpecies c.τ (fun _ => 0) (hr_c1 i))),
      Lp.coeFn_zero (Euc 3) 2 (domainMeasure unitCube3D)] with x hx hx0
    rw [hx, hrem_zero_fn i, hx0]; rfl
  have hfun_rem : (fun i : Fin 2 =>
      (memLp_of_contDiff_on_bounded isBounded_unitCube3D
        (contDiff_remFluxSpecies c.τ (fun _ => 0) (hr_c1 i))).toLp
        (remFluxSpecies c.τ (fun _ => 0) r_hi i)) = fun _ => (0 : L2Vec 3 unitCube3D) :=
    funext hσ_rem_zero
  dsimp only at heq_raw; rw [hfun_rem] at heq_raw
  exact ⟨_, heq_raw⟩

private lemma rankOneNonlinearAssum_Φ_apply₂ (c : StepCoeff 3 unitCube3D)
    (u v : H01 3 unitCube3D) :
    (rankOneNonlinearAssum c).Φ u v = rankOneInteractionOp u v :=
  DFunLike.congr_fun (congrFun (rankOneNonlinearAssum_Φ c) u) v

private lemma rankOneInteractionOp_smul_self {u : H01 3 unitCube3D}
    (hu : u ∈ H01Nonneg 3 unitCube3D) {k : ℝ} (hk : 0 ≤ k) :
    rankOneInteractionOp (k • u) (k • u) =
      (k ^ 2 * ex1MeanFunctional u ^ 2) • ex1MeanFunctional :=
  ContinuousLinearMap.ext fun w => by
    have hku : k • u ∈ H01Nonneg 3 unitCube3D := smul_mem_H01Nonneg hk hu
    simp only [rankOneInteractionOp_apply_of_mem_H01Nonneg hku, smul_apply,
      ex1MeanFunctional.map_smul, smul_eq_mul]
    ring

private lemma rankOneInteractionOp_self {u : H01 3 unitCube3D}
    (hu : u ∈ H01Nonneg 3 unitCube3D) :
    rankOneInteractionOp u u = (ex1MeanFunctional u ^ 2) • ex1MeanFunctional :=
  ContinuousLinearMap.ext fun w => by
    simp only [rankOneInteractionOp_apply_of_mem_H01Nonneg hu, smul_apply, smul_eq_mul]
    ring

private lemma exactLinear_species_estimators_eq (mesh : ConvexMesh 3 unitCube3D ι)
    (c : StepCoeff 3 unitCube3D) (f_h : L2Scalar 3 unitCube3D)
    {w : H01 3 unitCube3D} (hw : w ∈ H01Nonneg 3 unitCube3D)
    (hτ : c.τ = 1) (hf : c.f = l2Functional f_h) :
    let approx := DiscreteStepApprox.ofExactLinear c f_h
    let s_curr : Fin 2 → H01 3 unitCube3D := fun _ => w
    (∀ i : Fin 2,
      paperEtaRemSpeciesGlobal mesh c (fun _ => 0) i = 0 ∧
      paperEtaRDataSpeciesGlobal mesh c approx s_curr i = 0 ∧
      paperEtaGSpeciesGlobal mesh c approx s_curr i = 0) ∧
    etaF c approx = 0 ∧
    (∀ i : Fin 2, paperEtaPhiSpecies c (rankOneNonlinearAssum c) approx s_curr i =
      ex1MeanFunctional w ^ 2 * energyDualNorm c ex1MeanFunctional) := by
  have hzero_est : ∀ i : Fin 2,
      paperEtaRemSpeciesGlobal mesh c (fun _ => 0) i = 0 ∧
      paperEtaRDataSpeciesGlobal mesh c (DiscreteStepApprox.ofExactLinear c f_h) (fun _ => w) i =
        0 ∧
      paperEtaGSpeciesGlobal mesh c (DiscreteStepApprox.ofExactLinear c f_h) (fun _ => w) i =
        0 := fun i => by
    have hrem0 : ∀ K, paperEtaRemSpeciesLocal mesh c (fun _ => 0) i K = 0 := fun K => by
      rw [paperEtaRemSpeciesLocal_def]
      have hae : ((0 : L2Vec 3 unitCube3D) : Euc 3 → Euc 3)
          =ᵐ[volume.restrict (mesh.cell K : Set (Euc 3))] fun _ => 0 :=
        (Lp.coeFn_zero (Euc 3) 2 (domainMeasure unitCube3D)).filter_mono
          (ae_mono (restrict_cell_le mesh K))
      rw [cellVecL2Norm_congr_ae hae, cellVecL2Norm_zero, mul_zero]
    have hr0 : ∀ K,
        paperEtaRDataSpecies mesh c (DiscreteStepApprox.ofExactLinear c f_h) (fun _ => w) i K =
          0 := fun K => by
      rw [paperEtaRDataSpecies_def, ← etaRDataOrtho_eq_paperEtaRData_of_τ_eq_one mesh hτ,
        etaRDataOrtho_def, DiscreteStepApprox.ofExactLinear_r_h,
        show (fun x => (c.r x - c.r x) * h01ValueL w x) = fun _ => (0 : ℝ) by funext; ring,
        cellL2Norm_zero, mul_zero]
    have hg0 : ∀ K,
        paperEtaGSpecies mesh c (DiscreteStepApprox.ofExactLinear c f_h) (fun _ => w) i K =
          0 := fun K => by
      rw [paperEtaGSpecies_def, ← etaG_eq_paperEtaG_of_τ_eq_one mesh hτ, etaG_def,
        DiscreteStepApprox.ofExactLinear_g_h]
      have hz : (fun x => matVec (c.g x - c.g x) (h01GradL w x)) = fun _ => (0 : Euc 3) := by
        ext x j; simp [matVec_def]
      rw [hz, cellVecL2Norm_zero, mul_zero]
    exact ⟨by rw [paperEtaRemSpeciesGlobal_def]; simp [hrem0],
      by rw [paperEtaRDataSpeciesGlobal_def]; simp [hr0],
      by rw [paperEtaGSpeciesGlobal_def]; simp [hg0]⟩
  have hetaF : etaF c (DiscreteStepApprox.ofExactLinear c f_h) = 0 := by
    have hsub : c.f - l2Functional (DiscreteStepApprox.ofExactLinear c f_h).f_h = 0 :=
      sub_eq_zero.mpr (hf.trans (congrArg l2Functional
        (DiscreteStepApprox.ofExactLinear_f_h c f_h)).symm)
    exact (etaF_def c _).trans
      ((congrArg (fun ξ => c.τ * energyDualNorm c ξ) hsub).trans
        (by rw [(energyDualNorm_eq_zero_iff _ _).mpr rfl, mul_zero]))
  have hRHS_phi : ∀ i : Fin 2,
      paperEtaPhiSpecies c (rankOneNonlinearAssum c) (DiscreteStepApprox.ofExactLinear c f_h)
        (fun _ => w) i = ex1MeanFunctional w ^ 2 * energyDualNorm c ex1MeanFunctional := fun _ => by
    have hA : (rankOneNonlinearAssum c).Φ w w = (ex1MeanFunctional w ^ 2) • ex1MeanFunctional :=
      (rankOneNonlinearAssum_Φ_apply₂ c w w).trans (rankOneInteractionOp_self hw)
    have hB : l2Functional ((DiscreteStepApprox.ofExactLinear c f_h).Φ_h w w) = 0 :=
      (congrArg l2Functional (DiscreteStepApprox.ofExactLinear_Φ_h_apply c f_h w w)).trans
        l2Functional_zero
    have hdiff : (rankOneNonlinearAssum c).Φ w w -
        l2Functional ((DiscreteStepApprox.ofExactLinear c f_h).Φ_h w w) =
        (ex1MeanFunctional w ^ 2) • ex1MeanFunctional :=
      (congrArg₂ HSub.hSub hA hB).trans (sub_zero _)
    exact (paperEtaPhiSpecies_def c (rankOneNonlinearAssum c) _ _ _).trans
      ((etaPhi_def c (rankOneNonlinearAssum c) _ w).trans
        ((congrArg (fun ξ => c.τ * energyDualNorm c ξ) hdiff).trans
          (by rw [hτ, energyDualNorm_smul, abs_of_nonneg (sq_nonneg (ex1MeanFunctional w)),
            one_mul])))
  exact ⟨hzero_est, hetaF, hRHS_phi⟩

private lemma exactLinear_true_error_eq (φ : 𝓓(unitCube3D, ℝ))
    (c : StepCoeff 3 unitCube3D) (f_h : L2Scalar 3 unitCube3D)
    (w s_h n_curr : H01 3 unitCube3D)
    (hw : w = h01OfTestFunction φ) (hs_h : s_h = (2 : ℝ) • w)
    (hτ : c.τ = 1) (hr : ∀ x, c.r x = 0) (hg : ∀ x, c.g x = 1) (hf : c.f = l2Functional f_h)
    (hf_ae : (f_h : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D]
      spatialDiv (fun x => (-2 : ℝ) • spatialGrad (φ : Euc 3 → ℝ) x))
    (hφ_cone : w ∈ H01Nonneg 3 unitCube3D)
    (hn_sol : IsWeakTimeDiscreteStepSol c (rankOneNonlinearAssum c) s_h n_curr) :
    Real.sqrt (energyNorm c (n_curr - s_h) ^ 2 +
        errorSemiMetric c (rankOneNonlinearAssum c) n_curr s_h) =
      4 * ex1MeanFunctional w ^ 2 * energyDualNorm c ex1MeanFunctional := by
  have hid := (congrArg Real.sqrt
    (residual_error_identity c (rankOneNonlinearAssum c) hn_sol s_h).symm).trans
    (Real.sqrt_sq (energyDualNorm_nonneg c _))
  have hs_h_φ : s_h = (2 : ℝ) • h01OfTestFunction φ := by rw [hs_h, hw]
  have hphi_s : (rankOneNonlinearAssum c).Φ s_h s_h =
      (4 * ex1MeanFunctional w ^ 2) • ex1MeanFunctional :=
    (congrArg₂ (fun u v => (rankOneNonlinearAssum c).Φ u v) hs_h hs_h).trans
      ((rankOneNonlinearAssum_Φ_apply₂ c _ _).trans
        ((rankOneInteractionOp_smul_self hφ_cone (by norm_num : (0 : ℝ) ≤ 2)).trans
          (congrArg (· • ex1MeanFunctional)
            (by ring : (2 : ℝ) ^ 2 * ex1MeanFunctional w ^ 2 = 4 * ex1MeanFunctional w ^ 2))))
  have hres : residualFunctional c (rankOneNonlinearAssum c) s_h s_h =
      (-(4 * ex1MeanFunctional w ^ 2)) • ex1MeanFunctional :=
    (residualFunctional_two_smul_testFunction isBounded_unitCube3D φ c
      (rankOneNonlinearAssum c) f_h s_h hs_h_φ hτ hr hg hf hf_ae).trans
      ((congrArg Neg.neg hphi_s).trans
        (neg_smul (4 * ex1MeanFunctional w ^ 2) ex1MeanFunctional).symm)
  have hnp : -(4 * ex1MeanFunctional w ^ 2) ≤ 0 := by nlinarith [sq_nonneg (ex1MeanFunctional w)]
  have hdual : energyDualNorm c (residualFunctional c (rankOneNonlinearAssum c) s_h s_h) =
      4 * ex1MeanFunctional w ^ 2 * energyDualNorm c ex1MeanFunctional :=
    (congrArg (energyDualNorm c) hres).trans
      ((energyDualNorm_smul c _ _).trans (by rw [abs_of_nonpos hnp]; ring))
  exact hid.trans hdual

private lemma erratum_sum_lt_true_error (mesh : ConvexMesh 3 unitCube3D ι)
    (c : StepCoeff 3 unitCube3D) (a : NonlinearAssum c) (approx : DiscreteStepApprox 3 unitCube3D)
    (s_curr : Fin 2 → H01 3 unitCube3D) (s_h n_curr w : H01 3 unitCube3D)
    (hφ_mean_pos : 0 < ex1MeanFunctional w)
    (hzero : ∀ i : Fin 2,
      paperEtaRemSpeciesGlobal mesh c (fun _ => 0) i = 0 ∧
      paperEtaRDataSpeciesGlobal mesh c approx s_curr i = 0 ∧
      paperEtaGSpeciesGlobal mesh c approx s_curr i = 0)
    (hetaF : etaF c approx = 0)
    (hRHS_phi : ∀ i : Fin 2, paperEtaPhiSpecies c a approx s_curr i =
      ex1MeanFunctional w ^ 2 * energyDualNorm c ex1MeanFunctional)
    (hLHS_err : Real.sqrt (energyNorm c (n_curr - s_h) ^ 2 + errorSemiMetric c a n_curr s_h) =
      4 * ex1MeanFunctional w ^ 2 * energyDualNorm c ex1MeanFunctional) :
    (∑ i : Fin 2,
      (paperEtaRemSpeciesGlobal mesh c (fun _ => 0) i +
        paperEtaRDataSpeciesGlobal mesh c approx s_curr i +
        paperEtaGSpeciesGlobal mesh c approx s_curr i +
        paperEtaPhiSpecies c a approx s_curr i + (1 / (2 : ℝ)) * etaF c approx)) <
      Real.sqrt (energyNorm c (n_curr - s_h) ^ 2 + errorSemiMetric c a n_curr s_h) := by
  have hM_ne : (ex1MeanFunctional : HMinus1 3 unitCube3D) ≠ 0 := fun h0 => by
    have : ex1MeanFunctional w = 0 := congrArg (fun ξ : HMinus1 3 unitCube3D => ξ w) h0
    linarith [hφ_mean_pos]
  have hD_pos : 0 < energyDualNorm c ex1MeanFunctional :=
    lt_of_le_of_ne (energyDualNorm_nonneg c _)
      (Ne.symm ((energyDualNorm_eq_zero_iff c _).not.mpr hM_ne))
  have hm2_pos : 0 < ex1MeanFunctional w ^ 2 := sq_pos_of_pos hφ_mean_pos
  rcases hzero 0 with ⟨h0a, h0b, h0c⟩; rcases hzero 1 with ⟨h1a, h1b, h1c⟩
  rw [hLHS_err, Fin.sum_univ_two, h0a, h0b, h0c, h1a, h1b, h1c, hRHS_phi 0, hRHS_phi 1, hetaF]
  nlinarith [mul_pos hm2_pos hD_pos]

/-- **Counterexample on $\Omega = (0, 1)^3$ refuting the single-species nonlinear evaluation in
$\eta_{\Phi,i}^k$**: for $s = 2$ identical smooth non-negative species densities $s_{h,1}^k =
s_{h,2}^k \in C_c^\infty(\Omega) \cap H_{0,+}^1(\Omega)$ at $\tau_k = 1$ with exact linear data
($r^k = r_h^k = 0$, $g^k = g_h^k = I_3$, $f^k = f_h^k$), $\Phi^k = \Phi_{\mathrm{rk1}}$
(`rankOneInteractionOp`), $\Phi_h^k = 0$, $s_h^{k-1} = n^{k-1} = s_h^k$, and identically zero
single-species discrete residuals ($\boldsymbol{\sigma}_{h,\mathrm{rem},i}^k \equiv 0$), strong
flux equilibration holds everywhere while the literal species estimator sum strictly underestimates
the true step-$k$ error. -/
theorem erratum_error_components_nonlinear_phi_split_unitCube3D :
    ∃ (c : StepCoeff 3 unitCube3D) (approx : DiscreteStepApprox 3 unitCube3D)
      (s_curr : Fin 2 → H01 3 unitCube3D) (n_curr : H01 3 unitCube3D)
      (σ_h : HDiv 3 unitCube3D),
      let a := rankOneNonlinearAssum c
      let mesh := (unitCubeRectMesh 1 zero_lt_one).toConvexMesh
      let s_h := globalDensityRecH01 unitCube3D s_curr
      let σ_rem : Fin 2 → L2Vec 3 unitCube3D := fun _ => 0
      c.τ = 1 ∧
      (∀ i : Fin 2, s_curr i ∈ H01Nonneg 3 unitCube3D ∧ s_curr i ≠ 0) ∧
      IsWeakTimeDiscreteStepSol c a s_h n_curr ∧
      IsStronglyEquilibratedSpeciesFlux c approx s_h s_curr σ_rem σ_h ∧
      (∀ i : Fin 2, paperEtaRemSpeciesGlobal mesh c σ_rem i = 0 ∧
        paperEtaRDataSpeciesGlobal mesh c approx s_curr i = 0 ∧
        paperEtaGSpeciesGlobal mesh c approx s_curr i = 0) ∧
      etaF c approx = 0 ∧
      (∑ i : Fin 2,
        (paperEtaRemSpeciesGlobal mesh c σ_rem i +
          paperEtaRDataSpeciesGlobal mesh c approx s_curr i +
          paperEtaGSpeciesGlobal mesh c approx s_curr i +
          paperEtaPhiSpecies c a approx s_curr i + (1 / (2 : ℝ)) * etaF c approx)) <
        Real.sqrt (energyNorm c (n_curr - s_h) ^ 2 + errorSemiMetric c a n_curr s_h) := by
  obtain ⟨φ, hφ_cone, hφ_mean_pos⟩ := exists_testFunction_pos_mean_unitCube3D
  have hw_ne : h01OfTestFunction φ ≠ 0 := fun h0 => by
    have : ex1MeanFunctional (h01OfTestFunction φ) = 0 := by rw [h0, map_zero]
    linarith [hφ_mean_pos]
  have hF_c1 : ContDiff ℝ 1 (fun x => (-2 : ℝ) • spatialGrad (φ : Euc 3 → ℝ) x) :=
    ((contDiff_spatialGrad_of_testFunction φ).of_le (by simp)).const_smul (-2 : ℝ)
  let f_h : L2Scalar 3 unitCube3D :=
    (memLp_spatialDiv_of_contDiff_on_bounded isBounded_unitCube3D hF_c1).toLp
      (spatialDiv (fun x => (-2 : ℝ) • spatialGrad (φ : Euc 3 → ℝ) x))
  let c := unitTauLinearCoeff (l2Functional f_h)
  let approx := DiscreteStepApprox.ofExactLinear c f_h
  let s_curr : Fin 2 → H01 3 unitCube3D := fun _ => h01OfTestFunction φ
  have hs_h_eq : globalDensityRecH01 unitCube3D s_curr = (2 : ℝ) • h01OfTestFunction φ := by
    rw [globalDensityRecH01_def, Fin.sum_univ_two, two_smul]
  have hf_ae : (approx.f_h : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D]
      spatialDiv (fun x => (-2 : ℝ) • spatialGrad (φ : Euc 3 → ℝ) x) :=
    Filter.EventuallyEq.trans
      (Eventually.of_forall (congrFun (congrArg (fun g : L2Scalar 3 unitCube3D => (g : Euc 3 → ℝ))
        (DiscreteStepApprox.ofExactLinear_f_h c f_h))))
      (MemLp.coeFn_toLp _)
  obtain ⟨n_curr, ⟨hn_sol, _⟩, _⟩ := existsUnique_isWeakTimeDiscreteStepSol isBounded_unitCube3D
    c (rankOneNonlinearAssum c) (globalDensityRecH01 unitCube3D s_curr)
  obtain ⟨σ_h, heq⟩ := smooth_equilibration_zero_rem_two_identical φ c approx
    (globalDensityRecH01 unitCube3D s_curr) s_curr rfl
    (fun x => congrFun (DiscreteStepApprox.ofExactLinear_r_h c f_h) x)
    (fun x => congrFun (DiscreteStepApprox.ofExactLinear_g_h c f_h) x)
    (DiscreteStepApprox.ofExactLinear_Φ_h_apply c f_h _ _)
    hf_ae rfl hs_h_eq
  obtain ⟨hzero_est, hetaF, hRHS_phi⟩ := exactLinear_species_estimators_eq
    (unitCubeRectMesh 1 zero_lt_one).toConvexMesh c f_h hφ_cone rfl rfl
  have hLHS_err := exactLinear_true_error_eq φ c f_h (h01OfTestFunction φ)
    (globalDensityRecH01 unitCube3D s_curr) n_curr rfl hs_h_eq rfl (fun _ => rfl)
    (fun _ => rfl) rfl (MemLp.coeFn_toLp _) hφ_cone hn_sol
  exact ⟨c, approx, s_curr, n_curr, σ_h, rfl, fun _ => ⟨hφ_cone, hw_ne⟩, hn_sol, heq,
    hzero_est, hetaF, erratum_sum_lt_true_error (unitCubeRectMesh 1 zero_lt_one).toConvexMesh c
      (rankOneNonlinearAssum c) approx s_curr (globalDensityRecH01 unitCube3D s_curr) n_curr
      (h01OfTestFunction φ) hφ_mean_pos hzero_est hetaF hRHS_phi hLHS_err⟩

end Papers.arxiv_2102_04746
