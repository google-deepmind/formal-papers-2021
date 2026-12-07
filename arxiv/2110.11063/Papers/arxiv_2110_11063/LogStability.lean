module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Covi, "Uniqueness for the
   Fractional Calderón Problem with Quasilocal Perturbations", arXiv:2110.11063v1 (submitted
   2021-10-21), https://arxiv.org/abs/2110.11063 (subsequently published in SIAM J. Math. Anal.,
   DOI: https://doi.org/10.1137/22m1478641). Original preprint copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.DomainDuality
public import PaperLib.Analysis.FractionalSobolev.LogStability
public import PaperLib.Analysis.FractionalSobolev.SmoothOpenSet
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Spectral.CompactCoercive
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich

/-!
# Perturbed Logarithmic Stability, Radial Decay Conditions, Appendix Geometry, and Erratum 1

Formalization of Section 2.3 (Theorem 2.6), radial stability constants
`c_M(r), σ_M(r)` and decay condition Eq. `(2)`, Section 8 Appendix
ball-chain geometry and `h`-optimization algebra, and Erratum 1
counterexamples for Giovanni Covi, *Uniqueness for the Fractional Calderón Problem with Quasilocal
Perturbations*, `arXiv:2110.11063v1`.

## Main declarations

* **Part 1 (Repaired perturbed logarithmic stability)**: `perturbedLogConst`, `perturbedLogExp`,
  `logStability_perturbed`, `logStability_unperturbed`, `logStability_perturbed_rescaled`.
* **Part 2 (Exterior shells, radial stability constants, decay condition)**: `exteriorShell`,
  `radialLogConst`, `radialLogExp`, `logStability_perturbed_radial`, `SatisfiesDecayCondition`,
  `satisfiesDecayCondition_of_eventually_zero`, `satisfiesDecayCondition_anti_norm`,
  `tendsto_radialLog_mul_const`, `exists_large_radius_for_Qrunge`.
* **Part 3 (Appendix geometry and `h`-optimization, standard Lean axioms)**: `appendixRadius`,
  `upwardHeight`, `downwardHeight`, `appendix_initial_ball_subset`, `appendix_upward_ball_subset`,
  `appendix_upwardHeight_ball_subset`, `appendix_three_ball_iter`,
  `appendix_downward_height_sq_ineq`, `appendix_downward_height_sum_ineq`,
  `appendix_downward_ball_subset`, `exp_neg_le_rpow`, `appendix_h_optimization`.
* **Part 4 (First Dirichlet eigenpair and Erratum 1 counterexamples, standard Lean axioms)**:
  `exists_first_dirichlet_eigenpair`, `exists_eta_one_singularity_for_theorem_2_6`,
  `not_uniform_wellPosedness_in_appendix`.

## Source correspondence

* `MAIN.tex`:
  * Section 2.3 (lines 308–326, Theorem 2.6): `perturbedLogConst`, `perturbedLogExp`,
    `logStability_perturbed`, `logStability_unperturbed`, `logStability_perturbed_rescaled`.
  * Section 1 (lines 184–186, Eq. `(2)`), Section 4.1 (lines 442–444), and Step 1 of
    Theorem 5.1: `exteriorShell`, `radialLogConst`, `radialLogExp`,
    `logStability_perturbed_radial`, `SatisfiesDecayCondition`, `tendsto_radialLog_mul_const`,
    `exists_large_radius_for_Qrunge`.
  * Section 8 Appendix (lines 720–841): `appendixRadius`, `upwardHeight`,
    `downwardHeight`, `appendix_initial_ball_subset`, `appendix_upward_ball_subset`,
    `appendix_three_ball_iter`, `appendix_downward_height_sq_ineq`,
    `appendix_downward_height_sum_ineq`, `appendix_downward_ball_subset`, `exp_neg_le_rpow`,
    `appendix_h_optimization`.

## Formalization notes

* **Erratum 1 (Theorem 2.6, lines 312–316, and Appendix Eq. `(7)`, lines 739–741)**:
  1. Without `η = ‖(-Δ)^s w‖_{H^{-s}(W)} < 1` (or `E₀`-rescaling), the unrescaled modulus
     `|log η|^{-σ}` is singular at `η = 1` (`exists_eta_one_singularity_for_theorem_2_6`), and
     for `1 < η → ∞` the literal inequality fails (`not_uniform_wellPosedness_in_appendix`).
  2. The uniform well-posedness bound `‖w‖_{H^s} ≤ c_{Ω, M} ‖v‖_{L²(Ω)}` in Appendix Eq. `(7)` fails
     for `Ψ_ε = -(λ₁ - ε) I` near the first Dirichlet eigenvalue `λ₁` of `(-Δ)^s` on `Ω`
     (`not_uniform_wellPosedness_in_appendix`).
  3. Under `η < 1`, Theorem 2.6 holds uniformly in `M` without `C_wp(Ψ)` (`logStability_perturbed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_11063

open Filter FractionalSobolev MeasureTheory Metric PaperLib PaperLib.FractionalSobolev
  PaperLib.RealFracSobolev Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal Real SchwartzMap Topology

/-! ### Private `L²(Ω)` Pairing, Weak-Solution, and Logarithmic Helpers -/

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem inner_restrictToDomainLp_eq {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪F, restrictToDomainLp Ω f⟫_ℝ = ∫ x in Ω, F x * f x ∂volume := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictToDomainLp Ω f] with x hx
  change inner ℝ (F x) (restrictToDomainLp Ω f x) = F x * f x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem integral_zero_lp_mul {Ω : Set E} (f : Lp ℝ 2 (volume : Measure E)) :
    ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict Ω)) x * f x ∂volume = 0 := by
  rw [← inner_restrictToDomainLp_eq, inner_zero_left]

private theorem ne_zero_of_weak_sol_unit_rhs {s : ℝ} {Ω : Set E} (hΩ_open : IsOpen Ω)
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv_norm : ‖v‖ = 1) {w : RealFracSobolev E s}
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume) : w ≠ 0 := by
  intro hw0
  have hvDual0 : domainLpToNegCLM E s Ω v = 0 := by
    ext u; rw [domainLpToNegCLM_apply_apply, inner_restrictToDomainLp_eq, zero_apply]
    have h1 := hw_eq u.1 u.2
    rw [hw0, fracDirichletForm_zero_left, toLp_zero, map_zero, map_zero, integral_zero_lp_mul] at h1
    linarith
  have hv0 := domainLpToNegCLM_injective (s := s) hΩ_open (hvDual0.trans (map_zero _).symm)
  rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm

private theorem norm_domainLpToNegCLM_le_of_weak_sol {s : ℝ} {Ω : Set E}
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)} {M : ℝ}
    (hM_nn : 0 ≤ M) (hΨ_le : ‖Ψ‖ ≤ M)
    {v : Lp ℝ 2 (volume.restrict Ω)} {w : RealFracSobolev E s}
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume) :
    ‖domainLpToNegCLM E s Ω v‖ ≤ (1 + M) * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (norm_nonneg w)) fun u ↦ ?_
  rw [domainLpToNegCLM_apply_apply, Real.norm_eq_abs, inner_restrictToDomainLp_eq, ← hw_eq u.1 u.2]
  have hnorm_u : ‖u.1‖ = ‖u‖ := rfl
  have hdir_le : |w.fracDirichletForm u.1| ≤ ‖w‖ * ‖u‖ := by
    have h := ContinuousLinearMap.le_opNorm₂ (fracDirichletFormCLM E s) w u.1
    rw [fracDirichletFormCLM_apply, Real.norm_eq_abs, hnorm_u] at h
    exact h.trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_fracDirichletFormCLM_le (E := E) s) (norm_nonneg w))
        (norm_nonneg u)
  have hpot_le : |∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * u.1.toLp x ∂volume| ≤
      M * ‖w‖ * ‖u‖ := by
    rw [← inner_restrictToDomainLp_eq]
    calc |⟪Ψ (restrictToDomainLp Ω w.toLp), restrictToDomainLp Ω u.1.toLp⟫_ℝ|
        ≤ ‖Ψ (restrictToDomainLp Ω w.toLp)‖ * ‖restrictToDomainLp Ω u.1.toLp‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (M * ‖w‖) * ‖u.1‖ := mul_le_mul
          ((Ψ.le_opNorm _).trans (mul_le_mul hΨ_le
            ((norm_restrictToDomainLp_le Ω w.toLp).trans (norm_toLp_le w)) (norm_nonneg _) hM_nn))
          ((norm_restrictToDomainLp_le Ω u.1.toLp).trans (norm_toLp_le u.1))
          (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg w))
      _ = M * ‖w‖ * ‖u‖ := by rw [hnorm_u]
  linarith [abs_add_le (w.fracDirichletForm u.1)
    (∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * u.1.toLp x ∂volume)]

private theorem weak_unperturbed_of_perturbed {s : ℝ} {Ω : Set E}
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    {v : Lp ℝ 2 (volume.restrict Ω)} {w : RealFracSobolev E s}
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume) :
    ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ =
        ∫ x in Ω, (v - Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume := fun φ hφ ↦ by
  rw [← inner_restrictToDomainLp_eq, inner_sub_left,
    inner_restrictToDomainLp_eq, inner_restrictToDomainLp_eq]
  linarith [hw_eq φ hφ]

private theorem norm_rhs_sub_le {s : ℝ} {Ω : Set E}
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)} {M : ℝ}
    (hM_nn : 0 ≤ M) (hΨ_le : ‖Ψ‖ ≤ M)
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv_norm : ‖v‖ = 1) (w : RealFracSobolev E s) :
    ‖v - Ψ (restrictToDomainLp Ω w.toLp)‖ ≤ 1 + M * ‖w‖ := by
  have hΨw := (Ψ.le_opNorm _).trans (mul_le_mul hΨ_le
    ((norm_restrictToDomainLp_le Ω w.toLp).trans (norm_toLp_le w)) (norm_nonneg _) hM_nn)
  linarith [norm_sub_le v (Ψ (restrictToDomainLp Ω w.toLp))]

private theorem rpow_log_ratio_le_abs_log {E₀ η σ : ℝ}
    (hE₀ : 1 ≤ E₀) (hη₀ : 0 < η) (hη₁ : η < 1) (hσ₀ : 0 < σ) :
    (Real.log (E₀ / η)) ^ (-σ) ≤ |Real.log η| ^ (-σ) := by
  have hlog_neg : Real.log η < 0 := Real.log_neg hη₀ hη₁
  have habs_le : |Real.log η| ≤ Real.log (E₀ / η) := by
    rw [abs_of_neg hlog_neg, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hη₀) (by
      rw [div_eq_mul_inv]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hE₀ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hlog_neg.ne) habs_le (neg_nonpos.mpr hσ₀.le)

private theorem abs_log_rpow_le_of_le_rpow {t u α σ : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hu₀ : 0 < u) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hle : u ≤ t ^ α) :
    u < 1 ∧ |Real.log u| ^ (-σ) ≤ α⁻¹ * |Real.log t| ^ (-σ) := by
  have hu₁ : u < 1 := lt_of_le_of_lt hle (Real.rpow_lt_one ht₀.le ht₁ hα₀)
  refine ⟨hu₁, ?_⟩
  have hlog_neg : Real.log t < 0 := Real.log_neg ht₀ ht₁
  have habs_ge : α * |Real.log t| ≤ |Real.log u| := by
    have hlog_u : Real.log u ≤ α * Real.log t :=
      (Real.log_le_log hu₀ hle).trans_eq (Real.log_rpow ht₀ α)
    rw [abs_of_neg hlog_neg, abs_of_neg (Real.log_neg hu₀ hu₁)]; linarith
  calc |Real.log u| ^ (-σ)
      ≤ (α * |Real.log t|) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hα₀ (abs_pos.mpr hlog_neg.ne)) habs_ge
          (neg_nonpos.mpr hσ₀.le)
    _ = α ^ (-σ) * |Real.log t| ^ (-σ) := Real.mul_rpow hα₀.le (abs_nonneg _)
    _ ≤ α ^ (-(1 : ℝ)) * |Real.log t| ^ (-σ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hα₀ hα₁ (by linarith))
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ = α⁻¹ * |Real.log t| ^ (-σ) := by rw [Real.rpow_neg_one]

end PrivateHelpers

/-! ### Part 1: Repaired Perturbed Logarithmic Stability (Uniform in `M` for `η < 1`) -/

section PerturbedLogStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Uniform perturbed logarithmic stability prefactor
`max 1 (unperturbedLogConst E s Ω W * (1 + max 0 M) ^ 2)`, in standard Lean axioms. -/
def perturbedLogConst (s : ℝ) (Ω W : Set E) (M : ℝ) : ℝ :=
  max 1 (unperturbedLogConst E s Ω W * (1 + max 0 M) ^ 2)
/-- Definitional formula for `perturbedLogConst`. -/
theorem perturbedLogConst_def (s : ℝ) (Ω W : Set E) (M : ℝ) :
    perturbedLogConst E s Ω W M =
      max 1 (unperturbedLogConst E s Ω W * (1 + max 0 M) ^ 2) := by rfl

variable (E) in
/-- Perturbed logarithmic stability exponent `unperturbedLogExp E s Ω W ∈ (0, 1)`, in standard
Lean axioms. -/
def perturbedLogExp (s : ℝ) (Ω W : Set E) : ℝ := unperturbedLogExp E s Ω W
/-- Definitional formula for `perturbedLogExp`. -/
theorem perturbedLogExp_def (s : ℝ) (Ω W : Set E) :
    perturbedLogExp E s Ω W = unperturbedLogExp E s Ω W := by rfl
/-- Lower bound `1 ≤ perturbedLogConst E s Ω W M`. -/
theorem one_le_perturbedLogConst (s : ℝ) (Ω W : Set E) (M : ℝ) :
    1 ≤ perturbedLogConst E s Ω W M := le_max_left _ _
/-- Strict positivity `0 < perturbedLogConst E s Ω W M`. -/
theorem perturbedLogConst_pos (s : ℝ) (Ω W : Set E) (M : ℝ) :
    0 < perturbedLogConst E s Ω W M := lt_of_lt_of_le zero_lt_one (one_le_perturbedLogConst s Ω W M)
/-- `perturbedLogConst E s Ω W M` is nonzero. -/
@[simp] theorem perturbedLogConst_ne_zero (s : ℝ) (Ω W : Set E) (M : ℝ) :
    perturbedLogConst E s Ω W M ≠ 0 := (perturbedLogConst_pos s Ω W M).ne'
/-- Monotonicity of `perturbedLogConst E s Ω W M` in the operator-norm bound `M`. -/
theorem perturbedLogConst_mono_norm (s : ℝ) (Ω W : Set E) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    perturbedLogConst E s Ω W M₁ ≤ perturbedLogConst E s Ω W M₂ := by
  unfold perturbedLogConst
  refine max_le_max_left 1 (mul_le_mul_of_nonneg_left ?_ (unperturbedLogConst_pos s Ω W).le)
  have h1 : 0 ≤ 1 + max 0 M₁ := by positivity
  have h2 : 1 + max 0 M₁ ≤ 1 + max 0 M₂ := by linarith [max_le_max_left 0 hM]
  nlinarith
/-- Strict positivity `0 < perturbedLogExp E s Ω W`. -/
theorem perturbedLogExp_pos (s : ℝ) (Ω W : Set E) : 0 < perturbedLogExp E s Ω W :=
  unperturbedLogExp_pos s Ω W
/-- Upper bound `perturbedLogExp E s Ω W < 1`. -/
theorem perturbedLogExp_lt_one (s : ℝ) (Ω W : Set E) : perturbedLogExp E s Ω W < 1 :=
  unperturbedLogExp_lt_one s Ω W
/-- `perturbedLogExp E s Ω W` is nonzero. -/
@[simp] theorem perturbedLogExp_ne_zero (s : ℝ) (Ω W : Set E) : perturbedLogExp E s Ω W ≠ 0 :=
  (perturbedLogExp_pos s Ω W).ne'

/-- **Repaired Perturbed Logarithmic Stability (Uniform in `M` for `η < 1`)**: for
`[Nontrivial E]`, `0 < s < 1`, smooth bounded nonempty open `Ω`, nonempty open
`W ⊆ (closure Ω)ᶜ`, bounded `L²(Ω)` operator `Ψ` (`‖Ψ‖ ≤ M`), unit source `v` (`‖v‖ = 1`), and
weak solution `w ∈ H̃^s(Ω)` of `(-Δ)^s w + Ψ (w|_Ω) = v` with exterior measurement
`η = ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ < 1`, `‖domainLpToNegCLM E s Ω v‖` is
bounded by `perturbedLogConst E s Ω W M * |Real.log η| ^ (-perturbedLogExp E s Ω W)`, uniformly in
`Ψ` and without dependence on any well-posedness constant. -/
theorem logStability_perturbed [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)} {M : ℝ}
    (hM_nn : 0 ≤ M) (hΨ_le : ‖Ψ‖ ≤ M)
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv_norm : ‖v‖ = 1)
    {w : RealFracSobolev E s} (hw_mem : w ∈ tildeSubmodule E s Ω)
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume)
    (hη_lt : ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ < 1) :
    ‖domainLpToNegCLM E s Ω v‖ ≤
      perturbedLogConst E s Ω W M *
        |Real.log ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖| ^
          (-perturbedLogExp E s Ω W) := by
  have hη_eq : ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ =
      ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ := by
    rw [restrictNegCLM_apply]
  set η : ℝ := ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖
  rw [hη_eq] at hη_lt ⊢
  set C₀ : ℝ := unperturbedLogConst E s Ω W
  set σ : ℝ := unperturbedLogExp E s Ω W
  change ‖domainLpToNegCLM E s Ω v‖ ≤ perturbedLogConst E s Ω W M * |Real.log η| ^ (-σ)
  have hC₀_pos : 0 < C₀ := unperturbedLogConst_pos s Ω W
  have hσ_pos : 0 < σ := unperturbedLogExp_pos s Ω W
  have hw_ne := ne_zero_of_weak_sol_unit_rhs hΩ_smooth.isOpen hv_norm hw_eq
  have hη_pos :=
    fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ hW_open hW_ne hW_ext hw_mem hw_ne
  have hvDual_le_one : ‖domainLpToNegCLM E s Ω v‖ ≤ 1 := by
    simpa only [hv_norm] using norm_domainLpToNegCLM_apply_le (E := E) (s := s) (Ω := Ω) v
  have hC_ge_prod : C₀ * (1 + M) ^ 2 ≤ perturbedLogConst E s Ω W M := by
    rw [perturbedLogConst_def, max_eq_right hM_nn]; exact le_max_right _ _
  by_cases hη_large : 1 < Real.exp 1 * η
  · have hlog_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt
    have hlog_add : 0 < 1 + Real.log η := by
      have h1 := Real.log_lt_log zero_lt_one hη_large
      rwa [Real.log_one, Real.log_mul (Real.exp_pos 1).ne' hη_pos.ne', Real.log_exp] at h1
    have hrpow_ge_one := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hlog_neg.ne)
      (by rw [abs_of_neg hlog_neg]; linarith) (neg_nonpos.mpr hσ_pos.le)
    exact hvDual_le_one.trans ((one_mul (1 : ℝ)).symm.le.trans
      (mul_le_mul (one_le_perturbedLogConst s Ω W M) hrpow_ge_one zero_le_one
        (perturbedLogConst_pos s Ω W M).le))
  · push Not at hη_large
    have hw_unpert := weak_unperturbed_of_perturbed hw_eq
    have hf_le_base := norm_rhs_sub_le hM_nn hΨ_le hv_norm w
    have hstab_E₀ : ∀ E₀ : ℝ, 1 ≤ E₀ → 1 + M * ‖w‖ ≤ E₀ →
        ‖w‖ ≤ C₀ * E₀ * |Real.log η| ^ (-σ) := fun E₀ hE₀ hle ↦
      (norm_le_unperturbed_log_stability hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_ne hW_ext
        hw_mem hw_unpert hw_ne (hf_le_base.trans hle) (hη_large.trans hE₀)).trans
        (mul_le_mul_of_nonneg_left (rpow_log_ratio_le_abs_log hE₀ hη_pos hη_lt hσ_pos)
          (by positivity))
    have hfin : ‖domainLpToNegCLM E s Ω v‖ ≤ C₀ * (1 + M) ^ 2 * |Real.log η| ^ (-σ) := by
      by_cases hw_le_one : ‖w‖ ≤ 1
      · have hw_stab := hstab_E₀ (1 + M) (by linarith) (by nlinarith)
        calc ‖domainLpToNegCLM E s Ω v‖
            ≤ (1 + M) * ‖w‖ := norm_domainLpToNegCLM_le_of_weak_sol hM_nn hΨ_le hw_eq
          _ ≤ (1 + M) * (C₀ * (1 + M) * |Real.log η| ^ (-σ)) :=
              mul_le_mul_of_nonneg_left hw_stab (by linarith)
          _ = C₀ * (1 + M) ^ 2 * |Real.log η| ^ (-σ) := by ring
      · push Not at hw_le_one
        have hw_stab := hstab_E₀ ((1 + M) * ‖w‖) (by nlinarith) (by nlinarith)
        have hone_le : 1 ≤ C₀ * (1 + M) * |Real.log η| ^ (-σ) :=
          le_of_mul_le_mul_right (by linarith [show C₀ * ((1 + M) * ‖w‖) * |Real.log η| ^ (-σ) =
            (C₀ * (1 + M) * |Real.log η| ^ (-σ)) * ‖w‖ by ring]) (lt_trans zero_lt_one hw_le_one)
        exact (hvDual_le_one.trans hone_le).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith) hC₀_pos.le) (by positivity))
    exact hfin.trans (mul_le_mul_of_nonneg_right hC_ge_prod (by positivity))

/-- **Unperturbed Fractional Logarithmic Stability (`Ψ = 0`, `M = 0`)**: specializes
`logStability_perturbed` to `Ψ = 0` for `η < 1`, and gives the `‖w‖` bound when `e * η ≤ 1`. -/
theorem logStability_unperturbed [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv_norm : ‖v‖ = 1)
    {w : RealFracSobolev E s} (hw_mem : w ∈ tildeSubmodule E s Ω)
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ = ∫ x in Ω, v x * φ.toLp x ∂volume)
    (hη_lt : ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ < 1) :
    ‖domainLpToNegCLM E s Ω v‖ ≤
      perturbedLogConst E s Ω W 0 *
        |Real.log ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖| ^
          (-perturbedLogExp E s Ω W) ∧
      (Real.exp 1 * ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ ≤ 1 →
        ‖w‖ ≤ unperturbedLogConst E s Ω W *
          |Real.log ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖| ^
            (-perturbedLogExp E s Ω W)) := by
  have hw_eq0 : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, ((0 : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω))
          (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume := fun φ hφ ↦ by
    simpa only [zero_apply, integral_zero_lp_mul, add_zero] using hw_eq φ hφ
  refine ⟨logStability_perturbed hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_ne hW_ext
    (Ψ := 0) le_rfl (by simp) hv_norm hw_mem hw_eq0 hη_lt, fun hη_exp ↦ ?_⟩
  rw [restrictNegCLM_apply] at hη_lt hη_exp ⊢
  have hw_ne := ne_zero_of_weak_sol_unit_rhs hΩ_smooth.isOpen hv_norm hw_eq0
  have hη_pos :=
    fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ hW_open hW_ne hW_ext hw_mem hw_ne
  have hbd := norm_le_unperturbed_log_stability hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_ne hW_ext
    hw_mem hw_eq hw_ne (E₀ := 1) (by rw [hv_norm]) hη_exp
  have hlog : Real.log (1 / ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖) =
      |Real.log ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖| := by
    rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hη_pos hη_lt)]
  simpa only [mul_one, hlog, perturbedLogExp_def] using hbd

/-- **Unrestricted Rescaled Perturbed Logarithmic Stability (arbitrary `η > 0`)**: without
requiring `η < 1`, setting `E₀ := max (1 + M * ‖w‖) (Real.exp 1 * η)` yields the rescaled dual
logarithmic stability bound with factor `(Real.log (E₀ / η)) ^ (-perturbedLogExp E s Ω W)`. -/
theorem logStability_perturbed_rescaled [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)} {M : ℝ}
    (hM_nn : 0 ≤ M) (hΨ_le : ‖Ψ‖ ≤ M)
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv_norm : ‖v‖ = 1)
    {w : RealFracSobolev E s} (hw_mem : w ∈ tildeSubmodule E s Ω)
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume) :
    let η : ℝ := ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖
    let E₀ : ℝ := max (1 + M * ‖w‖) (Real.exp 1 * η)
    ‖domainLpToNegCLM E s Ω v‖ ≤
      (1 + M) * unperturbedLogConst E s Ω W * E₀ *
        (Real.log (E₀ / η)) ^ (-perturbedLogExp E s Ω W) := by
  intro η E₀
  have hη_eq : η = ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ := by
    dsimp only [η]; rw [restrictNegCLM_apply]
  have hw_stab := norm_le_unperturbed_log_stability hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_ne
    hW_ext hw_mem (weak_unperturbed_of_perturbed hw_eq)
    (ne_zero_of_weak_sol_unit_rhs hΩ_smooth.isOpen hv_norm hw_eq)
    ((norm_rhs_sub_le hM_nn hΨ_le hv_norm w).trans (le_max_left _ _))
    (by rw [← hη_eq]; exact le_max_right _ _)
  rw [← hη_eq, ← perturbedLogExp_def] at hw_stab
  exact (norm_domainLpToNegCLM_le_of_weak_sol hM_nn hΨ_le hw_eq).trans
    ((mul_le_mul_of_nonneg_left hw_stab (by linarith)).trans_eq (by ring))

end PerturbedLogStability

/-! ### Part 2: Exterior Shells, Monotone Radial Stability Constants, and Decay Condition -/

section ExteriorShell

variable {E : Type*} [NormedAddCommGroup E]

/-- Exterior measurement shell `W_r = W ∩ {x : E | ofReal r < infEDist x Ω}`. -/
def exteriorShell (Ω W : Set E) (r : ℝ) : Set E :=
  W ∩ {x : E | ENNReal.ofReal r < Metric.infEDist x Ω}
/-- Definitional formula for `exteriorShell`. -/
theorem exteriorShell_def (Ω W : Set E) (r : ℝ) :
    exteriorShell Ω W r = W ∩ {x : E | ENNReal.ofReal r < Metric.infEDist x Ω} := by rfl
/-- Membership characterization for `exteriorShell`. -/
@[simp, grind =] theorem mem_exteriorShell_iff {Ω W : Set E} {r : ℝ} {x : E} :
    x ∈ exteriorShell Ω W r ↔ x ∈ W ∧ ENNReal.ofReal r < Metric.infEDist x Ω := Iff.rfl
/-- `exteriorShell Ω W r` is open whenever `W` is open. -/
theorem isOpen_exteriorShell {Ω W : Set E} (hW : IsOpen W) (r : ℝ) :
    IsOpen (exteriorShell Ω W r) :=
  hW.inter (isOpen_lt continuous_const Metric.continuous_infEDist)
/-- `exteriorShell Ω W r` is contained in `W`. -/
theorem exteriorShell_subset_left (Ω W : Set E) (r : ℝ) : exteriorShell Ω W r ⊆ W :=
  inter_subset_left
/-- `exteriorShell Ω W r` is antitone in `r`. -/
theorem exteriorShell_anti (Ω W : Set E) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    exteriorShell Ω W r₂ ⊆ exteriorShell Ω W r₁ := fun _ hx ↦
  ⟨hx.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr) hx.2⟩
/-- Every exterior shell `exteriorShell Ω W r` lies in `(closure Ω)ᶜ`. -/
theorem exteriorShell_subset_compl_closure (Ω W : Set E) (r : ℝ) :
    exteriorShell Ω W r ⊆ (closure Ω)ᶜ := fun x hx hcl ↦ by
  have hlt : ENNReal.ofReal r < 0 := by
    simpa [Metric.mem_closure_iff_infEDist_zero.mp hcl] using hx.2
  exact not_lt_zero hlt
/-- Replacing `Ω` by its closure does not change `exteriorShell Ω W r`. -/
theorem exteriorShell_closure_left (Ω W : Set E) (r : ℝ) :
    exteriorShell (closure Ω) W r = exteriorShell Ω W r := by ext x; simp [Metric.infEDist_closure]
/-- Every point `x ∈ exteriorShell Ω W r` has `r < dist x y` for all `y ∈ Ω`. -/
theorem lt_dist_of_mem_exteriorShell {Ω W : Set E} {r : ℝ} {x y : E}
    (hx : x ∈ exteriorShell Ω W r) (hy : y ∈ Ω) : r < dist x y := by
  have hlt : ENNReal.ofReal r < ENNReal.ofReal (dist x y) := by
    rw [← edist_dist]; exact lt_of_lt_of_le hx.2 (Metric.infEDist_le_edist_of_mem hy)
  by_contra h; push Not at h; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hlt
/-- If `Ω` is bounded and `W` is unbounded, then `exteriorShell Ω W r` is nonempty for all `r`. -/
theorem exteriorShell_nonempty_of_isBounded_not_isBounded {Ω W : Set E}
    (hΩ_bdd : Bornology.IsBounded Ω) (hW_unbdd : ¬ Bornology.IsBounded W) (r : ℝ) :
    (exteriorShell Ω W r).Nonempty := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
  set M : ℝ := max 0 R + max 0 r + 1
  obtain ⟨x, hxW, hx_not⟩ := Set.not_subset.mp
    (fun hsub : W ⊆ closedBall (0 : E) M ↦ hW_unbdd (isBounded_closedBall.subset hsub))
  have hdist_x : M < dist x 0 := not_le.mp (by simpa only [mem_closedBall] using hx_not)
  have hlt_ofReal : ENNReal.ofReal r < ENNReal.ofReal (max 0 r + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_max_right 0 r])
  refine ⟨x, hxW, lt_of_lt_of_le hlt_ofReal (Metric.le_infEDist.mpr fun y hy ↦ ?_)⟩
  have hy_dist : dist y 0 ≤ max 0 R := (mem_closedBall.mp (hR hy)).trans (le_max_right 0 R)
  have htri : dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by dsimp only [M] at hdist_x; linarith)

end ExteriorShell

section RadialStabilityAndDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Monotone radial logarithmic stability constant `c_M(r)` over integer shell radii
`1, …, ⌊max 0 r⌋₊ + 1`, in standard Lean axioms. -/
def radialLogConst (s : ℝ) (Ω W : Set E) (M r : ℝ) : ℝ :=
  (Finset.range (Nat.floor (max 0 r) + 1)).sup' Finset.nonempty_range_add_one
    fun j ↦ perturbedLogConst E s Ω (exteriorShell Ω W ((j : ℝ) + 1)) M
/-- Definitional formula for `radialLogConst`. -/
theorem radialLogConst_def (s : ℝ) (Ω W : Set E) (M r : ℝ) :
    radialLogConst E s Ω W M r =
      (Finset.range (Nat.floor (max 0 r) + 1)).sup' Finset.nonempty_range_add_one
        fun j ↦ perturbedLogConst E s Ω (exteriorShell Ω W ((j : ℝ) + 1)) M := by rfl

variable (E) in
/-- Antitone radial logarithmic stability exponent `σ(r) ∈ (0, 1)` over integer shell radii
`1, …, ⌊max 0 r⌋₊ + 1`, in standard Lean axioms. -/
def radialLogExp (s : ℝ) (Ω W : Set E) (r : ℝ) : ℝ :=
  (Finset.range (Nat.floor (max 0 r) + 1)).inf' Finset.nonempty_range_add_one
    fun j ↦ perturbedLogExp E s Ω (exteriorShell Ω W ((j : ℝ) + 1))
/-- Definitional formula for `radialLogExp`. -/
theorem radialLogExp_def (s : ℝ) (Ω W : Set E) (r : ℝ) :
    radialLogExp E s Ω W r =
      (Finset.range (Nat.floor (max 0 r) + 1)).inf' Finset.nonempty_range_add_one
        fun j ↦ perturbedLogExp E s Ω (exteriorShell Ω W ((j : ℝ) + 1)) := by rfl
/-- Lower bound `1 ≤ radialLogConst E s Ω W M r`. -/
theorem one_le_radialLogConst (s : ℝ) (Ω W : Set E) (M r : ℝ) :
    1 ≤ radialLogConst E s Ω W M r := by
  unfold radialLogConst
  have h0 : 0 ∈ Finset.range (Nat.floor (max 0 r) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  exact (one_le_perturbedLogConst s Ω (exteriorShell Ω W (((0 : ℕ) : ℝ) + 1)) M).trans
    (Finset.le_sup' (f := fun j : ℕ ↦ perturbedLogConst E s Ω (exteriorShell Ω W ((j : ℝ) + 1)) M)
      h0)
/-- Strict positivity `0 < radialLogConst E s Ω W M r`. -/
theorem radialLogConst_pos (s : ℝ) (Ω W : Set E) (M r : ℝ) :
    0 < radialLogConst E s Ω W M r := lt_of_lt_of_le zero_lt_one (one_le_radialLogConst s Ω W M r)
/-- Strict positivity `0 < radialLogExp E s Ω W r`. -/
theorem radialLogExp_pos (s : ℝ) (Ω W : Set E) (r : ℝ) : 0 < radialLogExp E s Ω W r :=
  (Finset.lt_inf'_iff _).mpr fun j _ ↦ perturbedLogExp_pos s Ω (exteriorShell Ω W ((j : ℝ) + 1))
/-- Upper bound `radialLogExp E s Ω W r < 1`. -/
theorem radialLogExp_lt_one (s : ℝ) (Ω W : Set E) (r : ℝ) : radialLogExp E s Ω W r < 1 := by
  unfold radialLogExp
  have h0 : 0 ∈ Finset.range (Nat.floor (max 0 r) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  exact (Finset.inf'_le (f := fun j : ℕ ↦ perturbedLogExp E s Ω (exteriorShell Ω W ((j : ℝ) + 1)))
    h0).trans_lt (perturbedLogExp_lt_one s Ω _)
/-- `radialLogConst E s Ω W M` is nondecreasing in `r`. -/
theorem radialLogConst_mono (s : ℝ) (Ω W : Set E) (M : ℝ) :
    Monotone (radialLogConst E s Ω W M) := fun _ _ hr ↦
  Finset.sup'_mono _ (Finset.range_mono
    (Nat.add_le_add_right (Nat.floor_mono (max_le_max_left 0 hr)) 1)) _
/-- `radialLogExp E s Ω W` is nonincreasing in `r`. -/
theorem radialLogExp_anti (s : ℝ) (Ω W : Set E) : Antitone (radialLogExp E s Ω W) := fun _ _ hr ↦
  Finset.le_inf' _ _ fun _ hj ↦ Finset.inf'_le _
    (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono (max_le_max_left 0 hr)) 1) hj)
/-- `radialLogConst E s Ω W M r` is nondecreasing in `M`. -/
theorem radialLogConst_mono_norm (s : ℝ) (Ω W : Set E) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (r : ℝ) :
    radialLogConst E s Ω W M₁ r ≤ radialLogConst E s Ω W M₂ r := by
  unfold radialLogConst
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  exact (perturbedLogConst_mono_norm s Ω (exteriorShell Ω W ((j : ℝ) + 1)) hM).trans
    (Finset.le_sup' (f := fun k : ℕ ↦ perturbedLogConst E s Ω (exteriorShell Ω W ((k : ℝ) + 1)) M₂)
      hj)

/-- **Radial Perturbed Logarithmic Stability**: for unbounded open `W`, smooth bounded nonempty
open `Ω`, bounded perturbation `‖Ψ‖ ≤ M`, unit source `v`, and weak solution `w ∈ H̃^s(Ω)` whose
exterior shell norm `η_r = ‖restrictNegCLM E s (exteriorShell Ω W r) (fracDirichletFormCLM E s w)‖`
satisfies `η_r < 1`, `‖domainLpToNegCLM E s Ω v‖` is bounded by
`radialLogConst E s Ω W M r * |Real.log η_r| ^ (-radialLogExp E s Ω W r)`. -/
theorem logStability_perturbed_radial [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hW_open : IsOpen W) (hW_unbdd : ¬ Bornology.IsBounded W)
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)} {M : ℝ}
    (hM_nn : 0 ≤ M) (hΨ_le : ‖Ψ‖ ≤ M)
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv_norm : ‖v‖ = 1)
    {w : RealFracSobolev E s} (hw_mem : w ∈ tildeSubmodule E s Ω)
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume)
    {r : ℝ}
    (hη_lt : ‖restrictNegCLM E s (exteriorShell Ω W r) (fracDirichletFormCLM E s w)‖ < 1) :
    ‖domainLpToNegCLM E s Ω v‖ ≤
      radialLogConst E s Ω W M r *
        |Real.log ‖restrictNegCLM E s (exteriorShell Ω W r) (fracDirichletFormCLM E s w)‖| ^
          (-radialLogExp E s Ω W r) := by
  set j : ℕ := Nat.floor (max 0 r)
  set W' : Set E := exteriorShell Ω W ((j : ℝ) + 1)
  set η_r : ℝ := ‖restrictNegCLM E s (exteriorShell Ω W r) (fracDirichletFormCLM E s w)‖
  set η' : ℝ := ‖restrictNegCLM E s W' (fracDirichletFormCLM E s w)‖
  have hW'_open : IsOpen W' := isOpen_exteriorShell hW_open _
  have hW'_ne : W'.Nonempty := exteriorShell_nonempty_of_isBounded_not_isBounded hΩ_bdd hW_unbdd _
  have hW'_ext : W' ⊆ (closure Ω)ᶜ := exteriorShell_subset_compl_closure Ω W _
  have hη'_le : η' ≤ η_r := norm_restrictNegCLM_mono
    (exteriorShell_anti Ω W ((le_max_right 0 r).trans (Nat.lt_floor_add_one (max 0 r)).le)) _
  have hη'_lt : η' < 1 := lt_of_le_of_lt hη'_le hη_lt
  have hη'_pos : 0 < η' := by
    dsimp only [η']; rw [restrictNegCLM_apply]
    exact fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ hW'_open hW'_ne hW'_ext hw_mem
      (ne_zero_of_weak_sol_unit_rhs hΩ_smooth.isOpen hv_norm hw_eq)
  have hη_r_pos : 0 < η_r := lt_of_lt_of_le hη'_pos hη'_le
  have hj_mem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
  have hC_le : perturbedLogConst E s Ω W' M ≤ radialLogConst E s Ω W M r := by
    unfold radialLogConst
    exact Finset.le_sup'
      (f := fun k : ℕ ↦ perturbedLogConst E s Ω (exteriorShell Ω W ((k : ℝ) + 1)) M) hj_mem
  have hσ_le : radialLogExp E s Ω W r ≤ perturbedLogExp E s Ω W' := by
    unfold radialLogExp
    exact Finset.inf'_le
      (f := fun k : ℕ ↦ perturbedLogExp E s Ω (exteriorShell Ω W ((k : ℝ) + 1))) hj_mem
  have hlog_r_neg : Real.log η_r < 0 := Real.log_neg hη_r_pos hη_lt
  have habs_r_pos : 0 < |Real.log η_r| := abs_pos.mpr hlog_r_neg.ne
  by_cases hlog_ge_one : 1 ≤ |Real.log η_r|
  · have hstab' := logStability_perturbed hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW'_open hW'_ne hW'_ext
      hM_nn hΨ_le hv_norm hw_mem hw_eq hη'_lt
    have habs_le : |Real.log η_r| ≤ |Real.log η'| := by
      rw [abs_of_neg hlog_r_neg, abs_of_neg (Real.log_neg hη'_pos hη'_lt)]
      exact neg_le_neg (Real.log_le_log hη'_pos hη'_le)
    exact hstab'.trans (mul_le_mul hC_le ((Real.rpow_le_rpow_of_nonpos habs_r_pos habs_le
      (neg_nonpos.mpr (perturbedLogExp_pos s Ω W').le)).trans
      (Real.rpow_le_rpow_of_exponent_le hlog_ge_one (neg_le_neg hσ_le)))
      (by positivity) (radialLogConst_pos s Ω W M r).le)
  · push Not at hlog_ge_one
    have hvDual_le_one : ‖domainLpToNegCLM E s Ω v‖ ≤ 1 := by
      simpa only [hv_norm] using norm_domainLpToNegCLM_apply_le (E := E) (s := s) (Ω := Ω) v
    have hrpow_ge_one := Real.one_le_rpow_of_pos_of_le_one_of_nonpos habs_r_pos hlog_ge_one.le
      (neg_nonpos.mpr (radialLogExp_pos s Ω W r).le)
    exact hvDual_le_one.trans ((one_mul (1 : ℝ)).symm.le.trans (mul_le_mul
      (one_le_radialLogConst s Ω W M r) hrpow_ge_one zero_le_one
      (radialLogConst_pos s Ω W M r).le))

variable (E) in
/-- Quasilocal decay condition requiring `c_M(r) |log (μ r)|^{-σ(r)} → 0` as `r → ∞`. -/
def SatisfiesDecayCondition (s : ℝ) (Ω W : Set E) (M : ℝ) (μ : ℝ → ℝ) : Prop :=
  Tendsto (fun r ↦ radialLogConst E s Ω W M r *
    |Real.log (μ r)| ^ (-radialLogExp E s Ω W r)) atTop (𝓝 0)
/-- Definitional formula for `SatisfiesDecayCondition`. -/
theorem satisfiesDecayCondition_def (s : ℝ) (Ω W : Set E) (M : ℝ) (μ : ℝ → ℝ) :
    SatisfiesDecayCondition E s Ω W M μ =
      Tendsto (fun r ↦ radialLogConst E s Ω W M r *
        |Real.log (μ r)| ^ (-radialLogExp E s Ω W r)) atTop (𝓝 0) := by rfl
/-- Characterization of `SatisfiesDecayCondition`. -/
@[simp, grind =] theorem satisfiesDecayCondition_iff {s : ℝ} {Ω W : Set E} {M : ℝ} {μ : ℝ → ℝ} :
    SatisfiesDecayCondition E s Ω W M μ ↔
      Tendsto (fun r ↦ radialLogConst E s Ω W M r *
        |Real.log (μ r)| ^ (-radialLogExp E s Ω W r)) atTop (𝓝 0) := Iff.rfl
/-- Any eventually zero decay function satisfies `SatisfiesDecayCondition`. -/
theorem satisfiesDecayCondition_of_eventually_zero (s : ℝ) (Ω W : Set E) (M : ℝ) {μ : ℝ → ℝ}
    (hzero : ∀ᶠ r in atTop, μ r = 0) : SatisfiesDecayCondition E s Ω W M μ :=
  tendsto_const_nhds.congr' (hzero.mono fun r hr ↦ by
    simp [hr, Real.zero_rpow (neg_ne_zero.mpr (radialLogExp_pos s Ω W r).ne')])
/-- `SatisfiesDecayCondition` is antitone in `M`. -/
theorem satisfiesDecayCondition_anti_norm {s : ℝ} {Ω W : Set E} {M₁ M₂ : ℝ} {μ : ℝ → ℝ}
    (hM : M₁ ≤ M₂) (hdecay : SatisfiesDecayCondition E s Ω W M₂ μ) :
    SatisfiesDecayCondition E s Ω W M₁ μ :=
  squeeze_zero (fun r ↦ mul_nonneg (radialLogConst_pos s Ω W M₁ r).le (Real.rpow_nonneg
    (abs_nonneg _) _)) (fun r ↦ mul_le_mul_of_nonneg_right (radialLogConst_mono_norm s Ω W hM r)
    (Real.rpow_nonneg (abs_nonneg _) _)) hdecay

/-- Multiplying the decay function by `K > 0` preserves vanishing of
`radialLogConst E s Ω W M r * |Real.log (μ r * K)| ^ (-radialLogExp E s Ω W r)` as `r → ∞`. -/
theorem tendsto_radialLog_mul_const {s : ℝ} {Ω W : Set E} {M : ℝ} {μ : ℝ → ℝ} {K : ℝ}
    (hdecay : SatisfiesDecayCondition E s Ω W M μ) (hμ_tendsto : Tendsto μ atTop (𝓝 0))
    (hμ_nn : ∀ᶠ r in atTop, 0 ≤ μ r) (hK : 0 < K) :
    Tendsto (fun r ↦ radialLogConst E s Ω W M r *
      |Real.log (μ r * K)| ^ (-radialLogExp E s Ω W r)) atTop (𝓝 0) := by
  set t₀ : ℝ := min (1 / 2) ((2 * K) ^ (-(2 : ℝ)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hdom : ∀ᶠ r in atTop,
      radialLogConst E s Ω W M r * |Real.log (μ r * K)| ^ (-radialLogExp E s Ω W r) ≤
        2 * (radialLogConst E s Ω W M r * |Real.log (μ r)| ^ (-radialLogExp E s Ω W r)) := by
    filter_upwards [hμ_nn, hμ_tendsto.eventually (Iio_mem_nhds ht₀_pos)] with r hμr_nn hμr_lt
    rcases eq_or_lt_of_le hμr_nn with h0 | hμr_pos
    · simp [← h0, Real.zero_rpow (neg_ne_zero.mpr (radialLogExp_pos s Ω W r).ne')]
    · have hμ_lt_one : μ r < 1 := lt_trans (lt_of_lt_of_le hμr_lt (min_le_left _ _)) (by norm_num)
      have hsqrt_le : (μ r) ^ (1 / 2 : ℝ) ≤ (2 * K)⁻¹ :=
        (Real.rpow_le_rpow hμr_pos.le (lt_of_lt_of_le hμr_lt (min_le_right _ _)).le
          (by norm_num)).trans_eq <| by
          rw [← Real.rpow_mul (by positivity), show -(2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one]
      have hprod_le : μ r * K ≤ (μ r) ^ (1 / 2 : ℝ) := by
        have hsplit : μ r = (μ r) ^ (1 / 2 : ℝ) * (μ r) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hμr_pos]; norm_num
        have hK_le : (μ r) ^ (1 / 2 : ℝ) * K ≤ 1 :=
          (mul_le_mul_of_nonneg_right hsqrt_le hK.le).trans (by field_simp [hK.ne']; norm_num)
        calc μ r * K = (μ r) ^ (1 / 2 : ℝ) * ((μ r) ^ (1 / 2 : ℝ) * K) := by
              conv_lhs => rw [hsplit]
              ring
          _ ≤ (μ r) ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hK_le (by positivity)
          _ = (μ r) ^ (1 / 2 : ℝ) := mul_one _
      have hrpow := (abs_log_rpow_le_of_le_rpow hμr_pos hμ_lt_one (mul_pos hμr_pos hK)
        (by norm_num) (by norm_num) (radialLogExp_pos s Ω W r) (radialLogExp_lt_one s Ω W r)
        hprod_le).2
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hrpow
      linarith [mul_le_mul_of_nonneg_left hrpow (radialLogConst_pos s Ω W M r).le]
  exact squeeze_zero' (Eventually.of_forall fun r ↦
    mul_nonneg (radialLogConst_pos s Ω W M r).le (Real.rpow_nonneg (abs_nonneg _) _))
    hdom (by simpa only [mul_zero] using hdecay.const_mul 2)

/-- **Radius Selection for Quantitative Runge Approximation**: under `SatisfiesDecayCondition`,
`μ → 0`, and eventual positivity `∀ᶠ r in atTop, 0 < μ r`, for any `ε > 0`, `0 < δ < 1`, and
`0 ≤ C`, there exists `R > 0` with `0 < μ R`, `μ R ^ (1 - δ) + C * μ R < 1`, and
`c_M(R) * |Real.log (μ R ^ (1 - δ) + C * μ R)| ^ (-σ(R)) < ε`. -/
theorem exists_large_radius_for_Qrunge {s : ℝ} {Ω W : Set E} {M : ℝ} {μ : ℝ → ℝ}
    (hdecay : SatisfiesDecayCondition E s Ω W M μ) (hμ_tendsto : Tendsto μ atTop (𝓝 0))
    (hμ_pos : ∀ᶠ r in atTop, 0 < μ r)
    {ε δ C : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hC : 0 ≤ C) :
    ∃ R > 0,
      μ R ^ (1 - δ) + C * μ R < 1 ∧
      radialLogConst E s Ω W M R *
        |Real.log (μ R ^ (1 - δ) + C * μ R)| ^ (-radialLogExp E s Ω W R) < ε := by
  set α : ℝ := (1 - δ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt_one : α < 1 := by dsimp only [α]; linarith
  have hC1_pos : 0 < C + 1 := by linarith
  set t₀ : ℝ := min (1 / 2) (min ((C + 1) ^ (-(1 / δ))) ((1 / 2 : ℝ) ^ (1 / α)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos hC1_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
  obtain ⟨R, hR_pos, hμR_pos, hμR_lt, hdec_R⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hμ_pos.and ((hμ_tendsto.eventually (Iio_mem_nhds ht₀_pos)).and
      (hdecay.eventually (Iio_mem_nhds (mul_pos hα_pos hε)))))).exists
  have hμR_lt_one : μ R < 1 := lt_trans (lt_of_lt_of_le hμR_lt (min_le_left _ _)) (by norm_num)
  have hμ_δ_le : μ R ^ δ ≤ (C + 1)⁻¹ :=
    (Real.rpow_le_rpow hμR_pos.le
      (lt_of_lt_of_le hμR_lt ((min_le_right _ _).trans (min_le_left _ _))).le hδ₀.le).trans_eq <| by
      rw [← Real.rpow_mul hC1_pos.le, show -(1 / δ) * δ = -1 by field_simp [hδ₀.ne'],
        Real.rpow_neg_one]
  have hCμ_le : C * μ R ≤ μ R ^ (1 - δ) := by
    have hsplit : μ R = μ R ^ δ * μ R ^ (1 - δ) := by
      rw [← Real.rpow_add hμR_pos]; ring_nf; rw [Real.rpow_one]
    have hCmul_le : C * μ R ^ δ ≤ 1 :=
      (mul_le_mul (by linarith) hμ_δ_le (Real.rpow_nonneg hμR_pos.le _) hC1_pos.le).trans_eq
        (mul_inv_cancel₀ hC1_pos.ne')
    calc C * μ R = (C * μ R ^ δ) * μ R ^ (1 - δ) := by conv_lhs => rw [hsplit]
                                                       ring
      _ ≤ 1 * μ R ^ (1 - δ) := mul_le_mul_of_nonneg_right hCmul_le (by positivity)
      _ = μ R ^ (1 - δ) := one_mul _
  have hμ_α_le : μ R ^ α ≤ 1 / 2 :=
    (Real.rpow_le_rpow hμR_pos.le (lt_of_lt_of_le hμR_lt
      ((min_le_right _ _).trans (min_le_right _ _))).le hα_pos.le).trans_eq <| by
      rw [← Real.rpow_mul (by norm_num), show (1 / α) * α = 1 by field_simp [hα_pos.ne'],
        Real.rpow_one]
  have hsum_pos : 0 < μ R ^ (1 - δ) + C * μ R :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hμR_pos _) (mul_nonneg hC hμR_pos.le)
  have hsum_le : μ R ^ (1 - δ) + C * μ R ≤ μ R ^ α := by
    have hsplit2 : μ R ^ (1 - δ) = μ R ^ α * μ R ^ α := by
      rw [← Real.rpow_add hμR_pos]; congr 1; dsimp only [α]; ring
    calc μ R ^ (1 - δ) + C * μ R ≤ (2 * μ R ^ α) * μ R ^ α := by linarith [hsplit2]
      _ ≤ 1 * μ R ^ α := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = μ R ^ α := one_mul _
  obtain ⟨hsum_lt_one, hrpow_le⟩ := abs_log_rpow_le_of_le_rpow hμR_pos hμR_lt_one hsum_pos
    hα_pos hα_lt_one.le (radialLogExp_pos s Ω W R) (radialLogExp_lt_one s Ω W R) hsum_le
  refine ⟨R, hR_pos, hsum_lt_one, ?_⟩
  calc radialLogConst E s Ω W M R *
          |Real.log (μ R ^ (1 - δ) + C * μ R)| ^ (-radialLogExp E s Ω W R)
      ≤ α⁻¹ * (radialLogConst E s Ω W M R * |Real.log (μ R)| ^ (-radialLogExp E s Ω W R)) := by
        linarith [mul_le_mul_of_nonneg_left hrpow_le (radialLogConst_pos s Ω W M R).le]
    _ < α⁻¹ * (α * ε) := mul_lt_mul_of_pos_left hdec_R (inv_pos.mpr hα_pos)
    _ = ε := by field_simp [hα_pos.ne']

end RadialStabilityAndDecay

/-! ### Part 3: Appendix Ball-Chain Geometry and `h`-Optimization Algebra -/

section AppendixGeometry

/-- Admissible three-ball radius `r(y) = y / 5` at vertical height `y`. -/
def appendixRadius (y : ℝ) : ℝ := y / 5
/-- Definitional formula for `appendixRadius`. -/
theorem appendixRadius_def (y : ℝ) : appendixRadius y = y / 5 := by rfl
/-- Positivity of `appendixRadius y` for `y > 0`. -/
theorem appendixRadius_pos {y : ℝ} (hy : 0 < y) : 0 < appendixRadius y := by
  rw [appendixRadius_def]; positivity
/-- Upward ball-chain heights `y_N = (7 / 6)^N * ((5 / 12) * rW)`. -/
def upwardHeight (rW : ℝ) (N : ℕ) : ℝ := (7 / 6 : ℝ) ^ N * ((5 / 12 : ℝ) * rW)
/-- Definitional formula for `upwardHeight`. -/
theorem upwardHeight_def (rW : ℝ) (N : ℕ) :
    upwardHeight rW N = (7 / 6 : ℝ) ^ N * ((5 / 12 : ℝ) * rW) := by rfl
@[simp] theorem upwardHeight_zero (rW : ℝ) : upwardHeight rW 0 = (5 / 12 : ℝ) * rW := by
  simp [upwardHeight_def]
@[simp] theorem upwardHeight_succ (rW : ℝ) (N : ℕ) :
    upwardHeight rW (N + 1) = (7 / 6 : ℝ) * upwardHeight rW N := by
  simp only [upwardHeight_def, pow_succ]; ring
/-- Positivity of `upwardHeight rW N` for `rW > 0`. -/
theorem upwardHeight_pos {rW : ℝ} (hrW : 0 < rW) (N : ℕ) : 0 < upwardHeight rW N := by
  rw [upwardHeight_def]; positivity
/-- Downward ball-chain heights `z_k = (9 / 10)^k * z₀`. -/
def downwardHeight (z₀ : ℝ) (k : ℕ) : ℝ := (9 / 10 : ℝ) ^ k * z₀
/-- Definitional formula for `downwardHeight`. -/
theorem downwardHeight_def (z₀ : ℝ) (k : ℕ) :
    downwardHeight z₀ k = (9 / 10 : ℝ) ^ k * z₀ := by rfl
@[simp] theorem downwardHeight_zero (z₀ : ℝ) : downwardHeight z₀ 0 = z₀ := by
  simp [downwardHeight_def]
@[simp] theorem downwardHeight_succ (z₀ : ℝ) (k : ℕ) :
    downwardHeight z₀ (k + 1) = (9 / 10 : ℝ) * downwardHeight z₀ k := by
  simp only [downwardHeight_def, pow_succ]; ring
/-- Positivity of `downwardHeight z₀ k` for `z₀ > 0`. -/
theorem downwardHeight_pos {z₀ : ℝ} (hz₀ : 0 < z₀) (k : ℕ) : 0 < downwardHeight z₀ k := by
  rw [downwardHeight_def]; positivity

section BallInclusions

variable {E : Type*} [NormedAddCommGroup E]

private theorem dist_toLp_prod_eq_sqrt (x₁ x₂ : E) (y₁ y₂ : ℝ) :
    dist (WithLp.toLp 2 (x₁, y₁)) (WithLp.toLp 2 (x₂, y₂)) =
      Real.sqrt (dist x₁ x₂ ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp [dist_eq_norm]

private theorem dist_toLp_prod_same_fst (x : E) (y₁ y₂ : ℝ) :
    dist (WithLp.toLp 2 (x, y₁)) (WithLp.toLp 2 (x, y₂)) = |y₁ - y₂| := by
  rw [dist_toLp_prod_eq_sqrt, dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- **Initial upper-half-space ball inclusion**: for `rW > 0` and `y₁ = (5 / 12) * rW`,
`B_{r(y₁)}(xW, y₁) ⊆ B_{rW / 2}(xW, 0)` in `WithLp 2 (E × ℝ)`. -/
theorem appendix_initial_ball_subset (xW : E) {rW : ℝ} (hrW : 0 < rW) :
    Metric.ball (WithLp.toLp 2 (xW, (5 / 12 : ℝ) * rW))
        (appendixRadius ((5 / 12 : ℝ) * rW)) ⊆
      Metric.ball (WithLp.toLp 2 (xW, (0 : ℝ))) (rW / 2) := by
  refine Metric.ball_subset_ball' ?_
  rw [dist_toLp_prod_same_fst, sub_zero, abs_of_pos (by positivity : 0 < (5 / 12 : ℝ) * rW),
    appendixRadius_def]; linarith
/-- **Upward three-ball inclusion step**: for `y > 0`,
`B_{r((7 / 6) * y)}(xW, (7 / 6) * y) ⊆ B_{2 r(y)}(xW, y)` in `WithLp 2 (E × ℝ)`. -/
theorem appendix_upward_ball_subset (xW : E) {y : ℝ} (hy : 0 < y) :
    Metric.ball (WithLp.toLp 2 (xW, (7 / 6 : ℝ) * y))
        (appendixRadius ((7 / 6 : ℝ) * y)) ⊆
      Metric.ball (WithLp.toLp 2 (xW, y)) (2 * appendixRadius y) := by
  refine Metric.ball_subset_ball' ?_
  rw [dist_toLp_prod_same_fst, appendixRadius_def, appendixRadius_def,
    abs_of_pos (by linarith : 0 < (7 / 6 : ℝ) * y - y)]; linarith
/-- Iterated upward ball inclusion along `upwardHeight rW N`. -/
theorem appendix_upwardHeight_ball_subset (xW : E) {rW : ℝ} (hrW : 0 < rW) (N : ℕ) :
    Metric.ball (WithLp.toLp 2 (xW, upwardHeight rW (N + 1)))
        (appendixRadius (upwardHeight rW (N + 1))) ⊆
      Metric.ball (WithLp.toLp 2 (xW, upwardHeight rW N))
        (2 * appendixRadius (upwardHeight rW N)) := by
  rw [upwardHeight_succ]; exact appendix_upward_ball_subset xW (upwardHeight_pos hrW N)
/-- **Downward quadratic height inequality**: `(z₀ - z₁)^2 + r(z₀)^2 / 4 ≤ r(z₁)^2` for
`z₁ = (9 / 10) * z₀`. -/
theorem appendix_downward_height_sq_ineq (z₀ : ℝ) :
    let z₁ : ℝ := (9 / 10 : ℝ) * z₀
    (z₀ - z₁) ^ 2 + (appendixRadius z₀) ^ 2 / 4 ≤ (appendixRadius z₁) ^ 2 := by
  intro z₁; dsimp only [z₁]; rw [appendixRadius_def, appendixRadius_def]; nlinarith
/-- **Downward triangle-inequality sum bound**: for `z₀ > 0` and `z₁ = (9 / 10) * z₀`,
`r(z₁) + √((z₀ - z₁)^2 + r(z₀)^2 / 4) ≤ 2 * r(z₀)`. -/
theorem appendix_downward_height_sum_ineq {z₀ : ℝ} (hz₀ : 0 < z₀) :
    let z₁ : ℝ := (9 / 10 : ℝ) * z₀
    appendixRadius z₁ + Real.sqrt ((z₀ - z₁) ^ 2 + (appendixRadius z₀) ^ 2 / 4) ≤
      2 * appendixRadius z₀ := by
  intro z₁; dsimp only [z₁]; rw [appendixRadius_def, appendixRadius_def]
  have hsqrt : Real.sqrt ((z₀ - (9 / 10 : ℝ) * z₀) ^ 2 + (z₀ / 5) ^ 2 / 4) ≤
      (11 / 50 : ℝ) * z₀ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  linarith
/-- **Downward three-ball inclusion step**: for `z₀ > 0`, `z₁ = (9 / 10) * z₀`, and
`dist x' x ≤ r(z₀) / 2`, `B_{r(z₁)}(x', z₁) ⊆ B_{2 r(z₀)}(x, z₀)` in `WithLp 2 (E × ℝ)`. -/
theorem appendix_downward_ball_subset {x x' : E} {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hx : dist x' x ≤ appendixRadius z₀ / 2) :
    let z₁ : ℝ := (9 / 10 : ℝ) * z₀
    Metric.ball (WithLp.toLp 2 (x', z₁)) (appendixRadius z₁) ⊆
      Metric.ball (WithLp.toLp 2 (x, z₀)) (2 * appendixRadius z₀) := by
  intro z₁; refine Metric.ball_subset_ball' ?_; rw [dist_toLp_prod_eq_sqrt]
  have hsq : dist x' x ^ 2 + (z₁ - z₀) ^ 2 ≤ (z₀ - z₁) ^ 2 + (appendixRadius z₀) ^ 2 / 4 := by
    have h1 : dist x' x ^ 2 ≤ (appendixRadius z₀ / 2) ^ 2 := by
      nlinarith [dist_nonneg (x := x') (y := x)]
    linarith [show (appendixRadius z₀ / 2) ^ 2 = (appendixRadius z₀) ^ 2 / 4 by ring,
      show (z₁ - z₀) ^ 2 = (z₀ - z₁) ^ 2 by ring]
  linarith [Real.sqrt_le_sqrt hsq, appendix_downward_height_sum_ineq hz₀]

end BallInclusions

/-- **Three-ball iteration inequality**: if `0 ≤ a i`, `a 0 ≤ K * E * (η / E) ^ α`, and
`a (i + 1) ≤ K * E ^ (1 - α) * (a i) ^ α` with `K > 1`, `E > 0`, `η > 0`, `0 < α < 1`, then
`a N ≤ K ^ ((1 - α ^ (N + 1)) / (1 - α)) * E * (η / E) ^ (α ^ (N + 1))`. -/
theorem appendix_three_ball_iter {a : ℕ → ℝ} {K E η α : ℝ}
    (hK : 1 < K) (hE : 0 < E) (hη : 0 < η) (hα₀ : 0 < α) (hα₁ : α < 1)
    (ha_nn : ∀ i, 0 ≤ a i) (ha0 : a 0 ≤ K * E * (η / E) ^ α)
    (hastep : ∀ i, a (i + 1) ≤ K * E ^ (1 - α) * (a i) ^ α) (N : ℕ) :
    a N ≤ K ^ ((1 - α ^ (N + 1)) / (1 - α)) * E * (η / E) ^ (α ^ (N + 1)) := by
  have hK_pos : 0 < K := lt_trans zero_lt_one hK
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  induction N with
  | zero => simpa only [zero_add, pow_one, div_self h1α.ne', Real.rpow_one] using ha0
  | succ N ih =>
    have hpow := Real.rpow_le_rpow (ha_nn N) ih hα₀.le
    have hK_nn : 0 ≤ K ^ ((1 - α ^ (N + 1)) / (1 - α)) := Real.rpow_nonneg hK_pos.le _
    have hηE_pos : 0 < η / E := div_pos hη hE
    have hrhs_eq :
        K * E ^ (1 - α) *
            (K ^ ((1 - α ^ (N + 1)) / (1 - α)) * E * (η / E) ^ (α ^ (N + 1))) ^ α =
          K ^ ((1 - α ^ (N + 1 + 1)) / (1 - α)) * E * (η / E) ^ (α ^ (N + 1 + 1)) := by
      rw [Real.mul_rpow (mul_nonneg hK_nn hE.le) (Real.rpow_nonneg hηE_pos.le _),
        Real.mul_rpow hK_nn hE.le, ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hηE_pos.le]
      have hK_comb : K * K ^ ((1 - α ^ (N + 1)) / (1 - α) * α) =
          K ^ ((1 - α ^ (N + 1 + 1)) / (1 - α)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one K]
        rw [← Real.rpow_add hK_pos]; congr 1; rw [pow_succ]; field_simp [h1α.ne']; ring
      have hE_comb : E ^ (1 - α) * E ^ α = E := by
        rw [← Real.rpow_add hE, sub_add_cancel, Real.rpow_one]
      calc K * E ^ (1 - α) *
              (K ^ ((1 - α ^ (N + 1)) / (1 - α) * α) * E ^ α * (η / E) ^ (α ^ (N + 1) * α))
          = (K * K ^ ((1 - α ^ (N + 1)) / (1 - α) * α)) * (E ^ (1 - α) * E ^ α) *
              (η / E) ^ (α ^ (N + 1) * α) := by ring
        _ = K ^ ((1 - α ^ (N + 1 + 1)) / (1 - α)) * E * (η / E) ^ (α ^ (N + 1 + 1)) := by
              rw [hK_comb, hE_comb, ← pow_succ]
    calc a (N + 1) ≤ K * E ^ (1 - α) * (a N) ^ α := hastep N
      _ ≤ K * E ^ (1 - α) *
            (K ^ ((1 - α ^ (N + 1)) / (1 - α)) * E * (η / E) ^ (α ^ (N + 1))) ^ α :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hK_pos.le (Real.rpow_nonneg hE.le _))
      _ = K ^ ((1 - α ^ (N + 1 + 1)) / (1 - α)) * E * (η / E) ^ (α ^ (N + 1 + 1)) := hrhs_eq

/-- Elementary exponential-vs-polynomial bound `e^{-x} ≤ m^m (e x)^{-m}` for `x > 0`, `m > 0`. -/
theorem exp_neg_le_rpow {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    Real.exp (-x) ≤ m ^ m * (Real.exp 1 * x) ^ (-m) := by
  have h1 : x / m ≤ Real.exp (x / m - 1) := by linarith [Real.add_one_le_exp (x / m - 1)]
  have h2 : Real.exp 1 * (x / m) ≤ Real.exp (x / m) := by
    rw [Real.exp_sub] at h1
    simpa [mul_div_cancel₀ _ (Real.exp_pos 1).ne'] using
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  have h3 : (Real.exp 1 * x / m) ^ m ≤ Real.exp x := by
    simpa [← Real.exp_mul, div_mul_cancel₀ x hm.ne', ← mul_div_assoc] using
      Real.rpow_le_rpow (by positivity) h2 hm.le
  rw [Real.div_rpow (by positivity) hm.le] at h3
  have h4 := ((div_le_iff₀ (Real.rpow_pos_of_pos hm m)).mp h3).trans_eq (mul_comm _ _)
  have hex_pos : 0 < (Real.exp 1 * x) ^ m := Real.rpow_pos_of_pos (by positivity) m
  rw [Real.exp_neg, Real.rpow_neg (by positivity), inv_le_iff_one_le_mul₀' (Real.exp_pos x)]
  exact (mul_inv_cancel₀ hex_pos.ne').symm.le.trans
    ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring))

/-- **Appendix `h`-optimization inequality**: for `k ∈ (0, 1)`, `D > 0`, `β > 0`, `n : ℕ`, and
`z ≥ 1`, setting `h := (k ^ (-D) + z ^ (1 / 2)) ^ (-1 / D)` and `m := (10 * n + β) / D`, we have
`0 < h < k` and `h ^ (-(10 * n)) * exp (-z * h ^ D) + h ^ β` is bounded above by
`(1 + m ^ m * (2 * k ^ (-D)) ^ (2 * m)) * z ^ (-β / (2 * D))`. -/
theorem appendix_h_optimization {k D β z : ℝ} (n : ℕ)
    (hk₀ : 0 < k) (hk₁ : k < 1) (hD : 0 < D) (hβ : 0 < β) (hz : 1 ≤ z) :
    let h : ℝ := (k ^ (-D) + z ^ (1 / 2 : ℝ)) ^ (-1 / D)
    let m : ℝ := (10 * (n : ℝ) + β) / D
    0 < h ∧ h < k ∧
      h ^ (-(10 * (n : ℝ))) * Real.exp (-z * h ^ D) + h ^ β ≤
        (1 + m ^ m * (2 * k ^ (-D)) ^ (2 * m)) * z ^ (-β / (2 * D)) := by
  intro h m
  set A : ℝ := k ^ (-D) + z ^ (1 / 2 : ℝ)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hkD_ge_one : 1 ≤ k ^ (-D) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hk₀ hk₁.le (neg_nonpos.mpr hD.le)
  have hz_half_ge_one : 1 ≤ z ^ (1 / 2 : ℝ) := Real.one_le_rpow hz (by norm_num)
  have hz_half_pos : 0 < z ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hz_pos _
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hh_lt_k : h < k := by
    have h1 := Real.rpow_lt_rpow_of_neg (by linarith) (by dsimp only [A]; linarith : k ^ (-D) < A)
      (by rw [neg_div]; exact neg_lt_zero.mpr (one_div_pos.mpr hD) : -1 / D < 0)
    have h2 : (k ^ (-D)) ^ (-1 / D) = k := by
      rw [← Real.rpow_mul hk₀.le, show -D * (-1 / D) = 1 by field_simp [hD.ne'], Real.rpow_one]
    exact h2 ▸ h1
  refine ⟨Real.rpow_pos_of_pos hA_pos _, hh_lt_k, ?_⟩
  have hm_pos : 0 < m := div_pos (by positivity) hD
  have hh_pow : ∀ q : ℝ, h ^ q = A ^ (-q / D) := fun q ↦ by
    change (A ^ (-1 / D)) ^ q = A ^ (-q / D); rw [← Real.rpow_mul hA_pos.le]; congr 1; ring
  have hhD : h ^ D = A⁻¹ := by
    rw [hh_pow D, show -D / D = -1 by field_simp [hD.ne'], Real.rpow_neg_one]
  have hh_neg10n : h ^ (-(10 * (n : ℝ))) = A ^ (10 * (n : ℝ) / D) := by rw [hh_pow, neg_neg]
  have hhβ_le : h ^ β ≤ z ^ (-β / (2 * D)) := by
    rw [hh_pow β, ← (by rw [← Real.rpow_mul hz_pos.le]; congr 1; ring :
      (z ^ (1 / 2 : ℝ)) ^ (-β / D) = z ^ (-β / (2 * D)))]
    exact Real.rpow_le_rpow_of_nonpos hz_half_pos (by dsimp only [A]; linarith)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hD.le)
  have hexp_bound : Real.exp (-z * h ^ D) ≤ m ^ m * z ^ (-m) * A ^ m := by
    have hzA_pos : 0 < z / A := div_pos hz_pos hA_pos
    rw [show -z * h ^ D = -(z / A) by rw [hhD, div_eq_mul_inv]; ring]
    have h0 := (exp_neg_le_rpow hzA_pos hm_pos).trans_eq (by
      rw [Real.mul_rpow (Real.exp_pos 1).le hzA_pos.le, Real.div_rpow hz_pos.le hA_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hA_pos.le, neg_neg]; ring :
      m ^ m * (Real.exp 1 * (z / A)) ^ (-m) = (Real.exp 1) ^ (-m) * (m ^ m * z ^ (-m) * A ^ m))
    have hexp1_le := Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_exp zero_le_one)
      (neg_nonpos.mpr hm_pos.le)
    exact h0.trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1_le (by positivity)
  have hA_le : A ≤ 2 * k ^ (-D) * z ^ (1 / 2 : ℝ) := by
    dsimp only [A]
    linarith [le_mul_of_one_le_right (by linarith : 0 ≤ k ^ (-D)) hz_half_ge_one,
      le_mul_of_one_le_left hz_half_pos.le hkD_ge_one]
  set p : ℝ := 10 * (n : ℝ) / D + m
  have hp_le_2m : p ≤ 2 * m := by
    dsimp only [p, m]
    linarith [div_le_div_of_nonneg_right (show 10 * (n : ℝ) ≤ 10 * (n : ℝ) + β by linarith) hD.le]
  have hA_pow_le : A ^ p ≤ (2 * k ^ (-D)) ^ (2 * m) * z ^ (p / 2) := by
    calc A ^ p
        ≤ (2 * k ^ (-D) * z ^ (1 / 2 : ℝ)) ^ p := Real.rpow_le_rpow hA_pos.le hA_le (by positivity)
      _ = (2 * k ^ (-D)) ^ p * (z ^ (1 / 2 : ℝ)) ^ p := Real.mul_rpow (by linarith) hz_half_pos.le
      _ ≤ (2 * k ^ (-D)) ^ (2 * m) * (z ^ (1 / 2 : ℝ)) ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_le_2m)
            (by positivity)
      _ = (2 * k ^ (-D)) ^ (2 * m) * z ^ (p / 2) := by rw [← Real.rpow_mul hz_pos.le]; congr 2; ring
  have hz_exp : z ^ (p / 2) * z ^ (-m) = z ^ (-β / (2 * D)) := by
    rw [← Real.rpow_add hz_pos]; congr 1; dsimp only [p, m]; field_simp [hD.ne']; ring
  have hterm1 : h ^ (-(10 * (n : ℝ))) * Real.exp (-z * h ^ D) ≤
      m ^ m * (2 * k ^ (-D)) ^ (2 * m) * z ^ (-β / (2 * D)) := by
    calc h ^ (-(10 * (n : ℝ))) * Real.exp (-z * h ^ D)
        ≤ A ^ (10 * (n : ℝ) / D) * (m ^ m * z ^ (-m) * A ^ m) := by
          rw [hh_neg10n]; exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = m ^ m * (A ^ p * z ^ (-m)) := by dsimp only [p]; rw [Real.rpow_add hA_pos]; ring
      _ ≤ m ^ m * (((2 * k ^ (-D)) ^ (2 * m) * z ^ (p / 2)) * z ^ (-m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_pow_le (by positivity))
            (by positivity)
      _ = m ^ m * (2 * k ^ (-D)) ^ (2 * m) * z ^ (-β / (2 * D)) := by rw [← hz_exp]; ring
  linarith [add_le_add hterm1 hhβ_le]

end AppendixGeometry

/-! ### Part 4: First Dirichlet Eigenpair and Erratum 1 Counterexamples -/

section Erratum1Counterexamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem isCompactOperator_tildeToDomainLp {s : ℝ} (hs₀ : 0 < s) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompactOperator
      ((restrictToDomainLp Ω).comp
        ((toLpCLM (E := E) (s := s)).comp (tildeSubmodule E s Ω).subtypeL)) := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : E)
  set R' : ℝ := max R 1
  have hΩ_sub : Ω ⊆ closedBall (0 : E) R' :=
    hR.trans ((ball_subset_ball (le_max_left R 1)).trans ball_subset_closedBall)
  let b : ContDiffBump (0 : E) :=
    { rIn := R', rOut := R' + 1,
      rIn_pos := lt_of_lt_of_le zero_lt_one (le_max_right R 1), rIn_lt_rOut := by linarith }
  let φ : 𝓢(E, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let T₀ : H^{s}(E) →L[ℂ] H^{0}(E) :=
    BesselPotentialSpace.inclusion hs₀.le ∘L BesselPotentialSpace.smulLeftCLM s φ
  let toLp0 : H^{0}(E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv :
      H^{0}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E)).restrictScalars ℝ
  let K_C : RealFracSobolev E s →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    toLp0 ∘L (T₀.restrictScalars ℝ) ∘L toBesselCLM
  have hK_C : IsCompactOperator K_C :=
    ((BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM φ hs₀).comp_clm
      toBesselCLM).clm_comp toLp0
  let reLp : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    Complex.reCLM.compLpL 2 (volume : Measure E)
  let K_R : tildeSubmodule E s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (restrictToDomainLp Ω).comp (reLp.comp (K_C.comp (tildeSubmodule E s Ω).subtypeL))
  have hK_C_ae : ∀ w : RealFracSobolev E s,
      (K_C w : E → ℂ) =ᵐ[volume] fun x ↦ φ x * (w.toLp x : ℂ) := fun w ↦ by
    have hloc : LocallyIntegrable (fun x : E ↦ φ x * (w.toLp x : ℂ)) volume :=
      ((Complex.ofRealCLM.comp_memLp' (Lp.memLp w.toLp)).locallyIntegrable
        one_le_two).continuous_mul φ.continuous
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (K_C w) hloc fun ψ ↦ ?_
    have hK_dist : ((K_C w : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ)
          (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) := by
      have h1 := (BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (K_C w)).symm
      have h2 : (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (K_C w) = T₀ w.toBessel := by
        simp only [K_C, toLp0, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', toBesselCLM_apply]
        exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm_apply_apply _
      rw [h1, h2]; simp [T₀, BesselPotentialSpace.toDistr_smulLeftCLM]
    rw [hK_dist, Lp.smulLeftCLM_toTemperedDistribution_apply φ.hasTemperateGrowth]
    exact integral_congr_ae
      ((Complex.ofRealCLM.coeFn_compLp w.toLp).mono fun x hx ↦ by simp [hx])
  have heq : (restrictToDomainLp Ω).comp
      ((toLpCLM (E := E) (s := s)).comp (tildeSubmodule E s Ω).subtypeL) = K_R := by
    ext1 u; refine Lp.ext ?_
    simp only [K_R, ContinuousLinearMap.comp_apply, toLpCLM_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype]
    filter_upwards [coeFn_restrictToDomainLp Ω u.1.toLp,
      coeFn_restrictToDomainLp Ω (reLp (K_C u.1)),
      ae_restrict_of_ae (Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure E))
        (K_C u.1)),
      ae_restrict_of_ae (hK_C_ae u.1),
      ae_restrict_mem hΩ_open.measurableSet] with x h1 h2 h3 h4 hxΩ
    have hφ1 : φ x = 1 := by
      change (b x : ℂ) = 1; rw [b.one_of_mem_closedBall (hΩ_sub hxΩ), Complex.ofReal_one]
    rw [h1, h2, h3, h4, hφ1, one_mul, Complex.reCLM_apply, Complex.ofReal_re]
  rw [heq]
  exact ((hK_C.comp_clm (tildeSubmodule E s Ω).subtypeL).clm_comp reLp).clm_comp
    (restrictToDomainLp Ω)

/-- **First Dirichlet Eigenpair of the Fractional Laplacian** (in standard Lean axioms):
for `[Nontrivial E]`, `0 < s < 1`, and nonempty bounded open `Ω ⊆ E`, there exist `lam₁ > 0` and
`φ₁ ∈ tildeSubmodule E s Ω` with `‖restrictToDomainLp Ω φ₁.toLp‖ = 1` satisfying the weak
eigenvalue equation on `H̃^s(Ω)` and the sharp Poincaré lower bound
`lam₁ * ‖restrictToDomainLp Ω u.toLp‖ ^ 2 ≤ u.fracSeminormSq`. -/
theorem exists_first_dirichlet_eigenpair [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ (φ₁ : RealFracSobolev E s) (lam₁ : ℝ),
      0 < lam₁ ∧ φ₁ ∈ tildeSubmodule E s Ω ∧ ‖restrictToDomainLp Ω φ₁.toLp‖ = 1 ∧
      (∀ v ∈ tildeSubmodule E s Ω,
        φ₁.fracDirichletForm v =
          lam₁ * ⟪restrictToDomainLp Ω φ₁.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ) ∧
      (∀ u ∈ tildeSubmodule E s Ω,
        lam₁ * ‖restrictToDomainLp Ω u.toLp‖ ^ 2 ≤ u.fracSeminormSq) := by
  let subL : tildeSubmodule E s Ω →L[ℝ] RealFracSobolev E s := (tildeSubmodule E s Ω).subtypeL
  let B : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ subL).comp ((fracDirichletFormCLM E s).comp subL)
  have hB_apply : ∀ u v : tildeSubmodule E s Ω, B u v = u.1.fracDirichletForm v.1 := fun u v ↦
    fracDirichletFormCLM_apply u.1 v.1
  have hB_symm : ∀ u v : tildeSubmodule E s Ω, B u v = B v u := fun u v ↦ by
    rw [hB_apply, hB_apply]; exact fracDirichletForm_symm u.1 v.1
  have hB_coerc : IsCoercive B := by
    obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hs₀ hs₁ hΩ_bdd
    refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun u ↦ ?_⟩
    rw [hB_apply, ← fracSeminormSq_def, show ‖u‖ = ‖u.1‖ from rfl, mul_assoc, ← sq]
    exact (inv_mul_le_iff₀ hC_pos).mpr (hC u.1 u.2)
  let J : tildeSubmodule E s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (restrictToDomainLp Ω).comp ((toLpCLM (E := E) (s := s)).comp subL)
  have hJ_apply : ∀ u : tildeSubmodule E s Ω, J u = restrictToDomainLp Ω u.1.toLp := fun u ↦ by
    simp only [J, subL, ContinuousLinearMap.comp_apply, toLpCLM_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype]
  have hJ_ne : J ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    let b : ContDiffBump x₀ :=
      { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
    have hsupp : tsupport (b : E → ℝ) ⊆ Ω :=
      b.tsupport_eq.trans_subset ((closedBall_subset_ball (by dsimp [b]; linarith)).trans hball)
    let u₀ : tildeSubmodule E s Ω := ⟨ofCompactSupport b.contDiff b.hasCompactSupport,
      ofCompactSupport_mem_tildeSubmodule b.contDiff b.hasCompactSupport hsupp⟩
    intro hJ0
    have hJu0 : J u₀ = 0 := by rw [hJ0]; rfl
    have hnull_res : ∀ᵐ x ∂(volume.restrict Ω), x ∉ ball x₀ (r / 4) := by
      filter_upwards [coeFn_restrictToDomainLp Ω u₀.1.toLp,
        ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) b.contDiff b.hasCompactSupport),
        Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hres hbx hz hx_in
      have hb1 := b.one_of_mem_closedBall (ball_subset_closedBall hx_in)
      have hu0_val : restrictToDomainLp Ω u₀.1.toLp x = 0 := by
        rw [← hJ_apply u₀, hJu0, hz, Pi.zero_apply]
      linarith
    have hmeas0 : (volume.restrict Ω) (ball x₀ (r / 4)) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull_res
    rw [Measure.restrict_apply isOpen_ball.measurableSet,
      inter_eq_self_of_subset_left ((ball_subset_ball (by linarith)).trans hball)] at hmeas0
    exact (measure_ball_pos volume x₀ (by positivity)).ne' hmeas0
  obtain ⟨u₀, hu₀_ne, hu₀_eq⟩ :=
    hB_coerc.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner
      (isCompactOperator_tildeToDomainLp hs₀ hΩ_open hΩ_bdd) hB_symm hJ_ne
  set S := hB_coerc.formSolutionOperator J
  set lam₁ : ℝ := ‖S‖⁻¹
  have hlam₁_pos : 0 < lam₁ := hB_coerc.pos_of_forall_apply_eq_smul_inner J hu₀_ne hu₀_eq
  have hS_pos : 0 < ‖S‖ := inv_pos.mp hlam₁_pos
  have hJu₀_pos : 0 < ‖J u₀‖ :=
    norm_pos_iff.mpr (hB_coerc.apply_ne_zero_of_forall_apply_eq_smul_inner J hu₀_ne hu₀_eq)
  let φ₁ : RealFracSobolev E s := ‖J u₀‖⁻¹ • u₀.1
  have hφ₁_res : restrictToDomainLp Ω φ₁.toLp = ‖J u₀‖⁻¹ • J u₀ := by
    dsimp only [φ₁]; rw [toLp_smul, map_smul, hJ_apply]
  have hφ₁_norm : ‖restrictToDomainLp Ω φ₁.toLp‖ = 1 := by
    rw [hφ₁_res, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJu₀_pos.le)]
    exact inv_mul_cancel₀ hJu₀_pos.ne'
  refine ⟨φ₁, lam₁, hlam₁_pos, (tildeSubmodule E s Ω).smul_mem _ u₀.2, hφ₁_norm,
    fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · have hev : u₀.1.fracDirichletForm v = lam₁ * ⟪J u₀, restrictToDomainLp Ω v.toLp⟫_ℝ := by
      have h := hu₀_eq ⟨v, hv⟩
      change B u₀ ⟨v, hv⟩ = lam₁ * ⟪J u₀, J ⟨v, hv⟩⟫_ℝ at h
      rwa [hB_apply, hJ_apply ⟨v, hv⟩] at h
    rw [hφ₁_res, real_inner_smul_left, fracDirichletForm_smul_left, hev]; ring
  · let w : tildeSubmodule E s Ω := ⟨u, hu⟩
    let a : tildeSubmodule E s Ω := hB_coerc.formSolutionMap J (J w)
    have hBaw : B a w = ‖J w‖ ^ 2 := by
      rw [IsCoercive.apply_formSolutionMap, real_inner_self_eq_norm_sq]
    have hBaa : B a a ≤ ‖S‖ * ‖J w‖ ^ 2 := by
      have h1 : B a a = ⟪J w, S (J w)⟫_ℝ := by
        rw [IsCoercive.apply_formSolutionMap, IsCoercive.formSolutionOperator_apply]
      rw [h1]
      calc ⟪J w, S (J w)⟫_ℝ ≤ ‖J w‖ * ‖S (J w)‖ := real_inner_le_norm _ _
        _ ≤ ‖J w‖ * (‖S‖ * ‖J w‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
        _ = ‖S‖ * ‖J w‖ ^ 2 := by ring
    have hcs : (B a w) ^ 2 ≤ B a a * B w w := by
      obtain ⟨cB, hcB, hBc⟩ := hB_coerc
      rcases eq_or_ne w 0 with hw0 | hw_ne
      · rw [hw0]; simp
      · have hBww_pos : 0 < B w w :=
          lt_of_lt_of_le (mul_pos (mul_pos hcB (norm_pos_iff.mpr hw_ne)) (norm_pos_iff.mpr hw_ne))
            (hBc w)
        set t : ℝ := B a w / B w w
        have hnn : 0 ≤ B (a - t • w) (a - t • w) :=
          le_trans (mul_nonneg (mul_nonneg hcB.le (norm_nonneg _)) (norm_nonneg _)) (hBc _)
        have hexp : B (a - t • w) (a - t • w) = B a a - 2 * t * B a w + t ^ 2 * B w w := by
          simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hB_symm w a]; ring
        have hmul := mul_le_mul_of_nonneg_right (hexp ▸ hnn) hBww_pos.le
        have hident : (B a a - 2 * t * B a w + t ^ 2 * B w w) * B w w =
            B a a * B w w - (B a w) ^ 2 := by dsimp only [t]; field_simp [hBww_pos.ne']; ring
        linarith
    rcases eq_or_lt_of_le (norm_nonneg (J w)) with hJw0 | hJw_pos
    · rw [← hJ_apply w, ← hJw0, zero_pow two_ne_zero, mul_zero]; exact fracSeminormSq_nonneg u
    · have h4 : ‖J w‖ ^ 4 ≤ (‖S‖ * ‖J w‖ ^ 2) * u.fracSeminormSq := by
        calc ‖J w‖ ^ 4 = (B a w) ^ 2 := by rw [hBaw]; ring
          _ ≤ B a a * B w w := hcs
          _ ≤ (‖S‖ * ‖J w‖ ^ 2) * u.fracSeminormSq := by
              rw [show B w w = u.fracSeminormSq by rw [hB_apply, ← fracSeminormSq_def]]
              exact mul_le_mul_of_nonneg_right hBaa (fracSeminormSq_nonneg u)
      have hdiv : ‖J w‖ ^ 2 ≤ ‖S‖ * u.fracSeminormSq :=
        le_of_mul_le_mul_right (by linarith [show ‖J w‖ ^ 4 = ‖J w‖ ^ 2 * ‖J w‖ ^ 2 by ring])
          (sq_pos_of_pos hJw_pos)
      have hinv := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hS_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul, hJ_apply w] at hinv
      exact hinv

/-- **Singularity Witness at `η = 1`** (in standard Lean axioms): on smooth bounded disjoint
unit balls `Ω = ball 0 1` and `W = ball ((3 : ℝ) • e) 1` (`‖e‖ = 1`), for `0 < s < 1`, there
exist `M > 0`, a bounded perturbation `Ψ` with `‖Ψ‖ ≤ M` and trivial Dirichlet kernel, a unit
source `v` (`‖v‖ = 1`), and a weak solution `w ∈ H̃^s(Ω)` of `(-Δ)^s w + Ψ w = v` attaining
`η = ‖(-Δ)^s w‖_{H^{-s}(W)} = 1` (hence `Real.log η = 0`, where the unrescaled modulus
`|Real.log η| ^ (-σ)` is singular) while `0 < ‖v‖_{H^{-s}(Ω)}`. -/
theorem exists_eta_one_singularity_for_theorem_2_6 {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {e : E} (he : ‖e‖ = 1) :
    let Ω : Set E := Metric.ball (0 : E) 1
    let W : Set E := Metric.ball ((3 : ℝ) • e) 1
    IsSmoothOpenSet Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    IsOpen W ∧ W.Nonempty ∧ W ⊆ (closure Ω)ᶜ ∧
    ∃ (M : ℝ)
      (Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω))
      (v : Lp ℝ 2 (volume.restrict Ω))
      (w : RealFracSobolev E s),
      0 < M ∧ ‖Ψ‖ ≤ M ∧ ‖v‖ = 1 ∧ w ∈ tildeSubmodule E s Ω ∧
      (∀ u ∈ tildeSubmodule E s Ω,
        (∀ φ ∈ tildeSubmodule E s Ω,
          u.fracDirichletForm φ +
            ∫ x in Ω, (Ψ (restrictToDomainLp Ω u.toLp)) x * φ.toLp x ∂volume = 0) →
        u = 0) ∧
      (∀ φ ∈ tildeSubmodule E s Ω,
        w.fracDirichletForm φ +
          ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
            ∫ x in Ω, v x * φ.toLp x ∂volume) ∧
      ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ = 1 ∧
      Real.log ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ = 0 ∧
      0 < ‖domainLpToNegCLM E s Ω v‖ := by
  intro Ω W
  obtain ⟨hΩ_sm, hΩ_bdd, hΩ_ne, hW_open, hW_ne, hW_ext,
    w, Ψ, v, hw_mem, _, hv_norm, hΨ_ker, hw_eq, hη_one, hvDual_ne⟩ :=
    exists_perturbed_solution_eta_eq_one (E := E) hs₀ hs₁ he
  have hη_eq : ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ = 1 := by
    rw [restrictNegCLM_apply]; exact hη_one
  have hvDual_ne' : domainLpToNegCLM E s Ω v ≠ 0 := by
    rw [domainLpToNegCLM_apply]; exact hvDual_ne
  exact ⟨hΩ_sm, hΩ_bdd, hΩ_ne, hW_open, hW_ne, hW_ext, max 1 ‖Ψ‖, Ψ, v, w,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), le_max_right _ _, hv_norm, hw_mem,
    hΨ_ker, hw_eq, hη_eq, by rw [hη_eq, Real.log_one], norm_pos_iff.mpr hvDual_ne'⟩

/-- **Counterexample for Uniform Well-Posedness and `η > 1`** (in standard Lean axioms): on
smooth bounded disjoint unit balls `Ω = ball 0 1` and `W = ball ((3 : ℝ) • e) 1` (`‖e‖ = 1`) for
`0 < s < 1`, taking `M = lam₁` (first Dirichlet eigenvalue of `(-Δ)^s` on `Ω`) and `v = φ₁|_Ω`
(`‖v‖ = 1`), the family `Ψ_ε = -(lam₁ - ε) I` (`0 < ε < lam₁`) has `‖Ψ_ε‖ ≤ M`, trivial Dirichlet
kernel, and solutions `w_ε = ε⁻¹ • φ₁` with both `‖w_ε‖ → ∞` and `η_ε = ε⁻¹ η₁ → ∞` as `ε → 0⁺`,
refuting uniform well-posedness bounds and any `η`-unrestricted logarithmic estimate even for
`η > 1`. -/
theorem not_uniform_wellPosedness_in_appendix {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {e : E} (he : ‖e‖ = 1) :
    let Ω : Set E := Metric.ball (0 : E) 1
    let W : Set E := Metric.ball ((3 : ℝ) • e) 1
    IsSmoothOpenSet Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    IsOpen W ∧ W.Nonempty ∧ W ⊆ (closure Ω)ᶜ ∧
    ∃ (M : ℝ) (v : Lp ℝ 2 (volume.restrict Ω)),
      0 < M ∧ ‖v‖ = 1 ∧
      (∀ C_wp : ℝ,
        ∃ (Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω))
          (w : RealFracSobolev E s),
          ‖Ψ‖ ≤ M ∧
          (∀ u ∈ tildeSubmodule E s Ω,
            (∀ φ ∈ tildeSubmodule E s Ω,
              u.fracDirichletForm φ +
                ∫ x in Ω, (Ψ (restrictToDomainLp Ω u.toLp)) x * φ.toLp x ∂volume = 0) →
            u = 0) ∧
          w ∈ tildeSubmodule E s Ω ∧
          (∀ φ ∈ tildeSubmodule E s Ω,
            w.fracDirichletForm φ +
              ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
                ∫ x in Ω, v x * φ.toLp x ∂volume) ∧
          C_wp < ‖w‖) ∧
      (∀ c σ : ℝ, 0 < σ →
        ∃ (Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω))
          (w : RealFracSobolev E s),
          ‖Ψ‖ ≤ M ∧
          (∀ u ∈ tildeSubmodule E s Ω,
            (∀ φ ∈ tildeSubmodule E s Ω,
              u.fracDirichletForm φ +
                ∫ x in Ω, (Ψ (restrictToDomainLp Ω u.toLp)) x * φ.toLp x ∂volume = 0) →
            u = 0) ∧
          w ∈ tildeSubmodule E s Ω ∧
          (∀ φ ∈ tildeSubmodule E s Ω,
            w.fracDirichletForm φ +
              ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
                ∫ x in Ω, v x * φ.toLp x ∂volume) ∧
          1 < ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖ ∧
          c * |Real.log ‖restrictNegCLM E s W (fracDirichletFormCLM E s w)‖| ^ (-σ) <
            ‖domainLpToNegCLM E s Ω v‖) := by
  have : Nontrivial E := ⟨⟨e, 0, fun h ↦ by simp [h] at he⟩⟩
  intro Ω W
  have hΩ_sm : IsSmoothOpenSet Ω := isSmoothOpenSet_ball 0 zero_lt_one
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hW_ne : W.Nonempty := ⟨(3 : ℝ) • e, Metric.mem_ball_self zero_lt_one⟩
  have hW_ext : W ⊆ (closure Ω)ᶜ := fun y hy hy_cl ↦ by
    have hy1 : dist y ((3 : ℝ) • e) < 1 := hy
    have hy0 : dist y 0 ≤ 1 := Metric.closure_ball_subset_closedBall hy_cl
    have h3 : dist ((3 : ℝ) • e) (0 : E) = 3 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), he, mul_one]
    linarith [dist_triangle ((3 : ℝ) • e) y 0, dist_comm ((3 : ℝ) • e) y]
  obtain ⟨φ₁, lam₁, hlam₁_pos, hφ₁_mem, hφ₁_norm, hφ₁_eq, hvariational⟩ :=
    exists_first_dirichlet_eigenpair (E := E) hs₀ hs₁ hΩ_sm.isOpen hΩ_bdd hΩ_ne
  set v : Lp ℝ 2 (volume.restrict Ω) := restrictToDomainLp Ω φ₁.toLp
  have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := by dsimp only [v]; rw [h0, toLp_zero, map_zero]
    rw [hv0, norm_zero] at hφ₁_norm; norm_num at hφ₁_norm
  have hφ₁_norm_ge_one : 1 ≤ ‖φ₁‖ :=
    hφ₁_norm ▸ (norm_restrictToDomainLp_le Ω φ₁.toLp).trans (norm_toLp_le φ₁)
  set η₁ : ℝ := ‖restrictNegCLM E s W (fracDirichletFormCLM E s φ₁)‖
  have hη₁_pos : 0 < η₁ := by
    dsimp only [η₁]; rw [restrictNegCLM_apply]
    exact fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ hW_open hW_ne hW_ext hφ₁_mem hφ₁_ne
  have hvDual_pos : 0 < ‖domainLpToNegCLM E s Ω v‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hv0 := domainLpToNegCLM_injective (s := s) hΩ_sm.isOpen (h0.trans (map_zero _).symm)
    rw [hv0, norm_zero] at hφ₁_norm; norm_num at hφ₁_norm
  obtain ⟨C_P, _, hP⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule (E := E) hs₀ hs₁ hΩ_bdd
  let Ψf : ℝ → (Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) := fun ε ↦
    -(lam₁ - ε) • ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict Ω))
  let wf : ℝ → RealFracSobolev E s := fun ε ↦ ε⁻¹ • φ₁
  have hΨ_norm : ∀ {ε : ℝ}, 0 < ε → ε < lam₁ → ‖Ψf ε‖ ≤ lam₁ := fun {ε} hε₀ hε_lt ↦
    (norm_smul_le _ _).trans <| by
      rw [norm_neg, Real.norm_of_nonneg (by linarith)]
      linarith [mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Lp ℝ 2 (volume.restrict Ω)))
        (by linarith : 0 ≤ lam₁ - ε)]
  have hΨ_ker : ∀ {ε : ℝ}, 0 < ε → ε < lam₁ → ∀ u ∈ tildeSubmodule E s Ω,
      (∀ φ ∈ tildeSubmodule E s Ω, u.fracDirichletForm φ +
        ∫ x in Ω, (Ψf ε (restrictToDomainLp Ω u.toLp)) x * φ.toLp x ∂volume = 0) →
      u = 0 := fun {ε} hε₀ hε_lt u hu htest ↦ by
    have huu := htest u hu
    have hint : ∫ x in Ω, (Ψf ε (restrictToDomainLp Ω u.toLp)) x * u.toLp x ∂volume =
        -(lam₁ - ε) * ‖restrictToDomainLp Ω u.toLp‖ ^ 2 := by
      rw [← inner_restrictToDomainLp_eq]
      change ⟪-(lam₁ - ε) • restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω u.toLp⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [← fracSeminormSq_def, hint] at huu
    have hsem_zero : u.fracSeminormSq = 0 := by nlinarith [hvariational u hu]
    have hu_sq := hP u hu; rw [hsem_zero, mul_zero] at hu_sq
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  have hw_eq : ∀ {ε : ℝ}, 0 < ε → ∀ φ ∈ tildeSubmodule E s Ω,
      (wf ε).fracDirichletForm φ +
        ∫ x in Ω, (Ψf ε (restrictToDomainLp Ω (wf ε).toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume := fun {ε} hε₀ φ hφ ↦ by
    have h1 : (wf ε).fracDirichletForm φ = ε⁻¹ * (lam₁ * ⟪v, restrictToDomainLp Ω φ.toLp⟫_ℝ) := by
      rw [fracDirichletForm_smul_left, hφ₁_eq φ hφ]
    have h2 : ∫ x in Ω, (Ψf ε (restrictToDomainLp Ω (wf ε).toLp)) x * φ.toLp x ∂volume =
        -(lam₁ - ε) * (ε⁻¹ * ⟪v, restrictToDomainLp Ω φ.toLp⟫_ℝ) := by
      rw [← inner_restrictToDomainLp_eq, show restrictToDomainLp Ω (wf ε).toLp = ε⁻¹ • v by
        dsimp only [wf, v]; rw [toLp_smul, map_smul]]
      change ⟪-(lam₁ - ε) • (ε⁻¹ • v), restrictToDomainLp Ω φ.toLp⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_left]
    rw [h1, h2, ← inner_restrictToDomainLp_eq]
    have hcoeff : ε⁻¹ * lam₁ + -(lam₁ - ε) * ε⁻¹ = 1 := by field_simp [hε₀.ne']; ring
    linarith [show ε⁻¹ * (lam₁ * ⟪v, restrictToDomainLp Ω φ.toLp⟫_ℝ) +
      -(lam₁ - ε) * (ε⁻¹ * ⟪v, restrictToDomainLp Ω φ.toLp⟫_ℝ) =
      (ε⁻¹ * lam₁ + -(lam₁ - ε) * ε⁻¹) * ⟪v, restrictToDomainLp Ω φ.toLp⟫_ℝ by ring,
      show (ε⁻¹ * lam₁ + -(lam₁ - ε) * ε⁻¹) * ⟪v, restrictToDomainLp Ω φ.toLp⟫_ℝ =
      ⟪v, restrictToDomainLp Ω φ.toLp⟫_ℝ by rw [hcoeff, one_mul]]
  have hη_eq : ∀ {ε : ℝ}, 0 < ε →
      ‖restrictNegCLM E s W (fracDirichletFormCLM E s (wf ε))‖ = ε⁻¹ * η₁ := fun {ε} hε₀ ↦ by
    have hsmul : restrictNegCLM E s W (fracDirichletFormCLM E s (wf ε)) =
        ε⁻¹ • restrictNegCLM E s W (fracDirichletFormCLM E s φ₁) := by
      dsimp only [wf]; rw [map_smul, map_smul]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε₀.le)]
  refine ⟨hΩ_sm, hΩ_bdd, hΩ_ne, hW_open, hW_ne, hW_ext, lam₁, v, hlam₁_pos, hφ₁_norm, ?_, ?_⟩
  · intro C_wp
    set M₀ : ℝ := max 1 (C_wp + 1)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set ε : ℝ := min (lam₁ / 2) M₀⁻¹
    have hε₀ : 0 < ε := lt_min (by positivity) (inv_pos.mpr hM₀_pos)
    have hε_lt : ε < lam₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨Ψf ε, wf ε, hΨ_norm hε₀ hε_lt, hΨ_ker hε₀ hε_lt,
      (tildeSubmodule E s Ω).smul_mem _ hφ₁_mem, hw_eq hε₀, ?_⟩
    have hinv_ge : M₀ ≤ ε⁻¹ := (le_inv_comm₀ hM₀_pos hε₀).mpr (min_le_right _ _)
    have hge : M₀ ≤ ‖wf ε‖ := by
      dsimp only [wf]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε₀.le)]
      nlinarith
    linarith [le_max_right (1 : ℝ) (C_wp + 1)]
  · intro c σ hσ
    set δ₀ : ℝ := ‖domainLpToNegCLM E s Ω v‖
    set c' : ℝ := max 1 c
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set L : ℝ := max 1 ((2 * c' / δ₀) ^ (1 / σ))
    have hL_ge_one : 1 ≤ L := le_max_left _ _
    set ε : ℝ := min (lam₁ / 2) (η₁ * Real.exp (-(L + 1)))
    have hε₀ : 0 < ε := lt_min (by positivity) (mul_pos hη₁_pos (Real.exp_pos _))
    have hε_lt : ε < lam₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hexp_le : Real.exp (L + 1) ≤ ε⁻¹ * η₁ := by
      have h2 : ε * Real.exp (L + 1) ≤ η₁ := by
        have h := mul_le_mul_of_nonneg_right (min_le_right (lam₁ / 2) (η₁ * Real.exp (-(L + 1))))
          (Real.exp_pos (L + 1)).le
        rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε₀.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul] at h3
    refine ⟨Ψf ε, wf ε, hΨ_norm hε₀ hε_lt, hΨ_ker hε₀ hε_lt,
      (tildeSubmodule E s Ω).smul_mem _ hφ₁_mem, hw_eq hε₀,
      by rw [hη_eq hε₀]; exact lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith)) hexp_le, ?_⟩
    rw [hη_eq hε₀]
    have hlog_ge : L + 1 ≤ Real.log (ε⁻¹ * η₁) :=
      (Real.log_exp (L + 1)).symm ▸ Real.log_le_log (Real.exp_pos _) hexp_le
    have habs_ge : (2 * c' / δ₀) ^ (1 / σ) ≤ |Real.log (ε⁻¹ * η₁)| := by
      rw [abs_of_pos (by linarith)]; exact (le_max_right 1 _).trans (by linarith)
    have hrpow_le : |Real.log (ε⁻¹ * η₁)| ^ (-σ) ≤ δ₀ / (2 * c') :=
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos (by positivity) hvDual_pos) _)
        habs_ge (neg_nonpos.mpr hσ.le)).trans_eq <| by
        rw [← Real.rpow_mul (div_nonneg (by positivity) hvDual_pos.le),
          show (1 / σ) * (-σ) = -1 by field_simp [hσ.ne'], Real.rpow_neg_one, inv_div]
    calc c * |Real.log (ε⁻¹ * η₁)| ^ (-σ)
        ≤ c' * (δ₀ / (2 * c')) :=
          (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Real.rpow_nonneg (abs_nonneg _) _)).trans
            (mul_le_mul_of_nonneg_left hrpow_le hc'_pos.le)
      _ = δ₀ / 2 := by field_simp [hc'_pos.ne']
      _ < δ₀ := by linarith

end Erratum1Counterexamples

end Papers.arxiv_2110_11063
