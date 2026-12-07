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

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2110_11063.Quasilocal

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich

/-!
# Well-Posedness, Poisson Operators, DN Maps, and Alessandrini Identity

This module formalizes Section 3 (boundedness and coercivity of the perturbed bilinear form
`B_Ψ`, Fredholm well-posedness and discreteness of the Dirichlet spectrum, automatic adjoint
well-posedness, the Poisson operator `P_Ψ`, and the Dirichlet-to-Neumann maps `Λ_Ψ`, `Λ_{Ψ*}`)
and the Alessandrini identity of Section 6 of Giovanni Covi, *Uniqueness for the Fractional
Calderón Problem with Quasilocal Perturbations* (`arXiv:2110.11063v1`), proved under standard Lean
axioms on canonical fractional Sobolev, domain `L²`, and exterior quotient trace spaces.

## Main declarations

* **Perturbed bilinear form and boundedness / coercivity**: `perturbationFormCLM`,
  `perturbationFormCLM_opAdjoint`, `norm_perturbationFormCLM_le`, `abs_perturbationFormCLM_le`,
  `inner_restrictToDomainLp_eq_inner_toLp`, `norm_restrictToDomainLp_eq_norm_toLp`,
  `exists_coercive_perturbationForm`.
* **Compact Rellich inclusion**: `tildeToDomainLpCLM`, `inner_tildeToDomainLpCLM_eq`,
  `norm_tildeToDomainLpCLM_apply_eq`, `tildeToDomainLpCLM_injective`,
  `isCompactOperator_tildeToDomainLpCLM`.
* **Dirichlet spectrum, Fredholm well-posedness, and adjoint equivalence**:
  `IsDirichletEigenvalue`, `dirichletSpectrum`, `ZeroNotDirichletEigenvalue`,
  `zeroNotDirichletEigenvalue_iff_not_mem_dirichletSpectrum`,
  `finite_dirichletSpectrum_inter_Iic`, `countable_dirichletSpectrum`,
  `exists_nondecreasing_tendsto_superset_dirichletSpectrum`,
  `wellposed_of_not_mem_dirichletSpectrum`, `wellposed_shifted`, `wellposed_sequence`,
  `dirichletSpectrum_opAdjoint_eq`, `zeroNotDirichletEigenvalue_opAdjoint_iff`,
  `ZeroNotDirichletEigenvalue.opAdjoint`, `zeroNotDirichletEigenvalue_of_norm_lt_poincare`,
  `exists_pos_zeroNotDirichletEigenvalue_of_norm_lt`, `zeroNotDirichletEigenvalue_zero`,
  `zeroNotDirichletEigenvalue_of_nonneg_diag`.
* **Homogeneous solver, Poisson operator, DN maps, and Alessandrini identity**: `homogSolOp`,
  `perturbationFormCLM_homogSolOp`, `eq_homogSolOp`, `existsUnique_homogSol`,
  `homogSolOp_opAdjoint_pairing`, `poissonOpSubSelfCLM`, `poissonOp`,
  `poissonOp_sub_mem_tildeSubmodule`, `perturbationFormCLM_poissonOp_eq_zero`,
  `eq_poissonOp_of_sub_mem`, `poissonOp_eq_of_sub_mem`, `poissonOp_of_mem_tildeSubmodule`,
  `exteriorTraceCLM_poissonOp`, `poissonOp_idem`, `dnMap`, `dnMap_apply_apply`,
  `dnMap_adjoint_eq`, `norm_dnMap_le`, `alessandrini_identity`.

## Source correspondence

* `MAIN.tex` (`arXiv:2110.11063v1`):
  * Section 3:
    * Bilinear form `B_Ψ` and Lemma 3.1: `perturbationFormCLM`,
      `norm_perturbationFormCLM_le`, `abs_perturbationFormCLM_le`.
    * Lemma 3.2: `exists_coercive_perturbationForm`.
    * Proposition 3.3: `IsDirichletEigenvalue`, `dirichletSpectrum`,
      `countable_dirichletSpectrum`, `exists_nondecreasing_tendsto_superset_dirichletSpectrum`,
      `wellposed_of_not_mem_dirichletSpectrum`, `wellposed_shifted`, `wellposed_sequence`.
    * Condition `(4)` and Remark 3.4:
      `ZeroNotDirichletEigenvalue`, `zeroNotDirichletEigenvalue_iff_not_mem_dirichletSpectrum`,
      `zeroNotDirichletEigenvalue_opAdjoint_iff`, `poissonOp`.
    * Proposition 3.5: `dnMap`, `dnMap_apply_apply`, `dnMap_adjoint_eq`.
  * Section 6:
    * Lemma 6.1: `alessandrini_identity`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_11063

open Filter FractionalSobolev MeasureTheory Metric PaperLib PaperLib.FractionalSobolev
  PaperLib.RealFracSobolev Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal Real SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Perturbed Bilinear Form `B_Ψ`, Boundedness, and Coercivity -/

section BilinearForm

/-- The perturbed fractional Dirichlet bilinear form
`B_Ψ(u, v) = ⟨(-Δ)^{s/2} u, (-Δ)^{s/2} v⟩ + ⟨Ψ u, v⟩` bundled as a continuous bilinear map
`RealFracSobolev E s →L[ℝ] RealFracSobolev E s →L[ℝ] ℝ`. -/
def perturbationFormCLM {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    RealFracSobolev E s →L[ℝ] RealFracSobolev E s →L[ℝ] ℝ :=
  fracDirichletFormCLM E s + Ψ

theorem perturbationFormCLM_def {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    perturbationFormCLM Ψ = fracDirichletFormCLM E s + Ψ := by rfl

@[simp, grind =]
theorem perturbationFormCLM_apply {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s)
    (u v : RealFracSobolev E s) :
    perturbationFormCLM Ψ u v = u.fracDirichletForm v + Ψ u v := by
  rw [perturbationFormCLM_def, add_apply, add_apply, fracDirichletFormCLM_apply]

@[simp]
theorem perturbationFormCLM_zero {s : ℝ} :
    perturbationFormCLM (0 : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) =
      fracDirichletFormCLM E s :=
  add_zero _

/-- Adjoint transposition identity `B_{Ψ*}(u, v) = B_Ψ(v, u)`. -/
theorem perturbationFormCLM_opAdjoint {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s)
    (u v : RealFracSobolev E s) :
    perturbationFormCLM (opAdjoint Ψ) u v = perturbationFormCLM Ψ v u := by
  simp [fracDirichletForm_symm]

/-- Operator-norm bound `‖B_Ψ‖ ≤ 1 + ‖Ψ‖` for any bounded perturbation
`Ψ : H^s(E) →L[ℝ] H^{-s}(E)`. -/
theorem norm_perturbationFormCLM_le {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    ‖perturbationFormCLM Ψ‖ ≤ 1 + ‖Ψ‖ := by
  rw [perturbationFormCLM_def]
  linarith [norm_add_le (fracDirichletFormCLM E s) Ψ, norm_fracDirichletFormCLM_le (E := E) s]

/-- Pointwise continuity bound `|B_Ψ(u, v)| ≤ (1 + ‖Ψ‖) * ‖u‖ * ‖v‖` for all `u, v ∈ H^s(E)`. -/
theorem abs_perturbationFormCLM_le {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s)
    (u v : RealFracSobolev E s) :
    |perturbationFormCLM Ψ u v| ≤ (1 + ‖Ψ‖) * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((perturbationFormCLM Ψ u).le_opNorm v).trans <|
    mul_le_mul_of_nonneg_right
      (((perturbationFormCLM Ψ).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (norm_perturbationFormCLM_le Ψ) (norm_nonneg u)))
      (norm_nonneg v)

private theorem inner_restrictToDomainLp_eq_inner_of_mem_zeroOutside {s : ℝ} {Ω : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ zeroOutsideSubmodule E s Ω)
    (g : Lp ℝ 2 (volume : Measure E)) :
    ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω g⟫_ℝ = ⟪u.toLp, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (∫ x in Ω, inner ℝ (restrictToDomainLp Ω u.toLp x) (restrictToDomainLp Ω g x)) =
      ∫ x in Ω, inner ℝ (u.toLp x) (g x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictToDomainLp Ω u.toLp, coeFn_restrictToDomainLp Ω g] with x h1 h2
    rw [h1, h2]
  rw [hcongr]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [mem_zeroOutsideSubmodule_iff.mp hu] with x hx hnot
  simp [hx hnot]

/-- For `u ∈ tildeSubmodule E s Ω` and any `v : H^s(E)`, the `L²(Ω)` inner product agrees with the
global `L²(E)` inner product `⟪u.toLp, v.toLp⟫_ℝ`. -/
theorem inner_restrictToDomainLp_eq_inner_toLp {s : ℝ} {Ω : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω) (v : RealFracSobolev E s) :
    ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = ⟪u.toLp, v.toLp⟫_ℝ :=
  inner_restrictToDomainLp_eq_inner_of_mem_zeroOutside
    (tildeSubmodule_le_zeroOutsideSubmodule s Ω hu) v.toLp

/-- Symmetric form: for any `u : H^s(E)` and `v ∈ tildeSubmodule E s Ω`, the `L²(Ω)` inner product
agrees with the global `L²(E)` inner product `⟪u.toLp, v.toLp⟫_ℝ`. -/
private theorem inner_restrictToDomainLp_eq_inner_toLp_right {s : ℝ} {Ω : Set E}
    (u : RealFracSobolev E s) {v : RealFracSobolev E s} (hv : v ∈ tildeSubmodule E s Ω) :
    ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = ⟪u.toLp, v.toLp⟫_ℝ := by
  rw [real_inner_comm, inner_restrictToDomainLp_eq_inner_toLp hv u, real_inner_comm]

/-- For `v ∈ tildeSubmodule E s Ω`, the `L²(Ω)` norm equals the global `L²(E)` norm `‖v.toLp‖`. -/
theorem norm_restrictToDomainLp_eq_norm_toLp {s : ℝ} {Ω : Set E}
    {v : RealFracSobolev E s} (hv : v ∈ tildeSubmodule E s Ω) :
    ‖restrictToDomainLp Ω v.toLp‖ = ‖v.toLp‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact inner_restrictToDomainLp_eq_inner_toLp hv v

/-- **Gårding coercivity of `B_Ψ` on `H̃^s(Ω)`**: for `[Nontrivial E]`, `0 < s < 1`, bounded
`Ω : Set E`, and `Ψ ∈ B₀(H^s, H^{-s})`, there exist `c₀ > 0` and `c₁ > 0` such that
`c₀ * ‖v‖² - c₁ * ‖v.toLp‖² ≤ B_Ψ(v, v)` for all `v ∈ tildeSubmodule E s Ω`. -/
theorem exists_coercive_perturbationForm [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s) :
    ∃ c₀ > 0, ∃ c₁ > 0, ∀ v ∈ tildeSubmodule E s Ω,
      c₀ * ‖v‖ ^ 2 - c₁ * ‖v.toLp‖ ^ 2 ≤ perturbationFormCLM Ψ v v := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hs₀ hs₁ hΩ
  set cΩ : ℝ := C⁻¹
  have hcΩ_pos : 0 < cΩ := inv_pos.mpr hC_pos
  set ε : ℝ := cΩ / 2
  obtain ⟨Ψ₁, Ψ₂, rfl, hΨ₂⟩ := (mem_B0Submodule_iff.mp hΨ) ε (half_pos hcΩ_pos)
  set c₀ : ℝ := cΩ / 2
  set c₁ : ℝ := max 1 ‖Ψ₁‖
  refine ⟨c₀, half_pos hcΩ_pos, c₁, lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖Ψ₁‖), fun v hv ↦ ?_⟩
  have hpoinc : cΩ * ‖v‖ ^ 2 ≤ v.fracSeminormSq := (inv_mul_le_iff₀ hC_pos).mpr (hC v hv)
  have hterm1 : |⟪Ψ₁ v.toLp, v.toLp⟫_ℝ| ≤ c₁ * ‖v.toLp‖ ^ 2 := by
    calc |⟪Ψ₁ v.toLp, v.toLp⟫_ℝ|
        ≤ ‖Ψ₁ v.toLp‖ * ‖v.toLp‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Ψ₁‖ * ‖v.toLp‖) * ‖v.toLp‖ :=
          mul_le_mul_of_nonneg_right (Ψ₁.le_opNorm _) (norm_nonneg _)
      _ = ‖Ψ₁‖ * ‖v.toLp‖ ^ 2 := by ring
      _ ≤ c₁ * ‖v.toLp‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right 1 ‖Ψ₁‖) (sq_nonneg _)
  have hterm2 : |Ψ₂ v v| ≤ ε * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖Ψ₂ v v‖ ≤ ‖Ψ₂ v‖ * ‖v‖ := (Ψ₂ v).le_opNorm v
      _ ≤ (‖Ψ₂‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (Ψ₂.le_opNorm v) (norm_nonneg v)
      _ = ‖Ψ₂‖ * ‖v‖ ^ 2 := by ring
      _ ≤ ε * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hΨ₂.le (sq_nonneg _)
  have hpert : |(l2OpToHsNegCLM E s Ψ₁ + Ψ₂) v v| ≤ c₁ * ‖v.toLp‖ ^ 2 + ε * ‖v‖ ^ 2 := by
    calc |(l2OpToHsNegCLM E s Ψ₁ + Ψ₂) v v|
        = |⟪Ψ₁ v.toLp, v.toLp⟫_ℝ + Ψ₂ v v| := by
            simp only [add_apply, l2OpToHsNegCLM_apply_apply]
      _ ≤ |⟪Ψ₁ v.toLp, v.toLp⟫_ℝ| + |Ψ₂ v v| := abs_add_le _ _
      _ ≤ c₁ * ‖v.toLp‖ ^ 2 + ε * ‖v‖ ^ 2 := add_le_add hterm1 hterm2
  rw [perturbationFormCLM_apply, ← fracSeminormSq_def]
  have hneg := neg_abs_le ((l2OpToHsNegCLM E s Ψ₁ + Ψ₂) v v)
  dsimp only [c₀, ε] at hpert ⊢
  linarith

end BilinearForm

/-! ### Part 2: Compact Inclusion `H̃^s(Ω) →L[ℝ] L²(Ω)` -/

section CompactInclusion

variable (E) in
/-- Canonical continuous linear inclusion `tildeSubmodule E s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω)`
sending `v ∈ H̃^s(Ω)` to the `L²(Ω)` restriction of `v.toLp`. -/
def tildeToDomainLpCLM (s : ℝ) (Ω : Set E) :
    tildeSubmodule E s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (restrictToDomainLp Ω).comp ((toLpCLM (E := E) (s := s)).comp (tildeSubmodule E s Ω).subtypeL)

theorem tildeToDomainLpCLM_def (s : ℝ) (Ω : Set E) :
    tildeToDomainLpCLM E s Ω =
      (restrictToDomainLp Ω).comp
        ((toLpCLM (E := E) (s := s)).comp (tildeSubmodule E s Ω).subtypeL) := by rfl

@[simp, grind =]
theorem tildeToDomainLpCLM_apply {s : ℝ} {Ω : Set E} (v : tildeSubmodule E s Ω) :
    tildeToDomainLpCLM E s Ω v = restrictToDomainLp Ω v.1.toLp := by
  simp [tildeToDomainLpCLM_def]

/-- On `tildeSubmodule E s Ω`, `tildeToDomainLpCLM` preserves `L²` inner products. -/
theorem inner_tildeToDomainLpCLM_eq {s : ℝ} {Ω : Set E} (u v : tildeSubmodule E s Ω) :
    ⟪tildeToDomainLpCLM E s Ω u, tildeToDomainLpCLM E s Ω v⟫_ℝ = ⟪u.1.toLp, v.1.toLp⟫_ℝ := by
  rw [tildeToDomainLpCLM_apply, tildeToDomainLpCLM_apply]
  exact inner_restrictToDomainLp_eq_inner_toLp u.2 v.1

/-- On `tildeSubmodule E s Ω`, `tildeToDomainLpCLM` preserves `L²` norms. -/
theorem norm_tildeToDomainLpCLM_apply_eq {s : ℝ} {Ω : Set E} (v : tildeSubmodule E s Ω) :
    ‖tildeToDomainLpCLM E s Ω v‖ = ‖v.1.toLp‖ := by
  rw [tildeToDomainLpCLM_apply]
  exact norm_restrictToDomainLp_eq_norm_toLp v.2

/-- Operator-norm bound `‖tildeToDomainLpCLM E s Ω‖ ≤ 1`. -/
theorem norm_tildeToDomainLpCLM_le (s : ℝ) (Ω : Set E) :
    ‖tildeToDomainLpCLM E s Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, norm_tildeToDomainLpCLM_apply_eq]; exact norm_toLp_le v.1

/-- `tildeToDomainLpCLM E s Ω` is injective. -/
theorem tildeToDomainLpCLM_injective (s : ℝ) (Ω : Set E) :
    Function.Injective (tildeToDomainLpCLM E s Ω) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hnorm : ‖v.1.toLp‖ = 0 := by rw [← norm_tildeToDomainLpCLM_apply_eq, hv, norm_zero]
  exact Subtype.ext (toLp_injective ((norm_eq_zero.mp hnorm).trans toLp_zero.symm))

/-- **Rellich compactness on bounded domains**: for `0 < s` and bounded `Ω : Set E`, the inclusion
`tildeToDomainLpCLM E s Ω : H̃^s(Ω) →L[ℝ] L²(Ω)` is a compact operator. -/
theorem isCompactOperator_tildeToDomainLpCLM {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) :
    IsCompactOperator (tildeToDomainLpCLM E s Ω) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : E)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_cb : Ω ⊆ closedBall (0 : E) R :=
    hR₀.trans ((ball_subset_ball (le_max_left R₀ 1)).trans ball_subset_closedBall)
  let b : ContDiffBump (0 : E) :=
    { rIn := R, rOut := R + 1, rIn_pos := hR_pos, rIn_lt_rOut := by linarith }
  let φ : 𝓢(E, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let T₀ : H^{s}(E) →L[ℂ] H^{0}(E) :=
    BesselPotentialSpace.inclusion hs.le ∘L BesselPotentialSpace.smulLeftCLM s φ
  let toLp0 : H^{0}(E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv :
      H^{0}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E)).restrictScalars ℝ
  let Kℂ : tildeSubmodule E s Ω →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    toLp0 ∘L (T₀.restrictScalars ℝ) ∘L toBesselCLM ∘L (tildeSubmodule E s Ω).subtypeL
  let reLp : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    Complex.reCLM.compLpL 2 (volume : Measure E)
  let Kdom : tildeSubmodule E s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (restrictToDomainLp Ω).comp (reLp.comp Kℂ)
  have hKℂ : IsCompactOperator Kℂ :=
    ((BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM φ hs).comp_clm
      (toBesselCLM ∘L (tildeSubmodule E s Ω).subtypeL)).clm_comp toLp0
  have hKdom : IsCompactOperator Kdom :=
    hKℂ.clm_comp ((restrictToDomainLp Ω).comp reLp)
  have hKℂ_ae : ∀ w : tildeSubmodule E s Ω,
      (Kℂ w : E → ℂ) =ᵐ[volume] fun x ↦ φ x * (w.1.toLp x : ℂ) := fun w ↦ by
    have hloc : LocallyIntegrable (fun x : E ↦ φ x * (w.1.toLp x : ℂ)) volume :=
      ((Complex.ofRealCLM.comp_memLp' (Lp.memLp w.1.toLp)).locallyIntegrable
        one_le_two).continuous_mul φ.continuous
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (Kℂ w) hloc fun ψ ↦ ?_
    have hK_dist : ((Kℂ w : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ)
          (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.1.toLp)) := by
      have h1 := (BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (Kℂ w)).symm
      have hKℂ_eq : Kℂ w = BesselPotentialSpace.toLpₗᵢ E ℂ 0 2 (T₀ w.1.toBessel) := by
        simp [Kℂ, toLp0, toBesselCLM_apply]
      have h2 : (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (Kℂ w) = T₀ w.1.toBessel := by
        rw [hKℂ_eq, (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm_apply_apply]
      rw [h1, h2]; simp [T₀, BesselPotentialSpace.toDistr_smulLeftCLM]
    rw [hK_dist, Lp.smulLeftCLM_toTemperedDistribution_apply φ.hasTemperateGrowth]
    exact integral_congr_ae ((Complex.ofRealCLM.coeFn_compLp w.1.toLp).mono fun x hx ↦ by simp [hx])
  have heq : tildeToDomainLpCLM E s Ω = Kdom := by
    ext1 w
    have hre : reLp (Kℂ w) = w.1.toLp := by
      refine Lp.ext ?_
      filter_upwards [Complex.reCLM.coeFn_compLp (Kℂ w), hKℂ_ae w,
        mem_zeroOutsideSubmodule_iff.mp (tildeSubmodule_le_zeroOutsideSubmodule s Ω w.2)] with
        x h1 h2 h3
      change (Complex.reCLM.compLp (Kℂ w)) x = w.1.toLp x
      rw [h1, h2, Complex.reCLM_apply]
      change ((b x : ℂ) * (w.1.toLp x : ℂ)).re = w.1.toLp x
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      by_cases hxΩ : x ∈ Ω
      · rw [b.one_of_mem_closedBall (hΩ_cb hxΩ), one_mul]
      · rw [h3 hxΩ, mul_zero]
    rw [tildeToDomainLpCLM_apply]
    change restrictToDomainLp Ω w.1.toLp = restrictToDomainLp Ω (reLp (Kℂ w))
    rw [hre]
  simpa only [heq] using hKdom

end CompactInclusion

/-! ### Part 3: Dirichlet Spectrum, Fredholm Well-Posedness, and Adjoint Equivalence -/

section FredholmAndSpectrum

/-- A real number `lam` is a Dirichlet eigenvalue of `(-Δ)^s + Ψ` on `Ω` if there exists a nonzero
`u ∈ H̃^s(Ω)` such that `B_Ψ(u, v) = lam * ⟨u, v⟩_{L²(Ω)}` for all `v ∈ H̃^s(Ω)`. -/
def IsDirichletEigenvalue {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) : Prop :=
  ∃ u ∈ tildeSubmodule E s Ω, u ≠ 0 ∧ ∀ v ∈ tildeSubmodule E s Ω,
    perturbationFormCLM Ψ u v =
      lam * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ

theorem isDirichletEigenvalue_def {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) :
    IsDirichletEigenvalue Ω Ψ lam =
      (∃ u ∈ tildeSubmodule E s Ω, u ≠ 0 ∧ ∀ v ∈ tildeSubmodule E s Ω,
        perturbationFormCLM Ψ u v =
          lam * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ) := by rfl

@[simp, grind =]
theorem isDirichletEigenvalue_iff {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) :
    IsDirichletEigenvalue Ω Ψ lam ↔
      ∃ u ∈ tildeSubmodule E s Ω, u ≠ 0 ∧ ∀ v ∈ tildeSubmodule E s Ω,
        perturbationFormCLM Ψ u v =
          lam * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ := Iff.rfl

/-- The set of real Dirichlet eigenvalues of `(-Δ)^s + Ψ` on `Ω`. -/
def dirichletSpectrum {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) : Set ℝ :=
  {lam : ℝ | IsDirichletEigenvalue Ω Ψ lam}

theorem dirichletSpectrum_def {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    dirichletSpectrum Ω Ψ = {lam : ℝ | IsDirichletEigenvalue Ω Ψ lam} := by rfl

@[simp, grind =]
theorem mem_dirichletSpectrum_iff {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) :
    lam ∈ dirichletSpectrum Ω Ψ ↔ IsDirichletEigenvalue Ω Ψ lam := Iff.rfl

/-- Non-resonance condition at `0`: every `u ∈ H̃^s(Ω)` solving `B_Ψ(u, v) = 0` for all
`v ∈ H̃^s(Ω)` vanishes identically. -/
def ZeroNotDirichletEigenvalue {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) : Prop :=
  ∀ u ∈ tildeSubmodule E s Ω,
    (∀ v ∈ tildeSubmodule E s Ω, perturbationFormCLM Ψ u v = 0) → u = 0

theorem zeroNotDirichletEigenvalue_def {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    ZeroNotDirichletEigenvalue Ω Ψ =
      (∀ u ∈ tildeSubmodule E s Ω,
        (∀ v ∈ tildeSubmodule E s Ω, perturbationFormCLM Ψ u v = 0) → u = 0) := by rfl

@[simp, grind =]
theorem zeroNotDirichletEigenvalue_iff {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    ZeroNotDirichletEigenvalue Ω Ψ ↔
      ∀ u ∈ tildeSubmodule E s Ω,
        (∀ v ∈ tildeSubmodule E s Ω, perturbationFormCLM Ψ u v = 0) → u = 0 := Iff.rfl

/-- `ZeroNotDirichletEigenvalue Ω Ψ` holds if and only if `0 ∉ dirichletSpectrum Ω Ψ`. -/
theorem zeroNotDirichletEigenvalue_iff_not_mem_dirichletSpectrum {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    ZeroNotDirichletEigenvalue Ω Ψ ↔ (0 : ℝ) ∉ dirichletSpectrum Ω Ψ := by
  rw [zeroNotDirichletEigenvalue_iff, mem_dirichletSpectrum_iff, isDirichletEigenvalue_iff]
  push Not
  simp only [zero_mul]
  exact ⟨fun h u hu hne ↦ by by_contra h0; push Not at h0; exact hne (h u hu h0),
    fun h u hu h0 ↦ by by_contra hne; obtain ⟨v, hv, hne0⟩ := h u hu hne; exact hne0 (h0 v hv)⟩

/-! #### Riesz-Represented Operators on `tildeSubmodule E s Ω` -/

private def baseOp {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω :=
  (InnerProductSpace.toDual ℝ
      (tildeSubmodule E s Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (hsNegOpToDomainCLM E s Ω (perturbationFormCLM Ψ))

private theorem inner_baseOp {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (u v : tildeSubmodule E s Ω) :
    ⟪baseOp Ω Ψ u, v⟫_ℝ = perturbationFormCLM Ψ u.1 v.1 := by
  change ⟪(InnerProductSpace.toDual ℝ (tildeSubmodule E s Ω)).symm
      (hsNegOpToDomainCLM E s Ω (perturbationFormCLM Ψ) u), v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, hsNegOpToDomainCLM_apply_apply]

private def l2GramOp {s : ℝ} (Ω : Set E) :
    tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω :=
  (tildeToDomainLpCLM E s Ω).adjoint.comp (tildeToDomainLpCLM E s Ω)

private theorem inner_l2GramOp {s : ℝ} (Ω : Set E) (u v : tildeSubmodule E s Ω) :
    ⟪l2GramOp Ω u, v⟫_ℝ = ⟪restrictToDomainLp Ω u.1.toLp, restrictToDomainLp Ω v.1.toLp⟫_ℝ := by
  change ⟪(tildeToDomainLpCLM E s Ω).adjoint (tildeToDomainLpCLM E s Ω u), v⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left, tildeToDomainLpCLM_apply, tildeToDomainLpCLM_apply]

private theorem isCompactOperator_l2GramOp {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) : IsCompactOperator (l2GramOp (E := E) (s := s) Ω) :=
  (isCompactOperator_tildeToDomainLpCLM hs hΩ).clm_comp (tildeToDomainLpCLM E s Ω).adjoint

private def shiftedOp {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) :
    tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω :=
  baseOp Ω Ψ - lam • l2GramOp Ω

private theorem shiftedOp_zero {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    shiftedOp Ω Ψ 0 = baseOp Ω Ψ := by
  simp [shiftedOp]

private theorem inner_shiftedOp {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) (u v : tildeSubmodule E s Ω) :
    ⟪shiftedOp Ω Ψ lam u, v⟫_ℝ =
      perturbationFormCLM Ψ u.1 v.1 -
        lam * ⟪restrictToDomainLp Ω u.1.toLp, restrictToDomainLp Ω v.1.toLp⟫_ℝ := by
  simp only [shiftedOp, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left,
    inner_baseOp, inner_l2GramOp]

private theorem adjoint_shiftedOp {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) :
    (shiftedOp Ω Ψ lam).adjoint = shiftedOp Ω (opAdjoint Ψ) lam := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (shiftedOp Ω (opAdjoint Ψ) lam)
    (shiftedOp Ω Ψ lam)).mpr fun u v ↦ ?_).symm
  rw [inner_shiftedOp, real_inner_comm (shiftedOp Ω Ψ lam v) u, inner_shiftedOp,
    perturbationFormCLM_opAdjoint, real_inner_comm (restrictToDomainLp Ω v.1.toLp)]

private theorem shiftedOp_eq_zero_iff {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) (u : tildeSubmodule E s Ω) :
    shiftedOp Ω Ψ lam u = 0 ↔
      ∀ v ∈ tildeSubmodule E s Ω,
        perturbationFormCLM Ψ u.1 v =
          lam * ⟪restrictToDomainLp Ω u.1.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
  · have hi := inner_shiftedOp Ω Ψ lam u ⟨v, hv⟩
    rw [h, inner_zero_left] at hi; linarith
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_zero_left, inner_shiftedOp, h v.1 v.2, sub_self]

private theorem mem_dirichletSpectrum_iff_not_injective_shiftedOp {s : ℝ} (Ω : Set E)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (lam : ℝ) :
    lam ∈ dirichletSpectrum Ω Ψ ↔ ¬ Function.Injective (shiftedOp Ω Ψ lam) := by
  rw [injective_iff_map_eq_zero, mem_dirichletSpectrum_iff, isDirichletEigenvalue_iff]
  push Not
  refine ⟨fun ⟨u, hu, hne, heq⟩ ↦ ⟨⟨u, hu⟩, (shiftedOp_eq_zero_iff Ω Ψ lam ⟨u, hu⟩).mpr heq,
      fun h0 ↦ hne (congrArg Subtype.val h0)⟩,
    fun ⟨u, h0, hne⟩ ↦ ⟨u.1, u.2, fun h1 ↦ hne (Subtype.ext h1),
      (shiftedOp_eq_zero_iff Ω Ψ lam u).mp h0⟩⟩

private theorem exists_equiv_shiftedOp_neg {s : ℝ} {Ω : Set E}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ v ∈ tildeSubmodule E s Ω,
      c₀ * ‖v‖ ^ 2 - c₁ * ‖v.toLp‖ ^ 2 ≤ perturbationFormCLM Ψ v v) :
    ∃ S : tildeSubmodule E s Ω ≃L[ℝ] tildeSubmodule E s Ω,
      (S : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) = shiftedOp Ω Ψ (-c₁) := by
  let B : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ
      (tildeSubmodule E s Ω)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (shiftedOp Ω Ψ (-c₁))
  have hB_apply : ∀ u v : tildeSubmodule E s Ω, B u v = ⟪shiftedOp Ω Ψ (-c₁) u, v⟫_ℝ :=
    fun _ _ ↦ rfl
  have hB_coerc : IsCoercive B := by
    refine ⟨c₀, hc₀, fun v ↦ ?_⟩
    have hv_norm : ‖v‖ = ‖v.1‖ := rfl
    rw [hB_apply, inner_shiftedOp, neg_mul, sub_neg_eq_add, real_inner_self_eq_norm_sq,
      norm_restrictToDomainLp_eq_norm_toLp v.2, hv_norm, mul_assoc, ← sq]
    linarith [hcoerc v.1 v.2]
  refine ⟨hB_coerc.continuousLinearEquivOfBilin, ?_⟩
  ext1 u
  refine ext_inner_right ℝ fun v ↦ ?_
  change ⟪hB_coerc.continuousLinearEquivOfBilin u, v⟫_ℝ = ⟪shiftedOp Ω Ψ (-c₁) u, v⟫_ℝ
  rw [hB_coerc.continuousLinearEquivOfBilin_apply, hB_apply]

private theorem isFredholm_and_index_zero_shiftedOp_of_coerc {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ v ∈ tildeSubmodule E s Ω,
      c₀ * ‖v‖ ^ 2 - c₁ * ‖v.toLp‖ ^ 2 ≤ perturbationFormCLM Ψ v v)
    (lam : ℝ) :
    ContinuousLinearMap.IsFredholm (shiftedOp Ω Ψ lam) ∧
      ContinuousLinearMap.index (shiftedOp Ω Ψ lam) = 0 := by
  obtain ⟨S, hS⟩ := exists_equiv_shiftedOp_neg hc₀ hcoerc
  let G : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω :=
    (S.symm : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω).comp (l2GramOp Ω)
  have hG : IsCompactOperator G := by
    change IsCompactOperator
      (⇑(S.symm : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) ∘ ⇑(l2GramOp Ω))
    exact (isCompactOperator_l2GramOp hs hΩ).clm_comp _
  have hK : IsCompactOperator ((lam + c₁) • G) := by
    let M : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω :=
      (lam + c₁) • ContinuousLinearMap.id ℝ (tildeSubmodule E s Ω)
    have hcomp : ⇑((lam + c₁) • G) = ⇑M ∘ ⇑G := by
      ext1 u; simp [M]
    rw [hcomp]
    exact hG.clm_comp M
  have hfact : shiftedOp Ω Ψ lam =
      (S : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω).comp (1 - (lam + c₁) • G) := by
    ext1 u
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, smul_apply,
      map_sub, map_smul, G]
    change shiftedOp Ω Ψ lam u = S u - (lam + c₁) • S (S.symm (l2GramOp Ω u))
    rw [S.apply_symm_apply,
      show S u = (S : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) u from rfl, hS]
    simp only [shiftedOp, sub_apply, smul_apply]
    rw [neg_smul, sub_neg_eq_add, add_smul]
    abel
  rw [hfact]
  exact ⟨(TauCeti.isFredholm_one_sub hK).equiv_comp S, by
    rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_one_sub_eq_zero hK]⟩

private theorem neg_lt_of_mem_dirichletSpectrum_of_coerc {s : ℝ} {Ω : Set E}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ v ∈ tildeSubmodule E s Ω,
      c₀ * ‖v‖ ^ 2 - c₁ * ‖v.toLp‖ ^ 2 ≤ perturbationFormCLM Ψ v v)
    {lam : ℝ} (hlam : lam ∈ dirichletSpectrum Ω Ψ) : -c₁ < lam := by
  by_contra hle; push Not at hle
  obtain ⟨u, hu, hne, heq⟩ := (mem_dirichletSpectrum_iff Ω Ψ lam).mp hlam
  have hdiag := heq u hu
  rw [real_inner_self_eq_norm_sq, norm_restrictToDomainLp_eq_norm_toLp hu] at hdiag
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hdiff : 0 ≤ (-c₁ - lam) * ‖u.toLp‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [hcoerc u hu]

private theorem finite_dirichletSpectrum_inter_Iic_of_coerc {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ v ∈ tildeSubmodule E s Ω,
      c₀ * ‖v‖ ^ 2 - c₁ * ‖v.toLp‖ ^ 2 ≤ perturbationFormCLM Ψ v v)
    (M : ℝ) : (dirichletSpectrum Ω Ψ ∩ Set.Iic M).Finite := by
  by_cases hM : M ≤ -c₁
  · have hemp : dirichletSpectrum Ω Ψ ∩ Set.Iic M = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun lam ⟨hlam, hle⟩ ↦
        (neg_lt_of_mem_dirichletSpectrum_of_coerc hc₀ hcoerc hlam).not_ge (hle.trans hM)
    rw [hemp]; exact Set.finite_empty
  push Not at hM
  obtain ⟨S, hS⟩ := exists_equiv_shiftedOp_neg hc₀ hcoerc
  let G : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω :=
    (S.symm : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω).comp (l2GramOp Ω)
  have hG : IsCompactOperator G := by
    change IsCompactOperator
      (⇑(S.symm : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) ∘ ⇑(l2GramOp Ω))
    exact (isCompactOperator_l2GramOp hs hΩ).clm_comp _
  have hfin : {μ : ℝ | Module.End.HasEigenvalue (G : Module.End ℝ (tildeSubmodule E s Ω)) μ ∧
      (M + c₁)⁻¹ ≤ ‖μ‖}.Finite := hG.finite_eigenvalues_norm_ge (inv_pos.mpr (by linarith))
  have hinj : Set.InjOn (fun lam : ℝ ↦ (lam + c₁)⁻¹) (dirichletSpectrum Ω Ψ ∩ Set.Iic M) := by
    intro a _ b _ hab
    have hinv := congrArg Inv.inv hab
    simp only [inv_inv] at hinv; linarith
  refine Set.Finite.of_finite_image (f := fun lam : ℝ ↦ (lam + c₁)⁻¹) (hfin.subset ?_) hinj
  rintro _ ⟨lam, ⟨hlam, hle⟩, rfl⟩
  have hgt : -c₁ < lam := neg_lt_of_mem_dirichletSpectrum_of_coerc hc₀ hcoerc hlam
  have hpos : 0 < lam + c₁ := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu, hne, heq⟩ := (mem_dirichletSpectrum_iff Ω Ψ lam).mp hlam
    let w : tildeSubmodule E s Ω := ⟨u, hu⟩
    have hw_ne : w ≠ 0 := fun h0 ↦ hne (congrArg Subtype.val h0)
    have hshift0 : shiftedOp Ω Ψ lam w = 0 := (shiftedOp_eq_zero_iff Ω Ψ lam w).mpr heq
    have hSw : S w = (lam + c₁) • l2GramOp Ω w := by
      have hsub : shiftedOp Ω Ψ (-c₁) w - shiftedOp Ω Ψ lam w = (lam + c₁) • l2GramOp Ω w := by
        simp only [shiftedOp, sub_apply, smul_apply]; rw [neg_smul, sub_neg_eq_add, add_smul]; abel
      rw [hshift0, sub_zero] at hsub
      change (S : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) w = _
      rwa [hS]
    have hGw : G w = (lam + c₁)⁻¹ • w := by
      have hG_smul : (lam + c₁) • G w = w := by
        change (lam + c₁) • S.symm (l2GramOp Ω w) = w
        rw [← map_smul, ← hSw, S.symm_apply_apply]
      calc G w = (lam + c₁)⁻¹ • ((lam + c₁) • G w) := by
            rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        _ = (lam + c₁)⁻¹ • w := by rw [hG_smul]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨(Module.End.mem_eigenspace_iff).mpr hGw, hw_ne⟩
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_anti₀ hpos (by linarith [Set.mem_Iic.mp hle])

private theorem exists_isLeast_of_finite_inter_Iic {S T : Set ℝ}
    (hfin : ∀ M : ℝ, (S ∩ Set.Iic M).Finite) (hTS : T ⊆ S) (hTne : T.Nonempty) :
    ∃ m ∈ T, ∀ x ∈ T, m ≤ x := by
  classical
  obtain ⟨t₀, ht₀⟩ := hTne
  have hfinT : (T ∩ Set.Iic t₀).Finite := (hfin t₀).subset (Set.inter_subset_inter_left _ hTS)
  have hneT : hfinT.toFinset.Nonempty := ⟨t₀, hfinT.mem_toFinset.mpr ⟨ht₀, le_rfl⟩⟩
  refine ⟨hfinT.toFinset.min' hneT, (hfinT.mem_toFinset.mp (Finset.min'_mem _ hneT)).1,
    fun x hx ↦ ?_⟩
  by_cases hle : x ≤ t₀
  · exact Finset.min'_le _ x (hfinT.mem_toFinset.mpr ⟨hx, hle⟩)
  · push Not at hle
    exact (Finset.min'_le _ t₀ (hfinT.mem_toFinset.mpr ⟨ht₀, le_rfl⟩)).trans hle.le

private theorem exists_strictMono_tendsto_range_eq {a : ℝ} {S : Set ℝ}
    (hSa : S ⊆ Set.Ioi a) (hfin : ∀ M : ℝ, (S ∩ Set.Iic M).Finite)
    (hunb : ∀ M : ℝ, ∃ x ∈ S, M < x) :
    ∃ lam : ℕ → ℝ, StrictMono lam ∧ Tendsto lam atTop atTop ∧ Set.range lam = S := by
  classical
  have hleast : ∀ M : ℝ, ∃ m ∈ S ∩ Set.Ioi M, ∀ x ∈ S ∩ Set.Ioi M, m ≤ x := fun M ↦
    exists_isLeast_of_finite_inter_Iic hfin Set.inter_subset_left
      (let ⟨x, hxS, hxM⟩ := hunb M; ⟨x, hxS, hxM⟩)
  choose next hnext_mem hnext_le using hleast
  let lam : ℕ → ℝ := Nat.rec (next a) (fun _ cur ↦ next cur)
  have hlam_mem : ∀ n : ℕ, lam n ∈ S := fun n ↦ by
    cases n with
    | zero => exact (hnext_mem a).1
    | succ k => exact (hnext_mem (lam k)).1
  have hstrict : StrictMono lam := strictMono_nat_of_lt_succ fun n ↦ (hnext_mem (lam n)).2
  have htend : Tendsto lam atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hex : ∃ n : ℕ, M ≤ lam n := by
      by_contra hno; push Not at hno
      have hsub : Set.range lam ⊆ S ∩ Set.Iic M := by
        rintro _ ⟨n, rfl⟩; exact ⟨hlam_mem n, (hno n).le⟩
      exact (Set.infinite_range_of_injective hstrict.injective) ((hfin M).subset hsub)
    obtain ⟨N, hN⟩ := hex
    exact ⟨N, fun n hn ↦ hN.trans (hstrict.monotone hn)⟩
  refine ⟨lam, hstrict, htend, Set.Subset.antisymm (Set.range_subset_iff.mpr hlam_mem) ?_⟩
  intro x hxS
  have hex : ∃ n : ℕ, x ≤ lam n := (tendsto_atTop_atTop.mp htend x).imp fun n hn ↦ hn n le_rfl
  let n₀ : ℕ := @Nat.find (fun n ↦ x ≤ lam n) (Classical.decPred _) hex
  refine ⟨n₀, le_antisymm ?_ (@Nat.find_spec (fun n ↦ x ≤ lam n) (Classical.decPred _) hex)⟩
  cases hn₀ : n₀ with
  | zero => exact hnext_le a x ⟨hxS, hSa hxS⟩
  | succ k =>
    have hk_lt : lam k < x := by
      have hnot := @Nat.find_min (fun n ↦ x ≤ lam n) (Classical.decPred _) hex k (by omega)
      push Not at hnot; exact hnot
    exact hnext_le (lam k) x ⟨hxS, hk_lt⟩

/-- For `[Nontrivial E]`, `0 < s < 1`, bounded `Ω`, and `Ψ ∈ B₀(H^s, H^{-s})`, every initial
segment `dirichletSpectrum Ω Ψ ∩ Set.Iic M` is finite. -/
theorem finite_dirichletSpectrum_inter_Iic [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s) (M : ℝ) :
    (dirichletSpectrum Ω Ψ ∩ Set.Iic M).Finite := by
  obtain ⟨c₀, hc₀, _, _, hcoerc⟩ := exists_coercive_perturbationForm hs₀ hs₁ hΩ hΨ
  exact finite_dirichletSpectrum_inter_Iic_of_coerc hs₀ hΩ hc₀ hcoerc M

/-- For `[Nontrivial E]`, `0 < s < 1`, bounded `Ω`, and `Ψ ∈ B₀(H^s, H^{-s})`, the real Dirichlet
spectrum `dirichletSpectrum Ω Ψ` is countable. -/
theorem countable_dirichletSpectrum [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s) :
    (dirichletSpectrum Ω Ψ).Countable := by
  have hunion : dirichletSpectrum Ω Ψ = ⋃ n : ℕ, dirichletSpectrum Ω Ψ ∩ Set.Iic (n : ℝ) := by
    ext lam
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun h ↦ let ⟨n, hn⟩ := exists_nat_ge lam; ⟨n, h, hn⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [hunion]
  exact Set.countable_iUnion fun n ↦
    (finite_dirichletSpectrum_inter_Iic hs₀ hs₁ hΩ hΨ n).countable

/-- Given Gårding coercivity constants `c₀ > 0`, `c₁ : ℝ` for `B_Ψ` on `H̃^s(Ω)` (`0 < s`, bounded
`Ω`), there exists a nondecreasing divergent sequence `lam : ℕ → ℝ` in `(-c₁, ∞)` whose range
contains `dirichletSpectrum Ω Ψ`. -/
theorem exists_nondecreasing_tendsto_superset_dirichletSpectrum {s : ℝ} (hs₀ : 0 < s)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ v ∈ tildeSubmodule E s Ω,
      c₀ * ‖v‖ ^ 2 - c₁ * ‖v.toLp‖ ^ 2 ≤ perturbationFormCLM Ψ v v) :
    ∃ lam : ℕ → ℝ, (∀ j, -c₁ < lam j) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      dirichletSpectrum Ω Ψ ⊆ Set.range lam := by
  let S : Set ℝ := dirichletSpectrum Ω Ψ ∪ Set.range fun k : ℕ ↦ (-c₁ + 1) + (k : ℝ)
  have hSa : S ⊆ Set.Ioi (-c₁) := by
    rintro x (hx | ⟨k, rfl⟩)
    · exact neg_lt_of_mem_dirichletSpectrum_of_coerc hc₀ hcoerc hx
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      change -c₁ < -c₁ + 1 + (k : ℝ); linarith
  have hfin : ∀ M : ℝ, (S ∩ Set.Iic M).Finite := fun M ↦ by
    rw [Set.union_inter_distrib_right]
    refine (finite_dirichletSpectrum_inter_Iic_of_coerc hs₀ hΩ hc₀ hcoerc M).union ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (M + c₁)
    refine ((Set.finite_Iio N).image (fun k : ℕ ↦ (-c₁ + 1) + (k : ℝ))).subset ?_
    rintro _ ⟨⟨k, rfl⟩, hle⟩
    refine ⟨k, ?_, rfl⟩
    have hlt : (k : ℝ) < (N : ℝ) := by
      have : (-c₁ + 1) + (k : ℝ) ≤ M := hle
      linarith
    exact_mod_cast hlt
  have hunb : ∀ M : ℝ, ∃ x ∈ S, M < x := fun M ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (M + c₁)
    exact ⟨(-c₁ + 1) + (k : ℝ), Or.inr ⟨k, rfl⟩, by linarith⟩
  obtain ⟨lam, hstrict, htend, hrange⟩ := exists_strictMono_tendsto_range_eq hSa hfin hunb
  exact ⟨lam, fun j ↦ hSa (hrange ▸ Set.mem_range_self j), hstrict.monotone, htend,
    hrange ▸ Set.subset_union_left⟩

private theorem isInvertible_shiftedOp [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s)
    {lam : ℝ} (hlam : lam ∉ dirichletSpectrum Ω Ψ) :
    (shiftedOp Ω Ψ lam).IsInvertible := by
  obtain ⟨c₀, hc₀, _, _, hcoerc⟩ := exists_coercive_perturbationForm hs₀ hs₁ hΩ hΨ
  obtain ⟨hfred, hidx⟩ := isFredholm_and_index_zero_shiftedOp_of_coerc hs₀ hΩ hc₀ hcoerc lam
  have hinj : Function.Injective (shiftedOp Ω Ψ lam) := by
    by_contra hnot
    exact hlam ((mem_dirichletSpectrum_iff_not_injective_shiftedOp Ω Ψ lam).mpr hnot)
  exact hfred.isInvertible_of_injective_of_index_eq_zero hinj hidx

/-- **Well-posedness of the shifted inhomogeneous direct problem**: for `[Nontrivial E]`,
`0 < s < 1`, bounded `Ω`, `Ψ ∈ B₀(H^s, H^{-s})`, and any `lam ∉ dirichletSpectrum Ω Ψ`, there
exists `C > 0` such that for all `f ∈ H^s(E)` and `F ∈ H^{-s}(Ω)` there exists a unique
`u ∈ H^s(E)` with `u - f ∈ H̃^s(Ω)` solving `B_Ψ(u, v) - lam * ⟨u, v⟩_{L²(Ω)} = F(v)` for all
`v ∈ H̃^s(Ω)`, and every such solution satisfies `‖u‖ ≤ C * (‖f‖ + ‖F‖)`. -/
theorem wellposed_of_not_mem_dirichletSpectrum [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s)
    {lam : ℝ} (hlam : lam ∉ dirichletSpectrum Ω Ψ) :
    ∃ C > 0, ∀ (f : RealFracSobolev E s) (F : DomainNegFracSobolev E s Ω),
      (∃! u : RealFracSobolev E s,
        u - f ∈ tildeSubmodule E s Ω ∧
        ∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
          perturbationFormCLM Ψ u v -
            lam * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩) ∧
      ∀ u : RealFracSobolev E s,
        u - f ∈ tildeSubmodule E s Ω →
        (∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
          perturbationFormCLM Ψ u v -
            lam * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩) →
        ‖u‖ ≤ C * (‖f‖ + ‖F‖) := by
  obtain ⟨e, he⟩ := isInvertible_shiftedOp hs₀ hs₁ hΩ hΨ hlam
  let Gl : DomainNegFracSobolev E s Ω →L[ℝ] tildeSubmodule E s Ω :=
    e.symm.toContinuousLinearMap.comp
      (InnerProductSpace.toDual ℝ
        (tildeSubmodule E s Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hGl_eq : ∀ (G : DomainNegFracSobolev E s Ω) (v : tildeSubmodule E s Ω),
      perturbationFormCLM Ψ (Gl G).1 v.1 -
        lam * ⟪restrictToDomainLp Ω (Gl G).1.toLp, restrictToDomainLp Ω v.1.toLp⟫_ℝ = G v := by
    intro G v
    rw [← inner_shiftedOp, ← he]
    change ⟪e (e.symm ((InnerProductSpace.toDual ℝ (tildeSubmodule E s Ω)).symm G)), v⟫_ℝ = G v
    rw [e.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  set M : ℝ := 1 + ‖Ψ‖ + |lam|
  set C : ℝ := max (‖Gl‖ + 1) (‖Gl‖ * M + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < ‖Gl‖ + 1) (le_max_left _ _)
  refine ⟨C, hC_pos, fun f F ↦ ?_⟩
  let Ftilde : DomainNegFracSobolev E s Ω :=
    F - restrictNegCLM E s Ω (perturbationFormCLM Ψ f) +
      lam • domainLpToNegCLM E s Ω (restrictToDomainLp Ω f.toLp)
  let utilde : tildeSubmodule E s Ω := Gl Ftilde
  let u₀ : RealFracSobolev E s := utilde.1 + f
  have hu₀_mem : u₀ - f ∈ tildeSubmodule E s Ω := by simp [u₀, add_sub_cancel_right]
  have hu₀_eq : ∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
      perturbationFormCLM Ψ u₀ v -
        lam * ⟪restrictToDomainLp Ω u₀.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩ := by
    intro v hv
    have h1 := hGl_eq Ftilde ⟨v, hv⟩
    have hFt : Ftilde ⟨v, hv⟩ = F ⟨v, hv⟩ - perturbationFormCLM Ψ f v +
        lam * ⟪restrictToDomainLp Ω f.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ := by
      simp [Ftilde, domainLpToNegCLM_apply_apply]
    have hadd : perturbationFormCLM Ψ u₀ v =
        perturbationFormCLM Ψ utilde.1 v + perturbationFormCLM Ψ f v := by simp [u₀]
    have hlp : ⟪restrictToDomainLp Ω u₀.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ =
        ⟪restrictToDomainLp Ω utilde.1.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ +
          ⟪restrictToDomainLp Ω f.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ := by
      simp [u₀, toLp_add, map_add, inner_add_left]
    rw [hadd, hlp]; linarith [h1, hFt]
  have huniq : ∀ u : RealFracSobolev E s,
      u - f ∈ tildeSubmodule E s Ω →
      (∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
        perturbationFormCLM Ψ u v -
          lam * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩) →
      u = u₀ := by
    intro u hu_mem hu_eq
    have hdiff_mem : u - u₀ ∈ tildeSubmodule E s Ω := by
      rw [show u - u₀ = (u - f) - (u₀ - f) by abel]
      exact (tildeSubmodule E s Ω).sub_mem hu_mem hu₀_mem
    let w : tildeSubmodule E s Ω := ⟨u - u₀, hdiff_mem⟩
    have hw0 : shiftedOp Ω Ψ lam w = 0 := by
      rw [shiftedOp_eq_zero_iff]
      intro v hv
      have hsub_form : perturbationFormCLM Ψ w.1 v =
          perturbationFormCLM Ψ u v - perturbationFormCLM Ψ u₀ v := by simp [w]
      have hsub_lp : ⟪restrictToDomainLp Ω w.1.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ =
          ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ -
            ⟪restrictToDomainLp Ω u₀.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ := by
        simp [w, toLp_sub, map_sub, inner_sub_left]
      rw [hsub_form, hsub_lp]; linarith [hu_eq v hv, hu₀_eq v hv]
    have hw_zero : w = 0 := by
      apply e.injective
      change (e : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) w =
        (e : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) 0
      rw [he, hw0, map_zero]
    exact sub_eq_zero.mp (congrArg Subtype.val hw_zero)
  have hFtilde_norm : ‖Ftilde‖ ≤ ‖F‖ + M * ‖f‖ := by
    have h1 : ‖restrictNegCLM E s Ω (perturbationFormCLM Ψ f)‖ ≤ (1 + ‖Ψ‖) * ‖f‖ :=
      (norm_restrictNegCLM_apply_le _).trans <|
        ((perturbationFormCLM Ψ).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (norm_perturbationFormCLM_le Ψ) (norm_nonneg f))
    have h2 : ‖lam • domainLpToNegCLM E s Ω (restrictToDomainLp Ω f.toLp)‖ ≤ |lam| * ‖f‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_domainLpToNegCLM_apply_le _).trans
          ((norm_restrictToDomainLp_le Ω f.toLp).trans (norm_toLp_le f))) (abs_nonneg lam)
    have htri1 := norm_add_le (F - restrictNegCLM E s Ω (perturbationFormCLM Ψ f))
      (lam • domainLpToNegCLM E s Ω (restrictToDomainLp Ω f.toLp))
    have htri2 := norm_sub_le F (restrictNegCLM E s Ω (perturbationFormCLM Ψ f))
    dsimp only [Ftilde, M] at htri1 ⊢; linarith
  have hu₀_norm : ‖u₀‖ ≤ C * (‖f‖ + ‖F‖) := by
    have hutilde_le : ‖utilde.1‖ ≤ ‖Gl‖ * ‖Ftilde‖ := Gl.le_opNorm Ftilde
    have h1 : ‖Gl‖ + 1 ≤ C := le_max_left _ _
    have h2 : ‖Gl‖ * M + 1 ≤ C := le_max_right _ _
    have hmul : ‖Gl‖ * ‖Ftilde‖ ≤ ‖Gl‖ * (‖F‖ + M * ‖f‖) :=
      mul_le_mul_of_nonneg_left hFtilde_norm (norm_nonneg _)
    have htri : ‖u₀‖ ≤ ‖utilde.1‖ + ‖f‖ := norm_add_le _ _
    have hGl_le : ‖Gl‖ ≤ C := by linarith
    have hbf : (‖Gl‖ * M + 1) * ‖f‖ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg f)
    have hbF : ‖Gl‖ * ‖F‖ ≤ C * ‖F‖ := mul_le_mul_of_nonneg_right hGl_le (norm_nonneg F)
    linarith
  exact ⟨⟨u₀, ⟨hu₀_mem, hu₀_eq⟩, fun u ⟨hm, heq⟩ ↦ huniq u hm heq⟩,
    fun u hm heq ↦ (huniq u hm heq) ▸ hu₀_norm⟩

/-- Combined spectral and well-posedness theorem for the shifted direct problem given coercivity
constants `c₀ > 0`, `c₁ : ℝ`. -/
theorem wellposed_shifted [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ v ∈ tildeSubmodule E s Ω,
      c₀ * ‖v‖ ^ 2 - c₁ * ‖v.toLp‖ ^ 2 ≤ perturbationFormCLM Ψ v v) :
    ∃ lam : ℕ → ℝ, (∀ j, -c₁ < lam j) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      dirichletSpectrum Ω Ψ ⊆ Set.range lam ∧
      ∀ μ ∉ Set.range lam, ∃ C > 0, ∀ (f : RealFracSobolev E s) (F : DomainNegFracSobolev E s Ω),
        (∃! u : RealFracSobolev E s,
          u - f ∈ tildeSubmodule E s Ω ∧
          ∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
            perturbationFormCLM Ψ u v -
              μ * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩) ∧
        ∀ u : RealFracSobolev E s,
          u - f ∈ tildeSubmodule E s Ω →
          (∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
            perturbationFormCLM Ψ u v -
              μ * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩) →
          ‖u‖ ≤ C * (‖f‖ + ‖F‖) := by
  obtain ⟨lam, hgt, hmono, htend, hsub⟩ :=
    exists_nondecreasing_tendsto_superset_dirichletSpectrum hs₀ hΩ hc₀ hcoerc
  exact ⟨lam, hgt, hmono, htend, hsub, fun μ hμ ↦
    wellposed_of_not_mem_dirichletSpectrum hs₀ hs₁ hΩ hΨ fun hmem ↦ hμ (hsub hmem)⟩

/-- Standalone well-posedness theorem bundling the coercivity shift `c₁ > 0`, the divergent
sequence `lam : ℕ → ℝ` in `(-c₁, ∞)`, and unique solvability with a priori bound off `range lam`. -/
theorem wellposed_sequence [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s) :
    ∃ c₁ > 0, ∃ lam : ℕ → ℝ, (∀ j, -c₁ < lam j) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      dirichletSpectrum Ω Ψ ⊆ Set.range lam ∧
      ∀ μ ∉ Set.range lam, ∃ C > 0, ∀ (f : RealFracSobolev E s) (F : DomainNegFracSobolev E s Ω),
        (∃! u : RealFracSobolev E s,
          u - f ∈ tildeSubmodule E s Ω ∧
          ∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
            perturbationFormCLM Ψ u v -
              μ * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩) ∧
        ∀ u : RealFracSobolev E s,
          u - f ∈ tildeSubmodule E s Ω →
          (∀ (v : RealFracSobolev E s) (hv : v ∈ tildeSubmodule E s Ω),
            perturbationFormCLM Ψ u v -
              μ * ⟪restrictToDomainLp Ω u.toLp, restrictToDomainLp Ω v.toLp⟫_ℝ = F ⟨v, hv⟩) →
          ‖u‖ ≤ C * (‖f‖ + ‖F‖) := by
  obtain ⟨c₀, hc₀, c₁, hc₁, hcoerc⟩ := exists_coercive_perturbationForm hs₀ hs₁ hΩ hΨ
  exact ⟨c₁, hc₁, wellposed_shifted hs₀ hs₁ hΩ hΨ hc₀ hcoerc⟩

/-- **Automatic adjoint spectral equality**: for `[Nontrivial E]`, `0 < s < 1`, bounded `Ω`, and
`Ψ ∈ B₀(H^s, H^{-s})`, the real Dirichlet spectra of `(-Δ)^s + Ψ` and `(-Δ)^s + Ψ*` coincide. -/
theorem dirichletSpectrum_opAdjoint_eq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s) :
    dirichletSpectrum Ω (opAdjoint Ψ) = dirichletSpectrum Ω Ψ := by
  have hstep : ∀ {Φ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s},
      Φ ∈ B0Submodule E s → ∀ lam : ℝ,
        lam ∉ dirichletSpectrum Ω Φ → lam ∉ dirichletSpectrum Ω (opAdjoint Φ) := by
    intro Φ hΦ lam hnot
    obtain ⟨e, he⟩ := isInvertible_shiftedOp hs₀ hs₁ hΩ hΦ hnot
    rw [mem_dirichletSpectrum_iff_not_injective_shiftedOp, not_not, injective_iff_map_eq_zero]
    intro u hu
    have hadj0 : (shiftedOp Ω Φ lam).adjoint u = 0 := by rwa [adjoint_shiftedOp]
    have hinner : ⟪u, u⟫_ℝ = 0 := by
      calc ⟪u, u⟫_ℝ = ⟪u, e (e.symm u)⟫_ℝ := by rw [e.apply_symm_apply]
        _ = ⟪u, shiftedOp Ω Φ lam (e.symm u)⟫_ℝ := by rw [← he]; rfl
        _ = ⟪(shiftedOp Ω Φ lam).adjoint u, e.symm u⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = 0 := by rw [hadj0, inner_zero_left]
    exact inner_self_eq_zero.mp hinner
  ext lam
  constructor
  · intro h; by_contra hnot; exact hstep hΨ lam hnot h
  · intro h; by_contra hnot
    have h2 := hstep (opAdjoint_mem_B0Submodule hΨ) lam hnot
    rw [opAdjoint_opAdjoint] at h2; exact h2 h

/-- **Automatic adjoint well-posedness equivalence**: for `[Nontrivial E]`, `0 < s < 1`, bounded
`Ω`, and `Ψ ∈ B₀(H^s, H^{-s})`, `0` fails to be a Dirichlet eigenvalue of `(-Δ)^s + Ψ*` if and
only if `0` fails to be a Dirichlet eigenvalue of `(-Δ)^s + Ψ`. -/
theorem zeroNotDirichletEigenvalue_opAdjoint_iff [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s) :
    ZeroNotDirichletEigenvalue Ω (opAdjoint Ψ) ↔ ZeroNotDirichletEigenvalue Ω Ψ := by
  rw [zeroNotDirichletEigenvalue_iff_not_mem_dirichletSpectrum,
    zeroNotDirichletEigenvalue_iff_not_mem_dirichletSpectrum,
    dirichletSpectrum_opAdjoint_eq hs₀ hs₁ hΩ hΨ]

/-- Forward implication of `zeroNotDirichletEigenvalue_opAdjoint_iff` in dot notation. -/
theorem ZeroNotDirichletEigenvalue.opAdjoint [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s)
    (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ) :
    ZeroNotDirichletEigenvalue Ω (opAdjoint Ψ) :=
  (zeroNotDirichletEigenvalue_opAdjoint_iff hs₀ hs₁ hΩ hΨ).mpr hΨ0

/-- Small-norm sufficient condition: if `‖Ψ‖` is strictly below a Poincaré coercivity constant `c`
for `fracSeminormSq` on `H̃^s(Ω)`, then `ZeroNotDirichletEigenvalue Ω Ψ` holds. -/
theorem zeroNotDirichletEigenvalue_of_norm_lt_poincare {s : ℝ} {Ω : Set E}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {c : ℝ}
    (hc : ∀ v ∈ tildeSubmodule E s Ω, c * ‖v‖ ^ 2 ≤ v.fracSeminormSq) (hΨ : ‖Ψ‖ < c) :
    ZeroNotDirichletEigenvalue Ω Ψ := by
  intro u hu h0
  have hdiag := h0 u hu
  rw [perturbationFormCLM_apply, ← fracSeminormSq_def] at hdiag
  have hbound : |Ψ u u| ≤ ‖Ψ‖ * ‖u‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖Ψ u u‖ ≤ ‖Ψ u‖ * ‖u‖ := (Ψ u).le_opNorm u
      _ ≤ (‖Ψ‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (Ψ.le_opNorm u) (norm_nonneg u)
      _ = ‖Ψ‖ * ‖u‖ ^ 2 := by ring
  have hsq : ‖u‖ ^ 2 ≤ 0 := by nlinarith [hc u hu, neg_abs_le (Ψ u u)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Existence of an explicit small-norm threshold below which `ZeroNotDirichletEigenvalue Ω Ψ`
holds automatically on any bounded domain `Ω` (`[Nontrivial E]`, `0 < s < 1`). -/
theorem exists_pos_zeroNotDirichletEigenvalue_of_norm_lt [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    ∃ c > 0, ∀ Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s,
      ‖Ψ‖ < c → ZeroNotDirichletEigenvalue Ω Ψ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hs₀ hs₁ hΩ
  exact ⟨C⁻¹, inv_pos.mpr hC_pos, fun Ψ hΨ ↦
    zeroNotDirichletEigenvalue_of_norm_lt_poincare
      (fun v hv ↦ (inv_mul_le_iff₀ hC_pos).mpr (hC v hv)) hΨ⟩

/-- The unperturbed fractional Laplacian (`Ψ = 0`) always satisfies `ZeroNotDirichletEigenvalue`
on any bounded domain `Ω` (`[Nontrivial E]`, `0 < s < 1`). -/
theorem zeroNotDirichletEigenvalue_zero [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    ZeroNotDirichletEigenvalue Ω (0 : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_zeroNotDirichletEigenvalue_of_norm_lt hs₀ hs₁ hΩ
  exact hc 0 (by simpa only [norm_zero] using hc_pos)

/-- Any perturbation `Ψ` with nonnegative quadratic form on `H̃^s(Ω)` satisfies
`ZeroNotDirichletEigenvalue Ω Ψ` on any bounded domain `Ω` (`[Nontrivial E]`, `0 < s < 1`). -/
theorem zeroNotDirichletEigenvalue_of_nonneg_diag [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ_nn : ∀ v ∈ tildeSubmodule E s Ω, 0 ≤ Ψ v v) :
    ZeroNotDirichletEigenvalue Ω Ψ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hs₀ hs₁ hΩ
  intro u hu h0
  have hdiag := h0 u hu
  rw [perturbationFormCLM_apply, ← fracSeminormSq_def] at hdiag
  have hsq : ‖u‖ ^ 2 ≤ 0 := by nlinarith [hC u hu, hΨ_nn u hu]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

end FredholmAndSpectrum

/-! ### Part 4: Homogeneous Solver, Poisson Operator, DN Maps, and Alessandrini Identity -/

section PoissonDNAndAlessandrini

private theorem isInvertible_baseOp [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ) :
    (baseOp Ω Ψ).IsInvertible := by
  rw [← shiftedOp_zero]
  exact isInvertible_shiftedOp hs₀ hs₁ hΩ hΨ
    ((zeroNotDirichletEigenvalue_iff_not_mem_dirichletSpectrum Ω Ψ).mp hΨ0)

private def baseOpEquiv [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ) :
    tildeSubmodule E s Ω ≃L[ℝ] tildeSubmodule E s Ω :=
  Classical.choose (isInvertible_baseOp hs₀ hs₁ hΩ hΨ hΨ0)

private theorem baseOpEquiv_coe [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ) :
    (baseOpEquiv hs₀ hs₁ hΩ hΨ hΨ0 : tildeSubmodule E s Ω →L[ℝ] tildeSubmodule E s Ω) =
      baseOp Ω Ψ :=
  Classical.choose_spec (isInvertible_baseOp hs₀ hs₁ hΩ hΨ hΨ0)

/-- The homogeneous Dirichlet solution operator `G₀ : H^{-s}(Ω) →L[ℝ] H̃^s(Ω)` sending `F` to the
unique `u ∈ H̃^s(Ω)` such that `B_Ψ(u, v) = F(v)` for all `v ∈ H̃^s(Ω)`. -/
def homogSolOp [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ) :
    DomainNegFracSobolev E s Ω →L[ℝ] tildeSubmodule E s Ω :=
  (baseOpEquiv hs₀ hs₁ hΩ hΨ hΨ0).symm.toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ
      (tildeSubmodule E s Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap

section FixedPerturbation

variable [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
  {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
  {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
  (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)

/-- Defining variational identity for `homogSolOp` on bundled test vectors `v : H̃^s(Ω)`. -/
@[grind =]
theorem perturbationFormCLM_homogSolOp (F : DomainNegFracSobolev E s Ω)
    (v : tildeSubmodule E s Ω) :
    perturbationFormCLM Ψ (homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F).1 v.1 = F v := by
  rw [← inner_baseOp, ← baseOpEquiv_coe hs₀ hs₁ hΩ hΨ hΨ0]
  change ⟪(baseOpEquiv hs₀ hs₁ hΩ hΨ hΨ0)
      ((baseOpEquiv hs₀ hs₁ hΩ hΨ hΨ0).symm
        ((InnerProductSpace.toDual ℝ (tildeSubmodule E s Ω)).symm F)), v⟫_ℝ = F v
  rw [(baseOpEquiv hs₀ hs₁ hΩ hΨ hΨ0).apply_symm_apply, InnerProductSpace.toDual_symm_apply]

/-- Defining variational identity for `homogSolOp` on unbundled test vectors `v ∈ H̃^s(Ω)`. -/
theorem homogSolOp_apply_form (F : DomainNegFracSobolev E s Ω) {v : RealFracSobolev E s}
    (hv : v ∈ tildeSubmodule E s Ω) :
    perturbationFormCLM Ψ (homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F).1 v = F ⟨v, hv⟩ :=
  perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F ⟨v, hv⟩

/-- Uniqueness characterization of `homogSolOp`: any `u : H̃^s(Ω)` solving `B_Ψ(u, v) = F(v)` for
all `v ∈ H̃^s(Ω)` equals `homogSolOp ... F`. -/
theorem eq_homogSolOp {F : DomainNegFracSobolev E s Ω} {u : tildeSubmodule E s Ω}
    (hu : ∀ v : tildeSubmodule E s Ω, perturbationFormCLM Ψ u.1 v.1 = F v) :
    u = homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F := by
  refine Subtype.ext (sub_eq_zero.mp (hΨ0 (u.1 - (homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F).1)
    ((tildeSubmodule E s Ω).sub_mem u.2 (homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F).2) fun v hv ↦ ?_))
  rw [map_sub, sub_apply, hu ⟨v, hv⟩,
    perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F ⟨v, hv⟩, sub_self]

include hs₀ hs₁ hΩ hΨ hΨ0 in
/-- Existence and uniqueness for the homogeneous Dirichlet variational equation. -/
theorem existsUnique_homogSol (F : DomainNegFracSobolev E s Ω) :
    ∃! u : tildeSubmodule E s Ω, ∀ v : tildeSubmodule E s Ω,
      perturbationFormCLM Ψ u.1 v.1 = F v :=
  ⟨homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F, perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F,
    fun _ hu ↦ eq_homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 hu⟩

/-- Adjoint pairing symmetry for `homogSolOp`: `G(G₀(Ψ) F) = F(G₀(Ψ*) G)`. -/
theorem homogSolOp_opAdjoint_pairing (F G : DomainNegFracSobolev E s Ω) :
    G (homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F) =
      F (homogSolOp hs₀ hs₁ hΩ (opAdjoint_mem_B0Submodule hΨ)
        (hΨ0.opAdjoint hs₀ hs₁ hΩ hΨ) G) := by
  rw [← perturbationFormCLM_homogSolOp hs₀ hs₁ hΩ (opAdjoint_mem_B0Submodule hΨ)
      (hΨ0.opAdjoint hs₀ hs₁ hΩ hΨ) G (homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 F),
    perturbationFormCLM_opAdjoint, perturbationFormCLM_homogSolOp]

/-- The continuous linear difference map `f ↦ P_Ψ f - f` from `H^s(E)` into `H̃^s(Ω)`. -/
def poissonOpSubSelfCLM : RealFracSobolev E s →L[ℝ] tildeSubmodule E s Ω :=
  -(homogSolOp hs₀ hs₁ hΩ hΨ hΨ0).comp ((restrictNegCLM E s Ω).comp (perturbationFormCLM Ψ))

theorem poissonOpSubSelfCLM_def :
    poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 =
      -(homogSolOp hs₀ hs₁ hΩ hΨ hΨ0).comp
        ((restrictNegCLM E s Ω).comp (perturbationFormCLM Ψ)) := by rfl

/-- The Poisson operator `P_Ψ : H^s(E) →L[ℝ] H^s(E)` mapping each exterior datum `f` to the unique
weak solution `u` with `u - f ∈ H̃^s(Ω)` and `B_Ψ(u, v) = 0` for all `v ∈ H̃^s(Ω)`. -/
def poissonOp : RealFracSobolev E s →L[ℝ] RealFracSobolev E s :=
  ContinuousLinearMap.id ℝ (RealFracSobolev E s) +
    (tildeSubmodule E s Ω).subtypeL.comp (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0)

theorem poissonOp_def :
    poissonOp hs₀ hs₁ hΩ hΨ hΨ0 =
      ContinuousLinearMap.id ℝ (RealFracSobolev E s) +
        (tildeSubmodule E s Ω).subtypeL.comp (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0) := by rfl

/-- Coercion identity `(poissonOpSubSelfCLM ... f : H^s(E)) = poissonOp ... f - f`. -/
@[simp, grind =]
theorem coe_poissonOpSubSelfCLM (f : RealFracSobolev E s) :
    (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 f : RealFracSobolev E s) =
      poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f - f := by
  simp [poissonOp_def]

/-- `P_Ψ f - f ∈ H̃^s(Ω)` for every `f ∈ H^s(E)`. -/
theorem poissonOp_sub_mem_tildeSubmodule (f : RealFracSobolev E s) :
    poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f - f ∈ tildeSubmodule E s Ω := by
  rw [← coe_poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 f]
  exact (poissonOpSubSelfCLM hs₀ hs₁ hΩ hΨ hΨ0 f).2

/-- Variational equation for the Poisson operator: `B_Ψ(P_Ψ f, v) = 0` for all `v ∈ H̃^s(Ω)`. -/
theorem perturbationFormCLM_poissonOp_eq_zero (f : RealFracSobolev E s)
    {v : RealFracSobolev E s} (hv : v ∈ tildeSubmodule E s Ω) :
    perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f) v = 0 := by
  have hval : poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f =
      f - (homogSolOp hs₀ hs₁ hΩ hΨ hΨ0 (restrictNegCLM E s Ω (perturbationFormCLM Ψ f))).1 := by
    simp [poissonOp_def, poissonOpSubSelfCLM_def, sub_eq_add_neg]
  rw [hval, map_sub, sub_apply, homogSolOp_apply_form hs₀ hs₁ hΩ hΨ hΨ0 _ hv,
    restrictNegCLM_apply_coe, sub_self]

/-- Uniqueness characterization of `poissonOp`: any `u ∈ H^s(E)` with `u - f ∈ H̃^s(Ω)` and
`B_Ψ(u, v) = 0` for all `v ∈ H̃^s(Ω)` equals `P_Ψ f`. -/
theorem eq_poissonOp_of_sub_mem {f u : RealFracSobolev E s} (hsub : u - f ∈ tildeSubmodule E s Ω)
    (heq : ∀ v ∈ tildeSubmodule E s Ω, perturbationFormCLM Ψ u v = 0) :
    u = poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f := by
  refine sub_eq_zero.mp (hΨ0 (u - poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f) ?_ fun v hv ↦ ?_)
  · rw [show u - poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f =
        (u - f) - (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f - f) by abel]
    exact (tildeSubmodule E s Ω).sub_mem hsub
      (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ hΨ hΨ0 f)
  · rw [map_sub, sub_apply, heq v hv,
      perturbationFormCLM_poissonOp_eq_zero hs₀ hs₁ hΩ hΨ hΨ0 f hv, sub_self]

/-- `P_Ψ` depends only on the exterior coset `f + H̃^s(Ω)`. -/
theorem poissonOp_eq_of_sub_mem {f f' : RealFracSobolev E s}
    (hdiff : f' - f ∈ tildeSubmodule E s Ω) :
    poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f' = poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f := by
  refine eq_poissonOp_of_sub_mem hs₀ hs₁ hΩ hΨ hΨ0 ?_ fun v hv ↦
    perturbationFormCLM_poissonOp_eq_zero hs₀ hs₁ hΩ hΨ hΨ0 f' hv
  rw [show poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f' - f =
      (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f' - f') + (f' - f) by abel]
  exact (tildeSubmodule E s Ω).add_mem
    (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ hΨ hΨ0 f') hdiff

/-- `P_Ψ` vanishes on `H̃^s(Ω)`. -/
theorem poissonOp_of_mem_tildeSubmodule {f : RealFracSobolev E s}
    (hf : f ∈ tildeSubmodule E s Ω) :
    poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f = 0 := by
  rw [poissonOp_eq_of_sub_mem hs₀ hs₁ hΩ hΨ hΨ0 (f := 0) (by simpa only [sub_zero] using hf),
    map_zero]

/-- `P_Ψ f` has the same exterior trace in `X = H^s(E) / H̃^s(Ω)` as `f`. -/
@[grind =]
theorem exteriorTraceCLM_poissonOp (f : RealFracSobolev E s) :
    exteriorTraceCLM E s Ω (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f) = exteriorTraceCLM E s Ω f :=
  exteriorTraceCLM_eq_iff.mpr (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ hΨ hΨ0 f)

/-- Idempotence of the Poisson operator: `P_Ψ (P_Ψ f) = P_Ψ f`. -/
@[simp]
theorem poissonOp_idem (f : RealFracSobolev E s) :
    poissonOp hs₀ hs₁ hΩ hΨ hΨ0 (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f) =
      poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f :=
  poissonOp_eq_of_sub_mem hs₀ hs₁ hΩ hΨ hΨ0 (poissonOp_sub_mem_tildeSubmodule hs₀ hs₁ hΩ hΨ hΨ0 f)

end FixedPerturbation

/-! #### Quotient Lift Bound and Dirichlet-to-Neumann Map `Λ_Ψ` -/

private theorem norm_liftQL_apply_le {M N : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {S : Submodule ℝ M} [IsClosed (S : Set M)]
    (f : M →L[ℝ] N) (h : S ≤ f.ker) (q : M ⧸ S) :
    ‖S.liftQL f h q‖ ≤ ‖f‖ * ‖q‖ := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hden : 0 < ‖f‖ + 1 := by positivity
  obtain ⟨m, hm_eq, hm_lt⟩ :=
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : M ⧸ S) (div_pos hε hden)
  have hval : S.liftQL f h (Submodule.Quotient.mk x) = f m := by rw [← hm_eq]; rfl
  rw [hval]
  calc ‖f m‖ ≤ ‖f‖ * ‖m‖ := f.le_opNorm m
    _ ≤ ‖f‖ * (‖(Submodule.Quotient.mk x : M ⧸ S)‖ + ε / (‖f‖ + 1)) :=
        mul_le_mul_of_nonneg_left hm_lt.le (norm_nonneg f)
    _ ≤ ‖f‖ * ‖(Submodule.Quotient.mk x : M ⧸ S)‖ + ε := by
        rw [mul_add]
        have hmul : ‖f‖ * (ε / (‖f‖ + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [norm_nonneg f]
        linarith

private theorem norm_liftQL_le {M N : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {S : Submodule ℝ M} [IsClosed (S : Set M)]
    (f : M →L[ℝ] N) (h : S ≤ f.ker) : ‖S.liftQL f h‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (norm_liftQL_apply_le f h)

section DNMapSection

variable [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
  {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
  {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
  (hΨ : Ψ ∈ B0Submodule E s) (hΨ0 : ZeroNotDirichletEigenvalue Ω Ψ)

private def dnMapRaw : RealFracSobolev E s →L[ℝ] StrongDual ℝ (ExteriorTraceSpace E s Ω) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (tildeSubmodule E s Ω).liftQL
          (perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f))
          (fun _ hv ↦ perturbationFormCLM_poissonOp_eq_zero hs₀ hs₁ hΩ hΨ hΨ0 f hv)
      map_add' := fun f₁ f₂ ↦ by
        ext q
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (tildeSubmodule E s Ω) q
        change perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 (f₁ + f₂)) g =
          perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f₁) g +
            perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f₂) g
        simp
      map_smul' := fun c f ↦ by
        ext q
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (tildeSubmodule E s Ω) q
        change perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 (c • f)) g =
          c * perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f) g
        simp }
    ((1 + ‖Ψ‖) * ‖poissonOp hs₀ hs₁ hΩ hΨ hΨ0‖)
    (fun f ↦ by
      refine (norm_liftQL_le _ _).trans ?_
      calc ‖perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f)‖
          ≤ ‖perturbationFormCLM Ψ‖ * ‖poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f‖ :=
            (perturbationFormCLM Ψ).le_opNorm _
        _ ≤ (1 + ‖Ψ‖) * (‖poissonOp hs₀ hs₁ hΩ hΨ hΨ0‖ * ‖f‖) :=
            mul_le_mul (norm_perturbationFormCLM_le Ψ)
              ((poissonOp hs₀ hs₁ hΩ hΨ hΨ0).le_opNorm f) (norm_nonneg _) (by positivity)
        _ = (1 + ‖Ψ‖) * ‖poissonOp hs₀ hs₁ hΩ hΨ hΨ0‖ * ‖f‖ := by ring)

private theorem ker_dnMapRaw :
    tildeSubmodule E s Ω ≤ (dnMapRaw hs₀ hs₁ hΩ hΨ hΨ0).ker := by
  intro f hf
  rw [LinearMap.mem_ker]
  ext q
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (tildeSubmodule E s Ω) q
  change perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f) g = 0
  rw [poissonOp_of_mem_tildeSubmodule hs₀ hs₁ hΩ hΨ hΨ0 hf, map_zero, zero_apply]

/-- **Dirichlet-to-Neumann (DN) map `Λ_Ψ : X →L[ℝ] X*`** on the exterior quotient trace space
`X = H^s(E) / H̃^s(Ω)`, defined by `⟨Λ_Ψ [f], [g]⟩ = B_Ψ(P_Ψ f, g)`. -/
def dnMap : ExteriorTraceSpace E s Ω →L[ℝ] StrongDual ℝ (ExteriorTraceSpace E s Ω) :=
  (tildeSubmodule E s Ω).liftQL (dnMapRaw hs₀ hs₁ hΩ hΨ hΨ0)
    (ker_dnMapRaw hs₀ hs₁ hΩ hΨ hΨ0)

/-- Defining variational evaluation of `dnMap` on exterior trace cosets:
`dnMap ... (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω g) = B_Ψ(P_Ψ f, g)`. -/
@[grind =]
theorem dnMap_apply_apply (f g : RealFracSobolev E s) :
    dnMap hs₀ hs₁ hΩ hΨ hΨ0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω g) =
      perturbationFormCLM Ψ (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 f) g := by
  rw [exteriorTraceCLM_apply, exteriorTraceCLM_apply]
  rfl

/-- Explicit operator-norm bound `‖Λ_Ψ‖ ≤ (1 + ‖Ψ‖) * ‖P_Ψ‖`. -/
theorem norm_dnMap_le :
    ‖dnMap hs₀ hs₁ hΩ hΨ hΨ0‖ ≤ (1 + ‖Ψ‖) * ‖poissonOp hs₀ hs₁ hΩ hΨ hΨ0‖ :=
  (norm_liftQL_le _ _).trans <|
    LinearMap.mkContinuous_norm_le _ (mul_nonneg (by positivity) (norm_nonneg _)) _

/-- **Adjoint relation `(Λ_Ψ)* = Λ_{Ψ*}`**: for all `x, y ∈ X = H^s(E) / H̃^s(Ω)`,
`⟨Λ_{Ψ*} x, y⟩ = ⟨Λ_Ψ y, x⟩`. -/
theorem dnMap_adjoint_eq (x y : ExteriorTraceSpace E s Ω) :
    dnMap hs₀ hs₁ hΩ (opAdjoint_mem_B0Submodule hΨ) (hΨ0.opAdjoint hs₀ hs₁ hΩ hΨ) x y =
      dnMap hs₀ hs₁ hΩ hΨ hΨ0 y x := by
  obtain ⟨f, rfl⟩ := exteriorTraceCLM_surjective s Ω x
  obtain ⟨g, rfl⟩ := exteriorTraceCLM_surjective s Ω y
  let hΨa := opAdjoint_mem_B0Submodule hΨ
  let hΨa0 := hΨ0.opAdjoint hs₀ hs₁ hΩ hΨ
  calc dnMap hs₀ hs₁ hΩ hΨa hΨa0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω g)
      = dnMap hs₀ hs₁ hΩ hΨa hΨa0 (exteriorTraceCLM E s Ω f)
          (exteriorTraceCLM E s Ω (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 g)) := by
          rw [exteriorTraceCLM_poissonOp]
    _ = perturbationFormCLM (opAdjoint Ψ)
          (poissonOp hs₀ hs₁ hΩ hΨa hΨa0 f) (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 g) :=
          dnMap_apply_apply hs₀ hs₁ hΩ hΨa hΨa0 _ _
    _ = perturbationFormCLM Ψ
          (poissonOp hs₀ hs₁ hΩ hΨ hΨ0 g) (poissonOp hs₀ hs₁ hΩ hΨa hΨa0 f) :=
          perturbationFormCLM_opAdjoint Ψ _ _
    _ = dnMap hs₀ hs₁ hΩ hΨ hΨ0 (exteriorTraceCLM E s Ω g)
          (exteriorTraceCLM E s Ω (poissonOp hs₀ hs₁ hΩ hΨa hΨa0 f)) :=
          (dnMap_apply_apply hs₀ hs₁ hΩ hΨ hΨ0 _ _).symm
    _ = dnMap hs₀ hs₁ hΩ hΨ hΨ0 (exteriorTraceCLM E s Ω g) (exteriorTraceCLM E s Ω f) := by
          rw [exteriorTraceCLM_poissonOp]

end DNMapSection

/-- **Alessandrini identity**: for `[Nontrivial E]`, `0 < s < 1`, bounded `Ω`, and
`Ψ₁, Ψ₂ ∈ B₀(H^s, H^{-s})` satisfying `ZeroNotDirichletEigenvalue`, every `f, g ∈ H^s(E)` satisfy
`⟨(Λ_{Ψ₁} - Λ_{Ψ₂}) [f], [g]⟩ = ⟨(Ψ₁ - Ψ₂) P_{Ψ₁} f, P_{Ψ₂*} g⟩`. -/
theorem alessandrini_identity [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Ψ₁ Ψ₂ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hΨ₁ : Ψ₁ ∈ B0Submodule E s) (hΨ₁0 : ZeroNotDirichletEigenvalue Ω Ψ₁)
    (hΨ₂ : Ψ₂ ∈ B0Submodule E s) (hΨ₂0 : ZeroNotDirichletEigenvalue Ω Ψ₂)
    (f g : RealFracSobolev E s) :
    dnMap hs₀ hs₁ hΩ hΨ₁ hΨ₁0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω g) -
        dnMap hs₀ hs₁ hΩ hΨ₂ hΨ₂0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω g) =
      (Ψ₁ - Ψ₂) (poissonOp hs₀ hs₁ hΩ hΨ₁ hΨ₁0 f)
        (poissonOp hs₀ hs₁ hΩ (opAdjoint_mem_B0Submodule hΨ₂)
          (hΨ₂0.opAdjoint hs₀ hs₁ hΩ hΨ₂) g) := by
  let hΨ₂a := opAdjoint_mem_B0Submodule hΨ₂
  let hΨ₂a0 := hΨ₂0.opAdjoint hs₀ hs₁ hΩ hΨ₂
  set u₁ := poissonOp hs₀ hs₁ hΩ hΨ₁ hΨ₁0 f
  set u₂ := poissonOp hs₀ hs₁ hΩ hΨ₂a hΨ₂a0 g
  calc dnMap hs₀ hs₁ hΩ hΨ₁ hΨ₁0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω g) -
          dnMap hs₀ hs₁ hΩ hΨ₂ hΨ₂0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω g)
      = dnMap hs₀ hs₁ hΩ hΨ₁ hΨ₁0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω u₂) -
          dnMap hs₀ hs₁ hΩ hΨ₂ hΨ₂0 (exteriorTraceCLM E s Ω u₁) (exteriorTraceCLM E s Ω g) := by
          rw [exteriorTraceCLM_poissonOp, exteriorTraceCLM_poissonOp]
    _ = dnMap hs₀ hs₁ hΩ hΨ₁ hΨ₁0 (exteriorTraceCLM E s Ω f) (exteriorTraceCLM E s Ω u₂) -
          dnMap hs₀ hs₁ hΩ hΨ₂a hΨ₂a0 (exteriorTraceCLM E s Ω g) (exteriorTraceCLM E s Ω u₁) := by
          rw [dnMap_adjoint_eq hs₀ hs₁ hΩ hΨ₂ hΨ₂0]
    _ = perturbationFormCLM Ψ₁ u₁ u₂ - perturbationFormCLM (opAdjoint Ψ₂) u₂ u₁ := by
          rw [dnMap_apply_apply, dnMap_apply_apply]
    _ = (u₁.fracDirichletForm u₂ + Ψ₁ u₁ u₂) -
          (u₂.fracDirichletForm u₁ + opAdjoint Ψ₂ u₂ u₁) := by
          rw [perturbationFormCLM_apply, perturbationFormCLM_apply]
    _ = (Ψ₁ - Ψ₂) u₁ u₂ := by
          rw [fracDirichletForm_symm u₂ u₁, opAdjoint_apply, sub_apply, sub_apply]
          ring

end PoissonDNAndAlessandrini

end Papers.arxiv_2110_11063
