module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FreeProbability.STransform
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof
public import Papers.arxiv_2107_01352.Estimators
public import Papers.arxiv_2107_01352.SandwichModel
public import Papers.arxiv_2107_01352.Transforms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generalized Marchenko--Pastur Equations and Isotropic Specialization

Formalization of Section III.D, the matrix resolvent identities of Section IV.A, and Appendix A of
Z. Burda and A. Jarosz, *"Cleaning large-dimensional covariance matrices for correlated samples"*
(`arXiv:2107.01352`, DOI `10.1103/PhysRevE.105.034136`), under standard Lean axioms.

## Main declarations

* Appendix A (Eq. (64)): `sSeries_freePoisson_wishart`, `sSeries_rect_formal`,
  `sSeries_sandwich_appendixA`, `sSeries_sandwich_appendixA_of_rect`.
* Analytic Marchenko--Pastur & subordination (Eq. (38)--Eq. (40)):
  `hasCompactNonzeroMean_marchenkoPasturMeasure`, `eventually_sTransform_marchenkoPasturMeasure`,
  `mpSubordZ`, `mp_scalar_one_iff_subordZ`, `scalarMTransform_mpSubordZ_of_mp_scalar_one`,
  `eventually_scalarMTransform_mpSubordZ_of_sTransform_eq`, `mpSubord_iff_paulSilverstein`,
  `silverstein_single_eq_of_paulSilverstein`.
* Isotropic specialization & bulk density (Eq. (41)): `isotropic_mp_quadratic_iff`,
  `isotropic_mp_quadratic_erratum_counterexample`, `mpBoundaryM`,
  `sokhotski_mpBoundaryM_eq_marchenkoPasturDensity`.
* Matrix generalized Marchenko--Pastur (Eq. (42), Eq. (46)):
  `finiteMTransform_eq_of_matrixMTransform_eq`, `mpDetResolvent`,
  `matrixResolvent_eq_mpDetResolvent`, `dotProduct_star_mpDetResolvent_mulVec`,
  `dotProduct_star_matrixResolvent_of_matrixMTransform_eq`, `exists_matrixMTransform_eq_witness`.
* Uncorrelated finite-$N$ random-matrix bridge ($A = \mathbb{I}_T$):
  `sampleEstimator_sandwichData_one`, `scalarMTransform_generalizedMarchenkoPasturMeasure_subord`,
  `sandwichData_one_tendsto_ae_generalizedMarchenkoPastur`,
  `tendsto_integral_finiteMTransform_sandwichData_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.01352`), Section III.D
(lines 282–323), Section IV.A (Eq. (46), lines 344–347), and Appendix A (lines 677–699).

## Formalization Notes

* Section III.D, line 310 (`arXiv:2107.01352`): prints $q m^2 + m (1 + q - z^2) + 1 = 0$ with
  $z^2$ instead of $z$. Substituting $Z = z / (1 + q m)$ into $m_C(Z) = 1 / (Z - 1)$ yields
  $q m^2 + m (1 + q - z) + 1 = 0$, recovering Eq. (41) (`isotropic_mp_quadratic_iff`,
  `isotropic_mp_quadratic_erratum_counterexample`).
* Cited random-matrix assumptions (`[V, BJW, BBP, JNPWZ]`): for uncorrelated samples
  ($A = \mathbb{I}_T$), `sandwichData_one_tendsto_ae_generalizedMarchenkoPastur` and
  `scalarMTransform_generalizedMarchenkoPasturMeasure_subord` derive almost-sure bulk spectral
  convergence and the scalar generalized Marchenko--Pastur subordination equation directly from
  finite-$N$ random sandwich matrices via `PaperLib`'s Silverstein resolvent proof. For general
  correlated samples ($A \neq \mathbb{I}_T$), asymptotic freeness and the matrix deterministic
  equivalent $M_E(z) = M_C(Z)$ are cited rather than proved in `main.tex` and accordingly enter as
  explicit hypotheses in `sSeries_sandwich_appendixA_of_rect` and
  `dotProduct_star_matrixResolvent_of_matrixMTransform_eq`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix MatrixOrder NNReal PowerSeries Real
  Topology

namespace Papers.arxiv_2107_01352

/-! ### 1. Appendix A Free-Product Synthesis and Analytic Marchenko--Pastur S-Transform -/

/-- Formal Voiculescu $S$-series of a standardized free-Poisson / Wishart element with rate $r$,
jump size $q$, and unit mean $r q = 1$: $S_W(X) = (1 + q X)^{-1}$. -/
theorem sSeries_freePoisson_wishart {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    {φ : A →ₗ[R] R} {w : A} {r q : R} (hw : TauCeti.IsFreePoisson φ w r q) (hq : IsUnit q)
    (hrq : r * q = 1) : TauCeti.sSeries φ w (by rw [hw.apply_self, hrq]; exact isUnit_one) =
      PowerSeries.invOfUnit (1 + PowerSeries.C q * PowerSeries.X) 1 := by
  have hr : IsUnit r := ⟨⟨r, q, hrq, by rw [mul_comm, hrq]⟩, rfl⟩
  have hr_inv : Ring.inverse q = r := by
    rw [← one_mul (Ring.inverse q), ← hrq, mul_assoc, Ring.mul_inverse_cancel q hq, mul_one]
  have hs : TauCeti.sSeries φ w (by rw [hw.apply_self, hrq]; exact isUnit_one) =
      PowerSeries.C r * PowerSeries.invOfUnit (PowerSeries.C r + PowerSeries.X) hr.unit := by
    simpa [hr_inv] using hw.sSeries_eq hr hq
  have hcr : (1 + PowerSeries.C q * PowerSeries.X) * PowerSeries.C r =
      PowerSeries.C r + PowerSeries.X := by
    rw [add_mul, one_mul, mul_assoc, mul_comm PowerSeries.X, ← mul_assoc, ← map_mul,
      mul_comm q r, hrq, map_one, one_mul]
  have h1q : (1 + PowerSeries.C q * PowerSeries.X) *
      (PowerSeries.C r * PowerSeries.invOfUnit (PowerSeries.C r + PowerSeries.X) hr.unit) = 1 := by
    rw [← mul_assoc, hcr, mul_comm, PowerSeries.invOfUnit_mul _ hr.unit (by simp)]
  have hinv := PowerSeries.invOfUnit_mul (1 + PowerSeries.C q * PowerSeries.X) 1 (by simp)
  have hlhs := congrArg (PowerSeries.invOfUnit (1 + PowerSeries.C q * PowerSeries.X) 1 * ·) h1q
  rw [← mul_assoc, hinv, one_mul, mul_one] at hlhs; exact hs.trans hlhs

/-- Field specialization of `sSeries_freePoisson_wishart` for rate $q^{-1}$ and jump size $q$. -/
theorem sSeries_freePoisson_wishart_field {R A : Type*} [Field R] [Semiring A] [Algebra R A]
    {φ : A →ₗ[R] R} {w : A} {q : R} (hw : TauCeti.IsFreePoisson φ w q⁻¹ q) (hq : q ≠ 0) :
    TauCeti.sSeries φ w (by rw [hw.apply_self, inv_mul_cancel₀ hq]; exact isUnit_one) =
      PowerSeries.invOfUnit (1 + PowerSeries.C q * PowerSeries.X) 1 :=
  sSeries_freePoisson_wishart hw (Ne.isUnit hq) (inv_mul_cancel₀ hq)

/-- First moment unit propagation under rectangular scaling $M_b - 1 = q (M_a - 1)$. -/
theorem isUnit_of_momentSeries_rect {R A B : Type*} [CommRing R] [Monoid A] [Monoid B]
    {φ : A → R} {ψ : B → R} {a : A} {b : B} {q : R} (ha : IsUnit (φ a)) (hq : IsUnit q)
    (hmom : TauCeti.momentSeries ψ b - 1 = PowerSeries.C q * (TauCeti.momentSeries φ a - 1)) :
    IsUnit (ψ b) := by
  have h1 := congrArg (PowerSeries.coeff 1) hmom
  simp only [map_sub, TauCeti.coeff_momentSeries, pow_one, PowerSeries.coeff_C_mul] at h1
  have h0 : PowerSeries.coeff (R := R) 1 1 = 0 := by simp
  rw [h0, sub_zero, sub_zero] at h1; rw [h1]; exact hq.mul ha

/-- Formal rectangular scaling law for Voiculescu's $S$-series: if $M_b - 1 = q (M_a - 1)$, then
$(1 + q X) S_a(X) = q (1 + X) S_b(q X)$. -/
theorem sSeries_rect_formal {R A B : Type*} [CommRing R] [Monoid A] [Monoid B] {φ : A → R}
    {ψ : B → R} {a : A} {b : B} {q : R} (hφ : φ 1 = 1) (hψ : ψ 1 = 1) (ha : IsUnit (φ a))
    (hq : IsUnit q) (hmom : TauCeti.momentSeries ψ b - 1 =
      PowerSeries.C q * (TauCeti.momentSeries φ a - 1)) :
    (1 + PowerSeries.C q * PowerSeries.X) * TauCeti.sSeries φ a ha = PowerSeries.C q *
      (1 + PowerSeries.X) * (TauCeti.sSeries ψ b (isUnit_of_momentSeries_rect ha hq hmom)).subst
        (PowerSeries.C q * PowerSeries.X) := by
  let hb := isUnit_of_momentSeries_rect ha hq hmom
  let Fa := TauCeti.momentSeries φ a - 1; let Fb := TauCeti.momentSeries ψ b - 1
  have hFa0 : PowerSeries.constantCoeff Fa = 0 := by simp [Fa, hφ]
  have hFb0 : PowerSeries.constantCoeff Fb = 0 := by simp [Fb, hψ]
  let Ia := Fa.substInvOfIsUnit (TauCeti.isUnit_coeff_one_momentSeries_sub_one φ a ha)
  let Ib := Fb.substInvOfIsUnit (TauCeti.isUnit_coeff_one_momentSeries_sub_one ψ b hb)
  have hIa_sub : PowerSeries.HasSubst Ia := .substInvOfIsUnit _ _
  have hqX_sub : PowerSeries.HasSubst (PowerSeries.C q * PowerSeries.X) :=
    .of_constantCoeff_zero' (by simp)
  have hFb_Ia : Fb.subst Ia = PowerSeries.C q * PowerSeries.X := by
    rw [show Fb = PowerSeries.C q * Fa from hmom, PowerSeries.subst_mul hIa_sub,
      PowerSeries.subst_C, ← PowerSeries.C_apply, Fa.subst_substInvOfIsUnit_right hFa0]
  have hIb_eq : Ib.subst (PowerSeries.C q * PowerSeries.X) = Ia := by
    rw [← hFb_Ia, ← PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hFb0) hIa_sub,
      Fb.subst_substInvOfIsUnit_left hFb0, PowerSeries.subst_X hIa_sub]
  have hSb_subst : (PowerSeries.C q * PowerSeries.X) *
      (TauCeti.sSeries ψ b hb).subst (PowerSeries.C q * PowerSeries.X) =
      (1 + PowerSeries.C q * PowerSeries.X) * Ia := by
    have hmul := congrArg (PowerSeries.subst (PowerSeries.C q * PowerSeries.X))
      (TauCeti.X_mul_sSeries ψ b hb)
    rw [PowerSeries.subst_mul hqX_sub, PowerSeries.subst_X hqX_sub, PowerSeries.subst_mul hqX_sub,
      PowerSeries.subst_add hqX_sub, PowerSeries.subst_one, PowerSeries.subst_X hqX_sub] at hmul
    exact hmul.trans (congrArg _ hIb_eq)
  apply PowerSeries.X_mul_injective
  calc PowerSeries.X * ((1 + PowerSeries.C q * PowerSeries.X) * TauCeti.sSeries φ a ha)
      = (1 + PowerSeries.C q * PowerSeries.X) * (PowerSeries.X * TauCeti.sSeries φ a ha) := by ring
    _ = (1 + PowerSeries.X) * ((1 + PowerSeries.C q * PowerSeries.X) * Ia) := by
          rw [TauCeti.X_mul_sSeries φ a ha]; ring
    _ = PowerSeries.X * (PowerSeries.C q * (1 + PowerSeries.X) *
          (TauCeti.sSeries ψ b hb).subst (PowerSeries.C q * PowerSeries.X)) := by
          rw [← hSb_subst]; ring

/-- Formal Appendix A product identity for a tracial free sandwich `s * xAx * s` (`s ^ 2 = c`). -/
theorem sSeries_sandwich_appendixA {R A A_T ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Monoid A_T] {φ : A →ₗ[R] R} {ψ : A_T → R} (htr : ∀ x y : A, φ (x * y) = φ (y * x))
    (hφ : φ 1 = 1) {B : ι → Subalgebra R A} (hfree : TauCeti.IsFreelyIndependent φ B)
    {i j : ι} (hij : i ≠ j) {s c xAx w : A} {a : A_T} {r q : R} (hs : s ^ 2 = c)
    (hc : c ∈ B i) (hxAx : xAx ∈ B j) (hc_unit : IsUnit (φ c)) (hxAx_unit : IsUnit (φ xAx))
    (ha_unit : IsUnit (ψ a)) (hw : TauCeti.IsFreePoisson φ w r q) (hq : IsUnit q)
    (hrq : r * q = 1) (hxAx_prod : TauCeti.sSeries φ xAx hxAx_unit =
      (TauCeti.sSeries ψ a ha_unit).subst (PowerSeries.C q * PowerSeries.X) *
        TauCeti.sSeries φ w (by rw [hw.apply_self, hrq]; exact isUnit_one)) :
    TauCeti.sSeries φ (s * xAx * s) (by
        rw [mul_assoc, htr s (xAx * s), mul_assoc xAx s s, ← sq, hs, htr xAx c,
          hfree.apply_mul_of_ne hφ hij hc hxAx]; exact hc_unit.mul hxAx_unit) =
      TauCeti.sSeries φ c hc_unit * (TauCeti.sSeries ψ a ha_unit).subst
        (PowerSeries.C q * PowerSeries.X) *
        PowerSeries.invOfUnit (1 + PowerSeries.C q * PowerSeries.X) 1 := by
  rw [sSeries_sandwich_of_sq_eq htr hφ hfree hij hs hc hxAx hc_unit hxAx_unit,
    hxAx_prod, sSeries_freePoisson_wishart hw hq hrq, mul_assoc]

/-- Complete formal Appendix A derivation from rectangular scaling and free independence:
$S_{s xAx s}(X) = S_c(X) S_a(q X) (1 + q X)^{-1}$. -/
theorem sSeries_sandwich_appendixA_of_rect {R A A_T ι ι' : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Ring A_T] [Algebra R A_T] {φ : A →ₗ[R] R} {ψ : A_T →ₗ[R] R}
    (htr : ∀ x y : A, φ (x * y) = φ (y * x)) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {B : ι → Subalgebra R A} (hfree : TauCeti.IsFreelyIndependent φ B)
    {B' : ι' → Subalgebra R A_T} (hfree' : TauCeti.IsFreelyIndependent ψ B')
    {i j : ι} (hij : i ≠ j) {i' j' : ι'} (hij' : i' ≠ j') {s c xAx w : A} {xTx a : A_T}
    {r q : R} (hs : s ^ 2 = c) (hc : c ∈ B i) (hxAx : xAx ∈ B j) (hxTx : xTx ∈ B' i')
    (ha : a ∈ B' j') (hc_unit : IsUnit (φ c)) (hxAx_unit : IsUnit (φ xAx))
    (ha_unit : IsUnit (ψ a)) (hw : TauCeti.IsFreePoisson φ w r q) (hq : IsUnit q)
    (hrq : r * q = 1) (hmom_ax : TauCeti.momentSeries ψ (xTx * a) - 1 =
      PowerSeries.C q * (TauCeti.momentSeries φ xAx - 1))
    (hmom_w : TauCeti.momentSeries ψ xTx - 1 = PowerSeries.C q * (TauCeti.momentSeries φ w - 1)) :
    TauCeti.sSeries φ (s * xAx * s) (by
        rw [mul_assoc, htr s (xAx * s), mul_assoc xAx s s, ← sq, hs, htr xAx c,
          hfree.apply_mul_of_ne hφ hij hc hxAx]; exact hc_unit.mul hxAx_unit) =
      TauCeti.sSeries φ c hc_unit * (TauCeti.sSeries ψ a ha_unit).subst
        (PowerSeries.C q * PowerSeries.X) *
        PowerSeries.invOfUnit (1 + PowerSeries.C q * PowerSeries.X) 1 := by
  have hw_mean : IsUnit (φ w) := by rw [hw.apply_self, hrq]; exact isUnit_one
  let hxTx_unit := isUnit_of_momentSeries_rect hw_mean hq hmom_w
  have hrect_ax := sSeries_rect_formal hφ hψ hxAx_unit hq hmom_ax
  have hrect_w := sSeries_rect_formal hφ hψ hw_mean hq hmom_w
  have hmult' := hfree'.sSeries_mul_s_transform hψ hij' hxTx ha hxTx_unit ha_unit
  have hqX_sub : PowerSeries.HasSubst (PowerSeries.C q * PowerSeries.X) :=
    .of_constantCoeff_zero' (by simp)
  have hsubst : (1 + PowerSeries.C q * PowerSeries.X) * TauCeti.sSeries φ xAx hxAx_unit =
      (1 + PowerSeries.C q * PowerSeries.X) * ((TauCeti.sSeries ψ a ha_unit).subst
        (PowerSeries.C q * PowerSeries.X) * TauCeti.sSeries φ w hw_mean) := by
    calc (1 + PowerSeries.C q * PowerSeries.X) * TauCeti.sSeries φ xAx hxAx_unit
        = (PowerSeries.C q * (1 + PowerSeries.X) *
            (TauCeti.sSeries ψ xTx hxTx_unit).subst (PowerSeries.C q * PowerSeries.X)) *
            (TauCeti.sSeries ψ a ha_unit).subst (PowerSeries.C q * PowerSeries.X) := by
          rw [hrect_ax, show TauCeti.sSeries (⇑ψ) (xTx * a) _ =
            TauCeti.sSeries (⇑ψ) xTx hxTx_unit * TauCeti.sSeries (⇑ψ) a ha_unit from hmult',
            PowerSeries.subst_mul hqX_sub]; ring
      _ = (1 + PowerSeries.C q * PowerSeries.X) * ((TauCeti.sSeries ψ a ha_unit).subst
            (PowerSeries.C q * PowerSeries.X) * TauCeti.sSeries φ w hw_mean) := by
          rw [← hrect_w]; ring
  have hinv := PowerSeries.invOfUnit_mul (1 + PowerSeries.C q * PowerSeries.X) 1 (by simp)
  have hxAx_prod : TauCeti.sSeries φ xAx hxAx_unit = (TauCeti.sSeries ψ a ha_unit).subst
      (PowerSeries.C q * PowerSeries.X) * TauCeti.sSeries φ w hw_mean := by
    have hmul := congrArg (PowerSeries.invOfUnit (1 + PowerSeries.C q * PowerSeries.X) 1 * ·) hsubst
    rwa [← mul_assoc, hinv, one_mul, ← mul_assoc, ← mul_assoc, hinv, one_mul] at hmul
  exact sSeries_sandwich_appendixA htr hφ hfree hij hs hc hxAx hc_unit hxAx_unit ha_unit hw hq hrq
    hxAx_prod

/-- For `0 ≤ q`, the first moment of `ProbabilityTheory.marchenkoPasturMeasure q` equals `1`. -/
theorem measureMoment_one_marchenkoPasturMeasure {q : ℝ} (hq : 0 ≤ q) :
    measureMoment (ProbabilityTheory.marchenkoPasturMeasure q) 1 = 1 := by
  rw [measureMoment_def]
  simpa only [pow_one] using ProbabilityTheory.integral_id_marchenkoPasturMeasure hq

/-- For `0 < q`, `ProbabilityTheory.marchenkoPasturMeasure q` has compact support and nonzero mean.
-/
theorem hasCompactNonzeroMean_marchenkoPasturMeasure {q : ℝ} (hq : 0 < q) :
    HasCompactNonzeroMean (ProbabilityTheory.marchenkoPasturMeasure q) := by
  have := ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hq.le
  rw [hasCompactNonzeroMean_iff]
  refine ⟨inferInstance, ⟨ProbabilityTheory.marchenkoPasturUpperEdge q,
    (ProbabilityTheory.marchenkoPasturUpperEdge_pos q).le,
    (ProbabilityTheory.support_marchenkoPasturMeasure_subset q).trans fun x hx ↦
      ⟨by linarith [(ProbabilityTheory.marchenkoPasturUpperEdge_pos q).le, hx.1], hx.2⟩⟩,
    by rw [measureMoment_one_marchenkoPasturMeasure hq.le]; exact one_ne_zero⟩

/-- Left compositional functional identity for `psiTransform` of the Marchenko--Pastur law on
`‖u‖ * a_+(q) < 1`: `u (1 + ψ(u)) (1 + q ψ(u)) = ψ(u)`. -/
theorem psiTransform_marchenkoPasturMeasure_eq_self_mul {q : ℝ} (hq : 0 < q) {u : ℂ}
    (hu : ‖u‖ * ProbabilityTheory.marchenkoPasturUpperEdge q < 1) :
    u * ((1 + psiTransform (ProbabilityTheory.marchenkoPasturMeasure q) u) *
        (1 + (q : ℂ) * psiTransform (ProbabilityTheory.marchenkoPasturMeasure q) u)) =
      psiTransform (ProbabilityTheory.marchenkoPasturMeasure q) u := by
  by_cases hu0 : u = 0
  · subst hu0; simp [psiTransform_zero]
  · set ρ := ProbabilityTheory.marchenkoPasturMeasure q; let y : ℝ≥0 := ⟨q, hq.le⟩
    have hρ_prob := ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hq.le
    have ha_pos := ProbabilityTheory.marchenkoPasturUpperEdge_pos q
    have hinv_gt : ProbabilityTheory.marchenkoPasturUpperEdge q < ‖u⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ ha_pos (norm_pos_iff.mpr hu0)]
      simpa [one_div] using (lt_div_iff₀ ha_pos).mpr hu
    have hnotMem : u⁻¹ ∉ ((↑) : ℝ → ℂ) '' (TauCeti.Probability.marchenkoPastur y).support := by
      rintro ⟨x, hx, hxeq⟩
      have hx_sub := ProbabilityTheory.support_marchenkoPasturMeasure_subset q
      rw [ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hq.le] at hx_sub
      have hnorm_x : ‖(x : ℂ)‖ ≤ ProbabilityTheory.marchenkoPasturUpperEdge q := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx_sub hx).1]; exact (hx_sub hx).2
      rw [hxeq] at hnorm_x; linarith
    have hquad :=
      TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero (y := y) hnotMem
    have hint_res : Integrable (resolvent (R := ℝ) u⁻¹) ρ := integrable_resolvent (by
      change u⁻¹ ∉ algebraMap ℝ ℂ '' (ProbabilityTheory.marchenkoPasturMeasure q).support
      rw [ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hq.le]
      simpa [Complex.coe_algebraMap] using hnotMem)
    have hae_eq : (fun x : ℝ ↦ (u * (x : ℂ)) / (1 - u * (x : ℂ))) =ᵐ[ρ]
        fun x : ℝ ↦ -u⁻¹ * resolvent (R := ℝ) u⁻¹ x - 1 := by
      filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure q] with x hx
      have hnorm_x : ‖(x : ℂ)‖ ≤ ProbabilityTheory.marchenkoPasturUpperEdge q := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
      have hxu : (x : ℂ) - u⁻¹ ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hnorm_x; linarith
      have h1ux : 1 - u * (x : ℂ) ≠ 0 := fun h0 ↦ hxu (by
        calc (x : ℂ) - u⁻¹ = -u⁻¹ * (1 - u * (x : ℂ)) := by field_simp [hu0]; ring
          _ = 0 := by rw [h0, mul_zero])
      rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap,
        show (x : ℂ) - u⁻¹ = -((1 - u * (x : ℂ)) * u⁻¹) by field_simp [hu0]; ring]
      field_simp [hu0, h1ux]; ring
    have hpsi_eq : psiTransform ρ u =
        -u⁻¹ * resolventTransform (TauCeti.Probability.marchenkoPastur y) u⁻¹ - 1 := by
      rw [psiTransform_def, integral_congr_ae hae_eq,
        integral_sub (hint_res.const_mul (-u⁻¹)) (integrable_const 1), integral_const_mul,
        integral_const, probReal_univ, one_smul, ← resolventTransform_apply,
        show ρ = TauCeti.Probability.marchenkoPastur y from
          ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hq.le]
    set mR := resolventTransform (TauCeti.Probability.marchenkoPastur y) u⁻¹
    have hmR : mR = -(1 + psiTransform ρ u) * u := by rw [hpsi_eq]; field_simp [hu0]; ring
    have hyc : ((y : ℝ) : ℂ) = (q : ℂ) := rfl
    have hq' : (q : ℂ) * u⁻¹ * (mR * mR) + (u⁻¹ + (q : ℂ) - 1) * mR + 1 = 0 := by
      simpa only [hyc] using hquad
    rw [hmR] at hq'; exact sub_eq_zero.mp (by rw [← hq']; field_simp [hu0]; ring)

/-- Closed-form $\chi$-transform of `ProbabilityTheory.marchenkoPasturMeasure q` near `0` (`0 < q`).
-/
theorem eventually_chiTransform_marchenkoPasturMeasure {q : ℝ} (hq : 0 < q) :
    ∀ᶠ w in 𝓝 (0 : ℂ), chiTransform (ProbabilityTheory.marchenkoPasturMeasure q) w =
      w / ((1 + w) * (1 + (q : ℂ) * w)) := by
  set ρ := ProbabilityTheory.marchenkoPasturMeasure q
  have hρ := hasCompactNonzeroMean_marchenkoPasturMeasure hq
  obtain ⟨_, ⟨R, hR, hRsupp⟩, _⟩ := (hasCompactNonzeroMean_iff ρ).mp hρ
  have ha_pos := ProbabilityTheory.marchenkoPasturUpperEdge_pos q
  have hball : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖ * ProbabilityTheory.marchenkoPasturUpperEdge q < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr ha_pos)] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    simpa [inv_mul_cancel₀ ha_pos.ne'] using mul_lt_mul_of_pos_right hu ha_pos
  have hcont_psi : ContinuousAt (psiTransform ρ) 0 :=
    (hasStrictDerivAt_psiTransform_zero ⟨R, hR, hRsupp⟩).hasDerivAt.continuousAt
  have h1psi : ∀ᶠ u in 𝓝 (0 : ℂ), 1 + psiTransform ρ u ≠ 0 :=
    (continuousAt_const.add hcont_psi).eventually_ne (by simp [psiTransform_zero])
  have h1qpsi : ∀ᶠ u in 𝓝 (0 : ℂ), 1 + (q : ℂ) * psiTransform ρ u ≠ 0 :=
    (continuousAt_const.add (continuousAt_const.mul hcont_psi)).eventually_ne
      (by simp [psiTransform_zero])
  let k : ℂ → ℂ := fun w ↦ w / ((1 + w) * (1 + (q : ℂ) * w))
  have hleft : ∀ᶠ u in 𝓝 (0 : ℂ), k (psiTransform ρ u) = u := by
    filter_upwards [hball, h1psi, h1qpsi] with u hu h1 h2
    dsimp only [k]; rw [div_eq_iff (mul_ne_zero h1 h2)]
    exact (psiTransform_marchenkoPasturMeasure_eq_self_mul hq hu).symm
  exact (eventually_eq_chiTransform_of_left_inv hρ (k := k) hleft).mono fun _ hw ↦ hw.symm

/-- Closed-form analytic $S$-transform of `ProbabilityTheory.marchenkoPasturMeasure q` near `0`. -/
theorem eventually_sTransform_marchenkoPasturMeasure {q : ℝ} (hq : 0 < q) :
    ∀ᶠ w in 𝓝 (0 : ℂ), sTransform (ProbabilityTheory.marchenkoPasturMeasure q) w =
      (1 + (q : ℂ) * w)⁻¹ := by
  have h1w : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 + w) 0).eventually_ne (by simp)
  have h1qw : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + (q : ℂ) * w ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 + (q : ℂ) * w) 0).eventually_ne (by simp)
  filter_upwards [eventually_chiTransform_marchenkoPasturMeasure hq, h1w, h1qw] with w hχ hw1 hqw
  by_cases hw0 : w = 0
  · subst hw0
    rw [sTransform_zero (hasCompactNonzeroMean_marchenkoPasturMeasure hq),
      measureMoment_one_marchenkoPasturMeasure hq.le]
    simp
  · rw [sTransform_of_ne_zero _ hw0, hχ]; field_simp [hw0, hw1, hqw]

/-! ### 2. Subordination Variable, Equivalences, and Paul--Silverstein Coupled System -/

/-- Subordinated complex spectral parameter $Z(z) = z\,\chi_A(q m) / (q m)$. -/
def mpSubordZ (χ_A : ℂ → ℂ) (q : ℝ) (z m : ℂ) : ℂ := z * (χ_A ((q : ℂ) * m) / ((q : ℂ) * m))
theorem mpSubordZ_def (χ_A : ℂ → ℂ) (q : ℝ) (z m : ℂ) :
    mpSubordZ χ_A q z m = z * (χ_A ((q : ℂ) * m) / ((q : ℂ) * m)) := by rw [mpSubordZ]
@[simp, grind =] theorem mpSubordZ_apply (χ_A : ℂ → ℂ) (q : ℝ) (z m : ℂ) :
    mpSubordZ χ_A q z m = z * (χ_A ((q : ℂ) * m) / ((q : ℂ) * m)) := by rw [mpSubordZ_def]

/-- Equivalent $S$-transform expression $Z(z) = z \frac{S_A(q m)}{1 + q m}$. -/
theorem mpSubordZ_eq_sTransform (ρ_A : Measure ℝ) {q : ℝ} {z m : ℂ} (hqm0 : (q : ℂ) * m ≠ 0)
    (hqm1 : (q : ℂ) * m ≠ -1) : mpSubordZ (chiTransform ρ_A) q z m =
      z * (sTransform ρ_A ((q : ℂ) * m) / (1 + (q : ℂ) * m)) := by
  rw [mpSubordZ_apply, chiTransform_div_self ρ_A hqm0 hqm1]

/-- Exact equivalence between the scalar $S$-transform MP equation and $Z = \chi_C(m)^{-1}$. -/
theorem mp_scalar_one_iff_subordZ {ρ_E ρ_C ρ_A : Measure ℝ} {q : ℝ} {z m : ℂ}
    (hm0 : m ≠ 0) (hm1 : m ≠ -1) (hqm0 : (q : ℂ) * m ≠ 0) (hqm1 : (q : ℂ) * m ≠ -1)
    (hz : z ≠ 0) (hchiE : chiTransform ρ_E m = z⁻¹) (hchiC0 : chiTransform ρ_C m ≠ 0) :
    sTransform ρ_E m = sTransform ρ_C m * sTransform ρ_A ((q : ℂ) * m) / (1 + (q : ℂ) * m) ↔
      mpSubordZ (chiTransform ρ_A) q z m = (chiTransform ρ_C m)⁻¹ := by
  have h1m : 1 + m ≠ 0 := fun h ↦ hm1 (eq_neg_of_add_eq_zero_right h)
  rw [sTransform_of_ne_zero ρ_E hm0, sTransform_of_ne_zero ρ_C hm0, hchiE, mul_div_assoc,
    ← chiTransform_div_self ρ_A hqm0 hqm1, mul_assoc, mul_right_inj' (div_ne_zero h1m hm0)]
  constructor
  · intro h; rw [mpSubordZ_apply]; apply eq_inv_of_mul_eq_one_left
    calc z * (chiTransform ρ_A ((q : ℂ) * m) / ((q : ℂ) * m)) * chiTransform ρ_C m
        = z * (chiTransform ρ_C m * (chiTransform ρ_A ((q : ℂ) * m) / ((q : ℂ) * m))) := by ring
      _ = z * z⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hz
  · intro h
    calc z⁻¹ = z⁻¹ * (mpSubordZ (chiTransform ρ_A) q z m * chiTransform ρ_C m) := by
          rw [h, inv_mul_cancel₀ hchiC0, mul_one]
      _ = chiTransform ρ_C m * (chiTransform ρ_A ((q : ℂ) * m) / ((q : ℂ) * m)) := by
          rw [mpSubordZ_apply, show z⁻¹ * (z * (chiTransform ρ_A ((q : ℂ) * m) / ((q : ℂ) * m)) *
            chiTransform ρ_C m) = (z⁻¹ * z) * (chiTransform ρ_C m *
            (chiTransform ρ_A ((q : ℂ) * m) / ((q : ℂ) * m))) by ring, inv_mul_cancel₀ hz, one_mul]

private lemma mp_scalar_one_implies_subordZ {ρ_E ρ_C ρ_A : Measure ℝ} {q : ℝ} {z m : ℂ}
    (hm0 : m ≠ 0) (hm1 : m ≠ -1) (hqm0 : (q : ℂ) * m ≠ 0) (hqm1 : (q : ℂ) * m ≠ -1)
    (hz : z ≠ 0) (hchiE : chiTransform ρ_E m = z⁻¹)
    (hS : sTransform ρ_E m = sTransform ρ_C m * sTransform ρ_A ((q : ℂ) * m) / (1 + (q : ℂ) * m)) :
    mpSubordZ (chiTransform ρ_A) q z m = (chiTransform ρ_C m)⁻¹ := by
  have h1m : 1 + m ≠ 0 := fun h ↦ hm1 (eq_neg_of_add_eq_zero_right h)
  have hchiC0 : chiTransform ρ_C m ≠ 0 := fun h0 ↦ by
    have hSE : sTransform ρ_E m ≠ 0 := by
      rw [sTransform_of_ne_zero ρ_E hm0, hchiE]
      exact mul_ne_zero (div_ne_zero h1m hm0) (inv_ne_zero hz)
    rw [sTransform_of_ne_zero ρ_C hm0, h0, mul_zero, zero_mul, zero_div] at hS; exact hSE hS
  exact (mp_scalar_one_iff_subordZ hm0 hm1 hqm0 hqm1 hz hchiE hchiC0).mp hS

/-- Pointwise derivation of $m = m_C(Z)$ from the $S$-transform product law. -/
theorem scalarMTransform_mpSubordZ_of_mp_scalar_one {ρ_E ρ_C ρ_A : Measure ℝ} {q : ℝ} {z m : ℂ}
    (hm0 : m ≠ 0) (hm1 : m ≠ -1) (hqm0 : (q : ℂ) * m ≠ 0) (hqm1 : (q : ℂ) * m ≠ -1)
    (hz : z ≠ 0) (hchiE : chiTransform ρ_E m = z⁻¹)
    (hmC_eq : scalarMTransform ρ_C (chiTransform ρ_C m)⁻¹ = m)
    (hS : sTransform ρ_E m = sTransform ρ_C m * sTransform ρ_A ((q : ℂ) * m) / (1 + (q : ℂ) * m)) :
    m = scalarMTransform ρ_C (mpSubordZ (chiTransform ρ_A) q z m) := by
  rw [mp_scalar_one_implies_subordZ hm0 hm1 hqm0 hqm1 hz hchiE hS, hmC_eq]

private lemma psiTransform_eq_scalarMTransform_inv_of_norm_mul_lt {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {R : ℝ} (hR : 0 ≤ R) (hsupp : ρ.support ⊆ Set.Icc (-R) R) {v : ℂ}
    (hv0 : v ≠ 0) (hvR : ‖v‖ * R < 1) : psiTransform ρ v = scalarMTransform ρ v⁻¹ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hR_lt : R < ‖v⁻¹‖ := by
    rw [norm_inv]
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · exact inv_pos.mpr hv_pos
    · rw [lt_inv_comm₀ hR_pos hv_pos]; simpa [one_div] using (lt_div_iff₀ hR_pos).mpr hvR
  rw [psiTransform_eq_tsum hsupp hvR, scalarMTransform_eq_tsum hR hsupp hR_lt]
  refine tsum_congr fun k ↦ ?_
  rw [inv_pow, inv_inv]

private lemma eventually_ne_zero_of_hasStrictDerivAt {f : ℂ → ℂ} {d : ℂ}
    (hf : HasStrictDerivAt f d 0) (hf0 : f 0 = 0) (hd : d ≠ 0) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), f u ≠ 0 := by
  have hslope := hf.hasDerivAt.tendsto_slope_zero
  simp only [zero_add, sub_zero, hf0, smul_eq_mul] at hslope
  filter_upwards [hslope.eventually_ne hd] with u hu hfu
  exact hu (by rw [hfu, mul_zero])

/-- **Unconditional germ derivation of the scalar generalized Marchenko--Pastur equation**
(Eq. (39) from Eq. (38)): for compactly supported probability
measures $\rho_E, \rho_C$ with nonzero first moments (`HasCompactNonzeroMean`) and $q \neq 0$, the
germs of $\chi_{\rho_E}$ and $\chi_{\rho_C}$ near $0$ automatically discharge inversion, so the
$S$-transform product law near $0$ implies $m_E(z) = m_C(Z(z))$ for $z = u^{-1}$ near $\infty$. -/
theorem eventually_scalarMTransform_mpSubordZ_of_sTransform_eq {ρ_E ρ_C ρ_A : Measure ℝ}
    [IsProbabilityMeasure ρ_E] [IsProbabilityMeasure ρ_C]
    (hρ_E : HasCompactNonzeroMean ρ_E) (hρ_C : HasCompactNonzeroMean ρ_C) {q : ℝ} (hq : q ≠ 0)
    (hS : ∀ᶠ w in 𝓝 (0 : ℂ),
      sTransform ρ_E w = sTransform ρ_C w * sTransform ρ_A ((q : ℂ) * w) / (1 + (q : ℂ) * w)) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      let z : ℂ := u⁻¹
      let m : ℂ := scalarMTransform ρ_E z
      m = scalarMTransform ρ_C (mpSubordZ (chiTransform ρ_A) q z m) := by
  obtain ⟨_, ⟨R_E, hR_E, hsupp_E⟩, hm1_E⟩ := (hasCompactNonzeroMean_iff ρ_E).mp hρ_E
  obtain ⟨_, ⟨R_C, hR_C, hsupp_C⟩, hm1_C⟩ := (hasCompactNonzeroMean_iff ρ_C).mp hρ_C
  have hderiv_psiE := hasStrictDerivAt_psiTransform_zero ⟨R_E, hR_E, hsupp_E⟩
  have hcont_psiE : ContinuousAt (psiTransform ρ_E) 0 := hderiv_psiE.hasDerivAt.continuousAt
  have hderiv_chiC := hasStrictDerivAt_chiTransform_zero hρ_C
  have hcont_chiC : ContinuousAt (chiTransform ρ_C) 0 := hderiv_chiC.hasDerivAt.continuousAt
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hu_ballE : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖ * R_E < 1 :=
    (continuous_norm.continuousAt.mul continuousAt_const).eventually
      (gt_mem_nhds (by simp))
  have hw_ballC : ∀ᶠ w in 𝓝 (0 : ℂ), ‖chiTransform ρ_C w‖ * R_C < 1 :=
    ((continuous_norm.continuousAt.comp hcont_chiC).mul continuousAt_const).eventually
      (gt_mem_nhds (by simp [chiTransform_zero hρ_C]))
  have hm_ne_neg1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ -1 :=
    continuousAt_id.eventually_ne (by norm_num)
  have hqm_ne_neg1 : ∀ᶠ w in 𝓝 (0 : ℂ), (q : ℂ) * w ≠ -1 :=
    (continuousAt_const.mul continuousAt_id).eventually_ne (by simp)
  have hchiC_ne0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), chiTransform ρ_C w ≠ 0 :=
    eventually_ne_zero_of_hasStrictDerivAt hderiv_chiC (chiTransform_zero hρ_C)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hm1_C))
  have hmC_inv : ∀ᶠ w in 𝓝[≠] (0 : ℂ), scalarMTransform ρ_C (chiTransform ρ_C w)⁻¹ = w := by
    filter_upwards [hchiC_ne0,
      nhdsWithin_le_nhds (hw_ballC.and (eventually_psiTransform_chiTransform hρ_C))]
      with w hw_ne ⟨hw_R, hw_psi⟩
    rw [← psiTransform_eq_scalarMTransform_inv_of_norm_mul_lt hR_C hsupp_C hw_ne hw_R, hw_psi]
  have hpsiE_tendsto : Tendsto (psiTransform ρ_E) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(psiTransform_zero ρ_E ▸ hcont_psiE.tendsto).mono_left
      nhdsWithin_le_nhds, eventually_ne_zero_of_hasStrictDerivAt hderiv_psiE (psiTransform_zero ρ_E)
        (Complex.ofReal_ne_zero.mpr hm1_E)⟩
  have hpsiE_nhds : Tendsto (psiTransform ρ_E) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    hpsiE_tendsto.mono_right nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hu_ballE,
    nhdsWithin_le_nhds (eventually_chiTransform_psiTransform hρ_E),
    hpsiE_tendsto.eventually self_mem_nhdsWithin,
    hpsiE_tendsto.eventually hmC_inv,
    hpsiE_nhds.eventually hm_ne_neg1,
    hpsiE_nhds.eventually hqm_ne_neg1,
    hpsiE_nhds.eventually hS] with u hu0 huR hchi_psi hm0 hmC hm1 hqm1 hSu
  dsimp only
  have hm_eq : scalarMTransform ρ_E u⁻¹ = psiTransform ρ_E u :=
    (psiTransform_eq_scalarMTransform_inv_of_norm_mul_lt hR_E hsupp_E hu0 huR).symm
  rw [hm_eq]
  exact scalarMTransform_mpSubordZ_of_mp_scalar_one hm0 hm1 (mul_ne_zero hqc hm0) hqm1
    (inv_ne_zero hu0) (by simpa using hchi_psi) hmC hSu

/-- Integral characterization of `scalarMTransform ρ_C Z = m` when $\mathrm{Im}\,Z \neq 0$. -/
theorem integral_div_sub_eq_of_scalarMTransform (ρ_C : Measure ℝ) [IsProbabilityMeasure ρ_C]
    {Z m : ℂ} (hZ : Z.im ≠ 0) :
    scalarMTransform ρ_C Z = m ↔ ∫ x : ℝ, (x : ℂ) / (Z - (x : ℂ)) ∂ρ_C = m := by
  rw [scalarMTransform_eq_integral ρ_C hZ]

/-- Integral form $\int \frac{\lambda}{Z - \lambda} d\rho_C(\lambda) = m$ deduced from the
$S$-transform product law at $Z = \mathrm{mpSubordZ}\,\chi_A\,q\,z\,m$. -/
theorem integral_div_sub_mpSubordZ_of_mp_scalar_one {ρ_E ρ_C ρ_A : Measure ℝ}
    [IsProbabilityMeasure ρ_C] {q : ℝ} {z m : ℂ}
    (hm0 : m ≠ 0) (hm1 : m ≠ -1) (hqm0 : (q : ℂ) * m ≠ 0) (hqm1 : (q : ℂ) * m ≠ -1)
    (hz : z ≠ 0) (hchiE : chiTransform ρ_E m = z⁻¹)
    (hmC_eq : scalarMTransform ρ_C (chiTransform ρ_C m)⁻¹ = m)
    (hZ_im : (mpSubordZ (chiTransform ρ_A) q z m).im ≠ 0)
    (hS : sTransform ρ_E m = sTransform ρ_C m * sTransform ρ_A ((q : ℂ) * m) / (1 + (q : ℂ) * m)) :
    ∫ x : ℝ, (x : ℂ) / (mpSubordZ (chiTransform ρ_A) q z m - (x : ℂ)) ∂ρ_C = m :=
  (integral_div_sub_eq_of_scalarMTransform ρ_C hZ_im).mp
    (scalarMTransform_mpSubordZ_of_mp_scalar_one hm0 hm1 hqm0 hqm1 hz hchiE hmC_eq hS).symm

private lemma im_neg_inv_ne_zero {w : ℂ} (hw : w.im ≠ 0) : (-w⁻¹).im ≠ 0 := by
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  simp only [neg_im, Complex.inv_im]
  exact neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hw) (Complex.normSq_pos.mpr hw0).ne')

private lemma one_add_ofReal_mul_ne_zero {e : ℂ} (he : e.im ≠ 0) (c : ℝ) :
    1 + (c : ℂ) * e ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0
  simp only [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him
  rw [(mul_eq_zero.mp him).resolve_right he, ofReal_zero, zero_mul, add_zero] at h0
  exact one_ne_zero h0

private lemma integrable_ofReal_div_one_add {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {e : ℂ}
    (he : e.im ≠ 0) : Integrable (fun c : ℝ ↦ (c : ℂ) / (1 + (c : ℂ) * e)) ρ := by
  have he0 : e ≠ 0 := fun h ↦ he (by simp [h])
  have hres := (integrable_resolvent_of_im_ne_zero (μ := ρ) (im_neg_inv_ne_zero he)).neg
  refine (((hres.const_mul (-e⁻¹)).sub (integrable_const (1 : ℂ))).const_mul (-e)⁻¹).congr ?_
  filter_upwards with c
  have h1ce := one_add_ofReal_mul_ne_zero he c; have h1ec : 1 + e * (c : ℂ) ≠ 0 := by rwa [mul_comm]
  have hres_eq : -((c : ℂ) - (-e⁻¹))⁻¹ = -e / (1 + (c : ℂ) * e) := by
    rw [show (c : ℂ) - (-e⁻¹) = (1 + (c : ℂ) * e) / e by field_simp [he0]; ring, inv_div]; ring
  dsimp only [Pi.sub_apply, Pi.neg_apply]
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, hres_eq]
  field_simp [he0, h1ce, h1ec]; ring

/-- **Algebraic equivalence with the Paul--Silverstein coupled Stieltjes fixed-point system**:
under `e₁ = -Z⁻¹` and `e₂ = -u`, (`m = m_C(Z)`, `ψ_A(u) = q m`, `Z = z u / (q m)`) is equivalent
to `e₁ = -z⁻¹ ∫ a / (1 + a e₂) dρ_A`, `e₂ = -q z⁻¹ ∫ c / (1 + c e₁) dρ_C`, `m = z e₁ e₂ / q`. -/
theorem mpSubord_iff_paulSilverstein (ρ_C ρ_A : Measure ℝ) [IsProbabilityMeasure ρ_C]
    [IsProbabilityMeasure ρ_A] {q : ℝ} (hq : q ≠ 0) {z Z u m : ℂ} (hz : z ≠ 0)
    (hZ : Z.im ≠ 0) (hu : u.im ≠ 0) (hm : m ≠ 0) :
    let e₁ : ℂ := -Z⁻¹; let e₂ : ℂ := -u
    (m = scalarMTransform ρ_C Z ∧ psiTransform ρ_A u = (q : ℂ) * m ∧
        Z = z * (u / ((q : ℂ) * m))) ↔
      (e₁ = -z⁻¹ * ∫ a : ℝ, (a : ℂ) / (1 + (a : ℂ) * e₂) ∂ρ_A ∧
        e₂ = -(q : ℂ) * z⁻¹ * ∫ c : ℝ, (c : ℂ) / (1 + (c : ℂ) * e₁) ∂ρ_C ∧
        m = z * e₁ * e₂ / (q : ℂ)) := by
  intro e₁ e₂
  have hZ0 : Z ≠ 0 := fun h ↦ hZ (by simp [h]); have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have he₁0 : e₁ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hZ0); have he₂0 : e₂ ≠ 0 := neg_ne_zero.mpr hu0
  have he₁_im : e₁.im ≠ 0 := im_neg_inv_ne_zero hZ
  have he₂_im : e₂.im ≠ 0 := by simpa [e₂] using neg_ne_zero.mpr hu
  have hC_int : scalarMTransform ρ_C Z = -e₁ * ∫ c : ℝ, (c : ℂ) / (1 + (c : ℂ) * e₁) ∂ρ_C := by
    have := integrable_ofReal_div_one_add (ρ := ρ_C) he₁_im
    rw [scalarMTransform_eq_integral ρ_C hZ, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    have h1ce := one_add_ofReal_mul_ne_zero he₁_im c
    dsimp only [e₁]; rw [show Z - (c : ℂ) = Z * (1 + (c : ℂ) * (-Z⁻¹)) by field_simp [hZ0]; ring]
    field_simp [hZ0, h1ce]
  have hA_int : psiTransform ρ_A u = -e₂ * ∫ a : ℝ, (a : ℂ) / (1 + (a : ℂ) * e₂) ∂ρ_A := by
    have := integrable_ofReal_div_one_add (ρ := ρ_A) he₂_im
    rw [psiTransform_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    have h1ae := one_add_ofReal_mul_ne_zero he₂_im a
    dsimp only [e₂]; rw [show 1 - u * (a : ℂ) = 1 + (a : ℂ) * (-u) by ring]; field_simp [h1ae]
  have hZ_rel : Z = z * (u / ((q : ℂ) * m)) ↔ m = z * e₁ * e₂ / (q : ℂ) := by
    have hZ_inv : Z⁻¹ = -e₁ := by dsimp only [e₁]; ring
    have hu_eq : u = -e₂ := by dsimp only [e₂]; ring
    constructor <;> intro h
    · have h1 : (q : ℂ) * m = z * (u * Z⁻¹) := by
        calc (q : ℂ) * m = ((q : ℂ) * m * Z) * Z⁻¹ := by field_simp [hZ0]
          _ = ((q : ℂ) * m * (z * (u / ((q : ℂ) * m)))) * Z⁻¹ := by rw [← h]
          _ = z * (u * Z⁻¹) := by field_simp [hqc, hm]
      rw [hZ_inv, hu_eq] at h1
      calc m = ((q : ℂ) * m) / (q : ℂ) := by field_simp [hqc]
        _ = z * e₁ * e₂ / (q : ℂ) := by rw [h1]; ring
    · have h1 : (q : ℂ) * m = z * (u * Z⁻¹) := by rw [h, hZ_inv, hu_eq]; field_simp [hqc]
      calc Z = (Z * ((q : ℂ) * m)) / ((q : ℂ) * m) := by field_simp [hqc, hm]
        _ = (Z * (z * (u * Z⁻¹))) / ((q : ℂ) * m) := by rw [h1]
        _ = z * (u / ((q : ℂ) * m)) := by field_simp [hZ0, hqc]
  rw [hC_int, hA_int, hZ_rel]; constructor
  · rintro ⟨h1, h2, h3⟩
    have h3' : (q : ℂ) * m = z * e₁ * e₂ := by rw [h3]; field_simp [hqc]
    refine ⟨mul_left_cancel₀ he₂0 ?_, mul_left_cancel₀ he₁0 ?_, h3⟩
    · calc e₂ * e₁ = z⁻¹ * ((q : ℂ) * m) := by rw [h3']; field_simp [hz]
        _ = e₂ * (-z⁻¹ * ∫ a : ℝ, (a : ℂ) / (1 + (a : ℂ) * e₂) ∂ρ_A) := by rw [← h2]; ring
    · calc e₁ * e₂ = (q : ℂ) * z⁻¹ * m := by rw [h3]; field_simp [hz, hqc]
        _ = e₁ * (-(q : ℂ) * z⁻¹ * ∫ c : ℝ, (c : ℂ) / (1 + (c : ℂ) * e₁) ∂ρ_C) := by rw [h1]; ring
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, h3⟩
    · rw [h3, h2]; field_simp [hz, hqc]
    · calc -e₂ * ∫ a : ℝ, (a : ℂ) / (1 + (a : ℂ) * e₂) ∂ρ_A
          = z * e₂ * (-z⁻¹ * ∫ a : ℝ, (a : ℂ) / (1 + (a : ℂ) * e₂) ∂ρ_A) := by field_simp [hz]
        _ = z * e₂ * e₁ := by rw [← h1]
        _ = (q : ℂ) * m := by rw [h3]; field_simp [hqc]

/-- Stieltjes transform recovery in the Paul--Silverstein system. -/
theorem stieltjesTransform_eq_of_paulSilverstein (ρ_C ρ_E : Measure ℝ) [IsProbabilityMeasure ρ_C]
    {z Z : ℂ} (hz : z ≠ 0) (hZ : Z.im ≠ 0) (hm : scalarMTransform ρ_E z = scalarMTransform ρ_C Z) :
    let e₁ : ℂ := -Z⁻¹; stieltjesTransform ρ_E z = z⁻¹ * ∫ c : ℝ, (1 + (c : ℂ) * e₁)⁻¹ ∂ρ_C := by
  intro e₁; have hZ0 : Z ≠ 0 := fun h ↦ hZ (by simp [h])
  have hint_res : Integrable (fun c : ℝ ↦ (c : ℂ) / (Z - (c : ℂ))) ρ_C := by
    refine (((integrable_resolvent_of_im_ne_zero (μ := ρ_C) hZ).neg.const_mul Z).sub
      (integrable_const 1)).congr (ae_of_all _ fun c ↦ ?_)
    have hZc : Z - (c : ℂ) ≠ 0 := fun h ↦ hZ (by simpa using congrArg Complex.im h)
    dsimp only [Pi.sub_apply, Pi.neg_apply]
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap,
      show (c : ℂ) - Z = -(Z - (c : ℂ)) by ring]; field_simp [hZc]; ring
  have h1_int : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂ρ_C := by
    rw [integral_const, Complex.real_smul, probReal_univ, Complex.ofReal_one, one_mul]
  have h1m : 1 + scalarMTransform ρ_C Z = ∫ c : ℝ, (1 + (c : ℂ) * e₁)⁻¹ ∂ρ_C := by
    rw [scalarMTransform_eq_integral ρ_C hZ]
    conv_lhs => rw [h1_int, ← integral_add (integrable_const 1) hint_res]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    have hZc : Z - (c : ℂ) ≠ 0 := fun h ↦ hZ (by simpa using congrArg Complex.im h)
    have hZeq : Z - (c : ℂ) = Z * (1 + (c : ℂ) * (-Z⁻¹)) := by field_simp [hZ0]; ring
    calc 1 + (c : ℂ) / (Z - (c : ℂ)) = ((Z - (c : ℂ)) + (c : ℂ)) / (Z - (c : ℂ)) := by
          rw [← div_self hZc, ← add_div]
      _ = Z / (Z * (1 + (c : ℂ) * (-Z⁻¹))) := by rw [← hZeq]; congr 1; ring
      _ = (1 + (c : ℂ) * e₁)⁻¹ := by dsimp only [e₁]; rw [div_mul_eq_div_div, div_self hZ0, one_div]
  calc stieltjesTransform ρ_E z = z⁻¹ * (1 + scalarMTransform ρ_E z) := by
          rw [scalarMTransform_def]; field_simp [hz]; ring
    _ = z⁻¹ * ∫ c : ℝ, (1 + (c : ℂ) * e₁)⁻¹ ∂ρ_C := by rw [hm, h1m]

/-- Specialization of the Paul--Silverstein system to `ρ_A = Measure.dirac 1`, recovering
Silverstein's single fixed-point equation `-e₁⁻¹ = z - q ∫ c / (1 + c e₁) dρ_C`. -/
theorem silverstein_single_eq_of_paulSilverstein (ρ_C : Measure ℝ) {q : ℝ} {z Z : ℂ}
    (hz : z ≠ 0) (hZ : Z.im ≠ 0) :
    let e₁ : ℂ := -Z⁻¹; let e₂ : ℂ := -(q : ℂ) * z⁻¹ * ∫ c : ℝ, (c : ℂ) / (1 + (c : ℂ) * e₁) ∂ρ_C
    e₁ = -z⁻¹ * ∫ a : ℝ, (a : ℂ) / (1 + (a : ℂ) * e₂) ∂(Measure.dirac 1) →
      1 + e₂ ≠ 0 → -e₁⁻¹ = z - (q : ℂ) * ∫ c : ℝ, (c : ℂ) / (1 + (c : ℂ) * e₁) ∂ρ_C := by
  intro e₁ e₂ he₁ h1e₂
  simp only [integral_dirac, Complex.ofReal_one, one_mul, one_div] at he₁
  have he₁0 : e₁ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero fun h ↦ hZ (by simp [h]))
  have hinve₁ : -e₁⁻¹ = z * (1 + e₂) := mul_left_cancel₀ he₁0 (by
    calc e₁ * (-e₁⁻¹) = -1 := by field_simp [he₁0]
      _ = (-z⁻¹ * (1 + e₂)⁻¹) * (z * (1 + e₂)) := by field_simp [hz, h1e₂]
      _ = e₁ * (z * (1 + e₂)) := by rw [← he₁])
  rw [hinve₁]; dsimp only [e₂]
  have hzmul : z * (-(q : ℂ) * z⁻¹ * ∫ c : ℝ, (c : ℂ) / (1 + (c : ℂ) * e₁) ∂ρ_C) =
      -(q : ℂ) * ∫ c : ℝ, (c : ℂ) / (1 + (c : ℂ) * e₁) ∂ρ_C := by
    rw [← mul_assoc, ← mul_assoc]; congr 1; field_simp [hz]
  rw [mul_add, mul_one, hzmul, sub_eq_add_neg]; ring_nf; simp only [mul_comm e₁]

/-! ### 3. Isotropic Marchenko--Pastur Specialization, Erratum Repair, and Bulk Density -/

private lemma re_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    add_zero]

private lemma im_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  simp only [add_im, ofReal_im, zero_add, mul_im, I_re, I_im, ofReal_re, one_mul, mul_zero]

/-- Repaired isotropic Marchenko--Pastur quadratic equation ($C = \mathbb{I}_N$,
$A = \mathbb{I}_T$): $m_{\delta_1}(z / (1 + q m)) = m \iff q m^2 + m (1 + q - z) + 1 = 0$. -/
theorem isotropic_mp_quadratic_iff {q : ℝ} {z m : ℂ}
    (h1qm : 1 + (q : ℂ) * m ≠ 0) (hZ1 : z / (1 + (q : ℂ) * m) ≠ 1) :
    scalarMTransform (Measure.dirac 1) (z / (1 + (q : ℂ) * m)) = m ↔
      (q : ℂ) * m ^ 2 + m * (1 + (q : ℂ) - z) + 1 = 0 := by
  rw [scalarMTransform_dirac hZ1]
  have hz_sub : z - (1 + (q : ℂ) * m) ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hZ1 (by
    rw [show z / (1 + (q : ℂ) * m) - 1 = (z - (1 + (q : ℂ) * m)) / (1 + (q : ℂ) * m) by
      field_simp [h1qm], h0, zero_div])
  calc (1 : ℂ) / (z / (1 + (q : ℂ) * m) - 1) = m
      ↔ (1 + (q : ℂ) * m) / (z - (1 + (q : ℂ) * m)) = m := by field_simp [h1qm]
    _ ↔ 1 + (q : ℂ) * m = m * (z - (1 + (q : ℂ) * m)) := div_eq_iff hz_sub
    _ ↔ (q : ℂ) * m ^ 2 + m * (1 + (q : ℂ) - z) + 1 = 0 := by
          constructor <;> intro h <;> linear_combination h

/-- Concrete $2 \times 2$ witness for the Section III.D line 310 erratum ($z$ vs $z^2$). -/
theorem isotropic_mp_quadratic_erratum_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1; let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q : ℝ := (2 : ℝ) / (2 : ℝ); let z : ℂ := (2 : ℂ) - (3 / 2 : ℂ) * Complex.I
    let m : ℂ := (1 / 2 : ℂ) * Complex.I; let Z : ℂ := z / (1 + (q : ℂ) * m)
    C.PosDef ∧ A.PosDef ∧ (2 : ℝ)⁻¹ * A.trace = 1 ∧ z.im < 0 ∧ 0 < m.im ∧
      finiteMTransform (C.map Complex.ofReal) Z = m ∧
      (q : ℂ) * m ^ 2 + m * (1 + (q : ℂ) - z) + 1 = 0 ∧
      (q : ℂ) * m ^ 2 + m * (1 + (q : ℂ) - z ^ 2) + 1 ≠ 0 := by
  intro C A q z m Z
  have hZ_val : Z = 1 - 2 * Complex.I := by
    dsimp only [Z, z, q, m]; push_cast
    have hden : (1 : ℂ) + (2 / 2 : ℂ) * (1 / 2 * Complex.I) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; norm_num at hre
    rw [div_eq_iff hden]; apply Complex.ext <;> norm_num
  have hC_map : C.map Complex.ofReal = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hres : matrixResolvent (1 : Matrix (Fin 2) (Fin 2) ℂ) Z = (Z - 1)⁻¹ • 1 := by
    rw [matrixResolvent_def, show Z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = (Z - 1) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    refine Matrix.inv_eq_right_inv ?_
    have hZ1 : Z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [hZ_val] at h; have := congrArg Complex.im h; simp at this
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hZ1, one_smul]
  have hfM : finiteMTransform (C.map Complex.ofReal) Z = m := by
    rw [finiteMTransform_def, matrixMTransform_def, hC_map, hres, smul_smul,
      show (Z * (Z - 1)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        (Z * (Z - 1)⁻¹ - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
          ext i j; fin_cases i <;> fin_cases j <;> simp,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hZ_val]
    apply Complex.ext <;> dsimp only [m] <;> push_cast <;> norm_num
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, by norm_num [A], by dsimp only [z]; norm_num,
    by dsimp only [m]; norm_num, hfM,
    by apply Complex.ext <;> dsimp only [q, z, m] <;> simp [sq] <;> norm_num, fun h0 ↦ ?_⟩
  have him := congrArg Complex.im h0; dsimp only [q, z, m] at him; simp [sq] at him; norm_num at him

/-- Physical upper-half-plane root of the isotropic MP quadratic inside $(a_-(q), a_+(q))$. -/
def mpBoundaryM (q lam : ℝ) : ℂ := ((-(1 + q - lam) / (2 * q) : ℝ) : ℂ) + Complex.I *
  ((Real.sqrt ((ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
    (lam - ProbabilityTheory.marchenkoPasturLowerEdge q)) / (2 * q) : ℝ) : ℂ)
theorem mpBoundaryM_def (q lam : ℝ) : mpBoundaryM q lam =
    ((-(1 + q - lam) / (2 * q) : ℝ) : ℂ) + Complex.I * ((Real.sqrt
      ((ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
        (lam - ProbabilityTheory.marchenkoPasturLowerEdge q)) / (2 * q) : ℝ) : ℂ) := by
  rw [mpBoundaryM]
@[simp, grind =] theorem mpBoundaryM_apply (q lam : ℝ) : mpBoundaryM q lam =
    ((-(1 + q - lam) / (2 * q) : ℝ) : ℂ) + Complex.I * ((Real.sqrt
      ((ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
        (lam - ProbabilityTheory.marchenkoPasturLowerEdge q)) / (2 * q) : ℝ) : ℂ) := by
  rw [mpBoundaryM_def]
theorem re_mpBoundaryM_eq (q lam : ℝ) : (mpBoundaryM q lam).re = -(1 + q - lam) / (2 * q) := by
  rw [mpBoundaryM_def, re_ofReal_add_I_mul]
theorem im_mpBoundaryM_eq (q lam : ℝ) :
    (mpBoundaryM q lam).im = Real.sqrt ((ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
      (lam - ProbabilityTheory.marchenkoPasturLowerEdge q)) / (2 * q) := by
  rw [mpBoundaryM_def, im_ofReal_add_I_mul]
theorem im_mpBoundaryM_pos {q lam : ℝ} (hq : 0 < q)
    (hlam : lam ∈ Set.Ioo (ProbabilityTheory.marchenkoPasturLowerEdge q)
      (ProbabilityTheory.marchenkoPasturUpperEdge q)) : 0 < (mpBoundaryM q lam).im := by
  rw [im_mpBoundaryM_eq]
  exact div_pos (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hlam.2) (sub_pos.mpr hlam.1)))
    (by positivity)

/-- Inside the bulk $(a_-(q), a_+(q))$ (`0 < q`), `mpBoundaryM q lam` satisfies
$q m^2 + m (1 + q - \lambda) + 1 = 0$. -/
theorem mpBoundaryM_quad_eq {q lam : ℝ} (hq : 0 < q)
    (hlam : lam ∈ Set.Ioo (ProbabilityTheory.marchenkoPasturLowerEdge q)
      (ProbabilityTheory.marchenkoPasturUpperEdge q)) :
    (q : ℂ) * (mpBoundaryM q lam) ^ 2 +
      (mpBoundaryM q lam) * (1 + (q : ℂ) - (lam : ℂ)) + 1 = 0 := by
  have hprod_nn : 0 ≤ (ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
      (lam - ProbabilityTheory.marchenkoPasturLowerEdge q) :=
    mul_nonneg (sub_nonneg.mpr hlam.2.le) (sub_nonneg.mpr hlam.1.le)
  have hdisc := ProbabilityTheory.sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge
    hq.le lam
  set S := Real.sqrt ((ProbabilityTheory.marchenkoPasturUpperEdge q - lam) *
    (lam - ProbabilityTheory.marchenkoPasturLowerEdge q))
  have hS_sq : S ^ 2 = 4 * q - (1 + q - lam) ^ 2 := by
    dsimp only [S]; rw [Real.sq_sqrt hprod_nn]; linarith [hdisc]
  set α : ℝ := -(1 + q - lam) / (2 * q); set β : ℝ := S / (2 * q)
  have hm : mpBoundaryM q lam = (α : ℂ) + Complex.I * (β : ℂ) := by
    rw [← Complex.re_add_im (mpBoundaryM q lam), re_mpBoundaryM_eq, im_mpBoundaryM_eq,
      mul_comm Complex.I]
  rw [hm]; apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, sub_re, one_re, zero_re, sq]
    norm_num; dsimp only [α, β]; field_simp [hq.ne']
    have hS' : S * S = 4 * q - (1 + q - lam) ^ 2 := by simpa [sq] using hS_sq
    linear_combination -hS'
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_im, one_im, zero_im, sq]
    norm_num; dsimp only [α, β]; field_simp [hq.ne']; ring

/-- Sokhotski--Plemelj recovery of the Marchenko--Pastur bulk density from `mpBoundaryM q lam`. -/
theorem sokhotski_mpBoundaryM_eq_marchenkoPasturDensity {q lam : ℝ} (hq : 0 < q)
    (hlam : lam ∈ Set.Ioo (ProbabilityTheory.marchenkoPasturLowerEdge q)
      (ProbabilityTheory.marchenkoPasturUpperEdge q)) :
    (Real.pi)⁻¹ * (((mpBoundaryM q lam + 1) / (lam : ℂ)).im) =
      ProbabilityTheory.marchenkoPasturDensity q lam := by
  have hlam_pos : 0 < lam := (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg q).trans_lt hlam.1
  set r : ℝ := (mpBoundaryM q lam).re + 1
  have hm_eq : mpBoundaryM q lam + 1 = (r : ℂ) + Complex.I * ((mpBoundaryM q lam).im : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (mpBoundaryM q lam)]
    dsimp only [r]; push_cast; ring
  rw [ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo hq hlam, hm_eq, Complex.div_ofReal_im,
    im_ofReal_add_I_mul, im_mpBoundaryM_eq,
    mul_comm (lam - ProbabilityTheory.marchenkoPasturLowerEdge q)]
  field_simp [Real.pi_ne_zero, hq.ne', hlam_pos.ne']

/-! ### 4. Matrix Generalized Marchenko--Pastur Equation and Resolvent Quadratic Form -/

/-- Taking normalized trace of the matrix generalized Marchenko--Pastur equation
$M_E(z) = M_C(Z)$ (Eq. (42)) recovers $m_E(z) = m_C(Z)$ (`main.tex` line 322). -/
theorem finiteMTransform_eq_of_matrixMTransform_eq {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℂ}
    {z Z : ℂ} (hM : matrixMTransform E z = matrixMTransform C Z) :
    finiteMTransform E z = finiteMTransform C Z := by
  rw [finiteMTransform_def, finiteMTransform_def, hM]

/-- Deterministic matrix resolvent surrogate $\frac{Z}{z} G_C(Z)$. -/
def mpDetResolvent {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (z Z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (Z / z) • matrixResolvent C Z
theorem mpDetResolvent_def {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (z Z : ℂ) :
    mpDetResolvent C z Z = (Z / z) • matrixResolvent C Z := by rw [mpDetResolvent]
@[simp, grind =] theorem mpDetResolvent_apply {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (z Z : ℂ)
    (i j : Fin N) : mpDetResolvent C z Z i j = (Z / z) * matrixResolvent C Z i j := by
  rw [mpDetResolvent_def, Matrix.smul_apply, smul_eq_mul]

/-- When $M_E(z) = M_C(Z)$ and $z \neq 0$, `matrixResolvent E z = mpDetResolvent C z Z`. -/
theorem matrixResolvent_eq_mpDetResolvent {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℂ} {z Z : ℂ}
    (hz : z ≠ 0) (hM : matrixMTransform E z = matrixMTransform C Z) :
    matrixResolvent E z = mpDetResolvent C z Z :=
  (matrixResolvent_eq_of_matrixMTransform_eq hz hM).trans (mpDetResolvent_def C z Z).symm

/-- Matrix $M$-transform identity $z\,\mathrm{mpDetResolvent}\,C\,z\,Z - I = M_C(Z)$. -/
theorem smul_mpDetResolvent_sub_one {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) {z : ℂ} (hz : z ≠ 0)
    (Z : ℂ) : z • mpDetResolvent C z Z - 1 = matrixMTransform C Z := by
  rw [mpDetResolvent_def, smul_smul, mul_div_cancel₀ _ hz, matrixMTransform_def]

/-- Normalized trace identity $N^{-1}\mathrm{Tr}(z\,\mathrm{mpDetResolvent}\,C\,z\,Z - I) =
m_C(Z)$. -/
theorem normalizedTrace_smul_mpDetResolvent_sub_one {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    {z : ℂ} (hz : z ≠ 0) (Z : ℂ) :
    (N : ℂ)⁻¹ * (z • mpDetResolvent C z Z - 1).trace = finiteMTransform C Z := by
  rw [smul_mpDetResolvent_sub_one C hz Z, finiteMTransform_def]

/-- Eigenvector quadratic form $\langle v, \mathrm{mpDetResolvent}\,C\,z\,Z\,v\rangle =
\frac{Z}{z}(Z - c)^{-1}$. -/
theorem dotProduct_star_mpDetResolvent_mulVec {N : ℕ} {C : Matrix (Fin N) (Fin N) ℂ}
    {v : Fin N → ℂ} {c z Z : ℂ} (hv : C *ᵥ v = c • v) (hnorm : dotProduct (star v) v = 1)
    (hZc : Z ≠ c) (hu : IsUnit (Z • (1 : Matrix (Fin N) (Fin N) ℂ) - C)) :
    dotProduct (star v) (mpDetResolvent C z Z *ᵥ v) = (Z / z) * (Z - c)⁻¹ := by
  rw [mpDetResolvent_def, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_star_matrixResolvent_mulVec_of_mulVec_eq_smul hv hnorm hZc hu, smul_eq_mul]

/-- Population eigenvector resolvent identity (Eq. (46), `main.tex` line 346):
when $M_E(z) = M_C(Z)$ and $z \neq 0$,
$\langle v | G_E(z) | v \rangle = \frac{Z}{z} \langle v | G_C(Z) | v \rangle =
\frac{Z}{z} (Z - c)^{-1}$. -/
theorem dotProduct_star_matrixResolvent_of_matrixMTransform_eq {N : ℕ}
    {E C : Matrix (Fin N) (Fin N) ℂ} {v : Fin N → ℂ} {c z Z : ℂ} (hz : z ≠ 0)
    (hM : matrixMTransform E z = matrixMTransform C Z) (hv : C *ᵥ v = c • v)
    (hnorm : dotProduct (star v) v = 1) (hZc : Z ≠ c)
    (hu : IsUnit (Z • (1 : Matrix (Fin N) (Fin N) ℂ) - C)) :
    dotProduct (star v) (matrixResolvent E z *ᵥ v) =
        (Z / z) * dotProduct (star v) (matrixResolvent C Z *ᵥ v) ∧
      dotProduct (star v) (matrixResolvent E z *ᵥ v) = (Z / z) * (Z - c)⁻¹ := by
  rw [matrixResolvent_eq_mpDetResolvent hz hM]
  refine ⟨?_, dotProduct_star_mpDetResolvent_mulVec hv hnorm hZc hu⟩
  rw [mpDetResolvent_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### 5. Uncorrelated Finite-N Random-Matrix Bridge ($A = \mathbb{I}_T$) and Witness -/

/-- Uncorrelated-sample ($A = \mathbb{I}_T$) sandwich estimator specialization:
`sampleEstimator (sandwichData C 1 X)` equals `Matrix.anisotropicSampleCovariance C X`. -/
theorem sampleEstimator_sandwichData_one {N T : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin T) ℝ) :
    sampleEstimator (sandwichData C (1 : Matrix (Fin T) (Fin T) ℝ) X) =
      Matrix.anisotropicSampleCovariance C X := by
  rw [sampleEstimator_sandwichData C Matrix.PosSemidef.one X, Matrix.mul_one,
    Matrix.anisotropicSampleCovariance_def, ← sampleEstimator_eq_sampleCovariance,
    sampleEstimator_def, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

private lemma scalarMTransform_eq_neg_add_mul_resolventTransform (μ : Measure ℝ) {z : ℂ} :
    scalarMTransform μ z = -(z * MeasureTheory.resolventTransform μ z + 1) := by
  have hst : stieltjesTransform μ z = -MeasureTheory.resolventTransform μ z := by
    rw [stieltjesTransform_eq_integral, MeasureTheory.resolventTransform_apply, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub]
  rw [scalarMTransform_def, hst]; ring

/-- **Unconditional scalar generalized Marchenko--Pastur subordination** ($A = \mathbb{I}_T$,
Eq. (39)--Eq. (40)): for any `0 < q`, any compactly supported nonnegative probability measure `H`,
and any `z ∈ ℂ⁺`, setting `m := scalarMTransform (generalizedMarchenkoPasturMeasure q H) z` gives
`1 + q * m ≠ 0`, `0 < (z / (1 + q * m)).im`, and `m = scalarMTransform H (z / (1 + q * m))`. -/
theorem scalarMTransform_generalizedMarchenkoPasturMeasure_subord {q : ℝ} (hq : 0 < q)
    {H : Measure ℝ} (hH : ProbabilityTheory.IsCompactNonnegProbMeasure H) {z : ℂ}
    (hz : 0 < z.im) :
    let m : ℂ := scalarMTransform (ProbabilityTheory.generalizedMarchenkoPasturMeasure q H) z
    1 + (q : ℂ) * m ≠ 0 ∧
      0 < (z / (1 + (q : ℂ) * m)).im ∧
      m = scalarMTransform H (z / (1 + (q : ℂ) * m)) := by
  have _ : IsProbabilityMeasure H := hH.isProbabilityMeasure
  have _ : IsProbabilityMeasure (ProbabilityTheory.generalizedMarchenkoPasturMeasure q H) :=
    (ProbabilityTheory.isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hq hH
      ).isProbabilityMeasure
  intro m
  set v : ℂ := ProbabilityTheory.generalizedCompanionMPStieltjes q H z
  have hv_im : 0 < v.im :=
    ProbabilityTheory.im_generalizedCompanionMPStieltjes_pos hq.le hH hz
  have hv0 : v ≠ 0 := fun h ↦ hv_im.ne' (by simp [h])
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hrel : v = (q : ℂ) * MeasureTheory.resolventTransform
      (ProbabilityTheory.generalizedMarchenkoPasturMeasure q H) z + ((q : ℂ) - 1) / z := by
    dsimp only [v]
    rw [← ProbabilityTheory.resolventTransform_generalizedCompanionMPMeasure hq.le hH hz]
    exact ProbabilityTheory.resolventTransform_generalizedCompanionMPMeasure_eq_add_div hq hH hz
  have hm_rel : m = -(z * MeasureTheory.resolventTransform
      (ProbabilityTheory.generalizedMarchenkoPasturMeasure q H) z + 1) :=
    scalarMTransform_eq_neg_add_mul_resolventTransform _
  have hzv : z * v = -(1 + (q : ℂ) * m) := by
    rw [hm_rel, hrel]
    field_simp [hz0]
    ring
  have h1qm : 1 + (q : ℂ) * m ≠ 0 := by
    rw [show 1 + (q : ℂ) * m = -(z * v) by rw [hzv, neg_neg]]
    exact neg_ne_zero.mpr (mul_ne_zero hz0 hv0)
  have hZ_eq : z / (1 + (q : ℂ) * m) = -v⁻¹ := by
    rw [show 1 + (q : ℂ) * m = -(z * v) by rw [hzv, neg_neg]]
    field_simp [hz0, hv0]
  have hZ_im : 0 < (z / (1 + (q : ℂ) * m)).im := by
    simp only [hZ_eq, neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hv_im (Complex.normSq_pos.mpr hv0)
  refine ⟨h1qm, hZ_im, ?_⟩
  have hsilv := ProbabilityTheory.neg_inv_generalizedCompanionMPStieltjes_eq hq.le hH hz
  change -v⁻¹ = z - (q : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * v) ∂H at hsilv
  have hZ_sub_ne : ∀ t : ℝ, -v⁻¹ - (t : ℂ) ≠ 0 := fun t h0 ↦ by
    have him := congrArg Complex.im h0
    rw [← hZ_eq] at him
    simp only [sub_im, ofReal_im, sub_zero, zero_im] at him
    exact hZ_im.ne' him
  have hqm_eq : (q : ℂ) * m =
      (q : ℂ) * ∫ t : ℝ, (t : ℂ) / (z / (1 + (q : ℂ) * m) - (t : ℂ)) ∂H := by
    have hvmul : -1 = z * v - (q : ℂ) * ∫ t : ℝ, v * ((t : ℂ) / (1 + (t : ℂ) * v)) ∂H := by
      have h1 := congrArg (v * ·) hsilv
      rw [mul_neg, mul_inv_cancel₀ hv0, mul_sub, mul_comm v z,
        mul_left_comm v (q : ℂ), ← integral_const_mul] at h1
      exact h1
    have hqint : (q : ℂ) * m =
        (q : ℂ) * ∫ t : ℝ, -(v * ((t : ℂ) / (1 + (t : ℂ) * v))) ∂H := by
      have hzv1 : z * v + 1 = (q : ℂ) * ∫ t : ℝ, v * ((t : ℂ) / (1 + (t : ℂ) * v)) ∂H := by
        rw [show z * v + 1 = (z * v - -1) by ring, hvmul]; ring
      rw [integral_neg, mul_neg, ← hzv1, hzv]; ring
    nth_rw 1 [hqint]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have h1tv : 1 + (t : ℂ) * v ≠ 0 := fun h0 ↦ by
      by_cases ht : t = 0
      · simp [ht] at h0
      · exact mul_ne_zero ht hv_im.ne' (by simpa using congrArg Complex.im h0)
    have hZt := hZ_sub_ne t
    rw [hZ_eq]
    field_simp [hv0, h1tv, hZt]
    rw [show (-1 - v * (t : ℂ)) = -(1 + v * (t : ℂ)) by ring, div_neg]
  rw [scalarMTransform_eq_integral H hZ_im.ne']
  exact mul_left_cancel₀ hqc hqm_eq

/-- **Almost-sure bulk spectral convergence for the $A = \mathbb{I}_T$ random sandwich model**:
for any Marchenko--Pastur schedule `p n q` with `∑_k (n k)⁻² < ∞`, standardized fourth-moment
noise `X k`, and bounded PSD population matrices `C k` whose empirical spectral measures converge
weakly to `H`, the empirical spectral measure of `sampleEstimator (sandwichData (C k) 1 (X k ω))`
converges almost surely weakly to `generalizedMarchenkoPasturMeasure q H`. -/
theorem sandwichData_one_tendsto_ae_generalizedMarchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {q M₄ : ℝ}
    (hS : ProbabilityTheory.IsMarchenkoPasturSchedule p n q)
    (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹)) (hM₄ : 0 < M₄)
    {C : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hH : ProbabilityTheory.IsCompactNonnegProbMeasure H)
    {R : ℝ} (hR : 0 ≤ R)
    (hC_bound : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖C k‖ ≤ R)
    (hpsd : ∀ k, (C k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (C k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {X : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hX : ∀ k, ProbabilityTheory.IsStandardizedFourthMomentMatrix (X k) P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (sampleEstimator (sandwichData (C k) 1 (X k ω))).spectralMeasure
        (isHermitian_sampleEstimator _))
      atTop
      (𝓝 ⟨ProbabilityTheory.generalizedMarchenkoPasturMeasure q H,
        (ProbabilityTheory.isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos hH).isProbabilityMeasure⟩) := by
  have hmp :=
    anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
      hS hsum hM₄ hH hR hC_bound hpsd hspec hX
  filter_upwards [hmp] with ω hω
  simpa only [sampleEstimator_sandwichData_one] using hω

/-- **Expected finite-$N$ $M$-transform convergence for the $A = \mathbb{I}_T$ random sandwich
model**: under the same population and standardized fourth-moment noise assumptions, at every
`z ∈ ℂ⁺`, `𝔼[m_E(z)] → scalarMTransform (generalizedMarchenkoPasturMeasure q H) z`. -/
theorem tendsto_integral_finiteMTransform_sandwichData_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {q M₄ : ℝ}
    (hS : ProbabilityTheory.IsMarchenkoPasturSchedule p n q) (hM₄ : 0 < M₄)
    {C : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hH : ProbabilityTheory.IsCompactNonnegProbMeasure H)
    {R : ℝ} (hR : 0 ≤ R)
    (hC_bound : open scoped Matrix.Norms.L2Operator in ∀ᶠ k in atTop, ‖C k‖ ≤ R)
    (hpsd : ∀ k, (C k).PosSemidef)
    (hspec : Tendsto (fun k ↦ (C k).spectralMeasure (hpsd k).isHermitian)
      atTop (𝓝 ⟨H, hH.isProbabilityMeasure⟩))
    {X : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hX : ∀ k, ProbabilityTheory.IsStandardizedFourthMomentMatrix (X k) P M₄)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun k ↦ ∫ ω, finiteMTransform
        ((sampleEstimator (sandwichData (C k) 1 (X k ω))).map Complex.ofReal) z ∂P)
      atTop
      (𝓝 (scalarMTransform (ProbabilityTheory.generalizedMarchenkoPasturMeasure q H) z)) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.generalizedMarchenkoPasturMeasure q H) :=
    (ProbabilityTheory.isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
      hS.aspectRatio_pos hH).isProbabilityMeasure
  have hres :=
    ProbabilityTheory.tendsto_integral_resolventTransform_anisotropicSampleCovariance
      hS hM₄ hH hR hC_bound hpsd hspec hX hz
  have htend : Tendsto
      (fun k ↦ -(z * (∫ ω, MeasureTheory.resolventTransform
          ((Matrix.anisotropicSampleCovariance (C k) (X k ω)).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance (C k) (X k ω)) : Measure ℝ) z ∂P) +
        1))
      atTop
      (𝓝 (scalarMTransform (ProbabilityTheory.generalizedMarchenkoPasturMeasure q H) z)) := by
    rw [scalarMTransform_eq_neg_add_mul_resolventTransform _]
    exact ((hres.const_mul z).add_const 1).neg
  refine htend.congr fun k ↦ ?_
  have _ : NeZero (p k) := ⟨Fin.pos_iff_nonempty.mpr (‹∀ k, Nonempty (Fin (p k))› k) |>.ne'⟩
  have hr_eq : (fun ω ↦ MeasureTheory.resolventTransform
        ((Matrix.anisotropicSampleCovariance (C k) (X k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (C k) (X k ω)) : Measure ℝ) z) =
      fun ω ↦ ProbabilityTheory.stieltjesOfCols ((CFC.sqrt (C k)).map Complex.ofReal) z
        (fun j i ↦ X k ω i j) := funext fun ω ↦
    ProbabilityTheory.resolventTransform_anisotropicSampleCovariance_eq_stieltjesOfCols
      (C k) (X k ω) hz.ne'
  have hr_int : Integrable (fun ω ↦ MeasureTheory.resolventTransform
      ((Matrix.anisotropicSampleCovariance (C k) (X k ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (C k) (X k ω)) : Measure ℝ) z) P := by
    rw [hr_eq]
    have hmeas : AEStronglyMeasurable (fun ω ↦ ProbabilityTheory.stieltjesOfCols
        ((CFC.sqrt (C k)).map Complex.ofReal) z (fun j i ↦ X k ω i j)) P :=
      ((ProbabilityTheory.measurable_stieltjesOfCols _ z).comp_aemeasurable
        (ProbabilityTheory.aemeasurable_cols (hX k))).aestronglyMeasurable
    exact (integrable_const z.im⁻¹).mono' hmeas
      (.of_forall fun ω ↦ ProbabilityTheory.norm_stieltjesOfCols_le _ hz _)
  have h1 : (1 : ℂ) = ∫ _ : Ω, (1 : ℂ) ∂P := by rw [integral_const, probReal_univ, one_smul]
  rw [← integral_const_mul, h1, ← integral_add (hr_int.const_mul z) (integrable_const 1),
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hspec_eq :
      (sampleEstimator (sandwichData (C k) 1 (X k ω))).spectralMeasure
          (isHermitian_sampleEstimator _) =
        (Matrix.anisotropicSampleCovariance (C k) (X k ω)).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance (C k) (X k ω)) := by
    simp only [sampleEstimator_sandwichData_one]
  rw [finiteMTransform_map_ofReal_eq_scalarMTransform (isHermitian_sampleEstimator _) hz.ne',
    hspec_eq, scalarMTransform_eq_neg_add_mul_resolventTransform _]

/-- Non-vacuity witness for the matrix generalized Marchenko--Pastur equation
`matrixMTransform E z = matrixMTransform C Z` on nontrivial `2 × 2` Hermitian matrices with
distinct eigenvalues, `E ≠ C`, `z ≠ Z`, `Im z ≠ 0`, and `Im Z ≠ 0`, also discharging all
hypotheses of `dotProduct_star_matrixResolvent_of_matrixMTransform_eq`. -/
theorem exists_matrixMTransform_eq_witness :
    ∃ (E C : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (c z Z : ℂ),
      E ≠ C ∧ z ≠ Z ∧ z.im ≠ 0 ∧ Z.im ≠ 0 ∧ z ≠ 0 ∧
      matrixMTransform E z = matrixMTransform C Z ∧
      C *ᵥ v = c • v ∧ dotProduct (star v) v = 1 ∧ Z ≠ c ∧
      IsUnit (Z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - C) := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 3]
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 6]
  let v : Fin 2 → ℂ := ![1, 0]
  let z : ℂ := 4 * Complex.I
  let Z : ℂ := 2 * Complex.I
  have hEC : E ≠ C := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0
    simp [E, C] at h0
  have hzZ : z ≠ Z := fun h ↦ by
    have him := congrArg Complex.im h
    simp [z, Z] at him
  have hz_im : z.im ≠ 0 := by simp [z]
  have hZ_im : Z.im ≠ 0 := by simp [Z]
  have hz0 : z ≠ 0 := fun h ↦ hz_im (by simp [h])
  have hZc : Z ≠ (1 : ℂ) := fun h ↦ hZ_im (by simp [h])
  have hZ3 : Z - 3 ≠ 0 := fun h ↦ hZ_im (by simpa using congrArg Complex.im h)
  have hZ1 : Z - 1 ≠ 0 := sub_ne_zero.mpr hZc
  have hz2 : z - 2 ≠ 0 := fun h ↦ hz_im (by simpa using congrArg Complex.im h)
  have hz6 : z - 6 ≠ 0 := fun h ↦ hz_im (by simpa using congrArg Complex.im h)
  have hZE : matrixMTransform E z = matrixMTransform C Z := by
    have hresE : matrixResolvent E z = Matrix.diagonal ![(z - 2)⁻¹, (z - 6)⁻¹] := by
      have hsubE : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E = Matrix.diagonal ![z - 2, z - 6] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E, z]
      rw [matrixResolvent_def]
      refine Matrix.inv_eq_right_inv ?_
      rw [hsubE, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hz2, hz6]
    have hresC : matrixResolvent C Z = Matrix.diagonal ![(Z - 1)⁻¹, (Z - 3)⁻¹] := by
      have hsubC : Z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - C = Matrix.diagonal ![Z - 1, Z - 3] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, Z]
      rw [matrixResolvent_def]
      refine Matrix.inv_eq_right_inv ?_
      rw [hsubC, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hZ1, hZ3]
    have h00 : z * (z - 2)⁻¹ = Z * (Z - 1)⁻¹ := by
      simp only [z, Z]
      rw [show (4 * I - 2 : ℂ) = 2 * (2 * I - 1) by ring, mul_inv]; ring
    have h11 : z * (z - 6)⁻¹ = Z * (Z - 3)⁻¹ := by
      simp only [z, Z]
      rw [show (4 * I - 6 : ℂ) = 2 * (2 * I - 3) by ring, mul_inv]; ring
    rw [matrixMTransform_def, matrixMTransform_def, hresE, hresC]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11]
  have hCv : C *ᵥ v = (1 : ℂ) • v := by
    ext i; fin_cases i <;> simp [C, v, Matrix.mulVec, dotProduct]
  have hv_norm : dotProduct (star v) v = 1 := by
    simp [v, dotProduct]
  have hu : IsUnit (Z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - C) := by
    have hsubC : Z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - C = Matrix.diagonal ![Z - 1, Z - 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, Z]
    rw [hsubC, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    simpa [Fin.prod_univ_two] using (Ne.isUnit hZ1).mul (Ne.isUnit hZ3)
  exact ⟨E, C, v, 1, z, Z, hEC, hzZ, hz_im, hZ_im, hz0, hZE, hCv, hv_norm, hZc, hu⟩

end Papers.arxiv_2107_01352
end
end
