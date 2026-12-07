module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.Defs
public import PaperLib.Probability.BrownianMotion.EuclideanExit
import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Planar Brownian Exit Bridge, Truncated-Sector Bound, and Polar-Rectangle Exit

This module builds the complex–Euclidean Brownian exit bridge, harmonic optional-stopping
exhaustion principles, sector and polar-rectangle topology helpers, the truncated-sector circular
arc exit bound, and the polar-rectangle top-ray exit lower bound (with its $\delta = 4\pi$
wrap-around counterexample) from Michelen and Sahasrabudhe (`arXiv:2102.07699`,
*Discrete Analysis* 2022:13), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07699.lem_upper_bound` and
  `Papers.arxiv_2102_07699.lem_upper_bound_printed_exponent` — polynomial decay bound on the
  probability that planar Brownian motion exits $S_R(0, \delta)$ along its circular arcs.
* `Papers.arxiv_2102_07699.obs_B_motion_hits_side` and
  `Papers.arxiv_2102_07699.obs_B_motion_hits_side_counterexample_four_pi` — uniform positive
  lower bound for exiting $R(\delta, \eta\delta)$ along the top ray for $\delta \in (0, 2\pi]$
  and its zero-probability counterexample at $\delta = 4\pi$, $\eta = 1/4$.
* `Papers.arxiv_2102_07699.exitPt`, `Papers.arxiv_2102_07699.exitPt_def`,
  `Papers.arxiv_2102_07699.probReal_mono_ae`, `Papers.arxiv_2102_07699.coe_untopD_zero`,
  `Papers.arxiv_2102_07699.coe_untopD_zero_le`,
  `Papers.arxiv_2102_07699.exists_clean_planarDisplacedBM`,
  `Papers.arxiv_2102_07699.integral_stopped_planarDisplacedBM_eq`,
  `Papers.arxiv_2102_07699.integral_stopped_planarDisplacedBM_of_exhaustion`,
  `Papers.arxiv_2102_07699.exitPt_probReal_eq`,
  `Papers.arxiv_2102_07699.planarExit_probReal_le_of_harmonic`,
  `Papers.arxiv_2102_07699.planarExit_probReal_ge_of_harmonic`,
  `Papers.arxiv_2102_07699.harmonicAt_comp_analyticAt`,
  `Papers.arxiv_2102_07699.ofReal_mul_cpow`, `Papers.arxiv_2102_07699.polar_cpow_eq`,
  `Papers.arxiv_2102_07699.rot_norm_mul_exp_arg`, `Papers.arxiv_2102_07699.arg_mul_exp_I`,
  `Papers.arxiv_2102_07699.rot_neg_half_slit`,
  `Papers.arxiv_2102_07699.norm_and_arg_polar`,
  `Papers.arxiv_2102_07699.interior_annulus_eq`, `Papers.arxiv_2102_07699.interior_sector_eq`,
  `Papers.arxiv_2102_07699.im_pos_iff_arg_in_zero_pi`,
  `Papers.arxiv_2102_07699.interior_sector_zero_eq`,
  `Papers.arxiv_2102_07699.isCompact_sector_annulus`,
  `Papers.arxiv_2102_07699.isCompact_truncSector`,
  `Papers.arxiv_2102_07699.interior_truncSector_eq`,
  `Papers.arxiv_2102_07699.ae_exit_sector_zero`,
  `Papers.arxiv_2102_07699.isCompact_polarRect`, and
  `Papers.arxiv_2102_07699.polarRect_eq_sector_inter` — shared Brownian exit bridge, complex
  polar/power identities, and sector/polar-rectangle topology lemmas.

## Source correspondence

Formalizes Observation 11 (Section 4.1) and Lemma 29 (Appendix A) of Michelen and Sahasrabudhe,
*Anti-concentration of random variables from zero-free regions*, `arXiv:2102.07699`
(*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).

## Formalization notes

See also `README.md` (`## Formalization Notes`):
* Lemma 29 (`michelen2022.tex:875`) prints $(r / R)^{-c/\delta}$ for $r < R$; the decaying bound
  needed as $R \to \infty$ has positive exponent $C (r / R)^{c/\delta}$ (`lem_upper_bound`), which
  implies the printed negative-exponent display (`lem_upper_bound_printed_exponent`).
* Observation 11 (`michelen2022.tex:498`) requires $\delta \leq 2\pi$ (`obs_B_motion_hits_side`);
  at $\delta = 4\pi, \eta = 1/4$, $(\delta - \gamma)/2 = 3\pi/2 > \pi$ and $R(4\pi, \pi)$ wraps
  into a closed annulus meeting the top ray in two harmonic-measure-zero points
  (`obs_B_motion_hits_side_counterexample_four_pi`).
-/

public section

noncomputable section

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Complex–Euclidean Brownian Bridge and Analytic Pullback Helpers -/

/-- Stopped planar Brownian motion `planarDisplacedBM z W` at first exit from `U` (totalized to
`0` if `firstExitTime` is `⊤`). -/
abbrev exitPt {Ω : Type*} (z : ℂ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (U : Set ℂ) (ω : Ω) : ℂ :=
  planarDisplacedBM z W ((firstExitTime (planarDisplacedBM z W) U ω).untopD 0) ω

/-- Unfolding identity for `exitPt`. -/
theorem exitPt_def {Ω : Type*} (z : ℂ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (U : Set ℂ) (ω : Ω) :
    exitPt z W U ω =
      planarDisplacedBM z W ((firstExitTime (planarDisplacedBM z W) U ω).untopD 0) ω :=
  rfl

/-- Almost-everywhere set inclusion implies monotonicity of `Measure.real`. -/
lemma probReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

/-- Coercing `x.untopD 0` back to `WithTop ℝ≥0` equals `x` when `x < ⊤`. -/
lemma coe_untopD_zero {x : WithTop ℝ≥0} (hx : x < ⊤) :
    ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = x := by
  rcases WithTop.ne_top_iff_exists.mp hx.ne with ⟨t, ht⟩; rw [← ht]; rfl

/-- Coercing `x.untopD 0` back to `WithTop ℝ≥0` is always at most `x`. -/
lemma coe_untopD_zero_le (x : WithTop ℝ≥0) :
    ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ x := by
  by_cases hx : x = ⊤ <;> [simp [hx]; exact (coe_untopD_zero (lt_top_iff_ne_top.mpr hx)).le]

private def euclidToComplexLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma planarDisplacedBM_eq_euclid {Ω : Type*} (z : ℂ) (W : Fin 2 → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : planarDisplacedBM z W t ω =
      euclidToComplexLIE (euclideanDisplacedProcess (euclidToComplexLIE.symm z) W t ω) := by
  rw [planarDisplacedBM_apply, euclidToComplexLIE,
    Complex.orthonormalBasisOneI_repr_symm_apply, euclideanDisplacedProcess_apply,
    euclideanDisplacedProcess_apply, LinearIsometryEquiv.symm_symm,
    Complex.orthonormalBasisOneI_repr_apply]
  apply Complex.ext <;> simp [add_assoc]

private lemma firstExitTime_planarDisplacedBM_eq {Ω : Type*} (z : ℂ)
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (U : Set ℂ) (ω : Ω) :
    firstExitTime (planarDisplacedBM z W) U ω = firstExitTime
      (euclideanDisplacedProcess (euclidToComplexLIE.symm z) W)
      (euclidToComplexLIE ⁻¹' U) ω := by
  simp only [firstExitTime_apply, planarDisplacedBM_eq_euclid, Set.mem_preimage]

/-- Extracts a continuous, a.e.-equal planar Brownian modification with measurable exit points and
a.s. finite exit times from bounded open sets. -/
lemma exists_clean_planarDisplacedBM {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) (z : ℂ) :
    ∃ W' : Fin 2 → ℝ≥0 → Ω → ℝ, IsIndepBrownian W' P ∧
      (∀ ω, Continuous (planarDisplacedBM z W' · ω)) ∧ (∀ ω, planarDisplacedBM z W' 0 ω = z) ∧
      (∀ {U : Set ℂ}, IsOpen U → Measurable (exitPt z W' U)) ∧
      (∀ {U : Set ℂ}, IsBounded U →
        ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W') U ω < ⊤) ∧
      (∀ U : Set ℂ, ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W) U ω =
        firstExitTime (planarDisplacedBM z W') U ω ∧ exitPt z W U ω = exitPt z W' U ω) := by
  let e := euclidToComplexLIE
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X' := euclideanDisplacedProcess (e.symm z) W'
  have hX'_c : ∀ ω, Continuous (X' · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess _ (hW'_cont · ω)
  have hX'_a : Adapted ℱ X' := adapted_euclideanDisplacedProcess _ fun i ↦ hW'_filt.2.2.1 i
  refine ⟨W', hW'_ind, fun ω ↦ by
      rw [show (fun t ↦ planarDisplacedBM z W' t ω) = fun t ↦ e (X' t ω) from
        funext fun t ↦ planarDisplacedBM_eq_euclid z W' t ω]; exact e.continuous.comp (hX'_c ω),
    fun ω ↦ by simp [planarDisplacedBM_apply, hW'_zero 0 ω, hW'_zero 1 ω], fun {U} hUo ↦ ?_,
    fun {U} hUb ↦ ?_, fun U ↦ ?_⟩
  · have hst := hX'_a.isStoppingTime_firstExitTime hX'_c (hUo.preimage e.continuous)
    rw [show exitPt z W' U = fun ω ↦ e (X' ((firstExitTime X' (e ⁻¹' U) ω).untopD 0) ω) from
      funext fun ω ↦ (congrArg (fun τ ↦ planarDisplacedBM z W' (τ.untopD 0) ω)
        (firstExitTime_planarDisplacedBM_eq z W' U ω)).trans
        (planarDisplacedBM_eq_euclid z W' _ ω)]
    exact e.continuous.measurable.comp
      ((measurable_stopped_untopD hX'_a hX'_c hst).mono hst.measurableSpace_le le_rfl)
  · rw [show firstExitTime (planarDisplacedBM z W') U = firstExitTime X' (e ⁻¹' U) from
      funext (firstExitTime_planarDisplacedBM_eq z W' U)]
    exact hW'_ind.ae_firstExitTime_lt_top_of_isBounded (e.symm z)
      (let ⟨C, hC⟩ := hUb.exists_norm_le;
        isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx ↦ by simpa using hC _ hx⟩)
  · filter_upwards [hWW'] with ω hω
    have hp : ∀ t, planarDisplacedBM z W t ω = planarDisplacedBM z W' t ω :=
      fun t ↦ by simp [planarDisplacedBM_apply, hω 0 t, hω 1 t]
    have ht : firstExitTime (planarDisplacedBM z W) U ω =
        firstExitTime (planarDisplacedBM z W') U ω := by
      simp only [firstExitTime_apply]; simp_rw [hp]
    exact ⟨ht, by dsimp only [exitPt]; rw [ht, hp]⟩

/-- Harmonic optional stopping identity for planar Brownian motion on bounded open sets. -/
lemma integral_stopped_planarDisplacedBM_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U : Set ℂ} (hUo : IsOpen U) (hUb : IsBounded U) {z : ℂ} (hz : z ∈ U)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u (closure U)) : ∫ ω, u (exitPt z W U ω) ∂P = u z := by
  let e := euclidToComplexLIE
  have hmain := hW.integral_stopped_eq_of_harmonicOnNhd_closure (hUo.preimage e.continuous)
    (let ⟨C, hC⟩ := hUb.exists_norm_le;
      isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx ↦ by simpa using hC _ hx⟩)
    (by change e (e.symm z) ∈ U; simpa [e] using hz)
    (((TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff e).mpr hu).mono
      (e.continuous.closure_preimage_subset U))
  rw [show (fun ω ↦ u (exitPt z W U ω)) = fun ω ↦ (u ∘ e) (euclideanDisplacedProcess (e.symm z) W
        ((firstExitTime (euclideanDisplacedProcess (e.symm z) W) (e ⁻¹' U) ω).untopD 0) ω) from
      funext fun ω ↦ congrArg u ((congrArg (fun τ ↦ planarDisplacedBM z W (τ.untopD 0) ω)
        (firstExitTime_planarDisplacedBM_eq z W U ω)).trans
        (planarDisplacedBM_eq_euclid z W _ ω)),
    hmain]
  simp [e]

/-- Equality of exit-point hitting probabilities for a.e.-equal Brownian paths. -/
lemma exitPt_probReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ℂ} {W W' : Fin 2 → ℝ≥0 → Ω → ℝ} {U A : Set ℂ}
    (hae : ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W) U ω =
      firstExitTime (planarDisplacedBM z W') U ω ∧ exitPt z W U ω = exitPt z W' U ω) :
    P.real {ω : Ω | exitPt z W U ω ∈ A} = P.real {ω : Ω | exitPt z W' U ω ∈ A} :=
  measureReal_congr (by
    filter_upwards [hae] with ω ⟨_, hp⟩; exact ⟨fun h ↦ hp ▸ h, fun h ↦ hp.symm ▸ h⟩)

/-- Upper bound on planar Brownian exit probability via a harmonic superharmonic barrier. -/
lemma planarExit_probReal_le_of_harmonic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U A : Set ℂ} (hUo : IsOpen U) (hUb : IsBounded U) (hAm : MeasurableSet A)
    {z : ℂ} (hz : z ∈ U) {h : ℂ → ℝ} (hh : HarmonicOnNhd h (closure U))
    (hnonneg : ∀ w ∈ frontier U, 0 ≤ h w) (hA : ∀ w ∈ frontier U, w ∈ A → 1 ≤ h w) :
    P.real {ω : Ω | exitPt z W U ω ∈ A} ≤ h z := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W', hW'_ind, hB'_cont, hB'_zero, hB'_meas, hB'_fin, hB'_ae⟩ :=
    exists_clean_planarDisplacedBM hW z
  have hev_m : MeasurableSet {ω : Ω | exitPt z W' U ω ∈ A} := hAm.preimage (hB'_meas hUo)
  rw [exitPt_probReal_eq (hB'_ae U), show P.real {ω : Ω | exitPt z W' U ω ∈ A} =
      ∫ ω, ({ω' : Ω | exitPt z W' U ω' ∈ A}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
      rw [integral_indicator_const _ hev_m, smul_eq_mul, mul_one],
    ← integral_stopped_planarDisplacedBM_eq hW'_ind hUo hUb hz hh]
  obtain ⟨M, hM⟩ :=
    (hUb.isCompact_closure.image_of_continuousOn hh.continuousOn).isBounded.exists_norm_le
  have hmem_cl : ∀ ω, exitPt z W' U ω ∈ closure U := fun ω ↦ mem_closure_of_le_firstExitTime
    (hB'_cont ω) (subset_closure (by rw [hB'_zero ω]; exact hz)) (coe_untopD_zero_le _)
  refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hev_m) (Integrable.of_bound
    ((continuousOn_iff_continuous_domRestrict.mp hh.continuousOn).measurable.comp
      (Measurable.subtype_mk (h := hmem_cl) (hB'_meas hUo))).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ hM _ ⟨_, hmem_cl ω, rfl⟩)) ?_
  filter_upwards [hB'_fin hUb] with ω hfin
  have hfr := mem_frontier_of_firstExitTime_lt_top hUo (hB'_cont ω)
    (by rw [hB'_zero ω]; exact hz) hfin
  by_cases hm : exitPt z W' U ω ∈ A
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | exitPt z W' U ω' ∈ A} from hm)]; exact hA _ hfr hm
  · rw [Set.indicator_of_notMem (show ω ∉ {ω' | exitPt z W' U ω' ∈ A} from hm)]
    exact hnonneg _ hfr

/-- Lower bound on planar Brownian exit probability via a harmonic subharmonic barrier. -/
lemma planarExit_probReal_ge_of_harmonic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U A : Set ℂ} (hUo : IsOpen U) (hUb : IsBounded U) (hAm : MeasurableSet A)
    {z : ℂ} (hz : z ∈ U) {h : ℂ → ℝ} (hh : HarmonicOnNhd h (closure U))
    (hle_zero : ∀ w ∈ frontier U, w ∉ A → h w ≤ 0)
    (hle_one : ∀ w ∈ frontier U, w ∈ A → h w ≤ 1) :
    h z ≤ P.real {ω : Ω | exitPt z W U ω ∈ A} := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W', hW'_ind, _, _, hB'_meas, _, hB'_ae⟩ := exists_clean_planarDisplacedBM hW z
  have hcomp := planarExit_probReal_le_of_harmonic hW'_ind hUo hUb hAm.compl hz
    (fun w hw ↦ (harmonicAt_const (1 : ℝ)).sub (hh w hw))
    (fun w hw ↦ by
      simp only [Pi.sub_apply]
      by_cases hwA : w ∈ A <;> [linarith [hle_one w hw hwA]; linarith [hle_zero w hw hwA]])
    (fun w hw hwAc ↦ by simp only [Pi.sub_apply]; linarith [hle_zero w hw hwAc])
  change P.real ((fun ω ↦ exitPt z W' U ω) ⁻¹' A)ᶜ ≤ 1 - h z at hcomp
  rw [MeasureTheory.measureReal_compl (hAm.preimage (hB'_meas hUo)), probReal_univ] at hcomp
  rw [exitPt_probReal_eq (hB'_ae U)]
  change h z ≤ P.real ((fun ω ↦ exitPt z W' U ω) ⁻¹' A); linarith

/-- Precomposition of a harmonic function with a complex-analytic map is harmonic. -/
lemma harmonicAt_comp_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (g z)) (hg : AnalyticAt ℂ g z) : HarmonicAt (fun w ↦ u (g w)) z := by
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt (f := u)) (g z) hu
  obtain ⟨F, hF_ana, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq fun _ hw ↦ hr_sub hw
  refine (harmonicAt_congr_nhds ?_).mpr
    ((hF_ana (g z) (Metric.mem_ball_self hr0)).comp hg).harmonicAt_re
  filter_upwards [hg.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g z) hr0)] with _ hw
  exact (hF_re hw).symm

/-- Scaling inside the base of a real complex power for positive real scalars. -/
lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (w : ℂ) (x : ℝ) :
    ((r : ℂ) * w) ^ (x : ℂ) = ((r ^ x : ℝ) : ℂ) * w ^ (x : ℂ) := by
  by_cases hw : w = 0 <;> [by_cases hx : x = 0 <;> simp [hw, hx]; skip]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hw),
    Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hr hw, add_mul, Complex.exp_add,
    Complex.ofReal_cpow hr.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le]

/-- Complex power in polar coordinates when the angle lies in `(-π, π]`. -/
lemma polar_cpow_eq {ρ θ β : ℝ} (hρ : 0 < ρ) (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (β : ℂ) =
      ((ρ ^ β : ℝ) : ℂ) * Complex.exp (((β * θ : ℝ) : ℂ) * Complex.I) := by
  rw [ofReal_mul_cpow hρ, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [hθ₁]) (by simp [hθ₂])]; congr 2; push_cast; ring

/-- Polar representation of `e^{iφ} w` in terms of `‖w‖` and `arg w + φ`. -/
lemma rot_norm_mul_exp_arg (w : ℂ) (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * w =
      (‖w‖ : ℂ) * Complex.exp (((Complex.arg w + φ : ℝ) : ℂ) * Complex.I) := by
  nth_rw 1 [(Complex.norm_mul_exp_arg_mul_I w).symm]
  rw [← mul_assoc, mul_comm (Complex.exp _) (‖w‖ : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Argument of `e^{iθ} w` when `θ` and `arg w + θ` lie in `(-π, π]`. -/
lemma arg_mul_exp_I {w : ℂ} (hw : w ≠ 0) {θ : ℝ} (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi)
    (hlo : -Real.pi < Complex.arg w + θ) (hhi : Complex.arg w + θ ≤ Real.pi) :
    Complex.arg (Complex.exp (Complex.I * (θ : ℂ)) * w) = Complex.arg w + θ := by
  have hθ : Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
    rw [Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩
  rw [mul_comm Complex.I, mul_comm _ w,
    Complex.arg_mul hw (Complex.exp_ne_zero _) (by rw [hθ]; exact ⟨hlo, hhi⟩), hθ]

/-- Rotating a sector element with `arg w ∈ [0, δ]` by `-δ / 2` lands in `Complex.slitPlane`. -/
lemma rot_neg_half_slit {w : ℂ} (hw : w ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi)
    (ha0 : 0 ≤ Complex.arg w) (haδ : Complex.arg w ≤ δ) :
    Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * w ∈ Complex.slitPlane := by
  rw [show Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * w =
      Complex.exp (Complex.I * ((-δ / 2 : ℝ) : ℂ)) * w by congr 2; push_cast; ring]
  have := arg_mul_exp_I (w := w) (θ := -δ / 2) hw (by linarith [Real.pi_pos]) (by linarith)
    (by linarith [Real.pi_pos]) (by linarith)
  exact Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith, mul_ne_zero (Complex.exp_ne_zero _) hw⟩

/-- Norm and principal argument of `ρ e^{iθ}` for `ρ > 0` and `θ ∈ (-π, π]`. -/
lemma norm_and_arg_polar {ρ θ : ℝ} (hρ : 0 < ρ) (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = ρ ∧
      Complex.arg ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = θ :=
  ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one], by
    rw [mul_comm (ρ : ℂ), arg_mul_exp_I (Complex.ofReal_ne_zero.mpr hρ.ne') hθ₁ hθ₂
      (by rw [Complex.arg_ofReal_of_nonneg hρ.le, zero_add]; exact hθ₁)
      (by rw [Complex.arg_ofReal_of_nonneg hρ.le, zero_add]; exact hθ₂),
      Complex.arg_ofReal_of_nonneg hρ.le, zero_add]⟩

/-! ### Sector and Annulus Topology Helpers -/

/-- Interior of a closed complex annulus `{z : a ≤ ‖z‖ ≤ b}` for `0 < a`. -/
lemma interior_annulus_eq {a b : ℝ} (ha : 0 < a) :
    interior {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} = {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ (((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).subset_interior_iff
    (t := {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}) |>.mpr fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩) hz⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le ha (interior_subset hz).1
  let g : ℝ → ℂ := fun t ↦ ((t / ‖z‖ : ℝ) : ℂ) * z
  have hnhds : Set.Icc a b ∈ 𝓝 ‖z‖ := by
    filter_upwards [(by fun_prop : Continuous g).continuousAt.preimage_mem_nhds
      (by rw [show g ‖z‖ = z by dsimp [g]; rw [div_self hz0.ne', Complex.ofReal_one, one_mul]]
          exact isOpen_interior.mem_nhds hz), Ioi_mem_nhds hz0] with t ht ht0
    have hgn : ‖g t‖ = t := by simp only [g, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ht0.le hz0.le), div_mul_cancel₀ _ hz0.ne']
    exact ⟨hgn ▸ (interior_subset ht).1, hgn ▸ (interior_subset ht).2⟩
  simpa [interior_Icc] using mem_interior_iff_mem_nhds.mpr hnhds

/-- Interior of `sector α β` when `-π < α` and `β < π`. -/
lemma interior_sector_eq {α β : ℝ} (hα : -Real.pi < α) (hβ : β < Real.pi) :
    interior (sector α β) = {z : ℂ | z ≠ 0 ∧ α < Complex.arg z ∧ Complex.arg z < β} := by
  ext z; constructor
  · intro hz; obtain ⟨hz_ne, ha, hb⟩ := mem_sector_iff.mp (interior_subset hz)
    let g : ℝ → ℂ := fun θ ↦ (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hnhds : Set.Icc α β ∈ 𝓝 (Complex.arg z) := by
      filter_upwards [(by fun_prop : Continuous g).continuousAt.preimage_mem_nhds
        (by rw [show g (Complex.arg z) = z by simp [g, mul_comm Complex.I]]
            exact isOpen_interior.mem_nhds hz),
        Ioo_mem_nhds (lt_of_lt_of_le hα ha) (lt_of_le_of_lt hb hβ)] with θ hθ1 hθ2
      have hs := mem_sector_iff.mp (interior_subset hθ1)
      have harg_g := (norm_and_arg_polar (norm_pos_iff.mpr hz_ne) hθ2.1 hθ2.2.le).2
      exact ⟨harg_g ▸ hs.2.1, harg_g ▸ hs.2.2⟩
    refine ⟨hz_ne, ?_⟩; simpa [interior_Icc] using mem_interior_iff_mem_nhds.mpr hnhds
  · rintro ⟨hz_ne, h1, h2⟩
    have hOo : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ α < Complex.arg w ∧ Complex.arg w < β} :=
      isOpen_iff_mem_nhds.mpr fun w ⟨hslit, hw1, hw2⟩ ↦ by
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds hslit,
          (Complex.continuousAt_arg hslit).preimage_mem_nhds (Ioo_mem_nhds hw1 hw2)] with ξ h1'
            h2'
        exact ⟨h1', h2'.1, h2'.2⟩
    exact (hOo.subset_interior_iff.mpr fun _ ⟨hs, hw1, hw2⟩ ↦
      mem_sector_iff.mpr ⟨(Complex.mem_slitPlane_iff_arg.mp hs).2, hw1.le, hw2.le⟩)
      ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith, hz_ne⟩, h1, h2⟩

/-- Equivalence between `0 < z.im` and `z ≠ 0 ∧ 0 < arg z ∧ arg z < π`. -/
lemma im_pos_iff_arg_in_zero_pi {z : ℂ} :
    0 < z.im ↔ z ≠ 0 ∧ 0 < Complex.arg z ∧ Complex.arg z < Real.pi := by
  constructor
  · intro him; have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at him
    refine ⟨hne, ?_, lt_of_le_of_ne (Complex.arg_le_pi z)
      fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).2]⟩
    by_contra hle; push Not at hle; rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [Complex.arg_neg_iff.mp hlt]
    · have hp := (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [heq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hp
      linarith [show z.im = 0 by rw [hp, Complex.ofReal_im]]
  · rintro ⟨hne, h0, hπ⟩
    have him_eq : z.im = ‖z‖ * Real.sin (Complex.arg z) := by
      nth_rw 1 [(Complex.norm_mul_exp_arg_mul_I z).symm]; simp [Complex.exp_ofReal_mul_I]
    rw [him_eq]; exact mul_pos (norm_pos_iff.mpr hne) (Real.sin_pos_of_pos_of_lt_pi h0 hπ)

/-- Interior of `sector 0 δ` for `δ ≤ π`. -/
lemma interior_sector_zero_eq {δ : ℝ} (hδπ : δ ≤ Real.pi) :
    interior (sector 0 δ) = {z : ℂ | z ≠ 0 ∧ 0 < Complex.arg z ∧ Complex.arg z < δ} := by
  rcases lt_or_eq_of_le hδπ with hlt | rfl
  · exact interior_sector_eq (neg_lt_zero.mpr Real.pi_pos) hlt
  · have hsec_pi : sector 0 Real.pi = {z : ℂ | z ≠ 0 ∧ 0 ≤ z.im} := by
      ext z; rw [mem_sector_iff]
      refine ⟨fun ⟨hne, h0, _⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, him⟩ ↦ ⟨hne, ?_, Complex.arg_le_pi z⟩⟩
      · by_contra h; linarith [Complex.arg_neg_iff.mpr (not_le.mp h)]
      · by_contra h; linarith [Complex.arg_neg_iff.mp (not_le.mp h)]
    ext z; change z ∈ interior (sector 0 Real.pi) ↔
      z ≠ 0 ∧ 0 < Complex.arg z ∧ Complex.arg z < Real.pi
    rw [← im_pos_iff_arg_in_zero_pi, hsec_pi]
    refine ⟨fun hz ↦ ?_, fun him ↦ ((isOpen_lt continuous_const Complex.continuous_im)
      |>.subset_interior_iff (t := {w : ℂ | w ≠ 0 ∧ 0 ≤ w.im}) |>.mpr
      fun w hw ↦ ⟨fun h0 ↦ by simp [h0] at hw, hw.le⟩) him⟩
    obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
    have hmem : z - ((r / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
    have him := (interior_subset (hr_sub hmem)).2; simp at him; linarith

/-- Compactness of a closed sector intersected with a symmetric annulus. -/
lemma isCompact_sector_annulus {α β M₀ : ℝ} (hM₀ : 0 < M₀) (hα : -Real.pi < α)
    (hβ : β ≤ Real.pi) : IsCompact (sector α β ∩ {z : ℂ | M₀⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ M₀}) := by
  by_cases hαβ : α ≤ β
  · suffices sector α β ∩ {z : ℂ | M₀⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ M₀} =
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ''
          (Set.Icc M₀⁻¹ M₀ ×ˢ Set.Icc α β) by
      rw [this]; exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    ext z; refine ⟨fun ⟨hz_s, hlo, hhi⟩ ↦ ?_, fun ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, ⟨hθ1, hθ2⟩⟩, h⟩ ↦ ?_⟩
    · obtain ⟨_, ha, hb⟩ := mem_sector_iff.mp hz_s
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨hlo, hhi⟩, ⟨ha, hb⟩⟩, by simp [mul_comm Complex.I]⟩
    · have hρ0 : 0 < ρ := (inv_pos.mpr hM₀).trans_le hρ1
      obtain ⟨hn, ha⟩ := norm_and_arg_polar hρ0 (hα.trans_le hθ1) (hθ2.trans hβ)
      change (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = z at h; rw [← h]
      exact ⟨mem_sector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
        (Complex.exp_ne_zero _), by rw [ha]; exact hθ1, by rw [ha]; exact hθ2⟩,
        by rw [hn]; exact hρ1, by rw [hn]; exact hρ2⟩
  · have hemp : sector α β ∩ {z : ℂ | M₀⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ M₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ hαβ <|
        (mem_sector_iff.mp hz.1).2.1.trans (mem_sector_iff.mp hz.1).2.2
    rw [hemp]; exact isCompact_empty

/-- Compactness of the truncated sector `truncSector R δ`. -/
lemma isCompact_truncSector {R δ : ℝ} (hR : 0 < R) (hδπ : δ ≤ Real.pi) :
    IsCompact (truncSector R δ) := by
  rw [show truncSector R δ = sector 0 δ ∩ {z : ℂ | R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R} by
    ext z; simp [mem_truncSector_iff]]
  exact isCompact_sector_annulus hR (neg_lt_zero.mpr Real.pi_pos) hδπ

/-- Interior characterization of `truncSector R δ` for `1 < R`. -/
lemma interior_truncSector_eq {R δ : ℝ} (hR : 1 < R) :
    interior (truncSector R δ) = {z : ℂ | z ∈ interior (sector 0 δ) ∧ R⁻¹ < ‖z‖ ∧ ‖z‖ < R} := by
  rw [show truncSector R δ = sector 0 δ ∩ {z : ℂ | R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R} by
      ext z; simp [mem_truncSector_iff],
    interior_inter, interior_annulus_eq (inv_pos.mpr (by linarith))]; rfl

private lemma isClosed_truncSectorArcs (R δ : ℝ) : IsClosed (truncSectorArcs R δ) := by
  rw [show truncSectorArcs R δ = frontier (interior (truncSector R δ)) ∩
      ({z : ℂ | ‖z‖ = R} ∪ {z : ℂ | ‖z‖ = R⁻¹}) by ext z; simp [mem_truncSectorArcs_iff]]
  exact isClosed_frontier.inter ((isClosed_eq continuous_norm continuous_const).union
    (isClosed_eq continuous_norm continuous_const))

/-! ### Truncated-Sector Arc Exit Bound and Almost-Sure Sector Exit -/

private lemma sector_arc_exit_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) {R δ : ℝ}
    (hR : 1 < R) (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) {z : ℂ} (hz : z ∈ interior (truncSector R δ)) :
    P.real {ω : Ω | exitPt z W (interior (truncSector R δ)) ω ∈ truncSectorArcs R δ} ≤
      Real.sqrt 2 * (‖z‖ ^ (Real.pi / (2 * δ)) + ‖z‖ ^ (-(Real.pi / (2 * δ)))) *
        R ^ (-(Real.pi / (2 * δ))) := by
  have hR0 : 0 < R := by linarith
  have hα0 : 0 < Real.pi / (2 * δ) := div_pos Real.pi_pos (mul_pos two_pos hδ0)
  have hcl_sub : closure (interior (truncSector R δ)) ⊆ truncSector R δ :=
    (isCompact_truncSector hR0 hδπ).isClosed.closure_subset_iff.mpr interior_subset
  let H : ℂ → ℝ := fun w ↦
    ((Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * w) ^ ((Real.pi / (2 * δ) : ℝ) : ℂ) +
      (Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * w) ^
        ((-(Real.pi / (2 * δ)) : ℝ) : ℂ)).re
  have hval : ∀ w ∈ truncSector R δ, H w = (‖w‖ ^ (Real.pi / (2 * δ)) +
      ‖w‖ ^ (-(Real.pi / (2 * δ)))) * Real.cos ((Real.pi / (2 * δ)) * (Complex.arg w - δ / 2)) :=
    fun w hw ↦ by
      obtain ⟨hw_ne, harg0, _⟩ := mem_sector_iff.mp (mem_truncSector_iff.mp hw).1
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hrot : Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * w =
          (‖w‖ : ℂ) * Complex.exp (((Complex.arg w - δ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [show -Complex.I * ((δ / 2 : ℝ) : ℂ) = Complex.I * ((-δ / 2 : ℝ) : ℂ) by
              push_cast; ring,
          rot_norm_mul_exp_arg, show Complex.arg w + -δ / 2 = Complex.arg w - δ / 2 by ring]
      have ha1 : -Real.pi < Complex.arg w - δ / 2 := by linarith only [Real.pi_pos, hδπ, harg0]
      have ha2 : Complex.arg w - δ / 2 ≤ Real.pi := by linarith only [Complex.arg_le_pi w, hδ0]
      dsimp only [H]; rw [hrot, polar_cpow_eq hw_pos ha1 ha2, polar_cpow_eq hw_pos ha1 ha2]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]; ring
  have hangle_le : ∀ w ∈ truncSector R δ,
      |(Real.pi / (2 * δ)) * (Complex.arg w - δ / 2)| ≤ Real.pi / 4 := fun w hw ↦ by
    obtain ⟨_, ha0, haδ⟩ := mem_sector_iff.mp (mem_truncSector_iff.mp hw).1
    rw [abs_mul, abs_of_pos hα0]
    refine (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [ha0],
      by linarith only [haδ]⟩ : |Complex.arg w - δ / 2| ≤ δ / 2) hα0.le).trans_eq ?_
    field_simp [hδ0.ne']; ring
  let sc : ℝ := Real.sqrt 2 / R ^ (Real.pi / (2 * δ))
  have hsc_pos : 0 < sc :=
    div_pos (Real.sqrt_pos.mpr two_pos) (Real.rpow_pos_of_pos hR0 (Real.pi / (2 * δ)))
  have hprob := planarExit_probReal_le_of_harmonic hW isOpen_interior
    ((isCompact_truncSector hR0 hδπ).isBounded.subset interior_subset)
    (isClosed_truncSectorArcs R δ).measurableSet hz (h := sc • H)
    (fun w hw ↦ by
      obtain ⟨hw_ne, ha0, haδ⟩ := mem_sector_iff.mp (mem_truncSector_iff.mp (hcl_sub hw)).1
      have hslit := rot_neg_half_slit hw_ne hδ0 hδπ ha0 haδ
      have hana : AnalyticAt ℂ (fun ξ ↦ Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) * ξ) w :=
        analyticAt_const.mul analyticAt_id
      exact (((hana.cpow analyticAt_const hslit).add
        (hana.cpow analyticAt_const hslit)).harmonicAt_re).const_smul)
    (fun w hw ↦ by
      have hw_t := hcl_sub hw.1
      have hpos := norm_pos_iff.mpr (mem_sector_iff.mp (mem_truncSector_iff.mp hw_t).1).1
      have ha := abs_le.mp (hangle_le w hw_t)
      simp only [Pi.smul_apply, smul_eq_mul, hval w hw_t]
      exact mul_nonneg hsc_pos.le (mul_nonneg (add_nonneg (Real.rpow_nonneg hpos.le _)
        (Real.rpow_nonneg hpos.le _)) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith only [Real.pi_pos, ha.1], by linarith only [Real.pi_pos, ha.2]⟩)))
    (fun w _ hwA ↦ by
      obtain ⟨hw_fr, hnorm_or⟩ := mem_truncSectorArcs_iff.mp hwA; have hw_t := hcl_sub hw_fr.1
      have hcos_ge : 1 / Real.sqrt 2 ≤ Real.cos ((Real.pi / (2 * δ)) * (Complex.arg w - δ / 2)) :=
        by
        rw [show 1 / Real.sqrt 2 = Real.cos (Real.pi / 4) by
            rw [Real.cos_pi_div_four, div_eq_div_iff (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero]
            nlinarith only [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)],
          ← Real.cos_abs ((Real.pi / (2 * δ)) * (Complex.arg w - δ / 2))]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith only [Real.pi_pos]) (hangle_le w hw_t)
      have hrpow_ge :
          R ^ (Real.pi / (2 * δ)) ≤ ‖w‖ ^ (Real.pi / (2 * δ)) + ‖w‖ ^ (-(Real.pi / (2 * δ))) := by
        rcases hnorm_or with hR_eq | hRinv_eq
        · rw [hR_eq]; exact le_add_of_nonneg_right (Real.rpow_nonneg hR0.le _)
        · rw [hRinv_eq, Real.rpow_neg (inv_nonneg.mpr hR0.le), Real.inv_rpow hR0.le, inv_inv]
          exact le_add_of_nonneg_left (inv_nonneg.mpr (Real.rpow_nonneg hR0.le _))
      simp only [Pi.smul_apply, smul_eq_mul, hval w hw_t]
      rw [show (1 : ℝ) = sc * (R ^ (Real.pi / (2 * δ)) * (1 / Real.sqrt 2)) by
        dsimp only [sc]; field_simp [(Real.sqrt_pos.mpr two_pos).ne',
          (Real.rpow_pos_of_pos hR0 (Real.pi / (2 * δ))).ne']]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hrpow_ge hcos_ge (by positivity)
        ((Real.rpow_nonneg hR0.le _).trans hrpow_ge)) hsc_pos.le)
  have hz_pos :=
    norm_pos_iff.mpr (mem_sector_iff.mp (mem_truncSector_iff.mp (interior_subset hz)).1).1
  simp only [Pi.smul_apply, smul_eq_mul] at hprob
  have hHz_le : H z ≤ ‖z‖ ^ (Real.pi / (2 * δ)) + ‖z‖ ^ (-(Real.pi / (2 * δ))) := by
    rw [hval z (interior_subset hz)]
    exact mul_le_of_le_one_right (add_nonneg (Real.rpow_nonneg hz_pos.le _)
      (Real.rpow_nonneg hz_pos.le _)) (Real.cos_le_one _)
  exact hprob.trans ((mul_le_mul_of_nonneg_left hHz_le hsc_pos.le).trans_eq <| by
    dsimp only [sc]; rw [Real.rpow_neg hR0.le]; ring)

/-- Lemma 29 (Appendix A): polynomial decay bound on the probability
that planar Brownian motion started at $z$ with $\|z\| = r \in (1, R)$ exits the truncated
sector $S_R(0, \delta)$ along its circular arcs $S_R^*(0, \delta)$ for $\delta \in (0, \pi]$. -/
theorem lem_upper_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {W : Fin 2 → ℝ≥0 → Ω → ℝ} {δ r R : ℝ} {z : ℂ},
        IsIndepBrownian W P → 0 < δ → δ ≤ Real.pi → 1 < r → r < R →
        z ∈ interior (truncSector R δ) → ‖z‖ = r →
        let B := planarDisplacedBM z W
        let T := firstExitTime B (interior (truncSector R δ))
        P.real {ω : Ω | B ((T ω).untopD 0) ω ∈ truncSectorArcs R δ} ≤ C * (r / R) ^ (c / δ) := by
  refine ⟨2 * Real.sqrt 2, Real.pi / 2, by positivity, by positivity,
    fun {Ω _ P W δ r R z} hW hδ0 hδπ hr1 hrR hz hzr ↦ ?_⟩
  dsimp only; have hr0 : 0 < r := lt_trans zero_lt_one hr1; have hR0 : 0 < R := lt_trans hr0 hrR
  let α : ℝ := Real.pi / (2 * δ)
  have hprob := sector_arc_exit_le hW (hr1.trans hrR) hδ0 hδπ hz
  dsimp only [exitPt] at hprob; rw [hzr] at hprob
  have hr_sum : r ^ α + r ^ (-α) ≤ 2 * r ^ α := by
    linarith only [Real.rpow_le_rpow_of_exponent_le hr1.le
      (by have : 0 < α := div_pos Real.pi_pos (mul_pos two_pos hδ0); linarith only [this] :
        -α ≤ α)]
  refine hprob.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_sum
    (Real.sqrt_nonneg 2)) (Real.rpow_nonneg hR0.le _)).trans_eq ?_)
  rw [show (Real.pi / 2) / δ = α by dsimp [α]; ring, Real.div_rpow hr0.le hR0.le,
    Real.rpow_neg hR0.le]; ring

/-- Corollary matching the printed negative exponent $(r / R)^{-c/\delta}$ for $1 < r < R$. -/
theorem lem_upper_bound_printed_exponent :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {W : Fin 2 → ℝ≥0 → Ω → ℝ} {δ r R : ℝ} {z : ℂ},
        IsIndepBrownian W P → 0 < δ → δ ≤ Real.pi → 1 < r → r < R →
        z ∈ interior (truncSector R δ) → ‖z‖ = r →
        let B := planarDisplacedBM z W
        let T := firstExitTime B (interior (truncSector R δ))
        P.real {ω : Ω | B ((T ω).untopD 0) ω ∈ truncSectorArcs R δ} ≤
          C * (r / R) ^ (-(c / δ)) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := lem_upper_bound
  refine ⟨C, c, hC, hc, fun {Ω _ P W δ r R z} hW hδ0 hδπ hr1 hrR hz hzr ↦ ?_⟩
  have hratio : 0 < r / R := div_pos (by linarith) (by linarith)
  have h1 : (r / R) ^ (c / δ) ≤ 1 :=
    Real.rpow_le_one hratio.le (div_le_one_of_le₀ hrR.le (by linarith)) (div_pos hc hδ0).le
  refine (hbound hW hδ0 hδπ hr1 hrR hz hzr).trans (mul_le_mul_of_nonneg_left (h1.trans ?_) hC.le)
  rw [Real.rpow_neg hratio.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos hratio _)).mpr h1

/-- Almost sure finiteness and non-vanishing at first exit of `interior (sector 0 δ)`. -/
lemma ae_exit_sector_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) {δ : ℝ} (hδ0 : 0 < δ)
    (hδπ : δ ≤ Real.pi) {z : ℂ} (hz : z ∈ interior (sector 0 δ)) :
    ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W) (interior (sector 0 δ)) ω < ⊤ ∧
      exitPt z W (interior (sector 0 δ)) ω ≠ 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W', hW'_ind, hB'_cont, hB'_zero, _, hB'_fin, hB'_ae⟩ :=
    exists_clean_planarDisplacedBM hW z
  set B' := planarDisplacedBM z W'; set T' := firstExitTime B' (interior (sector 0 δ))
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr ((interior_sector_zero_eq hδπ).subset hz).1
  set Rbase : ℝ := max 2 (2 * max ‖z‖ ‖z‖⁻¹); let α : ℝ := Real.pi / (2 * δ)
  have hα0 : 0 < α := div_pos Real.pi_pos (mul_pos two_pos hδ0)
  let bad : Set Ω := {ω : Ω | ¬ (T' ω < ⊤ ∧ exitPt z W' (interior (sector 0 δ)) ω ≠ 0)}
  have hbad_le : ∀ k : ℕ, P.real bad ≤
      Real.sqrt 2 * (‖z‖ ^ α + ‖z‖ ^ (-α)) * (Rbase + (k : ℝ)) ^ (-α) := fun k ↦ by
    set R : ℝ := Rbase + (k : ℝ)
    have hR1 : 1 < R := by
      linarith [le_max_left (2 : ℝ) (2 * max ‖z‖ ‖z‖⁻¹), Nat.cast_nonneg (α := ℝ) k]
    have hR0 : 0 < R := by linarith
    have hz_in : z ∈ interior (truncSector R δ) := by
      rw [interior_truncSector_eq hR1]
      have hrb1 : 2 * ‖z‖⁻¹ ≤ Rbase :=
        (mul_le_mul_of_nonneg_left (le_max_right ‖z‖ ‖z‖⁻¹) zero_le_two).trans (le_max_right 2 _)
      have hrb2 : 2 * ‖z‖ ≤ Rbase :=
        (mul_le_mul_of_nonneg_left (le_max_left ‖z‖ ‖z‖⁻¹) zero_le_two).trans (le_max_right 2 _)
      exact ⟨hz, (inv_lt_comm₀ hR0 hz_pos).mpr
        (by linarith [inv_pos.mpr hz_pos, Nat.cast_nonneg (α := ℝ) k]),
        by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    set UR := interior (truncSector R δ); have hcp := isCompact_truncSector hR0 hδπ
    have hsub_ae : bad ≤ᵐ[P] {ω : Ω | exitPt z W' UR ω ∈ truncSectorArcs R δ} := by
      filter_upwards [hB'_fin (hcp.isBounded.subset interior_subset)] with ω hfin hbad_ω
      by_contra hnot_arc
      have hfr := mem_frontier_of_firstExitTime_lt_top isOpen_interior (hB'_cont ω)
        (by rw [hB'_zero ω]; exact hz_in) hfin
      obtain ⟨_, hlo_w, hhi_w⟩ :=
        mem_truncSector_iff.mp (hcp.isClosed.closure_subset_iff.mpr interior_subset hfr.1)
      have hlt_w : R⁻¹ < ‖exitPt z W' UR ω‖ ∧ ‖exitPt z W' UR ω‖ < R :=
        ⟨lt_of_le_of_ne hlo_w fun h ↦ hnot_arc (mem_truncSectorArcs_iff.mpr ⟨hfr, Or.inr h.symm⟩),
          lt_of_le_of_ne hhi_w fun h ↦ hnot_arc (mem_truncSectorArcs_iff.mpr ⟨hfr, Or.inl h⟩)⟩
      have hnot_sec : exitPt z W' UR ω ∉ interior (sector 0 δ) := fun hmem_s ↦
        notMem_of_firstExitTime_lt_top isOpen_interior (hB'_cont ω) hfin <| by
          change B' ((firstExitTime B' UR ω).untopD 0) ω ∈ _
          rw [interior_truncSector_eq hR1]; exact ⟨hmem_s, hlt_w.1, hlt_w.2⟩
      have hT'_eq : T' ω = firstExitTime B' UR ω := le_antisymm
        (by rw [← coe_untopD_zero (show firstExitTime B' UR ω < ⊤ from hfin)]
            exact firstExitTime_le_of_notMem hnot_sec)
        (firstExitTime_mono (fun _ hw ↦ ((interior_truncSector_eq hR1).subset hw).1) ω)
      exact hbad_ω ⟨hT'_eq ▸ hfin, by
        dsimp [exitPt, B', T'] at hT'_eq ⊢; rw [hT'_eq]
        exact norm_pos_iff.mp ((inv_pos.mpr hR0).trans hlt_w.1)⟩
    exact (probReal_mono_ae hsub_ae).trans (sector_arc_exit_le hW'_ind hR1 hδ0 hδπ hz_in)
  have htend : Tendsto (fun k : ℕ ↦
      Real.sqrt 2 * (‖z‖ ^ α + ‖z‖ ^ (-α)) * (Rbase + (k : ℝ)) ^ (-α)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop hα0).comp
      (Filter.tendsto_atTop_add_const_left _ Rbase tendsto_natCast_atTop_atTop)).const_mul _
  have hbad_null : P bad = 0 := ((ENNReal.toReal_eq_zero_iff (P bad)).mp (le_antisymm
    (ge_of_tendsto htend (Filter.Eventually.of_forall hbad_le)) measureReal_nonneg)).resolve_right
      (measure_ne_top P bad)
  filter_upwards [ae_iff.mpr hbad_null, hB'_ae (interior (sector 0 δ))] with ω h1 ⟨ht, hp⟩
  have h1' : T' ω < ⊤ ∧ exitPt z W' (interior (sector 0 δ)) ω ≠ 0 := by simpa [bad] using h1
  rw [ht, hp]; exact h1'

/-- Harmonic optional stopping on unbounded open domains via bounded open exhaustions. -/
lemma integral_stopped_planarDisplacedBM_of_exhaustion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U A : Set ℂ} {V : ℕ → Set ℂ} (hVo : ∀ n, IsOpen (V n)) (hVb : ∀ n, IsBounded (V n))
    (hVcl : ∀ n, closure (V n) ⊆ U) (hVmono : Monotone V) (hVunion : (⋃ n, V n) = U)
    {z : ℂ} (hz : z ∈ U)
    (hae : ∀ᵐ ω ∂P, firstExitTime (planarDisplacedBM z W) U ω < ⊤ ∧ exitPt z W U ω ∈ A)
    {u : ℂ → ℝ} (hu_harm : HarmonicOnNhd u U) (hu_cont : ∀ w ∈ A, ContinuousWithinAt u (U ∪ A) w)
    {M : ℝ} (hu_bdd : ∀ w ∈ U ∪ A, |u w| ≤ M) : ∫ ω, u (exitPt z W U ω) ∂P = u z := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W', hW'_ind, hB'_cont, hB'_zero, hB'_meas, _, hB'_ae⟩ :=
    exists_clean_planarDisplacedBM hW z
  set B' := planarDisplacedBM z W'; set T' := firstExitTime B' U
  obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp (by rwa [hVunion])
  let Wn : ℕ → Set ℂ := fun k ↦ V (N₀ + k)
  let τn : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ firstExitTime B' (Wn k)
  have hz_Wn : ∀ k, z ∈ Wn k := fun k ↦ hVmono (Nat.le_add_right N₀ k) hN₀
  have hWn_cl : ∀ k, closure (Wn k) ⊆ U := fun k ↦ hVcl (N₀ + k)
  have hmem_cl : ∀ k ω, exitPt z W' (Wn k) ω ∈ closure (Wn k) := fun k ω ↦
    mem_closure_of_le_firstExitTime (hB'_cont ω)
      (subset_closure (by rw [hB'_zero ω]; exact hz_Wn k)) (coe_untopD_zero_le _)
  have hae_tend : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ u (exitPt z W' (Wn k) ω)) atTop
      (𝓝 (u (exitPt z W' U ω))) := by
    filter_upwards [hae, hB'_ae U] with ω ⟨h1, h2⟩ ⟨ht, hp⟩
    have hT'_fin : T' ω < ⊤ := by change firstExitTime B' U ω < ⊤; exact ht ▸ h1
    have hB'_A : exitPt z W' U ω ∈ A := hp ▸ h2
    let tk : ℕ → ℝ≥0 := fun k ↦ (τn k ω).untopD 0; set tstar : ℝ≥0 := (T' ω).untopD 0
    have hτ_le_T : ∀ k, τn k ω ≤ T' ω :=
      fun k ↦ firstExitTime_mono (subset_closure.trans (hWn_cl k)) ω
    have hτ_fin : ∀ k, τn k ω < ⊤ := fun k ↦ (hτ_le_T k).trans_lt hT'_fin
    have htk_mono : Monotone tk := fun i j hij ↦ WithTop.coe_le_coe.mp <| by
      rw [coe_untopD_zero (hτ_fin i), coe_untopD_zero (hτ_fin j)]
      exact firstExitTime_mono (hVmono (Nat.add_le_add_left hij N₀)) ω
    have htk_le : ∀ k, tk k ≤ tstar := fun k ↦ WithTop.coe_le_coe.mp <| by
      rw [coe_untopD_zero (hτ_fin k), coe_untopD_zero hT'_fin]; exact hτ_le_T k
    have htk_tend : Tendsto tk atTop (𝓝 (⨆ k, tk k)) :=
      tendsto_atTop_ciSup htk_mono ⟨tstar, by rintro _ ⟨k, rfl⟩; exact htk_le k⟩
    have hBs_not_U : B' (⨆ k, tk k) ω ∉ U := by
      rw [← hVunion, Set.mem_iUnion]; push Not; intro m hm_in
      have hnot_ev : ∀ᶠ k in atTop, B' (tk k) ω ∉ V m := by
        filter_upwards [Filter.eventually_ge_atTop m] with k hk hmem_Vm
        exact notMem_of_firstExitTime_lt_top (hVo (N₀ + k)) (hB'_cont ω) (hτ_fin k)
          (hVmono ((Nat.le_add_left m N₀).trans (Nat.add_le_add_left hk N₀)) hmem_Vm)
      obtain ⟨_, hk1, hk2⟩ := (hnot_ev.and (((hB'_cont ω).continuousAt.tendsto.comp
        htk_tend).eventually ((hVo m).mem_nhds hm_in))).exists
      exact hk1 hk2
    have hs_eq : (⨆ k, tk k) = tstar := le_antisymm (ciSup_le htk_le) <|
      WithTop.coe_le_coe.mp <| by
        rw [coe_untopD_zero hT'_fin]; exact firstExitTime_le_of_notMem hBs_not_U
    have hB_tend : Tendsto (fun k ↦ exitPt z W' (Wn k) ω) atTop (𝓝 (exitPt z W' U ω)) := by
      dsimp only [exitPt]
      rw [show (firstExitTime (planarDisplacedBM z W') U ω).untopD 0 = ⨆ k, tk k from hs_eq.symm]
      exact ((hB'_cont ω).tendsto _).comp htk_tend
    exact (hu_cont _ hB'_A).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hB_tend, Filter.Eventually.of_forall fun k ↦ Or.inl (hWn_cl k (hmem_cl k ω))⟩)
  have hlim := (tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ ((continuousOn_iff_continuous_domRestrict.mp
      (hu_harm.mono (hWn_cl k)).continuousOn).measurable.comp
        (Measurable.subtype_mk (h := hmem_cl k) (hB'_meas (hVo (N₀ + k))))).aestronglyMeasurable)
    (integrable_const M)
    (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hu_bdd _ (Or.inl (hWn_cl k (hmem_cl k ω))))
    hae_tend).congr fun k ↦ integral_stopped_planarDisplacedBM_eq hW'_ind (hVo (N₀ + k))
      (hVb (N₀ + k)) (hz_Wn k) (hu_harm.mono (hWn_cl k))
  rw [integral_congr_ae (by filter_upwards [hB'_ae U] with ω ⟨_, hp⟩; exact congrArg u hp),
    tendsto_nhds_unique hlim tendsto_const_nhds]

private lemma planarExit_probReal_singleton_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U : Set ℂ} (hUo : IsOpen U) (hUb : IsBounded U) {z z₀ : ℂ} (hz : z ∈ U) (hz₀ : z ≠ z₀) :
    P.real {ω : Ω | exitPt z W U ω = z₀} = 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W', hW'_ind, hB'_cont, _, _, hB'_fin, hB'_ae⟩ := exists_clean_planarDisplacedBM hW z
  set B' := planarDisplacedBM z W'; set T' := firstExitTime B' U
  obtain ⟨R₀, hR₀⟩ := hUb.isCompact_closure.isBounded.exists_norm_le
  set D : ℝ := 2 * max 1 (R₀ + ‖z₀‖ + ‖z - z₀‖)
  have hD_pos : 0 < D := by
    simp only [D]; linarith [le_max_left (1 : ℝ) (R₀ + ‖z₀‖ + ‖z - z₀‖)]
  have hdist_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₀)
  have hcl_le : ∀ w ∈ closure U, ‖w - z₀‖ ≤ D / 2 := fun w hw ↦ by
    have := (norm_sub_le w z₀).trans (by linarith [hR₀ w hw] : ‖w‖ + ‖z₀‖ ≤ R₀ + ‖z₀‖)
    simp only [D]; linarith [le_max_right (1 : ℝ) (R₀ + ‖z₀‖ + ‖z - z₀‖), norm_nonneg (z - z₀)]
  rw [show {ω : Ω | exitPt z W U ω = z₀} = {ω : Ω | exitPt z W U ω ∈ ({z₀} : Set ℂ)} from rfl,
    exitPt_probReal_eq (hB'_ae U)]
  change P.real {ω : Ω | exitPt z W' U ω = z₀} = 0
  have hle_eps : ∀ k : ℕ, P.real {ω : Ω | exitPt z W' U ω = z₀} ≤
      Real.log (D / ‖z - z₀‖) / Real.log ((D / ‖z - z₀‖) * ((k : ℝ) + 2)) := fun k ↦ by
    let ε : ℝ := ‖z - z₀‖ / ((k : ℝ) + 2); have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
    have hε_pos : 0 < ε := div_pos hdist_pos hk2_pos
    have hε_lt : ε < ‖z - z₀‖ :=
      div_lt_self hdist_pos (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    have hlogDε_pos : 0 < Real.log (D / ε) := Real.log_pos ((one_lt_div hε_pos).mpr
      (hε_lt.trans (lt_of_le_of_lt (hcl_le z (subset_closure hz)) (by linarith only [hD_pos]))))
    let Uε : Set ℂ := U \ Metric.closedBall z₀ ε
    have hcl_Uε : ∀ w ∈ closure Uε, ε ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ D / 2 := fun w hw ↦ by
      have hw_nb : w ∉ Metric.ball z₀ ε := isOpen_ball.isClosed_compl.closure_subset_iff.mpr
        (fun _ (hξ : _ ∈ Uε) hb ↦ hξ.2 (Metric.ball_subset_closedBall hb)) hw
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hw_nb
      exact ⟨hw_nb, hcl_le w (closure_mono Set.sdiff_subset hw)⟩
    let hfn : ℂ → ℝ := (Real.log (D / ε))⁻¹ • fun w ↦ Real.log D - Real.log ‖w - z₀‖
    have hsub_ev : {ω : Ω | exitPt z W' U ω = z₀} ≤ᵐ[P]
        {ω : Ω | exitPt z W' Uε ω ∈ Metric.closedBall z₀ ε} := by
      filter_upwards [hB'_fin hUb] with ω hfin hhit
      have hle_T : firstExitTime B' Uε ω ≤ T' ω := firstExitTime_mono Set.sdiff_subset ω
      have hTε_fin : firstExitTime B' Uε ω < ⊤ := hle_T.trans_lt hfin
      by_cases hinU : exitPt z W' Uε ω ∈ U
      · by_contra hncb; exact notMem_of_firstExitTime_lt_top
          (hUo.sdiff Metric.isClosed_closedBall) (hB'_cont ω) hTε_fin ⟨hinU, hncb⟩
      · have heq_T : firstExitTime B' Uε ω = T' ω := le_antisymm hle_T <| by
          rw [← coe_untopD_zero hTε_fin]; exact firstExitTime_le_of_notMem hinU
        dsimp [exitPt, B', T'] at heq_T hhit ⊢; rw [heq_T, hhit]
        exact Metric.mem_closedBall_self hε_pos.le
    have hprob := planarExit_probReal_le_of_harmonic hW'_ind
      (hUo.sdiff Metric.isClosed_closedBall)
      (hUb.subset Set.sdiff_subset) Metric.isClosed_closedBall.measurableSet
      ⟨hz, by simp [Metric.mem_closedBall, dist_eq_norm, not_le.mpr hε_lt]⟩ (h := hfn)
      (fun w hw ↦ ((harmonicAt_const _).sub
        ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
          (norm_pos_iff.mp (hε_pos.trans_le (hcl_Uε w hw).1)))).const_smul)
      (fun w hw ↦ mul_nonneg (inv_nonneg.mpr hlogDε_pos.le) (sub_nonneg.mpr (Real.log_le_log
        (hε_pos.trans_le (hcl_Uε w hw.1).1) (by linarith only [(hcl_Uε w hw.1).2, hD_pos]))))
      (fun w hw hwA ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hwA
        have heq_eps : ‖w - z₀‖ = ε := le_antisymm hwA (hcl_Uε w hw.1).1
        dsimp only [hfn, Pi.smul_apply, smul_eq_mul]
        rw [heq_eps, ← Real.log_div hD_pos.ne' hε_pos.ne', inv_mul_cancel₀ hlogDε_pos.ne'])
    refine ((probReal_mono_ae hsub_ev).trans hprob).trans_eq ?_
    simp only [hfn, Pi.smul_apply, smul_eq_mul, ← Real.log_div hD_pos.ne' hdist_pos.ne',
      show D / ε = (D / ‖z - z₀‖) * ((k : ℝ) + 2) by
        dsimp [ε]; field_simp [hdist_pos.ne', hk2_pos.ne'], div_eq_inv_mul]
  have htend : Tendsto (fun k : ℕ ↦
      Real.log (D / ‖z - z₀‖) / Real.log ((D / ‖z - z₀‖) * ((k : ℝ) + 2))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp (Filter.Tendsto.const_mul_atTop (div_pos hD_pos hdist_pos)
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)))).const_mul _
  exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle_eps)) measureReal_nonneg

/-! ### Polar-Rectangle Top-Side Exit Probability and Wrap-Around Counterexample -/

/-- Compactness of the closed polar rectangle `polarRect δ γ`. -/
lemma isCompact_polarRect (δ γ : ℝ) : IsCompact (polarRect δ γ) := by
  rw [show polarRect δ γ = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ''
      (Set.Icc (Real.exp (-δ)) (Real.exp δ) ×ˢ Set.Icc (-γ / 2) ((δ - γ) / 2)) by
    ext z; simp only [mem_polarRect_iff, Set.mem_image, Prod.exists, Set.mem_prod]
    exact ⟨fun ⟨ρ, hρ, θ, hθ, h⟩ ↦ ⟨ρ, θ, ⟨hρ, hθ⟩, h.symm⟩,
      fun ⟨ρ, θ, ⟨hρ, hθ⟩, h⟩ ↦ ⟨ρ, hρ, θ, hθ, h.symm⟩⟩]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- Representation of `polarRect δ γ` as a sector–annulus intersection when its angles lie in
`(-π, π)`. -/
lemma polarRect_eq_sector_inter {δ γ : ℝ}
    (hlo_gt : -Real.pi < -γ / 2) (hhi_lt : (δ - γ) / 2 < Real.pi) :
    polarRect δ γ = sector (-γ / 2) ((δ - γ) / 2) ∩
      {z : ℂ | Real.exp (-δ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp δ} := by
  ext z; refine ⟨fun hz ↦ ?_, fun ⟨hsec, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨ρ, ⟨hρ1, hρ2⟩, θ, ⟨hθ1, hθ2⟩, rfl⟩ := mem_polarRect_iff.mp hz
    have hρ0 : 0 < ρ := (Real.exp_pos _).trans_le hρ1
    obtain ⟨hnorm, harg⟩ := norm_and_arg_polar hρ0 (by linarith) (by linarith)
    exact ⟨mem_sector_iff.mpr ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
      (Complex.exp_ne_zero _), by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨_, h3, h4⟩ := mem_sector_iff.mp hsec
    exact mem_polarRect_iff.mpr ⟨‖z‖, ⟨h1, h2⟩, Complex.arg z, ⟨h3, h4⟩,
      by simp [mul_comm Complex.I]⟩

/-- Observation 11 (Section 4.1): uniform positive lower bound
depending only on $\eta \in (0, 1/2)$ for the probability that planar Brownian motion started at
$1$ exits the polar rectangle $R(\delta, \eta\delta)$ along the top ray
$\arg(z) = (\delta - \eta\delta)/2$ when $\delta \in (0, 2\pi]$. -/
theorem obs_B_motion_hits_side {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ cη : ℝ, 0 < cη ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {δ : ℝ},
        IsIndepBrownian W P → 0 < δ → δ ≤ 2 * Real.pi →
        let γ : ℝ := η * δ; let B := planarDisplacedBM 1 W
        let T := firstExitTime B (interior (polarRect δ γ))
        cη ≤ P.real {ω : Ω | Complex.arg (B ((T ω).untopD 0) ω) = (δ - γ) / 2} := by
  set cη : ℝ := Real.sinh (Real.pi * η / 4) / Real.sinh (Real.pi / 4)
  have hsinh_den : 0 < Real.sinh (Real.pi / 4) := Real.sinh_pos_iff.mpr (by positivity)
  refine ⟨cη, div_pos (Real.sinh_pos_iff.mpr (by positivity)) hsinh_den,
    fun {Ω _ P W δ} hW hδ0 hδ2π ↦ ?_⟩
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure; dsimp only; set γ : ℝ := η * δ
  have hlo_gt : -Real.pi < -γ / 2 := by simp only [γ]; nlinarith [Real.pi_pos]
  have hhi_lt : (δ - γ) / 2 < Real.pi := by simp only [γ]; nlinarith [Real.pi_pos]
  have hrect_eq := polarRect_eq_sector_inter hlo_gt hhi_lt
  have hint_eq : interior (polarRect δ γ) =
      {z : ℂ | z ≠ 0 ∧ -γ / 2 < Complex.arg z ∧ Complex.arg z < (δ - γ) / 2} ∩
        {z : ℂ | Real.exp (-δ) < ‖z‖ ∧ ‖z‖ < Real.exp δ} := by
    rw [hrect_eq, interior_inter, interior_sector_eq hlo_gt hhi_lt,
      interior_annulus_eq (Real.exp_pos _)]
  have hcl_sub : closure (interior (polarRect δ γ)) ⊆ polarRect δ γ :=
    (isCompact_polarRect δ γ).isClosed.closure_subset_iff.mpr interior_subset
  let A_ray : Set ℂ :=
    (fun ρ : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (((δ - γ) / 2 : ℝ) : ℂ))) ''
      Set.Icc (Real.exp (-δ)) (Real.exp δ)
  let h : ℂ → ℝ := (Real.sinh (Real.pi / 4))⁻¹ • fun z ↦ (Complex.sin (((Real.pi / 2 : ℝ) : ℂ) *
    (Complex.log z / (δ : ℂ) + Complex.I * ((η / 2 : ℝ) : ℂ)))).im
  have hval : ∀ w, h w = Real.cos ((Real.pi / 2) * (Real.log ‖w‖ / δ)) *
      Real.sinh ((Real.pi / 2) * (Complex.arg w / δ + η / 2)) / Real.sinh (Real.pi / 4) :=
    fun w ↦ by
      set x := (Real.pi / 2) * (Real.log ‖w‖ / δ)
      set y := (Real.pi / 2) * (Complex.arg w / δ + η / 2)
      have harg_sin : ((Real.pi / 2 : ℝ) : ℂ) *
          (Complex.log w / (δ : ℂ) + Complex.I * ((η / 2 : ℝ) : ℂ)) =
          (x : ℂ) + (y : ℂ) * Complex.I := by
        rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im]
        apply Complex.ext <;> simp [x, y, div_eq_mul_inv, mul_add]
      dsimp only [h, Pi.smul_apply, smul_eq_mul]
      rw [harg_sin, Complex.sin_add_mul_I, Complex.add_im, Complex.mul_im, Complex.mul_im,
        ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
        ← Complex.ofReal_mul]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, add_zero, zero_add]; ring
  have hprob := planarExit_probReal_ge_of_harmonic hW isOpen_interior
    ((isCompact_polarRect δ γ).isBounded.subset interior_subset)
    (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet
    (by rw [hint_eq]; exact ⟨⟨one_ne_zero, by rw [Complex.arg_one]; simp only [γ]; nlinarith,
          by rw [Complex.arg_one]; simp only [γ]; nlinarith⟩,
        by simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0),
        by simpa using Real.one_lt_exp_iff.mpr hδ0⟩)
    (A := A_ray) (h := h)
    (fun w hw ↦ by
      have hw_in := hcl_sub hw; rw [hrect_eq] at hw_in
      obtain ⟨hw_ne, _, hw_hi⟩ := mem_sector_iff.mp hw_in.1
      have hslit : id w ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff_arg.mpr ⟨(hw_hi.trans_lt hhi_lt).ne, hw_ne⟩
      exact ((analyticAt_sin.comp (analyticAt_const.mul (((analyticAt_id.clog hslit).div
        analyticAt_const (Complex.ofReal_ne_zero.mpr hδ0.ne')).add
          analyticAt_const))).harmonicAt_im).const_smul)
    (fun w hw hnotA ↦ by
      have hw_inter := hcl_sub hw.1; rw [hrect_eq] at hw_inter
      obtain ⟨hsec, h1, h2⟩ := hw_inter; obtain ⟨hw_ne, h3, h4⟩ := mem_sector_iff.mp hsec
      have hw_not_U : w ∉
          {z : ℂ | z ≠ 0 ∧ -γ / 2 < Complex.arg z ∧ Complex.arg z < (δ - γ) / 2} ∩
            {z : ℂ | Real.exp (-δ) < ‖z‖ ∧ ‖z‖ < Real.exp δ} := by
        rw [← hint_eq]; simpa [interior_interior] using hw.2
      have hcases : ‖w‖ = Real.exp (-δ) ∨ ‖w‖ = Real.exp δ ∨ Complex.arg w = -γ / 2 := by
        by_contra hnone; push Not at hnone
        exact hw_not_U ⟨⟨hw_ne, lt_of_le_of_ne h3 hnone.2.2.symm, lt_of_le_of_ne h4 fun heq ↦
          hnotA ⟨‖w‖, ⟨h1, h2⟩, by simp [← heq, mul_comm Complex.I]⟩⟩,
          lt_of_le_of_ne h1 hnone.1.symm, lt_of_le_of_ne h2 hnone.2.1⟩
      rw [hval w]; rcases hcases with h_lo | h_hi | h_bot
      · rw [h_lo, Real.log_exp, neg_div, div_self hδ0.ne', mul_neg_one, Real.cos_neg,
          Real.cos_pi_div_two, zero_mul, zero_div]
      · rw [h_hi, Real.log_exp, div_self hδ0.ne', mul_one,
          Real.cos_pi_div_two, zero_mul, zero_div]
      · rw [show (Real.pi / 2) * (Complex.arg w / δ + η / 2) = 0 by
            rw [h_bot]; simp only [γ]; field_simp [hδ0.ne']; ring,
          Real.sinh_zero, mul_zero, zero_div])
    (fun w hw _ ↦ by
      have hw_inter := hcl_sub hw.1; rw [hrect_eq] at hw_inter
      obtain ⟨_, h3, h4⟩ := mem_sector_iff.mp hw_inter.1
      have hy_lo : 0 ≤ (Real.pi / 2) * (Complex.arg w / δ + η / 2) := by
        have := (le_div_iff₀ hδ0).mpr
          (show (-η / 2) * δ ≤ Complex.arg w by simp only [γ] at h3; linarith)
        nlinarith [Real.pi_pos]
      have hy_hi : (Real.pi / 2) * (Complex.arg w / δ + η / 2) ≤ Real.pi / 4 := by
        have := (div_le_iff₀ hδ0).mpr
          (show Complex.arg w ≤ ((1 - η) / 2) * δ by simp only [γ] at h4; linarith)
        nlinarith [Real.pi_pos]
      rw [hval w, div_le_one hsinh_den]
      exact (mul_le_mul (Real.cos_le_one _) (Real.sinh_strictMono.monotone hy_hi)
        ((Real.sinh_strictMono.monotone hy_lo).trans' (by rw [Real.sinh_zero]))
        zero_le_one).trans_eq (one_mul _))
  have hh1 : h 1 = cη := by
    rw [hval 1]; simp only [norm_one, Real.log_one, zero_div, mul_zero, Real.cos_zero,
      Complex.arg_one, zero_add, one_mul, cη]; congr 2; ring
  rw [hh1] at hprob
  refine hprob.trans (MeasureTheory.measureReal_mono ?_ (measure_ne_top P _))
  rintro ω ⟨ρ, ⟨hρ1, _⟩, hρ_eq⟩
  change Complex.arg (exitPt 1 W (interior (polarRect δ γ)) ω) = (δ - γ) / 2
  rw [← hρ_eq]; exact (norm_and_arg_polar ((Real.exp_pos _).trans_le hρ1)
    (by linarith [Real.pi_pos]) hhi_lt.le).2

/-- At $\delta = 4\pi$ and $\eta = 1/4$ ($\gamma = \pi$), $(\delta - \gamma)/2 = 3\pi/2 > \pi$
lies outside the range of `Complex.arg`, and $R(4\pi, \pi)$ wraps around to the full closed
annulus $\{e^{-4\pi} \leq \|z\| \leq e^{4\pi}\}$, so planar Brownian motion started at $1$ hits
both $\{w : \arg(w) = (\delta - \gamma)/2\}$ and the geometric ray
$\{\rho e^{i(\delta - \gamma)/2} : \rho > 0\}$ at first exit with probability zero. -/
theorem obs_B_motion_hits_side_counterexample_four_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) :
    let δ : ℝ := 4 * Real.pi; let η : ℝ := 1 / 4; let γ : ℝ := η * δ
    let B := planarDisplacedBM 1 W; let T := firstExitTime B (interior (polarRect δ γ))
    P.real {ω : Ω | Complex.arg (B ((T ω).untopD 0) ω) = (δ - γ) / 2} = 0 ∧
      P.real {ω : Ω | ∃ ρ : ℝ, 0 < ρ ∧ B ((T ω).untopD 0) ω =
        (ρ : ℂ) * Complex.exp (Complex.I * (((δ - γ) / 2 : ℝ) : ℂ))} = 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure; dsimp only
  set δ : ℝ := 4 * Real.pi; set γ : ℝ := (1 / 4 : ℝ) * δ; let U := interior (polarRect δ γ)
  have hγ_eq : γ = Real.pi := by dsimp only [γ, δ]; ring
  have htop_eq : (δ - γ) / 2 = 3 * Real.pi / 2 := by dsimp only [γ, δ]; ring
  refine ⟨?_, ?_⟩
  · rw [show {ω : Ω | Complex.arg (exitPt 1 W U ω) = (δ - γ) / 2} = ∅ by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false]
      intro harg; change Complex.arg _ = (δ - γ) / 2 at harg
      linarith [Complex.arg_le_pi (exitPt 1 W U ω), Real.pi_pos, htop_eq]]; simp
  · have hann : polarRect δ γ = {z : ℂ | Real.exp (-δ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp δ} := by
      ext z; refine ⟨fun hz ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · obtain ⟨ρ, ⟨h1, h2⟩, θ, _, rfl⟩ := mem_polarRect_iff.mp hz
        change Real.exp (-δ) ≤ ‖_‖ ∧ ‖_‖ ≤ Real.exp δ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((Real.exp_pos _).trans_le h1).le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ⟨h1, h2⟩
      · by_cases ha : -Real.pi / 2 ≤ Complex.arg z
        · exact mem_polarRect_iff.mpr ⟨‖z‖, ⟨h1, h2⟩, Complex.arg z,
            ⟨by linarith [hγ_eq], by linarith [Complex.arg_le_pi z, Real.pi_pos, htop_eq]⟩,
            by simp [mul_comm Complex.I]⟩
        · refine mem_polarRect_iff.mpr ⟨‖z‖, ⟨h1, h2⟩, Complex.arg z + 2 * Real.pi,
            ⟨by linarith [Complex.neg_pi_lt_arg z, hγ_eq], by linarith [htop_eq]⟩, ?_⟩
          rw [Complex.ofReal_add, mul_add, Complex.exp_add,
            show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_two_pi_mul_I, mul_one, mul_comm Complex.I]
          exact (Complex.norm_mul_exp_arg_mul_I z).symm
    have hint_ann : U = {z : ℂ | Real.exp (-δ) < ‖z‖ ∧ ‖z‖ < Real.exp δ} := by
      dsimp only [U]; rw [hann, interior_annulus_eq (Real.exp_pos _)]
    have hUb : IsBounded U := (isCompact_polarRect δ γ).isBounded.subset interior_subset
    have hδ_pos : 0 < δ := by simp only [δ]; positivity
    have hone_U : (1 : ℂ) ∈ U := by
      rw [hint_ann]; exact ⟨by simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos),
        by simpa using Real.one_lt_exp_iff.mpr hδ_pos⟩
    let c₀ : ℂ := Complex.exp (Complex.I * (((δ - γ) / 2 : ℝ) : ℂ))
    have hc₀_norm : ‖c₀‖ = 1 := by
      simp only [c₀]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h1_ne : ∀ r : ℝ, 0 < r → r ≠ 1 → (1 : ℂ) ≠ (r : ℂ) * c₀ := fun r hr0 hr1 heq ↦ hr1 <| by
      have hn := congrArg norm heq
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hc₀_norm, mul_one]
        at hn
      exact hn.symm
    obtain ⟨W', _, hB'_cont, hB'_zero, _, hB'_fin, hB'_ae⟩ := exists_clean_planarDisplacedBM hW 1
    have hsub_ae : {ω : Ω | ∃ ρ : ℝ, 0 < ρ ∧ exitPt 1 W U ω = (ρ : ℂ) * c₀} ≤ᵐ[P]
        {ω : Ω | exitPt 1 W U ω = (Real.exp (-δ) : ℂ) * c₀} ∪
          {ω : Ω | exitPt 1 W U ω = (Real.exp δ : ℂ) * c₀} := by
      filter_upwards [hB'_ae U, hB'_fin hUb] with ω ⟨_, hp⟩ hfin ⟨ρ, hρ0, hρ_eq⟩
      have hfr := mem_frontier_of_firstExitTime_lt_top isOpen_interior (hB'_cont ω)
        (by rw [hB'_zero ω]; exact hone_U) hfin
      have hw_cl : exitPt 1 W' U ω ∈ {z : ℂ | Real.exp (-δ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp δ} := by
        rw [← hann]; exact (isCompact_polarRect δ γ).isClosed.closure_subset_iff.mpr
          interior_subset hfr.1
      have hw_not_U : exitPt 1 W' U ω ∉ {z : ℂ | Real.exp (-δ) < ‖z‖ ∧ ‖z‖ < Real.exp δ} := by
        rw [← hint_ann]; simpa [U, interior_interior] using hfr.2
      have hρ_norm : ‖exitPt 1 W' U ω‖ = ρ := by
        rw [← hp, hρ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
          hc₀_norm, mul_one]
      have hor : ρ = Real.exp (-δ) ∨ ρ = Real.exp δ := by
        by_contra hne; push Not at hne
        exact hw_not_U ⟨lt_of_le_of_ne hw_cl.1 (fun h ↦ hne.1 (hρ_norm.symm.trans h.symm)),
          lt_of_le_of_ne hw_cl.2 (fun h ↦ hne.2 (hρ_norm.symm.trans h))⟩
      change exitPt 1 W U ω = _ ∨ exitPt 1 W U ω = _; rw [hρ_eq]
      rcases hor with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    exact le_antisymm ((probReal_mono_ae hsub_ae).trans <| le_of_eq <|
      MeasureTheory.measureReal_union_null
        (planarExit_probReal_singleton_eq_zero hW isOpen_interior hUb hone_U
          (h1_ne _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos)).ne))
        (planarExit_probReal_singleton_eq_zero hW isOpen_interior hUb hone_U
          (h1_ne _ (Real.exp_pos _) (Real.one_lt_exp_iff.mpr hδ_pos).ne'))) measureReal_nonneg

end Papers.arxiv_2102_07699

end

end
