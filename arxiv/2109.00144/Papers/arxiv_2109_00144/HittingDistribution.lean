module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Hitting distribution of a correlated planar Brownian motion in a disk", arXiv:2109.00144
   (v1), https://arxiv.org/abs/2109.00144, DOI: https://doi.org/10.3390/math10040536. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import Papers.arxiv_2109_00144.EllipseDirichlet

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-!
# Hitting Distribution of a Correlated Planar Brownian Motion in a Disk

This module establishes the probabilistic exit-place distribution of a $\rho$-correlated planar
Brownian motion $(B_1(t), B_2(t))$ starting inside the disk $C_R = \mathrm{ball}(0, R)$ upon first
hitting the boundary circle $\partial C_R = \mathrm{sphere}(0, R)$, completing the formalization of
Sections 1–5 of Manfred Marvin Marchione and Enzo Orsingher, *Hitting distribution of a correlated
planar Brownian motion in a disk* (`arXiv:2109.00144v3`), under standard Lean axioms.

Combining radial-contraction harmonic optional stopping on `canonicalEllipse R ρ` with the Cholesky
decorrelation equivalence (`CholeskyTransform`) and the classical Cartesian Dirichlet solution
(`EllipseDirichlet`) identifies $\mathbb{E}[g(B(\tau_{C_R}))]$ with `diskCorrelatedSolution R ρ g`
for every continuous function $g$ on $\partial C_R$. Nonnegativity and unit normalization of the
Ghizzetti-Poisson kernel promote the angular integral representation into an explicit Borel
probability measure `diskHittingMeasure` on $\partial C_R$ equal to the exit-place law of the
stopped correlated Brownian motion, whose density admits both the reflected-image Poisson-kernel
series expansion and the elliptic-coordinate Fourier representation.

## Main declarations

* `Papers.arxiv_2109_00144.IsIndepBrownian.integral_stopped_canonicalEllipse_eq`: harmonic
  optional stopping identity on `canonicalEllipse R ρ` for functions continuous on the closure and
  harmonic on the interior.
* `Papers.arxiv_2109_00144.IsCorrelatedBrownian.ae_firstExitTime_ball_lt_top`,
  `Papers.arxiv_2109_00144.IsCorrelatedBrownian.ae_stopped_firstExitTime_ball_mem_sphere`,
  `Papers.arxiv_2109_00144.IsCorrelatedBrownian.integral_stopped_ball_eq_diskCorrelatedSolution`:
  almost-sure finite exit time, sphere attainment, and Dynkin harmonic expectation formula
  identifying $\mathbb{E}[g(X_{\tau})]$ with `diskCorrelatedSolution R ρ g x₀`.
* `Papers.arxiv_2109_00144.integral_ghizzettiKernel_eq_one`,
  `Papers.arxiv_2109_00144.ghizzettiKernel_nonneg`: unit normalization over $[0, 2\pi]$ and
  pointwise nonnegativity of `ghizzettiKernel`.
* `Papers.arxiv_2109_00144.diskHittingMeasure`,
  `Papers.arxiv_2109_00144.diskHittingMeasure_isProbabilityMeasure`,
  `IsCorrelatedBrownian.map_stopped_firstExitTime_ball_eq_diskHittingMeasure`,
  `Papers.arxiv_2109_00144.IsCorrelatedBrownian.probReal_stopped_ball_mem_of_ghizzettiVec`,
  `Papers.arxiv_2109_00144.IsCorrelatedBrownian.probReal_stopped_ball_mem_eq_integral`: explicit
  harmonic hitting measure on $\partial C_R$, law identification via `FiniteMeasure` uniqueness, and
  the Borel hitting-probability integral formula with inverted Ghizzetti coordinates and image /
  elliptic kernel representations.
* `Papers.arxiv_2109_00144.exists_correlated_disk_hitting_witness`: concrete non-vacuity witness
  on canonical Wiener space for $\rho = 3/5$, $R = 1$, and $x_0 = 0$.

## Source correspondence

Corresponds to Sections 1, 2, 3, and 5 of `MarchioneOrsingherManuscript.tex`
(`arXiv:2109.00144v3`):
* Dynkin exit-expectation bridge between Brownian hitting distributions and the correlated
  Dirichlet problem (``, ``,
  ``): `IsIndepBrownian.integral_stopped_canonicalEllipse_eq`,
  `IsCorrelatedBrownian.integral_stopped_ball_eq_diskCorrelatedSolution`.
* Positivity, normalization, and explicit hitting-place distribution on $\partial C_R$
  (``, ``, ``, ``,
  ``): `integral_ghizzettiKernel_eq_one`, `ghizzettiKernel_nonneg`,
  `diskHittingMeasure`, `diskHittingMeasure_isProbabilityMeasure`,
  `IsCorrelatedBrownian.map_stopped_firstExitTime_ball_eq_diskHittingMeasure`,
  `IsCorrelatedBrownian.probReal_stopped_ball_mem_of_ghizzettiVec`,
  `IsCorrelatedBrownian.probReal_stopped_ball_mem_eq_integral`.

## Formalization Notes

None in this module (for the sign branch of $\theta$ in ``,
`IsCorrelatedBrownian.probReal_stopped_ball_mem_eq_integral` states the coordinate recovery via
`|Real.sin θ| = ghizzettiInvSinAbs a b (p₀ 0) (p₀ 1)`; see `README.md#formalization-notes`).
-/

@[expose] public section

open Bornology Filter InnerProductSpace MeasureTheory Metric PaperLib.ProbabilityTheory
open ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2109_00144

/-! ### Harmonic Optional Stopping on the Canonical Ellipse -/

private lemma scale_mem_canonicalEllipse_of_mem_closure {R ρ c : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ closure (canonicalEllipse R ρ)) :
    c • p ∈ canonicalEllipse R ρ := by
  rw [closure_canonicalEllipse_eq hR hρ, Set.mem_ofPred_eq] at hp
  rw [mem_canonicalEllipse_iff]
  have hsq : c ^ 2 < 1 := pow_lt_one₀ hc0 hc1 two_ne_zero
  have hnn : 0 ≤ (p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 +
      (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 := by positivity
  have hident : ((c • p) 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 +
      ((c • p) 1) ^ 2 / ellipseSemiMinor R ρ ^ 2 =
      c ^ 2 * ((p 0) ^ 2 / ellipseSemiMajor R ρ ^ 2 +
        (p 1) ^ 2 / ellipseSemiMinor R ρ ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]; ring
  rw [hident]
  nlinarith

/-- Harmonic optional stopping on `canonicalEllipse R ρ`: for an independent planar Brownian motion
`W` under `P`, $R > 0$, $\rho \in (-1, 1)$, starting point $z \in E$, and $u$ continuous on
$\overline{E}$ and harmonic on $E$, the expectation of $u$ at the first exit position from $E$
equals $u(z)$. -/
theorem IsIndepBrownian.integral_stopped_canonicalEllipse_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ canonicalEllipse R ρ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : ContinuousOn u (closure (canonicalEllipse R ρ)))
    (hh : InnerProductSpace.HarmonicOnNhd u (canonicalEllipse R ρ)) :
    ∫ ω, u (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) (canonicalEllipse R ρ) ω).untopD 0) ω) ∂P =
      u z := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  let E := canonicalEllipse R ρ
  have hEo : IsOpen E := isOpen_canonicalEllipse R ρ
  have hEb : IsBounded E := isBounded_canonicalEllipse hR hρ
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := euclideanDisplacedProcess z W'
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X E
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW'_cont i ω
  have hX_zero : ∀ ω, X 0 ω = z :=
    fun ω ↦ euclideanDisplacedProcess_zero_of_eq_zero z fun i ↦ hW'_zero i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess z fun i ↦ hW'_filt.2.2.1 i
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont hEo
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := hW'_ind.ae_firstExitTime_lt_top_of_isBounded z hEb
  let Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ X ((τ ω).untopD 0) ω
  have hZ_meas : Measurable Z :=
    (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
  let Z₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ euclideanDisplacedProcess z W
    ((firstExitTime (euclideanDisplacedProcess z W) E ω).untopD 0) ω
  have hae_Z : Z₀ =ᵐ[P] Z := by
    filter_upwards [hWW'] with ω hω
    have hpath : ∀ t, euclideanDisplacedProcess z W t ω = X t ω :=
      fun t ↦ by ext i; simp [X, hω i t]
    have htime : firstExitTime (euclideanDisplacedProcess z W) E ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    simp only [Z₀, Z, htime, hpath]
  have hZ_cl : ∀ᵐ ω ∂P, Z ω ∈ closure E := by
    filter_upwards [hτ_fin] with ω hfin
    exact frontier_subset_closure
      (mem_frontier_of_firstExitTime_lt_top hEo (hX_cont ω) (by rw [hX_zero ω]; exact hz) hfin)
  obtain ⟨U, hU_res⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨(closure E).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hU_eq : ∀ p (hp : p ∈ closure E), U p = u p :=
    fun p hp ↦ congr_fun (congr_arg DFunLike.coe hU_res) ⟨p, hp⟩
  obtain ⟨Cu, hCu⟩ := hEb.isCompact_closure.exists_bound_of_continuousOn hc
  have hCu_nn : 0 ≤ Cu := (norm_nonneg (u z)).trans (hCu z (subset_closure hz))
  let ck : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hck_pos : ∀ k, 0 < ck k := fun k ↦ by
    dsimp only [ck]
    have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hck_lt : ∀ k, ck k < 1 := fun k ↦ sub_lt_self 1 (by positivity)
  have hck_tend : Tendsto ck atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        ( Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  let F_seq : ℕ → Ω → ℝ := fun k ω ↦ (closure E).indicator (fun p ↦ U (ck k • p)) (Z ω)
  let F_lim : Ω → ℝ := fun ω ↦ (closure E).indicator U (Z ω)
  have hF_meas : ∀ k, Measurable (F_seq k) := fun k ↦ by
    change Measurable (((closure E).indicator fun p ↦ U (ck k • p)) ∘ Z)
    have hsm : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ ck k • p) := by fun_prop
    exact (((U.continuous.comp hsm).measurable.indicator isClosed_closure.measurableSet).comp
      hZ_meas)
  have hF_bound : ∀ k ω, ‖F_seq k ω‖ ≤ Cu := fun k ω ↦ by
    by_cases hmem : Z ω ∈ closure E
    · have hsc : ck k • Z ω ∈ closure E := subset_closure
        (scale_mem_canonicalEllipse_of_mem_closure hR hρ (hck_pos k).le (hck_lt k) hmem)
      simp only [F_seq, Set.indicator_of_mem hmem, hU_eq _ hsc]
      exact hCu _ hsc
    · simp [F_seq, Set.indicator_of_notMem hmem, hCu_nn]
  have hF_tend : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F_seq k ω) atTop (𝓝 (F_lim ω)) :=
    Eventually.of_forall fun ω ↦ by
      by_cases hmem : Z ω ∈ closure E
      · simp only [F_seq, F_lim, Set.indicator_of_mem hmem]
        exact (U.continuous.tendsto (Z ω)).comp
          (by simpa [one_smul] using hck_tend.smul_const (Z ω))
      · simp only [F_seq, F_lim, Set.indicator_of_notMem hmem]
        exact tendsto_const_nhds
  have htend_int : Tendsto (fun k ↦ ∫ ω, F_seq k ω ∂P) atTop (𝓝 (∫ ω, F_lim ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Cu)
      (fun k ↦ (hF_meas k).aestronglyMeasurable) (integrable_const Cu)
      (fun k ↦ Eventually.of_forall (hF_bound k)) hF_tend
  have hFk_int : ∀ k, ∫ ω, F_seq k ω ∂P = u (ck k • z) := fun k ↦ by
    have huk_harm : InnerProductSpace.HarmonicOnNhd (fun p ↦ u (ck k • p)) (closure E) :=
      fun p hp ↦ (TauCeti.harmonicAt_comp_smul_right_iff (ck k) (hck_pos k).ne').mpr
        (hh _ (scale_mem_canonicalEllipse_of_mem_closure hR hρ (hck_pos k).le (hck_lt k) hp))
    have hstop := hW.integral_stopped_eq_of_harmonicOnNhd_closure hEo hEb hz huk_harm
    have hae_k : F_seq k =ᵐ[P] fun ω ↦ u (ck k • Z₀ ω) := by
      filter_upwards [hae_Z, hZ_cl] with ω hZeq hcl
      have hsc : ck k • Z ω ∈ closure E := subset_closure
        (scale_mem_canonicalEllipse_of_mem_closure hR hρ (hck_pos k).le (hck_lt k) hcl)
      simp only [F_seq, Set.indicator_of_mem hcl, hU_eq _ hsc, hZeq]
    rw [integral_congr_ae hae_k]; exact hstop
  have hlim_rhs : Tendsto (fun k ↦ u (ck k • z)) atTop (𝓝 (u z)) := by
    rw [← hU_eq z (subset_closure hz)]
    refine ((U.continuous.tendsto z).comp
      (by simpa [one_smul] using hck_tend.smul_const z)).congr fun k ↦ ?_
    exact hU_eq _ (subset_closure
      (scale_mem_canonicalEllipse_of_mem_closure hR hρ (hck_pos k).le (hck_lt k)
        (subset_closure hz)))
  have hF_lim_eq : (fun ω ↦ u (Z₀ ω)) =ᵐ[P] F_lim := by
    filter_upwards [hae_Z, hZ_cl] with ω hZeq hcl
    simp only [F_lim, Set.indicator_of_mem hcl, hU_eq _ hcl, hZeq]
  rw [integral_congr_ae hF_lim_eq]
  exact tendsto_nhds_unique (htend_int.congr hFk_int) hlim_rhs

/-! ### Correlated Brownian Exit Time, Boundary Attainment, and Dynkin Expectation -/

private lemma choleskyLinearMap_displaced_eq {Ω : Type*} (ρ : ℝ) (B₁ B₂ : ℝ≥0 → Ω → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    euclideanDisplacedProcess (choleskyLinearMap ρ x₀) (choleskyDecorrelatedBM ρ B₁ B₂) t ω =
      choleskyLinearMap ρ (euclideanDisplacedProcess x₀ ![B₁, B₂] t ω) := by
  have hdisp : euclideanDisplacedProcess x₀ ![B₁, B₂] t ω =
      x₀ + WithLp.toLp 2 ![B₁ t ω, B₂ t ω] := by
    ext j; fin_cases j <;> simp [euclideanDisplacedProcess_apply]
  rw [hdisp, map_add]
  ext i
  fin_cases i <;> simp [euclideanDisplacedProcess_apply, choleskyLinearMap_apply] <;> rfl

/-- For a $\rho$-correlated planar Brownian motion $(B_1, B_2)$ ($\rho \in (-1, 1) \setminus \{0\}$)
starting at any $x_0 \in \mathbb{R}^2$, the first exit time from `Metric.ball 0 R` ($R > 0$) is
almost surely finite. -/
theorem IsCorrelatedBrownian.ae_firstExitTime_ball_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ρ : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB : IsCorrelatedBrownian ρ B₁ B₂ P)
    {R : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂P,
      firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω < ⊤ := by
  have hW := IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM hB hρ hρ0
  filter_upwards [hW.ae_firstExitTime_lt_top_of_isBounded (choleskyLinearMap ρ x₀)
    (isBounded_canonicalEllipse hR hρ)] with ω hfin
  rwa [firstExitTime_ball_eq_firstExitTime_canonicalEllipse hR hρ hρ0 B₁ B₂ x₀ ω]

/-- For a $\rho$-correlated planar Brownian motion $(B_1, B_2)$ ($\rho \in (-1, 1) \setminus \{0\}$)
starting at $x_0 \in \mathrm{ball}(0, R)$ ($R > 0$), the stopped exit position at
`(firstExitTime ...).untopD 0` lies almost surely on `Metric.sphere 0 R`. -/
theorem IsCorrelatedBrownian.ae_stopped_firstExitTime_ball_mem_sphere {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsCorrelatedBrownian ρ B₁ B₂ P) {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Metric.ball 0 R) :
    ∀ᵐ ω ∂P, euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
  have hW := IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM hB hρ hρ0
  obtain ⟨W', _, hW'_ind, _, hW'_cont, hW'_zero, _, hWW'⟩ := hW.exists_clean_filtered_version
  let z₀ := choleskyLinearMap ρ x₀
  have hz₀ : z₀ ∈ canonicalEllipse R ρ :=
    (choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0 x₀).mpr hx₀
  have hfin' := hW'_ind.ae_firstExitTime_lt_top_of_isBounded z₀ (isBounded_canonicalEllipse hR hρ)
  filter_upwards [hWW', hfin'] with ω hω hτ'
  let X' := euclideanDisplacedProcess z₀ W'
  have hpath : ∀ t,
      euclideanDisplacedProcess z₀ (choleskyDecorrelatedBM ρ B₁ B₂) t ω = X' t ω :=
    fun t ↦ by ext i; simp [X', hω i t]
  have htime : firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω =
      firstExitTime X' (canonicalEllipse R ρ) ω := by
    rw [firstExitTime_ball_eq_firstExitTime_canonicalEllipse hR hρ hρ0]
    change firstExitTime (euclideanDisplacedProcess z₀ (choleskyDecorrelatedBM ρ B₁ B₂))
        (canonicalEllipse R ρ) ω = firstExitTime X' (canonicalEllipse R ρ) ω
    simp only [firstExitTime_apply]; simp_rw [hpath]
  have hX'_cont : Continuous (X' · ω) :=
    continuous_euclideanDisplacedProcess z₀ fun i ↦ hW'_cont i ω
  have hX'_zero : X' 0 ω = z₀ :=
    euclideanDisplacedProcess_zero_of_eq_zero z₀ fun i ↦ hW'_zero i ω
  have hfr : X' ((firstExitTime X' (canonicalEllipse R ρ) ω).untopD 0) ω ∈
      canonicalEllipseBoundary R ρ := by
    rw [← frontier_canonicalEllipse_eq hR hρ]
    exact mem_frontier_of_firstExitTime_lt_top (isOpen_canonicalEllipse R ρ) hX'_cont
      (by rw [hX'_zero]; exact hz₀) hτ'
  rw [← choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0,
    ← choleskyLinearMap_displaced_eq, htime, hpath]
  exact hfr

/-- Probabilistic exit-expectation bridge between $\rho$-correlated planar Brownian motion in the
disk $C_R = \mathrm{ball}(0, R)$ and the classical correlated Dirichlet solution
`diskCorrelatedSolution R ρ g`: for $R > 0$, $\rho \in (-1, 1) \setminus \{0\}$,
$x_0 \in \mathrm{ball}(0, R)$, and $g$ continuous on `Metric.sphere 0 R`, the exit time is almost
surely finite, the stopped position lies almost surely on `Metric.sphere 0 R`, and its expectation
equals `diskCorrelatedSolution R ρ g x₀`. -/
theorem IsCorrelatedBrownian.integral_stopped_ball_eq_diskCorrelatedSolution {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsCorrelatedBrownian ρ B₁ B₂ P) {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Metric.ball 0 R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContinuousOn g (Metric.sphere 0 R)) :
    (∀ᵐ ω ∂P,
      firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω < ⊤) ∧
    (∀ᵐ ω ∂P, euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
    ∫ ω, g (euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω)
      ∂P = diskCorrelatedSolution R ρ g x₀ := by
  have hfin := IsCorrelatedBrownian.ae_firstExitTime_ball_lt_top hB hR hρ hρ0 x₀
  have hsp := IsCorrelatedBrownian.ae_stopped_firstExitTime_ball_mem_sphere hB hR hρ hρ0 hx₀
  refine ⟨hfin, hsp, ?_⟩
  have hW := IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM hB hρ hρ0
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ g (choleskyInvLinearMap ρ p)
  have hH_cont : ContinuousOn H (canonicalEllipseBoundary R ρ) :=
    hg.comp (choleskyInvLinearMap ρ).continuous.continuousOn fun p hp ↦ by
      rw [← choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0,
        choleskyLinearMap_choleskyInvLinearMap hρ hρ0]
      exact hp
  obtain ⟨hu_harm, hu_cont, hu_bdry, _⟩ :=
    ellipseDirichletSolution_solves_canonicalEllipse hR hρ hρ0 hH_cont
  set u := ellipseDirichletSolution (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) H
  have hz₀ : choleskyLinearMap ρ x₀ ∈ canonicalEllipse R ρ :=
    (choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0 x₀).mpr hx₀
  have hstop := IsIndepBrownian.integral_stopped_canonicalEllipse_eq hW hR hρ hz₀ hu_cont hu_harm
  have hae_eq : (fun ω ↦ g (euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0)
      ω)) =ᵐ[P]
      fun ω ↦ u (euclideanDisplacedProcess (choleskyLinearMap ρ x₀)
        (choleskyDecorrelatedBM ρ B₁ B₂)
        ((firstExitTime (euclideanDisplacedProcess (choleskyLinearMap ρ x₀)
          (choleskyDecorrelatedBM ρ B₁ B₂)) (canonicalEllipse R ρ) ω).untopD 0) ω) := by
    filter_upwards [hsp] with ω hω
    rw [← firstExitTime_ball_eq_firstExitTime_canonicalEllipse hR hρ hρ0,
      choleskyLinearMap_displaced_eq]
    have hmemB : choleskyLinearMap ρ (euclideanDisplacedProcess x₀ ![B₁, B₂]
        ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0)
        ω) ∈ canonicalEllipseBoundary R ρ :=
      (choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0 _).mpr hω
    rw [hu_bdry _ hmemB]
    exact (congrArg g (choleskyInvLinearMap_choleskyLinearMap hρ hρ0 _)).symm
  rw [integral_congr_ae hae_eq, hstop, diskCorrelatedSolution_def]

/-! ### Normalization and Positivity of the Ghizzetti-Poisson Kernel -/

private lemma abs_ghizzettiKernelTerm_le_uniform {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hqr : q ≤ r) (hr0 : 0 < r) (θ τ : ℝ) (n : ℕ) :
    |ghizzettiKernelTerm q r θ τ n| ≤ (4 / (1 - q ^ 2)) * r ^ (n + 1) := by
  set k := n + 1
  have hq2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have hq2k_le : q ^ (2 * k) ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have hqr_nn : 0 ≤ q / r := div_nonneg hq0 hr0.le
  have hqr_le1 : q / r ≤ 1 := (div_le_one hr0).mpr hqr
  have hqr_pow : (q / r) ^ (2 * k) ≤ 1 := pow_le_one₀ hqr_nn hqr_le1
  have hqr_pow_nn : 0 ≤ (q / r) ^ (2 * k) := pow_nonneg hqr_nn _
  have hc1 : |(1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k)) * Real.cos (k * θ) *
      Real.cos (k * τ)| ≤ 2 / (1 - q ^ 2) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by linarith),
      abs_of_pos (by linarith [pow_nonneg hq0 (2 * k)]), mul_assoc]
    have h1 : (1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k)) ≤ 2 / (1 - q ^ 2) :=
      div_le_div₀ zero_le_two (by linarith) hq2_pos (by linarith [pow_nonneg hq0 (2 * k)])
    have hcs : |Real.cos (k * θ)| * |Real.cos (k * τ)| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    exact (mul_le_of_le_one_right
      (div_nonneg (by linarith) (by linarith [pow_nonneg hq0 (2 * k)])) hcs).trans h1
  have hc2 : |(1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k)) * Real.sin (k * θ) *
      Real.sin (k * τ)| ≤ 2 / (1 - q ^ 2) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith),
      mul_assoc]
    have h1 : (1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k)) ≤ 2 / (1 - q ^ 2) :=
      div_le_div₀ zero_le_two (by linarith) hq2_pos (by linarith)
    have hsn : |Real.sin (k * θ)| * |Real.sin (k * τ)| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one
    exact (mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) hsn).trans h1
  rw [ghizzettiKernelTerm_def, abs_mul, abs_of_pos (pow_pos hr0 k)]
  have hsum : |(1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k)) * Real.cos (k * θ) *
      Real.cos (k * τ) + (1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k)) * Real.sin (k * θ) *
      Real.sin (k * τ)| ≤ 4 / (1 - q ^ 2) :=
    (abs_add_le _ _).trans ((add_le_add hc1 hc2).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg hr0.le k)).trans_eq (by ring)

/-- Continuity of `τ ↦ ghizzettiKernel q r θ τ` on $\mathbb{R}$ for $0 \le q < 1$ and
$q \le r < 1$ with $r > 0$. -/
theorem continuous_ghizzettiKernel_tau {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hqr : q ≤ r)
    (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    Continuous (fun τ ↦ ghizzettiKernel q r θ τ) := by
  have hu : Summable (fun n : ℕ ↦ (4 / (1 - q ^ 2)) * r ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left ((4 / (1 - q ^ 2)) * r)).congr
      fun _ ↦ by ring
  have hterm_cont : ∀ n : ℕ, Continuous (fun τ ↦ ghizzettiKernelTerm q r θ τ n) := fun n ↦ by
    simp_rw [ghizzettiKernelTerm_def]; fun_prop
  simp_rw [ghizzettiKernel_def]
  exact continuous_const.add (continuous_const.mul
    (continuous_tsum hterm_cont hu fun n τ ↦
      Real.norm_eq_abs _ ▸ abs_ghizzettiKernelTerm_le_uniform hq0 hq1 hqr hr0 θ τ n))

private lemma integral_cos_sin_nat_mul_two_pi {k : ℕ} (hk : k ≠ 0) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * τ)) = 0 ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * τ)) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hd_cos : ∀ τ : ℝ, HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t) / (k : ℝ))
      (Real.cos ((k : ℝ) * τ)) τ := fun τ ↦ by
    have h := (((hasDerivAt_id τ).const_mul (k : ℝ)).sin).div_const (k : ℝ)
    simpa only [id_eq, mul_one, mul_comm (Real.cos _) (k : ℝ),
      mul_div_cancel_left₀ _ hkR] using h
  have hd_sin : ∀ τ : ℝ, HasDerivAt (fun t ↦ (-Real.cos ((k : ℝ) * t)) / (k : ℝ))
      (Real.sin ((k : ℝ) * τ)) τ := fun τ ↦ by
    have h := (((hasDerivAt_id τ).const_mul (k : ℝ)).cos.neg).div_const (k : ℝ)
    simpa only [Pi.neg_apply, id_eq, mul_one, neg_mul, neg_neg, mul_comm (Real.sin _) (k : ℝ),
      mul_div_cancel_left₀ _ hkR] using h
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_cos τ)
      ((Continuous.intervalIntegrable (by fun_prop)) _ _)]
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) * (2 * Real.pi) by simp,
        Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp [hsin]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_sin τ)
      ((Continuous.intervalIntegrable (by fun_prop)) _ _)]
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      rw [show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) * (2 * Real.pi) by simp,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp [hcos]

/-- Unit normalization of `ghizzettiKernel`: for $0 \le q < 1$, $0 < r < 1$, $q \le r$, and
$\theta \in \mathbb{R}$, $\int_0^{2\pi} K_q(r, \theta, \tau)\,d\tau = 1$. -/
theorem integral_ghizzettiKernel_eq_one {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hqr : q ≤ r)
    (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), ghizzettiKernel q r θ τ = 1 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu : Summable (fun n : ℕ ↦ (4 / (1 - q ^ 2)) * r ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left ((4 / (1 - q ^ 2)) * r)).congr
      fun _ ↦ by ring
  have hterm_cont : ∀ n : ℕ, Continuous (fun τ ↦ ghizzettiKernelTerm q r θ τ n) := fun n ↦ by
    simp_rw [ghizzettiKernelTerm_def]; fun_prop
  have htsum_cont : Continuous (fun τ ↦ ∑' n : ℕ, ghizzettiKernelTerm q r θ τ n) :=
    continuous_tsum hterm_cont hu fun n τ ↦
      Real.norm_eq_abs _ ▸ abs_ghizzettiKernelTerm_le_uniform hq0 hq1 hqr hr0 θ τ n
  simp_rw [ghizzettiKernel_def]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((htsum_cont.const_mul _).intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hdom : HasSum (fun n : ℕ ↦ ∫ τ, ghizzettiKernelTerm q r θ τ n ∂μ)
      (∫ τ, (∑' n : ℕ, ghizzettiKernelTerm q r θ τ n) ∂μ) :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (4 / (1 - q ^ 2)) * r ^ (n + 1))
      (fun n ↦ (hterm_cont n).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun τ ↦
        Real.norm_eq_abs _ ▸ abs_ghizzettiKernelTerm_le_uniform hq0 hq1 hqr hr0 θ τ n)
      (Eventually.of_forall fun _ ↦ hu)
      (integrable_const _)
      (Eventually.of_forall fun τ ↦
        (Summable.of_norm_bounded hu fun n ↦
          Real.norm_eq_abs _ ▸ abs_ghizzettiKernelTerm_le_uniform hq0 hq1 hqr hr0 θ τ n).hasSum)
  have hterm_zero : ∀ n : ℕ, ∫ τ, ghizzettiKernelTerm q r θ τ n ∂μ = 0 := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    obtain ⟨hcos, hsin⟩ := integral_cos_sin_nat_mul_two_pi (Nat.succ_ne_zero n)
    set k := n + 1
    have hsplit : (fun τ : ℝ ↦ ghizzettiKernelTerm q r θ τ n) =
        fun τ ↦ (r ^ k * ((1 + (q / r) ^ (2 * k)) / (1 + q ^ (2 * k)) * Real.cos (k * θ))) *
            Real.cos (k * τ) +
          (r ^ k * ((1 - (q / r) ^ (2 * k)) / (1 - q ^ (2 * k)) * Real.sin (k * θ))) *
            Real.sin (k * τ) := by
      ext τ; rw [ghizzettiKernelTerm_def]; ring
    rw [hsplit, intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((Continuous.intervalIntegrable (by fun_prop)) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin]
    ring
  have htsum_int_zero : ∫ τ in (0 : ℝ)..(2 * Real.pi),
      (∑' n : ℕ, ghizzettiKernelTerm q r θ τ n) = 0 := by
    rw [intervalIntegral.integral_of_le (by positivity), ← hdom.tsum_eq]
    simp [hterm_zero]
  rw [htsum_int_zero]; simp [smul_eq_mul]; field_simp

private lemma exists_rho_annulusRadiusQ_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ ρ ∈ Set.Ioo (-1 : ℝ) 1, ρ ≠ 0 ∧
      annulusRadiusQ (ellipseSemiMajor 1 ρ) (ellipseSemiMinor 1 ρ) = q := by
  let ρ := 2 * q ^ 2 / (1 + q ^ 4)
  have hden_pos : 0 < 1 + q ^ 4 := by positivity
  have hρ_pos : 0 < ρ := div_pos (by positivity) hden_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hden_pos).mpr
    (by have : 0 < (1 - q ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith); nlinarith)
  have hρ_mem : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ_lt1⟩
  refine ⟨ρ, hρ_mem, hρ_pos.ne', ?_⟩
  set a := ellipseSemiMajor 1 ρ; set b := ellipseSemiMinor 1 ρ
  have hb : 0 < b := ellipseSemiMinor_pos zero_lt_one
  have hba : b < a := ellipseSemiMinor_lt_ellipseSemiMajor zero_lt_one hρ_mem hρ_pos.ne'
  have hq_lhs_pos : 0 < annulusRadiusQ a b := annulusRadiusQ_pos hb hba
  have h1m : 1 - |ρ| = (1 - q ^ 2) ^ 2 / (1 + q ^ 4) := by
    rw [abs_of_pos hρ_pos]; dsimp only [ρ]; field_simp; ring
  have h1p : 1 + |ρ| = (1 + q ^ 2) ^ 2 / (1 + q ^ 4) := by
    rw [abs_of_pos hρ_pos]; dsimp only [ρ]; field_simp; ring
  have h1m_sq_pos : 0 < 1 - q ^ 2 := by nlinarith
  have h1p_sq_pos : 0 < 1 + q ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + q ^ 4) := Real.sqrt_pos.mpr hden_pos
  have ha_eq : a = Real.sqrt (1 + q ^ 4) / (1 - q ^ 2) := by
    dsimp only [a]
    rw [ellipseSemiMajor_def, h1m, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h1m_sq_pos.le,
      one_div_div]
  have hb_eq : b = Real.sqrt (1 + q ^ 4) / (1 + q ^ 2) := by
    dsimp only [b]
    rw [ellipseSemiMinor_def, h1p, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h1p_sq_pos.le,
      one_div_div]
  have hsq_eq : annulusRadiusQ a b ^ 2 = q ^ 2 := by
    rw [annulusRadiusQ_sq hb hba, ha_eq, hb_eq]
    have := h1m_sq_pos.ne'; have := h1p_sq_pos.ne'; have := hs_pos.ne'
    field_simp; ring
  nlinarith

private lemma nonneg_of_forall_ellipse_bump_integral_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_per : Function.Periodic K (2 * Real.pi))
    (hint_nonneg : ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous H → (∀ p, 0 ≤ H p) →
      0 ≤ ∫ τ in (0 : ℝ)..(2 * Real.pi), H (ghizzettiVec a b 1 τ) * K τ)
    (τ₀ : ℝ) : 0 ≤ K τ₀ := by
  by_contra hneg; push Not at hneg
  have hev_neg : ∀ᶠ τ in 𝓝 τ₀, K τ < 0 := (tendsto_order.mp hK_cont.continuousAt).2 0 hneg
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev_neg
  let δ := min δ₀ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := min_le_right _ _
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let M : ℝ := 1 / (4 * Real.sin (δ / 2) ^ 2)
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    max 0 (1 - M * ((p 0 / a - Real.cos τ₀) ^ 2 + (p 1 / b - Real.sin τ₀) ^ 2))
  have hH_cont : Continuous H := by
    refine continuous_const.max (continuous_const.sub (continuous_const.mul ?_))
    have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := PiLp.continuous_apply 2 _ 1
    fun_prop
  have h0_le_int := hint_nonneg H hH_cont fun _ ↦ le_max_left 0 _
  let F : ℝ → ℝ := fun τ ↦ H (ghizzettiVec a b 1 τ) * K τ
  have hF_cont : Continuous F :=
    (hH_cont.comp (continuous_ghizzettiVec_angle a b 1)).mul hK_cont
  have hF_per : Function.Periodic F (2 * Real.pi) := fun τ ↦ by
    dsimp only [F]; rw [ghizzettiVec_add_two_pi, hK_per τ]
  have hshift : ∫ τ in (0 : ℝ)..(2 * Real.pi), F τ =
      ∫ τ in (τ₀ - Real.pi)..(τ₀ + Real.pi), F τ := by
    have h1 := hF_per.intervalIntegral_add_eq 0 (τ₀ - Real.pi)
    rw [zero_add, show τ₀ - Real.pi + 2 * Real.pi = τ₀ + Real.pi by ring] at h1
    exact h1
  have hH_trace : ∀ τ : ℝ, H (ghizzettiVec a b 1 τ) =
      max 0 (1 - M * (4 * Real.sin ((τ - τ₀) / 2) ^ 2)) := fun τ ↦ by
    dsimp only [H]
    rw [ghizzettiVec_zero, ghizzettiVec_one, ghizzettiW_one, ghizzettiZ_one,
      mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']
    congr 2
    have hcs : (Real.cos τ - Real.cos τ₀) ^ 2 + (Real.sin τ - Real.sin τ₀) ^ 2 =
        2 * (1 - Real.cos (τ - τ₀)) := by
      have h1 := Real.cos_sq_add_sin_sq τ
      have h2 := Real.cos_sq_add_sin_sq τ₀
      have h3 := Real.cos_sub τ τ₀
      nlinarith
    have hhalf : 1 - Real.cos (τ - τ₀) = 2 * Real.sin ((τ - τ₀) / 2) ^ 2 := by
      have hc2 := Real.cos_two_mul ((τ - τ₀) / 2)
      rw [show 2 * ((τ - τ₀) / 2) = τ - τ₀ by ring] at hc2
      have hsc := Real.sin_sq_add_cos_sq ((τ - τ₀) / 2)
      linarith
    rw [hcs, hhalf]; ring
  have hF_nonpos : ∀ τ ∈ Set.Icc (τ₀ - Real.pi) (τ₀ + Real.pi), F τ ≤ 0 := by
    intro τ hτ
    by_cases hlt : |τ - τ₀| < δ
    · have hK_neg : K τ < 0 := hδ₀ (by rw [Real.dist_eq]; exact hlt.trans_le (min_le_left _ _))
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_left 0 _) hK_neg.le
    · push Not at hlt
      have habs_le : |(τ - τ₀) / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_two]
        exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
          zero_le_two)
      have habs_ge : δ / 2 ≤ |(τ - τ₀) / 2| := by
        rw [abs_div, abs_two]; linarith
      have hsin_abs : Real.sin |(τ - τ₀) / 2| ≤ |Real.sin ((τ - τ₀) / 2)| := by
        rcases le_total 0 ((τ - τ₀) / 2) with h | h
        · rw [abs_of_nonneg h]; exact le_abs_self _
        · rw [abs_of_nonpos h, Real.sin_neg]; exact neg_le_abs _
      have hsin_ge : Real.sin (δ / 2) ≤ |Real.sin ((τ - τ₀) / 2)| :=
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) habs_le habs_ge).trans hsin_abs
      have hsq_ge : Real.sin (δ / 2) ^ 2 ≤ Real.sin ((τ - τ₀) / 2) ^ 2 := by
        rw [← sq_abs (Real.sin ((τ - τ₀) / 2))]
        exact pow_le_pow_left₀ hsin_pos.le hsin_ge 2
      have hM_ge : 1 ≤ M * (4 * Real.sin ((τ - τ₀) / 2) ^ 2) := by
        dsimp only [M]
        rw [one_div_mul_eq_div]
        exact (one_le_div (by positivity)).mpr (by linarith)
      have hH0 : H (ghizzettiVec a b 1 τ) = 0 := by
        rw [hH_trace τ]; exact max_eq_left (by linarith)
      simp [F, hH0]
  have hF_tau0 : F τ₀ = K τ₀ := by
    dsimp only [F]; rw [hH_trace τ₀]; simp [sub_self]
  have hev_half : ∀ᶠ τ in 𝓝 τ₀, F τ ≤ K τ₀ / 2 :=
    ((tendsto_order.mp hF_cont.continuousAt).2 (K τ₀ / 2) (by rw [hF_tau0]; linarith)).mono
      fun _ h ↦ h.le
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.eventually_nhds_iff.mp hev_half
  let η := min (η₀ / 2) (Real.pi / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by positivity)
  have hη_le_pi : η ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hint_split : ∫ τ in (τ₀ - Real.pi)..(τ₀ + Real.pi), F τ =
      (∫ τ in (τ₀ - Real.pi)..(τ₀ - η), F τ) +
        (∫ τ in (τ₀ - η)..(τ₀ + η), F τ) +
        (∫ τ in (τ₀ + η)..(τ₀ + Real.pi), F τ) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := τ₀ - Real.pi)
      (b := τ₀ - η) (c := τ₀ + η) (hF_cont.intervalIntegrable _ _)
      (hF_cont.intervalIntegrable _ _)
    have h123 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := τ₀ - Real.pi)
      (b := τ₀ + η) (c := τ₀ + Real.pi) (hF_cont.intervalIntegrable _ _)
      (hF_cont.intervalIntegrable _ _)
    linarith
  have hi1 : ∫ τ in (τ₀ - Real.pi)..(τ₀ - η), F τ ≤ 0 := by
    calc ∫ τ in (τ₀ - Real.pi)..(τ₀ - η), F τ
        ≤ ∫ _ in (τ₀ - Real.pi)..(τ₀ - η), (0 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hF_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun τ hτ ↦ hF_nonpos τ ⟨hτ.1, by linarith [hτ.2]⟩
      _ = 0 := by simp
  have hi3 : ∫ τ in (τ₀ + η)..(τ₀ + Real.pi), F τ ≤ 0 := by
    calc ∫ τ in (τ₀ + η)..(τ₀ + Real.pi), F τ
        ≤ ∫ _ in (τ₀ + η)..(τ₀ + Real.pi), (0 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hF_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun τ hτ ↦ hF_nonpos τ ⟨by linarith [hτ.1], hτ.2⟩
      _ = 0 := by simp
  have hi2 : ∫ τ in (τ₀ - η)..(τ₀ + η), F τ ≤ η * K τ₀ := by
    calc ∫ τ in (τ₀ - η)..(τ₀ + η), F τ
        ≤ ∫ _ in (τ₀ - η)..(τ₀ + η), (K τ₀ / 2) :=
          intervalIntegral.integral_mono_on (by linarith) (hF_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun τ hτ ↦ hη₀ (by
              rw [Real.dist_eq]
              have : |τ - τ₀| ≤ η := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
              exact this.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₀_pos)))
      _ = η * K τ₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlt_zero : ∫ τ in (0 : ℝ)..(2 * Real.pi), F τ < 0 := by
    rw [hshift, hint_split]
    have hprod_neg : η * K τ₀ < 0 := mul_neg_of_pos_of_neg hη_pos hneg
    linarith
  linarith

/-- Pointwise nonnegativity of `ghizzettiKernel`: for $0 < q < 1$, $q \le r < 1$, and
$\theta, \tau \in \mathbb{R}$, $K_q(r, \theta, \tau) \ge 0$. -/
theorem ghizzettiKernel_nonneg {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqr : q ≤ r)
    (hr1 : r < 1) (θ τ₀ : ℝ) :
    0 ≤ ghizzettiKernel q r θ τ₀ := by
  have hr0 : 0 < r := hq0.trans_le hqr
  obtain ⟨ρ, hρ, hρ0, hq_eq⟩ := exists_rho_annulusRadiusQ_eq hq0 hq1
  set a := ellipseSemiMajor 1 ρ; set b := ellipseSemiMinor 1 ρ
  have hb : 0 < b := ellipseSemiMinor_pos zero_lt_one
  have hba : b < a := ellipseSemiMinor_lt_ellipseSemiMajor zero_lt_one hρ hρ0
  have ha : 0 < a := hb.trans hba
  obtain ⟨Ω, mΩ, _, P, B₁, B₂, _, _, hB⟩ :=
    exists_nontrivial_isFilteredCorrelatedBrownian (ρ := ρ) ⟨hρ.1.le, hρ.2.le⟩
  have := hB.toIsCorrelatedPreBrownian.isProbabilityMeasure
  have hW := IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM hB hρ hρ0
  have hz_mem : ghizzettiVec a b r θ ∈ canonicalEllipse 1 ρ := by
    rw [mem_canonicalEllipse_iff]
    rcases eq_or_lt_of_le hqr with rfl | hgt
    · rw [← hq_eq, ghizzettiVec_q_eq_focal hb hba θ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero, zero_div,
        add_zero, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ a ^ 2 - b ^ 2)]
      have hcos : Real.cos θ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
      have h1 : (a ^ 2 - b ^ 2) * Real.cos θ ^ 2 ≤ a ^ 2 - b ^ 2 :=
        mul_le_of_le_one_right (by nlinarith) hcos
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
      exact (div_lt_one (sq_pos_of_pos ha)).mpr (by linarith)
    · rw [← hq_eq] at hgt; exact ghizzettiVec_mem_ellipse hb hba hgt hr1 θ
  refine nonneg_of_forall_ellipse_bump_integral_nonneg ha hb
    (continuous_ghizzettiKernel_tau hq0.le hq1 hqr hr0 hr1 θ)
    (ghizzettiKernel_periodic_tau q r θ) (fun H hHc hHnn ↦ ?_) τ₀
  obtain ⟨hu_harm, hu_cont, hu_bdry, _⟩ :=
    ellipseDirichletSolution_solves_canonicalEllipse zero_lt_one hρ hρ0 hHc.continuousOn
  set u := ellipseDirichletSolution a b H
  have hstop := IsIndepBrownian.integral_stopped_canonicalEllipse_eq
    hW zero_lt_one hρ hz_mem hu_cont hu_harm
  obtain ⟨W', _, hW'_ind, _, hW'_cont, hW'_zero, _, hWW'⟩ := hW.exists_clean_filtered_version
  have hfin' := hW'_ind.ae_firstExitTime_lt_top_of_isBounded (ghizzettiVec a b r θ)
    (isBounded_canonicalEllipse zero_lt_one hρ)
  have hae_nn : 0 ≤ᵐ[P] fun ω ↦ u (euclideanDisplacedProcess (ghizzettiVec a b r θ)
      (choleskyDecorrelatedBM ρ B₁ B₂)
      ((firstExitTime (euclideanDisplacedProcess (ghizzettiVec a b r θ)
        (choleskyDecorrelatedBM ρ B₁ B₂)) (canonicalEllipse 1 ρ) ω).untopD 0) ω) := by
    filter_upwards [hWW', hfin'] with ω hω hτ'
    let X' := euclideanDisplacedProcess (ghizzettiVec a b r θ) W'
    have hpath : ∀ t, euclideanDisplacedProcess (ghizzettiVec a b r θ)
        (choleskyDecorrelatedBM ρ B₁ B₂) t ω = X' t ω :=
      fun t ↦ by ext i; simp [X', hω i t]
    have htime : firstExitTime (euclideanDisplacedProcess (ghizzettiVec a b r θ)
        (choleskyDecorrelatedBM ρ B₁ B₂)) (canonicalEllipse 1 ρ) ω =
        firstExitTime X' (canonicalEllipse 1 ρ) ω := by
      simp only [firstExitTime_apply]; simp_rw [hpath]
    have hfr : X' ((firstExitTime X' (canonicalEllipse 1 ρ) ω).untopD 0) ω ∈
        canonicalEllipseBoundary 1 ρ := by
      rw [← frontier_canonicalEllipse_eq zero_lt_one hρ]
      exact mem_frontier_of_firstExitTime_lt_top (isOpen_canonicalEllipse 1 ρ)
        (continuous_euclideanDisplacedProcess _ fun i ↦ hW'_cont i ω)
        (by dsimp only [X']
            rw [euclideanDisplacedProcess_zero_of_eq_zero _ fun i ↦ hW'_zero i ω]
            exact hz_mem) hτ'
    rw [htime, hpath, hu_bdry _ hfr]
    exact hHnn _
  have hu_z_nn : 0 ≤ u (ghizzettiVec a b r θ) := hstop ▸ integral_nonneg_of_ae hae_nn
  have hrep := ellipseDirichletSolution_ghizzettiVec hb hba
    ⟨hq_eq.symm ▸ hqr, hr1.le⟩
    ((continuous_ellipseAngularTrace ha.ne' hb.ne' hHc.continuousOn).intervalIntegrable
      0 (2 * Real.pi)) θ
  rw [ghizzettiPoissonExt_def, ite_eq_right hr1.ne, ghizzettiPoissonIntegral_def, hq_eq] at hrep
  simpa only [ellipseAngularTrace_apply] using hrep ▸ hu_z_nn

/-! ### Explicit Harmonic Hitting Measure and Main Hitting-Distribution Theorem -/

/-- Explicit hitting-place Borel measure on `Metric.sphere 0 R` for $\rho$-correlated planar
Brownian motion at Ghizzetti parameters $(r, \theta)$, defined by pushing forward the density
`ghizzettiKernel (annulusRadiusQ a b) r θ` on $(0, 2\pi]$ along `diskBoundaryCurve R ρ`. -/
noncomputable def diskHittingMeasure (R ρ r θ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
    (fun τ ↦ ENNReal.ofReal
      (ghizzettiKernel (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) r θ τ))).map
    (diskBoundaryCurve R ρ)

/-- Definitional unfolding of `diskHittingMeasure`. -/
theorem diskHittingMeasure_def (R ρ r θ : ℝ) :
    diskHittingMeasure R ρ r θ =
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
        (fun τ ↦ ENNReal.ofReal
          (ghizzettiKernel (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ))
            r θ τ))).map (diskBoundaryCurve R ρ) := rfl

/-- `diskHittingMeasure R ρ r θ` assigns zero measure to the complement of `Metric.sphere 0 R`
whenever $R > 0$ and $\rho \in (-1, 1) \setminus \{0\}$. -/
@[simp]
theorem diskHittingMeasure_compl_sphere {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ0 : ρ ≠ 0) (r θ : ℝ) :
    diskHittingMeasure R ρ r θ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ = 0 := by
  rw [diskHittingMeasure_def,
    Measure.map_apply (continuous_diskBoundaryCurve R ρ).measurable
      isClosed_sphere.measurableSet.compl]
  have hempty :
      diskBoundaryCurve R ρ ⁻¹' (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ = ∅ := by
    ext τ
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact diskBoundaryCurve_mem_sphere hR hρ hρ0 τ
  simp [hempty]

private lemma diskHitting_kernel_props {R ρ r : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    (hr : r ∈ Set.Ico (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) 1)
    (θ : ℝ) :
    let q := annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
    Continuous (fun τ ↦ ghizzettiKernel q r θ τ) ∧
      (∀ τ, 0 ≤ ghizzettiKernel q r θ τ) ∧
      ∫ τ in (0 : ℝ)..(2 * Real.pi), ghizzettiKernel q r θ τ = 1 := by
  dsimp only
  set q := annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
  have hb : 0 < ellipseSemiMinor R ρ := ellipseSemiMinor_pos hR
  have hba : ellipseSemiMinor R ρ < ellipseSemiMajor R ρ :=
    ellipseSemiMinor_lt_ellipseSemiMajor hR hρ hρ0
  have hq0 : 0 < q := annulusRadiusQ_pos hb hba
  have hq1 : q < 1 := annulusRadiusQ_lt_one hb hba
  have hr0 : 0 < r := hq0.trans_le hr.1
  exact ⟨continuous_ghizzettiKernel_tau hq0.le hq1 hr.1 hr0 hr.2 θ,
    fun τ ↦ ghizzettiKernel_nonneg hq0 hq1 hr.1 hr.2 θ τ,
    integral_ghizzettiKernel_eq_one hq0.le hq1 hr.1 hr0 hr.2 θ⟩

/-- For $R > 0$, $\rho \in (-1, 1) \setminus \{0\}$, and $r \in [q, 1)$,
`diskHittingMeasure R ρ r θ` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem diskHittingMeasure_isProbabilityMeasure {R ρ r : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    (hr : r ∈ Set.Ico (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) 1)
    (θ : ℝ) :
    IsProbabilityMeasure (diskHittingMeasure R ρ r θ) := by
  constructor
  obtain ⟨hK_cont, hK_nonneg, hK_int_one⟩ := diskHitting_kernel_props hR hρ hρ0 hr θ
  set q := annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
  have hK_int : Integrable (fun τ ↦ ghizzettiKernel q r θ τ)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (hK_cont.intervalIntegrable 0 (2 * Real.pi)).1
  have hK_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))]
      fun τ ↦ ghizzettiKernel q r θ τ := Eventually.of_forall hK_nonneg
  rw [diskHittingMeasure_def,
    Measure.map_apply (continuous_diskBoundaryCurve R ρ).measurable .univ,
    preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hK_int hK_nn,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    hK_int_one, ENNReal.ofReal_one]

private lemma integral_diskHittingMeasure {R ρ r : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    (hr : r ∈ Set.Ico (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) 1)
    (θ : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContinuousOn g (Metric.sphere 0 R)) :
    ∫ w, g w ∂diskHittingMeasure R ρ r θ =
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
        g (diskBoundaryCurve R ρ τ) *
          ghizzettiKernel
            (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) r θ τ := by
  obtain ⟨hK_cont, hK_nonneg, _⟩ := diskHitting_kernel_props hR hρ hρ0 hr θ
  set q := annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
  let g_ext : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.sphere 0 R).indicator g
  have hg_aesm : AEStronglyMeasurable g_ext (diskHittingMeasure R ρ r θ) :=
    (aestronglyMeasurable_indicator_iff isClosed_sphere.measurableSet).mpr
      (hg.aestronglyMeasurable isClosed_sphere.measurableSet)
  have hg_ae : g =ᵐ[diskHittingMeasure R ρ r θ] g_ext := by
    have hcompl : ∀ᵐ w ∂diskHittingMeasure R ρ r θ,
        w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R :=
      ae_iff.mpr (diskHittingMeasure_compl_sphere hR hρ hρ0 r θ)
    filter_upwards [hcompl] with w hw
    simp [g_ext, Set.indicator_of_mem hw]
  have hK_meas : Measurable (fun τ ↦ ENNReal.ofReal (ghizzettiKernel q r θ τ)) :=
    hK_cont.measurable.ennreal_ofReal
  rw [integral_congr_ae hg_ae, diskHittingMeasure_def,
    integral_map (continuous_diskBoundaryCurve R ρ).measurable.aemeasurable hg_aesm,
    integral_withDensity_eq_integral_toReal_smul hK_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hK_nonneg τ), smul_eq_mul,
    g_ext, Set.indicator_of_mem (diskBoundaryCurve_mem_sphere hR hρ hρ0 τ)]
  ring

private lemma exists_clean_correlated_exit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ρ R : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB : IsCorrelatedBrownian ρ B₁ B₂ P) (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ Z : Ω → EuclideanSpace ℝ (Fin 2), Measurable Z ∧
      (fun ω ↦ euclideanDisplacedProcess x₀ ![B₁, B₂]
        ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0)
        ω) =ᵐ[P] Z := by
  have hW := IsCorrelatedBrownian.isIndepBrownian_choleskyDecorrelatedBM hB hρ hρ0
  obtain ⟨W', ℱ, _, hW'_filt, hW'_cont, _, _, hWW'⟩ := hW.exists_clean_filtered_version
  let X' := euclideanDisplacedProcess (choleskyLinearMap ρ x₀) W'
  let τ' := firstExitTime X' (canonicalEllipse R ρ)
  have hX'_cont : ∀ ω, Continuous (X' · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess _ fun i ↦ hW'_cont i ω
  have hX'_adp : Adapted ℱ X' := adapted_euclideanDisplacedProcess _ fun i ↦ hW'_filt.2.2.1 i
  have hτ'_st : IsStoppingTime ℱ τ' :=
    hX'_adp.isStoppingTime_firstExitTime hX'_cont (isOpen_canonicalEllipse R ρ)
  let Z : Ω → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ choleskyInvLinearMap ρ (X' ((τ' ω).untopD 0) ω)
  have hZ_meas : Measurable Z :=
    (choleskyInvLinearMap ρ).continuous.measurable.comp
      ((measurable_stopped_untopD hX'_adp hX'_cont hτ'_st).mono hτ'_st.measurableSpace_le le_rfl)
  refine ⟨Z, hZ_meas, ?_⟩
  filter_upwards [hWW'] with ω hω
  have hpath : ∀ t, euclideanDisplacedProcess (choleskyLinearMap ρ x₀)
      (choleskyDecorrelatedBM ρ B₁ B₂) t ω = X' t ω :=
    fun t ↦ by ext i; simp [X', hω i t]
  have htime : firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω =
      τ' ω := by
    rw [firstExitTime_ball_eq_firstExitTime_canonicalEllipse hR hρ hρ0]
    simp only [τ', firstExitTime_apply]; simp_rw [hpath]
  simp only [Z, htime, ← hpath, choleskyLinearMap_displaced_eq,
    choleskyInvLinearMap_choleskyLinearMap hρ hρ0]

/-- Exact identification of the exit-place law of $\rho$-correlated planar Brownian motion from
`Metric.ball 0 R` with `diskHittingMeasure R ρ r θ` when
`choleskyLinearMap ρ x₀ = ghizzettiVec a b r θ` ($r \in [q, 1)$). -/
theorem IsCorrelatedBrownian.map_stopped_firstExitTime_ball_eq_diskHittingMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ R r θ : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsCorrelatedBrownian ρ B₁ B₂ P) (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    (hr : r ∈ Set.Ico (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) 1)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Metric.ball 0 R)
    (hvec : choleskyLinearMap ρ x₀ =
      ghizzettiVec (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) r θ) :
    P.map (fun ω ↦ euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω) =
      diskHittingMeasure R ρ r θ := by
  have := hB.toIsCorrelatedPreBrownian.isProbabilityMeasure
  obtain ⟨Z, hZ_meas, hae_Z⟩ := exists_clean_correlated_exit hB hR hρ hρ0 x₀
  rw [Measure.map_congr hae_Z]
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ_meas .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (diskHittingMeasure R ρ r θ) :=
    diskHittingMeasure_isProbabilityMeasure hR hρ hρ0 hr θ
  let μ₁ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨P.map Z, inferInstance⟩
  let μ₂ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨diskHittingMeasure R ρ r θ, inferInstance⟩
  suffices hμ : μ₁ = μ₂ from congrArg FiniteMeasure.toMeasure hμ
  refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
  change ∫ w, f w ∂P.map Z = ∫ w, f w ∂diskHittingMeasure R ρ r θ
  rw [integral_map hZ_meas.aemeasurable f.continuous.aestronglyMeasurable,
    integral_diskHittingMeasure hR hρ hρ0 hr θ f.continuous.continuousOn,
    ← diskCorrelatedSolution_eq_integral_ghizzettiKernel hR hρ hρ0 hr f.continuous.continuousOn
      hvec,
    ← (IsCorrelatedBrownian.integral_stopped_ball_eq_diskCorrelatedSolution hB hR hρ hρ0 hx₀
      f.continuous.continuousOn).2.2]
  exact integral_congr_ae (hae_Z.symm.fun_comp f)

/-- Borel hitting-probability integral formula at Ghizzetti parameters $(r, \theta)$: for any
measurable subset $S \subseteq \mathbb{R}^2$, the probability that the stopped correlated Brownian
motion exits `Metric.ball 0 R` through $S$ equals the integral of `ghizzettiKernel q r θ` over
$\{\tau \in (0, 2\pi] : \mathrm{diskBoundaryCurve}(R, \rho, \tau) \in S\}$. -/
theorem IsCorrelatedBrownian.probReal_stopped_ball_mem_of_ghizzettiVec {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ R r θ : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsCorrelatedBrownian ρ B₁ B₂ P) (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    (hr : r ∈ Set.Ico (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) 1)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Metric.ball 0 R)
    (hvec : choleskyLinearMap ρ x₀ =
      ghizzettiVec (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) r θ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    P.real {ω | euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω ∈
      S} =
      ∫ τ in {τ ∈ Set.Ioc 0 (2 * Real.pi) | diskBoundaryCurve R ρ τ ∈ S},
        ghizzettiKernel
          (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) r θ τ := by
  obtain ⟨Z, hZ_meas, hae_Z⟩ := exists_clean_correlated_exit hB hR hρ hρ0 x₀
  obtain ⟨hK_cont, hK_nonneg, _⟩ := diskHitting_kernel_props hR hρ hρ0 hr θ
  have hZ₀_aem : AEMeasurable (fun ω ↦ euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0)
      ω) P := hZ_meas.aemeasurable.congr hae_Z.symm
  have hmap := IsCorrelatedBrownian.map_stopped_firstExitTime_ball_eq_diskHittingMeasure
    hB hR hρ hρ0 hr hx₀ hvec
  have hpre_meas : MeasurableSet (diskBoundaryCurve R ρ ⁻¹' S) :=
    hS.preimage (continuous_diskBoundaryCurve R ρ).measurable
  set q := annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
  let ES : Set ℝ := {τ ∈ Set.Ioc 0 (2 * Real.pi) | diskBoundaryCurve R ρ τ ∈ S}
  have hES_eq : diskBoundaryCurve R ρ ⁻¹' S ∩ Set.Ioc 0 (2 * Real.pi) = ES :=
    Set.inter_comm _ _
  have hES_meas : MeasurableSet ES := measurableSet_Ioc.inter hpre_meas
  have hK_int : IntegrableOn (fun τ ↦ ghizzettiKernel q r θ τ) ES volume :=
    (hK_cont.intervalIntegrable 0 (2 * Real.pi)).1.mono_set fun _ h ↦ h.1
  have hK_nn : 0 ≤ᵐ[volume.restrict ES] fun τ ↦ ghizzettiKernel q r θ τ :=
    Eventually.of_forall hK_nonneg
  have hmeas_eq : P {ω | euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω ∈
      S} = ENNReal.ofReal (∫ τ in ES, ghizzettiKernel q r θ τ) := by
    change P ((fun ω ↦ euclideanDisplacedProcess x₀ ![B₁, B₂]
      ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω) ⁻¹'
      S) = ENNReal.ofReal (∫ τ in ES, ghizzettiKernel q r θ τ)
    rw [← Measure.map_apply_of_aemeasurable hZ₀_aem hS, hmap, diskHittingMeasure_def,
      Measure.map_apply (continuous_diskBoundaryCurve R ρ).measurable hS,
      withDensity_apply _ hpre_meas, Measure.restrict_restrict hpre_meas, hES_eq,
      ← ofReal_integral_eq_lintegral_ofReal hK_int hK_nn]
  rw [Measure.real_def, hmeas_eq,
    ENNReal.toReal_ofReal (setIntegral_nonneg hES_meas fun τ _ ↦ hK_nonneg τ)]

/-- Main hitting-distribution theorem for a $\rho$-correlated planar Brownian motion starting at
any $x_0 \in \mathrm{ball}(0, R)$ ($R > 0$, $\rho \in (-1, 1) \setminus \{0\}$): setting
$a = \mathrm{ellipseSemiMajor}(R, \rho)$, $b = \mathrm{ellipseSemiMinor}(R, \rho)$,
$q = \mathrm{annulusRadiusQ}(a, b)$, $p_0 = T(\rho)(x_0)$,
$r = \mathrm{ghizzettiInvR}(a, b, p_{0,0}, p_{0,1})$, and $\eta = \log(r / q)$, there exists an
angle $\theta \in [0, 2\pi]$ recovering $p_0 = \mathrm{ghizzettiVec}(a, b, r, \theta)$ and
$|\sin\theta| = \mathrm{ghizzettiInvSinAbs}(a, b, p_{0,0}, p_{0,1})$ such that the stopped exit
law equals `diskHittingMeasure R ρ r θ`, every Borel hitting probability is given by integrating
`ghizzettiKernel q r θ` over $\{\tau \in (0, 2\pi] : \mathrm{diskBoundaryCurve}(R, \rho, \tau) \in
S\}$, and `ghizzettiKernel q r θ τ` equals both the alternating series of reflected classical
Poisson kernels and `ellipticKernel (ellipticHatEta a b) η θ τ`. -/
theorem IsCorrelatedBrownian.probReal_stopped_ball_mem_eq_integral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ R : ℝ} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB : IsCorrelatedBrownian ρ B₁ B₂ P) (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Metric.ball 0 R) :
    let a := ellipseSemiMajor R ρ
    let b := ellipseSemiMinor R ρ
    let q := annulusRadiusQ a b
    let p₀ := choleskyLinearMap ρ x₀
    let r := ghizzettiInvR a b (p₀ 0) (p₀ 1)
    let η := Real.log (r / q)
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
      (r ∈ Set.Ico q 1 ∧ r = q * Real.exp η ∧ η ∈ Set.Ico 0 (ellipticHatEta a b)) ∧
      (ghizzettiVec a b r θ = p₀ ∧ |Real.sin θ| = ghizzettiInvSinAbs a b (p₀ 0) (p₀ 1)) ∧
      P.map (fun ω ↦ euclideanDisplacedProcess x₀ ![B₁, B₂]
        ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0)
        ω) = diskHittingMeasure R ρ r θ ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet S →
        P.real {ω | euclideanDisplacedProcess x₀ ![B₁, B₂]
          ((firstExitTime (euclideanDisplacedProcess x₀ ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0)
          ω ∈ S} =
          ∫ τ in {τ ∈ Set.Ioc 0 (2 * Real.pi) | diskBoundaryCurve R ρ τ ∈ S},
            ghizzettiKernel q r θ τ) ∧
      ∀ τ : ℝ,
        ghizzettiKernel q r θ τ =
          classicalPoissonKernel r (θ - τ) + ∑' j : ℕ,
            (classicalPoissonKernel (q ^ (2 * (2 * j + 1)) / r) (θ + τ) -
              classicalPoissonKernel (r * q ^ (2 * (2 * j + 1))) (θ + τ) -
              classicalPoissonKernel (q ^ (4 * (j + 1)) / r) (θ - τ) +
              classicalPoissonKernel (r * q ^ (4 * (j + 1))) (θ - τ)) ∧
        ghizzettiKernel q r θ τ = ellipticKernel (ellipticHatEta a b) η θ τ := by
  dsimp only
  set a := ellipseSemiMajor R ρ
  set b := ellipseSemiMinor R ρ
  set q := annulusRadiusQ a b
  set p₀ := choleskyLinearMap ρ x₀
  have ha : 0 < a := ellipseSemiMajor_pos hR hρ
  have hb : 0 < b := ellipseSemiMinor_pos hR
  have hba : b < a := ellipseSemiMinor_lt_ellipseSemiMajor hR hρ hρ0
  have hq0 : 0 < q := annulusRadiusQ_pos hb hba
  have hp₀_lt : (p₀ 0) ^ 2 / a ^ 2 + (p₀ 1) ^ 2 / b ^ 2 < 1 :=
    mem_canonicalEllipse_iff.mp ((choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0 x₀).mpr hx₀)
  obtain ⟨r₀, hr₀_Icc, θ, hθ_Icc, hvec₀, hinv_r, hinv_sin⟩ :=
    ghizzettiVec_surj_closedEllipse hb hba hp₀_lt.le
  set r := ghizzettiInvR a b (p₀ 0) (p₀ 1)
  have hr_eq : r = r₀ := hinv_r
  rw [← hr_eq] at hr₀_Icc hvec₀
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    rw [hr1] at hvec₀
    have hbd := ghizzettiVec_one_mem_boundary ha.ne' hb.ne' θ
    rw [hvec₀] at hbd
    linarith
  have hr_Ico : r ∈ Set.Ico q 1 := ⟨hr₀_Icc.1, lt_of_le_of_ne hr₀_Icc.2 hr_ne1⟩
  set η := Real.log (r / q)
  have hdiv_ge1 : 1 ≤ r / q := (one_le_div hq0).mpr hr_Ico.1
  have hdiv_pos : 0 < r / q := zero_lt_one.trans_le hdiv_ge1
  have hr_exp : r = q * Real.exp η := by
    dsimp only [η]; rw [Real.exp_log hdiv_pos, mul_div_cancel₀ _ hq0.ne']
  have hη_nn : 0 ≤ η := Real.log_nonneg hdiv_ge1
  have hη_lt : η < ellipticHatEta a b := by
    have hexp_lt : Real.exp η < Real.exp (ellipticHatEta a b) := by
      rw [Real.exp_log hdiv_pos, exp_ellipticHatEta hb hba, ← one_div]
      exact div_lt_div_of_pos_right hr_Ico.2 hq0
    exact Real.exp_lt_exp.mp hexp_lt
  refine ⟨θ, hθ_Icc, ⟨hr_Ico, hr_exp, ⟨hη_nn, hη_lt⟩⟩, ⟨hvec₀, hinv_sin⟩,
    IsCorrelatedBrownian.map_stopped_firstExitTime_ball_eq_diskHittingMeasure
      hB hR hρ hρ0 hr_Ico hx₀ hvec₀.symm,
    fun S hS ↦ IsCorrelatedBrownian.probReal_stopped_ball_mem_of_ghizzettiVec
      hB hR hρ hρ0 hr_Ico hx₀ hvec₀.symm hS,
    fun τ ↦ ⟨ghizzettiKernel_eq_classicalPoissonKernel_series hq0 hr_Ico.1 hr_Ico.2 θ τ, ?_⟩⟩
  have hell := ellipticKernel_eq_ghizzetti_series hb hba η θ τ
  dsimp only at hell
  rw [hell, ← hr_exp, ghizzettiKernel_def]
  simp_rw [ghizzettiKernelTerm_def]; rfl

/-! ### Domain-Authentic Non-Vacuity Witness -/

/-- Concrete intended-domain non-vacuity witness on canonical glued Wiener space: for correlation
$\rho = 3/5$, radius $R = 1$, and center starting point $x_0 = 0 \in \mathrm{ball}(0, 1)$, there
exists a nontrivial filtered probability space carrying a $(3/5)$-correlated planar Brownian motion
whose exit time from the unit disk is almost surely finite, whose stopped position lies almost
surely on the unit circle, and whose exit-place law equals the probability measure
`diskHittingMeasure 1 (3 / 5) q (Real.pi / 2)` for the corresponding inner radius $q$. -/
theorem exists_correlated_disk_hitting_witness :
    let R : ℝ := 1
    let ρ : ℝ := 3 / 5
    let q := annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B₁ B₂ : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsFilteredCorrelatedBrownian ℱ ρ B₁ B₂ P ∧
      IsCorrelatedBrownian ρ B₁ B₂ P ∧
      IsProbabilityMeasure (diskHittingMeasure R ρ q (Real.pi / 2)) ∧
      (∀ᵐ ω ∂P,
        firstExitTime (euclideanDisplacedProcess 0 ![B₁, B₂]) (Metric.ball 0 R) ω < ⊤) ∧
      (∀ᵐ ω ∂P, euclideanDisplacedProcess 0 ![B₁, B₂]
        ((firstExitTime (euclideanDisplacedProcess 0 ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      P.map (fun ω ↦ euclideanDisplacedProcess 0 ![B₁, B₂]
        ((firstExitTime (euclideanDisplacedProcess 0 ![B₁, B₂]) (Metric.ball 0 R) ω).untopD 0) ω) =
        diskHittingMeasure R ρ q (Real.pi / 2) := by
  dsimp only
  have hR : (0 : ℝ) < 1 := zero_lt_one
  have hρ : (3 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hρ0 : (3 / 5 : ℝ) ≠ 0 := by norm_num
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 := mem_ball_self hR
  set a := ellipseSemiMajor 1 (3 / 5)
  set b := ellipseSemiMinor 1 (3 / 5)
  set q := annulusRadiusQ a b
  have hb : 0 < b := ellipseSemiMinor_pos hR
  have hba : b < a := ellipseSemiMinor_lt_ellipseSemiMajor hR hρ hρ0
  have hr : q ∈ Set.Ico q 1 := ⟨le_rfl, annulusRadiusQ_lt_one hb hba⟩
  have hvec : choleskyLinearMap (3 / 5) (0 : EuclideanSpace ℝ (Fin 2)) =
      ghizzettiVec a b q (Real.pi / 2) := by
    rw [map_zero, ghizzettiVec_q_eq_focal hb hba (Real.pi / 2), Real.cos_pi_div_two, mul_zero]
    ext i; fin_cases i <;> simp
  obtain ⟨Ω, mΩ, ℱ, P, B₁, B₂, hnt, hfilt, hB⟩ :=
    exists_nontrivial_isFilteredCorrelatedBrownian (ρ := (3 / 5 : ℝ)) ⟨hρ.1.le, hρ.2.le⟩
  exact ⟨Ω, mΩ, ℱ, P, B₁, B₂, hnt, hfilt, hB,
    diskHittingMeasure_isProbabilityMeasure hR hρ hρ0 hr (Real.pi / 2),
    IsCorrelatedBrownian.ae_firstExitTime_ball_lt_top hB hR hρ hρ0 0,
    IsCorrelatedBrownian.ae_stopped_firstExitTime_ball_mem_sphere hB hR hρ hρ0 hx₀,
    IsCorrelatedBrownian.map_stopped_firstExitTime_ball_eq_diskHittingMeasure
      hB hR hρ hρ0 hr hx₀ hvec⟩

end Papers.arxiv_2109_00144
