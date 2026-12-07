module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi,
   "On the Classification of Stable Solutions of some elliptic equations in half-space",
   arXiv:2107.04999, https://arxiv.org/abs/2107.04999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04999.Defs
import PaperLib.Analysis.PDE.HalfBallDivergence
import PaperLib.Analysis.PDE.PolarTailVanishing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Half-Ball and Half-Space Pohozaev and Energy Identities

Formalizes Lemma 4.1 (Eq. (4.1)) and the global half-space Pohozaev and energy
identities (Eqs. (4.5)–(4.7)) from Section 4 of Mtiri–Selmi–Zaidi
(`arXiv:2107.04999`) for classical solutions of both the mixed nonlinear Neumann problem and the
mixed nonlinear Dirichlet–Neumann problem.

## Main declarations

* `Papers.arxiv_2107_04999.pohozaev_halfBall_identity`: Lemma 4.1 (Eq. (4.1)),
  the Pohozaev identity on the open half-ball $B_R^+$ for $R > 0$.
* `Papers.arxiv_2107_04999.energy_halfBall_identity`: the energy identity on $B_R^+$ obtained by
  testing the equation against $u$.
* `Papers.arxiv_2107_04999.pohozaev_halfSpace_identity`: the global half-space Pohozaev
  identity (Eq. (4.5)) passed to the limit $R_n \to \infty$ under finite energy assumptions.
* `Papers.arxiv_2107_04999.energy_halfSpace_identity`: the global half-space energy identity
  (Eq. (4.6)).
* `Papers.arxiv_2107_04999.combined_pohozaev_energy_identity`: the linear combination
  (Eq. (4.7)) eliminating the boundary integral $\int_{\Sigma_1} |u|^{q+1}\,dx'$.

## Source correspondence

From `main.tex`:

* Lemma 4.1, Eq. (4.1) — `pohozaev_halfBall_identity`.
* Eq. (4.5) — `pohozaev_halfSpace_identity`.
* Eq. (4.6) — `energy_halfSpace_identity`.
* Eq. (4.7) — `combined_pohozaev_energy_identity`.

## Formalization Notes

None.
-/

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_04999

/-! ### Domain Measurability, Extension, and Integrability Helpers -/

private lemma measurableSet_sigmaOne {N : ℕ} (hN : 2 ≤ N) : MeasurableSet (sigmaOne hN) :=
  (isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous continuous_const).measurableSet.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (firstIdx hN)).continuous).measurableSet

private lemma measurableSet_sigmaTwo {N : ℕ} (hN : 2 ≤ N) : MeasurableSet (sigmaTwo hN) :=
  (isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous continuous_const).measurableSet.inter
    (isOpen_lt (EuclideanSpace.proj (firstIdx hN)).continuous continuous_const).measurableSet

private lemma measurableSet_halfBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfBall hN R) :=
  measurableSet_ball.inter (isOpen_upperHalfSpace hN).measurableSet

private lemma measurableSet_halfSphere {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfSphere hN R) :=
  isClosed_sphere.measurableSet.inter (isOpen_upperHalfSpace hN).measurableSet

private lemma measurableSet_sigmaOneBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (sigmaOneBall hN R) :=
  measurableSet_ball.inter (measurableSet_sigmaOne hN)

private lemma measurableSet_sigmaOneSphere {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (sigmaOneSphere hN R) :=
  isClosed_sphere.measurableSet.inter (measurableSet_sigmaOne hN)

private lemma halfBall_eq_setOf_inner_pos {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    halfBall hN R = Metric.ball 0 R ∩ {x | 0 < ⟪x, inwardUnitNormal hN⟫_ℝ} := by
  ext x
  simp [mem_halfBall_iff, inner_inwardUnitNormal, dist_zero_right]

private lemma halfSphere_eq_setOf_inner_pos {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    halfSphere hN R = Metric.sphere 0 R ∩ {x | 0 < ⟪x, inwardUnitNormal hN⟫_ℝ} := by
  ext x
  simp [mem_halfSphere_iff, inner_inwardUnitNormal]

private lemma integrableOn_halfBall_of_cont {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {gExt g : EuclideanSpace ℝ (Fin N) → ℝ} (hcont : Continuous gExt)
    (heq : EqOn gExt g (halfBall hN R)) :
    IntegrableOn g (halfBall hN R) :=
  ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    (inter_subset_left.trans ball_subset_closedBall)).congr_fun heq (measurableSet_halfBall hN R)

private lemma integrableOn_halfSphere_of_cont {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R)
    {gExt g : EuclideanSpace ℝ (Fin N) → ℝ} (hcont : Continuous gExt)
    (heq : EqOn gExt g (halfSphere hN R)) :
    IntegrableOn g (halfSphere hN R) μHE[N - 1] := by
  let E := EuclideanSpace ℝ (Fin N)
  have hfin : μHE[N - 1] (halfSphere hN R) ≠ (⊤ : ℝ≥0∞) := by
    have hfinE : Module.finrank ℝ E - 1 = N - 1 := by
      dsimp only [E]
      rw [finrank_euclideanSpace_fin]
    have hlt : μHE[N - 1] (Metric.sphere (0 : E) R) < (⊤ : ℝ≥0∞) := by
      rw [← hfinE, TauCeti.euclideanHausdorffMeasure_sphere 0 hR]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        measure_ball_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    exact (lt_of_le_of_lt (measure_mono inter_subset_left) hlt).ne
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) R).exists_bound_of_continuousOn hcont.continuousOn
  exact (Measure.integrableOn_of_bounded hfin hcont.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_halfSphere hN R) fun x hx ↦ hM x hx.1)).congr_fun
    heq (measurableSet_halfSphere hN R)

private lemma integrableOn_flatDisk_of_cont {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {gExt : EuclideanSpace ℝ (Fin N) → ℝ} (hcont : Continuous gExt) :
    IntegrableOn gExt
      (Metric.ball 0 R ∩ {x | ⟪x, inwardUnitNormal hN⟫_ℝ = 0}) μHE[N - 1] := by
  let E := EuclideanSpace ℝ (Fin N)
  let D : Set E := Metric.ball 0 R ∩ {x | ⟪x, inwardUnitNormal hN⟫_ℝ = 0}
  have hmeas : MeasurableSet D :=
    measurableSet_ball.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  let H := (ℝ ∙ inwardUnitNormal hN)ᗮ
  let emb : H → E := Subtype.val
  have hemb_meas : MeasurableEmbedding emb :=
    H.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hsub : D ⊆ {x : E | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} := inter_subset_right
  have hpre : emb ⁻¹' D ⊆ Metric.ball (0 : H) R := fun y hy ↦ by
    simpa [D, emb] using hy.1
  have hfin : μHE[N - 1] D ≠ (⊤ : ℝ≥0∞) := by
    have hfinE : Module.finrank ℝ E - 1 = N - 1 := by
      dsimp only [E]
      rw [finrank_euclideanSpace_fin]
    have hres : (μHE[N - 1] : Measure E).restrict {x : E | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} =
        (volume : Measure H).map emb := by
      rw [← hfinE, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq
        (norm_inwardUnitNormal hN) 0]
      simp [emb]
      rfl
    have hcalc : μHE[N - 1] D ≤ (volume : Measure H) (Metric.ball (0 : H) R) := by
      calc
        μHE[N - 1] D
          = ((μHE[N - 1] : Measure E).restrict {x : E | ⟪x, inwardUnitNormal hN⟫_ℝ = 0}) D := by
              rw [Measure.restrict_apply hmeas, inter_eq_left.mpr hsub]
        _ = (volume : Measure H) (emb ⁻¹' D) := by rw [hres, hemb_meas.map_apply]
        _ ≤ (volume : Measure H) (Metric.ball (0 : H) R) := measure_mono hpre
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne hcalc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hcont.continuousOn
  exact Measure.integrableOn_of_bounded hfin hcont.aestronglyMeasurable
    (ae_restrict_of_forall_mem hmeas fun x hx ↦ hM x (ball_subset_closedBall hx.1))

/-- Global $C^2(\mathbb{R}^N)$ extension of a $C^2(\overline{\mathbb{R}^N_+})$ function with
agreement of values, gradients, and Laplacians on $\mathbb{R}^N_+$. -/
private lemma exists_contDiff_two_extension {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN)) :
    ∃ uExt : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 uExt ∧
      EqOn uExt u (closedUpperHalfSpace hN) ∧
      EqOn (gradient uExt) (gradient u) (upperHalfSpace hN) ∧
      EqOn (Δ uExt) (Δ u) (upperHalfSpace hN) ∧
      Continuous (gradient uExt) ∧
      Continuous (Δ uExt) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hu' : ContDiffOn ℝ 2 u {x : E | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} := by
    rw [← closedUpperHalfSpace_eq_setOf_inner_nonneg hN]
    exact hu
  obtain ⟨uExt, huExt, huExt_eq⟩ :=
    EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace (norm_inwardUnitNormal hN) hu'
  have heq_closed : EqOn uExt u (closedUpperHalfSpace hN) := fun x hx ↦
    huExt_eq ((closedUpperHalfSpace_eq_setOf_inner_nonneg hN) ▸ hx)
  have hev_open : ∀ {x : E}, x ∈ upperHalfSpace hN → uExt =ᶠ[𝓝 x] u := fun hx ↦
    Filter.eventually_of_mem ((isOpen_upperHalfSpace hN).mem_nhds hx) fun _ hy ↦
      heq_closed (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
  have hgrad_cd : ContDiff ℝ 1 (gradient uExt) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (huExt.fderiv_right (by norm_num))
  have hΔ_cont : Continuous (Δ uExt) := by
    let b := stdOrthonormalBasis ℝ E
    have heq : Δ uExt =
        fun y ↦ ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ uExt z (b i)) y (b i) :=
      funext fun y ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((huExt.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
    rw [heq]
    have hsum : Continuous (∑ i : Fin (Module.finrank ℝ E),
        fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ uExt z (b i)) y (b i)) := by
      refine Finset.sum_induction _ (fun f : E → ℝ ↦ Continuous f)
        (fun _ _ hf hg ↦ hf.add hg) continuous_const fun i _ ↦ ?_
      have hi : ContDiff ℝ 1 (fun z ↦ fderiv ℝ uExt z (b i)) :=
        (huExt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const
    convert hsum using 1
    ext y
    simp
  exact ⟨uExt, huExt, heq_closed,
    fun _ hx ↦ by simp only [_root_.gradient, (hev_open hx).fderiv_eq],
    fun _ hx ↦ (laplacian_congr_nhds (hev_open hx)).eq_of_nhds,
    hgrad_cd.continuous, hΔ_cont⟩

private lemma uniqueDiffOn_closedHalfSpace_set {N : ℕ} (hN : 2 ≤ N) :
    UniqueDiffOn ℝ {y : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪y, inwardUnitNormal hN⟫_ℝ} := by
  rw [← closedUpperHalfSpace_eq_setOf_inner_nonneg hN]
  have hconv : Convex ℝ (closedUpperHalfSpace hN) :=
    (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (lastIdx hN)).toLinearMap
  have hne : (interior (closedUpperHalfSpace hN)).Nonempty := by
    refine ⟨inwardUnitNormal hN, mem_interior.mpr ⟨upperHalfSpace hN,
      upperHalfSpace_subset_closedUpperHalfSpace hN, isOpen_upperHalfSpace hN, ?_⟩⟩
    rw [mem_upperHalfSpace_iff, ← inner_inwardUnitNormal hN, real_inner_self_eq_norm_sq,
      norm_inwardUnitNormal]
    norm_num
  exact uniqueDiffOn_convex hconv hne

/-! ### Power Function Regularity and Gradient Identities -/

/-- Pointwise derivative of $t \mapsto |t|^r$ on $\mathbb{R}$ for $r > 2$. -/
private lemma hasDerivAt_abs_rpow {r : ℝ} (hr : 2 < r) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ r) (r * (|t| ^ (r - 2) * t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hmul : r * (|t| ^ (r - 2) * t) = r * (-t) ^ (r - 1) * (-1) := by
      have hpos : 0 < -t := neg_pos.mpr ht
      rw [abs_of_neg ht]
      have hpow : (-t) ^ (r - 1) = (-t) ^ (r - 2) * (-t) := by
        have heq : r - 1 = (r - 2) + 1 := by ring
        rw [heq, Real.rpow_add hpos, Real.rpow_one]
      rw [hpow]
      ring
    rw [hmul]
    have hcomp : HasDerivAt (fun s : ℝ ↦ (-s) ^ r) (r * (-t) ^ (r - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr ht.ne))).comp t (hasDerivAt_neg t)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp [abs_of_neg hs]
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| ^ r - |(0 : ℝ)| ^ r)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ t⁻¹ * |t| ^ r := by
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [Real.zero_rpow (by linarith : r ≠ 0), smul_eq_mul]
    rw [tendsto_congr' hev, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ * |s| ^ r‖ = |s| ^ (r - 1) := by
      intro s hs
      rw [norm_mul, norm_inv, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg s) r)]
      have hpos : 0 < |s| := abs_pos.mpr hs
      have heq : r = (r - 1) + 1 := by ring
      conv_lhs => rw [heq, Real.rpow_add hpos, Real.rpow_one]
      field_simp [hpos.ne']
    have hev_norm : (fun s : ℝ ↦ ‖s⁻¹ * |s| ^ r‖) =ᶠ[𝓝[≠] (0 : ℝ)] fun s : ℝ ↦ |s| ^ (r - 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs using hnorm s hs
    rw [tendsto_congr' hev_norm]
    have hcont : Continuous (fun s : ℝ ↦ |s| ^ (r - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (r - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (r - 1))) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by linarith : r - 1 ≠ 0)] using hlim
  · have hmul : r * (|t| ^ (r - 2) * t) = r * t ^ (r - 1) := by
      rw [abs_of_pos ht]
      have hpow : t ^ (r - 1) = t ^ (r - 2) * t := by
        have heq : r - 1 = (r - 2) + 1 := by ring
        rw [heq, Real.rpow_add ht, Real.rpow_one]
      rw [hpow]
    rw [hmul]
    refine (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [abs_of_pos hs]

/-- Global $C^1$ regularity of $t \mapsto |t|^r$ on $\mathbb{R}$ for $r > 2$. -/
private lemma contDiff_abs_rpow {r : ℝ} (hr : 2 < r) : ContDiff ℝ 1 (fun s : ℝ ↦ |s| ^ r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow hr t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ |s| ^ r) = fun t : ℝ ↦ r * (|t| ^ (r - 2) * t) :=
    funext fun t ↦ (hasDerivAt_abs_rpow hr t).deriv
  rw [hderiv]
  exact continuous_const.mul
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id)

/-- Radial gradient formula for $|v(x)|^r$ when $v \in C^1(E)$ and $r > 2$. -/
private lemma inner_gradient_abs_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {v : E → ℝ} (hv : ContDiff ℝ 1 v) {r : ℝ} (hr : 2 < r) (x : E) :
    ⟪x, gradient (fun y ↦ |v y| ^ r) x⟫_ℝ = r * (|v x| ^ (r - 2) * v x) * ⟪x, gradient v x⟫_ℝ := by
  have hvx : DifferentiableAt ℝ v x := (hv.differentiable one_ne_zero) x
  have hcomp : HasFDerivAt (fun y ↦ |v y| ^ r)
      ((r * (|v x| ^ (r - 2) * v x)) • fderiv ℝ v x) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_abs_rpow hr (v x)).comp_hasFDerivAt x hvx.hasFDerivAt
  rw [real_inner_comm, inner_gradient_left, hcomp.fderiv, smul_apply,
    smul_eq_mul, ← inner_gradient_left, real_inner_comm (gradient v x), mul_assoc]

/-- Radial gradient formula for $v(x)^2$ when $v \in C^1(E)$. -/
private lemma inner_gradient_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {v : E → ℝ} (hv : ContDiff ℝ 1 v) (x : E) :
    ⟪x, gradient (fun y ↦ v y ^ 2) x⟫_ℝ = 2 * v x * ⟪x, gradient v x⟫_ℝ := by
  have hvx : DifferentiableAt ℝ v x := (hv.differentiable one_ne_zero) x
  have hcomp : HasFDerivAt (fun y ↦ v y ^ 2) ((2 * v x) • fderiv ℝ v x) x := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (v x)).comp_hasFDerivAt x hvx.hasFDerivAt
  rw [real_inner_comm, inner_gradient_left, hcomp.fderiv, smul_apply,
    smul_eq_mul, ← inner_gradient_left, real_inner_comm (gradient v x), mul_assoc]

/-! ### Pohozaev Vector Field and Divergence via Hessian Symmetry -/

/-- The Pohozaev vector field
$P(x) = \langle x, \nabla u(x) \rangle \nabla u(x) - \frac{1}{2} \|\nabla u(x)\|^2 x$. -/
private def pohozaevField {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ⟪x, gradient u x⟫_ℝ • gradient u x - (1 / 2 * ⟪gradient u x, gradient u x⟫_ℝ) • x

/-- If $u \in C^2(\mathbb{R}^N)$, then $P(u) \in C^1(\mathbb{R}^N; \mathbb{R}^N)$. -/
private lemma contDiff_pohozaevField {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (pohozaevField u) := by
  have hgrad : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
      (hu.fderiv_right (by norm_num))
  exact ((contDiff_id.inner ℝ hgrad).smul hgrad).sub
    ((contDiff_const.mul (hgrad.inner ℝ hgrad)).smul contDiff_id)

/-- Symmetry of the Jacobian of $\nabla u$ at every point for $u \in C^2(\mathbb{R}^N)$. -/
private lemma fderiv_gradient_inner_symm {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (x v w : EuclideanSpace ℝ (Fin N)) :
    ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ = ⟪fderiv ℝ (gradient u) x w, v⟫_ℝ := by
  have hgrad : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
      (hu.fderiv_right (by norm_num))
  have hgx : DifferentiableAt ℝ (gradient u) x := (hgrad.differentiable one_ne_zero) x
  have hterm : ∀ a b : EuclideanSpace ℝ (Fin N),
      ⟪fderiv ℝ (gradient u) x a, b⟫_ℝ = fderiv ℝ (fderiv ℝ u) x a b := by
    intro a b
    have hb : (fun y ↦ ⟪gradient u y, b⟫_ℝ) = fun y ↦ fderiv ℝ u y b :=
      funext fun _ ↦ inner_gradient_left
    have hfd := fderiv_inner_apply ℝ hgx (differentiableAt_const b) (x := x) a
    rw [hb] at hfd
    simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add] at hfd
    have hclm := fderiv_clm_apply
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      (differentiableAt_const b)
    have hclm_a := congrArg (fun L ↦ L a) hclm
    simp only [ContinuousLinearMap.flip_apply, fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add] at hclm_a
    exact hfd.symm.trans hclm_a
  rw [hterm v w, hterm w v]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

/-- Pointwise divergence formula
$\mathrm{div} P(x) = \langle x, \nabla u(x) \rangle \Delta u(x)
  - \frac{N-2}{2} \|\nabla u(x)\|^2$. -/
private lemma trace_fderiv_pohozaevField {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin N)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ (pohozaevField u) x :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
      ⟪x, gradient u x⟫_ℝ * Δ u x - ((N : ℝ) - 2) / 2 * ‖gradient u x‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin N)
  have hgrad : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hgx : DifferentiableAt ℝ (gradient u) x := (hgrad.differentiable one_ne_zero) x
  let A : E →L[ℝ] E := fderiv ℝ (gradient u) x
  let g : E := gradient u x
  have hA_symm : ∀ v w : E, ⟪A v, w⟫_ℝ = ⟪A w, v⟫_ℝ := fderiv_gradient_inner_symm hu x
  have h1 := (differentiableAt_id (x := x)).hasFDerivAt.inner ℝ hgx.hasFDerivAt
  have h2 := h1.smul hgx.hasFDerivAt
  have h3 := (hgx.hasFDerivAt.inner ℝ hgx.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have h4 := h3.smul (differentiableAt_id (x := x)).hasFDerivAt
  have hsub := (h2.sub h4).fderiv
  have hid : fderiv ℝ id x = ContinuousLinearMap.id ℝ E := (hasFDerivAt_id x).fderiv
  have hlin : (fderiv ℝ (pohozaevField u) x : E →ₗ[ℝ] E) =
      ((innerSL ℝ g + (innerSL ℝ x).comp A).smulRight g : E →ₗ[ℝ] E) +
      (⟪x, g⟫_ℝ • A : E →ₗ[ℝ] E) -
      (((innerSL ℝ g).comp A).smulRight x : E →ₗ[ℝ] E) -
      ((1 / 2 * ⟪g, g⟫_ℝ) • LinearMap.id : E →ₗ[ℝ] E) := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : (fderiv ℝ (pohozaevField u) x) v = _ := congrArg (fun L ↦ L v) hsub
    simp only [ContinuousLinearMap.coe_coe, fderivInnerCLM_apply, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.prod_apply, hid, id_eq, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, g, A] at hv ⊢
    rw [ContinuousLinearMap.coe_id', id_eq] at hv
    rw [real_inner_comm (gradient u x) v,
      real_inner_comm (gradient u x) (fderiv ℝ (gradient u) x v)] at hv
    rw [hv]
    module
  have hlap : LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = Δ u x := by
    let b := stdOrthonormalBasis ℝ E
    rw [LinearMap.trace_eq_sum_inner _ b,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : (fun y : E ↦ ⟪gradient u y, b i⟫_ℝ) = fun y : E ↦ fderiv ℝ u y (b i) :=
      funext fun _ ↦ inner_gradient_left
    have hfd := fderiv_inner_apply ℝ hgx (differentiableAt_const (b i)) (x := x) (b i)
    rw [hbi] at hfd
    simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add] at hfd
    dsimp only [ContinuousLinearMap.coe_coe, A]
    rw [real_inner_comm]
    exact hfd.symm
  rw [hlin, map_sub, map_sub, map_add, ContinuousLinearMap.coe_smulRight,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
    map_smul, map_smul, LinearMap.trace_id, finrank_euclideanSpace, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul, hlap]
  simp only [ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, g]
  have hsym : ⟪x, A (gradient u x)⟫_ℝ = ⟪gradient u x, A x⟫_ℝ := by
    rw [real_inner_comm (A (gradient u x)) x, hA_symm (gradient u x) x,
      real_inner_comm (gradient u x) (A x)]
  rw [hsym]
  ring

/-! ### Flat Equatorial Disk Decomposition and Hyperplane Radial Divergence -/

private def sigmaTwoBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 R ∩ sigmaTwo hN

private def ridgeBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 R ∩ {x | x (lastIdx hN) = 0 ∧ x (firstIdx hN) = 0}

/-- The ridge $\{x \in B_R \mid x_N = 0 \wedge x_1 = 0\}$ is $\mathcal{H}^{N-1}$-null. -/
private lemma ridgeBall_measure_zero {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    μHE[N - 1] (ridgeBall hN R) = 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  let ν := inwardUnitNormal hN
  have hν : ‖ν‖ = 1 := norm_inwardUnitNormal hN
  let H := (ℝ ∙ ν)ᗮ
  let emb : H → E := Subtype.val
  have hemb_meas : MeasurableEmbedding emb :=
    H.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hsub_plane : ridgeBall hN R ⊆ {x : E | ⟪x, ν⟫_ℝ = 0} := fun x hx ↦ by
    change ⟪x, ν⟫_ℝ = 0
    dsimp only [ν]
    rw [inner_inwardUnitNormal]
    exact hx.2.1
  have hres : (μHE[N - 1] : Measure E).restrict {x : E | ⟪x, ν⟫_ℝ = 0} =
      (volume : Measure H).map emb := by
    have hfin : Module.finrank ℝ E - 1 = N - 1 := by
      dsimp only [E]
      rw [finrank_euclideanSpace_fin]
    rw [← hfin, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν 0]
    simp [emb]
    rfl
  let f0 : H →ₗ[ℝ] ℝ := (EuclideanSpace.proj (firstIdx hN)).toLinearMap.comp H.subtype
  have hf0_ne : f0.ker ≠ ⊤ := by
    intro htop
    have he1_mem : EuclideanSpace.single (firstIdx hN) (1 : ℝ) ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp only [ν]
      rw [inner_inwardUnitNormal]
      simp [firstIdx_ne_lastIdx hN]
    have hker : (⟨EuclideanSpace.single (firstIdx hN) 1, he1_mem⟩ : H) ∈ f0.ker := by
      rw [htop]
      trivial
    simp [f0] at hker
  have hpre_sub : emb ⁻¹' (ridgeBall hN R) ⊆ (f0.ker : Set H) := fun y hy ↦ by
    change f0 y = 0
    simpa [f0, emb] using hy.2.2
  have hmeas_ridge : MeasurableSet (ridgeBall hN R) :=
    measurableSet_ball.inter
      ((isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous
        continuous_const).measurableSet.inter
        (isClosed_eq (EuclideanSpace.proj (firstIdx hN)).continuous continuous_const).measurableSet)
  refine le_antisymm ?_ zero_le
  calc
    μHE[N - 1] (ridgeBall hN R)
      = ((μHE[N - 1] : Measure E).restrict {x : E | ⟪x, ν⟫_ℝ = 0}) (ridgeBall hN R) := by
          rw [Measure.restrict_apply hmeas_ridge, inter_eq_left.mpr hsub_plane]
    _ = (volume : Measure H) (emb ⁻¹' (ridgeBall hN R)) := by
          rw [hres, hemb_meas.map_apply]
    _ ≤ (volume : Measure H) (f0.ker : Set H) := measure_mono hpre_sub
    _ = 0 := Measure.addHaar_submodule volume f0.ker hf0_ne

/-- Splitting an integral over the flat equatorial disk $B_R \cap \{x_N = 0\}$ into
$\Sigma_1 \cap B_R$ and $\Sigma_2 \cap B_R$. -/
private lemma integral_flatDisk_split {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IntegrableOn f (Metric.ball 0 R ∩ {x | ⟪x, inwardUnitNormal hN⟫_ℝ = 0}) μHE[N - 1]) :
    (∫ x in Metric.ball 0 R ∩ {x | ⟪x, inwardUnitNormal hN⟫_ℝ = 0}, f x ∂μHE[N - 1]) =
      (∫ x in sigmaOneBall hN R, f x ∂μHE[N - 1]) +
      (∫ x in sigmaTwoBall hN R, f x ∂μHE[N - 1]) := by
  let D := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ {x | ⟪x, inwardUnitNormal hN⟫_ℝ = 0}
  have hS2_meas : MeasurableSet (sigmaTwoBall hN R) :=
    measurableSet_ball.inter (measurableSet_sigmaTwo hN)
  have hR_meas : MeasurableSet (ridgeBall hN R) :=
    measurableSet_ball.inter
      ((isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous
        continuous_const).measurableSet.inter
        (isClosed_eq (EuclideanSpace.proj (firstIdx hN)).continuous continuous_const).measurableSet)
  have hunion : D = (sigmaOneBall hN R ∪ sigmaTwoBall hN R) ∪ ridgeBall hN R := by
    ext x
    simp only [D, sigmaOneBall_def, sigmaTwoBall, ridgeBall, mem_sigmaOne_iff, mem_sigmaTwo_iff,
      mem_inter_iff, mem_union, mem_ofPred_eq, inner_inwardUnitNormal]
    constructor
    · rintro ⟨hb, hlast⟩
      rcases lt_trichotomy (x (firstIdx hN)) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hb, hlast, hlt⟩)
      · exact Or.inr ⟨hb, hlast, heq⟩
      · exact Or.inl (Or.inl ⟨hb, hlast, hgt⟩)
    · rintro ((⟨hb, hlast, _⟩ | ⟨hb, hlast, _⟩) | ⟨hb, hlast, _⟩) <;> exact ⟨hb, hlast⟩
  have hdisj12 : Disjoint (sigmaOneBall hN R) (sigmaTwoBall hN R) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [((mem_sigmaOne_iff hN).mp hx1.2).2, ((mem_sigmaTwo_iff hN).mp hx2.2).2]
  have hdisj12R : Disjoint (sigmaOneBall hN R ∪ sigmaTwoBall hN R) (ridgeBall hN R) := by
    rw [Set.disjoint_left]
    rintro x (hx1 | hx2) hxR
    · linarith [((mem_sigmaOne_iff hN).mp hx1.2).2, hxR.2.2]
    · linarith [((mem_sigmaTwo_iff hN).mp hx2.2).2, hxR.2.2]
  have hf_union : IntegrableOn f ((sigmaOneBall hN R ∪ sigmaTwoBall hN R) ∪ ridgeBall hN R)
      μHE[N - 1] := hunion ▸ hf
  change (∫ x in D, f x ∂μHE[N - 1]) = _
  rw [hunion, setIntegral_union hdisj12R hR_meas (hf_union.mono_set subset_union_left)
      (hf_union.mono_set subset_union_right),
    setIntegral_union hdisj12 hS2_meas
      ((hf_union.mono_set subset_union_left).mono_set subset_union_left)
      ((hf_union.mono_set subset_union_left).mono_set subset_union_right),
    setIntegral_measure_zero f (ridgeBall_measure_zero hN R), add_zero]

/-- On $\Sigma_2$, a $C^1$ extension of a function vanishing on $\Sigma_2$ satisfies
$\langle x, \nabla u_{\mathrm{ext}}(x) \rangle = 0$. -/
private lemma dirichlet_inner_self_gradient_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {uExt : EuclideanSpace ℝ (Fin N) → ℝ} (huExt : ContDiff ℝ 1 uExt)
    (hzero : ∀ y ∈ sigmaTwo hN, uExt y = 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sigmaTwo hN) :
    ⟪x, gradient uExt x⟫_ℝ = 0 := by
  have hx' := (mem_sigmaTwo_iff hN).mp hx
  have hcurve : HasDerivAt (fun s : ℝ ↦ uExt (s • x)) (fderiv ℝ uExt x x) 1 := by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hdiff1 : HasFDerivAt uExt (fderiv ℝ uExt x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact (huExt.differentiable one_ne_zero x).hasFDerivAt
    simpa [Function.comp_def] using hdiff1.comp_hasDerivAt 1 hsmul
  have hcurve0 : HasDerivAt (fun s : ℝ ↦ uExt (s • x)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with s hs
    refine hzero (s • x) ((mem_sigmaTwo_iff hN).mpr ⟨?_, ?_⟩)
    · simp [hx'.1]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hs hx'.2
  rw [real_inner_comm, inner_gradient_left]
  exact hcurve.unique hcurve0

/-- Tangential radial divergence identity on $\Sigma_1 \cap B_R$ for $N \ge 2$ and $g \in C^1$. -/
private lemma integral_inner_self_gradient_sigmaOneBall {N : ℕ} (hN : 2 ≤ N)
    {R : ℝ} (hR : 0 < R) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ x in sigmaOneBall hN R, ⟪x, gradient g x⟫_ℝ ∂μHE[N - 1] =
      -((N : ℝ) - 1) * (∫ x in sigmaOneBall hN R, g x ∂μHE[N - 1]) +
      R * (∫ x in sigmaOneSphere hN R, g x ∂μHE[N - 2]) := by
  let E := EuclideanSpace ℝ (Fin N)
  by_cases hN3 : 3 ≤ N
  · let ν := inwardUnitNormal hN
    have hν : ‖ν‖ = 1 := norm_inwardUnitNormal hN
    let H := (ℝ ∙ ν)ᗮ
    have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (hν ▸ one_ne_zero)
    have : Fact (Module.finrank ℝ E = (N - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    have hfinH : Module.finrank ℝ H = N - 1 :=
      Submodule.finrank_orthogonal_span_singleton (n := N - 1) hν0
    have hdimH : 2 ≤ Module.finrank ℝ H := by omega
    have he1_mem : EuclideanSpace.single (firstIdx hN) (1 : ℝ) ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp only [ν]; rw [inner_inwardUnitNormal]; simp [firstIdx_ne_lastIdx hN]
    let νH : H := ⟨EuclideanSpace.single (firstIdx hN) 1, he1_mem⟩
    have hνH : ‖νH‖ = 1 := by simp [νH]
    let gH : H → ℝ := fun y ↦ g (y : E)
    have hgH : ContDiff ℝ 1 gH := hg.comp H.subtypeL.contDiff
    have hdiv := EllipticPDE.integral_inner_self_gradient_halfBall hdimH hνH hR hgH.contDiffOn
    let emb : H → E := Subtype.val
    have hemb_meas : MeasurableEmbedding emb :=
      H.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.measurableEmbedding
    have hemb_range : range emb = {x : E | ⟪x, ν⟫_ℝ = 0} := by
      ext x; simp [emb, H, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hinner_eq : ∀ y : H, ⟪y, νH⟫_ℝ = (y : E) (firstIdx hN) := fun y ↦ by
      change ⟪(y : E), EuclideanSpace.single (firstIdx hN) 1⟫_ℝ = _
      simp [EuclideanSpace.inner_single_right]
    have hlast_eq : ∀ y : H, (y : E) (lastIdx hN) = 0 := fun y ↦ by
      rw [← inner_inwardUnitNormal hN]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    have hball_transport : ∀ φ : E → ℝ,
        (∫ y in Metric.ball (0 : H) R ∩ {y : H | 0 < ⟪y, νH⟫_ℝ}, φ (emb y)) =
          ∫ x in sigmaOneBall hN R, φ x ∂μHE[N - 1] := by
      intro φ
      have hsub : sigmaOneBall hN R ⊆ {x : E | ⟪x, ν⟫_ℝ = 0} := fun x hx ↦ by
        change ⟪x, ν⟫_ℝ = 0; dsimp only [ν]; rw [inner_inwardUnitNormal]
        exact ((mem_sigmaOne_iff hN).mp hx.2).1
      have hpre : emb ⁻¹' (sigmaOneBall hN R) =
          Metric.ball (0 : H) R ∩ {y : H | 0 < ⟪y, νH⟫_ℝ} := by
        ext y
        simp only [emb, sigmaOneBall_def, sigmaOne_def, mem_preimage, mem_inter_iff,
          mem_ball_zero_iff, Submodule.norm_coe, mem_ofPred_eq]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, by rwa [hinner_eq]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, hlast_eq y, by rwa [← hinner_eq]⟩⟩
      have hres : (μHE[N - 1] : Measure E).restrict (sigmaOneBall hN R) =
          ((volume : Measure H).map emb).restrict (sigmaOneBall hN R) := by
        have hfin : Module.finrank ℝ E - 1 = N - 1 := by
          dsimp only [E]; rw [finrank_euclideanSpace_fin]
        rw [← Measure.restrict_restrict_of_subset hsub, ← hfin,
          TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν 0]
        simp [emb]; rfl
      rw [hres, hemb_meas.restrict_map, hpre, hemb_meas.integral_map]
    have hsphere_transport : ∀ φ : E → ℝ,
        (∫ y in Metric.sphere (0 : H) R ∩ {y : H | 0 < ⟪y, νH⟫_ℝ},
          φ (emb y) ∂μHE[Module.finrank ℝ H - 1]) =
        ∫ x in sigmaOneSphere hN R, φ x ∂μHE[N - 2] := by
      intro φ
      have hfin2 : Module.finrank ℝ H - 1 = N - 2 := by omega
      have hsub : sigmaOneSphere hN R ⊆ range emb := by
        rw [hemb_range]; intro x hx; change ⟪x, ν⟫_ℝ = 0
        dsimp only [ν]; rw [inner_inwardUnitNormal]; exact ((mem_sigmaOne_iff hN).mp hx.2).1
      have hpre : emb ⁻¹' (sigmaOneSphere hN R) =
          Metric.sphere (0 : H) R ∩ {y : H | 0 < ⟪y, νH⟫_ℝ} := by
        ext y
        simp only [emb, sigmaOneSphere_def, sigmaOne_def, mem_preimage, mem_inter_iff,
          mem_sphere_zero_iff_norm, Submodule.norm_coe, mem_ofPred_eq]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, by rwa [hinner_eq]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, hlast_eq y, by rwa [← hinner_eq]⟩⟩
      have hmap : (μHE[N - 2] : Measure H).map emb =
          (μHE[N - 2] : Measure E).restrict (range emb) :=
        isometry_subtype_coe.map_euclideanHausdorffMeasure
      have hres : (μHE[N - 2] : Measure E).restrict (sigmaOneSphere hN R) =
          ((μHE[N - 2] : Measure H).map emb).restrict (sigmaOneSphere hN R) := by
        rw [hmap, Measure.restrict_restrict_of_subset hsub]
      rw [hfin2] at hdiv ⊢
      rw [hres, hemb_meas.restrict_map, hpre, hemb_meas.integral_map]
    have hgrad_eq : ∀ y : H, ⟪y, gradient gH y⟫_ℝ = ⟪emb y, gradient g (emb y)⟫_ℝ := fun y ↦ by
      have hchain : HasFDerivAt gH ((fderiv ℝ g (emb y)).comp H.subtypeL) y :=
        ((hg.differentiable one_ne_zero) (emb y)).hasFDerivAt.comp y H.subtypeL.hasFDerivAt
      rw [real_inner_comm, inner_gradient_left, hchain.fderiv, ContinuousLinearMap.comp_apply,
        ← inner_gradient_left, real_inner_comm (gradient g (emb y))]
      rfl
    have hmeasH : MeasurableSet (Metric.ball (0 : H) R ∩ {y : H | 0 < ⟪y, νH⟫_ℝ}) :=
      measurableSet_ball.inter
        (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
    rw [setIntegral_congr_fun hmeasH (fun y _ ↦ hgrad_eq y),
      hball_transport (fun x ↦ ⟪x, gradient g x⟫_ℝ), hball_transport g, hsphere_transport g,
      hfinH, Nat.cast_sub (by omega), Nat.cast_one] at hdiv
    exact hdiv
  · have hN2eq : N = 2 := by omega
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (firstIdx hN) 1
    have he₀ : ‖e₀‖ = 1 := by dsimp [e₀]; simp
    have he₀_first : e₀ (firstIdx hN) = 1 := by simp [e₀, EuclideanSpace.single]
    have he₀_last : e₀ (lastIdx hN) = 0 := by
      simp [e₀, EuclideanSpace.single, (firstIdx_ne_lastIdx hN).symm]
    let γ : ℝ → E := fun t ↦ t • e₀
    have hγ_iso : Isometry γ := Isometry.of_dist_eq fun t s ↦ by
      simp [γ, dist_eq_norm, ← sub_smul, norm_smul, he₀]
    have hγ_emb : MeasurableEmbedding γ := hγ_iso.isClosedEmbedding.measurableEmbedding
    have hx_eq : ∀ x : E, x (lastIdx hN) = 0 → x = γ (x (firstIdx hN)) := fun x hx ↦ by
      ext i
      have hi : i = firstIdx hN ∨ i = lastIdx hN := by
        have h0 : (firstIdx hN : ℕ) = 0 := rfl
        have h1 : (lastIdx hN : ℕ) = N - 1 := rfl
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
        · exact Or.inl (Fin.ext (hi0.trans h0.symm))
        · exact Or.inr (Fin.ext (by omega))
      rcases hi with rfl | rfl
      · simp [γ, he₀_first]
      · simp [γ, hx, he₀_last]
    have hsub_ball : sigmaOneBall hN R ⊆ range γ := fun x hx ↦
      ⟨x (firstIdx hN), (hx_eq x ((mem_sigmaOne_iff hN).mp hx.2).1).symm⟩
    have hpre_ball : γ ⁻¹' (sigmaOneBall hN R) = Set.Ioo 0 R := by
      ext t
      have ht_first : (γ t) (firstIdx hN) = t := by simp [γ, he₀_first]
      have ht_last : (γ t) (lastIdx hN) = 0 := by simp [γ, he₀_last]
      have hnorm : ‖γ t‖ = |t| := by simp [γ, norm_smul, he₀]
      simp only [sigmaOneBall_def, sigmaOne_def, mem_preimage, mem_inter_iff,
        mem_ball_zero_iff, mem_Ioo]
      rw [hnorm, mem_ofPred_eq, ht_last, ht_first]
      exact ⟨fun ⟨ht, _, h0⟩ ↦ ⟨h0, (abs_lt.mp ht).2⟩,
        fun ⟨h0, ht⟩ ↦ ⟨abs_lt.mpr ⟨by linarith, ht⟩, rfl, h0⟩⟩
    have hball_tr : ∀ φ : E → ℝ,
        (∫ x in sigmaOneBall hN R, φ x ∂μHE[N - 1]) = ∫ t in Set.Ioo 0 R, φ (γ t) := by
      intro φ
      have hres : (μHE[N - 1] : Measure E).restrict (sigmaOneBall hN R) =
          ((volume : Measure ℝ).map γ).restrict (sigmaOneBall hN R) := by
        have hvol : (volume : Measure ℝ) = μHE[1] :=
          (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)).symm.trans
            (by simp [Module.finrank_self])
        rw [show N - 1 = 1 by omega, hvol, hγ_iso.map_euclideanHausdorffMeasure,
          Measure.restrict_restrict_of_subset hsub_ball]
      rw [hres, hγ_emb.restrict_map, hpre_ball, hγ_emb.integral_map]
    have hsph_eq : sigmaOneSphere hN R = {γ R} := by
      ext x; constructor
      · intro hx
        have h0 := ((mem_sigmaOne_iff hN).mp hx.2).1
        have h1 := ((mem_sigmaOne_iff hN).mp hx.2).2
        have hn : ‖x‖ = R := by simpa [dist_zero_right] using hx.1
        rw [hx_eq x h0] at hn ⊢
        have hnorm : ‖γ (x (firstIdx hN))‖ = x (firstIdx hN) := by
          simp [γ, norm_smul, he₀, abs_of_pos h1]
        rw [hnorm] at hn; simp [hn]
      · intro hx; rw [mem_singleton_iff.mp hx]
        refine ⟨?_, ?_⟩
        · simp [γ, norm_smul, he₀, abs_of_pos hR]
        · simp [γ, mem_sigmaOne_iff, he₀_first, he₀_last, hR]
    let f : ℝ → ℝ := fun t ↦ g (γ t)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (⟪e₀, gradient g (γ t)⟫_ℝ) t := fun t ↦ by
      have hd := ((hg.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const e₀)
      simpa [f, γ, Function.comp_def, inner_gradient_left, real_inner_comm] using hd
    have hgrad_cont : Continuous (gradient g) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ hf_deriv t)
      (continuous_one.intervalIntegrable 0 R)
      ((continuous_const.inner (hgrad_cont.comp hγ_iso.continuous)).intervalIntegrable 0 R)
    have hcongr_lhs : (∫ x in sigmaOneBall hN R, ⟪x, gradient g x⟫_ℝ ∂μHE[N - 1]) =
        ∫ t in (0 : ℝ)..R, t * ⟪e₀, gradient g (γ t)⟫_ℝ := by
      rw [hball_tr (fun x ↦ ⟪x, gradient g x⟫_ℝ), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le]
      simp [γ]
    have hcongr_rhs : (∫ x in sigmaOneBall hN R, g x ∂μHE[N - 1]) = ∫ t in (0 : ℝ)..R, f t := by
      rw [hball_tr g, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
    have hsph_val : (∫ x in sigmaOneSphere hN R, g x ∂μHE[N - 2]) = f R := by
      rw [hsph_eq, show N - 2 = 0 by omega, Measure.euclideanHausdorffMeasure_zero,
        Measure.restrict_singleton, integral_smul_measure, integral_dirac,
        Measure.hausdorffMeasure_zero_singleton, ENNReal.toReal_one, one_smul]
    simp only [id_eq, one_mul, zero_mul, sub_zero] at hibp
    have hN2R : (N : ℝ) = 2 := by exact_mod_cast hN2eq
    rw [hcongr_lhs, hcongr_rhs, hsph_val, hN2R, hibp]; ring

/-! ### Half-Ball Pohozaev and Energy Identities -/

/-- **Lemma 4.1 (Eq. (4.1)): Half-ball Pohozaev identity.**
For $N \ge 2$, $p, q > 1$, $R > 0$, and any classical $C^2(\overline{\mathbb{R}^N_+})$ solution
$u$ of either the mixed Neumann problem or the mixed Dirichlet–Neumann problem,
$$\begin{aligned}
\frac{N - 2}{2} &\int_{B_R^+} |\nabla u|^2 + \frac{N}{2}\lambda \int_{B_R^+} u^2
  - \frac{N}{p + 1} \int_{B_R^+} |u|^{p+1}
  - \frac{N - 1}{q + 1} \int_{B_R \cap \Sigma_1} |u|^{q+1} \\
&= \frac{R}{2} \int_{\partial^+ B_R^+} |\nabla u|^2
  - R \int_{\partial^+ B_R^+} \left\langle \nabla u, \frac{x}{R} \right\rangle^2
  + \frac{R}{2}\lambda \int_{\partial^+ B_R^+} u^2
  - \frac{R}{p + 1} \int_{\partial^+ B_R^+} |u|^{p+1}
  - \frac{R}{q + 1} \int_{\partial B_R \cap \Sigma_1} |u|^{q+1}.
\end{aligned}$$ -/
private lemma euc_finrank_props {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) ∧
    Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1 = N - 1 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  exact ⟨by omega, by omega⟩

public theorem pohozaev_halfBall_identity {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u) :
    ((N : ℝ) - 2) / 2 * (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
      (N : ℝ) / 2 * lam * (∫ x in halfBall hN R, u x ^ 2) -
      (N : ℝ) / (p + 1) * (∫ x in halfBall hN R, |u x| ^ (p + 1)) -
      ((N : ℝ) - 1) / (q + 1) *
        (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) =
    R / 2 * (∫ x in halfSphere hN R, ‖gradient u x‖ ^ 2 ∂μHE[N - 1]) -
      R * (∫ x in halfSphere hN R, ⟪gradient u x, R⁻¹ • x⟫_ℝ ^ 2 ∂μHE[N - 1]) +
      R / 2 * lam * (∫ x in halfSphere hN R, u x ^ 2 ∂μHE[N - 1]) -
      R / (p + 1) * (∫ x in halfSphere hN R, |u x| ^ (p + 1) ∂μHE[N - 1]) -
      R / (q + 1) * (∫ x in sigmaOneSphere hN R, |u x| ^ (q + 1) ∂μHE[N - 2]) := by
  let hN2 := hN
  let E := EuclideanSpace ℝ (Fin N)
  let ν := inwardUnitNormal hN2
  have hν : ‖ν‖ = 1 := norm_inwardUnitNormal hN2
  obtain ⟨hdim, hfin1⟩ := euc_finrank_props hN
  have hfin : (Module.finrank ℝ E : ℝ) = N := by
    have : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
    exact_mod_cast this
  obtain ⟨uExt, huExt, huExt_eq, hgrad_eq, hΔ_eq, hgrad_cont, hΔ_cont⟩ :=
    exists_contDiff_two_extension hN2 hu.contDiffOn
  have hdivP := EllipticPDE.integral_trace_fderiv_halfBall hdim hν hR
    (contDiff_pohozaevField huExt).contDiffOn
  rw [← halfBall_eq_setOf_inner_pos hN2 R, ← halfSphere_eq_setOf_inner_pos hN2 R, hfin1] at hdivP
  have hdivP_lhs :
      (∫ x in halfBall hN2 R,
        LinearMap.trace ℝ E (fderiv ℝ (pohozaevField uExt) x : E →ₗ[ℝ] E)) =
      (∫ x in halfBall hN2 R, ⟪x, gradient u x⟫_ℝ * Δ u x) -
      ((N : ℝ) - 2) / 2 * (∫ x in halfBall hN2 R, ‖gradient u x‖ ^ 2) := by
    have hcongr : (∫ x in halfBall hN2 R,
          LinearMap.trace ℝ E (fderiv ℝ (pohozaevField uExt) x : E →ₗ[ℝ] E)) =
        ∫ x in halfBall hN2 R,
          (⟪x, gradient u x⟫_ℝ * Δ u x - ((N : ℝ) - 2) / 2 * ‖gradient u x‖ ^ 2) := by
      refine setIntegral_congr_fun (measurableSet_halfBall hN2 R) fun x hx ↦ ?_
      rw [trace_fderiv_pohozaevField huExt, hgrad_eq hx.2, hΔ_eq hx.2]
    have hint1 : IntegrableOn (fun x : E ↦ ⟪x, gradient u x⟫_ℝ * Δ u x) (halfBall hN2 R) :=
      integrableOn_halfBall_of_cont hN2 R ((continuous_id.inner hgrad_cont).mul hΔ_cont)
        fun x hx ↦ by
          dsimp only [Pi.mul_apply, id_eq]
          rw [hgrad_eq hx.2, hΔ_eq hx.2]
    have hint2 : IntegrableOn (fun x : E ↦ ((N : ℝ) - 2) / 2 * ‖gradient u x‖ ^ 2)
        (halfBall hN2 R) :=
      integrableOn_halfBall_of_cont hN2 R
        ((continuous_const (y := ((N : ℝ) - 2) / 2)).mul (hgrad_cont.norm.pow 2))
        fun x hx ↦ by
          dsimp only [Pi.mul_apply, Pi.pow_apply]
          rw [hgrad_eq hx.2]
    rw [hcongr, integral_sub hint1 hint2, integral_const_mul]
  have hdivP_sph :
      (∫ x in halfSphere hN2 R, ⟪pohozaevField uExt x, R⁻¹ • x⟫_ℝ ∂μHE[N - 1]) =
      R * (∫ x in halfSphere hN2 R, ⟪gradient u x, R⁻¹ • x⟫_ℝ ^ 2 ∂μHE[N - 1]) -
      R / 2 * (∫ x in halfSphere hN2 R, ‖gradient u x‖ ^ 2 ∂μHE[N - 1]) := by
    have hcongr : (∫ x in halfSphere hN2 R, ⟪pohozaevField uExt x, R⁻¹ • x⟫_ℝ ∂μHE[N - 1]) =
        ∫ x in halfSphere hN2 R,
          (R * ⟪gradient u x, R⁻¹ • x⟫_ℝ ^ 2 - R / 2 * ‖gradient u x‖ ^ 2) ∂μHE[N - 1] := by
      refine setIntegral_congr_fun (measurableSet_halfSphere hN2 R) fun x hx ↦ ?_
      have hnx : ‖x‖ = R := by simpa [dist_zero_right] using hx.1
      have hR0 : R ≠ 0 := hR.ne'
      have hswap : ⟪gradient u x, x⟫_ℝ = R * ⟪gradient u x, R⁻¹ • x⟫_ℝ := by
        rw [real_inner_smul_right]
        field_simp [hR0]
      rw [pohozaevField, inner_sub_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq x,
        real_inner_self_eq_norm_sq (gradient uExt x), hnx, hgrad_eq hx.2,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm (gradient u x) x, hswap]
      field_simp [hR0]
    have hint_s1 : IntegrableOn (fun x : E ↦ R * ⟪gradient u x, R⁻¹ • x⟫_ℝ ^ 2)
        (halfSphere hN2 R) μHE[N - 1] :=
      integrableOn_halfSphere_of_cont hN2 hR
        ((continuous_const (y := R)).mul ((hgrad_cont.inner (continuous_id.const_smul R⁻¹)).pow 2))
        fun x hx ↦ by
          dsimp only [Pi.mul_apply, Pi.pow_apply]
          rw [hgrad_eq hx.2]
          rfl
    have hint_s2 : IntegrableOn (fun x : E ↦ R / 2 * ‖gradient u x‖ ^ 2)
        (halfSphere hN2 R) μHE[N - 1] :=
      integrableOn_halfSphere_of_cont hN2 hR
        ((continuous_const (y := R / 2)).mul (hgrad_cont.norm.pow 2))
        fun x hx ↦ by
          dsimp only [Pi.mul_apply, Pi.pow_apply]
          rw [hgrad_eq hx.2]
    rw [hcongr, integral_sub hint_s1 hint_s2, integral_const_mul, integral_const_mul]
  have hudiff := uniqueDiffOn_closedHalfSpace_set hN2
  have hout_eq : ∀ {x : E}, ⟪x, ν⟫_ℝ = 0 →
      outwardNormalDeriv hN2 u x = -⟪gradient uExt x, ν⟫_ℝ := by
    intro x hx0
    have hx_mem : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr hx0.ge
    have hset : closedUpperHalfSpace hN2 = {y : E | 0 ≤ ⟪y, ν⟫_ℝ} :=
      closedUpperHalfSpace_eq_setOf_inner_nonneg hN2
    have hfd : fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x = fderiv ℝ uExt x := by
      have hcongr : fderivWithin ℝ uExt {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x =
          fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x :=
        fderivWithin_congr (fun y hy ↦ huExt_eq (hset ▸ hy)) (huExt_eq (hset ▸ hx_mem))
      rw [← hcongr,
        ((huExt.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hudiff x hx_mem)]
    simp only [outwardNormalDeriv_def, outwardUnitNormal_def, hset, hfd, map_neg,
      ← inner_gradient_left]
    rfl
  have hflat_int : IntegrableOn (fun x : E ↦ ⟪pohozaevField uExt x, ν⟫_ℝ)
      (Metric.ball 0 R ∩ {x : E | ⟪x, ν⟫_ℝ = 0}) μHE[N - 1] :=
    integrableOn_flatDisk_of_cont hN2 R
      ((contDiff_pohozaevField huExt).continuous.inner continuous_const)
  have hdivP_flat :
      (∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        ⟪pohozaevField uExt x, ν⟫_ℝ ∂μHE[N - 1]) =
      ((N : ℝ) - 1) / (q + 1) *
        (∫ x in sigmaOneBall hN2 R, |u x| ^ (q + 1) ∂μHE[N - 1]) -
      R / (q + 1) * (∫ x in sigmaOneSphere hN2 R, |u x| ^ (q + 1) ∂μHE[N - 2]) := by
    rw [integral_flatDisk_split hN2 R hflat_int]
    have hS2_zero : (∫ x in sigmaTwoBall hN2 R, ⟪pohozaevField uExt x, ν⟫_ℝ ∂μHE[N - 1]) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx0 : ⟪x, ν⟫_ℝ = 0 := by
        dsimp only [ν]
        rw [inner_inwardUnitNormal]
        exact ((mem_sigmaTwo_iff hN2).mp hx.2).1
      have hP : ⟪pohozaevField uExt x, ν⟫_ℝ =
          -⟪x, gradient uExt x⟫_ℝ * outwardNormalDeriv hN2 u x := by
        rw [pohozaevField, inner_sub_left, inner_smul_left, inner_smul_left, hx0, hout_eq hx0]
        simp
      rw [hP]
      rcases hu with hneu | hdir
      · simp [hneu.2.2.2 x hx.2]
      · have hzero : ∀ y ∈ sigmaTwo hN2, uExt y = 0 := fun y hy ↦ by
          rw [huExt_eq (sigmaTwo_subset_closedUpperHalfSpace hN2 hy), hdir.2.2.2 y hy]
        simp [dirichlet_inner_self_gradient_eq_zero hN2 (huExt.of_le (by norm_num)) hzero hx.2]
    have hS1_eq : (∫ x in sigmaOneBall hN2 R, ⟪pohozaevField uExt x, ν⟫_ℝ ∂μHE[N - 1]) =
        -(1 / (q + 1)) * (∫ x in sigmaOneBall hN2 R,
          ⟪x, gradient (fun y ↦ |uExt y| ^ (q + 1)) x⟫_ℝ ∂μHE[N - 1]) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_sigmaOneBall hN2 R) fun x hx ↦ ?_
      have hx0 : ⟪x, ν⟫_ℝ = 0 := by
        dsimp only [ν]
        rw [inner_inwardUnitNormal]
        exact ((mem_sigmaOne_iff hN2).mp hx.2).1
      have hP : ⟪pohozaevField uExt x, ν⟫_ℝ =
          -⟪x, gradient uExt x⟫_ℝ * outwardNormalDeriv hN2 u x := by
        rw [pohozaevField, inner_sub_left, inner_smul_left, inner_smul_left, hx0, hout_eq hx0]
        simp
      rw [hP, hu.sigmaOne_eq hx.2, ← huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN2 hx.2),
        inner_gradient_abs_rpow (huExt.of_le (by norm_num)) (by linarith : 2 < q + 1) x]
      have hq1 : q + 1 ≠ 0 := by linarith
      have hexp : q + 1 - 2 = q - 1 := by ring
      rw [hexp]
      field_simp [hq1]
    have hgq : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ |uExt y| ^ (q + 1)) :=
      (contDiff_abs_rpow (by linarith : 2 < q + 1)).comp (huExt.of_le (by norm_num))
    have hrad := integral_inner_self_gradient_sigmaOneBall hN hR hgq
    rw [hS1_eq, hS2_zero, add_zero, hrad]
    have hS1_ball_congr :
        (∫ x in sigmaOneBall hN2 R, |uExt x| ^ (q + 1) ∂μHE[N - 1]) =
        ∫ x in sigmaOneBall hN2 R, |u x| ^ (q + 1) ∂μHE[N - 1] :=
      setIntegral_congr_fun (measurableSet_sigmaOneBall hN2 R)
        fun x hx ↦ by rw [huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN2 hx.2)]
    have hS1_sph_congr :
        (∫ x in sigmaOneSphere hN2 R, |uExt x| ^ (q + 1) ∂μHE[N - 2]) =
        ∫ x in sigmaOneSphere hN2 R, |u x| ^ (q + 1) ∂μHE[N - 2] :=
      setIntegral_congr_fun (measurableSet_sigmaOneSphere hN2 R)
        fun x hx ↦ by rw [huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN2 hx.2)]
    rw [hS1_ball_congr, hS1_sph_congr]
    ring
  rw [hdivP_lhs, hdivP_sph, hdivP_flat] at hdivP
  have hrad_u2 := EllipticPDE.integral_inner_self_gradient_halfBall hdim hν hR
    (huExt.pow 2 |>.of_le (by norm_num)).contDiffOn
  have hup_cd : ContDiff ℝ 1 (fun y : E ↦ |uExt y| ^ (p + 1)) :=
    (contDiff_abs_rpow (by linarith : 2 < p + 1)).comp (huExt.of_le (by norm_num))
  have hrad_up := EllipticPDE.integral_inner_self_gradient_halfBall hdim hν hR hup_cd.contDiffOn
  rw [← halfBall_eq_setOf_inner_pos hN2 R, ← halfSphere_eq_setOf_inner_pos hN2 R,
    hfin, hfin1] at hrad_u2 hrad_up
  have hrad_u2_lhs :
      (∫ x in halfBall hN2 R, ⟪x, gradient (fun y ↦ uExt y ^ 2) x⟫_ℝ) =
      2 * (∫ x in halfBall hN2 R, u x * ⟪x, gradient u x⟫_ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_halfBall hN2 R) fun x hx ↦ ?_
    rw [inner_gradient_sq (huExt.of_le (by norm_num)) x,
      huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2), hgrad_eq hx.2]
    ring
  have hrad_up_lhs :
      (∫ x in halfBall hN2 R, ⟪x, gradient (fun y ↦ |uExt y| ^ (p + 1)) x⟫_ℝ) =
      (p + 1) * (∫ x in halfBall hN2 R, |u x| ^ (p - 1) * u x * ⟪x, gradient u x⟫_ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_halfBall hN2 R) fun x hx ↦ ?_
    rw [inner_gradient_abs_rpow (huExt.of_le (by norm_num)) (by linarith : 2 < p + 1) x,
      huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2), hgrad_eq hx.2]
    have hexp : p + 1 - 2 = p - 1 := by ring
    rw [hexp]
    ring
  have hcongr_b : ∀ φ : ℝ → ℝ, (∫ x in halfBall hN2 R, φ (uExt x)) =
      ∫ x in halfBall hN2 R, φ (u x) := fun φ ↦
    setIntegral_congr_fun (measurableSet_halfBall hN2 R) fun _ hx ↦ by
      rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2)]
  have hcongr_s : ∀ φ : ℝ → ℝ, (∫ x in halfSphere hN2 R, φ (uExt x) ∂μHE[N - 1]) =
      ∫ x in halfSphere hN2 R, φ (u x) ∂μHE[N - 1] := fun φ ↦
    setIntegral_congr_fun (measurableSet_halfSphere hN2 R) fun _ hx ↦ by
      rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2)]
  rw [hrad_u2_lhs, hcongr_b (fun t ↦ t ^ 2), hcongr_s (fun t ↦ t ^ 2)] at hrad_u2
  rw [hrad_up_lhs, hcongr_b (fun t ↦ |t| ^ (p + 1)), hcongr_s (fun t ↦ |t| ^ (p + 1))] at hrad_up
  have hpde_int :
      -(∫ x in halfBall hN2 R, ⟪x, gradient u x⟫_ℝ * Δ u x) +
        lam * (∫ x in halfBall hN2 R, u x * ⟪x, gradient u x⟫_ℝ) =
      ∫ x in halfBall hN2 R, |u x| ^ (p - 1) * u x * ⟪x, gradient u x⟫_ℝ := by
    have hi_lap : IntegrableOn (fun x : E ↦ ⟪x, gradient u x⟫_ℝ * Δ u x) (halfBall hN2 R) :=
      integrableOn_halfBall_of_cont hN2 R ((continuous_id.inner hgrad_cont).mul hΔ_cont)
        fun x hx ↦ by
          dsimp only [Pi.mul_apply, id_eq]
          rw [hgrad_eq hx.2, hΔ_eq hx.2]
    have hi_u : IntegrableOn (fun x : E ↦ u x * ⟪x, gradient u x⟫_ℝ) (halfBall hN2 R) :=
      integrableOn_halfBall_of_cont hN2 R
        (huExt.continuous.mul (continuous_id.inner hgrad_cont))
        fun x hx ↦ by
          dsimp only [Pi.mul_apply, id_eq]
          rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2), hgrad_eq hx.2]
    have hi_lap_neg : IntegrableOn (fun x : E ↦ -(⟪x, gradient u x⟫_ℝ * Δ u x)) (halfBall hN2 R) :=
      hi_lap.neg
    have hi_u_mul : IntegrableOn (fun x : E ↦ lam * (u x * ⟪x, gradient u x⟫_ℝ)) (halfBall hN2 R) :=
      hi_u.const_mul lam
    rw [← integral_const_mul, ← integral_neg, ← integral_add hi_lap_neg hi_u_mul]
    refine setIntegral_congr_fun (measurableSet_halfBall hN2 R) fun x hx ↦ ?_
    calc
      -(⟪x, gradient u x⟫_ℝ * Δ u x) + lam * (u x * ⟪x, gradient u x⟫_ℝ)
        = (-Δ u x + lam * u x) * ⟪x, gradient u x⟫_ℝ := by ring
      _ = |u x| ^ (p - 1) * u x * ⟪x, gradient u x⟫_ℝ := by rw [hu.pde_eq hx.2]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hup_solve :
      (∫ x in halfBall hN2 R, |u x| ^ (p - 1) * u x * ⟪x, gradient u x⟫_ℝ) =
      -(N : ℝ) / (p + 1) * (∫ x in halfBall hN2 R, |u x| ^ (p + 1)) +
        R / (p + 1) * (∫ x in halfSphere hN2 R, |u x| ^ (p + 1) ∂μHE[N - 1]) := by
    have hmul :
        (-(N : ℝ) / (p + 1) * (∫ x in halfBall hN2 R, |u x| ^ (p + 1)) +
          R / (p + 1) * (∫ x in halfSphere hN2 R, |u x| ^ (p + 1) ∂μHE[N - 1])) * (p + 1) =
        -(N : ℝ) * (∫ x in halfBall hN2 R, |u x| ^ (p + 1)) +
          R * (∫ x in halfSphere hN2 R, |u x| ^ (p + 1) ∂μHE[N - 1]) := by
      field_simp [hp1]
    apply mul_right_cancel₀ hp1
    rw [hmul, mul_comm _ (p + 1), hrad_up]
  have hu2_solve :
      lam * (∫ x in halfBall hN2 R, u x * ⟪x, gradient u x⟫_ℝ) =
      -(N : ℝ) / 2 * lam * (∫ x in halfBall hN2 R, u x ^ 2) +
        R / 2 * lam * (∫ x in halfSphere hN2 R, u x ^ 2 ∂μHE[N - 1]) := by
    calc
      lam * (∫ x in halfBall hN2 R, u x * ⟪x, gradient u x⟫_ℝ)
        = (lam / 2) * (2 * (∫ x in halfBall hN2 R, u x * ⟪x, gradient u x⟫_ℝ)) := by ring
      _ = (lam / 2) * (-(N : ℝ) * (∫ x in halfBall hN2 R, u x ^ 2) +
            R * (∫ x in halfSphere hN2 R, u x ^ 2 ∂μHE[N - 1])) := by rw [hrad_u2]
      _ = -(N : ℝ) / 2 * lam * (∫ x in halfBall hN2 R, u x ^ 2) +
            R / 2 * lam * (∫ x in halfSphere hN2 R, u x ^ 2 ∂μHE[N - 1]) := by ring
  linear_combination -hdivP - hpde_int - hup_solve + hu2_solve

/-- **Half-ball energy identity.** Testing $-\Delta u + \lambda u = |u|^{p-1} u$ against $u$ on
$B_R^+$ gives
$$\int_{B_R^+} |\nabla u|^2 + \lambda \int_{B_R^+} u^2 - \int_{B_R^+} |u|^{p+1}
  - \int_{B_R \cap \Sigma_1} |u|^{q+1}
  = \int_{\partial^+ B_R^+} u \left\langle \nabla u, \frac{x}{R} \right\rangle.$$ -/
public theorem energy_halfBall_identity {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u) :
    (∫ x in halfBall hN R, ‖gradient u x‖ ^ 2) +
      lam * (∫ x in halfBall hN R, u x ^ 2) -
      (∫ x in halfBall hN R, |u x| ^ (p + 1)) -
      (∫ x in sigmaOneBall hN R, |u x| ^ (q + 1) ∂μHE[N - 1]) =
    ∫ x in halfSphere hN R, u x * ⟪gradient u x, R⁻¹ • x⟫_ℝ ∂μHE[N - 1] := by
  obtain ⟨hdim, hfin1⟩ := euc_finrank_props hN
  let hN2 := hN
  let E := EuclideanSpace ℝ (Fin N)
  let ν := inwardUnitNormal hN2
  have hu_cd : ContDiffOn ℝ 2 u {x : E | 0 ≤ ⟪x, ν⟫_ℝ} := by
    rw [← closedUpperHalfSpace_eq_setOf_inner_nonneg hN2]; exact hu.contDiffOn
  obtain ⟨uExt, huExt, huExt_eq, hgrad_eq, _, hgrad_cont, _⟩ :=
    exists_contDiff_two_extension hN2 hu.contDiffOn
  have hgreen := EllipticPDE.integral_mul_laplacian_halfBall hdim (norm_inwardUnitNormal hN2) hR
    hu_cd (hu_cd.of_le (by norm_num))
  rw [← halfBall_eq_setOf_inner_pos hN2 R, ← halfSphere_eq_setOf_inner_pos hN2 R, hfin1] at hgreen
  have hflat_int : IntegrableOn
      (fun x : E ↦ u x * fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x ν)
      (Metric.ball 0 R ∩ {x : E | ⟪x, ν⟫_ℝ = 0}) μHE[N - 1] := by
    have hudiff := uniqueDiffOn_closedHalfSpace_set hN2
    have hset : closedUpperHalfSpace hN2 = {y : E | 0 ≤ ⟪y, ν⟫_ℝ} :=
      closedUpperHalfSpace_eq_setOf_inner_nonneg hN2
    have hmeas' : MeasurableSet (Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0}) :=
      measurableSet_ball.inter
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    refine (integrableOn_flatDisk_of_cont hN2 R
      (huExt.continuous.mul (hgrad_cont.inner (continuous_const (y := ν))))).congr_fun
      (fun x hx ↦ ?_) hmeas'
    have hx0 : ⟪x, ν⟫_ℝ = 0 := mem_ofPred_eq.mp hx.2
    have hx_mem : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr hx0.ge
    have hfd : fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x = fderiv ℝ uExt x := by
      have hcongr : fderivWithin ℝ uExt {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x =
          fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x :=
        fderivWithin_congr (fun y hy ↦ huExt_eq (hset ▸ hy)) (huExt_eq (hset ▸ hx_mem))
      rw [← hcongr,
        ((huExt.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hudiff x hx_mem)]
    simp [huExt_eq (hset ▸ hx_mem), hfd, inner_gradient_left]
  have hflat_split :
      (∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        u x * fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x ν ∂μHE[N - 1]) =
      -(∫ x in sigmaOneBall hN2 R, |u x| ^ (q + 1) ∂μHE[N - 1]) := by
    rw [integral_flatDisk_split hN2 R hflat_int]
    have hset : closedUpperHalfSpace hN2 = {y : E | 0 ≤ ⟪y, ν⟫_ℝ} :=
      closedUpperHalfSpace_eq_setOf_inner_nonneg hN2
    have hS2_zero : (∫ x in sigmaTwoBall hN2 R,
        u x * fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x ν ∂μHE[N - 1]) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rcases hu with hneu | hdir
      · have hneu' : fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x (-ν) = 0 := by
          simpa [outwardNormalDeriv_def, outwardUnitNormal_def, hset] using hneu.2.2.2 x hx.2
        rw [map_neg, neg_eq_zero] at hneu'; simp [hneu']
      · simp [hdir.2.2.2 x hx.2]
    have hS1_eq : (∫ x in sigmaOneBall hN2 R,
        u x * fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x ν ∂μHE[N - 1]) =
        -(∫ x in sigmaOneBall hN2 R, |u x| ^ (q + 1) ∂μHE[N - 1]) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun (measurableSet_sigmaOneBall hN2 R) fun x hx ↦ ?_
      have hsig : fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x (-ν) = |u x| ^ (q - 1) * u x := by
        simpa [outwardNormalDeriv_def, outwardUnitNormal_def, hset] using hu.sigmaOne_eq hx.2
      rw [map_neg] at hsig
      have hval : fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x ν = -(|u x| ^ (q - 1) * u x) := by
        linarith
      rw [hval]
      have hpow : |u x| ^ (q - 1) * (u x * u x) = |u x| ^ (q + 1) := by
        rw [← sq, ← sq_abs, ← Real.rpow_natCast |u x| 2, ← Real.rpow_add_of_nonneg (abs_nonneg _)
          (by linarith : 0 ≤ q - 1) (by norm_num)]
        ring_nf
      calc u x * -(|u x| ^ (q - 1) * u x) = -(|u x| ^ (q - 1) * (u x * u x)) := by ring
        _ = -(|u x| ^ (q + 1)) := by rw [hpow]
    rw [hS1_eq, hS2_zero, add_zero]
  have hint_g2 : IntegrableOn (fun x : E ↦ ‖gradient u x‖ ^ 2) (halfBall hN2 R) :=
    integrableOn_halfBall_of_cont hN2 R (hgrad_cont.norm.pow 2)
      fun x hx ↦ by dsimp only [Pi.pow_apply]; rw [hgrad_eq hx.2]
  have hint_u2 : IntegrableOn (fun x : E ↦ u x ^ 2) (halfBall hN2 R) :=
    integrableOn_halfBall_of_cont hN2 R (huExt.continuous.pow 2) fun x hx ↦ by
      dsimp only [Pi.pow_apply]; rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2)]
  have hint_up : IntegrableOn (fun x : E ↦ |u x| ^ (p + 1)) (halfBall hN2 R) :=
    integrableOn_halfBall_of_cont hN2 R
      ((contDiff_abs_rpow (by linarith : 2 < p + 1)).continuous.comp huExt.continuous)
      fun x hx ↦ by
        dsimp only [Function.comp_apply]
        rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2)]
  have hint_sum : IntegrableOn (fun x : E ↦ ‖gradient u x‖ ^ 2 + lam * u x ^ 2) (halfBall hN2 R) :=
    hint_g2.add (hint_u2.const_mul lam)
  have hpde_ball :
      (∫ x in halfBall hN2 R, (u x * Δ u x + ⟪gradient u x, gradient u x⟫_ℝ)) =
      (∫ x in halfBall hN2 R, ‖gradient u x‖ ^ 2) +
        lam * (∫ x in halfBall hN2 R, u x ^ 2) - (∫ x in halfBall hN2 R, |u x| ^ (p + 1)) := by
    rw [← integral_const_mul, ← integral_add hint_g2 (hint_u2.const_mul lam),
      ← integral_sub hint_sum hint_up]
    refine setIntegral_congr_fun (measurableSet_halfBall hN2 R) fun x hx ↦ ?_
    have hpow : |u x| ^ (p - 1) * (u x * u x) = |u x| ^ (p + 1) := by
      rw [← sq, ← sq_abs, ← Real.rpow_natCast |u x| 2, ← Real.rpow_add_of_nonneg (abs_nonneg _)
        (by linarith : 0 ≤ p - 1) (by norm_num)]
      ring_nf
    rw [real_inner_self_eq_norm_sq]
    calc u x * Δ u x + ‖gradient u x‖ ^ 2
        = ‖gradient u x‖ ^ 2 + lam * u x ^ 2 - (-Δ u x + lam * u x) * u x := by ring
      _ = ‖gradient u x‖ ^ 2 + lam * u x ^ 2 - |u x| ^ (p + 1) := by
          rw [hu.pde_eq hx.2, mul_assoc, hpow]
  rw [hpde_ball, hflat_split] at hgreen; linarith

/-! ### Global Half-Space Pohozaev and Energy Identities -/

/-- Shared radial exhaustion sequence $R_n \to \infty$ along which all spherical boundary terms
in Eq. (4.1) and the half-ball energy identity vanish, while the half-ball and $\Sigma_1$-disk
integrals converge to their global half-space values. -/
private lemma exists_seq_halfSpace_polar_tail {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    (hint_grad : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (upperHalfSpace hN))
    (hint_u2 : IntegrableOn (fun x ↦ u x ^ 2) (upperHalfSpace hN))
    (hint_up : IntegrableOn (fun x ↦ |u x| ^ (p + 1)) (upperHalfSpace hN))
    (hint_uq : IntegrableOn (fun x ↦ |u x| ^ (q + 1)) (sigmaOne hN) μHE[N - 1]) :
    ∃ R : ℕ → ℝ, (∀ n, 0 < R n) ∧
      Tendsto (fun n ↦ ∫ x in halfBall hN (R n), ‖gradient u x‖ ^ 2)
        atTop (𝓝 (∫ x in upperHalfSpace hN, ‖gradient u x‖ ^ 2)) ∧
      Tendsto (fun n ↦ ∫ x in halfBall hN (R n), u x ^ 2)
        atTop (𝓝 (∫ x in upperHalfSpace hN, u x ^ 2)) ∧
      Tendsto (fun n ↦ ∫ x in halfBall hN (R n), |u x| ^ (p + 1))
        atTop (𝓝 (∫ x in upperHalfSpace hN, |u x| ^ (p + 1))) ∧
      Tendsto (fun n ↦ ∫ x in sigmaOneBall hN (R n), |u x| ^ (q + 1) ∂μHE[N - 1])
        atTop (𝓝 (∫ x in sigmaOne hN, |u x| ^ (q + 1) ∂μHE[N - 1])) ∧
      Tendsto (fun n ↦ R n / 2 * (∫ x in halfSphere hN (R n),
        ‖gradient u x‖ ^ 2 ∂μHE[N - 1])) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ R n * (∫ x in halfSphere hN (R n),
        ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ^ 2 ∂μHE[N - 1])) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ R n / 2 * lam * (∫ x in halfSphere hN (R n),
        u x ^ 2 ∂μHE[N - 1])) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ R n / (p + 1) * (∫ x in halfSphere hN (R n),
        |u x| ^ (p + 1) ∂μHE[N - 1])) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ R n / (q + 1) * (∫ x in sigmaOneSphere hN (R n),
        |u x| ^ (q + 1) ∂μHE[N - 2])) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x in halfSphere hN (R n),
        u x * ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ∂μHE[N - 1]) atTop (𝓝 0) := by
  let hN2 := hN
  let E := EuclideanSpace ℝ (Fin N)
  let ν := inwardUnitNormal hN2
  have hν : ‖ν‖ = 1 := norm_inwardUnitNormal hN2
  obtain ⟨hdim, hfin1⟩ := euc_finrank_props hN
  have hfin2 : Module.finrank ℝ E - 1 - 1 = N - 2 := by
    have : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
    omega
  obtain ⟨uExt, huExt, huExt_eq, hgrad_eq, _, hgrad_cont, _⟩ :=
    exists_contDiff_two_extension hN2 hu.contDiffOn
  let g₁ : E → ℝ := fun x ↦
    ‖gradient uExt x‖ ^ 2 + lam * uExt x ^ 2 + |uExt x| ^ (p + 1) + |uExt x| * ‖gradient uExt x‖
  let g₂ : E → ℝ := fun x ↦ |uExt x| ^ (q + 1)
  have hg₁_cont : Continuous g₁ :=
    (((hgrad_cont.norm.pow 2).add (continuous_const.mul (huExt.continuous.pow 2))).add
      ((contDiff_abs_rpow (by linarith : 2 < p + 1)).continuous.comp huExt.continuous)).add
      (huExt.continuous.abs.mul hgrad_cont.norm)
  have hg₂_cont : Continuous g₂ :=
    (contDiff_abs_rpow (by linarith : 2 < q + 1)).continuous.comp huExt.continuous
  have hg₁_nonneg : ∀ x, 0 ≤ g₁ x := fun x ↦ by dsimp only [g₁]; positivity
  have hg₂_nonneg : ∀ x, 0 ≤ g₂ x := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hH_meas : MeasurableSet (upperHalfSpace hN2) := (isOpen_upperHalfSpace hN2).measurableSet
  have hg₁_eq : EqOn g₁ (fun x ↦
      ‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
      (upperHalfSpace hN2) := fun x hx ↦ by
    simp [g₁, huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx), hgrad_eq hx]
  have hg₁_int : IntegrableOn g₁ {x : E | 0 < ⟪x, ν⟫_ℝ} := by
    rw [← upperHalfSpace_eq_setOf_inner_pos hN2]
    refine IntegrableOn.congr_fun ?_ hg₁_eq.symm hH_meas
    have hdom : IntegrableOn (fun x : E ↦
        2 * ‖gradient u x‖ ^ 2 + (lam + 1) * u x ^ 2 + |u x| ^ (p + 1)) (upperHalfSpace hN2) :=
      ((hint_grad.const_mul 2).add (hint_u2.const_mul (lam + 1))).add hint_up
    refine hdom.mono' (hg₁_cont.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem hH_meas hg₁_eq)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hamgm : |u x| * ‖gradient u x‖ ≤ u x ^ 2 + ‖gradient u x‖ ^ 2 := by
      nlinarith [sq_nonneg (|u x| - ‖gradient u x‖), sq_abs (u x)]
    linarith
  have hS1_sub : sigmaOne hN2 ⊆ {x : E | ⟪x, ν⟫_ℝ = 0} := fun x hx ↦
    mem_ofPred_eq.mpr (by rw [inner_inwardUnitNormal]; exact ((mem_sigmaOne_iff hN2).mp hx).1)
  have hg₂_eq : EqOn g₂ (fun x ↦ |u x| ^ (q + 1)) (sigmaOne hN2) := fun x hx ↦ by
    simp [g₂, huExt_eq (sigmaOne_subset_closedUpperHalfSpace hN2 hx)]
  have hg₂_int : IntegrableOn g₂ (sigmaOne hN2) μHE[Module.finrank ℝ E - 1] := by
    rw [hfin1]; exact hint_uq.congr_fun hg₂_eq.symm (measurableSet_sigmaOne hN2)
  obtain ⟨R, hmono, hpos, htop, hlim₁, hlim₂⟩ :=
    EllipticPDE.exists_seq_tendsto_atTop_joint_halfSpace_hyperplane_tail_tendsto_zero
      hdim hν hg₁_cont.measurable hg₁_nonneg hg₁_int (measurableSet_sigmaOne hN2) hS1_sub
      hg₂_cont.measurable hg₂_nonneg hg₂_int
  have hlim₁' : Tendsto
      (fun n ↦ R n * ∫ x in halfSphere hN2 (R n), g₁ x ∂μHE[N - 1]) atTop (𝓝 0) := by
    convert hlim₁ using 2 with n; rw [halfSphere_eq_setOf_inner_pos hN2, hfin1]
  rw [hfin2] at hlim₂
  have hlim₁_u : Tendsto (fun n ↦ R n * ∫ x in halfSphere hN2 (R n),
      (‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
        ∂μHE[N - 1]) atTop (𝓝 0) :=
    hlim₁'.congr fun n ↦ congrArg (R n * ·)
      (setIntegral_congr_fun (measurableSet_halfSphere hN2 (R n)) fun _ hx ↦ hg₁_eq hx.2)
  have hlim₂_u : Tendsto
      (fun n ↦ R n * ∫ x in sigmaOneSphere hN2 (R n), |u x| ^ (q + 1) ∂μHE[N - 2])
      atTop (𝓝 0) :=
    hlim₂.congr fun n ↦ congrArg (R n * ·)
      (setIntegral_congr_fun (measurableSet_sigmaOneSphere hN2 (R n)) fun _ hx ↦ hg₂_eq hx.2)
  have hball_mono : Monotone (fun n ↦ halfBall hN2 (R n)) := fun _ _ hmn ↦
    inter_subset_inter_left _ (Metric.ball_subset_ball (hmono.monotone hmn))
  have hball_union : (⋃ n, halfBall hN2 (R n)) = upperHalfSpace hN2 := by
    ext x; simp only [mem_iUnion, halfBall_def, mem_inter_iff, mem_ball_zero_iff]
    refine ⟨fun ⟨_, _, hxU⟩ ↦ hxU, fun hxU ↦ ?_⟩
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htop (‖x‖ + 1)).exists
    exact ⟨n, by linarith, hxU⟩
  have hS1_ball_mono : Monotone (fun n ↦ sigmaOneBall hN2 (R n)) := fun _ _ hmn ↦
    inter_subset_inter_left _ (Metric.ball_subset_ball (hmono.monotone hmn))
  have hS1_ball_union : (⋃ n, sigmaOneBall hN2 (R n)) = sigmaOne hN2 := by
    ext x; simp only [mem_iUnion, sigmaOneBall_def, mem_inter_iff, mem_ball_zero_iff]
    refine ⟨fun ⟨_, _, hxS⟩ ↦ hxS, fun hxS ↦ ?_⟩
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htop (‖x‖ + 1)).exists
    exact ⟨n, by linarith, hxS⟩
  have ht_grad := tendsto_setIntegral_of_monotone
    (fun n ↦ measurableSet_halfBall hN2 (R n)) hball_mono (hball_union ▸ hint_grad)
  have ht_u2 := tendsto_setIntegral_of_monotone
    (fun n ↦ measurableSet_halfBall hN2 (R n)) hball_mono (hball_union ▸ hint_u2)
  have ht_up := tendsto_setIntegral_of_monotone
    (fun n ↦ measurableSet_halfBall hN2 (R n)) hball_mono (hball_union ▸ hint_up)
  have ht_uq := tendsto_setIntegral_of_monotone
    (fun n ↦ measurableSet_sigmaOneBall hN2 (R n)) hS1_ball_mono (hS1_ball_union ▸ hint_uq)
  rw [hball_union] at ht_grad ht_u2 ht_up; rw [hS1_ball_union] at ht_uq
  have hint_g1_sph : ∀ n, IntegrableOn (fun x : E ↦
      ‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
      (halfSphere hN2 (R n)) μHE[N - 1] := fun n ↦
    integrableOn_halfSphere_of_cont hN2 (hpos n) hg₁_cont fun _ hx ↦ hg₁_eq hx.2
  have hterm1 : Tendsto (fun n ↦ R n / 2 *
      (∫ x in halfSphere hN2 (R n), ‖gradient u x‖ ^ 2 ∂μHE[N - 1])) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim₁_u.const_mul (1 / 2 : ℝ))
      (fun n ↦ mul_nonneg (by linarith [hpos n])
        (setIntegral_nonneg (measurableSet_halfSphere hN2 (R n)) fun _ _ ↦ sq_nonneg _))
      fun n ↦ ?_
    have hle : (∫ x in halfSphere hN2 (R n), ‖gradient u x‖ ^ 2 ∂μHE[N - 1]) ≤
        ∫ x in halfSphere hN2 (R n),
          (‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
            ∂μHE[N - 1] := by
      refine setIntegral_mono_on (integrableOn_halfSphere_of_cont hN2 (hpos n)
        (hgrad_cont.norm.pow 2) fun x hx ↦ by dsimp only [Pi.pow_apply]; rw [hgrad_eq hx.2])
        (hint_g1_sph n) (measurableSet_halfSphere hN2 (R n)) fun x _ ↦ ?_
      have h1 : 0 ≤ lam * u x ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
      have h2 : 0 ≤ |u x| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
      have h3 : 0 ≤ |u x| * ‖gradient u x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      linarith
    rw [div_eq_mul_inv, mul_comm (R n) 2⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (hpos n).le) (by positivity)
  have hterm2 : Tendsto (fun n ↦ R n * (∫ x in halfSphere hN2 (R n),
      ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ^ 2 ∂μHE[N - 1])) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim₁_u
      (fun n ↦ mul_nonneg (hpos n).le
        (setIntegral_nonneg (measurableSet_halfSphere hN2 (R n)) fun _ _ ↦ sq_nonneg _))
      fun n ↦ mul_le_mul_of_nonneg_left ?_ (hpos n).le
    refine setIntegral_mono_on (integrableOn_halfSphere_of_cont hN2 (hpos n)
      ((hgrad_cont.inner (continuous_id.const_smul (R n)⁻¹)).pow 2) fun x hx ↦ by
        dsimp only [Pi.pow_apply]; rw [hgrad_eq hx.2]; rfl)
      (hint_g1_sph n) (measurableSet_halfSphere hN2 (R n)) fun x hx ↦ ?_
    have hnx : ‖x‖ = R n := by simpa [dist_zero_right] using hx.1
    have hunit : ‖(R n)⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le), hnx,
        inv_mul_cancel₀ (hpos n).ne']
    have hcs : ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ^ 2 ≤ ‖gradient u x‖ ^ 2 := by
      calc ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ^ 2
          = |⟪gradient u x, (R n)⁻¹ • x⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖gradient u x‖ * ‖(R n)⁻¹ • x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖gradient u x‖ ^ 2 := by rw [hunit, mul_one]
    have h1 : 0 ≤ lam * u x ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    have h2 : 0 ≤ |u x| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
    have h3 : 0 ≤ |u x| * ‖gradient u x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    linarith
  have hterm3 : Tendsto (fun n ↦ R n / 2 * lam *
      (∫ x in halfSphere hN2 (R n), u x ^ 2 ∂μHE[N - 1])) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim₁_u.const_mul (1 / 2 : ℝ))
      (fun n ↦ mul_nonneg (mul_nonneg (by linarith [hpos n]) hlam.le)
        (setIntegral_nonneg (measurableSet_halfSphere hN2 (R n)) fun _ _ ↦ sq_nonneg _))
      fun n ↦ ?_
    have hle : (∫ x in halfSphere hN2 (R n), lam * u x ^ 2 ∂μHE[N - 1]) ≤
        ∫ x in halfSphere hN2 (R n),
          (‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
            ∂μHE[N - 1] := by
      refine setIntegral_mono_on (integrableOn_halfSphere_of_cont hN2 (hpos n)
        ((continuous_const (y := lam)).mul (huExt.continuous.pow 2)) fun x hx ↦ by
          dsimp only [Pi.mul_apply, Pi.pow_apply]
          rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2)])
        (hint_g1_sph n) (measurableSet_halfSphere hN2 (R n)) fun x _ ↦ ?_
      have h1 : 0 ≤ ‖gradient u x‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ |u x| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
      have h3 : 0 ≤ |u x| * ‖gradient u x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      linarith
    rw [integral_const_mul] at hle
    rw [div_eq_mul_inv, mul_comm (R n) 2⁻¹, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (hpos n).le) (by positivity)
  have hterm4 : Tendsto (fun n ↦ R n / (p + 1) *
      (∫ x in halfSphere hN2 (R n), |u x| ^ (p + 1) ∂μHE[N - 1])) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim₁_u.const_mul (1 / (p + 1)))
      (fun n ↦ mul_nonneg (div_nonneg (hpos n).le (by linarith))
        (setIntegral_nonneg (measurableSet_halfSphere hN2 (R n))
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      fun n ↦ ?_
    have hle : (∫ x in halfSphere hN2 (R n), |u x| ^ (p + 1) ∂μHE[N - 1]) ≤
        ∫ x in halfSphere hN2 (R n),
          (‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
            ∂μHE[N - 1] := by
      refine setIntegral_mono_on (integrableOn_halfSphere_of_cont hN2 (hpos n)
        ((contDiff_abs_rpow (by linarith : 2 < p + 1)).continuous.comp huExt.continuous)
        fun x hx ↦ by
          dsimp only [Function.comp_apply]
          rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2)])
        (hint_g1_sph n) (measurableSet_halfSphere hN2 (R n)) fun x _ ↦ ?_
      have h1 : 0 ≤ ‖gradient u x‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ lam * u x ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
      have h3 : 0 ≤ |u x| * ‖gradient u x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      linarith
    rw [div_eq_mul_inv, mul_comm (R n) (p + 1)⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (hpos n).le) (by positivity)
  have hterm5 : Tendsto (fun n ↦ R n / (q + 1) *
      (∫ x in sigmaOneSphere hN2 (R n), |u x| ^ (q + 1) ∂μHE[N - 2])) atTop (𝓝 0) := by
    have heq : (fun n ↦ R n / (q + 1) *
        (∫ x in sigmaOneSphere hN2 (R n), |u x| ^ (q + 1) ∂μHE[N - 2])) =
        fun n ↦ 1 / (q + 1) *
          (R n * ∫ x in sigmaOneSphere hN2 (R n), |u x| ^ (q + 1) ∂μHE[N - 2]) :=
      funext fun n ↦ by ring
    rw [heq]; simpa using hlim₂_u.const_mul (1 / (q + 1))
  have hterm6 : Tendsto (fun n ↦ ∫ x in halfSphere hN2 (R n),
      u x * ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ∂μHE[N - 1]) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim₁_u
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [htop.eventually_ge_atTop 1] with n hn1
    have hle_int :
        ‖∫ x in halfSphere hN2 (R n), u x * ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ∂μHE[N - 1]‖ ≤
        ∫ x in halfSphere hN2 (R n),
          (‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
            ∂μHE[N - 1] := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (integrableOn_halfSphere_of_cont hN2 (hpos n)
          (huExt.continuous.mul (hgrad_cont.inner (continuous_id.const_smul (R n)⁻¹))).norm
          fun x hx ↦ by
            dsimp only [Pi.mul_apply]
            rw [huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN2 hx.2), hgrad_eq hx.2]; rfl)
        (hint_g1_sph n) (measurableSet_halfSphere hN2 (R n)) fun x hx ↦ ?_)
      have hnx : ‖x‖ = R n := by simpa [dist_zero_right] using hx.1
      have hunit : ‖(R n)⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le), hnx,
          inv_mul_cancel₀ (hpos n).ne']
      have hcs : ‖u x * ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ‖ ≤ |u x| * ‖gradient u x‖ := by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |⟪gradient u x, (R n)⁻¹ • x⟫_ℝ|
            ≤ ‖gradient u x‖ * ‖(R n)⁻¹ • x‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient u x‖ := by rw [hunit, mul_one]
      have h1 : 0 ≤ ‖gradient u x‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ lam * u x ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
      have h3 : 0 ≤ |u x| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
      linarith
    calc ‖∫ x in halfSphere hN2 (R n), u x * ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ∂μHE[N - 1]‖
        ≤ 1 * ∫ x in halfSphere hN2 (R n),
            (‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
              ∂μHE[N - 1] := by simpa using hle_int
      _ ≤ R n * ∫ x in halfSphere hN2 (R n),
            (‖gradient u x‖ ^ 2 + lam * u x ^ 2 + |u x| ^ (p + 1) + |u x| * ‖gradient u x‖)
              ∂μHE[N - 1] :=
          mul_le_mul_of_nonneg_right hn1
            (setIntegral_nonneg (measurableSet_halfSphere hN2 (R n)) fun x _ ↦ by
              have h1 : 0 ≤ ‖gradient u x‖ ^ 2 := sq_nonneg _
              have h2 : 0 ≤ lam * u x ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
              have h3 : 0 ≤ |u x| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
              have h4 : 0 ≤ |u x| * ‖gradient u x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
              linarith)
  exact ⟨R, hpos, ht_grad, ht_u2, ht_up, ht_uq, hterm1, hterm2, hterm3, hterm4, hterm5, hterm6⟩

/-- **Global half-space Pohozaev identity (Eq. (4.5)).**
For $N \ge 2$, $p, q > 1$, $\lambda > 0$, and any classical mixed solution $u$ with finite
Dirichlet, $L^2$, bulk potential, and boundary potential energies,
$$\frac{N - 2}{2} \int_{\mathbb{R}^N_+} |\nabla u|^2 + \frac{N}{2}\lambda \int_{\mathbb{R}^N_+} u^2
  = \frac{N}{p + 1} \int_{\mathbb{R}^N_+} |u|^{p+1}
  + \frac{N - 1}{q + 1} \int_{\Sigma_1} |u|^{q+1}\,dx'.$$ -/
public theorem pohozaev_halfSpace_identity {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    (hint_grad : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (upperHalfSpace hN))
    (hint_u2 : IntegrableOn (fun x ↦ u x ^ 2) (upperHalfSpace hN))
    (hint_up : IntegrableOn (fun x ↦ |u x| ^ (p + 1)) (upperHalfSpace hN))
    (hint_uq : IntegrableOn (fun x ↦ |u x| ^ (q + 1)) (sigmaOne hN) μHE[N - 1]) :
    ((N : ℝ) - 2) / 2 * (∫ x in upperHalfSpace hN, ‖gradient u x‖ ^ 2) +
      (N : ℝ) / 2 * lam * (∫ x in upperHalfSpace hN, u x ^ 2) =
    (N : ℝ) / (p + 1) * (∫ x in upperHalfSpace hN, |u x| ^ (p + 1)) +
      ((N : ℝ) - 1) / (q + 1) *
        (∫ x in sigmaOne hN, |u x| ^ (q + 1) ∂μHE[N - 1]) := by
  obtain ⟨R, hpos, ht_grad, ht_u2, ht_up, ht_uq, hterm1, hterm2, hterm3, hterm4, hterm5, _⟩ :=
    exists_seq_halfSpace_polar_tail hN hp hq hlam hu hint_grad hint_u2 hint_up hint_uq
  have hlhs_lim :=
    (((ht_grad.const_mul (((N : ℝ) - 2) / 2)).add (ht_u2.const_mul ((N : ℝ) / 2 * lam))).sub
      (ht_up.const_mul ((N : ℝ) / (p + 1)))).sub (ht_uq.const_mul (((N : ℝ) - 1) / (q + 1)))
  have hrhs_lim : Tendsto (fun n ↦
      R n / 2 * (∫ x in halfSphere hN (R n), ‖gradient u x‖ ^ 2 ∂μHE[N - 1]) -
        R n * (∫ x in halfSphere hN (R n), ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ^ 2 ∂μHE[N - 1]) +
        R n / 2 * lam * (∫ x in halfSphere hN (R n), u x ^ 2 ∂μHE[N - 1]) -
        R n / (p + 1) * (∫ x in halfSphere hN (R n), |u x| ^ (p + 1) ∂μHE[N - 1]) -
        R n / (q + 1) * (∫ x in sigmaOneSphere hN (R n), |u x| ^ (q + 1) ∂μHE[N - 2]))
      atTop (𝓝 0) := by
    simpa using (((hterm1.sub hterm2).add hterm3).sub hterm4).sub hterm5
  have heq_seq :
      (fun n ↦
        ((N : ℝ) - 2) / 2 * (∫ x in halfBall hN (R n), ‖gradient u x‖ ^ 2) +
          (N : ℝ) / 2 * lam * (∫ x in halfBall hN (R n), u x ^ 2) -
          (N : ℝ) / (p + 1) * (∫ x in halfBall hN (R n), |u x| ^ (p + 1)) -
          ((N : ℝ) - 1) / (q + 1) *
            (∫ x in sigmaOneBall hN (R n), |u x| ^ (q + 1) ∂μHE[N - 1])) =
      (fun n ↦
        R n / 2 * (∫ x in halfSphere hN (R n), ‖gradient u x‖ ^ 2 ∂μHE[N - 1]) -
          R n * (∫ x in halfSphere hN (R n), ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ^ 2 ∂μHE[N - 1]) +
          R n / 2 * lam * (∫ x in halfSphere hN (R n), u x ^ 2 ∂μHE[N - 1]) -
          R n / (p + 1) * (∫ x in halfSphere hN (R n), |u x| ^ (p + 1) ∂μHE[N - 1]) -
          R n / (q + 1) * (∫ x in sigmaOneSphere hN (R n), |u x| ^ (q + 1) ∂μHE[N - 2])) :=
    funext fun n ↦ pohozaev_halfBall_identity hN hp hq (hpos n) hu
  rw [heq_seq] at hlhs_lim
  have hzero := tendsto_nhds_unique hlhs_lim hrhs_lim; linarith

/-- **Global half-space energy identity (Eq. (4.6)).**
Under the assumptions of `pohozaev_halfSpace_identity`,
$$\int_{\mathbb{R}^N_+} |\nabla u|^2 + \lambda \int_{\mathbb{R}^N_+} u^2
  = \int_{\mathbb{R}^N_+} |u|^{p+1} + \int_{\Sigma_1} |u|^{q+1}\,dx'.$$ -/
public theorem energy_halfSpace_identity {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    (hint_grad : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (upperHalfSpace hN))
    (hint_u2 : IntegrableOn (fun x ↦ u x ^ 2) (upperHalfSpace hN))
    (hint_up : IntegrableOn (fun x ↦ |u x| ^ (p + 1)) (upperHalfSpace hN))
    (hint_uq : IntegrableOn (fun x ↦ |u x| ^ (q + 1)) (sigmaOne hN) μHE[N - 1]) :
    (∫ x in upperHalfSpace hN, ‖gradient u x‖ ^ 2) +
      lam * (∫ x in upperHalfSpace hN, u x ^ 2) =
    (∫ x in upperHalfSpace hN, |u x| ^ (p + 1)) +
      (∫ x in sigmaOne hN, |u x| ^ (q + 1) ∂μHE[N - 1]) := by
  obtain ⟨R, hpos, ht_grad, ht_u2, ht_up, ht_uq, _, _, _, _, _, hterm6⟩ :=
    exists_seq_halfSpace_polar_tail hN hp hq hlam hu hint_grad hint_u2 hint_up hint_uq
  have hlhs_lim := ((ht_grad.add (ht_u2.const_mul lam)).sub ht_up).sub ht_uq
  have heq_seq :
      (fun n ↦ (∫ x in halfBall hN (R n), ‖gradient u x‖ ^ 2) +
          lam * (∫ x in halfBall hN (R n), u x ^ 2) -
          (∫ x in halfBall hN (R n), |u x| ^ (p + 1)) -
          (∫ x in sigmaOneBall hN (R n), |u x| ^ (q + 1) ∂μHE[N - 1])) =
      (fun n ↦ ∫ x in halfSphere hN (R n),
        u x * ⟪gradient u x, (R n)⁻¹ • x⟫_ℝ ∂μHE[N - 1]) :=
    funext fun n ↦ energy_halfBall_identity hN hp hq (hpos n) hu
  rw [heq_seq] at hlhs_lim
  have hzero := tendsto_nhds_unique hlhs_lim hterm6; linarith

/-- **Combined half-space Pohozaev–energy identity (Eq. (4.7)).**
Eliminating $\int_{\Sigma_1} |u|^{q+1}\,dx'$ between Eq. (4.5) and Eq. (4.6) yields
$$\left(\frac{N - 2}{2} - \frac{N - 1}{q + 1}\right) \int_{\mathbb{R}^N_+} |\nabla u|^2
  + \left(\frac{N}{2} - \frac{N - 1}{q + 1}\right)\lambda \int_{\mathbb{R}^N_+} u^2
  = \left(\frac{N}{p + 1} - \frac{N - 1}{q + 1}\right) \int_{\mathbb{R}^N_+} |u|^{p+1}.$$ -/
public theorem combined_pohozaev_energy_identity {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    (hint_grad : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (upperHalfSpace hN))
    (hint_u2 : IntegrableOn (fun x ↦ u x ^ 2) (upperHalfSpace hN))
    (hint_up : IntegrableOn (fun x ↦ |u x| ^ (p + 1)) (upperHalfSpace hN))
    (hint_uq : IntegrableOn (fun x ↦ |u x| ^ (q + 1)) (sigmaOne hN) μHE[N - 1]) :
    (((N : ℝ) - 2) / 2 - ((N : ℝ) - 1) / (q + 1)) *
        (∫ x in upperHalfSpace hN, ‖gradient u x‖ ^ 2) +
      (((N : ℝ) / 2) - ((N : ℝ) - 1) / (q + 1)) * lam *
        (∫ x in upperHalfSpace hN, u x ^ 2) =
    (((N : ℝ) / (p + 1)) - ((N : ℝ) - 1) / (q + 1)) *
      (∫ x in upperHalfSpace hN, |u x| ^ (p + 1)) := by
  have hpoh := pohozaev_halfSpace_identity hN hp hq hlam hu hint_grad hint_u2 hint_up hint_uq
  have henr := energy_halfSpace_identity hN hp hq hlam hu hint_grad hint_u2 hint_up hint_uq
  linear_combination hpoh - ((N : ℝ) - 1) / (q + 1) * henr

end Papers.arxiv_2107_04999

end
