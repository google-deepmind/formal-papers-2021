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
public import Papers.arxiv_2102_04746.TimeDiscrete
import PaperLib.Analysis.Sobolev.ConvexPoincare.PayneWeinberger
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average

/-!
# Convex Mesh Partitions, Local Energy Norms, and Elementwise Poincaré–Friedrichs Inequality

This module formalizes Section 4.1 (pointwise reaction bounds, general convex mesh partitions
$\mathcal{Z}_h$, local cell $L^2(K)$ and energy norms $\vertiii{v}_{K, k}$, and the elementwise
Payne–Weinberger / Poincaré–Friedrichs inequality) of Mats K. Brun, Elyes Ahmed, Jan Martin
Nordbotten, and Nils Christian Stenseth, *Modeling the process of speciation using a multi-scale
framework including error estimates* (`arXiv:2102.04746v2`), under standard Lean axioms. Concrete
hyperrectangular and simplicial mesh instantiations (`RectMesh`, `cartesianRectMesh`,
`unitCubeRectMesh`, `uniformTriConvexMesh`, `unitSquareSimplexMesh`) live in
`Papers/arxiv-2102.04746/MeshPartitions.lean`.

## Main declarations

- `StepCoeff.abs_r_le_R_ae`, `StepCoeff.γ_le_one_sub_τ_mul_r_ae`,
  `StepCoeff.zero_lt_one_sub_τ_mul_r_ae`: pointwise almost-everywhere reaction bounds deduced
  from the quadratic $L^2(\Omega)$ hypothesis `StepCoeff.r_l2_bound`.
- `ConvexMesh`, `ConvexMesh.cell`, `ConvexMesh.elemDiam`, `ConvexMesh.maxDiam`,
  `ConvexMesh.volume_diff_iUnion_cells_eq_zero`, `ConvexMesh.integral_eq_sum_cells`: purely
  geometric convex mesh partitions $\mathcal{Z}_h$ of $\Omega \subset \mathbb{R}^d$ with
  measure-zero skeleton and additive domain integral decomposition.
- `cellL2NormSq`, `cellL2Norm`, `cellVecL2NormSq`, `cellVecL2Norm`, `localEnergyNormSq`,
  `localEnergyNorm`, `sum_localEnergyNorm_sq_eq_energyNorm_sq`: elementwise $L^2(K)$ and local
  energy norms $\vertiii{v}_{K, k}$ summing to $\vertiii{v}_k^2$.
- `cellL2Norm_sub_setAverage_le_elemDiam_div_pi`: sharp $d$-dimensional convex
  Poincaré–Friedrichs inequality $\|v - v_K\|_K \le (h_K / \pi) \|\nabla v\|_K$ on $H_0^1(\Omega)$
  via the Payne–Weinberger theorem.

## Source correspondence

- Section 4.1 (`\label{sec:eestimates}`, `\label{ineq}`): `ConvexMesh`, `ConvexMesh.elemDiam`,
  `ConvexMesh.maxDiam`, `cellL2Norm_sub_setAverage_le_elemDiam_div_pi`.
- Section 4.2 (line 551, $\vertiii{v}_k^2 = \sum_{K \in \mathcal{Z}_h} \vertiii{v}_{K, k}^2$):
  `localEnergyNorm`, `sum_localEnergyNorm_sq_eq_energyNorm_sq`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient

variable {d : ℕ} {Ω : Opens (Euc d)}

/-! ### 1. Pointwise almost-everywhere reaction bounds from `StepCoeff.r_l2_bound` -/
namespace StepCoeff
private lemma integrableOn_r_of_lt_top (c : StepCoeff d Ω) {s : Set (Euc d)}
    (hμs : (domainMeasure Ω) s < (⊤ : ℝ≥0∞)) : IntegrableOn c.r s (domainMeasure Ω) := by
  have : IsFiniteMeasure ((domainMeasure Ω).restrict s) := ⟨by simpa using hμs⟩
  refine Integrable.of_bound c.r_measurable.restrict c.R_max ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem Ω.isOpen.measurableSet)] with x hx
  simpa [Real.norm_eq_abs] using c.r_bound x hx
private lemma abs_setIntegral_r_le (c : StepCoeff d Ω) {s : Set (Euc d)}
    (hs : MeasurableSet s) (hμs : (domainMeasure Ω) s < (⊤ : ℝ≥0∞)) :
    |∫ x in s, c.r x ∂(domainMeasure Ω)| ≤ c.R * (domainMeasure Ω).real s := by
  let u : L2Scalar d Ω := MeasureTheory.indicatorConstLp 2 hs hμs.ne (1 : ℝ)
  have hu_coe : (u : Euc d → ℝ) =ᵐ[domainMeasure Ω] s.indicator (fun _ => (1 : ℝ)) :=
    MeasureTheory.indicatorConstLp_coeFn
  have hint_eq : ∫ x, c.r x * (u x * u x) ∂(domainMeasure Ω) =
      ∫ x in s, c.r x ∂(domainMeasure Ω) := by
    rw [← MeasureTheory.integral_indicator hs]
    refine integral_congr_ae (hu_coe.mono fun x hx => ?_)
    dsimp only; rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
  have hnorm_sq : ‖u‖ ^ 2 = (domainMeasure Ω).real s := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ x, ‖u x‖ ^ 2 ∂(domainMeasure Ω) =
        ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂(domainMeasure Ω) := by
      refine integral_congr_ae (hu_coe.mono fun x hx => ?_)
      dsimp only; rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
    rw [hcongr, MeasureTheory.integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  simpa only [hint_eq, hnorm_sq] using c.r_l2_bound u
/-- Pointwise almost-everywhere bound $|r^k(x)| \le R_k$ on $\Omega$, deduced by testing the
quadratic $L^2(\Omega)$ assumption `StepCoeff.r_l2_bound` against indicator functions. -/
theorem abs_r_le_R_ae (c : StepCoeff d Ω) : ∀ᵐ x ∂domainMeasure Ω, |c.r x| ≤ c.R := by
  have hupper : 0 ≤ᵐ[domainMeasure Ω] fun x => c.R - c.r x := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s _ hμs => (integrableOn_const (C := c.R) hμs.ne).sub (c.integrableOn_r_of_lt_top hμs))
      (fun s hs hμs => ?_)
    rw [integral_sub (integrableOn_const (C := c.R) hμs.ne) (c.integrableOn_r_of_lt_top hμs),
      setIntegral_const, smul_eq_mul, mul_comm _ c.R]
    linarith [(le_abs_self _).trans (c.abs_setIntegral_r_le hs hμs)]
  have hlower : 0 ≤ᵐ[domainMeasure Ω] fun x => c.R + c.r x := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s _ hμs => (integrableOn_const (C := c.R) hμs.ne).add (c.integrableOn_r_of_lt_top hμs))
      (fun s hs hμs => ?_)
    rw [integral_add (integrableOn_const (C := c.R) hμs.ne) (c.integrableOn_r_of_lt_top hμs),
      setIntegral_const, smul_eq_mul, mul_comm _ c.R]
    linarith [(neg_le_abs _).trans (c.abs_setIntegral_r_le hs hμs)]
  filter_upwards [hupper, hlower] with x hx1 hx2
  rw [Pi.zero_apply] at hx1 hx2; exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Pointwise almost-everywhere reaction lower bound $\gamma_k \le 1 - \tau_k r^k(x)$. -/
theorem γ_le_one_sub_τ_mul_r_ae (c : StepCoeff d Ω) :
    ∀ᵐ x ∂domainMeasure Ω, c.γ ≤ 1 - c.τ * c.r x := by
  filter_upwards [c.abs_r_le_R_ae] with x hx
  rw [c.γ_def]; nlinarith [(le_abs_self _).trans hx, c.τ_pos.le]
/-- Pointwise almost-everywhere positivity $0 < 1 - \tau_k r^k(x)$ on $\Omega$. -/
theorem zero_lt_one_sub_τ_mul_r_ae (c : StepCoeff d Ω) :
    ∀ᵐ x ∂domainMeasure Ω, 0 < 1 - c.τ * c.r x :=
  c.γ_le_one_sub_τ_mul_r_ae.mono fun _ hx => lt_of_lt_of_le c.γ_pos' hx
end StepCoeff

/-! ### 2. Convex mesh partitions `ConvexMesh` -/
/-- A finite convex open mesh partition $\mathcal{Z}_h$ of $\Omega \subset \mathbb{R}^d$. -/
@[ext] structure ConvexMesh (d : ℕ) (Ω : Opens (Euc d)) (ι : Type*) [Fintype ι] where
  /-- Open mesh element $K \in \mathcal{Z}_h$ as an `Opens (Euc d)`. -/
  cell : ι → Opens (Euc d)
  /-- Each open mesh element $K$ is convex. -/
  convex : ∀ K : ι, Convex ℝ (cell K : Set (Euc d))
  /-- Each open mesh element $K$ is bounded. -/
  isBounded : ∀ K : ι, IsBounded (cell K : Set (Euc d))
  /-- Each open mesh element $K$ is nonempty. -/
  nonempty : ∀ K : ι, (cell K : Set (Euc d)).Nonempty
  /-- Every open mesh element lies inside $\Omega$. -/
  cell_sub : ∀ K : ι, (cell K : Set (Euc d)) ⊆ (Ω : Set (Euc d))
  /-- Distinct open mesh elements are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun K L : ι =>
    Disjoint (cell K : Set (Euc d)) (cell L : Set (Euc d))
  /-- The closures of the mesh elements cover $\overline{\Omega}$. -/
  closure_eq : closure (Ω : Set (Euc d)) = ⋃ K : ι, closure (cell K : Set (Euc d))

namespace ConvexMesh
variable {ι : Type*} [Fintype ι]
/-- Open-set inclusion `mesh.cell K ≤ Ω`. -/
lemma cell_le (mesh : ConvexMesh d Ω ι) (K : ι) : mesh.cell K ≤ Ω := mesh.cell_sub K
/-- Every mesh element has finite Lebesgue volume. -/
lemma volume_cell_ne_top (mesh : ConvexMesh d Ω ι) (K : ι) :
    volume (mesh.cell K : Set (Euc d)) ≠ (⊤ : ℝ≥0∞) := (mesh.isBounded K).measure_lt_top.ne
/-- Every mesh element has strictly positive Lebesgue volume. -/
lemma volume_cell_pos (mesh : ConvexMesh d Ω ι) (K : ι) :
    0 < volume (mesh.cell K : Set (Euc d)) :=
  (mesh.cell K).isOpen.measure_pos volume (mesh.nonempty K)
/-- The Euclidean diameter $h_K := \mathrm{diam}(K)$ of element $K \in \mathcal{Z}_h$. -/
def elemDiam (mesh : ConvexMesh d Ω ι) (K : ι) : ℝ := Metric.diam (mesh.cell K : Set (Euc d))
/-- Definitional unfolding of `ConvexMesh.elemDiam`. -/
lemma elemDiam_def (mesh : ConvexMesh d Ω ι) (K : ι) :
    mesh.elemDiam K = Metric.diam (mesh.cell K : Set (Euc d)) := by rfl
/-- Non-negativity $0 \le h_K$ of the element diameter. -/
lemma elemDiam_nonneg (mesh : ConvexMesh d Ω ι) (K : ι) : 0 ≤ mesh.elemDiam K := Metric.diam_nonneg
/-- Strict positivity $0 < h_K$ of the element diameter in positive dimension $d > 0$. -/
lemma elemDiam_pos (mesh : ConvexMesh d Ω ι) (hd : 0 < d) (K : ι) : 0 < mesh.elemDiam K := by
  obtain ⟨x, hx⟩ := mesh.nonempty K
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (mesh.cell K).isOpen x hx
  let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let y : Euc d := x + (r / 2) • e0
  have hnorm : ‖e0‖ = 1 := by simp [e0]
  have hy_dist : dist y x = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hnorm,
      mul_one]
  have hy : y ∈ (mesh.cell K : Set (Euc d)) :=
    hball (by rw [Metric.mem_ball, hy_dist]; linarith)
  have hpos : 0 < dist y x := by rw [hy_dist]; positivity
  exact hpos.trans_le (Metric.dist_le_diam_of_mem (mesh.isBounded K) hy hx)
/-- Global mesh diameter $h := \max_{K \in \mathcal{Z}_h} h_K$ (`0` if empty). -/
def maxDiam (mesh : ConvexMesh d Ω ι) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h mesh.elemDiam else 0
/-- Every element diameter satisfies $h_K \le h$. -/
lemma elemDiam_le_maxDiam (mesh : ConvexMesh d Ω ι) (K : ι) : mesh.elemDiam K ≤ mesh.maxDiam := by
  dsimp only [maxDiam]; split_ifs with h
  · exact Finset.le_sup' mesh.elemDiam (Finset.mem_univ K)
  · exact absurd ⟨K, Finset.mem_univ K⟩ h
/-- Non-negativity $0 \le h$ of the global mesh diameter. -/
lemma maxDiam_nonneg (mesh : ConvexMesh d Ω ι) : 0 ≤ mesh.maxDiam := by
  dsimp only [maxDiam]; split_ifs with h
  · obtain ⟨K, hK⟩ := h; exact (mesh.elemDiam_nonneg K).trans (Finset.le_sup' mesh.elemDiam hK)
  · exact le_rfl
/-- The mesh skeleton $\Omega \setminus \bigcup_{K \in \mathcal{Z}_h} K$ has measure zero. -/
theorem volume_diff_iUnion_cells_eq_zero (mesh : ConvexMesh d Ω ι) :
    volume ((Ω : Set (Euc d)) \ ⋃ K : ι, (mesh.cell K : Set (Euc d))) = 0 := by
  have hsub : (Ω : Set (Euc d)) \ (⋃ K : ι, (mesh.cell K : Set (Euc d))) ⊆
      ⋃ K : ι, frontier (mesh.cell K : Set (Euc d)) := by
    intro x ⟨hxΩ, hxnot⟩
    have hxcl : x ∈ closure (Ω : Set (Euc d)) := subset_closure hxΩ
    rw [mesh.closure_eq, mem_iUnion] at hxcl; obtain ⟨K, hK⟩ := hxcl
    refine mem_iUnion.mpr ⟨K, ?_⟩
    rw [(mesh.cell K).isOpen.frontier_eq]
    exact ⟨hK, fun hxK => hxnot (mem_iUnion.mpr ⟨K, hxK⟩)⟩
  exact measure_mono_null hsub
    (measure_iUnion_null fun K => (mesh.convex K).addHaar_frontier volume)
/-- Almost-everywhere set equality $\bigcup_{K \in \mathcal{Z}_h} K =^{\text{a.e.}} \Omega$. -/
theorem iUnion_cells_ae_eq (mesh : ConvexMesh d Ω ι) :
    (⋃ K : ι, (mesh.cell K : Set (Euc d))) =ᵐ[volume] (Ω : Set (Euc d)) := by
  rw [ae_eq_set]
  have hsub : (⋃ K : ι, (mesh.cell K : Set (Euc d))) ⊆ (Ω : Set (Euc d)) :=
    iUnion_subset fun K => mesh.cell_sub K
  exact ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty], mesh.volume_diff_iUnion_cells_eq_zero⟩
/-- Any `domainMeasure Ω`-integrable Bochner integrand decomposes additively over the open cells of
a convex mesh `mesh`. -/
theorem integral_eq_sum_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mesh : ConvexMesh d Ω ι) {f : Euc d → E} (hf : Integrable f (domainMeasure Ω)) :
    ∫ x, f x ∂(domainMeasure Ω) =
      ∑ K : ι, ∫ x in (mesh.cell K : Set (Euc d)), f x ∂volume := by
  rw [show domainMeasure Ω = volume.restrict (⋃ K : ι, (mesh.cell K : Set (Euc d))) from
    Measure.restrict_congr_set mesh.iUnion_cells_ae_eq.symm]
  exact integral_iUnion_fintype (fun K => (mesh.cell K).isOpen.measurableSet)
    mesh.pairwise_disjoint fun K => hf.mono_measure (Measure.restrict_mono (mesh.cell_sub K) le_rfl)
end ConvexMesh

/-! ### 3. Elementwise $L^2(K)$ norms and local energy norms $\vertiii{v}_{K, k}$ -/
/-- Squared scalar $L^2(s)$ norm $\int_s f(x)^2\,\mathrm{d}x$ on $s \subseteq \mathbb{R}^d$. -/
def cellL2NormSq (s : Set (Euc d)) (f : Euc d → ℝ) : ℝ := ∫ x in s, f x ^ 2 ∂volume
/-- Definitional unfolding of `cellL2NormSq`. -/
lemma cellL2NormSq_def (s : Set (Euc d)) (f : Euc d → ℝ) :
    cellL2NormSq s f = ∫ x in s, f x ^ 2 ∂volume := by rfl
/-- Scalar $L^2(s)$ norm $\|f\|_s := (\int_s f(x)^2\,\mathrm{d}x)^{1/2}$. -/
def cellL2Norm (s : Set (Euc d)) (f : Euc d → ℝ) : ℝ := Real.sqrt (cellL2NormSq s f)
/-- Definitional unfolding of `cellL2Norm`. -/
lemma cellL2Norm_def (s : Set (Euc d)) (f : Euc d → ℝ) :
    cellL2Norm s f = Real.sqrt (cellL2NormSq s f) := by rfl
/-- Squared vector $L^2(s)$ norm $\int_s \|F(x)\|^2\,\mathrm{d}x$. -/
def cellVecL2NormSq (s : Set (Euc d)) (F : Euc d → Euc d) : ℝ := ∫ x in s, ‖F x‖ ^ 2 ∂volume
/-- Definitional unfolding of `cellVecL2NormSq`. -/
lemma cellVecL2NormSq_def (s : Set (Euc d)) (F : Euc d → Euc d) :
    cellVecL2NormSq s F = ∫ x in s, ‖F x‖ ^ 2 ∂volume := by rfl
/-- Vector $L^2(s)$ norm $\|F\|_s := (\int_s \|F(x)\|^2\,\mathrm{d}x)^{1/2}$. -/
def cellVecL2Norm (s : Set (Euc d)) (F : Euc d → Euc d) : ℝ := Real.sqrt (cellVecL2NormSq s F)
/-- Definitional unfolding of `cellVecL2Norm`. -/
lemma cellVecL2Norm_def (s : Set (Euc d)) (F : Euc d → Euc d) :
    cellVecL2Norm s F = Real.sqrt (cellVecL2NormSq s F) := by rfl
/-- Non-negativity of `cellL2NormSq`. -/
lemma cellL2NormSq_nonneg (s : Set (Euc d)) (f : Euc d → ℝ) : 0 ≤ cellL2NormSq s f :=
  integral_nonneg fun _ => sq_nonneg _
/-- Non-negativity of `cellL2Norm`. -/
lemma cellL2Norm_nonneg (s : Set (Euc d)) (f : Euc d → ℝ) : 0 ≤ cellL2Norm s f :=
  Real.sqrt_nonneg _
/-- Squaring `cellL2Norm` recovers `cellL2NormSq`. -/
@[simp, grind =] lemma cellL2Norm_sq (s : Set (Euc d)) (f : Euc d → ℝ) :
    cellL2Norm s f ^ 2 = cellL2NormSq s f := Real.sq_sqrt (cellL2NormSq_nonneg s f)
/-- Non-negativity of `cellVecL2NormSq`. -/
lemma cellVecL2NormSq_nonneg (s : Set (Euc d)) (F : Euc d → Euc d) : 0 ≤ cellVecL2NormSq s F :=
  integral_nonneg fun _ => sq_nonneg _
/-- Non-negativity of `cellVecL2Norm`. -/
lemma cellVecL2Norm_nonneg (s : Set (Euc d)) (F : Euc d → Euc d) : 0 ≤ cellVecL2Norm s F :=
  Real.sqrt_nonneg _
/-- Squaring `cellVecL2Norm` recovers `cellVecL2NormSq`. -/
@[simp, grind =] lemma cellVecL2Norm_sq (s : Set (Euc d)) (F : Euc d → Euc d) :
    cellVecL2Norm s F ^ 2 = cellVecL2NormSq s F := Real.sq_sqrt (cellVecL2NormSq_nonneg s F)
/-- `cellL2Norm` of the zero function vanishes. -/
@[simp] lemma cellL2Norm_zero (s : Set (Euc d)) : cellL2Norm s (fun _ => 0) = 0 := by
  simp [cellL2Norm, cellL2NormSq]
/-- `cellVecL2Norm` of the zero vector field vanishes. -/
@[simp] lemma cellVecL2Norm_zero (s : Set (Euc d)) : cellVecL2Norm s (fun _ => 0) = 0 := by
  simp [cellVecL2Norm, cellVecL2NormSq]
/-- Scalar homogeneity of `cellL2Norm`. -/
lemma cellL2Norm_const_mul (s : Set (Euc d)) (a : ℝ) (f : Euc d → ℝ) :
    cellL2Norm s (fun x => a * f x) = |a| * cellL2Norm s f := by
  have h : cellL2NormSq s (fun x => a * f x) = a ^ 2 * cellL2NormSq s f := by
    simp only [cellL2NormSq, mul_pow, integral_const_mul]
  rw [cellL2Norm, h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, ← cellL2Norm]
/-- Scalar homogeneity of `cellVecL2Norm`. -/
lemma cellVecL2Norm_const_smul (s : Set (Euc d)) (a : ℝ) (F : Euc d → Euc d) :
    cellVecL2Norm s (fun x => a • F x) = |a| * cellVecL2Norm s F := by
  have h : cellVecL2NormSq s (fun x => a • F x) = a ^ 2 * cellVecL2NormSq s F := by
    simp only [cellVecL2NormSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  rw [cellVecL2Norm, h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, ← cellVecL2Norm]
/-- Almost-everywhere congruence for `cellL2Norm`. -/
lemma cellL2Norm_congr_ae {s : Set (Euc d)} {f g : Euc d → ℝ}
    (h : f =ᵐ[volume.restrict s] g) : cellL2Norm s f = cellL2Norm s g := by
  simp only [cellL2Norm, cellL2NormSq]
  congr 1; exact integral_congr_ae (h.mono fun _ hx => congrArg (· ^ 2) hx)
/-- Almost-everywhere congruence for `cellVecL2Norm`. -/
lemma cellVecL2Norm_congr_ae {s : Set (Euc d)} {F G : Euc d → Euc d}
    (h : F =ᵐ[volume.restrict s] G) : cellVecL2Norm s F = cellVecL2Norm s G := by
  simp only [cellVecL2Norm, cellVecL2NormSq]
  congr 1; exact integral_congr_ae (h.mono fun _ hx => congrArg (fun v => ‖v‖ ^ 2) hx)
/-- Identification of `cellL2Norm` with the `Lp` norm on `volume.restrict s`. -/
lemma norm_toLp_eq_cellL2Norm {s : Set (Euc d)} {f : Euc d → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) : ‖hf.toLp f‖ = cellL2Norm s f := by
  have hsq : ‖hf.toLp f‖ ^ 2 = cellL2NormSq s f := by
    rw [MemLp.norm_toLp_sq, cellL2NormSq]
    exact integral_congr_ae (Eventually.of_forall fun _ => by simp [Real.norm_eq_abs])
  rw [cellL2Norm, ← hsq, Real.sqrt_sq (norm_nonneg _)]
/-- Identification of `cellVecL2Norm` with the `Lp` norm on `volume.restrict s`. -/
lemma norm_toLp_eq_cellVecL2Norm {s : Set (Euc d)} {F : Euc d → Euc d}
    (hF : MemLp F 2 (volume.restrict s)) : ‖hF.toLp F‖ = cellVecL2Norm s F := by
  rw [cellVecL2Norm, cellVecL2NormSq, ← MemLp.norm_toLp_sq hF, Real.sqrt_sq (norm_nonneg _)]
/-- Triangle inequality for `cellL2Norm` on `MemLp` functions. -/
theorem cellL2Norm_add_le {s : Set (Euc d)} {f g : Euc d → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s)) :
    cellL2Norm s (fun x => f x + g x) ≤ cellL2Norm s f + cellL2Norm s g := by
  change cellL2Norm s (f + g) ≤ _
  rw [← norm_toLp_eq_cellL2Norm (hf.add hg), ← norm_toLp_eq_cellL2Norm hf,
    ← norm_toLp_eq_cellL2Norm hg, MemLp.toLp_add hf hg]
  exact norm_add_le _ _
/-- Triangle inequality for `cellVecL2Norm` on `MemLp` vector fields. -/
theorem cellVecL2Norm_add_le {s : Set (Euc d)} {F G : Euc d → Euc d}
    (hF : MemLp F 2 (volume.restrict s)) (hG : MemLp G 2 (volume.restrict s)) :
    cellVecL2Norm s (fun x => F x + G x) ≤ cellVecL2Norm s F + cellVecL2Norm s G := by
  change cellVecL2Norm s (F + G) ≤ _
  rw [← norm_toLp_eq_cellVecL2Norm (hF.add hG), ← norm_toLp_eq_cellVecL2Norm hF,
    ← norm_toLp_eq_cellVecL2Norm hG, MemLp.toLp_add hF hG]
  exact norm_add_le _ _
/-- Finite-sum triangle inequality for `cellL2Norm`. -/
theorem cellL2Norm_finset_sum_le {α : Type*} {s : Set (Euc d)} (I : Finset α)
    {f : α → Euc d → ℝ} (hf : ∀ i ∈ I, MemLp (f i) 2 (volume.restrict s)) :
    cellL2Norm s (fun x => ∑ i ∈ I, f i x) ≤ ∑ i ∈ I, cellL2Norm s (f i) := by
  suffices MemLp (fun x => ∑ i ∈ I, f i x) 2 (volume.restrict s) ∧
      cellL2Norm s (fun x => ∑ i ∈ I, f i x) ≤ ∑ i ∈ I, cellL2Norm s (f i) from this.2
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have hfa := hf a (Finset.mem_insert_self a J)
    obtain ⟨hmJ, hleJ⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a J, f i x) = f a + fun x => ∑ i ∈ J, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact ⟨hfa.add hmJ, (cellL2Norm_add_le hfa hmJ).trans (add_le_add le_rfl hleJ)⟩
/-- Finite-sum triangle inequality for `cellVecL2Norm`. -/
theorem cellVecL2Norm_finset_sum_le {α : Type*} {s : Set (Euc d)} (I : Finset α)
    {F : α → Euc d → Euc d} (hF : ∀ i ∈ I, MemLp (F i) 2 (volume.restrict s)) :
    cellVecL2Norm s (fun x => ∑ i ∈ I, F i x) ≤ ∑ i ∈ I, cellVecL2Norm s (F i) := by
  suffices MemLp (fun x => ∑ i ∈ I, F i x) 2 (volume.restrict s) ∧
      cellVecL2Norm s (fun x => ∑ i ∈ I, F i x) ≤ ∑ i ∈ I, cellVecL2Norm s (F i) from this.2
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have hFa := hF a (Finset.mem_insert_self a J)
    obtain ⟨hmJ, hleJ⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a J, F i x) = F a + fun x => ∑ i ∈ J, F i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact ⟨hFa.add hmJ, (cellVecL2Norm_add_le hFa hmJ).trans (add_le_add le_rfl hleJ)⟩
/-- Scalar Cauchy–Schwarz inequality on a subset $s \subseteq \mathbb{R}^d$. -/
theorem abs_setIntegral_mul_le_cellL2Norm {s : Set (Euc d)} {f g : Euc d → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s)) :
    |∫ x in s, f x * g x ∂volume| ≤ cellL2Norm s f * cellL2Norm s g := by
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x in s, f x * g x ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun x ⟨hfx, hgx⟩ => ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  rw [← hinner, ← norm_toLp_eq_cellL2Norm hf, ← norm_toLp_eq_cellL2Norm hg]
  exact abs_real_inner_le_norm _ _
/-- Vector inner-product Cauchy–Schwarz inequality on a subset $s \subseteq \mathbb{R}^d$. -/
theorem abs_setIntegral_inner_le_cellVecL2Norm {s : Set (Euc d)} {F G : Euc d → Euc d}
    (hF : MemLp F 2 (volume.restrict s)) (hG : MemLp G 2 (volume.restrict s)) :
    |∫ x in s, ⟪F x, G x⟫_ℝ ∂volume| ≤ cellVecL2Norm s F * cellVecL2Norm s G := by
  have hinner : ⟪hF.toLp F, hG.toLp G⟫_ℝ = ∫ x in s, ⟪F x, G x⟫_ℝ ∂volume := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hF.coeFn_toLp.and hG.coeFn_toLp).mono fun _ ⟨h1, h2⟩ => by
      dsimp only; rw [h1, h2])
  rw [← hinner, ← norm_toLp_eq_cellVecL2Norm hF, ← norm_toLp_eq_cellVecL2Norm hG]
  exact abs_real_inner_le_norm _ _
/-- Pointwise domination bound for `cellL2Norm`. -/
theorem cellL2Norm_le_of_ae_abs_le {s : Set (Euc d)} {f g : Euc d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s))
    (hle : ∀ᵐ x ∂volume.restrict s, |f x| ≤ C * |g x|) :
    cellL2Norm s f ≤ C * cellL2Norm s g := by
  have hsq : cellL2NormSq s f ≤ C ^ 2 * cellL2NormSq s g := by
    rw [cellL2NormSq, cellL2NormSq, ← integral_const_mul]
    refine integral_mono_ae hf.integrable_sq (hg.integrable_sq.const_mul (C ^ 2))
      (hle.mono fun x hx => ?_)
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) hx 2
  rw [cellL2Norm, cellL2Norm, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt hsq
/-- Pointwise domination bound for `cellVecL2Norm`. -/
theorem cellVecL2Norm_le_of_ae_norm_le {s : Set (Euc d)} {F G : Euc d → Euc d} {C : ℝ}
    (hC : 0 ≤ C) (hF : MemLp F 2 (volume.restrict s)) (hG : MemLp G 2 (volume.restrict s))
    (hle : ∀ᵐ x ∂volume.restrict s, ‖F x‖ ≤ C * ‖G x‖) :
    cellVecL2Norm s F ≤ C * cellVecL2Norm s G := by
  have hsq : cellVecL2NormSq s F ≤ C ^ 2 * cellVecL2NormSq s G := by
    rw [cellVecL2NormSq, cellVecL2NormSq, ← integral_const_mul]
    refine integral_mono_ae hF.norm.integrable_sq (hG.norm.integrable_sq.const_mul (C ^ 2))
      (hle.mono fun x hx => ?_)
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg (F x)) hx 2
  rw [cellVecL2Norm, cellVecL2Norm, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt hsq
/-- Summing squared scalar cell $L^2(K)$ norms over a mesh recovers $\|w\|_{L^2(\Omega)}^2$. -/
theorem sum_cellL2Norm_sq_eq_norm_sq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (w : L2Scalar d Ω) : ∑ K : ι, cellL2Norm (mesh.cell K) w ^ 2 = ‖w‖ ^ 2 := by
  simp only [cellL2Norm_sq, cellL2NormSq]
  have hsq : ∫ x, ‖w x‖ ^ 2 ∂(domainMeasure Ω) = ∫ x, w x ^ 2 ∂(domainMeasure Ω) :=
    integral_congr_ae (Eventually.of_forall fun _ => by simp [Real.norm_eq_abs])
  rw [← Lp.integral_norm_sq_eq_norm_sq w, hsq]
  exact (mesh.integral_eq_sum_cells (Lp.memLp w).integrable_sq).symm
/-- Summing squared vector cell $L^2(K)$ norms over a mesh recovers $\|W\|_{L^2(\Omega)}^2$. -/
theorem sum_cellVecL2Norm_sq_eq_norm_sq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (W : L2Vec d Ω) : ∑ K : ι, cellVecL2Norm (mesh.cell K) W ^ 2 = ‖W‖ ^ 2 := by
  simp only [cellVecL2Norm_sq, cellVecL2NormSq]; rw [← Lp.integral_norm_sq_eq_norm_sq W]
  exact (mesh.integral_eq_sum_cells (Lp.memLp W).norm.integrable_sq).symm
/-- Squared local step-$k$ energy norm on element $K \in \mathcal{Z}_h$. -/
def localEnergyNormSq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (K : ι) (v : H01 d Ω) : ℝ :=
  ∫ x in (mesh.cell K : Set (Euc d)), (1 - c.τ * c.r x) * (h01ValueL v x) ^ 2 ∂volume +
    c.τ * ∫ x in (mesh.cell K : Set (Euc d)),
      ⟪matVec (c.g x) (h01GradL v x), h01GradL v x⟫_ℝ ∂volume
/-- Definitional unfolding of `localEnergyNormSq`. -/
lemma localEnergyNormSq_def {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (K : ι) (v : H01 d Ω) : localEnergyNormSq mesh c K v =
    ∫ x in (mesh.cell K : Set (Euc d)), (1 - c.τ * c.r x) * (h01ValueL v x) ^ 2 ∂volume +
      c.τ * ∫ x in (mesh.cell K : Set (Euc d)),
        ⟪matVec (c.g x) (h01GradL v x), h01GradL v x⟫_ℝ ∂volume := by rfl
/-- Local step-$k$ energy norm $\vertiii{v}_{K, k} := (\vertiii{v}_{K, k}^2)^{1/2}$. -/
def localEnergyNorm {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (K : ι) (v : H01 d Ω) : ℝ := Real.sqrt (localEnergyNormSq mesh c K v)
/-- Definitional unfolding of `localEnergyNorm`. -/
lemma localEnergyNorm_def {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (K : ι) (v : H01 d Ω) :
    localEnergyNorm mesh c K v = Real.sqrt (localEnergyNormSq mesh c K v) := by rfl
private lemma integrable_reaction_global (c : StepCoeff d Ω) (v : H01 d Ω) :
    Integrable (fun x => (1 - c.τ * c.r x) * (h01ValueL v x) ^ 2) (domainMeasure Ω) := by
  refine ((Lp.memLp (h01ValueL v)).integrable_sq).bdd_mul (c := 1 + c.τ * c.R_max)
    (aestronglyMeasurable_const.sub (c.r_measurable.const_mul c.τ)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  calc |1 - c.τ * c.r x| ≤ |(1 : ℝ)| + |c.τ * c.r x| := abs_sub _ _
    _ = 1 + c.τ * |c.r x| := by rw [abs_one, abs_mul, abs_of_nonneg c.τ_pos.le]
    _ ≤ 1 + c.τ * c.R_max := by nlinarith [c.r_bound x hx, c.τ_pos.le]
private lemma integrable_diffusion_global (c : StepCoeff d Ω) (v : H01 d Ω) :
    Integrable (fun x => ⟪matVec (c.g x) (h01GradL v x), h01GradL v x⟫_ℝ) (domainMeasure Ω) :=
  (TauCeti.PDE.integrable_energyIntegrand_jetField c.memLp_principal
    (v.toW1p0 : TauCeti.W1p volume Ω 2) (v.toW1p0 : TauCeti.W1p volume Ω 2)).congr
    (Eventually.of_forall fun x => by simp [TauCeti.PDE.energyIntegrand_apply])
/-- Elementwise reaction coercivity $\gamma_k \|v\|_K^2 \le \int_K (1 - \tau_k r^k) v^2$. -/
theorem mul_cellL2Norm_sq_le_reaction_cell {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    c.γ * cellL2Norm (mesh.cell K) (h01ValueL v) ^ 2 ≤
      ∫ x in (mesh.cell K : Set (Euc d)), (1 - c.τ * c.r x) * (h01ValueL v x) ^ 2 ∂volume := by
  rw [cellL2Norm_sq, cellL2NormSq, ← integral_const_mul]
  have hmeas : volume.restrict (mesh.cell K : Set (Euc d)) ≤ domainMeasure Ω :=
    Measure.restrict_mono (mesh.cell_sub K) le_rfl
  refine integral_mono_ae (((Lp.memLp (h01ValueL v)).integrable_sq.mono_measure hmeas).const_mul _)
    ((integrable_reaction_global c v).mono_measure hmeas) ?_
  filter_upwards [c.γ_le_one_sub_τ_mul_r_ae.filter_mono (ae_mono hmeas)] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
/-- Elementwise ellipticity $G_k \|\nabla v\|_K^2 \le \int_K \langle g^k \nabla v, \nabla v
\rangle$. -/
theorem mul_cellVecL2Norm_sq_le_diffusion_cell {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    c.G * cellVecL2Norm (mesh.cell K) (h01GradL v) ^ 2 ≤
      ∫ x in (mesh.cell K : Set (Euc d)),
        ⟪matVec (c.g x) (h01GradL v x), h01GradL v x⟫_ℝ ∂volume := by
  let gv : L2Vec d Ω := h01GradL (d := d) (Ω := Ω) v
  let F : Euc d → Euc d := gv
  have hsq : cellVecL2Norm (mesh.cell K) F ^ 2 =
      ∫ x in (mesh.cell K : Set (Euc d)), ‖F x‖ ^ 2 ∂volume :=
    (cellVecL2Norm_sq (mesh.cell K) F).trans (cellVecL2NormSq_def (mesh.cell K) F)
  have hcmul : c.G * ∫ x in (mesh.cell K : Set (Euc d)), ‖F x‖ ^ 2 ∂volume =
      ∫ x in (mesh.cell K : Set (Euc d)), c.G * ‖F x‖ ^ 2 ∂volume :=
    (integral_const_mul c.G (fun x => ‖F x‖ ^ 2)).symm
  have hmeas : volume.restrict (mesh.cell K : Set (Euc d)) ≤ domainMeasure Ω :=
    Measure.restrict_mono (mesh.cell_sub K) le_rfl
  have hint_lhs : Integrable (fun x => c.G * ‖F x‖ ^ 2)
      (volume.restrict (mesh.cell K : Set (Euc d))) :=
    ((Lp.memLp gv).norm.integrable_sq.mono_measure hmeas).const_mul c.G
  have hint_rhs : Integrable (fun x => ⟪matVec (c.g x) (F x), F x⟫_ℝ)
      (volume.restrict (mesh.cell K : Set (Euc d))) :=
    (integrable_diffusion_global c v).mono_measure hmeas
  have hmono : ∫ x in (mesh.cell K : Set (Euc d)), c.G * ‖F x‖ ^ 2 ∂volume ≤
      ∫ x in (mesh.cell K : Set (Euc d)), ⟪matVec (c.g x) (F x), F x⟫_ℝ ∂volume := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem (mesh.cell K).isOpen.measurableSet] with x hxK
    have hdot := inner_matVec_eq_dotProduct (c.g x) (F x) (F x)
    exact (c.g_elliptic x (mesh.cell_sub K hxK) (F x)).trans_eq hdot.symm
  exact ((congrArg (c.G * ·) hsq).trans hcmul).trans_le hmono
/-- Combined elementwise coercivity bound for `localEnergyNormSq`. -/
theorem coercivity_localEnergyNormSq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    c.γ * cellL2Norm (mesh.cell K) (h01ValueL v) ^ 2 +
      c.τ * c.G * cellVecL2Norm (mesh.cell K) (h01GradL v) ^ 2 ≤ localEnergyNormSq mesh c K v := by
  have h1 := mul_cellL2Norm_sq_le_reaction_cell mesh c K v
  have h2 := mul_le_mul_of_nonneg_left
    (mul_cellVecL2Norm_sq_le_diffusion_cell mesh c K v) c.τ_pos.le
  have hmul : c.τ * c.G * cellVecL2Norm (mesh.cell K) (h01GradL v) ^ 2 =
      c.τ * (c.G * cellVecL2Norm (mesh.cell K) (h01GradL v) ^ 2) := mul_assoc c.τ c.G _
  exact (add_le_add h1 (hmul.trans_le h2)).trans_eq (localEnergyNormSq_def mesh c K v).symm
/-- Non-negativity of `localEnergyNormSq`. -/
lemma localEnergyNormSq_nonneg {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) : 0 ≤ localEnergyNormSq mesh c K v := by
  refine le_trans ?_ (coercivity_localEnergyNormSq mesh c K v)
  have := c.γ_pos'.le; have := c.τ_pos.le; have := c.G_pos.le; positivity
/-- Non-negativity of `localEnergyNorm`. -/
lemma localEnergyNorm_nonneg {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) : 0 ≤ localEnergyNorm mesh c K v :=
  Real.sqrt_nonneg _
/-- Squaring `localEnergyNorm` recovers `localEnergyNormSq`. -/
@[simp, grind =] lemma localEnergyNorm_sq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    localEnergyNorm mesh c K v ^ 2 = localEnergyNormSq mesh c K v :=
  Real.sq_sqrt (localEnergyNormSq_nonneg mesh c K v)
/-- Local $L^2(K)$ mass bound $\gamma_k \|v\|_K^2 \le \vertiii{v}_{K, k}^2$. -/
theorem mul_cellL2Norm_sq_le_localEnergyNorm_sq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    c.γ * cellL2Norm (mesh.cell K) (h01ValueL v) ^ 2 ≤ localEnergyNorm mesh c K v ^ 2 := by
  rw [localEnergyNorm_sq]
  have hnn : 0 ≤ c.τ * c.G * cellVecL2Norm (mesh.cell K) (h01GradL v) ^ 2 := by
    have := c.τ_pos.le; have := c.G_pos.le; positivity
  linarith [coercivity_localEnergyNormSq mesh c K v]
/-- Local gradient bound $\tau_k G_k \|\nabla v\|_K^2 \le \vertiii{v}_{K, k}^2$. -/
theorem mul_cellVecL2Norm_sq_le_localEnergyNorm_sq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    c.τ * c.G * cellVecL2Norm (mesh.cell K) (h01GradL v) ^ 2 ≤ localEnergyNorm mesh c K v ^ 2 := by
  rw [localEnergyNorm_sq]
  linarith [coercivity_localEnergyNormSq mesh c K v,
    mul_nonneg c.γ_pos'.le (sq_nonneg (cellL2Norm (mesh.cell K) (h01ValueL v)))]
/-- Square-root local $L^2(K)$ value bound $\|v\|_K \le \gamma_k^{-1/2} \vertiii{v}_{K, k}$. -/
theorem cellL2Norm_le_inv_sqrt_γ_mul_localEnergyNorm {ι : Type*} [Fintype ι]
    (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    cellL2Norm (mesh.cell K) (h01ValueL v) ≤
      (1 / Real.sqrt c.γ) * localEnergyNorm mesh c K v := by
  rw [one_div_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr c.γ_pos'),
    ← Real.sqrt_sq (cellL2Norm_nonneg _ _), ← Real.sqrt_mul c.γ_pos'.le,
    ← Real.sqrt_sq (localEnergyNorm_nonneg mesh c K v)]
  exact Real.sqrt_le_sqrt (mul_cellL2Norm_sq_le_localEnergyNorm_sq mesh c K v)
/-- Square-root local gradient bound $\|\nabla v\|_K \le (\tau_k G_k)^{-1/2} \vertiii{v}_{K, k}$. -/
theorem cellVecL2Norm_grad_le_inv_sqrt_τG_mul_localEnergyNorm {ι : Type*} [Fintype ι]
    (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (K : ι) (v : H01 d Ω) :
    cellVecL2Norm (mesh.cell K) (h01GradL v) ≤
      (1 / Real.sqrt (c.τ * c.G)) * localEnergyNorm mesh c K v := by
  have hτG : 0 < c.τ * c.G := mul_pos c.τ_pos c.G_pos
  rw [one_div_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hτG),
    ← Real.sqrt_sq (cellVecL2Norm_nonneg _ _), ← Real.sqrt_mul hτG.le,
    ← Real.sqrt_sq (localEnergyNorm_nonneg mesh c K v)]
  exact Real.sqrt_le_sqrt (mul_cellVecL2Norm_sq_le_localEnergyNorm_sq mesh c K v)
private lemma sum_localEnergyNorm_sq_helper {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (w : L2Scalar d Ω) (W : L2Vec d Ω)
    (hw : Integrable (fun x => (1 - c.τ * c.r x) * (w x) ^ 2) (domainMeasure Ω))
    (hW : Integrable (fun x => ⟪matVec (c.g x) (W x), W x⟫_ℝ) (domainMeasure Ω)) :
    ∑ K : ι, (∫ x in (mesh.cell K : Set (Euc d)), (1 - c.τ * c.r x) * (w x) ^ 2 ∂volume +
        c.τ * ∫ x in (mesh.cell K : Set (Euc d)), ⟪matVec (c.g x) (W x), W x⟫_ℝ ∂volume) =
      ∫ x, (1 - c.τ * c.r x) * (w x * w x) ∂(domainMeasure Ω) +
        c.τ * ∫ x, ⟪matVec (c.g x) (W x), W x⟫_ℝ ∂(domainMeasure Ω) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← mesh.integral_eq_sum_cells hw,
    ← mesh.integral_eq_sum_cells hW]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [sq])
/-- **Elementwise decomposition of the global energy norm**:
$\sum_{K \in \mathcal{Z}_h} \vertiii{v}_{K, k}^2 = \vertiii{v}_k^2$. -/
theorem sum_localEnergyNorm_sq_eq_energyNorm_sq {ι : Type*} [Fintype ι] (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (v : H01 d Ω) :
    ∑ K : ι, localEnergyNorm mesh c K v ^ 2 = energyNorm c v ^ 2 := by
  have h1 : ∑ K : ι, localEnergyNorm mesh c K v ^ 2 =
      ∑ K : ι, localEnergyNormSq mesh c K v :=
    Finset.sum_congr rfl fun K _ => localEnergyNorm_sq mesh c K v
  have h2 : ∑ K : ι, localEnergyNormSq mesh c K v =
      ∑ K : ι, (∫ x in (mesh.cell K : Set (Euc d)),
          (1 - c.τ * c.r x) * (h01ValueL v x) ^ 2 ∂volume +
        c.τ * ∫ x in (mesh.cell K : Set (Euc d)),
          ⟪matVec (c.g x) (h01GradL v x), h01GradL v x⟫_ℝ ∂volume) :=
    Finset.sum_congr rfl fun K _ => localEnergyNormSq_def mesh c K v
  have h3 := sum_localEnergyNorm_sq_helper mesh c (h01ValueL v) (h01GradL v)
    (integrable_reaction_global c v) (integrable_diffusion_global c v)
  exact h1.trans (h2.trans (h3.trans ((energyInner_def c v v).symm.trans (energyNorm_sq c v).symm)))

/-! ### 4. Elementwise convex Poincaré–Friedrichs inequality (`\label{ineq}`) -/
private lemma cellL2Norm_sub_setAverage_le_of_w1p {U : Opens (Euc d)}
    (hU_bdd : IsBounded (U : Set (Euc d))) (hU_conv : Convex ℝ (U : Set (Euc d)))
    (uK : TauCeti.W1p volume U 2) (w : L2Scalar d Ω) (W : L2Vec d Ω)
    (hval : TauCeti.W1p.value uK =ᵐ[volume.restrict (U : Set (Euc d))] w)
    (hgrad : TauCeti.W1p.gradient uK =ᵐ[volume.restrict (U : Set (Euc d))] W) :
    cellL2Norm (U : Set (Euc d)) (fun x => w x - ⨍ y in (U : Set (Euc d)), w y ∂volume) ≤
      (Metric.diam (U : Set (Euc d)) / Real.pi) * cellVecL2Norm (U : Set (Euc d)) W := by
  have hpw := ConvexPoincare.payne_weinberger_w1p_diam hU_bdd hU_conv uK
  rw [average_congr hval] at hpw
  have hLHS : cellL2NormSq (U : Set (Euc d))
      (fun x => w x - ⨍ y in (U : Set (Euc d)), w y ∂volume) =
      ∫ x in (U : Set (Euc d)),
        (TauCeti.W1p.value uK x - ⨍ y in (U : Set (Euc d)), w y ∂volume) ^ 2 ∂volume :=
    integral_congr_ae (hval.symm.mono fun _ hx => congrArg (fun r => (r - _) ^ 2) hx)
  have hRHS : cellVecL2NormSq (U : Set (Euc d)) W =
      ∫ x in (U : Set (Euc d)), ‖TauCeti.W1p.gradient uK x‖ ^ 2 ∂volume :=
    integral_congr_ae (hgrad.symm.mono fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (div_nonneg Metric.diam_nonneg Real.pi_pos.le) (cellVecL2Norm_nonneg _ _)) ?_
  rw [cellL2Norm_sq, mul_pow, cellVecL2Norm_sq, hLHS, hRHS]
  exact hpw
/-- **Elementwise Poincaré–Friedrichs inequality on $H_0^1(\Omega)$** over convex cells:
$\|v - v_K\|_K \le (h_K / \pi) \|\nabla v\|_K$ for every $v \in H_0^1(\Omega)$ and
$K \in \mathcal{Z}_h$, proved via the Payne–Weinberger theorem. -/
theorem cellL2Norm_sub_setAverage_le_elemDiam_div_pi {ι : Type*} [Fintype ι]
    (mesh : ConvexMesh d Ω ι) (K : ι) (v : H01 d Ω) :
    cellL2Norm (mesh.cell K)
        (fun x => h01ValueL v x - ⨍ y in (mesh.cell K : Set (Euc d)), h01ValueL v y ∂volume) ≤
      (mesh.elemDiam K / Real.pi) * cellVecL2Norm (mesh.cell K) (h01GradL v) := by
  let vW : TauCeti.W1p volume Ω 2 := v.toW1p0
  let uK : TauCeti.W1p volume (mesh.cell K) 2 := TauCeti.W1p.restrictL (mesh.cell_le K) vW
  have hval : TauCeti.W1p.value uK =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))] h01ValueL v := by
    rw [h01ValueL_apply]; exact TauCeti.W1p.value_restrictL_ae (mesh.cell_le K) vW
  have hgrad : TauCeti.W1p.gradient uK =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))]
      h01GradL v := by
    rw [h01GradL_apply]; exact TauCeti.W1p.gradient_restrictL_ae (mesh.cell_le K) vW
  exact (cellL2Norm_sub_setAverage_le_of_w1p (mesh.isBounded K) (mesh.convex K) uK
    (h01ValueL v) (h01GradL v) hval hgrad).trans_eq
    (congrArg (fun r => (r / Real.pi) * cellVecL2Norm (mesh.cell K) (h01GradL v))
      (mesh.elemDiam_def K).symm)
end Papers.arxiv_2102_04746
