module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2112_12806.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complete Bounded $C^1$ Path Space for the Delayed Cucker–Smale Mean-Field Limit

Complete metric model `RepPathSpace s T d` for the Cucker–Smale trajectory space over
$(-\infty, T]$ equipped with the full $W^{1,\infty}(-\infty, T]$ metric
$\lVert \gamma_1 - \gamma_2 \rVert_{L^\infty(-\infty, T]} +
\lVert \dot\gamma_1 - \dot\gamma_2 \rVert_{L^\infty(-\infty, T]}$.

Each path is represented directly on $(-\infty, T]$ as a compatible pair
$(x, v) \in C_b((-\infty, T]; \mathbb{R}^d) \times C_b((-\infty, T]; \mathbb{R}^d)$ with
$\lVert v(t) \rVert \le \mathfrak{s}$, $2\mathfrak{s}$-Lipschitz velocity $v$ on all of
$(-\infty, T]$, and $x(t_2) - x(t_1) = \int_{t_1}^{t_2} v(u)\,du$. No asymptotic limit or
velocity decay as $t \to -\infty$ is imposed, so bounded persistent oscillations (witnessed by
`RepPathSpace.sinWitness`) are included.

## Main declarations

* `BoundedPath`: ambient Banach space $C_b((-\infty, T]; \mathbb{R}^d)$ of bounded continuous
  trajectories on $(-\infty, T]$.
* `IsRepPath`, `RepPathSpace`: represented bounded $C^1$ path space equipped with the
  $L^\infty(-\infty, T] + L^\infty(-\infty, T]$ metric, closed embedding into
  `BoundedPath T d × BoundedPath T d`, completeness, Borel σ-algebra, and joint Borel
  measurability of `edist` (`measurable_edist_repPathSpace`).
* `RepPathSpace.pos`, `RepPathSpace.vel`: physical-time path and velocity evaluations,
  regularity/FTC/Lipschitz estimates, `InVelSpace` bridge, stationary paths `RepPathSpace.const`,
  non-constant decaying witness `RepPathSpace.bumpWitness`, persistent oscillating witness
  `RepPathSpace.sinWitness`, time shift `RepPathSpace.shiftTime`, time restriction
  `RepPathSpace.restr` / `RepPathSpace.initRestr`, extension `RepPathSpace.extendFromZero` /
  `RepPathSpace.extendConstVel` / `RepPathSpace.extendConstVelFrom`, exact $L^\infty$ distance
  characterizations, and `ext_of_Iic`.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2.3 (`main.tex` L451–465): (15) (`IsRepPath`, `RepPathSpace`), (16)
  (`RepPathSpace.instMetricSpace`), initial-history restriction (`RepPathSpace.initRestr`).

## Formalization Notes

Under the literal definition (15) and norm (16) in `arXiv:2112.12806` (`main.tex` L451–465,
L1324–1352), the space $\Omega_{\mathfrak{s}}^T$ is neither complete nor separable (see
`Papers/arxiv_2112_12806/PathSpaceErrata.lean`), and Lemmas 10–11 fail because the literal norm
omits $\lVert \dot\gamma \rVert_{L^\infty(-\infty, 0)}$ and (15) restricts $2\mathfrak{s}$-Lipschitz
velocity regularity to $[0, T]$ even though delayed evaluations $t - \tau$ enter $(-\infty, 0)$.
`RepPathSpace` makes the minimal repair forced by completeness and Lemmas 10–11: full
$L^\infty(-\infty, T]$ position-plus-velocity metric and global $2\mathfrak{s}$-Lipschitz velocity
on $(-\infty, T]$, retaining all bounded persistent oscillations as $t \to -\infty$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2112_12806

section RepPathSpace

/-- Bounded continuous maps `(-∞, T] → ℝ^d`, serving as the ambient Banach space for paths and
velocities. -/
abbrev BoundedPath (T : ℝ) (d : ℕ) : Type :=
  BoundedContinuousFunction (Set.Iic T) (EuclideanSpace ℝ (Fin d))

/-- Clamping map `t ↦ ⟨min t T, min_le_right t T⟩ : ℝ → (-∞, T]`. -/
@[expose] def clampIic (T t : ℝ) : Set.Iic T :=
  ⟨min t T, min_le_right t T⟩

@[simp]
lemma clampIic_coe (T t : ℝ) : (clampIic T t : ℝ) = min t T := by
  rfl

lemma clampIic_of_le {T t : ℝ} (ht : t ≤ T) : clampIic T t = ⟨t, ht⟩ :=
  Subtype.ext (min_eq_left ht)

lemma clampIic_of_ge {T t : ℝ} (ht : T ≤ t) : clampIic T t = ⟨T, le_rfl⟩ :=
  Subtype.ext (min_eq_right ht)

@[simp]
lemma clampIic_self (T : ℝ) : clampIic T T = ⟨T, le_rfl⟩ :=
  clampIic_of_le le_rfl

lemma continuous_clampIic (T : ℝ) : Continuous (clampIic T) :=
  (continuous_id.min continuous_const).subtype_mk _

/-- Compatibility predicate defining represented paths
`(x, v) ∈ C_b((-∞, T]; ℝ^d) × C_b((-∞, T]; ℝ^d)` in `RepPathSpace s T d`:
`‖v t‖ ≤ s`, `2s`-Lipschitz continuity of `v` on all of `(-∞, T]`, and the integral relation
`x t₂ - x t₁ = ∫ u in t₁..t₂, v u` for all `t₁, t₂ ≤ T`. -/
def IsRepPath (s T : ℝ) {d : ℕ} (p : BoundedPath T d × BoundedPath T d) : Prop :=
  (∀ t : Set.Iic T, ‖p.2 t‖ ≤ s) ∧
    (∀ t₁ t₂ : Set.Iic T, ‖p.2 t₁ - p.2 t₂‖ ≤ 2 * s * |(t₁ : ℝ) - (t₂ : ℝ)|) ∧
    (∀ t₁ t₂ : Set.Iic T,
      p.1 t₂ - p.1 t₁ = ∫ u in (t₁ : ℝ)..(t₂ : ℝ), p.2 (clampIic T u))

lemma isRepPath_def (s T : ℝ) {d : ℕ} (p : BoundedPath T d × BoundedPath T d) :
    IsRepPath s T p =
      ((∀ t : Set.Iic T, ‖p.2 t‖ ≤ s) ∧
        (∀ t₁ t₂ : Set.Iic T, ‖p.2 t₁ - p.2 t₂‖ ≤ 2 * s * |(t₁ : ℝ) - (t₂ : ℝ)|) ∧
        (∀ t₁ t₂ : Set.Iic T,
          p.1 t₂ - p.1 t₁ = ∫ u in (t₁ : ℝ)..(t₂ : ℝ), p.2 (clampIic T u))) := by
  rfl

@[grind =]
lemma isRepPath_iff (s T : ℝ) {d : ℕ} (p : BoundedPath T d × BoundedPath T d) :
    IsRepPath s T p ↔
      (∀ t : Set.Iic T, ‖p.2 t‖ ≤ s) ∧
        (∀ t₁ t₂ : Set.Iic T, ‖p.2 t₁ - p.2 t₂‖ ≤ 2 * s * |(t₁ : ℝ) - (t₂ : ℝ)|) ∧
        (∀ t₁ t₂ : Set.Iic T,
          p.1 t₂ - p.1 t₁ = ∫ u in (t₁ : ℝ)..(t₂ : ℝ), p.2 (clampIic T u)) := by
  rfl

/-- Represented bounded $C^1$ path space over `(-∞, T]`, defined as the subtype of pairs
`(posMap, velMap) ∈ BoundedPath T d × BoundedPath T d` satisfying `IsRepPath s T`. -/
@[expose] def RepPathSpace (s T : ℝ) (d : ℕ) : Type :=
  { p : BoundedPath T d × BoundedPath T d // IsRepPath s T p }

namespace RepPathSpace

/-- Bounded continuous position component `x ∈ C_b((-∞, T]; ℝ^d)` of a represented path. -/
@[expose] def posMap {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : BoundedPath T d :=
  γ.1.1

/-- Bounded continuous velocity component `v ∈ C_b((-∞, T]; ℝ^d)` of a represented path. -/
@[expose] def velMap {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : BoundedPath T d :=
  γ.1.2

/-- Construct an element of `RepPathSpace s T d` from position and velocity maps on `(-∞, T]`
satisfying `IsRepPath s T`. -/
@[expose] def mk {s T : ℝ} {d : ℕ} (posMap velMap : BoundedPath T d)
    (h : IsRepPath s T (posMap, velMap)) : RepPathSpace s T d :=
  ⟨(posMap, velMap), h⟩

@[simp]
lemma posMap_mk {s T : ℝ} {d : ℕ} (posMap velMap : BoundedPath T d)
    (h : IsRepPath s T (posMap, velMap)) : (mk posMap velMap h).posMap = posMap := by
  rfl

@[simp]
lemma velMap_mk {s T : ℝ} {d : ℕ} (posMap velMap : BoundedPath T d)
    (h : IsRepPath s T (posMap, velMap)) : (mk posMap velMap h).velMap = velMap := by
  rfl

/-- Two represented paths are equal when their position and velocity maps on `(-∞, T]` agree. -/
@[ext]
lemma ext {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d}
    (hpos : γ.posMap = ξ.posMap) (hvel : γ.velMap = ξ.velMap) : γ = ξ :=
  Subtype.ext (Prod.ext hpos hvel)

lemma isRepPath {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    IsRepPath s T (γ.posMap, γ.velMap) :=
  γ.2

/-- Metric on `RepPathSpace s T d`: sum of uniform `L^∞((-∞, T])` distances of positions and
velocities. -/
noncomputable instance instMetricSpace (s T : ℝ) (d : ℕ) : MetricSpace (RepPathSpace s T d) where
  dist γ ξ := dist γ.posMap ξ.posMap + dist γ.velMap ξ.velMap
  dist_self γ := by simp
  dist_comm γ ξ := by simp only [dist_comm]
  dist_triangle γ ξ η := by
    calc
      dist γ.posMap η.posMap + dist γ.velMap η.velMap
          ≤ (dist γ.posMap ξ.posMap + dist ξ.posMap η.posMap) +
              (dist γ.velMap ξ.velMap + dist ξ.velMap η.velMap) :=
            add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ = (dist γ.posMap ξ.posMap + dist γ.velMap ξ.velMap) +
            (dist ξ.posMap η.posMap + dist ξ.velMap η.velMap) := by ring
  edist γ ξ := edist γ.posMap ξ.posMap + edist γ.velMap ξ.velMap
  edist_dist γ ξ := by
    simp only [edist_dist, ENNReal.ofReal_add dist_nonneg dist_nonneg]
  eq_of_dist_eq_zero {γ ξ} h := by
    have hpos : dist γ.posMap ξ.posMap = 0 :=
      le_antisymm (by linarith [dist_nonneg (x := γ.velMap) (y := ξ.velMap)]) dist_nonneg
    have hvel : dist γ.velMap ξ.velMap = 0 :=
      le_antisymm (by linarith [dist_nonneg (x := γ.posMap) (y := ξ.posMap)]) dist_nonneg
    exact RepPathSpace.ext (eq_of_dist_eq_zero hpos) (eq_of_dist_eq_zero hvel)

@[simp]
lemma dist_eq {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) :
    dist γ ξ = dist γ.posMap ξ.posMap + dist γ.velMap ξ.velMap := by
  rfl

@[simp]
lemma edist_eq {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) :
    edist γ ξ = edist γ.posMap ξ.posMap + edist γ.velMap ξ.velMap := by
  rfl

private lemma continuous_eval_boundedPath {T : ℝ} {d : ℕ} (t : Set.Iic T) :
    Continuous (fun q : BoundedPath T d ↦ q t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun q₁ q₂ ↦ by
    simpa only [NNReal.coe_one, one_mul] using
      BoundedContinuousFunction.dist_coe_le_dist (f := q₁) (g := q₂) t).continuous

private lemma continuous_intervalIntegral_clampIic (T a b : ℝ) (d : ℕ) :
    Continuous (fun q : BoundedPath T d ↦ ∫ u in a..b, q (clampIic T u)) := by
  refine (LipschitzWith.of_dist_le_mul (K := (|b - a|).toNNReal) fun q₁ q₂ ↦ ?_).continuous
  rw [dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg _)]
  have h1 : IntervalIntegrable (fun u ↦ q₁ (clampIic T u)) volume a b :=
    (q₁.continuous.comp (continuous_clampIic T)).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun u ↦ q₂ (clampIic T u)) volume a b :=
    (q₂.continuous.comp (continuous_clampIic T)).intervalIntegrable a b
  rw [← intervalIntegral.integral_sub h1 h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := dist q₁ q₂) fun u _ ↦ ?_).trans
    (by rw [mul_comm])
  simpa only [dist_eq_norm] using
    BoundedContinuousFunction.dist_coe_le_dist (f := q₁) (g := q₂) (clampIic T u)

/-- The compatibility predicate `IsRepPath s T` cuts out a closed subset of
`BoundedPath T d × BoundedPath T d`. -/
lemma isClosed_isRepPath (s T : ℝ) (d : ℕ) :
    IsClosed { p : BoundedPath T d × BoundedPath T d | IsRepPath s T p } := by
  have hc1 : IsClosed { p : BoundedPath T d × BoundedPath T d |
      ∀ t : Set.Iic T, ‖p.2 t‖ ≤ s } := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_le
      ((continuous_eval_boundedPath t).comp continuous_snd).norm continuous_const
  have hc2 : IsClosed { p : BoundedPath T d × BoundedPath T d |
      ∀ t₁ t₂ : Set.Iic T, ‖p.2 t₁ - p.2 t₂‖ ≤ 2 * s * |(t₁ : ℝ) - (t₂ : ℝ)| } := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ isClosed_le ?_ continuous_const
    exact (((continuous_eval_boundedPath t₁).comp continuous_snd).sub
      ((continuous_eval_boundedPath t₂).comp continuous_snd)).norm
  have hc3 : IsClosed { p : BoundedPath T d × BoundedPath T d |
      ∀ t₁ t₂ : Set.Iic T,
        p.1 t₂ - p.1 t₁ = ∫ u in (t₁ : ℝ)..(t₂ : ℝ), p.2 (clampIic T u) } := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ ?_
    exact isClosed_eq
      (((continuous_eval_boundedPath t₂).comp continuous_fst).sub
        ((continuous_eval_boundedPath t₁).comp continuous_fst))
      ((continuous_intervalIntegral_clampIic T t₁ t₂ d).comp continuous_snd)
  exact hc1.inter (hc2.inter hc3)

private lemma isUniformInducing_val (s T : ℝ) (d : ℕ) :
    IsUniformInducing (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) := by
  let f : RepPathSpace s T d → BoundedPath T d × BoundedPath T d := fun γ ↦ (γ.posMap, γ.velMap)
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_eq]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  refine ⟨le_antisymm ?_ hf_lip.uniformContinuous.le_comap⟩
  intro S hS
  obtain ⟨ε, hε, hSε⟩ := Metric.mem_uniformity_dist.mp hS
  refine Filter.mem_comap.mpr ⟨{ p | dist p.1 p.2 < ε / 2 },
    Metric.dist_mem_uniformity (half_pos hε), ?_⟩
  rintro ⟨γ, ξ⟩ hlt
  apply hSε
  have hbound : dist γ ξ ≤ 2 * dist (f γ) (f ξ) := by
    rw [dist_eq, Prod.dist_eq]
    linarith [le_max_left (dist γ.posMap ξ.posMap) (dist γ.velMap ξ.velMap),
      le_max_right (dist γ.posMap ξ.posMap) (dist γ.velMap ξ.velMap)]
  exact hbound.trans_lt (by linarith [show dist (f γ) (f ξ) < ε / 2 from hlt])

private lemma range_val (s T : ℝ) (d : ℕ) :
    Set.range (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) =
      { p : BoundedPath T d × BoundedPath T d | IsRepPath s T p } := by
  ext p
  exact ⟨fun ⟨γ, h⟩ ↦ h ▸ γ.isRepPath, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

/-- The canonical embedding
`(posMap, velMap) : RepPathSpace s T d → BoundedPath T d × BoundedPath T d` is a closed
topological embedding. -/
lemma isClosedEmbedding_val (s T : ℝ) (d : ℕ) :
    IsClosedEmbedding (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) := by
  have hinj : Function.Injective (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) :=
    fun γ ξ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨⟨(isUniformInducing_val s T d).isInducing, hinj⟩, ?_⟩
  rw [range_val]
  exact isClosed_isRepPath s T d

/-- `RepPathSpace s T d` is a complete metric space. -/
instance instCompleteSpace (s T : ℝ) (d : ℕ) : CompleteSpace (RepPathSpace s T d) := by
  rw [completeSpace_iff_isComplete_range (isUniformInducing_val s T d), range_val]
  exact (isClosed_isRepPath s T d).isComplete

/-- Borel measurable space structure on `RepPathSpace s T d`. -/
noncomputable instance instMeasurableSpace (s T : ℝ) (d : ℕ) :
    MeasurableSpace (RepPathSpace s T d) :=
  borel (RepPathSpace s T d)

/-- `RepPathSpace s T d` carries the Borel σ-algebra of its metric topology. -/
instance instBorelSpace (s T : ℝ) (d : ℕ) : BorelSpace (RepPathSpace s T d) :=
  ⟨rfl⟩

end RepPathSpace

end RepPathSpace

section PathEvaluations

namespace RepPathSpace

/-- Physical-time position `γ(t) := γ.posMap (clampIic T t)`. -/
noncomputable def pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  γ.posMap (clampIic T t)

lemma pos_def {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    γ.pos t = γ.posMap (clampIic T t) := by
  rfl

/-- Physical-time velocity `v(t) := γ.velMap (clampIic T t)`. -/
noncomputable def vel {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  γ.velMap (clampIic T t)

lemma vel_def {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    γ.vel t = γ.velMap (clampIic T t) := by
  rfl

lemma pos_of_ge {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t : ℝ} (ht : T ≤ t) :
    γ.pos t = γ.pos T := by
  simp only [pos_def, clampIic_of_ge ht, clampIic_of_ge le_rfl]

lemma vel_of_ge {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t : ℝ} (ht : T ≤ t) :
    γ.vel t = γ.vel T := by
  simp only [vel_def, clampIic_of_ge ht, clampIic_of_ge le_rfl]

lemma continuous_pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : Continuous γ.pos :=
  γ.posMap.continuous.comp (continuous_clampIic T)

lemma continuous_vel {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : Continuous γ.vel :=
  γ.velMap.continuous.comp (continuous_clampIic T)

lemma continuousOn_pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    ContinuousOn γ.pos (Iic T) :=
  γ.continuous_pos.continuousOn

lemma continuousOn_vel {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    ContinuousOn γ.vel (Iic T) :=
  γ.continuous_vel.continuousOn

lemma norm_vel_le {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) : ‖γ.vel t‖ ≤ s :=
  γ.isRepPath.1 (clampIic T t)

lemma nonneg_speed {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : 0 ≤ s :=
  (norm_nonneg _).trans (γ.norm_vel_le T)

lemma norm_vel_sub_le {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ‖γ.vel t₁ - γ.vel t₂‖ ≤ 2 * s * |t₁ - t₂| := by
  have h := γ.isRepPath.2.1 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  simpa only [vel_def, clampIic_of_le ht₁, clampIic_of_le ht₂] using h

lemma pos_sub_eq_integral {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    γ.pos t₂ - γ.pos t₁ = ∫ t in t₁..t₂, γ.vel t := by
  have h := γ.isRepPath.2.2 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  simpa only [pos_def, vel_def, clampIic_of_le ht₁, clampIic_of_le ht₂] using h

lemma norm_pos_sub_le {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ‖γ.pos t₁ - γ.pos t₂‖ ≤ s * |t₁ - t₂| := by
  rw [norm_sub_rev, γ.pos_sub_eq_integral ht₁ ht₂, abs_sub_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (C := s) fun t _ ↦ γ.norm_vel_le t

lemma hasDerivWithinAt_pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t : ℝ} (ht : t ≤ T) :
    HasDerivWithinAt γ.pos (γ.vel t) (Iic T) t := by
  have hint : ∀ u : ℝ, IntervalIntegrable γ.vel volume t u := fun u ↦
    γ.continuous_vel.intervalIntegrable t u
  have h1 := intervalIntegral.integral_hasDerivAt_right (hint t)
    (γ.continuous_vel.stronglyMeasurableAtFilter volume (𝓝 t)) γ.continuous_vel.continuousAt
  have hderiv : HasDerivAt (fun u ↦ γ.pos t + ∫ r in t..u, γ.vel r) (γ.vel t) t :=
    h1.const_add (γ.pos t)
  refine hderiv.hasDerivWithinAt.congr (fun u hu ↦ ?_) (by simp)
  rw [← γ.pos_sub_eq_integral ht hu, add_sub_cancel]

lemma hasDerivWithinAt_pos_Icc {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt γ.pos (γ.vel t) (Icc 0 T) t :=
  (γ.hasDerivWithinAt_pos ht.2).mono Icc_subset_Iic_self

/-- Any finite family of represented paths yields a velocity profile in `InVelSpace s T`. -/
lemma vel_mem_inVelSpace {s T : ℝ} {d N : ℕ} (γ : Fin N → RepPathSpace s T d) :
    InVelSpace s T (fun i ↦ (γ i).vel) :=
  (inVelSpace_iff s T _).mpr ⟨fun i ↦ (γ i).continuousOn_vel, fun i t _ ↦ (γ i).norm_vel_le t⟩

lemma lipschitzWith_pos_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    LipschitzWith 1 (fun γ : RepPathSpace s T d ↦ γ.pos t) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := γ.posMap) (g := ξ.posMap)
      (clampIic T t)).trans (le_add_of_nonneg_right dist_nonneg)

lemma lipschitzWith_vel_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    LipschitzWith 1 (fun γ : RepPathSpace s T d ↦ γ.vel t) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := γ.velMap) (g := ξ.velMap)
      (clampIic T t)).trans (le_add_of_nonneg_left dist_nonneg)

lemma continuous_pos_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    Continuous (fun γ : RepPathSpace s T d ↦ γ.pos t) :=
  (lipschitzWith_pos_apply t).continuous

lemma continuous_vel_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    Continuous (fun γ : RepPathSpace s T d ↦ γ.vel t) :=
  (lipschitzWith_vel_apply t).continuous

private def ratPt (T : ℝ) (q : ℚ) : Set.Iic T :=
  ⟨T - |(q : ℝ)|, Set.mem_Iic.mpr (sub_le_self T (abs_nonneg (q : ℝ)))⟩

/-- Distance characterization of `BoundedPath T d` via the countable dense subset
`{T - |q| | q : ℚ}` of `(-∞, T]`. -/
private lemma edist_boundedPath_eq_iSup_rat {T : ℝ} {d : ℕ} (f g : BoundedPath T d) :
    edist f g = ⨆ q : ℚ, edist (f (ratPt T q)) (g (ratPt T q)) := by
  refine le_antisymm ?_ (iSup_le fun q ↦ ?_)
  · rw [edist_dist]
    set S : ℝ≥0∞ := ⨆ q : ℚ, edist (f (ratPt T q)) (g (ratPt T q))
    have hS_ne_top : S ≠ ⊤ := by
      refine ne_top_of_le_ne_top (edist_ne_top f g) (iSup_le fun q ↦ ?_)
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist _)
    rw [← ENNReal.ofReal_toReal hS_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [BoundedContinuousFunction.dist_le ENNReal.toReal_nonneg]
    intro t
    have hdiff_nn : 0 ≤ T - (t : ℝ) := sub_nonneg.mpr t.2
    have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ)) := Rat.denseRange_cast
    have hmem : T - (t : ℝ) ∈ closure (Set.range (fun q : ℚ ↦ (q : ℝ))) := hdense _
    obtain ⟨u, hu⟩ := mem_closure_iff_seq_limit.mp hmem
    choose q hq using hu.1
    have hq_tendsto : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 (T - (t : ℝ))) := by
      simpa only [hq] using hu.2
    have hpt_tendsto : Tendsto (fun n ↦ ratPt T (q n)) atTop (𝓝 t) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n ↦ T - |(q n : ℝ)|) atTop (𝓝 (T - |T - (t : ℝ)|)) :=
        tendsto_const_nhds.sub hq_tendsto.abs
      rwa [abs_of_nonneg hdiff_nn, sub_sub_cancel] at h1
    have hdist_tendsto : Tendsto (fun n ↦ dist (f (ratPt T (q n))) (g (ratPt T (q n))))
        atTop (𝓝 (dist (f t) (g t))) :=
      (f.continuous.tendsto t |>.comp hpt_tendsto).dist
        (g.continuous.tendsto t |>.comp hpt_tendsto)
    refine le_of_tendsto hdist_tendsto (Eventually.of_forall fun n ↦ ?_)
    have hle : edist (f (ratPt T (q n))) (g (ratPt T (q n))) ≤ S :=
      le_iSup (fun r : ℚ ↦ edist (f (ratPt T r)) (g (ratPt T r))) (q n)
    have hle' := ENNReal.toReal_mono hS_ne_top hle
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hle'
  · rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist _)

/-- Stationary path with constant position `x₀` and identically zero velocity. -/
noncomputable def const {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (x₀ : EuclideanSpace ℝ (Fin d)) :
    RepPathSpace s T d :=
  mk (BoundedContinuousFunction.const _ x₀) 0 <| by
    refine ⟨fun _ ↦ by simpa using hs, fun _ _ ↦ ?_, fun _ _ ↦ by simp⟩
    simpa only [FunLike.coe_zero, Pi.zero_apply, sub_self, norm_zero] using
      mul_nonneg (mul_nonneg zero_le_two hs) (abs_nonneg _)

@[simp]
lemma const_pos {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (const (T := T) hs x₀).pos t = x₀ := by
  rfl

@[simp]
lemma const_vel {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (const (T := T) hs x₀).vel t = 0 := by
  rfl

/-- `RepPathSpace s T d` is nonempty whenever the speed bound `s ≥ 0`. -/
lemma nonempty_of_nonneg {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) : Nonempty (RepPathSpace s T d) :=
  ⟨const hs 0⟩

/-- Explicit non-constant represented path witness in `RepPathSpace s T d` for `s > 0` and
`d > 0`, given in physical time by `pos t = s * (1 + T - t)⁻¹ • e₀` and
`vel t = s * (1 + T - t)⁻² • e₀` for `t ≤ T`. -/
noncomputable def bumpWitness {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    RepPathSpace s T d :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hden_pos : ∀ t : Set.Iic T, 0 < 1 + (T - (t : ℝ)) := fun t ↦ by
    have ht : (t : ℝ) ≤ T := t.2; linarith
  have hden_ge : ∀ t : Set.Iic T, 1 ≤ 1 + (T - (t : ℝ)) := fun t ↦ by
    have ht : (t : ℝ) ≤ T := t.2; linarith
  let xM : BoundedPath T d := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic T ↦ (s * (1 + (T - (t : ℝ)))⁻¹) • e₀)
    (by
      have hne : ∀ t : Set.Iic T, 1 + (T - (t : ℝ)) ≠ 0 := fun t ↦ (hden_pos t).ne'
      have hc : Continuous (fun t : Set.Iic T ↦ 1 + (T - (t : ℝ))) :=
        continuous_const.add (continuous_const.sub continuous_subtype_val)
      exact (continuous_const.mul (hc.inv₀ hne)).smul continuous_const)
    s
    (fun t ↦ by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hs.le (inv_nonneg.mpr (hden_pos t).le))]
      exact mul_le_of_le_one_right hs.le (inv_le_one_of_one_le₀ (hden_ge t)))
  let vM : BoundedPath T d := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic T ↦ (s * ((1 + (T - (t : ℝ)))⁻¹) ^ 2) • e₀)
    (by
      have hne : ∀ t : Set.Iic T, 1 + (T - (t : ℝ)) ≠ 0 := fun t ↦ (hden_pos t).ne'
      have hc : Continuous (fun t : Set.Iic T ↦ 1 + (T - (t : ℝ))) :=
        continuous_const.add (continuous_const.sub continuous_subtype_val)
      exact (continuous_const.mul ((hc.inv₀ hne).pow 2)).smul continuous_const)
    s
    (fun t ↦ by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hs.le (sq_nonneg _))]
      have hle : (1 + (T - (t : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hden_ge t)
      have hnn : 0 ≤ (1 + (T - (t : ℝ)))⁻¹ := inv_nonneg.mpr (hden_pos t).le
      exact mul_le_of_le_one_right hs.le (by nlinarith))
  mk xM vM <| by
    refine ⟨fun t ↦ ?_, fun t₁ t₂ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · dsimp only [vM, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hs.le (sq_nonneg _))]
      have hle : (1 + (T - (t : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hden_ge t)
      have hnn : 0 ≤ (1 + (T - (t : ℝ)))⁻¹ := inv_nonneg.mpr (hden_pos t).le
      exact mul_le_of_le_one_right hs.le (by nlinarith)
    · dsimp only [vM, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
      set u₁ := (1 + (T - (t₁ : ℝ)))⁻¹
      set u₂ := (1 + (T - (t₂ : ℝ)))⁻¹
      have hu₁_pos : 0 < u₁ := inv_pos.mpr (hden_pos t₁)
      have hu₂_pos : 0 < u₂ := inv_pos.mpr (hden_pos t₂)
      have hu₁_le : u₁ ≤ 1 := inv_le_one_of_one_le₀ (hden_ge t₁)
      have hu₂_le : u₂ ≤ 1 := inv_le_one_of_one_le₀ (hden_ge t₂)
      have hsub_u : |u₁ - u₂| ≤ |(t₁ : ℝ) - (t₂ : ℝ)| := by
        have h1 : u₁ - u₂ = ((t₁ : ℝ) - (t₂ : ℝ)) * (u₁ * u₂) := by
          dsimp only [u₁, u₂]
          field_simp [(hden_pos t₁).ne', (hden_pos t₂).ne']
          ring
        rw [h1, abs_mul, abs_of_pos (mul_pos hu₁_pos hu₂_pos)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)
      have hsq : |u₁ ^ 2 - u₂ ^ 2| ≤ 2 * |u₁ - u₂| := by
        rw [show u₁ ^ 2 - u₂ ^ 2 = (u₁ + u₂) * (u₁ - u₂) by ring, abs_mul,
          abs_of_pos (add_pos hu₁_pos hu₂_pos)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      rw [show s * u₁ ^ 2 - s * u₂ ^ 2 = s * (u₁ ^ 2 - u₂ ^ 2) by ring, abs_mul, abs_of_pos hs]
      calc
        s * |u₁ ^ 2 - u₂ ^ 2| ≤ s * (2 * |u₁ - u₂|) := mul_le_mul_of_nonneg_left hsq hs.le
        _ ≤ s * (2 * |(t₁ : ℝ) - (t₂ : ℝ)|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_u zero_le_two) hs.le
        _ = 2 * s * |(t₁ : ℝ) - (t₂ : ℝ)| := by ring
    · let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (s * (1 + (T - t))⁻¹) • e₀
      have hsub : uIcc (t₁ : ℝ) (t₂ : ℝ) ⊆ Iic T := fun t ht ↦ by
        rcases mem_uIcc.mp ht with ⟨_, h⟩ | ⟨_, h⟩
        · exact h.trans t₂.2
        · exact h.trans t₁.2
      have hder : ∀ t ∈ uIcc (t₁ : ℝ) (t₂ : ℝ), HasDerivAt f (vM (clampIic T t)) t := fun t ht ↦ by
        have htT : t ≤ T := hsub ht
        have hpos : 0 < 1 + (T - t) := by linarith
        have hd_aff : HasDerivAt (fun x ↦ 1 + (T - x)) (-1) t := by
          simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_add 1
        have hd_sc : HasDerivAt (fun x ↦ s * (1 + (T - x))⁻¹)
            (s * ((1 + (T - t))⁻¹ ^ 2)) t := by
          have hd := ((hasDerivAt_inv hpos.ne').comp t hd_aff).const_mul s
          exact hd.congr_deriv (by rw [inv_pow]; ring)
        simpa [f, vM, clampIic_of_le htT] using hd_sc.smul_const e₀
      have hint : IntervalIntegrable (fun t ↦ vM (clampIic T t)) volume (t₁ : ℝ) (t₂ : ℝ) :=
        (vM.continuous.comp (continuous_clampIic T)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
      rfl

lemma bumpWitness_nonconst {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    (bumpWitness (T := T) hs hd).pos T ≠ (bumpWitness (T := T) hs hd).pos (T - 1) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  have h1 : (bumpWitness (T := T) hs hd).pos T =
      s • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
    rw [pos_def, clampIic_of_le le_rfl]
    change (s * (1 + (T - T))⁻¹) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) = _
    congr 1; ring
  have h2 : (bumpWitness (T := T) hs hd).pos (T - 1) =
      (s / 2) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
    have hle : T - 1 ≤ T := by linarith
    rw [pos_def, clampIic_of_le hle]
    change (s * (1 + (T - (T - 1)))⁻¹) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) = _
    congr 1; ring
  rw [h1, h2, PiLp.smul_apply, PiLp.smul_apply, PiLp.single_eq_same] at h0
  simp only [smul_eq_mul, mul_one] at h0
  linarith

private lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cos)
    (f' := fun x ↦ -Real.sin x) (s := Set.univ) (C := 1)
    (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using hlip

/-- Explicit bounded persistent oscillating trajectory witness in `RepPathSpace s T d` for `s > 0`
and `d > 0`, given on `(-∞, T]` by `pos t = ((s / 2) * sin t) • e₀` and
`vel t = ((s / 2) * cos t) • e₀`. Neither position nor velocity converges as `t → -∞`. -/
noncomputable def sinWitness {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    RepPathSpace s T d :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let xM : BoundedPath T d := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic T ↦ ((s / 2) * Real.sin (t : ℝ)) • e₀)
    ((continuous_const.mul (Real.continuous_sin.comp continuous_subtype_val)).smul continuous_const)
    (s / 2)
    (fun t ↦ by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hs)]
      exact mul_le_of_le_one_right (half_pos hs).le (Real.abs_sin_le_one _))
  let vM : BoundedPath T d := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic T ↦ ((s / 2) * Real.cos (t : ℝ)) • e₀)
    ((continuous_const.mul (Real.continuous_cos.comp continuous_subtype_val)).smul continuous_const)
    (s / 2)
    (fun t ↦ by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hs)]
      exact mul_le_of_le_one_right (half_pos hs).le (Real.abs_cos_le_one _))
  mk xM vM <| by
    refine ⟨fun t ↦ ?_, fun t₁ t₂ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · dsimp only [vM, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hs)]
      have h1 : (s / 2) * |Real.cos (t : ℝ)| ≤ s / 2 :=
        mul_le_of_le_one_right (half_pos hs).le (Real.abs_cos_le_one _)
      linarith
    · dsimp only [vM, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs,
        show (s / 2) * Real.cos (t₁ : ℝ) - (s / 2) * Real.cos (t₂ : ℝ) =
          (s / 2) * (Real.cos (t₁ : ℝ) - Real.cos (t₂ : ℝ)) by ring,
        abs_mul, abs_of_pos (half_pos hs)]
      have hcos := abs_cos_sub_cos_le (t₁ : ℝ) (t₂ : ℝ)
      nlinarith [abs_nonneg ((t₁ : ℝ) - (t₂ : ℝ))]
    · let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ((s / 2) * Real.sin t) • e₀
      have hsub : uIcc (t₁ : ℝ) (t₂ : ℝ) ⊆ Iic T := fun t ht ↦ by
        rcases mem_uIcc.mp ht with ⟨_, h⟩ | ⟨_, h⟩
        · exact h.trans t₂.2
        · exact h.trans t₁.2
      have hder : ∀ t ∈ uIcc (t₁ : ℝ) (t₂ : ℝ), HasDerivAt f (vM (clampIic T t)) t := fun t ht ↦ by
        have htT : t ≤ T := hsub ht
        have hd_sc : HasDerivAt (fun x ↦ (s / 2) * Real.sin x) ((s / 2) * Real.cos t) t :=
          (Real.hasDerivAt_sin t).const_mul (s / 2)
        simpa [f, vM, clampIic_of_le htT] using hd_sc.smul_const e₀
      have hint : IntervalIntegrable (fun t ↦ vM (clampIic T t)) volume (t₁ : ℝ) (t₂ : ℝ) :=
        (vM.continuous.comp (continuous_clampIic T)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
      rfl

lemma sinWitness_pos {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) {t : ℝ} (ht : t ≤ T) :
    (sinWitness (T := T) hs hd).pos t =
      ((s / 2) * Real.sin t) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  rw [pos_def, clampIic_of_le ht]
  rfl

lemma sinWitness_vel {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) {t : ℝ} (ht : t ≤ T) :
    (sinWitness (T := T) hs hd).vel t =
      ((s / 2) * Real.cos t) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  rw [vel_def, clampIic_of_le ht]
  rfl

/-- The velocity of `sinWitness` does not vanish as `t → -∞`, witnessing that `RepPathSpace s T d`
retains bounded persistent oscillations. -/
lemma sinWitness_not_tendsto_vel_zero {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    ¬ Tendsto (sinWitness (T := T) hs hd).vel atBot (𝓝 0) := by
  intro hlim
  have hev := hlim.eventually
    (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (by linarith : 0 < s / 4))
  obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp hev
  obtain ⟨k, hk⟩ := exists_nat_gt (max (-M) (-T) / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_mul : max (-M) (-T) < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp hk
  set t : ℝ := -((k : ℝ) * (2 * Real.pi))
  have htM : t ≤ M := by linarith [le_max_left (-M) (-T)]
  have htT : t ≤ T := by linarith [le_max_right (-M) (-T)]
  have hball : ‖(sinWitness (T := T) hs hd).vel t‖ < s / 4 := by
    simpa [Metric.mem_ball, dist_zero_right] using hM t htM
  rw [sinWitness_vel hs hd htT, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, show t = -((k : ℝ) * (2 * Real.pi)) from rfl, Real.cos_neg,
    Real.cos_nat_mul_two_pi, mul_one, abs_of_pos (half_pos hs)] at hball
  linarith

/-- The position of `sinWitness` has no limit as `t → -∞`. -/
lemma sinWitness_not_tendsto_pos {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    ¬ ∃ L : EuclideanSpace ℝ (Fin d), Tendsto (sinWitness (T := T) hs hd).pos atBot (𝓝 L) := by
  rintro ⟨L, hlim⟩
  have hev := hlim.eventually (Metric.ball_mem_nhds L (by linarith : 0 < s / 4))
  obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp hev
  obtain ⟨k, hk⟩ := exists_nat_gt ((max (-M) (-T) + Real.pi) / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_mul : max (-M) (-T) + Real.pi < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp hk
  set t₁ : ℝ := Real.pi / 2 - (k : ℝ) * (2 * Real.pi)
  set t₂ : ℝ := -Real.pi / 2 - (k : ℝ) * (2 * Real.pi)
  have ht₁M : t₁ ≤ M := by dsimp only [t₁]; linarith [le_max_left (-M) (-T), Real.pi_pos, hk_mul]
  have ht₁T : t₁ ≤ T := by dsimp only [t₁]; linarith [le_max_right (-M) (-T), Real.pi_pos, hk_mul]
  have ht₂M : t₂ ≤ M := by dsimp only [t₂]; linarith [le_max_left (-M) (-T), Real.pi_pos, hk_mul]
  have ht₂T : t₂ ≤ T := by dsimp only [t₂]; linarith [le_max_right (-M) (-T), Real.pi_pos, hk_mul]
  have h1 : dist ((sinWitness (T := T) hs hd).pos t₁) L < s / 4 := hM t₁ ht₁M
  have h2 : dist ((sinWitness (T := T) hs hd).pos t₂) L < s / 4 := hM t₂ ht₂M
  have htri : dist ((sinWitness (T := T) hs hd).pos t₁) ((sinWitness (T := T) hs hd).pos t₂) <
      s / 2 := by
    calc
      dist ((sinWitness (T := T) hs hd).pos t₁) ((sinWitness (T := T) hs hd).pos t₂)
          ≤ dist ((sinWitness (T := T) hs hd).pos t₁) L +
              dist L ((sinWitness (T := T) hs hd).pos t₂) := dist_triangle _ L _
      _ = dist ((sinWitness (T := T) hs hd).pos t₁) L +
            dist ((sinWitness (T := T) hs hd).pos t₂) L := by rw [dist_comm L]
      _ < s / 4 + s / 4 := add_lt_add h1 h2
      _ = s / 2 := by ring
  have hsin1 : Real.sin t₁ = 1 := by
    rw [show t₁ = Real.pi / 2 + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hsin2 : Real.sin t₂ = -1 := by
    rw [show t₂ = -(Real.pi / 2) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  rw [dist_eq_norm, sinWitness_pos hs hd ht₁T, sinWitness_pos hs hd ht₂T, hsin1, hsin2, ← sub_smul,
    norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    show (s / 2) * 1 - (s / 2) * (-1) = s by ring, abs_of_pos hs] at htri
  linarith

lemma norm_pos_sub_le_dist {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) (t : ℝ) :
    ‖γ.pos t - ξ.pos t‖ ≤ dist γ.posMap ξ.posMap := by
  simpa only [pos_def, dist_eq_norm] using
    BoundedContinuousFunction.dist_coe_le_dist (f := γ.posMap) (g := ξ.posMap) (clampIic T t)

lemma norm_vel_sub_le_dist {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) (t : ℝ) :
    ‖γ.vel t - ξ.vel t‖ ≤ dist γ.velMap ξ.velMap := by
  simpa only [vel_def, dist_eq_norm] using
    BoundedContinuousFunction.dist_coe_le_dist (f := γ.velMap) (g := ξ.velMap) (clampIic T t)

lemma dist_posMap_le_iff {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d} {M : ℝ} (hM : 0 ≤ M) :
    dist γ.posMap ξ.posMap ≤ M ↔ ∀ t ≤ T, ‖γ.pos t - ξ.pos t‖ ≤ M := by
  rw [BoundedContinuousFunction.dist_le hM]
  constructor
  · intro h t ht
    simpa only [pos_def, clampIic_of_le ht, dist_eq_norm] using h ⟨t, ht⟩
  · intro h t
    simpa only [pos_def, clampIic_of_le t.2, dist_eq_norm] using h t.1 t.2

lemma dist_velMap_le_iff {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d} {M : ℝ} (hM : 0 ≤ M) :
    dist γ.velMap ξ.velMap ≤ M ↔ ∀ t ≤ T, ‖γ.vel t - ξ.vel t‖ ≤ M := by
  rw [BoundedContinuousFunction.dist_le hM]
  constructor
  · intro h t ht
    simpa only [vel_def, clampIic_of_le ht, dist_eq_norm] using h ⟨t, ht⟩
  · intro h t
    simpa only [vel_def, clampIic_of_le t.2, dist_eq_norm] using h t.1 t.2

lemma dist_le_add_of_bounds {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hpos : ∀ t ≤ T, ‖γ.pos t - ξ.pos t‖ ≤ M₁)
    (hvel : ∀ t ≤ T, ‖γ.vel t - ξ.vel t‖ ≤ M₂) :
    dist γ ξ ≤ M₁ + M₂ :=
  add_le_add ((dist_posMap_le_iff hM₁).mpr hpos) ((dist_velMap_le_iff hM₂).mpr hvel)

/-- Two represented paths are equal when their physical-time positions and velocities agree
everywhere on `(-∞, T]`. -/
lemma ext_of_Iic {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d}
    (hpos : ∀ t ≤ T, γ.pos t = ξ.pos t) (hvel : ∀ t ≤ T, γ.vel t = ξ.vel t) : γ = ξ := by
  refine RepPathSpace.ext ?_ ?_
  · exact BoundedContinuousFunction.ext fun t ↦ by
      simpa only [pos_def, clampIic_of_le t.2] using hpos t.1 t.2
  · exact BoundedContinuousFunction.ext fun t ↦ by
      simpa only [vel_def, clampIic_of_le t.2] using hvel t.1 t.2

/-- Isometric time-translation operator `RepPathSpace s T d → RepPathSpace s T' d`, sending
`γ` to `t ↦ γ(t + (T - T'))`. -/
noncomputable def shiftTime {s T : ℝ} {d : ℕ} (T' : ℝ) (γ : RepPathSpace s T d) :
    RepPathSpace s T' d :=
  let φ : C(Set.Iic T', Set.Iic T) :=
    ⟨fun t ↦ ⟨(t : ℝ) + (T - T'), Set.mem_Iic.mpr (by have ht : (t : ℝ) ≤ T' := t.2; linarith)⟩,
      (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  let xM : BoundedPath T' d := γ.posMap.compContinuous φ
  let vM : BoundedPath T' d := γ.velMap.compContinuous φ
  mk xM vM <| by
    refine ⟨fun t ↦ γ.isRepPath.1 (φ t), fun t₁ t₂ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · have h := γ.isRepPath.2.1 (φ t₁) (φ t₂)
      simpa only [vM, BoundedContinuousFunction.compContinuous_apply, φ, ContinuousMap.coe_mk,
        show (t₁ : ℝ) + (T - T') - ((t₂ : ℝ) + (T - T')) = (t₁ : ℝ) - (t₂ : ℝ) by ring] using h
    · have h := γ.isRepPath.2.2 (φ t₁) (φ t₂)
      dsimp only [φ, ContinuousMap.coe_mk] at h
      dsimp only [xM, vM, BoundedContinuousFunction.compContinuous_apply, φ, ContinuousMap.coe_mk]
      rw [h, ← intervalIntegral.integral_comp_add_right (d := T - T')]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hmin : min (u + (T - T')) T = min u T' + (T - T') := by
        rcases le_total u T' with hu | hu
        · rw [min_eq_left hu, min_eq_left (by linarith)]
        · rw [min_eq_right hu, min_eq_right (by linarith)]; ring
      simp only [clampIic, hmin]

lemma shiftTime_pos {s T : ℝ} {d : ℕ} (T' : ℝ) (γ : RepPathSpace s T d) (t : ℝ) :
    (shiftTime T' γ).pos t = γ.pos (t + (T - T')) := by
  have hmin : min (t + (T - T')) T = min t T' + (T - T') := by
    rcases le_total t T' with ht | ht
    · rw [min_eq_left ht, min_eq_left (by linarith)]
    · rw [min_eq_right ht, min_eq_right (by linarith)]; ring
  rw [pos_def, pos_def]
  change γ.posMap ⟨min t T' + (T - T'), _⟩ = γ.posMap ⟨min (t + (T - T')) T, _⟩
  congr 1
  exact Subtype.ext hmin.symm

lemma shiftTime_vel {s T : ℝ} {d : ℕ} (T' : ℝ) (γ : RepPathSpace s T d) (t : ℝ) :
    (shiftTime T' γ).vel t = γ.vel (t + (T - T')) := by
  have hmin : min (t + (T - T')) T = min t T' + (T - T') := by
    rcases le_total t T' with ht | ht
    · rw [min_eq_left ht, min_eq_left (by linarith)]
    · rw [min_eq_right ht, min_eq_right (by linarith)]; ring
  rw [vel_def, vel_def]
  change γ.velMap ⟨min t T' + (T - T'), _⟩ = γ.velMap ⟨min (t + (T - T')) T, _⟩
  congr 1
  exact Subtype.ext hmin.symm

lemma isometry_shiftTime {s T : ℝ} {d : ℕ} (T' : ℝ) :
    Isometry (shiftTime (s := s) (T := T) (d := d) T') := by
  rw [isometry_iff_dist_eq]
  intro γ ξ
  have hpos : dist (shiftTime T' γ).posMap (shiftTime T' ξ).posMap = dist γ.posMap ξ.posMap := by
    refine le_antisymm ((dist_posMap_le_iff dist_nonneg).mpr fun t _ ↦ ?_)
      ((dist_posMap_le_iff dist_nonneg).mpr fun t ht ↦ ?_)
    · rw [shiftTime_pos, shiftTime_pos]; exact norm_pos_sub_le_dist γ ξ _
    · have h1 := norm_pos_sub_le_dist (shiftTime T' γ) (shiftTime T' ξ) (t - (T - T'))
      simpa only [shiftTime_pos, sub_add_cancel] using h1
  have hvel : dist (shiftTime T' γ).velMap (shiftTime T' ξ).velMap = dist γ.velMap ξ.velMap := by
    refine le_antisymm ((dist_velMap_le_iff dist_nonneg).mpr fun t _ ↦ ?_)
      ((dist_velMap_le_iff dist_nonneg).mpr fun t ht ↦ ?_)
    · rw [shiftTime_vel, shiftTime_vel]; exact norm_vel_sub_le_dist γ ξ _
    · have h1 := norm_vel_sub_le_dist (shiftTime T' γ) (shiftTime T' ξ) (t - (T - T'))
      simpa only [shiftTime_vel, sub_add_cancel] using h1
  simp only [dist_eq, hpos, hvel]

lemma lipschitzWith_shiftTime {s T : ℝ} {d : ℕ} (T' : ℝ) :
    LipschitzWith 1 (shiftTime (s := s) (T := T) (d := d) T') :=
  (isometry_shiftTime T').lipschitzWith

end RepPathSpace

end PathEvaluations

section Measurability

/-- The extended metric `edist` on `RepPathSpace s T d` is jointly measurable for the product
Borel σ-algebra (without requiring separability of `RepPathSpace s T d`). -/
lemma measurable_edist_repPathSpace (s T : ℝ) (d : ℕ) :
    Measurable (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ edist z.1 z.2) := by
  have heq : (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ edist z.1 z.2) =
      (fun z ↦ (⨆ q : ℚ, edist (z.1.pos (T - |(q : ℝ)|)) (z.2.pos (T - |(q : ℝ)|))) +
        (⨆ q : ℚ, edist (z.1.vel (T - |(q : ℝ)|)) (z.2.vel (T - |(q : ℝ)|)))) := by
    ext ⟨γ, ξ⟩
    rw [RepPathSpace.edist_eq, RepPathSpace.edist_boundedPath_eq_iSup_rat γ.posMap ξ.posMap,
      RepPathSpace.edist_boundedPath_eq_iSup_rat γ.velMap ξ.velMap]
    congr 1 <;> refine iSup_congr fun q ↦ ?_
    · have hq : T - |(q : ℝ)| ≤ T := sub_le_self T (abs_nonneg (q : ℝ))
      simp only [RepPathSpace.pos_def, clampIic_of_le hq, RepPathSpace.ratPt]
    · have hq : T - |(q : ℝ)| ≤ T := sub_le_self T (abs_nonneg (q : ℝ))
      simp only [RepPathSpace.vel_def, clampIic_of_le hq, RepPathSpace.ratPt]
  rw [heq]
  refine (Measurable.iSup fun q ↦ ?_).add (Measurable.iSup fun q ↦ ?_)
  · exact measurable_edist.comp
      (((RepPathSpace.continuous_pos_apply (T - |(q : ℝ)|)).measurable.comp measurable_fst).prodMk
        ((RepPathSpace.continuous_pos_apply (T - |(q : ℝ)|)).measurable.comp measurable_snd))
  · exact measurable_edist.comp
      (((RepPathSpace.continuous_vel_apply (T - |(q : ℝ)|)).measurable.comp measurable_fst).prodMk
        ((RepPathSpace.continuous_vel_apply (T - |(q : ℝ)|)).measurable.comp measurable_snd))

/-- Left-section Borel measurability of `edist` on `RepPathSpace s T d`. -/
lemma measurable_edist_left_repPathSpace {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    Measurable (fun ξ : RepPathSpace s T d ↦ edist γ ξ) :=
  (continuous_const.edist continuous_id).measurable

/-- Right-section Borel measurability of `edist` on `RepPathSpace s T d`. -/
lemma measurable_edist_right_repPathSpace {s T : ℝ} {d : ℕ} (ξ : RepPathSpace s T d) :
    Measurable (fun γ : RepPathSpace s T d ↦ edist γ ξ) :=
  (continuous_id.edist continuous_const).measurable

end Measurability

section RestrictionAndExtension

namespace RepPathSpace

private noncomputable def inclIic {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    C(Set.Iic T₁, Set.Iic T₂) :=
  ⟨fun t ↦ ⟨t.1, t.2.trans hT⟩, continuous_subtype_val.subtype_mk _⟩

/-- Time restriction operator `RepPathSpace s T₂ d → RepPathSpace s T₁ d` for `T₁ ≤ T₂`. -/
noncomputable def restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) :
    RepPathSpace s T₁ d :=
  mk (γ.posMap.compContinuous (inclIic hT)) (γ.velMap.compContinuous (inclIic hT)) <| by
    refine (isRepPath_iff s T₁ _).mpr ⟨fun t ↦ ?_, fun t₁ t₂ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · have h := γ.norm_vel_le (t : ℝ)
      simpa only [BoundedContinuousFunction.compContinuous_apply, inclIic, ContinuousMap.coe_mk,
        vel_def, clampIic_of_le (t.2.trans hT)] using h
    · have h := γ.norm_vel_sub_le (t₁.2.trans hT) (t₂.2.trans hT)
      simpa only [BoundedContinuousFunction.compContinuous_apply, inclIic, ContinuousMap.coe_mk,
        vel_def, clampIic_of_le (t₁.2.trans hT), clampIic_of_le (t₂.2.trans hT)] using h
    · have h := γ.pos_sub_eq_integral (t₁.2.trans hT) (t₂.2.trans hT)
      simp only [pos_def, vel_def, clampIic_of_le (t₁.2.trans hT),
        clampIic_of_le (t₂.2.trans hT)] at h
      dsimp only [BoundedContinuousFunction.compContinuous_apply, inclIic, ContinuousMap.coe_mk]
      refine h.trans (intervalIntegral.integral_congr fun u hu ↦ ?_)
      have hu₁ : u ≤ T₁ := by
        rcases mem_uIcc.mp hu with ⟨_, hle⟩ | ⟨_, hle⟩
        · exact hle.trans t₂.2
        · exact hle.trans t₁.2
      have hu₂ : u ≤ T₂ := hu₁.trans hT
      change γ.velMap (clampIic T₂ u) = γ.velMap ⟨(clampIic T₁ u : ℝ), _⟩
      congr 1
      ext
      simp only [clampIic_of_le hu₁, clampIic_of_le hu₂]

private lemma restr_posMap {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) :
    (γ.restr hT).posMap = γ.posMap.compContinuous (inclIic hT) := by rfl

private lemma restr_velMap {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) :
    (γ.restr hT).velMap = γ.velMap.compContinuous (inclIic hT) := by rfl

@[simp]
lemma restr_pos {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) {t : ℝ}
    (ht : t ≤ T₁) : (γ.restr hT).pos t = γ.pos t := by
  rw [pos_def, pos_def, restr_posMap, BoundedContinuousFunction.compContinuous_apply]
  congr 1
  ext
  simp only [inclIic, ContinuousMap.coe_mk, clampIic_of_le ht, clampIic_of_le (ht.trans hT)]

@[simp]
lemma restr_vel {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (γ : RepPathSpace s T₂ d) {t : ℝ}
    (ht : t ≤ T₁) : (γ.restr hT).vel t = γ.vel t := by
  rw [vel_def, vel_def, restr_velMap, BoundedContinuousFunction.compContinuous_apply]
  congr 1
  ext
  simp only [inclIic, ContinuousMap.coe_mk, clampIic_of_le ht, clampIic_of_le (ht.trans hT)]

lemma lipschitzWith_restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    LipschitzWith 1 (restr (s := s) (d := d) hT) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]
    have hpos : dist (γ.restr hT).posMap (ξ.restr hT).posMap ≤ dist γ.posMap ξ.posMap :=
      (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t ↦
        BoundedContinuousFunction.dist_coe_le_dist (inclIic hT t)
    have hvel : dist (γ.restr hT).velMap (ξ.restr hT).velMap ≤ dist γ.velMap ξ.velMap :=
      (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t ↦
        BoundedContinuousFunction.dist_coe_le_dist (inclIic hT t)
    exact add_le_add hpos hvel

lemma continuous_restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    Continuous (restr (s := s) (d := d) hT) :=
  (lipschitzWith_restr hT).continuous

lemma measurable_restr {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    Measurable (restr (s := s) (d := d) hT) :=
  (continuous_restr hT).measurable

@[simp]
lemma restr_refl {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : γ.restr le_rfl = γ :=
  ext_of_Iic (fun _ ht ↦ restr_pos le_rfl γ ht) (fun _ ht ↦ restr_vel le_rfl γ ht)

@[simp]
lemma restr_comp {s T₁ T₂ T₃ : ℝ} {d : ℕ} (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃)
    (γ : RepPathSpace s T₃ d) :
    (γ.restr h₂₃).restr h₁₂ = γ.restr (h₁₂.trans h₂₃) :=
  ext_of_Iic
    (fun _ ht ↦ by rw [restr_pos h₁₂ _ ht, restr_pos h₂₃ _ (ht.trans h₁₂), restr_pos _ _ ht])
    (fun _ ht ↦ by rw [restr_vel h₁₂ _ ht, restr_vel h₂₃ _ (ht.trans h₁₂), restr_vel _ _ ht])

/-- Restriction of a path on `(-∞, T]` (`T ≥ 0`) to its initial history on `(-∞, 0]`. -/
@[expose] noncomputable def initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    RepPathSpace s T d → RepPathSpace s 0 d :=
  restr hT

lemma lipschitzWith_initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    LipschitzWith 1 (initRestr (s := s) (d := d) hT) :=
  lipschitzWith_restr hT

lemma continuous_initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Continuous (initRestr (s := s) (d := d) hT) :=
  continuous_restr hT

lemma measurable_initRestr {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Measurable (initRestr (s := s) (d := d) hT) :=
  measurable_restr hT

@[simp]
lemma initRestr_pos {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ : RepPathSpace s T d) {t : ℝ}
    (ht : t ≤ 0) : (γ.initRestr hT).pos t = γ.pos t :=
  restr_pos hT γ ht

@[simp]
lemma initRestr_vel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ : RepPathSpace s T d) {t : ℝ}
    (ht : t ≤ 0) : (γ.initRestr hT).vel t = γ.vel t :=
  restr_vel hT γ ht

/-- Extend an initial history `γ₀ : RepPathSpace s 0 d` onto `[0, T]` using a continuous bounded
`2s`-Lipschitz velocity `v : ℝ → ℝ^d` with `v 0 = γ₀.vel 0`. -/
noncomputable def extendFromZero {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|) :
    RepPathSpace s T d :=
  let hs0 : 0 ≤ s := γ₀.nonneg_speed
  let hpos_cont : Continuous (fun t : Set.Iic T ↦
      γ₀.posMap (clampIic 0 t.1) + ∫ u in (0 : ℝ)..max 0 t.1, v u) := by
    have hint_v : IntervalIntegrable v volume 0 T :=
      (hv_cont.mono (by rw [uIcc_of_le hT])).intervalIntegrable
    have hprim : ContinuousOn (fun y ↦ ∫ u in (0 : ℝ)..y, v u) (Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_v left_mem_uIcc
      rwa [uIcc_of_le hT] at h
    exact (γ₀.posMap.continuous.comp ((continuous_clampIic 0).comp continuous_subtype_val)).add
      (hprim.comp_continuous (continuous_const.max continuous_subtype_val)
        fun t ↦ ⟨le_max_left 0 t.1, max_le hT t.2⟩)
  let extPos : BoundedPath T d :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Set.Iic T ↦ γ₀.posMap (clampIic 0 t.1) + ∫ u in (0 : ℝ)..max 0 t.1, v u)
      hpos_cont (‖γ₀.posMap‖ + s * T) fun t ↦ by
        refine (norm_add_le _ _).trans (add_le_add (γ₀.posMap.norm_coe_le_norm _) ?_)
        have hm0 : 0 ≤ max 0 (t : ℝ) := le_max_left 0 t.1
        have hmT : max 0 (t : ℝ) ≤ T := max_le hT t.2
        have hint : ‖∫ u in (0 : ℝ)..max 0 (t : ℝ), v u‖ ≤ s * |max 0 (t : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦
            hv_bd u (Icc_subset_Icc_right hmT
              (Ioc_subset_Icc_self (by rwa [uIoc_of_le hm0] at hu)))
        rw [sub_zero, abs_of_nonneg hm0] at hint
        exact hint.trans (mul_le_mul_of_nonneg_left hmT hs0)
  let hvel_cont : Continuous (fun t : Set.Iic T ↦
      γ₀.velMap (clampIic 0 t.1) + (v (max 0 t.1) - v 0)) :=
    (γ₀.velMap.continuous.comp ((continuous_clampIic 0).comp continuous_subtype_val)).add
      ((hv_cont.comp_continuous (continuous_const.max continuous_subtype_val)
        fun t ↦ ⟨le_max_left 0 t.1, max_le hT t.2⟩).sub continuous_const)
  let hvel_val : ∀ t : Set.Iic T,
      γ₀.velMap (clampIic 0 t.1) + (v (max 0 t.1) - v 0) =
        if (t : ℝ) ≤ 0 then γ₀.vel t.1 else v t.1 := fun t ↦ by
    split_ifs with ht
    · rw [max_eq_left ht, sub_self, add_zero, vel_def]
    · have ht0 : 0 ≤ (t : ℝ) := le_of_not_ge ht
      rw [max_eq_right ht0, clampIic_of_ge ht0,
        show γ₀.velMap ⟨0, le_rfl⟩ = v 0 by rw [hv0, vel_def, clampIic_self]]
      abel
  let extVel : BoundedPath T d :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Set.Iic T ↦ γ₀.velMap (clampIic 0 t.1) + (v (max 0 t.1) - v 0))
      hvel_cont s fun t ↦ by
        rw [hvel_val t]
        split_ifs with ht
        · exact γ₀.norm_vel_le t.1
        · exact hv_bd t.1 ⟨le_of_not_ge ht, t.2⟩
  mk extPos extVel <| (isRepPath_iff s T (extPos, extVel)).mpr <| by
    refine ⟨fun t ↦ ?_, fun t₁ t₂ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · change ‖γ₀.velMap (clampIic 0 t.1) + (v (max 0 t.1) - v 0)‖ ≤ s
      rw [hvel_val t]
      split_ifs with ht
      · exact γ₀.norm_vel_le t.1
      · exact hv_bd t.1 ⟨le_of_not_ge ht, t.2⟩
    · change ‖(γ₀.velMap (clampIic 0 t₁.1) + (v (max 0 t₁.1) - v 0)) -
          (γ₀.velMap (clampIic 0 t₂.1) + (v (max 0 t₂.1) - v 0))‖ ≤ 2 * s * |(t₁ : ℝ) - t₂|
      rw [hvel_val t₁, hvel_val t₂]
      split_ifs with h₁ h₂ h₂
      · exact γ₀.norm_vel_sub_le h₁ h₂
      · have h0 : (0 : ℝ) ≤ t₂ := le_of_not_ge h₂
        calc
          ‖γ₀.vel t₁ - v t₂‖ ≤ ‖γ₀.vel t₁ - γ₀.vel 0‖ + ‖v 0 - v t₂‖ := by
              rw [← hv0]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * s * |(t₁ : ℝ) - 0| + 2 * s * |0 - (t₂ : ℝ)| :=
              add_le_add (γ₀.norm_vel_sub_le h₁ le_rfl) (hv_lip 0 ⟨le_rfl, hT⟩ t₂ ⟨h0, t₂.2⟩)
          _ = 2 * s * |(t₁ : ℝ) - t₂| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonpos h₁, abs_of_nonneg h0,
                abs_of_nonpos (sub_nonpos.mpr (h₁.trans h0))]
              ring
      · have h0 : (0 : ℝ) ≤ t₁ := le_of_not_ge h₁
        calc
          ‖v t₁ - γ₀.vel t₂‖ ≤ ‖v t₁ - v 0‖ + ‖γ₀.vel 0 - γ₀.vel t₂‖ := by
              rw [hv0]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * s * |(t₁ : ℝ) - 0| + 2 * s * |0 - (t₂ : ℝ)| :=
              add_le_add (hv_lip t₁ ⟨h0, t₁.2⟩ 0 ⟨le_rfl, hT⟩) (γ₀.norm_vel_sub_le le_rfl h₂)
          _ = 2 * s * |(t₁ : ℝ) - t₂| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg h0, abs_of_nonpos h₂,
                abs_of_nonneg (sub_nonneg.mpr (h₂.trans h0))]
              ring
      · exact hv_lip t₁ ⟨le_of_not_ge h₁, t₁.2⟩ t₂ ⟨le_of_not_ge h₂, t₂.2⟩
    · have hfrom0 : ∀ t : Set.Iic T,
          extPos t - γ₀.pos 0 = ∫ u in (0 : ℝ)..(t : ℝ), extVel (clampIic T u) := fun t ↦ by
        change (γ₀.posMap (clampIic 0 t.1) + ∫ u in (0 : ℝ)..max 0 t.1, v u) - γ₀.pos 0 = _
        rcases le_or_gt (t : ℝ) 0 with ht0 | hgt
        · rw [max_eq_left ht0, intervalIntegral.integral_same, add_zero, ← pos_def,
            γ₀.pos_sub_eq_integral le_rfl ht0]
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          have hu0 : u ≤ 0 := by
            rcases mem_uIcc.mp hu with ⟨_, h⟩ | ⟨_, h⟩
            · exact h.trans ht0
            · exact h
          change γ₀.vel u = γ₀.velMap (clampIic 0 (clampIic T u).1) +
            (v (max 0 (clampIic T u).1) - v 0)
          rw [hvel_val (clampIic T u), clampIic_of_le (hu0.trans hT)]
          simp [hu0]
        · rw [clampIic_of_ge hgt.le, max_eq_right hgt.le,
            show γ₀.posMap ⟨0, le_rfl⟩ = γ₀.pos 0 by rw [pos_def, clampIic_self],
            add_sub_cancel_left]
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          have hu_mem : u ∈ Icc 0 (t : ℝ) := by rwa [uIcc_of_le hgt.le] at hu
          have huT : u ≤ T := hu_mem.2.trans t.2
          change v u = γ₀.velMap (clampIic 0 (clampIic T u).1) +
            (v (max 0 (clampIic T u).1) - v 0)
          rw [hvel_val (clampIic T u), clampIic_of_le huT]
          by_cases hu0 : u = 0
          · subst hu0; simp [hv0]
          · simp [not_le_of_gt (lt_of_le_of_ne hu_mem.1 (Ne.symm hu0))]
      have hint_ext : ∀ t : Set.Iic T,
          IntervalIntegrable (fun u ↦ extVel (clampIic T u)) volume 0 (t : ℝ) :=
        fun t ↦ (extVel.continuous.comp (continuous_clampIic T)).intervalIntegrable _ _
      rw [show extPos t₂ - extPos t₁ = (extPos t₂ - γ₀.pos 0) - (extPos t₁ - γ₀.pos 0) by abel,
        hfrom0 t₂, hfrom0 t₁]
      exact intervalIntegral.integral_interval_sub_left (hint_ext t₂) (hint_ext t₁)

private lemma extendFromZero_posMap_apply {s T : ℝ} {d : ℕ} (hT : 0 ≤ T)
    (γ₀ : RepPathSpace s 0 d) (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    (t : Set.Iic T) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).posMap t =
      γ₀.posMap (clampIic 0 t.1) + ∫ u in (0 : ℝ)..max 0 t.1, v u := by rfl

private lemma extendFromZero_velMap_apply {s T : ℝ} {d : ℕ} (hT : 0 ≤ T)
    (γ₀ : RepPathSpace s 0 d) (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    (t : Set.Iic T) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).velMap t =
      γ₀.velMap (clampIic 0 t.1) + (v (max 0 t.1) - v 0) := by rfl

@[simp]
lemma extendFromZero_pos_le {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ≤ 0) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).pos t = γ₀.pos t := by
  rw [pos_def, extendFromZero_posMap_apply, clampIic_of_le (ht.trans hT),
    max_eq_left ht, intervalIntegral.integral_same, add_zero, pos_def]

@[simp]
lemma extendFromZero_pos_mem {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).pos t =
      γ₀.pos 0 + ∫ u in (0 : ℝ)..t, v u := by
  rw [pos_def, extendFromZero_posMap_apply, clampIic_of_le ht.2, clampIic_of_ge ht.1,
    max_eq_right ht.1, pos_def, clampIic_self]

@[simp]
lemma extendFromZero_vel_le {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ≤ 0) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).vel t = γ₀.vel t := by
  rw [vel_def, extendFromZero_velMap_apply, clampIic_of_le (ht.trans hT),
    max_eq_left ht, sub_self, add_zero, vel_def]

@[simp]
lemma extendFromZero_vel_mem {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).vel t = v t := by
  rw [vel_def, extendFromZero_velMap_apply, clampIic_of_le ht.2, clampIic_of_ge ht.1,
    max_eq_right ht.1]
  have h0 : γ₀.velMap ⟨0, le_rfl⟩ = v 0 := by rw [hv0, vel_def, clampIic_self]
  rw [h0]
  abel

@[simp]
lemma restr_extendFromZero {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (hv0 : v 0 = γ₀.vel 0)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_bd : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ s)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|) :
    (extendFromZero hT γ₀ v hv0 hv_cont hv_bd hv_lip).initRestr hT = γ₀ :=
  ext_of_Iic
    (fun _ ht ↦ by rw [initRestr_pos hT _ ht, extendFromZero_pos_le hT _ _ _ _ _ _ ht])
    (fun _ ht ↦ by rw [initRestr_vel hT _ ht, extendFromZero_vel_le hT _ _ _ _ _ _ ht])

lemma dist_extendFromZero_le {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ ξ₀ : RepPathSpace s 0 d)
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv₁0 : v₁ 0 = γ₀.vel 0) (hv₁c : ContinuousOn v₁ (Icc 0 T))
    (hv₁b : ∀ t ∈ Icc 0 T, ‖v₁ t‖ ≤ s)
    (hv₁l : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v₁ t₁ - v₁ t₂‖ ≤ 2 * s * |t₁ - t₂|)
    (hv₂0 : v₂ 0 = ξ₀.vel 0) (hv₂c : ContinuousOn v₂ (Icc 0 T))
    (hv₂b : ∀ t ∈ Icc 0 T, ‖v₂ t‖ ≤ s)
    (hv₂l : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v₂ t₁ - v₂ t₂‖ ≤ 2 * s * |t₁ - t₂|)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ t ∈ Icc 0 T, ‖v₁ t - v₂ t‖ ≤ M) :
    dist (extendFromZero hT γ₀ v₁ hv₁0 hv₁c hv₁b hv₁l)
        (extendFromZero hT ξ₀ v₂ hv₂0 hv₂c hv₂b hv₂l) ≤
      dist γ₀ ξ₀ + (1 + T) * M := by
  refine (dist_le_add_of_bounds (add_nonneg dist_nonneg (mul_nonneg hT hM))
    (add_nonneg dist_nonneg hM) (M₁ := dist γ₀.posMap ξ₀.posMap + T * M)
    (M₂ := dist γ₀.velMap ξ₀.velMap + M) ?_ ?_).trans_eq (by rw [dist_eq]; ring)
  · intro t ht
    rcases le_or_gt t 0 with ht0 | hgt
    · rw [extendFromZero_pos_le hT γ₀ _ _ _ _ _ ht0, extendFromZero_pos_le hT ξ₀ _ _ _ _ _ ht0]
      exact (norm_pos_sub_le_dist γ₀ ξ₀ t).trans (le_add_of_nonneg_right (mul_nonneg hT hM))
    · have ht_mem : t ∈ Icc 0 T := ⟨hgt.le, ht⟩
      rw [extendFromZero_pos_mem hT γ₀ _ _ _ _ _ ht_mem,
        extendFromZero_pos_mem hT ξ₀ _ _ _ _ _ ht_mem]
      have h1 : IntervalIntegrable v₁ volume 0 t :=
        (hv₁c.mono (by rw [uIcc_of_le hgt.le]; exact Icc_subset_Icc_right ht)).intervalIntegrable
      have h2 : IntervalIntegrable v₂ volume 0 t :=
        (hv₂c.mono (by rw [uIcc_of_le hgt.le]; exact Icc_subset_Icc_right ht)).intervalIntegrable
      have hdiff : γ₀.pos 0 + (∫ u in (0 : ℝ)..t, v₁ u) - (ξ₀.pos 0 + ∫ u in (0 : ℝ)..t, v₂ u) =
          (γ₀.pos 0 - ξ₀.pos 0) + ∫ u in (0 : ℝ)..t, (v₁ u - v₂ u) := by
        rw [intervalIntegral.integral_sub h1 h2]; abel
      rw [hdiff]
      refine (norm_add_le _ _).trans (add_le_add (norm_pos_sub_le_dist γ₀ ξ₀ 0) ?_)
      have hint : ‖∫ u in (0 : ℝ)..t, (v₁ u - v₂ u)‖ ≤ M * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦
          hbd u (Icc_subset_Icc_right ht (Ioc_subset_Icc_self (by rwa [uIoc_of_le hgt.le] at hu)))
      rw [sub_zero, abs_of_nonneg hgt.le] at hint
      exact hint.trans ((mul_le_mul_of_nonneg_left ht hM).trans_eq (mul_comm M T))
  · intro t ht
    rcases le_or_gt t 0 with ht0 | hgt
    · rw [extendFromZero_vel_le hT γ₀ _ _ _ _ _ ht0, extendFromZero_vel_le hT ξ₀ _ _ _ _ _ ht0]
      exact (norm_vel_sub_le_dist γ₀ ξ₀ t).trans (le_add_of_nonneg_right hM)
    · rw [extendFromZero_vel_mem hT γ₀ _ _ _ _ _ ⟨hgt.le, ht⟩,
        extendFromZero_vel_mem hT ξ₀ _ _ _ _ _ ⟨hgt.le, ht⟩]
      exact (hbd t ⟨hgt.le, ht⟩).trans (le_add_of_nonneg_left dist_nonneg)

lemma const_vel_lip {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v₀ - v₀‖ ≤ 2 * s * |t₁ - t₂| := fun _ _ _ _ ↦ by
  rw [sub_self, norm_zero]
  exact mul_nonneg (mul_nonneg zero_le_two hs) (abs_nonneg _)

/-- Canonical extension of `γ₀ : RepPathSpace s 0 d` onto `[0, T]` with constant velocity
`γ₀.vel 0` on `[0, T]`. -/
noncomputable def extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d) :
    RepPathSpace s T d :=
  extendFromZero hT γ₀ (fun _ ↦ γ₀.vel 0) rfl continuousOn_const
    (fun _ _ ↦ γ₀.norm_vel_le 0) (const_vel_lip γ₀.nonneg_speed (γ₀.vel 0))

@[simp]
lemma initRestr_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (γ₀ : RepPathSpace s 0 d) :
    (extendConstVel hT γ₀).initRestr hT = γ₀ :=
  restr_extendFromZero hT γ₀ _ _ _ _ _

lemma lipschitzWith_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    LipschitzWith (1 + T).toNNReal (extendConstVel (s := s) (d := d) hT) :=
  LipschitzWith.of_dist_le_mul fun γ₀ ξ₀ ↦ by
    rw [Real.coe_toNNReal _ (by linarith)]
    refine (dist_le_add_of_bounds (add_nonneg dist_nonneg (mul_nonneg hT dist_nonneg))
      dist_nonneg (M₁ := dist γ₀.posMap ξ₀.posMap + T * dist γ₀.velMap ξ₀.velMap)
      (M₂ := dist γ₀.velMap ξ₀.velMap) ?_ ?_).trans ?_
    · intro t ht
      rcases le_or_gt t 0 with ht0 | hgt
      · simp only [extendConstVel, extendFromZero_pos_le hT _ _ _ _ _ _ ht0]
        exact (norm_pos_sub_le_dist γ₀ ξ₀ t).trans
          (le_add_of_nonneg_right (mul_nonneg hT dist_nonneg))
      · simp only [extendConstVel, extendFromZero_pos_mem hT _ _ _ _ _ _ ⟨hgt.le, ht⟩,
          intervalIntegral.integral_const, sub_zero]
        rw [show γ₀.pos 0 + t • γ₀.vel 0 - (ξ₀.pos 0 + t • ξ₀.vel 0) =
            (γ₀.pos 0 - ξ₀.pos 0) + t • (γ₀.vel 0 - ξ₀.vel 0) by rw [smul_sub]; abel]
        refine (norm_add_le _ _).trans (add_le_add (norm_pos_sub_le_dist γ₀ ξ₀ 0) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgt.le]
        exact (mul_le_mul_of_nonneg_left (norm_vel_sub_le_dist γ₀ ξ₀ 0) hgt.le).trans
          (mul_le_mul_of_nonneg_right ht dist_nonneg)
    · intro t ht
      rcases le_or_gt t 0 with ht0 | hgt
      · simp only [extendConstVel, extendFromZero_vel_le hT _ _ _ _ _ _ ht0]
        exact norm_vel_sub_le_dist γ₀ ξ₀ t
      · simp only [extendConstVel, extendFromZero_vel_mem hT _ _ _ _ _ _ ⟨hgt.le, ht⟩]
        exact norm_vel_sub_le_dist γ₀ ξ₀ 0
    · rw [dist_eq]
      nlinarith [dist_nonneg (x := γ₀.posMap) (y := ξ₀.posMap),
        dist_nonneg (x := γ₀.velMap) (y := ξ₀.velMap)]

lemma continuous_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Continuous (extendConstVel (s := s) (d := d) hT) :=
  (lipschitzWith_extendConstVel hT).continuous

lemma measurable_extendConstVel {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) :
    Measurable (extendConstVel (s := s) (d := d) hT) :=
  (continuous_extendConstVel hT).measurable

/-- Canonical constant-velocity extension from `(-∞, t₁]` to `(-∞, t₂]` for `t₁ ≤ t₂`. -/
noncomputable def extendConstVelFrom {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂)
    (γ : RepPathSpace s t₁ d) : RepPathSpace s t₂ d :=
  shiftTime t₂ (extendConstVel (sub_nonneg.mpr h₁₂) (shiftTime 0 γ))

lemma extendConstVelFrom_pos_le {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) (γ : RepPathSpace s t₁ d)
    {u : ℝ} (hu : u ≤ t₁) : (extendConstVelFrom h₁₂ γ).pos u = γ.pos u := by
  rw [extendConstVelFrom, shiftTime_pos,
    show u + (t₂ - t₁ - t₂) = u - t₁ by ring,
    extendConstVel, extendFromZero_pos_le (sub_nonneg.mpr h₁₂) _ _ _ _ _ _ (by linarith),
    shiftTime_pos, show u - t₁ + (t₁ - 0) = u by ring]

lemma extendConstVelFrom_vel_le {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) (γ : RepPathSpace s t₁ d)
    {u : ℝ} (hu : u ≤ t₁) : (extendConstVelFrom h₁₂ γ).vel u = γ.vel u := by
  rw [extendConstVelFrom, shiftTime_vel,
    show u + (t₂ - t₁ - t₂) = u - t₁ by ring,
    extendConstVel, extendFromZero_vel_le (sub_nonneg.mpr h₁₂) _ _ _ _ _ _ (by linarith),
    shiftTime_vel, show u - t₁ + (t₁ - 0) = u by ring]

lemma extendConstVelFrom_pos_mem {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) (γ : RepPathSpace s t₁ d)
    {u : ℝ} (hu : u ∈ Icc t₁ t₂) :
    (extendConstVelFrom h₁₂ γ).pos u = γ.pos t₁ + (u - t₁) • γ.vel t₁ := by
  rw [extendConstVelFrom, shiftTime_pos,
    show u + (t₂ - t₁ - t₂) = u - t₁ by ring,
    extendConstVel, extendFromZero_pos_mem (sub_nonneg.mpr h₁₂) _ _ _ _ _ _
      ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    shiftTime_pos, shiftTime_vel, show 0 + (t₁ - 0) = t₁ by ring,
    intervalIntegral.integral_const, sub_zero]

lemma extendConstVelFrom_vel_mem {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) (γ : RepPathSpace s t₁ d)
    {u : ℝ} (hu : u ∈ Icc t₁ t₂) :
    (extendConstVelFrom h₁₂ γ).vel u = γ.vel t₁ := by
  rw [extendConstVelFrom, shiftTime_vel,
    show u + (t₂ - t₁ - t₂) = u - t₁ by ring,
    extendConstVel, extendFromZero_vel_mem (sub_nonneg.mpr h₁₂) _ _ _ _ _ _
      ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    shiftTime_vel, show 0 + (t₁ - 0) = t₁ by ring]

@[simp]
lemma restr_extendConstVelFrom {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) (γ : RepPathSpace s t₁ d) :
    (extendConstVelFrom h₁₂ γ).restr h₁₂ = γ :=
  ext_of_Iic
    (fun _ hu ↦ by rw [restr_pos h₁₂ _ hu, extendConstVelFrom_pos_le h₁₂ γ hu])
    (fun _ hu ↦ by rw [restr_vel h₁₂ _ hu, extendConstVelFrom_vel_le h₁₂ γ hu])

lemma lipschitzWith_extendConstVelFrom {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) :
    LipschitzWith (1 + (t₂ - t₁)).toNNReal (extendConstVelFrom (s := s) (d := d) h₁₂) := by
  have h : LipschitzWith (1 * ((1 + (t₂ - t₁)).toNNReal * 1))
      (extendConstVelFrom (s := s) (d := d) h₁₂) :=
    (isometry_shiftTime (s := s) (T := t₂ - t₁) (d := d) t₂).lipschitzWith.comp
      ((lipschitzWith_extendConstVel (s := s) (d := d) (sub_nonneg.mpr h₁₂)).comp
        (isometry_shiftTime (s := s) (T := t₁) (d := d) 0).lipschitzWith)
  simpa only [one_mul, mul_one] using h

lemma continuous_extendConstVelFrom {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) :
    Continuous (extendConstVelFrom (s := s) (d := d) h₁₂) :=
  (lipschitzWith_extendConstVelFrom h₁₂).continuous

lemma measurable_extendConstVelFrom {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂) :
    Measurable (extendConstVelFrom (s := s) (d := d) h₁₂) :=
  (continuous_extendConstVelFrom h₁₂).measurable

lemma dist_extendConstVelFrom_restr_le {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂)
    (γ : RepPathSpace s t₂ d) :
    dist γ (extendConstVelFrom h₁₂ (γ.restr h₁₂)) ≤ 2 * s * (1 + (t₂ - t₁)) * (t₂ - t₁) := by
  have hs0 : 0 ≤ s := γ.nonneg_speed
  have hd_nn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h₁₂
  refine (dist_le_add_of_bounds (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs0) hd_nn) hd_nn)
    (mul_nonneg (mul_nonneg zero_le_two hs0) hd_nn)
    (M₁ := 2 * s * (t₂ - t₁) * (t₂ - t₁)) (M₂ := 2 * s * (t₂ - t₁)) ?_ ?_).trans_eq (by ring)
  · intro u hu
    rcases le_or_gt u t₁ with hu₁ | hgt
    · rw [extendConstVelFrom_pos_le h₁₂ _ hu₁, restr_pos h₁₂ γ hu₁, sub_self, norm_zero]
      positivity
    · rw [extendConstVelFrom_pos_mem h₁₂ _ ⟨hgt.le, hu⟩, restr_pos h₁₂ γ le_rfl,
        restr_vel h₁₂ γ le_rfl]
      have hint : γ.pos u - γ.pos t₁ = ∫ r in t₁..u, γ.vel r := γ.pos_sub_eq_integral h₁₂ hu
      have hdiff : γ.pos u - (γ.pos t₁ + (u - t₁) • γ.vel t₁) =
          ∫ r in t₁..u, (γ.vel r - γ.vel t₁) := by
        rw [show γ.pos u - (γ.pos t₁ + (u - t₁) • γ.vel t₁) =
            (γ.pos u - γ.pos t₁) - (u - t₁) • γ.vel t₁ by abel, hint,
          ← intervalIntegral.integral_const (a := t₁) (b := u) (c := γ.vel t₁),
          intervalIntegral.integral_sub (γ.continuous_vel.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)]
      rw [hdiff]
      have hle : ‖∫ r in t₁..u, (γ.vel r - γ.vel t₁)‖ ≤ (2 * s * (t₂ - t₁)) * |u - t₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
          have hr_mem : r ∈ Ioc t₁ u := by rwa [uIoc_of_le hgt.le] at hr
          refine (γ.norm_vel_sub_le (hr_mem.2.trans hu) h₁₂).trans ?_
          rw [abs_of_nonneg (sub_nonneg.mpr hr_mem.1.le)]
          exact mul_le_mul_of_nonneg_left (by linarith [hr_mem.2, hu]) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro u hu
    rcases le_or_gt u t₁ with hu₁ | hgt
    · rw [extendConstVelFrom_vel_le h₁₂ _ hu₁, restr_vel h₁₂ γ hu₁, sub_self, norm_zero]
      positivity
    · rw [extendConstVelFrom_vel_mem h₁₂ _ ⟨hgt.le, hu⟩, restr_vel h₁₂ γ le_rfl]
      refine (γ.norm_vel_sub_le hu h₁₂).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RepPathSpace

end RestrictionAndExtension

end Papers.arxiv_2112_12806
