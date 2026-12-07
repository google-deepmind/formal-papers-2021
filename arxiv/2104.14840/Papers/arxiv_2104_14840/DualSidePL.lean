module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple

import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Smooth Polyak–Łojasiewicz Quadratic Growth, Nouiehed Argmax Stability, and Danskin Prerequisites

Analytic and geometric prerequisites for primal–dual min-max optimization under either strong
concavity or the dual-side Polyak–Łojasiewicz (`PL`) condition on real Hilbert spaces:

1. **Smooth PL implies quadratic growth (Karimi et al., 2016, Appendix A)**:
   For any Fréchet-differentiable functional `φ : H → ℝ` on a real inner product space, the
   gradient norm `‖g₀‖` bounds the metric descending slope `TauCeti.descendingSlope` from below;
   on a complete space `H`, `TauCeti.IsPolyakLojasiewicz μ c φ g` implies
   `VariationalAnalysis.HasGlobalQuadraticErrorBound φ c μ`, nonemptiness and closedness of the
   global minimizer set `{z | IsMinOn φ Set.univ z}`, the sublevel equivalence
   `IsMinOn φ Set.univ z ↔ φ z ≤ c`, and the quadratic distance bound
   `(μ / 2) * Metric.infDist x {z | IsMinOn φ Set.univ z} ^ 2 ≤ φ x - c`.
2. **Hilbert metric projection and concave `λ`-PL argmax geometry**:
   For any nonempty closed convex set `C : Set H`, `Metric.infDist y C` is attained by
   `Optimization.metricProj C y`. For a concave Fréchet-differentiable function `q : H → ℝ` whose
   negation is `μ`-PL at `-sSup (Set.range q)`, the maximizer set
   `M := {y | IsMaxOn q Set.univ y}` is nonempty, closed, and convex, and
   `(μ / 2) * ‖y - Optimization.metricProj M y‖ ^ 2 ≤ sSup (Set.range q) - q y`.
3. **Nouiehed et al. (2019) Lemma A.3 (`\label{lem:nouiheld}`)**:
   For a parametric family `f : E → H → ℝ` that is concave in `y`, satisfies dual-side `lam`-PL,
   and has `L_f`-Lipschitz partial `y`-gradients with respect to `x`, any maximizer `y₁` of
   `f x₁` projects onto a maximizer `y₂ = Optimization.metricProj M₂ y₁` of `f x₂` within
   `‖y₁ - y₂‖ ≤ (L_f / lam) * ‖x₁ - x₂‖`.
4. **Minimax Danskin gradient identity and strongly concave argmax stability**:
   Under differentiability of the supremum envelope `F x' = sSup (f x' '' Y)` (without assuming
   uniqueness of the maximizer `yStar ∈ Y`), a two-sided directional-derivative sandwich yields
   `gradF x = gx x yStar`. For strongly concave objectives on a nonempty closed convex set `Y`,
   `argmaxMap f Y x` selects the unique maximizer and is `(L_f / lam)`-Lipschitz in `x`.

## Main declarations

* `Papers.«arxiv-2104.14840».enorm_le_descendingSlope_of_hasFDerivAt`
* `Papers.«arxiv-2104.14840».hasGlobalQuadraticErrorBound_of_isPolyakLojasiewicz`
* `Papers.«arxiv-2104.14840».isClosed_isMinOn`
* `Papers.«arxiv-2104.14840».nonempty_isMinOn_of_isPolyakLojasiewicz`
* `Papers.«arxiv-2104.14840».isMinOn_iff_apply_le_of_isPolyakLojasiewicz`
* `Papers.«arxiv-2104.14840».isMinOn_iff_apply_eq_of_isPolyakLojasiewicz`
* `Papers.«arxiv-2104.14840».half_mul_infDist_isMinOn_sq_le_of_isPolyakLojasiewicz`
* `Papers.«arxiv-2104.14840».infDist_eq_norm_sub_metricProj`
* `Papers.«arxiv-2104.14840».isClosed_isMaxOn`
* `Papers.«arxiv-2104.14840».convex_isMaxOn_of_concaveOn`
* `Papers.«arxiv-2104.14840».nonempty_isMaxOn_of_isPolyakLojasiewicz_neg`
* `Papers.«arxiv-2104.14840».half_mul_norm_sub_metricProj_sq_le_of_concave_isYPL`
* `Papers.«arxiv-2104.14840».norm_sub_metricProj_isMaxOn_le`
* `Papers.«arxiv-2104.14840».exists_isMaxOn_norm_sub_le`
* `Papers.«arxiv-2104.14840».grad_eq_gradX_of_isMaxOn`
* `Papers.«arxiv-2104.14840».metricProj_add_smul_eq_self_of_isMaxOn`
* `Papers.«arxiv-2104.14840».argmaxMap`
* `Papers.«arxiv-2104.14840».argmaxMap_def`
* `Papers.«arxiv-2104.14840».argmaxMap_mem_of_exists`
* `Papers.«arxiv-2104.14840».isMaxOn_argmaxMap_of_exists`
* `Papers.«arxiv-2104.14840».argmaxMap_of_not_exists`
* `Papers.«arxiv-2104.14840».argmaxMap_stronglyConcave`
* `Papers.«arxiv-2104.14840».argmaxMap_stronglyConcave_lipschitz`
* `Papers.«arxiv-2104.14840».hasFDerivAt_sSup_of_strongConcaveOn`
* `Papers.«arxiv-2104.14840».dualSidePL_nonunique_argmax_witness`

## Source correspondence

Read against `main.tex` (`arXiv:2104.14840v7`):

* Section `\label{section:PDAda}` (lines 1028–1172) and `\label{lem:005_1}`,
  `\label{lem:var_x_1}`, `\label{lem:03_1}` (lines 720–750): strongly concave argmax existence,
  Lipschitz stability (`argmaxMap_stronglyConcave`, `argmaxMap_stronglyConcave_lipschitz`),
  projected gradient-ascent optimality (`metricProj_add_smul_eq_self_of_isMaxOn`), and envelope
  gradient identity (`grad_eq_gradX_of_isMaxOn`).
* Section `\label{sec:app_pdada_withoutSC}` (lines 1490–1565), specifically
  `\label{lem:nouiheld}` and `\label{lem:03_withoutSC}`: smooth PL quadratic growth
  (`hasGlobalQuadraticErrorBound_of_isPolyakLojasiewicz`,
  `half_mul_infDist_isMinOn_sq_le_of_isPolyakLojasiewicz`), Hilbert projection onto the closed
  convex argmax set (`half_mul_norm_sub_metricProj_sq_le_of_concave_isYPL`), and Nouiehed et al.
  (2019) Lemma A.3 (`norm_sub_metricProj_isMaxOn_le`, `exists_isMaxOn_norm_sub_le`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_14840

/-! ### Slope Lower Bound and Smooth PL Quadratic Growth -/

section SmoothPLQuadraticGrowth

/-- The descending slope of a Fréchet-differentiable real-valued function at `x₀` with gradient
`g₀` is at least `ENNReal.ofReal ‖g₀‖`. -/
theorem enorm_le_descendingSlope_of_hasFDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {g₀ x₀ : H} (hf : HasFDerivAt φ (innerSL ℝ g₀) x₀) :
    ENNReal.ofReal ‖g₀‖ ≤ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x₀ := by
  rw [hf.descendingSlope_eq, ← ofReal_norm, innerSL_apply_norm]

/-- A globally Fréchet-differentiable function satisfying `TauCeti.IsPolyakLojasiewicz μ c φ g`
on a complete real inner product space satisfies `VariationalAnalysis.HasGlobalQuadraticErrorBound`
with level `c` and curvature modulus `μ`. -/
theorem hasGlobalQuadraticErrorBound_of_isPolyakLojasiewicz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {g : H → H} {μ c : ℝ}
    (hd : ∀ x : H, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ c φ g) :
    VariationalAnalysis.HasGlobalQuadraticErrorBound φ c μ := by
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hbdd : BddBelow (Set.range φ) := ⟨c, by rintro _ ⟨x, rfl⟩; exact hpl.le_apply x⟩
  refine VariationalAnalysis.hasGlobalQuadraticErrorBound_of_sqrt_le_descendingSlope
    hcont.lowerSemicontinuous hbdd hpl.pos fun x _ ↦ ?_
  have hsqrt : Real.sqrt (2 * μ * (φ x - c)) ≤ ‖g x‖ := by
    calc
      Real.sqrt (2 * μ * (φ x - c)) ≤ Real.sqrt (‖g x‖ ^ 2) :=
        Real.sqrt_le_sqrt (hpl.two_mul_sub_le_norm_sq x)
      _ = ‖g x‖ := Real.sqrt_sq (norm_nonneg (g x))
  exact (ENNReal.ofReal_le_ofReal hsqrt).trans (enorm_le_descendingSlope_of_hasFDerivAt (hd x))

/-- The global minimizer set `{z : E | IsMinOn φ Set.univ z}` of a continuous function
`φ : E → ℝ` is closed. -/
theorem isClosed_isMinOn {E : Type*} [TopologicalSpace E] {φ : E → ℝ} (hφ : Continuous φ) :
    IsClosed {z : E | IsMinOn φ Set.univ z} := by
  have heq : {z : E | IsMinOn φ Set.univ z} = ⋂ y : E, {z : E | φ z ≤ φ y} := by
    ext z
    simp [isMinOn_iff]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le hφ continuous_const

/-- A globally Fréchet-differentiable function satisfying `TauCeti.IsPolyakLojasiewicz` on a
complete real inner product space attains its global minimum. -/
theorem nonempty_isMinOn_of_isPolyakLojasiewicz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {g : H → H} {μ c : ℝ}
    (hd : ∀ x : H, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ c φ g) :
    {z : H | IsMinOn φ Set.univ z}.Nonempty := by
  obtain ⟨z, hz⟩ := (hasGlobalQuadraticErrorBound_of_isPolyakLojasiewicz hd hpl).nonempty_sublevel
  exact ⟨z, fun y _ ↦ hz.trans (hpl.le_apply y)⟩

/-- Under global Fréchet differentiability and `TauCeti.IsPolyakLojasiewicz μ c φ g` on a complete
real inner product space, global minimizers coincide with the `c`-sublevel set. -/
theorem isMinOn_iff_apply_le_of_isPolyakLojasiewicz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {g : H → H} {μ c : ℝ}
    (hd : ∀ x : H, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ c φ g) (z : H) :
    IsMinOn φ Set.univ z ↔ φ z ≤ c := by
  refine ⟨fun hmin ↦ ?_, fun hle y _ ↦ hle.trans (hpl.le_apply y)⟩
  obtain ⟨w, hw⟩ := (hasGlobalQuadraticErrorBound_of_isPolyakLojasiewicz hd hpl).nonempty_sublevel
  exact (hmin (Set.mem_univ w)).trans hw

/-- Under global Fréchet differentiability and `TauCeti.IsPolyakLojasiewicz μ c φ g` on a complete
real inner product space, `IsMinOn φ Set.univ z` holds if and only if `φ z = c`. -/
theorem isMinOn_iff_apply_eq_of_isPolyakLojasiewicz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {g : H → H} {μ c : ℝ}
    (hd : ∀ x : H, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ c φ g) (z : H) :
    IsMinOn φ Set.univ z ↔ φ z = c :=
  (isMinOn_iff_apply_le_of_isPolyakLojasiewicz hd hpl z).trans
    ⟨fun hle ↦ le_antisymm hle (hpl.le_apply z), fun heq ↦ heq.le⟩

/-- **Quadratic growth from smooth Polyak–Łojasiewicz**: if `φ : H → ℝ` is globally Fréchet
differentiable on a complete real inner product space `H` and satisfies
`TauCeti.IsPolyakLojasiewicz μ c φ g`, then `(μ / 2) * Metric.infDist x M ^ 2 ≤ φ x - c` for
`M := {z | IsMinOn φ Set.univ z}`. -/
theorem half_mul_infDist_isMinOn_sq_le_of_isPolyakLojasiewicz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {g : H → H} {μ c : ℝ}
    (hd : ∀ x : H, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ c φ g) (x : H) :
    (μ / 2) * Metric.infDist x {z : H | IsMinOn φ Set.univ z} ^ 2 ≤ φ x - c := by
  have hset : {z : H | IsMinOn φ Set.univ z} = {z : H | φ z ≤ c} := by
    ext z
    exact isMinOn_iff_apply_le_of_isPolyakLojasiewicz hd hpl z
  have hqe := (hasGlobalQuadraticErrorBound_of_isPolyakLojasiewicz hd hpl).mul_infDist_sq_le x
  rw [max_eq_left (hpl.sub_nonneg x)] at hqe
  rwa [hset]

end SmoothPLQuadraticGrowth

/-! ### Hilbert Metric Projection and Concave `λ`-PL Argmax Geometry -/

section ConcavePLGeometry

/-- On a complete real inner product space, the infimal distance `Metric.infDist y C` to any
nonempty closed convex set `C` is attained by `Optimization.metricProj C y`. -/
theorem infDist_eq_norm_sub_metricProj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) (y : H) :
    Metric.infDist y C = ‖y - Optimization.metricProj C y‖ := by
  set p := Optimization.metricProj C y
  refine le_antisymm ?_ ?_
  · simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := y) (Optimization.metricProj_mem hne hclosed hconv y)
  · refine (Metric.le_infDist hne).2 fun z hz ↦ ?_
    rw [dist_eq_norm]
    have hvi : ⟪y - p, z - p⟫ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y hz
    have hnonneg : 0 ≤ ⟪y - p, p - z⟫ := by
      have hneg : p - z = -(z - p) := by abel
      rw [hneg, inner_neg_right]
      linarith
    have hexp : ‖y - z‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - z⟫ + ‖p - z‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (y - p) (p - z)
    have hsq : ‖y - p‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by linarith [sq_nonneg ‖p - z‖]
    nlinarith [norm_nonneg (y - p), norm_nonneg (y - z)]

/-- The global maximizer set `{y : E | IsMaxOn q Set.univ y}` of a continuous function
`q : E → ℝ` is closed. -/
theorem isClosed_isMaxOn {E : Type*} [TopologicalSpace E] {q : E → ℝ} (hq : Continuous q) :
    IsClosed {y : E | IsMaxOn q Set.univ y} := by
  have heq : {y : E | IsMaxOn q Set.univ y} = ⋂ z : E, {y : E | q z ≤ q y} := by
    ext y
    simp [isMaxOn_iff]
  rw [heq]
  exact isClosed_iInter fun z ↦ isClosed_le continuous_const hq

/-- The global maximizer set `{y : E | IsMaxOn q Set.univ y}` of a concave function `q : E → ℝ`
on `Set.univ` is convex. -/
theorem convex_isMaxOn_of_concaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {q : E → ℝ} (hq : ConcaveOn ℝ Set.univ q) :
    Convex ℝ {y : E | IsMaxOn q Set.univ y} := by
  intro u hu v hv a b ha hb hab z _
  have hconc := hq.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  have hzu : q z ≤ q u := hu (Set.mem_univ z)
  have hzv : q z ≤ q v := hv (Set.mem_univ z)
  simp only [smul_eq_mul] at hconc
  calc
    q z = (a + b) * q z := by rw [hab, one_mul]
    _ = a * q z + b * q z := add_mul a b (q z)
    _ ≤ a * q u + b * q v := add_le_add
        (mul_le_mul_of_nonneg_left hzu ha) (mul_le_mul_of_nonneg_left hzv hb)
    _ ≤ q (a • u + b • v) := hconc

private lemma hasFDerivAt_neg_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : H → ℝ} {gq : H → H} (hd : ∀ y : H, HasFDerivAt q (innerSL ℝ (gq y)) y) (y : H) :
    HasFDerivAt (fun z : H ↦ -q z) (innerSL ℝ ((-gq) y)) y := by
  have h : HasFDerivAt (fun z : H ↦ -q z) (-(innerSL ℝ (gq y))) y := (hd y).neg
  exact h.congr_fderiv (by rw [Pi.neg_apply, map_neg])

/-- If `q : H → ℝ` on a complete real inner product space is Fréchet differentiable with gradient
`gq` and `-q` satisfies `TauCeti.IsPolyakLojasiewicz`, then `q` attains its global maximum. -/
theorem nonempty_isMaxOn_of_isPolyakLojasiewicz_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {q : H → ℝ} {gq : H → H} {μ c : ℝ}
    (hd : ∀ y : H, HasFDerivAt q (innerSL ℝ (gq y)) y)
    (hpl : TauCeti.IsPolyakLojasiewicz μ c (fun y ↦ -q y) (fun y ↦ -gq y)) :
    {y : H | IsMaxOn q Set.univ y}.Nonempty := by
  have hset : {y : H | IsMaxOn q Set.univ y} = {y : H | IsMinOn (fun z ↦ -q z) Set.univ y} := by
    ext y
    simp [isMaxOn_iff, isMinOn_iff]
  rw [hset]
  exact nonempty_isMinOn_of_isPolyakLojasiewicz (hasFDerivAt_neg_innerSL hd) hpl

/-- **Quadratic growth to the projected maximizer under concave dual-side PL**: for a concave
differentiable function `q : H → ℝ` on a complete real inner product space whose negation is
`μ`-PL at `-sSup (Set.range q)`, the maximizer set `M := {y | IsMaxOn q Set.univ y}` satisfies
`(μ / 2) * ‖y - Optimization.metricProj M y‖ ^ 2 ≤ sSup (Set.range q) - q y`. -/
theorem half_mul_norm_sub_metricProj_sq_le_of_concave_isYPL
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {q : H → ℝ} {gq : H → H} {μ : ℝ}
    (hconc : ConcaveOn ℝ Set.univ q)
    (hd : ∀ y : H, HasFDerivAt q (innerSL ℝ (gq y)) y)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (-sSup (Set.range q))
      (fun y ↦ -q y) (fun y ↦ -gq y))
    (y : H) :
    (μ / 2) * ‖y - Optimization.metricProj {z : H | IsMaxOn q Set.univ z} y‖ ^ 2 ≤
      sSup (Set.range q) - q y := by
  let M : Set H := {z : H | IsMaxOn q Set.univ z}
  have hcont : Continuous q := continuous_iff_continuousAt.2 fun z ↦ (hd z).continuousAt
  have hne : M.Nonempty := nonempty_isMaxOn_of_isPolyakLojasiewicz_neg hd hpl
  have hcl : IsClosed M := isClosed_isMaxOn hcont
  have hcv : Convex ℝ M := convex_isMaxOn_of_concaveOn hconc
  have hset : M = {z : H | IsMinOn (fun w ↦ -q w) Set.univ z} := by
    ext z
    simp [M, isMaxOn_iff, isMinOn_iff]
  have hqe := half_mul_infDist_isMinOn_sq_le_of_isPolyakLojasiewicz
    (hasFDerivAt_neg_innerSL hd) hpl y
  rw [← hset, infDist_eq_norm_sub_metricProj hne hcl hcv y] at hqe
  linarith

end ConcavePLGeometry

/-! ### Nouiehed et al. (2019) Lemma A.3 (`\label{lem:nouiheld}`) -/

section NouiehedArgmaxStability

/-- **Nouiehed et al. (2019) Lemma A.3 (canonical metric projection form)**:
for a family `f : E → H → ℝ` concave in `y` and satisfying the dual-side `lam`-PL condition with
partial gradients `gy` that are `L_f`-Lipschitz in `x`, any maximizer `y₁` of `f x₁` projects onto
`y₂ := Optimization.metricProj {y | IsMaxOn (f x₂) Set.univ y} y₁ ∈ {y | IsMaxOn (f x₂) Set.univ y}`
with `‖y₁ - y₂‖ ≤ (L_f / lam) * ‖x₁ - x₂‖`. -/
theorem norm_sub_metricProj_isMaxOn_le
    {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {gy : E → H → H} {L_f lam : ℝ}
    (hd : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hconc : ∀ x : E, ConcaveOn ℝ Set.univ (f x))
    (hpl : ∀ x : E, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y))
    {x₁ x₂ : E} {y₁ : H} (hy₁ : y₁ ∈ {y : H | IsMaxOn (f x₁) Set.univ y}) :
    Optimization.metricProj {y : H | IsMaxOn (f x₂) Set.univ y} y₁ ∈
        {y : H | IsMaxOn (f x₂) Set.univ y} ∧
      ‖y₁ - Optimization.metricProj {y : H | IsMaxOn (f x₂) Set.univ y} y₁‖ ≤
        (L_f / lam) * ‖x₁ - x₂‖ := by
  let M₂ : Set H := {y : H | IsMaxOn (f x₂) Set.univ y}
  have hcont₂ : Continuous (f x₂) :=
    continuous_iff_continuousAt.2 fun y ↦ (hd x₂ y).continuousAt
  have hne₂ : M₂.Nonempty := nonempty_isMaxOn_of_isPolyakLojasiewicz_neg (hd x₂) (hpl x₂)
  have hcl₂ : IsClosed M₂ := isClosed_isMaxOn hcont₂
  have hcv₂ : Convex ℝ M₂ := convex_isMaxOn_of_concaveOn (hconc x₂)
  refine ⟨Optimization.metricProj_mem hne₂ hcl₂ hcv₂ y₁, ?_⟩
  have hlam : 0 < lam := (hpl x₂).pos
  have hqg := half_mul_norm_sub_metricProj_sq_le_of_concave_isYPL
    (hconc x₂) (hd x₂) (hpl x₂) y₁
  have hpl_val := (hpl x₂).two_mul_sub_le_norm_sq y₁
  simp only [norm_neg] at hpl_val
  have hcomb : lam ^ 2 * ‖y₁ - Optimization.metricProj M₂ y₁‖ ^ 2 ≤ ‖gy x₂ y₁‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hqg (by positivity : 0 ≤ 2 * lam)
    have h2lam : 2 * lam * ((lam / 2) * ‖y₁ - Optimization.metricProj M₂ y₁‖ ^ 2) =
        lam ^ 2 * ‖y₁ - Optimization.metricProj M₂ y₁‖ ^ 2 := by ring
    have hgap : 2 * lam * (sSup (Set.range (f x₂)) - f x₂ y₁) =
        2 * lam * (-f x₂ y₁ - -sSup (Set.range (f x₂))) := by ring
    linarith
  have hgy₁ : gy x₁ y₁ = 0 :=
    (Optimization.isMaxOn_univ_iff_grad_eq_zero_of_concaveOn (hconc x₁) (hd x₁ y₁)).1 hy₁
  have hgrad_le : ‖gy x₂ y₁‖ ≤ L_f * ‖x₁ - x₂‖ := by
    have hl := hlip x₂ x₁ y₁
    rwa [hgy₁, sub_zero, norm_sub_rev x₂ x₁] at hl
  have hgrad_sq : ‖gy x₂ y₁‖ ^ 2 ≤ (L_f * ‖x₁ - x₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
  have hrhs_nn : 0 ≤ L_f * ‖x₁ - x₂‖ := (norm_nonneg _).trans hgrad_le
  have hlhs_nn : 0 ≤ lam * ‖y₁ - Optimization.metricProj M₂ y₁‖ :=
    mul_nonneg hlam.le (norm_nonneg _)
  have hsq : (lam * ‖y₁ - Optimization.metricProj M₂ y₁‖) ^ 2 ≤ (L_f * ‖x₁ - x₂‖) ^ 2 := by
    nlinarith
  have hprod : lam * ‖y₁ - Optimization.metricProj M₂ y₁‖ ≤ L_f * ‖x₁ - x₂‖ := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hlam]
  exact hprod

/-- **Nouiehed et al. (2019) Lemma A.3 (existential form)**:
for any `x₁ x₂ : E` and any maximizer `y₁` of `f x₁` on `Set.univ`, there exists a maximizer
`y₂` of `f x₂` on `Set.univ` with `‖y₁ - y₂‖ ≤ (L_f / lam) * ‖x₁ - x₂‖`. -/
theorem exists_isMaxOn_norm_sub_le
    {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {gy : E → H → H} {L_f lam : ℝ}
    (hd : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hconc : ∀ x : E, ConcaveOn ℝ Set.univ (f x))
    (hpl : ∀ x : E, TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y))
    (x₁ x₂ : E) {y₁ : H} (hy₁ : IsMaxOn (f x₁) Set.univ y₁) :
    ∃ y₂ : H, IsMaxOn (f x₂) Set.univ y₂ ∧ ‖y₁ - y₂‖ ≤ (L_f / lam) * ‖x₁ - x₂‖ :=
  ⟨Optimization.metricProj {y : H | IsMaxOn (f x₂) Set.univ y} y₁,
    norm_sub_metricProj_isMaxOn_le hd hlip hconc hpl hy₁⟩

end NouiehedArgmaxStability

/-! ### Danskin Gradient Identity and Strongly Concave Argmax Stability -/

section DanskinAndStronglyConcave

/-- **Danskin gradient identity without maximizer uniqueness**: if `F : E → ℝ` equals
`x' ↦ sSup (f x' '' Y)` on bounded-above fibers `f x' '' Y`, is Fréchet differentiable at `x` with
gradient `gradF x`, and `yStar ∈ Y` maximizes `f x` over `Y` with partial `x`-gradient
`gx x yStar`, then `gradF x = gx x yStar`. -/
theorem grad_eq_gradX_of_isMaxOn
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {gradF : E → E} {f : E → H → ℝ} {gx : E → H → E} {Y : Set H}
    {x : E} {yStar : H}
    (hF_deriv : HasFDerivAt F (innerSL ℝ (gradF x)) x)
    (hF_eq : ∀ x' : E, F x' = sSup (f x' '' Y))
    (hbdd : ∀ x' : E, BddAbove (f x' '' Y))
    (hyStar : yStar ∈ Y) (hmax : IsMaxOn (f x) Y yStar)
    (hfx_deriv : HasFDerivAt (fun x' : E ↦ f x' yStar) (innerSL ℝ (gx x yStar)) x) :
    gradF x = gx x yStar := by
  have hFx_eq : F x = f x yStar := by
    rw [hF_eq x, Optimization.sSup_image_eq_of_isMaxOn hyStar hmax]
  have hdir_le : ∀ d : E, ⟪gx x yStar, d⟫ ≤ ⟪gradF x, d⟫ := by
    intro d
    let pF : ℝ → ℝ := fun t ↦ F (x + t • d)
    let pf : ℝ → ℝ := fun t ↦ f (x + t • d) yStar
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hpF : HasDerivAt pF ⟪gradF x, d⟫ 0 := by
      have hd0 : HasFDerivAt F (innerSL ℝ (gradF x)) (x + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using hF_deriv
      simpa [pF, Function.comp_def] using hd0.comp_hasDerivAt (0 : ℝ) hpath
    have hpf : HasDerivAt pf ⟪gx x yStar, d⟫ 0 := by
      have hd0 : HasFDerivAt (fun x' : E ↦ f x' yStar)
          (innerSL ℝ (gx x yStar)) (x + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using hfx_deriv
      simpa [pf, Function.comp_def] using hd0.comp_hasDerivAt (0 : ℝ) hpath
    have hlim_F : Tendsto (slope pF 0) (𝓝[>] 0) (𝓝 ⟪gradF x, d⟫) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hpF.hasDerivWithinAt
    have hlim_f : Tendsto (slope pf 0) (𝓝[>] 0) (𝓝 ⟪gx x yStar, d⟫) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hpf.hasDerivWithinAt
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, slope pf 0 t ≤ slope pF 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hsub : f (x + t • d) yStar ≤ F (x + t • d) := by
        rw [hF_eq (x + t • d)]
        exact le_csSup (hbdd (x + t • d)) ⟨yStar, hyStar, rfl⟩
      simp only [slope_def_field, pf, pF, zero_smul, add_zero, sub_zero, hFx_eq]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hsub (f x yStar)) ht_pos.le
    exact le_of_tendsto_of_tendsto hlim_f hlim_F hle
  have horth : ∀ d : E, ⟪gradF x - gx x yStar, d⟫ = 0 := fun d ↦ by
    have h1 := hdir_le d
    have h2 := hdir_le (-d)
    rw [inner_neg_right, inner_neg_right] at h2
    rw [inner_sub_left]
    linarith
  have hsq : ‖gradF x - gx x yStar‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact horth (gradF x - gx x yStar)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

/-- Projected fixed-point characterization of constrained maximizers: if `Y` is closed and
convex, `yStar ∈ Y` maximizes `q` on `Y` with Fréchet derivative `innerSL ℝ gq` at `yStar`, and
`0 ≤ η`, then `Optimization.metricProj Y (yStar + η • gq) = yStar`. -/
theorem metricProj_add_smul_eq_self_of_isMaxOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Set H} {q : H → ℝ} {yStar gq : H} {η : ℝ}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y) (hyStar : yStar ∈ Y)
    (hmax : IsMaxOn q Y yStar) (hd : HasFDerivAt q (innerSL ℝ gq) yStar) (hη : 0 ≤ η) :
    Optimization.metricProj Y (yStar + η • gq) = yStar := by
  symm
  refine (Optimization.eq_metricProj_iff ⟨yStar, hyStar⟩ hYcl hYconv).2 ⟨hyStar, fun y hy ↦ ?_⟩
  have hvi := Optimization.inner_sub_nonpos_of_isMaxOn hYconv hmax hyStar hd y hy
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hη hvi

/-- Canonical parametric maximizer map `y*(x) ∈ argmax_{y ∈ Y} f x y`, returning `0` when no
maximizer exists on `Y`. -/
noncomputable def argmaxMap {E H : Type*} [Zero H] (f : E → H → ℝ) (Y : Set H) (x : E) : H := by
  classical
  exact if h : ∃ y ∈ Y, IsMaxOn (f x) Y y then h.choose else 0

/-- Definitional unfolding of `Papers.«arxiv-2104.14840».argmaxMap`. -/
theorem argmaxMap_def {E H : Type*} [Zero H] (f : E → H → ℝ) (Y : Set H) (x : E) :
    argmaxMap f Y x =
      (by
        classical
        exact if h : ∃ y ∈ Y, IsMaxOn (f x) Y y then h.choose else 0) :=
  rfl

/-- Whenever `f x` attains a maximum on `Y`, `argmaxMap f Y x` lies in `Y`. -/
theorem argmaxMap_mem_of_exists {E H : Type*} [Zero H] {f : E → H → ℝ} {Y : Set H} {x : E}
    (hex : ∃ y ∈ Y, IsMaxOn (f x) Y y) : argmaxMap f Y x ∈ Y := by
  rw [argmaxMap_def]
  classical
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.1

/-- Whenever `f x` attains a maximum on `Y`, `argmaxMap f Y x` maximizes `f x` on `Y`. -/
theorem isMaxOn_argmaxMap_of_exists {E H : Type*} [Zero H] {f : E → H → ℝ} {Y : Set H} {x : E}
    (hex : ∃ y ∈ Y, IsMaxOn (f x) Y y) : IsMaxOn (f x) Y (argmaxMap f Y x) := by
  rw [argmaxMap_def]
  classical
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.2

/-- Outside the existence domain, `argmaxMap f Y x` defaults to `0`. -/
theorem argmaxMap_of_not_exists {E H : Type*} [Zero H] {f : E → H → ℝ} {Y : Set H} {x : E}
    (hnot : ¬ ∃ y ∈ Y, IsMaxOn (f x) Y y) : argmaxMap f Y x = 0 := by
  rw [argmaxMap_def]
  classical
  simp only [hnot, ↓reduceDIte]

/-- **Existence and uniqueness of the strongly concave parametric maximizer**: on a nonempty
closed set `Y` in a complete real normed space `H`, if each `f x` is `lam`-strongly concave
(`0 < lam`) and continuous on `Y`, then `argmaxMap f Y x` is the unique maximizer of `f x`
on `Y`. -/
theorem argmaxMap_stronglyConcave
    {E H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {Y : Set H} {lam : ℝ}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam)
    (hconc : ∀ x : E, StrongConcaveOn Y lam (f x))
    (hcont : ∀ x : E, ContinuousOn (f x) Y) (x : E) :
    (argmaxMap f Y x ∈ Y ∧ IsMaxOn (f x) Y (argmaxMap f Y x)) ∧
      ∀ y : H, y ∈ Y → IsMaxOn (f x) Y y → y = argmaxMap f Y x := by
  obtain ⟨yStar, ⟨hyStar, hmaxStar⟩, huniq⟩ :=
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn hYne hYcl (hcont x) (hconc x) hlam
  have hex : ∃ y ∈ Y, IsMaxOn (f x) Y y := ⟨yStar, hyStar, hmaxStar⟩
  have hspec : argmaxMap f Y x ∈ Y ∧ IsMaxOn (f x) Y (argmaxMap f Y x) :=
    ⟨argmaxMap_mem_of_exists hex, isMaxOn_argmaxMap_of_exists hex⟩
  refine ⟨hspec, fun y hy hmax ↦ ?_⟩
  exact (huniq y ⟨hy, hmax⟩).trans (huniq (argmaxMap f Y x) hspec).symm

/-- **Lipschitz continuity of the strongly concave argmax map**: for nonempty closed `Y ⊆ H`,
uniform `lam`-strong concavity (`0 < lam`) of `f x` on `Y`, and `L_f`-Lipschitz variation of
`gy x y` in `x`, `‖argmaxMap f Y x₁ - argmaxMap f Y x₂‖ ≤ (L_f / lam) * ‖x₁ - x₂‖`. -/
theorem argmaxMap_stronglyConcave_lipschitz
    {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {gy : E → H → H} {Y : Set H} {lam L_f : ℝ}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam)
    (hconc : ∀ x : E, StrongConcaveOn Y lam (f x))
    (hd : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (x₁ x₂ : E) :
    ‖argmaxMap f Y x₁ - argmaxMap f Y x₂‖ ≤ (L_f / lam) * ‖x₁ - x₂‖ := by
  have hcont : ∀ x : E, ContinuousOn (f x) Y := fun x ↦
    (continuous_iff_continuousAt.2 fun y ↦ (hd x y).continuousAt).continuousOn
  obtain ⟨⟨hy₁, hmax₁⟩, _⟩ := argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont x₁
  obtain ⟨⟨hy₂, hmax₂⟩, _⟩ := argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont x₂
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn hlam (hconc x₁)
    hy₁ hy₂ hmax₁ hmax₂ (hd x₁ (argmaxMap f Y x₁)) (hd x₁ (argmaxMap f Y x₂))
    (hd x₂ (argmaxMap f Y x₂))
  have hdiv : ‖gy x₁ (argmaxMap f Y x₂) - gy x₂ (argmaxMap f Y x₂)‖ / lam ≤
      (L_f / lam) * ‖x₁ - x₂‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlip x₁ x₂ (argmaxMap f Y x₂)) hlam.le
  exact hstab.trans hdiv

/-- **Danskin envelope differentiability under strong concavity**: on a nonempty closed set `Y ⊆ H`,
if `f x` is uniformly `lam`-strongly concave (`0 < lam`), has `L_f`-Lipschitz partial `y`-gradients
`gy` in `x`, and has jointly continuous partial `x`-gradients `gx` near `(x₀, argmaxMap f Y x₀)`,
then `x ↦ sSup (f x '' Y)` is Fréchet differentiable at `x₀` with gradient
`gx x₀ (argmaxMap f Y x₀)`. -/
theorem hasFDerivAt_sSup_of_strongConcaveOn
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {gy : E → H → H} {gx : E → H → E} {Y : Set H} {lam L_f : ℝ} {x₀ : E}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam)
    (hconc : ∀ x : E, StrongConcaveOn Y lam (f x))
    (hdy : ∀ x : E, ∀ y : H, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖)
    (hdx : ∀ᶠ p : E × H in 𝓝 (x₀, argmaxMap f Y x₀),
      HasFDerivAt (fun x' : E ↦ f x' p.2) (innerSL ℝ (gx p.1 p.2)) p.1)
    (hgx_cont : ContinuousAt (fun p : E × H ↦ gx p.1 p.2) (x₀, argmaxMap f Y x₀)) :
    HasFDerivAt (fun x : E ↦ sSup (f x '' Y)) (innerSL ℝ (gx x₀ (argmaxMap f Y x₀))) x₀ := by
  have hcont : ∀ x : E, ContinuousOn (f x) Y := fun x ↦
    (continuous_iff_continuousAt.2 fun y ↦ (hdy x y).continuousAt).continuousOn
  have hu_max : ∀ᶠ x in 𝓝 x₀,
      argmaxMap f Y x ∈ Y ∧ IsMaxOn (f x) Y (argmaxMap f Y x) :=
    Eventually.of_forall fun x ↦ (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont x).1
  have hu_cont : ContinuousAt (argmaxMap f Y) x₀ := by
    have hbound : ∀ x : E, ‖argmaxMap f Y x - argmaxMap f Y x₀‖ ≤ (L_f / lam) * ‖x - x₀‖ :=
      fun x ↦ argmaxMap_stronglyConcave_lipschitz hYne hYcl hlam hconc hdy hlip x x₀
    have hlim : Tendsto (fun x : E ↦ (L_f / lam) * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
      have h0 : Tendsto (fun x : E ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
      simpa only [mul_zero] using (tendsto_const_nhds (x := L_f / lam)).mul h0
    have hnorm : Tendsto (fun x : E ↦ ‖argmaxMap f Y x - argmaxMap f Y x₀‖) (𝓝 x₀) (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim
    exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm
  exact Optimization.hasFDerivAt_sSup_innerSL_of_isMaxOn hu_max hu_cont hdx hgx_cont

end DanskinAndStronglyConcave

/-! ### Non-Vacuity Witness with Non-Unique Argmax Set under Dual-Side PL -/

section Witnesses

/-- Concrete dual-side PL witness on `H = EuclideanSpace ℝ (Fin 2)` with `E = ℝ`:
`f x y = -((y 0 + y 1 - x) ^ 2) / 2` is concave in `y`, satisfies dual-side `2`-PL at `0`,
admits a non-singleton affine-line maximizer set `{y | y 0 + y 1 = x}`, and satisfies Nouiehed's
projection stability bound with `L_f / lam = √2 / 2`. -/
theorem dualSidePL_nonunique_argmax_witness :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gy : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ x : ℝ, ConcaveOn ℝ Set.univ (f x)) ∧
      (∀ x : ℝ, ∀ y : EuclideanSpace ℝ (Fin 2), HasFDerivAt (f x) (innerSL ℝ (gy x y)) y) ∧
      (∀ x₁ x₂ : ℝ, ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖gy x₁ y - gy x₂ y‖ ≤ Real.sqrt 2 * ‖x₁ - x₂‖) ∧
      (∀ x : ℝ, TauCeti.IsPolyakLojasiewicz 2 (-sSup (Set.range (f x)))
        (fun y ↦ -f x y) (fun y ↦ -gy x y)) ∧
      (∀ x : ℝ, ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
        y₁ ≠ y₂ ∧ IsMaxOn (f x) Set.univ y₁ ∧ IsMaxOn (f x) Set.univ y₂) ∧
      (∀ x₁ x₂ : ℝ, ∀ y₁ ∈ {y : EuclideanSpace ℝ (Fin 2) | IsMaxOn (f x₁) Set.univ y},
        ‖y₁ - Optimization.metricProj
          {y : EuclideanSpace ℝ (Fin 2) | IsMaxOn (f x₂) Set.univ y} y₁‖ ≤
          (Real.sqrt 2 / 2) * ‖x₁ - x₂‖) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ -(⟪v, y⟫ - x) ^ 2 / 2
  let gy : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ -(⟪v, y⟫ - x) • v
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    simp only [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, one_pow, abs_one]
    norm_num
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
  have hinner_eval : ∀ a b : ℝ, ⟪v, WithLp.toLp 2 ![a, b]⟫ = a + b := fun a b ↦ by
    simp only [v, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  have hconc : ∀ x : ℝ, ConcaveOn ℝ Set.univ (f x) := fun x ↦ by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : ⟪v, a • y₁ + b • y₂⟫ - x = a * (⟪v, y₁⟫ - x) + b * (⟪v, y₂⟫ - x) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination x * hab
    change a * (-(⟪v, y₁⟫ - x) ^ 2 / 2) + b * (-(⟪v, y₂⟫ - x) ^ 2 / 2) ≤
      -(⟪v, a • y₁ + b • y₂⟫ - x) ^ 2 / 2
    rw [hlin]
    have hdiff : (-(a * (⟪v, y₁⟫ - x) + b * (⟪v, y₂⟫ - x)) ^ 2 / 2) -
        (a * (-(⟪v, y₁⟫ - x) ^ 2 / 2) + b * (-(⟪v, y₂⟫ - x) ^ 2 / 2)) =
        (a * b / 2) * ((⟪v, y₁⟫ - x) - (⟪v, y₂⟫ - x)) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg ((⟪v, y₁⟫ - x) - (⟪v, y₂⟫ - x))]
  have hd : ∀ x : ℝ, ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (f x) (innerSL ℝ (gy x y)) y := fun x y ↦ by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, z⟫ - x) (innerSL ℝ v) y :=
      (innerSL ℝ v).hasFDerivAt.sub_const x
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (⟪v, z⟫ - x) ^ 2)
        ((⟪v, y⟫ - x) • innerSL ℝ v + (⟪v, y⟫ - x) • innerSL ℝ v) y := by
      simpa only [sq] using h1.fun_mul h1
    have h3 : HasFDerivAt (f x)
        ((-2⁻¹ : ℝ) • ((⟪v, y⟫ - x) • innerSL ℝ v + (⟪v, y⟫ - x) • innerSL ℝ v)) y :=
      (h2.const_smul (-2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp only [f, Pi.smul_apply, smul_eq_mul]; ring)
    refine h3.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, gy, real_inner_smul_left]
    ring
  have hlip : ∀ x₁ x₂ : ℝ, ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖gy x₁ y - gy x₂ y‖ ≤ Real.sqrt 2 * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    have hsub : gy x₁ y - gy x₂ y = (x₁ - x₂) • v := by
      simp only [gy]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, hv_norm]
    exact (mul_comm _ _).le
  have hsup : ∀ x : ℝ, sSup (Set.range (f x)) = 0 := fun x ↦ by
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, (0 : ℝ)]
    have hy₀ : ⟪v, y₀⟫ = x := by
      simpa only [add_zero] using hinner_eval x 0
    have hgreat : IsGreatest (Set.range (f x)) 0 := by
      refine ⟨⟨y₀, by simp [f, hy₀]⟩, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) zero_le_two
    exact hgreat.csSup_eq
  have hpl : ∀ x : ℝ, TauCeti.IsPolyakLojasiewicz 2 (-sSup (Set.range (f x)))
      (fun y ↦ -f x y) (fun y ↦ -gy x y) := fun x ↦ by
    rw [hsup x, neg_zero]
    refine ⟨by norm_num, fun y ↦ ⟨?_, ?_⟩⟩
    · simp only [f, neg_div, neg_neg]
      positivity
    · simp only [f, gy, neg_div, neg_neg, sub_zero, norm_neg, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hv_norm, Real.sq_sqrt zero_le_two]
      linarith
  refine ⟨f, gy, hconc, hd, hlip, hpl, fun x ↦ ?_, fun x₁ x₂ y₁ hy₁ ↦
    (norm_sub_metricProj_isMaxOn_le hd hlip hconc hpl hy₁).2⟩
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, (0 : ℝ)]
  let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x - 1, (1 : ℝ)]
  have hne : y₁ ≠ y₂ := by
    intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
    simp [y₁, y₂] at h0
  have hy₁ : ⟪v, y₁⟫ = x := by simpa only [add_zero] using hinner_eval x 0
  have hy₂ : ⟪v, y₂⟫ = x := by simpa only [sub_add_cancel] using hinner_eval (x - 1) 1
  refine ⟨y₁, y₂, hne, fun z _ ↦ ?_, fun z _ ↦ ?_⟩
  · simp only [f, hy₁, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) zero_le_two
  · simp only [f, hy₂, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) zero_le_two

end Witnesses

end Papers.arxiv_2104_14840

end
