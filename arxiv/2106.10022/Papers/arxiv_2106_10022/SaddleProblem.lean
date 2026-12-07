module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.EnvelopeDirDeriv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Convex-Concave Saddle-Point Problems, Duality Gap, and Extragradient Steps

This module formalizes the problem setup, duality gap properties, and deterministic extragradient
one-step estimates for convex-concave minimax problems on finite-dimensional real inner product
spaces under standard Lean axioms:

1. **Convex-concave saddle-point problem (`ConvexConcaveProblem`)**: nonempty compact convex
   constraint sets `domX ⊆ X` and `domY ⊆ Y` containing the origin, a jointly continuous
   convex-concave objective `obj : X → Y → ℝ`, a saddle subgradient/supergradient operator
   `gradOp : WithLp 2 (X × Y) → WithLp 2 (X × Y)`, and a Euclidean domain radius bound
   `(1 / 2) * ‖(x, y)‖² ≤ domRadius²`.
2. **Product domain and Hilbert projection API**: compactness, completeness, convexity, and
   nonemptiness of `domZ ⊆ WithLp 2 (X × Y)`, metric projection `projZ` with obtuse-angle
   characterization, `1`-Lipschitz continuity, continuity, measurability, and diameter
   bounds.
3. **Duality gap and regret reduction**: definition of `dualGap`, nonnegativity, attainment,
   saddle-point characterization (`dualGap z = 0 ↔ IsSaddlePointOn P.domX P.domY P.obj z.1 z.2`
   for `z ∈ P.domZ`), continuity on `domZ` via `Optimization.continuousOn_supEnvelope`, global
   boundedness on `domZ`, and the Jensen/subgradient reduction from the duality gap of an
   averaged iterate to the linear regret supremum over `domZ`.
4. **Deterministic Hilbert projection and extragradient estimates**: the three-point
   mirror/projection inequality, step-size norm bound `‖Π_K(c - η • g) - c‖ ≤ |η| * ‖g‖`, and
   the extragradient one-step descent inequality.
5. **Non-degenerate witness**: an explicit two-dimensional skew-symmetric bilinear saddle problem on
   `EuclideanSpace ℝ (Fin 2)` inhabiting `ConvexConcaveProblem`.

## Main declarations

- `Papers.arxiv_2106_10022.ConvexConcaveProblem`: structure bundling a compact convex-concave
  minimax problem with saddle subgradient operator and radius bound.
- `Papers.arxiv_2106_10022.ConvexConcaveProblem.domZ`,
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.projZ`, and their geometric/analytic API.
- `Papers.arxiv_2106_10022.ConvexConcaveProblem.dualGap`,
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.dualGap_eq_zero_iff_isSaddlePointOn`,
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.continuousOn_dualGap`,
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.exists_dualGap_bound`,
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.obj_sub_le_inner_gradOp`,
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.dualGap_mean_le_forall`,
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.dualGap_mean_le_of_forall`, and
  `Papers.arxiv_2106_10022.ConvexConcaveProblem.dualGap_mean_le_sSup`.
- `Papers.arxiv_2106_10022.hilbertProjection_three_point_le`,
  `Papers.arxiv_2106_10022.hilbertProjection_sub_smul_norm_le`, and
  `Papers.arxiv_2106_10022.extragradient_one_step_le`.
- `Papers.arxiv_2106_10022.canonicalBilinearProblem`.

## Source correspondence

Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):

- Section 3.1, Equations `\eqref{spp}`, `\eqref{dualgap}`,
  `\eqref{eq:gradient}`, and Assumption `\label{as:bddomain}`:
  `ConvexConcaveProblem`, `ConvexConcaveProblem.domZ`, `ConvexConcaveProblem.dualGap`.
- Appendix C, Lemma `\label{lm:gaptoregret}`:
  `ConvexConcaveProblem.obj_sub_le_inner_gradOp`, `ConvexConcaveProblem.dualGap_mean_le_forall`,
  `ConvexConcaveProblem.dualGap_mean_le_of_forall`, and
  `ConvexConcaveProblem.dualGap_mean_le_sSup`.
- Appendix B, Lemma `\label{lm:bdimprovement}` and
  Lemma `\label{lm:onestep}`:
  `hilbertProjection_sub_smul_norm_le`, `hilbertProjection_three_point_le`, and
  `extragradient_one_step_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2106_10022

/-! ### Convex-concave saddle-point problem structure -/

/-- A convex-concave minimax problem `min_{x ∈ domX} max_{y ∈ domY} obj x y` on finite-dimensional
real inner product spaces `X` and `Y`, equipped with a saddle subgradient/supergradient operator
`gradOp` and a Euclidean radius bound `domRadius`. -/
structure ConvexConcaveProblem (X Y : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] where
  /-- Feasible set for the minimization variable `x`. -/
  domX : Set X
  /-- Feasible set for the maximization variable `y`. -/
  domY : Set Y
  /-- Nonemptiness of `domX`. -/
  domX_nonempty : domX.Nonempty
  /-- Compactness of `domX`. -/
  domX_compact : IsCompact domX
  /-- Convexity of `domX`. -/
  domX_convex : Convex ℝ domX
  /-- Nonemptiness of `domY`. -/
  domY_nonempty : domY.Nonempty
  /-- Compactness of `domY`. -/
  domY_compact : IsCompact domY
  /-- Convexity of `domY`. -/
  domY_convex : Convex ℝ domY
  /-- The origin belongs to `domX`. -/
  zero_mem_domX : (0 : X) ∈ domX
  /-- The origin belongs to `domY`. -/
  zero_mem_domY : (0 : Y) ∈ domY
  /-- Objective function `obj : X → Y → ℝ`. -/
  obj : X → Y → ℝ
  /-- Convexity of `x ↦ obj x y` on `domX` for every `y ∈ domY`. -/
  obj_convex : ∀ y ∈ domY, ConvexOn ℝ domX (fun x ↦ obj x y)
  /-- Concavity of `y ↦ obj x y` on `domY` for every `x ∈ domX`. -/
  obj_concave : ∀ x ∈ domX, ConcaveOn ℝ domY (fun y ↦ obj x y)
  /-- Joint continuity of `(x, y) ↦ obj x y` on `domX ×ˢ domY`. -/
  obj_continuous : ContinuousOn (fun p : X × Y ↦ obj p.1 p.2) (domX ×ˢ domY)
  /-- Monotone saddle operator `z ↦ (∂_x obj(x, y), -∂_y obj(x, y))` on `WithLp 2 (X × Y)`. -/
  gradOp : WithLp 2 (X × Y) → WithLp 2 (X × Y)
  /-- First-order subgradient/supergradient property of `gradOp` on `domX ×ˢ domY`. -/
  gradOp_subgrad : ∀ x ∈ domX, ∀ y ∈ domY,
    (∀ x' ∈ domX, obj x y +
      inner ℝ (WithLp.ofLp (gradOp (WithLp.toLp 2 (x, y)))).1 (x' - x) ≤ obj x' y) ∧
    (∀ y' ∈ domY, obj x y' ≤ obj x y +
      inner ℝ (WithLp.ofLp (gradOp (WithLp.toLp 2 (x, y)))).2 (y - y'))
  /-- Euclidean domain radius parameter `D > 0`. -/
  domRadius : ℝ
  /-- Strict positivity of `domRadius`. -/
  domRadius_pos : 0 < domRadius
  /-- Half-squared-norm bound `(1 / 2) * ‖(x, y)‖² ≤ domRadius²` on `domX ×ˢ domY`. -/
  half_norm_sq_le : ∀ x ∈ domX, ∀ y ∈ domY,
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (x, y)‖ ^ 2 ≤ domRadius ^ 2

/-! ### Product domain and Hilbert projection API -/

section DomainAndProjection

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (P : ConvexConcaveProblem X Y)

/-- The product feasible set `domX × domY` embedded in `WithLp 2 (X × Y)`. -/
def ConvexConcaveProblem.domZ : Set (WithLp 2 (X × Y)) :=
  {z | (WithLp.ofLp z).1 ∈ P.domX ∧ (WithLp.ofLp z).2 ∈ P.domY}

/-- Definitional equality for `ConvexConcaveProblem.domZ`. -/
lemma ConvexConcaveProblem.domZ_def :
    P.domZ = {z : WithLp 2 (X × Y) | (WithLp.ofLp z).1 ∈ P.domX ∧ (WithLp.ofLp z).2 ∈ P.domY} :=
  rfl

/-- Membership characterization for `ConvexConcaveProblem.domZ`. -/
@[simp, grind =]
lemma ConvexConcaveProblem.mem_domZ_iff {z : WithLp 2 (X × Y)} :
    z ∈ P.domZ ↔ (WithLp.ofLp z).1 ∈ P.domX ∧ (WithLp.ofLp z).2 ∈ P.domY :=
  Iff.rfl

/-- The origin of `WithLp 2 (X × Y)` belongs to `P.domZ`. -/
lemma ConvexConcaveProblem.zero_mem_domZ : (0 : WithLp 2 (X × Y)) ∈ P.domZ :=
  ⟨P.zero_mem_domX, P.zero_mem_domY⟩

/-- The product feasible set `P.domZ` is nonempty. -/
lemma ConvexConcaveProblem.domZ_nonempty : P.domZ.Nonempty :=
  ⟨0, P.zero_mem_domZ⟩

/-- The product feasible set `P.domZ` is compact. -/
lemma ConvexConcaveProblem.domZ_compact : IsCompact P.domZ := by
  have hpre : P.domZ = (WithLp.prodContinuousLinearEquiv 2 ℝ X Y) ⁻¹' (P.domX ×ˢ P.domY) := by
    ext z
    rfl
  rw [hpre]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toHomeomorph.isCompact_preimage.mpr
    (P.domX_compact.prod P.domY_compact)

/-- The product feasible set `P.domZ` is complete. -/
lemma ConvexConcaveProblem.domZ_complete : IsComplete P.domZ :=
  P.domZ_compact.isComplete

/-- The product feasible set `P.domZ` is convex. -/
lemma ConvexConcaveProblem.domZ_convex : Convex ℝ P.domZ := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [ConvexConcaveProblem.mem_domZ_iff] at hz₁ hz₂ ⊢
  exact ⟨P.domX_convex hz₁.1 hz₂.1 ha hb hab, P.domY_convex hz₁.2 hz₂.2 ha hb hab⟩

/-- Euclidean metric projection onto `P.domZ`. -/
noncomputable def ConvexConcaveProblem.projZ :
    WithLp 2 (X × Y) → WithLp 2 (X × Y) :=
  GameTheory.hilbertProjection P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex

/-- Definitional equality for `ConvexConcaveProblem.projZ`. -/
lemma ConvexConcaveProblem.projZ_def :
    P.projZ = GameTheory.hilbertProjection P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex :=
  rfl

/-- The projection `P.projZ z` always belongs to `P.domZ`. -/
lemma ConvexConcaveProblem.projZ_mem (z : WithLp 2 (X × Y)) : P.projZ z ∈ P.domZ :=
  GameTheory.hilbertProjection_mem P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex z

/-- Obtuse-angle variational characterization of `P.projZ`. -/
lemma ConvexConcaveProblem.inner_projZ_le_zero (z : WithLp 2 (X × Y))
    {w : WithLp 2 (X × Y)} (hw : w ∈ P.domZ) :
    inner ℝ (z - P.projZ z) (w - P.projZ z) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero
    P.domZ_nonempty P.domZ_complete P.domZ_convex z hw

/-- Points in `P.domZ` are fixed by `P.projZ`. -/
@[simp]
lemma ConvexConcaveProblem.projZ_eq_self {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    P.projZ z = z :=
  GameTheory.hilbertProjection_eq_self P.domZ_nonempty P.domZ_complete P.domZ_convex hz

/-- Idempotence of `P.projZ`. -/
@[simp]
lemma ConvexConcaveProblem.projZ_idem (z : WithLp 2 (X × Y)) :
    P.projZ (P.projZ z) = P.projZ z :=
  GameTheory.hilbertProjection_idem P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex z

/-- Non-expansiveness (`1`-Lipschitz continuity) of `P.projZ`. -/
lemma ConvexConcaveProblem.lipschitzWith_one_projZ : LipschitzWith 1 P.projZ :=
  GameTheory.lipschitzWith_one_hilbertProjection
    P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex

/-- Continuity of `P.projZ`. -/
lemma ConvexConcaveProblem.continuous_projZ : Continuous P.projZ :=
  GameTheory.continuous_hilbertProjection
    P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex

/-- Borel measurability of `P.projZ`. -/
lemma ConvexConcaveProblem.measurable_projZ
    [MeasurableSpace (WithLp 2 (X × Y))] [BorelSpace (WithLp 2 (X × Y))] :
    Measurable P.projZ :=
  P.continuous_projZ.measurable

/-- Half-squared-norm bound `(1 / 2) * ‖z‖² ≤ P.domRadius²` for every `z ∈ P.domZ`. -/
lemma ConvexConcaveProblem.half_norm_sq_le_domZ {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ P.domRadius ^ 2 :=
  P.half_norm_sq_le (WithLp.ofLp z).1 hz.1 (WithLp.ofLp z).2 hz.2

/-- Euclidean norm bound `‖z‖ ≤ √2 * P.domRadius` for every `z ∈ P.domZ`. -/
lemma ConvexConcaveProblem.norm_le_sqrt_two_mul_domRadius
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    ‖z‖ ≤ Real.sqrt 2 * P.domRadius := by
  have hdr : 0 ≤ P.domRadius := P.domRadius_pos.le
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * P.domRadius) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [P.half_norm_sq_le_domZ hz]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Pairwise half-squared-distance bound `(1 / 2) * ‖z - w‖² ≤ 4 * P.domRadius²` on `P.domZ`. -/
lemma ConvexConcaveProblem.half_norm_sub_sq_le
    {z w : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) (hw : w ∈ P.domZ) :
    (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ 4 * P.domRadius ^ 2 := by
  have htri : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  have hsq : ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg (z - w), norm_nonneg z, norm_nonneg w, sq_nonneg (‖z‖ - ‖w‖)]
  linarith [P.half_norm_sq_le_domZ hz, P.half_norm_sq_le_domZ hw]

end DomainAndProjection

/-! ### Duality gap and regret reduction -/

section DualityGap

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (P : ConvexConcaveProblem X Y)

/-- Duality gap of a candidate point `z = (x, y)` over `P.domX × P.domY`:
`sup_{y' ∈ domY} obj x y' - inf_{x' ∈ domX} obj x' y`. -/
noncomputable def ConvexConcaveProblem.dualGap (z : WithLp 2 (X × Y)) : ℝ :=
  sSup ((fun y' ↦ P.obj (WithLp.ofLp z).1 y') '' P.domY) -
    sInf ((fun x' ↦ P.obj x' (WithLp.ofLp z).2) '' P.domX)

/-- Definitional equality for `ConvexConcaveProblem.dualGap`. -/
lemma ConvexConcaveProblem.dualGap_def (z : WithLp 2 (X × Y)) :
    P.dualGap z =
      sSup ((fun y' ↦ P.obj (WithLp.ofLp z).1 y') '' P.domY) -
        sInf ((fun x' ↦ P.obj x' (WithLp.ofLp z).2) '' P.domX) :=
  rfl

private lemma continuousOn_obj_snd {x : X} (hx : x ∈ P.domX) :
    ContinuousOn (fun y' ↦ P.obj x y') P.domY :=
  P.obj_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hy ↦ ⟨hx, hy⟩

private lemma continuousOn_obj_fst {y : Y} (hy : y ∈ P.domY) :
    ContinuousOn (fun x' ↦ P.obj x' y) P.domX :=
  P.obj_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, hy⟩

private lemma exists_dualGap_attained {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    ∃ xStar ∈ P.domX, ∃ yStar ∈ P.domY,
      P.dualGap z = P.obj (WithLp.ofLp z).1 yStar - P.obj xStar (WithLp.ofLp z).2 := by
  obtain ⟨yStar, hyStar, hyMax⟩ :=
    P.domY_compact.exists_isMaxOn P.domY_nonempty (continuousOn_obj_snd P hz.1)
  obtain ⟨xStar, hxStar, hxMin⟩ :=
    P.domX_compact.exists_isMinOn P.domX_nonempty (continuousOn_obj_fst P hz.2)
  have hSup : sSup ((fun y' ↦ P.obj (WithLp.ofLp z).1 y') '' P.domY) =
      P.obj (WithLp.ofLp z).1 yStar := by
    apply le_antisymm
    · refine csSup_le (P.domY_nonempty.image _) ?_
      rintro _ ⟨y', hy', rfl⟩
      exact hyMax hy'
    · exact le_csSup
        (P.domY_compact.image_of_continuousOn (continuousOn_obj_snd P hz.1)).bddAbove
        ⟨yStar, hyStar, rfl⟩
  have hInf : sInf ((fun x' ↦ P.obj x' (WithLp.ofLp z).2) '' P.domX) =
      P.obj xStar (WithLp.ofLp z).2 := by
    apply le_antisymm
    · exact csInf_le
        (P.domX_compact.image_of_continuousOn (continuousOn_obj_fst P hz.2)).bddBelow
        ⟨xStar, hxStar, rfl⟩
    · refine le_csInf (P.domX_nonempty.image _) ?_
      rintro _ ⟨x', hx', rfl⟩
      exact hxMin hx'
  exact ⟨xStar, hxStar, yStar, hyStar, by rw [ConvexConcaveProblem.dualGap_def, hSup, hInf]⟩

/-- For any `z ∈ P.domZ`, `x' ∈ P.domX`, and `y' ∈ P.domY`, the primal-dual difference
`obj z.1 y' - obj x' z.2` is bounded above by `P.dualGap z`. -/
theorem ConvexConcaveProblem.sub_le_dualGap {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ)
    {x' : X} (hx' : x' ∈ P.domX) {y' : Y} (hy' : y' ∈ P.domY) :
    P.obj (WithLp.ofLp z).1 y' - P.obj x' (WithLp.ofLp z).2 ≤ P.dualGap z := by
  have hSup : P.obj (WithLp.ofLp z).1 y' ≤
      sSup ((fun y'' ↦ P.obj (WithLp.ofLp z).1 y'') '' P.domY) :=
    le_csSup
      (P.domY_compact.image_of_continuousOn (continuousOn_obj_snd P hz.1)).bddAbove
      ⟨y', hy', rfl⟩
  have hInf : sInf ((fun x'' ↦ P.obj x'' (WithLp.ofLp z).2) '' P.domX) ≤
      P.obj x' (WithLp.ofLp z).2 :=
    csInf_le
      (P.domX_compact.image_of_continuousOn (continuousOn_obj_fst P hz.2)).bddBelow
      ⟨x', hx', rfl⟩
  rw [ConvexConcaveProblem.dualGap_def]
  linarith

/-- Characterization of upper bounds on `P.dualGap z` for `z ∈ P.domZ`. -/
theorem ConvexConcaveProblem.dualGap_le_iff {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) {b : ℝ} :
    P.dualGap z ≤ b ↔
      ∀ x' ∈ P.domX, ∀ y' ∈ P.domY,
        P.obj (WithLp.ofLp z).1 y' - P.obj x' (WithLp.ofLp z).2 ≤ b := by
  refine ⟨fun h x' hx' y' hy' ↦ (P.sub_le_dualGap hz hx' hy').trans h, fun h ↦ ?_⟩
  obtain ⟨xStar, hxStar, yStar, hyStar, heq⟩ := exists_dualGap_attained P hz
  rw [heq]
  exact h xStar hxStar yStar hyStar

/-- Nonnegativity of `P.dualGap z` for every feasible point `z ∈ P.domZ`. -/
theorem ConvexConcaveProblem.dualGap_nonneg {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    0 ≤ P.dualGap z := by
  simpa using P.sub_le_dualGap hz hz.1 hz.2

/-- A feasible point `z ∈ P.domZ` has zero duality gap if and only if its components form a
saddle point of `P.obj` on `P.domX × P.domY`. -/
theorem ConvexConcaveProblem.dualGap_eq_zero_iff_isSaddlePointOn
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    P.dualGap z = 0 ↔
      IsSaddlePointOn P.domX P.domY P.obj (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by
  have hnn : 0 ≤ P.dualGap z := P.dualGap_nonneg hz
  rw [le_antisymm_iff, and_iff_left hnn, P.dualGap_le_iff hz]
  simp only [IsSaddlePointOn, sub_nonpos]

/-- Continuity of `P.dualGap` on the product feasible set `P.domZ`. -/
theorem ConvexConcaveProblem.continuousOn_dualGap : ContinuousOn P.dualGap P.domZ := by
  let Φ₁ : Y → WithLp 2 (X × Y) → ℝ := fun y' z ↦ P.obj (WithLp.ofLp z).1 y'
  let Φ₂ : X → WithLp 2 (X × Y) → ℝ := fun x' z ↦ -P.obj x' (WithLp.ofLp z).2
  have hofLp : Continuous (fun z : WithLp 2 (X × Y) ↦ WithLp.ofLp z) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).continuous
  have hcont₁ : ContinuousOn (fun q : Y × WithLp 2 (X × Y) ↦ Φ₁ q.1 q.2) (P.domY ×ˢ P.domZ) := by
    refine P.obj_continuous.comp
      ((continuous_fst.comp (hofLp.comp continuous_snd)).prodMk continuous_fst).continuousOn ?_
    rintro ⟨y', z⟩ ⟨hy', hz⟩
    exact ⟨hz.1, hy'⟩
  have hcont₂ : ContinuousOn (fun q : X × WithLp 2 (X × Y) ↦ Φ₂ q.1 q.2) (P.domX ×ˢ P.domZ) := by
    refine ContinuousOn.neg (P.obj_continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp (hofLp.comp continuous_snd))).continuousOn ?_)
    rintro ⟨x', z⟩ ⟨hx', hz⟩
    exact ⟨hx', hz.2⟩
  have hEnv₁ : ContinuousOn (Optimization.supEnvelope P.domY Φ₁) P.domZ :=
    Optimization.continuousOn_supEnvelope P.domY_nonempty P.domY_compact hcont₁
  have hEnv₂ : ContinuousOn (Optimization.supEnvelope P.domX Φ₂) P.domZ :=
    Optimization.continuousOn_supEnvelope P.domX_nonempty P.domX_compact hcont₂
  have heq : P.dualGap = fun z ↦
      Optimization.supEnvelope P.domY Φ₁ z + Optimization.supEnvelope P.domX Φ₂ z := by
    ext z
    rw [ConvexConcaveProblem.dualGap_def, Optimization.supEnvelope_def,
      Optimization.supEnvelope_def, Real.sInf_def, sub_neg_eq_add]
    congr 2
    ext r
    simp only [Set.mem_neg, Set.mem_image, Φ₂]
    constructor
    · rintro ⟨x', hx', hfx⟩
      exact ⟨x', hx', neg_eq_iff_eq_neg.mpr hfx⟩
    · rintro ⟨x', hx', hfx⟩
      exact ⟨x', hx', by linarith⟩
  rw [heq]
  exact hEnv₁.add hEnv₂

/-- Global uniform bound on `|P.dualGap z|` over the compact feasible set `P.domZ`. -/
theorem ConvexConcaveProblem.exists_dualGap_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ P.domZ, |P.dualGap z| ≤ B := by
  obtain ⟨zMax, _, hzMax⟩ :=
    P.domZ_compact.exists_isMaxOn P.domZ_nonempty P.continuousOn_dualGap.abs
  exact ⟨|P.dualGap zMax|, abs_nonneg _, fun z hz ↦ hzMax hz⟩

/-- Pointwise variational inequality bound on the primal-dual gap via `P.gradOp`: for all
`z, w ∈ P.domZ`, `obj z.1 w.2 - obj w.1 z.2 ≤ inner ℝ (z - w) (P.gradOp z)`. -/
theorem ConvexConcaveProblem.obj_sub_le_inner_gradOp :
    ∀ z ∈ P.domZ, ∀ w ∈ P.domZ,
      P.obj (WithLp.ofLp z).1 (WithLp.ofLp w).2 -
        P.obj (WithLp.ofLp w).1 (WithLp.ofLp z).2 ≤
        inner ℝ (z - w) (P.gradOp z) := by
  intro z hz w hw
  obtain ⟨hconv, hconc⟩ := P.gradOp_subgrad (WithLp.ofLp z).1 hz.1 (WithLp.ofLp z).2 hz.2
  have h1 := hconv (WithLp.ofLp w).1 hw.1
  have h2 := hconc (WithLp.ofLp w).2 hw.2
  have hinner : inner ℝ (z - w) (P.gradOp z) =
      inner ℝ (WithLp.ofLp (P.gradOp z)).1 ((WithLp.ofLp z).1 - (WithLp.ofLp w).1) +
        inner ℝ (WithLp.ofLp (P.gradOp z)).2 ((WithLp.ofLp z).2 - (WithLp.ofLp w).2) := by
    rw [WithLp.prod_inner_apply]
    have h1c : inner ℝ (WithLp.ofLp (z - w)).1 (WithLp.ofLp (P.gradOp z)).1 =
        inner ℝ (WithLp.ofLp (P.gradOp z)).1 ((WithLp.ofLp z).1 - (WithLp.ofLp w).1) :=
      real_inner_comm _ _
    have h2c : inner ℝ (WithLp.ofLp (z - w)).2 (WithLp.ofLp (P.gradOp z)).2 =
        inner ℝ (WithLp.ofLp (P.gradOp z)).2 ((WithLp.ofLp z).2 - (WithLp.ofLp w).2) :=
      real_inner_comm _ _
    rw [h1c, h2c]
  have hsub1 : (WithLp.ofLp z).1 - (WithLp.ofLp w).1 = -((WithLp.ofLp w).1 - (WithLp.ofLp z).1) :=
    by abel
  rw [hinner, hsub1, inner_neg_right]
  linarith

/-- Pointwise-in-`w` Jensen/subgradient bound for the mean iterate over a nonempty finite index
set `s`: for every `w ∈ P.domZ`,
`s.card * (obj z̄.1 w.2 - obj w.1 z̄.2) ≤ ∑ i ∈ s, inner ℝ (z i - w) (P.gradOp (z i))`. -/
theorem ConvexConcaveProblem.dualGap_mean_le_forall
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {z : ι → WithLp 2 (X × Y)} (hz : ∀ i ∈ s, z i ∈ P.domZ)
    {w : WithLp 2 (X × Y)} (hw : w ∈ P.domZ) :
    (s.card : ℝ) *
      (P.obj (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).1 (WithLp.ofLp w).2 -
        P.obj (WithLp.ofLp w).1 (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).2) ≤
      ∑ i ∈ s, inner ℝ (z i - w) (P.gradOp (z i)) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hw0 : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hconv : P.obj (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).1 (WithLp.ofLp w).2 ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, P.obj (WithLp.ofLp (z i)).1 (WithLp.ofLp w).2 := by
    have hj := (P.obj_convex (WithLp.ofLp w).2 hw.2).map_sum_le hw0 hw1
      (fun i hi ↦ (hz i hi).1)
    simp only [smul_eq_mul] at hj
    have hfst : (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).1 =
        ∑ i ∈ s, (s.card : ℝ)⁻¹ • (WithLp.ofLp (z i)).1 := by
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Prod.fst_sum, Finset.smul_sum]
      rfl
    rw [hfst, Finset.mul_sum]
    exact hj
  have hconc : (s.card : ℝ)⁻¹ * ∑ i ∈ s, P.obj (WithLp.ofLp w).1 (WithLp.ofLp (z i)).2 ≤
      P.obj (WithLp.ofLp w).1 (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).2 := by
    have hj := (P.obj_concave (WithLp.ofLp w).1 hw.1).le_map_sum hw0 hw1
      (fun i hi ↦ (hz i hi).2)
    simp only [smul_eq_mul] at hj
    have hsnd : (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).2 =
        ∑ i ∈ s, (s.card : ℝ)⁻¹ • (WithLp.ofLp (z i)).2 := by
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Prod.snd_sum, Finset.smul_sum]
      rfl
    rw [hsnd, Finset.mul_sum]
    exact hj
  have hmul : (s.card : ℝ) *
      (P.obj (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).1 (WithLp.ofLp w).2 -
        P.obj (WithLp.ofLp w).1 (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).2) ≤
      ∑ i ∈ s, (P.obj (WithLp.ofLp (z i)).1 (WithLp.ofLp w).2 -
        P.obj (WithLp.ofLp w).1 (WithLp.ofLp (z i)).2) := by
    have hdiff : P.obj (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).1 (WithLp.ofLp w).2 -
        P.obj (WithLp.ofLp w).1 (WithLp.ofLp (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i)).2 ≤
        (s.card : ℝ)⁻¹ * ∑ i ∈ s, (P.obj (WithLp.ofLp (z i)).1 (WithLp.ofLp w).2 -
          P.obj (WithLp.ofLp w).1 (WithLp.ofLp (z i)).2) := by
      rw [Finset.sum_sub_distrib, mul_sub]
      linarith
    have hle := mul_le_mul_of_nonneg_left hdiff hcard_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hle
  exact hmul.trans (Finset.sum_le_sum fun i hi ↦ P.obj_sub_le_inner_gradOp (z i) (hz i hi) w hw)

/-- Supremum regret bound for the duality gap of the mean iterate over a nonempty finite index
set `s`:
`s.card * P.dualGap ((s.card : ℝ)⁻¹ • ∑ i ∈ s, z i)` is bounded above by
`sSup ((fun w ↦ ∑ i ∈ s, ⟪z i - w, gradOp (z i)⟫) '' P.domZ)`. -/
theorem ConvexConcaveProblem.dualGap_mean_le_sSup
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {z : ι → WithLp 2 (X × Y)} (hz : ∀ i ∈ s, z i ∈ P.domZ) :
    (s.card : ℝ) * P.dualGap (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i) ≤
      sSup ((fun w ↦ ∑ i ∈ s, inner ℝ (z i - w) (P.gradOp (z i))) '' P.domZ) := by
  classical
  have hcont : Continuous (fun w : WithLp 2 (X × Y) ↦
      ∑ i ∈ s, inner ℝ (z i - w) (P.gradOp (z i))) := by
    clear hs hz
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact ((continuous_const.sub continuous_id).inner continuous_const).add ih
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  set zBar : WithLp 2 (X × Y) := ((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i
  have hzBar : zBar ∈ P.domZ := by
    have hsum : zBar = ∑ i ∈ s, (s.card : ℝ)⁻¹ • z i := by rw [← Finset.smul_sum]
    rw [hsum]
    exact P.domZ_convex.sum_mem (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]) hz
  obtain ⟨xStar, hxStar, yStar, hyStar, hgap⟩ := exists_dualGap_attained P hzBar
  set wStar : WithLp 2 (X × Y) := WithLp.toLp 2 (xStar, yStar)
  have hwStar : wStar ∈ P.domZ := ⟨hxStar, hyStar⟩
  have hle1 : (s.card : ℝ) * P.dualGap zBar ≤
      ∑ i ∈ s, inner ℝ (z i - wStar) (P.gradOp (z i)) := by
    rw [hgap]
    exact P.dualGap_mean_le_forall hs hz hwStar
  have hbdd : BddAbove ((fun w ↦ ∑ i ∈ s, inner ℝ (z i - w) (P.gradOp (z i))) '' P.domZ) :=
    (P.domZ_compact.image hcont).bddAbove
  exact hle1.trans (le_csSup hbdd ⟨wStar, hwStar, rfl⟩)

/-- Universal-bound corollary for the duality gap of the mean iterate: if `B` upper-bounds
`∑ i ∈ s, inner ℝ (z i - w) (P.gradOp (z i))` uniformly over `w ∈ P.domZ`, then
`(s.card : ℝ) * P.dualGap ((s.card : ℝ)⁻¹ • ∑ i ∈ s, z i) ≤ B`. -/
theorem ConvexConcaveProblem.dualGap_mean_le_of_forall
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {z : ι → WithLp 2 (X × Y)} (hz : ∀ i ∈ s, z i ∈ P.domZ)
    {B : ℝ} (hB : ∀ w ∈ P.domZ, ∑ i ∈ s, inner ℝ (z i - w) (P.gradOp (z i)) ≤ B) :
    (s.card : ℝ) * P.dualGap (((s.card : ℝ)⁻¹) • ∑ i ∈ s, z i) ≤ B := by
  refine (P.dualGap_mean_le_sSup hs hz).trans (csSup_le (P.domZ_nonempty.image _) ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact hB w hw

end DualityGap

/-! ### Deterministic Hilbert projection and extragradient lemmas -/

section ExtragradientLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-point mirror-descent / Hilbert-projection inequality: for a nonempty complete convex
subset `K` of a real inner product space `E`, points `c, g, b : E` with `b ∈ K`, and
`aStar := GameTheory.hilbertProjection K hne hcomp hconv (c - g)`,
`⟪g, aStar - b⟫ ≤ (1 / 2) * ‖b - c‖² - (1 / 2) * ‖b - aStar‖² - (1 / 2) * ‖aStar - c‖²`. -/
theorem hilbertProjection_three_point_le
    (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (c g b : E) (hb : b ∈ K) :
    let aStar := GameTheory.hilbertProjection K hne hcomp hconv (c - g)
    inner ℝ g (aStar - b) ≤
      (1 / 2 : ℝ) * ‖b - c‖ ^ 2 - (1 / 2 : ℝ) * ‖b - aStar‖ ^ 2 -
        (1 / 2 : ℝ) * ‖aStar - c‖ ^ 2 := by
  intro aStar
  have hproj : inner ℝ ((c - g) - aStar) (b - aStar) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (c - g) hb
  have hsplit : (c - g) - aStar = (c - aStar) - g := by abel
  have hneg : b - aStar = -(aStar - b) := by abel
  rw [hsplit, inner_sub_left, hneg, inner_neg_right, inner_neg_right] at hproj
  have hpol : ‖b - c‖ ^ 2 =
      ‖b - aStar‖ ^ 2 + 2 * inner ℝ (b - aStar) (aStar - c) + ‖aStar - c‖ ^ 2 := by
    have hbc : b - c = (b - aStar) + (aStar - c) := by abel
    rw [hbc, norm_add_sq_real]
  have hsymm :
      inner ℝ (c - aStar) (aStar - b) = inner ℝ (b - aStar) (aStar - c) := by
    have hca : c - aStar = -(aStar - c) := by abel
    have hab : aStar - b = -(b - aStar) := by abel
    rw [hca, hab, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
  rw [hsymm] at hproj
  linarith

/-- Step-size norm bound for a projected gradient step from `c ∈ K`:
`‖GameTheory.hilbertProjection K hne hcomp hconv (c - η • g) - c‖ ≤ |η| * ‖g‖`. -/
theorem hilbertProjection_sub_smul_norm_le
    (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {c : E} (hc : c ∈ K) (η : ℝ) (g : E) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv (c - η • g) - c‖ ≤ |η| * ‖g‖ := by
  calc ‖GameTheory.hilbertProjection K hne hcomp hconv (c - η • g) - c‖
      = ‖GameTheory.hilbertProjection K hne hcomp hconv (c - η • g) -
          GameTheory.hilbertProjection K hne hcomp hconv c‖ := by
        rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv hc]
    _ ≤ ‖(c - η • g) - c‖ := by
        simpa [dist_eq_norm] using
          (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
            (c - η • g) c
    _ = |η| * ‖g‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

/-- One-step extragradient descent inequality on a nonempty complete convex set `K`:
for `c, M, g, z : E` with `z ∈ K` and `0 < η`, setting
`zMid := Π_K(c - η • M)` and `zNext := Π_K(c - η • g)`,
`⟪zMid - z, g⟫ ≤ (1 / η) * ((1 / 2) * ‖z - c‖² - (1 / 2) * ‖z - zNext‖²)`
`- (1 / η) * ((1 / 2) * ‖zMid - c‖² + (1 / 2) * ‖zMid - zNext‖²) + ‖g - M‖ * ‖zMid - zNext‖`. -/
theorem extragradient_one_step_le
    (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (c M g : E) {z : E} (hz : z ∈ K) {η : ℝ} (hη : 0 < η) :
    let zMid := GameTheory.hilbertProjection K hne hcomp hconv (c - η • M)
    let zNext := GameTheory.hilbertProjection K hne hcomp hconv (c - η • g)
    inner ℝ (zMid - z) g ≤
      (1 / η) * ((1 / 2 : ℝ) * ‖z - c‖ ^ 2 - (1 / 2 : ℝ) * ‖z - zNext‖ ^ 2) -
        (1 / η) * ((1 / 2 : ℝ) * ‖zMid - c‖ ^ 2 + (1 / 2 : ℝ) * ‖zMid - zNext‖ ^ 2) +
        ‖g - M‖ * ‖zMid - zNext‖ := by
  intro zMid zNext
  have hzNext : zNext ∈ K :=
    GameTheory.hilbertProjection_mem K hne hcomp hconv (c - η • g)
  have h3_mid := hilbertProjection_three_point_le K hne hcomp hconv c (η • M) zNext hzNext
  change inner ℝ (η • M) (zMid - zNext) ≤
    (1 / 2 : ℝ) * ‖zNext - c‖ ^ 2 - (1 / 2 : ℝ) * ‖zNext - zMid‖ ^ 2 -
      (1 / 2 : ℝ) * ‖zMid - c‖ ^ 2 at h3_mid
  have h3_next := hilbertProjection_three_point_le K hne hcomp hconv c (η • g) z hz
  change inner ℝ (η • g) (zNext - z) ≤
    (1 / 2 : ℝ) * ‖z - c‖ ^ 2 - (1 / 2 : ℝ) * ‖z - zNext‖ ^ 2 -
      (1 / 2 : ℝ) * ‖zNext - c‖ ^ 2 at h3_next
  simp only [inner_smul_left, conj_trivial] at h3_mid h3_next
  have hinv_nn : 0 ≤ 1 / η := by positivity
  have hmid_div : inner ℝ M (zMid - zNext) ≤
      (1 / η) * ((1 / 2 : ℝ) * ‖zNext - c‖ ^ 2 - (1 / 2 : ℝ) * ‖zMid - zNext‖ ^ 2 -
        (1 / 2 : ℝ) * ‖zMid - c‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h3_mid hinv_nn
    rw [← mul_assoc, one_div_mul_cancel hη.ne', one_mul, norm_sub_rev zNext zMid] at hmul
    exact hmul
  have hnext_div : inner ℝ g (zNext - z) ≤
      (1 / η) * ((1 / 2 : ℝ) * ‖z - c‖ ^ 2 - (1 / 2 : ℝ) * ‖z - zNext‖ ^ 2 -
        (1 / 2 : ℝ) * ‖zNext - c‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h3_next hinv_nn
    rw [← mul_assoc, one_div_mul_cancel hη.ne', one_mul] at hmul
    exact hmul
  have hcs : inner ℝ (g - M) (zMid - zNext) ≤ ‖g - M‖ * ‖zMid - zNext‖ :=
    real_inner_le_norm (g - M) (zMid - zNext)
  have hdecomp : inner ℝ (zMid - z) g =
      inner ℝ (g - M) (zMid - zNext) + inner ℝ M (zMid - zNext) + inner ℝ g (zNext - z) := by
    have hcomm : inner ℝ (zMid - z) g = inner ℝ g (zMid - z) := real_inner_comm _ _
    have hzmid : zMid - z = (zMid - zNext) + (zNext - z) := by abel
    rw [hcomm, hzmid, inner_add_right, inner_sub_left]
    ring
  rw [hdecomp]
  linarith

end ExtragradientLemmas

/-! ### Canonical non-degenerate witness -/

section CanonicalWitness

/-- Canonical two-dimensional skew-symmetric bilinear saddle-point problem on
`[-1, 1]² × [-1, 1]² ⊆ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` with
`obj x y = x₀ y₁ - x₁ y₀` and `domRadius = √2`. -/
noncomputable def canonicalBilinearProblem :
    ConvexConcaveProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  domX := {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}
  domY := {y | ∀ i : Fin 2, y i ∈ Set.Icc (-1 : ℝ) 1}
  domX_nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  domX_compact := by
    have hpre : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1} =
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Icc (-1 : ℝ) 1) ∩
          ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Icc (-1 : ℝ) 1) := by
      ext x
      simp [Fin.forall_fin_two]
    rw [hpre]
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hcl : IsClosed
        (((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Icc (-1 : ℝ) 1) ∩
          ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Icc (-1 : ℝ) 1)) :=
      (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      hcl fun x hx ↦ ?_
    rw [← hpre] at hx
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rcases hx 0 with ⟨_, _⟩
      rcases hx 1 with ⟨_, _⟩
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  domX_convex := fun _ hx _ hy _ _ ha hb hab i ↦
    convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab
  domY_nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  domY_compact := by
    have hpre : {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Set.Icc (-1 : ℝ) 1} =
        ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ⁻¹' Set.Icc (-1 : ℝ) 1) ∩
          ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ⁻¹' Set.Icc (-1 : ℝ) 1) := by
      ext y
      simp [Fin.forall_fin_two]
    rw [hpre]
    have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hcl : IsClosed
        (((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ⁻¹' Set.Icc (-1 : ℝ) 1) ∩
          ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ⁻¹' Set.Icc (-1 : ℝ) 1)) :=
      (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      hcl fun y hy ↦ ?_
    rw [← hpre] at hy
    rw [mem_closedBall_zero_iff]
    have hsq : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rcases hy 0 with ⟨_, _⟩
      rcases hy 1 with ⟨_, _⟩
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  domY_convex := fun _ hx _ hy _ _ ha hb hab i ↦
    convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab
  zero_mem_domX := fun _ ↦ ⟨by norm_num, by norm_num⟩
  zero_mem_domY := fun _ ↦ ⟨by norm_num, by norm_num⟩
  obj x y := x 0 * y 1 - x 1 * y 0
  obj_convex y _ := by
    refine ⟨fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab,
      fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  obj_concave x _ := by
    refine ⟨fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab,
      fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  obj_continuous := by
    refine Continuous.continuousOn ?_
    have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
    have g0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
    have g1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
    exact (h0.mul g1).sub (h1.mul g0)
  gradOp z := WithLp.toLp 2
    (WithLp.toLp 2 ![(WithLp.ofLp z).2 1, -(WithLp.ofLp z).2 0],
     WithLp.toLp 2 ![(WithLp.ofLp z).1 1, -(WithLp.ofLp z).1 0])
  gradOp_subgrad x _ y _ := by
    constructor
    · intro x' _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · intro y' _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  domRadius := Real.sqrt 2
  domRadius_pos := Real.sqrt_pos.mpr (by norm_num)
  half_norm_sq_le x hx y hy := by
    rw [Real.sq_sqrt (by norm_num)]
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rcases hx 0 with ⟨_, _⟩
    rcases hx 1 with ⟨_, _⟩
    rcases hy 0 with ⟨_, _⟩
    rcases hy 1 with ⟨_, _⟩
    nlinarith

end CanonicalWitness

end Papers.arxiv_2106_10022
