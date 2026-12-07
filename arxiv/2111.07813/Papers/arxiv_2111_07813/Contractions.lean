module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 5", arXiv:2111.07813 (v3), https://arxiv.org/abs/2111.07813.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07813.Preliminaries
public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.OrbitalCompleteness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Contraction Assertions in Digital Metric Spaces

Formalization of Section 3 of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital
Topology, 5* (`arXiv:2111.07813v3`), covering Kannan, generalized Kannan, Zamfirescu, and Rhoades
digital contractions, Boxer's analyses of the flawed proof steps and broken example in Jyoti and
Rani (2018), and complete fixed point proofs via canonical `PaperLib` contraction results.

## Main declarations

- **Kannan digital contractions (Section 3.1, Figures 1–2)**:
  - `Papers.arxiv_2111_07813.IsKannanDigitalContraction`,
    `Papers.arxiv_2111_07813.isKannanDigitalContraction_iff_exists_isKannanContraction`,
    `Papers.arxiv_2111_07813.kannan_proof_step_iff`,
    `Papers.arxiv_2111_07813.not_cauchySeq_of_step_nondecreasing`,
    `Papers.arxiv_2111_07813.kannanContraction_not_digitallyContinuous`,
    `Papers.arxiv_2111_07813.kannan_fixed_point`,
    `Papers.arxiv_2111_07813.kannan_fixed_point_lattice`,
    `Papers.arxiv_2111_07813.kannan_fixed_point_digitalImage`.
- **Example of pp. 10769–10770 (Section 3.2, Figure 3)**:
  - `Papers.arxiv_2111_07813.jrExampleDist`, `Papers.arxiv_2111_07813.jrExampleMap`,
    `Papers.arxiv_2111_07813.jrExampleDist_not_metric`,
    `Papers.arxiv_2111_07813.jrExampleMap_not_mem`,
    `Papers.arxiv_2111_07813.jrExampleMap_two_fixed_points`.
- **Generalized Kannan contractions (Section 3.3, Figure 4)**:
  - `Papers.arxiv_2111_07813.IsGenKannanContraction`,
    `Papers.arxiv_2111_07813.genKannan_eq1_not_decreasing`,
    `Papers.arxiv_2111_07813.genKannan_iterate_ineq`,
    `Papers.arxiv_2111_07813.genKannan_eq2_not_imply_Y_single`,
    `Papers.arxiv_2111_07813.genKannan_fixed_point`,
    `Papers.arxiv_2111_07813.genKannan_fixed_point_lattice`,
    `Papers.arxiv_2111_07813.genKannan_fixed_point_digitalImage`.
- **Zamfirescu digital contractions (Section 3.4, Figures 5–6)**:
  - `Papers.arxiv_2111_07813.zamfirescuMax`,
    `Papers.arxiv_2111_07813.IsZamfirescuContraction`,
    `Papers.arxiv_2111_07813.zamfirescu_case1_of_all_eq`,
    `Papers.arxiv_2111_07813.zamfirescu_case2_iff`,
    `Papers.arxiv_2111_07813.zamfirescu_case3_bound`,
    `Papers.arxiv_2111_07813.zamfirescu_fixed_point`,
    `Papers.arxiv_2111_07813.zamfirescu_fixed_point_lattice`,
    `Papers.arxiv_2111_07813.zamfirescu_fixed_point_digitalImage`.
- **Rhoades digital contractions (Section 3.5, Figures 7–8)**:
  - `Papers.arxiv_2111_07813.rhoadesMax`,
    `Papers.arxiv_2111_07813.IsRhoadesContraction`,
    `Papers.arxiv_2111_07813.rhoades_case1_of_all_eq`,
    `Papers.arxiv_2111_07813.rhoades_case2_fixed_point`,
    `Papers.arxiv_2111_07813.rhoades_case2_iff`,
    `Papers.arxiv_2111_07813.rhoades_case3_zero`,
    `Papers.arxiv_2111_07813.rhoades_case4_eq`,
    `Papers.arxiv_2111_07813.rhoades_fixed_point`,
    `Papers.arxiv_2111_07813.rhoades_fixed_point_lattice`,
    `Papers.arxiv_2111_07813.rhoades_fixed_point_digitalImage`.

## Source correspondence

- `4-4-22notInAGTformat.tex`, Section 3 (`lines 556–882`),
  Figures 1–8 (`J-R-KannanDef.eps`, `J-R-KannanAssert.eps`, `J-R-exl-p10769.eps`,
  `J-R-Kannan.eps`, `MishraDef3.2.eps`, `J-R-Zamf.eps`, `J-R-RhoadesDef.eps`,
  `J-R-RhoadesAssert.eps`), and Equations `(1)`–`(3)`.
-/

public section

namespace Papers.arxiv_2111_07813

open Filter Topology

/-! ### Section 3.1: Kannan digital contractions -/

/-- A self-map `T : X → X` on a metric space `(X, d)` is a Kannan digital contraction (Figure 1)
if there exists `λ ∈ (0, 1/2)` such that `d(T x, T y) ≤ λ (d(x, T x) + d(y, T y))` for all
`x, y ∈ X`. -/
def IsKannanDigitalContraction {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 / 2 ∧
    ∀ x y : X, dist (T x) (T y) ≤ lam * (dist x (T x) + dist y (T y))

/-- Definitional unfolding of `IsKannanDigitalContraction`. -/
lemma isKannanDigitalContraction_def {X : Type*} [MetricSpace X] (T : X → X) :
    IsKannanDigitalContraction T =
      (∃ lam : ℝ, 0 < lam ∧ lam < 1 / 2 ∧
        ∀ x y : X, dist (T x) (T y) ≤ lam * (dist x (T x) + dist y (T y))) := by
  rfl

/-- Bridge to canonical `IsKannanContraction` from `PaperLib`: `IsKannanDigitalContraction T`
holds if and only if `IsKannanContraction lam T` holds for some strictly positive `lam : ℝ`. -/
theorem isKannanDigitalContraction_iff_exists_isKannanContraction {X : Type*} [MetricSpace X]
    {T : X → X} :
    IsKannanDigitalContraction T ↔ ∃ lam : ℝ, 0 < lam ∧ _root_.IsKannanContraction lam T := by
  constructor
  · rintro ⟨lam, h0, h1, hcontr⟩
    exact ⟨lam, h0, (_root_.isKannanContraction_iff).mpr ⟨h0.le, h1, hcontr⟩⟩
  · rintro ⟨lam, h0, hK⟩
    rcases (_root_.isKannanContraction_iff).mp hK with ⟨_, h1, hcontr⟩
    exact ⟨lam, h0, h1, hcontr⟩

/-- Equivalence verifying Boxer's first critique of the Kannan contraction proof: for `λ > 0`,
`λ [d(xₙ, xₙ₋₁) + d(xₙ₋₁, xₙ₋₂)] ≤ 2λ d(xₙ, xₙ₋₁)` holds if and only if
`d(xₙ₋₁, xₙ₋₂) ≤ d(xₙ, xₙ₋₁)`. -/
theorem kannan_proof_step_iff {X : Type*} [MetricSpace X] (x : ℕ → X)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    lam * (dist (x n) (x (n - 1)) + dist (x (n - 1)) (x (n - 2))) ≤
        2 * lam * dist (x n) (x (n - 1)) ↔
      dist (x (n - 1)) (x (n - 2)) ≤ dist (x n) (x (n - 1)) := by
  constructor <;> intro h <;> nlinarith

/-- If step distances `d(xₙ₊₁, xₙ)` are non-decreasing from an index `k` onward and
`d(xₖ₊₁, xₖ) > 0`, then `{xₙ}` is not a Cauchy sequence. -/
theorem not_cauchySeq_of_step_nondecreasing {X : Type*} [MetricSpace X] (x : ℕ → X)
    (k : ℕ) (hpos : 0 < dist (x (k + 1)) (x k))
    (hstep : ∀ n ≥ k, dist (x (n + 1)) (x n) ≤ dist (x (n + 2)) (x (n + 1))) :
    ¬ CauchySeq x := by
  have hge : ∀ m : ℕ, dist (x (k + 1)) (x k) ≤ dist (x (k + m + 1)) (x (k + m)) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hk : k ≤ k + r := Nat.le_add_right k r
      have hsr : k + (r + 1) + 1 = k + r + 2 := by omega
      rw [hsr]
      exact ih.trans (hstep (k + r) hk)
  intro hcauchy
  rcases Metric.cauchySeq_iff.mp hcauchy (dist (x (k + 1)) (x k)) hpos with ⟨N, hN⟩
  have hlt := hN (k + N + 1) (by omega) (k + N) (by omega)
  linarith [hge N]

/-- Counterexample showing that a Kannan digital contraction on a digital metric space need not be
digitally continuous (Boxer's second critique, cf. Example 4.1 of Boxer and Staecker 2019). On
`I = [0, 5]_ℤ` with Euclidean metric and `c₁`-adjacency, sending `{0, 1, 2, 3, 4}` to `2` and `5`
to `0` gives a Kannan digital contraction (`λ = 2/5`) that is not `c₁`-digitally continuous. -/
theorem kannanContraction_not_digitallyContinuous :
    let I : SimpleGraph.DigitalImage 1 := SimpleGraph.intIntervalDigitalImage 0 5 (by norm_num)
    let mX : MetricSpace I.carrier := @Subtype.metricSpace _ _ (euclideanLatticeMetric 1)
    let D : @DigitalMetricSpace I.carrier mX :=
      DigitalMetricSpace.ofDigitalImage I (euclideanLatticeMetric 1)
    ∃ T : I.carrier → I.carrier,
      @IsKannanDigitalContraction I.carrier mX T ∧ ¬ D.adj.IsDigitalContinuous D.adj T := by
  let I : SimpleGraph.DigitalImage 1 := SimpleGraph.intIntervalDigitalImage 0 5 (by norm_num)
  let mX : MetricSpace I.carrier := @Subtype.metricSpace _ _ (euclideanLatticeMetric 1)
  let D : @DigitalMetricSpace I.carrier mX :=
    DigitalMetricSpace.ofDigitalImage I (euclideanLatticeMetric 1)
  let p0 : I.carrier := ⟨![0], ⟨by norm_num, by norm_num⟩⟩
  let p2 : I.carrier := ⟨![2], ⟨by norm_num, by norm_num⟩⟩
  let p4 : I.carrier := ⟨![4], ⟨by norm_num, by norm_num⟩⟩
  let p5 : I.carrier := ⟨![5], ⟨by norm_num, by norm_num⟩⟩
  let T : I.carrier → I.carrier := fun x ↦ if x.1 0 = 5 then p0 else p2
  have hdist_val : ∀ a b : I.carrier,
      @dist _ mX.toDist a b = |(a.1 0 : ℝ) - (b.1 0 : ℝ)| := fun a b ↦
    dist_euclideanLatticeMetric_one a.1 b.1
  refine ⟨T, ?_, ?_⟩
  · refine ⟨2 / 5, by norm_num, by norm_num, fun x y ↦ ?_⟩
    change @dist _ mX.toDist (T x) (T y) ≤
      (2 / 5 : ℝ) * (@dist _ mX.toDist x (T x) + @dist _ mX.toDist y (T y))
    rw [hdist_val, hdist_val x (T x), hdist_val y (T y)]
    by_cases hx : x.1 0 = 5 <;> by_cases hy : y.1 0 = 5
    · simp [T, p0, hx, hy]
    · simp only [T, p0, p2, hx, hy, ↓reduceIte, Matrix.cons_val_zero, Int.cast_zero,
        Int.cast_ofNat]
      rw [show |(0 : ℝ) - 2| = 2 by norm_num, show |(5 : ℝ) - 0| = 5 by norm_num]
      linarith [abs_nonneg ((y.1 0 : ℝ) - 2)]
    · simp only [T, p0, p2, hx, hy, ↓reduceIte, Matrix.cons_val_zero, Int.cast_zero,
        Int.cast_ofNat]
      rw [show |(2 : ℝ) - 0| = 2 by norm_num, show |(5 : ℝ) - 0| = 5 by norm_num]
      linarith [abs_nonneg ((x.1 0 : ℝ) - 2)]
    · simp only [T, p2, hx, hy, ↓reduceIte, sub_self, abs_zero]
      positivity
  · rw [SimpleGraph.isDigitalContinuous_iff_adjOrEq]
    push Not
    refine ⟨p4, p5, ?_, ?_⟩
    · change (Combinatorics.Grid.cuAdjGraph 1 1).Adj p4.1 p5.1
      rw [cuAdjGraph_one_one_adj_iff]
      simp [p4, p5]
    · rw [SimpleGraph.adjOrEq_iff]
      push Not
      refine ⟨?_, ?_⟩
      · intro hadj
        change (Combinatorics.Grid.cuAdjGraph 1 1).Adj (T p4).1 (T p5).1 at hadj
        rw [cuAdjGraph_one_one_adj_iff] at hadj
        simp [T, p4, p5, p0, p2] at hadj
      · intro heq
        have hv : (T p4).1 0 = (T p5).1 0 := congr_arg (fun z : I.carrier ↦ z.1 0) heq
        simp [T, p4, p5, p0, p2] at hv

/-- Kannan Contraction Principle: every Kannan digital contraction on a nonempty complete metric
space has a unique fixed point. -/
theorem kannan_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsKannanDigitalContraction T) :
    ∃! c : X, T c = c := by
  rcases (isKannanDigitalContraction_iff_exists_isKannanContraction.mp hT) with ⟨lam, _, hK⟩
  exact hK.existsUnique_fixedPt

/-- Specialization of the Kannan Contraction Principle to any nonempty subset `X ⊆ ℤ^n` with the
usual Euclidean metric (Figure 2 of `arXiv:2111.07813v3`). -/
theorem kannan_fixed_point_lattice {n : ℕ} (X : Set (Fin n → ℤ)) [Nonempty X]
    {T : X → X}
    (hT : @IsKannanDigitalContraction X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : X, T c = c :=
  @kannan_fixed_point X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n))
    (lpLattice_completeSpace 2 X) ‹Nonempty X› T hT

/-- Specialization of Figure 2 (`arXiv:2111.07813v3`) to any `SimpleGraph.DigitalImage n` equipped
with the usual Euclidean metric. -/
theorem kannan_fixed_point_digitalImage {n : ℕ} (I : SimpleGraph.DigitalImage n)
    {T : I.carrier → I.carrier}
    (hT : @IsKannanDigitalContraction I.carrier
      (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : I.carrier, T c = c :=
  kannan_fixed_point_lattice I.carrier hT

/-! ### Section 3.2: Example of pp. 10769–10770 -/

/-- The candidate distance `d(x, y) = min {x, y}` from the example on pp. 10769–10770 of
Jyoti and Rani (2018) (Figure 3). -/
def jrExampleDist (x y : ℝ) : ℝ :=
  min x y

/-- The piecewise formula `T(x) = x / 2` for `0 ≤ x ≤ 1` and `1 + x / 2` for `1 < x ≤ 2` from
the example on pp. 10769–10770 of Jyoti and Rani (2018) (Figure 3). -/
noncomputable def jrExampleMap (x : ℝ) : ℝ :=
  if x ≤ 1 then x / 2 else 1 + x / 2

/-- `jrExampleDist` is not a metric on `[0, 2]_ℤ`: `d(0, 1) = d(0, 2) = 0` and `d(1, 1) = 1 ≠ 0`. -/
theorem jrExampleDist_not_metric :
    jrExampleDist 0 1 = 0 ∧ jrExampleDist 0 2 = 0 ∧ jrExampleDist 1 1 ≠ 0 := by
  simp [jrExampleDist]

/-- `jrExampleMap` does not map `[0, 2]_ℤ` into itself: `T(1) = 1/2 ∉ [0, 2]_ℤ`. -/
theorem jrExampleMap_not_mem :
    jrExampleMap 1 = 1 / 2 ∧
      (¬ ∃ p ∈ Combinatorics.Grid.intInterval 0 2, (p 0 : ℝ) = jrExampleMap 1) ∧
      jrExampleMap 1 ∉ ({0, 1, 2} : Set ℝ) := by
  refine ⟨by norm_num [jrExampleMap], ?_, ?_⟩
  · rintro ⟨p, hp, hpeq⟩
    rw [Combinatorics.Grid.mem_intInterval] at hp
    simp only [jrExampleMap, le_refl, ↓reduceIte] at hpeq
    have h0 : (0 : ℝ) < (p 0 : ℝ) := by linarith
    have h1 : (p 0 : ℝ) < 1 := by linarith
    have h0' : (0 : ℤ) < p 0 := by exact_mod_cast h0
    have h1' : p 0 < 1 := by exact_mod_cast h1
    omega
  · simp only [jrExampleMap, le_refl, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num

/-- In addition to `x = 0`, `x = 2` is also a fixed point of `jrExampleMap`, refuting the
claimed uniqueness of `x = 0` in Figure 3. -/
theorem jrExampleMap_two_fixed_points :
    jrExampleMap 0 = 0 ∧ jrExampleMap 2 = 2 := by
  norm_num [jrExampleMap]

/-! ### Section 3.3: Generalization of Kannan contraction -/

/-- Generalized Kannan contraction condition (Figure 4 of `arXiv:2111.07813v3`): there exist `u ≥ 0`
and a function `Υ : [0, u] → [0, u/2]` right-continuous on `[0, u]` such that `Υ(a) < a / 2` for
`a ∈ (0, u]` and `d(T x₁, T x₂) ≤ Υ(d(x₁, T x₁) + d(x₂, T x₂))` for all `x₁, x₂ ∈ X`. -/
def IsGenKannanContraction {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∃ (u : ℝ) (Υ : ℝ → ℝ),
    0 ≤ u ∧
    (∀ x y : X, dist x (T x) + dist y (T y) ≤ u) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) u, 0 ≤ Υ t ∧ Υ t ≤ u / 2) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) u, ContinuousWithinAt Υ (Set.Icc t u) t) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) u, Υ a < a / 2) ∧
    (∀ x₁ x₂ : X, dist (T x₁) (T x₂) ≤ Υ (dist x₁ (T x₁) + dist x₂ (T x₂)))

/-- Counterexample showing Boxer's critique of Equation `(1)` (`L656–662`): `aₙ₊₁ < 2 aₙ` does
not imply that `{aₙ}` is decreasing. -/
theorem genKannan_eq1_not_decreasing :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 < a n) ∧ (∀ n : ℕ, a (n + 1) < 2 * a n) ∧ ¬ Antitone a := by
  refine ⟨fun n ↦ (3 / 2 : ℝ) ^ n, fun n ↦ by positivity, fun n ↦ ?_, fun hanti ↦ ?_⟩
  · dsimp only
    rw [pow_succ']
    linarith [show (0 : ℝ) < (3 / 2 : ℝ) ^ n by positivity]
  · have h := hanti (Nat.zero_le 1)
    norm_num at h

/-- Boxer's equation `(2)` (``): for `xₙ = T^[n] x₀` and `aₙ = d(xₙ, xₙ₊₁)`,
`aₙ₊₁ ≤ Υ(aₙ + aₙ₊₁)`, and whenever `0 < aₙ + aₙ₊₁`, we have `aₙ₊₁ < (aₙ + aₙ₊₁) / 2` and
`aₙ₊₁ < aₙ`. -/
theorem genKannan_iterate_ineq {X : Type*} [MetricSpace X] {T : X → X}
    {u : ℝ} {Υ : ℝ → ℝ}
    (hu : ∀ x y : X, dist x (T x) + dist y (T y) ≤ u)
    (hΥ_lt : ∀ a ∈ Set.Ioc (0 : ℝ) u, Υ a < a / 2)
    (hcontr : ∀ x₁ x₂ : X, dist (T x₁) (T x₂) ≤ Υ (dist x₁ (T x₁) + dist x₂ (T x₂)))
    (x₀ : X) (n : ℕ) :
    let x : ℕ → X := fun k ↦ T^[k] x₀
    let a : ℕ → ℝ := fun k ↦ dist (x k) (x (k + 1))
    a (n + 1) ≤ Υ (a n + a (n + 1)) ∧
      (0 < a n + a (n + 1) → a (n + 1) < (a n + a (n + 1)) / 2 ∧ a (n + 1) < a n) := by
  intro x a
  have hxn1 : x (n + 1) = T (x n) := Function.iterate_succ_apply' T n x₀
  have hxn2 : x (n + 2) = T (x (n + 1)) := Function.iterate_succ_apply' T (n + 1) x₀
  have ha_n : dist (x n) (T (x n)) = a n := by
    dsimp only [a]
    exact congr_arg (dist (x n)) hxn1.symm
  have ha_n1 : dist (x (n + 1)) (T (x (n + 1))) = a (n + 1) := by
    dsimp only [a]
    exact congr_arg (dist (x (n + 1))) hxn2.symm
  have hmain : a (n + 1) ≤ Υ (a n + a (n + 1)) := by
    calc a (n + 1) = dist (x (n + 1)) (x (n + 2)) := rfl
      _ = dist (T (x n)) (T (x (n + 1))) := congr_arg₂ dist hxn1 hxn2
      _ ≤ Υ (dist (x n) (T (x n)) + dist (x (n + 1)) (T (x (n + 1)))) :=
          hcontr (x n) (x (n + 1))
      _ = Υ (a n + a (n + 1)) := by rw [ha_n, ha_n1]
  refine ⟨hmain, fun hpos ↦ ?_⟩
  have hle_u : a n + a (n + 1) ≤ u := by
    rw [← ha_n, ← ha_n1]
    exact hu (x n) (x (n + 1))
  have hlt_half : Υ (a n + a (n + 1)) < (a n + a (n + 1)) / 2 :=
    hΥ_lt (a n + a (n + 1)) ⟨hpos, hle_u⟩
  have hlt1 : a (n + 1) < (a n + a (n + 1)) / 2 := hmain.trans_lt hlt_half
  exact ⟨hlt1, by linarith⟩

/-- Counterexample showing Boxer's critique at `L681–685`: even for a continuous function
`Υ : [0, 4] → [0, 2]` satisfying `Υ(t) < t / 2` on `(0, 4]` and a strictly decreasing sequence
`aₙ ↓ 1 > 0` satisfying `a₁ ≤ Υ(a₀ + a₁)`, one need not have `a₁ ≤ Υ(a₀)`. -/
theorem genKannan_eq2_not_imply_Y_single :
    let u : ℝ := 4
    let Υ : ℝ → ℝ := fun t ↦
      if t ≤ 3 / 2 then 0 else if t ≤ 11 / 4 then (26 / 25) * (t - 3 / 2) else (26 / 55) * t
    let a : ℕ → ℝ := fun n ↦ 1 + (1 / 2 : ℝ) ^ (n + 1)
    (∀ t ∈ Set.Icc (0 : ℝ) u, 0 ≤ Υ t ∧ Υ t ≤ u / 2) ∧
      Continuous Υ ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) u, Υ t < t / 2) ∧
      StrictAnti a ∧
      Tendsto a atTop (nhds 1) ∧
      a 1 ≤ Υ (a 0 + a 1) ∧
      ¬ (a 1 ≤ Υ (a 0)) := by
  let u : ℝ := 4
  let Υ : ℝ → ℝ := fun t ↦
    if t ≤ 3 / 2 then 0 else if t ≤ 11 / 4 then (26 / 25) * (t - 3 / 2) else (26 / 55) * t
  let a : ℕ → ℝ := fun n ↦ 1 + (1 / 2 : ℝ) ^ (n + 1)
  have hcont : Continuous Υ := by
    have hf1 : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
    have hf2 : Continuous (fun t : ℝ ↦ (26 / 25) * (t - 3 / 2)) := by fun_prop
    have hf3 : Continuous (fun t : ℝ ↦ (26 / 55) * t) := by fun_prop
    have h23 : Continuous (fun t : ℝ ↦
        if t ≤ 11 / 4 then (26 / 25) * (t - 3 / 2) else (26 / 55) * t) :=
      hf2.if_le hf3 continuous_id continuous_const fun t ht ↦ by
        rw [ht]
        norm_num
    exact hf1.if_le h23 continuous_id continuous_const fun t ht ↦ by
      rw [ht]
      simp only [show (3 / 2 : ℝ) ≤ 11 / 4 by norm_num, ↓reduceIte]
      ring
  refine ⟨fun t ⟨ht0, ht4⟩ ↦ ?_, hcont, fun t ⟨ht0, ht4⟩ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Υ, u]
    split_ifs with h1 h2
    · norm_num
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · dsimp only [Υ, u]
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith
  · refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    rw [pow_succ']
    linarith
  · have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [a] using tendsto_const_nhds.add hp
  · dsimp only [a, Υ]
    have ha01 : 1 + (1 / 2 : ℝ) ^ (0 + 1) + (1 + (1 / 2 : ℝ) ^ (1 + 1)) = 11 / 4 := by norm_num
    rw [ha01]
    norm_num
  · dsimp only [a, Υ]
    norm_num

/-- Generalized Kannan Contraction Principle (Figure 4 of `arXiv:2111.07813v3`): if `(X, d)` is a
nonempty complete metric space and `T : X → X` satisfies `IsGenKannanContraction T`, then `T` has a
unique fixed point `c ∈ X` and `T^[n] x → c` for every `x ∈ X`. -/
theorem genKannan_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsGenKannanContraction T) :
    ∃! c : X, T c = c ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds c) := by
  rcases hT with ⟨u, Υ, hu0, hu, hΥ_range, hΥ_cont, hΥ_lt, hcontr⟩
  have hΥ_le_half : ∀ t ∈ Set.Icc (0 : ℝ) u, Υ t ≤ t / 2 := by
    intro t ⟨ht0, htu⟩
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · by_cases hu0_eq : u = 0
      · subst hu0_eq
        have h0 := (hΥ_range 0 ⟨le_rfl, htu⟩).2
        linarith
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0_eq)
        have hmin_lim : Tendsto (fun n : ℕ ↦ min u ((1 : ℝ) / (n + 1))) atTop (nhds 0) := by
          have h1 := (tendsto_const_nhds (x := u)).min tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [min_eq_right hu_pos.le] at h1
        have hseq : Tendsto (fun n : ℕ ↦ min u ((1 : ℝ) / (n + 1)))
            atTop (nhdsWithin 0 (Set.Icc 0 u)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hmin_lim,
            Eventually.of_forall fun n ↦
              ⟨le_min hu_pos.le (by positivity), min_le_left _ _⟩⟩
        have hlim1 : Tendsto (fun n : ℕ ↦ Υ (min u ((1 : ℝ) / (n + 1)))) atTop (nhds (Υ 0)) :=
          (hΥ_cont 0 ⟨le_rfl, hu_pos⟩).tendsto.comp hseq
        have hlim2 : Tendsto (fun n : ℕ ↦ min u ((1 : ℝ) / (n + 1)) / 2) atTop (nhds (0 / 2)) :=
          hmin_lim.div_const 2
        have hev : ∀ n : ℕ, Υ (min u ((1 : ℝ) / (n + 1))) ≤ min u ((1 : ℝ) / (n + 1)) / 2 := by
          intro n
          have hpos : 0 < min u ((1 : ℝ) / (n + 1)) := lt_min hu_pos (by positivity)
          exact (hΥ_lt _ ⟨hpos, min_le_left _ _⟩).le
        exact le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hev)
    · exact (hΥ_lt t ⟨htpos, htu⟩).le
  have horbit_conv : ∀ x₀ : X, ∃ c : X, T c = c ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (nhds c) := by
    intro x₀
    let x : ℕ → X := fun n ↦ T^[n] x₀
    let a : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
    have ha_anti : Antitone a := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      rcases genKannan_iterate_ineq hu hΥ_lt hcontr x₀ n with ⟨_, hpos_imp⟩
      by_cases hpos : 0 < a n + a (n + 1)
      · exact (hpos_imp hpos).2.le
      · push Not at hpos
        have h1 : 0 ≤ a n := dist_nonneg
        have h2 : 0 ≤ a (n + 1) := dist_nonneg
        linarith
    have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    set L : ℝ := ⨅ n, a n
    have hL_lim : Tendsto a atTop (nhds L) := tendsto_atTop_ciInf ha_anti ha_bdd
    have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ dist_nonneg
    have h2L_le_u : 2 * L ≤ u := by
      have h0 : L ≤ a 0 := ciInf_le ha_bdd 0
      have hu0' : a 0 + a 0 ≤ u := by
        have := hu x₀ x₀
        simpa [a, x] using this
      linarith
    have hL_zero : L = 0 := by
      by_contra hne
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
      have h2L_pos : 0 < 2 * L := by linarith
      rcases eq_or_lt_of_le h2L_le_u with h2L_eq | h2L_lt
      · have ha0 : a 0 + a 1 = u := by
          have hge : 2 * L ≤ a 0 + a 1 := by linarith [ciInf_le ha_bdd 0, ciInf_le ha_bdd 1]
          have hle : a 0 + a 1 ≤ u := by
            have h01 := hu x₀ (T x₀)
            simpa [a, x, Function.iterate_succ_apply'] using h01
          linarith
        have hstep0 := (genKannan_iterate_ineq hu hΥ_lt hcontr x₀ 0).1
        rw [ha0] at hstep0
        have hlt := hΥ_lt u ⟨by linarith, le_rfl⟩
        have hL1 : L ≤ a 1 := ciInf_le ha_bdd 1
        linarith
      · have hseq : Tendsto (fun n ↦ a n + a (n + 1))
            atTop (nhdsWithin (2 * L) (Set.Icc (2 * L) u)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n ↦ ⟨?_, ?_⟩⟩
          · have := hL_lim.add (hL_lim.comp (tendsto_add_atTop_nat 1))
            simpa [two_mul] using this
          · linarith [ciInf_le ha_bdd n, ciInf_le ha_bdd (n + 1)]
          · have hxn1 : x (n + 1) = T (x n) := Function.iterate_succ_apply' T n x₀
            have hxn2 : x (n + 2) = T (x (n + 1)) := Function.iterate_succ_apply' T (n + 1) x₀
            have ha_n : a n = dist (x n) (T (x n)) := congr_arg (dist (x n)) hxn1
            have ha_n1 : a (n + 1) = dist (x (n + 1)) (T (x (n + 1))) :=
              congr_arg (dist (x (n + 1))) hxn2
            rw [ha_n, ha_n1]
            exact hu (x n) (x (n + 1))
        have hlim_rhs : Tendsto (fun n ↦ Υ (a n + a (n + 1))) atTop (nhds (Υ (2 * L))) :=
          (hΥ_cont (2 * L) ⟨by linarith, h2L_lt⟩).tendsto.comp hseq
        have hlim_lhs : Tendsto (fun n ↦ a (n + 1)) atTop (nhds L) :=
          hL_lim.comp (tendsto_add_atTop_nat 1)
        have hL_le : L ≤ Υ (2 * L) :=
          le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
            (Eventually.of_forall fun n ↦ (genKannan_iterate_ineq hu hΥ_lt hcontr x₀ n).1)
        have hlt := hΥ_lt (2 * L) ⟨h2L_pos, h2L_le_u⟩
        linarith
    rw [hL_zero] at hL_lim
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases Metric.tendsto_atTop.mp hL_lim ε hε with ⟨N, hN⟩
      refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
      have hm_eq : x (N + 1 + m') = T (x (N + m')) := by
        rw [show N + 1 + m' = (N + m') + 1 by omega]
        exact Function.iterate_succ_apply' T (N + m') x₀
      have hn_eq : x (N + 1 + n') = T (x (N + n')) := by
        rw [show N + 1 + n' = (N + n') + 1 by omega]
        exact Function.iterate_succ_apply' T (N + n') x₀
      have h1 : dist (x (N + m')) (T (x (N + m'))) = a (N + m') := by
        simp [a, x, Function.iterate_succ_apply']
      have h2 : dist (x (N + n')) (T (x (N + n'))) = a (N + n') := by
        simp [a, x, Function.iterate_succ_apply']
      have hsum_mem : a (N + m') + a (N + n') ∈ Set.Icc (0 : ℝ) u := by
        refine ⟨add_nonneg dist_nonneg dist_nonneg, ?_⟩
        rw [← h1, ← h2]
        exact hu _ _
      have hm_lt : a (N + m') < ε := by
        have := hN (N + m') (Nat.le_add_right N m')
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
        exact this
      have hn_lt : a (N + n') < ε := by
        have := hN (N + n') (Nat.le_add_right N n')
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
        exact this
      calc dist (x (N + 1 + m')) (x (N + 1 + n'))
          = dist (T (x (N + m'))) (T (x (N + n'))) := by rw [hm_eq, hn_eq]
        _ ≤ Υ (dist (x (N + m')) (T (x (N + m'))) + dist (x (N + n')) (T (x (N + n')))) :=
            hcontr _ _
        _ = Υ (a (N + m') + a (N + n')) := by rw [h1, h2]
        _ ≤ (a (N + m') + a (N + n')) / 2 := hΥ_le_half _ hsum_mem
        _ < ε := by linarith
    rcases CompleteSpace.complete hcauchy with ⟨c, hc0⟩
    have hc : Tendsto x atTop (nhds c) := hc0
    have hc_fix : T c = c := by
      have hbound : ∀ n : ℕ, dist (x (n + 1)) (T c) ≤ (a n + dist c (T c)) / 2 := by
        intro n
        have hxn1 : x (n + 1) = T (x n) := Function.iterate_succ_apply' T n x₀
        have han : dist (x n) (T (x n)) = a n := by
          dsimp only [a]
          rw [hxn1]
        rw [hxn1]
        calc dist (T (x n)) (T c)
            ≤ Υ (dist (x n) (T (x n)) + dist c (T c)) := hcontr (x n) c
          _ = Υ (a n + dist c (T c)) := by rw [han]
          _ ≤ (a n + dist c (T c)) / 2 := by
              refine hΥ_le_half _ ⟨add_nonneg dist_nonneg dist_nonneg, ?_⟩
              rw [← han]
              exact hu (x n) c
      have hlim1 : Tendsto (fun n ↦ dist (x (n + 1)) (T c)) atTop (nhds (dist c (T c))) :=
        (hc.comp (tendsto_add_atTop_nat 1)).dist tendsto_const_nhds
      have hlim2 : Tendsto (fun n ↦ (a n + dist c (T c)) / 2)
          atTop (nhds ((0 + dist c (T c)) / 2)) :=
        (hL_lim.add tendsto_const_nhds).div_const 2
      have hle : dist c (T c) ≤ (0 + dist c (T c)) / 2 :=
        le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hbound)
      have hd0 : dist c (T c) ≤ 0 := by linarith [dist_nonneg (x := c) (y := T c)]
      exact (dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)).symm
    exact ⟨c, hc_fix, hc⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases horbit_conv x₀ with ⟨c, hc_fix, _⟩
  have huniq : ∀ y : X, T y = y → y = c := by
    intro y hy
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) u := ⟨le_rfl, hu0⟩
    have hΥ0 : Υ 0 ≤ 0 := by
      have := hΥ_le_half 0 h0_mem
      linarith
    have hd : dist y c ≤ 0 := by
      calc dist y c = dist (T y) (T c) := by rw [hy, hc_fix]
        _ ≤ Υ (dist y (T y) + dist c (T c)) := hcontr y c
        _ = Υ 0 := by simp [hy, hc_fix]
        _ ≤ 0 := hΥ0
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  refine ⟨c, ⟨hc_fix, fun x ↦ ?_⟩, fun y ⟨hy, _⟩ ↦ huniq y hy⟩
  rcases horbit_conv x with ⟨cx, hcx_fix, hcx_lim⟩
  rwa [huniq cx hcx_fix] at hcx_lim

/-- Specialization of the Generalized Kannan Contraction Principle to any nonempty subset `X ⊆ ℤ^n`
with the usual Euclidean metric (Figure 4 of `arXiv:2111.07813v3`). -/
theorem genKannan_fixed_point_lattice {n : ℕ} (X : Set (Fin n → ℤ)) [Nonempty X]
    {T : X → X}
    (hT : @IsGenKannanContraction X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : X, T c = c ∧ ∀ x : X,
      @Tendsto ℕ X (fun k ↦ T^[k] x) atTop
        (@nhds X
          (@Subtype.metricSpace _ _
            (euclideanLatticeMetric n)).toUniformSpace.toTopologicalSpace c) :=
  @genKannan_fixed_point X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n))
    (lpLattice_completeSpace 2 X) ‹Nonempty X› T hT

/-- Specialization of Figure 4 (`arXiv:2111.07813v3`) to any `SimpleGraph.DigitalImage n` equipped
with the usual Euclidean metric. -/
theorem genKannan_fixed_point_digitalImage {n : ℕ} (I : SimpleGraph.DigitalImage n)
    {T : I.carrier → I.carrier}
    (hT : @IsGenKannanContraction I.carrier
      (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : I.carrier, T c = c ∧ ∀ x : I.carrier,
      @Tendsto ℕ I.carrier (fun k ↦ T^[k] x) atTop
        (@nhds I.carrier
          (@Subtype.metricSpace _ _
            (euclideanLatticeMetric n)).toUniformSpace.toTopologicalSpace c) :=
  genKannan_fixed_point_lattice I.carrier hT

/-! ### Section 3.4: Zamfirescu and Rhoades digital contractions (Sections 3.4–3.5) -/

/-- The maximum expression `M(x, y)` in the definition of a Rhoades digital contraction
(Figure 7 of `arXiv:2111.07813v3`). -/
@[expose]
noncomputable def rhoadesMax {X : Type*} [MetricSpace X] (T : X → X) (x y : X) : ℝ :=
  max (dist x y)
    (max ((dist x (T x) + dist y (T y)) / 2) (max (dist x (T y)) (dist y (T x))))

/-- A self-map `T : X → X` on a metric space `(X, d)` is a Rhoades digital contraction if there
exists `λ ∈ (0, 1)` such that `d(T x, T y) ≤ λ M(x, y)` for all `x, y ∈ X`. -/
def IsRhoadesContraction {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ lam * rhoadesMax T x y

/-- Every Rhoades contraction is a Ćirić quasi-contraction in the canonical `PaperLib` sense. -/
theorem IsRhoadesContraction.exists_isCiricQuasiContractionWith {X : Type*} [MetricSpace X]
    {T : X → X} (hT : IsRhoadesContraction T) :
    ∃ q : ℝ, 0 < q ∧ Metric.IsCiricQuasiContractionWith q T := by
  rcases hT with ⟨lam, hlam0, hlam1, hcontr⟩
  refine ⟨lam, hlam0, (Metric.isCiricQuasiContractionWith_iff).mpr ⟨hlam0.le, hlam1, ?_⟩⟩
  intro x y
  have hle : rhoadesMax T x y ≤ Metric.ciricQuasiMax T x y := by
    rw [Metric.ciricQuasiMax_apply]
    simp only [rhoadesMax, max_le_iff]
    refine ⟨le_max_left _ _, ?_, ?_, ?_⟩
    · have h1 : dist x (T x) ≤ max (dist x y)
          (max (dist x (T x)) (max (dist y (T y)) (max (dist x (T y)) (dist y (T x))))) :=
        le_max_of_le_right (le_max_left _ _)
      have h2 : dist y (T y) ≤ max (dist x y)
          (max (dist x (T x)) (max (dist y (T y)) (max (dist x (T y)) (dist y (T x))))) :=
        le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      linarith
    · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  exact (hcontr x y).trans (mul_le_mul_of_nonneg_left hle hlam0.le)

/-- The maximum expression `M(x, y)` in the definition of a Zamfirescu digital contraction
(Figure 5 of `arXiv:2111.07813v3`, Definition 3.2 of Mishra et al.). -/
@[expose]
noncomputable def zamfirescuMax {X : Type*} [MetricSpace X] (T : X → X) (x y : X) : ℝ :=
  max (dist x y)
    (max ((dist x (T x) + dist y (T y)) / 2) ((dist x (T y) + dist y (T x)) / 2))

/-- Definitional unfolding of `zamfirescuMax`. -/
lemma zamfirescuMax_def {X : Type*} [MetricSpace X] (T : X → X) (x y : X) :
    zamfirescuMax T x y =
      max (dist x y)
        (max ((dist x (T x) + dist y (T y)) / 2) ((dist x (T y) + dist y (T x)) / 2)) :=
  rfl

/-- A self-map `T : X → X` on a metric space `(X, d)` is a Zamfirescu digital contraction if there
exists `λ ∈ (0, 1)` such that `d(T x, T y) ≤ λ M(x, y)` for all `x, y ∈ X`. -/
def IsZamfirescuContraction {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ lam * zamfirescuMax T x y

/-- Every Zamfirescu digital contraction is a Rhoades digital contraction. -/
theorem IsZamfirescuContraction.isRhoadesContraction {X : Type*} [MetricSpace X]
    {T : X → X} (hT : IsZamfirescuContraction T) : IsRhoadesContraction T := by
  rcases hT with ⟨lam, hlam0, hlam1, hcontr⟩
  refine ⟨lam, hlam0, hlam1, fun x y ↦ (hcontr x y).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hlam0.le
  simp only [zamfirescuMax, rhoadesMax, max_le_iff]
  refine ⟨le_max_left _ _, le_max_of_le_right (le_max_left _ _), ?_⟩
  have h1 : dist x (T y) ≤ max (dist x y)
      (max ((dist x (T x) + dist y (T y)) / 2) (max (dist x (T y)) (dist y (T x)))) :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h2 : dist y (T x) ≤ max (dist x y)
      (max ((dist x (T x) + dist y (T y)) / 2) (max (dist x (T y)) (dist y (T x)))) :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  linarith

/-- Verification of Boxer's Case 1 analysis in Section 3.4 (`L735–745`): if `x_{k+1} = T x_k`,
`T` satisfies the Zamfirescu bound with constant `λ ≥ 0`, and `M(x_{i+1}, x_i) = d(x_{i+1}, x_i)`
holds for all `i < n` (in particular for `i = 0, ..., n - 1`), then
`d(x_{n+1}, x_n) ≤ λ^n d(x_1, x_0)`. -/
theorem zamfirescu_case1_of_all_eq {X : Type*} [MetricSpace X] (T : X → X) (x : ℕ → X)
    (hx : ∀ k : ℕ, x (k + 1) = T (x k)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcontr : ∀ u v : X, dist (T u) (T v) ≤ lam * zamfirescuMax T u v)
    (n : ℕ) (hcase : ∀ i < n, zamfirescuMax T (x (i + 1)) (x i) = dist (x (i + 1)) (x i)) :
    dist (x (n + 1)) (x n) ≤ lam ^ n * dist (x 1) (x 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : dist (x (m + 1)) (x m) ≤ lam ^ m * dist (x 1) (x 0) :=
      ih fun i hi ↦ hcase i (Nat.lt_succ_of_lt hi)
    calc dist (x (m + 2)) (x (m + 1))
        = dist (T (x (m + 1))) (T (x m)) := by rw [hx (m + 1), hx m]
      _ ≤ lam * zamfirescuMax T (x (m + 1)) (x m) := hcontr (x (m + 1)) (x m)
      _ = lam * dist (x (m + 1)) (x m) := by rw [hcase m (Nat.lt_succ_self m)]
      _ ≤ lam * (lam ^ m * dist (x 1) (x 0)) := mul_le_mul_of_nonneg_left hm hlam
      _ = lam ^ (m + 1) * dist (x 1) (x 0) := by ring

/-- Verification of Boxer's Case 2 equivalence in Section 3.4 (`L754–764`): for `λ > 0`,
`λ (d(xₙ, xₙ₋₁) + d(xₙ₋₁, xₙ₋₂)) / 2 ≤ λ d(xₙ, xₙ₋₁)` iff `d(xₙ₋₁, xₙ₋₂) ≤ d(xₙ, xₙ₋₁)`. -/
theorem zamfirescu_case2_iff {X : Type*} [MetricSpace X] (x : ℕ → X)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    lam * ((dist (x n) (x (n - 1)) + dist (x (n - 1)) (x (n - 2))) / 2) ≤
        lam * dist (x n) (x (n - 1)) ↔
      dist (x (n - 1)) (x (n - 2)) ≤ dist (x n) (x (n - 1)) := by
  constructor <;> intro h <;> nlinarith

/-- Verification of Boxer's Case 3 upper bound in Section 3.4: for `xₖ₊₁ = T(xₖ)`,
`λ (d(xₙ₊₁, T xₙ) + d(xₙ, T xₙ₊₁)) / 2 = λ d(xₙ, xₙ₊₂) / 2`. -/
theorem zamfirescu_case3_bound {X : Type*} [MetricSpace X] (T : X → X) (x : ℕ → X)
    (hx : ∀ k : ℕ, x (k + 1) = T (x k)) (lam : ℝ) (n : ℕ) :
    lam * ((dist (x (n + 1)) (T (x n)) + dist (x n) (T (x (n + 1)))) / 2) =
      lam * (dist (x n) (x (n + 2)) / 2) := by
  rw [← hx n, ← hx (n + 1), dist_self, zero_add]

/-- Rhoades Contraction Principle (Figure 8 of `arXiv:2111.07813v3`): every Rhoades digital
contraction on a nonempty complete metric space has a unique fixed point. -/
theorem rhoades_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsRhoadesContraction T) :
    ∃! c : X, T c = c := by
  rcases hT.exists_isCiricQuasiContractionWith with ⟨q, _, hC⟩
  exact hC.existsUnique_fixedPt (Metric.isOrbitallyComplete_of_completeSpace T)

/-- Specialization of the Rhoades Contraction Principle to any nonempty subset `X ⊆ ℤ^n` with
the usual Euclidean metric (Figure 8 of `arXiv:2111.07813v3`). -/
theorem rhoades_fixed_point_lattice {n : ℕ} (X : Set (Fin n → ℤ)) [Nonempty X]
    {T : X → X}
    (hT : @IsRhoadesContraction X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : X, T c = c :=
  @rhoades_fixed_point X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n))
    (lpLattice_completeSpace 2 X) ‹Nonempty X› T hT

/-- Specialization of Figure 8 (`arXiv:2111.07813v3`) to any `SimpleGraph.DigitalImage n` equipped
with the usual Euclidean metric. -/
theorem rhoades_fixed_point_digitalImage {n : ℕ} (I : SimpleGraph.DigitalImage n)
    {T : I.carrier → I.carrier}
    (hT : @IsRhoadesContraction I.carrier
      (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : I.carrier, T c = c :=
  rhoades_fixed_point_lattice I.carrier hT

/-- Zamfirescu Contraction Principle (Figure 6 of `arXiv:2111.07813v3`): every Zamfirescu digital
contraction on a nonempty complete metric space has a unique fixed point. -/
theorem zamfirescu_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (hT : IsZamfirescuContraction T) :
    ∃! c : X, T c = c :=
  rhoades_fixed_point hT.isRhoadesContraction

/-- Specialization of the Zamfirescu Contraction Principle to any nonempty subset `X ⊆ ℤ^n` with
the usual Euclidean metric (Figure 6 of `arXiv:2111.07813v3`). -/
theorem zamfirescu_fixed_point_lattice {n : ℕ} (X : Set (Fin n → ℤ)) [Nonempty X]
    {T : X → X}
    (hT : @IsZamfirescuContraction X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : X, T c = c :=
  @zamfirescu_fixed_point X (@Subtype.metricSpace _ _ (euclideanLatticeMetric n))
    (lpLattice_completeSpace 2 X) ‹Nonempty X› T hT

/-- Specialization of Figure 6 (`arXiv:2111.07813v3`) to any `SimpleGraph.DigitalImage n` equipped
with the usual Euclidean metric. -/
theorem zamfirescu_fixed_point_digitalImage {n : ℕ} (I : SimpleGraph.DigitalImage n)
    {T : I.carrier → I.carrier}
    (hT : @IsZamfirescuContraction I.carrier
      (@Subtype.metricSpace _ _ (euclideanLatticeMetric n)) T) :
    ∃! c : I.carrier, T c = c :=
  zamfirescu_fixed_point_lattice I.carrier hT

/-- Verification of Boxer's Case 1 remark in Section 3.5 (`L824–829`): if `x_{k+1} = T x_k`,
`T` satisfies the Rhoades bound with constant `λ ≥ 0`, and `M(x_{i+1}, x_i) = d(x_{i+1}, x_i)` holds
for all `i < n`, then `d(x_{n+1}, x_n) ≤ λ^n d(x_1, x_0)`. -/
theorem rhoades_case1_of_all_eq {X : Type*} [MetricSpace X] (T : X → X) (x : ℕ → X)
    (hx : ∀ k : ℕ, x (k + 1) = T (x k)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcontr : ∀ u v : X, dist (T u) (T v) ≤ lam * rhoadesMax T u v)
    (n : ℕ) (hcase : ∀ i < n, rhoadesMax T (x (i + 1)) (x i) = dist (x (i + 1)) (x i)) :
    dist (x (n + 1)) (x n) ≤ lam ^ n * dist (x 1) (x 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm := ih fun i hi ↦ hcase i (Nat.lt_succ_of_lt hi)
    calc dist (x (m + 2)) (x (m + 1))
        = dist (T (x (m + 1))) (T (x m)) := by rw [hx (m + 1), hx m]
      _ ≤ lam * rhoadesMax T (x (m + 1)) (x m) := hcontr (x (m + 1)) (x m)
      _ = lam * dist (x (m + 1)) (x m) := by rw [hcase m (Nat.lt_succ_self m)]
      _ ≤ lam * (lam ^ m * dist (x 1) (x 0)) := mul_le_mul_of_nonneg_left hm hlam
      _ = lam ^ (m + 1) * dist (x 1) (x 0) := by ring

/-- Verification of Boxer's Case 2 deduction (Equation `(3)` of `arXiv:2111.07813v3`): if
`d(xₙ, xₙ₊₁) ≤ λ d(xₙ, xₙ₊₁)` with `λ ∈ (0, 1)`, then `xₙ = xₙ₊₁`. -/
theorem rhoades_case2_fixed_point {X : Type*} [MetricSpace X] (x : ℕ → X)
    (lam : ℝ) (hlam : 0 < lam ∧ lam < 1) (n : ℕ)
    (hle : dist (x n) (x (n + 1)) ≤ lam * dist (x n) (x (n + 1))) :
    x n = x (n + 1) := by
  have hd0 : dist (x n) (x (n + 1)) ≤ 0 := by
    nlinarith [hlam.2, dist_nonneg (x := x n) (y := x (n + 1))]
  exact dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)

/-- Verification of Boxer's Case 2 equivalence in Section 3.5 (`L853–858`): for `λ > 0`,
`λ (d(xₙ, xₙ₋₁) + d(xₙ₋₁, xₙ₋₂)) / 2 ≤ λ d(xₙ, xₙ₋₁)` iff `d(xₙ₋₁, xₙ₋₂) ≤ d(xₙ, xₙ₋₁)`. -/
theorem rhoades_case2_iff {X : Type*} [MetricSpace X] (x : ℕ → X)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    lam * ((dist (x n) (x (n - 1)) + dist (x (n - 1)) (x (n - 2))) / 2) ≤
        lam * dist (x n) (x (n - 1)) ↔
      dist (x (n - 1)) (x (n - 2)) ≤ dist (x n) (x (n - 1)) :=
  zamfirescu_case2_iff x hlam n

/-- Verification of Boxer's Case 3 correction in Section 3.5: when `xₙ = T(xₙ₋₁)`,
`λ d(xₙ, T xₙ₋₁) = 0`. -/
theorem rhoades_case3_zero {X : Type*} [MetricSpace X] (T : X → X) (x : ℕ → X)
    (hx : ∀ k : ℕ, x (k + 1) = T (x k)) (lam : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    lam * dist (x n) (T (x (n - 1))) = 0 := by
  have hprev : x n = T (x (n - 1)) := by
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simpa [hsub] using hx (n - 1)
  rw [hprev, dist_self, mul_zero]

/-- Verification of Boxer's Case 4 correction in Section 3.5: when `xₙ₊₁ = T(xₙ)`,
`d(xₙ₋₁, T xₙ) = d(xₙ₋₁, xₙ₊₁)`. -/
theorem rhoades_case4_eq {X : Type*} [MetricSpace X] (T : X → X) (x : ℕ → X)
    (hx : ∀ k : ℕ, x (k + 1) = T (x k)) (n : ℕ) :
    dist (x (n - 1)) (T (x n)) = dist (x (n - 1)) (x (n + 1)) := by
  rw [← hx n]

end Papers.arxiv_2111_07813
