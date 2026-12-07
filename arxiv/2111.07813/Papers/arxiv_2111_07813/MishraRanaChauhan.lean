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
public import Papers.arxiv_2111_07813.Contractions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Assertions in Mishra et al. (2019), Rana and Garg (2020), and Chauhan et al. (2021)

Formalization of Sections 5, 6, and 7 of Laurence Boxer, *Remarks on Fixed Point Assertions in
Digital Topology, 5* (`arXiv:2111.07813v3`), covering:
- Section 5 (Figure 12): vacuity of Theorem 4 of Mishra et al. (2019) when `h = 0`, with an
  explicit fixed-point-free and coincidence-free counterexample on `[0, 1]_ℤ`.
- Section 6 (Figure 13): Boxer's Theorem 6.1 proving that on any subset `X ⊆ ℤ^n` with at least
  two distinct points equipped with any `ℓ_p` metric (`1 ≤ p ≤ ∞`), no function `T : X → X`
  satisfies the hypotheses of Theorem 4.1 of Rana and Garg (2020), under scalar, function, and
  literal universal interpretations of `(4.1)`.
- Section 7 (Figures 14–15): cross-reference to the refutation of Proposition 2.7
  (`Papers.arxiv_2111_07813.kannanContraction_not_digitallyContinuous`), well-typed
  formalization of Definition 3.1 and Theorem 3.3 of Chauhan et al. (2021), algebraic properties
  of `chauhanM`, vacuity when negative coefficients `μ, ω` are not excluded, and an explicit
  fixed-point-free counterexample on `[0, 1]_ℤ` with measurable selector `ξ`.

## Main declarations

- **Section 5 (Mishra et al. 2019, Theorem 4, Figure 12)**:
  - `Papers.arxiv_2111_07813.MishraThm4Condition`,
    `Papers.arxiv_2111_07813.mishraThm4Condition_def`,
    `Papers.arxiv_2111_07813.mishraThm4_holds_for_zero`,
    `Papers.arxiv_2111_07813.mishraThm4_counterexample`.
- **Section 6 (Rana & Garg 2020, Theorem 4.1, Figure 13, and Boxer's Theorem 6.1)**:
  - `Papers.arxiv_2111_07813.RanaThm41Hypotheses`,
    `Papers.arxiv_2111_07813.RanaThm41FnHypotheses`,
    `Papers.arxiv_2111_07813.RanaThm41LiteralHypotheses`,
    `Papers.arxiv_2111_07813.boxer_thm6_1_of_injective_strict`,
    `Papers.arxiv_2111_07813.boxer_thm6_1`,
    `Papers.arxiv_2111_07813.boxer_thm6_1_fn`,
    `Papers.arxiv_2111_07813.boxer_thm6_1_literal`,
    `Papers.arxiv_2111_07813.boxer_thm6_1_digitalImage`.
- **Section 7 (Chauhan et al. 2021, Definition 3.1 & Theorem 3.3, Figures 14–15)**:
  - `Papers.arxiv_2111_07813.chauhanM`,
    `Papers.arxiv_2111_07813.chauhanM_nonneg_of_nonneg`,
    `Papers.arxiv_2111_07813.chauhanM_nonpos_neg_one_one`,
    `Papers.arxiv_2111_07813.chauhanM_ge_mul_dist`,
    `Papers.arxiv_2111_07813.IsChauhanGeneralizedExpansive`,
    `Papers.arxiv_2111_07813.IsChauhanGeneralizedExpansiveWith`,
    `Papers.arxiv_2111_07813.chauhan_thm3_3_negative_coeff_vacuity`,
    `Papers.arxiv_2111_07813.chauhan_thm3_3_counterexample`,
    `Papers.arxiv_2111_07813.chauhanM_iterate_term_eq`.

## Source correspondence

- `4-4-22notInAGTformat.tex`, Sections 5–7 (`lines 1045–1248`),
  Theorem 6.1 (`lines 1110–1127`), Equation `(4.1)` (Figure 13), Equation `(3a)` (Figure 14),
  and Figures 12–15 (`MishraThm4.eps`, `RanaThm4.1.eps`, `ChauhanDef3.1.eps`,
  `ChauhanThm3.3.eps`).
-/

public section

namespace Papers.arxiv_2111_07813

open scoped ENNReal

/-! ### Section 5: Theorem 4 of Mishra et al. (2019) (Figure 12) -/

/-- Inequality `(i)` from Theorem 4 of Mishra et al. (2019) (Figure 12 of `arXiv:2111.07813v3`)
for a digital metric space `(L, b)` with coefficient `k ≥ 1` and maps `f, g : L → L`. -/
def MishraThm4Condition {L : Type*} (b : L → L → ℝ) (k h : ℝ) (f g : L → L) : Prop :=
  1 ≤ k ∧ k * h < 1 ∧
    ∀ x y : L,
      b (f x) (f y) ≥
        h * min (b (g x) (g y))
          (min (b (f y) (g y)) ((1 / (2 * k)) * (b (g x) (f y) + b (g y) (f x))))

/-- Definitional unfolding of `MishraThm4Condition`. -/
lemma mishraThm4Condition_def {L : Type*} (b : L → L → ℝ) (k h : ℝ) (f g : L → L) :
    MishraThm4Condition b k h f g =
      (1 ≤ k ∧ k * h < 1 ∧
        ∀ x y : L,
          b (f x) (f y) ≥
            h * min (b (g x) (g y))
              (min (b (f y) (g y)) ((1 / (2 * k)) * (b (g x) (f y) + b (g y) (f x))))) := by
  rfl

/-- Because no lower bound is imposed on `h` in Theorem 4 of Mishra et al. (2019), setting `h = 0`
satisfies `k * h < 1` and reduces the inequality to `b(f x, f y) ≥ 0`, which holds for all
functions `f, g : L → L` on any metric space `(L, b)`. -/
theorem mishraThm4_holds_for_zero {L : Type*} [MetricSpace L] {k : ℝ} (hk : 1 ≤ k)
    (f g : L → L) :
    MishraThm4Condition dist k 0 f g := by
  refine ⟨hk, by linarith, fun x y ↦ ?_⟩
  simp only [zero_mul, ge_iff_le]
  exact dist_nonneg

/-- Counterexample refuting Theorem 4 of Mishra et al. (2019): on `L = [0, 1]_ℤ` with Euclidean
metric and `c₁`-adjacency (`k = 1`, `h = 0`), the constant maps `f(x) = 0` and `g(x) = 1` are
digitally continuous, have complete ranges, and satisfy `MishraThm4Condition`, yet `f` and `g` have
no coincidence point and no common fixed point. -/
theorem mishraThm4_counterexample :
    let L : SimpleGraph.DigitalImage 1 := SimpleGraph.intIntervalDigitalImage 0 1 (by norm_num)
    let mL : MetricSpace L.carrier := @Subtype.metricSpace _ _ (euclideanLatticeMetric 1)
    let D : @DigitalMetricSpace L.carrier mL :=
      DigitalMetricSpace.ofDigitalImage L (euclideanLatticeMetric 1)
    let p0 : L.carrier := ⟨![0], ⟨by norm_num, by norm_num⟩⟩
    let p1 : L.carrier := ⟨![1], ⟨by norm_num, by norm_num⟩⟩
    let f : L.carrier → L.carrier := fun _ ↦ p0
    let g : L.carrier → L.carrier := fun _ ↦ p1
    MishraThm4Condition (@dist L.carrier mL.toDist) 1 0 f g ∧
      @CompleteSpace L.carrier mL.toUniformSpace ∧
      @IsComplete L.carrier mL.toUniformSpace (Set.range f) ∧
      @IsComplete L.carrier mL.toUniformSpace (Set.range g) ∧
      D.adj.IsDigitalContinuous D.adj f ∧
      D.adj.IsDigitalContinuous D.adj g ∧
      (∀ x : L.carrier, f x ≠ g x) ∧
      (∀ x : L.carrier, ¬ (f x = x ∧ g x = x)) := by
  let L : SimpleGraph.DigitalImage 1 := SimpleGraph.intIntervalDigitalImage 0 1 (by norm_num)
  let mL : MetricSpace L.carrier := @Subtype.metricSpace _ _ (euclideanLatticeMetric 1)
  let D : @DigitalMetricSpace L.carrier mL :=
    DigitalMetricSpace.ofDigitalImage L (euclideanLatticeMetric 1)
  let p0 : L.carrier := ⟨![0], ⟨by norm_num, by norm_num⟩⟩
  let p1 : L.carrier := ⟨![1], ⟨by norm_num, by norm_num⟩⟩
  let f : L.carrier → L.carrier := fun _ ↦ p0
  let g : L.carrier → L.carrier := fun _ ↦ p1
  have hne : p0 ≠ p1 := by
    intro h
    have hv : (![0] : Fin 1 → ℤ) 0 = (![1] : Fin 1 → ℤ) 0 :=
      congr_arg (fun z : L.carrier ↦ z.1 0) h
    simp at hv
  have hf_comp : @IsComplete L.carrier mL.toUniformSpace (Set.range f) := by
    have hsub : Set.range f ⊆ ({p0} : Set L.carrier) := by
      rintro _ ⟨_, rfl⟩
      exact Set.mem_singleton _
    exact @IsCompact.isComplete L.carrier mL.toUniformSpace _
      (@Set.Finite.isCompact L.carrier mL.toUniformSpace.toTopologicalSpace _
        ((Set.finite_singleton p0).subset hsub))
  have hg_comp : @IsComplete L.carrier mL.toUniformSpace (Set.range g) := by
    have hsub : Set.range g ⊆ ({p1} : Set L.carrier) := by
      rintro _ ⟨_, rfl⟩
      exact Set.mem_singleton _
    exact @IsCompact.isComplete L.carrier mL.toUniformSpace _
      (@Set.Finite.isCompact L.carrier mL.toUniformSpace.toTopologicalSpace _
        ((Set.finite_singleton p1).subset hsub))
  exact ⟨@mishraThm4_holds_for_zero L.carrier mL 1 le_rfl f g,
    lpLattice_completeSpace 2 L.carrier, hf_comp, hg_comp,
    SimpleGraph.isDigitalContinuous_const D.adj D.adj p0,
    SimpleGraph.isDigitalContinuous_const D.adj D.adj p1,
    fun _ ↦ hne, fun x ⟨hfx, hgx⟩ ↦ hne (hfx.trans hgx.symm)⟩

/-! ### Section 6: Theorem 4.1 of Rana and Garg (2020) and Boxer's Theorem 6.1 (Figure 13) -/

/-- Hypotheses of Theorem 4.1 of Rana and Garg (2020) (Figure 13 of `arXiv:2111.07813v3`) with
scalar `φ : ℝ`: `T : X → X` is injective and satisfies items `1`, `2`, `3`, and `(4.1)` for all
`u ≠ v` in `X` and some `α, β, γ > 0` with `α + β + γ < 1`. -/
def RanaThm41Hypotheses {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  Function.Injective T ∧
    ∃ α β γ φ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
      ∀ u v : X, u ≠ v →
        dist (T u) (T v) ≤ α * dist u v ∧
        dist (T u) (T v) ≤ β * (dist u (T u) + dist v (T v)) ∧
        dist (T u) (T v) ≤ γ * (dist u (T v) + dist v (T v)) ∧
        dist (T u) (T v) < φ * zamfirescuMax T u v

/-- Alternative interpretation of Theorem 4.1 of Rana and Garg (2020) (Figure 13, `L1100–1105`)
where `φ : ℝ → ℝ` in `(4.1)` is a function applied to the Zamfirescu maximum. -/
def RanaThm41FnHypotheses {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  Function.Injective T ∧
    ∃ (α β γ : ℝ) (φ : ℝ → ℝ), 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
      ∀ u v : X, u ≠ v →
        dist (T u) (T v) ≤ α * dist u v ∧
        dist (T u) (T v) ≤ β * (dist u (T u) + dist v (T v)) ∧
        dist (T u) (T v) ≤ γ * (dist u (T v) + dist v (T v)) ∧
        dist (T u) (T v) < φ (zamfirescuMax T u v)

/-- Literal universal quantification of items `1`–`3` and `(4.1)` from Figure 13 of
`arXiv:2111.07813v3` over all `α, β, γ > 0` with `α + β + γ < 1`. -/
def RanaThm41LiteralHypotheses {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  Function.Injective T ∧
    ∃ φ : ℝ,
      ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ < 1 →
        ∀ u v : X, u ≠ v →
          dist (T u) (T v) ≤ α * dist u v ∧
          dist (T u) (T v) ≤ β * (dist u (T u) + dist v (T v)) ∧
          dist (T u) (T v) ≤ γ * (dist u (T v) + dist v (T v)) ∧
          dist (T u) (T v) < φ * zamfirescuMax T u v

/-- Core obstruction behind Theorem 6.1 of `arXiv:2111.07813v3`: on any subset `X ⊆ ℤ^n` with at
least two distinct points under any `ℓ_p` metric (`1 ≤ p ≤ ∞`), no injective map `T : X → X` can
satisfy `d(T u, T v) ≤ α d(u, v)` for all `u ≠ v` with a constant `α < 1`. -/
theorem boxer_thm6_1_of_injective_strict {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) (hX : ∃ x y : X, x ≠ y) :
    ¬ ∃ (T : X → X) (α : ℝ), Function.Injective T ∧ α < 1 ∧
      ∀ u v : X, u ≠ v →
        @dist X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toDist (T u) (T v) ≤
          α * @dist X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toDist u v := by
  rintro ⟨T, α, hinj, hα, hineq⟩
  rcases exists_min_pos_lpLattice_dist (p := p) X hX with ⟨u₀, v₀, huv, hpos, hmin⟩
  have hTuv : T u₀ ≠ T v₀ := fun heq ↦ huv (hinj heq)
  have hle_min := hmin (T u₀) (T v₀) hTuv
  have h1 := hineq u₀ v₀ huv
  nlinarith

/-- Theorem 6.1 of `arXiv:2111.07813v3`: if `X ⊆ ℤ^n` has more than one point and `d` is any
`ℓ_p` metric (`1 ≤ p ≤ ∞`), then no function `T : X → X` satisfies the hypotheses shown in
Figure 13 (Theorem 4.1 of Rana and Garg 2020, scalar `φ`). -/
theorem boxer_thm6_1 {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) (hX : ∃ x y : X, x ≠ y) :
    ¬ ∃ T : X → X, @RanaThm41Hypotheses X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)) T := by
  rintro ⟨T, hinj, α, β, γ, _, _, hβ, hγ, hsum, hineq⟩
  exact boxer_thm6_1_of_injective_strict (p := p) X hX
    ⟨T, α, hinj, by linarith, fun u v huv ↦ (hineq u v huv).1⟩

/-- Function-`φ` version of Theorem 6.1 for `RanaThm41FnHypotheses`. -/
theorem boxer_thm6_1_fn {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) (hX : ∃ x y : X, x ≠ y) :
    ¬ ∃ T : X → X,
      @RanaThm41FnHypotheses X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)) T := by
  rintro ⟨T, hinj, α, β, γ, _, _, hβ, hγ, hsum, hineq⟩
  exact boxer_thm6_1_of_injective_strict (p := p) X hX
    ⟨T, α, hinj, by linarith, fun u v huv ↦ (hineq u v huv).1⟩

/-- Corollary of Theorem 6.1 for the literal universal statement `RanaThm41LiteralHypotheses`. -/
theorem boxer_thm6_1_literal {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) (hX : ∃ x y : X, x ≠ y) :
    ¬ ∃ T : X → X,
      @RanaThm41LiteralHypotheses X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)) T := by
  rintro ⟨T, hinj, φ, hall⟩
  exact boxer_thm6_1 (p := p) X hX
    ⟨T, hinj, 1 / 4, 1 / 4, 1 / 4, φ, by norm_num, by norm_num, by norm_num, by norm_num,
      hall (1 / 4) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Specialization of Theorem 6.1 (`arXiv:2111.07813v3`) to any `SimpleGraph.DigitalImage n` with
at least two distinct points under any `ℓ_p` metric (`1 ≤ p ≤ ∞`). -/
theorem boxer_thm6_1_digitalImage {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (I : SimpleGraph.DigitalImage n) (hI : ∃ x y : I.carrier, x ≠ y) :
    @CompleteSpace I.carrier (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toUniformSpace ∧
      ¬ ∃ T : I.carrier → I.carrier,
        @RanaThm41Hypotheses I.carrier (@Subtype.metricSpace _ _ (lpLatticeMetric n p)) T :=
  ⟨lpLattice_completeSpace p I.carrier, boxer_thm6_1 (p := p) I.carrier hI⟩

/-! ### Section 7: Definition 3.1 and Theorem 3.3 of Chauhan et al. (2021) (Figures 14–15) -/

/-- The right-hand side expression `M(x, y)` of Equation `(3a)` in Definition 3.1 of Chauhan et al.
(2021) (Figure 14 of `arXiv:2111.07813v3`), inserting the intended `max` operator and omitting the
extraneous third parameter `a`. -/
@[expose]
noncomputable def chauhanM {Y : Type*} [MetricSpace Y] (S : Y → Y) (μ ω : ℝ) (x y : Y) : ℝ :=
  μ * zamfirescuMax S x y + ω * dist x y

/-- When `μ ≥ 0` and `ω ≥ 0`, `chauhanM S μ ω x y` is non-negative. -/
theorem chauhanM_nonneg_of_nonneg {Y : Type*} [MetricSpace Y] (S : Y → Y) {μ ω : ℝ}
    (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (x y : Y) :
    0 ≤ chauhanM S μ ω x y := by
  have hmax : 0 ≤ zamfirescuMax S x y := le_max_of_le_left dist_nonneg
  exact add_nonneg (mul_nonneg hμ hmax) (mul_nonneg hω dist_nonneg)

/-- When `μ = -1` and `ω = 1` (so `μ + ω = 0 ∈ [0, 1)`), `chauhanM S (-1) 1 x y ≤ 0` holds
unconditionally for every metric space `Y` and every map `S : Y → Y`. -/
theorem chauhanM_nonpos_neg_one_one {Y : Type*} [MetricSpace Y] (S : Y → Y) (x y : Y) :
    chauhanM S (-1) 1 x y ≤ 0 := by
  have hle : dist x y ≤ zamfirescuMax S x y := le_max_left _ _
  simp only [chauhanM, neg_one_mul, one_mul]
  linarith

/-- Lower bound `(μ + ω) * d(x, y) ≤ chauhanM S μ ω x y` when `μ ≥ 0` (regardless of the sign of
`ω`). -/
theorem chauhanM_ge_mul_dist {Y : Type*} [MetricSpace Y] (S : Y → Y) {μ : ℝ} (hμ : 0 ≤ μ)
    (ω : ℝ) (x y : Y) :
    (μ + ω) * dist x y ≤ chauhanM S μ ω x y := by
  have hle : dist x y ≤ zamfirescuMax S x y := le_max_left _ _
  have hmul : μ * dist x y ≤ μ * zamfirescuMax S x y := mul_le_mul_of_nonneg_left hle hμ
  simp only [chauhanM]
  linarith

/-- Well-typed two-parameter reading of Definition 3.1 of Chauhan et al. (2021) (Figure 14):
there exist `α : Y × Y → [0, ∞)`, `ψ : ℝ → ℝ` with `ψ(t) ≤ t` for `t ≥ 0`, and `μ, ω ∈ ℝ` with
`0 ≤ μ + ω < 1` such that `ψ(d(S x, S y)) ≥ α(x, y) M(x, y)` for all `x, y ∈ Y`. -/
def IsChauhanGeneralizedExpansive {Y : Type*} [MetricSpace Y] (S : Y → Y) : Prop :=
  ∃ (α : Y → Y → ℝ) (ψ : ℝ → ℝ) (μ ω : ℝ),
    (∀ x y : Y, 0 ≤ α x y) ∧
    0 ≤ μ + ω ∧
    μ + ω < 1 ∧
    (∀ t ≥ 0, 0 ≤ ψ t ∧ ψ t ≤ t) ∧
    ∀ x y : Y, ψ (dist (S x) (S y)) ≥ α x y * chauhanM S μ ω x y

/-- Random-variable / measurable-selector form of Definition 3.1 of Chauhan et al. (2021)
(Figure 14), explicitly carrying a measurable selector `ξ : Ω → Y`. -/
def IsChauhanGeneralizedExpansiveWith {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MetricSpace Y] (S : Y → Y) (ξ : Ω → Y) : Prop :=
  Measurable ξ ∧
    ∃ (α : Y → Y → ℝ) (ψ : ℝ → ℝ) (μ ω : ℝ),
      (∀ x y : Y, 0 ≤ α x y) ∧
      0 ≤ μ + ω ∧
      μ + ω < 1 ∧
      (∀ t ≥ 0, 0 ≤ ψ t ∧ ψ t ≤ t) ∧
      ∀ u v : Ω, ψ (dist (S (ξ u)) (S (ξ v))) ≥ α (ξ u) (ξ v) * chauhanM S μ ω (ξ u) (ξ v)

/-- Formalization of Boxer's observation (`L1176–1177`): because non-negativity of `μ` and `ω` is
not stated in Definition 3.1 (Figure 14), choosing `μ = -1`, `ω = 1` (with `μ + ω = 0 ∈ [0, 1)`),
`α ≡ 1`, and `ψ = id` makes every self-map `S : Y → Y` on any metric space satisfy the expansion
condition vacuously. -/
theorem chauhan_thm3_3_negative_coeff_vacuity {Y : Type*} [MetricSpace Y] (S : Y → Y) :
    IsChauhanGeneralizedExpansive S := by
  refine ⟨fun _ _ ↦ 1, id, -1, 1, fun _ _ ↦ zero_le_one, by norm_num, by norm_num,
    fun t ht ↦ ⟨ht, le_rfl⟩, fun x y ↦ ?_⟩
  simp only [id_eq, one_mul, ge_iff_le]
  exact (chauhanM_nonpos_neg_one_one S x y).trans dist_nonneg

/-- Counterexample showing that even under strengthened standard assumptions (complete digital
metric space `Y = [0, 1]_ℤ` with Euclidean metric and `c₁`-adjacency, measurable surjective
selector `ξ = id`, bijective and `c₁`-digitally continuous `S : Y ≃ Y`, `μ, ω ≥ 0` with
`μ + ω < 1`, `α(u₀, S⁻¹ u₀) ≥ 1`), a generalized expansive mapping in the sense of Definition 3.1
and Theorem 3.3 of Chauhan et al. (Figures 14–15) need not have any fixed point. -/
theorem chauhan_thm3_3_counterexample :
    let Y : SimpleGraph.DigitalImage 1 := SimpleGraph.intIntervalDigitalImage 0 1 (by norm_num)
    let mY : MetricSpace Y.carrier := @Subtype.metricSpace _ _ (euclideanLatticeMetric 1)
    let D : @DigitalMetricSpace Y.carrier mY :=
      DigitalMetricSpace.ofDigitalImage Y (euclideanLatticeMetric 1)
    let ms : MeasurableSpace Y.carrier := ⊤
    let ξ : Y.carrier → Y.carrier := id
    ∃ (S : Y.carrier ≃ Y.carrier) (α : Y.carrier → Y.carrier → ℝ) (ψ : ℝ → ℝ) (μ ω : ℝ),
      @CompleteSpace Y.carrier mY.toUniformSpace ∧
      @Measurable Y.carrier Y.carrier ms ms ξ ∧
      Function.Surjective ξ ∧
      (∀ x y : Y.carrier, 0 ≤ α x y) ∧
      0 ≤ μ ∧
      0 ≤ ω ∧
      μ + ω < 1 ∧
      (∀ t ≥ 0, 0 ≤ ψ t ∧ ψ t ≤ t) ∧
      Continuous ψ ∧
      StrictMono ψ ∧
      ψ 0 = 0 ∧
      @IsChauhanGeneralizedExpansiveWith Y.carrier Y.carrier ms ms mY S ξ ∧
      (∀ x y : Y.carrier, 1 ≤ α x y → 1 ≤ α (S.symm x) (S.symm y)) ∧
      (∀ u v : Y.carrier,
        ψ (@dist _ mY.toDist (S (ξ u)) (S (ξ v))) ≥
          α (ξ u) (ξ v) * @chauhanM Y.carrier mY S μ ω (ξ u) (ξ v)) ∧
      (∃ u₀ : Y.carrier, α (ξ u₀) (S.symm (ξ u₀)) ≥ 1) ∧
      D.adj.IsDigitalContinuous D.adj S ∧
      ∀ x : Y.carrier, S x ≠ x := by
  let Y : SimpleGraph.DigitalImage 1 := SimpleGraph.intIntervalDigitalImage 0 1 (by norm_num)
  let mY : MetricSpace Y.carrier := @Subtype.metricSpace _ _ (euclideanLatticeMetric 1)
  let D : @DigitalMetricSpace Y.carrier mY :=
    DigitalMetricSpace.ofDigitalImage Y (euclideanLatticeMetric 1)
  let ms : MeasurableSpace Y.carrier := ⊤
  let ξ : Y.carrier → Y.carrier := id
  let p0 : Y.carrier := ⟨![0], ⟨by norm_num, by norm_num⟩⟩
  let p1 : Y.carrier := ⟨![1], ⟨by norm_num, by norm_num⟩⟩
  have hp01 : p0 ≠ p1 := by
    intro h
    have hv : (![0] : Fin 1 → ℤ) 0 = (![1] : Fin 1 → ℤ) 0 :=
      congr_arg (fun z : Y.carrier ↦ z.1 0) h
    simp at hv
  let swapFn : Y.carrier → Y.carrier := fun x ↦ if x = p0 then p1 else p0
  have hmem01 : ∀ x : Y.carrier, x = p0 ∨ x = p1 := by
    rintro ⟨xv, hx⟩
    have hx_int : (0 : ℤ) ≤ xv 0 ∧ xv 0 ≤ 1 := hx
    have hcases : xv 0 = 0 ∨ xv 0 = 1 := by omega
    rcases hcases with h0 | h1
    · left
      exact Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    · right
      exact Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h1)
  have hswap_invol : Function.Involutive swapFn := by
    intro x
    rcases hmem01 x with rfl | rfl
    · simp [swapFn, hp01.symm]
    · simp [swapFn, hp01.symm]
  let S : Y.carrier ≃ Y.carrier := hswap_invol.toPerm swapFn
  have hSp0 : S p0 = p1 := by
    change swapFn p0 = p1
    simp [swapFn]
  have hSp1 : S p1 = p0 := by
    change swapFn p1 = p0
    simp [swapFn, hp01.symm]
  have hSsymm_p0 : S.symm p0 = p1 := by
    change swapFn p0 = p1
    simp [swapFn]
  have hdist01 : @dist _ mY.toDist p0 p1 = 1 := by
    change dist (toPiLpReal 1 2 (![0] : Fin 1 → ℤ)) (toPiLpReal 1 2 (![1] : Fin 1 → ℤ)) = 1
    rw [PiLp.dist_eq_of_L2]
    simp [Real.dist_eq]
  let α : Y.carrier → Y.carrier → ℝ := fun x y ↦ if x = y then 0 else 1
  have hα_nonneg : ∀ x y : Y.carrier, 0 ≤ α x y := fun x y ↦ by
    dsimp only [α]
    split_ifs <;> norm_num
  have hineq : ∀ u v : Y.carrier,
      id (@dist _ mY.toDist (S (ξ u)) (S (ξ v))) ≥
        α (ξ u) (ξ v) * @chauhanM Y.carrier mY S (1 / 2) 0 (ξ u) (ξ v) := by
    intro u v
    dsimp only [ξ, α]
    rcases hmem01 u with rfl | rfl <;> rcases hmem01 v with rfl | rfl
    · simp only [chauhanM]
      rw [zamfirescuMax_def]
      simp [hSp0, @dist_self _ mY.toPseudoMetricSpace]
    · simp only [id_eq, hp01, ↓reduceIte, one_mul, ge_iff_le, chauhanM]
      rw [zamfirescuMax_def]
      simp only [hSp0, hSp1, @dist_self _ mY.toPseudoMetricSpace,
        @dist_comm _ mY.toPseudoMetricSpace p1 p0, hdist01, add_zero, zero_mul]
      norm_num
    · simp only [id_eq, hp01.symm, ↓reduceIte, one_mul, ge_iff_le, chauhanM]
      rw [zamfirescuMax_def]
      simp only [hSp0, hSp1, @dist_self _ mY.toPseudoMetricSpace,
        @dist_comm _ mY.toPseudoMetricSpace p1 p0, hdist01, add_zero, zero_mul]
      norm_num
    · simp only [chauhanM]
      rw [zamfirescuMax_def]
      simp [hSp1, @dist_self _ mY.toPseudoMetricSpace]
  refine ⟨S, α, id, 1 / 2, 0,
    lpLattice_completeSpace 2 Y.carrier, @measurable_id Y.carrier ms, Function.surjective_id,
    hα_nonneg, by norm_num, le_rfl, by norm_num, fun _ ht ↦ ⟨ht, le_rfl⟩, continuous_id,
    strictMono_id, rfl, ?_, ?_, hineq,
    ⟨p0, by dsimp only [ξ, id_eq, α]; rw [hSsymm_p0]; simp [hp01]⟩, ?_, ?_⟩
  · refine ⟨@measurable_id Y.carrier ms, α, id, 1 / 2, 0, hα_nonneg, by norm_num, by norm_num,
      fun _ ht ↦ ⟨ht, le_rfl⟩, hineq⟩
  · intro x y hxy
    dsimp only [α] at hxy ⊢
    by_cases heq : x = y
    · simp only [heq, ↓reduceIte] at hxy
      norm_num at hxy
    · have hne' : S.symm x ≠ S.symm y := fun h ↦ heq (S.symm.injective h)
      simp [hne']
  · rw [SimpleGraph.isDigitalContinuous_iff_adjOrEq]
    intro x y hadj
    rw [SimpleGraph.adjOrEq_iff]
    rcases hmem01 x with rfl | rfl <;> rcases hmem01 y with rfl | rfl
    · exact absurd rfl hadj.ne
    · left
      rw [hSp0, hSp1]
      exact hadj.symm
    · left
      rw [hSp0, hSp1]
      exact hadj.symm
    · exact absurd rfl hadj.ne
  · intro x
    rcases hmem01 x with rfl | rfl
    · rw [hSp0]
      exact hp01.symm
    · rw [hSp1]
      exact hp01

/-- Verification of Boxer's correction to statement `(3e)` in Section 7 (`L1234–1242`): according
to Equation `(3a)` of Figure 14, the third term in `M(ξ uₙ, ξ uₙ₋₁)` is
`ω d(ξ uₙ, ξ uₙ₋₁)` rather than `ω(ξ uₙ, ξ uₙ₋₁)`. -/
theorem chauhanM_iterate_term_eq {Y : Type*} [MetricSpace Y] (S : Y → Y) (μ ω : ℝ)
    (ξ : ℕ → Y) (n : ℕ) :
    chauhanM S μ ω (ξ n) (ξ (n - 1)) =
      μ * zamfirescuMax S (ξ n) (ξ (n - 1)) + ω * dist (ξ n) (ξ (n - 1)) :=
  rfl

end Papers.arxiv_2111_07813
