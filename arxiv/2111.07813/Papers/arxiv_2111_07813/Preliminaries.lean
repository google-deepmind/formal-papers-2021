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

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Digital Images and Digital Metric Spaces

Foundational properties for digital images `(X, κ)` in `ℤ^n` (reusing `SimpleGraph.DigitalImage`,
`Combinatorics.Grid.cuAdj`, `Combinatorics.Grid.cuAdjGraph`, `Combinatorics.Grid.intInterval`, and
`SimpleGraph.IsDigitalContinuous` from `PaperLib.Combinatorics.DigitalTopology.Basic`), and
digital metric spaces `(X, d, κ)` equipped with `ℓ_p` metrics (`1 ≤ p ≤ ∞`) induced from
`PiLp p (fun _ : Fin n ↦ ℝ)`.

## Main declarations

- `Papers.arxiv_2111_07813.DigitalMetricSpace`,
  `Papers.arxiv_2111_07813.DigitalMetricSpace.ofDigitalImage`: a metric space equipped with a
  graph adjacency, and its construction from any `SimpleGraph.DigitalImage n`.
- `Papers.arxiv_2111_07813.toPiLpReal`, `Papers.arxiv_2111_07813.lpLatticeMetric`,
  `Papers.arxiv_2111_07813.euclideanLatticeMetric`: canonical `ℓ_p` and Euclidean metrics on
  `ℤ^n` induced from `PiLp`.
- `Papers.arxiv_2111_07813.lpLattice_one_le_dist_of_ne`,
  `Papers.arxiv_2111_07813.lpLattice_completeSpace`,
  `Papers.arxiv_2111_07813.lpLattice_completeSpace_univ`,
  `Papers.arxiv_2111_07813.lpLattice_isClosed`,
  `Papers.arxiv_2111_07813.exists_min_pos_lpLattice_dist`: discreteness, completeness,
  closedness of subsets, and attainment of the minimum positive `ℓ_p` distance on `X ⊆ ℤ^n`.
- `Papers.arxiv_2111_07813.dist_euclideanLatticeMetric_one`,
  `Papers.arxiv_2111_07813.cuAdjGraph_one_one_adj_iff`: 1D Euclidean distance and `c₁`-adjacency
  characterizations.

## Source correspondence

- `4-4-22notInAGTformat.tex`, Section 2 (`Preliminaries`,
  lines 151–248) and Section 2.1 (`Digital metric spaces`, ``, lines 249–278);
  closedness remark on `ℓ_p` metrics (`lines 905–908`).
-/

public section

namespace Papers.arxiv_2111_07813

open scoped ENNReal

/-- A digital metric space `(X, d, κ)` consists of a metric space `(X, d)` together with a
symmetric irreflexive adjacency relation `κ : SimpleGraph X`. -/
@[ext]
structure DigitalMetricSpace (X : Type*) [MetricSpace X] where
  /-- The symmetric irreflexive adjacency relation on `X`. -/
  adj : SimpleGraph X

/-- Construct a `DigitalMetricSpace` from a `SimpleGraph.DigitalImage n` and a metric on
`Fin n → ℤ`. -/
@[expose]
def DigitalMetricSpace.ofDigitalImage {n : ℕ} (I : SimpleGraph.DigitalImage n)
    (m : MetricSpace (Fin n → ℤ)) :
    @DigitalMetricSpace I.carrier (@Subtype.metricSpace _ _ m) :=
  ⟨I.adj⟩

/-- Adjacency of `DigitalMetricSpace.ofDigitalImage I m` agrees with `I.adj`. -/
@[simp]
lemma DigitalMetricSpace.ofDigitalImage_adj {n : ℕ} (I : SimpleGraph.DigitalImage n)
    (m : MetricSpace (Fin n → ℤ)) :
    (DigitalMetricSpace.ofDigitalImage I m).adj = I.adj :=
  rfl

/-- Canonical embedding of `ℤ^n` into `PiLp p (fun _ : Fin n ↦ ℝ)`. -/
@[expose]
def toPiLpReal (n : ℕ) (p : ℝ≥0∞) (x : Fin n → ℤ) : PiLp p (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp p (fun i ↦ (x i : ℝ))

/-- Definitional unfolding of `toPiLpReal`. -/
lemma toPiLpReal_def (n : ℕ) (p : ℝ≥0∞) (x : Fin n → ℤ) :
    toPiLpReal n p x = WithLp.toLp p (fun i ↦ (x i : ℝ)) :=
  rfl

/-- Coordinatewise evaluation of `toPiLpReal`. -/
@[simp]
lemma toPiLpReal_ofLp_apply (n : ℕ) (p : ℝ≥0∞) (x : Fin n → ℤ) (i : Fin n) :
    (toPiLpReal n p x).ofLp i = (x i : ℝ) :=
  rfl

/-- The canonical embedding `toPiLpReal n p : (Fin n → ℤ) → PiLp p (fun _ : Fin n ↦ ℝ)` is
injective. -/
lemma toPiLpReal_injective (n : ℕ) (p : ℝ≥0∞) : Function.Injective (toPiLpReal n p) := by
  intro x y h
  ext i
  have hi : (x i : ℝ) = (y i : ℝ) := congr_fun (congr_arg WithLp.ofLp h) i
  exact Int.cast_injective hi

/-- The canonical `ℓ_p` metric space structure on `ℤ^n` induced from
`PiLp p (fun _ : Fin n ↦ ℝ)` for `1 ≤ p ≤ ∞`. -/
@[expose, instance_reducible]
noncomputable def lpLatticeMetric (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : MetricSpace (Fin n → ℤ) :=
  MetricSpace.induced (toPiLpReal n p) (toPiLpReal_injective n p) inferInstance

/-- The canonical Euclidean (`ℓ_2`) metric space structure on `ℤ^n`. -/
noncomputable abbrev euclideanLatticeMetric (n : ℕ) : MetricSpace (Fin n → ℤ) :=
  @lpLatticeMetric n 2 ⟨by norm_num⟩

/-- Distance under `lpLatticeMetric n p` agrees with `PiLp` distance. -/
@[simp]
lemma dist_lpLatticeMetric (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : Fin n → ℤ) :
    @dist _ (lpLatticeMetric n p).toDist x y = dist (toPiLpReal n p x) (toPiLpReal n p y) :=
  rfl

/-- In dimension `1`, the Euclidean lattice distance equals `|x 0 - y 0|`. -/
lemma dist_euclideanLatticeMetric_one (x y : Fin 1 → ℤ) :
    @dist _ (euclideanLatticeMetric 1).toDist x y = |(x 0 : ℝ) - (y 0 : ℝ)| := by
  rw [dist_lpLatticeMetric, PiLp.dist_eq_of_L2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.dist_eq,
    toPiLpReal_ofLp_apply, sq_abs, Finset.sum_singleton]
  exact Real.sqrt_sq_eq_abs _

/-- In dimension `1`, `c₁`-adjacency holds if and only if `|x 0 - y 0| = 1`. -/
lemma cuAdjGraph_one_one_adj_iff (x y : Fin 1 → ℤ) :
    (Combinatorics.Grid.cuAdjGraph 1 1).Adj x y ↔ |x 0 - y 0| = 1 := by
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  constructor
  · rintro ⟨hne, _, hall⟩
    have h0 : x 0 ≠ y 0 := fun h ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h)
    by_contra hne1
    exact h0 (hall 0 hne1)
  · intro h
    have h0 : x 0 ≠ y 0 := by
      intro heq
      simp [heq] at h
    refine ⟨fun heq ↦ h0 (congrFun heq 0), (Finset.card_le_univ _).trans (by simp),
      fun j hj ↦ ?_⟩
    rw [Fin.eq_zero j] at hj
    exact absurd h hj

/-- Coordinate difference bound by `ℓ_p` distance on `ℤ^n` for `1 ≤ p ≤ ∞`. -/
lemma abs_sub_le_lpLattice_dist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x y : Fin n → ℤ) (i : Fin n) :
    |(x i : ℝ) - (y i : ℝ)| ≤ @dist _ (lpLatticeMetric n p).toDist x y := by
  rw [dist_lpLatticeMetric]
  have h1 : ‖(toPiLpReal n p x - toPiLpReal n p y) i‖ ≤
      ‖toPiLpReal n p x - toPiLpReal n p y‖ :=
    PiLp.norm_apply_le (toPiLpReal n p x - toPiLpReal n p y) i
  simpa [toPiLpReal_def, dist_eq_norm, Real.norm_eq_abs] using h1

/-- Distinct points of `ℤ^n` have `ℓ_p` distance at least `1` for every `1 ≤ p ≤ ∞`. -/
lemma lpLattice_one_le_dist_of_ne {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : Fin n → ℤ} (hxy : x ≠ y) :
    (1 : ℝ) ≤ @dist _ (lpLatticeMetric n p).toDist x y := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 : (1 : ℤ) ≤ |x i - y i| := Int.one_le_abs (sub_ne_zero.mpr hi)
  have h2 : (1 : ℝ) ≤ |(x i : ℝ) - (y i : ℝ)| := by exact_mod_cast h1
  exact h2.trans (abs_sub_le_lpLattice_dist x y i)

/-- Any two points of `ℤ^n` at `ℓ_p` distance strictly less than `1` are equal. -/
lemma lpLattice_eq_of_dist_lt_one {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : Fin n → ℤ} (hd : @dist _ (lpLatticeMetric n p).toDist x y < 1) :
    x = y := by
  by_contra hne
  linarith [lpLattice_one_le_dist_of_ne (p := p) hne]

/-- Every subset `X ⊆ ℤ^n` is complete under the `ℓ_p` metric (`1 ≤ p ≤ ∞`). -/
lemma lpLattice_completeSpace {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Set (Fin n → ℤ)) :
    @CompleteSpace X (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toUniformSpace := by
  refine @Metric.complete_of_cauchySeq_tendsto X
    (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toPseudoMetricSpace fun u hu ↦ ?_
  rcases (@Metric.cauchySeq_iff X _
    (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toPseudoMetricSpace).mp hu 1 zero_lt_one
    with ⟨N, hN⟩
  refine ⟨u N, (@Metric.tendsto_atTop X ℕ
    (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toPseudoMetricSpace _ _ _).mpr
    fun ε hε ↦ ⟨N, fun k hk ↦ ?_⟩⟩
  have heq : u k = u N := Subtype.ext (lpLattice_eq_of_dist_lt_one (p := p) (hN k hk N le_rfl))
  rw [heq, @dist_self _ (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toPseudoMetricSpace]
  exact hε

/-- The ambient lattice `ℤ^n` is complete under any `ℓ_p` metric (`1 ≤ p ≤ ∞`). -/
lemma lpLattice_completeSpace_univ {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @CompleteSpace (Fin n → ℤ) (lpLatticeMetric n p).toUniformSpace := by
  refine @Metric.complete_of_cauchySeq_tendsto (Fin n → ℤ)
    (lpLatticeMetric n p).toPseudoMetricSpace fun u hu ↦ ?_
  rcases (@Metric.cauchySeq_iff (Fin n → ℤ) _
    (lpLatticeMetric n p).toPseudoMetricSpace).mp hu 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨u N, (@Metric.tendsto_atTop (Fin n → ℤ) ℕ
    (lpLatticeMetric n p).toPseudoMetricSpace _ _ _).mpr fun ε hε ↦ ⟨N, fun k hk ↦ ?_⟩⟩
  have heq : u k = u N := lpLattice_eq_of_dist_lt_one (p := p) (hN k hk N le_rfl)
  rw [heq, @dist_self _ (lpLatticeMetric n p).toPseudoMetricSpace]
  exact hε

/-- Every subset `S ⊆ ℤ^n` is closed under any `ℓ_p` metric (`1 ≤ p ≤ ∞`) since the metric space
is uniformly discrete. -/
lemma lpLattice_isClosed {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (Fin n → ℤ)) :
    @IsClosed (Fin n → ℤ) (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace S := by
  rw [← @isOpen_compl_iff _ S (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace,
    @Metric.isOpen_iff _ (lpLatticeMetric n p).toPseudoMetricSpace]
  intro y hy
  refine ⟨1, zero_lt_one, fun z hz hzy ↦ ?_⟩
  rw [@Metric.mem_ball _ (lpLatticeMetric n p).toPseudoMetricSpace] at hz
  have heq : z = y := lpLattice_eq_of_dist_lt_one (p := p) hz
  exact hy (heq ▸ hzy)

/-- Translation invariance of the `ℓ_p` distance on `ℤ^n`. -/
lemma lpLattice_dist_eq_sub_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x y : Fin n → ℤ) :
    @dist _ (lpLatticeMetric n p).toDist x y =
      @dist _ (lpLatticeMetric n p).toDist (x - y) 0 := by
  rw [dist_lpLatticeMetric, dist_lpLatticeMetric]
  have hsub : toPiLpReal n p (x - y) - toPiLpReal n p 0 =
      toPiLpReal n p x - toPiLpReal n p y := by
    ext i
    simp [toPiLpReal_def]
  rw [dist_eq_norm, dist_eq_norm, hsub]

/-- If `X ⊆ ℤ^n` has at least two distinct points and `d` is any `ℓ_p` metric (`1 ≤ p ≤ ∞`),
then the set of distances between distinct points of `X` attains a positive minimum. -/
theorem exists_min_pos_lpLattice_dist {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) (hX : ∃ x y : X, x ≠ y) :
    let m : MetricSpace X := @Subtype.metricSpace _ _ (lpLatticeMetric n p)
    ∃ u₀ v₀ : X, u₀ ≠ v₀ ∧ 0 < @dist _ m.toDist u₀ v₀ ∧
      ∀ x y : X, x ≠ y → @dist _ m.toDist u₀ v₀ ≤ @dist _ m.toDist x y := by
  dsimp only
  set m : MetricSpace X := @Subtype.metricSpace _ _ (lpLatticeMetric n p)
  rcases hX with ⟨a, b, hab⟩
  set R : ℝ := @dist _ m.toDist a b
  set M : ℤ := (⌈R⌉₊ : ℤ)
  set box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-M) M
  set candDists : Finset ℝ := box.image fun z ↦ @dist _ (lpLatticeMetric n p).toDist z 0
  set S : Set ℝ :=
    {d : ℝ | ∃ x y : X, x ≠ y ∧ @dist _ m.toDist x y ≤ R ∧ @dist _ m.toDist x y = d}
  have hS_sub : S ⊆ (candDists : Set ℝ) := by
    rintro d ⟨x, y, _, hdR, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨x.1 - y.1, ?_, (lpLattice_dist_eq_sub_zero x.1 y.1).symm⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have habs_real : |(x.1 i : ℝ) - (y.1 i : ℝ)| ≤ R :=
      (abs_sub_le_lpLattice_dist x.1 y.1 i).trans hdR
    have habs_int : |x.1 i - y.1 i| ≤ M := by
      rw [abs_le] at habs_real ⊢
      constructor
      · have hle : (-M : ℝ) ≤ (x.1 i - y.1 i : ℤ) := by
          have : (-(⌈R⌉₊ : ℝ)) ≤ -R := neg_le_neg (Nat.le_ceil R)
          push_cast [M]
          linarith
        exact_mod_cast hle
      · have hle : ((x.1 i - y.1 i : ℤ) : ℝ) ≤ M := by
          push_cast [M]
          linarith [Nat.le_ceil R]
        exact_mod_cast hle
    exact abs_le.mp habs_int
  have hS_fin : S.Finite := candDists.finite_toSet.subset hS_sub
  have hS_ne : S.Nonempty := ⟨R, a, b, hab, le_rfl, rfl⟩
  have hmem : hS_fin.toFinset.min' (hS_fin.toFinset_nonempty.mpr hS_ne) ∈ S := by
    rw [← Set.Finite.mem_toFinset]
    exact Finset.min'_mem _ _
  rcases hmem with ⟨u₀, v₀, huv, _, hmin_eq⟩
  refine ⟨u₀, v₀, huv, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ @dist _ m.toDist u₀ v₀ :=
      lpLattice_one_le_dist_of_ne (p := p) (Subtype.coe_ne_coe.mpr huv)
    linarith
  · intro x y hxy
    by_cases hle : @dist _ m.toDist x y ≤ R
    · have hmem' : @dist _ m.toDist x y ∈ hS_fin.toFinset :=
        (hS_fin.mem_toFinset).mpr ⟨x, y, hxy, hle, rfl⟩
      rw [hmin_eq]
      exact Finset.min'_le _ _ hmem'
    · push Not at hle
      have hu₀_le : @dist _ m.toDist u₀ v₀ ≤ R := by
        have hmem_a : R ∈ hS_fin.toFinset :=
          (hS_fin.mem_toFinset).mpr ⟨a, b, hab, le_rfl, rfl⟩
        rw [hmin_eq]
        exact Finset.min'_le _ _ hmem_a
      linarith

end Papers.arxiv_2111_07813
