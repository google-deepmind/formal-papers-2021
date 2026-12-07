module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff
public import PaperLib.Geometry.Metric.CATZeroPacking.Basic

import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Separated Preimage Packing Bounds and Scaled Box Neighborhoods

This module formalizes weak `ε`-separation, coordinate-scaled open box neighborhoods, manifold
half-radius ball-volume ratio infima, and separated preimage packing bounds for `arXiv:2109.02135`
(`LMPrevised1.tex`) under standard Lean axioms, together with
compiling real-carrier counterexamples to both literal misprints in the unscaled / `r^2`-exponent
statement.

## Main declarations

- `Papers.arxiv_2109_02135.IsWeaklySeparated`,
  `Papers.arxiv_2109_02135.isWeaklySeparated_def`,
  `Papers.arxiv_2109_02135.isWeaklySeparated_iff`,
  `Papers.arxiv_2109_02135.isWeaklySeparated_empty`,
  `Papers.arxiv_2109_02135.isWeaklySeparated_singleton`,
  `Papers.arxiv_2109_02135.isWeaklySeparated_subset`,
  `Papers.arxiv_2109_02135.isWeaklySeparated_anti`,
  `Papers.arxiv_2109_02135.isWeaklySeparated_of_isDistSeparated`,
  `Papers.arxiv_2109_02135.pairwiseDisjoint_ball_of_isWeaklySeparated`.
- `Papers.arxiv_2109_02135.scaledBoxNeighborhood`,
  `Papers.arxiv_2109_02135.scaledBoxNeighborhood_def`,
  `Papers.arxiv_2109_02135.mem_scaledBoxNeighborhood`,
  `Papers.arxiv_2109_02135.self_subset_scaledBoxNeighborhood`,
  `Papers.arxiv_2109_02135.scaledBoxNeighborhood_mono`,
  `Papers.arxiv_2109_02135.mem_scaledBoxNeighborhood_of_inner_sub_le`.
- `Papers.arxiv_2109_02135.manifoldBallVolInf`,
  `Papers.arxiv_2109_02135.manifoldBallVolInf_def`,
  `Papers.arxiv_2109_02135.manifoldBallVolInf_nonneg`,
  `Papers.arxiv_2109_02135.mul_manifoldBallVolInf_le`,
  `Papers.arxiv_2109_02135.manifoldBallVolInfSq`,
  `Papers.arxiv_2109_02135.manifoldBallVolInfSq_def`.
- `Papers.arxiv_2109_02135.encard_preimage_inter_weaklySeparated_le`,
  `Papers.arxiv_2109_02135.ncard_preimage_inter_weaklySeparated_le`,
  `Papers.arxiv_2109_02135.not_unscaled_packing_preimage_bound`,
  `Papers.arxiv_2109_02135.not_wrong_exponent_packing_preimage_bound`.

## Source correspondence

- `LMPrevised1.tex`:
  - `[\cite{gromov}]` (lines 408–410): `Papers.arxiv_2109_02135.IsWeaklySeparated`,
    `Papers.arxiv_2109_02135.pairwiseDisjoint_ball_of_isWeaklySeparated`.
  - `\label{sec2a}` (lines 425–435): `Papers.arxiv_2109_02135.manifoldBallVolInf`,
    `Papers.arxiv_2109_02135.scaledBoxNeighborhood`,
    `Papers.arxiv_2109_02135.mem_scaledBoxNeighborhood_of_inner_sub_le`,
    `Papers.arxiv_2109_02135.encard_preimage_inter_weaklySeparated_le`,
    `Papers.arxiv_2109_02135.ncard_preimage_inter_weaklySeparated_le`,
    `Papers.arxiv_2109_02135.not_unscaled_packing_preimage_bound`,
    `Papers.arxiv_2109_02135.not_wrong_exponent_packing_preimage_bound`.
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Measure Metric Module Set Topology Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### Weak `ε`-Separation -/

section WeakSeparation
variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `Γ ⊆ X` of a pseudometric space is weakly `ε`-separated if every pair of distinct
points `x ≠ y` in `Γ` satisfies `ε ≤ dist x y`. -/
def IsWeaklySeparated (ε : ℝ) (Γ : Set X) : Prop :=
  Γ.Pairwise fun x y ↦ ε ≤ dist x y

/-- Definitional unfolding of `IsWeaklySeparated`. -/
theorem isWeaklySeparated_def (ε : ℝ) (Γ : Set X) :
    IsWeaklySeparated ε Γ = (Γ.Pairwise fun x y ↦ ε ≤ dist x y) := by rfl

/-- Pointwise characterization of `IsWeaklySeparated`. -/
@[simp, grind =]
theorem isWeaklySeparated_iff {ε : ℝ} {Γ : Set X} :
    IsWeaklySeparated ε Γ ↔ ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → ε ≤ dist x y := Iff.rfl

/-- The empty set is weakly `ε`-separated for every `ε : ℝ`. -/
@[grind .]
theorem isWeaklySeparated_empty (ε : ℝ) : IsWeaklySeparated ε (∅ : Set X) :=
  fun _ hx ↦ hx.elim

/-- Every singleton `{x}` is weakly `ε`-separated for every `ε : ℝ`. -/
@[grind .]
theorem isWeaklySeparated_singleton (ε : ℝ) (x : X) : IsWeaklySeparated ε ({x} : Set X) := by
  intro a ha b hb hab
  rw [mem_singleton_iff] at ha hb
  exact (hab (ha.trans hb.symm)).elim

/-- Subset monotonicity of `IsWeaklySeparated`. -/
theorem isWeaklySeparated_subset {ε : ℝ} {Γ₁ Γ₂ : Set X} (hsub : Γ₁ ⊆ Γ₂)
    (hΓ : IsWeaklySeparated ε Γ₂) : IsWeaklySeparated ε Γ₁ :=
  Set.Pairwise.mono hsub hΓ

/-- Antitonicity of `IsWeaklySeparated` in the threshold `ε₁ ≤ ε₂`. -/
theorem isWeaklySeparated_anti {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {Γ : Set X}
    (hΓ : IsWeaklySeparated ε₂ Γ) : IsWeaklySeparated ε₁ Γ :=
  hΓ.mono' fun _ _ ↦ hε.trans

/-- Strict `ε`-separation (`Metric.IsDistSeparated`) implies weak `ε`-separation
(`IsWeaklySeparated`). -/
theorem isWeaklySeparated_of_isDistSeparated {ε : ℝ} {Γ : Set X} (h : IsDistSeparated ε Γ) :
    IsWeaklySeparated ε Γ :=
  fun x hx y hy hne ↦ (isDistSeparated_iff.mp h x hx y hy hne).le

/-- Weak `ε`-separation of `Γ` implies that the open half-radius balls `Metric.ball γ (ε / 2)`
centered at points `γ ∈ Γ` are pairwise disjoint. -/
theorem pairwiseDisjoint_ball_of_isWeaklySeparated {ε : ℝ} {Γ : Set X}
    (hΓ : IsWeaklySeparated ε Γ) : Γ.PairwiseDisjoint fun γ ↦ ball γ (ε / 2) := by
  intro x hx y hy hxy
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  have h1 : dist z x < ε / 2 := mem_ball.mp hzx
  have h2 : dist z y < ε / 2 := mem_ball.mp hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri
  linarith [hΓ hx hy hxy]

end WeakSeparation

/-! ### Coordinate-Scaled Box Neighborhoods -/

section ScaledBoxNeighborhood

/-- The coordinate-scaled open `ε`-box neighborhood `A'(ε)` of a subset
`A ⊆ EuclideanSpace ℝ (Fin d)` relative to an orthonormal basis `b` and coordinate scale vector
`C : Fin d → ℝ`, consisting of all `y` such that `y + ∑ i, (t i * C i) • b i ∈ A` for some
`t : Fin d → ℝ` with `∀ i, |t i| < ε`. -/
def scaledBoxNeighborhood {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (C : Fin d → ℝ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ t : Fin d → ℝ, (∀ i, |t i| < ε) ∧ y + ∑ i, (t i * C i) • b i ∈ A}

/-- Definitional unfolding of `scaledBoxNeighborhood`. -/
theorem scaledBoxNeighborhood_def {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (C : Fin d → ℝ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    scaledBoxNeighborhood b C ε A =
      {y | ∃ t : Fin d → ℝ, (∀ i, |t i| < ε) ∧ y + ∑ i, (t i * C i) • b i ∈ A} := by rfl

/-- Membership characterization for `scaledBoxNeighborhood`. -/
@[simp, grind =]
theorem mem_scaledBoxNeighborhood {d : ℕ}
    {b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {C : Fin d → ℝ} {ε : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ scaledBoxNeighborhood b C ε A ↔
      ∃ t : Fin d → ℝ, (∀ i, |t i| < ε) ∧ y + ∑ i, (t i * C i) • b i ∈ A := Iff.rfl

/-- For `0 < ε`, every subset `A` is contained in `scaledBoxNeighborhood b C ε A` (via `t = 0`). -/
theorem self_subset_scaledBoxNeighborhood {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (C : Fin d → ℝ) {ε : ℝ}
    (hε : 0 < ε) (A : Set (EuclideanSpace ℝ (Fin d))) :
    A ⊆ scaledBoxNeighborhood b C ε A := fun _ hy ↦
  ⟨0, fun _ ↦ by simp [hε], by simp [hy]⟩

/-- Monotonicity of `scaledBoxNeighborhood` in `A`. -/
theorem scaledBoxNeighborhood_mono {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (C : Fin d → ℝ) (ε : ℝ)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin d))} (hA : A₁ ⊆ A₂) :
    scaledBoxNeighborhood b C ε A₁ ⊆ scaledBoxNeighborhood b C ε A₂ :=
  fun _ ⟨t, ht, hmem⟩ ↦ ⟨t, ht, hA hmem⟩

/-- Directional Lipschitz criterion for `scaledBoxNeighborhood`: if `0 < ε`, `∀ i, 0 ≤ C i`, and on
`M` every `x` within `dist x γ < ε / 2` of `γ` satisfies
`|⟪Φ x - Φ γ, b i⟫_ℝ| ≤ 2 * C i * dist x γ` for all `i`, then for every `γ ∈ Φ ⁻¹' A ∩ Γ` (with
`Γ ⊆ M`) and every `x ∈ M ∩ Metric.ball γ (ε / 2)`, `Φ x` belongs to
`scaledBoxNeighborhood b C ε A`. -/
theorem mem_scaledBoxNeighborhood_of_inner_sub_le {X : Type*} [PseudoMetricSpace X] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {C : Fin d → ℝ}
    (hC : ∀ i, 0 ≤ C i) {ε : ℝ} (hε : 0 < ε) {M Γ : Set X} (hΓM : Γ ⊆ M)
    {Φ : X → EuclideanSpace ℝ (Fin d)}
    (hbound : ∀ γ ∈ M, ∀ x ∈ M, dist x γ < ε / 2 → ∀ i, |⟪Φ x - Φ γ, b i⟫_ℝ| ≤ 2 * C i * dist x γ)
    {A : Set (EuclideanSpace ℝ (Fin d))} {γ x : X} (hγ : γ ∈ Φ ⁻¹' A ∩ Γ)
    (hx : x ∈ M ∩ ball γ (ε / 2)) :
    Φ x ∈ scaledBoxNeighborhood b C ε A := by
  classical
  have hγM : γ ∈ M := hΓM hγ.2
  have hxM : x ∈ M := hx.1
  have hdist : dist x γ < ε / 2 := mem_ball.mp hx.2
  let t : Fin d → ℝ := fun i ↦ if C i = 0 then 0 else -⟪Φ x - Φ γ, b i⟫_ℝ / C i
  refine ⟨t, fun i ↦ ?_, ?_⟩
  · dsimp only [t]
    split_ifs with hCi
    · simp [hε]
    · have hCi_pos : 0 < C i := lt_of_le_of_ne (hC i) (Ne.symm hCi)
      rw [abs_div, abs_neg, abs_of_pos hCi_pos, div_lt_iff₀ hCi_pos]
      nlinarith [hbound γ hγM x hxM hdist i]
  · have hterm (i : Fin d) : t i * C i = ⟪b i, Φ γ - Φ x⟫_ℝ := by
      have hneg : ⟪b i, Φ γ - Φ x⟫_ℝ = -⟪Φ x - Φ γ, b i⟫_ℝ := by
        rw [real_inner_comm, ← neg_sub (Φ x) (Φ γ), inner_neg_left]
      rw [hneg]; dsimp only [t]
      split_ifs with hCi
      · have hb := hbound γ hγM x hxM hdist i
        simp only [hCi, mul_zero, zero_mul] at hb ⊢
        simp [abs_nonpos_iff.mp hb]
      · exact div_mul_cancel₀ _ hCi
    simp_rw [hterm, b.sum_repr' (Φ γ - Φ x), add_sub_cancel]
    exact hγ.1

end ScaledBoxNeighborhood

/-! ### Manifold Ball-Volume Infima and Separated Preimage Packing Bounds -/

section ManifoldPacking

/-- The `d`-dimensional manifold half-radius ball-volume ratio infimum
`V_{M, ε₀} := inf_{x ∈ M, 0 < r ≤ ε₀} μ(M ∩ B(x, r / 2)).toReal / r^d`. -/
noncomputable def manifoldBallVolInf {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (M : Set X) (d : ℕ) (ε₀ : ℝ) : ℝ :=
  sInf ((fun p : X × ℝ ↦ (μ (M ∩ ball p.1 (p.2 / 2))).toReal / p.2 ^ d) '' (M ×ˢ Ioc 0 ε₀))

/-- Definitional unfolding of `manifoldBallVolInf`. -/
theorem manifoldBallVolInf_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (M : Set X) (d : ℕ) (ε₀ : ℝ) :
    manifoldBallVolInf μ M d ε₀ =
      sInf ((fun p : X × ℝ ↦ (μ (M ∩ ball p.1 (p.2 / 2))).toReal / p.2 ^ d) ''
        (M ×ˢ Ioc 0 ε₀)) := by rfl

/-- `manifoldBallVolInf` is always nonnegative. -/
theorem manifoldBallVolInf_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (M : Set X) (d : ℕ) (ε₀ : ℝ) :
    0 ≤ manifoldBallVolInf μ M d ε₀ := by
  rw [manifoldBallVolInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨⟨_, r⟩, ⟨_, hr, _⟩, rfl⟩
  exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le d)

/-- Pointwise lower bound from `manifoldBallVolInf`: for every `x ∈ M` and `0 < r ≤ ε₀`,
`r ^ d * manifoldBallVolInf μ M d ε₀ ≤ (μ (M ∩ ball x (r / 2))).toReal`. -/
theorem mul_manifoldBallVolInf_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {M : Set X} {d : ℕ} {ε₀ x_r : ℝ} {x : X} (hx : x ∈ M) (hr0 : 0 < x_r)
    (hrε : x_r ≤ ε₀) :
    x_r ^ d * manifoldBallVolInf μ M d ε₀ ≤ (μ (M ∩ ball x (x_r / 2))).toReal := by
  have hbdd : BddBelow
      ((fun p : X × ℝ ↦ (μ (M ∩ ball p.1 (p.2 / 2))).toReal / p.2 ^ d) '' (M ×ˢ Ioc 0 ε₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨_, r⟩, ⟨_, hr, _⟩, rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le d)
  exact (le_div_iff₀' (pow_pos hr0 d)).mp (csInf_le hbdd ⟨(x, x_r), ⟨hx, hr0, hrε⟩, rfl⟩)

/-- Literal `r^2`-exponent variant `inf_{x ∈ M, 0 < r ≤ ε₀} μ(M ∩ B(x, r / 2)).toReal / r^2`,
defined solely to state the compiling counterexample `not_wrong_exponent_packing_preimage_bound`
for `d ≠ 2`. -/
noncomputable def manifoldBallVolInfSq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (M : Set X) (ε₀ : ℝ) : ℝ :=
  sInf ((fun p : X × ℝ ↦ (μ (M ∩ ball p.1 (p.2 / 2))).toReal / p.2 ^ 2) '' (M ×ˢ Ioc 0 ε₀))

/-- Definitional unfolding of `manifoldBallVolInfSq`. -/
theorem manifoldBallVolInfSq_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (M : Set X) (ε₀ : ℝ) :
    manifoldBallVolInfSq μ M ε₀ =
      sInf ((fun p : X × ℝ ↦ (μ (M ∩ ball p.1 (p.2 / 2))).toReal / p.2 ^ 2) ''
        (M ×ˢ Ioc 0 ε₀)) := by rfl

private lemma finset_card_mul_manifoldBallVolInf_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ} (μ : Measure X) {M Γ : Set X}
    {Φ : X → EuclideanSpace ℝ (Fin d)}
    {b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {C : Fin d → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {ε₀ ε : ℝ} (hε0 : 0 < ε) (hεε₀ : ε ≤ ε₀)
    (hΓM : Γ ⊆ M) (hsep : IsWeaklySeparated ε Γ)
    (hinc : ∀ γ ∈ Φ ⁻¹' A ∩ Γ, ∀ x ∈ M ∩ ball γ (ε / 2), Φ x ∈ scaledBoxNeighborhood b C ε A)
    {F : Finset X} (hF : (F : Set X) ⊆ Φ ⁻¹' A ∩ Γ) :
    (F.card : ℝ≥0∞) * ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀) ≤
      μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A) := by
  let ν : Measure X := μ.restrict M
  have hdisj : (F : Set X).PairwiseDisjoint fun γ ↦ ball γ (ε / 2) :=
    pairwiseDisjoint_ball_of_isWeaklySeparated
      (isWeaklySeparated_subset (hF.trans inter_subset_right) hsep)
  have hball_le (γ : X) (hγ : γ ∈ F) :
      ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀) ≤ ν (ball γ (ε / 2)) := by
    have hγM : γ ∈ M := hΓM (hF (Finset.mem_coe.mpr hγ)).2
    rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_comm]
    exact (ENNReal.ofReal_le_ofReal (mul_manifoldBallVolInf_le μ hγM hε0 hεε₀)).trans
      ENNReal.ofReal_toReal_le
  calc (F.card : ℝ≥0∞) * ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀)
      = ∑ _γ ∈ F, ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ F, ν (ball γ (ε / 2)) := Finset.sum_le_sum hball_le
    _ = ν (⋃ γ ∈ F, ball γ (ε / 2)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_ball.measurableSet).symm
    _ = μ ((⋃ γ ∈ F, ball γ (ε / 2)) ∩ M) :=
          Measure.restrict_apply (F.measurableSet_biUnion fun _ _ ↦ isOpen_ball.measurableSet)
    _ ≤ μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A) := by
          refine measure_mono fun x ⟨hxU, hxM⟩ ↦ ⟨hxM, ?_⟩
          obtain ⟨γ, hγF, hxB⟩ := mem_iUnion₂.mp hxU
          exact hinc γ (hF (Finset.mem_coe.mpr hγF)) x ⟨hxM, hxB⟩

/-- **Separated preimage packing bound (`encard` / `ℝ≥0∞` form).** If `0 < ε ≤ ε₀`, `Γ ⊆ M` is
weakly `ε`-separated, `0 < manifoldBallVolInf μ M d ε₀`, and `Φ` maps `M ∩ ball γ (ε / 2)` into
`scaledBoxNeighborhood b C ε A` for every `γ ∈ Φ ⁻¹' A ∩ Γ`, then the extended cardinality of
`Φ ⁻¹' A ∩ Γ` is bounded above by `μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A)` divided by
`ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀)`. -/
theorem encard_preimage_inter_weaklySeparated_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ} (μ : Measure X) {M Γ : Set X}
    {Φ : X → EuclideanSpace ℝ (Fin d)}
    {b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {C : Fin d → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {ε₀ ε : ℝ} (hε0 : 0 < ε) (hεε₀ : ε ≤ ε₀)
    (hΓM : Γ ⊆ M) (hsep : IsWeaklySeparated ε Γ)
    (hinc : ∀ γ ∈ Φ ⁻¹' A ∩ Γ, ∀ x ∈ M ∩ ball γ (ε / 2), Φ x ∈ scaledBoxNeighborhood b C ε A)
    (hV : 0 < manifoldBallVolInf μ M d ε₀) :
    (((Φ ⁻¹' A ∩ Γ).encard : ℕ∞) : ℝ≥0∞) ≤
      μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A) /
        ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀) := by
  classical
  let c : ℝ≥0∞ := ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hε0 d) hV)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)]
  rcases (Φ ⁻¹' A ∩ Γ).finite_or_infinite with hfin | hinf
  · rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    exact finset_card_mul_manifoldBallVolInf_le μ hε0 hεε₀ hΓM hsep hinc
      (by simp [Set.Finite.coe_toFinset])
  · rw [hinf.encard_eq, ENat.toENNReal_top, ENNReal.top_mul hc0, top_le_iff]
    by_contra hne_top
    have hlt : μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A) / c < ⊤ :=
      ENNReal.div_lt_top hne_top hc0
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
    obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq N
    have hle := (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)).mpr
      (finset_card_mul_manifoldBallVolInf_le μ hε0 hεε₀ hΓM hsep hinc hFS)
    rw [hFcard] at hle
    exact not_lt_of_ge hle hN

/-- **Separated preimage packing bound (finite `ncard` / real form).** Under the hypotheses of
`encard_preimage_inter_weaklySeparated_le`, if in addition
`μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A) ≠ ⊤`, then `Φ ⁻¹' A ∩ Γ` is finite and its natural
cardinality satisfies
`((Φ ⁻¹' A ∩ Γ).ncard : ℝ) ≤ 1 / (ε ^ d * manifoldBallVolInf μ M d ε₀) *
  (μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A)).toReal`. -/
theorem ncard_preimage_inter_weaklySeparated_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ} (μ : Measure X) {M Γ : Set X}
    {Φ : X → EuclideanSpace ℝ (Fin d)}
    {b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {C : Fin d → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {ε₀ ε : ℝ} (hε0 : 0 < ε) (hεε₀ : ε ≤ ε₀)
    (hΓM : Γ ⊆ M) (hsep : IsWeaklySeparated ε Γ)
    (hinc : ∀ γ ∈ Φ ⁻¹' A ∩ Γ, ∀ x ∈ M ∩ ball γ (ε / 2), Φ x ∈ scaledBoxNeighborhood b C ε A)
    (hV : 0 < manifoldBallVolInf μ M d ε₀)
    (hfin_μ : μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A) ≠ ⊤) :
    (Φ ⁻¹' A ∩ Γ).Finite ∧
      ((Φ ⁻¹' A ∩ Γ).ncard : ℝ) ≤
        1 / (ε ^ d * manifoldBallVolInf μ M d ε₀) *
          (μ (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A)).toReal := by
  have hc_pos : 0 < ε ^ d * manifoldBallVolInf μ M d ε₀ := mul_pos (pow_pos hε0 d) hV
  have hc0 : ENNReal.ofReal (ε ^ d * manifoldBallVolInf μ M d ε₀) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have henc := encard_preimage_inter_weaklySeparated_le μ hε0 hεε₀ hΓM hsep hinc hV
  have hlt_top : (((Φ ⁻¹' A ∩ Γ).encard : ℕ∞) : ℝ≥0∞) < ⊤ :=
    lt_of_le_of_lt henc (ENNReal.div_lt_top hfin_μ hc0)
  have hfin : (Φ ⁻¹' A ∩ Γ).Finite := by
    rwa [lt_top_iff_ne_top, Ne, ENat.toENNReal_eq_top, Set.encard_eq_top_iff, Set.not_infinite]
      at hlt_top
  refine ⟨hfin, ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.div_ne_top hfin_μ hc0) henc
  rwa [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hc_pos.le, div_eq_inv_mul, ← one_div] at hreal

/-! ### Counterexamples to Unscaled Neighborhood and `r^2`-Exponent Variants -/

/-- **Counterexample to the unscaled `ε`-ball preimage packing bound.** In dimension `d = 2` on
`M = Set.univ ⊆ EuclideanSpace ℝ (Fin 2)` with smooth dilation `Φ x = (100 : ℝ) • x`, `A = {0}`,
`Γ = {0}`, `ε₀ = 2`, and `ε = 1`, all manifold, regularity, separation, positivity, and finiteness
hypotheses hold, yet replacing the `C`-scaled box neighborhood by the unscaled Euclidean `ε`-ball
neighborhood `{y | ∃ a ∈ A, dist y a < ε}` yields `#(Φ ⁻¹' A ∩ Γ) = 1 > 1 / 2500`. -/
theorem not_unscaled_packing_preimage_bound :
    ¬ ∀ (M : Set (EuclideanSpace ℝ (Fin 2)))
        (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (A Γ : Set (EuclideanSpace ℝ (Fin 2))) (ε₀ ε : ℝ),
        IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ 2 M →
        ContDiff ℝ ∞ Φ → MeasurableSet A → 0 < ε₀ → 0 < ε → ε < ε₀ →
        Γ ⊆ M → IsWeaklySeparated ε Γ → 0 < manifoldBallVolInf μHE[2] M 2 ε₀ →
        μHE[2] (M ∩ Φ ⁻¹' {y | ∃ a ∈ A, dist y a < ε}) ≠ ⊤ →
        ((Φ ⁻¹' A ∩ Γ).ncard : ℝ) ≤
          1 / (ε ^ 2 * manifoldBallVolInf μHE[2] M 2 ε₀) *
            (μHE[2] (M ∩ Φ ⁻¹' {y | ∃ a ∈ A, dist y a < ε})).toReal := by
  intro H
  let E2 := EuclideanSpace ℝ (Fin 2)
  let M : Set E2 := Set.univ
  let Φ : E2 → E2 := fun x ↦ (100 : ℝ) • x
  let A : Set E2 := {0}
  let Γ : Set E2 := {0}
  have hM : IsEmbeddedSubmanifold 𝓘(ℝ, E2) ∞ 2 M := by
    have h := isEmbeddedSubmanifold_univ (M := E2) 𝓘(ℝ, E2) ∞
    rwa [finrank_euclideanSpace_fin] at h
  have hΦ : ContDiff ℝ ∞ Φ := ((100 : ℝ) • ContinuousLinearMap.id ℝ E2).contDiff
  let ω₂ : ℝ := (volume (ball (0 : E2) 1)).toReal
  have hω₂_pos : 0 < ω₂ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E2) one_pos).ne' measure_ball_lt_top.ne
  have hball_vol (x : E2) {r : ℝ} (hr : 0 < r) :
      (μHE[2] (M ∩ ball x r)).toReal = r ^ 2 * ω₂ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, univ_inter,
      Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le 2)]
  have hV_eq : manifoldBallVolInf μHE[2] M 2 2 = ω₂ / 4 := by
    have hset : ((fun p : E2 × ℝ ↦ (μHE[2] (M ∩ ball p.1 (p.2 / 2))).toReal / p.2 ^ 2) ''
        (M ×ˢ Ioc (0 : ℝ) 2)) = {ω₂ / 4} := by
      ext v; constructor
      · rintro ⟨⟨x, r⟩, ⟨_, hr0, _⟩, rfl⟩
        dsimp only at hr0 ⊢
        rw [mem_singleton_iff, hball_vol x (half_pos hr0)]
        have hr_ne : r ≠ 0 := hr0.ne'
        field_simp [hr_ne]; ring
      · intro hv
        rw [mem_singleton_iff] at hv; subst hv
        refine ⟨((0 : E2), 1), ⟨mem_univ _, zero_lt_one, by norm_num⟩, ?_⟩
        dsimp only
        rw [hball_vol 0 (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [manifoldBallVolInf_def, hset, csInf_singleton]
  have hV_pos : 0 < manifoldBallVolInf μHE[2] M 2 2 := by rw [hV_eq]; linarith
  have hpre : Φ ⁻¹' {y : E2 | ∃ a ∈ A, dist y a < 1} = ball (0 : E2) (1 / 100) := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, A, mem_singleton_iff, exists_eq_left, dist_zero_right,
      Φ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100), mem_ball]
    constructor <;> intro h <;> linarith
  have hfin_μ : μHE[2] (M ∩ Φ ⁻¹' {y : E2 | ∃ a ∈ A, dist y a < 1}) ≠ ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, univ_inter, hpre]
    exact measure_ball_lt_top.ne
  have hbad := H M Φ A Γ 2 1 hM hΦ (measurableSet_singleton 0) (by norm_num) (by norm_num)
    (by norm_num) (subset_univ _) (isWeaklySeparated_singleton 1 0) hV_pos hfin_μ
  have hncard : (Φ ⁻¹' A ∩ Γ).ncard = 1 := by
    have heq : Φ ⁻¹' A ∩ Γ = {(0 : E2)} := by ext x; simp [Φ, A, Γ]
    rw [heq, Set.ncard_singleton]
  rw [hncard, Nat.cast_one, hV_eq, hpre, hball_vol 0 (by norm_num : (0 : ℝ) < 1 / 100)] at hbad
  have hcalc : 1 / ((1 : ℝ) ^ 2 * (ω₂ / 4)) * ((1 / 100 : ℝ) ^ 2 * ω₂) = 1 / 2500 := by
    field_simp [hω₂_pos.ne']; ring
  rw [hcalc] at hbad; norm_num at hbad

/-- **Counterexample to the `r^2`-exponent preimage packing bound for `d = 1`.** On
`M = Set.univ ⊆ EuclideanSpace ℝ (Fin 1)` with `Φ = id`, canonical orthonormal basis `b`, unit
scale `C = 1`, `A = {0}`, `Γ = {0}`, `ε₀ = 1 / 10`, and `ε = 1 / 20`, all manifold, smoothness,
directional Lipschitz, separation, positivity, and finiteness hypotheses hold, yet dividing by
`r^2` instead of `r^d` (`d = 1`) in `manifoldBallVolInfSq` forces the RHS to be at most `1 / 5`
while `#(Φ ⁻¹' A ∩ Γ) = 1`. -/
theorem not_wrong_exponent_packing_preimage_bound :
    ¬ ∀ (M : Set (EuclideanSpace ℝ (Fin 1)))
        (Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (b : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (C : Fin 1 → ℝ)
        (A Γ : Set (EuclideanSpace ℝ (Fin 1))) (ε₀ ε : ℝ),
        IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ 1 M →
        ContDiff ℝ ∞ Φ → (∀ i, 0 ≤ C i) →
        (∀ γ ∈ M, ∀ x ∈ M, dist x γ < ε / 2 → ∀ i, |⟪Φ x - Φ γ, b i⟫_ℝ| ≤ 2 * C i * dist x γ) →
        MeasurableSet A → 0 < ε₀ → 0 < ε → ε < ε₀ →
        Γ ⊆ M → IsWeaklySeparated ε Γ → 0 < manifoldBallVolInfSq μHE[1] M ε₀ →
        μHE[1] (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A) ≠ ⊤ →
        ((Φ ⁻¹' A ∩ Γ).ncard : ℝ) ≤
          1 / (ε ^ 1 * manifoldBallVolInfSq μHE[1] M ε₀) *
            (μHE[1] (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C ε A)).toReal := by
  intro H
  let E1 := EuclideanSpace ℝ (Fin 1)
  let M : Set E1 := Set.univ
  let Φ : E1 → E1 := id
  let b : OrthonormalBasis (Fin 1) ℝ E1 := EuclideanSpace.basisFun (Fin 1) ℝ
  let C : Fin 1 → ℝ := fun _ ↦ 1
  let A : Set E1 := {0}
  let Γ : Set E1 := {0}
  have hM : IsEmbeddedSubmanifold 𝓘(ℝ, E1) ∞ 1 M := by
    have h := isEmbeddedSubmanifold_univ (M := E1) 𝓘(ℝ, E1) ∞
    rwa [finrank_euclideanSpace_fin] at h
  have hdir : ∀ γ ∈ M, ∀ x ∈ M, dist x γ < (1 / 20 : ℝ) / 2 →
      ∀ i : Fin 1, |⟪Φ x - Φ γ, b i⟫_ℝ| ≤ 2 * C i * dist x γ := by
    intro γ _ x _ _ i
    have hcs := abs_real_inner_le_norm (x - γ) (b i)
    rw [b.norm_eq_one i, mul_one, ← dist_eq_norm] at hcs
    dsimp only [Φ, id_eq, C]; linarith [dist_nonneg (x := x) (y := γ)]
  let ω₁ : ℝ := (volume (ball (0 : E1) 1)).toReal
  have hω₁_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E1) one_pos).ne' measure_ball_lt_top.ne
  have hball_vol (x : E1) {r : ℝ} (hr : 0 < r) :
      (μHE[1] (M ∩ ball x r)).toReal = r * ω₁ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, univ_inter,
      Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin, pow_one,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
  have hV_ge : 5 * ω₁ ≤ manifoldBallVolInfSq μHE[1] M (1 / 10) := by
    rw [manifoldBallVolInfSq_def]
    refine le_csInf ⟨_, ⟨((0 : E1), 1 / 10), ⟨mem_univ _, by norm_num, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, r⟩, ⟨_, hr0, hr10⟩, rfl⟩
    dsimp only at hr0 hr10 ⊢
    rw [hball_vol x (half_pos hr0), show r / 2 * ω₁ / r ^ 2 = ω₁ / (2 * r) by
      field_simp [hr0.ne'], le_div_iff₀ (by positivity)]
    nlinarith
  have hV_pos : 0 < manifoldBallVolInfSq μHE[1] M (1 / 10) :=
    lt_of_lt_of_le (by positivity) hV_ge
  have hbox_sub : scaledBoxNeighborhood b C (1 / 20) A ⊆ ball (0 : E1) (1 / 20) := by
    rintro y ⟨t, ht, hyA⟩
    rw [mem_singleton_iff, Fin.sum_univ_one] at hyA
    have hy_eq : y = -(t 0 • b 0) := by
      dsimp only [C] at hyA; rw [mul_one] at hyA
      exact eq_neg_of_add_eq_zero_left hyA
    rw [mem_ball_zero_iff, hy_eq, norm_neg, norm_smul, b.norm_eq_one 0, mul_one, Real.norm_eq_abs]
    exact ht 0
  have hfin_μ : μHE[1] (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C (1 / 20) A) ≠ ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, univ_inter]
    exact (lt_of_le_of_lt (measure_mono hbox_sub) measure_ball_lt_top).ne
  have hbad := H M Φ b C A Γ (1 / 10) (1 / 20) hM contDiff_id (fun _ ↦ zero_le_one) hdir
    (measurableSet_singleton 0) (by norm_num) (by norm_num) (by norm_num) (subset_univ _)
    (isWeaklySeparated_singleton _ 0) hV_pos hfin_μ
  have hncard : (Φ ⁻¹' A ∩ Γ).ncard = 1 := by
    have heq : Φ ⁻¹' A ∩ Γ = {(0 : E1)} := by ext x; simp [Φ, A, Γ]
    rw [heq, Set.ncard_singleton]
  have hvol_le : (μHE[1] (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C (1 / 20) A)).toReal
      ≤ (1 / 20 : ℝ) * ω₁ := by
    have hle : (volume (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C (1 / 20) A)).toReal ≤
        (volume (ball (0 : E1) (1 / 20))).toReal :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (inter_subset_right.trans hbox_sub))
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      ← univ_inter (ball (0 : E1) (1 / 20)),
      hball_vol 0 (by norm_num : (0 : ℝ) < 1 / 20)] at hle
    exact hle
  have hrhs_le : 1 / ((1 / 20 : ℝ) ^ 1 * manifoldBallVolInfSq μHE[1] M (1 / 10)) *
      (μHE[1] (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C (1 / 20) A)).toReal ≤
        1 / 5 := by
    calc 1 / ((1 / 20 : ℝ) ^ 1 * manifoldBallVolInfSq μHE[1] M (1 / 10)) *
            (μHE[1] (M ∩ Φ ⁻¹' scaledBoxNeighborhood b C (1 / 20) A)).toReal
        ≤ 1 / ((1 / 20 : ℝ) ^ 1 * (5 * ω₁)) * ((1 / 20 : ℝ) * ω₁) := by
          refine mul_le_mul (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hV_ge (by positivity))) hvol_le
            ENNReal.toReal_nonneg (by positivity)
      _ = 1 / 5 := by field_simp [hω₁_pos.ne']
  rw [hncard, Nat.cast_one] at hbad; linarith

end ManifoldPacking

end Papers.arxiv_2109_02135
