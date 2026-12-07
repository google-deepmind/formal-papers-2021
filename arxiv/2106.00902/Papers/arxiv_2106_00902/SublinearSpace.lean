module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Basic
public import PaperLib.Probability.SublinearExpectation.Duality
public import PaperLib.Probability.SublinearExpectation.Capacity

/-!
# General Sublinear Expectation Spaces, Sublinear Distributions, and Sequential Independence

This module formalizes Peng's axiomatic framework of sublinear expectation spaces
$(\Omega, \mathcal{H}, \mathbb{E})$ as used in Section 4 of Li and Zong (`arXiv:2106.00902`),
including bounded Lipschitz function spaces $C_{b,\mathrm{Lip}}$, identical distribution
(`Definition 4.2`), and sequential Peng independence (`Definition 4.3`).

## Main declarations

* `Papers.arxiv_2106_00902.IsBoundedLip`,
  `Papers.arxiv_2106_00902.exists_isBoundedLip_approx_on_Icc`: bounded Lipschitz functions
  $C_{b,\mathrm{Lip}}$ on a pseudometric space, with algebraic, lattice, composition, ramp
  cutoff, conditional slice closure, and compact-interval inf-convolution approximation.
* `Papers.arxiv_2106_00902.SublinearExpectationSpace`: Peng's triple $(\Omega, \mathcal{H},
  \mathbb{E})$ (`Definition 4.1`), bridged to `ProbabilityTheory.IsSublinearExpectation` and
  instantiated on $L^1_{\mathcal{P}}$ credal families (`SublinearExpectationSpace.ofCredal`) and
  pushforward sublinear distributions (`SublinearExpectationSpace.ofDist`).
* `Papers.arxiv_2106_00902.sublinearDistSpace`,
  `Papers.arxiv_2106_00902.IsIdenticallyDistributed`,
  `Papers.arxiv_2106_00902.IsIndepNext`, `Papers.arxiv_2106_00902.IsIndepSeq`,
  `Papers.arxiv_2106_00902.IsIIDSeq`: sublinear distribution, identical distribution
  (`Definition 4.2`), and sequential Peng independence (`Definition 4.3`).

## Source correspondence

* Section 4, `Definition 4.1` (`main.tex` lines 271–295): `IsBoundedLip`,
  `SublinearExpectationSpace`, `SublinearExpectationSpace.isSublinearExpectation`,
  `SublinearExpectationSpace.ofCredal`.
* Section 4, `Definition 4.2` & `Definition 4.3` (`main.tex` lines 297–322):
  `sublinearDistSpace`, `SublinearExpectationSpace.ofDist`, `IsIdenticallyDistributed`,
  `IsIndepNext`, `IsIndepSeq`, `IsIIDSeq`, `IsBoundedLip.exp_snoc`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2106_00902

/-! ### 1. Bounded Lipschitz functions (`C_{b,Lip}`) -/

section BoundedLip

/-- A real-valued function `φ` on a pseudometric space is bounded and Lipschitz (`C_{b,Lip}`). -/
def IsBoundedLip {α : Type*} [PseudoMetricSpace α] (φ : α → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x, |φ x| ≤ C) ∧ (∃ K : NNReal, LipschitzWith K φ)

/-- Definitional unfolding of `IsBoundedLip φ`. -/
theorem isBoundedLip_def {α : Type*} [PseudoMetricSpace α] (φ : α → ℝ) :
    IsBoundedLip φ = ((∃ C : ℝ, ∀ x, |φ x| ≤ C) ∧ (∃ K : NNReal, LipschitzWith K φ)) := by
  rfl

/-- Characterization of `IsBoundedLip φ` by global boundedness and Lipschitz continuity. -/
@[simp, grind =] theorem isBoundedLip_iff {α : Type*} [PseudoMetricSpace α] {φ : α → ℝ} :
    IsBoundedLip φ ↔ (∃ C : ℝ, ∀ x, |φ x| ≤ C) ∧ (∃ K : NNReal, LipschitzWith K φ) := by
  rfl

/-- Every bounded Lipschitz function admits a nonnegative global bound. -/
theorem IsBoundedLip.bdd_nonneg {α : Type*} [PseudoMetricSpace α] {φ : α → ℝ}
    (hφ : IsBoundedLip φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := hφ.1
  exact ⟨Max.max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

/-- Every bounded Lipschitz function is continuous. -/
theorem IsBoundedLip.continuous {α : Type*} [PseudoMetricSpace α] {φ : α → ℝ}
    (hφ : IsBoundedLip φ) : Continuous φ :=
  let ⟨_, hK⟩ := hφ.2
  hK.continuous

/-- Constant functions are bounded and Lipschitz. -/
theorem isBoundedLip_const {α : Type*} [PseudoMetricSpace α] (c : ℝ) :
    IsBoundedLip (fun _ : α ↦ c) :=
  ⟨⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, LipschitzWith.const c⟩⟩

/-- Pointwise sum of two bounded Lipschitz functions is bounded and Lipschitz. -/
theorem IsBoundedLip.add {α : Type*} [PseudoMetricSpace α] {φ ψ : α → ℝ}
    (hφ : IsBoundedLip φ) (hψ : IsBoundedLip ψ) :
    IsBoundedLip (fun x ↦ φ x + ψ x) := by
  obtain ⟨C₁, hC₁⟩ := hφ.1
  obtain ⟨C₂, hC₂⟩ := hψ.1
  obtain ⟨K₁, hK₁⟩ := hφ.2
  obtain ⟨K₂, hK₂⟩ := hψ.2
  refine ⟨⟨C₁ + C₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩,
    ⟨K₁ + K₂, ?_⟩⟩
  simpa using hK₁.add hK₂

/-- Pointwise negation of a bounded Lipschitz function is bounded and Lipschitz. -/
theorem IsBoundedLip.neg {α : Type*} [PseudoMetricSpace α] {φ : α → ℝ}
    (hφ : IsBoundedLip φ) :
    IsBoundedLip (fun x ↦ -φ x) := by
  obtain ⟨C, hC⟩ := hφ.1
  obtain ⟨K, hK⟩ := hφ.2
  exact ⟨⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩, ⟨K, hK.neg⟩⟩

/-- Pointwise difference of two bounded Lipschitz functions is bounded and Lipschitz. -/
theorem IsBoundedLip.sub {α : Type*} [PseudoMetricSpace α] {φ ψ : α → ℝ}
    (hφ : IsBoundedLip φ) (hψ : IsBoundedLip ψ) :
    IsBoundedLip (fun x ↦ φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Scalar multiple of a bounded Lipschitz function is bounded and Lipschitz. -/
theorem IsBoundedLip.smul {α : Type*} [PseudoMetricSpace α] (c : ℝ) {φ : α → ℝ}
    (hφ : IsBoundedLip φ) :
    IsBoundedLip (fun x ↦ c * φ x) := by
  obtain ⟨C, hC⟩ := hφ.bdd_nonneg
  obtain ⟨K, hK⟩ := hφ.2
  let cNN : NNReal := ⟨|c|, abs_nonneg c⟩
  refine ⟨⟨|c| * C, fun x ↦ ?_⟩, ⟨cNN * K, ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC.2 x) (abs_nonneg c)
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_mul, Real.dist_eq, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hK.dist_le_mul x y)
      (abs_nonneg c)

/-- Pointwise product of two bounded Lipschitz functions is bounded and Lipschitz. -/
theorem IsBoundedLip.mul {α : Type*} [PseudoMetricSpace α] {φ ψ : α → ℝ}
    (hφ : IsBoundedLip φ) (hψ : IsBoundedLip ψ) :
    IsBoundedLip (fun x ↦ φ x * ψ x) := by
  obtain ⟨C₁, hC₁⟩ := hφ.bdd_nonneg
  obtain ⟨C₂, hC₂⟩ := hψ.bdd_nonneg
  obtain ⟨K₁, hK₁⟩ := hφ.2
  obtain ⟨K₂, hK₂⟩ := hψ.2
  let c₁NN : NNReal := ⟨C₁, hC₁.1⟩
  let c₂NN : NNReal := ⟨C₂, hC₂.1⟩
  refine ⟨⟨C₁ * C₂, fun x ↦ ?_⟩, ⟨c₁NN * K₂ + c₂NN * K₁, ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul (hC₁.2 x) (hC₂.2 x) (abs_nonneg _) hC₁.1
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    have hsplit : φ x * ψ x - φ y * ψ y = φ x * (ψ x - ψ y) + (φ x - φ y) * ψ y := by ring
    have h1 : |φ x * (ψ x - ψ y)| ≤ C₁ * (K₂ * dist x y) := by
      rw [abs_mul]
      exact mul_le_mul (hC₁.2 x) (by simpa [Real.dist_eq] using hK₂.dist_le_mul x y)
        (abs_nonneg _) hC₁.1
    have h2 : |(φ x - φ y) * ψ y| ≤ (K₁ * dist x y) * C₂ := by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.dist_eq] using hK₁.dist_le_mul x y) (hC₂.2 y)
        (abs_nonneg _) (by positivity)
    rw [hsplit]
    calc |φ x * (ψ x - ψ y) + (φ x - φ y) * ψ y|
      _ ≤ |φ x * (ψ x - ψ y)| + |(φ x - φ y) * ψ y| := abs_add_le _ _
      _ ≤ C₁ * (K₂ * dist x y) + (K₁ * dist x y) * C₂ := add_le_add h1 h2
      _ = ↑(c₁NN * K₂ + c₂NN * K₁) * dist x y := by
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
          change C₁ * (K₂ * dist x y) + (K₁ * dist x y) * C₂ = (C₁ * K₂ + C₂ * K₁) * dist x y
          ring

/-- Pointwise absolute value of a bounded Lipschitz function is bounded and Lipschitz. -/
theorem IsBoundedLip.abs {α : Type*} [PseudoMetricSpace α] {φ : α → ℝ}
    (hφ : IsBoundedLip φ) :
    IsBoundedLip (fun x ↦ |φ x|) := by
  obtain ⟨C, hC⟩ := hφ.1
  obtain ⟨K, hK⟩ := hφ.2
  refine ⟨⟨C, fun x ↦ by simpa [abs_abs] using hC x⟩, ⟨K, ?_⟩⟩
  exact LipschitzWith.of_dist_le_mul fun x y ↦
    (abs_abs_sub_abs_le (φ x) (φ y)).trans (by simpa [Real.dist_eq] using hK.dist_le_mul x y)

/-- Pointwise maximum of two bounded Lipschitz functions is bounded and Lipschitz. -/
theorem IsBoundedLip.sup {α : Type*} [PseudoMetricSpace α] {φ ψ : α → ℝ}
    (hφ : IsBoundedLip φ) (hψ : IsBoundedLip ψ) :
    IsBoundedLip (fun x ↦ Max.max (φ x) (ψ x)) := by
  obtain ⟨C₁, hC₁⟩ := hφ.bdd_nonneg
  obtain ⟨C₂, hC₂⟩ := hψ.bdd_nonneg
  obtain ⟨K₁, hK₁⟩ := hφ.2
  obtain ⟨K₂, hK₂⟩ := hψ.2
  refine ⟨⟨Max.max C₁ C₂, fun x ↦ ?_⟩, ⟨Max.max K₁ K₂, hK₁.max hK₂⟩⟩
  dsimp only
  rcases le_total (φ x) (ψ x) with hle | hle
  · rw [max_eq_right hle]
    exact (hC₂.2 x).trans (le_max_right C₁ C₂)
  · rw [max_eq_left hle]
    exact (hC₁.2 x).trans (le_max_left C₁ C₂)

/-- Pointwise minimum of two bounded Lipschitz functions is bounded and Lipschitz. -/
theorem IsBoundedLip.inf {α : Type*} [PseudoMetricSpace α] {φ ψ : α → ℝ}
    (hφ : IsBoundedLip φ) (hψ : IsBoundedLip ψ) :
    IsBoundedLip (fun x ↦ Min.min (φ x) (ψ x)) := by
  obtain ⟨C₁, hC₁⟩ := hφ.bdd_nonneg
  obtain ⟨C₂, hC₂⟩ := hψ.bdd_nonneg
  obtain ⟨K₁, hK₁⟩ := hφ.2
  obtain ⟨K₂, hK₂⟩ := hψ.2
  refine ⟨⟨Max.max C₁ C₂, fun x ↦ ?_⟩, ⟨Max.max K₁ K₂, hK₁.min hK₂⟩⟩
  dsimp only
  rcases le_total (φ x) (ψ x) with hle | hle
  · rw [min_eq_left hle]
    exact (hC₁.2 x).trans (le_max_left C₁ C₂)
  · rw [min_eq_right hle]
    exact (hC₂.2 x).trans (le_max_right C₁ C₂)

/-- Precomposing a bounded Lipschitz function with a Lipschitz map preserves `IsBoundedLip`. -/
theorem IsBoundedLip.comp {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {φ : α → ℝ} {f : β → α} {K : NNReal} (hf : LipschitzWith K f) (hφ : IsBoundedLip φ) :
    IsBoundedLip (φ ∘ f) := by
  obtain ⟨C, hC⟩ := hφ.1
  obtain ⟨L, hL⟩ := hφ.2
  exact ⟨⟨C, fun x ↦ hC (f x)⟩, ⟨L * K, hL.comp hf⟩⟩

/-- Symmetric ramp-up cutoff `x ↦ max 0 (min 1 (|x| - M))` is bounded and Lipschitz. -/
theorem isBoundedLip_rampUp (M : ℝ) :
    IsBoundedLip (fun x : ℝ ↦ max 0 (min 1 (|x| - M))) := by
  have h1 : IsBoundedLip (fun x : ℝ ↦ min 1 (|x| - M)) := by
    refine ⟨⟨max 1 (|M| + 1), fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩, ⟨1, ?_⟩⟩
    · have hlow : -(|M| + 1) ≤ |x| - M := by
        linarith [abs_nonneg x, le_abs_self M, abs_nonneg M]
      have hmin : -(|M| + 1) ≤ min 1 (|x| - M) := le_min (by linarith [abs_nonneg M]) hlow
      linarith [le_max_right (1 : ℝ) (|M| + 1)]
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total 1 (|a| - M) with ha | ha <;>
        rcases le_total 1 (|b| - M) with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;>
        rw [abs_le] <;>
        constructor <;>
        linarith [(abs_le.mp (abs_abs_sub_abs_le a b)).1,
          (abs_le.mp (abs_abs_sub_abs_le a b)).2]
  simpa using (isBoundedLip_const 0).sup h1

/-- Symmetric ramp-down cutoff `x ↦ max 0 (min 1 (M - |x|))` is bounded and Lipschitz. -/
theorem isBoundedLip_rampDown (M : ℝ) :
    IsBoundedLip (fun x : ℝ ↦ max 0 (min 1 (M - |x|))) := by
  refine ⟨⟨1, fun x ↦ abs_le.mpr ⟨?_, max_le zero_le_one (min_le_left _ _)⟩⟩, ⟨1, ?_⟩⟩
  · linarith [le_max_left (0 : ℝ) (min 1 (M - |x|))]
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have h1 : |min 1 (M - |a|) - min 1 (M - |b|)| ≤ |a - b| := by
      rcases le_total 1 (M - |a|) with ha | ha <;>
        rcases le_total 1 (M - |b|) with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;>
        rw [abs_le] <;>
        constructor <;>
        linarith [(abs_le.mp (abs_abs_sub_abs_le a b)).1,
          (abs_le.mp (abs_abs_sub_abs_le a b)).2]
    rcases le_total 0 (min 1 (M - |a|)) with ha0 | ha0 <;>
      rcases le_total 0 (min 1 (M - |b|)) with hb0 | hb0 <;>
      simp only [max_eq_left, max_eq_right, ha0, hb0] <;>
      rw [abs_le] at h1 ⊢ <;>
      constructor <;>
      linarith

/-- Uniform bounded-Lipschitz inf-convolution approximation of `f : ℝ →ᵇ ℝ` on `[-R, R]`:
for any `R : ℝ` and `ε > 0`, there exists `φ ∈ C_{b,Lip}(ℝ)` bounded by `‖f‖` that agrees with
`f` within `ε` on `[-R, R]`. -/
theorem exists_isBoundedLip_approx_on_Icc (f : ℝ →ᵇ ℝ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, IsBoundedLip φ ∧ (∀ x : ℝ, |φ x| ≤ ‖f‖) ∧
      ∀ x : ℝ, |x| ≤ R → |f x - φ x| ≤ ε := by
  let M : ℝ := ‖f‖
  have hM0 : 0 ≤ M := norm_nonneg f
  have hf_bdd : ∀ x : ℝ, |f x| ≤ M := fun x ↦ by
    simpa [Real.norm_eq_abs, M] using f.norm_coe_le_norm x
  let R' : ℝ := max R 0 + 1
  have huc : UniformContinuousOn (⇑f) (Set.Icc (-R') R') :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  let η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hη_ltδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let L : ℝ≥0 := ⟨(2 * M + 1) / η, by positivity⟩
  have hL_val : (L : ℝ) = (2 * M + 1) / η := rfl
  let φ : ℝ → ℝ := fun x ↦ ⨅ y : ℝ, (f y + (L : ℝ) * |x - y|)
  have hbdd : ∀ x : ℝ, BddBelow (Set.range fun y : ℝ ↦ f y + (L : ℝ) * |x - y|) := fun x ↦ by
    refine ⟨-M, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : -M ≤ f y := (abs_le.mp (hf_bdd y)).1
    have h2 : 0 ≤ (L : ℝ) * |x - y| := by positivity
    linarith
  have hφ_le_f : ∀ x : ℝ, φ x ≤ f x := fun x ↦ by
    have h := ciInf_le (hbdd x) x
    simpa using h
  have hφ_ge : ∀ x : ℝ, -M ≤ φ x := fun x ↦ by
    refine le_ciInf fun y ↦ ?_
    have h1 : -M ≤ f y := (abs_le.mp (hf_bdd y)).1
    have h2 : 0 ≤ (L : ℝ) * |x - y| := by positivity
    linarith
  have hφ_abs : ∀ x : ℝ, |φ x| ≤ M := fun x ↦
    abs_le.mpr ⟨hφ_ge x, (hφ_le_f x).trans (abs_le.mp (hf_bdd x)).2⟩
  have hφ_lip : LipschitzWith L φ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have hstep : ∀ a b : ℝ, φ a - φ b ≤ (L : ℝ) * |a - b| := fun a b ↦ by
      rw [sub_le_iff_le_add']
      have hle : φ a - (L : ℝ) * |a - b| ≤ φ b := by
        refine le_ciInf fun y ↦ ?_
        have h1 : φ a ≤ f y + (L : ℝ) * |a - y| := ciInf_le (hbdd a) y
        have htri : |a - y| ≤ |a - b| + |b - y| := by
          simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - y)
        have h2 : (L : ℝ) * |a - y| ≤ (L : ℝ) * |a - b| + (L : ℝ) * |b - y| := by
          calc (L : ℝ) * |a - y| ≤ (L : ℝ) * (|a - b| + |b - y|) :=
                mul_le_mul_of_nonneg_left htri L.coe_nonneg
            _ = (L : ℝ) * |a - b| + (L : ℝ) * |b - y| := mul_add _ _ _
        linarith
      linarith
    refine ⟨?_, hstep x₁ x₂⟩
    have h := hstep x₂ x₁
    rw [abs_sub_comm] at h
    linarith
  refine ⟨φ, ⟨⟨M, hφ_abs⟩, ⟨L, hφ_lip⟩⟩, hφ_abs, fun x hx ↦ ?_⟩
  have hlow : f x - ε ≤ φ x := by
    refine le_ciInf fun y ↦ ?_
    rcases le_or_gt |x - y| η with hle | hgt
    · have hx_mem : x ∈ Set.Icc (-R') R' := by
        rw [Set.mem_Icc, ← abs_le]
        exact hx.trans (by dsimp only [R']; linarith [le_max_left R 0])
      have hy_mem : y ∈ Set.Icc (-R') R' := by
        rw [Set.mem_Icc, ← abs_le]
        have hy_tri : |y| ≤ |x| + |x - y| := by
          have hsub : |y| - |x| ≤ |y - x| := abs_sub_abs_le_abs_sub y x
          rw [abs_sub_comm] at hsub
          linarith
        dsimp only [R']
        linarith [le_max_left R 0]
      have hdist : dist x y < δ := by
        rw [Real.dist_eq]; exact hle.trans_lt hη_ltδ
      have hfy := hδ x hx_mem y hy_mem hdist
      rw [Real.dist_eq, abs_lt] at hfy
      have hnonneg : 0 ≤ (L : ℝ) * |x - y| := by positivity
      linarith
    · have hLη : (L : ℝ) * η = 2 * M + 1 := by
        rw [hL_val, div_mul_cancel₀ _ hη_pos.ne']
      have hLgt : 2 * M + 1 ≤ (L : ℝ) * |x - y| := by
        rw [← hLη]; exact mul_le_mul_of_nonneg_left hgt.le L.coe_nonneg
      have hfx : f x ≤ M := (abs_le.mp (hf_bdd x)).2
      have hfy : -M ≤ f y := (abs_le.mp (hf_bdd y)).1
      linarith
  rw [abs_le]
  exact ⟨by linarith [hφ_le_f x], by linarith⟩

end BoundedLip

/-! ### 2. Sublinear expectation spaces (`Definition 4.1`) -/

section SublinearSpace

/-- A sublinear expectation space `(Ω, ℋ, 𝔼)` in the sense of Peng (`Definition 4.1`). -/
structure SublinearExpectationSpace (Ω : Type*) where
  /-- The linear space `ℋ` of random variables on `Ω`. -/
  vars : Submodule ℝ (Ω → ℝ)
  /-- `ℋ` contains all real constants. -/
  const_mem : ∀ c : ℝ, (fun _ : Ω ↦ c) ∈ vars
  /-- `ℋ` is closed under pointwise absolute values. -/
  abs_mem : ∀ X ∈ vars, (fun ω ↦ |X ω|) ∈ vars
  /-- `ℋ` is closed under composition with bounded Lipschitz functions on `ℝⁿ`. -/
  comp_lip_mem : ∀ {n : ℕ} (φ : (Fin n → ℝ) → ℝ), IsBoundedLip φ →
    ∀ (X : Fin n → Ω → ℝ), (∀ i, X i ∈ vars) → (fun ω ↦ φ (fun i ↦ X i ω)) ∈ vars
  /-- The sublinear expectation functional `𝔼 : (Ω → ℝ) → ℝ`. -/
  exp : (Ω → ℝ) → ℝ
  /-- Monotonicity: `X ≤ Y` implies `𝔼[X] ≤ 𝔼[Y]`. -/
  mono : ∀ {X Y : Ω → ℝ}, X ∈ vars → Y ∈ vars → X ≤ Y → exp X ≤ exp Y
  /-- Constant preservation: `𝔼[c] = c` for `c ∈ ℝ`. -/
  const_preserving : ∀ c : ℝ, exp (fun _ : Ω ↦ c) = c
  /-- Sub-additivity: `𝔼[X + Y] ≤ 𝔼[X] + 𝔼[Y]`. -/
  subadditive : ∀ {X Y : Ω → ℝ}, X ∈ vars → Y ∈ vars → exp (X + Y) ≤ exp X + exp Y
  /-- Positive homogeneity: `𝔼[λ X] = λ 𝔼[X]` for `λ ≥ 0`. -/
  pos_hom : ∀ {c : ℝ}, 0 ≤ c → ∀ {X : Ω → ℝ}, X ∈ vars → exp (c • X) = c * exp X

namespace SublinearExpectationSpace

variable {Ω : Type*} (S : SublinearExpectationSpace Ω)

/-- Bridge from `SublinearExpectationSpace Ω` to `ProbabilityTheory.IsSublinearExpectation` on the
ordered real vector space `S.vars` with constant unit `1`. -/
theorem isSublinearExpectation :
    ProbabilityTheory.IsSublinearExpectation
      (⟨fun _ : Ω ↦ (1 : ℝ), S.const_mem 1⟩ : S.vars) (fun X : S.vars ↦ S.exp X.1) := by
  refine ProbabilityTheory.isSublinearExpectation_iff.mpr
    ⟨ProbabilityTheory.isNonlinearExpectation_iff.mpr ⟨fun X Y hXY ↦ S.mono X.2 Y.2 hXY,
      fun c ↦ ?_⟩,
     Subadditive.isSublinear_iff.mpr ⟨fun X Y ↦ S.subadditive X.2 Y.2,
      fun c X hc ↦ S.pos_hom hc X.2⟩⟩
  have hc : ((c • (⟨fun _ : Ω ↦ (1 : ℝ), S.const_mem 1⟩ : S.vars) : S.vars) : Ω → ℝ) =
      fun _ ↦ c := by
    ext ω; simp
  rw [hc, S.const_preserving]

/-- `𝔼[0] = 0` on a sublinear expectation space. -/
theorem exp_zero : S.exp 0 = 0 := S.const_preserving 0

/-- Cash-additivity `𝔼[X + c] = 𝔼[X] + c` on a sublinear expectation space. -/
theorem exp_add_const {X : Ω → ℝ} (hX : X ∈ S.vars) (c : ℝ) :
    S.exp (fun ω ↦ X ω + c) = S.exp X + c := by
  have h := S.isSublinearExpectation.map_add_smul ⟨X, hX⟩ c
  have hsum : ((⟨X, hX⟩ + c • (⟨fun _ : Ω ↦ (1 : ℝ), S.const_mem 1⟩ : S.vars) : S.vars) : Ω → ℝ) =
      fun ω ↦ X ω + c := by
    ext ω; simp
  rw [← hsum]
  exact h

/-- Cash-subtraction `𝔼[X - c] = 𝔼[X] - c` on a sublinear expectation space. -/
theorem exp_sub_const {X : Ω → ℝ} (hX : X ∈ S.vars) (c : ℝ) :
    S.exp (fun ω ↦ X ω - c) = S.exp X - c := by
  simpa only [sub_eq_add_neg] using S.exp_add_const hX (-c)

/-- Lower-upper expectation inequality `-𝔼[-X] ≤ 𝔼[X]` for `X ∈ S.vars`. -/
theorem neg_exp_neg_le_exp {X : Ω → ℝ} (hX : X ∈ S.vars) :
    -S.exp (-X) ≤ S.exp X := by
  simpa [ProbabilityTheory.lowerExpectation_apply] using
    S.isSublinearExpectation.lowerExpectation_le ⟨X, hX⟩

/-- Uniform `1`-Lipschitz stability `|𝔼[X] - 𝔼[Y]| ≤ M` whenever `∀ ω, |X ω - Y ω| ≤ M`. -/
theorem abs_exp_sub_exp_le_sup {X Y : Ω → ℝ} (hX : X ∈ S.vars) (hY : Y ∈ S.vars)
    {M : ℝ} (hM : ∀ ω, |X ω - Y ω| ≤ M) :
    |S.exp X - S.exp Y| ≤ M := by
  have hXY : X ≤ fun ω ↦ Y ω + M := fun ω ↦ by linarith [(abs_le.mp (hM ω)).2]
  have hYX : Y ≤ fun ω ↦ X ω + M := fun ω ↦ by linarith [(abs_le.mp (hM ω)).1]
  have h1 : S.exp X ≤ S.exp Y + M :=
    (S.mono hX (S.vars.add_mem hY (S.const_mem M)) hXY).trans_eq (S.exp_add_const hY M)
  have h2 : S.exp Y ≤ S.exp X + M :=
    (S.mono hY (S.vars.add_mem hX (S.const_mem M)) hYX).trans_eq (S.exp_add_const hX M)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pointwise upper bound `X ≤ c` implies `𝔼[X] ≤ c`. -/
theorem exp_le_of_le_const {X : Ω → ℝ} (hX : X ∈ S.vars) {c : ℝ} (hc : ∀ ω, X ω ≤ c) :
    S.exp X ≤ c :=
  (S.mono hX (S.const_mem c) hc).trans_eq (S.const_preserving c)

/-- Pointwise lower bound `c ≤ X` implies `c ≤ 𝔼[X]`. -/
theorem const_le_exp_of_const_le {X : Ω → ℝ} (hX : X ∈ S.vars) {c : ℝ} (hc : ∀ ω, c ≤ X ω) :
    c ≤ S.exp X :=
  (S.const_preserving c).symm.trans_le (S.mono (S.const_mem c) hX hc)

private lemma bddAbove_integral_of_bddAbove_abs {Ω : Type*} [MeasurableSpace Ω]
    {P_set : Set (Measure Ω)} {X : Ω → ℝ}
    (hXint : ∀ P ∈ P_set, Integrable X P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, |X ω| ∂P) '' P_set)) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' P_set) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hint := hXint P hP
  exact (integral_mono hint hint.norm fun ω ↦ le_abs_self (X ω)).trans (hM ⟨P, hP, rfl⟩)

/-- Canonical `L¹_𝒫` sublinear expectation space generated by a nonempty family `P_set` of
probability measures on `[MeasurableSpace Ω]`. -/
noncomputable def ofCredal {Ω : Type*} [MeasurableSpace Ω] (P_set : Set (Measure Ω))
    (hne : P_set.Nonempty) (hprob : ∀ P ∈ P_set, IsProbabilityMeasure P) :
    SublinearExpectationSpace Ω where
  vars :=
    { carrier := {X : Ω → ℝ |
        Measurable X ∧ (∀ P ∈ P_set, Integrable X P) ∧
          BddAbove ((fun P : Measure Ω ↦ ∫ ω, |X ω| ∂P) '' P_set)}
      zero_mem' := ⟨measurable_zero, fun P _ ↦ integrable_zero Ω ℝ P,
        ⟨0, by rintro _ ⟨P, _, rfl⟩; simp⟩⟩
      add_mem' := fun {X Y} hX hY ↦ by
        refine ⟨hX.1.add hY.1, fun P hP ↦ (hX.2.1 P hP).add (hY.2.1 P hP), ?_⟩
        obtain ⟨M₁, hM₁⟩ := hX.2.2
        obtain ⟨M₂, hM₂⟩ := hY.2.2
        refine ⟨M₁ + M₂, ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        have h1 := (hX.2.1 P hP).norm
        have h2 := (hY.2.1 P hP).norm
        calc ∫ ω, |(X + Y) ω| ∂P
          _ ≤ ∫ ω, (|X ω| + |Y ω|) ∂P :=
              integral_mono ((hX.2.1 P hP).add (hY.2.1 P hP)).norm (h1.add h2)
                fun ω ↦ abs_add_le (X ω) (Y ω)
          _ = (∫ ω, |X ω| ∂P) + (∫ ω, |Y ω| ∂P) := integral_add h1 h2
          _ ≤ M₁ + M₂ := add_le_add (hM₁ ⟨P, hP, rfl⟩) (hM₂ ⟨P, hP, rfl⟩)
      smul_mem' := fun c {X} hX ↦ by
        refine ⟨hX.1.const_smul c, fun P hP ↦ (hX.2.1 P hP).smul c, ?_⟩
        obtain ⟨M, hM⟩ := hX.2.2
        refine ⟨|c| * M, ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        dsimp only
        have hsmul : (fun ω ↦ |(c • X) ω|) = fun ω ↦ |c| * |X ω| := by
          ext ω; simp [abs_mul]
        rw [hsmul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hM ⟨P, hP, rfl⟩) (abs_nonneg c) }
  const_mem := fun c ↦ by
    refine ⟨measurable_const, fun P hP ↦ ?_, ⟨|c|, ?_⟩⟩
    · have := hprob P hP; exact integrable_const c
    · rintro _ ⟨P, hP, rfl⟩; have := hprob P hP; simp [probReal_univ]
  abs_mem := fun X hX ↦ by
    refine ⟨hX.1.norm, fun P hP ↦ (hX.2.1 P hP).norm, ?_⟩
    simpa only [abs_abs] using hX.2.2
  comp_lip_mem := fun {n} φ hφ X hX ↦ by
    obtain ⟨C, _, hC⟩ := hφ.bdd_nonneg
    have hmeas : Measurable (fun ω ↦ φ (fun i ↦ X i ω)) :=
      hφ.continuous.measurable.comp (Measurable.of_eval fun i ↦ (hX i).1)
    refine ⟨hmeas, fun P hP ↦ ?_, ⟨C, ?_⟩⟩
    · have := hprob P hP
      exact Integrable.of_bound hmeas.aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC _)
    · rintro _ ⟨P, hP, rfl⟩
      have := hprob P hP
      calc ∫ ω, |φ (fun i ↦ X i ω)| ∂P
        _ ≤ ∫ _ : Ω, C ∂P :=
            integral_mono
              (Integrable.of_bound hmeas.norm.aestronglyMeasurable C
                (Eventually.of_forall fun ω ↦ by simpa [abs_abs] using hC _))
              (integrable_const C) (fun ω ↦ hC _)
        _ = C := by simp [probReal_univ]
  exp := ProbabilityTheory.upperExpectation P_set
  mono := fun {X Y} hX hY hXY ↦
    ProbabilityTheory.upperExpectation_mono hne hXY (fun P hP ↦ hX.2.1 P hP)
      (fun P hP ↦ hY.2.1 P hP) (bddAbove_integral_of_bddAbove_abs hY.2.1 hY.2.2)
  const_preserving := fun c ↦ by
    rw [ProbabilityTheory.upperExpectation_apply]
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩; have := hprob P hP; simp [probReal_univ]
    · obtain ⟨P, hP⟩ := hne; have := hprob P hP
      have hbdd : BddAbove ((fun Q : Measure Ω ↦ ∫ _ : Ω, c ∂Q) '' P_set) :=
        ⟨c, by rintro _ ⟨Q, hQ, rfl⟩; have := hprob Q hQ; simp [probReal_univ]⟩
      calc c = ∫ _ : Ω, c ∂P := by simp [probReal_univ]
        _ ≤ sSup ((fun Q : Measure Ω ↦ ∫ _ : Ω, c ∂Q) '' P_set) := le_csSup hbdd ⟨P, hP, rfl⟩
  subadditive := fun {X Y} hX hY ↦ by
    rw [ProbabilityTheory.upperExpectation_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hintX := hX.2.1 P hP
    have hintY := hY.2.1 P hP
    have hbddX := bddAbove_integral_of_bddAbove_abs hX.2.1 hX.2.2
    have hbddY := bddAbove_integral_of_bddAbove_abs hY.2.1 hY.2.2
    calc ∫ ω, (X + Y) ω ∂P
      _ = (∫ ω, X ω ∂P) + (∫ ω, Y ω ∂P) := integral_add hintX hintY
      _ ≤ ProbabilityTheory.upperExpectation P_set X +
            ProbabilityTheory.upperExpectation P_set Y :=
          add_le_add (ProbabilityTheory.le_upperExpectation_of_mem hbddX hP)
            (ProbabilityTheory.le_upperExpectation_of_mem hbddY hP)
  pos_hom := fun {c} hc {X} hX ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_smul, zero_mul, ProbabilityTheory.upperExpectation_apply]
      apply le_antisymm
      · refine csSup_le (hne.image _) ?_; rintro _ ⟨P, _, rfl⟩; simp
      · obtain ⟨P, hP⟩ := hne
        exact le_csSup ⟨0, by rintro _ ⟨Q, _, rfl⟩; simp⟩ ⟨P, hP, by simp⟩
    · have hbddX := bddAbove_integral_of_bddAbove_abs hX.2.1 hX.2.2
      apply le_antisymm
      · rw [ProbabilityTheory.upperExpectation_apply]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        dsimp only
        have hsmul : ∫ ω, (c • X) ω ∂P = c * ∫ ω, X ω ∂P := integral_const_mul c X
        rw [hsmul]
        exact mul_le_mul_of_nonneg_left
          (ProbabilityTheory.le_upperExpectation_of_mem hbddX hP) hc
      · rw [← le_div_iff₀' hc_pos, ProbabilityTheory.upperExpectation_apply]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        dsimp only
        rw [le_div_iff₀' hc_pos]
        have hsmul : c * ∫ ω, X ω ∂P = ∫ ω, (c • X) ω ∂P := (integral_const_mul c X).symm
        rw [hsmul]
        have hbddcX : BddAbove ((fun Q : Measure Ω ↦ ∫ ω, (c • X) ω ∂Q) '' P_set) := by
          obtain ⟨M, hM⟩ := hbddX
          refine ⟨c * M, ?_⟩
          rintro _ ⟨Q, hQ, rfl⟩
          change ∫ ω, c * X ω ∂Q ≤ c * M
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hM ⟨Q, hQ, rfl⟩) hc
        exact ProbabilityTheory.le_upperExpectation_of_mem hbddcX hP

end SublinearExpectationSpace

end SublinearSpace

/-! ### 3. Sublinear distributions, identical distribution, and sequential independence -/

section DistAndIndependence

variable {Ω : Type*}

/-- Sublinear distribution functional `𝔽_X[φ] := 𝔼[φ(X₀, ..., Xₙ₋₁)]` on `ℝⁿ`. -/
def sublinearDistSpace (S : SublinearExpectationSpace Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ) : ℝ :=
  S.exp (fun ω ↦ φ (fun i ↦ X i ω))

/-- Definitional unfolding of `sublinearDistSpace S X`. -/
theorem sublinearDistSpace_def (S : SublinearExpectationSpace Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) :
    sublinearDistSpace S X = fun φ ↦ S.exp (fun ω ↦ φ (fun i ↦ X i ω)) := by
  rfl

/-- Pointwise evaluation `sublinearDistSpace S X φ = S.exp (fun ω ↦ φ (fun i ↦ X i ω))`. -/
@[simp, grind =] theorem sublinearDistSpace_apply (S : SublinearExpectationSpace Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ) :
    sublinearDistSpace S X φ = S.exp (fun ω ↦ φ (fun i ↦ X i ω)) := by
  rfl

/-- The triple `(ℝⁿ, C_{b,Lip}(ℝⁿ), 𝔽_X)` forms a sublinear expectation space when
`X i ∈ S.vars`. -/
def SublinearExpectationSpace.ofDist (S : SublinearExpectationSpace Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (hX : ∀ i, X i ∈ S.vars) :
    SublinearExpectationSpace (Fin n → ℝ) where
  vars :=
    { carrier := {φ : (Fin n → ℝ) → ℝ | IsBoundedLip φ}
      zero_mem' := isBoundedLip_const 0
      add_mem' := fun hφ hψ ↦ hφ.add hψ
      smul_mem' := fun c _ hφ ↦ hφ.smul c }
  const_mem := isBoundedLip_const
  abs_mem := fun _ hφ ↦ hφ.abs
  comp_lip_mem := fun {m} ψ hψ Φ hΦ ↦ by
    obtain ⟨C, hC⟩ := hψ.1
    obtain ⟨L, hL⟩ := hψ.2
    choose K hK using fun j : Fin m ↦ (hΦ j).2
    let supK : NNReal := Finset.univ.sup K
    refine ⟨⟨C, fun x ↦ hC _⟩, ⟨L * supK, ?_⟩⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hcoord : dist (fun j ↦ Φ j x) (fun j ↦ Φ j y) ≤ (supK : ℝ) * dist x y := by
      rw [dist_pi_le_iff (by positivity)]
      intro j
      calc dist (Φ j x) (Φ j y)
        _ ≤ (K j : ℝ) * dist x y := (hK j).dist_le_mul x y
        _ ≤ (supK : ℝ) * dist x y := by
            gcongr
            exact_mod_cast Finset.le_sup (Finset.mem_univ j)
    calc dist (ψ (fun j ↦ Φ j x)) (ψ (fun j ↦ Φ j y))
      _ ≤ (L : ℝ) * dist (fun j ↦ Φ j x) (fun j ↦ Φ j y) := hL.dist_le_mul _ _
      _ ≤ (L : ℝ) * ((supK : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left hcoord L.coe_nonneg
      _ = ↑(L * supK) * dist x y := by push_cast; ring
  exp := sublinearDistSpace S X
  mono := fun {φ ψ} hφ hψ hle ↦
    S.mono (S.comp_lip_mem φ hφ X hX) (S.comp_lip_mem ψ hψ X hX) fun ω ↦ hle _
  const_preserving := fun c ↦ S.const_preserving c
  subadditive := fun {φ ψ} hφ hψ ↦
    S.subadditive (S.comp_lip_mem φ hφ X hX) (S.comp_lip_mem ψ hψ X hX)
  pos_hom := fun {c} hc {φ} hφ ↦ S.pos_hom hc (S.comp_lip_mem φ hφ X hX)

/-- Two random variables `X` and `Y` on `(Ω, ℋ, 𝔼)` are identically distributed (`Definition 4.2`)
if `𝔼[φ(X)] = 𝔼[φ(Y)]` for all `φ ∈ C_{b,Lip}(ℝ)`. -/
def IsIdenticallyDistributed (S : SublinearExpectationSpace Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsBoundedLip φ → S.exp (φ ∘ X) = S.exp (φ ∘ Y)

/-- Definitional unfolding of `IsIdenticallyDistributed S X Y`. -/
theorem isIdenticallyDistributed_def (S : SublinearExpectationSpace Ω) (X Y : Ω → ℝ) :
    IsIdenticallyDistributed S X Y =
      (∀ φ : ℝ → ℝ, IsBoundedLip φ → S.exp (φ ∘ X) = S.exp (φ ∘ Y)) := by
  rfl

/-- Characterization of `IsIdenticallyDistributed S X Y`. -/
@[simp, grind =] theorem isIdenticallyDistributed_iff {S : SublinearExpectationSpace Ω}
    {X Y : Ω → ℝ} :
    IsIdenticallyDistributed S X Y ↔
      ∀ φ : ℝ → ℝ, IsBoundedLip φ → S.exp (φ ∘ X) = S.exp (φ ∘ Y) := by
  rfl

/-- `IsIdenticallyDistributed S` is reflexive. -/
theorem IsIdenticallyDistributed.refl (S : SublinearExpectationSpace Ω) (X : Ω → ℝ) :
    IsIdenticallyDistributed S X X := fun _ _ ↦ rfl

/-- `IsIdenticallyDistributed S` is symmetric. -/
theorem IsIdenticallyDistributed.symm {S : SublinearExpectationSpace Ω} {X Y : Ω → ℝ}
    (h : IsIdenticallyDistributed S X Y) : IsIdenticallyDistributed S Y X :=
  fun φ hφ ↦ (h φ hφ).symm

/-- `IsIdenticallyDistributed S` is transitive. -/
theorem IsIdenticallyDistributed.trans {S : SublinearExpectationSpace Ω} {X Y Z : Ω → ℝ}
    (hXY : IsIdenticallyDistributed S X Y) (hYZ : IsIdenticallyDistributed S Y Z) :
    IsIdenticallyDistributed S X Z :=
  fun φ hφ ↦ (hXY φ hφ).trans (hYZ φ hφ)

/-- `X n` is independent of `(X 0, ..., X (n - 1))` under `S` (`Definition 4.3`). -/
def IsIndepNext (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Prop :=
  ∀ φ : (Fin (n + 1) → ℝ) → ℝ, IsBoundedLip φ →
    S.exp (fun ω ↦ φ (fun i : Fin (n + 1) ↦ X i.1 ω)) =
      S.exp (fun ω ↦ S.exp (fun ω' ↦ φ (Fin.snoc (fun i : Fin n ↦ X i.1 ω) (X n ω'))))

/-- Definitional unfolding of `IsIndepNext S X n`. -/
theorem isIndepNext_def (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    IsIndepNext S X n =
      (∀ φ : (Fin (n + 1) → ℝ) → ℝ, IsBoundedLip φ →
        S.exp (fun ω ↦ φ (fun i : Fin (n + 1) ↦ X i.1 ω)) =
          S.exp (fun ω ↦ S.exp (fun ω' ↦ φ (Fin.snoc (fun i : Fin n ↦ X i.1 ω) (X n ω'))))) := by
  rfl

/-- Characterization of `IsIndepNext S X n`. -/
@[simp, grind =] theorem isIndepNext_iff {S : SublinearExpectationSpace Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} :
    IsIndepNext S X n ↔
      ∀ φ : (Fin (n + 1) → ℝ) → ℝ, IsBoundedLip φ →
        S.exp (fun ω ↦ φ (fun i : Fin (n + 1) ↦ X i.1 ω)) =
          S.exp (fun ω ↦ S.exp (fun ω' ↦ φ (Fin.snoc (fun i : Fin n ↦ X i.1 ω) (X n ω')))) := by
  rfl

/-- A sequence `(Xₙ)_{n ∈ ℕ}` is independent under `S` if `X (n + 1)` is independent of
`(X 0, ..., X n)` for every `n : ℕ` (`Definition 4.3`). -/
def IsIndepSeq (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ n : ℕ, IsIndepNext S X (n + 1)

/-- Definitional unfolding of `IsIndepSeq S X`. -/
theorem isIndepSeq_def (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) :
    IsIndepSeq S X = (∀ n : ℕ, IsIndepNext S X (n + 1)) := by
  rfl

/-- Characterization of `IsIndepSeq S X`. -/
@[simp, grind =] theorem isIndepSeq_iff {S : SublinearExpectationSpace Ω} {X : ℕ → Ω → ℝ} :
    IsIndepSeq S X ↔ ∀ n : ℕ, IsIndepNext S X (n + 1) := by
  rfl

/-- A sequence `(Xₙ)_{n ∈ ℕ}` is i.i.d. under `S` if it is independent and every `X n` has the
same sublinear distribution as `X 0`. -/
def IsIIDSeq (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) : Prop :=
  IsIndepSeq S X ∧ ∀ n : ℕ, IsIdenticallyDistributed S (X n) (X 0)

/-- Definitional unfolding of `IsIIDSeq S X`. -/
theorem isIIDSeq_def (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) :
    IsIIDSeq S X = (IsIndepSeq S X ∧ ∀ n : ℕ, IsIdenticallyDistributed S (X n) (X 0)) := by
  rfl

/-- Characterization of `IsIIDSeq S X`. -/
@[simp, grind =] theorem isIIDSeq_iff {S : SublinearExpectationSpace Ω} {X : ℕ → Ω → ℝ} :
    IsIIDSeq S X ↔ IsIndepSeq S X ∧ ∀ n : ℕ, IsIdenticallyDistributed S (X n) (X 0) := by
  rfl

private lemma dist_snoc_left_le {n : ℕ} (x y : Fin n → ℝ) (z : ℝ) :
    dist (Fin.snoc x z : Fin (n + 1) → ℝ) (Fin.snoc y z : Fin (n + 1) → ℝ) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp only [Fin.snoc_castSucc]
    exact dist_le_pi_dist x y j

private lemma dist_snoc_right_le {n : ℕ} (x : Fin n → ℝ) (z₁ z₂ : ℝ) :
    dist (Fin.snoc x z₁ : Fin (n + 1) → ℝ) (Fin.snoc x z₂ : Fin (n + 1) → ℝ) ≤ dist z₁ z₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Conditional expectation slice regularity: if `φ ∈ C_{b,Lip}(ℝⁿ⁺¹)` and `Y ∈ S.vars`, then
`x ↦ 𝔼[φ(x, Y)]` belongs to `C_{b,Lip}(ℝⁿ)`. -/
theorem IsBoundedLip.exp_snoc (S : SublinearExpectationSpace Ω) {n : ℕ}
    {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : IsBoundedLip φ) {Y : Ω → ℝ} (hY : Y ∈ S.vars) :
    IsBoundedLip (fun x : Fin n → ℝ ↦ S.exp (fun ω' ↦ φ (Fin.snoc x (Y ω')))) := by
  obtain ⟨C, _, hC⟩ := hφ.bdd_nonneg
  obtain ⟨K, hK⟩ := hφ.2
  have hslice_mem : ∀ x : Fin n → ℝ, (fun ω' ↦ φ (Fin.snoc x (Y ω'))) ∈ S.vars := fun x ↦ by
    have h1 : IsBoundedLip (fun v : Fin 1 → ℝ ↦ φ (Fin.snoc x (v 0))) := by
      refine ⟨⟨C, fun v ↦ hC _⟩, ⟨K, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩⟩
      calc dist (φ (Fin.snoc x (u 0))) (φ (Fin.snoc x (v 0)))
        _ ≤ (K : ℝ) * dist (Fin.snoc x (u 0) : Fin (n + 1) → ℝ)
              (Fin.snoc x (v 0) : Fin (n + 1) → ℝ) := hK.dist_le_mul _ _
        _ ≤ (K : ℝ) * dist (u 0) (v 0) :=
            mul_le_mul_of_nonneg_left (dist_snoc_right_le x (u 0) (v 0)) K.coe_nonneg
        _ ≤ (K : ℝ) * dist u v :=
            mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 0) K.coe_nonneg
    exact S.comp_lip_mem (fun v : Fin 1 → ℝ ↦ φ (Fin.snoc x (v 0))) h1
      (fun _ ↦ Y) (fun _ ↦ hY)
  refine ⟨⟨C, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩, ⟨K, ?_⟩⟩
  · exact S.const_le_exp_of_const_le (hslice_mem x) fun ω' ↦ (abs_le.mp (hC _)).1
  · exact S.exp_le_of_le_const (hslice_mem x) fun ω' ↦ (abs_le.mp (hC _)).2
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    refine S.abs_exp_sub_exp_le_sup (hslice_mem x) (hslice_mem y) fun ω' ↦ ?_
    calc |φ (Fin.snoc x (Y ω')) - φ (Fin.snoc y (Y ω'))|
      _ = dist (φ (Fin.snoc x (Y ω'))) (φ (Fin.snoc y (Y ω'))) := (Real.dist_eq _ _).symm
      _ ≤ (K : ℝ) * dist (Fin.snoc x (Y ω') : Fin (n + 1) → ℝ)
            (Fin.snoc y (Y ω') : Fin (n + 1) → ℝ) := hK.dist_le_mul _ _
      _ ≤ (K : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_left (dist_snoc_left_le x y (Y ω')) K.coe_nonneg

end DistAndIndependence

end Papers.arxiv_2106_00902

end
