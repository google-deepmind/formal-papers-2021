module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Euclidean, Block-Space, and Measure-Theoretic Probability Tools

Shared inner-product inequalities, block-coordinate identities on `PiLp 2`,
measure-theoretic Fubini/independence expectation lemmas, variance decompositions, and
prefix independence for mutually independent sequences supporting the asynchronous
optimization convergence analyses.

## Main declarations

* `Papers.arxiv_2109_04522.inner_le_young`, `Papers.arxiv_2109_04522.norm_add_sq_le_young`,
  `Papers.arxiv_2109_04522.neg_norm_sq_le_young`,
  `Papers.arxiv_2109_04522.norm_sum_sq_le_card_mul_sum_norm_sq`,
  `Papers.arxiv_2109_04522.two_mul_inner_sub_eq`: Young, Jensen, and polarization inequalities.
* `Papers.arxiv_2109_04522.sum_piLp_single_eq`,
  `Papers.arxiv_2109_04522.inner_piLp_single_right`,
  `Papers.arxiv_2109_04522.norm_piLp_single_sq`: block-coordinate identities on `PiLp 2`.
* `Papers.arxiv_2109_04522.integral_comp_prod_of_indepFun`,
  `Papers.arxiv_2109_04522.integral_inner_of_indepFun`,
  `Papers.arxiv_2109_04522.integral_norm_sub_mean_sq_eq`,
  `Papers.arxiv_2109_04522.integral_norm_sq_eq_var_add_mean_sq_of_indepFun`,
  `Papers.arxiv_2109_04522.integral_le_const_of_indepFun`:
  expectation and variance decomposition identities on probability spaces.
* `Papers.arxiv_2109_04522.indepFun_past_self`,
  `Papers.arxiv_2109_04522.indepFun_comp_past_self`:
  independence of the past prefix `(ξ 0, ..., ξ (k - 1))` from `ξ k`.

## Source correspondence

From `PIAG1.tex` (`arXiv:2109.04522v2`):

* ``–``:
  `Papers.arxiv_2109_04522.inner_le_young`,
  `Papers.arxiv_2109_04522.norm_add_sq_le_young`,
  `Papers.arxiv_2109_04522.neg_norm_sq_le_young`.
* ``:
  `Papers.arxiv_2109_04522.integral_norm_sub_mean_sq_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section InnerProductInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Young's inequality for the real inner product: for `η > 0`,
`⟪a, b⟫_ℝ ≤ η * ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / (2 * η)`. -/
theorem inner_le_young (a b : E) {η : ℝ} (hη : 0 < η) :
    ⟪a, b⟫_ℝ ≤ η * ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / (2 * η) := by
  have hcs : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (η * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  have hquad : 2 * η * (‖a‖ * ‖b‖) ≤ η ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith
  have hbound : ‖a‖ * ‖b‖ ≤ η * ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / (2 * η) := by
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  exact hcs.trans hbound

/-- Weighted squared-norm sum inequality: for `η > 0`,
`‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖b‖ ^ 2`. -/
theorem norm_add_sq_le_young (a b : E) {η : ℝ} (hη : 0 < η) :
    ‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hy := inner_le_young a b hη
  have hmul : 2 * ⟪a, b⟫_ℝ ≤ η * ‖a‖ ^ 2 + 1 / η * ‖b‖ ^ 2 := by
    have h2 : 2 * (η * ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / (2 * η)) = η * ‖a‖ ^ 2 + 1 / η * ‖b‖ ^ 2 := by
      field_simp
    linarith
  linarith

/-- Negated squared-norm comparison: for `η > 0`,
`-‖a‖ ^ 2 ≤ -‖b‖ ^ 2 / (1 + η) + ‖a - b‖ ^ 2 / η`. -/
theorem neg_norm_sq_le_young (a b : E) {η : ℝ} (hη : 0 < η) :
    -‖a‖ ^ 2 ≤ -‖b‖ ^ 2 / (1 + η) + ‖a - b‖ ^ 2 / η := by
  have hadd : ‖b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖b - a‖ ^ 2 := by
    have hba : a + (b - a) = b := by abel
    simpa only [hba] using norm_add_sq_le_young a (b - a) hη
  rw [norm_sub_rev] at hadd
  have hpos : 0 < 1 + η := by linarith
  have hdiv : ‖b‖ ^ 2 / (1 + η) ≤ ‖a‖ ^ 2 + ‖a - b‖ ^ 2 / η := by
    rw [div_le_iff₀ hpos]
    have hcoeff : (‖a‖ ^ 2 + ‖a - b‖ ^ 2 / η) * (1 + η) =
        (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖a - b‖ ^ 2 := by
      field_simp
      ring
    linarith
  have hneg : -‖b‖ ^ 2 / (1 + η) = -(‖b‖ ^ 2 / (1 + η)) := neg_div _ _
  linarith

/-- Three-point inner-product identity:
`2 * ⟪a - b, b - c⟫_ℝ = ‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖b - c‖ ^ 2`. -/
theorem two_mul_inner_sub_eq (a b c : E) :
    2 * ⟪a - b, b - c⟫_ℝ = ‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖b - c‖ ^ 2 := by
  have h : a - c = (a - b) + (b - c) := by abel
  rw [h, norm_add_sq_real]
  ring

end InnerProductInequalities

section SeminormInequalities

/-- Finite-sum Cauchy–Schwarz / Jensen bound for squared norms in any seminormed additive group. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι F : Type*} [SeminormedAddCommGroup F]
    (s : Finset ι) (v : ι → F) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have h2 : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans sq_sum_le_card_mul_sum_sq

end SeminormInequalities

section BlockDecomposition

/-- Reconstructing an element of `PiLp 2 B` as the sum of its single-block embeddings. -/
theorem sum_piLp_single_eq {m : ℕ} {B : Fin m → Type*}
    [∀ i, SeminormedAddCommGroup (B i)] (x : PiLp 2 B) :
    ∑ i : Fin m, PiLp.single 2 i (x i) = x := by
  ext j
  simp

/-- Inner product of `x : PiLp 2 B` with a single-block vector `PiLp.single 2 i v`. -/
theorem inner_piLp_single_right {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
    (x : PiLp 2 B) (i : Fin m) (v : B i) :
    ⟪x, PiLp.single 2 i v⟫_ℝ = ⟪x i, v⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Squared norm of a single-block vector `PiLp.single 2 i v` in `PiLp 2 B`. -/
theorem norm_piLp_single_sq {m : ℕ} {B : Fin m → Type*}
    [∀ i, SeminormedAddCommGroup (B i)] (i : Fin m) (v : B i) :
    ‖PiLp.single 2 i v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end BlockDecomposition

section ExpectationAndIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Disintegration of the expectation of a function of two independent random variables via
Fubini's theorem on the product of their pushforward distributions. -/
theorem integral_comp_prod_of_indepFun [IsProbabilityMeasure μ]
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {h : α × β → F} (hh : Integrable h ((μ.map X).prod (μ.map Y))) :
    ∫ ω, h (X ω, Y ω) ∂μ = ∫ a, (∫ b, h (a, b) ∂(μ.map Y)) ∂(μ.map X) := by
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY
  have hmeas : AEStronglyMeasurable h (μ.map (fun ω ↦ (X ω, Y ω))) := by
    rw [hmap]
    exact hh.aestronglyMeasurable
  rw [← integral_map (hX.prodMk hY) hmeas, hmap, integral_prod _ hh]

/-- Taking the conditional expectation over an independent random variable `Y` inside the second
slot of a real inner product with a function of `X`. -/
theorem integral_inner_of_indepFun [IsProbabilityMeasure μ]
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {f : α → E} {G : α → β → E} {g : α → E}
    (hint : Integrable (fun p : α × β ↦ ⟪f p.1, G p.1 p.2⟫_ℝ) ((μ.map X).prod (μ.map Y)))
    (hG : ∀ a, Integrable (fun b ↦ G a b) (μ.map Y))
    (hmean : ∀ a, ∫ b, G a b ∂(μ.map Y) = g a) :
    ∫ ω, ⟪f (X ω), G (X ω) (Y ω)⟫_ℝ ∂μ = ∫ ω, ⟪f (X ω), g (X ω)⟫_ℝ ∂μ := by
  rw [integral_comp_prod_of_indepFun hXY hX hY hint]
  have hinner : (fun a ↦ ∫ b, ⟪f a, G a b⟫_ℝ ∂(μ.map Y)) = fun a ↦ ⟪f a, g a⟫_ℝ := by
    ext a
    calc ∫ b, ⟪f a, G a b⟫_ℝ ∂(μ.map Y)
      _ = ∫ b, innerSL ℝ (f a) (G a b) ∂(μ.map Y) := rfl
      _ = innerSL ℝ (f a) (∫ b, G a b ∂(μ.map Y)) :=
            (innerSL ℝ (f a)).integral_comp_comm (hG a)
      _ = ⟪f a, g a⟫_ℝ := by rw [hmean a]; rfl
  have hfg : AEStronglyMeasurable (fun a ↦ ⟪f a, g a⟫_ℝ) (μ.map X) := by
    rw [← hinner]
    exact hint.integral_prod_left.aestronglyMeasurable
  rw [hinner]
  exact integral_map hX hfg

/-- Variance decomposition for a square-integrable Hilbert-space random vector:
`𝔼[‖Z - 𝔼[Z]‖ ^ 2] = 𝔼[‖Z‖ ^ 2] - ‖𝔼[Z]‖ ^ 2`. -/
theorem integral_norm_sub_mean_sq_eq [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Z : Ω → E) (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ) :
    ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ = ∫ ω, ‖Z ω‖ ^ 2 ∂μ - ‖∫ ω, Z ω ∂μ‖ ^ 2 := by
  set m := ∫ ω, Z ω ∂μ
  have hinner : Integrable (fun ω ↦ ⟪Z ω, m⟫_ℝ) μ := by
    have hcomp := (innerSL ℝ m).integrable_comp hZ
    simpa [real_inner_comm] using hcomp
  have hexp : ∀ ω, ‖Z ω - m‖ ^ 2 = ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫_ℝ + ‖m‖ ^ 2 := fun ω ↦
    norm_sub_sq_real (Z ω) m
  have hsub : Integrable (fun ω ↦ ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫_ℝ) μ :=
    hZ2.sub (hinner.const_mul 2)
  have hcomm : ∫ ω, ⟪Z ω, m⟫_ℝ ∂μ = ⟪m, m⟫_ℝ := by
    calc ∫ ω, ⟪Z ω, m⟫_ℝ ∂μ
      _ = ∫ ω, innerSL ℝ m (Z ω) ∂μ := by simp [real_inner_comm]
      _ = innerSL ℝ m (∫ ω, Z ω ∂μ) := (innerSL ℝ m).integral_comp_comm hZ
      _ = ⟪m, m⟫_ℝ := rfl
  simp_rw [hexp]
  rw [integral_add hsub (integrable_const _), integral_sub hZ2 (hinner.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul, hcomm,
      real_inner_self_eq_norm_sq]
  ring

/-- Law of total second moment for `G (X ω) (Y ω)` when `X` and `Y` are independent and `g a`
is the expectation of `G a ·` under `μ.map Y`. -/
theorem integral_norm_sq_eq_var_add_mean_sq_of_indepFun [IsProbabilityMeasure μ]
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {G : α → β → E} {g : α → E}
    (hG : ∀ a, Integrable (fun b ↦ G a b) (μ.map Y))
    (hmean : ∀ a, ∫ b, G a b ∂(μ.map Y) = g a)
    (hG2 : Integrable (fun p : α × β ↦ ‖G p.1 p.2‖ ^ 2) ((μ.map X).prod (μ.map Y)))
    (hvar : Integrable (fun p : α × β ↦ ‖G p.1 p.2 - g p.1‖ ^ 2) ((μ.map X).prod (μ.map Y))) :
    ∫ ω, ‖G (X ω) (Y ω)‖ ^ 2 ∂μ =
      ∫ ω, ‖G (X ω) (Y ω) - g (X ω)‖ ^ 2 ∂μ + ∫ ω, ‖g (X ω)‖ ^ 2 ∂μ := by
  have hae : ∀ᵐ a ∂(μ.map X),
      ∫ b, ‖G a b - g a‖ ^ 2 ∂(μ.map Y) = ∫ b, ‖G a b‖ ^ 2 ∂(μ.map Y) - ‖g a‖ ^ 2 := by
    filter_upwards [hG2.prod_right_ae] with a ha
    rw [← hmean a]
    exact integral_norm_sub_mean_sq_eq (G a) (hG a) ha
  have hg2_ae : (fun a ↦ ‖g a‖ ^ 2) =ᵐ[μ.map X]
      fun a ↦ (∫ b, ‖G a b‖ ^ 2 ∂(μ.map Y)) - ∫ b, ‖G a b - g a‖ ^ 2 ∂(μ.map Y) := by
    filter_upwards [hae] with a ha
    linarith
  have hg2_int : Integrable (fun a ↦ ‖g a‖ ^ 2) (μ.map X) :=
    (hG2.integral_prod_left.sub hvar.integral_prod_left).congr hg2_ae.symm
  rw [integral_comp_prod_of_indepFun hXY hX hY hG2,
      integral_comp_prod_of_indepFun hXY hX hY hvar,
      ← integral_map hX hg2_int.aestronglyMeasurable,
      ← integral_add hvar.integral_prod_left hg2_int]
  refine integral_congr_ae ?_
  filter_upwards [hae] with a ha
  linarith

/-- Uniform conditional upper bound implies the same unconditional upper bound when `X` and `Y`
are independent. -/
theorem integral_le_const_of_indepFun [IsProbabilityMeasure μ]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {h : α × β → ℝ} (hh : Integrable h ((μ.map X).prod (μ.map Y)))
    {C : ℝ} (hC : ∀ a, ∫ b, h (a, b) ∂(μ.map Y) ≤ C) :
    ∫ ω, h (X ω, Y ω) ∂μ ≤ C := by
  rw [integral_comp_prod_of_indepFun hXY hX hY hh]
  calc ∫ a, (∫ b, h (a, b) ∂(μ.map Y)) ∂(μ.map X)
    _ ≤ ∫ _a, C ∂(μ.map X) := integral_mono hh.integral_prod_left (integrable_const C) hC
    _ = C := by rw [integral_const, probReal_univ, one_smul]

/-- In a sequence `ξ` of mutually independent measurable random variables, the prefix tuple
`fun ω (j : Fin k) ↦ ξ j.1 ω` is independent of `ξ k`. -/
theorem indepFun_past_self {Ξ : Type*} [MeasurableSpace Ξ] {ξ : ℕ → Ω → Ξ}
    (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (k : ℕ) :
    IndepFun (fun ω (j : Fin k) ↦ ξ j.1 ω) (ξ k) μ := by
  have hdisj : Disjoint (Finset.range k) {k} := by
    simp [Finset.disjoint_singleton_right]
  have hfin := hind.indepFun_finset (Finset.range k) {k} hdisj hmeas
  let φ : ((j : Finset.range k) → Ξ) → (Fin k → Ξ) :=
    fun f j ↦ f ⟨j.1, Finset.mem_range.mpr j.2⟩
  let ψ : ((j : ({k} : Finset ℕ)) → Ξ) → Ξ :=
    fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_apply _
  exact hfin.comp hφ hψ

/-- Any measurable function of the past prefix `(ξ 0, ..., ξ (k - 1))` of a mutually independent
sequence `ξ` is independent of `ξ k`. -/
theorem indepFun_comp_past_self {Ξ α : Type*} [MeasurableSpace Ξ] [MeasurableSpace α]
    {ξ : ℕ → Ω → Ξ} (hind : iIndepFun ξ μ) (hmeas : ∀ j, Measurable (ξ j)) (k : ℕ)
    {φ : (Fin k → Ξ) → α} (hφ : Measurable φ) :
    IndepFun (fun ω ↦ φ (fun j : Fin k ↦ ξ j.1 ω)) (ξ k) μ :=
  (indepFun_past_self hind hmeas k).comp hφ measurable_id

end ExpectationAndIndependence

end Papers.arxiv_2109_04522
