module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02155.DrawDistributions

import Mathlib.Tactic.FinCases

/-!
# Negative Draw Distributions and Single-Tube Reductions

Multivariate negative multinomial, negative hypergeometric, and negative Pólya probability
weights, concrete benchmarks, and one-tube reductions to shifted negative binomial and bivariate
draw distributions for Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`), covering Section 7
intro and Section 7.1.

## Main declarations

- **Negative draw configurations (`negDraws`)**:
  - `negDraws`: finset of draws `φ : X →₀ ℕ` of degree `k - 1` satisfying
    `τ - Finsupp.single x 1 ≤ φ ∧ φ x = τ x - 1`, with `negDraws_def` and `mem_negDraws_iff`.
- **Negative distributions (pointwise weights)**:
  - `negMultinomial`: multivariate negative multinomial weight for colour distribution `ω : PMF X`
    and tube target `τ : X →₀ ℕ`, with `negMultinomial_def`, `negMultinomial_zero`,
    `negMultinomial_succ`, and `negMultinomial_eq_zero_of_lt_degree`.
  - `negHypergeometric`: multivariate negative hypergeometric weight for `τ ≤ υ`, with
    `negHypergeometric_def`, `negHypergeometric_zero`, `negHypergeometric_eq_zero_of_lt_degree`,
    and `negHypergeometric_eq_zero_of_degree_lt`.
  - `negPolya`: multivariate negative Pólya weight for `υ ≠ 0`, with `negPolya_def`,
    `negPolya_zero`, `negPolya_succ`, and `negPolya_eq_zero_of_lt_degree`.
- **Concrete benchmarks**:
  - `committee_selection_example`: committee selection (`υ = 5|0⟩ + 4|1⟩`, `τ = 2|0⟩ + 2|1⟩`),
    yielding `10/21, 20/63, 10/63, 1/21` at `4, 5, 6, 7`, `0` elsewhere, and total `1`.
  - `negative_dst_example_five`: three-colour negative multinomial benchmark (`τ = 2|0⟩ + 4|1⟩ +
    3|2⟩`, `ω = 1/6|0⟩ + 1/2|1⟩ + 1/3|2⟩`), yielding `35/432, 875/7776, 3605/31104, 1243/11664`
    at `9, 10, 11, 12`.
- **Single-tube reductions**:
  - `singleTube_negMultinomial`: identifies `negMultinomial ω (m|y⟩) (m + k)` with
    `(m / (m + k)) * multinomialPMF (m + k) (binaryPMF (ω y) _) (m|0⟩ + k|1⟩)` and
    `negBinomialPMF m (ω y) _ _ (m + k)`.
  - `singleTube_negHypergeometric` and `singleTube_negHypergeometric_of_degree_lt`: identifies
    `negHypergeometric υ (m|y⟩) _ (m + k)` with the bivariate hypergeometric reduction for
    `m + k ≤ υ.degree`, and proves vanishing for `υ.degree < m + k`.
  - `singleTube_negPolya`: identifies `negPolya υ (m|y⟩) _ (m + k)` with the bivariate Pólya
    reduction for `υ ≠ 0` and `0 < υ y`.

## Source correspondence

- **Section 7**:
  - Committee selection example (lines 2859--2926): `committee_selection_example`.
  - Definition `\label{NegativeDstDef}`:
    `negDraws`, `negMultinomial`, `negHypergeometric`, `negPolya`.
  - Example `\label{NegativeDstEx}` & Display `\label{NegativeMulnomFracEx}`:
    `negative_dst_example_five`.
- **Section 7.1**:
  - Theorem `\label{SingleTubeThm}`:
    `singleTube_negMultinomial` (generalizing `0 < ω y < 1` to `0 < ω y`),
    `singleTube_negHypergeometric` (making explicit `m + k ≤ υ.degree` for the bivariate
    hypergeometric draw size), `singleTube_negHypergeometric_of_degree_lt`, and
    `singleTube_negPolya` (with total urn size `υ.degree`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal Finset

noncomputable section

section NegativeDrawConfigs

private lemma single_tsub_add_eq_degree_sub_one {X : Type*} {τ φ : X →₀ ℕ}
    {x : X} (hx : x ∈ τ.support) (hτφ : τ - Finsupp.single x 1 ≤ φ) :
    τ.degree - 1 ≤ φ.degree := by
  have hτx : 1 ≤ τ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have hdeg_τ : (τ - Finsupp.single x 1).degree = τ.degree - 1 := by
    rw [degree_tsub_of_le (Finsupp.single_le_iff.mpr hτx), Finsupp.degree_single]
  have hsum := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hτφ)
  rw [map_add] at hsum; omega

/-- The finset of degree-`(k - 1)` multisets `φ` over a finite type `X` satisfying
`τ - Finsupp.single x 1 ≤ φ` and `φ x = τ x - 1`, representing draws immediately preceding the
completion of tube `τ` by drawing `x`. -/
def negDraws {X : Type*} [Fintype X] (k : ℕ) (τ : X →₀ ℕ) (x : X) : Finset (X →₀ ℕ) :=
  let _ : DecidableEq X := Classical.decEq X
  (drawsOfSize X (k - 1)).filter (fun φ ↦ τ - Finsupp.single x 1 ≤ φ ∧ φ x = τ x - 1)

theorem negDraws_def {X : Type*} [Fintype X] (k : ℕ) (τ : X →₀ ℕ) (x : X) :
    negDraws k τ x = (let _ : DecidableEq X := Classical.decEq X
      (drawsOfSize X (k - 1)).filter (fun φ ↦ τ - Finsupp.single x 1 ≤ φ ∧ φ x = τ x - 1)) := by
  rfl

@[simp, grind =]
theorem mem_negDraws_iff {X : Type*} [Fintype X] {k : ℕ} {τ φ : X →₀ ℕ} {x : X} :
    φ ∈ negDraws k τ x ↔ φ.degree = k - 1 ∧ τ - Finsupp.single x 1 ≤ φ ∧ φ x = τ x - 1 := by
  classical rw [negDraws_def, Finset.mem_filter, mem_drawsOfSize_iff]

end NegativeDrawConfigs

section NegativeDefinitions

/-- Remaining urn `υ - φ` is non-empty whenever `τ ≤ υ`, `x ∈ τ.support`, `φ ≤ υ`, and
`φ x = τ x - 1`. -/
theorem tsub_ne_zero_of_negHg {X : Type*} {υ τ φ : X →₀ ℕ} (hυ : τ ≤ υ)
    {x : X} (hx : x ∈ τ.support) (hφ_le : φ ≤ υ) (hφ_x : φ x = τ x - 1) : υ - φ ≠ 0 := by
  intro h0
  have hle : υ x ≤ φ x := by
    have hx0 := DFunLike.congr_fun h0 x
    rwa [Finsupp.tsub_apply, Finsupp.coe_zero, Pi.zero_apply, Nat.sub_eq_zero_iff_le] at hx0
  have hτx : 1 ≤ τ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have hυx := hυ x; have hpx := hφ_le x; omega

/-- Adding any multiset `φ` to a non-empty multiset `υ ≠ 0` preserves non-emptiness. -/
theorem add_ne_zero_of_left_ne_zero {X : Type*} {υ : X →₀ ℕ} (hυ : υ ≠ 0) (φ : X →₀ ℕ) :
    υ + φ ≠ 0 := fun h ↦ hυ <| Finsupp.ext fun x ↦ by
  have hx := DFunLike.congr_fun h x
  rw [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, Nat.add_eq_zero_iff] at hx
  exact hx.1

/-- Multivariate negative multinomial probability weight at step `k : ℕ` for colour distribution
`ω : PMF X` and target tubes `τ : X →₀ ℕ` (vanishing at `k = 0`). -/
def negMultinomial {X : Type*} [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0
  else ∑ x ∈ τ.support, ∑ φ ∈ negDraws k τ x, multinomialPMF (k - 1) ω φ * ω x

theorem negMultinomial_def {X : Type*} [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (k : ℕ) :
    negMultinomial ω τ k =
      if k = 0 then 0
      else ∑ x ∈ τ.support, ∑ φ ∈ negDraws k τ x, multinomialPMF (k - 1) ω φ * ω x := by rfl

@[simp]
theorem negMultinomial_zero {X : Type*} [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) :
    negMultinomial ω τ 0 = 0 := by rw [negMultinomial_def, ite_eq_left rfl]

/-- Evaluation of `negMultinomial` at positive step `k + 1`. -/
theorem negMultinomial_succ {X : Type*} [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (k : ℕ) :
    negMultinomial ω τ (k + 1) =
      ∑ x ∈ τ.support, ∑ φ ∈ negDraws (k + 1) τ x, multinomialPMF k ω φ * ω x := by
  rw [negMultinomial_def, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]

/-- Negative multinomial weights vanish whenever `k < τ.degree`. -/
theorem negMultinomial_eq_zero_of_lt_degree {X : Type*} [Fintype X] (ω : PMF X)
    {τ : X →₀ ℕ} {k : ℕ} (hk : k < τ.degree) : negMultinomial ω τ k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact negMultinomial_zero ω τ
  · rw [negMultinomial_def, ite_eq_right hk0]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun φ hφ ↦ ?_
    obtain ⟨hφ_deg, hτφ, _⟩ := mem_negDraws_iff.mp hφ
    have hle := single_tsub_add_eq_degree_sub_one hx hτφ; omega

/-- Multivariate negative hypergeometric probability weight at step `k : ℕ` for urn `υ`, target
tubes `τ ≤ υ` (vanishing at `k = 0` or when `υ.degree < k - 1`). -/
def negHypergeometric {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : τ ≤ υ) (k : ℕ) : ℝ≥0∞ :=
  let _ : DecidableEq X := Classical.decEq X
  if k = 0 then 0 else if hdeg : υ.degree < k - 1 then 0 else
    ∑ x ∈ τ.support.attach, ∑ φ ∈ ((negDraws k τ x.1).filter (· ≤ υ)).attach,
      hypergeometricPMF (k - 1) υ (not_lt.mp hdeg) φ.1 * flrnPMF (υ - φ.1)
        (let h := Finset.mem_filter.mp φ.2
        tsub_ne_zero_of_negHg hυ x.2 h.2 (mem_negDraws_iff.mp h.1).2.2) x.1

theorem negHypergeometric_def {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : τ ≤ υ) (k : ℕ) :
    negHypergeometric υ τ hυ k = (let _ : DecidableEq X := Classical.decEq X
      if k = 0 then 0 else if hdeg : υ.degree < k - 1 then 0 else
        ∑ x ∈ τ.support.attach, ∑ φ ∈ ((negDraws k τ x.1).filter (· ≤ υ)).attach,
          hypergeometricPMF (k - 1) υ (not_lt.mp hdeg) φ.1 * flrnPMF (υ - φ.1)
            (let h := Finset.mem_filter.mp φ.2
            tsub_ne_zero_of_negHg hυ x.2 h.2 (mem_negDraws_iff.mp h.1).2.2) x.1) := by rfl

@[simp]
theorem negHypergeometric_zero {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : τ ≤ υ) :
    negHypergeometric υ τ hυ 0 = 0 := by rw [negHypergeometric_def, ite_eq_left rfl]

/-- Clean product-of-fractions expansion of `negHypergeometric υ τ hυ k` when `k ≠ 0` and
`k - 1 ≤ υ.degree`. -/
theorem negHypergeometric_apply_pos {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : τ ≤ υ)
    {k : ℕ} (hk0 : k ≠ 0) (hdeg : k - 1 ≤ υ.degree) :
    negHypergeometric υ τ hυ k =
      ∑ x ∈ τ.support, ∑ φ ∈ (negDraws k τ x).filter (· ≤ υ),
        hypergeometricPMF (k - 1) υ hdeg φ * (((υ - φ) x : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞)) := by
  classical
  rw [negHypergeometric_def, ite_eq_right hk0, dite_eq_right (not_lt.mpr hdeg)]
  simp_rw [flrnPMF_apply]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_attach ((negDraws k τ x.1).filter (· ≤ υ))
    fun φ ↦ hypergeometricPMF (k - 1) υ hdeg φ * (((υ - φ) x.1 : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞))]
  exact Finset.sum_attach _ fun x ↦ ∑ φ ∈ (negDraws k τ x).filter (· ≤ υ),
    hypergeometricPMF (k - 1) υ hdeg φ * (((υ - φ) x : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞))

/-- Negative hypergeometric weights vanish whenever `k < τ.degree`. -/
theorem negHypergeometric_eq_zero_of_lt_degree {X : Type*} [Fintype X] (υ τ : X →₀ ℕ)
    (hυ : τ ≤ υ) {k : ℕ} (hk : k < τ.degree) : negHypergeometric υ τ hυ k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact negHypergeometric_zero υ τ hυ
  · by_cases hdeg : υ.degree < k - 1
    · rw [negHypergeometric_def, ite_eq_right hk0, dite_eq_left hdeg]
    · rw [negHypergeometric_apply_pos υ τ hυ hk0 (not_lt.mp hdeg)]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun φ hφ ↦ ?_
      obtain ⟨hφ_deg, hτφ, _⟩ := mem_negDraws_iff.mp (Finset.mem_filter.mp hφ).1
      have hle := single_tsub_add_eq_degree_sub_one hx hτφ; omega

/-- Negative hypergeometric weights vanish whenever `υ.degree < k`. -/
theorem negHypergeometric_eq_zero_of_degree_lt {X : Type*} [Fintype X] (υ τ : X →₀ ℕ)
    (hυ : τ ≤ υ) {k : ℕ} (hk : υ.degree < k) : negHypergeometric υ τ hυ k = 0 := by
  have hk0 : k ≠ 0 := by omega
  by_cases hdeg : υ.degree < k - 1
  · rw [negHypergeometric_def, ite_eq_right hk0, dite_eq_left hdeg]
  · rw [negHypergeometric_apply_pos υ τ hυ hk0 (not_lt.mp hdeg)]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun φ hφ ↦ ?_
    obtain ⟨hneg, hφ_le⟩ := Finset.mem_filter.mp hφ
    obtain ⟨hφ_deg, _, hφx⟩ := mem_negDraws_iff.mp hneg
    have hτx : 1 ≤ τ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have hυx : τ x ≤ υ x := hυ x
    have hsub_pos : 0 < (υ - φ).degree :=
      lt_of_lt_of_le (by rw [Finsupp.tsub_apply, hφx]; omega) (Finsupp.le_degree x (υ - φ))
    rw [degree_tsub_of_le hφ_le, hφ_deg] at hsub_pos; omega

/-- Multivariate negative Pólya probability weight at step `k : ℕ` for non-empty urn `υ ≠ 0` and
target tubes `τ : X →₀ ℕ` (vanishing at `k = 0`). -/
def negPolya {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0
  else ∑ x ∈ τ.support, ∑ φ ∈ negDraws k τ x,
    polyaPMF (k - 1) υ hυ φ * flrnPMF (υ + φ) (add_ne_zero_of_left_ne_zero hυ φ) x

theorem negPolya_def {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (k : ℕ) :
    negPolya υ τ hυ k =
      if k = 0 then 0
      else ∑ x ∈ τ.support, ∑ φ ∈ negDraws k τ x,
        polyaPMF (k - 1) υ hυ φ * flrnPMF (υ + φ) (add_ne_zero_of_left_ne_zero hυ φ) x := by rfl

@[simp]
theorem negPolya_zero {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) :
    negPolya υ τ hυ 0 = 0 := by rw [negPolya_def, ite_eq_left rfl]

/-- Evaluation of `negPolya` at positive step `k + 1`. -/
theorem negPolya_succ {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (k : ℕ) :
    negPolya υ τ hυ (k + 1) =
      ∑ x ∈ τ.support, ∑ φ ∈ negDraws (k + 1) τ x,
        polyaPMF k υ hυ φ * flrnPMF (υ + φ) (add_ne_zero_of_left_ne_zero hυ φ) x := by
  rw [negPolya_def, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]

/-- Negative Pólya weights vanish whenever `k < τ.degree`. -/
theorem negPolya_eq_zero_of_lt_degree {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0)
    {k : ℕ} (hk : k < τ.degree) : negPolya υ τ hυ k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact negPolya_zero υ τ hυ
  · rw [negPolya_def, ite_eq_right hk0]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun φ hφ ↦ ?_
    obtain ⟨hφ_deg, hτφ, _⟩ := mem_negDraws_iff.mp hφ
    have hle := single_tsub_add_eq_degree_sub_one hx hτφ
    omega

end NegativeDefinitions

section Examples

private lemma ennreal_div_mul_div (a b c d : ℕ) :
    ((a : ℝ≥0∞) / (b : ℝ≥0∞)) * ((c : ℝ≥0∞) / (d : ℝ≥0∞)) =
      ((a * c : ℕ) : ℝ≥0∞) / ((b * d : ℕ) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

private lemma ennreal_nat_div_eq' {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) = (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have h1 := ENNReal.mul_div_mul_left (a : ℝ≥0∞) (b : ℝ≥0∞)
    (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top d)
  have h2 := ENNReal.mul_div_mul_left (c : ℝ≥0∞) (d : ℝ≥0∞)
    (Nat.cast_ne_zero.mpr hb) (ENNReal.natCast_ne_top b)
  rw [← h1, ← h2, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    show d * a = b * c by linarith, mul_comm d b]

private lemma ennreal_nat_div_add {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) + (c : ℝ≥0∞) / (d : ℝ≥0∞) =
      ((a * d + c * b : ℕ) : ℝ≥0∞) / ((b * d : ℕ) : ℝ≥0∞) := by
  have hbd : b * d ≠ 0 := Nat.mul_ne_zero hb hd
  rw [ennreal_nat_div_eq' hb hbd (a := a) (b := b) (c := a * d) (d := b * d) (by ring),
    ennreal_nat_div_eq' hd hbd (a := c) (b := d) (c := c * b) (d := b * d) (by ring),
    ← ENNReal.add_div, Nat.cast_add]

private lemma fin2_negHg_branch (υ τ : Fin 2 →₀ ℕ) {k : ℕ} (hdeg : k - 1 ≤ υ.degree)
    (x : Fin 2) :
    let y : Fin 2 := if x = 0 then 1 else 0
    (∑ φ ∈ (negDraws k τ x).filter (· ≤ υ),
      hypergeometricPMF (k - 1) υ hdeg φ * (((υ - φ) x : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞))) =
    if τ x - 1 ≤ k - 1 ∧ τ x - 1 ≤ υ x ∧ k - 1 - (τ x - 1) ≤ υ y ∧
        τ y ≤ k - 1 - (τ x - 1) then
      hypergeometricPMF (k - 1) υ hdeg
          (Finsupp.single x (τ x - 1) + Finsupp.single y (k - 1 - (τ x - 1))) *
        (((υ x - (τ x - 1) : ℕ) : ℝ≥0∞) / ((υ.degree - (k - 1) : ℕ) : ℝ≥0∞))
    else 0 := by
  classical
  dsimp only; set y : Fin 2 := if x = 0 then 1 else 0
  have hxy : x ≠ y := by fin_cases x <;> decide
  have hcover : ∀ z : Fin 2, z = x ∨ z = y := by
    fin_cases x <;> intro z <;> fin_cases z <;> simp [y]
  have hdeg_sum : ∀ φ : Fin 2 →₀ ℕ, φ x + φ y = φ.degree := fun φ ↦ by
    rw [Finsupp.degree_eq_sum]; fin_cases x <;> simp [y, Fin.sum_univ_two, add_comm]
  split_ifs with hcond
  · set φ₀ : Fin 2 →₀ ℕ := Finsupp.single x (τ x - 1) + Finsupp.single y (k - 1 - (τ x - 1))
    have hφ₀_x : φ₀ x = τ x - 1 := by simp [φ₀, Finsupp.single_eq_of_ne hxy]
    have hφ₀_y : φ₀ y = k - 1 - (τ x - 1) := by simp [φ₀, Finsupp.single_eq_of_ne hxy.symm]
    have hφ₀_le : φ₀ ≤ υ := fun z ↦ by
      rcases hcover z with rfl | rfl <;> [rw [hφ₀_x]; rw [hφ₀_y]] <;> omega
    have hdeg0 : φ₀.degree = k - 1 := by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
    have hset : (negDraws k τ x).filter (· ≤ υ) = {φ₀} := by
      ext φ; simp only [Finset.mem_filter, mem_negDraws_iff, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, _, hφx⟩, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨hdeg0, fun z ↦ ?_, hφ₀_x⟩, hφ₀_le⟩⟩
      · have := hdeg_sum φ; ext z; rcases hcover z with rfl | rfl
        · exact hφx.trans hφ₀_x.symm
        · rw [hφ₀_y]; omega
      · rcases hcover z with rfl | rfl
        · simp [hφ₀_x]
        · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxy.symm, Nat.sub_zero, hφ₀_y]
          exact hcond.2.2.2
    rw [hset, Finset.sum_singleton, degree_tsub_of_le hφ₀_le, hdeg0, Finsupp.tsub_apply, hφ₀_x]
  · refine Finset.sum_eq_zero fun φ hφ ↦ ?_; exfalso; apply hcond
    rw [Finset.mem_filter, mem_negDraws_iff] at hφ
    have := hdeg_sum φ; have hτy := hφ.1.2.1 y
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxy.symm, Nat.sub_zero] at hτy
    have hlex := hφ.2 x; have hley := hφ.2 y; omega

/-- Committee selection negative hypergeometric benchmark: choosing a committee of `2` males and
`2` females from `5` males and `4` females requires `4, 5, 6, 7` draws with probabilities
`10/21, 20/63, 10/63, 1/21`, vanishes elsewhere, and sums to `1`. -/
theorem committee_selection_example :
    let υ : Fin 2 →₀ ℕ := Finsupp.single 0 5 + Finsupp.single 1 4
    let τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
    let hυ : τ ≤ υ := fun i ↦ by fin_cases i <;> simp [υ, τ]
    negHypergeometric υ τ hυ 4 = 10 / 21 ∧
      negHypergeometric υ τ hυ 5 = 20 / 63 ∧
      negHypergeometric υ τ hυ 6 = 10 / 63 ∧
      negHypergeometric υ τ hυ 7 = 1 / 21 ∧
      (∀ k : ℕ, k ∉ ({4, 5, 6, 7} : Finset ℕ) → negHypergeometric υ τ hυ k = 0) ∧
      ∑ k ∈ Finset.range 8, negHypergeometric υ τ hυ k = 1 := by
  dsimp only
  let υ : Fin 2 →₀ ℕ := Finsupp.single 0 5 + Finsupp.single 1 4
  let τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
  have hυ : τ ≤ υ := fun i ↦ by fin_cases i <;> simp [υ, τ]
  have hdeg_υ : υ.degree = 9 := by simp [υ]
  have hdeg_τ : τ.degree = 4 := by simp [τ]
  have hsupp : τ.support = Finset.univ := by
    ext i; fin_cases i <;> simp [τ, Finsupp.mem_support_iff]
  have hsplit : ∀ k ≠ 0, ∀ hdeg : k - 1 ≤ υ.degree,
      negHypergeometric υ τ hυ k =
        (if 1 ≤ k - 1 ∧ 1 ≤ 5 ∧ k - 2 ≤ 4 ∧ 2 ≤ k - 2 then
          hypergeometricPMF (k - 1) υ hdeg (Finsupp.single 0 1 + Finsupp.single 1 (k - 2)) *
            (((4 : ℕ) : ℝ≥0∞) / ((9 - (k - 1) : ℕ) : ℝ≥0∞)) else 0) +
        (if 1 ≤ k - 1 ∧ 1 ≤ 4 ∧ k - 2 ≤ 5 ∧ 2 ≤ k - 2 then
          hypergeometricPMF (k - 1) υ hdeg (Finsupp.single 1 1 + Finsupp.single 0 (k - 2)) *
            (((3 : ℕ) : ℝ≥0∞) / ((9 - (k - 1) : ℕ) : ℝ≥0∞)) else 0) := by
    intro k hk0 hdeg
    rw [negHypergeometric_apply_pos υ τ hυ hk0 hdeg, hsupp, Fin.sum_univ_two,
      fin2_negHg_branch υ τ hdeg 0, fin2_negHg_branch υ τ hdeg 1]
    simp [υ, τ, hdeg_υ, show k - 1 - 1 = k - 2 by omega]
  have hg_eval : ∀ (k a b : ℕ) (hk : k ≤ 9) (hab : a + b = k),
      hypergeometricPMF k υ (hdeg_υ ▸ hk) (Finsupp.single 0 a + Finsupp.single 1 b) =
        (((5).choose a * (4).choose b : ℕ) : ℝ≥0∞) / (((9).choose k : ℕ) : ℝ≥0∞) := by
    intro k a b hk hab
    rw [hypergeometricPMF_apply, ite_eq_left (by simp [hab]), hdeg_υ,
      multisetChoose_eq_prod_univ, Fin.prod_univ_two]; simp [υ]
  have h456 : ∀ (k : ℕ) (_ : 4 ≤ k ∧ k ≤ 6) (c d : ℕ) (_ : d ≠ 0)
      (_ : ((5).choose 1 * (4).choose (k - 2) * 4 * ((9).choose (k - 1) * (9 - (k - 1))) +
        (5).choose (k - 2) * (4).choose 1 * 3 * ((9).choose (k - 1) * (9 - (k - 1)))) * d =
        c * (((9).choose (k - 1) * (9 - (k - 1))) *
          ((9).choose (k - 1) * (9 - (k - 1))))),
      negHypergeometric υ τ hυ k = (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
    intro k hk c d hd heq
    have hdp : (9).choose (k - 1) * (9 - (k - 1)) ≠ 0 :=
      Nat.mul_ne_zero (Nat.choose_pos (by omega)).ne' (by omega)
    rw [hsplit k (by omega) (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      add_comm (Finsupp.single (1 : Fin 2) 1), hg_eval (k - 1) 1 (k - 2) (by omega) (by omega),
      hg_eval (k - 1) (k - 2) 1 (by omega) (by omega), ennreal_div_mul_div, ennreal_div_mul_div,
      ennreal_nat_div_add hdp hdp]
    exact ennreal_nat_div_eq' (Nat.mul_ne_zero hdp hdp) hd heq
  have h4' := h456 4 (by omega) 10 21 (by decide) (by decide)
  have h5' := h456 5 (by omega) 20 63 (by decide) (by decide)
  have h6' := h456 6 (by omega) 10 63 (by decide) (by decide)
  have h7' : negHypergeometric υ τ hυ 7 = ((1 : ℕ) : ℝ≥0∞) / ((21 : ℕ) : ℝ≥0∞) := by
    rw [hsplit 7 (by decide) (by omega), ite_eq_right (by decide), ite_eq_left (by decide),
      zero_add, add_comm (Finsupp.single (1 : Fin 2) 1), hg_eval 6 5 1 (by decide) rfl,
      ennreal_div_mul_div]
    exact ennreal_nat_div_eq' (by decide) (by decide) (by decide)
  have hvan : ∀ k : ℕ, k ∉ ({4, 5, 6, 7} : Finset ℕ) → negHypergeometric υ τ hυ k = 0 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hk4 : k < 4
    · exact negHypergeometric_eq_zero_of_lt_degree υ τ hυ (hdeg_τ ▸ hk4)
    · by_cases hk9 : 9 < k
      · exact negHypergeometric_eq_zero_of_degree_lt υ τ hυ (hdeg_υ ▸ hk9)
      · rcases (by omega : k = 8 ∨ k = 9) with rfl | rfl <;>
          [rw [hsplit 8 (by decide) (by omega)]; rw [hsplit 9 (by decide) (by omega)]] <;> simp
  refine ⟨h4'.trans (by norm_num), h5'.trans (by norm_num), h6'.trans (by norm_num),
    h7'.trans (by norm_num), hvan, ?_⟩
  have h03 : ∀ k ∈ Finset.range 4, negHypergeometric υ τ hυ k = 0 := fun k hk ↦
    negHypergeometric_eq_zero_of_lt_degree υ τ hυ (hdeg_τ ▸ Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero h03, zero_add, h4', h5', h6', h7',
    ennreal_nat_div_add (by decide) (by decide), ennreal_nat_div_add (by decide) (by decide),
    ennreal_nat_div_add (by decide) (by decide)]
  exact (ennreal_nat_div_eq' (c := 1) (d := 1) (by decide) (by decide) (by decide)).trans (by simp)

private lemma ennreal_inv_pow_mul (p q r : ℕ) :
    (6 : ℝ≥0∞)⁻¹ ^ p * (2 : ℝ≥0∞)⁻¹ ^ q * (3 : ℝ≥0∞)⁻¹ ^ r =
      ((6 ^ p * 2 ^ q * 3 ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← ENNReal.inv_pow,
    ← ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top (by simp)))
      (Or.inr (ENNReal.pow_ne_zero (by simp) q)),
    ← ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top (by simp)))
      (Or.inr (ENNReal.pow_ne_zero (by simp) r))]
  norm_cast

private lemma multinomial_fin3_unit_eval (a b c : ℕ) (x : Fin 3)
    (ω : PMF (Fin 3)) (hω0 : ω 0 = 1 / 6) (hω1 : ω 1 = 1 / 2) (hω2 : ω 2 = 1 / 3) :
    multinomialPMF (a + b + c) ω
        (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) * ω x =
      (((a + b + c).factorial / (a.factorial * b.factorial * c.factorial) : ℕ) : ℝ≥0∞) /
        ((6 ^ (a + if x = 0 then 1 else 0) * 2 ^ (b + if x = 1 then 1 else 0) *
          3 ^ (c + if x = 2 then 1 else 0) : ℕ) : ℝ≥0∞) := by
  set φ : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have hdeg : φ.degree = a + b + c := by simp [φ]
  have hfac : multisetFactorial φ = a.factorial * b.factorial * c.factorial := by
    rw [multisetFactorial_eq_prod_of_support_subset (Finset.subset_univ _), Fin.prod_univ_three]
    simp [φ, mul_assoc]
  rw [multinomialPMF_apply_fintype (a + b + c) ω hdeg,
    multinomial_eq_factorial_div_multisetFactorial, hdeg, hfac, Fin.prod_univ_three]
  simp only [φ, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero,
    zero_add]
  rw [hω0, hω1, hω2, one_div, one_div, one_div, mul_assoc, div_eq_mul_inv]
  congr 1; rw [← ennreal_inv_pow_mul]
  fin_cases x <;> simp [hω0, hω1, hω2, one_div, pow_succ] <;> ring

private lemma sum_negDraws_fin3 (ω : PMF (Fin 3)) (τ : Fin 3 →₀ ℕ) (x y z : Fin 3)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : 0 < τ x) (k : ℕ) :
    (∑ φ ∈ negDraws (τ.degree + k) τ x, multinomialPMF (τ.degree + k - 1) ω φ * ω x) =
      ∑ i ∈ Finset.range (k + 1),
        multinomialPMF (τ.degree + k - 1) ω
          (Finsupp.single x (τ x - 1) + Finsupp.single y (τ y + i) +
            Finsupp.single z (τ z + (k - i))) * ω x := by
  have h012 : ({x, y, z} : Finset (Fin 3)) = Finset.univ :=
    (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin 3)) = Finset.univ) x y z hxy hxz hyz
  classical
  have hcover : ∀ w : Fin 3, w = x ∨ w = y ∨ w = z := fun w ↦ by
    have hw : w ∈ ({x, y, z} : Finset (Fin 3)) := h012.symm ▸ Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw
  have hdeg_sum : ∀ ψ : Fin 3 →₀ ℕ, ψ.degree = ψ x + ψ y + ψ z := fun ψ ↦ by
    rw [Finsupp.degree_eq_sum, ← h012, Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton, add_assoc]
  let g : ℕ → Fin 3 →₀ ℕ := fun i ↦
    Finsupp.single x (τ x - 1) + Finsupp.single y (τ y + i) + Finsupp.single z (τ z + (k - i))
  have hgp : ∀ φ ∈ negDraws (τ.degree + k) τ x, g (φ y - τ y) = φ := fun φ hφ ↦ by
    rw [mem_negDraws_iff] at hφ
    have hy := hφ.2.1 y; have hz := hφ.2.1 z
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxy.symm,
      Finsupp.single_eq_of_ne hxz.symm, Nat.sub_zero] at hy hz
    have h1 := hdeg_sum φ; have h2 := hdeg_sum τ
    ext w; rcases hcover w with rfl | rfl | rfl
    · simp [g, hφ.2.2, Finsupp.single_eq_of_ne hxy, Finsupp.single_eq_of_ne hxz]
    · simp [g, Finsupp.single_eq_of_ne hxy.symm, Finsupp.single_eq_of_ne hyz]; omega
    · simp [g, Finsupp.single_eq_of_ne hxz.symm, Finsupp.single_eq_of_ne hyz.symm]; omega
  refine Finset.sum_bij' (fun φ _ ↦ φ y - τ y) (fun i _ ↦ g i) (fun φ hφ ↦ ?_)
    (fun i hi ↦ ?_) hgp (fun i hi ↦ ?_) (fun φ hφ ↦ congrArg (fun ψ ↦ _ * ω x) (hgp φ hφ).symm)
  · rw [mem_negDraws_iff] at hφ
    have hy := hφ.2.1 y; have hz := hφ.2.1 z
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxy.symm,
      Finsupp.single_eq_of_ne hxz.symm, Nat.sub_zero] at hy hz
    have h1 := hdeg_sum φ; have h2 := hdeg_sum τ; rw [Finset.mem_range]; omega
  · have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mem_negDraws_iff]
    refine ⟨?_, fun w ↦ ?_,
      by simp [g, Finsupp.single_eq_of_ne hxy, Finsupp.single_eq_of_ne hxz]⟩
    · rw [hdeg_sum, hdeg_sum τ]
      simp [g, Finsupp.single_eq_of_ne hxy, Finsupp.single_eq_of_ne hxy.symm,
        Finsupp.single_eq_of_ne hxz, Finsupp.single_eq_of_ne hxz.symm,
        Finsupp.single_eq_of_ne hyz, Finsupp.single_eq_of_ne hyz.symm]; omega
    · rcases hcover w with rfl | rfl | rfl <;>
        simp [g, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxy,
          Finsupp.single_eq_of_ne hxy.symm, Finsupp.single_eq_of_ne hxz,
          Finsupp.single_eq_of_ne hxz.symm, Finsupp.single_eq_of_ne hyz,
          Finsupp.single_eq_of_ne hyz.symm]
  · simp [g, Finsupp.single_eq_of_ne hxy.symm, Finsupp.single_eq_of_ne hyz]

/-- Three-colour negative multinomial benchmark (`τ = 2|0⟩ + 4|1⟩ + 3|2⟩`,
`ω = 1/6|0⟩ + 1/2|1⟩ + 1/3|2⟩`), yielding `35/432, 875/7776, 3605/31104, 1243/11664` at
`9, 10, 11, 12`. -/
theorem negative_dst_example_five :
    let τ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 4 + Finsupp.single 2 3
    let ω : PMF (Fin 3) := PMF.ofFintype (![1 / 6, 1 / 2, 1 / 3] : Fin 3 → ℝ≥0∞) (by
      rw [Fin.sum_univ_three]
      change (1 : ℝ≥0∞) / 6 + 1 / 2 + 1 / 3 = 1
      rw [show (1 : ℝ≥0∞) / 6 + 1 / 2 + 1 / 3 =
        ((1 : ℕ) : ℝ≥0∞) / (6 : ℕ) + (1 : ℕ) / (2 : ℕ) + (1 : ℕ) / (3 : ℕ) by norm_num,
        ennreal_nat_div_add (by decide) (by decide), ennreal_nat_div_add (by decide) (by decide)]
      exact (ennreal_nat_div_eq' (c := 1) (d := 1) (by decide) (by decide) (by decide)).trans
        (by simp))
    negMultinomial ω τ 9 = 35 / 432 ∧
      negMultinomial ω τ 10 = 875 / 7776 ∧
      negMultinomial ω τ 11 = 3605 / 31104 ∧
      negMultinomial ω τ 12 = 1243 / 11664 := by
  intro τ ω
  have hω0 : ω 0 = 1 / 6 := rfl; have hω1 : ω 1 = 1 / 2 := rfl; have hω2 : ω 2 = 1 / 3 := rfl
  have hdeg_τ : τ.degree = 9 := by simp [τ]
  have hsupp : τ.support = Finset.univ := by ext i; fin_cases i <;> simp [τ]
  have hstep : ∀ k : ℕ, negMultinomial ω τ (9 + k) =
      ((∑ i ∈ Finset.range (k + 1),
        ((((1 + (4 + i) + (3 + (k - i))).factorial /
            (1 * (4 + i).factorial * (3 + (k - i)).factorial) : ℕ) : ℝ≥0∞) /
          ((6 ^ 2 * 2 ^ (4 + i) * 3 ^ (3 + (k - i)) : ℕ) : ℝ≥0∞))) +
      (∑ i ∈ Finset.range (k + 1),
        ((((2 + i + 3 + (3 + (k - i))).factorial /
            ((2 + i).factorial * 6 * (3 + (k - i)).factorial) : ℕ) : ℝ≥0∞) /
          ((6 ^ (2 + i) * 2 ^ 4 * 3 ^ (3 + (k - i)) : ℕ) : ℝ≥0∞)))) +
      (∑ i ∈ Finset.range (k + 1),
        ((((2 + i + (4 + (k - i)) + 2).factorial /
            ((2 + i).factorial * (4 + (k - i)).factorial * 2) : ℕ) : ℝ≥0∞) /
          ((6 ^ (2 + i) * 2 ^ (4 + (k - i)) * 3 ^ 3 : ℕ) : ℝ≥0∞))) := by
    intro k
    rw [negMultinomial_def, ite_eq_right (by omega), hsupp, Fin.sum_univ_three, ← hdeg_τ,
      sum_negDraws_fin3 ω τ 0 1 2 (by decide) (by decide) (by decide) (by simp [τ]) k,
      sum_negDraws_fin3 ω τ 1 0 2 (by decide) (by decide) (by decide) (by simp [τ]) k,
      sum_negDraws_fin3 ω τ 2 0 1 (by decide) (by decide) (by decide) (by simp [τ]) k]
    simp only [τ, hdeg_τ, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ ?_) (Finset.sum_congr rfl fun i hi ↦ ?_))
      (Finset.sum_congr rfl fun i hi ↦ ?_) <;>
      (have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · rw [show 9 + k - 1 = 1 + (4 + i) + (3 + (k - i)) by omega,
        multinomial_fin3_unit_eval _ _ _ 0 ω hω0 hω1 hω2]; simp [Nat.factorial]
    · rw [show 9 + k - 1 = (2 + i) + 3 + (3 + (k - i)) by omega,
        show Finsupp.single (1 : Fin 3) 3 + Finsupp.single 0 (2 + i) +
            Finsupp.single 2 (3 + (k - i)) =
          Finsupp.single 0 (2 + i) + Finsupp.single 1 3 + Finsupp.single 2 (3 + (k - i)) by abel,
        multinomial_fin3_unit_eval _ _ _ 1 ω hω0 hω1 hω2]; simp [Nat.factorial]
    · rw [show 9 + k - 1 = (2 + i) + (4 + (k - i)) + 2 by omega,
        show Finsupp.single (2 : Fin 3) 2 + Finsupp.single 0 (2 + i) +
            Finsupp.single 1 (4 + (k - i)) =
          Finsupp.single 0 (2 + i) + Finsupp.single 1 (4 + (k - i)) + Finsupp.single 2 2 by abel,
        multinomial_fin3_unit_eval _ _ _ 2 ω hω0 hω1 hω2]; simp [Nat.factorial]
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, tsub_zero,
    tsub_self] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; simp (discharger := positivity) only [ennreal_nat_div_add]
    exact (ennreal_nat_div_eq' (c := 35) (d := 432) (by decide) (by decide) (by decide)).trans
      (by norm_num)
  · rw [show (10 : ℕ) = 9 + 1 by rfl, h1]
    simp (discharger := positivity) only [ennreal_nat_div_add]
    exact (ennreal_nat_div_eq' (c := 875) (d := 7776) (by decide) (by decide) (by decide)).trans
      (by norm_num)
  · rw [show (11 : ℕ) = 9 + 2 by rfl, h2]
    simp (discharger := positivity) only [ennreal_nat_div_add]
    exact (ennreal_nat_div_eq' (c := 3605) (d := 31104) (by decide) (by decide) (by decide)).trans
      (by norm_num)
  · rw [show (12 : ℕ) = 9 + 3 by rfl, h3]
    simp (discharger := positivity) only [ennreal_nat_div_add]
    exact (ennreal_nat_div_eq' (c := 1243) (d := 11664) (by decide) (by decide) (by decide)).trans
      (by norm_num)

end Examples

section SingleTube

private lemma sum_erase_eq_one_sub {X : Type*} [Fintype X] [DecidableEq X] (ω : PMF X) (y : X) :
    ∑ x ∈ Finset.univ.erase y, ω x = 1 - ω y := by
  have hsum : ω y + ∑ x ∈ Finset.univ.erase y, ω x = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ y)]; simpa using ω.tsum_coe
  exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top ω y) (by rwa [add_comm])

private lemma negDraws_single_eq_map {X : Type*} [Fintype X] [DecidableEq X]
    (y : X) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    negDraws (m + k) (Finsupp.single y m) y =
      (drawsSupp (Finset.univ.erase y) k).map
        ⟨fun ψ ↦ Finsupp.single y (m - 1) + ψ, add_right_injective _⟩ := by
  ext φ
  simp only [mem_negDraws_iff, Finset.mem_map, Function.Embedding.coeFn_mk, mem_drawsSupp_iff]
  refine ⟨fun ⟨hdeg, _, hφy⟩ ↦ ?_, fun ⟨ψ, ⟨hψs, hψd⟩, hfl⟩ ↦ ?_⟩
  · set ψ := φ - Finsupp.single y (m - 1)
    have hadd : Finsupp.single y (m - 1) + ψ = φ :=
      _root_.add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by simp [hφy]))
    have hψy : ψ y = 0 := by simp [ψ, hφy]
    have hψd : ψ.degree = k := by
      have hd := congr_arg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single, hdeg] at hd; omega
    exact ⟨ψ, ⟨fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxy ↦ Finsupp.notMem_support_iff.mpr hψy (hxy ▸ hx), Finset.mem_univ x⟩, hψd⟩, hadd⟩
  · subst hfl
    have hψy : ψ y = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ (Finset.mem_erase.mp (hψs h)).1 rfl
    refine ⟨by rw [map_add, Finsupp.degree_single, hψd]; omega, fun x ↦ ?_, by simp [hψy]⟩
    by_cases hx : x = y
    · subst hx; simp
    · simp [Finsupp.tsub_apply, Ne.symm hx]

private lemma sum_drawsSupp_multisetMultichoose_any {X : Type*} (ψ : X →₀ ℕ) (K : ℕ) :
    ∑ φ ∈ drawsSupp ψ.support K, multisetMultichoose ψ φ = ψ.degree.multichoose K := by
  by_cases hψ : ψ = 0
  · subst hψ; simp only [Finsupp.support_zero, drawsSupp_empty, map_zero]
    rcases K with _ | K <;> simp
  · exact sum_drawsSupp_multisetMultichoose hψ K

private lemma mul_choose_eq_add_mul_multichoose (m k : ℕ) (hm : 0 < m) :
    m * (m + k).choose m = (m + k) * m.multichoose k := by
  have h := Nat.add_one_mul_choose_eq (m + k - 1) (m - 1)
  rw [show m + k - 1 + 1 = m + k by omega, show m - 1 + 1 = m by omega,
    ← Nat.choose_symm (by omega : m - 1 ≤ m + k - 1), show m + k - 1 - (m - 1) = k by omega,
    ← Nat.multichoose_eq] at h
  linarith

private lemma mul_multichoose_add_eq {a r : ℕ} (ha : 0 < a) :
    a.multichoose r * (a + r) = (r + 1) * a.multichoose (r + 1) := by
  have h := Nat.add_one_mul_choose_eq (a + r - 1) r
  rw [show a + r - 1 + 1 = a + r by omega] at h
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show a + (r + 1) - 1 = a + r by omega]; linarith

private lemma multisetFactorial_single_add {X : Type*} {y : X} {a : ℕ} {ψ : X →₀ ℕ}
    (hψ : ψ y = 0) :
    multisetFactorial (Finsupp.single y a + ψ) = a.factorial * multisetFactorial ψ := by
  classical
  have hsub : (Finsupp.single y a + ψ).support ⊆ insert y ψ.support :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))) (Finset.subset_insert _ _))
  have hny : y ∉ ψ.support := fun h ↦ Finsupp.mem_support_iff.mp h hψ
  rw [multisetFactorial_eq_prod_of_support_subset hsub, Finset.prod_insert hny,
    multisetFactorial_apply]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, hψ, add_zero]
  congr 1; exact Finset.prod_congr rfl fun x hx ↦ by
    rw [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hx hny), zero_add]

private lemma multinomial_single_add {X : Type*} {y : X} {a : ℕ} {ψ : X →₀ ℕ} (hψ : ψ y = 0) :
    (Finsupp.single y a + ψ).multinomial = (a + ψ.degree).choose a * ψ.multinomial := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos a.factorial_pos (multisetFactorial_pos ψ)) ?_
  have h1 := multisetFactorial_mul_multinomial (Finsupp.single y a + ψ)
  have h2 := multisetFactorial_mul_multinomial ψ
  rw [multisetFactorial_single_add hψ, map_add, Finsupp.degree_single] at h1
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a ψ.degree)
  rw [Nat.add_sub_cancel_left] at hch
  calc a.factorial * multisetFactorial ψ * (Finsupp.single y a + ψ).multinomial
      = (a + ψ.degree).factorial := h1
    _ = a.factorial * multisetFactorial ψ * ((a + ψ.degree).choose a * ψ.multinomial) := by
        rw [← hch, ← h2]; ring

private lemma ennreal_ratio_split (num₁ num₂ den₁ den₂ m m_k c L w : ℕ)
    (hnum : num₁ * num₂ = m * c) (hden : den₁ * den₂ = m_k * L) :
    ((num₁ * w : ℕ) : ℝ≥0∞) / (den₁ : ℝ≥0∞) * ((num₂ : ℝ≥0∞) / (den₂ : ℝ≥0∞)) =
      ((m : ℝ≥0∞) / (m_k : ℝ≥0∞) * (c : ℝ≥0∞) / (L : ℝ≥0∞)) * (w : ℝ≥0∞) := by
  rw [ennreal_div_mul_div, show num₁ * w * num₂ = (num₁ * num₂) * w by ring, hnum, hden,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [div_eq_mul_inv]; ring

private lemma prod_erase_single_add {X : Type*} [DecidableEq X] (s : Finset X) (y : X)
    (hy : y ∈ s) (f : ℕ → ℕ → ℕ) (υ ψ : X →₀ ℕ) (a : ℕ) (hψ : ψ y = 0) :
    (∏ x ∈ s, f (υ x) ((Finsupp.single y a + ψ) x)) =
      f (υ y) a * ∏ x ∈ s.erase y, f ((υ - Finsupp.single y (υ y)) x) (ψ x) := by
  rw [← Finset.mul_prod_erase s _ hy]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, hψ, add_zero]
  congr 1; exact Finset.prod_congr rfl fun x hx ↦ by
    simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx)]

private lemma ennreal_factor_mul_nat (m m_k c L w : ℕ) :
    (m : ℝ≥0∞) / (m_k : ℝ≥0∞) * (c : ℝ≥0∞) / (L : ℝ≥0∞) * (w : ℝ≥0∞) =
      (m : ℝ≥0∞) / (m_k : ℝ≥0∞) * ((c * w : ℕ) : ℝ≥0∞) / (L : ℝ≥0∞) := by
  push_cast; simp only [div_eq_mul_inv]; ring

/-- Single-tube negative multinomial reduction: `negMultinomial ω (m|y⟩) (m + k)` equals both
`(m / (m + k)) * multinomialPMF (m + k) (binaryPMF (ω y) _) (m|0⟩ + k|1⟩)` and
`negBinomialPMF m (ω y) _ _ (m + k)`. -/
theorem singleTube_negMultinomial {X : Type*} [Fintype X] (y : X) {m : ℕ} (hm : 0 < m)
    (ω : PMF X) (hy0 : 0 < ω y) (k : ℕ) :
    negMultinomial ω (Finsupp.single y m) (m + k) =
      (m : ℝ≥0∞) / (m + k : ℝ≥0∞) *
        multinomialPMF (m + k) (binaryPMF (ω y) (PMF.coe_le_one ω y))
          (Finsupp.single 0 m + Finsupp.single 1 k) ∧
      negMultinomial ω (Finsupp.single y m) (m + k) =
        negBinomialPMF m (ω y) hy0 (PMF.coe_le_one ω y) (m + k) := by
  classical
  have hmk0 : m + k ≠ 0 := by omega
  rw [negMultinomial_def, ite_eq_right hmk0, Finsupp.support_single y hm.ne', Finset.sum_singleton,
    negDraws_single_eq_map y hm k, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ ψ ∈ drawsSupp (Finset.univ.erase y) k,
      multinomialPMF (m + k - 1) ω (Finsupp.single y (m - 1) + ψ) * ω y =
        (m.multichoose k : ℝ≥0∞) * ω y ^ m *
          ((ψ.multinomial : ℝ≥0∞) * ∏ x ∈ Finset.univ.erase y, ω x ^ ψ x) := by
    intro ψ hψ
    obtain ⟨hψs, hψd⟩ := mem_drawsSupp_iff.mp hψ
    have hψy : ψ y = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ (Finset.mem_erase.mp (hψs h)).1 rfl
    have hdeg_add : (Finsupp.single y (m - 1) + ψ).degree = m + k - 1 := by
      rw [map_add, Finsupp.degree_single, hψd]; omega
    have hmul_id : (Finsupp.single y (m - 1) + ψ).multinomial =
        m.multichoose k * ψ.multinomial := by
      rw [multinomial_single_add hψy, hψd, ← Nat.choose_symm (Nat.le_add_right (m - 1) k),
        Nat.add_sub_cancel_left, Nat.multichoose_eq, show m + k - 1 = m - 1 + k by omega]
    rw [multinomialPMF_apply_fintype (m + k - 1) ω hdeg_add, hmul_id,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
    have hpe : ∏ x ∈ Finset.univ.erase y, ω x ^ (Finsupp.single y (m - 1) + ψ) x =
        ∏ x ∈ Finset.univ.erase y, ω x ^ ψ x := Finset.prod_congr rfl fun x hx ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx), zero_add]
    have hpow : ω y ^ (m - 1) * ω y = ω y ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpe]; simp only [Finsupp.add_apply, Finsupp.single_eq_same, hψy, add_zero, Nat.cast_mul]
    rw [← hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← sum_drawsSupp_multinomial_mul_prod,
    sum_erase_eq_one_sub ω y]
  refine ⟨?_, by rw [negBinomialPMF_apply_add]⟩
  set φb : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
  have hmul_b : φb.multinomial = (m + k).choose m := by
    rw [multinomial_single_add (by simp : (Finsupp.single (1 : Fin 2) k) 0 = 0),
      Finsupp.degree_single, Finsupp.multinomial, Finsupp.sum_single_index rfl,
      Finsupp.prod_single_index (by simp), id_eq, Nat.div_self k.factorial_pos, mul_one]
  rw [multinomialPMF_apply_fintype (m + k) _ (by simp [φb]), hmul_b, Fin.prod_univ_two]
  simp only [φb, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero,
    zero_add, binaryPMF_zero, binaryPMF_one]
  have hcoef : (m.multichoose k : ℝ≥0∞) =
      (m : ℝ≥0∞) / (m + k : ℝ≥0∞) * ((m + k).choose m : ℝ≥0∞) := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm _ ((m + k).choose m : ℝ≥0∞), ← mul_assoc,
      ← Nat.cast_mul, mul_choose_eq_add_mul_multichoose m k hm, Nat.cast_mul, mul_assoc,
      ← Nat.cast_add, mul_comm (m.multichoose k : ℝ≥0∞), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hmk0) (ENNReal.natCast_ne_top _), one_mul]
  rw [hcoef]; ring

/-- Single-tube negative hypergeometric reduction: for `m ≤ υ y` and `m + k ≤ υ.degree`,
`negHypergeometric υ (m|y⟩) _ (m + k)` equals both
`(m / (m + k)) * hypergeometricPMF (m + k) (υ y |0⟩ + (υ.degree - υ y)|1⟩) _ (m|0⟩ + k|1⟩)` and
`(m / (m + k)) * ((υ y).choose m * (υ.degree - υ y).choose k) / (υ.degree.choose (m + k))`. -/
theorem singleTube_negHypergeometric {X : Type*} [Fintype X] (y : X) {m : ℕ} (hm : 0 < m)
    (υ : X →₀ ℕ) (hy : m ≤ υ y) (k : ℕ) (hmk : m + k ≤ υ.degree) :
    let hτ : Finsupp.single y m ≤ υ := Finsupp.single_le_iff.mpr hy
    let υ₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (υ y) + Finsupp.single 1 (υ.degree - υ y)
    let hbin : m + k ≤ υ₂.degree := by
      have hle : υ y ≤ υ.degree := Finsupp.le_degree y υ
      simp only [υ₂, map_add, Finsupp.degree_single]; omega
    negHypergeometric υ (Finsupp.single y m) hτ (m + k) =
      (m : ℝ≥0∞) / (m + k : ℝ≥0∞) *
        hypergeometricPMF (m + k) υ₂ hbin (Finsupp.single 0 m + Finsupp.single 1 k) ∧
      negHypergeometric υ (Finsupp.single y m) hτ (m + k) =
        (m : ℝ≥0∞) / (m + k : ℝ≥0∞) *
          (((υ y).choose m * (υ.degree - υ y).choose k : ℕ) : ℝ≥0∞) /
          (υ.degree.choose (m + k) : ℝ≥0∞) := by
  classical
  dsimp only
  set hτ : Finsupp.single y m ≤ υ := Finsupp.single_le_iff.mpr hy
  set υ₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (υ y) + Finsupp.single 1 (υ.degree - υ y)
  have hυy_le : υ y ≤ υ.degree := Finsupp.le_degree y υ
  have hbin_deg : υ₂.degree = υ.degree := by
    simp only [υ₂, map_add, Finsupp.degree_single]; omega
  have hdeg_km1 : m + k - 1 ≤ υ.degree := by omega
  rw [negHypergeometric_apply_pos υ (Finsupp.single y m) hτ (by omega) hdeg_km1,
    Finsupp.support_single y hm.ne', Finset.sum_singleton, negDraws_single_eq_map y hm k]
  set υ' : X →₀ ℕ := υ - Finsupp.single y (υ y)
  have hυ'_y : υ' y = 0 := by simp [υ']
  have hmap_filter : ((drawsSupp (Finset.univ.erase y) k).map
      ⟨fun ψ ↦ Finsupp.single y (m - 1) + ψ, add_right_injective _⟩).filter (· ≤ υ) =
      (drawsLeFinset k υ').map ⟨fun ψ ↦ Finsupp.single y (m - 1) + ψ, add_right_injective _⟩ := by
    rw [Finset.filter_map]; congr 1; ext ψ
    simp only [Finset.mem_filter, mem_drawsSupp_iff, mem_drawsLeFinset_iff, drawsLe_iff]
    refine ⟨fun ⟨⟨hs, hd⟩, hl⟩ ↦ ⟨hd, fun x ↦ ?_⟩, fun ⟨hd, hl⟩ ↦ ⟨⟨fun x hx ↦ ?_, hd⟩, fun x ↦ ?_⟩⟩
    · by_cases hx : x = y
      · rw [hx, hυ'_y, Finsupp.notMem_support_iff.mp fun h ↦ (Finset.mem_erase.mp (hs h)).1 rfl]
      · simpa [υ', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hx] using hl x
    · refine Finset.mem_erase.mpr ⟨fun hxy ↦ ?_, Finset.mem_univ x⟩
      have hly := hl y; rw [hυ'_y, Nat.le_zero] at hly
      exact (hxy ▸ Finsupp.mem_support_iff.mp hx) hly
    · by_cases hx : x = y
      · subst hx; have := hl x; rw [hυ'_y, Nat.le_zero] at this; simp [this]; omega
      · simpa [υ', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hx] using hl x
  rw [hmap_filter, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ ψ ∈ drawsLeFinset k υ',
      hypergeometricPMF (m + k - 1) υ hdeg_km1 (Finsupp.single y (m - 1) + ψ) *
        (((υ - (Finsupp.single y (m - 1) + ψ)) y : ℝ≥0∞) /
          ((υ - (Finsupp.single y (m - 1) + ψ)).degree : ℝ≥0∞)) =
      ((m : ℝ≥0∞) / (m + k : ℝ≥0∞) *
          ((υ y).choose m : ℝ≥0∞) / (υ.degree.choose (m + k) : ℝ≥0∞)) *
        (multisetChoose υ' ψ : ℝ≥0∞) := by
    intro ψ hψ
    obtain ⟨hψd, hψle⟩ := drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hψ)
    have hψy : ψ y = 0 := by have := hψle y; rw [hυ'_y, Nat.le_zero] at this; exact this
    set φ := Finsupp.single y (m - 1) + ψ
    have hφd : φ.degree = m + k - 1 := by rw [map_add, Finsupp.degree_single, hψd]; omega
    have hφle : φ ≤ υ := fun x ↦ by
      by_cases hx : x = y
      · rw [hx]; simp [φ, hψy]; omega
      · simpa [φ, υ', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hx] using hψle x
    have hmc_eq : multisetChoose υ φ = (υ y).choose (m - 1) * multisetChoose υ' ψ := by
      rw [multisetChoose_eq_prod_univ, multisetChoose_eq_prod_univ,
        prod_erase_single_add Finset.univ y (Finset.mem_univ y) Nat.choose υ ψ (m - 1) hψy,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y), hυ'_y, hψy, Nat.choose_self,
        one_mul]
    rw [hypergeometricPMF_apply, ite_eq_left hφd, hmc_eq,
      show (υ - φ) y = υ y - (m - 1) by simp [φ, hψy], degree_tsub_of_le hφle, hφd,
      ← Nat.cast_add m k]
    exact ennreal_ratio_split ((υ y).choose (m - 1)) (υ y - (m - 1))
      (υ.degree.choose (m + k - 1)) (υ.degree - (m + k - 1)) m (m + k)
      ((υ y).choose m) (υ.degree.choose (m + k)) (multisetChoose υ' ψ)
      (by rw [← Nat.choose_succ_right_eq (υ y) (m - 1), show m - 1 + 1 = m by omega]; ring)
      (by rw [← Nat.choose_succ_right_eq υ.degree (m + k - 1),
        show m + k - 1 + 1 = m + k by omega]; ring)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_drawsLeFinset_multisetChoose, degree_tsub_of_le (Finsupp.single_le_iff.mpr le_rfl),
    Finsupp.degree_single, ← Nat.cast_add m k, ennreal_factor_mul_nat]
  refine ⟨?_, rfl⟩
  set φ₂ : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
  have hmc₂ : multisetChoose υ₂ φ₂ = (υ y).choose m * (υ.degree - υ y).choose k := by
    rw [multisetChoose_eq_prod_univ, Fin.prod_univ_two]; simp [υ₂, φ₂]
  rw [hypergeometricPMF_apply, ite_eq_left (by simp [φ₂]), hmc₂, hbin_deg]
  simp only [div_eq_mul_inv]; ring

/-- Single-tube negative hypergeometric weights vanish when `υ.degree < m + k`. -/
theorem singleTube_negHypergeometric_of_degree_lt {X : Type*} [Fintype X] (y : X)
    (υ : X →₀ ℕ) {m : ℕ} (hy : m ≤ υ y) (k : ℕ) (hmk : υ.degree < m + k) :
    negHypergeometric υ (Finsupp.single y m) (Finsupp.single_le_iff.mpr hy) (m + k) = 0 :=
  negHypergeometric_eq_zero_of_degree_lt υ (Finsupp.single y m) (Finsupp.single_le_iff.mpr hy) hmk

/-- Single-tube negative Pólya reduction: for `υ ≠ 0` and `0 < υ y`,
`negPolya υ (m|y⟩) hυ (m + k)` equals both
`(m / (m + k)) * polyaPMF (m + k) (υ y |0⟩ + (υ.degree - υ y)|1⟩) _ (m|0⟩ + k|1⟩)` and
`(m / (m + k)) * ((υ y).multichoose m * (υ.degree - υ y).multichoose k) /
(υ.degree.multichoose (m + k))`. -/
theorem singleTube_negPolya {X : Type*} [Fintype X] (y : X) {m : ℕ} (hm : 0 < m)
    (υ : X →₀ ℕ) (hυ : υ ≠ 0) (hy : 0 < υ y) (k : ℕ) :
    let υ₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (υ y) + Finsupp.single 1 (υ.degree - υ y)
    let hυ₂ : υ₂ ≠ 0 := fun h0 ↦ by
      have h00 := DFunLike.congr_fun h0 0; simp [υ₂] at h00; omega
    negPolya υ (Finsupp.single y m) hυ (m + k) =
      (m : ℝ≥0∞) / (m + k : ℝ≥0∞) *
        polyaPMF (m + k) υ₂ hυ₂ (Finsupp.single 0 m + Finsupp.single 1 k) ∧
      negPolya υ (Finsupp.single y m) hυ (m + k) =
        (m : ℝ≥0∞) / (m + k : ℝ≥0∞) *
          (((υ y).multichoose m * (υ.degree - υ y).multichoose k : ℕ) : ℝ≥0∞) /
          (υ.degree.multichoose (m + k) : ℝ≥0∞) := by
  classical
  dsimp only
  set υ₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (υ y) + Finsupp.single 1 (υ.degree - υ y)
  have hυ₂ : υ₂ ≠ 0 := fun h0 ↦ by
    have h00 := DFunLike.congr_fun h0 0; simp [υ₂] at h00; omega
  have hbin_deg : υ₂.degree = υ.degree := by
    have hυy_le : υ y ≤ υ.degree := Finsupp.le_degree y υ
    simp only [υ₂, map_add, Finsupp.degree_single]; omega
  rw [negPolya_def, ite_eq_right (by omega), Finsupp.support_single y hm.ne', Finset.sum_singleton,
    negDraws_single_eq_map y hm k, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  set υ' : X →₀ ℕ := υ - Finsupp.single y (υ y)
  have hυ'_supp : υ'.support = υ.support.erase y := by
    ext x; rw [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.mem_support_iff]
    by_cases hx : x = y <;> simp [υ', hx, Finsupp.tsub_apply]
  rw [show (∑ ψ ∈ drawsSupp (Finset.univ.erase y) k, _) = ∑ ψ ∈ drawsSupp υ'.support k,
      polyaPMF (m + k - 1) υ hυ (Finsupp.single y (m - 1) + ψ) *
        flrnPMF (υ + (Finsupp.single y (m - 1) + ψ)) (add_ne_zero_of_left_ne_zero hυ _) y from by
    symm; refine Finset.sum_subset (fun ψ hψ ↦ ?_) (fun ψ hψ hnot ↦ ?_)
    · obtain ⟨hs, hd⟩ := mem_drawsSupp_iff.mp hψ
      exact mem_drawsSupp_iff.mpr
        ⟨hs.trans (hυ'_supp ▸ Finset.erase_subset_erase y (Finset.subset_univ _)), hd⟩
    · obtain ⟨hs, hd⟩ := mem_drawsSupp_iff.mp hψ
      obtain ⟨x, hxψ, hxu⟩ := Finset.not_subset.mp fun h ↦ hnot (mem_drawsSupp_iff.mpr ⟨h, hd⟩)
      have hxy : x ≠ y := fun h ↦ (Finset.mem_erase.mp (hs (h ▸ hxψ))).1 h
      have hυx0 : υ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hxu (hυ'_supp ▸ Finset.mem_erase.mpr ⟨hxy, h⟩)
      have hx_add : x ∈ (Finsupp.single y (m - 1) + ψ).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hxy, zero_add]
        exact Finsupp.mem_support_iff.mp hxψ
      rw [polyaPMF_apply, ite_eq_right fun h ↦ h.1 x hx_add hυx0, zero_mul]]
  have hterm : ∀ ψ ∈ drawsSupp υ'.support k,
      polyaPMF (m + k - 1) υ hυ (Finsupp.single y (m - 1) + ψ) *
        flrnPMF (υ + (Finsupp.single y (m - 1) + ψ)) (add_ne_zero_of_left_ne_zero hυ _) y =
      ((m : ℝ≥0∞) / (m + k : ℝ≥0∞) *
          ((υ y).multichoose m : ℝ≥0∞) / (υ.degree.multichoose (m + k) : ℝ≥0∞)) *
        (multisetMultichoose υ' ψ : ℝ≥0∞) := by
    intro ψ hψ
    obtain ⟨hψs, hψd⟩ := mem_drawsSupp_iff.mp hψ
    have hψy : ψ y = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ (Finset.mem_erase.mp (hυ'_supp ▸ hψs h)).1 rfl
    set φ := Finsupp.single y (m - 1) + ψ
    have hφd : φ.degree = m + k - 1 := by rw [map_add, Finsupp.degree_single, hψd]; omega
    have hφs : φ.support ⊆ υ.support := fun x hx ↦ by
      by_cases hxy : x = y
      · rw [hxy]; exact Finsupp.mem_support_iff.mpr hy.ne'
      · exact Finset.erase_subset y υ.support (hυ'_supp ▸ hψs (by
          rw [Finsupp.mem_support_iff] at hx ⊢; simpa [φ, Finsupp.single_eq_of_ne hxy] using hx))
    have hmc_eq : multisetMultichoose υ φ =
        (υ y).multichoose (m - 1) * multisetMultichoose υ' ψ := by
      rw [multisetMultichoose_def, multisetMultichoose_def, hυ'_supp]
      exact prod_erase_single_add υ.support y (Finsupp.mem_support_iff.mpr hy.ne')
        Nat.multichoose υ ψ (m - 1) hψy
    have hdeg_υ_pos : 0 < υ.degree :=
      Nat.pos_of_ne_zero fun h0 ↦ hυ ((Finsupp.degree_eq_zero_iff υ).mp h0)
    rw [polyaPMF_apply_of_mem_drawsSupp (mem_drawsSupp_iff.mpr ⟨hφs, hφd⟩),
      flrnPMF_apply, hmc_eq, show (υ + φ) y = υ y + (m - 1) by simp [φ, hψy],
      show (υ + φ).degree = υ.degree + (m + k - 1) by rw [map_add, hφd], ← Nat.cast_add m k]
    exact ennreal_ratio_split ((υ y).multichoose (m - 1)) (υ y + (m - 1))
      (υ.degree.multichoose (m + k - 1)) (υ.degree + (m + k - 1)) m (m + k)
      ((υ y).multichoose m) (υ.degree.multichoose (m + k)) (multisetMultichoose υ' ψ)
      (by simpa [show m - 1 + 1 = m by omega] using mul_multichoose_add_eq (r := m - 1) hy)
      (by simpa [show m + k - 1 + 1 = m + k by omega] using
        mul_multichoose_add_eq (r := m + k - 1) hdeg_υ_pos)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_drawsSupp_multisetMultichoose_any, degree_tsub_of_le (Finsupp.single_le_iff.mpr le_rfl),
    Finsupp.degree_single, ← Nat.cast_add m k, ennreal_factor_mul_nat]
  refine ⟨?_, rfl⟩
  set φ₂ : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
  by_cases hcond : φ₂.support ⊆ υ₂.support
  · have hmc₂ : multisetMultichoose υ₂ φ₂ =
        (υ y).multichoose m * (υ.degree - υ y).multichoose k := by
      rw [multisetMultichoose_def, Finset.prod_subset (Finset.subset_univ _) fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff.mp fun h ↦ hx (hcond h), Nat.multichoose_zero_right],
        Fin.prod_univ_two]
      simp [υ₂, φ₂]
    rw [polyaPMF_apply_of_mem_drawsSupp (mem_drawsSupp_iff.mpr ⟨hcond, by simp [φ₂]⟩), hmc₂,
      hbin_deg]; simp only [div_eq_mul_inv]; ring
  · have hk0 : k ≠ 0 := fun hk ↦ hcond fun i hi ↦ by
      fin_cases i
      · exact Finsupp.mem_support_iff.mpr (by simp [υ₂, hy.ne'])
      · simp [φ₂, hk] at hi
    have hdiff0 : υ.degree - υ y = 0 := by
      by_contra hne; apply hcond; intro i _
      fin_cases i <;> rw [Finsupp.mem_support_iff] <;> simp [υ₂, hy.ne', hne]
    rw [polyaPMF_apply_subset, ite_eq_right fun h ↦ hcond h.1, hdiff0]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp [Nat.multichoose_zero_succ]

end SingleTube

end

end Papers.arxiv_2110_02155
