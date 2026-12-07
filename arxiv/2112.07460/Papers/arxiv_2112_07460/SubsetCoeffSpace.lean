module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07460.Defs
public import PaperLib.Analysis.Normed.SeriesCoeffSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Subset Series Coefficient Spaces `Y(J)` (`arXiv:2112.07460v5`, §2.1)

This module formalizes the subset series coefficient Banach spaces `Y(J)` (`J ⊆ ℕ`) from Section 2.1
of Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`, `\label{proposition:Y_Banach}`,
`\label{def:Y(J)}`, `\label{normY2}`, `\label{coefficient:Hilbert}`):

1. **`SubsetSeriesCoeffSpace v J` (`\label{def:Y(J)}`, L893–905)**:
   scalar families `c : J → ℝ` whose zero-extended series `∑_{i ∈ J} c_i v_i` converges
   conditionally in `X`, equipped with Singer's partial-sum supremum norm, completeness for every
   `J : Set ℕ` (empty, finite, or infinite), continuous coordinate evaluations `evalCLM`, and
   continuous summation `sumCLM`.
2. **Enumerated isometry (`\label{normY2}`, Eq. 2.9)**:
   for an infinite subset `J = range u` (`StrictMono u`), `equivSeriesCoeffSpaceOfStrictMono`
   identifies `SubsetSeriesCoeffSpace v J` linearly isometrically with
   `NormedSpace.SeriesCoeffSpace (v ∘ u)`.
3. **Closed basis span & `ℓ^2(J, ℝ)` identifications**:
   - `equivClosedBasisSpan`: `SubsetSeriesCoeffSpace b J ≃L[ℝ] closedBasisSpan b J` for every
     Schauder basis `b` of a Banach space `F` and every `J ⊆ ℕ`.
   - `orthonormalEquivLpTwo` (Remark 2.19 `\label{coefficient:Hilbert}`): isometric identification
     `SubsetSeriesCoeffSpace v J ≃ₗᵢ[ℝ] lp (fun _ : J ↦ ℝ) 2` for orthonormal Hilbert families.
   - `equivLpTwo`, `coordProjCLM`, `restrictCLM`, and `besselianRestrictLpTwo` for Besselian /
     Hilbertian Schauder bases.

## Main declarations

- `Papers.«arxiv-2112.07460».zeroExtend`, `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace`,
  `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.evalCLM`,
  `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.sumCLM`.
- `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.equivSeriesCoeffSpaceOfStrictMono`,
  `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.equivClosedBasisSpan`,
  `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.orthonormalEquivLpTwo`.
- `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.equivLpTwo`,
  `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.coordProjCLM`,
  `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.restrictCLM`,
  `Papers.«arxiv-2112.07460».SubsetSeriesCoeffSpace.besselianRestrictLpTwo`.

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- `\label{proposition:Y_Banach}` (L880–891): `singer_seriesCoeffSpace_equiv`.
- `\label{def:Y(J)}` & `\label{normY2}` (L893–905): `SubsetSeriesCoeffSpace`,
  `SubsetSeriesCoeffSpace.instCompleteSpace`,
  `SubsetSeriesCoeffSpace.equivSeriesCoeffSpaceOfStrictMono`,
  `SubsetSeriesCoeffSpace.equivClosedBasisSpan`.
- `\label{coefficient:Hilbert}` (L914–929): `SubsetSeriesCoeffSpace.orthonormalEquivLpTwo`,
  `SubsetSeriesCoeffSpace.equivLpTwo`.

-/

@[expose] public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal NormedSpace.SeriesCoeffSpace Topology lp

/-! ### 1. Zero-Extension and Subset `ℓ^2(J, ℝ)` Isometry -/

/-- Zero-extension of a scalar family `c : J → ℝ` (`J : Set ℕ`) to `ℕ → ℝ`. -/
def zeroExtend (J : Set ℕ) (c : J → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : n ∈ J then c ⟨n, h⟩ else 0

@[simp]
theorem zeroExtend_of_mem {J : Set ℕ} (c : J → ℝ) {n : ℕ} (hn : n ∈ J) :
    zeroExtend J c n = c ⟨n, hn⟩ := by
  classical
  simp [zeroExtend, hn]

@[simp]
theorem zeroExtend_of_notMem {J : Set ℕ} (c : J → ℝ) {n : ℕ} (hn : n ∉ J) :
    zeroExtend J c n = 0 := by
  classical
  simp [zeroExtend, hn]

@[simp]
theorem zeroExtend_zero (J : Set ℕ) : zeroExtend J (0 : J → ℝ) = 0 := by
  ext n; by_cases hn : n ∈ J <;> simp [hn]

@[simp]
theorem zeroExtend_add (J : Set ℕ) (c₁ c₂ : J → ℝ) :
    zeroExtend J (c₁ + c₂) = zeroExtend J c₁ + zeroExtend J c₂ := by
  ext n; by_cases hn : n ∈ J <;> simp [hn]

@[simp]
theorem zeroExtend_neg (J : Set ℕ) (c : J → ℝ) :
    zeroExtend J (-c) = -zeroExtend J c := by
  ext n; by_cases hn : n ∈ J <;> simp [hn]

@[simp]
theorem zeroExtend_sub (J : Set ℕ) (c₁ c₂ : J → ℝ) :
    zeroExtend J (c₁ - c₂) = zeroExtend J c₁ - zeroExtend J c₂ := by
  ext n; by_cases hn : n ∈ J <;> simp [hn]

@[simp]
theorem zeroExtend_smul (J : Set ℕ) (r : ℝ) (c : J → ℝ) :
    zeroExtend J (r • c) = r • zeroExtend J c := by
  ext n; by_cases hn : n ∈ J <;> simp [hn]

lemma memℓp_two_zeroExtend {J : Set ℕ} (c : lp (fun _ : J ↦ ℝ) 2) :
    Memℓp (zeroExtend J c) 2 := by
  have hc : Summable (fun i : J ↦ (c i) ^ 2) := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.property
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hc' : Summable ((fun n : ℕ ↦ zeroExtend J c n ^ 2) ∘ Subtype.val) :=
    hc.congr fun i ↦ by simp [Function.comp_apply, i.2]
  refine (Subtype.val_injective.summable_iff (f := fun n : ℕ ↦ zeroExtend J c n ^ 2) ?_).mp hc'
  intro n hn
  have hnJ : n ∉ J := fun h ↦ hn ⟨⟨n, h⟩, rfl⟩
  simp [hnJ]

lemma memℓp_two_restrict (J : Set ℕ) (y : ℓ^2(ℕ, ℝ)) :
    Memℓp (fun i : J ↦ y i.1) 2 := by
  have hy : Summable (fun n : ℕ ↦ (y n) ^ 2) := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp y.property
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact hy.comp_injective Subtype.val_injective

/-- Zero-extension embeds `lp (fun _ : J ↦ ℝ) 2` linearly isometrically into `ℓ^2(ℕ, ℝ)` with image
`{ y : ℓ^2(ℕ, ℝ) | ∀ n ∉ J, y n = 0 }`. -/
def zeroExtendLpTwoIsometry (J : Set ℕ) : lp (fun _ : J ↦ ℝ) 2 →ₗᵢ[ℝ] ℓ^2(ℕ, ℝ) where
  toFun c := ⟨zeroExtend J c, memℓp_two_zeroExtend c⟩
  map_add' c₁ c₂ := by
    ext n; exact congrFun (zeroExtend_add J (c₁ : J → ℝ) (c₂ : J → ℝ)) n
  map_smul' r c := by
    ext n; simp
  norm_map' c := by
    change ‖(⟨zeroExtend J c, memℓp_two_zeroExtend c⟩ : ℓ^2(ℕ, ℝ))‖ = ‖c‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset (f := fun n : ℕ ↦ (zeroExtend J c n) ^ 2)
      (s := J) (fun n hn ↦ by by_contra hnot; exact hn (by simp [hnot]))]
    exact tsum_congr fun i ↦ by simp [i.2]

@[simp]
theorem zeroExtendLpTwoIsometry_apply (J : Set ℕ) (c : lp (fun _ : J ↦ ℝ) 2) (n : ℕ) :
    zeroExtendLpTwoIsometry J c n = zeroExtend J c n := rfl

/-- Restriction `ℓ^2(ℕ, ℝ) →L[ℝ] lp (fun _ : J ↦ ℝ) 2` of an `ℓ^2` sequence to `J : Set ℕ`. -/
def restrictLpTwoCLM (J : Set ℕ) : ℓ^2(ℕ, ℝ) →L[ℝ] lp (fun _ : J ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun i : J ↦ y i.1, memℓp_two_restrict J y⟩
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    1 fun y ↦ by
      rw [one_mul]
      change ‖(⟨fun i : J ↦ y i.1, memℓp_two_restrict J y⟩ : lp (fun _ : J ↦ ℝ) 2)‖ ≤ ‖y‖
      have hy : Summable (fun n : ℕ ↦ (y n) ^ 2) := by
        have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp y.property
        simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _)
        (tsum_comp_le_tsum_of_inj hy (fun _ ↦ sq_nonneg _) Subtype.val_injective) (by positivity)

@[simp]
theorem restrictLpTwoCLM_apply (J : Set ℕ) (y : ℓ^2(ℕ, ℝ)) (i : J) :
    restrictLpTwoCLM J y i = y i.1 := rfl

/-! ### 2. Subset Series Coefficient Space `Y(J)` (`\label{def:Y(J)}`) -/

/-- **Proposition 2.18 (`\label{proposition:Y_Banach}`, Singer Prop. 3.1, L880–891)**:
for a Schauder basis `b` of a Banach space `X`, Singer's series coefficient space
`NormedSpace.SeriesCoeffSpace b` is a Banach space topologically isomorphic to `X`. -/
def singer_seriesCoeffSpace_equiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (b : SchauderBasis ℝ X) :
    NormedSpace.SeriesCoeffSpace (b : ℕ → X) ≃L[ℝ] X :=
  NormedSpace.SeriesCoeffSpace.equivOfSchauderBasis b

/-- **Subset Series Coefficient Space `Y(J)` (`\label{def:Y(J)}`, Eq. 2.8–2.9)**:
scalar families `c : J → ℝ` (`J ⊆ ℕ`) whose zero-extended series `∑_{i ∈ J} c_i • v_i` converges
conditionally in `X`, equipped with Singer's partial-sum supremum norm. -/
@[ext]
structure SubsetSeriesCoeffSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : ℕ → X) (J : Set ℕ) where
  /-- Underlying `J`-indexed scalar sequence. -/
  toFun : J → ℝ
  /-- Conditional convergence of `∑_{i ∈ J} c_i • v_i` in `X`. -/
  summable_cond : ∃ x : X,
    HasSum (fun n ↦ zeroExtend J toFun n • v n) x (SummationFilter.conditional ℕ)

instance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X} {J : Set ℕ} :
    CoeFun (SubsetSeriesCoeffSpace v J) (fun _ ↦ J → ℝ) :=
  ⟨SubsetSeriesCoeffSpace.toFun⟩

namespace SubsetSeriesCoeffSpace

section AlgebraicAndNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X} {J : Set ℕ}

@[simp]
theorem coe_mk (f : J → ℝ)
    (hf : ∃ x : X, HasSum (fun n ↦ zeroExtend J f n • v n) x (SummationFilter.conditional ℕ)) :
    (⟨f, hf⟩ : SubsetSeriesCoeffSpace v J) = f := rfl

/-- Embedding of `SubsetSeriesCoeffSpace v J` into `NormedSpace.SeriesCoeffSpace v` by zero
extension outside `J`. -/
def toSeriesCoeffSpace (c : SubsetSeriesCoeffSpace v J) : NormedSpace.SeriesCoeffSpace v :=
  ⟨zeroExtend J c.toFun, c.summable_cond⟩

@[simp]
theorem toSeriesCoeffSpace_apply_mem (c : SubsetSeriesCoeffSpace v J) (i : J) :
    (c.toSeriesCoeffSpace : ℕ → ℝ) i.1 = c i :=
  zeroExtend_of_mem c.toFun i.2

theorem toSeriesCoeffSpace_apply_notMem (c : SubsetSeriesCoeffSpace v J) {n : ℕ} (hn : n ∉ J) :
    (c.toSeriesCoeffSpace : ℕ → ℝ) n = 0 :=
  zeroExtend_of_notMem c.toFun hn

theorem toSeriesCoeffSpace_injective :
    Injective (toSeriesCoeffSpace : SubsetSeriesCoeffSpace v J → NormedSpace.SeriesCoeffSpace v) :=
  fun c₁ c₂ h ↦ by
    ext i
    have hi := congrArg (fun a : NormedSpace.SeriesCoeffSpace v ↦ (a : ℕ → ℝ) i.1) h
    simpa [toSeriesCoeffSpace, i.2] using hi

/-- Zero element of `SubsetSeriesCoeffSpace v J`. -/
def zeroElem : SubsetSeriesCoeffSpace v J :=
  ⟨0, ⟨0, by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    simp [Function.comp_def]⟩⟩

/-- Pointwise sum in `SubsetSeriesCoeffSpace v J`. -/
def addElem (c₁ c₂ : SubsetSeriesCoeffSpace v J) : SubsetSeriesCoeffSpace v J :=
  ⟨c₁ + c₂, by
    obtain ⟨x₁, hx₁⟩ := c₁.summable_cond
    obtain ⟨x₂, hx₂⟩ := c₂.summable_cond
    exact ⟨x₁ + x₂, by simpa [zeroExtend_add, Pi.add_apply, add_smul] using hx₁.add hx₂⟩⟩

/-- Pointwise negation in `SubsetSeriesCoeffSpace v J`. -/
def negElem (c : SubsetSeriesCoeffSpace v J) : SubsetSeriesCoeffSpace v J :=
  ⟨-c, by
    obtain ⟨x, hx⟩ := c.summable_cond
    exact ⟨-x, by simpa [zeroExtend_neg, Pi.neg_apply, neg_smul] using hx.neg⟩⟩

/-- Pointwise difference in `SubsetSeriesCoeffSpace v J`. -/
def subElem (c₁ c₂ : SubsetSeriesCoeffSpace v J) : SubsetSeriesCoeffSpace v J :=
  ⟨c₁ - c₂, by
    obtain ⟨x₁, hx₁⟩ := c₁.summable_cond
    obtain ⟨x₂, hx₂⟩ := c₂.summable_cond
    exact ⟨x₁ - x₂, by simpa [zeroExtend_sub, Pi.sub_apply, sub_smul] using hx₁.sub hx₂⟩⟩

/-- Pointwise scalar multiplication in `SubsetSeriesCoeffSpace v J`. -/
def smulElem (r : ℝ) (c : SubsetSeriesCoeffSpace v J) : SubsetSeriesCoeffSpace v J :=
  ⟨r • c, by
    obtain ⟨x, hx⟩ := c.summable_cond
    exact ⟨r • x, by simpa [zeroExtend_smul, Pi.smul_apply, mul_smul] using hx.const_smul r⟩⟩

lemma sum_range_zeroExtend_eq_comp {u : ℕ → ℕ} (hu : StrictMono u) (hJ : range u = J)
    (c : J → ℝ) (N : ℕ) :
    let M := ((Finset.range N).filter fun k ↦ u k < N).card
    ∑ n ∈ Finset.range N, zeroExtend J c n • v n =
      ∑ k ∈ Finset.range M, c ⟨u k, hJ ▸ mem_range_self k⟩ • v (u k) := by
  classical
  let S := (Finset.range N).filter fun k ↦ u k < N
  have hS : S = Finset.range S.card := by
    have hdown : ∀ m n, n ∈ S → m < n → m ∈ S := fun m n hn hmn ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨hmn.trans hn.1, (hu hmn).trans hn.2⟩
    ext k; simp only [Finset.mem_range]; constructor
    · intro hk
      have hsub : Finset.range (k + 1) ⊆ S := fun m hm ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) with hlt | rfl
        · exact hdown m k hk hlt
        · exact hk
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
    · intro hk; by_contra hnot
      have hsub : S ⊆ Finset.range k := fun m hm ↦ by
        rw [Finset.mem_range]; by_contra hge
        rcases lt_or_eq_of_le (le_of_not_gt hge) with hlt | rfl
        · exact hnot (hdown k m hm hlt)
        · exact hnot hm
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
  change ∑ n ∈ Finset.range N, zeroExtend J c n • v n =
    ∑ k ∈ Finset.range S.card, c ⟨u k, hJ ▸ mem_range_self k⟩ • v (u k)
  rw [← hS, ← Finset.sum_subset (s₁ := (Finset.range N).filter (· ∈ J))
    (Finset.filter_subset _ _) (fun n hn hnot ↦ by
      have hnJ : n ∉ J := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      simp [hnJ])]
  symm
  refine Finset.sum_bij (fun k _ ↦ u k) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, hJ ▸ mem_range_self k⟩
  · intro k₁ _ k₂ _ h; exact hu.injective h
  · intro n hn
    obtain ⟨hnN, hnJ⟩ := Finset.mem_filter.mp hn
    rw [← hJ] at hnJ; obtain ⟨k, rfl⟩ := hnJ
    have hkN : k < N := (hu.id_le k).trans_lt (Finset.mem_range.mp hnN)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, Finset.mem_range.mp hnN⟩, rfl⟩
  · intro k _; simp [hJ ▸ mem_range_self k]

lemma filter_card_apply_strictMono {u : ℕ → ℕ} (hu : StrictMono u) (M : ℕ) :
    ((Finset.range (u M)).filter fun k ↦ u k < u M).card = M := by
  have heq : ((Finset.range (u M)).filter fun k ↦ u k < u M) = Finset.range M := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, hu.lt_iff_lt]
    exact ⟨fun h ↦ h.2, fun hk ↦ ⟨(hu.id_le k).trans_lt (hu hk), hk⟩⟩
  rw [heq, Finset.card_range]

private lemma tendsto_filter_card_atTop {u : ℕ → ℕ} (hu : StrictMono u) :
    Tendsto (fun N : ℕ ↦ ((Finset.range N).filter fun k ↦ u k < N).card) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; refine ⟨u M, fun N hN ↦ ?_⟩
  have hsub : Finset.range M ⊆ (Finset.range N).filter fun k ↦ u k < N := fun k hk ↦ by
    have huk : u k < N := (hu (Finset.mem_range.mp hk)).trans_le hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hu.id_le k).trans_lt huk), huk⟩
  simpa using Finset.card_le_card hsub

/-- Conditional summability of `zeroExtend J c n • v n` is equivalent to conditional summability
along a strictly increasing enumeration `u : ℕ → ℕ` with `range u = J`. -/
theorem hasSum_zeroExtend_iff_comp {u : ℕ → ℕ} (hu : StrictMono u) (hJ : range u = J)
    (c : J → ℝ) (x : X) :
    HasSum (fun n ↦ zeroExtend J c n • v n) x (SummationFilter.conditional ℕ) ↔
      HasSum (fun k ↦ c ⟨u k, hJ ▸ mem_range_self k⟩ • v (u k)) x
        (SummationFilter.conditional ℕ) := by
  simp only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  constructor
  · intro hx
    refine (hx.comp hu.tendsto_atTop).congr fun M ↦ ?_
    have hsum := sum_range_zeroExtend_eq_comp (v := v) hu hJ c (u M)
    simpa [Function.comp_def, filter_card_apply_strictMono hu M] using hsum
  · intro hx
    refine (hx.comp (tendsto_filter_card_atTop hu)).congr fun N ↦ ?_
    have hsum := sum_range_zeroExtend_eq_comp (v := v) hu hJ c N
    simpa [Function.comp_def] using hsum.symm

section Normed

variable [hv : Fact (∀ n, v n ≠ 0)]

instance : NormedAddCommGroup (SubsetSeriesCoeffSpace v J) where
  add := addElem
  zero := zeroElem
  neg := negElem
  sub := subElem
  nsmul n c := smulElem (n : ℝ) c
  nsmul_zero c := by ext i; change ((0 : ℕ) : ℝ) * c i = 0; simp
  nsmul_succ n c := by
    ext i; change (((n + 1 : ℕ) : ℝ) * c i) = (n : ℝ) * c i + c i; push_cast; ring
  zsmul n c := smulElem (n : ℝ) c
  zsmul_zero' c := by ext i; change ((0 : ℤ) : ℝ) * c i = 0; simp
  zsmul_succ' n c := by
    ext i
    change (((Int.ofNat n.succ : ℤ) : ℝ) * c i) = ((Int.ofNat n : ℤ) : ℝ) * c i + c i
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n c := by
    ext i
    change (((Int.negSucc n : ℤ) : ℝ) * c i) = -(((n.succ : ℕ) : ℝ) * c i)
    simp only [Int.cast_negSucc]; push_cast; ring
  add_assoc a b c := by ext i; exact add_assoc (a i) (b i) (c i)
  zero_add a := by ext i; exact zero_add (a i)
  add_zero a := by ext i; exact add_zero (a i)
  neg_add_cancel a := by ext i; exact neg_add_cancel (a i)
  add_comm a b := by ext i; exact add_comm (a i) (b i)
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg (a i) (b i)
  norm c := ‖c.toSeriesCoeffSpace‖
  dist a b := ‖(subElem a b).toSeriesCoeffSpace‖
  dist_self a := by
    have h : (subElem a a).toSeriesCoeffSpace = 0 := by ext n; simp [toSeriesCoeffSpace, subElem]
    rw [h, norm_zero]
  dist_comm a b := by
    have h : (subElem a b).toSeriesCoeffSpace = -(subElem b a).toSeriesCoeffSpace := by
      ext n; simp [toSeriesCoeffSpace, subElem]
    rw [h, norm_neg]
  dist_triangle a b c := by
    have h : (subElem a c).toSeriesCoeffSpace =
        (subElem a b).toSeriesCoeffSpace + (subElem b c).toSeriesCoeffSpace := by
      ext n; simp [toSeriesCoeffSpace, subElem]
    rw [h]; exact norm_add_le _ _
  eq_of_dist_eq_zero {a b} h := by
    have h0 : (subElem a b).toSeriesCoeffSpace = 0 := norm_eq_zero.mp h
    ext i
    have hi := congrArg (fun x : NormedSpace.SeriesCoeffSpace v ↦ (x : ℕ → ℝ) i.1) h0
    simpa [toSeriesCoeffSpace, subElem, i.2, sub_eq_zero] using hi
  dist_eq a b := by
    change ‖(subElem a b).toSeriesCoeffSpace‖ = ‖(addElem (negElem a) b).toSeriesCoeffSpace‖
    have h : (subElem a b).toSeriesCoeffSpace = -(addElem (negElem a) b).toSeriesCoeffSpace := by
      ext n
      rw [NormedSpace.SeriesCoeffSpace.coe_neg, Pi.neg_apply]
      by_cases hn : n ∈ J <;> simp [toSeriesCoeffSpace, subElem, addElem, negElem, hn]; ring
    rw [h, norm_neg]

@[simp] theorem coe_zero : ((0 : SubsetSeriesCoeffSpace v J) : J → ℝ) = 0 := rfl
@[simp] theorem coe_add (c₁ c₂ : SubsetSeriesCoeffSpace v J) :
    ((c₁ + c₂ : SubsetSeriesCoeffSpace v J) : J → ℝ) = c₁ + c₂ := rfl
@[simp] theorem coe_neg (c : SubsetSeriesCoeffSpace v J) :
    ((-c : SubsetSeriesCoeffSpace v J) : J → ℝ) = -c := rfl
@[simp] theorem coe_sub (c₁ c₂ : SubsetSeriesCoeffSpace v J) :
    ((c₁ - c₂ : SubsetSeriesCoeffSpace v J) : J → ℝ) = c₁ - c₂ := rfl

theorem norm_eq_toSeries (c : SubsetSeriesCoeffSpace v J) :
    ‖c‖ = ‖c.toSeriesCoeffSpace‖ := rfl

theorem norm_def (c : SubsetSeriesCoeffSpace v J) :
    ‖c‖ = ⨆ N : ℕ, ‖∑ n ∈ Finset.range N, zeroExtend J c n • v n‖ :=
  c.toSeriesCoeffSpace.norm_def

instance : NormedSpace ℝ (SubsetSeriesCoeffSpace v J) where
  smul := smulElem
  one_smul a := by ext i; exact one_smul ℝ (a i)
  mul_smul r s a := by ext i; exact mul_smul r s (a i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r a b := by ext i; exact smul_add r (a i) (b i)
  add_smul r s a := by ext i; exact add_smul r s (a i)
  zero_smul a := by ext i; exact zero_smul ℝ (a i)
  norm_smul_le r a := by
    have h : (smulElem r a).toSeriesCoeffSpace = r • a.toSeriesCoeffSpace := by
      ext n; simp [toSeriesCoeffSpace, smulElem]
    rw [norm_eq_toSeries, norm_eq_toSeries]
    change ‖(smulElem r a).toSeriesCoeffSpace‖ ≤ ‖r‖ * ‖a.toSeriesCoeffSpace‖
    rw [h, norm_smul]

@[simp] theorem coe_smul (r : ℝ) (c : SubsetSeriesCoeffSpace v J) :
    ((r • c : SubsetSeriesCoeffSpace v J) : J → ℝ) = r • c := rfl

/-- Linear isometric embedding of `SubsetSeriesCoeffSpace v J` into
`NormedSpace.SeriesCoeffSpace v`. -/
def toSeriesLinear : SubsetSeriesCoeffSpace v J →ₗ[ℝ] NormedSpace.SeriesCoeffSpace v where
  toFun := toSeriesCoeffSpace
  map_add' c₁ c₂ := by ext n; simp [toSeriesCoeffSpace]
  map_smul' r c := by ext n; simp [toSeriesCoeffSpace]

end Normed

/-- Continuous coordinate evaluation `a ↦ a n` on `NormedSpace.SeriesCoeffSpace v`. -/
def seriesCoordCLM (v : ℕ → X) [Fact (∀ n, v n ≠ 0)] (n : ℕ) :
    NormedSpace.SeriesCoeffSpace v →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ a n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (2 / ‖v n‖)
    (fun a ↦ by
      have hvn : 0 < ‖v n‖ := norm_pos_iff.mpr ((Fact.out : ∀ k, v k ≠ 0) n)
      have h := a.norm_term_le_two_mul_seriesNorm n
      rw [norm_smul, Real.norm_eq_abs, ← a.norm_eq_seriesNorm] at h
      change |a n| ≤ 2 / ‖v n‖ * ‖a‖
      rw [div_mul_eq_mul_div, le_div_iff₀ hvn]
      exact h)

@[simp]
theorem seriesCoordCLM_apply [Fact (∀ n, v n ≠ 0)] (n : ℕ) (a : NormedSpace.SeriesCoeffSpace v) :
    seriesCoordCLM v n a = a n := rfl

/-- Continuous coordinate evaluation `c ↦ c i` (`i ∈ J`) on `SubsetSeriesCoeffSpace v J`. -/
def evalCLM (v : ℕ → X) [Fact (∀ n, v n ≠ 0)] (J : Set ℕ) (i : J) :
    SubsetSeriesCoeffSpace v J →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ c i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖seriesCoordCLM v i.1‖
    (fun c ↦ by
      have h := (seriesCoordCLM v i.1).le_opNorm c.toSeriesCoeffSpace
      rw [seriesCoordCLM_apply, toSeriesCoeffSpace_apply_mem, ← norm_eq_toSeries] at h
      exact h)

@[simp, grind =]
theorem evalCLM_apply [Fact (∀ n, v n ≠ 0)] (i : J) (c : SubsetSeriesCoeffSpace v J) :
    evalCLM v J i c = c i := rfl

section NormedComplete

variable [hv : Fact (∀ n, v n ≠ 0)]

/-- **Completeness of `Y(J)`**: for every `J ⊆ ℕ` (empty, finite, or infinite),
`SubsetSeriesCoeffSpace v J` is a real Banach space whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (SubsetSeriesCoeffSpace v J) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hdist : ∀ a b : SubsetSeriesCoeffSpace v J,
      dist a.toSeriesCoeffSpace b.toSeriesCoeffSpace = dist a b := fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, norm_eq_toSeries]
    congr 1; ext n
    rw [NormedSpace.SeriesCoeffSpace.coe_sub, Pi.sub_apply]
    change a.toSeriesCoeffSpace n - b.toSeriesCoeffSpace n = (a - b).toSeriesCoeffSpace n
    by_cases hn : n ∈ J <;> simp [toSeriesCoeffSpace, hn]
  have hu' : CauchySeq (fun k ↦ (u k).toSeriesCoeffSpace) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨K, hK⟩ := hu ε hε
    exact ⟨K, fun j hj k hk ↦ (hdist (u j) (u k)).trans_lt (hK j hj k hk)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu'
  have ha_supp : ∀ n : ℕ, n ∉ J → a n = 0 := fun n hn ↦ by
    have ht : Tendsto (fun k ↦ seriesCoordCLM v n (u k).toSeriesCoeffSpace) atTop
        (𝓝 (seriesCoordCLM v n a)) :=
      ((seriesCoordCLM v n).continuous.tendsto a).comp ha
    have hzero : (fun k ↦ seriesCoordCLM v n (u k).toSeriesCoeffSpace) = fun _ ↦ 0 :=
      funext fun k ↦ by simp [(u k).toSeriesCoeffSpace_apply_notMem hn]
    rw [hzero] at ht
    simpa using tendsto_nhds_unique ht tendsto_const_nhds
  have hext : zeroExtend J (fun i : J ↦ a i.1) = (a : ℕ → ℝ) := by
    ext n; by_cases hn : n ∈ J
    · simp [hn]
    · simp [hn, ha_supp n hn]
  let c : SubsetSeriesCoeffSpace v J := ⟨fun i ↦ a i.1, hext.symm ▸ a.summable_cond⟩
  have hca : c.toSeriesCoeffSpace = a := by ext n; exact congrFun hext n
  refine ⟨c, ?_⟩
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε; obtain ⟨K, hK⟩ := ha ε hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk' := hK k hk
  rwa [← hca, hdist (u k) c] at hk'

/-- Continuous linear summation operator `SubsetSeriesCoeffSpace v J →L[ℝ] X`. -/
def sumCLM : SubsetSeriesCoeffSpace v J →L[ℝ] X :=
  (NormedSpace.SeriesCoeffSpace.sumCLM (v := v)).comp
    (toSeriesLinear.mkContinuous 1 fun c ↦ by rw [one_mul, norm_eq_toSeries]; rfl)

theorem hasSum_sumCLM (c : SubsetSeriesCoeffSpace v J) :
    HasSum (fun n ↦ zeroExtend J c n • v n) (sumCLM c) (SummationFilter.conditional ℕ) :=
  c.toSeriesCoeffSpace.hasSum_sumVal

/-- **Enumerated Isometry (`\label{normY2}`, Eq. 2.9)**:
for an infinite subset `J ⊆ ℕ` enumerated by `u : ℕ → ℕ` (`StrictMono u`, `range u = J`),
`SubsetSeriesCoeffSpace v J` is linearly isometric to `NormedSpace.SeriesCoeffSpace (v ∘ u)`. -/
def equivSeriesCoeffSpaceOfStrictMono {u : ℕ → ℕ} (hu : StrictMono u) (hJ : range u = J) :
    have : Fact (∀ k, (v ∘ u) k ≠ 0) := ⟨fun k ↦ (Fact.out : ∀ n, v n ≠ 0) (u k)⟩
    SubsetSeriesCoeffSpace v J ≃ₗᵢ[ℝ] NormedSpace.SeriesCoeffSpace (v ∘ u) := by
  let _ : Fact (∀ k, (v ∘ u) k ≠ 0) := ⟨fun k ↦ (Fact.out : ∀ n, v n ≠ 0) (u k)⟩
  let toLin : SubsetSeriesCoeffSpace v J →ₗ[ℝ] NormedSpace.SeriesCoeffSpace (v ∘ u) :=
    { toFun := fun c ↦
        ⟨fun k ↦ c ⟨u k, hJ ▸ mem_range_self k⟩, by
          obtain ⟨x, hx⟩ := c.summable_cond
          exact ⟨x, (hasSum_zeroExtend_iff_comp hu hJ c x).mp hx⟩⟩
      map_add' := fun c₁ c₂ ↦ by
        ext k
        rw [NormedSpace.SeriesCoeffSpace.coe_add, Pi.add_apply]
        rfl
      map_smul' := fun r c ↦ by
        ext k
        rw [RingHom.id_apply, NormedSpace.SeriesCoeffSpace.coe_smul, Pi.smul_apply]
        rfl }
  refine LinearIsometryEquiv.ofSurjective
    { toLinearMap := toLin
      norm_map' := fun c ↦ by
        refine le_antisymm ?_ ?_
        · rw [(toLin c).norm_eq_seriesNorm]
          refine ((toLin c).seriesNorm_le_iff (norm_nonneg c)).2 fun M ↦ ?_
          have hsum := sum_range_zeroExtend_eq_comp (v := v) hu hJ c (u M)
          rw [filter_card_apply_strictMono hu M] at hsum
          change ‖∑ k ∈ Finset.range M, c ⟨u k, hJ ▸ mem_range_self k⟩ • v (u k)‖ ≤ ‖c‖
          rw [← hsum, norm_eq_toSeries, c.toSeriesCoeffSpace.norm_eq_seriesNorm]
          exact c.toSeriesCoeffSpace.norm_partialSum_le_seriesNorm (u M)
        · rw [norm_def]
          refine ciSup_le fun N ↦ ?_
          have hsum := sum_range_zeroExtend_eq_comp (v := v) hu hJ c N
          rw [hsum, (toLin c).norm_eq_seriesNorm]
          exact (toLin c).norm_partialSum_le_seriesNorm _ }
    (fun a ↦ by
      let cFun : J → ℝ := fun j ↦
        let hj : j.1 ∈ range u := hJ ▸ j.2
        a hj.choose
      have hchoose : ∀ k : ℕ, cFun ⟨u k, hJ ▸ mem_range_self k⟩ = a k := fun k ↦ by
        dsimp [cFun]
        have hk : (hJ ▸ (hJ ▸ mem_range_self k : u k ∈ J) : u k ∈ range u).choose = k :=
          hu.injective (hJ ▸ (hJ ▸ mem_range_self k : u k ∈ J) : u k ∈ range u).choose_spec
        rw [hk]
      obtain ⟨x, hx⟩ := a.summable_cond
      have hfun : (fun k ↦ cFun ⟨u k, hJ ▸ mem_range_self k⟩ • v (u k)) =
          fun n ↦ a n • (v ∘ u) n := funext fun k ↦ by simp [hchoose k]
      have hx' : HasSum (fun k ↦ cFun ⟨u k, hJ ▸ mem_range_self k⟩ • v (u k)) x
          (SummationFilter.conditional ℕ) := hfun ▸ hx
      exact ⟨⟨cFun, ⟨x, (hasSum_zeroExtend_iff_comp hu hJ cFun x).mpr hx'⟩⟩,
        by ext k; exact hchoose k⟩)

end NormedComplete

end AlgebraicAndNormed

/-! ### 3. Topological Isomorphisms with `closedBasisSpan` and `ℓ^2(J, ℝ)` -/

/-- **Remark 2.19 (`\label{coefficient:Hilbert}`, L914–929)**:
if `v : ℕ → H` is an orthonormal sequence in a real Hilbert space `H`, then
`SubsetSeriesCoeffSpace v J` is linearly isometric to `lp (fun _ : J ↦ ℝ) 2` for every `J ⊆ ℕ`. -/
def orthonormalEquivLpTwo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v) [Fact (∀ n, v n ≠ 0)] (J : Set ℕ) :
    SubsetSeriesCoeffSpace v J ≃ₗᵢ[ℝ] lp (fun _ : J ↦ ℝ) 2 := by
  let e0 := NormedSpace.SeriesCoeffSpace.orthonormalEquivLpTwo hv
  let toLin : SubsetSeriesCoeffSpace v J →ₗ[ℝ] lp (fun _ : J ↦ ℝ) 2 :=
    { toFun := fun c ↦ restrictLpTwoCLM J (e0 (toSeriesLinear c))
      map_add' := fun c₁ c₂ ↦ by
        rw [map_add, map_add, map_add]
      map_smul' := fun r c ↦ by
        rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
  refine LinearIsometryEquiv.ofSurjective
    { toLinearMap := toLin
      norm_map' := fun c ↦ by
        have hext : zeroExtendLpTwoIsometry J (toLin c) = e0 c.toSeriesCoeffSpace := by
          ext n
          by_cases hn : n ∈ J
          · change zeroExtend J (restrictLpTwoCLM J (e0 c.toSeriesCoeffSpace)) n =
              e0 c.toSeriesCoeffSpace n
            rw [zeroExtend_of_mem _ hn, restrictLpTwoCLM_apply]
          · change zeroExtend J (restrictLpTwoCLM J (e0 c.toSeriesCoeffSpace)) n =
              e0 c.toSeriesCoeffSpace n
            rw [zeroExtend_of_notMem _ hn]
            have h1 := NormedSpace.SeriesCoeffSpace.orthonormalEquivLpTwo_apply hv
              c.toSeriesCoeffSpace n
            exact (h1.trans (c.toSeriesCoeffSpace_apply_notMem hn)).symm
        rw [← (zeroExtendLpTwoIsometry J).norm_map, hext, e0.norm_map, norm_eq_toSeries] }
    (fun y ↦ by
      let a := e0.symm (zeroExtendLpTwoIsometry J y)
      have ha : ∀ n : ℕ, (a : ℕ → ℝ) n = zeroExtend J y n := fun n ↦
        congrArg (fun z : ℓ^2(ℕ, ℝ) ↦ z n)
          (e0.apply_symm_apply (zeroExtendLpTwoIsometry J y))
      have hext : zeroExtend J (fun i : J ↦ y i) = (a : ℕ → ℝ) := funext fun n ↦ (ha n).symm
      let c : SubsetSeriesCoeffSpace v J := ⟨fun i ↦ y i, hext.symm ▸ a.summable_cond⟩
      refine ⟨c, ?_⟩
      ext i
      change restrictLpTwoCLM J (e0 c.toSeriesCoeffSpace) i = y i
      rw [restrictLpTwoCLM_apply]
      exact (NormedSpace.SeriesCoeffSpace.orthonormalEquivLpTwo_apply hv c.toSeriesCoeffSpace
        i.1).trans (zeroExtend_of_mem y i.2))

section BasisIdentifications

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Topological isomorphism `SubsetSeriesCoeffSpace b J ≃L[ℝ] closedBasisSpan b J` for every
Schauder basis `b` of a Banach space `X` and every subset `J ⊆ ℕ`. -/
def equivClosedBasisSpan (b : SchauderBasis ℝ X) (J : Set ℕ) :
    SubsetSeriesCoeffSpace (b : ℕ → X) J ≃L[ℝ] closedBasisSpan b J := by
  have : CompleteSpace (closedBasisSpan b J) := (isClosed_closedBasisSpan b J).completeSpace_coe
  have hmem : ∀ c : SubsetSeriesCoeffSpace (b : ℕ → X) J, sumCLM c ∈ closedBasisSpan b J := by
    intro c
    rw [mem_closedBasisSpan_iff]
    intro i hi
    rw [b.coord_eq_of_hasSum (hasSum_sumCLM c) i, zeroExtend_of_notMem _ hi]
  let T : SubsetSeriesCoeffSpace (b : ℕ → X) J →L[ℝ] closedBasisSpan b J :=
    (sumCLM (v := (b : ℕ → X)) (J := J)).codRestrict (closedBasisSpan b J) hmem
  refine ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr fun c₁ c₂ h ↦ ?_)
    (LinearMap.range_eq_top.mpr fun y ↦ ?_)
  · ext i
    have hval : sumCLM c₁ = sumCLM c₂ := congrArg Subtype.val h
    have h1 := b.coord_eq_of_hasSum (hasSum_sumCLM c₁) i.1
    have h2 := b.coord_eq_of_hasSum (hasSum_sumCLM c₂) i.1
    rw [zeroExtend_of_mem _ i.2] at h1 h2
    rw [← h1, ← h2, hval]
  · have hcoord := (mem_closedBasisSpan_iff b J y.1).mp y.2
    have hext : (fun n ↦ zeroExtend J (fun i : J ↦ b.coord i.1 y.1) n • b n) =
        fun n ↦ b.coord n y.1 • b n := by
      ext n
      by_cases hn : n ∈ J
      · simp [hn]
      · simp [hn, hcoord n hn]
    let c : SubsetSeriesCoeffSpace (b : ℕ → X) J :=
      ⟨fun i ↦ b.coord i.1 y.1, ⟨y.1, hext ▸ b.expansion y.1⟩⟩
    refine ⟨c, Subtype.ext ?_⟩
    exact (hasSum_sumCLM c).unique (hext ▸ b.expansion y.1)

@[simp]
theorem equivClosedBasisSpan_apply_coe (b : SchauderBasis ℝ X) (J : Set ℕ)
    (c : SubsetSeriesCoeffSpace (b : ℕ → X) J) :
    ((equivClosedBasisSpan b J c : closedBasisSpan b J) : X) = sumCLM c := rfl

@[simp]
theorem equivClosedBasisSpan_symm_apply (b : SchauderBasis ℝ X) (J : Set ℕ)
    (y : closedBasisSpan b J) (i : J) :
    (equivClosedBasisSpan b J).symm y i = b.coord i.1 (y : X) := by
  have h := hasSum_sumCLM ((equivClosedBasisSpan b J).symm y)
  have hval : sumCLM ((equivClosedBasisSpan b J).symm y) = (y : X) :=
    congrArg Subtype.val ((equivClosedBasisSpan b J).apply_symm_apply y)
  rw [hval] at h
  have hc := b.coord_eq_of_hasSum h i.1
  simpa [i.2] using hc.symm

/-- Continuous linear restriction `SubsetSeriesCoeffSpace b J₁ →L[ℝ] lp (fun _ : J₂ ↦ ℝ) 2`
for `J₂ ⊆ J₁` whenever `b` is a Besselian Schauder basis (requiring only `b.IsBesselian`). -/
def besselianRestrictLpTwo {b : SchauderBasis ℝ X} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ}
    (_hJ : J₂ ⊆ J₁) : SubsetSeriesCoeffSpace (b : ℕ → X) J₁ →L[ℝ] lp (fun _ : J₂ ↦ ℝ) 2 :=
  (restrictLpTwoCLM J₂).comp (hB.analysisCLM.comp (sumCLM (v := (b : ℕ → X)) (J := J₁)))

@[simp]
theorem besselianRestrictLpTwo_apply {b : SchauderBasis ℝ X} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ}
    (hJ : J₂ ⊆ J₁) (c : SubsetSeriesCoeffSpace (b : ℕ → X) J₁) (i : J₂) :
    besselianRestrictLpTwo hB hJ c i = c ⟨i.1, hJ i.2⟩ := by
  simp only [besselianRestrictLpTwo, ContinuousLinearMap.comp_apply, restrictLpTwoCLM_apply,
    SchauderBasis.IsBesselian.analysisCLM_apply]
  rw [b.coord_eq_of_hasSum (hasSum_sumCLM c) i.1, zeroExtend_of_mem _ (hJ i.2)]

/-- Topological isomorphism `SubsetSeriesCoeffSpace b J ≃L[ℝ] lp (fun _ : J ↦ ℝ) 2` when `b` is
both Besselian and Hilbertian. -/
def equivLpTwo {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian) (J : Set ℕ) :
    SubsetSeriesCoeffSpace (b : ℕ → X) J ≃L[ℝ] lp (fun _ : J ↦ ℝ) 2 := by
  let eF := SchauderBasis.equivLpTwo hB hH
  let T : SubsetSeriesCoeffSpace (b : ℕ → X) J →L[ℝ] lp (fun _ : J ↦ ℝ) 2 :=
    besselianRestrictLpTwo hB Subset.rfl
  refine ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr fun c₁ c₂ h ↦ ?_)
    (LinearMap.range_eq_top.mpr fun y ↦ ?_)
  · ext i
    have hi : T c₁ i = T c₂ i := congrArg (fun z : lp (fun _ : J ↦ ℝ) 2 ↦ z i) h
    simpa [T] using hi
  · let w0 : ℓ^2(ℕ, ℝ) := zeroExtendLpTwoIsometry J y
    let z : X := eF.symm w0
    have hz_mem : z ∈ closedBasisSpan b J := by
      rw [mem_closedBasisSpan_iff]
      intro n hn
      have hc : b.coord n z = w0 n := by
        rw [← SchauderBasis.equivLpTwo_apply hB hH z n]
        exact congrArg (fun w : ℓ^2(ℕ, ℝ) ↦ w n) (eF.apply_symm_apply w0)
      rw [hc]
      exact zeroExtend_of_notMem y hn
    let c := (equivClosedBasisSpan b J).symm ⟨z, hz_mem⟩
    refine ⟨c, ?_⟩
    ext i
    change besselianRestrictLpTwo hB Subset.rfl c i = y i
    rw [besselianRestrictLpTwo_apply, equivClosedBasisSpan_symm_apply]
    change b.coord i.1 z = y i
    rw [← SchauderBasis.equivLpTwo_apply hB hH z i.1]
    have h1 : eF z i.1 = w0 i.1 := congrArg (fun w : ℓ^2(ℕ, ℝ) ↦ w i.1) (eF.apply_symm_apply w0)
    exact h1.trans (zeroExtend_of_mem y i.2)

@[simp]
theorem equivLpTwo_apply {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    (J : Set ℕ) (c : SubsetSeriesCoeffSpace (b : ℕ → X) J) (i : J) :
    equivLpTwo hB hH J c i = c i :=
  besselianRestrictLpTwo_apply hB Subset.rfl c i

/-- Continuous linear coordinate projection `F →L[ℝ] SubsetSeriesCoeffSpace b J` sending
`y ↦ (b.coord i y)_{i ∈ J}` when `b` is Besselian and Hilbertian. -/
def coordProjCLM {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian) (J : Set ℕ) :
    X →L[ℝ] SubsetSeriesCoeffSpace (b : ℕ → X) J :=
  (equivLpTwo hB hH J).symm.toContinuousLinearMap.comp
    ((restrictLpTwoCLM J).comp hB.analysisCLM)

@[simp]
theorem coordProjCLM_apply {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    (J : Set ℕ) (y : X) (i : J) :
    coordProjCLM hB hH J y i = b.coord i.1 y := by
  have h := equivLpTwo_apply hB hH J (coordProjCLM hB hH J y) i
  rw [← h]
  simp [coordProjCLM, SchauderBasis.IsBesselian.analysisCLM_apply]

/-- Continuous linear restriction `SubsetSeriesCoeffSpace b J₁ →L[ℝ] SubsetSeriesCoeffSpace b J₂`
for `J₂ ⊆ J₁` when `b` is Besselian and Hilbertian. -/
def restrictCLM {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {J₁ J₂ : Set ℕ} (hJ : J₂ ⊆ J₁) :
    SubsetSeriesCoeffSpace (b : ℕ → X) J₁ →L[ℝ] SubsetSeriesCoeffSpace (b : ℕ → X) J₂ :=
  (equivLpTwo hB hH J₂).symm.toContinuousLinearMap.comp (besselianRestrictLpTwo hB hJ)

@[simp]
theorem restrictCLM_apply {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {J₁ J₂ : Set ℕ} (hJ : J₂ ⊆ J₁)
    (c : SubsetSeriesCoeffSpace (b : ℕ → X) J₁) (i : J₂) :
    restrictCLM hB hH hJ c i = c ⟨i.1, hJ i.2⟩ := by
  have h := equivLpTwo_apply hB hH J₂ (restrictCLM hB hH hJ c) i
  rw [← h]
  simp [restrictCLM]

/-- Whenever `G : E → X` is `C^n` on `U` and `b` is Besselian and Hilbertian, the `J`-coordinate
mapping `x ↦ coordProjCLM hB hH J (G x)` into `Y(J)` is `C^n` on `U`. -/
theorem contDiffOn_coordProjCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : SchauderBasis ℝ X} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    (J : Set ℕ) {n : WithTop ℕ∞} {G : E → X} {U : Set E} (hG : ContDiffOn ℝ n G U) :
    ContDiffOn ℝ n (fun x ↦ coordProjCLM hB hH J (G x)) U :=
  (coordProjCLM hB hH J).contDiff.comp_contDiffOn hG

end BasisIdentifications

end SubsetSeriesCoeffSpace

end

end Papers.arxiv_2112_07460
