module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867 (v4), https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2102_03867.CatalanAvoidance
public import Papers.arxiv_2102_03867.MaximalMatches

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Special Coefficients: Catalan Constant Terms and Leading Coefficients

Formalization of the constant-term, degree, and leading-coefficient results of Subsection 3.2 of
`arXiv:2102.03867v4` (`pmp.tex`, lines 572–664):
- Catalan constant terms (`MarkedPattern.coeff_zero_pmpGenPoly_of_size_eq_three`,
  `MarkedPattern.coeff_zero_pmpGenPoly_pmp123At1`);
- General degree and leading-coefficient theorem (`MarkedPattern.maximalPmpEquivPerm`,
  `MarkedPattern.coeff_sub_add_one_pmpGenPoly`, `MarkedPattern.natDegree_pmpGenPoly`,
  `MarkedPattern.degree_pmpGenPoly`, `MarkedPattern.natDegree_pmpGenPoly_of_lt`);
- Specialization to `\underline{1}23` (`pmpCount_pmp123At1_eq_sub_two_iff`,
  `MarkedPattern.natDegree_pmpGenPoly_pmp123At1`, `MarkedPattern.degree_pmpGenPoly_pmp123At1`,
  `MarkedPattern.coeff_sub_two_pmpGenPoly_pmp123At1`);
- Example `164\underline{3}52` on `Fin 9` (`pmpCount_pmp164352At4_eq_four_iff`).

## Source correspondence

- Constant term (`pmp.tex` line 574): `MarkedPattern.coeff_zero_pmpGenPoly_pmp123At1`,
  `MarkedPattern.coeff_zero_pmpGenPoly_of_size_eq_three`.
- Theorem 10 (`pmp.tex` lines 576–587): `pmpCount_pmp123At1_eq_sub_two_iff`,
  `MarkedPattern.natDegree_pmpGenPoly_pmp123At1`,
  `MarkedPattern.degree_pmpGenPoly_pmp123At1`,
  `MarkedPattern.coeff_sub_two_pmpGenPoly_pmp123At1`.
- Theorem 11 (`pmp.tex` lines 591–602, 643–663): `MarkedPattern.maximalPmpEquivPerm`,
  `MarkedPattern.coeff_sub_add_one_pmpGenPoly`, `MarkedPattern.natDegree_pmpGenPoly`,
  `MarkedPattern.degree_pmpGenPoly`, `MarkedPattern.natDegree_pmpGenPoly_of_lt`,
  `pmpCount_pmp164352At4_eq_four_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Catalan Constant Terms -/

namespace MarkedPattern

section ConstantTerm

/-- For every positional marked pattern `τ` of size `3` and every `n : ℕ`, the constant term of
`P_{n, τ}(x)` equals the `n`-th Catalan number `catalan n`. -/
theorem coeff_zero_pmpGenPoly_of_size_eq_three {τ : MarkedPattern} (hτ : τ.size = 3) (n : ℕ) :
    (τ.pmpGenPoly n).coeff 0 = catalan n := by
  rw [coeff_zero_pmpGenPoly]
  exact card_avoidsPattern_eq_catalan_of_size_eq_three
    (by simpa only [size_def] using hτ) n

/-- For every `n : ℕ`, the constant term of `P_{n, \underline{1}23}(x)` equals `catalan n`. -/
theorem coeff_zero_pmpGenPoly_pmp123At1 (n : ℕ) :
    (pmp123At1.pmpGenPoly n).coeff 0 = catalan n :=
  coeff_zero_pmpGenPoly_of_size_eq_three size_pmp123At1 n

end ConstantTerm

/-! ### 2. Theorem 11: Degree and Leading Coefficient of `P_{n, τ}(x)` -/

section Theorem11

/-- Canonical permutation on `Fin (n - τ.size + 1)` extracted from the middle segment
`[τ.mark.val, ..., n - τ.size + τ.mark.val]` of any permutation `σ : Equiv.Perm (Fin n)` attaining
the maximum number `n - τ.size + 1` of `τ`-matches. -/
noncomputable def maximalPmpToPermFun {n : ℕ} (τ : MarkedPattern) (hle : τ.size ≤ n)
    (σ : { σ : Equiv.Perm (Fin n) // pmpCount σ τ = n - τ.size + 1 }) :
    Equiv.Perm (Fin (n - τ.size + 1)) :=
  let v : ℕ := (τ.pattern.perm τ.mark).val
  have hsz := size_def τ
  have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  have hv_lt : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
  have himg : (outerPositions n τ).image σ.1 = outerValues n τ :=
    ((pmpCount_eq_sub_add_one_iff σ.1 τ hle).mp σ.2).1
  have hmid_img : ∀ j : Fin (n - τ.size + 1),
      v ≤ (σ.1 ⟨τ.mark.val + j.val, by have := j.isLt; omega⟩).val ∧
        (σ.1 ⟨τ.mark.val + j.val, by have := j.isLt; omega⟩).val ≤ n - τ.size + v := fun j ↦ by
    have hpos : (⟨τ.mark.val + j.val, by have := j.isLt; omega⟩ : Fin n) ∉ outerPositions n τ := by
      rw [mem_outerPositions]; dsimp; have := j.isLt; omega
    have hval : σ.1 ⟨τ.mark.val + j.val, by have := j.isLt; omega⟩ ∉ outerValues n τ := by
      rw [← himg]; intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, hxeq⟩
      exact hpos (σ.1.injective hxeq ▸ hx)
    rw [mem_outerValues] at hval; change ¬ (_ < v ∨ n - τ.size + v < _) at hval; omega
  have hmid_inj : ∀ j₁ j₂ : Fin (n - τ.size + 1),
      (σ.1 ⟨τ.mark.val + j₁.val, by have := j₁.isLt; omega⟩).val - v =
        (σ.1 ⟨τ.mark.val + j₂.val, by have := j₂.isLt; omega⟩).val - v →
        j₁ = j₂ := fun j₁ j₂ h ↦ by
    have h1 := (hmid_img j₁).1; have h2 := (hmid_img j₂).1
    have heqv : (σ.1 ⟨τ.mark.val + j₁.val, by have := j₁.isLt; omega⟩).val =
        (σ.1 ⟨τ.mark.val + j₂.val, by have := j₂.isLt; omega⟩).val := by omega
    have harg := congrArg Fin.val (σ.1.injective (Fin.ext heqv)); dsimp at harg
    exact Fin.ext (by omega)
  Equiv.ofBijective
    (fun j : Fin (n - τ.size + 1) ↦
      ⟨(σ.1 ⟨τ.mark.val + j.val, by have := j.isLt; omega⟩).val - v, by
        have h1 := (hmid_img j).1; have h2 := (hmid_img j).2; omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun j₁ j₂ heq ↦ hmid_inj j₁ j₂ (Fin.mk.inj heq), rfl⟩)

private lemma maximalPmpToPermFun_val {n : ℕ} (τ : MarkedPattern) (hle : τ.size ≤ n)
    (σ : { σ : Equiv.Perm (Fin n) // pmpCount σ τ = n - τ.size + 1 })
    (j : Fin (n - τ.size + 1)) :
    (maximalPmpToPermFun τ hle σ j).val =
      (σ.1 ⟨τ.mark.val + j.val, by
        have hsz := size_def τ; have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
        have := j.isLt; omega⟩).val - (τ.pattern.perm τ.mark).val := by
  dsimp only [maximalPmpToPermFun]
  rw [Equiv.ofBijective_apply]

/-- Rank of `r` among `deletedMarkWord τ` as a finite index in `Fin (τ.size - 1)`. -/
def rankDelFun (τ : MarkedPattern) (r : Fin (τ.size - 1)) : Fin (τ.size - 1) :=
  ⟨(wordReduction τ.deletedMarkWord)[r.val]'(by
      rw [length_wordReduction, length_deletedMarkWord]; exact r.isLt),
    by
      have hlen : τ.deletedMarkWord.length = τ.size - 1 := length_deletedMarkWord τ
      have hlt := getElem_wordReduction_lt_length τ.deletedMarkWord
        (by rw [hlen]; exact r.isLt)
      omega⟩

theorem rankDelFun_lt_iff (τ : MarkedPattern) (a b : Fin (τ.size - 1)) :
    rankDelFun τ a < rankDelFun τ b ↔
      τ.pattern.perm (delMarkIdx τ a) < τ.pattern.perm (delMarkIdx τ b) := by
  have ha : a.val < τ.deletedMarkWord.length := by rw [length_deletedMarkWord]; exact a.isLt
  have hb : b.val < τ.deletedMarkWord.length := by rw [length_deletedMarkWord]; exact b.isLt
  rw [← getElem_deletedMarkWord τ a, ← getElem_deletedMarkWord τ b,
    ← getElem_wordReduction_lt_iff _ ha hb]
  rfl

theorem rankDelFun_injective (τ : MarkedPattern) : Function.Injective (rankDelFun τ) := by
  intro a b hab
  have h1 : ¬ rankDelFun τ a < rankDelFun τ b := hab ▸ lt_irrefl _
  have h2 : ¬ rankDelFun τ b < rankDelFun τ a := hab ▸ lt_irrefl _
  rw [rankDelFun_lt_iff] at h1 h2
  have heq := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  exact (delMarkIdx_strictMono τ).injective (τ.pattern.perm.injective heq)

/-- Canonical permutation `Equiv.Perm (Fin n)` built from `π : Equiv.Perm (Fin (n - τ.size + 1))`
by placing `deletedMarkWord τ` on `outerPositions n τ` (mapping onto `outerValues n τ`) and
shifting `π` into the middle block `[τ.mark.val, ..., n - τ.size + τ.mark.val]`. -/
noncomputable def permToMaximalPmpFun {n : ℕ} (τ : MarkedPattern) (hle : τ.size ≤ n)
    (π : Equiv.Perm (Fin (n - τ.size + 1))) : Equiv.Perm (Fin n) := by
  let v : ℕ := (τ.pattern.perm τ.mark).val
  have hsz := size_def τ
  have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
  have hv_lt : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
  let oVals : Finset (Fin n) := outerValues n τ
  have hoVals_card : oVals.card = τ.size - 1 := card_outerValues hle
  let f : Fin n → Fin n := fun i ↦
    if h1 : i.val < τ.mark.val then
      oVals.orderEmbOfFin hoVals_card (rankDelFun τ ⟨i.val, by omega⟩)
    else if h2 : i.val ≤ n - τ.size + τ.mark.val then
      ⟨v + (π ⟨i.val - τ.mark.val, by omega⟩).val, by
        have hlt := (π ⟨i.val - τ.mark.val, by omega⟩).isLt; omega⟩
    else
      oVals.orderEmbOfFin hoVals_card (rankDelFun τ ⟨i.val - (n - τ.size + 1), by
        have hi := i.isLt; omega⟩)
  refine Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j hij ↦ ?_, rfl⟩)
  dsimp only [f] at hij
  have ho_mem : ∀ k, oVals.orderEmbOfFin hoVals_card k ∈ oVals := fun k ↦
    Finset.orderEmbOfFin_mem oVals hoVals_card k
  by_cases hi1 : i.val < τ.mark.val <;> by_cases hj1 : j.val < τ.mark.val
  · simp only [hi1, hj1, ↓reduceDIte] at hij
    exact Fin.ext (Fin.mk.inj
      (rankDelFun_injective τ ((oVals.orderEmbOfFin hoVals_card).injective hij)))
  · by_cases hj2 : j.val ≤ n - τ.size + τ.mark.val
    · simp only [hi1, hj1, hj2, ↓reduceDIte] at hij
      have hm := ho_mem (rankDelFun τ ⟨i.val, by omega⟩)
      rw [hij] at hm; simp only [oVals, mem_outerValues] at hm
      have hlt := (π ⟨j.val - τ.mark.val, by omega⟩).isLt; rcases hm with h | h <;> omega
    · simp only [hi1, hj1, hj2, ↓reduceDIte] at hij
      have hv := Fin.mk.inj
        (rankDelFun_injective τ ((oVals.orderEmbOfFin hoVals_card).injective hij))
      omega
  · by_cases hi2 : i.val ≤ n - τ.size + τ.mark.val
    · simp only [hi1, hi2, hj1, ↓reduceDIte] at hij
      have hm := ho_mem (rankDelFun τ ⟨j.val, by omega⟩)
      rw [← hij] at hm; simp only [oVals, mem_outerValues] at hm
      have hlt := (π ⟨i.val - τ.mark.val, by omega⟩).isLt; rcases hm with h | h <;> omega
    · simp only [hi1, hi2, hj1, ↓reduceDIte] at hij
      have hv := Fin.mk.inj
        (rankDelFun_injective τ ((oVals.orderEmbOfFin hoVals_card).injective hij))
      omega
  · by_cases hi2 : i.val ≤ n - τ.size + τ.mark.val <;>
      by_cases hj2 : j.val ≤ n - τ.size + τ.mark.val
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
      have hπ : π ⟨i.val - τ.mark.val, by omega⟩ = π ⟨j.val - τ.mark.val, by omega⟩ :=
        Fin.ext (by have := Fin.mk.inj hij; omega)
      have hinj := Fin.mk.inj (π.injective hπ); exact Fin.ext (by omega)
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
      have hm := ho_mem (rankDelFun τ ⟨j.val - (n - τ.size + 1), by have := j.isLt; omega⟩)
      rw [← hij] at hm; simp only [oVals, mem_outerValues] at hm
      have hlt := (π ⟨i.val - τ.mark.val, by omega⟩).isLt; rcases hm with h | h <;> omega
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
      have hm := ho_mem (rankDelFun τ ⟨i.val - (n - τ.size + 1), by have := i.isLt; omega⟩)
      rw [hij] at hm; simp only [oVals, mem_outerValues] at hm
      have hlt := (π ⟨j.val - τ.mark.val, by omega⟩).isLt; rcases hm with h | h <;> omega
    · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
      have hv := Fin.mk.inj
        (rankDelFun_injective τ ((oVals.orderEmbOfFin hoVals_card).injective hij))
      exact Fin.ext (by omega)

/-- For `τ.size ≤ n`, permutations `σ : Equiv.Perm (Fin n)` with maximal `τ`-match count
`n - τ.size + 1` are in bijection with `Equiv.Perm (Fin (n - τ.size + 1))`. -/
noncomputable def maximalPmpEquivPerm (τ : MarkedPattern) {n : ℕ} (hle : τ.size ≤ n) :
    { σ : Equiv.Perm (Fin n) // pmpCount σ τ = n - τ.size + 1 } ≃
      Equiv.Perm (Fin (n - τ.size + 1)) where
  toFun := maximalPmpToPermFun τ hle
  invFun π := ⟨permToMaximalPmpFun τ hle π, by
    rw [pmpCount_eq_sub_add_one_iff _ _ hle]
    let v := (τ.pattern.perm τ.mark).val
    have hsz := size_def τ
    have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
    let oVals : Finset (Fin n) := outerValues n τ
    have hoVals_card : oVals.card = τ.size - 1 := card_outerValues hle
    have hperm_at_outer : ∀ r : Fin (τ.size - 1),
        permToMaximalPmpFun τ hle π (outerPosMap n τ hle r) =
          oVals.orderEmbOfFin hoVals_card (rankDelFun τ r) := fun r ↦ by
      dsimp only [permToMaximalPmpFun]
      have hv_pos := outerPosMap_val τ hle r
      by_cases hr : r.val < τ.mark.val
      · have h1 : (outerPosMap n τ hle r).val < τ.mark.val := by rw [hv_pos]; simp [hr]
        simp only [Equiv.ofBijective_apply, h1, ↓reduceDIte]
        congr 2; exact Fin.ext (by rw [hv_pos]; simp [hr])
      · have h1 : ¬ (outerPosMap n τ hle r).val < τ.mark.val := by
          rw [hv_pos]; simp [hr]; omega
        have h2 : ¬ (outerPosMap n τ hle r).val ≤ n - τ.size + τ.mark.val := by
          rw [hv_pos]; simp [hr]; omega
        simp only [Equiv.ofBijective_apply, h1, h2, ↓reduceDIte]
        congr 2; refine Fin.ext ?_
        change (outerPosMap n τ hle r).val - (n - τ.size + 1) = r.val
        rw [hv_pos]; simp [hr]
    have himg : (outerPositions n τ).image (permToMaximalPmpFun τ hle π) = outerValues n τ := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        rw [← toFinset_outerPositionsList, List.mem_toFinset, List.mem_iff_getElem] at hi
        rcases hi with ⟨k, hk, rfl⟩
        let r : Fin (τ.size - 1) := ⟨k, by rwa [← length_outerPositionsList hle]⟩
        change permToMaximalPmpFun τ hle π (outerPosMap n τ hle r) ∈ oVals
        rw [hperm_at_outer r]; exact Finset.orderEmbOfFin_mem oVals hoVals_card _
      · rw [Finset.card_image_of_injective _ (permToMaximalPmpFun τ hle π).injective,
          card_outerPositions hle, card_outerValues hle]
    refine ⟨himg, wordReduction_outerPermWord_eq_of_iso hle fun a b ↦ ?_⟩
    rw [hperm_at_outer a, hperm_at_outer b, (oVals.orderEmbOfFin hoVals_card).lt_iff_lt,
      rankDelFun_lt_iff]⟩
  left_inv σ := by
    ext i
    have hsz := size_def τ; have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
    let v := (τ.pattern.perm τ.mark).val
    have hv_lt : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
    have hpair := (pmpCount_eq_sub_add_one_iff σ.1 τ hle).mp σ.2
    have hlt_iso := outer_iso_of_wordReduction_eq hle hpair.2
    let oVals : Finset (Fin n) := outerValues n τ
    have hoVals_card : oVals.card = τ.size - 1 := card_outerValues hle
    let rankDelEquiv : Equiv.Perm (Fin (τ.size - 1)) :=
      Equiv.ofBijective (rankDelFun τ)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rankDelFun_injective τ, rfl⟩)
    have houter_eq : ∀ r : Fin (τ.size - 1),
        oVals.orderEmbOfFin hoVals_card (rankDelFun τ r) =
          σ.1 (outerPosMap n τ hle r) := fun r ↦ by
      have hg_sm : StrictMono (fun t ↦
          σ.1 (outerPosMap n τ hle (rankDelEquiv.symm t))) := fun a b hab ↦ by
        rw [hlt_iso, ← rankDelFun_lt_iff]
        change rankDelEquiv (rankDelEquiv.symm a) < rankDelEquiv (rankDelEquiv.symm b)
        simpa using hab
      have hg_mem : ∀ t : Fin (τ.size - 1),
          σ.1 (outerPosMap n τ hle (rankDelEquiv.symm t)) ∈ oVals := fun t ↦ by
        dsimp only [oVals]
        rw [← hpair.1]; refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
        rw [← toFinset_outerPositionsList, List.mem_toFinset]; exact List.getElem_mem _
      have hg_eq : (fun t ↦ σ.1 (outerPosMap n τ hle (rankDelEquiv.symm t))) =
          ⇑(oVals.orderEmbOfFin hoVals_card) :=
        Finset.orderEmbOfFin_unique hoVals_card hg_mem hg_sm
      have hres := congrFun hg_eq (rankDelFun τ r)
      have hinv : rankDelEquiv.symm (rankDelFun τ r) = r := rankDelEquiv.symm_apply_apply r
      simpa only [hinv] using hres.symm
    dsimp only [permToMaximalPmpFun]
    rw [Equiv.ofBijective_apply]
    by_cases hi1 : i.val < τ.mark.val
    · simp only [hi1, ↓reduceDIte]
      have hval := houter_eq ⟨i.val, by omega⟩
      have hpos : outerPosMap n τ hle ⟨i.val, by omega⟩ = i :=
        Fin.ext (by rw [outerPosMap_val]; simp [hi1])
      rw [hpos] at hval; exact congrArg Fin.val hval
    · by_cases hi2 : i.val ≤ n - τ.size + τ.mark.val
      · simp only [hi1, hi2, ↓reduceDIte]
        have hpos : i ∉ outerPositions n τ := by rw [mem_outerPositions]; omega
        have hval : σ.1 i ∉ outerValues n τ := by
          rw [← hpair.1]; intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, hxeq⟩
          exact hpos (σ.1.injective hxeq ▸ hx)
        rw [mem_outerValues] at hval; change ¬ (_ < v ∨ n - τ.size + v < _) at hval
        rw [Fin.val_mk, maximalPmpToPermFun_val]
        have h1 : v ≤ (σ.1 i).val := by omega
        have h2 : i.val = τ.mark.val + (i.val - τ.mark.val) := by omega
        have hieq : (⟨τ.mark.val + (i.val - τ.mark.val), by omega⟩ : Fin n) = i := Fin.ext h2.symm
        change v + ((σ.1 ⟨τ.mark.val + (i.val - τ.mark.val), _⟩).val - v) = (σ.1 i).val
        rw [hieq]; omega
      · simp only [hi1, hi2, ↓reduceDIte]
        have hi_lt := i.isLt
        have hval := houter_eq ⟨i.val - (n - τ.size + 1), by omega⟩
        have hpos : outerPosMap n τ hle ⟨i.val - (n - τ.size + 1), by omega⟩ = i :=
          Fin.ext (by
            rw [outerPosMap_val]
            simp [show ¬ i.val - (n - τ.size + 1) < τ.mark.val by omega]; omega)
        rw [hpos] at hval; exact congrArg Fin.val hval
  right_inv π := by
    ext j
    have hsz := size_def τ; have hm_lt : τ.mark.val < τ.size := by rw [hsz]; exact τ.mark.isLt
    let v := (τ.pattern.perm τ.mark).val
    have hv_lt : v < τ.size := by rw [hsz]; exact (τ.pattern.perm τ.mark).isLt
    rw [maximalPmpToPermFun_val]
    dsimp only [permToMaximalPmpFun]
    rw [Equiv.ofBijective_apply]
    have h1 : ¬ τ.mark.val + j.val < τ.mark.val := by omega
    have h2 : τ.mark.val + j.val ≤ n - τ.size + τ.mark.val := by have := j.isLt; omega
    simp only [h1, h2, ↓reduceDIte]
    have hj_eq : (⟨τ.mark.val + j.val - τ.mark.val, by have := j.isLt; omega⟩ :
        Fin (n - τ.size + 1)) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    change (v + (π ⟨τ.mark.val + j.val - τ.mark.val, _⟩).val) - v = (π j).val
    rw [hj_eq]; exact Nat.add_sub_cancel_left v _

/-- For any positional marked pattern `τ` and `n ≥ τ.size`,
`[x^{n - τ.size + 1}] P_{n, τ}(x) = (n - τ.size + 1)!`. -/
theorem coeff_sub_add_one_pmpGenPoly (τ : MarkedPattern) {n : ℕ} (hle : τ.size ≤ n) :
    (τ.pmpGenPoly n).coeff (n - τ.size + 1) = (n - τ.size + 1).factorial := by
  rw [coeff_pmpGenPoly]
  have heq :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ pmpCount σ τ = n - τ.size + 1)).card =
        Fintype.card { σ : Equiv.Perm (Fin n) // pmpCount σ τ = n - τ.size + 1 } :=
    (Fintype.card_subtype _).symm
  rw [heq, Fintype.card_congr (maximalPmpEquivPerm τ hle), Fintype.card_perm, Fintype.card_fin]

/-- For `τ.size ≤ n`, `natDegree (P_{n, τ}(x)) = n - τ.size + 1`. -/
theorem natDegree_pmpGenPoly (τ : MarkedPattern) {n : ℕ} (hle : τ.size ≤ n) :
    (τ.pmpGenPoly n).natDegree = n - τ.size + 1 := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
    rw [coeff_sub_add_one_pmpGenPoly τ hle]; exact Nat.factorial_ne_zero _))
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_pmpGenPoly, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  have := pmpCount_le_sub_add_one σ τ hle; omega

/-- For `τ.size ≤ n`, `degree (P_{n, τ}(x)) = (n - τ.size + 1 : ℕ)`. -/
theorem degree_pmpGenPoly (τ : MarkedPattern) {n : ℕ} (hle : τ.size ≤ n) :
    (τ.pmpGenPoly n).degree = ((n - τ.size + 1 : ℕ) : WithBot ℕ) := by
  have hne : τ.pmpGenPoly n ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℕ ↦ p.coeff (n - τ.size + 1)) h0
    rw [coeff_sub_add_one_pmpGenPoly τ hle, Polynomial.coeff_zero] at hc
    exact Nat.factorial_ne_zero _ hc
  rw [Polynomial.degree_eq_natDegree hne, natDegree_pmpGenPoly τ hle]

/-- When `n < τ.size`, `P_{n, τ}(x)` is the constant polynomial `n!`, so `natDegree = 0`. -/
theorem natDegree_pmpGenPoly_of_lt (τ : MarkedPattern) {n : ℕ} (hlt : n < τ.size) :
    (τ.pmpGenPoly n).natDegree = 0 := by
  refine Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr ?_
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [coeff_pmpGenPoly, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  have hpos : 0 < k := by
    have : (0 : WithBot ℕ) < k := hk
    exact WithBot.coe_lt_coe.mp this
  rw [pmpCount_eq_zero_of_lt σ hlt] at hσ; omega

end Theorem11

end MarkedPattern

/-! ### 3. Theorem 10: Specialization to `\underline{1}23` -/

section Theorem10

/-- For `3 ≤ n` and `σ : Perm (Fin n)`, `pmpCount σ pmp123At1 = n - 2` iff
`σ (n - 2) = n - 2` and `σ (n - 1) = n - 1` (in 1-indexed notation: `σ_{n-1} = n - 1` and
`σ_n = n`). -/
theorem pmpCount_pmp123At1_eq_sub_two_iff {n : ℕ} (σ : Perm (Fin n)) (hn : 3 ≤ n) :
    pmpCount σ MarkedPattern.pmp123At1 = n - 2 ↔
      σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ ∧ σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  have hsz : MarkedPattern.pmp123At1.size = 3 := MarkedPattern.size_pmp123At1
  have hle : MarkedPattern.pmp123At1.size ≤ n := by rw [hsz]; omega
  have hmax : pmpCount σ MarkedPattern.pmp123At1 = n - 2 ↔
      pmpCount σ MarkedPattern.pmp123At1 = n - MarkedPattern.pmp123At1.size + 1 := by
    rw [hsz, show n - 3 + 1 = n - 2 by omega]
  rw [hmax, pmpCount_eq_sub_add_one_iff σ MarkedPattern.pmp123At1 hle]
  have hmark_val : MarkedPattern.pmp123At1.mark.val = 0 := rfl
  have hv : (MarkedPattern.pmp123At1.pattern.perm MarkedPattern.pmp123At1.mark).val = 0 := by
    decide
  have hpos_list : MarkedPattern.outerPositionsList n MarkedPattern.pmp123At1 =
      [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
    rw [MarkedPattern.outerPositionsList_def]
    have hp1 : ((List.finRange n).filter (fun i : Fin n ↦
        decide (i.val < MarkedPattern.pmp123At1.mark.val ∨
          n - MarkedPattern.pmp123At1.size + MarkedPattern.pmp123At1.mark.val < i.val))).SortedLT :=
      ((List.pairwise_lt_finRange n).filter _).sortedLT
    have hp2 : ([⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] : List (Fin n)).SortedLT := by
      rw [List.sortedLT_iff_pairwise]
      exact List.pairwise_cons.mpr ⟨fun _ hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact Fin.mk_lt_mk.mpr (by omega),
        List.pairwise_singleton _ _⟩
    refine List.SortedLT.eq_of_mem_iff hp1 hp2 fun x ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [hsz, hmark_val]
    constructor
    · intro h
      have hgt : n - 2 ≤ x.val := by omega
      have hlt : x.val < n := x.isLt
      rcases eq_or_lt_of_le hgt with he | hgt'
      · left; exact Fin.ext he.symm
      · right; refine Fin.ext ?_; change x.val = n - 1; omega
    · rintro (rfl | rfl) <;> right <;> dsimp only <;> omega
  have hdel : MarkedPattern.deletedMarkWord MarkedPattern.pmp123At1 =
      [⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  have hdel_red :
      wordReduction (MarkedPattern.deletedMarkWord MarkedPattern.pmp123At1) = [0, 1] := by
    rw [hdel]; decide
  have houter_pos : MarkedPattern.outerPositions n MarkedPattern.pmp123At1 =
      {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
    rw [← MarkedPattern.toFinset_outerPositionsList, hpos_list]; ext x; simp
  have houter_val : MarkedPattern.outerValues n MarkedPattern.pmp123At1 =
      {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext y; simp only [MarkedPattern.mem_outerValues, Finset.mem_insert, Finset.mem_singleton]
    rw [hsz, hv]
    constructor
    · intro h
      have hgt : n - 2 ≤ y.val := by omega
      have hy : y.val < n := y.isLt
      rcases eq_or_lt_of_le hgt with he | hgt'
      · left; exact Fin.ext he.symm
      · right; refine Fin.ext ?_; change y.val = n - 1; omega
    · rintro (rfl | rfl) <;> right <;> dsimp only <;> omega
  constructor
  · rintro ⟨himg, hred⟩
    have hword : outerPermWord σ MarkedPattern.pmp123At1 =
        [σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩] := by
      rw [outerPermWord_def, hpos_list]; rfl
    rw [hword, hdel_red] at hred
    have hlt_σ : σ ⟨n - 2, by omega⟩ < σ ⟨n - 1, by omega⟩ := by
      have hlt_w :
          (wordReduction ([σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩] : List (Fin n)))[0]'(by
            simp) <
          (wordReduction ([σ ⟨n - 2, by omega⟩, σ ⟨n - 1, by omega⟩] : List (Fin n)))[1]'(by
            simp) := by
        simp only [hred, List.getElem_cons_zero, List.getElem_cons_succ]; exact Nat.zero_lt_one
      exact (getElem_wordReduction_lt_iff _ (by simp) (by simp)).mp hlt_w
    have hmem1 :
        σ ⟨n - 2, by omega⟩ ∈ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
      rw [← houter_val, ← himg, houter_pos]; simp
    have hmem2 :
        σ ⟨n - 1, by omega⟩ ∈ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
      rw [← houter_val, ← himg, houter_pos]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (ne_of_lt hlt_σ)
    · exact ⟨h1, h2⟩
    · rw [h1, h2] at hlt_σ; exact absurd (Fin.lt_def.mp hlt_σ) (by dsimp; omega)
    · exact absurd (h1.trans h2.symm) (ne_of_lt hlt_σ)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [houter_pos, houter_val]; simp [h1, h2]
    · rw [outerPermWord_def, hpos_list, List.map_cons, List.map_cons, List.map_nil, h1, h2,
        hdel_red]
      have hlt : (⟨n - 2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
      refine List.ext_getElem (by simp) fun r hr1 hr2 ↦ ?_
      have hr : r < 2 := by simpa using hr1
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · simp [getElem_wordReduction, List.dedup_cons_of_notMem, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp [getElem_wordReduction, List.dedup_cons_of_notMem, ne_of_lt hlt, hlt]

end Theorem10

namespace MarkedPattern

section Theorem10Poly

/-- For `3 ≤ n`, `natDegree (P_{n, \underline{1}23}(x)) = n - 2`. -/
theorem natDegree_pmpGenPoly_pmp123At1 {n : ℕ} (hn : 3 ≤ n) :
    (pmp123At1.pmpGenPoly n).natDegree = n - 2 := by
  rw [natDegree_pmpGenPoly pmp123At1 (by rw [size_pmp123At1]; omega), size_pmp123At1]; omega

/-- For `3 ≤ n`, `degree (P_{n, \underline{1}23}(x)) = ((n - 2 : ℕ) : WithBot ℕ)`. -/
theorem degree_pmpGenPoly_pmp123At1 {n : ℕ} (hn : 3 ≤ n) :
    (pmp123At1.pmpGenPoly n).degree = ((n - 2 : ℕ) : WithBot ℕ) := by
  rw [degree_pmpGenPoly pmp123At1 (by rw [size_pmp123At1]; omega), size_pmp123At1]
  congr 1; omega

/-- For `3 ≤ n`, `[x^{n-2}] P_{n, \underline{1}23}(x) = (n - 2)!`. -/
theorem coeff_sub_two_pmpGenPoly_pmp123At1 {n : ℕ} (hn : 3 ≤ n) :
    (pmp123At1.pmpGenPoly n).coeff (n - 2) = (n - 2).factorial := by
  have hle : pmp123At1.size ≤ n := by rw [size_pmp123At1]; omega
  have heq := coeff_sub_add_one_pmpGenPoly pmp123At1 hle
  rwa [size_pmp123At1, show n - 3 + 1 = n - 2 by omega] at heq

end Theorem10Poly

end MarkedPattern

/-! ### 4. Example `164\underline{3}52` on `Fin 9` (`pmp.tex`, lines 657–663) -/

section Example164352

/-- The positional marked pattern `164\underline{3}52` (0-indexed: `[0, 5, 3, 2, 4, 1]` with
mark at index `3`, value `2`). -/
def pmp164352At4 : MarkedPattern :=
  ⟨PatternPerm.ofList [1, 6, 4, 3, 5, 2] (by decide) (by decide) (by decide), ⟨3, by decide⟩⟩

theorem pmp164352At4_def :
    pmp164352At4 =
      ⟨PatternPerm.ofList [1, 6, 4, 3, 5, 2] (by decide) (by decide) (by decide),
        ⟨3, by decide⟩⟩ := rfl

theorem size_pmp164352At4 : pmp164352At4.size = 6 := rfl

/-- Characterization of the `24 = 4!` permutations in `S_9` attaining the maximum match count `4`
for `τ = 164\underline{3}52`: `pmpCount σ pmp164352At4 = 4` iff `σ` sends `(0, 1, 2, 7, 8)` to
`(0, 8, 6, 7, 1)` (1-indexed: `1 9 7 σ_4 σ_5 σ_6 σ_7 8 2`). -/
theorem pmpCount_pmp164352At4_eq_four_iff (σ : Perm (Fin 9)) :
    pmpCount σ pmp164352At4 = 4 ↔
      σ 0 = 0 ∧ σ 1 = 8 ∧ σ 2 = 6 ∧ σ 7 = 7 ∧ σ 8 = 1 := by
  have hle : pmp164352At4.size ≤ 9 := by decide
  rw [show (4 : ℕ) = 9 - pmp164352At4.size + 1 by decide,
    pmpCount_eq_sub_add_one_iff σ pmp164352At4 hle]
  have hpos_list : MarkedPattern.outerPositionsList 9 pmp164352At4 = [0, 1, 2, 7, 8] := by decide
  have houter_pos : MarkedPattern.outerPositions 9 pmp164352At4 = {0, 1, 2, 7, 8} := by decide
  have houter_val : MarkedPattern.outerValues 9 pmp164352At4 = {0, 1, 6, 7, 8} := by decide
  have hdel_red : wordReduction (MarkedPattern.deletedMarkWord pmp164352At4) = [0, 4, 2, 3, 1] :=
    by decide
  rw [houter_pos, houter_val, hdel_red]
  constructor
  · rintro ⟨himg, hred⟩
    have hword : outerPermWord σ pmp164352At4 = [σ 0, σ 1, σ 2, σ 7, σ 8] := by
      rw [outerPermWord_def, hpos_list]; rfl
    rw [hword] at hred
    have hlt_of : ∀ a b : ℕ, (ha : a < 5) → (hb : b < 5) →
        ([0, 4, 2, 3, 1] : List ℕ)[a] < ([0, 4, 2, 3, 1] : List ℕ)[b] →
          ([σ 0, σ 1, σ 2, σ 7, σ 8] : List (Fin 9))[a] <
            ([σ 0, σ 1, σ 2, σ 7, σ 8] : List (Fin 9))[b] := fun a b ha hb hlt ↦ by
      rw [← getElem_wordReduction_lt_iff ([σ 0, σ 1, σ 2, σ 7, σ 8] : List (Fin 9))
          (by simpa using ha) (by simpa using hb)]
      simpa only [hred] using hlt
    have h08 : σ 0 < σ 8 := hlt_of 0 4 (by decide) (by decide) (by decide)
    have h82 : σ 8 < σ 2 := hlt_of 4 2 (by decide) (by decide) (by decide)
    have h27 : σ 2 < σ 7 := hlt_of 2 3 (by decide) (by decide) (by decide)
    have h71 : σ 7 < σ 1 := hlt_of 3 1 (by decide) (by decide) (by decide)
    have hmem : ∀ i ∈ ({0, 1, 2, 7, 8} : Finset (Fin 9)),
        σ i ∈ ({0, 1, 6, 7, 8} : Finset (Fin 9)) := fun i hi ↦ by
      rw [← himg]; exact Finset.mem_image_of_mem _ hi
    have m0 := hmem 0 (by decide)
    have m8 := hmem 8 (by decide)
    have m2 := hmem 2 (by decide)
    have m7 := hmem 7 (by decide)
    have m1 := hmem 1 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m8 m2 m7 m1
    omega
  · rintro ⟨h0, h1, h2, h7, h8⟩
    refine ⟨?_, ?_⟩
    · ext y; simp [h0, h1, h2, h7, h8]; tauto
    · rw [outerPermWord_def, hpos_list]; simp only [List.map_cons, List.map_nil]
      rw [h0, h1, h2, h7, h8]; decide

end Example164352

end Papers.arxiv_2102_03867
