module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12620.Supersaturation
public import Papers.arxiv_2112_12620.TameMatrices

import Papers.arxiv_2112_12620.Prerequisites.Combinatorics.PolynomialMethod.EllenbergGijswijt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multidimensional Affine Subspace Forcing and Temperateness over Small Fields

This module formalizes Section 6 of Dion Gijswijt, *Excluding affine configurations over a finite
field* (`arXiv:2112.12620`), establishing quantitative forcing of `d`-dimensional affine subspaces
in dense subsets of `F^n` when `|F| ∈ {2, 3}` (via Jop Briët's fiber-slicing induction on top of
the Ellenberg–Gijswijt cap-set bound) and deducing Theorem B: every full-row-rank row-balanced
linear system over a finite field of order `2` or `3` is temperate, without any tameness
hypothesis, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_12620.exists_affineSubspaceDim_of_card_eq_two_or_three`,
  `Papers.arxiv_2112_12620.exists_affineSubspaceDim_of_card_lt_four`: quantitative forcing of
  `d`-dimensional affine subspaces inside subsets `S ⊆ F^n` of size at least
  `C_d · |F|^{(1 - δ_d) n}` when `|F| ∈ {2, 3}` (`|F| < 4`).
- `Papers.arxiv_2112_12620.isTemperate_of_card_eq_two_or_three`,
  `Papers.arxiv_2112_12620.isTemperate_of_card_lt_four`,
  `Papers.arxiv_2112_12620.isTemperate_zmod_two`,
  `Papers.arxiv_2112_12620.isTemperate_zmod_three`: every row-balanced `m × k` matrix of rank `m`
  over a finite field of size `2` or `3` is temperate.
- `Papers.arxiv_2112_12620.fourAPMatrix`,
  `Papers.arxiv_2112_12620.nonTame_temperate_benchmark_zmod_three`: concrete intended-domain
  benchmark showing that the `2 × 4` four-term arithmetic progression matrix over `ZMod 3` is
  row-balanced of rank `2`, not tame, yet temperate.

## Source correspondence

- Section 1, Theorem B (lines 220–224) and Section 6, restatement and proof
  of Theorem B (lines 1061–1070): `isTemperate_of_card_eq_two_or_three`,
  `isTemperate_of_card_lt_four`, `isTemperate_zmod_two`, `isTemperate_zmod_three`.
- Section 6, Lemma 6.1 and Jop Briët's inductive proof (lines 1025–1060):
  `exists_affineSubspaceDim_of_card_eq_two_or_three`, `exists_affineSubspaceDim_of_card_lt_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12620

open Function

/-! ### 1. Base Case `d = 1` for Small Fields (`|F| = 2` and `|F| = 3`) -/

private lemma eq_zero_or_eq_one_of_card_eq_two {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 2) (α : F) : α = 0 ∨ α = 1 := by
  classical
  let P : Finset F := {0, 1}
  have hcard : P.card = 2 := Finset.card_pair zero_ne_one
  have huniv : P = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ P) (by simp [hcard, hq])
  have hmem : α ∈ P := huniv ▸ Finset.mem_univ α
  simpa [P] using hmem

private lemma exists_line_of_card_eq_two {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 2) :
    ∃ (n₁ : ℕ) (C₁ : ℝ) (δ₁ : ℝ),
      1 ≤ n₁ ∧ 0 < C₁ ∧ δ₁ ∈ Set.Ioc 0 1 ∧
      ∀ n ≥ n₁, ∀ S : Finset (Fin n → F),
        C₁ * (Fintype.card F : ℝ) ^ ((1 - δ₁) * (n : ℝ)) ≤ (S.card : ℝ) →
          ∃ V : Finset (Fin n → F), IsAffineSubspaceDim 1 V ∧ V ⊆ S := by
  classical
  refine ⟨1, 2, 1, le_rfl, by norm_num, ⟨by norm_num, le_rfl⟩, fun n _ S hS ↦ ?_⟩
  have hcard2 : (2 : ℝ) ≤ (S.card : ℝ) := by simpa using hS
  have hgt1 : 1 < S.card := by
    have : 2 ≤ S.card := by exact_mod_cast hcard2
    omega
  obtain ⟨b₀, hb₀, b₀', hb₀', hne⟩ := Finset.one_lt_card.mp hgt1
  let b₁ : Fin n → F := b₀' - b₀
  have hb₁_ne : b₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  let b : Fin 1 → (Fin n → F) := fun _ ↦ b₁
  have hb_li : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rw [Fin.sum_univ_one] at hg
    exact (smul_eq_zero.mp hg).resolve_right hb₁_ne
  refine ⟨{b₀, b₀'},
    isAffineSubspaceDim_iff_exists_linearIndependent.mpr ⟨b₀, b, hb_li, fun x ↦ ?_⟩,
    Finset.insert_subset_iff.mpr ⟨hb₀, Finset.singleton_subset_iff.mpr hb₀'⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_one, b]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨fun _ ↦ 1, by simp [b₁]⟩
  · rintro ⟨α, rfl⟩
    rcases eq_zero_or_eq_one_of_card_eq_two hq (α 0) with h0 | h1
    · left; simp [h0]
    · right; simp [h1, b₁]

private lemma trichotomy_and_char_three_of_card_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 3) :
    (1 : F) + 1 ≠ 0 ∧ (1 : F) + 1 + 1 = 0 ∧ ∀ α : F, α = 0 ∨ α = 1 ∨ α = 1 + 1 := by
  classical
  have h2_ne : (1 : F) + 1 ≠ 0 := by
    intro h2
    let P : Finset F := {0, 1}
    have hP_lt : P.card < (Finset.univ : Finset F).card := by
      rw [Finset.card_pair zero_ne_one, Finset.card_univ, hq]; decide
    obtain ⟨a, -, haP⟩ := Finset.exists_mem_notMem_of_card_lt_card hP_lt
    have ha0 : a ≠ 0 := fun h ↦ haP (by simp [P, h])
    have ha1 : a ≠ 1 := fun h ↦ haP (by simp [P, h])
    have ha1_ne0 : a + 1 ≠ 0 := fun h ↦ ha1 (add_right_cancel (h.trans h2.symm))
    have ha1_ne1 : a + 1 ≠ 1 := fun h ↦ ha0 (add_right_cancel (h.trans (zero_add (1 : F)).symm))
    have ha1_nea : a + 1 ≠ a := fun h ↦
      one_ne_zero (add_left_cancel (h.trans (add_zero a).symm))
    let Q : Finset F := {0, 1, a, a + 1}
    have hQ_card : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ha1_nea.symm]
      · simp [ha1.symm, ha1_ne1.symm]
      · simp [zero_ne_one, ha0.symm, ha1_ne0.symm]
    have hQ_le : Q.card ≤ 3 := hq ▸ Finset.card_le_univ Q
    omega
  have h12_ne : (1 : F) ≠ 1 + 1 := fun h ↦
    one_ne_zero (add_left_cancel (h.symm.trans (add_zero (1 : F)).symm))
  let T : Finset F := {0, 1, 1 + 1}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12_ne]
    · simp [zero_ne_one, h2_ne.symm]
  have hT_univ : T = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (by simp [hT_card, hq])
  have htri : ∀ α : F, α = 0 ∨ α = 1 ∨ α = 1 + 1 := fun α ↦ by
    have hmem : α ∈ T := hT_univ ▸ Finset.mem_univ α
    simpa [T] using hmem
  have h3 : (1 : F) + 1 + 1 = 0 := by
    rcases htri (1 + 1 + 1) with h0 | h1 | h11
    · exact h0
    · exfalso
      have : (1 : F) + (1 + 1) = 1 + 0 := by rw [← add_assoc, h1, add_zero]
      exact h2_ne (add_left_cancel this)
    · exfalso
      have : (1 + 1 : F) + 1 = (1 + 1) + 0 := by rw [h11, add_zero]
      exact one_ne_zero (add_left_cancel this)
  exact ⟨h2_ne, h3, htri⟩

private noncomputable def addEquivZModThreeOfCardEqThree {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 3) : ZMod 3 ≃+ F := by
  obtain ⟨-, h3, htri⟩ := trichotomy_and_char_three_of_card_eq_three hq
  have hcast3 : (3 : F) = 0 := by
    calc (3 : F) = 1 + 1 + 1 := by norm_num
      _ = 0 := h3
  have hmod : ∀ n : ℕ, ((n % 3 : ℕ) : F) = (n : F) := fun n ↦ by
    have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    have hcast : (((3 * (n / 3) + n % 3 : ℕ) : F)) = (n : F) := congr_arg Nat.cast hdiv
    push_cast at hcast
    rwa [hcast3, zero_mul, zero_add] at hcast
  let toF : ZMod 3 → F := fun c ↦ (c.val : F)
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hsurj : Surjective toF := fun α ↦ by
    rcases htri α with rfl | rfl | rfl
    · exact ⟨0, by simp only [toF, hv0, Nat.cast_zero]⟩
    · exact ⟨1, by simp only [toF, hv1, Nat.cast_one]⟩
    · refine ⟨2, ?_⟩
      simp only [toF, hv2]
      norm_num
  have hbij : Bijective toF :=
    (Fintype.bijective_iff_surjective_and_card toF).mpr ⟨hsurj, by rw [ZMod.card 3, hq]⟩
  have hadd : ∀ a b : ZMod 3, toF (a + b) = toF a + toF b := fun a b ↦ by
    simp only [toF, ZMod.val_add, hmod, Nat.cast_add]
  exact AddEquiv.ofBijective
    ({ toFun := toF, map_zero' := by simp only [toF, hv0, Nat.cast_zero], map_add' := hadd } :
      ZMod 3 →+ F) hbij

private lemma exists_line_of_card_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 3) :
    ∃ (n₁ : ℕ) (C₁ : ℝ) (δ₁ : ℝ),
      1 ≤ n₁ ∧ 0 < C₁ ∧ δ₁ ∈ Set.Ioc 0 1 ∧
      ∀ n ≥ n₁, ∀ S : Finset (Fin n → F),
        C₁ * (Fintype.card F : ℝ) ^ ((1 - δ₁) * (n : ℝ)) ≤ (S.card : ℝ) →
          ∃ V : Finset (Fin n → F), IsAffineSubspaceDim 1 V ∧ V ⊆ S := by
  classical
  let δ₁ : ℝ := 1 - Real.log 2.756 / Real.log 3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2756_pos : 0 < Real.log 2.756 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2.756 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hδ₁_pos : 0 < δ₁ := sub_pos.mpr ((div_lt_one hlog3_pos).mpr hlog_lt)
  have hδ₁_le : δ₁ ≤ 1 := sub_le_self 1 (div_pos hlog2756_pos hlog3_pos).le
  refine ⟨1, 3, δ₁, le_rfl, by norm_num, ⟨hδ₁_pos, hδ₁_le⟩, fun n hn S hS ↦ ?_⟩
  have hrpow : (Fintype.card F : ℝ) ^ ((1 - δ₁) * (n : ℝ)) = (2.756 : ℝ) ^ n := by
    rw [hq, Nat.cast_ofNat, show 1 - δ₁ = Real.log 2.756 / Real.log 3 by ring,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hmul : Real.log 3 * (Real.log 2.756 / Real.log 3 * (n : ℝ)) =
        Real.log 2.756 * (n : ℝ) := by
      field_simp [hlog3_pos.ne']
    rw [hmul, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2.756), Real.rpow_natCast]
  rw [hrpow] at hS
  let e : ZMod 3 ≃+ F := addEquivZModThreeOfCardEqThree hq
  let E : (Fin n → F) ≃+ (Fin n → ZMod 3) := AddEquiv.piCongrRight fun _ ↦ e.symm
  let S' : Finset (Fin n → ZMod 3) := S.image E
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S E.injective
  have hnot_ap : ¬ ThreeAPFree (S' : Set (Fin n → ZMod 3)) := by
    intro hap
    have hcap := Finset.card_le_three_mul_pow_27552_of_threeAPFree hap
    rw [hS'_card] at hcap
    have hpow_lt : (2.7552 : ℝ) ^ n < (2.756 : ℝ) ^ n :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  simp only [ThreeAPFree, Finset.mem_coe] at hnot_ap
  push Not at hnot_ap
  obtain ⟨x', hx', y', hy', z', hz', hsum', hne'⟩ := hnot_ap
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hz'
  have hxy : x ≠ y := fun h ↦ hne' (congr_arg E h)
  have hxyz : x + z = y + y := E.injective (by simpa [map_add] using hsum')
  obtain ⟨-, h3, htri⟩ := trichotomy_and_char_three_of_card_eq_three hq
  let b₁ : Fin n → F := y - x
  have hb₁_ne : b₁ ≠ 0 := sub_ne_zero.mpr hxy.symm
  let b : Fin 1 → (Fin n → F) := fun _ ↦ b₁
  have hb_li : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rw [Fin.sum_univ_one] at hg
    exact (smul_eq_zero.mp hg).resolve_right hb₁_ne
  have hz_eq : z = x + (1 + 1 : F) • b₁ := by
    have hlin : x + (1 + 1 : F) • b₁ = (y + y) - x := by
      simp only [add_smul, one_smul, b₁]; abel
    rw [hlin, ← hxyz]; abel
  refine ⟨{x, y, z},
    isAffineSubspaceDim_iff_exists_linearIndependent.mpr ⟨x, b, hb_li, fun w ↦ ?_⟩,
    Finset.insert_subset_iff.mpr ⟨hxS, Finset.insert_subset_iff.mpr
      ⟨hyS, Finset.singleton_subset_iff.mpr hzS⟩⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_one, b]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨fun _ ↦ 1, by simp [b₁]⟩
    · exact ⟨fun _ ↦ 1 + 1, hz_eq⟩
  · rintro ⟨α, rfl⟩
    rcases htri (α 0) with h0 | h1 | h11
    · left; simp [h0]
    · right; left; simp [h1, b₁]
    · right; right; rw [h11, ← hz_eq]

/-! ### 2. Coordinate Slicing and Inductive Affine Subspace Forcing (Lemma 6.1) -/

private def joinCoords {F : Type*} {k m n : ℕ} (hkm : k + m = n)
    (x : Fin k → F) (y : Fin m → F) : Fin n → F :=
  fun idx ↦ Fin.addCases x y ((finCongr hkm).symm idx)

private def splitCoordsEquiv {F : Type*} {k m n : ℕ} (hkm : k + m = n) :
    (Fin n → F) ≃ (Fin k → F) × (Fin m → F) where
  toFun z := (fun i ↦ z (finCongr hkm (Fin.castAdd m i)),
    fun j ↦ z (finCongr hkm (Fin.natAdd k j)))
  invFun p := joinCoords hkm p.1 p.2
  left_inv z := funext fun idx ↦ by
    obtain ⟨r, rfl⟩ := (finCongr hkm).surjective idx
    simp only [joinCoords, Equiv.symm_apply_apply]
    exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) r
  right_inv p := Prod.ext (funext fun i ↦ by simp [joinCoords])
    (funext fun j ↦ by simp [joinCoords])

private lemma joinCoords_injective {F : Type*} {k m n : ℕ} (hkm : k + m = n)
    {x₁ x₂ : Fin k → F} {y₁ y₂ : Fin m → F}
    (h : joinCoords hkm x₁ y₁ = joinCoords hkm x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  Prod.mk.inj ((splitCoordsEquiv hkm).symm.injective h)

private lemma joinCoords_zero {F : Type*} [Zero F] {k m n : ℕ} (hkm : k + m = n) :
    joinCoords hkm (0 : Fin k → F) (0 : Fin m → F) = 0 := by
  ext idx; simp only [joinCoords, Pi.zero_apply]
  generalize (finCongr hkm).symm idx = r
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r

private lemma joinCoords_add {F : Type*} [Add F] {k m n : ℕ} (hkm : k + m = n)
    (x₁ x₂ : Fin k → F) (y₁ y₂ : Fin m → F) :
    joinCoords hkm (x₁ + x₂) (y₁ + y₂) = joinCoords hkm x₁ y₁ + joinCoords hkm x₂ y₂ := by
  ext idx; simp only [joinCoords, Pi.add_apply]
  generalize (finCongr hkm).symm idx = r
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r

private lemma joinCoords_smul {F : Type*} [Mul F] {k m n : ℕ} (hkm : k + m = n)
    (c : F) (x : Fin k → F) (y : Fin m → F) :
    joinCoords hkm (c • x) (c • y) = c • joinCoords hkm x y := by
  ext idx; simp only [joinCoords, Pi.smul_apply, smul_eq_mul]
  generalize (finCongr hkm).symm idx = r
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r

private lemma joinCoords_sum_left {F ι : Type*} [Semiring F] {k m n : ℕ} (hkm : k + m = n)
    (s : Finset ι) (f : ι → (Fin k → F)) :
    (∑ i ∈ s, joinCoords hkm (f i) 0) = joinCoords hkm (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [joinCoords_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← joinCoords_add, add_zero]

private lemma isAffineSubspaceDim_product_line {F : Type*} [Field F] {k m n d : ℕ}
    [DecidableEq (Fin n → F)] (hkm : k + m = n)
    {V₀ : Finset (Fin k → F)} {ℓ : Finset (Fin m → F)}
    (hV₀ : IsAffineSubspaceDim d V₀) (hℓ : IsAffineSubspaceDim 1 ℓ) :
    IsAffineSubspaceDim (d + 1) ((V₀ ×ˢ ℓ).image fun p ↦ joinCoords hkm p.1 p.2) := by
  obtain ⟨u₀, u, hu_li, hu_mem⟩ := isAffineSubspaceDim_iff_exists_linearIndependent.mp hV₀
  obtain ⟨w₀, w, hw_li, hw_mem⟩ := isAffineSubspaceDim_iff_exists_linearIndependent.mp hℓ
  let b₀ : Fin n → F := joinCoords hkm u₀ w₀
  let b : Fin (d + 1) → (Fin n → F) :=
    Fin.cases (joinCoords hkm 0 (w 0)) (fun i : Fin d ↦ joinCoords hkm (u i) 0)
  have hcomb : ∀ γ : Fin (d + 1) → F,
      ∑ r : Fin (d + 1), γ r • b r =
        joinCoords hkm (∑ i : Fin d, γ i.succ • u i) (γ 0 • w 0) := fun γ ↦ by
    rw [Fin.sum_univ_succ]
    have h0 : γ 0 • b 0 = joinCoords hkm 0 (γ 0 • w 0) := by
      simpa [b] using (joinCoords_smul hkm (γ 0) 0 (w 0)).symm
    have hrest : (∑ i : Fin d, γ i.succ • b i.succ) =
        joinCoords hkm (∑ i : Fin d, γ i.succ • u i) 0 := by
      have hterm : ∀ i : Fin d, γ i.succ • b i.succ = joinCoords hkm (γ i.succ • u i) 0 :=
        fun i ↦ by simpa [b] using (joinCoords_smul hkm (γ i.succ) (u i) 0).symm
      simp_rw [hterm]
      exact joinCoords_sum_left hkm Finset.univ (fun i ↦ γ i.succ • u i)
    rw [h0, hrest, ← joinCoords_add, zero_add, add_zero]
  have hb_li : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [hcomb g, ← joinCoords_zero hkm] at hg
    obtain ⟨hgu, hgw⟩ := joinCoords_injective hkm hg
    have hg0 : g 0 = 0 := by
      have hw1 : ∑ j : Fin 1, (fun _ : Fin 1 ↦ g 0) j • w j = 0 := by
        simpa [Fin.sum_univ_one] using hgw
      exact (Fintype.linearIndependent_iff.mp hw_li) (fun _ ↦ g 0) hw1 0
    have hgs : ∀ i : Fin d, g i.succ = 0 :=
      (Fintype.linearIndependent_iff.mp hu_li) (fun i ↦ g i.succ) hgu
    exact Fin.cases hg0 hgs
  refine isAffineSubspaceDim_iff_exists_linearIndependent.mpr ⟨b₀, b, hb_li, fun z ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    obtain ⟨α, rfl⟩ := (hu_mem x).mp hx
    obtain ⟨β, rfl⟩ := (hw_mem y).mp hy
    rw [Fin.sum_univ_one]
    refine ⟨Fin.cases (β 0) α, ?_⟩
    rw [hcomb]
    simp [b₀, joinCoords_add]
  · rintro ⟨γ, rfl⟩
    rw [hcomb, ← joinCoords_add]
    refine ⟨(u₀ + ∑ i : Fin d, γ i.succ • u i, w₀ + γ 0 • w 0), ⟨?_, ?_⟩, rfl⟩
    · exact (hu_mem _).mpr ⟨fun i ↦ γ i.succ, rfl⟩
    · exact (hw_mem _).mpr ⟨fun _ ↦ γ 0, by simp⟩

private lemma card_lines_lt_pow_two_mul {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    ((@Finset.filter (Finset (Fin m → F)) (IsAffineSubspaceDim 1)
      (Classical.decPred _) Finset.univ).card : ℝ) < (Fintype.card F : ℝ) ^ (2 * m) := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hcard := card_isAffineSubspaceDim (F := F) m 1
  have hmap : ((qBinom q m 1 : ℕ) : ℝ) = qBinom (q : ℝ) m 1 :=
    (Nat.castRingHom ℝ).map_qBinom q m 1
  have hqb : ((qBinom q m 1 : ℕ) : ℝ) < (q : ℝ) ^ m := by
    rw [hmap, qBinom_cast_eq_prod hq m 1, Finset.prod_range_one]
    simp only [Nat.sub_zero, pow_one]
    rw [div_lt_iff₀ (by linarith)]
    have hpow_ge : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by linarith)
    nlinarith
  have hpow_le : (q : ℝ) ^ (m - 1) ≤ (q : ℝ) ^ m :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le m 1)
  have hcast : ((@Finset.filter (Finset (Fin m → F)) (IsAffineSubspaceDim 1)
      (Classical.decPred _) Finset.univ).card : ℝ) =
      (q : ℝ) ^ (m - 1) * ((qBinom q m 1 : ℕ) : ℝ) := by
    rw [hcard]; push_cast; rfl
  rw [hcast]
  calc (q : ℝ) ^ (m - 1) * ((qBinom q m 1 : ℕ) : ℝ)
      < (q : ℝ) ^ m * (q : ℝ) ^ m := by
        have hqb_nn : (0 : ℝ) ≤ ((qBinom q m 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hpow_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
        nlinarith
    _ = (q : ℝ) ^ (2 * m) := by rw [← pow_add, two_mul]

private lemma exists_affineSubspaceDim_step {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {n₁ : ℕ} {C₁ δ₁ : ℝ} (hn₁ : 1 ≤ n₁) (hC₁ : 0 < C₁) (hδ₁ : δ₁ ∈ Set.Ioc 0 1)
    (hforce₁ : ∀ m ≥ n₁, ∀ S : Finset (Fin m → F),
      C₁ * (Fintype.card F : ℝ) ^ ((1 - δ₁) * (m : ℝ)) ≤ (S.card : ℝ) →
        ∃ ℓ : Finset (Fin m → F), IsAffineSubspaceDim 1 ℓ ∧ ℓ ⊆ S)
    {n₂ : ℕ} {C₂ δ₂ : ℝ} (_hn₂ : 1 ≤ n₂) (hC₂ : 0 < C₂) (hδ₂ : δ₂ ∈ Set.Ioc 0 1)
    (hforce₂ : ∀ k ≥ n₂, ∀ T' : Finset (Fin k → F),
      C₂ * (Fintype.card F : ℝ) ^ ((1 - δ₂) * (k : ℝ)) ≤ (T'.card : ℝ) →
        ∃ V₀ : Finset (Fin k → F), IsAffineSubspaceDim d V₀ ∧ V₀ ⊆ T') :
    ∃ (n₃ : ℕ) (C₃ : ℝ) (δ₃ : ℝ),
      1 ≤ n₃ ∧ 0 < C₃ ∧ δ₃ ∈ Set.Ioc 0 1 ∧
      ∀ n ≥ n₃, ∀ S : Finset (Fin n → F),
        C₃ * (Fintype.card F : ℝ) ^ ((1 - δ₃) * (n : ℝ)) ≤ (S.card : ℝ) →
          ∃ V : Finset (Fin n → F), IsAffineSubspaceDim (d + 1) V ∧ V ⊆ S := by
  classical
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  rcases hδ₁ with ⟨hδ₁_pos, hδ₁_le⟩
  rcases hδ₂ with ⟨hδ₂_pos, hδ₂_le⟩
  let D : ℝ := 2 + δ₁ + δ₂
  have hD_pos : 0 < D := by positivity
  let C₃ : ℝ := (q : ℝ) * (C₁ + C₂)
  let δ₃ : ℝ := δ₁ * δ₂ / D
  let n₃ : ℕ := max 1 (Nat.ceil (max ((D / δ₂) * (n₁ : ℝ)) ((D / (2 + δ₁)) * (n₂ : ℝ))))
  have hδ₃_pos : 0 < δ₃ := by positivity
  have hδ₃_le : δ₃ ≤ 1 := (div_le_one hD_pos).mpr (by nlinarith)
  refine ⟨n₃, C₃, δ₃, le_max_left _ _, by positivity, ⟨hδ₃_pos, hδ₃_le⟩, fun n hn S hS ↦ ?_⟩
  have hn_ceil : max ((D / δ₂) * (n₁ : ℝ)) ((D / (2 + δ₁)) * (n₂ : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn))
  let α : ℝ := δ₂ / D
  have hα_pos : 0 < α := by positivity
  have hα_lt_one : α < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith)
  let m : ℕ := Nat.floor (α * (n : ℝ))
  have hm_le_n : m ≤ n :=
    (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg n) hα_lt_one.le)).trans_eq
      (Nat.floor_natCast n)
  let k : ℕ := n - m
  have hkm : k + m = n := Nat.sub_add_cancel hm_le_n
  have hk_real : (k : ℝ) = (n : ℝ) - (m : ℝ) := by
    have : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
    linarith
  have hm_ge_n₁ : n₁ ≤ m := by
    refine Nat.le_floor ?_
    have h1 : (D / δ₂) * (n₁ : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn_ceil
    have hmul := mul_le_mul_of_nonneg_left h1 hα_pos.le
    have hcancel : α * ((D / δ₂) * (n₁ : ℝ)) = (n₁ : ℝ) := by
      dsimp [α]; field_simp [hD_pos.ne', hδ₂_pos.ne']
    rwa [hcancel] at hmul
  have hm_le_αn : (m : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hm_gt : α * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_ge_n₂ : n₂ ≤ k := by
    have h2 : (D / (2 + δ₁)) * (n₂ : ℝ) ≤ (n : ℝ) := (le_max_right _ _).trans hn_ceil
    have hpos2 : 0 < (2 + δ₁) / D := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 hpos2.le
    have hcancel : ((2 + δ₁) / D) * ((D / (2 + δ₁)) * (n₂ : ℝ)) = (n₂ : ℝ) := by
      have h21_ne : (2 + δ₁ : ℝ) ≠ 0 := by linarith
      field_simp [hD_pos.ne', h21_ne]
    rw [hcancel] at hmul
    have h1mα : ((2 + δ₁) / D) * (n : ℝ) = (n : ℝ) - α * (n : ℝ) := by
      dsimp [α, D]; field_simp [hD_pos.ne']; ring
    have hcast : (n₂ : ℝ) ≤ (k : ℝ) := by linarith
    exact Nat.cast_le.mp hcast
  have hexp₁ : (k : ℝ) + (1 - δ₁) * (m : ℝ) ≤ (1 - δ₃) * (n : ℝ) + 1 := by
    have hδ₃_eq : δ₁ * (α * (n : ℝ)) = δ₃ * (n : ℝ) := by dsimp [α, δ₃]; ring
    have hlt := mul_lt_mul_of_pos_left hm_gt hδ₁_pos
    have hlin : (k : ℝ) + (1 - δ₁) * (m : ℝ) = (n : ℝ) - δ₁ * (m : ℝ) := by rw [hk_real]; ring
    have hrhs : (1 - δ₃) * (n : ℝ) + 1 = (n : ℝ) - δ₃ * (n : ℝ) + 1 := by ring
    linarith
  have hexp₂ : 3 * (m : ℝ) + (1 - δ₂) * (k : ℝ) ≤ (1 - δ₃) * (n : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hm_le_αn (by positivity : (0 : ℝ) ≤ 2 + δ₂)
    have hid : (2 + δ₂) * (α * (n : ℝ)) = (δ₂ - δ₃) * (n : ℝ) := by
      dsimp [α, δ₃, D]; field_simp [hD_pos.ne']; ring
    have hlin : 3 * (m : ℝ) + (1 - δ₂) * (k : ℝ) =
        (1 - δ₂) * (n : ℝ) + (2 + δ₂) * (m : ℝ) := by rw [hk_real]; ring
    have hrhs : (1 - δ₂) * (n : ℝ) + (δ₂ - δ₃) * (n : ℝ) = (1 - δ₃) * (n : ℝ) := by ring
    linarith
  let slice : (Fin k → F) → Finset (Fin m → F) :=
    fun x ↦ Finset.univ.filter fun y ↦ joinCoords hkm x y ∈ S
  have hS_sum : S.card = ∑ x : Fin k → F, (slice x).card := by
    have hleft : ∀ z : Fin n → F,
        joinCoords hkm (splitCoordsEquiv hkm z).1 (splitCoordsEquiv hkm z).2 = z :=
      fun z ↦ (splitCoordsEquiv hkm).symm_apply_apply z
    have hright : ∀ (x : Fin k → F) (y : Fin m → F),
        splitCoordsEquiv hkm (joinCoords hkm x y) = (x, y) :=
      fun x y ↦ (splitCoordsEquiv hkm).apply_symm_apply (x, y)
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun z _ ↦ ⟨(splitCoordsEquiv hkm z).1, (splitCoordsEquiv hkm z).2⟩)
      (fun z hz ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rwa [hleft z]⟩⟩)
      (fun z₁ _ z₂ _ heq ↦ (splitCoordsEquiv hkm).injective
        (Prod.ext_iff.mpr (by simpa using heq)))
      (fun p hp ↦ ⟨joinCoords hkm p.1 p.2, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2,
        by rcases p with ⟨x, y⟩; rw [hright x y]⟩)
  let T : Finset (Fin k → F) :=
    Finset.univ.filter fun x ↦ C₁ * (q : ℝ) ^ ((1 - δ₁) * (m : ℝ)) ≤ ((slice x).card : ℝ)
  have hS_upper : (S.card : ℝ) ≤
      (T.card : ℝ) * (q : ℝ) ^ m + C₁ * (q : ℝ) ^ ((k : ℝ) + (1 - δ₁) * (m : ℝ)) := by
    have hcast_sum : (S.card : ℝ) = ∑ x : Fin k → F, ((slice x).card : ℝ) := by
      rw [hS_sum]; push_cast; rfl
    rw [hcast_sum, ← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
    refine add_le_add ?_ ?_
    · calc (∑ x ∈ T, ((slice x).card : ℝ))
          ≤ ∑ _x ∈ T, (q : ℝ) ^ m := Finset.sum_le_sum fun x _ ↦ by
            have hle : (slice x).card ≤ q ^ m := by
              simpa [q] using (slice x).card_le_univ
            exact_mod_cast hle
        _ = (T.card : ℝ) * (q : ℝ) ^ m := by simp
    · calc (∑ x ∈ Finset.univ \ T, ((slice x).card : ℝ))
          ≤ ∑ _x ∈ Finset.univ \ T, C₁ * (q : ℝ) ^ ((1 - δ₁) * (m : ℝ)) :=
            Finset.sum_le_sum fun x hx ↦ le_of_not_ge fun hge ↦
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge⟩)
        _ = ((Finset.univ \ T).card : ℝ) * (C₁ * (q : ℝ) ^ ((1 - δ₁) * (m : ℝ))) := by simp
        _ ≤ (q : ℝ) ^ k * (C₁ * (q : ℝ) ^ ((1 - δ₁) * (m : ℝ))) := by
            have hle : (Finset.univ \ T).card ≤ q ^ k := by
              simpa [q] using (Finset.univ \ T).card_le_univ
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
        _ = C₁ * (q : ℝ) ^ ((k : ℝ) + (1 - δ₁) * (m : ℝ)) := by
            rw [← Real.rpow_natCast (q : ℝ) k, ← mul_left_comm, ← Real.rpow_add (by linarith)]
  have hS_lower : C₁ * (q : ℝ) ^ ((k : ℝ) + (1 - δ₁) * (m : ℝ)) +
      C₂ * (q : ℝ) ^ (3 * (m : ℝ) + (1 - δ₂) * (k : ℝ)) ≤ (S.card : ℝ) := by
    have hC₃_eq : C₃ * (q : ℝ) ^ ((1 - δ₃) * (n : ℝ)) =
        C₁ * (q : ℝ) ^ ((1 - δ₃) * (n : ℝ) + 1) + C₂ * (q : ℝ) ^ ((1 - δ₃) * (n : ℝ) + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
      dsimp [C₃]; ring
    have hr₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp₁) hC₁.le
    have hr₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp₂) hC₂.le
    linarith [show C₃ * (q : ℝ) ^ ((1 - δ₃) * (n : ℝ)) ≤ (S.card : ℝ) from hS]
  have hT_lower : (q : ℝ) ^ (2 * m) * (C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ))) ≤ (T.card : ℝ) := by
    have h1 : C₂ * (q : ℝ) ^ (3 * (m : ℝ) + (1 - δ₂) * (k : ℝ)) ≤
        (T.card : ℝ) * (q : ℝ) ^ m := by linarith
    have hpow_split : (q : ℝ) ^ (3 * (m : ℝ) + (1 - δ₂) * (k : ℝ)) =
        ((q : ℝ) ^ (2 * m) * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ))) * (q : ℝ) ^ m := by
      rw [← Real.rpow_natCast (q : ℝ) (2 * m), ← Real.rpow_natCast (q : ℝ) m,
        ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      congr 1; push_cast; ring
    have h1' : ((q : ℝ) ^ (2 * m) * (C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ)))) * (q : ℝ) ^ m ≤
        (T.card : ℝ) * (q : ℝ) ^ m := by
      calc ((q : ℝ) ^ (2 * m) * (C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ)))) * (q : ℝ) ^ m
          = C₂ * (((q : ℝ) ^ (2 * m) * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ))) * (q : ℝ) ^ m) := by ring
        _ = C₂ * (q : ℝ) ^ (3 * (m : ℝ) + (1 - δ₂) * (k : ℝ)) := by rw [← hpow_split]
        _ ≤ (T.card : ℝ) * (q : ℝ) ^ m := h1
    exact le_of_mul_le_mul_right h1' (by positivity)
  let lines : Finset (Finset (Fin m → F)) :=
    @Finset.filter (Finset (Fin m → F)) (IsAffineSubspaceDim 1) (Classical.decPred _) Finset.univ
  have hlines_lt : (lines.card : ℝ) < (q : ℝ) ^ (2 * m) :=
    card_lines_lt_pow_two_mul (F := F) m
  have hT_dbl : T.card ≤ ∑ ℓ ∈ lines, (T.filter fun x ↦ ℓ ⊆ slice x).card := by
    calc T.card = ∑ _x ∈ T, 1 := by simp
      _ ≤ ∑ x ∈ T, (lines.filter fun ℓ ↦ ℓ ⊆ slice x).card :=
          Finset.sum_le_sum fun x hx ↦ by
            obtain ⟨ℓ, hℓ, hsub⟩ := hforce₁ m hm_ge_n₁ (slice x) (Finset.mem_filter.mp hx).2
            exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩, hsub⟩⟩
      _ = ∑ x ∈ T, ∑ ℓ ∈ lines, if ℓ ⊆ slice x then 1 else 0 := by simp_rw [Finset.card_filter]
      _ = ∑ ℓ ∈ lines, ∑ x ∈ T, if ℓ ⊆ slice x then 1 else 0 := Finset.sum_comm
      _ = ∑ ℓ ∈ lines, (T.filter fun x ↦ ℓ ⊆ slice x).card := by simp_rw [← Finset.card_filter]
  have hex_line : ∃ ℓ ∈ lines,
      C₂ * (Fintype.card F : ℝ) ^ ((1 - δ₂) * (k : ℝ)) ≤
        ((T.filter fun x ↦ ℓ ⊆ slice x).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : (∑ ℓ ∈ lines, ((T.filter fun x ↦ ℓ ⊆ slice x).card : ℝ)) ≤
        (lines.card : ℝ) * (C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ))) := by
      calc (∑ ℓ ∈ lines, ((T.filter fun x ↦ ℓ ⊆ slice x).card : ℝ))
          ≤ ∑ _ℓ ∈ lines, C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ)) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ (hall ℓ hℓ).le
        _ = (lines.card : ℝ) * (C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ))) := by simp
    have hcast_dbl : (T.card : ℝ) ≤ ∑ ℓ ∈ lines, ((T.filter fun x ↦ ℓ ⊆ slice x).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hT_dbl
    have hpos_rhs : 0 < C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ)) := by positivity
    have hmul_lt : (lines.card : ℝ) * (C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ))) <
        (q : ℝ) ^ (2 * m) * (C₂ * (q : ℝ) ^ ((1 - δ₂) * (k : ℝ))) :=
      mul_lt_mul_of_pos_right hlines_lt hpos_rhs
    linarith
  obtain ⟨ℓ, hℓ_mem, hT'_card⟩ := hex_line
  have hℓ_dim : IsAffineSubspaceDim 1 ℓ := (Finset.mem_filter.mp hℓ_mem).2
  obtain ⟨V₀, hV₀_dim, hV₀_sub⟩ := hforce₂ k hk_ge_n₂ (T.filter fun x ↦ ℓ ⊆ slice x) hT'_card
  refine ⟨(V₀ ×ˢ ℓ).image fun p ↦ joinCoords hkm p.1 p.2,
    isAffineSubspaceDim_product_line hkm hV₀_dim hℓ_dim, fun z hz ↦ ?_⟩
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  have hℓ_sub : ℓ ⊆ slice x := (Finset.mem_filter.mp (hV₀_sub hx)).2
  exact (Finset.mem_filter.mp (hℓ_sub hy)).2

/-- Over any finite field `F` of cardinality `2` or `3`, for every `d ≥ 1` there exist `n_d ≥ 1`,
`C_d > 0`, and `δ_d ∈ (0, 1]` such that for all `n ≥ n_d`, every subset `S ⊆ F^n` with
`C_d · |F|^{(1 - δ_d) n} ≤ |S|` contains a `d`-dimensional affine subspace. -/
theorem exists_affineSubspaceDim_of_card_eq_two_or_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 2 ∨ Fintype.card F = 3) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (n_d : ℕ) (C_d : ℝ) (δ_d : ℝ),
      1 ≤ n_d ∧ 0 < C_d ∧ δ_d ∈ Set.Ioc 0 1 ∧
      ∀ n ≥ n_d, ∀ S : Finset (Fin n → F),
        C_d * (Fintype.card F : ℝ) ^ ((1 - δ_d) * (n : ℝ)) ≤ (S.card : ℝ) →
          ∃ V : Finset (Fin n → F), IsAffineSubspaceDim d V ∧ V ⊆ S := by
  have hbase : ∃ (n₁ : ℕ) (C₁ : ℝ) (δ₁ : ℝ),
      1 ≤ n₁ ∧ 0 < C₁ ∧ δ₁ ∈ Set.Ioc 0 1 ∧
      ∀ n ≥ n₁, ∀ S : Finset (Fin n → F),
        C₁ * (Fintype.card F : ℝ) ^ ((1 - δ₁) * (n : ℝ)) ≤ (S.card : ℝ) →
          ∃ V : Finset (Fin n → F), IsAffineSubspaceDim 1 V ∧ V ⊆ S := by
    rcases hq with hq2 | hq3
    · exact exists_line_of_card_eq_two hq2
    · exact exists_line_of_card_eq_three hq3
  obtain ⟨n₁, C₁, δ₁, hn₁, hC₁, hδ₁, hforce₁⟩ := hbase
  have hall : ∀ t : ℕ, ∃ (n_t : ℕ) (C_t : ℝ) (δ_t : ℝ),
      1 ≤ n_t ∧ 0 < C_t ∧ δ_t ∈ Set.Ioc 0 1 ∧
      ∀ n ≥ n_t, ∀ S : Finset (Fin n → F),
        C_t * (Fintype.card F : ℝ) ^ ((1 - δ_t) * (n : ℝ)) ≤ (S.card : ℝ) →
          ∃ V : Finset (Fin n → F), IsAffineSubspaceDim (t + 1) V ∧ V ⊆ S := by
    intro t
    induction t with
    | zero => exact ⟨n₁, C₁, δ₁, hn₁, hC₁, hδ₁, hforce₁⟩
    | succ t ih =>
      obtain ⟨n₂, C₂, δ₂, hn₂, hC₂, hδ₂, hforce₂⟩ := ih
      exact exists_affineSubspaceDim_step hn₁ hC₁ hδ₁ hforce₁ hn₂ hC₂ hδ₂ hforce₂
  simpa [Nat.sub_add_cancel hd] using hall (d - 1)

/-- Over any finite field `F` with `|F| < 4`, for every `d ≥ 1` there exist `n_d ≥ 1`, `C_d > 0`,
and `δ_d ∈ (0, 1]` such that for all `n ≥ n_d`, every subset `S ⊆ F^n` with
`C_d · |F|^{(1 - δ_d) n} ≤ |S|` contains a `d`-dimensional affine subspace. -/
theorem exists_affineSubspaceDim_of_card_lt_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F < 4) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (n_d : ℕ) (C_d : ℝ) (δ_d : ℝ),
      1 ≤ n_d ∧ 0 < C_d ∧ δ_d ∈ Set.Ioc 0 1 ∧
      ∀ n ≥ n_d, ∀ S : Finset (Fin n → F),
        C_d * (Fintype.card F : ℝ) ^ ((1 - δ_d) * (n : ℝ)) ≤ (S.card : ℝ) →
          ∃ V : Finset (Fin n → F), IsAffineSubspaceDim d V ∧ V ⊆ S := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact exists_affineSubspaceDim_of_card_eq_two_or_three (by omega) hd

/-! ### 3. Temperateness of Row-Balanced Systems over Small Fields (Theorem B) -/

/-- Every full-row-rank row-balanced homogeneous linear system over a finite field of cardinality
`2` or `3` is temperate. -/
theorem isTemperate_of_card_eq_two_or_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 2 ∨ Fintype.card F = 3) {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hrank : A.rank = m) :
    IsTemperate A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hm0 : m = 0 := by have := A.rank_le_width; omega
    subst hm0
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 0, fun n _ S hno ↦ ?_⟩
    let x : Fin 0 → (Fin n → F) := Fin.elim0
    have hsol : IsSolution A x := fun i ↦ i.elim0
    have harank : affineRankTuple x = 0 - 0 := Nat.eq_zero_of_le_zero (affineRankTuple_le_card x)
    exact absurd ⟨x, fun j ↦ j.elim0,
      (affineRankTuple_eq_sub_iff_isGenericSolution hbal hrank hsol).mp harank⟩ hno
  · have hmk1 : m + 1 ≤ k := rank_add_one_le_of_isRowBalanced hk_pos hbal hrank
    rcases eq_or_lt_of_le hmk1 with heq | hlt
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, 0, fun n _ S hno ↦ ?_⟩
      have hS_empty : S = ∅ := by
        by_contra hne
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        let x : Fin k → (Fin n → F) := fun _ ↦ v
        have hsol : IsSolution A x := isSolution_const hbal v
        have harank : affineRankTuple x = k - m := by
          rw [affineRankTuple_const hk_pos v]; omega
        exact hno ⟨x, fun _ ↦ hv,
          (affineRankTuple_eq_sub_iff_isGenericSolution hbal hrank hsol).mp harank⟩
      rw [hS_empty]
      simp
    · let d : ℕ := k - m - 1
      have hd : 1 ≤ d := by omega
      obtain ⟨y, hy⟩ := exists_isGenericSolution_lowDim A hbal hrank
      obtain ⟨n_d, C_d, δ_d, _, hC_d, hδ_d, hforce⟩ :=
        exists_affineSubspaceDim_of_card_eq_two_or_three hq hd
      refine ⟨δ_d, hδ_d.1, C_d, hC_d, n_d, fun n hn S hno ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨V, hV, hVS⟩ := hforce n hn S hgt.le
      obtain ⟨b₀, b, hb_li, hmem⟩ := isAffineSubspaceDim_iff_exists_linearIndependent.mp hV
      let L : (Fin d → F) →ₗ[F] (Fin n → F) :=
        { toFun := fun α ↦ ∑ r : Fin d, α r • b r
          map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
      have hL_inj : Injective L := by
        rw [injective_iff_map_eq_zero]
        intro α hα; ext r
        exact (Fintype.linearIndependent_iff.mp hb_li) α hα r
      let x : Fin k → (Fin n → F) := fun j ↦ L (y j) + b₀
      have hxS : ContainedInTuple S x := fun j ↦ hVS <|
        (hmem (x j)).mpr ⟨y j, add_comm (L (y j)) b₀⟩
      exact hno ⟨x, hxS, (hy.comp_linearMap_of_injective hL_inj).add_const hbal b₀⟩

/-- Every full-row-rank row-balanced homogeneous linear system over a finite field `F` with
`|F| < 4` is temperate. -/
theorem isTemperate_of_card_lt_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F < 4) {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hrank : A.rank = m) :
    IsTemperate A := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact isTemperate_of_card_eq_two_or_three (by omega) hbal hrank

/-- Every full-row-rank row-balanced homogeneous linear system over `ZMod 2` is temperate. -/
theorem isTemperate_zmod_two {m k : ℕ} {A : Matrix (Fin m) (Fin k) (ZMod 2)}
    (hbal : IsRowBalanced A) (hrank : A.rank = m) :
    IsTemperate A :=
  isTemperate_of_card_eq_two_or_three (Or.inl (ZMod.card 2)) hbal hrank

/-- Every full-row-rank row-balanced homogeneous linear system over `ZMod 3` is temperate. -/
theorem isTemperate_zmod_three {m k : ℕ} {A : Matrix (Fin m) (Fin k) (ZMod 3)}
    (hbal : IsRowBalanced A) (hrank : A.rank = m) :
    IsTemperate A :=
  isTemperate_of_card_eq_two_or_three (Or.inr (ZMod.card 3)) hbal hrank

/-! ### 4. Intended-Domain Non-Tame Temperate Benchmark over `ZMod 3` -/

/-- Coefficient matrix of the four-term arithmetic progression system
`x₀ - 2 x₁ + x₂ = 0`, `x₁ - 2 x₂ + x₃ = 0` over a ring `R`. -/
def fourAPMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then 1 else if j.1 = 1 then -2 else if j.1 = 2 then 1 else 0
    else
      if j.1 = 1 then 1 else if j.1 = 2 then -2 else if j.1 = 3 then 1 else 0

/-- Definitional unfolding of `fourAPMatrix`. -/
theorem fourAPMatrix_def (R : Type*) [Ring R] :
    fourAPMatrix R =
      Matrix.of fun i j ↦
        if i.1 = 0 then
          if j.1 = 0 then 1 else if j.1 = 1 then -2 else if j.1 = 2 then 1 else 0
        else
          if j.1 = 1 then 1 else if j.1 = 2 then -2 else if j.1 = 3 then 1 else 0 := rfl

/-- Entrywise evaluation of `fourAPMatrix R`. -/
@[simp, grind =]
theorem fourAPMatrix_apply (R : Type*) [Ring R] (i : Fin 2) (j : Fin 4) :
    fourAPMatrix R i j =
      if i.1 = 0 then
        if j.1 = 0 then 1 else if j.1 = 1 then -2 else if j.1 = 2 then 1 else 0
      else
        if j.1 = 1 then 1 else if j.1 = 2 then -2 else if j.1 = 3 then 1 else 0 := rfl

/-- Over `ZMod 3`, the `2 × 4` four-term arithmetic progression matrix `fourAPMatrix (ZMod 3)` is
row-balanced of full row rank `2` and is not tame (`4 < 2 · 2 + 1`), yet is temperate. -/
theorem nonTame_temperate_benchmark_zmod_three :
    IsRowBalanced (fourAPMatrix (ZMod 3)) ∧
      (fourAPMatrix (ZMod 3)).rank = 2 ∧
      ¬ IsTame (fourAPMatrix (ZMod 3)) ∧
      IsTemperate (fourAPMatrix (ZMod 3)) := by
  let A := fourAPMatrix (ZMod 3)
  have hbal : IsRowBalanced A := fun i ↦ by fin_cases i <;> decide
  have hrank : A.rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hli : LinearIndependent (ZMod 3) A.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 = 0 := by simpa [A, Fin.sum_univ_two] using congr_fun hg 0
      have h1 : g 1 = 0 := by simpa [A, Fin.sum_univ_two] using congr_fun hg 3
      exact fun i ↦ by fin_cases i <;> assumption
    simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  have hnot_tame : ¬ IsTame A := fun htame ↦ by
    have h := (htame.rank_eq_and_two_mul_add_one_le (by decide : 1 ≤ 2)).2
    omega
  exact ⟨hbal, hrank, hnot_tame, isTemperate_zmod_three hbal hrank⟩

end Papers.arxiv_2112_12620
