module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10136.DiffRecurrence
public import Papers.arxiv_2109_10136.LcmArithmetic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Explicit Coefficient Formulas, Common Denominators, and Coefficient Bounds

Explicit composition and rising-factorial formulas for `ϑ_{k, i, j, I, T}`, the common denominator
`δ_k = d_k^2 Δ_{a, max(k, n)}`, its uniform exponential bound, and integrality and archimedean
bounds for `(δ_k / (k - 1)!) ϑ_{k, i, j, I, T}` (proved under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2109_10136.compSet`, `Papers.arxiv_2109_10136.kappaFactor`,
  `Papers.arxiv_2109_10136.thetaCoeff_pos_eq_sum_kappaFactor`.
- `Papers.arxiv_2109_10136.ascPochInt`, `Papers.arxiv_2109_10136.abs_poch_pair_le`,
  `Papers.arxiv_2109_10136.signedIntChoose`, `Papers.arxiv_2109_10136.thetaCoeff_zero_eq_sum`.
- `Papers.arxiv_2109_10136.deltaDenom`, `Papers.arxiv_2109_10136.deltaDenom_eventually_le`,
  `Papers.arxiv_2109_10136.thetaIntCoeff`, `Papers.arxiv_2109_10136.abs_thetaCoeff_pos_le`,
  `Papers.arxiv_2109_10136.abs_thetaCoeff_zero_le`, `Papers.arxiv_2109_10136.proposition_one`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Sections 3.2 and 3.4,
  Proposition 2, lines 685–701 and 781–1050).

## Formalization notes

- `proposition_one` formalizes Proposition 2 of `siegel_arxiv_v3.tex`,
  including the `max(|α₀|, |α₁|)` bound in part (iii) (`abs_thetaCoeff_zero_le`).
-/

public section
open scoped Polynomial
namespace Papers.arxiv_2109_10136

/-! ### Compositions, `kappaFactor`, and `thetaCoeff` for `i ≥ 1` -/
section StepOne

/-- The finite set `H_{ℓ, k}` of compositions of `k` into `ℓ + 1` positive integers. -/
def compSet (ℓ k : ℕ) : Finset (List ℕ) :=
  match ℓ with
  | 0 => if 1 ≤ k then {[k]} else ∅
  | ℓ' + 1 => (Finset.Icc 1 k).biUnion fun last ↦ (compSet ℓ' (k - last)).image (· ++ [last])

/-- Base case `ℓ = 0` of `compSet`. -/
theorem compSet_zero (k : ℕ) : compSet 0 k = if 1 ≤ k then {[k]} else ∅ := by rfl
/-- Recursive step of `compSet` at `ℓ + 1`. -/
theorem compSet_succ (ℓ k : ℕ) : compSet (ℓ + 1) k =
    (Finset.Icc 1 k).biUnion fun last ↦ (compSet ℓ (k - last)).image (· ++ [last]) := by rfl
/-- Membership characterization for `compSet`. -/
theorem mem_compSet_iff {ℓ k : ℕ} {h : List ℕ} :
    h ∈ compSet ℓ k ↔ h.length = ℓ + 1 ∧ (∀ x ∈ h, 1 ≤ x) ∧ h.sum = k := by
  induction ℓ generalizing k h with
  | zero =>
    dsimp [compSet]; split_ifs with hk
    · simp only [Finset.mem_singleton]
      refine ⟨by rintro rfl; simp [hk], fun ⟨hlen, _, hsum⟩ ↦ ?_⟩
      match h with
      | [x] => simp only [List.sum_singleton] at hsum; rw [hsum]
      | [] | _ :: _ :: _ => simp at hlen
    · simp only [Finset.notMem_empty, false_iff]; rintro ⟨hlen, hpos, hsum⟩
      rcases h with _ | ⟨x, xs⟩; · simp at hlen
      have := hpos x List.mem_cons_self; simp only [List.sum_cons] at hsum; omega
  | succ ℓ ih =>
    dsimp [compSet]; rw [Finset.mem_biUnion]; constructor
    · rintro ⟨last, hlast, hmem⟩
      rw [Finset.mem_Icc] at hlast; obtain ⟨init, hinit, rfl⟩ := Finset.mem_image.mp hmem
      rw [ih] at hinit; refine ⟨by simp [hinit.1], fun x hx ↦ ?_, by simp [hinit.2.2]; omega⟩
      rw [List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hinit.2.1 x) (fun hx' ↦ hx' ▸ hlast.1)
    · rintro ⟨hlen, hpos, hsum⟩
      have hne : h ≠ [] := by rintro rfl; simp at hlen
      have hsplit := List.dropLast_append_getLast hne
      have hs : h.dropLast.sum + h.getLast hne = k := by
        simpa using (congrArg List.sum hsplit).trans hsum
      have hl : h.dropLast.length = ℓ + 1 := by
        have h1 := congrArg List.length hsplit
        simp only [List.length_append, List.length_singleton] at h1; omega
      refine ⟨h.getLast hne, Finset.mem_Icc.mpr ⟨hpos _ (List.getLast_mem hne), by omega⟩,
        Finset.mem_image.mpr ⟨h.dropLast, ih.mpr ⟨hl, fun x hx ↦ hpos x ?_, by omega⟩, hsplit⟩⟩
      rw [← hsplit, List.mem_append]; exact Or.inl hx
/-- `compSet ℓ k` is empty whenever `k ≤ ℓ`. -/
theorem compSet_eq_empty_of_le {ℓ k : ℕ} (h : k ≤ ℓ) : compSet ℓ k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro xs hxs
  obtain ⟨hlen, hpos, hsum⟩ := mem_compSet_iff.mp hxs
  have hge : xs.length ≤ xs.sum := by
    clear hlen hsum hxs; induction xs with
    | nil => simp
    | cons x tl ih =>
      have := hpos x List.mem_cons_self; have := ih fun y hy ↦ hpos y (List.mem_cons_of_mem x hy)
      simp only [List.length_cons, List.sum_cons]; omega
  omega
/-- Cardinality bound `(compSet ℓ k).card ≤ k ^ ℓ`. -/
theorem card_compSet_le (ℓ k : ℕ) : (compSet ℓ k).card ≤ k ^ ℓ := by
  induction ℓ generalizing k with
  | zero => dsimp [compSet]; split_ifs <;> simp
  | succ ℓ ih =>
    dsimp [compSet]; refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun last _ ↦
      Finset.card_image_le.trans ((ih (k - last)).trans
        (Nat.pow_le_pow_left (Nat.sub_le k last) ℓ))).trans_eq ?_)
    rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc 1 k, pow_succ']; cases k <;> simp
/-- Proper non-empty prefix sums `[h_0, h_0 + h_1, ..., h_0 + ... + h_{ℓ-1}]` of `h`. -/
def prefixSums (h : List ℕ) : List ℕ :=
  (List.range (h.length - 1)).map fun r ↦ (h.take (r + 1)).sum
/-- Definitional equation for `prefixSums`. -/
theorem prefixSums_def (h : List ℕ) :
    prefixSums h = (List.range (h.length - 1)).map fun r ↦ (h.take (r + 1)).sum := by rfl
private lemma prefixSums_append_singleton {init : List ℕ} (hne : init ≠ []) (last : ℕ) :
    prefixSums (init ++ [last]) = prefixSums init ++ [init.sum] := by
  have hlen_pos : 1 ≤ init.length := List.length_pos_iff.mpr hne
  rw [prefixSums_def, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  obtain ⟨m, hm⟩ : ∃ m, init.length = m + 1 := ⟨init.length - 1, by omega⟩
  rw [hm, List.range_succ, List.map_append, List.map_singleton]; congr 1
  · rw [prefixSums_def, hm, Nat.add_sub_cancel]
    exact List.map_congr_left fun r hr ↦ congrArg List.sum
      (List.take_append_of_le_length (by have := List.mem_range.mp hr; omega))
  · simp [← hm]
private lemma prefixSums_spec {ℓ k : ℕ} {h : List ℕ} (hh : h ∈ compSet ℓ k) :
    (prefixSums h).toFinset ⊆ Finset.Icc 1 (k - 1) ∧ (prefixSums h).toFinset.card ≤ ℓ := by
  induction ℓ generalizing k h with
  | zero => obtain ⟨hlen, _, _⟩ := mem_compSet_iff.mp hh; simp [prefixSums_def, hlen]
  | succ ℓ ih =>
    rw [compSet_succ, Finset.mem_biUnion] at hh; obtain ⟨last, hlast, hmem⟩ := hh
    rw [Finset.mem_Icc] at hlast; obtain ⟨init, hinit, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hlen, _, hsum⟩ := mem_compSet_iff.mp hinit
    have hne : init ≠ [] := by rintro rfl; simp at hlen
    have hk_sub : 1 ≤ k - last := by
      by_contra h0; rw [compSet_eq_empty_of_le (by omega)] at hinit; simp at hinit
    obtain ⟨hsub, hcard⟩ := ih hinit
    rw [prefixSums_append_singleton hne last, hsum, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq]
    refine ⟨Finset.union_subset (hsub.trans (Finset.Icc_subset_Icc_right (by omega))) ?_,
      (Finset.card_union_le _ _).trans (by simp; omega)⟩
    rw [Finset.singleton_subset_iff, Finset.mem_Icc]; omega
/-- Product factor `κ(T, k, h) ∈ ℚ` over `m ∈ {1, ..., k - 1} \ prefixSums h` of `T + 1 - m`. -/
def kappaFactor (T k : ℕ) (h : List ℕ) : ℚ :=
  ∏ m ∈ (Finset.Icc 1 (k - 1)) \ (prefixSums h).toFinset, ((T : ℚ) + 1 - (m : ℚ))
/-- Definitional equation for `kappaFactor`. -/
theorem kappaFactor_def (T k : ℕ) (h : List ℕ) : kappaFactor T k h =
    ∏ m ∈ (Finset.Icc 1 (k - 1)) \ (prefixSums h).toFinset, ((T : ℚ) + 1 - (m : ℚ)) := by rfl
private lemma kappaFactor_append_one {ℓ k : ℕ} (hk : 2 ≤ k) (T : ℕ)
    {init : List ℕ} (hinit : init ∈ compSet ℓ (k - 1)) :
    kappaFactor T k (init ++ [1]) = kappaFactor T (k - 1) init := by
  obtain ⟨hlen, _, hsum⟩ := mem_compSet_iff.mp hinit
  have hne : init ≠ [] := by rintro rfl; simp at hlen
  rw [kappaFactor_def, kappaFactor_def, prefixSums_append_singleton hne 1, hsum,
    show k - 1 - 1 = k - 2 by omega]; congr 1; ext m
  simp only [Finset.mem_sdiff, Finset.mem_Icc, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨h1, by have : m ≠ k - 1 := fun h ↦ hn (Or.inr h); omega⟩,
      fun h ↦ hn (Or.inl h)⟩,
    fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨h1, by omega⟩, fun h ↦ h.elim hn (by omega)⟩⟩
private lemma kappaFactor_succ_last {ℓ k : ℕ} (hk : 2 ≤ k) (T : ℕ) {init : List ℕ} {r : ℕ}
    (hmem : init ++ [r] ∈ compSet ℓ (k - 1)) :
    kappaFactor T k (init ++ [r + 1]) =
      ((T : ℚ) + 2 - (k : ℚ)) * kappaFactor T (k - 1) (init ++ [r]) := by
  have hpref : prefixSums (init ++ [r + 1]) = prefixSums (init ++ [r]) := by
    rcases init with _ | ⟨a, tl⟩; · simp [prefixSums_def]
    rw [prefixSums_append_singleton (List.cons_ne_nil a tl),
      prefixSums_append_singleton (List.cons_ne_nil a tl)]
  have hsub := (prefixSums_spec hmem).1
  have hk1_not : k - 1 ∉ (prefixSums (init ++ [r])).toFinset := fun hm ↦ by
    have := (Finset.mem_Icc.mp (hsub hm)).2; omega
  have hsdiff : Finset.Icc 1 (k - 1) \ (prefixSums (init ++ [r])).toFinset =
      insert (k - 1) (Finset.Icc 1 (k - 2) \ (prefixSums (init ++ [r])).toFinset) := by
    ext m; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
    exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦
        (eq_or_lt_of_le h2).elim Or.inl (fun _ ↦ Or.inr ⟨⟨h1, by omega⟩, hn⟩),
      by rintro (rfl | ⟨⟨h1, h2⟩, hn⟩)
         exacts [⟨⟨by omega, le_rfl⟩, hk1_not⟩, ⟨⟨h1, by omega⟩, hn⟩]⟩
  have hnot_ins : k - 1 ∉ Finset.Icc 1 (k - 2) \ (prefixSums (init ++ [r])).toFinset := by
    simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  rw [kappaFactor_def, kappaFactor_def, hpref, show k - 1 - 1 = k - 2 by omega, hsdiff,
    Finset.prod_insert hnot_ins, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; congr 1; ring
/-- Recurrence for `∑ h ∈ compSet ℓ k, kappaFactor T k h` when `2 ≤ k`. -/
theorem sum_kappaFactor_rec {ℓ k : ℕ} (hk : 2 ≤ k) (T : ℕ) :
    ∑ h ∈ compSet ℓ k, kappaFactor T k h =
      ((T : ℚ) + 2 - (k : ℚ)) * (∑ h' ∈ compSet ℓ (k - 1), kappaFactor T (k - 1) h') +
        if 1 ≤ ℓ then ∑ h'' ∈ compSet (ℓ - 1) (k - 1), kappaFactor T (k - 1) h'' else 0 := by
  rcases ℓ with _ | ℓ
  · rw [compSet_zero, compSet_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero, Finset.sum_singleton]
    have hmem : ([] ++ [k - 1]) ∈ compSet 0 (k - 1) := by
      rw [compSet_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp
    simpa [show k - 1 + 1 = k by omega] using kappaFactor_succ_last hk T hmem
  · have hdisj : ∀ (m : ℕ), Pairwise fun a b : ℕ ↦
        Disjoint ((compSet ℓ (m - a)).image (· ++ [a]))
          ((compSet ℓ (m - b)).image (· ++ [b])) := by
      intro m a b hab; rw [Finset.disjoint_left]; intro xs ha hb
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v, _, heq⟩ := Finset.mem_image.mp hb
      have hlast := List.append_inj_right' heq (by simp); simp at hlast; exact hab hlast.symm
    rw [compSet_succ, Finset.sum_biUnion (fun a _ b _ h ↦ hdisj k h),
      ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ k), Finset.sum_insert (by simp),
      add_comm]
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceAdd]
    congr 1
    · rw [compSet_succ, Finset.sum_biUnion (fun a _ b _ h ↦ hdisj (k - 1) h), Finset.mul_sum]
      refine Finset.sum_bij (fun last _ ↦ last - 1)
        (fun last hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega)
        (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun r hr ↦ ⟨r + 1, by rw [Finset.mem_Icc] at hr ⊢; omega, by omega⟩) fun last hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [Finset.sum_image (fun _ _ _ _ h ↦ List.append_inj_left' h rfl),
        Finset.sum_image (fun _ _ _ _ h ↦ List.append_inj_left' h rfl), Finset.mul_sum,
        show k - 1 - (last - 1) = k - last by omega]
      refine Finset.sum_congr rfl fun init hinit ↦ ?_
      have hmem : init ++ [last - 1] ∈ compSet (ℓ + 1) (k - 1) := by
        rw [compSet_succ, Finset.mem_biUnion]
        exact ⟨last - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_image.mpr
          ⟨init, by simpa [show k - 1 - (last - 1) = k - last by omega] using hinit, rfl⟩⟩
      simpa [show last - 1 + 1 = last by omega] using kappaFactor_succ_last hk T hmem
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ List.append_inj_left' h rfl)]
      exact Finset.sum_congr rfl fun init hinit ↦ kappaFactor_append_one hk T hinit
/-- Explicit composition formula for `thetaCoeff a n α₀ α₁ k i j I T` when `1 ≤ k`, `1 ≤ i`,
`1 ≤ I ≤ a`, and `T ≤ n`. -/
theorem thetaCoeff_pos_eq_sum_kappaFactor (a n : ℕ) (α₀ α₁ : ℤ) {k i I T : ℕ} (hk : 1 ≤ k)
    (hi : 1 ≤ i) (hI1 : 1 ≤ I) (hIa : I ≤ a) (hTn : T ≤ n) (j : ℕ) :
    thetaCoeff a n α₀ α₁ k i j I T =
      if j = T ∧ i ≤ I then (-1 : ℚ) ^ (I - i) * ∑ h ∈ compSet (I - i) k, kappaFactor T k h
      else 0 := by
  rw [thetaCoeff_pos_eq a n α₀ α₁ k hi]
  have hout {k' i' : ℕ} (hia : ¬ i' ≤ a) :
      (clearedPolyPos a n (basisCoeff I T) k' i').coeff j =
        if j = T ∧ i' ≤ I then (-1 : ℚ) ^ (I - i') * ∑ h ∈ compSet (I - i') k', kappaFactor T k' h
        else 0 := by
    rw [clearedPolyPos_eq_zero_of_gt a n _ k' (not_le.mp hia), Polynomial.coeff_zero]
    simp [show ¬ (j = T ∧ i' ≤ I) from fun h ↦ hia (h.2.trans hIa)]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  induction m generalizing i with
  | zero =>
    by_cases hia : i ≤ a; swap; · exact hout hia
    rw [clearedPolyPos_one a n _ hi hia, coeff_initPoly, basisCoeff_def]
    by_cases hjT : j = T; swap; · simp [hjT]
    subst hjT; simp only [hTn, ↓reduceIte, and_true, true_and]
    by_cases hiI : i = I
    · subst hiI; simp [compSet_zero, kappaFactor_def]
    · simp only [hiI, ↓reduceIte]; split_ifs with hle
      · rw [compSet_eq_empty_of_le (by omega : 1 ≤ I - i), Finset.sum_empty, mul_zero]
      · rfl
  | succ m ih =>
    by_cases hia : i ≤ a; swap; · exact hout hia
    rw [coeff_clearedPolyPos_succ a n _ (by omega : 1 ≤ m + 1) hi hia j,
      ih hi, ih (by omega : 1 ≤ i + 1)]; simp only [Nat.add_sub_cancel]
    by_cases hjT : j = T; swap; · simp [hjT]
    subst hjT; simp only [true_and]
    by_cases hiI : i ≤ I; swap; · simp [hiI, show ¬ (i + 1 ≤ I) by omega]
    simp only [hiI, ↓reduceIte]
    have hrec := sum_kappaFactor_rec (ℓ := I - i) (k := m + 2) (by omega) j
    simp only [show m + 2 - 1 = m + 1 by omega] at hrec
    rw [hrec, show ((j : ℚ) - (m : ℚ)) = ((j : ℚ) + 2 - ((m + 2 : ℕ) : ℚ)) by push_cast; ring]
    by_cases hi1I : i + 1 ≤ I
    · simp only [hi1I, show 1 ≤ I - i by omega, ↓reduceIte, show I - (i + 1) = I - i - 1 by omega]
      have hpow : (-1 : ℚ) ^ (I - i) = -((-1 : ℚ) ^ (I - i - 1)) := by
        conv_lhs => rw [show I - i = (I - i - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]; ring
    · obtain rfl : i = I := by omega
      simp [show ¬ (i + 1 ≤ i) by omega]
/-- For `i ≥ 1`, `thetaCoeff a n α₀ α₁ k i j I T = 0` whenever `j ≠ T`, `I < i`, or
`k ≤ I - i`. -/
theorem thetaCoeff_pos_eq_zero_of_out (a n : ℕ) (α₀ α₁ : ℤ) {k i I T : ℕ} (hk : 1 ≤ k)
    (hi : 1 ≤ i) (hI1 : 1 ≤ I) (hIa : I ≤ a) (hTn : T ≤ n) (j : ℕ)
    (hout : j ≠ T ∨ I < i ∨ k ≤ I - i) : thetaCoeff a n α₀ α₁ k i j I T = 0 := by
  rw [thetaCoeff_pos_eq_sum_kappaFactor a n α₀ α₁ hk hi hI1 hIa hTn j]
  rcases hout with hne | hlt | hge; · simp [hne]
  · simp [not_le.mpr hlt]
  · split_ifs; · rw [compSet_eq_empty_of_le hge, Finset.sum_empty, mul_zero]
    rfl
end StepOne

/-! ### Rising Factorials, Signed Binomials, and `thetaCoeff` for `i = 0` -/

section StepTwo
/-- Integer rising factorial `(x)_m = ∏_{r=0}^{m-1} (x + r)`. -/
def ascPochInt (x : ℤ) (m : ℕ) : ℤ := ∏ r ∈ Finset.range m, (x + (r : ℤ))
/-- Definitional equation for `ascPochInt`. -/
theorem ascPochInt_def (x : ℤ) (m : ℕ) :
    ascPochInt x m = ∏ r ∈ Finset.range m, (x + (r : ℤ)) := by rfl
@[simp] private lemma ascPochInt_zero (x : ℤ) : ascPochInt x 0 = 1 := by simp [ascPochInt_def]
private lemma ascPochInt_succ_right (x : ℤ) (m : ℕ) :
    ascPochInt x (m + 1) = ascPochInt x m * (x + (m : ℤ)) := by
  rw [ascPochInt_def, ascPochInt_def, Finset.prod_range_succ]
private lemma ascPochInt_succ_left (x : ℤ) (m : ℕ) :
    ascPochInt x (m + 1) = x * ascPochInt (x + 1) m := by
  rw [ascPochInt_def, ascPochInt_def, Finset.prod_range_succ']
  simp only [Int.ofNat_zero, add_zero, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by push_cast; ring
private lemma ascPochInt_pos_nat (u m : ℕ) :
    ascPochInt ((u : ℤ) + 1) m = (m.factorial : ℤ) * ((u + m).choose u : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochInt_succ_right, ih]; have h1 := Nat.add_one_mul_choose_eq (u + m) m
    rw [show (u + m).choose m = (u + m).choose u from Nat.choose_symm_add.symm,
      show (u + m + 1).choose (m + 1) = (u + (m + 1)).choose u by
        simpa [add_assoc] using (Nat.choose_symm_add (a := u) (b := m + 1)).symm] at h1
    have hch : (m + 1) * (u + (m + 1)).choose u = (u + m + 1) * (u + m).choose u := by linarith
    have hch_z := congrArg (Nat.cast : ℕ → ℤ) hch
    rw [Nat.factorial_succ]; push_cast at hch_z ⊢
    linear_combination (m.factorial : ℤ) * hch_z.symm
private lemma ascPochInt_eq_zero_of_cross {x : ℤ} {m : ℕ} (hx1 : x ≤ 0)
    (hx2 : 0 ≤ x + (m : ℤ) - 1) : ascPochInt x m = 0 := by
  rw [ascPochInt_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (show (-x).toNat < m by omega)) ?_
  rw [Int.toNat_of_nonneg (by omega)]; ring
private lemma ascPochInt_neg {v m : ℕ} (hvm : m ≤ v) :
    ascPochInt (-(v : ℤ)) m = (-1 : ℤ) ^ m * (m.factorial : ℤ) * (v.choose m : ℤ) := by
  have hrew : ascPochInt (-(v : ℤ)) m =
      (-1 : ℤ) ^ m * ∏ r ∈ Finset.range m, ((v - r : ℕ) : ℤ) := by
    rw [ascPochInt_def, show (∏ r ∈ Finset.range m, (-(v : ℤ) + (r : ℤ))) =
        ∏ r ∈ Finset.range m, ((-1 : ℤ) * ((v - r : ℕ) : ℤ)) from
      Finset.prod_congr rfl fun r hr ↦ by
        rw [Nat.cast_sub (by have := Finset.mem_range.mp hr; omega)]; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hrew, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
private lemma poch_pair_witness (t' : ℤ) (u v : ℕ) :
    ∃ M : ℤ, ascPochInt (t' + 1) u * ascPochInt ((u : ℤ) + 1) v = ((u + v).factorial : ℤ) * M ∧
      (∀ N K : ℕ, t' + (u : ℤ) ≤ (N : ℤ) → -t' - 1 ≤ (K : ℤ) → |M| ≤ (2 : ℤ) ^ max N K) := by
  have hv := ascPochInt_pos_nat u v
  have hfac_uv : ((u + v).factorial : ℤ) =
      (u.factorial : ℤ) * (v.factorial : ℤ) * ((u + v).choose u : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ)
      (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right u v))
    push_cast at h; rw [Nat.add_sub_cancel_left] at h; linarith
  by_cases ht0 : 0 ≤ t'
  · refine ⟨((t'.toNat + u).choose t'.toNat : ℤ), ?_, fun N K hN _ ↦ ?_⟩
    · conv_lhs => rw [(Int.toNat_of_nonneg ht0).symm, ascPochInt_pos_nat t'.toNat u, hv]
      rw [hfac_uv]; ring
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hleN := (show t'.toNat + u ≤ N by omega).trans (le_max_left N K)
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hleN)
  · by_cases hcross : 0 ≤ t' + (u : ℤ)
    · exact ⟨0, by rw [ascPochInt_eq_zero_of_cross (by omega) (by omega), zero_mul, mul_zero],
        fun _ _ _ _ ↦ by simp⟩
    · set w : ℕ := (-t' - 1).toNat
      refine ⟨(-1 : ℤ) ^ u * (w.choose u : ℤ), ?_, fun N K _ hK ↦ ?_⟩
      · rw [show t' + 1 = -(w : ℤ) by omega, ascPochInt_neg (by omega : u ≤ w), hv, hfac_uv]; ring
      · rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hleK := (show w ≤ K by omega).trans (le_max_right N K)
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hleK)
/-- Factorial divisibility of `(t' + 1)_u (u + 1)_v` by `(u + v)!`. -/
theorem poch_pair_eq_factorial_mul (t' : ℤ) (u v : ℕ) :
    ∃ M : ℤ, ascPochInt (t' + 1) u * ascPochInt ((u : ℤ) + 1) v = ((u + v).factorial : ℤ) * M :=
  let ⟨M, hM, _⟩ := poch_pair_witness t' u v; ⟨M, hM⟩
/-- Archimedean bound on `|ascPochInt (t' + 1) u * ascPochInt (u + 1) v|` when `t' + u ≤ N` and
`-t' - 1 ≤ K`. -/
theorem abs_poch_pair_le {t' : ℤ} {u v N K : ℕ} (hN : t' + (u : ℤ) ≤ (N : ℤ))
    (hK : -t' - 1 ≤ (K : ℤ)) :
    |ascPochInt (t' + 1) u * ascPochInt ((u : ℤ) + 1) v| ≤
      ((u + v).factorial : ℤ) * (2 : ℤ) ^ max N K := by
  obtain ⟨M, hM, hb⟩ := poch_pair_witness t' u v
  rw [hM, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Int.mul_le_mul_of_nonneg_left (hb N K hN hK) (Nat.cast_nonneg _)
/-- Signed integer binomial coefficient `(-1)^m * choose N m` for `m : ℤ`, equal to `0` when
`m < 0` or `m > N`. -/
def signedIntChoose (N : ℕ) (m : ℤ) : ℤ :=
  if 0 ≤ m then (-1 : ℤ) ^ m.toNat * (N.choose m.toNat : ℤ) else 0
/-- Definitional equation for `signedIntChoose`. -/
theorem signedIntChoose_def (N : ℕ) (m : ℤ) : signedIntChoose N m =
    if 0 ≤ m then (-1 : ℤ) ^ m.toNat * (N.choose m.toNat : ℤ) else 0 := by rfl
private lemma coeff_one_sub_X_pow (N m : ℕ) :
    ((1 - Polynomial.X : ℚ[X]) ^ N).coeff m = (-1 : ℚ) ^ m * (N.choose m : ℚ) := by
  induction N generalizing m with
  | zero =>
    rcases m with _ | r; · simp
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp : (1 : ℚ[X]).natDegree < r + 1)]
  | succ N ih =>
    rw [pow_succ', sub_mul, one_mul, Polynomial.coeff_sub]
    rcases m with _ | r; · simp [ih 0]
    rw [Polynomial.coeff_X_mul, ih (r + 1), ih r, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
private lemma coeff_X_pow_mul_one_sub_X_pow (A N j : ℕ) :
    (Polynomial.X ^ A * (1 - Polynomial.X) ^ N : ℚ[X]).coeff j =
      (signedIntChoose N ((j : ℤ) - (A : ℤ)) : ℚ) := by
  rw [Polynomial.coeff_X_pow_mul', signedIntChoose_def]
  by_cases hAj : A ≤ j
  · simp only [hAj, show 0 ≤ (j : ℤ) - (A : ℤ) by omega, ↓reduceIte,
      show ((j : ℤ) - (A : ℤ)).toNat = j - A by omega, coeff_one_sub_X_pow]; push_cast; rfl
  · simp [hAj]
private lemma sum_abs_signedIntChoose_sub_le (N : ℕ) (c : ℤ) (S : Finset ℤ) :
    ∑ t' ∈ S, |signedIntChoose N (c - t')| ≤ (2 : ℤ) ^ N := by
  set S' := S.filter fun t' ↦ 0 ≤ c - t' ∧ c - t' ≤ (N : ℤ)
  have hvanish : ∀ t' ∈ S, t' ∉ S' → |signedIntChoose N (c - t')| = 0 := fun t' ht' hnot ↦ by
    rw [Finset.mem_filter, not_and, not_and_or] at hnot
    rw [abs_eq_zero, signedIntChoose_def]; split_ifs with h0
    · exact (hnot ht').elim (fun hneg ↦ absurd h0 hneg) fun hgt ↦ by
        rw [Nat.choose_eq_zero_of_lt (by omega : N < (c - t').toNat)]; simp
    · rfl
  rw [← Finset.sum_subset (Finset.filter_subset _ S) hvanish]
  let f : ℤ → ℕ := fun t' ↦ (c - t').toNat
  have hval : ∀ t' ∈ S', |signedIntChoose N (c - t')| = (N.choose (f t') : ℤ) := fun t' ht' ↦ by
    have h0 := (Finset.mem_filter.mp ht').2.1
    rw [signedIntChoose_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), abs_mul, abs_neg_one_pow,
      one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hinj : Set.InjOn f S' := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have := (Finset.mem_filter.mp ht₁).2.1; have := (Finset.mem_filter.mp ht₂).2.1
    dsimp [f] at heq; omega
  have hsub : S'.image f ⊆ Finset.range (N + 1) := fun σ hσ ↦ by
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hσ
    have := (Finset.mem_filter.mp ht').2; exact Finset.mem_range.mpr (by dsimp [f]; omega)
  rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := fun σ ↦ (N.choose σ : ℤ)) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq ?_
  exact_mod_cast Nat.sum_range_choose N
private lemma clearedPolyZero_decomp (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) (k : ℕ) :
    clearedPolyZero a n α₀ α₁ c k =
      Polynomial.C (α₀ : ℚ) * clearedPolyZero a n 1 0 c k +
        Polynomial.C (α₁ : ℚ) * clearedPolyZero a n 0 1 c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k; · simp
    rw [clearedPolyZero_succ a n α₀ α₁ c (by omega : 1 ≤ k + 1),
      clearedPolyZero_succ a n 1 0 c (by omega : 1 ≤ k + 1),
      clearedPolyZero_succ a n 0 1 c (by omega : 1 ≤ k + 1), ih]
    simp only [Nat.add_sub_cancel, Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Int.cast_zero, Int.cast_one, map_zero, map_one]; ring
private lemma diffRatFun_basis_zero_eq_sum_iterate (a n : ℕ) (c : ℕ → ℕ → ℚ) {ε : ℕ} (hε : ε ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    diffRatFun a n (if ε = 0 then 1 else 0) (if ε = 0 then 0 else 1) c k 0 =
      ∑ α ∈ Finset.range (k - 1), (ratFuncDerivQ^[α])
        (RatFunc.X ^ ε / (RatFunc.X * (1 - RatFunc.X)) * diffRatFun a n 0 0 c (k - 1 - α) 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  simp only [Nat.add_sub_cancel]; induction m with
  | zero => simp
  | succ m ih =>
    rw [diffRatFun_succ_zero _ _ _ _ _ (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Function.iterate_zero_apply, Nat.succ_sub_succ_eq_sub,
      Function.iterate_succ_apply', ← map_sum ratFuncDerivQ]
    rw [diffRatFun_pos_indep a n (if ε = 0 then 1 else 0) (if ε = 0 then 0 else 1) 0 0 c (m + 1)
      le_rfl]
    congr 2; rcases (show ε = 0 ∨ ε = 1 by omega) with rfl | rfl <;> simp
private lemma ratFuncDerivQ_ratCast (q : ℚ) : ratFuncDerivQ (q : RatFunc ℚ) = 0 := by
  have h := ratFuncDerivQ_C q; rwa [eq_ratCast] at h
private lemma ratFuncDerivQ_iterate_sum {ι : Type*} (α : ℕ) (S : Finset ι) (f : ι → RatFunc ℚ) :
    (ratFuncDerivQ^[α]) (∑ x ∈ S, f x) = ∑ x ∈ S, (ratFuncDerivQ^[α]) (f x) := by
  induction α with
  | zero => simp
  | succ α ih => simp_rw [Function.iterate_succ_apply']; rw [ih, map_sum]
private lemma ratFuncDerivQ_iterate_const_mul (α : ℕ) (q : ℚ) (f : RatFunc ℚ) :
    (ratFuncDerivQ^[α]) ((q : RatFunc ℚ) * f) = (q : RatFunc ℚ) * (ratFuncDerivQ^[α]) f := by
  induction α with
  | zero => simp
  | succ α ih => rw [Function.iterate_succ_apply', ih, Derivation.leibniz, ratFuncDerivQ_ratCast,
      smul_zero, add_zero, smul_eq_mul, Function.iterate_succ_apply']
private lemma ratFuncDerivQ_iterate_mul (α : ℕ) (f g : RatFunc ℚ) :
    (ratFuncDerivQ^[α]) (f * g) = ∑ β ∈ Finset.range (α + 1),
      (α.choose β : RatFunc ℚ) * ((ratFuncDerivQ^[β]) f) * ((ratFuncDerivQ^[α - β]) g) := by
  let d := ratFuncDerivQ
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hterm : ∀ β ∈ Finset.range (α + 1), d ((α.choose β : RatFunc ℚ) * ((d^[β]) f) *
        ((d^[α - β]) g)) = (α.choose β : RatFunc ℚ) * ((d^[β]) f) * ((d^[α + 1 - β]) g) +
          (α.choose β : RatFunc ℚ) * ((d^[β + 1]) f) * ((d^[α - β]) g) := fun β hβ ↦ by
      have hle : β ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
      rw [show (α.choose β : RatFunc ℚ) = ((α.choose β : ℚ) : RatFunc ℚ) by push_cast; rfl,
        mul_assoc, Derivation.leibniz, ratFuncDerivQ_ratCast, smul_zero, add_zero,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← Function.iterate_succ_apply' d, ← Function.iterate_succ_apply' d]
      simp only [Nat.succ_eq_add_one, show α - β + 1 = α + 1 - β by omega]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ β ∈ Finset.range (α + 1), (α.choose β : RatFunc ℚ) * ((d^[β]) f) *
        ((d^[α + 1 - β]) g) = ∑ β ∈ Finset.range (α + 2),
          (α.choose β : RatFunc ℚ) * ((d^[β]) f) * ((d^[α + 1 - β]) g) := by
      rw [Finset.sum_range_succ _ (α + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self α)]; simp
    have h2 : ∑ β ∈ Finset.range (α + 1), (α.choose β : RatFunc ℚ) * ((d^[β + 1]) f) *
        ((d^[α - β]) g) = ∑ β ∈ Finset.range (α + 2),
          ((if β = 0 then 0 else α.choose (β - 1) : ℕ) : RatFunc ℚ) * ((d^[β]) f) *
            ((d^[α + 1 - β]) g) := by rw [Finset.sum_range_succ' _ (α + 1)]; simp
    rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rcases β with _ | r; · simp [d]
    simp only [d, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast; ring
private lemma ratFuncDerivQ_iterate_X_zpow (m : ℤ) (β : ℕ) :
    (ratFuncDerivQ^[β]) ((RatFunc.X : RatFunc ℚ) ^ m) =
      (ascPochInt (m - (β : ℤ) + 1) β : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ (m - (β : ℤ)) := by
  induction β with
  | zero => simp
  | succ β ih =>
    have hpoch : ascPochInt (m - ((β + 1 : ℕ) : ℤ) + 1) (β + 1) =
        (m - (β : ℤ)) * ascPochInt (m - (β : ℤ) + 1) β := by
      rw [show m - ((β + 1 : ℕ) : ℤ) + 1 = m - (β : ℤ) by push_cast; ring, ascPochInt_succ_left]
    rw [Function.iterate_succ_apply', ih,
      show (ascPochInt (m - (β : ℤ) + 1) β : RatFunc ℚ) =
        ((ascPochInt (m - (β : ℤ) + 1) β : ℚ) : RatFunc ℚ) by push_cast; rfl,
      Derivation.leibniz, ratFuncDerivQ_ratCast, smul_zero, add_zero, Derivation.leibniz_zpow,
      ratFuncDerivQ_X, smul_eq_mul, zsmul_eq_mul, smul_eq_mul, mul_one, hpoch,
      show m - (β : ℤ) - 1 = m - ((β + 1 : ℕ) : ℤ) by push_cast; ring]; push_cast; ring
private lemma ratFuncDerivQ_iterate_one_sub_X_inv (γ : ℕ) :
    (ratFuncDerivQ^[γ]) ((1 - RatFunc.X : RatFunc ℚ) ^ (-1 : ℤ)) =
      (γ.factorial : RatFunc ℚ) * (1 - RatFunc.X : RatFunc ℚ) ^ (-1 - (γ : ℤ)) := by
  induction γ with
  | zero => simp
  | succ γ ih =>
    have hd1 : ratFuncDerivQ (1 - RatFunc.X : RatFunc ℚ) = -1 := by
      rw [map_sub, Derivation.map_one_eq_zero, ratFuncDerivQ_X, zero_sub]
    rw [Function.iterate_succ_apply', ih,
      show (γ.factorial : RatFunc ℚ) = ((γ.factorial : ℚ) : RatFunc ℚ) by push_cast; rfl,
      Derivation.leibniz, ratFuncDerivQ_ratCast, smul_zero, add_zero, Derivation.leibniz_zpow,
      hd1, smul_eq_mul, zsmul_eq_mul, smul_eq_mul, Nat.factorial_succ,
      show -1 - ((γ + 1 : ℕ) : ℤ) = -1 - (γ : ℤ) - 1 by push_cast; ring]; push_cast; ring
private noncomputable def zeroInnerSum (a n : ℕ) (α₀ α₁ : ℤ) (k ε : ℕ) (s' t' : ℤ)
    (I T : ℕ) : ℚ :=
  ∑ α ∈ Finset.Icc (-1 - s').toNat (k - 2),
    (ascPochInt (t' + 1) (s' + (α : ℤ) + 1).toNat : ℚ) *
      (ascPochInt (s' + (α : ℤ) + 2) (-s' - 1).toNat : ℚ) *
      thetaCoeff a n α₀ α₁ (k - 1 - α) 1 (t' + s' - (ε : ℤ) + (k : ℤ)).toNat I T
private lemma clearedPolyZero_basis_eq_sum_poly (a n : ℕ) (α₀ α₁ : ℤ) {ε : ℕ} (hε : ε ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (I T : ℕ) :
    clearedPolyZero a n (if ε = 0 then 1 else 0) (if ε = 0 then 0 else 1) (basisCoeff I T) k =
      ∑ s' ∈ Finset.Icc (1 - (k : ℤ)) (-1),
        ∑ t' ∈ Finset.Icc (-s' - (k : ℤ) + (ε : ℤ)) ((n : ℤ) - s' - (k : ℤ) + (ε : ℤ)),
          Polynomial.C (zeroInnerSum a n α₀ α₁ k ε s' t' I T) *
            (Polynomial.X ^ (t' + (k : ℤ) - 1).toNat *
              (1 - Polynomial.X) ^ (s' + (k : ℤ) - 1).toNat) := by
  let c := basisCoeff I T
  apply RatFunc.algebraMap_injective ℚ
  rw [clearedPolyZero_eq_mul_diffRatFun _ _ _ _ _ hk,
    diffRatFun_basis_zero_eq_sum_iterate a n c hε hk]
  rcases eq_or_lt_of_le hk with rfl | hk2; · norm_num
  have hX0 := ratFunc_X_ne_zero; have h1X0 := ratFunc_one_sub_X_ne_zero
  let XQ : RatFunc ℚ := RatFunc.X; let YQ : RatFunc ℚ := 1 - RatFunc.X
  have hterm_α : ∀ α ∈ Finset.range (k - 1),
      XQ ^ (k - 1) * YQ ^ (k - 1) * (ratFuncDerivQ^[α])
        (XQ ^ ε / (XQ * YQ) * diffRatFun a n 0 0 c (k - 1 - α) 1) =
      ∑ μ ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (α + 1),
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C
          ((ascPochInt ((μ : ℤ) + (α : ℤ) + 2 - (k : ℤ) + (ε : ℤ) - (β : ℤ)) β : ℚ) *
            (ascPochInt ((β : ℤ) + 1) (α - β) : ℚ) *
            thetaCoeff a n α₀ α₁ (k - 1 - α) 1 μ I T) *
          (Polynomial.X ^ ((μ : ℤ) + (α : ℤ) - (β : ℤ) + (ε : ℤ)).toNat *
            (1 - Polynomial.X) ^ (k - 2 - α + β))) := by
    intro α hα; have hα_lt : α < k - 1 := Finset.mem_range.mp hα
    set P := clearedPolyPos a n c (k - 1 - α) 1
    have hdeg : P.natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_clearedPolyPos_le a n c _ 1)
    have hdiff' : diffRatFun a n 0 0 c (k - 1 - α) 1 = XQ ^ (-((k - 2 - α : ℕ) : ℤ)) *
        algebraMap ℚ[X] (RatFunc ℚ)
          (∑ μ ∈ Finset.range (n + 1), Polynomial.C (P.coeff μ) * Polynomial.X ^ μ) := by
      have hcl := clearedPolyPos_eq_mul_diffRatFun a n 0 0 c (by omega : 1 ≤ k - 1 - α) le_rfl
      rw [show k - 1 - α - 1 = k - 2 - α by omega] at hcl
      rw [← Polynomial.as_sum_range_C_mul_X_pow' P hdeg, hcl, zpow_neg, zpow_natCast,
        inv_mul_cancel_left₀ (pow_ne_zero _ hX0)]
    have hmonom : XQ ^ ε / (XQ * YQ) * diffRatFun a n 0 0 c (k - 1 - α) 1 =
        ∑ μ ∈ Finset.range (n + 1), (P.coeff μ : RatFunc ℚ) *
          (XQ ^ ((μ : ℤ) + (α : ℤ) + 1 - (k : ℤ) + (ε : ℤ)) * YQ ^ (-1 : ℤ)) := by
      rw [hdiff', map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, eq_ratCast]
      rw [div_eq_mul_inv, mul_inv, ← zpow_natCast XQ ε, ← zpow_natCast XQ μ, ← zpow_neg_one XQ,
        ← zpow_neg_one YQ]
      have hz : XQ ^ (ε : ℤ) * XQ ^ (-1 : ℤ) * XQ ^ (-((k - 2 - α : ℕ) : ℤ)) * XQ ^ (μ : ℤ) =
          XQ ^ ((μ : ℤ) + (α : ℤ) + 1 - (k : ℤ) + (ε : ℤ)) := by
        rw [← zpow_add₀ hX0, ← zpow_add₀ hX0, ← zpow_add₀ hX0]; congr 1; omega
      linear_combination (P.coeff μ : RatFunc ℚ) * YQ ^ (-1 : ℤ) * hz
    rw [hmonom, ratFuncDerivQ_iterate_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [ratFuncDerivQ_iterate_const_mul, ratFuncDerivQ_iterate_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ_le : β ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
    rw [ratFuncDerivQ_iterate_X_zpow, ratFuncDerivQ_iterate_one_sub_X_inv,
      thetaCoeff_pos_eq a n α₀ α₁ (k - 1 - α) le_rfl]
    have hpoch2 : (α.choose β : RatFunc ℚ) * ((α - β).factorial : RatFunc ℚ) =
        (ascPochInt ((β : ℤ) + 1) (α - β) : RatFunc ℚ) := by
      have h := ascPochInt_pos_nat β (α - β); rw [Nat.add_sub_cancel' hβ_le] at h
      have hq := congrArg (Int.cast : ℤ → RatFunc ℚ) h
      simp only [Int.cast_mul, Int.cast_natCast] at hq; rw [hq, mul_comm]
    set eX : ℤ := ((μ : ℤ) + (α : ℤ) + 1 - (k : ℤ) + (ε : ℤ)) - (β : ℤ)
    have hclear : XQ ^ (k - 1) * YQ ^ (k - 1) * (XQ ^ eX * YQ ^ (-1 - ((α - β : ℕ) : ℤ))) =
        XQ ^ ((μ : ℤ) + (α : ℤ) - (β : ℤ) + (ε : ℤ)).toNat * YQ ^ (k - 2 - α + β) := by
      rw [← zpow_natCast XQ (k - 1), ← zpow_natCast YQ (k - 1), mul_mul_mul_comm,
        ← zpow_add₀ hX0, ← zpow_natCast, ← zpow_add₀ h1X0, ← zpow_natCast]
      congr 2 <;> dsimp [eX] <;> omega
    simp only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      eq_ratCast]
    rw [show eX + 1 = (μ : ℤ) + (α : ℤ) + 2 - (k : ℤ) + (ε : ℤ) - (β : ℤ) by dsimp [eX]; ring]
    push_cast
    set A : RatFunc ℚ :=
      (ascPochInt ((μ : ℤ) + (α : ℤ) + 2 - (k : ℤ) + (ε : ℤ) - (β : ℤ)) β : RatFunc ℚ)
    linear_combination A * (P.coeff μ : RatFunc ℚ) *
        (XQ ^ ((μ : ℤ) + (α : ℤ) - (β : ℤ) + (ε : ℤ)).toNat * YQ ^ (k - 2 - α + β)) * hpoch2 +
      A * ((α.choose β : RatFunc ℚ) * ((α - β).factorial : RatFunc ℚ)) *
        (P.coeff μ : RatFunc ℚ) * hclear
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm_α]
  simp only [← map_sum (algebraMap ℚ[X] (RatFunc ℚ))]; congr 1
  simp_rw [zeroInnerSum, map_sum Polynomial.C, Finset.sum_mul, Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ ↦ ⟨-1 - (x.1 : ℤ) + (x.2.2 : ℤ),
      ⟨(x.2.1 : ℤ) - (-1 - (x.1 : ℤ) + (x.2.2 : ℤ)) - (k : ℤ) + (ε : ℤ), x.1⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨α, ⟨μ, β⟩⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨α₁, ⟨μ₁, β₁⟩⟩ hx₁ ⟨α₂, ⟨μ₂, β₂⟩⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq; obtain ⟨hs, ht, rfl⟩ := heq
    obtain rfl : β₁ = β₂ := by omega
    obtain rfl : μ₁ = μ₂ := by omega
    rfl
  · rintro ⟨s', ⟨t', α⟩⟩ hy; simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    refine ⟨⟨α, ⟨(t' + s' - (ε : ℤ) + (k : ℤ)).toNat, (s' + (α : ℤ) + 1).toNat⟩⟩,
      by simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega, by omega⟩,
      by simp only [Sigma.mk.injEq, heq_eq_eq]; exact ⟨by omega, by omega, trivial⟩⟩
  · rintro ⟨α, ⟨μ, β⟩⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
    let s₀ : ℤ := -1 - (α : ℤ) + (β : ℤ); let t₀ : ℤ := (μ : ℤ) - s₀ - (k : ℤ) + (ε : ℤ)
    change _ = Polynomial.C ((ascPochInt (t₀ + 1) (s₀ + (α : ℤ) + 1).toNat : ℚ) *
      (ascPochInt (s₀ + (α : ℤ) + 2) (-s₀ - 1).toNat : ℚ) *
      thetaCoeff a n α₀ α₁ (k - 1 - α) 1 (t₀ + s₀ - (ε : ℤ) + (k : ℤ)).toNat I T) *
      (Polynomial.X ^ (t₀ + (k : ℤ) - 1).toNat * (1 - Polynomial.X) ^ (s₀ + (k : ℤ) - 1).toNat)
    rw [show t₀ + 1 = (μ : ℤ) + (α : ℤ) + 2 - (k : ℤ) + (ε : ℤ) - (β : ℤ) by dsimp [t₀, s₀]; ring,
      show (s₀ + (α : ℤ) + 1).toNat = β by dsimp [s₀]; omega,
      show s₀ + (α : ℤ) + 2 = (β : ℤ) + 1 by dsimp [s₀]; ring,
      show (-s₀ - 1).toNat = α - β by dsimp [s₀]; omega,
      show (t₀ + s₀ - (ε : ℤ) + (k : ℤ)).toNat = μ by dsimp [t₀, s₀]; omega,
      show (t₀ + (k : ℤ) - 1).toNat = ((μ : ℤ) + (α : ℤ) - (β : ℤ) + (ε : ℤ)).toNat by
        dsimp [t₀, s₀]; omega,
      show (s₀ + (k : ℤ) - 1).toNat = k - 2 - α + β by dsimp [s₀]; omega]
private lemma coeff_clearedPolyZero_basis (a n : ℕ) (α₀ α₁ : ℤ) {ε k : ℕ} (hε : ε ≤ 1)
    (hk : 1 ≤ k) (j I T : ℕ) :
    (clearedPolyZero a n (if ε = 0 then 1 else 0) (if ε = 0 then 0 else 1)
        (basisCoeff I T) k).coeff j =
      ∑ s' ∈ Finset.Icc (1 - (k : ℤ)) (-1),
        ∑ t' ∈ Finset.Icc (-s' - (k : ℤ) + (ε : ℤ)) ((n : ℤ) - s' - (k : ℤ) + (ε : ℤ)),
          (signedIntChoose (s' + (k : ℤ) - 1).toNat ((j : ℤ) - t' - (k : ℤ) + 1) : ℚ) *
            zeroInnerSum a n α₀ α₁ k ε s' t' I T := by
  rw [clearedPolyZero_basis_eq_sum_poly a n α₀ α₁ hε hk I T, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun s' hs' ↦ ?_
  rw [Finset.mem_Icc] at hs'; rw [map_sum]; refine Finset.sum_congr rfl fun t' ht' ↦ ?_
  rw [Finset.mem_Icc] at ht'; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  rw [coeff_X_pow_mul_one_sub_X_pow, Int.toNat_of_nonneg (by omega : 0 ≤ t' + (k : ℤ) - 1),
    show (j : ℤ) - (t' + (k : ℤ) - 1) = (j : ℤ) - t' - (k : ℤ) + 1 by ring, mul_comm]
private lemma thetaCoeff_zero_eq_sum_range_two (a n : ℕ) (α₀ α₁ : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (j I T : ℕ) :
    thetaCoeff a n α₀ α₁ k 0 j I T =
      ∑ ε ∈ Finset.range 2, ((if ε = 0 then α₀ else α₁ : ℤ) : ℚ) *
        ∑ s' ∈ Finset.Icc (1 - (k : ℤ)) (-1),
          ∑ t' ∈ Finset.Icc (-s' - (k : ℤ) + (ε : ℤ)) ((n : ℤ) - s' - (k : ℤ) + (ε : ℤ)),
            (signedIntChoose (s' + (k : ℤ) - 1).toNat ((j : ℤ) - t' - (k : ℤ) + 1) : ℚ) *
              zeroInnerSum a n α₀ α₁ k ε s' t' I T := by
  rw [thetaCoeff_zero_eq, clearedPolyZero_decomp, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [↓reduceIte, one_ne_zero, Int.ofNat_zero,
    Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have h0 := coeff_clearedPolyZero_basis a n α₀ α₁ (ε := 0) (by omega) hk j I T
  have h1 := coeff_clearedPolyZero_basis a n α₀ α₁ (ε := 1) (by omega) hk j I T
  simp only [↓reduceIte, one_ne_zero, Int.ofNat_zero] at h0 h1; rw [h0, h1]

/-- Explicit closed-form expansion for `thetaCoeff a n α₀ α₁ k 0 j I T` (`i = 0`, `1 ≤ k`)
in terms of `thetaCoeff` at `i = 1`, signed binomial coefficients, and rising factorials. -/
theorem thetaCoeff_zero_eq_sum (a n : ℕ) (α₀ α₁ : ℤ) {k : ℕ} (hk : 1 ≤ k) (j I T : ℕ) :
    thetaCoeff a n α₀ α₁ k 0 j I T =
      ∑ ε ∈ Finset.Icc (j + 2 - (n + k)) (min 1 j),
        ((if ε = 0 then α₀ else α₁ : ℤ) : ℚ) *
          ∑ s' ∈ Finset.Icc (1 - (k : ℤ)) (-1),
            ∑ t' ∈ Finset.Icc (-s' - (k : ℤ) + (ε : ℤ)) ((n : ℤ) - s' - (k : ℤ) + (ε : ℤ)),
              (signedIntChoose (s' + (k : ℤ) - 1).toNat ((j : ℤ) - t' - (k : ℤ) + 1) : ℚ) *
                ∑ α ∈ Finset.Icc (-1 - s').toNat (k - 2),
                  (ascPochInt (t' + 1) (s' + (α : ℤ) + 1).toNat : ℚ) *
                    (ascPochInt (s' + (α : ℤ) + 2) (-s' - 1).toNat : ℚ) *
                    thetaCoeff a n α₀ α₁ (k - 1 - α) 1
                      (t' + s' - (ε : ℤ) + (k : ℤ)).toNat I T := by
  rw [thetaCoeff_zero_eq_sum_range_two a n α₀ α₁ hk j I T]
  have hsub : Finset.Icc (j + 2 - (n + k)) (min 1 j) ⊆ Finset.range 2 := fun ε hε ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hε).2; omega)
  symm; dsimp only [zeroInnerSum]; refine Finset.sum_subset hsub fun ε hε hnot ↦ ?_
  rw [Finset.mem_range] at hε; rw [Finset.mem_Icc, not_and_or] at hnot
  suffices hzero : ∀ s' ∈ Finset.Icc (1 - (k : ℤ)) (-1),
      ∀ t' ∈ Finset.Icc (-s' - (k : ℤ) + (ε : ℤ)) ((n : ℤ) - s' - (k : ℤ) + (ε : ℤ)),
        signedIntChoose (s' + (k : ℤ) - 1).toNat ((j : ℤ) - t' - (k : ℤ) + 1) = 0 by
    rw [Finset.sum_eq_zero fun s' hs' ↦ Finset.sum_eq_zero fun t' ht' ↦ by
      rw [hzero s' hs' t' ht', Int.cast_zero, zero_mul], mul_zero]
  intro s' hs' t' ht'; rw [Finset.mem_Icc] at hs' ht'; rw [signedIntChoose_def]
  rcases hnot with hlow | hhigh
  · split_ifs with h0; · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rfl
  · exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)

end StepTwo

/-! ### Common Denominator `deltaDenom`, Integrality, Archimedean Bounds, and Counterexample -/

section PropGene

/-- The common denominator `δ_k = (lcm(1, ..., k))^2 * Δ_{a, max(k, n)}` clearing
`(1 / (k - 1)!) * ϑ_{k, i, j, I, T}` for all `0 ≤ i ≤ a`, `j`, `I`, and `T`. -/
def deltaDenom (a n k : ℕ) : ℕ := (Nat.lcmUpto k) ^ 2 * deltaArith a (max k n)

/-- Definitional equation for `deltaDenom`. -/
theorem deltaDenom_def (a n k : ℕ) :
    deltaDenom a n k = (Nat.lcmUpto k) ^ 2 * deltaArith a (max k n) := by rfl

/-- Strict positivity of `deltaDenom a n k` for all `a, n, k : ℕ`. -/
theorem deltaDenom_pos (a n k : ℕ) : 0 < deltaDenom a n k :=
  mul_pos (pow_pos (Nat.lcmUpto_pos k) 2) (deltaArith_pos a (max k n))

/-- Uniform asymptotic upper bound on `deltaDenom`: for fixed `a ≥ 1` and all sufficiently large
`n`, `deltaDenom a n k ≤ (exp 3 * (a + 1)) ^ max n k` simultaneously for all `k ≥ 1`. -/
theorem deltaDenom_eventually_le {a : ℕ} (ha : 1 ≤ a) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k →
      ((deltaDenom a n k : ℕ) : ℝ) ≤ (Real.exp 3 * ((a : ℝ) + 1)) ^ max n k := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (eventually_lcmUpto_sq_mul_deltaArith_le ha)
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn k _hk ↦ ?_⟩
  set N : ℕ := max n k
  have hlcm := Nat.le_of_dvd (Nat.lcmUpto_pos N) (Nat.lcmUpto_dvd_lcmUpto (le_max_right n k))
  have hnat : deltaDenom a n k ≤ Nat.lcmUpto N ^ 2 * deltaArith a N := by
    rw [deltaDenom_def, Nat.max_comm k n]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlcm 2)
  exact (Nat.cast_le.mpr hnat).trans (hn₀ N (hn.trans (le_max_left n k)))

private lemma natCast_q_ne_zero {m : ℕ} (hm : 0 < m) : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
private lemma sum_isInt {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ x ∈ S, ∃ z : ℤ, f x = (z : ℚ)) : ∃ z : ℤ, ∑ x ∈ S, f x = (z : ℚ) := by
  refine ⟨∑ x ∈ S.attach, Classical.choose (hf x.1 x.2), ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach S f]
  exact Finset.sum_congr rfl fun x _ ↦ Classical.choose_spec (hf x.1 x.2)
private lemma abs_sum_mul_div_le {ι : Type*} (S : Finset ι) (w g : ι → ℚ) {F B : ℚ}
    (hF : 0 ≤ F) (hg : ∀ x ∈ S, |g x| / F ≤ B) :
    |∑ x ∈ S, w x * g x| / F ≤ (∑ x ∈ S, |w x|) * B := by
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hF).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]; refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg _)
private lemma factorial_pred_split {k α : ℕ} (hk2 : 2 ≤ k) (hα : α ≤ k - 2) :
    (k - 1).factorial =
      ((k - 1) * (k - 2).choose α) * (α.factorial * (k - 2 - α).factorial) := by
  have h1 : (k - 1).factorial = (k - 1) * (k - 2).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 1), Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k - 1), show k - 1 - 1 = k - 2 by omega]
  rw [h1, ← Nat.choose_mul_factorial_mul_factorial hα]; ring
private lemma prod_Icc_one_sub_eq_descFactorial {M T : ℕ} (hM : M ≤ T) :
    ∏ m ∈ Finset.Icc 1 M, ((T : ℤ) + 1 - (m : ℤ)) = (M.factorial : ℤ) * (T.choose M : ℤ) := by
  have himg : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩
  rw [himg, Finset.prod_image (fun _ _ _ _ _ ↦ by omega)]
  have hterm : ∀ r ∈ Finset.range M, ((T : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) = ((T - r : ℕ) : ℤ) :=
    fun r hr ↦ by have := Finset.mem_range.mp hr; omega
  rw [Finset.prod_congr rfl hterm, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; rfl
private lemma prod_Icc_erase_eq_signed_factorials {k T : ℕ} (hk : 2 ≤ k) (hT : T ≤ k - 2) :
    ∏ m ∈ (Finset.Icc 1 (k - 1)).erase (T + 1), ((T : ℤ) + 1 - (m : ℤ)) =
      (-1 : ℤ) ^ (k - 2 - T) * (T.factorial : ℤ) * ((k - 2 - T).factorial : ℤ) := by
  have hpart : (Finset.Icc 1 (k - 1)).erase (T + 1) =
      Finset.Icc 1 T ∪ Finset.Icc (T + 2) (k - 1) := by
    ext m; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 T) (Finset.Icc (T + 2) (k - 1)) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
  have hright : ∏ m ∈ Finset.Icc (T + 2) (k - 1), ((T : ℤ) + 1 - (m : ℤ)) =
      (-1 : ℤ) ^ (k - 2 - T) * ((k - 2 - T).factorial : ℤ) := by
    have himg : Finset.Icc (T + 2) (k - 1) = (Finset.range (k - 2 - T)).image (T + 2 + ·) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - (T + 2), by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩
    rw [himg, Finset.prod_image (fun _ _ _ _ _ ↦ by omega)]
    have hterm : ∀ r ∈ Finset.range (k - 2 - T),
        ((T : ℤ) + 1 - ((T + 2 + r : ℕ) : ℤ)) = (-1 : ℤ) * ((r + 1 : ℕ) : ℤ) :=
      fun _ _ ↦ by push_cast; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [hpart, Finset.prod_union hdisj, prod_Icc_one_sub_eq_descFactorial le_rfl, Nat.choose_self,
    hright]; push_cast; ring
private lemma prod_sub_dvd_deltaArith {a n k T : ℕ} (hTn : T ≤ n) {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 (k - 1)) (hU_card : U.card ≤ a) (hU_not : T + 1 ∉ U) :
    (∏ m ∈ U, ((T : ℤ) + 1 - (m : ℤ)).natAbs) ∣ deltaArith a (max k n) := by
  let f : ℕ → ℤ := fun m ↦ (T : ℤ) + 1 - (m : ℤ)
  have hf_inj : Set.InjOn f U := fun m₁ _ m₂ _ heq ↦ by dsimp [f] at heq; omega
  rw [← Finset.prod_image (f := Int.natAbs) (g := f) hf_inj]
  refine prod_dvd_deltaArith (Finset.card_image_le.trans hU_card) (fun x hx ↦ ?_)
    (fun x hx y hy ↦ ?_)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    have hmI := Finset.mem_Icc.mp (hU_sub hm); have hne : m ≠ T + 1 := fun h ↦ hU_not (h ▸ hm)
    exact ⟨by dsimp [f]; omega, abs_le.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩⟩
  · obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hy
    have := Finset.mem_Icc.mp (hU_sub hm₁); have := Finset.mem_Icc.mp (hU_sub hm₂)
    dsimp [f]; omega
private lemma kappaFactor_integrality_and_bound {a n k ℓ T : ℕ} (hk : 1 ≤ k) (hℓa : ℓ ≤ a)
    (hTn : T ≤ n) {h : List ℕ} (hh : h ∈ compSet ℓ k) :
    (∃ z : ℤ, ((Nat.lcmUpto k * deltaArith a (max k n) : ℕ) : ℚ) /
      ((k - 1).factorial : ℚ) * kappaFactor T k h = (z : ℚ)) ∧
    |kappaFactor T k h| / ((k - 1).factorial : ℚ) ≤ (2 ^ n : ℚ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [show kappaFactor T 1 h = 1 by simp [kappaFactor_def]]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, abs_one]
    exact ⟨⟨(Nat.lcmUpto 1 * deltaArith a (max 1 n) : ℕ), by push_cast; rfl⟩,
      by exact_mod_cast Nat.one_le_two_pow⟩
  set S := (prefixSums h).toFinset
  obtain ⟨hS_sub, hS_card0⟩ := prefixSums_spec hh; have hS_card : S.card ≤ a := hS_card0.trans hℓa
  have hfac_pos : (0 : ℚ) < ((k - 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  let f : ℕ → ℤ := fun m ↦ (T : ℤ) + 1 - (m : ℤ)
  by_cases hTk : k - 1 ≤ T
  · have hf_pos : ∀ m ∈ S, 1 ≤ f m ∧ f m ≤ (T : ℤ) := fun m hm ↦ by
      have := Finset.mem_Icc.mp (hS_sub hm); dsimp [f]; omega
    have hnot_T1 : T + 1 ∉ S := fun hm ↦ by have := Finset.mem_Icc.mp (hS_sub hm); omega
    obtain ⟨q_del, hq_del⟩ := prod_sub_dvd_deltaArith hTn hS_sub hS_card hnot_T1
    set D : ℕ := ∏ m ∈ S, (f m).natAbs
    have hD_pos : 0 < D := Finset.prod_pos fun m hm ↦ by have := hf_pos m hm; omega
    have hD0 := natCast_q_ne_zero hD_pos
    have hD_cast : (D : ℚ) = ∏ m ∈ S, ((T : ℚ) + 1 - (m : ℚ)) := by
      dsimp [D]; push_cast; refine Finset.prod_congr rfl fun m hm ↦ ?_
      simpa [f] using congrArg (Int.cast : ℤ → ℚ)
        (Int.natAbs_of_nonneg (by have := (hf_pos m hm).1; omega : 0 ≤ f m))
    have hsplit : kappaFactor T k h * (D : ℚ) =
        ((k - 1).factorial : ℚ) * (T.choose (k - 1) : ℚ) := by
      rw [kappaFactor_def, hD_cast, Finset.prod_sdiff hS_sub]
      simpa using congrArg (Int.cast : ℤ → ℚ) (prod_Icc_one_sub_eq_descFactorial hTk)
    have hkap_eq : kappaFactor T k h / ((k - 1).factorial : ℚ) =
        (T.choose (k - 1) : ℚ) / (D : ℚ) := by field_simp [hfac_pos.ne', hD0]; linarith
    refine ⟨⟨(Nat.lcmUpto k * T.choose (k - 1) * q_del : ℕ), ?_⟩, ?_⟩
    · rw [show kappaFactor T k h = ((k - 1).factorial : ℚ) * ((T.choose (k - 1) : ℚ) / (D : ℚ)) by
          rw [← hkap_eq, mul_div_cancel₀ _ hfac_pos.ne'], hq_del]
      push_cast; field_simp [hfac_pos.ne', hD0]
    · have hkap_nn : 0 ≤ kappaFactor T k h := Finset.prod_nonneg fun m hm ↦ by
        have hm' := Finset.mem_Icc.mp (Finset.sdiff_subset hm)
        have : (m : ℚ) ≤ (T : ℚ) := by exact_mod_cast hm'.2.trans hTk
        linarith
      rw [abs_of_nonneg hkap_nn, hkap_eq]
      have hch := (Nat.choose_le_two_pow T (k - 1)).trans (Nat.pow_le_pow_right (by omega) hTn)
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one
        (by exact_mod_cast hD_pos)).trans (by rw [div_one]; exact_mod_cast hch)
  · have hTk2 : T ≤ k - 2 := by omega
    by_cases hm0 : T + 1 ∈ S
    · set S' := S.erase (T + 1)
      have hsdiff : (Finset.Icc 1 (k - 1)) \ S =
          ((Finset.Icc 1 (k - 1)).erase (T + 1)) \ S' := by
        ext m; simp only [S', Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun heq ↦ h2 (heq ▸ hm0), h1⟩, fun h ↦ h2 h.2⟩,
          fun ⟨⟨hne, h1⟩, h2⟩ ↦ ⟨h1, fun hS ↦ h2 ⟨hne, hS⟩⟩⟩
      have hS'_sub : S' ⊆ (Finset.Icc 1 (k - 1)).erase (T + 1) :=
        Finset.erase_subset_erase (T + 1) hS_sub
      have hdvd_del := prod_sub_dvd_deltaArith hTn ((Finset.erase_subset _ S).trans hS_sub)
        (Finset.card_erase_le.trans hS_card) (Finset.notMem_erase (T + 1) S)
      set P_S' : ℤ := ∏ m ∈ S', f m
      have hP_ne0 : P_S' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
        have := (Finset.mem_erase.mp (hS'_sub hm)).1; dsimp [f]; omega
      have hP_abs : P_S'.natAbs = ∏ m ∈ S', (f m).natAbs := by
        dsimp [P_S']; induction S' using Finset.cons_induction with
        | empty => simp
        | cons x s _ ih => rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, ih]
      obtain ⟨z_del, hz_del⟩ : P_S' ∣ (deltaArith a (max k n) : ℤ) :=
        Int.natAbs_dvd_natAbs.mp (by rw [hP_abs, Int.natAbs_natCast]; exact hdvd_del)
      obtain ⟨q_lcm, hq_lcm⟩ := mul_choose_dvd_lcmUpto hk2 hTk2
      have hprod_split : kappaFactor T k h * (P_S' : ℚ) =
          (-1 : ℚ) ^ (k - 2 - T) * (T.factorial : ℚ) * ((k - 2 - T).factorial : ℚ) := by
        rw [kappaFactor_def, hsdiff, show (P_S' : ℚ) = ∏ m ∈ S', ((T : ℚ) + 1 - (m : ℚ)) by
          dsimp [P_S', f]; push_cast; rfl, Finset.prod_sdiff hS'_sub]
        exact_mod_cast prod_Icc_erase_eq_signed_factorials hk2 hTk2
      have hP_q0 : (P_S' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hP_ne0
      have hk1_q0 := natCast_q_ne_zero (show 0 < k - 1 by omega)
      have hch_q0 := natCast_q_ne_zero (Nat.choose_pos hTk2)
      have hbin_pos : 0 < (k - 1) * (k - 2).choose T :=
        Nat.mul_pos (by omega) (Nat.choose_pos hTk2)
      have htf_q0 := natCast_q_ne_zero (Nat.mul_pos (Nat.factorial_pos T)
        (Nat.factorial_pos (k - 2 - T)))
      let denQ : ℚ := (((k - 1) * (k - 2).choose T : ℕ) : ℚ) * (P_S' : ℚ)
      have hkap_div : kappaFactor T k h / ((k - 1).factorial : ℚ) =
          (-1 : ℚ) ^ (k - 2 - T) / denQ := by
        dsimp [denQ]; rw [factorial_pred_split hk2 hTk2]; push_cast
        field_simp [hP_q0, hk1_q0, hch_q0, htf_q0]; push_cast at htf_q0 ⊢
        linear_combination hprod_split
      refine ⟨⟨(-1 : ℤ) ^ (k - 2 - T) * (q_lcm : ℤ) * z_del, ?_⟩, ?_⟩
      · rw [show kappaFactor T k h = ((k - 1).factorial : ℚ) * ((-1 : ℚ) ^ (k - 2 - T) / denQ) by
            rw [← hkap_div, mul_div_cancel₀ _ hfac_pos.ne'], hq_lcm]
        have hz_q : ((deltaArith a (max k n) : ℕ) : ℚ) = (P_S' : ℚ) * (z_del : ℚ) := by
          exact_mod_cast hz_del
        dsimp [denQ]; push_cast; rw [hz_q]
        field_simp [hfac_pos.ne', hP_q0, hk1_q0, hch_q0]
      · have hden_ge1 : (1 : ℚ) ≤ |denQ| := by
          dsimp [denQ]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← Int.cast_abs]
          have h1 : (1 : ℚ) ≤ (((k - 1) * (k - 2).choose T : ℕ) : ℚ) := by exact_mod_cast hbin_pos
          have h2 : (1 : ℚ) ≤ ((|P_S'| : ℤ) : ℚ) := by exact_mod_cast Int.one_le_abs hP_ne0
          nlinarith
        rw [← abs_of_pos hfac_pos, ← abs_div, hkap_div, abs_div, abs_neg_one_pow]
        exact (div_le_div_of_nonneg_left zero_le_one zero_lt_one hden_ge1).trans
          (by rw [div_one]; exact_mod_cast Nat.one_le_two_pow)
    · have hkap0 : kappaFactor T k h = 0 := Finset.prod_eq_zero
        (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm0⟩) (by push_cast; ring)
      rw [hkap0, mul_zero, abs_zero, zero_div]; exact ⟨⟨0, by simp⟩, by positivity⟩

/-- Stronger denominator integrality for `i ≥ 1`: `Nat.lcmUpto k * deltaArith a (max k n)` clears
`(1 / (k - 1)!) * thetaCoeff a n α₀ α₁ k i j I T`. -/
theorem thetaCoeff_pos_mul_lcm_deltaArith_isInt (a n : ℕ) (α₀ α₁ : ℤ) {k i : ℕ}
    (hk : 1 ≤ k) (hi : 1 ≤ i) (j I T : ℕ) :
    ∃ z : ℤ, ((Nat.lcmUpto k * deltaArith a (max k n) : ℕ) : ℚ) /
      ((k - 1).factorial : ℚ) * thetaCoeff a n α₀ α₁ k i j I T = (z : ℚ) := by
  by_cases hin : 1 ≤ I ∧ I ≤ a ∧ T ≤ n; swap
  · rw [thetaCoeff_eq_zero_of_out_init a n α₀ α₁ k i j I T (by omega)]; exact ⟨0, by simp⟩
  obtain ⟨hI1, hIa, hTn⟩ := hin
  rw [thetaCoeff_pos_eq_sum_kappaFactor a n α₀ α₁ hk hi hI1 hIa hTn j]; split_ifs with hcond
  · rw [← mul_assoc, mul_comm _ ((-1 : ℚ) ^ (I - i)), mul_assoc, Finset.mul_sum]
    obtain ⟨z₀, hz₀⟩ := sum_isInt (compSet (I - i) k) _ fun h hh ↦
      (kappaFactor_integrality_and_bound hk (by omega : I - i ≤ a) hTn hh).1
    exact ⟨(-1 : ℤ) ^ (I - i) * z₀, by rw [hz₀, Int.cast_mul, Int.cast_pow]; simp⟩
  · exact ⟨0, by simp⟩

/-- Integrality of `(deltaDenom / (k - 1)!) * thetaCoeff` for `k ≥ 1`. -/
theorem thetaCoeff_mul_deltaDenom_isInt (a n : ℕ) (α₀ α₁ : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (i j I T : ℕ) : ∃ z : ℤ, (deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ) *
      thetaCoeff a n α₀ α₁ k i j I T = (z : ℚ) := by
  by_cases hi0 : i = 0; swap
  · obtain ⟨z₁, hz₁⟩ := thetaCoeff_pos_mul_lcm_deltaArith_isInt a n α₀ α₁
      (k := k) (i := i) hk (by omega) j I T
    exact ⟨(Nat.lcmUpto k : ℤ) * z₁,
      by rw [Int.cast_mul, Int.cast_natCast, ← hz₁, deltaDenom_def, sq]; push_cast; ring⟩
  subst hi0; rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [thetaCoeff_zero_eq, clearedPolyZero_one, Polynomial.coeff_zero, mul_zero]
    exact ⟨0, by simp⟩
  let Is := Finset.Icc (1 - (k : ℤ)) (-1)
  let It (ε : ℕ) (s' : ℤ) :=
    Finset.Icc (-s' - (k : ℤ) + (ε : ℤ)) ((n : ℤ) - s' - (k : ℤ) + (ε : ℤ))
  have hinner_int : ∀ ε ∈ Finset.range 2, ∀ s' ∈ Is, ∀ t' ∈ It ε s',
      ∃ z : ℤ, (deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ) *
        zeroInnerSum a n α₀ α₁ k ε s' t' I T = (z : ℚ) := by
    intro ε _ s' hs' t' _; rw [zeroInnerSum, Finset.mul_sum]
    refine sum_isInt (Finset.Icc (-1 - s').toNat (k - 2)) _ fun α hα ↦ ?_
    rw [Finset.mem_Icc] at hs' hα
    set u : ℕ := (s' + (α : ℤ) + 1).toNat; set v : ℕ := (-s' - 1).toNat
    let j₀ : ℕ := (t' + s' - (ε : ℤ) + (k : ℤ)).toNat
    obtain ⟨M, hM⟩ := poch_pair_eq_factorial_mul t' u v; rw [show u + v = α by omega] at hM
    obtain ⟨z₁, hz₁⟩ := thetaCoeff_pos_mul_lcm_deltaArith_isInt a n α₀ α₁
      (k := k - 1 - α) (i := 1) (by omega) le_rfl j₀ I T
    rw [show k - 1 - α - 1 = k - 2 - α by omega] at hz₁
    obtain ⟨q₁, hq₁⟩ := Nat.lcmUpto_dvd_lcmUpto (show k - 1 - α ≤ k by omega)
    obtain ⟨q₂, hq₂⟩ := deltaArith_dvd_of_le (a := a) (show max (k - 1 - α) n ≤ max k n by omega)
    obtain ⟨q₃, hq₃⟩ := mul_choose_dvd_lcmUpto hk2 hα.2
    have hsq : Nat.lcmUpto k ^ 2 =
        ((k - 1) * (k - 2).choose α * q₃) * (Nat.lcmUpto (k - 1 - α) * q₁) := by
      rw [sq, ← hq₃, ← hq₁]
    have hl1_ne0 := natCast_q_ne_zero (Nat.lcmUpto_pos (k - 1 - α))
    have hda_ne0 := natCast_q_ne_zero (deltaArith_pos a (max (k - 1 - α) n))
    have hk1_ne0 := natCast_q_ne_zero (show 0 < k - 1 by omega)
    have hch_ne0 := natCast_q_ne_zero (Nat.choose_pos hα.2)
    have hsubf_ne0 := natCast_q_ne_zero (Nat.factorial_pos (k - 2 - α))
    have haf_ne0 := natCast_q_ne_zero (Nat.factorial_pos α)
    have htheta_eq : thetaCoeff a n α₀ α₁ (k - 1 - α) 1 j₀ I T =
        (z₁ : ℚ) * ((k - 2 - α).factorial : ℚ) / (((Nat.lcmUpto (k - 1 - α) : ℕ) : ℚ) *
          ((deltaArith a (max (k - 1 - α) n) : ℕ) : ℚ)) := by
      push_cast at hz₁; field_simp [hl1_ne0, hda_ne0, hsubf_ne0] at hz₁ ⊢; linarith
    refine ⟨(q₃ : ℤ) * (q₁ : ℤ) * (q₂ : ℤ) * M * z₁, ?_⟩
    have hM_q : (ascPochInt (t' + 1) u : ℚ) * (ascPochInt ((u : ℤ) + 1) v : ℚ) =
        (α.factorial : ℚ) * (M : ℚ) := by exact_mod_cast hM
    rw [show s' + (α : ℤ) + 2 = (u : ℤ) + 1 by omega, hM_q, htheta_eq, deltaDenom_def, hsq,
      hq₂, factorial_pred_split hk2 hα.2]
    push_cast; field_simp [hl1_ne0, hda_ne0, hk1_ne0, hch_ne0, hsubf_ne0, haf_ne0]
  rw [thetaCoeff_zero_eq_sum_range_two a n α₀ α₁ hk j I T, Finset.mul_sum]
  refine sum_isInt (Finset.range 2) _ fun ε hε ↦ ?_
  rw [← mul_assoc, mul_comm _ (((if ε = 0 then α₀ else α₁ : ℤ) : ℚ)), mul_assoc]
  have hs_int : ∃ z_ε : ℤ, (deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ) *
      ∑ s' ∈ Is, ∑ t' ∈ It ε s',
        (signedIntChoose (s' + (k : ℤ) - 1).toNat ((j : ℤ) - t' - (k : ℤ) + 1) : ℚ) *
          zeroInnerSum a n α₀ α₁ k ε s' t' I T = (z_ε : ℚ) := by
    rw [Finset.mul_sum]; refine sum_isInt Is _ fun s' hs' ↦ ?_
    rw [Finset.mul_sum]; refine sum_isInt _ _ fun t' ht' ↦ ?_
    rw [← mul_assoc, mul_comm _ (signedIntChoose _ _ : ℚ), mul_assoc]
    obtain ⟨z_t, hz_t⟩ := hinner_int ε hε s' hs' t' ht'
    exact ⟨signedIntChoose (s' + (k : ℤ) - 1).toNat ((j : ℤ) - t' - (k : ℤ) + 1) * z_t,
      by rw [hz_t, Int.cast_mul]⟩
  obtain ⟨z_ε, hz_ε⟩ := hs_int
  exact ⟨(if ε = 0 then α₀ else α₁) * z_ε, by rw [hz_ε, Int.cast_mul]⟩
/-- Integer linearity coefficient `(deltaDenom a n k / (k - 1)!) * thetaCoeff a n α₀ α₁ k i j I T`
in `ℤ` for `k ≥ 1` (`0` at `k = 0`). -/
noncomputable def thetaIntCoeff (a n : ℕ) (α₀ α₁ : ℤ) (k i j I T : ℕ) : ℤ :=
  if hk : 1 ≤ k then
    Classical.choose (thetaCoeff_mul_deltaDenom_isInt a n α₀ α₁ hk i j I T)
  else 0
/-- Coercion identity for `thetaIntCoeff` when `1 ≤ k`. -/
@[simp] theorem cast_thetaIntCoeff (a n : ℕ) (α₀ α₁ : ℤ) {k : ℕ} (hk : 1 ≤ k) (i j I T : ℕ) :
    ((thetaIntCoeff a n α₀ α₁ k i j I T : ℤ) : ℚ) =
      (deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ) * thetaCoeff a n α₀ α₁ k i j I T := by
  simp only [thetaIntCoeff, hk, ↓reduceDIte]
  exact (Classical.choose_spec (thetaCoeff_mul_deltaDenom_isInt a n α₀ α₁ hk i j I T)).symm
private lemma abs_thetaCoeff_pos_div_le (a n : ℕ) (α₀ α₁ : ℤ) {k i : ℕ} (hk : 1 ≤ k)
    (hi : 1 ≤ i) (j I T : ℕ) :
    |thetaCoeff a n α₀ α₁ k i j I T| / ((k - 1).factorial : ℚ) ≤ ((k ^ a * 2 ^ n : ℕ) : ℚ) := by
  have hfac_pos : (0 : ℚ) < ((k - 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  by_cases hin : 1 ≤ I ∧ I ≤ a ∧ T ≤ n; swap
  · rw [thetaCoeff_eq_zero_of_out_init a n α₀ α₁ k i j I T (by omega)]; simp
  obtain ⟨hI1, hIa, hTn⟩ := hin
  rw [thetaCoeff_pos_eq_sum_kappaFactor a n α₀ α₁ hk hi hI1 hIa hTn j]; split_ifs with hcond
  · rw [abs_mul, abs_neg_one_pow, one_mul]
    have hcard : ((compSet (I - i) k).card : ℚ) ≤ (k ^ a : ℚ) := by
      exact_mod_cast (card_compSet_le (I - i) k).trans (Nat.pow_le_pow_right hk (by omega))
    have hsum := abs_sum_mul_div_le (compSet (I - i) k) (fun _ ↦ 1) (kappaFactor T k)
      hfac_pos.le fun h hh ↦
        (kappaFactor_integrality_and_bound hk (by omega : I - i ≤ a) hTn hh).2
    simp only [one_mul, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
      (by push_cast; rfl))
  · simp
/-- Archimedean upper bound on `(deltaDenom a n k / (k - 1)!) * thetaCoeff a n α₀ α₁ k i j I T`
when `1 ≤ k` and `1 ≤ i`. -/
theorem abs_thetaCoeff_pos_le (a n : ℕ) (α₀ α₁ : ℤ) {k i : ℕ} (hk : 1 ≤ k)
    (hi : 1 ≤ i) (j I T : ℕ) :
    |((deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ)) * thetaCoeff a n α₀ α₁ k i j I T| ≤
      ((k ^ a * 2 ^ n * deltaDenom a n k : ℕ) : ℚ) := by
  have hfac_pos : (0 : ℚ) < ((k - 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (deltaDenom a n k)), abs_of_pos hfac_pos,
    div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (abs_thetaCoeff_pos_div_le a n α₀ α₁ hk hi j I T)
    (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)
/-- Archimedean upper bound on `(deltaDenom a n k / (k - 1)!) * thetaCoeff a n α₀ α₁ k 0 j I T`
when `1 ≤ k` (`i = 0`, using `max |α₀| |α₁|`). -/
theorem abs_thetaCoeff_zero_le (a n : ℕ) (α₀ α₁ : ℤ) {k : ℕ} (hk : 1 ≤ k) (j I T : ℕ) :
    |((deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ)) * thetaCoeff a n α₀ α₁ k 0 j I T| ≤
      ((max |α₀| |α₁| : ℤ) : ℚ) * ((k ^ (a + 1) * 8 ^ max n k * deltaDenom a n k : ℕ) : ℚ) := by
  have hmax_nn : (0 : ℚ) ≤ ((max |α₀| |α₁| : ℤ) : ℚ) := by
    exact_mod_cast le_max_of_le_left (abs_nonneg α₀)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [thetaCoeff_zero_eq, clearedPolyZero_one, Polynomial.coeff_zero, mul_zero, abs_zero]
    positivity
  let F : ℚ := ((k - 1).factorial : ℚ)
  have hfac_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
  suffices hdiv : |thetaCoeff a n α₀ α₁ k 0 j I T| / F ≤
      ((max |α₀| |α₁| : ℤ) : ℚ) * ((k ^ (a + 1) * 8 ^ max n k : ℕ) : ℚ) by
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (deltaDenom a n k)), abs_of_pos hfac_pos,
      div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)
  set B : ℚ := ((k ^ a * 2 ^ n * 2 ^ max n k : ℕ) : ℚ); have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  let Is := Finset.Icc (1 - (k : ℤ)) (-1)
  let It (ε : ℕ) (s' : ℤ) :=
    Finset.Icc (-s' - (k : ℤ) + (ε : ℤ)) ((n : ℤ) - s' - (k : ℤ) + (ε : ℤ))
  have hinner_α : ∀ ε ∈ Finset.range 2, ∀ s' ∈ Is, ∀ t' ∈ It ε s',
      |zeroInnerSum a n α₀ α₁ k ε s' t' I T| / F ≤ B := by
    intro ε hε s' hs' t' ht'; rw [Finset.mem_range] at hε; rw [Finset.mem_Icc] at hs' ht'
    let j₀ : ℕ := (t' + s' - (ε : ℤ) + (k : ℤ)).toNat
    have hterm : ∀ α ∈ Finset.Icc (-1 - s').toNat (k - 2),
        |(ascPochInt (t' + 1) (s' + (α : ℤ) + 1).toNat : ℚ) *
          (ascPochInt (s' + (α : ℤ) + 2) (-s' - 1).toNat : ℚ) *
          thetaCoeff a n α₀ α₁ (k - 1 - α) 1 j₀ I T| / F ≤ B / ((k - 1 : ℕ) : ℚ) := by
      intro α hα; rw [Finset.mem_Icc] at hα
      set u : ℕ := (s' + (α : ℤ) + 1).toNat; set v : ℕ := (-s' - 1).toNat
      have hpoch_le : |(ascPochInt (t' + 1) u : ℚ) * (ascPochInt ((u : ℤ) + 1) v : ℚ)| ≤
          (α.factorial : ℚ) * (2 : ℚ) ^ max n k := by
        have hz := abs_poch_pair_le (t' := t') (u := u) (v := v) (N := n) (K := k)
          (by omega) (by omega)
        rw [show u + v = α by omega] at hz; rw [← Int.cast_mul, ← Int.cast_abs]; exact_mod_cast hz
      have hpos_bound : |thetaCoeff a n α₀ α₁ (k - 1 - α) 1 j₀ I T| ≤
          ((k - 2 - α).factorial : ℚ) * ((k ^ a * 2 ^ n : ℕ) : ℚ) := by
        have hsubf_pos : (0 : ℚ) < ((k - 2 - α).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_pos _
        have hp := abs_thetaCoeff_pos_div_le a n α₀ α₁ (k := k - 1 - α) (i := 1)
          (by omega) le_rfl j₀ I T
        rw [show k - 1 - α - 1 = k - 2 - α by omega, div_le_iff₀ hsubf_pos] at hp
        have hka : (((k - 1 - α) ^ a * 2 ^ n : ℕ) : ℚ) ≤ ((k ^ a * 2 ^ n : ℕ) : ℚ) := by
          exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
        exact (hp.trans (mul_le_mul_of_nonneg_right hka hsubf_pos.le)).trans_eq (mul_comm _ _)
      have hfac_le : α.factorial * (k - 2 - α).factorial * (k - 1) ≤ 1 * (k - 1).factorial := by
        rw [one_mul, factorial_pred_split hk2 hα.2, mul_comm _ (k - 1)]
        exact (Nat.mul_le_mul_right _
          (Nat.le_mul_of_pos_right _ (Nat.choose_pos hα.2))).trans_eq (by ring)
      have hratio : ((α.factorial : ℚ) * ((k - 2 - α).factorial : ℚ)) / F ≤
          1 / ((k - 1 : ℕ) : ℚ) := by
        have hk1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < k - 1 by omega)
        rw [div_le_div_iff₀ hfac_pos hk1_pos]; dsimp [F]; exact_mod_cast hfac_le
      rw [show s' + (α : ℤ) + 2 = (u : ℤ) + 1 by omega, abs_mul]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul hpoch_le hpos_bound (abs_nonneg _) (by positivity)) hfac_pos.le).trans ?_
      rw [show ((α.factorial : ℚ) * (2 : ℚ) ^ max n k) *
          (((k - 2 - α).factorial : ℚ) * ((k ^ a * 2 ^ n : ℕ) : ℚ)) / F =
          (((α.factorial : ℚ) * ((k - 2 - α).factorial : ℚ)) / F) * B by
        dsimp [B]; push_cast; ring]
      exact (mul_le_mul_of_nonneg_right hratio hB_nn).trans_eq (by ring)
    have hcard_α : ((Finset.Icc (-1 - s').toNat (k - 2)).card : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by
      have hsub : Finset.Icc (-1 - s').toNat (k - 2) ⊆ Finset.range (k - 1) := fun x hx ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range (k - 1)).le
    rw [zeroInnerSum]
    have hsum := abs_sum_mul_div_le (Finset.Icc (-1 - s').toNat (k - 2)) (fun _ ↦ 1) _
      hfac_pos.le hterm
    simp only [one_mul, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum.trans ((mul_le_mul_of_nonneg_right hcard_α
      (div_nonneg hB_nn (Nat.cast_nonneg _))).trans_eq
        (mul_div_cancel₀ B (natCast_q_ne_zero (by omega))))
  let epsSum (ε : ℕ) : ℚ := ∑ s' ∈ Is, ∑ t' ∈ It ε s',
    (signedIntChoose (s' + (k : ℤ) - 1).toNat ((j : ℤ) - t' - (k : ℤ) + 1) : ℚ) *
      zeroInnerSum a n α₀ α₁ k ε s' t' I T
  have hinner_ε : ∀ ε ∈ Finset.range 2, |epsSum ε| / F ≤ ((k : ℚ) * (2 : ℚ) ^ (k - 2)) * B := by
    intro ε hε
    have hs_term : ∀ s' ∈ Is,
        |∑ t' ∈ It ε s', (signedIntChoose (s' + (k : ℤ) - 1).toNat
          ((j : ℤ) - t' - (k : ℤ) + 1) : ℚ) * zeroInnerSum a n α₀ α₁ k ε s' t' I T| / F ≤
        (2 : ℚ) ^ (k - 2) * B := by
      intro s' hs'; have hs'_mem := Finset.mem_Icc.mp hs'
      set N_s : ℕ := (s' + (k : ℤ) - 1).toNat
      have hsum_bin : ∑ t' ∈ It ε s',
          |(signedIntChoose N_s ((j : ℤ) - t' - (k : ℤ) + 1) : ℚ)| ≤ (2 : ℚ) ^ (k - 2) := by
        have hz_q : ((∑ t' ∈ It ε s', |signedIntChoose N_s ((j : ℤ) - (k : ℤ) + 1 - t')| : ℤ) :
            ℚ) ≤ (((2 : ℤ) ^ N_s : ℤ) : ℚ) := Int.cast_le.mpr
          (sum_abs_signedIntChoose_sub_le N_s ((j : ℤ) - (k : ℤ) + 1) (It ε s'))
        push_cast at hz_q
        refine (le_of_eq_of_le (Finset.sum_congr rfl fun t' _ ↦ ?_) hz_q).trans
          (pow_le_pow_right₀ (by norm_num) (show N_s ≤ k - 2 by omega))
        rw [show (j : ℤ) - t' - (k : ℤ) + 1 = (j : ℤ) - (k : ℤ) + 1 - t' by ring]
      exact (abs_sum_mul_div_le (It ε s') _ _ hfac_pos.le (hinner_α ε hε s' hs')).trans
        (mul_le_mul_of_nonneg_right hsum_bin hB_nn)
    have hcard_s : (Is.card : ℚ) ≤ (k : ℚ) := by
      dsimp [Is]; rw [Int.card_Icc]
      exact_mod_cast (show (-1 + 1 - (1 - (k : ℤ))).toNat ≤ k by omega)
    have hsum := abs_sum_mul_div_le Is (fun _ ↦ 1) _ hfac_pos.le hs_term
    simp only [one_mul, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    calc |epsSum ε| / F ≤ (Is.card : ℚ) * ((2 : ℚ) ^ (k - 2) * B) := hsum
      _ ≤ (k : ℚ) * ((2 : ℚ) ^ (k - 2) * B) := mul_le_mul_of_nonneg_right hcard_s (by positivity)
      _ = ((k : ℚ) * (2 : ℚ) ^ (k - 2)) * B := by ring
  have hpow8 : 2 * (k * 2 ^ (k - 2)) * (k ^ a * 2 ^ n * 2 ^ max n k) ≤
      k ^ (a + 1) * 8 ^ max n k := by
    have hpow2 : 2 * 2 ^ (k - 2) * 2 ^ n * 2 ^ max n k ≤ 8 ^ max n k := by
      rw [show 2 * 2 ^ (k - 2) * 2 ^ n * 2 ^ max n k = 2 ^ (1 + (k - 2) + n + max n k) by
        rw [pow_add, pow_add, pow_add, pow_one]]
      exact (Nat.pow_le_pow_right (by omega) (show _ ≤ 3 * max n k by omega)).trans_eq
        (by rw [pow_mul]; norm_num)
    rw [show 2 * (k * 2 ^ (k - 2)) * (k ^ a * 2 ^ n * 2 ^ max n k) =
      k ^ (a + 1) * (2 * 2 ^ (k - 2) * 2 ^ n * 2 ^ max n k) by rw [pow_succ']; ring]
    exact Nat.mul_le_mul_left _ hpow2
  have habs_ε : ∑ ε ∈ Finset.range 2, |((if ε = 0 then α₀ else α₁ : ℤ) : ℚ)| ≤
      2 * ((max |α₀| |α₁| : ℤ) : ℚ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, one_ne_zero, ← Int.cast_abs]
    have hle : |α₀| + |α₁| ≤ 2 * max |α₀| |α₁| := by
      have := le_max_left |α₀| |α₁|; have := le_max_right |α₀| |α₁|; omega
    exact_mod_cast hle
  rw [thetaCoeff_zero_eq_sum_range_two a n α₀ α₁ hk j I T]
  refine (abs_sum_mul_div_le (Finset.range 2) _ epsSum hfac_pos.le hinner_ε).trans
    ((mul_le_mul_of_nonneg_right habs_ε (by positivity)).trans ?_)
  dsimp [B]; rw [show 2 * ((max |α₀| |α₁| : ℤ) : ℚ) *
      (((k : ℚ) * (2 : ℚ) ^ (k - 2)) * ((k ^ a * 2 ^ n * 2 ^ max n k : ℕ) : ℚ)) =
      ((max |α₀| |α₁| : ℤ) : ℚ) *
      (((2 * (k * 2 ^ (k - 2)) * (k ^ a * 2 ^ n * 2 ^ max n k) : ℕ) : ℚ)) by push_cast; ring]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpow8) hmax_nn
/-- Combined statement of the common denominator, integrality, and archimedean bounds for
`thetaCoeff a n α₀ α₁ k i j I T` (`a ≥ 1`, using `max |α₀| |α₁|` at `i = 0`). -/
theorem proposition_one {a : ℕ} (ha : 1 ≤ a) (α₀ α₁ : ℤ) :
    (∀ n k : ℕ, 0 < deltaDenom a n k) ∧
    (∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k →
      ((deltaDenom a n k : ℕ) : ℝ) ≤ (Real.exp 3 * ((a : ℝ) + 1)) ^ max n k) ∧
    (∀ n : ℕ, ∀ {k : ℕ}, 1 ≤ k → ∀ i j I T : ℕ,
      (deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ) * thetaCoeff a n α₀ α₁ k i j I T =
        (thetaIntCoeff a n α₀ α₁ k i j I T : ℚ)) ∧
    (∀ n : ℕ, ∀ {k i : ℕ}, 1 ≤ k → 1 ≤ i → i ≤ a → ∀ j I T : ℕ,
      |((deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ)) * thetaCoeff a n α₀ α₁ k i j I T| ≤
        ((k ^ a * 2 ^ n * deltaDenom a n k : ℕ) : ℚ)) ∧
    (∀ n : ℕ, ∀ {k : ℕ}, 1 ≤ k → ∀ j I T : ℕ,
      |((deltaDenom a n k : ℚ) / ((k - 1).factorial : ℚ)) * thetaCoeff a n α₀ α₁ k 0 j I T| ≤
        ((max |α₀| |α₁| : ℤ) : ℚ) * ((k ^ (a + 1) * 8 ^ max n k * deltaDenom a n k : ℕ) : ℚ)) :=
  ⟨fun n k ↦ deltaDenom_pos a n k, deltaDenom_eventually_le ha,
   fun n _ hk i j I T ↦ (cast_thetaIntCoeff a n α₀ α₁ hk i j I T).symm,
   fun n _ _ hk hi _ j I T ↦ abs_thetaCoeff_pos_le a n α₀ α₁ hk hi j I T,
   fun n _ hk j I T ↦ abs_thetaCoeff_zero_le a n α₀ α₁ hk j I T⟩

end PropGene
end Papers.arxiv_2109_10136
