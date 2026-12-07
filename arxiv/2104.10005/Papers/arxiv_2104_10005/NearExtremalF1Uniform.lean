module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.NearExtremalF1Core

import Mathlib.Tactic

/-!
# Near-Extremal `7 / 64` Analysis: Family `F₁(10⁻⁹)` Shared Utilities and Uniform Case

This module provides shared Rademacher tail, prefix-conditioning, and coordinate-merging utilities
for Section 6.1 of `arXiv:2104.10005v4`, together with the complete uniform case
(`a₂ - a_{k₀ - 1} ≤ 20 δ`), under standard Lean axioms:

- **Shared `F₁` utilities**: `f1_basic_bounds`, `isNormalizedWeights_rescale_drop`,
  `two_mul_D_lt_tailP3`, `sum_sq_filter_ge_eq_drop`, `sum_sq_big_tail_bounds`,
  `cubeProb_tail_drop2_prefix_ge`, `resttiny_slice_ge`, `half_slice_ge_of_abs_ge`,
  `card_boolFun_count_false`, `sum_boolSign_eq_two_mul_count_false`, and
  `cubeProb_merge_two_coords`.
- **Uniform case (`a₂ - a_{k₀ - 1} ≤ 20 δ`)**:
  - `claim_f1_uniform_k_le_11`: `k₀ ≤ 10` (`k ≤ 11`).
  - `f1_uniform_endgame`: contradiction across `k₀ ∈ {6, 7, 8, 9, 10}` (`k ∈ {7..11}`).

## Source correspondence

- `editedarxivjune.tex`:
  - Section 6.1, Uniform case Claim (lines 1186–1209): `claim_f1_uniform_k_le_11`.
  - Section 6.1, Uniform case endgame (lines 1218–1222): `f1_uniform_endgame`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Shared Utilities: Parameter Extraction, Rescaled Tails, and Coordinate Merging -/

/-- Basic numerical parameter bounds for a weight vector `a` in `F₁(10⁻⁹)`. -/
theorem f1_basic_bounds {n : ℕ} {a : Fin n → ℝ} (hF1 : InFamilyF1 (1 / 10 ^ 9) a) :
    ∃ h2 : 2 ≤ n,
      IsNormalizedWeights a ∧
      0 < 1 / 2 - a ⟨1, by omega⟩ ∧
      1 / 2 - a ⟨1, by omega⟩ ≤ 1 / 10 ^ 9 ∧
      0 < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ∧
      1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ 2 * (1 / 2 - a ⟨1, by omega⟩) ∧
      1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ < 1 + 2 * (1 / 2 - a ⟨1, by omega⟩) ∧
      (4999 / 10000 : ℝ) < ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 ∧
      ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 ≤ 1 / 2 + 2 * (1 / 2 - a ⟨1, by omega⟩) := by
  rcases (inFamilyF1_iff _ a).mp hF1 with ⟨h2, ha, hsum, ha1⟩
  have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ : δ ≤ 1 / 10 ^ 9 := by dsimp [δ]; linarith
  have ha0_lt : a ⟨0, by omega⟩ < 1 / 2 + δ := by dsimp [δ]; linarith
  have ha1_eq : a ⟨1, by omega⟩ = 1 / 2 - δ := by dsimp [δ]; linarith
  have hdrop : ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 =
      1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 := by
    have h := sum_sq_dropWeights 2 h2 a
    rw [ha.sum_sq, Fin.sum_univ_two, takeWeights_apply, takeWeights_apply] at h
    simp only [Fin.val_zero, Fin.val_one] at h
    linarith
  have hdrop_gt : (4999 / 10000 : ℝ) < ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 := by
    rw [hdrop]
    have ha0_pos : 0 < a ⟨0, by omega⟩ := ha.pos _
    nlinarith
  have hdrop_le : ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 ≤ 1 / 2 + 2 * δ := by
    rw [hdrop]
    nlinarith
  refine ⟨h2, ha, hδ0, hδ, by linarith, by linarith, by linarith,
    hdrop_gt, hdrop_le⟩

/-- Rescaling `dropWeights k a` (`k < n`) by its `ℓ²` norm yields normalized weights. -/
theorem isNormalizedWeights_rescale_drop {n k : ℕ} (hk : k < n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    let b := dropWeights k a
    let S := ∑ j : Fin (n - k), b j ^ 2
    0 < S ∧ IsNormalizedWeights (fun j : Fin (n - k) ↦ b j / Real.sqrt S) := by
  dsimp only
  set b := dropWeights k a
  set S := ∑ j : Fin (n - k), b j ^ 2
  have hb_pos : ∀ j : Fin (n - k), 0 < b j := fun j ↦ by
    simp only [b, dropWeights_apply]; exact ha.pos _
  have hS_pos : 0 < S := by
    have h0 : 0 < b ⟨0, by omega⟩ ^ 2 := sq_pos_of_pos (hb_pos ⟨0, by omega⟩)
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ _))
  have hsq_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
  refine ⟨hS_pos, (isNormalizedWeights_iff _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    exact div_le_div_of_nonneg_right
      (by simp only [b, dropWeights_apply]; exact ha.antitone (Fin.mk_le_mk.mpr (by omega)))
      hsq_pos.le
  · intro j; exact div_pos (hb_pos j) hsq_pos
  · calc
      ∑ j : Fin (n - k), (b j / Real.sqrt S) ^ 2
          = ∑ j : Fin (n - k), b j ^ 2 / S := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_pow, Real.sq_sqrt hS_pos.le]
      _ = (∑ j : Fin (n - k), b j ^ 2) / S := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hS_pos.ne'

/-- Lower bound `2 * p < tailP3` (and `2 * p < tailP2`) from a normalized upper-tail bound
`p < Pr[X > 1.42]` applied to rescaled `dropWeights 2 a`. -/
theorem two_mul_D_lt_tailP3 {n : ℕ} {a : Fin n → ℝ} (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (h3 : 3 ≤ n) {c₀ p : ℝ} (hc₀ : 0 < c₀)
    (ha2 : a ⟨2, by omega⟩ ^ 2 ≤ c₀ ^ 2 * (4999 / 10000 : ℝ))
    (hD : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      w ⟨0, by omega⟩ ≤ c₀ → p < cubeProb {ω | 142 / 100 < cubeRademacherSum w ω}) :
    let h2 := hF1.two_le_length
    2 * p < tailP3 h2 a ∧ 2 * p < tailP2 h2 a := by
  dsimp only
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, _, _, h1_add_sub, hdrop_gt, _⟩
  rcases isNormalizedWeights_rescale_drop (k := 2) (by omega) ha with ⟨hS_pos, hw_norm⟩
  set b := dropWeights 2 a
  set S := ∑ j : Fin (n - 2), b j ^ 2
  set w : Fin (n - 2) → ℝ := fun j ↦ b j / Real.sqrt S
  have hsq_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
  have hw0 : w ⟨0, by omega⟩ ≤ c₀ := by
    dsimp [w, b]
    rw [dropWeights_apply, div_le_iff₀ hsq_pos]
    simp only [add_zero]
    have hle_sq : a ⟨2, by omega⟩ ^ 2 ≤ (c₀ * Real.sqrt S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_pos.le]
      nlinarith [sq_nonneg c₀]
    have ha2_nn : 0 ≤ a ⟨2, by omega⟩ := (ha.pos _).le
    have hrhs_nn : 0 ≤ c₀ * Real.sqrt S := by positivity
    nlinarith
  have hp_lt : p < cubeProb {ω | 142 / 100 < cubeRademacherSum w ω} :=
    hD (by omega) w hw_norm hw0
  have hthr : 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ (142 / 100 : ℝ) * Real.sqrt S := by
    have hlhs_lt : 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ < 100001 / 100000 := by linarith
    have hsq_lt : (100001 / 100000 : ℝ) ^ 2 < ((142 / 100 : ℝ) * Real.sqrt S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_pos.le]
      nlinarith
    nlinarith
  have hsub : {ω : Fin (n - 2) → Bool | 142 / 100 < cubeRademacherSum w ω} ⊆
      {ω : Fin (n - 2) → Bool | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
        cubeRademacherSum b ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hscale : cubeRademacherSum b ω = Real.sqrt S * cubeRademacherSum w ω := by
      simp only [cubeRademacherSum_apply, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hsq_pos.ne']
    rw [hscale]
    nlinarith
  have hmono := cubeProb_mono hsub
  have hpos_thr : 0 < 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ := by
    have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ :=
      ha.antitone (Fin.mk_le_mk.mpr (by omega : (0 : ℕ) ≤ 1))
    linarith
  have heq := cubeProb_ge_eq_half_abs_ge b hpos_thr
  have hp3 : 2 * p < tailP3 h2 a := by
    rw [tailP3_apply]
    linarith
  exact ⟨hp3, lt_of_lt_of_le hp3 (tailP3_le_tailP2 h2 ha.antitone)⟩

/-- Reindexing identity `∑_{i ≥ k} aᵢ² = ∑ j, dropWeights k a j ^ 2`. -/
theorem sum_sq_filter_ge_eq_drop {n k : ℕ} (hk : k ≤ n) (a : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), a i ^ 2 =
      ∑ j : Fin (n - k), dropWeights k a j ^ 2 := by
  symm
  refine Finset.sum_bij (fun j _ ↦ ⟨k + j.1, by omega⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun i hi ↦ ?_)
    (fun j _ ↦ by simp only [dropWeights_apply])
  have hik : k ≤ i.1 := (Finset.mem_filter.mp hi).2
  exact ⟨⟨i.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- Lower bound `0.4999 < ∑_{2 ≤ i < k₀} aᵢ²` when small weights have tail variance `< δ / 1000`.
-/
theorem sum_sq_big_tail_bounds {n : ℕ} {a : Fin n → ℝ} (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    {k₀ : ℕ} (hk₀_ge : 2 ≤ k₀) (hk₀_le : k₀ ≤ n)
    (htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 <
      (1 / 2 - a ⟨1, hF1.two_le_length⟩) / 1000) :
    (4999 / 10000 : ℝ) <
      ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 := by
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, _, _, _, _, _⟩
  set b := dropWeights 2 a
  have h1 := sum_sq_dropWeights (k₀ - 2) (by omega) b
  have hdrop_eq : ∑ j : Fin ((n - 2) - (k₀ - 2)), dropWeights (k₀ - 2) b j ^ 2 =
      ∑ j : Fin (n - k₀), dropWeights k₀ a j ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; simpa using hv))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ ↦ ?_)
    simp only [b, dropWeights_apply]
    congr 1; congr 1; apply Fin.ext; dsimp; omega
  have htake_eq : ∑ j : Fin (k₀ - 2), takeWeights (k₀ - 2) (by omega) b j ^ 2 =
      ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, takeWeights_apply, dropWeights_apply]
  rw [hdrop_eq, htake_eq, ← sum_sq_filter_ge_eq_drop hk₀_le] at h1
  have hdrop_big : (1 / 2 : ℝ) - 2 * (1 / 2 - a ⟨1, by omega⟩) ^ 2 <
      ∑ j : Fin (n - 2), b j ^ 2 := by
    have h := sum_sq_dropWeights 2 h2 a
    rw [ha.sum_sq, Fin.sum_univ_two, takeWeights_apply, takeWeights_apply] at h
    simp only [Fin.val_zero, Fin.val_one] at h
    have ha0_lt : a ⟨0, by omega⟩ < 1 / 2 + (1 / 2 - a ⟨1, by omega⟩) := by
      rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; linarith
    have ha0_pos : 0 < a ⟨0, by omega⟩ := ha.pos _
    nlinarith
  nlinarith

/-- Prefix-conditioning lower bound on `dropWeights 2 a`: if every sign vector `u ∈ G` achieves
conditional tail probability at least `q`, then `(|G| / 2 ^ m) * q ≤ Pr[|Y| ≥ T]`. -/
theorem cubeProb_tail_drop2_prefix_ge {n m : ℕ} (h2m : 2 + m ≤ n) (a : Fin n → ℝ)
    (T : ℝ) (G : Finset (Fin m → Bool)) (q : ℝ)
    (hG : ∀ u ∈ G,
      q ≤ cubeProb {v : Fin (n - (2 + m)) → Bool |
        T ≤ |cubeRademacherSum (takeWeights m (by omega) (dropWeights 2 a)) u +
          cubeRademacherSum (dropWeights (2 + m) a) v|}) :
    ((G.card : ℝ) / 2 ^ m) * q ≤
      cubeProb {ω : Fin (n - 2) → Bool | T ≤ |cubeRademacherSum (dropWeights 2 a) ω|} := by
  have hm : m ≤ n - 2 := by omega
  have helim := cubeProb_elim_prefix m hm (dropWeights 2 a) {x : ℝ | T ≤ |x|}
  have hset_eq : {ω : Fin (n - 2) → Bool | T ≤ |cubeRademacherSum (dropWeights 2 a) ω|} =
      {ω : Fin (n - 2) → Bool | cubeRademacherSum (dropWeights 2 a) ω ∈ {x : ℝ | T ≤ |x|}} := rfl
  rw [hset_eq, helim]
  have hdrop_eq : ∀ u : Fin m → Bool,
      cubeProb {v : Fin (n - 2 - m) → Bool |
        cubeRademacherSum (takeWeights m hm (dropWeights 2 a)) u +
          cubeRademacherSum (dropWeights m (dropWeights 2 a)) v ∈ {x : ℝ | T ≤ |x|}} =
      cubeProb {v : Fin (n - (2 + m)) → Bool |
        T ≤ |cubeRademacherSum (takeWeights m hm (dropWeights 2 a)) u +
          cubeRademacherSum (dropWeights (2 + m) a) v|} := fun u ↦ by
    let eIdx : Fin (n - 2 - m) ≃ Fin (n - (2 + m)) := finCongr (by omega)
    let eCube : (Fin (n - 2 - m) → Bool) ≃ (Fin (n - (2 + m)) → Bool) :=
      Equiv.arrowCongr eIdx (Equiv.refl Bool)
    have hcard : Fintype.card (Fin (n - 2 - m)) = Fintype.card (Fin (n - (2 + m))) := by
      simp only [Fintype.card_fin]; omega
    rw [← cubeProb_preimage_equiv hcard eCube]
    congr 1; ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum : cubeRademacherSum (dropWeights m (dropWeights 2 a)) v =
        cubeRademacherSum (dropWeights (2 + m) a) (eCube v) := by
      simp only [cubeRademacherSum_apply]
      rw [← Equiv.sum_comp eIdx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dropWeights_apply, eCube, eIdx, Equiv.arrowCongr_apply, finCongr_apply]
      congr 2; apply Fin.ext; dsimp; omega
    rw [hsum]
  simp_rw [hdrop_eq]
  have hsum_ge : (G.card : ℝ) * q ≤
      ∑ u : Fin m → Bool,
        cubeProb {v : Fin (n - (2 + m)) → Bool |
          T ≤ |cubeRademacherSum (takeWeights m hm (dropWeights 2 a)) u +
            cubeRademacherSum (dropWeights (2 + m) a) v|} := by
    calc
      (G.card : ℝ) * q = ∑ _ ∈ G, q := by simp
      _ ≤ ∑ u ∈ G,
            cubeProb {v : Fin (n - (2 + m)) → Bool |
              T ≤ |cubeRademacherSum (takeWeights m hm (dropWeights 2 a)) u +
                cubeRademacherSum (dropWeights (2 + m) a) v|} :=
          Finset.sum_le_sum fun u hu ↦ hG u hu
      _ ≤ ∑ u : Fin m → Bool,
            cubeProb {v : Fin (n - (2 + m)) → Bool |
              T ≤ |cubeRademacherSum (takeWeights m hm (dropWeights 2 a)) u +
                cubeRademacherSum (dropWeights (2 + m) a) v|} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ cubeProb_nonneg _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_eq_mul_inv, mul_comm (G.card : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hpow.le)

/-- Slice probability lower bound `999 / 1000 ≤ Pr[|x + Z| ≥ T]` from `Pr[|Z| ≥ 10⁻⁴] < 10⁻³`
whenever `T + 10⁻⁴ ≤ |x|`. -/
theorem resttiny_slice_ge {n k₀ : ℕ} (a : Fin n → ℝ)
    (htiny : cubeProb {v : Fin (n - k₀) → Bool |
      (1 / 10000 : ℝ) ≤ |cubeRademacherSum (dropWeights k₀ a) v|} < 1 / 1000)
    (T x : ℝ) (hx : T + 1 / 10000 ≤ |x|) :
    (999 / 1000 : ℝ) ≤
      cubeProb {v : Fin (n - k₀) → Bool | T ≤ |x + cubeRademacherSum (dropWeights k₀ a) v|} := by
  have hsub : {v : Fin (n - k₀) → Bool |
        (1 / 10000 : ℝ) ≤ |cubeRademacherSum (dropWeights k₀ a) v|}ᶜ ⊆
      {v : Fin (n - k₀) → Bool | T ≤ |x + cubeRademacherSum (dropWeights k₀ a) v|} := by
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hv
    rw [Set.mem_ofPred_eq]
    have htri : |x| - |cubeRademacherSum (dropWeights k₀ a) v| ≤
        |x + cubeRademacherSum (dropWeights k₀ a) v| := by
      have h := abs_add_le (x + cubeRademacherSum (dropWeights k₀ a) v)
        (-cubeRademacherSum (dropWeights k₀ a) v)
      rw [add_neg_cancel_right, abs_neg] at h
      linarith
    linarith
  have hcompl := cubeProb_compl {v : Fin (n - k₀) → Bool |
    (1 / 10000 : ℝ) ≤ |cubeRademacherSum (dropWeights k₀ a) v|}
  have hmono := cubeProb_mono hsub
  linarith

/-- Symmetry slice lower bound: whenever `T ≤ |x|`, `1 / 2 ≤ Pr[|x + Z| ≥ T]` for any
Rademacher sum `Z`. -/
theorem half_slice_ge_of_abs_ge {ι : Type*} [Fintype ι] (b : ι → ℝ) (T x : ℝ)
    (hx : T ≤ |x|) :
    (1 / 2 : ℝ) ≤ cubeProb {v : ι → Bool | T ≤ |x + cubeRademacherSum b v|} := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    have hsub : {v : ι → Bool | 0 ≤ cubeRademacherSum b v} ⊆
        {v : ι → Bool | T ≤ |x + cubeRademacherSum b v|} := fun v hv ↦ by
      rw [Set.mem_ofPred_eq] at hv ⊢
      exact le_trans (by linarith) (le_abs_self _)
    exact (half_le_cubeProb_nonneg b).trans (cubeProb_mono hsub)
  · rw [abs_of_neg hx0] at hx
    have hsub : {v : ι → Bool | cubeRademacherSum b v ≤ 0} ⊆
        {v : ι → Bool | T ≤ |x + cubeRademacherSum b v|} := fun v hv ↦ by
      rw [Set.mem_ofPred_eq] at hv ⊢
      exact le_trans (by linarith) (neg_le_abs _)
    have hneg : cubeProb {v : ι → Bool | cubeRademacherSum b v ≤ 0} =
        cubeProb {v : ι → Bool | 0 ≤ cubeRademacherSum b v} := by
      simpa using cubeProb_le_neg_eq b 0
    exact (half_le_cubeProb_nonneg b).trans (hneg ▸ cubeProb_mono hsub)

/-- Number of Boolean vectors in `Fin m → Bool` with exactly `c` coordinates equal to `false`
(`boolSign = +1`) equals `Nat.choose m c`. -/
theorem card_boolFun_count_false (m c : ℕ) :
    (Finset.univ.filter fun u : Fin m → Bool ↦
      (Finset.univ.filter fun i : Fin m ↦ u i = false).card = c).card = Nat.choose m c := by
  have hbij : (Finset.univ.filter fun u : Fin m → Bool ↦
      (Finset.univ.filter fun i : Fin m ↦ u i = false).card = c).card =
      (Finset.powersetCard c (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun u _ ↦ Finset.univ.filter fun i : Fin m ↦ u i = false)
      (fun u hu ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ h ↦ ?_)
      (fun S hS ↦ ?_)
    · funext i
      have hiff : u₁ i = false ↔ u₂ i = false := by
        have hm := Finset.ext_iff.mp h i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hm
      cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
    · refine ⟨fun i ↦ !decide (i ∈ S), ?_, ?_⟩
      · have hflt : (Finset.univ.filter fun i : Fin m ↦ (!decide (i ∈ S)) = false) = S := by
          ext i; simp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hflt]; exact (Finset.mem_powersetCard.mp hS).2⟩
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Signed sum identity `∑ i, boolSign (u i) = 2 * #{i | u i = false} - m`. -/
theorem sum_boolSign_eq_two_mul_count_false {m : ℕ} (u : Fin m → Bool) :
    ∑ i : Fin m, boolSign (u i) =
      2 * ((Finset.univ.filter fun i : Fin m ↦ u i = false).card : ℝ) - (m : ℝ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m ↦ u i = false) (fun i ↦ boolSign (u i))).symm
  rw [hsplit]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i = false), boolSign (u i) =
      ((Finset.univ.filter fun i : Fin m ↦ u i = false).card : ℝ) := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i = false), boolSign (u i)
          = ∑ _ ∈ Finset.univ.filter (fun i : Fin m ↦ u i = false), (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp hi).2, boolSign_false]
      _ = _ := by simp
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬u i = false), boolSign (u i) =
      -((Finset.univ.filter fun i : Fin m ↦ ¬u i = false).card : ℝ) := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬u i = false), boolSign (u i)
          = ∑ _ ∈ Finset.univ.filter (fun i : Fin m ↦ ¬u i = false), (-1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have ht : u i = true := by
                cases h : u i
                · exact ((Finset.mem_filter.mp hi).2 h).elim
                · rfl
              rw [ht, boolSign_true]
      _ = _ := by simp
  have hcard : (Finset.univ.filter fun i : Fin m ↦ u i = false).card +
      (Finset.univ.filter fun i : Fin m ↦ ¬u i = false).card = m := by
    have hsum1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i : Fin m ↦ u i = false) (fun _ ↦ (1 : ℕ))
    simpa [Finset.card_fin] using hsum1
  have hcardR : ((Finset.univ.filter fun i : Fin m ↦ u i = false).card : ℝ) +
      ((Finset.univ.filter fun i : Fin m ↦ ¬u i = false).card : ℝ) = (m : ℝ) := by
    exact_mod_cast hcard
  rw [h1, h2]; linarith

/-- Relative-sign coordinate merging: conditioning on `ε_{j₀} / ε_{i₀} ∈ {+1, -1}` expresses
`cubeProb {ω | cubeRademacherSum b ω ∈ S}` as the average of two merged Rademacher sums with
combined weights `b i₀ + b j₀` and `b i₀ - b j₀`. -/
theorem cubeProb_merge_two_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) {i₀ j₀ : ι} (hneq : i₀ ≠ j₀) (S : Set ℝ) :
    let mergeW (η : Bool) (i : {i : ι // i ≠ j₀}) : ℝ :=
      if i.1 = i₀ then b i₀ + boolSign η * b j₀ else b i.1
    cubeProb {ω : ι → Bool | cubeRademacherSum b ω ∈ S} =
      (1 / 2 : ℝ) *
        (cubeProb {u : {i : ι // i ≠ j₀} → Bool | cubeRademacherSum (mergeW false) u ∈ S} +
          cubeProb {u : {i : ι // i ≠ j₀} → Bool | cubeRademacherSum (mergeW true) u ∈ S}) := by
  dsimp only
  let ι' := {i : ι // i ≠ j₀}
  let mergeW (η : Bool) (i : ι') : ℝ :=
    if i.1 = i₀ then b i₀ + boolSign η * b j₀ else b i.1
  let e : Bool × (ι' → Bool) ≃ (ι → Bool) :=
    { toFun := fun p i ↦ if h : i = j₀ then bne (p.2 ⟨i₀, hneq⟩) p.1 else p.2 ⟨i, h⟩
      invFun := fun ω ↦ (bne (ω i₀) (ω j₀), fun i ↦ ω i.1)
      left_inv := fun ⟨η, u⟩ ↦ by
        apply Prod.ext
        · dsimp
          split_ifs with h1 h2 h3
          · exact (hneq h1).elim
          · exact (hneq h1).elim
          · cases u ⟨i₀, hneq⟩ <;> cases η <;> rfl
          · exact (h3 rfl).elim
        · funext i
          dsimp
          split_ifs with h
          · exact (i.2 h).elim
          · rfl
      right_inv := fun ω ↦ by
        funext i
        dsimp
        split_ifs with hi
        · subst hi; cases ω i₀ <;> cases ω i <;> rfl
        · rfl }
  have hsum_eq : ∀ (η : Bool) (u : ι' → Bool),
      cubeRademacherSum b (e (η, u)) = cubeRademacherSum (mergeW η) u := fun η u ↦ by
    simp only [cubeRademacherSum_apply]
    have hsplit : ∑ i : ι, b i * boolSign (e (η, u) i) =
        b j₀ * boolSign (e (η, u) j₀) +
          ∑ i : ι', b i.1 * boolSign (e (η, u) i.1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit]
    have hj₀_val : e (η, u) j₀ = bne (u ⟨i₀, hneq⟩) η := by
      change (if h : j₀ = j₀ then bne (u ⟨i₀, hneq⟩) η else u ⟨j₀, h⟩) = _
      split_ifs with h
      · rfl
      · exact (h rfl).elim
    have hother_val : ∀ i : ι', e (η, u) i.1 = u i := fun i ↦ by
      change (if h : i.1 = j₀ then bne (u ⟨i₀, hneq⟩) η else u ⟨i.1, h⟩) = u i
      split_ifs with h
      · exact (i.2 h).elim
      · rfl
    rw [hj₀_val, boolSign_bne]
    simp_rw [hother_val]
    have hsplit' : ∑ i : ι', mergeW η i * boolSign (u i) =
        mergeW η ⟨i₀, hneq⟩ * boolSign (u ⟨i₀, hneq⟩) +
          ∑ i ∈ Finset.univ.erase (⟨i₀, hneq⟩ : ι'), mergeW η i * boolSign (u i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have hsplit'' : ∑ i : ι', b i.1 * boolSign (u i) =
        b i₀ * boolSign (u ⟨i₀, hneq⟩) +
          ∑ i ∈ Finset.univ.erase (⟨i₀, hneq⟩ : ι'), b i.1 * boolSign (u i) :=
      (Finset.add_sum_erase Finset.univ (fun i : ι' ↦ b i.1 * boolSign (u i))
        (Finset.mem_univ ⟨i₀, hneq⟩)).symm
    rw [hsplit', hsplit'']
    have hcongr : ∑ i ∈ Finset.univ.erase (⟨i₀, hneq⟩ : ι'), mergeW η i * boolSign (u i) =
        ∑ i ∈ Finset.univ.erase (⟨i₀, hneq⟩ : ι'), b i.1 * boolSign (u i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
      simp only [mergeW, ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim]
    rw [hcongr]
    simp only [mergeW, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
    ring
  rw [cubeProb_eq_sum_indicator, cubeProb_eq_sum_indicator, cubeProb_eq_sum_indicator]
  have hsum_ind : ∑ ω : ι → Bool,
      ({ω : ι → Bool | cubeRademacherSum b ω ∈ S}).indicator (1 : (ι → Bool) → ℝ) ω =
      (∑ u : ι' → Bool,
        ({u : ι' → Bool | cubeRademacherSum (mergeW false) u ∈ S}).indicator
          (1 : (ι' → Bool) → ℝ) u) +
      (∑ u : ι' → Bool,
        ({u : ι' → Bool | cubeRademacherSum (mergeW true) u ∈ S}).indicator
          (1 : (ι' → Bool) → ℝ) u) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ ?_ <;>
      · simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
        split_ifs with h1 h2 h3
        · rfl
        · exact (h2 (hsum_eq _ u ▸ h1)).elim
        · exact (h1 ((hsum_eq _ u).symm ▸ h3)).elim
        · rfl
  have hcard : Fintype.card ι = Fintype.card ι' + 1 := by
    have h := Fintype.card_subtype_compl (fun i : ι ↦ i = j₀)
    have h1 : Fintype.card {i : ι // i = j₀} = 1 := Fintype.card_unique
    change Fintype.card ι' = Fintype.card ι - Fintype.card {i : ι // i = j₀} at h
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j₀⟩
    omega
  rw [hsum_ind, hcard, pow_succ, mul_inv_rev]
  ring

/-- Key-antichain lower bound on `tailP1` for `dropWeights 2 a` using `t` big coordinates. -/
theorem tailP1_ge_of_keyantichain_drop2 {n : ℕ} (h2 : 2 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) (t : ℕ) (ht : 1 ≤ t)
    (hτ0 : 0 < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
    (hbig : t + 2 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)) :
    1 - (Nat.sumLargestChoose 1 t : ℝ) / 2 ^ t ≤ tailP1 h2 a := by
  have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
  rw [tailP1_apply]
  exact cubeProb_abs_ge_of_keyantichain (s := n - 2) (t := t) (k := 1)
    (by omega) (by omega) (by omega) (b := dropWeights 2 a)
    (α := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) hτ0
    (fun i j hij ↦ by
      simp only [dropWeights_apply]
      exact ha.antitone (Fin.mk_le_mk.mpr (by simp only [Fin.val_castLE]; omega)))
    (fun i ↦ by rw [dropWeights_apply]; exact ha.pos _)
    (by
      rw [Fin.sum_univ_one]
      simp only [dropWeights_apply]
      exact (lt_bigCount_iff ha.antitone _ ⟨2 + (t - 1 + 0), by omega⟩).mp (by dsimp; omega))

/-! ### Section 6.1: Uniform Case (`a₂ - a_{k₀ - 1} ≤ 20 δ`) -/

/-- Uniform case claim (Section 6.1): if `a₂ - a_{k₀ - 1} ≤ 20 δ` and `Pr[|X| ≥ 1] < 7 / 32`,
then `k₀ ≤ 10` (i.e. paper's `k = k₀ + 1 ≤ 11`). -/
theorem claim_f1_uniform_k_le_11 {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk6 :
      let h2 := hF1.two_le_length
      6 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (hunif :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      have hkn : k₀ ≤ n := bigCount_le_length a _
      a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩ ≤ 20 * (1 / 2 - a ⟨1, by omega⟩))
    (hD34 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      w ⟨0, by omega⟩ ≤ 34 / 100 →
      (4 / 100 : ℝ) < cubeProb {ω | 142 / 100 < cubeRademacherSum w ω}) :
    let h2 := hF1.two_le_length
    bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ 10 := by
  dsimp only at hk6 hunif ⊢
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, hτ0, hτ2δ, _, _, hdrop_le⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a τ
  have hkn : k₀ ≤ n := bigCount_le_length a τ
  by_contra hgt
  have hk11 : 11 ≤ k₀ := by omega
  have ha2_lt : a ⟨2, by omega⟩ < 24 / 100 := by
    by_contra hge
    push Not at hge
    have hlow : ∀ j : Fin 9, (24 / 100 : ℝ) - 20 * δ ≤ dropWeights 2 a ⟨j.1, by omega⟩ :=
      fun j ↦ by
        rw [dropWeights_apply]
        have hle : a ⟨k₀ - 1, by omega⟩ ≤ a ⟨2 + j.1, by omega⟩ :=
          ha.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
    have hsum9 : ∑ j : Fin 9, dropWeights 2 a ⟨j.1, by omega⟩ ^ 2 ≤
        ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 := by
      let emb : Fin 9 ↪ Fin (n - 2) :=
        ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by
          have hv := congrArg Fin.val h; simpa using hv)⟩
      have heq : ∑ j : Fin 9, dropWeights 2 a ⟨j.1, by omega⟩ ^ 2 =
          ∑ j ∈ Finset.univ.map emb, dropWeights 2 a j ^ 2 := by
        rw [Finset.sum_map]; rfl
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h9sq : 9 * ((24 / 100 : ℝ) - 20 * δ) ^ 2 ≤
        ∑ j : Fin 9, dropWeights 2 a ⟨j.1, by omega⟩ ^ 2 := by
      calc
        9 * ((24 / 100 : ℝ) - 20 * δ) ^ 2 =
            ∑ _ : Fin 9, ((24 / 100 : ℝ) - 20 * δ) ^ 2 := by simp
        _ ≤ ∑ j : Fin 9, dropWeights 2 a ⟨j.1, by omega⟩ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by have := hlow j; nlinarith
    nlinarith
  have hp1 : (386 / 512 : ℝ) ≤ tailP1 h2 a := by
    have hkc := tailP1_ge_of_keyantichain_drop2 h2 ha 9 (by omega) hτ0 (by omega)
    have hval : Nat.sumLargestChoose 1 9 = 126 := by
      rw [Nat.sumLargestChoose_one_left]; decide
    rw [hval] at hkc
    linarith
  have ha2_sq : a ⟨2, by omega⟩ ^ 2 ≤ (34 / 100 : ℝ) ^ 2 * (4999 / 10000 : ℝ) := by
    have ha2_pos : 0 < a ⟨2, by omega⟩ := ha.pos _
    nlinarith
  rcases two_mul_D_lt_tailP3 hF1 (by omega) (by norm_num) ha2_sq hD34 with ⟨hp3, hp2⟩
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by linarith)
  linarith

private theorem uniform_head_approx {n m : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (h2m : 2 + m ≤ n) (hm0 : 1 ≤ m) {δ : ℝ}
    (hunif : a ⟨2, by omega⟩ - a ⟨2 + m - 1, by omega⟩ ≤ 20 * δ) (u : Fin m → Bool) :
    |cubeRademacherSum (takeWeights m (by omega) (dropWeights 2 a)) u -
      a ⟨2 + m - 1, by omega⟩ * ∑ j : Fin m, boolSign (u j)| ≤ (m : ℝ) * (20 * δ) := by
  rw [cubeRademacherSum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin m, (takeWeights m (by omega) (dropWeights 2 a) j * boolSign (u j) -
          a ⟨2 + m - 1, by omega⟩ * boolSign (u j))|
        ≤ ∑ j : Fin m, |takeWeights m (by omega) (dropWeights 2 a) j * boolSign (u j) -
          a ⟨2 + m - 1, by omega⟩ * boolSign (u j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (20 * δ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sub_mul, abs_mul, abs_boolSign, mul_one, takeWeights_apply, dropWeights_apply]
        have hge : a ⟨2 + m - 1, by omega⟩ ≤ a ⟨2 + j.1, by omega⟩ :=
          ha.antitone (Fin.mk_le_mk.mpr (by omega))
        have hle : a ⟨2 + j.1, by omega⟩ ≤ a ⟨2, by omega⟩ :=
          ha.antitone (Fin.mk_le_mk.mpr (by omega))
        rw [abs_of_nonneg (by linarith)]
        linarith
    _ = (m : ℝ) * (20 * δ) := by simp

private theorem f1_uniform_endgame_k8 {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk :
      let h2 := hF1.two_le_length
      bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) = 8)
    (hunif :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      a ⟨2, by omega⟩ - a ⟨7, by omega⟩ ≤ 20 * (1 / 2 - a ⟨1, by omega⟩))
    (hlow :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      (288 / 1000 : ℝ) ≤ a ⟨7, by omega⟩)
    (htail_lt :
      let h2 := hF1.two_le_length
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 8 ≤ i.1), a i ^ 2 <
        (1 / 2 - a ⟨1, by omega⟩) / 1000) :
    False := by
  dsimp only at hk hunif hlow htail_lt
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, hτ0, hτ2δ, h1_add_sub, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  have hkn : 8 ≤ n := by have := bigCount_le_length a τ; omega
  have htiny := cor_f1_resttiny hkn hδ0 hδ htail_lt
  have hp1 : (11 / 16 : ℝ) ≤ tailP1 h2 a := by
    have hkc := tailP1_ge_of_keyantichain_drop2 h2 ha 6 (by omega) hτ0 (by omega)
    have hval : Nat.sumLargestChoose 1 6 = 20 := by
      rw [Nat.sumLargestChoose_one_left]; decide
    rw [hval] at hkc
    linarith
  let G6 : Finset (Fin 6 → Bool) := Finset.univ.filter fun u : Fin 6 → Bool ↦
    (Finset.univ.filter fun i : Fin 6 ↦ u i = false).card ∈ ({0, 1, 5, 6} : Finset ℕ)
  have hG6_card : G6.card = 14 := by
    let f (c : ℕ) : Finset (Fin 6 → Bool) := Finset.univ.filter fun u : Fin 6 → Bool ↦
      (Finset.univ.filter fun i : Fin 6 ↦ u i = false).card = c
    have hG6_eq : G6 = f 0 ∪ f 1 ∪ f 5 ∪ f 6 := by
      ext u; simp only [G6, f, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hd : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂) := fun c₁ c₂ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hG6_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd 0 6 (by omega), hd 1 6 (by omega)⟩,
          hd 5 6 (by omega)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd 0 5 (by omega), hd 1 5 (by omega)⟩),
      Finset.card_union_of_disjoint (hd 0 1 (by omega))]
    simp only [f, card_boolFun_count_false]
    decide
  have hp3 : ((14 : ℝ) / 2 ^ 6) * (999 / 1000 : ℝ) ≤ tailP3 h2 a := by
    have hcardR : (G6.card : ℝ) = 14 := by exact_mod_cast hG6_card
    rw [tailP3_apply, ← hcardR]
    refine cubeProb_tail_drop2_prefix_ge (m := 6) (by omega) a _ G6 (999 / 1000) fun u hu ↦ ?_
    refine resttiny_slice_ge a htiny _ _ ?_
    have happ := uniform_head_approx ha (m := 6) (by omega) (by omega) hunif u
    have hS4 : (4 : ℝ) ≤ |∑ j : Fin 6, boolSign (u j)| := by
      rw [sum_boolSign_eq_two_mul_count_false]
      have hmem := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> rw [h] <;> norm_num
    have hprod : 4 * a ⟨7, by omega⟩ ≤ |a ⟨7, by omega⟩ * ∑ j : Fin 6, boolSign (u j)| := by
      rw [abs_mul, abs_of_pos (ha.pos _)]
      nlinarith
    have htri := abs_sub_abs_le_abs_sub
      (a ⟨7, by omega⟩ * ∑ j : Fin 6, boolSign (u j))
      (cubeRademacherSum (takeWeights 6 (by omega) (dropWeights 2 a)) u)
    rw [abs_sub_comm] at htri
    have h6c : ((6 : ℕ) : ℝ) * (20 * δ) = 120 * δ := by norm_num; ring
    rw [h6c] at happ
    linarith
  have hp3' : (6993 / 32000 : ℝ) ≤ tailP3 h2 a := le_trans (by norm_num) hp3
  have hp2' : (6993 / 32000 : ℝ) ≤ tailP2 h2 a := hp3'.trans (tailP3_le_tailP2 h2 ha.antitone)
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; exact hsum)
  linarith

private theorem f1_uniform_endgame_k10_S8 {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (h10 : 10 ≤ n)
    (hunif : a ⟨2, by omega⟩ - a ⟨9, by omega⟩ ≤ 20 * (1 / 2 - a ⟨1, by omega⟩))
    (htail_sq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 10 ≤ i.1), a i ^ 2 ≤
        240000 * (1 / 2 - a ⟨1, by omega⟩) ^ 2) :
    1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ <
      (∑ j : Fin 8, takeWeights 8 (by omega) (dropWeights 2 a) j) / 2 := by
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, _, _, _, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set Δ : ℝ := a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  let w8 : Fin 8 → ℝ := takeWeights 8 (by omega) (dropWeights 2 a)
  let S8 : ℝ := ∑ j : Fin 8, w8 j
  have hΔ0 : 0 ≤ Δ := by
    have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ :=
      ha.antitone (Fin.mk_le_mk.mpr (by omega : (0 : ℕ) ≤ 1))
    dsimp [Δ]; linarith
  have hΔ_lt : Δ < 2 * δ := by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩
    dsimp [Δ, δ]; linarith
  have hsum8_sq : ∑ j : Fin 8, w8 j ^ 2 =
      1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 10 ≤ i.1), a i ^ 2 := by
    have h1 := sum_sq_dropWeights 2 h2 a
    rw [ha.sum_sq, Fin.sum_univ_two, takeWeights_apply, takeWeights_apply] at h1
    simp only [Fin.val_zero, Fin.val_one] at h1
    have h2' := sum_sq_dropWeights 8 (by omega) (dropWeights 2 a)
    have hd_eq : ∑ j : Fin ((n - 2) - 8), dropWeights 8 (dropWeights 2 a) j ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 10 ≤ i.1), a i ^ 2 := by
      rw [sum_sq_filter_ge_eq_drop h10]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; simpa using hv))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ ?_)
      simp only [dropWeights_apply]
      congr 1; congr 1; apply Fin.ext; dsimp; omega
    rw [hd_eq] at h2'
    dsimp only [w8]
    linarith
  have hcs_id : 8 * (∑ j : Fin 8, w8 j ^ 2) - S8 ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin 8, ∑ j : Fin 8, (w8 i - w8 j) ^ 2 := by
    have h : ∑ i : Fin 8, ∑ j : Fin 8, (w8 i - w8 j) ^ 2 =
        16 * (∑ j : Fin 8, w8 j ^ 2) - 2 * S8 ^ 2 := by
      have hexp : ∀ i j : Fin 8, (w8 i - w8 j) ^ 2 = w8 i ^ 2 - 2 * w8 i * w8 j + w8 j ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      have hcross : ∑ i : Fin 8, ∑ j : Fin 8, 2 * w8 i * w8 j = 2 * S8 ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp [S8]; ring
      rw [hcross, ← Finset.mul_sum]
      ring
    linarith
  have hdiff_le : ∑ i : Fin 8, ∑ j : Fin 8, (w8 i - w8 j) ^ 2 ≤ 64 * (20 * δ) ^ 2 := by
    calc
      ∑ i : Fin 8, ∑ j : Fin 8, (w8 i - w8 j) ^ 2
          ≤ ∑ _ : Fin 8, ∑ _ : Fin 8, (20 * δ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hi_le : w8 i ≤ a ⟨2, by omega⟩ := by
              simp only [w8, takeWeights_apply, dropWeights_apply]
              exact ha.antitone (Fin.mk_le_mk.mpr (by omega))
            have hi_ge : a ⟨9, by omega⟩ ≤ w8 i := by
              simp only [w8, takeWeights_apply, dropWeights_apply]
              exact ha.antitone (Fin.mk_le_mk.mpr (by omega))
            have hj_le : w8 j ≤ a ⟨2, by omega⟩ := by
              simp only [w8, takeWeights_apply, dropWeights_apply]
              exact ha.antitone (Fin.mk_le_mk.mpr (by omega))
            have hj_ge : a ⟨9, by omega⟩ ≤ w8 j := by
              simp only [w8, takeWeights_apply, dropWeights_apply]
              exact ha.antitone (Fin.mk_le_mk.mpr (by omega))
            nlinarith
      _ = 64 * (20 * δ) ^ 2 := by simp; ring
  have ha1_eq : a ⟨1, by omega⟩ = 1 / 2 - δ := by dsimp [δ]; linarith
  have ha0_eq : a ⟨0, by omega⟩ = 1 / 2 - δ + Δ := by dsimp [Δ, δ]; linarith
  have hS8_sq_gt : (2 * (1 - Δ)) ^ 2 < S8 ^ 2 := by
    rw [ha0_eq, ha1_eq] at hsum8_sq
    nlinarith only [hsum8_sq, hcs_id, hdiff_le, htail_sq, hδ0, hδ, hΔ0, hΔ_lt]
  have hS8_pos : 0 < S8 := Finset.sum_pos (fun j _ ↦ by
    simp only [w8, takeWeights_apply, dropWeights_apply]; exact ha.pos _) Finset.univ_nonempty
  have h1Δ_pos : 0 < 1 - Δ := by linarith
  dsimp [Δ] at hS8_sq_gt h1Δ_pos
  nlinarith only [hS8_sq_gt, hS8_pos, h1Δ_pos]

private theorem f1_uniform_endgame_k10 {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk :
      let h2 := hF1.two_le_length
      bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) = 10)
    (hunif :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      a ⟨2, by omega⟩ - a ⟨9, by omega⟩ ≤ 20 * (1 / 2 - a ⟨1, by omega⟩))
    (hlow :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      (249 / 1000 : ℝ) ≤ a ⟨9, by omega⟩)
    (htail_sq :
      let h2 := hF1.two_le_length
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 10 ≤ i.1), a i ^ 2 ≤
        240000 * (1 / 2 - a ⟨1, by omega⟩) ^ 2)
    (htail_lt :
      let h2 := hF1.two_le_length
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 10 ≤ i.1), a i ^ 2 <
        (1 / 2 - a ⟨1, by omega⟩) / 1000) :
    False := by
  dsimp only at hk hunif hlow htail_sq htail_lt
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, hτ0, hτ2δ, h1_add_sub, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  have h10 : 10 ≤ n := by have := bigCount_le_length a τ; omega
  have htiny := cor_f1_resttiny h10 hδ0 hδ htail_lt
  have hp1 : (186 / 256 : ℝ) ≤ tailP1 h2 a := by
    have hkc := tailP1_ge_of_keyantichain_drop2 h2 ha 8 (by omega) hτ0 (by omega)
    have hval : Nat.sumLargestChoose 1 8 = 70 := by
      rw [Nat.sumLargestChoose_one_left]; decide
    rw [hval] at hkc
    linarith
  let G8 : Finset (Fin 8 → Bool) := Finset.univ.filter fun u : Fin 8 → Bool ↦
    (Finset.univ.filter fun i : Fin 8 ↦ u i = false).card ∈ ({0, 1, 7, 8} : Finset ℕ)
  have hG8_card : G8.card = 18 := by
    let f (c : ℕ) : Finset (Fin 8 → Bool) := Finset.univ.filter fun u : Fin 8 → Bool ↦
      (Finset.univ.filter fun i : Fin 8 ↦ u i = false).card = c
    have hG8_eq : G8 = f 0 ∪ f 1 ∪ f 7 ∪ f 8 := by
      ext u; simp only [G8, f, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hd : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂) := fun c₁ c₂ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hG8_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd 0 8 (by omega), hd 1 8 (by omega)⟩,
          hd 7 8 (by omega)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd 0 7 (by omega), hd 1 7 (by omega)⟩),
      Finset.card_union_of_disjoint (hd 0 1 (by omega))]
    simp only [f, card_boolFun_count_false]
    decide
  have hG8_slice : ∀ u ∈ G8,
      (999 / 1000 : ℝ) ≤ cubeProb {v : Fin (n - (2 + 8)) → Bool |
        1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
          |cubeRademacherSum (takeWeights 8 (by omega) (dropWeights 2 a)) u +
            cubeRademacherSum (dropWeights (2 + 8) a) v|} := by
    intro u hu
    refine resttiny_slice_ge a htiny _ _ ?_
    have happ := uniform_head_approx ha (m := 8) (by omega) (by omega) hunif u
    have hS6 : (6 : ℝ) ≤ |∑ j : Fin 8, boolSign (u j)| := by
      rw [sum_boolSign_eq_two_mul_count_false]
      have hmem := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> rw [h] <;> norm_num
    have hprod : 6 * a ⟨9, by omega⟩ ≤ |a ⟨9, by omega⟩ * ∑ j : Fin 8, boolSign (u j)| := by
      rw [abs_mul, abs_of_pos (ha.pos _)]
      nlinarith
    have htri := abs_sub_abs_le_abs_sub
      (a ⟨9, by omega⟩ * ∑ j : Fin 8, boolSign (u j))
      (cubeRademacherSum (takeWeights 8 (by omega) (dropWeights 2 a)) u)
    rw [abs_sub_comm] at htri
    have h8c : ((8 : ℕ) : ℝ) * (20 * δ) = 160 * δ := by norm_num; ring
    rw [h8c] at happ
    linarith
  have hp3 : ((18 : ℝ) / 2 ^ 8) * (999 / 1000 : ℝ) ≤ tailP3 h2 a := by
    have hcardR : (G8.card : ℝ) = 18 := by exact_mod_cast hG8_card
    rw [tailP3_apply, ← hcardR]
    exact cubeProb_tail_drop2_prefix_ge (m := 8) (by omega) a _ G8 (999 / 1000) hG8_slice
  let w8 : Fin 8 → ℝ := takeWeights 8 (by omega) (dropWeights 2 a)
  let S8 : ℝ := ∑ j : Fin 8, w8 j
  have hS8_half : 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < S8 / 2 :=
    f1_uniform_endgame_k10_S8 hF1 h10 hunif htail_sq
  have hw_anti : Antitone w8 := fun i j hij ↦ by
    simp only [w8, takeWeights_apply, dropWeights_apply]
    exact ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have hS8_exp : S8 = w8 ⟨0, by omega⟩ + w8 ⟨1, by omega⟩ + w8 ⟨2, by omega⟩ +
      w8 ⟨3, by omega⟩ + w8 ⟨4, by omega⟩ + w8 ⟨5, by omega⟩ +
      w8 ⟨6, by omega⟩ + w8 ⟨7, by omega⟩ := by
    dsimp [S8]; exact Fin.sum_univ_eight w8
  have hw1 : w8 ⟨6, by omega⟩ + w8 ⟨7, by omega⟩ ≤ S8 / 4 := by
    have h0 : w8 ⟨6, by omega⟩ ≤ w8 ⟨0, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h1 : w8 ⟨7, by omega⟩ ≤ w8 ⟨1, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h2' : w8 ⟨6, by omega⟩ ≤ w8 ⟨2, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h3 : w8 ⟨7, by omega⟩ ≤ w8 ⟨3, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h4 : w8 ⟨6, by omega⟩ ≤ w8 ⟨4, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h5 : w8 ⟨7, by omega⟩ ≤ w8 ⟨5, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    linarith
  have hw2 : w8 ⟨5, by omega⟩ + w8 ⟨7, by omega⟩ ≤ S8 / 4 := by
    have h0 : w8 ⟨5, by omega⟩ ≤ w8 ⟨0, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h1 : w8 ⟨7, by omega⟩ ≤ w8 ⟨1, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h2' : w8 ⟨5, by omega⟩ ≤ w8 ⟨2, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h3 : w8 ⟨7, by omega⟩ ≤ w8 ⟨3, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h4 : w8 ⟨5, by omega⟩ ≤ w8 ⟨4, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h6 : w8 ⟨7, by omega⟩ ≤ w8 ⟨6, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    linarith
  have hex_pair3 : ∃ (p₃ q₃ : Fin 8), p₃ < q₃ ∧ (p₃, q₃) ≠ ((6 : Fin 8), (7 : Fin 8)) ∧
      (p₃, q₃) ≠ ((5 : Fin 8), (7 : Fin 8)) ∧ w8 p₃ + w8 q₃ ≤ S8 / 4 := by
    have h04 : w8 ⟨4, by omega⟩ ≤ w8 ⟨0, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h15 : w8 ⟨5, by omega⟩ ≤ w8 ⟨1, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h26 : w8 ⟨6, by omega⟩ ≤ w8 ⟨2, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    have h37 : w8 ⟨7, by omega⟩ ≤ w8 ⟨3, by omega⟩ := hw_anti (Fin.mk_le_mk.mpr (by decide))
    rcases le_or_gt (w8 ⟨4, by omega⟩ + w8 ⟨7, by omega⟩) (S8 / 4) with h47 | h47
    · exact ⟨(4 : Fin 8), (7 : Fin 8), by decide, by decide, by decide, h47⟩
    · exact ⟨(5 : Fin 8), (6 : Fin 8), by decide, by decide, by decide,
        by change w8 ⟨5, by omega⟩ + w8 ⟨6, by omega⟩ ≤ S8 / 4; linarith⟩
  rcases hex_pair3 with ⟨p₃, q₃, hpq₃, hne31, hne32, hw3⟩
  let mkPos (p q : Fin 8) : Fin 8 → Bool := fun i ↦ decide (i = p ∨ i = q)
  let mkNeg (p q : Fin 8) : Fin 8 → Bool := fun i ↦ !decide (i = p ∨ i = q)
  have hpair_vec : ∀ (p q : Fin 8), p < q → w8 p + w8 q ≤ S8 / 4 →
      (Finset.univ.filter fun i : Fin 8 ↦ mkPos p q i = false).card = 6 ∧
      (Finset.univ.filter fun i : Fin 8 ↦ mkNeg p q i = false).card = 2 ∧
      S8 / 2 ≤ cubeRademacherSum w8 (mkPos p q) ∧
      cubeRademacherSum w8 (mkNeg p q) ≤ -(S8 / 2) := by
    intro p q hpq hw
    have hcard_pq : (Finset.univ.filter fun i : Fin 8 ↦ i = p ∨ i = q).card = 2 := by
      have heq : (Finset.univ.filter fun i : Fin 8 ↦ i = p ∨ i = q) = {p, q} := by ext i; simp
      rw [heq, Finset.card_pair (ne_of_lt hpq)]
    have hcPos : (Finset.univ.filter fun i : Fin 8 ↦ mkPos p q i = false).card = 6 := by
      have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 8))
        (fun i : Fin 8 ↦ i = p ∨ i = q) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, hcard_pq] at hadd
      have heq : (Finset.univ.filter fun i : Fin 8 ↦ mkPos p q i = false) =
          Finset.univ.filter fun i : Fin 8 ↦ ¬(i = p ∨ i = q) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkPos, decide_eq_false_iff_not]
      rw [heq]; omega
    have hcNeg : (Finset.univ.filter fun i : Fin 8 ↦ mkNeg p q i = false).card = 2 := by
      have heq : (Finset.univ.filter fun i : Fin 8 ↦ mkNeg p q i = false) =
          Finset.univ.filter fun i : Fin 8 ↦ i = p ∨ i = q := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkNeg, Bool.not_eq_false',
          decide_eq_true_eq]
      rw [heq, hcard_pq]
    have hsumPos : cubeRademacherSum w8 (mkPos p q) = S8 - 2 * (w8 p + w8 q) := by
      rw [cubeRademacherSum_apply]
      have hdiff : S8 - ∑ i : Fin 8, w8 i * boolSign (mkPos p q i) =
          ∑ i : Fin 8, w8 i * (1 - boolSign (mkPos p q i)) := by
        dsimp [S8]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hzero : ∑ i : Fin 8, w8 i * (1 - boolSign (mkPos p q i)) =
          ∑ i ∈ ({p, q} : Finset (Fin 8)), w8 i * (1 - boolSign (mkPos p q i)) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
        have hnot : ¬(i = p ∨ i = q) := by simpa using hi
        simp only [mkPos, decide_eq_false hnot, boolSign_false]; ring
      rw [hzero, Finset.sum_pair (ne_of_lt hpq)] at hdiff
      have hpt : mkPos p q p = true := decide_eq_true (Or.inl rfl)
      have hqt : mkPos p q q = true := decide_eq_true (Or.inr rfl)
      rw [hpt, hqt, boolSign_true] at hdiff
      linarith
    have hsumNeg : cubeRademacherSum w8 (mkNeg p q) = -(cubeRademacherSum w8 (mkPos p q)) := by
      simp only [cubeRademacherSum_apply, mkNeg, mkPos, boolSign_not, mul_neg,
        Finset.sum_neg_distrib]
    exact ⟨hcPos, hcNeg, by linarith, by linarith⟩
  have hmkPos_inj : ∀ {a₁ b₁ a₂ b₂ : Fin 8}, a₁ < b₁ → a₂ < b₂ →
      mkPos a₁ b₁ = mkPos a₂ b₂ → (a₁, b₁) = (a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ h1 h2 heq
    have ha1 : a₁ = a₂ ∨ a₁ = b₂ := by simpa [mkPos] using congrFun heq a₁
    have hb1 : b₁ = a₂ ∨ b₁ = b₂ := by simpa [mkPos] using congrFun heq b₁
    have ha2 : a₂ = a₁ ∨ a₂ = b₁ := by simpa [mkPos] using congrFun heq a₂
    have hb2 : b₂ = a₁ ∨ b₂ = b₁ := by simpa [mkPos] using congrFun heq b₂
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact absurd rfl (ne_of_lt h1)
    · rfl
    · exact absurd (lt_trans h2 h1) (lt_irrefl _)
    · exact absurd rfl (ne_of_lt h1)
  have hmkNeg_inj : ∀ {a₁ b₁ a₂ b₂ : Fin 8}, a₁ < b₁ → a₂ < b₂ →
      mkNeg a₁ b₁ = mkNeg a₂ b₂ → (a₁, b₁) = (a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ h1 h2 heq
    apply hmkPos_inj h1 h2
    funext i
    have hi : (!mkPos a₁ b₁ i) = (!mkPos a₂ b₂ i) := congrFun heq i
    cases h₁ : mkPos a₁ b₁ i <;> cases h₂ : mkPos a₂ b₂ i <;> simp_all
  have hpos_ne_neg : ∀ u v : Fin 8 → Bool,
      (Finset.univ.filter fun i : Fin 8 ↦ u i = false).card = 6 →
      (Finset.univ.filter fun i : Fin 8 ↦ v i = false).card = 2 → u ≠ v := by
    intro u v h6 h2' heq; subst heq; omega
  let u1p := mkPos (6 : Fin 8) (7 : Fin 8)
  let u1n := mkNeg (6 : Fin 8) (7 : Fin 8)
  let u2p := mkPos (5 : Fin 8) (7 : Fin 8)
  let u2n := mkNeg (5 : Fin 8) (7 : Fin 8)
  let u3p := mkPos p₃ q₃
  let u3n := mkNeg p₃ q₃
  have hv1 := hpair_vec (6 : Fin 8) (7 : Fin 8) (by decide) hw1
  have hv2 := hpair_vec (5 : Fin 8) (7 : Fin 8) (by decide) hw2
  have hv3 := hpair_vec p₃ q₃ hpq₃ hw3
  let M6 : Finset (Fin 8 → Bool) := {u1p, u1n, u2p, u2n, u3p, u3n}
  have hM6_card : M6.card = 6 := by
    have h12p : u1p ≠ u2p := fun h ↦ by
      have := hmkPos_inj (by decide) (by decide) h
      exact (by decide : ((6 : Fin 8), (7 : Fin 8)) ≠ ((5 : Fin 8), (7 : Fin 8))) this
    have h13p : u1p ≠ u3p := fun h ↦ hne31 (hmkPos_inj (by decide) hpq₃ h).symm
    have h23p : u2p ≠ u3p := fun h ↦ hne32 (hmkPos_inj (by decide) hpq₃ h).symm
    have h12n : u1n ≠ u2n := fun h ↦ by
      have := hmkNeg_inj (by decide) (by decide) h
      exact (by decide : ((6 : Fin 8), (7 : Fin 8)) ≠ ((5 : Fin 8), (7 : Fin 8))) this
    have h13n : u1n ≠ u3n := fun h ↦ hne31 (hmkNeg_inj (by decide) hpq₃ h).symm
    have h23n : u2n ≠ u3n := fun h ↦ hne32 (hmkNeg_inj (by decide) hpq₃ h).symm
    have hpn11 : u1p ≠ u1n := hpos_ne_neg _ _ hv1.1 hv1.2.1
    have hpn12 : u1p ≠ u2n := hpos_ne_neg _ _ hv1.1 hv2.2.1
    have hpn13 : u1p ≠ u3n := hpos_ne_neg _ _ hv1.1 hv3.2.1
    have hpn21 : u1n ≠ u2p := (hpos_ne_neg _ _ hv2.1 hv1.2.1).symm
    have hpn22 : u2p ≠ u2n := hpos_ne_neg _ _ hv2.1 hv2.2.1
    have hpn23 : u2p ≠ u3n := hpos_ne_neg _ _ hv2.1 hv3.2.1
    have hpn31 : u1n ≠ u3p := (hpos_ne_neg _ _ hv3.1 hv1.2.1).symm
    have hpn32 : u2n ≠ u3p := (hpos_ne_neg _ _ hv3.1 hv2.2.1).symm
    have hpn33 : u3p ≠ u3n := hpos_ne_neg _ _ hv3.1 hv3.2.1
    dsimp only [M6]
    rw [Finset.card_insert_of_notMem (by simp [hpn11, h12p, hpn12, h13p, hpn13]),
      Finset.card_insert_of_notMem (by simp [hpn21, h12n, hpn31, h13n]),
      Finset.card_insert_of_notMem (by simp [hpn22, h23p, hpn23]),
      Finset.card_insert_of_notMem (by simp [hpn32, h23n]),
      Finset.card_insert_of_notMem (by simp [hpn33]),
      Finset.card_singleton]
  have hdisj_G8_M6 : Disjoint G8 M6 := by
    rw [Finset.disjoint_left]
    intro u huG huM
    have hmem := (Finset.mem_filter.mp huG).2
    simp only [M6, Finset.mem_insert, Finset.mem_singleton] at huM
    rcases huM with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hv1.1] at hmem; revert hmem; decide
    · rw [hv1.2.1] at hmem; revert hmem; decide
    · rw [hv2.1] at hmem; revert hmem; decide
    · rw [hv2.2.1] at hmem; revert hmem; decide
    · rw [hv3.1] at hmem; revert hmem; decide
    · rw [hv3.2.1] at hmem; revert hmem; decide
  have hp2 : ((18 : ℝ) / 2 ^ 8) * (999 / 1000 : ℝ) + ((6 : ℝ) / 2 ^ 8) * (1 / 2 : ℝ) ≤
      tailP2 h2 a := by
    rw [tailP2_apply]
    have helim := cubeProb_elim_prefix 8 (by omega) (dropWeights 2 a)
      {x : ℝ | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ |x|}
    have hset_eq : {ω : Fin (n - 2) → Bool | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 2 a) ω|} =
        {ω : Fin (n - 2) → Bool | cubeRademacherSum (dropWeights 2 a) ω ∈
          {x : ℝ | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ |x|}} := rfl
    rw [hset_eq, helim]
    let f (u : Fin 8 → Bool) : ℝ :=
      cubeProb {v : Fin (n - 2 - 8) → Bool |
        cubeRademacherSum (takeWeights 8 (by omega) (dropWeights 2 a)) u +
          cubeRademacherSum (dropWeights 8 (dropWeights 2 a)) v ∈
          {x : ℝ | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ |x|}}
    have hle_G8 : ∀ u ∈ G8, (999 / 1000 : ℝ) ≤ f u := fun u hu ↦ by
      dsimp only [f]
      have h1 := hG8_slice u hu
      have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ :=
        ha.antitone (Fin.mk_le_mk.mpr (by omega : (0 : ℕ) ≤ 1))
      let eIdx : Fin (n - 2 - 8) ≃ Fin (n - (2 + 8)) := finCongr (by omega)
      let eCube : (Fin (n - 2 - 8) → Bool) ≃ (Fin (n - (2 + 8)) → Bool) :=
        Equiv.arrowCongr eIdx (Equiv.refl Bool)
      have hcard : Fintype.card (Fin (n - 2 - 8)) = Fintype.card (Fin (n - (2 + 8))) := by
        simp only [Fintype.card_fin]; omega
      refine h1.trans ?_
      rw [← cubeProb_preimage_equiv hcard eCube]
      refine cubeProb_mono fun v hv ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
      have hsum : cubeRademacherSum (dropWeights 8 (dropWeights 2 a)) v =
          cubeRademacherSum (dropWeights (2 + 8) a) (eCube v) := by
        simp only [cubeRademacherSum_apply]
        rw [← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [dropWeights_apply, eCube, Equiv.arrowCongr_apply]
        congr 2; apply Fin.ext; simp only [eIdx, finCongr_apply, Fin.val_cast]; omega
      rw [hsum]; linarith
    have hle_M6 : ∀ u ∈ M6, (1 / 2 : ℝ) ≤ f u := fun u hu ↦ by
      have habs : 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ |cubeRademacherSum w8 u| := by
        simp only [M6, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact le_trans hS8_half.le (hv1.2.2.1.trans (le_abs_self _))
        · exact le_trans hS8_half.le ((by linarith [hv1.2.2.2] : S8 / 2 ≤ _).trans (neg_le_abs _))
        · exact le_trans hS8_half.le (hv2.2.2.1.trans (le_abs_self _))
        · exact le_trans hS8_half.le ((by linarith [hv2.2.2.2] : S8 / 2 ≤ _).trans (neg_le_abs _))
        · exact le_trans hS8_half.le (hv3.2.2.1.trans (le_abs_self _))
        · exact le_trans hS8_half.le ((by linarith [hv3.2.2.2] : S8 / 2 ≤ _).trans (neg_le_abs _))
      exact half_slice_ge_of_abs_ge (dropWeights 8 (dropWeights 2 a)) _ _ habs
    have hsum_ge : (18 : ℝ) * (999 / 1000 : ℝ) + (6 : ℝ) * (1 / 2 : ℝ) ≤
        ∑ u : Fin 8 → Bool, f u := by
      calc
        (18 : ℝ) * (999 / 1000 : ℝ) + (6 : ℝ) * (1 / 2 : ℝ)
            = (∑ _ ∈ G8, (999 / 1000 : ℝ)) + (∑ _ ∈ M6, (1 / 2 : ℝ)) := by
              simp [hG8_card, hM6_card]
        _ ≤ (∑ u ∈ G8, f u) + (∑ u ∈ M6, f u) :=
            add_le_add (Finset.sum_le_sum hle_G8) (Finset.sum_le_sum hle_M6)
        _ = ∑ u ∈ G8 ∪ M6, f u := (Finset.sum_union hdisj_G8_M6).symm
        _ ≤ ∑ u : Fin 8 → Bool, f u :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ cubeProb_nonneg _
    have hpow : (0 : ℝ) < (2 : ℝ) ^ 8 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hpow.le)
    dsimp only [f] at hmul
    linarith
  have hp3' : (18 / 256 : ℝ) * (999 / 1000 : ℝ) ≤ tailP3 h2 a := le_trans (by norm_num) hp3
  have hp2' : (18 / 256 : ℝ) * (999 / 1000 : ℝ) + 3 / 256 ≤ tailP2 h2 a :=
    le_trans (by norm_num) hp2
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; exact hsum)
  linarith

/-- Uniform case endgame (Section 6.1): if `6 ≤ k₀ ≤ 10`, `a₂ - a_{k₀ - 1} ≤ 20 δ`,
`a₂ + a₃ + a₄ < 1`, and the small-weight tail variance is at most `240000 * δ²` (and `< δ / 1000`),
then `Pr[|X| ≥ 1] < 7 / 32` is impossible. -/
theorem f1_uniform_endgame {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hk6 :
      let h2 := hF1.two_le_length
      6 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩))
    (hk10 :
      let h2 := hF1.two_le_length
      bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ 10)
    (hunif :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      have hkn : k₀ ≤ n := bigCount_le_length a _
      a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩ ≤ 20 * (1 / 2 - a ⟨1, by omega⟩))
    (hsum5 :
      let h2 := hF1.two_le_length
      have hkn : bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ n := bigCount_le_length a _
      a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ < 1)
    (htail_sq :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 ≤
        240000 * (1 / 2 - a ⟨1, by omega⟩) ^ 2)
    (htail_lt :
      let h2 := hF1.two_le_length
      let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 <
        (1 / 2 - a ⟨1, by omega⟩) / 1000) :
    False := by
  dsimp only at hk6 hk10 hunif hsum5 htail_sq htail_lt
  rcases f1_basic_bounds hF1 with ⟨h2, ha, hδ0, hδ, hτ0, hτ2δ, _, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a τ
  have hkn : k₀ ≤ n := bigCount_le_length a τ
  have hbig_sq := sum_sq_big_tail_bounds hF1 (by omega) hkn htail_lt
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by
    rcases (inFamilyF1_iff _ a).mp hF1 with ⟨_, _, hsum, _⟩; exact hsum)
  have hp2_nn : 0 ≤ tailP2 h2 a := by rw [tailP2_apply]; exact cubeProb_nonneg _
  have hp3_nn : 0 ≤ tailP3 h2 a := by rw [tailP3_apply]; exact cubeProb_nonneg _
  have hbound_a_last : ∀ (m : ℕ) (hm : k₀ - 2 = m) (c : ℝ),
      0 < c → (m : ℝ) * (c + 20 * δ) ^ 2 ≤ 4999 / 10000 → c ≤ a ⟨k₀ - 1, by omega⟩ := by
    intro m hm c hc hmc
    by_contra hltc
    push Not at hltc
    have hsum_le : ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2 ≤
        (m : ℝ) * (c + 20 * δ) ^ 2 := by
      calc
        ∑ j : Fin (k₀ - 2), a ⟨2 + j.1, by omega⟩ ^ 2
            ≤ ∑ _ : Fin (k₀ - 2), (c + 20 * δ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj_le : a ⟨2 + j.1, by omega⟩ ≤ a ⟨2, by omega⟩ :=
                ha.antitone (Fin.mk_le_mk.mpr (by omega))
              have hj_pos : 0 < a ⟨2 + j.1, by omega⟩ := ha.pos _
              nlinarith
        _ = (m : ℝ) * (c + 20 * δ) ^ 2 := by simp [hm]
    linarith
  have hodd_case : ∀ (m : ℕ), k₀ = 2 + m → Odd m → m ≤ 8 →
      (1 / 4 : ℝ) ≤ a ⟨k₀ - 1, by omega⟩ → False := by
    intro m hm hodd hm8 hlow
    have htail_m : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 + m ≤ i.1), a i ^ 2 < δ / 1000 := by
      simpa only [← hm] using htail_lt
    have htiny_m := cor_f1_resttiny (k₀ := 2 + m) (by omega) hδ0 hδ htail_m
    have hunif_m : a ⟨2, by omega⟩ - a ⟨2 + m - 1, by omega⟩ ≤ 20 * δ := by
      simpa only [← hm] using hunif
    have hlow_m : (1 / 4 : ℝ) ≤ a ⟨2 + m - 1, by omega⟩ := by simpa only [← hm] using hlow
    have hp1 : (999 / 1000 : ℝ) ≤ tailP1 h2 a := by
      rw [tailP1_apply]
      have h := cubeProb_tail_drop2_prefix_ge (m := m) (by omega) a τ Finset.univ (999 / 1000) ?_
      · have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) / 2 ^ m = 1 := by
          simp [Fintype.card_bool]
        rw [hcard, one_mul] at h
        exact h
      · intro u _
        refine resttiny_slice_ge a htiny_m τ _ ?_
        have happ := uniform_head_approx ha (m := m) (by omega)
          (by rcases hodd with ⟨r, rfl⟩; omega) hunif_m u
        have hS_int : (1 : ℝ) ≤ |∑ j : Fin m, boolSign (u j)| := by
          rw [sum_boolSign_eq_two_mul_count_false]
          rcases hodd with ⟨r, rfl⟩
          set c := (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ u i = false).card
          have habs : (1 : ℤ) ≤ |2 * (c : ℤ) - (2 * r + 1 : ℤ)| := by
            rcases le_or_gt 0 (2 * (c : ℤ) - (2 * r + 1 : ℤ)) with h0 | h0
            · rw [abs_of_nonneg h0]; omega
            · rw [abs_of_neg h0]; omega
          exact_mod_cast habs
        have hprod : a ⟨2 + m - 1, by omega⟩ ≤
            |a ⟨2 + m - 1, by omega⟩ * ∑ j : Fin m, boolSign (u j)| := by
          rw [abs_mul, abs_of_pos (ha.pos _)]
          nlinarith
        have htri := abs_sub_abs_le_abs_sub
          (a ⟨2 + m - 1, by omega⟩ * ∑ j : Fin m, boolSign (u j))
          (cubeRademacherSum (takeWeights m (by omega) (dropWeights 2 a)) u)
        rw [abs_sub_comm] at htri
        have hmR : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
        have herr : (m : ℝ) * (20 * δ) ≤ 160 * δ := by nlinarith
        linarith
    linarith
  have hk_cases : k₀ = 6 ∨ k₀ = 7 ∨ k₀ = 8 ∨ k₀ = 9 ∨ k₀ = 10 := by omega
  rcases hk_cases with hk | hk | hk | hk | hk
  · have hlow : (35 / 100 : ℝ) ≤ a ⟨k₀ - 1, by omega⟩ :=
      hbound_a_last 4 (by omega) (35 / 100) (by norm_num) (by nlinarith)
    have ha2 : a ⟨k₀ - 1, by omega⟩ ≤ a ⟨2, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
    have ha3 : a ⟨k₀ - 1, by omega⟩ ≤ a ⟨3, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
    have ha4 : a ⟨k₀ - 1, by omega⟩ ≤ a ⟨4, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
    linarith
  · exact hodd_case 5 (by omega) ⟨2, by omega⟩ (by omega)
      (hbound_a_last 5 (by omega) (1 / 4) (by norm_num) (by nlinarith))
  · have hlow : (288 / 1000 : ℝ) ≤ a ⟨7, by omega⟩ := by
      have h := hbound_a_last 6 (by omega) (288 / 1000) (by norm_num) (by nlinarith)
      rwa [show (⟨k₀ - 1, by omega⟩ : Fin n) = ⟨7, by omega⟩ from Fin.ext (by dsimp; omega)] at h
    have hunif8 : a ⟨2, by omega⟩ - a ⟨7, by omega⟩ ≤ 20 * δ := by
      have h : a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩ ≤ 20 * δ := hunif
      rwa [show (⟨k₀ - 1, by omega⟩ : Fin n) = ⟨7, by omega⟩ from Fin.ext (by dsimp; omega)] at h
    exact f1_uniform_endgame_k8 hF1 hlt hk hunif8 hlow (by simpa only [hk] using htail_lt)
  · exact hodd_case 7 (by omega) ⟨3, by omega⟩ (by omega)
      (hbound_a_last 7 (by omega) (1 / 4) (by norm_num) (by nlinarith))
  · have hlow : (249 / 1000 : ℝ) ≤ a ⟨9, by omega⟩ := by
      have h := hbound_a_last 8 (by omega) (249 / 1000) (by norm_num) (by nlinarith)
      rwa [show (⟨k₀ - 1, by omega⟩ : Fin n) = ⟨9, by omega⟩ from Fin.ext (by dsimp; omega)] at h
    have hunif10 : a ⟨2, by omega⟩ - a ⟨9, by omega⟩ ≤ 20 * δ := by
      have h : a ⟨2, by omega⟩ - a ⟨k₀ - 1, by omega⟩ ≤ 20 * δ := hunif
      rwa [show (⟨k₀ - 1, by omega⟩ : Fin n) = ⟨9, by omega⟩ from Fin.ext (by dsimp; omega)] at h
    exact f1_uniform_endgame_k10 hF1 hlt hk hunif10 hlow
      (by simpa only [hk] using htail_sq) (by simpa only [hk] using htail_lt)

end Papers.arxiv_2104_10005
