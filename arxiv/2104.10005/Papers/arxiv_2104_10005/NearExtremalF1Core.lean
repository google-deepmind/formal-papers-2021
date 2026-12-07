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

public import Papers.arxiv_2104_10005.Basic
public import Papers.arxiv_2104_10005.AntiConcentration
public import Papers.arxiv_2104_10005.StoppedWalk

import Mathlib.Tactic

/-!
# Near-Extremal `7 / 64` Analysis: Proposition 6.1 and Family `F₁` Core

This module formalizes the DP-independent core arguments of Section 6 and Section 6.1 of
`arXiv:2104.10005v4` under standard Lean axioms:

- **Central binomial and stopped-walk reflection helpers**: `choose_two_mul_div_four_pow_le`,
  `choose_half_div_two_pow_le`, and `half_stoppedSuccessProb_le_cubeProb_abs_ge`.
- **Large leading weight bound**: `prop_a1_ge_14_15` (`a₁ ≥ 14 / 15 ⇒ Pr[X ≥ 1] ≥ 7 / 64`).
- **Near-extremal families and two-variable tail decomposition**: `InFamilyF1`, `InFamilyF2`,
  `InFamilyF3`, `tailP1`, `tailP2`, `tailP3`, `quarter_sum_tailP_le_cubeProb_abs_ge`,
  `tailP3_le_tailP2`, `seven_div_32_le_of_sum_three_ge_one`, and `bigCount`.
- **Family `F₁(10⁻⁹)` core structural claims**: `claim_f1_aroundhalffirst`,
  `claim_f1_exampleone`, and `cor_f1_resttiny`.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 6, Proposition 6.1 (lines 1054–1060): `prop_a1_ge_14_15`.
  - Section 6, family definitions (line 1062): `InFamilyF1`, `InFamilyF2`, `InFamilyF3`.
  - Section 6.1 (Eq. (41), Eq. (42), lines 1100–1137):
    `tailP1`, `tailP2`, `tailP3`, `quarter_sum_tailP_le_cubeProb_abs_ge`, `tailP3_le_tailP2`,
    `seven_div_32_le_of_sum_three_ge_one`, `bigCount`.
  - Section 6.1, Claim 6.4 (lines 1143–1149): `claim_f1_aroundhalffirst`.
  - Section 6.1, Claim 6.5 (lines 1151–1161): `claim_f1_exampleone`.
  - Section 6.1, Corollary 6.7 (lines 1214–1216): `cor_f1_resttiny`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Central Binomial Bounds and Stopped-Walk Reflection -/

/-- Sharp elementary bound on even central binomial probabilities:
`Nat.choose (2 * m) m / 4 ^ m ≤ 1 / √(3 * m + 1)` for all `m : ℕ`. -/
theorem choose_two_mul_div_four_pow_le (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) / 4 ^ m ≤ 1 / Real.sqrt (3 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec_nat : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 : Nat.choose (2 * m) (m + 1) * (m + 1) = Nat.choose (2 * m) m * m := by
        simpa [show 2 * m - m = m by omega] using Nat.choose_succ_right_eq (2 * m) m
      have h2 : Nat.choose (2 * m + 1) (m + 1) =
          Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1) :=
        Nat.choose_succ_succ (2 * m) m
      have h3 : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
        have hs : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [hs, Nat.choose_succ_succ (2 * m + 1) m,
          Nat.choose_symm_of_eq_add (by omega : 2 * m + 1 = m + (m + 1))]
        ring
      calc
        (m + 1) * Nat.choose (2 * (m + 1)) (m + 1)
            = 2 * ((m + 1) * Nat.choose (2 * m) m +
                Nat.choose (2 * m) (m + 1) * (m + 1)) := by
              rw [h3, h2]; ring
        _ = 2 * ((m + 1) * Nat.choose (2 * m) m + Nat.choose (2 * m) m * m) := by rw [h1]
        _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by ring
    have hrec : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / 4 ^ (m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((Nat.choose (2 * m) m : ℝ) / 4 ^ m) := by
      have hcast : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
        exact_mod_cast hrec_nat
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      field_simp [hm1, h4]
      nlinarith
    have hstep : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (1 / Real.sqrt (3 * m + 1)) ≤
        1 / Real.sqrt (3 * (m + 1 : ℕ) + 1) := by
      have hp1 : 0 < Real.sqrt (3 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hp2 : 0 < Real.sqrt (3 * ((m + 1 : ℕ) : ℝ) + 1) :=
        Real.sqrt_pos.mpr (by positivity)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hp2, one_mul]
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hm2 : (2 * (m : ℝ) + 2) ^ 2 > 0 := by positivity
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hm2]
      push_cast
      nlinarith
    calc
      (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / 4 ^ (m + 1)
          = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
              ((Nat.choose (2 * m) m : ℝ) / 4 ^ m) := hrec
      _ ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (1 / Real.sqrt (3 * m + 1)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 1 / Real.sqrt (3 * (m + 1 : ℕ) + 1) := hstep

/-- Unified elementary bound on central binomial probabilities:
`Nat.choose m (m / 2) / 2 ^ m ≤ 1 / √(3 * (m / 2) + 1)` for all `m : ℕ`. -/
theorem choose_half_div_two_pow_le (m : ℕ) :
    (Nat.choose m (m / 2) : ℝ) / 2 ^ m ≤ 1 / Real.sqrt (3 * (m / 2 : ℕ) + 1) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact choose_two_mul_div_four_pow_le k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hrec_nat : (k + 1) * Nat.choose (2 * k + 1) k =
        (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
        simpa [show 2 * k - k = k by omega] using Nat.choose_succ_right_eq (2 * k) k
      have h2 : Nat.choose (2 * k + 1) (k + 1) =
          Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) :=
        Nat.choose_succ_succ (2 * k) k
      have h3 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
        Nat.choose_symm_of_eq_add (by omega)
      calc
        (k + 1) * Nat.choose (2 * k + 1) k
            = (k + 1) * Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) * (k + 1) := by
              rw [← h3, h2]; ring
        _ = (k + 1) * Nat.choose (2 * k) k + Nat.choose (2 * k) k * k := by rw [h1]
        _ = (2 * k + 1) * Nat.choose (2 * k) k := by ring
    have hle : (Nat.choose (2 * k + 1) k : ℝ) / 2 ^ (2 * k + 1) ≤
        (Nat.choose (2 * k) k : ℝ) / 4 ^ k := by
      have hcast : ((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ) =
          (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast hrec_nat
      have hpow : (2 : ℝ) ^ (2 * k + 1) = 2 * 4 ^ k := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hc0 : (0 : ℝ) ≤ Nat.choose (2 * k) k := Nat.cast_nonneg _
      have h4 : (0 : ℝ) < 4 ^ k := by positivity
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      nlinarith
    exact hle.trans (choose_two_mul_div_four_pow_le k)

/-- Reflection lower bound from stopped-walk success probability to final Rademacher tail:
`(1 / 2) * stoppedSuccessProb b α ≤ cubeProb {ω | α ≤ |cubeRademacherSum b ω|}`. -/
theorem half_stoppedSuccessProb_le_cubeProb_abs_ge {k : ℕ} (b : Fin k → ℝ) (α : ℝ) :
    (1 / 2 : ℝ) * stoppedSuccessProb b α ≤
      cubeProb {ω | α ≤ |cubeRademacherSum b ω|} := by
  let σ : Equiv.Perm (Fin k) := optimalPerm b α
  let b' : Fin k → ℝ := b ∘ σ
  have hprob_eq : cubeProb {ω | α ≤ |cubeRademacherSum b ω|} =
      cubeProb {ω | α ≤ |cubeRademacherSum b' ω|} := by
    have h := cubeProb_reindex σ b {x : ℝ | α ≤ |x|}
    simpa [b'] using h.symm
  rw [hprob_eq, stoppedSuccessProb_apply]
  let E : Set (Fin k → Bool) := {ω | α ≤ |stoppedWalkFinal b' α ω|}
  let F : Set (Fin k → Bool) := {ω | α ≤ |cubeRademacherSum b' ω|}
  let f : (Fin k → Bool) ≃ (Fin k → Bool) := flipStoppedPrefix b' α
  have hsub : E ⊆ F ∪ f ⁻¹' F := fun ω hω ↦ by
    have h1 : cubeRademacherSum b' ω =
        stoppedWalkFinal b' α ω + stoppedRemainder b' α ω :=
      (stoppedWalkFinal_add_stoppedRemainder b' α ω).symm
    have h2 : cubeRademacherSum b' (f ω) =
        -stoppedWalkFinal b' α ω + stoppedRemainder b' α ω := by
      rw [← stoppedWalkFinal_add_stoppedRemainder b' α (f ω),
        stoppedWalkFinal_flipStoppedPrefix, stoppedRemainder_flipStoppedPrefix]
    have htri : 2 * |stoppedWalkFinal b' α ω| ≤
        |cubeRademacherSum b' ω| + |cubeRademacherSum b' (f ω)| := by
      have hdiff : cubeRademacherSum b' ω - cubeRademacherSum b' (f ω) =
          2 * stoppedWalkFinal b' α ω := by linarith
      have habs := abs_sub (cubeRademacherSum b' ω) (cubeRademacherSum b' (f ω))
      rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
      exact habs
    by_cases hF : α ≤ |cubeRademacherSum b' ω|
    · exact Or.inl hF
    · right
      change α ≤ |cubeRademacherSum b' (f ω)|
      linarith [show α ≤ |stoppedWalkFinal b' α ω| from hω]
  have hle : cubeProb E ≤ cubeProb F + cubeProb (f ⁻¹' F) :=
    (cubeProb_mono hsub).trans (cubeProb_union_le F (f ⁻¹' F))
  rw [cubeProb_preimage_perm f F] at hle
  have hE_eq : {ω | α ≤ |stoppedFinalR b α ω|} = E := by
    ext ω; simp only [Set.mem_ofPred_eq, stoppedFinalR_apply, E, b', σ]
  rw [hE_eq]
  linarith

/-! ### Section 6, Proposition 6.1 -/

/-- Proposition 6.1 (Section 6): if `a` is normalized and `a₀ ≥ 14 / 15`, then
`Pr[X ≥ 1] ≥ 7 / 64`. -/
theorem prop_a1_ge_14_15 {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (h1 : (14 / 15 : ℝ) ≤ a ⟨0, ha.one_le_length⟩) :
    (7 / 64 : ℝ) ≤ cubeProb {ω | 1 ≤ cubeRademacherSum a ω} := by
  have hn1 : 1 ≤ n := ha.one_le_length
  have ha0_le : a ⟨0, hn1⟩ ≤ 1 := ha.le_one ⟨0, hn1⟩
  rcases eq_or_lt_of_le ha0_le with ha0_eq | ha0_lt
  · rw [cubeProb_ge_elim_one hn1 a 1, ha0_eq, sub_self]
    have hge : (1 / 2 : ℝ) ≤ cubeProb {ω | 0 ≤ cubeRademacherSum (dropWeights 1 a) ω} :=
      half_le_cubeProb_nonneg (dropWeights 1 a)
    have hnn : 0 ≤ cubeProb {ω | 1 + 1 ≤ cubeRademacherSum (dropWeights 1 a) ω} :=
      cubeProb_nonneg _
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (add_le_add hge hnn) (by norm_num))
  · let α : ℝ := 1 - a ⟨0, hn1⟩
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hdrop_sq : ∑ j : Fin (n - 1), dropWeights 1 a j ^ 2 = 1 - a ⟨0, hn1⟩ ^ 2 := by
      have h := sum_sq_dropWeights 1 hn1 a
      rw [ha.sum_sq, Fin.sum_univ_one, takeWeights_apply] at h
      exact h
    have hsum_ge : 29 * α ^ 2 ≤ ∑ j : Fin (n - 1), dropWeights 1 a j ^ 2 := by
      rw [hdrop_sq]
      dsimp [α]
      nlinarith
    have hhit : (7 / 8 : ℝ) ≤ stoppedSuccessProb (dropWeights 1 a) α := by
      have h := lemma_hittingprob (b := dropWeights 1 a) (c := 29) (α := α)
        (fun j ↦ by rw [dropWeights_apply]; exact ha.pos _) (by norm_num) hα_pos hsum_ge
      linarith
    have habs : (7 / 16 : ℝ) ≤ cubeProb {ω | α ≤ |cubeRademacherSum (dropWeights 1 a) ω|} := by
      have h := half_stoppedSuccessProb_le_cubeProb_abs_ge (dropWeights 1 a) α
      linarith
    have hpos_tail : (7 / 32 : ℝ) ≤ cubeProb {ω | α ≤ cubeRademacherSum (dropWeights 1 a) ω} := by
      rw [cubeProb_ge_eq_half_abs_ge (dropWeights 1 a) hα_pos]
      linarith
    rw [cubeProb_ge_elim_one hn1 a 1]
    have hnn : 0 ≤ cubeProb {ω | 1 + a ⟨0, hn1⟩ ≤ cubeRademacherSum (dropWeights 1 a) ω} :=
      cubeProb_nonneg _
    exact le_trans (by norm_num)
      (mul_le_mul_of_nonneg_left (add_le_add hpos_tail hnn) (by norm_num))

/-! ### Near-Extremal Families, Two-Variable Tail Decomposition, and Cutoff Index -/

/-- Near-extremal family `F₁(δ)` of normalized weights with `a₀ + a₁ < 1` and `a₁ ≥ 1 / 2 - δ`. -/
def InFamilyF1 (δ : ℝ) {n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∃ h2 : 2 ≤ n, IsNormalizedWeights a ∧
    a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1 ∧
    1 / 2 - δ ≤ a ⟨1, by omega⟩

/-- Definitional equality for `InFamilyF1`. -/
theorem inFamilyF1_def (δ : ℝ) {n : ℕ} :
    InFamilyF1 δ = fun a : Fin n → ℝ ↦
      ∃ h2 : 2 ≤ n, IsNormalizedWeights a ∧
        a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1 ∧
        1 / 2 - δ ≤ a ⟨1, by omega⟩ := by exact rfl

/-- Characterization of `InFamilyF1`. -/
@[grind =]
theorem inFamilyF1_iff (δ : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    InFamilyF1 δ a ↔
      ∃ h2 : 2 ≤ n, IsNormalizedWeights a ∧
        a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1 ∧
        1 / 2 - δ ≤ a ⟨1, by omega⟩ := Iff.rfl

/-- Any weight vector in `F₁(δ)` has length at least `2`. -/
theorem InFamilyF1.two_le_length {δ : ℝ} {n : ℕ} {a : Fin n → ℝ} (h : InFamilyF1 δ a) :
    2 ≤ n := ((inFamilyF1_iff δ a).mp h).1

/-- Near-extremal family `F₂(δ)` of normalized weights with `a₀ + a₁ < 1`, `|a₀ - 2/3| ≤ δ`, and
`|a₁ - 1/3| ≤ δ`. -/
def InFamilyF2 (δ : ℝ) {n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∃ h2 : 2 ≤ n, IsNormalizedWeights a ∧
    a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1 ∧
    |a ⟨0, by omega⟩ - 2 / 3| ≤ δ ∧
    |a ⟨1, by omega⟩ - 1 / 3| ≤ δ

/-- Definitional equality for `InFamilyF2`. -/
theorem inFamilyF2_def (δ : ℝ) {n : ℕ} :
    InFamilyF2 δ = fun a : Fin n → ℝ ↦
      ∃ h2 : 2 ≤ n, IsNormalizedWeights a ∧
        a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1 ∧
        |a ⟨0, by omega⟩ - 2 / 3| ≤ δ ∧
        |a ⟨1, by omega⟩ - 1 / 3| ≤ δ := by exact rfl

/-- Characterization of `InFamilyF2`. -/
@[grind =]
theorem inFamilyF2_iff (δ : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    InFamilyF2 δ a ↔
      ∃ h2 : 2 ≤ n, IsNormalizedWeights a ∧
        a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1 ∧
        |a ⟨0, by omega⟩ - 2 / 3| ≤ δ ∧
        |a ⟨1, by omega⟩ - 1 / 3| ≤ δ := Iff.rfl

/-- Near-extremal family `F₃(δ)` of normalized weights with `a₀ + a₁ + a₂ < 1` and
`a₂ ≥ 1 / 3 - δ`. -/
def InFamilyF3 (δ : ℝ) {n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∃ h3 : 3 ≤ n, IsNormalizedWeights a ∧
    a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1 ∧
    1 / 3 - δ ≤ a ⟨2, by omega⟩

/-- Definitional equality for `InFamilyF3`. -/
theorem inFamilyF3_def (δ : ℝ) {n : ℕ} :
    InFamilyF3 δ = fun a : Fin n → ℝ ↦
      ∃ h3 : 3 ≤ n, IsNormalizedWeights a ∧
        a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1 ∧
        1 / 3 - δ ≤ a ⟨2, by omega⟩ := by exact rfl

/-- Characterization of `InFamilyF3`. -/
@[grind =]
theorem inFamilyF3_iff (δ : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    InFamilyF3 δ a ↔
      ∃ h3 : 3 ≤ n, IsNormalizedWeights a ∧
        a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1 ∧
        1 / 3 - δ ≤ a ⟨2, by omega⟩ := Iff.rfl

/-- First two-variable residual tail probability `p₁ = Pr[|Y| ≥ 1 - a₀ - a₁]`. -/
noncomputable def tailP1 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 2 a) ω|}

/-- Definitional equality for `tailP1`. -/
theorem tailP1_def {n : ℕ} (hn : 2 ≤ n) :
    tailP1 hn = fun a ↦ cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 2 a) ω|} := by exact rfl

/-- Evaluation formula for `tailP1`. -/
@[simp, grind =]
theorem tailP1_apply {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    tailP1 hn a = cubeProb {ω | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 2 a) ω|} := by exact rfl

/-- Second two-variable residual tail probability `p₂ = Pr[|Y| ≥ 1 - a₀ + a₁]`. -/
noncomputable def tailP2 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 2 a) ω|}

/-- Definitional equality for `tailP2`. -/
theorem tailP2_def {n : ℕ} (hn : 2 ≤ n) :
    tailP2 hn = fun a ↦ cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 2 a) ω|} := by exact rfl

/-- Evaluation formula for `tailP2`. -/
@[simp, grind =]
theorem tailP2_apply {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    tailP2 hn a = cubeProb {ω | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 2 a) ω|} := by exact rfl

/-- Third two-variable residual tail probability `p₃ = Pr[|Y| ≥ 1 + a₀ - a₁]`. -/
noncomputable def tailP3 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) : ℝ :=
  cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
    |cubeRademacherSum (dropWeights 2 a) ω|}

/-- Definitional equality for `tailP3`. -/
theorem tailP3_def {n : ℕ} (hn : 2 ≤ n) :
    tailP3 hn = fun a ↦ cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 2 a) ω|} := by exact rfl

/-- Evaluation formula for `tailP3`. -/
@[simp, grind =]
theorem tailP3_apply {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    tailP3 hn a = cubeProb {ω | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
      |cubeRademacherSum (dropWeights 2 a) ω|} := by exact rfl

/-- Lower bound `Pr[|X| ≥ 1] ≥ (1 / 4) * (p₁ + p₂ + p₃)` from two-variable elimination. -/
theorem quarter_sum_tailP_le_cubeProb_abs_ge {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1) :
    (1 / 4 : ℝ) * (tailP1 hn a + tailP2 hn a + tailP3 hn a) ≤
      cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} := by
  have ha0 := ha.pos ⟨0, by omega⟩
  have ha1 := ha.pos ⟨1, by omega⟩
  have ha0_le := ha.le_one ⟨0, by omega⟩
  have ha1_le := ha.le_one ⟨1, by omega⟩
  have h1 : 0 < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ := by linarith
  have h2 : 0 < 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ := by linarith
  have h3 : 0 < 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ := by linarith
  have h4 : 0 < 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ := by linarith
  have hge := cubeProb_abs_ge_one_elim_two_ge hn a
  have h1eq := cubeProb_ge_eq_half_abs_ge (dropWeights 2 a) h1
  have h2eq := cubeProb_ge_eq_half_abs_ge (dropWeights 2 a) h2
  have h3eq := cubeProb_ge_eq_half_abs_ge (dropWeights 2 a) h3
  have h4nn : 0 ≤ cubeProb {ω | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
      cubeRademacherSum (dropWeights 2 a) ω} := cubeProb_nonneg _
  rw [tailP1_apply, tailP2_apply, tailP3_apply]
  linarith

/-- Ordering `tailP3 hn a ≤ tailP2 hn a` for antitone weights (`a₁ ≤ a₀`). -/
theorem tailP3_le_tailP2 {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : Antitone a) :
    tailP3 hn a ≤ tailP2 hn a := by
  rw [tailP3_apply, tailP2_apply]
  refine cubeProb_mono fun ω hω ↦ ?_
  have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ := ha (Fin.mk_le_mk.mpr (by omega))
  rw [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- Antichain shortcut (Eq. (42), Eq. (56)): if `a₂ + a₃ + a₄ ≥ 1`, then
`Pr[|X| ≥ 1] ≥ 7 / 32`. -/
theorem seven_div_32_le_of_sum_three_ge_one {n : ℕ} (hn : 5 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a)
    (hsum : 1 ≤ a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩) :
    (7 / 32 : ℝ) ≤ cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} := by
  have h := cubeProb_abs_ge_of_keyantichain (s := n) (t := 5) (k := 3)
    (by omega) (by omega) hn (b := a) (α := 1) (by norm_num)
    (fun i j hij ↦ ha.antitone (Fin.mk_le_mk.mpr hij))
    (fun i ↦ ha.pos _) (by
      rw [Fin.sum_univ_three]
      simpa using hsum)
  have hval : Nat.sumLargestChoose 3 5 = 25 := by
    rw [Nat.sumLargestChoose_def]
    decide
  rw [hval] at h
  exact le_trans (by norm_num) h

/-- Number of big terms `aᵢ ≥ τ` (0-indexed cutoff `k₀ = k - 1` where `k` is the paper's 1-indexed
first small index). -/
noncomputable def bigCount {n : ℕ} (a : Fin n → ℝ) (τ : ℝ) : ℕ :=
  have := Classical.decPred fun i : Fin n ↦ τ ≤ a i
  (Finset.univ.filter fun i : Fin n ↦ τ ≤ a i).card

/-- Definitional equality for `bigCount`. -/
theorem bigCount_def {n : ℕ} (a : Fin n → ℝ) (τ : ℝ) :
    bigCount a τ =
      have := Classical.decPred fun i : Fin n ↦ τ ≤ a i
      (Finset.univ.filter fun i : Fin n ↦ τ ≤ a i).card := by exact rfl

/-- Trivial upper bound `bigCount a τ ≤ n`. -/
theorem bigCount_le_length {n : ℕ} (a : Fin n → ℝ) (τ : ℝ) : bigCount a τ ≤ n := by
  classical
  rw [bigCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- For antitone weights, `i.1 < bigCount a τ ↔ τ ≤ a i`. -/
theorem lt_bigCount_iff {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (τ : ℝ) (i : Fin n) :
    i.1 < bigCount a τ ↔ τ ≤ a i := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ τ ≤ a j
  have hs_card : s.card = bigCount a τ := by
    rw [bigCount_def]
  rw [← hs_card]
  constructor
  · intro hi
    by_contra hlt
    push Not at hlt
    have hsub : s ⊆ Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      have hle : a j ≤ a i := ha (Fin.mk_le_mk.mpr hge)
      linarith [(Finset.mem_filter.mp hj).2]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1).card = i.1 := by
      let emb : Fin i.1 ↪ Fin n :=
        ⟨fun j ↦ ⟨j.1, lt_trans j.2 i.2⟩,
          fun j₁ j₂ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
      have heq : (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) = Finset.univ.map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have := (Finset.card_le_card hsub).trans_eq hcard
    omega
  · intro hge
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) ⊆ s := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hge.trans (ha (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2))⟩
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1).card = i.1 + 1 := by
      let emb : Fin (i.1 + 1) ↪ Fin n :=
        ⟨fun j ↦ ⟨j.1, by omega⟩,
          fun j₁ j₂ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
      have heq : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1) = Finset.univ.map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨⟨j.1, by omega⟩, rfl⟩,
          fun ⟨m, hm⟩ ↦ by subst hm; exact Nat.lt_succ_iff.mp m.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have := (Finset.card_le_card hsub)
    rw [hcard] at this
    omega

/-- For antitone weights, `bigCount a τ ≤ i.1 ↔ a i < τ`. -/
theorem bigCount_le_iff {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (τ : ℝ) (i : Fin n) :
    bigCount a τ ≤ i.1 ↔ a i < τ := by
  rw [← not_lt, lt_bigCount_iff ha τ i, not_le]

/-! ### Private Helpers for Family `F₁` and Independent Block Counts -/

private theorem f1_basic_params {n : ℕ} {a : Fin n → ℝ} (hF1 : InFamilyF1 (1 / 10 ^ 9) a) :
    ∃ h2 : 2 ≤ n,
      IsNormalizedWeights a ∧
      0 < 1 / 2 - a ⟨1, by omega⟩ ∧
      1 / 2 - a ⟨1, by omega⟩ ≤ 1 / 10 ^ 9 ∧
      0 < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ∧
      1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ 2 * (1 / 2 - a ⟨1, by omega⟩) ∧
      2 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) := by
  rcases hF1 with ⟨h2, ha, hsum, ha1⟩
  have h01 : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
  have hδ0 : 0 < 1 / 2 - a ⟨1, by omega⟩ := by linarith
  have hδ : 1 / 2 - a ⟨1, by omega⟩ ≤ 1 / 10 ^ 9 := by linarith
  have hτ0 : 0 < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ := by linarith
  have hτ2δ : 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ 2 * (1 / 2 - a ⟨1, by omega⟩) := by linarith
  have hbig1 : 1 < bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) :=
    (lt_bigCount_iff ha.antitone _ ⟨1, by omega⟩).mpr (by linarith)
  exact ⟨h2, ha, hδ0, hδ, hτ0, hτ2δ, by omega⟩

private theorem cubeProb_few_block_successes_le {ι : Type*} [Fintype ι] {M K : ℕ}
    (b : ι → ℝ) {S : Fin M → Finset ι}
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂))
    (α : ℝ) (hp : ∀ r : Fin M, (1 / 2 : ℝ) ≤ stoppedSuccessProb (blockWeights b (S r)) α)
    (hKM : (K : ℝ) < (M : ℝ) / 2) :
    cubeProb {ω : ι → Bool |
        have := Classical.decPred fun r : Fin M ↦ ω ∈ blockSuccessEvent b (S r) α
        (Finset.univ.filter fun r : Fin M ↦ ω ∈ blockSuccessEvent b (S r) α).card < K} ≤
      ((M : ℝ) / 4) / ((M : ℝ) / 2 - K) ^ 2 := by
  classical
  let E (r : Fin M) : Set (ι → Bool) := blockSuccessEvent b (S r) α
  let X (r : Fin M) (ω : ι → Bool) : ℝ := (E r).indicator 1 ω
  let p (r : Fin M) : ℝ := stoppedSuccessProb (blockWeights b (S r)) α
  let μ : ℝ := ∑ r : Fin M, p r
  let N (ω : ι → Bool) : ℝ := ∑ r : Fin M, X r ω
  have hX_int : ∀ r : Fin M, ∫ ω, X r ω ∂uniformBoolCubeMeasure ι = p r := fun r ↦ by
    rw [integral_indicator_eq_cubeProb, cubeProb_blockSuccessEvent]
  have hX_sq : ∀ r : Fin M, ∀ ω, X r ω * X r ω = X r ω := fun r ω ↦ by
    by_cases h : ω ∈ E r <;> simp [X, h]
  have hX_indep : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∫ ω, X r₁ ω * X r₂ ω ∂uniformBoolCubeMeasure ι = p r₁ * p r₂ := fun r₁ r₂ hne ↦ by
    have hmul : (fun ω ↦ X r₁ ω * X r₂ ω) = (E r₁ ∩ E r₂).indicator 1 := by
      ext ω; by_cases h1 : ω ∈ E r₁ <;> by_cases h2 : ω ∈ E r₂ <;> simp [X, h1, h2]
    rw [hmul, integral_indicator_eq_cubeProb]
    let S₂ : Fin 2 → Finset ι := ![S r₁, S r₂]
    have hdisj₂ : Pairwise fun i j ↦ Disjoint (S₂ i) (S₂ j) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hdisj hne
      · exact hdisj hne.symm
      · exact (hij rfl).elim
    let Ev (r : Fin M) : Set (S r → Bool) := {u |
      α ≤ |stoppedWalkFinal (blockWeights b (S r) ∘ optimalPerm (blockWeights b (S r)) α) α
        (fun j ↦ u (blockOrderEquiv b (S r) α j))|}
    have hEv_eq (r : Fin M) : {ω : ι → Bool | (fun x : S r ↦ ω x) ∈ Ev r} = E r := by
      ext ω
      simp only [Set.mem_ofPred_eq, E, mem_blockSuccessEvent, blockStoppedR_apply, Ev]
    have hEv_prob (r : Fin M) : cubeProb (Ev r) = p r := by
      rw [← cubeProb_restrict_finset (S r), hEv_eq r]
      exact cubeProb_blockSuccessEvent b (S r) α
    let Ev₂ : ∀ j : Fin 2, Set (S₂ j → Bool) := fun j ↦ match j with
      | ⟨0, _⟩ => Ev r₁
      | ⟨1, _⟩ => Ev r₂
    have hset : E r₁ ∩ E r₂ =
        {ω : ι → Bool | ∀ j : Fin 2, (fun x : S₂ j ↦ ω x) ∈ Ev₂ j} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
        E, mem_blockSuccessEvent, blockStoppedR_apply, Ev₂, Ev]
      rfl
    rw [hset, cubeProb_iInter_disjoint_blocks hdisj₂ Ev₂, Fin.prod_univ_two]
    exact congrArg₂ (· * ·) (hEv_prob r₁) (hEv_prob r₂)
  have hcov : ∀ r₁ r₂ : Fin M,
      ∫ ω, (X r₁ ω - p r₁) * (X r₂ ω - p r₂) ∂uniformBoolCubeMeasure ι =
        if r₁ = r₂ then p r₁ * (1 - p r₁) else 0 := fun r₁ r₂ ↦ by
    have hexp : (fun ω ↦ (X r₁ ω - p r₁) * (X r₂ ω - p r₂)) =
        fun ω ↦ X r₁ ω * X r₂ ω - p r₁ * X r₂ ω - p r₂ * X r₁ ω + p r₁ * p r₂ := by
      ext ω; ring
    rw [hexp, integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_sub (Integrable.of_finite) (Integrable.of_finite),
      integral_sub (Integrable.of_finite) (Integrable.of_finite),
      integral_const_mul, integral_const_mul, hX_int r₁, hX_int r₂, integral_const]
    simp only [probReal_univ, one_smul]
    by_cases h : r₁ = r₂
    · subst h
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
      simp_rw [hX_sq r₁, hX_int r₁]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, hX_indep r₁ r₂ h]; ring
  have hint_sum : ∀ (s : Finset (Fin M)) (f : Fin M → (ι → Bool) → ℝ),
      ∫ ω, (∑ r ∈ s, f r ω) ∂uniformBoolCubeMeasure ι =
        ∑ r ∈ s, ∫ ω, f r ω ∂uniformBoolCubeMeasure ι := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
  have hvar : ∫ ω, (N ω - μ) ^ 2 ∂uniformBoolCubeMeasure ι ≤ (M : ℝ) / 4 := by
    have hsq : (fun ω ↦ (N ω - μ) ^ 2) =
        fun ω ↦ ∑ r₁ : Fin M, ∑ r₂ : Fin M, (X r₁ ω - p r₁) * (X r₂ ω - p r₂) := by
      ext ω
      have hsub : N ω - μ = ∑ r : Fin M, (X r ω - p r) := by
        simp only [N, μ, Finset.sum_sub_distrib]
      rw [hsub, sq, Finset.sum_mul_sum]
    rw [hsq, hint_sum]
    have hinner : ∀ r₁ : Fin M,
        ∫ ω, (∑ r₂ : Fin M, (X r₁ ω - p r₁) * (X r₂ ω - p r₂)) ∂uniformBoolCubeMeasure ι =
          p r₁ * (1 - p r₁) := fun r₁ ↦ by
      rw [hint_sum]
      simp_rw [hcov r₁]
      simp
    simp_rw [hinner]
    calc
      ∑ r : Fin M, p r * (1 - p r) ≤ ∑ _ : Fin M, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ by nlinarith [sq_nonneg (p r - 1 / 2)]
      _ = (M : ℝ) / 4 := by simp [div_eq_mul_inv]
  let Bad : Set (ι → Bool) := {ω |
    (Finset.univ.filter fun r : Fin M ↦ ω ∈ E r).card < K}
  have hμ_ge : (M : ℝ) / 2 ≤ μ := by
    calc
      (M : ℝ) / 2 = ∑ _ : Fin M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ r : Fin M, p r := Finset.sum_le_sum fun r _ ↦ hp r
  have hmarkov : ((M : ℝ) / 2 - K) ^ 2 * cubeProb Bad ≤
      ∫ ω, (N ω - μ) ^ 2 ∂uniformBoolCubeMeasure ι := by
    rw [← integral_indicator_eq_cubeProb, ← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    by_cases hω : ω ∈ Bad
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hN_eq : N ω =
          ((Finset.univ.filter fun r : Fin M ↦ ω ∈ E r).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : ω ∈ E r <;> simp [X, hr]
      have hN_lt : N ω < (K : ℝ) := by rw [hN_eq]; exact_mod_cast hω
      nlinarith
    · rw [Set.indicator_of_notMem hω, mul_zero]; positivity
  have hBad_eq : {ω : ι → Bool |
      have := Classical.decPred fun r : Fin M ↦ ω ∈ blockSuccessEvent b (S r) α
      (Finset.univ.filter fun r : Fin M ↦ ω ∈ blockSuccessEvent b (S r) α).card < K} = Bad := by
    ext ω
    simp only [Set.mem_ofPred_eq, Bad, E]
  rw [hBad_eq]
  have hpos : 0 < ((M : ℝ) / 2 - K) ^ 2 := by nlinarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-! ### Section 6.1: Family `F₁(10⁻⁹)` Structural Claims -/

/-- Claim 6.4: in `F₁(10⁻⁹)`, if `Pr[|X| ≥ 1] < 7 / 32`, then the
squared sum of small weights is at most `240000 * δ²` (and strictly less than `δ / 1000`). -/
theorem claim_f1_aroundhalffirst {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32) :
    let h2 := hF1.two_le_length
    let δ := 1 / 2 - a ⟨1, by omega⟩
    let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 ≤ 240000 * δ ^ 2) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 < δ / 1000) := by
  classical
  dsimp only
  rcases f1_basic_params hF1 with ⟨h2, ha, hδ0, hδ, hτ0, hτ2δ, hk2⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ : ℕ := bigCount a τ
  have hmain : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 ≤
      240000 * δ ^ 2 := by
    by_contra hgt
    push Not at hgt
    let b : Fin (n - 2) → ℝ := dropWeights 2 a
    let s : Finset (Fin (n - 2)) := Finset.univ.filter fun j ↦ k₀ ≤ 2 + j.1
    have hsum_eq : ∑ j ∈ s, b j ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ ⟨2 + j.1, by omega⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun i hi ↦ ?_)
        (fun j _ ↦ by simp only [b, dropWeights_apply])
      have hi2 : 2 ≤ i.1 := le_trans hk2 (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp; have := (Finset.mem_filter.mp hi).2; omega⟩, Fin.ext (by dsimp; omega)⟩
    have hw_bound : ∀ j ∈ s, 0 ≤ b j ^ 2 ∧ b j ^ 2 ≤ 4 * δ ^ 2 := fun j hj ↦ by
      have hj_small : a ⟨2 + j.1, by omega⟩ < τ :=
        (bigCount_le_iff ha.antitone τ ⟨2 + j.1, by omega⟩).mp (Finset.mem_filter.mp hj).2
      have hpos : 0 < b j := by
        simp only [b, dropWeights_apply]
        exact ha.pos ⟨2 + j.1, by omega⟩
      have hlt2δ : b j < 2 * δ := by
        simp only [b, dropWeights_apply]; linarith
      exact ⟨sq_nonneg _, by nlinarith⟩
    let L : Fin 10000 → ℝ := fun _ ↦ 20 * δ ^ 2
    have hsum_L : ∑ r : Fin 10000, (L r + 4 * δ ^ 2) ≤ ∑ j ∈ s, b j ^ 2 := by
      rw [hsum_eq]
      simp only [L, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      linarith
    rcases exists_disjoint_subsets_sum_mem_Icc (by positivity : 0 ≤ 4 * δ ^ 2) hw_bound L
        (fun _ ↦ by positivity) hsum_L with ⟨T, hdisj, hT⟩
    have hp_ge : ∀ r : Fin 10000,
        (1 / 2 : ℝ) ≤ stoppedSuccessProb (blockWeights b (T r)) (2 * δ) := fun r ↦ by
      rw [← cubeProb_blockSuccessEvent]
      have h := lemma_hittingprob_block (a := b) (s := T r) (c := 5) (α := 2 * δ)
        (fun j _ ↦ by simp only [b, dropWeights_apply]; exact ha.pos _)
        (by norm_num) (by positivity)
        (by linarith [(hT r).2.1])
      linarith
    let E : Set (Fin (n - 2) → Bool) := {ω |
      1000 ≤ (Finset.univ.filter fun r : Fin 10000 ↦ ω ∈ blockSuccessEvent b (T r) (2 * δ)).card}
    have hEc : cubeProb Eᶜ ≤ 1 / 100 := by
      have heq : Eᶜ = {ω |
          have := Classical.decPred fun r : Fin 10000 ↦ ω ∈ blockSuccessEvent b (T r) (2 * δ)
          (Finset.univ.filter fun r : Fin 10000 ↦
            ω ∈ blockSuccessEvent b (T r) (2 * δ)).card < 1000} := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E, not_le]
      rw [heq]
      have h := cubeProb_few_block_successes_le (M := 10000) (K := 1000) b hdisj (2 * δ)
        hp_ge (by norm_num)
      exact h.trans (by norm_num)
    let F : Set (Fin (n - 2) → Bool) := {ω | cubeRademacherSum b ω ∈ Set.Ioo (-τ) τ}
    have hEF : cubeProb (E ∩ F) ≤ (1 / 20 : ℝ) * cubeProb E := by
      let P : (Fin 10000 → ℝ) → (Fin 10000 → ℝ) → Prop := fun absR _ ↦
        1000 ≤ (Finset.univ.filter fun r : Fin 10000 ↦ 2 * δ ≤ absR r).card
      have hE_eq : E = {ω | P (fun r ↦ |blockStoppedR b (T r) (2 * δ) ω|)
          (fun r ↦ blockStoppedRem b (T r) (2 * δ) ω)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, E, P]
        have hfilt : (Finset.univ.filter fun r : Fin 10000 ↦
              ω ∈ blockSuccessEvent b (T r) (2 * δ)) =
            Finset.univ.filter fun r : Fin 10000 ↦
              2 * δ ≤ |blockStoppedR b (T r) (2 * δ) ω| := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockSuccessEvent]
        rw [hfilt]
      rw [hE_eq]
      refine cubeProb_inter_le_of_disjoint_blocks b hdisj (fun _ ↦ 2 * δ) P (Set.Ioo (-τ) τ)
        (1 / 20) fun ω hω ↦ ?_
      rcases Finset.exists_subset_card_eq hω with ⟨I, hIsub, hIcard⟩
      let eI : Fin 1000 ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
      let emb : Fin 1000 ↪ Fin 10000 ⊕ {i : Fin (n - 2) // i ∉ Finset.univ.biUnion T} :=
        ⟨fun j ↦ Sum.inl (eI j).1, fun j₁ j₂ h ↦ eI.injective (Subtype.ext (Sum.inl.inj h))⟩
      let rem : ℝ := ∑ r : Fin 10000, blockStoppedRem b (T r) (2 * δ) ω
      have hset_eq : {z : Fin 10000 ⊕ {i : Fin (n - 2) // i ∉ Finset.univ.biUnion T} → Bool |
            cubeRademacherSum (Sum.elim (fun r ↦ blockStoppedR b (T r) (2 * δ) ω)
              (fun i ↦ b i.1)) z + rem ∈ Set.Ioo (-τ) τ} =
          {z | cubeRademacherSum (Sum.elim (fun r ↦ blockStoppedR b (T r) (2 * δ) ω)
              (fun i ↦ b i.1)) z ∈ Set.Ioo ((-rem) - τ) ((-rem) + τ)} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [hset_eq]
      have hlo := obs_keyantichain_inj (t := 1000) (k := 1) emb
        (b := Sum.elim (fun r ↦ blockStoppedR b (T r) (2 * δ) ω) (fun i ↦ b i.1))
        (α := τ) (fun K hKcard ↦ by
          rcases Finset.card_eq_one.mp hKcard with ⟨j, rfl⟩
          rw [Finset.sum_singleton]
          have hemb : emb j = Sum.inl (eI j).1 := rfl
          rw [hemb, Sum.elim_inl]
          have hmem := Finset.mem_filter.mp (hIsub (eI j).2)
          linarith [hmem.2]) (-rem)
      rw [Nat.sumLargestChoose_one_left] at hlo
      have hbin := choose_half_div_two_pow_le 1000
      have hsqrt : (1 / Real.sqrt (3 * (1000 / 2 : ℕ) + 1) : ℝ) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
        simp only [one_mul]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact hlo.trans (hbin.trans hsqrt)
    have hF_split : cubeProb F = cubeProb (E ∩ F) + cubeProb (Eᶜ ∩ F) := by
      rw [← cubeProb_union_disjoint
        (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left)]
      congr 1; ext ω; by_cases h : ω ∈ E <;> simp [h]
    have hEcF : cubeProb (Eᶜ ∩ F) ≤ cubeProb Eᶜ := cubeProb_mono Set.inter_subset_left
    have hE_eq_compl : cubeProb E = 1 - cubeProb Eᶜ := by
      have := cubeProb_compl E; linarith
    have hF_le : cubeProb F ≤ 119 / 2000 := by linarith
    have hp1 : (1881 / 2000 : ℝ) ≤ tailP1 h2 a := by
      rw [tailP1_apply, cubeProb_abs_ge_eq_one_sub_Ioo]
      linarith
    have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha (by linarith)
    have hp2_nn : 0 ≤ tailP2 h2 a := cubeProb_nonneg _
    have hp3_nn : 0 ≤ tailP3 h2 a := cubeProb_nonneg _
    linarith
  exact ⟨hmain, lt_of_le_of_lt hmain (by nlinarith)⟩

/-- Claim 6.5: in `F₁(10⁻⁹)` with small tail variance and
`a₂ + a₃ + a₄ < 1` (whenever `5 ≤ n`), both `a₄` and `a₅` are big (`6 ≤ bigCount`). -/
theorem claim_f1_exampleone {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a)
    (hsum5 : ∀ h5 : 5 ≤ n, a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ < 1)
    (htail :
      let h2 := hF1.two_le_length
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) ≤ i.1), a i ^ 2 <
        (1 / 2 - a ⟨1, by omega⟩) / 1000) :
    let h2 := hF1.two_le_length
    6 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) := by
  classical
  dsimp only at htail ⊢
  rcases f1_basic_params hF1 with ⟨h2, ha, hδ0, hδ, _, _, _⟩
  set δ : ℝ := 1 / 2 - a ⟨1, by omega⟩ with hδ_def
  set τ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ with hτ_def
  set k₀ : ℕ := bigCount a τ with hk₀_def
  by_contra hk
  have hk5 : k₀ ≤ 5 := by omega
  have htail5 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 5 ≤ i.1), a i ^ 2 < δ / 1000 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _) htail
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hk5 (Finset.mem_filter.mp hi).2⟩
  have hsplit : (1 : ℝ) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 5), a i ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 5 ≤ i.1), a i ^ 2 := by
    rw [← ha.sum_sq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < 5)]
    congr 2; ext i; simp [not_lt]
  let S15 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 < 5
  have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 5), a i ^ 2 =
      a ⟨0, by omega⟩ ^ 2 + ∑ i ∈ S15, a i ^ 2 := by
    have hdisj : Disjoint ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) S15 := by
      simp [S15]
    have hunion : ({(⟨0, by omega⟩ : Fin n)} : Finset (Fin n)) ∪ S15 =
        Finset.univ.filter (fun i : Fin n ↦ i.1 < 5) := by
      ext i; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, S15, Fin.ext_iff]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hS15_sq : ∑ i ∈ S15, a i ^ 2 ≤ a ⟨1, by omega⟩ * ∑ i ∈ S15, a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2.1
    have hle : a i ≤ a ⟨1, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr hi1)
    have hpos : 0 < a i := ha.pos i
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle hpos.le
  have hS15_sum : ∑ i ∈ S15, a i < 3 / 2 - δ := by
    let S25 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1 ∧ i.1 < 5
    have hdisj : Disjoint ({(⟨1, by omega⟩ : Fin n)} : Finset (Fin n)) S25 := by
      simp [S25]
    have hunion : ({(⟨1, by omega⟩ : Fin n)} : Finset (Fin n)) ∪ S25 = S15 := by
      ext i; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, S15, S25, Fin.ext_iff]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    have hS25_lt : ∑ i ∈ S25, a i < 1 := by
      by_cases h5 : 5 ≤ n
      · have hS25_eq : S25 = {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
          ext i; simp only [S25, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hS25_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton]
        linarith [hsum5 h5]
      · have hcard : S25.card ≤ 2 := by
          have hsub : S25 ⊆ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1) := fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
          have hle : (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1).card ≤ n - 2 := by
            have hlt2 : (Finset.univ.filter fun i : Fin n ↦ i.1 < 2).card = 2 := by
              have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < 2) =
                  {⟨0, by omega⟩, ⟨1, by omega⟩} := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
              rw [heq, Finset.card_pair (by simp)]
            have hdisj2 : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < 2)
                (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1) :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
            have hunion2 : (Finset.univ.filter fun i : Fin n ↦ i.1 < 2) ∪
                (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1) = Finset.univ := by
              ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              exact iff_true_intro (lt_or_ge i.1 2)
            have hadd := Finset.card_union_of_disjoint hdisj2
            rw [hunion2, Finset.card_fin, hlt2] at hadd
            omega
          exact (Finset.card_le_card hsub).trans (by omega)
        calc
          ∑ i ∈ S25, a i ≤ ∑ _ ∈ S25, a ⟨1, by omega⟩ :=
            Finset.sum_le_sum fun i hi ↦
              ha.antitone (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hi).2.1; omega))
          _ = (S25.card : ℝ) * a ⟨1, by omega⟩ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (1 / 2 - δ) := by
            have hc : (S25.card : ℝ) ≤ 2 := by exact_mod_cast hcard
            have ha1_pos : 0 < a ⟨1, by omega⟩ := ha.pos _
            have ha1_eq : 1 / 2 - δ = a ⟨1, by omega⟩ := by linarith
            rw [ha1_eq]
            exact mul_le_mul_of_nonneg_right hc ha1_pos.le
          _ < 1 := by linarith
    linarith
  have ha0_lt : a ⟨0, by omega⟩ < 1 / 2 + δ := by
    rcases hF1 with ⟨_, _, hsum, _⟩; linarith
  have ha0_pos : 0 < a ⟨0, by omega⟩ := ha.pos _
  have ha1_pos : 0 < a ⟨1, by omega⟩ := ha.pos _
  have ha0_sq : a ⟨0, by omega⟩ ^ 2 < (1 / 2 + δ) ^ 2 := by nlinarith
  have hprod : a ⟨1, by omega⟩ * ∑ i ∈ S15, a i < (1 / 2 - δ) * (3 / 2 - δ) := by nlinarith
  nlinarith

/-- Corollary 6.7: when the squared sum of small weights is `< δ / 1000`
with `0 < δ ≤ 10⁻⁹`, the tail sum of small weights satisfies `Pr[|∑_{i ≥ k₀} aᵢ εᵢ| ≥ 10⁻⁴] < 10⁻³`.
-/
theorem cor_f1_resttiny {n : ℕ} {a : Fin n → ℝ} {k₀ : ℕ} {δ : ℝ}
    (hk₀ : k₀ ≤ n) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 9)
    (htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 < δ / 1000) :
    cubeProb {ω : Fin (n - k₀) → Bool |
      (1 / 10000 : ℝ) ≤ |cubeRademacherSum (dropWeights k₀ a) ω|} < 1 / 1000 := by
  have hcheb := cubeProb_abs_ge_le_sum_sq_div (dropWeights k₀ a) (by norm_num : (0 : ℝ) < 1 / 10000)
  have hsum : ∑ j : Fin (n - k₀), dropWeights k₀ a j ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ ⟨k₀ + j.1, by omega⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun i hi ↦ ?_)
      (fun j _ ↦ by simp only [dropWeights_apply])
    have hik : k₀ ≤ i.1 := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1 - k₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [hsum] at hcheb
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2) / (1 / 10000 : ℝ) ^ 2 <
      (δ / 1000) / (1 / 10000 : ℝ) ^ 2 :=
    div_lt_div_of_pos_right htail (by norm_num)
  have h2 : (δ / 1000) / (1 / 10000 : ℝ) ^ 2 ≤ 1 / 1000 := by
    have heq : (δ / 1000) / (1 / 10000 : ℝ) ^ 2 = 100000 * δ := by ring
    linarith
  exact lt_of_le_of_lt hcheb (lt_of_lt_of_le h1 h2)

end Papers.arxiv_2104_10005
