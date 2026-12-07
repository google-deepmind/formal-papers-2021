module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gopalkrishna Naik, Edwin Peter Lobo,
   Samrat Sen, Ramkrishna Patra, Mir Alimuddin, Tamal Guha, Some Sankar Bhattacharya, Manik
   Banik, "Composition of multipartite quantum systems: perspective from time-like paradigm",
   arXiv:2107.08675 (v2), https://arxiv.org/abs/2107.08675. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08675.SquareBitModels
import all Papers.arxiv_2107_08675.SquareBitModels

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No-Hypersignaling Principle for the Bipartite Square-Bit PR and HS Models

Formalizes the NHP separation between the bipartite PR and HS compositions of two square bits
(`arXiv:2107.08675v2`, Supplemental lines 671–680, citing Dall'Arno *et al.*, PRL 119, 020401,
2017) under standard Lean axioms:
1. **PR model satisfies NHP** ($\kappa(\mathrm{PR}) = 4$): `prModelTheory_hasSignalingDim_four`,
   `prModelTheory_isNoHypersignaling`.
2. **HS model violates NHP** ($\kappa(\mathrm{HS}) > 4$): `hsModelTheory_not_subset_classical_four`,
   `hsModelTheory_signalingDim_gt_four`, `hsModelTheory_not_isNoHypersignaling`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`):
  Supplemental lines 671–680.

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2107_08675
open QuantumInformation
open scoped InnerProductSpace

/-! ### 1. PR model satisfies No-Hypersignaling ($\kappa(\mathrm{PR}) = 4$) -/

private lemma euclid3_inner' (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma squareBitUnit_apply (c : Fin 3) : squareBitUnit c = ![(0 : ℝ), 0, 1] c := rfl
private lemma squareBitPureState_apply (k : Fin 4) (c : Fin 3) :
    squareBitPureState k c =
      (![![1, 0, 1], ![0, 1, 1], ![-1, 0, 1], ![0, -1, 1]] : Fin 4 → Fin 3 → ℝ) k c := by
  fin_cases k <;> rfl
private lemma squareBitRayEffect_apply (k : Fin 4) (c : Fin 3) :
    squareBitRayEffect k c =
      (![![1, 1, 1], ![-1, 1, 1], ![-1, -1, 1], ![1, -1, 1]] : Fin 4 → Fin 3 → ℝ) k c := by
  fin_cases k <;> rfl
private lemma sqBipUnit_def' : sqBipUnit = sqTensor squareBitUnit squareBitUnit := rfl
private lemma sqProdState_def' (ij : Fin 4 × Fin 4) :
    sqProdState ij = sqTensor (squareBitPureState ij.1) (squareBitPureState ij.2) := rfl
private lemma sqProdRayEffect_def' (kl : Fin 4 × Fin 4) :
    sqProdRayEffect kl = sqTensor (squareBitRayEffect kl.1) (squareBitRayEffect kl.2) := rfl

private def sqDual0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
private def sqDual1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 2, 1 / 2, 0]

private lemma inner_squareBitUnit_ray' (k : Fin 4) : ⟪squareBitUnit, squareBitRayEffect k⟫_ℝ =
    1 := by
  rw [euclid3_inner']; fin_cases k <;> norm_num [squareBitUnit_apply, squareBitRayEffect_apply]

private lemma inner_sqDual0_ray (k : Fin 4) :
    ⟪sqDual0, squareBitRayEffect k⟫_ℝ = if k = 0 then 1 else if k = 2 then -1 else 0 := by
  rw [euclid3_inner']; fin_cases k <;> norm_num [sqDual0, squareBitRayEffect_apply]

private lemma inner_sqDual1_ray (k : Fin 4) :
    ⟪sqDual1, squareBitRayEffect k⟫_ℝ = if k = 1 then 1 else if k = 3 then -1 else 0 := by
  rw [euclid3_inner']; fin_cases k <;> norm_num [sqDual1, squareBitRayEffect_apply]

private def prVertexSupp : Fin 12 → Fin 4 → Fin 4 × Fin 4
  | 0  => ![(0, 0), (0, 2), (2, 0), (2, 2)] | 1  => ![(0, 0), (0, 2), (2, 1), (2, 3)]
  | 2  => ![(0, 1), (0, 3), (2, 0), (2, 2)] | 3  => ![(0, 1), (0, 3), (2, 1), (2, 3)]
  | 4  => ![(1, 0), (1, 2), (3, 0), (3, 2)] | 5  => ![(1, 0), (1, 2), (3, 1), (3, 3)]
  | 6  => ![(1, 1), (1, 3), (3, 0), (3, 2)] | 7  => ![(1, 1), (1, 3), (3, 1), (3, 3)]
  | 8  => ![(0, 0), (2, 0), (1, 2), (3, 2)] | 9  => ![(0, 2), (2, 2), (1, 0), (3, 0)]
  | 10 => ![(0, 1), (2, 1), (1, 3), (3, 3)] | 11 => ![(0, 3), (2, 3), (1, 1), (3, 1)]

private lemma prVertexSupp_inj (i : Fin 12) : Function.Injective (prVertexSupp i) := by
  intro a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | cases h

private lemma prVertexSupp_sum (i : Fin 12) :
    ∑ r : Fin 4, (1 / 4 : ℝ) • sqProdRayEffect (prVertexSupp i r) = sqBipUnit := by
  ext ⟨c₁, c₂⟩; rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four, sqProdRayEffect_def', sqBipUnit_def',
    sqTensor_apply]
  fin_cases i <;> fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [prVertexSupp, squareBitRayEffect_apply, squareBitUnit_apply]

private def prVertexVec (i : Fin 12) (kl : Fin 4 × Fin 4) : ℝ :=
  if ∃ r, prVertexSupp i r = kl then 1 / 4 else 0

private lemma prVertexVec_nonneg (i : Fin 12) (kl : Fin 4 × Fin 4) : 0 ≤ prVertexVec i kl := by
  dsimp [prVertexVec]; split_ifs <;> norm_num

private lemma prVertexVec_sum_eq (i : Fin 12) {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : Fin 4 × Fin 4 → M) :
    ∑ kl : Fin 4 × Fin 4, prVertexVec i kl • f kl =
      ∑ r : Fin 4, (1 / 4 : ℝ) • f (prVertexSupp i r) := by
  classical
  rw [show (fun kl => prVertexVec i kl • f kl) = fun kl =>
      ∑ r : Fin 4, if prVertexSupp i r = kl then (1 / 4 : ℝ) • f kl else 0 from funext fun kl => by
    dsimp [prVertexVec]; split_ifs with h
    · obtain ⟨r₀, hr₀⟩ := h; rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · exact fun r _ hne => ite_eq_right_iff.mpr fun heq =>
          absurd (prVertexSupp_inj i (heq.trans hr₀.symm)) hne
      · exact fun hm => False.elim (hm (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero fun r _ => ite_eq_right_iff.mpr fun heq =>
        False.elim (h ⟨r, heq⟩), zero_smul]]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => by simp

private lemma prVertexVec_effect_sum (i : Fin 12) :
    ∑ kl : Fin 4 × Fin 4, prVertexVec i kl • sqProdRayEffect kl = sqBipUnit := by
  rw [prVertexVec_sum_eq]; exact prVertexSupp_sum i

private lemma prWeights_equations {s : Fin 4 × Fin 4 → ℝ}
    (hsum : ∑ kl, s kl • sqProdRayEffect kl = sqBipUnit) :
    (∑ kl, s kl = 1) ∧
      (s (0, 0) + s (0, 1) + s (0, 2) + s (0, 3) = s (2, 0) + s (2, 1) + s (2, 2) + s (2, 3)) ∧
      (s (1, 0) + s (1, 1) + s (1, 2) + s (1, 3) = s (3, 0) + s (3, 1) + s (3, 2) + s (3, 3)) ∧
      (s (0, 0) + s (1, 0) + s (2, 0) + s (3, 0) = s (0, 2) + s (1, 2) + s (2, 2) + s (3, 2)) ∧
      (s (0, 1) + s (1, 1) + s (2, 1) + s (3, 1) = s (0, 3) + s (1, 3) + s (2, 3) + s (3, 3)) ∧
      (s (0, 0) + s (2, 2) = s (0, 2) + s (2, 0)) ∧ (s (0, 1) + s (2, 3) = s (0, 3) + s (2, 1)) ∧
      (s (1, 0) + s (3, 2) = s (1, 2) + s (3, 0)) ∧
        (s (1, 1) + s (3, 3) = s (1, 3) + s (3, 1)) := by
  have hpair : ∀ u v : EuclideanSpace ℝ (Fin 3), ∑ k : Fin 4, ∑ l : Fin 4,
      s (k, l) * (⟪u, squareBitRayEffect k⟫_ℝ * ⟪v, squareBitRayEffect l⟫_ℝ) =
        ⟪u, squareBitUnit⟫_ℝ * ⟪v, squareBitUnit⟫_ℝ := fun u v => by
    simpa only [inner_sum, real_inner_smul_right, sqProdRayEffect_def', sqBipUnit_def',
      inner_sqTensor, Fintype.sum_prod_type] using congrArg (fun x => ⟪sqTensor u v, x⟫_ℝ) hsum
  have q0 := hpair squareBitUnit squareBitUnit
  have q1 := hpair sqDual0 squareBitUnit; have q2 := hpair sqDual1 squareBitUnit
  have q3 := hpair squareBitUnit sqDual0; have q4 := hpair squareBitUnit sqDual1
  have q5 := hpair sqDual0 sqDual0; have q6 := hpair sqDual0 sqDual1
  have q7 := hpair sqDual1 sqDual0; have q8 := hpair sqDual1 sqDual1
  simp only [inner_squareBitUnit_ray', inner_sqDual0_ray, inner_sqDual1_ray,
    Fin.sum_univ_four] at q0 q1 q2 q3 q4 q5 q6 q7 q8
  simp only [euclid3_inner', squareBitUnit_apply, sqDual0, sqDual1] at q0 q1 q2 q3 q4 q5 q6 q7 q8
  norm_num at q0 q1 q2 q3 q4 q5 q6 q7 q8
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_four]; linarith

private lemma exists_prVertexSupp_pos {s : Fin 4 × Fin 4 → ℝ} (hs0 : ∀ kl, 0 ≤ s kl)
    (hsum : ∑ kl, s kl • sqProdRayEffect kl = sqBipUnit) :
    ∃ i : Fin 12, ∀ r : Fin 4, 0 < s (prVertexSupp i r) := by
  obtain ⟨hsum1, hr02, hr13, hc02, hc13, hx00, hx01, hx10, hx11⟩ := prWeights_equations hsum
  have hpos02 : ((0 < s (0, 0) ∧ 0 < s (0, 2)) ∨ (0 < s (0, 1) ∧ 0 < s (0, 3))) →
      ((0 < s (2, 0) ∧ 0 < s (2, 2)) ∨ (0 < s (2, 1) ∧ 0 < s (2, 3))) →
      ∃ i : Fin 12, ∀ r : Fin 4, 0 < s (prVertexSupp i r) := by
    rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩)
    exacts [⟨0, fun r => by fin_cases r <;> assumption⟩, ⟨1,
      fun r => by fin_cases r <;> assumption⟩,
      ⟨2, fun r => by fin_cases r <;> assumption⟩, ⟨3, fun r => by fin_cases r <;> assumption⟩]
  have hpos13 : ((0 < s (1, 0) ∧ 0 < s (1, 2)) ∨ (0 < s (1, 1) ∧ 0 < s (1, 3))) →
      ((0 < s (3, 0) ∧ 0 < s (3, 2)) ∨ (0 < s (3, 1) ∧ 0 < s (3, 3))) →
      ∃ i : Fin 12, ∀ r : Fin 4, 0 < s (prVertexSupp i r) := by
    rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩)
    exacts [⟨4, fun r => by fin_cases r <;> assumption⟩, ⟨5,
      fun r => by fin_cases r <;> assumption⟩,
      ⟨6, fun r => by fin_cases r <;> assumption⟩, ⟨7, fun r => by fin_cases r <;> assumption⟩]
  have hrow02 : ∀ a a' b b' : Fin 4,
      (a = 0 ∧ a' = 2 ∨ a = 2 ∧ a' = 0) → (b = 1 ∧ b' = 3 ∨ b = 3 ∧ b' = 1) →
      (s (0, a) = 0 ∧ s (0, b) = 0 ∨ s (2, a) = 0 ∧ s (2, b) = 0) →
      ∃ i : Fin 12, ∀ r : Fin 4, 0 < s (prVertexSupp i r) := by
    intro a a' b b' ha hb hor
    have h6 : s (0, a) = 0 ∧ s (2, a) = 0 ∧ s (0, b) = 0 ∧ s (2, b) = 0 ∧
        s (0, a') = s (2, a') ∧ s (0, b') = s (2, b') := by
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [hs0 (0, 0), hs0 (0, 1), hs0 (0, 2), hs0 (0, 3),
          hs0 (2, 0), hs0 (2, 1), hs0 (2, 2), hs0 (2, 3)]
    obtain ⟨h0a, h2a, h0b, h2b, ha', hb'⟩ := h6
    have h10 := hs0 (1, 0); have h30 := hs0 (3, 0); have h12 := hs0 (1, 2); have h32 := hs0 (3, 2)
    have h11 := hs0 (1, 1); have h31 := hs0 (3, 1); have h13 := hs0 (1, 3); have h33 := hs0 (3, 3)
    by_cases hpa : 0 < s (0, a')
    · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨9, fun r => by fin_cases r <;> dsimp [prVertexSupp] <;> linarith⟩
      · exact ⟨8, fun r => by fin_cases r <;> dsimp [prVertexSupp] <;> linarith⟩
    · have hsa' : s (0, a') = 0 := le_antisymm (not_lt.mp hpa) (hs0 (0, a'))
      by_cases hpb : 0 < s (0, b')
      · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨11, fun r => by fin_cases r <;> dsimp [prVertexSupp] <;> linarith⟩
        · exact ⟨10, fun r => by fin_cases r <;> dsimp [prVertexSupp] <;> linarith⟩
      · have hsb' : s (0, b') = 0 := le_antisymm (not_lt.mp hpb) (hs0 (0, b'))
        have hz0 : s (0, 0) = 0 ∧ s (0, 1) = 0 ∧ s (0, 2) = 0 ∧ s (0, 3) = 0 ∧
            s (2, 0) = 0 ∧ s (2, 1) = 0 ∧ s (2, 2) = 0 ∧ s (2, 3) = 0 := by
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        rw [Fintype.sum_prod_type] at hsum1; simp only [Fin.sum_univ_four] at hsum1
        exact hpos13 (if h : 0 < s (1, 0) then Or.inl ⟨h, by linarith⟩ else
          Or.inr ⟨by linarith, by linarith⟩) (if h : 0 < s (3, 0) then Or.inl ⟨h, by linarith⟩
            else Or.inr ⟨by linarith, by linarith⟩)
  have hzero_pair : ∀ k : Fin 4, ¬ ((0 < s (k, 0) ∧ 0 < s (k, 2)) ∨
      (0 < s (k, 1) ∧ 0 < s (k, 3))) →
      (s (k, 0) = 0 ∨ s (k, 2) = 0) ∧ (s (k, 1) = 0 ∨ s (k, 3) = 0) := fun k hk => by
    push Not at hk
    exact ⟨if h : s (k, 0) = 0 then Or.inl h else Or.inr (le_antisymm
      (hk.1 (lt_of_le_of_ne (hs0 _) (Ne.symm h))) (hs0 _)),
      if h : s (k, 1) = 0 then Or.inl h else Or.inr (le_antisymm
        (hk.2 (lt_of_le_of_ne (hs0 _) (Ne.symm h))) (hs0 _))⟩
  by_cases h0 : (0 < s (0, 0) ∧ 0 < s (0, 2)) ∨ (0 < s (0, 1) ∧ 0 < s (0, 3))
  · by_cases h2 : (0 < s (2, 0) ∧ 0 < s (2, 2)) ∨ (0 < s (2, 1) ∧ 0 < s (2, 3))
    · exact hpos02 h0 h2
    · obtain ⟨h2a, h2b⟩ := hzero_pair 2 h2
      rcases h2a with h20 | h22 <;> rcases h2b with h21 | h23 <;>
        [exact hrow02 0 2 1 3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h20, h21⟩);
         exact hrow02 0 2 3 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨h20, h23⟩);
         exact hrow02 2 0 1 3 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h22, h21⟩);
         exact hrow02 2 0 3 1 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨h22, h23⟩)]
  · obtain ⟨h0a, h0b⟩ := hzero_pair 0 h0
    rcases h0a with h00 | h02 <;> rcases h0b with h01 | h03 <;>
      [exact hrow02 0 2 1 3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨h00, h01⟩);
       exact hrow02 0 2 3 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨h00, h03⟩);
       exact hrow02 2 0 1 3 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨h02, h01⟩);
       exact hrow02 2 0 3 1 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨h02, h03⟩)]

private lemma prWeights_mem_convexHull :
    ∀ n : ℕ, ∀ s : Fin 4 × Fin 4 → ℝ,
      (Finset.univ.filter fun kl => s kl ≠ 0).card ≤ n → (∀ kl, 0 ≤ s kl) →
      (∑ kl, s kl • sqProdRayEffect kl = sqBipUnit) →
      ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ s = ∑ i, w i • prVertexVec i := by
  classical
  intro n; induction n with
  | zero =>
    intro s hcard _ hsum
    have hz : ∀ kl, s kl = 0 := fun kl => by
      by_contra hne
      have : 0 < (Finset.univ.filter fun kl => s kl ≠ 0).card :=
        Finset.card_pos.mpr ⟨kl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    have h1 := (prWeights_equations hsum).1; simp [hz] at h1
  | succ n ih =>
    intro s hcard hs0 hsum
    obtain ⟨i, hi_pos⟩ := exists_prVertexSupp_pos hs0 hsum
    let img := Finset.univ.image fun r : Fin 4 => s (prVertexSupp i r)
    have himg_ne : img.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    let m : ℝ := img.min' himg_ne
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
    have hm_le : ∀ r : Fin 4, m ≤ s (prVertexSupp i r) := fun r =>
      Finset.min'_le img _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    let c : ℝ := 4 * m
    have hc_pos : 0 < c := mul_pos (by norm_num) (by dsimp [m]; rw [← hr₀]; exact hi_pos r₀)
    have hsum_img : ∑ r : Fin 4, s (prVertexSupp i r) ≤ 1 := by
      rw [← Finset.sum_image fun _ _ _ _ h => prVertexSupp_inj i h]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => hs0 _).trans_eq (prWeights_equations hsum).1
    have hc_le : c ≤ 1 := by
      linarith [Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hm_le r,
        show c = ∑ _ : Fin 4, m by simp [c]]
    by_cases hc1 : c = 1
    · have hm14 : m = 1 / 4 := by linarith
      have hr_eq : ∀ r : Fin 4, s (prVertexSupp i r) = 1 / 4 := fun r => by
        by_contra hne
        have hlt := Finset.sum_lt_sum (fun r' _ => hm14 ▸ hm_le r')
          ⟨r, Finset.mem_univ r, lt_of_le_of_ne (hm14 ▸ hm_le r) (Ne.symm hne)⟩
        norm_num at hlt; linarith
      have hsum_out : ∑ kl ∈ Finset.univ \ Finset.univ.image (prVertexSupp i), s kl = 0 := by
        have hadd :=
          Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image (prVertexSupp i))) (f := s)
        have hin : ∑ kl ∈ Finset.univ.image (prVertexSupp i), s kl = 1 := by
          rw [Finset.sum_image fun _ _ _ _ h => prVertexSupp_inj i h]; simp [hr_eq]
        linarith [(prWeights_equations hsum).1]
      have hout_zero : ∀ kl, (∀ r, prVertexSupp i r ≠ kl) → s kl = 0 := fun kl hno =>
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hs0 _).mp hsum_out kl
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hno⟩)
      refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp; split_ifs <;> norm_num,
        by simp, funext fun kl => ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, prVertexVec]
      split_ifs with hex
      · obtain ⟨r, rfl⟩ := hex; exact hr_eq r
      · push Not at hex; exact hout_zero kl hex
    · have h1mc_pos : 0 < 1 - c := sub_pos.mpr (lt_of_le_of_ne hc_le hc1)
      let s' : Fin 4 × Fin 4 → ℝ := fun kl => (1 - c)⁻¹ * (s kl - c * prVertexVec i kl)
      have hs'0 : ∀ kl, 0 ≤ s' kl := fun kl => by
        dsimp [s', prVertexVec]; refine mul_nonneg (inv_nonneg.mpr h1mc_pos.le) ?_
        split_ifs with hex
        · obtain ⟨r, rfl⟩ := hex; linarith [hm_le r, show c * (1 / 4) = m by dsimp [c]; ring]
        · simpa using hs0 kl
      have hs'_sum : ∑ kl, s' kl • sqProdRayEffect kl = sqBipUnit := by
        simp_rw [show ∀ kl, s' kl • sqProdRayEffect kl = (1 - c)⁻¹ •
          (s kl • sqProdRayEffect kl - (c * prVertexVec i kl) • sqProdRayEffect kl) from
          fun kl => by dsimp [s']; rw [mul_smul, sub_smul, smul_sub, smul_smul],
          ← Finset.smul_sum, Finset.sum_sub_distrib, hsum,
          show ∑ kl, (c * prVertexVec i kl) • sqProdRayEffect kl = c • sqBipUnit by
            simp_rw [← smul_smul, ← Finset.smul_sum, prVertexVec_effect_sum]]
        calc (1 - c)⁻¹ • (sqBipUnit - c • sqBipUnit) = ((1 - c)⁻¹ * (1 - c)) • sqBipUnit := by
              module
          _ = sqBipUnit := by rw [inv_mul_cancel₀ h1mc_pos.ne', one_smul]
      have hsub_supp : Finset.univ.filter (fun kl => s' kl ≠ 0) ⊂
          Finset.univ.filter (fun kl => s kl ≠ 0) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨prVertexSupp i r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hi_pos r₀).ne'⟩, ?_⟩
          rw [Finset.mem_filter, not_and, not_not]; intro _
          dsimp [s']; rw [show prVertexVec i (prVertexSupp i r₀) = 1 / 4 from
            ite_eq_left_iff.mpr fun h => absurd ⟨r₀, rfl⟩ h, hr₀,
            show m - c * (1 / 4) = 0 by dsimp [c]; ring, mul_zero]
        · intro kl hkl; rw [Finset.mem_filter] at hkl ⊢; refine ⟨Finset.mem_univ _,
          fun hskl => hkl.2 ?_⟩
          have hno : ¬ ∃ r, prVertexSupp i r = kl := by rintro ⟨r, rfl⟩; exact (hi_pos r).ne' hskl
          dsimp [s']; rw [hskl, show prVertexVec i kl = 0 from
            ite_eq_right_iff.mpr fun h => absurd h hno]; simp
      obtain ⟨w', hw'0, hw'1, hw'eq⟩ := ih s'
        (Nat.le_of_lt_succ ((Finset.card_lt_card hsub_supp).trans_le hcard)) hs'0 hs'_sum
      refine ⟨fun j => (1 - c) * w' j + if j = i then c else 0,
        fun j => by have := hw'0 j; dsimp; split_ifs <;> positivity,
        by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw'1, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]; ring, funext fun kl => ?_⟩
      rw [show s kl = (1 - c) * s' kl + c * prVertexVec i kl by
        dsimp [s']; field_simp [h1mc_pos.ne']; ring,
        show s' kl = ∑ j, w' j * prVertexVec j kl by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw'eq kl]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring

/-- Every bipartite **PR model** prepare-and-measure table is simulated by a $4$-level classical
channel, so $\kappa(\mathrm{PR}) = 4$. -/
theorem prModelTheory_hasSignalingDim_four : HasSignalingDim prModelTheory 4 := by
  classical
  rw [hasSignalingDim_iff]
  refine ⟨fun m n => ?_, fun _ hk => operationalDim_le_of_subset_classical
    prModelTheory_hasOperationalDim_four (hk 4 4)⟩
  rw [prepareMeasureCorrelations_def, classicalChannelCorrelations_def,
    prepareMeasureCorrelations_def]
  refine convexHull_min (fun P hP => ?_) (convex_convexHull _ _)
  rw [mem_rawPrepareMeasureSet_iff] at hP; rcases hP with ⟨ω, e, hω, he, hP⟩
  have he_iff := (prModelTheory.isMeasurement_iff e).mp he
  choose α hα0 hαeq using fun b : Fin n => ((prModelTheory.isEffect_iff (e b)).mp (he_iff.1 b)).1
  let s : Fin 4 × Fin 4 → ℝ := fun kl => ∑ b : Fin n, α b kl
  have hs0 : ∀ kl, 0 ≤ s kl := fun kl => Finset.sum_nonneg fun b _ => hα0 b kl
  have hsum_e : ∑ kl : Fin 4 × Fin 4, s kl • sqProdRayEffect kl = sqBipUnit := by
    rw [show ∑ kl : Fin 4 × Fin 4, s kl • sqProdRayEffect kl =
        ∑ b : Fin n, ∑ kl : Fin 4 × Fin 4, α b kl • sqProdRayEffect kl by
      simp_rw [s, Finset.sum_smul]; exact Finset.sum_comm]
    exact (Finset.sum_congr rfl fun b _ => (hαeq b).symm).trans he_iff.2
  obtain ⟨w, hw0, hw1, hweq⟩ := prWeights_mem_convexHull 16 s
    ((Finset.card_filter_le _ _).trans (by decide)) hs0 hsum_e
  let S4 := StateEffectSpace.classicalSimplexStateEffectSpace 4
  let t := Finset.univ.filter fun i : Fin 12 => 0 < w i
  have hwt_sum : ∑ i ∈ t, w i = 1 := by
    rw [← hw1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 12 => 0 < w i),
      Finset.sum_eq_zero fun i hi =>
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hw0 i), add_zero]
  let ω₁ : Fin 12 → Fin m → EuclideanSpace ℝ (Fin 4) := fun i x =>
    WithLp.toLp 2 fun r : Fin 4 => (1 / 4 : ℝ) * ⟪sqProdRayEffect (prVertexSupp i r), ω x⟫_ℝ
  let e₁ : Fin 12 → Fin n → EuclideanSpace ℝ (Fin 4) := fun i b =>
    WithLp.toLp 2 fun r : Fin 4 => α b (prVertexSupp i r) / s (prVertexSupp i r)
  let Q : Fin 12 → Matrix (Fin m) (Fin n) ℝ := fun i => Matrix.of fun x b => ⟪e₁ i b, ω₁ i x⟫_ℝ
  have hsq_eff : ∀ kl : Fin 4 × Fin 4, sqProdRayEffect kl ∈ prModelTheory.effectCone := fun kl =>
    ⟨Pi.single kl 1, fun kl' => by simp [Pi.single_apply]; split_ifs <;> norm_num,
      by simp [Pi.single_apply]⟩
  have hω₁ : ∀ i x, S4.IsNormalizedState (ω₁ i x) := fun i x => by
    rw [S4.isNormalizedState_iff]
    refine ⟨StateEffectSpace.mem_classicalSimplex_stateCone_iff.mpr fun r =>
      mul_nonneg (by norm_num) (prModelTheory.inner_nonneg
        ((prModelTheory.isNormalizedState_iff _).mp (hω x)).1 (hsq_eff _)), ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [S4, StateEffectSpace.classicalSimplex_unit_apply, star_trivial, dotProduct, ω₁]
    rw [show ∑ r : Fin 4, (1 / 4 : ℝ) * ⟪sqProdRayEffect (prVertexSupp i r), ω x⟫_ℝ * 1 =
        ⟪∑ r : Fin 4, (1 / 4 : ℝ) • sqProdRayEffect (prVertexSupp i r), ω x⟫_ℝ by
      simp_rw [mul_one, ← real_inner_smul_left]; rw [← sum_inner], prVertexSupp_sum i]
    exact ((prModelTheory.isNormalizedState_iff _).mp (hω x)).2
  have hs_pos_of_mem : ∀ i ∈ t, ∀ r : Fin 4, 0 < s (prVertexSupp i r) := fun i hi r => by
    have hse : s (prVertexSupp i r) = ∑ j : Fin 12, w j * prVertexVec j (prVertexSupp i r) := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hweq (prVertexSupp i r)
    have hle : w i * (1 / 4) ≤ ∑ j : Fin 12, w j * prVertexVec j (prVertexSupp i r) :=
      (ite_eq_left_iff.mpr fun h => absurd ⟨r, rfl⟩ h :
        prVertexVec i (prVertexSupp i r) = 1 / 4) ▸ Finset.single_le_sum (fun j _ =>
          mul_nonneg (hw0 j) (prVertexVec_nonneg j _)) (Finset.mem_univ i)
    rw [hse]; linarith [mul_pos (Finset.mem_filter.mp hi).2 (by norm_num : (0 : ℝ) < 1 / 4)]
  have hQ_mem : ∀ i ∈ t, Q i ∈ rawPrepareMeasureSet S4 m n := fun i hi => by
    refine mem_rawPrepareMeasureSet_iff.mpr ⟨ω₁ i, e₁ i, hω₁ i,
      S4.isMeasurement_of_mem_effectCone_sum_eq (fun b =>
        StateEffectSpace.mem_classicalSimplex_effectCone_iff.mpr fun r => div_nonneg (hα0 b _)
          (hs0 _)) ?_, fun _ _ => rfl⟩
    ext r; rw [StateEffectSpace.classicalSimplex_unit_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [e₁, ← Finset.sum_div]; exact div_self (hs_pos_of_mem i hi r).ne'
  have hcm : t.centerMass w Q = P := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum]; ext x b; change (∑ i ∈ t, w i • Q i) x b = P x b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Q, Matrix.of_apply]
    have hi_eq : ∀ i : Fin 12, w i * ⟪e₁ i b, ω₁ i x⟫_ℝ = ∑ kl : Fin 4 × Fin 4,
        (w i * prVertexVec i kl) * ((α b kl / s kl) * ⟪sqProdRayEffect kl, ω x⟫_ℝ) := fun i => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct, e₁, ω₁]
      have hsum_v := (prVertexVec_sum_eq i fun kl =>
        (α b kl / s kl) * ⟪sqProdRayEffect kl, ω x⟫_ℝ).symm
      simp only [smul_eq_mul] at hsum_v
      rw [show ∑ r : Fin 4, ((1 / 4 : ℝ) * ⟪sqProdRayEffect (prVertexSupp i r), ω x⟫_ℝ) *
            (α b (prVertexSupp i r) / s (prVertexSupp i r)) =
          ∑ kl : Fin 4 × Fin 4, prVertexVec i kl * ((α b kl / s kl) * ⟪sqProdRayEffect kl, ω x⟫_ℝ)
          from by rw [← hsum_v]; exact Finset.sum_congr rfl fun r _ => by ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun kl _ => by ring
    rw [Finset.sum_congr rfl fun i _ => hi_eq i, Finset.sum_comm]
    have hsum_kl : ∀ kl : Fin 4 × Fin 4,
        (∑ i ∈ t, (w i * prVertexVec i kl) * ((α b kl / s kl) * ⟪sqProdRayEffect kl, ω x⟫_ℝ)) =
          α b kl * ⟪sqProdRayEffect kl, ω x⟫_ℝ := fun kl => by
      rw [← Finset.sum_mul, show ∑ i ∈ t, w i * prVertexVec i kl = s kl from by
        calc ∑ i ∈ t, w i * prVertexVec i kl = ∑ i : Fin 12, w i * prVertexVec i kl :=
              Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
                simp [le_antisymm (not_lt.mp fun h =>
                  hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hw0 i)]
          _ = s kl := by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
                (congrFun hweq kl).symm]
      by_cases hs_z : s kl = 0
      · simp [hs_z, le_antisymm (hs_z ▸ Finset.single_le_sum (fun b' _ => hα0 b' kl)
          (Finset.mem_univ b)) (hα0 b kl)]
      · field_simp [hs_z]
    rw [Finset.sum_congr rfl fun kl _ => hsum_kl kl, hP x b, hαeq b, sum_inner]
    exact Finset.sum_congr rfl fun kl _ => by rw [real_inner_smul_left]
  exact hcm ▸ Finset.centerMass_mem_convexHull t (fun i _ => hw0 i) (by linarith) hQ_mem

/-- The bipartite **PR model** satisfies the No-Hypersignaling Principle:
$\kappa(\mathrm{PR}) = 4 \le 2 \cdot 2 = \kappa(\mathrm{SqBit})^2$. -/
theorem prModelTheory_isNoHypersignaling :
    IsNoHypersignaling (fun _ : Fin 2 => squareBitTheory) prModelTheory := by
  rw [isNoHypersignaling_def]; intro d hd
  have hd_eq : ∀ i : Fin 2, d i = 2 := fun i =>
    (hd i).signalingDim_eq.symm.trans squareBitTheory_hasSignalingDim_two.signalingDim_eq
  refine ⟨4, prModelTheory_hasSignalingDim_four, ?_⟩; simp [hd_eq]

/-! ### 2. HS model violates No-Hypersignaling ($\kappa(\mathrm{HS}) > 4$) -/

private lemma classicalChannelCorrelations_four_linear_bound {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (B : ℝ)
    (hbound : ∀ g : Fin 4 → Fin n,
      (∑ x : Fin m, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 => W x (g j))) ≤ B)
    {Q : Matrix (Fin m) (Fin n) ℝ} (hQ : Q ∈ classicalChannelCorrelations 4 m n) :
    (∑ x : Fin m, ∑ b : Fin n, W x b * Q x b) ≤ B := by
  let S4 := StateEffectSpace.classicalSimplexStateEffectSpace 4
  have hconv : Convex ℝ {R : Matrix (Fin m) (Fin n) ℝ | (∑ x, ∑ b, W x b * R x b) ≤ B} := by
    intro R₁ (hR₁ : (∑ x, ∑ b, W x b * R₁ x b) ≤ B)
      R₂ (hR₂ : (∑ x, ∑ b, W x b * R₂ x b) ≤ B) a b ha hb hab
    change (∑ x, ∑ b', W x b' * (a • R₁ + b • R₂) x b') ≤ B
    rw [show (∑ x, ∑ b', W x b' * (a • R₁ + b • R₂) x b') =
        a * (∑ x, ∑ b', W x b' * R₁ x b') + b * (∑ x, ∑ b', W x b' * R₂ x b') by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b' _ => by ring]
    linarith [add_le_add (mul_le_mul_of_nonneg_left hR₁ ha) (mul_le_mul_of_nonneg_left hR₂ hb),
      show a * B + b * B = B by rw [← add_mul, hab, one_mul]]
  rw [classicalChannelCorrelations_def, prepareMeasureCorrelations_def] at hQ
  refine convexHull_min (fun R hR => ?_) hconv hQ
  rw [mem_rawPrepareMeasureSet_iff] at hR; rcases hR with ⟨ω, e, hω, he, hR⟩
  change (∑ x : Fin m, ∑ b : Fin n, W x b * R x b) ≤ B
  have he_iff := (S4.isMeasurement_iff e).mp he
  have he0 : ∀ b j, 0 ≤ e b j := fun b j => StateEffectSpace.mem_classicalSimplex_effectCone_iff.mp
    ((S4.isEffect_iff (e b)).mp (he_iff.1 b)).1 j
  have he_sum : ∀ j : Fin 4, (∑ b : Fin n, e b j) = 1 := fun j => by
    simpa [S4, StateEffectSpace.classicalSimplex_unit_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v j) he_iff.2
  have hω0 : ∀ x j, 0 ≤ ω x j := fun x j => StateEffectSpace.mem_classicalSimplex_stateCone_iff.mp
    ((S4.isNormalizedState_iff (ω x)).mp (hω x)).1 j
  have hω_sum : ∀ x : Fin m, (∑ j : Fin 4, ω x j) = 1 := fun x => by
    have h1 := ((S4.isNormalizedState_iff (ω x)).mp (hω x)).2
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [S4, dotProduct, StateEffectSpace.classicalSimplex_unit_apply] using h1
  have he_decomp : ∀ b : Fin n, ∀ j₀ : Fin 4,
      e b j₀ = ∑ g : Fin 4 → Fin n, if g j₀ = b then ∏ j : Fin 4, e (g j) j else 0 := by
    intro b j₀
    let f : Fin 4 → Fin n → ℝ :=
      fun j b' => if j = j₀ then (if b' = b then e b' j else 0) else e b' j
    have hL : ∏ j : Fin 4, ∑ b' : Fin n, f j b' = e b j₀ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ b' : Fin n, f j b') (Finset.mem_univ j₀),
        show ∑ b' : Fin n, f j₀ b' = e b j₀ by simp [f], Finset.prod_eq_one fun j hj => by
          simp [f, (Finset.mem_erase.mp hj).1, he_sum j], mul_one]
    have hR' : ∏ j : Fin 4, ∑ b' : Fin n, f j b' =
        ∑ g : Fin 4 → Fin n, if g j₀ = b then ∏ j : Fin 4, e (g j) j else 0 := by
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g j₀ = b
      · rw [ite_eq_left_iff.mpr fun h => absurd hg h]; refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [f]; split_ifs with hj hgb <;> first | rfl | exact False.elim (hgb (hj ▸ hg))
      · rw [ite_eq_right_iff.mpr fun h => absurd h hg]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_; simp [f, hg]
    exact hL.symm.trans hR'
  have hprob_sum : ∑ g : Fin 4 → Fin n, ∏ j : Fin 4, e (g j) j = 1 := by
    rw [← Fintype.prod_sum (fun (j : Fin 4) (b : Fin n) => e b j)]; simp [he_sum]
  have hrew : (∑ x : Fin m, ∑ b : Fin n, W x b * R x b) = ∑ g : Fin 4 → Fin n,
      (∏ j : Fin 4, e (g j) j) * (∑ x : Fin m, ∑ j₀ : Fin 4, ω x j₀ * W x (g j₀)) := by
    have hR_eval : ∀ x b, R x b = ∑ j₀ : Fin 4, e b j₀ * ω x j₀ := fun x b => by
      rw [hR x b, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    have hsum_b : ∀ x : Fin m, ∀ j₀ : Fin 4, (∑ b : Fin n, ∑ g : Fin 4 → Fin n,
          if g j₀ = b then (∏ j, e (g j) j) * (ω x j₀ * W x b) else 0) =
        ∑ g : Fin 4 → Fin n, (∏ j, e (g j) j) * (ω x j₀ * W x (g j₀)) := fun x j₀ => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => ?_; simp [Finset.sum_ite_eq]
    calc (∑ x : Fin m, ∑ b : Fin n, W x b * R x b)
        = ∑ x : Fin m, ∑ j₀ : Fin 4, ∑ g : Fin 4 → Fin n,
            (∏ j, e (g j) j) * (ω x j₀ * W x (g j₀)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show ∑ b : Fin n, W x b * R x b = ∑ j₀ : Fin 4, ∑ b : Fin n, W x b * e b j₀ * ω x j₀
            by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
               rw [hR_eval x b, Finset.mul_sum]; exact Finset.sum_congr rfl fun j₀ _ => by ring]
          refine Finset.sum_congr rfl fun j₀ _ => ?_
          rw [← hsum_b x j₀]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [he_decomp b j₀, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
      _ = ∑ g : Fin 4 → Fin n, (∏ j, e (g j) j) *
            ∑ x : Fin m, ∑ j₀ : Fin 4, ω x j₀ * W x (g j₀) := by
          rw [Finset.sum_congr rfl fun x _ => (Finset.sum_comm.trans
            (Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm)), Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  refine (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun x _ => ?_).trans (hbound g))
    (Finset.prod_nonneg fun j _ => he0 (g j) j)).trans_eq
    (by rw [← Finset.sum_mul, hprob_sum, one_mul])
  have hle_j₀ : ∀ j₀ : Fin 4, W x (g j₀) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j => W x (g j)) :=
    fun j₀ => Finset.le_sup' (fun j => W x (g j)) (Finset.mem_univ j₀)
  exact (Finset.sum_le_sum fun j₀ _ => mul_le_mul_of_nonneg_left (hle_j₀ j₀) (hω0 x j₀)).trans_eq
    (by rw [← Finset.sum_mul, hω_sum x, one_mul])

private def hsWitnessPayoffNat : Fin 6 → Fin 7 → ℕ
  | 0 => ![2, 2, 0, 0, 0, 0, 0] | 1 => ![2, 0, 0, 0, 0, 0, 2]
  | 2 => ![0, 2, 0, 0, 0, 0, 2] | 3 => ![0, 0, 2, 1, 0, 0, 0]
  | 4 => ![0, 0, 0, 1, 2, 0, 0] | 5 => ![0, 0, 0, 1, 0, 2, 0]

private def hsWitnessPayoff (x : Fin 6) (b : Fin 7) : ℝ := (hsWitnessPayoffNat x b : ℝ)

private lemma hsWitnessPayoffNat_row_le (S : Finset (Fin 7)) (x : Fin 6) {y : Fin 7} (hy : y ∈ S) :
    hsWitnessPayoffNat x y ≤ match x with
      | 0 => if (0 : Fin 7) ∈ S ∨ (1 : Fin 7) ∈ S then 2 else 0
      | 1 => if (0 : Fin 7) ∈ S ∨ (6 : Fin 7) ∈ S then 2 else 0
      | 2 => if (1 : Fin 7) ∈ S ∨ (6 : Fin 7) ∈ S then 2 else 0
      | 3 => if (2 : Fin 7) ∈ S then 2 else if (3 : Fin 7) ∈ S then 1 else 0
      | 4 => if (4 : Fin 7) ∈ S then 2 else if (3 : Fin 7) ∈ S then 1 else 0
      | 5 => if (5 : Fin 7) ∈ S then 2 else if (3 : Fin 7) ∈ S then 1 else 0 := by
  fin_cases y <;> fin_cases x <;> simp_all [hsWitnessPayoffNat] <;> split_ifs <;> omega

private lemma card_inter_triple (S : Finset (Fin 7)) (x y z : Fin 7) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : (S ∩ {x, y, z}).card =
      (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) + (if z ∈ S then 1 else 0) := by
  classical
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
    Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton, ← add_assoc]

private lemma card_inter_abc_le (S A B C : Finset (Fin 7)) (hS : S.card ≤ 4)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (S ∩ A).card + (S ∩ B).card + (S ∩ C).card ≤ 4 := by
  have hsub : ∀ {X}, S ∩ X ⊆ X := fun {X} => Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint (hAB.mono hsub hsub), ← Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨hAC.mono hsub hsub, hBC.mono hsub hsub⟩)]
  exact (Finset.card_le_card fun z hz => by
    simp only [Finset.mem_union, Finset.mem_inter] at hz; tauto).trans hS

private lemma hsWitnessPayoff_row012_le (a0 a1 a6 : Prop) [Decidable a0] [Decidable a1]
    [Decidable a6] :
    (if a0 ∨ a1 then 2 else 0) + (if a0 ∨ a6 then 2 else 0) + (if a1 ∨ a6 then 2 else 0) ≤
      if (if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a6 then 1 else 0) = 0 then 0
      else if (if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a6 then 1 else 0) = 1 then 4
      else 6 := by by_cases h0 : a0 <;> by_cases h1 : a1 <;> by_cases h6 : a6 <;> simp_all

private lemma hsWitnessPayoff_row345_le (b2 b4 b5 b3 : Prop) [Decidable b2] [Decidable b4]
    [Decidable b5] [Decidable b3] :
    (if b2 then 2 else if b3 then 1 else 0) + (if b4 then 2 else if b3 then 1 else 0) +
        (if b5 then 2 else if b3 then 1 else 0) =
      2 * ((if b2 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) +
        if b3 then 3 - ((if b2 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0))
        else 0 := by
  by_cases h2 : b2 <;> by_cases h4 : b4 <;> by_cases h5 : b5 <;> by_cases h3 : b3 <;> simp_all

private lemma hsWitnessPayoff_c4_bound (g : Fin 4 → Fin 7) :
    (∑ x : Fin 6, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 => hsWitnessPayoff x (g j)))
      ≤ 10 := by
  classical
  let S : Finset (Fin 7) := Finset.univ.image g
  have hle_sup_nat : ∀ x : Fin 6,
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 => hsWitnessPayoff x (g j)) =
        ((Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin 4 => hsWitnessPayoffNat x (g j)) : ℕ) : ℝ) := fun x => by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 4 => hsWitnessPayoffNat x (g j))
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ => Nat.cast_le.mpr
      (Finset.le_sup' (fun j => hsWitnessPayoffNat x (g j)) (Finset.mem_univ j))) ?_
    rw [hj₀]; exact Finset.le_sup' (fun j => hsWitnessPayoff x (g j)) (Finset.mem_univ j₀)
  simp_rw [hle_sup_nat, ← Nat.cast_sum]; norm_cast
  refine (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Finset.sup'_le Finset.univ_nonempty _
    fun j _ => hsWitnessPayoffNat_row_le S x
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))).trans ?_
  simp only [Fin.sum_univ_six]
  have hcardA := card_inter_triple S 0 1 6 (by decide) (by decide) (by decide)
  have hcardB := card_inter_triple S 2 4 5 (by decide) (by decide) (by decide)
  set a := (S ∩ {0, 1, 6}).card; set b := (S ∩ {2, 4, 5}).card; set c := (S ∩ {3}).card
  have hcardC : c = if (3 : Fin 7) ∈ S then 1 else 0 := by
    by_cases h3 : (3 : Fin 7) ∈ S <;> simp [c, h3]
  have hsum_le : a + b + c ≤ 4 := card_inter_abc_le S {0, 1, 6} {2, 4, 5} {3}
    ((Finset.card_image_le).trans (by decide)) (by decide) (by decide) (by decide)
  have hb_le : b ≤ 3 := by rw [hcardB]; split_ifs <;> omega
  have hc_le : c ≤ 1 := by rw [hcardC]; split_ifs <;> omega
  have hr012 := hsWitnessPayoff_row012_le ((0 : Fin 7) ∈ S) ((1 : Fin 7) ∈ S) ((6 : Fin 7) ∈ S)
  have hr345 := hsWitnessPayoff_row345_le ((2 : Fin 7) ∈ S) ((4 : Fin 7) ∈ S) ((5 : Fin 7) ∈ S)
    ((3 : Fin 7) ∈ S)
  change a = _ at hcardA; change b = _ at hcardB; rw [← hcardA] at hr012; rw [← hcardB] at hr345
  rw [show (if (3 : Fin 7) ∈ S then 3 - b else 0) = if c = 1 then 3 - b else 0 from by
    by_cases h3 : (3 : Fin 7) ∈ S <;> simp [c, hcardC, h3]] at hr345
  have harith : (if a = 0 then 0 else if a = 1 then 4 else 6) +
      (2 * b + if c = 1 then 3 - b else 0) ≤ 10 := by split_ifs <;> omega
  omega

private def hsWitnessStateIdx : Fin 6 → Fin 4 × Fin 4 :=
    ![(1, 0), (1, 3), (2, 0), (2, 2), (3, 2), (3, 3)]

private def hsWitnessMeas : Fin 7 → EuclideanSpace ℝ (Fin 3 × Fin 3)
  | 0 => (1 / 8 : ℝ) • sqProdRayEffect (0, 3) | 1 => (1 / 8 : ℝ) • sqProdRayEffect (1, 0)
  | 2 => (1 / 8 : ℝ) • sqProdRayEffect (1, 1) | 3 => (1 / 8 : ℝ) • sqProdRayEffect (2, 2)
  | 4 => (1 / 8 : ℝ) • sqProdRayEffect (3, 1) | 5 => (1 / 8 : ℝ) • sqProdRayEffect (3, 3)
  | 6 => (1 / 4 : ℝ) • sqHSRayEffect (false, true, false)

private lemma sqHSRayEffect_ftf_apply (c₁ c₂ : Fin 3) :
    sqHSRayEffect (false, true, false) (c₁, c₂) =
      ![![(-1 : ℝ), 1, 0], ![-1, -1, 0], ![0, 0, 1]] c₁ c₂ := by
  rw [show sqHSRayEffect (false, true, false) (c₁, c₂) = sqBipUnit (c₁, c₂) +
      (((-1 : ℝ) * (![(1 : ℝ), 0, 0] c₁ * ![(1 : ℝ), 0, 0] c₂) +
        (1 : ℝ) * (![(1 : ℝ), 0, 0] c₁ * ![(0 : ℝ), 1, 0] c₂)) +
       ((-1 : ℝ) * (![(0 : ℝ), 1, 0] c₁ * ![(1 : ℝ), 0, 0] c₂) +
        (-1 : ℝ) * (![(0 : ℝ), 1, 0] c₁ * ![(0 : ℝ), 1, 0] c₂))) from by
    rw [show sqHSRayEffect (false, true, false) = sqBipUnit + ∑ x : Fin 2, ∑ y : Fin 2, _ from rfl,
      PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]; rfl]
  fin_cases c₁ <;> fin_cases c₂ <;> norm_num [sqBipUnit_def', sqTensor_apply, squareBitUnit_apply]

private lemma hsWitnessMeas_isMeasurement : hsModelTheory.IsMeasurement hsWitnessMeas := by
  classical
  have hmem : ∀ r : (Fin 4 × Fin 4) ⊕ OddParityIdx, sq24RayEffect r ∈ hsModelTheory.effectCone :=
    fun r => ⟨Pi.single r 1, fun r' => by simp [Pi.single_apply]; split_ifs <;> norm_num,
      by simp [Pi.single_apply]⟩
  refine hsModelTheory.isMeasurement_of_mem_effectCone_sum_eq (fun b => ?_) ?_
  · fin_cases b <;> refine hsModelTheory.smul_mem_effectCone (by norm_num) ?_
    exacts [hmem (Sum.inl (0, 3)), hmem (Sum.inl (1, 0)), hmem (Sum.inl (1, 1)),
      hmem (Sum.inl (2, 2)), hmem (Sum.inl (3, 1)), hmem (Sum.inl (3, 3)),
      hmem (Sum.inr (false, true, false))]
  · change (∑ b : Fin 7, hsWitnessMeas b) = sqBipUnit
    ext ⟨c₁, c₂⟩; rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases c₁ <;> fin_cases c₂ <;> norm_num [Fin.sum_univ_seven, hsWitnessMeas,
      sqProdRayEffect_def', sqHSRayEffect_ftf_apply, sqBipUnit_def', sqTensor_apply,
      squareBitRayEffect_apply, squareBitUnit_apply]

/-- The bipartite **HS model** cannot be simulated by a $4$-level classical channel: there exist
`m, n` (`m = 6, n = 7`) such that $\mathbb{P}_{\mathrm{HS}}^{m \to n} \nsubseteq
\mathbb{P}_{C_4}^{m \to n}$. -/
theorem hsModelTheory_not_subset_classical_four :
    ∃ m n, ¬ (prepareMeasureCorrelations hsModelTheory m n ⊆
      classicalChannelCorrelations 4 m n) := by
  classical
  refine ⟨6, 7, fun hsub => ?_⟩
  let ω : Fin 6 → EuclideanSpace ℝ (Fin 3 × Fin 3) := fun x => sqProdState (hsWitnessStateIdx x)
  let P : Matrix (Fin 6) (Fin 7) ℝ := fun x b => ⟪hsWitnessMeas b, ω x⟫_ℝ
  have hP_mem : P ∈ prepareMeasureCorrelations hsModelTheory 6 7 := by
    rw [prepareMeasureCorrelations_def]
    refine subset_convexHull ℝ _ (mem_rawPrepareMeasureSet_iff.mpr ⟨ω, hsWitnessMeas, fun x =>
      (hsModelTheory.isNormalizedState_iff _).mpr ⟨⟨Pi.single (hsWitnessStateIdx x) 1, fun ij => by
        simp [Pi.single_apply]; split_ifs <;> norm_num, by simp [ω, Pi.single_apply]⟩, by
        change ⟪sqBipUnit, sqProdState (hsWitnessStateIdx x)⟫_ℝ = 1
        rw [sqBipUnit_def', sqProdState_def', inner_sqTensor, euclid3_inner', euclid3_inner']
        fin_cases x <;> norm_num [hsWitnessStateIdx, squareBitUnit_apply,
          squareBitPureState_apply]⟩, hsWitnessMeas_isMeasurement, fun _ _ => rfl⟩)
  have hbound := classicalChannelCorrelations_four_linear_bound hsWitnessPayoff 10
    hsWitnessPayoff_c4_bound (hsub hP_mem)
  have hscore : (∑ x : Fin 6, ∑ b : Fin 7, hsWitnessPayoff x b * P x b) = 21 / 2 := by
    simp_rw [show ∀ x : Fin 6, ∀ b : Fin 7, P x b = ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
      hsWitnessMeas b (c₁, c₂) * ω x (c₁, c₂) from fun x b => by
      dsimp only [P]; rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fintype.sum_prod_type, mul_comm]]
    simp only [Fin.sum_univ_six, Fin.sum_univ_seven, Fin.sum_univ_three, hsWitnessPayoff,
      hsWitnessPayoffNat, hsWitnessMeas, ω, hsWitnessStateIdx, sqProdState_def',
      sqProdRayEffect_def', sqHSRayEffect_ftf_apply, squareBitPureState_apply,
      squareBitRayEffect_apply, PiLp.smul_apply, smul_eq_mul, sqTensor_apply]; norm_num
  linarith

/-- Any signaling dimension `d` of `hsModelTheory` satisfies `4 < d`. -/
theorem hsModelTheory_signalingDim_gt_four {d : ℕ} (hd : HasSignalingDim hsModelTheory d) :
    4 < d := by
  have h4le : 4 ≤ d := operationalDim_le_of_hasSignalingDim hsModelTheory_hasOperationalDim_four hd
  rw [hasSignalingDim_iff] at hd; by_contra hlt; have hdeq : d = 4 := by omega
  obtain ⟨m, n, hnot⟩ := hsModelTheory_not_subset_classical_four; exact hnot (hdeq ▸ hd.1 m n)

/-- The bipartite **HS model** violates the No-Hypersignaling Principle:
$\kappa(\mathrm{HS}) > 4 = \kappa(\mathrm{SqBit})^2$. -/
theorem hsModelTheory_not_isNoHypersignaling :
    ¬ IsNoHypersignaling (fun _ : Fin 2 => squareBitTheory) hsModelTheory := by
  rw [isNoHypersignaling_def]; intro hnhp
  obtain ⟨d, hd, hle⟩ := hnhp (fun _ => 2) (fun _ => squareBitTheory_hasSignalingDim_two)
  have h4lt : 4 < d := hsModelTheory_signalingDim_gt_four hd; simp at hle; omega

end Papers.arxiv_2107_08675
