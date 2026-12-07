module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keller Blackwell, Mary Wootters, "A Note on
   the Permuted Puzzles Toy Conjecture", arXiv:2108.07885 (v2),
   https://arxiv.org/abs/2108.07885. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2108_07885.Defs

import PaperLib.Computability.Complexity.ComputationalIndistinguishability
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Prod

/-!
# Rank-Distinguisher Attack Analysis on the Permuted Puzzles Toy Conjecture

Complete probabilistic and linear-algebraic analysis of the matrix-rank attack on the Permuted
Puzzles Toy Conjecture of Keller Blackwell and Mary Wootters, "A Note on the Permuted Puzzles
Toy Conjecture" (`arXiv:2108.07885v2`), proved under standard Lean axioms.

## Main declarations

- `uniformEventProb`: uniform probability of a predicate `P : Ω → Prop` on a finite nonempty
  sample space `Ω`, together with cardinality, complement, monotonicity, equivalence, product,
  and union-bound lemmas.
- `not_mem_ker_graphMatrix_of_const_snd`, `const_snd_ne_zero_or_exists_snd_ne`: deterministic
  row-constant dichotomy for vectors outside `zeroSumRowSubspace F`.
- `partialRowSum`, `prob_coord_eq_neg_le`, `prob_coord_ne_neg_ge`, `prob_row_sum_eq_zero_le`,
  `errata_claim1_line76_counterexample`, `errata_claim1_line77_counterexample`: conditional
  single-row fiber decomposition, repaired coordinate-equality probability bounds, genuine
  counterexamples over `GaloisField 2 2` to the literal `≠` display typos, and single-row
  orthogonality upper bound `1 - 1 / |F|`.
- `prob_mem_ker_graphMatrix_le`, `prob_mem_ker_graphMatrix_le_exp`,
  `prob_ker_ne_zeroSumRowSubspace_le`, `quadratic_exp_exponent_le`, `claim_one_general`,
  `claim_one_exp`, `claim_one`, `claim_one_of_card_eq_sq`: multi-row independence, union bound
  over vectors outside `zeroSumRowSubspace F`, and high-probability equality
  `ker (graphMatrix f) = zeroSumRowSubspace F` for random functions.
- `sndCoordVec`, `sum_eval_eq_zero_of_mem_degreeLE`,
  `zeroSumRowSubspace_lt_ker_graphMatrix_of_degreeLE`,
  `rank_graphMatrix_lt_rankThreshold_of_degreeLE`, `rank_graphMatrix_eq_rankThreshold_of_ker_eq`,
  `distinguisher_case1Dist_eq_one`, `distinguisher_case2_fixed_perm_ge`,
  `distinguisher_case2Dist_ge`, `proposition_one`, `proposition_one_of_card_eq_sq`: polynomial
  evaluation-sum vanishing, strict kernel containment, and success probability bounds of the
  matrix-rank distinguisher.

## Source correspondence

- `note.tex` (`arXiv:2108.07885v2`):
  - Section 2, Proposition (lines 49--50, 51--63, 87--99): `proposition_one`,
    `proposition_one_of_card_eq_sq`, `distinguisher_case1Dist_eq_one`,
    `distinguisher_case2_fixed_perm_ge`, `distinguisher_case2Dist_ge`.
  - Section 2, Claim (``, lines 64--85): `claim_one`, `claim_one_exp`,
    `claim_one_general`, `claim_one_of_card_eq_sq`.

## Formalization Notes

- `note.tex`, lines 76--77 (proof of ``): intermediate
  inequality displays write `v_{a, f_i(a)} ≠ -x` in place of `v_{a, f_i(a)} = -x` for the upper
  bound `≤ 1 - 1/q` (and write `1 - 1/q` in place of `1/q` for `≠ -x`); see
  `errata_claim1_line76_counterexample`, `errata_claim1_line77_counterexample`,
  `prob_coord_eq_neg_le`, `prob_coord_ne_neg_ge`, and `README.md#formalization-notes`. The
  statements of `` and the Proposition are unaffected.
-/

public section

namespace Papers.arxiv_2108_07885

open scoped BigOperators ENNReal

/-! ### Uniform event probabilities on finite nonempty sample spaces -/

/-- Probability that a uniformly random element of a finite nonempty type `Ω` satisfies `P`. -/
noncomputable def uniformEventProb {Ω : Type*} [Finite Ω] [Nonempty Ω] (P : Ω → Prop) : ℝ := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  exact (((PMF.uniformFintype Ω).map (fun ω ↦ decide (P ω))) true).toReal

/-- Definitional unfolding of `uniformEventProb`. -/
theorem uniformEventProb_def {Ω : Type*} [Finite Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformEventProb P =
      (((@PMF.uniformFintype Ω (Fintype.ofFinite Ω) _).map
        (fun ω ↦ @decide (P ω) (Classical.propDecidable _))) true).toReal := by
  classical rfl

/-- On a `Fintype` with decidable predicate `P`, `uniformEventProb P` agrees with the real-valued
acceptance probability of `decide ∘ P` under `PMF.uniformFintype Ω`. -/
theorem uniformEventProb_eq_toReal_map {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    [DecidablePred P] :
    uniformEventProb P =
      (((PMF.uniformFintype Ω).map (fun ω ↦ decide (P ω))) true).toReal := by
  rw [uniformEventProb_def]
  have hft : Fintype.ofFinite Ω = ‹Fintype Ω› := Subsingleton.elim _ _
  have hdec : (fun ω ↦ @decide (P ω) (Classical.propDecidable _)) = fun ω ↦ decide (P ω) := by
    ext ω; exact decide_eq_decide.mpr Iff.rfl
  rw [hft, hdec]

/-- On a `Fintype` with decidable predicate `P`, `uniformEventProb P` equals the fraction of
elements in `Finset.univ` satisfying `P`. -/
theorem uniformEventProb_eq_card_div {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    [DecidablePred P] :
    uniformEventProb P = ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω := by
  rw [uniformEventProb_eq_toReal_map, Computability.toReal_map_uniformFintype_true]
  simp

/-- `uniformEventProb P` equals `Nat.card {ω : Ω // P ω} / Nat.card Ω`. -/
theorem uniformEventProb_eq_natCard_div {Ω : Type*} [Finite Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformEventProb P = (Nat.card {ω : Ω // P ω} : ℝ) / Nat.card Ω := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [uniformEventProb_eq_card_div, ← Fintype.card_subtype, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

/-- Uniform event probabilities are nonnegative. -/
theorem uniformEventProb_nonneg {Ω : Type*} [Finite Ω] [Nonempty Ω] (P : Ω → Prop) :
    0 ≤ uniformEventProb P := by
  rw [uniformEventProb_eq_natCard_div]; positivity

/-- The certain event `fun _ ↦ True` has uniform probability `1`. -/
@[simp] theorem uniformEventProb_true {Ω : Type*} [Finite Ω] [Nonempty Ω] :
    uniformEventProb (fun _ : Ω ↦ True) = 1 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [uniformEventProb_eq_card_div]; simp

/-- Complement rule `uniformEventProb (¬ P) = 1 - uniformEventProb P`. -/
theorem uniformEventProb_not {Ω : Type*} [Finite Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformEventProb (fun ω ↦ ¬ P ω) = 1 - uniformEventProb P := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [uniformEventProb_eq_toReal_map, uniformEventProb_eq_toReal_map]
  have hsum := Computability.toReal_map_bool_true_add_false (PMF.uniformFintype Ω)
    (fun ω ↦ decide (P ω))
  have hnot : (((PMF.uniformFintype Ω).map (fun ω ↦ decide (¬ P ω))) true).toReal =
      (((PMF.uniformFintype Ω).map (fun ω ↦ decide (P ω))) false).toReal := by
    rw [Computability.toReal_map_uniformFintype_true,
      Computability.toReal_map_uniformFintype_false]; simp
  linarith

/-- Pointwise equivalence of predicates preserves `uniformEventProb`. -/
theorem uniformEventProb_congr {Ω : Type*} [Finite Ω] [Nonempty Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω ↔ Q ω) : uniformEventProb P = uniformEventProb Q := by
  rw [show P = Q from funext fun ω ↦ propext (h ω)]

/-- Monotonicity of `uniformEventProb` under pointwise implication. -/
theorem uniformEventProb_mono {Ω : Type*} [Finite Ω] [Nonempty Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : uniformEventProb P ≤ uniformEventProb Q := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [uniformEventProb_eq_card_div, uniformEventProb_eq_card_div]
  have hle : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
    Finset.card_le_card fun ω hω ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact h ω hω
  gcongr

/-- Bijection invariance of `uniformEventProb` along `e : Ω₁ ≃ Ω₂`. -/
theorem uniformEventProb_equiv {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Nonempty Ω₁] [Finite Ω₂] [Nonempty Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₂ → Prop) :
    uniformEventProb (fun ω ↦ P (e ω)) = uniformEventProb P := by
  rw [uniformEventProb_eq_natCard_div, uniformEventProb_eq_natCard_div, Nat.card_congr e,
    Nat.card_congr (Equiv.subtypeEquiv e (fun _ ↦ Iff.rfl))]

private lemma uniformEventProb_prod_and {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Nonempty Ω₁]
    [Finite Ω₂] [Nonempty Ω₂] (P₁ : Ω₁ → Prop) (P₂ : Ω₂ → Prop) :
    uniformEventProb (fun p : Ω₁ × Ω₂ ↦ P₁ p.1 ∧ P₂ p.2) =
      uniformEventProb P₁ * uniformEventProb P₂ := by
  rw [uniformEventProb_eq_natCard_div, uniformEventProb_eq_natCard_div,
    uniformEventProb_eq_natCard_div, Nat.card_prod]
  let e : {p : Ω₁ × Ω₂ // P₁ p.1 ∧ P₂ p.2} ≃ {ω₁ : Ω₁ // P₁ ω₁} × {ω₂ : Ω₂ // P₂ ω₂} :=
    { toFun := fun ⟨p, hp⟩ ↦ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      invFun := fun ⟨ω₁, ω₂⟩ ↦ ⟨(ω₁.1, ω₂.1), ⟨ω₁.2, ω₂.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod]; push_cast; ring

private lemma uniformEventProb_eval {α β : Type*} [Finite α] [Finite β] [Nonempty β]
    (a : α) (P : β → Prop) :
    uniformEventProb (fun g : α → β ↦ P (g a)) = uniformEventProb P := by
  classical
  rw [← uniformEventProb_equiv (Equiv.funSplitAt a β).symm]
  have hrew : uniformEventProb
      (fun p : β × ({x : α // x ≠ a} → β) ↦ P ((Equiv.funSplitAt a β).symm p a)) =
      uniformEventProb (fun p : β × ({x : α // x ≠ a} → β) ↦ P p.1 ∧ True) :=
    uniformEventProb_congr fun p ↦ by simp [Equiv.funSplitAt_symm_apply]
  rw [hrew, uniformEventProb_prod_and P (fun _ : {x : α // x ≠ a} → β ↦ True),
    uniformEventProb_true, mul_one]

private lemma uniformEventProb_partition {Ω β : Type*} [Finite Ω] [Nonempty Ω] [Fintype β]
    (P : Ω → Prop) (f : Ω → β) :
    uniformEventProb P = ∑ x : β, uniformEventProb (fun ω ↦ P ω ∧ f ω = x) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  simp_rw [uniformEventProb_eq_card_div]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  have hbiU : Finset.univ.filter P =
      Finset.univ.biUnion (fun x : β ↦ Finset.univ.filter (fun ω ↦ P ω ∧ f ω = x)) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hω ↦ ⟨f ω, hω, rfl⟩, fun ⟨_, hω, _⟩ ↦ hω⟩
  rw [hbiU, Finset.card_biUnion]
  intro x₁ _ x₂ _ hne
  refine Finset.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  exact h₁.2.symm.trans h₂.2

private lemma natCard_fin_fun (α : Type*) [Finite α] (m : ℕ) :
    Nat.card (Fin m → α) = (Nat.card α) ^ m := by
  classical let _ : Fintype α := Fintype.ofFinite α; simp [Nat.card_eq_fintype_card]

private lemma uniformEventProb_forall_fin {Ω : Type*} [Finite Ω] [Nonempty Ω] (m : ℕ)
    (P : Ω → Prop) :
    uniformEventProb (fun f : Fin m → Ω ↦ ∀ i : Fin m, P (f i)) = (uniformEventProb P) ^ m := by
  rw [uniformEventProb_eq_natCard_div, uniformEventProb_eq_natCard_div]
  let e : {f : Fin m → Ω // ∀ i : Fin m, P (f i)} ≃ (Fin m → {ω : Ω // P ω}) :=
    { toFun := fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ (g i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [natCard_fin_fun Ω m, Nat.card_congr e, natCard_fin_fun {ω : Ω // P ω} m,
    Nat.cast_pow, Nat.cast_pow, div_pow]

private lemma uniformEventProb_exists_le {Ω ι : Type*} [Finite Ω] [Nonempty Ω] [Fintype ι]
    (P : ι → Ω → Prop) :
    uniformEventProb (fun ω ↦ ∃ i : ι, P i ω) ≤ ∑ i : ι, uniformEventProb (P i) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  simp_rw [uniformEventProb_eq_card_div]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast
    (Finset.card_le_card (s := Finset.univ.filter (fun ω ↦ ∃ i : ι, P i ω))
      (t := Finset.univ.biUnion (fun i : ι ↦ Finset.univ.filter (P i)))
      (fun ω hω ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
        exact hω)).trans Finset.card_biUnion_le

/-! ### Deterministic row-constant dichotomy -/

/-- If `v (α, β) = w α` is constant in the second coordinate with nonzero row sum
`∑ α, w α ≠ 0` and `1 ≤ m`, then `v` never lies in `ker (graphMatrix f).mulVecLin`. -/
theorem not_mem_ker_graphMatrix_of_const_snd {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (f : Fin m → F → F) {v : F × F → F} {w : F → F}
    (hw : ∀ α β : F, v (α, β) = w α) (hsum : ∑ α : F, w α ≠ 0) :
    v ∉ LinearMap.ker (graphMatrix f).mulVecLin := by
  rw [mem_ker_graphMatrix_iff]
  intro hker
  have h0 := hker ⟨0, by omega⟩
  simp_rw [hw] at h0
  exact hsum h0

/-- Every vector `v ∉ zeroSumRowSubspace F` is either constant in the second coordinate with
nonzero sum over `F` or varies across two distinct second coordinates in the same row `a`. -/
theorem const_snd_ne_zero_or_exists_snd_ne {F : Type*} [Field F] [Fintype F] {v : F × F → F}
    (hv : v ∉ zeroSumRowSubspace F) :
    (∃ w : F → F, (∀ α β : F, v (α, β) = w α) ∧ ∑ α : F, w α ≠ 0) ∨
      ∃ a b b' : F, v (a, b) ≠ v (a, b') := by
  by_cases h : ∃ a b b' : F, v (a, b) ≠ v (a, b')
  · exact Or.inr h
  · push Not at h
    refine Or.inl ⟨fun α ↦ v (α, 0), fun α β ↦ h α β 0, fun hsum ↦ hv ?_⟩
    exact mem_zeroSumRowSubspace.mpr ⟨fun α ↦ v (α, 0), fun α β ↦ h α β 0, hsum⟩

/-! ### Single-row conditional fiber, repaired bounds, and counterexamples on `𝔽_4` -/

/-- Partial row sum `∑_{α ≠ a} v (α, g α)` isolating all coordinates other than `a`. -/
noncomputable def partialRowSum {F : Type*} [Field F] [Fintype F] (v : F × F → F) (a : F)
    (g : F → F) : F := by
  classical exact ∑ α ∈ Finset.univ.erase a, v (α, g α)

/-- Definitional unfolding of `partialRowSum`. -/
theorem partialRowSum_def {F : Type*} [Field F] [Fintype F] (v : F × F → F) (a : F)
    (g : F → F) :
    partialRowSum v a g =
      ∑ α ∈ @Finset.erase F (Classical.decEq F) Finset.univ a, v (α, g α) := by
  classical rfl

/-- Decomposition of the full row inner product `∑ α, v (α, g α)` into `partialRowSum v a g`
plus the `a`-th term `v (a, g a)`. -/
theorem sum_coord_eq_partialRowSum_add {F : Type*} [Field F] [Fintype F] (v : F × F → F) (a : F)
    (g : F → F) :
    ∑ α : F, v (α, g α) = partialRowSum v a g + v (a, g a) := by
  classical
  rw [partialRowSum_def, add_comm]
  exact (Finset.add_sum_erase Finset.univ (fun α ↦ v (α, g α)) (Finset.mem_univ a)).symm

/-- Repaired upper bound: when `v (a, b) ≠ v (a, b')`, a uniformly random function `g : F → F`
satisfies `v (a, g a) = -x` with probability at most `1 - 1 / |F|`. -/
theorem prob_coord_eq_neg_le {F : Type*} [Field F] [Fintype F] {v : F × F → F} {a b b' : F}
    (hv : v (a, b) ≠ v (a, b')) (x : F) :
    uniformEventProb (fun g : F → F ↦ v (a, g a) = -x) ≤ 1 - (1 : ℝ) / Fintype.card F := by
  classical
  rw [uniformEventProb_eval a (fun y : F ↦ v (a, y) = -x), uniformEventProb_eq_card_div]
  have hmiss : ∃ y₀ : F, v (a, y₀) ≠ -x := by
    by_cases hb : v (a, b) = -x
    · exact ⟨b', fun hb' ↦ hv (hb.trans hb'.symm)⟩
    · exact ⟨b, hb⟩
  obtain ⟨y₀, hy₀⟩ := hmiss
  have hle : (Finset.univ.filter (fun y : F ↦ v (a, y) = -x)).card ≤ Fintype.card F - 1 := by
    have hsub : Finset.univ.filter (fun y : F ↦ v (a, y) = -x) ⊆ Finset.univ.erase y₀ := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at hy ⊢
      exact ⟨fun heq ↦ hy₀ (heq ▸ hy), trivial⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  calc ((Finset.univ.filter (fun y : F ↦ v (a, y) = -x)).card : ℝ) / Fintype.card F
      ≤ ((Fintype.card F - 1 : ℕ) : ℝ) / Fintype.card F := by gcongr
    _ = ((Fintype.card F : ℝ) - 1) / Fintype.card F := by
        rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    _ = 1 - (1 : ℝ) / Fintype.card F := by rw [sub_div, div_self hq_pos.ne']

/-- Repaired lower bound: when `v (a, b) ≠ v (a, b')`, a uniformly random function `g : F → F`
satisfies `v (a, g a) ≠ -x` with probability at least `1 / |F|`. -/
theorem prob_coord_ne_neg_ge {F : Type*} [Field F] [Fintype F] {v : F × F → F} {a b b' : F}
    (hv : v (a, b) ≠ v (a, b')) (x : F) :
    (1 : ℝ) / Fintype.card F ≤ uniformEventProb (fun g : F → F ↦ v (a, g a) ≠ -x) := by
  have h := prob_coord_eq_neg_le hv x
  have hnot := uniformEventProb_not (fun g : F → F ↦ v (a, g a) = -x)
  change (1 : ℝ) / Fintype.card F ≤ uniformEventProb (fun g : F → F ↦ ¬ v (a, g a) = -x)
  linarith

/-- Scoped `Fintype` structure on `GaloisField p n` induced by its `Finite` instance. -/
noncomputable scoped instance instFintypeGaloisField (p n : ℕ) [Fact p.Prime] :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

private lemma card_galoisField_two_two : Fintype.card (GaloisField 2 2) = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; norm_num

/-- Counterexample over `GaloisField 2 2` (`|F| = 4 = 2^2`) refuting the literal lower bound
`Pr[v (a, g a) ≠ -x] ≥ 1 - 1 / |F|` when `v (a, ·)` takes `-x` on all but one field element. -/
theorem errata_claim1_line76_counterexample :
    ∃ (v : GaloisField 2 2 × GaloisField 2 2 → GaloisField 2 2) (a b b' x : GaloisField 2 2),
      v ∉ zeroSumRowSubspace (GaloisField 2 2) ∧
        v (a, b) ≠ v (a, b') ∧
        uniformEventProb (fun g : GaloisField 2 2 → GaloisField 2 2 ↦ v (a, g a) ≠ -x) <
          1 - (1 : ℝ) / Fintype.card (GaloisField 2 2) := by
  classical
  let K := GaloisField 2 2
  let v : K × K → K := fun p ↦ if p = (0, 1) then 1 else 0
  refine ⟨v, 0, 0, 1, 0, ?_, by simp [v], ?_⟩
  · intro hv
    obtain ⟨w, hw, _⟩ := mem_zeroSumRowSubspace.mp hv
    have h01 : v (0, 0) = v (0, 1) := (hw 0 0).trans (hw 0 1).symm
    simp [v] at h01
  · rw [uniformEventProb_eval (0 : K) (fun y : K ↦ v (0, y) ≠ -(0 : K)),
      uniformEventProb_eq_card_div, card_galoisField_two_two]
    have hfilt : Finset.univ.filter (fun y : K ↦ v (0, y) ≠ -(0 : K)) = {(1 : K)} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, v, neg_zero,
        Prod.mk.injEq, true_and]
      by_cases hy : y = 1 <;> simp [hy]
    rw [hfilt, Finset.card_singleton]; norm_num

/-- Counterexample over `GaloisField 2 2` (`|F| = 4 = 2^2`) refuting the literal upper bound
`Pr[v (a, g a) ≠ -x] ≤ 1 - 1 / |F|` when `-x` lies outside the range of `v (a, ·)`. -/
theorem errata_claim1_line77_counterexample :
    ∃ (v : GaloisField 2 2 × GaloisField 2 2 → GaloisField 2 2) (a b b' x : GaloisField 2 2),
      v ∉ zeroSumRowSubspace (GaloisField 2 2) ∧
        v (a, b) ≠ v (a, b') ∧
        1 - (1 : ℝ) / Fintype.card (GaloisField 2 2) <
          uniformEventProb (fun g : GaloisField 2 2 → GaloisField 2 2 ↦ v (a, g a) ≠ -x) := by
  classical
  let K := GaloisField 2 2
  have hcard : (Finset.univ : Finset K).card = 4 := by simpa using card_galoisField_two_two
  have hlt : ({(0 : K), (1 : K)} : Finset K).card < (Finset.univ : Finset K).card := by
    have hle : ({(0 : K), (1 : K)} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  let v : K × K → K := fun p ↦ if p = (0, 1) then 1 else 0
  refine ⟨v, 0, 0, 1, -ω, ?_, by simp [v], ?_⟩
  · intro hv
    obtain ⟨w, hw, _⟩ := mem_zeroSumRowSubspace.mp hv
    have h01 : v (0, 0) = v (0, 1) := (hw 0 0).trans (hw 0 1).symm
    simp [v] at h01
  · rw [uniformEventProb_eval (0 : K) (fun y : K ↦ v (0, y) ≠ -(-ω)),
      uniformEventProb_eq_card_div, card_galoisField_two_two]
    have hfilt : Finset.univ.filter (fun y : K ↦ v (0, y) ≠ -(-ω)) = Finset.univ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, neg_neg, v]
      split_ifs <;> [exact Ne.symm hω.2; exact Ne.symm hω.1]
    rw [hfilt, hcard]; norm_num

/-- Single-row vanishing bound: if `v (a, b) ≠ v (a, b')`, then a uniformly random `g : F → F`
satisfies `∑ α, v (α, g α) = 0` with probability at most `1 - 1 / |F|`. -/
theorem prob_row_sum_eq_zero_le {F : Type*} [Field F] [Fintype F] {v : F × F → F} {a b b' : F}
    (hv : v (a, b) ≠ v (a, b')) :
    uniformEventProb (fun g : F → F ↦ ∑ α : F, v (α, g α) = 0) ≤
      1 - (1 : ℝ) / Fintype.card F := by
  classical
  let e := Equiv.funSplitAt a F
  let restSum : ({α : F // α ≠ a} → F) → F := fun r ↦ ∑ α : {α : F // α ≠ a}, v (α.1, r α)
  have hrest : ∀ g : F → F, partialRowSum v a g = restSum (e g).2 := fun g ↦ by
    rw [partialRowSum_def]
    exact Finset.sum_bij (fun α hα ↦ ⟨α, (Finset.mem_erase.mp hα).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨α, hα⟩ _ ↦ ⟨α, Finset.mem_erase.mpr ⟨hα, Finset.mem_univ α⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hjoint : ∀ x : F,
      uniformEventProb (fun g : F → F ↦ ∑ α : F, v (α, g α) = 0 ∧ partialRowSum v a g = x) =
        uniformEventProb (fun g : F → F ↦ v (a, g a) = -x) *
          uniformEventProb (fun g : F → F ↦ partialRowSum v a g = x) := fun x ↦ by
    have hlhs : uniformEventProb
        (fun g : F → F ↦ ∑ α : F, v (α, g α) = 0 ∧ partialRowSum v a g = x) =
        uniformEventProb (fun p : F × ({α : F // α ≠ a} → F) ↦
          v (a, p.1) = -x ∧ restSum p.2 = x) := by
      rw [← uniformEventProb_equiv e.symm]
      refine uniformEventProb_congr fun p ↦ ?_
      rw [sum_coord_eq_partialRowSum_add, hrest]
      have hpa : e.symm p a = p.1 := by simp [e, Equiv.funSplitAt_symm_apply]
      rw [Equiv.apply_symm_apply, hpa]
      exact ⟨fun ⟨h0, hx⟩ ↦ ⟨eq_neg_of_add_eq_zero_right (hx ▸ h0), hx⟩,
        fun ⟨hy, hx⟩ ↦ ⟨by rw [hx, hy, add_neg_cancel], hx⟩⟩
    have hrhs : uniformEventProb (fun g : F → F ↦ partialRowSum v a g = x) =
        uniformEventProb (fun r : {α : F // α ≠ a} → F ↦ restSum r = x) := by
      rw [← uniformEventProb_equiv e.symm]
      have h1 : uniformEventProb (fun p : F × ({α : F // α ≠ a} → F) ↦
          partialRowSum v a (e.symm p) = x) =
          uniformEventProb (fun p : F × ({α : F // α ≠ a} → F) ↦ True ∧ restSum p.2 = x) :=
        uniformEventProb_congr fun p ↦ by rw [hrest, Equiv.apply_symm_apply, true_and]
      rw [h1, uniformEventProb_prod_and (fun _ : F ↦ True)
        (fun r : {α : F // α ≠ a} → F ↦ restSum r = x), uniformEventProb_true, one_mul]
    rw [hlhs, uniformEventProb_prod_and (fun y : F ↦ v (a, y) = -x)
        (fun r : {α : F // α ≠ a} → F ↦ restSum r = x),
      ← uniformEventProb_eval a (fun y : F ↦ v (a, y) = -x), hrhs]
  have hsum_one : ∑ x : F, uniformEventProb (fun g : F → F ↦ partialRowSum v a g = x) = 1 := by
    have hp := uniformEventProb_partition (fun _ : F → F ↦ True) (partialRowSum v a)
    rw [uniformEventProb_true] at hp
    simpa [true_and] using hp.symm
  rw [uniformEventProb_partition (fun g : F → F ↦ ∑ α : F, v (α, g α) = 0) (partialRowSum v a)]
  calc ∑ x : F, uniformEventProb
          (fun g : F → F ↦ ∑ α : F, v (α, g α) = 0 ∧ partialRowSum v a g = x)
      = ∑ x : F, uniformEventProb (fun g : F → F ↦ v (a, g a) = -x) *
          uniformEventProb (fun g : F → F ↦ partialRowSum v a g = x) :=
        Finset.sum_congr rfl fun x _ ↦ hjoint x
    _ ≤ ∑ x : F, (1 - (1 : ℝ) / Fintype.card F) *
          uniformEventProb (fun g : F → F ↦ partialRowSum v a g = x) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_right (prob_coord_eq_neg_le hv x) (uniformEventProb_nonneg _)
    _ = (1 - (1 : ℝ) / Fintype.card F) *
          ∑ x : F, uniformEventProb (fun g : F → F ↦ partialRowSum v a g = x) :=
        (Finset.mul_sum _ _ _).symm
    _ = 1 - (1 : ℝ) / Fintype.card F := by rw [hsum_one, mul_one]

/-! ### Multi-row independence, union bound, and random-function kernel theorem -/

/-- For `1 ≤ m` and `v ∉ zeroSumRowSubspace F`, `m` independent random functions `f_i : F → F`
annihilate `v` with probability at most `(1 - 1 / |F|) ^ m`. -/
theorem prob_mem_ker_graphMatrix_le {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    {v : F × F → F} (hv : v ∉ zeroSumRowSubspace F) :
    uniformEventProb (fun f : Fin m → F → F ↦ v ∈ LinearMap.ker (graphMatrix f).mulVecLin) ≤
      (1 - (1 : ℝ) / Fintype.card F) ^ m := by
  have hnonneg : 0 ≤ 1 - (1 : ℝ) / Fintype.card F := by
    have h2 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (by have := two_le_card F; omega)
    linarith [div_le_one_of_le₀ h2 (by positivity)]
  rcases const_snd_ne_zero_or_exists_snd_ne hv with ⟨w, hw, hsum⟩ | ⟨a, b, b', hab⟩
  · have hzero : uniformEventProb
        (fun f : Fin m → F → F ↦ v ∈ LinearMap.ker (graphMatrix f).mulVecLin) = 0 := by
      rw [uniformEventProb_eq_natCard_div]
      have hemp : IsEmpty {f : Fin m → F → F // v ∈ LinearMap.ker (graphMatrix f).mulVecLin} :=
        ⟨fun ⟨f, hf⟩ ↦ not_mem_ker_graphMatrix_of_const_snd hm f hw hsum hf⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; simp
    rw [hzero]; exact pow_nonneg hnonneg m
  · rw [uniformEventProb_congr (fun f ↦ mem_ker_graphMatrix_iff),
      uniformEventProb_forall_fin m (fun g : F → F ↦ ∑ α : F, v (α, g α) = 0)]
    exact pow_le_pow_left₀ (uniformEventProb_nonneg _) (prob_row_sum_eq_zero_le hab) m

/-- Exponential upper bound `exp (-m / |F|)` on the probability that `v ∉ zeroSumRowSubspace F`
lies in `ker (graphMatrix f).mulVecLin`. -/
theorem prob_mem_ker_graphMatrix_le_exp {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    {v : F × F → F} (hv : v ∉ zeroSumRowSubspace F) :
    uniformEventProb (fun f : Fin m → F → F ↦ v ∈ LinearMap.ker (graphMatrix f).mulVecLin) ≤
      Real.exp (-(m : ℝ) / Fintype.card F) := by
  have hnonneg : 0 ≤ 1 - (1 : ℝ) / Fintype.card F := by
    have h2 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (by have := two_le_card F; omega)
    linarith [div_le_one_of_le₀ h2 (by positivity)]
  have h1 : 1 - (1 : ℝ) / Fintype.card F ≤ Real.exp (-((1 : ℝ) / Fintype.card F)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / Fintype.card F))]
  calc uniformEventProb (fun f : Fin m → F → F ↦ v ∈ LinearMap.ker (graphMatrix f).mulVecLin)
      ≤ (1 - (1 : ℝ) / Fintype.card F) ^ m := prob_mem_ker_graphMatrix_le hm hv
    _ ≤ (Real.exp (-((1 : ℝ) / Fintype.card F))) ^ m := pow_le_pow_left₀ hnonneg h1 m
    _ = Real.exp (-(m : ℝ) / Fintype.card F) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Union bound over all vectors outside `zeroSumRowSubspace F`: the probability that
`ker (graphMatrix f).mulVecLin ≠ zeroSumRowSubspace F` is at most
`exp (|F|^2 * log |F| - m / |F|)`. -/
theorem prob_ker_ne_zeroSumRowSubspace_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) :
    uniformEventProb
        (fun f : Fin m → F → F ↦
          LinearMap.ker (graphMatrix f).mulVecLin ≠ zeroSumRowSubspace F) ≤
      Real.exp ((Fintype.card F : ℝ) ^ 2 * Real.log (Fintype.card F) -
        (m : ℝ) / Fintype.card F) := by
  classical
  let S := {v : F × F → F // v ∉ zeroSumRowSubspace F}
  have himp : ∀ f : Fin m → F → F,
      LinearMap.ker (graphMatrix f).mulVecLin ≠ zeroSumRowSubspace F →
        ∃ v : S, v.1 ∈ LinearMap.ker (graphMatrix f).mulVecLin := by
    intro f hne
    by_contra! hall
    apply hne (le_antisymm ?_ (zeroSumRowSubspace_le_ker_graphMatrix f))
    intro v hv; by_contra hvK; exact hall ⟨v, hvK⟩ hv
  have hcard_le : (Fintype.card S : ℝ) ≤ (Fintype.card F : ℝ) ^ ((Fintype.card F) ^ 2) := by
    have hle : Fintype.card S ≤ Fintype.card (F × F → F) := Fintype.card_subtype_le _
    rw [Fintype.card_fun, Fintype.card_prod, ← sq] at hle
    exact_mod_cast hle
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_exp : (Fintype.card F : ℝ) ^ ((Fintype.card F) ^ 2) =
      Real.exp ((Fintype.card F : ℝ) ^ 2 * Real.log (Fintype.card F)) := by
    conv_lhs => rw [← Real.exp_log hq_pos]
    rw [← Real.exp_nat_mul, Nat.cast_pow]
  calc uniformEventProb
          (fun f : Fin m → F → F ↦
            LinearMap.ker (graphMatrix f).mulVecLin ≠ zeroSumRowSubspace F)
      ≤ uniformEventProb
          (fun f : Fin m → F → F ↦ ∃ v : S, v.1 ∈ LinearMap.ker (graphMatrix f).mulVecLin) :=
        uniformEventProb_mono himp
    _ ≤ ∑ v : S, uniformEventProb
          (fun f : Fin m → F → F ↦ v.1 ∈ LinearMap.ker (graphMatrix f).mulVecLin) :=
        uniformEventProb_exists_le _
    _ ≤ ∑ _v : S, Real.exp (-(m : ℝ) / Fintype.card F) :=
        Finset.sum_le_sum fun v _ ↦ prob_mem_ker_graphMatrix_le_exp hm v.2
    _ = (Fintype.card S : ℝ) * Real.exp (-(m : ℝ) / Fintype.card F) := by simp
    _ ≤ (Fintype.card F : ℝ) ^ ((Fintype.card F) ^ 2) *
          Real.exp (-(m : ℝ) / Fintype.card F) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    _ = Real.exp ((Fintype.card F : ℝ) ^ 2 * Real.log (Fintype.card F) -
          (m : ℝ) / Fintype.card F) := by rw [hpow_exp, ← Real.exp_add]; congr 1; ring

/-- For any quadratic parameter pair `(lam, q)` with `lam + 1 < q < 2 * lam ^ 2`, we have
`2 ≤ lam`, `lam < q - 1`, and `q^2 * log q - lam^100 / q ≤ -lam^97`. -/
theorem quadratic_exp_exponent_le {lam q : ℕ} (hlo : lam + 1 < q) (hhi : q < 2 * lam ^ 2) :
    2 ≤ lam ∧ lam < q - 1 ∧
      (q : ℝ) ^ 2 * Real.log q - ((lam ^ 100 : ℕ) : ℝ) / q ≤ -(lam : ℝ) ^ 97 := by
  have hlam2 : 2 ≤ lam := by nlinarith
  refine ⟨hlam2, by omega, ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq_le_cube : (q : ℝ) + 1 ≤ (lam : ℝ) ^ 3 := by
    have hnat : q + 1 ≤ lam ^ 3 :=
      calc q + 1 ≤ 2 * lam ^ 2 := by omega
        _ ≤ lam * lam ^ 2 := Nat.mul_le_mul_right (lam ^ 2) hlam2
        _ = lam ^ 3 := by ring
    exact_mod_cast hnat
  have hq_le : (q : ℝ) ≤ (lam : ℝ) ^ 3 := by linarith
  have hlog : Real.log q ≤ (q : ℝ) := by linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hpow12 : (lam : ℝ) ^ 12 ≤ (lam : ℝ) ^ 97 :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ lam)) (by omega)
  have hprod : (q : ℝ) ^ 3 * Real.log q + (q : ℝ) * (lam : ℝ) ^ 97 ≤ (lam : ℝ) ^ 100 :=
    calc (q : ℝ) ^ 3 * Real.log q + (q : ℝ) * (lam : ℝ) ^ 97
        ≤ (q : ℝ) ^ 3 * (q : ℝ) + (q : ℝ) * (lam : ℝ) ^ 97 := by gcongr
      _ = (q : ℝ) ^ 4 + (q : ℝ) * (lam : ℝ) ^ 97 := by ring
      _ ≤ ((lam : ℝ) ^ 3) ^ 4 + (q : ℝ) * (lam : ℝ) ^ 97 := by gcongr
      _ = (lam : ℝ) ^ 12 + (q : ℝ) * (lam : ℝ) ^ 97 := by ring
      _ ≤ (lam : ℝ) ^ 97 + (q : ℝ) * (lam : ℝ) ^ 97 := by linarith
      _ ≤ ((lam : ℝ) ^ 3 - (q : ℝ)) * (lam : ℝ) ^ 97 + (q : ℝ) * (lam : ℝ) ^ 97 := by
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ lam) 97]
      _ = (lam : ℝ) ^ 100 := by ring
  rw [Nat.cast_pow]
  have hdiv : (q : ℝ) ^ 2 * Real.log q + (lam : ℝ) ^ 97 ≤ (lam : ℝ) ^ 100 / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    linarith [show ((q : ℝ) ^ 2 * Real.log q + (lam : ℝ) ^ 97) * (q : ℝ) =
      (q : ℝ) ^ 3 * Real.log q + (q : ℝ) * (lam : ℝ) ^ 97 by ring]
  linarith

/-- General form of the random-function kernel theorem: for `1 ≤ m`, `ker (graphMatrix f)`
equals `zeroSumRowSubspace F` with probability at least `1 - exp (|F|^2 * log |F| - m / |F|)`. -/
theorem claim_one_general {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    1 - Real.exp ((Fintype.card F : ℝ) ^ 2 * Real.log (Fintype.card F) -
        (m : ℝ) / Fintype.card F) ≤
      uniformEventProb
        (fun f : Fin m → F → F ↦
          LinearMap.ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F) := by
  have h := prob_ker_ne_zeroSumRowSubspace_le (F := F) hm
  have hnot := uniformEventProb_not
    (fun f : Fin m → F → F ↦ LinearMap.ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F)
  change _ ≤ _ at h; linarith

/-- Exponential-error form of the random-function kernel theorem for `m = lam ^ 100` when
`lam + 1 < |F| < 2 * lam ^ 2`: `ker (graphMatrix f) = zeroSumRowSubspace F` with probability
at least `1 - exp (-lam ^ 97)`. -/
theorem claim_one_exp {F : Type*} [Field F] [Fintype F] {lam : ℕ}
    (hlo : lam + 1 < Fintype.card F) (hhi : Fintype.card F < 2 * lam ^ 2) :
    1 - Real.exp (-(lam : ℝ) ^ 97) ≤
      uniformEventProb
        (fun f : Fin (lam ^ 100) → F → F ↦
          LinearMap.ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F) := by
  obtain ⟨hlam2, _, hexp⟩ := quadratic_exp_exponent_le hlo hhi
  have hm : 1 ≤ lam ^ 100 := Nat.one_le_pow 100 lam (by omega)
  linarith [claim_one_general (F := F) hm, Real.exp_le_exp.mpr hexp]

/-- Inverse-polynomial-error form of the random-function kernel theorem for `m = lam ^ 100` when
`lam + 1 < |F| < 2 * lam ^ 2`: `ker (graphMatrix f) = zeroSumRowSubspace F` with probability
at least `1 - lam ^ (-97)`. -/
theorem claim_one {F : Type*} [Field F] [Fintype F] {lam : ℕ}
    (hlo : lam + 1 < Fintype.card F) (hhi : Fintype.card F < 2 * lam ^ 2) :
    1 - (lam : ℝ) ^ (-97 : ℤ) ≤
      uniformEventProb
        (fun f : Fin (lam ^ 100) → F → F ↦
          LinearMap.ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F) := by
  obtain ⟨hlam2, _, _⟩ := quadratic_exp_exponent_le hlo hhi
  have hpos : (0 : ℝ) < (lam : ℝ) ^ 97 := pow_pos (Nat.cast_pos.mpr (by omega)) 97
  have hexp_ge : (lam : ℝ) ^ 97 ≤ Real.exp ((lam : ℝ) ^ 97) := by
    linarith [Real.add_one_le_exp ((lam : ℝ) ^ 97)]
  have hinv : Real.exp (-(lam : ℝ) ^ 97) ≤ (lam : ℝ) ^ (-97 : ℤ) := by
    rw [Real.exp_neg, show (-97 : ℤ) = -((97 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_anti₀ hpos hexp_ge
  linarith [claim_one_exp hlo hhi]

/-- Exact quadratic specialization `|F| = lam ^ 2`: both `1 - exp (-lam ^ 97)` and
`1 - lam ^ (-97)` lower-bound the probability that `ker (graphMatrix f) = zeroSumRowSubspace F`
for `m = lam ^ 100`, with no extra hypothesis on `lam`. -/
theorem claim_one_of_card_eq_sq {F : Type*} [Field F] [Fintype F] {lam : ℕ}
    (hq : Fintype.card F = lam ^ 2) :
    1 - Real.exp (-(lam : ℝ) ^ 97) ≤
        uniformEventProb
          (fun f : Fin (lam ^ 100) → F → F ↦
            LinearMap.ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F) ∧
      1 - (lam : ℝ) ^ (-97 : ℤ) ≤
        uniformEventProb
          (fun f : Fin (lam ^ 100) → F → F ↦
            LinearMap.ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F) := by
  have hcard2 := two_le_card F
  have hlam2 : 2 ≤ lam := by nlinarith
  exact ⟨claim_one_exp (by nlinarith) (by nlinarith), claim_one (by nlinarith) (by nlinarith)⟩

/-! ### Bounded-degree polynomial vanishing, kernel containment, and distinguisher success -/

/-- Second-coordinate projection vector `v (α, β) = β` on `F × F`. -/
def sndCoordVec (F : Type*) : F × F → F := Prod.snd

/-- Definitional unfolding of `sndCoordVec`. -/
theorem sndCoordVec_def (F : Type*) : sndCoordVec F = Prod.snd := by rfl

/-- Evaluating `sndCoordVec F` at `p : F × F` returns `p.2`. -/
@[simp] theorem sndCoordVec_apply {F : Type*} (p : F × F) : sndCoordVec F p = p.2 := by rfl

/-- `sndCoordVec F` does not belong to `zeroSumRowSubspace F`. -/
theorem sndCoordVec_not_mem_zeroSumRowSubspace (F : Type*) [Field F] [Fintype F] :
    sndCoordVec F ∉ zeroSumRowSubspace F := by
  intro hv
  obtain ⟨w, hw, _⟩ := mem_zeroSumRowSubspace.mp hv
  exact zero_ne_one ((hw 0 0).trans (hw 0 1).symm)

/-- Every polynomial `p ∈ Polynomial.degreeLE F d` with `d < |F| - 1` sums to `0` over a finite
field `F`. -/
theorem sum_eval_eq_zero_of_mem_degreeLE {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : d < Fintype.card F - 1) {p : Polynomial F} (hp : p ∈ Polynomial.degreeLE F d) :
    ∑ α : F, p.eval α = 0 := by
  have hp' : p ∈ Polynomial.degreeLT F (d + 1) := by rwa [Polynomial.degreeLT_succ_eq_degreeLE]
  simp_rw [Polynomial.eval_eq_sum_degreeLTEquiv hp']
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F (i : ℕ) (by omega), mul_zero]

/-- Whenever every `p i` has degree at most `d < |F| - 1`, `sndCoordVec F` lies in
`ker (graphMatrix (fun i x ↦ (p i).eval x)).mulVecLin`. -/
theorem sndCoordVec_mem_ker_graphMatrix_of_degreeLE {F : Type*} [Field F] [Fintype F]
    {d m : ℕ} (hd : d < Fintype.card F - 1) {p : Fin m → Polynomial F}
    (hp : ∀ i, p i ∈ Polynomial.degreeLE F d) :
    sndCoordVec F ∈ LinearMap.ker (graphMatrix (fun i x ↦ (p i).eval x)).mulVecLin := by
  rw [mem_ker_graphMatrix_iff]
  intro i; simp only [sndCoordVec_apply]
  exact sum_eval_eq_zero_of_mem_degreeLE hd (hp i)

/-- Strict submodule inclusion `zeroSumRowSubspace F < ker (graphMatrix ...)` for tuples of
polynomials of degree at most `d < |F| - 1`. -/
theorem zeroSumRowSubspace_lt_ker_graphMatrix_of_degreeLE {F : Type*} [Field F] [Fintype F]
    {d m : ℕ} (hd : d < Fintype.card F - 1) {p : Fin m → Polynomial F}
    (hp : ∀ i, p i ∈ Polynomial.degreeLE F d) :
    zeroSumRowSubspace F < LinearMap.ker (graphMatrix (fun i x ↦ (p i).eval x)).mulVecLin :=
  lt_of_le_not_ge (zeroSumRowSubspace_le_ker_graphMatrix _) fun hle ↦
    sndCoordVec_not_mem_zeroSumRowSubspace F
      (hle (sndCoordVec_mem_ker_graphMatrix_of_degreeLE hd hp))

/-- For any tuple of polynomials of degree at most `d < |F| - 1`, the graph matrix has rank
strictly below `rankThreshold F = |F|^2 - |F| + 1`. -/
theorem rank_graphMatrix_lt_rankThreshold_of_degreeLE {F : Type*} [Field F] [Fintype F]
    {d m : ℕ} (hd : d < Fintype.card F - 1) {p : Fin m → Polynomial F}
    (hp : ∀ i, p i ∈ Polynomial.degreeLE F d) :
    (graphMatrix (fun i x ↦ (p i).eval x)).rank < rankThreshold F := by
  classical
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (zeroSumRowSubspace_lt_ker_graphMatrix_of_degreeLE hd hp)
  rw [finrank_zeroSumRowSubspace] at hlt
  have hrn := rank_graphMatrix_add_finrank_ker (fun i x ↦ (p i).eval x)
  have hth := rankThreshold_add_card_sub_one F
  omega

/-- Whenever `ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F`, `graphMatrix f` has rank
equal to `rankThreshold F = |F|^2 - |F| + 1`. -/
theorem rank_graphMatrix_eq_rankThreshold_of_ker_eq {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {f : Fin m → F → F}
    (hker : LinearMap.ker (graphMatrix f).mulVecLin = zeroSumRowSubspace F) :
    (graphMatrix f).rank = rankThreshold F := by
  have hrn := rank_graphMatrix_add_finrank_ker f
  rw [hker, finrank_zeroSumRowSubspace] at hrn
  have hth := rankThreshold_add_card_sub_one F
  omega

/-- On the polynomial-graph ensemble `case1Dist F d m` with `d < |F| - 1`, `distinguisher`
outputs `Decision.case1` with probability `1`. -/
theorem distinguisher_case1Dist_eq_one {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    (hd : d < Fintype.card F - 1) :
    (((case1Dist F d m).map distinguisher) .case1).toReal = 1 := by
  rw [map_distinguisher_case1Dist, uniformPolyTuplePMF_def, PMF.map_comp]
  have hconst : ((fun p : Fin m → Polynomial F ↦
        if (graphMatrix (fun i x ↦ (p i).eval x)).rank < rankThreshold F then Decision.case1
        else Decision.case2) ∘ fun (c : Fin m → Fin (d + 1) → F) i ↦ coeffToPoly F d (c i)) =
      Function.const (Fin m → Fin (d + 1) → F) Decision.case1 := by
    ext c; simp only [Function.comp_apply, Function.const_apply]
    exact ite_eq_left_iff.mpr fun hnot ↦
      absurd (rank_graphMatrix_lt_rankThreshold_of_degreeLE hd
        (fun i ↦ coeffToPoly_mem_degreeLE F d (c i))) hnot
  rw [hconst, PMF.map_const]; simp

private lemma map_decision_case2_eq_map_decide {α : Type*} (P : PMF α) (f : α → Decision) :
    (P.map f) .case2 = (P.map (fun x ↦ decide (f x = .case2))) true := by
  symm
  change ((P.map ((fun d : Decision ↦ decide (d = .case2)) ∘ f)) true) = (P.map f) .case2
  rw [← PMF.map_comp, PMF.map_apply, tsum_eq_single Decision.case2]
  · simp
  · rintro (_ | _) hd <;> [simp; exact absurd rfl hd]

/-- For any fixed permutation `π : Perm (F × F)` and `1 ≤ m`, `distinguisher` outputs
`Decision.case2` on `i ↦ permutedGraphSet π (q i)` with probability at least
`1 - exp (|F|^2 * log |F| - m / |F|)` over `q ← uniformFuncTuplePMF F m`. -/
theorem distinguisher_case2_fixed_perm_ge {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    (π : Equiv.Perm (F × F)) :
    1 - Real.exp ((Fintype.card F : ℝ) ^ 2 * Real.log (Fintype.card F) -
        (m : ℝ) / Fintype.card F) ≤
      (((uniformFuncTuplePMF F m).map
        (fun q ↦ distinguisher (fun i ↦ permutedGraphSet π (q i)))) .case2).toReal := by
  classical
  have hpmf : (((uniformFuncTuplePMF F m).map
      (fun q ↦ distinguisher (fun i ↦ permutedGraphSet π (q i)))) .case2).toReal =
      uniformEventProb
        (fun q : Fin m → F → F ↦ rankThreshold F ≤ (graphMatrix q).rank) := by
    rw [map_decision_case2_eq_map_decide, uniformFuncTuplePMF_def, uniformEventProb_eq_toReal_map]
    congr 2; ext q; simp
  rw [hpmf]
  exact (claim_one_general (F := F) hm).trans (uniformEventProb_mono fun q hker ↦
    (rank_graphMatrix_eq_rankThreshold_of_ker_eq hker).ge)

/-- On the random-function ensemble `case2Dist F m` with `1 ≤ m`, `distinguisher` outputs
`Decision.case2` with probability at least `1 - exp (|F|^2 * log |F| - m / |F|)`. -/
theorem distinguisher_case2Dist_ge {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    1 - Real.exp ((Fintype.card F : ℝ) ^ 2 * Real.log (Fintype.card F) -
        (m : ℝ) / Fintype.card F) ≤
      (((case2Dist F m).map distinguisher) .case2).toReal := by
  have heq : (case2Dist F m).map distinguisher =
      (uniformFuncTuplePMF F m).map
        (fun q ↦ distinguisher (fun i ↦ permutedGraphSet (Equiv.refl (F × F)) (q i))) := by
    rw [map_distinguisher_case2Dist]; congr 1; ext q; rw [distinguisher_permutedGraphSet]
  rw [heq]
  exact distinguisher_case2_fixed_perm_ge hm (Equiv.refl (F × F))

/-- Success probability guarantee of the matrix-rank distinguisher for `m = lam ^ 100` whenever
`lam + 1 < |F| < 2 * lam ^ 2`: probability `1` on `case1Dist F lam (lam ^ 100)` and probability
at least `1 - exp (-lam ^ 97)` both for every fixed permutation `π` and on
`case2Dist F (lam ^ 100)`. -/
theorem proposition_one {F : Type*} [Field F] [Fintype F] {lam : ℕ}
    (hlo : lam + 1 < Fintype.card F) (hhi : Fintype.card F < 2 * lam ^ 2) :
    (((case1Dist F lam (lam ^ 100)).map distinguisher) .case1).toReal = 1 ∧
      (∀ π : Equiv.Perm (F × F),
        1 - Real.exp (-(lam : ℝ) ^ 97) ≤
          (((uniformFuncTuplePMF F (lam ^ 100)).map
            (fun q ↦ distinguisher (fun i ↦ permutedGraphSet π (q i)))) .case2).toReal) ∧
      1 - Real.exp (-(lam : ℝ) ^ 97) ≤
        (((case2Dist F (lam ^ 100)).map distinguisher) .case2).toReal := by
  obtain ⟨hlam2, hd, hexp⟩ := quadratic_exp_exponent_le hlo hhi
  have hm : 1 ≤ lam ^ 100 := Nat.one_le_pow 100 lam (by omega)
  have hexp_le := Real.exp_le_exp.mpr hexp
  refine ⟨distinguisher_case1Dist_eq_one hd, fun π ↦ ?_, ?_⟩
  · linarith [distinguisher_case2_fixed_perm_ge (F := F) hm π]
  · linarith [distinguisher_case2Dist_ge (F := F) hm]

/-- Exact quadratic specialization `|F| = lam ^ 2` of the matrix-rank distinguisher guarantee:
probability `1` on `case1Dist F lam (lam ^ 100)` and probability at least `1 - exp (-lam ^ 97)`
both for every fixed permutation `π` and on `case2Dist F (lam ^ 100)`. -/
theorem proposition_one_of_card_eq_sq {F : Type*} [Field F] [Fintype F] {lam : ℕ}
    (hq : Fintype.card F = lam ^ 2) :
    (((case1Dist F lam (lam ^ 100)).map distinguisher) .case1).toReal = 1 ∧
      (∀ π : Equiv.Perm (F × F),
        1 - Real.exp (-(lam : ℝ) ^ 97) ≤
          (((uniformFuncTuplePMF F (lam ^ 100)).map
            (fun q ↦ distinguisher (fun i ↦ permutedGraphSet π (q i)))) .case2).toReal) ∧
      1 - Real.exp (-(lam : ℝ) ^ 97) ≤
        (((case2Dist F (lam ^ 100)).map distinguisher) .case2).toReal := by
  have hcard2 := two_le_card F
  have hlam2 : 2 ≤ lam := by nlinarith
  exact proposition_one (by nlinarith) (by nlinarith)

end Papers.arxiv_2108_07885
