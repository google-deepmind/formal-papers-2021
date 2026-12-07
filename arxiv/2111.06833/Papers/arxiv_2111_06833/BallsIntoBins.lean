module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyao Luo, Yilei Wang, Ke Yi, "Frequency
   Estimation in the Shuffle Model with (Almost) a Single Message", arXiv:2111.06833v1,
   https://arxiv.org/abs/2111.06833v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2111_06833.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balls-into-Bins Mechanism and Its Differential Privacy

This module formalizes Section 2.1 of Qiyao Luo, Yilei Wang, and Ke Yi,
*Frequency Estimation in the Shuffle Model with (Almost) a Single Message* (`arXiv:2111.06833v1`):
Algorithm 1 (`algo:bib`, `main.tex:155-174`) and Theorem 2.1 (`thm:bibdp`, `main.tex:176-224`).

## Main definitions

* `Papers.arxiv_2111_06833.bibNoiseCoordPMF`: per-coordinate distribution for the `k` fixed
  uniform noisy balls (`Sum.inl`) and `n` Bernoulli(`p`) optional noisy balls (`Sum.inr`),
  uniformly represented over `Option (Fin m)`.
* `Papers.arxiv_2111_06833.bibNoisePMF`: noise-only mechanism `M_0^BIB` (`main.tex:190`).
* `Papers.arxiv_2111_06833.bibMechanism`: balls-into-bins mechanism `M^BIB(m, s, k, n, p)`
  (Algorithm 1, `algo:bib`).
* `Papers.arxiv_2111_06833.BibAdjacent`: neighbor relation `S ≠ S'` on size-`s` subsets of `[m]`.

## Main results

* `Papers.arxiv_2111_06833.bibMechanism_ratio_identity`: exact mass-count symmetry
  `M^BIB(S)(W) * (∑_{i ∈ S'} w_i) = M^BIB(S')(W) * (∑_{i ∈ S} w_i)`.
* `Papers.arxiv_2111_06833.bibMechanism_differentiallyPrivate`: Theorem 2.1 (`thm:bibdp`),
  showing `M^BIB(m, s, k, n, p)` is `(ε, δ)`-differentially private whenever
  `0 < ε ≤ 3`, `0 < δ < 1`, and `k + n p ≥ (32 ln(2 / δ) / ε²) (m / s)`.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2111_06833

/-! ### Mechanism definitions (Algorithm 1, `algo:bib`) -/

/-- Per-coordinate distribution for the `k` fixed uniform noisy balls (`Sum.inl`) and `n`
Bernoulli(`p`) optional uniform noisy balls (`Sum.inr`) of `M^BIB(m, s, k, n, p)`. -/
noncomputable def bibNoiseCoordPMF (m k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Fin k ⊕ Fin n → PMF (Option (Fin m))
  | Sum.inl _ => (Cslib.Probability.PMF.uniformOfFintype (Fin m)).map some
  | Sum.inr _ => optionalUniformPMF (Fin m) p hp0 hp1

/-- Joint product distribution over all `k` fixed and `n` optional noisy ball outcomes. -/
noncomputable def bibNoiseRawPMF (m k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin k ⊕ Fin n → Option (Fin m)) :=
  Cslib.Probability.PMF.pi (bibNoiseCoordPMF m k n p hp0 hp1)

/-- Convert a noisy-ball outcome tuple to the multiset of bins receiving noisy balls. -/
def bibNoiseToMultiset {m k n : ℕ}
    (ω : Fin k ⊕ Fin n → Option (Fin m)) : Multiset (Fin m) :=
  ∑ idx : Fin k ⊕ Fin n, optionToMultiset (ω idx)

/-- Noise-only mechanism `M_0^BIB` returning the multiset of noisy balls (`main.tex:190`). -/
noncomputable def bibNoisePMF (m k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Multiset (Fin m)) :=
  (bibNoiseRawPMF m k n p hp0 hp1).map bibNoiseToMultiset

/-- Neighboring relation on size-`s` subsets of `[m]`: two inputs `S` and `S'` are neighbors
when `|S| = |S'| = s` and `S' ≠ S` (`main.tex:178`). -/
@[expose] def BibAdjacent {m s : ℕ} (S S' : {S : Finset (Fin m) // S.card = s}) : Prop :=
  S ≠ S'

/-- Balls-into-bins mechanism `M^BIB(m, s, k, n, p)` (Algorithm 1, `algo:bib`, `main.tex:155-174`):
throws one real ball uniformly into `S`, `k` uniform noisy balls into `[m]`, and `n` Bernoulli(`p`)
uniform noisy balls into `[m]`. -/
noncomputable def bibMechanism (m s k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s)
    (S : {S : Finset (Fin m) // S.card = s}) : PMF (Multiset (Fin m)) :=
  have hne : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2]; exact hs)
  (Cslib.Probability.PMF.uniformOfFinset S.1 hne).bind fun x ↦
    (bibNoisePMF m k n p hp0 hp1).map fun W₀ ↦ {x} + W₀

/-! ### Semantic API lemmas for `M^BIB` -/

/-- Left-coordinate equation for `bibNoiseCoordPMF`. -/
@[simp] theorem bibNoiseCoordPMF_inl (m k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin k) :
    bibNoiseCoordPMF m k n p hp0 hp1 (Sum.inl i) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m)).map some := by
  rfl

/-- Right-coordinate equation for `bibNoiseCoordPMF`. -/
@[simp] theorem bibNoiseCoordPMF_inr (m k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n) :
    bibNoiseCoordPMF m k n p hp0 hp1 (Sum.inr j) =
      optionalUniformPMF (Fin m) p hp0 hp1 := by
  rfl

/-- Product characterization of `bibNoiseRawPMF`. -/
theorem bibNoiseRawPMF_eq_pi (m k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bibNoiseRawPMF m k n p hp0 hp1 =
      Cslib.Probability.PMF.pi (bibNoiseCoordPMF m k n p hp0 hp1) := by
  rfl

/-- Sum characterization of `bibNoiseToMultiset`. -/
theorem bibNoiseToMultiset_eq_sum {m k n : ℕ} (ω : Fin k ⊕ Fin n → Option (Fin m)) :
    bibNoiseToMultiset ω = ∑ idx : Fin k ⊕ Fin n, optionToMultiset (ω idx) := by
  rfl

/-- Bind characterization of `bibMechanism` in terms of `bibNoiseRawPMF`. -/
theorem bibMechanism_eq_bind_noiseRaw (m s k n : ℕ) [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s)
    (S : {S : Finset (Fin m) // S.card = s}) :
    bibMechanism m s k n p hp0 hp1 hs S =
      (Cslib.Probability.PMF.uniformOfFinset S.1
        (Finset.card_pos.mp (by rw [S.2]; exact hs))).bind fun x ↦
          (bibNoiseRawPMF m k n p hp0 hp1).map fun ω ↦ {x} + bibNoiseToMultiset ω := by
  simp only [bibMechanism, bibNoisePMF, PMF.map_comp]
  rfl

/-! ### Exact counting symmetry for `M^BIB` -/

/-- Multiset of entries of a finite tuple `f : Fin w → α`. -/
private def finTupleToMultiset {α : Type*} {w : ℕ} (f : Fin w → α) : Multiset α :=
  ∑ i : Fin w, {f i}

private theorem finTupleToMultiset_insertNth {α : Type*} {w : ℕ} (pos : Fin (w + 1))
    (a : α) (f : Fin w → α) :
    finTupleToMultiset (pos.insertNth a f) = {a} + finTupleToMultiset f := by
  simp only [finTupleToMultiset, Fin.sum_univ_succAbove _ pos, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

private theorem finTupleToMultiset_removeNth {α : Type*} {w : ℕ} (pos : Fin (w + 1))
    (g : Fin (w + 1) → α) :
    {g pos} + finTupleToMultiset (pos.removeNth g) = finTupleToMultiset g := by
  conv_rhs => rw [← Fin.insertNth_self_removeNth pos g]
  exact (finTupleToMultiset_insertNth pos (g pos) (pos.removeNth g)).symm

/-- Double-counting identity for tuples with a given multiset:
`(w + 1) * #{f : Fin w → α | {a} + multiset(f) = W} =
  W.count a * #{g : Fin (w+1) → α | multiset(g) = W}`. -/
private theorem card_tuples_add_singleton {α : Type*} [Fintype α] [DecidableEq α]
    (w : ℕ) (W : Multiset α) (a : α) :
    (w + 1) * (Finset.univ.filter fun f : Fin w → α ↦ {a} + finTupleToMultiset f = W).card =
      W.count a * (Finset.univ.filter fun g : Fin (w + 1) → α ↦ finTupleToMultiset g = W).card := by
  set F := Finset.univ.filter fun f : Fin w → α ↦ {a} + finTupleToMultiset f = W
  set G := Finset.univ.filter fun g : Fin (w + 1) → α ↦ finTupleToMultiset g = W
  set P := Finset.univ.filter fun p : (Fin (w + 1) → α) × Fin (w + 1) ↦
    finTupleToMultiset p.1 = W ∧ p.1 p.2 = a
  have hLHS : P.card = (w + 1) * F.card := by
    have hcard : ((Finset.univ : Finset (Fin (w + 1))) ×ˢ F).card = (w + 1) * F.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.2.removeNth p.1)) ?_ ?_ ?_
    · intro ⟨g, pos⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, F, Finset.mem_filter]
      rw [← hp.2, finTupleToMultiset_removeNth, hp.1]
    · intro ⟨g₁, pos₁⟩ hp₁ ⟨g₂, pos₂⟩ hp₂ heq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hpos : pos₁ = pos₂ := congrArg Prod.fst heq
      subst hpos
      have hrem : pos₁.removeNth g₁ = pos₁.removeNth g₂ := congrArg Prod.snd heq
      have hg : g₁ = g₂ := by
        rw [← Fin.insertNth_self_removeNth pos₁ g₁, ← Fin.insertNth_self_removeNth pos₁ g₂,
          hp₁.2, hp₂.2, hrem]
      exact Prod.ext hg rfl
    · intro ⟨pos, f⟩ hf
      simp only [Finset.mem_product, Finset.mem_univ, true_and, F, Finset.mem_filter] at hf
      refine ⟨(pos.insertNth a f, pos), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
          finTupleToMultiset_insertNth, Fin.insertNth_apply_same]
        exact ⟨hf, trivial⟩
      · simp only [Prod.mk.injEq, true_and]
        exact Fin.removeNth_insertNth (α := fun _ ↦ α) pos a f
  have hRHS : P.card = W.count a * G.card := by
    have hbi : P = G.biUnion fun g ↦
        (Finset.univ.filter fun pos : Fin (w + 1) ↦ g pos = a).map
          ⟨fun pos ↦ (g, pos), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
      ext ⟨g, pos⟩
      simp only [P, G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨hg, hga⟩
        exact ⟨g, hg, pos, hga, rfl⟩
      · rintro ⟨g', hg', pos', hga', heq⟩
        have h1 : g' = g := congrArg Prod.fst heq
        have h2 : pos' = pos := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨hg', hga'⟩
    rw [hbi, Finset.card_biUnion]
    · have hconst : ∀ g ∈ G,
          ((Finset.univ.filter fun pos : Fin (w + 1) ↦ g pos = a).map
            ⟨fun pos ↦ (g, pos), fun _ _ h ↦ congrArg Prod.snd h⟩).card = W.count a := by
        intro g hg
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [Finset.card_map, ← hg, finTupleToMultiset, Multiset.count_sum']
        simp only [Multiset.count_singleton]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun pos _ ↦ ?_
        by_cases h : g pos = a
        · simp [h]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro g₁ _ g₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩
        rcases hp₂ with ⟨_, _, h2⟩
        exact hne (congrArg Prod.fst h2).symm
  omega

/-- Set of coin indices in `Fin n` that landed `some` in a noisy-ball outcome `ω`. -/
private def activeCoins {m k n : ℕ} (ω : Fin k ⊕ Fin n → Option (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (ω (Sum.inr j)).isSome

/-- Predicate stating that all `k` fixed balls in `ω` are `some` (the support of `bibNoiseRawPMF`).
-/
private def allFixedSome {m k n : ℕ} (ω : Fin k ⊕ Fin n → Option (Fin m)) : Prop :=
  ∀ i : Fin k, (ω (Sum.inl i)).isSome = true

private instance instDecidablePredAllFixedSome {m k n : ℕ} :
    DecidablePred (allFixedSome (m := m) (k := k) (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ : Fin k, _))

private theorem card_bibNoiseToMultiset_of_fixed {m k n : ℕ}
    {ω : Fin k ⊕ Fin n → Option (Fin m)} (hfix : allFixedSome ω) :
    (bibNoiseToMultiset ω).card = k + (activeCoins ω).card := by
  simp only [bibNoiseToMultiset, Fintype.sum_sum_type, Multiset.card_add, Multiset.card_sum]
  congr 1
  · have h1 : ∀ i : Fin k, (optionToMultiset (ω (Sum.inl i))).card = 1 := by
      intro i
      rcases Option.isSome_iff_exists.mp (hfix i) with ⟨a, ha⟩
      simp [ha]
    simp [h1]
  · simp only [activeCoins, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases ω (Sum.inr j) <;> simp

/-- Mass of a noisy-ball outcome `ω`: vanishes off `allFixedSome`, and on `allFixedSome` depends
only on `|activeCoins ω|`. -/
private theorem bibNoiseRawPMF_apply_eq {m k n : ℕ} [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : Fin k ⊕ Fin n → Option (Fin m)) :
    bibNoiseRawPMF m k n p hp0 hp1 ω =
      if allFixedSome ω then
        (ENNReal.ofReal p) ^ (activeCoins ω).card *
        (ENNReal.ofReal (1 - p)) ^ (n - (activeCoins ω).card) *
        ((m : ℝ≥0∞)⁻¹) ^ (k + (activeCoins ω).card)
      else 0 := by
  simp only [bibNoiseRawPMF, Cslib.Probability.PMF.pi_apply, Fintype.prod_sum_type,
    bibNoiseCoordPMF]
  by_cases hfix : allFixedSome ω
  · rw [ite_eq_left hfix]
    have hleft : ∏ i : Fin k,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map some) (ω (Sum.inl i)) =
        ((m : ℝ≥0∞)⁻¹) ^ k := by
      conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases Option.isSome_iff_exists.mp (hfix i) with ⟨a, ha⟩
      rw [ha, Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective (Fin m)),
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [hleft]
    set J := activeCoins ω
    have hsplit : ∏ j : Fin n, optionalUniformPMF (Fin m) p hp0 hp1 (ω (Sum.inr j)) =
        (∏ j ∈ J, optionalUniformPMF (Fin m) p hp0 hp1 (ω (Sum.inr j))) *
        (∏ j ∈ Jᶜ, optionalUniformPMF (Fin m) p hp0 hp1 (ω (Sum.inr j))) := by
      rw [Finset.prod_mul_prod_compl]
    rw [hsplit]
    have hJ : ∏ j ∈ J, optionalUniformPMF (Fin m) p hp0 hp1 (ω (Sum.inr j)) =
        (ENNReal.ofReal p * (m : ℝ≥0∞)⁻¹) ^ J.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have his : (ω (Sum.inr j)).isSome = true := (Finset.mem_filter.mp hj).2
      rcases Option.isSome_iff_exists.mp his with ⟨a, ha⟩
      rw [ha, optionalUniformPMF_some, Fintype.card_fin]
    have hJc : ∏ j ∈ Jᶜ, optionalUniformPMF (Fin m) p hp0 hp1 (ω (Sum.inr j)) =
        (ENNReal.ofReal (1 - p)) ^ (n - J.card) := by
      have hcard : Jᶜ.card = n - J.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnot : ¬ (ω (Sum.inr j)).isSome = true := by
        simpa [J, activeCoins] using hj
      have hnone : ω (Sum.inr j) = none := by
        cases h : ω (Sum.inr j) with
        | none => rfl
        | some a => simp [h] at hnot
      rw [hnone, optionalUniformPMF_none]
    rw [hJ, hJc, mul_pow, pow_add]
    ring
  · rw [ite_eq_right hfix]
    have hex : ∃ i : Fin k, ω (Sum.inl i) = none := by
      unfold allFixedSome at hfix
      push Not at hfix
      rcases hfix with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      cases h : ω (Sum.inl i) with
      | none => rfl
      | some a => simp [h] at hi
    rcases hex with ⟨i, hi⟩
    have h0 : ((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map some) (ω (Sum.inl i)) = 0 := by
      rw [hi, PMF.map_apply]
      simp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]

/-- For any fixed active coin set `J : Finset (Fin n)`, the number of noisy outcomes with
`allFixedSome ω`, `activeCoins ω = J`, and `{a} + bibNoiseToMultiset ω = W` equals the tuple count
for `k + J.card`. -/
private theorem card_noise_outcomes_fixed_coins {m k n : ℕ}
    (J : Finset (Fin n)) (W : Multiset (Fin m)) (a : Fin m) :
    (Finset.univ.filter fun ω : Fin k ⊕ Fin n → Option (Fin m) ↦
        allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W).card =
      (Finset.univ.filter fun f : Fin (k + J.card) → Fin m ↦
        {a} + finTupleToMultiset f = W).card := by
  let eJ : Fin J.card ≃ J := J.orderIsoOfFin rfl |>.toEquiv
  let eIdx : Fin (k + J.card) ≃ Fin k ⊕ J := finSumFinEquiv.symm.trans (Equiv.sumCongr (.refl _) eJ)
  refine Finset.card_bij
    (fun ω hω ↦ fun t : Fin (k + J.card) ↦
      match eIdx t with
      | Sum.inl i => (ω (Sum.inl i)).get ((Finset.mem_filter.mp hω).2.1 i)
      | Sum.inr j =>
        (ω (Sum.inr j.1)).get (by
          have hJ := (Finset.mem_filter.mp hω).2.2.1
          have hj : j.1 ∈ activeCoins ω := hJ.symm ▸ j.2
          exact (Finset.mem_filter.mp hj).2))
    ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have hmult : finTupleToMultiset (fun t : Fin (k + J.card) ↦
        match eIdx t with
        | Sum.inl i => (ω (Sum.inl i)).get (hω.1 i)
        | Sum.inr j =>
          (ω (Sum.inr j.1)).get (by
            have hj : j.1 ∈ activeCoins ω := hω.2.1.symm ▸ j.2
            exact (Finset.mem_filter.mp hj).2)) = bibNoiseToMultiset ω := by
      unfold finTupleToMultiset bibNoiseToMultiset
      rw [← Equiv.sum_comp eIdx.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases Option.isSome_iff_exists.mp (hω.1 i) with ⟨x, hx⟩
        simp [hx]
      · have hJsum : ∑ j : Fin n, optionToMultiset (ω (Sum.inr j)) =
            ∑ j ∈ J, optionToMultiset (ω (Sum.inr j)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
          have hnot : j ∉ activeCoins ω := hω.2.1.symm ▸ hj
          have hnone : ω (Sum.inr j) = none := by
            cases h : ω (Sum.inr j) with
            | none => rfl
            | some x =>
              exfalso
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
          rw [hnone, optionToMultiset_none]
        rw [hJsum, ← Finset.sum_coe_sort J]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjmem : j.1 ∈ activeCoins ω := by rw [hω.2.1]; exact j.2
        have his : (ω (Sum.inr j.1)).isSome = true := (Finset.mem_filter.mp hjmem).2
        rcases Option.isSome_iff_exists.mp his with ⟨x, hx⟩
        simp [hx]
    rw [hmult, hω.2.2]
  · intro ω₁ hω₁ ω₂ hω₂ heq
    have h₁ := (Finset.mem_filter.mp hω₁).2
    have h₂ := (Finset.mem_filter.mp hω₂).2
    funext idx
    cases idx with
    | inl i =>
      have h := congrFun heq (eIdx.symm (Sum.inl i))
      simp only [Equiv.apply_symm_apply] at h
      rcases Option.isSome_iff_exists.mp (h₁.1 i) with ⟨x₁, hx₁⟩
      rcases Option.isSome_iff_exists.mp (h₂.1 i) with ⟨x₂, hx₂⟩
      simp only [hx₁, hx₂, Option.get_some] at h
      rw [hx₁, hx₂, h]
    | inr j =>
      by_cases hj : j ∈ J
      · have h := congrFun heq (eIdx.symm (Sum.inr ⟨j, hj⟩))
        simp only [Equiv.apply_symm_apply] at h
        have hj₁ : j ∈ activeCoins ω₁ := by rw [h₁.2.1]; exact hj
        have hj₂ : j ∈ activeCoins ω₂ := by rw [h₂.2.1]; exact hj
        have his₁ : (ω₁ (Sum.inr j)).isSome = true := (Finset.mem_filter.mp hj₁).2
        have his₂ : (ω₂ (Sum.inr j)).isSome = true := (Finset.mem_filter.mp hj₂).2
        rcases Option.isSome_iff_exists.mp his₁ with ⟨x₁, hx₁⟩
        rcases Option.isSome_iff_exists.mp his₂ with ⟨x₂, hx₂⟩
        simp only [hx₁, hx₂, Option.get_some] at h
        rw [hx₁, hx₂, h]
      · have hnone₁ : ω₁ (Sum.inr j) = none := by
          cases h : ω₁ (Sum.inr j) with
          | none => rfl
          | some x =>
            exfalso
            exact hj (h₁.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
        have hnone₂ : ω₂ (Sum.inr j) = none := by
          cases h : ω₂ (Sum.inr j) with
          | none => rfl
          | some x =>
            exfalso
            exact hj (h₂.2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
        rw [hnone₁, hnone₂]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let ω : Fin k ⊕ Fin n → Option (Fin m) := fun idx ↦
      match idx with
      | Sum.inl i => some (f (eIdx.symm (Sum.inl i)))
      | Sum.inr j => if hj : j ∈ J then some (f (eIdx.symm (Sum.inr ⟨j, hj⟩))) else none
    have hfix : allFixedSome ω := fun i ↦ by simp [ω]
    have hact : activeCoins ω = J := by
      ext j
      simp only [activeCoins, Finset.mem_filter, Finset.mem_univ, true_and, ω]
      by_cases hj : j ∈ J <;> simp [hj]
    have hmult : bibNoiseToMultiset ω = finTupleToMultiset f := by
      unfold finTupleToMultiset bibNoiseToMultiset
      rw [← Equiv.sum_comp eIdx.symm]
      simp only [Fintype.sum_sum_type, ω]
      congr 1
      · simp
      · have hsub : ∑ x : Fin n,
            optionToMultiset (if hj : x ∈ J then some (f (eIdx.symm (Sum.inr ⟨x, hj⟩))) else none) =
            ∑ x ∈ J,
              optionToMultiset
                (if hj : x ∈ J then some (f (eIdx.symm (Sum.inr ⟨x, hj⟩))) else none) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ J) fun x _ hx ↦ ?_
          simp [hx]
        rw [hsub, ← Finset.sum_coe_sort J]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.2]
    refine ⟨ω, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hfix, hact, by rw [hmult, hf]⟩
    · funext t
      cases h : eIdx t with
      | inl i =>
        have ht : t = eIdx.symm (Sum.inl i) := by rw [← h, Equiv.symm_apply_apply]
        simp [ω, ht]
      | inr j =>
        have ht : t = eIdx.symm (Sum.inr j) := by rw [← h, Equiv.symm_apply_apply]
        simp [ω, j.2, ht]

/-- Key symmetry: the probability `(bibNoisePMF.map ({a} + ·)) W` is proportional to `W.count a`
with a proportionality factor independent of `a`. -/
private theorem bibNoisePMF_add_singleton_eq_mul_count {m k n : ℕ} [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W : Multiset (Fin m)) :
    ∃ C : ℝ≥0∞, ∀ a : Fin m,
      (W.card : ℝ≥0∞) * ((bibNoisePMF m k n p hp0 hp1).map fun W₀ ↦ {a} + W₀) W =
        (W.count a : ℝ≥0∞) * C := by
  let coeff (r : ℕ) : ℝ≥0∞ :=
    (ENNReal.ofReal p) ^ r * (ENNReal.ofReal (1 - p)) ^ (n - r) * ((m : ℝ≥0∞)⁻¹) ^ (k + r)
  let Gcard (w : ℕ) : ℕ :=
    (Finset.univ.filter fun g : Fin w → Fin m ↦ finTupleToMultiset g = W).card
  refine ⟨∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ k + J.card + 1 = W.card),
    coeff J.card * (Gcard (k + J.card + 1) : ℝ≥0∞), fun a ↦ ?_⟩
  rw [bibNoisePMF, PMF.map_comp, PMF.map_apply, tsum_fintype]
  have hsum_filter :
      ∑ ω : Fin k ⊕ Fin n → Option (Fin m),
        (if W = ((fun W₀ ↦ {a} + W₀) ∘ bibNoiseToMultiset) ω then
          bibNoiseRawPMF m k n p hp0 hp1 ω else 0) =
      ∑ J : Finset (Fin n),
        ∑ ω ∈ Finset.univ.filter
          (fun ω ↦ allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W),
          bibNoiseRawPMF m k n p hp0 hp1 ω := by
    have hdrop :
        ∑ ω : Fin k ⊕ Fin n → Option (Fin m),
          (if W = ((fun W₀ ↦ {a} + W₀) ∘ bibNoiseToMultiset) ω then
            bibNoiseRawPMF m k n p hp0 hp1 ω else 0) =
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ allFixedSome ω ∧ {a} + bibNoiseToMultiset ω = W),
          bibNoiseRawPMF m k n p hp0 hp1 ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hfix : allFixedSome ω
      · by_cases hW : W = {a} + bibNoiseToMultiset ω
        · rw [Function.comp_apply, ite_eq_left hW, ite_eq_left ⟨hfix, hW.symm⟩]
        · rw [Function.comp_apply, ite_eq_right hW, ite_eq_right fun h ↦ hW h.2.symm]
      · rw [bibNoiseRawPMF_apply_eq, ite_eq_right hfix]
        split_ifs <;> rfl
    rw [hdrop]
    have hbi : (Finset.univ.filter fun ω : Fin k ⊕ Fin n → Option (Fin m) ↦
        allFixedSome ω ∧ {a} + bibNoiseToMultiset ω = W) =
        Finset.univ.biUnion fun J : Finset (Fin n) ↦
          Finset.univ.filter fun ω ↦
            allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨activeCoins ω, h1, rfl, h2⟩, fun ⟨_, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hbi, Finset.sum_biUnion]
    intro J₁ _ J₂ _ hne
    exact Finset.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.2.1.symm.trans (Finset.mem_filter.mp h₂).2.2.1)
  have hsum_congr :
      (∑ ω : Fin k ⊕ Fin n → Option (Fin m),
        @ite ℝ≥0∞ (W = ((fun W₀ ↦ {a} + W₀) ∘ bibNoiseToMultiset) ω) (Classical.propDecidable _)
          (bibNoiseRawPMF m k n p hp0 hp1 ω) 0) =
      ∑ J : Finset (Fin n),
        ∑ ω ∈ Finset.univ.filter
          (fun ω ↦ allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W),
          bibNoiseRawPMF m k n p hp0 hp1 ω := by
    convert hsum_filter using 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> rfl
  rw [hsum_congr, Finset.mul_sum, Finset.mul_sum]
  have hrestrict :
      ∑ J : Finset (Fin n),
        (W.card : ℝ≥0∞) *
          ∑ ω ∈ Finset.univ.filter
            (fun ω ↦ allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W),
            bibNoiseRawPMF m k n p hp0 hp1 ω =
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ k + J.card + 1 = W.card),
        (W.card : ℝ≥0∞) *
          ∑ ω ∈ Finset.univ.filter
            (fun ω ↦ allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W),
            bibNoiseRawPMF m k n p hp0 hp1 ω := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hJ ↦ ?_
    have hneq : k + J.card + 1 ≠ W.card := by simpa using hJ
    have hempty : (Finset.univ.filter fun ω : Fin k ⊕ Fin n → Option (Fin m) ↦
        allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ω _ ⟨hfix, hact, hW⟩
      have hcard := congrArg Multiset.card hW
      simp only [Multiset.card_add, Multiset.card_singleton,
        card_bibNoiseToMultiset_of_fixed hfix, hact] at hcard
      omega
    rw [hempty, Finset.sum_empty, mul_zero]
  rw [hrestrict]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJcard : k + J.card + 1 = W.card := (Finset.mem_filter.mp hJ).2
  have hinner :
      ∑ ω ∈ Finset.univ.filter
        (fun ω ↦ allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W),
        bibNoiseRawPMF m k n p hp0 hp1 ω =
      coeff J.card *
        ((Finset.univ.filter fun f : Fin (k + J.card) → Fin m ↦
          {a} + finTupleToMultiset f = W).card : ℝ≥0∞) := by
    have hcongr :
        ∑ ω ∈ Finset.univ.filter
          (fun ω : Fin k ⊕ Fin n → Option (Fin m) ↦
            allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W),
          bibNoiseRawPMF m k n p hp0 hp1 ω =
        ∑ _ω ∈ Finset.univ.filter
          (fun ω : Fin k ⊕ Fin n → Option (Fin m) ↦
            allFixedSome ω ∧ activeCoins ω = J ∧ {a} + bibNoiseToMultiset ω = W),
          coeff J.card := by
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hω' := (Finset.mem_filter.mp hω).2
      rw [bibNoiseRawPMF_apply_eq, ite_eq_left hω'.1, hω'.2.1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm, card_noise_outcomes_fixed_coins]
  rw [hinner, ← hJcard]
  have hdc := card_tuples_add_singleton (k + J.card) W a
  have hdcE : ((k + J.card + 1 : ℕ) : ℝ≥0∞) *
      ((Finset.univ.filter fun f : Fin (k + J.card) → Fin m ↦
        {a} + finTupleToMultiset f = W).card : ℝ≥0∞) =
      (W.count a : ℝ≥0∞) * (Gcard (k + J.card + 1) : ℝ≥0∞) := by
    exact_mod_cast hdc
  calc ((k + J.card + 1 : ℕ) : ℝ≥0∞) *
        (coeff J.card *
          ((Finset.univ.filter fun f : Fin (k + J.card) → Fin m ↦
            {a} + finTupleToMultiset f = W).card : ℝ≥0∞))
      = coeff J.card * (((k + J.card + 1 : ℕ) : ℝ≥0∞) *
          ((Finset.univ.filter fun f : Fin (k + J.card) → Fin m ↦
            {a} + finTupleToMultiset f = W).card : ℝ≥0∞)) := by ring
    _ = coeff J.card * ((W.count a : ℝ≥0∞) * (Gcard (k + J.card + 1) : ℝ≥0∞)) := by rw [hdcE]
    _ = (W.count a : ℝ≥0∞) * (coeff J.card * (Gcard (k + J.card + 1) : ℝ≥0∞)) := by ring

/-- Exact mass-count symmetry for `M^BIB` (`main.tex:196-204`): for any two size-`s` subsets
`S, S'` and any multiset `W`,
`M^BIB(S)(W) * (∑_{i ∈ S'} w_i) = M^BIB(S')(W) * (∑_{i ∈ S} w_i)`. -/
theorem bibMechanism_ratio_identity {m s k n : ℕ} [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s)
    (S S' : {S : Finset (Fin m) // S.card = s}) (W : Multiset (Fin m)) :
    bibMechanism m s k n p hp0 hp1 hs S W * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) =
      bibMechanism m s k n p hp0 hp1 hs S' W * ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos W.card with hW0 | hWpos
  · have hW : W = 0 := Multiset.card_eq_zero.mp hW0
    subst hW
    simp
  · obtain ⟨C, hC⟩ := bibNoisePMF_add_singleton_eq_mul_count (k := k) (n := n) p hp0 hp1 W
    have hformula : ∀ T : {T : Finset (Fin m) // T.card = s},
        (W.card : ℝ≥0∞) * (s : ℝ≥0∞) * bibMechanism m s k n p hp0 hp1 hs T W =
          ((∑ i ∈ T.1, W.count i : ℕ) : ℝ≥0∞) * C := by
      intro T
      have hne : T.1.Nonempty := Finset.card_pos.mp (by rw [T.2]; exact hs)
      simp only [bibMechanism, PMF.bind_apply, Cslib.Probability.PMF.uniformOfFinset_apply, T.2]
      rw [tsum_fintype]
      have hite : ∀ a : Fin m,
          (if a ∈ T.1 then (s : ℝ≥0∞)⁻¹ else 0) *
            ((bibNoisePMF m k n p hp0 hp1).map fun W₀ ↦ {a} + W₀) W =
          if a ∈ T.1 then (s : ℝ≥0∞)⁻¹ *
            ((bibNoisePMF m k n p hp0 hp1).map fun W₀ ↦ {a} + W₀) W else 0 := by
        intro a; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      have hs0 : (s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      have hs_top : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s
      calc (W.card : ℝ≥0∞) * (s : ℝ≥0∞) *
            ((s : ℝ≥0∞)⁻¹ * ∑ a ∈ T.1, ((bibNoisePMF m k n p hp0 hp1).map ({a} + ·)) W)
          = (W.card : ℝ≥0∞) * ((s : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹) *
              ∑ a ∈ T.1, ((bibNoisePMF m k n p hp0 hp1).map ({a} + ·)) W := by ring
        _ = ∑ a ∈ T.1, (W.card : ℝ≥0∞) * ((bibNoisePMF m k n p hp0 hp1).map ({a} + ·)) W := by
            rw [ENNReal.mul_inv_cancel hs0 hs_top, mul_one, Finset.mul_sum]
        _ = ∑ a ∈ T.1, (W.count a : ℝ≥0∞) * C := Finset.sum_congr rfl fun a _ ↦ hC a
        _ = ((∑ a ∈ T.1, W.count a : ℕ) : ℝ≥0∞) * C := by
            rw [← Finset.sum_mul, Nat.cast_sum]
    have hmul :
        (W.card : ℝ≥0∞) * (s : ℝ≥0∞) *
          (bibMechanism m s k n p hp0 hp1 hs S W * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞)) =
        (W.card : ℝ≥0∞) * (s : ℝ≥0∞) *
          (bibMechanism m s k n p hp0 hp1 hs S' W * ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞)) := by
      calc (W.card : ℝ≥0∞) * (s : ℝ≥0∞) *
            (bibMechanism m s k n p hp0 hp1 hs S W * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞))
          = ((W.card : ℝ≥0∞) * (s : ℝ≥0∞) * bibMechanism m s k n p hp0 hp1 hs S W) *
              ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) := by ring
        _ = (((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞) * C) *
              ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) := by rw [hformula S]
        _ = (((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) * C) *
              ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞) := by ring
        _ = ((W.card : ℝ≥0∞) * (s : ℝ≥0∞) * bibMechanism m s k n p hp0 hp1 hs S' W) *
              ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞) := by rw [hformula S']
        _ = (W.card : ℝ≥0∞) * (s : ℝ≥0∞) *
              (bibMechanism m s k n p hp0 hp1 hs S' W *
                ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞)) := by ring
    have hfac0 : (W.card : ℝ≥0∞) * (s : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hWpos.ne') (Nat.cast_ne_zero.mpr hs.ne')
    have hfac_top : (W.card : ℝ≥0∞) * (s : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
    exact (ENNReal.mul_right_inj hfac0 hfac_top).mp hmul

/-! ### Elementary exponential inequalities for `0 < ε ≤ 3` -/

/-- For `0 < ε`, `1 + ε / 3 + ε² / 18 ≤ exp (ε / 3)` (`main.tex:216`). -/
private theorem one_add_div_three_add_sq_le_exp {ε : ℝ} (hε : 0 < ε) :
    1 + ε / 3 + ε ^ 2 / 18 ≤ Real.exp (ε / 3) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ ε / 3 by positivity) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- For `0 < ε ≤ 3`, `exp (-ε / 2) < 1 - ε / 4` (`main.tex:216`). -/
private theorem exp_neg_half_lt_one_sub_quarter {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3) :
    Real.exp (-ε / 2) < 1 - ε / 4 := by
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp_half : Real.exp (-3 / 2 : ℝ) < 1 / 4 := by
    have hpos : 0 < Real.exp (-3 / 2 : ℝ) := Real.exp_pos _
    have hsq : (Real.exp (-3 / 2 : ℝ)) ^ 2 = (Real.exp 3)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      norm_num
    have hinv : (Real.exp 3)⁻¹ < 1 / 16 := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 3)]
      linarith
    nlinarith
  set t : ℝ := ε / 3
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-3 / 2 : ℝ))
    (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : t * (-3 / 2 : ℝ) = -ε / 2 := by
    dsimp only [t]; ring
  rw [harg] at hconv
  have h1 : 1 - t + t * Real.exp (-3 / 2 : ℝ) < 1 - t + t * (1 / 4 : ℝ) := by
    nlinarith
  have h2 : 1 - t + t * (1 / 4 : ℝ) = 1 - ε / 4 := by
    dsimp only [t]; ring
  linarith

/-! ### Theorem 2.1 (`thm:bibdp`): Differential privacy of `M^BIB` -/

/-- Score function counting whether an optional noisy ball lands in `S`. -/
private def bibScore {m : ℕ} (S : Finset (Fin m)) : Option (Fin m) → ℝ
  | none => 0
  | some a => if a ∈ S then 1 else 0

private theorem bibScore_mem_Icc {m : ℕ} (S : Finset (Fin m)) (o : Option (Fin m)) :
    bibScore S o ∈ Set.Icc (0 : ℝ) 1 := by
  cases o with
  | none => simp [bibScore]
  | some a => dsimp [bibScore]; split_ifs <;> norm_num

private theorem sum_bibScore_eq_count {m k n : ℕ} (S : Finset (Fin m))
    (ω : Fin k ⊕ Fin n → Option (Fin m)) :
    ∑ idx : Fin k ⊕ Fin n, bibScore S (ω idx) =
      ((∑ i ∈ S, (bibNoiseToMultiset ω).count i : ℕ) : ℝ) := by
  simp only [bibNoiseToMultiset, Multiset.count_sum', Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  cases h : ω idx with
  | none => simp [bibScore]
  | some x =>
    simp only [bibScore, optionToMultiset_some, Multiset.count_singleton]
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx]

private theorem mean_bibScore {m k n : ℕ} [NeZero m]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin m)) :
    ∑ idx : Fin k ⊕ Fin n,
        ∑ o : Option (Fin m),
          (bibNoiseCoordPMF m k n p hp0 hp1 idx o).toReal * bibScore S o =
      ((k : ℝ) + (n : ℝ) * p) * ((S.card : ℝ) / (m : ℝ)) := by
  rw [Fintype.sum_sum_type]
  have hleft :
      ∑ _i : Fin k, ∑ o : Option (Fin m),
        (((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map some) o).toReal * bibScore S o =
      (k : ℝ) * ((S.card : ℝ) / (m : ℝ)) := by
    have hinner : ∑ o : Option (Fin m),
        (((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map some) o).toReal * bibScore S o =
        (S.card : ℝ) / (m : ℝ) := by
      rw [Fintype.sum_option]
      simp only [bibScore, mul_zero, zero_add]
      have hsome : ∀ a : Fin m,
          (((Cslib.Probability.PMF.uniformOfFintype (Fin m)).map some) (some a)).toReal =
            ((m : ℝ)⁻¹) := by
        intro a
        rw [Cslib.Probability.PMF.map_apply_of_injective _ (Option.some_injective (Fin m)),
          Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      simp_rw [hsome, ← Finset.mul_sum]
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hright :
      ∑ _j : Fin n, ∑ o : Option (Fin m),
        (optionalUniformPMF (Fin m) p hp0 hp1 o).toReal * bibScore S o =
      (n : ℝ) * p * ((S.card : ℝ) / (m : ℝ)) := by
    have hinner : ∑ o : Option (Fin m),
        (optionalUniformPMF (Fin m) p hp0 hp1 o).toReal * bibScore S o =
        p * ((S.card : ℝ) / (m : ℝ)) := by
      rw [sum_optionalUniformPMF_toReal_mul p hp0 hp1 _ rfl]
      simp only [bibScore, Fintype.card_fin, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      ring
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [bibNoiseCoordPMF]
  rw [hleft, hright]
  ring

/-- **Theorem 2.1 (`thm:bibdp`, `main.tex:176-179`)**:
For any `0 < ε ≤ 3` and `0 < δ < 1`, the balls-into-bins mechanism `M^BIB(m, s, k, n, p)` is
`(ε, δ)`-differentially private whenever `k + n p ≥ (32 ln(2 / δ) / ε²) (m / s)`. -/
theorem bibMechanism_differentiallyPrivate {m s k n : ℕ} [NeZero m]
    {p ε δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s)
    (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hnoise : (32 * Real.log (2 / δ) / ε ^ 2) * ((m : ℝ) / (s : ℝ)) ≤ (k : ℝ) + (n : ℝ) * p) :
    Cslib.Privacy.DifferentiallyPrivate (BibAdjacent (m := m) (s := s))
      (bibMechanism m s k n p hp0 hp1 hs) ε (ENNReal.ofReal δ) := by
  classical
  refine differentiallyPrivate_of_privacyLoss_tail fun S S' _ ↦ ?_
  set M := bibMechanism m s k n p hp0 hp1 hs
  set E : Set (Multiset (Fin m)) :=
    {W | ENNReal.ofReal (Real.exp ε) * M S' W < M S W}
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  set μ : ℝ := ((k : ℝ) + (n : ℝ) * p) * ((s : ℝ) / (m : ℝ))
  have hμ_ge : 32 * Real.log (2 / δ) / ε ^ 2 ≤ μ := by
    have hmul := mul_le_mul_of_nonneg_right hnoise (div_nonneg hs_pos.le hm_pos.le)
    calc 32 * Real.log (2 / δ) / ε ^ 2
        = (32 * Real.log (2 / δ) / ε ^ 2) * ((m : ℝ) / (s : ℝ)) * ((s : ℝ) / (m : ℝ)) := by
          field_simp [hm_pos.ne', hs_pos.ne']
      _ ≤ μ := hmul
  have hlog2_lt : Real.log 2 < Real.log (2 / δ) := by
    apply Real.log_lt_log (by norm_num)
    exact (lt_div_iff₀ hδ0).mpr (by linarith)
  have hlog_pos : 0 < Real.log (2 / δ) := lt_trans (Real.log_pos (by norm_num)) hlog2_lt
  have hμ_gt18 : 18 / ε ^ 2 < μ := by
    have h32 : (18 : ℝ) < 32 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : 18 / ε ^ 2 < 32 * Real.log (2 / δ) / ε ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    exact lt_of_lt_of_le h1 hμ_ge
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ_gt18
  set Bad₁ : Set (Fin k ⊕ Fin n → Option (Fin m)) :=
    {ω | (1 + ε / 3) * μ ≤ ∑ idx, bibScore S.1 (ω idx)}
  set Bad₂ : Set (Fin k ⊕ Fin n → Option (Fin m)) :=
    {ω | ∑ idx, bibScore S'.1 (ω idx) ≤ (1 - ε / 4) * μ}
  -- Step 1: On the complement of `Bad₁ ∪ Bad₂`, adding any real ball `x ∈ S` lands outside `E`.
  have hgood : ∀ x ∈ S.1, ∀ ω, ω ∉ Bad₁ → ω ∉ Bad₂ → ({x} + bibNoiseToMultiset ω) ∉ E := by
    intro x hx ω h1 h2 hE
    simp only [Bad₁, Bad₂, Set.mem_ofPred_eq, not_le] at h1 h2
    rw [sum_bibScore_eq_count] at h1 h2
    set W : Multiset (Fin m) := {x} + bibNoiseToMultiset ω
    set X₁ : ℝ := ((∑ i ∈ S.1, (bibNoiseToMultiset ω).count i : ℕ) : ℝ)
    set X₂ : ℝ := ((∑ i ∈ S'.1, (bibNoiseToMultiset ω).count i : ℕ) : ℝ)
    have hWS : ((∑ i ∈ S.1, W.count i : ℕ) : ℝ) = 1 + X₁ := by
      have hnat : ∑ i ∈ S.1, W.count i = 1 + ∑ i ∈ S.1, (bibNoiseToMultiset ω).count i := by
        simp only [W, Multiset.count_add, Finset.sum_add_distrib, Multiset.count_singleton]
        rw [Finset.sum_ite_eq' S.1 x, ite_eq_left hx]
      rw [hnat, Nat.cast_add, Nat.cast_one]
    have hWS' : X₂ ≤ ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ) := by
      have hnat : ∑ i ∈ S'.1, (bibNoiseToMultiset ω).count i ≤ ∑ i ∈ S'.1, W.count i :=
        Finset.sum_le_sum fun i _ ↦ by
          simp only [W, Multiset.count_add]
          exact Nat.le_add_left _ _
      exact Nat.cast_le.mpr hnat
    have hq_pos : 0 < 1 - ε / 4 := by linarith
    have hX₂_pos : 0 < X₂ := lt_trans (mul_pos hq_pos hμ_pos) h2
    have hWS'_pos : 0 < ∑ i ∈ S'.1, W.count i := by
      have : (0 : ℝ) < ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ) := lt_of_lt_of_le hX₂_pos hWS'
      exact_mod_cast this
    have hratio_real : ((∑ i ∈ S.1, W.count i : ℕ) : ℝ) <
        Real.exp ε * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ) := by
      have h1_lt : 1 + X₁ < Real.exp (ε / 3) * μ := by
        have h1μ : (1 : ℝ) < (ε ^ 2 / 18) * μ := by
          have := mul_lt_mul_of_pos_right hμ_gt18 (show 0 < ε ^ 2 / 18 by positivity)
          have hsimp : 18 / ε ^ 2 * (ε ^ 2 / 18) = 1 := by field_simp [hε0.ne']
          linarith
        have hexp1 := one_add_div_three_add_sq_le_exp hε0
        nlinarith
      have h2_lt : Real.exp (ε / 3) * μ < Real.exp ε * X₂ := by
        have hexp2 := exp_neg_half_lt_one_sub_quarter hε0 hε3
        have hmul_exp : Real.exp ε * Real.exp (-ε / 2) = Real.exp (ε / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hhalf : Real.exp (ε / 3) ≤ Real.exp (ε / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hprod : Real.exp (ε / 2) < Real.exp ε * (1 - ε / 4) := by
          rw [← hmul_exp]
          exact mul_lt_mul_of_pos_left hexp2 (Real.exp_pos ε)
        have hX₂_mul : Real.exp ε * ((1 - ε / 4) * μ) < Real.exp ε * X₂ :=
          mul_lt_mul_of_pos_left h2 (Real.exp_pos ε)
        nlinarith
      have hle_S' : Real.exp ε * X₂ ≤ Real.exp ε * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hWS' (Real.exp_pos ε).le
      linarith
    have hE' : ENNReal.ofReal (Real.exp ε) * M S' W < M S W := hE
    have hsym := bibMechanism_ratio_identity (k := k) (n := n) p hp0 hp1 hs S S' W
    have hcS'_pos : (0 : ℝ≥0∞) < ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) :=
      Nat.cast_pos.mpr hWS'_pos
    have hcS'_ne_top : ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hratio_enn : ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp ε) * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) := by
      have h1 : ENNReal.ofReal ((∑ i ∈ S.1, W.count i : ℕ) : ℝ) ≤
          ENNReal.ofReal (Real.exp ε * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ)) :=
        ENNReal.ofReal_le_ofReal hratio_real.le
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Real.exp_pos ε).le,
        ENNReal.ofReal_natCast] at h1
      exact h1
    have hmul_lt : ENNReal.ofReal (Real.exp ε) * M S' W *
          ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) <
        M S W * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) := by
      rw [mul_comm (ENNReal.ofReal (Real.exp ε) * M S' W), mul_comm (M S W)]
      exact ENNReal.mul_lt_mul_right hcS'_pos.ne' hcS'_ne_top hE'
    have hsym' : M S W * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) =
        M S' W * ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞) := hsym
    have hle : M S' W * ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp ε) * M S' W * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) := by
      calc M S' W * ((∑ i ∈ S.1, W.count i : ℕ) : ℝ≥0∞)
          ≤ M S' W * (ENNReal.ofReal (Real.exp ε) * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞)) :=
            mul_le_mul_of_nonneg_left hratio_enn zero_le
        _ = ENNReal.ofReal (Real.exp ε) * M S' W * ((∑ i ∈ S'.1, W.count i : ℕ) : ℝ≥0∞) := by
            ring
    exact not_lt_of_ge hle (hsym' ▸ hmul_lt)
  -- Step 2: Bound `(M S).toOuterMeasure E` by `(bibNoiseRawPMF).toOuterMeasure (Bad₁ ∪ Bad₂)`.
  have hmeas_le : (M S).toOuterMeasure E ≤
      (bibNoiseRawPMF m k n p hp0 hp1).toOuterMeasure (Bad₁ ∪ Bad₂) := by
    have hne : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2]; exact hs)
    have hbind : (M S).toOuterMeasure E =
        ∑' x : Fin m, (Cslib.Probability.PMF.uniformOfFinset S.1 hne) x *
          ((bibNoiseRawPMF m k n p hp0 hp1).map fun ω ↦ {x} + bibNoiseToMultiset ω).toOuterMeasure
            E := by
      simp only [M, bibMechanism, bibNoisePMF, PMF.map_comp, PMF.toOuterMeasure_bind_apply]
      rfl
    rw [hbind]
    calc ∑' x : Fin m, (Cslib.Probability.PMF.uniformOfFinset S.1 hne) x *
            ((bibNoiseRawPMF m k n p hp0 hp1).map fun ω ↦ {x} + bibNoiseToMultiset ω).toOuterMeasure
              E
        ≤ ∑' x : Fin m, (Cslib.Probability.PMF.uniformOfFinset S.1 hne) x *
            (bibNoiseRawPMF m k n p hp0 hp1).toOuterMeasure (Bad₁ ∪ Bad₂) := by
          refine tsum_le_tsum fun x ↦ ?_
          by_cases hx : x ∈ S.1
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [PMF.toOuterMeasure_map_apply]
            refine MeasureTheory.measure_mono fun ω hω ↦ ?_
            by_contra hnot
            rw [Set.mem_union, not_or] at hnot
            exact hgood x hx ω hnot.1 hnot.2 hω
          · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx]
      _ = (bibNoiseRawPMF m k n p hp0 hp1).toOuterMeasure (Bad₁ ∪ Bad₂) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  -- Step 3: Apply multiplicative Chernoff bounds to `Bad₁` and `Bad₂`.
  have hmeanS : ∑ idx : Fin k ⊕ Fin n, ∑ o : Option (Fin m),
      (bibNoiseCoordPMF m k n p hp0 hp1 idx o).toReal * bibScore S.1 o = μ := by
    rw [mean_bibScore, S.2]
  have hmeanS' : ∑ idx : Fin k ⊕ Fin n, ∑ o : Option (Fin m),
      (bibNoiseCoordPMF m k n p hp0 hp1 idx o).toReal * bibScore S'.1 o = μ := by
    rw [mean_bibScore, S'.2]
  have hBad₁ : ((bibNoiseRawPMF m k n p hp0 hp1).toOuterMeasure Bad₁).toReal < δ / 2 := by
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
      (bibNoiseCoordPMF m k n p hp0 hp1) (fun _ o ↦ bibScore S.1 o)
      (fun _ o _ ↦ bibScore_mem_Icc S.1 o) (μ := μ) (δ := ε / 3)
      hmeanS.le (by positivity) (by linarith)
    refine hch.trans_lt ?_
    have hexp_eq : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [← hexp_eq, Real.exp_lt_exp]
    have h1 : (ε / 3) ^ 2 * μ / 3 = ε ^ 2 * μ / 27 := by ring
    have h2 : 32 * Real.log (2 / δ) ≤ ε ^ 2 * μ := by
      have := mul_le_mul_of_nonneg_left hμ_ge (show 0 ≤ ε ^ 2 by positivity)
      have hsimp : ε ^ 2 * (32 * Real.log (2 / δ) / ε ^ 2) = 32 * Real.log (2 / δ) := by
        field_simp [hε0.ne']
      linarith
    linarith
  have hBad₂ : ((bibNoiseRawPMF m k n p hp0 hp1).toOuterMeasure Bad₂).toReal ≤ δ / 2 := by
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (bibNoiseCoordPMF m k n p hp0 hp1) (fun _ o ↦ bibScore S'.1 o)
      (fun _ o _ ↦ bibScore_mem_Icc S'.1 o) (μ := μ) (δ := ε / 4)
      hmeanS'.ge (by positivity)
    refine hch.trans ?_
    have hexp_eq : Real.exp (-Real.log (2 / δ)) = δ / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [← hexp_eq, Real.exp_le_exp]
    have h1 : (ε / 4) ^ 2 * μ / 2 = ε ^ 2 * μ / 32 := by ring
    have h2 : 32 * Real.log (2 / δ) ≤ ε ^ 2 * μ := by
      have := mul_le_mul_of_nonneg_left hμ_ge (show 0 ≤ ε ^ 2 by positivity)
      have hsimp : ε ^ 2 * (32 * Real.log (2 / δ) / ε ^ 2) = 32 * Real.log (2 / δ) := by
        field_simp [hε0.ne']
      linarith
    linarith
  have hunion_real :
      ((bibNoiseRawPMF m k n p hp0 hp1).toOuterMeasure (Bad₁ ∪ Bad₂)).toReal ≤ δ := by
    have hle := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := (bibNoiseRawPMF m k n p hp0 hp1).toOuterMeasure)
        Bad₁ Bad₂)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    linarith
  refine hmeas_le.trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hδ0.le]
  exact hunion_real

/-- Unconditional version of Theorem 2.1 for any pair of size-`s` subsets (including `S = S'`),
convenient for reductions where adjacent user inputs may map to identical or distinct sets. -/
theorem bibMechanism_differentiallyPrivate_all {m s k n : ℕ} [NeZero m]
    {p ε δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s)
    (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hnoise : (32 * Real.log (2 / δ) / ε ^ 2) * ((m : ℝ) / (s : ℝ)) ≤ (k : ℝ) + (n : ℝ) * p) :
    Cslib.Privacy.DifferentiallyPrivate (fun _ _ : {S : Finset (Fin m) // S.card = s} ↦ True)
      (bibMechanism m s k n p hp0 hp1 hs) ε (ENNReal.ofReal δ) := by
  intro S S' _ E
  by_cases hEq : S = S'
  · subst hEq
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
    calc (bibMechanism m s k n p hp0 hp1 hs S).toOuterMeasure E
        = 1 * (bibMechanism m s k n p hp0 hp1 hs S).toOuterMeasure E := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) *
            (bibMechanism m s k n p hp0 hp1 hs S).toOuterMeasure E := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) *
            (bibMechanism m s k n p hp0 hp1 hs S).toOuterMeasure E + ENNReal.ofReal δ :=
          le_self_add
  · exact bibMechanism_differentiallyPrivate hp0 hp1 hs hε0 hε3 hδ0 hδ1 hnoise hEq E

end Papers.arxiv_2111_06833
