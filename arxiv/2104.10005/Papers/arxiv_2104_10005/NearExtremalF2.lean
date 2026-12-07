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
# Near-Extremal `7 / 64` Analysis: Appendix B (Family `F₂(10⁻⁹)`)

This module formalizes Appendix B of `arXiv:2104.10005v4` under standard Lean
axioms, proving Proposition B.1: every normalized weight vector in
`F₂(10⁻⁹)` satisfies `Pr[X ≥ 1] ≥ 7 / 64`, modulo the single DP grid-bound hypothesis
`D(0.51, 1.01) ≥ 1 / 16` (`hD51`):

- **Length projections for `F₂`**: `InFamilyF2.two_le_length`, `InFamilyF2.three_le_length`.
- **Anti-concentration and tail lemmas**: `lemma_ess1`, `lemma_ess2_of_D`, `cor_f2_startfrom`.
- **Structural claims for `F₂(10⁻⁹)`**: `claim_f2_a3_gt`, `claim_f2_toomanysmall`,
  `claim_f2_veryclose`, `claim_f2_k_lt_12`, `claim_f2_k_lt_8`, `claim_f2_k_ge_7`.
- **Main Appendix B proposition**: `prop_secondpart_of_D`.

## Source correspondence

- `editedarxivjune.tex`:
  - Appendix B, Proposition B.1 (`lines 1570–1572, 1751–1757`): `prop_secondpart_of_D`.
  - Appendix B, Lemma B.2 (`lines 1604–1632`): `lemma_ess1`.
  - Appendix B, Lemma B.3 (`lines 1634–1640`): `lemma_ess2_of_D`.
  - Appendix B, Corollary B.4 (`lines 1647–1670`): `cor_f2_startfrom`.
  - Appendix B, Claim B.5 (`a₃ > 14 δ`, `lines 1676–1702`): `claim_f2_a3_gt`.
  - Appendix B, Claim B.6 (`lines 1706–1712`): `claim_f2_toomanysmall`.
  - Appendix B, Claim B.7 (`lines 1714–1720`): `claim_f2_veryclose`,
    `inFamilyF2_boundary_eq_two_delta`.
  - Appendix B, Claims B.8–B.10 (`k < 12`, `k < 8`, `k ≥ 7`, `lines 1722–1747`):
    `claim_f2_k_lt_12`, `claim_f2_k_lt_8`, `claim_f2_k_ge_7`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Length Projections for `InFamilyF2` -/

/-- Any weight vector in `F₂(δ)` has length at least `2`. -/
theorem InFamilyF2.two_le_length {δ : ℝ} {n : ℕ} {a : Fin n → ℝ} (h : InFamilyF2 δ a) :
    2 ≤ n := ((inFamilyF2_iff δ a).mp h).1

/-- Any weight vector in `F₂(δ)` has length at least `3` (since `a₀ + a₁ < 1` forces
`a₀² + a₁² < 1`). -/
theorem InFamilyF2.three_le_length {δ : ℝ} {n : ℕ} {a : Fin n → ℝ} (h : InFamilyF2 δ a) :
    3 ≤ n := by
  rcases (inFamilyF2_iff δ a).mp h with ⟨h2, ha, hsum, _, _⟩
  by_contra hlt; obtain rfl : n = 2 := by omega
  have hsq := ha.sum_sq; rw [Fin.sum_univ_two] at hsq
  change a 0 + a 1 < 1 at hsum; nlinarith [ha.pos 0, ha.pos 1]

/-! ### Private Helpers: Binomial-Mixture Anti-Concentration and `F₂` Plumbing -/

private noncomputable def centralBinomProb (t : ℕ) : ℝ :=
  (Nat.choose t (t / 2) : ℝ) / 2 ^ t

private theorem centralBinomProb_antitone : Antitone centralBinomProb := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  unfold centralBinomProb
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]
    have h1 : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
      simpa [show 2 * k - k = k by omega] using Nat.choose_succ_right_eq (2 * k) k
    have hcast : ((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ) =
        (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast (show (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k
        by rw [← Nat.choose_symm_of_eq_add (by omega : 2 * k + 1 = (k + 1) + k),
          Nat.choose_succ_succ (2 * k) k]; linarith)
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc0 : (0 : ℝ) ≤ Nat.choose (2 * k) k := Nat.cast_nonneg _
    have h2p : (0 : ℝ) < 2 ^ (2 * k) := by positivity
    nlinarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    have hcast : (Nat.choose (2 * k + 1 + 1) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
      exact_mod_cast (show Nat.choose (2 * k + 1 + 1) (k + 1) = 2 * Nat.choose (2 * k + 1) k by
        rw [Nat.choose_succ_succ (2 * k + 1) k,
          Nat.choose_symm_of_eq_add (by omega : 2 * k + 1 = k + (k + 1))]; ring)
    rw [hcast, pow_succ]
    exact le_of_eq (by field_simp [show (2 : ℝ) ^ (2 * k + 1) ≠ 0 by positivity])

private theorem sum_pattern_antitone_le :
    ∀ {M : ℕ} (f : ℕ → ℝ) (_hf : Antitone f) (p : Fin M → ℝ)
      (_hp0 : ∀ r, (1 / 2 : ℝ) ≤ p r) (_hp1 : ∀ r, p r ≤ 1),
      ∑ g : Fin M → Bool, f (Finset.univ.filter fun r : Fin M ↦ g r = true).card *
          ∏ r : Fin M, (if g r then p r else 1 - p r) ≤
        ((1 / 2 : ℝ) ^ M) * ∑ t ∈ Finset.range (M + 1), (Nat.choose M t : ℝ) * f t
  | 0, f, _, _, _, _ => by simp
  | M + 1, f, hf, p, hp0, hp1 => by
      let e : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
        ⟨fun ⟨b, g'⟩ ↦ Fin.cons b g', fun g ↦ (g 0, Fin.tail g), fun ⟨_, _⟩ ↦ by ext <;> simp,
          fun g ↦ by ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i⟩
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have hcard_cons (b : Bool) (g' : Fin M → Bool) :
          (Finset.univ.filter fun r : Fin (M + 1) ↦
              (Fin.cons b g' : Fin (M + 1) → Bool) r = true).card =
            (if b then 1 else 0) + (Finset.univ.filter fun r : Fin M ↦ g' r = true).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp [Fin.cons_zero, Fin.cons_succ]
      have hprod_cons (b : Bool) (g' : Fin M → Bool) :
          (∏ r : Fin (M + 1), if (Fin.cons b g' : Fin (M + 1) → Bool) r then p r else 1 - p r) =
            (if b then p 0 else 1 - p 0) * ∏ r : Fin M,
              if g' r then p r.succ else 1 - p r.succ := by
        rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
      simp only [e, Equiv.coe_fn_mk, hcard_cons, hprod_cons, ↓reduceIte, Bool.false_eq_true,
        zero_add, add_comm 1]
      set P : (Fin M → Bool) → ℝ := fun g' ↦ ∏ r : Fin M, if g' r then p r.succ else 1 - p r.succ
      set A := ∑ g' : Fin M → Bool,
        f ((Finset.univ.filter fun r : Fin M ↦ g' r = true).card + 1) * P g'
      set B := ∑ g' : Fin M → Bool, f (Finset.univ.filter fun r : Fin M ↦ g' r = true).card * P g'
      rw [show (∑ x : Fin M → Bool, f ((Finset.univ.filter fun r : Fin M ↦ x r = true).card + 1) *
            (p 0 * P x)) = p 0 * A by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (∑ x : Fin M → Bool, f (Finset.univ.filter fun r : Fin M ↦ x r = true).card *
            ((1 - p 0) * P x)) = (1 - p 0) * B by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hAB : A ≤ B := Finset.sum_le_sum fun g' _ ↦
        mul_le_mul_of_nonneg_right (hf (Nat.le_succ _)) (Finset.prod_nonneg fun r _ ↦ by
          by_cases h : g' r <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;>
            linarith [hp0 r.succ, hp1 r.succ])
      have hA_le := sum_pattern_antitone_le (fun t ↦ f (t + 1))
        (fun _ _ h ↦ hf (Nat.succ_le_succ h)) (fun r ↦ p r.succ)
        (fun r ↦ hp0 r.succ) (fun r ↦ hp1 r.succ)
      have hB_le := sum_pattern_antitone_le f hf (fun r ↦ p r.succ)
        (fun r ↦ hp0 r.succ) (fun r ↦ hp1 r.succ)
      have hpascal : (∑ t ∈ Finset.range (M + 1), (Nat.choose M t : ℝ) * f (t + 1)) +
          (∑ t ∈ Finset.range (M + 1), (Nat.choose M t : ℝ) * f t) =
          ∑ t ∈ Finset.range (M + 2), (Nat.choose (M + 1) t : ℝ) * f t := by
        rw [Finset.sum_range_succ' (fun t ↦ (Nat.choose (M + 1) t : ℝ) * f t) (M + 1),
          Finset.sum_range_succ' (fun t ↦ (Nat.choose M t : ℝ) * f t) M,
          Finset.sum_range_succ (fun t ↦ (Nat.choose M t : ℝ) * f (t + 1)) M,
          Finset.sum_range_succ (fun t ↦ (Nat.choose (M + 1) (t + 1) : ℝ) * f (t + 1)) M]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
        have hmid : (∑ t ∈ Finset.range M, (Nat.choose M t : ℝ) * f (t + 1)) +
            (∑ t ∈ Finset.range M, (Nat.choose M (t + 1) : ℝ) * f (t + 1)) =
            ∑ t ∈ Finset.range M, (Nat.choose (M + 1) (t + 1) : ℝ) * f (t + 1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
        linarith
      rw [pow_succ, ← hpascal]; nlinarith [hp0 0]

private theorem cubeProb_inter_Ioo_blocks {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (b : ι → ℝ) {B : Fin M → Finset ι} (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (α : Fin M → ℝ) (P : (Fin M → ℝ) → (Fin M → ℝ) → Prop) (τ c : ℝ)
    (hbound : ∀ ω, P (fun r ↦ |blockStoppedR b (B r) (α r) ω|)
        (fun r ↦ blockStoppedRem b (B r) (α r) ω) →
      cubeProb {z : Fin M ⊕ {i : ι // i ∉ Finset.univ.biUnion B} → Bool |
        cubeRademacherSum (Sum.elim (fun r ↦ blockStoppedR b (B r) (α r) ω) (fun i ↦ b i.1)) z ∈
          Set.Ioo ((-∑ r, blockStoppedRem b (B r) (α r) ω) - τ)
            ((-∑ r, blockStoppedRem b (B r) (α r) ω) + τ)} ≤ c) :
    cubeProb ({ω | P (fun r ↦ |blockStoppedR b (B r) (α r) ω|)
        (fun r ↦ blockStoppedRem b (B r) (α r) ω)} ∩
        {ω | cubeRademacherSum b ω ∈ Set.Ioo (-τ) τ}) ≤
      c * cubeProb {ω | P (fun r ↦ |blockStoppedR b (B r) (α r) ω|)
        (fun r ↦ blockStoppedRem b (B r) (α r) ω)} :=
  cubeProb_inter_le_of_disjoint_blocks b hdisj α P (Set.Ioo (-τ) τ) c fun ω hω ↦
    le_of_eq_of_le (congrArg cubeProb (by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩)) (hbound ω hω)

private theorem cubeProb_Ioo_le_binom_mixture {ι : Type*} [Fintype ι]
    {M : ℕ} (b : ι → ℝ) {S : Fin M → Finset ι}
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂))
    {α : ℝ} (hp : ∀ r : Fin M, (1 / 2 : ℝ) ≤ stoppedSuccessProb (blockWeights b (S r)) α) :
    cubeProb {ω : ι → Bool | cubeRademacherSum b ω ∈ Set.Ioo (-α) α} ≤
      ((1 / 2 : ℝ) ^ M) *
        ∑ t ∈ Finset.range (M + 1), (Nat.choose M t : ℝ) * centralBinomProb t := by
  classical
  let F : Set (ι → Bool) := {ω | cubeRademacherSum b ω ∈ Set.Ioo (-α) α}
  let E (g : Fin M → Bool) : Set (ι → Bool) :=
    {ω | ∀ r : Fin M,
      if g r then ω ∈ blockSuccessEvent b (S r) α else ω ∉ blockSuccessEvent b (S r) α}
  have hpart : cubeProb F = ∑ g : Fin M → Bool, cubeProb (E g ∩ F) := by
    have hdisjE : Pairwise fun g₁ g₂ : Fin M → Bool ↦ Disjoint (E g₁ ∩ F) (E g₂ ∩ F) := by
      intro g₁ g₂ hne; rw [Set.disjoint_left]; intro ω h1 h2; apply hne; ext r
      have hr1 := h1.1 r; have hr2 := h2.1 r
      cases hg1 : g₁ r <;> cases hg2 : g₂ r <;>
        simp only [hg1, hg2, Bool.false_eq_true, ↓reduceIte] at hr1 hr2
      · rfl
      · exact (hr1 hr2).elim
      · exact (hr2 hr1).elim
      · rfl
    have hsum : ∀ s : Finset (Fin M → Bool),
        cubeProb (⋃ g ∈ s, (E g ∩ F)) = ∑ g ∈ s, cubeProb (E g ∩ F) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert g s hgs ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hgs, cubeProb_union_disjoint, ih]
        simp only [Set.disjoint_iUnion_right]; exact fun g' hg' ↦ hdisjE fun h ↦ hgs (h ▸ hg')
    rw [← hsum Finset.univ]
    congr 1
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_inter_iff]
    refine ⟨fun hF ↦ ⟨fun r ↦ decide (ω ∈ blockSuccessEvent b (S r) α), fun r ↦ ?_, hF⟩,
      fun ⟨_, _, hF⟩ ↦ hF⟩
    by_cases hr : ω ∈ blockSuccessEvent b (S r) α <;> simp [hr]
  have hcond : ∀ g : Fin M → Bool, cubeProb (E g ∩ F) ≤
      centralBinomProb (Finset.univ.filter fun r : Fin M ↦ g r = true).card *
        cubeProb (E g) := fun g ↦ by
    set t := (Finset.univ.filter fun r : Fin M ↦ g r = true).card
    by_cases ht0 : t = 0
    · rw [ht0, show centralBinomProb 0 = 1 by simp [centralBinomProb], one_mul]
      exact cubeProb_mono Set.inter_subset_left
    · let P : (Fin M → ℝ) → (Fin M → ℝ) → Prop := fun absR _ ↦
        ∀ r : Fin M, if g r then α ≤ absR r else absR r < α
      rw [show E g = {ω | P (fun r ↦ |blockStoppedR b (S r) α ω|)
          (fun r ↦ blockStoppedRem b (S r) α ω)} by
        ext ω; simp only [Set.mem_ofPred_eq, E, P]
        exact forall_congr' fun r ↦ by by_cases hg : g r <;> simp [hg, mem_blockSuccessEvent]]
      refine cubeProb_inter_Ioo_blocks b hdisj (fun _ ↦ α) P α (centralBinomProb t) fun ω hω ↦ ?_
      let I := Finset.univ.filter fun r : Fin M ↦ g r = true
      let eI : Fin t ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
      let emb : Fin t ↪ Fin M ⊕ {i : ι // i ∉ Finset.univ.biUnion S} :=
        ⟨fun j ↦ Sum.inl (eI j).1, fun _ _ h ↦ eI.injective (Subtype.ext (Sum.inl.inj h))⟩
      have hlo := obs_keyantichain_inj (t := t) (k := 1) emb
        (b := Sum.elim (fun r ↦ blockStoppedR b (S r) α ω) (fun i ↦ b i.1)) (α := α)
        (fun K hKcard ↦ by
          rcases Finset.card_eq_one.mp hKcard with ⟨j, rfl⟩
          rw [Finset.sum_singleton, show emb j = Sum.inl (eI j).1 from rfl, Sum.elim_inl]
          have hmem : g (eI j).1 = true := (Finset.mem_filter.mp (eI j).2).2
          have hr := hω (eI j).1; simp only [hmem, ↓reduceIte] at hr; exact hr)
        (-∑ r : Fin M, blockStoppedRem b (S r) α ω)
      rwa [Nat.sumLargestChoose_one_left] at hlo
  rw [hpart]
  refine (Finset.sum_le_sum fun g _ ↦ hcond g).trans ?_
  dsimp only [E]
  simp_rw [cubeProb_blockSuccess_pattern b hdisj (fun _ ↦ α)]
  exact sum_pattern_antitone_le centralBinomProb centralBinomProb_antitone
    (fun r ↦ stoppedSuccessProb (blockWeights b (S r)) α) hp (fun r ↦ stoppedSuccessProb_le_one _ _)

private theorem binom_mixture_le (M num den : ℕ) (hden : 0 < den)
    (hnat : den * (∑ t ∈ Finset.range (M + 1),
      Nat.choose M t * Nat.choose t (t / 2) * 2 ^ (M - t)) ≤ num * 2 ^ (2 * M)) :
    ((1 / 2 : ℝ) ^ M) *
      ∑ t ∈ Finset.range (M + 1), (Nat.choose M t : ℝ) * centralBinomProb t ≤
        (num : ℝ) / (den : ℝ) := by
  have hcast : (den : ℝ) * (∑ t ∈ Finset.range (M + 1),
      (Nat.choose M t : ℝ) * (Nat.choose t (t / 2) : ℝ) * (2 : ℝ) ^ (M - t)) ≤
      (num : ℝ) * (2 : ℝ) ^ (2 * M) := by exact_mod_cast hnat
  have hsum_eq : ∑ t ∈ Finset.range (M + 1), (Nat.choose M t : ℝ) * centralBinomProb t =
      (∑ t ∈ Finset.range (M + 1),
        (Nat.choose M t : ℝ) * (Nat.choose t (t / 2) : ℝ) * (2 : ℝ) ^ (M - t)) / (2 : ℝ) ^ M := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    unfold centralBinomProb
    rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ t * (2 : ℝ) ^ (M - t) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]]
    have h1 : (2 : ℝ) ^ t ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (M - t) ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [hsum_eq, le_div_iff₀ (by positivity : (0 : ℝ) < den), one_div, inv_pow, mul_div_assoc',
    mul_comm ((2 : ℝ) ^ M)⁻¹, ← div_eq_mul_inv, div_div, ← pow_add, ← two_mul,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * M))]
  linarith

private theorem f2_sum_sq_drop2_ge {δ : ℝ} {n : ℕ} {a : Fin n → ℝ}
    (hF2 : InFamilyF2 δ a) (hδ : δ ≤ 1 / 10 ^ 9) :
    4 / 9 - 2 / 3 * δ - 2 * δ ^ 2 ≤ ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 := by
  rcases (inFamilyF2_iff δ a).mp hF2 with ⟨h2, ha, hsum, ha0, ha1⟩
  have hdrop := sum_sq_dropWeights 2 h2 a
  rw [ha.sum_sq, Fin.sum_univ_two, takeWeights_apply, takeWeights_apply] at hdrop
  simp only [Fin.val_zero, Fin.val_one] at hdrop
  rw [hdrop]; have ha0_abs := abs_le.mp ha0; have ha1_abs := abs_le.mp ha1
  nlinarith [ha.pos ⟨1, by omega⟩]

private theorem f2_min_delta_props {n : ℕ} {a : Fin n → ℝ}
    (hF2 : InFamilyF2 (1 / 10 ^ 9) a) :
    let h2 := hF2.two_le_length
    let δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
    InFamilyF2 δ a ∧ 0 < δ ∧ δ ≤ 1 / 10 ^ 9 ∧
      0 < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ∧
      1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ 2 * δ ∧
      (a ⟨0, by omega⟩ = 2 / 3 - δ ∨ a ⟨1, by omega⟩ = 1 / 3 - δ) := by
  rcases (inFamilyF2_iff (1 / 10 ^ 9) a).mp hF2 with ⟨h2, ha, hsum, ha0, ha1⟩; dsimp only
  set δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
  have h0 : |a ⟨0, by omega⟩ - 2 / 3| ≤ δ := le_max_left _ _
  have h1 : |a ⟨1, by omega⟩ - 1 / 3| ≤ δ := le_max_right _ _
  have h0' := abs_le.mp h0; have h1' := abs_le.mp h1
  refine ⟨(inFamilyF2_iff δ a).mpr ⟨h2, ha, hsum, h0, h1⟩,
    by linarith, max_le ha0 ha1, by linarith, by linarith, ?_⟩
  rcases max_choice |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3| with hmax | hmax
  · left; have heq : |a ⟨0, by omega⟩ - 2 / 3| = δ := hmax.symm
    rcases abs_cases (a ⟨0, by omega⟩ - 2 / 3) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · right; have heq : |a ⟨1, by omega⟩ - 1 / 3| = δ := hmax.symm
    rcases abs_cases (a ⟨1, by omega⟩ - 1 / 3) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private theorem sum_sq_drop2_filter_eq {n k₀ : ℕ} (hk2 : 2 ≤ k₀) (a : Fin n → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 2) ↦ k₀ ≤ 2 + j.1), dropWeights 2 a j ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 := by
  refine Finset.sum_bij (fun j _ ↦ ⟨2 + j.1, by omega⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun i hi ↦ ?_) (fun _ _ ↦ by simp only [dropWeights_apply])
  have hi2 : 2 ≤ i.1 := le_trans hk2 (Finset.mem_filter.mp hi).2
  exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    dsimp; have := (Finset.mem_filter.mp hi).2; omega⟩, Fin.ext (by dsimp; omega)⟩

private theorem f2_tail_contra {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32)
    (hsum_p : (7 / 8 : ℝ) ≤ tailP1 hF2.two_le_length a + tailP2 hF2.two_le_length a) : False := by
  rcases (inFamilyF2_iff (1 / 10 ^ 9) a).mp hF2 with ⟨h2, ha, hsum, _, _⟩
  have hq := quarter_sum_tailP_le_cubeProb_abs_ge h2 ha hsum
  have hp3 : 0 ≤ tailP3 h2 a := by rw [tailP3_apply]; exact cubeProb_nonneg _
  linarith

private theorem drop2_keyantichain {n t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t) (htn : t + 2 ≤ n)
    {a : Fin n → ℝ} (ha : IsNormalizedWeights a) {α : ℝ} (hα : 0 < α)
    (htail : α ≤ ∑ j : Fin k, a ⟨2 + (t - k + j.1), by omega⟩) :
    1 - (Nat.sumLargestChoose k t : ℝ) / 2 ^ t ≤
      cubeProb {ω | α ≤ |cubeRademacherSum (dropWeights 2 a) ω|} :=
  cubeProb_abs_ge_of_keyantichain (s := n - 2) (t := t) (k := k) hk0 hkt (by omega)
    (b := dropWeights 2 a) hα
    (fun _ _ hij ↦ by
      simp only [dropWeights_apply]
      exact ha.antitone (Fin.mk_le_mk.mpr (by dsimp [Fin.castLE]; omega)))
    (fun _ ↦ by simp only [dropWeights_apply]; exact ha.pos _)
    (by simpa only [dropWeights_apply] using htail)

private theorem cubeProb_three_partition {ι : Type*} [Fintype ι] (A B F : Set (ι → Bool)) :
    cubeProb F = cubeProb ((A ∩ B) ∩ F) + cubeProb (((A ∪ B) \ (A ∩ B)) ∩ F) +
      cubeProb ((A ∪ B)ᶜ ∩ F) := by
  have hp1 := cubeProb_union_disjoint (E := (A ∩ B) ∩ F) (F := ((A ∪ B) \ (A ∩ B)) ∩ F)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1)
  have hp2 := cubeProb_union_disjoint (E := (A ∪ B) ∩ F) (F := (A ∪ B)ᶜ ∩ F)
    (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left)
  rw [← Set.union_inter_distrib_right,
    Set.union_sdiff_cancel (Set.inter_subset_left.trans Set.subset_union_left)] at hp1
  rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at hp2
  linarith

private theorem cubeProb_all_not_blockSuccess {ι : Type*} [Fintype ι] {M : ℕ}
    (b : ι → ℝ) {B : Fin M → Finset ι} (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (α : Fin M → ℝ) :
    cubeProb {ω : ι → Bool | ∀ r : Fin M, ω ∉ blockSuccessEvent b (B r) (α r)} =
      ∏ r : Fin M, (1 - stoppedSuccessProb (blockWeights b (B r)) (α r)) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    cubeProb_blockSuccess_pattern b hdisj α (fun _ ↦ false)

/-! ### Appendix B: Lemmas `ess1`, `ess2`, and Corollary `startfrom` -/

/-- Appendix B, Lemma: if `b` is normalized with `b₀ ≤ 1 / 2 + 10⁻⁵` and
`0 < δ ≤ 10⁻⁹`, then `Pr[|∑ bᵢ εᵢ| ≥ 4 δ] ≥ 5 / 8`. -/
theorem lemma_ess1 {m : ℕ} {b : Fin m → ℝ} {δ : ℝ} (hb : IsNormalizedWeights b)
    (hb0 : b ⟨0, hb.one_le_length⟩ ≤ 1 / 2 + 1 / 10 ^ 5)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 9) :
    (5 / 8 : ℝ) ≤ cubeProb {ω | 4 * δ ≤ |cubeRademacherSum b ω|} := by
  classical
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hle : ∑ i : Fin m, b i ^ 2 ≤ (m : ℝ) * (1 / 2 + 1 / 10 ^ 5) ^ 2 := by
      calc ∑ i : Fin m, b i ^ 2 ≤ ∑ _ : Fin m, (1 / 2 + 1 / 10 ^ 5 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hi : b i ≤ 1 / 2 + 1 / 10 ^ 5 :=
                (hb.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans hb0
              nlinarith [hb.pos i]
        _ = (m : ℝ) * (1 / 2 + 1 / 10 ^ 5) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    nlinarith [hb.sum_sq]
  by_cases hb2 : 4 * δ ≤ b ⟨2, by omega⟩
  · have h := cubeProb_abs_ge_of_keyantichain (s := m) (t := 3) (k := 1)
      (by omega) (by omega) hm3 (b := b) (α := 4 * δ) (by positivity)
      (fun i j hij ↦ hb.antitone (Fin.mk_le_mk.mpr hij))
      (fun i ↦ hb.pos _) (by rw [Fin.sum_univ_one]; exact hb2)
    rw [show Nat.sumLargestChoose 1 3 = 3 by rw [Nat.sumLargestChoose_def]; decide] at h
    exact le_trans (by norm_num) h
  · push Not at hb2
    let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 2 ≤ i.1
    have hsum_s : 960 * δ ^ 2 ≤ ∑ i ∈ s, b i ^ 2 := by
      have hdrop := sum_sq_dropWeights 2 (by omega) b
      rw [hb.sum_sq, Fin.sum_univ_two, takeWeights_apply, takeWeights_apply] at hdrop
      simp only [Fin.val_zero, Fin.val_one] at hdrop
      have heq : ∑ i ∈ s, b i ^ 2 = ∑ j : Fin (m - 2), dropWeights 2 b j ^ 2 := by
        simpa only [show (Finset.univ.filter fun j : Fin (m - 2) ↦ 2 ≤ 2 + j.1) = Finset.univ by
          ext j; simp] using (sum_sq_drop2_filter_eq (k₀ := 2) (le_refl 2) b).symm
      rw [heq, hdrop]
      have hb1 : b ⟨1, by omega⟩ ≤ 1 / 2 + 1 / 10 ^ 5 :=
        (hb.antitone (Fin.mk_le_mk.mpr (by omega))).trans hb0
      nlinarith [hb.pos ⟨0, by omega⟩, hb.pos ⟨1, by omega⟩]
    have hw_bound : ∀ i ∈ s, 0 ≤ b i ^ 2 ∧ b i ^ 2 ≤ 16 * δ ^ 2 := fun i hi ↦ by
      have hle : b i ≤ b ⟨2, by omega⟩ :=
        hb.antitone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2)
      exact ⟨sq_nonneg _, by nlinarith [hb.pos i]⟩
    let L : Fin 10 → ℝ := fun _ ↦ 80 * δ ^ 2
    have hsum_L : ∑ r : Fin 10, (L r + 16 * δ ^ 2) ≤ ∑ i ∈ s, b i ^ 2 := by
      simp only [L, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; linarith
    rcases exists_disjoint_subsets_sum_mem_Icc (by positivity : 0 ≤ 16 * δ ^ 2) hw_bound L
        (fun _ ↦ by positivity) hsum_L with ⟨T, hdisj, hT⟩
    have hp_ge : ∀ r : Fin 10,
        (1 / 2 : ℝ) ≤ stoppedSuccessProb (blockWeights b (T r)) (4 * δ) := fun r ↦ by
      rw [← cubeProb_blockSuccessEvent]
      linarith [lemma_hittingprob_block (a := b) (s := T r) (c := 5) (α := 4 * δ)
        (fun i _ ↦ hb.pos i) (by norm_num) (by positivity) (by linarith [(hT r).2.1])]
    have hIoo := (cubeProb_Ioo_le_binom_mixture b hdisj hp_ge).trans
      (by simpa using binom_mixture_le 10 3 8 (by omega) (by decide))
    rw [cubeProb_abs_ge_eq_one_sub_Ioo]; linarith

/-- Appendix B, Lemma: assuming the grid bound `D(0.51, 1.01) ≥ 1 / 16` (`hD51`),
any normalized `b` with `b₀ ≤ 1 / 2 + 10⁻⁵` and `0 < δ ≤ 10⁻⁹` satisfies
`Pr[|∑ bᵢ εᵢ| ≥ 1 + 4 δ] ≥ 1 / 8`. -/
theorem lemma_ess2_of_D
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {m : ℕ} {b : Fin m → ℝ} {δ : ℝ} (hb : IsNormalizedWeights b)
    (hb0 : b ⟨0, hb.one_le_length⟩ ≤ 1 / 2 + 1 / 10 ^ 5)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 9) :
    (1 / 8 : ℝ) ≤ cubeProb {ω | 1 + 4 * δ ≤ |cubeRademacherSum b ω|} := by
  have h1 := hD51 hb.one_le_length b hb (by linarith)
  have hsub : cubeProb {ω | 101 / 100 < cubeRademacherSum b ω} ≤
      cubeProb {ω | 1 + 4 * δ ≤ cubeRademacherSum b ω} :=
    cubeProb_mono fun ω hω ↦ by rw [Set.mem_ofPred_eq] at hω ⊢; linarith
  linarith [cubeProb_ge_eq_half_abs_ge b (by linarith : (0 : ℝ) < 1 + 4 * δ)]

/-- Appendix B, Corollary: for `a ∈ F₂(δ)` with `δ ≤ 10⁻⁹` (given `hD51`),
the two-variable residual tails satisfy `p₁ ≥ 5 / 8` and `p₂ ≥ 1 / 8`. -/
theorem cor_f2_startfrom
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {δ : ℝ} {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 δ a) (hδ : δ ≤ 1 / 10 ^ 9) :
    (5 / 8 : ℝ) ≤ tailP1 hF2.two_le_length a ∧
      (1 / 8 : ℝ) ≤ tailP2 hF2.two_le_length a := by
  have h2 := hF2.two_le_length; have h3 := hF2.three_le_length
  rcases (inFamilyF2_iff δ a).mp hF2 with ⟨_, ha, hsum, ha0, ha1⟩
  have ha0' := abs_le.mp ha0; have ha1' := abs_le.mp ha1; have hδ0 : 0 < δ := by linarith
  let c : Fin (n - 2) → ℝ := dropWeights 2 a
  let σ2 := ∑ j : Fin (n - 2), c j ^ 2
  have hσ2_ge : 4 / 9 - 2 / 3 * δ - 2 * δ ^ 2 ≤ σ2 := f2_sum_sq_drop2_ge hF2 hδ
  have hσ2_pos : 0 < σ2 := by nlinarith
  let σ := Real.sqrt σ2; have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2_pos.le
  let b : Fin (n - 2) → ℝ := fun j ↦ c j / σ
  have hb_norm : IsNormalizedWeights b := by
    rw [isNormalizedWeights_iff]
    refine ⟨fun i j hij ↦ by
        simp only [b, c, dropWeights_apply]
        exact div_le_div_of_nonneg_right (ha.antitone (Fin.mk_le_mk.mpr (by omega))) hσ_pos.le,
      fun j ↦ div_pos (by simp only [c, dropWeights_apply]; exact ha.pos _) hσ_pos, ?_⟩
    simp only [b, div_pow, ← Finset.sum_div, hσ_sq]; exact div_self hσ2_pos.ne'
  have hb0_le : b ⟨0, hb_norm.one_le_length⟩ ≤ 1 / 2 + 1 / 10 ^ 5 := by
    change c ⟨0, by omega⟩ / σ ≤ 1 / 2 + 1 / 10 ^ 5; rw [div_le_iff₀ hσ_pos]
    have hc0_le : c ⟨0, by omega⟩ ≤ 1 / 3 + δ := by
      simp only [c, dropWeights_apply]
      have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
      linarith
    have hsqrt := Real.sqrt_le_sqrt
      (show (1 / 3 + δ) ^ 2 ≤ (1 / 2 + 1 / 10 ^ 5) ^ 2 * σ2 by nlinarith)
    rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at hsqrt
    exact hc0_le.trans hsqrt
  have hscale : ∀ t : ℝ, cubeProb {ω | t ≤ |cubeRademacherSum b ω|} =
      cubeProb {ω | t * σ ≤ |cubeRademacherSum c ω|} := fun t ↦ by
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    have hsum_eq : cubeRademacherSum b ω = cubeRademacherSum c ω / σ := by
      simp only [cubeRademacherSum_apply, b, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hsum_eq, abs_div, abs_of_pos hσ_pos, le_div_iff₀ hσ_pos]
  constructor
  · have h1 := lemma_ess1 hb_norm hb0_le hδ0 hδ
    rw [hscale (4 * δ)] at h1; rw [tailP1_apply]
    refine h1.trans (cubeProb_mono fun ω hω ↦ ?_); rw [Set.mem_ofPred_eq] at hω ⊢
    have hhalf_le_σ : (1 / 2 : ℝ) ≤ σ := by
      have hs := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ σ2 by nlinarith)
      rwa [Real.sqrt_sq (by norm_num)] at hs
    exact (show 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ 4 * δ * σ by nlinarith).trans hω
  · have h2' := lemma_ess2_of_D hD51 hb_norm hb0_le hδ0 hδ
    rw [hscale (1 + 4 * δ)] at h2'; rw [tailP2_apply]
    refine h2'.trans (cubeProb_mono fun ω hω ↦ ?_); rw [Set.mem_ofPred_eq] at hω ⊢
    have hpoly : (2 / 3 + 2 * δ) ^ 2 ≤ (1 + 4 * δ) ^ 2 * (4 / 9 - 2 / 3 * δ - 2 * δ ^ 2) := by
      have hdiff : (1 + 4 * δ) ^ 2 * (4 / 9 - 2 / 3 * δ - 2 * δ ^ 2) - (2 / 3 + 2 * δ) ^ 2 =
          δ * (2 / 9 - 38 / 9 * δ - 80 / 3 * δ ^ 2 - 32 * δ ^ 3) := by ring
      nlinarith [show 0 ≤ 2 / 9 - 38 / 9 * δ - 80 / 3 * δ ^ 2 - 32 * δ ^ 3 by nlinarith]
    have hsqrt := Real.sqrt_le_sqrt
      (hpoly.trans (mul_le_mul_of_nonneg_left hσ2_ge (by positivity)))
    rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at hsqrt
    exact (show 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ (1 + 4 * δ) * σ by linarith).trans hω

/-! ### Appendix B: Structural Claims for `F₂(10⁻⁹)` -/

/-- Appendix B, Claim (`a₃ > 14 δ`): under `a ∈ F₂(10⁻⁹)` and `Pr[|X| ≥ 1] < 7 / 32`,
with minimal `δ = max (|a₀ - 2/3|) (|a₁ - 1/3|)`, we have `14 * δ < a₂`. -/
theorem claim_f2_a3_gt
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32) :
    let h3 := hF2.three_le_length
    let δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
    14 * δ < a ⟨2, by omega⟩ := by
  classical
  dsimp only
  rcases f2_min_delta_props hF2 with ⟨hF2δ, hδ0, hδ, hτ0, hτ2δ, _⟩
  rcases (inFamilyF2_iff (1 / 10 ^ 9) a).mp hF2 with ⟨h2, ha, _, _, _⟩
  have h3 := hF2.three_le_length
  set δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
  have hp2 : (1 / 8 : ℝ) ≤ tailP2 h2 a := (cor_f2_startfrom hD51 hF2δ hδ).2
  by_contra hle; push Not at hle
  let b : Fin (n - 2) → ℝ := dropWeights 2 a
  have hb_le : ∀ j : Fin (n - 2), b j ≤ 14 * δ := fun j ↦ by
    simp only [b, dropWeights_apply]; exact (ha.antitone (Fin.mk_le_mk.mpr (by omega))).trans hle
  have hb_pos : ∀ j : Fin (n - 2), 0 < b j := fun j ↦ by
    simp only [b, dropWeights_apply]; exact ha.pos _
  have hsum_b : 3920 * δ ^ 2 ≤ ∑ j : Fin (n - 2), b j ^ 2 := by
    nlinarith [f2_sum_sq_drop2_ge hF2δ hδ]
  let Big : Finset (Fin (n - 2)) := Finset.univ.filter fun j ↦ 2 * δ ≤ b j
  let Small : Finset (Fin (n - 2)) := Finset.univ.filter fun j ↦ b j < 2 * δ
  have hp1_ge : (3 / 4 : ℝ) ≤ tailP1 h2 a := by
    by_cases hbig : 20 ≤ Big.card
    · rcases Finset.exists_subset_card_eq hbig with ⟨I, hIsub, hIcard⟩
      let eI : Fin 20 ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
      let emb : Fin 20 ↪ Fin (n - 2) := ⟨fun r ↦ (eI r).1, fun _ _ h ↦ eI.injective (Subtype.ext h)⟩
      have hlo := cubeProb_abs_ge_of_keyantichain_inj (t := 20) (k := 1) emb (b := b)
        (α := 2 * δ) fun K hKcard ↦ by
          rcases Finset.card_eq_one.mp hKcard with ⟨r, rfl⟩
          rw [Finset.sum_singleton, show emb r = (eI r).1 from rfl, abs_of_pos (hb_pos _)]
          exact (Finset.mem_filter.mp (hIsub (eI r).2)).2
      rw [Nat.sumLargestChoose_one_left] at hlo
      have hnum : (3 / 4 : ℝ) ≤ 1 - (Nat.choose 20 (20 / 2) : ℝ) / 2 ^ 20 := by
        have hcast : (4 : ℝ) * (Nat.choose 20 (20 / 2) : ℝ) ≤ (2 : ℝ) ^ 20 := by
          exact_mod_cast (show 4 * Nat.choose 20 (20 / 2) ≤ 2 ^ 20 by decide)
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20)).mpr (by linarith)]
      rw [tailP1_apply]
      exact (hnum.trans hlo).trans (cubeProb_mono fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢; linarith)
    · push Not at hbig; set q := Big.card
      have hdisj_BS : Disjoint Big Small :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2' ↦ by linarith
      have hsplit_sum : ∑ j ∈ Big, b j ^ 2 + ∑ j ∈ Small, b j ^ 2 = ∑ j : Fin (n - 2), b j ^ 2 := by
        rw [← Finset.sum_union hdisj_BS]
        congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Big, Small]
        exact iff_true_intro (le_or_gt (2 * δ) (b j))
      have hBig_sq : ∑ j ∈ Big, b j ^ 2 ≤ (q : ℝ) * (196 * δ ^ 2) := by
        calc ∑ j ∈ Big, b j ^ 2 ≤ ∑ _ ∈ Big, (196 * δ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ by nlinarith [hb_le j, hb_pos j]
          _ = (q : ℝ) * (196 * δ ^ 2) := by simp only [Finset.sum_const, nsmul_eq_mul, q]
      have hw_small : ∀ j ∈ Small, 0 ≤ b j ^ 2 ∧ b j ^ 2 ≤ 4 * δ ^ 2 := fun j hj ↦
        ⟨sq_nonneg _, by nlinarith [(Finset.mem_filter.mp hj).2, hb_pos j]⟩
      let L : Fin (20 - q) → ℝ := fun _ ↦ 20 * δ ^ 2
      have hsum_L : ∑ r : Fin (20 - q), (L r + 4 * δ ^ 2) ≤ ∑ j ∈ Small, b j ^ 2 := by
        simp only [L, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub (by omega)]; norm_num
        have hqle : (q : ℝ) ≤ 20 := by exact_mod_cast (show q ≤ 20 by omega)
        nlinarith
      rcases exists_disjoint_subsets_sum_mem_Icc (by positivity : 0 ≤ 4 * δ ^ 2) hw_small L
          (fun _ ↦ by positivity) hsum_L with ⟨TS, hdisj_TS, hTS⟩
      let eBig : Fin q ≃ Big := (Fintype.equivFinOfCardEq (by simp [q])).symm
      let T : Fin 20 → Finset (Fin (n - 2)) := fun r ↦
        if hr : r.1 < q then {(eBig ⟨r.1, hr⟩).1} else TS ⟨r.1 - q, by omega⟩
      have hdisj_T : Pairwise fun r₁ r₂ : Fin 20 ↦ Disjoint (T r₁) (T r₂) := by
        intro r₁ r₂ hne
        by_cases h1 : r₁.1 < q <;> by_cases h2' : r₂.1 < q
        · simp only [T, h1, h2', ↓reduceDIte, Finset.disjoint_singleton]
          exact fun heq ↦ hne (Fin.ext (by
            have hv := congrArg Fin.val (eBig.injective (Subtype.ext heq))
            exact hv))
        · simp only [T, h1, h2', ↓reduceDIte, Finset.disjoint_singleton_left]
          exact fun hmem ↦ Finset.disjoint_left.mp hdisj_BS (eBig ⟨r₁.1, h1⟩).2
            ((hTS ⟨r₂.1 - q, by omega⟩).1 hmem)
        · simp only [T, h1, h2', ↓reduceDIte, Finset.disjoint_singleton_right]
          exact fun hmem ↦ Finset.disjoint_left.mp hdisj_BS (eBig ⟨r₂.1, h2'⟩).2
            ((hTS ⟨r₁.1 - q, by omega⟩).1 hmem)
        · simp only [T, h1, h2', ↓reduceDIte]
          exact hdisj_TS fun heq ↦ hne (Fin.ext (by
            have hv := congrArg Fin.val heq; dsimp at hv; omega))
      have hp_ge : ∀ r : Fin 20,
          (1 / 2 : ℝ) ≤ stoppedSuccessProb (blockWeights b (T r)) (2 * δ) := fun r ↦ by
        by_cases hr : r.1 < q
        · rw [show T r = {(eBig ⟨r.1, hr⟩).1} by simp [T, hr]]
          have h1 : stoppedSuccessProb (blockWeights b {(eBig ⟨r.1, hr⟩).1}) (2 * δ) = 1 := by
            refine stoppedSuccessProb_eq_one_of_exists_ge (by positivity) ⟨⟨0, by simp⟩, ?_⟩
            rw [blockWeights_apply,
              Finset.mem_singleton.mp (blockEquiv _ ⟨0, by simp⟩).2, abs_of_pos (hb_pos _)]
            exact (Finset.mem_filter.mp (eBig ⟨r.1, hr⟩).2).2
          linarith
        · rw [show T r = TS ⟨r.1 - q, by omega⟩ by simp [T, hr], ← cubeProb_blockSuccessEvent]
          linarith [lemma_hittingprob_block (a := b) (s := TS ⟨r.1 - q, by omega⟩) (c := 5)
            (α := 2 * δ) (fun j _ ↦ hb_pos j) (by norm_num) (by positivity)
            (by linarith [(hTS ⟨r.1 - q, by omega⟩).2.1])]
      have hIoo := (cubeProb_Ioo_le_binom_mixture b hdisj_T hp_ge).trans
        (by simpa using binom_mixture_le 20 1 4 (by omega) (by decide))
      have hge2δ : (3 / 4 : ℝ) ≤ cubeProb {ω | 2 * δ ≤ |cubeRademacherSum b ω|} := by
        rw [cubeProb_abs_ge_eq_one_sub_Ioo]; linarith
      rw [tailP1_apply]
      exact hge2δ.trans (cubeProb_mono fun ω hω ↦ by rw [Set.mem_ofPred_eq] at hω ⊢; linarith)
  exact f2_tail_contra hF2 hlt (by linarith)

/-- Appendix B, Claim: under `a ∈ F₂(10⁻⁹)` and `Pr[|X| ≥ 1] < 7 / 32`,
the squared sum of small weights (`aᵢ < 1 - a₀ - a₁`) is strictly less than `328 * δ²`. -/
theorem claim_f2_toomanysmall
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32) :
    let h2 := hF2.two_le_length
    let δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
    let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 < 328 * δ ^ 2 := by
  classical
  dsimp only
  rcases f2_min_delta_props hF2 with ⟨hF2δ, hδ0, hδ, hτ0, hτ2δ, _⟩
  rcases (inFamilyF2_iff (1 / 10 ^ 9) a).mp hF2 with ⟨h2, ha, _, _, _⟩
  have h3 := hF2.three_le_length
  set δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩; set k₀ := bigCount a τ
  have ha2_gt : 14 * δ < a ⟨2, by omega⟩ := claim_f2_a3_gt hD51 hF2 hlt
  have hk3 : 3 ≤ k₀ := by
    have hlt_k := (lt_bigCount_iff ha.antitone τ ⟨2, by omega⟩).mpr (by linarith); dsimp at hlt_k
    omega
  have hp2 : (1 / 8 : ℝ) ≤ tailP2 h2 a := (cor_f2_startfrom hD51 hF2δ hδ).2
  by_contra hge; push Not at hge
  let b : Fin (n - 2) → ℝ := dropWeights 2 a
  let s : Finset (Fin (n - 2)) := Finset.univ.filter fun j ↦ k₀ ≤ 2 + j.1
  have h0_not_s : (⟨0, by omega⟩ : Fin (n - 2)) ∉ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsum_eq : ∑ j ∈ s, b j ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 :=
    sum_sq_drop2_filter_eq (by omega) a
  have hb_small : ∀ j ∈ s, 0 < b j ∧ b j < 2 * δ := fun j hj ↦ by
    have hjlt := (bigCount_le_iff ha.antitone τ ⟨2 + j.1, by omega⟩).mp (Finset.mem_filter.mp hj).2
    simp only [b, dropWeights_apply]; exact ⟨ha.pos _, by linarith⟩
  have hw_bound : ∀ j ∈ s, 0 ≤ b j ^ 2 ∧ b j ^ 2 ≤ 4 * δ ^ 2 := fun j hj ↦ by
    rcases hb_small j hj with ⟨h0, hlt2⟩; exact ⟨sq_nonneg _, by nlinarith⟩
  let L : Fin 7 → ℝ := fun r ↦ if r.1 < 2 then 100 * δ ^ 2 else 20 * δ ^ 2
  have hsum_L : ∑ r : Fin 7, (L r + 4 * δ ^ 2) ≤ ∑ j ∈ s, b j ^ 2 := by
    rw [hsum_eq, Fin.sum_univ_seven]; simp only [L]; norm_num; linarith
  rcases exists_disjoint_subsets_sum_mem_Icc (by positivity : 0 ≤ 4 * δ ^ 2) hw_bound L
      (fun r ↦ by dsimp [L]; split_ifs <;> positivity) hsum_L with ⟨B, hdisj, hB⟩
  let α : Fin 7 → ℝ := fun r ↦ if r.1 < 2 then 6 * δ else 2 * δ
  have hα_pos : ∀ r : Fin 7, 0 < α r := fun r ↦ by dsimp [α]; split_ifs <;> positivity
  have hp_ge : ∀ r : Fin 7,
      (1 / 2 : ℝ) ≤ stoppedSuccessProb (blockWeights b (B r)) (α r) := fun r ↦ by
    rw [← cubeProb_blockSuccessEvent]
    by_cases hr : r.1 < 2
    · simp only [α, hr, ↓reduceIte]
      have h := lemma_hittingprob_gap_block (a := b) (s := B r) (c := 25 / 9) (α := 6 * δ)
        (η := 1 / 3) (by norm_num) (by positivity) (by constructor <;> norm_num)
        (fun j hj ↦ Or.inl ⟨(hb_small j ((hB r).1 hj)).1, by
          linarith [(hb_small j ((hB r).1 hj)).2]⟩)
        (by have := (hB r).2.1; simp only [L, hr, ↓reduceIte] at this; linarith)
      linarith
    · simp only [α, hr, ↓reduceIte]
      have h := lemma_hittingprob_block (a := b) (s := B r) (c := 5) (α := 2 * δ)
        (fun j hj ↦ (hb_small j ((hB r).1 hj)).1) (by norm_num) (by positivity)
        (by have := (hB r).2.1; simp only [L, hr, ↓reduceIte] at this; linarith)
      linarith
  have h0_not_U : (⟨0, by omega⟩ : Fin (n - 2)) ∉ Finset.univ.biUnion B := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact fun r hr ↦ h0_not_s ((hB r).1 hr)
  let Ev (r : Fin 7) : Set (Fin (n - 2) → Bool) := blockSuccessEvent b (B r) (α r)
  let HasS : Set (Fin (n - 2) → Bool) := {ω | ∃ r : Fin 7, r.1 < 2 ∧ ω ∈ Ev r}
  let HasT : Set (Fin (n - 2) → Bool) := {ω | ∃ r : Fin 7, 2 ≤ r.1 ∧ ω ∈ Ev r}
  let E_both := HasS ∩ HasT
  let E_one := (HasS ∪ HasT) \ E_both
  let E_none := (HasS ∪ HasT)ᶜ
  let F : Set (Fin (n - 2) → Bool) := {ω | cubeRademacherSum b ω ∈ Set.Ioo (-τ) τ}
  have hR_le : ∀ (r : Fin 7) (ω : Fin (n - 2) → Bool),
      α r ≤ |blockStoppedR b (B r) (α r) ω| →
        |blockStoppedR b (B r) (α r) ω| ≤ α r + 2 * δ := fun r ω h ↦
    abs_blockStoppedR_le_add_of_le (hα_pos r) (fun j hj ↦ by
      rcases hb_small j ((hB r).1 hj) with ⟨h0, hlt2⟩; rw [abs_of_pos h0]; linarith) ω h
  let Z := Fin 7 ⊕ {i : Fin (n - 2) // i ∉ Finset.univ.biUnion B}
  let i₀ : Z := Sum.inr ⟨⟨0, by omega⟩, h0_not_U⟩
  have hc0_gt : ∀ ω : Fin (n - 2) → Bool,
      14 * δ < |Sum.elim (fun r ↦ blockStoppedR b (B r) (α r) ω) (fun i ↦ b i.1) i₀| := fun ω ↦ by
    simp only [i₀, Sum.elim_inr, b, dropWeights_apply]; rw [abs_of_pos (ha.pos _)]; exact ha2_gt
  have hboth_le : cubeProb (E_both ∩ F) ≤ (1 / 8 : ℝ) * cubeProb E_both := by
    let P : (Fin 7 → ℝ) → (Fin 7 → ℝ) → Prop := fun absR _ ↦
      (∃ r : Fin 7, r.1 < 2 ∧ α r ≤ absR r) ∧ (∃ r : Fin 7, 2 ≤ r.1 ∧ α r ≤ absR r)
    rw [show E_both = {ω | P (fun r ↦ |blockStoppedR b (B r) (α r) ω|)
        (fun r ↦ blockStoppedRem b (B r) (α r) ω)} by
      ext ω; simp only [E_both, HasS, HasT, Ev, Set.mem_inter_iff, Set.mem_ofPred_eq, P,
        mem_blockSuccessEvent]]
    refine cubeProb_inter_Ioo_blocks b hdisj α P τ (1 / 8)
      fun ω ⟨⟨rS, hrS, hRS_ge⟩, ⟨rT, hrT, hRT_ge⟩⟩ ↦ ?_
    have hαS : α rS = 6 * δ := ite_eq_left_iff.mpr fun h ↦ (h hrS).elim
    have hαT : α rT = 2 * δ := ite_eq_right_iff.mpr fun h ↦ by omega
    have hRS_le : |blockStoppedR b (B rS) (α rS) ω| ≤ 8 * δ := by linarith [hR_le rS ω hRS_ge]
    have hRT_le : |blockStoppedR b (B rT) (α rT) ω| ≤ 4 * δ := by linarith [hR_le rT ω hRT_ge]
    have hc0 := hc0_gt ω
    exact obs_k3_three_indices (i₁ := i₀) (i₂ := Sum.inl rS) (i₃ := Sum.inl rT)
      (by simp [i₀]) (by simp [i₀]) (fun h ↦ by have := congrArg Fin.val (Sum.inl.inj h); omega)
      hτ0 (by simp only [Sum.elim_inl]; linarith) (by simp only [Sum.elim_inl]; linarith)
      (by simp only [Sum.elim_inl]; linarith)
      (by simp only [Sum.elim_inl]; rw [abs_of_nonneg (by linarith)]; linarith)
      (-∑ r : Fin 7, blockStoppedRem b (B r) (α r) ω)
  have hone_le : cubeProb (E_one ∩ F) ≤ (1 / 4 : ℝ) * cubeProb E_one := by
    let P : (Fin 7 → ℝ) → (Fin 7 → ℝ) → Prop := fun absR _ ↦
      ((∃ r : Fin 7, r.1 < 2 ∧ α r ≤ absR r) ∨ (∃ r : Fin 7, 2 ≤ r.1 ∧ α r ≤ absR r)) ∧
      ¬ ((∃ r : Fin 7, r.1 < 2 ∧ α r ≤ absR r) ∧ (∃ r : Fin 7, 2 ≤ r.1 ∧ α r ≤ absR r))
    rw [show E_one = {ω | P (fun r ↦ |blockStoppedR b (B r) (α r) ω|)
        (fun r ↦ blockStoppedRem b (B r) (α r) ω)} by
      ext ω; simp only [E_one, E_both, HasS, HasT, Ev, Set.mem_sdiff, Set.mem_union,
        Set.mem_inter_iff, Set.mem_ofPred_eq, P, mem_blockSuccessEvent]]
    refine cubeProb_inter_Ioo_blocks b hdisj α P τ (1 / 4) fun ω ⟨hST, _⟩ ↦ ?_
    have hex : ∃ r : Fin 7, 2 * δ ≤ |blockStoppedR b (B r) (α r) ω| ∧
        |blockStoppedR b (B r) (α r) ω| ≤ 8 * δ := by
      rcases hST with ⟨r, hr, hR⟩ | ⟨r, hr, hR⟩
      · have hαr : α r = 6 * δ := ite_eq_left_iff.mpr fun h ↦ (h hr).elim
        exact ⟨r, by linarith [hR_le r ω hR], by linarith [hR_le r ω hR]⟩
      · have hαr : α r = 2 * δ := ite_eq_right_iff.mpr fun h ↦ by omega
        exact ⟨r, by linarith [hR_le r ω hR], by linarith [hR_le r ω hR]⟩
    rcases hex with ⟨r, hR_ge, hR_le'⟩; have hc0 := hc0_gt ω
    exact obs_k2_two_indices (i₁ := i₀) (i₂ := Sum.inl r) (by simp [i₀]) hτ0
      (by linarith) (by simp only [Sum.elim_inl]; linarith)
      (by simp only [Sum.elim_inl]; rw [abs_of_nonneg (by linarith)]; linarith)
      (-∑ r : Fin 7, blockStoppedRem b (B r) (α r) ω)
  have hnone_le : cubeProb (E_none ∩ F) ≤ (1 / 2 : ℝ) * cubeProb E_none := by
    let P : (Fin 7 → ℝ) → (Fin 7 → ℝ) → Prop := fun absR _ ↦
      ¬ ((∃ r : Fin 7, r.1 < 2 ∧ α r ≤ absR r) ∨ (∃ r : Fin 7, 2 ≤ r.1 ∧ α r ≤ absR r))
    rw [show E_none = {ω | P (fun r ↦ |blockStoppedR b (B r) (α r) ω|)
        (fun r ↦ blockStoppedRem b (B r) (α r) ω)} by
      ext ω; simp only [E_none, HasS, HasT, Ev, Set.mem_compl_iff, Set.mem_union,
        Set.mem_ofPred_eq, P, mem_blockSuccessEvent]]
    refine cubeProb_inter_Ioo_blocks b hdisj α P τ (1 / 2) fun ω _ ↦ ?_
    let emb : Fin 1 ↪ Z := ⟨fun _ ↦ i₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hlo := obs_keyantichain_inj (t := 1) (k := 1) emb
      (b := Sum.elim (fun r ↦ blockStoppedR b (B r) (α r) ω) (fun i ↦ b i.1)) (α := τ)
      (fun K hKcard ↦ by
        rcases Finset.card_eq_one.mp hKcard with ⟨j, rfl⟩
        rw [Finset.sum_singleton, show emb j = i₀ from rfl]; linarith [hc0_gt ω])
      (-∑ r : Fin 7, blockStoppedRem b (B r) (α r) ω)
    rw [Nat.sumLargestChoose_one_left] at hlo; exact hlo.trans (by norm_num)
  let q (r : Fin 7) : ℝ := 1 - stoppedSuccessProb (blockWeights b (B r)) (α r)
  have hq : ∀ r : Fin 7, 0 ≤ q r ∧ q r ≤ 1 / 2 := fun r ↦
    ⟨by linarith [stoppedSuccessProb_le_one (blockWeights b (B r)) (α r)], by linarith [hp_ge r]⟩
  let qS := q 0 * q 1; let qT := q 2 * q 3 * q 4 * q 5 * q 6
  have hHasSc : cubeProb HasSᶜ = qS := by
    let BS : Fin 2 → Finset (Fin (n - 2)) := fun j ↦ B ⟨j.1, by omega⟩
    let αS : Fin 2 → ℝ := fun j ↦ α ⟨j.1, by omega⟩
    rw [show HasSᶜ = {ω | ∀ r : Fin 2, ω ∉ blockSuccessEvent b (BS r) (αS r)} by
        ext ω; simp only [HasS, Ev, Set.mem_compl_iff, Set.mem_ofPred_eq, BS, αS, not_exists,
          not_and]; exact ⟨fun h r ↦ h ⟨r.1, by omega⟩ r.2, fun h r hr ↦ h ⟨r.1, hr⟩⟩,
      cubeProb_all_not_blockSuccess b (fun i j hij ↦ hdisj fun heq ↦ hij (Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp at hv; omega))) αS, Fin.prod_univ_two]; rfl
  have hHasTc : cubeProb HasTᶜ = qT := by
    let BT : Fin 5 → Finset (Fin (n - 2)) := fun j ↦ B ⟨j.1 + 2, by omega⟩
    let αT : Fin 5 → ℝ := fun j ↦ α ⟨j.1 + 2, by omega⟩
    rw [show HasTᶜ = {ω | ∀ r : Fin 5, ω ∉ blockSuccessEvent b (BT r) (αT r)} by
        ext ω; simp only [HasT, Ev, Set.mem_compl_iff, Set.mem_ofPred_eq, BT, αT, not_exists,
          not_and]
        exact ⟨fun h r ↦ h ⟨r.1 + 2, by omega⟩ (by dsimp; omega), fun h r hr ↦ by
          have := h ⟨r.1 - 2, by omega⟩
          rwa [show (⟨r.1 - 2 + 2, by omega⟩ : Fin 7) = r from Fin.ext (by dsimp; omega)] at this⟩,
      cubeProb_all_not_blockSuccess b (fun i j hij ↦ hdisj fun heq ↦ hij (Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp at hv; omega))) αT, Fin.prod_univ_five]; rfl
  have hEnone_eq : cubeProb E_none = qS * qT := by
    rw [show E_none = {ω | ∀ r : Fin 7, ω ∉ blockSuccessEvent b (B r) (α r)} by
        ext ω; simp only [E_none, HasS, HasT, Ev, Set.mem_compl_iff, Set.mem_union,
          Set.mem_ofPred_eq, not_or, not_exists, not_and]
        exact ⟨fun ⟨hS, hT⟩ r ↦ if hr : r.1 < 2 then hS r hr else hT r (by omega),
          fun h ↦ ⟨fun r _ ↦ h r, fun r _ ↦ h r⟩⟩,
      cubeProb_all_not_blockSuccess b hdisj α, Fin.prod_univ_seven]
    change q 0 * q 1 * q 2 * q 3 * q 4 * q 5 * q 6 = qS * qT; simp only [qS, qT, mul_assoc]
  have hmul : ∀ {x y u v : ℝ}, 0 ≤ x → x ≤ u → 0 ≤ y → y ≤ v → 0 ≤ x * y ∧ x * y ≤ u * v :=
    fun hx0 hxu hy0 hyv ↦ ⟨mul_nonneg hx0 hy0, mul_le_mul hxu hyv hy0 (hx0.trans hxu)⟩
  have hqS : 0 ≤ qS ∧ qS ≤ 1 / 4 := by
    have h := hmul (hq 0).1 (hq 0).2 (hq 1).1 (hq 1).2; exact ⟨h.1, by linarith [h.2]⟩
  have hqT : 0 ≤ qT ∧ qT ≤ 1 / 32 := by
    have h23 := hmul (hq 2).1 (hq 2).2 (hq 3).1 (hq 3).2
    have h24 := hmul h23.1 h23.2 (hq 4).1 (hq 4).2
    have h25 := hmul h24.1 h24.2 (hq 5).1 (hq 5).2
    have h26 := hmul h25.1 h25.2 (hq 6).1 (hq 6).2; exact ⟨h26.1, by linarith [h26.2]⟩
  have hEboth_eq : cubeProb E_both = 1 - qS - qT + qS * qT := by
    have hp1 := cubeProb_union_disjoint (E := HasSᶜ) (F := HasTᶜ \ HasSᶜ) disjoint_sdiff_self_right
    have hp2' := cubeProb_union_disjoint (E := HasSᶜ ∩ HasTᶜ) (F := HasTᶜ \ HasSᶜ)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
    rw [Set.union_sdiff_self, hHasSc] at hp1
    rw [show (HasSᶜ ∩ HasTᶜ) ∪ (HasTᶜ \ HasSᶜ) = HasTᶜ by ext ω; by_cases h : ω ∈ HasS <;> simp [h],
      show HasSᶜ ∩ HasTᶜ = E_none from (Set.compl_union HasS HasT).symm, hHasTc, hEnone_eq] at hp2'
    have hc := cubeProb_compl E_both; rw [Set.compl_inter] at hc; linarith
  have hE_sum : cubeProb E_both + cubeProb E_one + cubeProb E_none = 1 := by
    have h := cubeProb_three_partition HasS HasT Set.univ
    simp only [Set.inter_univ, cubeProb_univ] at h; exact h.symm
  have hF_split := cubeProb_three_partition HasS HasT F
  have hEboth_ge : (93 / 128 : ℝ) ≤ cubeProb E_both := by
    nlinarith only [hEboth_eq, hqS.1, hqS.2, hqT.1, hqT.2]
  have hEnone_le : cubeProb E_none ≤ 1 / 128 := by
    nlinarith only [hEnone_eq, hqS.1, hqS.2, hqT.1, hqT.2]
  have hp1_gt : (3 / 4 : ℝ) < tailP1 h2 a := by
    rw [tailP1_apply, cubeProb_abs_ge_eq_one_sub_Ioo]; linarith
  exact f2_tail_contra hF2 hlt (by linarith)

/-- Appendix B, Claim: under `a ∈ F₂(10⁻⁹)` and `Pr[|X| ≥ 1] < 7 / 32`,
the big weights among `a₂, …, a_{k₀ - 1}` are within `< 1 - a₀ - a₁ ≤ 2 δ` of each other. -/
theorem claim_f2_veryclose
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32) :
    let h3 := hF2.three_le_length
    let δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
    let k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
    ∃ hk : k₀ - 1 < n,
      a ⟨2, by omega⟩ - a ⟨k₀ - 1, hk⟩ < 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ∧
        a ⟨2, by omega⟩ - a ⟨k₀ - 1, hk⟩ < 2 * δ := by
  dsimp only
  rcases f2_min_delta_props hF2 with ⟨hF2δ, hδ0, hδ, hτ0, hτ2δ, _⟩
  rcases (inFamilyF2_iff (1 / 10 ^ 9) a).mp hF2 with ⟨h2, ha, _, _, _⟩
  have h3 := hF2.three_le_length
  set δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩
  set k₀ := bigCount a τ
  have ha2_gt : 14 * δ < a ⟨2, by omega⟩ := claim_f2_a3_gt hD51 hF2 hlt
  have hk3 : 3 ≤ k₀ := by
    have hlt_k := (lt_bigCount_iff ha.antitone τ ⟨2, by omega⟩).mpr (by linarith); dsimp at hlt_k
    omega
  have hk_lt_n : k₀ - 1 < n := by have := bigCount_le_length a τ; omega
  have hmain : a ⟨2, by omega⟩ - a ⟨k₀ - 1, hk_lt_n⟩ < τ := by
    by_contra hge; push Not at hge
    have hk4 : 4 ≤ k₀ := by
      by_contra hlt4
      have h0 : a ⟨2, by omega⟩ = a ⟨k₀ - 1, hk_lt_n⟩ := congrArg a (Fin.ext (by dsimp; omega))
      linarith
    have h20 : (⟨2 + 0, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
    have heqk : (⟨2 + (k₀ - 3), by omega⟩ : Fin n) = ⟨k₀ - 1, hk_lt_n⟩ := Fin.ext (by dsimp; omega)
    have hp1 : (3 / 4 : ℝ) ≤ tailP1 h2 a := by
      rw [tailP1_apply]
      refine cubeProb_abs_ge_of_obs_k2_two_indices
        (i₁ := (⟨0, by omega⟩ : Fin (n - 2))) (i₂ := (⟨k₀ - 3, by omega⟩ : Fin (n - 2)))
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) hτ0 ?_ ?_ ?_
      · simp only [dropWeights_apply, h20, abs_of_pos (ha.pos _)]; linarith
      · simp only [dropWeights_apply, heqk, abs_of_pos (ha.pos _)]
        exact (lt_bigCount_iff ha.antitone τ ⟨k₀ - 1, hk_lt_n⟩).mp (by dsimp; omega)
      · simp only [dropWeights_apply, h20, heqk, abs_of_pos (ha.pos _)]
        rw [abs_of_nonneg (by linarith : 0 ≤ a ⟨2, by omega⟩ - a ⟨k₀ - 1, hk_lt_n⟩)]
        exact hge
    exact f2_tail_contra hF2 hlt (by linarith [(cor_f2_startfrom hD51 hF2δ hδ).2])
  exact ⟨hk_lt_n, hmain, lt_of_lt_of_le hmain hτ2δ⟩

/-- Boundary witness for Appendix B, Claim B.7 (`editedarxivjune.tex:1714-1716`) and Eq. (54)
(`editedarxivjune.tex:1579`): there exists `a ∈ F₂(10⁻⁹)` attaining `1 - a₀ - a₁ = 2 * δ` with
equality for minimal `δ = max |a₀ - 2/3| |a₁ - 1/3|`, showing why `claim_f2_veryclose` proves
the sharp conjunction `a₂ - a_{k₀ - 1} < 1 - a₀ - a₁ ∧ a₂ - a_{k₀ - 1} < 2 * δ` rather than
`1 - a₀ - a₁ < 2 * δ`. -/
theorem inFamilyF2_boundary_eq_two_delta :
    ∃ (n : ℕ) (a : Fin n → ℝ),
      ∃ hn : 2 ≤ n, InFamilyF2 (1 / 10 ^ 9) a ∧
        let δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
        1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ = 2 * δ ∧
          ¬ (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ < 2 * δ) := by
  let δ₀ : ℝ := 14 / 30000000018
  let a : Fin 7 → ℝ := ![
    2 / 3 - δ₀,
    1 / 3 - δ₀,
    1 / 3 - δ₀,
    1 / 3 - δ₀,
    1 / 3 - δ₀,
    1 / 3 - δ₀,
    1400000 / 30000000018
  ]
  have hstep : ∀ m : Fin 6, a m.succ ≤ a m.castSucc := fun m ↦ by
    fin_cases m <;> norm_num [a, δ₀]
  have hanti : Antitone a := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i ≤ j at hij
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hstep ⟨k, by omega⟩).trans (ih (by omega) (by omega))
  have hF2 : InFamilyF2 (1 / 10 ^ 9) a := by
    refine (inFamilyF2_iff _ _).mpr ⟨by omega, (isNormalizedWeights_iff _).mpr ⟨hanti, ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [a, δ₀]
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      norm_num [a, δ₀]
    · norm_num [a, δ₀]
    · norm_num [a, δ₀]
    · norm_num [a, δ₀]
  refine ⟨7, a, by omega, hF2, ?_, ?_⟩ <;> norm_num [a, δ₀]

/-- Appendix B, Claim (`k < 12`): under `a ∈ F₂(10⁻⁹)` and `Pr[|X| ≥ 1] < 7 / 32`, the 1-indexed
first small index `k = bigCount + 1` satisfies `k < 12`. -/
theorem claim_f2_k_lt_12
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32) :
    let h2 := hF2.two_le_length
    bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) + 1 < 12 := by
  dsimp only
  rcases f2_min_delta_props hF2 with ⟨hF2δ, _, hδ, hτ0, _, _⟩
  rcases (inFamilyF2_iff (1 / 10 ^ 9) a).mp hF2 with ⟨h2, ha, _, _, _⟩
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩; set k₀ := bigCount a τ
  by_contra hge
  have hn11 : 11 ≤ n := le_trans (by omega : 11 ≤ k₀) (bigCount_le_length a τ)
  have h1 := drop2_keyantichain (t := 9) (k := 1) (by omega) (by omega) (by omega) ha hτ0
    (by
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero]
      exact (lt_bigCount_iff ha.antitone τ ⟨2 + (9 - 1 + 0), by omega⟩).mp (by dsimp; omega))
  rw [show Nat.sumLargestChoose 1 9 = 126 by rw [Nat.sumLargestChoose_def]; decide] at h1
  have hp1 : (193 / 256 : ℝ) ≤ tailP1 h2 a := by rw [tailP1_apply]; exact le_trans (by norm_num) h1
  exact f2_tail_contra hF2 hlt (by linarith [(cor_f2_startfrom hD51 hF2δ hδ).2])

/-- Appendix B, Claim (`k < 8`): under `a ∈ F₂(10⁻⁹)` and `Pr[|X| ≥ 1] < 7 / 32`, the 1-indexed
first small index `k = bigCount + 1` satisfies `k < 8`. -/
theorem claim_f2_k_lt_8
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32) :
    let h2 := hF2.two_le_length
    bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) + 1 < 8 := by
  classical
  dsimp only
  rcases f2_min_delta_props hF2 with ⟨hF2δ, hδ0, hδ, hτ0, _, _⟩
  rcases (inFamilyF2_iff _ a).mp hF2δ with ⟨h2, ha, _, ha0δ, ha1δ⟩
  have h3 := hF2.three_le_length
  set δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩; set k₀ := bigCount a τ
  have hk_lt11 : k₀ < 11 := by
    have h := claim_f2_k_lt_12 hD51 hF2 hlt; change k₀ + 1 < 12 at h; omega
  have hsmall : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 < 328 * δ ^ 2 :=
    claim_f2_toomanysmall hD51 hF2 hlt
  have hvc := claim_f2_veryclose hD51 hF2 hlt
  change ∃ hk : k₀ - 1 < n, a ⟨2, by omega⟩ - a ⟨k₀ - 1, hk⟩ < τ ∧
    a ⟨2, by omega⟩ - a ⟨k₀ - 1, hk⟩ < 2 * δ at hvc
  rcases hvc with ⟨hk_lt_n, _, hclose⟩
  by_contra hge
  have hk7 : 7 ≤ k₀ := by omega
  have hn7 : 7 ≤ n := le_trans hk7 (bigCount_le_length a τ)
  let Mid : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1 ∧ i.1 < k₀
  have hMid_sum : 4 / 9 - 2 / 3 * δ - 330 * δ ^ 2 < ∑ i ∈ Mid, a i ^ 2 := by
    have hdrop := f2_sum_sq_drop2_ge hF2δ hδ
    have hdrop_eq : ∑ j : Fin (n - 2), dropWeights 2 a j ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), a i ^ 2 := by
      simpa only [show (Finset.univ.filter fun j : Fin (n - 2) ↦ 2 ≤ 2 + j.1) = Finset.univ by
        ext j; simp] using sum_sq_drop2_filter_eq (k₀ := 2) (le_refl 2) a
    have hsplit : ∑ i ∈ Mid, a i ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), a i ^ 2 := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2' ↦ by omega)]
      congr 1; ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    linarith
  have hMid_card : Mid.card ≤ 8 := by
    let emb : Fin (k₀ - 2) ↪ Fin n :=
      ⟨fun j ↦ ⟨2 + j.1, by omega⟩,
        fun j₁ j₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have heq : Mid = Finset.univ.map emb := by
      ext i; simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨i.1 - 2, by omega⟩, Fin.ext (show 2 + (i.1 - 2) = i.1 by omega)⟩,
        fun ⟨j, hj⟩ ↦ by
          subst hj; exact ⟨by change 2 ≤ 2 + j.1; omega, by change 2 + j.1 < k₀; omega⟩⟩
    rw [heq, Finset.card_map, Finset.card_fin]; omega
  have hMid_le : ∑ i ∈ Mid, a i ^ 2 ≤ 8 * a ⟨2, by omega⟩ ^ 2 := by
    calc ∑ i ∈ Mid, a i ^ 2 ≤ ∑ _ ∈ Mid, a ⟨2, by omega⟩ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ by
            have hle : a i ≤ a ⟨2, by omega⟩ :=
              ha.antitone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2.1)
            nlinarith [ha.pos i]
      _ = (Mid.card : ℝ) * a ⟨2, by omega⟩ ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 8 * a ⟨2, by omega⟩ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hMid_card) (sq_nonneg _)
  have ha2_lb : 2 / 9 + 3 * δ < a ⟨2, by omega⟩ := by nlinarith [ha.pos ⟨2, by omega⟩]
  have hak_lb : 2 / 9 + δ < a ⟨k₀ - 1, hk_lt_n⟩ := by linarith
  have hge_lb : ∀ idx : Fin n, idx.1 ≤ 6 → 2 / 9 + δ < a idx := fun idx hidx ↦
    hak_lb.trans_le (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
  have ha0' := abs_le.mp ha0δ; have ha1' := abs_le.mp ha1δ
  have hp2_ge : (7 / 32 : ℝ) ≤ tailP2 h2 a := by
    have h := drop2_keyantichain (t := 5) (k := 3) (by omega) (by omega) (by omega) ha
      (by linarith : 0 < 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩)
      (by
        rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        linarith [hge_lb ⟨4, by omega⟩ (by dsimp; omega), hge_lb ⟨5, by omega⟩ (by dsimp; omega),
          hge_lb ⟨6, by omega⟩ (by dsimp; omega)])
    rw [show Nat.sumLargestChoose 3 5 = 25 by rw [Nat.sumLargestChoose_def]; decide] at h
    rw [tailP2_apply]; exact le_trans (by norm_num) h
  have hp1_ge : (11 / 16 : ℝ) ≤ tailP1 h2 a := by
    have h := drop2_keyantichain (t := 5) (k := 1) (by omega) (by omega) (by omega) ha hτ0
      (by
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero]
        exact (lt_bigCount_iff ha.antitone τ ⟨2 + (5 - 1 + 0), by omega⟩).mp (by dsimp; omega))
    rw [show Nat.sumLargestChoose 1 5 = 10 by rw [Nat.sumLargestChoose_def]; decide] at h
    rw [tailP1_apply]; exact le_trans (by norm_num) h
  exact f2_tail_contra hF2 hlt (by linarith)

/-- Appendix B, Claim (`k ≥ 7`): under `a ∈ F₂(10⁻⁹)` and `Pr[|X| ≥ 1] < 7 / 32`, the 1-indexed
first small index `k = bigCount + 1` satisfies `7 ≤ k` (and hence `k = 7`). -/
theorem claim_f2_k_ge_7
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a)
    (hlt : cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} < 7 / 32) :
    let h2 := hF2.two_le_length
    7 ≤ bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩) + 1 := by
  classical
  dsimp only
  rcases f2_min_delta_props hF2 with ⟨hF2δ, hδ0, hδ, _, _, _⟩
  rcases (inFamilyF2_iff _ a).mp hF2δ with ⟨h2, ha, _, _, ha1δ⟩
  set δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
  set k₀ := bigCount a (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
  have hsmall : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 < 328 * δ ^ 2 :=
    claim_f2_toomanysmall hD51 hF2 hlt
  by_contra hlt7
  have htail5 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 5 ≤ i.1), a i ^ 2 < 328 * δ ^ 2 :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      fun _ _ _ ↦ sq_nonneg _) hsmall
  let S25 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.1 ∧ i.1 < 5
  have hsplit : (1 : ℝ) = a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + (∑ i ∈ S25, a i ^ 2) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 5 ≤ i.1), a i ^ 2 := by
    have h1 : (1 : ℝ) = (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 5), a i ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 5 ≤ i.1), a i ^ 2 := by
      rw [← ha.sum_sq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < 5)]
      congr 2; ext i; simp [not_lt]
    rw [h1, show (Finset.univ.filter fun i : Fin n ↦ i.1 < 5) =
        ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩} : Finset (Fin n)) ∪ S25 by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, S25, Fin.ext_iff]; omega,
      Finset.sum_union (by simp [S25]), Finset.sum_pair (by simp)]
  have ha1' := abs_le.mp ha1δ
  have hS25_sum : ∑ i ∈ S25, a i < 1 := by
    by_cases h5 : 5 ≤ n
    · rw [show S25 = {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} by
        ext i; simp only [S25, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      by_contra hge1; push Not at hge1
      linarith [seven_div_32_le_of_sum_three_ge_one h5 ha (by linarith)]
    · have hcard : S25.card ≤ 2 := by
        have hle := Finset.card_le_card (show S25 ⊆ Finset.univ \ {⟨0, by omega⟩, ⟨1, by omega⟩}
          from fun i hi ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
              true_and, Fin.ext_iff, S25, Finset.mem_filter] at hi ⊢; omega)
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair (by simp)]
          at hle; omega
      calc ∑ i ∈ S25, a i ≤ ∑ _ ∈ S25, a ⟨1, by omega⟩ := Finset.sum_le_sum fun i hi ↦
              ha.antitone (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hi).2.1; omega))
        _ = (S25.card : ℝ) * a ⟨1, by omega⟩ := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / 3 + δ) := by
            have hc : (S25.card : ℝ) ≤ 2 := by exact_mod_cast hcard
            nlinarith [ha.pos ⟨1, by omega⟩]
        _ < 1 := by linarith
  have hS25_sq : ∑ i ∈ S25, a i ^ 2 ≤ a ⟨1, by omega⟩ * ∑ i ∈ S25, a i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi2 := (Finset.mem_filter.mp hi).2.1; rw [sq]
    exact mul_le_mul_of_nonneg_right (ha.antitone (Fin.mk_le_mk.mpr (by omega))) (ha.pos i).le
  have hdrop2 := f2_sum_sq_drop2_ge hF2δ hδ
  have hdrop2_eq := sum_sq_dropWeights 2 h2 a
  rw [ha.sum_sq, Fin.sum_univ_two, takeWeights_apply, takeWeights_apply] at hdrop2_eq
  simp only [Fin.val_zero, Fin.val_one] at hdrop2_eq; nlinarith [ha.pos ⟨1, by omega⟩]

/-! ### Appendix B: Main Proposition -/

private theorem sum_four_sq_le_four_ninths {x y z w δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 9)
    (hw0 : 0 < w) (hwz : w ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hx_le : x ≤ 1 / 3 + δ) (hsum : x + y + z < 1) :
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ≤ 4 / 9 := by
  have hw_sq : w ^ 2 ≤ z ^ 2 := by nlinarith only [hw0, hwz]
  by_cases hz : z ≤ 1 / 3 - 2 * δ
  · have hxy : x ^ 2 + y ^ 2 ≤ (1 / 3 + δ) * (x + y) := by
      nlinarith only [hw0, hwz, hzy, hyx, hx_le]
    have h2z : 2 * z ^ 2 ≤ 2 * (1 / 3 - 2 * δ) * z := by nlinarith only [hw0, hwz, hz]
    nlinarith only [hw_sq, hxy, h2z, hsum, hz, hδ0, hδ]
  · push Not at hz
    set u := x - 1 / 3 with hu
    set v := y - 1 / 3 with hv
    set t := z - 1 / 3 with ht
    have ht0 : t ≤ 0 := by linarith
    have hu_sq : u ^ 2 ≤ 4 * t ^ 2 := by nlinarith only [hu, hv, ht, hzy, hyx, hsum, ht0]
    have hv_sq : v ^ 2 ≤ 4 * t ^ 2 := by nlinarith only [hu, hv, ht, hzy, hyx, hsum, ht0]
    have hquad : u ^ 2 + v ^ 2 + 2 * t ^ 2 ≤ -(2 / 3) * t := by
      nlinarith only [hu_sq, hv_sq, hz, ht, ht0, hδ]
    have hid : x ^ 2 + y ^ 2 + 2 * z ^ 2 - 4 / 9 =
        (2 / 3) * (u + v + 2 * t) + (u ^ 2 + v ^ 2 + 2 * t ^ 2) := by simp only [u, v, t]; ring
    linarith

/-- Appendix B, Proposition: assuming the grid bound
`D(0.51, 1.01) ≥ 1 / 16` (`hD51`), every weight vector `a ∈ F₂(10⁻⁹)` satisfies
`Pr[X ≥ 1] ≥ 7 / 64`. -/
theorem prop_secondpart_of_D
    (hD51 : ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ),
      IsNormalizedWeights w → w ⟨0, by omega⟩ ≤ 51 / 100 →
        (1 / 16 : ℝ) ≤ cubeProb {ω | 101 / 100 < cubeRademacherSum w ω})
    {n : ℕ} {a : Fin n → ℝ} (hF2 : InFamilyF2 (1 / 10 ^ 9) a) :
    (7 / 64 : ℝ) ≤ cubeProb {ω | 1 ≤ cubeRademacherSum a ω} := by
  classical
  rw [cubeProb_ge_eq_half_abs_ge a (by norm_num : (0 : ℝ) < 1)]
  suffices h : (7 / 32 : ℝ) ≤ cubeProb {ω | 1 ≤ |cubeRademacherSum a ω|} by linarith
  by_contra hlt; push Not at hlt
  rcases f2_min_delta_props hF2 with ⟨hF2δ, hδ0, hδ, _, _, htight⟩
  rcases (inFamilyF2_iff _ a).mp hF2δ with ⟨h2, ha, _, ha0δ, ha1δ⟩
  set δ := max |a ⟨0, by omega⟩ - 2 / 3| |a ⟨1, by omega⟩ - 1 / 3|
  set τ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩; set k₀ := bigCount a τ
  have hk_lt8 : k₀ + 1 < 8 := claim_f2_k_lt_8 hD51 hF2 hlt
  have hk_ge7 : 7 ≤ k₀ + 1 := claim_f2_k_ge_7 hD51 hF2 hlt
  have hk6 : k₀ = 6 := by omega
  have hn6 : 6 ≤ n := hk6 ▸ bigCount_le_length a τ
  have hsmall : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 6 ≤ i.1), a i ^ 2 < 328 * δ ^ 2 := by
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k₀ ≤ i.1), a i ^ 2 < 328 * δ ^ 2 :=
      claim_f2_toomanysmall hD51 hF2 hlt
    rwa [hk6] at h0
  have hsplit : (1 : ℝ) = a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 +
      a ⟨3, by omega⟩ ^ 2 + a ⟨4, by omega⟩ ^ 2 + a ⟨5, by omega⟩ ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 6 ≤ i.1), a i ^ 2 := by
    have h1 : (1 : ℝ) = (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 6), a i ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 6 ≤ i.1), a i ^ 2 := by
      rw [← ha.sum_sq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < 6)]
      congr 2; ext i; simp [not_lt]
    rw [h1, show (Finset.univ.filter fun i : Fin n ↦ i.1 < 6) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}
        by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  have ha0' := abs_le.mp ha0δ; have ha1' := abs_le.mp ha1δ
  rcases htight with ha0_eq | ha1_eq
  · have hsum3 : a ⟨2, by omega⟩ + a ⟨3, by omega⟩ + a ⟨4, by omega⟩ < 1 := by
      by_contra hge1; push Not at hge1
      linarith [seven_div_32_le_of_sum_three_ge_one (by omega) ha hge1]
    have ha2_le : a ⟨2, by omega⟩ ≤ 1 / 3 + δ := by
      have h12 : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩ := ha.antitone (Fin.mk_le_mk.mpr (by omega))
      linarith [ha1'.2]
    have h4sq := sum_four_sq_le_four_ninths hδ0 hδ (ha.pos ⟨5, by omega⟩)
      (ha.antitone (Fin.mk_le_mk.mpr (by omega : 4 ≤ 5)))
      (ha.antitone (Fin.mk_le_mk.mpr (by omega : 3 ≤ 4)))
      (ha.antitone (Fin.mk_le_mk.mpr (by omega : 2 ≤ 3))) ha2_le hsum3
    have ha1_sq : a ⟨1, by omega⟩ ^ 2 ≤ (1 / 3 + δ) ^ 2 := by
      nlinarith only [ha.pos ⟨1, by omega⟩, ha1'.2]
    nlinarith only [hsplit, hsmall, ha0_eq, ha1_sq, h4sq, hδ0, hδ]
  · have hle1 : ∀ j : Fin 4, a ⟨j.1 + 2, by omega⟩ ^ 2 ≤ (1 / 3 - δ) ^ 2 := fun j ↦ by
      have hj : a ⟨j.1 + 2, by omega⟩ ≤ 1 / 3 - δ := by
        rw [← ha1_eq]; exact ha.antitone (Fin.mk_le_mk.mpr (show 1 ≤ j.1 + 2 by omega))
      nlinarith only [hj, ha.pos ⟨j.1 + 2, by omega⟩]
    have ha0_sq : a ⟨0, by omega⟩ ^ 2 ≤ (2 / 3 + δ) ^ 2 := by
      nlinarith only [ha.pos ⟨0, by omega⟩, ha0'.2]
    have ha2_sq : a ⟨2, by omega⟩ ^ 2 ≤ (1 / 3 - δ) ^ 2 := by simpa using hle1 0
    have ha3_sq : a ⟨3, by omega⟩ ^ 2 ≤ (1 / 3 - δ) ^ 2 := by simpa using hle1 1
    have ha4_sq : a ⟨4, by omega⟩ ^ 2 ≤ (1 / 3 - δ) ^ 2 := by simpa using hle1 2
    have ha5_sq : a ⟨5, by omega⟩ ^ 2 ≤ (1 / 3 - δ) ^ 2 := by simpa using hle1 3
    nlinarith only [hsplit, hsmall, ha0_sq, ha1_eq, ha2_sq, ha3_sq, ha4_sq, ha5_sq, hδ0, hδ]

end Papers.arxiv_2104_10005
