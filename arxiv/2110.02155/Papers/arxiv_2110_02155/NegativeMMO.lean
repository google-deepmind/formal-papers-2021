module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02155.NegativeDraws

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases

/-!
# Negative Draw Markov Models with Output and Convergence

Markov models with output (MMOs), Kleisli iteration formulas, and normalization/convergence proofs
for the multivariate negative multinomial, negative hypergeometric, and negative Pólya
distributions of Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`), covering Section 7.2.

## Main declarations

- **Negative multinomial MMO and convergence**:
  `NegMnState`, `negMnMMO`, `negMnMMO_def`, `negMnMMO_apply_inl`, `negMnMMO_apply_inr`,
  `negMnMMOIter_inl_seq`, `negMnMMOIter_inl_multiset`, `negMnMMOIter_inr`,
  `negMultinomial_eq_zero_of_not_supp`, `negMultinomial_zero_of_not_supp`,
  `negMnMMOIter_inl_tendsto_zero`, `hasSum_negMultinomial`, `sum_negMultinomial_eq_one`,
  `negMultinomialPMF`, `negMultinomialPMF_def`, `negMultinomialPMF_apply`.
- **Negative hypergeometric MMO and finite termination**:
  `NegHgState`, `negHgState_fst_ne_zero`, `negHgState_tsub_single`, `negHgMMO`, `negHgMMO_def`,
  `negHgMMO_apply_inl`, `negHgMMO_apply_inr`, `negHgMMOIter_inl_seq`, `negHgMMOIter_inl_multiset`,
  `negHgMMOIter_inr`, `negHgMMOIter_support_inr`, `sum_negHypergeometric_eq_one`,
  `hasSum_negHypergeometric`, `tsum_negHypergeometric_eq_one`, `negHypergeometricPMF`,
  `negHypergeometricPMF_def`, `negHypergeometricPMF_apply`.
- **Negative Pólya MMO and convergence**:
  `NegPlState`, `negPlState_fst_ne_zero`, `negPlState_step`, `negPlMMO`, `negPlMMO_def`,
  `negPlMMO_apply_inl`, `negPlMMO_apply_inr`, `negPlMMOIter_inl_seq`, `negPlMMOIter_inl_multiset`,
  `negPlMMOIter_inr`, `negPlMMOIter_inl_tendsto_zero`, `hasSum_negPolya`, `sum_negPolya_eq_one`,
  `negPolyaPMF`, `negPolyaPMF_def`, `negPolyaPMF_apply`.

## Source correspondence

- **Section 7.2**:
  - Multinomial MMO: `NegMnState`, `negMnMMO`, `negMnMMOIter_inl_seq`,
    `negMnMMOIter_inl_multiset`, `negMnMMOIter_inr`, `sum_negMultinomial_eq_one`,
    `negMultinomialPMF`.
  - Hypergeometric MMO: `NegHgState`, `negHgMMO`,
    `negHgMMOIter_inl_seq`, `negHgMMOIter_inl_multiset`, `negHgMMOIter_inr`,
    `negHgMMOIter_support_inr`, `sum_negHypergeometric_eq_one`, `negHypergeometricPMF`.
  - Pólya MMO: `NegPlState`, `negPlMMO`, `negPlMMOIter_inl_seq`,
    `negPlMMOIter_inl_multiset`, `negPlMMOIter_inr`, `sum_negPolya_eq_one` (generalizing
    Definition `\label{NegativeDstDefPolya}`'s `υ ≥ 1` to `τ.support ⊆ υ.support`, matching
    `\label{NegPolyaDiag}`), `negPolyaPMF`.

## Formalization Notes

- **Section 7, Definition `\label{NegativeDstDef}` item `\eqref{NegativeDstDefMulnom}`
  (lines 3032--3042) & Section 7.2 (`\label{NegMulnomDiag}`, lines 3800--3825)**: states
  negative multinomial normalization for arbitrary `ω ∈ Dst(X)` and nonzero target tubes `τ`,
  without requiring `(τ.support : Set X) ⊆ ω.support`. When `ω x = 0` for some `x ∈ τ.support`,
  `negMultinomial_eq_zero_of_not_supp` shows all weights vanish, and
  `negMultinomial_zero_of_not_supp` verifies total mass `0` for `τ = 1|0⟩ + 1|1⟩` and `ω = 1|0⟩`
  on `Fin 2`. `hasSum_negMultinomial` and `negMultinomialPMF` add the necessary condition
  `(τ.support : Set X) ⊆ ω.support`.
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal Finset

noncomputable section

section CommonHelpers

private def sigmaFinConsEquiv (X : Type*) (n : ℕ) :
    (Σ _ : X, (Fin n → X)) ≃ (Fin (n + 1) → X) where
  toFun p := Fin.cons p.1 p.2
  invFun w := ⟨w 0, Fin.tail w⟩
  left_inv p := by simp
  right_inv := Fin.cons_self_tail

private lemma sigmaFinConsEquiv_apply (X : Type*) (n : ℕ) (x : X) (v : Fin n → X) :
    sigmaFinConsEquiv X n ⟨x, v⟩ = Fin.cons x v := rfl

private lemma tsub_eq_single_iff {X : Type*} {τ φ : X →₀ ℕ} {x : X} :
    τ - φ = Finsupp.single x 1 ↔ x ∈ τ.support ∧ τ - Finsupp.single x 1 ≤ φ ∧ φ x = τ x - 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hle, hφx⟩ ↦ ?_⟩
  · have hxx := DFunLike.congr_fun h x
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hxx
    refine ⟨Finsupp.mem_support_iff.mpr (by omega), fun y ↦ ?_, by omega⟩
    by_cases hy : y = x
    · subst hy; simp [Finsupp.tsub_apply]; omega
    · have hyy := DFunLike.congr_fun h y
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy] at hyy
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy, Nat.sub_zero]; omega
  · have hτx : 1 ≤ τ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    ext y; by_cases hy : y = x
    · subst hy; simp [Finsupp.tsub_apply, hφx]; omega
    · have hle_y := hle y
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy, Nat.sub_zero] at hle_y
      simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy, hle_y]

private lemma tsub_single_eq_zero_iff {X : Type*} {σ : X →₀ ℕ} (hσ : σ ≠ 0) {x : X} :
    σ - Finsupp.single x 1 = 0 ↔ σ = Finsupp.single x 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, tsub_self]⟩
  have hxx : σ x ≤ 1 := Nat.sub_eq_zero_iff_le.mp
    (by simpa [Finsupp.tsub_apply] using DFunLike.congr_fun h x)
  have hne : σ x ≠ 0 := fun hx0 ↦ hσ <| Finsupp.ext fun y ↦ by
    by_cases hy : y = x
    · exact hy ▸ hx0
    · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy] using DFunLike.congr_fun h y
  ext y; by_cases hy : y = x
  · rw [hy, Finsupp.single_eq_same]; omega
  · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy] using DFunLike.congr_fun h y

private lemma tsub_ne_zero_iff_exists_lt {X : Type*} {τ χ : X →₀ ℕ} :
    τ - χ ≠ 0 ↔ ∃ x ∈ τ.support, χ x < τ x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, _, hx⟩ h0 ↦ ?_⟩
  · by_contra hno; push Not at hno; apply h; ext x
    by_cases hx : x ∈ τ.support
    · simp [Finsupp.tsub_apply, hno x hx]
    · simp [Finsupp.tsub_apply, Finsupp.notMem_support_iff.mp hx]
  · have h0x := DFunLike.congr_fun h0 x; simp [Finsupp.tsub_apply] at h0x; omega

private lemma negMapStep_apply_inl {S X : Type*} [Fintype X] (μ : PMF X)
    (stop : X → Prop) [DecidablePred stop] (step : ∀ x, ¬ stop x → S) (k : ℕ) (q : S × ℕ)
    (P : X → Prop) [DecidablePred P] (hiff : ∀ x (hx : ¬ stop x), q.1 = step x hx ↔ P x)
    (hnot : ∀ x, stop x → ¬ P x) :
    (μ.map fun x ↦ if hx : stop x then Sum.inr (k + 1) else Sum.inl (step x hx, k + 1))
        (Sum.inl q) = if q.2 = k + 1 then ∑ x : X, if P x then μ x else 0 else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]; by_cases hq2 : q.2 = k + 1
  · rw [ite_eq_left hq2]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : stop x
    · rw [dite_eq_left hx]; simp [hnot x hx]
    · rw [dite_eq_right hx]
      have heq : (Sum.inl q : (S × ℕ) ⊕ ℕ) = Sum.inl (step x hx, k + 1) ↔ P x := by
        rw [Sum.inl.injEq, Prod.ext_iff, and_iff_left hq2]; exact hiff x hx
      by_cases h1 : (Sum.inl q : (S × ℕ) ⊕ ℕ) = Sum.inl (step x hx, k + 1)
      · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
  · rw [ite_eq_right hq2]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : stop x
    · rw [dite_eq_left hx]; simp
    · rw [dite_eq_right hx, ite_eq_right fun heq ↦ hq2 (Prod.ext_iff.mp (Sum.inl.inj heq)).2]

private lemma negMapStep_apply_inr {S X : Type*} [Fintype X] (μ : PMF X)
    (stop : X → Prop) [DecidablePred stop] (step : ∀ x, ¬ stop x → S) (k m : ℕ) :
    (μ.map fun x ↦ if hx : stop x then Sum.inr (k + 1) else Sum.inl (step x hx, k + 1))
        (Sum.inr m) = if m = k + 1 then ∑ x : X, if stop x then μ x else 0 else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]; by_cases hm : m = k + 1
  · rw [ite_eq_left hm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : stop x <;> simp [hx, hm]
  · rw [ite_eq_right hm]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : stop x <;> simp [hx, hm]

private lemma negMMOIter_inl_seq_gen {S X : Type*} [Fintype X]
    (c : S × ℕ → PMF ((S × ℕ) ⊕ ℕ)) (μ : S → PMF X) (stop : S → X → Prop)
    [∀ a, DecidablePred (stop a)] (step : ∀ a x, ¬ stop a x → S)
    (hc : ∀ p, c p = (μ p.1).map fun x ↦
      if hx : stop p.1 x then Sum.inr (p.2 + 1) else Sum.inl (step p.1 x hx, p.2 + 1))
    (act : ℕ → S → Prop) [∀ n a, Decidable (act n a)]
    (good : ∀ n, S → S → (Fin n → X) → Prop) [∀ n a b, DecidablePred (good n a b)]
    (wt : ∀ n, S → (Fin n → X) → ℝ≥0∞) (h_act0 : ∀ a, act 0 a)
    (h_good0 : ∀ a b, good 0 a b Fin.elim0 ↔ b = a) (h_wt0 : ∀ a, wt 0 a Fin.elim0 = 1)
    (h_stop : ∀ n a b x v, stop a x → ¬ good (n + 1) a b (Fin.cons x v))
    (h_zero : ∀ n a b x v, μ a x = 0 → good (n + 1) a b (Fin.cons x v) →
      wt (n + 1) a (Fin.cons x v) = 0)
    (h_act_succ : ∀ n a x (hx : ¬ stop a x), μ a x ≠ 0 → (act (n + 1) a ↔ act n (step a x hx)))
    (h_good_succ : ∀ n a b x (hx : ¬ stop a x) v, μ a x ≠ 0 →
      (good (n + 1) a b (Fin.cons x v) ↔ good n (step a x hx) b v))
    (h_wt_succ : ∀ n a x (hx : ¬ stop a x) v, μ a x ≠ 0 → act (n + 1) a →
      wt (n + 1) a (Fin.cons x v) = μ a x * wt n (step a x hx) v)
    (n : ℕ) (s q : S × ℕ) :
    mmoIter c n s (Sum.inl q) = if q.2 = s.2 + n ∧ act n s.1 then
      ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter (good n s.1 q.1), wt n s.1 v else 0 := by
  classical
  induction n generalizing s with
  | zero =>
    rw [mmoIter_zero_inl, add_zero]; by_cases h2 : q.2 = s.2
    · by_cases h1 : q.1 = s.1
      · rw [ite_eq_left (Prod.ext h1 h2), ite_eq_left ⟨h2, h_act0 s.1⟩, Finset.sum_filter,
          Finset.sum_eq_single Fin.elim0 (fun v _ hv ↦ absurd (Subsingleton.elim v _) hv)
            (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left ((h_good0 s.1 q.1).mpr h1), h_wt0]
      · rw [ite_eq_right (fun h ↦ h1 (congrArg Prod.fst h)), ite_eq_left ⟨h2, h_act0 s.1⟩,
          Finset.sum_filter, Finset.sum_eq_single Fin.elim0
            (fun v _ hv ↦ absurd (Subsingleton.elim v _) hv)
            (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_right (mt (h_good0 s.1 q.1).mp h1)]
    · rw [ite_eq_right (fun h ↦ h2 (congrArg Prod.snd h)), ite_eq_right (fun h ↦ h2 h.1)]
  | succ n ih =>
    rw [mmoIter_succ, hc s, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    have hterm_lhs : ∀ x : X, (Sum.elim (mmoIter c n) (fun x ↦ PMF.pure (Sum.inr x))
        (if hx : stop s.1 x then Sum.inr (s.2 + 1) else Sum.inl (step s.1 x hx, s.2 + 1)))
        (Sum.inl q) = if hx : stop s.1 x then 0
          else mmoIter c n (step s.1 x hx, s.2 + 1) (Sum.inl q) := by
      intro x; by_cases hx : stop s.1 x <;> simp [hx]
    simp_rw [Function.comp_apply, hterm_lhs]; by_cases h : q.2 = s.2 + (n + 1) ∧ act (n + 1) s.1
    · rw [ite_eq_left h, Finset.sum_filter, ← Equiv.sum_comp (sigmaFinConsEquiv X n),
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : stop s.1 x
      · rw [dite_eq_left hx, mul_zero]; symm
        exact Finset.sum_eq_zero fun v _ ↦
          ite_eq_right fun hg ↦ h_stop n s.1 q.1 x v hx (sigmaFinConsEquiv_apply X n x v ▸ hg)
      · rw [dite_eq_right hx]; by_cases hμ : μ s.1 x = 0
        · rw [hμ, zero_mul]; symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
          split_ifs with hg
          · exact h_zero n s.1 q.1 x v hμ (sigmaFinConsEquiv_apply X n x v ▸ hg)
          · rfl
        · have h' : q.2 = (s.2 + 1) + n ∧ act n (step s.1 x hx) :=
            ⟨by omega, (h_act_succ n s.1 x hx hμ).mp h.2⟩
          rw [ih (step s.1 x hx, s.2 + 1), ite_eq_left h', Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hg := h_good_succ n s.1 q.1 x hx v hμ
          split_ifs with hg1 hg2 hg3
          · rw [sigmaFinConsEquiv_apply, h_wt_succ n s.1 x hx v hμ h.2]
          · exact absurd (hg.mpr hg1) (by simpa [sigmaFinConsEquiv_apply] using hg2)
          · exact absurd (hg.mp (by simpa [sigmaFinConsEquiv_apply] using hg3)) hg1
          · rw [mul_zero]
    · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · rw [mul_zero]
      · by_cases hμ : μ s.1 x = 0
        · rw [hμ, zero_mul]
        · have hnot : ¬ (q.2 = (s.2 + 1) + n ∧ act n (step s.1 x hx)) := fun ⟨h1, h2⟩ ↦
            h ⟨by omega, (h_act_succ n s.1 x hx hμ).mpr h2⟩
          rw [ih (step s.1 x hx, s.2 + 1), ite_eq_right hnot, mul_zero]

private lemma sum_seq_filter_acc_eq_multiset {X : Type*} [Fintype X] (n : ℕ)
    (P_seq : (Fin n → X) → Prop) [DecidablePred P_seq]
    (T : Finset (X →₀ ℕ)) (wt_seq : (Fin n → X) → ℝ≥0∞) (wt_ms : (X →₀ ℕ) → ℝ≥0∞)
    (hmaps : ∀ v, P_seq v → acc v ∈ T)
    (hiff : ∀ χ ∈ T, ∀ v, acc v = χ → P_seq v)
    (hfib : ∀ χ ∈ T, ∑ v ∈ accFiber n χ, wt_seq v = wt_ms χ) :
    ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter P_seq, wt_seq v = ∑ χ ∈ T, wt_ms χ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := acc) (t := T)
    (fun v hv ↦ hmaps v (Finset.mem_filter.mp hv).2)]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have heq : ((Finset.univ : Finset (Fin n → X)).filter P_seq).filter (fun v ↦ acc v = χ) =
      accFiber n χ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_accFiber_iff]
    exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hiff χ hχ v ha, ha⟩⟩
  rw [heq, hfib χ hχ]

private lemma filter_subtype_eq_congr {X α : Type*} {P : α → Prop} (T : Finset (X →₀ ℕ))
    (R : (X →₀ ℕ) → Prop) [DecidablePred R] (a : { y : α // P y })
    (valOf : (X →₀ ℕ) → α) (hP : ∀ χ, R χ → P (valOf χ)) (dflt : { y : α // P y })
    [DecidablePred fun χ ↦ R χ ∧ a.1 = valOf χ]
    [DecidablePred fun χ ↦ R χ ∧ a = if h : R χ then ⟨valOf χ, hP χ h⟩ else dflt]
    (w : (X →₀ ℕ) → ℝ≥0∞) :
    ∑ χ ∈ T.filter (fun χ ↦ R χ ∧ a.1 = valOf χ), w χ =
      ∑ χ ∈ T.filter (fun χ ↦ R χ ∧ a = if h : R χ then ⟨valOf χ, hP χ h⟩ else dflt), w χ := by
  refine Finset.sum_congr (Finset.ext fun χ ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hm, hR, hsq⟩ ↦ ⟨hm, hR, by rw [dite_eq_left hR]; exact Subtype.ext hsq⟩,
    fun ⟨hm, hR, hsq⟩ ↦ ⟨hm, hR, by rw [dite_eq_left hR] at hsq; exact congrArg Subtype.val hsq⟩⟩

private lemma tsum_sum_filter_draws_mul {S X : Type*} [DecidableEq S] (T : Finset (X →₀ ℕ))
    (m : ℕ) (w : (X →₀ ℕ) → ℝ≥0∞) (out : S → ℝ≥0∞) (q : (X →₀ ℕ) → S)
    (R : (X →₀ ℕ) → Prop) [DecidablePred R] :
    (∑' s' : S × ℕ,
      (if s'.2 = m then ∑ χ ∈ T.filter (fun χ ↦ R χ ∧ s'.1 = q χ), w χ else 0) *
        (if m + 1 = s'.2 + 1 then out s'.1 else 0)) =
      ∑ χ ∈ T.filter R, w χ * out (q χ) := by
  classical
  rw [Summable.tsum_prod' CompleteLattice.summable (fun _ ↦ CompleteLattice.summable)]
  have hswap : (∑' (a : S), ∑' (b : ℕ),
      (if b = m then ∑ χ ∈ T.filter (fun χ ↦ R χ ∧ a = q χ), w χ else 0) *
        (if m + 1 = b + 1 then out a else 0)) =
      ∑' a : S, (∑ χ ∈ T.filter (fun χ ↦ R χ ∧ a = q χ), w χ) * out a :=
    tsum_congr fun a ↦ (tsum_eq_single m fun b hb ↦ by rw [ite_eq_right hb, zero_mul]).trans
      (by simp)
  rw [hswap]
  have hcongr : ∀ a : S, (∑ χ ∈ T.filter (fun χ ↦ R χ ∧ a = q χ), w χ) * out a =
      ∑ χ ∈ T.filter R, if a = q χ then w χ * out a else 0 := fun a ↦ by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ ↦ by
      by_cases hR : R χ <;> by_cases ha : a = q χ <;> simp [hR, ha]
  simp_rw [hcongr]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun χ _ ↦
    (tsum_eq_single (q χ) fun a ha ↦ ite_eq_right ha).trans (by simp)

private lemma sum_inl_eq_sum_filter {S X : Type*} [DecidableEq S] (T : Finset (X →₀ ℕ))
    (n : ℕ) (w : (X →₀ ℕ) → ℝ≥0∞) (q : (X →₀ ℕ) → S)
    (R : (X →₀ ℕ) → Prop) [DecidablePred R] (f : S × ℕ → ℝ≥0∞)
    (hf : ∀ s', f s' = if s'.2 = n then
      ∑ χ ∈ T.filter (fun χ ↦ R χ ∧ s'.1 = q χ), w χ else 0) :
    (∑' s' : S × ℕ, f s') = ∑ χ ∈ T.filter R, w χ := by
  have h := tsum_sum_filter_draws_mul T n w (fun _ ↦ 1) q R
  simp_rw [mul_one] at h; rw [← h]
  refine tsum_congr fun s' ↦ ?_; rw [hf s']
  by_cases hs : s'.2 = n
  · rw [ite_eq_left hs, ite_eq_left (by omega : n + 1 = s'.2 + 1), mul_one]
  · rw [ite_eq_right hs, zero_mul]

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (w : β → ℝ≥0∞) :
    ∑ b ∈ s.biUnion t, w b ≤ ∑ a ∈ s, ∑ b ∈ t a, w b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ b ∈ t a ∪ s.biUnion t, w b
        = ∑ b ∈ t a, w b + ∑ b ∈ s.biUnion t \ t a, w b := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      _ ≤ ∑ b ∈ t a, w b + ∑ b ∈ s.biUnion t, w b :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
      _ ≤ ∑ b ∈ t a, w b + ∑ a' ∈ s, ∑ b ∈ t a', w b := add_le_add le_rfl ih

private lemma sum_filter_tsub_ne_zero_le {X : Type*} [DecidableEq X] (T : Finset (X →₀ ℕ))
    (w : (X →₀ ℕ) → ℝ≥0∞) (τ : X →₀ ℕ) :
    ∑ χ ∈ T.filter (fun χ ↦ τ - χ ≠ 0), w χ ≤
      ∑ x ∈ τ.support, ∑ j ∈ Finset.range (τ x), ∑ χ ∈ T.filter (fun χ ↦ χ x = j), w χ := by
  calc ∑ χ ∈ T.filter (fun χ ↦ τ - χ ≠ 0), w χ
      ≤ ∑ χ ∈ τ.support.biUnion (fun x ↦ (Finset.range (τ x)).biUnion
          (fun j ↦ T.filter (fun χ ↦ χ x = j))), w χ := by
        refine Finset.sum_le_sum_of_subset fun χ hχ ↦ ?_
        rw [Finset.mem_filter] at hχ
        obtain ⟨x, hx, hlt⟩ := tsub_ne_zero_iff_exists_lt.mp hχ.2
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
          ⟨χ x, Finset.mem_range.mpr hlt, Finset.mem_filter.mpr ⟨hχ.1, rfl⟩⟩⟩
    _ ≤ ∑ x ∈ τ.support, ∑ χ ∈ (Finset.range (τ x)).biUnion
          (fun j ↦ T.filter (fun χ ↦ χ x = j)), w χ := sum_biUnion_le_sum _ _ _
    _ ≤ ∑ x ∈ τ.support, ∑ j ∈ Finset.range (τ x),
          ∑ χ ∈ T.filter (fun χ ↦ χ x = j), w χ :=
        Finset.sum_le_sum fun _ _ ↦ sum_biUnion_le_sum _ _ _

private lemma sum_negDraws_eq_sum_drawsOfSize {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (τ : X →₀ ℕ) (g : (X →₀ ℕ) → X → ℝ≥0∞) :
    (∑ χ ∈ (drawsOfSize X m).filter (fun χ ↦ τ - χ ≠ 0),
      ∑ x : X, if τ - χ = Finsupp.single x 1 then g χ x else 0) =
      ∑ x ∈ τ.support, ∑ χ ∈ negDraws (m + 1) τ x, g χ x := by
  classical
  rw [Finset.sum_comm]
  have hsub : ∀ x : X, (∑ χ ∈ (drawsOfSize X m).filter (fun χ ↦ τ - χ ≠ 0),
      if τ - χ = Finsupp.single x 1 then g χ x else 0) =
      if x ∈ τ.support then ∑ χ ∈ negDraws (m + 1) τ x, g χ x else 0 := fun x ↦ by
    rw [Finset.sum_filter]
    by_cases hx : x ∈ τ.support
    · rw [ite_eq_left hx]
      have heq_sum : (∑ χ ∈ drawsOfSize X m,
          if τ - χ ≠ 0 then if τ - χ = Finsupp.single x 1 then g χ x else 0 else 0) =
          ∑ χ ∈ (drawsOfSize X m).filter (fun χ ↦ τ - χ ≠ 0 ∧ τ - χ = Finsupp.single x 1),
            g χ x := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun χ _ ↦ by split_ifs <;> simp_all
      rw [heq_sum]
      refine Finset.sum_congr (Finset.ext fun χ ↦ ?_) fun _ _ ↦ rfl
      rw [Finset.mem_filter, mem_drawsOfSize_iff, mem_negDraws_iff, Nat.add_sub_cancel,
        tsub_eq_single_iff]
      refine ⟨fun ⟨hdeg, _, heq⟩ ↦ ⟨hdeg, heq.2⟩,
        fun ⟨hdeg, hle, hχx⟩ ↦ ⟨hdeg, fun h0 ↦ ?_, ⟨hx, hle, hχx⟩⟩⟩
      have heq := tsub_eq_single_iff.mpr ⟨hx, hle, hχx⟩
      rw [h0] at heq; exact Finsupp.single_ne_zero.mpr one_ne_zero heq.symm
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun χ _ ↦ ?_
      split_ifs with h1 heq
      · exact absurd (tsub_eq_single_iff.mp heq).1 hx
      · rfl
      · rfl
  simp_rw [hsub]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma negMMOIter_inr_of_spec {S : Type*} (c : S × ℕ → PMF ((S × ℕ) ⊕ ℕ))
    (s₀ : S × ℕ) (f : ℕ → ℝ≥0∞) (hf0 : f 0 = 0)
    (h_inl_ne : ∀ K (s' : S × ℕ), s'.2 ≠ K → mmoIter c K s₀ (Sum.inl s') = 0)
    (h_inr_ne : ∀ (s' : S × ℕ) k, k ≠ s'.2 + 1 → c s' (Sum.inr k) = 0)
    (h_step : ∀ m : ℕ,
      (∑' s' : S × ℕ, mmoIter c m s₀ (Sum.inl s') * c s' (Sum.inr (m + 1))) = f (m + 1))
    (n k : ℕ) :
    mmoIter c n s₀ (Sum.inr k) = if k ≤ n then f k else 0 := by
  rcases k with _ | m
  · rcases n with _ | n
    · simp [hf0]
    · rw [mmoIter_succ_inr_eq_sum_range, hf0, ite_self]
      exact Finset.sum_eq_zero fun K _ ↦
        (tsum_congr fun s' ↦ by
          rw [h_inr_ne s' 0 (Nat.zero_ne_add_one s'.2), mul_zero]).trans tsum_zero
  · rcases n with _ | n
    · simp
    · rw [mmoIter_succ_inr_eq_sum_range]
      have hzero : ∀ K ≠ m,
          (∑' s' : S × ℕ, mmoIter c K s₀ (Sum.inl s') * c s' (Sum.inr (m + 1))) = 0 := by
        intro K hKm; refine (tsum_congr fun s' ↦ ?_).trans tsum_zero
        by_cases hs : s'.2 = K
        · rw [h_inr_ne s' (m + 1) (by omega), mul_zero]
        · rw [h_inl_ne K s' hs, zero_mul]
      by_cases hm : m ≤ n
      · rw [ite_eq_left (by omega : m + 1 ≤ n + 1), ← h_step m]
        exact Finset.sum_eq_single m (fun K _ hKm ↦ hzero K hKm)
          fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right (by omega)]
        exact Finset.sum_eq_zero fun K hK ↦
          hzero K (fun hKm ↦ hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hKm ▸ hK))))

private lemma tsum_inl_mul_inr_eq_sum_negDraws {S X : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq S] (T : Finset (X →₀ ℕ)) (m : ℕ) (τ : X →₀ ℕ) (w : (X →₀ ℕ) → ℝ≥0∞)
    (q : (X →₀ ℕ) → S) (inlFn inrFn : S × ℕ → ℝ≥0∞) (out : S → ℝ≥0∞)
    (stepW : S → X → ℝ≥0∞) (τ_of : S → (X →₀ ℕ)) (g : (X →₀ ℕ) → X → ℝ≥0∞)
    (h_inl : ∀ s', inlFn s' = if s'.2 = m then
      ∑ χ ∈ T.filter (fun χ ↦ τ - χ ≠ 0 ∧ s'.1 = q χ), w χ else 0)
    (h_inr : ∀ s', inrFn s' = if m + 1 = s'.2 + 1 then out s'.1 else 0)
    (h_out : ∀ χ ∈ T, τ - χ ≠ 0 →
      out (q χ) = ∑ x : X, if τ_of (q χ) - Finsupp.single x 1 = 0 then stepW (q χ) x else 0)
    (h_τ : ∀ χ ∈ T, τ - χ ≠ 0 → τ_of (q χ) = τ - χ)
    (h_mul : ∀ χ ∈ T, τ - χ ≠ 0 → ∀ x : X, τ - χ = Finsupp.single x 1 →
      w χ * stepW (q χ) x = g χ x)
    (hT_sub : T ⊆ drawsOfSize X m)
    (h_zero : ∀ χ ∈ drawsOfSize X m, χ ∉ T → τ - χ ≠ 0 → ∀ x : X,
      τ - χ = Finsupp.single x 1 → g χ x = 0) :
    (∑' s' : S × ℕ, inlFn s' * inrFn s') =
      ∑ x ∈ τ.support, ∑ χ ∈ negDraws (m + 1) τ x, g χ x := by
  have h1 : (∑' s' : S × ℕ, inlFn s' * inrFn s') =
      ∑ χ ∈ T.filter (fun χ ↦ τ - χ ≠ 0), w χ * out (q χ) := by
    rw [← tsum_sum_filter_draws_mul T m w out q (fun χ ↦ τ - χ ≠ 0)]
    refine tsum_congr fun s' ↦ ?_; rw [h_inl s', h_inr s']
  rw [h1]
  have h2 : (∑ χ ∈ T.filter (fun χ ↦ τ - χ ≠ 0), w χ * out (q χ)) =
      ∑ χ ∈ (drawsOfSize X m).filter (fun χ ↦ τ - χ ≠ 0),
        ∑ x : X, if τ - χ = Finsupp.single x 1 then g χ x else 0 := by
    have hsub_f : T.filter (fun χ ↦ τ - χ ≠ 0) ⊆ (drawsOfSize X m).filter (fun χ ↦ τ - χ ≠ 0) :=
      Finset.filter_subset_filter _ hT_sub
    have hsub_sum : ∑ χ ∈ T.filter (fun χ ↦ τ - χ ≠ 0),
          (∑ x : X, if τ - χ = Finsupp.single x 1 then g χ x else 0) =
        ∑ χ ∈ (drawsOfSize X m).filter (fun χ ↦ τ - χ ≠ 0),
          ∑ x : X, if τ - χ = Finsupp.single x 1 then g χ x else 0 := by
      refine Finset.sum_subset hsub_f fun χ hχ hnot ↦ ?_
      obtain ⟨hdm, hR⟩ := Finset.mem_filter.mp hχ
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with heq
      · exact h_zero χ hdm (fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hmem, hR⟩)) hR x heq
      · rfl
    rw [← hsub_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    obtain ⟨hT, hR⟩ := Finset.mem_filter.mp hχ
    rw [h_out χ hT hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [h_τ χ hT hR, mul_ite, mul_zero]; simp_rw [tsub_single_eq_zero_iff hR]
    split_ifs with heq
    · exact h_mul χ hT hR x heq
    · rfl
  rw [h2, sum_negDraws_eq_sum_drawsOfSize m τ g]

private lemma sum_mmoIter_inl_add_sum_range_inr {S : Type*} (c : S × ℕ → PMF ((S × ℕ) ⊕ ℕ))
    (s₀ : S × ℕ) (n : ℕ) (f : ℕ → ℝ≥0∞)
    (hinr : ∀ k : ℕ, mmoIter c n s₀ (Sum.inr k) = if k ≤ n then f k else 0) :
    (∑' s' : S × ℕ, mmoIter c n s₀ (Sum.inl s')) + ∑ k ∈ Finset.range (n + 1), f k = 1 := by
  have hsum : (∑' s' : S × ℕ, mmoIter c n s₀ (Sum.inl s')) +
      (∑' k : ℕ, mmoIter c n s₀ (Sum.inr k)) = 1 := by
    rw [← Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, PMF.tsum_coe]
  have htsum_inr : (∑' k : ℕ, mmoIter c n s₀ (Sum.inr k)) = ∑ k ∈ Finset.range (n + 1), f k := by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hinr k, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k hk; rw [Finset.mem_range, not_lt] at hk; rw [hinr k, ite_eq_right (by omega)]
  rwa [htsum_inr] at hsum

private lemma hasSum_of_surv_tendsto_zero {surv f : ℕ → ℝ≥0∞}
    (hbal : ∀ n : ℕ, surv n + ∑ k ∈ Finset.range (n + 1), f k = 1)
    (htend : Filter.Tendsto surv Filter.atTop (nhds 0)) :
    HasSum f 1 := by
  have htsum_le : ∑' k : ℕ, f k ≤ 1 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun n ↦ (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n))).trans
      (le_add_self.trans (hbal n).le)
  have hle_tsum : 1 ≤ ∑' k : ℕ, f k := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (htend.eventually
      (gt_mem_nhds (tsub_pos_iff_lt.mpr ha))))
    have hgt : a < ∑ k ∈ Finset.range (N + 1), f k := by
      by_contra hle; push Not at hle
      have h1 : surv N + ∑ k ∈ Finset.range (N + 1), f k ≤ surv N + a := add_le_add le_rfl hle
      have h2 : surv N + a < (1 - a) + a :=
        ENNReal.add_lt_add_right (ne_top_of_lt (ha.trans ENNReal.one_lt_top)) (hN N le_rfl)
      rw [hbal N] at h1; rw [tsub_add_cancel_of_le ha.le] at h2
      exact lt_irrefl 1 (h1.trans_lt h2)
    exact hgt.le.trans (sum_le_tsum (Finset.range (N + 1)))
  rw [← le_antisymm htsum_le hle_tsum]
  exact CompleteLattice.summable.hasSum

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ennreal_nat_div_eq {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) = (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have h1 := ENNReal.mul_div_mul_left (a : ℝ≥0∞) (b : ℝ≥0∞)
    (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top d)
  have h2 := ENNReal.mul_div_mul_left (c : ℝ≥0∞) (d : ℝ≥0∞)
    (Nat.cast_ne_zero.mpr hb) (ENNReal.natCast_ne_top b)
  rw [← h1, ← h2, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    show d * a = b * c by linarith, mul_comm d b]

private lemma ennreal_nat_div_le {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≤ c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hbd : b * d ≠ 0 := Nat.mul_ne_zero hb hd
  rw [ennreal_nat_div_eq hb hbd (a := a) (b := b) (c := a * d) (d := b * d) (by ring),
    ennreal_nat_div_eq hd hbd (a := c) (b := d) (c := c * b) (d := b * d) (by ring)]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

private lemma tendsto_ennreal_nat_div_add (C b : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (C : ℝ≥0∞) / ((b + n : ℕ) : ℝ≥0∞)) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (C : ℝ) / ((b + n : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.add_comm] using
      (tendsto_const_div_pow (C : ℝ) 1 one_ne_zero).comp (Filter.tendsto_add_atTop_nat b)
  have hof : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((C : ℝ) / ((b + n : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  refine hof.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hpos : (0 : ℝ) < ((b + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b + n)
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end CommonHelpers

section NegativeMultinomialMMO

/-- State space `(τ, k)` for the negative multinomial MMO, pairing nonzero remaining tube counts
`τ : X →₀ ℕ` (`τ ≠ 0`) with elapsed draw count `k : ℕ`. -/
abbrev NegMnState (X : Type*) : Type _ := { τ : X →₀ ℕ // τ ≠ 0 } × ℕ

/-- Negative multinomial Markov model with output
`negMnMMO ω : NegMnState X → PMF (NegMnState X ⊕ ℕ)`. -/
def negMnMMO {X : Type*} (ω : PMF X) (s : NegMnState X) : PMF (NegMnState X ⊕ ℕ) :=
  let _ : DecidableEq X := Classical.decEq X
  ω.map fun x ↦ if h : s.1.1 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
    else Sum.inl (⟨s.1.1 - Finsupp.single x 1, h⟩, s.2 + 1)

theorem negMnMMO_def {X : Type*} (ω : PMF X) (s : NegMnState X) :
    negMnMMO ω s = (let _ : DecidableEq X := Classical.decEq X
      ω.map fun x ↦ if h : s.1.1 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
        else Sum.inl (⟨s.1.1 - Finsupp.single x 1, h⟩, s.2 + 1)) := by rfl

private lemma negMnMMO_eq_map {X : Type*} [DecidableEq X] (ω : PMF X) (s : NegMnState X) :
    negMnMMO ω s = ω.map fun x ↦ if h : s.1.1 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
      else Sum.inl (⟨s.1.1 - Finsupp.single x 1, h⟩, s.2 + 1) := by
  rw [negMnMMO_def]; exact congrArg (fun f ↦ PMF.map f ω) (funext fun x ↦ by split_ifs <;> rfl)

/-- Left-component (transition) probability of `negMnMMO ω s` at successor state `q`. -/
theorem negMnMMO_apply_inl {X : Type*} [Fintype X] [DecidableEq X] (ω : PMF X)
    (s q : NegMnState X) :
    negMnMMO ω s (Sum.inl q) = if q.2 = s.2 + 1 then
      ∑ x : X, if q.1.1 = s.1.1 - Finsupp.single x 1 then ω x else 0 else 0 := by
  rw [negMnMMO_eq_map]
  exact negMapStep_apply_inl ω (fun x ↦ s.1.1 - Finsupp.single x 1 = 0)
    (fun x hx ↦ (⟨s.1.1 - Finsupp.single x 1, hx⟩ : { τ : X →₀ ℕ // τ ≠ 0 })) s.2 q
    (fun x ↦ q.1.1 = s.1.1 - Finsupp.single x 1)
    (fun _ _ ↦ Subtype.ext_iff) (fun x hx h ↦ q.1.2 (h.trans hx))

/-- Right-component (output) probability of `negMnMMO ω s` at draw count `m`. -/
@[simp]
theorem negMnMMO_apply_inr {X : Type*} [Fintype X] [DecidableEq X] (ω : PMF X)
    (s : NegMnState X) (m : ℕ) :
    negMnMMO ω s (Sum.inr m) =
      if m = s.2 + 1 then ∑ x : X, if s.1.1 - Finsupp.single x 1 = 0 then ω x else 0 else 0 := by
  rw [negMnMMO_eq_map]
  exact negMapStep_apply_inr ω (fun x ↦ s.1.1 - Finsupp.single x 1 = 0)
    (fun x hx ↦ (⟨s.1.1 - Finsupp.single x 1, hx⟩ : { τ : X →₀ ℕ // τ ≠ 0 })) s.2 m

/-- Sequence-level formula for the `n`-step transition probability of `negMnMMO ω`. -/
theorem negMnMMOIter_inl_seq {X : Type*} [Fintype X] [DecidableEq X] (ω : PMF X) (n : ℕ)
    (s q : NegMnState X) :
    mmoIter (negMnMMO ω) n s (Sum.inl q) = if q.2 = s.2 + n then
      ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter (fun v ↦ q.1.1 = s.1.1 - acc v),
        iidPMF n ω v else 0 := by
  simpa using negMMOIter_inl_seq_gen (negMnMMO ω) (fun _ ↦ ω)
    (fun a x ↦ a.1 - Finsupp.single x 1 = 0) (fun a x hx ↦ ⟨a.1 - Finsupp.single x 1, hx⟩)
    (fun p ↦ negMnMMO_eq_map ω p) (fun _ _ ↦ True) (fun n a b v ↦ b.1 = a.1 - acc v)
    (fun n _ v ↦ iidPMF n ω v) (fun _ ↦ trivial) (fun a b ↦ by simp [acc_zero, Subtype.ext_iff])
    (fun _ ↦ by simp [iidPMF_apply])
    (fun n a b x v hx hg ↦ b.2 (by rw [hg, acc_cons, ← tsub_tsub, hx, zero_tsub]))
    (fun n _ _ x v hμ _ ↦ by simp [iidPMF_apply, Fin.prod_univ_succ, hμ])
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun n a b x hx v _ ↦ by dsimp; rw [acc_cons, ← tsub_tsub])
    (fun n a x hx v _ _ ↦ by simp [iidPMF_apply, Fin.prod_univ_succ]) n s q

/-- Multiset-level formula for the `n`-step transition probability of `negMnMMO ω`. -/
theorem negMnMMOIter_inl_multiset {X : Type*} [Fintype X] [DecidableEq X] (ω : PMF X) (n : ℕ)
    (s q : NegMnState X) :
    mmoIter (negMnMMO ω) n s (Sum.inl q) = if q.2 = s.2 + n then
      ∑ χ ∈ (drawsOfSize X n).filter (fun χ ↦ s.1.1 - χ ≠ 0 ∧ q.1.1 = s.1.1 - χ),
        multinomialPMF n ω χ else 0 := by
  rw [negMnMMOIter_inl_seq]; split_ifs with hq
  · exact sum_seq_filter_acc_eq_multiset n (fun v ↦ q.1.1 = s.1.1 - acc v)
      ((drawsOfSize X n).filter (fun χ ↦ s.1.1 - χ ≠ 0 ∧ q.1.1 = s.1.1 - χ))
      (iidPMF n ω) (multinomialPMF n ω)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨mem_drawsOfSize_iff.mpr (degree_acc v), hv ▸ q.1.2, hv⟩)
      (fun χ hχ v ha ↦ ha ▸ (Finset.mem_filter.mp hχ).2.2)
      (fun χ _ ↦ (multinomialPMF_apply_eq_sum_accFiber_iidPMF n ω χ).symm)
  · rfl

/-- Cumulative output probability for `mmoIter (negMnMMO ω) n (⟨τ, hτ⟩, 0) (Sum.inr k)`:
equals `negMultinomial ω τ k` when `k ≤ n` and `0` otherwise. -/
theorem negMnMMOIter_inr {X : Type*} [Fintype X] (ω : PMF X) {τ : X →₀ ℕ} (hτ : τ ≠ 0)
    (n k : ℕ) :
    mmoIter (negMnMMO ω) n (⟨τ, hτ⟩, 0) (Sum.inr k) =
      if k ≤ n then negMultinomial ω τ k else 0 := by
  classical
  refine negMMOIter_inr_of_spec (negMnMMO ω) (⟨τ, hτ⟩, 0) (negMultinomial ω τ)
    (negMultinomial_zero ω τ)
    (fun K s' hs' ↦ by rw [negMnMMOIter_inl_multiset, ite_eq_right (by dsimp; omega)])
    (fun s' k hk ↦ by rw [negMnMMO_apply_inr, ite_eq_right hk]) (fun m ↦ ?_) n k
  let q : (X →₀ ℕ) → { τ' : X →₀ ℕ // τ' ≠ 0 } :=
    fun χ ↦ if h : τ - χ ≠ 0 then ⟨τ - χ, h⟩ else ⟨τ, hτ⟩
  rw [tsum_inl_mul_inr_eq_sum_negDraws (drawsOfSize X m) m τ (multinomialPMF m ω) q
    (fun s' ↦ mmoIter (negMnMMO ω) m (⟨τ, hτ⟩, 0) (Sum.inl s'))
    (fun s' ↦ negMnMMO ω s' (Sum.inr (m + 1)))
    (fun a ↦ ∑ x : X, if a.1 - Finsupp.single x 1 = 0 then ω x else 0)
    (fun _ x ↦ ω x) Subtype.val (fun χ x ↦ multinomialPMF m ω χ * ω x)
    (fun s' ↦ by
      rw [negMnMMOIter_inl_multiset, zero_add]; by_cases hs : s'.2 = m
      · rw [ite_eq_left hs, ite_eq_left hs]; exact filter_subtype_eq_congr _ _ _ _ _ _ _
      · rw [ite_eq_right hs, ite_eq_right hs])
    (fun s' ↦ negMnMMO_apply_inr ω s' (m + 1))
    (fun χ _ hR ↦ by simp only [q, dite_eq_left hR])
    (fun χ _ hR ↦ by simp only [q, dite_eq_left hR])
    (fun _ _ _ _ _ ↦ rfl) Finset.Subset.rfl (fun _ h1 h2 ↦ absurd h1 h2),
    ← negMultinomial_succ ω τ m]

/-- Whenever `τ` places positive multiplicity on a colour outside `ω.support`, all negative
multinomial weights `negMultinomial ω τ k` vanish identically. -/
theorem negMultinomial_eq_zero_of_not_supp {X : Type*} [Fintype X] (ω : PMF X) {τ : X →₀ ℕ}
    (h : ¬ (τ.support : Set X) ⊆ ω.support) (k : ℕ) : negMultinomial ω τ k = 0 := by
  classical
  obtain ⟨y, hyτ, hyω⟩ := Set.not_subset.mp h
  have hωy : ω y = 0 := by simpa [PMF.mem_support_iff] using hyω
  rcases k with _ | k
  · exact negMultinomial_zero ω τ
  · rw [negMultinomial_succ]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun φ hφ ↦ ?_
    by_cases hxy : x = y
    · rw [hxy, hωy, mul_zero]
    · have hle := (mem_negDraws_iff.mp hφ).2.1 y
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hxy), Nat.sub_zero] at hle
      have hτy : 1 ≤ τ y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hyτ))
      have hφy : φ y ≠ 0 := by omega
      by_cases hdeg : φ.degree = k
      · rw [multinomialPMF_apply_fintype k ω hdeg,
          ← Finset.mul_prod_erase Finset.univ (fun z ↦ ω z ^ φ z) (Finset.mem_univ y)]
        simp [hωy, zero_pow hφy]
      · rw [multinomialPMF_apply_of_degree_ne k ω hdeg, zero_mul]

/-- Concrete non-normalization witness: for `τ = 1|0⟩ + 1|1⟩` and `ω = 1|0⟩` on `Fin 2`,
`¬ (τ.support : Set (Fin 2)) ⊆ ω.support` and every `negMultinomial ω τ k` vanishes. -/
theorem negMultinomial_zero_of_not_supp :
    let τ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let ω : PMF (Fin 2) := PMF.pure 0
    ¬ (τ.support : Set (Fin 2)) ⊆ ω.support ∧
      (∀ k : ℕ, negMultinomial ω τ k = 0) ∧ ∑' k : ℕ, negMultinomial ω τ k = 0 := by
  intro τ ω
  have hnot : ¬ (τ.support : Set (Fin 2)) ⊆ ω.support := fun h ↦ by
    have h1 : (1 : Fin 2) ∈ (τ.support : Set (Fin 2)) :=
      Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by simp [τ]))
    have hmem : (1 : Fin 2) ∈ (PMF.pure (0 : Fin 2)).support := h h1
    simp at hmem
  have hz : ∀ k : ℕ, negMultinomial ω τ k = 0 :=
    fun k ↦ negMultinomial_eq_zero_of_not_supp ω hnot k
  exact ⟨hnot, hz, by simp_rw [hz]; exact tsum_zero⟩

private lemma sum_filter_multinomialPMF_eq_binomialPMF {X : Type*} [Fintype X] (n : ℕ)
    (ω : PMF X) (x : X) (j : ℕ) :
    ∑ χ ∈ (drawsOfSize X n).filter (fun χ ↦ χ x = j), multinomialPMF n ω χ =
      binomialPMF n (ω x) (PMF.coe_le_one ω x) j := by
  classical
  let f : X → Fin 2 := fun y ↦ if y = x then 0 else 1
  have hmap : ω.map f = binaryPMF (ω x) (PMF.coe_le_one ω x) := by
    ext i
    have h0 : (ω.map f) 0 = ω x := by
      rw [PMF.map_apply, tsum_eq_single x (fun y hy ↦ by simp [f, hy])]; simp [f]
    fin_cases i
    · simp [h0]
    · have hsum : (ω.map f) 0 + (ω.map f) 1 = 1 := by
        simpa [Fin.sum_univ_two] using (ω.map f).tsum_coe
      rw [h0] at hsum
      have h1 : (ω.map f) 1 = 1 - ω x :=
        ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top ω x) (by rwa [add_comm])
      change (ω.map f) 1 = binaryPMF (ω x) (PMF.coe_le_one ω x) 1; rw [h1, binaryPMF_one]
  have hcoord : ∀ χ : X →₀ ℕ, (Finsupp.mapDomain f χ) 0 = χ x := fun χ ↦ by
    rw [Finsupp.mapDomain, Finsupp.sum, Finset.sum_apply']; simp only [Finsupp.single_apply, f]
    by_cases hx : x ∈ χ.support
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (fun hnx ↦ absurd hx hnx)]; simp
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hx]
      intro y hy; have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [hyx]
  have hcomp : (multinomialPMF n ω).map (fun χ ↦ χ x) =
      binomialPMF n (ω x) (PMF.coe_le_one ω x) := by
    have hcongr : (fun χ ↦ χ x) = (fun ψ : Fin 2 →₀ ℕ ↦ ψ 0) ∘ Finsupp.mapDomain f :=
      funext fun χ ↦ (hcoord χ).symm
    rw [hcongr, ← PMF.map_comp, multinomialPMF_mapDomain, hmap,
      ← binomialPMF_eq_map_multinomialPMF]
  have hj := congr_arg (fun μ : PMF ℕ ↦ μ j) hcomp
  rw [PMF.map_apply, tsum_eq_sum (s := (drawsOfSize X n).filter (fun χ ↦ χ x = j))] at hj
  · rw [← hj]
    exact Finset.sum_congr rfl fun χ hχ ↦ (ite_eq_left (Finset.mem_filter.mp hχ).2.symm).symm
  · intro χ hχ
    rw [Finset.mem_filter, mem_drawsOfSize_iff, not_and] at hχ
    by_cases hdeg : χ.degree = n
    · exact ite_eq_right (Ne.symm (hχ hdeg))
    · rw [multinomialPMF_apply_of_degree_ne n ω hdeg, ite_self]

private lemma binomialPMF_tendsto_zero (r : ℝ≥0∞) (hr0 : 0 < r) (hr1 : r ≤ 1) (j : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ binomialPMF n r hr1 j) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨j + 1, fun n hn ↦ ?_⟩)
    dsimp only; rw [binomialPMF_apply, tsub_self, zero_pow (by omega), mul_zero]
  · have hr_top : r ≠ ⊤ := ne_top_of_lt (hr_lt.trans ENNReal.one_lt_top)
    set p : ℝ := r.toReal
    have hp0 : 0 < p := ENNReal.toReal_pos hr0.ne' hr_top
    have hp1 : p < 1 := by
      simpa [p] using (ENNReal.toReal_lt_toReal hr_top ENNReal.one_ne_top).mpr hr_lt
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    have hbound : ∀ n : ℕ, j ≤ n →
        (binomialPMF n r hr1 j).toReal ≤ (p / (1 - p)) ^ j * ((n : ℝ) ^ j * (1 - p) ^ n) := by
      intro n hn; rw [toReal_binomialPMF_apply]
      have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
      have hpow : (1 - p) ^ (n - j) = (1 - p) ^ n / (1 - p) ^ j := by
        rw [eq_div_iff (pow_ne_zero j h1p_pos.ne'), ← pow_add, Nat.sub_add_cancel hn]
      rw [hpow, div_pow]
      calc (n.choose j : ℝ) * p ^ j * ((1 - p) ^ n / (1 - p) ^ j)
          ≤ (n : ℝ) ^ j * p ^ j * ((1 - p) ^ n / (1 - p) ^ j) := by gcongr
        _ = (p ^ j / (1 - p) ^ j) * ((n : ℝ) ^ j * (1 - p) ^ n) := by ring
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (p / (1 - p)) ^ j * ((n : ℝ) ^ j * (1 - p) ^ n))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one j h1p_pos.le
        (sub_lt_self 1 hp0)).const_mul ((p / (1 - p)) ^ j)
    have hreal : Filter.Tendsto (fun n : ℕ ↦ (binomialPMF n r hr1 j).toReal)
        Filter.atTop (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (Filter.eventually_atTop.mpr ⟨j, hbound⟩) hlim
    have hof : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (binomialPMF n r hr1 j).toReal)
        Filter.atTop (nhds 0) := by simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    exact hof.congr fun n ↦ ENNReal.ofReal_toReal (PMF.apply_ne_top (binomialPMF n r hr1) j)

/-- Survival probability `∑' s', mmoIter (negMnMMO ω) n (⟨τ, hτ⟩, 0) (Sum.inl s')` converges to
`0` as `n → ∞` whenever `τ ≠ 0` and `(τ.support : Set X) ⊆ ω.support`. -/
theorem negMnMMOIter_inl_tendsto_zero {X : Type*} [Finite X] (ω : PMF X) {τ : X →₀ ℕ}
    (hτ : τ ≠ 0) (hsupp : (τ.support : Set X) ⊆ ω.support) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑' s' : NegMnState X, mmoIter (negMnMMO ω) n (⟨τ, hτ⟩, 0) (Sum.inl s'))
      Filter.atTop (nhds 0) := by
  classical
  let _ := Fintype.ofFinite X
  have hle : ∀ n : ℕ,
      (∑' s' : NegMnState X, mmoIter (negMnMMO ω) n (⟨τ, hτ⟩, 0) (Sum.inl s')) ≤
        ∑ x ∈ τ.support, ∑ j ∈ Finset.range (τ x),
          binomialPMF n (ω x) (PMF.coe_le_one ω x) j := fun n ↦ by
    rw [sum_inl_eq_sum_filter (drawsOfSize X n) n (multinomialPMF n ω)
      (fun χ ↦ if h : τ - χ ≠ 0 then ⟨τ - χ, h⟩ else ⟨τ, hτ⟩) (fun χ ↦ τ - χ ≠ 0)
      (fun s' ↦ mmoIter (negMnMMO ω) n (⟨τ, hτ⟩, 0) (Sum.inl s'))
      (fun s' ↦ by
        rw [negMnMMOIter_inl_multiset, zero_add]; by_cases hs : s'.2 = n
        · rw [ite_eq_left hs, ite_eq_left hs]; exact filter_subtype_eq_congr _ _ _ _ _ _ _
        · rw [ite_eq_right hs, ite_eq_right hs])]
    exact (sum_filter_tsub_ne_zero_le (drawsOfSize X n) (multinomialPMF n ω) τ).trans_eq
      (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦
        sum_filter_multinomialPMF_eq_binomialPMF n ω x j)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ∑ x ∈ τ.support, ∑ j ∈ Finset.range (τ x),
      binomialPMF n (ω x) (PMF.coe_le_one ω x) j) Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero τ.support _ fun x hx ↦
      tendsto_finset_sum_zero (Finset.range (τ x)) _ fun j _ ↦
        binomialPMF_tendsto_zero (ω x)
          (pos_iff_ne_zero.mpr (by simpa [PMF.mem_support_iff] using hsupp (Finset.mem_coe.mpr hx)))
          (PMF.coe_le_one ω x) j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hle

/-- Normalization of `negMultinomial ω τ` as a `HasSum` over `ℕ` when `τ ≠ 0` and
`(τ.support : Set X) ⊆ ω.support`. -/
theorem hasSum_negMultinomial {X : Type*} [Fintype X] (ω : PMF X) {τ : X →₀ ℕ} (hτ : τ ≠ 0)
    (hsupp : (τ.support : Set X) ⊆ ω.support) : HasSum (negMultinomial ω τ) 1 :=
  hasSum_of_surv_tendsto_zero
    (fun n ↦ sum_mmoIter_inl_add_sum_range_inr (negMnMMO ω) (⟨τ, hτ⟩, 0) n
      (negMultinomial ω τ) (negMnMMOIter_inr ω hτ n))
    (negMnMMOIter_inl_tendsto_zero ω hτ hsupp)

/-- Total mass of `negMultinomial ω τ` equals `1` when `τ ≠ 0` and
`(τ.support : Set X) ⊆ ω.support`. -/
theorem sum_negMultinomial_eq_one {X : Type*} [Fintype X] (ω : PMF X) {τ : X →₀ ℕ} (hτ : τ ≠ 0)
    (hsupp : (τ.support : Set X) ⊆ ω.support) : ∑' k : ℕ, negMultinomial ω τ k = 1 :=
  (hasSum_negMultinomial ω hτ hsupp).tsum_eq

/-- The multivariate negative multinomial distribution on `ℕ` for colour distribution `ω : PMF X`
and target tube `τ : X →₀ ℕ` satisfying `τ ≠ 0` and `(τ.support : Set X) ⊆ ω.support`. -/
def negMultinomialPMF {X : Type*} [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hsupp : (τ.support : Set X) ⊆ ω.support) : PMF ℕ :=
  ⟨negMultinomial ω τ, hasSum_negMultinomial ω hτ hsupp⟩

theorem negMultinomialPMF_def {X : Type*} [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hsupp : (τ.support : Set X) ⊆ ω.support) :
    negMultinomialPMF ω τ hτ hsupp = ⟨negMultinomial ω τ, hasSum_negMultinomial ω hτ hsupp⟩ := by
  rfl

@[simp, grind =]
theorem negMultinomialPMF_apply {X : Type*} [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hsupp : (τ.support : Set X) ⊆ ω.support) (k : ℕ) :
    negMultinomialPMF ω τ hτ hsupp k = negMultinomial ω τ k := by rfl

end NegativeMultinomialMMO

section NegativeHypergeometricMMO

/-- State space `((υ, τ), k)` for the negative hypergeometric MMO, pairing remaining urn `υ` and
nonzero target tube `τ ≤ υ` with elapsed draw count `k : ℕ`. -/
abbrev NegHgState (X : Type*) : Type _ :=
  { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2 ≤ p.1 } × ℕ

/-- The remaining urn `p.1` in any `NegHgState` element is nonzero because `0 ≠ p.2 ≤ p.1`. -/
theorem negHgState_fst_ne_zero {X : Type*}
    (p : { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2 ≤ p.1 }) : p.1.1 ≠ 0 := fun h0 ↦
  p.2.1 <| Finsupp.ext fun x ↦ Nat.eq_zero_of_le_zero ((p.2.2 x).trans (by simp [h0]))

/-- Updating a `NegHgState` component after drawing `x` when `p.1.2 - 1|x⟩ ≠ 0` preserves
`τ' ≤ υ'`. -/
def negHgState_tsub_single {X : Type*} (p : { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2 ≤ p.1 })
    (x : X) (hx : p.1.2 - Finsupp.single x 1 ≠ 0) :
    { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2 ≤ p.1 } :=
  ⟨(p.1.1 - Finsupp.single x 1, p.1.2 - Finsupp.single x 1), hx,
    fun y ↦ Nat.sub_le_sub_right (p.2.2 y) _⟩

/-- Negative hypergeometric Markov model with output
`negHgMMO : NegHgState X → PMF (NegHgState X ⊕ ℕ)`. -/
def negHgMMO {X : Type*} (s : NegHgState X) : PMF (NegHgState X ⊕ ℕ) :=
  let _ : DecidableEq X := Classical.decEq X
  (flrnPMF s.1.1.1 (negHgState_fst_ne_zero s.1)).map fun x ↦
    if h : s.1.1.2 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
    else Sum.inl (negHgState_tsub_single s.1 x h, s.2 + 1)

theorem negHgMMO_def {X : Type*} (s : NegHgState X) :
    negHgMMO s = (let _ : DecidableEq X := Classical.decEq X
      (flrnPMF s.1.1.1 (negHgState_fst_ne_zero s.1)).map fun x ↦
        if h : s.1.1.2 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
        else Sum.inl (negHgState_tsub_single s.1 x h, s.2 + 1)) := by rfl

private lemma negHgMMO_eq_map {X : Type*} [DecidableEq X] (s : NegHgState X) :
    negHgMMO s = (flrnPMF s.1.1.1 (negHgState_fst_ne_zero s.1)).map fun x ↦
      if h : s.1.1.2 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
      else Sum.inl (negHgState_tsub_single s.1 x h, s.2 + 1) := by
  rw [negHgMMO_def]
  exact congrArg (fun f ↦ PMF.map f _) (funext fun x ↦ by split_ifs <;> rfl)

/-- Left-component (transition) probability of `negHgMMO s` at successor state `q`. -/
theorem negHgMMO_apply_inl {X : Type*} [Fintype X] [DecidableEq X] (s q : NegHgState X) :
    negHgMMO s (Sum.inl q) =
      if q.2 = s.2 + 1 then
        ∑ x : X, if q.1.1 = (s.1.1.1 - Finsupp.single x 1, s.1.1.2 - Finsupp.single x 1) then
          flrnPMF s.1.1.1 (negHgState_fst_ne_zero s.1) x else 0
      else 0 := by
  rw [negHgMMO_eq_map]
  exact negMapStep_apply_inl (flrnPMF s.1.1.1 (negHgState_fst_ne_zero s.1))
    (fun x ↦ s.1.1.2 - Finsupp.single x 1 = 0) (fun x hx ↦ negHgState_tsub_single s.1 x hx) s.2 q
    (fun x ↦ q.1.1 = (s.1.1.1 - Finsupp.single x 1, s.1.1.2 - Finsupp.single x 1))
    (fun _ _ ↦ Subtype.ext_iff) (fun x hx h ↦ q.1.2.1 (by simpa [h] using hx))

/-- Right-component (output) probability of `negHgMMO s` at draw count `m`. -/
@[simp]
theorem negHgMMO_apply_inr {X : Type*} [Fintype X] [DecidableEq X] (s : NegHgState X) (m : ℕ) :
    negHgMMO s (Sum.inr m) =
      if m = s.2 + 1 then
        ∑ x : X, if s.1.1.2 - Finsupp.single x 1 = 0 then
          flrnPMF s.1.1.1 (negHgState_fst_ne_zero s.1) x else 0
      else 0 := by
  rw [negHgMMO_eq_map]
  exact negMapStep_apply_inr (flrnPMF s.1.1.1 (negHgState_fst_ne_zero s.1))
    (fun x ↦ s.1.1.2 - Finsupp.single x 1 = 0) (fun x hx ↦ negHgState_tsub_single s.1 x hx) s.2 m

/-- Sequence-level formula for the `n`-step transition probability of `negHgMMO`. -/
theorem negHgMMOIter_inl_seq {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ)
    (s q : NegHgState X) :
    mmoIter negHgMMO n s (Sum.inl q) =
      if h : q.2 = s.2 + n ∧ n ≤ s.1.1.1.degree then
        ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter
            (fun v ↦ acc v ≤ s.1.1.1 ∧ q.1.1.1 = s.1.1.1 - acc v ∧ q.1.1.2 = s.1.1.2 - acc v),
          ∏ i : Fin n, flrnPMF (s.1.1.1 - accPrefix v i) (tsub_accPrefix_ne_zero h.2 v i) (v i)
      else 0 := by
  let wt : ∀ (m : ℕ), { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2 ≤ p.1 } →
      (Fin m → X) → ℝ≥0∞ := fun m a v ↦
    if h : m ≤ a.1.1.degree then
      ∏ i : Fin m, flrnPMF (a.1.1 - accPrefix v i) (tsub_accPrefix_ne_zero h v i) (v i)
    else 0
  have h := negMMOIter_inl_seq_gen negHgMMO (fun a ↦ flrnPMF a.1.1 (negHgState_fst_ne_zero a))
    (fun a x ↦ a.1.2 - Finsupp.single x 1 = 0) (fun a x hx ↦ negHgState_tsub_single a x hx)
    (fun p ↦ negHgMMO_eq_map p) (fun m a ↦ m ≤ a.1.1.degree)
    (fun m a b v ↦ acc v ≤ a.1.1 ∧ b.1.1 = a.1.1 - acc v ∧ b.1.2 = a.1.2 - acc v) wt
    (fun _ ↦ Nat.zero_le _) (fun a b ↦ by simp [acc_zero, Subtype.ext_iff, Prod.ext_iff])
    (fun _ ↦ by simp [wt])
    (fun m a b x v hx hg ↦ b.2.1 (by rw [hg.2.2, acc_cons, ← tsub_tsub, hx, zero_tsub]))
    (fun m a b x v hμ hg ↦ by
      have ha0 : a.1.1 x = 0 := by
        rw [flrnPMF_apply, ENNReal.div_eq_zero_iff] at hμ
        rcases hμ with h0 | htop
        · exact_mod_cast h0
        · exact absurd htop (ENNReal.natCast_ne_top _)
      have hle := hg.1 x
      rw [acc_cons, Finsupp.add_apply, Finsupp.single_eq_same, ha0] at hle; omega)
    (fun m a x _ hμ ↦ by
      have ha0 : a.1.1 x ≠ 0 := fun hx0 ↦ hμ (by simp [flrnPMF_apply, hx0])
      have hd : (a.1.1 - Finsupp.single x 1).degree = a.1.1.degree - 1 := by
        rw [degree_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero ha0)),
          Finsupp.degree_single]
      have hpos : 1 ≤ a.1.1.degree := (Nat.pos_of_ne_zero ha0).trans_le (Finsupp.le_degree x a.1.1)
      dsimp [negHgState_tsub_single]; rw [hd]; omega)
    (fun m a b x hx v hμ ↦ by
      have hx_pos : 1 ≤ a.1.1 x :=
        Nat.pos_of_ne_zero fun hx0 ↦ hμ (by simp [flrnPMF_apply, hx0])
      dsimp [negHgState_tsub_single]; rw [acc_cons, ← tsub_tsub, ← tsub_tsub]
      refine and_congr_left' ⟨fun hle y ↦ ?_, fun hle y ↦ ?_⟩
      · have hy := hle y; by_cases hyx : y = x
        · subst hyx; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hy
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simpa [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hyx] using hy
      · have hy := hle y; by_cases hyx : y = x
        · subst hyx; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hy
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simpa [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hyx] using hy)
    (fun m a x hx v hμ hact ↦ by
      have ha0 : a.1.1 x ≠ 0 := fun hx0 ↦ hμ (by simp [flrnPMF_apply, hx0])
      have hd : (a.1.1 - Finsupp.single x 1).degree = a.1.1.degree - 1 := by
        rw [degree_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero ha0)),
          Finsupp.degree_single]
      have hact' : m ≤ (a.1.1 - Finsupp.single x 1).degree := by rw [hd]; omega
      dsimp only [wt, negHgState_tsub_single]
      rw [dite_eq_left hact, dite_eq_left hact']
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, accPrefix_zero, tsub_zero,
        accPrefix_cons_succ, ← tsub_tsub]) n s q
  rw [h]; split_ifs with h1
  · simp [wt, h1.2]
  · rfl

/-- Multiset-level formula for the `n`-step transition probability of `negHgMMO`. -/
theorem negHgMMOIter_inl_multiset {X : Type*} [Finite X] [DecidableEq X] (n : ℕ)
    (s q : NegHgState X) :
    mmoIter negHgMMO n s (Sum.inl q) =
      if h : q.2 = s.2 + n ∧ n ≤ s.1.1.1.degree then
        ∑ χ ∈ (drawsLeFinset n s.1.1.1).filter
            (fun χ ↦ s.1.1.2 - χ ≠ 0 ∧ q.1.1 = (s.1.1.1 - χ, s.1.1.2 - χ)),
          hypergeometricPMF n s.1.1.1 h.2 χ
      else 0 := by
  let _ := Fintype.ofFinite X
  rw [negHgMMOIter_inl_seq]; split_ifs with h
  · exact sum_seq_filter_acc_eq_multiset n
      (fun v ↦ acc v ≤ s.1.1.1 ∧ q.1.1.1 = s.1.1.1 - acc v ∧ q.1.1.2 = s.1.1.2 - acc v)
      ((drawsLeFinset n s.1.1.1).filter
        (fun χ ↦ s.1.1.2 - χ ≠ 0 ∧ q.1.1 = (s.1.1.1 - χ, s.1.1.2 - χ)))
      (fun v ↦
        ∏ i : Fin n, flrnPMF (s.1.1.1 - accPrefix v i) (tsub_accPrefix_ne_zero h.2 v i) (v i))
      (hypergeometricPMF n s.1.1.1 h.2)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨mem_drawsLeFinset_iff.mpr (drawsLe_iff.mpr
        ⟨degree_acc v, hv.1⟩), hv.2.2 ▸ q.1.2.1, Prod.ext hv.2.1 hv.2.2⟩)
      (fun χ hχ v ha ↦ by
        obtain ⟨hcm, _, hqe⟩ := Finset.mem_filter.mp hχ
        exact ⟨ha ▸ (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hcm)).2,
          ha ▸ congrArg Prod.fst hqe, ha ▸ congrArg Prod.snd hqe⟩)
      (fun χ hχ ↦ (hypergeometricPMF_apply_eq_sum_accFiber
        (mem_drawsLeFinset_iff.mp (Finset.mem_filter.mp hχ).1)).symm)
  · rfl

/-- Cumulative output probability for `mmoIter negHgMMO n (⟨(υ, τ), hτ, hυ⟩, 0) (Sum.inr k)`:
equals `negHypergeometric υ τ hυ k` when `k ≤ n` and `0` otherwise. -/
theorem negHgMMOIter_inr {X : Type*} [Fintype X] {υ τ : X →₀ ℕ} (hτ : τ ≠ 0) (hυ : τ ≤ υ)
    (n k : ℕ) :
    mmoIter negHgMMO n (⟨(υ, τ), hτ, hυ⟩, 0) (Sum.inr k) =
      if k ≤ n then negHypergeometric υ τ hυ k else 0 := by
  classical
  refine negMMOIter_inr_of_spec negHgMMO (⟨(υ, τ), hτ, hυ⟩, 0) (negHypergeometric υ τ hυ)
    (negHypergeometric_zero υ τ hυ)
    (fun K s' hs' ↦ by
      rw [negHgMMOIter_inl_multiset]; split_ifs with h
      · exact absurd h.1 (by dsimp; omega)
      · rfl)
    (fun s' k hk ↦ by rw [negHgMMO_apply_inr, ite_eq_right hk]) (fun m ↦ ?_) n k
  by_cases hdeg : m ≤ υ.degree
  · let q : (X →₀ ℕ) → { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2 ≤ p.1 } :=
      fun χ ↦ if h : τ - χ ≠ 0 then
        ⟨(υ - χ, τ - χ), h, Finsupp.le_def.mpr fun y ↦ Nat.sub_le_sub_right (hυ y) _⟩
      else ⟨(υ, τ), hτ, hυ⟩
    have hsub : drawsLeFinset m υ ⊆ drawsOfSize X m := fun χ hχ ↦
      mem_drawsOfSize_iff.mpr (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).1
    rw [tsum_inl_mul_inr_eq_sum_negDraws (drawsLeFinset m υ) m τ (hypergeometricPMF m υ hdeg) q
      (fun s' ↦ mmoIter negHgMMO m (⟨(υ, τ), hτ, hυ⟩, 0) (Sum.inl s'))
      (fun s' ↦ negHgMMO s' (Sum.inr (m + 1)))
      (fun a ↦ ∑ x : X, if a.1.2 - Finsupp.single x 1 = 0 then
        flrnPMF a.1.1 (negHgState_fst_ne_zero a) x else 0)
      (fun a x ↦ flrnPMF a.1.1 (negHgState_fst_ne_zero a) x) (fun a ↦ a.1.2)
      (fun χ x ↦ if χ ≤ υ then hypergeometricPMF m υ hdeg χ *
        (((υ - χ) x : ℝ≥0∞) / ((υ - χ).degree : ℝ≥0∞)) else 0)
      (fun s' ↦ by
        rw [negHgMMOIter_inl_multiset, zero_add]
        by_cases hs : s'.2 = m
        · rw [dite_eq_left ⟨hs, hdeg⟩, ite_eq_left hs]
          exact filter_subtype_eq_congr _ _ _ _ _ _ _
        · rw [dite_eq_right (fun h ↦ hs h.1), ite_eq_right hs])
      (fun s' ↦ negHgMMO_apply_inr s' (m + 1))
      (fun χ _ hR ↦ by simp only [q, dite_eq_left hR])
      (fun χ _ hR ↦ by simp only [q, dite_eq_left hR])
      (fun χ hχ hR x _ ↦ by
        have hle := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hχ)).2
        simp only [q, dite_eq_left hR, flrnPMF_apply, ite_eq_left hle])
      hsub
      (fun χ hdm hnot _ _ _ ↦ ite_eq_right fun hle ↦
        hnot (mem_drawsLeFinset_iff.mpr (drawsLe_iff.mpr ⟨mem_drawsOfSize_iff.mp hdm, hle⟩))),
      negHypergeometric_apply_pos υ τ hυ (Nat.succ_ne_zero m) (by simpa using hdeg)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> rfl
  · rw [negHypergeometric_eq_zero_of_degree_lt υ τ hυ (by omega)]
    refine (tsum_congr fun s' ↦ ?_).trans tsum_zero
    rw [negHgMMOIter_inl_multiset, dite_eq_right (fun h ↦ hdeg h.2), zero_mul]

/-- Finite termination: after `υ.degree` steps, `negHgMMO` assigns `0` probability to all
non-halted states. -/
theorem negHgMMOIter_support_inr {X : Type*} [Finite X] {υ τ : X →₀ ℕ} (hτ : τ ≠ 0) (hυ : τ ≤ υ)
    (s' : NegHgState X) :
    mmoIter negHgMMO υ.degree (⟨(υ, τ), hτ, hυ⟩, 0) (Sum.inl s') = 0 := by
  classical
  rw [negHgMMOIter_inl_multiset]; split_ifs with h
  · refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    obtain ⟨hmem, hne, _⟩ := Finset.mem_filter.mp hχ
    obtain ⟨hdeg, hle⟩ := drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hmem)
    have hsub0 : υ - χ = 0 := by
      rw [← Finsupp.degree_eq_zero_iff, degree_tsub_of_le hle, hdeg, Nat.sub_self]
    have hτ0 : τ - χ = 0 := Finsupp.ext fun x ↦ by
      have h0x : υ x - χ x = 0 := by simpa [Finsupp.tsub_apply] using DFunLike.congr_fun hsub0 x
      exact Nat.eq_zero_of_le_zero ((Nat.sub_le_sub_right (hυ x) (χ x)).trans h0x.le)
    exact absurd hτ0 hne
  · rfl

/-- Total mass of `negHypergeometric υ τ hυ` over `Finset.range (υ.degree + 1)` equals `1`. -/
theorem sum_negHypergeometric_eq_one {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hυ : τ ≤ υ) :
    ∑ k ∈ Finset.range (υ.degree + 1), negHypergeometric υ τ hυ k = 1 := by
  have h := sum_mmoIter_inl_add_sum_range_inr negHgMMO (⟨(υ, τ), hτ, hυ⟩, 0) υ.degree
    (negHypergeometric υ τ hυ) (negHgMMOIter_inr hτ hυ υ.degree)
  simp_rw [negHgMMOIter_support_inr hτ hυ, tsum_zero, zero_add] at h; exact h

/-- Normalization of `negHypergeometric υ τ hυ` as a `HasSum` over `ℕ`. -/
theorem hasSum_negHypergeometric {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hυ : τ ≤ υ) : HasSum (negHypergeometric υ τ hυ) 1 := by
  have htsum : ∑' k : ℕ, negHypergeometric υ τ hυ k = 1 := by
    rw [tsum_eq_sum (s := Finset.range (υ.degree + 1))]
    · exact sum_negHypergeometric_eq_one υ τ hτ hυ
    · intro k hk
      exact negHypergeometric_eq_zero_of_degree_lt υ τ hυ (not_lt.mp (Finset.mem_range.not.mp hk))
  rw [← htsum]; exact CompleteLattice.summable.hasSum

/-- Total mass of `negHypergeometric υ τ hυ` as a `tsum` over `ℕ` equals `1`. -/
theorem tsum_negHypergeometric_eq_one {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hυ : τ ≤ υ) : ∑' k : ℕ, negHypergeometric υ τ hυ k = 1 :=
  (hasSum_negHypergeometric υ τ hτ hυ).tsum_eq

/-- The multivariate negative hypergeometric distribution on `ℕ` for urn `υ`, nonzero target tube
`τ ≠ 0`, and bound `τ ≤ υ`. -/
def negHypergeometricPMF {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hτ : τ ≠ 0) (hυ : τ ≤ υ) :
    PMF ℕ :=
  ⟨negHypergeometric υ τ hυ, hasSum_negHypergeometric υ τ hτ hυ⟩

theorem negHypergeometricPMF_def {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hυ : τ ≤ υ) :
    negHypergeometricPMF υ τ hτ hυ =
      ⟨negHypergeometric υ τ hυ, hasSum_negHypergeometric υ τ hτ hυ⟩ := by rfl

@[simp, grind =]
theorem negHypergeometricPMF_apply {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hτ : τ ≠ 0)
    (hυ : τ ≤ υ) (k : ℕ) :
    negHypergeometricPMF υ τ hτ hυ k = negHypergeometric υ τ hυ k := by rfl

end NegativeHypergeometricMMO

section NegativePolyaMMO

/-- State space `((υ, τ), k)` for the negative Pólya MMO, pairing urn `υ` and nonzero target
tube `τ` satisfying `τ.support ⊆ υ.support` with elapsed draw count `k : ℕ`. -/
abbrev NegPlState (X : Type*) : Type _ :=
  { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2.support ⊆ p.1.support } × ℕ

/-- The urn `p.1` in any `NegPlState` element is nonzero because `p.2 ≠ 0` and
`p.2.support ⊆ p.1.support`. -/
theorem negPlState_fst_ne_zero {X : Type*}
    (p : { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2.support ⊆ p.1.support }) : p.1.1 ≠ 0 := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr p.2.1
  exact Finsupp.support_nonempty_iff.mp ⟨x, p.2.2 hx⟩

/-- Updating a `NegPlState` component by reinforcing `υ + 1|x⟩` and decrementing `τ - 1|x⟩`
preserves `τ'.support ⊆ υ'.support`. -/
def negPlState_step {X : Type*}
    (p : { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2.support ⊆ p.1.support })
    (x : X) (hx : p.1.2 - Finsupp.single x 1 ≠ 0) :
    { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2.support ⊆ p.1.support } :=
  ⟨(p.1.1 + Finsupp.single x 1, p.1.2 - Finsupp.single x 1), hx,
    Finsupp.support_tsub.trans (p.2.2.trans (Finsupp.support_mono le_self_add))⟩

/-- Negative Pólya Markov model with output `negPlMMO : NegPlState X → PMF (NegPlState X ⊕ ℕ)`. -/
def negPlMMO {X : Type*} (s : NegPlState X) : PMF (NegPlState X ⊕ ℕ) :=
  let _ : DecidableEq X := Classical.decEq X
  (flrnPMF s.1.1.1 (negPlState_fst_ne_zero s.1)).map fun x ↦
    if h : s.1.1.2 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
    else Sum.inl (negPlState_step s.1 x h, s.2 + 1)

theorem negPlMMO_def {X : Type*} (s : NegPlState X) :
    negPlMMO s = (let _ : DecidableEq X := Classical.decEq X
      (flrnPMF s.1.1.1 (negPlState_fst_ne_zero s.1)).map fun x ↦
        if h : s.1.1.2 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
        else Sum.inl (negPlState_step s.1 x h, s.2 + 1)) := by rfl

private lemma negPlMMO_eq_map {X : Type*} [DecidableEq X] (s : NegPlState X) :
    negPlMMO s = (flrnPMF s.1.1.1 (negPlState_fst_ne_zero s.1)).map fun x ↦
      if h : s.1.1.2 - Finsupp.single x 1 = 0 then Sum.inr (s.2 + 1)
      else Sum.inl (negPlState_step s.1 x h, s.2 + 1) := by
  rw [negPlMMO_def]
  exact congrArg (fun f ↦ PMF.map f _) (funext fun x ↦ by split_ifs <;> rfl)

/-- Left-component (transition) probability of `negPlMMO s` at successor state `q`. -/
theorem negPlMMO_apply_inl {X : Type*} [Fintype X] [DecidableEq X] (s q : NegPlState X) :
    negPlMMO s (Sum.inl q) =
      if q.2 = s.2 + 1 then
        ∑ x : X, if q.1.1 = (s.1.1.1 + Finsupp.single x 1, s.1.1.2 - Finsupp.single x 1) then
          flrnPMF s.1.1.1 (negPlState_fst_ne_zero s.1) x else 0
      else 0 := by
  rw [negPlMMO_eq_map]
  exact negMapStep_apply_inl (flrnPMF s.1.1.1 (negPlState_fst_ne_zero s.1))
    (fun x ↦ s.1.1.2 - Finsupp.single x 1 = 0) (fun x hx ↦ negPlState_step s.1 x hx) s.2 q
    (fun x ↦ q.1.1 = (s.1.1.1 + Finsupp.single x 1, s.1.1.2 - Finsupp.single x 1))
    (fun _ _ ↦ Subtype.ext_iff) (fun x hx h ↦ q.1.2.1 (by simpa [h] using hx))

/-- Right-component (output) probability of `negPlMMO s` at draw count `m`. -/
@[simp]
theorem negPlMMO_apply_inr {X : Type*} [Fintype X] [DecidableEq X] (s : NegPlState X) (m : ℕ) :
    negPlMMO s (Sum.inr m) =
      if m = s.2 + 1 then
        ∑ x : X, if s.1.1.2 - Finsupp.single x 1 = 0 then
          flrnPMF s.1.1.1 (negPlState_fst_ne_zero s.1) x else 0
      else 0 := by
  rw [negPlMMO_eq_map]
  exact negMapStep_apply_inr (flrnPMF s.1.1.1 (negPlState_fst_ne_zero s.1))
    (fun x ↦ s.1.1.2 - Finsupp.single x 1 = 0) (fun x hx ↦ negPlState_step s.1 x hx) s.2 m

/-- Sequence-level formula for the `n`-step transition probability of `negPlMMO`. -/
theorem negPlMMOIter_inl_seq {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ)
    (s q : NegPlState X) :
    mmoIter negPlMMO n s (Sum.inl q) =
      if q.2 = s.2 + n then
        ∑ v ∈ (Finset.univ : Finset (Fin n → X)).filter
            (fun v ↦ (acc v).support ⊆ s.1.1.1.support ∧
              q.1.1.1 = s.1.1.1 + acc v ∧ q.1.1.2 = s.1.1.2 - acc v),
          ∏ i : Fin n, flrnPMF (s.1.1.1 + accPrefix v i)
            (add_accPrefix_ne_zero (negPlState_fst_ne_zero s.1) v i) (v i)
      else 0 := by
  have h := negMMOIter_inl_seq_gen negPlMMO (fun a ↦ flrnPMF a.1.1 (negPlState_fst_ne_zero a))
    (fun a x ↦ a.1.2 - Finsupp.single x 1 = 0) (fun a x hx ↦ negPlState_step a x hx)
    (fun p ↦ negPlMMO_eq_map p) (fun _ _ ↦ True)
    (fun m a b v ↦ (acc v).support ⊆ a.1.1.support ∧ b.1.1 = a.1.1 + acc v ∧
      b.1.2 = a.1.2 - acc v)
    (fun m a v ↦ ∏ i : Fin m, flrnPMF (a.1.1 + accPrefix v i)
      (add_accPrefix_ne_zero (negPlState_fst_ne_zero a) v i) (v i))
    (fun _ ↦ trivial) (fun a b ↦ by simp [acc_zero, Subtype.ext_iff, Prod.ext_iff])
    (fun _ ↦ by simp)
    (fun m a b x v hx hg ↦ b.2.1 (by rw [hg.2.2, acc_cons, ← tsub_tsub, hx, zero_tsub]))
    (fun m a b x v hμ hg ↦ by
      have ha0 : a.1.1 x = 0 := by
        rw [flrnPMF_apply, ENNReal.div_eq_zero_iff] at hμ
        rcases hμ with h0 | htop
        · exact_mod_cast h0
        · exact absurd htop (ENNReal.natCast_ne_top _)
      exact absurd ha0 (Finsupp.mem_support_iff.mp (hg.1 (mem_support_acc_iff.mpr ⟨0, rfl⟩))))
    (fun _ _ _ _ _ ↦ Iff.rfl)
    (fun m a b x hx v hμ ↦ by
      have ha0 : a.1.1 x ≠ 0 := fun hx0 ↦ hμ (by simp [flrnPMF_apply, hx0])
      have hsupp_eq : (a.1.1 + Finsupp.single x 1).support = a.1.1.support := by
        ext z; simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
        by_cases hzx : z = x
        · subst hzx; simp [ha0]
        · simp [Finsupp.single_eq_of_ne hzx]
      dsimp [negPlState_step]; rw [hsupp_eq, acc_cons, add_assoc, ← tsub_tsub]
      refine and_congr_left' ⟨fun hsub z hz ↦ hsub (by
        rw [Finsupp.mem_support_iff] at hz
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        exact (Nat.add_pos_right _ (Nat.pos_of_ne_zero hz)).ne'),
        fun hsub z hz ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hz
          by_cases hzx : z = x
          · exact hzx ▸ Finsupp.mem_support_iff.mpr ha0
          · rw [Finsupp.single_eq_of_ne hzx, zero_add] at hz
            exact hsub (Finsupp.mem_support_iff.mpr hz)⟩)
    (fun m a x hx v _ _ ↦ by
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, accPrefix_zero, add_zero,
        accPrefix_cons_succ, ← add_assoc, flrnPMF_apply]; rfl) n s q
  simpa using h

/-- Multiset-level formula for the `n`-step transition probability of `negPlMMO`. -/
theorem negPlMMOIter_inl_multiset {X : Type*} [Finite X] [DecidableEq X] (n : ℕ)
    (s q : NegPlState X) :
    mmoIter negPlMMO n s (Sum.inl q) =
      if q.2 = s.2 + n then
        ∑ χ ∈ (drawsSupp s.1.1.1.support n).filter
            (fun χ ↦ s.1.1.2 - χ ≠ 0 ∧ q.1.1 = (s.1.1.1 + χ, s.1.1.2 - χ)),
          polyaPMF n s.1.1.1 (negPlState_fst_ne_zero s.1) χ
      else 0 := by
  let _ := Fintype.ofFinite X
  rw [negPlMMOIter_inl_seq]; split_ifs with hq
  · exact sum_seq_filter_acc_eq_multiset n
      (fun v ↦ (acc v).support ⊆ s.1.1.1.support ∧
        q.1.1.1 = s.1.1.1 + acc v ∧ q.1.1.2 = s.1.1.2 - acc v)
      ((drawsSupp s.1.1.1.support n).filter
        (fun χ ↦ s.1.1.2 - χ ≠ 0 ∧ q.1.1 = (s.1.1.1 + χ, s.1.1.2 - χ)))
      (fun v ↦ ∏ i : Fin n, flrnPMF (s.1.1.1 + accPrefix v i)
        (add_accPrefix_ne_zero (negPlState_fst_ne_zero s.1) v i) (v i))
      (polyaPMF n s.1.1.1 (negPlState_fst_ne_zero s.1))
      (fun v hv ↦ Finset.mem_filter.mpr ⟨mem_drawsSupp_iff.mpr ⟨hv.1, degree_acc v⟩,
        hv.2.2 ▸ q.1.2.1, Prod.ext hv.2.1 hv.2.2⟩)
      (fun χ hχ v ha ↦ by
        obtain ⟨hcm, _, hqe⟩ := Finset.mem_filter.mp hχ
        exact ⟨ha ▸ (mem_drawsSupp_iff.mp hcm).1,
          ha ▸ congrArg Prod.fst hqe, ha ▸ congrArg Prod.snd hqe⟩)
      (fun χ hχ ↦ by
        obtain ⟨hs, hd⟩ := mem_drawsSupp_iff.mp (Finset.mem_filter.mp hχ).1
        exact (polyaPMF_apply_eq_sum_accFiber hd hs).symm)
  · rfl

/-- Cumulative output probability for `mmoIter negPlMMO n (⟨(υ, τ), hτ, hsupp⟩, 0) (Sum.inr k)`:
equals `negPolya υ τ hυ k` when `k ≤ n` and `0` otherwise. -/
theorem negPlMMOIter_inr {X : Type*} [Fintype X] {υ τ : X →₀ ℕ} (hυ : υ ≠ 0) (hτ : τ ≠ 0)
    (hsupp : τ.support ⊆ υ.support) (n k : ℕ) :
    mmoIter negPlMMO n (⟨(υ, τ), hτ, hsupp⟩, 0) (Sum.inr k) =
      if k ≤ n then negPolya υ τ hυ k else 0 := by
  classical
  refine negMMOIter_inr_of_spec negPlMMO (⟨(υ, τ), hτ, hsupp⟩, 0) (negPolya υ τ hυ)
    (negPolya_zero υ τ hυ)
    (fun K s' hs' ↦ by rw [negPlMMOIter_inl_multiset, ite_eq_right (by dsimp; omega)])
    (fun s' k hk ↦ by rw [negPlMMO_apply_inr, ite_eq_right hk]) (fun m ↦ ?_) n k
  let q : (X →₀ ℕ) → { p : (X →₀ ℕ) × (X →₀ ℕ) // p.2 ≠ 0 ∧ p.2.support ⊆ p.1.support } :=
    fun χ ↦ if h : τ - χ ≠ 0 then
      ⟨(υ + χ, τ - χ), h,
        Finsupp.support_tsub.trans (hsupp.trans (Finsupp.support_mono le_self_add))⟩
    else ⟨(υ, τ), hτ, hsupp⟩
  have hsub : drawsSupp υ.support m ⊆ drawsOfSize X m := fun χ hχ ↦
    mem_drawsOfSize_iff.mpr (mem_drawsSupp_iff.mp hχ).2
  rw [tsum_inl_mul_inr_eq_sum_negDraws (drawsSupp υ.support m) m τ (polyaPMF m υ hυ) q
    (fun s' ↦ mmoIter negPlMMO m (⟨(υ, τ), hτ, hsupp⟩, 0) (Sum.inl s'))
    (fun s' ↦ negPlMMO s' (Sum.inr (m + 1)))
    (fun a ↦ ∑ x : X, if a.1.2 - Finsupp.single x 1 = 0 then
      flrnPMF a.1.1 (negPlState_fst_ne_zero a) x else 0)
    (fun a x ↦ flrnPMF a.1.1 (negPlState_fst_ne_zero a) x) (fun a ↦ a.1.2)
    (fun χ x ↦ polyaPMF m υ hυ χ * flrnPMF (υ + χ) (add_ne_zero_of_left_ne_zero hυ χ) x)
    (fun s' ↦ by
      rw [negPlMMOIter_inl_multiset, zero_add]
      by_cases hs : s'.2 = m
      · rw [ite_eq_left hs, ite_eq_left hs]
        exact filter_subtype_eq_congr _ _ _ _ _ _ _
      · rw [ite_eq_right hs, ite_eq_right hs])
    (fun s' ↦ negPlMMO_apply_inr s' (m + 1))
    (fun χ _ hR ↦ by simp only [q, dite_eq_left hR])
    (fun χ _ hR ↦ by simp only [q, dite_eq_left hR])
    (fun χ _ hR x _ ↦ by simp only [q, dite_eq_left hR])
    hsub
    (fun χ hdm hnot _ x _ ↦ by
      have hnsupp : ¬ χ.support ⊆ υ.support := fun hsub' ↦
        hnot (mem_drawsSupp_iff.mpr ⟨hsub', mem_drawsOfSize_iff.mp hdm⟩)
      rw [polyaPMF_apply_subset, ite_eq_right (fun h ↦ hnsupp h.1), zero_mul]),
    ← negPolya_succ υ τ hυ m]

private lemma multichoose_mono_right {b : ℕ} (hb : 1 ≤ b) : Monotone (Nat.multichoose b) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [Nat.multichoose_eq, Nat.multichoose_eq,
    show b' + 1 + k - 1 = b' + k by omega, show b' + 1 + (k + 1) - 1 = b' + k + 1 by omega,
    Nat.choose_succ_succ']
  omega

private lemma multichoose_mul_add_eq {b n : ℕ} (hb : 1 ≤ b) :
    b.multichoose n * (b + n) = b * (b + 1).multichoose n := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h := Nat.add_one_mul_choose_eq (b' + n) b'
  have h1 : (b' + n).choose b' = (b' + n).choose n := by
    rw [← Nat.choose_symm (Nat.le_add_right b' n), Nat.add_sub_cancel_left]
  have h2 : (b' + n + 1).choose (b' + 1) = (b' + n + 1).choose n := by
    rw [← Nat.choose_symm (by omega : b' + 1 ≤ b' + n + 1),
      show b' + n + 1 - (b' + 1) = n by omega]
  rw [h1, h2] at h
  rw [Nat.multichoose_eq, Nat.multichoose_eq,
    show b' + 1 + n - 1 = b' + n by omega, show b' + 1 + 1 + n - 1 = b' + n + 1 by omega]
  linarith

private lemma polya_coord_tendsto_zero {X : Type*} (υ : X →₀ ℕ) (hυ : υ ≠ 0) {x : X}
    (hx : x ∈ υ.support) (j : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
      ∑ χ ∈ (drawsSupp υ.support n).filter (fun χ ↦ χ x = j), polyaPMF n υ hυ χ)
      Filter.atTop (nhds 0) := by
  classical
  have hx_pos : 1 ≤ υ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  by_cases hfull : υ.degree = υ x
  · have hsupp_single : υ.support = {x} := by
      ext z; refine ⟨fun hz ↦ Finset.mem_singleton.mpr ?_, fun hz ↦ ?_⟩
      · by_contra hzx
        have hsub : ({z, x} : Finset X) ⊆ υ.support := fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hz
          · rw [Finset.mem_singleton.mp hw]; exact hx
        have hle := (Finset.sum_pair hzx (f := υ)).symm.le.trans (Finset.sum_le_sum_of_subset hsub)
        rw [← Finsupp.degree_apply] at hle
        have hz_pos : 1 ≤ υ z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)
        omega
      · rw [Finset.mem_singleton.mp hz]; exact hx
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (0 : ℝ≥0∞) = ∑ χ ∈ (drawsSupp υ.support n).filter (fun χ ↦ χ x = j),
          polyaPMF n υ hυ χ :=
      Filter.eventually_atTop.mpr ⟨j + 1, fun n hn ↦ (Finset.sum_eq_zero fun χ hχ ↦ by
        rw [Finset.mem_filter, hsupp_single, drawsSupp_singleton, Finset.mem_singleton] at hχ
        have hxj := hχ.2; rw [hχ.1, Finsupp.single_eq_same] at hxj; omega).symm⟩
    exact tendsto_const_nhds.congr' hev
  · have hle_deg : υ x ≤ υ.degree := Finsupp.le_degree x υ
    have hb_pos : 1 ≤ υ.degree - υ x := by omega
    set b : ℕ := υ.degree - υ x
    set υ' : X →₀ ℕ := υ - Finsupp.single x (υ x)
    have hυ'_supp : υ'.support = υ.support.erase x := by
      ext z; rw [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.mem_support_iff]
      by_cases hzx : z = x <;> simp [υ', hzx, Finsupp.tsub_apply]
    have hυ'_deg : υ'.degree = b := by
      rw [degree_tsub_of_le (Finsupp.single_le_iff.mpr le_rfl), Finsupp.degree_single]
    have hυ'_ne : υ' ≠ 0 := fun h0 ↦ by
      have h0d : υ'.degree = 0 := by rw [h0, map_zero]
      omega
    have hmem_add : ∀ {n : ℕ} {ψ : X →₀ ℕ}, ψ ∈ drawsSupp υ'.support (n - j) → j ≤ n →
        Finsupp.single x j + ψ ∈ drawsSupp υ.support n := fun hψ hjn ↦ by
      obtain ⟨hps, hpd⟩ := mem_drawsSupp_iff.mp hψ
      exact mem_drawsSupp_iff.mpr ⟨Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hx))
        (hps.trans (hυ'_supp ▸ Finset.erase_subset x _))),
        by rw [map_add, Finsupp.degree_single, hpd]; omega⟩
    have hbound : ∀ n : ℕ,
        (∑ χ ∈ (drawsSupp υ.support n).filter (fun χ ↦ χ x = j), polyaPMF n υ hυ χ) ≤
          (((υ x).multichoose j * b : ℕ) : ℝ≥0∞) / ((b + n : ℕ) : ℝ≥0∞) := fun n ↦ by
      by_cases hjn : j ≤ n
      · have hsplit : ((drawsSupp υ.support n).filter (fun χ ↦ χ x = j)) =
            (drawsSupp υ'.support (n - j)).map
              ⟨fun ψ ↦ Finsupp.single x j + ψ, add_right_injective _⟩ := by
          ext χ
          simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨hc, hcx⟩ ↦ ?_, fun ⟨ψ, hψ, hfl⟩ ↦ ?_⟩
          · obtain ⟨hcs, hcd⟩ := mem_drawsSupp_iff.mp hc
            refine ⟨χ - Finsupp.single x j, mem_drawsSupp_iff.mpr ⟨fun z hz ↦ ?_, ?_⟩,
              _root_.add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (hcx ▸ le_rfl))⟩
            · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hz
              by_cases hzx : z = x
              · simp [hzx, hcx] at hz
              · rw [Finsupp.single_eq_of_ne hzx, Nat.sub_zero] at hz
                exact hυ'_supp ▸ Finset.mem_erase.mpr ⟨hzx, hcs (Finsupp.mem_support_iff.mpr hz)⟩
            · rw [degree_tsub_of_le (Finsupp.single_le_iff.mpr (hcx ▸ le_rfl)), hcd,
                Finsupp.degree_single]
          · subst hfl
            have hps := (mem_drawsSupp_iff.mp hψ).1
            have hψx : ψ x = 0 :=
              Finsupp.notMem_support_iff.mp fun h ↦ (Finset.mem_erase.mp (hυ'_supp ▸ hps h)).1 rfl
            exact ⟨hmem_add hψ hjn, by simp [hψx]⟩
        have hsum_val : (∑ χ ∈ (drawsSupp υ.support n).filter (fun χ ↦ χ x = j),
              polyaPMF n υ hυ χ) =
            (((υ x).multichoose j * b.multichoose (n - j) : ℕ) : ℝ≥0∞) /
              ((υ.degree.multichoose n : ℕ) : ℝ≥0∞) := by
          rw [hsplit, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
          have hterm : ∀ ψ ∈ drawsSupp υ'.support (n - j),
              polyaPMF n υ hυ (Finsupp.single x j + ψ) =
                (((υ x).multichoose j * multisetMultichoose υ' ψ : ℕ) : ℝ≥0∞) /
                  ((υ.degree.multichoose n : ℕ) : ℝ≥0∞) := fun ψ hψ ↦ by
            have hps := (mem_drawsSupp_iff.mp hψ).1
            have hψx : ψ x = 0 :=
              Finsupp.notMem_support_iff.mp fun h ↦ (Finset.mem_erase.mp (hυ'_supp ▸ hps h)).1 rfl
            have hmem := hmem_add hψ hjn
            rw [polyaPMF_apply_of_mem_drawsSupp hmem, multisetMultichoose_def,
              ← Finset.mul_prod_erase υ.support _ hx, ← hυ'_supp, multisetMultichoose_def]
            refine congrArg (· / ((υ.degree.multichoose n : ℕ) : ℝ≥0∞)) ?_
            norm_cast
            refine congrArg₂ (· * ·) (by simp [hψx]) (Finset.prod_congr rfl fun z hz ↦ ?_)
            have hzx : z ≠ x := (Finset.mem_erase.mp (hυ'_supp ▸ hz)).1
            simp [υ', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hzx]
          rw [Finset.sum_congr rfl hterm]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ← Finset.mul_sum,
            sum_drawsSupp_multisetMultichoose hυ'_ne, hυ'_deg]
        rw [hsum_val]
        have hden1 : υ.degree.multichoose n ≠ 0 := by
          rw [Nat.multichoose_eq]; exact (Nat.choose_pos (by omega)).ne'
        refine ennreal_nat_div_le hden1 (by omega) ?_
        have hm1 : b.multichoose (n - j) ≤ b.multichoose n :=
          multichoose_mono_right hb_pos (Nat.sub_le n j)
        have hm2 : (b + 1).multichoose n ≤ υ.degree.multichoose n := by
          rw [Nat.multichoose_eq, Nat.multichoose_eq]; exact Nat.choose_le_choose n (by omega)
        calc (υ x).multichoose j * b.multichoose (n - j) * (b + n)
            ≤ (υ x).multichoose j * (b.multichoose n * (b + n)) := by rw [mul_assoc]; gcongr
          _ = (υ x).multichoose j * (b * (b + 1).multichoose n) := by
              rw [multichoose_mul_add_eq hb_pos]
          _ ≤ (υ x).multichoose j * (b * υ.degree.multichoose n) := by gcongr
          _ = (υ x).multichoose j * b * υ.degree.multichoose n := by ring
      · have hempty : (drawsSupp υ.support n).filter (fun χ ↦ χ x = j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro χ hχ; rw [Finset.mem_filter, mem_drawsSupp_iff] at hχ
          have hle := hχ.1.2 ▸ Finsupp.le_degree x χ; omega
        rw [hempty, Finset.sum_empty]; exact bot_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_ennreal_nat_div_add ((υ x).multichoose j * b) b) (fun _ ↦ bot_le) hbound

/-- Survival probability `∑' s', mmoIter negPlMMO n (⟨(υ, τ), hτ, hsupp⟩, 0) (Sum.inl s')`
converges to `0` as `n → ∞` whenever `τ ≠ 0` and `τ.support ⊆ υ.support`. -/
theorem negPlMMOIter_inl_tendsto_zero {X : Type*} [Finite X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0)
    (hτ : τ ≠ 0) (hsupp : τ.support ⊆ υ.support) :
    Filter.Tendsto (fun n : ℕ ↦
        ∑' s' : NegPlState X, mmoIter negPlMMO n (⟨(υ, τ), hτ, hsupp⟩, 0) (Sum.inl s'))
      Filter.atTop (nhds 0) := by
  classical
  have hle : ∀ n : ℕ,
      (∑' s' : NegPlState X, mmoIter negPlMMO n (⟨(υ, τ), hτ, hsupp⟩, 0) (Sum.inl s')) ≤
        ∑ x ∈ τ.support, ∑ j ∈ Finset.range (τ x),
          ∑ χ ∈ (drawsSupp υ.support n).filter (fun χ ↦ χ x = j), polyaPMF n υ hυ χ := fun n ↦ by
    rw [sum_inl_eq_sum_filter (drawsSupp υ.support n) n (polyaPMF n υ hυ)
      (fun χ ↦ if h : τ - χ ≠ 0 then
        ⟨(υ + χ, τ - χ), h,
          Finsupp.support_tsub.trans (hsupp.trans (Finsupp.support_mono le_self_add))⟩
      else ⟨(υ, τ), hτ, hsupp⟩)
      (fun χ ↦ τ - χ ≠ 0)
      (fun s' ↦ mmoIter negPlMMO n (⟨(υ, τ), hτ, hsupp⟩, 0) (Sum.inl s'))
      (fun s' ↦ by
        rw [negPlMMOIter_inl_multiset, zero_add]
        by_cases hs : s'.2 = n
        · rw [ite_eq_left hs, ite_eq_left hs]
          exact filter_subtype_eq_congr _ _ _ _ _ _ _
        · rw [ite_eq_right hs, ite_eq_right hs])]
    exact sum_filter_tsub_ne_zero_le (drawsSupp υ.support n) (polyaPMF n υ hυ) τ
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ∑ x ∈ τ.support, ∑ j ∈ Finset.range (τ x),
      ∑ χ ∈ (drawsSupp υ.support n).filter (fun χ ↦ χ x = j), polyaPMF n υ hυ χ)
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero τ.support _ fun x hx ↦
      tendsto_finset_sum_zero (Finset.range (τ x)) _ fun j _ ↦
        polya_coord_tendsto_zero υ hυ (hsupp hx) j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hle

/-- Normalization of `negPolya υ τ hυ` as a `HasSum` over `ℕ` when `τ ≠ 0` and
`τ.support ⊆ υ.support`. -/
theorem hasSum_negPolya {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (hτ : τ ≠ 0)
    (hsupp : τ.support ⊆ υ.support) : HasSum (negPolya υ τ hυ) 1 :=
  hasSum_of_surv_tendsto_zero
    (fun n ↦ sum_mmoIter_inl_add_sum_range_inr negPlMMO (⟨(υ, τ), hτ, hsupp⟩, 0) n
      (negPolya υ τ hυ) (negPlMMOIter_inr hυ hτ hsupp n))
    (negPlMMOIter_inl_tendsto_zero υ τ hυ hτ hsupp)

/-- Total mass of `negPolya υ τ hυ` equals `1` when `τ ≠ 0` and `τ.support ⊆ υ.support`. -/
theorem sum_negPolya_eq_one {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (hτ : τ ≠ 0)
    (hsupp : τ.support ⊆ υ.support) : ∑' k : ℕ, negPolya υ τ hυ k = 1 :=
  (hasSum_negPolya υ τ hυ hτ hsupp).tsum_eq

/-- The multivariate negative Pólya distribution on `ℕ` for non-empty urn `υ ≠ 0` and nonzero
target tube `τ ≠ 0` satisfying `τ.support ⊆ υ.support`. -/
def negPolyaPMF {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (hτ : τ ≠ 0)
    (hsupp : τ.support ⊆ υ.support) : PMF ℕ :=
  ⟨negPolya υ τ hυ, hasSum_negPolya υ τ hυ hτ hsupp⟩

theorem negPolyaPMF_def {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (hτ : τ ≠ 0)
    (hsupp : τ.support ⊆ υ.support) :
    negPolyaPMF υ τ hυ hτ hsupp = ⟨negPolya υ τ hυ, hasSum_negPolya υ τ hυ hτ hsupp⟩ := by rfl

@[simp, grind =]
theorem negPolyaPMF_apply {X : Type*} [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (hτ : τ ≠ 0)
    (hsupp : τ.support ⊆ υ.support) (k : ℕ) :
    negPolyaPMF υ τ hυ hτ hsupp k = negPolya υ τ hυ k := by rfl

end NegativePolyaMMO

end

end Papers.arxiv_2110_02155
