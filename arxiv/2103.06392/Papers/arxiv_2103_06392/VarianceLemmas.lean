/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06392.Bipartite.VarConsistency

/-
Harshaw et al. (arXiv:2103.06392v3), Appendix B: the lemmas behind Thm 5.3 (consistency of the
variance estimator), in the forms that `Bipartite.varHat_consistent` and `Bipartite.vhat_ratio`
use.

- `card_B2_pairs_le` (**Lemma B.2, counting step**): if every dependency neighbourhood has at
  most `m` units, then for fixed `(i, j)` the pairs `(k, l)` with `l ∈ 𝒩ₖ` that touch
  `𝒩ᵢ ∪ 𝒩ⱼ` number at most `4m²`. With `m = κ d_div d_out` this is the printed
  `D_V ≤ 4(κ d_div d_out)²`. The printed argument (choose 2 of `2m` units) does not count these
  ordered pairs; the bound survives with the argument here. Only the counting step is
  formalized, not its link to the independence of the errors `ĉₖₗ − Cov(τ̂ₖ, τ̂ₗ)`.
- `abs_coef_le` (**Lemma B.3**): for exposures in `[0, 1]` (the `{0,1}` assignment convention),
  if the relevant determinant is at least `Δ > 0`, each closed-form coefficient satisfies
  `|·| ≤ 1/(2Δ)`; this implies the printed `2/Δ` (`abs_coef_le_paper`). `Δ` depends on the
  exposure convention, so the constants are not directly comparable with the paper's.
- `Var_covHat_le` (**Lemma B.4**, with an explicit constant): under a cluster design,
  `Var ĉᵢⱼ ≤ M⁴ ((d_out/(p(1−p)))² + 1/(2Δ))²`, so the printed `C M⁴((d_out/pq)⁴ + 1/Δ²)` holds
  with `C = 2`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Bipartite

namespace NetworkInterference
namespace Harshaw

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

/-- The [pairs counted by Lemma B.2](goal): ordered pairs `(k, l)` with `l ∈ 𝒩ₖ` and `k` or `l`
in `𝒩ᵢ ∪ 𝒩ⱼ`. -/
noncomputable def b2Pairs (G : BGraph O D) (clus : D → C) (i j : O) : Finset (O × O) :=
  (univ ×ˢ univ).filter fun kl => kl.2 ∈ G.dep clus kl.1 ∧
    (kl.1 ∈ G.dep clus i ∪ G.dep clus j ∨ kl.2 ∈ G.dep clus i ∪ G.dep clus j)

omit [DecidableEq D] in
/-- **Lemma B.2, counting step.** If [every dependency neighbourhood has at most `m`
units](hyp:hm), then [at most `4m²` pairs `(k, l)` with `l ∈ 𝒩ₖ` touch `𝒩ᵢ ∪ 𝒩ⱼ`](goal). -/
theorem card_B2_pairs_le (G : BGraph O D) (clus : D → C) (m : ℕ)
    (hm : ∀ i, (G.dep clus i).card ≤ m) (i j : O) :
    (b2Pairs G clus i j).card ≤ 4 * m ^ 2 := by
  classical
  set A := G.dep clus i ∪ G.dep clus j
  have hA : A.card ≤ 2 * m := (card_union_le _ _).trans (by linarith [hm i, hm j])
  have hsub : b2Pairs G clus i j ⊆
      (A.biUnion fun k => (G.dep clus k).image fun l => (k, l)) ∪
        (A.biUnion fun l => (G.dep clus l).image fun k => (k, l)) := by
    rintro ⟨k, l⟩ h
    simp only [b2Pairs, mem_filter, mem_product, mem_univ, true_and] at h
    obtain ⟨hl, hk | hk⟩ := h
    · exact mem_union_left _ (mem_biUnion.2 ⟨k, hk, mem_image.2 ⟨l, hl, rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨l, hk,
        mem_image.2 ⟨k, (G.dep_symm clus k l).1 hl, rfl⟩⟩)
  have hside : ∀ f : O → O → O × O,
      (A.biUnion fun k => (G.dep clus k).image (f k)).card ≤ 2 * m * m := by
    intro f
    refine card_biUnion_le.trans ?_
    calc ∑ k ∈ A, ((G.dep clus k).image (f k)).card ≤ ∑ _k ∈ A, m :=
          sum_le_sum fun k _ => card_image_le.trans (hm k)
      _ = A.card * m := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * m * m := Nat.mul_le_mul_right _ hA
  calc (b2Pairs G clus i j).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 * m * m + 2 * m * m :=
        add_le_add (hside fun k l => (k, l)) (hside fun l k => (k, l))
    _ = 4 * m ^ 2 := by ring

section Coef

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω) (X : O → Ω → ℝ)

omit [Fintype O] in
/-- **Lemma B.3.** For [exposures in `[0, 1]`](hyp:hX0,hX1), if [the relevant determinant is at
least `Δ > 0`](hyp:hΔ,hdet), then [each closed-form coefficient is at most `1/(2Δ)` in absolute
value](goal). -/
theorem abs_coef_le [Finite O] (hX0 : ∀ i z, 0 ≤ X i z) (hX1 : ∀ i z, X i z ≤ 1) (i j : O) (Δ : ℝ)
    (hΔ : 0 < Δ) (hdet : Δ ≤ if i = j then detDiag P X i else detSigma P X i j) :
    |aC P X i j| ≤ 1 / (2 * Δ) ∧ |bC P X i j| ≤ 1 / (2 * Δ) ∧ |cC P X i j| ≤ 1 / (2 * Δ) := by
  have := Fintype.ofFinite O
  have hd : 0 < if i = j then detDiag P X i else detSigma P X i j := lt_of_lt_of_le hΔ hdet
  have h := coef_sum_le P X hX0 hX1 i j hd
  have h' : 1 / (2 * if i = j then detDiag P X i else detSigma P X i j) ≤ 1 / (2 * Δ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have ha := abs_nonneg (aC P X i j)
  have hb := abs_nonneg (bC P X i j)
  have hc := abs_nonneg (cC P X i j)
  exact ⟨by linarith, by linarith, by linarith⟩

omit [Fintype O] in
/-- The printed form of Lemma B.3, `|·| ≤ 2/Δ`, follows. -/
theorem abs_coef_le_paper [Finite O] (hX0 : ∀ i z, 0 ≤ X i z) (hX1 : ∀ i z, X i z ≤ 1)
    (i j : O) (Δ : ℝ) (hΔ : 0 < Δ) (hdet : Δ ≤ if i = j then detDiag P X i else detSigma P X i j) :
    |aC P X i j| ≤ 2 / Δ ∧ |bC P X i j| ≤ 2 / Δ ∧ |cC P X i j| ≤ 2 / Δ := by
  have := Fintype.ofFinite O
  obtain ⟨ha, hb, hc⟩ := abs_coef_le P X hX0 hX1 i j Δ hΔ hdet
  have : 1 / (2 * Δ) ≤ 2 / Δ := by
    rw [div_le_div_iff₀ (by positivity) hΔ]; nlinarith
  exact ⟨ha.trans this, hb.trans this, hc.trans this⟩

/-- `Var W ≤ B²` when [`|W| ≤ B`](hyp:h). -/
lemma Var_le_sq_of_abs_le (W : Ω → ℝ) (B : ℝ) (h : ∀ z, |W z| ≤ B) : P.Var W ≤ B ^ 2 := by
  rw [P.Var_eq]
  have h2 : P.E (fun z => W z ^ 2) ≤ B ^ 2 := by
    calc P.E (fun z => W z ^ 2) ≤ P.E (fun _ => B ^ 2) :=
          FiniteDesign.E_mono P fun z => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h z) 2
      _ = B ^ 2 := P.E_const _
  nlinarith [sq_nonneg (P.E W)]

end Coef

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

omit [DecidableEq D] in
/-- **Lemma B.4, with an explicit constant.** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1'), [`|y| ≤ M`](hyp:hM), [degrees at most `d_out`](hyp:hO) and [the
relevant determinant at least `Δ > 0`](hyp:hΔ,hdet), [`Var ĉᵢⱼ ≤ M⁴ ((d_out/(p(1−p)))² +
1/(2Δ))²`](goal) for the closed-form coefficients. -/
theorem Var_covHat_le (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (dO : ℕ) (hO : ∀ i, G.outdeg i ≤ dO) (i j : O) (Δ : ℝ) (hΔ : 0 < Δ)
    (hdet : Δ ≤ if i = j then detDiag (cdesign p hp0 hp1) (G.xc clus) i
      else detSigma (cdesign p hp0 hp1) (G.xc clus) i j) :
    (cdesign p hp0 hp1).Var (covHat (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i j
        (aC (cdesign p hp0 hp1) (G.xc clus) i j) (bC (cdesign p hp0 hp1) (G.xc clus) i j)
        (cC (cdesign p hp0 hp1) (G.xc clus) i j)) ≤
      (M ^ 2 * ((dO / (p * (1 - p))) ^ 2 + 1 / (2 * Δ))) ^ 2 := by
  classical
  set P := cdesign (C := C) p hp0 hp1
  have hX0 : ∀ k z, 0 ≤ G.xc clus k z := fun k z => (G.x_mem_Icc k _).1
  have hX1 : ∀ k z, G.xc clus k z ≤ 1 := fun k z => (G.x_mem_Icc k _).2
  have hd : 0 < if i = j then detDiag P (G.xc clus) i else detSigma P (G.xc clus) i j :=
    lt_of_lt_of_le hΔ hdet
  have hsum := coef_sum_le P (G.xc clus) hX0 hX1 i j hd
  have h' : 1 / (2 * if i = j then detDiag P (G.xc clus) i else detSigma P (G.xc clus) i j) ≤
      1 / (2 * Δ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  exact Var_le_sq_of_abs_le P _ _ fun z =>
    abs_covHat_le p hp0 hp1 hp0' hp1' G clus α β M hM dO hO i j _ _ _ _ (hsum.trans h') z

omit [DecidableEq D] in
/-- **Lemma B.4 as printed, with `C = 2`.** Under the hypotheses of `Var_covHat_le`,
[`Var ĉᵢⱼ ≤ 2 M⁴ ((d_out/(p(1−p)))⁴ + 1/Δ²)`](goal). -/
theorem Var_covHat_le_paper (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (dO : ℕ) (hO : ∀ i, G.outdeg i ≤ dO) (i j : O) (Δ : ℝ) (hΔ : 0 < Δ)
    (hdet : Δ ≤ if i = j then detDiag (cdesign p hp0 hp1) (G.xc clus) i
      else detSigma (cdesign p hp0 hp1) (G.xc clus) i j) :
    (cdesign p hp0 hp1).Var (covHat (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i j
        (aC (cdesign p hp0 hp1) (G.xc clus) i j) (bC (cdesign p hp0 hp1) (G.xc clus) i j)
        (cC (cdesign p hp0 hp1) (G.xc clus) i j)) ≤
      2 * M ^ 4 * ((dO / (p * (1 - p))) ^ 4 + 1 / Δ ^ 2) := by
  classical
  refine (Var_covHat_le p hp0 hp1 hp0' hp1' G clus α β M hM dO hO i j Δ hΔ hdet).trans ?_
  set u := (dO / (p * (1 - p))) ^ 2
  set v := 1 / (2 * Δ)
  have hv : v ^ 2 ≤ 1 / Δ ^ 2 := by
    simp only [v]; rw [div_pow, one_pow, mul_pow]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg Δ])
  have huv : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
  have hM4 : 0 ≤ M ^ 4 := by positivity
  calc (M ^ 2 * (u + v)) ^ 2 = M ^ 4 * (u + v) ^ 2 := by ring
    _ ≤ M ^ 4 * (2 * (u ^ 2 + v ^ 2)) := mul_le_mul_of_nonneg_left huv hM4
    _ ≤ M ^ 4 * (2 * ((dO / (p * (1 - p))) ^ 4 + 1 / Δ ^ 2)) := by
        gcongr
        simp only [u]; rw [← pow_mul]
    _ = _ := by ring

end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
