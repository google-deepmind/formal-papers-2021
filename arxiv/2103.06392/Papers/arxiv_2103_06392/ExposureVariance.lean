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

public import Papers.arxiv_2103_06392.Bipartite.FallbackAggregate

/-
Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie (arXiv:2103.06392v3): exposure-level facts
that the `Bipartite` files do not already cover.

- `Var_x_ge_of_cov_nonneg` (**Lemma A.2, as printed**): for *any* design in which the treatment
  indicators are pairwise non-negatively correlated and each has variance at least `v`,
  `Var xᵢ ≥ v / d_out(i)`. With `Pr(zⱼ = 1) = p` this is the printed `p(1−p)/d_out`.
  (`Bipartite.Var_xc_ge` is the special case of an independent cluster design.)
- `detD_eq_zero_iff` (**§5.2, the remark after Assumption 4**): under a design with full support,
  `det Σᵢᵢ = 0` iff the exposure takes at most two values. So `det Σᵢᵢ > 0` iff `xᵢ` takes at
  least three values, as the paper says.
- `detDiag_eq_zero_of_single` (**same remark**): an outcome unit incident to a single diversion
  unit has `det Σᵢᵢ = 0` under every design.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Bipartite

namespace NetworkInterference
namespace Harshaw

/-! ### Lemma A.2 for general designs -/

section LemmaA2

variable {O D : Type*} [Fintype O] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- `∑ⱼ wᵢⱼ² ≥ 1 / d_out(i)` (Cauchy–Schwarz on the support of row `i`). -/
lemma one_div_outdeg_le_sum_sq (G : BGraph O D) (i : O) :
    1 / (G.outdeg i : ℝ) ≤ ∑ j, G.w i j ^ 2 := by
  classical
  classical
  set T := univ.filter fun j => G.w i j ≠ 0 with hT
  have hsumT : ∑ j ∈ T, G.w i j = 1 := by
    rw [← G.row_sum i]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    by_contra h
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hsqT : ∑ j ∈ T, G.w i j ^ 2 = ∑ j, G.w i j ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    by_contra h
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => h (by rw [h0]; ring)⟩)
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun j => G.w i j)
  rw [hsumT, one_pow] at hcs
  have hTpos : (0 : ℝ) < T.card := by
    rcases Finset.eq_empty_or_nonempty T with h | h
    · rw [h, Finset.sum_empty] at hsumT; norm_num at hsumT
    · exact_mod_cast h.card_pos
  have hcard : (T.card : ℝ) = G.outdeg i := rfl
  rw [← hcard, ← hsqT, div_le_iff₀ hTpos]
  linarith

/-- **Lemma A.2 (general designs).** For [any design `P`](hyp:P) under which [each treatment
indicator has variance at least `v ≥ 0`](hyp:hv0,hv) and [distinct indicators are non-negatively
correlated](hyp:hcov), [the exposure variance is at least `v / d_out(i)`](goal). -/
theorem Var_x_ge_of_cov_nonneg (P : FiniteDesign (D → Bool)) (G : BGraph O D) (i : O) (v : ℝ)
    (hv0 : 0 ≤ v) (hv : ∀ j, v ≤ P.Var (fun z => ind (z j)))
    (hcov : ∀ j l, j ≠ l → 0 ≤ P.Cov (fun z => ind (z j)) (fun z => ind (z l))) :
    v / G.outdeg i ≤ P.Var (G.x i) := by
  have hVar : P.Var (G.x i) =
      ∑ j, ∑ l, G.w i j * G.w i l * P.Cov (fun z => ind (z j)) (fun z => ind (z l)) := by
    unfold BGraph.x
    exact P.Var_linear_comb univ (fun j => G.w i j) (fun j z => ind (z j))
  have hterm : ∀ j l, 0 ≤ G.w i j * G.w i l * P.Cov (fun z => ind (z j)) (fun z => ind (z l)) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl
      rw [P.Cov_self]
      exact mul_nonneg (mul_nonneg (G.w_nonneg i j) (G.w_nonneg i j))
        (P.E_nonneg fun _ => sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (G.w_nonneg i j) (G.w_nonneg i l)) (hcov j l hjl)
  have hdiag : ∑ j, G.w i j ^ 2 * v ≤ P.Var (G.x i) := by
    rw [hVar]
    refine Finset.sum_le_sum fun j _ => ?_
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => hterm j l) (Finset.mem_univ j))
    rw [P.Cov_self, sq]
    exact mul_le_mul_of_nonneg_left (hv j) (mul_nonneg (G.w_nonneg i j) (G.w_nonneg i j))
  have hsq := one_div_outdeg_le_sum_sq G i
  calc v / G.outdeg i = v * (1 / G.outdeg i) := by ring
    _ ≤ v * ∑ j, G.w i j ^ 2 := mul_le_mul_of_nonneg_left hsq hv0
    _ = ∑ j, G.w i j ^ 2 * v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := hdiag

/-- **Lemma A.2 as printed.** If [every treatment indicator has variance `p(1−p)`](hyp:hv) (it is
a Bernoulli(`p`) variable) and [distinct indicators are non-negatively correlated](hyp:hcov),
then [`Var xᵢ ≥ p(1−p)/d_out(i)`](goal). -/
theorem Var_x_ge_paper (P : FiniteDesign (D → Bool)) (G : BGraph O D) (i : O) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv : ∀ j, P.Var (fun z => ind (z j)) = p * (1 - p))
    (hcov : ∀ j l, j ≠ l → 0 ≤ P.Cov (fun z => ind (z j)) (fun z => ind (z l))) :
    p * (1 - p) / G.outdeg i ≤ P.Var (G.x i) :=
  Var_x_ge_of_cov_nonneg P G i _ (mul_nonneg hp0 (by linarith)) (fun j => (hv j).ge) hcov

end LemmaA2

/-! ### When is `det Σᵢᵢ` zero? -/

section DetDiag

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω)

/-- If [`x` takes only the values `a` and `b`](hyp:hab), then [`det Σ = 0`](goal) (any design). -/
theorem detD_eq_zero_of_two_values (x : Ω → ℝ) (a b : ℝ) (hab : ∀ z, x z = a ∨ x z = b) :
    detD P x = 0 := by
  have hsq : ∀ z, x z * x z = (a + b) * x z + (-(a * b)) := by
    intro z
    rcases hab z with h | h <;> rw [h] <;> ring
  have hE : P.E (fun z => (a + b) * x z + -(a * b)) = (a + b) * P.E x + -(a * b) := by
    rw [P.E_add, P.E_const_mul, P.E_const]
  have hV : P.Var (fun z => x z * x z) = (a + b) ^ 2 * P.Var x := by
    rw [P.Var_congr hsq]
    unfold FiniteDesign.Var
    rw [hE]
    refine (P.E_congr fun z => ?_).trans (P.E_const_mul _ _)
    ring
  have hC : P.Cov x (fun z => x z * x z) = (a + b) * P.Var x := by
    rw [P.Cov_congr (fun z => rfl) hsq]
    unfold FiniteDesign.Cov FiniteDesign.Var
    rw [hE]
    refine (P.E_congr fun z => ?_).trans (P.E_const_mul _ _)
    ring
  unfold detD
  rw [hV, hC]
  ring

/-- **`det Σᵢᵢ = 0` iff the exposure takes at most two values** (§5.2, the remark after
Assumption 4). For [a design with full support](hyp:hp), [`det Σ = 0`](goal) iff [`x` takes at
most two values](goal). -/
theorem detD_eq_zero_iff (hp : ∀ z, 0 < P.p z) (x : Ω → ℝ) :
    detD P x = 0 ↔ ∃ a b, ∀ z, x z = a ∨ x z = b := by
  constructor
  · intro hdet
    by_cases hV : P.Var x = 0
    · exact ⟨P.E x, P.E x, fun z => Or.inl (eq_E_of_Var_eq_zero P hp x hV z)⟩
    -- The residual `x² − λx`, `λ = Cov(x, x²)/Var x`, has variance `det/Var x = 0`.
    set lam := P.Cov x (fun z => x z * x z) / P.Var x with hlam
    have hres : P.Var (fun z => x z * x z - lam * x z) = 0 := by
      rw [P.Var_sub, P.Var_const_mul, P.Cov_const_mul_right, P.Cov_comm]
      unfold detD at hdet
      have : P.Var (fun z => x z * x z) =
          P.Cov x (fun z => x z * x z) ^ 2 / P.Var x := by
        rw [eq_div_iff hV]
        linarith [hdet, mul_comm (P.Var x) (P.Var fun z => x z * x z)]
      rw [this, hlam]
      field_simp
      ring
    have hconst := eq_E_of_Var_eq_zero P hp _ hres
    by_cases hΩ : Nonempty Ω
    · obtain ⟨z₀⟩ := hΩ
      refine ⟨x z₀, lam - x z₀, fun z => ?_⟩
      have h1 := hconst z
      have h2 := hconst z₀
      have : (x z - x z₀) * (x z - (lam - x z₀)) = 0 := by
        have := h1.trans h2.symm
        linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    · exact ⟨0, 0, fun z => absurd ⟨z⟩ hΩ⟩
  · rintro ⟨a, b, hab⟩
    exact detD_eq_zero_of_two_values P x a b hab

end DetDiag

section Single

variable {O D : Type*} [Fintype O] [Fintype D] [DecidableEq D]

omit [Fintype O] in
/-- `det Σᵢᵢ` is the single-exposure determinant of `xᵢ`. -/
lemma detDiag_eq_detD (P : FiniteDesign (D → Bool)) (X : O → (D → Bool) → ℝ) (i : O) :
    detDiag P X i = detD P (X i) := rfl

/-- **An outcome unit with one incident diversion unit has `det Σᵢᵢ = 0`** (§5.2: "such a
condition cannot be satisfied when an outcome unit is incident to only a single diversion unit").
If [`wᵢⱼ = 0` for every `j ≠ j₀`](hyp:hw), then [`det Σᵢᵢ = 0` under every design](goal). -/
theorem detDiag_eq_zero_of_single (P : FiniteDesign (D → Bool)) (G : BGraph O D) (i : O)
    (j₀ : D) (hw : ∀ j, j ≠ j₀ → G.w i j = 0) : detDiag P G.x i = 0 := by
  rw [detDiag_eq_detD]
  have hw0 : G.w i j₀ = 1 := by
    rw [← G.row_sum i, Finset.sum_eq_single j₀ (fun j _ hj => hw j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
  refine detD_eq_zero_of_two_values P _ 0 1 fun z => ?_
  have : G.x i z = ind (z j₀) := by
    unfold BGraph.x
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hw j hj, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hw0, one_mul]
  rw [this]
  cases z j₀ <;> simp

end Single

end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
