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

public import Papers.arxiv_2103_06392.Bipartite.ClusterMoments

/-
Thm 5.1 with §5.1's zero rule.

§5.1 defines the variance estimator with `Rᵢⱼ = 0` whenever `Cov(xᵢ, xⱼ) = 0`, and Thm 5.1 claims
it is unbiased under Assumption 4 (every `det Σᵢⱼ > 0`) and linear responses, for any design.

- `varHatZ`, `E_varHatZ_sub`: the zero-rule estimator's exact bias is
  `−(1/n²) ∑_{Cov(xᵢ,xⱼ)=0} Cov(τ̂ᵢ, τ̂ⱼ)`, for any design.
- `varHatZ_unbiased_cluster`: under an independent cluster design with `0 < p < 1` the bias is
  zero (by `Cov_tauI_zero`), so Thm 5.1 holds there.
- `thm_5_1_counterexample`: **Thm 5.1 is false for general designs, even under Assumption 4.**
  Complete randomization of 2 of 4 diversion units, `w₀ = (0, 0, ¼, ¾)`, `w₁ = (0, ½, ¼, ¼)`,
  `y = x`. Assumption 4 holds for every pair (`detDiag > 0`, `detSigma > 0`) and
  `Cov(x₀, x₁) = 0`, but `Cov(τ̂₀, τ̂₁) = −1/2`, so `E[V̂] − Var(τ̂) = 1/4`.

`ZeroCov.zero_cov_rule_fails` refutes only the sentence in §5.1: its `x₁ = z₃` is binary, so
`det Σ₁₁ = 0` and Assumption 4 fails there. The example here satisfies Assumption 4 and uses a
standard design, so it refutes Thm 5.1 itself.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

section ZeroRule

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ)

/-- The [2×2 determinant on the diagonal](goal) `det Σᵢᵢ = Var xᵢ Var xᵢ² − Cov(xᵢ, xᵢ²)²`. -/
@[expose] noncomputable def detDiag (i : O) : ℝ :=
  P.Var (X i) * P.Var (prod X i i) - P.Cov (X i) (prod X i i) ^ 2

/-- The [§5.1 variance estimator with the zero rule](goal): pairs with `Cov(xᵢ, xⱼ) = 0` get
weight 0. -/
@[expose] noncomputable def varHatZ (Y : O → Ω → ℝ) (a b c : O → O → ℝ) (z : Ω) : ℝ :=
  (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j,
    if P.Cov (X i) (X j) = 0 then 0 else covHat P X Y i j (a i j) (b i j) (c i j) z

variable (α β : O → ℝ)

/-- **Exact bias of the zero rule.** If the coefficients solve the normal equations on every
pair with `Cov(xᵢ, xⱼ) ≠ 0`, then `E[V̂] − Var τ̂ = −(1/n²) ∑_{Cov(xᵢ,xⱼ)=0} Cov(τ̂ᵢ, τ̂ⱼ)`. -/
theorem E_varHatZ_sub (a b c : O → O → ℝ)
    (hS : ∀ i j, P.Cov (X i) (X j) ≠ 0 → Solves P X i j (a i j) (b i j) (c i j))
    (hV : ∀ i, P.Var (X i) ≠ 0) :
    P.E (varHatZ P X (linY X α β) a b c) - P.Var (erl P X (linY X α β)) =
      -((1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j,
        if P.Cov (X i) (X j) = 0 then
          P.Cov (tauI P X (linY X α β) i) (tauI P X (linY X α β) j) else 0) := by
  unfold varHatZ
  rw [Var_erl, P.E_const_mul, P.E_sum, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.E_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · simp
  · rw [E_covHat P X α β i j _ _ _ (hS i j h) (hV i) (hV j)]; ring

/-- **Thm 5.1 holds under independent cluster designs.** With `0 < p < 1`, the zero rule costs
nothing: `E[V̂] = Var τ̂`. -/
theorem varHatZ_unbiased_cluster {D C : Type*} [Fintype D] [Fintype C]
    [DecidableEq C] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
    (G : BGraph O D) (clus : D → C) (a b c : O → O → ℝ)
    (hS : ∀ i j, (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus j) ≠ 0 →
      Solves (cdesign p hp0 hp1) (G.xc clus) i j (a i j) (b i j) (c i j))
    (hV : ∀ i, (cdesign p hp0 hp1).Var (G.xc clus i) ≠ 0) :
    (cdesign p hp0 hp1).E (varHatZ (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) a b c)
      = (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β)) := by
  classical
  have h := E_varHatZ_sub (cdesign p hp0 hp1) (G.xc clus) α β a b c hS hV
  have h0 : ∀ i j, (if (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus j) = 0 then
      (cdesign p hp0 hp1).Cov (tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i)
        (tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) j) else 0) = 0 := by
    intro i j
    split_ifs with hc
    · exact Cov_tauI_zero p hp0 hp1 hp0' hp1' G clus (fun l t => α l + β l * t) i j hc
    · rfl
  simp only [h0, Finset.sum_const_zero, mul_zero, neg_zero] at h
  linarith

end ZeroRule

namespace Thm51

/-- The six 2-subsets of four diversion units, as assignments: `{0,1}, {0,2}, {0,3}, {1,2},
{1,3}, {2,3}`. -/
def assign : Fin 6 → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, false, true, false], ![true, false, false, true],
    ![false, true, true, false], ![false, true, false, true], ![false, false, true, true]]

/-- The six assignments are distinct. -/
theorem assign_injective : Function.Injective assign := by decide

/-- Each assignment treats exactly two of the four diversion units. -/
theorem card_assign (k : Fin 6) : (univ.filter fun j => assign k j = true).card = 2 := by
  revert k; decide

/-- The uniform design on `Fin 6`. -/
noncomputable def unif6 : FiniteDesign (Fin 6) where
  p := fun _ => 1 / 6
  p_nonneg := fun _ => by norm_num
  p_sum := by simp

/-- **Complete randomization of 2 of 4 units**: uniform over the `C(4,2) = 6` assignments that
treat exactly two units (`assign_injective`, `card_assign`). -/
noncomputable def cr : FiniteDesign (Fin 4 → Bool) := unif6.map assign

lemma E_cr (f : (Fin 4 → Bool) → ℝ) :
    cr.E f = (f (assign 0) + f (assign 1) + f (assign 2) + f (assign 3) + f (assign 4)
      + f (assign 5)) / 6 := by
  unfold cr
  rw [FiniteDesign.E_map]
  simp [FiniteDesign.E, unif6, Fin.sum_univ_succ]
  ring

/-- The graph: outcome unit 0 has weights `(0, 0, ¼, ¾)`, outcome unit 1 has `(0, ½, ¼, ¼)`. -/
noncomputable def G : BGraph (Fin 2) (Fin 4) where
  w := ![![0, 0, 1/4, 3/4], ![0, 1/2, 1/4, 1/4]]
  w_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  row_sum := by intro i; fin_cases i <;> (simp [Fin.sum_univ_four]; norm_num)

/-! Exposure values on the six assignments. -/

section Values

lemma x00 : G.x 0 (assign 0) = 0 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x01 : G.x 0 (assign 1) = 1 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x02 : G.x 0 (assign 2) = 3 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x03 : G.x 0 (assign 3) = 1 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x04 : G.x 0 (assign 4) = 3 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x05 : G.x 0 (assign 5) = 1 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]
  norm_num

lemma x10 : G.x 1 (assign 0) = 1 / 2 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x11 : G.x 1 (assign 1) = 1 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x12 : G.x 1 (assign 2) = 1 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]

lemma x13 : G.x 1 (assign 3) = 3 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]
  norm_num

lemma x14 : G.x 1 (assign 4) = 3 / 4 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]
  norm_num

lemma x15 : G.x 1 (assign 5) = 1 / 2 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_four, ind]
  norm_num

end Values

lemma E0 : cr.E (G.x 0) = 1 / 2 := by
  simp only [E_cr, x00, x01, x02, x03, x04, x05]
  norm_num

lemma E1 : cr.E (G.x 1) = 1 / 2 := by
  simp only [E_cr, x10, x11, x12, x13, x14, x15]
  norm_num

lemma V0 : cr.Var (G.x 0) = 1 / 8 := by
  simp only [FiniteDesign.Var_eq, E_cr, x00, x01, x02, x03, x04, x05]
  norm_num

lemma V1 : cr.Var (G.x 1) = 1 / 24 := by
  simp only [FiniteDesign.Var_eq, E_cr, x10, x11, x12, x13, x14, x15]
  norm_num

/-- The exposures are uncorrelated. -/
theorem cov_x : cr.Cov (G.x 0) (G.x 1) = 0 := by
  simp only [FiniteDesign.Cov_eq, E_cr, x00, x01, x02, x03, x04, x05, x10, x11, x12, x13, x14, x15]
  norm_num

/-- **Assumption 4 holds on the diagonal.** -/
theorem detDiag_pos (i : Fin 2) : 0 < detDiag cr G.x i := by
  have h0 : 0 < detDiag cr G.x 0 := by
    simp only [detDiag, prod, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr, x00, x01,
      x02, x03, x04, x05]
    norm_num
  have h1 : 0 < detDiag cr G.x 1 := by
    simp only [detDiag, prod, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr,
      x10, x11, x12, x13, x14, x15]
    norm_num
  fin_cases i
  exacts [h0, h1]

/-- **Assumption 4 holds off the diagonal.** -/
theorem detSigma_pos (i j : Fin 2) (hij : i ≠ j) : 0 < detSigma cr G.x i j := by
  have h01 : 0 < detSigma cr G.x 0 1 := by
    simp only [detSigma, prod, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr, x00, x01,
      x02, x03, x04, x05, x10, x11, x12, x13, x14, x15]
    norm_num
  have h10 : 0 < detSigma cr G.x 1 0 := by
    simp only [detSigma, prod, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, E_cr, x00, x01,
      x02, x03, x04, x05, x10, x11, x12, x13, x14, x15]
    norm_num
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h10
  · exact absurd rfl hij

/-- Linear responses `y = x`. -/
noncomputable abbrev Y : Fin 2 → (Fin 4 → Bool) → ℝ := linY G.x 0 1

/-- The unit-level ERL terms are correlated: `Cov(τ̂₀, τ̂₁) = −1/2`. -/
theorem cov_tau : cr.Cov (tauI cr G.x Y 0) (tauI cr G.x Y 1) = -1 / 2 := by
  have h0 : tauI cr G.x Y 0 = fun z => G.x 0 z * (G.x 0 z - 1 / 2) * 8 := by
    funext z; simp only [tauI, Y, linY, E0, V0, Pi.zero_apply, Pi.one_apply]; ring
  have h1 : tauI cr G.x Y 1 = fun z => G.x 1 z * (G.x 1 z - 1 / 2) * 24 := by
    funext z; simp only [tauI, Y, linY, E1, V1, Pi.zero_apply, Pi.one_apply]; ring
  rw [h0, h1]
  simp only [FiniteDesign.Cov_eq, E_cr, x00, x01, x02, x03, x04, x05, x10, x11, x12, x13, x14, x15]
  norm_num

/-- The Cramer's-rule coefficients of App. B.1 (with the corrected diagonal `b`). -/
noncomputable def ca (i j : Fin 2) : ℝ :=
  if i = j then cr.Var (G.x i) / detDiag cr G.x i
  else (cr.Var (G.x i) * cr.Var (G.x j) - cr.Cov (G.x i) (G.x j) ^ 2) / detSigma cr G.x i j

/-- The Cramer's-rule coefficient `b` of App. B.1 (with the corrected diagonal sign). -/
noncomputable def cb (i j : Fin 2) : ℝ :=
  if i = j then -cr.Cov (G.x i) (prod G.x i i) / detDiag cr G.x i
  else (cr.Cov (G.x i) (G.x j) * cr.Cov (prod G.x i j) (G.x j)
    - cr.Var (G.x j) * cr.Cov (prod G.x i j) (G.x i)) / detSigma cr G.x i j

/-- The Cramer's-rule coefficient `c` of App. B.1 (zero on the diagonal). -/
noncomputable def cc (i j : Fin 2) : ℝ :=
  if i = j then 0
  else (cr.Cov (G.x i) (G.x j) * cr.Cov (prod G.x i j) (G.x i)
    - cr.Var (G.x i) * cr.Cov (prod G.x i j) (G.x j)) / detSigma cr G.x i j

lemma solves (i j : Fin 2) : Solves cr G.x i j (ca i j) (cb i j) (cc i j) := by
  by_cases h : i = j
  · subst h
    simp only [ca, cb, cc, ite_true]
    exact solves_diag_of_det cr G.x i (detDiag_pos i).ne'
  · simp only [ca, cb, cc, ite_eq_right h]
    exact solves_of_det cr G.x i j (detSigma_pos i j h).ne'

/-- **Thm 5.1 is false for general designs, even under Assumption 4.** Under complete
randomization of 2 of 4 diversion units, Assumption 4 holds for every pair, the exposures of the
two outcome units are uncorrelated, and the §5.1 estimator (zero rule, exact coefficients) has
`E[V̂] − Var(τ̂) = 1/4`. -/
theorem thm_5_1_counterexample :
    (∀ i, 0 < detDiag cr G.x i) ∧ (∀ i j, i ≠ j → 0 < detSigma cr G.x i j) ∧
      cr.Cov (G.x 0) (G.x 1) = 0 ∧
      cr.E (varHatZ cr G.x Y ca cb cc) - cr.Var (erl cr G.x Y) = 1 / 4 := by
  refine ⟨detDiag_pos, detSigma_pos, cov_x, ?_⟩
  have hV : ∀ i, cr.Var (G.x i) ≠ 0 := by
    have h0 : cr.Var (G.x 0) ≠ 0 := by rw [V0]; norm_num
    have h1 : cr.Var (G.x 1) ≠ 0 := by rw [V1]; norm_num
    intro i; fin_cases i
    exacts [h0, h1]
  rw [E_varHatZ_sub cr G.x 0 1 ca cb cc (fun i j _ => solves i j) hV]
  have hc10 : cr.Cov (G.x 1) (G.x 0) = 0 := by rw [cr.Cov_comm]; exact cov_x
  have hd0 : cr.Cov (G.x 0) (G.x 0) ≠ 0 := by rw [cr.Cov_self]; exact hV 0
  have hd1 : cr.Cov (G.x 1) (G.x 1) ≠ 0 := by rw [cr.Cov_self]; exact hV 1
  have hτ : cr.Cov (tauI cr G.x (linY G.x 0 1) 1) (tauI cr G.x (linY G.x 0 1) 0) = -1 / 2 := by
    rw [cr.Cov_comm]; exact cov_tau
  have hτ' : cr.Cov (tauI cr G.x (linY G.x 0 1) 0) (tauI cr G.x (linY G.x 0 1) 1) = -1 / 2 :=
    cov_tau
  simp only [Fin.sum_univ_two, ite_eq_left cov_x, ite_eq_left hc10, ite_eq_right hd0,
    ite_eq_right hd1, hτ, hτ']
  norm_num

end Thm51

end Bipartite

end Papers.arxiv_2103_06392
