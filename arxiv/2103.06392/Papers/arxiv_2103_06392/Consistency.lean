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
Harshaw et al. (arXiv:2103.06392v3), Thm 4.2 (consistency of ERL) and its lemmas, in the forms
the `Bipartite` files leave out.

- `moment_le` (**Lemma A.3, as printed**): `E|τᵢ − τ̂ᵢ|ˢ ≤ [M(2 + d_out/(p(1−p)))]ˢ` for every
  `s`. (`Bipartite.abs_tauI_sub_le` is the pointwise bound behind it.)
- `mse_le_paper` (**Thm 4.2, the printed finite-sample bound**):
  `E[(τ̂ − τ)²] ≤ κ d_div d_out [M(2 + d_out/(p(1−p)))]² / n` (the proof's bound). The proof
  goes through the intermediate bound `Bipartite.mse_le`.
- `erl_consistent_paper` (**Thm 4.2 as printed**): along a sequence of experiments satisfying
  Assumptions 1–2, `d_div d_out³ = o(n)` gives `E[(τ̂ − τ)²] → 0` and `τ̂ − τ → 0` in
  probability.
- `growth_of_sparse` (**the example after Thm 4.2**): bounded diversion degrees, outcome degrees
  `O(m/n)` and `m = o(n^{4/3})` (i.e. `m³/n⁴ → 0`) give `d_div d_out³ = o(n)`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open Bipartite

namespace NetworkInterference
namespace Harshaw

section Single

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]
variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

omit [DecidableEq O] [DecidableEq D] in
/-- **Lemma A.3 (moments of the unit-level errors).** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1'), [`|y| ≤ M`](hyp:hM) and [outcome degrees at most
`d_out`](hyp:hO), [`E|βᵢ − τ̂ᵢ|ˢ ≤ [M(2 + d_out/(p(1−p)))]ˢ` for every `s`](goal). -/
theorem moment_le (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (dO : ℕ) (hO : ∀ i, G.outdeg i ≤ dO) (i : O) (s : ℕ) :
    (cdesign p hp0 hp1).E (fun z =>
        |β i - tauI (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i z| ^ s) ≤
      (M * (2 + dO / (p * (1 - p)))) ^ s := by
  classical
  refine (FiniteDesign.E_mono _ fun z => ?_).trans_eq (FiniteDesign.E_const _ _)
  rw [abs_sub_comm]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_tauI_sub_le p hp0 hp1 hp0' hp1' G clus α β M hM dO hO i z) s

omit [DecidableEq O] [DecidableEq D] in
/-- **Thm 4.2, the printed finite-sample bound.** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1'), [`|y| ≤ M`](hyp:hM), [clusters of size at most `κ`](hyp:hκ) and
[degrees at most `d_div`, `d_out`](hyp:hD,hO), [`E[(τ̂ − τ)²] ≤
κ d_div d_out [M(2 + d_out/(p(1−p)))]² / n`](goal). -/
theorem mse_le_paper (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (κ dD dO : ℕ) (hκ : ∀ c, (univ.filter fun j => clus j = c).card ≤ κ)
    (hD : ∀ j, G.divdeg j ≤ dD) (hO : ∀ i, G.outdeg i ≤ dO) (hn : 0 < Fintype.card O) :
    (cdesign p hp0 hp1).E (fun z =>
        (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) z
          - atte (G.y α β)) ^ 2) ≤
      (κ * dD * dO : ℝ) * (M * (2 + dO / (p * (1 - p)))) ^ 2 / Fintype.card O := by
  classical
  refine (mse_le p hp0 hp1 hp0' hp1' G clus α β M hM κ dD dO hκ hD hO hn).trans ?_
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hn' : (0 : ℝ) < Fintype.card O := by exact_mod_cast hn
  refine div_le_div_of_nonneg_right ?_ hn'.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set x := (dO : ℝ) / (p * (1 - p)) with hx
  have hx0 : 0 ≤ x := by positivity
  rw [show M ^ 2 * (dO : ℝ) / (p * (1 - p)) = M ^ 2 * x by rw [hx]; ring, mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg M)

end Single

/-! ### The asymptotic statements -/

section Asymptotic

variable {O D C : ℕ → Type*} [∀ n, Fintype (O n)] [∀ n, DecidableEq (O n)]
  [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]

omit [(n : ℕ) → DecidableEq (O n)] in
/-- With no outcome units, the ERL estimate and the ATTE are both zero. -/
lemma mse_eq_zero_of_card_eq_zero (S : BipSeq O D C) (n : ℕ) (h0 : Fintype.card (O n) = 0) :
    (S.P n).E (fun z => (S.est n z - S.tau n) ^ 2) = 0 := by
  classical
  have h1 : ∀ z, S.est n z = 0 := fun z => by simp [BipSeq.est, erl, h0]
  have h2 : S.tau n = 0 := by simp [BipSeq.tau, atte, h0]
  rw [(S.P n).E_congr fun z => by rw [h1 z, h2]]
  simp

omit [(n : ℕ) → DecidableEq (O n)] in
/-- Intermediate step for Thm 4.2: the per-experiment MSE bound `κ M²/q · d_div d_out² / n`. -/
lemma mse_le_seq (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n) (n : ℕ) :
    (S.P n).E (fun z => (S.est n z - S.tau n) ^ 2) ≤
      κ * M ^ 2 / q * ((dD n : ℝ) * (dO n : ℝ) ^ 2 / Fintype.card (O n)) := by
  classical
  have hp0' : 0 < S.p n := by
    rcases (S.hp0 n).lt_or_eq with h | h
    · exact h
    · have := hpq n; rw [← h] at this; linarith
  have hp1' : S.p n < 1 := by
    rcases (S.hp1 n).lt_or_eq with h | h
    · exact h
    · have := hpq n; rw [h] at this; linarith
  rcases Nat.eq_zero_or_pos (Fintype.card (O n)) with h0 | hn
  · rw [mse_eq_zero_of_card_eq_zero S n h0, h0]; simp
  have h := mse_le (S.p n) (S.hp0 n) (S.hp1 n) hp0' hp1' (S.G n) (S.clus n) (S.α n) (S.β n) M
    (hM n) κ (dD n) (dO n) (hκ n) (hD n) (hO n) hn
  refine h.trans ?_
  have hpq' : 0 < S.p n * (1 - S.p n) := mul_pos hp0' (by linarith)
  have hn' : (0 : ℝ) < Fintype.card (O n) := by exact_mod_cast hn
  have hinv : 1 / (S.p n * (1 - S.p n)) ≤ 1 / q := one_div_le_one_div_of_le hq (hpq n)
  have hA : 0 ≤ (κ : ℝ) * M ^ 2 * ((dD n : ℝ) * (dO n : ℝ) ^ 2 / Fintype.card (O n)) := by
    positivity
  calc (κ * dD n * dO n : ℝ) * (M ^ 2 * dO n / (S.p n * (1 - S.p n))) / Fintype.card (O n)
      = (κ : ℝ) * M ^ 2 * ((dD n : ℝ) * (dO n : ℝ) ^ 2 / Fintype.card (O n)) *
          (1 / (S.p n * (1 - S.p n))) := by field_simp
    _ ≤ (κ : ℝ) * M ^ 2 * ((dD n : ℝ) * (dO n : ℝ) ^ 2 / Fintype.card (O n)) * (1 / q) :=
        mul_le_mul_of_nonneg_left hinv hA
    _ = _ := by ring

omit [(n : ℕ) → DecidableEq (O n)] in
/-- `d_div d_out² / n ≤ d_div d_out³ / n` (outcome degrees are at least one when there are
units). -/
lemma growth_two_le_three (S : BipSeq O D C) (dD dO : ℕ → ℕ)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n) (n : ℕ) :
    (dD n : ℝ) * (dO n : ℝ) ^ 2 / Fintype.card (O n) ≤
      (dD n : ℝ) * (dO n : ℝ) ^ 3 / Fintype.card (O n) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card (O n)) with h0 | hn
  · simp [h0]
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 hn
  have h2 : (1 : ℝ) ≤ dO n := by
    have := (S.G n).one_le_outdeg i
    exact_mod_cast this.trans (hO n i)
  have : (dO n : ℝ) ^ 2 ≤ (dO n : ℝ) ^ 3 := pow_le_pow_right₀ h2 (by norm_num)
  gcongr

omit [(n : ℕ) → DecidableEq (O n)] in
/-- **Thm 4.2 (consistency of ERL), as printed.** Along a sequence of experiments with
[`p(1 − p) ≥ q > 0`](hyp:hq,hpq), [`|y| ≤ M`](hyp:hM), [clusters of size at most
`κ`](hyp:hκ), [degrees at most `d_div n`, `d_out n`](hyp:hD,hO) and [the paper's growth
condition `d_div d_out³ = o(n)`](hyp:hgrowth), [`E[(τ̂ − τ)²] → 0` and `τ̂ − τ → 0` in
probability](goal). -/
theorem erl_consistent_paper (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (hgrowth : Tendsto (fun n => (dD n : ℝ) * (dO n : ℝ) ^ 3 / Fintype.card (O n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (S.P n).E (fun z => (S.est n z - S.tau n) ^ 2)) atTop (𝓝 0) ∧
    FiniteDesign.TendstoInProb (fun n => S.P n) (fun n => S.est n) (fun n => S.tau n) := by
  classical
  have hgrowth2 : Tendsto (fun n => (dD n : ℝ) * (dO n : ℝ) ^ 2 / Fintype.card (O n))
      atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity) (growth_two_le_three S dD dO hO) hgrowth
  have hlim : Tendsto (fun n => (S.P n).E (fun z => (S.est n z - S.tau n) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (S.P n).E_nonneg fun z => sq_nonneg _)
      (mse_le_seq S q hq hpq M hM κ hκ dD dO hD hO) ?_
    simpa using hgrowth2.const_mul (κ * M ^ 2 / q)
  refine ⟨hlim, fun ε hε => ?_⟩
  refine squeeze_zero (fun n => (S.P n).Pr_nonneg _) (fun n => ?_)
    ((hlim.div_const (ε ^ 2)).trans (by simp))
  exact Pr_dev_le (S.P n) _ _ hε

end Asymptotic

/-! ### The sparse-graph example after Thm 4.2 -/

/-- **The example after Thm 4.2.** If [diversion degrees are at most a constant `a`](hyp:hD),
[outcome degrees are at most `b m/n`](hyp:hO) and [`m³/n⁴ → 0`, i.e. `m = o(n^{4/3})`](hyp:hm),
then [`d_div d_out³ / n → 0`](goal). -/
theorem growth_of_sparse (a b : ℝ) (ha : 0 ≤ a) (m N : ℕ → ℝ)
    (hN : ∀ n, 0 < N n) (dD dO : ℕ → ℝ) (hD0 : ∀ n, 0 ≤ dD n)
    (hO0 : ∀ n, 0 ≤ dO n) (hD : ∀ n, dD n ≤ a) (hO : ∀ n, dO n ≤ b * m n / N n)
    (hm : Tendsto (fun n => m n ^ 3 / N n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n => dD n * dO n ^ 3 / N n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (mul_nonneg (hD0 n) (pow_nonneg (hO0 n) 3))
    (hN n).le) (fun n => ?_) (by simpa using hm.const_mul (a * b ^ 3))
  have hN' := hN n
  calc dD n * dO n ^ 3 / N n ≤ a * (b * m n / N n) ^ 3 / N n := by
        refine div_le_div_of_nonneg_right ?_ hN'.le
        exact mul_le_mul (hD n) (pow_le_pow_left₀ (hO0 n) (hO n) 3) (pow_nonneg (hO0 n) 3) ha
    _ = a * b ^ 3 * (m n ^ 3 / N n ^ 4) := by field_simp

end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
