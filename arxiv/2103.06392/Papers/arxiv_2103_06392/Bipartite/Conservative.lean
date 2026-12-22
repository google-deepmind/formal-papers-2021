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

public import Papers.arxiv_2103_06392.Bipartite.ExposureDesign

/-
Prop 5.2, the conservative variance estimator for degenerate pairs.

For a pair `(i, j)` whose normal equations cannot be solved ("bad"), §5.2 replaces
- a bad diagonal term by `yᵢ² Qᵢᵢ = τ̂ᵢ²` (unbiased for `E τ̂ᵢ² ≥ Var τ̂ᵢ`), and
- a bad off-diagonal term by an estimate of `½(Var τ̂ᵢ + Var τ̂ⱼ) ≥ Cov(τ̂ᵢ, τ̂ⱼ)`.

Results:
- `E_varHat'_sub`, `excess_nonneg`: with the off-diagonal fallback built from
  `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)` (squares of each unit's own outcome), `E[V̂'] − Var τ̂ = (1/n²) ∑∑ eᵢⱼ` with
  every `eᵢⱼ ≥ 0`, and `eᵢⱼ = 0` for good pairs. So the estimator is conservative.
- `excess_le`: with `|y| ≤ M`, `eᵢⱼ ≤ M²/Var xᵢ + M²/Var xⱼ`; under a cluster design
  (`Var_xc_ge`) that is `≤ M² (d_out(i) + d_out(j))/(p(1−p))`.
- `varHat'_excess_le_cluster`: summing over the bad pairs `𝓔`,
  `0 ≤ E[n V̂'] − n Var τ̂ ≤ (2M² d_out/(p(1−p))) · |𝓔|/n`.
- `excess_tight`: identical exposures with `yᵢ = M`, `yⱼ = −M` give `eᵢⱼ = 2M²/Var xᵢ` exactly.
  With `d` equal weights under Bernoulli(p), `Var xᵢ = p(1−p)/d`, so one bad pair contributes
  `2M² d/(p(1−p))`: the repaired estimator needs the factor `d_out`. The printed estimator does
  not (`fallback_excess_le_cluster` in `FallbackAggregate`).
- `paper_fallback_anticonservative`: the printed weighting function
  `R'ᵢⱼ = ½(R'ᵢᵢ + R'ⱼⱼ)`, multiplied by `yᵢ yⱼ` as for every other term, is *not*
  conservative. With one fair coin, `xᵢ = xⱼ = z`, `yᵢ = z`, `yⱼ = −z`, its expectation is −2,
  while `Cov(τ̂ᵢ, τ̂ⱼ) = −1`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O] [DecidableEq O]

section Estimator

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ) (Y : O → Ω → ℝ)
  (good : O → O → Prop) [DecidableRel good] (a b c : O → O → ℝ)

/-- The [diagonal term](goal): the solved estimator if `(i, i)` is good, else `yᵢ² Qᵢᵢ`. -/
noncomputable def cDiag (i : O) (z : Ω) : ℝ :=
  if good i i then covHat P X Y i i (a i i) (b i i) (c i i) z else Y i z * Y i z * Q P X i i z

/-- The [pairwise term](goal) of the conservative estimator. -/
noncomputable def cHat' (i j : O) (z : Ω) : ℝ :=
  if i = j then cDiag P X Y good a b c i z
  else if good i j then covHat P X Y i j (a i j) (b i j) (c i j) z
  else (cDiag P X Y good a b c i z + cDiag P X Y good a b c j z) / 2

/-- The [conservative variance estimator](goal) `V̂' = (1/n²) ∑ᵢ ∑ⱼ ĉ'ᵢⱼ`. -/
noncomputable def varHat' (z : Ω) : ℝ :=
  (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j, cHat' P X Y good a b c i j z

omit [DecidableEq O] in
/-- The [set `𝓔` of bad pairs](goal): those whose normal equations are not solved. -/
def badPairs : Finset (O × O) := univ.filter fun e => ¬ good e.1 e.2

omit [DecidableEq O] in
lemma mem_badPairs (i j : O) : (i, j) ∈ badPairs good ↔ ¬ good i j := by
  simp [badPairs]

end Estimator

section Linear

variable (P : FiniteDesign Ω) (X : O → Ω → ℝ) (α β : O → ℝ)
  (good : O → O → Prop) [DecidableRel good] (a b c : O → O → ℝ)

local notation "Y" => linY X α β
local notation "τ" => tauI P X (linY X α β)

omit [Fintype O] [DecidableEq O] in
/-- `E[τ̂ᵢ²] = Var τ̂ᵢ + βᵢ²`. -/
lemma E_tau_sq (i : O) (hV : P.Var (X i) ≠ 0) :
    P.E (fun z => τ i z * τ i z) = P.Var (τ i) + β i ^ 2 := by
  have h : P.E (τ i) = β i := E_tauI_linear P X α β i hV
  rw [P.Var_eq, h]
  simp only [sq]; ring

/-- The [diagonal excess](goal) `dᵢ = E ĉ'ᵢᵢ − Var τ̂ᵢ`: 0 if good, `βᵢ²` if bad. -/
noncomputable def dEx (i : O) : ℝ := if good i i then 0 else β i ^ 2

omit [DecidableEq O] [Fintype O] in
lemma E_cDiag [Finite O] (hS : ∀ i j, good i j → Solves P X i j (a i j) (b i j) (c i j))
    (hV : ∀ i, P.Var (X i) ≠ 0) (i : O) :
    P.E (cDiag P X Y good a b c i) = P.Var (τ i) + dEx β good i := by
  have := Fintype.ofFinite O
  classical
  unfold cDiag dEx
  split_ifs with hg
  · rw [E_covHat P X α β i i _ _ _ (hS i i hg) (hV i) (hV i), P.Cov_self, add_zero]
  · rw [show (fun z => Y i z * Y i z * Q P X i i z) = fun z => τ i z * τ i z from
      funext fun z => Y_Y_Q P X Y i i z]
    exact E_tau_sq P X α β i (hV i)

/-- The [pairwise excess](goal) `eᵢⱼ = E ĉ'ᵢⱼ − Cov(τ̂ᵢ, τ̂ⱼ)`. -/
noncomputable def eEx (i j : O) : ℝ :=
  if i = j then dEx β good i
  else if good i j then 0
  else (P.Var (τ i) + P.Var (τ j)) / 2 - P.Cov (τ i) (τ j) + (dEx β good i + dEx β good j) / 2

omit [Fintype O] in
lemma E_cHat' [Finite O] (hS : ∀ i j, good i j → Solves P X i j (a i j) (b i j) (c i j))
    (hV : ∀ i, P.Var (X i) ≠ 0) (i j : O) :
    P.E (cHat' P X Y good a b c i j) = P.Cov (τ i) (τ j) + eEx P X α β good i j := by
  have := Fintype.ofFinite O
  unfold cHat' eEx
  split_ifs with hij hg
  · subst hij; rw [E_cDiag P X α β good a b c hS hV, P.Cov_self]
  · rw [E_covHat P X α β i j _ _ _ (hS i j hg) (hV i) (hV j), add_zero]
  · rw [show (fun z => (cDiag P X Y good a b c i z + cDiag P X Y good a b c j z) / 2)
        = fun z => (1 / 2 : ℝ) * (cDiag P X Y good a b c i z + cDiag P X Y good a b c j z)
        from funext fun z => by ring, P.E_const_mul, P.E_add,
      E_cDiag P X α β good a b c hS hV, E_cDiag P X α β good a b c hS hV]
    ring

/-- **Exact excess.** `E[V̂'] − Var τ̂ = (1/n²) ∑ᵢ ∑ⱼ eᵢⱼ`. -/
theorem E_varHat'_sub (hS : ∀ i j, good i j → Solves P X i j (a i j) (b i j) (c i j))
    (hV : ∀ i, P.Var (X i) ≠ 0) :
    P.E (varHat' P X Y good a b c) - P.Var (erl P X Y) =
      (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j, eEx P X α β good i j := by
  unfold varHat'
  rw [Var_erl, P.E_const_mul, P.E_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.E_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E_cHat' P X α β good a b c hS hV]; ring

omit [Fintype O] [DecidableEq O] in
lemma dEx_nonneg (i : O) : 0 ≤ dEx β good i := by
  unfold dEx; split_ifs <;> positivity

omit [Fintype O] in
/-- Good pairs have no excess. -/
lemma eEx_of_good (i j : O) (h : good i j) : eEx P X α β good i j = 0 := by
  unfold eEx dEx
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij, h]

omit [Fintype O] in
/-- Every pairwise excess is non-negative: `2 Cov ≤ Var + Var` since `Var(τ̂ᵢ − τ̂ⱼ) ≥ 0`. -/
lemma excess_nonneg (i j : O) : 0 ≤ eEx P X α β good i j := by
  unfold eEx
  split_ifs
  · exact dEx_nonneg β good i
  · exact le_rfl
  · have hvar : 0 ≤ P.Var (fun z => τ i z - τ j z) :=
      P.E_nonneg fun z => sq_nonneg _
    rw [P.Var_sub] at hvar
    have := dEx_nonneg β good i
    have := dEx_nonneg β good j
    linarith

/-- **Prop 5.2 (conservative), corrected.** `E[V̂'] ≥ Var τ̂`. -/
theorem varHat'_conservative (hS : ∀ i j, good i j → Solves P X i j (a i j) (b i j) (c i j))
    (hV : ∀ i, P.Var (X i) ≠ 0) :
    P.Var (erl P X Y) ≤ P.E (varHat' P X Y good a b c) := by
  have h := E_varHat'_sub P X α β good a b c hS hV
  have : 0 ≤ (1 / (Fintype.card O : ℝ)) ^ 2 * ∑ i, ∑ j, eEx P X α β good i j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      excess_nonneg P X α β good i j)
  linarith

omit [Fintype O] [DecidableEq O] in
/-- With `|y| ≤ M`, `E τ̂ᵢ² ≤ M²/Var xᵢ`. -/
lemma E_tau_sq_le (M : ℝ) (hM : ∀ k z, |Y k z| ≤ M) (i : O) (hV : 0 < P.Var (X i)) :
    P.E (fun z => τ i z * τ i z) ≤ M ^ 2 / P.Var (X i) := by
  have hpt : ∀ z, τ i z * τ i z ≤ M ^ 2 / P.Var (X i) ^ 2 * (X i z - P.E (X i)) ^ 2 := by
    intro z
    have hy : Y i z ^ 2 ≤ M ^ 2 := by
      have := hM i z; nlinarith [abs_nonneg (Y i z), sq_abs (Y i z)]
    unfold tauI
    rw [show Y i z * (X i z - P.E (X i)) / P.Var (X i) * (Y i z * (X i z - P.E (X i)) /
        P.Var (X i)) = Y i z ^ 2 * ((X i z - P.E (X i)) ^ 2 / P.Var (X i) ^ 2) by
      field_simp]
    rw [show M ^ 2 / P.Var (X i) ^ 2 * (X i z - P.E (X i)) ^ 2
        = M ^ 2 * ((X i z - P.E (X i)) ^ 2 / P.Var (X i) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  have hmono : P.E (fun z => τ i z * τ i z) ≤
      P.E (fun z => M ^ 2 / P.Var (X i) ^ 2 * (X i z - P.E (X i)) ^ 2) := by
    have := P.E_nonneg (X := fun z => M ^ 2 / P.Var (X i) ^ 2 * (X i z - P.E (X i)) ^ 2
      - τ i z * τ i z) fun z => by linarith [hpt z]
    rw [P.E_sub] at this; linarith
  rw [P.E_const_mul] at hmono
  calc _ ≤ _ := hmono
    _ = M ^ 2 / P.Var (X i) := by
      rw [show P.E (fun z => (X i z - P.E (X i)) ^ 2) = P.Var (X i) from rfl]
      field_simp

omit [Fintype O] in
/-- **Excess bound.** With `|y| ≤ M` and positive exposure variances,
`eᵢⱼ ≤ M²/Var xᵢ + M²/Var xⱼ`. -/
theorem excess_le (M : ℝ) (hM : ∀ k z, |Y k z| ≤ M) (hV : ∀ i, 0 < P.Var (X i)) (i j : O) :
    eEx P X α β good i j ≤ M ^ 2 / P.Var (X i) + M ^ 2 / P.Var (X j) := by
  have hi := E_tau_sq_le P X α β M hM i (hV i)
  have hj := E_tau_sq_le P X α β M hM j (hV j)
  rw [E_tau_sq P X α β i (hV i).ne'] at hi
  rw [E_tau_sq P X α β j (hV j).ne'] at hj
  have hMi : 0 ≤ M ^ 2 / P.Var (X i) := div_nonneg (sq_nonneg M) (hV i).le
  have hMj : 0 ≤ M ^ 2 / P.Var (X j) := div_nonneg (sq_nonneg M) (hV j).le
  have hvi : 0 ≤ P.Var (τ i) := P.E_nonneg fun z => sq_nonneg _
  have hvj : 0 ≤ P.Var (τ j) := P.E_nonneg fun z => sq_nonneg _
  have hdi : dEx β good i ≤ β i ^ 2 := by unfold dEx; split_ifs <;> [positivity; exact le_rfl]
  have hdj : dEx β good j ≤ β j ^ 2 := by unfold dEx; split_ifs <;> [positivity; exact le_rfl]
  have hd0i := dEx_nonneg β good i
  have hd0j := dEx_nonneg β good j
  unfold eEx
  split_ifs with hij
  · subst hij; nlinarith [sq_nonneg (β i)]
  · positivity
  · have hsum : 0 ≤ P.Var (fun z => τ i z + τ j z) := P.E_nonneg fun z => sq_nonneg _
    have hexp : P.Var (fun z => τ i z + τ j z) =
      P.Var (τ i) + P.Var (τ j) + 2 * P.Cov (τ i) (τ j) := by
      have := P.Var_sub (τ i) (fun z => -τ j z)
      simp only [sub_neg_eq_add] at this
      rw [this]
      rw [show (fun z => -τ j z) = fun z => (-1 : ℝ) * τ j z from funext fun z => by ring,
        P.Var_const_mul, P.Cov_const_mul_right]; ring
    rw [hexp] at hsum
    nlinarith

/-- **Repaired fallback, one pair.** Under an independent cluster design with `0 < p < 1`, the
repaired term `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)` has excess `eᵢⱼ ≤ M² (d_out(i) + d_out(j))/(p(1−p))`. Summed over
the bad pairs this is the `O(|𝓔| d_out/n)` rate of `varHat'_excess_le_cluster`. It concerns the
repaired estimator `V̂'` of this file, not the printed one, whose excess is `O(|𝓔|/n)`
(`fallback_excess_le_cluster`). -/
theorem excess_le_cluster {D C : Type*} [Fintype D] [Fintype C] [DecidableEq C]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
    (G : BGraph O D) (clus : D → C) (α β : O → ℝ) (good : O → O → Prop) [DecidableRel good]
    (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M) (i j : O) :
    eEx (cdesign p hp0 hp1) (G.xc clus) α β good i j ≤
      M ^ 2 * (G.outdeg i + G.outdeg j) / (p * (1 - p)) := by
  classical
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hdeg : ∀ k, 0 < (G.outdeg k : ℝ) := by
    intro k
    have hne : (univ.filter fun j => G.w k j ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have := G.row_sum k
      rw [Finset.sum_eq_zero fun j _ => not_not.1 (h (Finset.mem_univ j))] at this
      norm_num at this
    unfold BGraph.outdeg; exact_mod_cast hne.card_pos
  have hVpos : ∀ k, 0 < (cdesign p hp0 hp1).Var (G.xc clus k) := fun k =>
    lt_of_lt_of_le (div_pos hpq (hdeg k)) (Var_xc_ge p hp0 hp1 G clus k)
  have hinv : ∀ k, M ^ 2 / (cdesign p hp0 hp1).Var (G.xc clus k) ≤
      M ^ 2 * G.outdeg k / (p * (1 - p)) := by
    intro k
    have h1 := Var_xc_ge p hp0 hp1 G clus k
    rw [div_le_div_iff₀ (hVpos k) hpq]
    rw [div_le_iff₀ (hdeg k)] at h1
    nlinarith [sq_nonneg M]
  calc _ ≤ _ := excess_le _ _ α β good M hM hVpos i j
    _ ≤ M ^ 2 * G.outdeg i / (p * (1 - p)) + M ^ 2 * G.outdeg j / (p * (1 - p)) :=
      add_le_add (hinv i) (hinv j)
    _ = _ := by ring

/-- **Repaired fallback, aggregate bound.** Under [an independent cluster design with
`0 < p < 1`](hyp:hp0',hp1'), linear responses with [`|y| ≤ M`](hyp:hM), [outcome degrees at most
`d_out`](hyp:hO), [coefficients that solve the normal equations on every good pair](hyp:hS) and
[at least one outcome unit](hyp:hn), [the normalized repaired estimator satisfies
`0 ≤ E[n V̂'] − n Var τ̂ ≤ (2M² d_out/(p(1−p))) · |𝓔|/n`](goal), where `𝓔` is the set of pairs that
are not good (`badPairs`). -/
theorem varHat'_excess_le_cluster {D C : Type*} [Fintype D] [Fintype C] [DecidableEq C]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
    (G : BGraph O D) (clus : D → C) (α β : O → ℝ) (good : O → O → Prop) [DecidableRel good]
    (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (dO : ℕ) (hO : ∀ i, G.outdeg i ≤ dO) (a b c : O → O → ℝ)
    (hS : ∀ i j, good i j →
      Solves (cdesign p hp0 hp1) (G.xc clus) i j (a i j) (b i j) (c i j))
    (hn : 0 < Fintype.card O) :
    0 ≤ (Fintype.card O : ℝ) * ((cdesign p hp0 hp1).E (varHat' (cdesign p hp0 hp1) (G.xc clus)
        (linY (G.xc clus) α β) good a b c)
      - (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) ∧
    (Fintype.card O : ℝ) * ((cdesign p hp0 hp1).E (varHat' (cdesign p hp0 hp1) (G.xc clus)
        (linY (G.xc clus) α β) good a b c)
      - (cdesign p hp0 hp1).Var (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) ≤
      2 * M ^ 2 * dO / (p * (1 - p)) * ((badPairs good).card / Fintype.card O) := by
  have hV := fun k => (Var_xc_pos p hp0 hp1 hp0' hp1' G clus k).ne'
  refine ⟨mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.2 (varHat'_conservative _ _ α β good a b c hS hV)), ?_⟩
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hn' : (0 : ℝ) < Fintype.card O := by exact_mod_cast hn
  have hterm : ∀ i j, eEx (cdesign p hp0 hp1) (G.xc clus) α β good i j ≤
      if (i, j) ∈ badPairs good then 2 * M ^ 2 * dO / (p * (1 - p)) else 0 := by
    intro i j
    by_cases h : good i j
    · rw [ite_eq_right (by simpa [mem_badPairs] using h), eEx_of_good _ _ α β good i j h]
    · rw [ite_eq_left ((mem_badPairs good i j).2 h)]
      refine (excess_le_cluster p hp0 hp1 hp0' hp1' G clus α β good M hM i j).trans ?_
      have hi : (G.outdeg i : ℝ) ≤ dO := by exact_mod_cast hO i
      have hj : (G.outdeg j : ℝ) ≤ dO := by exact_mod_cast hO j
      refine div_le_div_of_nonneg_right ?_ hpq.le
      nlinarith [sq_nonneg M]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset O)) =>
    Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset O)) => hterm i j
  rw [sum_sum_ite_mem] at hsum
  rw [E_varHat'_sub _ _ α β good a b c hS hV]
  calc _ ≤ (Fintype.card O : ℝ) * ((1 / (Fintype.card O : ℝ)) ^ 2 *
        ((badPairs good).card * (2 * M ^ 2 * dO / (p * (1 - p))))) := by gcongr
    _ = _ := by field_simp

end Linear

omit [Fintype O] in
/-- **Tightness, for the repaired fallback `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`.** If `xⱼ = xᵢ`, `yᵢ = M` and
`yⱼ = −M` (zero slopes), both diagonals are good, and `(i, j)` is bad, then `eᵢⱼ = 2M²/Var xᵢ`. -/
theorem excess_tight (P : FiniteDesign Ω) (X : O → Ω → ℝ) (M : ℝ) (i j : O) (hij : i ≠ j)
    (hX : X j = X i) (hV : P.Var (X i) ≠ 0)
    (good : O → O → Prop) [DecidableRel good] (hgi : good i i) (hgj : good j j)
    (hb : ¬ good i j) (α : O → ℝ) (hαi : α i = M) (hαj : α j = -M) :
    eEx P X α 0 good i j = 2 * M ^ 2 / P.Var (X i) := by
  have hτj : tauI P X (linY X α 0) j = fun z => -tauI P X (linY X α 0) i z := by
    funext z; simp [tauI, linY, hX, hαi, hαj]; ring
  have hEi : P.E (tauI P X (linY X α 0) i) = 0 := E_tauI_linear P X α 0 i hV
  have hvar : P.Var (tauI P X (linY X α 0) i) = M ^ 2 / P.Var (X i) := by
    rw [P.Var_eq, hEi]
    have : (fun z => tauI P X (linY X α 0) i z ^ 2) =
        fun z => M ^ 2 / P.Var (X i) ^ 2 * (X i z - P.E (X i)) ^ 2 := by
      funext z; simp [tauI, linY, hαi]; field_simp
    rw [this, P.E_const_mul, show P.E (fun z => (X i z - P.E (X i)) ^ 2) = P.Var (X i) from rfl]
    field_simp; ring
  unfold eEx dEx
  rw [ite_eq_right hij, ite_eq_right hb, ite_eq_left hgi, ite_eq_left hgj, hτj]
  rw [show (fun z => -tauI P X (linY X α 0) i z) = fun z => (-1 : ℝ) * tauI P X (linY X α 0) i z
    from funext fun z => by ring, P.Var_const_mul, P.Cov_const_mul_right, P.Cov_self, hvar]
  ring

section PaperFallback

/-- One fair coin. -/
@[expose] noncomputable def coin : FiniteDesign Bool where
  p := fun _ => 1 / 2
  p_nonneg := fun _ => by norm_num
  p_sum := by simp

/-- **The printed fallback is anti-conservative.** With `xᵢ = xⱼ = z` for one fair coin and
`yᵢ = z`, `yⱼ = −z`, the printed off-diagonal fallback `yᵢ yⱼ · ½(Qᵢᵢ + Qⱼⱼ)` has expectation
−2 but `Cov(τ̂ᵢ, τ̂ⱼ) = −1`. -/
theorem paper_fallback_anticonservative :
    let X : Fin 2 → Bool → ℝ := fun _ z => ind z
    let Y : Fin 2 → Bool → ℝ := linY X 0 ![1, -1]
    coin.E (fun z => Y 0 z * Y 1 z * ((Q coin X 0 0 z + Q coin X 1 1 z) / 2)) = -2 ∧
      coin.Cov (tauI coin X Y 0) (tauI coin X Y 1) = -1 := by
  intro X Y
  constructor <;>
  · simp [FiniteDesign.Cov, FiniteDesign.Var, FiniteDesign.E, coin, tauI, Q, linY, X, Y, ind]
    norm_num

end PaperFallback

end Bipartite

end Papers.arxiv_2103_06392
