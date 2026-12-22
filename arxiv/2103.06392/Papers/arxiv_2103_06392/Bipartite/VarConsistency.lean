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

public import Papers.arxiv_2103_06392.Bipartite.CLT
public import Papers.arxiv_2103_06392.Bipartite.Remarks

/-
Thm 5.3 (consistency of the variance estimator), corrected rate.

The estimator is §5.1's `V̂` with the zero rule (`varHatZ`, `Thm51Counterexample`), with the
closed-form coefficients of App. B.1 (Cramer's rule off the diagonal, the corrected 2×2
solution on it: `aC`, `bC`, `cC`). Under an independent cluster design it is unbiased
(`varHatZ_unbiased_cluster`), so its mean squared error is a variance.

- `coef_sum_le`: for `[0,1]`-valued exposures, `|aᵢⱼ| + |bᵢⱼ| + |cᵢⱼ| ≤ 1/(2 det Σᵢⱼ)` (the paper's
  Lemma B.3 has `≤ 2/Δ` for each coefficient; the sharper constant is because covariances of
  `[0,1]` variables are at most `1/4`).
- `abs_covHat_le`: `|ĉᵢⱼ| ≤ M² ((d_out/(p(1−p)))² + A)` when `|a|+|b|+|c| ≤ A`.
- `mse_varHatZ_le` (finite sample): `E[(n V̂ − n Var τ̂)²] ≤ 8 L² (κ d_div d_out)³ / n`,
  `L = M² ((d_out/(p(1−p)))² + A)`, by Causalean's pair-counting bound `var_edge_sum_le`.
- `varHat_mse_le` (paper's Δ): `E[(n V̂ − n Var τ̂)²] ≤
  16 κ³ M⁴ (d_div³ d_out⁷/(q⁴ n) + d_div³ d_out³/(4 Δ² n))`.
- `varHat_consistent` (**Thm 5.3, corrected**): if `d_div³ d_out⁷ = o(n)` and
  `d_div³ d_out³ / (Δ² n) → 0`, the MSE tends to zero and `n V̂ − n Var τ̂ → 0` in probability.

**Correction.** The paper states the rate `O((d_div³ d_out⁷ + 1/Δ²)/n)` and hence the condition
`Δ = ω(n^{-1/2})`. Its own proof (App. B.3, last display) gives
`(4C/n)(d_div d_out)³ M⁴ ((d_out/p(1−p))⁴ + 1/Δ²)`: the dependency-count factor `(d_div d_out)³`
multiplies the `1/Δ²` term too, and is dropped in the final step. The correct rate (proved here)
is `O((d_div³ d_out⁷ + d_div³ d_out³/Δ²)/n)`, so the `Δ` condition must be
`d_div³ d_out³/(Δ² n) → 0`; it reduces to the printed one only when the degrees are bounded.
We also only need `Δ` to bound the determinants of pairs with `Cov(xᵢ, xⱼ) ≠ 0` (the others
are zeroed by the zero rule), not all pairs.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace Bipartite

section Coef

variable {Ω O : Type*} [Fintype Ω] [Fintype O] [DecidableEq O]
variable (P : FiniteDesign Ω) (X : O → Ω → ℝ)

/-- The [closed-form coefficient `aᵢⱼ`](goal) of App. B.1 (corrected on the diagonal). -/
noncomputable def aC (i j : O) : ℝ :=
  if i = j then P.Var (X i) / detDiag P X i
  else (P.Var (X i) * P.Var (X j) - P.Cov (X i) (X j) ^ 2) / detSigma P X i j

/-- The [closed-form coefficient `bᵢⱼ`](goal) of App. B.1 (corrected on the diagonal). -/
noncomputable def bC (i j : O) : ℝ :=
  if i = j then -P.Cov (X i) (prod X i i) / detDiag P X i
  else (P.Cov (X i) (X j) * P.Cov (prod X i j) (X j)
    - P.Var (X j) * P.Cov (prod X i j) (X i)) / detSigma P X i j

/-- The [closed-form coefficient `cᵢⱼ`](goal) of App. B.1 (`0` on the diagonal). -/
noncomputable def cC (i j : O) : ℝ :=
  if i = j then 0
  else (P.Cov (X i) (X j) * P.Cov (prod X i j) (X i)
    - P.Var (X i) * P.Cov (prod X i j) (X j)) / detSigma P X i j

omit [Fintype O] in
/-- The closed-form coefficients solve the normal equations when the relevant determinant is
nonzero. -/
theorem solves_C (i j : O) (hd : i = j → detDiag P X i ≠ 0)
    (ho : i ≠ j → detSigma P X i j ≠ 0) :
    Solves P X i j (aC P X i j) (bC P X i j) (cC P X i j) := by
  by_cases h : i = j
  · subst h
    simp only [aC, bC, cC, ite_true]
    exact solves_diag_of_det P X i (hd rfl)
  · simp only [aC, bC, cC, ite_eq_right h]
    exact solves_of_det P X i j (ho h)

/-- `2 |Cov(U, W)| ≤ Var U + Var W`. -/
lemma abs_Cov_le_half (U W : Ω → ℝ) : |P.Cov U W| ≤ (P.Var U + P.Var W) / 2 := by
  have h1 : 0 ≤ P.Var (fun z => U z - W z) := P.E_nonneg fun z => sq_nonneg _
  have h2 : 0 ≤ P.Var (fun z => U z - -W z) := P.E_nonneg fun z => sq_nonneg _
  rw [P.Var_sub] at h1 h2
  rw [show (fun z => -W z) = fun z => (-1 : ℝ) * W z from funext fun z => by ring,
    P.Var_const_mul, P.Cov_const_mul_right] at h2
  rw [abs_le]
  constructor <;> nlinarith

/-- Covariances of `[0,1]`-valued statistics are at most `1/4` in absolute value. -/
lemma abs_Cov_le_quarter (U W : Ω → ℝ) (hU0 : ∀ z, 0 ≤ U z) (hU1 : ∀ z, U z ≤ 1)
    (hW0 : ∀ z, 0 ≤ W z) (hW1 : ∀ z, W z ≤ 1) : |P.Cov U W| ≤ 1 / 4 := by
  have := abs_Cov_le_half P U W
  have := Var_le_quarter P U hU0 hU1
  have := Var_le_quarter P W hW0 hW1
  linarith

lemma abs_mul_sub_mul_le (x y u v : ℝ) (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4)
    (hu : |u| ≤ 1 / 4) (hv : |v| ≤ 1 / 4) : |x * y - u * v| ≤ 1 / 8 := by
  have h1 : |x * y| ≤ 1 / 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have h2 : |u * v| ≤ 1 / 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]
  calc |x * y - u * v| ≤ |x * y| + |u * v| := abs_sub _ _
    _ ≤ 1 / 8 := by linarith

omit [Fintype O] in
/-- **Coefficient bound (App. B.3, Lemma "bounded var coeff", sharpened).** For `[0,1]`-valued
exposures and a positive determinant `d` (`det Σᵢᵢ` on the diagonal, `det Σᵢⱼ` off it),
`|aᵢⱼ| + |bᵢⱼ| + |cᵢⱼ| ≤ 1/(2d)`. -/
theorem coef_sum_le (hX0 : ∀ i z, 0 ≤ X i z) (hX1 : ∀ i z, X i z ≤ 1) (i j : O)
    (hd : 0 < if i = j then detDiag P X i else detSigma P X i j) :
    |aC P X i j| + |bC P X i j| + |cC P X i j| ≤
      1 / (2 * if i = j then detDiag P X i else detSigma P X i j) := by
  have hprod0 : ∀ k l z, 0 ≤ prod X k l z := fun k l z => mul_nonneg (hX0 k z) (hX0 l z)
  have hprod1 : ∀ k l z, prod X k l z ≤ 1 := fun k l z =>
    (mul_le_mul (hX1 k z) (hX1 l z) (hX0 l z) zero_le_one).trans_eq (mul_one 1)
  have hC : ∀ U W : Ω → ℝ, (∀ z, 0 ≤ U z) → (∀ z, U z ≤ 1) → (∀ z, 0 ≤ W z) →
      (∀ z, W z ≤ 1) → |P.Cov U W| ≤ 1 / 4 := fun U W => abs_Cov_le_quarter P U W
  have hV : ∀ k, |P.Var (X k)| ≤ 1 / 4 := by
    intro k
    rw [← P.Cov_self]; exact hC _ _ (hX0 k) (hX1 k) (hX0 k) (hX1 k)
  by_cases h : i = j
  · subst h
    simp only [ite_true] at hd ⊢
    simp only [aC, bC, cC, ite_true, abs_zero, add_zero, abs_div, abs_neg, abs_of_pos hd]
    have h1 := hV i
    have h2 := hC (X i) (prod X i i) (hX0 i) (hX1 i) (hprod0 i i) (hprod1 i i)
    rw [← add_div, div_le_div_iff₀ hd (by positivity)]
    nlinarith [abs_nonneg (P.Var (X i))]
  · simp only [ite_eq_right h] at hd ⊢
    simp only [aC, bC, cC, ite_eq_right h, abs_div, abs_of_pos hd]
    have hij := hC (X i) (X j) (hX0 i) (hX1 i) (hX0 j) (hX1 j)
    have hpi := hC (prod X i j) (X i) (hprod0 i j) (hprod1 i j) (hX0 i) (hX1 i)
    have hpj := hC (prod X i j) (X j) (hprod0 i j) (hprod1 i j) (hX0 j) (hX1 j)
    have e1 := abs_mul_sub_mul_le _ _ _ _ (hV i) (hV j) hij hij
    have e2 := abs_mul_sub_mul_le _ _ _ _ hij hpj (hV j) hpi
    have e3 := abs_mul_sub_mul_le _ _ _ _ hij hpi (hV i) hpj
    rw [sq (P.Cov (X i) (X j))]
    rw [← add_div, ← add_div, div_le_div_iff₀ hd (by positivity)]
    nlinarith

end Coef

section Cluster

variable {O D C : Type*} [Fintype O] [DecidableEq O] [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]
variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

omit [DecidableEq O] [DecidableEq D] in
/-- `1/Var xᵢ ≤ d_out/(p(1−p))` under the cluster design. -/
lemma inv_Var_xc_le (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (dO : ℕ) (hO : ∀ i, G.outdeg i ≤ dO) (i : O) :
    1 / (cdesign p hp0 hp1).Var (G.xc clus i) ≤ dO / (p * (1 - p)) := by
  classical
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  have hV := Var_xc_pos p hp0 hp1 hp0' hp1' G clus i
  have hVge := Var_xc_ge p hp0 hp1 G clus i
  have hdeg : (0 : ℝ) < G.outdeg i := by exact_mod_cast G.one_le_outdeg i
  have hdO : (G.outdeg i : ℝ) ≤ dO := by exact_mod_cast hO i
  rw [div_le_div_iff₀ hV hpq, one_mul]
  rw [div_le_iff₀ hdeg] at hVge
  nlinarith

omit [DecidableEq O] [DecidableEq D] in
/-- **Size of one pairwise covariance estimate.** If `|y| ≤ M` and `|a|+|b|+|c| ≤ A`, then
`|ĉᵢⱼ| ≤ M² ((d_out/(p(1−p)))² + A)`. -/
theorem abs_covHat_le (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (dO : ℕ) (hO : ∀ i, G.outdeg i ≤ dO) (i j : O) (a b c A : ℝ)
    (habc : |a| + |b| + |c| ≤ A) (z : C → Bool) :
    |covHat (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) i j a b c z| ≤
      M ^ 2 * ((dO / (p * (1 - p))) ^ 2 + A) := by
  classical
  set P := cdesign (C := C) p hp0 hp1
  set X := G.xc clus
  have hX0 : ∀ k z, 0 ≤ X k z := fun k z => (G.x_mem_Icc k _).1
  have hX1 : ∀ k z, X k z ≤ 1 := fun k z => (G.x_mem_Icc k _).2
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM i z)
  have hdev : ∀ k, |X k z - P.E (X k)| ≤ 1 := fun k =>
    abs_x_sub_E_le P (X k) (hX0 k) (hX1 k) z
  have hnorm : ∀ k, |(X k z - P.E (X k)) / P.Var (X k)| ≤ dO / (p * (1 - p)) := by
    intro k
    have hV := Var_xc_pos p hp0 hp1 hp0' hp1' G clus k
    rw [abs_div, abs_of_pos hV]
    calc |X k z - P.E (X k)| / P.Var (X k) ≤ 1 / P.Var (X k) :=
          div_le_div_of_nonneg_right (hdev k) hV.le
      _ ≤ _ := inv_Var_xc_le p hp0 hp1 hp0' hp1' G clus dO hO k
  have hQ : |Q P X i j z| ≤ (dO / (p * (1 - p))) ^ 2 := by
    unfold Q
    rw [abs_mul, sq]
    exact mul_le_mul (hnorm i) (hnorm j) (abs_nonneg _) (le_trans (abs_nonneg _) (hnorm i))
  have hS : |S P X i j a b c z| ≤ A := by
    unfold S
    have hp : |prod X i j z - P.E (prod X i j)| ≤ 1 :=
      abs_x_sub_E_le P (prod X i j) (fun z => mul_nonneg (hX0 i z) (hX0 j z))
        (fun z =>
          (mul_le_mul (hX1 i z) (hX1 j z) (hX0 j z) zero_le_one).trans_eq (mul_one 1)) z
    calc _ ≤ |a * (prod X i j z - P.E (prod X i j))| + |b * (X i z - P.E (X i))|
            + |c * (X j z - P.E (X j))| := abs_add_three _ _ _
      _ ≤ |a| * 1 + |b| * 1 + |c| * 1 := by
          rw [abs_mul, abs_mul, abs_mul]
          gcongr
          · exact hdev i
          · exact hdev j
      _ ≤ A := by linarith
  have hY : |linY X α β i z * linY X α β j z| ≤ M ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hM i z) (hM j z) (abs_nonneg _) hM0
  unfold covHat
  rw [abs_mul]
  calc |linY X α β i z * linY X α β j z| * |Q P X i j z - S P X i j a b c z|
      ≤ M ^ 2 * (|Q P X i j z| + |S P X i j a b c z|) :=
        mul_le_mul hY (abs_sub _ _) (abs_nonneg _) (sq_nonneg M)
    _ ≤ M ^ 2 * ((dO / (p * (1 - p))) ^ 2 + A) := by gcongr

omit [DecidableEq O] [DecidableEq D] in
/-- Under the cluster design with `0 < p < 1`, `Cov(xᵢ, xⱼ) ≠ 0` iff `i` and `j` share a
cluster. -/
lemma Cov_xc_ne_zero_iff (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (i j : O) : (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus j) ≠ 0 ↔ j ∈ G.dep clus i := by
  classical
  have hpq : 0 < p * (1 - p) := mul_pos hp0' (by linarith)
  rw [Cov_xc]
  unfold BGraph.dep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h h0 =>
    h ((mul_eq_zero.1 h0).resolve_left hpq.ne')⟩

omit [DecidableEq O] [DecidableEq D] in
/-- **Thm 5.3, finite-sample form.** Under an independent cluster design with `0 < p < 1`,
`|y| ≤ M`, clusters of size `≤ κ`, degrees `≤ d_div`, `≤ d_out`, and coefficients that solve the
normal equations on every pair with `Cov(xᵢ, xⱼ) ≠ 0` and satisfy `|a|+|b|+|c| ≤ A` there,
`E[(n V̂ − n Var τ̂)²] ≤ 8 L² (κ d_div d_out)³ / n` with `L = M² ((d_out/(p(1−p)))² + A)`. -/
theorem mse_varHatZ_le (hp0' : 0 < p) (hp1' : p < 1) (G : BGraph O D) (clus : D → C)
    (α β : O → ℝ) (M : ℝ) (hM : ∀ k z, |linY (G.xc clus) α β k z| ≤ M)
    (κ dD dO : ℕ) (hκ : ∀ c, (univ.filter fun j => clus j = c).card ≤ κ)
    (hD : ∀ j, G.divdeg j ≤ dD) (hO : ∀ i, G.outdeg i ≤ dO)
    (a b c : O → O → ℝ)
    (hS : ∀ i j, (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus j) ≠ 0 →
      Solves (cdesign p hp0 hp1) (G.xc clus) i j (a i j) (b i j) (c i j))
    (A : ℝ) (hA : 0 ≤ A)
    (habc : ∀ i j, (cdesign p hp0 hp1).Cov (G.xc clus i) (G.xc clus j) ≠ 0 →
      |a i j| + |b i j| + |c i j| ≤ A)
    (hn : 0 < Fintype.card O) :
    (cdesign p hp0 hp1).E (fun z =>
        ((Fintype.card O : ℝ) *
          varHatZ (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β) a b c z
          - (Fintype.card O : ℝ) * (cdesign p hp0 hp1).Var
            (erl (cdesign p hp0 hp1) (G.xc clus) (linY (G.xc clus) α β))) ^ 2) ≤
      8 * (M ^ 2 * ((dO / (p * (1 - p))) ^ 2 + A)) ^ 2 * ((κ * dD * dO : ℕ) : ℝ) ^ 3 /
        Fintype.card O := by
  classical
  classical
  set P := cdesign (C := C) p hp0 hp1
  set X := G.xc clus
  set Y := linY X α β
  set n : ℝ := (Fintype.card O : ℝ) with hn'
  have hnpos : 0 < n := by simp only [hn']; exact_mod_cast hn
  have hM0 : 0 ≤ M := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 hn
    exact le_trans (abs_nonneg _) (hM i fun _ => true)
  set L : ℝ := M ^ 2 * ((dO / (p * (1 - p))) ^ 2 + A) with hL
  have hL0 : 0 ≤ L := by
    have : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    positivity
  set F : O → O → (C → Bool) → ℝ := fun i j z =>
    if P.Cov (X i) (X j) = 0 then 0 else covHat P X Y i j (a i j) (b i j) (c i j) z with hF
  -- `n V̂ = (1/n) ∑ᵢ∑ⱼ F i j`, with mean `n Var τ̂`.
  have hW : ∀ z, n * varHatZ P X Y a b c z = (1 / n) * ∑ i, ∑ j, F i j z := by
    intro z
    simp only [varHatZ, hF]
    field_simp
    rfl
  have hEW : P.E (fun z => n * varHatZ P X Y a b c z) = n * P.Var (erl P X Y) := by
    rw [P.E_const_mul]
    congr 1
    exact varHatZ_unbiased_cluster α β p hp0 hp1 hp0' hp1' G clus a b c hS
      fun i => (Var_xc_pos p hp0 hp1 hp0' hp1' G clus i).ne'
  have hmse : P.E (fun z => (n * varHatZ P X Y a b c z - n * P.Var (erl P X Y)) ^ 2) =
      P.Var (fun z => (1 / n) * ∑ i, ∑ j, F i j z) := by
    rw [← hEW]
    unfold FiniteDesign.Var
    rw [P.E_congr fun z => (hW z).symm]
    exact P.E_congr fun z => by rw [hW z]
  rw [hmse, P.Var_const_mul]
  have hVle := Var_pair_sum_le p hp0 hp1 G clus F
    (fun i j zc zc' hi hj => by
      simp only [hF]
      split_ifs
      · rfl
      · simp only [covHat, Q, S, prod, Y, linY]
        rw [show X i zc = X i zc' from hi, show X j zc = X j zc' from hj])
    L hL0
    (fun i j _ z => by
      simp only [hF]
      split_ifs with h0
      · simpa using hL0
      · exact abs_covHat_le p hp0 hp1 hp0' hp1' G clus α β M hM dO hO i j _ _ _ A
          (habc i j h0) z)
    (fun i j hij => by
      funext z
      simp only [hF]
      rw [ite_eq_left (not_not.1 fun h => hij
        ((Cov_xc_ne_zero_iff p hp0 hp1 hp0' hp1' G clus i j).1 h))])
    κ dD dO hκ hD hO
  calc (1 / n) ^ 2 * P.Var (fun z => ∑ i, ∑ j, F i j z)
      ≤ (1 / n) ^ 2 * (8 * L ^ 2 * (((κ * dD * dO : ℕ) : ℝ) ^ 3 * n)) :=
        mul_le_mul_of_nonneg_left hVle (by positivity)
    _ = 8 * L ^ 2 * ((κ * dD * dO : ℕ) : ℝ) ^ 3 / n := by
        field_simp

end Cluster

/-! ### The asymptotic statement -/

namespace BipSeq

variable {O D C : ℕ → Type*} [∀ n, Fintype (O n)] [∀ n, DecidableEq (O n)]
  [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
  (S : BipSeq O D C)

/-- The [variance estimate](goal) `V̂` of experiment `n`: §5.1's estimator with the zero rule
and the closed-form coefficients of App. B.1. -/
noncomputable abbrev vhat (n : ℕ) : (C n → Bool) → ℝ :=
  varHatZ (S.P n) (S.X n) (S.Y n) (aC (S.P n) (S.X n)) (bC (S.P n) (S.X n)) (cC (S.P n) (S.X n))

end BipSeq

/-- Markov's inequality for a squared deviation: `Pr[ε ≤ |W − w|] ≤ E[(W − w)²]/ε²`. -/
lemma Pr_dev_le {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω) (W : Ω → ℝ) (w : ℝ) {ε : ℝ}
    (hε : 0 < ε) : P.Pr (fun z => ε ≤ |W z - w|) ≤ P.E (fun z => (W z - w) ^ 2) / ε ^ 2 := by
  classical
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [div_eq_mul_one_div, ← P.E_mul_const]
  refine FiniteDesign.E_mono P fun z => ?_
  unfold FiniteDesign.ind
  split_ifs with h
  · rw [mul_one_div, le_div_iff₀ hε2, one_mul, ← sq_abs (W z - w)]
    exact pow_le_pow_left₀ hε.le h 2
  · positivity

section Asymptotic

variable {O D C : ℕ → Type*} [∀ n, Fintype (O n)] [∀ n, DecidableEq (O n)]
  [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]

/-- **Thm 5.3, finite-sample rate (corrected).** Under Assumptions 1–2 and non-degenerate
exposures with `det Σᵢᵢ ≥ Δₙ > 0` and `det Σᵢⱼ ≥ Δₙ` for every pair with `Cov(xᵢ, xⱼ) ≠ 0`,
`E[(n V̂ − n Var τ̂)²] ≤ 16 κ³ M⁴ (d_div³ d_out⁷/(q⁴ n) + d_div³ d_out³/(4 Δ² n))`. -/
theorem varHat_mse_le (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (Δ : ℕ → ℝ) (hΔ : ∀ n, 0 < Δ n) (hΔdiag : ∀ n i, Δ n ≤ detDiag (S.P n) (S.X n) i)
    (hΔoff : ∀ n i j, i ≠ j → (S.P n).Cov (S.X n i) (S.X n j) ≠ 0 →
      Δ n ≤ detSigma (S.P n) (S.X n) i j)
    (n : ℕ) (hn : 0 < Fintype.card (O n)) :
    (S.P n).E (fun z => ((Fintype.card (O n) : ℝ) * S.vhat n z
        - (Fintype.card (O n) : ℝ) * S.V n) ^ 2) ≤
      16 * (κ : ℝ) ^ 3 * M ^ 4 *
        ((dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 7 / (q ^ 4 * Fintype.card (O n))
          + (dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 3 / (4 * Δ n ^ 2 * Fintype.card (O n))) := by
  classical
  have hp0' : 0 < S.p n := by
    rcases (S.hp0 n).lt_or_eq with h | h
    · exact h
    · have := hpq n; rw [← h] at this; linarith
  have hp1' : S.p n < 1 := by
    rcases (S.hp1 n).lt_or_eq with h | h
    · exact h
    · have := hpq n; rw [h] at this; linarith
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hn
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM n i₀ fun _ => true)
  have hdO1 : (1 : ℝ) ≤ dO n := by exact_mod_cast (S.G n).one_le_outdeg i₀ |>.trans (hO n i₀)
  have hdD0 : (0 : ℝ) ≤ dD n := Nat.cast_nonneg _
  have hpq' : 0 < S.p n * (1 - S.p n) := mul_pos hp0' (by linarith)
  have hX0 : ∀ i z, 0 ≤ S.X n i z := fun i z => ((S.G n).x_mem_Icc i _).1
  have hX1 : ∀ i z, S.X n i z ≤ 1 := fun i z => ((S.G n).x_mem_Icc i _).2
  -- Coefficients: solve, and are bounded by `1/(2Δ)`.
  have hdet : ∀ i j, (S.P n).Cov (S.X n i) (S.X n j) ≠ 0 →
      Δ n ≤ if i = j then detDiag (S.P n) (S.X n) i else detSigma (S.P n) (S.X n) i j := by
    intro i j h
    split_ifs with hij
    · exact hΔdiag n i
    · exact hΔoff n i j hij h
  have hS : ∀ i j, (S.P n).Cov (S.X n i) (S.X n j) ≠ 0 →
      Solves (S.P n) (S.X n) i j (aC (S.P n) (S.X n) i j) (bC (S.P n) (S.X n) i j)
        (cC (S.P n) (S.X n) i j) := by
    intro i j h
    have := hdet i j h
    refine solves_C _ _ i j (fun hij => ?_) (fun hij => ?_)
    · rw [ite_eq_left hij] at this; exact (lt_of_lt_of_le (hΔ n) this).ne'
    · rw [ite_eq_right hij] at this; exact (lt_of_lt_of_le (hΔ n) this).ne'
  have habc : ∀ i j, (S.P n).Cov (S.X n i) (S.X n j) ≠ 0 →
      |aC (S.P n) (S.X n) i j| + |bC (S.P n) (S.X n) i j| + |cC (S.P n) (S.X n) i j|
        ≤ 1 / (2 * Δ n) := by
    intro i j h
    have hd := hdet i j h
    have hdpos := lt_of_lt_of_le (hΔ n) hd
    refine (coef_sum_le (S.P n) (S.X n) hX0 hX1 i j hdpos).trans ?_
    have := hΔ n
    gcongr
  have hmain := mse_varHatZ_le (S.p n) (S.hp0 n) (S.hp1 n) hp0' hp1' (S.G n) (S.clus n)
    (S.α n) (S.β n) M (hM n) κ (dD n) (dO n) (hκ n) (hD n) (hO n) _ _ _ hS (1 / (2 * Δ n))
    (by have := hΔ n; positivity) habc hn
  refine hmain.trans ?_
  -- Algebra: `8 L² m³ / n ≤ 16 κ³ M⁴ (d_div³ d_out⁷/(q⁴n) + d_div³ d_out³/(4Δ²n))`.
  have hnn : (0 : ℝ) < Fintype.card (O n) := by exact_mod_cast hn
  have hΔn := hΔ n
  have hfrac : (dO n : ℝ) / (S.p n * (1 - S.p n)) ≤ dO n / q :=
    div_le_div_of_nonneg_left (by positivity) hq (hpq n)
  have hL : M ^ 2 * (((dO n : ℝ) / (S.p n * (1 - S.p n))) ^ 2 + 1 / (2 * Δ n)) ≤
      M ^ 2 * (((dO n : ℝ) / q) ^ 2 + 1 / (2 * Δ n)) := by
    gcongr
  have hL2 : (M ^ 2 * (((dO n : ℝ) / (S.p n * (1 - S.p n))) ^ 2 + 1 / (2 * Δ n))) ^ 2 ≤
      2 * M ^ 4 * ((dO n : ℝ) ^ 4 / q ^ 4 + 1 / (4 * Δ n ^ 2)) := by
    refine (pow_le_pow_left₀ (by positivity) hL 2).trans ?_
    have := sq_nonneg (((dO n : ℝ) / q) ^ 2 - 1 / (2 * Δ n))
    have e : (M ^ 2 * (((dO n : ℝ) / q) ^ 2 + 1 / (2 * Δ n))) ^ 2 =
        M ^ 4 * ((((dO n : ℝ) / q) ^ 2) ^ 2 + 2 * (((dO n : ℝ) / q) ^ 2 * (1 / (2 * Δ n)))
          + (1 / (2 * Δ n)) ^ 2) := by ring
    have e2 : 2 * M ^ 4 * ((dO n : ℝ) ^ 4 / q ^ 4 + 1 / (4 * Δ n ^ 2)) =
        2 * M ^ 4 * ((((dO n : ℝ) / q) ^ 2) ^ 2 + (1 / (2 * Δ n)) ^ 2) := by
      field_simp; ring
    rw [e, e2]
    have hM4 : 0 ≤ M ^ 4 := by positivity
    nlinarith [mul_nonneg hM4 this]
  rw [show ((κ * dD n * dO n : ℕ) : ℝ) = (κ : ℝ) * dD n * dO n by push_cast; ring]
  calc 8 * (M ^ 2 * (((dO n : ℝ) / (S.p n * (1 - S.p n))) ^ 2 + 1 / (2 * Δ n))) ^ 2 *
        ((κ : ℝ) * dD n * dO n) ^ 3 / Fintype.card (O n)
      ≤ 8 * (2 * M ^ 4 * ((dO n : ℝ) ^ 4 / q ^ 4 + 1 / (4 * Δ n ^ 2))) *
        ((κ : ℝ) * dD n * dO n) ^ 3 / Fintype.card (O n) := by gcongr
    _ = _ := by field_simp; ring

/-- **Thm 5.3 (consistency of the variance estimator), corrected.** Under the hypotheses of
`varHat_mse_le`, if [there is eventually at least one outcome unit](hyp:hn),
[`d_div³ d_out⁷ / n → 0`](hyp:h1) and [`d_div³ d_out³ / (Δ² n) → 0`](hyp:h2), then [the mean
squared error of the normalized estimator `n V̂` for `n Var τ̂` tends to zero, and
`n V̂ − n Var τ̂ → 0` in probability](goal). The paper's condition `Δ = ω(n^{-1/2})` suffices only
when the degrees are bounded. -/
theorem varHat_consistent (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (Δ : ℕ → ℝ) (hΔ : ∀ n, 0 < Δ n) (hΔdiag : ∀ n i, Δ n ≤ detDiag (S.P n) (S.X n) i)
    (hΔoff : ∀ n i j, i ≠ j → (S.P n).Cov (S.X n i) (S.X n j) ≠ 0 →
      Δ n ≤ detSigma (S.P n) (S.X n) i j)
    (hn : ∀ᶠ n in atTop, 0 < Fintype.card (O n))
    (h1 : Tendsto (fun n => (dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 7 / Fintype.card (O n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 3 / (Δ n ^ 2 * Fintype.card (O n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (S.P n).E (fun z => ((Fintype.card (O n) : ℝ) * S.vhat n z
        - (Fintype.card (O n) : ℝ) * S.V n) ^ 2)) atTop (𝓝 0) ∧
    FiniteDesign.TendstoInProb (fun n => S.P n)
      (fun n z => (Fintype.card (O n) : ℝ) * S.vhat n z)
      (fun n => (Fintype.card (O n) : ℝ) * S.V n) := by
  classical
  set mse : ℕ → ℝ := fun n => (S.P n).E (fun z => ((Fintype.card (O n) : ℝ) * S.vhat n z
    - (Fintype.card (O n) : ℝ) * S.V n) ^ 2) with hmse
  have hub := varHat_mse_le S q hq hpq M hM κ hκ dD dO hD hO Δ hΔ hΔdiag hΔoff
  have hlim : Tendsto mse atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (S.P n).E_nonneg fun z => sq_nonneg _)
      (hn.mono hub) ?_
    have : Tendsto (fun n => 16 * (κ : ℝ) ^ 3 * M ^ 4 *
        ((1 / q ^ 4) * ((dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 7 / Fintype.card (O n))
          + (1 / 4) * ((dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 3 / (Δ n ^ 2 * Fintype.card (O n)))))
        atTop (𝓝 (16 * (κ : ℝ) ^ 3 * M ^ 4 * ((1 / q ^ 4) * 0 + (1 / 4) * 0))) :=
      ((h1.const_mul _).add (h2.const_mul _)).const_mul _
    rw [show (16 * (κ : ℝ) ^ 3 * M ^ 4 * ((1 / q ^ 4) * 0 + (1 / 4) * 0)) = 0 by ring] at this
    exact this.congr fun n => by ring
  refine ⟨hlim, ?_⟩
  -- Chebyshev: the MSE is the variance of `n V̂` (it is unbiased for `n Var τ̂`).
  intro ε hε
  refine squeeze_zero (fun n => (S.P n).Pr_nonneg _) (fun n => ?_)
    ((hlim.div_const (ε ^ 2)).trans (by simp))
  exact Pr_dev_le (S.P n) _ _ hε

end Asymptotic

end Bipartite

end Papers.arxiv_2103_06392
