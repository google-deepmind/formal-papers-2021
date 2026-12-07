module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Mundici, "De Finetti for
   mathematics undergraduates", arXiv:2107.00250, https://arxiv.org/abs/2107.00250. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2107_00250.Defs
public import Papers.arxiv_2107_00250.HypergeometricExtreme
public import Papers.arxiv_2107_00250.ProductStates

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# De Finetti's Exchangeability Theorem and Integral Representation

Formalizes Section 3.2, Part 2 (`Claim 1` and `Theorem 3.3`, ``,
`L4134–4497`) and Section 3.3 (``, `L4505–4587`) of Daniele Mundici's
*"De Finetti for mathematics undergraduates"* (`arXiv:2107.00250v2`) under standard Lean axioms:
- Uniform hypergeometric–binomial bound (`hypergeomRatio`, `abs_hypergeomRatio_sub_le`) and
  `exchangeability_claim_one` (`L4134–4446`).
- Boolean exchangeability theorem (`isClosed_exchangeableStateSpace`,
  `exists_convexComb_productState_approx`, `exchangeability_theorem`, `L3959–3971`, `L4450–4497`).
- Integral formulation and uniqueness (`discreteGridMeasure`, `deFinetti_integral_representation`,
  `existsUnique_deFinetti_measure`, `L4505–4587`), plus non-vacuity (`symmetricMixtureState`).

## Main declarations

- `Papers.arxiv_2107_00250.hypergeomRatio`, `abs_hypergeomRatio_sub_le`,
  `exchangeability_claim_one`: uniform hypergeometric–binomial approximation on miniterms.
- `Papers.arxiv_2107_00250.exists_convexComb_productState_approx`, `exchangeability_theorem`,
  `closure_convexHull_productStateRange_eq`: De Finetti's Exchangeability Theorem on `F_ω`.
- `Papers.arxiv_2107_00250.discreteGridMeasure`, `exists_discrete_measures_tendsto_omegaMiniterm`,
  `deFinetti_integral_representation`, `existsUnique_deFinetti_measure`: discrete grid measures and
  unique Borel mixing measure on `unitInterval`.

## Source correspondence

- `main.tex` (`arXiv:2107.00250v2`):
  - `main.tex` L4134–4446 (`Claim 1`): `abs_hypergeomRatio_sub_le`, `exchangeability_claim_one`.
  - `` (`main.tex` L3959–3971, L4450–4497):
    `exists_convexComb_productState_approx`, `exchangeability_theorem`.
  - `` (`main.tex` L4505–4587):
    `exists_discrete_measures_tendsto_omegaMiniterm`, `deFinetti_integral_representation`,
    `existsUnique_deFinetti_measure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00250

open MeasureTheory Filter Set
open scoped BigOperators Topology BoundedContinuousFunction ENNReal

/-! ## Uniform Hypergeometric–Binomial Bound and Claim 1 (`L4134–4446`) -/

section HypergeomBinomialBound

/-- Ratio `Nat.choose (N - n) (K - k) / Nat.choose N K` when `k ≤ K ≤ N - n + k`, else `0`. -/
noncomputable def hypergeomRatio (N n K k : ℕ) : ℝ :=
  if k ≤ K ∧ K ≤ N - n + k then (Nat.choose (N - n) (K - k) : ℝ) / (Nat.choose N K : ℝ) else 0
/-- Unapplied definitional unfolding of `hypergeomRatio`. -/
lemma hypergeomRatio_def : hypergeomRatio = fun N n K k : ℕ ↦
    if k ≤ K ∧ K ≤ N - n + k then (Nat.choose (N - n) (K - k) : ℝ) / (Nat.choose N K : ℝ)
    else 0 := by rfl
/-- Pointwise evaluation formula for `hypergeomRatio`. -/
@[simp, grind =] lemma hypergeomRatio_apply (N n K k : ℕ) : hypergeomRatio N n K k =
    if k ≤ K ∧ K ≤ N - n + k then (Nat.choose (N - n) (K - k) : ℝ) / (Nat.choose N K : ℝ)
    else 0 := by rfl
private lemma abs_mul_sub_mul_le_of_mem_Icc {A B A' B' : ℝ}
    (hA : A ∈ Set.Icc (0 : ℝ) 1) (hB' : B' ∈ Set.Icc (0 : ℝ) 1) :
    |A * B - A' * B'| ≤ |A - A'| + |B - B'| := by
  calc |A * B - A' * B'|
      ≤ |(A - A') * B'| + |A * (B - B')| := by
        rw [show A * B - A' * B' = (A - A') * B' + A * (B - B') by ring]; exact abs_add_le _ _
    _ = |A - A'| * B' + A * |B - B'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hB'.1, abs_of_nonneg hA.1]
    _ ≤ |A - A'| * 1 + 1 * |B - B'| := by gcongr; exacts [hB'.2, hA.2]
    _ = |A - A'| + |B - B'| := by ring
private lemma abs_prod_sub_pow_le {m : ℕ} (u : Fin m → ℝ) {c δ : ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ i, |u i - c| ≤ δ) : |∏ i, u i - c ^ m| ≤ m * δ := by
  rw [show c ^ m = ∏ _ : Fin m, c by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  exact (TauCeti.abs_prod_sub_prod_le_sum_abs_sub Finset.univ
    (fun i _ ↦ by rw [abs_of_nonneg (hu i).1]; exact (hu i).2)
    (fun _ _ ↦ by rw [abs_of_nonneg hc.1]; exact hc.2)).trans
    ((Finset.sum_le_sum fun i _ ↦ hd i).trans_eq (by simp))
private lemma prod_sub_mul_factorial (A m : ℕ) (hm : m ≤ A) :
    (∏ i : Fin m, ((A : ℝ) - i.1)) * ((A - m).factorial : ℝ) = (A.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : ((A - m).factorial : ℝ) = ((A : ℝ) - m) * ((A - (m + 1)).factorial : ℝ) := by
      conv_lhs => rw [show A - m = (A - (m + 1)) + 1 by omega, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub hm]; push_cast; ring
    rw [Fin.prod_univ_castSucc, Fin.val_last, mul_assoc, ← hfac]; exact ih (Nat.le_of_succ_le hm)
private lemma choose_ratio_eq_prod {N n K k : ℕ} (hN : n < N) (hk : k ≤ n)
    (hkK : k ≤ K) (hKN : K ≤ N - n + k) :
    ((Nat.choose (N - n) (K - k) : ℝ) / (Nat.choose N K : ℝ)) =
      (∏ i : Fin k, (((K : ℝ) - i.1) / ((N : ℝ) - i.1))) *
        (∏ j : Fin (n - k), (((N : ℝ) - K - j.1) / ((N : ℝ) - k - j.1))) := by
  have hK_le_N : K ≤ N := by omega
  have hPK := prod_sub_mul_factorial K k hkK
  have hPNK := prod_sub_mul_factorial (N - K) (n - k) (by omega)
  rw [show (N - K) - (n - k) = (N - n) - (K - k) by omega, Nat.cast_sub hK_le_N] at hPNK
  have hPN := prod_sub_mul_factorial N k (hk.trans hN.le)
  have hPNk := prod_sub_mul_factorial (N - k) (n - k) (Nat.sub_le_sub_right hN.le k)
  rw [show (N - k) - (n - k) = N - n by omega, Nat.cast_sub (hk.trans hN.le)] at hPNk
  rw [← hPNk] at hPN
  have hC1 : (Nat.choose (N - n) (K - k) : ℝ) * ((K - k).factorial : ℝ) *
      (((N - n) - (K - k)).factorial : ℝ) = ((N - n).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : K - k ≤ N - n)
  have hC2 : (Nat.choose N K : ℝ) * (K.factorial : ℝ) * ((N - K).factorial : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hK_le_N
  rw [← hPK, ← hPNK] at hC2
  have hden1 : ∏ i : Fin k, ((N : ℝ) - i.1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero.mpr <| by exact_mod_cast (show i.1 < N by omega).ne'
  have hden2 : ∏ j : Fin (n - k), ((N : ℝ) - k - j.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have : (k : ℝ) + j.1 < N := by exact_mod_cast (show k + j.1 < N by omega)
      linarith
  have hfac_ne : ((K - k).factorial : ℝ) * (((N - n) - (K - k)).factorial : ℝ) *
      ((N - n).factorial : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm,
    div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hK_le_N).ne') (mul_ne_zero hden1 hden2)]
  refine mul_right_cancel₀ hfac_ne ?_
  exact (by (conv_rhs => rw [← hC1, ← hPN]); ring : _ = ((N - n).factorial : ℝ) * N.factorial).trans
    (by rw [← hC2]; ring)
private lemma abs_choose_ratio_sub_le {N n K k : ℕ} (hN : n < N) (hk : k ≤ n)
    (hkK : k ≤ K) (hKN : K ≤ N - n + k) :
    |(Nat.choose (N - n) (K - k) : ℝ) / (Nat.choose N K : ℝ) -
      ((K : ℝ) / N) ^ k * (1 - (K : ℝ) / N) ^ (n - k)| ≤ (n : ℝ) ^ 2 / (N - n) := by
  have hK_le_N : K ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNn_pos : (0 : ℝ) < (N : ℝ) - n := sub_pos.mpr (by exact_mod_cast hN)
  have hKN' : (K : ℝ) ≤ N := by exact_mod_cast hK_le_N
  let a : Fin k → ℝ := fun i ↦ ((K : ℝ) - i.1) / ((N : ℝ) - i.1)
  let b : Fin (n - k) → ℝ := fun j ↦ ((N : ℝ) - K - j.1) / ((N : ℝ) - k - j.1)
  have ha_Icc : ∀ i : Fin k, a i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hiK : (i.1 : ℝ) ≤ K := by exact_mod_cast (show i.1 ≤ K by omega)
    have hiN : (i.1 : ℝ) < N := by exact_mod_cast (show i.1 < N by omega)
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hb_Icc : ∀ j : Fin (n - k), b j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    have hjNK : (K : ℝ) + j.1 ≤ N := by exact_mod_cast (show K + j.1 ≤ N by omega)
    have hjkN : (k : ℝ) + j.1 < N := by exact_mod_cast (show k + j.1 < N by omega)
    have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hp_Icc : (K : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg K) hN_pos.le, (div_le_one hN_pos).mpr hKN'⟩
  have hq_Icc : 1 - (K : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hp_Icc.2], by linarith [hp_Icc.1]⟩
  have ha_diff : ∀ i : Fin k, |a i - (K : ℝ) / N| ≤ (n : ℝ) / (N - n) := fun i ↦ by
    have hi_lt_N : (i.1 : ℝ) < N := by exact_mod_cast (show i.1 < N by omega)
    have hi_le_n : (i.1 : ℝ) ≤ n := by exact_mod_cast (show i.1 ≤ n by omega)
    have hden_pos : 0 < ((N : ℝ) - i.1) * N := mul_pos (by linarith) hN_pos
    have hrew : a i - (K : ℝ) / N = -(((i.1 : ℝ) * ((N : ℝ) - K)) / (((N : ℝ) - i.1) * N)) := by
      dsimp [a]; field_simp [(sub_pos.mpr hi_lt_N).ne', hN_pos.ne']; ring
    have hnum : (i.1 : ℝ) * ((N : ℝ) - K) ≤ (n : ℝ) * N :=
      mul_le_mul hi_le_n (by linarith) (by linarith) (Nat.cast_nonneg n)
    rw [hrew, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      hden_pos.le), div_le_div_iff₀ hden_pos hNn_pos]
    exact (mul_le_mul hnum (show (N : ℝ) - n ≤ (N : ℝ) - i.1 by linarith)
      hNn_pos.le (by positivity)).trans_eq (by ring)
  have hb_diff : ∀ j : Fin (n - k), |b j - (1 - (K : ℝ) / N)| ≤ (n : ℝ) / (N - n) := fun j ↦ by
    have hjk_le_n : (k : ℝ) + j.1 ≤ n := by exact_mod_cast (show k + j.1 ≤ n by omega)
    have hj_le_n : (j.1 : ℝ) ≤ n := by exact_mod_cast (show j.1 ≤ n by omega)
    have hk_le_n : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hsub_pos : 0 < (N : ℝ) - k - j.1 := by linarith
    have hden_pos : 0 < ((N : ℝ) - k - j.1) * N := mul_pos hsub_pos hN_pos
    have hrew : b j - (1 - (K : ℝ) / N) =
        (((N : ℝ) - K) * k - (K : ℝ) * j.1) / (((N : ℝ) - k - j.1) * N) := by
      dsimp [b]; field_simp [hsub_pos.ne', hN_pos.ne']; ring
    have hu0 : 0 ≤ ((N : ℝ) - K) * k := mul_nonneg (by linarith) (Nat.cast_nonneg k)
    have hv0 : 0 ≤ (K : ℝ) * j.1 := mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg _)
    have hu := mul_le_mul (by linarith : (N : ℝ) - K ≤ N) hk_le_n (Nat.cast_nonneg k) hN_pos.le
    have hv := mul_le_mul hKN' hj_le_n (Nat.cast_nonneg _) hN_pos.le
    have habs_num : |((N : ℝ) - K) * k - (K : ℝ) * j.1| ≤ (N : ℝ) * n :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [hrew, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hNn_pos]
    exact (mul_le_mul habs_num (show (N : ℝ) - n ≤ (N : ℝ) - k - j.1 by linarith)
      hNn_pos.le (by positivity)).trans_eq (by ring)
  rw [choose_ratio_eq_prod hN hk hkK hKN]
  have hA_Icc : (∏ i : Fin k, a i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun i _ ↦ (ha_Icc i).1,
      Finset.prod_le_one₀ (fun i _ ↦ (ha_Icc i).1) (fun i _ ↦ (ha_Icc i).2)⟩
  have hB'_Icc : (1 - (K : ℝ) / N) ^ (n - k) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hq_Icc.1 _, pow_le_one₀ hq_Icc.1 hq_Icc.2⟩
  refine (abs_mul_sub_mul_le_of_mem_Icc hA_Icc hB'_Icc).trans ((add_le_add
    (abs_prod_sub_pow_le a ha_Icc hp_Icc ha_diff)
    (abs_prod_sub_pow_le b hb_Icc hq_Icc hb_diff)).trans_eq ?_)
  rw [Nat.cast_sub hk]; ring
/-- Uniform bound comparing `hypergeomRatio N n K k` against the Bernoulli miniterm weight. -/
theorem abs_hypergeomRatio_sub_le {N n K k : ℕ} (hn : 0 < n) (hN : n < N)
    (hk : k ≤ n) (hK : K ≤ N) :
    |hypergeomRatio N n K k - ((K : ℝ) / N) ^ k * (1 - (K : ℝ) / N) ^ (n - k)| ≤
      (n : ℝ) ^ 2 / (N - n) := by
  rw [hypergeomRatio_apply]; split_ifs with hrange
  · exact abs_choose_ratio_sub_le hN hk hrange.1 hrange.2
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have hNn_pos : (0 : ℝ) < (N : ℝ) - n := sub_pos.mpr (by exact_mod_cast hN)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp0 : 0 ≤ (K : ℝ) / N := div_nonneg (Nat.cast_nonneg K) hN_pos.le
    have hp1 : (K : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hK)
    have hq0 : 0 ≤ 1 - (K : ℝ) / N := sub_nonneg.mpr hp1
    have hq1 : 1 - (K : ℝ) / N ≤ 1 := by linarith
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _))]
    have hn_le_sq : (n : ℝ) / N ≤ (n : ℝ) ^ 2 / (N - n) := by
      rw [div_le_div_iff₀ hN_pos hNn_pos]
      exact (show (n : ℝ) * ((N : ℝ) - n) ≤ (n : ℝ) * N by nlinarith).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) hN_pos.le)
    rcases lt_or_ge K k with hKk | hkK
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      have hpow : ((K : ℝ) / N) ^ (1 + m) ≤ (K : ℝ) / N := by
        rw [pow_add, pow_one]; exact mul_le_of_le_one_right hp0 (pow_le_one₀ hp0 hp1)
      refine (mul_le_mul hpow (pow_le_one₀ hq0 hq1) (pow_nonneg hq0 _) hp0).trans ?_
      rw [mul_one]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K ≤ n)) hN_pos.le).trans
        hn_le_sq
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n - k by omega)
      have hpow : (1 - (K : ℝ) / N) ^ (n - k) ≤ 1 - (K : ℝ) / N := by
        rw [hm, pow_add, pow_one]; exact mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq1)
      have hNK_le : (N : ℝ) - K ≤ n := by
        rw [← Nat.cast_sub hK]; exact_mod_cast (show N - K ≤ n by omega)
      refine (mul_le_mul (pow_le_one₀ hp0 hp1) hpow (pow_nonneg hq0 _) zero_le_one).trans ?_
      rw [one_mul, show 1 - (K : ℝ) / N = ((N : ℝ) - K) / N by field_simp [hN_pos.ne']]
      exact (div_le_div_of_nonneg_right hNK_le hN_pos.le).trans hn_le_sq
/-- For `K : Fin (N + 1)`, the ratio `(K : ℝ) / N` lies in `unitInterval`. -/
lemma gridPt_mem (N : ℕ) (K : Fin (N + 1)) : (K.1 : ℝ) / N ∈ unitInterval := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN'.le,
      (div_le_one hN').mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp K.2))⟩
/-- Equispaced grid point `(K : ℝ) / N` in `unitInterval` for `K : Fin (N + 1)`. -/
noncomputable def gridPt (N : ℕ) (K : Fin (N + 1)) : unitInterval := ⟨(K.1 : ℝ) / N, gridPt_mem N K⟩
/-- Unapplied definitional unfolding of `gridPt`. -/
lemma gridPt_def (N : ℕ) : gridPt N = fun K : Fin (N + 1) ↦ ⟨(K.1 : ℝ) / N, gridPt_mem N K⟩ := by
  rfl
/-- Real coercion of `gridPt N K`. -/
@[simp, grind =] lemma coe_gridPt (N : ℕ) (K : Fin (N + 1)) :
    ((gridPt N K : unitInterval) : ℝ) = (K.1 : ℝ) / N := by rfl
/-- Nonnegative weights summing to `1` whose grid product-state mixture approximates an
exchangeable state `σ` on all `n`-variable miniterms (`0 < n < N`) within
`(n : ℝ) ^ 2 / (N - n)`. -/
theorem exists_weights_abs_omegaMiniterm_sub_le {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) (N : ℕ) :
    ∃ w : Fin (N + 1) → ℝ, (∀ K, 0 ≤ w K) ∧ ∑ K : Fin (N + 1), w K = 1 ∧
      ∀ {n : ℕ}, 0 < n → n < N → ∀ τ : Fin n → Bool,
        |σ (omegaMiniterm τ) -
          ∑ K : Fin (N + 1), w K * productState (gridPt N K) (omegaMiniterm τ)| ≤
            (n : ℝ) ^ 2 / (N - n) := by
  obtain ⟨w, hw0, hw1, hwx⟩ := exists_weights_eq_sum_hypergeomState
    (σ.comp (embedFin N)) (hσ.comp_embedFin N)
  have hwx' : ∀ x : FreeBooleanAlgebra (Fin N), σ (embedFin N x) =
      ∑ K : Fin (N + 1), w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x := fun x ↦ by
    simpa [State.comp_apply] using hwx x
  refine ⟨w, hw0, hw1, fun {n} hn hN τ ↦ ?_⟩
  have hpos_le : posCount τ ≤ n := by have := posCount_add_negCount τ; omega
  have hneg_eq : negCount τ = n - posCount τ := by have := posCount_add_negCount τ; omega
  have hsigma : σ (omegaMiniterm τ) =
      ∑ K : Fin (N + 1), w K * hypergeomRatio N n K.1 (posCount τ) := by
    rw [omegaMiniterm_eq_sum_fin_hypergeom hN.le hwx' τ]
    refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [hypergeomRatio_apply]; split_ifs <;> ring
  rw [hsigma, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ K : Fin (N + 1), |w K * hypergeomRatio N n K.1 (posCount τ) -
          w K * productState (gridPt N K) (omegaMiniterm τ)|
      = ∑ K : Fin (N + 1), w K * |hypergeomRatio N n K.1 (posCount τ) -
          ((K.1 : ℝ) / N) ^ posCount τ * (1 - (K.1 : ℝ) / N) ^ (n - posCount τ)| :=
        Finset.sum_congr rfl fun K _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 K), productState_omegaMiniterm,
            coe_gridPt, hneg_eq]
    _ ≤ ∑ K : Fin (N + 1), w K * ((n : ℝ) ^ 2 / (N - n)) :=
        Finset.sum_le_sum fun K _ ↦ mul_le_mul_of_nonneg_left
          (abs_hypergeomRatio_sub_le hn hN hpos_le (Nat.lt_succ_iff.mp K.2)) (hw0 K)
    _ = (n : ℝ) ^ 2 / (N - n) := by rw [← Finset.sum_mul, hw1, one_mul]
/-- Uniform convex-combination approximation of an exchangeable state `σ` on all `n`-generator
miniterms (`0 < n`) by grid product states `productState (gridPt N K)` for some `N > n`. -/
theorem exchangeability_claim_one {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, n < N ∧ ∃ w : Fin (N + 1) → ℝ,
      (∀ K, 0 ≤ w K) ∧ ∑ K : Fin (N + 1), w K = 1 ∧ ∀ τ : Fin n → Bool,
        (∑ K : Fin (N + 1), w K * productState (gridPt N K) (omegaMiniterm τ) =
          ∑ K : Fin (N + 1),
            w K * ((K.1 : ℝ) / N) ^ posCount τ * (1 - (K.1 : ℝ) / N) ^ negCount τ) ∧
        |σ (omegaMiniterm τ) -
          ∑ K : Fin (N + 1), w K * productState (gridPt N K) (omegaMiniterm τ)| < ε ∧
        |σ (omegaMiniterm τ) - ∑ K : Fin (N + 1),
          w K * ((K.1 : ℝ) / N) ^ posCount τ * (1 - (K.1 : ℝ) / N) ^ negCount τ| < ε := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((n : ℝ) ^ 2 / ε)
  let N : ℕ := n + max d 1
  have hN : n < N := by omega
  have hNn_pos : (0 : ℝ) < (N : ℝ) - n := sub_pos.mpr (by exact_mod_cast hN)
  have hd_lt : (n : ℝ) ^ 2 / ε < (N : ℝ) - n :=
    hd.trans_le ((show (d : ℝ) ≤ (max d 1 : ℕ) by exact_mod_cast le_max_left d 1).trans_eq
      (by dsimp [N]; push_cast; ring))
  have hbound_lt : (n : ℝ) ^ 2 / ((N : ℝ) - n) < ε :=
    (div_lt_iff₀ hNn_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hd_lt])
  obtain ⟨w, hw0, hw1, happrox⟩ := exists_weights_abs_omegaMiniterm_sub_le hσ N
  refine ⟨N, hN, w, hw0, hw1, fun τ ↦ ?_⟩
  have hsum_eq : ∑ K : Fin (N + 1), w K * productState (gridPt N K) (omegaMiniterm τ) =
      ∑ K : Fin (N + 1), w K * ((K.1 : ℝ) / N) ^ posCount τ * (1 - (K.1 : ℝ) / N) ^ negCount τ :=
    Finset.sum_congr rfl fun K _ ↦ by rw [productState_omegaMiniterm, coe_gridPt]; ring
  have hlt := (happrox hn hN τ).trans_lt hbound_lt
  exact ⟨hsum_eq, hlt, hsum_eq ▸ hlt⟩

end HypergeomBinomialBound

/-! ## De Finetti's Exchangeability Theorem in Boolean Form
(`Theorem 3.3`, ``, `L3959–3971`, `L4450–4497`) -/

section ExchangeabilityTheorem

/-- `exchangeableStateSpace` is closed in the product topology on `FreeBooleanAlgebra ℕ → ℝ`. -/
theorem isClosed_exchangeableStateSpace : IsClosed exchangeableStateSpace := by
  have heq : exchangeableStateSpace = stateSpace (FreeBooleanAlgebra ℕ) ∩
      ⋂ (m₁ : ℕ) (m₂ : ℕ) (τ₁ : Fin m₁ → Bool) (τ₂ : Fin m₂ → Bool)
        (_ : posCount τ₁ = posCount τ₂) (_ : negCount τ₁ = negCount τ₂),
        {f : FreeBooleanAlgebra ℕ → ℝ | f (omegaMiniterm τ₁) = f (omegaMiniterm τ₂)} := by
    ext f; simp only [mem_exchangeableStateSpace_iff_stateSpace, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact (isClosed_stateSpace (FreeBooleanAlgebra ℕ)).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun τ₁ ↦
      isClosed_iInter fun τ₂ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply (omegaMiniterm τ₁)) (continuous_apply (omegaMiniterm τ₂)))
/-- `exchangeableStateSpace` is compact in the product topology on `FreeBooleanAlgebra ℕ → ℝ`. -/
theorem isCompact_exchangeableStateSpace : IsCompact exchangeableStateSpace :=
  (isCompact_stateSpace (FreeBooleanAlgebra ℕ)).of_isClosed_subset
    isClosed_exchangeableStateSpace fun _ hf ↦ (mem_exchangeableStateSpace_iff_stateSpace.mp hf).1
private lemma state_embedFin_eq_sum_omegaMiniterm (ν : State (FreeBooleanAlgebra ℕ))
    {m : ℕ} (b : FreeBooleanAlgebra (Fin m)) : ν (embedFin m b) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ b = true),
        ν (omegaMiniterm τ) := by
  let T := Finset.univ.filter fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ b = true
  have hsup : T.SupIndep (⇑(embedFin m) ∘ mintermFin) := fun U _ τ _ hτ ↦ by
    simp only [Function.comp_def, embedFin_mintermFin]
    exact Finset.disjoint_sup_right.mpr fun τ' hτ'U ↦
      disjoint_omegaMiniterm_of_ne fun heq ↦ hτ (heq ▸ hτ'U)
  conv_lhs => rw [← sup_filter_mintermFin_eq b, map_finset_sup]
  rw [ν.map_finset_sup T hsup]; exact Finset.sum_congr rfl fun τ _ ↦ by simp [embedFin_mintermFin]
/-- Finite-set convex-combination approximation of an exchangeable state within `ε > 0`. -/
theorem exists_convexComb_productState_approx {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) (S : Finset (FreeBooleanAlgebra ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ convexHull ℝ productStateRange, ∀ a ∈ S, |σ a - g a| < ε := by
  obtain ⟨n₀, hn₀⟩ := exists_finset_subset_range_embedFin S
  let n : ℕ := max n₀ 1
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right n₀ 1)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
  let ε' : ℝ := ε / ((2 : ℝ) ^ n + 1)
  have hε'_pos : 0 < ε' := div_pos hε hden_pos
  obtain ⟨N, _, w, hw0, hw1, hclaim⟩ := exchangeability_claim_one hσ hn_pos hε'_pos
  let g : FreeBooleanAlgebra ℕ → ℝ :=
    ∑ K : Fin (N + 1), w K • (productState (gridPt N K) : FreeBooleanAlgebra ℕ → ℝ)
  have hg_mem : g ∈ convexHull ℝ productStateRange :=
    (convex_convexHull ℝ productStateRange).sum_mem (fun K _ ↦ hw0 K) hw1 fun K _ ↦
      subset_convexHull ℝ productStateRange (mem_productStateRange_iff.mpr ⟨gridPt N K, rfl⟩)
  obtain ⟨ψ, _, hψ_coe⟩ := mem_exchangeableStateSpace_iff.mp
    (convexHull_productStateRange_subset_exchangeableStateSpace hg_mem)
  refine ⟨g, hg_mem, fun a ha ↦ ?_⟩
  obtain ⟨b₀, rfl⟩ := hn₀ (Finset.mem_coe.mpr ha)
  let b : FreeBooleanAlgebra (Fin n) := embedLe (le_max_left n₀ 1) b₀
  rw [← embedFin_embedLe (le_max_left n₀ 1) b₀, ← hψ_coe,
    state_embedFin_eq_sum_omegaMiniterm σ b, state_embedFin_eq_sum_omegaMiniterm ψ b,
    ← Finset.sum_sub_distrib]
  let T := Finset.univ.filter fun τ : Fin n → Bool ↦ FreeBooleanAlgebra.eval τ b = true
  have hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Finset.card_le_univ T).trans_eq (by simp)
  calc |∑ τ ∈ T, (σ (omegaMiniterm τ) - ψ (omegaMiniterm τ))|
      ≤ ∑ τ ∈ T, |σ (omegaMiniterm τ) - ψ (omegaMiniterm τ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T, ε' := Finset.sum_le_sum fun τ _ ↦ by
        have hψ_val : ψ (omegaMiniterm τ) =
            ∑ K : Fin (N + 1), w K * productState (gridPt N K) (omegaMiniterm τ) := by
          rw [congrFun hψ_coe (omegaMiniterm τ)]; simp [g, Finset.sum_apply, smul_eq_mul]
        rw [hψ_val]; exact (hclaim τ).2.1.le
    _ = (T.card : ℝ) * ε' := by simp
    _ ≤ (2 : ℝ) ^ n * (ε / ((2 : ℝ) ^ n + 1)) := mul_le_mul_of_nonneg_right hcard hε'_pos.le
    _ < ((2 : ℝ) ^ n + 1) * (ε / ((2 : ℝ) ^ n + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) hε'_pos
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'
/-- De Finetti's exchangeability theorem for free Boolean algebras: `σ` is exchangeable iff it
lies in the product-topology closure of `convexHull ℝ productStateRange`. -/
theorem exchangeability_theorem (σ : State (FreeBooleanAlgebra ℕ)) :
    IsExchangeable σ ↔
      (σ : FreeBooleanAlgebra ℕ → ℝ) ∈ closure (convexHull ℝ productStateRange) := by
  refine ⟨fun hσ ↦ ?_, fun hcl ↦ ?_⟩
  · rw [mem_closure_iff_nhds]; intro V hV; rw [nhds_pi] at hV
    obtain ⟨I, hI_fin, t, ht_nhds, hpi_sub⟩ := Filter.mem_pi.mp hV
    choose δ hδ_pos hball_sub using fun a : FreeBooleanAlgebra ℕ ↦
      Metric.mem_nhds_iff.mp (ht_nhds a)
    let S : Finset (FreeBooleanAlgebra ℕ) := hI_fin.toFinset
    let ε : ℝ := if hS : S.Nonempty then S.inf' hS δ else 1
    have hε_pos : 0 < ε := by
      dsimp [ε]; split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr fun a _ ↦ hδ_pos a
      · exact zero_lt_one
    obtain ⟨g, hg_mem, hg_approx⟩ := exists_convexComb_productState_approx hσ S hε_pos
    refine ⟨g, hpi_sub fun a haI ↦ hball_sub a ?_, hg_mem⟩
    have haS : a ∈ S := hI_fin.mem_toFinset.mpr haI
    have hS : S.Nonempty := ⟨a, haS⟩
    have hε_le : ε ≤ δ a := by simp only [ε, hS, ↓reduceDIte]; exact Finset.inf'_le δ haS
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact (hg_approx a haS).trans_le hε_le
  · obtain ⟨σ', hσ', hcoe⟩ := mem_exchangeableStateSpace_iff.mp
      (closure_minimal convexHull_productStateRange_subset_exchangeableStateSpace
        isClosed_exchangeableStateSpace hcl)
    rwa [← DFunLike.coe_injective hcoe]
/-- Set-level formulation: `closure (convexHull ℝ productStateRange) = exchangeableStateSpace`. -/
theorem closure_convexHull_productStateRange_eq :
    closure (convexHull ℝ productStateRange) = exchangeableStateSpace := by
  refine Set.Subset.antisymm
    (closure_minimal convexHull_productStateRange_subset_exchangeableStateSpace
      isClosed_exchangeableStateSpace) fun f hf ↦ ?_
  obtain ⟨σ, hσ, rfl⟩ := mem_exchangeableStateSpace_iff.mp hf
  exact (exchangeability_theorem σ).mp hσ

end ExchangeabilityTheorem

/-! ## De Finetti's Original Integral Formulation
(`Section 3.3`, ``, `L4505–4587`) -/

section DeFinettiIntegral

private lemma integrable_prob {f : unitInterval → ℝ} (hf : Continuous f)
    (ν : ProbabilityMeasure unitInterval) : Integrable f (ν : Measure unitInterval) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
/-- Evaluation `p ↦ productState p a` is continuous on `unitInterval` for every `a`. -/
theorem continuous_productState_eval (a : FreeBooleanAlgebra ℕ) :
    Continuous fun p : unitInterval ↦ productState p a := by
  obtain ⟨m, b, rfl⟩ := exists_eq_embedFin a
  have heq : (fun p : unitInterval ↦ productState p (embedFin m b)) = fun p : unitInterval ↦
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ b = true),
        (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ := by
    ext p; rw [state_embedFin_eq_sum_omegaMiniterm (productState p) b]
    exact Finset.sum_congr rfl fun τ _ ↦ productState_omegaMiniterm p τ
  rw [heq]; exact continuous_finsetSum _ fun _ _ ↦
    (continuous_subtype_val.pow _).mul ((continuous_const.sub continuous_subtype_val).pow _)
/-- Discrete Borel probability measure on `unitInterval` supported on `{gridPt N K}`. -/
noncomputable def discreteGridMeasure (N : ℕ) (w : Fin (N + 1) → ℝ)
    (hw0 : ∀ K, 0 ≤ w K) (hw1 : ∑ K : Fin (N + 1), w K = 1) : ProbabilityMeasure unitInterval :=
  ⟨∑ K : Fin (N + 1), ENNReal.ofReal (w K) • Measure.dirac (gridPt N K), ⟨by
    rw [sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun K _ ↦ hw0 K, hw1, ENNReal.ofReal_one]⟩⟩
/-- Underlying Borel measure of `discreteGridMeasure`. -/
@[simp, grind =] lemma coe_discreteGridMeasure (N : ℕ) (w : Fin (N + 1) → ℝ)
    (hw0 : ∀ K, 0 ≤ w K) (hw1 : ∑ K : Fin (N + 1), w K = 1) :
    (discreteGridMeasure N w hw0 hw1 : Measure unitInterval) =
      ∑ K : Fin (N + 1), ENNReal.ofReal (w K) • Measure.dirac (gridPt N K) := by rfl
/-- `discreteGridMeasure` assigns full measure `1` to `Set.range (gridPt N)`. -/
theorem discreteGridMeasure_range_gridPt (N : ℕ) (w : Fin (N + 1) → ℝ)
    (hw0 : ∀ K, 0 ≤ w K) (hw1 : ∑ K : Fin (N + 1), w K = 1) :
    (discreteGridMeasure N w hw0 hw1 : Measure unitInterval) (Set.range (gridPt N)) = 1 := by
  rw [coe_discreteGridMeasure, sum_apply]
  have hdirac : ∀ K : Fin (N + 1), Measure.dirac (gridPt N K) (Set.range (gridPt N)) = 1 :=
    fun K ↦ Measure.dirac_apply_of_mem ⟨K, rfl⟩
  simp only [smul_apply, hdirac, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun K _ ↦ hw0 K, hw1, ENNReal.ofReal_one]
/-- Bochner integral of a function on `unitInterval` against `discreteGridMeasure`. -/
theorem integral_discreteGridMeasure (N : ℕ) (w : Fin (N + 1) → ℝ)
    (hw0 : ∀ K, 0 ≤ w K) (hw1 : ∑ K : Fin (N + 1), w K = 1) (f : unitInterval → ℝ) :
    ∫ p : unitInterval, f p ∂(discreteGridMeasure N w hw0 hw1 : Measure unitInterval) =
      ∑ K : Fin (N + 1), w K * f (gridPt N K) := by
  rw [coe_discreteGridMeasure, integral_finsetSum_measure fun K _ ↦
    (integrable_dirac (by simp : ‖f (gridPt N K)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun K _ ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 K), smul_eq_mul]
/-- Discrete probability measure sequence approximating an exchangeable state on all miniterms. -/
theorem exists_discrete_measures_tendsto_omegaMiniterm {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) :
    ∃ (N : ℕ → ℕ) (w : (i : ℕ) → Fin (N i + 1) → ℝ) (μ : ℕ → ProbabilityMeasure unitInterval),
      (∀ i, 0 < N i) ∧ StrictMono N ∧ (∀ i K, 0 ≤ w i K) ∧ (∀ i, ∑ K : Fin (N i + 1), w i K = 1) ∧
      (∀ i, (μ i : Measure unitInterval) (Set.range (gridPt (N i))) = 1) ∧
      ∀ {m : ℕ} (τ : Fin m → Bool),
        Tendsto (fun i ↦ ∑ K : Fin (N i + 1),
          w i K * ((K.1 : ℝ) / N i) ^ posCount τ * (1 - (K.1 : ℝ) / N i) ^ negCount τ)
          atTop (𝓝 (σ (omegaMiniterm τ))) ∧
        Tendsto (fun i ↦ ∑ K : Fin (N i + 1),
          w i K * productState (gridPt (N i) K) (omegaMiniterm τ))
          atTop (𝓝 (σ (omegaMiniterm τ))) ∧
        Tendsto (fun i ↦ ∫ p : unitInterval,
          (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ ∂(μ i : Measure unitInterval))
          atTop (𝓝 (σ (omegaMiniterm τ))) := by
  let N : ℕ → ℕ := fun i ↦ i + 1
  choose w hw0 hw1 happrox using fun i : ℕ ↦ exists_weights_abs_omegaMiniterm_sub_le hσ (N i)
  let μ : ℕ → ProbabilityMeasure unitInterval :=
    fun i ↦ discreteGridMeasure (N i) (w i) (hw0 i) (hw1 i)
  refine ⟨N, w, μ, fun i ↦ Nat.succ_pos i, fun _ _ h ↦ Nat.add_lt_add_right h 1, hw0, hw1,
    fun i ↦ discreteGridMeasure_range_gridPt (N i) (w i) (hw0 i) (hw1 i), fun {m} τ ↦ ?_⟩
  have hprod_tend : Tendsto (fun i ↦ ∑ K : Fin (N i + 1),
      w i K * productState (gridPt (N i) K) (omegaMiniterm τ))
      atTop (𝓝 (σ (omegaMiniterm τ))) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hconst : ∀ i, ∑ K : Fin (N i + 1), w i K *
          productState (gridPt (N i) K) (omegaMiniterm τ) = σ (omegaMiniterm τ) := fun i ↦ by
        rw [omegaMiniterm_zero, σ.map_top]; simp_rw [(productState _).map_top, mul_one]; exact hw1 i
      simp_rw [hconst]; exact tendsto_const_nhds
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨d, hd⟩ := exists_nat_gt ((m : ℝ) ^ 2 / ε)
      refine ⟨m + max d 1, fun i hi ↦ ?_⟩
      have hm_lt : m < N i := by dsimp [N]; omega
      have hNi_pos : (0 : ℝ) < (N i : ℝ) - m := sub_pos.mpr (by exact_mod_cast hm_lt)
      have hd_lt : (m : ℝ) ^ 2 / ε < (N i : ℝ) - m :=
        hd.trans_le ((show (d : ℝ) ≤ ((i + 1 - m : ℕ) : ℝ) by
          exact_mod_cast (by omega : d ≤ i + 1 - m)).trans_eq
          (by dsimp [N]; rw [Nat.cast_sub hm_lt.le]))
      rw [Real.dist_eq, abs_sub_comm]
      exact (happrox i hm hm_lt τ).trans_lt
        ((div_lt_iff₀ hNi_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hd_lt]))
  have hsum_eq : ∀ i, (∑ K : Fin (N i + 1),
      w i K * ((K.1 : ℝ) / N i) ^ posCount τ * (1 - (K.1 : ℝ) / N i) ^ negCount τ) =
      ∑ K : Fin (N i + 1), w i K * productState (gridPt (N i) K) (omegaMiniterm τ) :=
    fun i ↦ Finset.sum_congr rfl fun K _ ↦ by rw [productState_omegaMiniterm, coe_gridPt]; ring
  have hint_eq : ∀ i, (∫ p : unitInterval,
      (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ ∂(μ i : Measure unitInterval)) =
      ∑ K : Fin (N i + 1), w i K * productState (gridPt (N i) K) (omegaMiniterm τ) := fun i ↦ by
    rw [integral_discreteGridMeasure]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [productState_omegaMiniterm, coe_gridPt]
  exact ⟨by simp_rw [hsum_eq]; exact hprod_tend, hprod_tend,
    by simp_rw [hint_eq]; exact hprod_tend⟩
/-- De Finetti's integral representation of an exchangeable state on miniterms and on all
elements of `FreeBooleanAlgebra ℕ` against a Borel probability measure on `unitInterval`. -/
theorem deFinetti_integral_representation {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) :
    ∃ μ : ProbabilityMeasure unitInterval,
      (∀ {m : ℕ} (τ : Fin m → Bool), σ (omegaMiniterm τ) =
        ∫ p : unitInterval, (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ
          ∂(μ : Measure unitInterval)) ∧
      (∀ {m : ℕ} (τ : Fin m → Bool), σ (omegaMiniterm τ) =
        ∫ p : unitInterval, productState p (omegaMiniterm τ) ∂(μ : Measure unitInterval)) ∧
      ∀ a : FreeBooleanAlgebra ℕ,
        σ a = ∫ p : unitInterval, productState p a ∂(μ : Measure unitInterval) := by
  obtain ⟨_, _, μseq, _, _, _, _, _, htend⟩ := exists_discrete_measures_tendsto_omegaMiniterm hσ
  obtain ⟨μ, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact fun i ↦ Set.mem_univ (μseq i)
  have hmini : ∀ {m : ℕ} (τ : Fin m → Bool), σ (omegaMiniterm τ) =
      ∫ p : unitInterval, (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ
        ∂(μ : Measure unitInterval) := fun {m} τ ↦ by
    let f_cont : C(unitInterval, ℝ) :=
      ⟨fun p ↦ (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ,
        (continuous_subtype_val.pow _).mul ((continuous_const.sub continuous_subtype_val).pow _)⟩
    exact tendsto_nhds_unique (((htend τ).2.2).comp hφ_mono.tendsto_atTop)
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim)
        (BoundedContinuousFunction.mkOfCompact f_cont))
  have hmini_prod : ∀ {m : ℕ} (τ : Fin m → Bool), σ (omegaMiniterm τ) =
      ∫ p : unitInterval, productState p (omegaMiniterm τ) ∂(μ : Measure unitInterval) := fun τ ↦
    (hmini τ).trans <| integral_congr_ae
      (Filter.Eventually.of_forall fun p ↦ (productState_omegaMiniterm p τ).symm)
  refine ⟨μ, hmini, hmini_prod, fun a ↦ ?_⟩
  obtain ⟨m, b, rfl⟩ := exists_eq_embedFin a
  let T := Finset.univ.filter fun τ : Fin m → Bool ↦ FreeBooleanAlgebra.eval τ b = true
  rw [state_embedFin_eq_sum_omegaMiniterm σ b,
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      state_embedFin_eq_sum_omegaMiniterm (productState p) b),
    integral_finsetSum T fun τ _ ↦
      integrable_prob (continuous_productState_eval (omegaMiniterm τ)) μ]
  exact Finset.sum_congr rfl fun τ _ ↦ hmini_prod τ
/-- State on `FreeBooleanAlgebra ℕ` obtained by integrating `productState p` against `μ`. -/
noncomputable def mixtureState (μ : ProbabilityMeasure unitInterval) :
    State (FreeBooleanAlgebra ℕ) where
  toFun a := ∫ p : unitInterval, productState p a ∂(μ : Measure unitInterval)
  nonneg' a := integral_nonneg fun p ↦ (productState p).nonneg a
  le_one' a := (integral_mono (integrable_prob (continuous_productState_eval a) μ)
    (integrable_const 1) fun p ↦ (productState p).le_one a).trans_eq (by simp)
  map_top' := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (productState p).map_top)]; simp
  map_sup_of_disjoint' {x y} hxy := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      (productState p).map_sup_of_disjoint hxy),
      integral_add (integrable_prob (continuous_productState_eval x) μ)
        (integrable_prob (continuous_productState_eval y) μ)]
/-- Applying `mixtureState μ` at an event `a` evaluates `∫ p, productState p a ∂μ`. -/
@[simp, grind =] lemma mixtureState_apply (μ : ProbabilityMeasure unitInterval)
    (a : FreeBooleanAlgebra ℕ) :
    mixtureState μ a = ∫ p : unitInterval, productState p a ∂(μ : Measure unitInterval) := by rfl
/-- Every integral mixture `mixtureState μ` is an exchangeable state of `FreeBooleanAlgebra ℕ`. -/
theorem isExchangeable_mixtureState (μ : ProbabilityMeasure unitInterval) :
    IsExchangeable (mixtureState μ) :=
  isExchangeable_iff.mpr fun _ _ τ₁ τ₂ hpos hneg ↦ by
    rw [mixtureState_apply, mixtureState_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      (isExchangeable_iff.mp (isExchangeable_productState p)) τ₁ τ₂ hpos hneg)
private lemma integral_polynomial_eq_of_moments {μ₁ μ₂ : ProbabilityMeasure unitInterval}
    (hmom : ∀ k : ℕ, ∫ p : unitInterval, (p : ℝ) ^ k ∂(μ₁ : Measure unitInterval) =
      ∫ p : unitInterval, (p : ℝ) ^ k ∂(μ₂ : Measure unitInterval)) (P : Polynomial ℝ) :
    ∫ p : unitInterval, P.eval (p : ℝ) ∂(μ₁ : Measure unitInterval) =
      ∫ p : unitInterval, P.eval (p : ℝ) ∂(μ₂ : Measure unitInterval) := by
  have hexp : ∀ ν : ProbabilityMeasure unitInterval,
      ∫ p : unitInterval, P.eval (p : ℝ) ∂(ν : Measure unitInterval) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * ∫ p : unitInterval, (p : ℝ) ^ k ∂(ν : Measure unitInterval) := fun ν ↦ by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun p : unitInterval ↦
      Polynomial.eval_eq_sum_range (p := P) (p : ℝ)),
      integral_finsetSum _ (f := fun k (p : unitInterval) ↦ P.coeff k * (p : ℝ) ^ k) fun k _ ↦
        integrable_prob (continuous_const.mul (continuous_subtype_val.pow k)) ν]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (P.coeff k) _
  rw [hexp μ₁, hexp μ₂]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hmom k]
/-- Moment uniqueness: two Borel probability measures on `unitInterval` agreeing on all Bernoulli
miniterm integrals `∫ p, (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ ∂μ` are equal. -/
theorem deFinetti_measure_unique {μ₁ μ₂ : ProbabilityMeasure unitInterval}
    (h : ∀ {m : ℕ} (τ : Fin m → Bool),
      ∫ p : unitInterval, (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ
        ∂(μ₁ : Measure unitInterval) =
      ∫ p : unitInterval, (p : ℝ) ^ posCount τ * (1 - (p : ℝ)) ^ negCount τ
        ∂(μ₂ : Measure unitInterval)) : μ₁ = μ₂ := by
  have hmom : ∀ k : ℕ, ∫ p : unitInterval, (p : ℝ) ^ k ∂(μ₁ : Measure unitInterval) =
      ∫ p : unitInterval, (p : ℝ) ^ k ∂(μ₂ : Measure unitInterval) := fun k ↦ by
    have hpos : posCount (fun _ : Fin k ↦ true) = k := by rw [posCount_apply]; simp
    have hneg : negCount (fun _ : Fin k ↦ true) = 0 := by rw [negCount_apply]; simp
    simpa [hpos, hneg] using h (fun _ : Fin k ↦ true)
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap
    (ε / 2) (half_pos hε)
  have hpt : ∀ p : unitInterval, |P.eval (p : ℝ) - f p| ≤ ε / 2 := fun p ↦
    (ContinuousMap.norm_coe_le_norm
      (P.toContinuousMapOn (Set.Icc 0 1) - f.toContinuousMap) p).trans hP.le
  have happrox : ∀ ν : ProbabilityMeasure unitInterval,
      |∫ p : unitInterval, P.eval (p : ℝ) ∂(ν : Measure unitInterval) -
        ∫ p : unitInterval, f p ∂(ν : Measure unitInterval)| ≤ ε / 2 := fun ν ↦ by
    have hintP : Integrable (fun p : unitInterval ↦ P.eval (p : ℝ)) (ν : Measure unitInterval) :=
      integrable_prob (P.continuous.comp continuous_subtype_val) ν
    have hintf : Integrable (fun p : unitInterval ↦ f p) (ν : Measure unitInterval) :=
      integrable_prob f.continuous ν
    rw [← integral_sub hintP hintf]
    have hnorm : |∫ p : unitInterval, (P.eval (p : ℝ) - f p) ∂(ν : Measure unitInterval)| ≤
        ∫ p : unitInterval, |P.eval (p : ℝ) - f p| ∂(ν : Measure unitInterval) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun p : unitInterval ↦ P.eval (p : ℝ) - f p)
    exact hnorm.trans
      ((integral_mono (hintP.sub hintf).abs (integrable_const (ε / 2)) hpt).trans_eq (by simp))
  have hpoly := integral_polynomial_eq_of_moments hmom P
  have h₁ := abs_le.mp (happrox μ₁); have h₂ := abs_le.mp (happrox μ₂)
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
/-- Existence and uniqueness of the De Finetti mixing measure on `FreeBooleanAlgebra ℕ`. -/
theorem existsUnique_deFinetti_measure {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) :
    ∃! μ : ProbabilityMeasure unitInterval, ∀ a : FreeBooleanAlgebra ℕ,
      σ a = ∫ p : unitInterval, productState p a ∂(μ : Measure unitInterval) := by
  obtain ⟨μ, _, _, hall⟩ := deFinetti_integral_representation hσ
  refine ⟨μ, hall, fun ν hν ↦ deFinetti_measure_unique fun τ ↦ ?_⟩
  have heq := (hν (omegaMiniterm τ)).symm.trans (hall (omegaMiniterm τ))
  rwa [integral_congr_ae (Filter.Eventually.of_forall fun p ↦ productState_omegaMiniterm p τ),
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ productState_omegaMiniterm p τ)] at heq
/-- Integral characterization of exchangeability on `FreeBooleanAlgebra ℕ`. -/
theorem isExchangeable_iff_exists_probabilityMeasure (σ : State (FreeBooleanAlgebra ℕ)) :
    IsExchangeable σ ↔ ∃ μ : ProbabilityMeasure unitInterval, ∀ a : FreeBooleanAlgebra ℕ,
      σ a = ∫ p : unitInterval, productState p a ∂(μ : Measure unitInterval) := by
  refine ⟨fun hσ ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
  · obtain ⟨μ, _, _, hall⟩ := deFinetti_integral_representation hσ; exact ⟨μ, hall⟩
  · have hEq := DFunLike.ext σ (mixtureState μ) fun a ↦ (hμ a).trans (mixtureState_apply μ a).symm
    rw [hEq]; exact isExchangeable_mixtureState μ

end DeFinettiIntegral

/-! ## Intended-Domain Non-Vacuity Sanity Checks -/

section NonVacuity

/-- Equal-weight non-product exchangeable mixture of `productState` at `1/4` and `3/4`. -/
noncomputable def symmetricMixtureState : State (FreeBooleanAlgebra ℕ) where
  toFun a := (1 / 2 : ℝ) * productState (gridPt 4 1) a + (1 / 2 : ℝ) * productState (gridPt 4 3) a
  nonneg' a := by
    nlinarith [(productState (gridPt 4 1)).nonneg a, (productState (gridPt 4 3)).nonneg a]
  le_one' a := by
    nlinarith [(productState (gridPt 4 1)).le_one a, (productState (gridPt 4 3)).le_one a]
  map_top' := by simp; norm_num
  map_sup_of_disjoint' {x y} hxy := by
    rw [(productState (gridPt 4 1)).map_sup_of_disjoint hxy,
      (productState (gridPt 4 3)).map_sup_of_disjoint hxy]; ring
/-- Pointwise evaluation formula for `symmetricMixtureState`. -/
@[simp, grind =] lemma symmetricMixtureState_apply (a : FreeBooleanAlgebra ℕ) :
    symmetricMixtureState a =
      (1 / 2 : ℝ) * productState (gridPt 4 1) a + (1 / 2 : ℝ) * productState (gridPt 4 3) a := by
  rfl
/-- `symmetricMixtureState` lies in `convexHull ℝ productStateRange`. -/
theorem symmetricMixtureState_mem_convexHull :
    (symmetricMixtureState : FreeBooleanAlgebra ℕ → ℝ) ∈ convexHull ℝ productStateRange := by
  rw [show (symmetricMixtureState : FreeBooleanAlgebra ℕ → ℝ) =
    (1 / 2 : ℝ) • (productState (gridPt 4 1) : FreeBooleanAlgebra ℕ → ℝ) +
      (1 / 2 : ℝ) • (productState (gridPt 4 3) : FreeBooleanAlgebra ℕ → ℝ) by
    ext a; simp [smul_eq_mul]]
  exact (convex_convexHull ℝ productStateRange)
    (subset_convexHull ℝ _ (mem_productStateRange_iff.mpr ⟨gridPt 4 1, rfl⟩))
    (subset_convexHull ℝ _ (mem_productStateRange_iff.mpr ⟨gridPt 4 3, rfl⟩))
    (by norm_num) (by norm_num) (by norm_num)
/-- `symmetricMixtureState` is an exchangeable state on `FreeBooleanAlgebra ℕ`. -/
theorem isExchangeable_symmetricMixtureState : IsExchangeable symmetricMixtureState := by
  obtain ⟨σ', hσ', hcoe⟩ := mem_exchangeableStateSpace_iff.mp
    (convexHull_productStateRange_subset_exchangeableStateSpace
      symmetricMixtureState_mem_convexHull)
  rwa [← DFunLike.coe_injective hcoe]
/-- `symmetricMixtureState` lies in `closure (convexHull ℝ productStateRange)`. -/
theorem symmetricMixtureState_mem_closure_convexHull :
    (symmetricMixtureState : FreeBooleanAlgebra ℕ → ℝ) ∈
      closure (convexHull ℝ productStateRange) :=
  (exchangeability_theorem symmetricMixtureState).mp isExchangeable_symmetricMixtureState
/-- `symmetricMixtureState` is distinct from `productState p` for every `p : unitInterval`. -/
theorem symmetricMixtureState_ne_productState (p : unitInterval) :
    symmetricMixtureState ≠ productState p := by
  intro hEq
  have hX0 : FreeBooleanAlgebra.of 0 = omegaMiniterm (m := 1) (fun _ ↦ true) := by
    ext σ; rw [Bool.eq_iff_iff, eval_omegaMiniterm_eq_true_iff]; simp
  have hX01 : FreeBooleanAlgebra.of 0 ⊓ FreeBooleanAlgebra.of 1 =
      omegaMiniterm (m := 2) (fun _ ↦ true) := by
    ext σ; rw [FreeBooleanAlgebra.eval_inf, Bool.eq_iff_iff, Bool.and_eq_true,
      eval_omegaMiniterm_eq_true_iff]; simp [Fin.forall_fin_two]
  have hp1 := DFunLike.congr_fun hEq (FreeBooleanAlgebra.of 0)
  have hp2 := DFunLike.congr_fun hEq (FreeBooleanAlgebra.of 0 ⊓ FreeBooleanAlgebra.of 1)
  have hpos1 : posCount (m := 1) (fun _ ↦ true) = 1 := by rw [posCount_apply]; simp
  have hneg1 : negCount (m := 1) (fun _ ↦ true) = 0 := by rw [negCount_apply]; simp
  have hpos2 : posCount (m := 2) (fun _ ↦ true) = 2 := by rw [posCount_apply]; simp
  have hneg2 : negCount (m := 2) (fun _ ↦ true) = 0 := by rw [negCount_apply]; simp
  rw [hX0, symmetricMixtureState_apply, productState_omegaMiniterm, productState_omegaMiniterm,
    productState_omegaMiniterm, coe_gridPt, coe_gridPt, hpos1, hneg1] at hp1
  rw [hX01, symmetricMixtureState_apply, productState_omegaMiniterm, productState_omegaMiniterm,
    productState_omegaMiniterm, coe_gridPt, coe_gridPt, hpos2, hneg2] at hp2
  norm_num at hp1 hp2
  nlinarith
/-- The unique De Finetti mixing measure of `symmetricMixtureState` is non-Dirac. -/
theorem existsUnique_nonDirac_measure_symmetricMixtureState :
    ∃! μ : ProbabilityMeasure unitInterval,
      (∀ a : FreeBooleanAlgebra ℕ, symmetricMixtureState a =
        ∫ p : unitInterval, productState p a ∂(μ : Measure unitInterval)) ∧
      ∀ p : unitInterval, μ ≠ diracProba p := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_deFinetti_measure isExchangeable_symmetricMixtureState
  have hnot_dirac : ∀ p : unitInterval, μ ≠ diracProba p := fun p hp ↦
    symmetricMixtureState_ne_productState p <| DFunLike.ext _ _ fun a ↦ by
      rw [hμ a, hp]; exact integral_dirac (fun q : unitInterval ↦ productState q a) p
  exact ⟨μ, ⟨hμ, hnot_dirac⟩, fun ν hν ↦ huniq ν hν.1⟩

end NonVacuity

end Papers.arxiv_2107_00250
