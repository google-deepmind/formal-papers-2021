module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10136.LinearFormBounds
public import Papers.arxiv_2109_10136.SiegelRowZeroCriterion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2109_10136.MultiplicityApplication

/-!
# Linear Independence of Polylogarithm Values at Algebraic Points

Formalization of the polylogarithm linear-independence results from Section 4.7 and the
Introduction of Stéphane Fischler, *Linear independence of odd zeta values using Siegel's lemma*
(`arXiv:2109.10136v3`, `siegel_arxiv_v3.tex`). All declarations in this module
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_10136.polylogValSet`, `Papers.arxiv_2109_10136.polylogValSet_def`:
  the spanning set `{1, Li_1(z), ..., Li_s(z)}` of polylogarithm values.
- `Papers.arxiv_2109_10136.adjoin_inv_eq`: equality of the number fields `ℚ(z⁻¹)` and `ℚ(z)`.
- `Papers.arxiv_2109_10136.dim_polylog_ge_of_multiple_of_10000`:
  asymptotic dimension lower bound at multiples `s = 13946 * m` (`a = 10000 * m`, `h = 3946 * m`).
- `Papers.arxiv_2109_10136.theorem_two_polylogs`: linear-independence dimension lower bound
  `(0.26 / [ℚ(z) : ℚ]) * √(s / log s)` for `s ≥ s₀(z)` at fixed algebraic `z` (`‖z‖ ≤ 1`,
  `z ≠ 0`, `z ≠ 1`).
- `Papers.arxiv_2109_10136.remark_four_nonreal_polylogs`: upgraded constant `0.52 / [ℚ(z) : ℚ]`
  when `z.im ≠ 0` (Remark 5 in `siegel_arxiv_v3.tex`).
- `Papers.arxiv_2109_10136.section_4_7_uniform_a_counterexample`: refutation showing that a
  fixed cutoff `a` chosen independently of `z` cannot keep `α₁ < 1` or satisfy the asymptotic
  slope lower bound uniformly over rational points `z_M = M / (M + 1)`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Abstract line 338,
  Introduction Theorem 2 lines 381–384, and Section 4.7 lines 1802–1843 including Remark 5 at
  lines 1842–1843).

## Formalization notes

- In `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Theorem 2, lines 381–384), the quantifier order
  places `s` large enough before `z`, whereas the Abstract (line 338) and the proof in Section 4.7
  (lines 1813–1840) already fix `z` (together with `z₀ = z⁻¹`
  and a denominator `q` clearing `z₀` into the ring of integers of `ℚ(z₀)`) before taking `a` and
  `s = a + h` large enough. As shown in `section_4_7_uniform_a_counterexample`, the inequality
  at Section 4.7 (line 1838) fails if `a` were chosen independently of `z` and `q`: on
  `z_M = M / (M + 1)` every clearing denominator satisfies `M ≤ q'`, forcing `1 ≤ alphaOneConst`
  for large `M`. Thus Section 4.7 supports only the fixed-`z` order in `theorem_two_polylogs` and
  `remark_four_nonreal_polylogs`.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter Set
open scoped Topology IntermediateField

/-! ### Part 1: Polylogarithm Span Carrier and Algebraic Point `z₀ = z⁻¹` -/

section CarrierAndField

/-- The set `{1, Li_1(z), ..., Li_s(z)} ⊂ ℂ` of `1` and the first `s` polylogarithm values at
`z`. -/
noncomputable def polylogValSet (z : ℂ) (s : ℕ) : Set ℂ :=
  insert 1 ((fun i : ℕ ↦ TauCeti.Polylog.polylog (i : ℤ) z) '' (Finset.Icc 1 s : Set ℕ))

/-- Definitional unfolding of `Papers.arxiv_2109_10136.polylogValSet`. -/
theorem polylogValSet_def (z : ℂ) (s : ℕ) :
    polylogValSet z s =
      insert 1 ((fun i : ℕ ↦ TauCeti.Polylog.polylog (i : ℤ) z) ''
        (Finset.Icc 1 s : Set ℕ)) := by rfl

/-- The unit `1` belongs to `polylogValSet z s`. -/
theorem one_mem_polylogValSet (z : ℂ) (s : ℕ) : (1 : ℂ) ∈ polylogValSet z s :=
  Set.mem_insert _ _

/-- For `1 ≤ i ≤ s`, `TauCeti.Polylog.polylog (i : ℤ) z` belongs to `polylogValSet z s`. -/
theorem polylog_mem_polylogValSet (z : ℂ) {i s : ℕ} (hi1 : 1 ≤ i) (his : i ≤ s) :
    TauCeti.Polylog.polylog (i : ℤ) z ∈ polylogValSet z s :=
  Set.mem_insert_of_mem _ ⟨i, Finset.mem_Icc.mpr ⟨hi1, his⟩, rfl⟩

/-- Monotonicity of `polylogValSet z` with respect to the truncation bound `s`. -/
theorem polylogValSet_mono (z : ℂ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    polylogValSet z s₁ ⊆ polylogValSet z s₂ := by
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | ⟨i, hi, rfl⟩
  · exact one_mem_polylogValSet z s₂
  · rw [Finset.mem_coe, Finset.mem_Icc] at hi
    exact polylog_mem_polylogValSet z hi.1 (hi.2.trans h)

private lemma finite_polylogValSet (z : ℂ) (s : ℕ) : (polylogValSet z s).Finite :=
  ((Finset.finite_toSet (Finset.Icc 1 s)).image _).insert 1

/-- The simple extension `ℚ⟮z⁻¹⟯` coincides with `ℚ⟮z⟯` for every `z : ℂ`. -/
theorem adjoin_inv_eq (z : ℂ) : (ℚ⟮z⁻¹⟯ : IntermediateField ℚ ℂ) = ℚ⟮z⟯ := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self ℚ z)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact Eq.subst (motive := fun w : ℂ ↦ w ∈ (ℚ⟮z⁻¹⟯ : Set ℂ)) (inv_inv z)
      (SetLike.mem_coe.mpr (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ z⁻¹)))

private lemma exists_natDenominator_inv {z : ℂ} (hz_alg : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z⁻¹ ∧ ∃ q : ℕ, 1 ≤ q ∧ IsIntegral ℤ ((q : ℂ) * z⁻¹) := by
  have : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional hz_alg.isIntegral
  let zK : ℚ⟮z⟯ := ⟨z⁻¹, inv_mem (IntermediateField.mem_adjoin_simple_self ℚ z)⟩
  have hzinv_alg : IsAlgebraic ℚ z⁻¹ :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) zK).tower_top.isAlgebraic.algHom ℚ⟮z⟯.val
  have : FiniteDimensional ℚ ℚ⟮z⁻¹⟯ :=
    IntermediateField.adjoin.finiteDimensional hzinv_alg.isIntegral
  let z₀K : ℚ⟮z⁻¹⟯ := ⟨z⁻¹, IntermediateField.mem_adjoin_simple_self ℚ z⁻¹⟩
  let q : ℕ := Algebra.natDenominator z₀K
  have hq0 : q ≠ 0 := Algebra.natDenominator_ne_zero_of_isAlgebraic_rat
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z₀K)
  have hq_int : IsIntegral ℤ ((q : ℚ⟮z⁻¹⟯) * z₀K) := by
    simpa [q, nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul z₀K
  exact ⟨hzinv_alg, q, Nat.pos_of_ne_zero hq0, by
    simpa [z₀K, map_mul, map_natCast] using hq_int.map ℚ⟮z⁻¹⟯.val⟩

private lemma polyQ_eq_evalShiftedQ (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (k i : ℕ) (z₀ : ℂ) :
    polyQ a h n rn p α₀ α₁ c k i z₀ = evalShiftedQ a h n rn p α₀ α₁ c k i z₀ := by
  rw [polyQ_def, evalShiftedQ_def,
    show shiftedCoeff a n rn p c = multShiftedCoeff a n rn p c from by
      funext i' j'; rw [shiftedCoeff_def, multShiftedCoeff_def]]

end CarrierAndField

/-! ### Part 2: Numerical Logarithm Bounds and Parameter Estimates -/

section ParameterBounds

private lemma five_thirds_lt_log_53_10 : (5 / 3 : ℝ) < Real.log (53 / 10) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [← Real.exp_nat_mul, show (3 : ℕ) * (5 / 3 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num,
    Real.exp_nat_mul]
  exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans
    (by norm_num)

private lemma log_53_10_bounds :
    (166769 / 100000 : ℝ) < Real.log (53 / 10) ∧
      Real.log (53 / 10) < (166774 / 100000 : ℝ) := by
  have hsplit : Real.log (53 / 10 : ℝ) =
      Real.log 5 + Real.log ((1 + (3 / 103 : ℝ)) / (1 - (3 / 103 : ℝ))) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
  have hlo : (3 / 103 : ℝ) ≤
      (1 / 2 : ℝ) * Real.log ((1 + (3 / 103 : ℝ)) / (1 - (3 / 103 : ℝ))) := by
    simpa using Real.sum_range_le_log_div (x := (3 / 103 : ℝ)) (by norm_num) (by norm_num) 1
  have hhi : (1 / 2 : ℝ) * Real.log ((1 + (3 / 103 : ℝ)) / (1 - (3 / 103 : ℝ))) ≤
      (3 / 103 : ℝ) + (3 / 103 : ℝ) ^ 3 / (1 - (3 / 103 : ℝ) ^ 2) := by
    simpa using Real.log_div_le_sum_range_add (x := (3 / 103 : ℝ)) (by norm_num) (by norm_num) 1
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  constructor <;> linarith

private lemma log_div_self_lt_of_gt {a : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgt : (2 / δ) ^ 2 < (a : ℝ)) :
    Real.log (a : ℝ) / (a : ℝ) < δ := by
  have ha_pos : (0 : ℝ) < a := lt_of_le_of_lt (sq_nonneg _) hgt
  have hsqrt : 2 / δ < Real.sqrt (a : ℝ) := (Real.lt_sqrt (by positivity)).mpr hgt
  have hlog : Real.log (a : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha_pos)
    have h2 : Real.log (a : ℝ) = 2 * Real.log (Real.sqrt (a : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt ha_pos.le]
      rw [Real.log_pow]; push_cast; ring
    linarith
  rw [div_lt_iff₀ ha_pos]
  calc Real.log (a : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := hlog
    _ = (2 / δ) * (δ * Real.sqrt (a : ℝ)) := by field_simp [hδ.ne']
    _ < Real.sqrt (a : ℝ) * (δ * Real.sqrt (a : ℝ)) :=
        mul_lt_mul_of_pos_right hsqrt (mul_pos hδ (Real.sqrt_pos.mpr ha_pos))
    _ = δ * (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) := by ring
    _ = δ * (a : ℝ) := by rw [Real.mul_self_sqrt ha_pos.le]

private noncomputable def polylogOmega (m : ℕ) : ℚ :=
  (⌊(33 / 10 : ℝ) *
    Real.sqrt (((10000 * m : ℕ) : ℝ) * Real.log ((10000 * m : ℕ) : ℝ))⌋₊ : ℚ)

private lemma polylog_params_eventually_good {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      let a : ℕ := 10000 * m; let h : ℕ := 3946 * m
      let r : ℚ := 53 / 10; let κ : ℚ := 88343 / 10000; let ω : ℚ := 98343 / 10000
      let Ω : ℚ := polylogOmega m
      let χ : ℝ := chiConst a (ω : ℝ) (Ω : ℝ) (r : ℝ)
      let α₁ : ℝ := alphaOneConst a χ (r : ℝ) (Ω : ℝ) (κ : ℝ) q z₀
      let β₁ : ℝ := betaConst a χ (r : ℝ) (κ : ℝ) q z₀
      ω ≤ Ω ∧ (Ω : ℝ) < (a : ℝ) ∧
      1 ≤ Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖ ∧ α₁ < 1 ∧ 1 < β₁ ∧
      (26002 / 100000 : ℝ) * Real.sqrt (((a + h : ℕ) : ℝ) / Real.log ((a + h : ℕ) : ℝ)) ≤
        1 - Real.log α₁ / Real.log β₁ := by
  have hz0 : z₀ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
  have hz_prod_pos : 0 < ‖z₀ * (1 - z₀)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm))
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  let C_base : ℝ := Real.exp 4 * (q : ℝ) * ‖z₀ * (1 - z₀)‖
  have hC_base_pos : 0 < C_base := by positivity
  let H_zq : ℝ := (q : ℝ) * max 1 (max (TauCeti.house z₀) (TauCeti.house (1 - z₀)))
  have hH_zq_ge1 : 1 ≤ H_zq :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (le_max_left _ _)
  let C_beta : ℝ := (88343 / 10000 : ℝ) * Real.log (24 * Real.exp 3) +
    (88343 / 10000 + 53 / 10 + 1) * Real.log H_zq
  let C_alpha : ℝ := (53 / 10 + 1 : ℝ) * Real.log (q : ℝ) +
    (88343 / 10000 : ℝ) * Real.log (3 * C_base)
  let C_omega : ℝ := (98343 / 10000 : ℝ) * Real.log 2 + 3 * (98343 / 10000 : ℝ) ^ 2 +
    (98343 / 10000 : ℝ) ^ 2 * Real.log 2 + 2 * (98343 / 10000 : ℝ) ^ 2
  have hC_beta_nn : 0 ≤ C_beta := by
    have := Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)] :
      (1 : ℝ) ≤ 24 * Real.exp 3)
    have := Real.log_nonneg hH_zq_ge1
    dsimp only [C_beta]; positivity
  let δ : ℝ := 1 / 10000000000
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨A₁, hA₁⟩ := exists_nat_gt ((2 / δ) ^ 2)
  obtain ⟨A₂, hA₂⟩ := exists_nat_gt (max (1 / C_base) (max (10000000000 : ℝ)
    (max (100000 * C_omega) (max (Real.exp (10000 * C_beta))
      (Real.exp (100000 * max 0 C_alpha))))))
  refine ⟨max 1 (max A₁ A₂), le_max_left _ _, fun m hm ↦ ?_⟩
  set a : ℕ := 10000 * m; set h : ℕ := 3946 * m
  let r : ℚ := 53 / 10; let κ : ℚ := 88343 / 10000; let ω : ℚ := 98343 / 10000
  let Ω : ℚ := polylogOmega m
  let χ : ℝ := chiConst a (ω : ℝ) (Ω : ℝ) (r : ℝ)
  let α₁ : ℝ := alphaOneConst a χ (r : ℝ) (Ω : ℝ) (κ : ℝ) q z₀
  let β₁ : ℝ := betaConst a χ (r : ℝ) (κ : ℝ) q z₀
  have ha_ge_m : m ≤ a := by dsimp only [a]; omega
  have ha_ge_A1 : A₁ ≤ a :=
    ((le_max_left A₁ A₂).trans ((le_max_right 1 _).trans hm)).trans ha_ge_m
  have ha_ge_A2 : A₂ ≤ a :=
    ((le_max_right A₁ A₂).trans ((le_max_right 1 _).trans hm)).trans ha_ge_m
  have ha_gt2 : (10000000000 : ℝ) < (a : ℝ) := lt_of_lt_of_le
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hA₂)
    (by exact_mod_cast ha_ge_A2)
  have ha_pos : (0 : ℝ) < a := by positivity
  have hlog_a_ge : (1 : ℝ) ≤ Real.log (a : ℝ) :=
    (Real.le_log_iff_exp_le ha_pos).mpr ((Real.exp_one_lt_d9.le).trans (by linarith))
  have hlog_a_pos : 0 < Real.log (a : ℝ) := zero_lt_one.trans_le hlog_a_ge
  let S : ℝ := Real.sqrt ((a : ℝ) * Real.log (a : ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos ha_pos hlog_a_pos)
  have hS_ge : (100000 : ℝ) ≤ S := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [ha_gt2, hlog_a_ge]
  have hlog_div : Real.log (a : ℝ) / (a : ℝ) < δ :=
    log_div_self_lt_of_gt hδ_pos (hA₁.trans_le (by exact_mod_cast ha_ge_A1))
  have hsqrt_div : S / (a : ℝ) < (1 / 100000 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    have heq : (S / (a : ℝ)) ^ 2 = Real.log (a : ℝ) / (a : ℝ) := by
      dsimp only [S]; rw [div_pow, Real.sq_sqrt (mul_nonneg ha_pos.le hlog_a_pos.le)]
      field_simp [ha_pos.ne']
    rw [heq]; exact hlog_div.trans_eq (by dsimp only [δ]; norm_num)
  have hlog_div_S : Real.log (a : ℝ) / S < (1 / 100000 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    have heq : (Real.log (a : ℝ) / S) ^ 2 = Real.log (a : ℝ) / (a : ℝ) := by
      dsimp only [S]; rw [div_pow, Real.sq_sqrt (mul_nonneg ha_pos.le hlog_a_pos.le)]
      field_simp [ha_pos.ne', hlog_a_pos.ne']
    rw [heq]; exact hlog_div.trans_eq (by dsimp only [δ]; norm_num)
  have hΩ_real_le : (Ω : ℝ) ≤ (33 / 10 : ℝ) * S := by
    simpa only [Ω, polylogOmega, S, Rat.cast_natCast, a] using
      Nat.floor_le (by positivity : 0 ≤ (33 / 10 : ℝ) * S)
  have hΩ_real_lt : (33 / 10 : ℝ) * S - 1 < (Ω : ℝ) := by
    have h1 : (33 / 10 : ℝ) * S - 1 < (⌊(33 / 10 : ℝ) * S⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((33 / 10 : ℝ) * S)]
    simpa only [Ω, polylogOmega, S, Rat.cast_natCast, a] using h1
  have hΩ_real_ge : (329999 / 100000 : ℝ) * S ≤ (Ω : ℝ) := by linarith [hS_ge]
  have hωΩ_real : (ω : ℝ) ≤ (Ω : ℝ) := by
    have h1 : (ω : ℝ) ≤ (329999 / 100000 : ℝ) * 100000 := by norm_num [ω]
    exact h1.trans ((mul_le_mul_of_nonneg_left hS_ge (by norm_num)).trans hΩ_real_ge)
  have hωΩ : ω ≤ Ω := by exact_mod_cast hωΩ_real
  have hΩa_real : (Ω : ℝ) < (a : ℝ) := by linarith [(div_lt_iff₀ ha_pos).mp hsqrt_div]
  have hbase1 : 1 ≤ Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖ := by
    have hA2_1 : 1 / C_base < (a : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (hA₂.trans_le (by exact_mod_cast ha_ge_A2))
    have hCa : 1 ≤ C_base * (a : ℝ) := by linarith [(div_lt_iff₀ hC_base_pos).mp hA2_1]
    refine hCa.trans ?_
    rw [show C_base * (a : ℝ) = (Real.exp 4 * (a : ℝ)) * ((q : ℝ) * ‖z₀ * (1 - z₀)‖) by
        dsimp only [C_base]; ring,
      show Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖ =
        (Real.exp 4 * (2 * (a : ℝ) + 1)) * ((q : ℝ) * ‖z₀ * (1 - z₀)‖) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 4).le) (by positivity)
  have hχ1 : 1 ≤ χ := (one_lt_chiConst (by norm_num [ω] : (1 : ℝ) ≤ ω)
    (hωΩ_real.trans_lt hΩa_real) (by norm_num [r] : (1 : ℝ) ≤ r)).le
  have hβ1 : 1 < β₁ := one_lt_betaConst a hχ1 (by norm_num [κ]) (by norm_num [κ, r]) hq z₀
  obtain ⟨hr_lo, hr_hi⟩ := log_53_10_bounds
  have h53_gt : (5 / 3 : ℝ) < Real.log (r : ℝ) := by
    rw [show (r : ℝ) = 53 / 10 by norm_num [r]]; exact five_thirds_lt_log_53_10
  have hlogr_pos : 0 < Real.log (r : ℝ) := lt_trans (by norm_num) h53_gt
  have hω_err : (ω : ℝ) * Real.log 2 + 3 * (ω : ℝ) ^ 2 +
      (ω : ℝ) ^ 2 * Real.log ((a : ℝ) + 1) ≤
      (1 / 10000 : ℝ) * (a : ℝ) * Real.log (a : ℝ) := by
    have hlog_a1 : Real.log ((a : ℝ) + 1) ≤ Real.log 2 + Real.log (a : ℝ) := by
      rw [← Real.log_mul (by norm_num) ha_pos.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have h1 : (ω : ℝ) * Real.log 2 + 3 * (ω : ℝ) ^ 2 +
        (ω : ℝ) ^ 2 * Real.log ((a : ℝ) + 1) ≤ C_omega * Real.log (a : ℝ) := by
      have hω_eq : (ω : ℝ) = 98343 / 10000 := by norm_num [ω]
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h1a := le_mul_of_one_le_right
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (ω : ℝ)) hlog2_nn) hlog_a_ge
      have h2a := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 3 * (ω : ℝ) ^ 2) hlog_a_ge
      have h3a := le_mul_of_one_le_right (mul_nonneg (sq_nonneg (ω : ℝ)) hlog2_nn) hlog_a_ge
      have h4a : (ω : ℝ) ^ 2 * Real.log (a : ℝ) ≤ 2 * (ω : ℝ) ^ 2 * Real.log (a : ℝ) := by
        linarith [mul_nonneg (sq_nonneg (ω : ℝ)) hlog_a_pos.le]
      have hmul_a1 := mul_le_mul_of_nonneg_left hlog_a1 (sq_nonneg (ω : ℝ))
      dsimp only [C_omega]; rw [← hω_eq]; linarith
    have hC_om : C_omega ≤ (1 / 10000 : ℝ) * (a : ℝ) := by
      have hA2_om : 100000 * C_omega < (a : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
        (hA₂.trans_le (by exact_mod_cast ha_ge_A2))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hC_om hlog_a_pos.le)
  let c_beta_coeff : ℝ :=
    (5445 / 1000 * (166774 / 100000) + 1 / 10000) / (99999 / 100000) + 88343 / 10000 + 1 / 10000
  have hlog_χ_le : Real.log χ ≤
      ((5445 / 1000 * (166774 / 100000) + 1 / 10000) / (99999 / 100000)) *
        Real.log (a : ℝ) := by
    dsimp only [χ]; rw [log_chiConst]
    have hΩ_sq : (Ω : ℝ) ^ 2 ≤ (1089 / 100 : ℝ) * ((a : ℝ) * Real.log (a : ℝ)) := by
      refine (pow_le_pow_left₀ (by linarith [hωΩ_real, (by norm_num [ω] : (0 : ℝ) ≤ ω)])
        hΩ_real_le 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ha_pos.le hlog_a_pos.le)]; ring
    have hr_le : Real.log (r : ℝ) ≤ 166774 / 100000 := by
      rw [show (r : ℝ) = 53 / 10 by norm_num [r]]; exact hr_hi.le
    have hterm : (1 / 2 : ℝ) * (Ω : ℝ) ^ 2 * Real.log (r : ℝ) ≤
        5445 / 1000 * (166774 / 100000) * ((a : ℝ) * Real.log (a : ℝ)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hΩ_sq (by norm_num)) hr_le hlogr_pos.le
        (by positivity)).trans_eq (by ring)
    have hnum_le : (ω : ℝ) * Real.log 2 + 3 * (ω : ℝ) ^ 2 +
        (ω : ℝ) ^ 2 * Real.log ((a : ℝ) + 1) + (1 / 2 : ℝ) * (Ω : ℝ) ^ 2 * Real.log (r : ℝ) ≤
        (5445 / 1000 * (166774 / 100000) + 1 / 10000) * ((a : ℝ) * Real.log (a : ℝ)) := by
      linarith [hω_err, hterm]
    have hsub_a : (99999 / 100000 : ℝ) * (a : ℝ) ≤ (a : ℝ) - (ω : ℝ) := by
      rw [show (ω : ℝ) = 98343 / 10000 by norm_num [ω]]; linarith
    refine (div_le_div_of_nonneg_right hnum_le
      (sub_pos.mpr (hωΩ_real.trans_lt hΩa_real)).le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsub_a).trans_eq ?_
    field_simp [ha_pos.ne']
  have hlog_β_le : Real.log β₁ ≤ c_beta_coeff * Real.log (a : ℝ) := by
    have hβ_eq : Real.log β₁ = Real.log χ +
        (κ : ℝ) * Real.log (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) +
        ((κ : ℝ) + (r : ℝ) + 1) * Real.log H_zq := by
      dsimp only [β₁]; rw [betaConst_def]
      have hχ0 : 0 < χ := zero_lt_one.trans_le hχ1
      have h8pos : 0 < 8 * Real.exp 3 * (2 * (a : ℝ) + 1) := by positivity
      rw [Real.log_mul (mul_pos hχ0 (Real.rpow_pos_of_pos h8pos _)).ne'
          (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hH_zq_ge1) _).ne',
        Real.log_mul hχ0.ne' (Real.rpow_pos_of_pos h8pos _).ne',
        Real.log_rpow h8pos, Real.log_rpow (lt_of_lt_of_le zero_lt_one hH_zq_ge1)]
    have hlog2a1 : Real.log (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ≤
        Real.log (24 * Real.exp 3) + Real.log (a : ℝ) := by
      rw [← Real.log_mul (by positivity) ha_pos.ne']
      exact Real.log_le_log (by positivity)
        ((mul_le_mul_of_nonneg_left (by linarith : 2 * (a : ℝ) + 1 ≤ 3 * (a : ℝ))
          (by positivity : 0 ≤ 8 * Real.exp 3)).trans_eq (by ring))
    have hC_b : C_beta ≤ (1 / 10000 : ℝ) * Real.log (a : ℝ) := by
      have hA2_b : Real.exp (10000 * C_beta) < (a : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        (hA₂.trans_le (by exact_mod_cast ha_ge_A2))
      linarith [(Real.lt_log_iff_exp_lt ha_pos).mpr hA2_b]
    have hmul : (κ : ℝ) * Real.log (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) +
        ((κ : ℝ) + (r : ℝ) + 1) * Real.log H_zq ≤
        C_beta + (88343 / 10000 : ℝ) * Real.log (a : ℝ) := by
      rw [show (κ : ℝ) = 88343 / 10000 by norm_num [κ], show (r : ℝ) = 53 / 10 by norm_num [r]]
      dsimp only [C_beta]
      linarith [mul_le_mul_of_nonneg_left hlog2a1 (by norm_num : (0 : ℝ) ≤ 88343 / 10000)]
    rw [hβ_eq]; dsimp only [c_beta_coeff]; linarith [hlog_χ_le, hC_b]
  let c_alpha_coeff : ℝ := (329999 / 100000 : ℝ) * (166769 / 100000 : ℝ) - 1 / 5000
  have hc_pos : 0 < c_alpha_coeff := by dsimp only [c_alpha_coeff]; norm_num
  have hneg_log_α_ge : c_alpha_coeff * S ≤ -Real.log α₁ := by
    have hα_eq : -Real.log α₁ = (Ω : ℝ) * Real.log (r : ℝ) - Real.log χ -
        ((r : ℝ) + 1) * Real.log (q : ℝ) -
        (κ : ℝ) * Real.log (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖) := by
      dsimp only [α₁]; rw [alphaOneConst_def]
      have hχ0 : 0 < χ := zero_lt_one.trans_le hχ1
      have hr0 : (0 : ℝ) < r := by norm_num [r]
      have hBpos :
          0 < Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖ := by positivity
      rw [Real.log_mul (mul_pos (mul_pos hχ0 (Real.rpow_pos_of_pos hr0 _))
            (Real.rpow_pos_of_pos hq_pos _)).ne' (Real.rpow_pos_of_pos hBpos _).ne',
        Real.log_mul (mul_pos hχ0 (Real.rpow_pos_of_pos hr0 _)).ne'
          (Real.rpow_pos_of_pos hq_pos _).ne',
        Real.log_mul hχ0.ne' (Real.rpow_pos_of_pos hr0 _).ne',
        Real.log_rpow hr0, Real.log_rpow hq_pos, Real.log_rpow hBpos]; ring
    have hlog_B_le : Real.log (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖) ≤
        Real.log (3 * C_base) + Real.log (a : ℝ) := by
      rw [show Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖ =
          C_base * (2 * (a : ℝ) + 1) by dsimp only [C_base]; ring,
        ← Real.log_mul (by positivity) ha_pos.ne']
      exact Real.log_le_log (by positivity)
        ((mul_le_mul_of_nonneg_left (by linarith : 2 * (a : ℝ) + 1 ≤ 3 * (a : ℝ))
          hC_base_pos.le).trans_eq (by ring))
    have hC_a : C_alpha ≤ (1 / 100000 : ℝ) * Real.log (a : ℝ) := by
      have hA2_a : Real.exp (100000 * max 0 C_alpha) < (a : ℝ) := lt_of_le_of_lt
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
        (hA₂.trans_le (by exact_mod_cast ha_ge_A2))
      linarith [(Real.lt_log_iff_exp_lt ha_pos).mpr hA2_a, le_max_right (0 : ℝ) C_alpha]
    have hsub_terms : Real.log χ + ((r : ℝ) + 1) * Real.log (q : ℝ) +
        (κ : ℝ) * Real.log (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖) ≤
        (19 : ℝ) * Real.log (a : ℝ) := by
      have hχ10 : Real.log χ ≤ (99 / 10 : ℝ) * Real.log (a : ℝ) :=
        hlog_χ_le.trans (mul_le_mul_of_nonneg_right (by norm_num) hlog_a_pos.le)
      have hCa_bd : ((r : ℝ) + 1) * Real.log (q : ℝ) +
          (κ : ℝ) * Real.log (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖) ≤
          C_alpha + (88343 / 10000 : ℝ) * Real.log (a : ℝ) := by
        rw [show (κ : ℝ) = 88343 / 10000 by norm_num [κ], show (r : ℝ) = 53 / 10 by norm_num [r]]
        dsimp only [C_alpha]
        linarith [mul_le_mul_of_nonneg_left hlog_B_le (by norm_num : (0 : ℝ) ≤ 88343 / 10000)]
      calc Real.log χ + ((r : ℝ) + 1) * Real.log (q : ℝ) +
            (κ : ℝ) * Real.log (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖)
          ≤ (99 / 10 : ℝ) * Real.log (a : ℝ) +
              (C_alpha + (88343 / 10000 : ℝ) * Real.log (a : ℝ)) := by
            linarith only [hχ10, hCa_bd]
        _ ≤ (99 / 10 : ℝ) * Real.log (a : ℝ) +
              ((1 / 100000 : ℝ) * Real.log (a : ℝ) + (88343 / 10000 : ℝ) * Real.log (a : ℝ)) := by
            linarith only [hC_a]
        _ = (99 / 10 + 1 / 100000 + 88343 / 10000 : ℝ) * Real.log (a : ℝ) := by ring
        _ ≤ (19 : ℝ) * Real.log (a : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) hlog_a_pos.le
    have h19S : (19 : ℝ) * Real.log (a : ℝ) ≤ (1 / 5000 : ℝ) * S := by
      linarith [(div_lt_iff₀ hS_pos).mp hlog_div_S]
    have hr_lo' : (166769 / 100000 : ℝ) ≤ Real.log (r : ℝ) := by
      rw [show (r : ℝ) = 53 / 10 by norm_num [r]]; exact hr_lo.le
    have hΩr : (329999 / 100000 : ℝ) * (166769 / 100000 : ℝ) * S ≤
        (Ω : ℝ) * Real.log (r : ℝ) :=
      (mul_le_mul hΩ_real_ge hr_lo' (by norm_num) (by positivity)).trans_eq' (by ring)
    rw [hα_eq, show c_alpha_coeff * S =
      (329999 / 100000 : ℝ) * (166769 / 100000 : ℝ) * S - (1 / 5000 : ℝ) * S by
      dsimp only [c_alpha_coeff]; ring]
    exact (sub_le_sub hΩr (hsub_terms.trans h19S)).trans_eq (by ring)
  have hα_lt_1 : α₁ < 1 := by
    have hneg_pos : 0 < -Real.log α₁ := (mul_pos hc_pos hS_pos).trans_le hneg_log_α_ge
    by_contra! h1; linarith [Real.log_nonneg h1]
  have hlogβ_pos : 0 < Real.log β₁ := Real.log_pos hβ1
  have hdiv_ge : (55000 / 179093 : ℝ) * Real.sqrt ((a : ℝ) / Real.log (a : ℝ)) ≤
      -Real.log α₁ / Real.log β₁ := by
    have hcoeff_le : (55000 / 179093 : ℝ) ≤ c_alpha_coeff / c_beta_coeff := by
      dsimp only [c_alpha_coeff, c_beta_coeff]; norm_num
    have hS_log : S / Real.log (a : ℝ) = Real.sqrt ((a : ℝ) / Real.log (a : ℝ)) := by
      symm
      refine (Real.sqrt_eq_iff_mul_self_eq (div_nonneg ha_pos.le hlog_a_pos.le)
        (div_nonneg hS_pos.le hlog_a_pos.le)).mpr ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt (mul_nonneg ha_pos.le hlog_a_pos.le)]
      field_simp [hlog_a_pos.ne']
    calc (55000 / 179093 : ℝ) * Real.sqrt ((a : ℝ) / Real.log (a : ℝ))
        ≤ (c_alpha_coeff / c_beta_coeff) * (S / Real.log (a : ℝ)) := by
          rw [hS_log]; exact mul_le_mul_of_nonneg_right hcoeff_le (Real.sqrt_nonneg _)
      _ ≤ (-Real.log α₁) / Real.log β₁ := by
          rw [show (c_alpha_coeff / c_beta_coeff) * (S / Real.log (a : ℝ)) =
            (c_alpha_coeff * S) / (c_beta_coeff * Real.log (a : ℝ)) by ring]
          exact div_le_div₀ ((mul_nonneg hc_pos.le hS_pos.le).trans hneg_log_α_ge)
            hneg_log_α_ge hlogβ_pos hlog_β_le
  have hsqrt_cmp : (26002 / 100000 : ℝ) *
      Real.sqrt (((a + h : ℕ) : ℝ) / Real.log ((a + h : ℕ) : ℝ)) ≤
      (55000 / 179093 : ℝ) * Real.sqrt ((a : ℝ) / Real.log (a : ℝ)) := by
    have hlog_ah_ge : Real.log (a : ℝ) ≤ Real.log ((a + h : ℕ) : ℝ) :=
      Real.log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + h))
    have hlog_ah_pos : 0 < Real.log ((a + h : ℕ) : ℝ) := hlog_a_pos.trans_le hlog_ah_ge
    have hdiv_ah : ((a + h : ℕ) : ℝ) / Real.log ((a + h : ℕ) : ℝ) ≤
        (13946 / 10000 : ℝ) * ((a : ℝ) / Real.log (a : ℝ)) := by
      have hah_eq : ((a + h : ℕ) : ℝ) = (13946 / 10000 : ℝ) * (a : ℝ) := by
        dsimp only [a, h]; push_cast; ring
      rw [hah_eq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left ha_pos.le hlog_a_pos (hah_eq ▸ hlog_ah_ge)) (by norm_num)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hlog_ah_pos.le),
      Real.sq_sqrt (div_nonneg ha_pos.le hlog_a_pos.le)]
    exact (mul_le_mul_of_nonneg_left hdiv_ah (by norm_num)).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg ha_pos.le hlog_a_pos.le)
  refine ⟨hωΩ, hΩa_real, hbase1, hα_lt_1, hβ1, ?_⟩
  change _ ≤ 1 - Real.log α₁ / Real.log β₁
  linarith [hsqrt_cmp, hdiv_ge,
    show 1 - Real.log α₁ / Real.log β₁ = 1 + (-Real.log α₁) / Real.log β₁ by ring]

end ParameterBounds

/-! ### Part 3: Multiple-of-10000 Polylogarithm Dimension Bound -/

section MultipleOf10000

private lemma mul_natCast_den_eq_one_of_dvd' (q : ℚ) {m : ℕ} (hdvd : q.den ∣ m) :
    (q * (m : ℚ)).den = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [show q * ((q.den * k : ℕ) : ℚ) = ((q.num * (k : ℤ) : ℤ) : ℚ) by
    rw [Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]]; rfl

private lemma admissible_kappa_set_infinite (ω Ω r κ : ℚ) :
    {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro m
  let D : ℕ := Nat.lcm (Nat.lcm (Nat.lcm r.den ω.den) Ω.den) κ.den
  have hD_pos : 0 < D :=
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos r.den_pos ω.den_pos) Ω.den_pos) κ.den_pos
  have hd : r.den ∣ D * (m + 1) ∧ ω.den ∣ D * (m + 1) ∧
      Ω.den ∣ D * (m + 1) ∧ κ.den ∣ D * (m + 1) :=
    ⟨(((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans
        (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_mul_right _ _),
     (((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans
        (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_mul_right _ _),
     ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_mul_right _ _),
     (Nat.dvd_lcm_right _ _).trans (Nat.dvd_mul_right _ _)⟩
  exact ⟨D * (m + 1), ⟨isAdmissibleStep_iff.mpr ⟨mul_natCast_den_eq_one_of_dvd' r hd.1,
    mul_natCast_den_eq_one_of_dvd' ω hd.2.1, mul_natCast_den_eq_one_of_dvd' Ω hd.2.2.1⟩,
    mul_natCast_den_eq_one_of_dvd' κ hd.2.2.2⟩, by nlinarith⟩

private lemma row_zero_indep_of_shiftedQ {a h : ℕ} {r κ ω Ω : ℚ}
    (hr1 : 1 ≤ r) (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hκr : r + 1 < κ)
    (hslope : ((h : ℚ) + 1) * (κ - r - 1) + ω > (a : ℚ))
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    let Nset : Set ℕ := {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1}
    let I : ℕ → Type := fun n ↦ Fin (h + 1) × Fin (ratScaleNat κ n + 1)
    let L : ∀ n, I n → Fin (a + h + 1) → ℚ⟮z₀⟯ := fun n u i ↦
      if ratScaleNat r n + n + 1 ≤ u.2.val then
        ellAlgCoeff a h n (ratScaleNat r n) u.1.val 1 0
          (siegelCoeff a ω Ω r n) q z₀ u.2.val i.val
      else 0
    ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ x : Fin (a + h + 1) → ℂ,
      (∀ u : I n, ∑ i : Fin (a + h + 1), ((L n u i : ℚ⟮z₀⟯) : ℂ) * x i = 0) → x 0 = 0 := by
  let Nset : Set ℕ := {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1}
  let gap : ℚ := ((h : ℚ) + 1) * (κ - r - 1) + ω - (a : ℚ)
  have hgap : 0 < gap := sub_pos.mpr hslope
  let C_mult : ℕ := (h + 1) + 1 + 3 * ((a + h + 1) * (a + h) / 2)
  obtain ⟨K_mult, hK_mult⟩ := exists_nat_gt ((C_mult : ℚ) / gap)
  have hK_lt : (C_mult : ℚ) < gap * (K_mult : ℚ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hgap).mp hK_mult
  have hκr_pos : 0 < κ - (r + 1) := sub_pos.mpr hκr
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 : ℚ) / (κ - (r + 1)))
  have hN₁_lt : (1 : ℚ) < (κ - (r + 1)) * (N₁ : ℚ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hκr_pos).mp hN₁
  let N₀ := max (max 1 N₁) K_mult
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop N₀),
    Filter.mem_inf_of_right (Filter.mem_principal_self Nset)]
  intro n hnN ⟨hadm, hdenκ⟩ x hx
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hω0 : 0 ≤ ω := zero_le_one.trans hω1
  have hκ0 : 0 ≤ κ := by linarith
  let rn := ratScaleNat r n; let κn := ratScaleNat κ n; let ωn := ratScaleNat ω n
  have hrn_q : (rn : ℚ) = r * (n : ℚ) :=
    cast_ratScaleNat_rat hr0 (isAdmissibleStep_iff.mp hadm).1
  have hκn_q : (κn : ℚ) = κ * (n : ℚ) := cast_ratScaleNat_rat hκ0 hdenκ
  have hωn_q : (ωn : ℚ) = ω * (n : ℚ) :=
    cast_ratScaleNat_rat hω0 (isAdmissibleStep_iff.mp hadm).2.1
  have hnN₁ : (N₁ : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr ((le_max_right 1 N₁).trans
    ((le_max_left _ K_mult).trans hnN))
  have hk_κ : rn + n + 1 ≤ κn := by
    have h1 : (1 : ℚ) < (κ - (r + 1)) * (n : ℚ) :=
      hN₁_lt.trans_le (mul_le_mul_of_nonneg_left hnN₁ hκr_pos.le)
    have hq_lt : ((rn + n + 1 : ℕ) : ℚ) ≤ (κn : ℚ) := by
      push_cast; rw [hrn_q, hκn_q]; linarith
    exact_mod_cast hq_lt
  have hKn : (C_mult : ℚ) < gap * (n : ℚ) :=
    hK_lt.trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((le_max_right _ K_mult).trans hnN)) hgap.le)
  have hmult : (h + 1) * (rn + n) + a * n + 1 + 3 * ((a + h + 1) * (a + h) / 2) <
      (h + 1) * κn + ωn := by
    have hq_lt : (((h + 1) * (rn + n) + a * n + 1 +
        3 * ((a + h + 1) * (a + h) / 2) : ℕ) : ℚ) < (((h + 1) * κn + ωn : ℕ) : ℚ) := by
      push_cast; rw [hrn_q, hκn_q, hωn_q]
      dsimp only [C_mult, gap] at hKn; push_cast at hKn; linarith
    exact_mod_cast hq_lt
  let c := siegelCoeff a ω Ω r n
  have hc := siegelCoeff_not_all_zero hω1 hωΩ hΩa hr1 hadm
  have hlaur := siegelCoeff_laurentCoeff_eq_zero hω1 hωΩ hΩa hr1 hadm
  by_contra hx0
  let b := maxActiveRow a n c
  have hba : b ≤ a := maxActiveRow_le a n c
  let xVec : Fin (b + h + 1) → ℂ := fun i ↦ x ⟨i.val, by omega⟩
  have hxVec0 : xVec 0 ≠ 0 := hx0
  obtain ⟨p, hp, k, hk, hsum_ne⟩ := exists_nonzero_shiftedQ_form_of_ne_zero (a := a) (h := h)
    (n := n) (rn := rn) (δ_deg := rn + n) (k_min := rn + n + 1) (κn := κn) (ωn := ωn)
    one_ne_zero hz0 hz1 (by omega) hk_κ (by omega) le_rfl hmult hc hlaur xVec hxVec0
  rw [Finset.mem_Icc] at hp hk
  let u : Fin (h + 1) × Fin (κn + 1) := (⟨p, by omega⟩, ⟨k, by omega⟩)
  have hu_eq : ∑ i : Fin (a + h + 1),
      ((if rn + n + 1 ≤ u.2.val then
          ellAlgCoeff a h n rn u.1.val 1 0 c q z₀ u.2.val i.val
        else 0 : ℚ⟮z₀⟯) : ℂ) * x i = 0 := hx u
  have hscale_ne : (q : ℂ) ^ (rn + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
      ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hz0))
      (pow_ne_zero _ (sub_ne_zero.mpr hz1.symm)))
      (div_ne_zero (Nat.cast_ne_zero.mpr (deltaDenom_pos (a + h) (rn + n) k).ne')
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))))
  have hzero_tail : ∀ i₀, b < i₀ → i₀ ≤ a → ∀ j₀ ≤ n, c i₀ j₀ = 0 := fun i₀ hi₀ hia j₀ hjn ↦
    coeff_eq_zero_of_maxActiveRow_lt hi₀ hia hjn
  have hsum_split : (∑ i : Fin (a + h + 1),
      ((if rn + n + 1 ≤ u.2.val then
          ellAlgCoeff a h n rn u.1.val 1 0 c q z₀ u.2.val i.val
        else 0 : ℚ⟮z₀⟯) : ℂ) * x i) =
      ((q : ℂ) ^ (rn + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
        ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ))) *
        ∑ i : Fin (b + h + 1), evalShiftedQ a h n rn p 1 0 c k i.val z₀ * xVec i := by
    have hif : ∀ i : Fin (a + h + 1),
        ((if rn + n + 1 ≤ u.2.val then
            ellAlgCoeff a h n rn u.1.val 1 0 c q z₀ u.2.val i.val
          else 0 : ℚ⟮z₀⟯) : ℂ) * x i =
          ellCoeff a h n rn p 1 0 c q z₀ k i.val *
            (if hi : i.val < a + h + 1 then x ⟨i.val, hi⟩ else 0) := fun i ↦ by
      simp only [u, hk.1, ↓reduceIte, coe_ellAlgCoeff, i.isLt, ↓reduceDIte]
    rw [Finset.sum_congr rfl fun i _ ↦ hif i,
      Fin.sum_univ_eq_sum_range (fun i ↦ ellCoeff a h n rn p 1 0 c q z₀ k i *
        if hi : i < a + h + 1 then x ⟨i, hi⟩ else 0) (a + h + 1)]
    have hsub : ∑ i ∈ Finset.range (a + h + 1),
        ellCoeff a h n rn p 1 0 c q z₀ k i * (if hi : i < a + h + 1 then x ⟨i, hi⟩ else 0) =
        ∑ i ∈ Finset.range (b + h + 1), ellCoeff a h n rn p 1 0 c q z₀ k i *
          (if hi : i < b + h + 1 then x ⟨i, by omega⟩ else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
        (fun i hi ↦ ?_) fun i hi ↦ ?_
      · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        rw [ellCoeff_eq_zero_of_gt_add a h b n rn p 1 0 c hzero_tail q z₀ k (by omega),
          zero_mul]
      · rw [Finset.mem_range] at hi
        simp [hi, show i < a + h + 1 by omega]
    rw [hsub, ← Fin.sum_univ_eq_sum_range (fun i ↦ ellCoeff a h n rn p 1 0 c q z₀ k i *
        (if hi : i < b + h + 1 then x ⟨i, by omega⟩ else 0)) (b + h + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceDIte, xVec]; rw [ellCoeff_def, polyQ_eq_evalShiftedQ]; ring
  rw [hsum_split] at hu_eq
  exact hsum_ne ((mul_eq_zero.mp hu_eq).resolve_left hscale_ne)

/-- Asymptotic lower bound on the `ℚ(z)`-dimension of `Span_{ℚ(z)}(polylogValSet z (13946 * m))`
along multiples `a = 10000 * m`, `h = 3946 * m` for fixed algebraic `z` with `‖z‖ ≤ 1` and
`z ∉ {0, 1}`. -/
theorem dim_polylog_ge_of_multiple_of_10000 {z : ℂ} (hz_alg : IsAlgebraic ℚ z)
    (hz_norm : ‖z‖ ≤ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      ((archDegree ℚ⟮z⟯ : ℝ) / (Module.finrank ℚ ℚ⟮z⟯ : ℝ)) *
        ((26002 / 100000 : ℝ) *
          Real.sqrt (((13946 * m : ℕ) : ℝ) / Real.log ((13946 * m : ℕ) : ℝ))) ≤
        (Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z (13946 * m))) : ℝ) := by
  let z₀ : ℂ := z⁻¹
  have hz₀_norm : 1 ≤ ‖z₀‖ := by
    rw [show z₀ = z⁻¹ from rfl, norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr hz_norm
  have hz₀_ne0 : z₀ ≠ 0 := inv_ne_zero hz0
  have hz₀_ne1 : z₀ ≠ 1 := fun h ↦ hz1 (by simpa [z₀] using congrArg Inv.inv h)
  obtain ⟨hz₀_alg, q, hq1, hqz⟩ := exists_natDenominator_inv hz_alg
  have : FiniteDimensional ℚ ℚ⟮z₀⟯ :=
    IntermediateField.adjoin.finiteDimensional hz₀_alg.isIntegral
  obtain ⟨m₀, hm₀, hgood⟩ := polylog_params_eventually_good hz₀_norm hz₀_ne1 hq1
  refine ⟨m₀, hm₀, fun m hm ↦ ?_⟩
  obtain ⟨hωΩ, hΩa_real, hbase1, hα_lt_1, hβ1, hdim_num⟩ := hgood m hm
  let a : ℕ := 10000 * m; let h : ℕ := 3946 * m
  let r : ℚ := 53 / 10; let κ : ℚ := 88343 / 10000; let ω : ℚ := 98343 / 10000
  let Ω : ℚ := polylogOmega m
  let χ : ℝ := chiConst a (ω : ℝ) (Ω : ℝ) (r : ℝ)
  let α₁ : ℝ := alphaOneConst a χ (r : ℝ) (Ω : ℝ) (κ : ℝ) q z₀
  let β₁ : ℝ := betaConst a χ (r : ℝ) (κ : ℝ) q z₀
  have ha1 : 1 ≤ a := by dsimp only [a]; have := hm₀.trans hm; omega
  have hh_le_a : h ≤ a := by dsimp only [a, h]; omega
  have hω1 : 1 ≤ ω := by norm_num [ω]
  have hr1 : 1 ≤ r := by norm_num [r]
  have hΩa : Ω < (a : ℚ) := by exact_mod_cast hΩa_real
  have hκr : r + 1 < κ := by norm_num [r, κ]
  have hslope : ((h : ℚ) + 1) * (κ - r - 1) + ω > (a : ℚ) := by
    rw [gt_iff_lt, ← sub_pos, show ((h : ℚ) + 1) * (κ - r - 1) + ω - (a : ℚ) =
      (3478 * (m : ℚ) + 123686) / 10000 by dsimp only [a, h, r, κ, ω]; push_cast; ring]
    positivity
  have hχ1 : 1 ≤ χ := (one_lt_chiConst (by norm_num [ω] : (1 : ℝ) ≤ ω)
    (by exact_mod_cast hωΩ.trans_lt hΩa) (by norm_num [r] : (1 : ℝ) ≤ r)).le
  have hα₀ : 0 < α₁ := alphaOneConst_pos a (zero_lt_one.trans_le hχ1) (by norm_num [r])
    (Ω : ℝ) (κ : ℝ) hq1 hz₀_ne0 hz₀_ne1
  let Nset : Set ℕ := {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1}
  have hNinf : Nset.Infinite := admissible_kappa_set_infinite ω Ω r κ
  let θ : Fin (a + h + 1) → ℂ := fun i ↦
    if i.val = 0 then 1 else TauCeti.Polylog.polylog (i.val : ℤ) z
  have hθ0 : θ 0 ≠ 0 := by simp [θ]
  let I : ℕ → Type := fun n ↦ Fin (h + 1) × Fin (ratScaleNat κ n + 1)
  let L : ∀ n, I n → Fin (a + h + 1) → ℚ⟮z₀⟯ := fun n u i ↦
    if ratScaleNat r n + n + 1 ≤ u.2.val then
      ellAlgCoeff a h n (ratScaleNat r n) u.1.val 1 0
        (siegelCoeff a ω Ω r n) q z₀ u.2.val i.val
    else 0
  have hint : ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset, ∀ u i, IsIntegral ℤ (L n u i) :=
    Filter.Eventually.of_forall fun n u i ↦ by
      dsimp only [L]; split_ifs with hle
      · exact isIntegral_ellAlgCoeff a h n (ratScaleNat r n) u.1.val 1 0 _ q hz₀_ne0 hz₀_ne1
          hqz (by omega) i.val
      · exact isIntegral_zero
  have hcol0 := row_zero_indep_of_shiftedQ hr1 hω1 hωΩ hΩa hκr hslope hq1 hz₀_ne0 hz₀_ne1
  have hsub_adm : Filter.atTop ⊓ Filter.principal Nset ≤
      Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n} :=
    inf_le_inf_left _ (Filter.principal_mono.mpr fun _ hn ↦ hn.1)
  have h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(siegelCoeff a ω Ω r n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)) := fun ε' hε' ↦
    (siegelCoeff_abs_eventually_le hω1 hωΩ hΩa hr1 hε').filter_mono hsub_adm
  have h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ d < ratScaleNat Ω n, |(laurentCoeff a n (siegelCoeff a ω Ω r n) d : ℝ)| ≤
        (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
          χ ^ ((1 + ε') * (n : ℝ)) := fun ε' hε' ↦
    (siegelCoeff_laurentCoeff_eventually_le hω1 hωΩ hΩa hr1 hε').filter_mono hsub_adm
  have hrn : ∀ n ∈ Nset, (ratScaleNat r n : ℝ) = (r : ℝ) * (n : ℝ) := fun n hn ↦
    cast_ratScaleNat_real (by norm_num [r]) (isAdmissibleStep_iff.mp hn.1).1
  have hωn : ∀ n ∈ Nset, (ratScaleNat ω n : ℝ) = (ω : ℝ) * (n : ℝ) := fun n hn ↦
    cast_ratScaleNat_real (by norm_num [ω]) (isAdmissibleStep_iff.mp hn.1).2.1
  have hΩn : ∀ n ∈ Nset, (ratScaleNat Ω n : ℝ) = (Ω : ℝ) * (n : ℝ) := fun n hn ↦
    cast_ratScaleNat_real (zero_le_one.trans (hω1.trans hωΩ)) (isAdmissibleStep_iff.mp hn.1).2.2
  have hhouse_ev := house_ellCoeff_eventually_le ha1 hh_le_a (α₀ := 1) (α₁ := 0) (by norm_num)
    (r := (r : ℝ)) (κ := (κ : ℝ)) hχ1 (by norm_num [r]) (by norm_num [r, κ]) hq1
    hz₀_alg hz₀_ne0 hz₀_ne1 hrn h_c_bound
  have hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u i, TauCeti.house ((L n u i : ℚ⟮z₀⟯) : ℂ) ≤ β₁ ^ ((1 + ε) * n) := fun ε hε ↦ by
    filter_upwards [hhouse_ev ε hε, Filter.mem_inf_of_right (Filter.mem_principal_self Nset)]
    intro n hn hnN u i
    dsimp only [L]; split_ifs with hle
    · rw [coe_ellAlgCoeff]
      have hk_le : (u.2.val : ℝ) ≤ (κ : ℝ) * (n : ℝ) := by
        rw [← cast_ratScaleNat_real (by norm_num [κ]) hnN.2]
        exact_mod_cast Nat.lt_succ_iff.mp u.2.isLt
      exact hn u.1.val (Nat.lt_succ_iff.mp u.1.isLt) i.val (Nat.lt_succ_iff.mp i.isLt)
        u.2.val (by omega) hk_le
    · rw [IntermediateField.coe_zero, TauCeti.house_zero]
      exact Real.rpow_nonneg (zero_lt_one.trans hβ1).le _
  have hform_ev := polylog_linear_form_eventually_le ha1 hh_le_a hχ1 (by norm_num [r])
    (by norm_num [r, κ]) (by norm_num [κ, ω]) (by exact_mod_cast hωΩ) hΩa_real hq1 hz₀_norm
    hz₀_ne1 hbase1 hα_lt_1 hrn hωn hΩn (fun n hn d hd1 hdlt ↦
      siegelCoeff_laurentCoeff_eq_zero hω1 hωΩ hΩa hr1 hn.1 d hd1 hdlt)
    h_c_bound h_A_bound
  have hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop ⊓ Filter.principal Nset,
      ∀ u : I n, ‖∑ i : Fin (a + h + 1), ((L n u i : ℚ⟮z₀⟯) : ℂ) * θ i‖ ≤ α₁ ^ ((1 - ε) * n) := by
    intro ε hε
    filter_upwards [hform_ev ε hε, Filter.mem_inf_of_right (Filter.mem_principal_self Nset)]
    intro n hn hnN u
    by_cases hle : ratScaleNat r n + n + 1 ≤ u.2.val
    · have hk_le : (u.2.val : ℝ) ≤ (κ : ℝ) * (n : ℝ) := by
        rw [← cast_ratScaleNat_real (by norm_num [κ]) hnN.2]
        exact_mod_cast Nat.lt_succ_iff.mp u.2.isLt
      let ec : ℕ → ℂ := ellCoeff a h n (ratScaleNat r n) u.1.val 1 0
        (siegelCoeff a ω Ω r n) q z₀ u.2.val
      have hlin := linear_form_polylog_eq a h n (ratScaleNat r n) u.1.val
        (siegelCoeff a ω Ω r n) q (Nat.lt_succ_iff.mp u.1.isLt) hle hz₀_norm hz₀_ne1
      have hsum_eq : (∑ i : Fin (a + h + 1), ((L n u i : ℚ⟮z₀⟯) : ℂ) * θ i) =
          ec 0 + ∑ i ∈ Finset.Icc 1 (a + h), ec i * TauCeti.Polylog.polylog (i : ℤ) z₀⁻¹ := by
        rw [Fin.sum_univ_succ]
        have h0 : ((L n u 0 : ℚ⟮z₀⟯) : ℂ) * θ 0 = ec 0 := by
          simp only [L, θ, ec, hle, ↓reduceIte, coe_ellAlgCoeff, Fin.val_zero, mul_one]
        rw [h0]; congr 1
        have hsucc : ∑ i : Fin (a + h), ((L n u i.succ : ℚ⟮z₀⟯) : ℂ) * θ i.succ =
            ∑ i ∈ Finset.range (a + h),
              ec (i + 1) * TauCeti.Polylog.polylog ((i + 1 : ℕ) : ℤ) z₀⁻¹ := by
          rw [Finset.sum_congr rfl fun i _ ↦ ?_]
          · exact Fin.sum_univ_eq_sum_range (fun i ↦
              ec (i + 1) * TauCeti.Polylog.polylog ((i + 1 : ℕ) : ℤ) z₀⁻¹) (a + h)
          · simp only [L, θ, ec, hle, ↓reduceIte, coe_ellAlgCoeff, Fin.val_succ,
              Nat.succ_ne_zero, z₀, inv_inv]
        rw [hsucc]
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ _ _ heq ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
            by have := Finset.mem_Icc.mp hj; omega⟩)
          fun _ _ ↦ rfl
      rw [hsum_eq]; dsimp only [ec] at *; rw [← hlin]
      exact hn u.1.val (Nat.lt_succ_iff.mp u.1.isLt) u.2.val hle hk_le
    · have hsum0 : (∑ i : Fin (a + h + 1), ((L n u i : ℚ⟮z₀⟯) : ℂ) * θ i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp only [L, hle, ↓reduceIte, IntermediateField.coe_zero, zero_mul]
      rw [hsum0, norm_zero]
      exact Real.rpow_nonneg hα₀.le _
  have hcrit := siegel_linear_independence_criterion_of_row_zero_indep_exp hθ0 hα₀ hα_lt_1 hβ1
    hNinf hint hcol0 hhouse hform
  rw [show (ℚ⟮z₀⟯ : IntermediateField ℚ ℂ) = ℚ⟮z⟯ from adjoin_inv_eq z] at hcrit
  have hrange : Set.range θ ⊆ polylogValSet z (a + h) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi0 : i.val = 0
    · simp only [θ, hi0, ↓reduceIte]; exact one_mem_polylogValSet z (a + h)
    · simp only [θ, hi0, ↓reduceIte]
      exact polylog_mem_polylogValSet z (Nat.pos_of_ne_zero hi0) (Nat.lt_succ_iff.mp i.isLt)
  have : Module.Finite ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z (a + h))) :=
    FiniteDimensional.span_of_finite ℚ⟮z⟯ (finite_polylogValSet z (a + h))
  have hfin_mono : Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (Set.range θ)) ≤
      Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z (a + h))) :=
    Submodule.finrank_mono (Submodule.span_mono hrange)
  have harch_nn : 0 ≤ (archDegree ℚ⟮z⟯ : ℝ) / (Module.finrank ℚ ℚ⟮z⟯ : ℝ) := by positivity
  rw [show 13946 * m = a + h by dsimp only [a, h]; omega]
  exact (mul_le_mul_of_nonneg_left hdim_num harch_nn).trans
    (hcrit.trans (by exact_mod_cast hfin_mono))

end MultipleOf10000

/-! ### Part 4: Main Polylogarithm Dimension Lower Bounds -/

section MainTheorems

private lemma polylog_dim_interp {z : ℂ} (hz_alg : IsAlgebraic ℚ z) (hz_norm : ‖z‖ ≤ 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ((archDegree ℚ⟮z⟯ : ℝ) * (26 / 100 : ℝ) / (Module.finrank ℚ ℚ⟮z⟯ : ℝ)) *
        (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
        (Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z s)) : ℝ) := by
  obtain ⟨m₀, hm₀, hm_bound⟩ := dim_polylog_ge_of_multiple_of_10000 hz_alg hz_norm hz0 hz1
  refine ⟨13946 * max m₀ 10000, fun s hs ↦ ?_⟩
  let m : ℕ := s / 13946
  have hm_ge : max m₀ 10000 ≤ m := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hm10000 : 10000 ≤ m := (le_max_right _ _).trans hm_ge
  have hmul_le : 13946 * m ≤ s := Nat.mul_div_le s 13946
  have hs_lt : s < 13946 * (m + 1) := by
    have := Nat.mod_lt s (by norm_num : 0 < 13946); have := Nat.div_add_mod s 13946; omega
  have hm_pos : (0 : ℝ) < (13946 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 13946 * m)
  have hlog_m_pos : 0 < Real.log ((13946 * m : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 13946 * m))
  have hlog_le : Real.log ((13946 * m : ℕ) : ℝ) ≤ Real.log (s : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast hmul_le)
  have hlog_s_pos : 0 < Real.log (s : ℝ) := hlog_m_pos.trans_le hlog_le
  have hs_le_mul : (s : ℝ) ≤ (10001 / 10000 : ℝ) * ((13946 * m : ℕ) : ℝ) := by
    have hs1 : (s : ℝ) ≤ (13946 * (m + 1) : ℕ) := by exact_mod_cast hs_lt.le
    have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10000
    push_cast at hs1 ⊢; linarith
  have hsqrt_le : (26 / 100 : ℝ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
      (26002 / 100000 : ℝ) *
        Real.sqrt (((13946 * m : ℕ) : ℝ) / Real.log ((13946 * m : ℕ) : ℝ)) := by
    rw [← Real.sqrt_div (Nat.cast_nonneg s)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg s) hlog_s_pos.le),
      Real.sq_sqrt (div_nonneg hm_pos.le hlog_m_pos.le)]
    have hdiv_le : (s : ℝ) / Real.log (s : ℝ) ≤
        (10001 / 10000 : ℝ) * (((13946 * m : ℕ) : ℝ) / Real.log ((13946 * m : ℕ) : ℝ)) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg s) hlog_m_pos hlog_le).trans
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs_le_mul hlog_m_pos.le)
    exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hm_pos.le hlog_m_pos.le)
  have : Module.Finite ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z s)) :=
    FiniteDimensional.span_of_finite ℚ⟮z⟯ (finite_polylogValSet z s)
  have hfin_mono : (Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z (13946 * m))) : ℝ) ≤
      (Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z s)) : ℝ) := by
    exact_mod_cast Submodule.finrank_mono (Submodule.span_mono (polylogValSet_mono z hmul_le))
  rw [show (archDegree ℚ⟮z⟯ : ℝ) * (26 / 100 : ℝ) / (Module.finrank ℚ ℚ⟮z⟯ : ℝ) *
      (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) =
    ((archDegree ℚ⟮z⟯ : ℝ) / (Module.finrank ℚ ℚ⟮z⟯ : ℝ)) *
      ((26 / 100 : ℝ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))) by ring]
  exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans
    ((hm_bound m ((le_max_left _ _).trans hm_ge)).trans hfin_mono)

/-- For every fixed algebraic `z : ℂ` with `‖z‖ ≤ 1`, `z ≠ 0`, and `z ≠ 1`, there exists `s₀`
such that for all `s ≥ s₀`, the `ℚ(z)`-dimension of the span of `1` and `Li_1(z), ..., Li_s(z)`
is at least `(0.26 / [ℚ(z) : ℚ]) * √s / √(log s)`. -/
theorem theorem_two_polylogs {z : ℂ} (hz_alg : IsAlgebraic ℚ z) (hz_norm : ‖z‖ ≤ 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ((26 / 100 : ℝ) / (Module.finrank ℚ ℚ⟮z⟯ : ℝ)) *
        (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
        (Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z s)) : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := polylog_dim_interp hz_alg hz_norm hz0 hz1
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have harch1 : (1 : ℝ) ≤ (archDegree ℚ⟮z⟯ : ℝ) := by exact_mod_cast one_le_archDegree ℚ⟮z⟯
  exact (le_mul_of_one_le_left (by positivity) harch1).trans
    ((le_of_eq (by ring)).trans (hs₀ s hs))

/-- When `z : ℂ` is additionally non-real (`z.im ≠ 0`), the local archimedean degree of `ℚ(z)` is
`2`, doubling the constant in the asymptotic lower bound to `0.52 / [ℚ(z) : ℚ]`. -/
theorem remark_four_nonreal_polylogs {z : ℂ} (hz_alg : IsAlgebraic ℚ z) (hz_norm : ‖z‖ ≤ 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz_im : z.im ≠ 0) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ((52 / 100 : ℝ) / (Module.finrank ℚ ℚ⟮z⟯ : ℝ)) *
        (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
        (Module.finrank ℚ⟮z⟯ (Submodule.span ℚ⟮z⟯ (polylogValSet z s)) : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := polylog_dim_interp hz_alg hz_norm hz0 hz1
  have harch2 : archDegree ℚ⟮z⟯ = 2 :=
    (archDegree_eq_two_iff ℚ⟮z⟯).mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩, hz_im⟩
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hbd := hs₀ s hs; rw [harch2, Nat.cast_ofNat] at hbd
  simpa only [show (2 : ℝ) * (26 / 100 : ℝ) = (52 / 100 : ℝ) by norm_num] using hbd

end MainTheorems

/-! ### Part 5: Counterexample to Choosing `a` Uniformly Over `z` -/

section UniformCounterexample

private lemma zM_props {M : ℕ} (hM : 1 ≤ M) :
    let zM : ℂ := (M : ℂ) / ((M : ℂ) + 1)
    IsAlgebraic ℚ zM ∧ ‖zM‖ ≤ 1 ∧ zM ≠ 0 ∧ zM ≠ 1 ∧
      IsIntegral ℤ ((M : ℂ) * zM⁻¹) ∧
      ∀ q' : ℕ, 1 ≤ q' → IsIntegral ℤ ((q' : ℂ) * zM⁻¹) → M ≤ q' := by
  intro zM
  have hM0_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM0_C : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1_C : (M : ℂ) + 1 ≠ 0 := by
    rw [show (M : ℂ) + 1 = ((M + 1 : ℕ) : ℂ) by push_cast; rfl]
    exact Nat.cast_ne_zero.mpr (by omega)
  have halg : IsAlgebraic ℚ zM := by
    rw [show zM = (algebraMap ℚ ℂ) ((M : ℚ) / ((M : ℚ) + 1)) by dsimp only [zM]; simp]
    exact (isAlgebraic_algebraMap _).algebraMap
  have hnorm : ‖zM‖ ≤ 1 := by
    rw [show zM = (((M : ℝ) / ((M : ℝ) + 1) : ℝ) : ℂ) by dsimp only [zM]; push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hz1 : zM ≠ 1 := fun heq ↦ by
    dsimp only [zM] at heq; have hmul := (div_eq_one_iff_eq hM1_C).mp heq; simp at hmul
  have hzinv : zM⁻¹ = ((M : ℂ) + 1) / (M : ℂ) := inv_div _ _
  have hint_M : IsIntegral ℤ ((M : ℂ) * zM⁻¹) := by
    rw [hzinv, mul_div_cancel₀ _ hM0_C]; exact (isIntegral_natCast M).add isIntegral_one
  refine ⟨halg, hnorm, div_ne_zero hM0_C hM1_C, hz1, hint_M, fun q' hq' hq'_int ↦ ?_⟩
  let rQ : ℚ := (q' : ℚ) * (((M : ℚ) + 1) / (M : ℚ))
  have hrQ_int : IsIntegral ℤ rQ := by
    have hrQ_cast : (algebraMap ℚ ℂ) rQ = (q' : ℂ) * zM⁻¹ := by
      rw [hzinv]; dsimp only [rQ]; simp
    rw [← hrQ_cast] at hq'_int
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp hq'_int
  obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hrQ_int
  have hk_eq : (k : ℚ) = rQ := by simpa using hk
  have hk_nonneg : 0 ≤ k := by
    have hq'0 : (0 : ℚ) < q' := by exact_mod_cast hq'
    have hM0_Q : (0 : ℚ) < M := by exact_mod_cast hM
    exact_mod_cast hk_eq.symm ▸ (by dsimp only [rQ]; positivity : 0 < rQ).le
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = (t : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk_nonneg).symm⟩
  have hnat_eq : q' * (M + 1) = M * t := by
    have hq_eq : (q' : ℚ) * ((M : ℚ) + 1) = (M : ℚ) * (t : ℚ) := by
      have h1 := congrArg (· * (M : ℚ)) hk_eq
      dsimp only [rQ] at h1
      field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)] at h1; push_cast at h1; linarith
    exact_mod_cast hq_eq
  exact Nat.le_of_dvd hq' ((Nat.coprime_self_add_right.mpr
    (Nat.coprime_one_right M)).dvd_of_dvd_mul_right ⟨t, hnat_eq⟩)

private lemma one_lt_026_sqrt_div_log {s : ℕ} (hs : 100 ≤ s) :
    1 < (26 / 100 : ℝ) * Real.sqrt ((s : ℝ) / Real.log (s : ℝ)) := by
  have hsR : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hlog100 : Real.log (100 : ℝ) < 461 / 100 := by
    rw [show (100 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog_s : Real.log (s : ℝ) < (169 / 2500 : ℝ) * (s : ℝ) := by
    rw [show Real.log (s : ℝ) = Real.log 100 + Real.log ((s : ℝ) / 100) by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (s : ℝ) / 100)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [one_pow, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hlog_pos.le),
    mul_div_assoc', lt_div_iff₀ hlog_pos]
  nlinarith

/-- Counterexample showing that the truncation parameter `a` cannot be chosen uniformly across
all algebraic `z` with `‖z‖ ≤ 1`, `z ≠ 0`, `z ≠ 1`: along the rational sequence
`z_M = M / (M + 1)`, every valid clearing denominator `q'` satisfies `M ≤ q'`, so for any fixed
`a`, `h`, `χ > 0`, `r > 0`, `Ω`, and `κ > 0`, sufficiently large `M` forces
`1 ≤ alphaOneConst a χ r Ω κ q' z_M⁻¹`, `1 < betaConst a χ r κ q' z_M⁻¹`, and
`1 - Real.log α₁ / Real.log β₁ ≤ 1`, refuting both `α₁ < 1` and the
`0.26 * √((a + h) / log(a + h))` lower bound whenever `100 ≤ a`. -/
theorem section_4_7_uniform_a_counterexample (a h : ℕ)
    {χ r Ω κ : ℝ} (hχ : 0 < χ) (hr : 0 < r) (hκ : 0 < κ) :
    let zOf : ℕ → ℂ := fun M ↦ (M : ℂ) / ((M : ℂ) + 1)
    (∀ M : ℕ, 1 ≤ M →
      IsAlgebraic ℚ (zOf M) ∧ ‖zOf M‖ ≤ 1 ∧ zOf M ≠ 0 ∧ zOf M ≠ 1 ∧
      IsIntegral ℤ ((M : ℂ) * (zOf M)⁻¹) ∧
      ∀ q' : ℕ, 1 ≤ q' → IsIntegral ℤ ((q' : ℂ) * (zOf M)⁻¹) → M ≤ q') ∧
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ q' : ℕ, 1 ≤ q' → IsIntegral ℤ ((q' : ℂ) * (zOf M)⁻¹) →
        1 ≤ alphaOneConst a χ r Ω κ q' (zOf M)⁻¹ ∧
        1 < betaConst a χ r κ q' (zOf M)⁻¹ ∧
        1 - Real.log (alphaOneConst a χ r Ω κ q' (zOf M)⁻¹) /
            Real.log (betaConst a χ r κ q' (zOf M)⁻¹) ≤ 1 ∧
        (100 ≤ a →
          ¬ ((26 / 100 : ℝ) *
              Real.sqrt (((a + h : ℕ) : ℝ) / Real.log ((a + h : ℕ) : ℝ)) ≤
            1 - Real.log (alphaOneConst a χ r Ω κ q' (zOf M)⁻¹) /
              Real.log (betaConst a χ r κ q' (zOf M)⁻¹))) := by
  intro zOf
  refine ⟨fun M hM ↦ zM_props hM, ?_⟩
  let C : ℝ := χ * r ^ (-Ω)
  have hC_pos : 0 < C := by positivity
  obtain ⟨M, hM_ge⟩ := exists_nat_gt (max 1 (max C⁻¹ (2 / χ)))
  have hM1 : 1 ≤ M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM_ge).le
  refine ⟨M, hM1, fun q' hq' hq'_int ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hmin⟩ := zM_props hM1
  have hM_R1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hq'_R : (M : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hmin q' hq' hq'_int
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hz0_eq : (zOf M)⁻¹ = ((M : ℂ) + 1) / (M : ℂ) := inv_div _ _
  have h1z_eq : 1 - (zOf M)⁻¹ = (-1 : ℂ) / (M : ℂ) := by
    rw [hz0_eq]; field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]; ring
  have hnorm_prod : ‖(zOf M)⁻¹ * (1 - (zOf M)⁻¹)‖ = ((M : ℝ) + 1) / (M : ℝ) ^ 2 := by
    rw [norm_mul, h1z_eq, hz0_eq, norm_div, norm_div, norm_neg, norm_one,
      show (M : ℂ) + 1 = ((M + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast, Complex.norm_natCast]
    push_cast; ring
  have hq_norm_ge1 : 1 ≤ (q' : ℝ) * ‖(zOf M)⁻¹ * (1 - (zOf M)⁻¹)‖ := by
    rw [hnorm_prod]
    calc (1 : ℝ) ≤ ((M : ℝ) + 1) / (M : ℝ) := (one_le_div hM_pos).mpr (by linarith)
      _ = (M : ℝ) * (((M : ℝ) + 1) / (M : ℝ) ^ 2) := by field_simp [hM_pos.ne']
      _ ≤ (q' : ℝ) * (((M : ℝ) + 1) / (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hq'_R (by positivity)
  have hB_ge1 :
      1 ≤ Real.exp 4 * (2 * (a : ℝ) + 1) * (q' : ℝ) * ‖(zOf M)⁻¹ * (1 - (zOf M)⁻¹)‖ := by
    have h42a : 1 ≤ Real.exp 4 * (2 * (a : ℝ) + 1) := one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by norm_num)) (by linarith [Nat.cast_nonneg (α := ℝ) a])
    exact (one_mul (1 : ℝ)).symm.trans_le
      ((mul_le_mul h42a hq_norm_ge1 zero_le_one (by positivity)).trans_eq (by ring))
  have hqr_ge : (M : ℝ) ≤ (q' : ℝ) ^ (r + 1) :=
    (by simpa using hq'_R : (M : ℝ) ≤ (q' : ℝ) ^ (1 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le (hM_R1.trans hq'_R) (by linarith))
  have hC_inv : C⁻¹ ≤ (M : ℝ) :=
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM_ge).le
  have hα_ge1 : 1 ≤ alphaOneConst a χ r Ω κ q' (zOf M)⁻¹ := by
    rw [alphaOneConst_def]
    exact (mul_inv_cancel₀ hC_pos.ne').symm.trans_le
      ((mul_le_mul_of_nonneg_left (hC_inv.trans hqr_ge) hC_pos.le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hB_ge1 hκ.le)))
  let H_M : ℝ := max 1 (max (TauCeti.house (zOf M)⁻¹) (TauCeti.house (1 - (zOf M)⁻¹)))
  have hβ_gt1 : 1 < betaConst a χ r κ q' (zOf M)⁻¹ := by
    rw [betaConst_def]
    have h8_ge1 : 1 ≤ (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ := Real.one_le_rpow
      (by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_nonneg (α := ℝ) a])
      hκ.le
    have h1 : (M : ℝ) ≤ (q' : ℝ) * H_M :=
      hq'_R.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    have hqH_ge : (M : ℝ) ≤ ((q' : ℝ) * H_M) ^ (κ + r + 1) :=
      (by simpa using h1 : (M : ℝ) ≤ ((q' : ℝ) * H_M) ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le (hM_R1.trans h1) (by linarith))
    have hχM : 2 < χ * (M : ℝ) := ((div_lt_iff₀ hχ).mp
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM_ge)).trans_eq
        (mul_comm _ _)
    calc (1 : ℝ) < 2 := by norm_num
      _ < χ * (M : ℝ) := hχM
      _ ≤ χ * (8 * Real.exp 3 * (2 * (a : ℝ) + 1)) ^ κ * ((q' : ℝ) * H_M) ^ (κ + r + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hM_pos.le h8_ge1).trans
            (mul_le_mul_of_nonneg_left hqH_ge (by positivity))) hχ.le
  have hratio_le : 1 - Real.log (alphaOneConst a χ r Ω κ q' (zOf M)⁻¹) /
      Real.log (betaConst a χ r κ q' (zOf M)⁻¹) ≤ 1 := by
    linarith [div_nonneg (Real.log_nonneg hα_ge1) (Real.log_pos hβ_gt1).le]
  refine ⟨hα_ge1, hβ_gt1, hratio_le, fun ha100 hcontra ↦ ?_⟩
  linarith [one_lt_026_sqrt_div_log (by omega : 100 ≤ a + h)]

end UniformCounterexample

end Papers.arxiv_2109_10136
