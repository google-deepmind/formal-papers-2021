module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2109_10136.LogFormalSolutions

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Multiplicity Estimate Application and Necessity of the Slope Inequality

Formalizes Section 4.5 of Stéphane Fischler, *Linear independence of odd zeta values using Siegel's
lemma* (`arXiv:2109.10136v3`, `siegel_arxiv_v3.tex`): Proposition 3 and
Remark 2 (parameter-necessity remark) for linear forms in polylogarithms and odd zeta values under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_10136.exists_nonzero_shiftedQ_form_of_ne_zero`,
  `Papers.arxiv_2109_10136.proposition_three_odd_zeta`,
  `Papers.arxiv_2109_10136.proposition_three_polylog`:
  multiplicity engine ruling out left-kernel vectors with `x₀ ≠ 0` and asymptotic applications
  for odd zeta values and polylogarithms (Proposition 3).
* `Papers.arxiv_2109_10136.exists_rank_submatrix_and_cofactor_of_row_zero_indep`,
  `Papers.arxiv_2109_10136.exists_cofactor_annihilating_pos_rows`,
  `Papers.arxiv_2109_10136.exists_invertible_scaled_shiftedQ_rowSubmatrix`:
  rank-`m` submatrix and cofactor extraction from row-0 independence.
* `Papers.arxiv_2109_10136.remark_one_necessity_of_inequality`: homogeneous linear-algebra proof
  of necessity when `(h + 1)(κ - 2r) + ω < a` (Remark 2 in `siegel_arxiv_v3.tex`).

## Source correspondence

* `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Section 4.5, Proposition 3
  lines 1474–1480, Remark 2 lines 1505–1508, and proof lines 1512–1735).

## Formalization notes

None.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries Matrix

namespace Papers.arxiv_2109_10136

private lemma eval_taylor_X_pow_coeff {z₀ : ℂ} (k : ℕ) :
    ((Polynomial.X - Polynomial.C z₀) ^ k).taylor z₀ = Polynomial.X ^ k := by
  change Polynomial.taylorAlgHom z₀ _ = _
  rw [map_pow, map_sub, Polynomial.taylorAlgHom_apply, Polynomial.taylor_X,
    Polynomial.taylorAlgHom_apply, Polynomial.taylor_C]; ring

private lemma hg_deriv_eq {α₀ α₁ : ℤ} {z₀ : ℂ} (hz₀0 : z₀ ≠ 0) {r01PS : PowerSeries ℂ}
    (hr01_eq : laurentAtFinite z₀ (ratR01 α₀ α₁) = HahnSeries.ofPowerSeries ℤ ℂ r01PS)
    (xNat : ℕ → ℂ) :
    let g := gSolPS z₀ hz₀0 r01PS xNat
    logDeriv (ofPowerSeriesLog (g 0)) = 0 ∧
    logDeriv (ofPowerSeriesLog (g 1)) =
      Polynomial.C (laurentAtFinite z₀ (ratR01 α₀ α₁)) * ofPowerSeriesLog (g 0) ∧
    ∀ i, 2 ≤ i → logDeriv (ofPowerSeriesLog (g i)) =
      Polynomial.C (laurentAtFinite z₀ (-1 / RatFunc.X)) * ofPowerSeriesLog (g (i - 1)) := by
  dsimp only; refine ⟨?_, ?_, fun i hi2 ↦ ?_⟩
  · rw [gSolPS_zero, map_one, logDeriv_one_ll]
  · rw [gSolPS_zero, gSolPS_one, map_one, mul_one, logDeriv_ofPowerSeriesLog,
      derivative_psIntegral, ofPowerSeriesLog_apply, hr01_eq]
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, gSolPS_succ_succ, logDeriv_ofPowerSeriesLog,
      derivative_psIntegral, map_mul, ← logDeriv_ofPowerSeriesLog, logDeriv_negLogAt]

private lemma coeff_sp_zero {b h n rn k_min κn : ℕ} (hb1 : 1 ≤ b) {α₀ α₁ : ℤ} {z₀ : ℂ}
    (hz₀0 : z₀ ≠ 0) (hz₀1 : z₀ ≠ 1) {c : ℕ → ℕ → ℤ} {x' : Fin (b + h + 1) → ℂ} (hx'0 : x' 0 = 1)
    {r01PS : PowerSeries ℂ}
    (hr01_eq : laurentAtFinite z₀ (ratR01 α₀ α₁) = HahnSeries.ofPowerSeries ℤ ℂ r01PS)
    (hall' : ∀ p ≤ h, ∀ k ∈ Finset.Icc k_min κn,
      ∑ i : Fin (b + h + 1), evalShiftedQ b h n rn p α₀ α₁ c k i.val z₀ * x' i = 0)
    (p : ℕ) (hp : p ≤ h) (m : ℕ) (hm_ge : k_min - 1 ≤ m) (hm_lt : m < κn) :
    let xNat : ℕ → ℂ := fun i ↦ if hi : i < b + h + 1 then x' ⟨i, hi⟩ else 0
    let g := gSolPS z₀ hz₀0 r01PS xNat
    PowerSeries.coeff m (∑ i ∈ Finset.Icc 1 (b + h),
      (((initPoly (rn + n) (multShiftedCoeff b n rn p c) i).map (Rat.castHom ℂ)).taylor z₀ :
        PowerSeries ℂ) * g i) = 0 := by
  let N := b + h + 1; let xNat : ℕ → ℂ := fun i ↦ if hi : i < N then x' ⟨i, hi⟩ else 0
  let g := gSolPS z₀ hz₀0 r01PS xNat; let c_p := multShiftedCoeff b n rn p c
  let s_p := ∑ i ∈ Finset.Icc 1 (b + h),
    (((initPoly (rn + n) c_p i).map (Rat.castHom ℂ)).taylor z₀ : PowerSeries ℂ) * g i
  have hg_c : ∀ i, PowerSeries.constantCoeff (g i) = xNat i := fun i ↦ by
    rcases i with _ | _ | m'
    · rw [show g 0 = 1 from gSolPS_zero _ _ _ _, map_one]; simp [xNat, N, hx'0]
    · rw [show g 1 = psIntegral (xNat 1) r01PS from gSolPS_one _ _ _ _]
      exact constantCoeff_psIntegral _ _
    · rw [show g (m' + 2) = psIntegral (xNat (m' + 2)) _ from gSolPS_succ_succ _ _ _ _ _]
      exact constantCoeff_psIntegral _ _
  obtain ⟨hg_d0, hg_d1, hg_di⟩ := hg_deriv_eq hz₀0 hr01_eq xNat
  have hg_d1' : logDeriv (ofPowerSeriesLog (g 1)) = Polynomial.C (laurentAtFinite z₀
      ((RatFunc.C (α₁ : ℂ) * RatFunc.X + RatFunc.C (α₀ : ℂ)) /
        (RatFunc.X * (1 - RatFunc.X)))) * ofPowerSeriesLog (g 0) := ratR01_def α₀ α₁ ▸ hg_d1
  suffices hconst : PowerSeries.constantCoeff
      ((PowerSeries.derivative : PowerSeries ℂ → PowerSeries ℂ)^[m] s_p) = 0 by
    rw [constantCoeff_iterate_derivative] at hconst
    exact (mul_eq_zero.mp hconst).resolve_left (by exact_mod_cast Nat.factorial_ne_zero m)
  have hiter : ofPowerSeriesLog
      ((PowerSeries.derivative : PowerSeries ℂ → PowerSeries ℂ)^[m] s_p) =
      Polynomial.C (laurentAtFinite z₀ (ratDiffZero (b + h) (rn + n) α₀ α₁ c_p (m + 1))) *
        ofPowerSeriesLog (g 0) +
      ∑ i ∈ Finset.Icc 1 (b + h),
        Polynomial.C (laurentAtFinite z₀ (ratDiffPos (b + h) (rn + n) c_p (m + 1) i)) *
          ofPowerSeriesLog (g i) := by
    rw [← logDeriv_iterate_ofPowerSeriesLog]
    have hs0 : ofPowerSeriesLog s_p = ∑ i ∈ Finset.Icc 1 (b + h), Polynomial.C (laurentAtFinite z₀
        (algebraMap ℂ[X] (RatFunc ℂ) ((initPoly (rn + n) c_p i).map (Rat.castHom ℂ)))) *
        ofPowerSeriesLog (g i) := by
      dsimp only [s_p]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, laurentAtFinite_algebraMap, ofPowerSeriesLog_apply]
    rw [hs0]; exact logDeriv_iterate_sum_full (by omega) (rn + n) α₀ α₁ c_p z₀
      (fun i ↦ ofPowerSeriesLog (g i)) hg_d0 hg_d1' (fun i hi2 _ ↦ hg_di i hi2) (k := m + 1)
      (by omega)
  obtain ⟨q0, hq0_eq, hq0_c⟩ :=
    exists_ps_ratDiffZero (b + h) (rn + n) α₀ α₁ c_p (m + 1) hz₀0 hz₀1
  choose qi hqi_eq hqi_c using fun i ↦ exists_ps_ratDiffPos (b + h) (rn + n) c_p (m + 1) i hz₀0
  have hrhs : Polynomial.C
        (laurentAtFinite z₀ (ratDiffZero (b + h) (rn + n) α₀ α₁ c_p (m + 1))) *
        ofPowerSeriesLog (g 0) +
      (∑ i ∈ Finset.Icc 1 (b + h),
        Polynomial.C (laurentAtFinite z₀ (ratDiffPos (b + h) (rn + n) c_p (m + 1) i)) *
          ofPowerSeriesLog (g i)) =
      ofPowerSeriesLog (q0 * g 0 + ∑ i ∈ Finset.Icc 1 (b + h), qi i * g i) := by
    rw [map_add, map_mul, hq0_eq, ← ofPowerSeriesLog_apply, map_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hqi_eq i, ← ofPowerSeriesLog_apply]
  rw [ofPowerSeriesLog_injective (hiter.trans hrhs), map_add, map_mul, hq0_c, hg_c 0, map_sum]
  have hfin_range : (∑ i : Fin N, evalShiftedQ b h n rn p α₀ α₁ c (m + 1) i.val z₀ * x' i) =
      ∑ i ∈ Finset.range N, evalShiftedQ b h n rn p α₀ α₁ c (m + 1) i z₀ * xNat i := by
    symm; exact Finset.sum_bij (fun i hi ↦ (⟨i, Finset.mem_range.mp hi⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.ext rfl⟩)
      (fun i hi ↦ by simp [xNat, Finset.mem_range.mp hi])
  have hsum_fin : evalDiffZero (b + h) (rn + n) α₀ α₁ c_p (m + 1) z₀ * xNat 0 +
      (∑ i ∈ Finset.Icc 1 (b + h), PowerSeries.constantCoeff (qi i * g i)) =
      ∑ i : Fin N, evalShiftedQ b h n rn p α₀ α₁ c (m + 1) i.val z₀ * x' i := by
    rw [hfin_range, show Finset.range N = insert 0 (Finset.Icc 1 (b + h)) by
        ext u; simp [N]; omega, Finset.sum_insert (by simp), evalShiftedQ_zero]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_mul, hqi_c i, hg_c i,
      evalShiftedQ_pos b h n rn p α₀ α₁ c (m + 1) (Finset.mem_Icc.mp hi).1]
  rw [hsum_fin]; exact hall' p hp (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma z0_rem_li_and_sol {b h : ℕ} (hb1 : 1 ≤ b) {α₀ α₁ : ℤ} (hα₀ : α₀ ≠ 0)
    {z₀ : ℂ} (hz₀0 : z₀ ≠ 0) {r01PS : PowerSeries ℂ}
    (hr01_eq : laurentAtFinite z₀ (ratR01 α₀ α₁) = HahnSeries.ofPowerSeries ℤ ℂ r01PS)
    (xNat : ℕ → ℂ) (S_nat : ℕ → ℂ[X]) (hS_hb_ne : S_nat (b + h) ≠ 0) :
    let N := b + h + 1; let g := gSolPS z₀ hz₀0 r01PS xNat
    (∀ (q : Fin (h + 1)) (i : Fin N),
      logDeriv (ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val i.val)) =
        ∑ k : Fin N, Polynomial.C (laurentAtFinite z₀ (multSysMatrix h N α₀ α₁ i k)) *
          ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val k.val)) ∧
    LinearIndependent ℂ (fun q : Fin (h + 1) ↦ ∑ i : Fin N,
      Polynomial.C (laurentAtFinite z₀ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) *
        ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val i.val)) := by
  let N := b + h + 1; let g := gSolPS z₀ hz₀0 r01PS xNat; let A_sys := multSysMatrix h N α₀ α₁
  have hy_sol : ∀ (q : Fin (h + 1)) (i : Fin N),
      logDeriv (ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val i.val)) =
        ∑ k : Fin N, Polynomial.C (laurentAtFinite z₀ (A_sys i k)) *
          ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val k.val) := fun q i ↦ by
    rw [logDeriv_ofPowerSeriesLog, derivative_yZ0PS h z₀ hz₀0 r01PS xNat q.is_le i.val]
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · simp only [hi0, ↓reduceIte, map_zero]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [A_sys, multSysMatrix_apply, hi0]
    · have hkm : (⟨i.val - 1, by omega⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩ (fun k _ hne ↦ by
          have hk : k.val + 1 ≠ i.val := fun heq ↦ hne (Fin.ext (by dsimp; omega))
          simp [A_sys, multSysMatrix_apply, hk]) (fun hnot ↦ (hnot hkm).elim)]
      simp only [hi0, ↓reduceIte, A_sys, multSysMatrix_apply, show i.val - 1 + 1 = i.val by omega]
      split_ifs
      · rw [map_mul, ofPowerSeriesLog_apply, ← hr01_eq, show i.val - 1 = h by omega]
      · rw [map_mul, ← logDeriv_ofPowerSeriesLog, logDeriv_negLogAt]
  refine ⟨hy_sol, (linearIndependent_logLaurent_iff _).mpr fun lam hlam ↦ ?_⟩
  by_contra hnot; push Not at hnot
  let Qs := Finset.univ.filter fun q : Fin (h + 1) ↦ lam q ≠ 0
  have hQs : Qs.Nonempty :=
    let ⟨q, hq⟩ := hnot; ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  let q₀ := Qs.max' hQs
  have hlam0 : lam q₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Qs hQs)).2
  have hlam_gt : ∀ q : Fin (h + 1), q₀ < q → lam q = 0 := fun q hgt ↦ by
    by_contra hne
    exact not_le_of_gt hgt (Finset.le_max' Qs q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  let r_step : ℕ → RatFunc ℂ := fun m ↦ if m = h + 1 then ratR01 α₀ α₁ else -1 / RatFunc.X
  have hr_res : ∀ m, 1 ≤ m → m ≤ b + h → ratFuncResFinite (r_step m) 0 ≠ 0 := fun m _ _ ↦ by
    dsimp only [r_step]; split_ifs
    · rw [res0_ratR01]; exact Int.cast_ne_zero.mpr hα₀
    · rw [res0_neg_inv_X]; exact neg_ne_zero.mpr one_ne_zero
  let Y : ℕ → LogLaurent := fun m ↦ if hm : m < N then
    ∑ q : Fin (h + 1), lam q • ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val m) else 0
  have hY_deriv : ∀ m, 1 ≤ m → m ≤ b + h →
      logDeriv (Y m) = Polynomial.C (laurentAtFinite z₀ (r_step m)) * Y (m - 1) := by
    intro m _ _
    simp only [Y, show m < N by omega, show m - 1 < N by omega, ↓reduceDIte, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hkm : (⟨m - 1, by omega⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
    rw [logDeriv_smul, hy_sol q ⟨m, by omega⟩, Finset.sum_eq_single ⟨m - 1, by omega⟩
      (fun k _ hne ↦ by
        have hk : k.val + 1 ≠ m := fun heq ↦ hne (Fin.ext (by dsimp; omega))
        simp [A_sys, multSysMatrix_apply, hk]) (fun hnot ↦ (hnot hkm).elim)]
    simp only [A_sys, multSysMatrix_apply, show m - 1 + 1 = m by omega, ↓reduceIte, r_step,
      ← algebraMap_mul_eq_smul_logLaurent]; ring
  let i₀ := h - q₀.val
  have hY_lt : ∀ m < i₀, Y m = 0 := fun m hm ↦ by
    simp only [Y, show m < N by omega, ↓reduceDIte]; refine Finset.sum_eq_zero fun q _ ↦ ?_
    rcases le_or_gt q q₀ with hle | hgt
    · have hqv : q.val ≤ q₀.val := hle
      rw [yZ0PS_le_h _ _ _ _ _ (by omega), ite_eq_right_iff.mpr fun hle' ↦ by omega, map_zero,
        ← algebraMap_mul_eq_smul_logLaurent, mul_zero]
    · rw [hlam_gt q hgt, ← algebraMap_mul_eq_smul_logLaurent, map_zero, zero_mul]
  have hY_i₀ : Y i₀ = Polynomial.C (HahnSeries.C (lam q₀)) := by
    simp only [Y, show i₀ < N by omega, ↓reduceDIte]
    rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    · rw [yZ0PS_le_h _ _ _ _ _ (Nat.sub_le h q₀.val),
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (by omega)).elim, show i₀ + q₀.val - h = 0 by omega,
        negLogPowPS_zero, map_one, ← algebraMap_mul_eq_smul_logLaurent, mul_one,
        algebraMap_logLaurent_eq]
    · rcases lt_trichotomy q q₀ with hlt | rfl | hgt
      · have hqv : q.val < q₀.val := hlt
        rw [yZ0PS_le_h _ _ _ _ _ (Nat.sub_le h q₀.val), ite_eq_right_iff.mpr fun hle' ↦ by omega,
          map_zero, ← algebraMap_mul_eq_smul_logLaurent, mul_zero]
      · exact (hne rfl).elim
      · rw [hlam_gt q hgt, ← algebraMap_mul_eq_smul_logLaurent, map_zero, zero_mul]
  have hsum0 : (∑ i ∈ Finset.Icc i₀ (b + h), Polynomial.C (laurentAtFinite z₀
      (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))) * Y i) = 0 := by
    have hfull : (∑ i ∈ Finset.Icc i₀ (b + h), Polynomial.C (laurentAtFinite z₀
        (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))) * Y i) =
        ∑ q : Fin (h + 1), lam q • ∑ i : Fin N, Polynomial.C (laurentAtFinite z₀
          (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) *
          ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val i.val) := by
      trans ∑ i ∈ Finset.range N,
          Polynomial.C (laurentAtFinite z₀ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))) * Y i
      · have hsp : Finset.range N = Finset.range i₀ ∪ Finset.Icc i₀ (b + h) := by
          ext u; simp [N]; omega
        have hz_lt : ∑ u ∈ Finset.range i₀, Polynomial.C (laurentAtFinite z₀
            (algebraMap ℂ[X] (RatFunc ℂ) (S_nat u))) * Y u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by rw [hY_lt u (Finset.mem_range.mp hu), mul_zero]
        rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun _ hu1 hu2 ↦ by
          simp at hu1 hu2; omega), hz_lt, zero_add]
      · rw [← Fin.sum_univ_eq_sum_range (fun i ↦
          Polynomial.C (laurentAtFinite z₀ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))) * Y i) N]
        trans ∑ i : Fin N, ∑ q : Fin (h + 1),
            Polynomial.C (laurentAtFinite z₀ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) *
              (algebraMap ℂ LogLaurent (lam q) *
                ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val i.val))
        · exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Y, i.isLt, ↓reduceDIte, Finset.mul_sum,
              ← algebraMap_mul_eq_smul_logLaurent]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← algebraMap_mul_eq_smul_logLaurent]
          change _ = algebraMap ℂ LogLaurent (lam q) * ∑ i : Fin N, _
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact hfull.trans hlam
  exact ratFunc_residue_descent z₀ r_step hr_res Y hY_deriv hlam0 hY_i₀ (by omega) le_rfl
    (fun i ↦ algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hS_hb_ne) hsum0

private lemma one_rem_ne_zero_and_sol {b h n rn : ℕ} (hb1 : 1 ≤ b) {α₀ α₁ : ℤ} (hα₀ : α₀ ≠ 0)
    {c : ℕ → ℕ → ℤ} (S_nat : ℕ → ℂ[X])
    (hS_pos : ∀ r ∈ Finset.Icc 1 b,
      S_nat (h + r) = Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ))
    (hS_hb_ne : S_nat (b + h) ≠ 0) :
    let N := b + h + 1; let y_1_nat : ℕ → LogLaurent := fun i ↦
      if i ≤ h then 0 else ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - h - 1))
    (∀ i : Fin N, logDeriv (y_1_nat i.val) =
      ∑ k : Fin N, Polynomial.C (laurentAtFinite 1 (multSysMatrix h N α₀ α₁ i k)) *
        y_1_nat k.val) ∧
    (∑ i : Fin N, Polynomial.C (laurentAtFinite 1 (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) *
      y_1_nat i.val) = ∑ r ∈ Finset.Icc 1 b, Polynomial.C (laurentAtFinite 1
      (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
      ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (r - 1)) ∧
    (∑ i : Fin N, Polynomial.C (laurentAtFinite 1 (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) *
      y_1_nat i.val) ≠ 0 := by
  let N := b + h + 1; let A_sys := multSysMatrix h N α₀ α₁
  let y_1_nat : ℕ → LogLaurent := fun i ↦
    if i ≤ h then 0 else ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - h - 1))
  have hsol : ∀ i : Fin N, logDeriv (y_1_nat i.val) =
      ∑ k : Fin N, Polynomial.C (laurentAtFinite 1 (A_sys i k)) * y_1_nat k.val := fun i ↦ by
    by_cases hi1 : i.val ≤ h + 1
    · have hl : logDeriv (y_1_nat i.val) = 0 := by
        dsimp only [y_1_nat]; split_ifs with hih
        · exact map_zero _
        · rw [show i.val - h - 1 = 0 by omega, negLogPowPS_zero, map_one, logDeriv_one_ll]
      rw [hl]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val + 1 = i.val
      · simp [y_1_nat, show k.val ≤ h by omega]
      · simp [A_sys, multSysMatrix_apply, hk]
    · let k₀ : Fin N := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hk₀_mem : k₀ ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
          simp [A_sys, multSysMatrix_apply, show k.val + 1 ≠ i.val from
            fun heq ↦ hne (Fin.ext (by dsimp [k₀]; omega))]) (fun hnot ↦ (hnot hk₀_mem).elim)]
      dsimp only [k₀]
      simp only [y_1_nat, show ¬ i.val ≤ h by omega, show ¬ i.val - 1 ≤ h by omega, ↓reduceIte,
        A_sys, multSysMatrix_apply, show i.val - 1 + 1 = i.val by omega,
        show i.val ≠ h + 1 by omega]
      rw [show i.val - h - 1 = (i.val - 1 - h - 1) + 1 by omega, logDeriv_negLogPowPS]
  have heq : (∑ i : Fin N, Polynomial.C (laurentAtFinite 1 (algebraMap ℂ[X] (RatFunc ℂ)
      (S_nat i.val))) * y_1_nat i.val) =
      ∑ r ∈ Finset.Icc 1 b, Polynomial.C (laurentAtFinite 1 (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
        ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (r - 1)) := by
    rw [sum_fin_above_h (fun i ↦ Polynomial.C (laurentAtFinite 1
      (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))) * y_1_nat i) (fun i hi ↦ by simp [y_1_nat, hi])]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have := (Finset.mem_Icc.mp hr).1
    rw [hS_pos r hr]; simp [y_1_nat, show ¬ h + r ≤ h by omega, show h + r - h = r by omega]
  refine ⟨hsol, heq, ?_⟩
  let r_step : ℕ → RatFunc ℂ := fun m ↦ if m = h + 1 then ratR01 α₀ α₁ else -1 / RatFunc.X
  have hr_res : ∀ m, 1 ≤ m → m ≤ b + h → ratFuncResFinite (r_step m) 0 ≠ 0 := fun m _ _ ↦ by
    dsimp only [r_step]; split_ifs
    · rw [res0_ratR01]; exact Int.cast_ne_zero.mpr hα₀
    · rw [res0_neg_inv_X]; exact neg_ne_zero.mpr one_ne_zero
  have hsub : (∑ i : Fin N, Polynomial.C (laurentAtFinite 1 (algebraMap ℂ[X] (RatFunc ℂ)
      (S_nat i.val))) * y_1_nat i.val) =
      ∑ i ∈ Finset.Icc (h + 1) (b + h), Polynomial.C (laurentAtFinite 1
        (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))) * y_1_nat i := by
    rw [heq]; exact Finset.sum_bij (fun r _ ↦ h + r)
      (fun _ hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega) (fun _ _ _ _ _ ↦ by omega)
      (fun i hi ↦ ⟨i - h, by rw [Finset.mem_Icc] at hi ⊢; omega,
        by have := (Finset.mem_Icc.mp hi).1; omega⟩) fun r hr ↦ by
        have := (Finset.mem_Icc.mp hr).1
        rw [hS_pos r hr]; simp [y_1_nat, show ¬ h + r ≤ h by omega, show h + r - h = r by omega]
  rw [hsub]; refine ratFunc_residue_descent 1 r_step hr_res y_1_nat (fun m hm1 hmb ↦ ?_)
    one_ne_zero (by simp [y_1_nat, negLogPowPS_zero, ofPowerSeriesLog_apply]) (by omega) le_rfl
    (fun i ↦ algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hS_hb_ne)
  let km : Fin N := ⟨m - 1, by dsimp [N]; omega⟩
  have hkm_mem : km ∈ Finset.univ := Finset.mem_univ _
  rw [hsol ⟨m, by dsimp [N]; omega⟩, Finset.sum_eq_single km (fun k _ hne ↦ by
      simp [A_sys, multSysMatrix_apply, show k.val + 1 ≠ m from
        fun heq ↦ hne (Fin.ext (by dsimp [km]; omega))]) (fun hnot ↦ (hnot hkm_mem).elim)]
  dsimp only [km]; simp [A_sys, multSysMatrix_apply, show m - 1 + 1 = m by omega, r_step]

private noncomputable def yLogPow {b h : ℕ} (L : LogLaurent) (β : Fin b) (i : Fin (b + h + 1)) :
    LogLaurent :=
  if i.val ≤ h + β.val then 0
  else (((i.val - h - β.val - 1).factorial : ℂ)⁻¹) • L ^ (i.val - h - β.val - 1)

private lemma yLogPow_sol {b h : ℕ} (α₀ α₁ : ℤ) (L : LogLaurent)
    (D : @Derivation ℂ LogLaurent LogLaurent _ _ _ _ _ Algebra.toModule)
    (hD_zero : D 0 = 0) (hD_one : D 1 = 0) (φ : RatFunc ℂ →+* LaurentSeries ℂ)
    (hD_L : ∀ k : ℕ, D (((k + 1).factorial : ℂ)⁻¹ • L ^ (k + 1)) =
      -Polynomial.C (φ (1 / RatFunc.X)) * (((k.factorial : ℂ)⁻¹) • L ^ k)) :
    ∀ (β : Fin b) (i : Fin (b + h + 1)), D (yLogPow L β i) = ∑ k : Fin (b + h + 1),
      Polynomial.C (φ (multSysMatrix h (b + h + 1) α₀ α₁ i k)) * yLogPow L β k := by
  intro β i; by_cases hi : i.val ≤ h + β.val + 1
  · have hdl : D (yLogPow L β i) = 0 := by
      dsimp only [yLogPow]; split_ifs
      · exact hD_zero
      · simp [show i.val - h - β.val - 1 = 0 by omega, hD_one]
    rw [hdl]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val + 1 = i.val
    · simp [yLogPow, show k.val ≤ h + β.val by omega]
    · simp [multSysMatrix_apply, hk]
  · let k₀ : Fin (b + h + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hk₀_mem : k₀ ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
        simp [multSysMatrix_apply, show k.val + 1 ≠ i.val from
          fun heq ↦ hne (Fin.ext (by dsimp [k₀]; omega))]) (fun hnot ↦ (hnot hk₀_mem).elim)]
    simp only [k₀, yLogPow, show ¬ i.val ≤ h + β.val by omega,
      show ¬ i.val - 1 ≤ h + β.val by omega, ↓reduceIte, multSysMatrix_apply,
      show i.val - 1 + 1 = i.val by omega, show i.val ≠ h + 1 by omega]
    rw [show i.val - h - β.val - 1 = (i.val - 1 - h - β.val - 1) + 1 by omega, hD_L]
    congr 1; rw [show (-1 : RatFunc ℂ) / RatFunc.X = -(1 / RatFunc.X) by ring, map_neg,
      Polynomial.C_neg]

private lemma yLogPow_rem {b h : ℕ} (L : LogLaurent) (φ : RatFunc ℂ →+* LaurentSeries ℂ)
    (S_nat : ℕ → ℂ[X]) (β : Fin b) :
    (∑ i : Fin (b + h + 1),
      Polynomial.C (φ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * yLogPow L β i) =
      ∑ r ∈ Finset.Icc (β.val + 1) b,
        Polynomial.C (φ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat (h + r)))) *
          ((((r - β.val - 1).factorial : ℂ)⁻¹) • L ^ (r - β.val - 1)) := by
  have hy : (∑ i : Fin (b + h + 1),
      Polynomial.C (φ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * yLogPow L β i) =
      ∑ i : Fin (b + h + 1), Polynomial.C (φ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) *
        (if i.val ≤ h + β.val then 0
         else (((i.val - h - β.val - 1).factorial : ℂ)⁻¹) • L ^ (i.val - h - β.val - 1)) := by
    rfl
  rw [hy, sum_fin_above_h (fun i ↦ Polynomial.C (φ (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i))) *
    (if i ≤ h + β.val then 0 else (((i - h - β.val - 1).factorial : ℂ)⁻¹) •
      L ^ (i - h - β.val - 1))) (fun i hi ↦ by simp [show i ≤ h + β.val by omega]),
    ← Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.succ_le_succ (Nat.le_add_left 0 β.val)) :
      Finset.Icc (β.val + 1) b ⊆ Finset.Icc 1 b) (fun r hr hnot ↦ by
        rw [Finset.mem_Icc] at hr hnot; simp [show h + r ≤ h + β.val by omega])]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 := (Finset.mem_Icc.mp hr).1; simp [show ¬ h + r ≤ h + β.val by omega]

private lemma zero_and_inf_rem_props {b h n rn : ℕ} (α₀ α₁ : ℤ) {c : ℕ → ℕ → ℤ}
    (S_nat : ℕ → ℂ[X]) (hS_hb_ne : S_nat (b + h) ≠ 0)
    (hS_pos : ∀ r ∈ Finset.Icc 1 b,
      S_nat (h + r) = Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)) :
    let N := b + h + 1; let y_0 := yLogPow (b := b) (h := h) (-Polynomial.X)
    let y_inf := yLogPow (b := b) (h := h) Polynomial.X
    (∀ (β : Fin b) (i : Fin N), logDeriv (y_0 β i) =
      ∑ k : Fin N, Polynomial.C (laurentAtFinite 0 (multSysMatrix h N α₀ α₁ i k)) * y_0 β k) ∧
    (∀ (β : Fin b) (i : Fin N), inftyDeriv (y_inf β i) =
      ∑ k : Fin N, Polynomial.C (laurentAtInfty (multSysMatrix h N α₀ α₁ i k)) * y_inf β k) ∧
    LinearIndependent ℂ (fun β : Fin b ↦ ∑ i : Fin N, Polynomial.C (laurentAtFinite 0
      (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_0 β i) ∧
    LinearIndependent ℂ (fun β : Fin b ↦ ∑ i : Fin N, Polynomial.C (laurentAtInfty
      (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_inf β i) ∧
    (∀ β : Fin b, ((rn : ℤ) : WithTop ℤ) ≤ logOrder (∑ i : Fin N, Polynomial.C (laurentAtFinite 0
      (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_0 β i)) ∧
    (∀ β : Fin b, (-(((rn + n : ℕ) : ℤ)) : WithTop ℤ) ≤ logOrder (∑ i : Fin N, Polynomial.C
      (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_inf β i)) := by
  let N := b + h + 1; let y_0 := yLogPow (b := b) (h := h) (-Polynomial.X)
  let y_inf := yLogPow (b := b) (h := h) Polynomial.X
  have hR_0_eq : ∀ β : Fin b, (∑ i : Fin N, Polynomial.C (laurentAtFinite 0
      (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_0 β i) =
      ∑ r ∈ Finset.Icc (β.val + 1) b, Polynomial.C (laurentAtFinite 0 (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
        ((((r - β.val - 1).factorial : ℂ)⁻¹) • (-Polynomial.X : LogLaurent) ^ (r - β.val - 1)) :=
    fun β ↦ (yLogPow_rem (-Polynomial.X) (laurentAtFinite 0) S_nat β).trans <|
      Finset.sum_congr rfl fun r hr ↦ by rw [hS_pos r (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩)]
  have hR_inf_eq : ∀ β : Fin b, (∑ i : Fin N, Polynomial.C (laurentAtInfty
      (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_inf β i) =
      ∑ r ∈ Finset.Icc (β.val + 1) b, Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
        ((((r - β.val - 1).factorial : ℂ)⁻¹) • (Polynomial.X : LogLaurent) ^ (r - β.val - 1)) :=
    fun β ↦ (yLogPow_rem Polynomial.X laurentAtInfty S_nat β).trans <|
      Finset.sum_congr rfl fun r hr ↦ by rw [hS_pos r (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩)]
  have hS_hb1 : 1 ≤ b → S_nat (h + b) = Polynomial.X ^ rn *
      (polyP n c b).map (Int.castRingHom ℂ) := fun hb1 ↦
    hS_pos b (Finset.mem_Icc.mpr ⟨hb1, le_rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact yLogPow_sol α₀ α₁ (-Polynomial.X) logDeriv (map_zero _) logDeriv_one_ll
      (laurentAtFinite 0) fun k ↦ by
        rw [logDeriv_inv_factorial_smul_neg_X_pow_succ, map_div₀, map_one (laurentAtFinite 0),
          laurentAtFinite_X, HahnSeries.C_zero, zero_add, one_div, HahnSeries.inv_single, inv_one]
  · exact yLogPow_sol α₀ α₁ Polynomial.X inftyDeriv (map_zero _) inftyDeriv_one_ll
      laurentAtInfty fun k ↦ by
        rw [inftyDeriv_inv_factorial_smul_X_pow_succ, map_div₀, map_one laurentAtInfty,
          laurentAtInfty_X, one_div, HahnSeries.inv_single, inv_one, neg_neg]
  · rcases eq_or_ne b 0 with rfl | hb0
    · exact linearIndependent_empty_type
    · have heq : (fun β : Fin b ↦ ∑ i : Fin N, Polynomial.C (laurentAtFinite 0
          (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_0 β i) =
          fun β : Fin b ↦ ∑ r ∈ Finset.Icc (β.val + 1) b, Polynomial.C (laurentAtFinite 0
            (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ rn *
              (polyP n c r).map (Int.castRingHom ℂ)))) *
            (((r - β.val - 1).factorial : ℂ)⁻¹ • (Polynomial.C (HahnSeries.C (-1 : ℂ)) *
              Polynomial.X) ^ (r - β.val - 1)) := by
        funext β; rw [hR_0_eq β]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show Polynomial.C (HahnSeries.C (-1 : ℂ)) * (Polynomial.X : LogLaurent) =
          -Polynomial.X by rw [map_neg, map_one, Polynomial.C_neg, Polynomial.C_1]; ring]
      rw [heq]; exact li_log_powers_of_top_ne_zero (neg_ne_zero.mpr one_ne_zero) _
        ((map_ne_zero_iff _ (RingHom.injective (laurentAtFinite 0))).mpr
          ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
            (by rw [← hS_hb1 (Nat.pos_of_ne_zero hb0), add_comm]; exact hS_hb_ne)))
  · rcases eq_or_ne b 0 with rfl | hb0
    · exact linearIndependent_empty_type
    · have heq : (fun β : Fin b ↦ ∑ i : Fin N, Polynomial.C (laurentAtInfty
          (algebraMap ℂ[X] (RatFunc ℂ) (S_nat i.val))) * y_inf β i) =
          fun β : Fin b ↦ ∑ r ∈ Finset.Icc (β.val + 1) b, Polynomial.C (laurentAtInfty
            (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ rn *
              (polyP n c r).map (Int.castRingHom ℂ)))) *
            (((r - β.val - 1).factorial : ℂ)⁻¹ • (Polynomial.C (HahnSeries.C (1 : ℂ)) *
              Polynomial.X) ^ (r - β.val - 1)) := by
        funext β; rw [hR_inf_eq β]; simp
      rw [heq]; exact li_log_powers_of_top_ne_zero one_ne_zero _
        ((map_ne_zero_iff _ (RingHom.injective laurentAtInfty)).mpr
          ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
            (by rw [← hS_hb1 (Nat.pos_of_ne_zero hb0), add_comm]; exact hS_hb_ne)))
  · intro β; rw [hR_0_eq β]; refine le_logOrder_sum _ _ fun r _ ↦ ?_
    set k := r - β.val - 1
    have hfac_ne : ((k.factorial : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
    have hv_ord : ((rn : ℤ) : WithTop ℤ) ≤ (laurentAtFinite 0 (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))).orderTop := by
      rw [map_mul, map_pow, RatFunc.algebraMap_X, map_mul, map_pow, laurentAtFinite_X,
        HahnSeries.C_zero, zero_add, HahnSeries.single_pow, one_pow, HahnSeries.orderTop_mul,
        nsmul_one, HahnSeries.orderTop_single one_ne_zero]
      exact (add_zero ((rn : ℤ) : WithTop ℤ)).symm.trans_le
        (add_le_add_right (zero_le_orderTop_laurentAtFinite_algebraMap 0 _) _)
    have hterm : Polynomial.C (laurentAtFinite 0 (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
        (((k.factorial : ℂ)⁻¹) • (-Polynomial.X : LogLaurent) ^ k) =
        ((k.factorial : ℂ)⁻¹) • (Polynomial.C (laurentAtFinite 0 (algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
          (-Polynomial.X : LogLaurent) ^ k) := by
      rw [← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent]; ring
    rw [hterm, logOrder_smul_of_ne_zero hfac_ne, logOrder_C_mul_neg_X_pow]; exact hv_ord
  · intro β; rw [hR_inf_eq β]; refine le_logOrder_sum _ _ fun r _ ↦ ?_
    set k := r - β.val - 1
    have hfac_ne : ((k.factorial : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
    have hdeg_r : (Polynomial.X ^ rn *
        (polyP n c r).map (Int.castRingHom ℂ)).natDegree ≤ rn + n :=
      Polynomial.natDegree_mul_le.trans (by
        have hp : ((polyP n c r).map (Int.castRingHom ℂ)).natDegree ≤ n :=
          Polynomial.natDegree_map_le.trans (natDegree_polyP_le n c r)
        have hx : (Polynomial.X ^ rn : ℂ[X]).natDegree ≤ rn := by simp
        omega)
    have hv_ord : (-(((rn + n : ℕ) : ℤ)) : WithTop ℤ) ≤ (laurentAtInfty (algebraMap ℂ[X]
        (RatFunc ℂ) (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))).orderTop :=
      (WithTop.coe_le_coe.mpr (Int.neg_le_neg (Nat.cast_le.mpr hdeg_r))).trans
        (neg_natDegree_le_orderTop_laurentAtInfty_algebraMap _)
    have hterm : Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
        (((k.factorial : ℂ)⁻¹) • (Polynomial.X : LogLaurent) ^ k) =
        ((k.factorial : ℂ)⁻¹) • (Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ)))) *
          (Polynomial.X : LogLaurent) ^ k) := by
      rw [← algebraMap_mul_eq_smul_logLaurent, ← algebraMap_mul_eq_smul_logLaurent]; ring
    rw [hterm, logOrder_smul_of_ne_zero hfac_ne, logOrder_C_mul_X_pow]; exact hv_ord

/-- **Unified formal logarithmic-Laurent multiplicity engine**: when the integer multiplicity
inequality holds, no vector `x : Fin (maxActiveRow a n c + h + 1) → ℂ` with `x 0 ≠ 0` can
annihilate `evalShiftedQ a h n rn p α₀ α₁ c k i z₀` across all `0 ≤ p ≤ h` and
`k_min ≤ k ≤ κn`. -/
theorem exists_nonzero_shiftedQ_form_of_ne_zero {a h n rn δ_deg k_min κn ωn : ℕ}
    {α₀ α₁ : ℤ} (hα₀ : α₀ ≠ 0) {z₀ : ℂ} (hz₀0 : z₀ ≠ 0) (hz₀1 : z₀ ≠ 1)
    (hk1 : 1 ≤ k_min) (_hk_κ : k_min ≤ κn) (hk_δ : k_min ≤ δ_deg + 2) (hrn_δ : rn + n ≤ δ_deg)
    (hmult : (h + 1) * δ_deg + a * n + 1 + 3 * ((a + h + 1) * (a + h) / 2) < (h + 1) * κn + ωn)
    {c : ℕ → ℕ → ℤ} (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0)
    (hlaur : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (xVec : Fin (maxActiveRow a n c + h + 1) → ℂ) (hx0 : xVec 0 ≠ 0) :
    ∃ p ∈ Finset.Icc 0 h, ∃ k ∈ Finset.Icc k_min κn,
      ∑ i : Fin (maxActiveRow a n c + h + 1),
        evalShiftedQ a h n rn p α₀ α₁ c k i.val z₀ * xVec i ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  generalize hb_def : maxActiveRow a n c = b at xVec hx0 hall
  have hb1 : 1 ≤ b := hb_def ▸ one_le_maxActiveRow hc
  have hba : b ≤ a := hb_def ▸ maxActiveRow_le a n c
  let N := b + h + 1
  let x' : Fin N → ℂ := fun i ↦ (xVec 0)⁻¹ * xVec i
  have hx'0 : x' 0 = 1 := inv_mul_cancel₀ hx0
  have hall' : ∀ p ≤ h, ∀ k ∈ Finset.Icc k_min κn,
      ∑ i : Fin N, evalShiftedQ b h n rn p α₀ α₁ c k i.val z₀ * x' i = 0 := fun p hp k hk ↦ by
    have h0 := congrArg ((xVec 0)⁻¹ * ·) (hall p (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp⟩) k hk)
    rw [mul_zero, Finset.mul_sum] at h0; rw [← h0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev := evalShiftedQ_eq_of_maxActiveRow hp α₀ α₁ hc (n := n) (rn := rn) (k := k)
      (i := i.val) (z₀ := z₀)
    rw [hb_def] at hev; rw [← hev]; simp only [x']; ring
  let xNat : ℕ → ℂ := fun i ↦ if hi : i < N then x' ⟨i, hi⟩ else 0
  obtain ⟨r01PS, hr01_eq⟩ := exists_ps_ratR01 α₀ α₁ hz₀0 hz₀1
  let g := gSolPS z₀ hz₀0 r01PS xNat
  let s_p : ℕ → PowerSeries ℂ := fun p ↦ ∑ i ∈ Finset.Icc 1 (b + h),
    (((initPoly (rn + n) (multShiftedCoeff b n rn p c) i).map (Rat.castHom ℂ)).taylor z₀ :
      PowerSeries ℂ) * g i
  have hs_coeff_zero : ∀ p ≤ h, ∀ m, k_min - 1 ≤ m → m < κn → PowerSeries.coeff m (s_p p) = 0 :=
    fun p hp m hm_ge hm_lt ↦ coeff_sp_zero hb1 hz₀0 hz₀1 hx'0 hr01_eq hall' p hp m hm_ge hm_lt
  let T_poly : ℕ → ℂ[X] := fun p ↦ ∑ m ∈ Finset.range (k_min - 1),
    Polynomial.C (-PowerSeries.coeff m (s_p p)) * (Polynomial.X - Polynomial.C z₀) ^ m
  have hdeg_T : ∀ p, (T_poly p).natDegree ≤ δ_deg := fun p ↦
    (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun m hm ↦
      (Polynomial.natDegree_C_mul_le _ _).trans <|
        (Polynomial.natDegree_pow_le.trans (by simp)).trans
          (by have := Finset.mem_range.mp hm; omega : m * 1 ≤ δ_deg)
  have htaylor_T : ∀ p, (T_poly p).taylor z₀ = ∑ m ∈ Finset.range (k_min - 1),
      Polynomial.C (-PowerSeries.coeff m (s_p p)) * Polynomial.X ^ m := fun p ↦ by
    change Polynomial.taylorAlgHom z₀ (T_poly p) = _; dsimp only [T_poly]; rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, show Polynomial.taylorAlgHom z₀ (Polynomial.C (-PowerSeries.coeff m (s_p p))) =
      Polynomial.C (-PowerSeries.coeff m (s_p p)) by simp [Polynomial.taylorAlgHom_apply]]
    congr 1; exact eval_taylor_X_pow_coeff m
  let f_ps : ℕ → PowerSeries ℂ := fun p ↦ ((T_poly p).taylor z₀ : PowerSeries ℂ) + s_p p
  have hf_ord : ∀ p ≤ h, (κn : WithTop ℤ) ≤ logOrder (ofPowerSeriesLog (f_ps p)) := fun p hp ↦
    le_order_powerSeries_of_coeff_zero fun j hj ↦ by
      dsimp only [f_ps]
      rw [map_add, Polynomial.coeff_coe, htaylor_T p, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
        Finset.mem_range]
      by_cases hjk : j < k_min - 1
      · simp [hjk]
      · simp [hjk, hs_coeff_zero p hp j (by omega) hj]
  let S_nat : ℕ → ℂ[X] := fun i ↦
    if i ≤ h then Polynomial.C (((h - i).factorial : ℂ)⁻¹) * T_poly (h - i)
    else Polynomial.X ^ rn * (polyP n c (i - h)).map (Int.castRingHom ℂ)
  let S_poly : Fin N → ℂ[X] := fun i ↦ S_nat i.val
  have hS_hb_ne : S_nat (b + h) ≠ 0 := by
    simp only [S_nat, show ¬ b + h ≤ h by omega, ↓reduceIte, Nat.add_sub_cancel]
    exact mul_ne_zero (pow_ne_zero rn Polynomial.X_ne_zero) ((Polynomial.map_ne_zero_iff
      (Int.cast_injective (α := ℂ))).mpr (hb_def ▸ polyP_maxActiveRow_ne_zero hc))
  have hS_ne : ∃ i : Fin N, S_poly i ≠ 0 := ⟨⟨b + h, Nat.lt_succ_self _⟩, hS_hb_ne⟩
  have hS_deg : ∀ i : Fin N, (S_poly i).natDegree ≤ δ_deg := fun i ↦ by
    dsimp only [S_poly, S_nat]; split_ifs with hih
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (hdeg_T _)
    · exact Polynomial.natDegree_mul_le.trans (by
        have hp : ((polyP n c (i.val - h)).map (Int.castRingHom ℂ)).natDegree ≤ n :=
          Polynomial.natDegree_map_le.trans (natDegree_polyP_le n c (i.val - h))
        have hx : (Polynomial.X ^ rn : ℂ[X]).natDegree ≤ rn := by simp
        omega)
  let h_ps : ℕ → PowerSeries ℂ := fun q ↦ ∑ p ∈ Finset.range (q + 1),
    PowerSeries.C ((p.factorial : ℂ)⁻¹) * negLogPowPS z₀ hz₀0 (q - p) * f_ps p
  have htaylor_C_mul : ∀ (α : ℂ) (Q : ℂ[X]),
      (((Polynomial.C α * Q).taylor z₀ : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.C α * (Q.taylor z₀ : PowerSeries ℂ) := fun α Q ↦ by
    have ht : (Polynomial.C α * Q).taylor z₀ = Polynomial.C α * Q.taylor z₀ := by
      change Polynomial.taylorAlgHom z₀ _ = _; rw [map_mul]; simp [Polynomial.taylorAlgHom_apply]
    rw [ht, Polynomial.coe_mul, Polynomial.coe_C]
  have hs_p_eq : ∀ p ≤ h, s_p p = ∑ r ∈ Finset.Icc 1 b,
      PowerSeries.C ((-1 : ℂ) ^ p * (r.ascFactorial p : ℂ)) *
        ((S_nat (h + r)).taylor z₀ : PowerSeries ℂ) * g (r + p) := fun p hp ↦ by
    dsimp only [s_p]
    have hsplit : Finset.Icc 1 (b + h) = Finset.Icc 1 p ∪
        (Finset.Icc (p + 1) (b + p) ∪ Finset.Icc (b + p + 1) (b + h)) := by ext u; simp; omega
    have hz1 : ∑ i ∈ Finset.Icc 1 p,
        (((initPoly (rn + n) (multShiftedCoeff b n rn p c) i).map (Rat.castHom ℂ)).taylor z₀ :
          PowerSeries ℂ) * g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [initPoly_multShiftedCoeff_map, ite_eq_right_iff.mpr fun h1 ↦ by
        have := (Finset.mem_Icc.mp hi).2; omega]; simp
    have hz2 : ∑ i ∈ Finset.Icc (b + p + 1) (b + h),
        (((initPoly (rn + n) (multShiftedCoeff b n rn p c) i).map (Rat.castHom ℂ)).taylor z₀ :
          PowerSeries ℂ) * g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [initPoly_multShiftedCoeff_map, ite_eq_right_iff.mpr fun h1 ↦ by
        have := (Finset.mem_Icc.mp hi).1; omega]; simp
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        simp at hu1 hu2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by simp at hu1 hu2; omega),
      hz1, hz2, zero_add, add_zero]
    refine Finset.sum_bij (fun i _ ↦ i - p)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun r hr ↦ ⟨r + p, by rw [Finset.mem_Icc] at hr ⊢; omega, by omega⟩) fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [initPoly_multShiftedCoeff_map, ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim,
      htaylor_C_mul, show i - p + p = i by omega]
    simp [S_nat, show ¬ h + (i - p) ≤ h by omega]
  have hh_eq : ∀ q ≤ h, ofPowerSeriesLog (h_ps q) = ∑ i : Fin N,
      Polynomial.C (laurentAtFinite z₀ (algebraMap ℂ[X] (RatFunc ℂ) (S_poly i))) *
        ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q i.val) := fun q hq ↦ by
    have hps : h_ps q = ∑ i : Fin N,
        ((S_poly i).taylor z₀ : PowerSeries ℂ) * yZ0PS h z₀ hz₀0 g q i.val := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦
          ((S_nat i).taylor z₀ : PowerSeries ℂ) * yZ0PS h z₀ hz₀0 g q i),
        show Finset.range N = Finset.range (h + 1) ∪ Finset.Icc (h + 1) (b + h) by
          ext u; simp [N]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by simp at hu1 hu2; omega)]
      dsimp only [h_ps, f_ps]; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · have hz0 : ∑ i ∈ Finset.range (h - q),
            ((S_nat i).taylor z₀ : PowerSeries ℂ) * yZ0PS h z₀ hz₀0 g q i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := Finset.mem_range.mp hi
            rw [yZ0PS_le_h _ _ _ _ _ (by omega), ite_eq_right_iff.mpr fun hle ↦ by omega]; simp
        rw [show Finset.range (h + 1) = Finset.range (h - q) ∪ Finset.Icc (h - q) h by
            ext u; simp; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by simp at hu1 hu2; omega),
          hz0, zero_add]
        refine Finset.sum_bij (fun p _ ↦ h - p)
          (fun p hp ↦ by have := Finset.mem_range.mp hp; rw [Finset.mem_Icc]; omega)
          (fun p₁ hp₁ p₂ hp₂ _ ↦ by
            have := Finset.mem_range.mp hp₁; have := Finset.mem_range.mp hp₂; omega)
          (fun i hi ↦ ⟨h - i, by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega,
            by rw [Finset.mem_Icc] at hi; omega⟩) fun p hp ↦ ?_
        have hp_lt := Finset.mem_range.mp hp
        simp only [S_nat, show h - p ≤ h by omega, ↓reduceIte, show h - (h - p) = p by omega,
          htaylor_C_mul]
        rw [yZ0PS_le_h _ _ _ _ _ (Nat.sub_le h p),
          ite_eq_left_iff.mpr fun hnot ↦ (hnot (by omega)).elim,
          show h - p + q - h = q - p by omega]; ring
      · trans ∑ p ∈ Finset.range (q + 1), ∑ r ∈ Finset.Icc 1 b,
            ((S_nat (h + r)).taylor z₀ : PowerSeries ℂ) *
              (PowerSeries.C ((-1 : ℂ) ^ p * (((r - 1 + p).choose p : ℂ))) *
                negLogPowPS z₀ hz₀0 (q - p) * g (r + p))
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_lt := Finset.mem_range.mp hp
          rw [hs_p_eq p (by omega), Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr1 := (Finset.mem_Icc.mp hr).1
          have hasc : (r.ascFactorial p : ℂ) =
              (p.factorial : ℂ) * (((r - 1 + p).choose p : ℂ)) := by
            have hnat := Nat.ascFactorial_eq_factorial_mul_choose (r - 1) p
            rw [show r - 1 + 1 = r by omega] at hnat; exact_mod_cast hnat
          have hc_eq : PowerSeries.C ((p.factorial : ℂ)⁻¹) *
              PowerSeries.C ((-1 : ℂ) ^ p * (r.ascFactorial p : ℂ)) =
              PowerSeries.C ((-1 : ℂ) ^ p * (((r - 1 + p).choose p : ℂ))) := by
            rw [← map_mul]; congr 1; rw [hasc]
            field_simp [(by exact_mod_cast Nat.factorial_ne_zero p : (p.factorial : ℂ) ≠ 0)]
          calc PowerSeries.C ((p.factorial : ℂ)⁻¹) * negLogPowPS z₀ hz₀0 (q - p) *
                (PowerSeries.C ((-1 : ℂ) ^ p * (r.ascFactorial p : ℂ)) *
                  ((S_nat (h + r)).taylor z₀ : PowerSeries ℂ) * g (r + p))
              = (PowerSeries.C ((p.factorial : ℂ)⁻¹) *
                  PowerSeries.C ((-1 : ℂ) ^ p * (r.ascFactorial p : ℂ))) *
                  (((S_nat (h + r)).taylor z₀ : PowerSeries ℂ) *
                    negLogPowPS z₀ hz₀0 (q - p) * g (r + p)) := by ring
            _ = _ := by rw [hc_eq]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_bij (fun r _ ↦ h + r)
            (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega) (fun _ _ _ _ _ ↦ by omega)
            (fun i hi ↦ ⟨i - h, by rw [Finset.mem_Icc] at hi ⊢; omega,
              by have := (Finset.mem_Icc.mp hi).1; omega⟩) fun r hr ↦ ?_
          have hr1 := (Finset.mem_Icc.mp hr).1
          rw [← Finset.mul_sum]; congr 1
          rw [yZ0PS_gt_h _ _ _ _ _ (by omega), show h + r - h = r by omega]
    rw [hps, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, laurentAtFinite_algebraMap, ofPowerSeriesLog_apply]
  have hh_ord : ∀ q : Fin (h + 1), (κn : WithTop ℤ) ≤
      logOrder (∑ i : Fin N, Polynomial.C (laurentAtFinite z₀
        (algebraMap ℂ[X] (RatFunc ℂ) (S_poly i))) *
        ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g q.val i.val)) := fun q ↦ by
    rw [← hh_eq q.val q.is_le]; dsimp only [h_ps]; rw [map_sum]
    refine le_logOrder_sum _ _ fun p hp ↦ ?_
    have hp_le : p ≤ h := by have := Finset.mem_range.mp hp; omega
    rw [map_mul]
    exact (zero_add (κn : WithTop ℤ)).symm.trans_le
      ((add_le_add (zero_le_logOrder_ofPowerSeriesLog _) (hf_ord p hp_le)).trans
        (logOrder_mul_ge _ _))
  have hS_pos : ∀ r ∈ Finset.Icc 1 b,
      S_nat (h + r) = Polynomial.X ^ rn * (polyP n c r).map (Int.castRingHom ℂ) := fun r hr ↦ by
    have := (Finset.mem_Icc.mp hr).1
    simp [S_nat, show ¬ h + r ≤ h by omega, show h + r - h = r by omega]
  obtain ⟨hy_z0_sol, hR_z0_li⟩ := z0_rem_li_and_sol hb1 hα₀ hz₀0 hr01_eq xNat S_nat hS_hb_ne
  obtain ⟨hy_1_sol, hR_1_eq, hR_1_ne⟩ := one_rem_ne_zero_and_sol hb1 hα₀ S_nat hS_pos hS_hb_ne
  obtain ⟨hy_0_sol, hy_inf_sol, hR_0_li, hR_inf_li, hR_0_ord, hR_inf_ord⟩ :=
    zero_and_inf_rem_props α₀ α₁ S_nat hS_hb_ne hS_pos
  let d_fin : ℂ → ℕ := fun σ ↦ if σ = 0 then b else if σ = 1 then 1 else h + 1
  let y_1_nat : ℕ → LogLaurent := fun i ↦
    if i ≤ h then 0 else ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - h - 1))
  let y_fin_nat : ℂ → ℕ → Fin N → LogLaurent := fun σ j i ↦
    if σ = 0 then (if hj : j < b then yLogPow (-Polynomial.X) ⟨j, hj⟩ i else 0)
    else if σ = 1 then y_1_nat i.val else ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g j i.val)
  let y_fin : ∀ σ : ℂ, Fin (d_fin σ) → Fin N → LogLaurent := fun σ j i ↦ y_fin_nat σ j.val i
  let m_fin : ∀ σ : ℂ, Fin (d_fin σ) → ℤ := fun σ _ ↦
    if σ = 0 then (rn : ℤ) else if σ = 1 then (ωn : ℤ) - 1 else (κn : ℤ)
  have hmain := multipoint_multiplicity_le_N (multSysMatrix h N α₀ α₁)
    (fun i j hij ↦ by
      have : i.val ≤ j.val := hij; simp [multSysMatrix_apply, show j.val + 1 ≠ i.val by omega])
    {0, 1} (multSysMatrix_poles_fin h N α₀ α₁) (multSysMatrix_simple h N α₀ α₁)
    (multSysMatrix_poles_inf h N α₀ α₁) S_poly hS_ne δ_deg hS_deg {0, 1, z₀} d_fin y_fin m_fin
    (fun σ hσ j i ↦ by
      rcases Finset.mem_insert.mp hσ with rfl | hσ1
      · have hj : j.val < b := by simpa [d_fin] using j.isLt
        simpa [y_fin, y_fin_nat, hj] using hy_0_sol ⟨j.val, hj⟩ i
      · rcases Finset.mem_insert.mp hσ1 with rfl | hσz
        · simpa [y_fin, y_fin_nat, one_ne_zero, y_1_nat] using hy_1_sol i
        · have hσ_eq : σ = z₀ := Finset.mem_singleton.mp hσz; subst hσ_eq
          have hj : j.val < h + 1 := by simpa [d_fin, hz₀0, hz₀1] using j.isLt
          simpa [y_fin, y_fin_nat, hz₀0, hz₀1] using hy_z0_sol ⟨j.val, hj⟩ i)
    (fun σ hσ ↦ by
      rcases Finset.mem_insert.mp hσ with rfl | hσ1
      · have hli := hR_0_li.comp (finCongr (show d_fin 0 = b by simp [d_fin])) (Equiv.injective _)
        convert hli using 1; funext j; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hj : j.val < b := by simpa [d_fin] using j.isLt
        dsimp only [y_fin, y_fin_nat]
        have hy_if : (if (0 : ℂ) = 0 then (if h' : j.val < b then
            yLogPow (b := b) (h := h) (-Polynomial.X) ⟨j.val, h'⟩ i else 0)
            else if (0 : ℂ) = 1 then y_1_nat i.val
            else ofPowerSeriesLog (yZ0PS h z₀ hz₀0 g j.val i.val)) =
            yLogPow (b := b) (h := h) (-Polynomial.X) ⟨j.val, hj⟩ i := by simp [hj]
        rw [hy_if]; rfl
      · rcases Finset.mem_insert.mp hσ1 with rfl | hσz
        · refine (linearIndependent_logLaurent_iff _).mpr fun c₁ hc₁ u ↦ ?_
          have hd1 : d_fin 1 = 1 := by simp [d_fin]
          have hu0 : u = ⟨0, by omega⟩ := Fin.ext (by omega); subst hu0
          rw [show (Finset.univ : Finset (Fin (d_fin 1))) = {⟨0, by omega⟩} by
              ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Fin.ext (by omega),
            Finset.sum_singleton, ← algebraMap_mul_eq_smul_logLaurent] at hc₁
          exact (map_eq_zero_iff (algebraMap ℂ LogLaurent)
            (RingHom.injective (algebraMap ℂ LogLaurent))).mp ((mul_eq_zero.mp hc₁).resolve_right
              (by simpa [y_fin, y_fin_nat, y_1_nat] using hR_1_ne))
        · have hσ_eq : σ = z₀ := Finset.mem_singleton.mp hσz
          have hli := hR_z0_li.comp (finCongr (show d_fin z₀ = h + 1 by simp [d_fin, hz₀0, hz₀1]))
            (Equiv.injective _)
          rw [hσ_eq]; convert hli using 1; funext j; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [y_fin, y_fin_nat, ↓reduceIte, hz₀0, hz₀1]; rfl)
    (fun σ hσ j ↦ by
      rcases Finset.mem_insert.mp hσ with rfl | hσ1
      · have hj : j.val < b := by simpa [d_fin] using j.isLt
        simpa [m_fin, y_fin, y_fin_nat, hj] using hR_0_ord ⟨j.val, hj⟩
      · rcases Finset.mem_insert.mp hσ1 with rfl | hσz
        · rw [show m_fin 1 j = (ωn : ℤ) - 1 by simp [m_fin]]
          have hyeq : (∑ i : Fin N, Polynomial.C (laurentAtFinite 1
              (algebraMap ℂ[X] (RatFunc ℂ) (S_poly i))) * y_fin 1 j i) =
              ∑ r ∈ Finset.Icc 1 b, Polynomial.C (laurentAtFinite 1
                (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ rn *
                  (polyP n c r).map (Int.castRingHom ℂ)))) *
                ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (r - 1)) := by
            simpa [y_fin, y_fin_nat, y_1_nat, one_ne_zero] using hR_1_eq
          rw [hyeq, ← hb_def]; exact rem_at_one_order_ge hc hlaur
        · have hσ_eq : σ = z₀ := Finset.mem_singleton.mp hσz; subst hσ_eq
          have hj : j.val < h + 1 := by simpa [d_fin, hz₀0, hz₀1] using j.isLt
          simpa [m_fin, y_fin, y_fin_nat, hz₀0, hz₀1, ← WithTop.coe_natCast] using
            hh_ord ⟨j.val, hj⟩)
    b (yLogPow Polynomial.X) (fun _ ↦ -(((rn + n : ℕ) : ℤ))) hy_inf_sol hR_inf_li hR_inf_ord
  have hcard : (({0, 1} : Finset ℂ) ∪ {0, 1, z₀}).card = 3 := by
    rw [show ({0, 1} : Finset ℂ) ∪ {0, 1, z₀} = {0, 1, z₀} by ext u; simp,
      Finset.card_insert_of_notMem (by simp [hz₀0.symm]),
      Finset.card_insert_of_notMem (by simp [hz₀1.symm]), Finset.card_singleton]
  have hsum_fin_val : (∑ σ ∈ ({0, 1, z₀} : Finset ℂ), ∑ j : Fin (d_fin σ), m_fin σ j) =
      (b : ℤ) * (rn : ℤ) + ((ωn : ℤ) - 1) + ((h + 1 : ℕ) : ℤ) * (κn : ℤ) := by
    rw [Finset.sum_insert (by simp [hz₀0.symm]), Finset.sum_insert (by simp [hz₀1.symm]),
      Finset.sum_singleton]
    simp only [m_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d_fin,
      ↓reduceIte, one_ne_zero, hz₀0, hz₀1]; ring
  have hsum_inf_val : (∑ _j : Fin b, -(((rn + n : ℕ) : ℤ))) = -(b : ℤ) * ((rn : ℤ) + (n : ℤ)) :=
    by simp; ring
  have hK_int : (((N * (N - 1) / 2 : ℕ) : ℤ)) ≤ (((a + h + 1) * (a + h) / 2 : ℕ) : ℤ) :=
    Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
  rw [hsum_fin_val, hsum_inf_val, show N - b = h + 1 by omega, hcard,
    show (b : ℤ) * (rn : ℤ) + ((ωn : ℤ) - 1) + ((h + 1 : ℕ) : ℤ) * (κn : ℤ) +
      -(b : ℤ) * ((rn : ℤ) + (n : ℤ)) =
      -(b : ℤ) * (n : ℤ) + ((ωn : ℤ) - 1) + ((h + 1 : ℕ) : ℤ) * (κn : ℤ) by ring] at hmain
  have hbn : (b : ℤ) * (n : ℤ) ≤ (a : ℤ) * (n : ℤ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hba) (Nat.cast_nonneg n)
  have hmult_int : (((h + 1) * δ_deg + a * n + 1 + 3 * ((a + h + 1) * (a + h) / 2) : ℕ) : ℤ) <
      (((h + 1) * κn + ωn : ℕ) : ℤ) := Nat.cast_lt.mpr hmult
  have hK3 : (((N * (N - 1) / 2 : ℕ) : ℤ) * 3) ≤
      (3 * ((a + h + 1) * (a + h) / 2 : ℕ) : ℤ) := by linarith
  push_cast at hmain hmult_int hK3; linarith

private theorem proposition_three_engine {a h : ℕ} {r κ ω Ω : ℚ}
    (hr1 : 1 ≤ r) (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {α₀ α₁ : ℤ} (hα₀ : α₀ ≠ 0) {z₀ : ℂ} (hz₀0 : z₀ ≠ 0) (hz₀1 : z₀ ≠ 1)
    {ρ : ℚ} (_hκρ : ρ < κ) (hslope : ((h : ℚ) + 1) * (κ - ρ) + ω > (a : ℚ))
    (k_min δ_deg : ℕ → ℕ) (N_min : ℕ)
    (hk_spec : ∀ {n : ℕ}, N_min ≤ n → (κ * (n : ℚ)).den = 1 → (r * (n : ℚ)).den = 1 →
      1 ≤ k_min n ∧ k_min n ≤ δ_deg n + 2 ∧ ratScaleNat r n + n ≤ δ_deg n ∧
        (k_min n : ℚ) ≤ κ * (n : ℚ) ∧ (δ_deg n : ℚ) ≤ ρ * (n : ℚ) + 1) :
    ∃ (c : ℕ → ℕ → ℕ → ℤ), ∀ᶠ n : ℕ in
      Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1},
      (∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c n i j ≠ 0) ∧
      (∀ d, 1 ≤ d → d < ratScaleNat ω n → laurentCoeff a n (c n) d = 0) ∧
      ∀ (x : Fin (maxActiveRow a n (c n) + h + 1) → ℂ), x 0 ≠ 0 →
        ∃ p ∈ Finset.Icc 0 h, ∃ k ∈ Finset.Icc (k_min n) (ratScaleNat κ n),
          ∑ i : Fin (maxActiveRow a n (c n) + h + 1),
            evalShiftedQ a h n (ratScaleNat r n) p α₀ α₁ (c n) k i.val z₀ * x i ≠ 0 := by
  classical
  refine ⟨siegelCoeff a ω Ω r, ?_⟩
  let gap : ℚ := ((h : ℚ) + 1) * (κ - ρ) + ω - (a : ℚ)
  have hgap : 0 < gap := sub_pos.mpr hslope
  let C : ℕ := (h + 1) + 1 + 3 * ((a + h + 1) * (a + h) / 2)
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℚ) / gap)
  have hK_lt : (C : ℚ) < gap * (K : ℚ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hgap).mp hK
  let N₀ := max (max 1 N_min) K
  have h1 : ∀ᶠ n : ℕ in
      Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1},
      N₀ ≤ n := Filter.mem_inf_of_left (Filter.eventually_ge_atTop N₀)
  have h2 : ∀ᶠ n : ℕ in
      Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1},
      IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1 :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [h1, h2] with n hnN ⟨hadm, hdenκ⟩
  have hnN_min : N_min ≤ n := (le_max_right 1 N_min).trans ((le_max_left _ K).trans hnN)
  have hc := siegelCoeff_not_all_zero hω1 hωΩ hΩa hr1 hadm
  have hlaur := siegelCoeff_laurentCoeff_eq_zero hω1 hωΩ hΩa hr1 hadm
  obtain ⟨hk1, hk_δ, hrn_δ, hk_min_κ, hδ_le⟩ :=
    hk_spec hnN_min hdenκ (isAdmissibleStep_iff.mp hadm).1
  have hω0 : 0 ≤ ω := zero_le_one.trans hω1
  have hκ0 : 0 ≤ κ := by
    have h1 : (1 : ℚ) ≤ (k_min n : ℚ) := by exact_mod_cast hk1
    have hnn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    by_contra hlt; push Not at hlt
    have : κ * (n : ℚ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlt.le hnn
    linarith
  have hκn_q : (ratScaleNat κ n : ℚ) = κ * (n : ℚ) := cast_ratScaleNat_rat hκ0 hdenκ
  have hωn_q : (ratScaleNat ω n : ℚ) = ω * (n : ℚ) :=
    cast_ratScaleNat_rat hω0 (isAdmissibleStep_iff.mp hadm).2.1
  have hk_κ : k_min n ≤ ratScaleNat κ n := by exact_mod_cast hk_min_κ.trans hκn_q.symm.le
  have hKn : (C : ℚ) < gap * (n : ℚ) :=
    hK_lt.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((le_max_right _ K).trans hnN))
      hgap.le)
  have hmult_q : (((h + 1) * δ_deg n + a * n + 1 + 3 * ((a + h + 1) * (a + h) / 2) : ℕ) : ℚ) <
      (((h + 1) * ratScaleNat κ n + ratScaleNat ω n : ℕ) : ℚ) := by
    push_cast; rw [hκn_q, hωn_q]
    have h1 := mul_le_mul_of_nonneg_left hδ_le (by positivity : (0 : ℚ) ≤ (h : ℚ) + 1)
    dsimp only [C, gap] at hKn; push_cast at hKn; linarith
  have hmult : (h + 1) * δ_deg n + a * n + 1 + 3 * ((a + h + 1) * (a + h) / 2) <
      (h + 1) * ratScaleNat κ n + ratScaleNat ω n := by exact_mod_cast hmult_q
  exact ⟨hc, hlaur, fun x hx0 ↦ exists_nonzero_shiftedQ_form_of_ne_zero hα₀ hz₀0 hz₀1 hk1 hk_κ
    hk_δ hrn_δ hmult hc hlaur x hx0⟩

/-- Multiplicity application for odd zeta values (`(α₀, α₁) = (1, 1)`): when `1 ≤ r`,
`1 ≤ ω ≤ Ω < a`, `2r < κ`, `(h + 1)(κ - 2r) + ω > a`, and `z₀ ∉ {0, 1}`, for eventually all
admissible `n` with `κ n ∈ ℕ` the Siegel coefficients `c n` are nontrivial, vanish in Laurent
coefficients up to `ωn`, and admit no left-kernel vector `x` with `x 0 ≠ 0` over `0 ≤ p ≤ h` and
`2 * rn + 2 ≤ k ≤ κn`. -/
theorem proposition_three_odd_zeta {a h : ℕ} (_ha : 1 ≤ a) {r κ ω Ω : ℚ}
    (hr1 : 1 ≤ r) (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hκr : 2 * r < κ)
    (hslope : ((h : ℚ) + 1) * (κ - 2 * r) + ω > (a : ℚ))
    {z₀ : ℂ} (hz₀0 : z₀ ≠ 0) (hz₀1 : z₀ ≠ 1) :
    ∃ (c : ℕ → ℕ → ℕ → ℤ), ∀ᶠ n : ℕ in
      Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1},
      (∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c n i j ≠ 0) ∧
      (∀ d, 1 ≤ d → d < ratScaleNat ω n → laurentCoeff a n (c n) d = 0) ∧
      ∀ (x : Fin (maxActiveRow a n (c n) + h + 1) → ℂ), x 0 ≠ 0 →
        ∃ p ∈ Finset.Icc 0 h, ∃ k ∈ Finset.Icc (2 * ratScaleNat r n + 2) (ratScaleNat κ n),
          ∑ i : Fin (maxActiveRow a n (c n) + h + 1),
            evalShiftedQ a h n (ratScaleNat r n) p 1 1 (c n) k i.val z₀ * x i ≠ 0 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hκ_pos : 0 < κ - 2 * r := sub_pos.mpr hκr
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 : ℚ) / (κ - 2 * r))
  have hN₁_lt : (2 : ℚ) < (κ - 2 * r) * (N₁ : ℚ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hκ_pos).mp hN₁
  exact proposition_three_engine hr1 hω1 hωΩ hΩa (α₀ := 1) (α₁ := 1) one_ne_zero
    hz₀0 hz₀1 (ρ := 2 * r) hκr hslope
    (fun n ↦ 2 * ratScaleNat r n + 2) (fun n ↦ 2 * ratScaleNat r n) (max 1 N₁)
    fun {n} hn _ hdenr ↦ by
      have hnN₁ : (N₁ : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr ((le_max_right 1 N₁).trans hn)
      have hrn_q : (ratScaleNat r n : ℚ) = r * (n : ℚ) := cast_ratScaleNat_rat hr0 hdenr
      have h1 : (n : ℚ) ≤ (ratScaleNat r n : ℚ) := by
        rw [hrn_q]; exact le_mul_of_one_le_left (Nat.cast_nonneg n) hr1
      have hnat : n ≤ ratScaleNat r n := by exact_mod_cast h1
      refine ⟨by omega, le_rfl, by omega, ?_, ?_⟩
      · have : (2 : ℚ) < (κ - 2 * r) * (n : ℚ) :=
          hN₁_lt.trans_le (mul_le_mul_of_nonneg_left hnN₁ hκ_pos.le)
        push_cast; rw [hrn_q]; linarith
      · push_cast; rw [hrn_q]; linarith

/-- Multiplicity application for polylogarithms (`(α₀, α₁) = (1, 0)`): when `1 ≤ r`,
`1 ≤ ω ≤ Ω < a`, `r + 1 < κ`, `(h + 1)(κ - r - 1) + ω > a`, and `z₀ ∉ {0, 1}`, for eventually
all admissible `n` with `κ n ∈ ℕ` the Siegel coefficients `c n` are nontrivial, vanish in Laurent
coefficients up to `ωn`, and admit no left-kernel vector `x` with `x 0 ≠ 0` over `0 ≤ p ≤ h` and
`rn + n + 1 ≤ k ≤ κn`. -/
theorem proposition_three_polylog {a h : ℕ} (_ha : 1 ≤ a) {r κ ω Ω : ℚ}
    (hr1 : 1 ≤ r) (hω1 : 1 ≤ ω) (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hκr : r + 1 < κ)
    (hslope : ((h : ℚ) + 1) * (κ - r - 1) + ω > (a : ℚ))
    {z₀ : ℂ} (hz₀0 : z₀ ≠ 0) (hz₀1 : z₀ ≠ 1) :
    ∃ (c : ℕ → ℕ → ℕ → ℤ), ∀ᶠ n : ℕ in
      Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1},
      (∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c n i j ≠ 0) ∧
      (∀ d, 1 ≤ d → d < ratScaleNat ω n → laurentCoeff a n (c n) d = 0) ∧
      ∀ (x : Fin (maxActiveRow a n (c n) + h + 1) → ℂ), x 0 ≠ 0 →
        ∃ p ∈ Finset.Icc 0 h, ∃ k ∈ Finset.Icc (ratScaleNat r n + n + 1) (ratScaleNat κ n),
          ∑ i : Fin (maxActiveRow a n (c n) + h + 1),
            evalShiftedQ a h n (ratScaleNat r n) p 1 0 (c n) k i.val z₀ * x i ≠ 0 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hκ_pos : 0 < κ - (r + 1) := sub_pos.mpr hκr
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 : ℚ) / (κ - (r + 1)))
  have hN₁_lt : (1 : ℚ) < (κ - (r + 1)) * (N₁ : ℚ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hκ_pos).mp hN₁
  have hslope' : ((h : ℚ) + 1) * (κ - (r + 1)) + ω > (a : ℚ) := by linarith
  exact proposition_three_engine hr1 hω1 hωΩ hΩa (α₀ := 1) (α₁ := 0) one_ne_zero
    hz₀0 hz₀1 (ρ := r + 1) hκr hslope'
    (fun n ↦ ratScaleNat r n + n + 1) (fun n ↦ ratScaleNat r n + n) (max 1 N₁)
    fun {n} hn _ hdenr ↦ by
      have hnN₁ : (N₁ : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr ((le_max_right 1 N₁).trans hn)
      have hrn_q : (ratScaleNat r n : ℚ) = r * (n : ℚ) := cast_ratScaleNat_rat hr0 hdenr
      refine ⟨by omega, by omega, le_rfl, ?_, ?_⟩
      · have : (1 : ℚ) < (κ - (r + 1)) * (n : ℚ) :=
          hN₁_lt.trans_le (mul_le_mul_of_nonneg_left hnN₁ hκ_pos.le)
        push_cast; rw [hrn_q]; linarith
      · push_cast; rw [hrn_q]; linarith

/-! ## Rank-`m` Submatrix and Cofactor Extraction -/

/-- Given a finite family of row-length-`m + 1` vectors `V : I → Fin (m + 1) → F` over a field `F`
such that no vector `x` in the right kernel of all `V u` has `x 0 ≠ 0`, there exist `rk` indices
(`1 ≤ rk ≤ m + 1`), a `rk × rk` invertible matrix `M` formed from `rk` rows (`rows 0 = 0`) and
`rk` columns `cols`, and a scalar vector `y : Fin rk → F` (`y = M.adjugate.col 0`) satisfying:
* `∑ j, V (cols j) 0 * y j = M.det ≠ 0`, and
* `∑ j, V (cols j) i * y j = 0` for all `i ≠ 0` (`1 ≤ i ≤ m`). -/
theorem exists_rank_submatrix_and_cofactor_of_row_zero_indep {F : Type*} [Field F]
    {I : Type*} [Finite I] {m : ℕ} (V : I → Fin (m + 1) → F)
    (hcol0 : ∀ x : Fin (m + 1) → F, (∀ u : I, ∑ i : Fin (m + 1), V u i * x i = 0) → x 0 = 0) :
    ∃ (rk : ℕ) (_ : 1 ≤ rk) (_ : rk ≤ m + 1) (cols : Fin rk → I) (rows : Fin rk → Fin (m + 1)),
      rows ⟨0, by omega⟩ = 0 ∧
      let M : Matrix (Fin rk) (Fin rk) F := Matrix.of fun a b ↦ V (cols b) (rows a)
      M.det ≠ 0 ∧
      ∃ y : Fin rk → F,
        (∑ j : Fin rk, V (cols j) 0 * y j) = M.det ∧
        ∀ i : Fin (m + 1), i ≠ 0 → (∑ j : Fin rk, V (cols j) i * y j) = 0 := by
  classical
  let Vspan : Submodule F (Fin (m + 1) → F) := Submodule.span F (Set.range V)
  have he0_mem : Pi.single (0 : Fin (m + 1)) (1 : F) ∈ Vspan := by
    by_contra hnot; obtain ⟨φ, hφ_ne, hV_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
    refine hφ_ne (hcol0 (fun i ↦ φ (Pi.single i 1)) fun u ↦ ?_)
    have hφ0 : φ (V u) = 0 := LinearMap.mem_ker.mp (hV_ker (Submodule.subset_span ⟨u, rfl⟩))
    have hpi : V u = ∑ i : Fin (m + 1), V u i • Pi.single i (1 : F) := by
      ext k; simp [Finset.sum_apply, smul_eq_mul, Pi.single_apply]
    rw [hpi, map_sum] at hφ0; simpa [map_smul, smul_eq_mul] using hφ0
  let rk : ℕ := Module.finrank F Vspan
  have hrk_pos : 1 ≤ rk := Nat.succ_le_iff.mpr <| Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨Pi.single 0 1, he0_mem⟩, fun h0 ↦ by
      simpa using congrArg (fun z : Vspan ↦ (z : Fin (m + 1) → F) 0) h0⟩
  have hrk_le : rk ≤ m + 1 := by
    simpa [rk] using (Submodule.finrank_le Vspan).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let V_sub : Set.range V → Vspan := fun v ↦ ⟨v.1, Submodule.subset_span v.2⟩
  have hV_sub_span : (⊤ : Submodule F Vspan) ≤ Submodule.span F (Set.range V_sub) := by
    rw [top_le_iff]; refine Submodule.map_injective_of_injective Vspan.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp,
      show Set.range (Vspan.subtype ∘ V_sub) = Set.range V by ext v; simp [V_sub]]
  let bc := Module.Basis.ofSpan hV_sub_span
  have hs_fin : ((linearIndepOn_empty F id).extend (Set.empty_subset (Set.range V_sub))).Finite :=
    (Set.finite_range fun u : I ↦ V_sub ⟨V u, ⟨u, rfl⟩⟩).subset (by
      rw [show Set.range (fun u : I ↦ V_sub ⟨V u, ⟨u, rfl⟩⟩) = Set.range V_sub by
        ext v; constructor
        · rintro ⟨u, rfl⟩; exact ⟨⟨V u, ⟨u, rfl⟩⟩, rfl⟩
        · rintro ⟨⟨_, u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩]
      exact (linearIndepOn_empty F id).extend_subset _)
  let instFin1 :
      Fintype ↑((linearIndepOn_empty F id).extend (Set.empty_subset (Set.range V_sub))) :=
    hs_fin.fintype
  let e := (Fintype.equivFinOfCardEq (show Fintype.card _ = rk by
    rw [← Module.finrank_eq_card_basis bc])).symm
  have hmem_bc : ∀ j : Fin rk, (bc (e j) : Fin (m + 1) → F) ∈ Set.range V := fun j ↦ by
    obtain ⟨v, hv⟩ := Module.Basis.ofSpan_subset hV_sub_span ⟨e j, rfl⟩; rw [← hv]; exact v.2
  choose cols hcols using hmem_bc
  let B : Matrix (Fin (m + 1)) (Fin rk) F := Matrix.of fun i j ↦ V (cols j) i
  have hB_col : ∀ j : Fin rk, B.col j = (bc (e j) : Fin (m + 1) → F) := fun j ↦
    funext fun i ↦ hcols j ▸ rfl
  have he0_B : Pi.single (0 : Fin (m + 1)) (1 : F) ∈ Submodule.span F (Set.range B.col) := by
    have h1 : (⟨Pi.single (0 : Fin (m + 1)) (1 : F), he0_mem⟩ : Vspan) ∈
        Submodule.span F (Set.range (fun j : Fin rk ↦ bc (e j))) := by
      rw [show Set.range (fun j : Fin rk ↦ bc (e j)) = Set.range bc by
        ext v; constructor
        · rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩
        · rintro ⟨s, rfl⟩; exact ⟨e.symm s, by simp⟩, bc.span_eq]; trivial
    have h2 := Submodule.apply_mem_span_image_of_mem_span Vspan.subtype h1
    rwa [show Vspan.subtype '' Set.range (fun j : Fin rk ↦ bc (e j)) = Set.range B.col by
      ext v; constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, hB_col j⟩
      · rintro ⟨j, rfl⟩; exact ⟨bc (e j), ⟨j, rfl⟩, (hB_col j).symm⟩] at h2
  obtain ⟨y₀_map, hy₀_eq⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp he0_B
  have hrow0_ne : B.row 0 ≠ 0 := fun h0 ↦ by
    have h1 : ∑ j : Fin rk, y₀_map j * V (cols j) 0 = 1 := by
      simpa [B, Finset.sum_apply, smul_eq_mul] using congr_fun hy₀_eq 0
    have h0' : ∑ j : Fin rk, y₀_map j * V (cols j) 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hj := congr_fun h0 j
      simp only [B, Matrix.row_apply, Matrix.of_apply, Pi.zero_apply] at hj; rw [hj, mul_zero]
    exact one_ne_zero (h1.symm.trans h0')
  have hB_rank : B.rank = rk := by
    rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span F (Set.range B.col) = Vspan from
      le_antisymm (Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩; rw [hB_col j]; exact (bc (e j)).2)) (by
        rw [← Submodule.map_subtype_top Vspan, ← bc.span_eq, Submodule.map_span]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨e.symm idx, by rw [hB_col]; simp [e]⟩)]
  have hB_row_span : (⊤ : Submodule F (Fin rk → F)) ≤ Submodule.span F (Set.range B.row) :=
    (Submodule.eq_top_of_finrank_eq (by
      rw [← Matrix.rank_eq_finrank_span_row B, hB_rank, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin])).ge
  have hsing_li : LinearIndepOn F id ({B.row 0} : Set (Fin rk → F)) := by
    rw [linearIndepOn_singleton_iff]; exact hrow0_ne
  let hsing_sub : ({B.row 0} : Set (Fin rk → F)) ⊆ Set.range B.row :=
    Set.singleton_subset_iff.mpr (Set.mem_range_self 0)
  let br := Module.Basis.extendLe hsing_li hsing_sub hB_row_span
  have hs_row_fin : (hsing_li.extend hsing_sub).Finite :=
    (Set.finite_range B.row).subset (hsing_li.extend_subset _)
  let instFin2 : Fintype ↑(hsing_li.extend hsing_sub) := hs_row_fin.fintype
  have hrow0_mem : B.row 0 ∈ hsing_li.extend hsing_sub :=
    hsing_li.subset_extend _ (Set.mem_singleton (B.row 0))
  let e_row_base : Fin rk ≃ ↑(hsing_li.extend hsing_sub) :=
    (Fintype.equivFinOfCardEq (show Fintype.card _ = rk by
      rw [← Module.finrank_eq_card_basis br, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin])).symm
  let e_row : Fin rk ≃ ↑(hsing_li.extend hsing_sub) :=
    (Equiv.swap ⟨0, hrk_pos⟩ (e_row_base.symm ⟨B.row 0, hrow0_mem⟩)).trans e_row_base
  have he_row_0 : (br (e_row ⟨0, hrk_pos⟩) : Fin rk → F) = B.row 0 := by
    rw [show e_row ⟨0, hrk_pos⟩ = ⟨B.row 0, hrow0_mem⟩ by simp [e_row],
      Module.Basis.extendLe_apply_self]
  choose rows_raw hrows_raw using fun a : Fin rk ↦
    Module.Basis.extendLe_subset hsing_li hsing_sub hB_row_span ⟨e_row a, rfl⟩
  let rows : Fin rk → Fin (m + 1) := fun a ↦ if a = ⟨0, hrk_pos⟩ then 0 else rows_raw a
  have hrows0 : rows ⟨0, hrk_pos⟩ = 0 := by simp [rows]
  let M : Matrix (Fin rk) (Fin rk) F := Matrix.of fun a b ↦ V (cols b) (rows a)
  have hM_row_li : LinearIndependent F M.row := by
    rw [show M.row = fun a ↦ br (e_row a) from funext fun a ↦ funext fun b ↦ by
      dsimp only [M, Matrix.row_apply, Matrix.of_apply, rows]
      split_ifs with ha0; · rw [ha0, he_row_0]; rfl
      · exact congr_fun (hrows_raw a) b]
    exact br.linearIndependent.comp e_row e_row.injective
  have hM_unit : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hM_row_li
  have hM_det : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit).ne_zero
  let y : Fin rk → F := fun j ↦ M.adjugate j ⟨0, hrk_pos⟩
  have hMy : M *ᵥ y = Pi.single ⟨0, hrk_pos⟩ M.det := by
    ext a; have hma := congr_fun (congr_fun (Matrix.mul_adjugate M) a) ⟨0, hrk_pos⟩
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hma
    simpa [y, Matrix.mulVec, dotProduct, Pi.single_apply] using hma
  have hy₀_row : ∀ r : Fin (m + 1),
      ∑ b : Fin rk, y₀_map b * V (cols b) r = (Pi.single 0 1 : Fin (m + 1) → F) r := fun r ↦ by
    have hr := congr_fun hy₀_eq r; rw [Finset.sum_apply] at hr; rw [← hr]
    exact Finset.sum_congr rfl fun b _ ↦ by
      change y₀_map b * V (cols b) r = (y₀_map b • B.col b) r; simp [B, smul_eq_mul, mul_comm]
  have hMy₀ : M *ᵥ (fun j ↦ M.det * y₀_map j) = Pi.single ⟨0, hrk_pos⟩ M.det := by
    ext a
    have hdot : ∑ b : Fin rk, M a b * (M.det * y₀_map b) =
        M.det * ∑ b : Fin rk, y₀_map b * V (cols b) (rows a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by simp [M]; ring
    rw [Matrix.mulVec, dotProduct, hdot, hy₀_row (rows a)]
    by_cases ha : a = ⟨0, hrk_pos⟩
    · subst ha; simp [hrows0]
    · simp only [Pi.single_apply, ha, ↓reduceIte]
      simp [show rows a ≠ 0 from fun heq ↦
        ha (hM_row_li.injective (by ext b; simp [M, heq, hrows0]))]
  have hy_eq : y = fun j ↦ M.det * y₀_map j :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hM_unit) (hMy.trans hMy₀.symm)
  refine ⟨rk, hrk_pos, hrk_le, cols, rows, hrows0, hM_det, y,
    by simpa [M, hrows0, Matrix.mulVec, dotProduct] using congr_fun hMy ⟨0, hrk_pos⟩,
    fun i hi0 ↦ ?_⟩
  have hcomb := hy₀_row i; simp only [Pi.single_apply, hi0, ↓reduceIte] at hcomb
  calc ∑ j : Fin rk, V (cols j) i * y j
      = M.det * ∑ j : Fin rk, y₀_map j * V (cols j) i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_eq]; ring
    _ = 0 := by rw [hcomb, mul_zero]

private lemma scaled_evalShiftedQ_row_zero_indep {a h n rn : ℕ} {α₀ α₁ : ℤ} {c : ℕ → ℕ → ℤ}
    {k_min κn : ℕ} (scale : ℕ → ℕ → ℂ) (hscale : ∀ p k, scale p k ≠ 0) (z₀ : ℂ)
    (hcol0 : ∀ x : Fin (maxActiveRow a n c + h + 1) → ℂ,
      (∀ p ∈ Finset.Icc 0 h, ∀ k ∈ Finset.Icc k_min κn,
        ∑ i : Fin (maxActiveRow a n c + h + 1),
          evalShiftedQ a h n rn p α₀ α₁ c k i.val z₀ * x i = 0) → x 0 = 0) :
    ∀ x : Fin (maxActiveRow a n c + h + 1) → ℂ,
      (∀ u : ↑((Finset.Icc 0 h) ×ˢ (Finset.Icc k_min κn)),
        ∑ i : Fin (maxActiveRow a n c + h + 1),
          (scale u.1.1 u.1.2 *
            evalShiftedQ a h n rn u.1.1 α₀ α₁ c u.1.2 i.val z₀) * x i = 0) → x 0 = 0 := by
  intro x hx; refine hcol0 x fun p hp k hk ↦ ?_
  have h0 := hx ⟨(p, k), Finset.mem_product.mpr ⟨hp, hk⟩⟩
  have hsum : ∑ i : Fin (maxActiveRow a n c + h + 1),
      (scale p k * evalShiftedQ a h n rn p α₀ α₁ c k i.val z₀) * x i =
      scale p k * ∑ i : Fin (maxActiveRow a n c + h + 1),
        evalShiftedQ a h n rn p α₀ α₁ c k i.val z₀ * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum] at h0; exact (mul_eq_zero.mp h0).resolve_left (hscale p k)

/-- Cofactor vector extraction specialized to `evalShiftedQ`: when no left-kernel vector `x`
with `x 0 ≠ 0` exists over `0 ≤ p ≤ h` and `k_min ≤ k ≤ κn`, there exist `rk` (`1 ≤ rk ≤ b + h`)
columns `(p_col j, k_col j)` and cofactors `y : Fin rk → ℂ` such that
`∑ j, scale (p_col j) (k_col j) * evalShiftedQ a h n rn (p_col j) α₀ α₁ c (k_col j) 0 z₀ * y j`
is nonzero while every positive row `1 ≤ i ≤ b + h` is annihilated by `y`. -/
theorem exists_cofactor_annihilating_pos_rows {a h n rn : ℕ} {α₀ α₁ : ℤ} {c : ℕ → ℕ → ℤ}
    {k_min κn : ℕ} (scale : ℕ → ℕ → ℂ) (hscale : ∀ p k, scale p k ≠ 0) (z₀ : ℂ)
    (hcol0 : ∀ x : Fin (maxActiveRow a n c + h + 1) → ℂ,
      (∀ p ∈ Finset.Icc 0 h, ∀ k ∈ Finset.Icc k_min κn,
        ∑ i : Fin (maxActiveRow a n c + h + 1),
          evalShiftedQ a h n rn p α₀ α₁ c k i.val z₀ * x i = 0) → x 0 = 0) :
    ∃ (rk : ℕ) (_ : 1 ≤ rk) (_ : rk ≤ maxActiveRow a n c + h + 1)
      (p_col k_col : Fin rk → ℕ),
      (∀ j, p_col j ∈ Finset.Icc 0 h) ∧
      (∀ j, k_col j ∈ Finset.Icc k_min κn) ∧
      ∃ y : Fin rk → ℂ,
        (∑ j : Fin rk, scale (p_col j) (k_col j) *
          evalShiftedQ a h n rn (p_col j) α₀ α₁ c (k_col j) 0 z₀ * y j) ≠ 0 ∧
        ∀ i : Fin (maxActiveRow a n c + h + 1), i ≠ 0 →
          (∑ j : Fin rk, scale (p_col j) (k_col j) *
            evalShiftedQ a h n rn (p_col j) α₀ α₁ c (k_col j) i.val z₀ * y j) = 0 := by
  let V : ↑((Finset.Icc 0 h) ×ˢ (Finset.Icc k_min κn)) →
      Fin (maxActiveRow a n c + h + 1) → ℂ := fun u i ↦
    scale u.1.1 u.1.2 * evalShiftedQ a h n rn u.1.1 α₀ α₁ c u.1.2 i.val z₀
  obtain ⟨rk, hrk1, hrkle, cols, _, _, hM_det, y, hy0, hypos⟩ :=
    exists_rank_submatrix_and_cofactor_of_row_zero_indep V
      (scaled_evalShiftedQ_row_zero_indep scale hscale z₀ hcol0)
  refine ⟨rk, hrk1, hrkle, fun j ↦ (cols j).1.1, fun j ↦ (cols j).1.2,
    fun j ↦ (Finset.mem_product.mp (cols j).2).1,
    fun j ↦ (Finset.mem_product.mp (cols j).2).2, y, ?_, ?_⟩
  · dsimp only [V] at hy0 hM_det ⊢; simp only [Fin.val_zero] at hy0; rw [hy0]; exact hM_det
  · intro i hi0; simpa [V] using hypos i hi0

/-- Square invertible `rk × rk` scaled submatrix extraction from `evalShiftedQ` with `rows 0 = 0`
and nonzero cofactor combination on row `0`. -/
theorem exists_invertible_scaled_shiftedQ_rowSubmatrix {a h n rn : ℕ} {α₀ α₁ : ℤ}
    {c : ℕ → ℕ → ℤ} {k_min κn : ℕ} (scale : ℕ → ℕ → ℂ) (hscale : ∀ p k, scale p k ≠ 0)
    (z₀ : ℂ)
    (hcol0 : ∀ x : Fin (maxActiveRow a n c + h + 1) → ℂ,
      (∀ p ∈ Finset.Icc 0 h, ∀ k ∈ Finset.Icc k_min κn,
        ∑ i : Fin (maxActiveRow a n c + h + 1),
          evalShiftedQ a h n rn p α₀ α₁ c k i.val z₀ * x i = 0) → x 0 = 0) :
    ∃ (rk : ℕ) (hrk : 1 ≤ rk) (_ : rk ≤ maxActiveRow a n c + h + 1)
      (p_col k_col : Fin rk → ℕ) (rows : Fin rk → Fin (maxActiveRow a n c + h + 1)),
      rows ⟨0, hrk⟩ = 0 ∧
      (∀ j, p_col j ∈ Finset.Icc 0 h) ∧
      (∀ j, k_col j ∈ Finset.Icc k_min κn) ∧
      (Matrix.of fun a' j : Fin rk ↦
        scale (p_col j) (k_col j) *
          evalShiftedQ a h n rn (p_col j) α₀ α₁ c (k_col j) (rows a').val z₀).det ≠ 0 := by
  let V : ↑((Finset.Icc 0 h) ×ˢ (Finset.Icc k_min κn)) →
      Fin (maxActiveRow a n c + h + 1) → ℂ := fun u i ↦
    scale u.1.1 u.1.2 * evalShiftedQ a h n rn u.1.1 α₀ α₁ c u.1.2 i.val z₀
  obtain ⟨rk, hrk1, hrkle, cols, rows, hrows0, hM_det, _⟩ :=
    exists_rank_submatrix_and_cofactor_of_row_zero_indep V
      (scaled_evalShiftedQ_row_zero_indep scale hscale z₀ hcol0)
  exact ⟨rk, hrk1, hrkle, fun j ↦ (cols j).1.1, fun j ↦ (cols j).1.2, rows, hrows0,
    fun j ↦ (Finset.mem_product.mp (cols j).2).1,
    fun j ↦ (Finset.mem_product.mp (cols j).2).2, hM_det⟩

/-! ## Necessity of the Slope Inequality -/

private lemma initPoly_add_table (n : ℕ) (f g : ℕ → ℕ → ℚ) (i : ℕ) :
    initPoly n (fun i' j' ↦ f i' j' + g i' j') i = initPoly n f i + initPoly n g i := by
  ext j; simp only [coeff_initPoly, Polynomial.coeff_add]; split_ifs <;> ring

private lemma initPoly_smul_table (n : ℕ) (q : ℚ) (f : ℕ → ℕ → ℚ) (i : ℕ) :
    initPoly n (fun i' j' ↦ q * f i' j') i = Polynomial.C q * initPoly n f i := by
  ext j; simp only [coeff_initPoly, Polynomial.coeff_C_mul]; split_ifs <;> ring

private lemma clearedPolyPos_out (A N : ℕ) (f : ℕ → ℕ → ℚ) :
    ∀ k i : ℕ, ¬ (1 ≤ i ∧ i ≤ A) → clearedPolyPos A N f k i = 0
  | 0, _, _ => clearedPolyPos_zero_left A N f _
  | 1, i, h => if hi0 : i = 0 then hi0 ▸ clearedPolyPos_zero_index A N f 1 else
      clearedPolyPos_eq_zero_of_gt A N f 1 (by omega)
  | k + 2, i, h => if hi0 : i = 0 then hi0 ▸ clearedPolyPos_zero_index A N f (k + 2) else
      clearedPolyPos_eq_zero_of_gt A N f (k + 2) (by omega)

private lemma clearedPolyPos_add_table (A N : ℕ) (f g : ℕ → ℕ → ℚ) :
    ∀ k i : ℕ, clearedPolyPos A N (fun i' j' ↦ f i' j' + g i' j') k i =
      clearedPolyPos A N f k i + clearedPolyPos A N g k i
  | 0, _ => by simp
  | 1, i => if h : 1 ≤ i ∧ i ≤ A then by simp only [clearedPolyPos_one A N _ h.1 h.2,
      initPoly_add_table] else by simp [clearedPolyPos_out A N _ 1 i h]
  | k + 2, i => if h : 1 ≤ i ∧ i ≤ A then by
      rw [clearedPolyPos_succ A N _ (by omega) h.1 h.2, clearedPolyPos_succ A N f (by omega) h.1
        h.2, clearedPolyPos_succ A N g (by omega) h.1 h.2, clearedPolyPos_add_table A N f g
        (k + 1) i, clearedPolyPos_add_table A N f g (k + 1) (i + 1), Polynomial.derivative_add]
      ring
    else by simp [clearedPolyPos_out A N _ (k + 2) i h]

private lemma clearedPolyPos_smul_table (A N : ℕ) (q : ℚ) (f : ℕ → ℕ → ℚ) :
    ∀ k i : ℕ, clearedPolyPos A N (fun i' j' ↦ q * f i' j') k i =
      Polynomial.C q * clearedPolyPos A N f k i
  | 0, _ => by simp
  | 1, i => if h : 1 ≤ i ∧ i ≤ A then by simp only [clearedPolyPos_one A N _ h.1 h.2,
      initPoly_smul_table] else by simp [clearedPolyPos_out A N _ 1 i h]
  | k + 2, i => if h : 1 ≤ i ∧ i ≤ A then by
      rw [clearedPolyPos_succ A N _ (by omega) h.1 h.2, clearedPolyPos_succ A N f (by omega) h.1
        h.2, clearedPolyPos_smul_table A N q f (k + 1) i,
        clearedPolyPos_smul_table A N q f (k + 1) (i + 1), Polynomial.derivative_C_mul]; ring
    else by simp [clearedPolyPos_out A N _ (k + 2) i h]

private lemma clearedPolyZero_add_table (A N : ℕ) (α₀ α₁ : ℤ) (f g : ℕ → ℕ → ℚ) :
    ∀ k : ℕ, clearedPolyZero A N α₀ α₁ (fun i' j' ↦ f i' j' + g i' j') k =
      clearedPolyZero A N α₀ α₁ f k + clearedPolyZero A N α₀ α₁ g k
  | 0 => by simp | 1 => by simp
  | k + 2 => by
    rw [clearedPolyZero_succ A N α₀ α₁ _ (by omega), clearedPolyZero_succ A N α₀ α₁ f (by omega),
      clearedPolyZero_succ A N α₀ α₁ g (by omega), clearedPolyZero_add_table A N α₀ α₁ f g
      (k + 1), clearedPolyPos_add_table A N f g (k + 1) 1, Polynomial.derivative_add]; ring

private lemma clearedPolyZero_smul_table (A N : ℕ) (α₀ α₁ : ℤ) (q : ℚ) (f : ℕ → ℕ → ℚ) :
    ∀ k : ℕ, clearedPolyZero A N α₀ α₁ (fun i' j' ↦ q * f i' j') k =
      Polynomial.C q * clearedPolyZero A N α₀ α₁ f k
  | 0 => by simp | 1 => by simp
  | k + 2 => by
    rw [clearedPolyZero_succ A N α₀ α₁ _ (by omega), clearedPolyZero_succ A N α₀ α₁ f (by omega),
      clearedPolyZero_smul_table A N α₀ α₁ q f (k + 1),
      clearedPolyPos_smul_table A N q f (k + 1) 1, Polynomial.derivative_C_mul]; ring

private noncomputable def shiftTableQ (a rn p : ℕ) (f : ℕ → ℕ → ℚ) (n i' j' : ℕ) : ℚ :=
  if p + 1 ≤ i' ∧ i' ≤ a + p ∧ rn ≤ j' ∧ j' ≤ rn + n then
    f (i' - p) (j' - rn) * (-1 : ℚ) ^ p * ((i' - p).ascFactorial p : ℚ) else 0

private lemma shiftTableQ_add (a n rn p : ℕ) (f g : ℕ → ℕ → ℚ) :
    shiftTableQ a rn p (fun i j ↦ f i j + g i j) n =
      fun i' j' ↦ shiftTableQ a rn p f n i' j' + shiftTableQ a rn p g n i' j' := by
  funext i' j'; simp only [shiftTableQ]; split_ifs <;> ring

private lemma shiftTableQ_smul (a n rn p : ℕ) (q : ℚ) (f : ℕ → ℕ → ℚ) :
    shiftTableQ a rn p (fun i j ↦ q * f i j) n =
      fun i' j' ↦ q * shiftTableQ a rn p f n i' j' := by
  funext i' j'; simp only [shiftTableQ]; split_ifs <;> ring

private lemma eval_ratCast_neg1 (P : ℚ[X]) :
    ((P.eval (-1 : ℚ) : ℚ) : ℂ) = (P.map (Rat.castHom ℂ)).eval (-1 : ℂ) := by
  change Rat.castHom ℂ (P.eval (-1 : ℚ)) = _; rw [Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ P (RingHom.id ℚ) (Rat.castHom ℂ) (-1)).trans (by simp)

/-- Necessity of `(h + 1)(κ - 2r) + ω > a`: if `(h + 1)(κ - 2r) + ω < a`, `2r < κ`, `1 ≤ ω`,
and `1 ≤ r`, then for any hypothetical rational values `ξ : ℕ → ℚ` of `(1 - (-1)^i) Li_i(-1)`,
for all sufficiently large `n` with `r n, ω n, κ n ∈ ℕ` there exists a nonzero integer table
`c : ℕ → ℕ → ℤ` vanishing in Laurent coefficients `< ωn` and simultaneously annihilating all
linear forms `0 ≤ p ≤ h`, `2 * rn + 2 ≤ k ≤ κn`. -/
theorem remark_one_necessity_of_inequality {a h : ℕ} (_ha : 1 ≤ a) {r κ ω : ℚ}
    (hr1 : 1 ≤ r) (hω1 : 1 ≤ ω) (hκr : 2 * r < κ)
    (hbad : ((h : ℚ) + 1) * (κ - 2 * r) + ω < (a : ℚ)) (ξ : ℕ → ℚ) :
    ∀ᶠ n : ℕ in Filter.atTop ⊓
        Filter.principal {n : ℕ | (r * (n : ℚ)).den = 1 ∧ (ω * (n : ℚ)).den = 1 ∧
          (κ * (n : ℚ)).den = 1},
      ∃ c : ℕ → ℕ → ℤ,
        (∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0) ∧
        (∀ d, 1 ≤ d → d < ratScaleNat ω n → laurentCoeff a n c d = 0) ∧
        ∀ p ≤ h, ∀ k ∈ Finset.Icc (2 * ratScaleNat r n + 2) (ratScaleNat κ n),
          evalShiftedQ a h n (ratScaleNat r n) p 1 1 c k 0 (-1) +
            ∑ i ∈ Finset.Icc 1 (a + h),
              evalShiftedQ a h n (ratScaleNat r n) p 1 1 c k i (-1) * (ξ i : ℂ) = 0 := by
  classical
  let gap : ℚ := (a : ℚ) - (((h : ℚ) + 1) * (κ - 2 * r) + ω)
  have hgap : 0 < gap := sub_pos.mpr hbad
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 : ℚ) / gap)
  have hK_lt : (1 : ℚ) < gap * (K : ℚ) := by rw [mul_comm]; exact (div_lt_iff₀ hgap).mp hK
  let N₀ := max 1 K
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop N₀),
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hnN ⟨hdenr, hdenω, hdenκ⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr1; have hω0 : 0 ≤ ω := zero_le_one.trans hω1
  have hκ0 : 0 ≤ κ := by linarith
  set rn := ratScaleNat r n; set ωn := ratScaleNat ω n; set κn := ratScaleNat κ n
  have hrn_q : (rn : ℚ) = r * (n : ℚ) := cast_ratScaleNat_rat hr0 hdenr
  have hωn_q : (ωn : ℚ) = ω * (n : ℚ) := cast_ratScaleNat_rat hω0 hdenω
  have hκn_q : (κn : ℚ) = κ * (n : ℚ) := cast_ratScaleNat_rat hκ0 hdenκ
  let m_laur := ωn - 1; let m_k := κn + 1 - (2 * rn + 2)
  let dom := Fin a × Fin (n + 1); let cod := Fin m_laur ⊕ (Fin (h + 1) × Fin m_k)
  let toTable : (dom → ℚ) → ℕ → ℕ → ℚ := fun q i j ↦
    if hi : 1 ≤ i ∧ i ≤ a ∧ j ≤ n then q (⟨i - 1, by omega⟩, ⟨j, by omega⟩) else 0
  have htoTable_add : ∀ q₁ q₂ : dom → ℚ,
      toTable (q₁ + q₂) = fun i j ↦ toTable q₁ i j + toTable q₂ i j := fun q₁ q₂ ↦ by
    funext i j; dsimp only [toTable]; split_ifs <;> simp
  have htoTable_smul : ∀ (α : ℚ) (q : dom → ℚ),
      toTable (α • q) = fun i j ↦ α * toTable q i j := fun α q ↦ by
    funext i j; dsimp only [toTable]; split_ifs <;> simp
  let T : (dom → ℚ) →ₗ[ℚ] (cod → ℚ) :=
    { toFun := fun q u ↦ match u with
        | Sum.inl d => ∑ I ∈ Finset.Icc 1 a, ∑ J ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (n + 1), thetaIntCoeff a n 0 0 (d.val + 1) 1 j I J : ℚ) *
              toTable q I J
        | Sum.inr (p, k) =>
            (clearedPolyZero (a + h) (rn + n) 1 1 (shiftTableQ a rn p.val (toTable q) n)
                (2 * rn + 2 + k.val)).eval (-1) / (-(2 : ℚ)) ^ (2 * rn + 1 + k.val) +
            ∑ i ∈ Finset.Icc 1 (a + h),
              ((clearedPolyPos (a + h) (rn + n) (shiftTableQ a rn p.val (toTable q) n)
                (2 * rn + 2 + k.val) i).eval (-1) / (-1 : ℚ) ^ (2 * rn + 1 + k.val)) * ξ i
      map_add' := fun q₁ q₂ ↦ by
        ext u; rcases u with d | ⟨p, k⟩
        · simp only [Pi.add_apply, htoTable_add, mul_add, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, htoTable_add, shiftTableQ_add, clearedPolyZero_add_table,
            clearedPolyPos_add_table, Polynomial.eval_add, add_div, add_mul,
            Finset.sum_add_distrib]; ring
      map_smul' := fun α q ↦ by
        ext u; rcases u with d | ⟨p, k⟩
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, htoTable_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, htoTable_smul,
            shiftTableQ_smul, clearedPolyZero_smul_table, clearedPolyPos_smul_table,
            Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc, mul_assoc, ← Finset.mul_sum]
          ring }
  have hdim_lt : Module.finrank ℚ (cod → ℚ) < Module.finrank ℚ (dom → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      show Fintype.card cod = m_laur + (h + 1) * m_k by simp [cod],
      show Fintype.card dom = a * (n + 1) by simp [dom]]
    have hK_n : (1 : ℚ) < gap * (n : ℚ) := hK_lt.trans_le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((le_max_right 1 K).trans hnN)) hgap.le)
    have hm_laur_le : (m_laur : ℚ) ≤ ω * (n : ℚ) :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hωn_q.le
    have hm_k_le : (m_k : ℚ) ≤ (κ - 2 * r) * (n : ℚ) := by
      dsimp only [m_k]; rcases le_or_gt (2 * rn + 2) (κn + 1) with hle | hlt
      · have : ((κn + 1 - (2 * rn + 2) : ℕ) : ℚ) ≤ (κn : ℚ) - 2 * (rn : ℚ) := by
          rw [Nat.cast_sub hle]; push_cast; linarith
        linarith [hrn_q, hκn_q]
      · rw [show κn + 1 - (2 * rn + 2) = 0 by omega, Nat.cast_zero]
        exact mul_nonneg (sub_nonneg.mpr hκr.le) (Nat.cast_nonneg n)
    have hm1 := mul_le_mul_of_nonneg_left hm_k_le (by positivity : (0 : ℚ) ≤ (h : ℚ) + 1)
    exact_mod_cast (by dsimp only [gap] at hK_n; push_cast at hm1 ⊢; linarith :
      ((m_laur + (h + 1) * m_k : ℕ) : ℚ) < ((a * (n + 1) : ℕ) : ℚ))
  obtain ⟨q, hq_ker, hq_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim_lt)
  let D : ℤ := ∏ u : dom, ((q u).den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos fun u _ ↦ by exact_mod_cast (q u).den_pos
  let c : ℕ → ℕ → ℤ := fun i j ↦
    if hi : 1 ≤ i ∧ i ≤ a ∧ j ≤ n then (D : ℚ) * q (⟨i - 1, by omega⟩, ⟨j, by omega⟩) |> Rat.num
    else 0
  have hc_cast : ∀ i j, (c i j : ℚ) = (D : ℚ) * toTable q i j := fun i j ↦ by
    dsimp only [c, toTable]; split_ifs with hi
    · set u : dom := (⟨i - 1, by omega⟩, ⟨j, by omega⟩)
      have hdvd : (q u).den ∣ D.toNat := by
        have hD_nat : D.toNat = ∏ v : dom, (q v).den := by
          have : (D : ℤ) = ((∏ v : dom, (q v).den : ℕ) : ℤ) := by push_cast; rfl
          rw [this, Int.toNat_natCast]
        rw [hD_nat]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
      rcases hdvd with ⟨k, hk⟩
      have hD_eq : D = ((q u).den : ℤ) * (k : ℤ) := by
        rw [(Int.toNat_of_nonneg hD_pos.le).symm, hk]; push_cast; rfl
      have hq_mul : (D : ℚ) * q u = ((q u).num * (k : ℤ) : ℤ) := by
        rw [hD_eq]; push_cast
        calc ((q u).den : ℚ) * (k : ℚ) * q u = (q u * (q u).den) * (k : ℚ) := by ring
          _ = ((q u).num : ℚ) * (k : ℚ) := by rw [Rat.mul_den_eq_num]
      rw [hq_mul, Rat.num_intCast]
    · simp
  have hc_ne : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0 := by
    have hq_ex : ∃ u : dom, q u ≠ 0 := by
      by_contra h0; push Not at h0; exact hq_ne (funext h0)
    obtain ⟨⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩, hqu⟩ := hq_ex
    refine ⟨i0 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, j0, Finset.mem_range.mpr hj0,
      fun hc0 ↦ hqu ((mul_eq_zero.mp ?_).resolve_left (Int.cast_ne_zero.mpr hD_pos.ne'))⟩
    rw [← show toTable q (i0 + 1) j0 = q (⟨i0, hi0⟩, ⟨j0, hj0⟩) by
      simp [toTable, show 1 ≤ i0 + 1 by omega, show i0 + 1 ≤ a by omega, show j0 ≤ n by omega],
      ← hc_cast (i0 + 1) j0, hc0, Int.cast_zero]
  have hT_zero : T q = 0 := LinearMap.mem_ker.mp hq_ker
  have hlaur : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0 := by
    rcases le_or_gt ωn 1 with hω_le | hω_gt; · intro d hd1 hdlt; omega
    · rw [laurentCoeff_eq_zero_iff_sum_thetaIntCoeff_eq_zero a n ωn c (by omega)]
      intro d hd1 hdlt; have hTd := congr_fun hT_zero (Sum.inl ⟨d - 1, by omega⟩)
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        show (d - 1) + 1 = d by omega] at hTd
      have hD_Td := congrArg ((D : ℚ) * ·) hTd; rw [mul_zero, Finset.mul_sum] at hD_Td
      have hcast_eq : (((∑ I ∈ Finset.Icc 1 a, ∑ J ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n + 1), thetaIntCoeff a n 0 0 d 1 j I J) * c I J : ℤ) : ℚ)) =
          ∑ I ∈ Finset.Icc 1 a, (D : ℚ) * ∑ J ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (n + 1), thetaIntCoeff a n 0 0 d 1 j I J : ℚ) *
              toTable q I J := by
        push_cast; refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by rw [hc_cast I J]; ring
      exact Int.cast_injective (hcast_eq.trans hD_Td)
  refine ⟨c, hc_ne, hlaur, fun p hp k hk ↦ ?_⟩; rw [Finset.mem_Icc] at hk
  have hTk := congr_fun hT_zero
    (Sum.inr (⟨p, Nat.lt_succ_of_le hp⟩, ⟨k - (2 * rn + 2), by omega⟩))
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    show 2 * rn + 2 + (k - (2 * rn + 2)) = k by omega,
    show 2 * rn + 1 + (k - (2 * rn + 2)) = k - 1 by omega] at hTk
  have hD_Tk : ((D : ℚ) : ℂ) * (((clearedPolyZero (a + h) (rn + n) 1 1
      (shiftTableQ a rn p (toTable q) n) k).eval (-1) / (-(2 : ℚ)) ^ (k - 1) +
      ∑ i ∈ Finset.Icc 1 (a + h),
        (clearedPolyPos (a + h) (rn + n) (shiftTableQ a rn p (toTable q) n) k i).eval (-1) /
          (-1 : ℚ) ^ (k - 1) * ξ i : ℚ) : ℂ) = 0 := by
    rw [← Rat.cast_mul, hTk, mul_zero, Rat.cast_zero]
  have htab : (fun i' j' : ℕ ↦ (D : ℚ) * shiftTableQ a rn p (toTable q) n i' j') =
      multShiftedCoeff a n rn p c := by
    funext i' j'; simp only [shiftTableQ, multShiftedCoeff_def]; split_ifs with h
    · rw [hc_cast (i' - p) (j' - rn)]; ring
    · simp
  have hleft : ((D : ℚ) : ℂ) * (((clearedPolyZero (a + h) (rn + n) 1 1
      (shiftTableQ a rn p (toTable q) n) k).eval (-1) / (-(2 : ℚ)) ^ (k - 1) : ℚ) : ℂ) =
      evalShiftedQ a h n rn p 1 1 c k 0 (-1) := by
    have hm : ((D : ℚ) * ((clearedPolyZero (a + h) (rn + n) 1 1
        (shiftTableQ a rn p (toTable q) n) k).eval (-1) / (-(2 : ℚ)) ^ (k - 1))) =
        (clearedPolyZero (a + h) (rn + n) 1 1 (multShiftedCoeff a n rn p c) k).eval (-1) /
          (-(2 : ℚ)) ^ (k - 1) := by
      have hq := congrArg (fun Q : ℚ[X] ↦ Q.eval (-1) / (-(2 : ℚ)) ^ (k - 1))
        ((clearedPolyZero_smul_table (a + h) (rn + n) 1 1 (D : ℚ) _ k).symm.trans (by rw [htab]))
      rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc] at hq; exact hq
    rw [← Rat.cast_mul, hm, evalShiftedQ_zero, evalDiffZero_def]
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_ofNat, eval_ratCast_neg1]
    congr 2; ring
  have hright : ((D : ℚ) : ℂ) * ((∑ i ∈ Finset.Icc 1 (a + h),
      (clearedPolyPos (a + h) (rn + n) (shiftTableQ a rn p (toTable q) n) k i).eval (-1) /
        (-1 : ℚ) ^ (k - 1) * ξ i : ℚ) : ℂ) =
      ∑ i ∈ Finset.Icc 1 (a + h), evalShiftedQ a h n rn p 1 1 c k i (-1) * (ξ i : ℂ) := by
    rw [← Rat.cast_mul, Finset.mul_sum, Rat.cast_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hm : ((D : ℚ) * ((clearedPolyPos (a + h) (rn + n)
        (shiftTableQ a rn p (toTable q) n) k i).eval (-1) / (-1 : ℚ) ^ (k - 1) * ξ i)) =
        (clearedPolyPos (a + h) (rn + n) (multShiftedCoeff a n rn p c) k i).eval (-1) /
          (-1 : ℚ) ^ (k - 1) * ξ i := by
      have hq := congrArg (fun Q : ℚ[X] ↦ Q.eval (-1) / (-1 : ℚ) ^ (k - 1) * ξ i)
        ((clearedPolyPos_smul_table (a + h) (rn + n) (D : ℚ) _ k i).symm.trans (by rw [htab]))
      rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc, mul_assoc] at hq; exact hq
    rw [hm, evalShiftedQ_pos a h n rn p 1 1 c k hi1, evalDiffPos_def]
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      eval_ratCast_neg1]
  rw [Rat.cast_add, mul_add, hleft, hright] at hD_Tk; exact hD_Tk

end Papers.arxiv_2109_10136
