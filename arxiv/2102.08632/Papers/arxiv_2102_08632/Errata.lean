module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08632.ErrataCore
public import Papers.arxiv_2102_08632.Example45
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Statement Discrepancy Counterexamples (Errata 1, 5, and 7) for `arXiv:2102.08632v2`

Genuine-carrier counterexamples on `(Fin 1 → ℝ) × ℝ`, `(Fin 4 → ℝ) × ℝ`, and `(Fin 15 → ℝ) × ℝ`
verifying every standing kernel assumption (`IsSymmetricKernel`, `HasKernelDecay`,
`IsRegularKernel`, `IsIdempotentKernel`, `Continuous`) for the remaining discrepancies in
`arXiv:2102.08632v2` (building on `Papers/arxiv_2102_08632/ErrataCore.lean`, which establishes
Errata 2, 3, 4, 6, and 8):

* `Papers.«arxiv-2102.08632».erratum_lemma3_1_threshold_counterexample`: Lemma 3.1
  (`Random.tex:179-188`).
* `Papers.«arxiv-2102.08632».erratum_example4_5_normalization_counterexample`: Example 4.1
  normalization (`Random.tex:548-563`).
* `Papers.«arxiv-2102.08632».erratum_example4_5_gaussian_and_threshold_counterexample`: Example 4.1
  Gaussian inequalities, constant `b`, and sample threshold (`Random.tex:567-571, 577, 583`).
* `Papers.«arxiv-2102.08632».erratum_remark3_5_covering_counterexample`: Remark 3.5 dimension bound
  and unguarded covering logarithm (`Random.tex:299-319`).
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section Erratum1

private noncomputable abbrev psiErr1 (z : (Fin 1 → ℝ) × ℝ) : ℝ := uTrap14 (z.1 0) * uTrap14 z.2
private noncomputable abbrev latX1 (i : Fin 1 → ℤ) : Fin 1 → ℝ := fun _ ↦ (i 0 : ℝ) / 2
private noncomputable abbrev latY1 (j : ℤ) : ℝ := (j : ℝ) / 2

private lemma half_int_ball_count (t : ℝ) :
    (2 : ℝ≥0∞) ≤ ∑' j : ℤ, (Metric.ball (latY1 j) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∧
      ∑' j : ℤ, (Metric.ball (latY1 j) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ≤ 5 := by
  let k : ℤ := ⌊2 * t⌋
  have hk1 : (k : ℝ) ≤ 2 * t := Int.floor_le (2 * t)
  have hk2 : 2 * t < (k : ℝ) + 1 := Int.lt_floor_add_one (2 * t)
  have hmem : ∀ j : ℤ, t ∈ Metric.ball (latY1 j) 1 ↔ |t - (j : ℝ) / 2| < 1 := fun j ↦ by
    simp [Metric.mem_ball, Real.dist_eq, latY1]
  refine ⟨?_, ?_⟩
  · have h0 : t ∈ Metric.ball (latY1 k) 1 := (hmem k).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h1 : t ∈ Metric.ball (latY1 (k + 1)) 1 :=
      (hmem (k + 1)).mpr (abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
    calc (2 : ℝ≥0∞) = ∑ j ∈ ({k, k + 1} : Finset ℤ),
          (Metric.ball (latY1 j) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
            rw [Finset.sum_pair (by omega), Set.indicator_of_mem h0, Set.indicator_of_mem h1]
            norm_num
      _ ≤ _ := sum_le_tsum _
  · rw [tsum_eq_sum (s := Finset.Icc (k - 2) (k + 2)) fun j hj ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      refine Set.indicator_of_notMem (fun h ↦ ?_) _; have ha := abs_lt.mp ((hmem j).mp h)
      rcases hj with hlt | hgt
      · have hle : (j : ℝ) ≤ (k : ℝ) - 3 := by exact_mod_cast (by omega : j ≤ k - 3)
        linarith
      · have hge : (k : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ j)
        linarith]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun j _ ↦ by
      by_cases h : t ∈ Metric.ball (latY1 j) 1 <;> simp [h]).trans_eq (by
      rw [Finset.sum_const, Int.card_Icc, show k + 2 + 1 - (k - 2) = 5 by omega]; simp)

private lemma cAtom_props (k : ℤ) :
    let c : ℝ := ∫ t in Set.Icc ((k : ℝ) / 2 - 1 / 2) ((k : ℝ) / 2 + 1 / 2), uTrap14 t
    0 ≤ c ∧ c ≤ 1 / 2 ∧ ((k < -8 ∨ 8 < k) → c = 0) := by
  refine ⟨setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by
      rw [uTrap14_def]; exact mul_nonneg (by norm_num) (trap_nonneg 1 4 _),
    ?_, fun hk ↦ setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_⟩
  · have hi : IntegrableOn uTrap14 (Set.Icc ((k : ℝ) / 2 - 1 / 2) ((k : ℝ) / 2 + 1 / 2)) :=
      uTrap14_props.1.continuousOn.integrableOn_compact isCompact_Icc
    exact (setIntegral_mono_on hi (integrableOn_const (C := (1 / 2 : ℝ))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc fun t _ ↦
      (abs_le.mp (uTrap14_props.2.2.1 t)).2).trans_eq (by rw [setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring)
  · rw [Set.mem_Icc] at ht; rw [uTrap14_def]
    have h4 : 4 ≤ |t| := hk.elim
      (fun h ↦ by have : (k : ℝ) ≤ -9 := by exact_mod_cast (by omega : k ≤ -9)
                  exact (by linarith : (4 : ℝ) ≤ -t).trans (neg_le_abs t))
      (fun h ↦ by have : (9 : ℝ) ≤ k := by exact_mod_cast (by omega : 9 ≤ k)
                  exact (by linarith : (4 : ℝ) ≤ t).trans (le_abs_self t))
    rw [trap_eq_zero_of_le_abs (by norm_num) h4, mul_zero]

private lemma mixedSeqNorm_two_bounds {g : (Fin 1 → ℤ) × ℤ → ℝ} {M : ℤ} (hM : 0 ≤ M) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i j, |g (i, j)| ≤ B)
    (hsupp : ∀ i j, (i 0 < -M ∨ M < i 0) ∨ (j < -M ∨ M < j) → g (i, j) = 0) :
    |g (0, 0)| ≤ mixedSeqNorm g 2 2 ∧ mixedSeqNorm g 2 2 ≤ (2 * (M : ℝ) + 1) * B := by
  let N : ℕ := (M + 1 - -M).toNat
  have hN_card : (Finset.Icc (-M) M).card = N := Int.card_Icc (-M) M
  have hN_cast : (N : ℝ) = 2 * (M : ℝ) + 1 := by
    have hZ : (N : ℤ) = 2 * M + 1 := by dsimp [N]; rw [Int.toNat_of_nonneg (by omega)]; omega
    exact_mod_cast hZ
  rw [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def,
    eMixedSeqNorm_eq_tsum g (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
  have hterm : ∀ i j, ‖g (i, j)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := fun i j ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2)
  have hrow : ∀ j : ℤ,
      ∑' i : Fin 1 → ℤ, ‖g (i, j)‖ₑ ^ (2 : ℝ) ≤ (N : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) := fun j ↦ by
    rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq,
      tsum_eq_sum (s := Finset.Icc (-M) M) fun k hk ↦ by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rw [hsupp _ j (Or.inl hk), eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]]
    exact (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (B ^ 2)) fun _ _ ↦ hterm _ j).trans_eq
      (by rw [Finset.sum_const, hN_card, nsmul_eq_mul])
  have hhi : (∑' j : ℤ, ∑' i : Fin 1 → ℤ, ‖g (i, j)‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (((2 * (M : ℝ) + 1) * B) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.Icc (-M) M) fun j hj ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      have h0 : ∀ i : Fin 1 → ℤ, ‖g (i, j)‖ₑ ^ (2 : ℝ) = 0 := fun i ↦ by
        rw [hsupp i j (Or.inr hj), eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      simp [h0]]
    exact (Finset.sum_le_sum fun j _ ↦ hrow j).trans_eq (by
      rw [Finset.sum_const, hN_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast N,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        hN_cast]; congr 1; ring)
  have hlo : ENNReal.ofReal (|g (0, 0)| ^ 2) ≤
      ∑' j : ℤ, ∑' i : Fin 1 → ℤ, ‖g (i, j)‖ₑ ^ (2 : ℝ) :=
    (show ENNReal.ofReal (|g (0, 0)| ^ 2) = ‖g (0, 0)‖ₑ ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]).trans_le
      ((le_tsum (fun i : Fin 1 → ℤ ↦ ‖g (i, 0)‖ₑ ^ (2 : ℝ)) 0).trans
        (le_tsum (fun j : ℤ ↦ ∑' i : Fin 1 → ℤ, ‖g (i, j)‖ₑ ^ (2 : ℝ)) 0))
  refine ⟨?_, (Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi)).trans_eq (by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by positivity) hB)])⟩
  calc |g (0, 0)| = Real.sqrt ((ENNReal.ofReal (|g (0, 0)| ^ 2)).toReal) := by
          rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
      _ ≤ _ := Real.sqrt_le_sqrt
          (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi) hlo)

/-- Genuine-carrier counterexample at `n = 1, p = q = 2` for the un-exponentiated
finite-dimensional approximation threshold: a continuous compactly supported rank-1 kernel
`K z w = ψ z * ψ w`, lattice `Γ = (ℤ/2)^2` with gap `η = 1 < 2/1`, and explicit frame/dual pair
`(φ_γ, phiTilde_γ)` exhibit small `R = S > 0`, `ε > 0`, and `N = 4` strictly exceeding the
linear-in-premultiplier threshold while `‖f - f_N‖_{2,2,C_{R,S}} ≥ ε` for `f = ψ` with
`‖f‖_{2,2} = 1`.
-/
theorem erratum_lemma3_1_threshold_counterexample :
    ∃ (K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ) (f : (Fin 1 → ℝ) × ℝ → ℝ)
      (x : (Fin 1 → ℤ) → Fin 1 → ℝ) (y : ℤ → ℝ)
      (phiTilde : (Fin 1 → ℤ) → ℤ → (Fin 1 → ℝ) × ℝ → ℝ) (c α β η A B R S ε N : ℝ),
      Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧ HasKernelDecay 1 K 2 2 c α β ∧
      IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 2 2 ∧ IsRelSeparated 1 x y η ∧ HasGap 1 x y η ∧
      0 < η ∧ η < 2 / 1 ∧ 0 < A ∧ 0 < B ∧ 0 < R ∧ 0 < S ∧ 0 < ε ∧ 0 < N ∧
      f ∈ reproducingSubspace 1 K 2 2 ∧ mixedFunNorm 1 f 2 2 = 1 ∧
      (∀ g ∈ reproducingSubspace 1 K 2 2, ∀ z, ∑' p : (Fin 1 → ℤ) × ℤ, (∫ w, phiTilde p.1 p.2 w *
        g w ∂((volume : Measure (Fin 1 → ℝ)).prod volume)) *
        frameAtom 1 K 2 2 η (x p.1, y p.2) z = g z) ∧
      (∀ g ∈ reproducingSubspace 1 K 2 2,
        A * mixedFunNorm 1 g 2 2 ≤ mixedSeqNorm (fun p : (Fin 1 → ℤ) × ℤ ↦ ∫ w, frameAtom 1 K 2 2
          η (x p.1, y p.2) w * g w ∂((volume : Measure (Fin 1 → ℝ)).prod volume)) 2 2 ∧
        mixedSeqNorm (fun p : (Fin 1 → ℤ) × ℤ ↦ ∫ w, frameAtom 1 K 2 2 η (x p.1, y p.2) w * g w
          ∂((volume : Measure (Fin 1 → ℝ)).prod volume)) 2 2 ≤ B * mixedFunNorm 1 g 2 2 ∧
        mixedSeqNorm (fun p : (Fin 1 → ℤ) × ℤ ↦ ∫ w, phiTilde p.1 p.2 w * g w
          ∂((volume : Measure (Fin 1 → ℝ)).prod volume)) 2 2 ≤ B * mixedFunNorm 1 g 2 2) ∧
      (let D₁ := c * relSepBoundA 1 x η ^ ((1 : ℝ) / 2) * relSepBoundB y η ^ ((1 : ℝ) / 2)
       let C := max D₁ (max (D₁ / (1 - 1 * η / 2) ^ α) (D₁ / (1 - η / 2) ^ β))
       R + S + 2 / 1 + B * C * (4 : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2 + 1 / 2) *
         (2 * (4 / 1 + S + 1) ^ (2 : ℝ) + (4 / 1 + R + 1) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
         R ^ ((1 : ℝ) / 2) * S ^ ((1 : ℝ) / 2) * ε ^ (-((1 : ℝ) / (1 + 2))) < N) ∧
      ε ≤ mixedCubeNorm 1 R S (fun z ↦ f z -
        ∑' p : {p : (Fin 1 → ℤ) × ℤ // (x p.1, y p.2) ∈ cube 1 N N},
          (∫ w, phiTilde p.1.1 p.1.2 w * f w ∂((volume : Measure (Fin 1 → ℝ)).prod volume)) *
            frameAtom 1 K 2 2 η (x p.1.1, y p.1.2) z) 2 2 := by
  classical
  let K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ := fun z w ↦ psiErr1 z * psiErr1 w
  rcases uTrap14_props with ⟨huc, hus, hub, hul, husq, husqi⟩
  rcases rank1_prod1D_props (u := uTrap14) (v := uTrap14) huc huc (M := 4) (Bu := 1 / 2)
    (Bv := 1 / 2) (Lu := 1 / 6) (Lv := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hus hus hub hub hul hul husq husq (p := 2) (q := 2) (by norm_num)
    (by norm_num) with ⟨hcontK, hsymK, ⟨c, hdecK⟩, hregK, hidempK, hrepψ, hpsi_c, hpsi_s, hpsi_b⟩
  have hpsi_n : mixedFunNorm 1 psiErr1 2 2 = 1 := by
    rw [prod1D_funNorm_two huc huc husqi husqi, husq]; norm_num
  have hpsi_pair : ∀ a b : ℝ, ∫ w, (a • psiErr1) w * (b • psiErr1) w ∂μ1 = a * b := fun a b ↦ by
    have hsq : ∫ w, psiErr1 w * psiErr1 w ∂μ1 = 1 := by
      rw [show (fun w : (Fin 1 → ℝ) × ℝ ↦ psiErr1 w * psiErr1 w) = fun w ↦ (uTrap14 (w.1 0)) ^ 2 *
          (uTrap14 w.2) ^ 2 from funext fun w ↦ by ring,
        integral_prod_1d (u := fun t ↦ (uTrap14 t) ^ 2) (v := fun t ↦ (uTrap14 t) ^ 2),
        husq, mul_one]
    rw [show (fun w ↦ (a • psiErr1) w * (b • psiErr1) w) = fun w ↦ (a * b) *
        (psiErr1 w * psiErr1 w) from funext fun w ↦ by simp; ring,
      integral_const_mul, hsq, mul_one]
  have hXeq : ∀ z : Fin 1 → ℝ,
      ∑' i : Fin 1 → ℤ, (Metric.ball (latX1 i) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
      ∑' j : ℤ, (Metric.ball (latY1 j) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z 0) := fun z ↦ by
    rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]; refine tsum_congr fun j ↦ ?_
    have hmem : z ∈ Metric.ball (latX1 ((Equiv.funUnique (Fin 1) ℤ).symm j)) 1 ↔
        z 0 ∈ Metric.ball (latY1 j) 1 := by
      simp [Metric.mem_ball, dist_eq_norm, fin1_norm_eq, latX1, latY1]
    by_cases h : z 0 ∈ Metric.ball (latY1 j) 1
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  let cAtom : ℤ → ℝ := fun k ↦
    ∫ t in Set.Icc ((k : ℝ) / 2 - 1 / 2) ((k : ℝ) / 2 + 1 / 2), uTrap14 t
  have hAtom : ∀ i j z, frameAtom 1 K 2 2 1 (latX1 i, latY1 j) z =
      (cAtom (i 0) * cAtom j) * psiErr1 z := fun i j z ↦ by
    rw [frameAtom_def, Real.one_rpow, one_mul, show (fun w ↦ K w z) = fun w ↦ psiErr1 z *
        (uTrap14 (w.1 0) * uTrap14 w.2) from funext fun w ↦ by dsimp only [K, psiErr1]; ring,
      integral_const_mul, integral_prod_1d_closedBall _ (by norm_num)]; ring
  have hc0 : cAtom 0 = 1 / 2 := by
    dsimp only [cAtom]
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (1 / 2 : ℝ)) fun t ht ↦ by
        rw [Set.mem_Icc] at ht; rw [uTrap14_def]
        rw [trap_eq_one_of_abs_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)]
        norm_num, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hc5 : cAtom 5 = 1 / 4 := by
    dsimp only [cAtom]; norm_num only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_congr (g := fun t : ℝ ↦ (4 - t) / 6) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht; rw [uTrap14_def]
        rw [trap_eq_right_slope (by norm_num) (by norm_num)
          (by rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc]; exact ⟨by linarith, by linarith⟩)]
        ring,
      show (fun t : ℝ ↦ (4 - t) / 6) = fun t ↦ (1 / 6 : ℝ) * (4 - t) from funext fun t ↦ by ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ x) 4, show ∫ x in (4 - 3 : ℝ)..(4 - 2), x = 3 / 2 by norm_num]; norm_num
  let p0 : (Fin 1 → ℤ) × ℤ := (0, 0); let p5 : (Fin 1 → ℤ) × ℤ := (fun _ ↦ 5, 0)
  have hp05 : p0 ≠ p5 := fun h ↦ by
    have := congrFun (congrArg Prod.fst h) 0; simp [p0, p5] at this
  let phiTilde : (Fin 1 → ℤ) → ℤ → (Fin 1 → ℝ) × ℝ → ℝ := fun i j ↦
    if (i, j) = p0 then (2 : ℝ) • psiErr1 else if (i, j) = p5 then (4 : ℝ) • psiErr1 else 0
  have hrep_scal : ∀ g ∈ reproducingSubspace 1 K 2 2,
      ∃ α : ℝ, g = α • psiErr1 ∧ mixedFunNorm 1 g 2 2 = |α| := fun g hg ↦ by
    have h1 := rankMKernel_integralOp (e := fun _ : Fin 1 ↦ psiErr1) (fun _ ↦ hpsi_c) (M := 4)
      (B := 1 / 4) (by norm_num) (by norm_num) (fun _ ↦ hpsi_s)
      (fun _ z ↦ (hpsi_b z).trans_eq (by norm_num)) (p := 2) (q := 2) (by norm_num) (by norm_num)
      hg.1
    have hg_eq : g = (∫ w, psiErr1 w * g w ∂μ1) • psiErr1 := funext fun z ↦ by
      have hz := hg.2 z; rw [show K = rankMKernel (fun _ : Fin 1 ↦ psiErr1) from funext₂ fun a b ↦
        by simp [K, rankMKernel_def]] at hz; simpa using (hz.symm.trans (h1 z))
    refine ⟨_, hg_eq, ?_⟩; conv_lhs => rw [hg_eq]
    rw [mixedFunNorm_smul_eq _ hpsi_c 2 2, hpsi_n, mul_one]
  let D₁ : ℝ := c * relSepBoundA 1 latX1 1 ^ ((1 : ℝ) / 2) * relSepBoundB latY1 1 ^ ((1 : ℝ) / 2)
  let Cconst : ℝ := max D₁ (max (D₁ / (1 - 1 * 1 / 2) ^ (6 : ℝ)) (D₁ / (1 - 1 / 2) ^ (6 : ℝ)))
  have hC0 : 0 ≤ Cconst := le_trans (mul_nonneg (mul_nonneg hdecK.1.le (Real.rpow_nonneg
    (by change 0 ≤ (eRelSepBoundA 1 latX1 1).toReal; exact ENNReal.toReal_nonneg) _))
    (Real.rpow_nonneg (by change 0 ≤ (eRelSepBoundB latY1 1).toReal; exact ENNReal.toReal_nonneg)
      _)) (le_max_left _ _)
  let M₀ : ℝ := 50 * Cconst * (4 : ℝ) ^ ((3 : ℝ) / 2) *
    (2 * (6 : ℝ) ^ (2 : ℝ) + (6 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * (8 : ℝ) ^ ((1 : ℝ) / 3)
  let R : ℝ := min (1 / 2) ((1 / (4 * M₀ + 4)) ^ (3 : ℕ))
  have hR0 : 0 < R := lt_min (by norm_num) (pow_pos (div_pos one_pos (by positivity)) 3)
  have hR12 : R ≤ 1 / 2 := min_le_left _ _
  refine ⟨K, psiErr1, latX1, latY1, phiTilde, c, 6, 6, 1, 1 / 4, 50, R, R, R / 8, 4,
    hcontK, hsymK, hdecK, hregK, hidempK,
    ⟨by norm_num, lt_of_le_of_lt (iSup_le fun z ↦ by rw [hXeq]; exact (half_int_ball_count _).2)
      (by norm_num), lt_of_le_of_lt (iSup_le fun t ↦ (half_int_ball_count t).2) (by norm_num)⟩,
    ⟨lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2)
      (le_iInf fun z ↦ by rw [hXeq]; exact (half_int_ball_count _).1),
     lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) (le_iInf fun t ↦ (half_int_ball_count t).1)⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, hR0, hR0, by linarith, by norm_num,
    hrepψ, hpsi_n, ?_, ?_, ?_, ?_⟩
  · intro g hg z; rcases hrep_scal g hg with ⟨α, rfl, _⟩
    rw [tsum_eq_sum (s := ({p0, p5} : Finset ((Fin 1 → ℤ) × ℤ))) fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [phiTilde, hp.1, hp.2], Finset.sum_pair hp05]
    change (∫ w, phiTilde p0.1 p0.2 w * (α • psiErr1) w ∂μ1) * _ +
      (∫ w, phiTilde p5.1 p5.2 w * (α • psiErr1) w ∂μ1) * _ = (α • psiErr1) z
    simp only [phiTilde, ↓reduceIte, hp05.symm, p0, p5, hAtom, Pi.zero_apply, hc0, hc5, hpsi_pair]
    dsimp [psiErr1]; ring
  · intro g hg; rcases hrep_scal g hg with ⟨α, rfl, hgn⟩; rw [hgn]
    let gf := fun p : (Fin 1 → ℤ) × ℤ ↦
      ∫ w, frameAtom 1 K 2 2 1 (latX1 p.1, latY1 p.2) w * (α • psiErr1) w ∂μ1
    have hgf : ∀ p, gf p = cAtom (p.1 0) * cAtom p.2 * α := fun p ↦ by
      dsimp only [gf]; simpa only [hAtom, smul_eq_mul, smul_mul_assoc] using
        (by simpa [Pi.smul_apply] using hpsi_pair (cAtom (p.1 0) * cAtom p.2) α)
    have hbf := mixedSeqNorm_two_bounds (g := gf) (M := 8) (B := (1 / 4) * |α|) (by norm_num)
      (by positivity) (fun i j ↦ by
        rw [hgf, abs_mul, abs_mul, abs_of_nonneg (cAtom_props (i 0)).1,
          abs_of_nonneg (cAtom_props j).1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (cAtom_props (i 0)).2.1
          (cAtom_props j).2.1 (cAtom_props j).1 (by norm_num) |>.trans_eq (by norm_num))
          (abs_nonneg α)) (fun i j hij ↦ by
        rw [hgf]; rcases hij with hi | hj
        · rw [show cAtom ((i, j).1 0) = 0 from (cAtom_props (i 0)).2.2 hi, zero_mul, zero_mul]
        · rw [show cAtom (i, j).2 = 0 from (cAtom_props j).2.2 hj, mul_zero, zero_mul])
    have hgf0 : |gf (0, 0)| = (1 / 4) * |α| := by
      rw [hgf]; dsimp only [Pi.zero_apply]; rw [hc0, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 * (1 / 2))]; ring
    let gd := fun p : (Fin 1 → ℤ) × ℤ ↦ ∫ w, phiTilde p.1 p.2 w * (α • psiErr1) w ∂μ1
    have hgd : ∀ p, gd p = if p = p0 then 2 * α else if p = p5 then 4 * α else 0 := fun p ↦ by
      dsimp only [gd, phiTilde]; split_ifs <;> [exact hpsi_pair 2 α; exact hpsi_pair 4 α; simp]
    have hne5 : ∀ {i : Fin 1 → ℤ} {j k : ℤ},
        (i 0 < -5 ∨ 5 < i 0) ∨ (j < -5 ∨ 5 < j) → 0 ≤ k → k ≤ 5 → (i, j) ≠ (fun _ ↦ k, 0) :=
      fun hij hk0 hk5 h ↦ by
        have hx := congrFun (congrArg Prod.fst h) 0; have hy := congrArg Prod.snd h
        simp only at hx hy; omega
    have hbd := mixedSeqNorm_two_bounds (g := gd) (M := 5) (B := 4 * |α|) (by norm_num)
      (by positivity) (fun i j ↦ by
        rw [hgd]; split_ifs
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg α]
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        · rw [abs_zero]; positivity)
      (fun i j hij ↦ by
        have hp0 : (i, j) ≠ p0 := fun h ↦ by
          have hx := congrFun (congrArg Prod.fst h) 0; have hy := congrArg Prod.snd h
          simp only [p0, Pi.zero_apply] at hx hy; omega
        have hp5 : (i, j) ≠ p5 := hne5 hij (by omega) le_rfl
        rw [hgd, ite_eq_right_iff.mpr fun h ↦ (hp0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hp5 h).elim])
    norm_num at hbf hbd
    exact ⟨hgf0 ▸ hbf.1, hbf.2.trans (by linarith [abs_nonneg α]),
      hbd.2.trans (by linarith [abs_nonneg α])⟩
  · dsimp only
    have hR_pow : R ^ ((2 : ℝ) / 3) ≤ 1 / (4 * M₀ + 4) := by
      have h1 : R ^ ((1 : ℝ) / 3) ≤ 1 / (4 * M₀ + 4) :=
        (Real.rpow_le_rpow hR0.le (min_le_right _ _) (by norm_num)).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
      calc R ^ ((2 : ℝ) / 3) = R ^ ((1 : ℝ) / 3) * R ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hR0]; norm_num
        _ ≤ 1 * (1 / (4 * M₀ + 4)) := mul_le_mul (h1.trans ((div_le_one (by positivity)).mpr
            (by linarith [show 0 ≤ M₀ by positivity]))) h1 (by positivity) (by norm_num)
        _ = 1 / (4 * M₀ + 4) := one_mul _
    have hbr : (2 * (4 / 1 + R + 1) ^ (2 : ℝ) + (4 / 1 + R + 1) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
        (2 * (6 : ℝ) ^ (2 : ℝ) + (6 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow
      (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
        (by linarith) (by norm_num)) (by norm_num)) (Real.rpow_le_rpow (by linarith) (by linarith)
        (by norm_num))) (by norm_num)
    have hpow : R ^ ((1 : ℝ) / 2) * (R ^ ((1 : ℝ) / 2) * (R / 8) ^ (-((1 : ℝ) / (1 + 2)))) =
        (8 : ℝ) ^ ((1 : ℝ) / 3) * R ^ ((2 : ℝ) / 3) := by
      rw [← mul_assoc, ← Real.rpow_add hR0, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
        show -((1 : ℝ) / (1 + 2)) = -((1 : ℝ) / 3) by norm_num, Real.rpow_neg (div_nonneg hR0.le
          (by norm_num)), Real.div_rpow hR0.le (by norm_num), inv_div, div_eq_mul_inv,
        mul_left_comm (R ^ (1 : ℝ)), ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0]; norm_num
    have hterm_le : 50 * Cconst * (4 : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2 + 1 / 2) *
        (2 * (4 / 1 + R + 1) ^ (2 : ℝ) + (4 / 1 + R + 1) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
        R ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 2) * (R / 8) ^ (-((1 : ℝ) / (1 + 2))) ≤
        M₀ * R ^ ((2 : ℝ) / 3) := by
      rw [mul_assoc (_ * _ * _ * _), mul_assoc (_ * _ * _ * _), hpow,
        show (4 : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2 + 1 / 2) = (4 : ℝ) ^ ((3 : ℝ) / 2) by norm_num]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr (by positivity))
        (by positivity)).trans_eq (by dsimp only [M₀]; ring)
    have hMR : M₀ * R ^ ((2 : ℝ) / 3) ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hR_pow
      (by positivity)).trans (by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show 0 ≤ M₀ by positivity])
    change R + R + 2 / 1 + 50 * Cconst * (4 : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2 + 1 / 2) *
      (2 * (4 / 1 + R + 1) ^ (2 : ℝ) + (4 / 1 + R + 1) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
      R ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 2) * (R / 8) ^ (-((1 : ℝ) / (1 + 2))) < 4
    linarith
  · have hp0_in : (latX1 p0.1, latY1 p0.2) ∈ cube 1 4 4 := by
      rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc]
      exact ⟨fun _ ↦ by simp [p0, latX1]; norm_num, by simp [p0, latY1]; norm_num⟩
    have hp5_out : (latX1 p5.1, latY1 p5.2) ∉ cube 1 4 4 := fun h ↦ by
      rw [mem_cube_iff, mem_boxSpace_iff] at h; have h0 := h.1 0; simp [p5, latX1] at h0; linarith
    have hdiff : (fun z ↦ psiErr1 z -
        ∑' p : {p : (Fin 1 → ℤ) × ℤ // (latX1 p.1, latY1 p.2) ∈ cube 1 4 4},
          (∫ w, phiTilde p.1.1 p.1.2 w * psiErr1 w ∂μ1) *
            frameAtom 1 K 2 2 1 (latX1 p.1.1, latY1 p.1.2) z) =
        fun z ↦ ((1 / 2 : ℝ) * uTrap14 (z.1 0)) * uTrap14 z.2 := funext fun z ↦ by
      rw [tsum_eq_single (⟨p0, hp0_in⟩ : {p : (Fin 1 → ℤ) × ℤ // (latX1 p.1, latY1 p.2) ∈
          cube 1 4 4}) fun ⟨p, hp⟩ hne ↦ by
          simp [phiTilde, show p ≠ p0 from fun h ↦ hne (Subtype.ext h),
            show p ≠ p5 from fun h ↦ hp5_out (h ▸ hp)]]
      simp only [phiTilde, ↓reduceIte, p0, hAtom, Pi.zero_apply, hc0]
      rw [show ∫ w, ((2 : ℝ) • psiErr1) w * psiErr1 w ∂μ1 = 2 by simpa using hpsi_pair 2 1]
      dsimp only [psiErr1]; ring
    have huR : ∫ t in boxTime R, (uTrap14 t) ^ 2 = R / 4 := by
      rw [setIntegral_congr_fun (measurableSet_boxTime R) (g := fun _ ↦ (1 / 4 : ℝ)) fun t ht ↦ by
            rw [mem_boxTime_iff, Set.mem_Icc] at ht; rw [uTrap14_def]
            rw [trap_eq_one_of_abs_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)]
            norm_num, setIntegral_const, smul_eq_mul, Measure.real, volume_boxTime,
        ENNReal.toReal_ofReal hR0.le]; ring
    rw [hdiff, prod1D_cubeNorm_two R R (huc.const_mul _) huc
        ((husqi.const_mul (1 / 4 : ℝ)).congr (Eventually.of_forall fun t ↦ by ring)) husqi,
      show ∫ t in boxTime R, ((1 / 2 : ℝ) * uTrap14 t) ^ 2 = R / 16 by
        rw [show (fun t : ℝ ↦ ((1 / 2 : ℝ) * uTrap14 t) ^ 2) = fun t ↦ (1 / 4 : ℝ) *
            (uTrap14 t) ^ 2 from funext fun t ↦ by ring, integral_const_mul, huR]; ring,
      huR, ← Real.sqrt_mul (by positivity), show R / 16 * (R / 4) = (R / 8) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]

end Erratum1

section Erratum5

private noncomputable abbrev μ4 : Measure ((Fin 4 → ℝ) × ℝ) := volume.prod volume

private lemma l1_hat_pow_integral : ∀ (m k : ℕ), 0 < k → ∀ {r : ℝ}, 0 ≤ r →
    ∫ x : Fin m → ℝ, (max (r - l1Norm x) 0) ^ k =
      (2 : ℝ) ^ m * (Nat.factorial k : ℝ) / (Nat.factorial (m + k) : ℝ) * r ^ (m + k) := by
  intro m; induction m with
  | zero =>
    intro k _ r hr
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ from by ext; simp,
        volume_pi, Measure.pi_pi]; simp
    simp_rw [show ∀ x : Fin 0 → ℝ, (max (r - l1Norm x) 0) ^ k = r ^ k from
      fun _ ↦ by simp [l1Norm_def, max_eq_left hr]]
    rw [integral_const, smul_eq_mul, Measure.real, hv, ENNReal.toReal_one, one_mul, pow_zero,
      zero_add]; field_simp
  | succ m ih =>
    intro k hk r hr; let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let F : (Fin (m + 1) → ℝ) → ℝ := fun x ↦ (max (r - l1Norm x) 0) ^ k
    have hFint : Integrable F volume :=
      (by have := continuous_l1Norm (m + 1); dsimp [F]; fun_prop :
        Continuous F).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) fun x hx ↦ by
          by_contra hnot; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
          exact hx (by dsimp [F]; rw [max_eq_right (by linarith [norm_le_l1Norm x]),
            zero_pow hk.ne']))
    have hcomp : ∫ x : Fin (m + 1) → ℝ, F x =
        ∫ t : ℝ, ∫ y : Fin m → ℝ, (max ((r - |t|) - l1Norm y) 0) ^ k := by
      rw [← hmp.integral_comp' F]
      change ∫ p : ℝ × (Fin m → ℝ), (F ∘ e.symm) p ∂(volume.prod volume) = _
      rw [integral_prod (F ∘ e.symm)
        ((hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hFint)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ integral_congr_ae
        (Eventually.of_forall fun y ↦ ?_))
      have hl1 : l1Norm (e.symm (t, y)) = |t| + l1Norm y := by
        rw [l1Norm_def, l1Norm_def, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
          Fin.sum_univ_succ]; simp
      dsimp only [F, Function.comp_apply]; rw [hl1, sub_sub]
    let g : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ m * (Nat.factorial k : ℝ) /
      (Nat.factorial (m + k) : ℝ) * (max (r - |t|) 0) ^ (m + k)
    have hg0 : ∀ t, r ≤ |t| → g t = 0 := fun t ht ↦ by
      dsimp only [g]; rw [max_eq_right (by linarith), zero_pow (Nat.add_pos_right m hk).ne',
        mul_zero]
    have hslice : ∀ t : ℝ, (∫ y : Fin m → ℝ, (max ((r - |t|) - l1Norm y) 0) ^ k) = g t :=
      fun t ↦ by
        by_cases ht : |t| ≤ r
        · rw [ih k hk (by linarith : 0 ≤ r - |t|)]; dsimp only [g]; rw [max_eq_left (by linarith)]
        · simp_rw [show ∀ y : Fin m → ℝ, (max ((r - |t|) - l1Norm y) 0) ^ k = 0 from fun y ↦ by
            rw [max_eq_right (by linarith [l1Norm_nonneg y]), zero_pow hk.ne']]
          rw [integral_zero, hg0 t (by linarith)]
    rw [hcomp]; simp_rw [hslice]; rcases hr.eq_or_lt with rfl | hrpos
    · simp [show ∀ t, g t = 0 from fun t ↦ hg0 t (abs_nonneg t)]
    · have hgint : Integrable g volume := Continuous.integrable_of_hasCompactSupport
        (by dsimp only [g]; fun_prop) (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -r) (b := r)) fun t ht ↦ by
            by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            exact ht (hg0 t (hnot.elim (fun h ↦ (by linarith : r ≤ -t).trans (neg_le_abs t))
              fun h ↦ h.le.trans (le_abs_self t))))
      rw [even_compact_integral 0 r hgint (fun t ↦ by simp [g, abs_neg]) hg0, neg_zero,
        intervalIntegral.integral_same, zero_add]
      have hint_r : ∫ t in (0 : ℝ)..r, g t = ((2 : ℝ) ^ m * (Nat.factorial k : ℝ) /
          (Nat.factorial (m + k) : ℝ)) * (r ^ (m + k + 1) / ((m + k : ℝ) + 1)) := by
        rw [intervalIntegral.integral_congr (g := fun t ↦ ((2 : ℝ) ^ m * (Nat.factorial k : ℝ) /
            (Nat.factorial (m + k) : ℝ)) * (r ^ (m + k) * ((r - t) / (r - 0)) ^ (m + k)))
            fun t ht ↦ by
              rw [Set.uIcc_of_le hrpos.le, Set.mem_Icc] at ht; dsimp only [g]
              rw [abs_of_nonneg ht.1, max_eq_left (by linarith), sub_zero, div_pow,
                mul_div_cancel₀ _ (pow_ne_zero _ hrpos.ne')],
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          interval_sub_pow_integral 0 r (m + k) hrpos, sub_zero, mul_div_assoc', ← pow_succ]
        push_cast; ring
      rw [hint_r, show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
      push_cast; field_simp; ring

private noncomputable abbrev hat5 (z : (Fin 4 → ℝ) × ℝ) : ℝ :=
  max (1 - 3 * l1Norm z.1 - 3 * |z.2|) 0
private abbrev castLat4 (v : (Fin 4 → ℤ) × ℤ) : (Fin 4 → ℝ) × ℝ :=
  (fun i ↦ (v.1 i : ℝ), (v.2 : ℝ))
private noncomputable abbrev roundLat4 (z : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℤ) × ℤ :=
  (fun i ↦ ⌊z.1 i + 1 / 2⌋, ⌊z.2 + 1 / 2⌋)

private lemma roundLat4_sep {z : (Fin 4 → ℝ) × ℝ} {v : (Fin 4 → ℤ) × ℤ} (hne : v ≠ roundLat4 z) :
    (1 / 2 : ℝ) ≤ ‖z - castLat4 v‖ := by
  by_contra hlt; rw [not_le, Prod.norm_def, max_lt_iff] at hlt
  refine hne (Prod.ext (funext fun i ↦ ?_) ?_)
  · have hi : |z.1 i - (v.1 i : ℝ)| < 1 / 2 := by
      have h1 := norm_le_pi_norm (z - castLat4 v).1 i
      simp only [Real.norm_eq_abs, Prod.fst_sub, Pi.sub_apply, castLat4] at h1
      exact h1.trans_lt hlt.1
    rw [abs_lt] at hi; symm; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  · have hy : |z.2 - (v.2 : ℝ)| < 1 / 2 := by simpa [Real.norm_eq_abs, castLat4] using hlt.2
    rw [abs_lt] at hy; symm; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Genuine-carrier counterexample showing that for `n ∈ {1, 2, 3}`, `n^2 - 3n - 2 < 0`
makes `3 / √(n^2 - 3n - 2)` non-real, and at `n = 4` the resulting lattice tent kernel fails
`IsIdempotentKernel` (while satisfying continuity, symmetry, decay, and regularity) because
the un-repaired constant differs from the unit `L^2` normalization `cTrue`.
-/
theorem erratum_example4_5_normalization_counterexample :
    let cPaper : ℝ := (3 / 2 : ℝ) ^ ((4 : ℝ) / 2) * (3 / Real.sqrt ((4 : ℝ) ^ 2 - 3 * 4 - 2))
    let cTrue : ℝ := (3 / 2 : ℝ) ^ (((4 : ℝ) + 1) / 2) * Real.sqrt ((Nat.factorial 7 : ℝ) / 2)
    let hat : (Fin 4 → ℝ) × ℝ → ℝ := fun z ↦ max (1 - 3 * l1Norm z.1 - 3 * |z.2|) 0
    let castLat : (Fin 4 → ℤ) × ℤ → (Fin 4 → ℝ) × ℝ := fun v ↦ (fun i ↦ (v.1 i : ℝ), (v.2 : ℝ))
    (∀ n ∈ ({1, 2, 3} : Set ℕ), (n : ℝ) ^ 2 - 3 * n - 2 < 0) ∧ cPaper ≠ cTrue ∧
    (∫ z, (cTrue * hat z) ^ 2 ∂((volume : Measure (Fin 4 → ℝ)).prod volume) = 1) ∧
    (∫ z, (cPaper * hat z) ^ 2 ∂((volume : Measure (Fin 4 → ℝ)).prod volume) = 1 / 840) ∧
    ∃ (K : ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ) → ℝ) (c α β : ℝ),
      (∀ z w, K z w = ∑' v : (Fin 4 → ℤ) × ℤ,
        (cPaper * hat (z - castLat v)) * (cPaper * hat (w - castLat v))) ∧
      Continuous (Function.uncurry K) ∧ IsSymmetricKernel 4 K ∧
      HasKernelDecay 4 K 2 2 c α β ∧ IsRegularKernel 4 K ∧ ¬ IsIdempotentKernel 4 K 2 2 := by
  intro cPaper cTrue hat castLat
  have h123 : ∀ n ∈ ({1, 2, 3} : Set ℕ), (n : ℝ) ^ 2 - 3 * n - 2 < 0 := fun n hn ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl <;> norm_num
  have hhat_sq : ∫ z, (hat5 z) ^ 2 ∂μ4 = (2 / 3 : ℝ) ^ 5 * (2 / (Nat.factorial 7 : ℝ)) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0
    let e' := (MeasurableEquiv.prodComm (α := Fin 4 → ℝ) (β := ℝ)).trans e.symm
    have hmp : MeasurePreserving e' (volume.prod volume) volume :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0).symm).comp
        Measure.measurePreserving_swap
    have heq : ∫ z, (hat5 z) ^ 2 ∂μ4 = ∫ x : Fin 5 → ℝ, (max (1 - 3 * l1Norm x) 0) ^ 2 := by
      rw [← hmp.integral_comp' (fun x : Fin 5 → ℝ ↦ (max (1 - 3 * l1Norm x) 0) ^ 2)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hl1 : l1Norm (e' z) = |z.2| + l1Norm z.1 := by
        change l1Norm (e.symm (z.2, z.1)) = _
        rw [l1Norm_def, l1Norm_def, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
          Fin.sum_univ_succ]; simp
      dsimp only [hat5, Function.comp_apply]; rw [hl1]; ring_nf
    have hscale : ∫ x : Fin 5 → ℝ, (max (1 - 3 * l1Norm x) 0) ^ 2 =
        9 * ∫ x : Fin 5 → ℝ, (max (1 / 3 - l1Norm x) 0) ^ 2 := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [show 1 - 3 * l1Norm x = 3 * (1 / 3 - l1Norm x) by ring,
        show max (3 * (1 / 3 - l1Norm x)) 0 = 3 * max (1 / 3 - l1Norm x) 0 by
          rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]]; ring
    rw [heq, hscale, l1_hat_pow_integral 5 2 (by norm_num) (r := 1 / 3) (by norm_num)]
    norm_num [Nat.factorial]
  have hcPaper_sq : cPaper ^ 2 = 729 / 32 := by
    dsimp only [cPaper]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num),
      show ((4 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hcTrue_sq : cTrue ^ 2 = (3 / 2 : ℝ) ^ 5 * ((Nat.factorial 7 : ℝ) / 2) := by
    dsimp only [cTrue]; rw [mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast ((3 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      show (((4 : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcne : cPaper ≠ cTrue := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; rw [hcPaper_sq, hcTrue_sq] at hsq
    norm_num [Nat.factorial] at hsq
  have hsq_mul : ∀ a : ℝ, ∫ z, (a * hat z) ^ 2 ∂μ4 = a ^ 2 * ∫ z, (hat5 z) ^ 2 ∂μ4 := fun a ↦ by
    rw [show (fun z ↦ (a * hat z) ^ 2) = fun z ↦ a ^ 2 * (hat5 z) ^ 2 from
      funext fun z ↦ by dsimp [hat, hat5]; ring, integral_const_mul]
  have htrue_int : ∫ z, (cTrue * hat z) ^ 2 ∂μ4 = 1 := by
    rw [hsq_mul, hcTrue_sq, hhat_sq]; norm_num [Nat.factorial]
  have hpaper_int : ∫ z, (cPaper * hat z) ^ 2 ∂μ4 = 1 / 840 := by
    rw [hsq_mul, hcPaper_sq, hhat_sq]; norm_num [Nat.factorial]
  let φ : (Fin 4 → ℝ) × ℝ → ℝ := fun z ↦ cPaper * hat5 z
  let K : ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ) → ℝ :=
    fun z w ↦ ∑' v : (Fin 4 → ℤ) × ℤ, φ (z - castLat4 v) * φ (w - castLat4 v)
  have hφ_cont : Continuous φ := by have := continuous_l1Norm 4; dsimp only [φ, hat5]; fun_prop
  have hcPaper0 : 0 < cPaper := by dsimp only [cPaper]; positivity
  have hφ_supp : ∀ z, (1 / 3 : ℝ) ≤ ‖z‖ → φ z = 0 := fun z hz ↦ by
    dsimp only [φ, hat5]; rw [max_eq_right, mul_zero]
    rw [Prod.norm_def, Real.norm_eq_abs, le_max_iff] at hz
    rcases hz with hx | hy <;> linarith [norm_le_l1Norm z.1, l1Norm_nonneg z.1, abs_nonneg z.2]
  have hφ_bound : ∀ z, |φ z| ≤ cPaper := fun z ↦ by
    dsimp only [φ]; rw [abs_mul, abs_of_pos hcPaper0]
    exact mul_le_of_le_one_right hcPaper0.le (abs_le.mpr
      ⟨by linarith [le_max_right (1 - 3 * l1Norm z.1 - 3 * |z.2|) (0 : ℝ)],
       max_le (by linarith [l1Norm_nonneg z.1, abs_nonneg z.2]) (by norm_num)⟩)
  have hφ_lip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ (15 * cPaper) * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    have hx : |l1Norm z₂.1 - l1Norm z₁.1| ≤ 4 * ‖z₁ - z₂‖ := by
      rw [l1Norm_def, l1Norm_def, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ ‖z₁ - z₂‖) fun i _ ↦ (abs_abs_sub_abs_le_abs_sub ..).trans (by
          rw [abs_sub_comm]; have h1 := norm_le_pi_norm (z₁.1 - z₂.1) i
          simp only [Real.norm_eq_abs, Pi.sub_apply] at h1
          exact h1.trans (le_max_left ..))).trans (by simp))
    have hy : |(|z₂.2| - |z₁.2|)| ≤ ‖z₁ - z₂‖ := (abs_abs_sub_abs_le_abs_sub ..).trans (by
      rw [abs_sub_comm]; simpa only [Prod.norm_def, Prod.snd_sub, Real.norm_eq_abs] using
        le_max_right ‖(z₁ - z₂).1‖ ‖(z₁ - z₂).2‖)
    have hhat : |hat5 z₁ - hat5 z₂| ≤ 15 * ‖z₁ - z₂‖ := by
      dsimp only [hat5]
      refine (abs_max_sub_max_le_max (1 - 3 * l1Norm z₁.1 - 3 * |z₁.2|) (0 : ℝ) _ 0).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _),
        show (1 - 3 * l1Norm z₁.1 - 3 * |z₁.2|) - (1 - 3 * l1Norm z₂.1 - 3 * |z₂.2|) =
          3 * (l1Norm z₂.1 - l1Norm z₁.1) + 3 * (|z₂.2| - |z₁.2|) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    dsimp only [φ]; rw [← mul_sub, abs_mul, abs_of_pos hcPaper0]
    exact (mul_le_mul_of_nonneg_left hhat hcPaper0.le).trans_eq (by ring)
  have hK_eq : ∀ z w, K z w = φ (z - castLat4 (roundLat4 z)) * φ (w - castLat4 (roundLat4 z)) :=
    fun z w ↦ tsum_eq_single (roundLat4 z) fun v hv ↦ by
      rw [hφ_supp _ ((by norm_num : (1 / 3 : ℝ) ≤ 1 / 2).trans (roundLat4_sep hv)), zero_mul]
  have hK_cont : Continuous (Function.uncurry K) := by
    rw [continuous_iff_continuousAt]; rintro ⟨z₀, w₀⟩
    by_cases h : ∃ v : (Fin 4 → ℤ) × ℤ, ‖z₀ - castLat4 v‖ < 5 / 12
    · rcases h with ⟨v, hv⟩
      refine ((hφ_cont.comp (continuous_fst.sub (continuous_const (y := castLat4 v)))).mul
        (hφ_cont.comp (continuous_snd.sub (continuous_const (y := castLat4 v))))
        ).continuousAt.congr ?_
      filter_upwards [Metric.ball_mem_nhds (z₀, w₀) (by norm_num : (0 : ℝ) < 1 / 12)] with p hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hp
      have hz : ‖p.1 - castLat4 v‖ < 1 / 2 := by
        have htri := norm_add_le (p.1 - z₀) (z₀ - castLat4 v)
        rw [sub_add_sub_cancel] at htri; linarith [hp.1]
      have hvr : v = roundLat4 p.1 := by by_contra hne; linarith [roundLat4_sep hne]
      exact (by simpa [Function.uncurry, hvr] using (hK_eq p.1 p.2).symm :
        φ (p.1 - castLat4 v) * φ (p.2 - castLat4 v) = Function.uncurry K p)
    · push Not at h; refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (z₀, w₀) (by norm_num : (0 : ℝ) < 1 / 12)] with p hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hp
      have htri := norm_add_le (z₀ - p.1) (p.1 - castLat4 (roundLat4 p.1))
      rw [sub_add_sub_cancel] at htri
      have h13 : 1 / 3 ≤ ‖p.1 - castLat4 (roundLat4 p.1)‖ := by
        have := h (roundLat4 p.1); have := norm_sub_rev z₀ p.1; linarith [hp.1]
      exact (by simp [Function.uncurry, hK_eq p.1 p.2, hφ_supp _ h13] :
        (0 : ℝ) = Function.uncurry K p)
  have hK_band : ∀ z w, 2 / 3 < ‖z - w‖ → K z w = 0 := fun z w hzw ↦ by
    rw [hK_eq z w]; by_cases h1 : 1 / 3 ≤ ‖z - castLat4 (roundLat4 z)‖
    · rw [hφ_supp _ h1, zero_mul]
    · have htri := norm_sub_le (z - castLat4 (roundLat4 z)) (w - castLat4 (roundLat4 z))
      rw [show (z - castLat4 (roundLat4 z)) - (w - castLat4 (roundLat4 z)) = z - w by abel]
        at htri; rw [not_le] at h1
      rw [hφ_supp (w - castLat4 (roundLat4 z)) (by linarith), mul_zero]
  have hK_lip : ∀ z₁ w₁ z w, |K z₁ w₁ - K z w| ≤ (30 * cPaper ^ 2) * (‖w₁ - w‖ + ‖z₁ - z‖) := by
    intro z₁ w₁ z w; let S : Finset ((Fin 4 → ℤ) × ℤ) := {roundLat4 z₁, roundLat4 z}
    have hS : ∀ {a b : (Fin 4 → ℝ) × ℝ}, roundLat4 a ∈ S →
        K a b = ∑ v ∈ S, φ (a - castLat4 v) * φ (b - castLat4 v) := fun {a b} ha ↦
      tsum_eq_sum fun v hv ↦ by
        have hne : v ≠ roundLat4 a := fun h ↦ hv (h ▸ ha)
        rw [hφ_supp _ ((by norm_num : (1 / 3 : ℝ) ≤ 1 / 2).trans (roundLat4_sep hne)), zero_mul]
    rw [hS (Finset.mem_insert_self ..), hS (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ (15 * cPaper ^ 2) * (‖w₁ - w‖ + ‖z₁ - z‖)) fun v _ ↦ ?_).trans ?_)
    · rw [show φ (z₁ - castLat4 v) * φ (w₁ - castLat4 v) - φ (z - castLat4 v) *
          φ (w - castLat4 v) = φ (z₁ - castLat4 v) * (φ (w₁ - castLat4 v) - φ (w - castLat4 v))
          + (φ (z₁ - castLat4 v) - φ (z - castLat4 v)) * φ (w - castLat4 v) by ring]
      refine (abs_add_le _ _).trans ?_; simp only [abs_mul]
      have hl1 := hφ_lip (w₁ - castLat4 v) (w - castLat4 v)
      have hl2 := hφ_lip (z₁ - castLat4 v) (z - castLat4 v)
      rw [sub_sub_sub_cancel_right] at hl1 hl2
      linarith [mul_le_mul (hφ_bound (z₁ - castLat4 v)) hl1 (abs_nonneg _) hcPaper0.le,
        mul_le_mul hl2 (hφ_bound (w - castLat4 v)) (abs_nonneg _) (by positivity)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ 2 := by
        exact_mod_cast Finset.card_le_two (a := roundLat4 z₁) (b := roundLat4 z)
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hdec : ∃ c, HasKernelDecay 4 K 2 2 c 10 10 := by
    have h2inv : ((conjExp (2 : ℝ≥0∞))⁻¹).toReal = 1 / 2 := by
      have h := inv_toReal_add_conjExp (p := (2 : ℝ≥0∞)) (by norm_num)
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h; linarith
    refine ⟨_, hasKernelDecay_of_band_bound (R₀ := 2 / 3) (B := cPaper ^ 2) (by norm_num)
      (by positivity) (fun z w ↦ ?_) hK_band (by rw [h2inv]; norm_num) (by rw [h2inv]; norm_num)⟩
    rw [hK_eq z w, abs_mul]
    exact (mul_le_mul (hφ_bound _) (hφ_bound _) (abs_nonneg _) hcPaper0.le).trans_eq (sq _).symm
  have h0r : roundLat4 0 = 0 := by ext <;> simp <;> norm_num
  have h0c : castLat4 0 = 0 := by ext i <;> simp
  have hφ0 : φ 0 = cPaper := by dsimp only [φ, hat5]; simp [l1Norm_def]
  have hK0 : ∀ w, K 0 w = cPaper * φ w := fun w ↦ by
    rw [hK_eq 0 w, h0r, h0c, sub_zero, sub_zero, hφ0]
  have hTw : ∀ w, roundLat4 w = 0 → integralOp 4 K φ w = φ w * (1 / 840) := fun w hw ↦ by
    rw [integralOp_def, show (fun u ↦ K w u * φ u) = fun u ↦ φ w * (φ u) ^ 2 from
      funext fun u ↦ by rw [hK_eq w u, hw, h0c, sub_zero, sub_zero]; ring,
      integral_const_mul, hpaper_int]
  have hT2φ0 : integralOp 4 K (integralOp 4 K φ) 0 = cPaper * (1 / 840) * (1 / 840) := by
    rw [integralOp_def, show (fun w ↦ K 0 w * integralOp 4 K φ w) =
        fun w ↦ (cPaper * (1 / 840)) * (φ w) ^ 2 from funext fun w ↦ by
      rw [hK0]; by_cases hw : roundLat4 w = 0
      · rw [hTw w hw]; ring
      · have hge := roundLat4_sep (Ne.symm hw); rw [h0c, sub_zero] at hge
        rw [hφ_supp w (by linarith)]; ring, integral_const_mul, hpaper_int]
  rcases hdec with ⟨c, hdecK⟩
  exact ⟨h123, hcne, htrue_int, hpaper_int, K, c, 10, 10, fun _ _ ↦ rfl, hK_cont,
    fun z w ↦ tsum_congr fun v ↦ mul_comm _ _, hdecK, isRegularKernel_of_band_lip hK_cont
      (R₀ := 2 / 3) (L := 30 * cPaper ^ 2) (by norm_num) (by positivity) hK_band hK_lip,
    fun hidemp ↦ by
      have h2 := (hidemp φ (memMixedFun_of_continuous_compact hφ_cont (M := 1 / 3) (B := cPaper)
        (by norm_num) hcPaper0.le (fun z hz ↦ hφ_supp z hz.le) hφ_bound 2 2)).2 0
      rw [hT2φ0, hTw 0 h0r, hφ0] at h2; linarith [hcPaper0]⟩

private lemma conjExp_two_eq : conjExp (2 : ℝ≥0∞) = 2 :=
  @ENNReal.HolderConjugate.unique 2 (conjExp 2) (holderConjugate_conjExp (by norm_num)) 2
    (ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two)

private noncomputable abbrev latEx (m : ℕ) (v : (Fin m → ℤ) × ℤ) : (Fin m → ℝ) × ℝ :=
  (fun i ↦ (2 / 3 : ℝ) * (v.1 i : ℝ), (2 / 3 : ℝ) * (v.2 : ℝ))

private noncomputable abbrev roundEx (m : ℕ) (z : (Fin m → ℝ) × ℝ) : (Fin m → ℤ) × ℤ :=
  (fun i ↦ ⌊(3 / 2 : ℝ) * z.1 i + 1 / 2⌋, ⌊(3 / 2 : ℝ) * z.2 + 1 / 2⌋)

private lemma roundEx_sep {m : ℕ} {z : (Fin m → ℝ) × ℝ} {v : (Fin m → ℤ) × ℤ}
    (hne : v ≠ roundEx m z) : (1 / 3 : ℝ) ≤ ‖z - latEx m v‖ := by
  by_contra hlt; rw [not_le, Prod.norm_def, max_lt_iff] at hlt
  refine hne (Prod.ext (funext fun i ↦ ?_) ?_)
  · have hi : |z.1 i - (2 / 3 : ℝ) * (v.1 i : ℝ)| < 1 / 3 := by
      have h1 := norm_le_pi_norm (z - latEx m v).1 i
      simp only [Real.norm_eq_abs, Prod.fst_sub, Pi.sub_apply, latEx] at h1
      exact h1.trans_lt hlt.1
    rw [abs_lt] at hi; exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
  · have hy : |z.2 - (2 / 3 : ℝ) * (v.2 : ℝ)| < 1 / 3 := by
      simpa [Real.norm_eq_abs, latEx] using hlt.2
    rw [abs_lt] at hy; exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm

private lemma kernelExample_eq_single_err (m : ℕ) (z w : (Fin m → ℝ) × ℝ) :
    kernelExample m z w =
      phiExample m (z - latEx m (roundEx m z)) * phiExample m (w - latEx m (roundEx m z)) := by
  rw [kernelExample_def]
  exact tsum_eq_single (roundEx m z) fun v hv ↦ by
    change phiExample m (z - latEx m v) * phiExample m (w - latEx m v) = 0
    rw [phiExample_eq_zero_of_norm m (roundEx_sep hv), zero_mul]

private lemma phiExample_shift_norm_two (m : ℕ) (γ : (Fin m → ℝ) × ℝ) :
    mixedFunNorm m (fun w ↦ phiExample m (w - γ)) 2 2 = 1 := by
  have hcont : Continuous fun w : (Fin m → ℝ) × ℝ ↦ phiExample m (w - γ) :=
    (phiExample_continuous m).comp (continuous_id.sub continuous_const)
  have hsupp : ∀ w, ‖γ‖ + 1 / 3 < ‖w‖ → phiExample m (w - γ) = 0 := fun w hw ↦
    phiExample_eq_zero_of_norm m (by have h := norm_add_le (w - γ) γ; rw [sub_add_cancel] at h
                                     linarith)
  have hmp := (measurePreserving_sub_right (volume : Measure (Fin m → ℝ)) γ.1).prod
    (measurePreserving_sub_right (volume : Measure ℝ) γ.2)
  have hint := (hmp.integral_comp ((MeasurableEquiv.subRight γ).measurableEmbedding)
    (fun w : (Fin m → ℝ) × ℝ ↦ (phiExample m w) ^ 2)).trans (phiExample_l2_norm m).1
  change ∫ w : (Fin m → ℝ) × ℝ, (phiExample m (w - γ)) ^ 2 ∂_ = 1 at hint
  rw [funNorm_two_eq_sqrt_integral hcont (integrable_sq_of_closedBall hcont hsupp), hint,
    Real.sqrt_one]

/-- Genuine-carrier counterexample covering the reversed Gaussian intermediate bounds, the
linear-in-`C_n` bound violation at `n = 4`, both branches of the claimed `b` lower bound (via
`kernelExample 15` and the universal chaining constant), and the spurious `l * m` denominator in
the sample-size threshold on `kernelExample 1`. -/
theorem erratum_example4_5_gaussian_and_threshold_counterexample :
    (∀ n : ℕ, (hn : 0 < n) →
      let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
      let y : ℝ := 0
      let s : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
      let t : ℝ := 0
      let α : Fin n → ℝ := 0
      let β : ℝ := 0
      Real.exp (-(1 / 4 : ℝ) * ((3 * (∑ i : Fin n, (x i) ^ 2) -
          2 * Real.sqrt (∑ i : Fin n, (x i) ^ 2) * Real.sqrt (∑ i : Fin n, (s i) ^ 2) +
          3 * (∑ i : Fin n, (s i) ^ 2)) + (3 * y ^ 2 - 2 * |y| * |t| + 3 * t ^ 2))) *
        Real.exp (-2 * (Real.sqrt (∑ i : Fin n, (α i) ^ 2) -
          (Real.sqrt (∑ i : Fin n, (x i) ^ 2) + Real.sqrt (∑ i : Fin n, (s i) ^ 2)) / 2) ^ 2) *
        Real.exp (-2 * (|β| - (|y| + |t|) / 2) ^ 2) <
      Real.exp (-((∑ i : Fin n, (x i - α i) ^ 2) + (y - β) ^ 2)) *
        Real.exp (-((∑ i : Fin n, (s i - α i) ^ 2) + (t - β) ^ 2))) ∧
    (let C4 : ℝ := (3 / 2 : ℝ) ^ (((4 : ℝ) + 1) / 2) * Real.sqrt ((Nat.factorial (4 + 3) : ℝ) / 2)
     (∀ (x : Fin 4 → ℝ) (y : ℝ),
       |phiExample 4 (x, y)| ≤ C4 * Real.exp (-((∑ i : Fin 4, (x i) ^ 2) + y ^ 2))) ∧
     (1 / 2 : ℝ) ^ ((4 : ℝ) / 2) * (C4 * (2 * Real.pi ^ 2) * Real.sqrt Real.pi / 2) *
       Real.Gamma ((4 : ℝ) / 2) *
       Real.exp (-(1 / 4 : ℝ) * (Real.sqrt (∑ i : Fin 4, ((0 : Fin 4 → ℝ) i - 0) ^ 2) +
         |(0 : ℝ) - 0|) ^ 2) < kernelExample 4 0 0) ∧
    (∀ n : ℕ,
      let C2 : ℝ := Real.exp 4 / (32 * 1024) * (Real.log 2 / ((n : ℝ) + 3)) ^ 4
      Real.sqrt 2 * C2 < (2 : ℝ) ^ (-10 : ℤ) * ((n : ℝ) + 3) ^ (-4 : ℤ)) ∧
    (∀ k : ℝ, (∀ z, mixedFunNorm 15 (kernelExample 15 z) 2 2 ≤ k) →
      (10 : ℝ) ^ 9 < k ∧ 3 / (4 * k) < (2 : ℝ) ^ (-10 : ℤ) * ((15 : ℝ) + 3) ^ (-4 : ℤ)) ∧
    (let K := kernelExample 1
     let D : ℝ := sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) ''
       cube 1 1 1) / (1 - (1 / 2 : ℝ))
     ∀ {G b : ℝ}, 0 < G → 0 < b → b ≤ (2 : ℝ) ^ (-10 : ℤ) * ((1 : ℝ) + 3) ^ (-4 : ℤ) →
       let A : ℝ := (2 : ℝ) ^ 10 * ((1 : ℝ) + 3) ^ 4 * (G * (1 + 1) ^ (1 ^ 2 + 1) +
         Real.log (3 / (1 / 2 : ℝ))) *
         (12 * (1 : ℝ) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 2) +
           D ^ (1 - (2 : ℝ) * 2) * (1 : ℝ) ^ (1 * 2) * (1 : ℝ) ^ 2) /
         ((1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ (2 * ((2 : ℝ) * 2)) * D ^ (2 * (1 - (2 : ℝ) * 2)))
       ∃ l m : ℕ, 0 < l ∧ 0 < m ∧
         A / (l * m : ℝ) < (l * m : ℝ) ∧ (l * m : ℝ) < A ∧
         (1 / 2 : ℝ) < 3 * Real.exp (G * (1 + 1) ^ (1 ^ 2 + 1)) *
           Real.exp (-b * ((1 / 2 : ℝ) ^ 2 * (l * m : ℝ) *
             (1 - (1 / 2 : ℝ)) ^ (2 * ((2 : ℝ) * 2)) * D ^ (2 * (1 - (2 : ℝ) * 2)) /
             (12 * (1 : ℝ) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 2) +
               D ^ (1 - (2 : ℝ) * 2) * (1 : ℝ) ^ (1 * 2) * (1 : ℝ) ^ 2)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hsingle : (∑ i : Fin n, ((Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i) ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    have hzero : (∑ i : Fin n, ((0 : Fin n → ℝ) i) ^ 2) = 0 := by simp
    have hsub : ∀ i : Fin n,
        ((Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i - (0 : Fin n → ℝ) i) ^ 2 =
        ((Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i) ^ 2 := fun _ ↦ by simp
    dsimp only
    simp_rw [hsub, hsingle, hzero]
    simp only [Real.sqrt_one, Real.sqrt_zero, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), abs_zero]
    norm_num [← Real.exp_add]
  · let C4 : ℝ := (3 / 2 : ℝ) ^ (((4 : ℝ) + 1) / 2) * Real.sqrt ((Nat.factorial (4 + 3) : ℝ) / 2)
    have hC4_pos : 0 < C4 := by dsimp [C4]; positivity
    have hphi0 : phiExample 4 0 = C4 := by
      rw [phiExample_def]; simp [l1Norm_def, C4]
    have hphi_gauss : ∀ (x : Fin 4 → ℝ) (y : ℝ),
        |phiExample 4 (x, y)| ≤ C4 * Real.exp (-((∑ i : Fin 4, (x i) ^ 2) + y ^ 2)) := by
      intro x y
      rw [phiExample_def]
      change |C4 * max (1 - 3 * l1Norm x - 3 * |y|) 0| ≤ _
      rw [abs_mul, abs_of_pos hC4_pos]
      refine mul_le_mul_of_nonneg_left ?_ hC4_pos.le
      by_cases h : l1Norm x + |y| ≤ 1 / 3
      · set u := l1Norm x + |y|
        have hx_sq : ∑ i : Fin 4, (x i) ^ 2 ≤ (l1Norm x) ^ 2 := by
          have h1 : ∀ i : Fin 4, (x i) ^ 2 ≤ |x i| * l1Norm x := fun i ↦ by
            have hle : |x i| ≤ l1Norm x := by
              rw [l1Norm_def]
              exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
            rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          calc ∑ i : Fin 4, (x i) ^ 2 ≤ ∑ i : Fin 4, |x i| * l1Norm x :=
                Finset.sum_le_sum fun i _ ↦ h1 i
            _ = (l1Norm x) ^ 2 := by rw [← Finset.sum_mul, ← l1Norm_def, sq]
        have hsum_le : (∑ i : Fin 4, (x i) ^ 2) + y ^ 2 ≤ u ^ 2 := by
          have hly : (l1Norm x) ^ 2 + |y| ^ 2 ≤ u ^ 2 := by
            nlinarith [l1Norm_nonneg x, abs_nonneg y]
          rw [sq_abs] at hly; linarith
        have hu0 : 0 ≤ u := add_nonneg (l1Norm_nonneg x) (abs_nonneg y)
        have hlin : 1 - 3 * u ≤ 1 - u ^ 2 := by nlinarith
        have hexp : 1 - u ^ 2 ≤ Real.exp (-u ^ 2) := by linarith [Real.add_one_le_exp (-u ^ 2)]
        have h0le : 0 ≤ 1 - 3 * l1Norm x - 3 * |y| := by dsimp [u] at h; linarith
        have hmax : |max (1 - 3 * l1Norm x - 3 * |y|) 0| = 1 - 3 * u := by
          rw [max_eq_left h0le, abs_of_nonneg h0le]; dsimp [u]; ring
        rw [hmax]
        exact (hlin.trans hexp).trans (Real.exp_le_exp.mpr (by linarith))
      · rw [not_le] at h
        rw [max_eq_right (by linarith), abs_zero]
        exact (Real.exp_pos _).le
    have hK0 : kernelExample 4 0 0 = C4 ^ 2 := by
      rw [kernelExample_eq_single_err, show roundEx 4 (0 : (Fin 4 → ℝ) × ℝ) = 0 from by
        ext <;> simp <;> norm_num, show latEx 4 0 = 0 from by ext <;> simp, sub_zero, hphi0, sq]
    have hC4_sq : C4 ^ 2 = (3 / 2 : ℝ) ^ 5 * ((Nat.factorial 7 : ℝ) / 2) := by
      dsimp only [C4]
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((3 / 2 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num),
        show (((4 : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h137 : 137 < C4 := by
      have hsq : (137 : ℝ) ^ 2 < C4 ^ 2 := by rw [hC4_sq]; norm_num [Nat.factorial]
      nlinarith [sq_nonneg (C4 - 137)]
    have hpi : (1 / 2 : ℝ) ^ ((4 : ℝ) / 2) * (C4 * (2 * Real.pi ^ 2) * Real.sqrt Real.pi / 2) *
        Real.Gamma ((4 : ℝ) / 2) *
        Real.exp (-(1 / 4 : ℝ) * (Real.sqrt (∑ i : Fin 4, ((0 : Fin 4 → ℝ) i - 0) ^ 2) +
          |(0 : ℝ) - 0|) ^ 2) < 8 * C4 := by
      rw [show (4 : ℝ) / 2 = 2 by norm_num, Real.Gamma_two]
      simp only [Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero, abs_zero, add_zero, mul_zero, Real.exp_zero, mul_one]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
      have hspi : Real.sqrt Real.pi < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith)
      have hprod : Real.pi ^ 2 * Real.sqrt Real.pi < 32 := by
        nlinarith [Real.pi_pos, Real.sqrt_nonneg Real.pi]
      have hstep : C4 * (Real.pi ^ 2 * Real.sqrt Real.pi) < C4 * 32 :=
        mul_lt_mul_of_pos_left hprod hC4_pos
      linarith
    exact ⟨hphi_gauss, hK0 ▸ hpi.trans (by nlinarith)⟩
  · intro n
    have hexp4 : Real.exp 4 < (11 / 4 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    have hlog2 : 0 < Real.log 2 ∧ Real.log 2 < 7 / 10 :=
      ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
    have hlog4 : Real.log 2 ^ 4 < (7 / 10 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hlog2.2 hlog2.1.le (by norm_num)
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hnum : Real.sqrt 2 * (Real.exp 4 / (32 * 1024) * (Real.log 2) ^ 4) <
        (2 : ℝ) ^ (-10 : ℤ) := by
      have h1 : Real.sqrt 2 * (Real.exp 4 / (32 * 1024) * (Real.log 2) ^ 4) <
          (3 / 2 : ℝ) * (((11 / 4 : ℝ) ^ 4) / (32 * 1024) * ((7 / 10 : ℝ) ^ 4)) := by
        gcongr
      exact lt_trans h1 (by norm_num)
    have hn3 : 0 < ((n : ℝ) + 3) ^ (-4 : ℤ) := by positivity
    calc Real.sqrt 2 * (Real.exp 4 / (32 * 1024) * (Real.log 2 / ((n : ℝ) + 3)) ^ 4)
        = (Real.sqrt 2 * (Real.exp 4 / (32 * 1024) * (Real.log 2) ^ 4)) *
            ((n : ℝ) + 3) ^ (-4 : ℤ) := by
          rw [div_pow, zpow_neg]; norm_cast; ring
      _ < (2 : ℝ) ^ (-10 : ℤ) * ((n : ℝ) + 3) ^ (-4 : ℤ) := mul_lt_mul_of_pos_right hnum hn3
  · intro k hk
    have h0_eq : kernelExample 15 0 = (phiExample 15 0) • phiExample 15 := funext fun w ↦ by
      rw [kernelExample_eq_single_err, show roundEx 15 (0 : (Fin 15 → ℝ) × ℝ) = 0 from by
        ext <;> simp <;> norm_num, show latEx 15 0 = 0 from by ext <;> simp, sub_zero, sub_zero]
      rfl
    have hnrm : mixedFunNorm 15 (kernelExample 15 0) 2 2 = phiExample 15 0 := by
      rw [h0_eq, mixedFunNorm_smul_eq _ (phiExample_continuous 15), (phiExample_l2_norm 15).2,
        mul_one, abs_of_nonneg (phiExample_nonneg 15 0)]
    have hC15_sq : (phiExample 15 0) ^ 2 = (3 / 2 : ℝ) ^ 16 * ((Nat.factorial 18 : ℝ) / 2) := by
      rw [phiExample_def]
      simp only [Prod.fst_zero, Prod.snd_zero, l1Norm_zero, mul_zero, abs_zero, sub_zero,
        max_eq_left, zero_le_one, mul_one]
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((3 / 2 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num),
        show ((((15 : ℕ) : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hk_gt : (10 : ℝ) ^ 9 < k := by
      have hsq : ((10 : ℝ) ^ 9) ^ 2 < (phiExample 15 0) ^ 2 := by
        rw [hC15_sq]; norm_num [Nat.factorial]
      have h10 : (10 : ℝ) ^ 9 < phiExample 15 0 := by
        nlinarith [sq_nonneg (phiExample 15 0 - 10 ^ 9), phiExample_nonneg 15 0]
      exact h10.trans_le (hnrm ▸ hk 0)
    refine ⟨hk_gt, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) < 4 * ((2 : ℝ) ^ (-10 : ℤ) * ((15 : ℝ) + 3) ^ (-4 : ℤ)) * (10 : ℝ) ^ 9 := by
      norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-10 : ℤ) * ((15 : ℝ) + 3) ^ (-4 : ℤ) by positivity]
  · intro K D G b hG hb0 hb_le A
    have hKz_eq : ∀ z, mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2) =
        |phiExample 1 (z - latEx 1 (roundEx 1 z))| := fun z ↦ by
      rw [conjExp_two_eq]
      have hz_fun : K z = phiExample 1 (z - latEx 1 (roundEx 1 z)) •
          fun w ↦ phiExample 1 (w - latEx 1 (roundEx 1 z)) :=
        funext fun w ↦ kernelExample_eq_single_err 1 z w
      rw [hz_fun, mixedFunNorm_smul_eq (g := fun w ↦ phiExample 1 (w - latEx 1 (roundEx 1 z))) _
          ((phiExample_continuous 1).comp (continuous_id.sub continuous_const)) 2 2,
        phiExample_shift_norm_two, mul_one]
    have hC1 : phiExample 1 0 = (3 / 2 : ℝ) * Real.sqrt 12 := by
      rw [phiExample_def]; simp [l1Norm_zero, show (Nat.factorial (1 + 3) : ℝ) / 2 = 12 by
        norm_num [Nat.factorial], show (((1 : ℝ) + 1) / 2) = 1 by norm_num]
    have hC1_sq : (phiExample 1 0) ^ 2 = 27 := by
      rw [hC1, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hD_eq : D = 2 * phiExample 1 0 := by
      have h0_mem : (0 : (Fin 1 → ℝ) × ℝ) ∈ cube 1 1 1 := by
        rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc]
        exact ⟨fun _ ↦ by norm_num, by norm_num⟩
      have hup : ∀ y ∈ (fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) '' cube 1 1 1,
          y ≤ phiExample 1 0 := by
        rintro _ ⟨z, _, rfl⟩; dsimp only; rw [hKz_eq z]
        have hC1' : (3 / 2 : ℝ) ^ ((((1 : ℕ) : ℝ) + 1) / 2) *
            Real.sqrt ((Nat.factorial (1 + 3) : ℝ) / 2) = phiExample 1 0 := by
          rw [phiExample_def]; simp [l1Norm_zero]
        exact (phiExample_le_const 1 _).trans_eq hC1'
      have hK0 : mixedFunNorm 1 (K 0) (conjExp 2) (conjExp 2) = phiExample 1 0 := by
        rw [hKz_eq 0, show roundEx 1 (0 : (Fin 1 → ℝ) × ℝ) = 0 from by
          ext <;> simp <;> norm_num, show latEx 1 0 = 0 from by ext <;> simp, sub_zero,
          abs_of_nonneg (phiExample_nonneg 1 0)]
      have hsup : sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) '' cube 1 1 1) =
          phiExample 1 0 :=
        le_antisymm (csSup_le ⟨_, ⟨0, h0_mem, rfl⟩⟩ hup)
          (hK0 ▸ le_csSup ⟨phiExample 1 0, hup⟩ ⟨0, h0_mem, rfl⟩)
      dsimp only [D]; rw [hsup]; ring
    have hD_pos : 0 < D := by
      have : 0 < phiExample 1 0 := by rw [hC1]; positivity
      linarith
    have hD_sq : D ^ 2 = 108 := by rw [hD_eq]; nlinarith [hC1_sq]
    have hA_gt : 4 < A := by
      have hlog6 : (1 : ℝ) < Real.log (3 / (1 / 2 : ℝ)) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      have hU_eq : (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ (2 * ((2 : ℝ) * 2)) *
          D ^ (2 * (1 - (2 : ℝ) * 2)) = 1 / 1024 * ((108 : ℝ) ^ 3)⁻¹ := by
        have h1 : D ^ (2 * (1 - (2 : ℝ) * 2)) = ((108 : ℝ) ^ 3)⁻¹ := by
          rw [show (2 * (1 - (2 : ℝ) * 2)) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
            zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast]
          have h6 : D ^ (6 : ℕ) = (D ^ 2) ^ 3 := by ring
          rw [h6, hD_sq]
        rw [h1]; norm_num
      have hN_ge : 12 < 12 * (1 : ℝ) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 2) +
          D ^ (1 - (2 : ℝ) * 2) * (1 : ℝ) ^ (1 * 2) * (1 : ℝ) ^ 2 := by
        have hD3 : 0 < D ^ (1 - (2 : ℝ) * 2) := by positivity
        have h12 : (12 : ℝ) * (1 : ℝ) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 2) = 12 := by norm_num
        have h1p : (1 : ℝ) ^ (1 * 2) * (1 : ℝ) ^ 2 = 1 := by norm_num
        rw [h12, mul_assoc, h1p, mul_one]; linarith
      have hG_gt : 1 < (G * (1 + 1) ^ (1 ^ 2 + 1) + Real.log (3 / (1 / 2 : ℝ))) := by
        have : 0 < G * (1 + 1) ^ (1 ^ 2 + 1) := by positivity
        linarith
      dsimp only [A]; rw [hU_eq]
      have hnum : 4 * (1 / 1024 * ((108 : ℝ) ^ 3)⁻¹) <
          (2 : ℝ) ^ 10 * ((1 : ℝ) + 3) ^ 4 * (G * (1 + 1) ^ (1 ^ 2 + 1) +
            Real.log (3 / (1 / 2 : ℝ))) *
            (12 * (1 : ℝ) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 2) +
              D ^ (1 - (2 : ℝ) * 2) * (1 : ℝ) ^ (1 * 2) * (1 : ℝ) ^ 2) := by
        have h1 : (2 : ℝ) ^ 10 * ((1 : ℝ) + 3) ^ 4 * 1 * 12 ≤
            (2 : ℝ) ^ 10 * ((1 : ℝ) + 3) ^ 4 * (G * (1 + 1) ^ (1 ^ 2 + 1) +
              Real.log (3 / (1 / 2 : ℝ))) *
              (12 * (1 : ℝ) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 2) +
                D ^ (1 - (2 : ℝ) * 2) * (1 : ℝ) ^ (1 * 2) * (1 : ℝ) ^ 2) := by
          gcongr
        have h0 : 4 * (1 / 1024 * ((108 : ℝ) ^ 3)⁻¹) <
            (2 : ℝ) ^ 10 * ((1 : ℝ) + 3) ^ 4 * 1 * 12 := by
          norm_num
        exact h0.trans_le h1
      exact (lt_div_iff₀ (by positivity)).mpr hnum
    let m : ℕ := Nat.floor (Real.sqrt A) + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hsqrt_lt : Real.sqrt A < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (Real.sqrt A)
    have hm_le : (m : ℝ) ≤ Real.sqrt A + 1 := by
      have := Nat.floor_le (Real.sqrt_nonneg A); push_cast [m]; linarith
    have hm_lt_A : (m : ℝ) < A := by
      have hsq : Real.sqrt A < A - 1 := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ A), Real.sqrt_nonneg A]
      linarith
    have hA_div : A / (1 * m : ℝ) < (1 * m : ℝ) := by
      rw [one_mul, div_lt_iff₀ (by positivity), ← sq, ← Real.sq_sqrt (by linarith : 0 ≤ A)]
      exact pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg A) (by norm_num)
    refine ⟨1, m, Nat.one_pos, hm_pos, by simpa using hA_div, by simpa using hm_lt_A, ?_⟩
    set num := 12 * (1 : ℝ) ^ (2 * 1 * 2) * (1 : ℝ) ^ (2 * 2) +
      D ^ (1 - (2 : ℝ) * 2) * (1 : ℝ) ^ (1 * 2) * (1 : ℝ) ^ 2
    set den := (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ (2 * ((2 : ℝ) * 2)) *
      D ^ (2 * (1 - (2 : ℝ) * 2))
    have hnum0 : 0 < num := by dsimp [num]; positivity
    have hden0 : 0 < den := by dsimp [den]; positivity
    have hlog_lt : b * (den * (1 * (m : ℝ)) / num) <
        G * (1 + 1) ^ (1 ^ 2 + 1) + Real.log (3 / (1 / 2 : ℝ)) := by
      have h1 : b * (den * (1 * (m : ℝ)) / num) <
          ((2 : ℝ) ^ (-10 : ℤ) * ((1 : ℝ) + 3) ^ (-4 : ℤ)) * (den * A / num) := by
        have hstep : den * (1 * (m : ℝ)) / num < den * A / num := by
          gcongr; simpa using hm_lt_A
        exact (mul_le_mul_of_nonneg_right hb_le (by positivity)).trans_lt
          (mul_lt_mul_of_pos_left hstep (by positivity))
      refine h1.trans_eq ?_
      have hA_eq : A = (2 : ℝ) ^ 10 * ((1 : ℝ) + 3) ^ 4 *
          (G * (1 + 1) ^ (1 ^ 2 + 1) + Real.log (3 / (1 / 2 : ℝ))) * num / den := rfl
      rw [hA_eq, show (2 : ℝ) ^ (-10 : ℤ) * ((1 : ℝ) + 3) ^ (-4 : ℤ) =
          (((2 : ℝ) ^ 10 * ((1 : ℝ) + 3) ^ 4)⁻¹) by norm_num]
      field_simp [hnum0.ne', hden0.ne']
    have hexp : 1 / 6 < Real.exp (G * (1 + 1) ^ (1 ^ 2 + 1)) *
        Real.exp (-b * (den * (1 * (m : ℝ)) / num)) := by
      rw [← Real.exp_add, show (1 / 6 : ℝ) = Real.exp (-Real.log (3 / (1 / 2 : ℝ))) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      exact Real.exp_lt_exp.mpr (by linarith)
    have harg_eq : -b * ((1 / 2 : ℝ) ^ 2 * (1 * m : ℝ) * (1 - (1 / 2 : ℝ)) ^ (2 * ((2 : ℝ) * 2)) *
        D ^ (2 * (1 - (2 : ℝ) * 2)) / num) = -b * (den * (1 * (m : ℝ)) / num) := by
      dsimp only [den]; ring
    rw [Nat.cast_one, harg_eq]; linarith

end Erratum5

section Erratum7

private noncomputable abbrev phiR (z : (Fin 1 → ℝ) × ℝ) : ℝ :=
  6 * trap 0 (1 / 4) (z.1 0) * trap 0 (1 / 4) z.2
private abbrev castR (v : (Fin 1 → ℤ) × ℤ) : (Fin 1 → ℝ) × ℝ :=
  (fun _ ↦ (v.1 0 : ℝ), (v.2 : ℝ))
private noncomputable abbrev roundR (z : (Fin 1 → ℝ) × ℝ) : (Fin 1 → ℤ) × ℤ :=
  (fun _ ↦ ⌊z.1 0 + 1 / 2⌋, ⌊z.2 + 1 / 2⌋)

private lemma roundR_sep {z : (Fin 1 → ℝ) × ℝ} {v : (Fin 1 → ℤ) × ℤ} (hne : v ≠ roundR z) :
    (1 / 2 : ℝ) ≤ ‖z - castR v‖ := by
  by_contra hlt; rw [not_le, Prod.norm_def, max_lt_iff] at hlt
  refine hne (Prod.ext (funext fun i ↦ ?_) ?_)
  · rw [Fin.eq_zero i]
    have hi : |z.1 0 - (v.1 0 : ℝ)| < 1 / 2 := by
      have h1 := norm_le_pi_norm (z - castR v).1 0
      simp only [Real.norm_eq_abs, Prod.fst_sub, Pi.sub_apply, castR] at h1
      exact h1.trans_lt hlt.1
    rw [abs_lt] at hi; exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
  · have hy : |z.2 - (v.2 : ℝ)| < 1 / 2 := by simpa [Real.norm_eq_abs, castR] using hlt.2
    rw [abs_lt] at hy; exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm

private lemma castR_sep {u v : (Fin 1 → ℤ) × ℤ} (hne : u ≠ v) :
    (1 : ℝ) ≤ ‖castR u - castR v‖ := by
  rw [Prod.norm_def, le_max_iff]
  by_cases h2 : u.2 = v.2
  · left
    have h1 : u.1 0 ≠ v.1 0 := fun h ↦
      hne (Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h) h2)
    refine (norm_le_pi_norm (castR u - castR v).1 0).trans' ?_
    simp only [Real.norm_eq_abs, Prod.fst_sub, Pi.sub_apply, castR]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h1)
  · right
    simp only [Real.norm_eq_abs, Prod.snd_sub, castR]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h2)

private lemma int_ball32_count (t : ℝ) :
    (2 : ℝ≥0∞) ≤ ∑' j : ℤ, (Metric.ball (j : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∧
      ∑' j : ℤ, (Metric.ball (j : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ≤ 5 := by
  let k : ℤ := ⌊t⌋
  have hk1 : (k : ℝ) ≤ t := Int.floor_le t
  have hk2 : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
  have hmem : ∀ j : ℤ, t ∈ Metric.ball (j : ℝ) (3 / 2) ↔ |t - (j : ℝ)| < 3 / 2 := fun j ↦ by
    simp [Metric.mem_ball, Real.dist_eq]
  refine ⟨?_, ?_⟩
  · have h0 : t ∈ Metric.ball (k : ℝ) (3 / 2) :=
      (hmem k).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h1 : t ∈ Metric.ball ((k + 1 : ℤ) : ℝ) (3 / 2) :=
      (hmem (k + 1)).mpr (abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
    calc (2 : ℝ≥0∞) = ∑ j ∈ ({k, k + 1} : Finset ℤ),
          (Metric.ball (j : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
            rw [Finset.sum_pair (by omega), Set.indicator_of_mem h0, Set.indicator_of_mem h1]
            norm_num
      _ ≤ _ := sum_le_tsum _
  · rw [tsum_eq_sum (s := Finset.Icc (k - 2) (k + 2)) fun j hj ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      refine Set.indicator_of_notMem (fun h ↦ ?_) _; have ha := abs_lt.mp ((hmem j).mp h)
      rcases hj with hlt | hgt
      · have hle : (j : ℝ) ≤ (k : ℝ) - 3 := by exact_mod_cast (by omega : j ≤ k - 3)
        linarith
      · have hge : (k : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ j)
        linarith]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun j _ ↦ by
      by_cases h : t ∈ Metric.ball (j : ℝ) (3 / 2) <;> simp [h]).trans_eq (by
      rw [Finset.sum_const, Int.card_Icc, show k + 2 + 1 - (k - 2) = 5 by omega]; simp)

/-- Genuine-carrier counterexample on the orthonormal `ℤ^2` lattice kernel `K`: `K` satisfies
continuity, symmetry, kernel decay, regularity, and idempotency, and `(ℤ^2, η = 3/2)` satisfies
relative separation, gap, and unit box density, while `dim(V_4) = 25 > 16 = 4^2 * N_0(Γ)` and the
unguarded covering bound `exp(d_ε log(8D / ε))` is strictly less than `1` whenever `ε = 16 D`. -/
theorem erratum_remark3_5_covering_counterexample :
    ∃ (K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ)
      (x : (Fin 1 → ℤ) → Fin 1 → ℝ) (y : ℤ → ℝ) (c α β η : ℝ),
      Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧ HasKernelDecay 1 K 2 2 c α β ∧
      IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 2 2 ∧
      IsRelSeparated 1 x y η ∧ HasGap 1 x y η ∧ 0 < η ∧ η < 2 / 1 ∧
      gridDensity 1 x y = 1 ∧
      ((4 : ℝ) ^ (1 + 1) * gridDensity 1 x y <
        (Module.finrank ℝ (finiteDimSubspace 1 K 2 2 η 4 x y) : ℝ) ∧
        Module.finrank ℝ (finiteDimSubspace 1 K 2 2 η 4 x y) = 25 ∧
        (4 : ℝ) ^ (1 + 1) * gridDensity 1 x y = 16) ∧
      (unitConcentratedSet 1 K 2 2 1 1 (1 / 2)).Nonempty ∧
      (let D : ℝ := sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) ''
        cube 1 1 1) / (1 - (1 / 2 : ℝ))
       0 < D ∧
       ∀ (d_eps : ℝ) (A : Finset ((Fin 1 → ℝ) × ℝ → ℝ)), 0 < d_eps → A.Nonempty →
         Real.exp (d_eps * Real.log (8 * D / (16 * D))) < (A.card : ℝ)) := by
  classical
  rcases scaled_trap_props (c := 1) (a := 0) (b := 1 / 4) (M := 1 / 4) (by norm_num) le_rfl
    (by norm_num) le_rfl with ⟨htc, htsupp, htb, htl, _, _, _, htsqi, _⟩
  rcases prod1D_props (c := 6) (M := 1 / 4) (Bu := 1) (Bv := 1) (Lu := 4) (Lv := 4) (by norm_num)
    htc htc htsupp htsupp htb htb
    (fun t₁ t₂ ↦ (htl t₁ t₂).trans_eq (by norm_num))
    (fun t₁ t₂ ↦ (htl t₁ t₂).trans_eq (by norm_num)) with
    ⟨hφ_cont0, _, hφ_bd, hφ_lip⟩
  have hφ_cont : Continuous phiR := by simpa only [one_mul] using hφ_cont0
  have hφ_bd' : ∀ z, |phiR z| ≤ 6 := fun z ↦ by
    simpa only [one_mul] using (hφ_bd z).trans_eq (by norm_num)
  have hφ_lip' : ∀ z₁ z₂, |phiR z₁ - phiR z₂| ≤ 48 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    simpa only [one_mul] using (hφ_lip z₁ z₂).trans_eq (by norm_num)
  have hφ_supp : ∀ z, 1 / 4 ≤ ‖z‖ → phiR z = 0 := fun z hz ↦ by
    rw [Prod.norm_def, fin1_norm_eq, Real.norm_eq_abs, le_max_iff] at hz
    dsimp only [phiR]
    rcases hz with h | h
    · rw [trap_eq_zero_of_le_abs (by norm_num) h, mul_zero, zero_mul]
    · rw [trap_eq_zero_of_le_abs (by norm_num) h, mul_zero]
  have hφ_sq : ∫ w, (phiR w) ^ 2 ∂μ1 = 1 := by
    rw [show (fun w : (Fin 1 → ℝ) × ℝ ↦ (phiR w) ^ 2) = fun w ↦
        (36 * trap 0 (1 / 4) (w.1 0) ^ 2) * trap 0 (1 / 4) w.2 ^ 2 from funext fun _ ↦ by ring,
      integral_prod_1d (u := fun t ↦ 36 * trap 0 (1 / 4) t ^ 2) (v := fun t ↦ trap 0 (1 / 4) t ^ 2),
      integral_const_mul, trap_sq_integral le_rfl (by norm_num)]; norm_num
  have hφ_shift_sq : ∀ v : (Fin 1 → ℤ) × ℤ, ∫ w, (phiR (w - castR v)) ^ 2 ∂μ1 = 1 := fun v ↦ by
    have hmp := (measurePreserving_sub_right (volume : Measure (Fin 1 → ℝ)) (castR v).1).prod
      (measurePreserving_sub_right (volume : Measure ℝ) (castR v).2)
    exact (hmp.integral_comp ((MeasurableEquiv.subRight (castR v)).measurableEmbedding)
      (fun w : (Fin 1 → ℝ) × ℝ ↦ (phiR w) ^ 2)).trans hφ_sq
  have hφ_shift_norm : ∀ v, mixedFunNorm 1 (fun w ↦ phiR (w - castR v)) 2 2 = 1 := fun v ↦ by
    have hc : Continuous fun w ↦ phiR (w - castR v) :=
      hφ_cont.comp (continuous_id.sub continuous_const)
    have hs : ∀ w, ‖castR v‖ + 1 / 4 < ‖w‖ → phiR (w - castR v) = 0 := fun w hw ↦
      hφ_supp _ (by
        have h := norm_add_le (w - castR v) (castR v); rw [sub_add_cancel] at h; linarith)
    rw [funNorm_two_eq_sqrt_integral hc (integrable_sq_of_closedBall hc hs), hφ_shift_sq v,
      Real.sqrt_one]
  let K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ :=
    fun z w ↦ ∑' v : (Fin 1 → ℤ) × ℤ, phiR (z - castR v) * phiR (w - castR v)
  have hK_sym : ∀ a b, K a b = K b a := fun a b ↦ tsum_congr fun v ↦ mul_comm _ _
  have hK_eq : ∀ z w, K z w = phiR (z - castR (roundR z)) * phiR (w - castR (roundR z)) :=
    fun z w ↦ tsum_eq_single (roundR z) fun v hv ↦ by
      rw [hφ_supp _ ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (roundR_sep hv)), zero_mul]
  have hK_cont : Continuous (Function.uncurry K) := by
    rw [continuous_iff_continuousAt]; rintro ⟨z₀, w₀⟩
    by_cases h : ∃ v : (Fin 1 → ℤ) × ℤ, ‖z₀ - castR v‖ < 1 / 3
    · rcases h with ⟨v, hv⟩
      refine ((hφ_cont.comp (continuous_fst.sub (continuous_const (y := castR v)))).mul
        (hφ_cont.comp (continuous_snd.sub (continuous_const (y := castR v))))
        ).continuousAt.congr ?_
      filter_upwards [Metric.ball_mem_nhds (z₀, w₀) (by norm_num : (0 : ℝ) < 1 / 12)] with p hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hp
      have hz : ‖p.1 - castR v‖ < 1 / 2 := by
        have htri := norm_add_le (p.1 - z₀) (z₀ - castR v)
        rw [sub_add_sub_cancel] at htri; linarith [hp.1]
      have hvr : v = roundR p.1 := by by_contra hne; linarith [roundR_sep hne]
      exact (by simpa [Function.uncurry, hvr] using (hK_eq p.1 p.2).symm :
        phiR (p.1 - castR v) * phiR (p.2 - castR v) = Function.uncurry K p)
    · push Not at h; refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (z₀, w₀) (by norm_num : (0 : ℝ) < 1 / 12)] with p hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hp
      have htri := norm_add_le (z₀ - p.1) (p.1 - castR (roundR p.1))
      rw [sub_add_sub_cancel] at htri
      have h14 : 1 / 4 ≤ ‖p.1 - castR (roundR p.1)‖ := by
        have := h (roundR p.1); have := norm_sub_rev z₀ p.1; linarith [hp.1]
      exact (by simp [Function.uncurry, hK_eq p.1 p.2, hφ_supp _ h14] :
        (0 : ℝ) = Function.uncurry K p)
  have hK_band : ∀ z w, 1 / 2 < ‖z - w‖ → K z w = 0 := fun z w hzw ↦ by
    rw [hK_eq z w]; by_cases h1 : 1 / 4 ≤ ‖z - castR (roundR z)‖
    · rw [hφ_supp _ h1, zero_mul]
    · have htri := norm_sub_le (z - castR (roundR z)) (w - castR (roundR z))
      rw [show (z - castR (roundR z)) - (w - castR (roundR z)) = z - w by abel] at htri
      rw [not_le] at h1; rw [hφ_supp (w - castR (roundR z)) (by linarith), mul_zero]
  have hK_lip : ∀ z₁ w₁ z w, |K z₁ w₁ - K z w| ≤ 576 * (‖w₁ - w‖ + ‖z₁ - z‖) := by
    intro z₁ w₁ z w; let S : Finset ((Fin 1 → ℤ) × ℤ) := {roundR z₁, roundR z}
    have hS : ∀ {a b : (Fin 1 → ℝ) × ℝ}, roundR a ∈ S →
        K a b = ∑ v ∈ S, phiR (a - castR v) * phiR (b - castR v) := fun {a b} ha ↦
      tsum_eq_sum fun v hv ↦ by
        have hne : v ≠ roundR a := fun h ↦ hv (h ▸ ha)
        rw [hφ_supp _ ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (roundR_sep hne)), zero_mul]
    rw [hS (Finset.mem_insert_self ..), hS (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ 288 * (‖w₁ - w‖ + ‖z₁ - z‖)) fun v _ ↦ ?_).trans ?_)
    · rw [show phiR (z₁ - castR v) * phiR (w₁ - castR v) - phiR (z - castR v) * phiR (w - castR v) =
        phiR (z₁ - castR v) * (phiR (w₁ - castR v) - phiR (w - castR v)) +
        (phiR (z₁ - castR v) - phiR (z - castR v)) * phiR (w - castR v) by ring]
      have hl1 := hφ_lip' (w₁ - castR v) (w - castR v)
      have hl2 := hφ_lip' (z₁ - castR v) (z - castR v)
      rw [sub_sub_sub_cancel_right] at hl1 hl2
      have hm1 := abs_mul (phiR (z₁ - castR v)) (phiR (w₁ - castR v) - phiR (w - castR v))
      have hm2 := abs_mul (phiR (z₁ - castR v) - phiR (z - castR v)) (phiR (w - castR v))
      linarith [abs_add_le (phiR (z₁ - castR v) * (phiR (w₁ - castR v) - phiR (w - castR v)))
          ((phiR (z₁ - castR v) - phiR (z - castR v)) * phiR (w - castR v)),
        mul_le_mul (hφ_bd' (z₁ - castR v)) hl1 (abs_nonneg _) (by norm_num),
        mul_le_mul hl2 (hφ_bd' (w - castR v)) (abs_nonneg _) (by positivity)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hdec : ∃ c, HasKernelDecay 1 K 2 2 c 10 10 := by
    have h2inv : ((conjExp (2 : ℝ≥0∞))⁻¹).toReal = 1 / 2 := by
      rw [conjExp_two_eq, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    refine ⟨_, hasKernelDecay_of_band_bound (R₀ := 1 / 2) (B := 36) (by norm_num) (by norm_num)
      (fun z w ↦ ?_) hK_band (by rw [h2inv]; norm_num) (by rw [h2inv]; norm_num)⟩
    rw [hK_eq z w, abs_mul]
    exact (mul_le_mul (hφ_bd' _) (hφ_bd' _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rcases hdec with ⟨c, hdecK⟩
  have hregK : IsRegularKernel 1 K :=
    isRegularKernel_of_band_lip hK_cont (R₀ := 1 / 2) (L := 576) (by norm_num) (by norm_num)
      hK_band hK_lip
  have hIdemK : IsIdempotentKernel 1 K 2 2 := fun f hf ↦ by
    have hKlt : eWnorm 1 (fun z w ↦ ‖K z w‖ₑ) < ∞ := eWnorm_lt_top_of_hasKernelDecay hdecK
    refine ⟨memMixedFun_integralOp hregK.1 hKlt hf (by norm_num) (by norm_num), fun z ↦ ?_⟩
    set v₀ := roundR z
    have hTf_w : ∀ w, ‖w - castR v₀‖ < 1 / 4 →
        integralOp 1 K f w = phiR (w - castR v₀) * ∫ u, phiR (u - castR v₀) * f u ∂μ1 :=
      fun w hw ↦ by
        have hwv : roundR w = v₀ := by by_contra hne; linarith [roundR_sep (Ne.symm hne)]
        rw [integralOp_def, show (fun u ↦ K w u * f u) = fun u ↦
            phiR (w - castR v₀) * (phiR (u - castR v₀) * f u) from funext fun u ↦ by
          rw [hK_eq w u, hwv]; ring, integral_const_mul]
    rw [integralOp_def, show (fun w ↦ K z w * integralOp 1 K f w) = fun w ↦
        (phiR (z - castR v₀) * ∫ u, phiR (u - castR v₀) * f u ∂μ1) * (phiR (w - castR v₀)) ^ 2 from
      funext fun w ↦ by
        rw [hK_eq z w]
        by_cases hw : ‖w - castR v₀‖ < 1 / 4
        · rw [hTf_w w hw]; ring
        · rw [hφ_supp _ (not_lt.mp hw)]; ring,
      integral_const_mul, hφ_shift_sq v₀, mul_one, integralOp_def,
      show (fun u ↦ K z u * f u) = fun u ↦ phiR (z - castR v₀) * (phiR (u - castR v₀) * f u) from
        funext fun u ↦ by rw [hK_eq z u]; ring, integral_const_mul]
  let xR : (Fin 1 → ℤ) → Fin 1 → ℝ := fun i _ ↦ (i 0 : ℝ)
  let yR : ℤ → ℝ := fun j ↦ (j : ℝ)
  have hXeq : ∀ z : Fin 1 → ℝ,
      ∑' i : Fin 1 → ℤ, (Metric.ball (xR i) (3 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
      ∑' j : ℤ, (Metric.ball (yR j) (3 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z 0) := fun z ↦ by
    rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]; refine tsum_congr fun j ↦ ?_
    have hmem : z ∈ Metric.ball (xR ((Equiv.funUnique (Fin 1) ℤ).symm j)) (3 / 2) ↔
        z 0 ∈ Metric.ball (yR j) (3 / 2) := by
      simp [Metric.mem_ball, dist_eq_norm, fin1_norm_eq, xR, yR]
    by_cases h : z 0 ∈ Metric.ball (yR j) (3 / 2)
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  have hsepG : IsRelSeparated 1 xR yR (3 / 2) :=
    ⟨by norm_num, lt_of_le_of_lt (iSup_le fun z ↦ by rw [hXeq]; exact (int_ball32_count _).2)
      (by norm_num), lt_of_le_of_lt (iSup_le fun t ↦ (int_ball32_count t).2) (by norm_num)⟩
  have hgapG : HasGap 1 xR yR (3 / 2) :=
    ⟨lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2)
      (le_iInf fun z ↦ by rw [hXeq]; exact (int_ball32_count _).1),
     lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) (le_iInf fun t ↦ (int_ball32_count t).1)⟩
  have hdens : gridDensity 1 xR yR = 1 := by
    have hterm : ∀ k : (Fin 1 → ℤ) × ℤ, ∑' p : (Fin 1 → ℤ) × ℤ,
        (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (xR p.1, yR p.2) = 1 := fun k ↦ by
      have hcast : ∀ p : (Fin 1 → ℤ) × ℤ, (xR p.1, yR p.2) = castR p := fun p ↦
        Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]) rfl
      have hk_eq : (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) = castR k :=
        Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]) rfl
      simp_rw [hcast, hk_eq]
      rw [tsum_eq_single k fun p hp ↦ Set.indicator_of_notMem (fun hmem ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
        linarith [castR_sep hp.symm]) _,
        Set.indicator_of_mem (Metric.mem_closedBall_self (by norm_num))]
    have hdens_eq : gridDensity 1 xR yR =
        (⨆ k : (Fin 1 → ℤ) × ℤ, ∑' p : (Fin 1 → ℤ) × ℤ,
          (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (xR p.1, yR p.2)).toReal := rfl
    rw [hdens_eq]; simp_rw [hterm, ciSup_const, ENNReal.toReal_one]
  have hAtom : ∀ v z, frameAtom 1 K 2 2 (3 / 2) (castR v) z = (1 / 4 : ℝ) * phiR (z - castR v) := by
    intro v z
    have hKwz : ∀ w ∈ Metric.closedBall (castR v) (3 / 4),
        K w z = phiR (w - castR v) * phiR (z - castR v) := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      exact tsum_eq_single v fun v' hv' ↦ by
        have htri := norm_add_le (castR v - w) (w - castR v')
        rw [sub_add_sub_cancel, norm_sub_rev (castR v) w] at htri
        rw [hφ_supp _ (by linarith [castR_sep hv'.symm]), zero_mul]
    have hset_int : ∫ w in Metric.closedBall (castR v) (3 / 4), phiR (w - castR v) ∂μ1 = 3 / 8 := by
      rw [show (fun w : (Fin 1 → ℝ) × ℝ ↦ phiR (w - castR v)) = fun w ↦
          (6 * trap 0 (1 / 4) (w.1 0 - (castR v).1 0)) * trap 0 (1 / 4) (w.2 - (castR v).2) from
          rfl, integral_prod_1d_closedBall (u := fun t ↦ 6 * trap 0 (1 / 4) (t - (castR v).1 0))
            (v := fun t ↦ trap 0 (1 / 4) (t - (castR v).2)) (castR v) (by norm_num)]
      have h1d : ∀ a : ℝ, ∫ t in Set.Icc (a - 3 / 4) (a + 3 / 4), trap 0 (1 / 4) (t - a) = 1 / 4 :=
        fun a ↦ by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
              exact trap_eq_zero_of_le_abs (by norm_num) (ht.elim
                (fun h ↦ (by linarith : 1 / 4 ≤ -(t - a)).trans (neg_le_abs _))
                fun h ↦ (by linarith : 1 / 4 ≤ t - a).trans (le_abs_self _)),
            integral_sub_right_eq_self (trap 0 (1 / 4)), trap_integral le_rfl (by norm_num)]
          norm_num
      rw [integral_const_mul, h1d, h1d]; norm_num
    rw [frameAtom_def, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
      setIntegral_congr_fun measurableSet_closedBall fun w hw ↦ hKwz w hw,
      show (fun w ↦ phiR (w - castR v) * phiR (z - castR v)) = fun w ↦
        phiR (z - castR v) * phiR (w - castR v) from funext fun _ ↦ mul_comm _ _,
      integral_const_mul, hset_int,
      show -(1 / (2 : ℝ≥0∞).toReal) - ((1 : ℕ) : ℝ) / (2 : ℝ≥0∞).toReal = ((-1 : ℤ) : ℝ) by
        norm_num,
      Real.rpow_intCast]; norm_num; ring
  let S25 : Finset (ℤ × ℤ) := Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2
  have hS25_card : S25.card = 25 := by
    dsimp [S25]; rw [Finset.card_product, Int.card_Icc]; norm_num
  let basis : S25 → ((Fin 1 → ℝ) × ℝ → ℝ) := fun s ↦
    frameAtom 1 K 2 2 (3 / 2) (castR (fun _ ↦ s.1.1, s.1.2))
  have hspan_eq :
      finiteDimSubspace 1 K 2 2 (3 / 2) 4 xR yR = Submodule.span ℝ (Set.range basis) := by
    change Submodule.span ℝ _ = _; congr 1; ext f
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc] at hij
      have hi0 := hij.1 0
      simp only [xR, yR, show (4 : ℝ) / 2 = ((2 : ℤ) : ℝ) by norm_num,
        show (-4 / 2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num] at hi0 hij
      have hi_mem : i 0 ∈ Finset.Icc (-2 : ℤ) 2 := Finset.mem_Icc.mpr
        ⟨by exact_mod_cast hi0.1, by exact_mod_cast hi0.2⟩
      have hj_mem : j ∈ Finset.Icc (-2 : ℤ) 2 := Finset.mem_Icc.mpr
        ⟨by exact_mod_cast hij.2.1, by exact_mod_cast hij.2.2⟩
      exact ⟨⟨(i 0, j), Finset.mem_product.mpr ⟨hi_mem, hj_mem⟩⟩, rfl⟩
    · rintro ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
      refine ⟨fun _ ↦ a, b, ?_, rfl⟩
      rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc]
      have ha1 : (-2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab.1.1
      have ha2 : (a : ℝ) ≤ 2 := by exact_mod_cast hab.1.2
      have hb1 : (-2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.2.1
      have hb2 : (b : ℝ) ≤ 2 := by exact_mod_cast hab.2.2
      exact ⟨fun _ ↦ ⟨by dsimp [xR]; linarith, by dsimp [xR]; linarith⟩,
        ⟨by dsimp [yR]; linarith, by dsimp [yR]; linarith⟩⟩
  have hbasis_indep : LinearIndependent ℝ basis := by
    rw [Fintype.linearIndependent_iff]; intro c hc s₀
    have hev := congrFun hc (castR (fun _ ↦ s₀.1.1, s₀.1.2))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ by
      have hne : ((fun _ : Fin 1 ↦ s₀.1.1, s₀.1.2) : (Fin 1 → ℤ) × ℤ) ≠
          (fun _ ↦ s.1.1, s.1.2) := fun h ↦ hs (Subtype.ext (Prod.ext
        (congrFun (congrArg Prod.fst h) 0).symm (congrArg Prod.snd h).symm))
      dsimp [basis]; rw [hAtom, hφ_supp _ ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans (castR_sep hne)),
        mul_zero, mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hev
    have hdiag : basis s₀ (castR (fun _ ↦ s₀.1.1, s₀.1.2)) = 3 / 2 := by
      dsimp [basis]; rw [hAtom, sub_self]; dsimp [phiR]
      rw [trap_zero le_rfl (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
    rw [hdiag] at hev; linarith
  have hfinrk : Module.finrank ℝ (finiteDimSubspace 1 K 2 2 (3 / 2) 4 xR yR) = 25 := by
    rw [hspan_eq, finrank_span_eq_card hbasis_indep, Fintype.card_coe, hS25_card]
  have h0c : castR 0 = 0 := Prod.ext (funext fun _ ↦ Int.cast_zero) Int.cast_zero
  have hφ_mem_rep : phiR ∈ reproducingSubspace 1 K 2 2 := by
    have hm := memMixedFun_of_continuous_compact hφ_cont (M := 1 / 4) (B := 6) (by norm_num)
      (by norm_num) (fun _ hz ↦ hφ_supp _ hz.le) hφ_bd' 2 2
    refine (mem_reproducingSubspace_iff ..).mpr ⟨hm, fun z ↦ ?_⟩
    rw [integralOp_def, show (fun w ↦ K z w * phiR w) = fun w ↦ phiR z * (phiR w) ^ 2 from
      funext fun w ↦ by
        by_cases hw : ‖w‖ < 1 / 4
        · have hw0 : roundR w = 0 := by
            by_contra hne; have := roundR_sep (Ne.symm hne); rw [h0c, sub_zero] at this; linarith
          rw [hK_sym z w, hK_eq w z, hw0, h0c, sub_zero, sub_zero]; ring
        · rw [hφ_supp _ (not_lt.mp hw)]; ring,
      integral_const_mul, hφ_sq, mul_one]
  have hφ_unit : phiR ∈ unitConcentratedSet 1 K 2 2 1 1 (1 / 2) := by
    have hn22 : mixedFunNorm 1 phiR 2 2 = 1 := by
      simpa only [h0c, sub_zero] using hφ_shift_norm 0
    have hc22 : mixedCubeNorm 1 1 1 phiR 2 2 = 1 := by
      have htsqi0 : Integrable (fun t ↦ trap 0 (1 / 4) t ^ 2) volume :=
        trap_sq_integrable (by norm_num)
      rw [show phiR = fun z ↦ (6 * trap 0 (1 / 4) (z.1 0)) * trap 0 (1 / 4) z.2 from rfl,
        prod1D_cubeNorm_two 1 1 ((trap_continuous 0 (1 / 4)).const_mul 6)
          (trap_continuous 0 (1 / 4))
          ((htsqi0.const_mul 36).congr (Eventually.of_forall fun _ ↦ by ring)) htsqi0,
        setIntegral_boxTime_eq_integral fun t ht ↦ by
          rw [show (6 * trap 0 (1 / 4) t) ^ 2 = 36 * trap 0 (1 / 4) t ^ 2 by ring,
            trap_eq_zero_of_le_abs (by norm_num) (by linarith), zero_pow (by norm_num), mul_zero],
        setIntegral_boxTime_eq_integral fun t ht ↦ by
          rw [trap_eq_zero_of_le_abs (by norm_num) (by linarith), zero_pow (by norm_num)],
        ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
        show (fun t ↦ (6 * trap 0 (1 / 4) t) ^ 2) = fun t ↦ 36 * trap 0 (1 / 4) t ^ 2 from
          funext fun _ ↦ by ring,
        integral_const_mul, trap_sq_integral le_rfl (by norm_num)]
      norm_num
    exact (mem_unitConcentratedSet_iff ..).mpr ⟨(mem_concentratedSet_iff ..).mpr
      ⟨hφ_mem_rep, by rw [hn22, hc22]; norm_num⟩, hn22⟩
  have hD_pos : 0 < sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) '' cube 1 1 1) /
      (1 - (1 / 2 : ℝ)) := by
    have hKz_eq : ∀ z, mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2) =
        |phiR (z - castR (roundR z))| := fun z ↦ by
      rw [conjExp_two_eq]
      have hz_fun : K z = phiR (z - castR (roundR z)) • fun w ↦ phiR (w - castR (roundR z)) :=
        funext fun w ↦ hK_eq z w
      rw [hz_fun, mixedFunNorm_smul_eq (g := fun w ↦ phiR (w - castR (roundR z))) _
        (hφ_cont.comp (continuous_id.sub continuous_const)) 2 2, hφ_shift_norm, mul_one]
    have h0_mem : (0 : (Fin 1 → ℝ) × ℝ) ∈ cube 1 1 1 := by
      rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc]
      exact ⟨fun _ ↦ by norm_num, by norm_num⟩
    have hbdd : BddAbove ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) '' cube 1 1 1) :=
      ⟨6, by rintro _ ⟨z, _, rfl⟩; dsimp only; rw [hKz_eq z]; exact hφ_bd' _⟩
    have hK0 : mixedFunNorm 1 (K 0) (conjExp 2) (conjExp 2) = 6 := by
      rw [hKz_eq 0, show roundR (0 : (Fin 1 → ℝ) × ℝ) = 0 from by ext <;> simp <;> norm_num,
        h0c, sub_zero]
      dsimp [phiR]; rw [trap_zero le_rfl (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
    have h6 : 6 ≤ sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) '' cube 1 1 1) :=
      hK0 ▸ le_csSup hbdd ⟨0, h0_mem, rfl⟩
    exact div_pos (by linarith) (by norm_num)
  refine ⟨K, xR, yR, c, 10, 10, 3 / 2, hK_cont, hK_sym,
    hdecK, hregK, hIdemK, hsepG, hgapG, by norm_num, by norm_num, hdens,
    ⟨by rw [hdens, hfinrk]; norm_num, hfinrk, by rw [hdens]; norm_num⟩,
    ⟨phiR, hφ_unit⟩, hD_pos, fun d_eps A hd hA ↦ ?_⟩
  have hlog_neg : Real.log (8 * (sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) ''
      cube 1 1 1) / (1 - (1 / 2 : ℝ))) /
      (16 * (sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 2) (conjExp 2)) '' cube 1 1 1) /
        (1 - (1 / 2 : ℝ))))) < 0 := by
    have hhalf : ∀ x : ℝ, 0 < x → 8 * x / (16 * x) = 1 / 2 := fun x hx ↦ by
      field_simp [hx.ne']; norm_num
    rw [hhalf _ hD_pos]
    exact Real.log_neg (by norm_num) (by norm_num)
  have hexp_lt : Real.exp (d_eps * Real.log _) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hd hlog_neg)
  have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt hA.card_pos
  exact hexp_lt.trans_le hA1

end Erratum7

end Papers.arxiv_2102_08632
