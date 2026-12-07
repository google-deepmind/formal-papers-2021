module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Sharp lower bounds for moments
   of $\zeta'(\rho)$", arXiv:2106.03057, https://arxiv.org/abs/2106.03057. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03057.Prop4NonPrincDecomp

import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2106_03057.Prop4LogSums

/-!
# Dyadic Vaughan Shell Sum Bound for Large Conductors (`vaughan_dyadic_shell_sum_le`)

This module establishes the dyadic shell large-sieve + Vaughan-identity estimate
`vaughan_dyadic_shell_sum_le` and boundedness helper `bddAbove_psiTwist_Icc` used to bound the
large-conductor range `(log T)^B < q ≤ N_len` in `Prop4NonPrinc.lean` for Peng Gao's paper
*Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`,
Subsection 3.7), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction DirichletCharacter

/-- Upper boundedness of `y ↦ ‖Chebyshev.psiTwist χ y‖` on `[2, x]`. -/
theorem bddAbove_psiTwist_Icc {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    BddAbove ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) := by
  refine ⟨∑ n ∈ Finset.Ioc 0 ⌊max x 2⌋₊, Λ n, ?_⟩
  rintro _ ⟨y, ⟨_, hyx⟩, rfl⟩
  dsimp only; rw [Chebyshev.psiTwist_def]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right
      (Nat.floor_mono (hyx.trans (le_max_left x 2)))) fun _ _ _ ↦
      ArithmeticFunction.vonMangoldt_nonneg))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

private noncomputable def vBlkSup (U N₀ d : ℕ) (χ : DirichletCharacter ℂ d)
    (i : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun y ↦
    ‖∑ m ∈ Finset.Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
      ∑ r ∈ (Finset.Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (ArithmeticFunction.vaughanWeightB (U : ℝ) m : ℂ) * (Λ r : ℂ) *
          χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)

private lemma bddAbove_vBlkSup {d : ℕ} (χ : DirichletCharacter ℂ d)
    (U M M' R_max : ℕ) (x : ℝ) :
    BddAbove ((fun y ↦
      ‖∑ m ∈ Finset.Ioc M M', ∑ r ∈ (Finset.Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (ArithmeticFunction.vaughanWeightB (U : ℝ) m : ℂ) * (Λ r : ℂ) *
          χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x) := by
  refine ⟨∑ m ∈ Finset.Ioc M M', ∑ r ∈ Finset.Ioc U R_max,
    |ArithmeticFunction.vaughanWeightB (U : ℝ) m| * Λ r, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity))).trans
    (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)

private lemma psiTwist_vaughan_split {d U N₀ : ℕ} (hU1 : 1 ≤ U)
    (χ : DirichletCharacter ℂ d) {y : ℝ} (hy : ⌊y⌋₊ ≤ N₀) :
    (∑ m ∈ Finset.Ioc U ⌊y⌋₊, ∑ r ∈ (Finset.Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        (ArithmeticFunction.vaughanWeightB (U : ℝ) m : ℂ) * (Λ r : ℂ) *
          χ ((m * r : ℕ) : ZMod d)) =
      ∑ i ∈ Finset.range (Nat.log 2 N₀ + 1),
        ∑ m ∈ Finset.Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
          ∑ r ∈ (Finset.Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
            (ArithmeticFunction.vaughanWeightB (U : ℝ) m : ℂ) * (Λ r : ℂ) *
              χ ((m * r : ℕ) : ZMod d) := by
  let g (m : ℕ) : ℂ := ∑ r ∈ (Finset.Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
    (ArithmeticFunction.vaughanWeightB (U : ℝ) m : ℂ) * (Λ r : ℂ) * χ ((m * r : ℕ) : ZMod d)
  have hg_eq : (∑ m ∈ Finset.Ioc U ⌊y⌋₊, g m) = ∑ m ∈ Finset.Ioc U (N₀ / U), g m := by
    have h1 : (∑ m ∈ Finset.Ioc U ⌊y⌋₊, g m) = ∑ m ∈ Finset.Ioc U N₀, g m :=
      Finset.sum_subset (Finset.Ioc_subset_Ioc_right hy) fun m hm hnot ↦
        Finset.sum_eq_zero fun r hr ↦ by
          have hr1 : 1 ≤ r := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
          have := (Nat.le_mul_of_pos_right m hr1).trans (Finset.mem_filter.mp hr).2
          rw [Finset.mem_Ioc] at hm hnot; omega
    rw [h1]; symm
    exact Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.div_le_self N₀ U)) fun m hm hnot ↦
      Finset.sum_eq_zero fun r hr ↦ by
        have hm_gt : N₀ / U < m := by rw [Finset.mem_Ioc] at hm hnot; omega
        have hbad : N₀ < m * U := by linarith [(Nat.div_lt_iff_lt_mul hU1).mp hm_gt]
        have hr_ge := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1.le
        exact absurd (hbad.trans_le (Nat.mul_le_mul_left m hr_ge))
          (not_lt.mpr ((Finset.mem_filter.mp hr).2.trans hy))
  rw [hg_eq]
  have hbi := LargeSieve.biUnion_Ioc_pow_two_mul U (Nat.log 2 N₀)
  have hdisj := LargeSieve.pairwiseDisjoint_Ioc_pow_two_mul U (Nat.log 2 N₀)
  have hpow_N : N₀ < 2 ^ (Nat.log 2 N₀ + 1) := Nat.lt_pow_succ_log_self one_lt_two N₀
  have hsub_u : Finset.Ioc U (N₀ / U) = (Finset.range (Nat.log 2 N₀ + 1)).biUnion
      (fun i ↦ Finset.Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U))) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hm1, hm2⟩
      have hm_in : m ∈ Finset.Ioc U (2 ^ (Nat.log 2 N₀ + 1) * U) := Finset.mem_Ioc.mpr ⟨hm1,
        hm2.trans ((Nat.div_le_self N₀ U).trans (hpow_N.le.trans (Nat.le_mul_of_pos_right _ hU1)))⟩
      rw [← hbi, Finset.mem_biUnion] at hm_in
      rcases hm_in with ⟨i, hi, hmi⟩
      exact ⟨i, Finset.mem_range.mp hi, (Finset.mem_Ioc.mp hmi).1,
        le_min (Finset.mem_Ioc.mp hmi).2 hm2⟩
    · rintro ⟨i, _, hm1, hm2⟩
      exact ⟨(Nat.le_mul_of_pos_left U (pow_pos Nat.two_pos i)).trans_lt hm1,
        hm2.trans (min_le_right _ _)⟩
  rw [hsub_u, Finset.sum_biUnion fun i₁ hi₁ i₂ hi₂ hne ↦ (hdisj hi₁ hi₂ hne).mono
    (Finset.Ioc_subset_Ioc_right (min_le_left _ _))
    (Finset.Ioc_subset_Ioc_right (min_le_left _ _))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := by
    have hlt := (Finset.mem_Ioc.mp hm).1
    have hpos := Nat.mul_pos (pow_pos Nat.two_pos i) hU1; omega
  refine Finset.sum_congr (by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨hr1, _⟩, hmr⟩ ↦ ⟨⟨hr1, (Nat.le_div_iff_mul_le (by positivity)).mpr
      ((mul_comm (2 ^ i * U) r ▸ Nat.mul_le_mul_right r (Finset.mem_Ioc.mp hm).1.le).trans
        (hmr.trans hy))⟩, hmr⟩,
      fun ⟨⟨hr1, _⟩, hmr⟩ ↦ ⟨⟨hr1, (Nat.le_mul_of_pos_left r hm1).trans hmr⟩, hmr⟩⟩) fun _ _ ↦ rfl

private lemma vaughan_shell_pt_le {T x : ℝ} {D₁ D₂ q : ℕ}
    (hT : Real.exp 100 ≤ T) (hD₁ : 1 ≤ D₁) (hD₂_T : (D₂ : ℝ) ≤ T ^ (1 / 16 : ℝ))
    (hx_lo : T ^ (7 / 16 : ℝ) ≤ x) (hx20 : Real.exp 20 ≤ x)
    (hq : q ∈ Finset.Ioc D₁ D₂) (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) ≤
      10 * ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log x) ^ 2 +
        ∑ i ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1), vBlkSup (D₁ ^ 2) ⌊x⌋₊ q χ i x := by
  have hT1 : 1 ≤ T := by linarith [Real.exp_pos 100, Real.add_one_le_exp (100 : ℝ)]
  have hx2 : 2 ≤ x :=
    (by linarith [Real.add_one_le_exp (20 : ℝ)] : (2 : ℝ) ≤ Real.exp 20).trans hx20
  have hU1 : 1 ≤ D₁ ^ 2 := Nat.one_le_pow 2 D₁ hD₁
  have hq_x : (q : ℝ) ≤ x :=
    ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hq).2).trans hD₂_T).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 16 : ℝ) ≤ 7 / 16)).trans hx_lo)
  refine csSup_le ((Set.nonempty_Icc.mpr hx2).image _) ?_
  rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
  dsimp only
  let S₂ : ℂ := ∑ m ∈ Finset.Ioc (D₁ ^ 2) ⌊y⌋₊,
    ∑ r ∈ (Finset.Ioc (D₁ ^ 2) ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
      (ArithmeticFunction.vaughanWeightB ((D₁ ^ 2 : ℕ) : ℝ) m : ℂ) * (Λ r : ℂ) *
        χ ((m * r : ℕ) : ZMod q)
  have h1 := Chebyshev.norm_psiTwist_sub_vaughanTypeII_le hq2 hχ hx20 hy2 hyx hq_x hU1
  have h1' : ‖Chebyshev.psiTwist χ y - S₂‖ ≤
      10 * ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log x) ^ 2 := h1
  have h2 : ‖Chebyshev.psiTwist χ y‖ ≤ ‖Chebyshev.psiTwist χ y - S₂‖ + ‖S₂‖ := by
    simpa [sub_add_cancel] using norm_add_le (Chebyshev.psiTwist χ y - S₂) S₂
  have hS₂ : S₂ = ∑ i ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
      ∑ m ∈ Finset.Ioc (2 ^ i * D₁ ^ 2) (min (2 ^ (i + 1) * D₁ ^ 2) (⌊x⌋₊ / D₁ ^ 2)),
        ∑ r ∈ (Finset.Ioc (D₁ ^ 2) (⌊x⌋₊ / (2 ^ i * D₁ ^ 2))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          (ArithmeticFunction.vaughanWeightB ((D₁ ^ 2 : ℕ) : ℝ) m : ℂ) * (Λ r : ℂ) *
            χ ((m * r : ℕ) : ZMod q) :=
    psiTwist_vaughan_split hU1 χ (Nat.floor_mono hyx)
  refine h2.trans (add_le_add h1' ?_)
  rw [hS₂]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact le_csSup (bddAbove_vBlkSup χ (D₁ ^ 2) (2 ^ i * D₁ ^ 2)
    (min (2 ^ (i + 1) * D₁ ^ 2) (⌊x⌋₊ / D₁ ^ 2)) (⌊x⌋₊ / (2 ^ i * D₁ ^ 2)) x)
    ⟨y, ⟨hy2, hyx⟩, rfl⟩

private lemma vaughan_shell_TI_le {T x : ℝ} {D₁ D₂ : ℕ}
    (hT : Real.exp 100 ≤ T) (hD₁ : 2 ≤ D₁) (hD_le : D₁ ≤ D₂) (hD_2 : D₂ ≤ 2 * D₁)
    (hD₂_T : (D₂ : ℝ) ≤ T ^ (1 / 16 : ℝ)) (hx_lo : T ^ (7 / 16 : ℝ) ≤ x) (hx20 : Real.exp 20 ≤ x) :
    (∑ q ∈ Finset.Ioc D₁ D₂, 10 * ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log x) ^ 2) ≤
      (Real.log x) ^ 5 * x / (D₁ : ℝ) := by
  have hT_pos : 0 < T := (Real.exp_pos 100).trans_le hT
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx20
  have hD1_pos : (0 : ℝ) < D₁ := by exact_mod_cast (by omega : 0 < D₁)
  have hD2_pos : (0 : ℝ) < D₂ := by exact_mod_cast (by omega : 0 < D₂)
  have hD_le_r : (D₁ : ℝ) ≤ D₂ := by exact_mod_cast hD_le
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
  have hcard : ((Finset.Ioc D₁ D₂).card : ℝ) ≤ D₁ := by
    rw [Nat.card_Ioc]; exact_mod_cast (by omega : D₂ - D₁ ≤ D₁)
  have h10_T : (10 : ℝ) ≤ T ^ (1 / 32 : ℝ) := by
    have h3 : (10 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith
    calc (10 : ℝ) ≤ Real.exp 3 := h3
      _ ≤ Real.exp (25 / 8 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 100) ^ (1 / 32 : ℝ) := by rw [← Real.exp_mul]; norm_num
      _ ≤ T ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 100).le hT (by norm_num)
  have hD6 : (D₁ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ) ≤ T ^ (13 / 32 : ℝ) := by
    have h1 : (D₁ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ) ≤ (D₂ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ) := by gcongr
    have h2 : (D₂ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ) = (D₂ : ℝ) ^ (13 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 6, ← Real.rpow_add hD2_pos]; norm_num
    calc (D₁ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ) ≤ (D₂ : ℝ) ^ (13 / 2 : ℝ) := h1.trans_eq h2
      _ ≤ (T ^ (1 / 16 : ℝ)) ^ (13 / 2 : ℝ) := Real.rpow_le_rpow hD2_pos.le hD₂_T (by norm_num)
      _ = T ^ (13 / 32 : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; norm_num
  have hmain_num : 10 * (D₁ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ) ≤ x := calc
    10 * (D₁ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ) = 10 * ((D₁ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ)) := by ring
    _ ≤ T ^ (1 / 32 : ℝ) * T ^ (13 / 32 : ℝ) := by gcongr
    _ = T ^ (7 / 16 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
    _ ≤ x := hx_lo
  have hlog25 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 5 := by
    have h2 : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ (Real.log x) ^ 3 := by nlinarith
    nlinarith [sq_nonneg (Real.log x)]
  have hU4 : ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 = (D₁ : ℝ) ^ 4 := by push_cast; ring
  have hterm : ∀ q ∈ Finset.Ioc D₁ D₂,
      10 * ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log x) ^ 2 ≤
        10 * (D₁ : ℝ) ^ 4 * Real.sqrt (D₂ : ℝ) * (Real.log x) ^ 2 := fun q hq ↦ by
    have hqD : (q : ℝ) ≤ D₂ := by exact_mod_cast (Finset.mem_Ioc.mp hq).2
    rw [hU4]; gcongr
  calc _ ≤ ∑ _q ∈ Finset.Ioc D₁ D₂, 10 * (D₁ : ℝ) ^ 4 * Real.sqrt (D₂ : ℝ) * (Real.log x) ^ 2 :=
        Finset.sum_le_sum hterm
    _ ≤ (D₁ : ℝ) * (10 * (D₁ : ℝ) ^ 4 * Real.sqrt (D₂ : ℝ) * (Real.log x) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = (10 * (D₁ : ℝ) ^ 6 * Real.sqrt (D₂ : ℝ)) * (Real.log x) ^ 2 / (D₁ : ℝ) := by
        field_simp [hD1_pos.ne']
    _ ≤ x * (Real.log x) ^ 2 / (D₁ : ℝ) := by gcongr
    _ ≤ (Real.log x) ^ 5 * x / (D₁ : ℝ) := by rw [mul_comm x _]; gcongr

private lemma vaughan_shell_blk_le {T x : ℝ} {D₁ D₂ : ℕ}
    (hT : Real.exp 100 ≤ T) (hD₁ : 2 ≤ D₁) (hD_le : D₁ ≤ D₂) (hD_2 : D₂ ≤ 2 * D₁)
    (hD₂_T : (D₂ : ℝ) ≤ T ^ (1 / 16 : ℝ)) (hx_lo : T ^ (7 / 16 : ℝ) ≤ x) (hx20 : Real.exp 20 ≤ x)
    (i : ℕ) :
    ∑ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive, vBlkSup (D₁ ^ 2) ⌊x⌋₊ q χ i x ≤
      416 * (Real.log x) ^ 4 * (8 * x / (D₁ : ℝ)) + 48 * (Real.log x) ^ 2 * x / (D₁ : ℝ) := by
  have hT_pos : 0 < T := (Real.exp_pos 100).trans_le hT
  have hT1 : 1 ≤ T := by linarith [Real.exp_pos 100, Real.add_one_le_exp (100 : ℝ)]
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx20
  have hx1 : 1 ≤ x := by linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ)]
  have hD1_pos : (0 : ℝ) < D₁ := by exact_mod_cast (by omega : 0 < D₁)
  have hD2_pos : (0 : ℝ) < D₂ := by exact_mod_cast (by omega : 0 < D₂)
  have hD_le_r : (D₁ : ℝ) ≤ D₂ := by exact_mod_cast hD_le
  let U : ℕ := D₁ ^ 2; let N₀ : ℕ := ⌊x⌋₊
  let M : ℕ := 2 ^ i * U; let M' : ℕ := min (2 ^ (i + 1) * U) (N₀ / U); let R_max : ℕ := N₀ / M
  have hU1 : 1 ≤ U := Nat.one_le_pow 2 D₁ (by omega)
  have hUM : U ≤ M := Nat.le_mul_of_pos_left U (pow_pos Nat.two_pos i)
  have hM' : M' ≤ 2 * M := (min_le_left _ _).trans_eq (by dsimp [M]; ring)
  have hM'_x : (M' : ℝ) ≤ x / (U : ℝ) := ((Nat.cast_le.mpr (min_le_right _ _)).trans
    Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (Nat.cast_nonneg U))
  have hMR : M * R_max ≤ N₀ := Nat.mul_div_le N₀ M
  have hR_x : (R_max : ℝ) ≤ x / (U : ℝ) := ((Nat.cast_le.mpr (Nat.div_le_div_left hUM hU1)).trans
    Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (Nat.cast_nonneg U))
  have hraw := Chebyshev.sum_dyadic_shell_vaughanTypeII_le hx20
    (by exact_mod_cast (by omega : 1 ≤ D₁)) (by omega) hD_le le_rfl hD_2 le_rfl hU1 hUM hM'
    hM'_x hMR hR_x
  have hD2_sq : (D₂ : ℝ) ^ 2 ≤ T ^ (1 / 8 : ℝ) :=
    (pow_le_pow_left₀ hD2_pos.le hD₂_T 2).trans_eq (by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; norm_num)
  have hD_sq : (D₁ : ℝ) * D₂ ≤ Real.sqrt x := by
    have h1 : (D₁ : ℝ) * D₂ ≤ (D₂ : ℝ) ^ 2 := by nlinarith [hD_le_r]
    have h3 : T ^ (1 / 8 : ℝ) ≤ T ^ (7 / 32 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have h4 : T ^ (7 / 32 : ℝ) ≤ Real.sqrt x :=
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num :
        T ^ (7 / 32 : ℝ) = Real.sqrt (T ^ (7 / 16 : ℝ))).trans_le (Real.sqrt_le_sqrt hx_lo)
    exact h1.trans (hD2_sq.trans (h3.trans h4))
  have h4D2 : 4 * (D₂ : ℝ) * Real.sqrt x ≤ 4 * x / (D₁ : ℝ) := by
    rw [le_div_iff₀ hD1_pos]
    calc 4 * (D₂ : ℝ) * Real.sqrt x * (D₁ : ℝ) = 4 * ((D₁ : ℝ) * D₂) * Real.sqrt x := by ring
      _ ≤ 4 * Real.sqrt x * Real.sqrt x := by gcongr
      _ = 4 * x := by rw [mul_assoc, Real.mul_self_sqrt hx_pos.le]
  have hsqrtU : Real.sqrt (U : ℝ) = (D₁ : ℝ) := by
    dsimp only [U]; push_cast; exact Real.sqrt_sq hD1_pos.le
  have herr_bd : ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) ≤
      48 * (Real.log x) ^ 2 * x / (D₁ : ℝ) := by
    have hsub_le : ((D₂ - D₁ : ℕ) : ℝ) * (D₁ : ℝ) ≤ x ^ 4 := by
      have h1 : ((D₂ - D₁ : ℕ) : ℝ) * (D₁ : ℝ) ≤ (D₂ : ℝ) ^ 2 := by
        have : ((D₂ - D₁ : ℕ) : ℝ) ≤ D₁ := by exact_mod_cast (by omega : D₂ - D₁ ≤ D₁)
        nlinarith [hD_le_r]
      have h2 : (D₂ : ℝ) ^ 2 ≤ x := hD2_sq.trans
        ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)).trans hx_lo)
      exact (h1.trans h2).trans (le_self_pow₀ hx1 (by decide))
    rw [le_div_iff₀ hD1_pos]
    calc ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) * (D₁ : ℝ)
        = (((D₂ - D₁ : ℕ) : ℝ) * (D₁ : ℝ)) * (48 * (Real.log x) ^ 2) / x ^ 3 := by ring
      _ ≤ x ^ 4 * (48 * (Real.log x) ^ 2) / x ^ 3 := by gcongr
      _ = 48 * (Real.log x) ^ 2 * x := by field_simp
  have hE_le : 4 * (D₂ : ℝ) * Real.sqrt x + 3 * x / Real.sqrt (U : ℝ) + x / (D₁ : ℝ) ≤
      8 * x / (D₁ : ℝ) := by
    rw [hsqrtU]
    have : 3 * x / (D₁ : ℝ) + x / (D₁ : ℝ) + 4 * x / (D₁ : ℝ) = 8 * x / (D₁ : ℝ) := by ring
    linarith
  dsimp only [vBlkSup, U, N₀, M, M', R_max] at hraw ⊢
  exact hraw.trans (add_le_add (mul_le_mul_of_nonneg_left hE_le (by positivity)) herr_bd)

/-- Dyadic shell large-sieve + Vaughan-identity bound for primitive character sums. -/
theorem vaughan_dyadic_shell_sum_le {T x : ℝ} {D₁ D₂ : ℕ}
    (hT : Real.exp 100 ≤ T) (hD₁ : 2 ≤ D₁) (hD_le : D₁ ≤ D₂) (hD_2 : D₂ ≤ 2 * D₁)
    (hD₂_T : (D₂ : ℝ) ≤ T ^ (1 / 16 : ℝ)) (hx_lo : T ^ (7 / 16 : ℝ) ≤ x) (hx20 : Real.exp 20 ≤ x) :
    ∑ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) ≤
      5000 * (Real.log x) ^ 5 * x / (D₁ : ℝ) := by
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx20
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
  let L_N : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  have hq_step : ∀ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) ≤
      10 * ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log x) ^ 2 +
        (q.totient : ℝ)⁻¹ * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ∑ i ∈ Finset.range L_N, vBlkSup (D₁ ^ 2) ⌊x⌋₊ q χ i x := by
    intro q hq
    have hq2 : 2 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have : NeZero q := ⟨by omega⟩
    have hs : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) ≤
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive,
            (10 * ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log x) ^ 2 +
              ∑ i ∈ Finset.range L_N, vBlkSup (D₁ ^ 2) ⌊x⌋₊ q χ i x) :=
      Finset.sum_le_sum fun χ hχ ↦ vaughan_shell_pt_le hT (by omega : 1 ≤ D₁) hD₂_T hx_lo hx20
        hq hq2 (Finset.mem_filter.mp hχ).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q.totient : ℝ)⁻¹)
    rw [mul_add, ← mul_assoc] at hm
    exact hm.trans (add_le_add ((mul_le_mul_of_nonneg_right
      (Chebyshev.inv_totient_mul_card_primitive_le_one (d := q) (by omega))
      (by positivity)).trans_eq (one_mul _)) le_rfl)
  have hsum_split : (∑ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x)) ≤
      (∑ q ∈ Finset.Ioc D₁ D₂, 10 * ((D₁ ^ 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log x) ^ 2) +
      ∑ i ∈ Finset.range L_N, ∑ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive, vBlkSup (D₁ ^ 2) ⌊x⌋₊ q χ i x := by
    refine (Finset.sum_le_sum hq_step).trans ?_
    rw [Finset.sum_add_distrib]; refine add_le_add le_rfl ?_
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ _)).filter _),
      Finset.mul_sum]; exact Finset.sum_comm.le
  have hTI_bd := vaughan_shell_TI_le hT hD₁ hD_le hD_2 hD₂_T hx_lo hx20
  have hL_N_le : (L_N : ℝ) ≤ (3 / 2 : ℝ) * Real.log x := by
    have hx2 : 2 ≤ x :=
      (by linarith [Real.add_one_le_exp (20 : ℝ)] : (2 : ℝ) ≤ Real.exp 20).trans hx20
    have hpow : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne' :
        ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx_pos.le)
    push_cast at hpow
    have hlp := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlp
    have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp only [L_N]; push_cast; nlinarith
  have hT2_sum : (∑ i ∈ Finset.range L_N, ∑ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive, vBlkSup (D₁ ^ 2) ⌊x⌋₊ q χ i x) ≤
      4993 * (Real.log x) ^ 5 * x / (D₁ : ℝ) := by
    have h1 : (∑ i ∈ Finset.range L_N, ∑ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive, vBlkSup (D₁ ^ 2) ⌊x⌋₊ q χ i x) ≤
        (L_N : ℝ) * (416 * (Real.log x) ^ 4 * (8 * x / (D₁ : ℝ)) +
          48 * (Real.log x) ^ 2 * x / (D₁ : ℝ)) :=
      (Finset.sum_le_sum fun i _ ↦
        vaughan_shell_blk_le hT hD₁ hD_le hD_2 hD₂_T hx_lo hx20 i).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hlog35 : 72 * (Real.log x) ^ 3 ≤ (Real.log x) ^ 5 := by
      have h2 : (400 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith [hlogx_ge20]
      nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log x) 3]
    calc _ ≤ ((3 / 2 : ℝ) * Real.log x) *
          (416 * (Real.log x) ^ 4 * (8 * x / (D₁ : ℝ)) + 48 * (Real.log x) ^ 2 * x / (D₁ : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_right hL_N_le (by positivity))
      _ = 4992 * (Real.log x) ^ 5 * x / (D₁ : ℝ) + (72 * (Real.log x) ^ 3) * x / (D₁ : ℝ) := by
          ring
      _ ≤ 4992 * (Real.log x) ^ 5 * x / (D₁ : ℝ) + (Real.log x) ^ 5 * x / (D₁ : ℝ) := by gcongr
      _ = 4993 * (Real.log x) ^ 5 * x / (D₁ : ℝ) := by ring
  calc _ ≤ (Real.log x) ^ 5 * x / (D₁ : ℝ) + 4993 * (Real.log x) ^ 5 * x / (D₁ : ℝ) :=
        hsum_split.trans (add_le_add hTI_bd hT2_sum)
    _ = 4994 * ((Real.log x) ^ 5 * x / (D₁ : ℝ)) := by ring
    _ ≤ 5000 * ((Real.log x) ^ 5 * x / (D₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 5000 * (Real.log x) ^ 5 * x / (D₁ : ℝ) := by ring

/-! ## Large-Conductor Sum Bound (`(log T)^B < q ≤ N_len`) -/

/-- Large-conductor inner sum over `(log T)^B < q ∣ L / gcd b L`. -/
noncomputable def largeQInner (B L N₀ b : ℕ) (T : ℝ) : ℝ :=
  Real.log (b : ℝ) *
    ∑ q ∈ ((L / Nat.gcd b L).divisors.filter (fun q ↦ 2 ≤ q ∧ ⌊(Real.log T) ^ B⌋₊ < q)),
      (Real.sqrt (q : ℝ) / (((L / Nat.gcd b L).totient : ℝ))) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖Chebyshev.psiTwist χ (XRatio L N₀ T / (b : ℝ)) -
            Chebyshev.psiTwist χ (⌊Real.sqrt (XRatio L N₀ T)⌋₊ : ℝ)‖

/-- Definitional unfolding of `largeQInner`. -/
theorem largeQInner_def (B L N₀ b : ℕ) (T : ℝ) :
    largeQInner B L N₀ b T =
      Real.log (b : ℝ) *
        ∑ q ∈ ((L / Nat.gcd b L).divisors.filter (fun q ↦ 2 ≤ q ∧ ⌊(Real.log T) ^ B⌋₊ < q)),
          (Real.sqrt (q : ℝ) / (((L / Nat.gcd b L).totient : ℝ))) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                DirichletCharacter.IsPrimitive,
              ‖Chebyshev.psiTwist χ (XRatio L N₀ T / (b : ℝ)) -
                Chebyshev.psiTwist χ (⌊Real.sqrt (XRatio L N₀ T)⌋₊ : ℝ)‖ := by rfl

private lemma sum_Icc_two_pow_neg_quarter_le (j₀ J : ℕ) :
    ∑ j ∈ Finset.Icc j₀ J, ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      10 * ((2 ^ j₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
  by_cases hle : j₀ ≤ J
  · let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
    have hr_lt : r < 9 / 10 := by
      refine (pow_lt_pow_iff_left₀ hr_pos.le (by norm_num) (by decide : 4 ≠ 0)).mp ?_
      have hr4 : r ^ 4 = 1 / 2 := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num [Real.rpow_neg_one]
      rw [hr4]; norm_num
    have hbij : ∑ j ∈ Finset.Icc j₀ J, ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) =
        ((2 ^ j₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * ∑ t ∈ Finset.range (J + 1 - j₀), r ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - j₀) (fun j hj ↦ Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ h₁ j₂ h₂ heq ↦ by
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
        (fun t ht ↦ ⟨j₀ + t, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
        (fun j hj ↦ ?_)
      have hj0 : j₀ ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow_eq : ((2 ^ j : ℕ) : ℝ) = ((2 ^ j₀ : ℕ) : ℝ) * (2 : ℝ) ^ (j - j₀) := by
        push_cast; rw [← pow_add, Nat.add_sub_of_le hj0]
      rw [hpow_eq, Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul zero_le_two, mul_comm ((j - j₀ : ℕ) : ℝ), Real.rpow_mul zero_le_two,
        Real.rpow_natCast]
    have hgeom : ∑ t ∈ Finset.range (J + 1 - j₀), r ^ t ≤ 10 := by
      have h1 : ∑ t ∈ Finset.range (J + 1 - j₀), r ^ t ≤
          ∑ t ∈ Finset.range (J + 1 - j₀), (9 / 10 : ℝ) ^ t :=
        Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ hr_pos.le hr_lt.le t
      refine h1.trans ?_
      rw [geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (9 / 10 : ℝ) ^ (J + 1 - j₀) := pow_nonneg (by norm_num) _
      have h10 : ((9 / 10 : ℝ) ^ (J + 1 - j₀) - 1) / ((9 / 10 : ℝ) - 1) =
          (1 - (9 / 10 : ℝ) ^ (J + 1 - j₀)) * 10 := by ring
      rw [h10]; linarith
    rw [hbij, mul_comm (10 : ℝ)]
    exact mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma largeQ_single_term_le {k T : ℝ} {N_len N₀ L b q j : ℕ}
    (hT : Real.exp 100 ≤ T) (hN_rpow : (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ))
    (hN0_1 : 1 ≤ N₀) (hN0_N : N₀ ≤ N_len) (hL2 : 2 ≤ L) (hLN : L ≤ N_len)
    (hb : b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊)
    (hq_dvd : q ∣ L / Nat.gcd b L) (hq2 : 2 ≤ q)
    (hq_q0 : |freeCoeff (k - 1) q| ≤ (q : ℝ) ^ (1 / 4 : ℝ))
    (hj_eq : j = Nat.log 2 (q - 1)) :
    (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| * Real.log (b : ℝ) *
        (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖Chebyshev.psiTwist χ (XRatio L N₀ T / (b : ℝ)) -
            Chebyshev.psiTwist χ (⌊Real.sqrt (XRatio L N₀ T)⌋₊ : ℝ)‖ ≤
      2 * Real.log T * (|freeCoeff (k - 1) (Nat.gcd b L)| / ((Nat.gcd b L : ℕ) : ℝ)) *
        ((2 : ℝ) ^ ((L / Nat.gcd b L) / q).primeFactors.card *
          |freeCoeff (k - 1) ((L / Nat.gcd b L) / q)| /
          (((L / Nat.gcd b L) / q : ℕ) : ℝ) ^ 2) *
        |freeCoeff k N₀| * ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((q.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) ''
              Set.Icc 2 (((min (2 ^ (j + 1)) N_len * ((L / Nat.gcd b L) / q) : ℕ) : ℝ) * T /
                (2 * Real.pi * (N₀ : ℝ) * ((b / Nat.gcd b L : ℕ) : ℝ))))) := by
  have hT_20 : Real.exp 20 ≤ T := (Real.exp_le_exp.mpr (by norm_num)).trans hT
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT_20
  obtain ⟨hb1, hbS⟩ := Finset.mem_Icc.mp hb
  set g := Nat.gcd b L; set L' := L / g; set b' := b / g; set m := L' / q
  set D₁ := 2 ^ j; set D₂ := min (2 ^ (j + 1)) N_len
  set X := XRatio L N₀ T
  set x : ℝ := ((D₂ * m : ℕ) : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ))
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left L hb1
  have hL'1 : 1 ≤ L' := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < L) (Nat.gcd_dvd_right b L)) hg1
  have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b L)) hg1
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hL'1 hq_dvd) (by omega : 0 < q)
  have hL'_eq : L' = q * m := (Nat.mul_div_cancel' hq_dvd).symm
  have hL_eq : L = g * (q * m) := by
    calc L = g * L' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b L)).symm
      _ = g * (q * m) := by rw [hL'_eq]
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b L)).symm
  have hD1_le_q : D₁ < q := by
    have h := Nat.pow_log_le_self 2 (by omega : q - 1 ≠ 0)
    dsimp only [D₁]; rw [hj_eq]; omega
  have hq_le_D2 : q ≤ D₂ := by
    have h1 : q ≤ 2 ^ (j + 1) := by
      have := Nat.lt_pow_succ_log_self one_lt_two (q - 1)
      rw [← hj_eq] at this; omega
    have h2 : q ≤ N_len := (Nat.le_of_dvd hL'1 hq_dvd).trans ((Nat.div_le_self L g).trans hLN)
    exact le_min h1 h2
  obtain ⟨hX4, _, _, hX2, _, _⟩ := X_bounds hT_20 hN_rpow hL2 hLN hN0_1 hN0_N
  have hS2 : 2 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num; linarith))
  have hXb_eq : X / (b : ℝ) = ((q * m : ℕ) : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)) := by
    dsimp only [X]; rw [XRatio_def]
    have hLc : (L : ℝ) = (g : ℝ) * ((q * m : ℕ) : ℝ) := by exact_mod_cast hL_eq
    have hbc : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq
    have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hLc, hbc]; field_simp [hg0]
  have hS_le_Xb : (⌊Real.sqrt X⌋₊ : ℝ) ≤ X / (b : ℝ) := by
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have h1 : (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
    have hb_sq : (b : ℝ) ≤ Real.sqrt X := (Nat.cast_le.mpr hbS).trans h1
    exact h1.trans ((le_div_iff₀ hb_pos).mpr
      (by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ X)]))
  have hXb_le_x : X / (b : ℝ) ≤ x := by
    rw [hXb_eq]; dsimp only [x]; gcongr
  have hchi_le :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive,
        ‖Chebyshev.psiTwist χ (X / (b : ℝ)) - Chebyshev.psiTwist χ (⌊Real.sqrt X⌋₊ : ℝ)‖ ≤
      2 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun χ _ ↦ ?_
    have h1 : (X / (b : ℝ)) ∈ Set.Icc 2 x :=
      ⟨(by exact_mod_cast hS2 : (2 : ℝ) ≤ ⌊Real.sqrt X⌋₊).trans hS_le_Xb, hXb_le_x⟩
    have h2 : (⌊Real.sqrt X⌋₊ : ℝ) ∈ Set.Icc 2 x :=
      ⟨by exact_mod_cast hS2, hS_le_Xb.trans hXb_le_x⟩
    have hb1' := le_csSup (bddAbove_psiTwist_Icc χ x) ⟨_, h1, rfl⟩
    have hb2' := le_csSup (bddAbove_psiTwist_Icc χ x) ⟨_, h2, rfl⟩
    exact (norm_sub_le _ _).trans (by linarith)
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log T := by
    have hb_le_T : (b : ℝ) ≤ T :=
      ((Nat.cast_le.mpr hbS).trans (Nat.floor_le (Real.sqrt_nonneg X))).trans
        ((Real.sqrt_le_sqrt hX2).trans_eq (Real.sqrt_sq hT_pos.le))
    exact Real.log_le_log (Nat.cast_pos.mpr hb1) hb_le_T
  have hfc_L : |freeCoeff (k - 1) L| ≤
      |freeCoeff (k - 1) g| * (|freeCoeff (k - 1) q| * |freeCoeff (k - 1) m|) := by
    have hg0 : g ≠ 0 := by omega
    have hq0 : q ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    nth_rw 1 [hL_eq]
    exact (abs_freeCoeff_mul_le (k - 1) hg0 (mul_ne_zero hq0 hm0)).trans
      (mul_le_mul_of_nonneg_left (abs_freeCoeff_mul_le (k - 1) hq0 hm0) (abs_nonneg _))
  have htot_L' : (L'.totient : ℝ)⁻¹ ≤
      (q.totient : ℝ)⁻¹ * ((2 : ℝ) ^ m.primeFactors.card / (m : ℝ)) := by
    have hq_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hm_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm1)
    have h1 : (L'.totient : ℝ)⁻¹ ≤ (q.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
      rw [← mul_inv, inv_le_inv₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hL'1))
        (mul_pos hq_pos hm_pos)]
      exact_mod_cast hL'_eq ▸ totient_mul_ge_mul_totient q m
    have h2 : (m.totient : ℝ)⁻¹ ≤ (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) := by
      have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      rw [inv_eq_one_div, div_le_div_iff₀ hm_pos hm_pos', one_mul]
      exact (div_le_iff₀ hm_pos).mp (nat_div_totient_le_two_pow_omega hm1)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hq_wt : |freeCoeff (k - 1) q| * Real.sqrt (q : ℝ) / (q : ℝ) ≤
      (D₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hD1_pos : (0 : ℝ) < D₁ := Nat.cast_pos.mpr (by positivity)
    have hrp : (q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (q : ℝ) / (q : ℝ) =
        (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]
      nth_rw 2 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_sub hq_pos]
      norm_num
    calc |freeCoeff (k - 1) q| * Real.sqrt (q : ℝ) / (q : ℝ)
        ≤ (q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (q : ℝ) / (q : ℝ) := by gcongr
      _ = (q : ℝ) ^ (-(1 / 4 : ℝ)) := hrp
      _ ≤ (D₁ : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hD1_pos (Nat.cast_le.mpr hD1_le_q.le) (by norm_num)
  have hpre : (|freeCoeff (k - 1) L| / (L : ℝ)) * (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) ≤
      (|freeCoeff (k - 1) g| / (g : ℝ)) *
        ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ) ^ 2) *
        (D₁ : ℝ) ^ (-(1 / 4 : ℝ)) * (q.totient : ℝ)⁻¹ := by
    have hLc : (L : ℝ) = (g : ℝ) * (q : ℝ) * (m : ℝ) := by push_cast [hL_eq]; ring
    have h1 : (|freeCoeff (k - 1) L| / (L : ℝ)) * (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) ≤
        (|freeCoeff (k - 1) g| * (|freeCoeff (k - 1) q| * |freeCoeff (k - 1) m|) /
            ((g : ℝ) * (q : ℝ) * (m : ℝ))) *
          (Real.sqrt (q : ℝ) *
            ((q.totient : ℝ)⁻¹ * ((2 : ℝ) ^ m.primeFactors.card / (m : ℝ)))) := by
      rw [hLc]
      refine mul_le_mul (div_le_div_of_nonneg_right hfc_L (by positivity))
        (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left htot_L' (Real.sqrt_nonneg _))
        (by positivity) (by positivity)
    refine h1.trans ?_
    have heq : (|freeCoeff (k - 1) g| * (|freeCoeff (k - 1) q| * |freeCoeff (k - 1) m|) /
          ((g : ℝ) * (q : ℝ) * (m : ℝ))) *
          (Real.sqrt (q : ℝ) *
            ((q.totient : ℝ)⁻¹ * ((2 : ℝ) ^ m.primeFactors.card / (m : ℝ)))) =
        (|freeCoeff (k - 1) g| / (g : ℝ)) *
          ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ) ^ 2) *
          (|freeCoeff (k - 1) q| * Real.sqrt (q : ℝ) / (q : ℝ)) * (q.totient : ℝ)⁻¹ := by
      ring
    rw [heq]; gcongr
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg b
  have hre : (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| * Real.log (b : ℝ) *
        (Real.sqrt (q : ℝ) / (L'.totient : ℝ)) =
      ((|freeCoeff (k - 1) L| / (L : ℝ)) * (Real.sqrt (q : ℝ) / (L'.totient : ℝ))) *
        |freeCoeff k N₀| * Real.log (b : ℝ) := by ring
  rw [hre]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hpre (abs_nonneg _)) hlogb_le
    hlogb_nn (by positivity)) hchi_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
      (Real.log_nonneg (by
        linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ), hT_20])))).trans_eq ?_
  dsimp only [D₁, D₂, g, L', b', m, x]; ring

private noncomputable def largeQS (N_len N₀ Q_cut : ℕ) (T : ℝ) :
    Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  ((Finset.Icc 2 N_len).filter (fun L ↦ Nat.Coprime L N₀)).sigma fun L ↦
    (Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊).sigma fun b ↦
      (L / Nat.gcd b L).divisors.filter (fun q ↦ 2 ≤ q ∧ Q_cut < q)

private noncomputable def largeQTerm (k T : ℝ) (N₀ L b q : ℕ) : ℝ :=
  (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| * Real.log (b : ℝ) *
    (Real.sqrt (q : ℝ) / ((L / Nat.gcd b L).totient : ℝ)) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        DirichletCharacter.IsPrimitive,
      ‖Chebyshev.psiTwist χ (XRatio L N₀ T / (b : ℝ)) -
        Chebyshev.psiTwist χ (⌊Real.sqrt (XRatio L N₀ T)⌋₊ : ℝ)‖

private noncomputable def largeQBoxFn (k T : ℝ) (N₀ D₁ D₂ g m b' q : ℕ) : ℝ :=
  2 * Real.log T * (|freeCoeff (k - 1) g| / (g : ℝ)) *
    ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ) ^ 2) *
    |freeCoeff k N₀| * (D₁ : ℝ) ^ (-(1 / 4 : ℝ)) *
    ((q.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) ''
          Set.Icc 2 (((D₂ * m : ℕ) : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)))))

private lemma largeQ_inner_q_sum_le {k T : ℝ} {N_len N₀ D₁ D₂ g m b' : ℕ}
    (hT100 : Real.exp 100 ≤ T) (hN_rpow : (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ))
    (hN0_1 : 1 ≤ N₀) (hD₁ : 2 ≤ D₁) (hD_le : D₁ ≤ D₂) (hD_2 : D₂ ≤ 2 * D₁)
    (hD₂_T : (D₂ : ℝ) ≤ T ^ (1 / 16 : ℝ))
    (hm : m ∈ Finset.Icc 1 N_len)
    (hb' : b' ∈ (Finset.Icc (1 : ℕ) ⌊T⌋₊).filter (fun b' : ℕ ↦
      T ^ (7 / 16 : ℝ) ≤ ((D₂ * m : ℕ) : ℝ) * T /
        (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)))) :
    ∑ q ∈ Finset.Ioc D₁ D₂, largeQBoxFn k T N₀ D₁ D₂ g m b' q ≤
      (D₁ : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
        (|freeCoeff (k - 1) g| / (g : ℝ)) *
        ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
        (|freeCoeff k N₀| / (N₀ : ℝ)) * (b' : ℝ)⁻¹ := by
  classical
  have hT_20 : Real.exp 20 ≤ T := (Real.exp_le_exp.mpr (by norm_num)).trans hT100
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT_20
  have hT1 : 1 ≤ T := by
    have h1 := Real.add_one_le_exp (20 : ℝ)
    linarith only [h1, hT_20]
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hb'1 : 1 ≤ b' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
  have hx_lo : T ^ (7 / 16 : ℝ) ≤ ((D₂ * m : ℕ) : ℝ) * T /
      (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)) := (Finset.mem_filter.mp hb').2
  set x : ℝ := ((D₂ * m : ℕ) : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ))
  have hx20 : Real.exp 20 ≤ x := by
    have h20 : Real.exp 20 ≤ (Real.exp 100) ^ (7 / 16 : ℝ) := by
      rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by norm_num)
    exact (h20.trans (Real.rpow_le_rpow (Real.exp_pos 100).le hT100 (by norm_num))).trans hx_lo
  have hx_T2 : x ≤ T ^ 2 := by
    have hm_le : (m : ℝ) ≤ T ^ (1 / 16 : ℝ) := (Nat.cast_le.mpr hmN).trans hN_rpow
    have hden : (1 : ℝ) ≤ 2 * Real.pi * (N₀ : ℝ) * (b' : ℝ) := by
      have hN0_r : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN0_1
      have hb'_r : (1 : ℝ) ≤ b' := by exact_mod_cast hb'1
      have hNb : (1 : ℝ) ≤ (N₀ : ℝ) * (b' : ℝ) := one_le_mul_of_one_le_of_one_le hN0_r hb'_r
      nlinarith [Real.pi_gt_three, hNb]
    have h98 : T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ) * T = T ^ (9 / 8 : ℝ) := by
      nth_rw 3 [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; norm_num
    calc x ≤ ((D₂ * m : ℕ) : ℝ) * T := div_le_self (by positivity) hden
      _ ≤ T ^ (1 / 16 : ℝ) * T ^ (1 / 16 : ℝ) * T := by push_cast; gcongr
      _ = T ^ (9 / 8 : ℝ) := h98
      _ ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T ^ 2 := Real.rpow_natCast T 2
  have hlogx : Real.log x ≤ 2 * Real.log T := by
    have h1 := Real.log_le_log ((Real.exp_pos 20).trans_le hx20) hx_T2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hshell := vaughan_dyadic_shell_sum_le hT100 hD₁ hD_le hD_2 hD₂_T hx_lo hx20
  have hlogx_nn : 0 ≤ Real.log x := by
    have h1 := Real.add_one_le_exp (20 : ℝ)
    exact Real.log_nonneg (by linarith only [h1, hx20])
  have hxD1 : x / (D₁ : ℝ) ≤ (m : ℝ) * T / ((N₀ : ℝ) * (b' : ℝ)) := by
    have hD1_pos : (0 : ℝ) < D₁ := Nat.cast_pos.mpr (by positivity)
    have hD2_r : (D₂ : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hD_2
    have hpi2 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    calc x / (D₁ : ℝ) = ((D₂ : ℝ) / (D₁ : ℝ)) *
          ((m : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ))) := by
          dsimp only [x]; push_cast; ring
      _ ≤ 2 * ((m : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ))) := by
          gcongr; exact (div_le_iff₀ hD1_pos).mpr hD2_r
      _ = ((m : ℝ) * T / ((N₀ : ℝ) * (b' : ℝ))) / Real.pi := by ring
      _ ≤ (m : ℝ) * T / ((N₀ : ℝ) * (b' : ℝ)) := div_le_self (by positivity) hpi2
  have hlogT_nn : 0 ≤ Real.log T := by
    have h1 := Real.add_one_le_exp (20 : ℝ)
    exact Real.log_nonneg (by linarith only [h1, hT_20])
  have hshell' : 5000 * (Real.log x) ^ 5 * x / (D₁ : ℝ) ≤
      160000 * (Real.log T) ^ 5 * ((m : ℝ) * T / ((N₀ : ℝ) * (b' : ℝ))) := by
    have hlog5 : (Real.log x) ^ 5 ≤ 32 * (Real.log T) ^ 5 := by
      calc (Real.log x) ^ 5 ≤ (2 * Real.log T) ^ 5 := pow_le_pow_left₀ hlogx_nn hlogx 5
        _ = 32 * (Real.log T) ^ 5 := by ring
    calc 5000 * (Real.log x) ^ 5 * x / (D₁ : ℝ)
        = 5000 * (Real.log x) ^ 5 * (x / (D₁ : ℝ)) := by ring
      _ ≤ 5000 * (32 * (Real.log T) ^ 5) * ((m : ℝ) * T / ((N₀ : ℝ) * (b' : ℝ))) := by gcongr
      _ = 160000 * (Real.log T) ^ 5 * ((m : ℝ) * T / ((N₀ : ℝ) * (b' : ℝ))) := by ring
  have hpull : ∑ q ∈ Finset.Ioc D₁ D₂, largeQBoxFn k T N₀ D₁ D₂ g m b' q =
      (2 * Real.log T * (|freeCoeff (k - 1) g| / (g : ℝ)) *
        ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ) ^ 2) *
        |freeCoeff k N₀| * (D₁ : ℝ) ^ (-(1 / 4 : ℝ))) *
      ∑ q ∈ Finset.Ioc D₁ D₂, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Chebyshev.psiTwist χ y‖) '' Set.Icc 2 x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [largeQBoxFn, x]
  rw [hpull]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'_ne : (b' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpre_nn : 0 ≤ 2 * Real.log T * (|freeCoeff (k - 1) g| / (g : ℝ)) *
      ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ) ^ 2) *
      |freeCoeff k N₀| * (D₁ : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  refine (mul_le_mul_of_nonneg_left (hshell.trans hshell') hpre_nn).trans ?_
  have heq : (2 * Real.log T * (|freeCoeff (k - 1) g| / (g : ℝ)) *
        ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ) ^ 2) *
        |freeCoeff k N₀| * (D₁ : ℝ) ^ (-(1 / 4 : ℝ))) *
        (160000 * (Real.log T) ^ 5 * ((m : ℝ) * T / ((N₀ : ℝ) * (b' : ℝ)))) =
      (D₁ : ℝ) ^ (-(1 / 4 : ℝ)) * (320000 * T * (Real.log T) ^ 6) *
        (|freeCoeff (k - 1) g| / (g : ℝ)) *
        ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
        (|freeCoeff k N₀| / (N₀ : ℝ)) * (b' : ℝ)⁻¹ := by
    field_simp [hm_ne, hN0_ne, hb'_ne]; ring
  rw [heq]; gcongr; norm_num

private lemma largeQ_dyadic_block_le {k T : ℝ} {N_len N₀ Q_cut j : ℕ}
    (hT100 : Real.exp 100 ≤ T) (hN_rpow : (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ))
    (hN0_1 : 1 ≤ N₀) (hN0_N : N₀ ≤ N_len) (hN_ne : N_len ≠ 0)
    (hQ₀ : ∀ q : ℕ, Q_cut ≤ q → |freeCoeff (k - 1) q| ≤ (q : ℝ) ^ (1 / 4 : ℝ))
    (hj1 : 1 ≤ j) (hj_hi : j ≤ Nat.log 2 N_len) :
    ∑ p ∈ (largeQS N_len N₀ Q_cut T).filter (fun p ↦ Nat.log 2 (p.2.2 - 1) = j),
        largeQTerm k T N₀ p.1 p.2.1 p.2.2 ≤
      ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
        (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
        (∑ m ∈ Finset.Icc 1 N_len,
          (2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
        (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) := by
  classical
  have hT_20 : Real.exp 20 ≤ T := (Real.exp_le_exp.mpr (by norm_num)).trans hT100
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT_20
  let D₁ : ℕ := 2 ^ j; let D₂ : ℕ := min (2 ^ (j + 1)) N_len
  have hD₁ : 2 ≤ D₁ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj1
  have hD_le : D₁ ≤ D₂ :=
    le_min (Nat.pow_le_pow_right two_pos (by omega))
      ((Nat.pow_le_pow_right two_pos hj_hi).trans (Nat.pow_log_le_self 2 hN_ne))
  have hD_2 : D₂ ≤ 2 * D₁ := (min_le_left _ _).trans_eq (by dsimp [D₁]; ring)
  have hD₂_T : (D₂ : ℝ) ≤ T ^ (1 / 16 : ℝ) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans hN_rpow
  let S_j := (largeQS N_len N₀ Q_cut T).filter (fun p ↦ Nat.log 2 (p.2.2 - 1) = j)
  let TBox : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 N_len ×ˢ Finset.Icc 1 N_len).sigma fun gm ↦
      ((Finset.Icc (1 : ℕ) ⌊T⌋₊).filter (fun b' : ℕ ↦
        T ^ (7 / 16 : ℝ) ≤ ((D₂ * gm.2 : ℕ) : ℝ) * T /
          (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)))) ×ˢ Finset.Ioc D₁ D₂
  let φ : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ × ℕ, ℕ × ℕ) := fun ⟨L, b, q⟩ ↦
    ⟨(Nat.gcd b L, (L / Nat.gcd b L) / q), (b / Nat.gcd b L, q)⟩
  have hinj : Set.InjOn φ (S_j : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
    rintro ⟨L₁, b₁, q₁⟩ h1 ⟨L₂, b₂, q₂⟩ h2 heq
    have hg1 : Nat.gcd b₁ L₁ ∣ L₁ := Nat.gcd_dvd_right b₁ L₁
    have hg2 : Nat.gcd b₂ L₂ ∣ L₂ := Nat.gcd_dvd_right b₂ L₂
    have hb1' : Nat.gcd b₁ L₁ ∣ b₁ := Nat.gcd_dvd_left b₁ L₁
    have hb2' : Nat.gcd b₂ L₂ ∣ b₂ := Nat.gcd_dvd_left b₂ L₂
    have hq1_dvd : q₁ ∣ L₁ / Nat.gcd b₁ L₁ := by
      have h1' := (Finset.mem_filter.mp h1).1
      dsimp only [largeQS] at h1'
      have := (Finset.mem_sigma.mp (Finset.mem_sigma.mp h1').2).2
      exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp this).1
    have hq2_dvd : q₂ ∣ L₂ / Nat.gcd b₂ L₂ := by
      have h2' := (Finset.mem_filter.mp h2).1
      dsimp only [largeQS] at h2'
      have := (Finset.mem_sigma.mp (Finset.mem_sigma.mp h2').2).2
      exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp this).1
    have hf1 : Nat.gcd b₁ L₁ = Nat.gcd b₂ L₂ := congrArg (fun x ↦ x.1.1) heq
    have hf2 : (L₁ / Nat.gcd b₁ L₁) / q₁ = (L₂ / Nat.gcd b₂ L₂) / q₂ :=
      congrArg (fun x ↦ x.1.2) heq
    have hsnd := eq_of_heq (Sigma.ext_iff.mp heq).2
    have hb'_eq : b₁ / Nat.gcd b₁ L₁ = b₂ / Nat.gcd b₂ L₂ := congrArg Prod.fst hsnd
    have hq_eq : q₁ = q₂ := congrArg Prod.snd hsnd
    have hb_eq : b₁ = b₂ := by
      rw [← Nat.mul_div_cancel' hb1', hb'_eq, hf1, Nat.mul_div_cancel' hb2']
    have hL_eq : L₁ = L₂ := calc
      L₁ = Nat.gcd b₁ L₁ * (L₁ / Nat.gcd b₁ L₁) := (Nat.mul_div_cancel' hg1).symm
      _ = Nat.gcd b₁ L₁ * (q₁ * ((L₁ / Nat.gcd b₁ L₁) / q₁)) := by
          congr 1; exact (Nat.mul_div_cancel' hq1_dvd).symm
      _ = Nat.gcd b₂ L₂ * (q₂ * ((L₂ / Nat.gcd b₂ L₂) / q₂)) := by rw [hf2, hf1, hq_eq]
      _ = Nat.gcd b₂ L₂ * (L₂ / Nat.gcd b₂ L₂) := by
          congr 1; exact Nat.mul_div_cancel' hq2_dvd
      _ = L₂ := Nat.mul_div_cancel' hg2
    subst hL_eq; subst hb_eq; subst hq_eq; rfl
  have hsub : S_j.image φ ⊆ TBox := by
    intro x hx
    obtain ⟨⟨L, b, q⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpS, hj_eq⟩ := Finset.mem_filter.mp hp
    dsimp only [largeQS] at hpS
    obtain ⟨hL, hbq⟩ := Finset.mem_sigma.mp hpS
    dsimp only at hL hbq
    obtain ⟨hb, hq⟩ := Finset.mem_sigma.mp hbq
    dsimp only at hb hq
    obtain ⟨hL2, hLN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1
    obtain ⟨hb1, hbS⟩ := Finset.mem_Icc.mp hb
    obtain ⟨hq_d, hq2, _⟩ := Finset.mem_filter.mp hq
    have hq_dvd := Nat.dvd_of_mem_divisors hq_d
    set g := Nat.gcd b L; set L' := L / g; set b' := b / g; set m := L' / q
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left L hb1
    have hg_L : g ≤ L := Nat.le_of_dvd (by omega : 0 < L) (Nat.gcd_dvd_right b L)
    have hL'1 : 1 ≤ L' := Nat.div_pos hg_L hg1
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hL'1 hq_dvd) (by omega : 0 < q)
    have hm_N : m ≤ N_len := (Nat.div_le_self L' q).trans ((Nat.div_le_self L g).trans hLN)
    obtain ⟨_, hX78, _, hX2, _, _⟩ := X_bounds hT_20 hN_rpow hL2 hLN hN0_1 hN0_N
    have hb_T : b ≤ ⌊T⌋₊ := hbS.trans (Nat.floor_mono
      ((Real.sqrt_le_sqrt hX2).trans_eq (Real.sqrt_sq hT_pos.le)))
    have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b L)) hg1
    have hb'_T : b' ≤ ⌊T⌋₊ := (Nat.div_le_self b g).trans hb_T
    have hD1_q : D₁ < q := by
      have := Nat.pow_log_le_self 2 (by omega : q - 1 ≠ 0)
      dsimp only [D₁]; rw [← hj_eq]; exact this.trans_lt (by omega : q - 1 < q)
    have hq_D2 : q ≤ D₂ := le_min (by
      have := Nat.lt_pow_succ_log_self one_lt_two (q - 1)
      rw [hj_eq] at this; omega)
      ((Nat.le_of_dvd hL'1 hq_dvd).trans ((Nat.div_le_self L g).trans hLN))
    have hX_lo : T ^ (7 / 16 : ℝ) ≤ ((D₂ * m : ℕ) : ℝ) * T /
        (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)) := by
      have hL'_eq : L' = q * m := (Nat.mul_div_cancel' hq_dvd).symm
      have hL_eq : L = g * (q * m) := by
        rw [← hL'_eq]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right b L)).symm
      have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b L)).symm
      have hXb_eq : XRatio L N₀ T / (b : ℝ) =
          ((q * m : ℕ) : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)) := by
        rw [XRatio_def]
        have hLc : (L : ℝ) = (g : ℝ) * ((q * m : ℕ) : ℝ) := by exact_mod_cast hL_eq
        have hbc : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq
        have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hLc, hbc]; field_simp [hg0]
      have hsq_716 : T ^ (7 / 16 : ℝ) ≤ Real.sqrt (XRatio L N₀ T) :=
        (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num :
          T ^ (7 / 16 : ℝ) = Real.sqrt (T ^ (7 / 8 : ℝ))).trans_le
          (Real.sqrt_le_sqrt hX78)
      have hXb_ge : Real.sqrt (XRatio L N₀ T) ≤ XRatio L N₀ T / (b : ℝ) := by
        have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
        have hb_sq : (b : ℝ) ≤ Real.sqrt (XRatio L N₀ T) :=
          (Nat.cast_le.mpr hbS).trans (Nat.floor_le (Real.sqrt_nonneg _))
        exact (le_div_iff₀ hb_pos).mpr (by
          nlinarith [Real.mul_self_sqrt ((Real.rpow_nonneg hT_pos.le _).trans hX78)])
      calc T ^ (7 / 16 : ℝ) ≤ Real.sqrt (XRatio L N₀ T) := hsq_716
        _ ≤ XRatio L N₀ T / (b : ℝ) := hXb_ge
        _ = ((q * m : ℕ) : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)) := hXb_eq
        _ ≤ ((D₂ * m : ℕ) : ℝ) * T / (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ)) := by gcongr
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hg1, hg_L.trans hLN⟩, Finset.mem_Icc.mpr ⟨hm1, hm_N⟩⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hb'1, hb'_T⟩, hX_lo⟩, Finset.mem_Ioc.mpr ⟨hD1_q, hq_D2⟩⟩⟩
  have hterm_le : ∀ p ∈ S_j,
      largeQTerm k T N₀ p.1 p.2.1 p.2.2 ≤
        largeQBoxFn k T N₀ D₁ D₂ (φ p).1.1 (φ p).1.2 (φ p).2.1 (φ p).2.2 := by
    rintro ⟨L, b, q⟩ hp
    obtain ⟨hpS, hj_eq⟩ := Finset.mem_filter.mp hp
    dsimp only [largeQS] at hpS
    obtain ⟨hL, hbq⟩ := Finset.mem_sigma.mp hpS
    dsimp only at hL hbq
    obtain ⟨hb, hq⟩ := Finset.mem_sigma.mp hbq
    dsimp only at hb hq
    obtain ⟨hL2, hLN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1
    obtain ⟨hq_d, hq2, hq_cut⟩ := Finset.mem_filter.mp hq
    have hq_q0 := hQ₀ q hq_cut.le
    dsimp only [largeQTerm, largeQBoxFn, φ, D₁, D₂]
    exact largeQ_single_term_le hT100 hN_rpow hN0_1 hN0_N hL2 hLN hb
      (Nat.dvd_of_mem_divisors hq_d) hq2 hq_q0 hj_eq.symm
  have hTBox_bd : ∑ x ∈ TBox, largeQBoxFn k T N₀ D₁ D₂ x.1.1 x.1.2 x.2.1 x.2.2 ≤
      ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
        (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
        (∑ m ∈ Finset.Icc 1 N_len,
          (2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
        (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) := by
    dsimp only [TBox]
    rw [Finset.sum_sigma]
    simp_rw [Finset.sum_product]
    have hgm_sum : ∀ g ∈ Finset.Icc 1 N_len, ∀ m ∈ Finset.Icc 1 N_len,
        ∑ b' ∈ (Finset.Icc (1 : ℕ) ⌊T⌋₊).filter (fun b' : ℕ ↦
          T ^ (7 / 16 : ℝ) ≤ ((D₂ * m : ℕ) : ℝ) * T /
            (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ))),
        ∑ q ∈ Finset.Ioc D₁ D₂, largeQBoxFn k T N₀ D₁ D₂ g m b' q ≤
          ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
            (|freeCoeff (k - 1) g| / (g : ℝ)) *
            ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
            (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) :=
      fun g _ m hm ↦ by
      refine (Finset.sum_le_sum fun b' hb' ↦
        largeQ_inner_q_sum_le hT100 hN_rpow hN0_1 hD₁ hD_le hD_2 hD₂_T hm hb').trans ?_
      dsimp only [D₁]; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity) (by positivity)
    calc ∑ g ∈ Finset.Icc 1 N_len, ∑ m ∈ Finset.Icc 1 N_len,
          ∑ b' ∈ (Finset.Icc (1 : ℕ) ⌊T⌋₊).filter (fun b' : ℕ ↦
            T ^ (7 / 16 : ℝ) ≤ ((D₂ * m : ℕ) : ℝ) * T /
              (2 * Real.pi * (N₀ : ℝ) * (b' : ℝ))),
          ∑ q ∈ Finset.Ioc D₁ D₂, largeQBoxFn k T N₀ D₁ D₂ g m b' q
        ≤ ∑ g ∈ Finset.Icc 1 N_len, ∑ m ∈ Finset.Icc 1 N_len,
            ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
              (|freeCoeff (k - 1) g| / (g : ℝ)) *
              ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
              (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) :=
          Finset.sum_le_sum fun g hg ↦ Finset.sum_le_sum fun m hm ↦ hgm_sum g hg m hm
      _ = _ := by
          have h_in (g : ℕ) :
              ∑ m ∈ Finset.Icc 1 N_len,
                ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
                  (|freeCoeff (k - 1) g| / (g : ℝ)) *
                  ((2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
                  (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) =
              ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
                (|freeCoeff (k - 1) g| / (g : ℝ)) *
                (∑ m ∈ Finset.Icc 1 N_len,
                  (2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
                (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) := by
            simp_rw [← Finset.sum_mul]; congr 2; rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl fun g _ ↦ h_in g]
          simp_rw [← Finset.sum_mul]; congr 3; rw [← Finset.mul_sum]
  have hG_nn : ∀ x ∈ TBox, 0 ≤ largeQBoxFn k T N₀ D₁ D₂ x.1.1 x.1.2 x.2.1 x.2.2 := fun x _ ↦ by
    have hlogT_nn : 0 ≤ Real.log T :=
      Real.log_nonneg (by have h1 := Real.add_one_le_exp (20 : ℝ); linarith only [h1, hT_20])
    dsimp only [largeQBoxFn]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun χ _ ↦ Real.sSup_nonneg ?_))
    rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _
  calc ∑ p ∈ S_j, largeQTerm k T N₀ p.1 p.2.1 p.2.2
      ≤ ∑ p ∈ S_j, largeQBoxFn k T N₀ D₁ D₂ (φ p).1.1 (φ p).1.2 (φ p).2.1 (φ p).2.2 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ x ∈ S_j.image φ, largeQBoxFn k T N₀ D₁ D₂ x.1.1 x.1.2 x.2.1 x.2.2 :=
        (Finset.sum_image (f := fun x : Σ _ : ℕ × ℕ, ℕ × ℕ ↦
          largeQBoxFn k T N₀ D₁ D₂ x.1.1 x.1.2 x.2.1 x.2.2)
          fun _ h1 _ h2 h ↦ hinj h1 h2 h).symm
    _ ≤ ∑ x ∈ TBox, largeQBoxFn k T N₀ D₁ D₂ x.1.1 x.1.2 x.2.1 x.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hG_nn x hx
    _ ≤ _ := hTBox_bd

private lemma largeQ_N0_step_le {k T : ℝ} {B N_len N₀ : ℕ}
    (hT100 : Real.exp 100 ≤ T) (hN_rpow : (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ))
    (hN0 : N₀ ∈ Finset.Icc 1 N_len) (hN_ne : N_len ≠ 0)
    (hQ₀ : ∀ q : ℕ, ⌊(Real.log T) ^ B⌋₊ ≤ q → |freeCoeff (k - 1) q| ≤ (q : ℝ) ^ (1 / 4 : ℝ))
    (hj₀_ge1 : 1 ≤ Nat.log 2 ⌊(Real.log T) ^ B⌋₊) :
    ∑ L ∈ (Finset.Icc 2 N_len).filter (fun L ↦ Nat.Coprime L N₀),
      (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
        ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T ≤
      (640000 * T * (Real.log T) ^ 6) *
        (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
        (∑ m ∈ Finset.Icc 1 N_len,
          (2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
        (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) *
        ∑ j ∈ Finset.Icc (Nat.log 2 ⌊(Real.log T) ^ B⌋₊) (Nat.log 2 N_len),
          ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  obtain ⟨hN0_1, hN0_N⟩ := Finset.mem_Icc.mp hN0
  set Q_cut : ℕ := ⌊(Real.log T) ^ B⌋₊
  set j₀ : ℕ := Nat.log 2 Q_cut
  set J : ℕ := Nat.log 2 N_len
  let S := largeQS N_len N₀ Q_cut T
  have hS_eq : (∑ L ∈ (Finset.Icc 2 N_len).filter (fun L ↦ Nat.Coprime L N₀),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T) =
      ∑ p ∈ S, largeQTerm k T N₀ p.1 p.2.1 p.2.2 := by
    symm
    dsimp only [S, largeQS]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [largeQInner, Q_cut]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [largeQTerm]
    simp only [mul_assoc]
  have hmaps : ∀ p ∈ S, Nat.log 2 (p.2.2 - 1) ∈ Finset.Icc j₀ J := fun p hp ↦ by
    dsimp only [S, largeQS] at hp
    obtain ⟨hL, hbq⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hb, hq⟩ := Finset.mem_sigma.mp hbq
    have hL_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1
    have hq_f := Finset.mem_filter.mp hq
    have hL'1 : 0 < p.1 / Nat.gcd p.2.1 p.1 := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < p.1)
      (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hb).1)
    have hq_le : p.2.2 ≤ N_len :=
      (Nat.le_of_dvd hL'1 (Nat.dvd_of_mem_divisors hq_f.1)).trans
        ((Nat.div_le_self _ _).trans hL_I.2)
    exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right (by omega : Q_cut ≤ p.2.2 - 1),
      Nat.log_mono_right (by omega : p.2.2 - 1 ≤ N_len)⟩
  calc (∑ L ∈ (Finset.Icc 2 N_len).filter (fun L ↦ Nat.Coprime L N₀),
          (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
            ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T)
      = ∑ j ∈ Finset.Icc j₀ J,
          ∑ p ∈ S.filter (fun p ↦ Nat.log 2 (p.2.2 - 1) = j),
            largeQTerm k T N₀ p.1 p.2.1 p.2.2 := by
        rw [hS_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ j ∈ Finset.Icc j₀ J,
          ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * (640000 * T * (Real.log T) ^ 6) *
            (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
            (∑ m ∈ Finset.Icc 1 N_len,
              (2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
            (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) :=
        Finset.sum_le_sum fun j hj ↦
          largeQ_dyadic_block_le hT100 hN_rpow hN0_1 hN0_N hN_ne hQ₀
            (hj₀_ge1.trans (Finset.mem_Icc.mp hj).1) (Finset.mem_Icc.mp hj).2
    _ = _ := by simp_rw [← Finset.sum_mul]; ring

/-- Large-conductor remainder bound for `(log T)^B < q ≤ N_len` using Vaughan's identity and
the multiplicative large sieve. -/
theorem largeQ_sum_le {k C_MN c_main C_rs : ℝ} (hk : 0 < k) (hC_MN : 0 < C_MN)
    (hc_main : 0 < c_main) (B : ℕ) (hB : |k - 1| * k + 3 * |k - 1| + k + 8 ≤ (B : ℝ) / 4)
    (hrs : ∀ {T : ℝ}, Real.exp (Real.exp 1) ≤ T → ∀ {N : ℕ}, (N : ℝ) ≤ T →
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤ Real.log (Real.log T) + C_rs) :
    ∃ T_lg ≥ Real.exp 100, ∀ {T : ℝ} {N_len : ℕ}, T_lg ≤ T → 1 ≤ N_len →
      (N_len : ℝ) ≤ T ^ (1 / 16 : ℝ) →
      C_MN * (∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) *
        (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
          (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
            ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T) ≤
        (1 / 24) * c_main * T * (Real.log T) ^ 2 := by
  classical
  obtain ⟨Q₀, _, hQ₀⟩ := exists_q0_freeCoeff_rpow_le k
  let C_lg : ℝ := 25600000 * C_MN * Real.exp ((|k - 1| * k + 3 * |k - 1| + k) * C_rs)
  have hC_lg : 0 < C_lg := by positivity
  refine ⟨max (Real.exp 100) (max (Real.exp ((Q₀ : ℝ) + 2)) (Real.exp (24 * C_lg / c_main))),
    le_max_left _ _, fun {T N_len} hT hN1 hN_rpow ↦ ?_⟩
  have hT100 : Real.exp 100 ≤ T := (le_max_left _ _).trans hT
  have hT_20 : Real.exp 20 ≤ T := (Real.exp_le_exp.mpr (by norm_num)).trans hT100
  have hT_pos : 0 < T := (Real.exp_pos 20).trans_le hT_20
  have hT1 : 1 ≤ T := by linarith [Real.exp_pos 20, Real.add_one_le_exp (20 : ℝ)]
  have hlogT_ge20 : 20 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hT_20
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogT_ge_Q0 : (Q₀ : ℝ) + 2 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hlogT_crush : 24 * C_lg / c_main ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
  have hB32 : 32 ≤ B := by
    have h0 : (0 : ℝ) ≤ |k - 1| * k + 3 * |k - 1| + k := by positivity
    exact_mod_cast (by linarith : (32 : ℝ) ≤ B)
  have hlogB_ge2 : (2 : ℝ) ≤ (Real.log T) ^ B := by
    have h1 : (2 : ℝ) ≤ Real.log T := by linarith
    exact h1.trans (le_self_pow₀ (by linarith) (by omega))
  set Q_cut : ℕ := ⌊(Real.log T) ^ B⌋₊
  have hQ_cut_ge_Q0 : Q₀ ≤ Q_cut := by
    have h1 : (Q₀ : ℝ) ≤ Real.log T := by linarith
    have h2 : Real.log T ≤ (Real.log T) ^ B := le_self_pow₀ (by linarith) (by omega)
    exact Nat.le_floor (h1.trans h2)
  have hQ_cut2 : 2 ≤ Q_cut := Nat.le_floor hlogB_ge2
  have hN_le_T : (N_len : ℝ) ≤ T := hN_rpow.trans
    ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 16 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one T))
  obtain ⟨hD_bd, hg_bd, hm_bd, hN0_bd⟩ := euler_sum_bounds hk hT_20 hN1 hN_le_T hrs
  have hinv_b : ∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹ ≤ 2 * Real.log T :=
    sum_Icc_inv_le_two_log (hT_20.trans' (Real.exp_le_exp.mpr (by norm_num)))
      (Nat.floor_le hT_pos.le)
  have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  by_cases hNQ : N_len ≤ Q_cut
  · have hzero : ∀ L ∈ Finset.Icc 2 N_len, ∀ N₀ b : ℕ, largeQInner B L N₀ b T = 0 :=
        fun L hL N₀ b ↦ by
      have hL_le : L ≤ N_len := (Finset.mem_Icc.mp hL).2
      have hemp : ((L / Nat.gcd b L).divisors.filter (fun q ↦ 2 ≤ q ∧ Q_cut < q)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q hq hbad
        have hq_le : q ≤ L :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hq))
            (Nat.dvd_of_mem_divisors hq)).trans (Nat.div_le_self L _)
        omega
      dsimp only [largeQInner, Q_cut] at *; rw [hemp, Finset.sum_empty, mul_zero]
    have hinner0 : (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
        (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
          ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T) = 0 :=
      Finset.sum_eq_zero fun L hL ↦ Finset.sum_eq_zero fun N₀ _ ↦ by
        simp [Finset.sum_eq_zero fun b _ ↦ hzero L hL N₀ b]
    rw [hinner0, mul_zero]; positivity
  · push Not at hNQ
    set j₀ : ℕ := Nat.log 2 Q_cut; set J : ℕ := Nat.log 2 N_len
    have hj₀_ge1 : 1 ≤ j₀ := by
      rw [show (1 : ℕ) = Nat.log 2 2 by decide]; exact Nat.log_mono_right hQ_cut2
    let F_outer : ℝ :=
      (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
      (∑ m ∈ Finset.Icc 1 N_len, (2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
      (∑ N₀ ∈ Finset.Icc 1 N_len, |freeCoeff k N₀| / (N₀ : ℝ)) *
      (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹)
    have houter : (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
          (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
            ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T) ≤
        (640000 * T * (Real.log T) ^ 6) * F_outer *
          ∑ j ∈ Finset.Icc j₀ J, ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hcomm : (∑ L ∈ Finset.Icc 2 N_len, ∑ N₀ ∈ (Finset.Icc 1 N_len).filter (Nat.Coprime L),
            (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
              ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T) =
          ∑ N₀ ∈ Finset.Icc 1 N_len,
            ∑ L ∈ (Finset.Icc 2 N_len).filter (fun L ↦ Nat.Coprime L N₀),
              (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
                ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
      rw [hcomm]
      calc ∑ N₀ ∈ Finset.Icc 1 N_len,
              ∑ L ∈ (Finset.Icc 2 N_len).filter (fun L ↦ Nat.Coprime L N₀),
                (|freeCoeff (k - 1) L| / (L : ℝ)) * |freeCoeff k N₀| *
                  ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (XRatio L N₀ T)⌋₊, largeQInner B L N₀ b T
          ≤ ∑ N₀ ∈ Finset.Icc 1 N_len,
              (640000 * T * (Real.log T) ^ 6) *
                (∑ g ∈ Finset.Icc 1 N_len, |freeCoeff (k - 1) g| / (g : ℝ)) *
                (∑ m ∈ Finset.Icc 1 N_len,
                  (2 : ℝ) ^ m.primeFactors.card * |freeCoeff (k - 1) m| / (m : ℝ)) *
                (|freeCoeff k N₀| / (N₀ : ℝ)) * (∑ b' ∈ Finset.Icc 1 ⌊T⌋₊, (b' : ℝ)⁻¹) *
                ∑ j ∈ Finset.Icc j₀ J, ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
            Finset.sum_le_sum fun N₀ hN₀ ↦ largeQ_N0_step_le hT100 hN_rpow hN₀ (by omega)
              (fun q hq ↦ hQ₀ q (hQ_cut_ge_Q0.trans hq)) hj₀_ge1
        _ = _ := by
            dsimp only [F_outer]; simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hj_geom : ∑ j ∈ Finset.Icc j₀ J, ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        20 * (Real.log T) ^ (-(B : ℝ) / 4) := by
      have hj₀_lb : (Real.log T) ^ B / 4 ≤ ((2 ^ j₀ : ℕ) : ℝ) := by
        have h1 : (Real.log T) ^ B < (Q_cut : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (Q_cut : ℝ) < ((2 ^ (j₀ + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two Q_cut
        have hpow_eq : ((2 ^ (j₀ + 1) : ℕ) : ℝ) = 2 * ((2 ^ j₀ : ℕ) : ℝ) := by push_cast; ring
        linarith
      have hrp_j₀ : ((2 ^ j₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * (Real.log T) ^ (-(B : ℝ) / 4) := by
        have h4 : ((Real.log T) ^ B / 4) ^ (-(1 / 4 : ℝ)) =
            (4 : ℝ) ^ (1 / 4 : ℝ) * (Real.log T) ^ (-(B : ℝ) / 4) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (Real.log T) B, ← Real.rpow_mul hlogT_pos.le,
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm, neg_neg,
            show (B : ℝ) * -(1 / 4 : ℝ) = -(B : ℝ) / 4 by ring]
        have h4_le2 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := by
                rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq zero_le_two]
        calc ((2 ^ j₀ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))
            ≤ ((Real.log T) ^ B / 4) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hj₀_lb (by norm_num)
          _ = (4 : ℝ) ^ (1 / 4 : ℝ) * (Real.log T) ^ (-(B : ℝ) / 4) := h4
          _ ≤ 2 * (Real.log T) ^ (-(B : ℝ) / 4) := by gcongr
      exact (sum_Icc_two_pow_neg_quarter_le j₀ J).trans (by linarith)
    have hF_outer_nn : 0 ≤ F_outer := by
      dsimp only [F_outer]
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;>
        exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hF_outer_le : F_outer ≤
        (2 * Real.exp ((|k - 1| + 2 * |k - 1| + k) * C_rs)) *
          (Real.log T) ^ (3 * |k - 1| + k + 1) := by
      have h1 : (Real.log T) ^ |k - 1| * (Real.log T) ^ (2 * |k - 1|) * (Real.log T) ^ k *
            Real.log T = (Real.log T) ^ (3 * |k - 1| + k + 1) := by
        nth_rw 4 [← Real.rpow_one (Real.log T)]
        rw [← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]
        congr 1; ring
      calc F_outer
          ≤ (Real.exp (|k - 1| * C_rs) * (Real.log T) ^ |k - 1|) *
              (Real.exp (2 * |k - 1| * C_rs) * (Real.log T) ^ (2 * |k - 1|)) *
              (Real.exp (k * C_rs) * (Real.log T) ^ k) * (2 * Real.log T) := by
            dsimp only [F_outer]
            refine mul_le_mul (mul_le_mul (mul_le_mul hg_bd hm_bd
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)) hN0_bd
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)) hinv_b
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (2 * (Real.exp (|k - 1| * C_rs) * Real.exp (2 * |k - 1| * C_rs) *
              Real.exp (k * C_rs))) *
              ((Real.log T) ^ |k - 1| * (Real.log T) ^ (2 * |k - 1|) * (Real.log T) ^ k *
                Real.log T) := by ring
        _ = _ := by
            rw [h1, ← Real.exp_add, ← Real.exp_add,
              show |k - 1| * C_rs + 2 * |k - 1| * C_rs + k * C_rs =
                (|k - 1| + 2 * |k - 1| + k) * C_rs by ring]
    have hlog_pow_neg : (Real.log T) ^ (|k - 1| * k) * (Real.log T) ^ 6 *
          (Real.log T) ^ (3 * |k - 1| + k + 1) * (Real.log T) ^ (-(B : ℝ) / 4) ≤
        (Real.log T)⁻¹ := by
      rw [← Real.rpow_natCast (Real.log T) 6, ← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos,
        ← Real.rpow_add hlogT_pos, ← Real.rpow_neg_one (Real.log T)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have hC_lg_inv : C_lg * (Real.log T)⁻¹ ≤ (1 / 24) * c_main := by
      rw [← div_eq_mul_inv, div_le_iff₀ hlogT_pos]
      rw [div_le_iff₀ hc_main] at hlogT_crush; linarith
    have hlog2_ge1 : 1 ≤ (Real.log T) ^ 2 := by nlinarith [hlogT_ge20]
    have hD_part : C_MN * (∑ d ∈ Finset.Icc 1 N_len,
          |freeCoeff (k - 1) d| * |freeCoeff k d| / (d : ℝ)) ≤
        C_MN * (Real.exp (|k - 1| * k * C_rs) * (Real.log T) ^ (|k - 1| * k)) :=
      mul_le_mul_of_nonneg_left hD_bd hC_MN.le
    have hj_nn : 0 ≤ ∑ j ∈ Finset.Icc j₀ J, ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hR_part : (640000 * T * (Real.log T) ^ 6) * F_outer *
          (∑ j ∈ Finset.Icc j₀ J, ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        (640000 * T * (Real.log T) ^ 6) *
          ((2 * Real.exp ((|k - 1| + 2 * |k - 1| + k) * C_rs)) *
            (Real.log T) ^ (3 * |k - 1| + k + 1)) *
          (20 * (Real.log T) ^ (-(B : ℝ) / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF_outer_le (by positivity)) hj_geom hj_nn
        (mul_nonneg (by positivity) (by positivity))
    have hstep1 := mul_le_mul_of_nonneg_left houter (mul_nonneg hC_MN.le hsum_nn)
    have hstep2 := mul_le_mul hD_part hR_part
      (mul_nonneg (mul_nonneg (by positivity) hF_outer_nn) hj_nn) (by positivity)
    have hcombine : C_MN * (Real.exp (|k - 1| * k * C_rs) * (Real.log T) ^ (|k - 1| * k)) *
          ((640000 * T * (Real.log T) ^ 6) *
            ((2 * Real.exp ((|k - 1| + 2 * |k - 1| + k) * C_rs)) *
              (Real.log T) ^ (3 * |k - 1| + k + 1)) *
            (20 * (Real.log T) ^ (-(B : ℝ) / 4))) =
        C_lg * T * ((Real.log T) ^ (|k - 1| * k) * (Real.log T) ^ 6 *
          (Real.log T) ^ (3 * |k - 1| + k + 1) * (Real.log T) ^ (-(B : ℝ) / 4)) := by
      have he : (|k - 1| * k + 3 * |k - 1| + k) * C_rs =
          |k - 1| * k * C_rs + (|k - 1| + 2 * |k - 1| + k) * C_rs := by ring
      dsimp only [C_lg]; rw [he, Real.exp_add]; ring
    have hstep3 : C_lg * T * ((Real.log T) ^ (|k - 1| * k) * (Real.log T) ^ 6 *
          (Real.log T) ^ (3 * |k - 1| + k + 1) * (Real.log T) ^ (-(B : ℝ) / 4)) ≤
        C_lg * T * (Real.log T)⁻¹ :=
      mul_le_mul_of_nonneg_left hlog_pow_neg (mul_nonneg hC_lg.le hT_pos.le)
    have hstep4 : C_lg * T * (Real.log T)⁻¹ ≤ (1 / 24) * c_main * T := by
      rw [show C_lg * T * (Real.log T)⁻¹ = (C_lg * (Real.log T)⁻¹) * T by ring]
      exact mul_le_mul_of_nonneg_right hC_lg_inv hT_pos.le
    have hstep5 : (1 / 24) * c_main * T ≤ (1 / 24) * c_main * T * (Real.log T) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hlog2_ge1
    exact ((hstep1.trans hstep2).trans_eq hcombine).trans ((hstep3.trans hstep4).trans hstep5)

end Papers.arxiv_2106_03057
