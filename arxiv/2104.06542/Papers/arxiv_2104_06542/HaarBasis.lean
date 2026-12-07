module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.TimeChangeHaar

import TauCeti.MeasureTheory.Function.L2Space

/-!
# Dyadic Haar BV Orthonormal Basis `{e_n}_{n=0}^∞` of `C'_{a,b}[0, T]`

This module constructs an explicit complete orthonormal basis `{e_n}_{n=0}^∞` of
`(C'_{a,b}[0, T], ‖·‖_{C'_{a,b}})` whose derivatives `De_n` are step functions of bounded variation
on `[0, T]` (`main.tex` lines 346--348), by pulling back the dyadic Haar orthonormal basis of
`L²(0, b(T))` along `b : [0, T] → [0, b(T)]`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 1 (item (iii),
  lines 346--348).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace GBMPParams

variable (P : GBMPParams)

/-- Dyadic grid point `(j / 2^m) * b(T) ∈ ℝ≥0`. -/
noncomputable def dyadicGrid (m j : ℕ) : ℝ≥0 :=
  ⟨((j : ℝ) / (2 : ℝ) ^ m) * (P.bEndNNReal : ℝ), by positivity⟩

@[simp, grind =]
theorem coe_dyadicGrid (m j : ℕ) :
    (P.dyadicGrid m j : ℝ) = ((j : ℝ) / (2 : ℝ) ^ m) * P.b P.T := by
  change ((j : ℝ) / (2 : ℝ) ^ m) * (P.bEndNNReal : ℝ) = _
  rw [coe_bEndNNReal]

@[simp, grind =]
theorem dyadicGrid_zero (m : ℕ) : P.dyadicGrid m 0 = 0 := by
  ext; simp

theorem dyadicGrid_two_pow (m : ℕ) : P.dyadicGrid m (2 ^ m) = P.bEndNNReal := by
  ext
  simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) m)]

theorem dyadicGrid_mono (m : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    P.dyadicGrid m j₁ ≤ P.dyadicGrid m j₂ := by
  rw [← NNReal.coe_le_coe, coe_dyadicGrid, coe_dyadicGrid]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) P.b_end_pos.le

theorem dyadicGrid_succ_two_mul (m j : ℕ) :
    P.dyadicGrid (m + 1) (2 * j) = P.dyadicGrid m j := by
  ext
  simp only [coe_dyadicGrid, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

theorem dyadicGrid_mem_Icc (m : ℕ) {j : ℕ} (hj : j ≤ 2 ^ m) :
    (P.dyadicGrid m j : ℝ) ∈ Icc 0 (P.b P.T) := by
  refine ⟨(P.dyadicGrid m j).coe_nonneg, ?_⟩
  rw [← coe_bEndNNReal, NNReal.coe_le_coe, ← P.dyadicGrid_two_pow m]
  exact P.dyadicGrid_mono m hj

/-- `n`-th dyadic Haar function in `Lp ℝ 2 (timeMeasure b(T))`. -/
noncomputable def haarTimeLp (n : ℕ) : Lp ℝ 2 (timeMeasure P.bEndNNReal) :=
  if n = 0 then
    indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
      (measure_ne_top _ _) (Real.sqrt (P.b P.T))⁻¹
  else
    let m := Nat.log 2 n
    let k := n - 2 ^ m
    let c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
    indicatorConstLp 2
        (s := Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) c -
      indicatorConstLp 2
        (s := Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)))
        measurableSet_Ioc (measure_ne_top _ _) c

private noncomputable def haarWaveletBlock (m k : ℕ) : Lp ℝ 2 (timeMeasure P.bEndNNReal) :=
  let c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
  indicatorConstLp 2
      (s := Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)))
      measurableSet_Ioc (measure_ne_top _ _) c -
    indicatorConstLp 2
      (s := Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)))
      measurableSet_Ioc (measure_ne_top _ _) c

private theorem haarTimeLp_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    P.haarTimeLp n = P.haarWaveletBlock (Nat.log 2 n) (n - 2 ^ Nat.log 2 n) := by
  simp [haarTimeLp, haarWaveletBlock, hn]

private theorem norm_sq_indicatorConstLp_Ioc_dyadicGrid (m k : ℕ) (hk : k < 2 ^ m) (c : ℝ) :
    ‖indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
        (s := Ioc (P.dyadicGrid m k) (P.dyadicGrid m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) c‖ ^ 2 =
      c ^ 2 * (P.b P.T / (2 : ℝ) ^ m) := by
  have hle : P.dyadicGrid m (k + 1) ≤ P.bEndNNReal := by
    rw [← P.dyadicGrid_two_pow m]
    exact P.dyadicGrid_mono m (Nat.succ_le_of_lt hk)
  have hstep : P.dyadicGrid m k ≤ P.dyadicGrid m (k + 1) :=
    P.dyadicGrid_mono m (Nat.le_succ k)
  rw [← real_inner_self_eq_norm_sq,
    L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
    inter_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm,
    measureReal_def, timeMeasure_Ioc]
  simp only [min_eq_left, hle]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hstep)),
    coe_dyadicGrid, coe_dyadicGrid, Nat.cast_add, Nat.cast_one]
  ring

private theorem inner_indicatorConstLp_Ioc_haarWaveletBlock_eq_zero (m k : ℕ) (hk : k < 2 ^ m)
    {a b : ℝ≥0} (hcase : P.dyadicGrid (m + 1) (2 * k + 2) ≤ a ∨
      (a ≤ P.dyadicGrid (m + 1) (2 * k) ∧ P.dyadicGrid (m + 1) (2 * k + 2) ≤ b) ∨
      b ≤ P.dyadicGrid (m + 1) (2 * k)) (c₁ : ℝ) :
    ⟪indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) c₁,
      P.haarWaveletBlock m k⟫_ℝ = 0 := by
  have hk1 : 2 * k < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hk2 : 2 * k + 1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hle1 : P.dyadicGrid (m + 1) (2 * k + 1) ≤ P.bEndNNReal := by
    rw [← P.dyadicGrid_two_pow (m + 1)]; exact P.dyadicGrid_mono _ (Nat.succ_le_of_lt hk1)
  have hle2 : P.dyadicGrid (m + 1) (2 * k + 2) ≤ P.bEndNNReal := by
    rw [← P.dyadicGrid_two_pow (m + 1)]; exact P.dyadicGrid_mono _ (Nat.succ_le_of_lt hk2)
  have h01 : P.dyadicGrid (m + 1) (2 * k) ≤ P.dyadicGrid (m + 1) (2 * k + 1) :=
    P.dyadicGrid_mono _ (Nat.le_succ _)
  have h12 : P.dyadicGrid (m + 1) (2 * k + 1) ≤ P.dyadicGrid (m + 1) (2 * k + 2) :=
    P.dyadicGrid_mono _ (Nat.le_succ _)
  unfold haarWaveletBlock
  rw [inner_sub_right,
    L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
    L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc]
  rcases hcase with hdisjR | ⟨hsubL, hsubR⟩ | hdisjL
  · have hd1 : Disjoint (Ioc a b)
        (Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1))) :=
      Set.disjoint_left.mpr fun x hxa hxk ↦ not_lt.mpr (hxk.2.trans (h12.trans hdisjR)) hxa.1
    have hd2 : Disjoint (Ioc a b)
        (Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2))) :=
      Set.disjoint_left.mpr fun x hxa hxk ↦ not_lt.mpr (hxk.2.trans hdisjR) hxa.1
    rw [hd1.inter_eq, hd2.inter_eq, measureReal_empty, zero_smul, sub_self]
  · have hi1 : Ioc a b ∩ Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)) =
        Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)) :=
      inter_eq_right.mpr (Ioc_subset_Ioc hsubL (h12.trans hsubR))
    have hi2 : Ioc a b ∩ Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)) =
        Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)) :=
      inter_eq_right.mpr (Ioc_subset_Ioc (hsubL.trans h01) hsubR)
    rw [hi1, hi2, measureReal_def, measureReal_def, timeMeasure_Ioc, timeMeasure_Ioc]
    simp only [min_eq_left, hle1, hle2]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h01)),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h12)),
      coe_dyadicGrid, coe_dyadicGrid, coe_dyadicGrid]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  · have hd1 : Disjoint (Ioc a b)
        (Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1))) :=
      Set.disjoint_left.mpr fun x hxa hxk ↦ not_lt.mpr (hxa.2.trans hdisjL) hxk.1
    have hd2 : Disjoint (Ioc a b)
        (Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2))) :=
      Set.disjoint_left.mpr fun x hxa hxk ↦ not_lt.mpr (hxa.2.trans (hdisjL.trans h01)) hxk.1
    rw [hd1.inter_eq, hd2.inter_eq, measureReal_empty, zero_smul, sub_self]

private theorem inner_haarTimeLp_of_lt {i j : ℕ} (hij : i < j) :
    ⟪P.haarTimeLp i, P.haarTimeLp j⟫_ℝ = 0 := by
  have hj_ne : j ≠ 0 := by omega
  let mj := Nat.log 2 j
  let kj := j - 2 ^ mj
  have hkj : kj < 2 ^ mj := by
    have hlt : j < 2 ^ (mj + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    have hge : 2 ^ mj ≤ j := Nat.pow_log_le_self 2 hj_ne
    rw [pow_succ] at hlt; omega
  rw [P.haarTimeLp_of_ne_zero hj_ne]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [haarTimeLp, ↓reduceIte]
    refine P.inner_indicatorConstLp_Ioc_haarWaveletBlock_eq_zero mj kj hkj ?_ _
    right; left
    refine ⟨zero_le, ?_⟩
    rw [← P.dyadicGrid_two_pow (mj + 1)]
    exact P.dyadicGrid_mono _ (by rw [pow_succ]; omega)
  · let mi := Nat.log 2 i
    let ki := i - 2 ^ mi
    have hki : ki < 2 ^ mi := by
      have hlt : i < 2 ^ (mi + 1) := Nat.lt_pow_succ_log_self (by norm_num) i
      have hge : 2 ^ mi ≤ i := Nat.pow_log_le_self 2 hi0
      rw [pow_succ] at hlt; omega
    rw [P.haarTimeLp_of_ne_zero hi0, haarWaveletBlock, inner_sub_left]
    have hm_le : mi ≤ mj := Nat.log_mono_right hij.le
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · have hki_lt : ki < kj := by
        have hge1 : 2 ^ mi ≤ i := Nat.pow_log_le_self 2 hi0
        have hge2 : 2 ^ mj ≤ j := Nat.pow_log_le_self 2 hj_ne
        dsimp only [ki, kj]
        rw [← hm_eq] at hge2 ⊢
        omega
      have h1 : ⟪indicatorConstLp 2
            (s := Ioc (P.dyadicGrid (Nat.log 2 i + 1) (2 * (i - 2 ^ Nat.log 2 i)))
              (P.dyadicGrid (Nat.log 2 i + 1) (2 * (i - 2 ^ Nat.log 2 i) + 1)))
            measurableSet_Ioc (measure_ne_top _ _) (Real.sqrt ((2 : ℝ) ^ Nat.log 2 i / P.b P.T)),
          P.haarWaveletBlock (Nat.log 2 j) (j - 2 ^ Nat.log 2 j)⟫_ℝ = 0 := by
        dsimp only [mi, ki, mj, kj] at hm_eq hki_lt
        rw [hm_eq]
        exact P.inner_indicatorConstLp_Ioc_haarWaveletBlock_eq_zero (Nat.log 2 j)
          (j - 2 ^ Nat.log 2 j) hkj (Or.inr (Or.inr (P.dyadicGrid_mono _ (by omega)))) _
      have h2 : ⟪indicatorConstLp 2
            (s := Ioc (P.dyadicGrid (Nat.log 2 i + 1) (2 * (i - 2 ^ Nat.log 2 i) + 1))
              (P.dyadicGrid (Nat.log 2 i + 1) (2 * (i - 2 ^ Nat.log 2 i) + 2)))
            measurableSet_Ioc (measure_ne_top _ _) (Real.sqrt ((2 : ℝ) ^ Nat.log 2 i / P.b P.T)),
          P.haarWaveletBlock (Nat.log 2 j) (j - 2 ^ Nat.log 2 j)⟫_ℝ = 0 := by
        dsimp only [mi, ki, mj, kj] at hm_eq hki_lt
        rw [hm_eq]
        exact P.inner_indicatorConstLp_Ioc_haarWaveletBlock_eq_zero (Nat.log 2 j)
          (j - 2 ^ Nat.log 2 j) hkj (Or.inr (Or.inr (P.dyadicGrid_mono _ (by omega)))) _
      rw [h1, h2, sub_self]
    · set d := mj - (mi + 1)
      have hmj_eq : mj = (mi + 1) + d := by omega
      have hgrid_shift (r : ℕ) :
          P.dyadicGrid (mi + 1) r = P.dyadicGrid mj (r * 2 ^ d) := by
        ext
        simp only [coe_dyadicGrid, hmj_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
        have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
        field_simp
      have hsplit1 : kj + 1 ≤ 2 * ki * 2 ^ d ∨
          (2 * ki * 2 ^ d ≤ kj ∧ kj + 1 ≤ (2 * ki + 1) * 2 ^ d) ∨
          (2 * ki + 1) * 2 ^ d ≤ kj := by omega
      have hsplit2 : kj + 1 ≤ (2 * ki + 1) * 2 ^ d ∨
          ((2 * ki + 1) * 2 ^ d ≤ kj ∧ kj + 1 ≤ (2 * ki + 2) * 2 ^ d) ∨
          (2 * ki + 2) * 2 ^ d ≤ kj := by omega
      have h1 : ⟪indicatorConstLp 2
            (s := Ioc (P.dyadicGrid (mi + 1) (2 * ki)) (P.dyadicGrid (mi + 1) (2 * ki + 1)))
            measurableSet_Ioc (measure_ne_top _ _) (Real.sqrt ((2 : ℝ) ^ mi / P.b P.T)),
          P.haarWaveletBlock mj kj⟫_ℝ = 0 := by
        refine P.inner_indicatorConstLp_Ioc_haarWaveletBlock_eq_zero mj kj hkj ?_ _
        rcases hsplit1 with hL | ⟨hM1, hM2⟩ | hR
        · left
          rw [hgrid_shift (2 * ki),
            show 2 * kj + 2 = 2 * (kj + 1) by ring, P.dyadicGrid_succ_two_mul mj (kj + 1)]
          exact P.dyadicGrid_mono _ (by omega)
        · right; left
          rw [hgrid_shift (2 * ki), hgrid_shift (2 * ki + 1),
            P.dyadicGrid_succ_two_mul mj kj,
            show 2 * kj + 2 = 2 * (kj + 1) by ring, P.dyadicGrid_succ_two_mul mj (kj + 1)]
          exact ⟨P.dyadicGrid_mono _ (by omega), P.dyadicGrid_mono _ (by omega)⟩
        · right; right
          rw [hgrid_shift (2 * ki + 1), P.dyadicGrid_succ_two_mul mj kj]
          exact P.dyadicGrid_mono _ (by omega)
      have h2 : ⟪indicatorConstLp 2
            (s := Ioc (P.dyadicGrid (mi + 1) (2 * ki + 1)) (P.dyadicGrid (mi + 1) (2 * ki + 2)))
            measurableSet_Ioc (measure_ne_top _ _) (Real.sqrt ((2 : ℝ) ^ mi / P.b P.T)),
          P.haarWaveletBlock mj kj⟫_ℝ = 0 := by
        refine P.inner_indicatorConstLp_Ioc_haarWaveletBlock_eq_zero mj kj hkj ?_ _
        rcases hsplit2 with hL | ⟨hM1, hM2⟩ | hR
        · left
          rw [hgrid_shift (2 * ki + 1),
            show 2 * kj + 2 = 2 * (kj + 1) by ring, P.dyadicGrid_succ_two_mul mj (kj + 1)]
          exact P.dyadicGrid_mono _ (by omega)
        · right; left
          rw [hgrid_shift (2 * ki + 1), hgrid_shift (2 * ki + 2),
            P.dyadicGrid_succ_two_mul mj kj,
            show 2 * kj + 2 = 2 * (kj + 1) by ring, P.dyadicGrid_succ_two_mul mj (kj + 1)]
          exact ⟨P.dyadicGrid_mono _ (by omega), P.dyadicGrid_mono _ (by omega)⟩
        · right; right
          rw [hgrid_shift (2 * ki + 2), P.dyadicGrid_succ_two_mul mj kj]
          exact P.dyadicGrid_mono _ (by omega)
      rw [h1, h2, sub_self]

/-- Orthonormality of the dyadic Haar system `{haarTimeLp P n}` in `Lp ℝ 2 (timeMeasure b(T))`. -/
theorem orthonormal_haarTimeLp : Orthonormal ℝ P.haarTimeLp := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right hij.ne]
    exact P.inner_haarTimeLp_of_lt hij
  · rw [ite_eq_left rfl]
    by_cases hi0 : i = 0
    · subst hi0
      rw [real_inner_self_eq_norm_sq]
      simp only [haarTimeLp, ↓reduceIte, ← P.dyadicGrid_zero 0, ← P.dyadicGrid_two_pow 0]
      rw [P.norm_sq_indicatorConstLp_Ioc_dyadicGrid 0 0 (by norm_num), inv_pow,
        Real.sq_sqrt P.b_end_pos.le, pow_zero, div_one, inv_mul_cancel₀ P.b_end_pos.ne']
    · let mi := Nat.log 2 i
      let ki := i - 2 ^ mi
      have hki : ki < 2 ^ mi := by
        have hlt : i < 2 ^ (mi + 1) := Nat.lt_pow_succ_log_self (by norm_num) i
        have hge : 2 ^ mi ≤ i := Nat.pow_log_le_self 2 hi0
        rw [pow_succ] at hlt; omega
      have hk1 : 2 * ki < 2 ^ (mi + 1) := by rw [pow_succ]; omega
      have hk2 : 2 * ki + 1 < 2 ^ (mi + 1) := by rw [pow_succ]; omega
      have hd : Disjoint
          (Ioc (P.dyadicGrid (mi + 1) (2 * ki)) (P.dyadicGrid (mi + 1) (2 * ki + 1)))
          (Ioc (P.dyadicGrid (mi + 1) (2 * ki + 1)) (P.dyadicGrid (mi + 1) (2 * ki + 2))) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
      have hb_pos : 0 < P.b P.T := P.b_end_pos
      rw [P.haarTimeLp_of_ne_zero hi0]
      dsimp only [haarWaveletBlock]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
        hd.inter_eq, measureReal_empty, zero_smul,
        L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
        hd.symm.inter_eq, measureReal_empty, zero_smul,
        P.norm_sq_indicatorConstLp_Ioc_dyadicGrid (mi + 1) (2 * ki) hk1,
        P.norm_sq_indicatorConstLp_Ioc_dyadicGrid (mi + 1) (2 * ki + 1) hk2,
        Real.sq_sqrt (by positivity), pow_succ]
      have hb_ne : P.b P.T ≠ 0 := P.b_end_pos.ne'
      have h2_ne : (2 : ℝ) ^ mi ≠ 0 := by positivity
      field_simp
      ring
  · rw [ite_eq_right hji.ne', real_inner_comm]
    exact P.inner_haarTimeLp_of_lt hji

private lemma indicatorConstLp_smul {s : Set ℝ≥0} (hs : MeasurableSet s) (c : ℝ) :
    c • indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 hs (measure_ne_top _ _) (1 : ℝ) =
      indicatorConstLp 2 hs (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
      hs (measure_ne_top _ _) (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
      (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
      (hs := hs) (hμs := measure_ne_top _ _) (c := c)] with u h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  by_cases hu : u ∈ s <;> simp [hu]

private lemma indicatorConstLp_Ioc_add {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) +
      indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc b c)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) =
      indicatorConstLp 2 (s := Ioc a c) measurableSet_Ioc (measure_ne_top _ _) 1 := by
  apply Lp.ext
  have hunion : Ioc a b ∪ Ioc b c = Ioc a c := Ioc_union_Ioc_eq_Ioc hab hbc
  have hdisj : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
  filter_upwards [
    Lp.coeFn_add
      (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ))
      (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc b c)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
    with u h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, ← hunion, Set.indicator_union_of_disjoint hdisj]

private lemma indicatorConstLp_Ioc_sub {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a c)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) -
      indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) =
      indicatorConstLp 2 (s := Ioc b c) measurableSet_Ioc (measure_ne_top _ _) 1 :=
  (eq_sub_of_add_eq' (P.indicatorConstLp_Ioc_add hab hbc)).symm

private lemma indicatorConstLp_dyadic_mem_span (M : ℕ) :
    ∀ k < 2 ^ M,
      indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
        (s := Ioc (P.dyadicGrid M k) (P.dyadicGrid M (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) ∈
      Submodule.span ℝ (Set.range (fun j : Fin (2 ^ M) ↦ P.haarTimeLp j.1)) := by
  induction M with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have heq : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (P.dyadicGrid 0 0) (P.dyadicGrid 0 1))
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) =
        Real.sqrt (P.b P.T) • P.haarTimeLp 0 := by
      apply Lp.ext
      have h0 : P.dyadicGrid 0 0 = 0 := P.dyadicGrid_zero 0
      have h1 : P.dyadicGrid 0 1 = P.bEndNNReal := by
        simpa using P.dyadicGrid_two_pow 0
      have hhaar0 : P.haarTimeLp 0 =
          indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
            (measure_ne_top _ _) (Real.sqrt (P.b P.T))⁻¹ := by simp [haarTimeLp]
      rw [hhaar0]
      filter_upwards [
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
        Lp.coeFn_smul (Real.sqrt (P.b P.T))
          (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
            (measure_ne_top _ _) (Real.sqrt (P.b P.T))⁻¹),
        indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
          (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (Real.sqrt (P.b P.T))⁻¹)]
        with u hu1 hu2 hu3
      rw [hu2, Pi.smul_apply, smul_eq_mul, hu3, hu1, h0, h1]
      by_cases hu : u ∈ Ioc (0 : ℝ≥0) P.bEndNNReal
      · simp [hu, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr P.b_end_pos)]
      · simp [hu]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by norm_num⟩, rfl⟩)
  | succ M ih =>
    intro k hk
    set q := k / 2
    have hq : q < 2 ^ M := by rw [pow_succ] at hk; omega
    have hparent := ih q hq
    have hsub_mono : Submodule.span ℝ (Set.range (fun j : Fin (2 ^ M) ↦ P.haarTimeLp j.1)) ≤
        Submodule.span ℝ (Set.range (fun j : Fin (2 ^ (M + 1)) ↦ P.haarTimeLp j.1)) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))⟩, rfl⟩
    have hparent' := hsub_mono hparent
    set n := 2 ^ M + q
    have hn_lt : n < 2 ^ (M + 1) := by rw [pow_succ]; omega
    have hn_ne : n ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
    have hlog : Nat.log 2 n = M := by
      refine (Nat.log_eq_iff (Or.inr ⟨by norm_num, hn_ne⟩)).mpr ⟨?_, ?_⟩
      · omega
      · rw [pow_succ]; omega
    have hdiff : n - 2 ^ Nat.log 2 n = q := by rw [hlog]; omega
    have hhaar_mem : P.haarTimeLp n ∈
        Submodule.span ℝ (Set.range (fun j : Fin (2 ^ (M + 1)) ↦ P.haarTimeLp j.1)) :=
      Submodule.subset_span ⟨⟨n, hn_lt⟩, rfl⟩
    let iL := indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
      (s := Ioc (P.dyadicGrid (M + 1) (2 * q)) (P.dyadicGrid (M + 1) (2 * q + 1)))
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    let iR := indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
      (s := Ioc (P.dyadicGrid (M + 1) (2 * q + 1)) (P.dyadicGrid (M + 1) (2 * q + 2)))
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    have hsum_LR : iL + iR =
        indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (P.dyadicGrid M q) (P.dyadicGrid M (q + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
      have h01 : P.dyadicGrid (M + 1) (2 * q) ≤ P.dyadicGrid (M + 1) (2 * q + 1) :=
        P.dyadicGrid_mono _ (Nat.le_succ _)
      have h12 : P.dyadicGrid (M + 1) (2 * q + 1) ≤ P.dyadicGrid (M + 1) (2 * q + 2) :=
        P.dyadicGrid_mono _ (Nat.le_succ _)
      rw [← P.dyadicGrid_succ_two_mul M q, ← P.dyadicGrid_succ_two_mul M (q + 1),
        show 2 * (q + 1) = 2 * q + 2 by ring]
      exact P.indicatorConstLp_Ioc_add h01 h12
    set c := Real.sqrt ((2 : ℝ) ^ M / P.b P.T)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (pow_pos (by norm_num) M) P.b_end_pos)
    have hdiff_LR : c • (iL - iR) = P.haarTimeLp n := by
      rw [P.haarTimeLp_of_ne_zero hn_ne, hdiff, hlog, haarWaveletBlock, smul_sub]
      dsimp only [iL, iR, c]
      rw [P.indicatorConstLp_smul, P.indicatorConstLp_smul]
    have hdiff_mem : iL - iR ∈
        Submodule.span ℝ (Set.range (fun j : Fin (2 ^ (M + 1)) ↦ P.haarTimeLp j.1)) := by
      have : iL - iR = c⁻¹ • P.haarTimeLp n := by
        rw [← hdiff_LR, inv_smul_smul₀ hc_pos.ne']
      rw [this]
      exact Submodule.smul_mem _ _ hhaar_mem
    have hsum_mem : iL + iR ∈
        Submodule.span ℝ (Set.range (fun j : Fin (2 ^ (M + 1)) ↦ P.haarTimeLp j.1)) := by
      rw [hsum_LR]; exact hparent'
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hk_eq : k = 2 * q := by omega
      have hiL_eq : iL = ((1 / 2 : ℝ)) • ((iL + iR) + (iL - iR)) := by
        rw [add_add_sub_cancel, ← two_smul ℝ iL, smul_smul]; norm_num
      rw [hk_eq]
      change iL ∈ _
      rw [hiL_eq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hsum_mem hdiff_mem)
    · have hk_eq : k = 2 * q + 1 := by omega
      have hiR_eq : iR = ((1 / 2 : ℝ)) • ((iL + iR) - (iL - iR)) := by
        rw [add_sub_sub_cancel, ← two_smul ℝ iR, smul_smul]; norm_num
      rw [hk_eq]
      change iR ∈ _
      rw [hiR_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hsum_mem hdiff_mem)

private lemma dense_span_haarTimeLp :
    (Submodule.span ℝ (Set.range P.haarTimeLp)).topologicalClosure = ⊤ := by
  let cl := (Submodule.span ℝ (Set.range P.haarTimeLp)).topologicalClosure
  have hIoc0 (u : ℝ≥0) (hu : u ≤ P.bEndNNReal) :
      indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 u)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) ∈ cl := by
    have hb_pos : 0 < P.b P.T := P.b_end_pos
    change _ ∈ (Submodule.span ℝ (Set.range P.haarTimeLp)).topologicalClosure
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit]
    let K (M : ℕ) : ℕ := min (2 ^ M) (Nat.floor (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M))
    have hK_le (M : ℕ) : K M ≤ 2 ^ M := min_le_left _ _
    have hgrid_le (M : ℕ) : P.dyadicGrid M (K M) ≤ u := by
      rw [← NNReal.coe_le_coe, coe_dyadicGrid]
      have hfl : (K M : ℝ) ≤ ((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M := by
        have h1 : (K M : ℝ) ≤ (Nat.floor (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M) : ℝ) :=
          Nat.cast_le.mpr (min_le_right _ _)
        exact h1.trans (Nat.floor_le (by positivity))
      calc ((K M : ℝ) / (2 : ℝ) ^ M) * P.b P.T
          ≤ ((((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M) / (2 : ℝ) ^ M) * P.b P.T := by
            gcongr
        _ = (u : ℝ) := by
            have hb : P.b P.T ≠ 0 := hb_pos.ne'
            have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
            field_simp
    have hu_sub_grid (M : ℕ) : (u : ℝ) - (P.dyadicGrid M (K M) : ℝ) ≤ P.b P.T / (2 : ℝ) ^ M := by
      rw [coe_dyadicGrid]
      by_cases hcap : 2 ^ M ≤ Nat.floor (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M)
      · have hK_eq : K M = 2 ^ M := min_eq_left hcap
        rw [hK_eq, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity), one_mul]
        have hu_le : (u : ℝ) ≤ P.b P.T := by rw [← coe_bEndNNReal]; exact NNReal.coe_le_coe.mpr hu
        linarith [show (0 : ℝ) ≤ P.b P.T / (2 : ℝ) ^ M by positivity]
      · push Not at hcap
        have hK_eq : K M = Nat.floor (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M) := min_eq_right hcap.le
        rw [hK_eq]
        have hlt : ((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M <
            (Nat.floor (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M) : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        have hmul := mul_lt_mul_of_pos_right hlt (div_pos hb_pos h2)
        have h1 : (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M) * (P.b P.T / (2 : ℝ) ^ M) = (u : ℝ) := by
          have hb : P.b P.T ≠ 0 := hb_pos.ne'
          have h2' : (2 : ℝ) ^ M ≠ 0 := h2.ne'
          field_simp
        have h2'' : ((Nat.floor (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M) : ℝ) + 1) *
            (P.b P.T / (2 : ℝ) ^ M) =
            (Nat.floor (((u : ℝ) / P.b P.T) * (2 : ℝ) ^ M) : ℝ) / (2 : ℝ) ^ M * P.b P.T +
              P.b P.T / (2 : ℝ) ^ M := by ring
        linarith
    have hmem_span (M : ℕ) :
        indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 (P.dyadicGrid M (K M)))
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) ∈
          Submodule.span ℝ (Set.range P.haarTimeLp) := by
      have hsub : Submodule.span ℝ (Set.range (fun j : Fin (2 ^ M) ↦ P.haarTimeLp j.1)) ≤
          Submodule.span ℝ (Set.range P.haarTimeLp) :=
        Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩)
      suffices h_ind : ∀ r ≤ 2 ^ M,
          indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 (P.dyadicGrid M r))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) ∈
            Submodule.span ℝ (Set.range (fun j : Fin (2 ^ M) ↦ P.haarTimeLp j.1)) from
        hsub (h_ind (K M) (hK_le M))
      intro r hr
      induction r with
      | zero =>
        have hz : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
            (s := Ioc 0 (P.dyadicGrid M 0)) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 := by
          apply norm_eq_zero.mp
          simp [P.dyadicGrid_zero]
        rw [hz]; exact Submodule.zero_mem _
      | succ r ihr =>
        have heq : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
              (s := Ioc 0 (P.dyadicGrid M (r + 1))) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) =
            indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
              (s := Ioc 0 (P.dyadicGrid M r)) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) +
            indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
              (s := Ioc (P.dyadicGrid M r) (P.dyadicGrid M (r + 1)))
              measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) :=
          (P.indicatorConstLp_Ioc_add zero_le (P.dyadicGrid_mono M (Nat.le_succ r))).symm
        rw [heq]
        exact Submodule.add_mem _ (ihr (Nat.le_of_succ_le hr))
          (P.indicatorConstLp_dyadic_mem_span M r (Nat.lt_of_succ_le hr))
    refine ⟨fun M ↦ indicatorConstLp 2 (s := Ioc 0 (P.dyadicGrid M (K M)))
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ), fun M ↦ hmem_span M, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun M : ℕ ↦ Real.sqrt (P.b P.T / (2 : ℝ) ^ M))
      (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
      (by simpa only [Real.sqrt_zero] using
        ((tendsto_const_nhds (x := P.b P.T)).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).sqrt)
    have hdiff_eq : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc 0 (P.dyadicGrid M (K M))) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) -
        indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 u)
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) =
        -indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (P.dyadicGrid M (K M)) u) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
      rw [← P.indicatorConstLp_Ioc_sub zero_le (hgrid_le M), neg_sub]
    rw [hdiff_eq, norm_neg, Real.le_sqrt (norm_nonneg _) (by positivity),
      ← real_inner_self_eq_norm_sq,
      L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
      inter_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm,
      one_pow, one_mul, measureReal_def, timeMeasure_Ioc]
    simp only [min_eq_left, hu]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hgrid_le M)))]
    exact hu_sub_grid M
  have hIoc (a b : ℝ≥0) :
      indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) ∈ cl := by
    by_cases hab : a ≤ b
    · have heq : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a b)
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) =
          indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 (min b P.bEndNNReal))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) -
          indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 (min a P.bEndNNReal))
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
        apply Lp.ext
        have hae : ∀ᵐ x ∂timeMeasure P.bEndNNReal, x ∈ Ioc 0 P.bEndNNReal := by
          rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
        filter_upwards [
          indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          Lp.coeFn_sub
            (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 (min b P.bEndNNReal))
              measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ))
            (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc 0 (min a P.bEndNNReal))
              measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
          indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          hae] with x hx1 hx2 hx3 hx4 hx_mem
        rw [hx1, hx2, Pi.sub_apply, hx3, hx4]
        have hx0 : 0 < x := hx_mem.1
        have hxT : x ≤ P.bEndNNReal := hx_mem.2
        by_cases hxa : x ≤ a <;> by_cases hxb : x ≤ b
        · simp [mem_Ioc, hx0, hxT, hxa, hxb]
        · exact False.elim (not_lt.mpr (hxa.trans hab) (not_le.mp hxb))
        · simp [mem_Ioc, hx0, hxT, hxa, hxb]
        · simp [mem_Ioc, hx0, hxT, hxa, hxb]
      rw [heq]
      exact Submodule.sub_mem _ (hIoc0 _ (min_le_right _ _)) (hIoc0 _ (min_le_right _ _))
    · push Not at hab
      have hemp : Ioc a b = ∅ := Ioc_eq_empty_of_le hab.le
      have hz : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := Ioc a b)
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 := by
        apply Lp.ext
        filter_upwards [
          indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
            (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
          Lp.coeFn_zero ℝ 2 (timeMeasure P.bEndNNReal)] with x hx1 hx2
        rw [hx1, hx2, hemp, Set.indicator_empty, Pi.zero_apply]
      rw [hz]; exact Submodule.zero_mem _
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro s (rfl | ⟨a, b, rfl⟩)
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne; simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne; simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, m + 1, rfl⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        exact ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans (by exact_mod_cast Nat.le_succ m)⟩
  have hfin : ∀ s ∈ S, timeMeasure P.bEndNNReal s ≠ ∞ := fun s _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique
  rw [← hd]
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro g ⟨s, hs, rfl⟩
    rcases hs with rfl | ⟨a, b, rfl⟩
    · have hz : indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2 (s := {0})
          (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 := by
        apply norm_eq_zero.mp; simp [norm_indicatorConstLp, measureReal_def]
      rw [hz]; exact Submodule.zero_mem _
    · exact hIoc a b
  · exact Submodule.isClosed_topologicalClosure _

/-- Norm convergence of the dyadic Haar Fourier expansion in `Lp ℝ 2 (timeMeasure b(T))`. -/
theorem tendsto_haarTimeProj (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, ⟪f, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j)
      atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hmem : f ∈ (Submodule.span ℝ (Set.range P.haarTimeLp)).topologicalClosure := by
    rw [P.dense_span_haarTimeLp]; trivial
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
  change g ∈ Submodule.span ℝ (Set.range P.haarTimeLp) at hg_mem
  rw [Submodule.mem_span_set] at hg_mem
  obtain ⟨c_set, hc_supp, rfl⟩ := hg_mem
  choose idx hidx using fun x : c_set.support ↦ hc_supp x.2
  have hinj : Function.Injective idx := fun x y h ↦ Subtype.ext
    ((hidx x).symm.trans ((congrArg P.haarTimeLp h).trans (hidx y)))
  let c : ℕ →₀ ℝ := Finsupp.embDomain ⟨idx, hinj⟩ (c_set.subtypeDomain (· ∈ c_set.support))
  have hc_sum : c.sum (fun i a ↦ a • P.haarTimeLp i) = c_set.sum (fun x a ↦ a • x) := by
    rw [Finsupp.sum_embDomain]
    simp only [Function.Embedding.coeFn_mk, hidx, Finsupp.sum]
    symm
    refine Finset.sum_bij (fun x hx ↦ ⟨x, hx⟩)
      (fun x hx ↦ by simp [Finsupp.subtypeDomain_apply, Finsupp.mem_support_iff.mp hx])
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun y hy ↦ ⟨y.1, y.2, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hc_sum] at hg_dist
  let N₀ := c.support.sup id + 1
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsub_fin : c.support ⊆ Finset.range N := fun j hj ↦
    Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.le_sup (f := id) hj) (lt_of_lt_of_le (Nat.lt_succ_self _) hN))
  have hproj_g : (∑ j ∈ Finset.range N,
      ⟪c.sum (fun i a ↦ a • P.haarTimeLp i), P.haarTimeLp j⟫_ℝ • P.haarTimeLp j) =
      c.sum (fun i a ↦ a • P.haarTimeLp i) := by
    rw [Finsupp.sum]
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
    have horth := orthonormal_iff_ite.mp P.orthonormal_haarTimeLp
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [← Finset.sum_subset hsub_fin
      (fun j _ hj_not ↦ by simp [Finsupp.notMem_support_iff.mp hj_not])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : c j ≠ 0 := Finsupp.mem_support_iff.mp hj
    simp [hj_ne]
  have horth_rem : ∀ j ∈ Finset.range N,
      ⟪f - ∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i, P.haarTimeLp j⟫_ℝ = 0 := by
    intro j hj
    rw [inner_sub_left, sum_inner]
    have horth := orthonormal_iff_ite.mp P.orthonormal_haarTimeLp
    simp only [inner_smul_left, RCLike.conj_to_real, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hj, ↓reduceIte, sub_self]
  have horth_diff : ⟪f - ∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i,
      (∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i) -
        c.sum (fun i a ↦ a • P.haarTimeLp i)⟫_ℝ = 0 := by
    rw [← hproj_g, ← Finset.sum_sub_distrib]
    simp only [← sub_smul, inner_sum, inner_smul_right]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [horth_rem j hj, mul_zero]
  have hpyth : ‖f - c.sum (fun i a ↦ a • P.haarTimeLp i)‖ ^ 2 =
      ‖f - ∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i‖ ^ 2 +
      ‖(∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i) -
        c.sum (fun i a ↦ a • P.haarTimeLp i)‖ ^ 2 := by
    have hsum : (f - ∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i) +
        ((∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i) -
          c.sum (fun i a ↦ a • P.haarTimeLp i)) =
        f - c.sum (fun i a ↦ a • P.haarTimeLp i) := sub_add_sub_cancel _ _ _
    rw [← hsum, norm_add_sq_real, horth_diff, mul_zero, add_zero]
  have hle : ‖f - ∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i‖ ≤
      ‖f - c.sum (fun i a ↦ a • P.haarTimeLp i)‖ := by
    nlinarith [norm_nonneg (f - ∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i),
      norm_nonneg (f - c.sum (fun i a ↦ a • P.haarTimeLp i)),
      sq_nonneg ‖(∑ i ∈ Finset.range N, ⟪f, P.haarTimeLp i⟫_ℝ • P.haarTimeLp i) -
        c.sum (fun i a ↦ a • P.haarTimeLp i)‖]
  rw [dist_eq_norm] at hg_dist
  linarith [norm_sub_rev (∑ j ∈ Finset.range N, ⟪f, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j) f]

/-- Left endpoint `b⁻¹(2k / 2^{m+1} * b(T)) ∈ [0, T]` for `n = 2^m + k ≥ 1`. -/
noncomputable def haarLeftTime (n : ℕ) : P.TimeInterval :=
  let m := Nat.log 2 n
  let k := n - 2 ^ m
  if h : 2 * k ≤ 2 ^ (m + 1) then
    P.bInvTime (P.dyadicGrid_mem_Icc (m + 1) h)
  else P.zeroTime

/-- Midpoint `b⁻¹((2k+1) / 2^{m+1} * b(T)) ∈ [0, T]` for `n = 2^m + k ≥ 1`. -/
noncomputable def haarMidTime (n : ℕ) : P.TimeInterval :=
  let m := Nat.log 2 n
  let k := n - 2 ^ m
  if h : 2 * k + 1 ≤ 2 ^ (m + 1) then
    P.bInvTime (P.dyadicGrid_mem_Icc (m + 1) h)
  else P.endTime

/-- Right endpoint `b⁻¹((2k+2) / 2^{m+1} * b(T)) ∈ [0, T]` for `n = 2^m + k ≥ 1`. -/
noncomputable def haarRightTime (n : ℕ) : P.TimeInterval :=
  let m := Nat.log 2 n
  let k := n - 2 ^ m
  if h : 2 * k + 2 ≤ 2 ^ (m + 1) then
    P.bInvTime (P.dyadicGrid_mem_Icc (m + 1) h)
  else P.endTime

theorem haarTimeLp_zero_eq :
    P.haarTimeLp 0 =
      indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
        (measure_ne_top _ _) (Real.sqrt (P.b P.T))⁻¹ := by
  simp [haarTimeLp]

theorem haarTimeLp_ne_zero_eq {n : ℕ} (hn : n ≠ 0) :
    P.haarTimeLp n =
      let m := Nat.log 2 n
      let k := n - 2 ^ m
      let c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
      indicatorConstLp 2
          (s := Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) c -
        indicatorConstLp 2
          (s := Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)))
          measurableSet_Ioc (measure_ne_top _ _) c := by
  simp [haarTimeLp, hn]

theorem bNNReal_haarLeftTime {n : ℕ} (hn : n ≠ 0) :
    P.bNNReal (P.haarLeftTime n) =
      P.dyadicGrid (Nat.log 2 n + 1) (2 * (n - 2 ^ Nat.log 2 n)) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hk0 : 2 * (n - 2 ^ Nat.log 2 n) ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  ext
  simp only [haarLeftTime, hk0, ↓reduceDIte, P.coe_bNNReal, coe_bInvTime,
    P.b_bInv (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk0)]

theorem bNNReal_haarMidTime {n : ℕ} (hn : n ≠ 0) :
    P.bNNReal (P.haarMidTime n) =
      P.dyadicGrid (Nat.log 2 n + 1) (2 * (n - 2 ^ Nat.log 2 n) + 1) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hk1 : 2 * (n - 2 ^ Nat.log 2 n) + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  ext
  simp only [haarMidTime, hk1, ↓reduceDIte, P.coe_bNNReal, coe_bInvTime,
    P.b_bInv (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk1)]

theorem bNNReal_haarRightTime {n : ℕ} (hn : n ≠ 0) :
    P.bNNReal (P.haarRightTime n) =
      P.dyadicGrid (Nat.log 2 n + 1) (2 * (n - 2 ^ Nat.log 2 n) + 2) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hk2 : 2 * (n - 2 ^ Nat.log 2 n) + 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  ext
  simp only [haarRightTime, hk2, ↓reduceDIte, P.coe_bNNReal, coe_bInvTime,
    P.b_bInv (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk2)]

theorem haarLeftTime_le_haarMidTime {n : ℕ} (hn : n ≠ 0) :
    P.haarLeftTime n ≤ P.haarMidTime n := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hk0 : 2 * (n - 2 ^ Nat.log 2 n) ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  have hk1 : 2 * (n - 2 ^ Nat.log 2 n) + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  rw [← Subtype.coe_le_coe]
  have h1 := P.strictMonoOn_bInv.monotoneOn
    (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk0)
    (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk1)
    (NNReal.coe_le_coe.mpr (P.dyadicGrid_mono _ (Nat.le_succ _)))
  simpa only [haarLeftTime, haarMidTime, hk0, hk1, ↓reduceDIte, coe_bInvTime] using h1

theorem haarMidTime_le_haarRightTime {n : ℕ} (hn : n ≠ 0) :
    P.haarMidTime n ≤ P.haarRightTime n := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hk1 : 2 * (n - 2 ^ Nat.log 2 n) + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  have hk2 : 2 * (n - 2 ^ Nat.log 2 n) + 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  rw [← Subtype.coe_le_coe]
  have h1 := P.strictMonoOn_bInv.monotoneOn
    (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk1)
    (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk2)
    (NNReal.coe_le_coe.mpr (P.dyadicGrid_mono _ (Nat.le_succ _)))
  simpa only [haarMidTime, haarRightTime, hk1, hk2, ↓reduceDIte, coe_bInvTime] using h1

/-- BV piecewise-continuous derivative kernel `De_n` of the `n`-th dyadic Haar basis element. -/
noncomputable def haarKernel (n : ℕ) : ℝ → ℝ :=
  if n = 0 then
    fun _ ↦ (Real.sqrt (P.b P.T))⁻¹
  else
    let m := Nat.log 2 n
    let c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
    fun t ↦
      c * ((Icc (0 : ℝ) (P.haarMidTime n).1).indicator (fun _ ↦ (1 : ℝ)) t -
        (Icc (0 : ℝ) (P.haarLeftTime n).1).indicator (fun _ ↦ (1 : ℝ)) t) -
      c * ((Icc (0 : ℝ) (P.haarRightTime n).1).indicator (fun _ ↦ (1 : ℝ)) t -
        (Icc (0 : ℝ) (P.haarMidTime n).1).indicator (fun _ ↦ (1 : ℝ)) t)

/-- Subtraction closure of `IsPiecewiseContBVOn`. -/
theorem isPiecewiseContBVOn_sub {g₁ g₂ : ℝ → ℝ}
    (hg₁ : P.IsPiecewiseContBVOn g₁) (hg₂ : P.IsPiecewiseContBVOn g₂) :
    P.IsPiecewiseContBVOn (fun t ↦ g₁ t - g₂ t) := by
  have heq : (fun t ↦ g₁ t - g₂ t) = fun t ↦ g₁ t + (-1 : ℝ) * g₂ t := by ext t; ring
  rw [heq]
  exact P.isPiecewiseContBVOn_add hg₁ (P.isPiecewiseContBVOn_const_mul (-1) hg₂)

/-- Each `De_n` is of bounded variation and piecewise continuous on `[0, T]`. -/
theorem isPiecewiseContBVOn_haarKernel (n : ℕ) : P.IsPiecewiseContBVOn (P.haarKernel n) := by
  unfold haarKernel
  split_ifs with hn
  · exact P.isPiecewiseContBVOn_const _
  · exact P.isPiecewiseContBVOn_sub
      (P.isPiecewiseContBVOn_const_mul _
        (P.isPiecewiseContBVOn_sub
          (P.isPiecewiseContBVOn_indicator_Icc (P.haarMidTime n))
          (P.isPiecewiseContBVOn_indicator_Icc (P.haarLeftTime n))))
      (P.isPiecewiseContBVOn_const_mul _
        (P.isPiecewiseContBVOn_sub
          (P.isPiecewiseContBVOn_indicator_Icc (P.haarRightTime n))
          (P.isPiecewiseContBVOn_indicator_Icc (P.haarMidTime n))))

/-- `n`-th dyadic Haar basis element `e_n ∈ C^*_{a,b}[0, T]`. -/
noncomputable def haarStar (n : ℕ) : P.CameronMartinStar :=
  CameronMartinStar.ofKernel (P.haarKernel n) (P.isPiecewiseContBVOn_haarKernel n)

/-- `n`-th dyadic Haar basis element `e_n ∈ C'_{a,b}[0, T]`. -/
noncomputable def haarBasis (n : ℕ) : P.CameronMartinSpace :=
  (P.haarStar n).toCM

theorem haarBasis_zero :
    P.haarBasis 0 = (Real.sqrt (P.b P.T))⁻¹ • P.stepCM P.endTime := by
  ext t
  have hb_int : ∫ s in (0 : ℝ)..t.1, P.bDeriv s = P.b t.1 := by
    rw [P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) t.2 t.2.1, P.hb_zero, sub_zero]
  rw [haarBasis, (P.haarStar 0).eval_eq t, CameronMartinSpace.toPath_smul, PathSpace.eval_smul,
    P.eval_stepCM, P.coe_endTime, min_eq_left t.2.2, ← hb_int,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [haarStar, CameronMartinStar.dk_ofKernel, haarKernel]

theorem haarBasis_ne_zero {n : ℕ} (hn0 : n ≠ 0) :
    P.haarBasis n =
      Real.sqrt ((2 : ℝ) ^ Nat.log 2 n / P.b P.T) •
          (P.stepCM (P.haarMidTime n) - P.stepCM (P.haarLeftTime n)) -
        Real.sqrt ((2 : ℝ) ^ Nat.log 2 n / P.b P.T) •
          (P.stepCM (P.haarRightTime n) - P.stepCM (P.haarMidTime n)) := by
  ext t
  rw [haarBasis, (P.haarStar n).eval_eq t, CameronMartinSpace.toPath_sub, PathSpace.eval_sub,
    CameronMartinSpace.toPath_smul, PathSpace.eval_smul,
    CameronMartinSpace.toPath_smul, PathSpace.eval_smul,
    CameronMartinSpace.toPath_sub, PathSpace.eval_sub,
    CameronMartinSpace.toPath_sub, PathSpace.eval_sub]
  have hstep_int (τ : P.TimeInterval) :
      PathSpace.eval t (P.stepCM τ).toPath =
        ∫ s in (0 : ℝ)..t.1,
          (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s := by
    rw [P.eval_stepCM τ t]
    have hint_all : IntegrableOn
        (fun s ↦ (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s)
        (Icc 0 P.T) volume :=
      P.integrableOn_mul_bDeriv_of_isMemL2ab
        (P.isMemL2ab_of_isPiecewiseContBVOn (P.isPiecewiseContBVOn_indicator_Icc τ))
    rcases le_total t.1 τ.1 with htτ | hτt
    · rw [min_eq_left htτ]
      have hcongr : (∫ s in (0 : ℝ)..t.1,
          (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) =
          ∫ s in (0 : ℝ)..t.1, P.bDeriv s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le t.2.1] at hs
        simp [Set.mem_Icc.mpr ⟨hs.1, hs.2.trans htτ⟩]
      rw [hcongr, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) t.2 t.2.1, P.hb_zero, sub_zero]
    · rw [min_eq_right hτt, ← intervalIntegral.integral_add_adjacent_intervals
          (b := τ.1) (c := t.1)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le τ.2.1).mpr
            (hint_all.mono_set (Icc_subset_Icc_right τ.2.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hτt).mpr
            (hint_all.mono_set (Icc_subset_Icc τ.2.1 t.2.2)))]
      have h1 : (∫ s in (0 : ℝ)..τ.1,
          (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) = P.b τ.1 := by
        have hcongr : (∫ s in (0 : ℝ)..τ.1,
            (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) =
            ∫ s in (0 : ℝ)..τ.1, P.bDeriv s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le τ.2.1] at hs
          simp [hs]
        rw [hcongr, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) τ.2 τ.2.1, P.hb_zero, sub_zero]
      have h2 : (∫ s in τ.1..t.1,
          (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) = 0 := by
        rw [intervalIntegral.integral_of_le hτt]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hnot : s ∉ Icc (0 : ℝ) τ.1 := fun h ↦ not_lt.mpr h.2 hs.1
        simp [hnot]
      rw [h1, h2, add_zero]
  rw [hstep_int, hstep_int, hstep_int, ← intervalIntegral.integral_sub,
    ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [haarStar, CameronMartinStar.dk_ofKernel, haarKernel, hn0]
    ring
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
        (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set (Icc_subset_Icc_right t.2.2))).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
          (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set
            (Icc_subset_Icc_right t.2.2))) |>.const_mul _
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
        (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set (Icc_subset_Icc_right t.2.2))).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
          (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set
            (Icc_subset_Icc_right t.2.2))) |>.const_mul _
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
        (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set (Icc_subset_Icc_right t.2.2))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
        (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set (Icc_subset_Icc_right t.2.2))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
        (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set (Icc_subset_Icc_right t.2.2))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((P.integrableOn_mul_bDeriv_of_isMemL2ab (P.isMemL2ab_of_isPiecewiseContBVOn
        (P.isPiecewiseContBVOn_indicator_Icc _))).mono_set (Icc_subset_Icc_right t.2.2))

/-- `toTimeLp` maps the `n`-th dyadic Haar basis element `e_n` to `haarTimeLp P n`. -/
theorem toTimeLp_haarBasis (n : ℕ) : P.toTimeLp (P.haarBasis n) = P.haarTimeLp n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hcm : P.haarBasis 0 = (Real.sqrt (P.b P.T))⁻¹ • P.stepCM P.endTime := by
      ext t
      have hb_int : ∫ s in (0 : ℝ)..t.1, P.bDeriv s = P.b t.1 := by
        rw [P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) t.2 t.2.1, P.hb_zero, sub_zero]
      rw [haarBasis, (P.haarStar 0).eval_eq t, CameronMartinSpace.toPath_smul, PathSpace.eval_smul,
        P.eval_stepCM, P.coe_endTime, min_eq_left t.2.2, ← hb_int,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [haarStar, CameronMartinStar.dk_ofKernel, haarKernel]
    rw [hcm, P.toTimeLp_smul, P.toTimeLp_stepCM]
    apply Lp.ext
    have hhaar0 : P.haarTimeLp 0 =
        indicatorConstLp 2 (s := Ioc (0 : ℝ≥0) P.bEndNNReal) measurableSet_Ioc
          (measure_ne_top _ _) (Real.sqrt (P.b P.T))⁻¹ := by simp [haarTimeLp]
    rw [hhaar0]
    filter_upwards [
      Lp.coeFn_smul (Real.sqrt (P.b P.T))⁻¹
        (indicatorConstLp (μ := timeMeasure P.bEndNNReal) 2
          (s := Ioc (0 : ℝ≥0) (P.bNNReal P.endTime)) measurableSet_Ioc
          (measure_ne_top _ _) (1 : ℝ)),
      indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (μ := timeMeasure P.bEndNNReal) (p := 2)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (Real.sqrt (P.b P.T))⁻¹)]
      with u h1 h2 h3
    have hb_eq : P.bNNReal P.endTime = P.bEndNNReal := by ext; simp
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, hb_eq]
    by_cases hu : u ∈ Ioc (0 : ℝ≥0) P.bEndNNReal <;> simp [hu]
  · let m := Nat.log 2 n
    let k := n - 2 ^ m
    have hk : k < 2 ^ m := by
      have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hge : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
      rw [pow_succ] at hlt; omega
    have hk0 : 2 * k ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hk1 : 2 * k + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hk2 : 2 * k + 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    set c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
    have hcm : P.haarBasis n =
        c • (P.stepCM (P.haarMidTime n) - P.stepCM (P.haarLeftTime n)) -
          c • (P.stepCM (P.haarRightTime n) - P.stepCM (P.haarMidTime n)) := by
      ext t
      rw [haarBasis, (P.haarStar n).eval_eq t, CameronMartinSpace.toPath_sub, PathSpace.eval_sub,
        CameronMartinSpace.toPath_smul, PathSpace.eval_smul,
        CameronMartinSpace.toPath_smul, PathSpace.eval_smul,
        CameronMartinSpace.toPath_sub, PathSpace.eval_sub,
        CameronMartinSpace.toPath_sub, PathSpace.eval_sub]
      have hstep_int (τ : P.TimeInterval) :
          PathSpace.eval t (P.stepCM τ).toPath =
            ∫ s in (0 : ℝ)..t.1,
              (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s := by
        rw [P.eval_stepCM τ t]
        have hint_all : IntegrableOn
            (fun s ↦ (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s)
            (Icc 0 P.T) volume :=
          P.integrableOn_mul_bDeriv_of_isMemL2ab
            (P.isMemL2ab_of_isPiecewiseContBVOn (P.isPiecewiseContBVOn_indicator_Icc τ))
        rcases le_total t.1 τ.1 with htτ | hτt
        · rw [min_eq_left htτ]
          have hcongr : (∫ s in (0 : ℝ)..t.1,
              (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) =
              ∫ s in (0 : ℝ)..t.1, P.bDeriv s := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le t.2.1] at hs
            simp [Set.mem_Icc.mpr ⟨hs.1, hs.2.trans htτ⟩]
          rw [hcongr, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) t.2 t.2.1, P.hb_zero, sub_zero]
        · rw [min_eq_right hτt, ← intervalIntegral.integral_add_adjacent_intervals
              (b := τ.1) (c := t.1)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le τ.2.1).mpr
                (hint_all.mono_set (Icc_subset_Icc_right τ.2.2)))
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hτt).mpr
                (hint_all.mono_set (Icc_subset_Icc τ.2.1 t.2.2)))]
          have h1 : (∫ s in (0 : ℝ)..τ.1,
              (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) = P.b τ.1 := by
            have hcongr : (∫ s in (0 : ℝ)..τ.1,
                (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) =
                ∫ s in (0 : ℝ)..τ.1, P.bDeriv s := by
              refine intervalIntegral.integral_congr fun s hs ↦ ?_
              rw [uIcc_of_le τ.2.1] at hs
              simp [hs]
            rw [hcongr, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) τ.2 τ.2.1, P.hb_zero, sub_zero]
          have h2 : (∫ s in τ.1..t.1,
              (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) = 0 := by
            rw [intervalIntegral.integral_of_le hτt]
            refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
            have hnot : s ∉ Icc (0 : ℝ) τ.1 := fun h ↦ not_lt.mpr h.2 hs.1
            simp [hnot]
          rw [h1, h2, add_zero]
      rw [hstep_int (P.haarMidTime n), hstep_int (P.haarLeftTime n), hstep_int (P.haarRightTime n)]
      have hint (τ : P.TimeInterval) : IntervalIntegrable
          (fun s ↦ (Icc (0 : ℝ) τ.1).indicator (fun _ ↦ (1 : ℝ)) s * P.bDeriv s) volume 0 t.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
          ((P.integrableOn_mul_bDeriv_of_isMemL2ab
            (P.isMemL2ab_of_isPiecewiseContBVOn (P.isPiecewiseContBVOn_indicator_Icc τ))).mono_set
            (Icc_subset_Icc_right t.2.2))
      rw [← intervalIntegral.integral_sub (hint _) (hint _),
        ← intervalIntegral.integral_sub (hint _) (hint _),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hint _).sub (hint _) |>.const_mul _)
          ((hint _).sub (hint _) |>.const_mul _)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [haarStar, CameronMartinStar.dk_ofKernel, haarKernel, hn0, ↓reduceIte, m, c]
      ring
    have hb_left : P.bNNReal (P.haarLeftTime n) = P.dyadicGrid (m + 1) (2 * k) := by
      ext
      simp only [haarLeftTime, m, k, hk0, ↓reduceDIte, P.coe_bNNReal, coe_bInvTime,
        P.b_bInv (P.dyadicGrid_mem_Icc (m + 1) hk0)]
    have hb_mid : P.bNNReal (P.haarMidTime n) = P.dyadicGrid (m + 1) (2 * k + 1) := by
      ext
      simp only [haarMidTime, m, k, hk1, ↓reduceDIte, P.coe_bNNReal, coe_bInvTime,
        P.b_bInv (P.dyadicGrid_mem_Icc (m + 1) hk1)]
    have hb_right : P.bNNReal (P.haarRightTime n) = P.dyadicGrid (m + 1) (2 * k + 2) := by
      ext
      simp only [haarRightTime, m, k, hk2, ↓reduceDIte, P.coe_bNNReal, coe_bInvTime,
        P.b_bInv (P.dyadicGrid_mem_Icc (m + 1) hk2)]
    rw [hcm, P.toTimeLp_sub, P.toTimeLp_smul, P.toTimeLp_smul,
      P.toTimeLp_sub, P.toTimeLp_sub, P.toTimeLp_stepCM, P.toTimeLp_stepCM, P.toTimeLp_stepCM,
      hb_left, hb_mid, hb_right, P.haarTimeLp_of_ne_zero hn0]
    dsimp only [m, k, c, haarWaveletBlock]
    set d0 := P.dyadicGrid (Nat.log 2 n + 1) (2 * (n - 2 ^ Nat.log 2 n))
    set d1 := P.dyadicGrid (Nat.log 2 n + 1) (2 * (n - 2 ^ Nat.log 2 n) + 1)
    set d2 := P.dyadicGrid (Nat.log 2 n + 1) (2 * (n - 2 ^ Nat.log 2 n) + 2)
    set c' := Real.sqrt ((2 : ℝ) ^ Nat.log 2 n / P.b P.T)
    have h01 : d0 ≤ d1 := P.dyadicGrid_mono _ (Nat.le_succ _)
    have h12 : d1 ≤ d2 := P.dyadicGrid_mono _ (Nat.le_succ _)
    rw [P.indicatorConstLp_Ioc_sub zero_le h01, P.indicatorConstLp_Ioc_sub zero_le h12,
      P.indicatorConstLp_smul, P.indicatorConstLp_smul]

/-- Orthonormality `(e_i, e_j)_{C'_{a,b}} = δ_{ij}` of the dyadic Haar basis
(`main.tex` lines 346--348). -/
theorem cameronMartinInner_haarBasis (i j : ℕ) :
    P.cameronMartinInner (P.haarBasis i) (P.haarBasis j) = if i = j then 1 else 0 := by
  rw [← P.inner_toTimeLp, P.toTimeLp_haarBasis, P.toTimeLp_haarBasis,
    orthonormal_iff_ite.mp P.orthonormal_haarTimeLp i j]

/-- Complete orthonormal expansion `∑_{j=0}^{N-1} (w, e_j)_{C'_{a,b}} e_j → w` in `C'_{a,b}[0, T]`
(`main.tex` lines 346--348). -/
theorem tendsto_haarBasis_proj (w : P.CameronMartinSpace) :
    Tendsto
      (fun N ↦ P.cameronMartinNormSq
        (w - ∑ j ∈ Finset.range N, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j))
      atTop (𝓝 0) := by
  have ht := P.tendsto_haarTimeProj (P.toTimeLp w)
  have hnorm : Tendsto (fun N ↦
      ‖P.toTimeLp w - ∑ j ∈ Finset.range N, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ‖P.toTimeLp w - P.toTimeLp w‖ ^ 2 := by simp
    rw [h0]
    exact ((continuous_norm.pow 2).tendsto _).comp (tendsto_const_nhds.sub ht)
  refine hnorm.congr fun N ↦ ?_
  rw [← P.norm_sq_toTimeLp, P.toTimeLp_sub]
  congr 2
  have hsum_eq :
      P.toTimeLp (∑ j ∈ Finset.range N, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j) =
      ∑ j ∈ Finset.range N, ⟪P.toTimeLp w, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
        ext t; simp
      rw [hz, P.toTimeLp_smul, zero_smul]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, P.toTimeLp_add, ih,
        P.toTimeLp_smul, P.toTimeLp_haarBasis, ← P.toTimeLp_haarBasis N, P.inner_toTimeLp]
  rw [hsum_eq]

end GBMPParams

end Papers.arxiv_2104_06542
