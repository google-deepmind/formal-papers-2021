module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Baccelli, B. Liu, L. Decreusefond, R.
   Song, "A User Centric Blockage Model for Wireless Networks", arXiv:2111.10815 (v2),
   https://arxiv.org/abs/2111.10815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10815.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# UE Beamforming and Joint Sector Interference Laplace Transforms

Formalizes Sections V.B–V.C of Baccelli–Liu–Decreusefond–Song (`arXiv:2111.10815v2`): dyadic
sector-group Laplace transforms `H_{k-n}`, joint Laplace transforms `ℒ_{k-n}` across `2^k` beam
sectors, single-beam marginal invariance, and compound-Poisson product-space interference
realization.

## Main declarations

- `Papers.arxiv_2111_10815.sectorGroupLaplace`,
  `Papers.arxiv_2111_10815.sectorGroupLaplace_one`,
  `Papers.arxiv_2111_10815.jointSectorLaplace`,
  `Papers.arxiv_2111_10815.jointSectorLaplace_zero`,
  `Papers.arxiv_2111_10815.jointSectorLaplace_stage_one`,
  `Papers.arxiv_2111_10815.singleBeamGroupLaplace`,
  `Papers.arxiv_2111_10815.jointSectorLaplace_single`: dyadic sector-group Laplace recursion
  `H_{k-n}`, joint sector Laplace transform `ℒ_{k-n}`, and single-beam marginal invariance
  (Eqs. (15)–(24)).
- `Papers.arxiv_2111_10815.boxLaw`, `Papers.arxiv_2111_10815.integral_exp_neg_boxLaw`,
  `Papers.arxiv_2111_10815.CascadeSample`, `Papers.arxiv_2111_10815.cascadeProbMeasure`,
  `Papers.arxiv_2111_10815.sectorInterference`,
  `Papers.arxiv_2111_10815.sectorGroupLaplace_eq_integral_block`,
  `Papers.arxiv_2111_10815.jointSectorLaplace_eq_integral_sectorInterference`: genuine product
  probability space for multi-beam sector interference and exact Laplace transform identity.

## Source correspondence

- `cas_model_final_V6.tex`:
  - Section V.B–V.C, `\label{sec:fueq}`, `\label{Mn}`, Eqs. (15)–(24) (lines 658–842):
    `sectorGroupLaplace`, `sectorGroupLaplace_one`, `jointSectorLaplace`,
    `jointSectorLaplace_zero`, `jointSectorLaplace_one_step`, `jointSectorLaplace_stage_one`,
    `singleBeamGroupLaplace`, `sectorGroupLaplace_single`, `jointSectorLaplace_single`, `boxLaw`,
    `integral_exp_neg_boxLaw`, `CascadeSample`, `cascadeProbMeasure`, `sectorInterference`,
    `sectorGroupLaplace_eq_integral_block`, `jointSectorLaplace_eq_integral_sectorInterference`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_10815

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-- Clamp a real probability parameter `p` into `unitInterval`. -/
def clampUnit (p : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one p

private lemma clampUnit_coe {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((clampUnit p : unitInterval) : ℝ) = p := by
  simp [clampUnit, Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩]

/-! ### Dyadic Sector Group Functions and Joint Sector Laplace Transform -/

/-- Left half `t ↦ (t_0, ..., t_{2^n - 1})` of a vector of length `2^(n+1)`. -/
def leftHalf {n : ℕ} (t : Fin (2 ^ (n + 1)) → ℝ) : Fin (2 ^ n) → ℝ :=
  fun i ↦ t ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))⟩

theorem leftHalf_def {n : ℕ} (t : Fin (2 ^ (n + 1)) → ℝ) :
    leftHalf t = fun i ↦
      t ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))⟩ := by
  rfl

@[simp]
theorem leftHalf_apply {n : ℕ} (t : Fin (2 ^ (n + 1)) → ℝ) (i : Fin (2 ^ n)) :
    leftHalf t i =
      t ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))⟩ := by
  rfl

/-- Right half `t ↦ (t_{2^n}, ..., t_{2^(n+1) - 1})` of a vector of length `2^(n+1)`. -/
def rightHalf {n : ℕ} (t : Fin (2 ^ (n + 1)) → ℝ) : Fin (2 ^ n) → ℝ :=
  fun i ↦ t ⟨2 ^ n + i.1, by have := i.2; rw [pow_succ']; omega⟩

theorem rightHalf_def {n : ℕ} (t : Fin (2 ^ (n + 1)) → ℝ) :
    rightHalf t = fun i ↦ t ⟨2 ^ n + i.1, by have := i.2; rw [pow_succ']; omega⟩ := by
  rfl

@[simp]
theorem rightHalf_apply {n : ℕ} (t : Fin (2 ^ (n + 1)) → ℝ) (i : Fin (2 ^ n)) :
    rightHalf t i = t ⟨2 ^ n + i.1, by have := i.2; rw [pow_succ']; omega⟩ := by
  rfl

private def halfEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ']; omega))

private lemma prod_fin_pow_succ {M : Type*} [CommMonoid M] (n : ℕ) (f : Fin (2 ^ (n + 1)) → M) :
    ∏ i : Fin (2 ^ (n + 1)), f i =
      (∏ i : Fin (2 ^ n), f ⟨i.1, Nat.lt_of_lt_of_le i.2
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))⟩) *
      ∏ i : Fin (2 ^ n), f ⟨2 ^ n + i.1, by have := i.2; rw [pow_succ']; omega⟩ := by
  rw [← Fintype.prod_equiv (halfEquiv n) (fun x ↦ f (halfEquiv n x)) f fun _ ↦ rfl,
    Fintype.prod_sum_type]; rfl

private lemma sum_fin_pow_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 ^ (n + 1)) → M) :
    ∑ i : Fin (2 ^ (n + 1)), f i =
      (∑ i : Fin (2 ^ n), f ⟨i.1, Nat.lt_of_lt_of_le i.2
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))⟩) +
      ∑ i : Fin (2 ^ n), f ⟨2 ^ n + i.1, by have := i.2; rw [pow_succ']; omega⟩ := by
  rw [← Fintype.sum_equiv (halfEquiv n) (fun x ↦ f (halfEquiv n x)) f fun _ ↦ rfl,
    Fintype.sum_sum_type]; rfl

private lemma leftHalf_single_lt {n : ℕ} {i : Fin (2 ^ (n + 1))} (hi : i.1 < 2 ^ n) (x : ℝ) :
    leftHalf (Pi.single i x) = Pi.single ⟨i.1, hi⟩ x := by
  ext j; simp [Pi.single_apply, Fin.ext_iff]

private lemma rightHalf_single_lt {n : ℕ} {i : Fin (2 ^ (n + 1))} (hi : i.1 < 2 ^ n) (x : ℝ) :
    rightHalf (Pi.single i x) = 0 := by
  ext j; simp only [rightHalf_apply, Pi.single_apply, Pi.zero_apply]
  rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

private lemma leftHalf_single_ge {n : ℕ} {i : Fin (2 ^ (n + 1))} (hi : 2 ^ n ≤ i.1) (x : ℝ) :
    leftHalf (Pi.single i x) = 0 := by
  ext j; simp only [leftHalf_apply, Pi.single_apply, Pi.zero_apply]
  rw [ite_eq_right (fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; have := j.2; omega)]

private lemma rightHalf_single_ge {n : ℕ} {i : Fin (2 ^ (n + 1))} (hi : 2 ^ n ≤ i.1) (x : ℝ) :
    rightHalf (Pi.single i x) = Pi.single ⟨i.1 - 2 ^ n, by
      calc i.1 - 2 ^ n < 2 ^ (n + 1) - 2 ^ n := Nat.sub_lt_sub_right hi i.2
        _ = 2 ^ n := by rw [pow_succ']; omega⟩ x := by
  ext j; simp only [rightHalf_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]

/-- Dyadic sector-group joint Laplace transform `H_{k-n}` of `2^n` variables (Eqs. (16), (22)–(24)).
-/
def sectorGroupLaplace (p K lam V : ℝ) (hBase : ℝ → ℝ) :
    (n : ℕ) → (Fin (2 ^ n) → ℝ) → ℝ
  | 0, s => hBase (s ⟨0, Nat.two_pow_pos 0⟩)
  | n + 1, t =>
    (p * sectorGroupLaplace p K lam V hBase n (K • leftHalf t) *
          sectorGroupLaplace p K lam V hBase n (K • rightHalf t) +
      (1 - p) * sectorGroupLaplace p K lam V hBase n (leftHalf t) *
          sectorGroupLaplace p K lam V hBase n (rightHalf t)) *
      ∏ i : Fin (2 ^ (n + 1)), boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) (t i)

@[simp]
theorem sectorGroupLaplace_zero (p K lam V : ℝ) (hBase : ℝ → ℝ) (s : Fin (2 ^ 0) → ℝ) :
    sectorGroupLaplace p K lam V hBase 0 s = hBase (s ⟨0, Nat.two_pow_pos 0⟩) := by
  rfl

@[simp]
theorem sectorGroupLaplace_succ (p K lam V : ℝ) (hBase : ℝ → ℝ) (n : ℕ)
    (t : Fin (2 ^ (n + 1)) → ℝ) :
    sectorGroupLaplace p K lam V hBase (n + 1) t =
      (p * sectorGroupLaplace p K lam V hBase n (K • leftHalf t) *
            sectorGroupLaplace p K lam V hBase n (K • rightHalf t) +
        (1 - p) * sectorGroupLaplace p K lam V hBase n (leftHalf t) *
            sectorGroupLaplace p K lam V hBase n (rightHalf t)) *
        ∏ i : Fin (2 ^ (n + 1)), boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) (t i) := by
  rfl

/-- Two-variable specialization `H_{k-1}(s, t)` (Eq. (23)). -/
theorem sectorGroupLaplace_one (p K lam V : ℝ) (hBase : ℝ → ℝ) (s t : ℝ) :
    sectorGroupLaplace p K lam V hBase 1 (fun i ↦ if i.1 = 0 then s else t) =
      (p * hBase (K * s) * hBase (K * t) + (1 - p) * hBase s * hBase t) *
        boxLaplace lam (V / 2) s * boxLaplace lam (V / 2) t := by
  rw [sectorGroupLaplace_succ, prod_fin_pow_succ 0]
  simp only [sectorGroupLaplace_zero, Pi.smul_apply, smul_eq_mul, leftHalf_apply, rightHalf_apply,
    ↓reduceIte, pow_zero, add_zero, one_ne_zero]
  norm_num; ring

theorem sectorGroupLaplace_zero_vec {p K lam V : ℝ} {hBase : ℝ → ℝ} (h0 : hBase 0 = 1) (n : ℕ) :
    sectorGroupLaplace p K lam V hBase n 0 = 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hl : leftHalf (0 : Fin (2 ^ (n + 1)) → ℝ) = 0 := rfl
    have hr : rightHalf (0 : Fin (2 ^ (n + 1)) → ℝ) = 0 := rfl
    rw [sectorGroupLaplace_succ, hl, hr, smul_zero, ih]
    simp only [Pi.zero_apply, boxLaplace_zero, Finset.prod_const_one]; ring

/-- Index map embedding the `i`-th coordinate of the `j`-th size-`2^n` block into `Fin (2^k)`. -/
def sliceIdx (k n : ℕ) (hn : n ≤ k) (j : Fin (2 ^ (k - n))) (i : Fin (2 ^ n)) : Fin (2 ^ k) :=
  ⟨2 ^ n * j.1 + i.1, calc
    2 ^ n * j.1 + i.1 < 2 ^ n * j.1 + 2 ^ n := Nat.add_lt_add_left i.2 _
    _ = 2 ^ n * (j.1 + 1) := by ring
    _ ≤ 2 ^ n * 2 ^ (k - n) := Nat.mul_le_mul_left _ j.2
    _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hn]⟩

/-- Slice of a `2^k`-beam vector `s` onto the `j`-th dyadic group of size `2^n` (`n ≤ k`). -/
def sectorSlice (k n : ℕ) (hn : n ≤ k) (s : Fin (2 ^ k) → ℝ)
    (j : Fin (2 ^ (k - n))) : Fin (2 ^ n) → ℝ :=
  fun i ↦ s (sliceIdx k n hn j i)

theorem sectorSlice_def (k n : ℕ) (hn : n ≤ k) (s : Fin (2 ^ k) → ℝ) (j : Fin (2 ^ (k - n))) :
    sectorSlice k n hn s j = fun i ↦ s (sliceIdx k n hn j i) := by
  rfl

@[simp]
theorem sectorSlice_apply (k n : ℕ) (hn : n ≤ k) (s : Fin (2 ^ k) → ℝ)
    (j : Fin (2 ^ (k - n))) (i : Fin (2 ^ n)) :
    sectorSlice k n hn s j i = s (sliceIdx k n hn j i) := by
  rfl

/-- Joint Laplace transform `ℒ_{k-n}(s_1, ..., s_{2^k})` at stage `k - n` (`n ≤ k`, Eqs. (19)–(21)).
-/
def jointSectorLaplace (p K lam V : ℝ) (hBase : ℝ → ℝ) (k n : ℕ) (hn : n ≤ k)
    (s : Fin (2 ^ k) → ℝ) : ℝ :=
  ∏ j : Fin (2 ^ (k - n)), sectorGroupLaplace p K lam V hBase n (sectorSlice k n hn s j)

theorem jointSectorLaplace_def (p K lam V : ℝ) (hBase : ℝ → ℝ) (k n : ℕ) (hn : n ≤ k)
    (s : Fin (2 ^ k) → ℝ) :
    jointSectorLaplace p K lam V hBase k n hn s =
      ∏ j : Fin (2 ^ (k - n)), sectorGroupLaplace p K lam V hBase n (sectorSlice k n hn s j) := by
  rfl

/-- Stage-`k` joint Laplace transform `ℒ_k(s) = ∏_l H_k(s_l)` (Eq. (19a)). -/
theorem jointSectorLaplace_zero (p K lam V : ℝ) (hBase : ℝ → ℝ) (k : ℕ) (s : Fin (2 ^ k) → ℝ) :
    jointSectorLaplace p K lam V hBase k 0 (Nat.zero_le k) s = ∏ l : Fin (2 ^ k), hBase (s l) := by
  rw [jointSectorLaplace_def]
  refine Fintype.prod_equiv (finCongr (by simp)) _ (fun l ↦ hBase (s l)) fun j ↦ ?_
  simp only [sectorGroupLaplace_zero, sectorSlice_apply, sliceIdx, pow_zero, one_mul]; rfl

/-- Stage-`(k-1)` joint Laplace transform `ℒ_{k-1}(s) = ∏_j H_{k-1}(s_{2j}, s_{2j+1})`
(Eq. (19b)). -/
theorem jointSectorLaplace_one_step (p K lam V : ℝ) (hBase : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin (2 ^ k) → ℝ) :
    jointSectorLaplace p K lam V hBase k 1 hk s =
      ∏ j : Fin (2 ^ (k - 1)),
        sectorGroupLaplace p K lam V hBase 1 (sectorSlice k 1 hk s j) := by
  rfl

/-- Stage-`1` joint Laplace transform `ℒ_1(s) = H_1(s_left) * H_1(s_right)` (Eq. (21)). -/
theorem jointSectorLaplace_stage_one (p K lam V : ℝ) (hBase : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin (2 ^ k) → ℝ) :
    jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1) s =
      sectorGroupLaplace p K lam V hBase (k - 1)
          (fun i : Fin (2 ^ (k - 1)) ↦ s ⟨i.1, Nat.lt_of_lt_of_le i.2
            (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))⟩) *
        sectorGroupLaplace p K lam V hBase (k - 1)
          (fun i : Fin (2 ^ (k - 1)) ↦ s ⟨2 ^ (k - 1) + i.1, by
            have := i.2; have hk' : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
              rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk]
            omega⟩) := by
  rw [jointSectorLaplace_def]
  let e : Fin (2 ^ (k - (k - 1))) ≃ Fin 2 :=
    finCongr (by rw [show k - (k - 1) = 1 by omega, pow_one])
  calc ∏ j : Fin (2 ^ (k - (k - 1))),
        sectorGroupLaplace p K lam V hBase (k - 1) (sectorSlice k (k - 1) (Nat.sub_le k 1) s j)
      = ∏ j : Fin 2, sectorGroupLaplace p K lam V hBase (k - 1)
          (fun i : Fin (2 ^ (k - 1)) ↦ s ⟨2 ^ (k - 1) * j.1 + i.1, by
            have hi := i.2; have hj := j.2
            have hk' : 2 ^ (k - 1) * 2 = 2 ^ k := by
              rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hk]
            nlinarith⟩) :=
        Fintype.prod_equiv e _ _ fun j ↦ by congr 1
    _ = _ := by
        rw [Fin.prod_univ_two]; congr 1 <;> (congr 1; ext i; simp)

/-- Single-beam marginal recursion `x ↦ H_{k-n}(x, 0, ..., 0)`. -/
def singleBeamGroupLaplace (p K lam V : ℝ) (hBase : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => hBase x
  | n + 1, x =>
    (p * singleBeamGroupLaplace p K lam V hBase n (K * x) +
      (1 - p) * singleBeamGroupLaplace p K lam V hBase n x) *
      boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) x

@[simp]
theorem singleBeamGroupLaplace_zero (p K lam V : ℝ) (hBase : ℝ → ℝ) (x : ℝ) :
    singleBeamGroupLaplace p K lam V hBase 0 x = hBase x := by
  rfl

@[simp]
theorem singleBeamGroupLaplace_succ (p K lam V : ℝ) (hBase : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    singleBeamGroupLaplace p K lam V hBase (n + 1) x =
      (p * singleBeamGroupLaplace p K lam V hBase n (K * x) +
        (1 - p) * singleBeamGroupLaplace p K lam V hBase n x) *
        boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) x := by
  rfl

theorem singleBeamGroupLaplace_pos {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hBase_pos : ∀ x, 0 ≤ x → 0 < hBase x)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < singleBeamGroupLaplace p K lam V hBase n x := by
  induction n generalizing x with
  | zero => exact hBase_pos x hx
  | succ n ih =>
    rw [singleBeamGroupLaplace_succ]
    refine mul_pos ?_ (boxLaplace_pos _ _ _)
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simpa using ih hx
    · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos (ih (mul_nonneg hK hx)))
        (mul_nonneg (sub_nonneg.mpr hp1) (ih hx).le)

theorem singleBeamGroupLaplace_bounds {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (hBase_nonneg : ∀ x, 0 ≤ x → 0 ≤ hBase x) (hBase_le : ∀ x, 0 ≤ x → hBase x ≤ 1)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ singleBeamGroupLaplace p K lam V hBase n x ∧
      singleBeamGroupLaplace p K lam V hBase n x ≤ 1 := by
  induction n generalizing x with
  | zero => exact ⟨hBase_nonneg x hx, hBase_le x hx⟩
  | succ n ih =>
    rw [singleBeamGroupLaplace_succ]
    obtain ⟨ha0, ha1⟩ := ih (mul_nonneg hK hx); obtain ⟨hb0, hb1⟩ := ih hx
    have hbox0 : 0 ≤ boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) x := (boxLaplace_pos _ _ _).le
    have hbox1 : boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) x ≤ 1 :=
      boxLaplace_le_one hlam (div_nonneg hV (pow_nonneg (by norm_num) _)) hx
    have hmix1 : p * singleBeamGroupLaplace p K lam V hBase n (K * x) +
        (1 - p) * singleBeamGroupLaplace p K lam V hBase n x ≤ 1 := by nlinarith
    exact ⟨mul_nonneg (by nlinarith) hbox0,
      (mul_le_mul_of_nonneg_right hmix1 hbox0).trans (by simpa using hbox1)⟩

theorem sectorGroupLaplace_single {p K lam V : ℝ} {hBase : ℝ → ℝ} (h0 : hBase 0 = 1)
    (n : ℕ) (i : Fin (2 ^ n)) (x : ℝ) :
    sectorGroupLaplace p K lam V hBase n (Pi.single i x) =
      singleBeamGroupLaplace p K lam V hBase n x := by
  induction n generalizing x with
  | zero =>
    have hi : i = ⟨0, Nat.two_pow_pos 0⟩ := Fin.ext (by have := i.2; omega)
    subst hi; simp
  | succ n ih =>
    rw [sectorGroupLaplace_succ, singleBeamGroupLaplace_succ]
    have hprod : ∏ j : Fin (2 ^ (n + 1)), boxLaplace lam (V / (2 : ℝ) ^ (n + 1))
        ((Pi.single i x : Fin (2 ^ (n + 1)) → ℝ) j) =
        boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) x := by
      rw [Finset.prod_eq_single (f := fun j : Fin (2 ^ (n + 1)) ↦
            boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) ((Pi.single i x : Fin (2 ^ (n + 1)) → ℝ) j))
          i (fun j _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    rw [hprod]
    by_cases hi : i.1 < 2 ^ n
    · have hK : K • (Pi.single (⟨i.1, hi⟩ : Fin (2 ^ n)) x) = Pi.single ⟨i.1, hi⟩ (K * x) := by
        ext j; simp [Pi.single_apply, smul_eq_mul]
      rw [leftHalf_single_lt hi, rightHalf_single_lt hi, smul_zero, hK,
        sectorGroupLaplace_zero_vec h0, ih, ih]; ring
    · have hge : 2 ^ n ≤ i.1 := Nat.le_of_not_lt hi
      let i' : Fin (2 ^ n) := ⟨i.1 - 2 ^ n, by
        have h2 := i.2; have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        omega⟩
      have hK : K • (Pi.single i' x) = Pi.single i' (K * x) := by
        ext j; simp [Pi.single_apply, smul_eq_mul]
      rw [leftHalf_single_ge hge, rightHalf_single_ge hge, smul_zero, hK,
        sectorGroupLaplace_zero_vec h0, ih, ih]; ring

private lemma sectorSlice_single_eq {k n : ℕ} (hn : n ≤ k) (l : Fin (2 ^ k)) (x : ℝ)
    (j : Fin (2 ^ (k - n))) :
    sectorSlice k n hn (Pi.single l x) j =
      if j.1 = l.1 / 2 ^ n then Pi.single ⟨l.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ x
      else 0 := by
  ext i; rw [sectorSlice_apply]
  have hdiv := Nat.div_add_mod l.1 (2 ^ n); have hmod := Nat.mod_lt l.1 (Nat.two_pow_pos n)
  have hi := i.2
  split_ifs with hj
  · simp only [Pi.single_apply, Fin.ext_iff, sliceIdx]
    split_ifs with h1 h2
    · rfl
    · rw [hj] at h1; omega
    · rw [hj] at h1; omega
    · rfl
  · simp only [Pi.single_apply, Pi.zero_apply, sliceIdx]
    rw [ite_eq_right (fun h ↦ hj (by
      have := congrArg (· / 2 ^ n) (congrArg Fin.val h); dsimp at this
      rwa [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt i.2, add_zero] at this))]

/-- Single-beam marginal invariance (Section V.C & V.E): `ℒ_{k-n}(x e_l)` is independent of `l`. -/
theorem jointSectorLaplace_single {p K lam V : ℝ} {hBase : ℝ → ℝ} (h0 : hBase 0 = 1)
    {k n : ℕ} (hn : n ≤ k) (l : Fin (2 ^ k)) (x : ℝ) :
    jointSectorLaplace p K lam V hBase k n hn (Pi.single l x) =
      singleBeamGroupLaplace p K lam V hBase n x := by
  rw [jointSectorLaplace_def]
  let j₀ : Fin (2 ^ (k - n)) := ⟨l.1 / 2 ^ n, by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_add, Nat.sub_add_cancel hn]; exact l.2⟩
  rw [Finset.prod_eq_single j₀]
  · rw [sectorSlice_single_eq, ite_eq_left rfl, sectorGroupLaplace_single h0]
  · intro j _ hj; rw [sectorSlice_single_eq, ite_eq_right (fun h ↦ absurd (Fin.ext h) hj),
      sectorGroupLaplace_zero_vec h0]
  · intro h; exact absurd (Finset.mem_univ j₀) h

theorem jointSectorLaplace_stage_one_single_eq {p K lam V : ℝ} {hBase : ℝ → ℝ}
    (h0 : hBase 0 = 1) {k : ℕ} (l : Fin (2 ^ k)) (x : ℝ) :
    jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1) (Pi.single l x) =
      jointSectorLaplace p K lam V hBase k (k - 1) (Nat.sub_le k 1)
        (Pi.single ⟨0, Nat.two_pow_pos k⟩ x) := by
  rw [jointSectorLaplace_single h0, jointSectorLaplace_single h0]

/-! ### Genuine Rayleigh Fading and Compound-Poisson Box Law -/

private lemma ae_nonneg_expMeasure_one : ∀ᵐ x ∂expMeasure 1, 0 ≤ x :=
  (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le

private lemma integral_exp_neg_expMeasure_one {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * x) ∂expMeasure 1 = rayleighLaplace s := by
  have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -s) one_pos (by linarith)
  simp only [mgf, id_eq] at h
  rw [h, rayleighLaplace_def]; ring

/-- Genuine compound-Poisson box interference law `A(V) = ∑_{i=1}^M h_i`. -/
def boxLaw (lam V : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    poissonMeasure (lam * V).toNNReal {n} •
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (fun x ↦ ∑ i, x i)

theorem boxLaw_def (lam V : ℝ) :
    boxLaw lam V = Measure.sum fun n : ℕ ↦
      poissonMeasure (lam * V).toNNReal {n} •
        (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (fun x ↦ ∑ i, x i) := by
  rfl

instance isProbabilityMeasure_boxLaw (lam V : ℝ) : IsProbabilityMeasure (boxLaw lam V) := by
  refine ⟨?_⟩
  rw [boxLaw_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ, (poissonMeasure (lam * V).toNNReal {n} •
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (fun x ↦ ∑ i, x i)) Set.univ =
      poissonMeasure (lam * V).toNNReal {n} := fun n ↦ by
    have := isProbabilityMeasure_expMeasure zero_lt_one
    rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
    (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]

theorem ae_nonneg_boxLaw (lam V : ℝ) : ∀ᵐ x ∂boxLaw lam V, 0 ≤ x := by
  rw [ae_iff, boxLaw_def, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp,
    Measure.sum_apply _ measurableSet_Iio, tsum_eq_zero_iff]
  intro n; have := isProbabilityMeasure_expMeasure zero_lt_one
  have hnull0 : (expMeasure 1) (Iio 0) = 0 := by
    convert ae_iff.mp ae_nonneg_expMeasure_one using 2; ext x; simp
  have hpi : (Measure.pi fun _ : Fin n ↦ expMeasure 1) {x | ∑ i, x i < 0} = 0 := by
    refine measure_mono_null (t := ⋃ i : Fin n, Function.eval i ⁻¹' Iio 0) (fun x hx ↦ ?_)
      (measure_iUnion_null fun _ ↦
        Measure.pi_eval_preimage_null (fun _ : Fin n ↦ expMeasure 1) hnull0)
    by_contra h; simp only [mem_iUnion, mem_preimage, mem_Iio, not_exists, not_lt] at h
    exact absurd (Finset.sum_nonneg fun i _ ↦ h i) (not_le.mpr hx)
  rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) measurableSet_Iio,
    show (fun x : Fin n → ℝ ↦ ∑ i, x i) ⁻¹' Iio 0 = {x | ∑ i, x i < 0} from rfl, hpi, mul_zero]

/-- Compound-Poisson Laplace transform `∫ exp(-s x) d(boxLaw λ V) = 𝒜(s, V)` (Eq. (3)). -/
theorem integral_exp_neg_boxLaw {lam V s : ℝ} (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * x) ∂boxLaw lam V = boxLaplace lam V s := by
  have hint : Integrable (fun x ↦ Real.exp (-s * x)) (boxLaw lam V) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (by
      filter_upwards [ae_nonneg_boxLaw lam V] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith)
  have hpi_int : ∀ n : ℕ, ∫ x, Real.exp (-s * x) ∂((Measure.pi fun _ : Fin n ↦ expMeasure 1).map
      (fun x ↦ ∑ i, x i)) = (rayleighLaplace s) ^ n := fun n ↦ by
    have := isProbabilityMeasure_expMeasure zero_lt_one
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
    rw [integral_fin_nat_prod_eq_prod (fun _ x ↦ Real.exp (-s * x)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, integral_exp_neg_expMeasure_one hs]
  rw [boxLaw_def] at hint ⊢; rw [integral_sum_measure hint]
  simp only [integral_smul_measure, hpi_int, smul_eq_mul]
  set r : ℝ≥0 := (lam * V).toNNReal
  have hr : (r : ℝ) = lam * V := Real.coe_toNNReal _ (mul_nonneg hlam hV)
  have hterm : ∀ n : ℕ, (poissonMeasure r {n}).toReal * (rayleighLaplace s) ^ n =
      Real.exp (-(r : ℝ)) * (((r : ℝ) * rayleighLaplace s) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [← measureReal_def, poissonMeasure_real_singleton]; ring
  simp_rw [hterm, tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * rayleighLaplace s)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add, hr, boxLaplace_def]; congr 1; ring

/-! ### Genuine Product Probability Space for Multi-Beam Sector Interferences -/

/-- Node index `(m, j)` of the binary obstacle tree at stage `m + 1 ∈ {1, ..., k - 1}`. -/
abbrev StageArc (k : ℕ) : Type := (m : Fin (k - 1)) × Fin (2 ^ (m.1 + 1))

/-- Tagged index of independent obstacle indicators, local boxes, and stage-`k` tails. -/
abbrev NodeIdx (k : ℕ) : Type := StageArc k ⊕ (Fin (k - 1) × Fin (2 ^ k)) ⊕ Fin (2 ^ k)

/-- Product sample space `(NodeIdx k → ℝ)` for the `k`-stage beamforming cascade. -/
abbrev CascadeSample (k : ℕ) : Type := NodeIdx k → ℝ

/-- Coordinate measure on `NodeIdx k`: `Ber(1, 0, p)` on arcs, `boxLaw` on boxes, `ν` on tails. -/
def nodeMeasure (p lam V : ℝ) (ν : Measure ℝ) (k : ℕ) : NodeIdx k → Measure ℝ
  | .inl _ => bernoulliMeasure 1 0 (clampUnit p)
  | .inr (.inl ⟨m, _⟩) => boxLaw lam (V / (2 : ℝ) ^ (k - 1 - m.1))
  | .inr (.inr _) => ν

private lemma isProbabilityMeasure_nodeMeasure (p lam V : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (k : ℕ) (i : NodeIdx k) :
    IsProbabilityMeasure (nodeMeasure p lam V ν k i) := by
  rcases i with _ | ⟨_, _⟩ | _ <;> dsimp [nodeMeasure] <;> infer_instance

/-- Joint probability measure on `CascadeSample k` as a single product `Measure.pi`. -/
def cascadeProbMeasure (p lam V : ℝ) (ν : Measure ℝ) (k : ℕ) : Measure (CascadeSample k) :=
  Measure.pi (nodeMeasure p lam V ν k)

theorem cascadeProbMeasure_def (p lam V : ℝ) (ν : Measure ℝ) (k : ℕ) :
    cascadeProbMeasure p lam V ν k = Measure.pi (nodeMeasure p lam V ν k) := by
  rfl

instance isProbabilityMeasure_cascadeProbMeasure (p lam V : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (cascadeProbMeasure p lam V ν k) := by
  have := isProbabilityMeasure_nodeMeasure p lam V ν k
  rw [cascadeProbMeasure_def]; infer_instance

/-- Depth-`n` recursion for sector interference (`n = 0` at stage `k`; `n = k - 1` at stage `1`). -/
def sectorInterferenceDepth (K : ℝ) (k : ℕ) : ℕ → CascadeSample k → Fin (2 ^ k) → ℝ
  | 0, ω, l => ω (.inr (.inr l))
  | n + 1, ω, l =>
    if _ : n + 1 < k then
      let mIdx : Fin (k - 1) := ⟨k - 2 - n, by omega⟩
      let jIdx : Fin (2 ^ (mIdx.1 + 1)) := ⟨ancestorArc (mIdx.1 + 1) k l.1,
        ancestorArc_lt (by omega) l.2⟩
      (if ω (.inl ⟨mIdx, jIdx⟩) = 1 then K else 1) *
          sectorInterferenceDepth K k n ω l + ω (.inr (.inl (mIdx, l)))
    else 0

/-- Stage-`m` (`1 ≤ m ≤ k`) sector interference random vector `I_m^l` on `CascadeSample k`. -/
def sectorInterference (K : ℝ) (k m : ℕ) (ω : CascadeSample k) (l : Fin (2 ^ k)) : ℝ :=
  sectorInterferenceDepth K k (k - m) ω l

theorem sectorInterference_def (K : ℝ) (k m : ℕ) (ω : CascadeSample k) (l : Fin (2 ^ k)) :
    sectorInterference K k m ω l = sectorInterferenceDepth K k (k - m) ω l := by
  rfl

theorem sectorInterference_stage_k (K : ℝ) (k : ℕ) (ω : CascadeSample k) (l : Fin (2 ^ k)) :
    sectorInterference K k k ω l = ω (.inr (.inr l)) := by
  simp [sectorInterference_def, sectorInterferenceDepth]

theorem sectorInterference_stage_step (K : ℝ) {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k)
    (ω : CascadeSample k) (l : Fin (2 ^ k)) :
    sectorInterference K k m ω l =
      (if ω (.inl ⟨⟨m - 1, by omega⟩, ⟨ancestorArc m k l.1, by
          have h1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
          rw [h1]; exact ancestorArc_lt hmk.le l.2⟩⟩) = 1
        then K else 1) * sectorInterference K k (m + 1) ω l +
        ω (.inr (.inl (⟨m - 1, by omega⟩, l))) := by
  have hk_sub : k - m = (k - (m + 1)) + 1 := by omega
  have hlt : k - (m + 1) + 1 < k := by omega
  rw [sectorInterference_def, hk_sub, sectorInterferenceDepth, dite_eq_left hlt,
    sectorInterference_def]
  have hmIdx : (⟨k - 2 - (k - (m + 1)), by omega⟩ : Fin (k - 1)) = ⟨m - 1, by omega⟩ := by
    ext; dsimp; omega
  have h1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
  have haIdx : (⟨⟨k - 2 - (k - (m + 1)), by omega⟩,
      ⟨ancestorArc ((⟨k - 2 - (k - (m + 1)), by omega⟩ : Fin (k - 1)).1 + 1) k l.1,
        ancestorArc_lt (by omega) l.2⟩⟩ : StageArc k) =
      ⟨⟨m - 1, by omega⟩, ⟨ancestorArc m k l.1, by
        dsimp; rw [h1]; exact ancestorArc_lt hmk.le l.2⟩⟩ := by
    refine Sigma.ext hmIdx ?_
    have hval : ancestorArc ((⟨k - 2 - (k - (m + 1)), by omega⟩ : Fin (k - 1)).1 + 1) k l.1 =
        ancestorArc m k l.1 := by
      congr 2; dsimp; omega
    exact (Fin.heq_ext_iff (congrArg (fun x : Fin (k - 1) ↦ 2 ^ (x.1 + 1)) hmIdx)).mpr hval
  dsimp only; rw [haIdx, hmIdx]

private lemma sectorInterferenceDepth_measurable (K : ℝ) (k n : ℕ) (l : Fin (2 ^ k)) :
    Measurable (fun ω : CascadeSample k ↦ sectorInterferenceDepth K k n ω l) := by
  induction n with
  | zero => exact measurable_pi_apply _
  | succ n ih =>
    dsimp only [sectorInterferenceDepth]; split_ifs
    · exact ((Measurable.ite ((measurable_pi_apply _) (measurableSet_singleton 1))
        measurable_const measurable_const).mul ih).add (measurable_pi_apply _)
    · exact measurable_const

theorem sectorInterference_measurable (K : ℝ) (k m : ℕ) (l : Fin (2 ^ k)) :
    Measurable (fun ω : CascadeSample k ↦ sectorInterference K k m ω l) := by
  simpa [sectorInterference_def] using sectorInterferenceDepth_measurable K k (k - m) l

private lemma ae_nonneg_sectorInterferenceDepth {p K lam V : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hK : 0 ≤ K) (k : ℕ) :
    ∀ᵐ ω ∂cascadeProbMeasure p lam V ν k, ∀ n l, 0 ≤ sectorInterferenceDepth K k n ω l := by
  have := isProbabilityMeasure_nodeMeasure p lam V ν k
  have hallA := ae_all_iff.mpr fun q : Fin (k - 1) × Fin (2 ^ k) ↦
    (measurePreserving_eval (nodeMeasure p lam V ν k) (.inr (.inl q))).quasiMeasurePreserving.ae
      (ae_nonneg_boxLaw lam _)
  have hallT := ae_all_iff.mpr fun l : Fin (2 ^ k) ↦
    (measurePreserving_eval (nodeMeasure p lam V ν k) (.inr (.inr l))).quasiMeasurePreserving.ae hν
  filter_upwards [hallA, hallT] with ω hA hT n l
  induction n with
  | zero => exact hT l
  | succ n ih =>
    dsimp only [sectorInterferenceDepth]
    split_ifs with hlt h1
    · nlinarith [ih, hA (⟨k - 2 - n, by omega⟩, l)]
    · nlinarith [ih, hA (⟨k - 2 - n, by omega⟩, l)]
    · exact le_rfl

theorem sectorInterference_nonneg {p K lam V : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hK : 0 ≤ K) (k m : ℕ) (l : Fin (2 ^ k)) :
    ∀ᵐ ω ∂cascadeProbMeasure p lam V ν k, 0 ≤ sectorInterference K k m ω l := by
  filter_upwards [ae_nonneg_sectorInterferenceDepth (p := p) (lam := lam) (V := V) hν hK k]
    with ω hω using hω (k - m) l

private def blockNodes (k n j : ℕ) : Finset (NodeIdx k) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun
    | .inl sa => k - n ≤ sa.1.1 + 1 ∧ sa.2.1 / 2 ^ (sa.1.1 + 1 - (k - n)) = j
    | .inr (.inl bl) => k - n ≤ bl.1.1 + 1 ∧ bl.2.1 / 2 ^ n = j
    | .inr (.inr l) => l.1 / 2 ^ n = j

private lemma blockNodes_disjoint {k n j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (blockNodes k n j₁) (blockNodes k n j₂) := by
  classical
  rw [Finset.disjoint_left]
  rintro x h1 h2
  rcases x with sa | bl | l
  · simp only [blockNodes, Finset.mem_filter] at h1 h2
    exact hj (h1.2.2.symm.trans h2.2.2)
  · simp only [blockNodes, Finset.mem_filter] at h1 h2
    exact hj (h1.2.2.symm.trans h2.2.2)
  · simp only [blockNodes, Finset.mem_filter] at h1 h2
    exact hj (h1.2.symm.trans h2.2)

private lemma mem_blockNodes_indepFun {p lam V : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k : ℕ} {S T : Finset (NodeIdx k)} (hST : Disjoint S T) {f g : CascadeSample k → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf_dep : ∀ ω ω' : CascadeSample k, (∀ i ∈ S, ω i = ω' i) → f ω = f ω')
    (hg_dep : ∀ ω ω' : CascadeSample k, (∀ i ∈ T, ω i = ω' i) → g ω = g ω') :
    f ⟂ᵢ[cascadeProbMeasure p lam V ν k] g := by
  classical
  have := isProbabilityMeasure_nodeMeasure p lam V ν k
  let mask (U : Finset (NodeIdx k)) (x : U → ℝ) (i : NodeIdx k) : ℝ :=
    if h : i ∈ U then x ⟨i, h⟩ else 0
  have hind :=
    (iIndepFun_pi (fun _ ↦ aemeasurable_id) (μ := nodeMeasure p lam V ν k)).indepFun_finset
      S T hST (fun i ↦ measurable_pi_apply i)
  have hf_eq : f = (fun x : S → ℝ ↦ f (mask S x)) ∘ (fun ω i ↦ ω i.1) := by
    ext ω; exact hf_dep ω _ fun i hi ↦ by simp [mask, hi]
  have hg_eq : g = (fun x : T → ℝ ↦ g (mask T x)) ∘ (fun ω i ↦ ω i.1) := by
    ext ω; exact hg_dep ω _ fun i hi ↦ by simp [mask, hi]
  rw [hf_eq, hg_eq]
  refine hind.comp (hf.comp ?_) (hg.comp ?_) <;>
    exact Measurable.of_eval fun i ↦ by dsimp only [mask]; split_ifs <;> fun_prop

private lemma sectorInterferenceDepth_dep {K : ℝ} {k n : ℕ} (hn : n < k) {j : ℕ}
    {l : Fin (2 ^ k)} (hl : l.1 / 2 ^ n = j) (ω ω' : CascadeSample k)
    (hdep : ∀ i ∈ blockNodes k n j, ω i = ω' i) :
    sectorInterferenceDepth K k n ω l = sectorInterferenceDepth K k n ω' l := by
  classical
  induction n generalizing j with
  | zero =>
    exact hdep (.inr (.inr l)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hl⟩)
  | succ n ih =>
    dsimp only [sectorInterferenceDepth]; simp only [dite_eq_left hn]
    let mIdx : Fin (k - 1) := ⟨k - 2 - n, by omega⟩
    let jIdx : Fin (2 ^ (mIdx.1 + 1)) := ⟨ancestorArc (mIdx.1 + 1) k l.1,
      ancestorArc_lt (by omega) l.2⟩
    have hmemB : (Sum.inl ⟨mIdx, jIdx⟩ : NodeIdx k) ∈ blockNodes k (n + 1) j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [mIdx]; omega, ?_⟩
      simp only [show mIdx.1 + 1 - (k - (n + 1)) = 0 by dsimp [mIdx]; omega,
        pow_zero, Nat.div_one, jIdx, ancestorArc_def]
      rwa [show k - (mIdx.1 + 1) = n + 1 by dsimp [mIdx]; omega]
    have hmemA : (Sum.inr (.inl (mIdx, l)) : NodeIdx k) ∈ blockNodes k (n + 1) j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [mIdx]; omega, hl⟩
    have hsub_div : (l.1 / 2 ^ n) / 2 = j := by rw [Nat.div_div_eq_div_mul, ← pow_succ, hl]
    have ih_eq : sectorInterferenceDepth K k n ω l = sectorInterferenceDepth K k n ω' l := by
      refine ih (Nat.lt_of_succ_lt hn) rfl fun x hx ↦ hdep x ?_
      rcases x with sa | bl | l' <;> simp only [blockNodes, Finset.mem_filter] at hx ⊢
      · refine ⟨Finset.mem_univ _, by omega, ?_⟩
        have hd : sa.1.1 + 1 - (k - (n + 1)) = (sa.1.1 + 1 - (k - n)) + 1 := by omega
        calc sa.2.1 / 2 ^ (sa.1.1 + 1 - (k - (n + 1)))
            = sa.2.1 / 2 ^ ((sa.1.1 + 1 - (k - n)) + 1) := by rw [hd]
          _ = sa.2.1 / (2 ^ (sa.1.1 + 1 - (k - n)) * 2) := by congr 1
          _ = (sa.2.1 / 2 ^ (sa.1.1 + 1 - (k - n))) / 2 := (Nat.div_div_eq_div_mul _ _ _).symm
          _ = j := by rw [hx.2.2, hsub_div]
      · exact ⟨Finset.mem_univ _, by omega,
          by rw [pow_succ, ← Nat.div_div_eq_div_mul, hx.2.2, hsub_div]⟩
      · exact ⟨Finset.mem_univ _, by rw [pow_succ, ← Nat.div_div_eq_div_mul, hx.2, hsub_div]⟩
    rw [hdep _ hmemB, hdep _ hmemA, ih_eq]

private lemma blockSum_dep {K : ℝ} {k n : ℕ} (hn : n < k) (j : Fin (2 ^ (k - n)))
    (v : Fin (2 ^ n) → ℝ) (c : ℝ) (ω ω' : CascadeSample k)
    (hdep : ∀ i ∈ blockNodes k n j.1, ω i = ω' i) :
    Real.exp (-c * ∑ i : Fin (2 ^ n), v i * sectorInterferenceDepth K k n ω
      (sliceIdx k n hn.le j i)) =
    Real.exp (-c * ∑ i : Fin (2 ^ n), v i * sectorInterferenceDepth K k n ω'
      (sliceIdx k n hn.le j i)) := by
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  refine sectorInterferenceDepth_dep hn ?_ ω ω' hdep
  dsimp [sliceIdx]; rw [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt i.2, add_zero]

private lemma cascade_branch_integral {p K lam V : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) {k n : ℕ}
    (hn : n < k) (hn1 : n + 1 < k)
    (sa : StageArc k) (hsa : sa.1.1 = k - 2 - n) (jL jR : Fin (2 ^ (k - n))) (hne : jL.1 ≠ jR.1)
    {uL uR : Fin (2 ^ n) → ℝ} (huL : ∀ i, 0 ≤ uL i) (huR : ∀ i, 0 ≤ uR i)
    (flag : Bool) (c : ℝ) (hc : 0 ≤ c) :
    let sumL (ω : CascadeSample k) := ∑ i : Fin (2 ^ n),
      uL i * sectorInterferenceDepth K k n ω (sliceIdx k n hn.le jL i)
    let sumR (ω : CascadeSample k) := ∑ i : Fin (2 ^ n),
      uR i * sectorInterferenceDepth K k n ω (sliceIdx k n hn.le jR i)
    let ind (ω : CascadeSample k) : ℝ := if (ω (.inl sa) = 1) = flag then 1 else 0
    let L (ω : CascadeSample k) : ℝ := Real.exp (-c * sumL ω)
    let R (ω : CascadeSample k) : ℝ := Real.exp (-c * sumR ω)
    Integrable (fun ω ↦ ind ω * (L ω * R ω)) (cascadeProbMeasure p lam V ν k) ∧
    ∫ ω, ind ω * (L ω * R ω) ∂cascadeProbMeasure p lam V ν k =
      (if flag then p else 1 - p) * (∫ ω, L ω ∂cascadeProbMeasure p lam V ν k) *
        ∫ ω, R ω ∂cascadeProbMeasure p lam V ν k := by
  intro sumL sumR ind L R; have := isProbabilityMeasure_nodeMeasure p lam V ν k
  let g : ℝ → ℝ := if flag then fun x ↦ if x = 1 then 1 else 0
    else fun x ↦ if ¬ x = 1 then 1 else 0
  have hg_m : Measurable g := by
    cases flag <;> dsimp [g]
    · exact Measurable.ite (measurableSet_singleton 1).compl measurable_const measurable_const
    · exact Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hind_eq : ind = fun ω : CascadeSample k ↦ g (ω (.inl sa)) := by
    ext ω; cases flag <;> simp [ind, g]
  have hind_m : Measurable ind := hind_eq ▸ hg_m.comp (measurable_pi_apply _)
  have hL_m : Measurable L := Measurable.exp (measurable_const.mul
    (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (sectorInterferenceDepth_measurable K k n _)))
  have hR_m : Measurable R := Measurable.exp (measurable_const.mul
    (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (sectorInterferenceDepth_measurable K k n _)))
  have hint : Integrable (fun ω ↦ ind ω * (L ω * R ω)) (cascadeProbMeasure p lam V ν k) := by
    refine (integrable_const (1 : ℝ)).mono' (hind_m.mul (hL_m.mul hR_m)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_sectorInterferenceDepth (p := p) (lam := lam) (V := V) hν hK k]
      with ω hω
    have heL : L ω ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (huL i) (hω _ _)))
    have heR : R ω ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (huR i) (hω _ _)))
    dsimp only [L, R] at heL heR
    have hi0 : 0 ≤ ind ω ∧ ind ω ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
    have h1 := (Real.exp_pos (-c * sumL ω)).le
    have h2 := (Real.exp_pos (-c * sumR ω)).le
    have h3 : Real.exp (-c * sumL ω) * Real.exp (-c * sumR ω) ≤ 1 :=
      (mul_le_mul heL heR h2 zero_le_one).trans_eq (mul_one _)
    rw [Real.norm_of_nonneg (mul_nonneg hi0.1 (mul_nonneg h1 h2))]
    exact (mul_le_mul hi0.2 h3 (mul_nonneg h1 h2) zero_le_one).trans_eq (mul_one _)
  refine ⟨hint, ?_⟩
  have hdisj_sa : ∀ j', Disjoint ({.inl sa} : Finset (NodeIdx k)) (blockNodes k n j') := fun j' ↦ by
    rw [Finset.disjoint_singleton_left]; intro h
    dsimp only [blockNodes] at h; simp only [Finset.mem_filter] at h; rcases h with ⟨_, h1, _⟩
    have hsa_lt : k - 2 - n < k - 1 := hsa ▸ sa.1.2
    have h1' : k - n ≤ k - 2 - n + 1 := hsa ▸ h1
    omega
  have hind_LR : ind ⟂ᵢ[cascadeProbMeasure p lam V ν k] (fun ω ↦ L ω * R ω) :=
    mem_blockNodes_indepFun (Finset.disjoint_union_right.mpr ⟨hdisj_sa _, hdisj_sa _⟩) hind_m
      (hL_m.mul hR_m) (fun _ _ h ↦ by dsimp [ind]; rw [h _ (Finset.mem_singleton_self _)])
      (fun ω ω' h ↦ by
        dsimp [L, R]
        rw [blockSum_dep hn jL uL c ω ω' fun x hx ↦ h x (Finset.mem_union_left _ hx),
          blockSum_dep hn jR uR c ω ω' fun x hx ↦ h x (Finset.mem_union_right _ hx)])
  have hLR : L ⟂ᵢ[cascadeProbMeasure p lam V ν k] R :=
    mem_blockNodes_indepFun (blockNodes_disjoint hne) hL_m hR_m
      (blockSum_dep hn jL uL c) (blockSum_dep hn jR uR c)
  have hind_val : ∫ ω, ind ω ∂cascadeProbMeasure p lam V ν k = if flag then p else 1 - p := by
    have hmap := (measurePreserving_eval (nodeMeasure p lam V ν k) (.inl sa)).map_eq
    have hint_map := integral_map (μ := Measure.pi (nodeMeasure p lam V ν k))
      (φ := Function.eval (.inl sa)) (measurable_pi_apply _).aemeasurable
      hg_m.aestronglyMeasurable
    rw [hmap] at hint_map
    rw [hind_eq, cascadeProbMeasure_def, ← hint_map]
    dsimp [nodeMeasure, g]; cases flag <;> simp [integral_bernoulliMeasure, clampUnit_coe hp0 hp1]
  rw [hind_LR.integral_fun_mul_eq_mul_integral hind_m.aestronglyMeasurable
      (hL_m.mul hR_m).aestronglyMeasurable,
    hLR.integral_fun_mul_eq_mul_integral hL_m.aestronglyMeasurable hR_m.aestronglyMeasurable,
    hind_val, mul_assoc]

/-- On `CascadeSample k`, any stage-`(k-n)` block Laplace transform equals `sectorGroupLaplace`. -/
theorem sectorGroupLaplace_eq_integral_block {p K lam V : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x) {hBase : ℝ → ℝ}
    (hhBase : ∀ s, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂ν = hBase s)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    {k n : ℕ} (hn : n < k) (j : Fin (2 ^ (k - n))) {u : Fin (2 ^ n) → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ∫ ω : CascadeSample k, Real.exp (- ∑ i : Fin (2 ^ n),
        u i * sectorInterference K k (k - n) ω (sliceIdx k n hn.le j i))
        ∂cascadeProbMeasure p lam V ν k =
      sectorGroupLaplace p K lam V hBase n u := by
  have := isProbabilityMeasure_nodeMeasure p lam V ν k
  simp only [sectorInterference_def, show k - (k - n) = n by omega]
  induction n with
  | zero =>
    let l : Fin (2 ^ k) := sliceIdx k 0 hn.le j ⟨0, Nat.two_pow_pos 0⟩
    simp only [sectorGroupLaplace_zero]
    have h0_eq : ∀ ω : CascadeSample k, Real.exp (- ∑ i : Fin (2 ^ 0),
        u i * sectorInterferenceDepth K k 0 ω (sliceIdx k 0 hn.le j i)) =
        Real.exp (-u ⟨0, Nat.two_pow_pos 0⟩ * ω (.inr (.inr l))) := fun ω ↦ by
      congr 1; simp [sectorInterferenceDepth, l]
    simp_rw [h0_eq]
    have hmap := (measurePreserving_eval (nodeMeasure p lam V ν k) (.inr (.inr l))).map_eq
    have hint_map := integral_map (μ := Measure.pi (nodeMeasure p lam V ν k))
      (φ := Function.eval (.inr (.inr l)))
      (f := fun x : ℝ ↦ Real.exp (-u ⟨0, Nat.two_pow_pos 0⟩ * x))
      (measurable_pi_apply _).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [hmap] at hint_map
    rw [cascadeProbMeasure_def, ← hint_map]
    exact hhBase _ (hu _)
  | succ n ih =>
    rw [sectorGroupLaplace_succ]
    let mIdx : Fin (k - 1) := ⟨k - 2 - n, by omega⟩
    let jIdx : Fin (2 ^ (mIdx.1 + 1)) := ⟨j.1, by
      have := j.2; rwa [show mIdx.1 + 1 = k - (n + 1) by dsimp [mIdx]; omega]⟩
    let sa : StageArc k := ⟨mIdx, jIdx⟩
    let lFn (i : Fin (2 ^ (n + 1))) : Fin (2 ^ k) := sliceIdx k (n + 1) hn.le j i
    have hl_div : ∀ i, ancestorArc (mIdx.1 + 1) k (lFn i).1 = j.1 := fun i ↦ by
      rw [ancestorArc_def, show k - (mIdx.1 + 1) = n + 1 by dsimp [mIdx]; omega]
      dsimp [lFn, sliceIdx]
      rw [Nat.mul_add_div (Nat.two_pow_pos (n + 1)), Nat.div_eq_of_lt i.2, add_zero]
    let F (ω : CascadeSample k) := Real.exp (- (if ω (.inl sa) = 1 then K else 1) *
      ∑ i : Fin (2 ^ (n + 1)), u i * sectorInterferenceDepth K k n ω (lFn i))
    let Aprod (ω : CascadeSample k) :=
      ∏ i : Fin (2 ^ (n + 1)), Real.exp (- u i * ω (.inr (.inl (mIdx, lFn i))))
    have hF_eq : ∀ ω, Real.exp (- ∑ i : Fin (2 ^ (n + 1)),
        u i * sectorInterferenceDepth K k (n + 1) ω (lFn i)) = F ω * Aprod ω := fun ω ↦ by
      dsimp only [F, Aprod]; rw [← Real.exp_sum, ← Real.exp_add]; congr 1
      have hstep : ∀ i : Fin (2 ^ (n + 1)),
          u i * sectorInterferenceDepth K k (n + 1) ω (lFn i) =
            (if ω (.inl sa) = 1 then K else 1) * (u i * sectorInterferenceDepth K k n ω (lFn i)) +
              u i * ω (.inr (.inl (mIdx, lFn i))) := fun i ↦ by
        dsimp only [sectorInterferenceDepth]; rw [dite_eq_left hn]
        have h1 : (⟨⟨k - 2 - n, by omega⟩, ⟨ancestorArc (mIdx.1 + 1) k (lFn i).1,
            ancestorArc_lt (by omega) (lFn i).2⟩⟩ : StageArc k) = sa :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (hl_div i)))
        rw [h1]; ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [neg_add, neg_mul, Finset.sum_neg_distrib]
    have hF_m : Measurable F := Measurable.exp ((Measurable.neg (Measurable.ite
      ((measurable_pi_apply _) (measurableSet_singleton 1)) measurable_const measurable_const)).mul
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        (sectorInterferenceDepth_measurable K k n (lFn i))))
    have hA_m : Measurable Aprod := Finset.measurable_prod _ fun _ _ ↦
      Measurable.exp (measurable_const.mul (measurable_pi_apply _))
    have hFA_ind : F ⟂ᵢ[cascadeProbMeasure p lam V ν k] Aprod := by
      classical
      refine mem_blockNodes_indepFun
        (S := insert (.inl sa : NodeIdx k)
          (blockNodes k n (2 * j.1) ∪ blockNodes k n (2 * j.1 + 1)))
        (T := Finset.univ.image fun i : Fin (2 ^ (n + 1)) ↦
          (Sum.inr (.inl (mIdx, lFn i)) : NodeIdx k))
        ?_ hF_m hA_m (fun ω ω' h ↦ ?_) (fun ω ω' h ↦ Finset.prod_congr rfl fun i _ ↦ by
          rw [h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))])
      · rw [Finset.disjoint_left]; rintro x hx hxT
        rcases Finset.mem_image.mp hxT with ⟨i, _, rfl⟩
        rcases Finset.mem_insert.mp hx with h | h
        · cases h
        · rcases Finset.mem_union.mp h with h | h <;>
            simp only [blockNodes, Finset.mem_filter] at h <;> dsimp [mIdx] at h <;> omega
      · dsimp only [F]; rw [h (.inl sa) (Finset.mem_insert_self _ _)]
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
        have hdiv : (lFn i).1 / 2 ^ n = 2 * j.1 ∨ (lFn i).1 / 2 ^ n = 2 * j.1 + 1 := by
          dsimp [lFn, sliceIdx]
          have hmul_eq : 2 ^ (n + 1) * j.1 + i.1 = 2 ^ n * (2 * j.1) + i.1 := by
            calc 2 ^ (n + 1) * j.1 + i.1 = (2 ^ n * 2) * j.1 + i.1 :=
                  congrArg (· * j.1 + i.1) (pow_succ 2 n)
              _ = 2 ^ n * (2 * j.1) + i.1 := by ring
          have hdiv1 : (2 ^ (n + 1) * j.1 + i.1) / 2 ^ n = 2 * j.1 + i.1 / 2 ^ n := by
            rw [hmul_eq, Nat.mul_add_div (Nat.two_pow_pos n)]
          have hi2 : i.1 / 2 ^ n < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_succ']; exact i.2
          interval_cases hq : i.1 / 2 ^ n <;> omega
        rcases hdiv with h1 | h1
        · exact sectorInterferenceDepth_dep (Nat.lt_of_succ_lt hn) h1 ω ω'
            fun x hx ↦ h x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
        · exact sectorInterferenceDepth_dep (Nat.lt_of_succ_lt hn) h1 ω ω'
            fun x hx ↦ h x (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
    have hFA_eq : (fun ω ↦ Real.exp (- ∑ i : Fin (2 ^ (n + 1)),
        u i * sectorInterferenceDepth K k (n + 1) ω (lFn i))) = fun ω ↦ F ω * Aprod ω :=
      funext hF_eq
    rw [hFA_eq,
      hFA_ind.integral_fun_mul_eq_mul_integral hF_m.aestronglyMeasurable hA_m.aestronglyMeasurable]
    have hA_val : ∫ ω : CascadeSample k, Aprod ω ∂cascadeProbMeasure p lam V ν k =
        ∏ i : Fin (2 ^ (n + 1)), boxLaplace lam (V / (2 : ℝ) ^ (n + 1)) (u i) := by
      have hinj : Function.Injective (fun i : Fin (2 ^ (n + 1)) ↦
          (Sum.inr (.inl (mIdx, lFn i)) : NodeIdx k)) := fun i₁ i₂ h ↦ by
        have := congrArg (fun | .inr (.inl p) => p.2.1 | _ => 0) h
        dsimp [lFn, sliceIdx] at this; exact Fin.ext (by omega)
      have hind_A := ((iIndepFun_pi (fun _ ↦ aemeasurable_id)
          (μ := nodeMeasure p lam V ν k)).precomp hinj).comp
        (fun i x ↦ Real.exp (- u i * x)) (fun _ ↦ by fun_prop)
      have hA_prod_eq : Aprod = fun ω : CascadeSample k ↦
          ∏ i : Fin (2 ^ (n + 1)),
            ((fun x ↦ Real.exp (- u i * x)) ∘ fun ω' : NodeIdx k → ℝ ↦
              id (ω' (.inr (.inl (mIdx, lFn i))))) ω := rfl
      rw [cascadeProbMeasure_def, hA_prod_eq,
        hind_A.integral_fun_prod_eq_prod_integral (fun _ ↦
          ((continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
            (measurable_pi_apply _)).aestronglyMeasurable)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmap := (measurePreserving_eval (nodeMeasure p lam V ν k)
        (.inr (.inl (mIdx, lFn i)))).map_eq
      have hint_map := integral_map (μ := Measure.pi (nodeMeasure p lam V ν k))
        (φ := Function.eval (.inr (.inl (mIdx, lFn i))))
        (f := fun x : ℝ ↦ Real.exp (- u i * x))
        (measurable_pi_apply _).aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))
      rw [hmap] at hint_map
      dsimp only [Function.comp, id, Function.eval] at hint_map ⊢
      rw [← hint_map]
      have hexp : k - 1 - mIdx.1 = n + 1 := by dsimp [mIdx]; omega
      simpa [nodeMeasure, hexp] using
        integral_exp_neg_boxLaw hlam (div_nonneg hV (by positivity)) (hu i)
    rw [hA_val]; congr 1
    have hpow : 2 ^ (k - n) = 2 * 2 ^ (k - (n + 1)) := by
      rw [← pow_succ', show (k - (n + 1)) + 1 = k - n by omega]
    let jL : Fin (2 ^ (k - n)) := ⟨2 * j.1, by have hj2 := j.2; omega⟩
    let jR : Fin (2 ^ (k - n)) := ⟨2 * j.1 + 1, by have hj2 := j.2; omega⟩
    have hn_lt : n < k := Nat.lt_of_succ_lt hn
    have hLR : ∀ ω, ∑ i : Fin (2 ^ (n + 1)), u i * sectorInterferenceDepth K k n ω (lFn i) =
        (∑ i : Fin (2 ^ n), leftHalf u i *
          sectorInterferenceDepth K k n ω (sliceIdx k n hn_lt.le jL i)) +
        ∑ i : Fin (2 ^ n), rightHalf u i *
          sectorInterferenceDepth K k n ω (sliceIdx k n hn_lt.le jR i) := fun ω ↦ by
      rw [sum_fin_pow_succ n]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · congr 2; ext; dsimp [lFn, sliceIdx, jL]; rw [pow_succ]; ring
      · congr 2; ext; dsimp [lFn, sliceIdx, jR]; rw [pow_succ]; ring
    have hT := cascade_branch_integral (lam := lam) (V := V) (uL := leftHalf u) (uR := rightHalf u)
      hν hp0 hp1 hK hn_lt hn sa rfl jL jR (by dsimp [jL, jR]; omega)
      (fun i ↦ hu _) (fun i ↦ hu _) true K hK
    have hF := cascade_branch_integral (lam := lam) (V := V) (uL := leftHalf u) (uR := rightHalf u)
      hν hp0 hp1 hK hn_lt hn sa rfl jL jR (by dsimp [jL, jR]; omega)
      (fun i ↦ hu _) (fun i ↦ hu _) false 1 zero_le_one
    have hF_split : ∀ ω, F ω =
        (if (ω (.inl sa) = 1) = true then 1 else 0) *
          (Real.exp (-K * ∑ i, leftHalf u i *
            sectorInterferenceDepth K k n ω (sliceIdx k n hn_lt.le jL i)) *
            Real.exp (-K * ∑ i, rightHalf u i *
              sectorInterferenceDepth K k n ω (sliceIdx k n hn_lt.le jR i))) +
        (if (ω (.inl sa) = 1) = false then 1 else 0) *
          (Real.exp (-1 * ∑ i, leftHalf u i *
            sectorInterferenceDepth K k n ω (sliceIdx k n hn_lt.le jL i)) *
            Real.exp (-1 * ∑ i, rightHalf u i *
              sectorInterferenceDepth K k n ω (sliceIdx k n hn_lt.le jR i))) := fun ω ↦ by
      by_cases h : ω (.inl sa) = 1 <;> (simp [F, hLR ω, h, ← Real.exp_add]; ring)
    simp_rw [hF_split]
    have hadd := integral_add hT.1 hF.1
    rw [hT.2, hF.2] at hadd
    have hLK := ih hn_lt jL (u := K • leftHalf u) (fun i ↦ mul_nonneg hK (hu _))
    have hRK := ih hn_lt jR (u := K • rightHalf u) (fun i ↦ mul_nonneg hK (hu _))
    have hL1 := ih hn_lt jL (u := leftHalf u) (fun i ↦ hu _)
    have hR1 := ih hn_lt jR (u := rightHalf u) (fun i ↦ hu _)
    simp only [Pi.smul_apply, smul_eq_mul] at hLK hRK
    simp only [↓reduceIte, Bool.false_eq_true, neg_mul, one_mul, mul_assoc]
      at hLK hRK hL1 hR1 hadd ⊢
    simp_rw [show ∀ (c : ℝ) (f : Fin (2 ^ n) → ℝ), -(c * ∑ i, f i) = -∑ i, c * f i from
      fun c f ↦ by simp [Finset.mul_sum]] at hadd ⊢
    rw [hLK, hRK, hL1, hR1] at hadd
    exact hadd

/-- Exact joint Laplace transform identity on `CascadeSample k` for stage `k - n` (`0 ≤ n < k`). -/
theorem jointSectorLaplace_eq_integral_sectorInterference {p K lam V : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x) {hBase : ℝ → ℝ}
    (hhBase : ∀ s, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂ν = hBase s)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    {k n : ℕ} (hn : n < k) {s : Fin (2 ^ k) → ℝ} (hs : ∀ l, 0 ≤ s l) :
    ∫ ω : CascadeSample k, Real.exp (- ∑ l : Fin (2 ^ k),
        s l * sectorInterference K k (k - n) ω l) ∂cascadeProbMeasure p lam V ν k =
      jointSectorLaplace p K lam V hBase k n hn.le s := by
  let e : Fin (2 ^ (k - n)) × Fin (2 ^ n) ≃ Fin (2 ^ k) :=
    finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel hn.le]))
  have hsum : ∀ ω : CascadeSample k, ∑ l : Fin (2 ^ k), s l * sectorInterference K k (k - n) ω l =
      ∑ j : Fin (2 ^ (k - n)), ∑ i : Fin (2 ^ n),
        sectorSlice k n hn.le s j i *
          sectorInterference K k (k - n) ω (sliceIdx k n hn.le j i) := by
    intro ω
    rw [← Fintype.sum_equiv e (fun x ↦ s (e x) * sectorInterference K k (k - n) ω (e x))
      (fun l ↦ s l * sectorInterference K k (k - n) ω l) (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : e (j, i) = sliceIdx k n hn.le j i := by
      ext; simp [e, finProdFinEquiv, sliceIdx, add_comm]
    simp [sectorSlice_apply, hidx]
  simp_rw [hsum, ← Finset.sum_neg_distrib, Real.exp_sum]
  let bf (j : Fin (2 ^ (k - n))) : CascadeSample k → ℝ := fun ω ↦ Real.exp (- ∑ i : Fin (2 ^ n),
    sectorSlice k n hn.le s j i * sectorInterference K k (k - n) ω (sliceIdx k n hn.le j i))
  have hbf_m : ∀ j, Measurable (bf j) := fun j ↦ Measurable.exp (Measurable.neg
    (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (sectorInterference_measurable K k (k - n) _)))
  have hprod_ind : ∀ T : Finset (Fin (2 ^ (k - n))),
      ∫ ω, ∏ j ∈ T, bf j ω ∂cascadeProbMeasure p lam V ν k =
        ∏ j ∈ T, ∫ ω, bf j ω ∂cascadeProbMeasure p lam V ν k := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      simp_rw [Finset.prod_insert hj]
      rw [← ih]
      refine (mem_blockNodes_indepFun (S := blockNodes k n j.1)
        (T := T.biUnion (fun j' ↦ blockNodes k n j'.1))
        (by rw [Finset.disjoint_biUnion_right]; intro j' hj'
            exact blockNodes_disjoint (fun h ↦ hj (Fin.ext h ▸ hj')))
        (hbf_m j) (Finset.measurable_prod _ fun j' _ ↦ hbf_m j')
        (fun ω ω' h ↦ by
          simpa only [bf, sectorInterference_def, show k - (k - n) = n by omega,
            neg_mul, one_mul] using
            blockSum_dep hn j (sectorSlice k n hn.le s j) 1 ω ω' h)
        (fun ω ω' h ↦ Finset.prod_congr rfl fun j' hj' ↦ by
          simpa only [bf, sectorInterference_def, show k - (k - n) = n by omega,
            neg_mul, one_mul] using
            blockSum_dep hn j' (sectorSlice k n hn.le s j') 1 ω ω'
              (fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨j', hj', hx⟩))))
        |>.integral_fun_mul_eq_mul_integral
        (hbf_m j).aestronglyMeasurable
        (Finset.measurable_prod _ fun j' _ ↦ hbf_m j').aestronglyMeasurable
  have hfin : (fun ω : CascadeSample k ↦
      ∏ x : Fin (2 ^ (k - n)), ∏ x_1 : Fin (2 ^ n),
        Real.exp (-(sectorSlice k n hn.le s x x_1 *
          sectorInterference K k (k - n) ω (sliceIdx k n hn.le x x_1)))) =
      fun ω ↦ ∏ j ∈ Finset.univ, bf j ω := by
    ext ω; refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [bf, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hfin, hprod_ind Finset.univ, jointSectorLaplace_def]
  exact Finset.prod_congr rfl fun j _ ↦
    sectorGroupLaplace_eq_integral_block hν hhBase hp0 hp1 hK hlam hV hn j fun i ↦ hs _

end Papers.arxiv_2111_10815
