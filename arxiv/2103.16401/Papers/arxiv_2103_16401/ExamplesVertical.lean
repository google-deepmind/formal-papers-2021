module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.EuclideanConesAndRectifiability

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.Geometry.MeasureTheory.Rectifiable.MeasurableTangent
import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentCone

/-!
# Vertically Parabolic Purely Euclidean Unrectifiable Set (Example 8.4)

This module formalizes Example 8.4 (`\label{ex3}`, lines 1112–1150) of Section 8
(`\label{example}`) in Pertti Mattila's *Parabolic rectifiability, tangent planes and tangent
measures* (`arXiv:2103.16401v4`):

* `ParabolicSpace.ex3Set` and
  `ParabolicSpace.hausdorffMeasure_two_eq_volume_image_t_of_subset_ex3Set` (equation `\eqref{F}`,
  line 1132): $\mathcal{H}^2(\pi_T(F)) = \mathcal{L}^1(\pi_t(F)) = \mathcal{H}^2(F)$ for every
  compact set $F \subseteq E$.
* `ParabolicSpace.exists_compact_verticallyParabolicRectifiable_not_isEuclideanRectifiable`:
  there exists a compact vertically parabolic $2$-rectifiable set $E \subseteq \mathbb{P}^1$
  with $0 < \mathcal{H}^2(E) < \infty$ and $0 < \mathcal{H}^1_E(E) < \infty$ that has no
  Euclidean approximate tangent $1$-plane at any of its points and is not Euclidean
  $1$-rectifiable.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

noncomputable section

section Example8_4

private lemma exists_fin_grid_Icc_ex3 {K : ℕ} (hK : 1 ≤ K) {a w t : ℝ} (hw : 0 < w)
    (hat : a ≤ t) (htK : t ≤ a + (K : ℝ) * w) :
    ∃ j : Fin K, t ∈ Icc (a + (j : ℝ) * w) (a + ((j : ℝ) + 1) * w) := by
  let j : ℕ := min (K - 1) ⌊(t - a) / w⌋₊
  have hj_lt : j < K := by omega
  refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
  · have h1 : (j : ℝ) ≤ ⌊(t - a) / w⌋₊ := by exact_mod_cast min_le_right _ _
    linarith [(le_div_iff₀ hw).1 (h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.2 hat) hw.le)))]
  · by_cases hmin : ⌊(t - a) / w⌋₊ < K
    · have hj_eq : j = ⌊(t - a) / w⌋₊ := min_eq_right (by omega)
      linarith [(div_lt_iff₀ hw).1 (hj_eq ▸ Nat.lt_floor_add_one ((t - a) / w))]
    · have hj_eq : j = K - 1 := min_eq_left (by omega)
      have hadd : (((⟨j, hj_lt⟩ : Fin K) : ℝ) + 1) * w = (K : ℝ) * w := by
        dsimp; rw [hj_eq, Nat.cast_sub hK]; ring
      linarith

private def ex3Branch (k : ℕ) : ℕ := 2 ^ (k + 2)

private def ex3Count : ℕ → ℕ
  | 0 => 1
  | k + 1 => ex3Count k * ex3Branch k

private lemma ex3Branch_pos (k : ℕ) : 0 < ex3Branch k := by
  dsimp [ex3Branch]; positivity

private lemma ex3Branch_ge_four (k : ℕ) : 4 ≤ ex3Branch k := by
  dsimp [ex3Branch]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma ex3Count_pos (k : ℕ) : 0 < ex3Count k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact Nat.mul_pos ih (ex3Branch_pos k)

/-- Scale sequence $r_k = N_k^{-1}$ for Example 8.4 (`\label{ex3}`). -/
def ex3Rad (k : ℕ) : ℝ := (ex3Count k : ℝ)⁻¹

private lemma ex3Rad_zero : ex3Rad 0 = 1 := by simp [ex3Rad, ex3Count]

private lemma ex3Rad_pos (k : ℕ) : 0 < ex3Rad k :=
  inv_pos.2 (Nat.cast_pos.2 (ex3Count_pos k))

private lemma ex3Rad_succ_mul (k : ℕ) :
    (ex3Branch k : ℝ) * ex3Rad (k + 1) = ex3Rad k := by
  rw [ex3Rad, ex3Rad, ex3Count, Nat.cast_mul]
  have hc : (ex3Count k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ex3Count_pos k).ne'
  have hb : (ex3Branch k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ex3Branch_pos k).ne'
  field_simp

private lemma ex3Rad_half_eq (k : ℕ) :
    ((2 ^ (k + 1) : ℕ) : ℝ) * ex3Rad (k + 1) = ex3Rad k / 2 := by
  have hb : (ex3Branch k : ℝ) = 2 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
    dsimp [ex3Branch]; rw [pow_succ']; push_cast; ring
  have h := ex3Rad_succ_mul k
  rw [hb] at h; linarith

private lemma ex3Rad_succ_le_quarter (k : ℕ) : ex3Rad (k + 1) ≤ ex3Rad k / 4 := by
  have hb : (4 : ℝ) ≤ ex3Branch k := by exact_mod_cast ex3Branch_ge_four k
  have hr : 0 < ex3Rad (k + 1) := ex3Rad_pos (k + 1)
  rw [← ex3Rad_succ_mul k]; nlinarith

private lemma ex3Rad_le_pow (k : ℕ) : ex3Rad k ≤ (1 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp [ex3Rad_zero]
  | succ k ih =>
      calc ex3Rad (k + 1) ≤ ex3Rad k / 4 := ex3Rad_succ_le_quarter k
        _ ≤ (1 / 4 : ℝ) ^ k / 4 := by linarith
        _ = (1 / 4 : ℝ) ^ (k + 1) := by ring

private lemma ex3Rad_le_one (k : ℕ) : ex3Rad k ≤ 1 :=
  (ex3Rad_le_pow k).trans (pow_le_one₀ (by norm_num) (by norm_num))

private lemma sqrt_ex3Rad_le_pow (k : ℕ) : √(ex3Rad k) ≤ (1 / 2 : ℝ) ^ k := by
  have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  rw [← Real.sqrt_sq h1]
  refine Real.sqrt_le_sqrt ((ex3Rad_le_pow k).trans_eq ?_)
  rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num

private lemma tendsto_ex3Rad : Tendsto ex3Rad atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    (fun k ↦ (ex3Rad_pos k).le) ex3Rad_le_pow

private noncomputable def ex3A : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, j =>
      if j % ex3Branch k < 2 ^ (k + 1) then
        ex3A k (j / ex3Branch k)
      else
        ex3A k (j / ex3Branch k) + ex3Rad k - ex3Rad (k + 1)

private def mkP1 (x t : ℝ) : ParabolicSpace 1 :=
  ⟨WithLp.toLp 2 fun _ ↦ x, t⟩

@[simp] private lemma mkP1_x (x t : ℝ) : (mkP1 x t).x.ofLp 0 = x := rfl
@[simp] private lemma mkP1_t (x t : ℝ) : (mkP1 x t).t = t := rfl

private lemma continuous_mkP1 : Continuous fun q : ℝ × ℝ ↦ mkP1 q.1 q.2 := by
  refine continuous_mk.comp ( Continuous.prodMk ?_ continuous_snd )
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_fst)

private lemma continuous_x0 : Continuous fun p : ParabolicSpace 1 ↦ p.x.ofLp 0 :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_x

private def ex3Square (k i : ℕ) : Set (ParabolicSpace 1) :=
  {p | p.x.ofLp 0 ∈ Icc (ex3A k i) (ex3A k i + ex3Rad k) ∧
    p.t ∈ Icc ((i : ℝ) * ex3Rad k) (((i : ℝ) + 1) * ex3Rad k)}

private def ex3RectX (k i : ℕ) (top : Bool) : Set ℝ :=
  if top then
    Icc (ex3A k i + ex3Rad k - ex3Rad (k + 1)) (ex3A k i + ex3Rad k)
  else
    Icc (ex3A k i) (ex3A k i + ex3Rad (k + 1))

private def ex3RectBaseT (k i : ℕ) (top : Bool) : ℝ :=
  if top then ((i : ℝ) + 1 / 2) * ex3Rad k else (i : ℝ) * ex3Rad k

private def ex3Rect (k i : ℕ) (top : Bool) : Set (ParabolicSpace 1) :=
  {p | p.x.ofLp 0 ∈ ex3RectX k i top ∧
    p.t ∈ Icc (ex3RectBaseT k i top) (ex3RectBaseT k i top + ex3Rad k / 2)}

private lemma isClosed_ex3Square (k i : ℕ) : IsClosed (ex3Square k i) :=
  (isClosed_Icc.preimage continuous_x0).inter (isClosed_Icc.preimage continuous_t)

private lemma isClosed_ex3Rect (k i : ℕ) (top : Bool) : IsClosed (ex3Rect k i top) := by
  have hx : IsClosed (ex3RectX k i top) := by unfold ex3RectX; split_ifs <;> exact isClosed_Icc
  exact (hx.preimage continuous_x0).inter (isClosed_Icc.preimage continuous_t)

private lemma ex3Rect_subset_square (k i : ℕ) (top : Bool) :
    ex3Rect k i top ⊆ ex3Square k i := by
  intro p ⟨hx, ht⟩
  have hr1 : 0 < ex3Rad (k + 1) := ex3Rad_pos (k + 1)
  have hr_le : ex3Rad (k + 1) ≤ ex3Rad k :=
    (ex3Rad_succ_le_quarter k).trans (by linarith [ex3Rad_pos k])
  cases top
  · simp only [ex3RectX, ex3RectBaseT, Bool.false_eq_true, ↓reduceIte] at hx ht
    exact ⟨⟨hx.1, hx.2.trans (by linarith)⟩, ⟨ht.1, ht.2.trans (by linarith [ex3Rad_pos k])⟩⟩
  · simp only [ex3RectX, ex3RectBaseT, ↓reduceIte] at hx ht
    exact ⟨⟨(by linarith : ex3A k i ≤ ex3A k i + ex3Rad k - ex3Rad (k + 1)).trans hx.1, hx.2⟩,
      ⟨(by linarith [ex3Rad_pos k] : (i : ℝ) * ex3Rad k ≤ ((i : ℝ) + 1 / 2) * ex3Rad k).trans ht.1,
        ht.2.trans_eq (by ring)⟩⟩

private lemma ex3Square_succ_subset_rect (k j : ℕ) :
    ex3Square (k + 1) j ⊆
      ex3Rect k (j / ex3Branch k) (decide (2 ^ (k + 1) ≤ j % ex3Branch k)) := by
  let b := ex3Branch k
  let i := j / b
  let r := j % b
  change ex3Square (k + 1) j ⊆ ex3Rect k i (decide (2 ^ (k + 1) ≤ r))
  intro p ⟨hx, ht⟩
  have hj_eq : (j : ℝ) = (i : ℝ) * (b : ℝ) + (r : ℝ) := by
    have h : j = i * b + r := by rw [mul_comm]; exact (Nat.div_add_mod j b).symm
    exact_mod_cast h
  have hmul : (b : ℝ) * ex3Rad (k + 1) = ex3Rad k := ex3Rad_succ_mul k
  have hhalf : ((2 ^ (k + 1) : ℕ) : ℝ) * ex3Rad (k + 1) = ex3Rad k / 2 := ex3Rad_half_eq k
  by_cases htop : 2 ^ (k + 1) ≤ r
  · have hnot : ¬ r < 2 ^ (k + 1) := not_lt.2 htop
    rw [decide_eq_true htop]
    simp only [ex3Rect, ex3RectX, ex3RectBaseT, ↓reduceIte]
    have hA : ex3A (k + 1) j = ex3A k i + ex3Rad k - ex3Rad (k + 1) := by
      simp [ex3A, b, i, r, hnot]
    have hr_lo : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast htop
    have hr_hi : (r : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt j (ex3Branch_pos k))
    refine ⟨?_, ?_, ?_⟩
    · rw [hA] at hx; exact ⟨hx.1, hx.2.trans_eq (by ring)⟩
    · have h1 : ((i : ℝ) + 1 / 2) * ex3Rad k ≤ (j : ℝ) * ex3Rad (k + 1) := by
        have := mul_le_mul_of_nonneg_right hr_lo (ex3Rad_pos (k + 1)).le
        calc ((i : ℝ) + 1 / 2) * ex3Rad k
            = (i : ℝ) * ((b : ℝ) * ex3Rad (k + 1)) +
                ((2 ^ (k + 1) : ℕ) : ℝ) * ex3Rad (k + 1) := by rw [hmul, hhalf]; ring
          _ ≤ (i : ℝ) * ((b : ℝ) * ex3Rad (k + 1)) + (r : ℝ) * ex3Rad (k + 1) := by linarith
          _ = (j : ℝ) * ex3Rad (k + 1) := by rw [hj_eq]; ring
      exact h1.trans ht.1
    · have h2 : ((j : ℝ) + 1) * ex3Rad (k + 1) ≤ ((i : ℝ) + 1 / 2) * ex3Rad k + ex3Rad k / 2 := by
        have := mul_le_mul_of_nonneg_right hr_hi (ex3Rad_pos (k + 1)).le
        calc ((j : ℝ) + 1) * ex3Rad (k + 1)
            = (i : ℝ) * ((b : ℝ) * ex3Rad (k + 1)) + ((r : ℝ) + 1) * ex3Rad (k + 1) := by
              rw [hj_eq]; ring
          _ ≤ (i : ℝ) * ex3Rad k + (b : ℝ) * ex3Rad (k + 1) := by rw [hmul]; linarith
          _ = ((i : ℝ) + 1 / 2) * ex3Rad k + ex3Rad k / 2 := by rw [hmul]; ring
      exact ht.2.trans h2
  · have hlt : r < 2 ^ (k + 1) := not_le.1 htop
    rw [decide_eq_false htop]
    simp only [ex3Rect, ex3RectX, ex3RectBaseT, Bool.false_eq_true, ↓reduceIte]
    have hA : ex3A (k + 1) j = ex3A k i := by simp [ex3A, b, i, r, hlt]
    have hr_hi : (r : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    refine ⟨by rwa [hA] at hx, ?_, ?_⟩
    · have h1 : (i : ℝ) * ex3Rad k ≤ (j : ℝ) * ex3Rad (k + 1) := by
        have hnn := mul_nonneg (Nat.cast_nonneg r) (ex3Rad_pos (k + 1)).le
        calc (i : ℝ) * ex3Rad k
            = (i : ℝ) * ((b : ℝ) * ex3Rad (k + 1)) := by rw [hmul]
          _ ≤ (i : ℝ) * ((b : ℝ) * ex3Rad (k + 1)) + (r : ℝ) * ex3Rad (k + 1) := by linarith
          _ = (j : ℝ) * ex3Rad (k + 1) := by rw [hj_eq]; ring
      exact h1.trans ht.1
    · have h2 : ((j : ℝ) + 1) * ex3Rad (k + 1) ≤ (i : ℝ) * ex3Rad k + ex3Rad k / 2 := by
        have := mul_le_mul_of_nonneg_right hr_hi (ex3Rad_pos (k + 1)).le
        calc ((j : ℝ) + 1) * ex3Rad (k + 1)
            = (i : ℝ) * ((b : ℝ) * ex3Rad (k + 1)) + ((r : ℝ) + 1) * ex3Rad (k + 1) := by
              rw [hj_eq]; ring
          _ ≤ (i : ℝ) * ex3Rad k + ((2 ^ (k + 1) : ℕ) : ℝ) * ex3Rad (k + 1) := by
              rw [hmul]; linarith
          _ = (i : ℝ) * ex3Rad k + ex3Rad k / 2 := by rw [hhalf]
      exact ht.2.trans h2

private def ex3Level (k : ℕ) : Set (ParabolicSpace 1) :=
  ⋃ i : Fin (ex3Count k), ex3Square k i.1

/-- The compact vertically parabolic $2$-rectifiable set $E \subseteq \mathbb{P}^1$ of
Example 8.4 (`\label{ex3}`, `main.tex` line 1123). -/
def ex3Set : Set (ParabolicSpace 1) :=
  ⋂ k : ℕ, ex3Level k

private lemma ex3Level_succ_subset_rects (k : ℕ) :
    ex3Level (k + 1) ⊆ ⋃ (i : Fin (ex3Count k)) (top : Bool), ex3Rect k i.1 top := by
  intro p hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp
  have hi_lt : j.1 / ex3Branch k < ex3Count k :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)
  exact mem_iUnion.2 ⟨⟨j.1 / ex3Branch k, hi_lt⟩,
    mem_iUnion.2 ⟨decide (2 ^ (k + 1) ≤ j.1 % ex3Branch k), ex3Square_succ_subset_rect k j.1 hj⟩⟩

private lemma ex3Level_succ_subset (k : ℕ) : ex3Level (k + 1) ⊆ ex3Level k := by
  intro p hp
  obtain ⟨i, hp'⟩ := mem_iUnion.1 (ex3Level_succ_subset_rects k hp)
  obtain ⟨top, hrect⟩ := mem_iUnion.1 hp'
  exact mem_iUnion.2 ⟨i, ex3Rect_subset_square k i.1 top hrect⟩

private lemma ex3Level_antitone : Antitone ex3Level :=
  antitone_nat_of_succ_le ex3Level_succ_subset

private lemma isCompact_ex3Square_zero : IsCompact (ex3Square 0 0) := by
  have heq : ex3Square 0 0 =
      (fun q : ℝ × ℝ ↦ mkP1 q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext p; constructor
    · rintro ⟨hx, ht⟩
      simp only [ex3A, ex3Rad_zero, zero_add, Nat.cast_zero, zero_mul, one_mul] at hx ht
      refine ⟨(p.x.ofLp 0, p.t), ⟨hx, ht⟩, ?_⟩
      ext i
      · fin_cases i; rfl
      · rfl
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      dsimp only at hx ht
      exact ⟨by simpa [ex3A, ex3Rad_zero] using hx, by simpa [ex3Rad_zero] using ht⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_mkP1

private lemma isClosed_ex3Level (k : ℕ) : IsClosed (ex3Level k) :=
  isClosed_iUnion_of_finite fun i ↦ isClosed_ex3Square k i.1

private lemma isCompact_ex3Set : IsCompact ex3Set := by
  have hcl : IsClosed ex3Set := isClosed_iInter isClosed_ex3Level
  refine isCompact_ex3Square_zero.of_isClosed_subset hcl fun p hp ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hp 0)
  have hi0 : i.1 = 0 := Nat.lt_one_iff.1 i.2
  rwa [hi0] at hi

private lemma exists_square_succ_in_rect {k i : ℕ} (hi : i < ex3Count k) (top : Bool)
    {t : ℝ} (ht : t ∈ Icc (ex3RectBaseT k i top) (ex3RectBaseT k i top + ex3Rad k / 2)) :
    ∃ j : Fin (ex3Count (k + 1)),
      ex3Square (k + 1) j.1 ⊆ ex3Rect k i top ∧
      t ∈ Icc ((j.1 : ℝ) * ex3Rad (k + 1)) (((j.1 : ℝ) + 1) * ex3Rad (k + 1)) := by
  have hK1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ two_pos
  have hhalf := ex3Rad_half_eq k
  obtain ⟨q, hq⟩ := exists_fin_grid_Icc_ex3 hK1 (ex3Rad_pos (k + 1)) ht.1
    (ht.2.trans_eq (by rw [hhalf]))
  let b := ex3Branch k
  have hb_eq : b = 2 * 2 ^ (k + 1) := by dsimp [b, ex3Branch]; rw [pow_succ']
  let r : ℕ := if top then 2 ^ (k + 1) + q.1 else q.1
  have hr_lt : r < b := by cases top <;> { dsimp [r]; have := q.2; omega }
  let j : ℕ := i * b + r
  have hj_lt : j < ex3Count (k + 1) := by
    dsimp [j, ex3Count]
    calc i * b + r < i * b + b := Nat.add_lt_add_left hr_lt _
      _ = (i + 1) * b := by ring
      _ ≤ ex3Count k * b := Nat.mul_le_mul_right b hi
  have hj_div : j / b = i := by
    rw [show j = r + b * i by dsimp [j]; ring, Nat.add_mul_div_left _ _ (ex3Branch_pos k),
      Nat.div_eq_zero_iff.2 (Or.inr hr_lt), zero_add]
  have hj_mod : j % b = r := by
    rw [show j = r + b * i by dsimp [j]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
  have hj_top : decide (2 ^ (k + 1) ≤ j % b) = top := by
    rw [hj_mod]; cases top <;> simp [r, q.2]
  refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
  · have hsub := ex3Square_succ_subset_rect k j
    rwa [hj_div, hj_top] at hsub
  · have hj_real :
        (j : ℝ) * ex3Rad (k + 1) = ex3RectBaseT k i top + (q.1 : ℝ) * ex3Rad (k + 1) := by
      have hj_cast : (j : ℝ) = (i : ℝ) * (b : ℝ) + (r : ℝ) := by exact_mod_cast rfl
      rw [hj_cast, add_mul, mul_assoc, ex3Rad_succ_mul]
      cases top
      · simp [r, ex3RectBaseT]
      · simp only [r, ↓reduceIte, ex3RectBaseT, Nat.cast_add]
        rw [add_mul, hhalf]; ring
    exact ⟨(by linarith [hq.1, hj_real]), (by linarith [hq.2, hj_real])⟩

private lemma exists_square_add_in_rect (m : ℕ) {k i : ℕ} (hi : i < ex3Count k) (top : Bool)
    {t : ℝ} (ht : t ∈ Icc (ex3RectBaseT k i top) (ex3RectBaseT k i top + ex3Rad k / 2)) :
    ∃ j : Fin (ex3Count (k + 1 + m)),
      ex3Square (k + 1 + m) j.1 ⊆ ex3Rect k i top ∧
      t ∈ Icc ((j.1 : ℝ) * ex3Rad (k + 1 + m)) (((j.1 : ℝ) + 1) * ex3Rad (k + 1 + m)) := by
  induction m with
  | zero => simpa using exists_square_succ_in_rect hi top ht
  | succ m ih =>
      obtain ⟨j, hj_sub, hjt⟩ := ih
      let M := k + 1 + m
      by_cases hmid : t ≤ ((j.1 : ℝ) + 1 / 2) * ex3Rad M
      · have ht_bot : t ∈ Icc (ex3RectBaseT M j.1 false)
            (ex3RectBaseT M j.1 false + ex3Rad M / 2) := by
          simp only [ex3RectBaseT, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hjt.1, hmid.trans_eq (by ring)⟩
        obtain ⟨j', hj'_sub, hj't⟩ := exists_square_succ_in_rect j.2 false ht_bot
        exact ⟨j', hj'_sub.trans ((ex3Rect_subset_square M j.1 false).trans hj_sub), hj't⟩
      · have ht_top : t ∈ Icc (ex3RectBaseT M j.1 true)
            (ex3RectBaseT M j.1 true + ex3Rad M / 2) := by
          simp only [ex3RectBaseT, ↓reduceIte]
          exact ⟨le_of_not_ge hmid, hjt.2.trans_eq (by ring)⟩
        obtain ⟨j', hj'_sub, hj't⟩ := exists_square_succ_in_rect j.2 true ht_top
        exact ⟨j', hj'_sub.trans ((ex3Rect_subset_square M j.1 true).trans hj_sub), hj't⟩

private lemma exists_mem_ex3Set_inter_rect {k i : ℕ} (hi : i < ex3Count k) (top : Bool)
    {t : ℝ} (ht : t ∈ Icc (ex3RectBaseT k i top) (ex3RectBaseT k i top + ex3Rad k / 2)) :
    ∃ p ∈ ex3Set ∩ ex3Rect k i top, p.t = t := by
  let S (m : ℕ) : Set (ParabolicSpace 1) :=
    ex3Level (k + 1 + m) ∩ ex3Rect k i top ∩ {p | p.t = t}
  have hS_ne : ∀ m, (S m).Nonempty := fun m ↦ by
    obtain ⟨j, hj_sub, hjt⟩ := exists_square_add_in_rect m hi top ht
    let p₀ : ParabolicSpace 1 := mkP1 (ex3A (k + 1 + m) j.1) t
    have hp₀_sq : p₀ ∈ ex3Square (k + 1 + m) j.1 := by
      dsimp [ex3Square, p₀]
      exact ⟨⟨le_rfl, by linarith [ex3Rad_pos (k + 1 + m)]⟩, hjt⟩
    exact ⟨p₀, ⟨⟨mem_iUnion.2 ⟨j, hp₀_sq⟩, hj_sub hp₀_sq⟩, rfl⟩⟩
  have hS_cl : ∀ m, IsClosed (S m) := fun m ↦
    ((isClosed_ex3Level _).inter (isClosed_ex3Rect k i top)).inter
      (isClosed_eq continuous_t continuous_const)
  have hS_comp0 : IsCompact (S 0) := by
    refine isCompact_ex3Square_zero.of_isClosed_subset (hS_cl 0) fun p hp ↦ ?_
    have hp0 : p ∈ ex3Level 0 := ex3Level_antitone (Nat.zero_le _) hp.1.1
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hp0
    have hi0_eq : i₀.1 = 0 := Nat.lt_one_iff.1 i₀.2
    rwa [hi0_eq] at hi₀
  have hS_step : ∀ m, S (m + 1) ⊆ S m := fun m p hp ↦
    ⟨⟨ex3Level_succ_subset (k + 1 + m) hp.1.1, hp.1.2⟩, hp.2⟩
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hS_step hS_ne hS_comp0
      hS_cl
  have hp_t : p.t = t := (mem_iInter.1 hp 0).2
  have hp_rect : p ∈ ex3Rect k i top := (mem_iInter.1 hp 0).1.2
  have hp_E : p ∈ ex3Set := mem_iInter.2 fun l ↦ by
    by_cases hlk : l ≤ k + 1
    · exact ex3Level_antitone hlk (mem_iInter.1 hp 0).1.1
    · have heq : l = k + 1 + (l - (k + 1)) := by omega
      rw [heq]; exact (mem_iInter.1 hp (l - (k + 1))).1.1
  exact ⟨p, ⟨hp_E, hp_rect⟩, hp_t⟩

private lemma image_t_ex3Set : ParabolicSpace.t '' ex3Set = Icc (0 : ℝ) 1 := by
  ext t; constructor
  · rintro ⟨p, hpE, rfl⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (mem_iInter.1 hpE 0)
    have hi0_eq : i₀.1 = 0 := Nat.lt_one_iff.1 i₀.2
    rw [hi0_eq] at hi₀
    simpa [ex3Square, ex3Rad_zero] using hi₀.2
  · intro ht
    by_cases hmid : t ≤ 1 / 2
    · obtain ⟨p, hp, hpt⟩ := exists_mem_ex3Set_inter_rect (k := 0) (i := 0) one_pos false
        (by simp only [ex3RectBaseT, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul,
              zero_add, ex3Rad_zero]
            exact ⟨ht.1, hmid⟩)
      exact ⟨p, hp.1, hpt⟩
    · obtain ⟨p, hp, hpt⟩ := exists_mem_ex3Set_inter_rect (k := 0) (i := 0) one_pos true
        (by simp only [ex3RectBaseT, ↓reduceIte, Nat.cast_zero, zero_add, ex3Rad_zero, mul_one]
            exact ⟨le_of_not_ge hmid, ht.2.trans_eq (by norm_num)⟩)
      exact ⟨p, hp.1, hpt⟩

private lemma volume_image_t_le_hausdorffMeasure_two (F : Set (ParabolicSpace 1)) :
    volume (ParabolicSpace.t '' F) ≤ μH[(2 : ℝ)] F := by
  rw [← MeasureTheory.hausdorffMeasure_real, hausdorffMeasure_apply, hausdorffMeasure_apply]
  refine iSup₂_le fun R_diam hR_diam ↦ ?_
  let δ : ℝ≥0∞ := if R_diam = ⊤ then 1 else ENNReal.ofReal √R_diam.toReal
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with htop
    · exact one_pos
    · exact ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (ENNReal.toReal_pos hR_diam.ne' htop))
  have hδ_sq : δ ^ (2 : ℝ) ≤ R_diam := by
    dsimp [δ]; split_ifs with htop
    · rw [htop]; exact le_top
    · rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
  refine le_iSup₂_of_le δ hδ_pos (le_iInf fun U ↦ le_iInf fun hU_cov ↦ le_iInf fun hU_diam ↦ ?_)
  let V : ℕ → Set ℝ := fun n ↦ ParabolicSpace.t '' (U n ∩ F)
  have hV_cov : ParabolicSpace.t '' F ⊆ ⋃ n, V n := by
    rintro _ ⟨p, hpF, rfl⟩
    obtain ⟨n, hpn⟩ := mem_iUnion.1 (hU_cov hpF)
    exact mem_iUnion.2 ⟨n, p, ⟨hpn, hpF⟩, rfl⟩
  have hV_ediam : ∀ n, ediam (V n) ≤ ediam (U n) ^ (2 : ℝ) := fun n ↦ by
    refine ediam_le ?_
    rintro _ ⟨p₁, ⟨hp₁, _⟩, rfl⟩ _ ⟨p₂, ⟨hp₂, _⟩, rfl⟩
    have h1 : edist p₁.t p₂.t ≤ edist p₁ p₂ ^ (2 : ℝ) := by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq, ENNReal.rpow_ofNat,
        ← ENNReal.ofReal_pow (homNorm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_t_le_homNorm_sq (p₁ - p₂))
    exact h1.trans (ENNReal.rpow_le_rpow (edist_le_ediam_of_mem hp₁ hp₂) zero_le_two)
  have hV_R : ∀ n, ediam (V n) ≤ R_diam := fun n ↦
    (hV_ediam n).trans ((ENNReal.rpow_le_rpow (hU_diam n) zero_le_two).trans hδ_sq)
  refine iInf_le_of_le V (iInf_le_of_le hV_cov (iInf_le_of_le hV_R (tsum_le_tsum fun n ↦ ?_)))
  by_cases hne : (V n).Nonempty
  · obtain ⟨_, p, ⟨hpU, hpF⟩, rfl⟩ := hne
    rw [iSup_pos ⟨_, p, ⟨hpU, hpF⟩, rfl⟩, iSup_pos ⟨p, hpU⟩, ENNReal.rpow_one]
    exact hV_ediam n
  · rw [iSup_neg hne]; exact zero_le

private lemma hausdorffMeasure_two_inrLM_image (A : Set ℝ) :
    μH[(2 : ℝ)] (inrLM 1 '' A) = volume A := by
  refine le_antisymm ?_ ?_
  · rw [← MeasureTheory.hausdorffMeasure_real, hausdorffMeasure_apply, hausdorffMeasure_apply]
    refine iSup₂_le fun R_diam hR_diam ↦ ?_
    let δ : ℝ≥0∞ := if R_diam = ⊤ then 1 else R_diam ^ (2 : ℝ)
    have hδ_pos : 0 < δ := by
      dsimp [δ]; split_ifs with htop
      · exact one_pos
      · exact ENNReal.rpow_pos hR_diam htop
    refine le_iSup₂_of_le δ hδ_pos (le_iInf fun V ↦ le_iInf fun hV_cov ↦ le_iInf fun hV_diam ↦ ?_)
    let U : ℕ → Set (ParabolicSpace 1) := fun n ↦ inrLM 1 '' V n
    have hU_cov : inrLM 1 '' A ⊆ ⋃ n, U n := by
      rintro _ ⟨t, htA, rfl⟩
      obtain ⟨n, htn⟩ := mem_iUnion.1 (hV_cov htA)
      exact mem_iUnion.2 ⟨n, t, htn, rfl⟩
    have hU_sq : ∀ n, ediam (U n) ^ (2 : ℝ) ≤ ediam (V n) := fun n ↦ by
      have hhalf : ediam (U n) ≤ ediam (V n) ^ (1 / 2 : ℝ) := by
        refine ediam_le ?_
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
        rw [edist_dist, dist_eq, ← map_sub, homNorm_def, inrLM_x, inrLM_t, norm_zero, sq,
          mul_zero, zero_add, Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.dist_eq, ← edist_dist]
        exact ENNReal.rpow_le_rpow (edist_le_ediam_of_mem ht₁ ht₂) (by norm_num)
      exact (ENNReal.rpow_le_rpow hhalf zero_le_two).trans_eq
        (by rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one])
    have hU_R : ∀ n, ediam (U n) ≤ R_diam := fun n ↦ by
      by_cases htop : R_diam = ⊤
      · rw [htop]; exact le_top
      · have hle : ediam (U n) ^ (2 : ℝ) ≤ R_diam ^ (2 : ℝ) :=
          (hU_sq n).trans ((hV_diam n).trans_eq (by simp [δ, htop]))
        have h12 := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 1 / 2)
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero,
          ENNReal.rpow_one, ENNReal.rpow_one] at h12
        exact h12
    refine iInf_le_of_le U (iInf_le_of_le hU_cov (iInf_le_of_le hU_R (tsum_le_tsum fun n ↦ ?_)))
    by_cases hne : (U n).Nonempty
    · obtain ⟨_, t, htV, rfl⟩ := hne
      rw [iSup_pos ⟨_, t, htV, rfl⟩, iSup_pos ⟨t, htV⟩, ENNReal.rpow_one]
      exact hU_sq n
    · rw [iSup_neg hne]; exact zero_le
  · have himg : ParabolicSpace.t '' (inrLM 1 '' A) = A := by
      ext t; simp
    calc volume A = volume (ParabolicSpace.t '' (inrLM 1 '' A)) := by rw [himg]
      _ ≤ μH[(2 : ℝ)] (inrLM 1 '' A) := volume_image_t_le_hausdorffMeasure_two (inrLM 1 '' A)

private lemma ediam_ex3Rect_le (k i : ℕ) (top : Bool) :
    ediam (ex3Rect k i top) ≤ ENNReal.ofReal √(ex3Rad (k + 1) ^ 2 + ex3Rad k / 2) := by
  refine ediam_le fun p₁ ⟨hx₁, ht₁⟩ p₂ ⟨hx₂, ht₂⟩ ↦ ?_
  rw [edist_dist, dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [homNorm_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · rw [sub_x, PiLp.sub_apply, Real.norm_eq_abs]
    cases top <;> {
      simp only [ex3RectX, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hx₁ hx₂
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.2 ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩) 2 }
  · rw [sub_t]
    exact abs_le.2 ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩

private lemma proj_verticalAxis_apply {n : ℕ} (p : ParabolicSpace n) :
    proj (verticalAxis n) p = inrLM n p.t := by
  have hbot : spatialSubmodule (verticalAxis n) = ⊥ := by
    ext x; simp [mem_spatialSubmodule, mem_verticalAxis]
  rw [proj_apply_of_verticalAxis_le le_rfl, hbot, Submodule.starProjection_bot]
  ext <;> simp

/-- Equation `\eqref{F}` of Example 8.4 (`main.tex` line 1132): for every compact set
$F \subseteq E$, $\mathcal{H}^2(F) = \mathcal{L}^1(\pi_t(F)) = \mathcal{H}^2(\pi_T(F))$. -/
theorem hausdorffMeasure_two_eq_volume_image_t_of_subset_ex3Set
    {F : Set (ParabolicSpace 1)} (hF_sub : F ⊆ ex3Set) (hF_comp : IsCompact F) :
    μH[(2 : ℝ)] F = volume (ParabolicSpace.t '' F) ∧
      μH[(2 : ℝ)] (proj (verticalAxis 1) '' F) = μH[(2 : ℝ)] F := by
  have hproj_eq : proj (verticalAxis 1) '' F = inrLM 1 '' (ParabolicSpace.t '' F) := by
    ext q; simp only [mem_image, proj_verticalAxis_apply]
    refine ⟨fun ⟨p, hpF, hpq⟩ ↦ ⟨p.t, ⟨p, hpF, rfl⟩, hpq⟩,
      fun ⟨_, ⟨p, hpF, rfl⟩, hpq⟩ ↦ ⟨p, hpF, hpq⟩⟩
  suffices heq : μH[(2 : ℝ)] F = volume (ParabolicSpace.t '' F) by
    exact ⟨heq, by rw [hproj_eq, hausdorffMeasure_two_inrLM_image, heq]⟩
  refine le_antisymm ?_ (volume_image_t_le_hausdorffMeasure_two F)
  let K : Set ℝ := ParabolicSpace.t '' F
  have hK_comp : IsCompact K := hF_comp.image continuous_t
  have hK_sub : K ⊆ Icc (0 : ℝ) 1 := by
    rw [← image_t_ex3Set]; exact image_mono hF_sub
  have hK_fin : volume K < ⊤ :=
    (measure_mono hK_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let η : ℝ := (ε : ℝ) / 4
  have hη_pos : 0 < η := by dsimp [η]; exact div_pos (NNReal.coe_pos.2 hε) four_pos
  have hlt_r : volume K < volume K + ENNReal.ofReal η :=
    ENNReal.lt_add_right hK_fin.ne (ENNReal.ofReal_pos.2 hη_pos).ne'
  obtain ⟨U, hKU, hU_open, hU_vol⟩ :=
    Measure.OuterRegular.outerRegular hK_comp.isClosed.measurableSet _ hlt_r
  classical
  have hleb : ∃ δ > (0 : ℝ), ∀ t ∈ K, Ioo (t - δ) (t + δ) ⊆ U := by
    rcases K.eq_empty_or_nonempty with hKemp | hKne
    · exact ⟨1, one_pos, fun _ ht ↦ False.elim (by rw [hKemp] at ht; exact ht)⟩
    have hball : ∀ t ∈ K, ∃ r > (0 : ℝ), ball t (2 * r) ⊆ U := fun t ht ↦ by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU_open t (hKU ht)
      exact ⟨r / 2, half_pos hr, fun z hz ↦ hsub (mem_ball.2 (by rw [mem_ball] at hz; linarith))⟩
    choose r_of hr_pos hr_sub using fun t : K ↦ hball t.1 t.2
    obtain ⟨I_fin, hIK, hI_cov⟩ := hK_comp.elim_nhds_subcover
      (fun t ↦ ball t (if ht : t ∈ K then r_of ⟨t, ht⟩ else 1))
      fun t ht ↦ Metric.ball_mem_nhds t (by rw [dite_eq_left ht]; exact hr_pos ⟨t, ht⟩)
    have hI_ne : I_fin.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨y, hyI, _⟩ := mem_iUnion₂.1 (hI_cov hx₀)
      exact ⟨y, hyI⟩
    let δ_fn (y : ℝ) : ℝ := if hy : y ∈ K then r_of ⟨y, hy⟩ else 1
    have hδ_fn_pos : ∀ y, 0 < δ_fn y := fun y ↦ by
      dsimp [δ_fn]; split_ifs with hy <;> [exact hr_pos ⟨y, hy⟩; exact one_pos]
    obtain ⟨y₀, hy₀I, hy₀_min⟩ := I_fin.exists_min_image δ_fn hI_ne
    refine ⟨δ_fn y₀, hδ_fn_pos y₀, fun t htK s hs ↦ ?_⟩
    obtain ⟨y, hyI, hty⟩ := mem_iUnion₂.1 (hI_cov htK)
    have hyK : y ∈ K := hIK y hyI
    have h1 : dist t y < r_of ⟨y, hyK⟩ := by simpa [hyK] using hty
    have h2 : δ_fn y₀ ≤ r_of ⟨y, hyK⟩ := by simpa [δ_fn, hyK] using hy₀_min y hyI
    have hdist_sy : dist s y < 2 * r_of ⟨y, hyK⟩ := by
      have hst : dist s t < δ_fn y₀ := by
        rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [dist_triangle s t y]
    exact hr_sub ⟨y, hyK⟩ (mem_ball.2 hdist_sy)
  obtain ⟨δ, hδ_pos, hδU⟩ := hleb
  have hU_fin : volume U < ⊤ := hU_vol.trans (ENNReal.add_lt_top.2 ⟨hK_fin, ENNReal.ofReal_lt_top⟩)
  rw [hausdorffMeasure_apply]
  refine iSup₂_le fun R_diam hR_diam ↦ ?_
  let r_cap : ℝ := if R_diam = ⊤ then 1 else R_diam.toReal ^ 2
  have hrcap_pos : 0 < r_cap := by
    dsimp [r_cap]; split_ifs with htop
    · exact one_pos
    · exact sq_pos_of_pos (ENNReal.toReal_pos hR_diam.ne' htop)
  let r_target : ℝ := min (min r_cap δ) (η / (2 * ((volume U).toReal + 1)))
  have hrt_pos : 0 < r_target :=
    lt_min (lt_min hrcap_pos hδ_pos) (div_pos hη_pos (by positivity))
  obtain ⟨m, hm_lt⟩ := (tendsto_order.1 tendsto_ex3Rad).2 r_target hrt_pos |>.exists
  have hrm_cap : ex3Rad m ≤ r_cap :=
    hm_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrm_δ : ex3Rad m < δ :=
    hm_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrm_η : 2 * ex3Rad m * (volume U).toReal ≤ η := by
    have h1 : ex3Rad m ≤ η / (2 * ((volume U).toReal + 1)) :=
      hm_lt.le.trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ((volume U).toReal + 1))).1 h1
    nlinarith [ENNReal.toReal_nonneg (a := volume U), ex3Rad_pos m]
  let h : ℝ := ex3Rad m / 2
  have hh_pos : 0 < h := half_pos (ex3Rad_pos m)
  let rectAt (ℓ : Fin (2 * ex3Count m)) : Set (ParabolicSpace 1) :=
    ex3Rect m (ℓ.1 / 2) (decide (ℓ.1 % 2 = 1))
  have hbase_eq : ∀ ℓ : Fin (2 * ex3Count m),
      ex3RectBaseT m (ℓ.1 / 2) (decide (ℓ.1 % 2 = 1)) = (ℓ.1 : ℝ) * h := fun ℓ ↦ by
    have hdiv : ℓ.1 = 2 * (ℓ.1 / 2) + ℓ.1 % 2 := (Nat.div_add_mod ℓ.1 2).symm
    have hmod : ℓ.1 % 2 = 0 ∨ ℓ.1 % 2 = 1 := Nat.mod_two_eq_zero_or_one ℓ.1
    rcases hmod with h0 | h1
    · have hcast : (ℓ.1 : ℝ) = 2 * ((ℓ.1 / 2 : ℕ) : ℝ) := by
        have : ℓ.1 = 2 * (ℓ.1 / 2) := by omega
        exact_mod_cast this
      simp [ex3RectBaseT, h0, h, hcast]; ring
    · have hcast : (ℓ.1 : ℝ) = 2 * ((ℓ.1 / 2 : ℕ) : ℝ) + 1 := by
        have : ℓ.1 = 2 * (ℓ.1 / 2) + 1 := by omega
        exact_mod_cast this
      simp [ex3RectBaseT, h1, h, hcast]; ring
  let Active : Finset (Fin (2 * ex3Count m)) :=
    Finset.univ.filter fun ℓ ↦ (rectAt ℓ ∩ F).Nonempty
  let U_seq (n : ℕ) : Set (ParabolicSpace 1) :=
    if hn : n < 2 * ex3Count m then
      if (⟨n, hn⟩ : Fin (2 * ex3Count m)) ∈ Active then rectAt ⟨n, hn⟩ else ∅
    else ∅
  have hU_cov : F ⊆ ⋃ n, U_seq n := fun p hpF ↦ by
    have hp1 : p ∈ ex3Level (m + 1) := mem_iInter.1 (hF_sub hpF) (m + 1)
    obtain ⟨i, hp'⟩ := mem_iUnion.1 (ex3Level_succ_subset_rects m hp1)
    obtain ⟨top, hrect⟩ := mem_iUnion.1 hp'
    let idx : ℕ := 2 * i.1 + cond top 1 0
    have hidx_lt : idx < 2 * ex3Count m := by
      cases top <;> { dsimp [idx, cond]; have := i.2; omega }
    have hdiv_idx : idx / 2 = i.1 := by cases top <;> { dsimp [idx, cond]; omega }
    have htop_idx : decide (idx % 2 = 1) = top := by
      cases top
      · exact decide_eq_false (by dsimp [idx, cond]; omega)
      · exact decide_eq_true (by dsimp [idx, cond]; omega)
    let ℓ : Fin (2 * ex3Count m) := ⟨idx, hidx_lt⟩
    have hp_ℓ : p ∈ rectAt ℓ := by dsimp [rectAt, ℓ]; rwa [hdiv_idx, htop_idx]
    have hℓ_act : ℓ ∈ Active := Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, ⟨p, hp_ℓ, hpF⟩⟩
    refine mem_iUnion.2 ⟨idx, ?_⟩
    dsimp only [U_seq]
    rw [dite_eq_left hidx_lt]
    change p ∈ if ℓ ∈ Active then rectAt ℓ else ∅
    rwa [ite_eq_left hℓ_act]
  have hdiam_ℓ : ∀ ℓ : Fin (2 * ex3Count m),
      ediam (rectAt ℓ) ≤ ENNReal.ofReal √((1 + 2 * ex3Rad m) * h) := fun ℓ ↦ by
    refine (ediam_ex3Rect_le m _ _).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    have hr1 : ex3Rad (m + 1) ≤ ex3Rad m :=
      (ex3Rad_succ_le_quarter m).trans (by linarith [ex3Rad_pos m])
    have hsq1 : ex3Rad (m + 1) ^ 2 ≤ ex3Rad m ^ 2 :=
      pow_le_pow_left₀ (ex3Rad_pos _).le hr1 2
    dsimp [h]; nlinarith
  have hdiam_R : ∀ n, ediam (U_seq n) ≤ R_diam := fun n ↦ by
    dsimp [U_seq]
    split_ifs with hn hact
    · refine (ediam_ex3Rect_le m _ _).trans ?_
      by_cases htop : R_diam = ⊤
      · rw [htop]; exact le_top
      · have hrcap_eq : r_cap = R_diam.toReal ^ 2 := by simp [r_cap, htop]
        have h1 : ex3Rad (m + 1) ^ 2 + ex3Rad m / 2 ≤ R_diam.toReal ^ 2 := by
          have hr1 : ex3Rad (m + 1) ≤ ex3Rad m / 4 := ex3Rad_succ_le_quarter m
          have hsq1 : ex3Rad (m + 1) ^ 2 ≤ (ex3Rad m / 4) ^ 2 :=
            pow_le_pow_left₀ (ex3Rad_pos _).le hr1 2
          have hrm1 := ex3Rad_le_one m
          have hrm_pos := ex3Rad_pos m
          have hle_rm : ex3Rad (m + 1) ^ 2 + ex3Rad m / 2 ≤ ex3Rad m := by nlinarith
          exact hle_rm.trans (hrm_cap.trans_eq hrcap_eq)
        have hsqrt := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq ENNReal.toReal_nonneg] at hsqrt
        exact (ENNReal.ofReal_le_ofReal hsqrt).trans_eq (ENNReal.ofReal_toReal htop)
    · simp
    · simp
  refine iInf_le_of_le U_seq (iInf_le_of_le hU_cov (iInf_le_of_le hdiam_R ?_))
  have htsum_le :
      (∑' n : ℕ, ⨆ (_ : (U_seq n).Nonempty), ediam (U_seq n) ^ (2 : ℝ)) ≤
        ∑ ℓ ∈ Active, ENNReal.ofReal ((1 + 2 * ex3Rad m) * h) := by
    rw [tsum_eq_sum (s := Finset.range (2 * ex3Count m)) fun n hn ↦ by
      have hge : ¬ n < 2 * ex3Count m := Finset.mem_range.not.1 hn
      simp [U_seq, hge]]
    rw [← Fin.sum_univ_eq_sum_range]
    have hterm : ∀ ℓ : Fin (2 * ex3Count m),
        (⨆ (_ : (U_seq ℓ.1).Nonempty), ediam (U_seq ℓ.1) ^ (2 : ℝ)) ≤
          if ℓ ∈ Active then ENNReal.ofReal ((1 + 2 * ex3Rad m) * h) else 0 := fun ℓ ↦ by
      simp only [U_seq, ℓ.2, ↓reduceDIte]
      split_ifs with hact
      · refine iSup_le fun _ ↦ ?_
        have hd := ENNReal.rpow_le_rpow (hdiam_ℓ ℓ) zero_le_two
        have hpos_arg : 0 ≤ (1 + 2 * ex3Rad m) * h :=
          mul_nonneg (by linarith [ex3Rad_pos m]) hh_pos.le
        rw [ENNReal.rpow_two, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg ((1 + 2 * ex3Rad m) * h)),
          Real.sq_sqrt hpos_arg] at hd
        rw [ENNReal.rpow_two]
        exact hd
      · simp
    refine (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans_eq ?_
    simp [Finset.sum_ite_mem]
  have hcard_vol : (Active.card : ℝ) * h ≤ (volume U).toReal := by
    let Ioo_of (ℓ : Fin (2 * ex3Count m)) : Set ℝ := Ioo ((ℓ.1 : ℝ) * h) (((ℓ.1 : ℝ) + 1) * h)
    have hdisj : (Active : Set (Fin (2 * ex3Count m))).PairwiseDisjoint Ioo_of := by
      intro ℓ₁ _ ℓ₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro t ⟨ht₁, ht₂⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : (ℓ₁.1 : ℝ) + 1 ≤ (ℓ₂.1 : ℝ) := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_right hle hh_pos.le
        linarith [ht₁.2, ht₂.1]
      · have hle : (ℓ₂.1 : ℝ) + 1 ≤ (ℓ₁.1 : ℝ) := by exact_mod_cast hgt
        have := mul_le_mul_of_nonneg_right hle hh_pos.le
        linarith [ht₂.2, ht₁.1]
    have hsub_U : (⋃ ℓ ∈ Active, Ioo_of ℓ) ⊆ U := by
      refine iUnion₂_subset fun ℓ hℓ t ht ↦ ?_
      obtain ⟨p₀, hp₀R, hp₀F⟩ := (Finset.mem_filter.1 hℓ).2
      have hp₀t : p₀.t ∈ Icc (ex3RectBaseT m (ℓ.1 / 2) (decide (ℓ.1 % 2 = 1)))
          (ex3RectBaseT m (ℓ.1 / 2) (decide (ℓ.1 % 2 = 1)) + ex3Rad m / 2) := hp₀R.2
      rw [hbase_eq ℓ] at hp₀t
      have hp₀K : p₀.t ∈ K := ⟨p₀, hp₀F, rfl⟩
      have h2h : ex3Rad m < δ := hrm_δ
      have hh_eq : h = ex3Rad m / 2 := rfl
      change (ℓ.1 : ℝ) * h < t ∧ t < ((ℓ.1 : ℝ) + 1) * h at ht
      exact hδU p₀.t hp₀K ⟨by linarith [ht.1, hp₀t.2, hh_eq], by linarith [ht.2, hp₀t.1, hh_eq]⟩
    have hvol_eq : ∑ ℓ ∈ Active, volume (Ioo_of ℓ) =
        ENNReal.ofReal ((Active.card : ℝ) * h) := by
      have h1 : ∀ ℓ ∈ Active, volume (Ioo_of ℓ) = ENNReal.ofReal h := fun ℓ _ ↦ by
        rw [Real.volume_Ioo]; ring_nf
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hle_U : ENNReal.ofReal ((Active.card : ℝ) * h) ≤ volume U := by
      rw [← hvol_eq, ← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo]
      exact measure_mono hsub_U
    exact (ENNReal.ofReal_le_iff_le_toReal hU_fin.ne).1 hle_U
  refine htsum_le.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hreal_le : (Active.card : ℝ) * ((1 + 2 * ex3Rad m) * h) ≤ (volume U).toReal + η := by
    have h1 : (Active.card : ℝ) * ((1 + 2 * ex3Rad m) * h) =
        (1 + 2 * ex3Rad m) * ((Active.card : ℝ) * h) := by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hcard_vol
      (by linarith [ex3Rad_pos m] : 0 ≤ 1 + 2 * ex3Rad m)
    linarith [hrm_η]
  calc ENNReal.ofReal ((Active.card : ℝ) * ((1 + 2 * ex3Rad m) * h))
      ≤ ENNReal.ofReal ((volume U).toReal + η) := ENNReal.ofReal_le_ofReal hreal_le
    _ = volume U + ENNReal.ofReal η := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη_pos.le, ENNReal.ofReal_toReal hU_fin.ne]
    _ ≤ volume K + ENNReal.ofReal η + ENNReal.ofReal η := by gcongr
    _ ≤ volume K + ε := by
        rw [add_assoc]
        gcongr
        rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by dsimp [η]; linarith [NNReal.coe_pos.2 hε])

private lemma hausdorffMeasure_two_ex3Set : μH[(2 : ℝ)] ex3Set = 1 := by
  rw [(hausdorffMeasure_two_eq_volume_image_t_of_subset_ex3Set Subset.rfl isCompact_ex3Set).1,
    image_t_ex3Set, Real.volume_Icc]
  norm_num

private lemma euclideanHausdorff_one_ex3Set_bounds :
    0 < euclideanHausdorff 1 ex3Set ∧ euclideanHausdorff 1 ex3Set < ⊤ := by
  constructor
  · have hlip : LipschitzWith 1 (fun z : ParabolicEuclidean 1 ↦ z.snd) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        have hsq : (z₁.snd - z₂.snd) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
          change (z₁.snd - z₂.snd) ^ 2 ≤ ‖z₁.fst - z₂.fst‖ ^ 2 + (z₁.snd - z₂.snd) ^ 2
          linarith [sq_nonneg ‖z₁.fst - z₂.fst‖]
        exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    have himg : (fun z : ParabolicEuclidean 1 ↦ z.snd) '' (toEuclidean '' ex3Set) = Icc 0 1 := by
      rw [← image_comp]
      exact image_t_ex3Set
    have hle := hlip.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one (toEuclidean '' ex3Set)
    rw [himg, ENNReal.coe_one, ENNReal.one_rpow, one_mul, MeasureTheory.hausdorffMeasure_real,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ← euclideanHausdorff_def] at hle
    exact zero_lt_one.trans_le hle
  · rw [euclideanHausdorff_def, hausdorffMeasure_apply]
    refine (iSup₂_le fun R_diam hR_diam ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := √2))
    let r_t : ℝ := if R_diam = ⊤ then 1 else R_diam.toReal / 2
    have hrt_pos : 0 < r_t := by
      dsimp [r_t]; split_ifs with htop
      · exact one_pos
      · exact half_pos (ENNReal.toReal_pos hR_diam.ne' htop)
    obtain ⟨k, hk_lt⟩ := (tendsto_order.1 tendsto_ex3Rad).2 r_t hrt_pos |>.exists
    let U_seq (n : ℕ) : Set (ParabolicEuclidean 1) :=
      if n < ex3Count k then toEuclidean '' ex3Square k n else ∅
    have hcov : toEuclidean '' ex3Set ⊆ ⋃ n, U_seq n := by
      rintro _ ⟨p, hpE, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hpE k)
      refine mem_iUnion.2 ⟨i.1, ?_⟩
      simp only [U_seq, i.2, ↓reduceIte]; exact ⟨p, hi, rfl⟩
    have hdiam_n : ∀ n < ex3Count k,
        ediam (toEuclidean '' ex3Square k n) ≤ ENNReal.ofReal (√2 * ex3Rad k) := fun n _ ↦ by
      refine ediam_le ?_
      rintro _ ⟨p₁, ⟨hx₁, ht₁⟩, rfl⟩ _ ⟨p₂, ⟨hx₂, ht₂⟩, rfl⟩
      rw [edist_dist, dist_eq_norm, ← map_sub]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖toEuclidean (p₁ - p₂)‖ ^ 2 ≤ (√2 * ex3Rad k) ^ 2 := by
        rw [norm_toEuclidean_sq, sub_x, sub_t, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
          PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
        have h1 : (p₁.x.ofLp 0 - p₂.x.ofLp 0) ^ 2 ≤ ex3Rad k ^ 2 :=
          sq_le_sq.2 (by
            rw [abs_of_pos (ex3Rad_pos k)]
            exact abs_le.2 ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩)
        have h2 : (p₁.t - p₂.t) ^ 2 ≤ ex3Rad k ^ 2 :=
          sq_le_sq.2 (by
            rw [abs_of_pos (ex3Rad_pos k)]
            exact abs_le.2 ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩)
        linarith
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg 2) (ex3Rad_pos k).le)).2
    have hdiam_R : ∀ n, ediam (U_seq n) ≤ R_diam := fun n ↦ by
      dsimp [U_seq]; split_ifs with hn
      · refine (hdiam_n n hn).trans ?_
        by_cases htop : R_diam = ⊤
        · rw [htop]; exact le_top
        · have hrt_eq : r_t = R_diam.toReal / 2 := by simp [r_t, htop]
          have hsqrt2 : √2 ≤ 2 := by
            conv_rhs => rw [← Real.sqrt_sq zero_le_two]
            exact Real.sqrt_le_sqrt (by norm_num)
          have h1 : √2 * ex3Rad k ≤ R_diam.toReal := by
            have := hk_lt.le.trans_eq hrt_eq; nlinarith [ex3Rad_pos k]
          exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_toReal htop)
      · simp
    refine iInf_le_of_le U_seq (iInf_le_of_le hcov (iInf_le_of_le hdiam_R ?_))
    rw [tsum_eq_sum (s := Finset.range (ex3Count k)) fun n hn ↦ by
      have : ¬ n < ex3Count k := Finset.mem_range.not.1 hn
      simp [U_seq, this]]
    calc (∑ n ∈ Finset.range (ex3Count k), ⨆ (_ : (U_seq n).Nonempty), ediam (U_seq n) ^ (1 : ℝ))
        ≤ ∑ _n ∈ Finset.range (ex3Count k), ENNReal.ofReal (√2 * ex3Rad k) :=
          Finset.sum_le_sum fun n hn ↦ iSup_le fun _ ↦ by
            rw [ENNReal.rpow_one]
            simpa only [U_seq, Finset.mem_range.1 hn, ↓reduceIte] using
              hdiam_n n (Finset.mem_range.1 hn)
      _ = ENNReal.ofReal √2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have hc : (ex3Count k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ex3Count_pos k).ne'
          dsimp [ex3Rad]; field_simp

private lemma isVerticallyParabolicRectifiable_ex3Set :
    IsVerticallyParabolicRectifiable 1 2 ex3Set := by
  let collarPiece (k i : ℕ) (top : Bool) : Set (ParabolicSpace 1) :=
    ex3Set ∩ ex3Rect k i top ∩
      ({p | p.t ≤ ex3RectBaseT k i top + ex3Rad k * √(ex3Rad k)} ∪
        {p | ex3RectBaseT k i top + ex3Rad k / 2 - ex3Rad k * √(ex3Rad k) ≤ p.t})
  let collarLevel (k : ℕ) : Set (ParabolicSpace 1) :=
    ⋃ (i : Fin (ex3Count k)) (top : Bool), collarPiece k i.1 top
  let E_bad : Set (ParabolicSpace 1) := ⋂ l : ℕ, ⋃ k ≥ l, collarLevel k
  have hpiece_le : ∀ (k : ℕ) (i : Fin (ex3Count k)) (top : Bool),
      μH[(2 : ℝ)] (collarPiece k i.1 top) ≤
        ENNReal.ofReal (2 * ex3Rad k * √(ex3Rad k)) := fun k i top ↦ by
    have hcl : IsClosed (collarPiece k i.1 top) :=
      ((isClosed_iInter isClosed_ex3Level).inter (isClosed_ex3Rect k i.1 top)).inter
        ((isClosed_le continuous_t continuous_const).union
          (isClosed_le continuous_const continuous_t))
    have hsub_ex3 : collarPiece k i.1 top ⊆ ex3Set := by
      rintro _ ⟨⟨hpE, _⟩, _⟩; exact hpE
    have hcomp : IsCompact (collarPiece k i.1 top) :=
      isCompact_ex3Set.of_isClosed_subset hcl hsub_ex3
    rw [(hausdorffMeasure_two_eq_volume_image_t_of_subset_ex3Set hsub_ex3 hcomp).1]
    let b := ex3RectBaseT k i.1 top
    let c := ex3Rad k * √(ex3Rad k)
    have hc_nn : 0 ≤ c := mul_nonneg (ex3Rad_pos k).le (Real.sqrt_nonneg _)
    have hsub : ParabolicSpace.t '' collarPiece k i.1 top ⊆
        Icc b (b + c) ∪ Icc (b + ex3Rad k / 2 - c) (b + ex3Rad k / 2) := by
      rintro _ ⟨p, ⟨⟨_, hpR⟩, hcol⟩, rfl⟩
      rcases hcol with hlo | hhi
      · exact Or.inl ⟨hpR.2.1, hlo⟩
      · exact Or.inr ⟨hhi, hpR.2.2⟩
    calc volume (ParabolicSpace.t '' collarPiece k i.1 top)
        ≤ volume (Icc b (b + c) ∪ Icc (b + ex3Rad k / 2 - c) (b + ex3Rad k / 2)) :=
          measure_mono hsub
      _ ≤ volume (Icc b (b + c)) + volume (Icc (b + ex3Rad k / 2 - c) (b + ex3Rad k / 2)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (2 * ex3Rad k * √(ex3Rad k)) := by
          rw [Real.volume_Icc, Real.volume_Icc]
          have h1 : b + c - b = c := by ring
          have h2 : b + ex3Rad k / 2 - (b + ex3Rad k / 2 - c) = c := by ring
          rw [h1, h2, ← ENNReal.ofReal_add hc_nn hc_nn]
          dsimp [c]; ring_nf
  have hlevel_le : ∀ k : ℕ,
      μH[(2 : ℝ)] (collarLevel k) ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k) := fun k ↦ by
    calc μH[(2 : ℝ)] (collarLevel k)
        ≤ ∑ i : Fin (ex3Count k), μH[(2 : ℝ)] (⋃ top : Bool, collarPiece k i.1 top) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin (ex3Count k), ∑ top : Bool, μH[(2 : ℝ)] (collarPiece k i.1 top) :=
          Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin (ex3Count k), ∑ _top : Bool,
            ENNReal.ofReal (2 * ex3Rad k * √(ex3Rad k)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun top _ ↦ hpiece_le k i top
      _ = ENNReal.ofReal (4 * √(ex3Rad k)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          have h2 : ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 := by
            rw [ENNReal.ofReal_ofNat, Nat.cast_ofNat]
          rw [← ENNReal.ofReal_natCast, h2, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg (ex3Count k))]
          congr 1
          have hc : (ex3Count k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ex3Count_pos k).ne'
          dsimp [ex3Rad]; field_simp; ring
      _ ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k) :=
          ENNReal.ofReal_le_ofReal (by linarith [sqrt_ex3Rad_le_pow k])
  have hbad_null : μH[(2 : ℝ)] E_bad = 0 := by
    have hle_l : ∀ l : ℕ, μH[(2 : ℝ)] E_bad ≤ ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ l) := fun l ↦ by
      have hsub : E_bad ⊆ ⋃ m : ℕ, collarLevel (l + m) := fun p hp ↦ by
        obtain ⟨k, hkl, hpk⟩ := mem_iUnion₂.1 (mem_iInter.1 hp l)
        exact mem_iUnion.2 ⟨k - l, by rwa [Nat.add_sub_of_le hkl]⟩
      calc μH[(2 : ℝ)] E_bad
          ≤ ∑' m : ℕ, μH[(2 : ℝ)] (collarLevel (l + m)) :=
            (measure_mono hsub).trans (measure_iUnion_le _)
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ (l + m)) :=
            tsum_le_tsum fun m ↦ hlevel_le (l + m)
        _ = ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ l) := by
            have hsum_r : Summable (fun m : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (l + m)) := by
              simp_rw [pow_add, ← mul_assoc]
              exact (summable_geometric_of_lt_one
                (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_r]
            congr 1
            simp_rw [pow_add, ← mul_assoc]
            rw [tsum_mul_left,
              tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
            ring
    have hlim : Tendsto (fun l : ℕ ↦ ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ l)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℕ ↦ 8 * (1 / 2 : ℝ) ^ l) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 8
      simpa using ENNReal.tendsto_ofReal h1
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle_l) zero_le
  have hgood_lg : IsVerticallyLGRectifiable 1 2 (ex3Set \ E_bad) := by
    refine isVerticallyLGRectifiable_of_pointwise_cone fun a ⟨haE, ha_not⟩ ↦ ?_
    have hvT : IsVerticalPlane 1 2 (verticalAxis 1) :=
      ⟨le_rfl, le_rfl, le_rfl, finrank_verticalAxis 1⟩
    refine ⟨verticalAxis 1, hvT, fun s ⟨hs0, hs1⟩ ↦ ?_⟩
    rw [mem_iInter, not_forall] at ha_not
    obtain ⟨l₀, ha_l₀⟩ := ha_not
    obtain ⟨l₁, hl₁⟩ := (tendsto_order.1
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)))).2 (s ^ 2) (sq_pos_of_pos hs0) |>.exists
    let K : ℕ := max (max l₀ l₁) 1
    have hK_l₀ : l₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have hK_l₁ : l₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    let r_star : ℝ := ex3Rad K / s
    have hr_pos : 0 < r_star := div_pos (ex3Rad_pos K) hs0
    refine ⟨r_star, hr_pos, fun q ⟨hqE, _⟩ hqa hdist ↦ ?_⟩
    have hd_pos : 0 < dist q a := dist_pos.2 hqa
    have hex_m : ∃ m : ℕ, ex3Rad (m + (K + 1)) / s < dist q a := by
      have htend : Tendsto (fun m : ℕ ↦ ex3Rad (m + (K + 1)) / s) atTop (𝓝 0) := by
        simpa using (tendsto_ex3Rad.comp (tendsto_add_atTop_nat (K + 1))).div_const s
      exact ((tendsto_order.1 htend).2 (dist q a) hd_pos).exists
    classical
    let m₀ : ℕ := Nat.find hex_m
    have hm₀_lt : ex3Rad (m₀ + (K + 1)) / s < dist q a := Nat.find_spec hex_m
    let k : ℕ := K + m₀
    have hk_K : K ≤ k := Nat.le_add_right K m₀
    have hk_l₀ : l₀ ≤ k := hK_l₀.trans hk_K
    have hrk1_lt : ex3Rad (k + 1) / s < dist q a := by
      have heq : m₀ + (K + 1) = k + 1 := by dsimp [k]; omega
      rwa [← heq]
    have hd_le_rk : dist q a ≤ ex3Rad k / s := by
      rcases Nat.eq_zero_or_pos m₀ with hm0 | hm_pos
      · have hk_eq : k = K := by dsimp [k]; rw [hm0, add_zero]
        rw [hk_eq]; exact hdist.le
      · have hprev := not_lt.1 (Nat.find_min hex_m (Nat.sub_lt hm_pos one_pos))
        have heq : (m₀ - 1) + (K + 1) = k := by dsimp [k]; omega
        rwa [heq] at hprev
    have hsqrt_rk_lt : √(ex3Rad k) < s ^ 2 := by
      calc √(ex3Rad k) ≤ (1 / 2 : ℝ) ^ k := sqrt_ex3Rad_le_pow k
        _ ≤ (1 / 2 : ℝ) ^ l₁ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (hK_l₁.trans hk_K)
        _ < s ^ 2 := hl₁
    have hqt_lt_collar : |q.t - a.t| < ex3Rad k * √(ex3Rad k) := by
      have h1 : |q.t - a.t| ≤ dist q a ^ 2 := dist_eq q a ▸ abs_t_le_homNorm_sq (q - a)
      have h2 : dist q a ^ 2 ≤ (ex3Rad k / s) ^ 2 := pow_le_pow_left₀ dist_nonneg hd_le_rk 2
      have h3 : (ex3Rad k / s) ^ 2 < ex3Rad k * √(ex3Rad k) := by
        rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hs0)]
        have hmul := mul_lt_mul_of_pos_left hsqrt_rk_lt (sq_pos_of_pos (ex3Rad_pos k))
        have hr_nn : 0 < ex3Rad k := ex3Rad_pos k
        have hsq_sqrt : √(ex3Rad k) * √(ex3Rad k) = ex3Rad k := Real.mul_self_sqrt hr_nn.le
        nlinarith [Real.sqrt_pos.2 hr_nn]
      exact (h1.trans h2).trans_lt h3
    obtain ⟨ia, hia'⟩ := mem_iUnion.1 (ex3Level_succ_subset_rects k (mem_iInter.1 haE (k + 1)))
    obtain ⟨topa, ha_rect⟩ := mem_iUnion.1 hia'
    have ha_not_col : a ∉ collarPiece k ia.1 topa := fun hcol ↦
      ha_l₀ (mem_iUnion₂.2 ⟨k, hk_l₀, mem_iUnion.2 ⟨ia, mem_iUnion.2 ⟨topa, hcol⟩⟩⟩)
    have ha_int : ex3RectBaseT k ia.1 topa + ex3Rad k * √(ex3Rad k) < a.t ∧
        a.t < ex3RectBaseT k ia.1 topa + ex3Rad k / 2 - ex3Rad k * √(ex3Rad k) := by
      by_contra hnot
      rw [not_and_or, not_lt, not_lt] at hnot
      exact ha_not_col ⟨⟨haE, ha_rect⟩, hnot⟩
    have hqt_open : ex3RectBaseT k ia.1 topa < q.t ∧
        q.t < ex3RectBaseT k ia.1 topa + ex3Rad k / 2 := by
      have habs := abs_lt.1 hqt_lt_collar
      exact ⟨by linarith [ha_int.1, habs.1], by linarith [ha_int.2, habs.2]⟩
    obtain ⟨iq, hiq'⟩ := mem_iUnion.1 (ex3Level_succ_subset_rects k (mem_iInter.1 hqE (k + 1)))
    obtain ⟨topq, hq_rect⟩ := mem_iUnion.1 hiq'
    have hsame : iq.1 = ia.1 ∧ topq = topa := by
      let idx_a : ℕ := 2 * ia.1 + cond topa 1 0
      let idx_q : ℕ := 2 * iq.1 + cond topq 1 0
      have hba : ex3RectBaseT k ia.1 topa = (idx_a : ℝ) * (ex3Rad k / 2) := by
        cases topa <;> { simp [idx_a, ex3RectBaseT]; ring }
      have hbq : ex3RectBaseT k iq.1 topq = (idx_q : ℝ) * (ex3Rad k / 2) := by
        cases topq <;> { simp [idx_q, ex3RectBaseT]; ring }
      have hidx_eq : idx_q = idx_a := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (idx_q : ℝ) + 1 ≤ (idx_a : ℝ) := by exact_mod_cast hlt
          have := mul_le_mul_of_nonneg_right hle (half_pos (ex3Rad_pos k)).le
          linarith [hq_rect.2.2, hqt_open.1, hba, hbq]
        · have hle : (idx_a : ℝ) + 1 ≤ (idx_q : ℝ) := by exact_mod_cast hgt
          have := mul_le_mul_of_nonneg_right hle (half_pos (ex3Rad_pos k)).le
          linarith [hq_rect.2.1, hqt_open.2, hba, hbq]
      cases topa <;> cases topq
      · dsimp [idx_a, idx_q, cond] at hidx_eq; exact ⟨by omega, rfl⟩
      · dsimp [idx_a, idx_q, cond] at hidx_eq; omega
      · dsimp [idx_a, idx_q, cond] at hidx_eq; omega
      · dsimp [idx_a, idx_q, cond] at hidx_eq; exact ⟨by omega, rfl⟩
    have hq_same : q ∈ ex3Rect k ia.1 topa := hsame.1 ▸ hsame.2 ▸ hq_rect
    have hdx_le : |q.x.ofLp 0 - a.x.ofLp 0| ≤ ex3Rad (k + 1) := by
      have hqx := hq_same.1; have hax := ha_rect.1
      cases topa <;> {
        simp only [ex3RectX, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hqx hax
        exact abs_le.2 ⟨by linarith [hqx.1, hax.2], by linarith [hqx.2, hax.1]⟩ }
    rw [mem_parabolicCone, proj_orthCompl_apply, proj_verticalAxis_apply]
    have hnorm_orth : ((q - a) - inrLM 1 (q - a).t).homNorm = |q.x.ofLp 0 - a.x.ofLp 0| := by
      rw [homNorm_def]
      have hsub_t : ((q - a) - inrLM 1 (q - a).t).t = 0 := by simp
      rw [hsub_t, abs_zero, add_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp only [sub_x, inrLM_x, sub_zero, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq_eq_abs _
    rw [hnorm_orth, ← dist_eq]
    exact hdx_le.trans_lt ((div_lt_iff₀ hs0).1 hrk1_lt |>.trans_eq (mul_comm _ _))
  rw [isVerticallyParabolicRectifiable_iff]
  refine isVerticallyLGRectifiable_iff.2 fun L hL ↦ ?_
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hgood_lg L hL
  refine ⟨S, hS_cnt, hS_G, ?_⟩
  have hsub : ex3Set \ ⋃₀ S ⊆ ((ex3Set \ E_bad) \ ⋃₀ S) ∪ E_bad := fun p ⟨hpE, hpS⟩ ↦ by
    by_cases hpB : p ∈ E_bad <;> [exact Or.inr hpB; exact Or.inl ⟨⟨hpE, hpB⟩, hpS⟩]
  exact measure_mono_null hsub (measure_union_null hS_cov hbad_null)

private lemma infDist_one_dim_parabolicEuclidean_one
    {P : Submodule ℝ (ParabolicEuclidean 1)} (hdim : finrank ℝ P = 1) :
    ∃ u ∈ P, ‖u‖ = 1 ∧ ∀ w : ParabolicEuclidean 1,
      Metric.infDist w (P : Set (ParabolicEuclidean 1)) =
        |w.fst.ofLp 0 * u.snd - w.snd * u.fst.ofLp 0| := by
  have hne : P ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨v, hvP, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : ParabolicEuclidean 1 := ‖v‖⁻¹ • v
  have huP : u ∈ P := P.smul_mem _ hvP
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hspan : (ℝ ∙ u) = P := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).2 huP)
    ((finrank_span_singleton hu_ne).trans hdim.symm)
  refine ⟨u, huP, hu_norm, fun w ↦ ?_⟩
  have hu_sq : u.fst.ofLp 0 ^ 2 + u.snd ^ 2 = 1 := by
    have h1 := WithLp.prod_norm_sq_eq_of_L2 u
    rw [hu_norm, one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs] at h1
    exact h1.symm
  have hproj_eq : P.starProjection w = ⟪u, w⟫ • u := by
    have horth : w - ⟪u, w⟫ • u ∈ Pᗮ := by
      rw [← hspan, Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_mul_norm, hu_norm, mul_one, mul_one, sub_self, mul_zero]
    have hdecomp : w = ⟪u, w⟫ • u + (w - ⟪u, w⟫ • u) := by abel
    conv_lhs => rw [hdecomp]
    rw [map_add, Submodule.starProjection_eq_self_iff.2 (P.smul_mem _ huP),
      (Submodule.starProjection_apply_eq_zero_iff _).2 horth, add_zero]
  have hnorm_rem : ‖w - P.starProjection w‖ =
      |w.fst.ofLp 0 * u.snd - w.snd * u.fst.ofLp 0| := by
    have hsq : ‖w - ⟪u, w⟫ • u‖ ^ 2 = (w.fst.ofLp 0 * u.snd - w.snd * u.fst.ofLp 0) ^ 2 := by
      have hin : ⟪u, w⟫ = u.fst.ofLp 0 * w.fst.ofLp 0 + u.snd * w.snd := by
        rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
        simp [mul_comm]
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, hin]
      calc (w.fst.ofLp 0 - (u.fst.ofLp 0 * w.fst.ofLp 0 + u.snd * w.snd) * u.fst.ofLp 0) ^ 2 +
              (w.snd - (u.fst.ofLp 0 * w.fst.ofLp 0 + u.snd * w.snd) * u.snd) ^ 2
          = (w.fst.ofLp 0 * u.snd - w.snd * u.fst.ofLp 0) ^ 2 +
              ((u.fst.ofLp 0 ^ 2 + u.snd ^ 2) - 1) *
                ((u.fst.ofLp 0 * w.fst.ofLp 0 + u.snd * w.snd) ^ 2 -
                  (w.fst.ofLp 0 ^ 2 + w.snd ^ 2)) := by ring
        _ = (w.fst.ofLp 0 * u.snd - w.snd * u.fst.ofLp 0) ^ 2 := by rw [hu_sq]; ring
    rw [hproj_eq, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  rw [← hnorm_rem]
  refine le_antisymm
    ((Metric.infDist_le_dist_of_mem (P.starProjection_apply_mem w)).trans_eq (dist_eq_norm w _)) ?_
  refine (Metric.le_infDist ⟨0, P.zero_mem⟩).2 fun z hz ↦ ?_
  rw [dist_eq_norm]
  have h_orth : w - P.starProjection w ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have h_mem : P.starProjection w - z ∈ P := P.sub_mem (P.starProjection_apply_mem w) hz
  have h_in : ⟪w - P.starProjection w, P.starProjection w - z⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal h_mem h_orth
  have hsq : ‖w - P.starProjection w‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
    have heq : w - z = (w - P.starProjection w) + (P.starProjection w - z) := by abel
    rw [heq]
    conv_rhs => rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_in, ← sq, ← sq]
    linarith [sq_nonneg ‖P.starProjection w - z‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma ex3Set_euclidean_cone_lower_bound
    {a : ParabolicSpace 1} (ha : a ∈ ex3Set)
    {P : Submodule ℝ (ParabolicEuclidean 1)} (hdim : finrank ℝ P = 1)
    {k : ℕ} (hk : 4 ≤ k) :
    ENNReal.ofReal (ex3Rad k / 8) ≤
      μH[(1 : ℝ)] {z ∈ (toEuclidean '' ex3Set) ∩ closedBall (toEuclidean a) (2 * ex3Rad k) |
        (1 / 32 : ℝ) * dist z (toEuclidean a) <
          Metric.infDist (z - toEuclidean a) (P : Set (ParabolicEuclidean 1))} := by
  have hb_ge : (64 : ℝ) ≤ ex3Branch k := by
    dsimp [ex3Branch]
    have : 64 ≤ 2 ^ (k + 2) :=
      (by norm_num : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hrk1_64 : ex3Rad (k + 1) ≤ ex3Rad k / 64 := by
    have hmul := ex3Rad_succ_mul k
    have hr1_pos := ex3Rad_pos (k + 1)
    nlinarith
  have hr_pos : 0 < ex3Rad k := ex3Rad_pos k
  obtain ⟨u, _, hu_norm, hinf_eq⟩ := infDist_one_dim_parabolicEuclidean_one hdim
  have hu_sq : u.fst.ofLp 0 ^ 2 + u.snd ^ 2 = 1 := by
    have h1 := WithLp.prod_norm_sq_eq_of_L2 u
    rw [hu_norm, one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs] at h1
    exact h1.symm
  let ux := u.fst.ofLp 0
  let ut := u.snd
  have hux_le1 : |ux| ≤ 1 := abs_le.2 (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ut]) zero_le_one)
  have hut_le1 : |ut| ≤ 1 := abs_le.2 (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ux]) zero_le_one)
  obtain ⟨ia, hia'⟩ := mem_iUnion.1 (ex3Level_succ_subset_rects k (mem_iInter.1 ha (k + 1)))
  obtain ⟨topa, ha_rect⟩ := mem_iUnion.1 hia'
  have ha_sq : a ∈ ex3Square k ia.1 := ex3Rect_subset_square k ia.1 topa ha_rect
  have hsq_ball : ∀ p ∈ ex3Square k ia.1,
      toEuclidean p ∈ closedBall (toEuclidean a) (2 * ex3Rad k) := fun p hp ↦ by
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    have hsq : ‖toEuclidean (p - a)‖ ^ 2 ≤ (2 * ex3Rad k) ^ 2 := by
      rw [norm_toEuclidean_sq, sub_x, sub_t, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1 : (p.x.ofLp 0 - a.x.ofLp 0) ^ 2 ≤ ex3Rad k ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_pos hr_pos]
          exact abs_le.2 ⟨by linarith [hp.1.1, ha_sq.1.2], by linarith [hp.1.2, ha_sq.1.1]⟩)
      have h2 : (p.t - a.t) ^ 2 ≤ ex3Rad k ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_pos hr_pos]
          exact abs_le.2 ⟨by linarith [hp.2.1, ha_sq.2.2], by linarith [hp.2.2, ha_sq.2.1]⟩)
      nlinarith [sq_nonneg (ex3Rad k)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  let TargetSet : Set (ParabolicEuclidean 1) :=
    {z ∈ (toEuclidean '' ex3Set) ∩ closedBall (toEuclidean a) (2 * ex3Rad k) |
      (1 / 32 : ℝ) * dist z (toEuclidean a) <
        Metric.infDist (z - toEuclidean a) (P : Set (ParabolicEuclidean 1))}
  have hmeas_snd : ∀ J : Set ℝ, J ⊆ (fun z : ParabolicEuclidean 1 ↦ z.snd) '' TargetSet →
      volume J ≤ μH[(1 : ℝ)] TargetSet := fun J hJ ↦ by
    have hlip : LipschitzWith 1 (fun z : ParabolicEuclidean 1 ↦ z.snd) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        have hsq : (z₁.snd - z₂.snd) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
          change (z₁.snd - z₂.snd) ^ 2 ≤ ‖z₁.fst - z₂.fst‖ ^ 2 + (z₁.snd - z₂.snd) ^ 2
          linarith [sq_nonneg ‖z₁.fst - z₂.fst‖]
        exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    rw [← MeasureTheory.hausdorffMeasure_real]
    exact (measure_mono hJ).trans (by
      simpa using hlip.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one TargetSet)
  by_cases hux_case : (1 / 4 : ℝ) ≤ |ux|
  · let b := ex3RectBaseT k ia.1 topa
    let J : Set ℝ := if a.t ≤ b + ex3Rad k / 4 then
      Icc (a.t + ex3Rad k / 8) (a.t + ex3Rad k / 4)
    else
      Icc (a.t - ex3Rad k / 4) (a.t - ex3Rad k / 8)
    have hJ_vol : volume J = ENNReal.ofReal (ex3Rad k / 8) := by
      dsimp [J]; split_ifs <;> { rw [Real.volume_Icc]; ring_nf }
    rw [← hJ_vol]
    refine hmeas_snd J fun t htJ ↦ ?_
    have ht_rect : t ∈ Icc b (b + ex3Rad k / 2) := by
      dsimp [J] at htJ
      split_ifs at htJ with hmid
      · exact ⟨by linarith [ha_rect.2.1, htJ.1], by linarith [hmid, htJ.2]⟩
      · exact ⟨by linarith [hmid, htJ.1], by linarith [ha_rect.2.2, htJ.2]⟩
    have hwt_bounds : ex3Rad k / 8 ≤ |t - a.t| ∧ |t - a.t| ≤ ex3Rad k / 4 := by
      dsimp [J] at htJ
      split_ifs at htJ
      · rw [abs_of_nonneg (by linarith [htJ.1])]
        exact ⟨by linarith [htJ.1], by linarith [htJ.2]⟩
      · rw [abs_of_nonpos (by linarith [htJ.2])]
        exact ⟨by linarith [htJ.2], by linarith [htJ.1]⟩
    obtain ⟨p, ⟨hpE, hpR⟩, hpt⟩ := exists_mem_ex3Set_inter_rect ia.2 topa ht_rect
    refine ⟨toEuclidean p, ⟨⟨⟨p, hpE, rfl⟩,
      hsq_ball p (ex3Rect_subset_square k ia.1 topa hpR)⟩, ?_⟩, hpt⟩
    rw [hinf_eq, dist_eq_norm]
    have hwx_le : |p.x.ofLp 0 - a.x.ofLp 0| ≤ ex3Rad (k + 1) := by
      have hpx := hpR.1; have hax := ha_rect.1
      cases topa <;> {
        simp only [ex3RectX, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hpx hax
        exact abs_le.2 ⟨by linarith [hpx.1, hax.2], by linarith [hpx.2, hax.1]⟩ }
    have hnorm_w : ‖toEuclidean p - toEuclidean a‖ ≤ (3 / 8) * ex3Rad k := by
      rw [← map_sub]
      have hsq : ‖toEuclidean (p - a)‖ ^ 2 ≤ ((3 / 8) * ex3Rad k) ^ 2 := by
        rw [norm_toEuclidean_sq, sub_x, sub_t, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
          PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hpt]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hwx_le.trans hrk1_64) 2
        have h2 := pow_le_pow_left₀ (abs_nonneg _) hwt_bounds.2 2
        rw [sq_abs] at h1 h2; nlinarith [sq_nonneg (ex3Rad k)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hlo_inf : ex3Rad k / 64 ≤
        |(toEuclidean p - toEuclidean a).fst.ofLp 0 * ut -
          (toEuclidean p - toEuclidean a).snd * ux| := by
      have htri := abs_sub_abs_le_abs_sub
        ((p.t - a.t) * ux) ((p.x.ofLp 0 - a.x.ofLp 0) * ut)
      rw [abs_sub_comm ((p.t - a.t) * ux), abs_mul, abs_mul] at htri
      have h1 : ex3Rad k / 32 ≤ |p.t - a.t| * |ux| := by
        rw [hpt]; nlinarith [hwt_bounds.1, hux_case]
      have h2 : |p.x.ofLp 0 - a.x.ofLp 0| * |ut| ≤ ex3Rad k / 64 := by
        nlinarith [hwx_le, hrk1_64, hut_le1, abs_nonneg (p.x.ofLp 0 - a.x.ofLp 0)]
      change _ ≤ |(p.x.ofLp 0 - a.x.ofLp 0) * ut - (p.t - a.t) * ux|
      linarith
    dsimp only [ux, ut] at hlo_inf
    linarith [hr_pos]
  · push Not at hux_case
    have hut_ge : (3 / 4 : ℝ) ≤ |ut| := by
      have hux2 : ux ^ 2 < 1 / 16 := by
        rw [← sq_abs]
        exact (pow_lt_pow_left₀ hux_case (abs_nonneg _) two_ne_zero).trans_eq (by norm_num)
      have hut2 : (3 / 4 : ℝ) ^ 2 ≤ ut ^ 2 := by linarith [hu_sq]
      rw [← sq_abs ut] at hut2
      exact (abs_le_of_sq_le_sq' hut2 (abs_nonneg ut)).2
    let topb : Bool := !topa
    let b' := ex3RectBaseT k ia.1 topb
    let J : Set ℝ := Icc b' (b' + ex3Rad k / 2)
    have hJ_vol : volume J = ENNReal.ofReal (ex3Rad k / 2) := by
      rw [Real.volume_Icc]; ring_nf
    refine (ENNReal.ofReal_le_ofReal (by linarith : ex3Rad k / 8 ≤ ex3Rad k / 2)).trans
      (hJ_vol ▸ hmeas_snd J fun t htJ ↦ ?_)
    obtain ⟨p, ⟨hpE, hpR⟩, hpt⟩ := exists_mem_ex3Set_inter_rect ia.2 topb htJ
    have hp_sq : p ∈ ex3Square k ia.1 := ex3Rect_subset_square k ia.1 topb hpR
    refine ⟨toEuclidean p, ⟨⟨⟨p, hpE, rfl⟩, hsq_ball p hp_sq⟩, ?_⟩, hpt⟩
    rw [hinf_eq, dist_eq_norm]
    have hwx_ge : (31 / 32 : ℝ) * ex3Rad k ≤ |p.x.ofLp 0 - a.x.ofLp 0| := by
      have hpx := hpR.1; have hax := ha_rect.1
      cases topa
      · simp only [topb, Bool.not_false, ex3RectX, Bool.false_eq_true, ↓reduceIte,
          mem_Icc] at hpx hax
        exact le_trans (by linarith [hpx.1, hax.2, hrk1_64]) (le_abs_self _)
      · simp only [topb, Bool.not_true, ex3RectX, Bool.false_eq_true, ↓reduceIte,
          mem_Icc] at hpx hax
        exact le_trans (by linarith [hax.1, hpx.2, hrk1_64]) (neg_le_abs _)
    have hwt_le : |p.t - a.t| ≤ ex3Rad k :=
      abs_le.2 ⟨by linarith [hp_sq.2.1, ha_sq.2.2], by linarith [hp_sq.2.2, ha_sq.2.1]⟩
    have hnorm_w : ‖toEuclidean p - toEuclidean a‖ ≤ 2 * ex3Rad k := by
      simpa [mem_closedBall, dist_eq_norm] using hsq_ball p hp_sq
    have hlo_inf : ex3Rad k / 4 <
        |(toEuclidean p - toEuclidean a).fst.ofLp 0 * ut -
          (toEuclidean p - toEuclidean a).snd * ux| := by
      have htri := abs_sub_abs_le_abs_sub
        ((p.x.ofLp 0 - a.x.ofLp 0) * ut) ((p.t - a.t) * ux)
      rw [abs_mul, abs_mul] at htri
      have h1 : (93 / 128 : ℝ) * ex3Rad k ≤ |p.x.ofLp 0 - a.x.ofLp 0| * |ut| := by
        nlinarith [hwx_ge, hut_ge]
      have h2 : |p.t - a.t| * |ux| ≤ (1 / 4 : ℝ) * ex3Rad k := by
        nlinarith [hwt_le, hux_case.le, abs_nonneg (p.t - a.t)]
      change _ < |(p.x.ofLp 0 - a.x.ofLp 0) * ut - (p.t - a.t) * ux|
      linarith
    dsimp only [ux, ut] at hlo_inf
    linarith

private lemma not_isEuclideanApproxTangentPlaneAt_ex3Set
    {a : ParabolicSpace 1} (ha : a ∈ ex3Set)
    (V : Submodule ℝ (ParabolicSpace 1)) :
    ¬ IsEuclideanApproxTangentPlaneAt 1 1 ex3Set a V := by
  rw [isEuclideanApproxTangentPlaneAt_iff]
  rintro ⟨hP_dim, _, hP_cone⟩
  have hlim := hP_cone (1 / 32) (by positivity)
  have hr_tend : Tendsto (fun k : ℕ ↦ 2 * ex3Rad k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_ex3Rad.const_mul 2)
      (Eventually.of_forall fun k ↦ mul_pos two_pos (ex3Rad_pos k))
  have hlim_k := hlim.comp hr_tend
  let ω₁ : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) / 2 ^ 1
  have hω0 : ω₁ ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero 1
  have hωtop : ω₁ ≠ ⊤ := EuclideanSpace.volume_ball_div_two_pow_ne_top 1
  have hge_k : ∀ᶠ k in atTop,
      (1 / 32 : ℝ≥0∞) ≤
        μHE[1] {z ∈ (toEuclidean '' ex3Set) ∩ closedBall (toEuclidean a) (2 * ex3Rad k) |
          (1 / 32 : ℝ) * dist z (toEuclidean a) <
            Metric.infDist (z - toEuclidean a) (toEuclideanSubmodule V : Set _)} /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * ex3Rad k)) :=
    eventually_atTop.2 ⟨4, fun k hk ↦ by
      have hrk_pos : 0 < ex3Rad k := ex3Rad_pos k
      have hvol : volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * ex3Rad k)) =
          ω₁ * ENNReal.ofReal (4 * ex3Rad k) := by
        rw [EuclideanSpace.volume_closedBall_eq_div_mul 0 (by positivity : 0 ≤ 2 * ex3Rad k),
          Nat.cast_one, ENNReal.rpow_one]
        congr 2; ring
      have hnum : ω₁ * ENNReal.ofReal (ex3Rad k / 8) ≤
          μHE[1] {z ∈ (toEuclidean '' ex3Set) ∩ closedBall (toEuclidean a) (2 * ex3Rad k) |
            (1 / 32 : ℝ) * dist z (toEuclidean a) <
              Metric.infDist (z - toEuclidean a) (toEuclideanSubmodule V : Set _)} := by
        rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, Nat.cast_one, smul_apply,
          smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (ex3Set_euclidean_cone_lower_bound ha hP_dim hk) zero_le
      have hden0 : ω₁ * ENNReal.ofReal (4 * ex3Rad k) ≠ 0 :=
        mul_ne_zero hω0 (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hdentop : ω₁ * ENNReal.ofReal (4 * ex3Rad k) ≠ ⊤ :=
        ENNReal.mul_ne_top hωtop ENNReal.ofReal_ne_top
      rw [hvol, ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl hdentop)]
      refine le_trans ?_ hnum
      have h32 : (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [mul_left_comm, h32, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith)) zero_le⟩
  have hle0 : (1 / 32 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hlim_k hge_k
  exact (by norm_num : (0 : ℝ≥0∞) < 1 / 32).not_ge hle0

private lemma not_isEuclideanRectifiable_ex3Set :
    ¬ IsEuclideanRectifiable 1 1 ex3Set := by
  intro hrect
  let M : Set (ParabolicEuclidean 1) := toEuclidean '' ex3Set
  have hM_rect : TauCeti.CountablyRectifiable 1 M := isEuclideanRectifiable_iff.1 hrect
  have hM_comp : IsCompact M := isCompact_ex3Set.image toEuclidean.continuous
  have hMm : NullMeasurableSet M μHE[1] := hM_comp.isClosed.measurableSet.nullMeasurableSet
  obtain ⟨he_pos, he_lt⟩ := euclideanHausdorff_one_ex3Set_bounds
  have hM_pos : 0 < μHE[1] M := by
    rw [pos_iff_ne_zero, ne_eq, MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff,
      Nat.cast_one, ← euclideanHausdorff_def]
    exact he_pos.ne'
  have hM_fin : μHE[1] M < ⊤ := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_lt_top_iff, Nat.cast_one,
      ← euclideanHausdorff_def]
    exact he_lt
  have : IsFiniteMeasure (μHE[1].restrict M) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hdens_M := hM_rect.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hMm
  obtain ⟨A, f, hAm, hbi, hcov⟩ := hM_rect.exists_bilipschitz_cover
  choose K Lf hLip hAnti using hbi
  have hSm : ∀ i, MeasurableSet (f i '' A i) := fun i ↦
    (hAm i).image_of_continuousOn_injOn (hLip i).continuous.continuousOn
      (injOn_iff_injective.2 (hAnti i).injective)
  have hae_patch : ∀ i : ℕ, ∀ᵐ y ∂(μHE[1] : Measure (ParabolicEuclidean 1)),
      y ∈ f i '' A i → ∃ P : Submodule ℝ (ParabolicEuclidean 1),
        finrank ℝ P = 1 ∧ ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f i '' A i, dist z y < r →
          Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y := fun i ↦ by
    simpa only [finrank_euclideanSpace_fin] using
      (hLip i).lipschitzOnWith.ae_exists_submodule_forall_infDist_le (hAnti i)
  have hzero_diff : ∀ i : ℕ, ∀ᵐ x ∂(μHE[1] : Measure (ParabolicEuclidean 1)),
      x ∉ M \ (f i '' A i) → Tendsto (fun r ↦
        μHE[1] ((M \ (f i '' A i)) ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have : IsLocallyFiniteMeasure (μHE[1].restrict (M \ (f i '' A i))) := by
      have hfin_i : (μHE[1].restrict (M \ (f i '' A i))) univ < ⊤ := by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono sdiff_subset).trans_lt hM_fin
      have : IsFiniteMeasure (μHE[1].restrict (M \ (f i '' A i))) := ⟨hfin_i⟩
      infer_instance
    exact
      TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure
        1 (hMm.diff (hSm i).nullMeasurableSet)
  have hpiece_null : ∀ i, μHE[1] (M ∩ f i '' A i) = 0 := fun i ↦ by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_patch i, hzero_diff i, hdens_M] with y hpatch hdiff hdens ⟨hyM, hyS⟩
    obtain ⟨a, haE, rfl⟩ := hyM
    obtain ⟨P, hP_dim, hP_cone⟩ := hpatch hyS
    have htanP : MeasureTheory.IsApproximateTangentPlaneAt 1 M (toEuclidean a) P := by
      refine ⟨hP_dim, by rw [(hdens ⟨a, haE, rfl⟩).limsup_eq]; exact zero_lt_one, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hlocal⟩ := hP_cone ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hdiff fun h ↦ h.2 hyS) (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)] with r hr
      gcongr
      intro z hz
      refine ⟨⟨hz.1.1, fun hzS ↦ ?_⟩, hz.1.2⟩
      exact (not_lt_of_ge (hlocal z hzS ((mem_closedBall.1 hz.1.2).trans_lt hr))) hz.2
    let V : Submodule ℝ (ParabolicSpace 1) := P.comap toEuclidean.toLinearMap
    have hVE : toEuclideanSubmodule V = P := by
      ext z; rw [mem_toEuclideanSubmodule]; simp [V]
    exact not_isEuclideanApproxTangentPlaneAt_ex3Set haE V
      (by rw [isEuclideanApproxTangentPlaneAt_iff, hVE]; exact htanP)
  have hM_sub : M ⊆ (M \ ⋃ i, f i '' A i) ∪ ⋃ i, (M ∩ f i '' A i) := fun y hyM ↦ by
    by_cases hyU : y ∈ ⋃ i, f i '' A i
    · obtain ⟨i, hyi⟩ := mem_iUnion.1 hyU
      exact Or.inr (mem_iUnion.2 ⟨i, hyM, hyi⟩)
    · exact Or.inl ⟨hyM, hyU⟩
  exact hM_pos.ne'
    (measure_mono_null hM_sub (measure_union_null hcov (measure_iUnion_null hpiece_null)))

/-- **Example 8.4 (`\label{ex3}`, `main.tex` lines 1112–1150)**: there exists a compact vertically
parabolic $2$-rectifiable set $E \subseteq \mathbb{P}^1$ with $0 < \mathcal{H}^2(E) < \infty$ and
$0 < \mathcal{H}^1_E(E) < \infty$ that has no Euclidean approximate tangent $1$-plane at any of its
points and is not Euclidean $1$-rectifiable. -/
theorem exists_compact_verticallyParabolicRectifiable_not_isEuclideanRectifiable :
    ∃ E : Set (ParabolicSpace 1),
      IsCompact E ∧
      IsVerticallyParabolicRectifiable 1 2 E ∧
      0 < μH[(2 : ℝ)] E ∧ μH[(2 : ℝ)] E < ⊤ ∧
      0 < euclideanHausdorff 1 E ∧ euclideanHausdorff 1 E < ⊤ ∧
      (∀ a ∈ E, ∀ V : Submodule ℝ (ParabolicSpace 1),
        ¬ IsEuclideanApproxTangentPlaneAt 1 1 E a V) ∧
      ¬ IsEuclideanRectifiable 1 1 E := by
  obtain ⟨he_pos, he_lt⟩ := euclideanHausdorff_one_ex3Set_bounds
  refine ⟨ex3Set, isCompact_ex3Set, isVerticallyParabolicRectifiable_ex3Set, ?_, ?_,
    he_pos, he_lt, fun a ha V ↦ not_isEuclideanApproxTangentPlaneAt_ex3Set ha V,
    not_isEuclideanRectifiable_ex3Set⟩
  · rw [hausdorffMeasure_two_ex3Set]; exact zero_lt_one
  · rw [hausdorffMeasure_two_ex3Set]; exact ENNReal.one_lt_top

end Example8_4

end

end ParabolicSpace

end Papers.arxiv_2103_16401
