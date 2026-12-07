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

public import Papers.arxiv_2103_16401.ApproxTangentPlanes

import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Cantor-Type Euclidean Rectifiable Counterexample (Example 8.3)

Formalization of Example 8.3 (`\label{ex1}`, `main.tex` lines 1079–1108) in Section 8
(`\label{example}`) of Pertti Mattila, *Parabolic rectifiability, tangent planes and tangent
measures* (`arXiv:2103.16401v4`):

* `ParabolicSpace.exists_compact_euclideanRectifiable_not_isParabolicRectifiable`: for
  $1 \le m \le n$, there exists a compact Euclidean $m$-rectifiable set $E \subset \mathbb{P}^n$
  with $0 < \mathcal{H}^m_E(E) < \infty$ and $0 < \mathcal{H}^m(E) < \infty$ that is not parabolic
  $m$-rectifiable.

Note that in `main.tex` lines 1091–1093, the intermediate uniform lower bound `\eqref{ex1eq}` does
not hold across all intermediate radii $0 < r < 1$ when $n_k \to \infty$; the formalization proves
non-parabolic rectifiability directly along the scale sequence $R_k = 2 r_k \to 0^+$ against cone
densities (`ae_cone_density_zero_of_isParabolicLipRectifiableWith`).
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 0. Shared Spatial Box Projection and Coordinate Helpers -/

section SharedBoxHelpers

private def idxLt {n m : ℕ} (hmn : m ≤ n) (j : Fin (m - 1)) : Fin n :=
  ⟨j.1, lt_of_lt_of_le j.2 (le_trans (Nat.sub_le m 1) hmn)⟩

private def idxLast {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) : Fin n :=
  ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm1 zero_lt_one) hmn⟩

private noncomputable def coordProjX {n m : ℕ} (hm : m ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ x.ofLp (Fin.castLE hm i))

private noncomputable def coordProjXPad {n m : ℕ} (_hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if hj : j.1 < m then u.ofLp ⟨j.1, hj⟩ else 0)

@[simp] private lemma coordProjX_apply {n m : ℕ} (hm : m ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (coordProjX hm x).ofLp i = x.ofLp (Fin.castLE hm i) := rfl

private lemma coordProjXPad_lt {n m : ℕ} (hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) {j : Fin n} (hj : j.1 < m) :
    (coordProjXPad hm u).ofLp j = u.ofLp ⟨j.1, hj⟩ := by
  simp [coordProjXPad, hj]

private lemma coordProjXPad_ge {n m : ℕ} (hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) {j : Fin n} (hj : m ≤ j.1) :
    (coordProjXPad hm u).ofLp j = 0 := by
  simp [coordProjXPad, not_lt.2 hj]

@[simp] private lemma coordProjX_coordProjXPad {n m : ℕ} (hm : m ≤ n)
    (u : EuclideanSpace ℝ (Fin m)) : coordProjX hm (coordProjXPad hm u) = u := by
  ext i; simp [coordProjXPad, i.2]

private lemma sum_eq_sum_castLE {n m : ℕ} (hm : m ≤ n) {f : Fin n → ℝ}
    (hf : ∀ j : Fin n, m ≤ j.1 → f j = 0) :
    (∑ j : Fin n, f j) = ∑ i : Fin m, f (Fin.castLE hm i) := by
  rw [← Finset.sum_image (f := f) (g := Fin.castLE hm)
    fun a _ b _ h ↦ Fin.castLE_injective hm h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  by_cases hlt : j.1 < m
  · exact False.elim (hj (Finset.mem_image.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩))
  · exact hf j (not_lt.1 hlt)

private lemma sum_fin_split {m : ℕ} (hm1 : 1 ≤ m) (f : Fin m → ℝ) :
    (∑ i : Fin m, f i) =
      (∑ j : Fin (m - 1), f (idxLt le_rfl j)) + f (idxLast hm1 le_rfl) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact Fin.sum_univ_castSucc f

private lemma prod_fin_split {m : ℕ} (hm1 : 1 ≤ m) (f : Fin m → ℝ≥0∞) :
    (∏ i : Fin m, f i) =
      (∏ j : Fin (m - 1), f (idxLt le_rfl j)) * f (idxLast hm1 le_rfl) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact Fin.prod_univ_castSucc f

private lemma sum_eq_sum_split {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) {f : Fin n → ℝ}
    (hf : ∀ j : Fin n, m ≤ j.1 → f j = 0) :
    (∑ j : Fin n, f j) = (∑ j : Fin (m - 1), f (idxLt hm j)) + f (idxLast hm1 hm) :=
  (sum_eq_sum_castLE hm hf).trans (sum_fin_split hm1 fun i ↦ f (Fin.castLE hm i))

private lemma norm_coordProjX_le {n m : ℕ} (hm : m ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordProjX hm x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have heq : (∑ i : Fin m, ‖(coordProjX hm x).ofLp i‖ ^ 2) =
      ∑ i : Fin m, ‖x.ofLp (Fin.castLE hm i)‖ ^ 2 := rfl
  rw [heq, ← Finset.sum_image (f := fun j : Fin n ↦ ‖x.ofLp j‖ ^ 2) (g := Fin.castLE hm)
    fun a _ b _ h ↦ Fin.castLE_injective hm h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma norm_fst_le_parabolicEuclidean {n : ℕ} (z : ParabolicEuclidean n) :
    ‖z.fst‖ ≤ ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg z.fst), ← Real.sqrt_sq (norm_nonneg z)]
  refine Real.sqrt_le_sqrt ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma lipschitzWith_coordProjX_parabolic {n m : ℕ} (hm : m ≤ n) :
    LipschitzWith 1 (fun p : ParabolicSpace n ↦ coordProjX hm p.x) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq]
    have hsub : coordProjX hm p.x - coordProjX hm q.x = coordProjX hm (p.x - q.x) := by
      ext i; simp
    rw [hsub]
    exact (norm_coordProjX_le hm (p.x - q.x)).trans (norm_x_le_homNorm (p - q))

private lemma lipschitzWith_coordProjX_eucl {n m : ℕ} (hm : m ≤ n) :
    LipschitzWith 1 (fun z : ParabolicEuclidean n ↦ coordProjX hm z.fst) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : coordProjX hm z₁.fst - coordProjX hm z₂.fst =
        coordProjX hm (z₁.fst - z₂.fst) := by
      ext i; simp
    rw [hsub]
    exact (norm_coordProjX_le hm (z₁.fst - z₂.fst)).trans
      (norm_fst_le_parabolicEuclidean (z₁ - z₂))

private noncomputable def euclOmega (m : ℕ) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) / 2 ^ m).toReal

private lemma euclOmega_pos (m : ℕ) : 0 < euclOmega m :=
  ENNReal.toReal_pos (EuclideanSpace.volume_ball_div_two_pow_ne_zero m)
    (EuclideanSpace.volume_ball_div_two_pow_ne_top m)

private lemma ofReal_euclOmega (m : ℕ) :
    ENNReal.ofReal (euclOmega m) = volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) / 2 ^ m :=
  ENNReal.ofReal_toReal (EuclideanSpace.volume_ball_div_two_pow_ne_top m)

private lemma hausdorffMeasure_box_ge {n m : ℕ} (hm : m ≤ n) (s : Fin m → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) {B : Set (ParabolicSpace n)}
    (hsub : {u : EuclideanSpace ℝ (Fin m) | ∀ i, u.ofLp i ∈ s i} ⊆
      coordProjX hm '' (ParabolicSpace.x '' B)) :
    (ENNReal.ofReal (euclOmega m))⁻¹ * (∏ i, volume (s i)) ≤ μH[(m : ℝ)] B ∧
      (ENNReal.ofReal (euclOmega m))⁻¹ * (∏ i, volume (s i)) ≤ euclideanHausdorff (m : ℝ) B := by
  let U : Set (EuclideanSpace ℝ (Fin m)) := {u | ∀ i, u.ofLp i ∈ s i}
  have hU_eq : U = (@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹' (Set.pi univ s) := by ext u; simp [U]
  have hU_vol : volume U = ∏ i, volume (s i) := by
    rw [hU_eq, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
      (MeasurableSet.univ_pi hs).nullMeasurableSet, volume_pi_pi]
  have hsmul := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure m) U)
  rw [smul_apply, smul_eq_mul, ← ofReal_euclOmega m, hU_vol] at hsmul
  have hω0 : ENNReal.ofReal (euclOmega m) ≠ 0 := (ENNReal.ofReal_pos.2 (euclOmega_pos m)).ne'
  have hU_haus : (ENNReal.ofReal (euclOmega m))⁻¹ * (∏ i, volume (s i)) = μH[(m : ℝ)] U := by
    rw [hsmul, ← mul_assoc, ENNReal.inv_mul_cancel hω0 ENNReal.ofReal_ne_top, one_mul]
  have hB1 : μH[(m : ℝ)] U ≤ μH[(m : ℝ)] B := by
    have himg : coordProjX hm '' (ParabolicSpace.x '' B) =
        (fun p : ParabolicSpace n ↦ coordProjX hm p.x) '' B := by rw [← image_comp]; rfl
    have hlip := (lipschitzWith_coordProjX_parabolic hm).hausdorffMeasure_image_le
      (Nat.cast_nonneg m) B
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, ← himg] at hlip
    exact (measure_mono hsub).trans hlip
  have hB2 : μH[(m : ℝ)] U ≤ euclideanHausdorff (m : ℝ) B := by
    rw [euclideanHausdorff_def]
    have himg : coordProjX hm '' (ParabolicSpace.x '' B) =
        (fun z : ParabolicEuclidean n ↦ coordProjX hm z.fst) '' (toEuclidean '' B) := by
      ext y; simp only [mem_image, exists_exists_and_eq_and]; rfl
    have hlip := (lipschitzWith_coordProjX_eucl hm).hausdorffMeasure_image_le
      (Nat.cast_nonneg m) (toEuclidean '' B)
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, ← himg] at hlip
    exact (measure_mono hsub).trans hlip
  exact ⟨hU_haus.symm ▸ hB1, hU_haus.symm ▸ hB2⟩

private noncomputable def halfStepIcc (c δ : ℝ) : Set ℝ :=
  if c ≤ 1 / 2 then Icc c (c + δ) else Icc (c - δ) c

private lemma halfStepIcc_subset_Icc {c δ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) : halfStepIcc c δ ⊆ Icc (0 : ℝ) 1 := by
  dsimp only [halfStepIcc]
  split_ifs <;> exact fun _ hx ↦ ⟨by linarith [hc.1, hx.1], by linarith [hc.2, hx.2]⟩

private lemma abs_sub_le_of_mem_halfStepIcc {c δ x : ℝ} (hx : x ∈ halfStepIcc c δ) :
    |x - c| ≤ δ := by
  dsimp only [halfStepIcc] at hx
  split_ifs at hx <;> exact abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

private lemma volume_halfStepIcc {c δ : ℝ} (_hδ : 0 ≤ δ) :
    volume (halfStepIcc c δ) = ENNReal.ofReal δ := by
  dsimp only [halfStepIcc]
  split_ifs <;> · rw [Real.volume_Icc]; congr 1; ring

private lemma measurableSet_halfStepIcc (c δ : ℝ) : MeasurableSet (halfStepIcc c δ) := by
  dsimp only [halfStepIcc]; split_ifs <;> exact measurableSet_Icc

private noncomputable def offsetIcc (c r : ℝ) : Set ℝ :=
  if c ≤ 1 / 2 then Icc (c + r / 4) (c + r / 2) else Icc (c - r / 2) (c - r / 4)

private lemma offsetIcc_subset_Icc {c r : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : offsetIcc c r ⊆ Icc (0 : ℝ) 1 := by
  dsimp only [offsetIcc]
  split_ifs <;> exact fun _ hx ↦ ⟨by linarith [hc.1, hx.1], by linarith [hc.2, hx.2]⟩

private lemma abs_sub_mem_of_mem_offsetIcc {c r x : ℝ} (hx : x ∈ offsetIcc c r) :
    r / 4 ≤ |x - c| ∧ |x - c| ≤ r / 2 := by
  dsimp only [offsetIcc] at hx
  split_ifs at hx
  · exact ⟨le_abs.2 (Or.inl (by linarith [hx.1])),
      abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith [hx.2])),
      abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩

private lemma volume_offsetIcc {c r : ℝ} (_hr : 0 ≤ r) :
    volume (offsetIcc c r) = ENNReal.ofReal (r / 4) := by
  dsimp only [offsetIcc]
  split_ifs <;> · rw [Real.volume_Icc]; congr 1; ring

private lemma measurableSet_offsetIcc (c r : ℝ) : MeasurableSet (offsetIcc c r) := by
  dsimp only [offsetIcc]; split_ifs <;> exact measurableSet_Icc

end SharedBoxHelpers

/-! ### 1. Example 8.3 (`\label{ex1}`): Euclidean Rectifiable, Not Parabolic Rectifiable -/

section Example8_3

private def ex1Branch (k : ℕ) : ℕ := k + 4

private def ex1Count : ℕ → ℕ
  | 0 => 4
  | k + 1 => ex1Count k * ex1Branch (k + 1)

private lemma ex1Count_pos (k : ℕ) : 0 < ex1Count k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by simp [ex1Branch])

private lemma ex1Count_ge_four (k : ℕ) : 4 ≤ ex1Count k := by
  induction k with
  | zero => decide
  | succ k ih => exact ih.trans (Nat.le_mul_of_pos_right _ (by simp [ex1Branch]))

private noncomputable def ex1Rad (k : ℕ) : ℝ := (ex1Count k : ℝ)⁻¹

private lemma ex1Rad_pos (k : ℕ) : 0 < ex1Rad k :=
  inv_pos.2 (Nat.cast_pos.2 (ex1Count_pos k))

private lemma ex1Rad_le_quarter (k : ℕ) : ex1Rad k ≤ 1 / 4 := by
  rw [ex1Rad, inv_le_iff_one_le_mul₀ (Nat.cast_pos.2 (ex1Count_pos k))]
  have h : (4 : ℝ) ≤ ex1Count k := by exact_mod_cast ex1Count_ge_four k
  linarith

private lemma ex1Rad_succ_mul (k : ℕ) :
    (ex1Branch (k + 1) : ℝ) * ex1Rad (k + 1) = ex1Rad k := by
  rw [ex1Rad, ex1Rad, ex1Count, Nat.cast_mul]
  have hc : (ex1Count k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ex1Count_pos k).ne'
  have hb : (ex1Branch (k + 1) : ℝ) ≠ 0 := by simp only [ex1Branch]; positivity
  field_simp

private lemma ex1Rad_succ_le (k : ℕ) : ex1Rad (k + 1) ≤ ex1Rad k / 5 := by
  have hb : (5 : ℝ) ≤ ex1Branch (k + 1) := by simp only [ex1Branch]; norm_cast; omega
  have hr : 0 < ex1Rad (k + 1) := ex1Rad_pos (k + 1)
  rw [← ex1Rad_succ_mul k]
  nlinarith

private lemma ex1Rad_le_pow (k : ℕ) : ex1Rad k ≤ (1 / 4 : ℝ) * (1 / 5 : ℝ) ^ k := by
  induction k with
  | zero => simp [ex1Rad, ex1Count]
  | succ k ih =>
      calc ex1Rad (k + 1) ≤ ex1Rad k / 5 := ex1Rad_succ_le k
        _ ≤ ((1 / 4 : ℝ) * (1 / 5 : ℝ) ^ k) / 5 := by linarith
        _ = (1 / 4 : ℝ) * (1 / 5 : ℝ) ^ (k + 1) := by ring

private lemma tendsto_ex1Rad : Tendsto ex1Rad atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 5 : ℝ) < 1))).trans (by simp))
    (fun k ↦ (ex1Rad_pos k).le) ex1Rad_le_pow

private noncomputable def ex1LeftT : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, i =>
      ex1LeftT k (i / ex1Branch (k + 1)) +
        ((i % ex1Branch (k + 1) : ℕ) : ℝ) * ex1Rad k * ex1Rad (k + 1)

private lemma ex1LeftT_nonneg (k i : ℕ) : 0 ≤ ex1LeftT k i := by
  induction k generalizing i with
  | zero => simp [ex1LeftT]
  | succ k ih =>
      rw [ex1LeftT]
      exact add_nonneg (ih _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (ex1Rad_pos k).le) (ex1Rad_pos (k + 1)).le)

private noncomputable def ex1Interval (k i : ℕ) : Set ℝ :=
  Icc ((i : ℝ) * ex1Rad k) (((i : ℝ) + 1) * ex1Rad k)

private noncomputable def ex1Rect (k i : ℕ) : Set (ℝ × ℝ) :=
  ex1Interval k i ×ˢ Icc (ex1LeftT k i) (ex1LeftT k i + ex1Rad k ^ 2)

private lemma ex1Rect_subset {k i : ℕ} :
    ex1Rect (k + 1) i ⊆ ex1Rect k (i / ex1Branch (k + 1)) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  let b := ex1Branch (k + 1)
  let q := i / b
  let r := i % b
  have hi_eq : (i : ℝ) = (q : ℝ) * (b : ℝ) + (r : ℝ) := by
    have h : i = q * b + r := by rw [mul_comm]; exact (Nat.div_add_mod i b).symm
    exact_mod_cast h
  have hr_lt : (r : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt i (by simp [b, ex1Branch]))
  have hmul : (b : ℝ) * ex1Rad (k + 1) = ex1Rad k := ex1Rad_succ_mul k
  have hleft : (q : ℝ) * ex1Rad k ≤ (i : ℝ) * ex1Rad (k + 1) := by
    rw [hi_eq, add_mul, mul_assoc, hmul]
    linarith [mul_nonneg (Nat.cast_nonneg r) (ex1Rad_pos (k + 1)).le]
  have hright : ((i : ℝ) + 1) * ex1Rad (k + 1) ≤ ((q : ℝ) + 1) * ex1Rad k := by
    rw [hi_eq, add_assoc, add_mul, add_mul, one_mul, mul_assoc, hmul]
    nlinarith [(ex1Rad_pos (k + 1)).le]
  refine ⟨⟨hleft.trans hx.1, hx.2.trans hright⟩, ?_, ?_⟩
  · change ex1LeftT k q ≤ t
    have hlow : ex1LeftT k q ≤ ex1LeftT (k + 1) i := by
      rw [ex1LeftT]
      linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (ex1Rad_pos k).le)
        (ex1Rad_pos (k + 1)).le]
    exact hlow.trans ht.1
  · change t ≤ ex1LeftT k q + ex1Rad k ^ 2
    have hrk : ex1Rad (k + 1) ≤ ex1Rad k := by linarith [ex1Rad_succ_le k, ex1Rad_pos k]
    have hhi : ex1LeftT (k + 1) i + ex1Rad (k + 1) ^ 2 ≤ ex1LeftT k q + ex1Rad k ^ 2 := by
      rw [ex1LeftT]
      have h1 : ex1Rad (k + 1) ^ 2 ≤ ex1Rad k * ex1Rad (k + 1) := by
        nlinarith [(ex1Rad_pos (k + 1)).le]
      have h2 : ((r : ℝ) + 1) * (ex1Rad k * ex1Rad (k + 1)) ≤
          (b : ℝ) * (ex1Rad k * ex1Rad (k + 1)) :=
        mul_le_mul_of_nonneg_right hr_lt (mul_nonneg (ex1Rad_pos k).le (ex1Rad_pos (k + 1)).le)
      have h3 : (b : ℝ) * (ex1Rad k * ex1Rad (k + 1)) = ex1Rad k ^ 2 := by
        rw [mul_left_comm, hmul, sq]
      linarith
    exact ht.2.trans hhi

private lemma ex1Rect_subset_unit (k : ℕ) {i : ℕ} (hi : i < ex1Count k) :
    ex1Rect k i ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  induction k generalizing i with
  | zero =>
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have hi3 : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast hi
      have hrad : ex1Rad 0 = 1 / 4 := by simp [ex1Rad, ex1Count]
      refine ⟨⟨by nlinarith [hx.1, (ex1Rad_pos 0).le], hx.2.trans (by rw [hrad]; linarith)⟩,
        ⟨(ex1LeftT_nonneg 0 i).trans ht.1, ht.2.trans (by simp [ex1LeftT, hrad]; norm_num)⟩⟩
  | succ k ih =>
      have hdiv : i / ex1Branch (k + 1) < ex1Count k :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [ex1Count] using hi)
      exact ex1Rect_subset.trans (ih hdiv)

private noncomputable def ex1Set1 : Set (ℝ × ℝ) :=
  ⋂ k : ℕ, ⋃ i : Fin (ex1Count k), ex1Rect k i.1

private lemma ex1Set1_isClosed : IsClosed ex1Set1 :=
  isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc.prod isClosed_Icc

private lemma ex1Set1_subset_unit : ex1Set1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun _ hp ↦ by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hp 0)
  exact ex1Rect_subset_unit 0 i.2 hi

private lemma mem_ex1Interval_choose {k : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin (ex1Count k), x ∈ ex1Interval k i.1 := by
  let idx := min (ex1Count k - 1) ⌊x * (ex1Count k : ℝ)⌋₊
  have hidx : idx < ex1Count k :=
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (ex1Count_pos k) zero_lt_one)
  refine ⟨⟨idx, hidx⟩, ?_⟩
  have hcpos : (0 : ℝ) < ex1Count k := Nat.cast_pos.2 (ex1Count_pos k)
  have hfl : (idx : ℝ) ≤ x * (ex1Count k : ℝ) :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hx.1 (Nat.cast_nonneg _)))
  have hceil : x * (ex1Count k : ℝ) ≤ (idx : ℝ) + 1 := by
    by_cases hmin : ⌊x * (ex1Count k : ℝ)⌋₊ ≤ ex1Count k - 1
    · rw [show idx = ⌊x * (ex1Count k : ℝ)⌋₊ from min_eq_right hmin]
      exact (Nat.lt_floor_add_one _).le
    · have hidx_eq : (idx : ℝ) + 1 = (ex1Count k : ℝ) := by
        rw [show idx = ex1Count k - 1 from min_eq_left (le_of_not_ge hmin),
          Nat.cast_sub (ex1Count_pos k), Nat.cast_one]
        ring
      rw [hidx_eq]
      nlinarith [hx.2, hcpos]
  rw [ex1Interval, mem_Icc, ex1Rad]
  exact ⟨by simpa [div_eq_mul_inv] using (div_le_iff₀ hcpos).2 hfl,
    by simpa [div_eq_mul_inv] using (le_div_iff₀ hcpos).2 hceil⟩

private lemma exists_mem_ex1Set1 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ t : ℝ, (x, t) ∈ ex1Set1 := by
  let S : ℕ → Set (ℝ × ℝ) := fun k ↦ (⋃ i : Fin (ex1Count k), ex1Rect k i.1) ∩ {p | p.1 = x}
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ by
    obtain ⟨i, hi⟩ := mem_ex1Interval_choose (k := k) hx
    exact ⟨(x, ex1LeftT k i.1), mem_iUnion.2 ⟨i, hi, le_rfl,
      by linarith [sq_nonneg (ex1Rad k)]⟩, rfl⟩
  have hS_closed : ∀ k, IsClosed (S k) := fun k ↦
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc.prod isClosed_Icc).inter
      (isClosed_eq continuous_fst continuous_const)
  have hS_comp0 : IsCompact (S 0) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hS_closed 0) fun p hp ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      exact ex1Rect_subset_unit 0 i.2 hi
  have hS_step : ∀ k, S (k + 1) ⊆ S k := fun k p hp ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    have hdiv : i.1 / ex1Branch (k + 1) < ex1Count k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [ex1Count] using i.2)
    exact ⟨mem_iUnion.2 ⟨⟨i.1 / ex1Branch (k + 1), hdiv⟩, ex1Rect_subset hi⟩, hp.2⟩
  obtain ⟨⟨x', t⟩, hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hS_step hS_ne hS_comp0
      hS_closed
  have hx' : x' = x := (mem_iInter.1 hp 0).2
  exact ⟨t, mem_iInter.2 fun k ↦ hx' ▸ (mem_iInter.1 hp k).1⟩

private noncomputable def ex1Set (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Set (ParabolicSpace n) :=
  {p | (∀ j : Fin (m - 1), p.x.ofLp (idxLt hmn j) ∈ Icc (0 : ℝ) 1) ∧
    (p.x.ofLp (idxLast hm1 hmn), p.t) ∈ ex1Set1 ∧
    ∀ j : Fin n, m ≤ j.1 → p.x.ofLp j = 0}

private lemma ex1Set_isCompact {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    IsCompact (ex1Set n m hm1 hmn) := by
  let K : Set (ParabolicSpace n) :=
    ofProd '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(m : ℝ)) ×ˢ Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (√(m : ℝ))).prod
      isCompact_Icc).image continuous_ofProd
  have hclosed : IsClosed (ex1Set n m hm1 hmn) := by
    have heq : ex1Set n m hm1 hmn =
        (⋂ j : Fin (m - 1),
          (fun p : ParabolicSpace n ↦ p.x.ofLp (idxLt hmn j)) ⁻¹' Icc (0 : ℝ) 1) ∩
        ((fun p : ParabolicSpace n ↦ (p.x.ofLp (idxLast hm1 hmn), p.t)) ⁻¹' ex1Set1) ∩
        (⋂ j : Fin n, if m ≤ j.1 then
          (fun p : ParabolicSpace n ↦ p.x.ofLp j) ⁻¹' {0} else univ) := by
      ext p; simp only [ex1Set, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun j ↦ ?_⟩
        split_ifs with hge
        · exact h3 j hge
        · exact trivial
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun j hj ↦ ?_⟩
        simpa [hj] using h3 j
    rw [heq]
    refine ((isClosed_iInter fun j : Fin (m - 1) ↦ isClosed_Icc.preimage
      ((PiLp.continuous_apply 2 _ (idxLt hmn j)).comp continuous_x)).inter
      (ex1Set1_isClosed.preimage (((PiLp.continuous_apply 2 _
        (idxLast hm1 hmn)).comp continuous_x).prodMk continuous_t))).inter
      (isClosed_iInter fun j : Fin n ↦ ?_)
    split_ifs
    · exact isClosed_singleton.preimage ((PiLp.continuous_apply 2 _ j).comp continuous_x)
    · exact isClosed_univ
  refine hK_comp.of_isClosed_subset hclosed fun p hp ↦ ?_
  dsimp only [K]
  rw [image_ofProd_eq_preimage, mem_preimage, mem_prod, toProd_fst, toProd_snd]
  have hunit := ex1Set1_subset_unit hp.2.1
  refine ⟨?_, hunit.2⟩
  rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg p.x)]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2, sum_eq_sum_split hm1 hmn fun j hj ↦ by simp [hp.2.2 j hj]]
  have hterm : ∀ j : Fin (m - 1), ‖p.x.ofLp (idxLt hmn j)‖ ^ 2 ≤ 1 := fun j ↦ by
    have hm := hp.1 j
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [hm.1, hm.2]
  have hlast : ‖p.x.ofLp (idxLast hm1 hmn)‖ ^ 2 ≤ 1 := by
    have hm := hunit.1
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [hm.1, hm.2]
  have hsum : (∑ j : Fin (m - 1), ‖p.x.ofLp (idxLt hmn j)‖ ^ 2) ≤ (m - 1 : ℕ) := by
    calc (∑ j : Fin (m - 1), ‖p.x.ofLp (idxLt hmn j)‖ ^ 2)
        ≤ ∑ _j : Fin (m - 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m - 1 : ℕ) := by simp
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]; ring
  linarith

private noncomputable def ex1Diag : Set ℝ :=
  ⋃ k : ℕ, ⋃ i : ℕ, {(i : ℝ) * ex1Rad k}

private lemma ex1Diag_countable : ex1Diag.Countable :=
  countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_singleton _

private lemma ex1_unique_interval_of_notMem_ex1Diag {x : ℝ} (hx : x ∉ ex1Diag) {k : ℕ}
    {i j : ℕ} (hi : x ∈ ex1Interval k i) (hj : x ∈ ex1Interval k j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle1 : ((i : ℝ) + 1) * ex1Rad k ≤ (j : ℝ) * ex1Rad k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (ex1Rad_pos k).le
    have hx_eq : x = ((i + 1 : ℕ) : ℝ) * ex1Rad k := by
      push_cast; exact le_antisymm hi.2 (hle1.trans hj.1)
    exact hx (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨i + 1, hx_eq⟩⟩)
  · have hle1 : ((j : ℝ) + 1) * ex1Rad k ≤ (i : ℝ) * ex1Rad k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (ex1Rad_pos k).le
    have hx_eq : x = ((j + 1 : ℕ) : ℝ) * ex1Rad k := by
      push_cast; exact le_antisymm hj.2 (hle1.trans hi.1)
    exact hx (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j + 1, hx_eq⟩⟩)

private lemma ex1Set1_t_eq_of_x_eq {x t s : ℝ} (hx : x ∉ ex1Diag)
    (ht : (x, t) ∈ ex1Set1) (hs : (x, s) ∈ ex1Set1) : t = s := by
  have hlim : Tendsto (fun k ↦ ex1Rad k ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_ex1Rad.pow 2
  have h0 : |t - s| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 ht k)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 hs k)
      have hij : i = j := Fin.ext (ex1_unique_interval_of_notMem_ex1Diag hx hi.1 hj.1)
      rw [← hij] at hj
      exact abs_sub_le_iff.2 ⟨by linarith [hi.2.2, hj.2.1], by linarith [hi.2.1, hj.2.2]⟩)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))

private lemma ex1Set1_t_le_of_x_lt {x y t s : ℝ} {i₀ : Fin 4}
    (hx0 : x ∈ ex1Interval 0 i₀.1) (hy0 : y ∈ ex1Interval 0 i₀.1)
    (hxD : x ∉ ex1Diag) (hyD : y ∉ ex1Diag)
    (hxt : (x, t) ∈ ex1Set1) (hys : (y, s) ∈ ex1Set1) (hxy : x < y) : t ≤ s := by
  classical
  have hex_diff : ∃ k : ℕ, ¬ ∃ i : Fin (ex1Count k),
      x ∈ ex1Interval k i.1 ∧ y ∈ ex1Interval k i.1 := by
    obtain ⟨k, hk⟩ := (tendsto_ex1Rad.eventually (gt_mem_nhds (sub_pos.2 hxy))).exists
    exact ⟨k, fun ⟨i, hxi, hyi⟩ ↦ by linarith [hxi.1, hyi.2]⟩
  set k := Nat.find hex_diff
  have hk_spec : ¬ ∃ i : Fin (ex1Count k), x ∈ ex1Interval k i.1 ∧ y ∈ ex1Interval k i.1 :=
    Nat.find_spec hex_diff
  have hk0 : k ≠ 0 := fun hk0 ↦
    hk_spec ⟨⟨i₀.1, by rw [hk0]; exact i₀.2⟩, by simpa [hk0] using hx0, by simpa [hk0] using hy0⟩
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  obtain ⟨j, hxj, hyj⟩ := not_not.1 (Nat.find_min hex_diff (by omega : p < k))
  rw [hp] at hk_spec
  obtain ⟨ix, hix⟩ := mem_iUnion.1 (mem_iInter.1 hxt (p + 1))
  obtain ⟨iy, hiy⟩ := mem_iUnion.1 (mem_iInter.1 hys (p + 1))
  have hqx : ix.1 / ex1Branch (p + 1) = j.1 :=
    ex1_unique_interval_of_notMem_ex1Diag hxD (ex1Rect_subset hix).1 hxj
  have hqy : iy.1 / ex1Branch (p + 1) = j.1 :=
    ex1_unique_interval_of_notMem_ex1Diag hyD (ex1Rect_subset hiy).1 hyj
  have hne_i : ix.1 ≠ iy.1 := fun heq ↦ hk_spec ⟨ix, hix.1, heq ▸ hiy.1⟩
  have hlt_i : ix.1 < iy.1 := by
    rcases lt_or_gt_of_ne hne_i with hlt | hlt
    · exact hlt
    · exfalso
      have hle : ((iy.1 : ℝ) + 1) * ex1Rad (p + 1) ≤ (ix.1 : ℝ) * ex1Rad (p + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (ex1Rad_pos (p + 1)).le
      linarith [hiy.1.2, hix.1.1]
  have hrem_lt : ix.1 % ex1Branch (p + 1) < iy.1 % ex1Branch (p + 1) := by
    have h1 := Nat.div_add_mod ix.1 (ex1Branch (p + 1))
    have h2 := Nat.div_add_mod iy.1 (ex1Branch (p + 1))
    rw [hqx] at h1; rw [hqy] at h2; omega
  have hrem_cast : ((ix.1 % ex1Branch (p + 1) : ℕ) : ℝ) + 1 ≤
      ((iy.1 % ex1Branch (p + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hrem_lt
  have hr_le : ex1Rad (p + 1) ≤ ex1Rad p := by linarith [ex1Rad_succ_le p, ex1Rad_pos p]
  have hrp : ex1Rad (p + 1) ^ 2 ≤ ex1Rad p * ex1Rad (p + 1) := by
    nlinarith [(ex1Rad_pos (p + 1)).le]
  have hmul_rem : (((ix.1 % ex1Branch (p + 1) : ℕ) : ℝ) + 1) * (ex1Rad p * ex1Rad (p + 1)) ≤
      ((iy.1 % ex1Branch (p + 1) : ℕ) : ℝ) * (ex1Rad p * ex1Rad (p + 1)) :=
    mul_le_mul_of_nonneg_right hrem_cast (mul_nonneg (ex1Rad_pos p).le (ex1Rad_pos (p + 1)).le)
  have hleft_le : ex1LeftT (p + 1) ix.1 + ex1Rad (p + 1) ^ 2 ≤ ex1LeftT (p + 1) iy.1 := by
    rw [ex1LeftT, ex1LeftT, hqx, hqy]
    linarith
  exact hix.2.2.trans (hleft_le.trans hiy.2.1)

private lemma ex1Set1_fiber_countable (x₀ : ℝ) :
    ({t : ℝ | (x₀, t) ∈ ex1Set1}).Countable := by
  suffices hfin : ({t : ℝ | (x₀, t) ∈ ex1Set1}).Finite from hfin.countable
  by_contra hinf
  have hinf' : ({t : ℝ | (x₀, t) ∈ ex1Set1}).Infinite := hinf
  obtain ⟨t₁, ht₁⟩ := hinf'.nonempty
  obtain ⟨t₂, ht₂, h21⟩ := (hinf'.sdiff (finite_singleton t₁)).nonempty
  obtain ⟨t₃, ⟨ht₃, h31⟩, h32⟩ :=
    ((hinf'.sdiff (finite_singleton t₁)).sdiff (finite_singleton t₂)).nonempty
  rw [mem_singleton_iff] at h21 h31 h32
  have h12 : t₁ ≠ t₂ := Ne.symm h21
  have h13 : t₁ ≠ t₃ := Ne.symm h31
  have h23 : t₂ ≠ t₃ := Ne.symm h32
  let δ := min |t₁ - t₂| (min |t₁ - t₃| |t₂ - t₃|)
  have hδ : 0 < δ := lt_min (abs_sub_pos.2 h12) (lt_min (abs_sub_pos.2 h13) (abs_sub_pos.2 h23))
  have hrad2 : Tendsto (fun k ↦ ex1Rad k ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_ex1Rad.pow 2
  obtain ⟨k, hk⟩ := (hrad2.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 (mem_iInter.1 ht₁ k)
  obtain ⟨i₂, hi₂⟩ := mem_iUnion.1 (mem_iInter.1 ht₂ k)
  obtain ⟨i₃, hi₃⟩ := mem_iUnion.1 (mem_iInter.1 ht₃ k)
  have hadj : ∀ a b, x₀ ∈ ex1Interval k a → x₀ ∈ ex1Interval k b → a ≤ b + 1 := fun a b ha hb ↦ by
    by_contra hgt
    have h1 : ((b : ℝ) + 1) * ex1Rad k < (a : ℝ) * ex1Rad k :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : b + 1 < a)) (ex1Rad_pos k)
    linarith [hb.2, ha.1]
  have h12_adj := hadj i₁.1 i₂.1 hi₁.1 hi₂.1
  have h21_adj := hadj i₂.1 i₁.1 hi₂.1 hi₁.1
  have h13_adj := hadj i₁.1 i₃.1 hi₁.1 hi₃.1
  have h31_adj := hadj i₃.1 i₁.1 hi₃.1 hi₁.1
  have h23_adj := hadj i₂.1 i₃.1 hi₂.1 hi₃.1
  have h32_adj := hadj i₃.1 i₂.1 hi₃.1 hi₂.1
  rcases (by omega : i₁.1 = i₂.1 ∨ i₁.1 = i₃.1 ∨ i₂.1 = i₃.1) with heq | heq | heq
  · rw [heq] at hi₁
    have : |t₁ - t₂| ≤ ex1Rad k ^ 2 :=
      abs_sub_le_iff.2 ⟨by linarith [hi₁.2.2, hi₂.2.1], by linarith [hi₁.2.1, hi₂.2.2]⟩
    linarith [min_le_left |t₁ - t₂| (min |t₁ - t₃| |t₂ - t₃|)]
  · rw [heq] at hi₁
    have hle : min |t₁ - t₂| (min |t₁ - t₃| |t₂ - t₃|) ≤ ex1Rad k ^ 2 :=
      (min_le_right |t₁ - t₂| (min |t₁ - t₃| |t₂ - t₃|)).trans
        ((min_le_left |t₁ - t₃| |t₂ - t₃|).trans
          (abs_sub_le_iff.2 ⟨by linarith [hi₁.2.2, hi₃.2.1], by linarith [hi₁.2.1, hi₃.2.2]⟩))
    linarith
  · rw [heq] at hi₂
    have hle : min |t₁ - t₂| (min |t₁ - t₃| |t₂ - t₃|) ≤ ex1Rad k ^ 2 :=
      (min_le_right |t₁ - t₂| (min |t₁ - t₃| |t₂ - t₃|)).trans
        ((min_le_right |t₁ - t₃| |t₂ - t₃|).trans
          (abs_sub_le_iff.2 ⟨by linarith [hi₂.2.2, hi₃.2.1], by linarith [hi₂.2.1, hi₃.2.2]⟩))
    linarith

private lemma ex1Set_euclideanRectifiable {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    IsEuclideanRectifiable n m (ex1Set n m hm1 hmn) := by
  rw [isEuclideanRectifiable_iff]
  let S_piece (i₀ : Fin 4) : Set (ParabolicSpace n) :=
    {p ∈ ex1Set n m hm1 hmn | p.x.ofLp (idxLast hm1 hmn) ∈ ex1Interval 0 i₀.1 \ ex1Diag}
  let E_diag : Set (ℝ × ℝ) := {q ∈ ex1Set1 | q.1 ∈ ex1Diag}
  have hE_diag_cnt : E_diag.Countable := by
    have heq : E_diag = ⋃ x ∈ ex1Diag, (fun t ↦ (x, t)) '' {t | (x, t) ∈ ex1Set1} := by
      ext ⟨x, t⟩; simp [E_diag]
    rw [heq]
    exact ex1Diag_countable.biUnion fun x _ ↦ (ex1Set1_fiber_countable x).image _
  let S_slice (q : ℝ × ℝ) : Set (ParabolicSpace n) :=
    {p ∈ ex1Set n m hm1 hmn | p.x.ofLp (idxLast hm1 hmn) = q.1 ∧ p.t = q.2}
  have hcov : toEuclidean '' ex1Set n m hm1 hmn ⊆
      (⋃ i₀ : Fin 4, toEuclidean '' S_piece i₀) ∪
        (⋃ q : E_diag, toEuclidean '' S_slice q.1) := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hD : p.x.ofLp (idxLast hm1 hmn) ∈ ex1Diag
    · exact Or.inr (mem_iUnion.2 ⟨⟨(p.x.ofLp (idxLast hm1 hmn), p.t), ⟨hp.2.1, hD⟩⟩,
        p, ⟨hp, rfl, rfl⟩, rfl⟩)
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (mem_iInter.1 hp.2.1 0)
      exact Or.inl (mem_iUnion.2 ⟨i₀, ⟨p, ⟨hp, hi₀.1, hD⟩, rfl⟩⟩)
  have : Countable E_diag := hE_diag_cnt.to_subtype
  refine TauCeti.CountablyRectifiable.mono ?_ hcov
  refine TauCeti.CountablyRectifiable.union (TauCeti.CountablyRectifiable.iUnion fun i₀ ↦ ?_)
    (TauCeti.CountablyRectifiable.iUnion fun q ↦ ?_)
  · let θ : ParabolicEuclidean n → EuclideanSpace ℝ (Fin m) := fun z ↦
      WithLp.toLp 2 fun j : Fin m ↦
        if j.1 < m - 1 then z.fst.ofLp (Fin.castLE hmn j)
        else z.fst.ofLp (idxLast hm1 hmn) + z.snd
    have hdist : ∀ z₁ ∈ toEuclidean '' S_piece i₀, ∀ z₂ ∈ toEuclidean '' S_piece i₀,
        dist z₁ z₂ ≤ dist (θ z₁) (θ z₂) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (toEuclidean p - toEuclidean q)),
        ← Real.sqrt_sq (norm_nonneg (θ (toEuclidean p) - θ (toEuclidean q)))]
      refine Real.sqrt_le_sqrt ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hcoord : (∑ j : Fin m, ‖(θ (toEuclidean p) - θ (toEuclidean q)).ofLp j‖ ^ 2) =
          (∑ j : Fin (m - 1),
            ‖p.x.ofLp (idxLt hmn j) - q.x.ofLp (idxLt hmn j)‖ ^ 2) +
          ((p.x.ofLp (idxLast hm1 hmn) - q.x.ofLp (idxLast hm1 hmn)) + (p.t - q.t)) ^ 2 := by
        rw [sum_fin_split hm1]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [θ, idxLt, j.2]
        · have hnlt : ¬ m - 1 < m - 1 := lt_irrefl _
          simp only [θ, idxLast, PiLp.sub_apply, hnlt, ↓reduceIte,
            toEuclidean_fst, toEuclidean_snd, Real.norm_eq_abs, sq_abs]
          ring_nf
      have hprod_nonneg : 0 ≤ (p.x.ofLp (idxLast hm1 hmn) - q.x.ofLp (idxLast hm1 hmn)) *
          (p.t - q.t) := by
        rcases lt_trichotomy (p.x.ofLp (idxLast hm1 hmn)) (q.x.ofLp (idxLast hm1 hmn)) with
          hlt | heq | hgt
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hlt.le) (sub_nonpos.2
            (ex1Set1_t_le_of_x_lt hp.2.1 hq.2.1 hp.2.2 hq.2.2 hp.1.2.1 hq.1.2.1 hlt))
        · have hteq := ex1Set1_t_eq_of_x_eq hp.2.2 hp.1.2.1 (heq ▸ hq.1.2.1)
          simp [heq, hteq]
        · exact mul_nonneg (sub_nonneg.2 hgt.le) (sub_nonneg.2
            (ex1Set1_t_le_of_x_lt hq.2.1 hp.2.1 hq.2.2 hp.2.2 hq.1.2.1 hp.1.2.1 hgt))
      have hsub_fst : (toEuclidean p - toEuclidean q).fst = p.x - q.x := rfl
      have hsub_snd : (toEuclidean p - toEuclidean q).snd = p.t - q.t := rfl
      have hx_le : (∑ j : Fin n, ‖(toEuclidean p - toEuclidean q).fst.ofLp j‖ ^ 2) =
          (∑ j : Fin (m - 1),
            ‖p.x.ofLp (idxLt hmn j) - q.x.ofLp (idxLt hmn j)‖ ^ 2) +
          (p.x.ofLp (idxLast hm1 hmn) - q.x.ofLp (idxLast hm1 hmn)) ^ 2 := by
        rw [hsub_fst, sum_eq_sum_split hm1 hmn fun j hj ↦ by
          simp [hp.1.2.2 j hj, hq.1.2.2 j hj]]
        simp [Real.norm_eq_abs, sq_abs]
      have ht_sq : ‖(toEuclidean p - toEuclidean q).snd‖ ^ 2 = (p.t - q.t) ^ 2 := by
        rw [hsub_snd, Real.norm_eq_abs, sq_abs]
      rw [hcoord, hx_le, ht_sq]
      nlinarith
    have hinj : InjOn θ (toEuclidean '' S_piece i₀) := fun z₁ hz₁ z₂ hz₂ heq ↦
      dist_le_zero.1 ((hdist z₁ hz₁ z₂ hz₂).trans_eq (by rw [heq, dist_self]))
    let A := θ '' (toEuclidean '' S_piece i₀)
    let f := Function.invFunOn θ (toEuclidean '' S_piece i₀)
    have hlip : LipschitzOnWith 1 f A := LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      obtain ⟨z₁, hz₁, rfl⟩ := hu; obtain ⟨z₂, hz₂, rfl⟩ := hv
      dsimp only [f]
      rw [hinj.leftInvOn_invFunOn.eq hz₁, hinj.leftInvOn_invFunOn.eq hz₂, NNReal.coe_one, one_mul]
      exact hdist z₁ hz₁ z₂ hz₂
    have himg : f '' A = toEuclidean '' S_piece i₀ := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨θ z, mem_image_of_mem _ hz, by
        dsimp only [f]; exact hinj.leftInvOn_invFunOn.eq hz⟩⟩
      rintro ⟨_, ⟨z', hz', rfl⟩, rfl⟩
      dsimp only [f]
      rw [hinj.leftInvOn_invFunOn.eq hz']
      exact hz'
    rw [← himg]
    exact TauCeti.CountablyRectifiable.of_lipschitzOnWith hlip
  · let φ : EuclideanSpace ℝ (Fin m) → ParabolicEuclidean n := fun u ↦
      WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin n ↦
        if hj : j.1 < m - 1 then u.ofLp ⟨j.1, by omega⟩
        else if j.1 = m - 1 then q.1.1 else 0), q.1.2)
    have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (norm_nonneg (u - v))]
      refine Real.sqrt_le_sqrt ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have h0 : ‖(φ u - φ v).snd‖ ^ 2 = 0 := by simp [φ]
      rw [h0, add_zero]
      rw [sum_eq_sum_split hm1 hmn fun j hj ↦ by
        have hnlt : ¬ j.1 < m - 1 := by omega
        have hne : j.1 ≠ m - 1 := by omega
        simp [φ, hnlt, hne]]
      rw [sum_fin_split hm1]
      have hlast0 : ‖(φ u - φ v).fst.ofLp (idxLast hm1 hmn)‖ ^ 2 = 0 := by
        simp [φ, idxLast]
      rw [hlast0, add_zero]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg _)
      simp [φ, idxLt, j.2]
    have hsub : toEuclidean '' S_slice q.1 ⊆ range φ := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨coordProjX hmn p.x, ?_⟩
      apply WithLp.ofLp_injective 2; ext1
      · apply WithLp.ofLp_injective 2; ext j
        change (if hj : j.1 < m - 1 then (coordProjX hmn p.x).ofLp ⟨j.1, by omega⟩
          else if j.1 = m - 1 then q.1.1 else 0) = p.x.ofLp j
        split_ifs with hj1 hj2
        · simp
        · have hfin : j = idxLast hm1 hmn := Fin.ext hj2
          rw [hfin, hp.2.1]
        · exact (hp.1.2.2 j (by omega)).symm
      · change (φ (coordProjX hmn p.x)).snd = (toEuclidean p).snd
        rw [toEuclidean_snd, hp.2.2]
        rfl
    exact (TauCeti.CountablyRectifiable.of_lipschitzOnWith (hlip.lipschitzOnWith (s := univ))).mono
      (image_univ.symm ▸ hsub)

private lemma ex1Set_hausdorff_pos_lt_top {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    0 < euclideanHausdorff (m : ℝ) (ex1Set n m hm1 hmn) ∧
      euclideanHausdorff (m : ℝ) (ex1Set n m hm1 hmn) < ⊤ ∧
      0 < μH[(m : ℝ)] (ex1Set n m hm1 hmn) ∧
      μH[(m : ℝ)] (ex1Set n m hm1 hmn) < ⊤ := by
  have hsub_proj : {u : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, u.ofLp i ∈ Icc (0 : ℝ) 1} ⊆
      coordProjX hmn '' (ParabolicSpace.x '' ex1Set n m hm1 hmn) := by
    rintro u hu
    obtain ⟨t, ht⟩ := exists_mem_ex1Set1 (hu (idxLast hm1 le_rfl))
    let p : ParabolicSpace n := ⟨coordProjXPad hmn u, t⟩
    have hp : p ∈ ex1Set n m hm1 hmn := by
      refine ⟨fun j ↦ ?_, ?_, fun j hj ↦ coordProjXPad_ge hmn u hj⟩
      · have hjlt : (idxLt hmn j).1 < m := lt_of_lt_of_le j.2 (Nat.sub_le m 1)
        dsimp only [p]
        rw [coordProjXPad_lt hmn u hjlt]
        exact hu ⟨j.1, hjlt⟩
      · have hlt : (idxLast hm1 hmn).1 < m := by simp [idxLast]; omega
        dsimp only [p]
        rw [coordProjXPad_lt hmn u hlt]
        exact ht
    exact ⟨p.x, ⟨p, hp, rfl⟩, coordProjX_coordProjXPad hmn u⟩
  obtain ⟨hlow1, hlow2⟩ := hausdorffMeasure_box_ge hmn (fun _ ↦ Icc (0 : ℝ) 1)
    (fun _ ↦ measurableSet_Icc) hsub_proj
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one]
    at hlow1 hlow2
  have hpos_const : 0 < (ENNReal.ofReal (euclOmega m))⁻¹ :=
    ENNReal.inv_pos.2 ENNReal.ofReal_ne_top
  have hlt_top : μH[(m : ℝ)] (ex1Set n m hm1 hmn) < ⊤ := by
    let ι (k : ℕ) := (Fin (m - 1) → Fin (ex1Count k)) × Fin (ex1Count k)
    let box (k : ℕ) (idx : ι k) : Set (ParabolicSpace n) :=
      {p | (∀ j : Fin (m - 1), p.x.ofLp (idxLt hmn j) ∈ ex1Interval k (idx.1 j).1) ∧
        (p.x.ofLp (idxLast hm1 hmn), p.t) ∈ ex1Rect k idx.2.1 ∧
        ∀ j : Fin n, m ≤ j.1 → p.x.ofLp j = 0}
    let rad (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (√((m : ℝ) + 1) * ex1Rad k)
    have hrad : Tendsto rad atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ √((m : ℝ) + 1) * ex1Rad k) atTop (𝓝 0) :=
        (tendsto_const_nhds.mul tendsto_ex1Rad).trans (by simp)
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have hdiam : ∀ k (idx : ι k), ediam (box k idx) ≤ rad k := fun k idx ↦ by
      refine ediam_le_of_forall_dist_le fun p hp q hq ↦ ?_
      rw [dist_eq, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (ex1Rad_pos k).le), homNorm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
      rw [sum_eq_sum_split hm1 hmn fun j hj ↦ by simp [hp.2.2 j hj, hq.2.2 j hj]]
      have hsum_j : (∑ j : Fin (m - 1),
          ‖(p - q).x.ofLp (idxLt hmn j)‖ ^ 2) ≤ (m - 1 : ℕ) * ex1Rad k ^ 2 := by
        calc (∑ j : Fin (m - 1), ‖(p - q).x.ofLp (idxLt hmn j)‖ ^ 2)
            ≤ ∑ _j : Fin (m - 1), ex1Rad k ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hdiff : |p.x.ofLp (idxLt hmn j) - q.x.ofLp (idxLt hmn j)| ≤ ex1Rad k :=
                abs_sub_le_iff.2 ⟨by linarith [(hp.1 j).2, (hq.1 j).1],
                  by linarith [(hp.1 j).1, (hq.1 j).2]⟩
              rw [sub_x, PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          _ = (m - 1 : ℕ) * ex1Rad k ^ 2 := by simp
      have hlast_sq : ‖(p - q).x.ofLp (idxLast hm1 hmn)‖ ^ 2 ≤ ex1Rad k ^ 2 := by
        have hdiff : |p.x.ofLp (idxLast hm1 hmn) - q.x.ofLp (idxLast hm1 hmn)| ≤ ex1Rad k :=
          abs_sub_le_iff.2 ⟨by linarith [hp.2.1.1.2, hq.2.1.1.1],
            by linarith [hp.2.1.1.1, hq.2.1.1.2]⟩
        rw [sub_x, PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have htdiff : |(p - q).t| ≤ ex1Rad k ^ 2 :=
        abs_sub_le_iff.2 ⟨by linarith [hp.2.1.2.2, hq.2.1.2.1],
          by linarith [hp.2.1.2.1, hq.2.1.2.2]⟩
      have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      nlinarith [sq_nonneg (ex1Rad k)]
    have hcov : ∀ k, ex1Set n m hm1 hmn ⊆ ⋃ idx : ι k, box k idx := fun k p hp ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hp.2.1 k)
      have hcoord : ∀ j : Fin (m - 1), ∃ idx : Fin (ex1Count k),
          p.x.ofLp (idxLt hmn j) ∈ ex1Interval k idx.1 :=
        fun j ↦ mem_ex1Interval_choose (hp.1 j)
      choose f hf using hcoord
      exact mem_iUnion.2 ⟨(f, i), ⟨hf, hi, hp.2.2⟩⟩
    have hlim := hausdorffMeasure_le_liminf_sum (m : ℝ) (ex1Set n m hm1 hmn) rad hrad box
      (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
    have hbound : ∀ k, (∑ idx : ι k, ediam (box k idx) ^ (m : ℝ)) ≤
        ENNReal.ofReal (√((m : ℝ) + 1) ^ m) := fun k ↦ by
      calc (∑ idx : ι k, ediam (box k idx) ^ (m : ℝ))
          ≤ ∑ _idx : ι k, rad k ^ (m : ℝ) :=
            Finset.sum_le_sum fun idx _ ↦ ENNReal.rpow_le_rpow (hdiam k idx) (Nat.cast_nonneg m)
        _ = (Fintype.card (ι k) : ℝ≥0∞) * rad k ^ (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ENNReal.ofReal (√((m : ℝ) + 1) ^ m) := by
            have hcard : Fintype.card (ι k) = ex1Count k ^ m := by
              simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
              rw [← pow_succ, Nat.sub_add_cancel hm1]
            rw [hcard, ENNReal.rpow_natCast]
            dsimp only [rad]
            rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (ex1Rad_pos k).le),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1
            rw [Nat.cast_pow, ← mul_pow]
            congr 1
            rw [ex1Rad, mul_comm, mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.2 (ex1Count_pos k).ne'), mul_one]
    exact hlim.trans_lt ((Filter.liminf_le_of_frequently_le
      (Frequently.of_forall hbound)).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨lt_of_lt_of_le hpos_const hlow2,
    (euclideanHausdorff_le_hausdorffMeasure (Nat.cast_nonneg m) _).trans_lt hlt_top,
    lt_of_lt_of_le hpos_const hlow1, hlt_top⟩

private lemma ex1Set_cone_lower_bound {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ s₀ c₀ : ℝ, 0 < s₀ ∧ 0 < c₀ ∧
      ∀ a ∈ ex1Set n m hm1 hmn, ∀ V : Submodule ℝ (ParabolicSpace n),
        IsHomogeneousPlane n m V → ∀ k : ℕ, 32 ≤ k →
        ENNReal.ofReal (c₀ * (2 * ex1Rad k) ^ m) ≤
          μH[(m : ℝ)] ((ex1Set n m hm1 hmn ∩ closedBall a (2 * ex1Rad k)) \
            parabolicCone a V s₀) := by
  let s₀ : ℝ := 1 / (16 * √((m : ℝ) + 1))
  let κ : ℝ := 1 / (8 * (8 * (m : ℝ) ^ 2) ^ (m - 1))
  let c₀ : ℝ := (euclOmega m)⁻¹ * κ / 2 ^ m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have hs₀ : 0 < s₀ := by positivity
  have hκ : 0 < κ := by positivity
  have hc₀ : 0 < c₀ := div_pos (mul_pos (inv_pos.2 (euclOmega_pos m)) hκ) (by positivity)
  refine ⟨s₀, c₀, hs₀, hc₀, fun a ha V hV k hk32 ↦ ?_⟩
  let r := ex1Rad k
  let r' := ex1Rad (k + 1)
  have hr_pos : 0 < r := ex1Rad_pos k
  have hr'_pos : 0 < r' := ex1Rad_pos (k + 1)
  have hr_le4 : r ≤ 1 / 4 := ex1Rad_le_quarter k
  have hbranch_ge : (32 : ℝ) ≤ ex1Branch (k + 1) := by
    simp only [ex1Branch]; norm_cast; omega
  have hr'_le : r' ≤ r / 32 := by
    have := ex1Rad_succ_mul k; change (ex1Branch (k + 1) : ℝ) * r' = r at this; nlinarith
  obtain ⟨ja, hja⟩ := mem_iUnion.1 (mem_iInter.1 ha.2.1 (k + 1))
  let i := ja.1 / ex1Branch (k + 1)
  have hi_lt : i < ex1Count k :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [ex1Count] using ja.2)
  have hia : (a.x.ofLp (idxLast hm1 hmn), a.t) ∈ ex1Rect k i := ex1Rect_subset hja
  have hline_approx : ∀ {x t : ℝ} {j : ℕ}, (x, t) ∈ ex1Rect (k + 1) j →
      j / ex1Branch (k + 1) = i →
      |t - (ex1LeftT k i + r * (x - (i : ℝ) * r))| ≤ 2 * r * r' := by
    intro x t j hj hdiv
    let b := ex1Branch (k + 1)
    let rem := j % b
    have hj_eq : (j : ℝ) = (i : ℝ) * (b : ℝ) + (rem : ℝ) := by
      have h : j = i * b + rem := by rw [← hdiv, mul_comm]; exact (Nat.div_add_mod j b).symm
      exact_mod_cast h
    have hmul : (b : ℝ) * r' = r := ex1Rad_succ_mul k
    have hjr : (j : ℝ) * r' = (i : ℝ) * r + (rem : ℝ) * r' := by
      rw [hj_eq, add_mul, mul_assoc, hmul]
    have hx_err : |(x - (i : ℝ) * r) - (rem : ℝ) * r'| ≤ r' := by
      have hx1 := hj.1.1; have hx2 := hj.1.2
      change (j : ℝ) * r' ≤ x at hx1; change ((j : ℝ) + 1) * r' ≥ x at hx2
      rw [add_mul, one_mul, hjr] at hx2; rw [hjr] at hx1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have ht_eq : ex1LeftT (k + 1) j = ex1LeftT k i + (rem : ℝ) * r * r' := by rw [ex1LeftT, hdiv]
    have ht_err : |t - (ex1LeftT k i + (rem : ℝ) * r * r')| ≤ r' ^ 2 := by
      rw [← ht_eq]; exact abs_le.2 ⟨by linarith [hj.2.1, sq_nonneg r'], by linarith [hj.2.2]⟩
    have hrr' : r' ^ 2 ≤ r * r' := by
      have : r' ≤ r := hr'_le.trans (by linarith); nlinarith
    calc |t - (ex1LeftT k i + r * (x - (i : ℝ) * r))|
        = |(t - (ex1LeftT k i + (rem : ℝ) * r * r')) -
            r * ((x - (i : ℝ) * r) - (rem : ℝ) * r')| := by ring_nf
      _ ≤ |t - (ex1LeftT k i + (rem : ℝ) * r * r')| +
            r * |(x - (i : ℝ) * r) - (rem : ℝ) * r'| := by
          have := abs_sub (t - (ex1LeftT k i + (rem : ℝ) * r * r'))
            (r * ((x - (i : ℝ) * r) - (rem : ℝ) * r'))
          rwa [abs_mul, abs_of_pos hr_pos] at this
      _ ≤ r' ^ 2 + r * r' := add_le_add ht_err (mul_le_mul_of_nonneg_left hx_err hr_pos.le)
      _ ≤ 2 * r * r' := by linarith
  have ha_line := hline_approx hja rfl
  let ax := a.x.ofLp (idxLast hm1 hmn)
  have hbuild_ball : ∀ (s : Fin m → Set ℝ),
      (∀ j : Fin (m - 1), s (idxLt le_rfl j) ⊆ Icc (0 : ℝ) 1) →
      (∀ u : EuclideanSpace ℝ (Fin m), (∀ j, u.ofLp j ∈ s j) →
        (∑ j : Fin (m - 1),
          (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) ^ 2) ≤ r ^ 2) →
      s (idxLast hm1 le_rfl) ⊆ Ioo ((i : ℝ) * r) (((i : ℝ) + 1) * r) →
      ∀ u : EuclideanSpace ℝ (Fin m), (∀ j, u.ofLp j ∈ s j) →
        ∃ t : ℝ, let p : ParabolicSpace n := ⟨coordProjXPad hmn u, t⟩
          (u.ofLp (idxLast hm1 le_rfl), t) ∈ ex1Set1 ∧ p ∈ ex1Set n m hm1 hmn ∧
          p ∈ closedBall a (2 * r) ∧ (p.x.ofLp (idxLast hm1 hmn), p.t) ∈ ex1Rect k i := by
    intro s hs_unit hsum_sq hs_last u hu
    have hu_last := hs_last (hu (idxLast hm1 le_rfl))
    have hu_mem : (u.ofLp (idxLast hm1 le_rfl), ex1LeftT k i) ∈ ex1Rect k i :=
      ⟨⟨hu_last.1.le, hu_last.2.le⟩, le_rfl, le_add_of_nonneg_right (sq_nonneg (ex1Rad k))⟩
    obtain ⟨t, ht⟩ := exists_mem_ex1Set1 (ex1Rect_subset_unit k hi_lt hu_mem).1
    have hrect_u : (u.ofLp (idxLast hm1 le_rfl), t) ∈ ex1Rect k i := by
      obtain ⟨jq, hjq⟩ := mem_iUnion.1 (mem_iInter.1 ht k)
      have heq_i : jq.1 = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : ((jq.1 : ℝ) + 1) * r ≤ (i : ℝ) * r :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hr_pos.le
          linarith [hjq.1.2, hu_last.1]
        · have : ((i : ℝ) + 1) * r ≤ (jq.1 : ℝ) * r :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hr_pos.le
          linarith [hjq.1.1, hu_last.2]
      exact heq_i ▸ hjq
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · refine ⟨fun j ↦ ?_, ?_, fun j hj ↦ coordProjXPad_ge hmn u hj⟩
      · have hjlt : (idxLt hmn j).1 < m := lt_of_lt_of_le j.2 (Nat.sub_le m 1)
        rw [coordProjXPad_lt hmn u hjlt]
        exact hs_unit j (hu (idxLt le_rfl j))
      · have hlt : (idxLast hm1 hmn).1 < m := by simp [idxLast]; omega
        rw [coordProjXPad_lt hmn u hlt]
        exact ht
    · rw [mem_closedBall, dist_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * r), homNorm_def]
      refine Real.sqrt_le_sqrt ?_
      have hz : ∀ j : Fin n, m ≤ j.1 →
          ‖(⟨coordProjXPad hmn u, t⟩ - a : ParabolicSpace n).x.ofLp j‖ ^ 2 = 0 := fun j hj ↦ by
        simp [coordProjXPad_ge hmn u hj, ha.2.2 j hj]
      rw [PiLp.norm_sq_eq_of_L2, sum_eq_sum_split hm1 hmn hz]
      have hsub_j : (∑ j : Fin (m - 1),
          ‖(⟨coordProjXPad hmn u, t⟩ - a : ParabolicSpace n).x.ofLp (idxLt hmn j)‖ ^ 2) ≤
          r ^ 2 := by
        calc (∑ j : Fin (m - 1),
              ‖(⟨coordProjXPad hmn u, t⟩ - a : ParabolicSpace n).x.ofLp (idxLt hmn j)‖ ^ 2)
            = ∑ j : Fin (m - 1), (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hjlt : (idxLt hmn j).1 < m := lt_of_lt_of_le j.2 (Nat.sub_le m 1)
              rw [sub_x, PiLp.sub_apply, coordProjXPad_lt hmn u hjlt, Real.norm_eq_abs, sq_abs]
              rfl
          _ ≤ r ^ 2 := hsum_sq u hu
      have hlast_sq :
          ‖(⟨coordProjXPad hmn u, t⟩ - a : ParabolicSpace n).x.ofLp (idxLast hm1 hmn)‖ ^ 2 ≤
          r ^ 2 := by
        have hdiff : |u.ofLp (idxLast hm1 le_rfl) - ax| ≤ r :=
          abs_le.2 ⟨by linarith [hrect_u.1.1, hia.1.2], by linarith [hrect_u.1.2, hia.1.1]⟩
        have hlt : (idxLast hm1 hmn).1 < m := by simp [idxLast]; omega
        rw [sub_x, PiLp.sub_apply, coordProjXPad_lt hmn u hlt, Real.norm_eq_abs, sq_abs]
        calc (u.ofLp (idxLast hm1 le_rfl) - ax) ^ 2
            = |u.ofLp (idxLast hm1 le_rfl) - ax| ^ 2 := (sq_abs _).symm
          _ ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have ht_diff : |(⟨coordProjXPad hmn u, t⟩ - a : ParabolicSpace n).t| ≤ r ^ 2 := by
        change |t - a.t| ≤ r ^ 2
        exact abs_le.2 ⟨by linarith [hrect_u.2.1, hia.2.2], by linarith [hrect_u.2.2, hia.2.1]⟩
      have hr_sq : r ^ 2 ≤ r := by nlinarith
      linarith [sq_nonneg r]
    · have hlt : (idxLast hm1 hmn).1 < m := by simp [idxLast]; omega
      have heq_idx : (⟨(idxLast hm1 hmn).1, hlt⟩ : Fin m) = idxLast hm1 le_rfl := Fin.ext rfl
      simpa [coordProjXPad_lt hmn u hlt, heq_idx] using hrect_u
  have hbox_finish : ∀ s : Fin m → Set ℝ, (∀ i, MeasurableSet (s i)) →
      (∀ j : Fin (m - 1), ENNReal.ofReal (r / (8 * (m : ℝ) ^ 2)) ≤ volume (s (idxLt le_rfl j))) →
      ENNReal.ofReal (r / 8) ≤ volume (s (idxLast hm1 le_rfl)) →
      ∀ B : Set (ParabolicSpace n),
        {u : EuclideanSpace ℝ (Fin m) | ∀ j, u.ofLp j ∈ s j} ⊆
          coordProjX hmn '' (ParabolicSpace.x '' B) →
        ENNReal.ofReal (c₀ * (2 * r) ^ m) ≤ μH[(m : ℝ)] B := by
    intro s hsm hsj hslast B hsub
    have hbox := (hausdorffMeasure_box_ge hmn s hsm hsub).1
    refine le_trans ?_ hbox
    have hprod_le : ENNReal.ofReal ((r / (8 * (m : ℝ) ^ 2)) ^ (m - 1) * (r / 8)) ≤
        ∏ j : Fin m, volume (s j) := by
      rw [prod_fin_split hm1]
      have h1 : ENNReal.ofReal ((r / (8 * (m : ℝ) ^ 2)) ^ (m - 1)) ≤
          ∏ j : Fin (m - 1), volume (s (idxLt le_rfl j)) := by
        rw [ENNReal.ofReal_pow (by positivity)]
        calc ENNReal.ofReal (r / (8 * (m : ℝ) ^ 2)) ^ (m - 1)
            = ∏ _j : Fin (m - 1), ENNReal.ofReal (r / (8 * (m : ℝ) ^ 2)) := by simp
          _ ≤ ∏ j : Fin (m - 1), volume (s (idxLt le_rfl j)) :=
              Finset.prod_le_prod fun j _ ↦ hsj j
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' h1 hslast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod_le zero_le)
    rw [← ENNReal.ofReal_inv_of_pos (euclOmega_pos m),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (euclOmega_pos m).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr_pow : r ^ (m - 1) * r = r ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
    have hκ_eq : c₀ * (2 * r) ^ m =
        (euclOmega m)⁻¹ * ((r / (8 * (m : ℝ) ^ 2)) ^ (m - 1) * (r / 8)) := by
      dsimp only [c₀, κ]
      rw [mul_pow, div_pow, div_mul_div_comm, hr_pow, mul_comm ((8 * (m : ℝ) ^ 2) ^ (m - 1)) 8]
      field_simp
      ring
    exact hκ_eq.le
  rcases hV with hH | hV
  · -- Case 1: Horizontal plane `V ≤ H`
    let δ := r / (4 * (m : ℝ))
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 / 2 := by
      have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      calc r / (4 * (m : ℝ)) ≤ (1 / 4) / (4 * 1) :=
            div_le_div₀ (by positivity) hr_le4 (by positivity) (by linarith)
        _ ≤ 1 / 2 := by norm_num
    let lo_last : ℝ := if ax ≤ (i : ℝ) * r + r / 2 then (i : ℝ) * r + 3 * r / 4
      else (i : ℝ) * r + r / 8
    let hi_last : ℝ := if ax ≤ (i : ℝ) * r + r / 2 then (i : ℝ) * r + 7 * r / 8
      else (i : ℝ) * r + r / 4
    let s : Fin m → Set ℝ := fun j ↦
      if hj : j.1 < m - 1 then halfStepIcc (a.x.ofLp (idxLt hmn ⟨j.1, hj⟩)) δ
      else Icc lo_last hi_last
    have hs_unit : ∀ j : Fin (m - 1), s (idxLt le_rfl j) ⊆ Icc (0 : ℝ) 1 := fun j ↦ by
      simp only [s, idxLt, j.2, ↓reduceDIte]
      exact halfStepIcc_subset_Icc (ha.1 j) hδ0 hδ1
    have hsum_sq : ∀ u : EuclideanSpace ℝ (Fin m), (∀ j, u.ofLp j ∈ s j) →
        (∑ j : Fin (m - 1), (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) ^ 2) ≤
          r ^ 2 := fun u hu ↦ by
      calc (∑ j : Fin (m - 1), (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) ^ 2)
          ≤ ∑ _j : Fin (m - 1), δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have huj := hu (idxLt le_rfl j)
            simp only [s, idxLt, j.2, ↓reduceDIte] at huj
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_halfStepIcc huj) 2
        _ = (m - 1 : ℕ) * δ ^ 2 := by simp
        _ ≤ (m : ℝ) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (sq_nonneg _)
        _ = r ^ 2 / (16 * (m : ℝ)) := by
            dsimp only [δ]; field_simp [hm_pos.ne']; ring
        _ ≤ r ^ 2 := div_le_self (sq_nonneg r) (by
            have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            linarith)
    have hs_last : s (idxLast hm1 le_rfl) ⊆ Ioo ((i : ℝ) * r) (((i : ℝ) + 1) * r) := fun x hx ↦ by
      have hnlt : ¬ (idxLast hm1 le_rfl).1 < m - 1 := by simp [idxLast]
      simp only [s, hnlt, ↓reduceDIte] at hx
      dsimp only [lo_last, hi_last] at hx
      split_ifs at hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    let B := (ex1Set n m hm1 hmn ∩ closedBall a (2 * r)) \ parabolicCone a V s₀
    have hsub : {u : EuclideanSpace ℝ (Fin m) | ∀ j, u.ofLp j ∈ s j} ⊆
        coordProjX hmn '' (ParabolicSpace.x '' B) := by
      intro u hu
      obtain ⟨t, ht, hp_ex1, hp_ball, _⟩ := hbuild_ball s hs_unit hsum_sq hs_last u hu
      let p : ParabolicSpace n := ⟨coordProjXPad hmn u, t⟩
      have hu_last : u.ofLp (idxLast hm1 le_rfl) ∈ Icc lo_last hi_last := by
        have hnlt : ¬ (idxLast hm1 le_rfl).1 < m - 1 := by simp [idxLast]
        have := hu (idxLast hm1 le_rfl)
        simpa [s, hnlt] using this
      have hp_cone : p ∉ parabolicCone a V s₀ := by
        intro hpc
        rw [mem_parabolicCone_iff_infDist (Or.inl hH),
          infDist_eq_homNorm_proj_orthCompl (Or.inl hH)] at hpc
        have hTV : verticalAxis n ≤ orthCompl V := by
          simpa only [orthCompl_horizontalHyperplane] using orthCompl_anti hH.2.2.1
        have hproj_t : (proj (orthCompl V) (p - a)).t = p.t - a.t := by
          rw [proj_apply_of_verticalAxis_le hTV]; rfl
        have hsqrt_le : √|p.t - a.t| ≤ (proj (orthCompl V) (p - a)).homNorm := by
          have h1 := sqrt_abs_t_le_homNorm (proj (orthCompl V) (p - a))
          rwa [hproj_t] at h1
        obtain ⟨jq, hjq⟩ := mem_iUnion.1 (mem_iInter.1 ht (k + 1))
        have hq_div : jq.1 / ex1Branch (k + 1) = i := by
          by_contra hne
          have hsub_k := (ex1Rect_subset hjq).1
          have hopen := hs_last (hu (idxLast hm1 le_rfl))
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have : ((jq.1 / ex1Branch (k + 1) : ℕ) + 1 : ℝ) * r ≤ (i : ℝ) * r :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hr_pos.le
            linarith [hsub_k.2, hopen.1]
          · have : ((i : ℝ) + 1) * r ≤ (jq.1 / ex1Branch (k + 1) : ℕ) * r :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hr_pos.le
            linarith [hsub_k.1, hopen.2]
        have hp_line := hline_approx hjq hq_div
        have hx_gap : r / 4 ≤ |u.ofLp (idxLast hm1 le_rfl) - ax| := by
          dsimp only [lo_last, hi_last] at hu_last
          split_ifs at hu_last
          · exact le_abs.2 (Or.inl (by linarith [hu_last.1]))
          · exact le_abs.2 (Or.inr (by linarith [hu_last.2]))
        have ht_gap : r ^ 2 / 8 ≤ |p.t - a.t| := by
          have h1 : |r * (u.ofLp (idxLast hm1 le_rfl) - ax)| =
              r * |u.ofLp (idxLast hm1 le_rfl) - ax| := by rw [abs_mul, abs_of_pos hr_pos]
          have htri := abs_sub_abs_le_abs_sub
            (r * (u.ofLp (idxLast hm1 le_rfl) - ax)) (t - a.t)
          have hdiff : |(r * (u.ofLp (idxLast hm1 le_rfl) - ax)) - (t - a.t)| ≤ 4 * r * r' := by
            have heq : (r * (u.ofLp (idxLast hm1 le_rfl) - ax)) - (t - a.t) =
                (a.t - (ex1LeftT k i + r * (ax - (i : ℝ) * r))) -
                (t - (ex1LeftT k i + r * (u.ofLp (idxLast hm1 le_rfl) - (i : ℝ) * r))) := by ring
            rw [heq]
            exact (abs_sub _ _).trans (by linarith [ha_line, hp_line])
          have h4rr' : 4 * r * r' ≤ r ^ 2 / 8 := by nlinarith
          have hpt : p.t = t := rfl
          rw [hpt]
          linarith [htri, h1, mul_le_mul_of_nonneg_left hx_gap hr_pos.le]
        have hinf_ge : r / √8 ≤ (proj (orthCompl V) (p - a)).homNorm := by
          calc r / √8 = √(r ^ 2 / 8) := by
                rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr_pos.le]
            _ ≤ √|p.t - a.t| := Real.sqrt_le_sqrt ht_gap
            _ ≤ (proj (orthCompl V) (p - a)).homNorm := hsqrt_le
        have hd_le : (p - a).homNorm ≤ 2 * r := mem_closedBall.1 hp_ball
        have hs_le : s₀ * (p - a).homNorm ≤ r / 8 := by
          have hsq1 : 1 ≤ √((m : ℝ) + 1) := by simp
          calc s₀ * (p - a).homNorm ≤ (1 / 16) * (2 * r) := by
                refine mul_le_mul ?_ hd_le (homNorm_nonneg _) (by positivity)
                dsimp only [s₀]
                exact div_le_div₀ zero_le_one le_rfl (by positivity) (by linarith)
            _ = r / 8 := by ring
        have hsqrt8 : √8 < 8 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have : r / 8 < r / √8 := div_lt_div_of_pos_left hr_pos (by positivity) hsqrt8
        linarith
      exact ⟨p.x, ⟨p, ⟨⟨hp_ex1, hp_ball⟩, hp_cone⟩, rfl⟩, coordProjX_coordProjXPad hmn u⟩
    refine hbox_finish s (fun j ↦ ?_) (fun j ↦ ?_) ?_ B hsub
    · by_cases hj : j.1 < m - 1
      · simp only [s, hj, ↓reduceDIte]; exact measurableSet_halfStepIcc _ _
      · simp only [s, hj, ↓reduceDIte]; exact measurableSet_Icc
    · simp only [s, idxLt, j.2, ↓reduceDIte, volume_halfStepIcc hδ0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by nlinarith)
    · have hnlt : ¬ (idxLast hm1 le_rfl).1 < m - 1 := by simp [idxLast]
      simp only [s, hnlt, ↓reduceDIte, Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [lo_last, hi_last]
      split_ifs <;> linarith
  · -- Case 2: Vertical plane `verticalAxis n ≤ V`
    have hm2 : 2 ≤ m := hV.1
    have hfin_V : finrank ℝ (spatialSubmodule V) = m - 2 := by
      rw [← spatialSubmodule_inf_horizontalHyperplane V,
        finrank_spatialSubmodule_of_le_horizontal inf_le_right,
        hV.finrank_inf_horizontalHyperplane]
    let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := {x | ∀ j : Fin n, m - 1 ≤ j.1 → x.ofLp j = 0}
        add_mem' := fun hx hy j hj ↦ by simp [hx j hj, hy j hj]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ hx j hj ↦ by simp [hx j hj] }
    have hfin_W₀ : finrank ℝ W₀ = m - 1 := by
      let eW₀ : W₀ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m - 1)) :=
        { toFun := fun x ↦ coordProjX (by omega) x.1
          map_add' := fun x y ↦ by ext i; simp
          map_smul' := fun c x ↦ by ext i; simp
          invFun := fun u ↦ ⟨coordProjXPad (by omega) u, fun j hj ↦ coordProjXPad_ge _ u hj⟩
          left_inv := fun x ↦ by
            ext j; by_cases hj : j.1 < m - 1
            · exact coordProjXPad_lt (by omega) (coordProjX (by omega) x.1) hj
            · rw [coordProjXPad_ge (by omega) _ (not_lt.1 hj), x.2 j (not_lt.1 hj)]
          right_inv := fun u ↦ coordProjX_coordProjXPad (by omega) u }
      exact eW₀.finrank_eq.trans finrank_euclideanSpace_fin
    have hfin_orth : finrank ℝ (spatialSubmodule V) + finrank ℝ (spatialSubmodule V)ᗮ = n := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal
        (spatialSubmodule V)
    have hfin_inf : 0 < finrank ℝ ↥(W₀ ⊓ (spatialSubmodule V)ᗮ) := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₀ (spatialSubmodule V)ᗮ
      have hle : finrank ℝ ↥(W₀ ⊔ (spatialSubmodule V)ᗮ) ≤ n := by
        simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (W₀ ⊔ (spatialSubmodule V)ᗮ)
      omega
    have hne_bot : W₀ ⊓ (spatialSubmodule V)ᗮ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hfin_inf; exact lt_irrefl 0 hfin_inf
    obtain ⟨e₀, he₀, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let e : EuclideanSpace ℝ (Fin n) := ‖e₀‖⁻¹ • e₀
    have he_norm : ‖e‖ = 1 := norm_smul_inv_norm he₀_ne
    have he_W₀ : e ∈ W₀ := W₀.smul_mem _ he₀.1
    have he_orth : e ∈ (spatialSubmodule V)ᗮ := (spatialSubmodule V)ᗮ.smul_mem _ he₀.2
    have hnorm_sum : (∑ j : Fin (m - 1), (e.ofLp (idxLt hmn j)) ^ 2) = 1 := by
      have h1 : ‖e‖ ^ 2 = 1 := by rw [he_norm, one_pow]
      rw [PiLp.norm_sq_eq_of_L2,
        sum_eq_sum_castLE (by omega : m - 1 ≤ n) fun j hj ↦ by simp [he_W₀ j hj]] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : idxLt hmn j = Fin.castLE (by omega) j := Fin.ext rfl
      simp [hj, Real.norm_eq_abs, sq_abs]
    have hne_m1 : Nonempty (Fin (m - 1)) := Fin.pos_iff_nonempty.1 (by omega)
    have hex_j₀ : ∃ j₀ : Fin (m - 1), 1 / (m : ℝ) ≤ (e.ofLp (idxLt hmn j₀)) ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hlt_sum : (∑ j : Fin (m - 1), (e.ofLp (idxLt hmn j)) ^ 2) <
          ∑ _j : Fin (m - 1), (1 / (m : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlt j
      have hle_one : (∑ _j : Fin (m - 1), (1 / (m : ℝ))) ≤ 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div, div_le_one (by positivity)]
        exact_mod_cast Nat.sub_le m 1
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_j₀
    have he_j₀ : 1 / √(m : ℝ) ≤ |e.ofLp (idxLt hmn j₀)| := by
      have : (1 / √(m : ℝ)) ^ 2 ≤ |e.ofLp (idxLt hmn j₀)| ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity), sq_abs]; exact hj₀
      exact (abs_le_of_sq_le_sq' this (abs_nonneg _)).2
    let δ := r / (8 * (m : ℝ) ^ 2)
    have hδ0 : 0 ≤ δ := by positivity
    have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := le_self_pow₀ hm1_r two_ne_zero
    have hδ1 : δ ≤ 1 / 2 := by
      calc r / (8 * (m : ℝ) ^ 2) ≤ (1 / 4) / (8 * 1 ^ 2) :=
            div_le_div₀ (by positivity) hr_le4 (by positivity)
              (by linarith [one_le_pow₀ hm1_r (n := 2)])
        _ ≤ 1 / 2 := by norm_num
    let s : Fin m → Set ℝ := fun j ↦
      if hj : j.1 < m - 1 then
        let jj : Fin (m - 1) := ⟨j.1, hj⟩
        if jj = j₀ then offsetIcc (a.x.ofLp (idxLt hmn jj)) r
        else halfStepIcc (a.x.ofLp (idxLt hmn jj)) δ
      else Icc ((i : ℝ) * r + r / 4) ((i : ℝ) * r + 3 * r / 4)
    have hs_j₀ : s (idxLt le_rfl j₀) = offsetIcc (a.x.ofLp (idxLt hmn j₀)) r := by
      simp [s, idxLt, j₀.2]
    have hs_ne : ∀ {j : Fin (m - 1)}, j ≠ j₀ →
        s (idxLt le_rfl j) = halfStepIcc (a.x.ofLp (idxLt hmn j)) δ := fun {j} hjne ↦ by
      have hne' : (⟨j.1, j.2⟩ : Fin (m - 1)) ≠ j₀ := hjne
      simp [s, idxLt, j.2, hne']
    have hs_last_eq : s (idxLast hm1 le_rfl) =
        Icc ((i : ℝ) * r + r / 4) ((i : ℝ) * r + 3 * r / 4) := by
      have hnlt : ¬ (idxLast hm1 le_rfl).1 < m - 1 := by simp [idxLast]
      simp [s, hnlt]
    have hs_unit : ∀ j : Fin (m - 1), s (idxLt le_rfl j) ⊆ Icc (0 : ℝ) 1 := fun j ↦ by
      by_cases hj : j = j₀
      · rw [hj, hs_j₀]
        exact offsetIcc_subset_Icc (ha.1 j₀) hr_pos.le (hr_le4.trans (by norm_num))
      · rw [hs_ne hj]
        exact halfStepIcc_subset_Icc (ha.1 j) hδ0 hδ1
    have hsum_sq : ∀ u : EuclideanSpace ℝ (Fin m), (∀ j, u.ofLp j ∈ s j) →
        (∑ j : Fin (m - 1), (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) ^ 2) ≤
          r ^ 2 := fun u hu ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj₀_term : (u.ofLp (idxLt le_rfl j₀) - a.x.ofLp (idxLt hmn j₀)) ^ 2 ≤ (r / 2) ^ 2 := by
        have huj := hu (idxLt le_rfl j₀)
        rw [hs_j₀] at huj
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_mem_of_mem_offsetIcc huj).2 2
      have hrest : (∑ j ∈ Finset.univ.erase j₀,
          (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) ^ 2) ≤ r ^ 2 / 4 := by
        calc (∑ j ∈ Finset.univ.erase j₀,
              (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) ^ 2)
            ≤ ∑ _j ∈ Finset.univ.erase j₀, δ ^ 2 := Finset.sum_le_sum fun j hj ↦ by
              have hjne : j ≠ j₀ := (Finset.mem_erase.1 hj).1
              have huj := hu (idxLt le_rfl j)
              rw [hs_ne hjne] at huj
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_halfStepIcc huj) 2
          _ = (Finset.univ.erase j₀).card * δ ^ 2 := by simp
          _ ≤ (m : ℝ) * δ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact_mod_cast (Finset.card_erase_le.trans
                (by simp)).trans (Nat.sub_le m 1)
          _ ≤ (m : ℝ) * (r / (8 * (m : ℝ))) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 ?_ 2) (by positivity)
              dsimp only [δ]
              exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith [hm_le_sq])
          _ = r ^ 2 / (64 * (m : ℝ)) := by
              field_simp [hm_pos.ne']; ring
          _ ≤ r ^ 2 / 4 := div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num) (by linarith)
      have hquarter : (r / 2) ^ 2 = r ^ 2 / 4 := by ring
      linarith [sq_nonneg r]
    have hs_last : s (idxLast hm1 le_rfl) ⊆ Ioo ((i : ℝ) * r) (((i : ℝ) + 1) * r) := fun x hx ↦ by
      rw [hs_last_eq] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    let B := (ex1Set n m hm1 hmn ∩ closedBall a (2 * r)) \ parabolicCone a V s₀
    have hsub : {u : EuclideanSpace ℝ (Fin m) | ∀ j, u.ofLp j ∈ s j} ⊆
        coordProjX hmn '' (ParabolicSpace.x '' B) := by
      intro u hu
      obtain ⟨t, ht, hp_ex1, hp_ball, _⟩ := hbuild_ball s hs_unit hsum_sq hs_last u hu
      let p : ParabolicSpace n := ⟨coordProjXPad hmn u, t⟩
      have hp_cone : p ∉ parabolicCone a V s₀ := by
        intro hpc
        rw [mem_parabolicCone_iff_infDist (Or.inr hV),
          infDist_eq_homNorm_proj_orthCompl (Or.inr hV)] at hpc
        have hprojV : proj V (p - a) =
            ⟨(spatialSubmodule V).starProjection (p - a).x, (p - a).t⟩ :=
          proj_apply_of_verticalAxis_le hV.2.2.1 (p - a)
        have horth_x : (proj (orthCompl V) (p - a)).x =
            (p - a).x - (spatialSubmodule V).starProjection (p - a).x := by
          rw [proj_orthCompl_apply]; simp [hprojV]
        have hinner_le : |inner ℝ (p - a).x e| ≤ (proj (orthCompl V) (p - a)).homNorm := by
          have h0 : inner ℝ ((spatialSubmodule V).starProjection (p - a).x) e = 0 :=
            Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) he_orth
          have heq : inner ℝ (p - a).x e = inner ℝ (proj (orthCompl V) (p - a)).x e := by
            rw [horth_x, inner_sub_left, h0, sub_zero]
          calc |inner ℝ (p - a).x e| = |inner ℝ (proj (orthCompl V) (p - a)).x e| := by rw [heq]
            _ ≤ ‖(proj (orthCompl V) (p - a)).x‖ * ‖e‖ := abs_real_inner_le_norm _ _
            _ = ‖(proj (orthCompl V) (p - a)).x‖ := by rw [he_norm, mul_one]
            _ ≤ (proj (orthCompl V) (p - a)).homNorm := norm_x_le_homNorm _
        have hinner_sum : inner ℝ (p - a).x e =
            ∑ j : Fin (m - 1),
              (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) * e.ofLp (idxLt hmn j) := by
          rw [PiLp.inner_apply]
          rw [sum_eq_sum_castLE (by omega : m - 1 ≤ n) fun j hj ↦ by
            simp [he_W₀ j hj]]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjlt : (idxLt hmn j).1 < m := lt_of_lt_of_le j.2 (Nat.sub_le m 1)
          have heq_j : Fin.castLE (by omega : m - 1 ≤ n) j = idxLt hmn j := Fin.ext rfl
          rw [heq_j, RCLike.inner_apply, conj_trivial, mul_comm, sub_x, PiLp.sub_apply]
          dsimp only [p]
          rw [coordProjXPad_lt hmn u hjlt]
          rfl
        have hterm0 : r / (4 * √(m : ℝ)) ≤
            |(u.ofLp (idxLt le_rfl j₀) - a.x.ofLp (idxLt hmn j₀)) * e.ofLp (idxLt hmn j₀)| := by
          have huj := hu (idxLt le_rfl j₀)
          rw [hs_j₀] at huj
          have hgap := (abs_sub_mem_of_mem_offsetIcc huj).1
          rw [abs_mul]
          calc r / (4 * √(m : ℝ)) = (r / 4) * (1 / √(m : ℝ)) := by ring
            _ ≤ |u.ofLp (idxLt le_rfl j₀) - a.x.ofLp (idxLt hmn j₀)| * |e.ofLp (idxLt hmn j₀)| :=
                mul_le_mul hgap he_j₀ (by positivity) (by positivity)
        have hrest_abs :
            |∑ j ∈ Finset.univ.erase j₀,
              (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) * e.ofLp (idxLt hmn j)| ≤
            r / (8 * (m : ℝ)) := by
          calc |∑ j ∈ Finset.univ.erase j₀,
                (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) * e.ofLp (idxLt hmn j)|
              ≤ ∑ j ∈ Finset.univ.erase j₀,
                  |(u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) * e.ofLp (idxLt hmn j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.erase j₀, δ := Finset.sum_le_sum fun j hj ↦ by
                have hjne : j ≠ j₀ := (Finset.mem_erase.1 hj).1
                have huj := hu (idxLt le_rfl j)
                rw [hs_ne hjne] at huj
                have hdiff := abs_sub_le_of_mem_halfStepIcc huj
                have hej : |e.ofLp (idxLt hmn j)| ≤ 1 := by
                  rw [← he_norm, ← Real.norm_eq_abs]
                  exact PiLp.norm_apply_le e (idxLt hmn j)
                rw [abs_mul, ← mul_one δ]
                exact mul_le_mul hdiff hej (abs_nonneg _) hδ0
            _ = (Finset.univ.erase j₀).card * δ := by simp
            _ ≤ (m : ℝ) * δ := by
                refine mul_le_mul_of_nonneg_right ?_ hδ0
                exact_mod_cast (Finset.card_erase_le.trans
                  (by simp)).trans (Nat.sub_le m 1)
            _ = r / (8 * (m : ℝ)) := by
                dsimp only [δ]; field_simp [hm_pos.ne']
        have hsqrt_le_m : √(m : ℝ) ≤ m := by
          conv_rhs => rw [← Real.sqrt_sq hm_pos.le]
          exact Real.sqrt_le_sqrt hm_le_sq
        have h1_8 : r / (8 * (m : ℝ)) ≤ r / (8 * √(m : ℝ)) :=
          div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith [hsqrt_le_m])
        have htri := abs_sub_abs_le_abs_sub
          ((u.ofLp (idxLt le_rfl j₀) - a.x.ofLp (idxLt hmn j₀)) * e.ofLp (idxLt hmn j₀))
          (-(∑ j ∈ Finset.univ.erase j₀,
            (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) * e.ofLp (idxLt hmn j)))
        have hinner_eq : (u.ofLp (idxLt le_rfl j₀) - a.x.ofLp (idxLt hmn j₀)) *
            e.ofLp (idxLt hmn j₀) -
            (-(∑ j ∈ Finset.univ.erase j₀,
              (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) * e.ofLp (idxLt hmn j))) =
            inner ℝ (p - a).x e := by
          rw [hinner_sum, sub_neg_eq_add]
          exact Finset.add_sum_erase Finset.univ
            (fun j : Fin (m - 1) ↦
              (u.ofLp (idxLt le_rfl j) - a.x.ofLp (idxLt hmn j)) * e.ofLp (idxLt hmn j))
            (Finset.mem_univ j₀)
        rw [hinner_eq, abs_neg] at htri
        have hinf_ge : r / (8 * √(m : ℝ)) ≤ (proj (orthCompl V) (p - a)).homNorm := by
          have : r / (4 * √(m : ℝ)) - r / (8 * √(m : ℝ)) = r / (8 * √(m : ℝ)) := by ring
          linarith
        have hd_le : (p - a).homNorm ≤ 2 * r := mem_closedBall.1 hp_ball
        have hs_le : s₀ * (p - a).homNorm ≤ r / (8 * √((m : ℝ) + 1)) := by
          calc s₀ * (p - a).homNorm ≤ s₀ * (2 * r) :=
                mul_le_mul_of_nonneg_left hd_le hs₀.le
            _ = r / (8 * √((m : ℝ) + 1)) := by dsimp only [s₀]; ring
        have hsqrt_lt : √(m : ℝ) < √((m : ℝ) + 1) := Real.sqrt_lt_sqrt hm_pos.le (by linarith)
        have : r / (8 * √((m : ℝ) + 1)) < r / (8 * √(m : ℝ)) :=
          div_lt_div_of_pos_left hr_pos (by positivity) (by linarith)
        linarith
      exact ⟨p.x, ⟨p, ⟨⟨hp_ex1, hp_ball⟩, hp_cone⟩, rfl⟩, coordProjX_coordProjXPad hmn u⟩
    refine hbox_finish s (fun j ↦ ?_) (fun j ↦ ?_) ?_ B hsub
    · by_cases hj : j.1 < m - 1
      · simp only [s, hj, ↓reduceDIte]
        split_ifs <;> [exact measurableSet_offsetIcc _ _; exact measurableSet_halfStepIcc _ _]
      · simp only [s, hj, ↓reduceDIte]; exact measurableSet_Icc
    · by_cases hj : j = j₀
      · rw [hj, hs_j₀, volume_offsetIcc hr_pos.le]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hr_pos.le (by positivity)
          (by linarith [one_le_pow₀ hm1_r (n := 2)]))
      · rw [hs_ne hj, volume_halfStepIcc hδ0]
    · rw [hs_last_eq, Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith

/-- **Example 8.3** (`\label{ex1}`, `main.tex` lines 1079–1108): for $1 \le m \le n$, there exists
a compact Euclidean $m$-rectifiable set $E \subset \mathbb{P}^n$ with
$0 < \mathcal{H}^m_E(E) < \infty$ and $0 < \mathcal{H}^m(E) < \infty$ which is not parabolic
$m$-rectifiable. -/
theorem exists_compact_euclideanRectifiable_not_isParabolicRectifiable
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ E : Set (ParabolicSpace n),
      IsCompact E ∧ IsEuclideanRectifiable n m E ∧
      0 < euclideanHausdorff (m : ℝ) E ∧ euclideanHausdorff (m : ℝ) E < ⊤ ∧
      0 < μH[(m : ℝ)] E ∧ μH[(m : ℝ)] E < ⊤ ∧
      ¬ IsParabolicRectifiable n m E := by
  let E := ex1Set n m hm1 hmn
  have hcomp := ex1Set_isCompact hm1 hmn
  have hrect := ex1Set_euclideanRectifiable hm1 hmn
  obtain ⟨he_pos, he_lt, hp_pos, hp_lt⟩ := ex1Set_hausdorff_pos_lt_top hm1 hmn
  refine ⟨E, hcomp, hrect, he_pos, he_lt, hp_pos, hp_lt, fun hpara ↦ ?_⟩
  obtain ⟨s₀, c₀, hs₀, hc₀, hbound⟩ := ex1Set_cone_lower_bound hm1 hmn
  have hlip : IsParabolicLipRectifiableWith n m (s₀ / 2) E :=
    isLGRectifiable_iff.1 (isParabolicRectifiable_iff.1 hpara) (s₀ / 2) (by linarith)
  have hae := ae_cone_density_zero_of_isParabolicLipRectifiableWith (by linarith : s₀ / 2 < s₀)
    hcomp.measurableSet.nullMeasurableSet hp_lt.ne hlip
  have hex : ∃ a ∈ E, ∃ V : Submodule ℝ (ParabolicSpace n),
      IsHomogeneousPlane n m V ∧
      Tendsto (fun r : ℝ ↦ μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s₀) /
        ENNReal.ofReal r ^ m) (𝓝[>] 0) (𝓝 0) := by
    by_contra hnone
    push Not at hnone
    have hE0 : μH[(m : ℝ)] E = 0 := by
      refine measure_mono_null (fun a ha ↦ ?_) (ae_iff.1 hae)
      simpa using ⟨ha, hnone a ha⟩
    exact hp_pos.ne' hE0
  obtain ⟨a, ha, V, hV, hlim⟩ := hex
  have hr_tend : Tendsto (fun k ↦ 2 * ex1Rad k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds.mul tendsto_ex1Rad).trans (by simp))
      (Eventually.of_forall fun k ↦ mul_pos two_pos (ex1Rad_pos k))
  have hlim_k := hlim.comp hr_tend
  have hge_k : ∀ᶠ k in atTop,
      ENNReal.ofReal c₀ ≤
        μH[(m : ℝ)] ((E ∩ closedBall a (2 * ex1Rad k)) \ parabolicCone a V s₀) /
          ENNReal.ofReal (2 * ex1Rad k) ^ m :=
    eventually_atTop.2 ⟨32, fun k hk ↦ by
      have hr2 : 0 < 2 * ex1Rad k := mul_pos two_pos (ex1Rad_pos k)
      have hpow0 : ENNReal.ofReal (2 * ex1Rad k) ^ m ≠ 0 :=
        pow_ne_zero m (ENNReal.ofReal_pos.2 hr2).ne'
      have hpowT : ENNReal.ofReal (2 * ex1Rad k) ^ m ≠ ⊤ :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [ENNReal.le_div_iff_mul_le (Or.inl hpow0) (Or.inl hpowT),
        ← ENNReal.ofReal_pow hr2.le, ← ENNReal.ofReal_mul hc₀.le]
      exact hbound a ha V hV k hk⟩
  have hle0 : ENNReal.ofReal c₀ ≤ 0 := ge_of_tendsto hlim_k hge_k
  exact (ENNReal.ofReal_pos.2 hc₀).not_ge hle0

end Example8_3

end ParabolicSpace

end Papers.arxiv_2103_16401
