module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.NMSPropagation5D

/-!
# General 5D Multi-Rod Interior Logarithmic Angle Defects (Section 7)

Unconditional evaluation of $(1, 0)$ and $(0, 1)$ logarithmic angle defects on arbitrary interior
axis rods of an asymptotically flat 5D Weyl–Papapetrou multi-rod superposition `(wp5RayComboU,
wp5RayComboV, wp5RayComboAlpha)`, proved unconditionally by direct $\rho \to 0^+$ asymptotic
evaluation of `wp5AngleDefectExpr10` and `wp5AngleDefectExpr01`.

## Main declarations

- **General $(1, 0)$ interior rod defect**: `hasWp5LogAngleDefect10At_wp5RayCombo`.
- **General $(0, 1)$ interior rod defect**: `hasWp5LogAngleDefect01At_wp5RayCombo`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 7 (``), Sections 7.1–7.4: explicit logarithmic angle defects on finite
  interior $(1, 0)$ and $(0, 1)$ axis rods of signed-mass multi-rod configurations.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. General Finite-Rod Asymptotic Splitting Helpers -/

section MultiRodDefectHelpers

private theorem tendsto_finset_sum_5d {ι α : Type*} (I : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ I, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ I, f i x) l (𝓝 (∑ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i I hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i I)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def poleRayLimit (a z : ℝ) : ℝ :=
  if a < z then Real.log (z - a) else Real.log (a - z)

private noncomputable def polePairLimit (a b z : ℝ) : ℝ :=
  if a < z ∧ b < z then (1 / 2) * (Real.log (z - a) + Real.log (z - b))
  else if z < a ∧ z < b then (1 / 2) * (Real.log (a - z) + Real.log (b - z))
  else if a < z ∧ z < b then (1 / 2) * Real.log ((b - a) ^ 2 / (4 * (z - a) * (b - z)))
  else (1 / 2) * Real.log ((a - b) ^ 2 / (4 * (z - b) * (a - z)))

private theorem polePairLimit_lt_gt {a b z : ℝ} (haz : a < z) (hzb : z < b) :
    polePairLimit a b z = Real.log (b - a) - Real.log 2 -
      (1 / 2) * (Real.log (z - a) + Real.log (b - z)) := by
  have hba : 0 < b - a := by linarith
  have hza : 0 < z - a := by linarith
  have hbz : 0 < b - z := by linarith
  simp only [polePairLimit, haz, hzb, not_lt.mpr hzb.le, not_lt.mpr haz.le, and_false,
    false_and, and_self, ↓reduceIte]
  rw [Real.log_div (sq_pos_of_pos hba).ne' (by positivity), Real.log_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity : 4 * (z - a) ≠ 0) hbz.ne',
    Real.log_mul (by norm_num) hza.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  ring

private theorem polePairLimit_gt_lt {a b z : ℝ} (hbz : b < z) (hza : z < a) :
    polePairLimit a b z = Real.log (a - b) - Real.log 2 -
      (1 / 2) * (Real.log (a - z) + Real.log (z - b)) := by
  have hab : 0 < a - b := by linarith
  have hzb : 0 < z - b := by linarith
  have haz : 0 < a - z := by linarith
  simp only [polePairLimit, hbz, hza, not_lt.mpr hza.le, not_lt.mpr hbz.le, and_false,
    false_and, and_self, ↓reduceIte]
  rw [Real.log_div (sq_pos_of_pos hab).ne' (by positivity), Real.log_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity : 4 * (z - b) ≠ 0) haz.ne',
    Real.log_mul (by norm_num) hzb.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  ring

private theorem polePairLimit_eq_split {a b z : ℝ} (ha : a ≠ z) (hb : b ≠ z) :
    polePairLimit a b z =
      ((1 / 2) * (if a < z then 1 else -1) * (if b < z then 1 else -1) *
          (poleRayLimit a z + poleRayLimit b z) +
        if (a < z) ≠ (b < z) then Real.log |b - a| - Real.log 2 else 0) := by
  rcases ha.lt_or_gt with haz | hza <;> rcases hb.lt_or_gt with hbz | hzb
  · simp only [polePairLimit, poleRayLimit, haz, hbz, and_self, ↓reduceIte, ne_eq,
      not_true_eq_false]
    ring
  · rw [polePairLimit_lt_gt haz hzb]
    simp only [haz, not_lt.mpr hzb.le, ↓reduceIte, ne_eq,
      not_false_eq_true, poleRayLimit, abs_of_pos (by linarith : 0 < b - a),
      eq_iff_iff, true_iff, not_false_eq_true]
    ring
  · rw [polePairLimit_gt_lt hbz hza]
    simp only [not_lt.mpr hza.le, hbz, ↓reduceIte, ne_eq, poleRayLimit,
      abs_of_neg (by linarith : b - a < 0), neg_sub, eq_iff_iff, false_iff, not_not]
    ring
  · simp only [polePairLimit, poleRayLimit, not_lt.mpr hza.le, not_lt.mpr hzb.le, hza, hzb,
      and_self, ↓reduceIte, ne_eq, not_true_eq_false]
    ring

private theorem tendsto_lowerRayGreen_sub_log_of_ne {a z : ℝ} (ha : a ≠ z) :
    Tendsto (fun ρ ↦ lowerRayGreen a (ρ, z) -
        (if z < a then 2 * Real.log ρ else 0)) (𝓝[>] 0)
      (𝓝 ((if a < z then 1 else -1) * (Real.log 2 + poleRayLimit a z))) := by
  rcases ha.lt_or_gt with haz | hza
  · have hza_false : ¬(z < a) := not_lt.mpr haz.le
    simp only [hza_false, ↓reduceIte, haz, one_mul, poleRayLimit]
    rw [← Real.log_mul two_ne_zero (sub_pos.mpr haz).ne']
    simpa only [sub_zero] using tendsto_lowerRayGreen_nhdsWithin_zero_of_gt haz
  · have haz_false : ¬(a < z) := not_lt.mpr hza.le
    simp only [hza, ↓reduceIte, haz_false, neg_one_mul, poleRayLimit]
    rw [← Real.log_mul two_ne_zero (sub_pos.mpr hza).ne']
    refine (tendsto_upperRayGreen_nhdsWithin_zero_of_lt hza).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have h := lowerRayGreen_add_upperRayGreen (a := a) (p := (ρ, z)) hρ
    rw [zAxisGreen_apply] at h; linarith

private theorem tendsto_rayPairQuad_sub_log_of_ne {a b z : ℝ} (ha : a ≠ z) (hb : b ≠ z) :
    Tendsto (fun ρ ↦ rayPairQuad a b (ρ, z) -
        (if (a < z) = (b < z) then 0 else Real.log ρ)) (𝓝[>] 0)
      (𝓝 (polePairLimit a b z)) := by
  rcases ha.lt_or_gt with haz | hza <;> rcases hb.lt_or_gt with hbz | hzb
  · simp only [haz, hbz, ↓reduceIte, sub_zero, polePairLimit, and_self]
    have ht := tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_gt haz hbz
    rwa [Real.log_mul (sub_pos.mpr haz).ne' (sub_pos.mpr hbz).ne'] at ht
  · simp only [haz, not_lt.mpr hzb.le, not_lt.mpr haz.le, hzb, eq_iff_iff, iff_false,
      not_true_eq_false, ↓reduceIte, polePairLimit, and_false, false_and, and_self]
    exact tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_gt haz hzb
  · simp only [hza, hbz, not_lt.mpr hza.le, not_lt.mpr hbz.le, eq_iff_iff, false_iff,
      not_true_eq_false, ↓reduceIte, polePairLimit, and_false, false_and, and_self]
    exact tendsto_rayPairQuad_nhdsWithin_zero_of_gt_of_lt hbz hza
  · simp only [not_lt.mpr hza.le, not_lt.mpr hzb.le, hza, hzb, ↓reduceIte, sub_zero,
      polePairLimit, and_self]
    have ht := tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_lt hza hzb
    rwa [Real.log_mul (sub_pos.mpr hza).ne' (sub_pos.mpr hzb).ne'] at ht

private theorem sum_sum_signed_poleRayLimit {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (u : ι₁ → ℝ) (v : ι₂ → ℝ) (f : ι₁ → ℝ) (g : ι₂ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, u i * v j * ((1 / 2) * (f i + g j)) =
      (1 / 2) * (∑ j ∈ J, v j) * (∑ i ∈ I, u i * f i) +
        (1 / 2) * (∑ i ∈ I, u i) * (∑ j ∈ J, v j * g j) := by
  have h1 : ∀ i ∈ I, ∑ j ∈ J, u i * v j * ((1 / 2) * (f i + g j)) =
      (1 / 2) * (u i * f i) * (∑ j ∈ J, v j) + (1 / 2) * u i * (∑ j ∈ J, v j * g j) := by
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem sum_signed_eq_of_gt_zero {ι : Type*} (I : Finset ι) (w a : ι → ℝ) {z S : ℝ}
    (h_ne : ∀ i ∈ I, a i ≠ z)
    (h_gt : ∑ i ∈ I, (if z < a i then w i else 0) = 0)
    (h_tot : ∑ i ∈ I, w i = S) :
    ∑ i ∈ I, w i * (if a i < z then 1 else -1) = S := by
  have h_eq : ∑ i ∈ I, w i * (if a i < z then 1 else -1) =
      (∑ i ∈ I, w i) - 2 * ∑ i ∈ I, (if z < a i then w i else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases (h_ne i hi).lt_or_gt with haz | hza
    · simp [haz, not_lt.mpr haz.le]
    · simp [hza, not_lt.mpr hza.le]; ring
  rw [h_eq, h_gt, h_tot]; ring

private theorem sum_signed_eq_of_lt_zero {ι : Type*} (I : Finset ι) (w a : ι → ℝ) {z S : ℝ}
    (h_ne : ∀ i ∈ I, a i ≠ z)
    (h_lt : ∑ i ∈ I, (if a i < z then w i else 0) = 0)
    (h_tot : ∑ i ∈ I, w i = S) :
    ∑ i ∈ I, w i * (if a i < z then 1 else -1) = -S := by
  have h_eq : ∑ i ∈ I, w i * (if a i < z then 1 else -1) =
      -(∑ i ∈ I, w i) + 2 * ∑ i ∈ I, (if a i < z then w i else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases (h_ne i hi).lt_or_gt with haz | hza
    · simp [haz]; ring
    · simp [not_lt.mpr hza.le]
  rw [h_eq, h_lt, h_tot]; ring

private theorem sum_sum_const_split_eq_zero_of_gt {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (w₁ a₁ : ι₁ → ℝ) (w₂ a₂ : ι₂ → ℝ) (z : ℝ)
    (ha_ne : ∀ i ∈ I, a₁ i ≠ z) (hb_ne : ∀ j ∈ J, a₂ j ≠ z)
    (h_gt1 : ∑ i ∈ I, (if z < a₁ i then w₁ i else 0) = 0)
    (h_gt2 : ∑ j ∈ J, (if z < a₂ j then w₂ j else 0) = 0) :
    ∑ i ∈ I, ∑ j ∈ J, (if (a₁ i < z) ≠ (a₂ j < z) then w₁ i * w₂ j else 0) = 0 := by
  have h_eq : ∑ i ∈ I, ∑ j ∈ J, (if (a₁ i < z) ≠ (a₂ j < z) then w₁ i * w₂ j else 0) =
      (∑ i ∈ I, (if a₁ i < z then w₁ i else 0)) * (∑ j ∈ J, (if z < a₂ j then w₂ j else 0)) +
        (∑ i ∈ I, (if z < a₁ i then w₁ i else 0)) *
          (∑ j ∈ J, (if a₂ j < z then w₂ j else 0)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases (ha_ne i hi).lt_or_gt with hai | hia <;> rcases (hb_ne j hj).lt_or_gt with hbj | hjb
    · simp [hai, hbj, not_lt.mpr hai.le, not_lt.mpr hbj.le]
    · simp [hai, hjb, not_lt.mpr hai.le, not_lt.mpr hjb.le]
    · simp [hia, hbj, not_lt.mpr hia.le, not_lt.mpr hbj.le]
    · simp [hia, hjb, not_lt.mpr hia.le, not_lt.mpr hjb.le]
  rw [h_eq, h_gt1, h_gt2]; ring

private theorem sum_sum_const_split_eq_zero_of_lt {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (w₁ a₁ : ι₁ → ℝ) (w₂ a₂ : ι₂ → ℝ) (z : ℝ)
    (ha_ne : ∀ i ∈ I, a₁ i ≠ z) (hb_ne : ∀ j ∈ J, a₂ j ≠ z)
    (h_lt1 : ∑ i ∈ I, (if a₁ i < z then w₁ i else 0) = 0)
    (h_lt2 : ∑ j ∈ J, (if a₂ j < z then w₂ j else 0) = 0) :
    ∑ i ∈ I, ∑ j ∈ J, (if (a₁ i < z) ≠ (a₂ j < z) then w₁ i * w₂ j else 0) = 0 := by
  have h_eq : ∑ i ∈ I, ∑ j ∈ J, (if (a₁ i < z) ≠ (a₂ j < z) then w₁ i * w₂ j else 0) =
      (∑ i ∈ I, (if a₁ i < z then w₁ i else 0)) * (∑ j ∈ J, (if z < a₂ j then w₂ j else 0)) +
        (∑ i ∈ I, (if z < a₁ i then w₁ i else 0)) *
          (∑ j ∈ J, (if a₂ j < z then w₂ j else 0)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases (ha_ne i hi).lt_or_gt with hai | hia <;> rcases (hb_ne j hj).lt_or_gt with hbj | hjb
    · simp [hai, hbj, not_lt.mpr hai.le, not_lt.mpr hbj.le]
    · simp [hai, hjb, not_lt.mpr hai.le, not_lt.mpr hjb.le]
    · simp [hia, hbj, not_lt.mpr hia.le, not_lt.mpr hbj.le]
    · simp [hia, hjb, not_lt.mpr hia.le, not_lt.mpr hjb.le]
  rw [h_eq, h_lt1, h_lt2]; ring

private theorem wp5_sum_pair_zero_of_gt {α₁ α₂ : Type*} (S₁ : Finset α₁) (S₂ : Finset α₂)
    (w₁ f₁ : α₁ → ℝ) (w₂ f₂ : α₂ → ℝ) (z ρ : ℝ)
    (hf₁ : ∀ x ∈ S₁, f₁ x ≠ z) (hf₂ : ∀ y ∈ S₂, f₂ y ≠ z)
    (hg₁ : ∑ x ∈ S₁, (if z < f₁ x then w₁ x else 0) = 0)
    (hg₂ : ∑ y ∈ S₂, (if z < f₂ y then w₂ y else 0) = 0) :
    ∑ x ∈ S₁, ∑ y ∈ S₂,
      w₁ x * w₂ y * (if (f₁ x < z) = (f₂ y < z) then 0 else Real.log ρ) = 0 := by
  have hsplit : ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y *
      (if (f₁ x < z) = (f₂ y < z) then 0 else Real.log ρ) =
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        (if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y else 0)) * Real.log ρ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h <;> simp_all
  rw [hsplit, sum_sum_const_split_eq_zero_of_gt S₁ S₂ w₁ f₁ w₂ f₂ z hf₁ hf₂ hg₁ hg₂, zero_mul]

private theorem wp5_sum_pair_zero_of_lt {α₁ α₂ : Type*} (S₁ : Finset α₁) (S₂ : Finset α₂)
    (w₁ f₁ : α₁ → ℝ) (w₂ f₂ : α₂ → ℝ) (z ρ : ℝ)
    (hf₁ : ∀ x ∈ S₁, f₁ x ≠ z) (hf₂ : ∀ y ∈ S₂, f₂ y ≠ z)
    (hl₁ : ∑ x ∈ S₁, (if f₁ x < z then w₁ x else 0) = 0)
    (hl₂ : ∑ y ∈ S₂, (if f₂ y < z then w₂ y else 0) = 0) :
    ∑ x ∈ S₁, ∑ y ∈ S₂,
      w₁ x * w₂ y * (if (f₁ x < z) = (f₂ y < z) then 0 else Real.log ρ) = 0 := by
  have hsplit : ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y *
      (if (f₁ x < z) = (f₂ y < z) then 0 else Real.log ρ) =
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        (if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y else 0)) * Real.log ρ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h <;> simp_all
  rw [hsplit, sum_sum_const_split_eq_zero_of_lt S₁ S₂ w₁ f₁ w₂ f₂ z hf₁ hf₂ hl₁ hl₂, zero_mul]

private theorem wp5_polePair_split_of_gt {α₁ α₂ : Type*} (S₁ : Finset α₁) (S₂ : Finset α₂)
    (w₁ f₁ : α₁ → ℝ) (w₂ f₂ : α₂ → ℝ) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ) (z : ℝ)
    (hs₁ : ∀ x ∈ S₁, s₁ x = w₁ x * (if f₁ x < z then 1 else -1))
    (hs₂ : ∀ y ∈ S₂, s₂ y = w₂ y * (if f₂ y < z then 1 else -1))
    (hf₁ : ∀ x ∈ S₁, f₁ x ≠ z) (hf₂ : ∀ y ∈ S₂, f₂ y ≠ z)
    (hg₁ : ∑ x ∈ S₁, (if z < f₁ x then w₁ x else 0) = 0)
    (hg₂ : ∑ y ∈ S₂, (if z < f₂ y then w₂ y else 0) = 0) :
    ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y * polePairLimit (f₁ x) (f₂ y) z =
      (1 / 2) * (∑ y ∈ S₂, s₂ y) * (∑ x ∈ S₁, s₁ x * poleRayLimit (f₁ x) z) +
        (1 / 2) * (∑ x ∈ S₁, s₁ x) * (∑ y ∈ S₂, s₂ y * poleRayLimit (f₂ y) z) +
        ∑ x ∈ S₁, ∑ y ∈ S₂,
          if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y * Real.log |f₂ y - f₁ x| else 0 := by
  have h_rew : ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y * polePairLimit (f₁ x) (f₂ y) z =
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        s₁ x * s₂ y * ((1 / 2) * (poleRayLimit (f₁ x) z + poleRayLimit (f₂ y) z))) +
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y * Real.log |f₂ y - f₁ x| else 0) -
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y else 0) * Real.log 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [polePairLimit_eq_split (hf₁ x hx) (hf₂ y hy), hs₁ x hx, hs₂ y hy]
    split_ifs <;> ring
  rw [h_rew, sum_sum_signed_poleRayLimit,
    sum_sum_const_split_eq_zero_of_gt S₁ S₂ w₁ f₁ w₂ f₂ z hf₁ hf₂ hg₁ hg₂, zero_mul, sub_zero]

private theorem wp5_polePair_split_of_lt {α₁ α₂ : Type*} (S₁ : Finset α₁) (S₂ : Finset α₂)
    (w₁ f₁ : α₁ → ℝ) (w₂ f₂ : α₂ → ℝ) (s₁ : α₁ → ℝ) (s₂ : α₂ → ℝ) (z : ℝ)
    (hs₁ : ∀ x ∈ S₁, s₁ x = w₁ x * (if f₁ x < z then 1 else -1))
    (hs₂ : ∀ y ∈ S₂, s₂ y = w₂ y * (if f₂ y < z then 1 else -1))
    (hf₁ : ∀ x ∈ S₁, f₁ x ≠ z) (hf₂ : ∀ y ∈ S₂, f₂ y ≠ z)
    (hl₁ : ∑ x ∈ S₁, (if f₁ x < z then w₁ x else 0) = 0)
    (hl₂ : ∑ y ∈ S₂, (if f₂ y < z then w₂ y else 0) = 0) :
    ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y * polePairLimit (f₁ x) (f₂ y) z =
      (1 / 2) * (∑ y ∈ S₂, s₂ y) * (∑ x ∈ S₁, s₁ x * poleRayLimit (f₁ x) z) +
        (1 / 2) * (∑ x ∈ S₁, s₁ x) * (∑ y ∈ S₂, s₂ y * poleRayLimit (f₂ y) z) +
        ∑ x ∈ S₁, ∑ y ∈ S₂,
          if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y * Real.log |f₂ y - f₁ x| else 0 := by
  have h_rew : ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y * polePairLimit (f₁ x) (f₂ y) z =
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        s₁ x * s₂ y * ((1 / 2) * (poleRayLimit (f₁ x) z + poleRayLimit (f₂ y) z))) +
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y * Real.log |f₂ y - f₁ x| else 0) -
      (∑ x ∈ S₁, ∑ y ∈ S₂,
        if (f₁ x < z) ≠ (f₂ y < z) then w₁ x * w₂ y else 0) * Real.log 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [polePairLimit_eq_split (hf₁ x hx) (hf₂ y hy), hs₁ x hx, hs₂ y hy]
    split_ifs <;> ring
  rw [h_rew, sum_sum_signed_poleRayLimit,
    sum_sum_const_split_eq_zero_of_lt S₁ S₂ w₁ f₁ w₂ f₂ z hf₁ hf₂ hl₁ hl₂, zero_mul, sub_zero]

private theorem wp5_interior_10_log_coeff_eq_zero {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (z : ℝ)
    (ha_ne : ∀ i ∈ I, a i ≠ z) (hc_ne : ∀ j ∈ J, c j ≠ z)
    (h_gt_pw : ∑ i ∈ I, (if z < a i then pw i else 0) = 0)
    (h_gt_qw : ∑ j ∈ J, (if z < c j then qw j else 0) = 0) (ρ : ℝ) :
    Real.log ρ +
        ((1 / 4) * (∑ i ∈ I, pw i * (if z < a i then 2 * Real.log ρ else 0) +
            ∑ j ∈ J, qw j * (if z < c j then 2 * Real.log ρ else 0)) -
          (1 / 2) *
            ((∑ i ∈ I, ∑ i' ∈ I,
                pw i * pw i' * (if (a i < z) = (a i' < z) then 0 else Real.log ρ)) +
              (∑ j ∈ J, ∑ j' ∈ J,
                qw j * qw j' * (if (c j < z) = (c j' < z) then 0 else Real.log ρ)) +
              (∑ i ∈ I, ∑ j ∈ J,
                pw i * qw j * (if (a i < z) = (c j < z) then 0 else Real.log ρ)))) -
        (1 / 2) *
          (2 * Real.log ρ + ∑ i ∈ I, pw i * (if z < a i then 2 * Real.log ρ else 0)) = 0 := by
  have h1 : ∑ i ∈ I, pw i * (if z < a i then 2 * Real.log ρ else 0) =
      (∑ i ∈ I, (if z < a i then pw i else 0)) * (2 * Real.log ρ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  have h2 : ∑ j ∈ J, qw j * (if z < c j then 2 * Real.log ρ else 0) =
      (∑ j ∈ J, (if z < c j then qw j else 0)) * (2 * Real.log ρ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [h1, h2, h_gt_pw, h_gt_qw,
    wp5_sum_pair_zero_of_gt I I pw a pw a z ρ ha_ne ha_ne h_gt_pw h_gt_pw,
    wp5_sum_pair_zero_of_gt J J qw c qw c z ρ hc_ne hc_ne h_gt_qw h_gt_qw,
    wp5_sum_pair_zero_of_gt I J pw a qw c z ρ ha_ne hc_ne h_gt_pw h_gt_qw]
  ring

private theorem wp5_interior_01_log_coeff_eq_zero {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (z : ℝ)
    (ha_ne : ∀ i ∈ I, a i ≠ z) (hc_ne : ∀ j ∈ J, c j ≠ z)
    (hpw_tot : ∑ i ∈ I, pw i = -1) (hqw_tot : ∑ j ∈ J, qw j = 1)
    (h_lt_pw : ∑ i ∈ I, (if a i < z then pw i else 0) = 0)
    (h_lt_qw : ∑ j ∈ J, (if c j < z then qw j else 0) = 0) (ρ : ℝ) :
    Real.log ρ +
        ((1 / 4) * (∑ i ∈ I, pw i * (if z < a i then 2 * Real.log ρ else 0) +
            ∑ j ∈ J, qw j * (if z < c j then 2 * Real.log ρ else 0)) -
          (1 / 2) *
            ((∑ i ∈ I, ∑ i' ∈ I,
                pw i * pw i' * (if (a i < z) = (a i' < z) then 0 else Real.log ρ)) +
              (∑ j ∈ J, ∑ j' ∈ J,
                qw j * qw j' * (if (c j < z) = (c j' < z) then 0 else Real.log ρ)) +
              (∑ i ∈ I, ∑ j ∈ J,
                pw i * qw j * (if (a i < z) = (c j < z) then 0 else Real.log ρ)))) -
        (1 / 2) * (∑ j ∈ J, qw j * (if z < c j then 2 * Real.log ρ else 0)) = 0 := by
  have h_gt_pw : ∑ i ∈ I, (if z < a i then pw i else 0) = -1 := by
    have hsum : ∑ i ∈ I, pw i =
        (∑ i ∈ I, (if a i < z then pw i else 0)) + ∑ i ∈ I, (if z < a i then pw i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases (ha_ne i hi).lt_or_gt with hai | hia
      · simp [hai, not_lt.mpr hai.le]
      · simp [hia, not_lt.mpr hia.le]
    linarith
  have h_gt_qw : ∑ j ∈ J, (if z < c j then qw j else 0) = 1 := by
    have hsum : ∑ j ∈ J, qw j =
        (∑ j ∈ J, (if c j < z then qw j else 0)) + ∑ j ∈ J, (if z < c j then qw j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases (hc_ne j hj).lt_or_gt with hcj | hjc
      · simp [hcj, not_lt.mpr hcj.le]
      · simp [hjc, not_lt.mpr hjc.le]
    linarith
  have h1 : ∑ i ∈ I, pw i * (if z < a i then 2 * Real.log ρ else 0) =
      (∑ i ∈ I, (if z < a i then pw i else 0)) * (2 * Real.log ρ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  have h2 : ∑ j ∈ J, qw j * (if z < c j then 2 * Real.log ρ else 0) =
      (∑ j ∈ J, (if z < c j then qw j else 0)) * (2 * Real.log ρ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [h1, h2, h_gt_pw, h_gt_qw,
    wp5_sum_pair_zero_of_lt I I pw a pw a z ρ ha_ne ha_ne h_lt_pw h_lt_pw,
    wp5_sum_pair_zero_of_lt J J qw c qw c z ρ hc_ne hc_ne h_lt_qw h_lt_qw,
    wp5_sum_pair_zero_of_lt I J pw a qw c z ρ ha_ne hc_ne h_lt_pw h_lt_qw]
  ring

private theorem wp5_interior_10_const_cancel {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (z : ℝ)
    (ha_ne : ∀ i ∈ I, a i ≠ z) (hc_ne : ∀ j ∈ J, c j ≠ z)
    (hpw_tot : ∑ i ∈ I, pw i = -1) (hqw_tot : ∑ j ∈ J, qw j = 1)
    (h_gt_pw : ∑ i ∈ I, (if z < a i then pw i else 0) = 0)
    (h_gt_qw : ∑ j ∈ J, (if z < c j then qw j else 0) = 0) :
    -(1 / 4 : ℝ) * (∑ i ∈ I,
        pw i * ((if a i < z then 1 else -1) * (Real.log 2 + poleRayLimit (a i) z))) +
      (1 / 4) * (∑ j ∈ J,
        qw j * ((if c j < z then 1 else -1) * (Real.log 2 + poleRayLimit (c j) z))) -
      (1 / 2) *
        ((∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * polePairLimit (a i) (a i') z) +
          (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * polePairLimit (c j) (c j') z) +
          (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * polePairLimit (a i) (c j) z)) -
      (1 / 2) * Real.log 2 =
      -(1 / 2) * (∑ i ∈ I, ∑ i' ∈ I,
          if (a i < z) ≠ (a i' < z) then pw i * pw i' * Real.log |a i' - a i| else 0) -
        (1 / 2) * (∑ j ∈ J, ∑ j' ∈ J,
          if (c j < z) ≠ (c j' < z) then qw j * qw j' * Real.log |c j' - c j| else 0) -
        (1 / 2) * (∑ i ∈ I, ∑ j ∈ J,
          if (a i < z) ≠ (c j < z) then pw i * qw j * Real.log |c j - a i| else 0) := by
  let sp : ι₁ → ℝ := fun i ↦ pw i * (if a i < z then 1 else -1)
  let sq : ι₂ → ℝ := fun j ↦ qw j * (if c j < z then 1 else -1)
  have hsp_tot : ∑ i ∈ I, sp i = -1 := sum_signed_eq_of_gt_zero I pw a ha_ne h_gt_pw hpw_tot
  have hsq_tot : ∑ j ∈ J, sq j = 1 := sum_signed_eq_of_gt_zero J qw c hc_ne h_gt_qw hqw_tot
  have hA : ∑ i ∈ I,
      pw i * ((if a i < z then 1 else -1) * (Real.log 2 + poleRayLimit (a i) z)) =
      (∑ i ∈ I, sp i) * Real.log 2 + ∑ i ∈ I, sp i * poleRayLimit (a i) z := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [sp]; ring
  have hB : ∑ j ∈ J,
      qw j * ((if c j < z then 1 else -1) * (Real.log 2 + poleRayLimit (c j) z)) =
      (∑ j ∈ J, sq j) * Real.log 2 + ∑ j ∈ J, sq j * poleRayLimit (c j) z := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [sq]; ring
  have hS1 := wp5_polePair_split_of_gt I I pw a pw a sp sp z
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha_ne ha_ne h_gt_pw h_gt_pw
  have hS2 := wp5_polePair_split_of_gt J J qw c qw c sq sq z
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hc_ne hc_ne h_gt_qw h_gt_qw
  have hS3 := wp5_polePair_split_of_gt I J pw a qw c sp sq z
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha_ne hc_ne h_gt_pw h_gt_qw
  rw [hA, hB, hS1, hS2, hS3, hsp_tot, hsq_tot]
  ring

private theorem wp5_interior_01_const_cancel {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (z : ℝ)
    (ha_ne : ∀ i ∈ I, a i ≠ z) (hc_ne : ∀ j ∈ J, c j ≠ z)
    (hpw_tot : ∑ i ∈ I, pw i = -1) (hqw_tot : ∑ j ∈ J, qw j = 1)
    (h_lt_pw : ∑ i ∈ I, (if a i < z then pw i else 0) = 0)
    (h_lt_qw : ∑ j ∈ J, (if c j < z then qw j else 0) = 0) :
    (1 / 4 : ℝ) * (∑ i ∈ I,
        pw i * ((if a i < z then 1 else -1) * (Real.log 2 + poleRayLimit (a i) z))) -
      (1 / 4) * (∑ j ∈ J,
        qw j * ((if c j < z then 1 else -1) * (Real.log 2 + poleRayLimit (c j) z))) -
      (1 / 2) *
        ((∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * polePairLimit (a i) (a i') z) +
          (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * polePairLimit (c j) (c j') z) +
          (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * polePairLimit (a i) (c j) z)) -
      (1 / 2) * Real.log 2 =
      -(1 / 2) * (∑ i ∈ I, ∑ i' ∈ I,
          if (a i < z) ≠ (a i' < z) then pw i * pw i' * Real.log |a i' - a i| else 0) -
        (1 / 2) * (∑ j ∈ J, ∑ j' ∈ J,
          if (c j < z) ≠ (c j' < z) then qw j * qw j' * Real.log |c j' - c j| else 0) -
        (1 / 2) * (∑ i ∈ I, ∑ j ∈ J,
          if (a i < z) ≠ (c j < z) then pw i * qw j * Real.log |c j - a i| else 0) := by
  let sp : ι₁ → ℝ := fun i ↦ pw i * (if a i < z then 1 else -1)
  let sq : ι₂ → ℝ := fun j ↦ qw j * (if c j < z then 1 else -1)
  have hsp_tot : ∑ i ∈ I, sp i = 1 := by
    have h := sum_signed_eq_of_lt_zero I pw a ha_ne h_lt_pw hpw_tot
    simpa [sp, neg_neg] using h
  have hsq_tot : ∑ j ∈ J, sq j = -1 := by
    have h := sum_signed_eq_of_lt_zero J qw c hc_ne h_lt_qw hqw_tot
    simpa [sq] using h
  have hA : ∑ i ∈ I,
      pw i * ((if a i < z then 1 else -1) * (Real.log 2 + poleRayLimit (a i) z)) =
      (∑ i ∈ I, sp i) * Real.log 2 + ∑ i ∈ I, sp i * poleRayLimit (a i) z := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [sp]; ring
  have hB : ∑ j ∈ J,
      qw j * ((if c j < z then 1 else -1) * (Real.log 2 + poleRayLimit (c j) z)) =
      (∑ j ∈ J, sq j) * Real.log 2 + ∑ j ∈ J, sq j * poleRayLimit (c j) z := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [sq]; ring
  have hS1 := wp5_polePair_split_of_lt I I pw a pw a sp sp z
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha_ne ha_ne h_lt_pw h_lt_pw
  have hS2 := wp5_polePair_split_of_lt J J qw c qw c sq sq z
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hc_ne hc_ne h_lt_qw h_lt_qw
  have hS3 := wp5_polePair_split_of_lt I J pw a qw c sp sq z
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha_ne hc_ne h_lt_pw h_lt_qw
  rw [hA, hB, hS1, hS2, hS3, hsp_tot, hsq_tot]
  ring

end MultiRodDefectHelpers

/-! ### 2. General Multi-Rod Interior Defect Theorems -/

section GeneralMultiRodDefect5D

private theorem wp5_sum_mul_sub {α : Type*} (S : Finset α) (w f g : α → ℝ) :
    ∑ x ∈ S, w x * (f x - g x) = (∑ x ∈ S, w x * f x) - ∑ x ∈ S, w x * g x := by
  simp only [mul_sub, Finset.sum_sub_distrib]

private theorem wp5_sum_mul_sub2 {α₁ α₂ : Type*} (S₁ : Finset α₁) (S₂ : Finset α₂)
    (w₁ : α₁ → ℝ) (w₂ : α₂ → ℝ) (f g : α₁ → α₂ → ℝ) :
    ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y * (f x y - g x y) =
      (∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y * f x y) -
        ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x * w₂ y * g x y := by
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Exact $(1, 0)$ logarithmic angle defect at any non-pole point $z$ on a $(1, 0)$ axis rod
(characterized by $\sum_{z < a_i} p_i = 0$ and $\sum_{z < c_j} q_j = 0$) of an asymptotically flat
5D Weyl–Papapetrou multi-rod superposition `(wp5RayComboU, wp5RayComboV, wp5RayComboAlpha)`. -/
theorem hasWp5LogAngleDefect10At_wp5RayCombo {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {z : ℝ} (ha_ne : ∀ i ∈ I, a i ≠ z) (hc_ne : ∀ j ∈ J, c j ≠ z)
    (h_gt_pw : ∑ i ∈ I, (if z < a i then pw i else 0) = 0)
    (h_gt_qw : ∑ j ∈ J, (if z < c j then qw j else 0) = 0) :
    HasWp5LogAngleDefect10At (wp5RayComboU I pw a) (wp5RayComboAlpha I J pw a qw c) z
      (-(1 / 2) * (∑ i ∈ I, ∑ i' ∈ I,
          if (a i < z) ≠ (a i' < z) then pw i * pw i' * Real.log |a i' - a i| else 0) -
        (1 / 2) * (∑ j ∈ J, ∑ j' ∈ J,
          if (c j < z) ≠ (c j' < z) then qw j * qw j' * Real.log |c j' - c j| else 0) -
        (1 / 2) * (∑ i ∈ I, ∑ j ∈ J,
          if (a i < z) ≠ (c j < z) then pw i * qw j * Real.log |c j - a i| else 0)) := by
  rw [hasWp5LogAngleDefect10At_iff]
  have hA : Tendsto (fun ρ ↦ ∑ i ∈ I, pw i *
      (lowerRayGreen (a i) (ρ, z) - (if z < a i then 2 * Real.log ρ else 0))) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, pw i * ((if a i < z then 1 else -1) * (Real.log 2 + poleRayLimit (a i) z)))) :=
    tendsto_finset_sum_5d I fun i hi ↦
      tendsto_const_nhds.mul (tendsto_lowerRayGreen_sub_log_of_ne (ha_ne i hi))
  have hB : Tendsto (fun ρ ↦ ∑ j ∈ J, qw j *
      (lowerRayGreen (c j) (ρ, z) - (if z < c j then 2 * Real.log ρ else 0))) (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, qw j * ((if c j < z then 1 else -1) * (Real.log 2 + poleRayLimit (c j) z)))) :=
    tendsto_finset_sum_5d J fun j hj ↦
      tendsto_const_nhds.mul (tendsto_lowerRayGreen_sub_log_of_ne (hc_ne j hj))
  have hQ1 : Tendsto (fun ρ ↦ ∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' *
      (rayPairQuad (a i) (a i') (ρ, z) - (if (a i < z) = (a i' < z) then 0 else Real.log ρ)))
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * polePairLimit (a i) (a i') z)) :=
    tendsto_finset_sum_5d I fun i hi ↦ tendsto_finset_sum_5d I fun i' hi' ↦
      tendsto_const_nhds.mul (tendsto_rayPairQuad_sub_log_of_ne (ha_ne i hi) (ha_ne i' hi'))
  have hQ2 : Tendsto (fun ρ ↦ ∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' *
      (rayPairQuad (c j) (c j') (ρ, z) - (if (c j < z) = (c j' < z) then 0 else Real.log ρ)))
      (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * polePairLimit (c j) (c j') z)) :=
    tendsto_finset_sum_5d J fun j hj ↦ tendsto_finset_sum_5d J fun j' hj' ↦
      tendsto_const_nhds.mul (tendsto_rayPairQuad_sub_log_of_ne (hc_ne j hj) (hc_ne j' hj'))
  have hQ3 : Tendsto (fun ρ ↦ ∑ i ∈ I, ∑ j ∈ J, pw i * qw j *
      (rayPairQuad (a i) (c j) (ρ, z) - (if (a i < z) = (c j < z) then 0 else Real.log ρ)))
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * polePairLimit (a i) (c j) z)) :=
    tendsto_finset_sum_5d I fun i hi ↦ tendsto_finset_sum_5d J fun j hj ↦
      tendsto_const_nhds.mul (tendsto_rayPairQuad_sub_log_of_ne (ha_ne i hi) (hc_ne j hj))
  have h_tot := ((((tendsto_const_nhds (x := -(1 / 4 : ℝ))).mul hA).add
    ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hB)).sub
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hQ1.add hQ2).add hQ3))).sub_const
    ((1 / 2 : ℝ) * Real.log 2)
  have h_const := wp5_interior_10_const_cancel I J pw a qw c z ha_ne hc_ne hpw hqw h_gt_pw h_gt_qw
  rw [h_const] at h_tot
  refine h_tot.congr' (Eventually.of_forall fun ρ ↦ ?_)
  have hcanc := wp5_interior_10_log_coeff_eq_zero I J pw a qw c z ha_ne hc_ne h_gt_pw h_gt_qw ρ
  dsimp only
  rw [wp5AngleDefectExpr10_def, wp5RayComboU_def, wp5RayComboAlpha_def, lowerRayCombo_def,
    lowerRayCombo_def, zAxisGreen_apply,
    wp5_sum_mul_sub I pw (fun i ↦ lowerRayGreen (a i) (ρ, z))
      (fun i ↦ if z < a i then 2 * Real.log ρ else 0),
    wp5_sum_mul_sub J qw (fun j ↦ lowerRayGreen (c j) (ρ, z))
      (fun j ↦ if z < c j then 2 * Real.log ρ else 0),
    wp5_sum_mul_sub2 I I pw pw (fun i i' ↦ rayPairQuad (a i) (a i') (ρ, z))
      (fun i i' ↦ if (a i < z) = (a i' < z) then 0 else Real.log ρ),
    wp5_sum_mul_sub2 J J qw qw (fun j j' ↦ rayPairQuad (c j) (c j') (ρ, z))
      (fun j j' ↦ if (c j < z) = (c j' < z) then 0 else Real.log ρ),
    wp5_sum_mul_sub2 I J pw qw (fun i j ↦ rayPairQuad (a i) (c j) (ρ, z))
      (fun i j ↦ if (a i < z) = (c j < z) then 0 else Real.log ρ)]
  linarith

/-- Exact $(0, 1)$ logarithmic angle defect at any non-pole point $z$ on a $(0, 1)$ axis rod
(characterized by $\sum_{a_i < z} p_i = 0$ and $\sum_{c_j < z} q_j = 0$) of an asymptotically flat
5D Weyl–Papapetrou multi-rod superposition `(wp5RayComboU, wp5RayComboV, wp5RayComboAlpha)`. -/
theorem hasWp5LogAngleDefect01At_wp5RayCombo {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {z : ℝ} (ha_ne : ∀ i ∈ I, a i ≠ z) (hc_ne : ∀ j ∈ J, c j ≠ z)
    (h_lt_pw : ∑ i ∈ I, (if a i < z then pw i else 0) = 0)
    (h_lt_qw : ∑ j ∈ J, (if c j < z then qw j else 0) = 0) :
    HasWp5LogAngleDefect01At (wp5RayComboV J qw c) (wp5RayComboAlpha I J pw a qw c) z
      (-(1 / 2) * (∑ i ∈ I, ∑ i' ∈ I,
          if (a i < z) ≠ (a i' < z) then pw i * pw i' * Real.log |a i' - a i| else 0) -
        (1 / 2) * (∑ j ∈ J, ∑ j' ∈ J,
          if (c j < z) ≠ (c j' < z) then qw j * qw j' * Real.log |c j' - c j| else 0) -
        (1 / 2) * (∑ i ∈ I, ∑ j ∈ J,
          if (a i < z) ≠ (c j < z) then pw i * qw j * Real.log |c j - a i| else 0)) := by
  rw [hasWp5LogAngleDefect01At_iff]
  have hA : Tendsto (fun ρ ↦ ∑ i ∈ I, pw i *
      (lowerRayGreen (a i) (ρ, z) - (if z < a i then 2 * Real.log ρ else 0))) (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, pw i * ((if a i < z then 1 else -1) * (Real.log 2 + poleRayLimit (a i) z)))) :=
    tendsto_finset_sum_5d I fun i hi ↦
      tendsto_const_nhds.mul (tendsto_lowerRayGreen_sub_log_of_ne (ha_ne i hi))
  have hB : Tendsto (fun ρ ↦ ∑ j ∈ J, qw j *
      (lowerRayGreen (c j) (ρ, z) - (if z < c j then 2 * Real.log ρ else 0))) (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, qw j * ((if c j < z then 1 else -1) * (Real.log 2 + poleRayLimit (c j) z)))) :=
    tendsto_finset_sum_5d J fun j hj ↦
      tendsto_const_nhds.mul (tendsto_lowerRayGreen_sub_log_of_ne (hc_ne j hj))
  have hQ1 : Tendsto (fun ρ ↦ ∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' *
      (rayPairQuad (a i) (a i') (ρ, z) - (if (a i < z) = (a i' < z) then 0 else Real.log ρ)))
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ i' ∈ I, pw i * pw i' * polePairLimit (a i) (a i') z)) :=
    tendsto_finset_sum_5d I fun i hi ↦ tendsto_finset_sum_5d I fun i' hi' ↦
      tendsto_const_nhds.mul (tendsto_rayPairQuad_sub_log_of_ne (ha_ne i hi) (ha_ne i' hi'))
  have hQ2 : Tendsto (fun ρ ↦ ∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' *
      (rayPairQuad (c j) (c j') (ρ, z) - (if (c j < z) = (c j' < z) then 0 else Real.log ρ)))
      (𝓝[>] 0)
      (𝓝 (∑ j ∈ J, ∑ j' ∈ J, qw j * qw j' * polePairLimit (c j) (c j') z)) :=
    tendsto_finset_sum_5d J fun j hj ↦ tendsto_finset_sum_5d J fun j' hj' ↦
      tendsto_const_nhds.mul (tendsto_rayPairQuad_sub_log_of_ne (hc_ne j hj) (hc_ne j' hj'))
  have hQ3 : Tendsto (fun ρ ↦ ∑ i ∈ I, ∑ j ∈ J, pw i * qw j *
      (rayPairQuad (a i) (c j) (ρ, z) - (if (a i < z) = (c j < z) then 0 else Real.log ρ)))
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ I, ∑ j ∈ J, pw i * qw j * polePairLimit (a i) (c j) z)) :=
    tendsto_finset_sum_5d I fun i hi ↦ tendsto_finset_sum_5d J fun j hj ↦
      tendsto_const_nhds.mul (tendsto_rayPairQuad_sub_log_of_ne (ha_ne i hi) (hc_ne j hj))
  have h_tot := ((((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hA).sub
    ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hB)).sub
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hQ1.add hQ2).add hQ3))).sub_const
    ((1 / 2 : ℝ) * Real.log 2)
  have h_const := wp5_interior_01_const_cancel I J pw a qw c z ha_ne hc_ne hpw hqw h_lt_pw h_lt_qw
  rw [h_const] at h_tot
  refine h_tot.congr' (Eventually.of_forall fun ρ ↦ ?_)
  have hcanc := wp5_interior_01_log_coeff_eq_zero I J pw a qw c z ha_ne hc_ne hpw hqw h_lt_pw
    h_lt_qw ρ
  dsimp only
  rw [wp5AngleDefectExpr01_def, wp5RayComboV_def, wp5RayComboAlpha_def, lowerRayCombo_def,
    lowerRayCombo_def,
    wp5_sum_mul_sub I pw (fun i ↦ lowerRayGreen (a i) (ρ, z))
      (fun i ↦ if z < a i then 2 * Real.log ρ else 0),
    wp5_sum_mul_sub J qw (fun j ↦ lowerRayGreen (c j) (ρ, z))
      (fun j ↦ if z < c j then 2 * Real.log ρ else 0),
    wp5_sum_mul_sub2 I I pw pw (fun i i' ↦ rayPairQuad (a i) (a i') (ρ, z))
      (fun i i' ↦ if (a i < z) = (a i' < z) then 0 else Real.log ρ),
    wp5_sum_mul_sub2 J J qw qw (fun j j' ↦ rayPairQuad (c j) (c j') (ρ, z))
      (fun j j' ↦ if (c j < z) = (c j' < z) then 0 else Real.log ρ),
    wp5_sum_mul_sub2 I J pw qw (fun i j ↦ rayPairQuad (a i) (c j) (ρ, z))
      (fun i j ↦ if (a i < z) = (c j < z) then 0 else Real.log ρ)]
  linarith

end GeneralMultiRodDefect5D

end Papers.arxiv_2105_13260
