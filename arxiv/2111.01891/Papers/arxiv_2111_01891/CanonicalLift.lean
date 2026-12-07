module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.PrimitiveCounting.HardyWright
public import Papers.arxiv_2111_01891.TripodLifting

/-!
# Canonical Sector Lift Equivalence

This module builds on `Papers.arxiv_2111_01891.TripodLifting` to establish the canonical sector
lift bijection `TorusTripod Λ ≃ CanonLiftPair Λ` (`\label{sec:lifting}`, `\label{sec:lift}`).

## Main declarations

* `Papers.arxiv_2111_01891.TorusTripod.CanonLiftPair`,
  `Papers.arxiv_2111_01891.TorusTripod.canonLiftPair_arg_lt`,
  `Papers.arxiv_2111_01891.TorusTripod.canonLengths`,
  `Papers.arxiv_2111_01891.TorusTripod.canonPhi`,
  `Papers.arxiv_2111_01891.TorusTripod.tripodOfCanonLiftPair`,
  `Papers.arxiv_2111_01891.TorusTripod.canonicalLiftEquiv`,
  `Papers.arxiv_2111_01891.TorusTripod.length_eq_norm_torricelliPoint`,
  `Papers.arxiv_2111_01891.TorusTripod.tripodPoint_eq_torusMk_torricelliFermatPoint`.

## Source correspondence

Formalizes `\label{sec:lifting}` and `\label{sec:lift}` of
`Tripods_on_the_Torus_v7.tex` (`arXiv:2111.01891v1`).

## Source notes

- In `\label{lemma:latticepoint}`, $\Delta(0, z, w)$ is written with weak angles $\le 2\pi/3$,
  whereas `\label{sec:intro}` requires $\ell_1, \ell_2, \ell_3 > 0$, corresponding to strict
  interior angles $< 2\pi/3$ (`AllAnglesLtTwoPiDivThree 0 z w`).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology

namespace Papers.arxiv_2111_01891

namespace TorusTripod

open EuclideanGeometry

section CanonicalLift

/-- The canonical sector of lattice endpoint pairs `(z, w) ∈ Λ × Λ` parametrizing tripods on
`FlatTorus Λ`: positive orientation `0 < Im(\bar{z} w)`, all angles strictly less than `2π / 3`,
and Torricelli point in the `120°` sector `0 ≤ arg < 2π / 3`. -/
@[expose] def CanonLiftPair (Λ : Submodule ℤ ℂ) : Set (ℂ × ℂ) :=
  { p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ Λ ∧ 0 < (starRingEnd ℂ p.1 * p.2).im ∧
    AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧
    0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
    Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3 }

/-- Definitional formula for `TorusTripod.CanonLiftPair`. -/
theorem canonLiftPair_def (Λ : Submodule ℤ ℂ) : CanonLiftPair Λ =
    { p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ Λ ∧ 0 < (starRingEnd ℂ p.1 * p.2).im ∧
      AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧ 0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3 } := rfl

/-- Membership characterization for `TorusTripod.CanonLiftPair`. -/
@[simp, grind =] theorem mem_canonLiftPair_iff {Λ : Submodule ℤ ℂ} {p : ℂ × ℂ} :
    p ∈ CanonLiftPair Λ ↔ p.1 ∈ Λ ∧ p.2 ∈ Λ ∧ 0 < (starRingEnd ℂ p.1 * p.2).im ∧
      AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧ 0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3 := Iff.rfl

private lemma arg_pos_lt_pi_div_two {a : ℂ} (hre : 0 < a.re) (him : 0 < a.im) :
    0 < Complex.arg a ∧ Complex.arg a < π / 2 :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
    (Ne.symm fun h ↦ him.ne' (Complex.arg_eq_zero_iff.mp h).2),
   (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2⟩

private lemma arg_neg_gt_neg_pi_div_two {a : ℂ} (hre : 0 < a.re) (him : a.im < 0) :
    -(π / 2) < Complex.arg a ∧ Complex.arg a < 0 :=
  ⟨(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1, Complex.arg_neg_iff.mpr him⟩

private lemma arg_torricelliRoot : Complex.arg torricelliRoot = π / 3 := by
  rw [torricelliRoot_def, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma arg_conj_torricelliRoot : Complex.arg (starRingEnd ℂ torricelliRoot) = -(π / 3) := by
  rw [show starRingEnd ℂ torricelliRoot = Complex.exp (((-(π / 3) : ℝ) : ℂ) * Complex.I) by
      rw [torricelliRoot_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Angle ordering without branch-cut wraparound in the canonical sector: if `0 < Im(\bar{z} w)`,
`AllAnglesLtTwoPiDivThree 0 z w`, and `0 ≤ arg (torricelliPoint z w) < 2π / 3`, then `z ≠ 0`,
`w ≠ 0`, and `arg z < arg w < π + arg z`. -/
theorem canonLiftPair_arg_lt {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im)
    (hAng : AllAnglesLtTwoPiDivThree 0 z w)
    (harg0 : 0 ≤ Complex.arg (torricelliPoint z w))
    (harg1 : Complex.arg (torricelliPoint z w) < 2 * π / 3) :
    z ≠ 0 ∧ w ≠ 0 ∧ Complex.arg z < Complex.arg w ∧ Complex.arg w < π + Complex.arg z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hzw
  have hu0 : torricelliPoint z w ≠ 0 := torricelliPoint_ne_zero_of_im_pos hzw
  have htr_ne : torricelliRoot ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_torricelliRoot]; exact one_ne_zero
  obtain ⟨hs, ht1, ht2⟩ := (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords hzw).mp hAng
  let α : ℂ := (torricelliCoordS z w : ℂ) +
    (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot
  let β : ℂ := (torricelliCoordS z w : ℂ) + (torricelliCoordT2 z w : ℂ) * torricelliRoot
  have hα_re : 0 < α.re := by simp [α]; linarith
  have hα_im : α.im < 0 := by
    simp only [α, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      conj_torricelliRoot_im, zero_mul, add_zero, zero_add]
    exact mul_neg_of_pos_of_neg ht1 (neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num))
      two_pos))
  obtain ⟨hα_bd, hα_neg⟩ := arg_neg_gt_neg_pi_div_two hα_re hα_im
  have hα_mul0 : α ≠ 0 := fun h ↦ by simp [h] at hα_re
  have hαr_eq : α * torricelliRoot =
      (torricelliCoordS z w : ℂ) * torricelliRoot + (torricelliCoordT1 z w : ℂ) := by
    dsimp [α]; rw [add_mul, mul_assoc, mul_comm (starRingEnd ℂ torricelliRoot), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_torricelliRoot]; push_cast; ring
  have hαr_arg : (α * torricelliRoot).arg = Complex.arg α + π / 3 := by
    have := Complex.arg_mul hα_mul0 htr_ne ⟨by rw [arg_torricelliRoot]; linarith [Real.pi_pos],
      by rw [arg_torricelliRoot]; linarith [Real.pi_pos]⟩
    rwa [arg_torricelliRoot] at this
  have hα_gt : -(π / 3) < Complex.arg α := by
    have hr := arg_pos_lt_pi_div_two (a := α * torricelliRoot)
      (by rw [hαr_eq]; simp [torricelliRoot_re]; linarith)
      (by rw [hαr_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, torricelliRoot_re, torricelliRoot_im, zero_mul, add_zero]; positivity)
    linarith
  have hβ_re : 0 < β.re := by simp [β]; linarith
  have hβ_im : 0 < β.im := by
    simp only [β, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      torricelliRoot_re, torricelliRoot_im, zero_mul, add_zero, zero_add]; positivity
  obtain ⟨hβ_pos, hβ_lt2⟩ := arg_pos_lt_pi_div_two hβ_re hβ_im
  have hβ_mul0 : β ≠ 0 := fun h ↦ by simp [h] at hβ_re
  have hβc_eq : β * starRingEnd ℂ torricelliRoot =
      (torricelliCoordS z w : ℂ) * starRingEnd ℂ torricelliRoot + (torricelliCoordT2 z w : ℂ) := by
    dsimp [β]; rw [add_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_torricelliRoot]; push_cast; ring
  have hβc_arg : (β * starRingEnd ℂ torricelliRoot).arg = Complex.arg β + -(π / 3) := by
    have := Complex.arg_mul hβ_mul0 (mt (map_eq_zero (starRingEnd ℂ)).mp htr_ne)
      ⟨by rw [arg_conj_torricelliRoot]; linarith [Real.pi_pos],
       by rw [arg_conj_torricelliRoot]; linarith [Real.pi_pos]⟩
    rwa [arg_conj_torricelliRoot] at this
  have hβ_lt : Complex.arg β < π / 3 := by
    have hlt0 : (β * starRingEnd ℂ torricelliRoot).arg < 0 := Complex.arg_neg_iff.mpr <| by
      rw [hβc_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        conj_torricelliRoot_re, conj_torricelliRoot_im, zero_mul, add_zero, mul_neg]
      exact neg_lt_zero.mpr (mul_pos hs (div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos))
    linarith
  have hz_arg : Complex.arg z = Complex.arg α + Complex.arg (torricelliPoint z w) := by
    nth_rw 1 [eq_torricelliCoord_mul_torricelliPoint_fst hzw]
    exact Complex.arg_mul hα_mul0 hu0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hw_arg : Complex.arg w = Complex.arg β + Complex.arg (torricelliPoint z w) := by
    nth_rw 1 [eq_torricelliCoord_mul_torricelliPoint_snd hzw]
    exact Complex.arg_mul hβ_mul0 hu0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨hz0, hw0, by linarith, by linarith [Real.pi_pos]⟩

private lemma tripodLegVec_one_eq_exp :
    tripodLegVec 1 = Complex.exp (((2 * π / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [tripodLegVec_one, torricelliRoot_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma tripodLegVec_two_eq_exp :
    tripodLegVec 2 = Complex.exp ((-(2 * π / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [tripodLegVec_two, ← map_pow, torricelliRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_conj,
    map_mul, map_natCast, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring

private lemma arg_mul_eq_of_mem_Ioc {v : ℂ} (hv : v ≠ 0) {φ : ℝ} (hφ : φ ∈ Set.Ioc (-π) π)
    {k : Fin 3} (hk : Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp ((v.arg : ℂ) * Complex.I) * tripodLegVec k) :
    Complex.arg (v * tripodLegVec k) = φ := by
  rw [(Complex.norm_mul_exp_arg_mul_I v).symm, mul_assoc, ← hk, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hv) hφ

private lemma exists_unique_sector_rotation {v : ℂ} (hv : v ≠ 0) :
    ∃! k : Fin 3, 0 ≤ Complex.arg (v * tripodLegVec k) ∧
      Complex.arg (v * tripodLegVec k) < 2 * π / 3 := by
  have hθ := Complex.arg_mem_Ioc v; have hπ := Real.pi_pos
  have hex1 : ∀ θ : ℝ, Complex.exp (((θ + 2 * π / 3 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * tripodLegVec 1 := fun θ ↦ by
    rw [tripodLegVec_one_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hex1' : ∀ θ : ℝ, Complex.exp (((θ - 4 * π / 3 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * tripodLegVec 1 := fun θ ↦ by
    rw [show θ - 4 * π / 3 = (θ + 2 * π / 3) - 2 * π by ring, Complex.ofReal_sub, sub_mul,
      Complex.exp_sub, show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; rfl,
      Complex.exp_two_pi_mul_I, div_one, hex1]
  have hex2 : ∀ θ : ℝ, Complex.exp (((θ - 2 * π / 3 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * tripodLegVec 2 := fun θ ↦ by
    rw [tripodLegVec_two_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hex2' : ∀ θ : ℝ, Complex.exp (((θ + 4 * π / 3 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * tripodLegVec 2 := fun θ ↦ by
    rw [show θ + 4 * π / 3 = (θ - 2 * π / 3) + 2 * π by ring, Complex.ofReal_add, add_mul,
      Complex.exp_add, show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; rfl,
      Complex.exp_two_pi_mul_I, mul_one, hex2]
  have h0 : Complex.arg (v * tripodLegVec 0) = v.arg := by simp
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  by_cases h1 : 0 ≤ v.arg <;> by_cases h2 : v.arg < 2 * π / 3
  · refine ⟨0, ⟨by rwa [h0], by rwa [h0]⟩, fun k hk ↦ ?_⟩
    rcases hfin3 k with rfl | rfl | rfl
    · rfl
    · by_cases hpi : v.arg + 2 * π / 3 ≤ π
      · linarith [arg_mul_eq_of_mem_Ioc hv ⟨by linarith, hpi⟩ (hex1 v.arg), hk.2]
      · linarith [arg_mul_eq_of_mem_Ioc hv ⟨by linarith, by linarith⟩ (hex1' v.arg), hk.1]
    · linarith [arg_mul_eq_of_mem_Ioc hv ⟨by linarith, by linarith⟩ (hex2 v.arg), hk.1]
  · have := arg_mul_eq_of_mem_Ioc hv ⟨by linarith, by linarith [hθ.2]⟩ (hex2 v.arg)
    refine ⟨2, ⟨by linarith, by linarith [hθ.2]⟩, fun k hk ↦ ?_⟩
    rcases hfin3 k with rfl | rfl | rfl
    · linarith [hk.2, h0]
    · linarith [arg_mul_eq_of_mem_Ioc hv ⟨by linarith, by linarith [hθ.2]⟩ (hex1' v.arg),
        hk.1, hθ.2]
    · rfl
  · by_cases h3 : -(2 * π / 3) ≤ v.arg
    · have := arg_mul_eq_of_mem_Ioc hv ⟨by linarith, by linarith⟩ (hex1 v.arg)
      refine ⟨1, ⟨by linarith, by linarith⟩, fun k hk ↦ ?_⟩
      rcases hfin3 k with rfl | rfl | rfl
      · linarith [hk.1, h0]
      · rfl
      · by_cases hpi : -π < v.arg - 2 * π / 3
        · linarith [arg_mul_eq_of_mem_Ioc hv ⟨hpi, by linarith⟩ (hex2 v.arg), hk.1]
        · linarith [arg_mul_eq_of_mem_Ioc hv ⟨by linarith, by linarith⟩ (hex2' v.arg), hk.2]
    · have := arg_mul_eq_of_mem_Ioc hv ⟨by linarith [hθ.1], by linarith⟩ (hex2' v.arg)
      refine ⟨2, ⟨by linarith [hθ.1], by linarith⟩, fun k hk ↦ ?_⟩
      rcases hfin3 k with rfl | rfl | rfl
      · linarith [hk.1, h0]
      · linarith [arg_mul_eq_of_mem_Ioc hv ⟨by linarith [hθ.1], by linarith⟩ (hex1 v.arg), hk.1]
      · rfl
  · exact absurd (lt_trans (lt_of_not_ge h1) (by positivity)) h2

/-- Homogeneity of `torricelliPoint` and barycentric Torricelli coordinates under positive real
scaling. -/
theorem torricelliCoords_smul {z w : ℂ} {c : ℝ} (hc : 0 < c) :
    torricelliPoint ((c : ℂ) * z) ((c : ℂ) * w) = (c : ℂ) * torricelliPoint z w ∧
    torricelliCoordS ((c : ℂ) * z) ((c : ℂ) * w) = torricelliCoordS z w ∧
    torricelliCoordT1 ((c : ℂ) * z) ((c : ℂ) * w) = torricelliCoordT1 z w ∧
    torricelliCoordT2 ((c : ℂ) * z) ((c : ℂ) * w) = torricelliCoordT2 z w := by
  have hpt : torricelliPoint ((c : ℂ) * z) ((c : ℂ) * w) = (c : ℂ) * torricelliPoint z w := by
    simp only [torricelliPoint_def]; ring
  have him : (starRingEnd ℂ ((c : ℂ) * z) * ((c : ℂ) * w)).im =
      c ^ 2 * (starRingEnd ℂ z * w).im := by
    rw [map_mul, Complex.conj_ofReal]; simp [Complex.mul_im]; ring
  have hnorm : ‖torricelliPoint ((c : ℂ) * z) ((c : ℂ) * w)‖ = c * ‖torricelliPoint z w‖ := by
    rw [hpt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  refine ⟨hpt, ?_, ?_, ?_⟩
  · rw [torricelliCoordS_def, torricelliCoordS_def, hnorm, him, ← Complex.real_smul,
      ← Complex.real_smul, real_inner_smul_left, real_inner_smul_right]; field_simp [hc2]
  · rw [torricelliCoordT1_def, torricelliCoordT1_def, hnorm, him,
      show -((c : ℂ) * z) = c • (-z) by rw [Complex.real_smul]; ring,
      show (c : ℂ) * w - (c : ℂ) * z = c • (w - z) by rw [Complex.real_smul]; ring,
      real_inner_smul_left, real_inner_smul_right]; field_simp [hc2]
  · rw [torricelliCoordT2_def, torricelliCoordT2_def, hnorm, him,
      show -((c : ℂ) * w) = c • (-w) by rw [Complex.real_smul]; ring,
      show (c : ℂ) * z - (c : ℂ) * w = c • (z - w) by rw [Complex.real_smul]; ring,
      real_inner_smul_left, real_inner_smul_right]; field_simp [hc2]

/-- The three leg lengths `(s * ‖u‖, t₁ * ‖u‖, t₂ * ‖u‖)` attached to a canonical pair `(z, w)`. -/
noncomputable def canonLengths (z w : ℂ) : Fin 3 → ℝ :=
  ![torricelliCoordS z w * ‖torricelliPoint z w‖,
    torricelliCoordT1 z w * ‖torricelliPoint z w‖,
    torricelliCoordT2 z w * ‖torricelliPoint z w‖]

@[simp] theorem canonLengths_zero (z w : ℂ) :
    canonLengths z w 0 = torricelliCoordS z w * ‖torricelliPoint z w‖ := by rfl

@[simp] theorem canonLengths_one (z w : ℂ) :
    canonLengths z w 1 = torricelliCoordT1 z w * ‖torricelliPoint z w‖ := by rfl

@[simp] theorem canonLengths_two (z w : ℂ) :
    canonLengths z w 2 = torricelliCoordT2 z w * ‖torricelliPoint z w‖ := by rfl

/-- Positivity of all three `canonLengths` under `0 < Im(\bar{z} w)` and strict angle bounds. -/
theorem canonLengths_pos {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im)
    (hAng : AllAnglesLtTwoPiDivThree 0 z w) : ∀ i, 0 < canonLengths z w i := by
  obtain ⟨hs, ht1, ht2⟩ := (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords hzw).mp hAng
  have hu : 0 < ‖torricelliPoint z w‖ := norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos hzw)
  intro i; fin_cases i <;> [exact mul_pos hs hu; exact mul_pos ht1 hu; exact mul_pos ht2 hu]

/-- The canonical planar isometry mapping the standard tripod graph onto `(0, z, w)`. -/
noncomputable def canonPhi (z w : ℂ) (hzw : 0 < (starRingEnd ℂ z * w).im) : ℂ ≃ᵢ ℂ :=
  let u := torricelliPoint z w
  have hu : u ≠ 0 := torricelliPoint_ne_zero_of_im_pos hzw
  let v_dir : ℂ := -(u / (‖u‖ : ℂ))
  have hv_norm : ‖v_dir‖ = 1 := by
    simp [v_dir, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hu)]
  (rotation ⟨v_dir, by simp [Submonoid.unitSphere, hv_norm]⟩).toIsometryEquiv.trans
    (IsometryEquiv.addLeft (torricelliFermatPoint 0 z w))

/-- Evaluation formula for `canonPhi z w hzw`. -/
@[simp] theorem canonPhi_apply {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) (x : ℂ) :
    canonPhi z w hzw x =
      torricelliFermatPoint 0 z w + (-(torricelliPoint z w / (‖torricelliPoint z w‖ : ℂ))) * x := by
  rfl

/-- Images of the three standard tripod endpoints under `canonPhi z w hzw` are `0`, `z`, `w`. -/
theorem canonPhi_endpoint {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) (i : Fin 3) :
    canonPhi z w hzw (metricTripodEndpoint (canonLengths z w) i) =
      match i with | 0 => 0 | 1 => z | 2 => w := by
  have hnorm_ne : (‖torricelliPoint z w‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (torricelliPoint_ne_zero_of_im_pos hzw))
  obtain ⟨h0P, h1P, h2P⟩ := torricelliFermatPoint_legs (by simpa using hzw :
    0 < (starRingEnd ℂ (z - 0) * (w - 0)).im)
  simp only [sub_zero] at h0P h1P h2P; rw [canonPhi_apply, metricTripodEndpoint_def]
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hfin3 i with rfl | rfl | rfl
  · simp only [canonLengths, Matrix.cons_val_zero, tripodLegVec_zero, mul_one]
    rw [show (-(torricelliPoint z w / (‖torricelliPoint z w‖ : ℂ))) *
        ((torricelliCoordS z w * ‖torricelliPoint z w‖ : ℝ) : ℂ) =
        -(torricelliCoordS z w : ℂ) * torricelliPoint z w by push_cast; field_simp [hnorm_ne],
      ← h0P]; ring
  · dsimp only [canonLengths]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
      tripodLegVec_one, torricelliRoot_sq]
    rw [show (-(torricelliPoint z w / (‖torricelliPoint z w‖ : ℂ))) *
        (((torricelliCoordT1 z w * ‖torricelliPoint z w‖ : ℝ) : ℂ) *
          -starRingEnd ℂ torricelliRoot) =
        (torricelliCoordT1 z w : ℂ) * (starRingEnd ℂ torricelliRoot * torricelliPoint z w) by
        push_cast; field_simp [hnorm_ne], ← h1P]; ring
  · dsimp only [canonLengths]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      tripodLegVec_two, conj_torricelliRoot_sq]
    rw [show (-(torricelliPoint z w / (‖torricelliPoint z w‖ : ℂ))) *
        (((torricelliCoordT2 z w * ‖torricelliPoint z w‖ : ℝ) : ℂ) * -torricelliRoot) =
        (torricelliCoordT2 z w : ℂ) * (torricelliRoot * torricelliPoint z w) by
        push_cast; field_simp [hnorm_ne], ← h2P]; ring

/-- Immersed tripod constructed from a canonical lift pair `p : CanonLiftPair Λ`. -/
@[expose] noncomputable def tripodOfCanonLiftPair (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (p : CanonLiftPair Λ) : ImmersedTripod Λ where
  lengths := canonLengths p.1.1 p.1.2
  lengths_pos := by exact canonLengths_pos p.2.2.2.1 p.2.2.2.2.1
  immersion x := torusMk Λ (canonPhi p.1.1 p.1.2 p.2.2.2.1 x.1)
  isLocalIsometry x := by
    obtain ⟨r₀, _, hsyst⟩ := ZLattice.exists_pos_forall_mem_ne_zero_le_norm Λ
    refine ⟨r₀ / 4, by positivity, Isometry.of_dist_eq fun x₁ x₂ ↦ ?_⟩
    let Φ := canonPhi p.1.1 p.1.2 p.2.2.2.1
    have hd := (isometryOn_torusMk_ball hsyst (Φ x.1)).dist_eq
      ⟨Φ x₁.1.1, by rw [Metric.mem_ball, Φ.dist_eq]; exact x₁.2⟩
      ⟨Φ x₂.1.1, by rw [Metric.mem_ball, Φ.dist_eq]; exact x₂.2⟩
    rw [Set.domRestrict_apply, Set.domRestrict_apply, Subtype.dist_eq] at hd
    change dist (torusMk Λ (Φ x₁.1.1)) (torusMk Λ (Φ x₂.1.1)) = dist (Φ x₁.1.1) (Φ x₂.1.1) at hd
    rw [Set.domRestrict_apply, Set.domRestrict_apply, Subtype.dist_eq, hd, Φ.dist_eq]; rfl
  endpoints_map_zero i := by
    rw [torusMk_eq_zero_iff, canonPhi_endpoint p.2.2.2.1 i]
    fin_cases i <;> [exact Λ.zero_mem; exact p.2.1; exact p.2.2.1]

@[simp] theorem tripodOfCanonLiftPair_lengths (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (p : CanonLiftPair Λ) :
    (tripodOfCanonLiftPair Λ p).lengths = canonLengths p.1.1 p.1.2 := by rfl

@[simp] theorem tripodOfCanonLiftPair_immersion_apply (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (p : CanonLiftPair Λ) (x : metricTripodGraph (tripodOfCanonLiftPair Λ p).lengths) :
    (tripodOfCanonLiftPair Λ p).immersion x =
      torusMk Λ (canonPhi p.1.1 p.1.2 p.2.2.2.1 x.1) := by rfl

/-- Graph isometry induced by a linear isometry permuting the three tripod leg directions. -/
noncomputable def graphEquivOfLinearIsometry {ℓ₁ ℓ₂ : Fin 3 → ℝ} (Ψ : ℂ ≃ₗᵢ[ℝ] ℂ)
    (σ : Equiv.Perm (Fin 3)) (hleg : ∀ i, Ψ (tripodLegVec i) = tripodLegVec (σ i))
    (hlen : ∀ i, ℓ₁ i = ℓ₂ (σ i)) : metricTripodGraph ℓ₁ ≃ᵢ metricTripodGraph ℓ₂ where
  toFun x := ⟨Ψ x.1, by
    obtain ⟨i, t, ht, hx⟩ := mem_metricTripodGraph_iff.mp x.2
    refine mem_metricTripodGraph_iff.mpr ⟨σ i, t, hlen i ▸ ht, ?_⟩
    rw [hx, ← Complex.real_smul, map_smul, hleg i, Complex.real_smul]⟩
  invFun y := ⟨Ψ.symm y.1, by
    obtain ⟨j, t, ht, hy⟩ := mem_metricTripodGraph_iff.mp y.2
    refine mem_metricTripodGraph_iff.mpr ⟨σ.symm j, t, by simpa [hlen] using ht, ?_⟩
    have hinv : Ψ.symm (tripodLegVec j) = tripodLegVec (σ.symm j) :=
      Ψ.symm_apply_eq.mpr (by rw [hleg, σ.apply_symm_apply])
    rw [hy, ← Complex.real_smul, map_smul, hinv, Complex.real_smul]⟩
  left_inv x := Subtype.ext (Ψ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Ψ.apply_symm_apply y.1)
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq]; exact Ψ.toIsometryEquiv.dist_eq x₁.1 x₂.1

@[simp] theorem graphEquivOfLinearIsometry_apply {ℓ₁ ℓ₂ : Fin 3 → ℝ} (Ψ : ℂ ≃ₗᵢ[ℝ] ℂ)
    (σ : Equiv.Perm (Fin 3)) (hleg : ∀ i, Ψ (tripodLegVec i) = tripodLegVec (σ i))
    (hlen : ∀ i, ℓ₁ i = ℓ₂ (σ i)) (x : metricTripodGraph ℓ₁) :
    (graphEquivOfLinearIsometry Ψ σ hleg hlen x).1 = Ψ x.1 := by rfl

private lemma conj_tripodLegVec_swap (i : Fin 3) :
    Complex.conjLIE (tripodLegVec i) = tripodLegVec (Equiv.swap (1 : Fin 3) 2 i) := by
  fin_cases i
  · simp [Equiv.swap_apply_of_ne_of_ne]
  · simp [tripodLegVec_one, tripodLegVec_two, ← map_pow]
  · simp [tripodLegVec_one, tripodLegVec_two, ← map_pow]

private noncomputable def tripodPullbackConj {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    ImmersedTripod Λ :=
  let σ := Equiv.swap (1 : Fin 3) 2
  let ψ := graphEquivOfLinearIsometry (ℓ₁ := t.lengths ∘ σ) (ℓ₂ := t.lengths)
    Complex.conjLIE σ conj_tripodLegVec_swap (fun _ ↦ rfl)
  { lengths := t.lengths ∘ σ
    lengths_pos := fun i ↦ t.lengths_pos (σ i)
    immersion := fun y ↦ t.immersion (ψ y)
    isLocalIsometry := fun y ↦ by
      obtain ⟨r, hr, hisom⟩ := t.isLocalIsometry (ψ y)
      refine ⟨r, hr, Isometry.of_dist_eq fun y₁ y₂ ↦ ?_⟩
      have hd : dist (t.immersion (ψ y₁.1)) (t.immersion (ψ y₂.1)) = dist (ψ y₁.1) (ψ y₂.1) :=
        hisom.dist_eq ⟨ψ y₁.1, by rw [Metric.mem_ball, ψ.dist_eq]; exact y₁.2⟩
          ⟨ψ y₂.1, by rw [Metric.mem_ball, ψ.dist_eq]; exact y₂.2⟩
      rw [Set.domRestrict_apply, Set.domRestrict_apply, Subtype.dist_eq]
      exact hd.trans (ψ.dist_eq y₁.1 y₂.1)
    endpoints_map_zero := fun i ↦ by
      have heq : ψ ⟨metricTripodEndpoint (t.lengths ∘ σ) i,
          metricTripodEndpoint_mem_metricTripodGraph (t.lengths_pos (σ i)).le⟩ =
          ⟨metricTripodEndpoint t.lengths (σ i),
            metricTripodEndpoint_mem_metricTripodGraph (t.lengths_pos (σ i)).le⟩ :=
        Subtype.ext <| by
          change Complex.conjLIE (metricTripodEndpoint (t.lengths ∘ σ) i) = _
          rw [metricTripodEndpoint_def, Function.comp_apply, Complex.conjLIE_apply, map_mul,
            Complex.conj_ofReal, ← Complex.conjLIE_apply, conj_tripodLegVec_swap i,
            ← metricTripodEndpoint_def]
      rw [heq]; exact t.endpoints_map_zero (σ i) }

private lemma tripodPullbackConj_equiv {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    TripodEquiv (tripodPullbackConj t) t :=
  ⟨graphEquivOfLinearIsometry Complex.conjLIE (Equiv.swap 1 2) conj_tripodLegVec_swap (fun _ ↦ rfl),
    Subtype.ext (by change (Complex.conjLIE (0 : ℂ) : ℂ) = 0; simp), fun _ ↦ rfl⟩

private lemma rotPerm_exists (k : Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, tripodLegVec k * tripodLegVec i = tripodLegVec (σ i) := by
  have hk_mul : ∀ i : Fin 3, ∃ j : Fin 3, tripodLegVec k * tripodLegVec i = tripodLegVec j := by
    intro i; have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases hfin3 k with rfl | rfl | rfl <;> rcases hfin3 i with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rw [tripodLegVec_one_eq_exp, tripodLegVec_two_eq_exp, ← Complex.exp_add,
        show (((2 * π / 3 : ℝ) : ℂ) * Complex.I + ((2 * π / 3 : ℝ) : ℂ) * Complex.I) =
          (-(2 * π / 3 : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
    · exact ⟨0, by rw [tripodLegVec_one_eq_exp, tripodLegVec_two_eq_exp, ← Complex.exp_add]; simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by rw [tripodLegVec_two_eq_exp, tripodLegVec_one_eq_exp, ← Complex.exp_add]; simp⟩
    · exact ⟨1, by rw [tripodLegVec_two_eq_exp, tripodLegVec_one_eq_exp, ← Complex.exp_add,
        show ((-(2 * π / 3 : ℝ) : ℂ) * Complex.I + (-(2 * π / 3 : ℝ) : ℂ) * Complex.I) =
          ((2 * π / 3 : ℝ) : ℂ) * Complex.I - 2 * π * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]⟩
  choose σ₀ hσ₀ using hk_mul
  have hσ_inj : Function.Injective σ₀ := fun i₁ i₂ heq ↦ by
    have h : tripodLegVec k * tripodLegVec i₁ = tripodLegVec k * tripodLegVec i₂ := by
      rw [hσ₀ i₁, hσ₀ i₂, heq]
    exact ((smul_tripodLegVec_eq_iff zero_le_one zero_le_one).mp
      (by simpa using mul_left_cancel₀ (tripodLegVec_ne_zero k) h)).2.resolve_left one_ne_zero
  exact ⟨Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ_inj), hσ₀⟩

private lemma normalize_pos_lift_to_canonLiftPair {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {t : ImmersedTripod Λ} {p₀ u : ℂ} (hu : ‖u‖ = 1)
    (hlift : ∀ x : metricTripodGraph t.lengths, t.immersion x = torusMk Λ (p₀ + u * x.1))
    (hend : ∀ i : Fin 3, p₀ + u * metricTripodEndpoint t.lengths i ∈ Λ) :
    ∃ (k : Fin 3) (σ : Equiv.Perm (Fin 3)) (z w : ℂ) (hp : (z, w) ∈ CanonLiftPair Λ),
      TripodEquiv t (tripodOfCanonLiftPair Λ ⟨(z, w), hp⟩) ∧
      (0 ≤ Complex.arg (-u * tripodLegVec k) ∧ Complex.arg (-u * tripodLegVec k) < 2 * π / 3) ∧
      (let p_shift := p₀ + u * metricTripodEndpoint t.lengths k; let v := u * tripodLegVec k
       (∀ i, tripodLegVec k * tripodLegVec i = tripodLegVec (σ i)) ∧
       z = (p₀ - p_shift) + v * metricTripodEndpoint (t.lengths ∘ σ) 1 ∧
       w = (p₀ - p_shift) + v * metricTripodEndpoint (t.lengths ∘ σ) 2) := by
  have hu_ne : -u ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  obtain ⟨k, ⟨hk0, hk1⟩, _⟩ := exists_unique_sector_rotation hu_ne
  obtain ⟨σ, hσ_mul⟩ := rotPerm_exists k
  let rk : Circle := ⟨tripodLegVec k, by simp [Submonoid.unitSphere]⟩
  let ψ := graphEquivOfLinearIsometry (ℓ₁ := t.lengths ∘ σ) (ℓ₂ := t.lengths)
    (rotation rk) σ hσ_mul (fun _ ↦ rfl)
  let p_shift := p₀ + u * metricTripodEndpoint t.lengths k; let q := p₀ - p_shift
  let v := u * tripodLegVec k; have hv_norm : ‖v‖ = 1 := by simp [v, hu]
  let z := q + v * metricTripodEndpoint (t.lengths ∘ σ) 1
  let w := q + v * metricTripodEndpoint (t.lengths ∘ σ) 2
  have hpt_eq : ∀ i, v * metricTripodEndpoint (t.lengths ∘ σ) i =
      u * metricTripodEndpoint t.lengths (σ i) := fun i ↦ by
    rw [metricTripodEndpoint_def, Function.comp_apply, metricTripodEndpoint_def,
      show v * (↑(t.lengths (σ i)) * tripodLegVec i) =
        u * (↑(t.lengths (σ i)) * (tripodLegVec k * tripodLegVec i)) by dsimp [v]; ring,
      hσ_mul i]
  have hz_Λ : z ∈ Λ := by
    rw [show z = (p₀ + u * metricTripodEndpoint t.lengths (σ 1)) - p_shift by
      dsimp [z, q]; rw [hpt_eq 1]; ring]; exact Λ.sub_mem (hend (σ 1)) (hend k)
  have hw_Λ : w ∈ Λ := by
    rw [show w = (p₀ + u * metricTripodEndpoint t.lengths (σ 2)) - p_shift by
      dsimp [w, q]; rw [hpt_eq 2]; ring]; exact Λ.sub_mem (hend (σ 2)) (hend k)
  have hσ0 : σ 0 = k := ((smul_tripodLegVec_eq_iff zero_le_one zero_le_one).mp
    (by simpa [tripodLegVec_zero] using (hσ_mul 0).symm)).2.resolve_left one_ne_zero
  let ℓ₀ := t.lengths (σ 0); let ℓ₁ := t.lengths (σ 1); let ℓ₂ := t.lengths (σ 2)
  have hℓ₀ : 0 < ℓ₀ := t.lengths_pos (σ 0); have hℓ₁ : 0 < ℓ₁ := t.lengths_pos (σ 1)
  have hℓ₂ : 0 < ℓ₂ := t.lengths_pos (σ 2); have hL_pos : 0 < ℓ₀ + ℓ₁ + ℓ₂ := by positivity
  have hq_eq : q = (ℓ₀ : ℂ) * (-v) := by
    have h0 : q + v * metricTripodEndpoint (t.lengths ∘ σ) 0 = 0 := by
      rw [hpt_eq 0, hσ0]; dsimp [q, p_shift]; ring
    rw [metricTripodEndpoint_def, Function.comp_apply, tripodLegVec_zero, mul_one] at h0
    linear_combination h0
  have hz_form : z = ((ℓ₀ : ℂ) + (ℓ₁ : ℂ) * starRingEnd ℂ torricelliRoot) * (-v) := by
    dsimp [z]; rw [hq_eq, metricTripodEndpoint_def, Function.comp_apply, tripodLegVec_one,
      torricelliRoot_sq]; dsimp [ℓ₁]; ring
  have hw_form : w = ((ℓ₀ : ℂ) + (ℓ₂ : ℂ) * torricelliRoot) * (-v) := by
    dsimp [w]; rw [hq_eq, metricTripodEndpoint_def, Function.comp_apply, tripodLegVec_two,
      conj_torricelliRoot_sq]; dsimp [ℓ₂]; ring
  have hvv : starRingEnd ℂ (-v) * (-v) = 1 := by
    rw [map_neg, mul_neg, neg_mul, neg_neg, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hv_norm]; norm_num
  have hzw_im : 0 < (starRingEnd ℂ z * w).im := by
    rw [hz_form, hw_form, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_conj, show ((ℓ₀ : ℂ) + (ℓ₁ : ℂ) * torricelliRoot) * starRingEnd ℂ (-v) *
          (((ℓ₀ : ℂ) + (ℓ₂ : ℂ) * torricelliRoot) * (-v)) =
          ((ℓ₀ : ℂ) + (ℓ₁ : ℂ) * torricelliRoot) * ((ℓ₀ : ℂ) + (ℓ₂ : ℂ) * torricelliRoot) *
            (starRingEnd ℂ (-v) * (-v)) by ring, hvv, mul_one,
      show (((ℓ₀ : ℂ) + (ℓ₁ : ℂ) * torricelliRoot) *
          ((ℓ₀ : ℂ) + (ℓ₂ : ℂ) * torricelliRoot)).im =
          (ℓ₀ * ℓ₁ + ℓ₀ * ℓ₂ + ℓ₁ * ℓ₂) * (√3 / 2) by
        have hsq : torricelliRoot * torricelliRoot = -starRingEnd ℂ torricelliRoot := by
          simpa [sq] using torricelliRoot_sq
        simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, torricelliRoot_re, torricelliRoot_im]; ring_nf]
    positivity
  have hu_pt : torricelliPoint z w = ((ℓ₀ + ℓ₁ + ℓ₂ : ℝ) : ℂ) * (-v) := by
    have hmul : torricelliRoot * starRingEnd ℂ torricelliRoot = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torricelliRoot]; norm_num
    rw [torricelliPoint_def, hz_form, hw_form,
      show torricelliRoot * (((ℓ₀ : ℂ) + (ℓ₁ : ℂ) * starRingEnd ℂ torricelliRoot) * -v) +
          starRingEnd ℂ torricelliRoot * (((ℓ₀ : ℂ) + (ℓ₂ : ℂ) * torricelliRoot) * -v) =
          ((ℓ₀ : ℂ) * (torricelliRoot + starRingEnd ℂ torricelliRoot) +
            ((ℓ₁ : ℂ) + (ℓ₂ : ℂ)) * (torricelliRoot * starRingEnd ℂ torricelliRoot)) * (-v) by
          ring,
      torricelliRoot_add_conj, hmul]; push_cast; ring
  have hu_ne_pt : torricelliPoint z w ≠ 0 := torricelliPoint_ne_zero_of_im_pos hzw_im
  have hnorm_u : ‖torricelliPoint z w‖ = ℓ₀ + ℓ₁ + ℓ₂ := by
    rw [hu_pt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL_pos.le, norm_neg, hv_norm,
      mul_one]
  have hcoeffs : ((torricelliCoordS z w : ℂ) +
        (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot) =
      ((ℓ₀ / (ℓ₀ + ℓ₁ + ℓ₂) : ℝ) : ℂ) +
        ((ℓ₁ / (ℓ₀ + ℓ₁ + ℓ₂) : ℝ) : ℂ) * starRingEnd ℂ torricelliRoot := by
    refine mul_right_cancel₀ hu_ne_pt ?_
    have hz_lhs := eq_torricelliCoord_mul_torricelliPoint_fst hzw_im
    rw [hu_pt] at hz_lhs; nth_rw 1 [hz_form] at hz_lhs; rw [hu_pt, ← hz_lhs]; push_cast
    field_simp [(by exact_mod_cast hL_pos.ne' : (ℓ₀ : ℂ) + ℓ₁ + ℓ₂ ≠ 0)]
  have ht1_val : torricelliCoordT1 z w = ℓ₁ / (ℓ₀ + ℓ₁ + ℓ₂) := by
    have him := congrArg Complex.im hcoeffs
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      conj_torricelliRoot_im, zero_mul, add_zero, zero_add] at him
    exact mul_right_cancel₀ (neg_ne_zero.mpr (by positivity) : -(√3 / 2) ≠ 0) him
  have hs_val : torricelliCoordS z w = ℓ₀ / (ℓ₀ + ℓ₁ + ℓ₂) := by
    have hre := congrArg Complex.re hcoeffs
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      conj_torricelliRoot_re, zero_mul, sub_zero] at hre; linarith [ht1_val]
  have ht2_val : torricelliCoordT2 z w = ℓ₂ / (ℓ₀ + ℓ₁ + ℓ₂) := by
    have hsum := torricelliCoordS_add_t1_add_t2 hu_ne_pt
    have : ℓ₀ / (ℓ₀ + ℓ₁ + ℓ₂) + ℓ₁ / (ℓ₀ + ℓ₁ + ℓ₂) + ℓ₂ / (ℓ₀ + ℓ₁ + ℓ₂) = 1 := by
      field_simp [hL_pos.ne']
    linarith
  have hAng : AllAnglesLtTwoPiDivThree 0 z w :=
    (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords hzw_im).mpr
      ⟨by rw [hs_val]; positivity, by rw [ht1_val]; positivity, by rw [ht2_val]; positivity⟩
  have harg_pt : Complex.arg (torricelliPoint z w) = Complex.arg (-u * tripodLegVec k) := by
    rw [hu_pt, Complex.arg_real_mul _ hL_pos, show -v = -u * tripodLegVec k by dsimp [v]; ring]
  have hp : (z, w) ∈ CanonLiftPair Λ := ⟨hz_Λ, hw_Λ, hzw_im, hAng, harg_pt ▸ hk0, harg_pt ▸ hk1⟩
  have hP0_eq : torricelliFermatPoint 0 z w = q := by
    simp only [torricelliFermatPoint_def, zero_add, sub_zero]; rw [hs_val, hu_pt, hq_eq]; push_cast
    field_simp [(by exact_mod_cast hL_pos.ne' : (ℓ₀ : ℂ) + ℓ₁ + ℓ₂ ≠ 0)]
  have hlen_eq : ∀ i, (t.lengths ∘ σ) i = canonLengths z w i := fun i ↦ by
    fin_cases i <;> simp only [Function.comp_apply, canonLengths, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    · rw [hs_val, hnorm_u]; change ℓ₀ = _; field_simp [hL_pos.ne']
    · rw [ht1_val, hnorm_u]; change ℓ₁ = _; field_simp [hL_pos.ne']
    · rw [ht2_val, hnorm_u]; change ℓ₂ = _; field_simp [hL_pos.ne']
  have hgraph_eq : metricTripodGraph (t.lengths ∘ σ) =
      metricTripodGraph (tripodOfCanonLiftPair Λ ⟨(z, w), hp⟩).lengths := by
    change metricTripodGraph (t.lengths ∘ σ) = metricTripodGraph (canonLengths z w)
    rw [funext hlen_eq]
  let ψ_eq : metricTripodGraph (t.lengths ∘ σ) ≃ᵢ
      metricTripodGraph (tripodOfCanonLiftPair Λ ⟨(z, w), hp⟩).lengths :=
    ⟨⟨fun x ↦ ⟨x.1, hgraph_eq ▸ x.2⟩, fun y ↦ ⟨y.1, hgraph_eq.symm ▸ y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  refine ⟨k, σ, z, w, hp, ⟨ψ.symm.trans ψ_eq, Subtype.ext (by
    change ((rotation rk).symm 0 : ℂ) = 0; simp), fun x ↦ ?_⟩, ⟨hk0, hk1⟩, hσ_mul, rfl, rfl⟩
  have hinv : (ψ.symm x).1 = (tripodLegVec k)⁻¹ * x.1 := by
    have h1 : (ψ (ψ.symm x)).1 = tripodLegVec k * (ψ.symm x).1 := rfl
    rw [ψ.apply_symm_apply] at h1
    rw [h1, ← mul_assoc, inv_mul_cancel₀ (tripodLegVec_ne_zero k), one_mul]
  have hphi_eq : canonPhi z w hzw_im (ψ.symm x).1 = p₀ + u * x.1 - p_shift := by
    rw [canonPhi_apply, hP0_eq, hnorm_u, hu_pt, show -(((ℓ₀ + ℓ₁ + ℓ₂ : ℝ) : ℂ) * (-v) /
        ((ℓ₀ + ℓ₁ + ℓ₂ : ℝ) : ℂ)) = v by
          rw [mul_neg, neg_div, neg_neg, mul_div_cancel_left₀ _
            (Complex.ofReal_ne_zero.mpr hL_pos.ne')], hinv]
    dsimp [v, q]
    have hmul : u * tripodLegVec k * ((tripodLegVec k)⁻¹ * x.1) = u * x.1 := by
      rw [mul_assoc, ← mul_assoc (tripodLegVec k), mul_inv_cancel₀ (tripodLegVec_ne_zero k),
        one_mul]
    linear_combination hmul
  change torusMk Λ (canonPhi z w hzw_im (ψ.symm x).1) = t.immersion x
  rw [hlift x, torusMk_eq_iff, show canonPhi z w hzw_im (ψ.symm x).1 - (p₀ + u * x.1) = -p_shift
    by rw [hphi_eq]; ring]; exact Λ.neg_mem (hend k)

private lemma exists_canonLiftPair_tripodEquiv {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (t : ImmersedTripod Λ) : ∃ p : CanonLiftPair Λ, TripodEquiv t (tripodOfCanonLiftPair Λ p) := by
  obtain ⟨Φ, p₀, u, hu_norm, hΦ_form, hΦ_lift, hΦ_end⟩ := exists_lift_immersedTripod t
  rcases hΦ_form with hpos | hneg
  · obtain ⟨k, σ, z, w, hp, heq, _⟩ := normalize_pos_lift_to_canonLiftPair hu_norm
      (fun x ↦ by rw [hΦ_lift x, hpos x.1]) (fun i ↦ by rw [← hpos]; exact hΦ_end i)
    exact ⟨⟨(z, w), hp⟩, heq⟩
  · let t₁ := tripodPullbackConj t; let σc := Equiv.swap (1 : Fin 3) 2
    let ψc := graphEquivOfLinearIsometry (ℓ₁ := t.lengths ∘ σc) (ℓ₂ := t.lengths)
      Complex.conjLIE σc conj_tripodLegVec_swap (fun _ ↦ rfl)
    obtain ⟨k, σ, z, w, hp, heq, _⟩ := normalize_pos_lift_to_canonLiftPair (t := t₁) hu_norm
      (fun y ↦ by change t.immersion (ψc y) = _; rw [hΦ_lift (ψc y), hneg (ψc y).1]
                  change torusMk Λ (p₀ + u * starRingEnd ℂ (starRingEnd ℂ y.1)) = _
                  rw [Complex.conj_conj])
      (fun i ↦ by
        have hend_eq : starRingEnd ℂ (metricTripodEndpoint t₁.lengths i) =
            metricTripodEndpoint t.lengths (σc i) := by
          rw [metricTripodEndpoint_def, metricTripodEndpoint_def, map_mul, Complex.conj_ofReal]
          have hlen1 : t₁.lengths i = t.lengths (σc i) := rfl
          rw [hlen1, ← Complex.conjLIE_apply, conj_tripodLegVec_swap i]
        rw [← Complex.conj_conj (metricTripodEndpoint t₁.lengths i), hend_eq, ← hneg]
        exact hΦ_end (σc i))
    exact ⟨⟨(z, w), hp⟩, (equivalence_tripodEquiv Λ).trans
      ((equivalence_tripodEquiv Λ).symm (tripodPullbackConj_equiv t)) heq⟩

private lemma canonLiftPair_inj {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {p₁ p₂ : CanonLiftPair Λ}
    (h : TripodEquiv (tripodOfCanonLiftPair Λ p₁) (tripodOfCanonLiftPair Λ p₂)) : p₁ = p₂ := by
  let t₁ := tripodOfCanonLiftPair Λ p₁; let t₂ := tripodOfCanonLiftPair Λ p₂
  obtain ⟨ψ, h0, himm⟩ := h
  obtain ⟨σ, hlen, hψ_map⟩ :=
    perm_of_isometryEquiv_metricTripodGraph t₁.lengths_pos t₂.lengths_pos ψ h0
  obtain ⟨Ψ, _, hΨ_leg⟩ := exists_linearIsometry_tripodLegVec (fun i ↦ norm_tripodLegVec (σ i))
    (fun i j hij ↦ inner_tripodLegVec_eq_neg_half (σ.injective.ne hij))
  have hΨ_eq : ∀ x : metricTripodGraph t₁.lengths, Ψ x.1 = (ψ x).1 := fun x ↦ by
    obtain ⟨i, s, hs, hx⟩ := mem_metricTripodGraph_iff.mp x.2
    rw [show x = ⟨(s : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, s, hs, rfl⟩⟩ from
      Subtype.ext hx, hψ_map i s hs]
    dsimp only; rw [← Complex.real_smul, map_smul, hΨ_leg i, Complex.real_smul]
  let Φ₁ := canonPhi p₁.1.1 p₁.1.2 p₁.2.2.2.1; let Φ₂ := canonPhi p₂.1.1 p₂.1.2 p₂.2.2.2.1
  obtain ⟨v, _, hv_eq⟩ := lift_immersedTripod_unique (t := t₁) (Φ₁ := Φ₁)
    (Φ₂ := Ψ.toIsometryEquiv.trans Φ₂) (fun _ ↦ rfl) (fun x ↦ by
      rw [← himm x]; change torusMk Λ (Φ₂ (ψ x).1) = torusMk Λ (Φ₂ (Ψ x.1)); rw [hΨ_eq x])
  have h0_val := hv_eq 0
  simp only [IsometryEquiv.trans_apply, LinearIsometryEquiv.coe_toIsometryEquiv, map_zero] at h0_val
  have hP₁ : Φ₁ 0 = torricelliFermatPoint 0 p₁.1.1 p₁.1.2 := by simp [Φ₁, canonPhi_apply]
  have hP₂ : Φ₂ 0 = torricelliFermatPoint 0 p₂.1.1 p₂.1.2 := by simp [Φ₂, canonPhi_apply]
  let i₀ := σ.symm 0
  have hΨ_end : ∀ i, Ψ (metricTripodEndpoint t₁.lengths i) =
      metricTripodEndpoint t₂.lengths (σ i) := fun i ↦ by
    rw [metricTripodEndpoint_def, ← Complex.real_smul, map_smul, hΨ_leg i, Complex.real_smul,
      hlen i, ← metricTripodEndpoint_def]
  have hi₀_eq := hv_eq (metricTripodEndpoint t₁.lengths i₀)
  simp only [IsometryEquiv.trans_apply, LinearIsometryEquiv.coe_toIsometryEquiv] at hi₀_eq
  rw [hΨ_end i₀, show σ i₀ = 0 from σ.apply_symm_apply 0] at hi₀_eq
  change Φ₂ (metricTripodEndpoint (canonLengths p₂.1.1 p₂.1.2) 0) = _ at hi₀_eq
  rw [canonPhi_endpoint p₂.2.2.2.1 0] at hi₀_eq; dsimp only at hi₀_eq
  have hv_neg : v = -Φ₁ (metricTripodEndpoint t₁.lengths i₀) :=
    eq_neg_of_add_eq_zero_right hi₀_eq.symm
  let u₁ := torricelliPoint p₁.1.1 p₁.1.2
  have hu₁ : u₁ ≠ 0 := torricelliPoint_ne_zero_of_im_pos p₁.2.2.2.1
  have hargP₂ : Complex.arg (Φ₂ 0) = Complex.arg (u₁ * tripodLegVec i₀) := by
    have hdiff : Φ₂ 0 = ((t₁.lengths i₀ / ‖u₁‖ : ℝ) : ℂ) * (u₁ * tripodLegVec i₀) := by
      rw [h0_val, hv_neg, ← sub_eq_add_neg, hP₁, canonPhi_apply, metricTripodEndpoint_def]
      dsimp only [u₁]
      have hne : (‖u₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu₁)
      push_cast; field_simp [hne]; ring
    rw [hdiff, Complex.arg_real_mul _ (div_pos (t₁.lengths_pos i₀) (norm_pos_iff.mpr hu₁))]
  have hP₂_arg : Complex.arg (Φ₂ 0) = Complex.arg (torricelliPoint p₂.1.1 p₂.1.2) := by
    rw [hP₂, show torricelliFermatPoint 0 p₂.1.1 p₂.1.2 =
        torricelliFermatPoint 0 p₂.1.1 p₂.1.2 - 0 by ring,
      arg_torricelliFermatPoint_sub_eq_arg_of_allAnglesLt (by simpa using p₂.2.2.2.1)
        p₂.2.2.2.2.1]; simp
  have hi₀_zero : i₀ = 0 := by
    obtain ⟨_, _, hk_uniq⟩ := exists_unique_sector_rotation hu₁
    exact (hk_uniq i₀ ⟨by rw [← hargP₂, hP₂_arg]; exact p₂.2.2.2.2.2.1,
      by rw [← hargP₂, hP₂_arg]; exact p₂.2.2.2.2.2.2⟩).trans
      (hk_uniq 0 ⟨by rw [tripodLegVec_zero, mul_one]; exact p₁.2.2.2.2.2.1,
        by rw [tripodLegVec_zero, mul_one]; exact p₁.2.2.2.2.2.2⟩).symm
  have hv_zero : v = 0 := by
    rw [hv_neg, hi₀_zero]
    change -Φ₁ (metricTripodEndpoint (canonLengths p₁.1.1 p₁.1.2) 0) = 0
    rw [canonPhi_endpoint p₁.2.2.2.1 0, neg_zero]
  have hσ0 : σ 0 = 0 := by nth_rw 1 [← hi₀_zero]; exact σ.apply_symm_apply 0
  have hend1 := hv_eq (metricTripodEndpoint t₁.lengths 1)
  have hend2 := hv_eq (metricTripodEndpoint t₁.lengths 2)
  simp only [IsometryEquiv.trans_apply, LinearIsometryEquiv.coe_toIsometryEquiv] at hend1 hend2
  rw [hΨ_end 1, hv_zero, add_zero] at hend1; rw [hΨ_end 2, hv_zero, add_zero] at hend2
  change Φ₂ (metricTripodEndpoint (canonLengths p₂.1.1 p₂.1.2) (σ 1)) =
      Φ₁ (metricTripodEndpoint (canonLengths p₁.1.1 p₁.1.2) 1) at hend1
  change Φ₂ (metricTripodEndpoint (canonLengths p₂.1.1 p₂.1.2) (σ 2)) =
      Φ₁ (metricTripodEndpoint (canonLengths p₁.1.1 p₁.1.2) 2) at hend2
  rw [canonPhi_endpoint p₁.2.2.2.1 1, canonPhi_endpoint p₂.2.2.2.1 (σ 1)] at hend1
  rw [canonPhi_endpoint p₁.2.2.2.1 2, canonPhi_endpoint p₂.2.2.2.1 (σ 2)] at hend2
  have hσ_ne1 : σ 1 ≠ 0 := by rw [← hσ0]; exact σ.injective.ne (by decide)
  have hσ_ne2 : σ 2 ≠ 0 := by rw [← hσ0]; exact σ.injective.ne (by decide)
  have hσ12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hfin3 (σ 1) with h1 | h1 | h1 <;> rcases hfin3 (σ 2) with h2 | h2 | h2
  all_goals try exact absurd h1 hσ_ne1
  all_goals try exact absurd h2 hσ_ne2
  all_goals try exact absurd (h1.trans h2.symm) hσ12
  · rw [h1] at hend1; rw [h2] at hend2; exact Subtype.ext (Prod.ext hend1.symm hend2.symm)
  · rw [h1] at hend1; rw [h2] at hend2
    have hneg : (starRingEnd ℂ p₁.1.2 * p₁.1.1).im = -(starRingEnd ℂ p₁.1.1 * p₁.1.2).im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    linarith [p₁.2.2.2.1, show 0 < (starRingEnd ℂ p₁.1.2 * p₁.1.1).im by
      simpa [← hend1, ← hend2] using p₂.2.2.2.1]

/-- Canonical sector lift bijection between geometric tripods `TorusTripod Λ` and the sector of
lattice pairs `CanonLiftPair Λ ⊂ Λ × Λ`. -/
@[expose] noncomputable def canonicalLiftEquiv (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] :
    TorusTripod Λ ≃ CanonLiftPair Λ :=
  (Equiv.ofBijective (fun p ↦ Quotient.mk (tripodEquivSetoid Λ) (tripodOfCanonLiftPair Λ p))
    ⟨fun _ _ h ↦ by exact canonLiftPair_inj (Quotient.exact h),
     fun y ↦ Quotient.inductionOn y fun t ↦ by
       obtain ⟨p, hp⟩ := exists_canonLiftPair_tripodEquiv t
       exact ⟨p, Quotient.sound ((equivalence_tripodEquiv Λ).symm hp)⟩⟩).symm

/-- Inverse evaluation of `canonicalLiftEquiv Λ`. -/
@[simp] theorem canonicalLiftEquiv_symm_apply {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (p : CanonLiftPair Λ) : (canonicalLiftEquiv Λ).symm p =
      Quotient.mk (tripodEquivSetoid Λ) (tripodOfCanonLiftPair Λ p) := by rfl

/-- Total length formula under the canonical sector lift: `⅄.length = ‖torricelliPoint z w‖`. -/
theorem length_eq_norm_torricelliPoint {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    ⅄.length = ‖torricelliPoint (canonicalLiftEquiv Λ ⅄).1.1 (canonicalLiftEquiv Λ ⅄).1.2‖ := by
  let p := canonicalLiftEquiv Λ ⅄
  have h⅄ : ⅄ = (canonicalLiftEquiv Λ).symm p := ((canonicalLiftEquiv Λ).symm_apply_apply ⅄).symm
  conv_lhs => rw [h⅄, canonicalLiftEquiv_symm_apply, length_mk]
  change ∑ i : Fin 3, canonLengths p.1.1 p.1.2 i = _
  rw [Fin.sum_univ_three]
  simp only [canonLengths, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [← add_mul, ← add_mul, torricelliCoordS_add_t1_add_t2
    (torricelliPoint_ne_zero_of_im_pos p.2.2.2.1), one_mul]

/-- Tripod point formula under the canonical sector lift:
`⅄.tripodPoint = torusMk Λ (torricelliFermatPoint 0 z w)`. -/
theorem tripodPoint_eq_torusMk_torricelliFermatPoint {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ⅄.tripodPoint = torusMk Λ (torricelliFermatPoint 0
      (canonicalLiftEquiv Λ ⅄).1.1 (canonicalLiftEquiv Λ ⅄).1.2) := by
  let p := canonicalLiftEquiv Λ ⅄
  have h⅄ : ⅄ = (canonicalLiftEquiv Λ).symm p := ((canonicalLiftEquiv Λ).symm_apply_apply ⅄).symm
  conv_lhs => rw [h⅄, canonicalLiftEquiv_symm_apply, tripodPoint_mk]
  change torusMk Λ (canonPhi p.1.1 p.1.2 p.2.2.2.1 0) = _
  simp [canonPhi_apply]; rfl

end CanonicalLift

end TorusTripod

end Papers.arxiv_2111_01891
