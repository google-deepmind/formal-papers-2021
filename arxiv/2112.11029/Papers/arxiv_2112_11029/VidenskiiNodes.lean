module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11029.VidenskiiSystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Points, Sign Alternation, and Moving Domain Nodes

This module constructs the unique interior critical points `critPt` between consecutive zero
nodes, establishes the alternating sign and strict extremality properties of Videnskii–Chebyshev
combinations, and defines the continuous moving-node map `domainNodes` on `videnskiiDomain`
(`arXiv:2112.11029v3`, Section 9, `sec:app`, `thm:vid`) unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_11029.critPt`, `Papers.arxiv_2112_11029.critPt_spec`,
  `Papers.arxiv_2112_11029.critPt_strictMax_on_Icc`: interior critical points between adjacent
  zeros, uniqueness on `(a, b)`, and strict extremality on `[zₖ, zₖ₊₁]`.
* `Papers.arxiv_2112_11029.extZero`, `Papers.arxiv_2112_11029.extZero_strictMono`,
  `Papers.arxiv_2112_11029.sign_combo_pos_on_Ioo`: extended node tuple `(a, z₀, ..., zₙ₋₁, b)`
  and positivity of `(-1)^j * P` on each open subinterval `(extZero j, extZero (j + 1))`.
* `Papers.arxiv_2112_11029.domainCrit`, `Papers.arxiv_2112_11029.continuous_domainCrit`,
  `Papers.arxiv_2112_11029.domainNodes`, `Papers.arxiv_2112_11029.continuous_domainNodes`,
  `Papers.arxiv_2112_11029.domainNodes_spec`: continuous moving critical nodes and full
  alternating-node map on `videnskiiDomain`.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:app` (`thm:vid`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2112_11029
open Filter Function Metric Set Topology

/-! ### Critical Points and Sign Alternation -/

/-- Interior critical point of `videnskiiCombo φ c` strictly between `z k` and `z (k + 1)`. -/
def critPt {n : ℕ} (_hn : 2 ≤ n) (φ : Fin (n + 1) → ℝ → ℝ)
    (c : Fin (n + 1) → ℝ) (z : Fin n → ℝ) (k : Fin (n - 1)) : ℝ := by
  classical
  exact if h : ∃ u ∈ Ioo (z ⟨k, by omega⟩) (z ⟨(k : ℕ) + 1, by omega⟩),
    deriv (videnskiiCombo φ c) u = 0 then h.choose else 0

/-- Unapplied unfolding equation for `critPt`. -/
theorem critPt_def {n : ℕ} (hn : 2 ≤ n) (φ : Fin (n + 1) → ℝ → ℝ)
    (c : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    critPt hn φ c z = fun k : Fin (n - 1) ↦
      @dite ℝ (∃ u ∈ Ioo (z ⟨k, by omega⟩) (z ⟨(k : ℕ) + 1, by omega⟩),
        deriv (videnskiiCombo φ c) u = 0) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  ext k; simp only [critPt]

/-- Pointwise evaluation of `critPt`. -/
theorem critPt_apply {n : ℕ} (hn : 2 ≤ n) (φ : Fin (n + 1) → ℝ → ℝ)
    (c : Fin (n + 1) → ℝ) (z : Fin n → ℝ) (k : Fin (n - 1)) :
    critPt hn φ c z k =
      @dite ℝ (∃ u ∈ Ioo (z ⟨k, by omega⟩) (z ⟨(k : ℕ) + 1, by omega⟩),
        deriv (videnskiiCombo φ c) u = 0) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  simp only [critPt]

/-- When `0 < P(a)` and `P` vanishes at strictly increasing interior nodes `a < z 0 < ... < b`,
`critPt` locates the unique critical point in each `(z k, z (k + 1))`, is strictly increasing, and
exhausts all critical points of `P` in `(a, b)`. -/
theorem critPt_spec {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {c : Fin (n + 1) → ℝ} {z : Fin n → ℝ}
    (ha_pos : 0 < videnskiiCombo φ c a) (hz_gt : a < z ⟨0, by omega⟩)
    (hz_mono : StrictMono z) (hz_lt : z ⟨n - 1, by omega⟩ < b)
    (hz_zero : ∀ m : Fin n, videnskiiCombo φ c (z m) = 0) :
    (∀ k : Fin (n - 1), critPt hn φ c z k ∈ Ioo (z ⟨k, by omega⟩) (z ⟨(k : ℕ) + 1, by omega⟩) ∧
        deriv (videnskiiCombo φ c) (critPt hn φ c z k) = 0) ∧
      StrictMono (critPt hn φ c z) ∧
      {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0} = range (critPt hn φ c z) := by
  obtain ⟨-, hz_mem, -⟩ := combo_zero_set_eq_range hn hφ ha_pos hz_gt hz_mono hz_lt hz_zero
  have hP_cont := videnskiiCombo_continuousOn hφ c
  have hmem_der (k : Fin (n - 1)) :
      critPt hn φ c z k ∈ Ioo (z ⟨k, by omega⟩) (z ⟨(k : ℕ) + 1, by omega⟩) ∧
        deriv (videnskiiCombo φ c) (critPt hn φ c z k) = 0 := by
    have hex := exists_deriv_eq_zero (hz_mono (Fin.mk_lt_mk.mpr (by omega)) :
        z ⟨k, by omega⟩ < z ⟨(k : ℕ) + 1, by omega⟩)
      (hP_cont.mono (Icc_subset_Icc (hz_mem _).1.le (hz_mem _).2.le)) (by rw [hz_zero, hz_zero])
    unfold critPt; split_ifs with h; exacts [h.choose_spec, False.elim (h hex)]
  have hη_mono : StrictMono (critPt hn φ c z) := fun k₁ k₂ hk ↦
    ((hmem_der k₁).1.2.trans_le (hz_mono.monotone
      (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hk))))).trans (hmem_der k₂).1.1
  have hex_ne : ∃ x ∈ Ioo a b, deriv (videnskiiCombo φ c) x ≠ 0 := by
    have hz0_lt_b : z ⟨0, by omega⟩ < b := (hz_mem ⟨0, by omega⟩).2
    obtain ⟨x₀, hx₀, hsl⟩ := exists_deriv_eq_slope (videnskiiCombo φ c) hz_gt
      (hP_cont.mono (Icc_subset_Icc le_rfl hz0_lt_b.le)) fun x hx ↦
        (videnskiiCombo_differentiableAt hφ c ⟨hx.1, hx.2.trans hz0_lt_b⟩).differentiableWithinAt
    exact ⟨x₀, ⟨hx₀.1, hx₀.2.trans hz0_lt_b⟩, hsl ▸ hz_zero ⟨0, by omega⟩ ▸
      div_ne_zero (sub_ne_zero.mpr ha_pos.ne) (sub_ne_zero.mpr hz_gt.ne')⟩
  obtain ⟨hfin, hcard⟩ := hφ.deriv_zeros_ncard_le hex_ne
  have hsub : range (critPt hn φ c z) ⊆ {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0} := by
    rintro _ ⟨k, rfl⟩; exact ⟨⟨(hz_mem _).1.trans (hmem_der k).1.1,
      (hmem_der k).1.2.trans (hz_mem _).2⟩, (hmem_der k).2⟩
  have hrcard : (range (critPt hn φ c z)).ncard = n - 1 := by
    rw [ncard_range_of_injective hη_mono.injective, Nat.card_fin]
  exact ⟨hmem_der, hη_mono,
    (Set.eq_of_subset_of_ncard_le hsub (hcard.trans_eq hrcard.symm) hfin).symm⟩

/-- Extended node tuple `(a, z 0, ..., z (n - 1), b)` in `Fin (n + 2) → ℝ`. -/
def extZero {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) (p : Fin (n + 2)) : ℝ :=
  if (p : ℕ) = 0 then a else if h : (p : ℕ) - 1 < n then z ⟨(p : ℕ) - 1, h⟩ else b

/-- Unapplied unfolding equation for `extZero`. -/
theorem extZero_def {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) :
    extZero a b z = fun p : Fin (n + 2) ↦
      if (p : ℕ) = 0 then a else if h : (p : ℕ) - 1 < n then z ⟨(p : ℕ) - 1, h⟩ else b := by
  rfl

/-- Pointwise evaluation of `extZero`. -/
theorem extZero_apply {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) (p : Fin (n + 2)) :
    extZero a b z p =
      if (p : ℕ) = 0 then a else if h : (p : ℕ) - 1 < n then z ⟨(p : ℕ) - 1, h⟩ else b := by
  rfl

/-- Evaluation of `extZero` at `0` gives the left endpoint `a`. -/
@[simp, grind =]
theorem extZero_zero {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) : extZero a b z 0 = a := by rfl

/-- Evaluation of `extZero` at `d + 1` (`d < n`) gives `z d`. -/
theorem extZero_mk_succ {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) {d : ℕ} (hd : d < n) :
    extZero a b z ⟨d + 1, by omega⟩ = z ⟨d, hd⟩ := by simp [extZero, hd]

/-- Evaluation of `extZero` at `Fin.last (n + 1)` gives the right endpoint `b`. -/
@[simp, grind =]
theorem extZero_last {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) :
    extZero a b z (Fin.last (n + 1)) = b := by simp [extZero, Fin.last]

/-- Strict monotonicity of the extended node tuple `extZero a b z` on `(a, b)`. -/
theorem extZero_strictMono {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} {z : Fin n → ℝ}
    (hz_gt : a < z ⟨0, by omega⟩) (hz_mono : StrictMono z) (hz_lt : z ⟨n - 1, by omega⟩ < b) :
    StrictMono (extZero a b z) := by
  intro p₁ p₂ hp; have hp_lt : (p₁ : ℕ) < (p₂ : ℕ) := Fin.lt_def.mp hp
  have hz_mem (m : Fin n) : z m ∈ Ioo a b :=
    ⟨hz_gt.trans_le (hz_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))),
      (hz_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))).trans_lt hz_lt⟩
  unfold extZero; split_ifs with h1 h2 h3 h4 h5
  all_goals first | omega | exact (hz_mem _).1 | exact hz_gt.trans (hz_mem _).2 |
    exact hz_mono (Fin.mk_lt_mk.mpr (by omega)) | exact (hz_mem _).2

/-- On each open subinterval `(extZero j, extZero (j + 1))` and at `b`, the alternating sign
product `(-1)^j * P(x)` is strictly positive. -/
theorem sign_combo_pos_on_Ioo {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {c : Fin (n + 1) → ℝ} {z : Fin n → ℝ}
    (ha_pos : 0 < videnskiiCombo φ c a) (hz_gt : a < z ⟨0, by omega⟩) (hz_mono : StrictMono z)
    (hz_lt : z ⟨n - 1, by omega⟩ < b) (hz_zero : ∀ m : Fin n, videnskiiCombo φ c (z m) = 0) :
    (∀ j : Fin (n + 1), ∀ x ∈ Ioo (extZero a b z j.castSucc) (extZero a b z j.succ),
      0 < (-1 : ℝ) ^ (j : ℕ) * videnskiiCombo φ c x) ∧ 0 < (-1 : ℝ) ^ n * videnskiiCombo φ c b := by
  obtain ⟨-, hz_mem, hzero_eq⟩ := combo_zero_set_eq_range hn hφ ha_pos hz_gt hz_mono hz_lt hz_zero
  obtain ⟨hcrit_mem, -, hcrit_eq⟩ := critPt_spec hn hφ ha_pos hz_gt hz_mono hz_lt hz_zero
  have hext_mono := extZero_strictMono hn hz_gt hz_mono hz_lt
  have hP_cont := videnskiiCombo_continuousOn hφ c
  have hsub_ab (j : Fin (n + 1)) :
      Ioo (extZero a b z j.castSucc) (extZero a b z j.succ) ⊆ Icc a b \ range z := fun x hx ↦ by
    have h0 := hext_mono.monotone (Fin.zero_le j.castSucc); rw [extZero_zero] at h0
    have hl := hext_mono.monotone (Fin.le_last j.succ); rw [extZero_last] at hl
    refine ⟨⟨h0.trans hx.1.le, hx.2.le.trans hl⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    rw [← hm, ← extZero_mk_succ a b z m.2] at hx
    have h1 := Fin.lt_def.mp (hext_mono.lt_iff_lt.mp hx.1)
    have h2 := Fin.lt_def.mp (hext_mono.lt_iff_lt.mp hx.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  have hconst_sign (j : Fin (n + 1)) (s : ℝ) (hs : s ≠ 0) (hx₀ : ∃ x₀ ∈
      Ioo (extZero a b z j.castSucc) (extZero a b z j.succ), 0 < s * videnskiiCombo φ c x₀) :
      ∀ x ∈ Ioo (extZero a b z j.castSucc) (extZero a b z j.succ),
        0 < s * videnskiiCombo φ c x := fun x hx ↦ by
    rcases hx₀ with ⟨x₀, hx₀, hpos₀⟩; by_contra hnot
    obtain ⟨y, hy_mem, hy_zero⟩ := isPreconnected_Ioo.intermediate_value₂ hx hx₀
      (continuousOn_const.mul (hP_cont.mono fun u hu ↦ (hsub_ab j hu).1))
      continuousOn_const (not_lt.mp hnot) hpos₀.le
    exact (hsub_ab j hy_mem).2
      (hzero_eq ▸ ⟨(hsub_ab j hy_mem).1, (mul_eq_zero.mp hy_zero).resolve_left hs⟩)
  have hall_Ioo : ∀ d : ℕ, (hd : d ≤ n) →
      ∀ x ∈ Ioo (extZero a b z ⟨d, by omega⟩) (extZero a b z ⟨d + 1, by omega⟩),
        0 < (-1 : ℝ) ^ d * videnskiiCombo φ c x := fun d ↦ by
    induction d with
    | zero =>
      intro _ x hx
      have hx' : x ∈ Ioo a (z ⟨0, by omega⟩) := by
        rwa [show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl, extZero_zero,
          extZero_mk_succ a b z (show 0 < n by omega)] at hx
      by_contra hnot; have hx_le_b : x ≤ b := hx'.2.le.trans (hz_mem ⟨0, by omega⟩).2.le
      obtain ⟨y, hy_mem, hy0⟩ := isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.mpr hx'.1.le)
        (left_mem_Icc.mpr hx'.1.le) (hP_cont.mono (Icc_subset_Icc le_rfl hx_le_b))
        continuousOn_const (by linarith [not_lt.mp hnot]) ha_pos.le
      obtain ⟨m, rfl⟩ : y ∈ range z := hzero_eq ▸ ⟨⟨hy_mem.1, hy_mem.2.trans hx_le_b⟩, hy0⟩
      exact not_lt_of_ge (hz_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le (m : ℕ)) :
        (⟨0, by omega⟩ : Fin n) ≤ m)) (hy_mem.2.trans_lt hx'.2)
    | succ d ih =>
      intro hd x hx
      have hd_lt : d < n := by omega
      by_contra hnot_pos
      let j1 : Fin (n + 1) := ⟨d + 1, by omega⟩
      let y₀ : ℝ := (extZero a b z j1.castSucc + extZero a b z j1.succ) / 2
      have hlt_j1 := hext_mono j1.castSucc_lt_succ
      have hy₀ : y₀ ∈ Ioo (extZero a b z j1.castSucc) (extZero a b z j1.succ) :=
        ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
      have hy₀_ne : videnskiiCombo φ c y₀ ≠ 0 :=
        fun h0 ↦ (hsub_ab j1 hy₀).2 (hzero_eq ▸ ⟨(hsub_ab j1 hy₀).1, h0⟩)
      have hy₀_same : 0 < (-1 : ℝ) ^ d * videnskiiCombo φ c y₀ := by
        have hlt := lt_of_le_of_ne (not_lt.mp fun hpos₀ ↦ hnot_pos (hconst_sign j1
          ((-1 : ℝ) ^ (d + 1)) (pow_ne_zero _ (by norm_num)) ⟨y₀, hy₀, hpos₀⟩ x hx))
          (mul_ne_zero (pow_ne_zero _ (by norm_num)) hy₀_ne)
        rw [pow_succ] at hlt; linarith
      have hsame_next :=
        hconst_sign j1 ((-1 : ℝ) ^ d) (pow_ne_zero _ (by norm_num)) ⟨y₀, hy₀, hy₀_same⟩
      have hzd_eq : extZero a b z ⟨d + 1, by omega⟩ = z ⟨d, hd_lt⟩ := extZero_mk_succ a b z hd_lt
      have hlt1 : extZero a b z ⟨d, by omega⟩ < z ⟨d, hd_lt⟩ := by
        rw [← hzd_eq]; exact hext_mono (Fin.mk_lt_mk.mpr (by omega))
      have hlt2 : z ⟨d, hd_lt⟩ < extZero a b z ⟨d + 2, by omega⟩ := by
        rw [← hzd_eq]; exact hext_mono (Fin.mk_lt_mk.mpr (by omega))
      have hmin : IsLocalMin (fun u ↦ (-1 : ℝ) ^ d * videnskiiCombo φ c u) (z ⟨d, hd_lt⟩) := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hlt1 hlt2) fun u hu ↦ ?_
        dsimp only; rw [hz_zero, mul_zero]
        rcases lt_trichotomy u (z ⟨d, hd_lt⟩) with hlt | rfl | hgt
        · exact (ih (by omega) u ⟨hu.1, hzd_eq.symm ▸ hlt⟩).le
        · rw [hz_zero, mul_zero]
        · exact (hsame_next u ⟨hzd_eq.symm ▸ hgt, hu.2⟩).le
      have hder_scaled := hmin.deriv_eq_zero
      rw [((videnskiiCombo_differentiableAt hφ c (hz_mem ⟨d, hd_lt⟩)).hasDerivAt.const_mul
        ((-1 : ℝ) ^ d)).deriv] at hder_scaled
      obtain ⟨k, hk_eq⟩ := (hcrit_eq ▸ ⟨hz_mem ⟨d, hd_lt⟩,
        (mul_eq_zero.mp hder_scaled).resolve_left (pow_ne_zero _ (by norm_num))⟩ :
          z ⟨d, hd_lt⟩ ∈ range (critPt hn φ c z))
      have hk_mem := (hcrit_mem k).1; rw [hk_eq] at hk_mem
      rcases le_or_gt d (k : ℕ) with hdk | hdk
      · exact absurd (hz_mono.monotone (Fin.le_iff_val_le_val.mpr hdk)) (not_le_of_gt hk_mem.1)
      · exact absurd (hz_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega)))
          (not_le_of_gt hk_mem.2)
  refine ⟨fun j x hx ↦ hall_Ioo (j : ℕ) (Nat.lt_succ_iff.mp j.2) x hx, ?_⟩; by_contra hnot
  let mid : ℝ := (z ⟨n - 1, by omega⟩ + b) / 2
  have hmid_in : mid ∈ Ioo (extZero a b z ⟨n, by omega⟩) (extZero a b z ⟨n + 1, by omega⟩) := by
    rw [show (⟨n, by omega⟩ : Fin (n + 2)) = ⟨n - 1 + 1, by omega⟩ by ext; simp; omega,
      extZero_mk_succ a b z (show n - 1 < n by omega),
      show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl, extZero_last a b z]
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_le_b : mid ≤ b := by dsimp [mid]; linarith [(hz_mem ⟨n - 1, by omega⟩).2]
  have ha_le_mid : a ≤ mid := by dsimp [mid]; linarith [(hz_mem ⟨n - 1, by omega⟩).1]
  obtain ⟨y, hy_mem, hy0⟩ := isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.mpr hmid_le_b)
    (left_mem_Icc.mpr hmid_le_b) (continuousOn_const.mul (hP_cont.mono (Icc_subset_Icc ha_le_mid
      le_rfl))) continuousOn_const (not_lt.mp hnot) (hall_Ioo n le_rfl mid hmid_in).le
  obtain ⟨m, rfl⟩ : y ∈ range z := hzero_eq ▸ ⟨⟨ha_le_mid.trans hy_mem.1, hy_mem.2⟩,
    (mul_eq_zero.mp hy0).resolve_left (pow_ne_zero _ (by norm_num))⟩
  linarith [hy_mem.1, hz_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega) :
    m ≤ ⟨n - 1, by omega⟩), show z ⟨n - 1, by omega⟩ < mid by dsimp [mid]; linarith]

/-- The interior critical point `critPt hn φ c z k` is the unique strict maximum of
`(-1)^(k + 1) * P(x)` on `[z k, z (k + 1)]`. -/
theorem critPt_strictMax_on_Icc {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {c : Fin (n + 1) → ℝ} {z : Fin n → ℝ}
    (ha_pos : 0 < videnskiiCombo φ c a) (hz_gt : a < z ⟨0, by omega⟩) (hz_mono : StrictMono z)
    (hz_lt : z ⟨n - 1, by omega⟩ < b) (hz_zero : ∀ m : Fin n, videnskiiCombo φ c (z m) = 0)
    (k : Fin (n - 1)) {y : ℝ} (hy : y ∈ Icc (z ⟨k, by omega⟩) (z ⟨(k : ℕ) + 1, by omega⟩)) :
    ((-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ c y ≤
      (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ c (critPt hn φ c z k)) ∧
      (y ≠ critPt hn φ c z k → (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ c y <
        (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ c (critPt hn φ c z k)) := by
  obtain ⟨-, hz_mem, -⟩ := combo_zero_set_eq_range hn hφ ha_pos hz_gt hz_mono hz_lt hz_zero
  obtain ⟨hcrit_mem, -, hcrit_eq⟩ := critPt_spec hn hφ ha_pos hz_gt hz_mono hz_lt hz_zero
  have hsign := (sign_combo_pos_on_Ioo hn hφ ha_pos hz_gt hz_mono hz_lt hz_zero).1
  let zk := z ⟨k, by omega⟩; let zk1 := z ⟨(k : ℕ) + 1, by omega⟩
  let g : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ c u
  have hη_mem : critPt hn φ c z k ∈ Ioo zk zk1 := (hcrit_mem k).1
  have hη_pos : 0 < g (critPt hn φ c z k) := hsign ⟨(k : ℕ) + 1, by omega⟩ _
    (by simpa [zk, zk1, extZero_mk_succ a b z (show (k : ℕ) < n by omega),
      extZero_mk_succ a b z (show (k : ℕ) + 1 < n by omega)] using hη_mem)
  have heq_of_isMax (x : ℝ) (hx : x ∈ Icc zk zk1) (hmax : IsMaxOn g (Icc zk zk1) x) :
      x = critPt hn φ c z k := by
    have hx_pos : 0 < g x := hη_pos.trans_le (hmax (Ioo_subset_Icc_self hη_mem))
    have hx_oo : x ∈ Ioo zk zk1 :=
      ⟨lt_of_le_of_ne hx.1 fun h ↦ hx_pos.ne' (by dsimp [g]; rw [← h, hz_zero, mul_zero]),
       lt_of_le_of_ne hx.2 fun h ↦ hx_pos.ne' (by dsimp [g]; rw [h, hz_zero, mul_zero])⟩
    have hx_ab : x ∈ Ioo a b := ⟨(hz_mem _).1.trans hx_oo.1, hx_oo.2.trans (hz_mem _).2⟩
    have hder_g : deriv g x = 0 := (hmax.isLocalMax (Icc_mem_nhds hx_oo.1 hx_oo.2)).deriv_eq_zero
    rw [((videnskiiCombo_differentiableAt hφ c hx_ab).hasDerivAt.const_mul _).deriv] at hder_g
    obtain ⟨k', rfl⟩ : x ∈ range (critPt hn φ c z) :=
      hcrit_eq ▸ ⟨hx_ab, (mul_eq_zero.mp hder_g).resolve_left (pow_ne_zero _ (by norm_num))⟩
    rcases lt_trichotomy k' k with hlt' | rfl | hgt'
    · exact absurd (hx_oo.1.trans (((hcrit_mem k').1.2).trans_le (hz_mono.monotone
        (Fin.succ_le_castSucc_iff.mpr hlt')))) (lt_irrefl _)
    · rfl
    · exact absurd (((hz_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt')).trans_lt
        (hcrit_mem k').1.1).trans hx_oo.2) (lt_irrefl _)
  have hzk_lt : zk < zk1 := hz_mono (show (⟨k, by omega⟩ : Fin n) < ⟨(k : ℕ) + 1, by omega⟩ from
    Fin.mk_lt_mk.mpr (by omega))
  have hg_cont : ContinuousOn g (Icc zk zk1) :=
    (continuousOn_const (c := (-1 : ℝ) ^ ((k : ℕ) + 1))).mul
      ((videnskiiCombo_continuousOn hφ c).mono
        (Icc_subset_Icc (hz_mem ⟨k, by omega⟩).1.le (hz_mem ⟨(k : ℕ) + 1, by omega⟩).2.le))
  obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hzk_lt.le) hg_cont
  rw [heq_of_isMax xmax hxmax_mem hxmax] at hxmax
  exact ⟨hxmax hy, fun hne ↦ lt_of_le_of_ne (hxmax hy) fun heq ↦ hne
    (heq_of_isMax y hy fun u hu ↦ by dsimp only [g]; rw [heq]; exact hxmax hu)⟩

/-! ### Moving Critical Points and Nodes on `videnskiiDomain` -/

/-- The `k`-th interior critical point associated to parameter vector `w ∈ videnskiiDomain`. -/
def domainCrit {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (k : Fin (n - 1)) : ℝ :=
  critPt hn φ (comboCoeff a φ w) (fun m ↦ w m.succ) k

/-- Unapplied unfolding equation for `domainCrit`. -/
theorem domainCrit_def {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) :
    domainCrit hn a φ w = fun k ↦ critPt hn φ (comboCoeff a φ w) (fun m ↦ w m.succ) k := by
  rfl

/-- Pointwise evaluation of `domainCrit`. -/
theorem domainCrit_apply {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) (k : Fin (n - 1)) :
    domainCrit hn a φ w k = critPt hn φ (comboCoeff a φ w) (fun m ↦ w m.succ) k := by
  rfl

/-- Each `domainCrit hn a φ w k` lies strictly between `w (k + 1)` and `w (k + 2)`. -/
theorem domainCrit_mem_Ioo {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ) {ξ₀ w : Fin (n + 1) → ℝ}
    (hw : w ∈ videnskiiDomain hn i r a b ξ₀) (k : Fin (n - 1)) :
    domainCrit hn a φ w k ∈
      Ioo (w (Fin.succ ⟨k, by omega⟩)) (w (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)) := by
  have hwm := mem_videnskiiDomain_iff.mp hw
  exact ((critPt_spec hn hφ ((comboCoeff_spec hφ hw).1.symm ▸ hwm.1) hwm.2.1 hwm.2.2.1
    hwm.2.2.2.1 (comboCoeff_spec hφ hw).2.1).1 k).1

/-- Each `domainCrit hn a φ w k` lies in `[a, b]`. -/
theorem domainCrit_mem_Icc {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ) {ξ₀ w : Fin (n + 1) → ℝ}
    (hw : w ∈ videnskiiDomain hn i r a b ξ₀) (k : Fin (n - 1)) :
    domainCrit hn a φ w k ∈ Icc a b :=
  have hc := domainCrit_mem_Ioo hφ hw k
  ⟨(succ_mem_Icc hφ.lt hw _).1.trans hc.1.le, hc.2.le.trans (succ_mem_Icc hφ.lt hw _).2⟩

/-- Continuity of `w ↦ domainCrit hn a φ w k` on `videnskiiDomain`. -/
theorem continuous_domainCrit {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ) {ξ₀ : Fin (n + 1) → ℝ}
    (k : Fin (n - 1)) :
    Continuous (fun x : videnskiiDomain hn i r a b ξ₀ ↦ domainCrit hn a φ x.1 k) := by
  rw [continuous_iff_seqContinuous]; intro xseq x₀ hxseq
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨L, hL_ab, χ, hχ_mono, hχ_lim⟩ :=
    isCompact_Icc.isSeqCompact (fun m ↦ domainCrit_mem_Icc hφ (xseq (ns m)).2 k)
  let zseq : ℕ → videnskiiDomain hn i r a b ξ₀ := fun m ↦ xseq (ns (χ m))
  have hzseq : Tendsto zseq atTop (𝓝 x₀) := hxseq.comp (hns.comp hχ_mono.tendsto_atTop)
  have hc_lim := (continuous_comboCoeff hφ).continuousAt.tendsto.comp hzseq
  have hzl_lim : Tendsto (fun m ↦ (zseq m).1 (Fin.succ ⟨k, by omega⟩)) atTop
      (𝓝 (x₀.1 (Fin.succ ⟨k, by omega⟩))) :=
    ((continuous_apply _).comp continuous_subtype_val).continuousAt.tendsto.comp hzseq
  have hzr_lim : Tendsto (fun m ↦ (zseq m).1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)) atTop
      (𝓝 (x₀.1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩))) :=
    ((continuous_apply _).comp continuous_subtype_val).continuousAt.tendsto.comp hzseq
  have hL_mem : L ∈ Icc (x₀.1 (Fin.succ ⟨k, by omega⟩)) (x₀.1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)) :=
    ⟨le_of_tendsto_of_tendsto hzl_lim hχ_lim
      (Eventually.of_forall fun m ↦ (domainCrit_mem_Ioo hφ (zseq m).2 k).1.le),
      le_of_tendsto_of_tendsto hχ_lim hzr_lim
        (Eventually.of_forall fun m ↦ (domainCrit_mem_Ioo hφ (zseq m).2 k).2.le)⟩
  obtain ⟨ha₀, hz₀, -⟩ := comboCoeff_spec hφ x₀.2
  have hx₀m := mem_videnskiiDomain_iff.mp x₀.2
  have hmax_x₀ := critPt_strictMax_on_Icc hn hφ (ha₀.symm ▸ hx₀m.1) hx₀m.2.1 hx₀m.2.2.1
    hx₀m.2.2.2.1 hz₀ k hL_mem
  refine ⟨χ, ?_⟩
  suffices hL_eq : L = domainCrit hn a φ x₀.1 k by
    change Tendsto (fun m ↦ domainCrit hn a φ (zseq m).1 k) atTop
      (𝓝 (domainCrit hn a φ x₀.1 k)); rwa [← hL_eq]
  by_contra hne
  let zk₀ := x₀.1 (Fin.succ ⟨k, by omega⟩); let zk1₀ := x₀.1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)
  have hzk_lt : zk₀ < zk1₀ := hx₀m.2.2.1 (Fin.mk_lt_mk.mpr (by omega))
  let t : ℝ := (domainCrit hn a φ x₀.1 k - zk₀) / (zk1₀ - zk₀)
  have hη₀_mem := domainCrit_mem_Ioo hφ x₀.2 k
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hη₀_mem.1.le) (sub_pos.mpr hzk_lt).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hzk_lt)).mpr (by linarith [hη₀_mem.2])
  let pseq : ℕ → ℝ := fun m ↦ (1 - t) * (zseq m).1 (Fin.succ ⟨k, by omega⟩) +
    t * (zseq m).1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)
  have hp_sub (m : ℕ) : pseq m ∈ Icc ((zseq m).1 (Fin.succ ⟨k, by omega⟩))
      ((zseq m).1 (Fin.succ ⟨(k : ℕ) + 1, by omega⟩)) :=
    have hlt_m := (mem_videnskiiDomain_iff.mp (zseq m).2).2.2.1 (Fin.mk_lt_mk.mpr (by omega) :
      (⟨k, by omega⟩ : Fin n) < ⟨(k : ℕ) + 1, by omega⟩)
    ⟨by dsimp only [pseq]; nlinarith, by dsimp only [pseq]; nlinarith⟩
  have hp_ab (m : ℕ) : pseq m ∈ Icc a b :=
    ⟨(succ_mem_Icc hφ.lt (zseq m).2 _).1.trans (hp_sub m).1,
      (hp_sub m).2.trans (succ_mem_Icc hφ.lt (zseq m).2 _).2⟩
  have hp_lim : Tendsto pseq atTop (𝓝 (domainCrit hn a φ x₀.1 k)) :=
    (by dsimp only [t]; field_simp [sub_ne_zero.mpr hzk_lt.ne']; ring :
      (1 - t) * zk₀ + t * zk1₀ = domainCrit hn a φ x₀.1 k) ▸
      (hzl_lim.const_mul (1 - t)).add (hzr_lim.const_mul t)
  have hle_m (m : ℕ) : (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ (comboCoeff a φ (zseq m).1)
      (pseq m) ≤ (-1 : ℝ) ^ ((k : ℕ) + 1) * videnskiiCombo φ (comboCoeff a φ (zseq m).1)
        (domainCrit hn a φ (zseq m).1 k) := by
    obtain ⟨ham, hzm, -⟩ := comboCoeff_spec hφ (zseq m).2
    have hzm_dom := mem_videnskiiDomain_iff.mp (zseq m).2
    exact (critPt_strictMax_on_Icc hn hφ (ham.symm ▸ hzm_dom.1) hzm_dom.2.1
      hzm_dom.2.2.1 hzm_dom.2.2.2.1 hzm k (hp_sub m)).1
  exact not_lt_of_ge (le_of_tendsto_of_tendsto
    ((tendsto_videnskiiCombo hφ hc_lim hp_ab (domainCrit_mem_Icc hφ x₀.2 k) hp_lim).const_mul _)
    ((tendsto_videnskiiCombo hφ hc_lim (fun m ↦ domainCrit_mem_Icc hφ (zseq m).2 k)
      hL_ab hχ_lim).const_mul _) (Eventually.of_forall hle_m)) (hmax_x₀.2 hne)

/-- The full `(n + 1)`-tuple of moving critical nodes (for `i ≤ j < i + r`) and fixed outer nodes
`ξ₀ j` associated to `w ∈ videnskiiDomain`. -/
def domainNodes {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a : ℝ)
    (φ : Fin (n + 1) → ℝ → ℝ) (ξ₀ w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if _h : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n ∧ i ≤ (j : ℕ) ∧ (j : ℕ) < i + r then
    domainCrit hn a φ w ⟨(j : ℕ) - 1, by omega⟩ else ξ₀ j

/-- Unapplied unfolding equation for `domainNodes`. -/
theorem domainNodes_def {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a : ℝ)
    (φ : Fin (n + 1) → ℝ → ℝ) (ξ₀ w : Fin (n + 1) → ℝ) :
    domainNodes hn i r a φ ξ₀ w = fun j : Fin (n + 1) ↦
      if _h : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n ∧ i ≤ (j : ℕ) ∧ (j : ℕ) < i + r then
        domainCrit hn a φ w ⟨(j : ℕ) - 1, by omega⟩ else ξ₀ j := by
  rfl

/-- Pointwise evaluation of `domainNodes`. -/
theorem domainNodes_apply {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a : ℝ)
    (φ : Fin (n + 1) → ℝ → ℝ) (ξ₀ w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    domainNodes hn i r a φ ξ₀ w j =
      if _h : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n ∧ i ≤ (j : ℕ) ∧ (j : ℕ) < i + r then
        domainCrit hn a φ w ⟨(j : ℕ) - 1, by omega⟩ else ξ₀ j := by
  rfl

/-- Continuity of `w ↦ domainNodes hn i r a φ ξ₀ w j` on `videnskiiDomain`. -/
theorem continuous_domainNodes {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ) {ξ₀ : Fin (n + 1) → ℝ}
    (j : Fin (n + 1)) :
    Continuous (fun x : videnskiiDomain hn i r a b ξ₀ ↦ domainNodes hn i r a φ ξ₀ x.1 j) := by
  by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n ∧ i ≤ (j : ℕ) ∧ (j : ℕ) < i + r
  · exact (show (fun x : videnskiiDomain hn i r a b ξ₀ ↦ domainNodes hn i r a φ ξ₀ x.1 j) =
      fun x ↦ domainCrit hn a φ x.1 ⟨(j : ℕ) - 1, by omega⟩ by
        ext x; unfold domainNodes; split_ifs; rfl) ▸ continuous_domainCrit hφ _
  · exact (show (fun x : videnskiiDomain hn i r a b ξ₀ ↦ domainNodes hn i r a φ ξ₀ x.1 j) =
      fun _ ↦ ξ₀ j by ext x; unfold domainNodes; split_ifs; rfl) ▸ continuous_const

/-- On `videnskiiDomain`, `domainNodes` fixes the endpoints `a` and `b`, interlaces strictly with
`w m.succ`, is strictly increasing, and preserves the alternating positivity
`0 < (-1)^j * P(domainNodes j)`. -/
theorem domainNodes_spec {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hir : i + r ≤ n)
    {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ w : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b)
    (hw : w ∈ videnskiiDomain (by omega : 2 ≤ n) i r a b ξ₀) :
    let hn : 2 ≤ n := by omega
    domainNodes hn i r a φ ξ₀ w 0 = a ∧ domainNodes hn i r a φ ξ₀ w (Fin.last n) = b ∧
      (∀ m : Fin n, domainNodes hn i r a φ ξ₀ w m.castSucc < w m.succ ∧
        w m.succ < domainNodes hn i r a φ ξ₀ w m.succ) ∧
      StrictMono (domainNodes hn i r a φ ξ₀ w) ∧
      (∀ j : Fin (n + 1), 0 < (-1 : ℝ) ^ (j : ℕ) *
        videnskiiCombo φ (comboCoeff a φ w) (domainNodes hn i r a φ ξ₀ w j)) := by
  intro hn; obtain ⟨ha_eq, hz_eq, -⟩ := comboCoeff_spec hφ hw
  have hwm := mem_videnskiiDomain_iff.mp hw
  obtain ⟨hcrit, -, -⟩ := critPt_spec hn hφ (ha_eq.symm ▸ hwm.1) hwm.2.1 hwm.2.2.1 hwm.2.2.2.1 hz_eq
  obtain ⟨hsign_Ioo, hsign_b⟩ :=
    sign_combo_pos_on_Ioo hn hφ (ha_eq.symm ▸ hwm.1) hwm.2.1 hwm.2.2.1 hwm.2.2.2.1 hz_eq
  have h0 : domainNodes hn i r a φ ξ₀ w 0 = a := by
    unfold domainNodes; split_ifs with h <;> [exfalso; exact hξa]; simp at h
  have hlast : domainNodes hn i r a φ ξ₀ w (Fin.last n) = b := by
    unfold domainNodes; split_ifs with h <;> [exfalso; exact hξb]; simp [Fin.last] at h
  have hint (j : Fin (n + 1)) (hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < n) :
      domainNodes hn i r a φ ξ₀ w j ∈
        Ioo (w (Fin.succ ⟨(j : ℕ) - 1, by omega⟩)) (w (Fin.succ ⟨j, hj.2⟩)) := by
    unfold domainNodes; split_ifs with hmov
    · have hc := (hcrit ⟨(j : ℕ) - 1, by omega⟩).1
      exact ⟨hc.1, hc.2.trans_eq (by congr 2; ext; simp; omega)⟩
    · have hb := hwm.2.2.2.2 ⟨j, hj.2⟩ (by simp only [isFixedInteriorFin_iff]; omega)
      exact ⟨(Fin.ext (by simp; omega) : (⟨j, hj.2⟩ : Fin n).castSucc =
        Fin.succ ⟨(j : ℕ) - 1, by omega⟩) ▸ hb.1, hb.2⟩
  have hinter (m : Fin n) : domainNodes hn i r a φ ξ₀ w m.castSucc < w m.succ ∧
      w m.succ < domainNodes hn i r a φ ξ₀ w m.succ := ⟨by
    by_cases hm0 : (m : ℕ) = 0
    · rw [show m.castSucc = 0 from Fin.ext (by simp [hm0]), h0]
      convert hwm.2.1 using 2; ext; simp [hm0]
    · exact (hint m.castSucc ⟨by simp; omega, m.2⟩).2, by
    by_cases hmn : (m : ℕ) + 1 < n
    · convert (hint m.succ ⟨by simp, hmn⟩).1 using 2; ext; simp
    · rw [show m.succ = Fin.last n from Fin.ext (by simp [Fin.last]; omega), hlast]
      convert hwm.2.2.2.1 using 2; ext; simp; omega⟩
  have hmono : StrictMono (domainNodes hn i r a φ ξ₀ w) := fun j₁ j₂ hlt ↦ by
    have hj1 : (j₁ : ℕ) < n := by have := j₂.2; have := Fin.lt_def.mp hlt; omega
    have hj2 : 1 ≤ (j₂ : ℕ) := by have := Fin.lt_def.mp hlt; omega
    have hr' : w (Fin.succ ⟨(j₂ : ℕ) - 1, by omega⟩) < domainNodes hn i r a φ ξ₀ w j₂ := by
      convert (hinter ⟨(j₂ : ℕ) - 1, by omega⟩).2 using 2; ext; simp; omega
    exact (((hinter ⟨j₁, hj1⟩).1).trans_le (hwm.2.2.1.monotone
      (Fin.le_iff_val_le_val.mpr (by simp; have := Fin.lt_def.mp hlt; omega)))).trans hr'
  have hpos (j : Fin (n + 1)) : 0 < (-1 : ℝ) ^ (j : ℕ) *
      videnskiiCombo φ (comboCoeff a φ w) (domainNodes hn i r a φ ξ₀ w j) := by
    by_cases hj0 : (j : ℕ) = 0
    · rw [show j = 0 from Fin.ext hj0, h0, Fin.val_zero, pow_zero, one_mul, ha_eq]; exact hwm.1
    · by_cases hjn : (j : ℕ) < n
      · have he1 : extZero a b (fun m ↦ w m.succ) j.castSucc =
            w (Fin.succ ⟨(j : ℕ) - 1, by omega⟩) := by
          rw [show j.castSucc = ⟨(j : ℕ) - 1 + 1, by omega⟩ by ext; simp; omega, extZero_mk_succ]
        have he2 : extZero a b (fun m ↦ w m.succ) j.succ = w (Fin.succ ⟨j, hjn⟩) := by
          rw [show j.succ = ⟨(j : ℕ) + 1, by omega⟩ from rfl, extZero_mk_succ]
        exact hsign_Ioo j _ (by rw [he1, he2]; exact hint j ⟨by omega, hjn⟩)
      · rw [show j = Fin.last n from Fin.ext (by simp [Fin.last]; omega), hlast]
        simpa [Fin.last] using hsign_b
  exact ⟨h0, hlast, hinter, hmono, hpos⟩

/-- Every node `domainNodes hn i r a φ ξ₀ w j` belongs to `[a, b]`. -/
theorem domainNodes_mem_Icc {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hir : i + r ≤ n)
    {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ w : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b)
    (hw : w ∈ videnskiiDomain (by omega : 2 ≤ n) i r a b ξ₀) (j : Fin (n + 1)) :
    domainNodes (by omega : 2 ≤ n) i r a φ ξ₀ w j ∈ Icc a b := by
  obtain ⟨h0, hlast, -, hmono, -⟩ := domainNodes_spec hi hr hir hφ hξa hξb hw
  exact ⟨h0.symm.trans_le (hmono.monotone (Fin.zero_le j)),
    (hmono.monotone (Fin.le_last j)).trans_eq hlast⟩

end Papers.arxiv_2112_11029
