module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2109_02135.FermiCurveDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Oscillatory Wave-Packet Grid and `C^∞` / `C^3` Perturbation Series

This module constructs the dyadic oscillatory packet grid (`pktStart`, `pktLen`, `pktFreq`),
compactly supported `C^∞` and piecewise-polynomial `C^3` unit bumps (`smoothUnitBump`,
`hermiteUnitBump`), and super-exponentially damped oscillatory series (`symEta`, `asymEta`) used
to build smooth quasi-symmetric and `C^2` quasi-asymmetric strictly convex Fermi curves in
Section 3 and Section 4.1 of Zhituo Wang, *"On the sector counting lemma"*
(`arXiv:2109.02135v3`), under standard Lean axioms.

## Main declarations

* Packet grid and bump functions: `pktStart`, `pktLen`, `pktFreq`, `smoothUnitBump`,
  `hermitePoly`, `hermiteRamp`, `hermiteUnitBump`, `bumpDerivBound`, `pktAmp`.
* Oscillatory series and `C^2` curvature perturbation bounds: `symEta`, `asymEta`,
  `contDiff_symEta`, `contDiff_asymEta`, `symEta_eq_cos_on_core`, `asymEta_eq_cos_on_core`,
  `abs_symEta_add_deriv_deriv_le`, `abs_asymEta_add_deriv_deriv_le`.

## Source correspondence

* `LMPrevised1.tex`, Section 2.1 (`\label{fs3}`, `\label{fs4}`,
  lines 291–306) and Section 3 (`\label{main1}`, lines 372–382).

-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Metric Set Topology EuclideanGeometry
open scoped Real InnerProductSpace ContDiff

/-! ### Section 1: Shared Oscillatory Packet Grid and Bump Functions -/

/-- Starting angle offset `a_n = 1/20 + (1/10)(1 - 2^{-n})` of the `n`-th oscillatory packet. -/
noncomputable def pktStart (n : ℕ) : ℝ :=
  1 / 20 + (1 / 10 : ℝ) * (1 - (1 / 2 : ℝ) ^ n)

/-- Unapplied definitional equality for `pktStart`. -/
theorem pktStart_def :
    pktStart = fun n : ℕ ↦ 1 / 20 + (1 / 10 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by rfl

@[simp]
theorem pktStart_apply (n : ℕ) :
    pktStart n = 1 / 20 + (1 / 10 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by rfl

/-- Length `L_n = (1/10) 2^{-(n+1)}` of the `n`-th oscillatory packet. -/
noncomputable def pktLen (n : ℕ) : ℝ :=
  (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)

/-- Unapplied definitional equality for `pktLen`. -/
theorem pktLen_def :
    pktLen = fun n : ℕ ↦ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by rfl

@[simp]
theorem pktLen_apply (n : ℕ) :
    pktLen n = (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by rfl

/-- Angular frequency `ω_n = 8 π (n + 1) / L_n` of the `n`-th oscillatory packet. -/
noncomputable def pktFreq (n : ℕ) : ℝ :=
  8 * Real.pi * ((n + 1 : ℕ) : ℝ) / pktLen n

/-- Unapplied definitional equality for `pktFreq`. -/
theorem pktFreq_def :
    pktFreq = fun n : ℕ ↦ 8 * Real.pi * ((n + 1 : ℕ) : ℝ) / pktLen n := by rfl

@[simp]
theorem pktFreq_apply (n : ℕ) :
    pktFreq n = 8 * Real.pi * ((n + 1 : ℕ) : ℝ) / pktLen n := by rfl

theorem pktLen_pos (n : ℕ) : 0 < pktLen n := by
  rw [pktLen_apply]; positivity

theorem pktLen_le (n : ℕ) : pktLen n ≤ 1 / 20 := by
  rw [pktLen_apply, pow_succ]
  have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem pktStart_succ (n : ℕ) : pktStart (n + 1) = pktStart n + pktLen n := by
  simp only [pktStart_apply, pktLen_apply, pow_succ]; ring

theorem pktStart_mem_Ico (n : ℕ) : pktStart n ∈ Ico (1 / 20 : ℝ) (3 / 20) := by
  rw [pktStart_apply, mem_Ico]
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

theorem strictMono_pktStart : StrictMono pktStart :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [pktStart_succ]; linarith [pktLen_pos n]

theorem pktStart_Ioo_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Ioo (pktStart m) (pktStart (m + 1))) (Ioo (pktStart n) (pktStart (n + 1))) := by
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (by omega)).symm
  refine disjoint_left.mpr fun x hm hn ↦ ?_
  have hle : pktStart (m + 1) ≤ pktStart n := strictMono_pktStart.monotone (Nat.succ_le_of_lt hlt)
  linarith [hm.2, hn.1]

theorem iUnion_pktStart_Ico :
    ⋃ n : ℕ, Ico (pktStart n) (pktStart (n + 1)) = Ico (1 / 20 : ℝ) (3 / 20) := by
  ext u; simp only [mem_iUnion, mem_Ico]; constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨le_trans (pktStart_mem_Ico n).1 h1, lt_trans h2 (pktStart_mem_Ico (n + 1)).2⟩
  · rintro ⟨hu1, hu2⟩
    have hpos : 0 < 10 * (3 / 20 - u) := by linarith
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
    have hex : ∃ k : ℕ, u < pktStart k := ⟨m, by rw [pktStart_apply]; linarith⟩
    classical
    let k := Nat.find hex
    have hk_lt : u < pktStart k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero h0
      rw [hk0, pktStart_apply, pow_zero] at hk_lt; linarith
    refine ⟨k - 1, ?_, by rwa [Nat.sub_add_cancel hk_pos]⟩
    have hnot : ¬ u < pktStart (k - 1) := Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)
    linarith

theorem pktFreq_pos (n : ℕ) : 0 < pktFreq n := by
  rw [pktFreq_apply]; exact div_pos (by positivity) (pktLen_pos n)

theorem pktFreq_mul_pktLen (n : ℕ) : pktFreq n * pktLen n = 8 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
  rw [pktFreq_apply, div_mul_cancel₀ _ (pktLen_pos n).ne']

private theorem inv_pktLen_le_pktFreq (n : ℕ) : (pktLen n)⁻¹ ≤ pktFreq n := by
  rw [pktFreq_apply, div_eq_mul_inv]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h1 : (1 : ℝ) ≤ 8 * Real.pi * ((n + 1 : ℕ) : ℝ) := by nlinarith
  simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pktLen_pos n).le)

private theorem one_le_pktFreq (n : ℕ) : 1 ≤ pktFreq n := by
  have h1 : (20 : ℝ) ≤ (pktLen n)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pktLen_pos n)]
    linarith [pktLen_le n]
  linarith [inv_pktLen_le_pktFreq n]

private theorem pktFreq_le_two_pow (n : ℕ) : pktFreq n ≤ (2 : ℝ) ^ (2 * n + 10) := by
  rw [pktFreq_apply, pktLen_apply, pow_succ]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self (n := n) |> Nat.succ_le_of_lt
  have hpos : (0 : ℝ) < (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) := by positivity
  rw [div_le_iff₀ hpos]
  have hpow : (2 : ℝ) ^ (2 * n + 10) * ((1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ (n + 10) := by
    rw [show (2 * n + 10 : ℕ) = (n + 10) + n by omega, pow_add, mul_assoc, ← mul_pow]
    norm_num
  have h2 : (2 : ℝ) ^ (n + 10) = 1024 * (2 : ℝ) ^ n := by rw [pow_add]; ring
  have hlhs : 8 * Real.pi * ((n + 1 : ℕ) : ℝ) ≤ 32 * (2 : ℝ) ^ n := by nlinarith
  have hrhs : (2 : ℝ) ^ (2 * n + 10) * ((1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ))) =
      (1024 / 20 : ℝ) * (2 : ℝ) ^ n := by
    calc (2 : ℝ) ^ (2 * n + 10) * ((1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)))
        = ((2 : ℝ) ^ (2 * n + 10) * (1 / 2 : ℝ) ^ n) * (1 / 20 : ℝ) := by ring
      _ = (1024 / 20 : ℝ) * (2 : ℝ) ^ n := by rw [hpow, h2]; ring
  rw [hrhs]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]

/-- Smooth `C^∞` bump supported in `(0, 1)` and identically `1` on `[1/4, 3/4]`. -/
noncomputable def smoothUnitBump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))

/-- Unapplied definitional equality for `smoothUnitBump`. -/
theorem smoothUnitBump_def :
    smoothUnitBump = fun t : ℝ ↦
      Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t)) := by rfl

@[simp]
theorem smoothUnitBump_apply (t : ℝ) :
    smoothUnitBump t = Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t)) := by rfl

theorem contDiff_smoothUnitBump : ContDiff ℝ (⊤ : ℕ∞) smoothUnitBump := by
  rw [smoothUnitBump_def]
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem smoothUnitBump_mem_Icc (t : ℝ) : smoothUnitBump t ∈ Icc (0 : ℝ) 1 := by
  rw [smoothUnitBump_apply, mem_Icc]
  have h1 := Real.smoothTransition.nonneg (4 * t)
  have h2 := Real.smoothTransition.nonneg (4 * (1 - t))
  have h3 := Real.smoothTransition.le_one (4 * t)
  have h4 := Real.smoothTransition.le_one (4 * (1 - t))
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

theorem smoothUnitBump_eq_one {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    smoothUnitBump t = 1 := by
  rw [smoothUnitBump_apply, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

theorem smoothUnitBump_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : smoothUnitBump t = 0 := by
  rw [smoothUnitBump_apply, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem smoothUnitBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothUnitBump t = 0 := by
  rw [smoothUnitBump_apply]
  have h0 : Real.smoothTransition (4 * (1 - t)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h0, mul_zero]

/-- Degree-`7` Hermite transition polynomial `35 x⁴ - 84 x⁵ + 70 x⁶ - 20 x⁷`. -/
def hermitePoly (x : ℝ) : ℝ :=
  35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7

/-- Definitional equality for `hermitePoly`. -/
theorem hermitePoly_def (x : ℝ) :
    hermitePoly x = 35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7 := by rfl

/-- `C³` piecewise-polynomial ramp equal to `0` on `(-∞, 0]`, `hermitePoly` on `[0, 1]`, and `1`
on `[1, ∞)`. -/
noncomputable def hermiteRamp (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then hermitePoly x else 1

/-- Definitional equality for `hermiteRamp`. -/
theorem hermiteRamp_def (x : ℝ) :
    hermiteRamp x = if x ≤ 0 then 0 else if x ≤ 1 then hermitePoly x else 1 := by rfl

theorem hasDerivAt_piecewise_Icc {a b : ℝ} (hab : a < b) {p p' : ℝ → ℝ}
    (hp : ∀ x, HasDerivAt p (p' x) x)
    (hpa : p a = 0) (hpb : p b = 0) (hp'a : p' a = 0) (hp'b : p' b = 0) :
    ∀ x, HasDerivAt (fun t ↦ if a ≤ t ∧ t ≤ b then p t else 0)
      (if a ≤ x ∧ x ≤ b then p' x else 0) x := by
  intro x
  let f : ℝ → ℝ := fun t ↦ if a ≤ t ∧ t ≤ b then p t else 0
  by_cases hlt : x < a
  · have hnc : ¬ (a ≤ x ∧ x ≤ b) := fun h ↦ by linarith [h.1]
    simp only [hnc, ↓reduceIte]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    have hnt : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ by linarith [mem_Iio.mp ht, h.1]
    simp [hnt]
  · by_cases hgt : b < x
    · have hnc : ¬ (a ≤ x ∧ x ≤ b) := fun h ↦ by linarith [h.2]
      simp only [hnc, ↓reduceIte]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      have hnt : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ by linarith [mem_Ioi.mp ht, h.2]
      simp [hnt]
    · by_cases hmid : a < x ∧ x < b
      · have hc : a ≤ x ∧ x ≤ b := ⟨hmid.1.le, hmid.2.le⟩
        simp only [hc]
        refine (hp x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with t ht
        have hct : a ≤ t ∧ t ≤ b := ⟨ht.1.le, ht.2.le⟩
        simp [hct]
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with hax_eq | hax
        · subst a
          have hc : x ≤ x ∧ x ≤ b := ⟨le_rfl, hab.le⟩
          simp only [hc, hp'a]
          have hfx0 : f x = 0 := by simp [f, hab.le, hpa]
          have hL : HasDerivWithinAt f 0 (Iic x) x :=
            (hasDerivWithinAt_const x (Iic x) (0 : ℝ)).congr_of_eventuallyEq
              (eventually_nhdsWithin_of_forall fun t ht ↦ by
                dsimp only [f]; split_ifs with h
                · have htx : t = x := le_antisymm ht h.1; rw [htx, hpa]
                · rfl) hfx0
          have hR : HasDerivWithinAt f 0 (Ici x) x :=
            (hp'a ▸ (hp x).hasDerivWithinAt).congr_of_eventuallyEq
              (eventually_nhdsWithin_iff.mpr (by
                filter_upwards [Iio_mem_nhds hab] with t ht htx
                have hct : x ≤ t ∧ t ≤ b := ⟨mem_Ici.mp htx, (mem_Iio.mp ht).le⟩
                simp [f, hct]))
              (by simp [f, hab.le])
          simpa using hL.union hR
        · have hxb : x = b := le_antisymm (not_lt.mp hgt) (by
            by_contra h; exact hmid ⟨hax, not_le.mp h⟩)
          subst hxb
          have hc : a ≤ x ∧ x ≤ x := ⟨hab.le, le_rfl⟩
          simp only [hc, hp'b]
          have hfx0 : f x = 0 := by simp [f, hab.le, hpb]
          have hL : HasDerivWithinAt f 0 (Iic x) x :=
            (hp'b ▸ (hp x).hasDerivWithinAt).congr_of_eventuallyEq
              (eventually_nhdsWithin_iff.mpr (by
                filter_upwards [Ioi_mem_nhds hab] with t ht htx
                have hct : a ≤ t ∧ t ≤ x := ⟨(mem_Ioi.mp ht).le, mem_Iic.mp htx⟩
                simp [f, hct]))
              (by simp [f, hab.le])
          have hR : HasDerivWithinAt f 0 (Ici x) x :=
            (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq
              (eventually_nhdsWithin_of_forall fun t ht ↦ by
                dsimp only [f]; split_ifs with h
                · have htx : t = x := le_antisymm h.2 ht; rw [htx, hpb]
                · rfl) hfx0
          simpa using hL.union hR

private theorem continuous_piecewise_Icc {a b : ℝ} {p : ℝ → ℝ}
    (hp : Continuous p) (hpa : p a = 0) (hpb : p b = 0) :
    Continuous (fun t ↦ if a ≤ t ∧ t ≤ b then p t else 0) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases h1 : a ≤ x ∧ x ≤ b
  · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp.continuousAt ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases ht1 : a ≤ t ∧ t ≤ b
    · simpa [h1, ht1] using hball ht
    · simp only [h1, ht1, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg]
      have hdist : dist a x < δ ∨ dist b x < δ := by
        simp only [Real.dist_eq] at ht ⊢
        rcases not_and_or.mp ht1 with hta | htb
        · left; rw [abs_of_nonpos (by linarith [h1.1])]; linarith [(abs_lt.mp ht).1]
        · right; rw [abs_of_nonneg (by linarith [h1.2])]; linarith [(abs_lt.mp ht).2]
      rcases hdist with ha | hb
      · simpa [hpa, Real.dist_eq] using hball ha
      · simpa [hpb, Real.dist_eq] using hball hb
  · have hopen : IsOpen {t : ℝ | ¬ (a ≤ t ∧ t ≤ b)} :=
      (isClosed_Icc (a := a) (b := b)).isOpen_compl
    exact (continuousAt_const (y := (0 : ℝ))).congr (by
      filter_upwards [hopen.mem_nhds h1] with t ht
      have hnt : ¬ (a ≤ t ∧ t ≤ b) := ht
      simp [hnt])

/-- Piecewise-supported `C³` gluing criterion on a closed interval `[a, b]`. -/
theorem contDiff_three_piecewise_Icc {a b : ℝ} (hab : a < b)
    {p p₁ p₂ p₃ : ℝ → ℝ}
    (hp₁ : ∀ x, HasDerivAt p (p₁ x) x) (hp₂ : ∀ x, HasDerivAt p₁ (p₂ x) x)
    (hp₃ : ∀ x, HasDerivAt p₂ (p₃ x) x) (hcont₃ : Continuous p₃)
    (ha : p a = 0 ∧ p₁ a = 0 ∧ p₂ a = 0 ∧ p₃ a = 0)
    (hb : p b = 0 ∧ p₁ b = 0 ∧ p₂ b = 0 ∧ p₃ b = 0) :
    ContDiff ℝ 3 (fun t ↦ if a ≤ t ∧ t ≤ b then p t else 0) := by
  have hd1 := hasDerivAt_piecewise_Icc hab hp₁ ha.1 hb.1 ha.2.1 hb.2.1
  have hd2 := hasDerivAt_piecewise_Icc hab hp₂ ha.2.1 hb.2.1 ha.2.2.1 hb.2.2.1
  have hd3 := hasDerivAt_piecewise_Icc hab hp₃ ha.2.2.1 hb.2.2.1 ha.2.2.2 hb.2.2.2
  rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t ↦ if a ≤ t ∧ t ≤ b then p t else 0) =
      fun t ↦ if a ≤ t ∧ t ≤ b then p₁ t else 0 from funext fun x ↦ (hd1 x).deriv]
  rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd2 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t ↦ if a ≤ t ∧ t ≤ b then p₁ t else 0) =
      fun t ↦ if a ≤ t ∧ t ≤ b then p₂ t else 0 from funext fun x ↦ (hd2 x).deriv]
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd3 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t ↦ if a ≤ t ∧ t ≤ b then p₂ t else 0) =
      fun t ↦ if a ≤ t ∧ t ≤ b then p₃ t else 0 from funext fun x ↦ (hd3 x).deriv,
    Nat.cast_zero, contDiff_zero]
  exact continuous_piecewise_Icc hcont₃ ha.2.2.2 hb.2.2.2

private theorem hasDerivAt_hermitePoly (x : ℝ) :
    HasDerivAt hermitePoly (140 * x ^ 3 * (1 - x) ^ 3) x := by
  rw [show hermitePoly = fun t : ℝ ↦ 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7 from rfl]
  have h : HasDerivAt (fun t : ℝ ↦ 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7)
      (35 * (4 * x ^ 3) - 84 * (5 * x ^ 4) + 70 * (6 * x ^ 5) - 20 * (7 * x ^ 6)) x := by
    have h4 := (hasDerivAt_pow 4 x).const_mul (35 : ℝ)
    have h5 := (hasDerivAt_pow 5 x).const_mul (84 : ℝ)
    have h6 := (hasDerivAt_pow 6 x).const_mul (70 : ℝ)
    have h7 := (hasDerivAt_pow 7 x).const_mul (20 : ℝ)
    exact ((h4.sub h5).add h6).sub h7
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_hermiteRamp (x : ℝ) :
    HasDerivAt hermiteRamp (if 0 ≤ x ∧ x ≤ 1 then 140 * x ^ 3 * (1 - x) ^ 3 else 0) x := by
  by_cases hlt : x < 0
  · have hnc : ¬ (0 ≤ x ∧ x ≤ 1) := fun h ↦ by linarith [h.1]
    simp only [hnc, ↓reduceIte]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    simp [hermiteRamp_def, (mem_Iio.mp ht).le]
  · by_cases hgt : 1 < x
    · have hnc : ¬ (0 ≤ x ∧ x ≤ 1) := fun h ↦ by linarith [h.2]
      simp only [hnc, ↓reduceIte]
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      have h := mem_Ioi.mp ht
      simp [hermiteRamp_def, show ¬ t ≤ 0 by linarith, show ¬ t ≤ 1 by linarith]
    · by_cases hmid : 0 < x ∧ x < 1
      · have hc : 0 ≤ x ∧ x ≤ 1 := ⟨hmid.1.le, hmid.2.le⟩
        simp only [hc]
        refine (hasDerivAt_hermitePoly x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with t ht
        simp [hermiteRamp_def, show ¬ t ≤ 0 by linarith [ht.1], ht.2.le]
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hx0
        · simp only [le_refl, zero_le_one, and_self, ↓reduceIte]; norm_num
          have hL : HasDerivWithinAt hermiteRamp 0 (Iic 0) 0 :=
            (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr_of_eventuallyEq
              (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [hermiteRamp_def, mem_Iic.mp ht])
              (by simp [hermiteRamp_def])
          have hhp0 : HasDerivWithinAt hermitePoly 0 (Ici 0) 0 := by
            simpa using (hasDerivAt_hermitePoly 0).hasDerivWithinAt (s := Ici 0)
          have hR : HasDerivWithinAt hermiteRamp 0 (Ici 0) 0 :=
            hhp0.congr_of_eventuallyEq
              (eventually_nhdsWithin_iff.mpr (by
                filter_upwards [Iio_mem_nhds zero_lt_one] with t ht ht0
                rcases eq_or_lt_of_le (mem_Ici.mp ht0) with rfl | hpos
                · simp [hermiteRamp_def, hermitePoly_def]
                · simp [hermiteRamp_def, show ¬ t ≤ 0 by linarith, (mem_Iio.mp ht).le]))
              (by simp [hermiteRamp_def, hermitePoly_def])
          simpa using hL.union hR
        · have hx1 : x = 1 := le_antisymm (not_lt.mp hgt) (by
            by_contra h; exact hmid ⟨hx0, not_le.mp h⟩)
          subst hx1
          simp only [zero_le_one, le_refl, and_self, ↓reduceIte]; norm_num
          have hhp1 : HasDerivWithinAt hermitePoly 0 (Iic 1) 1 := by
            simpa using (hasDerivAt_hermitePoly 1).hasDerivWithinAt (s := Iic 1)
          have hL : HasDerivWithinAt hermiteRamp 0 (Iic 1) 1 :=
            hhp1.congr_of_eventuallyEq
              (eventually_nhdsWithin_iff.mpr (by
                filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht ht1
                simp [hermiteRamp_def, show ¬ t ≤ 0 by linarith [mem_Ioi.mp ht], mem_Iic.mp ht1]))
              (by norm_num [hermiteRamp_def, hermitePoly_def])
          have hR : HasDerivWithinAt hermiteRamp 0 (Ici 1) 1 :=
            (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr_of_eventuallyEq
              (eventually_nhdsWithin_of_forall fun t ht ↦ by
                rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt1
                · norm_num [hermiteRamp_def, hermitePoly_def]
                · simp [hermiteRamp_def, show ¬ t ≤ 0 by linarith, show ¬ t ≤ 1 by linarith])
              (by norm_num [hermiteRamp_def, hermitePoly_def])
          simpa using hL.union hR

private theorem contDiff_three_hermiteRamp : ContDiff ℝ 3 hermiteRamp := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 140 * t ^ 3 * (1 - t) ^ 3)
      (420 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x)) x := fun x ↦ by
    have h : HasDerivAt
        (fun t : ℝ ↦ 140 * t ^ 3 - 420 * t ^ 4 + 420 * t ^ 5 - 140 * t ^ 6)
        (140 * (3 * x ^ 2) - 420 * (4 * x ^ 3) + 420 * (5 * x ^ 4) - 140 * (6 * x ^ 5)) x :=
      ((((hasDerivAt_pow 3 x).const_mul 140).sub ((hasDerivAt_pow 4 x).const_mul 420)).add
        ((hasDerivAt_pow 5 x).const_mul 420)).sub ((hasDerivAt_pow 6 x).const_mul 140)
    rw [show (fun t : ℝ ↦ 140 * t ^ 3 * (1 - t) ^ 3) =
        fun t : ℝ ↦ 140 * t ^ 3 - 420 * t ^ 4 + 420 * t ^ 5 - 140 * t ^ 6 from
        funext fun t ↦ by ring]
    exact h.congr_deriv (by ring)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t))
      (840 * x * (1 - x) * (1 - 5 * x + 5 * x ^ 2)) x := fun x ↦ by
    have h : HasDerivAt
        (fun t : ℝ ↦ 420 * t ^ 2 - 1680 * t ^ 3 + 2100 * t ^ 4 - 840 * t ^ 5)
        (420 * (2 * x ^ 1) - 1680 * (3 * x ^ 2) + 2100 * (4 * x ^ 3) - 840 * (5 * x ^ 4)) x :=
      ((((hasDerivAt_pow 2 x).const_mul 420).sub ((hasDerivAt_pow 3 x).const_mul 1680)).add
        ((hasDerivAt_pow 4 x).const_mul 2100)).sub ((hasDerivAt_pow 5 x).const_mul 840)
    rw [show (fun t : ℝ ↦ 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)) =
        fun t : ℝ ↦ 420 * t ^ 2 - 1680 * t ^ 3 + 2100 * t ^ 4 - 840 * t ^ 5 from
        funext fun t ↦ by ring]
    exact h.congr_deriv (by ring)
  rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_hermiteRamp x).differentiableAt, by simp, ?_⟩
  rw [show deriv hermiteRamp = fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then 140 * t ^ 3 * (1 - t) ^ 3 else 0
      from funext fun x ↦ (hasDerivAt_hermiteRamp x).deriv]
  have hd1' := hasDerivAt_piecewise_Icc (zero_lt_one (α := ℝ)) hd1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd2' := hasDerivAt_piecewise_Icc (zero_lt_one (α := ℝ)) hd2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd1' x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then 140 * t ^ 3 * (1 - t) ^ 3 else 0) =
      fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) else 0
      from funext fun x ↦ (hd1' x).deriv]
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd2' x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ ↦
        if 0 ≤ t ∧ t ≤ 1 then 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) else 0) =
      fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then 840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2) else 0
      from funext fun x ↦ (hd2' x).deriv, Nat.cast_zero, contDiff_zero]
  exact continuous_piecewise_Icc (by fun_prop) (by norm_num) (by norm_num)

private theorem hermiteRamp_mem_Icc (x : ℝ) : hermiteRamp x ∈ Icc (0 : ℝ) 1 := by
  have hmono : MonotoneOn hermitePoly (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by rw [funext hermitePoly_def]; fun_prop)
      (fun t _ ↦ (hasDerivAt_hermitePoly t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hasDerivAt_hermitePoly t).deriv]
        have h1 : 0 ≤ t := by linarith [(interior_subset ht).1]
        have h2 : 0 ≤ 1 - t := by linarith [(interior_subset ht).2]
        positivity)
  rw [hermiteRamp_def]
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h1⟩
    have hlo : 0 ≤ hermitePoly x := by
      have h := hmono (left_mem_Icc.mpr zero_le_one) hx hx.1
      have h0_val : hermitePoly 0 = 0 := by norm_num [hermitePoly_def]
      linarith
    have hhi : hermitePoly x ≤ 1 := by
      have h := hmono hx (right_mem_Icc.mpr zero_le_one) hx.2
      have h1_val : hermitePoly 1 = 1 := by norm_num [hermitePoly_def]
      linarith
    exact ⟨hlo, hhi⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Piecewise-polynomial `C^3` Hermite bump supported in `(0, 1)` and identically `1` on
`[1/4, 3/4]`. -/
noncomputable def hermiteUnitBump (t : ℝ) : ℝ :=
  hermiteRamp (4 * t) * hermiteRamp (4 * (1 - t))

/-- Unapplied definitional equality for `hermiteUnitBump`. -/
theorem hermiteUnitBump_def :
    hermiteUnitBump = fun t : ℝ ↦ hermiteRamp (4 * t) * hermiteRamp (4 * (1 - t)) := by rfl

@[simp]
theorem hermiteUnitBump_apply (t : ℝ) :
    hermiteUnitBump t = hermiteRamp (4 * t) * hermiteRamp (4 * (1 - t)) := by rfl

theorem contDiff_hermiteUnitBump : ContDiff ℝ 3 hermiteUnitBump := by
  rw [hermiteUnitBump_def]
  exact (contDiff_three_hermiteRamp.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_three_hermiteRamp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem hermiteUnitBump_mem_Icc (t : ℝ) : hermiteUnitBump t ∈ Icc (0 : ℝ) 1 := by
  rw [hermiteUnitBump_apply, mem_Icc]
  rcases hermiteRamp_mem_Icc (4 * t) with ⟨h1a, h1b⟩
  rcases hermiteRamp_mem_Icc (4 * (1 - t)) with ⟨h2a, h2b⟩
  exact ⟨mul_nonneg h1a h2a, by nlinarith⟩

theorem hermiteUnitBump_eq_one {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    hermiteUnitBump t = 1 := by
  rw [hermiteUnitBump_apply]
  have h1 : hermiteRamp (4 * t) = 1 := by
    rw [hermiteRamp_def]
    split_ifs with h0 h1
    · linarith [ht.1]
    · have : 4 * t = 1 := by linarith [ht.1]
      rw [this]; norm_num [hermitePoly_def]
    · rfl
  have h2 : hermiteRamp (4 * (1 - t)) = 1 := by
    rw [hermiteRamp_def]
    split_ifs with h0 h1
    · linarith [ht.2]
    · have : 4 * (1 - t) = 1 := by linarith [ht.2]
      rw [this]; norm_num [hermitePoly_def]
    · rfl
  rw [h1, h2, mul_one]

theorem hermiteUnitBump_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : hermiteUnitBump t = 0 := by
  rw [hermiteUnitBump_apply, hermiteRamp_def]
  have hc : 4 * t ≤ 0 := by linarith
  simp [hc]

theorem hermiteUnitBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteUnitBump t = 0 := by
  rw [hermiteUnitBump_apply]
  have hc : 4 * (1 - t) ≤ 0 := by linarith
  have h0 : hermiteRamp (4 * (1 - t)) = 0 := by rw [hermiteRamp_def]; simp [hc]
  rw [h0, mul_zero]

theorem hermiteUnitBump_eq_poly_left {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
    hermiteUnitBump t = hermitePoly (4 * t) := by
  rw [hermiteUnitBump_apply]
  have h1 : hermiteRamp (4 * t) = hermitePoly (4 * t) := by
    rw [hermiteRamp_def]
    have hc1 : ¬ (4 * t ≤ 0) := by linarith [ht.1]
    have hc2 : 4 * t ≤ 1 := by linarith [ht.2]
    simp [hc1, hc2]
  have h2 : hermiteRamp (4 * (1 - t)) = 1 := by
    rw [hermiteRamp_def]
    have hc1 : ¬ (4 * (1 - t) ≤ 0) := by linarith [ht.2]
    have hc2 : ¬ (4 * (1 - t) ≤ 1) := by linarith [ht.2]
    simp [hc1, hc2]
  rw [h1, h2, mul_one]

theorem hermiteUnitBump_eq_poly_right {t : ℝ} (ht : t ∈ Ioo (3 / 4 : ℝ) 1) :
    hermiteUnitBump t = hermitePoly (4 * (1 - t)) := by
  rw [hermiteUnitBump_apply]
  have h1 : hermiteRamp (4 * t) = 1 := by
    rw [hermiteRamp_def]
    have hc1 : ¬ (4 * t ≤ 0) := by linarith [ht.1]
    have hc2 : ¬ (4 * t ≤ 1) := by linarith [ht.1]
    simp [hc1, hc2]
  have h2 : hermiteRamp (4 * (1 - t)) = hermitePoly (4 * (1 - t)) := by
    rw [hermiteRamp_def]
    have hc1 : ¬ (4 * (1 - t) ≤ 0) := by linarith [ht.2]
    have hc2 : 4 * (1 - t) ≤ 1 := by linarith [ht.1]
    simp [hc1, hc2]
  rw [h1, h2, one_mul]

private theorem exists_bound_iteratedDeriv_of_compact_support {f : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hcd : ContDiff ℝ k f) (hsupp : ∀ t, t ∉ Icc a b → f t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv k f t| ≤ M := by
  have hcont : Continuous (fun t ↦ |iteratedDeriv k f t|) :=
    (hcd.continuous_iteratedDeriv k le_rfl).abs
  by_cases hab : a ≤ b
  · obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont.continuousOn
    refine ⟨|iteratedDeriv k f t₀|, abs_nonneg _, fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc a b
    · exact hmax ht
    · have hzero : f =ᶠ[𝓝 t] 0 := by
        filter_upwards [(isClosed_Icc (a := a) (b := b)).isOpen_compl.mem_nhds ht] with y hy
        exact hsupp y hy
      rw [hzero.iteratedDeriv_eq k, iteratedDeriv_const_zero, abs_zero]
      exact abs_nonneg _
  · refine ⟨0, le_rfl, fun t ↦ ?_⟩
    have hf0 : f = 0 := funext fun y ↦ hsupp y fun hy ↦ hab (le_trans hy.1 hy.2)
    rw [hf0, iteratedDeriv_const_zero, abs_zero]

private theorem exists_bumpDerivBound :
    ∃ C : ℝ, 100 ≤ C ∧
      (∀ t : ℝ, |smoothUnitBump t| + |deriv smoothUnitBump t| +
        |deriv (deriv smoothUnitBump) t| ≤ C) ∧
      (∀ t : ℝ, |hermiteUnitBump t| + |deriv hermiteUnitBump t| +
        |deriv (deriv hermiteUnitBump) t| ≤ C) := by
  have hsupp_s : ∀ t, t ∉ Icc (0 : ℝ) 1 → smoothUnitBump t = 0 := fun t ht ↦ by
    rcases not_and_or.mp ht with h | h
    · exact smoothUnitBump_eq_zero_of_le_zero (by linarith)
    · exact smoothUnitBump_eq_zero_of_one_le (by linarith)
  have hsupp_h : ∀ t, t ∉ Icc (0 : ℝ) 1 → hermiteUnitBump t = 0 := fun t ht ↦ by
    rcases not_and_or.mp ht with h | h
    · exact hermiteUnitBump_eq_zero_of_le_zero (by linarith)
    · exact hermiteUnitBump_eq_zero_of_one_le (by linarith)
  obtain ⟨Ms1, _, hMs1⟩ := exists_bound_iteratedDeriv_of_compact_support
    (contDiff_smoothUnitBump.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp_s (k := 1)
  obtain ⟨Ms2, _, hMs2⟩ := exists_bound_iteratedDeriv_of_compact_support
    (contDiff_smoothUnitBump.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp_s (k := 2)
  obtain ⟨Mh1, _, hMh1⟩ := exists_bound_iteratedDeriv_of_compact_support
    (contDiff_hermiteUnitBump.of_le (by norm_num)) hsupp_h (k := 1)
  obtain ⟨Mh2, _, hMh2⟩ := exists_bound_iteratedDeriv_of_compact_support
    (contDiff_hermiteUnitBump.of_le (by norm_num)) hsupp_h (k := 2)
  refine ⟨max 100 (1 + max Ms1 Mh1 + max Ms2 Mh2), le_max_left _ _, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h0 : |smoothUnitBump t| ≤ 1 := by
      have hm := smoothUnitBump_mem_Icc t; rw [abs_of_nonneg hm.1]; exact hm.2
    have h1 : |deriv smoothUnitBump t| ≤ Ms1 := by simpa [iteratedDeriv_one] using hMs1 t
    have h2 : |deriv (deriv smoothUnitBump) t| ≤ Ms2 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hMs2 t
    linarith [le_max_right 100 (1 + max Ms1 Mh1 + max Ms2 Mh2), le_max_left Ms1 Mh1,
      le_max_left Ms2 Mh2]
  · have h0 : |hermiteUnitBump t| ≤ 1 := by
      have hm := hermiteUnitBump_mem_Icc t; rw [abs_of_nonneg hm.1]; exact hm.2
    have h1 : |deriv hermiteUnitBump t| ≤ Mh1 := by simpa [iteratedDeriv_one] using hMh1 t
    have h2 : |deriv (deriv hermiteUnitBump) t| ≤ Mh2 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hMh2 t
    linarith [le_max_right 100 (1 + max Ms1 Mh1 + max Ms2 Mh2), le_max_right Ms1 Mh1,
      le_max_right Ms2 Mh2]

/-- Uniform upper bound `≥ 100` on `|b| + |b'| + |b''|` for both `smoothUnitBump` and
`hermiteUnitBump`. -/
noncomputable def bumpDerivBound : ℝ := exists_bumpDerivBound.choose

theorem bumpDerivBound_ge : 100 ≤ bumpDerivBound := exists_bumpDerivBound.choose_spec.1

private theorem smoothUnitBump_deriv_sum_le (t : ℝ) :
    |smoothUnitBump t| + |deriv smoothUnitBump t| + |deriv (deriv smoothUnitBump) t| ≤
      bumpDerivBound := exists_bumpDerivBound.choose_spec.2.1 t

private theorem hermiteUnitBump_deriv_sum_le (t : ℝ) :
    |hermiteUnitBump t| + |deriv hermiteUnitBump t| + |deriv (deriv hermiteUnitBump) t| ≤
      bumpDerivBound := exists_bumpDerivBound.choose_spec.2.2 t

/-- Super-exponentially decaying common packet amplitude `A_n = 2^{-(n²+45)} / C_max`. -/
noncomputable def pktAmp (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n ^ 2 + 45) / bumpDerivBound

/-- Unapplied definitional equality for `pktAmp`. -/
theorem pktAmp_def :
    pktAmp = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n ^ 2 + 45) / bumpDerivBound := by rfl

@[simp]
theorem pktAmp_apply (n : ℕ) :
    pktAmp n = (1 / 2 : ℝ) ^ (n ^ 2 + 45) / bumpDerivBound := by rfl

theorem pktAmp_pos (n : ℕ) : 0 < pktAmp n := by
  rw [pktAmp_apply]
  exact div_pos (by positivity) (by linarith [bumpDerivBound_ge])

theorem pktAmp_mul_pktFreq_sq_le (n : ℕ) :
    pktAmp n * pktFreq n ^ 2 ≤ (2 : ℝ) ^ (-(n + 10 : ℤ)) := by
  have hB : (1 : ℝ) ≤ bumpDerivBound := by linarith [bumpDerivBound_ge]
  have hfreq : pktFreq n ^ 2 ≤ (2 : ℝ) ^ (4 * n + 20) := by
    calc pktFreq n ^ 2 ≤ ((2 : ℝ) ^ (2 * n + 10)) ^ 2 :=
          pow_le_pow_left₀ (pktFreq_pos n).le (pktFreq_le_two_pow n) 2
      _ = (2 : ℝ) ^ (4 * n + 20) := by rw [← pow_mul]; congr 1; omega
  have hdiv : pktAmp n ≤ (1 / 2 : ℝ) ^ (n ^ 2 + 45) :=
    div_le_self (by positivity) hB
  calc pktAmp n * pktFreq n ^ 2
      ≤ (1 / 2 : ℝ) ^ (n ^ 2 + 45) * (2 : ℝ) ^ (4 * n + 20) :=
        mul_le_mul hdiv hfreq (sq_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ ((-(n ^ 2 + 45 : ℤ)) + (4 * n + 20 : ℤ)) := by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast; rfl
    _ ≤ (2 : ℝ) ^ (-(n + 10 : ℤ)) := by
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        have hquad : 0 ≤ (n : ℤ) ^ 2 - 5 * (n : ℤ) + 15 := by
          nlinarith [sq_nonneg ((n : ℤ) - 2)]
        linarith

private theorem pktAmp_mul_bumpDerivBound_mul_pktFreq_sq_le (n : ℕ) :
    2 * (pktAmp n * bumpDerivBound * pktFreq n ^ 2) ≤ (2 : ℝ) ^ (-(n + 10 : ℤ)) := by
  have hB : bumpDerivBound ≠ 0 := by linarith [bumpDerivBound_ge]
  have hfreq : pktFreq n ^ 2 ≤ (2 : ℝ) ^ (4 * n + 20) := by
    calc pktFreq n ^ 2 ≤ ((2 : ℝ) ^ (2 * n + 10)) ^ 2 :=
          pow_le_pow_left₀ (pktFreq_pos n).le (pktFreq_le_two_pow n) 2
      _ = (2 : ℝ) ^ (4 * n + 20) := by rw [← pow_mul]; congr 1; omega
  have hcancel : pktAmp n * bumpDerivBound = (1 / 2 : ℝ) ^ (n ^ 2 + 45) := by
    rw [pktAmp_apply, div_mul_cancel₀ _ hB]
  rw [hcancel]
  calc 2 * ((1 / 2 : ℝ) ^ (n ^ 2 + 45) * pktFreq n ^ 2)
      ≤ 2 * ((1 / 2 : ℝ) ^ (n ^ 2 + 45) * (2 : ℝ) ^ (4 * n + 20)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfreq (by positivity)) (by norm_num)
    _ = (2 : ℝ) ^ ((1 : ℤ) + (-((n ^ 2 + 45 : ℕ) : ℤ)) + ((4 * n + 20 : ℕ) : ℤ)) := by
        have h2a : (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := (zpow_one 2).symm
        have h2b : (1 / 2 : ℝ) ^ (n ^ 2 + 45) = (2 : ℝ) ^ (-((n ^ 2 + 45 : ℕ) : ℤ)) := by
          rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
        have h2c : (2 : ℝ) ^ (4 * n + 20) = (2 : ℝ) ^ ((4 * n + 20 : ℕ) : ℤ) :=
          (zpow_natCast 2 _).symm
        rw [h2b, h2c, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        conv_lhs => arg 1; rw [h2a]
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(n + 10 : ℤ)) := by
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        push_cast
        have hquad : 0 ≤ (n : ℤ) ^ 2 - 5 * (n : ℤ) + 14 := by
          nlinarith [sq_nonneg ((n : ℤ) - 2)]
        linarith

private noncomputable def pktTerm (b : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  pktAmp n * b ((u - pktStart n) / pktLen n) * Real.cos (pktFreq n * (u - pktStart n))

/-- Smooth `C^∞` oscillatory perturbation `η_sym` supported in `[1/20, 3/20]`. -/
noncomputable def symEta (u : ℝ) : ℝ :=
  ∑' n : ℕ, pktTerm smoothUnitBump n u

/-- Unapplied definitional equality for `symEta`. -/
theorem symEta_def :
    symEta = fun u : ℝ ↦ ∑' n : ℕ,
      pktAmp n * smoothUnitBump ((u - pktStart n) / pktLen n) *
        Real.cos (pktFreq n * (u - pktStart n)) := by rfl

@[simp]
theorem symEta_apply (u : ℝ) :
    symEta u = ∑' n : ℕ,
      pktAmp n * smoothUnitBump ((u - pktStart n) / pktLen n) *
        Real.cos (pktFreq n * (u - pktStart n)) := by rfl

/-- `C^3` piecewise-Hermite oscillatory perturbation `η_asym` supported in `[1/20, 3/20]`. -/
noncomputable def asymEta (u : ℝ) : ℝ :=
  ∑' n : ℕ, pktTerm hermiteUnitBump n u

/-- Unapplied definitional equality for `asymEta`. -/
theorem asymEta_def :
    asymEta = fun u : ℝ ↦ ∑' n : ℕ,
      pktAmp n * hermiteUnitBump ((u - pktStart n) / pktLen n) *
        Real.cos (pktFreq n * (u - pktStart n)) := by rfl

@[simp]
theorem asymEta_apply (u : ℝ) :
    asymEta u = ∑' n : ℕ,
      pktAmp n * hermiteUnitBump ((u - pktStart n) / pktLen n) *
        Real.cos (pktFreq n * (u - pktStart n)) := by rfl

private theorem summable_pktAmp_mul_pktFreq_pow (k : ℕ) :
    Summable (fun n : ℕ ↦ pktAmp n * pktFreq n ^ k) := by
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (10 * k) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (2 : ℝ) ^ (10 * k) * (1 / 2 : ℝ) ^ n)
    hgeom (Filter.eventually_atTop.mpr ⟨2 * k + 1, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (mul_nonneg (pktAmp_pos n).le (pow_nonneg (pktFreq_pos n).le k))]
  have hA : pktAmp n ≤ (1 / 2 : ℝ) ^ (n ^ 2) := by
    have h1 : pktAmp n ≤ (1 / 2 : ℝ) ^ (n ^ 2 + 45) :=
      div_le_self (by positivity) (by linarith [bumpDerivBound_ge])
    exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hF : pktFreq n ^ k ≤ (2 : ℝ) ^ ((2 * n + 10) * k) := by
    calc pktFreq n ^ k ≤ ((2 : ℝ) ^ (2 * n + 10)) ^ k :=
          pow_le_pow_left₀ (pktFreq_pos n).le (pktFreq_le_two_pow n) k
      _ = (2 : ℝ) ^ ((2 * n + 10) * k) := by rw [← pow_mul]
  calc pktAmp n * pktFreq n ^ k
      ≤ (1 / 2 : ℝ) ^ (n ^ 2) * (2 : ℝ) ^ ((2 * n + 10) * k) :=
        mul_le_mul hA hF (pow_nonneg (pktFreq_pos n).le k) (by positivity)
    _ = (2 : ℝ) ^ (10 * k) * (2 : ℝ) ^ (-((n ^ 2 : ℤ) - (2 * k * n : ℤ))) := by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (10 * k) * (2 : ℝ) ^ (-(n : ℤ)) := by
        refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) ?_) (by positivity)
        have hnk : (2 * k + 1 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith
    _ = (2 : ℝ) ^ (10 * k) * (1 / 2 : ℝ) ^ n := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]

private theorem contDiff_pktSeries {b : ℝ → ℝ} {N : ℕ∞}
    (hb : ContDiff ℝ N b) (hsupp : ∀ t, t ∉ Icc (0 : ℝ) 1 → b t = 0) :
    ContDiff ℝ N (fun u : ℝ ↦ ∑' n : ℕ, pktTerm b n u) := by
  have hterm : ∀ n, ContDiff ℝ N (pktTerm b n) := fun n ↦ by
    unfold pktTerm
    have hb' : ContDiff ℝ N (fun u ↦ b ((u - pktStart n) / pktLen n)) :=
      hb.comp ((contDiff_id.sub contDiff_const).div_const (pktLen n))
    have hc' : ContDiff ℝ N (fun u ↦ Real.cos (pktFreq n * (u - pktStart n))) :=
      (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact (contDiff_const.mul hb').mul hc'
  have hbound : ∀ k : ℕ, (k : ℕ∞) ≤ N → ∃ B : ℝ, 0 ≤ B ∧
      ∀ n u, ‖iteratedFDeriv ℝ k (pktTerm b n) u‖ ≤ B * (pktAmp n * pktFreq n ^ k) := fun k hk ↦ by
    have hM : ∀ i ≤ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |iteratedDeriv i b t| ≤ M := fun i hi ↦
      exists_bound_iteratedDeriv_of_compact_support
        (hb.of_le (WithTop.coe_le_coe.mpr (le_trans (Nat.cast_le.mpr hi) hk))) hsupp
    classical
    let M : ℕ → ℝ := fun i ↦ if hi : i ≤ k then (hM i hi).choose else 0
    let C : ℝ := ∑ i ∈ Finset.range (k + 1), M i
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by
      dsimp only [M]; split_ifs with hi
      · exact (hM i hi).choose_spec.1
      · exact le_rfl
    have hMi_le : ∀ i ≤ k, ∀ t, |iteratedDeriv i b t| ≤ C := fun i hi t ↦ by
      have h1 : |iteratedDeriv i b t| ≤ M i := by
        dsimp only [M]; simp only [hi, ↓reduceDIte]; exact (hM i hi).choose_spec.2 t
      exact h1.trans (Finset.single_le_sum (fun j _ ↦ by
        dsimp only [M]; split_ifs with hj
        · exact (hM j hj).choose_spec.1
        · exact le_rfl) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    refine ⟨C * (2 : ℝ) ^ k, by positivity, fun n u ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    let g₁ : ℝ → ℝ := fun x ↦ b ((x - pktStart n) / pktLen n)
    let g₂ : ℝ → ℝ := fun x ↦ Real.cos (pktFreq n * (x - pktStart n))
    have hterm_eq : pktTerm b n = fun x ↦ pktAmp n * ((g₁ * g₂) x) := funext fun x ↦ by
      unfold pktTerm; simp only [Pi.mul_apply]; ring
    have hg₁_cd : ContDiffAt ℝ k g₁ u :=
      ((hb.of_le (WithTop.coe_le_coe.mpr hk)).comp
        ((contDiff_id.sub contDiff_const).div_const (pktLen n))).contDiffAt
    have hg₂_cd : ContDiffAt ℝ k g₂ u :=
      ((Real.contDiff_cos.of_le le_top).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
    rw [hterm_eq, iteratedDeriv_const_mul_field, iteratedDeriv_mul hg₁_cd hg₂_cd,
      abs_mul, abs_of_pos (pktAmp_pos n)]
    have hsum_le : |∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i g₁ u * iteratedDeriv (k - i) g₂ u| ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * pktFreq n ^ k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hg₁_eq : iteratedDeriv i g₁ u =
          ((pktLen n)⁻¹) ^ i * iteratedDeriv i b ((u - pktStart n) / pktLen n) := by
        have hcomp : g₁ = fun x ↦ (fun y ↦ b ((pktLen n)⁻¹ * y)) (x - pktStart n) :=
          funext fun x ↦ by simp only [g₁, div_eq_inv_mul]
        rw [hcomp, congrFun (iteratedDeriv_comp_sub_const (n := i)
          (f := fun y ↦ b ((pktLen n)⁻¹ * y)) (s := pktStart n)) u,
          congrFun (TauCeti.iteratedDeriv_comp_mul_left i (pktLen n)⁻¹ b) (u - pktStart n)]
        simp [div_eq_inv_mul]
      have hg₂_eq : iteratedDeriv (k - i) g₂ u =
          (pktFreq n) ^ (k - i) *
            iteratedDeriv (k - i) Real.cos (pktFreq n * (u - pktStart n)) := by
        have hcomp : g₂ = fun x ↦ (fun y ↦ Real.cos (pktFreq n * y)) (x - pktStart n) := rfl
        rw [hcomp, congrFun (iteratedDeriv_comp_sub_const (n := k - i)
          (f := fun y ↦ Real.cos (pktFreq n * y)) (s := pktStart n)) u,
          congrFun (TauCeti.iteratedDeriv_comp_mul_left (k - i) (pktFreq n) Real.cos)
            (u - pktStart n)]
        simp
      have h1 : |iteratedDeriv i g₁ u| ≤ pktFreq n ^ i * C := by
        rw [hg₁_eq, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (pktLen_pos n).le) i)]
        exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (pktLen_pos n).le)
          (inv_pktLen_le_pktFreq n) i) (hMi_le i hik _) (abs_nonneg _)
          (pow_nonneg (pktFreq_pos n).le i)
      have h2 : |iteratedDeriv (k - i) g₂ u| ≤ pktFreq n ^ (k - i) := by
        rw [hg₂_eq, abs_mul, abs_of_nonneg (pow_nonneg (pktFreq_pos n).le (k - i))]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one (k - i) _)
          (pow_nonneg (pktFreq_pos n).le (k - i))
      have hprod : |iteratedDeriv i g₁ u| * |iteratedDeriv (k - i) g₂ u| ≤ C * pktFreq n ^ k := by
        calc |iteratedDeriv i g₁ u| * |iteratedDeriv (k - i) g₂ u|
            ≤ (pktFreq n ^ i * C) * pktFreq n ^ (k - i) :=
              mul_le_mul h1 h2 (abs_nonneg _)
                (mul_nonneg (pow_nonneg (pktFreq_pos n).le i) hC_nonneg)
          _ = C * (pktFreq n ^ i * pktFreq n ^ (k - i)) := by ring
          _ = C * pktFreq n ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    have hbin : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * pktFreq n ^ k) =
        C * (2 : ℝ) ^ k * pktFreq n ^ k := by
      rw [← Finset.sum_mul]
      have hch : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hch]; ring
    calc pktAmp n * |∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * iteratedDeriv i g₁ u * iteratedDeriv (k - i) g₂ u|
        ≤ pktAmp n * (C * (2 : ℝ) ^ k * pktFreq n ^ k) :=
          mul_le_mul_of_nonneg_left (hbin ▸ hsum_le) (pktAmp_pos n).le
      _ = C * (2 : ℝ) ^ k * (pktAmp n * pktFreq n ^ k) := by ring
  classical
  let v : ℕ → ℕ → ℝ := fun k n ↦
    if hk : (k : ℕ∞) ≤ N then (hbound k hk).choose * (pktAmp n * pktFreq n ^ k) else 0
  refine contDiff_tsum (v := v) hterm (fun k hk ↦ ?_) (fun k n u hk ↦ ?_)
  · dsimp only [v]; simp only [hk, ↓reduceDIte]
    exact (summable_pktAmp_mul_pktFreq_pow k).mul_left _
  · dsimp only [v]; simp only [hk, ↓reduceDIte]
    exact (hbound k hk).choose_spec.2 n u

/-- `symEta` is `C^∞` on `ℝ`. -/
theorem contDiff_symEta : ContDiff ℝ (⊤ : ℕ∞) symEta :=
  contDiff_pktSeries contDiff_smoothUnitBump fun t ht ↦ by
    rcases not_and_or.mp ht with h | h
    · exact smoothUnitBump_eq_zero_of_le_zero (by linarith)
    · exact smoothUnitBump_eq_zero_of_one_le (by linarith)

/-- `asymEta` is `C^3` on `ℝ`. -/
theorem contDiff_asymEta : ContDiff ℝ 3 asymEta :=
  contDiff_pktSeries contDiff_hermiteUnitBump fun t ht ↦ by
    rcases not_and_or.mp ht with h | h
    · exact hermiteUnitBump_eq_zero_of_le_zero (by linarith)
    · exact hermiteUnitBump_eq_zero_of_one_le (by linarith)

private theorem pktTerm_eq_zero_of_not_mem {b : ℝ → ℝ}
    (hb0 : ∀ t, t ≤ 0 → b t = 0) (hb1 : ∀ t, 1 ≤ t → b t = 0) {n : ℕ} {u : ℝ}
    (hu : u ∉ Ioo (pktStart n) (pktStart (n + 1))) : pktTerm b n u = 0 := by
  unfold pktTerm
  have hL := pktLen_pos n
  rw [pktStart_succ] at hu
  rcases not_and_or.mp hu with h | h
  · rw [hb0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), mul_zero, zero_mul]
  · rw [hb1 _ ((one_le_div hL).mpr (by linarith)), mul_zero, zero_mul]

private theorem pktSeries_eq_zero_of_not_mem {b : ℝ → ℝ}
    (hb0 : ∀ t, t ≤ 0 → b t = 0) (hb1 : ∀ t, 1 ≤ t → b t = 0) {u : ℝ}
    (hu : u ∉ Ioo (1 / 20 : ℝ) (3 / 20)) : (∑' n : ℕ, pktTerm b n u) = 0 := by
  have h0 : ∀ n : ℕ, pktTerm b n u = 0 := fun n ↦
    pktTerm_eq_zero_of_not_mem hb0 hb1 fun h ↦ hu
      ⟨lt_of_le_of_lt (pktStart_mem_Ico n).1 h.1, lt_trans h.2 (pktStart_mem_Ico (n + 1)).2⟩
  simp_rw [h0, tsum_zero]

theorem symEta_eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Ioo (1 / 20 : ℝ) (3 / 20)) : symEta u = 0 :=
  pktSeries_eq_zero_of_not_mem (fun _ ↦ smoothUnitBump_eq_zero_of_le_zero)
    (fun _ ↦ smoothUnitBump_eq_zero_of_one_le) hu

theorem asymEta_eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Ioo (1 / 20 : ℝ) (3 / 20)) : asymEta u = 0 :=
  pktSeries_eq_zero_of_not_mem (fun _ ↦ hermiteUnitBump_eq_zero_of_le_zero)
    (fun _ ↦ hermiteUnitBump_eq_zero_of_one_le) hu

private theorem pktSeries_eq_term_on_Ioo {b : ℝ → ℝ}
    (hb0 : ∀ t, t ≤ 0 → b t = 0) (hb1 : ∀ t, 1 ≤ t → b t = 0) {n : ℕ} {u : ℝ}
    (hu : u ∈ Ioo (pktStart n) (pktStart (n + 1))) :
    (∑' m : ℕ, pktTerm b m u) = pktTerm b n u := by
  refine tsum_eq_single n fun m hmn ↦ pktTerm_eq_zero_of_not_mem hb0 hb1 fun hm ↦ ?_
  exact disjoint_left.mp (pktStart_Ioo_disjoint hmn) hm hu

theorem symEta_eq_cos_on_core {n : ℕ} {u : ℝ}
    (hu : u ∈ Icc (pktStart n + pktLen n / 4) (pktStart n + 3 * pktLen n / 4)) :
    symEta u = pktAmp n * Real.cos (pktFreq n * (u - pktStart n)) := by
  have hL := pktLen_pos n
  have hu' : u ∈ Ioo (pktStart n) (pktStart (n + 1)) := by
    rw [pktStart_succ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [symEta, pktSeries_eq_term_on_Ioo (fun _ ↦ smoothUnitBump_eq_zero_of_le_zero)
    (fun _ ↦ smoothUnitBump_eq_zero_of_one_le) hu', pktTerm]
  have ht : (u - pktStart n) / pktLen n ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨(le_div_iff₀ hL).mpr (by linarith [hu.1]), (div_le_iff₀ hL).mpr (by linarith [hu.2])⟩
  rw [smoothUnitBump_eq_one ht, mul_one]

theorem asymEta_eq_cos_on_core {n : ℕ} {u : ℝ}
    (hu : u ∈ Icc (pktStart n + pktLen n / 4) (pktStart n + 3 * pktLen n / 4)) :
    asymEta u = pktAmp n * Real.cos (pktFreq n * (u - pktStart n)) := by
  have hL := pktLen_pos n
  have hu' : u ∈ Ioo (pktStart n) (pktStart (n + 1)) := by
    rw [pktStart_succ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [asymEta, pktSeries_eq_term_on_Ioo (fun _ ↦ hermiteUnitBump_eq_zero_of_le_zero)
    (fun _ ↦ hermiteUnitBump_eq_zero_of_one_le) hu', pktTerm]
  have ht : (u - pktStart n) / pktLen n ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨(le_div_iff₀ hL).mpr (by linarith [hu.1]), (div_le_iff₀ hL).mpr (by linarith [hu.2])⟩
  rw [hermiteUnitBump_eq_one ht, mul_one]

private theorem abs_pktTerm_add_deriv_deriv_le {b : ℝ → ℝ}
    (hb_cd : ContDiff ℝ 2 b)
    (hb_bd : ∀ t, |b t| + |deriv b t| + |deriv (deriv b) t| ≤ bumpDerivBound)
    (n : ℕ) (u : ℝ) :
    |pktTerm b n u + deriv (deriv (pktTerm b n)) u| ≤ (2 : ℝ) ^ (-(n + 10 : ℤ)) := by
  let a := pktStart n; let L := pktLen n; let freq := pktFreq n; let A := pktAmp n
  have hL : 0 < L := pktLen_pos n
  have hfreq : 1 ≤ freq := one_le_pktFreq n
  have hLfreq : L⁻¹ ≤ freq := inv_pktLen_le_pktFreq n
  let g₁ : ℝ → ℝ := fun x ↦ b ((x - a) / L)
  let g₂ : ℝ → ℝ := fun x ↦ Real.cos (freq * (x - a))
  have hg₁_d1 : ∀ x, HasDerivAt g₁ (L⁻¹ * deriv b ((x - a) / L)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ (y - a) / L) L⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const L
    exact (((hb_cd.differentiable (by norm_num) _).hasDerivAt).comp x h1).congr_deriv (by ring)
  have hg₁_d2 : ∀ x, HasDerivAt (fun y ↦ L⁻¹ * deriv b ((y - a) / L))
      (L⁻¹ ^ 2 * deriv (deriv b) ((x - a) / L)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ (y - a) / L) L⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const L
    have hdb : Differentiable ℝ (deriv b) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hb_cd).2.2.differentiable one_ne_zero
    exact (((hdb _).hasDerivAt.comp x h1).const_mul L⁻¹).congr_deriv (by ring)
  have hg₂_d1 : ∀ x, HasDerivAt g₂ (-freq * Real.sin (freq * (x - a))) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ freq * (y - a)) freq x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul freq
    exact ((Real.hasDerivAt_cos _).comp x h1).congr_deriv (by ring)
  have hg₂_d2 : ∀ x, HasDerivAt (fun y ↦ -freq * Real.sin (freq * (y - a)))
      (-(freq ^ 2) * Real.cos (freq * (x - a))) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ freq * (y - a)) freq x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul freq
    exact (((Real.hasDerivAt_sin _).comp x h1).const_mul (-freq)).congr_deriv (by ring)
  have hterm_eq : pktTerm b n = fun x ↦ A * (g₁ x * g₂ x) := funext fun x ↦ by
    unfold pktTerm; ring
  have hd1 : ∀ x, HasDerivAt (pktTerm b n)
      (A * (L⁻¹ * deriv b ((x - a) / L) * g₂ x + g₁ x * (-freq * Real.sin (freq * (x - a))))) x :=
    fun x ↦ by rw [hterm_eq]; exact ((hg₁_d1 x).mul (hg₂_d1 x)).const_mul A
  have hd2 : HasDerivAt (deriv (pktTerm b n))
      (A * (L⁻¹ ^ 2 * deriv (deriv b) ((u - a) / L) * g₂ u +
        2 * (L⁻¹ * deriv b ((u - a) / L)) * (-freq * Real.sin (freq * (u - a))) +
        g₁ u * (-(freq ^ 2) * g₂ u))) u := by
    rw [show deriv (pktTerm b n) = fun x ↦
        A * (L⁻¹ * deriv b ((x - a) / L) * g₂ x + g₁ x * (-freq * Real.sin (freq * (x - a))))
      from funext fun x ↦ (hd1 x).deriv]
    exact ((((hg₁_d2 u).mul (hg₂_d1 u)).add ((hg₁_d1 u).mul (hg₂_d2 u))).const_mul A).congr_deriv
      (by ring)
  rw [hd2.deriv, hterm_eq]
  set t := (u - a) / L
  set c := Real.cos (freq * (u - a))
  set s := Real.sin (freq * (u - a))
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hL2 : L⁻¹ ^ 2 ≤ freq ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hL.le) hLfreq 2
  have hLfreq' : L⁻¹ * freq ≤ freq ^ 2 := by nlinarith
  have h1freq : 1 ≤ freq ^ 2 := by nlinarith
  have hbd_t := hb_bd t
  have hA0 : 0 < A := pktAmp_pos n
  have hsum : |A * (g₁ u * g₂ u) + A * (L⁻¹ ^ 2 * deriv (deriv b) t * g₂ u +
      2 * (L⁻¹ * deriv b t) * (-freq * s) + g₁ u * (-(freq ^ 2) * g₂ u))|
      = A * |(1 - freq ^ 2) * b t * c + L⁻¹ ^ 2 * deriv (deriv b) t * c -
          2 * (L⁻¹ * freq) * deriv b t * s| := by
    rw [show A * (g₁ u * g₂ u) + A * (L⁻¹ ^ 2 * deriv (deriv b) t * g₂ u +
          2 * (L⁻¹ * deriv b t) * (-freq * s) + g₁ u * (-(freq ^ 2) * g₂ u)) =
        A * ((1 - freq ^ 2) * b t * c + L⁻¹ ^ 2 * deriv (deriv b) t * c -
          2 * (L⁻¹ * freq) * deriv b t * s) by simp only [g₁, g₂, t, c, s]; ring,
      abs_mul, abs_of_pos hA0]
  rw [hsum]
  have htri : |(1 - freq ^ 2) * b t * c + L⁻¹ ^ 2 * deriv (deriv b) t * c -
      2 * (L⁻¹ * freq) * deriv b t * s| ≤ 2 * freq ^ 2 * bumpDerivBound := by
    have h1 : |(1 - freq ^ 2) * b t * c| ≤ freq ^ 2 * |b t| := by
      rw [abs_mul, abs_mul, abs_of_nonpos (by linarith : 1 - freq ^ 2 ≤ 0)]
      have hstep : (-(1 - freq ^ 2)) * |b t| * |c| ≤ (freq ^ 2 * |b t|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hc
          (abs_nonneg _) (by positivity)
      linarith
    have h2 : |L⁻¹ ^ 2 * deriv (deriv b) t * c| ≤ freq ^ 2 * |deriv (deriv b) t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hstep : L⁻¹ ^ 2 * |deriv (deriv b) t| * |c| ≤ (freq ^ 2 * |deriv (deriv b) t|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL2 (abs_nonneg _)) hc
          (abs_nonneg _) (by positivity)
      linarith
    have h3 : |2 * (L⁻¹ * freq) * deriv b t * s| ≤ 2 * freq ^ 2 * |deriv b t| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ L⁻¹ * freq)]
      have hstep : (2 * (L⁻¹ * freq) * |deriv b t|) * |s| ≤ (2 * freq ^ 2 * |deriv b t|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hs
          (abs_nonneg _) (by positivity)
      linarith
    have h4 := abs_sub ((1 - freq ^ 2) * b t * c + L⁻¹ ^ 2 * deriv (deriv b) t * c)
      (2 * (L⁻¹ * freq) * deriv b t * s)
    have h5 := abs_add_le ((1 - freq ^ 2) * b t * c) (L⁻¹ ^ 2 * deriv (deriv b) t * c)
    nlinarith [abs_nonneg (b t), abs_nonneg (deriv b t), abs_nonneg (deriv (deriv b) t)]
  calc A * |(1 - freq ^ 2) * b t * c + L⁻¹ ^ 2 * deriv (deriv b) t * c -
          2 * (L⁻¹ * freq) * deriv b t * s|
      ≤ A * (2 * freq ^ 2 * bumpDerivBound) := mul_le_mul_of_nonneg_left htri (pktAmp_pos n).le
    _ = 2 * (A * bumpDerivBound * freq ^ 2) := by ring
    _ ≤ (2 : ℝ) ^ (-(n + 10 : ℤ)) := pktAmp_mul_bumpDerivBound_mul_pktFreq_sq_le n

private theorem abs_pktSeries_add_deriv_deriv_le {b : ℝ → ℝ}
    (hb_cd : ContDiff ℝ 2 b)
    (hb0 : ∀ t, t ≤ 0 → b t = 0) (hb1 : ∀ t, 1 ≤ t → b t = 0)
    (hb_bd : ∀ t, |b t| + |deriv b t| + |deriv (deriv b) t| ≤ bumpDerivBound) (u : ℝ) :
    |(∑' n : ℕ, pktTerm b n u) + deriv (deriv (fun x ↦ ∑' n : ℕ, pktTerm b n x)) u| ≤ 1 / 512 := by
  let f : ℝ → ℝ := fun x ↦ ∑' n : ℕ, pktTerm b n x
  have hcd : ContDiff ℝ 2 f := contDiff_pktSeries hb_cd fun t ht ↦ by
    rcases not_and_or.mp ht with h | h
    · exact hb0 t (by linarith)
    · exact hb1 t (by linarith)
  have hdf_cd : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hcd).2.2
  have hcont : Continuous (fun x ↦ |f x + deriv (deriv f) x|) :=
    (hcd.continuous.add (hdf_cd.continuous_deriv le_rfl)).abs
  have hdense : ∀ x, x ∉ Set.range pktStart → x ≠ 3 / 20 →
      |f x + deriv (deriv f) x| ≤ 1 / 512 := fun x hx_rng hx3 ↦ by
    by_cases hmem : x ∈ Ioo (1 / 20 : ℝ) (3 / 20)
    · have hu_ico : x ∈ ⋃ n : ℕ, Ico (pktStart n) (pktStart (n + 1)) := by
        rw [iUnion_pktStart_Ico]; exact ⟨hmem.1.le, hmem.2⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hu_ico
      have hn_oo : x ∈ Ioo (pktStart n) (pktStart (n + 1)) :=
        ⟨lt_of_le_of_ne hn.1 (fun h ↦ hx_rng ⟨n, h⟩), hn.2⟩
      have heq : f =ᶠ[𝓝 x] pktTerm b n := by
        filter_upwards [Ioo_mem_nhds hn_oo.1 hn_oo.2] with y hy
        exact pktSeries_eq_term_on_Ioo hb0 hb1 hy
      rw [heq.self_of_nhds, heq.deriv.deriv.self_of_nhds]
      have hpow : (2 : ℝ) ^ (-(n + 10 : ℤ)) ≤ 1 / 512 := by
        have hle : (-(n + 10 : ℤ)) ≤ (-9 : ℤ) := by omega
        calc (2 : ℝ) ^ (-(n + 10 : ℤ)) ≤ (2 : ℝ) ^ (-9 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) hle
          _ = 1 / 512 := by norm_num
      exact (abs_pktTerm_add_deriv_deriv_le hb_cd hb_bd n x).trans hpow
    · have hnot_icc : x ∉ Icc (1 / 20 : ℝ) (3 / 20) := fun h ↦ by
        rcases eq_or_lt_of_le h.1 with rfl | h1
        · exact hx_rng ⟨0, by simp⟩
        · rcases eq_or_lt_of_le h.2 with rfl | h2
          · exact hx3 rfl
          · exact hmem ⟨h1, h2⟩
      have heq : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_Icc (a := (1 / 20 : ℝ)) (b := 3 / 20)).isOpen_compl.mem_nhds
          hnot_icc] with y hy
        exact pktSeries_eq_zero_of_not_mem hb0 hb1 fun hy' ↦ hy ⟨hy'.1.le, hy'.2.le⟩
      rw [heq.self_of_nhds, heq.deriv.deriv.self_of_nhds]
      norm_num
  have hcl : u ∈ closure ((Set.range pktStart ∪ {3 / 20})ᶜ) := by
    have hcnt : (Set.range pktStart ∪ ({3 / 20} : Set ℝ)).Countable :=
      (Set.countable_range pktStart).union (Set.countable_singleton _)
    rw [Metric.mem_closure_iff]; intro ε hε
    by_contra hnone; push Not at hnone
    have hsub : Ioo (u - ε) (u + ε) ⊆ Set.range pktStart ∪ ({3 / 20} : Set ℝ) := fun y hy ↦ by
      by_contra hyc
      have hlt : dist u y < ε := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      linarith [hnone y hyc]
    have hunc : ¬ (Ioo (u - ε) (u + ε)).Countable := by
      have hcard := Cardinal.mk_Ioo_real (show u - ε < u + ε by linarith)
      intro hc
      have hle := Cardinal.mk_le_aleph0_iff.mpr hc
      rw [hcard] at hle
      exact not_lt.mpr hle Cardinal.aleph0_lt_continuum
    exact hunc (hcnt.mono hsub)
  have hclosed_sub : closure ((Set.range pktStart ∪ ({3 / 20} : Set ℝ))ᶜ) ⊆
      {x : ℝ | |f x + deriv (deriv f) x| ≤ 1 / 512} :=
    (isClosed_le hcont continuous_const).closure_subset_iff.mpr fun x hx ↦
      hdense x (fun h ↦ hx (Or.inl h)) (fun h ↦ hx (Or.inr h))
  exact hclosed_sub hcl

theorem abs_symEta_add_deriv_deriv_le (u : ℝ) :
    |symEta u + deriv (deriv symEta) u| ≤ 1 / 512 :=
  abs_pktSeries_add_deriv_deriv_le (contDiff_smoothUnitBump.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ ↦ smoothUnitBump_eq_zero_of_le_zero) (fun _ ↦ smoothUnitBump_eq_zero_of_one_le)
    smoothUnitBump_deriv_sum_le u

theorem abs_asymEta_add_deriv_deriv_le (u : ℝ) :
    |asymEta u + deriv (deriv asymEta) u| ≤ 1 / 512 :=
  abs_pktSeries_add_deriv_deriv_le (contDiff_hermiteUnitBump.of_le (by norm_num))
    (fun _ ↦ hermiteUnitBump_eq_zero_of_le_zero) (fun _ ↦ hermiteUnitBump_eq_zero_of_one_le)
    hermiteUnitBump_deriv_sum_le u

end Papers.arxiv_2109_02135
