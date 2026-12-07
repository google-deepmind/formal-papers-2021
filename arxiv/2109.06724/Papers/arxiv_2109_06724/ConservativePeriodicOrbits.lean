module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2109_06724.TargetPotentialWell

/-!
# Constructive Periodic Orbits for 1-DOF Conservative Mechanical Target Systems

This module constructs non-trivial periodic orbits for the 1-DOF conservative mechanical target
system `\eqref{tsys}` (`ξ̇₁ = ξ₂`, `ξ̇₂ = ρ(ξ₁) + β(ξ₁) ξ₂²`) with Hamiltonian energy
`ℋ(ξ₁, ξ₂) = ½ m(ξ₁) ξ₂² + U(ξ₁)` (`\eqref{Hxi}`, `\eqref{tsyst_H}`) on potential wells
`[a_min, b_min]` surrounding an isolated local minimum `ξ₁*`, verifying condition **Y1** in the
proof of **Proposition 2** of Romero and Yi (`arXiv:2109.06724v2`) under standard
Lean axioms.

## Main declarations

- `conservative_1dof_periodic_orbit_at_level`: constructive global non-trivial periodic orbit for
  every energy level `c ∈ (U(ξ₁*), min (U(a_min)) (U(b_min)))`, passing through every point of the
  energy level set inside `[a_min, b_min]`.
- `conservative_1dof_periodic_orbit_through`: constructive non-trivial periodic orbit passing
  through a prescribed initial state `ξ₀` at `t = 0`.

## Source correspondence

- Section 3, proof of Proposition 2 (`\label{pro2}`, lines 572–626) and target
  Hamiltonian system `\eqref{tsys}`–`\eqref{tsyst_H}` of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology

section PeriodicOrbitConstruction

private noncomputable def periodicFold (γ : ℝ → StateVec 2) (T₁ s : ℝ) : StateVec 2 :=
  let T := 2 * T₁
  let r := s - T * ⌊s / T⌋
  if r ≤ T₁ then γ r else reflect2 (γ (T - r))

private lemma floor_div_mul_le (u T : ℝ) (hT : 0 < T) : (⌊u / T⌋ : ℝ) * T ≤ u := by
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (u / T)) hT.le
  rwa [div_mul_cancel₀ _ hT.ne'] at h1

private lemma lt_floor_add_one_mul (u T : ℝ) (hT : 0 < T) : u < ((⌊u / T⌋ : ℝ) + 1) * T := by
  have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / T)) hT
  rwa [div_mul_cancel₀ _ hT.ne'] at h1

private lemma floor_div_eq_of_Ico {k : ℤ} {T s : ℝ} (hT : 0 < T)
    (hs : s ∈ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T)) : ⌊s / T⌋ = k := by
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hT).mpr hs.1, (div_lt_iff₀ hT).mpr hs.2⟩

private lemma periodicFold_eq_of_Icc {γ : ℝ → StateVec 2} {T₁ s : ℝ}
    (hT₁ : 0 < T₁) (hs0 : 0 ≤ s) (hs1 : s ≤ T₁) :
    periodicFold γ T₁ s = γ s := by
  have hT : 0 < 2 * T₁ := by positivity
  have hfl : ⌊s / (2 * T₁)⌋ = 0 := floor_div_eq_of_Ico (s := s) (k := 0) hT
    ⟨by simp only [Int.cast_zero, zero_mul, hs0],
     by simp only [Int.cast_zero, zero_add, one_mul]; linarith⟩
  dsimp [periodicFold]
  rw [hfl]
  simp only [Int.cast_zero, mul_zero, sub_zero, hs1, ↓reduceIte]

private lemma periodicFold_eq_reflect_of_Ioo {γ : ℝ → StateVec 2} {T₁ s : ℝ}
    (hT₁ : 0 < T₁) (hs : s ∈ Set.Ioo 0 T₁) :
    periodicFold γ T₁ (2 * T₁ - s) = reflect2 (γ s) := by
  have hT : 0 < 2 * T₁ := by positivity
  have hfl : ⌊(2 * T₁ - s) / (2 * T₁)⌋ = 0 :=
    floor_div_eq_of_Ico (s := 2 * T₁ - s) (k := 0) hT
      ⟨by simp only [Int.cast_zero, zero_mul]; linarith [hs.2],
       by simp only [Int.cast_zero, zero_add, one_mul]; linarith [hs.1]⟩
  dsimp [periodicFold]
  rw [hfl]
  split_ifs with hle
  · exfalso; simp only [Int.cast_zero, mul_zero, sub_zero] at hle; linarith [hs.2]
  · congr 2; ring

private lemma hasDerivAt_shift {f : ℝ → StateVec 2} {v : StateVec 2} {u c : ℝ}
    (hf : HasDerivAt f v (u - c)) :
    HasDerivAt (fun s => f (s - c)) v u := by
  rw [hasDerivAt_stateVec_iff] at hf ⊢
  intro i
  have h := (hf i).comp u ((hasDerivAt_id u).sub_const c)
  rw [mul_one] at h
  exact h

private lemma positive_right_start {f : ℝ → ℝ} {d : ℝ} (hf0 : f 0 = 0)
    (hf_deriv : HasDerivAt f d 0) (hd : 0 < d) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, 0 < f t := by
  have ht := hf_deriv.tendsto_slope_zero_right
  rw [Metric.tendsto_nhdsWithin_nhds] at ht
  obtain ⟨δ, hδ_pos, hδ⟩ := ht (d / 2) (half_pos hd)
  refine ⟨δ, hδ_pos, fun t ht_mem => ?_⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_mem.1]
    exact ht_mem.2
  have hval := hδ ht_mem.1 hdist
  rw [Real.dist_eq, smul_eq_mul, zero_add, hf0, sub_zero, abs_lt] at hval
  have hmul : 0 < t * (t⁻¹ * f t) := mul_pos ht_mem.1 (by linarith)
  rwa [← mul_assoc, mul_inv_cancel₀ ht_mem.1.ne', one_mul] at hmul

private lemma hasDerivAt_periodicFold_zero {rho beta : ℝ → ℝ} {γ : ℝ → StateVec 2}
    {x_L T₁ u : ℝ} (hT₁ : 0 < T₁) (hγ0 : γ 0 = statePt2 x_L 0)
    (hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (hu_eq : u = (⌊u / (2 * T₁)⌋ : ℝ) * (2 * T₁)) :
    HasDerivAt (periodicFold γ T₁)
      (conservativeTargetVF rho beta (periodicFold γ T₁ u)) u := by
  let T := 2 * T₁
  let k : ℤ := ⌊u / T⌋
  have hT_pos : 0 < T := by positivity
  have hk_lt : u < ((k : ℝ) + 1) * T := by rw [hu_eq]; nlinarith
  have hfl_u : ⌊u / T⌋ = k := rfl
  have hXu : periodicFold γ T₁ u = statePt2 x_L 0 := by
    dsimp [periodicFold]
    rw [hfl_u]
    have hsub0 : u - (2 * T₁) * (k : ℝ) = 0 := by rw [hu_eq]; ring
    simp only [hsub0, hT₁.le, ↓reduceIte, hγ0]
  have hright : HasDerivWithinAt (periodicFold γ T₁)
      (conservativeTargetVF rho beta (periodicFold γ T₁ u)) (Set.Ici u) u := by
    have hg : HasDerivAt (fun s => γ (s - (k : ℝ) * T))
        (conservativeTargetVF rho beta (γ 0)) u :=
      hasDerivAt_shift (by rw [hu_eq, sub_self]; exact hγ_deriv 0 le_rfl)
    have hev : periodicFold γ T₁ =ᶠ[𝓝[Set.Ici u] u] fun s => γ (s - (k : ℝ) * T) := by
      filter_upwards [Ico_mem_nhdsGE (by linarith : u < u + T₁)] with s hs
      have hfl : ⌊s / (2 * T₁)⌋ = k := floor_div_eq_of_Ico (s := s) (k := k) hT_pos
        ⟨by linarith [hs.1, hu_eq], by linarith [hs.2, hu_eq, show T = 2 * T₁ from rfl]⟩
      have hsr : s - (2 * T₁) * (k : ℝ) ≤ T₁ := by
        linarith [hs.2, hu_eq, show T = 2 * T₁ from rfl]
      dsimp [periodicFold]
      rw [hfl]
      simp only [hsr, ↓reduceIte]
      congr 1; dsimp [T]; ring
    have hg' := hg.hasDerivWithinAt.congr_of_eventuallyEq hev (by
      rw [hXu, hu_eq, sub_self, hγ0])
    convert hg' using 1
    rw [hXu, hγ0]
  have hleft : HasDerivWithinAt (periodicFold γ T₁)
      (conservativeTargetVF rho beta (periodicFold γ T₁ u)) (Set.Iic u) u := by
    have hg : HasDerivAt (fun s => reflect2 (γ ((k : ℝ) * T - s)))
        (conservativeTargetVF rho beta (reflect2 (γ 0))) u := by
      convert hasDerivAt_reflect2_rev (c := (k : ℝ) * T) (t := u)
        (by rw [hu_eq, sub_self]; exact hγ_deriv 0 le_rfl) using 1
      rw [hu_eq, sub_self]
    have hev :
        periodicFold γ T₁ =ᶠ[𝓝[Set.Iic u] u] fun s => reflect2 (γ ((k : ℝ) * T - s)) := by
      filter_upwards [Ioc_mem_nhdsLE (by linarith : u - T₁ < u)] with s hs
      rcases eq_or_lt_of_le hs.2 with hsu | hsu
      · dsimp [periodicFold]
        rw [hsu, hfl_u]
        have hsub0 : u - (2 * T₁) * (k : ℝ) = 0 := by rw [hu_eq]; ring
        simp only [hsub0, hT₁.le, ↓reduceIte]
        rw [show (k : ℝ) * T - u = 0 by rw [hu_eq]; ring, hγ0, reflect2_self_eq]
      · have hs_prev : s ∈ Set.Ico (((k - 1 : ℤ) : ℝ) * T) ((k : ℝ) * T) := by
          push_cast
          exact ⟨by linarith [hs.1, hu_eq, show T = 2 * T₁ from rfl], by linarith [hu_eq]⟩
        have hfl : ⌊s / (2 * T₁)⌋ = k - 1 := floor_div_eq_of_Ico (s := s) (k := k - 1) hT_pos
          (by simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using hs_prev)
        have hnot : ¬ (s - (2 * T₁) * ((k - 1 : ℤ) : ℝ) ≤ T₁) := by
          push_cast
          linarith [hs.1, hu_eq, show T = 2 * T₁ from rfl]
        dsimp [periodicFold]
        rw [hfl]
        simp only [hnot, ↓reduceIte]
        congr 2; push_cast; dsimp [T]; ring
    have hg' := hg.hasDerivWithinAt.congr_of_eventuallyEq hev (by
      rw [hXu, hu_eq, sub_self, hγ0, reflect2_self_eq])
    convert hg' using 1
    rw [hXu, hγ0, reflect2_self_eq]
  have hunion := hleft.union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma hasDerivAt_periodicFold_half {rho beta : ℝ → ℝ} {γ : ℝ → StateVec 2}
    {x_R T₁ u : ℝ} (hT₁ : 0 < T₁) (hγT₁ : γ T₁ = statePt2 x_R 0)
    (hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (hu_eq : u = (⌊u / (2 * T₁)⌋ : ℝ) * (2 * T₁) + T₁) :
    HasDerivAt (periodicFold γ T₁)
      (conservativeTargetVF rho beta (periodicFold γ T₁ u)) u := by
  let T := 2 * T₁
  let k : ℤ := ⌊u / T⌋
  have hT_pos : 0 < T := by positivity
  have hfl_u : ⌊u / T⌋ = k := rfl
  have hXu : periodicFold γ T₁ u = statePt2 x_R 0 := by
    dsimp [periodicFold]
    rw [hfl_u]
    have hsub : u - (2 * T₁) * (k : ℝ) = T₁ := by rw [hu_eq]; ring
    simp only [hsub, le_rfl, ↓reduceIte, hγT₁]
  have hleft : HasDerivWithinAt (periodicFold γ T₁)
      (conservativeTargetVF rho beta (periodicFold γ T₁ u)) (Set.Iic u) u := by
    have hg : HasDerivAt (fun s => γ (s - (k : ℝ) * T))
        (conservativeTargetVF rho beta (γ T₁)) u :=
      hasDerivAt_shift (by
        rw [show u - (k : ℝ) * T = T₁ by rw [hu_eq]; dsimp [k, T]; ring]
        exact hγ_deriv T₁ hT₁.le)
    have hev : periodicFold γ T₁ =ᶠ[𝓝[Set.Iic u] u] fun s => γ (s - (k : ℝ) * T) := by
      filter_upwards [Ioc_mem_nhdsLE (by linarith : u - T₁ < u)] with s hs
      have hfl : ⌊s / (2 * T₁)⌋ = k := floor_div_eq_of_Ico (s := s) (k := k) hT_pos
        ⟨by linarith [hs.1, hu_eq], by linarith [hs.2, hu_eq, show T = 2 * T₁ from rfl]⟩
      have hsr : s - (2 * T₁) * (k : ℝ) ≤ T₁ := by
        linarith [hs.2, hu_eq, show T = 2 * T₁ from rfl]
      dsimp [periodicFold]
      rw [hfl]
      simp only [hsr, ↓reduceIte]
      congr 1; dsimp [T]; ring
    have hsub_u : u - (k : ℝ) * T = T₁ := by rw [hu_eq]; dsimp [k, T]; ring
    have hg' := hg.hasDerivWithinAt.congr_of_eventuallyEq hev (by rw [hXu, hsub_u, hγT₁])
    convert hg' using 1
    rw [hXu, hγT₁]
  have hright : HasDerivWithinAt (periodicFold γ T₁)
      (conservativeTargetVF rho beta (periodicFold γ T₁ u)) (Set.Ici u) u := by
    have hdiff : ((k : ℝ) + 1) * T - u = T₁ := by
      rw [hu_eq]; linarith [show T = 2 * T₁ from rfl]
    have hg : HasDerivAt (fun s => reflect2 (γ (((k : ℝ) + 1) * T - s)))
        (conservativeTargetVF rho beta (reflect2 (γ T₁))) u := by
      convert hasDerivAt_reflect2_rev (c := ((k : ℝ) + 1) * T) (t := u)
        (by rw [hdiff]; exact hγ_deriv T₁ hT₁.le) using 1
      rw [hdiff]
    have hev : periodicFold γ T₁ =ᶠ[𝓝[Set.Ici u] u]
        fun s => reflect2 (γ (((k : ℝ) + 1) * T - s)) := by
      filter_upwards [Ico_mem_nhdsGE (by linarith : u < u + T₁)] with s hs
      have hfl : ⌊s / (2 * T₁)⌋ = k := floor_div_eq_of_Ico (s := s) (k := k) hT_pos
        ⟨by linarith [hs.1, hu_eq], by linarith [hs.2, hu_eq, show T = 2 * T₁ from rfl]⟩
      dsimp [periodicFold]
      rw [hfl]
      rcases eq_or_lt_of_le hs.1 with hus | hus
      · have hsub : s - (2 * T₁) * (k : ℝ) = T₁ := by rw [← hus, hu_eq]; ring
        simp only [hsub, le_rfl, ↓reduceIte]
        rw [← hus, hdiff, hγT₁, reflect2_self_eq]
      · have hnot : ¬ (s - (2 * T₁) * (k : ℝ) ≤ T₁) := by
          linarith [hus, hu_eq, show T = 2 * T₁ from rfl]
        simp only [hnot, ↓reduceIte]
        congr 2; dsimp [T]; ring
    have hg' := hg.hasDerivWithinAt.congr_of_eventuallyEq hev (by
      rw [hXu, hdiff, hγT₁, reflect2_self_eq])
    convert hg' using 1
    rw [hXu, hγT₁, reflect2_self_eq]
  have hunion := hleft.union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma hasDerivAt_periodicFold {rho beta : ℝ → ℝ} {γ : ℝ → StateVec 2}
    {x_L x_R T₁ : ℝ} (hT₁ : 0 < T₁)
    (hγ0 : γ 0 = statePt2 x_L 0) (hγT₁ : γ T₁ = statePt2 x_R 0)
    (hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (u : ℝ) :
    HasDerivAt (periodicFold γ T₁)
      (conservativeTargetVF rho beta (periodicFold γ T₁ u)) u := by
  let T := 2 * T₁
  let k : ℤ := ⌊u / T⌋
  have hT_pos : 0 < T := by positivity
  have hk_le : (k : ℝ) * T ≤ u := floor_div_mul_le u T hT_pos
  have hu_lt : u < ((k : ℝ) + 1) * T := lt_floor_add_one_mul u T hT_pos
  let r := u - (k : ℝ) * T
  have hr_ge : 0 ≤ r := by dsimp [r]; linarith
  have hr_lt : r < T := by dsimp [r]; linarith
  by_cases hr0 : r = 0
  · exact hasDerivAt_periodicFold_zero hT₁ hγ0 hγ_deriv (by dsimp [r] at hr0; linarith)
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_ge (Ne.symm hr0)
    by_cases hr_lt_T1 : r < T₁
    · have hg : HasDerivAt (fun s => γ (s - (k : ℝ) * T))
          (conservativeTargetVF rho beta (γ r)) u :=
        hasDerivAt_shift (hγ_deriv r hr_ge)
      have hu_in : u ∈ Set.Ioo ((k : ℝ) * T) ((k : ℝ) * T + T₁) :=
        ⟨by dsimp [r] at hr_pos; linarith, by dsimp [r] at hr_lt_T1; linarith⟩
      have hev : periodicFold γ T₁ =ᶠ[𝓝 u] fun s => γ (s - (k : ℝ) * T) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu_in] with s hs
        have hfl : ⌊s / (2 * T₁)⌋ = k := floor_div_eq_of_Ico (s := s) (k := k) hT_pos
          ⟨hs.1.le, by linarith [hs.2, show T = 2 * T₁ from rfl]⟩
        have hsr : s - (2 * T₁) * (k : ℝ) ≤ T₁ := by
          linarith [hs.2, show T = 2 * T₁ from rfl]
        dsimp [periodicFold]
        rw [hfl]
        simp only [hsr, ↓reduceIte]
        congr 1; dsimp [T]; ring
      have hXu : periodicFold γ T₁ u = γ r := by
        dsimp [periodicFold]
        change (if u - (2 * T₁) * (k : ℝ) ≤ T₁ then γ (u - (2 * T₁) * (k : ℝ)) else _) = γ r
        have hsr : u - (2 * T₁) * (k : ℝ) ≤ T₁ := by
          dsimp [r] at hr_lt_T1; linarith [show T = 2 * T₁ from rfl]
        simp only [hsr, ↓reduceIte]
        congr 1; dsimp [r, T]; ring
      rw [hXu]
      exact hg.congr_of_eventuallyEq hev
    · by_cases hr_eq_T1 : r = T₁
      · exact hasDerivAt_periodicFold_half hT₁ hγT₁ hγ_deriv (by dsimp [r] at hr_eq_T1; linarith)
      · have hr_gt_T1 : T₁ < r := lt_of_le_of_ne (not_lt.mp hr_lt_T1) (Ne.symm hr_eq_T1)
        have hs_eq : ((k : ℝ) + 1) * T - u = T - r := by dsimp [r]; ring
        have hg : HasDerivAt (fun s => reflect2 (γ (((k : ℝ) + 1) * T - s)))
            (conservativeTargetVF rho beta (reflect2 (γ (T - r)))) u := by
          convert hasDerivAt_reflect2_rev (c := ((k : ℝ) + 1) * T) (t := u)
            (by rw [hs_eq]; exact hγ_deriv (T - r) (by linarith)) using 1
          rw [hs_eq]
        have hu_in : u ∈ Set.Ioo ((k : ℝ) * T + T₁) (((k : ℝ) + 1) * T) :=
          ⟨by dsimp [r] at hr_gt_T1; linarith, hu_lt⟩
        have hev : periodicFold γ T₁ =ᶠ[𝓝 u]
            fun s => reflect2 (γ (((k : ℝ) + 1) * T - s)) := by
          filter_upwards [isOpen_Ioo.mem_nhds hu_in] with s hs
          have hfl : ⌊s / (2 * T₁)⌋ = k :=
            floor_div_eq_of_Ico (s := s) (k := k) hT_pos ⟨by linarith [hs.1], hs.2⟩
          have hnot : ¬ (s - 2 * T₁ * (k : ℝ) ≤ T₁) := by
            linarith [hs.1, show T = 2 * T₁ from rfl]
          dsimp [periodicFold]
          rw [hfl]
          simp only [hnot, ↓reduceIte]
          congr 2; dsimp [T]; ring
        have hXu : periodicFold γ T₁ u = reflect2 (γ (T - r)) := by
          dsimp [periodicFold]
          change (if u - (2 * T₁) * (k : ℝ) ≤ T₁ then γ (u - (2 * T₁) * (k : ℝ)) else _) = _
          have hnot : ¬ (u - (2 * T₁) * (k : ℝ) ≤ T₁) := by
            dsimp [r] at hr_gt_T1; linarith [show T = 2 * T₁ from rfl]
          simp only [hnot, ↓reduceIte]
          congr 2; dsimp [r, T]; ring
        rw [hXu]
        exact hg.congr_of_eventuallyEq hev

private lemma forward_energy_constant {m U rho beta : ℝ → ℝ} {dom : Set ℝ} {γ : ℝ → StateVec 2}
    {c : ℝ} (hm_deriv : ∀ x ∈ dom, HasDerivAt m (-2 * beta x * m x) x)
    (hU_deriv : ∀ x ∈ dom, HasDerivAt U (-rho x * m x) x)
    (hγ_sol : ∀ t ≥ 0, γ t 0 ∈ dom ∧ HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (hH0 : targetHamiltonianVal m U (γ 0 0) (γ 0 1) = c) (t : ℝ) (ht : 0 ≤ t) :
    targetHamiltonianVal m U (γ t 0) (γ t 1) = c := by
  have hderiv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun r => targetHamiltonianVal m U (γ r 0) (γ r 1)) 0 (Set.Ici s) s := by
    intro s hs
    have hd := (hγ_sol s hs.1).2
    rw [hasDerivAt_stateVec_iff] at hd
    have hdom := (hγ_sol s hs.1).1
    exact (conservative_1dof_energy_const_within (S := Set.univ) (hm_deriv _ hdom) (hU_deriv _ hdom)
      (by simpa only [conservativeTargetVF_apply_0] using (hd 0).hasDerivWithinAt)
      (by simpa only [conservativeTargetVF_apply_1] using (hd 1).hasDerivWithinAt)).mono
      (Set.subset_univ _)
  have hcont : ContinuousOn (fun r => targetHamiltonianVal m U (γ r 0) (γ r 1)) (Set.Icc 0 t) := by
    intro s hs
    have hd := (hγ_sol s hs.1).2
    rw [hasDerivAt_stateVec_iff] at hd
    have hdom := (hγ_sol s hs.1).1
    have hcw := (conservative_1dof_energy_const_within (S := Set.univ)
      (hm_deriv _ hdom) (hU_deriv _ hdom)
      (by simpa only [conservativeTargetVF_apply_0] using (hd 0).hasDerivWithinAt)
      (by simpa only [conservativeTargetVF_apply_1] using (hd 1).hasDerivWithinAt))
    exact hcw.continuousWithinAt.mono (Set.subset_univ _)
  have hconst := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht, le_rfl⟩
  rw [hH0] at hconst
  exact hconst

private lemma limit_eq_right_turning_absurd {dom : Set ℝ} {m U rho beta : ℝ → ℝ}
    {m₀ x_R c : ℝ} (hdom_open : IsOpen dom) (hxR_dom : x_R ∈ dom) (hm₀_pos : 0 < m₀)
    (hU_cont : ContinuousAt U x_R)
    (hρ_c1 : ContDiffOn ℝ 1 rho dom) (hβ_c1 : ContDiffOn ℝ 1 beta dom)
    (hUxR : U x_R = c) (hrho_R : rho x_R < 0)
    {γ : ℝ → StateVec 2}
    (hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (hγ_H : ∀ t ≥ 0, targetHamiltonianVal m U (γ t 0) (γ t 1) = c)
    (hm_le : ∀ t ≥ 0, m₀ ≤ m (γ t 0))
    (hvel_pos : ∀ t > 0, 0 < γ t 1)
    (hL_tend : Tendsto (fun t => γ t 0) atTop (𝓝 x_R)) : False := by
  have hU_tend : Tendsto (fun t => U (γ t 0)) atTop (𝓝 (U x_R)) :=
    hU_cont.tendsto.comp hL_tend
  have hv_sq_tend : Tendsto (fun t => (1 / 2) * m (γ t 0) * (γ t 1) ^ 2) atTop (𝓝 0) := by
    have h1 : ∀ᶠ t in atTop, (1 / 2) * m (γ t 0) * (γ t 1) ^ 2 = c - U (γ t 0) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have := hγ_H t ht
      rw [targetHamiltonianVal_def] at this
      linarith
    have h2 : Tendsto (fun t => c - U (γ t 0)) atTop (𝓝 (c - U x_R)) :=
      tendsto_const_nhds.sub hU_tend
    rw [hUxR, sub_self] at h2
    exact h2.congr' (h1.mono fun _ h => h.symm)
  have hv_abs_tend : Tendsto (fun t => γ t 1) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun t => (γ t 1) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using hv_sq_tend.const_mul (2 / m₀))
        (Eventually.of_forall fun _ => sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 : (1 / 2) * m₀ * (γ t 1) ^ 2 ≤ (1 / 2) * m (γ t 0) * (γ t 1) ^ 2 := by
        nlinarith [hm_le t ht, sq_nonneg (γ t 1)]
      calc
        (γ t 1) ^ 2 = (2 / m₀) * ((1 / 2) * m₀ * (γ t 1) ^ 2) := by
          field_simp [hm₀_pos.ne']
        _ ≤ (2 / m₀) * ((1 / 2) * m (γ t 0) * (γ t 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    rw [tendsto_zero_iff_norm_tendsto_zero] at hsqrt ⊢
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  have hderiv_tend :
      Tendsto (fun t => rho (γ t 0) + beta (γ t 0) * (γ t 1) ^ 2) atTop (𝓝 (rho x_R)) := by
    have hρ_cont : ContinuousAt rho x_R :=
      hρ_c1.continuousOn.continuousAt (hdom_open.mem_nhds hxR_dom)
    have hβ_cont : ContinuousAt beta x_R :=
      hβ_c1.continuousOn.continuousAt (hdom_open.mem_nhds hxR_dom)
    simpa using (hρ_cont.tendsto.comp hL_tend).add
      ((hβ_cont.tendsto.comp hL_tend).mul (hv_abs_tend.pow 2))
  have hev_neg : ∀ᶠ t in atTop,
      rho (γ t 0) + beta (γ t 0) * (γ t 1) ^ 2 ≤ rho x_R / 2 :=
    ((tendsto_order.1 hderiv_tend).2 (rho x_R / 2) (by linarith)).mono fun _ h => h.le
  obtain ⟨T_neg, hT_neg⟩ := eventually_atTop.mp hev_neg
  set T_start := max T_neg 1
  have hT_start_pos : 0 < T_start := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let T_bad := T_start + (-2 * γ T_start 1 / rho x_R) + 1
  have hT_bad_gt : T_start < T_bad := by
    have h1 : 0 ≤ -2 * γ T_start 1 / rho x_R :=
      div_nonneg_of_nonpos (by linarith [(hvel_pos T_start hT_start_pos).le]) hrho_R.le
    dsimp [T_bad]; linarith
  obtain ⟨ξ_mvt, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s => γ s 1)
    (fun s => rho (γ s 0) + beta (γ s 0) * (γ s 1) ^ 2) hT_bad_gt
    (fun s hs => (hasDerivAt_stateVec_iff.mp
      (hγ_deriv s (hT_start_pos.le.trans hs.1)) 1).continuousAt.continuousWithinAt)
    (fun s hs => by
      simpa [conservativeTargetVF_apply_1] using hasDerivAt_stateVec_iff.mp
        (hγ_deriv s (hT_start_pos.le.trans hs.1.le)) 1)
  have hslope_le : (γ T_bad 1 - γ T_start 1) / (T_bad - T_start) ≤ rho x_R / 2 := by
    rw [← hξ_eq]
    exact hT_neg ξ_mvt ((le_max_left _ _).trans hξ_mem.1.le)
  have hdiff_le : γ T_bad 1 - γ T_start 1 ≤ (rho x_R / 2) * (T_bad - T_start) := by
    rwa [div_le_iff₀ (sub_pos.mpr hT_bad_gt)] at hslope_le
  have h2 : (rho x_R / 2) * (T_bad - T_start) = -γ T_start 1 + rho x_R / 2 := by
    have h1 : (rho x_R / 2) * (-2 * γ T_start 1 / rho x_R) = -γ T_start 1 := by
      field_simp [hrho_R.ne]
    rw [show T_bad - T_start = (-2 * γ T_start 1 / rho x_R) + 1 by dsimp [T_bad]; ring,
      mul_add, h1, mul_one]
  linarith [hvel_pos T_bad (hT_start_pos.trans hT_bad_gt)]

private lemma limit_lt_right_turning_absurd {m U rho beta : ℝ → ℝ}
    {m_max L x_R c : ℝ} (hm_max_pos : 0 < m_max)
    (hU_cont : ContinuousAt U L) (hUL_lt : U L < c)
    {γ : ℝ → StateVec 2}
    (hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (hγ_H : ∀ t ≥ 0, targetHamiltonianVal m U (γ t 0) (γ t 1) = c)
    (hγ_x_le : ∀ t ≥ 0, γ t 0 ≤ x_R) (hm_le_max : ∀ t ≥ 0, m (γ t 0) ≤ m_max)
    (hvel_pos : ∀ t > 0, 0 < γ t 1)
    (hL_tend : Tendsto (fun t => γ t 0) atTop (𝓝 L)) : False := by
  have hev_U : ∀ᶠ t in atTop, U (γ t 0) ≤ (c + U L) / 2 :=
    ((tendsto_order.1 (hU_cont.tendsto.comp hL_tend)).2 ((c + U L) / 2)
      (by linarith)).mono fun _ h => h.le
  obtain ⟨T_u, hT_u⟩ := eventually_atTop.mp hev_U
  set δ_v := Real.sqrt ((c - U L) / m_max)
  have hδv_pos : 0 < δ_v := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hUL_lt) hm_max_pos)
  have hv_ge : ∀ t ≥ max T_u 1, δ_v ≤ γ t 1 := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans zero_le_one ((le_max_right _ _).trans ht)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
    have hUt := hT_u t ((le_max_left _ _).trans ht)
    have hHt := hγ_H t ht0
    rw [targetHamiltonianVal_def] at hHt
    have hkin_ge : (c - U L) / 2 ≤ (1 / 2) * m (γ t 0) * (γ t 1) ^ 2 := by linarith
    have hkin_le : (1 / 2) * m (γ t 0) * (γ t 1) ^ 2 ≤ (1 / 2) * m_max * (γ t 1) ^ 2 := by
      nlinarith [hm_le_max t ht0, sq_nonneg (γ t 1)]
    have hsq_ge : (c - U L) / m_max ≤ (γ t 1) ^ 2 := by
      rw [div_le_iff₀ hm_max_pos]; linarith
    have h1 := Real.sqrt_le_sqrt hsq_ge
    rwa [Real.sqrt_sq (hvel_pos t ht_pos).le] at h1
  set T_a := max T_u 1
  have hTa_pos : 0 < T_a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set T_b := T_a + (x_R - γ T_a 0 + 1) / δ_v
  have hTa_lt_Tb : T_a < T_b := by
    have : 0 < (x_R - γ T_a 0 + 1) / δ_v :=
      div_pos (by linarith [hγ_x_le T_a hTa_pos.le]) hδv_pos
    dsimp [T_b]; linarith
  obtain ⟨ξ_mvt, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s => γ s 0)
    (fun s => γ s 1) hTa_lt_Tb
    (fun s hs => (hasDerivAt_stateVec_iff.mp
      (hγ_deriv s (hTa_pos.le.trans hs.1)) 0).continuousAt.continuousWithinAt)
    (fun s hs => by
      simpa using hasDerivAt_stateVec_iff.mp
        (hγ_deriv s (hTa_pos.le.trans hs.1.le)) 0)
  have hslope_ge : δ_v ≤ (γ T_b 0 - γ T_a 0) / (T_b - T_a) := by
    rw [← hξ_eq]
    exact hv_ge ξ_mvt hξ_mem.1.le
  have hdiff_ge : δ_v * (T_b - T_a) ≤ γ T_b 0 - γ T_a 0 := by
    rwa [le_div_iff₀ (sub_pos.mpr hTa_lt_Tb)] at hslope_ge
  have hprod : δ_v * (T_b - T_a) = x_R - γ T_a 0 + 1 := by
    rw [show T_b - T_a = (x_R - γ T_a 0 + 1) / δ_v by dsimp [T_b]; ring]
    field_simp [hδv_pos.ne']
  linarith [hγ_x_le T_b (hTa_pos.trans hTa_lt_Tb).le]

private lemma exists_turning_time {dom : Set ℝ} {m U rho beta : ℝ → ℝ}
    {m₀ m_max x_L x_R c : ℝ} (hdom_open : IsOpen dom)
    (hxR_dom : x_R ∈ dom) (hm₀_pos : 0 < m₀) (hm_max_pos : 0 < m_max)
    (hU_deriv : ∀ x ∈ dom, HasDerivAt U (-rho x * m x) x)
    (hρ_c1 : ContDiffOn ℝ 1 rho dom) (hβ_c1 : ContDiffOn ℝ 1 beta dom)
    (hIcc_sub : Set.Icc x_L x_R ⊆ dom) (hUxR : U x_R = c) (hU_lt : ∀ x ∈ Set.Ioo x_L x_R, U x < c)
    (hrho_L : 0 < rho x_L) (hrho_R : rho x_R < 0)
    {γ : ℝ → StateVec 2} (hγ0 : γ 0 = statePt2 x_L 0)
    (hγ_x : ∀ t ≥ 0, γ t 0 ∈ Set.Icc x_L x_R)
    (hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (hγ_H : ∀ t ≥ 0, targetHamiltonianVal m U (γ t 0) (γ t 1) = c)
    (hm_le : ∀ t ≥ 0, m₀ ≤ m (γ t 0)) (hm_le_max : ∀ t ≥ 0, m (γ t 0) ≤ m_max) :
    ∃ T₁ > 0, γ T₁ = statePt2 x_R 0 ∧ (∀ t ∈ Set.Ioo 0 T₁, 0 < γ t 1) ∧
      StrictMonoOn (fun s => γ s 0) (Set.Icc 0 T₁) := by
  have hd_γ0 : HasDerivAt (fun s => γ s 1) (rho x_L) 0 := by
    have hd := hasDerivAt_stateVec_iff.mp (hγ_deriv 0 le_rfl) 1
    simpa [hγ0] using hd
  obtain ⟨δ, hδ_pos, hδ_pos_vel⟩ := positive_right_start (by simp [hγ0]) hd_γ0 hrho_L
  let S : Set ℝ := {t : ℝ | 0 < t ∧ γ t 1 ≤ 0}
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hvel_pos : ∀ t > 0, 0 < γ t 1 := fun t ht => by
      by_contra hle; push Not at hle
      exact (Set.eq_empty_iff_forall_notMem.mp hS_empty t) ⟨ht, hle⟩
    have hpos_mono : StrictMonoOn (fun t => γ t 0) (Set.Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => γ t 1) (convex_Ici 0) ?_ ?_ ?_
      · exact fun t ht =>
          (hasDerivAt_stateVec_iff.mp (hγ_deriv t ht) 0).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        simpa [conservativeTargetVF_apply_0] using
          (hasDerivAt_stateVec_iff.mp (hγ_deriv t ht.le) 0).hasDerivWithinAt
      · intro t ht; rw [interior_Ici] at ht
        simpa using hvel_pos t ht
    let L := ⨆ t : {t : ℝ // 0 ≤ t}, γ t.1 0
    have hmono_sub : Monotone (fun t : {t : ℝ // 0 ≤ t} => γ t.1 0) := fun a b hab => by
      rcases eq_or_lt_of_le (Subtype.coe_le_coe.mpr hab) with heq | hlt
      · rw [Subtype.ext heq]
      · exact (hpos_mono a.2 b.2 hlt).le
    have hbdd_sub : BddAbove (Set.range (fun t : {t : ℝ // 0 ≤ t} => γ t.1 0)) :=
      ⟨x_R, by rintro _ ⟨t, rfl⟩; exact (hγ_x t.1 t.2).2⟩
    have hL_tend : Tendsto (fun t => γ t 0) atTop (𝓝 L) := by
      have h1 := tendsto_atTop_ciSup hmono_sub hbdd_sub
      rw [Metric.tendsto_atTop] at h1 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h1 ε hε
      exact ⟨N.1, fun t ht => hN ⟨t, N.2.trans ht⟩ ht⟩
    have hL_ge : x_L < L := by
      have hx1_lt : x_L < γ 1 0 := by
        have := hpos_mono (le_rfl : (0 : ℝ) ≤ 0) zero_le_one zero_lt_one
        simpa [hγ0] using this
      exact lt_of_lt_of_le hx1_lt (le_ciSup hbdd_sub ⟨1, zero_le_one⟩)
    have hL_le : L ≤ x_R := ciSup_le fun t => (hγ_x t.1 t.2).2
    rcases eq_or_lt_of_le hL_le with hL_eq | hL_lt
    · exact limit_eq_right_turning_absurd hdom_open hxR_dom hm₀_pos
        (hU_deriv x_R hxR_dom).continuousAt hρ_c1 hβ_c1 hUxR hrho_R hγ_deriv hγ_H hm_le
        hvel_pos (hL_eq ▸ hL_tend)
    · have hL_dom : L ∈ dom := hIcc_sub ⟨hL_ge.le, hL_lt.le⟩
      exact limit_lt_right_turning_absurd hm_max_pos (hU_deriv L hL_dom).continuousAt
        (hU_lt L ⟨hL_ge, hL_lt⟩) hγ_deriv hγ_H (fun t ht => (hγ_x t ht).2) hm_le_max
        hvel_pos hL_tend
  have hS_bdd : BddBelow S := ⟨δ, fun t ht => by
    by_contra hlt; push Not at hlt
    linarith [hδ_pos_vel t ⟨ht.1, hlt⟩, ht.2]⟩
  set T₁ := sInf S
  have hT₁_ge : δ ≤ T₁ := le_csInf hS_ne fun t ht => by
    by_contra hlt; push Not at hlt
    linarith [hδ_pos_vel t ⟨ht.1, hlt⟩, ht.2]
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le hδ_pos hT₁_ge
  have hγ_vel_pos_Ioo : ∀ t ∈ Set.Ioo 0 T₁, 0 < γ t 1 := fun t ht => by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (csInf_le hS_bdd ⟨ht.1, hle⟩) ht.2
  have hγ_T₁_vel : γ T₁ 1 = 0 := by
    apply le_antisymm
    · have hcont_at : ContinuousAt (fun s => γ s 1) T₁ :=
        (hasDerivAt_stateVec_iff.mp (hγ_deriv T₁ hT₁_pos.le) 1).continuousAt
      by_contra hpos; push Not at hpos
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_at (γ T₁ 1 / 2) (half_pos hpos)
      obtain ⟨t_hit, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : T₁ < T₁ + η)
      have h1 := hη (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd ht_mem))]
        exact sub_lt_iff_lt_add'.mpr ht_lt)
      rw [Real.dist_eq, abs_lt] at h1
      linarith [ht_mem.2]
    · have hcont_at : ContinuousAt (fun s => γ s 1) T₁ :=
        (hasDerivAt_stateVec_iff.mp (hγ_deriv T₁ hT₁_pos.le) 1).continuousAt
      by_contra hneg; push Not at hneg
      obtain ⟨η, hη_pos, hη⟩ :=
        Metric.continuousAt_iff.mp hcont_at (-(γ T₁ 1) / 2) (by linarith)
      let t_mid := max (T₁ / 2) (T₁ - η / 2)
      have ht_mem : t_mid ∈ Set.Ioo 0 T₁ := ⟨by positivity, max_lt (by linarith) (by linarith)⟩
      have ht_dist : dist t_mid T₁ < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_mem.2)]
        have : T₁ - η / 2 ≤ t_mid := le_max_right _ _
        linarith
      have h1 := hη ht_dist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [hγ_vel_pos_Ioo t_mid ht_mem]
  have hpos_mono_Icc : StrictMonoOn (fun s => γ s 0) (Set.Icc 0 T₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s => γ s 1) (convex_Icc 0 T₁) ?_ ?_ ?_
    · exact fun s hs =>
        (hasDerivAt_stateVec_iff.mp (hγ_deriv s hs.1) 0).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      simpa [conservativeTargetVF_apply_0] using
        (hasDerivAt_stateVec_iff.mp (hγ_deriv s hs.1.le) 0).hasDerivWithinAt
    · intro s hs; rw [interior_Icc] at hs
      simpa using hγ_vel_pos_Ioo s hs
  have hγ_T₁_x : γ T₁ 0 = x_R := by
    have hgt : x_L < γ T₁ 0 := by
      have := hpos_mono_Icc ⟨le_rfl, hT₁_pos.le⟩ ⟨hT₁_pos.le, le_rfl⟩ hT₁_pos
      simpa [hγ0] using this
    rcases eq_or_lt_of_le (hγ_x T₁ hT₁_pos.le).2 with heq | hlt
    · exact heq
    · have hH := hγ_H T₁ hT₁_pos.le
      rw [targetHamiltonianVal_def, hγ_T₁_vel] at hH
      linarith [hU_lt (γ T₁ 0) ⟨hgt, hlt⟩]
  have hγT₁ : γ T₁ = statePt2 x_R 0 := by
    ext i; fin_cases i <;> simp [hγ_T₁_x, hγ_T₁_vel]
  exact ⟨T₁, hT₁_pos, hγT₁, hγ_vel_pos_Ioo, hpos_mono_Icc⟩

private lemma periodicFold_through {m U rho beta : ℝ → ℝ}
    {x_L x_R T₁ c : ℝ} (hT₁_pos : 0 < T₁) (hm_pos : ∀ x ∈ Set.Icc x_L x_R, 0 < m x)
    {γ : ℝ → StateVec 2} (hγ0 : γ 0 = statePt2 x_L 0) (hγT₁ : γ T₁ = statePt2 x_R 0)
    (hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (conservativeTargetVF rho beta (γ t)) t)
    (hγ_H : ∀ t ≥ 0, targetHamiltonianVal m U (γ t 0) (γ t 1) = c)
    (hγ_vel : ∀ t ∈ Set.Ioo 0 T₁, 0 < γ t 1)
    (ξ₀ : StateVec 2) (hξ₀_in : ξ₀ 0 ∈ Set.Icc x_L x_R)
    (hξ₀_H : targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1) = c) :
    ∃ t₀ ∈ Set.Icc 0 (2 * T₁), periodicFold γ T₁ t₀ = ξ₀ := by
  have hcont_pos : ContinuousOn (fun s => γ s 0) (Set.Icc 0 T₁) := fun s hs =>
    (hasDerivAt_stateVec_iff.mp (hγ_deriv s hs.1) 0).continuousAt.continuousWithinAt
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hT₁_pos.le hcont_pos (by
    rw [show γ 0 0 = x_L by simp [hγ0], show γ T₁ 0 = x_R by simp [hγT₁]]; exact hξ₀_in)
  dsimp only at hs_eq
  have hvel_sq : (γ s 1) ^ 2 = (ξ₀ 1) ^ 2 := by
    have hs_H := hγ_H s hs_mem.1
    rw [targetHamiltonianVal_def, hs_eq] at hs_H
    rw [targetHamiltonianVal_def] at hξ₀_H
    have hdiff : ((1 / 2) * m (ξ₀ 0)) * ((γ s 1) ^ 2 - (ξ₀ 1) ^ 2) = 0 := by linarith
    have hnz : (1 / 2) * m (ξ₀ 0) ≠ 0 := by have := hm_pos (ξ₀ 0) hξ₀_in; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)
  have hs_vel_nonneg : 0 ≤ γ s 1 := by
    rcases eq_or_lt_of_le hs_mem.1 with hs_eq0 | hs_pos
    · rw [← hs_eq0, hγ0]; simp
    · rcases eq_or_lt_of_le hs_mem.2 with hs_eq1 | hs_lt
      · rw [hs_eq1, hγT₁]; simp
      · exact (hγ_vel s ⟨hs_pos, hs_lt⟩).le
  rcases le_total 0 (ξ₀ 1) with hξ1_nonneg | hξ1_nonpos
  · have hs1 : γ s 1 = ξ₀ 1 := by
      have h1 := congrArg Real.sqrt hvel_sq
      rwa [Real.sqrt_sq hs_vel_nonneg, Real.sqrt_sq hξ1_nonneg] at h1
    refine ⟨s, ⟨hs_mem.1, hs_mem.2.trans (by linarith)⟩, ?_⟩
    rw [periodicFold_eq_of_Icc hT₁_pos hs_mem.1 hs_mem.2]
    ext i; fin_cases i <;> simp [hs_eq, hs1]
  · have hs1 : -γ s 1 = ξ₀ 1 := by
      have h1 := congrArg Real.sqrt hvel_sq
      rw [Real.sqrt_sq hs_vel_nonneg, Real.sqrt_sq_eq_abs, abs_of_nonpos hξ1_nonpos] at h1
      linarith
    rcases eq_or_lt_of_le hs_mem.2 with hs_eq1 | hs_lt
    · refine ⟨T₁, ⟨hT₁_pos.le, by linarith⟩, ?_⟩
      rw [periodicFold_eq_of_Icc hT₁_pos hT₁_pos.le le_rfl, hγT₁]
      have hzero : ξ₀ 1 = 0 := by
        have hgt : γ s 1 = 0 := by rw [hs_eq1, hγT₁]; simp
        linarith
      ext i; fin_cases i <;>
        simp [show x_R = ξ₀ 0 by simpa [hs_eq1, hγT₁] using hs_eq, hzero]
    · rcases eq_or_lt_of_le hs_mem.1 with hs_eq0 | hs_pos
      · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
        rw [periodicFold_eq_of_Icc hT₁_pos le_rfl hT₁_pos.le, hγ0]
        have hzero : ξ₀ 1 = 0 := by
          have h0 : γ s 1 = 0 := by rw [← hs_eq0, hγ0]; simp
          linarith
        ext i; fin_cases i <;>
          simp [show x_L = ξ₀ 0 by simpa [← hs_eq0, hγ0] using hs_eq, hzero]
      · refine ⟨2 * T₁ - s, ⟨by linarith, by linarith⟩, ?_⟩
        rw [periodicFold_eq_reflect_of_Ioo hT₁_pos ⟨hs_pos, hs_lt⟩]
        ext i; fin_cases i <;> simp [hs_eq, hs1]

/-- Constructive periodic orbit at energy level `c ∈ (U(ξ₁*), min (U(a_min)) (U(b_min)))` for the
1-DOF conservative mechanical target system `\eqref{tsys}` (`ξ̇₁ = ξ₂`, `ξ̇₂ = ρ(ξ₁) + β(ξ₁) ξ₂²`):
returns a periodic trajectory `X : ℝ → StateVec 2` of period `T > 0` lying on `{ℋ = c}` with
`X(t)₁ ∈ (a_min, b_min)` for all `t`, passing through every point on the well level set. -/
theorem conservative_1dof_periodic_orbit_at_level {dom : Set ℝ} {m U rho beta : ℝ → ℝ}
    {a_min ξ₁_star b_min c : ℝ}
    (hdom_open : IsOpen dom) (hIcc : Set.Icc a_min b_min ⊆ dom)
    (ha_lt : a_min < ξ₁_star) (hb_lt : ξ₁_star < b_min)
    (hm_pos : ∀ x ∈ dom, 0 < m x)
    (hm_deriv : ∀ x ∈ dom, HasDerivAt m (-2 * beta x * m x) x)
    (hU_deriv : ∀ x ∈ dom, HasDerivAt U (-rho x * m x) x)
    (hρ_c1 : ContDiffOn ℝ 1 rho dom) (hβ_c1 : ContDiffOn ℝ 1 beta dom)
    (hU_neg : ∀ x ∈ Set.Ioo a_min ξ₁_star, -rho x * m x < 0)
    (hU_pos : ∀ x ∈ Set.Ioo ξ₁_star b_min, 0 < -rho x * m x)
    (hc : c ∈ Set.Ioo (U ξ₁_star) (min (U a_min) (U b_min))) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ),
      IsNonTrivialPeriodicOrbit (conservativeTargetVF rho beta) X T ∧
      (∀ t : ℝ, X t 0 ∈ Set.Ioo a_min b_min) ∧
      (∀ t : ℝ, HasDerivAt X (conservativeTargetVF rho beta (X t)) t) ∧
      (∀ t : ℝ, X (t + T) = X t) ∧
      (∀ t : ℝ, targetHamiltonianVal m U (X t 0) (X t 1) = c) ∧
      (∀ ξ₀ : StateVec 2, ξ₀ 0 ∈ Set.Icc a_min b_min →
        targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1) = c →
        ∃ t₀ ∈ Set.Icc 0 T, X t₀ = ξ₀) := by
  obtain ⟨x_L, x_R, hxL_mem, hxR_mem, hxL_eq, hxR_eq, hU_lt, hU_sub, hU_min⟩ :=
    potential_well_turning_points hIcc ha_lt hb_lt hU_deriv hU_neg hU_pos hc
  have hm_cont : ContinuousOn m (Set.Icc a_min b_min) := fun x hx =>
    (hm_deriv x (hIcc hx)).continuousAt.continuousWithinAt
  have hne_Icc : (Set.Icc a_min b_min).Nonempty := ⟨ξ₁_star, ha_lt.le, hb_lt.le⟩
  obtain ⟨x_m_min, hxm_mem, hxm_isMin⟩ := isCompact_Icc.exists_isMinOn hne_Icc hm_cont
  obtain ⟨x_m_max, hxmM_mem, hxmM_isMax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hm_cont
  let m₀ := m x_m_min
  let m_max := m x_m_max
  have hm₀_pos : 0 < m₀ := hm_pos x_m_min (hIcc hxm_mem)
  have hm_max_pos : 0 < m_max := hm_pos x_m_max (hIcc hxmM_mem)
  let V_max := Real.sqrt (2 / m₀) * Real.sqrt (c - U ξ₁_star)
  let U_open : Set (StateVec 2) := {ξ | ξ 0 ∈ Set.Ioo a_min b_min}
  have hU_open : IsOpen U_open :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hU_sub_dom : U_open ⊆ {ξ : StateVec 2 | ξ 0 ∈ dom} := fun _ h => hIcc ⟨h.1.le, h.2.le⟩
  let K : Set (StateVec 2) := {ξ | ξ 0 ∈ Set.Icc x_L x_R ∧ |ξ 1| ≤ V_max}
  have hK_compact : IsCompact K := by
    have hK_closed : IsClosed K :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_ball 0]
      refine ⟨|x_L| + |x_R| + V_max + 1, fun ξ hξ => ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have h0 : |ξ 0| ≤ |x_L| + |x_R| := by
        rcases le_or_gt 0 (ξ 0) with h | h
        · rw [abs_of_nonneg h]; linarith [hξ.1.2, le_abs_self x_R, abs_nonneg x_L]
        · rw [abs_of_neg h]; linarith [hξ.1.1, neg_le_abs x_L, abs_nonneg x_R]
      exact (norm_stateVec2_le ξ).trans_lt (by linarith [h0, hξ.2])
    exact Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_sub_U : K ⊆ U_open := fun ξ hξ =>
    ⟨lt_of_lt_of_le hxL_mem.1 hξ.1.1, lt_of_le_of_lt hξ.1.2 hxR_mem.2⟩
  let x₀ := statePt2 x_L 0
  have hx₀_U : x₀ ∈ U_open := by
    simp only [U_open, Set.mem_ofPred_eq, x₀, statePt2_apply_0]
    exact ⟨hxL_mem.1, hxL_mem.2.trans hb_lt⟩
  have hH_x₀ : targetHamiltonianVal m U (x₀ 0) (x₀ 1) = c := by
    rw [targetHamiltonianVal_def]
    simp [x₀, hxL_eq]
  have htrap : ∀ (T : ℝ) (γ : ℝ → StateVec 2), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Set.Ico 0 T,
        γ t ∈ U_open ∧ HasDerivWithinAt γ (conservativeTargetVF rho beta (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ_sol
    have hH_eq : ∀ t ∈ Set.Ico 0 T, targetHamiltonianVal m U (γ t 0) (γ t 1) = c := by
      intro t ht
      have hcont : ContinuousOn (fun r => targetHamiltonianVal m U (γ r 0) (γ r 1))
          (Set.Icc 0 t) := fun s hs => by
        have hst : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hd := (hγ_sol s hst).2.mono (fun _ (hy : _ ∈ Set.Icc 0 t) => hy.1)
        rw [hasDerivWithinAt_stateVec_iff] at hd
        have hdom := hU_sub_dom (hγ_sol s hst).1
        exact (conservative_1dof_energy_const_within (S := Set.Icc 0 t)
          (hm_deriv _ hdom) (hU_deriv _ hdom)
          (by simpa [conservativeTargetVF_apply_0] using hd 0)
          (by simpa [conservativeTargetVF_apply_1] using hd 1)).continuousWithinAt
      have hderiv : ∀ s ∈ Set.Ico 0 t,
          HasDerivWithinAt (fun r => targetHamiltonianVal m U (γ r 0) (γ r 1)) 0
            (Set.Ici s) s := fun s hs => by
        have hst : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hd := (hγ_sol s hst).2.mono (Set.Ici_subset_Ici.mpr hs.1)
        rw [hasDerivWithinAt_stateVec_iff] at hd
        have hdom := hU_sub_dom (hγ_sol s hst).1
        exact conservative_1dof_energy_const_within (hm_deriv _ hdom) (hU_deriv _ hdom)
          (by simpa [conservativeTargetVF_apply_0] using hd 0)
          (by simpa [conservativeTargetVF_apply_1] using hd 1)
      have hconst := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht.1, le_rfl⟩
      rw [hγ0, hH_x₀] at hconst
      exact hconst
    intro t ht
    have ht_Icc : γ t 0 ∈ Set.Icc a_min b_min := ⟨(hγ_sol t ht).1.1.le, (hγ_sol t ht).1.2.le⟩
    have hm_t_pos : 0 < m (γ t 0) := hm_pos _ (hIcc ht_Icc)
    have hHt := hH_eq t ht
    have hUt_le : U (γ t 0) ≤ c := by
      have hkin : 0 ≤ (1 / 2) * m (γ t 0) * (γ t 1) ^ 2 := by positivity
      rw [targetHamiltonianVal_def] at hHt; linarith
    have hx_in := hU_sub _ ht_Icc hUt_le
    obtain ⟨_, _, hv_le⟩ := conservative_1dof_energy_shifted_bounds hm₀_pos (hxm_isMin ht_Icc)
      (hU_min _ hx_in)
    rw [hHt] at hv_le
    exact ⟨hx_in, hv_le⟩
  obtain ⟨γ, hγ0, hγ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    hU_open ((contDiffOn_conservativeTargetVF hρ_c1 hβ_c1).mono hU_sub_dom)
    hx₀_U hK_compact hK_sub_U htrap
  have hγ_H : ∀ t ≥ 0, targetHamiltonianVal m U (γ t 0) (γ t 1) = c :=
    forward_energy_constant hm_deriv hU_deriv
      (fun t ht => ⟨hU_sub_dom (hγ_sol t ht).1, (hγ_sol t ht).2.2⟩) (by rw [hγ0]; exact hH_x₀)
  have hrho_L : 0 < rho x_L := by
    have hmL := hm_pos x_L (hIcc ⟨hxL_mem.1.le, hxL_mem.2.le.trans hb_lt.le⟩)
    nlinarith [hU_neg x_L hxL_mem]
  have hrho_R : rho x_R < 0 := by
    have hmR := hm_pos x_R (hIcc ⟨ha_lt.le.trans hxR_mem.1.le, hxR_mem.2.le⟩)
    nlinarith [hU_pos x_R hxR_mem]
  have hIcc_LR : Set.Icc x_L x_R ⊆ dom := fun x hx =>
    hIcc ⟨hxL_mem.1.le.trans hx.1, hx.2.trans hxR_mem.2.le⟩
  obtain ⟨T₁, hT₁_pos, hγT₁, hγ_vel, _⟩ := exists_turning_time hdom_open
    (hIcc ⟨ha_lt.le.trans hxR_mem.1.le, hxR_mem.2.le⟩) hm₀_pos hm_max_pos hU_deriv hρ_c1 hβ_c1
    hIcc_LR hxR_eq hU_lt hrho_L hrho_R hγ0 (fun t ht => (hγ_sol t ht).2.1.1)
    (fun t ht => (hγ_sol t ht).2.2) hγ_H
    (fun t ht => hxm_isMin ⟨(hγ_sol t ht).1.1.le, (hγ_sol t ht).1.2.le⟩)
    (fun t ht => hxmM_isMax ⟨(hγ_sol t ht).1.1.le, (hγ_sol t ht).1.2.le⟩)
  let T := 2 * T₁
  let X := periodicFold γ T₁
  have hT_pos : 0 < T := by positivity
  have hX_per : ∀ t : ℝ, X (t + T) = X t := fun t => by
    have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT_pos.ne']
    dsimp [X, periodicFold]; rw [hdiv, Int.floor_add_one]; push_cast
    rw [show (t + T) - T * (↑⌊t / T⌋ + 1) = t - T * ↑⌊t / T⌋ by ring]
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (conservativeTargetVF rho beta (X t)) t :=
    hasDerivAt_periodicFold hT₁_pos (by rw [hγ0]) hγT₁ (fun s hs => (hγ_sol s hs).2.2)
  have hX_0 : X 0 = statePt2 x_L 0 := by
    dsimp [X, periodicFold]
    simp only [zero_div, Int.floor_zero, Int.cast_zero, mul_zero, sub_zero, hT₁_pos.le,
      ↓reduceIte, hγ0, x₀]
  have hX_T1 : X T₁ = statePt2 x_R 0 := by
    have hdiv : T₁ / T = 1 / 2 := by dsimp [T]; field_simp [hT₁_pos.ne']
    have hfl : ⌊T₁ / T⌋ = 0 := by rw [hdiv]; norm_num
    dsimp [X, periodicFold]; change (if T₁ - T * ↑⌊T₁ / T⌋ ≤ T₁ then _ else _) = _
    rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, le_rfl, ↓reduceIte, hγT₁]
  have hmod_bounds : ∀ t : ℝ, 0 ≤ t - (2 * T₁) * ↑⌊t / (2 * T₁)⌋ ∧
      t - (2 * T₁) * ↑⌊t / (2 * T₁)⌋ < 2 * T₁ := fun t =>
    ⟨by linarith [floor_div_mul_le t (2 * T₁) (by positivity)],
     by linarith [lt_floor_add_one_mul t (2 * T₁) (by positivity)]⟩
  have hX_in_U : ∀ t : ℝ, X t 0 ∈ Set.Ioo a_min b_min := fun t => by
    obtain ⟨hge, hlt⟩ := hmod_bounds t
    set r := t - (2 * T₁) * ↑⌊t / (2 * T₁)⌋
    have hsub_ge : 0 ≤ 2 * T₁ - r := by linarith
    dsimp [X, periodicFold]
    change (if r ≤ T₁ then γ r else reflect2 (γ (2 * T₁ - r))) 0 ∈ Set.Ioo a_min b_min
    split_ifs with hr
    · exact (hγ_sol r hge).1
    · rw [reflect2_apply_0]
      exact (hγ_sol (2 * T₁ - r) hsub_ge).1
  have hX_H : ∀ t : ℝ, targetHamiltonianVal m U (X t 0) (X t 1) = c := fun t => by
    obtain ⟨hge, hlt⟩ := hmod_bounds t
    set r := t - (2 * T₁) * ↑⌊t / (2 * T₁)⌋
    have hsub_ge : 0 ≤ 2 * T₁ - r := by linarith
    dsimp [X, periodicFold]
    change targetHamiltonianVal m U ((if r ≤ T₁ then γ r else reflect2 (γ (2 * T₁ - r))) 0)
      ((if r ≤ T₁ then γ r else reflect2 (γ (2 * T₁ - r))) 1) = c
    split_ifs with hr
    · exact hγ_H r hge
    · have hH := hγ_H (2 * T₁ - r) hsub_ge
      rw [targetHamiltonianVal_def] at hH ⊢
      simpa only [reflect2_apply_0, reflect2_apply_1, neg_sq] using hH
  have hX_nontriv : IsNonTrivialPeriodicOrbit (conservativeTargetVF rho beta) X T := by
    rw [isNonTrivialPeriodicOrbit_iff, isTrajectoryOf_iff]
    refine ⟨hT_pos, ⟨0, T₁, le_rfl, hT₁_pos.le, fun heq => ?_⟩, fun t _ => hX_deriv t,
      fun t _ => hX_per t⟩
    have h0 := congrArg (fun w : StateVec 2 => w 0) heq
    rw [hX_0, hX_T1, statePt2_apply_0, statePt2_apply_0] at h0
    linarith [hxL_mem.2, hxR_mem.1]
  refine ⟨X, T, hX_nontriv, hX_in_U, hX_deriv, hX_per, hX_H, ?_⟩
  intro ξ₀ hξ₀_Icc hξ₀_H
  have hU_le : U (ξ₀ 0) ≤ c := by
    have hm_t := hm_pos (ξ₀ 0) (hIcc hξ₀_Icc)
    have hkin : 0 ≤ (1 / 2) * m (ξ₀ 0) * (ξ₀ 1) ^ 2 := by positivity
    rw [targetHamiltonianVal_def] at hξ₀_H; linarith
  exact periodicFold_through hT₁_pos (fun x hx => hm_pos x (hIcc_LR hx))
    (by rw [hγ0]) hγT₁ (fun s hs => (hγ_sol s hs).2.2) hγ_H hγ_vel ξ₀
    (hU_sub _ hξ₀_Icc hU_le) hξ₀_H

/-- Constructive periodic orbit passing through any initial point `ξ₀` in the well level set
`ξ₀₁ ∈ [a_min, b_min]`, `ℋ(ξ₀) ∈ (U(ξ₁*), min (U(a_min)) (U(b_min)))`. -/
theorem conservative_1dof_periodic_orbit_through {dom : Set ℝ} {m U rho beta : ℝ → ℝ}
    {a_min ξ₁_star b_min : ℝ}
    (hdom_open : IsOpen dom) (hIcc : Set.Icc a_min b_min ⊆ dom)
    (ha_lt : a_min < ξ₁_star) (hb_lt : ξ₁_star < b_min)
    (hm_pos : ∀ x ∈ dom, 0 < m x)
    (hm_deriv : ∀ x ∈ dom, HasDerivAt m (-2 * beta x * m x) x)
    (hU_deriv : ∀ x ∈ dom, HasDerivAt U (-rho x * m x) x)
    (hρ_c1 : ContDiffOn ℝ 1 rho dom) (hβ_c1 : ContDiffOn ℝ 1 beta dom)
    (hU_neg : ∀ x ∈ Set.Ioo a_min ξ₁_star, -rho x * m x < 0)
    (hU_pos : ∀ x ∈ Set.Ioo ξ₁_star b_min, 0 < -rho x * m x)
    {ξ₀ : StateVec 2} (hξ₀_Icc : ξ₀ 0 ∈ Set.Icc a_min b_min)
    (hc : targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1) ∈
      Set.Ioo (U ξ₁_star) (min (U a_min) (U b_min))) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ),
      X 0 = ξ₀ ∧
      IsNonTrivialPeriodicOrbit (conservativeTargetVF rho beta) X T ∧
      (∀ t : ℝ, X t 0 ∈ Set.Ioo a_min b_min) ∧
      (∀ t : ℝ, HasDerivAt X (conservativeTargetVF rho beta (X t)) t) ∧
      (∀ t : ℝ, X (t + T) = X t) ∧
      (∀ t : ℝ, targetHamiltonianVal m U (X t 0) (X t 1) =
        targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1)) := by
  obtain ⟨X₀, T, hper, hU, hd, hTper, hH, hthrough⟩ :=
    conservative_1dof_periodic_orbit_at_level hdom_open hIcc ha_lt hb_lt hm_pos hm_deriv
      hU_deriv hρ_c1 hβ_c1 hU_neg hU_pos hc
  obtain ⟨t₀, -, ht₀⟩ := hthrough ξ₀ hξ₀_Icc rfl
  let X : ℝ → StateVec 2 := fun t => X₀ (t + t₀)
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (conservativeTargetVF rho beta (X t)) t := fun t => by
    have htr : HasDerivAt (fun r => r + t₀) 1 t := (hasDerivAt_id t).add_const t₀
    have hs := (hd (t + t₀)).scomp t htr
    rw [one_smul] at hs
    exact hs
  have hX_Tper : ∀ t : ℝ, X (t + T) = X t := fun t => by
    dsimp [X]
    rw [show t + T + t₀ = (t + t₀) + T by ring]
    exact hTper _
  have hX₀_nper : ∀ (k : ℕ) (t : ℝ), X₀ (t + (k : ℝ) * T) = X₀ t := fun k t => by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show t + ((k : ℝ) + 1) * T = (t + (k : ℝ) * T) + T by ring, hTper, ih]
  rw [isNonTrivialPeriodicOrbit_iff] at hper
  rcases hper with ⟨hT_pos, ⟨t₁, t₂, _, _, hne⟩, -, -⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge ((t₀ - t₁) / T)
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge ((t₀ - t₂) / T)
  have hs₁_nonneg : 0 ≤ t₁ + (k₁ : ℝ) * T - t₀ := by
    have := mul_le_mul_of_nonneg_right hk₁ hT_pos.le
    rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
  have hs₂_nonneg : 0 ≤ t₂ + (k₂ : ℝ) * T - t₀ := by
    have := mul_le_mul_of_nonneg_right hk₂ hT_pos.le
    rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
  have hne_X : X (t₁ + (k₁ : ℝ) * T - t₀) ≠ X (t₂ + (k₂ : ℝ) * T - t₀) := by
    dsimp [X]
    rw [show t₁ + (k₁ : ℝ) * T - t₀ + t₀ = t₁ + (k₁ : ℝ) * T by ring,
      show t₂ + (k₂ : ℝ) * T - t₀ + t₀ = t₂ + (k₂ : ℝ) * T by ring, hX₀_nper, hX₀_nper]
    exact hne
  refine ⟨X, T, by simpa [X] using ht₀, ?_, fun t => hU (t + t₀), hX_deriv, hX_Tper,
    fun t => hH (t + t₀)⟩
  rw [isNonTrivialPeriodicOrbit_iff, isTrajectoryOf_iff]
  exact ⟨hT_pos, ⟨_, _, hs₁_nonneg, hs₂_nonneg, hne_X⟩, fun t _ => hX_deriv t,
    fun t _ => hX_Tper t⟩

end PeriodicOrbitConstruction

end Papers.arxiv_2109_06724
