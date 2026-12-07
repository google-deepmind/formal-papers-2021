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

public import Papers.arxiv_2112_11029.Homeomorphism
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Preview of Minimax, Equioscillation, and Intertwining Applications

This module formalizes Section 10 (*Preview of further applications*, `sec:preview`) of Bálint
Farkas, Béla Nagy, and Szilárd Gy. Révész, *A homeomorphism theorem for sums of translates*
(`arXiv:2112.11029v3`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on the canonical carriers and homeomorphism theorems from `Kernel.lean`,
`Defs.lean`, `BasicProps.lean`, `LipschitzDeriv.lean`, and `Homeomorphism.lean`.

## Main declarations

* `Papers.arxiv_2112_11029.IsStrictConcaveKernel.isStrictMonotoneKernel_of_isMonotoneKernel`,
  `Papers.arxiv_2112_11029.intertwining_theorem`: Theorem 10.3 (`thm:Intertwining`),
  for proportional singular strictly concave monotone kernels `K_i = ν_i K` and an upper
  semicontinuous `n`-field function `J`, coordinatewise majorization `m_j(x) ≤ m_j(y)` on
  `regularitySet K_vec J` forces `x = y`.
* `Papers.arxiv_2112_11029.chebyshev_intertwining`: Corollary 10.4 (`cor:Chebyshev`),
  intertwining of subinterval maxima for the classical Chebyshev polynomial setup on `[0, 1]`.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:preview`
  (`thm:Intertwining`, `cor:Chebyshev`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology MeasureTheory
open scoped NNReal

/-! ### Theorem 10.3 (`thm:Intertwining`): Strict monotonicity and the Intertwining Theorem -/

/-- A strictly concave monotone kernel function `K` is strictly monotone (`IsStrictMonotoneKernel`):
strictly decreasing on `(-1, 0)` and strictly increasing on `(0, 1)`. -/
theorem IsStrictConcaveKernel.isStrictMonotoneKernel_of_isMonotoneKernel {K : ℝ → ℝ}
    (hsc : IsStrictConcaveKernel K) (hm : IsMonotoneKernel K) : IsStrictMonotoneKernel K := by
  obtain ⟨hker, hanti, hmono⟩ := (isMonotoneKernel_iff K).mp hm
  refine (isStrictMonotoneKernel_iff K).mpr ⟨hker, ?_, ?_⟩
  · intro x hx y hy hxy
    have hle : K y ≤ K x := hanti hx hy hxy.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      let z : ℝ := (x - 1) / 2
      have hz_def : z = (x - 1) / 2 := rfl
      have hz : z ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hxz : z < x := by linarith [hx.1]
      have hKz : K x ≤ K z := hanti hz hx hxz.le
      let θ : ℝ := (y - x) / (y - z)
      have hpos : 0 < y - z := by linarith
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hxy) hpos
      have hθ1 : 0 < 1 - θ := by
        rw [one_sub_div hpos.ne']
        exact div_pos (by linarith) hpos
      have hx_comb : (1 - θ) • y + θ • z = x := by
        simp only [smul_eq_mul, θ]
        field_simp [hpos.ne']
        ring
      have hstrict := hsc.strictConcaveOn_Ioo_neg.2 hy hz (by linarith) hθ1 hθ0 (by ring)
      rw [hx_comb, heq] at hstrict
      simp only [smul_eq_mul] at hstrict
      have hcomb_le : (1 - θ) * K x + θ * K x ≤ (1 - θ) * K x + θ * K z := by
        nlinarith [hKz, hθ0]
      linarith
  · intro x hx y hy hxy
    have hle : K x ≤ K y := hmono hx hy hxy.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      let z : ℝ := (y + 1) / 2
      have hz_def : z = (y + 1) / 2 := rfl
      have hz : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hyz : y < z := by linarith [hy.2]
      have hKz : K y ≤ K z := hmono hy hz hyz.le
      let θ : ℝ := (y - x) / (z - x)
      have hpos : 0 < z - x := by linarith
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hxy) hpos
      have hθ1 : 0 < 1 - θ := by
        rw [one_sub_div hpos.ne']
        exact div_pos (by linarith) hpos
      have hy_comb : (1 - θ) • x + θ • z = y := by
        simp only [smul_eq_mul, θ]
        field_simp [hpos.ne']
        ring
      have hstrict := hsc.strictConcaveOn_Ioo_pos.2 hx hz (by linarith) hθ1 hθ0 (by ring)
      rw [hy_comb, ← heq] at hstrict
      simp only [smul_eq_mul] at hstrict
      have hcomb_le : (1 - θ) * K x + θ * K x ≤ (1 - θ) * K x + θ * K z := by
        nlinarith [hKz, hθ0, heq]
      linarith

private lemma isKernelFunction_const_mul {K : ℝ → ℝ} (hK : IsKernelFunction K) {c : ℝ}
    (hc : 0 ≤ c) : IsKernelFunction (fun s ↦ c * K s) := by
  obtain ⟨hneg, hpos, L, hLr, hLl⟩ := (isKernelFunction_iff K).mp hK
  refine (isKernelFunction_iff _).mpr ⟨hneg.smul hc, hpos.smul hc, ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · refine ⟨0, ?_, ?_⟩ <;> simp
  · refine ⟨(c : EReal) * L, ?_, ?_⟩
    · have hmul : Filter.Tendsto (fun s ↦ ((c : EReal) * (K s : EReal))) (𝓝[>] 0)
          (𝓝 ((c : EReal) * L)) :=
        EReal.Tendsto.const_mul hLr (Or.inl (EReal.coe_ne_bot c))
          (Or.inl (EReal.coe_ne_top c))
      refine hmul.congr fun s ↦ ?_
      rw [← EReal.coe_mul]
    · have hmul : Filter.Tendsto (fun s ↦ ((c : EReal) * (K s : EReal))) (𝓝[<] 0)
          (𝓝 ((c : EReal) * L)) :=
        EReal.Tendsto.const_mul hLl (Or.inl (EReal.coe_ne_bot c))
          (Or.inl (EReal.coe_ne_top c))
      refine hmul.congr fun s ↦ ?_
      rw [← EReal.coe_mul]

private lemma isSingularKernel_const_mul {K : ℝ → ℝ} (hK : IsSingularKernel K) {c : ℝ}
    (hc : 0 < c) : IsSingularKernel (fun s ↦ c * K s) := by
  obtain ⟨hker, hrt, hlt⟩ := isSingularKernel_iff_tendsto_atBot.mp hK
  exact isSingularKernel_iff_tendsto_atBot.mpr
    ⟨isKernelFunction_const_mul hker hc.le, (Filter.tendsto_const_mul_atBot_of_pos hc).mpr hrt,
      (Filter.tendsto_const_mul_atBot_of_pos hc).mpr hlt⟩

private lemma isStrictMonotoneKernel_const_mul {K : ℝ → ℝ} (hK : IsStrictMonotoneKernel K)
    {c : ℝ} (hc : 0 < c) : IsStrictMonotoneKernel (fun s ↦ c * K s) := by
  obtain ⟨hker, hanti, hmono⟩ := (isStrictMonotoneKernel_iff K).mp hK
  exact (isStrictMonotoneKernel_iff _).mpr ⟨isKernelFunction_const_mul hker hc.le,
    fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hanti hx hy hxy) hc,
    fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hmono hx hy hxy) hc⟩

private lemma rightDeriv_pos_of_strictMono_strictConcave {K : ℝ → ℝ}
    (hsc : IsStrictConcaveKernel K) (hsm : IsStrictMonotoneKernel K) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < rightDeriv K s := by
  have hsm' := (isStrictMonotoneKernel_iff K).mp hsm
  let u : ℝ := (s + 1) / 2
  have hu_def : u = (s + 1) / 2 := rfl
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsu : s < u := by linarith [hs.2]
  have hsl : 0 < slope K s u := by
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr (hsm'.2.2 hs hu hsu)) (sub_pos.mpr hsu)
  exact hsl.trans (slope_lt_rightDeriv_of_strictConcaveOn hsc.strictConcaveOn_Ioo_pos hs hu hsu)

private lemma leftDeriv_neg_of_strictMono_strictConcave {K : ℝ → ℝ}
    (hsc : IsStrictConcaveKernel K) (hsm : IsStrictMonotoneKernel K) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) : leftDeriv K s < 0 := by
  have hsm' := (isStrictMonotoneKernel_iff K).mp hsm
  let u : ℝ := (s - 1) / 2
  have hu_def : u = (s - 1) / 2 := rfl
  have hu : u ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hus : u < s := by linarith [hs.1]
  have hsl : slope K u s < 0 := by
    rw [slope_def_field]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hsm'.2.1 hu hs hus)) (sub_pos.mpr hus)
  exact (leftDeriv_lt_slope_of_strictConcaveOn hsc.strictConcaveOn_Ioo_neg hu hs hus).trans hsl

private lemma relIntIcc_sub_Ioo_of_openSimplex {n : ℕ} {z : Fin n → ℝ} (hz : z ∈ openSimplex n)
    (j : Fin (n + 1)) (r : Fin n) {t : ℝ} (ht : t ∈ relIntIcc (nodeInterval z j)) :
    (r.1 < j.1 → t - z r ∈ Set.Ioo (0 : ℝ) 1) ∧
      (j.1 ≤ r.1 → t - z r ∈ Set.Ioo (-1 : ℝ) 0) := by
  obtain ⟨hz_Ioo, hz_sm⟩ := mem_openSimplex_iff.mp hz
  have hzc := openSimplex_subset_closedSimplex n hz
  have ht01 := nodeInterval_subset_Icc hzc j (relIntIcc_subset _ ht)
  rw [relIntIcc_nodeInterval_eq hz j, Set.mem_ofPred_eq] at ht
  refine ⟨fun hrj ↦ ?_, fun hjr ↦ ?_⟩
  · let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
    have h1 := ht.2.1
    rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
      extNode_succ_castSucc] at h1
    have hle_r : z r ≤ z i₀ := hz_sm.monotone (Fin.mk_le_mk.mpr (by omega))
    exact ⟨by linarith [h1 (hz_Ioo i₀).1], by linarith [(hz_Ioo r).1, ht01.2]⟩
  · let i₁ : Fin n := ⟨j.1, by omega⟩
    have h2 := ht.2.2
    rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]),
      extNode_succ_castSucc] at h2
    have hle_r : z i₁ ≤ z r := hz_sm.monotone (Fin.mk_le_mk.mpr hjr)
    exact ⟨by linarith [(hz_Ioo r).2, ht01.1], by linarith [h2 (hz_Ioo i₁).2]⟩

private lemma abel_sum_contradiction {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ)
    (hu_ne : u ≠ 0) (μ : Fin (n + 1) → Fin n → ℝ)
    (hpos : ∀ j : Fin (n + 1), ∀ r : Fin n, r.1 < j.1 → 0 < μ j r)
    (hneg : ∀ j : Fin (n + 1), ∀ r : Fin n, j.1 ≤ r.1 → μ j r < 0)
    (hinc_pos : ∀ j : Fin (n + 1), ∀ r₁ r₂ : Fin n, r₁ < r₂ → r₂.1 < j.1 → μ j r₁ < μ j r₂)
    (hinc_neg : ∀ j : Fin (n + 1), ∀ r₁ r₂ : Fin n, r₁ < r₂ → j.1 ≤ r₁.1 → μ j r₁ < μ j r₂)
    (hrow : ∀ j : Fin (n + 1), 0 ≤ ∑ r : Fin n, (-u r) * μ j r) : False := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w : Fin n → ℝ := fun k ↦ -∑ r : Fin n, if k.1 ≤ r.1 then u r else 0
  have hw_eq : ∀ r : Fin n,
      -u r = w r - if h : r.1 + 1 < n then w ⟨r.1 + 1, h⟩ else 0 := by
    intro r
    dsimp only [w]
    by_cases h : r.1 + 1 < n
    · rw [dite_eq_left h, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      have hsplit : ∀ k : Fin n,
          (if r.1 ≤ k.1 then u k else 0) - (if r.1 + 1 ≤ k.1 then u k else 0) =
            if k = r then u r else 0 := by
        intro k
        by_cases hkr : k = r
        · subst hkr; simp
        · have hne : k.1 ≠ r.1 := fun h1 ↦ hkr (Fin.ext h1)
          by_cases hk0 : r.1 ≤ k.1 <;> by_cases hk1 : r.1 + 1 ≤ k.1 <;>
            simp [hkr, hk0, hk1]; all_goals omega
      have hsum : (∑ k : Fin n, ((if r.1 + 1 ≤ k.1 then u k else 0) -
          if r.1 ≤ k.1 then u k else 0)) = -u r := by
        rw [show (∑ k : Fin n, ((if r.1 + 1 ≤ k.1 then u k else 0) -
              if r.1 ≤ k.1 then u k else 0)) =
            -(∑ k : Fin n, ((if r.1 ≤ k.1 then u k else 0) -
              if r.1 + 1 ≤ k.1 then u k else 0)) by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
        rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_ite_eq']
        simp
      linarith
    · rw [dite_eq_right h, sub_zero]
      have hlast : r.1 = n - 1 := by omega
      have hsplit : ∀ k : Fin n, (if r.1 ≤ k.1 then u k else 0) = if k = r then u r else 0 := by
        intro k
        by_cases hkr : k = r
        · subst hkr; simp
        · have hne : k.1 ≠ r.1 := fun h1 ↦ hkr (Fin.ext h1)
          have hnot : ¬r.1 ≤ k.1 := by omega
          simp [hkr, hnot]
      rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_ite_eq']
      simp
  have hw_abel : ∀ j : Fin (n + 1),
      (∑ r : Fin n, (-u r) * μ j r) =
        w ⟨0, hn⟩ * μ j ⟨0, hn⟩ +
          ∑ k : Fin (n - 1),
            w ⟨k.1 + 1, by omega⟩ *
              (μ j ⟨k.1 + 1, by omega⟩ - μ j ⟨k.1, by omega⟩) := by
    intro j
    calc (∑ r : Fin n, (-u r) * μ j r)
        = ∑ r : Fin n, (w r - if h : r.1 + 1 < n then w ⟨r.1 + 1, h⟩ else 0) * μ j r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hw_eq r]
      _ = (∑ r : Fin n, w r * μ j r) -
            ∑ r : Fin n, (if h : r.1 + 1 < n then w ⟨r.1 + 1, h⟩ else 0) * μ j r := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ sub_mul _ _ _
      _ = w ⟨0, hn⟩ * μ j ⟨0, hn⟩ +
            ∑ k : Fin (n - 1),
              w ⟨k.1 + 1, by omega⟩ *
                (μ j ⟨k.1 + 1, by omega⟩ - μ j ⟨k.1, by omega⟩) := by
          have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
          let e : Fin ((n - 1) + 1) ≃ Fin n := Fin.castOrderIso hn_eq.symm |>.toEquiv
          have he0 : e 0 = ⟨0, hn⟩ := Fin.ext rfl
          have helast : (e (Fin.last (n - 1))).1 = n - 1 := by simp [e]
          have hesucc : ∀ k : Fin (n - 1), (e k.succ).1 = k.1 + 1 := fun k ↦ rfl
          have hecs : ∀ k : Fin (n - 1), (e k.castSucc).1 = k.1 := fun k ↦ rfl
          let f₁ : Fin n → ℝ := fun r ↦ w r * μ j r
          have hs1 : (∑ r : Fin n, f₁ r) =
              f₁ ⟨0, hn⟩ + ∑ k : Fin (n - 1), f₁ ⟨k.1 + 1, by omega⟩ := by
            rw [← Equiv.sum_comp e f₁, Fin.sum_univ_succ, he0]
            congr 1
          let f₂ : Fin n → ℝ := fun r ↦
            (if h : r.1 + 1 < n then w ⟨r.1 + 1, h⟩ else 0) * μ j r
          have hs2 : (∑ r : Fin n, f₂ r) =
              ∑ k : Fin (n - 1), w ⟨k.1 + 1, by omega⟩ * μ j ⟨k.1, by omega⟩ := by
            rw [← Equiv.sum_comp e f₂, Fin.sum_univ_castSucc]
            have hlast_zero : f₂ (e (Fin.last (n - 1))) = 0 := by
              have hnot : ¬((e (Fin.last (n - 1))).1 + 1 < n) := by omega
              dsimp only [f₂]
              rw [dite_eq_right hnot, zero_mul]
            rw [hlast_zero, add_zero]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk : (e k.castSucc).1 + 1 < n := by rw [hecs]; omega
            dsimp only [f₂]
            rw [dite_eq_left hk]
            rfl
          rw [hs1, hs2, add_sub_assoc, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f₁]; ring
  have hw_ne : ∃ k : Fin n, w k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu_ne
    ext r
    have h1 := hw_eq r
    rw [hall r] at h1
    by_cases h : r.1 + 1 < n
    · rw [dite_eq_left h, hall ⟨r.1 + 1, h⟩, sub_zero] at h1
      simpa using neg_eq_zero.mp h1
    · rw [dite_eq_right h, sub_zero] at h1
      simpa using neg_eq_zero.mp h1
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  have hk₀_le : ∀ k : Fin n, w k ≤ w k₀ := fun k ↦ by
    rw [← hk₀_max]; exact Finset.le_sup' w (Finset.mem_univ k)
  have hM_pos : 0 < w k₀ := by
    by_contra hM_nonpos
    push Not at hM_nonpos
    have hw_le0 : ∀ k : Fin n, w k ≤ 0 := fun k ↦ (hk₀_le k).trans hM_nonpos
    have hlast_row := (hw_abel (Fin.last n)).symm ▸ hrow (Fin.last n)
    have h0_pos : 0 < μ (Fin.last n) ⟨0, hn⟩ := hpos (Fin.last n) ⟨0, hn⟩ (by simp [hn])
    have hd_pos : ∀ k : Fin (n - 1),
        0 < μ (Fin.last n) ⟨k.1 + 1, by omega⟩ - μ (Fin.last n) ⟨k.1, by omega⟩ := fun k ↦
      sub_pos.mpr (hinc_pos (Fin.last n) ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)) (by simp; omega))
    have hterm_le : ∀ k : Fin (n - 1),
        w ⟨k.1 + 1, by omega⟩ *
          (μ (Fin.last n) ⟨k.1 + 1, by omega⟩ - μ (Fin.last n) ⟨k.1, by omega⟩) ≤ 0 :=
      fun k ↦ mul_nonpos_of_nonpos_of_nonneg (hw_le0 ⟨k.1 + 1, by omega⟩) (hd_pos k).le
    have hsum_le : ∑ k : Fin (n - 1),
        w ⟨k.1 + 1, by omega⟩ *
          (μ (Fin.last n) ⟨k.1 + 1, by omega⟩ - μ (Fin.last n) ⟨k.1, by omega⟩) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hterm_le k
    have hw0_nonneg : 0 ≤ w ⟨0, hn⟩ * μ (Fin.last n) ⟨0, hn⟩ := by linarith
    have hw0_zero : w ⟨0, hn⟩ = 0 := by
      nlinarith [hw_le0 ⟨0, hn⟩, h0_pos]
    have hsum_zero : ∑ k : Fin (n - 1),
        w ⟨k.1 + 1, by omega⟩ *
          (μ (Fin.last n) ⟨k.1 + 1, by omega⟩ - μ (Fin.last n) ⟨k.1, by omega⟩) = 0 := by
      have hw0_mul : w ⟨0, hn⟩ * μ (Fin.last n) ⟨0, hn⟩ = 0 := by rw [hw0_zero, zero_mul]
      linarith [hlast_row, hsum_le, hw0_mul]
    have hall_zero : ∀ k : Fin (n - 1), w ⟨k.1 + 1, by omega⟩ = 0 := by
      intro k
      have hk_eq0 : w ⟨k.1 + 1, by omega⟩ *
          (μ (Fin.last n) ⟨k.1 + 1, by omega⟩ - μ (Fin.last n) ⟨k.1, by omega⟩) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos (fun m _ ↦ hterm_le m)).mp hsum_zero k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hk_eq0).resolve_right (hd_pos k).ne'
    obtain ⟨k, hk⟩ := hw_ne
    rcases eq_or_lt_of_le (Nat.zero_le k.1) with h0 | hkpos
    · exact hk (by rw [show k = ⟨0, hn⟩ from Fin.ext h0.symm, hw0_zero])
    · exact hk (by
        rw [show k = ⟨(k.1 - 1) + 1, by omega⟩ from Fin.ext (by simp; omega)]
        exact hall_zero ⟨k.1 - 1, by omega⟩)
  let j₀ : Fin (n + 1) := k₀.castSucc
  have hrow_j₀ := (hw_abel j₀).symm ▸ hrow j₀
  have htele_sum : ∀ m : ℕ, ∀ hm : m < n,
      (∑ k : Fin m, (μ j₀ ⟨k.1 + 1, by omega⟩ - μ j₀ ⟨k.1, by omega⟩)) =
        μ j₀ ⟨m, hm⟩ - μ j₀ ⟨0, hn⟩ := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.lt_of_succ_lt hm)]
      ring
  have hsum_bound :
      w ⟨0, hn⟩ * μ j₀ ⟨0, hn⟩ +
        ∑ k : Fin (n - 1),
          w ⟨k.1 + 1, by omega⟩ * (μ j₀ ⟨k.1 + 1, by omega⟩ - μ j₀ ⟨k.1, by omega⟩) ≤
      w k₀ * μ j₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    have htele :
        w k₀ * μ j₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
          w k₀ * μ j₀ ⟨0, hn⟩ +
            ∑ k : Fin (n - 1),
              w k₀ * (μ j₀ ⟨k.1 + 1, by omega⟩ - μ j₀ ⟨k.1, by omega⟩) := by
      rw [← Finset.mul_sum, htele_sum (n - 1) (Nat.sub_lt hn zero_lt_one)]
      ring
    rw [htele]
    refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
    · by_cases hk0_pos : 0 < k₀.1
      · have hμ0_pos : 0 < μ j₀ ⟨0, hn⟩ := hpos j₀ ⟨0, hn⟩ (by simpa [j₀] using hk0_pos)
        exact mul_le_mul_of_nonneg_right (hk₀_le ⟨0, hn⟩) hμ0_pos.le
      · have hk0_eq : k₀ = ⟨0, hn⟩ := Fin.ext (by simp; omega)
        rw [hk0_eq]
    · by_cases hk_eq : k.1 + 1 = k₀.1
      · rw [show (⟨k.1 + 1, by omega⟩ : Fin n) = k₀ from Fin.ext hk_eq]
      · have hdiff_pos : 0 < μ j₀ ⟨k.1 + 1, by omega⟩ - μ j₀ ⟨k.1, by omega⟩ := by
          rcases lt_or_gt_of_ne hk_eq with hk_lt | hk_gt
          · exact sub_pos.mpr (hinc_pos j₀ ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
              (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)) (by simpa [j₀] using hk_lt))
          · exact sub_pos.mpr (hinc_neg j₀ ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
              (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)) (by simpa [j₀] using hk_gt))
        exact mul_le_mul_of_nonneg_right (hk₀_le ⟨k.1 + 1, by omega⟩) hdiff_pos.le
  have hlast_neg : μ j₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < 0 :=
    hneg j₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (by simpa [j₀] using Nat.le_sub_one_of_lt k₀.2)
  have hprod_neg : w k₀ * μ j₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < 0 :=
    mul_neg_of_pos_of_neg hM_pos hlast_neg
  linarith

/-- Theorem 10.3 (`thm:Intertwining`, Intertwining theorem): let `K : ℝ → ℝ` be a singular,
strictly concave, monotone kernel function, let `J : ℝ → EReal` be an upper semicontinuous
`n`-field function on `[0, 1]`, and let `ν i > 0` (`i = 1, ..., n`), setting `K_i = ν_i K`.
Then coordinatewise majorization `m_j(x) ≤ m_j(y)` for all `j = 0, ..., n` on
`regularitySet (fun i s ↦ ν i * K s) J` implies `x = y`. -/
theorem intertwining_theorem {n : ℕ} {K : ℝ → ℝ} (hKs : IsSingularKernel K)
    (hKsc : IsStrictConcaveKernel K) (hKm : IsMonotoneKernel K) {J : ℝ → EReal}
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    {ν : Fin n → ℝ} (hν : ∀ i : Fin n, 0 < ν i) {x y : Fin n → ℝ}
    (hx : x ∈ regularitySet (fun i s ↦ ν i * K s) J)
    (hy : y ∈ regularitySet (fun i s ↦ ν i * K s) J)
    (hmaj : ∀ j : Fin (n + 1),
      intervalMax (fun i s ↦ ν i * K s) J x j ≤
        intervalMax (fun i s ↦ ν i * K s) J y j) :
    x = y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim x y
  by_contra hne
  let K_vec : Fin n → ℝ → ℝ := fun i s ↦ ν i * K s
  have hKsm : IsStrictMonotoneKernel K := hKsc.isStrictMonotoneKernel_of_isMonotoneKernel hKm
  have hKv_sing : ∀ i, IsSingularKernel (K_vec i) :=
    fun i ↦ isSingularKernel_const_mul hKs (hν i)
  have hKv_sm : ∀ i, IsStrictMonotoneKernel (K_vec i) :=
    fun i ↦ isStrictMonotoneKernel_const_mul hKsm (hν i)
  let e : regularitySet K_vec J ≃ₜ (Fin n → ℝ) :=
    diffFunHomeomorphOfStrictMono hKv_sing hKv_sm hJ
  let L : ℝ → Fin n → ℝ := fun s ↦ (1 - s) • diffFun K_vec J x + s • diffFun K_vec J y
  have hL_cont : Continuous L :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hL_lip : ∃ C_L : ℝ≥0, LipschitzWith C_L L := by
    refine ⟨‖diffFun K_vec J y - diffFun K_vec J x‖₊, LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_⟩
    rw [dist_eq_norm, Real.dist_eq, coe_nnNorm]
    have hdiff : L s₁ - L s₂ = (s₁ - s₂) • (diffFun K_vec J y - diffFun K_vec J x) := by
      ext i; simp only [L, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm]
  obtain ⟨C_L, hC_L⟩ := hL_lip
  let γ : ℝ → Fin n → ℝ := fun s ↦ (e.symm (L (Set.projIcc (0 : ℝ) 1 zero_le_one s))).1
  have hγ_mem : ∀ s : ℝ, γ s ∈ regularitySet K_vec J := fun s ↦ (e.symm _).2
  have hγ_apply_Icc : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → diffFun K_vec J (γ s) = L s :=
    fun {s} hs ↦ by
      have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs)
      have h1 := e.apply_symm_apply (L s)
      rw [diffFunHomeomorphOfStrictMono_apply] at h1
      simpa [γ, hproj] using h1
  have hγ_zero : γ 0 = x := by
    have hL0 : L 0 = diffFun K_vec J x := by simp [L]
    have hpx : e ⟨x, hx⟩ = diffFun K_vec J x := diffFunHomeomorphOfStrictMono_apply _ _ _ _
    have hproj0 : (Set.projIcc (0 : ℝ) 1 zero_le_one (0 : ℝ) : ℝ) = 0 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
    have h := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    simpa [γ, hproj0, hL0, hpx] using h
  have hγ_one : γ 1 = y := by
    have hL1 : L 1 = diffFun K_vec J y := by simp [L]
    have hpy : e ⟨y, hy⟩ = diffFun K_vec J y := diffFunHomeomorphOfStrictMono_apply _ _ _ _
    have hproj1 : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 : ℝ) : ℝ) = 1 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
    have h := congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
    simpa [γ, hproj1, hL1, hpy] using h
  have hL_image_cpt : IsCompact (L '' Set.Icc 0 1) := isCompact_Icc.image hL_cont
  have he_symm_loc : LocallyLipschitzOn (L '' Set.Icc 0 1) e.symm :=
    (locallyLipschitz_diffFunHomeomorphOfStrictMono_symm hKv_sing hKv_sm hJ).locallyLipschitzOn
  obtain ⟨C_e, hC_e⟩ := he_symm_loc.exists_lipschitzOnWith_of_compact hL_image_cpt
  have hγ_lip : LipschitzWith (C_e * C_L) γ := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    have hm1 : L (Set.projIcc (0 : ℝ) 1 zero_le_one s₁) ∈ L '' Set.Icc 0 1 :=
      ⟨_, Subtype.prop _, rfl⟩
    have hm2 : L (Set.projIcc (0 : ℝ) 1 zero_le_one s₂) ∈ L '' Set.Icc 0 1 :=
      ⟨_, Subtype.prop _, rfl⟩
    have hd1 : dist (γ s₁) (γ s₂) ≤
        C_e * dist (L (Set.projIcc (0 : ℝ) 1 zero_le_one s₁))
          (L (Set.projIcc (0 : ℝ) 1 zero_le_one s₂)) :=
      hC_e.dist_le_mul _ hm1 _ hm2
    have hd2 := hC_L.dist_le_mul (Set.projIcc (0 : ℝ) 1 zero_le_one s₁ : ℝ)
      (Set.projIcc (0 : ℝ) 1 zero_le_one s₂ : ℝ)
    have hd3 := LipschitzWith.projIcc zero_le_one |>.dist_le_mul s₁ s₂
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq] at hd3
    calc dist (γ s₁) (γ s₂)
        ≤ C_e * (C_L * dist (Set.projIcc (0 : ℝ) 1 zero_le_one s₁ : ℝ)
            (Set.projIcc (0 : ℝ) 1 zero_le_one s₂ : ℝ)) :=
          hd1.trans (mul_le_mul_of_nonneg_left hd2 C_e.2)
      _ ≤ C_e * (C_L * dist s₁ s₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd3 C_L.2) C_e.2
      _ = ↑(C_e * C_L) * dist s₁ s₂ := by push_cast; ring
  let g : Fin (n + 1) → ℝ → ℝ := fun j s ↦ intervalMax K_vec J (γ s) j
  have hg_diff_id : ∀ j : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g j s - g 0 s =
        (1 - s) * (intervalMax K_vec J x j - intervalMax K_vec J x 0) +
          s * (intervalMax K_vec J y j - intervalMax K_vec J y 0) := by
    intro j
    induction j using Fin.induction with
    | zero => intro s _; simp
    | succ i ih =>
      intro s hs
      have hdiff_s := congrFun (hγ_apply_Icc hs) i
      simp only [diffFun_apply, L, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdiff_s
      have ih_s := ih s hs
      dsimp only [g] at ih_s ⊢
      linarith
  have hγ_reg_cpt : IsCompact (γ '' Set.Icc 0 1) :=
    isCompact_Icc.image (hγ_lip.continuous)
  have hγ_reg_sub : γ '' Set.Icc 0 1 ⊆ regularitySet K_vec J := by
    rintro _ ⟨s, _, rfl⟩; exact hγ_mem s
  have hm0_loc : LocallyLipschitzOn (γ '' Set.Icc 0 1) (fun w ↦ intervalMax K_vec J w 0) :=
    (locallyLipschitzOn_intervalMax_apply hKv_sing hJ 0).mono hγ_reg_sub
  obtain ⟨C_m0, hC_m0⟩ := hm0_loc.exists_lipschitzOnWith_of_compact hγ_reg_cpt
  have hg0_lip : LipschitzOnWith (C_m0 * (C_e * C_L)) (g 0) (Set.Icc 0 1) := by
    refine hC_m0.comp (hγ_lip.lipschitzOnWith (s := Set.Icc 0 1)) (Set.mapsTo_image γ _)
  have hg0_ac : AbsolutelyContinuousOnInterval (g 0) 0 1 := by
    refine hg0_lip.mono (by rw [Set.uIcc_of_le zero_le_one]) |>.absolutelyContinuousOnInterval
  have hftc : ∫ s in (0 : ℝ)..1, deriv (g 0) s = g 0 1 - g 0 0 :=
    hg0_ac.integral_deriv_eq_sub
  have hae_diff_γ : ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ γ s :=
    hγ_lip.locallyLipschitz.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_Ioo
  have hae_diff_g0 : ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (g 0) s :=
    (show LocallyLipschitzOn (Set.Ioo (0 : ℝ) 1) (g 0) from fun s hs ↦
      ⟨C_m0 * (C_e * C_L), Set.Ioo 0 1, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs),
        hg0_lip.mono Set.Ioo_subset_Icc_self⟩).ae_differentiableAt_of_mem isOpen_Ioo
  have hae_deriv_ge : ¬ ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 →
      ¬ (DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ (g 0) s ∧
        intervalMax K_vec J y 0 - intervalMax K_vec J x 0 ≤ deriv (g 0) s) := by
    intro hnot
    have hae_Ioc_lt : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 1)),
        deriv (g 0) s < intervalMax K_vec J y 0 - intervalMax K_vec J x 0 := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      have h1 : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) 1 → s ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_iff]
        have hsub : {s : ℝ | ¬ (s ∈ Set.Ioc (0 : ℝ) 1 → s ∈ Set.Ioo (0 : ℝ) 1)} ⊆ {1} := by
          intro s hs
          simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Ioc, Set.mem_Ioo, not_and] at hs
          exact le_antisymm hs.1.2 (not_lt.mp (hs.2 hs.1.1))
        exact measure_mono_null hsub (measure_singleton (1 : ℝ))
      filter_upwards [hae_diff_γ, hae_diff_g0, hnot, h1] with s h1 h2 h3 hs_io hs_oc
      have hs_oo := hs_io hs_oc
      by_contra hge
      exact h3 hs_oo ⟨h1 hs_oo, h2 hs_oo, not_lt.mp hge⟩
    have hae_lt : deriv (g 0) ≤ᵐ[volume.restrict (Set.Ioc 0 1)]
        fun _ ↦ intervalMax K_vec J y 0 - intervalMax K_vec J x 0 :=
      hae_Ioc_lt.mono fun _ h ↦ h.le
    have hm_lt : volume.restrict (Set.Ioc 0 1)
        {s | deriv (g 0) s < intervalMax K_vec J y 0 - intervalMax K_vec J x 0} ≠ 0 := by
      have hcompl : volume.restrict (Set.Ioc 0 1)
          {s | ¬ (deriv (g 0) s < intervalMax K_vec J y 0 - intervalMax K_vec J x 0)} = 0 :=
        ae_iff.mp hae_Ioc_lt
      intro hzero
      have huniv : volume.restrict (Set.Ioc (0 : ℝ) 1) Set.univ = 0 := by
        have hsub : (Set.univ : Set ℝ) ⊆
            {s | deriv (g 0) s < intervalMax K_vec J y 0 - intervalMax K_vec J x 0} ∪
              {s | ¬ (deriv (g 0) s < intervalMax K_vec J y 0 - intervalMax K_vec J x 0)} :=
          fun s _ ↦ em _
        exact measure_mono_null hsub (measure_union_null hzero hcompl)
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at huniv
      exact one_ne_zero huniv
    have hint_lt : (∫ s in (0 : ℝ)..1, deriv (g 0) s) <
        ∫ _ in (0 : ℝ)..1, (intervalMax K_vec J y 0 - intervalMax K_vec J x 0) :=
      intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        zero_le_one hg0_ac.intervalIntegrable_deriv intervalIntegrable_const hae_lt hm_lt
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, hftc, g, hγ_one,
      hγ_zero] at hint_lt
    exact lt_irrefl _ hint_lt
  have hex_s0 : ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ γ s₀ ∧ DifferentiableAt ℝ (g 0) s₀ ∧
        intervalMax K_vec J y 0 - intervalMax K_vec J x 0 ≤ deriv (g 0) s₀ := by
    by_contra hno
    push Not at hno
    exact hae_deriv_ge (Filter.Eventually.of_forall fun s hs ⟨h1, h2, h3⟩ ↦
      (hno s hs h1 h2).not_ge h3)
  obtain ⟨s₀, hs₀, hγ_diff, hg0_diff, hg0_deriv⟩ := hex_s0
  let z : Fin n → ℝ := γ s₀
  have hz_reg : z ∈ regularitySet K_vec J := hγ_mem s₀
  have hz_os : z ∈ openSimplex n := (mem_regularitySet_iff.mp hz_reg).1
  let v : Fin n → ℝ := deriv γ s₀
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨U_φ, V_φ, e_φ, L₁, _, hU_open, _, hzU, _, _, he_apply, _, _, hlip_φ⟩ :=
      exists_biLipschitz_homeomorph_diffFun_of_maximalRank hKv_sing hJ hz_reg
        (hasMaximalRankClarkeJacobian_diffFun (Classical.choose_spec
          (exists_pos_forall_satisfiesPM_of_strictMono hKv_sm)).1
          hKv_sing (Classical.choose_spec
          (exists_pos_forall_satisfiesPM_of_strictMono hKv_sm)).2 hJ hz_reg).2
    have hγ_tendsto : Filter.Tendsto γ (𝓝 s₀) (𝓝 z) := hγ_diff.continuousAt.tendsto
    have hcomp_deriv : HasDerivAt (fun s ↦ diffFun K_vec J (γ s)) 0 s₀ := by
      have hhas0 : HasDerivAt γ 0 s₀ := by simpa [v, hv0] using hγ_diff.hasDerivAt
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hhas0 ⊢
      have hadd : Filter.Tendsto (fun h : ℝ ↦ s₀ + h) (𝓝 (0 : ℝ)) (𝓝 s₀) := by
        have hc : Continuous (fun h : ℝ ↦ s₀ + h) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hev_U : ∀ᶠ h in 𝓝 (0 : ℝ), γ (s₀ + h) ∈ U_φ :=
        (hγ_tendsto.comp hadd).eventually (hU_open.mem_nhds hzU)
      have hbig : (fun h : ℝ ↦ diffFun K_vec J (γ (s₀ + h)) - diffFun K_vec J (γ s₀)) =O[𝓝 0]
          (fun h : ℝ ↦ γ (s₀ + h) - γ s₀) := by
        refine Asymptotics.IsBigO.of_bound (L₁ : ℝ) ?_
        filter_upwards [hev_U] with h hh
        simpa [dist_eq_norm] using hlip_φ.dist_le_mul (γ (s₀ + h)) hh (γ s₀) hzU
      simp only [smul_zero, sub_zero] at hhas0 ⊢
      exact hbig.trans_isLittleO hhas0
    have hev_L : (fun s ↦ diffFun K_vec J (γ s)) =ᶠ[𝓝 s₀] L := by
      filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
      exact hγ_apply_Icc (Set.Ioo_subset_Icc_self hs)
    have hL_deriv : HasDerivAt L (diffFun K_vec J y - diffFun K_vec J x) s₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • diffFun K_vec J x)
          ((-1 : ℝ) • diffFun K_vec J x) s₀ := by
        simpa using ((hasDerivAt_id s₀).const_sub (1 : ℝ)).smul_const (diffFun K_vec J x)
      have h2 : HasDerivAt (fun s : ℝ ↦ s • diffFun K_vec J y)
          ((1 : ℝ) • diffFun K_vec J y) s₀ := by
        simpa using (hasDerivAt_id s₀).smul_const (diffFun K_vec J y)
      convert h1.add h2 using 1
      ext i; simp; ring
    have heq_deriv := (hcomp_deriv.congr_of_eventuallyEq hev_L.symm).unique hL_deriv
    apply hne
    have hφ_eq : diffFun K_vec J x = diffFun K_vec J y := by
      ext i
      have hi := congrFun heq_deriv i
      simp only [Pi.zero_apply, Pi.sub_apply] at hi
      linarith
    have he_eq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      dsimp only [e]
      rw [diffFunHomeomorphOfStrictMono_apply, diffFunHomeomorphOfStrictMono_apply]
      exact hφ_eq
    exact congrArg Subtype.val (e.injective he_eq)
  have hgj_deriv : ∀ j : Fin (n + 1),
      HasDerivAt (g j)
        (deriv (g 0) s₀ - (intervalMax K_vec J y 0 - intervalMax K_vec J x 0) +
          (intervalMax K_vec J y j - intervalMax K_vec J x j)) s₀ := by
    intro j
    have hlin : HasDerivAt
        (fun s : ℝ ↦ (1 - s) * (intervalMax K_vec J x j - intervalMax K_vec J x 0) +
          s * (intervalMax K_vec J y j - intervalMax K_vec J y 0))
        ((intervalMax K_vec J y j - intervalMax K_vec J y 0) -
          (intervalMax K_vec J x j - intervalMax K_vec J x 0)) s₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * (intervalMax K_vec J x j -
          intervalMax K_vec J x 0))
          ((-1 : ℝ) * (intervalMax K_vec J x j - intervalMax K_vec J x 0)) s₀ :=
        ((hasDerivAt_id s₀).const_sub (1 : ℝ)).mul_const _
      have h2 : HasDerivAt (fun s : ℝ ↦ s * (intervalMax K_vec J y j - intervalMax K_vec J y 0))
          ((1 : ℝ) * (intervalMax K_vec J y j - intervalMax K_vec J y 0)) s₀ :=
        (hasDerivAt_id s₀).mul_const _
      convert h1.add h2 using 1; ring
    have hsum := hg0_diff.hasDerivAt.add hlin
    have hev : g j =ᶠ[𝓝 s₀] (fun s ↦ g 0 s +
        ((1 - s) * (intervalMax K_vec J x j - intervalMax K_vec J x 0) +
          s * (intervalMax K_vec J y j - intervalMax K_vec J y 0))) := by
      filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
      linarith [hg_diff_id j s (Set.Ioo_subset_Icc_self hs)]
    convert hsum.congr_of_eventuallyEq hev using 1; ring
  have hgj_nonneg : ∀ j : Fin (n + 1), 0 ≤ deriv (g j) s₀ := fun j ↦ by
    rw [(hgj_deriv j).deriv]
    linarith [hg0_deriv, hmaj j]
  have hz_cs := openSimplex_subset_closedSimplex n hz_os
  have hz_nb := (mem_regularitySet_iff.mp hz_reg).2
  choose t_j ht_j_mem using fun j : Fin (n + 1) ↦ zLimitSet_nonempty hKv_sing hJ hz_cs (hz_nb j)
  have ht_j_spec : ∀ j : Fin (n + 1),
      t_j j ∈ relIntIcc (nodeInterval z j) ∧
      (sumTranslates K_vec J z (t_j j) = intervalMaxEReal K_vec J z j) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, t_j j ∈ nodeInterval (γ (s₀ - ε)) j ∧
        (sumTranslates K_vec J (γ (s₀ - ε)) (t_j j)).toReal ≤ g j (s₀ - ε) ∧
        (sumTranslates K_vec J (γ (s₀ - ε)) (t_j j)).toReal -
          (sumTranslates K_vec J z (t_j j)).toReal =
            ∑ r : Fin n, ν r * (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r))) := by
    intro j
    obtain ⟨_, _, η, hη, hspec⟩ := zqSet_spec hKv_sing hJ hz_cs (hz_nb j) zero_lt_one
    have ht_zq : t_j j ∈ zqSet K_vec J z j 1 := by
      have hmem := (mem_zLimitSet_iff.mp (ht_j_mem j)) 1 zero_lt_one
      have hclosed := isClosed_zqSet_of_upperSemicontinuousOn hKv_sing hJ hJ_usc hz_cs (hz_nb j) 1
      rwa [hclosed.closure_eq] at hmem
    have hsum_eq := sumTranslates_eq_intervalMaxEReal_of_mem_zLimitSet hKv_sing hJ hJ_usc hz_cs
      (hz_nb j) (ht_j_mem j)
    have ht_rel : t_j j ∈ relIntIcc (nodeInterval z j) :=
      (hspec z hz_cs (by simp [hη.le])).1 ht_zq
    refine ⟨ht_rel, hsum_eq, ?_⟩
    have hγ_cont : Filter.Tendsto (fun ε : ℝ ↦ γ (s₀ - ε)) (𝓝[>] 0) (𝓝 z) :=
      (hγ_lip.continuous.tendsto s₀).comp
        (tendsto_nhdsWithin_of_tendsto_nhds
          (by simpa using (tendsto_const_nhds.sub tendsto_id : Filter.Tendsto (fun ε : ℝ ↦ s₀ - ε)
            (𝓝 0) (𝓝 (s₀ - 0)))))
    have hev_ball : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖γ (s₀ - ε) - z‖ ≤ η :=
      hγ_cont.eventually (Metric.closedBall_mem_nhds z hη)
    have hmem_Ioo_z : ∀ r : Fin n, t_j j - z r ∈ Set.Ioo (-1 : ℝ) 1 := fun r ↦ by
      by_cases hrj : r.1 < j.1
      · have h := (relIntIcc_sub_Ioo_of_openSimplex hz_os j r ht_rel).1 hrj
        exact ⟨by linarith [h.1], h.2⟩
      · have h := (relIntIcc_sub_Ioo_of_openSimplex hz_os j r ht_rel).2 (Nat.le_of_not_lt hrj)
        exact ⟨h.1, by linarith [h.2]⟩
    have hne_z : ∀ r : Fin n, t_j j ≠ z r :=
      fun r heq ↦ not_mem_relIntIcc_nodeInterval_node hz_os j r (heq ▸ ht_rel)
    have hJ_ne_bot : J (t_j j) ≠ ⊥ := fun hbot ↦ by
      have hge := (mem_zqSet_iff.mp ht_zq).2
      rw [sumTranslates_apply, hbot, EReal.bot_add] at hge
      exact (EReal.bot_lt_coe _).not_ge hge
    have ht01 : t_j j ∈ Set.Icc (0 : ℝ) 1 :=
      nodeInterval_subset_Icc hz_cs j (relIntIcc_subset _ ht_rel)
    have hJ_coe : ((J (t_j j)).toReal : EReal) = J (t_j j) :=
      EReal.coe_toReal (hJ.ne_top_of_mem_Icc ht01) hJ_ne_bot
    filter_upwards [hev_ball] with ε hε_ball
    have hγε_reg := hγ_mem (s₀ - ε)
    have hγε_os := (mem_regularitySet_iff.mp hγε_reg).1
    have hγε_cs := openSimplex_subset_closedSimplex n hγε_os
    have hγε_nb := (mem_regularitySet_iff.mp hγε_reg).2
    obtain ⟨hrel_ε, hnode_ε, hsep_ε, _, _, _, _⟩ := hspec (γ (s₀ - ε)) hγε_cs hε_ball
    have ht_node_ε : t_j j ∈ nodeInterval (γ (s₀ - ε)) j := hnode_ε ht_zq
    have ht_rel_ε : t_j j ∈ relIntIcc (nodeInterval (γ (s₀ - ε)) j) := hrel_ε ht_zq
    have hmem_Ioo_ε : ∀ r : Fin n, t_j j - γ (s₀ - ε) r ∈ Set.Ioo (-1 : ℝ) 1 := fun r ↦ by
      by_cases hrj : r.1 < j.1
      · have h := (relIntIcc_sub_Ioo_of_openSimplex hγε_os j r ht_rel_ε).1 hrj
        exact ⟨by linarith [h.1], h.2⟩
      · have h := (relIntIcc_sub_Ioo_of_openSimplex hγε_os j r ht_rel_ε).2 (Nat.le_of_not_lt hrj)
        exact ⟨h.1, by linarith [h.2]⟩
    have hne_ε : ∀ r : Fin n, t_j j ≠ γ (s₀ - ε) r :=
      fun r heq ↦ not_mem_relIntIcc_nodeInterval_node hγε_os j r (heq ▸ ht_rel_ε)
    have hsum_ε_eq : sumTranslates K_vec J (γ (s₀ - ε)) (t_j j) =
        (((J (t_j j)).toReal + ∑ r : Fin n, K_vec r (t_j j - γ (s₀ - ε) r) : ℝ) : EReal) := by
      rw [sumTranslates_apply, pureSumTranslates_eq_coe_of_sub_mem_Ioo hmem_Ioo_ε hne_ε]
      nth_rw 1 [← hJ_coe]
      rw [← EReal.coe_add]
    have hsum_z_eq : sumTranslates K_vec J z (t_j j) =
        (((J (t_j j)).toReal + ∑ r : Fin n, K_vec r (t_j j - z r) : ℝ) : EReal) := by
      rw [sumTranslates_apply, pureSumTranslates_eq_coe_of_sub_mem_Ioo hmem_Ioo_z hne_z]
      nth_rw 1 [← hJ_coe]
      rw [← EReal.coe_add]
    have hle_ereal : sumTranslates K_vec J (γ (s₀ - ε)) (t_j j) ≤
        intervalMaxEReal K_vec J (γ (s₀ - ε)) j := by
      rw [intervalMaxEReal_apply]
      exact le_sSup ⟨t_j j, ht_node_ε, rfl⟩
    have hle_real : (sumTranslates K_vec J (γ (s₀ - ε)) (t_j j)).toReal ≤ g j (s₀ - ε) := by
      dsimp only [g]; rw [intervalMax_apply]
      refine EReal.toReal_le_toReal hle_ereal ?_ (intervalMaxEReal_ne_top
        (fun r ↦ (hKv_sing r).isKernelFunction) hJ hγε_cs j)
      rw [hsum_ε_eq]; exact EReal.coe_ne_bot _
    refine ⟨ht_node_ε, hle_real, ?_⟩
    rw [hsum_ε_eq, hsum_z_eq, EReal.toReal_coe, EReal.toReal_coe, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [K_vec]; ring
  let μ : Fin (n + 1) → Fin n → ℝ := fun j r ↦
    if 0 ≤ v r then rightDeriv K (t_j j - z r) else leftDeriv K (t_j j - z r)
  have hrow_le : ∀ j : Fin (n + 1), deriv (g j) s₀ ≤ ∑ r : Fin n, (-(ν r * v r)) * μ j r := by
    intro j
    have ht_rel := (ht_j_spec j).1
    have hsum_z_max : (sumTranslates K_vec J z (t_j j)).toReal = g j s₀ := by
      dsimp only [g]; rw [intervalMax_apply, (ht_j_spec j).2.1]
    have hterm_tendsto : ∀ r : Fin n,
        Filter.Tendsto
          (fun ε : ℝ ↦ ν r * (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)) / (-ε))
          (𝓝[>] 0) (𝓝 ((-(ν r * v r)) * μ j r)) := by
      intro r
      have hγ_r : HasDerivAt (fun s : ℝ ↦ γ s r) (v r) s₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt.comp_hasDerivAt
          s₀ hγ_diff.hasDerivAt
      have hγ_r0 : HasDerivAt (fun s : ℝ ↦ γ s r) (v r) (s₀ - 0) := by simpa using hγ_r
      have hsub : HasDerivAt (fun ε : ℝ ↦ s₀ - ε) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub s₀
      have harg_deriv : HasDerivAt (fun ε : ℝ ↦ t_j j - γ (s₀ - ε) r) (v r) 0 := by
        have hcomp : HasDerivAt (fun ε : ℝ ↦ γ (s₀ - ε) r) (-v r) 0 :=
          (hγ_r0.comp 0 hsub).congr_deriv (by ring)
        exact (hcomp.const_sub (t_j j)).congr_deriv (by ring)
      have harg_lim : Filter.Tendsto (fun ε : ℝ ↦ t_j j - γ (s₀ - ε) r) (𝓝 0)
          (𝓝 (t_j j - z r)) := by
        have h := harg_deriv.continuousAt.tendsto
        simpa [z] using h
      by_cases hvr0 : v r = 0
      · have hderiv_K_z : ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
            |K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)| ≤ C * |γ (s₀ - ε) r - z r| := by
          have hIoo_K : t_j j - z r ∈ Set.Ioo (-1 : ℝ) 0 ∨ t_j j - z r ∈ Set.Ioo (0 : ℝ) 1 := by
            by_cases hrj : r.1 < j.1
            · exact Or.inr ((relIntIcc_sub_Ioo_of_openSimplex hz_os j r ht_rel).1 hrj)
            · exact Or.inl ((relIntIcc_sub_Ioo_of_openSimplex hz_os j r ht_rel).2
                (Nat.le_of_not_lt hrj))
          rcases hIoo_K with hneg_Ioo | hpos_Ioo
          · let u : ℝ := (t_j j - z r - 1) / 2
            let w : ℝ := (t_j j - z r) / 2
            have huw : (-1 : ℝ) < u ∧ u ≤ w ∧ w < 0 := by
              dsimp only [u, w]
              exact ⟨by linarith [hneg_Ioo.1], by linarith [hneg_Ioo.1], by linarith [hneg_Ioo.2]⟩
            have hmem_uv : t_j j - z r ∈ Set.Ioo u w := by
              dsimp only [u, w]
              exact ⟨by linarith [hneg_Ioo.1], by linarith [hneg_Ioo.2]⟩
            refine ⟨max |rightDeriv K u| |leftDeriv K w|, ?_⟩
            filter_upwards [(harg_lim.mono_left nhdsWithin_le_nhds).eventually
              (Ioo_mem_nhds hmem_uv.1 hmem_uv.2)] with ε hε
            have h1 := abs_sub_le_max_deriv_of_concaveOn hKs.isKernelFunction.concaveOn_Ioo_neg
              huw.1 huw.2.1 huw.2.2 (Set.Ioo_subset_Icc_self hε) (Set.Ioo_subset_Icc_self hmem_uv)
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left (abs_nonneg _)))
            rw [abs_sub_comm]
            exact le_of_eq (congrArg abs (by ring))
          · let u : ℝ := (t_j j - z r) / 2
            let w : ℝ := (t_j j - z r + 1) / 2
            have huw : (0 : ℝ) < u ∧ u ≤ w ∧ w < 1 := by
              dsimp only [u, w]
              exact ⟨by linarith [hpos_Ioo.1], by linarith [hpos_Ioo.2], by linarith [hpos_Ioo.2]⟩
            have hmem_uv : t_j j - z r ∈ Set.Ioo u w := by
              dsimp only [u, w]
              exact ⟨by linarith [hpos_Ioo.1], by linarith [hpos_Ioo.2]⟩
            refine ⟨max |rightDeriv K u| |leftDeriv K w|, ?_⟩
            filter_upwards [(harg_lim.mono_left nhdsWithin_le_nhds).eventually
              (Ioo_mem_nhds hmem_uv.1 hmem_uv.2)] with ε hε
            have h1 := abs_sub_le_max_deriv_of_concaveOn hKs.isKernelFunction.concaveOn_Ioo_pos
              huw.1 huw.2.1 huw.2.2 (Set.Ioo_subset_Icc_self hε) (Set.Ioo_subset_Icc_self hmem_uv)
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left (abs_nonneg _)))
            rw [abs_sub_comm]
            exact le_of_eq (congrArg abs (by ring))
        obtain ⟨C, hC⟩ := hderiv_K_z
        have hslope_zero : Filter.Tendsto (fun ε : ℝ ↦ (γ (s₀ - ε) r - z r) / ε)
            (𝓝[>] 0) (𝓝 0) := by
          have h1 : HasDerivAt (fun ε : ℝ ↦ γ (s₀ - ε) r) (-v r) 0 :=
            (hγ_r0.comp 0 hsub).congr_deriv (by ring)
          rw [hvr0, neg_zero] at h1
          have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp h1).mono_left
            (nhdsWithin_mono 0 (fun _ h ↦ (Set.mem_Ioi.mp h).ne'))
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
          simp only [smul_eq_mul, zero_add, sub_zero, z]
          field_simp [hε0]
        have hzero_lim : Filter.Tendsto
            (fun ε : ℝ ↦ ν r * (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)) / (-ε))
            (𝓝[>] 0) (𝓝 0) := by
          have hlim_abs : Filter.Tendsto
              (fun ε : ℝ ↦ ν r * C * |(γ (s₀ - ε) r - z r) / ε|) (𝓝[>] 0) (𝓝 0) := by
            simpa [abs_div] using (tendsto_const_nhds (x := ν r * C)).mul hslope_zero.norm
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (g := fun ε : ℝ ↦ ν r * C * |(γ (s₀ - ε) r - z r) / ε|)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_abs)
          filter_upwards [hC, self_mem_nhdsWithin] with ε hCε hε_pos
          have hε0 : 0 < ε := Set.mem_Ioi.mp hε_pos
          rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hε0, abs_of_pos (hν r)]
          calc ν r * |K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)| / ε
              ≤ ν r * (C * |γ (s₀ - ε) r - z r|) / ε := by gcongr; exact (hν r).le
            _ = ν r * C * (|(γ (s₀ - ε) r - z r) / ε|) := by
                rw [abs_div, abs_of_pos hε0]; ring
        simpa [hvr0] using hzero_lim
      · have hIoo_K : (t_j j - z r ∈ Set.Ioo (-1 : ℝ) 0 ∧
            ConcaveOn ℝ (Set.Ioo (-1) 0) K) ∨
            (t_j j - z r ∈ Set.Ioo (0 : ℝ) 1 ∧ ConcaveOn ℝ (Set.Ioo 0 1) K) := by
          by_cases hrj : r.1 < j.1
          · exact Or.inr ⟨(relIntIcc_sub_Ioo_of_openSimplex hz_os j r ht_rel).1 hrj,
              hKs.isKernelFunction.concaveOn_Ioo_pos⟩
          · exact Or.inl ⟨(relIntIcc_sub_Ioo_of_openSimplex hz_os j r ht_rel).2
              (Nat.le_of_not_lt hrj), hKs.isKernelFunction.concaveOn_Ioo_neg⟩
        have hderiv_K : ∃ a b, t_j j - z r ∈ Set.Ioo a b ∧ ConcaveOn ℝ (Set.Ioo a b) K := by
          rcases hIoo_K with ⟨hm, hc⟩ | ⟨hm, hc⟩
          · exact ⟨-1, 0, hm, hc⟩
          · exact ⟨0, 1, hm, hc⟩
        obtain ⟨a, b, hz_Ioo, hconc⟩ := hderiv_K
        rcases lt_or_gt_of_ne hvr0 with hvr_neg | hvr_pos
        · have hμ_eq : μ j r = leftDeriv K (t_j j - z r) :=
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hvr_neg)
          rw [hμ_eq]
          have hd_K := hasDerivWithinAt_leftDeriv_of_concaveOn hconc hz_Ioo
          have hev_lt : ∀ᶠ ε : ℝ in 𝓝[>] 0, t_j j - γ (s₀ - ε) r < t_j j - z r := by
            have hslope_neg : Filter.Tendsto
                (fun ε : ℝ ↦ (t_j j - γ (s₀ - ε) r - (t_j j - z r)) / ε) (𝓝[>] 0) (𝓝 (v r)) := by
              have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp harg_deriv).mono_left
                (nhdsWithin_mono 0 (fun _ h ↦ (Set.mem_Ioi.mp h).ne'))
              refine hlim.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with ε hε
              have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
              simp only [smul_eq_mul, zero_add, sub_zero, z]
              field_simp [hε0]
            filter_upwards [hslope_neg.eventually (gt_mem_nhds (by linarith : v r < 0)),
              self_mem_nhdsWithin] with ε hε_sl hε_pos
            have h0 : 0 < ε := Set.mem_Ioi.mp hε_pos
            rcases div_neg_iff.mp hε_sl with ⟨_, hden⟩ | ⟨hnum, _⟩
            · exact absurd h0 (lt_asymm hden)
            · linarith
          have hmaps : Filter.Tendsto (fun ε : ℝ ↦ t_j j - γ (s₀ - ε) r) (𝓝[>] 0)
              (𝓝[Set.Iio (t_j j - z r) \ {t_j j - z r}] (t_j j - z r)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (harg_lim.mono_left nhdsWithin_le_nhds) (hev_lt.mono fun _ h ↦ ⟨h, h.ne⟩)
          have hslope_K : Filter.Tendsto
              (fun ε : ℝ ↦ (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)) /
                (t_j j - γ (s₀ - ε) r - (t_j j - z r))) (𝓝[>] 0)
              (𝓝 (leftDeriv K (t_j j - z r))) := by
            have hd_sl := (hasDerivWithinAt_iff_tendsto_slope.mp hd_K).comp hmaps
            refine hd_sl.congr' ?_
            filter_upwards [hev_lt] with ε _
            simp [slope_def_field]
          have hslope_arg : Filter.Tendsto
              (fun ε : ℝ ↦ (t_j j - γ (s₀ - ε) r - (t_j j - z r)) / (-ε))
              (𝓝[>] 0) (𝓝 (-v r)) := by
            have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp harg_deriv).mono_left
              (nhdsWithin_mono 0 (fun _ h ↦ (Set.mem_Ioi.mp h).ne'))
            have hlim_neg := hlim.neg
            refine hlim_neg.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
            simp only [smul_eq_mul, zero_add, sub_zero, z]
            field_simp [hε0]
          have hprod := (tendsto_const_nhds (x := ν r)).mul (hslope_K.mul hslope_arg)
          refine hprod.congr' ?_ |>.trans ?_
          · filter_upwards [hev_lt, self_mem_nhdsWithin] with ε hlt hε
            have hne1 : t_j j - γ (s₀ - ε) r - (t_j j - z r) ≠ 0 := sub_ne_zero.mpr hlt.ne
            have hne2 : ε ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hε)
            field_simp [hne1, hne2]
          · simp [mul_comm, mul_left_comm]
        · have hμ_eq : μ j r = rightDeriv K (t_j j - z r) :=
            ite_eq_left_iff.mpr fun h ↦ absurd hvr_pos.le h
          rw [hμ_eq]
          have hd_K := hasDerivWithinAt_rightDeriv_of_concaveOn hconc hz_Ioo
          have hev_gt : ∀ᶠ ε : ℝ in 𝓝[>] 0, t_j j - z r < t_j j - γ (s₀ - ε) r := by
            have hslope_pos : Filter.Tendsto
                (fun ε : ℝ ↦ (t_j j - γ (s₀ - ε) r - (t_j j - z r)) / ε) (𝓝[>] 0) (𝓝 (v r)) := by
              have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp harg_deriv).mono_left
                (nhdsWithin_mono 0 (fun _ h ↦ (Set.mem_Ioi.mp h).ne'))
              refine hlim.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with ε hε
              have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
              simp only [smul_eq_mul, zero_add, sub_zero, z]
              field_simp [hε0]
            filter_upwards [hslope_pos.eventually (lt_mem_nhds (by linarith : 0 < v r)),
              self_mem_nhdsWithin] with ε hε_sl hε_pos
            have h0 : 0 < ε := Set.mem_Ioi.mp hε_pos
            rcases div_pos_iff.mp hε_sl with ⟨hnum, _⟩ | ⟨_, hden⟩
            · linarith
            · exact absurd h0 (lt_asymm hden)
          have hmaps : Filter.Tendsto (fun ε : ℝ ↦ t_j j - γ (s₀ - ε) r) (𝓝[>] 0)
              (𝓝[Set.Ioi (t_j j - z r) \ {t_j j - z r}] (t_j j - z r)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (harg_lim.mono_left nhdsWithin_le_nhds) (hev_gt.mono fun _ h ↦ ⟨h, h.ne'⟩)
          have hslope_K : Filter.Tendsto
              (fun ε : ℝ ↦ (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)) /
                (t_j j - γ (s₀ - ε) r - (t_j j - z r))) (𝓝[>] 0)
              (𝓝 (rightDeriv K (t_j j - z r))) := by
            have hd_sl := (hasDerivWithinAt_iff_tendsto_slope.mp hd_K).comp hmaps
            refine hd_sl.congr' ?_
            filter_upwards [hev_gt] with ε _
            simp [slope_def_field]
          have hslope_arg : Filter.Tendsto
              (fun ε : ℝ ↦ (t_j j - γ (s₀ - ε) r - (t_j j - z r)) / (-ε))
              (𝓝[>] 0) (𝓝 (-v r)) := by
            have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp harg_deriv).mono_left
              (nhdsWithin_mono 0 (fun _ h ↦ (Set.mem_Ioi.mp h).ne'))
            have hlim_neg := hlim.neg
            refine hlim_neg.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
            simp only [smul_eq_mul, zero_add, sub_zero, z]
            field_simp [hε0]
          have hprod := (tendsto_const_nhds (x := ν r)).mul (hslope_K.mul hslope_arg)
          refine hprod.congr' ?_ |>.trans ?_
          · filter_upwards [hev_gt, self_mem_nhdsWithin] with ε hgt hε
            have hne1 : t_j j - γ (s₀ - ε) r - (t_j j - z r) ≠ 0 := sub_ne_zero.mpr hgt.ne'
            have hne2 : ε ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hε)
            field_simp [hne1, hne2]
          · simp [mul_comm, mul_left_comm]
    have hsum_tendsto : Filter.Tendsto
        (fun ε : ℝ ↦
          (∑ r : Fin n, ν r * (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r))) / (-ε))
        (𝓝[>] 0) (𝓝 (∑ r : Fin n, (-(ν r * v r)) * μ j r)) := by
      have h1 : ∀ s : Finset (Fin n), Filter.Tendsto
          (fun ε : ℝ ↦
            ∑ r ∈ s, ν r * (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)) / (-ε))
          (𝓝[>] 0) (𝓝 (∑ r ∈ s, (-(ν r * v r)) * μ j r)) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert r s hrs ih =>
          simpa [Finset.sum_insert hrs] using (hterm_tendsto r).add ih
      refine (h1 Finset.univ).congr fun ε ↦ ?_
      rw [Finset.sum_div]
    have hg_tendsto : Filter.Tendsto
        (fun ε : ℝ ↦ (g j (s₀ - ε) - g j s₀) / (-ε))
        (𝓝[>] 0) (𝓝 (deriv (g j) s₀)) := by
      have hcomp : HasDerivAt (fun ε : ℝ ↦ g j (s₀ - ε)) (-deriv (g j) s₀) 0 := by
        have hsub : HasDerivAt (fun ε : ℝ ↦ s₀ - ε) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub s₀
        have hgj0 : HasDerivAt (g j) (deriv (g j) s₀) (s₀ - 0) := by
          simpa using (hgj_deriv j).differentiableAt.hasDerivAt
        exact (hgj0.comp 0 hsub).congr_deriv (by ring)
      have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
        (nhdsWithin_mono 0 (fun _ h ↦ (Set.mem_Ioi.mp h).ne'))
      have hlim_neg : Filter.Tendsto
          (fun ε : ℝ ↦ -(ε⁻¹ • (g j (s₀ - (0 + ε)) - g j (s₀ - 0))))
          (𝓝[>] 0) (𝓝 (deriv (g j) s₀)) := by
        simpa using hlim.neg
      refine hlim_neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
      simp only [smul_eq_mul, zero_add, sub_zero]
      field_simp [hε0]
    refine le_of_tendsto_of_tendsto hg_tendsto hsum_tendsto ?_
    filter_upwards [(ht_j_spec j).2.2, self_mem_nhdsWithin] with ε ⟨_, hle_g, hdiff_eq⟩ hε_pos
    have hε0 : 0 < ε := Set.mem_Ioi.mp hε_pos
    have hnum_ge : ∑ r : Fin n, ν r * (K (t_j j - γ (s₀ - ε) r) - K (t_j j - z r)) ≤
        g j (s₀ - ε) - g j s₀ := by
      linarith [hdiff_eq, hle_g, hsum_z_max]
    rw [div_neg, div_neg, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hnum_ge hε0.le
  have hμ_pos : ∀ j : Fin (n + 1), ∀ r : Fin n, r.1 < j.1 → 0 < μ j r := fun j r hrj ↦ by
    have hs : t_j j - z r ∈ Set.Ioo (0 : ℝ) 1 :=
      (relIntIcc_sub_Ioo_of_openSimplex hz_os j r (ht_j_spec j).1).1 hrj
    dsimp only [μ]
    split_ifs
    · exact rightDeriv_pos_of_strictMono_strictConcave hKsc hKsm hs
    · exact (rightDeriv_pos_of_strictMono_strictConcave hKsc hKsm hs).trans_le
        (rightDeriv_le_leftDeriv_of_concaveOn hKs.isKernelFunction.concaveOn_Ioo_pos hs)
  have hμ_neg : ∀ j : Fin (n + 1), ∀ r : Fin n, j.1 ≤ r.1 → μ j r < 0 := fun j r hjr ↦ by
    have hs : t_j j - z r ∈ Set.Ioo (-1 : ℝ) 0 :=
      (relIntIcc_sub_Ioo_of_openSimplex hz_os j r (ht_j_spec j).1).2 hjr
    dsimp only [μ]
    split_ifs
    · exact (rightDeriv_le_leftDeriv_of_concaveOn
          hKs.isKernelFunction.concaveOn_Ioo_neg hs).trans_lt
        (leftDeriv_neg_of_strictMono_strictConcave hKsc hKsm hs)
    · exact leftDeriv_neg_of_strictMono_strictConcave hKsc hKsm hs
  have hμ_inc_pos : ∀ j : Fin (n + 1), ∀ r₁ r₂ : Fin n, r₁ < r₂ → r₂.1 < j.1 → μ j r₁ < μ j r₂ :=
    fun j r₁ r₂ h12 hr2j ↦ by
      have ha : t_j j - z r₂ ∈ Set.Ioo (0 : ℝ) 1 :=
        (relIntIcc_sub_Ioo_of_openSimplex hz_os j r₂ (ht_j_spec j).1).1 hr2j
      have hb : t_j j - z r₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        (relIntIcc_sub_Ioo_of_openSimplex hz_os j r₁ (ht_j_spec j).1).1
          ((Fin.lt_def.mp h12).trans hr2j)
      have hab : t_j j - z r₂ < t_j j - z r₁ := by
        linarith [(mem_openSimplex_iff.mp hz_os).2 h12]
      have hgap := leftDeriv_lt_rightDeriv_of_lt_of_strictConcaveOn hKsc.strictConcaveOn_Ioo_pos
        ha hb hab
      have h1 : μ j r₁ ≤ leftDeriv K (t_j j - z r₁) := by
        dsimp only [μ]; split_ifs
        · exact rightDeriv_le_leftDeriv_of_concaveOn hKs.isKernelFunction.concaveOn_Ioo_pos hb
        · exact le_rfl
      have h2 : rightDeriv K (t_j j - z r₂) ≤ μ j r₂ := by
        dsimp only [μ]; split_ifs
        · exact le_rfl
        · exact rightDeriv_le_leftDeriv_of_concaveOn hKs.isKernelFunction.concaveOn_Ioo_pos ha
      linarith
  have hμ_inc_neg : ∀ j : Fin (n + 1), ∀ r₁ r₂ : Fin n, r₁ < r₂ → j.1 ≤ r₁.1 → μ j r₁ < μ j r₂ :=
    fun j r₁ r₂ h12 hjr1 ↦ by
      have ha : t_j j - z r₂ ∈ Set.Ioo (-1 : ℝ) 0 :=
        (relIntIcc_sub_Ioo_of_openSimplex hz_os j r₂ (ht_j_spec j).1).2
          (hjr1.trans (le_of_lt h12))
      have hb : t_j j - z r₁ ∈ Set.Ioo (-1 : ℝ) 0 :=
        (relIntIcc_sub_Ioo_of_openSimplex hz_os j r₁ (ht_j_spec j).1).2 hjr1
      have hab : t_j j - z r₂ < t_j j - z r₁ := by
        linarith [(mem_openSimplex_iff.mp hz_os).2 h12]
      have hgap := leftDeriv_lt_rightDeriv_of_lt_of_strictConcaveOn hKsc.strictConcaveOn_Ioo_neg
        ha hb hab
      have h1 : μ j r₁ ≤ leftDeriv K (t_j j - z r₁) := by
        dsimp only [μ]; split_ifs
        · exact rightDeriv_le_leftDeriv_of_concaveOn hKs.isKernelFunction.concaveOn_Ioo_neg hb
        · exact le_rfl
      have h2 : rightDeriv K (t_j j - z r₂) ≤ μ j r₂ := by
        dsimp only [μ]; split_ifs
        · exact le_rfl
        · exact rightDeriv_le_leftDeriv_of_concaveOn hKs.isKernelFunction.concaveOn_Ioo_neg ha
      linarith
  let u : Fin n → ℝ := fun r ↦ ν r * v r
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hv_ne
    ext r
    have hr := congrFun hu0 r
    exact (mul_eq_zero.mp hr).resolve_left (hν r).ne'
  exact abel_sum_contradiction hn u hu_ne μ hμ_pos hμ_neg hμ_inc_pos hμ_inc_neg
    fun j ↦ (hgj_nonneg j).trans (hrow_le j)

private lemma isSingular_strictConcave_strictMono_logAbs :
    IsSingularKernel (fun s : ℝ ↦ Real.log |s|) ∧
      IsStrictConcaveKernel (fun s : ℝ ↦ Real.log |s|) ∧
      IsMonotoneKernel (fun s : ℝ ↦ Real.log |s|) := by
  have hlog : (fun s : ℝ ↦ Real.log |s|) = Real.log := funext Real.log_abs
  have hconc_neg : StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) Real.log :=
    strictConcaveOn_log_Iio.subset (fun _ hs ↦ hs.2) (convex_Ioo (-1) 0)
  have hconc_pos : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) Real.log :=
    strictConcaveOn_log_Ioi.subset (fun _ hs ↦ hs.1) (convex_Ioo 0 1)
  have hker : IsKernelFunction Real.log := (isKernelFunction_iff Real.log).mpr
    ⟨hconc_neg.concaveOn, hconc_pos.concaveOn, ⊥,
      EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsGT_zero,
      EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsLT_zero⟩
  have hsing : IsSingularKernel Real.log := isSingularKernel_iff_tendsto_atBot.mpr
    ⟨hker, Real.tendsto_log_nhdsGT_zero, Real.tendsto_log_nhdsLT_zero⟩
  have hsc : IsStrictConcaveKernel Real.log :=
    (isStrictConcaveKernel_iff Real.log).mpr ⟨hker, hconc_neg, hconc_pos⟩
  have hmon : IsMonotoneKernel Real.log := (isMonotoneKernel_iff Real.log).mpr
    ⟨hker,
      fun x hx y hy hxy ↦ by
        rw [← Real.log_abs x, ← Real.log_abs y]
        exact Real.log_le_log (abs_pos.mpr hy.2.ne)
          (by rw [abs_of_neg hx.2, abs_of_neg hy.2]; linarith),
      fun x hx y hy hxy ↦ Real.log_le_log hx.1 hxy⟩
  rw [hlog]; exact ⟨hsing, hsc, hmon⟩

private lemma intervalMax_logAbs_zeroField_eq {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ openSimplex n)
    (j : Fin (n + 1)) :
    Real.exp (intervalMax (fun _ s ↦ Real.log |s|) zeroField x j) =
      sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x j) := by
  let K_vec : Fin n → ℝ → ℝ := fun _ s ↦ Real.log |s|
  have hxc := openSimplex_subset_closedSimplex n hx
  have hsing := isSingular_strictConcave_strictMono_logAbs.1
  have hKv_sing : ∀ i : Fin n, IsSingularKernel (K_vec i) := fun _ ↦ hsing
  have hreg := regularitySet_zeroField K_vec
  have hx_reg : x ∈ regularitySet K_vec zeroField := hreg ▸ hx
  have hm_ne_bot : intervalMaxEReal K_vec zeroField x j ≠ ⊥ := (mem_regularitySet_iff.mp hx_reg).2 j
  have hcont_prod : Continuous (fun t : ℝ ↦ |∏ k : Fin n, (t - x k)|) := by fun_prop
  have hne_I : (nodeInterval x j).Nonempty := nodeInterval_nonempty hxc j
  have hcpt_I : IsCompact (nodeInterval x j) := isCompact_nodeInterval x j
  obtain ⟨t_max, ht_max_mem, ht_max_isMax⟩ := hcpt_I.exists_isMaxOn hne_I hcont_prod.continuousOn
  have hsup_prod : sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x j) =
      |∏ k : Fin n, (t_max - x k)| := by
    refine le_antisymm (csSup_le (hne_I.image _) ?_)
      (le_csSup (hcpt_I.image hcont_prod).bddAbove ⟨t_max, ht_max_mem, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩; exact ht_max_isMax ht
  have hprod_pos : 0 < |∏ k : Fin n, (t_max - x k)| := by
    obtain ⟨t₀, ht₀⟩ := relIntIcc_nodeInterval_nonempty hx j
    have ht₀_I := relIntIcc_subset _ ht₀
    have hne₀ : ∀ k : Fin n, t₀ - x k ≠ 0 :=
      fun k h ↦ not_mem_relIntIcc_nodeInterval_node hx j k ((sub_eq_zero.mp h).symm ▸ ht₀)
    have hpos₀ : 0 < |∏ k : Fin n, (t₀ - x k)| := by
      rw [abs_pos, Finset.prod_ne_zero_iff]; exact fun k _ ↦ hne₀ k
    exact hpos₀.trans_le (ht_max_isMax ht₀_I)
  have ht_max_ne : ∀ k : Fin n, t_max ≠ x k := fun k h ↦ by
    have h0 : |∏ r : Fin n, (t_max - x r)| = 0 := by
      rw [abs_eq_zero, Finset.prod_eq_zero_iff]; exact ⟨k, Finset.mem_univ k, sub_eq_zero.mpr h⟩
    linarith
  have hmax_ereal : intervalMaxEReal K_vec zeroField x j =
      ((Real.log |∏ k : Fin n, (t_max - x k)| : ℝ) : EReal) := by
    obtain ⟨hx_Ioo, _⟩ := mem_openSimplex_iff.mp hx
    have ht_max_Ioo : ∀ k : Fin n, t_max - x k ∈ Set.Ioo (-1 : ℝ) 1 := fun k ↦ by
      have h01 := nodeInterval_subset_Icc hxc j ht_max_mem
      exact ⟨by linarith [(hx_Ioo k).2, h01.1], by linarith [(hx_Ioo k).1, h01.2]⟩
    have hsum_max : sumTranslates K_vec zeroField x t_max =
        ((Real.log |∏ k : Fin n, (t_max - x k)| : ℝ) : EReal) := by
      rw [sumTranslates_zeroField K_vec x (nodeInterval_subset_Icc hxc j ht_max_mem),
        pureSumTranslates_eq_coe_of_sub_mem_Ioo ht_max_Ioo ht_max_ne]
      congr 1
      rw [Finset.abs_prod, Real.log_prod fun k _ ↦ abs_ne_zero.mpr (sub_ne_zero.mpr (ht_max_ne k))]
    rw [intervalMaxEReal_apply]
    refine le_antisymm (sSup_le ?_) (hsum_max ▸ le_sSup ⟨t_max, ht_max_mem, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    rw [sumTranslates_zeroField K_vec x (nodeInterval_subset_Icc hxc j ht)]
    by_cases hne : ∀ k : Fin n, t ≠ x k
    · have ht_Ioo : ∀ k : Fin n, t - x k ∈ Set.Ioo (-1 : ℝ) 1 := fun k ↦ by
        have h01 := nodeInterval_subset_Icc hxc j ht
        exact ⟨by linarith [(hx_Ioo k).2, h01.1], by linarith [(hx_Ioo k).1, h01.2]⟩
      rw [pureSumTranslates_eq_coe_of_sub_mem_Ioo ht_Ioo hne, EReal.coe_le_coe_iff,
        ← Real.log_prod (fun k _ ↦ abs_ne_zero.mpr (sub_ne_zero.mpr (hne k))), ← Finset.abs_prod]
      have hpos_t : 0 < |∏ k : Fin n, (t - x k)| := by
        rw [abs_pos, Finset.prod_ne_zero_iff]; exact fun k _ ↦ sub_ne_zero.mpr (hne k)
      exact Real.log_le_log hpos_t (ht_max_isMax ht)
    · push Not at hne; obtain ⟨k, rfl⟩ := hne
      have hk_bot : kernelExt (K_vec k) (x k - x k) = ⊥ := by
        rw [sub_self]
        exact (hKv_sing k).kernelExt_zero
      have hsum_bot : pureSumTranslates K_vec x (x k) = ⊥ := by
        rw [pureSumTranslates_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk_bot,
          EReal.bot_add]
      rw [hsum_bot]
      exact bot_le
  rw [intervalMax_apply, hmax_ereal, EReal.toReal_coe, Real.exp_log hprod_pos, hsup_prod]

/-- Corollary 10.4 (`cor:Chebyshev`): for any two distinct node systems `x, y ∈ openSimplex n`,
there exist distinct indices `i ≠ j` in `Fin (n + 1)` such that the subinterval sup-norms of the
monic polynomials with roots `x` and `y` strictly interlace:
`‖∏ (t - x_k)‖_{I_i(x)} < ‖∏ (t - y_k)‖_{I_i(y)}` and
`‖∏ (t - y_k)‖_{I_j(y)} < ‖∏ (t - x_k)‖_{I_j(x)}`. -/
theorem chebyshev_intertwining {n : ℕ} {x y : Fin n → ℝ} (hx : x ∈ openSimplex n)
    (hy : y ∈ openSimplex n) (hne : x ≠ y) :
    ∃ i j : Fin (n + 1), i ≠ j ∧
      sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x i) <
        sSup ((fun t ↦ |∏ k : Fin n, (t - y k)|) '' nodeInterval y i) ∧
      sSup ((fun t ↦ |∏ k : Fin n, (t - y k)|) '' nodeInterval y j) <
        sSup ((fun t ↦ |∏ k : Fin n, (t - x k)|) '' nodeInterval x j) := by
  let K : ℝ → ℝ := fun s ↦ Real.log |s|
  obtain ⟨hKs, hKsc, hKm⟩ := isSingular_strictConcave_strictMono_logAbs
  let K_vec : Fin n → ℝ → ℝ := fun _ s ↦ (1 : ℝ) * K s
  have hK_eq : K_vec = fun _ s ↦ Real.log |s| := by ext _ s; simp [K_vec, K]
  have hJ := isFieldFunction_zeroField n
  have hJ_usc : UpperSemicontinuousOn zeroField (Set.Icc (0 : ℝ) 1) := by
    rw [upperSemicontinuousOn_iff]
    intro t ht b hb
    by_cases htop : b = ⊤
    · subst htop; filter_upwards [self_mem_nhdsWithin] with s hs
      rw [zeroField_of_mem_Icc hs]; exact EReal.coe_lt_top 0
    · rw [zeroField_of_mem_Icc ht] at hb
      filter_upwards [self_mem_nhdsWithin] with s hs
      rwa [zeroField_of_mem_Icc hs]
  have hx_reg : x ∈ regularitySet K_vec zeroField := by
    rw [regularitySet_zeroField]; exact hx
  have hy_reg : y ∈ regularitySet K_vec zeroField := by
    rw [regularitySet_zeroField]; exact hy
  have hex_i : ∃ i : Fin (n + 1),
      intervalMax K_vec zeroField x i < intervalMax K_vec zeroField y i := by
    by_contra hno; push Not at hno
    exact hne (intertwining_theorem hKs hKsc hKm hJ hJ_usc (fun _ ↦ zero_lt_one) hy_reg hx_reg
      hno).symm
  have hex_j : ∃ j : Fin (n + 1),
      intervalMax K_vec zeroField y j < intervalMax K_vec zeroField x j := by
    by_contra hno; push Not at hno
    exact hne (intertwining_theorem hKs hKsc hKm hJ hJ_usc (fun _ ↦ zero_lt_one) hx_reg hy_reg hno)
  obtain ⟨i, hi⟩ := hex_i
  obtain ⟨j, hj⟩ := hex_j
  have hij : i ≠ j := fun heq ↦ by subst heq; linarith
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [← intervalMax_logAbs_zeroField_eq hx i, ← intervalMax_logAbs_zeroField_eq hy i]
    rw [hK_eq] at hi; exact Real.exp_lt_exp.mpr hi
  · rw [← intervalMax_logAbs_zeroField_eq hy j, ← intervalMax_logAbs_zeroField_eq hx j]
    rw [hK_eq] at hj; exact Real.exp_lt_exp.mpr hj

end Papers.arxiv_2112_11029

