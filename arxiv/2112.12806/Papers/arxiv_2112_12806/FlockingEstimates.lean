module

public import Papers.arxiv_2112_12806.DelayEquation

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flocking Estimates for the Delayed Cucker–Smale System

Auxiliary functionals (`psiMin`, `velDelayDefect`, `maxDelay`), the velocity-diameter shrinkage
differential inequality (`lem:shrinkage`), the integral estimate for the velocity-delay defect
(`lem:D`), and the exponential-decay bootstrap lemma (`lem:crazy`).

## Main declarations

* `psiMin`, `velDelayDefect`, `maxDelay`: minimum pairwise delayed influence $\underline{\psi}(t)$,
  maximal velocity-delay defect $D(t)$, and maximal delay $\bar{\tau}(t)$, together with bounds,
  nonnegativity, monotonicity/rearrangement lower bounds, and continuity lemmas.
* `velDiam_lipschitzOnWith`, `ae_hasDerivAt_velDiam_le`: $4\mathfrak{s}$-Lipschitz continuity of
  $d_{\mathbf{v}}$ on $[0, T]$ and the almost-everywhere differential inequality (`lem:shrinkage`).
* `velDelayDefect_le`: integral bound on $D(t)$ (`lem:D`).
* `exp_decay_of_algebraic_conditions_rearrangement`, `exp_decay_of_algebraic_conditions`:
  exponential decay of $d_{\mathbf{v}}(t)$ and $D(t)$ and uniform bound on $d_{\mathbf{x}}(t)$
  under the algebraic conditions of `lem:crazy`.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 4 (`main.tex` L962–1195): Lemma 5 (`psiMin`, `velDelayDefect`,
  `ae_hasDerivAt_velDiam_le`), Lemma 6 (`maxDelay`, `velDelayDefect_le`), and Lemma 7
  (`exp_decay_of_algebraic_conditions`, `exp_decay_of_algebraic_conditions_rearrangement`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_12806

section FlockingQuantities

private lemma lipConst_nonneg_of_Iic {N d : ℕ} {s T : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 0 < N)
    (hx : ∀ k : Fin N, ∀ u ≤ T, ∀ w ≤ T, ‖x k u - x k w‖ ≤ s * |u - w|) : 0 ≤ s := by
  have h := hx ⟨0, hN⟩ (T - 1) (by linarith) T le_rfl
  rw [show |T - 1 - T| = 1 by norm_num, mul_one] at h
  exact (norm_nonneg _).trans h

private lemma one_lt_cast {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private lemma card_erase_fin {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hN, Nat.cast_one]

private lemma diam_eq_zero_of_le_one {N d : ℕ} (hN : N ≤ 1)
    (f : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ((Finset.univ.sup fun p : Fin N × Fin N ↦ ‖f p.1 t - f p.2 t‖₊ : ℝ≥0) : ℝ) = 0 := by
  have hsup : (Finset.univ.sup fun p : Fin N × Fin N ↦ ‖f p.1 t - f p.2 t‖₊) = 0 :=
    le_antisymm (Finset.sup_le fun p _ ↦ by
      have hp : p.1 = p.2 := Fin.ext (by omega)
      simp [hp]) bot_le
  rw [hsup, NNReal.coe_zero]

/-- Minimum pairwise delayed interaction rate `min_{i, j} ψ ‖x j (t - τ_{ij}(t)) - x i t‖`,
returning `1` when `N = 0`. -/
noncomputable def psiMin {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  if hN : 0 < N then
    (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
      fun p ↦ ψ ‖x p.2 (t - delayTime c (x p.2) (x p.1 t) t) - x p.1 t‖
  else 1

/-- Definitional unfolding of `psiMin`. -/
lemma psiMin_def {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    psiMin ψ c x t =
      if hN : 0 < N then
        (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
          fun p ↦ ψ ‖x p.2 (t - delayTime c (x p.2) (x p.1 t) t) - x p.1 t‖
      else 1 := by rw [psiMin]

/-- `psiMin` is nonnegative when `ψ` is an influence function. -/
lemma psiMin_nonneg {N d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} (hψ : IsInfluenceFn ψ Lψ) (c : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 ≤ psiMin ψ c x t := by
  rw [psiMin_def]; split_ifs
  · exact Finset.le_inf' _ _ fun p _ ↦ hψ.nonneg (norm_nonneg _)
  · exact zero_le_one

/-- `psiMin` is at most `1` when `ψ` is an influence function. -/
lemma psiMin_le_one {N d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} (hψ : IsInfluenceFn ψ Lψ) (c : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : psiMin ψ c x t ≤ 1 := by
  rw [psiMin_def]; split_ifs with hN
  · exact (Finset.inf'_le _ (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩))).trans
      (hψ.le_one (norm_nonneg _))
  · exact le_rfl

/-- `psiMin` bounds every pairwise delayed interaction rate from below. -/
lemma psiMin_le_eval {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin N) :
    psiMin ψ c x t ≤ ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ := by
  rw [psiMin_def, dite_eq_left i.pos]; exact Finset.inf'_le _ (Finset.mem_univ (i, j))

/-- Lower bound on `psiMin` when `ψ` is antitone on `[0, ∞)` and `posDiam x t ≤ D`. -/
lemma le_psiMin_of_antitone {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s t D : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ)
    (hanti : AntitoneOn ψ (Ici 0)) (hs0 : 0 ≤ s) (hsc : s < c)
    (hx : ∀ k : Fin N, ∀ u ≤ t, ∀ w ≤ t, ‖x k u - x k w‖ ≤ s * |u - w|)
    (hd : posDiam x t ≤ D) : ψ ((c / (c - s)) * D) ≤ psiMin ψ c x t := by
  have harg0 : 0 ≤ (c / (c - s)) * D :=
    mul_nonneg (div_nonneg (hs0.trans_lt hsc).le (sub_pos.mpr hsc).le)
      ((posDiam_nonneg x t).trans hd)
  rw [psiMin_def]; split_ifs
  · exact Finset.le_inf' _ _ fun p _ ↦ hanti (norm_nonneg _) harg0
      ((norm_delayed_sub_other_le p.1 p.2 hsc (hx p.2)).trans
        (mul_le_mul_of_nonneg_left hd (div_nonneg (hs0.trans_lt hsc).le (sub_pos.mpr hsc).le)))
  · exact hψ.le_one harg0

/-- Lower bound on `psiMin` in terms of the nonincreasing rearrangement of `ψ`. -/
lemma le_psiMin_rearrangement {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s t D : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ)
    (hs0 : 0 ≤ s) (hsc : s < c)
    (hx : ∀ k : Fin N, ∀ u ≤ t, ∀ w ≤ t, ‖x k u - x k w‖ ≤ s * |u - w|)
    (hd : posDiam x t ≤ D) :
    nonincreasingRearrangement ψ ((c / (c - s)) * D) ≤ psiMin ψ c x t := by
  have harg0 : 0 ≤ (c / (c - s)) * D :=
    mul_nonneg (div_nonneg (hs0.trans_lt hsc).le (sub_pos.mpr hsc).le)
      ((posDiam_nonneg x t).trans hd)
  by_cases hN : 0 < N
  · refine (le_psiMin_of_antitone hψ.rearrangement (nonincreasingRearrangement_antitoneOn
      hψ.continuousOn) hs0 hsc hx hd).trans ?_
    rw [psiMin_def, psiMin_def, dite_eq_left hN, dite_eq_left hN]
    exact Finset.le_inf' _ _ fun p _ ↦ (Finset.inf'_le _ (Finset.mem_univ p)).trans
      (nonincreasingRearrangement_le hψ (norm_nonneg _))
  · rw [psiMin_def, dite_eq_right hN]
    exact hψ.rearrangement.le_one harg0

/-- Continuity of `t ↦ psiMin ψ c x t` on `S ⊆ (-∞, T]`. -/
lemma continuousOn_psiMin {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ} {S : Set ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hS : S ⊆ Iic T)
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c)
    (hx : ∀ k : Fin N, ∀ u ≤ T, ∀ w ≤ T, ‖x k u - x k w‖ ≤ s * |u - w|) :
    ContinuousOn (psiMin ψ c x) S := by
  by_cases hN : 0 < N
  · have hs0 := lipConst_nonneg_of_Iic hN hx
    have hx_cont : ∀ k : Fin N, ContinuousOn (x k) S := fun k ↦
      (LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [Real.coe_toNNReal s hs0, dist_eq_norm, Real.dist_eq]
        exact hx k u hu v hv).continuousOn.mono hS
    let f : (Fin N × Fin N) → ℝ → ℝ :=
      fun p t ↦ ψ ‖x p.2 (t - delayTime c (x p.2) (x p.1 t) t) - x p.1 t‖
    have hterm : ∀ p : Fin N × Fin N, ContinuousOn (f p) S := fun p ↦
      hψ.continuous_comp_norm.comp_continuousOn
        ((continuousOn_delayTime hS hsc (hx p.2) (hx_cont p.1)).2.sub (hx_cont p.1))
    have hinf : ∀ A : Finset (Fin N × Fin N), (hA : A.Nonempty) →
        ContinuousOn (fun t ↦ A.inf' hA fun p ↦ f p t) S := fun A hA ↦
      Finset.Nonempty.cons_induction
        (motive := fun A hA ↦ ContinuousOn (fun t ↦ A.inf' hA fun p ↦ f p t) S)
        (fun a ↦ (hterm a).congr fun t _ ↦ Finset.inf'_singleton (fun p ↦ f p t))
        (fun a B _ hB ih ↦ ((hterm a).inf ih).congr fun t _ ↦
          Finset.inf'_cons hB (fun p ↦ f p t)) hA
    exact (hinf Finset.univ ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩).congr fun t _ ↦ by
      rw [psiMin_def, dite_eq_left hN]
  · exact (continuousOn_const (c := (1 : ℝ))).congr fun t _ ↦ by rw [psiMin_def, dite_eq_right hN]

/-- Maximal delay `max_{i, j} τ_{ij}(t)` across all agent pairs. -/
noncomputable def maxDelay {N d : ℕ} (c : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ((Finset.univ.sup fun p : Fin N × Fin N ↦
    (delayTime c (x p.2) (x p.1 t) t).toNNReal : ℝ≥0) : ℝ)

/-- Definitional unfolding of `maxDelay`. -/
lemma maxDelay_def {N d : ℕ} (c : ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    maxDelay c x t = ((Finset.univ.sup fun p : Fin N × Fin N ↦
      (delayTime c (x p.2) (x p.1 t) t).toNNReal : ℝ≥0) : ℝ) := by rw [maxDelay]

/-- `maxDelay` is unconditionally nonnegative. -/
lemma maxDelay_nonneg {N d : ℕ} (c : ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ maxDelay c x t := NNReal.coe_nonneg _

/-- Every pairwise delay is bounded above by `maxDelay`. -/
lemma delayTime_le_maxDelay {N d : ℕ} (c : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin N) :
    delayTime c (x j) (x i t) t ≤ maxDelay c x t := by
  rw [maxDelay_def]
  let f : Fin N × Fin N → ℝ≥0 := fun p ↦ (delayTime c (x p.2) (x p.1 t) t).toNNReal
  have hle : f (i, j) ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ (i, j))
  dsimp only [f] at hle
  exact (Real.coe_toNNReal _ (delayTime_nonneg c (x j) (x i t) t)).symm.trans_le
    (NNReal.coe_le_coe.mpr hle)

/-- Maximal delay bound `maxDelay c x t ≤ posDiam x t / (c - s)` under `s`-Lipschitz trajectories
with `s < c`. -/
lemma maxDelay_le_posDiam_div {N d : ℕ} {c s t : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsc : s < c)
    (hx : ∀ k : Fin N, ∀ u ≤ t, ∀ w ≤ t, ‖x k u - x k w‖ ≤ s * |u - w|) :
    maxDelay c x t ≤ posDiam x t / (c - s) := by
  have hr : 0 ≤ posDiam x t / (c - s) := div_nonneg (posDiam_nonneg x t) (sub_pos.mpr hsc).le
  rw [maxDelay_def]
  have hnn : (Finset.univ.sup fun p : Fin N × Fin N ↦
      (delayTime c (x p.2) (x p.1 t) t).toNNReal) ≤ (posDiam x t / (c - s)).toNNReal :=
    Finset.sup_le fun p _ ↦
      (Real.toNNReal_le_toNNReal_iff hr).mpr (delayTime_le_posDiam_div p.1 p.2 hsc (hx p.2))
  exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal _ hr)

/-- Continuity of `t ↦ maxDelay c x t` on `S ⊆ (-∞, T]`. -/
lemma continuousOn_maxDelay {N d : ℕ} {c s T : ℝ} {S : Set ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hS : S ⊆ Iic T) (hsc : s < c)
    (hx : ∀ k : Fin N, ∀ u ≤ T, ∀ w ≤ T, ‖x k u - x k w‖ ≤ s * |u - w|) :
    ContinuousOn (maxDelay c x) S := by
  by_cases hN : 0 < N
  · have hs0 := lipConst_nonneg_of_Iic hN hx
    have hx_cont : ∀ k : Fin N, ContinuousOn (x k) S := fun k ↦
      (LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [Real.coe_toNNReal s hs0, dist_eq_norm, Real.dist_eq]
        exact hx k u hu v hv).continuousOn.mono hS
    let g : (Fin N × Fin N) → ℝ → ℝ≥0 := fun p t ↦ (delayTime c (x p.2) (x p.1 t) t).toNNReal
    have hfn : ∀ p : Fin N × Fin N, ContinuousOn (g p) S := fun p ↦
      continuous_real_toNNReal.comp_continuousOn
        (continuousOn_delayTime hS hsc (hx p.2) (hx_cont p.1)).1
    have hsup : ContinuousOn (fun t ↦ Finset.univ.sup fun p : Fin N × Fin N ↦ g p t) S := by
      refine Finset.induction_on (Finset.univ : Finset (Fin N × Fin N))
        (by simpa using continuousOn_const) fun p A _ ih ↦ ?_
      simpa only [Finset.sup_insert] using (hfn p).sup ih
    exact (NNReal.continuous_coe.comp_continuousOn hsup).congr fun t _ ↦ maxDelay_def c x t
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
    have hempty : (Finset.univ : Finset (Fin N × Fin N)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun p ↦ (Fin.pos p.1).not_ge (Nat.le_of_not_lt hN)⟩
    rw [maxDelay_def, hempty, Finset.sup_empty]; rfl

/-- Maximal velocity-delay defect `D(t)` across all agents, returning `0` when `N ≤ 1`. -/
noncomputable def velDelayDefect {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  if 2 ≤ N then
    ((Finset.univ.sup fun i : Fin N ↦
      ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖).toNNReal : ℝ≥0) : ℝ)
  else 0

/-- Definitional unfolding of `velDelayDefect`. -/
lemma velDelayDefect_def {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    velDelayDefect ψ c x v t =
      if 2 ≤ N then
        ((Finset.univ.sup fun i : Fin N ↦
          ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
            ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
              ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖).toNNReal : ℝ≥0) : ℝ)
      else 0 := by rw [velDelayDefect]

/-- `velDelayDefect` is unconditionally nonnegative. -/
lemma velDelayDefect_nonneg {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ velDelayDefect ψ c x v t := by
  rw [velDelayDefect_def]; split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- `velDelayDefect` vanishes when `N ≤ 1`. -/
lemma velDelayDefect_of_le_one {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (hN : N ≤ 1) :
    velDelayDefect ψ c x v t = 0 := by
  rw [velDelayDefect_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Every agent's weighted velocity-delay average is bounded by `velDelayDefect`. -/
lemma le_velDelayDefect {N d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} (hψ : IsInfluenceFn ψ Lψ)
    (hN : 2 ≤ N) (c : ℝ) (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin N) :
    (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖ ≤
      velDelayDefect ψ c x v t := by
  have hnn : 0 ≤ (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
      ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
        ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖ :=
    mul_nonneg (one_div_nonneg.mpr (one_lt_cast hN).le)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hψ.nonneg (norm_nonneg _)) (norm_nonneg _))
  rw [velDelayDefect_def, ite_eq_left_iff.mpr fun h ↦ absurd hN h]
  let f : Fin N → ℝ≥0 := fun k ↦
    ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase k,
      ψ ‖x j (t - delayTime c (x j) (x k t) t) - x k t‖ *
        ‖v j (t - delayTime c (x j) (x k t) t) - v j t‖).toNNReal
  have hle : f i ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
  dsimp only [f] at hle
  exact (Real.coe_toNNReal _ hnn).symm.trans_le (NNReal.coe_le_coe.mpr hle)

/-- Characterization `velDelayDefect ψ c x v t ≤ r` for `r ≥ 0` and `2 ≤ N`. -/
lemma velDelayDefect_le_iff {N d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} (hψ : IsInfluenceFn ψ Lψ)
    (hN : 2 ≤ N) (c : ℝ) (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {t r : ℝ} (hr : 0 ≤ r) :
    velDelayDefect ψ c x v t ≤ r ↔
      ∀ i : Fin N, (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖ ≤ r := by
  refine ⟨fun h i ↦ (le_velDelayDefect hψ hN c x v t i).trans h, fun h ↦ ?_⟩
  rw [velDelayDefect_def, ite_eq_left_iff.mpr fun h' ↦ absurd hN h']
  exact (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦
    (Real.toNNReal_le_toNNReal_iff hr).mpr (h i))).trans_eq (Real.coe_toNNReal r hr)

/-- `velDelayDefect` vanishes at `t = 0` when `v` is constant on `(-∞, 0]`. -/
lemma velDelayDefect_zero_of_const_on_nonpos {N d : ℕ} (ψ : ℝ → ℝ) (c : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (hv : ∀ j : Fin N, ∀ u ≤ (0 : ℝ), v j u = v j 0) :
    velDelayDefect ψ c x v 0 = 0 := by
  rw [velDelayDefect_def]; split_ifs
  · have hzero : ∀ i : Fin N,
        ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (0 - delayTime c (x j) (x i 0) 0) - x i 0‖ *
            ‖v j (0 - delayTime c (x j) (x i 0) 0) - v j 0‖).toNNReal = 0 := fun i ↦ by
      have hsum : ∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (0 - delayTime c (x j) (x i 0) 0) - x i 0‖ *
            ‖v j (0 - delayTime c (x j) (x i 0) 0) - v j 0‖ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hv j _ (sub_delayTime_le c (x j) (x i 0) 0), sub_self, norm_zero, mul_zero]
      rw [hsum, mul_zero, Real.toNNReal_zero]
    rw [le_antisymm (Finset.sup_le fun i _ ↦ (hzero i).le) bot_le, NNReal.coe_zero]
  · rfl

/-- `D(0) = 0` for a discrete global solution whose initial velocity `v₀` is constant on
`(-∞, 0]`. -/
lemma velDelayDefect_zero_of_const_vel {N d : ℕ} {ψ : ℝ → ℝ} {c : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    (hv₀ : ∀ j : Fin N, ∀ u ≤ (0 : ℝ), v₀ j u = v₀ j 0) :
    velDelayDefect ψ c x v 0 = 0 :=
  velDelayDefect_zero_of_const_on_nonpos ψ c x v fun j u hu ↦ by
    rw [hsol.vel_eq_ic j hu, hsol.vel_eq_ic j le_rfl, hv₀ j u hu]

/-- Continuity of `t ↦ velDelayDefect ψ c x v t` on `S ⊆ (-∞, T]`. -/
lemma continuousOn_velDelayDefect {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ} {S : Set ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hS : S ⊆ Iic T) (hψ : IsInfluenceFn ψ Lψ)
    (hsc : s < c) (hx : ∀ k : Fin N, ∀ u ≤ T, ∀ w ≤ T, ‖x k u - x k w‖ ≤ s * |u - w|)
    (hv : ∀ k : Fin N, ContinuousOn (v k) (Iic T)) :
    ContinuousOn (velDelayDefect ψ c x v) S := by
  by_cases hN : 2 ≤ N
  · have hs0 := lipConst_nonneg_of_Iic (by omega : 0 < N) hx
    have hx_cont : ∀ k : Fin N, ContinuousOn (x k) S := fun k ↦
      (LipschitzOnWith.of_dist_le_mul fun u hu v' hv' ↦ by
        rw [Real.coe_toNNReal s hs0, dist_eq_norm, Real.dist_eq]
        exact hx k u hu v' hv').continuousOn.mono hS
    have hterm : ∀ i j : Fin N, ContinuousOn
        (fun t ↦ ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖) S := fun i j ↦ by
      have hd := continuousOn_delayTime hS hsc (hx j) (hx_cont i)
      have hmaps : MapsTo (fun t ↦ t - delayTime c (x j) (x i t) t) S (Iic T) :=
        fun t ht ↦ (sub_delayTime_le c (x j) (x i t) t).trans (hS ht)
      exact (hψ.continuous_comp_norm.comp_continuousOn (hd.2.sub (hx_cont i))).mul
        (((hv j).comp (continuousOn_id.sub hd.1) hmaps).sub ((hv j).mono hS)).norm
    have hsum : ∀ i : Fin N, ContinuousOn (fun t ↦ ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖) S := fun i ↦ by
      refine Finset.induction_on (Finset.univ.erase i) (by simpa using continuousOn_const)
        fun j A hj ih ↦ ?_
      simp_rw [Finset.sum_insert hj]; exact continuous_add.comp_continuousOn ((hterm i j).prodMk ih)
    let g : Fin N → ℝ → ℝ≥0 := fun i t ↦
      ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖).toNNReal
    have hfn : ∀ i : Fin N, ContinuousOn (g i) S := fun i ↦
      continuous_real_toNNReal.comp_continuousOn (continuousOn_const.mul (hsum i))
    have hsup : ContinuousOn (fun t ↦ Finset.univ.sup fun i : Fin N ↦ g i t) S := by
      refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simpa using continuousOn_const)
        fun i A _ ih ↦ ?_
      simpa only [Finset.sup_insert] using (hfn i).sup ih
    refine (NNReal.continuous_coe.comp_continuousOn hsup).congr fun t _ ↦ ?_
    change velDelayDefect ψ c x v t = ((Finset.univ.sup fun i : Fin N ↦ g i t : ℝ≥0) : ℝ)
    rw [velDelayDefect_def, ite_eq_left_iff.mpr fun h ↦ absurd hN h]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ by
      rw [velDelayDefect_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN]

end FlockingQuantities

section ShrinkageEstimate

private lemma delayTime_eq_of_sol_delay {N d : ℕ} {c t : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {τ : Fin N → Fin N → ℝ → ℝ}
    (hτ : ∀ i j : Fin N, 0 ≤ τ i j t ∧ stateDelayEq c (x j) (x i t) t (τ i j t) ∧
      ∀ τ' : ℝ, 0 ≤ τ' → stateDelayEq c (x j) (x i t) t τ' → τ' = τ i j t)
    (i j : Fin N) : delayTime c (x j) (x i t) t = τ i j t := by
  classical
  have hex : ∃ τ' : ℝ, 0 ≤ τ' ∧ stateDelayEq c (x j) (x i t) t τ' :=
    ⟨τ i j t, (hτ i j).1, (hτ i j).2.1⟩
  rw [delayTime_def, dite_eq_left hex]; exact (hτ i j).2.2 _ hex.choose_spec.1 hex.choose_spec.2

private lemma vel_lipschitzOnWith_of_sol {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hN : 2 ≤ N) (hT : 0 < T)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (hv : InVelSpace s T v) (i : Fin N) :
    LipschitzOnWith (2 * s).toNNReal (v i) (Icc 0 T) := by
  have hs0 : 0 ≤ s := (norm_nonneg (v i T)).trans (hv.norm_le i le_rfl)
  obtain ⟨τ, hτ, hv_deriv⟩ := (hsol.solOn hT).exists_delay
  have hN1 := one_lt_cast hN
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Real.coe_toNNReal (2 * s) (mul_nonneg zero_le_two hs0)]
  refine (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (hv_deriv i) (fun t ht ↦ ?_)
    ht₂ ht₁
  have hτ_ii : τ i i t = 0 :=
    ((hτ i i t ht).2.2 0 le_rfl (stateDelayEq_self_zero c (x i) t)).symm
  have hsum : (∑ j : Fin N, ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t)) =
      ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hτ_ii]; simp
  rw [hsum, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hN1.le)]
  have hnorm_sum : ‖∑ j ∈ Finset.univ.erase i,
      ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t)‖ ≤ ((N : ℝ) - 1) * (2 * s) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, card_erase_fin (by omega : 1 ≤ N) i]))
    rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
    have hv1 := hv.norm_le j (by linarith [ht.2, (hτ i j t ht).1] : t - τ i j t ≤ T)
    have hv2 := hv.norm_le i ht.2
    have hvdiff : ‖v j (t - τ i j t) - v i t‖ ≤ 2 * s :=
      (norm_sub_le (v j (t - τ i j t)) (v i t)).trans (by linarith)
    exact (mul_le_mul (hψ.le_one (norm_nonneg _)) hvdiff (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  calc
    1 / ((N : ℝ) - 1) * ‖∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t)‖
        ≤ 1 / ((N : ℝ) - 1) * (((N : ℝ) - 1) * (2 * s)) :=
      mul_le_mul_of_nonneg_left hnorm_sum (one_div_nonneg.mpr hN1.le)
    _ = 2 * s := by field_simp [hN1.ne']

/-- Along a discrete global solution with `InVelSpace s T v`, `velDiam v` is `4 * s`-Lipschitz on
`[0, T]`. -/
theorem velDiam_lipschitzOnWith {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v)
    (hv : InVelSpace s T v) :
    LipschitzOnWith (4 * s).toNNReal (velDiam v) (Icc 0 T) := by
  by_cases hT : 0 < T
  · by_cases hN : 2 ≤ N
    · have hs0 : 0 ≤ s := (norm_nonneg (v ⟨0, by omega⟩ T)).trans (hv.norm_le ⟨0, by omega⟩ le_rfl)
      have hdiam := lipschitzOnWith_velDiam (mul_nonneg zero_le_two hs0)
        fun i ↦ vel_lipschitzOnWith_of_sol hψ hN hT hsol hv i
      have hconst : (4 * s).toNNReal = 2 * (2 * s).toNNReal := by
        ext
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal (4 * s)
          (mul_nonneg (by norm_num) hs0), Real.coe_toNNReal (2 * s) (mul_nonneg zero_le_two hs0)]
        ring
      rwa [hconst]
    · refine LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ ?_
      have hv0 : ∀ t, velDiam v t = 0 := fun t ↦ by
        rw [velDiam_def]; exact diam_eq_zero_of_le_one (by omega) v t
      simp only [hv0, dist_self]; exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  · refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have heq : t₁ = t₂ := by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    subst heq; simp

private lemma hasDerivAt_norm_sq_euc {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ ‖f u‖ ^ 2) (2 * ⟪f t, f'⟫) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hsl : slope (fun w ↦ ‖f w‖ ^ 2) t = fun u ↦ ⟪f u + f t, slope f t u⟫ := funext fun u ↦ by
    rw [slope_def_field, slope_def_module, inner_smul_right, inv_mul_eq_div]
    congr 1
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (f t) (f u)]; ring
  rw [hsl]
  have hlim : Tendsto (fun u ↦ ⟪f u + f t, slope f t u⟫) (𝓝[≠] t) (𝓝 ⟪f t + f t, f'⟫) :=
    Filter.Tendsto.inner
      ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds)
      hf.tendsto_slope
  rwa [← two_smul ℝ (f t), real_inner_smul_left] at hlim

private lemma hasDerivAt_eq_zero_of_global_min {h : ℝ → ℝ} {h' t : ℝ}
    (hh : HasDerivAt h h' t) (hmin : ∀ u : ℝ, h t ≤ h u) : h' = 0 := by
  have htend : Tendsto (slope h t) (𝓝[≠] t) (𝓝 h') := hh.tendsto_slope
  have hge : 0 ≤ h' := ge_of_tendsto
    (htend.mono_left (nhdsWithin_mono (s := Ioi t) t fun _ hu ↦ ne_of_gt hu))
    (eventually_mem_nhdsWithin.mono fun u hu ↦ by
      rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr (hmin u)) (sub_pos.mpr hu).le)
  have hle : h' ≤ 0 := le_of_tendsto
    (htend.mono_left (nhdsWithin_mono (s := Iio t) t fun _ hu ↦ ne_of_lt hu))
    (eventually_mem_nhdsWithin.mono fun u hu ↦ by
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin u)) (sub_neg.mpr hu).le)
  linarith

private lemma inner_velDeriv_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ) (hN : 2 ≤ N)
    (t : ℝ) (i k : Fin N) (z : EuclideanSpace ℝ (Fin d))
    (hz_eq : z = v i t - v k t) (hz_norm : ‖z‖ = velDiam v t) :
    ⟪(1 / ((N : ℝ) - 1)) • ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ •
          (v j (t - delayTime c (x j) (x i t) t) - v i t), z⟫ ≤
      velDelayDefect ψ c x v t * ‖z‖ +
        (psiMin ψ c x t / ((N : ℝ) - 1)) * ∑ j : Fin N, ⟪v j t - v i t, z⟫ := by
  have hN1 := one_lt_cast hN
  have h1 : ⟪(1 / ((N : ℝ) - 1)) • ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ •
          (v j (t - delayTime c (x j) (x i t) t) - v i t), z⟫ =
      (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ⟪v j (t - delayTime c (x j) (x i t) t) - v i t, z⟫ := by
    rw [real_inner_smul_left, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _)
  have hsplit : ∀ j : Fin N, ⟪v j (t - delayTime c (x j) (x i t) t) - v i t, z⟫ =
      ⟪v j (t - delayTime c (x j) (x i t) t) - v j t, z⟫ + ⟪v j t - v i t, z⟫ := fun j ↦ by
    rw [← inner_add_left]; congr 1; abel
  have hsum1 : (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
      ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
        ⟪v j (t - delayTime c (x j) (x i t) t) - v j t, z⟫ ≤ velDelayDefect ψ c x v t * ‖z‖ := by
    calc
      (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
            ⟪v j (t - delayTime c (x j) (x i t) t) - v j t, z⟫
          ≤ (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
              (ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
                ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖) * ‖z‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (one_div_nonneg.mpr hN1.le)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hψ.nonneg (norm_nonneg _))
      _ = ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
              ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
                ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖) * ‖z‖ := by
            rw [← Finset.sum_mul, mul_assoc]
      _ ≤ velDelayDefect ψ c x v t * ‖z‖ :=
          mul_le_mul_of_nonneg_right (le_velDelayDefect hψ hN c x v t i) (norm_nonneg _)
  have hnonpos : ∀ j : Fin N, ⟪v j t - v i t, z⟫ ≤ 0 := fun j ↦ by
    rw [show v j t - v i t = (v j t - v k t) - z by rw [hz_eq]; abel, inner_sub_left,
      real_inner_self_eq_norm_sq]
    have hcs : ⟪v j t - v k t, z⟫ ≤ ‖v j t - v k t‖ * ‖z‖ := real_inner_le_norm _ _
    have hj : ‖v j t - v k t‖ ≤ ‖z‖ := hz_norm.symm ▸ norm_sub_le_velDiam v t j k
    nlinarith [norm_nonneg z]
  have hsum_erase : (∑ j ∈ Finset.univ.erase i, ⟪v j t - v i t, z⟫) =
      ∑ j : Fin N, ⟪v j t - v i t, z⟫ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, inner_zero_left,
      zero_add]
  have hsum2 : (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
      ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ * ⟪v j t - v i t, z⟫ ≤
      (psiMin ψ c x t / ((N : ℝ) - 1)) * ∑ j : Fin N, ⟪v j t - v i t, z⟫ := by
    calc
      (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ * ⟪v j t - v i t, z⟫
          ≤ (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
              psiMin ψ c x t * ⟪v j t - v i t, z⟫ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonpos_right (psiMin_le_eval ψ c x t i j) (hnonpos j))
              (one_div_nonneg.mpr hN1.le)
      _ = (psiMin ψ c x t / ((N : ℝ) - 1)) * ∑ j : Fin N, ⟪v j t - v i t, z⟫ := by
            rw [← Finset.mul_sum, hsum_erase]; ring
  rw [h1]; simp_rw [hsplit, mul_add, Finset.sum_add_distrib, mul_add]
  exact add_le_add hsum1 hsum2

/-- Velocity-diameter differential inequality (`lem:shrinkage`). -/
theorem ae_hasDerivAt_velDiam_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ N) (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (hv : ∀ T ≥ 0, InVelSpace s T v) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      ∃ dv' : ℝ, HasDerivAt (velDiam v) dv' t ∧
        dv' ≤ -((N : ℝ) / ((N : ℝ) - 1)) * psiMin ψ c x t * velDiam v t +
          2 * velDelayDefect ψ c x v t := by
  have hdiff_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), DifferentiableAt ℝ (velDiam v) t := by
    let Bad : Set ℝ := {t : ℝ | 0 < t ∧ ¬ DifferentiableAt ℝ (velDiam v) t}
    have hBad_null : ∀ k : ℕ, volume (Bad ∩ Ioo (0 : ℝ) ((k : ℝ) + 1)) = 0 := fun k ↦ by
      let T : ℝ := (k : ℝ) + 1
      have hlip := velDiam_lipschitzOnWith hψ hsol (hv T (by positivity))
      let g : ℝ → ℝ := fun t ↦ velDiam v t + 4 * s * t
      have hg_mono : MonotoneOn g (Icc 0 T) := fun a ha b hb hab ↦ by
        have hdist := hlip.dist_le_mul a ha b hb
        rw [Real.coe_toNNReal (4 * s) (mul_nonneg (by norm_num) hs0), Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hdist
        have hsub : velDiam v a - velDiam v b ≤ 4 * s * (b - a) := (le_abs_self _).trans hdist
        dsimp [g]; linarith
      have hnull_k : volume ({t : ℝ | t ∈ Icc 0 T ∧ ¬ DifferentiableWithinAt ℝ g (Icc 0 T) t}) =
          0 := by
        have hae := hg_mono.ae_differentiableWithinAt_of_mem
        rw [ae_iff] at hae; convert hae using 2; ext t; simp [not_imp, and_assoc]
      refine measure_mono_null (fun t ht ↦ ?_) hnull_k
      obtain ⟨htBad, htIoo⟩ := ht
      refine ⟨Ioo_subset_Icc_self htIoo, fun hdg ↦ htBad.2 ?_⟩
      have hdgAt := hdg.differentiableAt (Icc_mem_nhds htIoo.1 htIoo.2)
      rw [show velDiam v = fun u ↦ g u - 4 * s * u by ext u; dsimp [g]; ring]
      exact hdgAt.sub (differentiableAt_id.const_mul (4 * s))
    have hBad_eq : Bad = ⋃ k : ℕ, Bad ∩ Ioo (0 : ℝ) ((k : ℝ) + 1) := by
      ext t; simp only [mem_iUnion, mem_inter_iff, mem_Ioo, Bad, mem_ofPred_eq]
      exact ⟨fun ⟨ht0, hnd⟩ ↦ let ⟨k, hk⟩ := exists_nat_gt t; ⟨k, ⟨ht0, hnd⟩, ht0, by linarith⟩,
        fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    have hsub : {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ (velDiam v) t)} = Bad := by
      ext t; simp [Bad, not_imp]
    rw [hsub, hBad_eq]; exact measure_iUnion_null hBad_null
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hdiff_ae] with t ht0 hdiff
  have htpos : 0 < t := ht0
  let dv' : ℝ := deriv (velDiam v) t
  have hdv : HasDerivAt (velDiam v) dv' t := hdiff.hasDerivAt
  refine ⟨dv', hdv, ?_⟩
  let T : ℝ := t + 1
  obtain ⟨τ, hτ, hv_deriv⟩ := (hsol.solOn (by positivity : 0 < T)).exists_delay
  have hmem_T : t ∈ Icc 0 T := ⟨htpos.le, by linarith⟩
  have hτ_eq := delayTime_eq_of_sol_delay (fun i j ↦ hτ i j t hmem_T)
  have hvi_deriv : ∀ i : Fin N, HasDerivAt (v i)
      ((1 / ((N : ℝ) - 1)) • ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ •
          (v j (t - delayTime c (x j) (x i t) t) - v i t)) t := fun i ↦ by
    have h1 := (hv_deriv i t hmem_T).hasDerivAt (Icc_mem_nhds htpos (by linarith))
    have hτ_ii : τ i i t = 0 :=
      ((hτ i i t hmem_T).2.2 0 le_rfl (stateDelayEq_self_zero c (x i) t)).symm
    have hsum : (∑ j : Fin N, ψ ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t)) =
        ∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ •
            (v j (t - delayTime c (x j) (x i t) t) - v i t) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hτ_ii]
      simp only [sub_zero, sub_self, smul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hτ_eq i j]
    rwa [hsum] at h1
  obtain ⟨i, k, hik⟩ := exists_eq_velDiam (by omega : 0 < N) v t
  rcases (velDiam_nonneg v t).eq_or_lt with h0 | hpos
  · have hdv0 : dv' = 0 :=
      hasDerivAt_eq_zero_of_global_min hdv fun u ↦ h0.symm ▸ velDiam_nonneg v u
    rw [hdv0, ← h0, mul_zero, zero_add]
    exact mul_nonneg zero_le_two (velDelayDefect_nonneg ψ c x v t)
  · let vi' : EuclideanSpace ℝ (Fin d) :=
      (1 / ((N : ℝ) - 1)) • ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ •
          (v j (t - delayTime c (x j) (x i t) t) - v i t)
    let vk' : EuclideanSpace ℝ (Fin d) :=
      (1 / ((N : ℝ) - 1)) • ∑ j ∈ Finset.univ.erase k,
        ψ ‖x j (t - delayTime c (x j) (x k t) t) - x k t‖ •
          (v j (t - delayTime c (x j) (x k t) t) - v k t)
    have hsq1 : HasDerivAt (fun u ↦ velDiam v u ^ 2) (2 * velDiam v t * dv') t := by
      convert hdv.mul hdv using 1
      · ext u; change velDiam v u ^ 2 = velDiam v u * velDiam v u; ring
      · ring
    have hsq2 : HasDerivAt (fun u ↦ ‖v i u - v k u‖ ^ 2) (2 * ⟪v i t - v k t, vi' - vk'⟫) t :=
      hasDerivAt_norm_sq_euc ((hvi_deriv i).sub (hvi_deriv k))
    have hzero : 2 * velDiam v t * dv' - 2 * ⟪v i t - v k t, vi' - vk'⟫ = 0 :=
      hasDerivAt_eq_zero_of_global_min (hsq1.sub hsq2) fun u ↦ by
        change velDiam v t ^ 2 - ‖v i t - v k t‖ ^ 2 ≤ velDiam v u ^ 2 - ‖v i u - v k u‖ ^ 2
        rw [← hik, sub_self, sub_nonneg]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_velDiam v u i k) 2
    have hdv_mul : velDiam v t * dv' = ⟪vi' - vk', v i t - v k t⟫ := by
      rw [real_inner_comm]; linarith
    let z : EuclideanSpace ℝ (Fin d) := v i t - v k t
    have hi_term := inner_velDeriv_le (c := c) (x := x) hψ hN t i k z rfl hik.symm
    have hk_term : -⟪vk', z⟫ ≤ velDelayDefect ψ c x v t * ‖z‖ +
        (psiMin ψ c x t / ((N : ℝ) - 1)) * ∑ j : Fin N, ⟪v j t - v k t, -z⟫ := by
      have hk := inner_velDeriv_le (c := c) (x := x) hψ hN t k i (-z) (by dsimp [z]; abel)
        (by rw [norm_neg]; exact hik.symm)
      rw [norm_neg] at hk; rwa [← inner_neg_right]
    have hsum_comb : (∑ j : Fin N, ⟪v j t - v i t, z⟫) +
        (∑ j : Fin N, ⟪v j t - v k t, -z⟫) = -(N : ℝ) * ‖z‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ j : Fin N, ⟪v j t - v i t, z⟫ + ⟪v j t - v k t, -z⟫ = -‖z‖ ^ 2 := fun j ↦ by
        rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
          show (v j t - v i t) - (v j t - v k t) = -z by dsimp [z]; abel,
          inner_neg_left, real_inner_self_eq_norm_sq]
      simp_rw [hpt]; simp
    have hcomb : velDiam v t * dv' ≤ velDiam v t *
        (-((N : ℝ) / ((N : ℝ) - 1)) * psiMin ψ c x t * velDiam v t +
          2 * velDelayDefect ψ c x v t) := by
      calc
        velDiam v t * dv' = ⟪vi', z⟫ + -⟪vk', z⟫ := by rw [hdv_mul, inner_sub_left]; ring
        _ ≤ (velDelayDefect ψ c x v t * ‖z‖ +
              (psiMin ψ c x t / ((N : ℝ) - 1)) * ∑ j : Fin N, ⟪v j t - v i t, z⟫) +
            (velDelayDefect ψ c x v t * ‖z‖ +
              (psiMin ψ c x t / ((N : ℝ) - 1)) * ∑ j : Fin N, ⟪v j t - v k t, -z⟫) :=
            add_le_add hi_term hk_term
        _ = (psiMin ψ c x t / ((N : ℝ) - 1)) * (-(N : ℝ) * ‖z‖ ^ 2) +
              2 * velDelayDefect ψ c x v t * ‖z‖ := by rw [← hsum_comb]; ring
        _ = velDiam v t * (-((N : ℝ) / ((N : ℝ) - 1)) * psiMin ψ c x t * velDiam v t +
              2 * velDelayDefect ψ c x v t) := by rw [← hik]; ring
    exact le_of_mul_le_mul_left hcomb hpos

end ShrinkageEstimate

section DelayDefectEstimate

private lemma measurable_indicator_delayTime_on_Icc {N d : ℕ} {ψ : ℝ → ℝ} {c T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) (i j : Fin N) :
    Measurable (Set.indicator (Icc 0 T) (fun u ↦ delayTime c (x j) (x i u) u)) := by
  let τf : ℝ → ℝ := fun u ↦ delayTime c (x j) (x i u) u
  obtain ⟨τ, hτ, _⟩ := hsol.exists_delay
  have hτ_eq : ∀ u ∈ Icc 0 T, τf u = τ i j u :=
    fun u hu ↦ delayTime_eq_of_sol_delay (fun a b ↦ hτ a b u hu) i j
  refine measurable_of_Iic fun M ↦ ?_
  have hmeas_inter : MeasurableSet (Icc 0 T ∩ τf ⁻¹' Iic M) := by
    by_cases hM : 0 ≤ M
    · let K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 M
      let F : ℝ × ℝ → ℝ := fun p ↦ c * p.2 - ‖x j (p.1 - p.2) - x i p.1‖
      have hcont_F : ContinuousOn F K :=
        (continuousOn_const.mul continuousOn_snd).sub
          (((hsol.continuousOn_pos j).comp (continuousOn_fst.sub continuousOn_snd) fun p hp ↦ by
            have hp1 := mem_Icc.mp (mem_prod.mp hp).1; have hp2 := mem_Icc.mp (mem_prod.mp hp).2
            change p.1 - p.2 ≤ T; linarith [hp1.2, hp2.1]).sub
            ((hsol.continuousOn_pos i).comp continuousOn_fst fun p hp ↦
              (mem_Icc.mp (mem_prod.mp hp).1).2)).norm
      let Z : Set (ℝ × ℝ) := K ∩ F ⁻¹' {0}
      have hZ_comp : IsCompact Z :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
          (hcont_F.preimage_isClosed_of_isClosed (isCompact_Icc.prod isCompact_Icc).isClosed
            isClosed_singleton) inter_subset_left
      have himg_eq : Icc 0 T ∩ τf ⁻¹' Iic M = Prod.fst '' Z := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_image, Prod.exists, Z, K, F,
          mem_prod, mem_singleton_iff]
        constructor
        · rintro ⟨hu, huM⟩
          refine ⟨u, τf u, ⟨⟨hu, delayTime_nonneg _ _ _ _, huM⟩, ?_⟩, rfl⟩
          have hst := (hτ i j u hu).2.1; rw [← hτ_eq u hu, stateDelayEq_iff] at hst
          rw [norm_sub_rev, ← hst, sub_self]
        · rintro ⟨u', r, ⟨⟨hu', hr0, hrM⟩, hF⟩, rfl⟩
          have hst : stateDelayEq c (x j) (x i u') u' r := by
            rw [stateDelayEq_iff, norm_sub_rev]; exact sub_eq_zero.mp hF
          exact ⟨hu', by rw [hτ_eq u' hu', ← (hτ i j u' hu').2.2 r hr0 hst]; exact hrM⟩
      rw [himg_eq]; exact (hZ_comp.image continuous_fst).isClosed.measurableSet
    · have hempty : Icc 0 T ∩ τf ⁻¹' Iic M = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          not_and]; intro _; linarith [delayTime_nonneg c (x j) (x i u) u]
      rw [hempty]; exact MeasurableSet.empty
  by_cases hM : 0 ≤ M
  · have hpre : (Set.indicator (Icc 0 T) τf) ⁻¹' Iic M = (Icc 0 T ∩ τf ⁻¹' Iic M) ∪ (Icc 0 T)ᶜ := by
      ext u; by_cases hu : u ∈ Icc 0 T <;> simp [hu, hM]
    rw [hpre]; exact hmeas_inter.union measurableSet_Icc.compl
  · have hpre : (Set.indicator (Icc 0 T) τf) ⁻¹' Iic M = Icc 0 T ∩ τf ⁻¹' Iic M := by
      ext u; by_cases hu : u ∈ Icc 0 T <;> simp [hu, hM]
    rw [hpre]; exact hmeas_inter

private lemma integrableOn_velDelayDefect_on_Icc {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hT : 0 < T)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (hv : InVelSpace s T v) :
    IntegrableOn (velDelayDefect ψ c x v) (Icc 0 T) volume := by
  have hsolT := hsol.solOn hT
  let τg : Fin N → Fin N → ℝ → ℝ :=
    fun i j ↦ Set.indicator (Icc 0 T) (fun u ↦ delayTime c (x j) (x i u) u)
  let xT : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun k w ↦ x k (min w T)
  let vT : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun k w ↦ v k (min w T)
  have hxT_cont : ∀ k : Fin N, Continuous (xT k) := fun k ↦
    continuousOn_univ.mp ((hsolT.continuousOn_pos k).comp
      (continuous_id.min continuous_const).continuousOn fun w _ ↦ min_le_right w T)
  have hvT_cont : ∀ k : Fin N, Continuous (vT k) := fun k ↦
    continuousOn_univ.mp ((hsolT.continuousOn_vel k).comp
      (continuous_id.min continuous_const).continuousOn fun w _ ↦ min_le_right w T)
  let Fterm : Fin N → Fin N → ℝ × ℝ → ℝ := fun i j p ↦
    ψ ‖xT j (p.1 - p.2) - xT i p.1‖ * ‖vT j (p.1 - p.2) - vT j p.1‖
  have hterm_meas : ∀ i j : Fin N, Measurable (fun u ↦ Fterm i j (u, τg i j u)) := fun i j ↦
    ((hψ.continuous_comp_norm.comp
      (((hxT_cont j).comp (continuous_fst.sub continuous_snd)).sub
        ((hxT_cont i).comp continuous_fst))).mul
      (((hvT_cont j).comp (continuous_fst.sub continuous_snd)).sub
        ((hvT_cont j).comp continuous_fst)).norm).measurable.comp
      (measurable_id.prodMk (measurable_indicator_delayTime_on_Icc hsolT i j))
  have hsum_meas : ∀ i : Fin N, Measurable (fun u ↦ ∑ j ∈ Finset.univ.erase i,
      Fterm i j (u, τg i j u)) := fun i ↦ by
    refine Finset.induction_on (Finset.univ.erase i) (by simp [measurable_const])
      fun j A hj ih ↦ ?_
    simp_rw [Finset.sum_insert hj]
    exact continuous_add.measurable.comp ((hterm_meas i j).prodMk ih)
  let G : Fin N → ℝ → ℝ≥0 := fun i u ↦
    ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, Fterm i j (u, τg i j u)).toNNReal
  have hsup_meas : Measurable (fun u ↦ Finset.univ.sup fun i : Fin N ↦ G i u) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp [measurable_const])
      fun i A _ ih ↦ ?_
    simp_rw [Finset.sup_insert]
    exact continuous_sup.measurable.comp
      ((continuous_real_toNNReal.measurable.comp (measurable_const.mul (hsum_meas i))).prodMk ih)
  let Dmeas : ℝ → ℝ := fun u ↦ ((Finset.univ.sup fun i : Fin N ↦ G i u : ℝ≥0) : ℝ)
  have heq : EqOn (velDelayDefect ψ c x v) Dmeas (Icc 0 T) := fun u hu ↦ by
    rw [velDelayDefect_def, ite_eq_left_iff.mpr fun h ↦ absurd hN h]
    refine congrArg (fun f : Fin N → ℝ≥0 ↦ ((Finset.univ.sup f : ℝ≥0) : ℝ)) (funext fun i ↦ ?_)
    dsimp only [G, Fterm]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hτ_u : τg i j u = delayTime c (x j) (x i u) u := Set.indicator_of_mem hu _
    dsimp only [xT, vT]
    rw [show min (u - τg i j u) T = u - delayTime c (x j) (x i u) u by
      rw [hτ_u]; exact min_eq_left ((sub_delayTime_le c (x j) (x i u) u).trans hu.2),
      min_eq_left hu.2]
  have hbound : ∀ u ∈ Icc 0 T, ‖Dmeas u‖ ≤ 2 * s := fun u hu ↦ by
    rw [← heq hu, Real.norm_of_nonneg (velDelayDefect_nonneg ψ c x v u),
      velDelayDefect_le_iff hψ hN c x v (mul_nonneg zero_le_two hs0)]
    intro i; have hN1 := one_lt_cast hN
    have hsum_le : ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (u - delayTime c (x j) (x i u) u) - x i u‖ *
          ‖v j (u - delayTime c (x j) (x i u) u) - v j u‖ ≤ ((N : ℝ) - 1) * (2 * s) :=
      (Finset.sum_le_sum fun j _ ↦ by
        have hv1 := hv.norm_le j ((sub_delayTime_le c (x j) (x i u) u).trans hu.2)
        have hv2 := hv.norm_le j hu.2
        have hvn : ‖v j (u - delayTime c (x j) (x i u) u) - v j u‖ ≤ 2 * s :=
          (norm_sub_le (v j (u - delayTime c (x j) (x i u) u)) (v j u)).trans (by linarith)
        exact (mul_le_mul (hψ.le_one (norm_nonneg _)) hvn (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, card_erase_fin (by omega : 1 ≤ N) i])
    calc (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
            ψ ‖x j (u - delayTime c (x j) (x i u) u) - x i u‖ *
              ‖v j (u - delayTime c (x j) (x i u) u) - v j u‖
          ≤ (1 / ((N : ℝ) - 1)) * (((N : ℝ) - 1) * (2 * s)) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hN1.le)
      _ = 2 * s := by field_simp [hN1.ne']
  have hD_int : IntegrableOn Dmeas (Icc 0 T) volume :=
    (integrableOn_const (C := 2 * s) (hs := by simp [Real.volume_Icc])).mono'
      (NNReal.continuous_coe.measurable.comp hsup_meas).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hbound)
  exact hD_int.congr_fun heq.symm measurableSet_Icc

private lemma integral_eq_sub_of_hasDerivWithinAt_lip {d : ℕ} {C : ℝ≥0} {m t T : ℝ}
    {f f' : ℝ → EuclideanSpace ℝ (Fin d)} (hm : 0 ≤ m) (hmt : m ≤ t) (ht : t ≤ T)
    (hf_lip : LipschitzOnWith C f (Icc 0 T))
    (hf_deriv : ∀ u ∈ Icc 0 T, HasDerivWithinAt f (f' u) (Icc 0 T) u) :
    IntervalIntegrable f' volume m t ∧ ∫ u in m..t, f' u = f t - f m := by
  have hint : IntervalIntegrable f' volume m t := by
    have hsub : uIcc m t ⊆ Icc 0 T := by rw [uIcc_of_le hmt]; exact Icc_subset_Icc hm ht
    have hcoord : ∀ r : Fin d, IntervalIntegrable (fun u ↦ f' u r) volume m t := fun r ↦ by
      let g : ℝ → ℝ := fun u ↦ f u r
      have hg_lip : LipschitzOnWith C g (uIcc m t) :=
        LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ by
          rw [Real.dist_eq]
          have hp : |(f u₁ - f u₂) r| ≤ ‖f u₁ - f u₂‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f u₁ - f u₂) r
          exact hp.trans (hf_lip.dist_le_mul u₁ (hsub hu₁) u₂ (hsub hu₂))
      obtain ⟨p, q, hp, hq, hgpq⟩ :=
        hg_lip.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
      refine (hp.intervalIntegrable_deriv.sub hq.intervalIntegrable_deriv).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (by simp [uIoc])]
      filter_upwards [hp.ae_differentiableWithinAt_of_mem, hq.ae_differentiableWithinAt_of_mem,
        (by simp [ae_iff, measure_singleton] : ∀ᵐ u, u ≠ t)] with u hp_u hq_u hne hu_Ioc
      rw [uIoc_of_le hmt, mem_Ioc] at hu_Ioc
      have hu_Ioo : u ∈ Ioo m t := ⟨hu_Ioc.1, lt_of_le_of_ne hu_Ioc.2 hne⟩
      have hu_Icc : u ∈ uIcc m t := uIcc_of_le hmt ▸ Ioo_subset_Icc_self hu_Ioo
      have hnhds_mt : uIcc m t ∈ 𝓝 u := uIcc_of_le hmt ▸ Icc_mem_nhds hu_Ioo.1 hu_Ioo.2
      have hfAt := (hf_deriv u (hsub hu_Icc)).hasDerivAt
        (Icc_mem_nhds (hm.trans_lt hu_Ioo.1) (hu_Ioo.2.trans_le ht))
      have hderiv_eq := ((EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp_hasDerivAt u hfAt).deriv
      change deriv g u = f' u r at hderiv_eq
      rw [hgpq] at hderiv_eq; change deriv p u - deriv q u = f' u r
      rw [← (((hp_u hu_Icc).differentiableAt hnhds_mt).hasDerivAt.sub
        ((hq_u hu_Icc).differentiableAt hnhds_mt).hasDerivAt).deriv]
      exact hderiv_eq
    have heq : f' = fun u ↦ ∑ r : Fin d, f' u r • EuclideanSpace.single r (1 : ℝ) := by
      ext u s; simp [Pi.single_apply]
    rw [heq]
    have hIoc : IntegrableOn (fun u ↦ ∑ r : Fin d, f' u r • EuclideanSpace.single r (1 : ℝ))
        (Ioc m t) volume := by
      refine Finset.induction_on (Finset.univ : Finset (Fin d)) (by simp) fun r A hr ih ↦ ?_
      simp only [Finset.sum_insert hr]
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hmt).mp
        (hcoord r)).smul_const _).add ih
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hmt).mpr hIoc
  refine ⟨hint, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hmt
    (hf_lip.continuousOn.mono (Icc_subset_Icc hm ht))
    (fun u hu ↦ ((hf_deriv u (Icc_subset_Icc hm ht (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds (hm.trans_lt hu.1) (hu.2.trans_le ht))).hasDerivWithinAt) hint⟩

/-- Integral bound on `velDelayDefect` (`lem:D`). -/
theorem velDelayDefect_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s Lv0 : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hLv0 : 0 ≤ Lv0)
    (hv₀_lip : ∀ i : Fin N, ∀ t₁ ≤ (0 : ℝ), ∀ t₂ ≤ (0 : ℝ),
      ‖v₀ i t₁ - v₀ i t₂‖ ≤ Lv0 * |t₁ - t₂|)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (hv : ∀ T ≥ 0, InVelSpace s T v) :
    ∀ t ≥ (0 : ℝ), velDelayDefect ψ c x v t ≤
      Lv0 * max (-(t - maxDelay c x t)) 0 +
        (∫ u in max (t - maxDelay c x t) 0..t, velDelayDefect ψ c x v u) +
        (∫ u in max (t - maxDelay c x t) 0..t, velDiam v u) := by
  intro t ht0
  let a : ℝ := max (t - maxDelay c x t) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hat : a ≤ t := max_le (sub_le_self t (maxDelay_nonneg c x t)) ht0
  by_cases hN : 2 ≤ N
  · let T : ℝ := max t 1
    have hT : 0 < T := by positivity
    have htT : t ≤ T := le_max_left t 1
    have hD_int_at : IntervalIntegrable (velDelayDefect ψ c x v) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
        ((integrableOn_velDelayDefect_on_Icc hN hψ hs0 hT hsol (hv T hT.le)).mono_set
          (Icc_subset_Icc ha0 htT))
    have hdv_int_at : IntervalIntegrable (velDiam v) volume a t :=
      ((velDiam_continuousOn fun k ↦ ((hv T hT.le).continuousOn k).mono Icc_subset_Iic_self).mono
        (uIcc_of_le hat ▸ Icc_subset_Icc ha0 htT)).intervalIntegrable
    obtain ⟨τ, hτ, hv_deriv⟩ := (hsol.solOn hT).exists_delay
    have hτ_eq : ∀ u ∈ Icc 0 T, ∀ p q : Fin N, delayTime c (x q) (x p u) u = τ p q u :=
      fun u hu p q ↦ delayTime_eq_of_sol_delay (fun a' b' ↦ hτ a' b' u hu) p q
    have hN1 := one_lt_cast hN
    have hv_lip : ∀ j : Fin N, LipschitzOnWith (2 * s).toNNReal (v j) (Icc 0 T) :=
      fun j ↦ vel_lipschitzOnWith_of_sol hψ hN hT hsol (hv T hT.le) j
    have hagent : ∀ i j : Fin N, ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖ ≤
        Lv0 * max (-(t - maxDelay c x t)) 0 + (∫ u in a..t, velDelayDefect ψ c x v u) +
          (∫ u in a..t, velDiam v u) := by
      intro i j
      let τij : ℝ := delayTime c (x j) (x i t) t
      let m : ℝ := max (t - τij) 0
      have hm0 : 0 ≤ m := le_max_right _ _
      have hmt : m ≤ t := max_le (sub_delayTime_le c (x j) (x i t) t) ht0
      have ham : a ≤ m := max_le
        ((sub_le_sub_left (delayTime_le_maxDelay c x t i j) t).trans (le_max_left _ _))
        (le_max_right _ _)
      have hp1 : ‖v j (t - τij) - v j m‖ ≤ Lv0 * max (-(t - maxDelay c x t)) 0 := by
        dsimp only [m]; by_cases hneg : t - τij ≤ 0
        · rw [max_eq_right hneg, hsol.vel_eq_ic j hneg, hsol.vel_eq_ic j le_rfl]
          have h1 := hv₀_lip j (t - τij) hneg 0 le_rfl
          rw [sub_zero, abs_of_nonpos hneg] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            ((neg_le_neg (sub_le_sub_left (delayTime_le_maxDelay c x t i j) t)).trans
              (le_max_left _ _)) hLv0)
        · rw [max_eq_left (le_of_not_ge hneg), sub_self, norm_zero]
          exact mul_nonneg hLv0 (le_max_right _ _)
      let vj' : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦
        (1 / ((N : ℝ) - 1)) • ∑ l : Fin N,
          ψ ‖x l (u - τ j l u) - x j u‖ • (v l (u - τ j l u) - v j u)
      obtain ⟨hvj'_int, hvj'_ftc⟩ :=
        integral_eq_sub_of_hasDerivWithinAt_lip hm0 hmt htT (hv_lip j) (hv_deriv j)
      have hvj'_bound : ∀ u ∈ Icc 0 T, ‖vj' u‖ ≤ velDelayDefect ψ c x v u + velDiam v u := by
        intro u hu
        have hτ_jj : τ j j u = 0 :=
          ((hτ j j u hu).2.2 0 le_rfl (stateDelayEq_self_zero c (x j) u)).symm
        let w : Fin N → ℝ := fun l ↦ u - delayTime c (x l) (x j u) u
        have hsum : (∑ l : Fin N, ψ ‖x l (u - τ j l u) - x j u‖ • (v l (u - τ j l u) - v j u)) =
            ∑ l ∈ Finset.univ.erase j, ψ ‖x l (w l) - x j u‖ • (v l (w l) - v j u) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hτ_jj]
          simp only [sub_zero, sub_self, smul_zero, zero_add]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← hτ_eq u hu j l]
        dsimp only [vj']; rw [hsum, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hN1.le)]
        have hnorm_le : ‖∑ l ∈ Finset.univ.erase j,
              ψ ‖x l (w l) - x j u‖ • (v l (w l) - v j u)‖ ≤
            ∑ l ∈ Finset.univ.erase j, ψ ‖x l (w l) - x j u‖ * ‖v l (w l) - v l u‖ +
            ∑ l ∈ Finset.univ.erase j, ψ ‖x l (w l) - x j u‖ * ‖v l u - v j u‖ := by
          rw [← Finset.sum_add_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _)), ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hψ.nonneg (norm_nonneg _))
          calc ‖v l (w l) - v j u‖ = ‖(v l (w l) - v l u) + (v l u - v j u)‖ := by congr 1; abel
            _ ≤ ‖v l (w l) - v l u‖ + ‖v l u - v j u‖ := norm_add_le _ _
        have hterm2 : (1 / ((N : ℝ) - 1)) * ∑ l ∈ Finset.univ.erase j,
            ψ ‖x l (w l) - x j u‖ * ‖v l u - v j u‖ ≤ velDiam v u := by
          have hsum2 : ∑ l ∈ Finset.univ.erase j, ψ ‖x l (w l) - x j u‖ * ‖v l u - v j u‖ ≤
              ((N : ℝ) - 1) * velDiam v u :=
            (Finset.sum_le_sum fun l _ ↦ (mul_le_mul (hψ.le_one (norm_nonneg _))
              (norm_sub_le_velDiam v u l j) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul _)).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul, card_erase_fin (by omega : 1 ≤ N) j])
          calc (1 / ((N : ℝ) - 1)) * ∑ l ∈ Finset.univ.erase j,
                  ψ ‖x l (w l) - x j u‖ * ‖v l u - v j u‖
                ≤ (1 / ((N : ℝ) - 1)) * (((N : ℝ) - 1) * velDiam v u) :=
              mul_le_mul_of_nonneg_left hsum2 (one_div_nonneg.mpr hN1.le)
            _ = velDiam v u := by field_simp [hN1.ne']
        calc 1 / ((N : ℝ) - 1) * ‖∑ l ∈ Finset.univ.erase j,
                ψ ‖x l (w l) - x j u‖ • (v l (w l) - v j u)‖
              ≤ (1 / ((N : ℝ) - 1) * ∑ l ∈ Finset.univ.erase j,
                  ψ ‖x l (w l) - x j u‖ * ‖v l (w l) - v l u‖) +
                (1 / ((N : ℝ) - 1) * ∑ l ∈ Finset.univ.erase j,
                  ψ ‖x l (w l) - x j u‖ * ‖v l u - v j u‖) := by
                rw [← mul_add]; exact mul_le_mul_of_nonneg_left hnorm_le (one_div_nonneg.mpr hN1.le)
          _ ≤ velDelayDefect ψ c x v u + velDiam v u :=
                add_le_add (le_velDelayDefect hψ hN c x v u j) hterm2
      have hD_int_mt := hD_int_at.mono_set (by
        rw [uIcc_of_le hmt, uIcc_of_le hat]; exact Icc_subset_Icc_left ham)
      have hdv_int_mt := hdv_int_at.mono_set (by
        rw [uIcc_of_le hmt, uIcc_of_le hat]; exact Icc_subset_Icc_left ham)
      have hp2 : ‖v j m - v j t‖ ≤
          (∫ u in a..t, velDelayDefect ψ c x v u) + (∫ u in a..t, velDiam v u) := by
        rw [norm_sub_rev, ← hvj'_ftc]
        have h1 : ‖∫ u in m..t, vj' u‖ ≤ ∫ u in m..t, ‖vj' u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hmt
        have h2 := intervalIntegral.integral_mono_on hmt hvj'_int.norm (hD_int_mt.add hdv_int_mt)
          fun u hu ↦ hvj'_bound u (Icc_subset_Icc hm0 htT hu)
        have h3 := intervalIntegral.integral_add hD_int_mt hdv_int_mt
        have h4 := intervalIntegral.integral_mono_interval ham hmt le_rfl
          (Eventually.of_forall fun u ↦ velDelayDefect_nonneg ψ c x v u) hD_int_at
        have h5 := intervalIntegral.integral_mono_interval ham hmt le_rfl
          (Eventually.of_forall fun u ↦ velDiam_nonneg v u) hdv_int_at
        linarith
      calc ‖v j (t - τij) - v j t‖ = ‖(v j (t - τij) - v j m) + (v j m - v j t)‖ := by congr 1; abel
        _ ≤ ‖v j (t - τij) - v j m‖ + ‖v j m - v j t‖ := norm_add_le _ _
        _ ≤ Lv0 * max (-(t - maxDelay c x t)) 0 + (∫ u in a..t, velDelayDefect ψ c x v u) +
              (∫ u in a..t, velDiam v u) := by linarith [hp1, hp2]
    let R : ℝ := Lv0 * max (-(t - maxDelay c x t)) 0 +
      (∫ u in a..t, velDelayDefect ψ c x v u) + (∫ u in a..t, velDiam v u)
    have hRHS_nonneg : 0 ≤ R := add_nonneg (add_nonneg (mul_nonneg hLv0 (le_max_right _ _))
      (intervalIntegral.integral_nonneg hat fun u _ ↦ velDelayDefect_nonneg ψ c x v u))
      (intervalIntegral.integral_nonneg hat fun u _ ↦ velDiam_nonneg v u)
    rw [velDelayDefect_le_iff hψ hN c x v hRHS_nonneg]; intro i
    have hsum_le : ∑ j ∈ Finset.univ.erase i,
        ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
          ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖ ≤ ((N : ℝ) - 1) * R :=
      (Finset.sum_le_sum fun j _ ↦ (mul_le_mul (hψ.le_one (norm_nonneg _)) (hagent i j)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, card_erase_fin (by omega : 1 ≤ N) i])
    calc (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
            ψ ‖x j (t - delayTime c (x j) (x i t) t) - x i t‖ *
              ‖v j (t - delayTime c (x j) (x i t) t) - v j t‖
          ≤ (1 / ((N : ℝ) - 1)) * (((N : ℝ) - 1) * R) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hN1.le)
      _ = R := by field_simp [hN1.ne']
  · have hN1 : N ≤ 1 := by omega
    rw [velDelayDefect_of_le_one ψ c x v t hN1]
    have hdv_nonneg : 0 ≤ ∫ u in a..t, velDiam v u :=
      intervalIntegral.integral_nonneg hat fun _ _ ↦ velDiam_nonneg v _
    have hD_zero : ∫ u in a..t, velDelayDefect ψ c x v u = 0 := by
      simp_rw [velDelayDefect_of_le_one ψ c x v _ hN1, intervalIntegral.integral_zero]
    rw [hD_zero, add_zero]; exact add_nonneg (mul_nonneg hLv0 (le_max_right _ _)) hdv_nonneg

end DelayDefectEstimate

section ExponentialDecay

private lemma hasDerivAt_real_exp (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let B : ℝ := Real.exp x
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / (B + 1)),
    lt_min zero_lt_one (div_pos hc (by positivity)), fun {h} hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have hh1 : ‖(h : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hh.trans_le (min_le_left _ _)).le
  have hre : Real.exp (x + h) - Real.exp x - h • Real.exp x =
      (Complex.exp ((x : ℂ) + (h : ℂ)) - Complex.exp (x : ℂ) -
        (h : ℂ) * Complex.exp (x : ℂ)).re := by
    rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_add, Complex.exp_ofReal_re,
      Complex.exp_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_re, smul_eq_mul]
  have hnorm_le : ‖Real.exp (x + h) - Real.exp x - h • Real.exp x‖ ≤ B * |h| ^ 2 := by
    rw [hre, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [B, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp] using
      Complex.exp_bound_sq (x : ℂ) (h : ℂ) hh1
  have hBc : B * |h| ≤ c := by
    have hmul : B * |h| ≤ B * (c / (B + 1)) :=
      mul_le_mul_of_nonneg_left (hh.le.trans (min_le_right _ _)) (Real.exp_pos _).le
    exact hmul.trans (by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Real.exp_pos x])
  calc ‖Real.exp (x + h) - Real.exp x - h • Real.exp x‖ ≤ B * |h| ^ 2 := hnorm_le
    _ = (B * |h|) * ‖h‖ := by rw [Real.norm_eq_abs]; ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hBc (norm_nonneg _)

private lemma hasDerivAt_exp_const_mul (r x : ℝ) :
    HasDerivAt (fun w ↦ Real.exp (r * w)) (r * Real.exp (r * x)) x := by
  have h1 : HasDerivAt (fun w : ℝ ↦ r * w) r x := by simpa using (hasDerivAt_id x).const_mul r
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_real_exp (r * x)).comp x h1

private lemma integral_exp_mul (r a b : ℝ) (hr : r ≠ 0) :
    ∫ u in a..b, Real.exp (r * u) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  have hder : ∀ u ∈ uIcc a b,
      HasDerivAt (fun w ↦ Real.exp (r * w) / r) (Real.exp (r * u)) u := fun u _ ↦ by
    convert ((hasDerivAt_exp_const_mul r u).div_const r) using 1; field_simp [hr]
  have hint : IntervalIntegrable (fun u ↦ Real.exp (r * u)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, sub_div]

private lemma negPart_mul_exp_le {τ η t : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht : 0 ≤ t) :
    max (-(t - τ)) 0 * Real.exp (η * t) ≤ τ := by
  by_cases hle : τ ≤ t
  · rw [max_eq_right (by linarith), zero_mul]; exact hτ0.le
  · have htτ : t < τ := lt_of_not_ge hle
    rw [max_eq_left (by linarith), neg_sub]
    calc (τ - t) * Real.exp (η * t) ≤ (τ - t) * Real.exp t :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
      _ ≤ (τ * (1 - t)) * Real.exp t :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos t).le
      _ ≤ (τ * Real.exp (-t)) * Real.exp t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-t)]) hτ0.le)
            (Real.exp_pos t).le
      _ = τ := by rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne', mul_one]

private lemma integral_lt_integral_of_continuousOn_lt {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hlt : ∀ u ∈ Ico a b, f u < g u) (hb : f b ≤ g b) :
    ∫ u in a..b, f u < ∫ u in a..b, g u := by
  let ε : ℝ := (g a - f a) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr (hlt a ⟨le_rfl, hab⟩)) zero_lt_two
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
    ((hg a ⟨le_rfl, hab.le⟩).sub (hf a ⟨le_rfl, hab.le⟩)) ε hε
  let m : ℝ := min b (a + δ / 2)
  have ham : a < m := lt_min hab (by linarith)
  have hmb : m ≤ b := min_le_left _ _
  have hm_mem : ∀ u ∈ Icc a m, ε ≤ g u - f u := fun u hu ↦ by
    have hdist : dist u a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2, min_le_right b (a + δ / 2)]
    have hball := hδ_ball ⟨hu.1, hu.2.trans hmb⟩ hdist
    rw [Real.dist_eq] at hball
    change |g u - f u - (g a - f a)| < ε at hball
    linarith [(abs_lt.mp hball).1, show g a - f a = 2 * ε by dsimp [ε]; ring]
  have hf_am : IntervalIntegrable f volume a m :=
    (hf.mono (uIcc_of_le ham.le ▸ Icc_subset_Icc_right hmb)).intervalIntegrable (μ := volume)
  have hg_am : IntervalIntegrable g volume a m :=
    (hg.mono (uIcc_of_le ham.le ▸ Icc_subset_Icc_right hmb)).intervalIntegrable (μ := volume)
  have hf_mb : IntervalIntegrable f volume m b :=
    (hf.mono (uIcc_of_le hmb ▸ Icc_subset_Icc_left ham.le)).intervalIntegrable (μ := volume)
  have hg_mb : IntervalIntegrable g volume m b :=
    (hg.mono (uIcc_of_le hmb ▸ Icc_subset_Icc_left ham.le)).intervalIntegrable (μ := volume)
  have h1 : ∫ u in a..m, f u < ∫ u in a..m, g u := by
    have hmono := intervalIntegral.integral_mono_on ham.le
      (hf_am.add (intervalIntegrable_const (μ := volume) (c := ε))) hg_am fun u hu ↦ by
        change f u + ε ≤ g u; linarith [hm_mem u hu]
    rw [intervalIntegral.integral_add hf_am (intervalIntegrable_const (μ := volume) (c := ε)),
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [mul_pos hε (sub_pos.mpr ham)]
  have h2 : ∫ u in m..b, f u ≤ ∫ u in m..b, g u :=
    intervalIntegral.integral_mono_on hmb hf_mb hg_mb fun u hu ↦
      (eq_or_lt_of_le hu.2).elim (fun h ↦ h ▸ hb) fun hub ↦ (hlt u ⟨ham.le.trans hu.1, hub⟩).le
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_am hf_mb,
    ← intervalIntegral.integral_add_adjacent_intervals hg_am hg_mb]
  linarith

private lemma exists_right_ext_lt {f₁ f₂ g₁ g₂ : ℝ → ℝ} {T U : ℝ} (hT : 0 ≤ T) (hTU : T < U)
    (hf₁ : ContinuousOn f₁ (Icc 0 U)) (hf₂ : ContinuousOn f₂ (Icc 0 U))
    (hg₁ : ContinuousOn g₁ (Icc 0 U)) (hg₂ : ContinuousOn g₂ (Icc 0 U))
    (h1 : f₁ T < g₁ T) (h2 : f₂ T < g₂ T) :
    ∃ δ > 0, ∀ u ∈ Icc T (T + δ), f₁ u < g₁ u ∧ f₂ u < g₂ u := by
  have hc1 := ((hf₁ T ⟨hT, hTU.le⟩).prodMk (hg₁ T ⟨hT, hTU.le⟩)).eventually
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds h1)
  have hc2 := ((hf₂ T ⟨hT, hTU.le⟩).prodMk (hg₂ T ⟨hT, hTU.le⟩)).eventually
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds h2)
  rw [eventually_iff_exists_mem] at hc1 hc2
  obtain ⟨s1, hs1, hsub1⟩ := hc1; obtain ⟨s2, hs2, hsub2⟩ := hc2
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.mem_nhdsWithin_iff.mp hs1
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.mem_nhdsWithin_iff.mp hs2
  have hmin_pos : 0 < min (U - T) (min δ1 δ2) := lt_min (sub_pos.mpr hTU) (lt_min hδ1 hδ2)
  refine ⟨min (U - T) (min δ1 δ2) / 2, div_pos hmin_pos zero_lt_two, fun u hu ↦ ?_⟩
  have hu_Icc : u ∈ Icc 0 U :=
    ⟨hT.trans hu.1, hu.2.trans (by linarith [min_le_left (U - T) (min δ1 δ2), hmin_pos])⟩
  have hd1 : u ∈ Metric.ball T δ1 := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2, (min_le_right (U - T) (min δ1 δ2)).trans (min_le_left δ1 δ2), hmin_pos]
  have hd2 : u ∈ Metric.ball T δ2 := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2, (min_le_right (U - T) (min δ1 δ2)).trans (min_le_right δ1 δ2), hmin_pos]
  exact ⟨hsub1 u (hb1 ⟨hd1, hu_Icc⟩), hsub2 u (hb2 ⟨hd2, hu_Icc⟩)⟩

private lemma velDiam_gronwall_step {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T κ η ψ_star : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ N) (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hT : 0 < T)
    (hη : 0 < η) (hψ_eta : η < ψ_star) (hκ : 0 < κ)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (hv : ∀ T' ≥ 0, InVelSpace s T' v)
    (hpsi_min : ∀ u ∈ Icc 0 T, ψ_star ≤ psiMin ψ c x u)
    (hD_le : ∀ u ∈ Icc 0 T, velDelayDefect ψ c x v u ≤ κ * Real.exp (-η * u)) :
    velDiam v T ≤ velDiam v 0 * Real.exp (-ψ_star * T) +
      (2 * κ / (ψ_star - η)) * (Real.exp (-η * T) - Real.exp (-ψ_star * T)) := by
  have hψ_pos : 0 < ψ_star := hη.trans hψ_eta
  have hlip_dv := velDiam_lipschitzOnWith hψ hsol (hv T hT.le)
  have hexp_lip : LipschitzOnWith (ψ_star * Real.exp (ψ_star * T)).toNNReal
      (fun u ↦ Real.exp (ψ_star * u)) (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hψ_pos.le (Real.exp_pos _).le)]
    refine (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hasDerivAt_exp_const_mul ψ_star u).hasDerivWithinAt) (fun u hu ↦ ?_) ht₂ ht₁
    rw [Real.norm_of_nonneg (mul_nonneg hψ_pos.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hψ_pos.le)) hψ_pos.le
  let g : ℝ → ℝ := fun u ↦ velDiam v u * Real.exp (ψ_star * u)
  let L : ℝ := 4 * s * Real.exp (ψ_star * T) + 2 * s * (ψ_star * Real.exp (ψ_star * T))
  have hg_lip : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, |g a - g b| ≤ L * |a - b| := fun a ha b hb ↦ by
    have hdv_a : velDiam v a ≤ 2 * s := (velDiam_le_two_mul_velRadius v a).trans
      (mul_le_mul_of_nonneg_left ((hv T hT.le).velRadius_le hs0 ha.2) zero_le_two)
    have hexp_b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.2 hψ_pos.le)
    have h1 := hlip_dv.dist_le_mul a ha b hb
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (4 * s) (mul_nonneg (by norm_num) hs0)] at h1
    have h2 := hexp_lip.dist_le_mul a ha b hb
    rw [Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ (mul_nonneg hψ_pos.le (Real.exp_pos _).le)] at h2
    calc |g a - g b| = |(velDiam v a - velDiam v b) * Real.exp (ψ_star * b) +
            velDiam v a * (Real.exp (ψ_star * a) - Real.exp (ψ_star * b))| := by dsimp [g]; ring_nf
      _ ≤ |velDiam v a - velDiam v b| * Real.exp (ψ_star * b) +
            velDiam v a * |Real.exp (ψ_star * a) - Real.exp (ψ_star * b)| :=
            (abs_add_le _ _).trans (add_le_add
              (by rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le])
              (by rw [abs_mul, abs_of_nonneg (velDiam_nonneg v a)]))
      _ ≤ (4 * s * |a - b|) * Real.exp (ψ_star * T) +
            (2 * s) * (ψ_star * Real.exp (ψ_star * T) * |a - b|) :=
            add_le_add (mul_le_mul h1 hexp_b (Real.exp_pos _).le (by positivity))
              (mul_le_mul hdv_a h2 (abs_nonneg _) (by positivity))
      _ = L * |a - b| := by dsimp [L]; ring
  let F : ℝ → ℝ := fun u ↦ L * u - g u
  have hF_mono : MonotoneOn F (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]; intro a ha b hb hab
    have h := hg_lip b hb a ha; rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have hga : g b - g a ≤ L * (b - a) := (le_abs_self _).trans h; dsimp [F]; linarith
  have hF_le_sub : ∫ u in (0 : ℝ)..T, deriv F u ≤ F T - F 0 := by
    have hF_int := hF_mono.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr (hF_mono (uIcc_of_le hT.le ▸ ⟨le_rfl, hT.le⟩)
      (uIcc_of_le hT.le ▸ ⟨hT.le, le_rfl⟩) hT.le))] at hF_int
    exact hF_int.2
  have hae_shrink := ae_hasDerivAt_velDiam_le hN hψ hs0 hsol hv
  let rhs : ℝ → ℝ := fun u ↦ L - 2 * κ * Real.exp ((ψ_star - η) * u)
  have hrhs_int : IntervalIntegrable rhs volume 0 T :=
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 T
  have hae_le : rhs ≤ᵐ[volume.restrict (Icc 0 T)] deriv F := by
    rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ae_restrict_iff' measurableSet_Ioo]
    rw [ae_restrict_iff' measurableSet_Ioi] at hae_shrink
    filter_upwards [hae_shrink] with u hu hu_Ioo
    obtain ⟨dv', hdv', hdv'_le⟩ := hu hu_Ioo.1
    have hu_Icc : u ∈ Icc 0 T := Ioo_subset_Icc_self hu_Ioo
    have hF_deriv : HasDerivAt F
        (L - (dv' * Real.exp (ψ_star * u) + velDiam v u * (ψ_star * Real.exp (ψ_star * u)))) u := by
      convert ((hasDerivAt_id' u).const_mul L).sub
        (hdv'.mul (hasDerivAt_exp_const_mul ψ_star u)) using 1; ring
    rw [hF_deriv.deriv]
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) / ((N : ℝ) - 1) := by
      rw [one_le_div (one_lt_cast hN)]; linarith
    have hpsi_le : ψ_star * velDiam v u ≤
        ((N : ℝ) / ((N : ℝ) - 1)) * psiMin ψ c x u * velDiam v u :=
      mul_le_mul_of_nonneg_right ((hpsi_min u hu_Icc).trans (by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hN_ge (psiMin_nonneg hψ c x u)))
        (velDiam_nonneg v u)
    have hsum_le : dv' + ψ_star * velDiam v u ≤ 2 * κ * Real.exp (-η * u) := by
      linarith [hD_le u hu_Icc]
    have hmul_exp : (dv' + ψ_star * velDiam v u) * Real.exp (ψ_star * u) ≤
        2 * κ * Real.exp ((ψ_star - η) * u) :=
      (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    dsimp [rhs]; linarith
  have hint_mono := intervalIntegral.integral_mono_ae_restrict hT.le hrhs_int
    hF_mono.intervalIntegrable_deriv hae_le
  have hrhs_eval : ∫ u in (0 : ℝ)..T, rhs u =
      L * T - 2 * κ * ((Real.exp ((ψ_star - η) * T) - 1) / (ψ_star - η)) := by
    have h2 : IntervalIntegrable (fun u ↦ 2 * κ * Real.exp ((ψ_star - η) * u)) volume 0 T :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    change ∫ u in (0 : ℝ)..T, (L - 2 * κ * Real.exp ((ψ_star - η) * u)) = _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm T L, intervalIntegral.integral_const_mul,
      integral_exp_mul (ψ_star - η) 0 T (sub_pos.mpr hψ_eta).ne', mul_zero, Real.exp_zero]
  have hg_bound : g T ≤ g 0 + 2 * κ * ((Real.exp ((ψ_star - η) * T) - 1) / (ψ_star - η)) := by
    have hF0 : F 0 = -g 0 := by dsimp [F]; ring
    have hFT : F T = L * T - g T := rfl
    linarith [hint_mono.trans hF_le_sub]
  have hdiv := div_le_div_of_nonneg_right hg_bound (Real.exp_pos (ψ_star * T)).le
  have hLhs : g T / Real.exp (ψ_star * T) = velDiam v T := by
    dsimp [g]; rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have hRhs : (g 0 + 2 * κ * ((Real.exp ((ψ_star - η) * T) - 1) / (ψ_star - η))) /
      Real.exp (ψ_star * T) = velDiam v 0 * Real.exp (-ψ_star * T) +
        (2 * κ / (ψ_star - η)) * (Real.exp (-η * T) - Real.exp (-ψ_star * T)) := by
    dsimp [g]
    have h0 : velDiam v 0 / Real.exp (ψ_star * T) = velDiam v 0 * Real.exp (-ψ_star * T) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    rw [mul_zero, Real.exp_zero, mul_one, add_div, h0]; congr 1
    rw [← show Real.exp ((ψ_star - η) * T) / Real.exp (ψ_star * T) = Real.exp (-η * T) by
        rw [← Real.exp_sub]; congr 1; ring,
      ← show 1 / Real.exp (ψ_star * T) = Real.exp (-ψ_star * T) by
        rw [one_div, ← Real.exp_neg, neg_mul]]
    field_simp [(sub_pos.mpr hψ_eta).ne', (Real.exp_pos (ψ_star * T)).ne']
  linarith

/-- Exponential decay bootstrap lemma (`lem:crazy`, nonincreasing-rearrangement version). -/
theorem exp_decay_of_algebraic_conditions_rearrangement {N d : ℕ} {ψ : ℝ → ℝ}
    {Lψ c s Lv0 η κ σ : ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 < s) (hsc : s < c) (hη : 0 < η) (hLv0 : 0 ≤ Lv0)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hv₀_lip : ∀ i : Fin N, ∀ t₁ ≤ (0 : ℝ), ∀ t₂ ≤ (0 : ℝ),
      ‖v₀ i t₁ - v₀ i t₂‖ ≤ Lv0 * |t₁ - t₂|)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (hv : ∀ T ≥ 0, InVelSpace s T v)
    (hκ : velDelayDefect ψ c x v 0 < κ) (hσ : velDiam v₀ 0 < σ)
    (h1 : Lv0 * ((posDiam x₀ 0 + σ / η) / (c - s)) +
      (κ + σ) * ((Real.exp (η * ((posDiam x₀ 0 + σ / η) / (c - s))) - 1) / η) ≤ κ)
    (hψ_eta : η < nonincreasingRearrangement ψ (c * ((posDiam x₀ 0 + σ / η) / (c - s))))
    (h2 : 2 * κ / (nonincreasingRearrangement ψ (c * ((posDiam x₀ 0 + σ / η) / (c - s))) - η) ≤
      σ - velDiam v₀ 0) :
    (∀ t > (0 : ℝ),
      velDiam v t < σ * Real.exp (-η * t) ∧
        velDelayDefect ψ c x v t < κ * Real.exp (-η * t)) ∧
      ∀ t ≥ (0 : ℝ), posDiam x t ≤ posDiam x₀ 0 + σ / η := by
  have hκ0 : 0 < κ := (velDelayDefect_nonneg ψ c x v 0).trans_lt hκ
  have hσ0 : 0 < σ := (velDiam_nonneg v₀ 0).trans_lt hσ
  by_cases hN : 2 ≤ N
  · let τ_star : ℝ := (posDiam x₀ 0 + σ / η) / (c - s)
    let ψ_star : ℝ := nonincreasingRearrangement ψ (c * τ_star)
    have hcs : 0 < c - s := sub_pos.mpr hsc
    have hτ_pos : 0 < τ_star :=
      div_pos (add_pos_of_nonneg_of_pos (posDiam_nonneg x₀ 0) (div_pos hσ0 hη)) hcs
    have hη_lt_one : η < 1 :=
      hψ_eta.trans_le (hψ.rearrangement.le_one (mul_pos (hs0.trans hsc) hτ_pos).le)
    have hτ_lt_one : τ_star < 1 := by
      have hdiv_lb : τ_star ≤ (Real.exp (η * τ_star) - 1) / η := by
        rw [le_div_iff₀ hη]; linarith [Real.add_one_le_exp (η * τ_star)]
      have hmul := mul_le_mul_of_nonneg_left hdiv_lb (by linarith : 0 ≤ κ + σ)
      exact lt_of_mul_lt_mul_left
        (by linarith [mul_nonneg hLv0 hτ_pos.le] : (κ + σ) * τ_star < (κ + σ) * 1) (by linarith)
    have hx_lip : ∀ t ≥ (0 : ℝ), ∀ k : Fin N, ∀ u ≤ t, ∀ w ≤ t,
        ‖x k u - x k w‖ ≤ s * |u - w| := fun t ht k u hu w hw ↦
      norm_sub_le_of_ic_hasDerivWithinAt ht
        (fun u' hu' w' hw' ↦ by
          rw [hsol.pos_eq_ic k hu', hsol.pos_eq_ic k hw']; exact hic.norm_pos_sub_le hv₀ k hu' hw')
        (fun u' hu' ↦ ((hsol.solOn (by positivity : 0 < max t 1)).hasDerivWithinAt_pos k
          ⟨hu'.1, hu'.2.trans (le_max_left t 1)⟩).mono (Icc_subset_Icc_right (le_max_left t 1)))
        (fun u' hu' ↦ (hv t ht).norm_le k hu'.2) u hu w hw
    have hv_0 : velDiam v 0 = velDiam v₀ 0 := by
      simp only [velDiam_def]; congr 2; ext p
      rw [hsol.vel_eq_ic p.1 le_rfl, hsol.vel_eq_ic p.2 le_rfl]
    have hx_0 : posDiam x 0 = posDiam x₀ 0 := by
      simp only [posDiam_def]; congr 2; ext p
      rw [hsol.pos_eq_ic p.1 le_rfl, hsol.pos_eq_ic p.2 le_rfl]
    have hcont_dv : ∀ T ≥ (0 : ℝ), ContinuousOn (velDiam v) (Icc 0 T) := fun T hT ↦
      velDiam_continuousOn fun k ↦ ((hv T hT).continuousOn k).mono Icc_subset_Iic_self
    have hcont_D : ∀ T ≥ (0 : ℝ), ContinuousOn (velDelayDefect ψ c x v) (Icc 0 T) := fun T hT ↦
      continuousOn_velDelayDefect Icc_subset_Iic_self hψ hsc (hx_lip T hT)
        fun k ↦ (hv T hT).continuousOn k
    have hpos_bound : ∀ t ≥ (0 : ℝ), (∀ u ∈ Ico 0 t, velDiam v u ≤ σ * Real.exp (-η * u)) →
        posDiam x t < posDiam x₀ 0 + σ / η := by
      intro t ht hdv_le
      rcases eq_or_lt_of_le ht with rfl | htpos
      · rw [hx_0]; linarith [div_pos hσ0 hη]
      · have hpos := posDiam_le_add_integral_velDiam (T := t) ⟨ht, le_rfl⟩
          (fun k ↦ ((hv t ht).continuousOn k).mono Icc_subset_Iic_self)
          (fun k u hu ↦ ((hsol.solOn (by linarith : 0 < t + 1)).hasDerivWithinAt_pos k
            ⟨hu.1, hu.2.trans (by linarith)⟩).mono (Icc_subset_Icc_right (by linarith)))
        have hint_le : ∫ u in (0 : ℝ)..t, velDiam v u ≤
            ∫ u in (0 : ℝ)..t, σ * Real.exp (-η * u) := by
          refine intervalIntegral.integral_mono_ae_restrict ht
            ((hcont_dv t ht).mono (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable 0 t) ?_
          rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
            ae_restrict_iff' measurableSet_Ioo]
          exact Eventually.of_forall fun u hu ↦ hdv_le u ⟨hu.1.le, hu.2⟩
        have hexp_eval : ∫ u in (0 : ℝ)..t, σ * Real.exp (-η * u) =
            (σ / η) * (1 - Real.exp (-η * t)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_exp_mul (-η) 0 t (neg_ne_zero.mpr hη.ne'), mul_zero, Real.exp_zero]; ring
        have hlt_sig : (σ / η) * (1 - Real.exp (-η * t)) < σ / η := by
          nlinarith [Real.exp_pos (-η * t), div_pos hσ0 hη]
        linarith [hx_0]
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ u ∈ Icc 0 t,
      velDelayDefect ψ c x v u < κ * Real.exp (-η * u) ∧
        velDiam v u < σ * Real.exp (-η * u)}
    have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, fun u hu ↦ by
      have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0
      simpa only [mul_zero, Real.exp_zero, mul_one, hv_0] using ⟨hκ, hσ⟩⟩
    have hnot_bdd : ¬ BddAbove S := by
      intro hbdd
      let T : ℝ := sSup S
      have hT0 : 0 ≤ T := le_csSup hbdd h0_mem
      have hIco_mem : ∀ u ∈ Ico 0 T, velDelayDefect ψ c x v u < κ * Real.exp (-η * u) ∧
          velDiam v u < σ * Real.exp (-η * u) := fun u hu ↦
        let ⟨_, ht'S, hut'⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hu.2; ht'S.2 u ⟨hu.1, hut'.le⟩
      have hce : ∀ A U : ℝ, ContinuousOn (fun u ↦ A * Real.exp (-η * u)) (Icc 0 U) := fun A _ ↦
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hT_pos : 0 < T := by
        rcases eq_or_lt_of_le hT0 with hT0_eq | hTpos
        · obtain ⟨δ, hδ_pos, hδ_prop⟩ := exists_right_ext_lt le_rfl zero_lt_one
            (hcont_D 1 zero_le_one) (hcont_dv 1 zero_le_one) (hce κ 1) (hce σ 1)
            (by simpa using hκ) (by simpa [hv_0] using hσ)
          have hδ_mem : δ ∈ S := ⟨hδ_pos.le, fun u hu ↦ hδ_prop u (by simpa using hu)⟩
          linarith [le_csSup hbdd hδ_mem]
        · exact hTpos
      have hIcc_le : ∀ u ∈ Icc 0 T, velDelayDefect ψ c x v u ≤ κ * Real.exp (-η * u) ∧
          velDiam v u ≤ σ * Real.exp (-η * u) := fun u hu ↦ by
        rcases eq_or_lt_of_le hu.2 with rfl | huT
        · have hle_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T := le_inf nhdsWithin_le_nhds
            (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hT_pos) Ioo_subset_Icc_self))
          have hce_tend : ∀ A : ℝ, Tendsto (fun u ↦ A * Real.exp (-η * u)) (𝓝[<] T)
              (𝓝 (A * Real.exp (-η * T))) := fun A ↦
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).continuousAt (x := T)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Iio T))
          have hev : ∀ᶠ w in 𝓝[<] T, w ∈ Ico 0 T := by
            filter_upwards [Ioo_mem_nhdsLT hT_pos] with w hw; exact ⟨hw.1.le, hw.2⟩
          exact ⟨le_of_tendsto_of_tendsto ((hcont_D T hT0 T ⟨hT0, le_rfl⟩).tendsto.mono_left
              hle_nhds) (hce_tend κ) (hev.mono fun w hw ↦ (hIco_mem w hw).1.le),
            le_of_tendsto_of_tendsto ((hcont_dv T hT0 T ⟨hT0, le_rfl⟩).tendsto.mono_left
              hle_nhds) (hce_tend σ) (hev.mono fun w hw ↦ (hIco_mem w hw).2.le)⟩
        · exact ⟨(hIco_mem u ⟨hu.1, huT⟩).1.le, (hIco_mem u ⟨hu.1, huT⟩).2.le⟩
      have hpos_T : ∀ u ∈ Icc 0 T, posDiam x u < posDiam x₀ 0 + σ / η := fun u hu ↦
        hpos_bound u hu.1 fun w hw ↦ (hIcc_le w ⟨hw.1, hw.2.le.trans hu.2⟩).2
      have htau_T : maxDelay c x T < τ_star :=
        (maxDelay_le_posDiam_div hsc (hx_lip T hT0)).trans_lt
          (div_lt_div_of_pos_right (hpos_T T ⟨hT0, le_rfl⟩) hcs)
      have hDT_strict : velDelayDefect ψ c x v T < κ * Real.exp (-η * T) := by
        have hD_est := velDelayDefect_le hψ hs0.le hLv0 hv₀_lip hsol hv T hT0
        let a := max (T - maxDelay c x T) 0
        let a_star := max (T - τ_star) 0
        have ha_star_nonneg : 0 ≤ a_star := le_max_right _ _
        have ha_star_le_a : a_star ≤ a :=
          max_le ((sub_le_sub_left htau_T.le T).trans (le_max_left _ _)) (le_max_right _ _)
        have ha_le_T : a ≤ T := max_le (sub_le_self T (maxDelay_nonneg c x T)) hT0
        have ha_star_lt_T : a_star < T := max_lt (sub_lt_self T hτ_pos) hT_pos
        have hneg_le : max (-(T - maxDelay c x T)) 0 ≤ max (-(T - τ_star)) 0 :=
          max_le ((neg_le_neg (sub_le_sub_left htau_T.le T)).trans (le_max_left _ _))
            (le_max_right _ _)
        have hD_int_star : IntervalIntegrable (velDelayDefect ψ c x v) volume a_star T :=
          ((hcont_D T hT0).mono (uIcc_of_le ha_star_lt_T.le ▸
            Icc_subset_Icc_left ha_star_nonneg)).intervalIntegrable
        have hdv_int_star : IntervalIntegrable (velDiam v) volume a_star T :=
          ((hcont_dv T hT0).mono (uIcc_of_le ha_star_lt_T.le ▸
            Icc_subset_Icc_left ha_star_nonneg)).intervalIntegrable
        have hint_D := intervalIntegral.integral_mono_interval ha_star_le_a ha_le_T le_rfl
          (Eventually.of_forall fun u ↦ velDelayDefect_nonneg ψ c x v u) hD_int_star
        have hint_dv := intervalIntegral.integral_mono_interval ha_star_le_a ha_le_T le_rfl
          (Eventually.of_forall fun u ↦ velDiam_nonneg v u) hdv_int_star
        have hsum_int := (intervalIntegral.integral_add hD_int_star hdv_int_star).symm
        have hlt_int : ∫ u in a_star..T, (velDelayDefect ψ c x v u + velDiam v u) <
            ∫ u in a_star..T, (κ + σ) * Real.exp (-η * u) :=
          integral_lt_integral_of_continuousOn_lt ha_star_lt_T
            (((hcont_D T hT0).add (hcont_dv T hT0)).mono (Icc_subset_Icc_left ha_star_nonneg))
            ((hce (κ + σ) T).mono (Icc_subset_Icc_left ha_star_nonneg))
            (fun u hu ↦ by
              have h := hIco_mem u ⟨ha_star_nonneg.trans hu.1, hu.2⟩; linarith [h.1, h.2])
            (by linarith [(hIcc_le T ⟨hT0, le_rfl⟩).1, (hIcc_le T ⟨hT0, le_rfl⟩).2])
        have heval_rhs : ∫ u in a_star..T, (κ + σ) * Real.exp (-η * u) ≤
            (κ + σ) * ((Real.exp (η * τ_star) - 1) / η) * Real.exp (-η * T) := by
          rw [intervalIntegral.integral_const_mul,
            integral_exp_mul (-η) a_star T (neg_ne_zero.mpr hη.ne')]
          have hexp_eq : (Real.exp (-η * T) - Real.exp (-η * a_star)) / (-η) =
              ((Real.exp (η * (T - a_star)) - 1) / η) * Real.exp (-η * T) := by
            have h1' : Real.exp (η * (T - a_star)) * Real.exp (-η * T) =
                Real.exp (-η * a_star) := by rw [← Real.exp_add]; congr 1; ring
            rw [← h1']; field_simp [hη.ne']; ring
          rw [hexp_eq]
          have hsub_le : T - a_star ≤ τ_star := by linarith [le_max_left (T - τ_star) 0]
          have hmono : (Real.exp (η * (T - a_star)) - 1) / η ≤
              (Real.exp (η * τ_star) - 1) / η := div_le_div_of_nonneg_right
            (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsub_le hη.le)) 1)
            hη.le
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ κ + σ)) (Real.exp_pos (-η * T)).le
          linarith
        have hneg_exp : Lv0 * max (-(T - τ_star)) 0 ≤ Lv0 * τ_star * Real.exp (-η * T) := by
          have hdiv' : max (-(T - τ_star)) 0 ≤ τ_star * Real.exp (-η * T) := by
            rw [show -η * T = -(η * T) by ring, Real.exp_neg, ← div_eq_mul_inv,
              le_div_iff₀ (Real.exp_pos (η * T))]
            exact negPart_mul_exp_le hτ_pos hτ_lt_one hη.le hη_lt_one.le hT0
          linarith [mul_le_mul_of_nonneg_left hdiv' hLv0]
        linarith [mul_le_mul_of_nonneg_left hneg_le hLv0,
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-η * T)).le]
      have hdvT_strict : velDiam v T < σ * Real.exp (-η * T) := by
        have hgron := velDiam_gronwall_step hN hψ hs0.le hT_pos hη hψ_eta hκ0 hsol hv
          (fun u hu ↦ by
            rw [show c * ((posDiam x₀ 0 + σ / η) / (c - s)) =
              (c / (c - s)) * (posDiam x₀ 0 + σ / η) by ring]
            exact le_psiMin_rearrangement hψ hs0.le hsc (hx_lip u hu.1) (hpos_T u hu).le)
          (fun u hu ↦ (hIcc_le u hu).1)
        have hpart1 : velDiam v 0 * Real.exp (-ψ_star * T) ≤ velDiam v 0 * Real.exp (-η * T) :=
          mul_le_mul_of_nonneg_left (Real.exp_lt_exp.mpr (by nlinarith)).le (velDiam_nonneg v 0)
        have hpart2 : (2 * κ / (ψ_star - η)) * (Real.exp (-η * T) - Real.exp (-ψ_star * T)) <
            (2 * κ / (ψ_star - η)) * Real.exp (-η * T) :=
          mul_lt_mul_of_pos_left (by linarith [Real.exp_pos (-ψ_star * T)])
            (div_pos (by positivity) (sub_pos.mpr hψ_eta))
        exact (by linarith : velDiam v T < (velDiam v 0 + 2 * κ / (ψ_star - η)) * Real.exp (-η * T)
          ).trans_le (mul_le_mul_of_nonneg_right (by rw [hv_0]; linarith) (Real.exp_pos _).le)
      obtain ⟨δ, hδ_pos, hδ_prop⟩ := exists_right_ext_lt hT0 (by linarith : T < T + 1)
        (hcont_D (T + 1) (by linarith)) (hcont_dv (T + 1) (by linarith))
        (hce κ (T + 1)) (hce σ (T + 1)) hDT_strict hdvT_strict
      have hTδ_mem : T + δ ∈ S := ⟨by linarith, fun u hu ↦
        (lt_or_ge u T).elim (fun h ↦ hIco_mem u ⟨hu.1, h⟩) (fun h ↦ hδ_prop u ⟨h, hu.2⟩)⟩
      linarith [le_csSup hbdd hTδ_mem]
    have hall : ∀ t ≥ (0 : ℝ), velDiam v t < σ * Real.exp (-η * t) ∧
        velDelayDefect ψ c x v t < κ * Real.exp (-η * t) := fun t ht ↦ by
      rw [not_bddAbove_iff] at hnot_bdd; obtain ⟨t', ht'S, htt'⟩ := hnot_bdd t
      exact ⟨(ht'S.2 t ⟨ht, htt'.le⟩).2, (ht'S.2 t ⟨ht, htt'.le⟩).1⟩
    exact ⟨fun t ht ↦ hall t ht.le, fun t ht ↦ (hpos_bound t ht fun u hu ↦ (hall u hu.1).1.le).le⟩
  · have hN1 : N ≤ 1 := by omega
    exact ⟨fun t _ ↦ by
        rw [velDiam_def, diam_eq_zero_of_le_one hN1 v t, velDelayDefect_of_le_one ψ c x v t hN1]
        exact ⟨mul_pos hσ0 (Real.exp_pos _), mul_pos hκ0 (Real.exp_pos _)⟩,
      fun t _ ↦ by
        rw [posDiam_def, diam_eq_zero_of_le_one hN1 x t]
        exact add_nonneg (posDiam_nonneg x₀ 0) (div_nonneg hσ0.le hη.le)⟩

/-- Exponential decay bootstrap lemma (`lem:crazy`, antitone influence function version). -/
theorem exp_decay_of_algebraic_conditions {N d : ℕ} {ψ : ℝ → ℝ}
    {Lψ c s Lv0 η κ σ : ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hanti : AntitoneOn ψ (Ici 0))
    (hs0 : 0 < s) (hsc : s < c) (hη : 0 < η) (hLv0 : 0 ≤ Lv0)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hv₀_lip : ∀ i : Fin N, ∀ t₁ ≤ (0 : ℝ), ∀ t₂ ≤ (0 : ℝ),
      ‖v₀ i t₁ - v₀ i t₂‖ ≤ Lv0 * |t₁ - t₂|)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (hv : ∀ T ≥ 0, InVelSpace s T v)
    (hκ : velDelayDefect ψ c x v 0 < κ) (hσ : velDiam v₀ 0 < σ)
    (h1 : Lv0 * ((posDiam x₀ 0 + σ / η) / (c - s)) +
      (κ + σ) * ((Real.exp (η * ((posDiam x₀ 0 + σ / η) / (c - s))) - 1) / η) ≤ κ)
    (hψ_eta : η < ψ (c * ((posDiam x₀ 0 + σ / η) / (c - s))))
    (h2 : 2 * κ / (ψ (c * ((posDiam x₀ 0 + σ / η) / (c - s))) - η) ≤ σ - velDiam v₀ 0) :
    (∀ t > (0 : ℝ),
      velDiam v t < σ * Real.exp (-η * t) ∧
        velDelayDefect ψ c x v t < κ * Real.exp (-η * t)) ∧
      ∀ t ≥ (0 : ℝ), posDiam x t ≤ posDiam x₀ 0 + σ / η := by
  have hσ0 : 0 < σ := (velDiam_nonneg v₀ 0).trans_lt hσ
  have harg0 : 0 ≤ c * ((posDiam x₀ 0 + σ / η) / (c - s)) :=
    mul_nonneg (hs0.trans hsc).le
      (div_nonneg (add_nonneg (posDiam_nonneg x₀ 0) (div_nonneg hσ0.le hη.le)) (sub_pos.mpr hsc).le)
  have hrearr : nonincreasingRearrangement ψ (c * ((posDiam x₀ 0 + σ / η) / (c - s))) =
      ψ (c * ((posDiam x₀ 0 + σ / η) / (c - s))) :=
    le_antisymm (nonincreasingRearrangement_le hψ harg0)
      (le_nonincreasingRearrangement harg0 fun r hr ↦ hanti hr.1 harg0 hr.2)
  rw [← hrearr] at hψ_eta h2
  exact exp_decay_of_algebraic_conditions_rearrangement hψ hs0 hsc hη hLv0 hic hv₀ hv₀_lip hsol hv
    hκ hσ h1 hψ_eta h2

end ExponentialDecay

end Papers.arxiv_2112_12806
