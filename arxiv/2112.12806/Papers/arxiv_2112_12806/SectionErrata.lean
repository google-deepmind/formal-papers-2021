module

public import Papers.arxiv_2112_12806.MeanFieldChar
public import Papers.arxiv_2112_12806.PathSpaceErrata

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section-Level Counterexamples for Literal Claims in `arXiv:2112.12806`

Formal counterexamples demonstrating four statement discrepancies in the compiled source text of
`arXiv:2112.12806`:

1. Without monotonicity of $\psi$, literal Theorem `\ref{thm:flocking}` fails for arbitrarily large
   propagation speeds $\mathfrak{c} \ge 100$.
2. Without monotonicity of $\psi$, literal Proposition `\ref{corr:CS}` fails at initial diameters
   $d_{\mathbf{x}}(0) = d_{\mathbf{v}}(0) = 0$.
3. The $L^\infty(0, t)$ bounds in literal Lemma `\ref{lem:gamma-gamma}` (`\eqref{GammaGamma}` and
   `\eqref{PiPi}`) fail when trajectories agree identically on $[0, T]$ but differ on
   $(-\infty, 0)$.
4. Under the literal norm `\eqref{def:norm}` at $T = 0$ (which omits
   $\lVert \dot\gamma \rVert_{L^\infty(-\infty, 0)}$), the characteristic flow $Z[\rho]$ is not
   Lipschitz as claimed in literal Lemma `\ref{lem:LipschZ}`.

## Main declarations

* `thm_flocking_counterexample_nonmonotone`: nonmonotone Lipschitz influence
  function satisfying `\eqref{ass:bb}` whose discrete global solutions diverge linearly for all
  $\mathfrak{c} \ge 100$.
* `corr_CS_counterexample_nonmonotone`: nonmonotone Lipschitz influence function
  satisfying the slow-decay hypothesis `\eqref{corr:CS:cond}` with $\alpha = 0 > -1$ that fails
  `\eqref{ass:bb}` at $d_{\mathbf{x}}(0) = d_{\mathbf{v}}(0) = 0$.
* `lem_gamma_gamma_Linfty_zero_t_counterexample`: smooth represented paths
  coinciding on $[0, 1]$ with strictly separated delayed evaluations $\Gamma_{0, x}$ and
  $\Pi_{0, x}$.
* `lem_LipschZ_literal_norm_counterexample`: sequence in $\Omega_1^0$ converging
  to $0$ in $L^\infty(-\infty, 0)$ whose $\psi \equiv 0$ characteristic velocities on $[0, 1]$
  remain separated by $1$.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2.2: `\label{thm:flocking}`,
  `\label{corr:CS:cond}`.
* Section 2.3 and Section 5.1: `\label{def:norm}`, `\label{lem:gamma-gamma}`
  (`\eqref{GammaGamma}`, `\eqref{PiPi}`), `\label{lem:LipschZ}`.

## Formalization Notes

* `\label{thm:flocking}` and `\label{corr:CS}` (`main.tex` L392–423, L963–969): Section 4 replaces
  $\psi$ by its nonincreasing rearrangement $\Psi(u) = \inf_{s \in [0, u]} \psi(s)$, which leaves
  `\eqref{ass:bb}` and `\eqref{corr:CS:cond}` valid only when $\psi$ itself is nonincreasing.
* `\label{lem:gamma-gamma}` (`main.tex` L1427–1441): delayed evaluations can fall in
  $(-\infty, 0)$, so the estimates require $L^\infty(-\infty, t]$ rather than $L^\infty(0, t)$.
* `\label{lem:LipschZ}` (`main.tex` L1502–1597): the literal `\eqref{def:norm}` at $T = 0$
  omits the initial velocity norm on $(-\infty, 0)$, so $Z[\rho]$ is not Lipschitz in
  the $L^\infty(-\infty, 0)$ norm.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2112_12806

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with h1 | h1 <;> rcases le_total a y with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith)]
    exact (by linarith : x - a ≤ x - y).trans (le_abs_self _)
  · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith)]
    calc
      -(a - y) ≤ y - x := by linarith
      _ ≤ |y - x| := le_abs_self _
      _ = |x - y| := abs_sub_comm _ _
  · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _

section FlockingCounterexample

private noncomputable def e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]

private noncomputable def coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 0

private lemma coord0_e0 : coord0 e0 = 1 := by simp [coord0, e0]

private lemma abs_coord0_le_norm (x : EuclideanSpace ℝ (Fin 1)) : |coord0 x| ≤ ‖x‖ := by
  simpa [coord0, Real.norm_eq_abs] using PiLp.norm_apply_le x 0

private lemma norm_eq_abs_coord0 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |coord0 x| := by
  rw [EuclideanSpace.norm_eq]; simp [coord0, Real.sqrt_sq_eq_abs]

private noncomputable def counterPsi (r : ℝ) : ℝ := (1 / 2) * max 0 (1 - 10 * |r - 9|)

private lemma isInfluenceFn_counterPsi : IsInfluenceFn counterPsi 5 := by
  rw [isInfluenceFn_iff]
  refine ⟨fun r _ ↦ ⟨mul_nonneg (by norm_num) (le_max_left _ _), ?_⟩, fun r₁ _ r₂ _ ↦ ?_⟩
  · have hmax : max (0 : ℝ) (1 - 10 * |r - 9|) ≤ 1 :=
      max_le zero_le_one (by linarith [abs_nonneg (r - 9)])
    exact (mul_le_mul_of_nonneg_left hmax (by norm_num)).trans (by norm_num)
  · have htri : |(|r₁ - 9| - |r₂ - 9|)| ≤ |r₁ - r₂| := by
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (r₁ - 9) (r₂ - 9)
    have h2 : |(1 - 10 * |r₁ - 9|) - (1 - 10 * |r₂ - 9|)| ≤ 10 * |r₁ - r₂| := by
      rw [show (1 - 10 * |r₁ - 9|) - (1 - 10 * |r₂ - 9|) = -(10 * (|r₁ - 9| - |r₂ - 9|)) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left htri (by norm_num)
    rw [counterPsi, counterPsi, ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left ((abs_max_sub_max_le 0 _ _).trans h2) (by norm_num)).trans_eq
      (by ring)

private lemma counterPsi_le_half (r : ℝ) : counterPsi r ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left (max_le zero_le_one (by linarith [abs_nonneg (r - 9)]))
    (by norm_num)).trans_eq (by ring)

private lemma counterPsi_eq_zero_of_abs {r : ℝ} (hr : 0.1 ≤ |r - 9|) : counterPsi r = 0 := by
  simp [counterPsi, max_eq_left (by linarith : 1 - 10 * |r - 9| ≤ 0)]

private noncomputable def counterV0 (i : Fin 2) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (if i = 0 then (-1 : ℝ) else 1) • e0

private noncomputable def counterX0 (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ((if i = 0 then (0 : ℝ) else 1) + t * (if i = 0 then (-1 : ℝ) else 1)) • e0

private lemma isCompatibleIC_counter : IsCompatibleIC counterX0 counterV0 := by
  rw [isCompatibleIC_iff]
  refine ⟨fun _ ↦ continuousOn_const, fun i t _ ↦ ?_⟩
  simp only [counterX0, counterV0, zero_mul, add_zero, intervalIntegral.integral_const, sub_zero,
    smul_smul, ← add_smul]

private lemma inVelSpace_counterV0 : InVelSpace 1 0 counterV0 := by
  rw [inVelSpace_iff]
  refine ⟨fun _ ↦ continuousOn_const, fun i _ _ ↦ ?_⟩
  rw [counterV0, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
  fin_cases i <;> norm_num

private lemma posDiam_counterX0_zero : posDiam counterX0 0 = 1 := by
  refine le_antisymm ((posDiam_le_iff _ zero_le_one).mpr fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp [counterX0, norm_e0]
  · exact (by simp [counterX0, norm_e0] : (1 : ℝ) = ‖counterX0 1 0 - counterX0 0 0‖).trans_le
      (norm_sub_le_posDiam counterX0 0 1 0)

private lemma velDiam_counterV0_zero : velDiam counterV0 0 = 2 := by
  have h10 : ‖counterV0 1 0 - counterV0 0 0‖ = 2 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [counterV0, hne, ↓reduceIte, one_smul]
    rw [show e0 - (-1 : ℝ) • e0 = (2 : ℝ) • e0 by module, norm_smul, norm_e0, mul_one,
      Real.norm_eq_abs]
    norm_num
  refine le_antisymm ((velDiam_le_iff _ (by norm_num)).mpr fun i j ↦ ?_)
    (h10.symm.trans_le (norm_sub_le_velDiam counterV0 0 1 0))
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp
  · rw [norm_sub_rev, h10]
  · exact h10.le
  · simp

private lemma counter_x_lip {c T : ℝ} {x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hT : 0 ≤ T) (hsol : IsDiscreteGlobalSol counterPsi c counterX0 counterV0 x v)
    (hv : ∀ S ≥ 0, InVelSpace 1 S v) :
    ∀ i : Fin 2, ∀ u ≤ T, ∀ w ≤ T, ‖x i u - x i w‖ ≤ 1 * |u - w| := fun i ↦ by
  refine norm_sub_le_of_ic_hasDerivWithinAt hT (fun u hu w hw ↦ ?_) (fun u hu ↦ ?_)
    (fun u hu ↦ (hv T hT).norm_le i hu.2)
  · rw [hsol.pos_eq_ic i hu, hsol.pos_eq_ic i hw]
    exact isCompatibleIC_counter.norm_pos_sub_le inVelSpace_counterV0 i hu hw
  · rcases eq_or_lt_of_le hT with rfl | hTpos
    · rw [le_antisymm hu.2 hu.1]
      exact ((hsol.solOn zero_lt_one).hasDerivWithinAt_pos i ⟨le_rfl, zero_le_one⟩).mono
        (Icc_subset_Icc_right zero_le_one)
    · exact (hsol.solOn hTpos).hasDerivWithinAt_pos i hu

private lemma counter_vel_deriv_bound {c T : ℝ} {x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hc : 100 ≤ c) (hT : 0 < T) (hsol : IsDiscreteGlobalSol counterPsi c counterX0 counterV0 x v)
    (hv : ∀ S ≥ 0, InVelSpace 1 S v) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let j := if i = 0 then (1 : Fin 2) else 0
    let τ := delayTime c (x j) (x i t) t
    j ≠ i ∧
      HasDerivWithinAt (v i)
        (counterPsi ‖x j (t - τ) - x i t‖ • (v j (t - τ) - v i t)) (Icc 0 T) t ∧
      ‖counterPsi ‖x j (t - τ) - x i t‖ • (v j (t - τ) - v i t)‖ ≤ 1 := by
  have hlip := counter_x_lip hT.le hsol hv
  obtain ⟨τ, hτ, hvder⟩ := (hsol.solOn hT).exists_delay
  have hsc : (1 : ℝ) < c := by linarith
  have hτ_eq : ∀ j : Fin 2, τ i j t = delayTime c (x j) (x i t) t := fun j ↦
    eq_delayTime_of_stateDelayEq hsc (fun u hu w hw ↦ hlip j u (hu.trans ht.2) w (hw.trans ht.2))
      (hτ i j t ht).1 (hτ i j t ht).2.1
  have hτ_self : τ i i t = 0 := by
    rw [hτ_eq i]
    exact delayTime_self hsc (fun u hu w hw ↦ hlip i u (hu.trans ht.2) w (hw.trans ht.2))
  have hsum_eq : (1 / ((2 : ℝ) - 1)) • ∑ j : Fin 2,
        counterPsi ‖x j (t - τ i j t) - x i t‖ • (v j (t - τ i j t) - v i t) =
      counterPsi ‖x (if i = 0 then 1 else 0)
        (t - delayTime c (x (if i = 0 then 1 else 0)) (x i t) t) - x i t‖ •
        (v (if i = 0 then 1 else 0)
          (t - delayTime c (x (if i = 0 then 1 else 0)) (x i t) t) - v i t) := by
    rw [show (1 / ((2 : ℝ) - 1) : ℝ) = 1 by norm_num, one_smul, Fin.sum_univ_two]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [↓reduceIte]
      rw [hτ_self, sub_zero, sub_self, sub_self, smul_zero, zero_add, hτ_eq 1]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      rw [hτ_self, sub_zero, sub_self, sub_self, smul_zero, add_zero, hτ_eq 0]
  dsimp only
  set j := if i = 0 then (1 : Fin 2) else 0
  set τ₀ := delayTime c (x j) (x i t) t
  have hτ₀ : 0 ≤ τ₀ := delayTime_nonneg c (x j) (x i t) t
  refine ⟨by fin_cases i <;> decide,
    by simpa only [Nat.cast_ofNat, hsum_eq] using hvder i t ht, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (isInfluenceFn_counterPsi.nonneg (norm_nonneg _))]
  have hv_le : ‖v j (t - τ₀) - v i t‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add ((hv T hT.le).norm_le j (show t - τ₀ ≤ T by
      linarith [ht.2])) ((hv T hT.le).norm_le i ht.2)).trans (by norm_num))
  exact (mul_le_mul (counterPsi_le_half _) hv_le (norm_nonneg _) (by norm_num)).trans (by norm_num)

private lemma counter_x_sub_integral {c T a t : ℝ} {x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hT : 0 < T) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (hsol : IsDiscreteGlobalSol counterPsi c counterX0 counterV0 x v) :
    x 1 t - x 0 t = (x 1 a - x 0 a) + ∫ u in a..t, (v 1 u - v 0 u) := by
  have hint : ∀ i : Fin 2, IntervalIntegrable (v i) volume a t := fun i ↦
    ((hsol.continuousOn_vel i).mono (by
      rw [uIcc_of_le hat]; exact fun u hu ↦ hu.2.trans ht)).intervalIntegrable
  have hx : ∀ i : Fin 2, x i t - x i a = ∫ u in a..t, v i u := fun i ↦ by
    have hcont : ContinuousOn (x i) (Icc a t) :=
      (hsol.continuousOn_pos i).mono fun u hu ↦ hu.2.trans ht
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hat hcont
      (fun u hu ↦ ((hsol.solOn hT).hasDerivWithinAt_pos i
        ⟨ha.trans hu.1.le, hu.2.le.trans ht⟩).hasDerivAt
        (Icc_mem_nhds (ha.trans_lt hu.1) (hu.2.trans_le ht)) |>.hasDerivWithinAt)
      (hint i)).symm
  rw [intervalIntegral.integral_sub (hint 1) (hint 0), ← hx 1, ← hx 0]
  abel

private lemma counter_step_a {c : ℝ} {x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hc : 100 ≤ c) (hsol : IsDiscreteGlobalSol counterPsi c counterX0 counterV0 x v)
    (hv : ∀ S ≥ 0, InVelSpace 1 S v) :
    (∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 3.9, v i t = counterV0 i 0) ∧
      coord0 (x 1 3.9 - x 0 3.9) = 8.8 := by
  have hT : (0 : ℝ) < 3.9 := by norm_num
  have hlip := counter_x_lip hT.le hsol hv
  have hvel_deriv0 : ∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 3.9,
      HasDerivWithinAt (v i) 0 (Icc 0 3.9) t := fun i t ht ↦ by
    obtain ⟨_, hder, _⟩ := counter_vel_deriv_bound hc hT hsol hv i ht
    set j := if i = 0 then (1 : Fin 2) else 0
    set τ := delayTime c (x j) (x i t) t
    have hpos_t : posDiam x t ≤ 8.8 := by
      have hpos0 : posDiam x 0 = 1 := by
        rw [posDiam_def, ← posDiam_counterX0_zero, posDiam_def]
        congr 2; ext p; simp [hsol.pos_eq_ic p.1 le_rfl, hsol.pos_eq_ic p.2 le_rfl]
      have hv_cont : ∀ k : Fin 2, ContinuousOn (v k) (Icc 0 3.9) :=
        fun k ↦ (hsol.continuousOn_vel k).mono Icc_subset_Iic_self
      have hint_dv : IntervalIntegrable (velDiam v) volume 0 t :=
        ((velDiam_continuousOn hv_cont).mono (by
          rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hint_le : ∫ u in (0 : ℝ)..t, velDiam v u ≤ 2 * t := by
        have hconst : (∫ _ in (0 : ℝ)..t, (2 : ℝ)) = 2 * t := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
        exact (intervalIntegral.integral_mono_on ht.1 hint_dv intervalIntegrable_const
          fun u hu ↦ (velDiam_le_two_mul_velRadius v u).trans
            ((mul_le_mul_of_nonneg_left ((hv 3.9 hT.le).velRadius_le zero_le_one
              (hu.2.trans ht.2)) zero_le_two).trans_eq (by ring))).trans_eq hconst
      have hpd := posDiam_le_add_integral_velDiam (T := 3.9) ht hv_cont
        (fun k u hu ↦ (hsol.solOn hT).hasDerivWithinAt_pos k hu)
      linarith [ht.2]
    have hdel : ‖x j (t - τ) - x i t‖ ≤ (c / (c - 1)) * posDiam x t :=
      norm_delayed_sub_other_le i j (by linarith)
        fun u hu w hw ↦ hlip j u (hu.trans ht.2) w (hw.trans ht.2)
    have hc_ratio : c / (c - 1) ≤ 100 / 99 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hnorm_lt : ‖x j (t - τ) - x i t‖ ≤ 8.9 :=
      hdel.trans ((mul_le_mul hc_ratio hpos_t (posDiam_nonneg x t) (by norm_num)).trans
        (by norm_num))
    have habs : 0.1 ≤ |‖x j (t - τ) - x i t‖ - 9| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    simpa only [counterPsi_eq_zero_of_abs habs, zero_smul] using hder
  have hv_const : ∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 3.9, v i t = counterV0 i 0 := fun i t ht ↦ by
    have hbd := (convex_Icc (0 : ℝ) 3.9).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hvel_deriv0 i) (fun _ _ ↦ by rw [norm_zero]) ⟨le_rfl, hT.le⟩ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd
    rw [hbd, hsol.vel_eq_ic i le_rfl]
  refine ⟨hv_const, ?_⟩
  rw [counter_x_sub_integral hT le_rfl hT.le le_rfl hsol, hsol.pos_eq_ic 1 le_rfl,
    hsol.pos_eq_ic 0 le_rfl]
  have hint : ∫ u in (0 : ℝ)..3.9, (v 1 u - v 0 u) =
      ∫ _ in (0 : ℝ)..3.9, (counterV0 1 0 - counterV0 0 0) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hT.le] at hu; rw [hv_const 1 u hu, hv_const 0 u hu]
  rw [hint, intervalIntegral.integral_const, sub_zero, map_add, map_smul, smul_eq_mul]
  have hx0 : coord0 (counterX0 1 0 - counterX0 0 0) = 1 := by simp [counterX0, coord0_e0]
  have hv0 : coord0 (counterV0 1 0 - counterV0 0 0) = 2 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [counterV0, hne, ↓reduceIte, one_smul, map_sub, map_smul, coord0_e0,
      smul_eq_mul, mul_one]; norm_num
  rw [hx0, hv0]; norm_num

private lemma counter_step_b {c : ℝ} {x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hc : 100 ≤ c) (hsol : IsDiscreteGlobalSol counterPsi c counterX0 counterV0 x v)
    (hv : ∀ S ≥ 0, InVelSpace 1 S v) :
    1.2 ≤ coord0 (v 1 4.3 - v 0 4.3) ∧ 9.28 ≤ coord0 (x 1 4.3 - x 0 4.3) := by
  have hT : (0 : ℝ) < 4.3 := by norm_num
  obtain ⟨hv_a, hx_a⟩ := counter_step_a hc hsol hv
  have hv_lip : ∀ i : Fin 2, ∀ t ∈ Icc (3.9 : ℝ) 4.3, ‖v i t - v i 3.9‖ ≤ 0.4 := fun i t ht ↦ by
    have hbd := (convex_Icc (3.9 : ℝ) 4.3).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u (hu : u ∈ Icc 3.9 4.3) ↦
        (counter_vel_deriv_bound hc hT hsol hv i ⟨by linarith [hu.1], hu.2⟩).2.1.mono
          (Icc_subset_Icc_left (by norm_num)))
      (fun u (hu : u ∈ Icc 3.9 4.3) ↦
        (counter_vel_deriv_bound hc hT hsol hv i ⟨by linarith [hu.1], hu.2⟩).2.2)
      ⟨le_rfl, by norm_num⟩ ht
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (by linarith [ht.1])] at hbd
    linarith [ht.2]
  have hdiff_ge : ∀ t ∈ Icc (3.9 : ℝ) 4.3, 1.2 ≤ coord0 (v 1 t - v 0 t) := fun t ht ↦ by
    have h1 : |coord0 (v 1 t - v 1 3.9)| ≤ 0.4 := (abs_coord0_le_norm _).trans (hv_lip 1 t ht)
    have h0 : |coord0 (v 0 t - v 0 3.9)| ≤ 0.4 := (abs_coord0_le_norm _).trans (hv_lip 0 t ht)
    have hc1 : coord0 (v 1 3.9) = 1 := by
      rw [hv_a 1 3.9 ⟨by norm_num, le_rfl⟩]; simp [counterV0, coord0_e0]
    have hc0 : coord0 (v 0 3.9) = -1 := by
      rw [hv_a 0 3.9 ⟨by norm_num, le_rfl⟩]; simp [counterV0, coord0_e0]
    rw [map_sub] at h1 h0 ⊢; rw [hc1] at h1; rw [hc0] at h0
    linarith [(abs_le.mp h1).1, (abs_le.mp h0).2]
  refine ⟨hdiff_ge 4.3 ⟨by norm_num, le_rfl⟩, ?_⟩
  have hint : ∀ i : Fin 2, IntervalIntegrable (v i) volume 3.9 4.3 := fun i ↦
    ((hsol.continuousOn_vel i).mono (by
      rw [uIcc_of_le (by norm_num : (3.9 : ℝ) ≤ 4.3)]; exact fun _ hu ↦ hu.2)).intervalIntegrable
  have hint_c : IntervalIntegrable (fun u ↦ coord0 (v 1 u - v 0 u)) volume 3.9 4.3 :=
    (coord0.continuous.comp_continuousOn (((hsol.continuousOn_vel 1).sub
      (hsol.continuousOn_vel 0)).mono Icc_subset_Iic_self)).intervalIntegrable_of_Icc (by norm_num)
  have hint_ge : 0.48 ≤ ∫ u in (3.9 : ℝ)..4.3, coord0 (v 1 u - v 0 u) := by
    have hconst : (∫ _ in (3.9 : ℝ)..4.3, (1.2 : ℝ)) = 0.48 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    exact hconst ▸ intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint_c
      hdiff_ge
  rw [counter_x_sub_integral (a := 3.9) (t := 4.3) hT (by norm_num) (by norm_num) le_rfl hsol,
    map_add, hx_a, ← coord0.intervalIntegral_comp_comm ((hint 1).sub (hint 0))]
  linarith

private lemma counter_step_c_of_ge {c T : ℝ} {x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hc : 100 ≤ c) (hT : 4.3 ≤ T)
    (hsol : IsDiscreteGlobalSol counterPsi c counterX0 counterV0 x v)
    (hv : ∀ S ≥ 0, InVelSpace 1 S v)
    (hge : ∀ t ∈ Icc (4.3 : ℝ) T, 9.2 ≤ coord0 (x 1 t - x 0 t)) :
    (∀ i : Fin 2, ∀ t ∈ Icc (4.3 : ℝ) T, v i t = v i 4.3) ∧
      ∀ t ∈ Icc (4.3 : ℝ) T, 9.28 + 1.2 * (t - 4.3) ≤ coord0 (x 1 t - x 0 t) := by
  have hTpos : 0 < T := by linarith
  have hlip := counter_x_lip hTpos.le hsol hv
  have hvel_deriv0 : ∀ i : Fin 2, ∀ t ∈ Icc (4.3 : ℝ) T,
      HasDerivWithinAt (v i) 0 (Icc 4.3 T) t := fun i t ht ↦ by
    obtain ⟨_, hder, _⟩ := counter_vel_deriv_bound hc hTpos hsol hv i ⟨by linarith [ht.1], ht.2⟩
    set j := if i = 0 then (1 : Fin 2) else 0
    set τ := delayTime c (x j) (x i t) t
    have hnorm_ge : 9.2 ≤ ‖x i t - x j t‖ := by
      have hpair : ‖x i t - x j t‖ = |coord0 (x 1 t - x 0 t)| := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [j, norm_eq_abs_coord0, abs_sub_comm]
        · simp [j, norm_eq_abs_coord0]
      rw [hpair, abs_of_nonneg (by linarith [hge t ht])]
      exact hge t ht
    have hmul_tau : c * τ = ‖x j (t - τ) - x i t‖ := by
      rw [norm_sub_rev]
      exact mul_delayTime_eq (x i t) (by linarith : (1 : ℝ) < c)
        fun u hu w hw ↦ hlip j u (hu.trans ht.2) w (hw.trans ht.2)
    have htau_ge : ‖x i t - x j t‖ / (c + 1) ≤ τ :=
      sub_pos_div_le_delayTime (x i t) (by linarith : (1 : ℝ) < c)
        fun u hu w hw ↦ hlip j u (hu.trans ht.2) w (hw.trans ht.2)
    have hc_ratio : 100 / 101 ≤ c / (c + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hnorm_del : 9.1 ≤ ‖x j (t - τ) - x i t‖ := by
      have h1 : (c / (c + 1)) * ‖x i t - x j t‖ ≤ ‖x j (t - τ) - x i t‖ := by
        rw [← hmul_tau, div_mul_eq_mul_div, mul_comm c _]
        exact (mul_le_mul_of_nonneg_left htau_ge (by linarith)).trans_eq' (by ring)
      calc
        (9.1 : ℝ) ≤ (100 / 101) * 9.2 := by norm_num
        _ ≤ (c / (c + 1)) * 9.2 := mul_le_mul_of_nonneg_right hc_ratio (by norm_num)
        _ ≤ (c / (c + 1)) * ‖x i t - x j t‖ :=
            mul_le_mul_of_nonneg_left hnorm_ge (div_nonneg (by linarith) (by linarith))
        _ ≤ ‖x j (t - τ) - x i t‖ := h1
    have habs : 0.1 ≤ |‖x j (t - τ) - x i t‖ - 9| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact (hder.mono (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 4.3))).congr_deriv
      (by rw [counterPsi_eq_zero_of_abs habs, zero_smul])
  have hv_const : ∀ i : Fin 2, ∀ t ∈ Icc (4.3 : ℝ) T, v i t = v i 4.3 := fun i t ht ↦ by
    have hbd := (convex_Icc (4.3 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hvel_deriv0 i) (fun _ _ ↦ by rw [norm_zero]) ⟨le_rfl, hT⟩ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd; exact hbd
  refine ⟨hv_const, fun t ht ↦ ?_⟩
  obtain ⟨hv_b, hx_b⟩ := counter_step_b hc hsol hv
  have hcongr : ∫ u in (4.3 : ℝ)..t, (v 1 u - v 0 u) =
      ∫ _ in (4.3 : ℝ)..t, (v 1 4.3 - v 0 4.3) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht.1] at hu
      rw [hv_const 1 u ⟨hu.1, hu.2.trans ht.2⟩, hv_const 0 u ⟨hu.1, hu.2.trans ht.2⟩]
  rw [counter_x_sub_integral hTpos (by norm_num) ht.1 ht.2 hsol, hcongr,
    intervalIntegral.integral_const, map_add, map_smul, smul_eq_mul]
  nlinarith [ht.1]

/-- **Erratum witness (literal Theorem `\ref{thm:flocking}` without monotonicity)**:
there exists a `5`-Lipschitz nonmonotone influence function `ψ` (`0 ≤ ψ ≤ 1`) and a compatible,
bounded constant-velocity initial datum `(x₀, v₀)` satisfying `\eqref{ass:bb}`
(`ψ(d_x(0) + d_v(0)/η) > η` with `η = 1 / 4`) such that for every `c ≥ 100` and every global
solution `(x, v)` in `InVelSpace 1 T`, the spatial diameter grows linearly for `t ≥ 4.3` and
asymptotic flocking fails. -/
theorem thm_flocking_counterexample_nonmonotone :
    ∃ (ψ : ℝ → ℝ) (Lψ : ℝ) (x₀ v₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      IsInfluenceFn ψ Lψ ∧
      IsCompatibleIC x₀ v₀ ∧
      InVelSpace 1 0 v₀ ∧
      (∀ i : Fin 2, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0) ∧
      posDiam x₀ 0 = 1 ∧
      velDiam v₀ 0 = 2 ∧
      (∃ η > (0 : ℝ), η < ψ (posDiam x₀ 0 + velDiam v₀ 0 / η)) ∧
      ∀ c ≥ (100 : ℝ), ∀ x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1),
        IsDiscreteGlobalSol ψ c x₀ v₀ x v →
        (∀ T ≥ (0 : ℝ), InVelSpace 1 T v) →
        (∀ t ≥ (4.3 : ℝ), 9.28 + 1.2 * (t - 4.3) ≤ posDiam x t) ∧
          ¬ IsAsymptoticFlocking x v := by
  refine ⟨counterPsi, 5, counterX0, counterV0, isInfluenceFn_counterPsi, isCompatibleIC_counter,
    inVelSpace_counterV0, fun _ _ _ ↦ rfl, posDiam_counterX0_zero, velDiam_counterV0_zero,
    ⟨1 / 4, by norm_num, ?_⟩, fun c hc x v hsol hv ↦ ?_⟩
  · rw [posDiam_counterX0_zero, velDiam_counterV0_zero]; norm_num [counterPsi]
  · have hall_ge : ∀ t ≥ (4.3 : ℝ), 9.2 < coord0 (x 1 t - x 0 t) := by
      by_contra hnot; push Not at hnot; obtain ⟨b, hb43, hb_le⟩ := hnot
      let S : Set ℝ := { t ∈ Icc (4.3 : ℝ) b | coord0 (x 1 t - x 0 t) ≤ 9.2 }
      have hcont : ContinuousOn (fun t ↦ coord0 (x 1 t - x 0 t)) (Icc (4.3 : ℝ) b) :=
        coord0.continuous.comp_continuousOn
          (((hsol.continuousOn_pos 1).sub (hsol.continuousOn_pos 0)).mono fun _ ht ↦ ht.2)
      have hS_bdd : BddBelow S := ⟨4.3, fun _ ht ↦ ht.1.1⟩
      let Tstar := sInf S
      have hTstar_mem : Tstar ∈ S :=
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
          ⟨b, ⟨hb43, le_rfl⟩, hb_le⟩ hS_bdd
      have hTstar_gt : 4.3 < Tstar := lt_of_le_of_ne hTstar_mem.1.1 fun heq ↦ by
        have h928 := (counter_step_b hc hsol hv).2; rw [heq] at h928; linarith [hTstar_mem.2]
      have hge_Icc : ∀ t ∈ Icc (4.3 : ℝ) Tstar, 9.2 ≤ coord0 (x 1 t - x 0 t) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · let seq : ℕ → ℝ := fun n ↦ max 4.3 (Tstar - ((n : ℝ) + 1)⁻¹)
          have hseq_mem : ∀ n : ℕ, seq n ∈ Icc (4.3 : ℝ) b := fun n ↦ by
            have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
            exact ⟨le_max_left _ _, max_le hb43 (by linarith [hTstar_mem.1.2])⟩
          have hseq_ge : ∀ n : ℕ, 9.2 ≤ coord0 (x 1 (seq n) - x 0 (seq n)) := fun n ↦ by
            by_contra hlt_n
            have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
            exact (max_lt hTstar_gt (by linarith)).not_ge
              (csInf_le hS_bdd ⟨hseq_mem n, (not_le.mp hlt_n).le⟩)
          have hseq_lim : Tendsto seq atTop (𝓝 Tstar) := by
            have hsub : Tendsto (fun n : ℕ ↦ Tstar - ((n : ℝ) + 1)⁻¹) atTop (𝓝 Tstar) := by
              simpa using (tendsto_const_nhds (x := Tstar)).sub (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            simpa [seq, max_eq_right hTstar_gt.le] using
              (tendsto_const_nhds (x := (4.3 : ℝ))).max hsub
          exact ge_of_tendsto ((hcont Tstar hTstar_mem.1).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall hseq_mem⟩))
            (Eventually.of_forall hseq_ge)
        · by_contra hlt_t
          exact hlt.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans hTstar_mem.1.2⟩,
            (not_le.mp hlt_t).le⟩)
      have hcontr := (counter_step_c_of_ge hc hTstar_gt.le hsol hv hge_Icc).2 Tstar
        ⟨hTstar_gt.le, le_rfl⟩
      linarith [hTstar_mem.2]
    have hdiam : ∀ t ≥ (4.3 : ℝ), 9.28 + 1.2 * (t - 4.3) ≤ posDiam x t := fun t ht ↦
      ((counter_step_c_of_ge hc ht hsol hv fun u hu ↦ (hall_ge u hu.1).le).2 t
        ⟨ht, le_rfl⟩).trans ((le_abs_self _).trans
        ((abs_coord0_le_norm _).trans (norm_sub_le_posDiam x t 1 0)))
    refine ⟨hdiam, fun hflock ↦ ?_⟩
    rw [isAsymptoticFlocking_iff_exists_bound] at hflock
    obtain ⟨⟨M, hM⟩, _⟩ := hflock
    have hM0 : 0 ≤ M := (posDiam_nonneg x 0).trans (hM 0 le_rfl)
    linarith [hdiam (max 4.3 (M + 4.3)) (le_max_left _ _),
      hM (max 4.3 (M + 4.3)) (by linarith [le_max_left (4.3 : ℝ) (M + 4.3)]),
      le_max_right (4.3 : ℝ) (M + 4.3)]

end FlockingCounterexample

section PropositionCounterexample

/-- **Erratum witness (literal Proposition `\ref{corr:CS}` without monotonicity)**:
the `1`-Lipschitz influence function `ψ(r) = min r 1` satisfies `0 ≤ ψ ≤ 1` and
`liminf_{r → ∞} ψ(r) / r^0 = 1 > 0` (for `α = 0 > -1`), yet at initial diameters
`d_x(0) = d_v(0) = 0` no `η > 0` satisfies `\eqref{ass:bb}`. -/
theorem corr_CS_counterexample_nonmonotone :
    ∃ (ψ : ℝ → ℝ) (Lψ α : ℝ),
      IsInfluenceFn ψ Lψ ∧
      (-1 : ℝ) < α ∧
      (∀ r ≥ (1 : ℝ), 1 * r ^ α ≤ ψ r) ∧
      Tendsto (fun r : ℝ ↦ ψ r / r ^ α) atTop (𝓝 1) ∧
      (0 : ℝ) < Filter.liminf (fun r : ℝ ↦ ψ r / r ^ α) atTop ∧
      (∃ x₀ v₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1),
        IsCompatibleIC x₀ v₀ ∧ InVelSpace 1 0 v₀ ∧
        posDiam x₀ 0 = 0 ∧ velDiam v₀ 0 = 0 ∧
        ¬ ∃ η > (0 : ℝ), η < ψ (posDiam x₀ 0 + velDiam v₀ 0 / η)) := by
  let ψ : ℝ → ℝ := fun r ↦ min r 1
  have hψ : IsInfluenceFn ψ 1 := by
    rw [isInfluenceFn_iff]
    refine ⟨fun r hr ↦ ⟨le_min hr zero_le_one, min_le_right r 1⟩, fun r₁ _ r₂ _ ↦ ?_⟩
    rw [one_mul]
    rcases le_total r₁ 1 with h1 | h1 <;> rcases le_total r₂ 1 with h2 | h2 <;>
      simp only [ψ, min_eq_left, min_eq_right, h1, h2, abs_le] <;>
      constructor <;> linarith [le_abs_self (r₁ - r₂), neg_le_abs (r₁ - r₂)]
  have hlim : Tendsto (fun r : ℝ ↦ ψ r / r ^ (0 : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simp [ψ, min_eq_right hr]
  have hpd0 : posDiam (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 = 0 :=
    le_antisymm ((posDiam_le_iff _ le_rfl).mpr fun _ _ ↦ by simp) (posDiam_nonneg _ _)
  have hvd0 : velDiam (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 = 0 :=
    le_antisymm ((velDiam_le_iff _ le_rfl).mpr fun _ _ ↦ by simp) (velDiam_nonneg _ _)
  refine ⟨ψ, 1, 0, hψ, by norm_num, fun r hr ↦ by simp [ψ, min_eq_right hr], hlim,
    by rw [hlim.liminf_eq]; exact zero_lt_one, fun _ _ ↦ 0, fun _ _ ↦ 0,
    (isCompatibleIC_iff _ _).mpr ⟨fun _ ↦ continuousOn_const, fun _ _ _ ↦ by simp⟩,
    (inVelSpace_iff _ _ _).mpr ⟨fun _ ↦ continuousOn_const, fun _ _ _ ↦ by simp⟩,
    hpd0, hvd0, fun ⟨η, hη, hgt⟩ ↦ ?_⟩
  rw [hpd0, hvd0, zero_div, add_zero] at hgt
  have hψ0 : ψ 0 = 0 := min_eq_left zero_le_one
  linarith

end PropositionCounterexample


section GammaGammaCounterexample

private noncomputable def bumpPhi (t : ℝ) : ℝ :=
  if t ∈ Icc (-5 / 2 : ℝ) (-1 / 2) then
    (1 / (2 * Real.pi)) * (1 - Real.cos (Real.pi * (t + 1 / 2)))
  else 0

private noncomputable def bumpPhi' (t : ℝ) : ℝ :=
  if t ∈ Icc (-5 / 2 : ℝ) (-1 / 2) then (1 / 2) * Real.sin (Real.pi * (t + 1 / 2)) else 0

private lemma bumpPhi_zero_le {t : ℝ} (ht : t ≤ -5 / 2) : bumpPhi t = 0 ∧ bumpPhi' t = 0 := by
  refine ⟨?_, ?_⟩ <;> [dsimp [bumpPhi]; dsimp [bumpPhi']] <;> split_ifs with h
  · rw [le_antisymm ht h.1, show Real.pi * ((-5 / 2 : ℝ) + 1 / 2) = -(2 * Real.pi) by ring,
      Real.cos_neg, Real.cos_two_pi, sub_self, mul_zero]
  · rfl
  · rw [le_antisymm ht h.1, show Real.pi * ((-5 / 2 : ℝ) + 1 / 2) = -(2 * Real.pi) by ring,
      Real.sin_neg, Real.sin_two_pi, neg_zero, mul_zero]
  · rfl

private lemma bumpPhi_zero_ge {t : ℝ} (ht : -1 / 2 ≤ t) : bumpPhi t = 0 ∧ bumpPhi' t = 0 := by
  refine ⟨?_, ?_⟩ <;> [dsimp [bumpPhi]; dsimp [bumpPhi']] <;> split_ifs with h
  · rw [le_antisymm h.2 ht, show Real.pi * ((-1 / 2 : ℝ) + 1 / 2) = 0 by ring,
      Real.cos_zero, sub_self, mul_zero]
  · rfl
  · rw [le_antisymm h.2 ht, show Real.pi * ((-1 / 2 : ℝ) + 1 / 2) = 0 by ring,
      Real.sin_zero, mul_zero]
  · rfl

private lemma bumpPhi_bounds (t : ℝ) : 0 ≤ bumpPhi t ∧ bumpPhi t ≤ 1 / Real.pi := by
  dsimp [bumpPhi]; split_ifs
  · have h2 : 1 - Real.cos (Real.pi * (t + 1 / 2)) ≤ 2 := by
      linarith [Real.neg_one_le_cos (Real.pi * (t + 1 / 2))]
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)), ?_⟩
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])
  · exact ⟨le_rfl, div_nonneg zero_le_one Real.pi_pos.le⟩

private lemma continuous_bumpPhi' : Continuous bumpPhi' := by
  have h1 : ContinuousOn bumpPhi' (Iic (-5 / 2)) :=
    continuousOn_const.congr fun t ht ↦ (bumpPhi_zero_le ht).2
  have h2 : ContinuousOn bumpPhi' (Icc (-5 / 2) (-1 / 2)) :=
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.add continuous_const))) :
      Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (Real.pi * (t + 1 / 2))).continuousOn).congr
      fun t ht ↦ by simp [bumpPhi', ht.1, ht.2]
  have h3 : ContinuousOn bumpPhi' (Ici (-1 / 2)) :=
    continuousOn_const.congr fun t ht ↦ (bumpPhi_zero_ge ht).2
  have h123 := (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rwa [Set.Iic_union_Icc (min_le_left _ _), max_eq_right (by norm_num), Set.Iic_union_Ici,
    continuousOn_univ] at h123

private lemma hasDerivAt_bumpPhi (t : ℝ) : HasDerivAt bumpPhi (bumpPhi' t) t := by
  let f : ℝ → ℝ := fun y ↦ (1 / (2 * Real.pi)) * (1 - Real.cos (Real.pi * (y + 1 / 2)))
  let f' : ℝ → ℝ := fun y ↦ (1 / 2) * Real.sin (Real.pi * (y + 1 / 2))
  have hf_der : ∀ y, HasDerivAt f (f' y) y := fun y ↦ by
    have hd_aff : HasDerivAt (fun z ↦ Real.pi * (z + 1 / 2)) Real.pi y :=
      (((hasDerivAt_id y).add_const (1 / 2 : ℝ)).const_mul Real.pi).congr_deriv (by ring)
    exact (((hasDerivAt_const y (1 : ℝ)).sub hd_aff.cos).const_mul
      (1 / (2 * Real.pi))).congr_deriv (by dsimp [f']; field_simp [Real.pi_ne_zero]; ring)
  have hmid : ∀ y ∈ Icc (-5 / 2 : ℝ) (-1 / 2),
      HasDerivWithinAt bumpPhi (f' y) (Icc (-5 / 2) (-1 / 2)) y := fun y hy ↦
    (hf_der y).hasDerivWithinAt.congr (fun z hz ↦ by simp [bumpPhi, hz.1, hz.2, f])
      (by simp [bumpPhi, hy.1, hy.2, f])
  have hleft : ∀ y ∈ Iic (-5 / 2 : ℝ), HasDerivWithinAt bumpPhi 0 (Iic (-5 / 2)) y := fun y hy ↦
    (hasDerivAt_const y (0 : ℝ)).hasDerivWithinAt.congr
      (fun z hz ↦ (bumpPhi_zero_le hz).1) (bumpPhi_zero_le hy).1
  have hright : ∀ y ∈ Ici (-1 / 2 : ℝ), HasDerivWithinAt bumpPhi 0 (Ici (-1 / 2)) y := fun y hy ↦
    (hasDerivAt_const y (0 : ℝ)).hasDerivWithinAt.congr
      (fun z hz ↦ (bumpPhi_zero_ge hz).1) (bumpPhi_zero_ge hy).1
  rcases lt_trichotomy t (-5 / 2) with hlt1 | rfl | hgt1
  · exact (hleft t hlt1.le).hasDerivAt (Iic_mem_nhds hlt1) |>.congr_deriv
      (bumpPhi_zero_le hlt1.le).2.symm
  · have hm : f' (-5 / 2) = 0 := by
      dsimp [f']; rw [show Real.pi * ((-5 / 2 : ℝ) + 1 / 2) = -(2 * Real.pi) by ring,
        Real.sin_neg, Real.sin_two_pi, neg_zero, mul_zero]
    have hu := (hleft (-5 / 2) le_rfl).union
      ((hmid (-5 / 2) ⟨le_rfl, by norm_num⟩).congr_deriv hm)
    rw [Set.Iic_union_Icc (min_le_left _ _), max_eq_right (by norm_num)] at hu
    rw [(bumpPhi_zero_le le_rfl).2]
    exact hu.hasDerivAt (Iic_mem_nhds (by norm_num))
  · rcases lt_trichotomy t (-1 / 2) with hlt2 | rfl | hgt2
    · rw [show bumpPhi' t = f' t by simp [bumpPhi', hgt1.le, hlt2.le, f']]
      exact (hmid t ⟨hgt1.le, hlt2.le⟩).hasDerivAt (Icc_mem_nhds hgt1 hlt2)
    · have hm : f' (-1 / 2) = 0 := by
        dsimp [f']; rw [show Real.pi * ((-1 / 2 : ℝ) + 1 / 2) = 0 by ring, Real.sin_zero, mul_zero]
      have hu := ((hmid (-1 / 2) ⟨by norm_num, le_rfl⟩).congr_deriv hm).union
        (hright (-1 / 2) le_rfl)
      rw [Set.Icc_union_Ici (le_max_right _ _), min_eq_left (by norm_num)] at hu
      rw [(bumpPhi_zero_ge le_rfl).2]
      exact hu.hasDerivAt (Ici_mem_nhds (by norm_num))
    · exact (hright t hgt2.le).hasDerivAt (Ici_mem_nhds hgt2) |>.congr_deriv
        (bumpPhi_zero_ge hgt2.le).2.symm

private lemma bumpPhi'_lip (t₁ t₂ : ℝ) : |bumpPhi' t₁ - bumpPhi' t₂| ≤ 2 * |t₁ - t₂| := by
  let clamp : ℝ → ℝ := fun t ↦ max (-5 / 2 : ℝ) (min (-1 / 2) t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (-5 / 2 : ℝ) (-1 / 2) := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t : ℝ, bumpPhi' t = bumpPhi' (clamp t) := fun t ↦ by
    rcases le_or_gt t (-5 / 2) with h1 | h1
    · rw [show clamp t = -5 / 2 from max_eq_left (min_le_of_right_le h1),
        (bumpPhi_zero_le h1).2, (bumpPhi_zero_le le_rfl).2]
    · rcases le_or_gt t (-1 / 2) with h2 | h2
      · rw [show clamp t = t from by
          dsimp [clamp]; rw [min_eq_right h2, max_eq_right (by linarith)]]
      · rw [show clamp t = -1 / 2 from by
          dsimp [clamp]; rw [min_eq_left h2.le, max_eq_right (by norm_num)],
          (bumpPhi_zero_ge h2.le).2, (bumpPhi_zero_ge le_rfl).2]
  have hmin_lip : |min (-1 / 2) t₁ - min (-1 / 2) t₂| ≤ |t₁ - t₂| := by
    have h := abs_max_sub_max_le (-(-1 / 2 : ℝ)) (-t₁) (-t₂)
    have heq (x : ℝ) : min (-1 / 2 : ℝ) x = -max (-(-1 / 2)) (-x) := by
      rcases le_total (-1 / 2) x with h1 | h1 <;>
        [rw [min_eq_left h1, max_eq_left (by linarith), neg_neg];
         rw [min_eq_right h1, max_eq_right (by linarith), neg_neg]]
    simpa only [heq, neg_sub_neg, abs_neg, abs_sub_comm] using h
  have hclamp_lip : |clamp t₁ - clamp t₂| ≤ |t₁ - t₂| :=
    (abs_max_sub_max_le (-5 / 2) _ _).trans hmin_lip
  let g : ℝ → ℝ := fun t ↦ (1 / 2) * Real.sin (Real.pi * (t + 1 / 2))
  have hg_der : ∀ t ∈ Icc (-5 / 2 : ℝ) (-1 / 2),
      HasDerivWithinAt g ((Real.pi / 2) * Real.cos (Real.pi * (t + 1 / 2)))
        (Icc (-5 / 2) (-1 / 2)) t := fun t _ ↦ by
    have hd_aff : HasDerivAt (fun y ↦ Real.pi * (y + 1 / 2)) Real.pi t :=
      (((hasDerivAt_id t).add_const (1 / 2 : ℝ)).const_mul Real.pi).congr_deriv (by ring)
    exact ((hd_aff.sin.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt
  have hg_bd : ∀ t ∈ Icc (-5 / 2 : ℝ) (-1 / 2),
      ‖(Real.pi / 2) * Real.cos (Real.pi * (t + 1 / 2))‖ ≤ 2 := fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (by linarith [Real.pi_lt_four])
  have hg_lip := (convex_Icc (-5 / 2 : ℝ) (-1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_der hg_bd (hclamp_mem t₂) (hclamp_mem t₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hg_lip
  have heq : ∀ t, g (clamp t) = bumpPhi' (clamp t) := fun t ↦ by
    simp [bumpPhi', (hclamp_mem t).1, (hclamp_mem t).2, g]
  rw [hclamp_eq t₁, hclamp_eq t₂, ← heq t₁, ← heq t₂]
  exact hg_lip.trans (mul_le_mul_of_nonneg_left hclamp_lip (by norm_num))

private noncomputable def bumpRepPath : RepPathSpace 1 1 1 :=
  let hcont_x : Continuous (fun t : Set.Iic (1 : ℝ) ↦ bumpPhi (t : ℝ) • e0) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_bumpPhi t).continuousAt).comp continuous_subtype_val |>.smul continuous_const
  let xM : BoundedPath 1 1 :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Set.Iic (1 : ℝ) ↦ bumpPhi (t : ℝ) • e0) hcont_x (1 / Real.pi) fun t ↦ by
        rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (bumpPhi_bounds t.1).1]
        exact (bumpPhi_bounds t.1).2
  let vM : BoundedPath 1 1 :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Set.Iic (1 : ℝ) ↦ bumpPhi' (t : ℝ) • e0)
      ((continuous_bumpPhi'.comp continuous_subtype_val).smul continuous_const) 1 fun t ↦ by
        rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
        dsimp [bumpPhi']
        split_ifs
        · rw [abs_mul, abs_of_pos (by norm_num)]
          exact (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)).trans (by norm_num)
        · simp
  RepPathSpace.mk xM vM <| by
    rw [isRepPath_iff]
    refine ⟨fun t ↦ ?_, fun t₁ t₂ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · change ‖bumpPhi' (t : ℝ) • e0‖ ≤ 1
      rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
      dsimp [bumpPhi']
      split_ifs
      · rw [abs_mul, abs_of_pos (by norm_num)]
        exact (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)).trans (by norm_num)
      · simp
    · change ‖bumpPhi' (t₁ : ℝ) • e0 - bumpPhi' (t₂ : ℝ) • e0‖ ≤ 2 * 1 * |(t₁ : ℝ) - (t₂ : ℝ)|
      rw [← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
      exact (bumpPhi'_lip _ _).trans_eq (by ring)
    · have hcongr : ∫ u in (t₁ : ℝ)..(t₂ : ℝ), vM (clampIic 1 u) =
          ∫ u in (t₁ : ℝ)..(t₂ : ℝ), bumpPhi' u • e0 := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hu1 : u ≤ 1 := by
          rcases mem_uIcc.mp hu with ⟨_, h⟩ | ⟨_, h⟩
          · exact h.trans t₂.2
          · exact h.trans t₁.2
        change bumpPhi' (clampIic 1 u : ℝ) • e0 = bumpPhi' u • e0
        rw [clampIic_of_le hu1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (t₁ : ℝ)) (b := (t₂ : ℝ))
        (fun t _ ↦ hasDerivAt_bumpPhi t) (continuous_bumpPhi'.intervalIntegrable _ _)
      change bumpPhi (t₂ : ℝ) • e0 - bumpPhi (t₁ : ℝ) • e0 = _
      rw [hcongr, intervalIntegral.integral_smul_const, hftc, ← sub_smul]

private lemma bumpRepPath_pos_vel {t : ℝ} (ht : t ≤ 1) :
    bumpRepPath.pos t = bumpPhi t • e0 ∧ bumpRepPath.vel t = bumpPhi' t • e0 := by
  constructor
  · rw [RepPathSpace.pos_def, clampIic_of_le ht]; rfl
  · rw [RepPathSpace.vel_def, clampIic_of_le ht]; rfl

/-- **Erratum witness (literal `L^\infty(0, t)` bounds in `\label{lem:gamma-gamma}`)**:
there exist `γ ξ : RepPathSpace 1 1 1` coinciding identically on `[0, 1]` and `x = y = (2 : ℝ) • e₀`
such that both `mfGamma 2 0 x γ - mfGamma 2 0 y ξ` and `mfPi 2 0 x γ - mfPi 2 0 y ξ` have
strictly positive norm, showing that the literal `L^\infty(0, t)` right-hand sides in
`\eqref{GammaGamma}` and `\eqref{PiPi}` vanish while the left-hand sides do not. -/
theorem lem_gamma_gamma_Linfty_zero_t_counterexample :
    ∃ (γ ξ : RepPathSpace 1 1 1) (x y : EuclideanSpace ℝ (Fin 1)),
      (∀ u ∈ Icc (0 : ℝ) 1, γ.pos u = ξ.pos u ∧ γ.vel u = ξ.vel u) ∧
      x = y ∧
      0 < ‖mfGamma 2 0 x γ - mfGamma 2 0 y ξ‖ ∧
      0 < ‖mfPi 2 0 x γ - mfPi 2 0 y ξ‖ := by
  let γ : RepPathSpace 1 1 1 := RepPathSpace.const zero_le_one 0
  let ξ : RepPathSpace 1 1 1 := bumpRepPath
  let x : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e0
  set τ := delayTime 2 ξ.pos x 0
  have hτ_nn : 0 ≤ τ := delayTime_nonneg 2 ξ.pos x 0
  have hmul : 2 * τ = ‖x - ξ.pos (0 - τ)‖ :=
    mul_delayTime_eq x (s := 1) (by norm_num) fun u _ w _ ↦ ξ.norm_pos_sub_le (by linarith)
      (by linarith)
  have hpos_eq : ξ.pos (0 - τ) = bumpPhi (-τ) • e0 := by
    rw [zero_sub]; exact (bumpRepPath_pos_vel (by linarith)).1
  have hvel_eq : ξ.vel (0 - τ) = bumpPhi' (-τ) • e0 := by
    rw [zero_sub]; exact (bumpRepPath_pos_vel (by linarith)).2
  have hbd_phi := bumpPhi_bounds (-τ)
  have hpi3 : 1 / Real.pi < 1 / 3 :=
    one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_three
  have htau_eq : 2 * τ = 2 - bumpPhi (-τ) := by
    rw [hmul, hpos_eq, show x = (2 : ℝ) • e0 from rfl, ← sub_smul, norm_smul, norm_e0, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [hbd_phi.2])]
  have htau_mem : -τ ∈ Ioo (-5 / 2 : ℝ) (-1 / 2) := ⟨by linarith, by linarith⟩
  have harg : Real.pi * (-τ + 1 / 2) ∈ Ioo (-Real.pi) 0 := by
    have h1 : -1 < -τ + 1 / 2 := by linarith
    have h2 : -τ + 1 / 2 < 0 := by linarith
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_lt : Real.cos (Real.pi * (-τ + 1 / 2)) < 1 := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hpos_arg : -(Real.pi * (-τ + 1 / 2)) ∈ Icc 0 Real.pi :=
      ⟨by linarith [harg.2], by linarith [harg.1]⟩
    have hlt := Real.strictAntiOn_cos h0_mem hpos_arg (by linarith [harg.2])
    rwa [Real.cos_neg, Real.cos_zero] at hlt
  have hphi_pos : 0 < bumpPhi (-τ) := by
    simp only [bumpPhi, htau_mem.1.le, htau_mem.2.le, mem_Icc, and_self, ↓reduceIte]
    exact mul_pos (by positivity) (sub_pos.mpr hcos_lt)
  have hphi'_neg : bumpPhi' (-τ) < 0 := by
    have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt harg.2 harg.1
    simp only [bumpPhi', htau_mem.1.le, htau_mem.2.le, mem_Icc, and_self, ↓reduceIte]
    linarith
  refine ⟨γ, ξ, x, x, fun u hu ↦ ?_, rfl, ?_, ?_⟩
  · have hu0 : -1 / 2 ≤ u := by linarith [hu.1]
    simp only [γ, RepPathSpace.const_pos, RepPathSpace.const_vel, ξ,
      (bumpRepPath_pos_vel hu.2).1, (bumpRepPath_pos_vel hu.2).2,
      (bumpPhi_zero_ge hu0).1, (bumpPhi_zero_ge hu0).2, zero_smul, and_self]
  · rw [mfGamma_def, mfGamma_def, RepPathSpace.const_pos, hpos_eq, zero_sub,
      norm_neg, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos hphi_pos]
    exact hphi_pos
  · rw [mfPi_def, mfPi_def, RepPathSpace.const_vel, hvel_eq, zero_sub,
      norm_neg, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    exact abs_pos.mpr hphi'_neg.ne

end GammaGammaCounterexample

section LipschZCounterexample

private noncomputable def xiSeq (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ((1 / ((k : ℝ) + 1)) * Real.sin (((k : ℝ) + 1) * t)) • e0

private noncomputable def xiSeq' (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (Real.cos (((k : ℝ) + 1) * t)) • e0

private noncomputable def zTraj (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t ≤ 0 then xiSeq k t else t • e0

private noncomputable def zVel (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t ≤ 0 then xiSeq' k t else e0

private lemma hasDerivAt_xiSeq (k : ℕ) (t : ℝ) : HasDerivAt (xiSeq k) (xiSeq' k t) t := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd_aff : HasDerivAt (fun y ↦ ((k : ℝ) + 1) * y) ((k : ℝ) + 1) t := by
    simpa using (hasDerivAt_id t).const_mul ((k : ℝ) + 1)
  have hd_sc : HasDerivAt (fun y ↦ (1 / ((k : ℝ) + 1)) * Real.sin (((k : ℝ) + 1) * y))
      (Real.cos (((k : ℝ) + 1) * t)) t :=
    ((hd_aff.sin).const_mul (1 / ((k : ℝ) + 1))).congr_deriv (by field_simp [hk])
  exact hd_sc.smul_const e0

private lemma hasDerivAt_zTraj (k : ℕ) (t : ℝ) : HasDerivAt (zTraj k) (zVel k t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : zTraj k =ᶠ[𝓝 t] xiSeq k := Eventually.mono (Iio_mem_nhds hlt)
      fun y hy ↦ by dsimp [zTraj]; split_ifs <;> [rfl; linarith [mem_Iio.mp hy]]
    rw [show zVel k t = xiSeq' k t by simp [zVel, hlt.le]]
    exact (hasDerivAt_xiSeq k t).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (zTraj k) e0 (Iic 0) 0 := by
      have hcongr : EqOn (zTraj k) (xiSeq k) (Iic 0) := fun y (hy : y ≤ 0) ↦ by simp [zTraj, hy]
      exact ((hasDerivAt_xiSeq k 0).hasDerivWithinAt.congr_of_eventuallyEq
        (hcongr.eventuallyEq_of_mem self_mem_nhdsWithin) (hcongr le_rfl)).congr_deriv
        (by simp [xiSeq'])
    have hright : HasDerivWithinAt (zTraj k) e0 (Ici 0) 0 := by
      have hcongr : EqOn (zTraj k) (fun y : ℝ ↦ y • e0) (Ici 0) := fun y (hy : 0 ≤ y) ↦ by
        rcases eq_or_lt_of_le hy with rfl | hpos
        · simp [zTraj, xiSeq]
        · simp [zTraj, not_le_of_gt hpos]
      exact ((hasDerivAt_id (0 : ℝ)).smul_const e0).hasDerivWithinAt.congr_of_eventuallyEq
        (hcongr.eventuallyEq_of_mem self_mem_nhdsWithin) (hcongr le_rfl) |>.congr_deriv (by simp)
    have hu := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    rwa [show zVel k 0 = e0 by simp [zVel, xiSeq']]
  · have hev : zTraj k =ᶠ[𝓝 t] fun y : ℝ ↦ y • e0 :=
      Eventually.mono (Ioi_mem_nhds hgt) fun y hy ↦ by simp [zTraj, not_le_of_gt hy]
    rw [show zVel k t = e0 by simp [zVel, not_le_of_gt hgt]]
    exact (((hasDerivAt_id t).smul_const e0).congr_deriv (by simp)).congr_of_eventuallyEq hev

private lemma inLiteralOmega_xiSeq (k : ℕ) : InLiteralOmega 1 0 (xiSeq k) := by
  have hnorm_v : ∀ t : ℝ, ‖xiSeq' k t‖ ≤ 1 := fun t ↦ by
    rw [xiSeq', norm_smul, norm_e0, mul_one, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  refine ⟨⟨1, fun t _ ↦ ?_⟩, fun t₁ _ t₂ _ ↦ ?_, xiSeq' k, ?_,
    fun t _ ↦ (hasDerivAt_xiSeq k t).hasDerivWithinAt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · rw [xiSeq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
    exact (mul_le_mul (div_le_one_of_le₀ (by linarith) (by positivity))
      (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_xiSeq k t).hasDerivWithinAt) (fun t _ ↦ hnorm_v t)
      (mem_univ t₂) (mem_univ t₁)
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
      continuous_const).continuousOn
  · rw [le_antisymm ht₁.2 ht₁.1, le_antisymm ht₂.2 ht₂.1, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)

private lemma inLiteralOmega_zTraj (k : ℕ) : InLiteralOmega 1 1 (zTraj k) := by
  have hnorm_v : ∀ t : ℝ, ‖zVel k t‖ ≤ 1 := fun t ↦ by
    dsimp [zVel]; split_ifs
    · rw [xiSeq', norm_smul, norm_e0, mul_one, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    · rw [norm_e0]
  have hcont_v : Continuous (zVel k) := by
    refine continuous_if_le continuous_id continuous_const
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
        continuous_const).continuousOn continuousOn_const
      fun t ht ↦ by rw [show t = 0 from ht]; simp [xiSeq']
  refine ⟨⟨1, fun t ht ↦ ?_⟩, fun t₁ _ t₂ _ ↦ ?_, zVel k, hcont_v.continuousOn,
    fun t _ ↦ (hasDerivAt_zTraj k t).hasDerivWithinAt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · dsimp [zTraj]; split_ifs with h0
    · rw [xiSeq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
      exact (mul_le_mul (div_le_one_of_le₀ (by linarith) (by positivity))
        (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (lt_of_not_ge h0)]
      exact ht
  · exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_zTraj k t).hasDerivWithinAt) (fun t _ ↦ hnorm_v t)
      (mem_univ t₂) (mem_univ t₁)
  · have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1, zVel k t = e0 := fun t ht ↦ by
      dsimp [zVel]; split_ifs with h0
      · rw [le_antisymm h0 ht.1]; simp [xiSeq']
      · rfl
    rw [hv_eq t₁ ht₁, hv_eq t₂ ht₂, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)

/-- **Erratum witness (literal `\label{lem:LipschZ}` under literal `\eqref{def:norm}` at
`T = 0`)**: for `s = 1`, `c = 2`, `T = 1`, `ψ ≡ 0`, there exist `η₀ = 0` and a sequence `ξ₀ k` in
`InLiteralOmega 1 0` converging to `η₀` in `L^∞(-∞, 0)` with `‖ξ₀ k t - η₀ t‖ ≤ 1 / (k + 1)`,
while the corresponding `ψ = 0` characteristic trajectories in `InLiteralOmega 1 1` satisfy
`‖(Z_ξ k)' t - Z_η' t‖ = 1` on `[0, 1]`, so no Lipschitz bound
`‖Z_ξ k - Z_η‖_{Ω_1^1} ≤ L * ‖ξ₀ k - η₀‖_{Ω_1^0}` holds. -/
theorem lem_LipschZ_literal_norm_counterexample :
    ∃ (η₀ : ℝ → EuclideanSpace ℝ (Fin 1))
      (ξ₀ : ℕ → ℝ → EuclideanSpace ℝ (Fin 1))
      (Zη : ℝ → EuclideanSpace ℝ (Fin 1))
      (Zξ : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)),
      InLiteralOmega 1 0 η₀ ∧
      (∀ k : ℕ, InLiteralOmega 1 0 (ξ₀ k)) ∧
      InLiteralOmega 1 1 Zη ∧
      (∀ k : ℕ, InLiteralOmega 1 1 (Zξ k)) ∧
      (∀ t ≤ (0 : ℝ), Zη t = η₀ t) ∧
      (∀ (ρ : WT 1 1 1), ∀ t ∈ Icc (0 : ℝ) 1,
        Zη t = η₀ 0 + ∫ u in (0 : ℝ)..t, deriv Zη u ∧
        deriv Zη t = deriv η₀ 0 +
          ∫ u in (0 : ℝ)..t, mfForce (fun _ ↦ 0) 2 u ρ (Zη u) (deriv Zη u)) ∧
      (∀ k : ℕ, ∀ t ≤ (0 : ℝ), Zξ k t = ξ₀ k t) ∧
      (∀ (ρ : WT 1 1 1) (k : ℕ), ∀ t ∈ Icc (0 : ℝ) 1,
        Zξ k t = ξ₀ k 0 + ∫ u in (0 : ℝ)..t, deriv (Zξ k) u ∧
        deriv (Zξ k) t = deriv (ξ₀ k) 0 +
          ∫ u in (0 : ℝ)..t, mfForce (fun _ ↦ 0) 2 u ρ (Zξ k u) (deriv (Zξ k) u)) ∧
      (∀ k : ℕ, ∀ t ≤ (0 : ℝ), ‖ξ₀ k t - η₀ t‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (Zξ k) t - deriv Zη t‖ = 1) ∧
      ¬ ∃ L : ℝ, ∀ k : ℕ,
        sSup { r : ℝ | ∃ t ≤ (1 : ℝ), r = ‖Zξ k t - Zη t‖ } +
          sSup { r : ℝ | ∃ t ∈ Ioo (0 : ℝ) 1, r = ‖deriv (Zξ k) t - deriv Zη t‖ } ≤
          L * sSup { r : ℝ | ∃ t ≤ (0 : ℝ), r = ‖ξ₀ k t - η₀ t‖ } := by
  let η₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Zη : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hzero_om : ∀ T : ℝ, InLiteralOmega 1 T (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) := fun _ ↦
    ⟨⟨0, fun _ _ ↦ by simp⟩, fun _ _ _ _ ↦ by simp, 0, continuousOn_const,
      fun t _ ↦ (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).hasDerivWithinAt,
      fun _ _ _ _ ↦ by simp⟩
  have hZ_deriv : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, deriv (zTraj k) t = e0 := fun k t ht ↦ by
    have hvel : zVel k t = e0 := by
      dsimp [zVel]; split_ifs with h0
      · rw [le_antisymm h0 ht.1]; simp [xiSeq']
      · rfl
    rw [(hasDerivAt_zTraj k t).deriv, hvel]
  have hξ_bd : ∀ k : ℕ, ∀ t ≤ (0 : ℝ), ‖xiSeq k t - η₀ t‖ ≤ 1 / ((k : ℝ) + 1) := fun k t _ ↦ by
    rw [show η₀ t = 0 from rfl, sub_zero, xiSeq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hZ_diff_deriv : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (zTraj k) t - deriv Zη t‖ = 1 := fun k t ht ↦ by
    rw [hZ_deriv k t ht, (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).deriv,
      sub_zero, norm_e0]
  refine ⟨η₀, xiSeq, Zη, zTraj, hzero_om 0, inLiteralOmega_xiSeq, hzero_om 1, inLiteralOmega_zTraj,
    fun _ _ ↦ rfl, fun ρ t _ ↦ ⟨by simp [Zη, η₀], by simp [Zη, η₀, mfForce_def]⟩,
    fun k t ht ↦ by dsimp [zTraj]; split_ifs; rfl, fun ρ k t ht ↦ ?_, hξ_bd, hZ_diff_deriv, ?_⟩
  · constructor
    · have hcongr : ∫ u in (0 : ℝ)..t, deriv (zTraj k) u = ∫ _ in (0 : ℝ)..t, e0 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le ht.1] at hu; exact hZ_deriv k u ⟨hu.1, hu.2.trans ht.2⟩
      rw [show xiSeq k 0 = 0 by simp [xiSeq], zero_add, hcongr, intervalIntegral.integral_const,
        sub_zero]
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp [zTraj, xiSeq]
      · simp [zTraj, not_le_of_gt hpos]
    · have hmf : ∀ u : ℝ, mfForce (fun _ ↦ 0) 2 u ρ (zTraj k u) (deriv (zTraj k) u) = 0 :=
        fun u ↦ by rw [mfForce_def]; simp
      simp_rw [hmf]
      rw [intervalIntegral.integral_zero, add_zero,
        show deriv (xiSeq k) 0 = e0 by simpa [xiSeq'] using (hasDerivAt_xiSeq k 0).deriv,
        hZ_deriv k t ht]
  · rintro ⟨L, hL⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max L 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hS1_pos : 0 ≤ sSup { r : ℝ | ∃ t ≤ (1 : ℝ), r = ‖zTraj k t - Zη t‖ } := by
      refine le_csSup ⟨1, ?_⟩ ⟨0, by norm_num, by simp [zTraj, xiSeq, Zη]⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp [Zη]; rw [sub_zero]
      by_cases ht0 : t ≤ 0
      · simp only [zTraj, ht0, ↓reduceIte]
        have h1 := hξ_bd k t ht0; dsimp [η₀] at h1; rw [sub_zero] at h1
        exact h1.trans (div_le_one_of_le₀ (by linarith) hk_pos.le)
      · simp only [zTraj, ht0, ↓reduceIte, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
          abs_of_pos (lt_of_not_ge ht0)]; exact ht
    have hS1_vel : sSup { r : ℝ | ∃ t ∈ Ioo (0 : ℝ) 1,
        r = ‖deriv (zTraj k) t - deriv Zη t‖ } = 1 :=
      le_antisymm (csSup_le ⟨1, 1 / 2, ⟨by norm_num, by norm_num⟩,
          (hZ_diff_deriv k (1 / 2) ⟨by norm_num, by norm_num⟩).symm⟩
          fun r ⟨t, ht, hr⟩ ↦ hr ▸ (hZ_diff_deriv k t ⟨ht.1.le, ht.2.le⟩).le)
        (le_csSup ⟨1, fun r ⟨t, ht, hr⟩ ↦ hr ▸ (hZ_diff_deriv k t ⟨ht.1.le, ht.2.le⟩).le⟩
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
            (hZ_diff_deriv k (1 / 2) ⟨by norm_num, by norm_num⟩).symm⟩)
    have hxi0 : xiSeq k 0 - η₀ 0 = 0 := by simp [xiSeq, η₀]
    have hS0_nn : 0 ≤ sSup { r : ℝ | ∃ t ≤ (0 : ℝ), r = ‖xiSeq k t - η₀ t‖ } :=
      le_csSup ⟨1 / ((k : ℝ) + 1), fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hξ_bd k t ht⟩
        ⟨0, le_rfl, by rw [hxi0, norm_zero]⟩
    have hS0_le : sSup { r : ℝ | ∃ t ≤ (0 : ℝ), r = ‖xiSeq k t - η₀ t‖ } ≤ 1 / ((k : ℝ) + 1) :=
      csSup_le ⟨0, 0, le_rfl, by rw [hxi0, norm_zero]⟩ fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hξ_bd k t ht
    have hmul : L * sSup { r : ℝ | ∃ t ≤ (0 : ℝ), r = ‖xiSeq k t - η₀ t‖ } < 1 :=
      (mul_le_mul_of_nonneg_right (le_max_left L 1) hS0_nn).trans_lt
        ((mul_le_mul_of_nonneg_left hS0_le (zero_le_one.trans (le_max_right L 1))).trans_lt
          ((mul_lt_mul_of_pos_right (by linarith : max L 1 < (k : ℝ) + 1)
            (by positivity)).trans_eq (mul_one_div_cancel hk_pos.ne')))
    linarith [hL k]

end LipschZCounterexample

end Papers.arxiv_2112_12806
