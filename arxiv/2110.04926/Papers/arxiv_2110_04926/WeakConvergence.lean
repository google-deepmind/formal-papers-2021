module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Andre Milzarek, Junwen Qiu,
   "Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality",
   arXiv:2110.04926 (v1), https://arxiv.org/abs/2110.04926. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04926.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Approximate-Descent Framework and Weak Convergence of Random Reshuffling

General approximate-descent weak convergence engine from Section 4.1 (`(A)`--`(B)`) and weak
convergence analysis of Random Reshuffling (`RR`) and Incremental Gradient (`IG`) from Section 3.1
of Xiao Li, Andre Milzarek, and Junwen Qiu, *Convergence of Random Reshuffling Under The
Kurdyka-{\L}ojasiewicz Inequality* (`arXiv:2110.04926v4`).

## Main declarations

* `Papers.arxiv_2110_04926.auxTail`, `Papers.arxiv_2110_04926.auxTail_def`,
  `Papers.arxiv_2110_04926.auxTail_apply`: accumulated non-descent tail sum `u_t`.
* `Papers.arxiv_2110_04926.tendsto_obj_of_approx_descent`,
  `Papers.arxiv_2110_04926.tendsto_norm_gradient_zero_of_approx_descent`: general Section 4.1
  `(A)`--`(B)` objective-value convergence, weighted squared-gradient summability, vanishing
  gradient norms, and stationarity of all accumulation points.
* `Papers.arxiv_2110_04926.rrEpochInner_drift_sq_le`,
  `Papers.arxiv_2110_04926.rr_inner_drift_sq_le`,
  `Papers.arxiv_2110_04926.rrEpoch_descent_step`,
  `Papers.arxiv_2110_04926.rr_descent_recursion_at`,
  `Papers.arxiv_2110_04926.rr_descent_recursion`: inner drift bound and epoch descent
  recursion for Random Reshuffling.
* `Papers.arxiv_2110_04926.rrConstG`, `Papers.arxiv_2110_04926.rrConstG_def`,
  `Papers.arxiv_2110_04926.rrConstG_apply`, `Papers.arxiv_2110_04926.rr_approx_descent`,
  `Papers.arxiv_2110_04926.rr_norm_iter_sub_le`: uniform objective bound constant, approximate
  descent inequality, and linear step-length estimate for Random Reshuffling.
* `Papers.arxiv_2110_04926.rr_weak_convergence`,
  `Papers.arxiv_2110_04926.rr_weak_convergence_eventually`,
  `Papers.arxiv_2110_04926.ig_weak_convergence`,
  `Papers.arxiv_2110_04926.ig_weak_convergence_eventually`: weak convergence for Random
  Reshuffling and Incremental Gradient under diminishing step sizes.

## Source correspondence

From `shuffling_kl_v10.tex`:

* `\label{sec:framework}` (`(A)`--`(B)`), `\label{eq:descent}`: `auxTail`,
  `tendsto_obj_of_approx_descent`, `tendsto_norm_gradient_zero_of_approx_descent`.
* `\label{eq:v_t}`, `\label{lemma:descent}`: `rrEpochInner_drift_sq_le`, `rr_inner_drift_sq_le`,
  `rrEpoch_descent_step`, `rr_descent_recursion_at`, `rr_descent_recursion`.
* `\label{eq:G}`,
  `\label{eq:approximate descent}`: `rrConstG`, `finiteSumObj_rrIter_sub_le_rrConstG`,
  `rr_approx_descent`, `rr_norm_iter_sub_le`.
* `\label{Prop:convergence}`, `\label{eq:ass-step}`: `rr_weak_convergence`,
  `rr_weak_convergence_eventually`, `ig_weak_convergence`, `ig_weak_convergence_eventually`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2110_04926

/-! ### General Approximate-Descent Weak Convergence Engine -/

section ApproxDescentEngine

private lemma tendsto_tsum_add_zero {g : ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun T : ℕ ↦ ∑' j : ℕ, g (T + j)) atTop (𝓝 0) := by
  have hpart : Tendsto (fun T : ℕ ↦ ∑ j ∈ Finset.range T, g j) atTop (𝓝 (∑' j : ℕ, g j)) :=
    hg.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun T : ℕ ↦ (∑' j : ℕ, g j) - ∑ j ∈ Finset.range T, g j)
      atTop (𝓝 ((∑' j : ℕ, g j) - ∑' j : ℕ, g j)) := tendsto_const_nhds.sub hpart
  rw [sub_self] at hsub
  refine hsub.congr fun T ↦ ?_
  have hsplit := hg.sum_add_tsum_nat_add T
  have hcongr : (∑' j : ℕ, g (j + T)) = ∑' j : ℕ, g (T + j) :=
    tsum_congr fun j ↦ by rw [add_comm j T]
  linarith

/-- Tail sum `u_t = κ₃ * ∑' j, α (t + 1 + j) ^ q` accumulating the non-descent error terms from
index `t + 1` onward. -/
noncomputable def auxTail (κ₃ : ℝ) (q : ℕ) (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  κ₃ * ∑' j : ℕ, α (t + 1 + j) ^ q

/-- Defining formula for `auxTail`. -/
theorem auxTail_def (κ₃ : ℝ) (q : ℕ) (α : ℕ → ℝ) (t : ℕ) :
    auxTail κ₃ q α t = κ₃ * ∑' j : ℕ, α (t + 1 + j) ^ q := rfl

/-- Evaluation rule for `auxTail`. -/
@[simp, grind =]
theorem auxTail_apply (κ₃ : ℝ) (q : ℕ) (α : ℕ → ℝ) (t : ℕ) :
    auxTail κ₃ q α t = κ₃ * ∑' j : ℕ, α (t + 1 + j) ^ q := rfl

/-- Shifting a summable power tail forward from `t₀` to any `t ≥ t₀` preserves summability. -/
theorem summable_pow_add_of_le {q t₀ t : ℕ} {α : ℕ → ℝ}
    (hα_sum : Summable (fun j : ℕ ↦ α (t₀ + j) ^ q)) (ht : t₀ ≤ t) :
    Summable (fun j : ℕ ↦ α (t + j) ^ q) := by
  refine ((summable_nat_add_iff (t - t₀)).2 hα_sum).congr fun j ↦ ?_
  rw [show t₀ + (j + (t - t₀)) = t + j by omega]

/-- Nonnegativity of `auxTail κ₃ q α t` for `t ≥ t₀ - 1` when `0 ≤ κ₃` and `α` is positive from
`t₀` onward. -/
theorem auxTail_nonneg {q t₀ t : ℕ} {α : ℕ → ℝ} {κ₃ : ℝ}
    (ht₀ : 1 ≤ t₀) (hκ₃ : 0 ≤ κ₃) (hα_pos : ∀ s ≥ t₀, 0 < α s) (ht : t₀ - 1 ≤ t) :
    0 ≤ auxTail κ₃ q α t := by
  rw [auxTail_apply]
  exact mul_nonneg hκ₃ (tsum_nonneg fun j ↦ pow_nonneg (hα_pos (t + 1 + j) (by omega)).le q)

/-- One-step tail recurrence `auxTail κ₃ q α (t - 1) = κ₃ * α t ^ q + auxTail κ₃ q α t` for
`t ≥ t₀`. -/
theorem auxTail_sub_one_eq {q t₀ t : ℕ} {α : ℕ → ℝ} (κ₃ : ℝ)
    (ht₀ : 1 ≤ t₀) (hα_sum : Summable (fun j : ℕ ↦ α (t₀ + j) ^ q)) (ht : t₀ ≤ t) :
    auxTail κ₃ q α (t - 1) = κ₃ * α t ^ q + auxTail κ₃ q α t := by
  have hs : Summable (fun j : ℕ ↦ α (t + j) ^ q) := summable_pow_add_of_le hα_sum ht
  rw [auxTail_apply, auxTail_apply, show t - 1 + 1 = t by omega, hs.tsum_eq_zero_add]
  have htail : (∑' j : ℕ, α (t + (j + 1)) ^ q) = ∑' j : ℕ, α (t + 1 + j) ^ q :=
    tsum_congr fun j ↦ by rw [show t + (j + 1) = t + 1 + j by omega]
  rw [add_zero, htail, mul_add]

/-- The tail sequence `t ↦ auxTail κ₃ q α t` converges to `0` when the `q`-th power tail is
summable. -/
theorem tendsto_auxTail_zero {q t₀ : ℕ} {α : ℕ → ℝ} (κ₃ : ℝ)
    (hα_sum : Summable (fun j : ℕ ↦ α (t₀ + j) ^ q)) :
    Tendsto (auxTail κ₃ q α) atTop (𝓝 0) := by
  have htail := tendsto_tsum_add_zero hα_sum
  have hshift : Tendsto (fun t : ℕ ↦ t + 1 - t₀) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + t₀, fun t ht ↦ by omega⟩
  have hcomp := (htail.comp hshift).const_mul κ₃
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [Function.comp_apply, auxTail_apply]
  congr 1
  exact tsum_congr fun j ↦ by rw [show t₀ + (t + 1 - t₀ + j) = t + 1 + j by omega]

/-- Objective convergence, auxiliary monotonicity, and weighted squared-gradient summability from
the approximate-descent inequality. -/
theorem tendsto_obj_of_approx_descent {n q t₀ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {α : ℕ → ℝ} {κ₁ κ₂ κ₃ : ℝ}
    (ht₀ : 1 ≤ t₀) (hf_bdd : BddBelow (Set.range f))
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 ≤ κ₃)
    (hα_pos : ∀ t ≥ t₀, 0 < α t)
    (hα_sum : Summable (fun j : ℕ ↦ α (t₀ + j) ^ q))
    (hdesc : ∀ t ≥ t₀,
      f (x t) ≤ f (x (t - 1)) - κ₁ * α t * ‖gradient f (x (t - 1))‖ ^ 2 -
        (κ₂ / α t) * ‖x t - x (t - 1)‖ ^ 2 + κ₃ * α t ^ q) :
    (∀ t ≥ t₀,
      f (x t) + auxTail κ₃ q α t ≤
        f (x (t - 1)) + auxTail κ₃ q α (t - 1) - κ₁ * α t * ‖gradient f (x (t - 1))‖ ^ 2 -
          (κ₂ / α t) * ‖x t - x (t - 1)‖ ^ 2) ∧
    AntitoneOn (fun t ↦ f (x t) + auxTail κ₃ q α t) (Set.Ici (t₀ - 1)) ∧
    (∃ fStar : ℝ,
      Tendsto (fun t ↦ f (x t)) atTop (𝓝 fStar) ∧
      Tendsto (fun t ↦ f (x t) + auxTail κ₃ q α t) atTop (𝓝 fStar) ∧
      ∀ t ≥ t₀ - 1, fStar ≤ f (x t) + auxTail κ₃ q α t) ∧
    (0 < κ₁ → Summable (fun m : ℕ ↦ α (t₀ + m) * ‖gradient f (x (t₀ + m - 1))‖ ^ 2)) := by
  let g : ℕ → ℝ := fun t ↦ f (x t) + auxTail κ₃ q α t
  have hg_step : ∀ t ≥ t₀,
      g t ≤ g (t - 1) - κ₁ * α t * ‖gradient f (x (t - 1))‖ ^ 2 -
        (κ₂ / α t) * ‖x t - x (t - 1)‖ ^ 2 := by
    intro t ht
    have htail := auxTail_sub_one_eq κ₃ ht₀ hα_sum ht
    have hdt := hdesc t ht
    dsimp only [g]
    linarith
  have hg_succ : ∀ k : ℕ, g ((t₀ - 1) + (k + 1)) ≤ g ((t₀ - 1) + k) := by
    intro k
    have ht : t₀ ≤ (t₀ - 1) + (k + 1) := by omega
    have hst := hg_step ((t₀ - 1) + (k + 1)) ht
    rw [show (t₀ - 1) + (k + 1) - 1 = (t₀ - 1) + k by omega] at hst
    have hαt : 0 < α ((t₀ - 1) + (k + 1)) := hα_pos _ ht
    have ht1 : 0 ≤ κ₁ * α ((t₀ - 1) + (k + 1)) * ‖gradient f (x ((t₀ - 1) + k))‖ ^ 2 := by
      positivity
    have ht2 : 0 ≤ (κ₂ / α ((t₀ - 1) + (k + 1))) *
        ‖x ((t₀ - 1) + (k + 1)) - x ((t₀ - 1) + k)‖ ^ 2 := by positivity
    linarith
  have hg_shift_anti : Antitone (fun k : ℕ ↦ g ((t₀ - 1) + k)) :=
    antitone_nat_of_succ_le hg_succ
  have hg_anti : AntitoneOn g (Set.Ici (t₀ - 1)) := by
    intro a ha b hb hab
    have hle := hg_shift_anti (Nat.sub_le_sub_right hab (t₀ - 1))
    dsimp only at hle
    rwa [Nat.add_sub_cancel' ha, Nat.add_sub_cancel' hb] at hle
  obtain ⟨m, hm⟩ := hf_bdd
  have hm_le : ∀ y, m ≤ f y := fun y ↦ hm ⟨y, rfl⟩
  have hg_bdd : BddBelow (Set.range (fun k : ℕ ↦ g ((t₀ - 1) + k))) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hu : 0 ≤ auxTail κ₃ q α ((t₀ - 1) + k) :=
      auxTail_nonneg ht₀ hκ₃ hα_pos (Nat.le_add_right _ _)
    dsimp only [g]
    linarith [hm_le (x ((t₀ - 1) + k))]
  let fStar : ℝ := ⨅ k : ℕ, g ((t₀ - 1) + k)
  have hlim_shift : Tendsto (fun k : ℕ ↦ g ((t₀ - 1) + k)) atTop (𝓝 fStar) :=
    tendsto_atTop_ciInf hg_shift_anti hg_bdd
  have hlim_g : Tendsto g atTop (𝓝 fStar) := by
    rw [← tendsto_add_atTop_iff_nat (t₀ - 1)]
    exact hlim_shift.congr fun k ↦ by rw [add_comm]
  have hlim_f : Tendsto (fun t ↦ f (x t)) atTop (𝓝 fStar) := by
    have hsub := hlim_g.sub (tendsto_auxTail_zero κ₃ hα_sum)
    rw [sub_zero] at hsub
    exact hsub.congr fun t ↦ by dsimp only [g]; ring
  have hfStar_le : ∀ t ≥ t₀ - 1, fStar ≤ g t := fun t ht ↦ by
    have hci : fStar ≤ g ((t₀ - 1) + (t - (t₀ - 1))) := ciInf_le hg_bdd (t - (t₀ - 1))
    rwa [Nat.add_sub_cancel' ht] at hci
  refine ⟨hg_step, hg_anti, ⟨fStar, hlim_f, hlim_g, hfStar_le⟩, fun hκ₁_pos ↦ ?_⟩
  have hpart : ∀ M : ℕ,
      ∑ j ∈ Finset.range M, α (t₀ + j) * ‖gradient f (x (t₀ + j - 1))‖ ^ 2 ≤
        (g (t₀ - 1) - fStar) / κ₁ := by
    intro M
    have hle_sum :
        ∑ j ∈ Finset.range M, κ₁ * (α (t₀ + j) * ‖gradient f (x (t₀ + j - 1))‖ ^ 2) ≤
          ∑ j ∈ Finset.range M, (g ((t₀ - 1) + j) - g ((t₀ - 1) + (j + 1))) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have ht : t₀ ≤ t₀ + j := Nat.le_add_right _ _
      have hst := hg_step (t₀ + j) ht
      have hαt : 0 < α (t₀ + j) := hα_pos _ ht
      have ht2 : 0 ≤ (κ₂ / α (t₀ + j)) * ‖x (t₀ + j) - x (t₀ + j - 1)‖ ^ 2 := by positivity
      rw [show (t₀ - 1) + j = t₀ + j - 1 by omega, show (t₀ - 1) + (j + 1) = t₀ + j by omega]
      linarith
    have htele : ∑ j ∈ Finset.range M, (g ((t₀ - 1) + j) - g ((t₀ - 1) + (j + 1))) =
        g (t₀ - 1) - g ((t₀ - 1) + M) := by
      simpa using (Finset.sum_range_sub' (fun j : ℕ ↦ g ((t₀ - 1) + j)) M)
    have hbound : g (t₀ - 1) - g ((t₀ - 1) + M) ≤ g (t₀ - 1) - fStar :=
      sub_le_sub_left (hfStar_le _ (Nat.le_add_right _ _)) _
    rw [← Finset.mul_sum] at hle_sum
    exact (le_div_iff₀' hκ₁_pos).2 (hle_sum.trans (htele ▸ hbound))
  exact summable_of_sum_range_le
    (fun j ↦ mul_nonneg (hα_pos _ (Nat.le_add_right _ _)).le (sq_nonneg _)) hpart

/-- If `gradient f` is `L`-Lipschitz and `‖gradient f (x t)‖ → 0`, then every accumulation point
of `x` is a critical point of `f`. -/
theorem accumPointSet_subset_critSet_of_tendsto_norm_gradient_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : 0 ≤ L)
    (hLip : ∀ y z : EuclideanSpace ℝ (Fin n), ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hgrad : Tendsto (fun t ↦ ‖gradient f (x t)‖) atTop (𝓝 0)) :
    accumPointSet x ⊆ critSet f := by
  intro xBar hxBar
  rw [mem_accumPointSet_iff] at hxBar
  obtain ⟨φ, hφ, hlim⟩ := hxBar
  have hcont : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun y z ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hLip y z).continuous
  have hlim_norm : Tendsto (fun m ↦ ‖gradient f (x (φ m))‖) atTop (𝓝 ‖gradient f xBar‖) :=
    (hcont.norm.tendsto xBar).comp hlim
  have hnorm0 : ‖gradient f xBar‖ = 0 :=
    tendsto_nhds_unique hlim_norm (hgrad.comp hφ.tendsto_atTop)
  rw [mem_critSet_iff]
  exact norm_eq_zero.1 hnorm0

/-- General weak convergence under approximate descent: with `L`-Lipschitz gradient,
non-summable diminishing step sizes, and a linear step-length bound, the gradient norms converge
to `0` and all accumulation points are critical points of `f`. -/
theorem tendsto_norm_gradient_zero_of_approx_descent {n q t₀ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {α : ℕ → ℝ} {κ₁ κ₂ κ₃ L : ℝ}
    (ht₀ : 1 ≤ t₀) (hf_bdd : BddBelow (Set.range f))
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 ≤ κ₃) (hL : 0 ≤ L)
    (hLip : ∀ y z : EuclideanSpace ℝ (Fin n), ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hα_pos : ∀ t ≥ t₀, 0 < α t)
    (hα_div : ¬ Summable (fun m : ℕ ↦ α (t₀ + m)))
    (hα_sum : Summable (fun j : ℕ ↦ α (t₀ + j) ^ q))
    (hdesc : ∀ t ≥ t₀,
      f (x t) ≤ f (x (t - 1)) - κ₁ * α t * ‖gradient f (x (t - 1))‖ ^ 2 -
        (κ₂ / α t) * ‖x t - x (t - 1)‖ ^ 2 + κ₃ * α t ^ q)
    (hstep : ∃ cStep ≥ 0, ∀ t ≥ t₀, ‖x t - x (t - 1)‖ ≤ cStep * α t) :
    Tendsto (fun t ↦ ‖gradient f (x t)‖) atTop (𝓝 0) ∧ accumPointSet x ⊆ critSet f := by
  have hgrad : Tendsto (fun t ↦ ‖gradient f (x t)‖) atTop (𝓝 0) := by
    have hsum_raw : Summable (fun m : ℕ ↦ α (t₀ + m) * ‖gradient f (x (t₀ + m - 1))‖ ^ 2) :=
      (tendsto_obj_of_approx_descent ht₀ hf_bdd hκ₁.le hκ₂ hκ₃ hα_pos hα_sum hdesc).2.2.2 hκ₁
    obtain ⟨cStep, -, hcStep⟩ := hstep
    let k₀ : ℕ := t₀ - 1
    let a : ℕ → ℝ := fun m ↦ α (k₀ + 1 + m)
    let y : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ x (k₀ + m)
    have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ hα_pos (k₀ + 1 + m) (by omega)
    have ha_div : ¬ Summable a := fun hs ↦
      hα_div (hs.congr fun m ↦ by dsimp only [a, k₀]; rw [show t₀ - 1 + 1 + m = t₀ + m by omega])
    have hsum_ay : Summable (fun m : ℕ ↦ a m * ‖gradient f (y m)‖ ^ 2) := by
      refine hsum_raw.congr fun m ↦ ?_
      dsimp only [a, y, k₀]
      rw [show t₀ - 1 + 1 + m = t₀ + m by omega, show t₀ - 1 + m = t₀ + m - 1 by omega]
    have hy_step : ∀ m : ℕ, ‖y (m + 1) - y m‖ ≤ cStep * a m := fun m ↦ by
      dsimp only [y, a, k₀]
      rw [show t₀ - 1 + (m + 1) = t₀ + m by omega, show t₀ - 1 + m = t₀ + m - 1 by omega,
        show t₀ - 1 + 1 + m = t₀ + m by omega]
      exact hcStep (t₀ + m) (Nat.le_add_right _ _)
    have hfreq_lt : ∀ ε > 0, ∀ M : ℕ, ∃ ℓ ≥ M, ‖gradient f (y ℓ)‖ < ε := by
      intro ε hε M
      by_contra hnot
      push Not at hnot
      have hle_sum : Summable (fun m : ℕ ↦ ε ^ 2 * a (m + M)) := by
        refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg _) (ha_pos _).le)
          (fun m ↦ ?_) ((summable_nat_add_iff M).2 hsum_ay)
        have hsq : ε ^ 2 ≤ ‖gradient f (y (m + M))‖ ^ 2 := by
          nlinarith [hnot (m + M) (Nat.le_add_left _ _)]
        rw [mul_comm (ε ^ 2)]
        exact mul_le_mul_of_nonneg_left hsq (ha_pos _).le
      have ha_shift : Summable (fun m : ℕ ↦ a (m + M)) := by
        refine (Summable.mul_left (ε ^ 2)⁻¹ hle_sum).congr fun m ↦ ?_
        rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hε 2).ne', one_mul]
      exact ha_div ((summable_nat_add_iff M).1 ha_shift)
    have hlim_y : Tendsto (fun m ↦ ‖gradient f (y m)‖) atTop (𝓝 0) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨δ, hδ, hfreq⟩ := hnot
      let ε : ℝ := δ / 2
      have hε : 0 < ε := half_pos hδ
      let L' : ℝ := max L 1
      let C : ℝ := max cStep 1
      have hL' : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hLip' : ∀ u v : EuclideanSpace ℝ (Fin n),
          ‖gradient f u - gradient f v‖ ≤ L' * ‖u - v‖ := fun u v ↦
        (hLip u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hy_step' : ∀ m : ℕ, ‖y (m + 1) - y m‖ ≤ C * a m := fun m ↦
        (hy_step m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha_pos m).le)
      have htail_zero := tendsto_tsum_add_zero hsum_ay
      have hbound_pos : 0 < ε ^ 3 / (2 * L' * C) := by positivity
      obtain ⟨T, hT⟩ := ((tendsto_order.1 htail_zero).2 _ hbound_pos).exists
      obtain ⟨k, hkT, hk_ge⟩ := hfreq T
      have hk2ε : 2 * ε ≤ ‖gradient f (y k)‖ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk_ge
        dsimp only [ε]; linarith
      classical
      have hex_lt : ∃ ℓ : ℕ, k < ℓ ∧ ‖gradient f (y ℓ)‖ < ε := by
        obtain ⟨ℓ, hℓ1, hℓ2⟩ := hfreq_lt ε hε (k + 1)
        exact ⟨ℓ, by omega, hℓ2⟩
      let ℓ : ℕ := Nat.find hex_lt
      have hℓ_spec : k < ℓ ∧ ‖gradient f (y ℓ)‖ < ε := Nat.find_spec hex_lt
      have hIco_ge : ∀ m ∈ Finset.Ico k ℓ, ε ≤ ‖gradient f (y m)‖ := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        rcases eq_or_lt_of_le hm.1 with rfl | hkm
        · linarith
        · by_contra hlt
          push Not at hlt
          exact Nat.find_min hex_lt hm.2 ⟨hkm, hlt⟩
      have htele : y ℓ - y k = ∑ m ∈ Finset.Ico k ℓ, (y (m + 1) - y m) := by
        have hadd : ∀ d : ℕ, y (k + d) - y k =
            ∑ m ∈ Finset.Ico k (k + d), (y (m + 1) - y m) := fun d ↦ by
          induction d with
          | zero => simp
          | succ d ih =>
            rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k d), ← ih]
            abel
        simpa [Nat.add_sub_cancel' hℓ_spec.1.le] using hadd (ℓ - k)
      have hdy_le : ‖y ℓ - y k‖ ≤ C * ∑ m ∈ Finset.Ico k ℓ, a m := by
        rw [htele]
        calc ‖∑ m ∈ Finset.Ico k ℓ, (y (m + 1) - y m)‖
            ≤ ∑ m ∈ Finset.Ico k ℓ, ‖y (m + 1) - y m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Ico k ℓ, C * a m := Finset.sum_le_sum fun m _ ↦ hy_step' m
          _ = C * ∑ m ∈ Finset.Ico k ℓ, a m := (Finset.mul_sum _ _ _).symm
      have hsum_a_le : ε ^ 2 * ∑ m ∈ Finset.Ico k ℓ, a m ≤
          ∑ m ∈ Finset.Ico k ℓ, a m * ‖gradient f (y m)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hsq : ε ^ 2 ≤ ‖gradient f (y m)‖ ^ 2 := by nlinarith [hIco_ge m hm]
        rw [mul_comm (ε ^ 2)]
        exact mul_le_mul_of_nonneg_left hsq (ha_pos m).le
      have hsum_tail_le : ∑ m ∈ Finset.Ico k ℓ, a m * ‖gradient f (y m)‖ ^ 2 ≤
          ∑' j : ℕ, a (T + j) * ‖gradient f (y (T + j))‖ ^ 2 := by
        have hshift :
            ∑ m ∈ Finset.Ico k ℓ, a m * ‖gradient f (y m)‖ ^ 2 =
              ∑ j ∈ Finset.Ico (k - T) (ℓ - T), a (T + j) * ‖gradient f (y (T + j))‖ ^ 2 := by
          have hadd := (Finset.sum_Ico_add (fun m ↦ a m * ‖gradient f (y m)‖ ^ 2)
            (k - T) (ℓ - T) T).symm
          rw [Nat.sub_add_cancel hkT, Nat.sub_add_cancel (hkT.trans hℓ_spec.1.le)] at hadd
          exact hadd
        rw [hshift]
        exact ((summable_nat_add_iff T).2 hsum_ay).congr (fun j ↦ by rw [add_comm j T])
          |>.sum_le_tsum _ (fun j _ ↦ mul_nonneg (ha_pos _).le (sq_nonneg _))
      have hlow : ε ≤ L' * ‖y ℓ - y k‖ := by
        have hrev : ‖gradient f (y k)‖ - ‖gradient f (y ℓ)‖ ≤
            ‖gradient f (y k) - gradient f (y ℓ)‖ := norm_sub_norm_le _ _
        have hlip_kl : ‖gradient f (y k) - gradient f (y ℓ)‖ ≤ L' * ‖y ℓ - y k‖ := by
          rw [norm_sub_rev (y ℓ) (y k)]
          exact hLip' (y k) (y ℓ)
        linarith [hℓ_spec.2]
      have hupp : L' * ‖y ℓ - y k‖ < ε / 2 := by
        have hsum_a_lt : ∑ m ∈ Finset.Ico k ℓ, a m < ε / (2 * L' * C) := by
          have h1 : ε ^ 2 * ∑ m ∈ Finset.Ico k ℓ, a m < ε ^ 3 / (2 * L' * C) :=
            hsum_a_le.trans_lt (hsum_tail_le.trans_lt hT)
          have h2 : ∑ m ∈ Finset.Ico k ℓ, a m < (ε ^ 3 / (2 * L' * C)) / ε ^ 2 :=
            (lt_div_iff₀' (pow_pos hε 2)).2 h1
          have heq : (ε ^ 3 / (2 * L' * C)) / ε ^ 2 = ε / (2 * L' * C) := by
            field_simp [hε.ne', hL'.ne', hC.ne']
          linarith
        calc L' * ‖y ℓ - y k‖
            ≤ L' * (C * ∑ m ∈ Finset.Ico k ℓ, a m) := mul_le_mul_of_nonneg_left hdy_le hL'.le
          _ = (L' * C) * ∑ m ∈ Finset.Ico k ℓ, a m := by ring
          _ < (L' * C) * (ε / (2 * L' * C)) := mul_lt_mul_of_pos_left hsum_a_lt (mul_pos hL' hC)
          _ = ε / 2 := by field_simp [hL'.ne', hC.ne']
      linarith
    rw [← tendsto_add_atTop_iff_nat k₀]
    exact hlim_y.congr fun m ↦ by dsimp only [y]; rw [add_comm m k₀]
  exact ⟨hgrad, accumPointSet_subset_critSet_of_tendsto_norm_gradient_zero hL hLip hgrad⟩

end ApproxDescentEngine

/-! ### Random Reshuffling Descent Recursions and Weak Convergence -/

section RandomReshufflingWeak

private lemma two_mul_sum_fin_val_le {N : ℕ} :
    2 * ∑ i : Fin N, (i.val : ℝ) ≤ (N : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ))]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.cast_succ]
    nlinarith

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [h1, sq_nonneg (‖a‖ - ‖b‖)]

private lemma card_filter_lt_val {N : ℕ} (i : Fin N) :
    (Finset.univ.filter (fun j : Fin N ↦ j.val < i.val)).card = i.val := by
  have heq : Finset.univ.filter (fun j : Fin N ↦ j.val < i.val) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rfl
  rw [heq, Fin.card_Iio]

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i ∈ s, ‖v i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact h1.trans h2

private lemma sum_perm_comp_sub_fMin {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (hN : 0 < N) (fMin : ℝ) (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin N, (fComp x (σ j) - fMin) = (N : ℝ) * (finiteSumObj fComp x - fMin) := by
  rw [sum_perm_comp σ (fun k ↦ fComp x k - fMin), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, finiteSumObj_apply]
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  field_simp

private lemma step_size_helpers {L : ℝ} {N : ℕ} {α : ℝ}
    (hL : 0 < L) (hN : 0 < N)
    (hα : α ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ)))) :
    0 < α ∧ 2 * L ^ 2 * (N : ℝ) ^ 2 * α ^ 2 ≤ 1 ∧ L * (N : ℝ) * α < 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hden : 0 < Real.sqrt 2 * L * (N : ℝ) := by positivity
  have hmul : α * (Real.sqrt 2 * L * (N : ℝ)) ≤ 1 := (le_div_iff₀ hden).1 hα.2
  have hsq : (α * (Real.sqrt 2 * L * (N : ℝ))) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hα.1.le hden.le) hmul 2
  have hsq2 : 2 * L ^ 2 * (N : ℝ) ^ 2 * α ^ 2 = (α * (Real.sqrt 2 * L * (N : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hlt1 : L * (N : ℝ) * α < 1 := by
    have h1 : Real.sqrt 2 * (L * (N : ℝ) * α) ≤ 1 := by linarith
    nlinarith [mul_pos (mul_pos hL hNpos) hα.1]
  exact ⟨hα.1, by linarith, hlt1⟩

/-- Single-epoch inner-iterate drift bound for Random Reshuffling:
`∑ i : Fin N, ‖xPrev - rrEpochInner fComp α σ xPrev i.val‖ ^ 2 ≤ 4 * L * N ^ 3 * α ^ 2 *
(finiteSumObj fComp xPrev - fMin)`. -/
theorem rrEpochInner_drift_sq_le {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin α : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n))
    (hα : α ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ)))) :
    ∑ i : Fin N, ‖xPrev - rrEpochInner fComp α σ xPrev i.val‖ ^ 2 ≤
      4 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin) := by
  obtain ⟨hα_pos, hsq_le, _⟩ := step_size_helpers hA1.L_pos hN hα
  let z : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ rrEpochInner fComp α σ xPrev i.val
  let g : Fin N → EuclideanSpace ℝ (Fin n) := fun j ↦ gradient (fun w ↦ fComp w (σ j)) (z j)
  let g₀ : Fin N → EuclideanSpace ℝ (Fin n) := fun j ↦ gradient (fun w ↦ fComp w (σ j)) xPrev
  let V : ℝ := ∑ i : Fin N, ‖xPrev - z i‖ ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hobj_nonneg : 0 ≤ finiteSumObj fComp xPrev - fMin := by
    have hsum_nonneg : 0 ≤ (N : ℝ) * (finiteSumObj fComp xPrev - fMin) := by
      rw [← sum_perm_comp_sub_fMin fComp hN fMin σ xPrev]
      exact Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hfMin xPrev (σ j))
    exact nonneg_of_mul_nonneg_right hsum_nonneg (Nat.cast_pos.2 hN)
  have hgrad_diff : ∑ j : Fin N, ‖g j - g₀ j‖ ^ 2 ≤ L ^ 2 * V := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlip := hA1.lipschitz_comp (σ j) (z j) xPrev
    rw [norm_sub_rev (z j) xPrev] at hlip
    have hsq : ‖g j - g₀ j‖ ^ 2 ≤ (L * ‖xPrev - z j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    linarith [show (L * ‖xPrev - z j‖) ^ 2 = L ^ 2 * ‖xPrev - z j‖ ^ 2 by ring]
  have hgrad0_sum : ∑ j : Fin N, ‖g₀ j‖ ^ 2 ≤
      2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin) := by
    calc ∑ j : Fin N, ‖g₀ j‖ ^ 2
        ≤ ∑ j : Fin N, 2 * L * (fComp xPrev (σ j) - fMin) :=
          Finset.sum_le_sum fun j _ ↦ hA1.norm_gradient_comp_sq_le hfMin (σ j) xPrev
      _ = 2 * L * ∑ j : Fin N, (fComp xPrev (σ j) - fMin) := (Finset.mul_sum _ _ _).symm
      _ = 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin) := by
          rw [sum_perm_comp_sub_fMin fComp hN fMin σ xPrev]; ring
  have hterm : ∀ i : Fin N, ‖xPrev - z i‖ ^ 2 ≤ 2 * α ^ 2 * (i.val : ℝ) *
      (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) := by
    intro i
    let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.val < i.val)
    have hdiff : xPrev - z i = α • ∑ j ∈ S, g j := by
      have hsub := rrEpochInner_sub_xPrev fComp α σ xPrev i.isLt.le
      simpa [z, S, g, neg_sub, neg_smul] using congrArg Neg.neg hsub
    have hsplit : ∑ j ∈ S, g j = (∑ j ∈ S, (g j - g₀ j)) + ∑ j ∈ S, g₀ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    have hcs1 := norm_sum_sq_le_card_mul_sum_norm_sq S (fun j ↦ g j - g₀ j)
    have hcs2 := norm_sum_sq_le_card_mul_sum_norm_sq S g₀
    have hsub1 : ∑ j ∈ S, ‖g j - g₀ j‖ ^ 2 ≤ ∑ j : Fin N, ‖g j - g₀ j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hsub2 : ∑ j ∈ S, ‖g₀ j‖ ^ 2 ≤ ∑ j : Fin N, ‖g₀ j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hcard : (S.card : ℝ) = (i.val : ℝ) := by rw [card_filter_lt_val i]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow, hsplit]
    have hcombine : ‖(∑ j ∈ S, (g j - g₀ j)) + ∑ j ∈ S, g₀ j‖ ^ 2 ≤
        2 * (i.val : ℝ) * (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) := by
      calc ‖(∑ j ∈ S, (g j - g₀ j)) + ∑ j ∈ S, g₀ j‖ ^ 2
          ≤ 2 * (‖∑ j ∈ S, (g j - g₀ j)‖ ^ 2 + ‖∑ j ∈ S, g₀ j‖ ^ 2) :=
            norm_add_sq_le_two_mul _ _
        _ ≤ 2 * ((S.card : ℝ) * ∑ j ∈ S, ‖g j - g₀ j‖ ^ 2 + (S.card : ℝ) * ∑ j ∈ S, ‖g₀ j‖ ^ 2) :=
            by gcongr
        _ = 2 * (i.val : ℝ) * (∑ j ∈ S, ‖g j - g₀ j‖ ^ 2 + ∑ j ∈ S, ‖g₀ j‖ ^ 2) := by
            rw [hcard]; ring
        _ ≤ 2 * (i.val : ℝ) * (∑ j : Fin N, ‖g j - g₀ j‖ ^ 2 + ∑ j : Fin N, ‖g₀ j‖ ^ 2) := by
            gcongr
        _ ≤ 2 * (i.val : ℝ) * (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) :=
            by gcongr
    calc α ^ 2 * ‖(∑ j ∈ S, (g j - g₀ j)) + ∑ j ∈ S, g₀ j‖ ^ 2
        ≤ α ^ 2 * (2 * (i.val : ℝ) *
            (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin))) :=
          mul_le_mul_of_nonneg_left hcombine (sq_nonneg α)
      _ = 2 * α ^ 2 * (i.val : ℝ) *
            (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) := by ring
  have hsum_V : V ≤ L ^ 2 * (N : ℝ) ^ 2 * α ^ 2 * V +
      2 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin) := by
    have hrhs_nonneg :
        0 ≤ L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin) := by
      have hL0 : 0 ≤ L := hA1.L_pos.le
      positivity
    calc V = ∑ i : Fin N, ‖xPrev - z i‖ ^ 2 := rfl
      _ ≤ ∑ i : Fin N, 2 * α ^ 2 * (i.val : ℝ) *
            (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = α ^ 2 * (2 * ∑ i : Fin N, (i.val : ℝ)) *
            (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ α ^ 2 * (N : ℝ) ^ 2 *
            (L ^ 2 * V + 2 * L * (N : ℝ) * (finiteSumObj fComp xPrev - fMin)) := by
          gcongr
          exact two_mul_sum_fin_val_le
      _ = L ^ 2 * (N : ℝ) ^ 2 * α ^ 2 * V +
            2 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin) := by ring
  nlinarith

/-- Outer-indexed inner-iterate drift bound for Random Reshuffling at epoch `t ≥ 1`. -/
theorem rr_inner_drift_sq_le {n N t : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα : α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ)))) :
    ∑ i : Fin N, ‖rrIter fComp x₀ α σ (t - 1) - rrInner fComp x₀ α σ t i.val‖ ^ 2 ≤
      4 * L * (N : ℝ) ^ 3 * α t ^ 2 *
        (finiteSumObj fComp (rrIter fComp x₀ α σ (t - 1)) - fMin) := by
  simpa only [rrInner_def] using
    rrEpochInner_drift_sq_le hN hA1 hfMin (σ t) (rrIter fComp x₀ α σ (t - 1)) hα

/-- Single-epoch descent recursion for `rrEpoch fComp α σ xPrev`. -/
theorem rrEpoch_descent_step {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin α : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (σ : Equiv.Perm (Fin N)) (xPrev : EuclideanSpace ℝ (Fin n))
    (hα : α ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ)))) :
    finiteSumObj fComp (rrEpoch fComp α σ xPrev) - fMin ≤
      (1 + 2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3) * (finiteSumObj fComp xPrev - fMin) -
        ((N : ℝ) * α / 2) * ‖gradient (finiteSumObj fComp) xPrev‖ ^ 2 -
        ((1 - L * (N : ℝ) * α) / (2 * (N : ℝ) * α)) *
          ‖rrEpoch fComp α σ xPrev - xPrev‖ ^ 2 := by
  obtain ⟨hα_pos, _, _⟩ := step_size_helpers hA1.L_pos hN hα
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let xNext := rrEpoch fComp α σ xPrev
  let z : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ rrEpochInner fComp α σ xPrev i.val
  let g : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ gradient (fun w ↦ fComp w (σ i)) (z i)
  let g₀ : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ gradient (fun w ↦ fComp w (σ i)) xPrev
  let gAvg : EuclideanSpace ℝ (Fin n) := (1 / (N : ℝ)) • ∑ i : Fin N, g i
  let g₀Avg : EuclideanSpace ℝ (Fin n) := gradient (finiteSumObj fComp) xPrev
  have hg₀Avg_eq : g₀Avg = (1 / (N : ℝ)) • ∑ i : Fin N, g₀ i := by
    rw [show g₀Avg = gradient (finiteSumObj fComp) xPrev from rfl, hA1.gradient_finiteSumObj xPrev]
    congr 1
    exact (sum_perm_comp σ fun i ↦ gradient (fun w ↦ fComp w i) xPrev).symm
  have hdiff : xNext - xPrev = -((N : ℝ) * α) • gAvg := by
    have hsub := rrEpoch_sub_xPrev fComp α σ xPrev
    change xNext - xPrev = -α • ∑ i : Fin N, g i at hsub
    rw [hsub]
    dsimp only [gAvg]
    rw [neg_smul, neg_smul, smul_smul, show ((N : ℝ) * α) * (1 / (N : ℝ)) = α by field_simp]
  have hnorm_sq : ‖xNext - xPrev‖ ^ 2 = (N : ℝ) ^ 2 * α ^ 2 * ‖gAvg‖ ^ 2 := by
    rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg (mul_pos hNpos hα_pos).le, mul_pow]
    ring
  have hgAvg_sq : ((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 =
      (1 / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 := by
    rw [hnorm_sq]
    field_simp [hNpos.ne', hα_pos.ne']
  have hinner : ⟪g₀Avg, xNext - xPrev⟫ =
      -((N : ℝ) * α / 2) * ‖g₀Avg‖ ^ 2 - ((N : ℝ) * α / 2) * ‖gAvg‖ ^ 2 +
        ((N : ℝ) * α / 2) * ‖g₀Avg - gAvg‖ ^ 2 := by
    rw [hdiff, real_inner_smul_right, norm_sub_sq_real]
    ring
  have hdiff_grad_sq : ‖g₀Avg - gAvg‖ ^ 2 ≤
      (L ^ 2 / (N : ℝ)) * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2 := by
    rw [hg₀Avg_eq]
    dsimp only [gAvg]
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.2 hNpos.le), mul_pow]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ (fun i : Fin N ↦ g₀ i - g i)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have h3 : ∑ i : Fin N, ‖g₀ i - g i‖ ^ 2 ≤ L ^ 2 * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : ‖g₀ i - g i‖ ^ 2 ≤ (L * ‖xPrev - z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hA1.lipschitz_comp (σ i) xPrev (z i)) 2
      linarith [show (L * ‖xPrev - z i‖) ^ 2 = L ^ 2 * ‖xPrev - z i‖ ^ 2 by ring]
    have h13 : ‖∑ i : Fin N, (g₀ i - g i)‖ ^ 2 ≤
        (N : ℝ) * (L ^ 2 * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left h3 hNpos.le)
    calc (1 / (N : ℝ)) ^ 2 * ‖∑ i : Fin N, (g₀ i - g i)‖ ^ 2
        ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * (L ^ 2 * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h13 (sq_nonneg _)
      _ = (L ^ 2 / (N : ℝ)) * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2 := by
          field_simp [hNpos.ne']
  have herr_le : ((N : ℝ) * α / 2) * ‖g₀Avg - gAvg‖ ^ 2 ≤
      2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3 * (finiteSumObj fComp xPrev - fMin) := by
    have hV := rrEpochInner_drift_sq_le hN hA1 hfMin σ xPrev hα
    calc ((N : ℝ) * α / 2) * ‖g₀Avg - gAvg‖ ^ 2
        ≤ ((N : ℝ) * α / 2) * ((L ^ 2 / (N : ℝ)) * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_grad_sq (by positivity)
      _ = (L ^ 2 * α / 2) * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2 := by field_simp [hNpos.ne']
      _ ≤ (L ^ 2 * α / 2) * (4 * L * (N : ℝ) ^ 3 * α ^ 2 * (finiteSumObj fComp xPrev - fMin)) :=
          mul_le_mul_of_nonneg_left hV (by positivity)
      _ = 2 * L ^ 3 * (N : ℝ) ^ 3 * α ^ 3 * (finiteSumObj fComp xPrev - fMin) := by ring
  have hdesc := hA1.descent_finiteSumObj hN xPrev xNext
  rw [norm_sub_rev xPrev xNext] at hdesc
  change finiteSumObj fComp xNext ≤
    finiteSumObj fComp xPrev + ⟪g₀Avg, xNext - xPrev⟫ + L / 2 * ‖xNext - xPrev‖ ^ 2 at hdesc
  have hcoef : -(1 / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 + L / 2 * ‖xNext - xPrev‖ ^ 2 =
      -((1 - L * (N : ℝ) * α) / (2 * (N : ℝ) * α)) * ‖xNext - xPrev‖ ^ 2 := by
    field_simp [hNpos.ne', hα_pos.ne']; ring
  linarith

/-- Single-step descent recursion for `rrIter` at any `t ≥ 1` where
`α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * N))`. -/
theorem rr_descent_recursion_at {n N t : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (ht : 1 ≤ t) (hα : α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ)))) :
    finiteSumObj fComp (rrIter fComp x₀ α σ t) - fMin ≤
      (1 + 2 * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3) *
        (finiteSumObj fComp (rrIter fComp x₀ α σ (t - 1)) - fMin) -
        ((N : ℝ) * α t / 2) *
          ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) *
          ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ^ 2 := by
  have heq : rrIter fComp x₀ α σ t =
      rrEpoch fComp (α t) (σ t) (rrIter fComp x₀ α σ (t - 1)) := by
    cases t with
    | zero => omega
    | succ k => simp [rrIter_succ]
  rw [heq]
  exact rrEpoch_descent_step hN hA1 hfMin (σ t) (rrIter fComp x₀ α σ (t - 1)) hα

/-- Epochwise descent recursion for Random Reshuffling when `α t ∈ (0, 1 / (√2 L N)]` for all
`t ≥ 1`. -/
theorem rr_descent_recursion {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ)))) :
    ∀ t ≥ 1,
      finiteSumObj fComp (rrIter fComp x₀ α σ t) - fMin ≤
        (1 + 2 * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3) *
          (finiteSumObj fComp (rrIter fComp x₀ α σ (t - 1)) - fMin) -
          ((N : ℝ) * α t / 2) *
            ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ (t - 1))‖ ^ 2 -
          ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) *
            ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ^ 2 :=
  fun t ht ↦ rr_descent_recursion_at hN hA1 hfMin x₀ α σ ht (hα_mem t ht)

/-- Uniform objective-gap constant for Random Reshuffling. -/
noncomputable def rrConstG {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fMin L : ℝ) (α : ℕ → ℝ) : ℝ :=
  (finiteSumObj fComp x₀ - fMin) *
    Real.exp (∑' j : ℕ, 2 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3)

/-- Defining formula for `rrConstG`. -/
theorem rrConstG_def {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fMin L : ℝ) (α : ℕ → ℝ) :
    rrConstG fComp x₀ fMin L α =
      (finiteSumObj fComp x₀ - fMin) *
        Real.exp (∑' j : ℕ, 2 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) := rfl

/-- Evaluation rule for `rrConstG`. -/
@[simp, grind =]
theorem rrConstG_apply {n N : ℕ}
    (fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (fMin L : ℝ) (α : ℕ → ℝ) :
    rrConstG fComp x₀ fMin L α =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, fComp x₀ i - fMin) *
        Real.exp (∑' j : ℕ, 2 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3) := by
  rw [rrConstG_def, finiteSumObj_apply, one_div]

/-- When `fMin` is a common lower bound of all components and `0 < N`, `0 ≤ rrConstG`. -/
theorem rrConstG_nonneg {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {fMin L : ℝ}
    (hN : 0 < N) (hfMin : ∀ x i, fMin ≤ fComp x i)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) :
    0 ≤ rrConstG fComp x₀ fMin L α := by
  rw [rrConstG_def]
  have hsub : 0 ≤ finiteSumObj fComp x₀ - fMin := by
    have hsum : 0 ≤ (N : ℝ) * (finiteSumObj fComp x₀ - fMin) := by
      rw [← sum_perm_comp_sub_fMin fComp hN fMin (Equiv.refl (Fin N)) x₀]
      exact Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hfMin x₀ j)
    exact nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.2 hN)
  exact mul_nonneg hsub (Real.exp_pos _).le

/-- When `fMin < finiteSumObj fComp x₀`, `0 < rrConstG`. -/
theorem rrConstG_pos {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {fMin L : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hfMin_lt : fMin < finiteSumObj fComp x₀)
    (α : ℕ → ℝ) :
    0 < rrConstG fComp x₀ fMin L α := by
  rw [rrConstG_def]
  exact mul_pos (sub_pos.2 hfMin_lt) (Real.exp_pos _)

/-- Uniform objective-value bound: for every `t : ℕ`,
`finiteSumObj fComp (rrIter fComp x₀ α σ t) - fMin ≤ rrConstG fComp x₀ fMin L α`. -/
theorem finiteSumObj_rrIter_sub_le_rrConstG {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    ∀ t : ℕ, finiteSumObj fComp (rrIter fComp x₀ α σ t) - fMin ≤
      rrConstG fComp x₀ fMin L α := by
  let c : ℕ → ℝ := fun j ↦ 2 * L ^ 3 * (N : ℝ) ^ 3 * α (j + 1) ^ 3
  let d : ℕ → ℝ := fun t ↦ finiteSumObj fComp (rrIter fComp x₀ α σ t) - fMin
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hd_nonneg : ∀ t : ℕ, 0 ≤ d t := fun t ↦ by
    have hsum : 0 ≤ (N : ℝ) * d t := by
      rw [← sum_perm_comp_sub_fMin fComp hN fMin (Equiv.refl (Fin N)) (rrIter fComp x₀ α σ t)]
      exact Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hfMin _ j)
    exact nonneg_of_mul_nonneg_right hsum hNpos
  have hc_nonneg : ∀ j : ℕ, 0 ≤ c j := fun j ↦ by
    have hαj : 0 < α (j + 1) := (hα_mem (j + 1) (by omega)).1
    have hL : 0 < L := hA1.L_pos
    positivity
  have hc_sum : Summable c := by
    simpa [c] using Summable.mul_left (2 * L ^ 3 * (N : ℝ) ^ 3) hα_cube
  have hd_succ : ∀ k : ℕ, d (k + 1) ≤ (1 + c k) * d k := fun k ↦ by
    have ht : 1 ≤ k + 1 := by omega
    obtain ⟨hα_pos, _, hlt1⟩ := step_size_helpers hA1.L_pos hN (hα_mem (k + 1) ht)
    have hrec := rr_descent_recursion_at hN hA1 hfMin x₀ α σ ht (hα_mem (k + 1) ht)
    rw [Nat.add_sub_cancel] at hrec
    have hg_nonneg : 0 ≤ ((N : ℝ) * α (k + 1) / 2) *
        ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ k)‖ ^ 2 := by positivity
    have hx_nonneg : 0 ≤ ((1 - L * (N : ℝ) * α (k + 1)) / (2 * (N : ℝ) * α (k + 1))) *
        ‖rrIter fComp x₀ α σ (k + 1) - rrIter fComp x₀ α σ k‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hlt1.le) (by positivity)) (sq_nonneg _)
    dsimp only [d, c]
    linarith
  have hd_range : ∀ t : ℕ, d t ≤ d 0 * Real.exp (∑ j ∈ Finset.range t, c j) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : d (t + 1) ≤ (1 + c t) * d t := hd_succ t
      have hexp1 : 1 + c t ≤ Real.exp (c t) := by linarith [Real.add_one_le_exp (c t)]
      have h2 : (1 + c t) * d t ≤ Real.exp (c t) * d t :=
        mul_le_mul_of_nonneg_right hexp1 (hd_nonneg t)
      have h3 : Real.exp (c t) * d t ≤
          Real.exp (c t) * (d 0 * Real.exp (∑ j ∈ Finset.range t, c j)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      calc d (t + 1)
          ≤ Real.exp (c t) * (d 0 * Real.exp (∑ j ∈ Finset.range t, c j)) := h1.trans (h2.trans h3)
        _ = d 0 * (Real.exp (∑ j ∈ Finset.range t, c j) * Real.exp (c t)) := by ring
        _ = d 0 * Real.exp (∑ j ∈ Finset.range (t + 1), c j) := by
            rw [← Real.exp_add, Finset.sum_range_succ]
  intro t
  have hsum_le : ∑ j ∈ Finset.range t, c j ≤ ∑' j : ℕ, c j :=
    hc_sum.sum_le_tsum (Finset.range t) (fun j _ ↦ hc_nonneg j)
  have hexp_le : Real.exp (∑ j ∈ Finset.range t, c j) ≤ Real.exp (∑' j : ℕ, c j) :=
    Real.exp_le_exp.2 hsum_le
  simpa only [d, c, rrConstG_def, rrIter_zero] using
    (hd_range t).trans (mul_le_mul_of_nonneg_left hexp_le (hd_nonneg 0))

/-- Uniform objective-gap bound and approximate-descent inequality for Random Reshuffling. -/
theorem rr_approx_descent {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∀ t : ℕ, finiteSumObj fComp (rrIter fComp x₀ α σ t) - fMin ≤
      rrConstG fComp x₀ fMin L α) ∧
    (∀ t ≥ 1,
      finiteSumObj fComp (rrIter fComp x₀ α σ t) ≤
        finiteSumObj fComp (rrIter fComp x₀ α σ (t - 1)) -
          ((N : ℝ) * α t / 2) *
            ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ (t - 1))‖ ^ 2 -
          ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) *
            ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ^ 2 +
          2 * rrConstG fComp x₀ fMin L α * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3) := by
  have hbound := finiteSumObj_rrIter_sub_le_rrConstG hN hA1 hfMin x₀ α σ hα_mem hα_cube
  refine ⟨hbound, fun t ht ↦ ?_⟩
  have hrec := rr_descent_recursion_at hN hA1 hfMin x₀ α σ ht (hα_mem t ht)
  have hαt : 0 < α t := (hα_mem t ht).1
  have hL : 0 < L := hA1.L_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hgap : (finiteSumObj fComp (rrIter fComp x₀ α σ (t - 1)) - fMin) *
      (2 * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3) ≤
      rrConstG fComp x₀ fMin L α * (2 * L ^ 3 * (N : ℝ) ^ 3 * α t ^ 3) :=
    mul_le_mul_of_nonneg_right (hbound (t - 1)) (by positivity)
  linarith

/-- Linear epoch step-length bound for Random Reshuffling:
`‖x^t - x^{t-1}‖ ≤ 2 * (√2 + 1) * α t * N * √(L * G)`. -/
theorem rr_norm_iter_sub_le {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L fMin : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hfMin : ∀ x i, fMin ≤ fComp x i)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    ∀ t ≥ 1,
      ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ≤
        2 * (Real.sqrt 2 + 1) * α t * (N : ℝ) *
          Real.sqrt (L * rrConstG fComp x₀ fMin L α) := by
  have hbound := finiteSumObj_rrIter_sub_le_rrConstG hN hA1 hfMin x₀ α σ hα_mem hα_cube
  let G : ℝ := rrConstG fComp x₀ fMin L α
  have hG_nonneg : 0 ≤ G := rrConstG_nonneg hN hfMin x₀ α
  have hL : 0 < L := hA1.L_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  intro t ht
  obtain ⟨hα_pos, _, _⟩ := step_size_helpers hL hN (hα_mem t ht)
  let xPrev := rrIter fComp x₀ α σ (t - 1)
  let xNext := rrIter fComp x₀ α σ t
  let z : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ rrInner fComp x₀ α σ t i.val
  let g : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ gradient (fun w ↦ fComp w (σ t i)) (z i)
  let g₀ : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ gradient (fun w ↦ fComp w (σ t i)) xPrev
  have heq_epoch : xNext = rrEpoch fComp (α t) (σ t) xPrev := by
    cases t with | zero => omega | succ k => simp [xNext, xPrev, rrIter_succ]
  have hsub_eq : xNext - xPrev = -α t • ∑ i : Fin N, g i := by
    rw [heq_epoch]
    simpa only [z, g, rrInner_def, xPrev] using rrEpoch_sub_xPrev fComp (α t) (σ t) xPrev
  have hsplit : ∑ i : Fin N, g i = (∑ i : Fin N, (g i - g₀ i)) + ∑ i : Fin N, g₀ i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by abel
  have hsum1 : ∑ i : Fin N, ‖g i - g₀ i‖ ≤ L * ∑ i : Fin N, ‖xPrev - z i‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlip := hA1.lipschitz_comp (σ t i) (z i) xPrev
    rwa [norm_sub_rev (z i) xPrev] at hlip
  have hcs_fin : ∀ v : Fin N → ℝ, (∑ i : Fin N, v i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, v i ^ 2 :=
    fun v ↦ by simpa [sq, Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := v)
  have hsum_z : ∑ i : Fin N, ‖xPrev - z i‖ ≤
      2 * (N : ℝ) ^ 2 * α t * Real.sqrt (L * G) := by
    have hV : ∑ i : Fin N, ‖xPrev - z i‖ ^ 2 ≤ 4 * L * (N : ℝ) ^ 3 * α t ^ 2 * G :=
      (rr_inner_drift_sq_le hN hA1 hfMin x₀ α σ (hα_mem t ht)).trans
        (mul_le_mul_of_nonneg_left (hbound (t - 1)) (by positivity))
    have hsq : (∑ i : Fin N, ‖xPrev - z i‖) ^ 2 ≤
        (2 * (N : ℝ) ^ 2 * α t * Real.sqrt (L * G)) ^ 2 := by
      calc (∑ i : Fin N, ‖xPrev - z i‖) ^ 2
          ≤ (N : ℝ) * ∑ i : Fin N, ‖xPrev - z i‖ ^ 2 := hcs_fin _
        _ ≤ (N : ℝ) * (4 * L * (N : ℝ) ^ 3 * α t ^ 2 * G) := mul_le_mul_of_nonneg_left hV hNpos.le
        _ = 4 * (N : ℝ) ^ 4 * α t ^ 2 * (L * G) := by ring
        _ = (2 * (N : ℝ) ^ 2 * α t * Real.sqrt (L * G)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hL.le hG_nonneg)]; ring
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).1 hsq
  have hsum2 : ∑ i : Fin N, ‖g₀ i‖ ≤ Real.sqrt 2 * (N : ℝ) * Real.sqrt (L * G) := by
    have hg0_sq : ∑ i : Fin N, ‖g₀ i‖ ^ 2 ≤ 2 * L * (N : ℝ) * G := by
      calc ∑ i : Fin N, ‖g₀ i‖ ^ 2
          ≤ ∑ i : Fin N, 2 * L * (fComp xPrev (σ t i) - fMin) :=
            Finset.sum_le_sum fun i _ ↦ hA1.norm_gradient_comp_sq_le hfMin (σ t i) xPrev
        _ = (2 * L * (N : ℝ)) * (finiteSumObj fComp xPrev - fMin) := by
            rw [← Finset.mul_sum, sum_perm_comp_sub_fMin fComp hN fMin (σ t) xPrev]; ring
        _ ≤ (2 * L * (N : ℝ)) * G := mul_le_mul_of_nonneg_left (hbound (t - 1)) (by positivity)
        _ = 2 * L * (N : ℝ) * G := by ring
    have hsq : (∑ i : Fin N, ‖g₀ i‖) ^ 2 ≤ (Real.sqrt 2 * (N : ℝ) * Real.sqrt (L * G)) ^ 2 := by
      calc (∑ i : Fin N, ‖g₀ i‖) ^ 2
          ≤ (N : ℝ) * ∑ i : Fin N, ‖g₀ i‖ ^ 2 := hcs_fin _
        _ ≤ (N : ℝ) * (2 * L * (N : ℝ) * G) := mul_le_mul_of_nonneg_left hg0_sq hNpos.le
        _ = 2 * (N : ℝ) ^ 2 * (L * G) := by ring
        _ = (Real.sqrt 2 * (N : ℝ) * Real.sqrt (L * G)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (mul_nonneg hL.le hG_nonneg)]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).1 hsq
  have hLNa : L * (N : ℝ) * α t ≤ 1 / Real.sqrt 2 := by
    have h1 : α t * (Real.sqrt 2 * L * (N : ℝ)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * L * (N : ℝ))).1 (hα_mem t ht).2
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 2)]; linarith
  have hpart1 : α t * (L * ∑ i : Fin N, ‖xPrev - z i‖) ≤
      Real.sqrt 2 * α t * (N : ℝ) * Real.sqrt (L * G) := by
    have hsq2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      rw [mul_one_div, div_eq_iff (Real.sqrt_ne_zero'.2 (by norm_num)),
        Real.mul_self_sqrt (by norm_num)]
    calc α t * (L * ∑ i : Fin N, ‖xPrev - z i‖)
        ≤ α t * (L * (2 * (N : ℝ) ^ 2 * α t * Real.sqrt (L * G))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_z hL.le) hα_pos.le
      _ = 2 * (L * (N : ℝ) * α t) * (α t * (N : ℝ) * Real.sqrt (L * G)) := by ring
      _ ≤ 2 * (1 / Real.sqrt 2) * (α t * (N : ℝ) * Real.sqrt (L * G)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLNa (by norm_num)) (by positivity)
      _ = Real.sqrt 2 * α t * (N : ℝ) * Real.sqrt (L * G) := by
          rw [mul_assoc (2 : ℝ) (1 / Real.sqrt 2), ← mul_assoc (2 : ℝ), hsq2]; ring
  have hpart2 : α t * ∑ i : Fin N, ‖g₀ i‖ ≤ Real.sqrt 2 * α t * (N : ℝ) * Real.sqrt (L * G) :=
    (mul_le_mul_of_nonneg_left hsum2 hα_pos.le).trans_eq (by ring)
  have hnorm_sum : ‖∑ i : Fin N, g i‖ ≤ L * ∑ i : Fin N, ‖xPrev - z i‖ + ∑ i : Fin N, ‖g₀ i‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans hsum1) (norm_sum_le _ _))
  change ‖xNext - xPrev‖ ≤ 2 * (Real.sqrt 2 + 1) * α t * (N : ℝ) * Real.sqrt (L * G)
  rw [hsub_eq, norm_smul, norm_neg, Real.norm_of_nonneg hα_pos.le]
  calc α t * ‖∑ i : Fin N, g i‖
      ≤ α t * (L * ∑ i : Fin N, ‖xPrev - z i‖ + ∑ i : Fin N, ‖g₀ i‖) :=
        mul_le_mul_of_nonneg_left hnorm_sum hα_pos.le
    _ = α t * (L * ∑ i : Fin N, ‖xPrev - z i‖) + α t * ∑ i : Fin N, ‖g₀ i‖ := by ring
    _ ≤ Real.sqrt 2 * α t * (N : ℝ) * Real.sqrt (L * G) +
          Real.sqrt 2 * α t * (N : ℝ) * Real.sqrt (L * G) := add_le_add hpart1 hpart2
    _ = 2 * Real.sqrt 2 * α t * (N : ℝ) * Real.sqrt (L * G) := by ring
    _ ≤ 2 * (Real.sqrt 2 + 1) * α t * (N : ℝ) * Real.sqrt (L * G) := by
        have hsqrt_nonneg : 0 ≤ α t * (N : ℝ) * Real.sqrt (L * G) := by positivity
        nlinarith

/-- Weak convergence of Random Reshuffling under componentwise `L`-smoothness and diminishing
step sizes. -/
theorem rr_weak_convergence {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∃ fStar : ℝ, Tendsto (fun t ↦ finiteSumObj fComp (rrIter fComp x₀ α σ t)) atTop (𝓝 fStar)) ∧
      Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ t)‖) atTop (𝓝 0) ∧
      accumPointSet (rrIter fComp x₀ α σ) ⊆ critSet (finiteSumObj fComp) := by
  obtain ⟨fMin, hfMin, _⟩ := hA1.exists_common_lower_bound hN x₀
  let G := rrConstG fComp x₀ fMin L α
  have hG_nonneg : 0 ≤ G := rrConstG_nonneg hN hfMin x₀ α
  have hL : 0 < L := hA1.L_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hκ₁ : 0 < (N : ℝ) / 2 := half_pos hNpos
  have hκ₃ : 0 ≤ 2 * G * L ^ 3 * (N : ℝ) ^ 3 := by positivity
  have hα_pos : ∀ t ≥ 1, 0 < α t := fun t ht ↦ (hα_mem t ht).1
  have hα_div' : ¬ Summable (fun m : ℕ ↦ α (1 + m)) := fun hs ↦
    hα_div (hs.congr fun m ↦ by rw [add_comm])
  have hα_cube' : Summable (fun j : ℕ ↦ α (1 + j) ^ 3) :=
    hα_cube.congr fun j ↦ by rw [add_comm]
  have hdesc_rr := (rr_approx_descent hN hA1 hfMin x₀ α σ hα_mem hα_cube).2
  have hdesc : ∀ t ≥ 1,
      finiteSumObj fComp (rrIter fComp x₀ α σ t) ≤
        finiteSumObj fComp (rrIter fComp x₀ α σ (t - 1)) -
          ((N : ℝ) / 2) * α t *
            ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ (t - 1))‖ ^ 2 -
          ((0 : ℝ) / α t) * ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ^ 2 +
          (2 * G * L ^ 3 * (N : ℝ) ^ 3) * α t ^ 3 := fun t ht ↦ by
    obtain ⟨hαt, _, hlt1⟩ := step_size_helpers hL hN (hα_mem t ht)
    have hstep_nonneg : 0 ≤ ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) *
        ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hlt1.le) (by positivity)) (sq_nonneg _)
    have hr := hdesc_rr t ht
    rw [zero_div, zero_mul, sub_zero]
    dsimp only [G]
    linarith
  have hstep : ∃ cStep ≥ 0, ∀ t ≥ 1,
      ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ≤ cStep * α t :=
    ⟨2 * (Real.sqrt 2 + 1) * (N : ℝ) * Real.sqrt (L * G), by positivity, fun t ht ↦
      (rr_norm_iter_sub_le hN hA1 hfMin x₀ α σ hα_mem hα_cube t ht).trans_eq (by ring)⟩
  obtain ⟨_, _, ⟨fStar, hlim_f, _, _⟩, _⟩ :=
    tendsto_obj_of_approx_descent (q := 3) (t₀ := 1) le_rfl (hA1.bddBelow_finiteSumObj hN)
      hκ₁.le le_rfl hκ₃ hα_pos hα_cube' hdesc
  obtain ⟨hgrad, hcrit⟩ :=
    tendsto_norm_gradient_zero_of_approx_descent (q := 3) (t₀ := 1) le_rfl
      (hA1.bddBelow_finiteSumObj hN) hκ₁ le_rfl hκ₃ hL.le (hA1.lipschitz_finiteSumObj hN)
      hα_pos hα_div' hα_cube' hdesc hstep
  exact ⟨⟨fStar, hlim_f⟩, hgrad, hcrit⟩

/-- Eventual-step-size weak convergence of Random Reshuffling when `α t` enters
`(0, 1 / (√2 L N)]` for all `t ≥ t₁` from some threshold `t₁ ≥ 1`. -/
theorem rr_weak_convergence_eventually {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∃ t₁ ≥ 1, ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∃ fStar : ℝ, Tendsto (fun t ↦ finiteSumObj fComp (rrIter fComp x₀ α σ t)) atTop (𝓝 fStar)) ∧
      Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ t)‖) atTop (𝓝 0) ∧
      accumPointSet (rrIter fComp x₀ α σ) ⊆ critSet (finiteSumObj fComp) := by
  obtain ⟨t₁, ht₁, hmem⟩ := hα_mem
  let k : ℕ := t₁ - 1
  let x₀' : EuclideanSpace ℝ (Fin n) := rrIter fComp x₀ α σ k
  let α' : ℕ → ℝ := fun m ↦ α (k + m)
  let σ' : ℕ → Equiv.Perm (Fin N) := fun m ↦ σ (k + m)
  have hmem' : ∀ t ≥ 1, α' t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))) := fun t ht ↦
    hmem (k + t) (by omega)
  have hdiv' : ¬ Summable (fun t : ℕ ↦ α' (t + 1)) := by
    intro hs
    exact hα_div ((summable_nat_add_iff k).1 (hs.congr fun t ↦ by
      dsimp only [α']; rw [show k + (t + 1) = t + k + 1 by omega]))
  have hcube' : Summable (fun t : ℕ ↦ α' (t + 1) ^ 3) :=
    ((summable_nat_add_iff k).2 hα_cube).congr fun t ↦ by
      dsimp only [α']; rw [show t + k + 1 = k + (t + 1) by omega]
  obtain ⟨⟨fStar, hlim_f'⟩, hgrad', hcrit'⟩ :=
    rr_weak_convergence hN hA1 x₀' α' σ' hmem' hdiv' hcube'
  have heq_iter : ∀ s : ℕ, rrIter fComp x₀' α' σ' s = rrIter fComp x₀ α σ (s + k) := fun s ↦ by
    rw [add_comm s k, rrIter_add]
  have hlim_f : Tendsto (fun t ↦ finiteSumObj fComp (rrIter fComp x₀ α σ t)) atTop (𝓝 fStar) := by
    rw [← tendsto_add_atTop_iff_nat k]
    exact hlim_f'.congr fun s ↦ congrArg (finiteSumObj fComp) (heq_iter s)
  have hgrad : Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ t)‖)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat k]
    exact hgrad'.congr fun s ↦ congrArg (fun z ↦ ‖gradient (finiteSumObj fComp) z‖) (heq_iter s)
  have hcrit : accumPointSet (rrIter fComp x₀ α σ) ⊆ critSet (finiteSumObj fComp) := by
    rw [← accumPointSet_shift (rrIter fComp x₀ α σ) k]
    have heq_fn : (fun s ↦ rrIter fComp x₀ α σ (s + k)) = rrIter fComp x₀' α' σ' :=
      funext fun s ↦ (heq_iter s).symm
    rwa [heq_fn]
  exact ⟨⟨fStar, hlim_f⟩, hgrad, hcrit⟩

/-- Weak convergence of Incremental Gradient (`IG`) under componentwise `L`-smoothness and
diminishing step sizes. -/
theorem ig_weak_convergence {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∃ fStar : ℝ, Tendsto (fun t ↦ finiteSumObj fComp (igIter fComp x₀ α t)) atTop (𝓝 fStar)) ∧
      Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (igIter fComp x₀ α t)‖) atTop (𝓝 0) ∧
      accumPointSet (igIter fComp x₀ α) ⊆ critSet (finiteSumObj fComp) := by
  simpa only [igIter_def] using
    rr_weak_convergence hN hA1 x₀ α (fun _ ↦ Equiv.refl (Fin N)) hα_mem hα_div hα_cube

/-- Eventual-step-size weak convergence of Incremental Gradient (`IG`). -/
theorem ig_weak_convergence_eventually {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (hα_mem : ∃ t₁ ≥ 1, ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3)) :
    (∃ fStar : ℝ, Tendsto (fun t ↦ finiteSumObj fComp (igIter fComp x₀ α t)) atTop (𝓝 fStar)) ∧
      Tendsto (fun t ↦ ‖gradient (finiteSumObj fComp) (igIter fComp x₀ α t)‖) atTop (𝓝 0) ∧
      accumPointSet (igIter fComp x₀ α) ⊆ critSet (finiteSumObj fComp) := by
  simpa only [igIter_def] using
    rr_weak_convergence_eventually hN hA1 x₀ α (fun _ ↦ Equiv.refl (Fin N))
      hα_mem hα_div hα_cube

end RandomReshufflingWeak

end Papers.arxiv_2110_04926

end
