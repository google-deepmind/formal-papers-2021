module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Lyapunov Inequalities for Synchronous and Delayed Gradient Descent

One-step Lyapunov inequalities, synchronous convergence rates, and constant-delay asynchronous
gradient descent recurrences for `x (k + 1) = x k - γ • g (x (k - τ))` on arbitrary real inner
product spaces, covering both strongly convex `L`-smooth objectives and convex `L`-smooth
objectives.

## Main declarations

* `Papers.arxiv_2109_04522.IsDelayedGradIter`, `Papers.arxiv_2109_04522.delayedGradIter`,
  `Papers.arxiv_2109_04522.delayedGradError`: specification, constructive recursion, and
  perturbation term for constant-delay gradient descent.
* `Papers.arxiv_2109_04522.gradStep_stronglyConvex_sq_le`,
  `Papers.arxiv_2109_04522.gradStep_stronglyConvex_rate`,
  `Papers.arxiv_2109_04522.gradStep_convex_sq_le`,
  `Papers.arxiv_2109_04522.gradStep_convex_sum_le`: one-step Lyapunov inequalities and
  multi-step convergence bounds for synchronous gradient descent (`τ = 0`) on strongly convex
  and convex `L`-smooth objectives.
* `Papers.arxiv_2109_04522.norm_delayedGradIter_sub_sq`: exact algebraic decomposition of
  `‖x (k + 1) - xStar‖ ^ 2` into the synchronous gradient step error and `delayedGradError`.
* `Papers.arxiv_2109_04522.delayedGradError_le`,
  `Papers.arxiv_2109_04522.delayedGrad_stronglyConvex_recurrence`: delay perturbation bound and
  delayed Lyapunov recurrence in the strongly convex `L`-smooth setting.
* `Papers.arxiv_2109_04522.delayedGrad_inner_ge`,
  `Papers.arxiv_2109_04522.delayedGrad_convex_recurrence`: delayed inner-product lower bound and
  delayed Lyapunov recurrence in the convex `L`-smooth setting.
* `Papers.arxiv_2109_04522.delayedGrad_quadratic_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with `f x = (1 / 2) * ‖x‖ ^ 2`, `τ = 2`, `γ = 1 / 2`, and a nonzero
  initial point.

## Source correspondence

From `PIAG1.tex` (`arXiv:2109.04522v2`, Section
`` and Appendix ``):

* `` and Section 2 synchronous strongly convex rate (`PIAG1.tex`,
  lines 159–180): `Papers.arxiv_2109_04522.gradStep_stronglyConvex_sq_le`,
  `Papers.arxiv_2109_04522.gradStep_stronglyConvex_rate`.
* `` and Section 2 synchronous convex telescoping sum (`PIAG1.tex`,
  lines 186–201): `Papers.arxiv_2109_04522.gradStep_convex_sq_le`,
  `Papers.arxiv_2109_04522.gradStep_convex_sum_le`.
* ``: `Papers.arxiv_2109_04522.IsDelayedGradIter`,
  `Papers.arxiv_2109_04522.delayedGradIter`.
* ``: `Papers.arxiv_2109_04522.delayedGradError`.
* Exact squared-norm expansion underlying ``:
  `Papers.arxiv_2109_04522.norm_delayedGradIter_sub_sq`.
* Lemma A.1 (``) and ``:
  `Papers.arxiv_2109_04522.delayedGradError_le`.
* `` (combining `` and
  ``):
  `Papers.arxiv_2109_04522.delayedGrad_stronglyConvex_recurrence`.
* Lemma A.2 (``):
  `Papers.arxiv_2109_04522.delayedGrad_inner_ge`.
* `` (via `` and Lemma A.2):
  `Papers.arxiv_2109_04522.delayedGrad_convex_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

open Set
open scoped InnerProductSpace

private lemma sum_Ico_sub_eq_sub {E : Type*} [AddCommGroup E] {a b : ℕ} (hab : a ≤ b)
    (x : ℕ → E) : ∑ l ∈ Finset.Ico a b, (x (l + 1) - x l) = x b - x a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    rw [Finset.sum_Ico_succ_top hle, ih]
    abel

section DelayedIter

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Delayed gradient descent iteration -/

/-- Predicate asserting that `x : ℕ → E` follows constant-delay gradient descent with gradient
oracle `g`, step size `γ`, and delay `τ`: `x (k + 1) = x k - γ • g (x (k - τ))` for all `k`. -/
def IsDelayedGradIter (g : E → E) (γ : ℝ) (τ : ℕ) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, x (k + 1) = x k - γ • g (x (k - τ))

/-- Defining condition for `IsDelayedGradIter`. -/
theorem isDelayedGradIter_def (g : E → E) (γ : ℝ) (τ : ℕ) (x : ℕ → E) :
    IsDelayedGradIter g γ τ x = (∀ k : ℕ, x (k + 1) = x k - γ • g (x (k - τ))) := rfl

/-- Characterization of `IsDelayedGradIter`. -/
@[simp, grind =]
theorem isDelayedGradIter_iff {g : E → E} {γ : ℝ} {τ : ℕ} {x : ℕ → E} :
    IsDelayedGradIter g γ τ x ↔ ∀ k : ℕ, x (k + 1) = x k - γ • g (x (k - τ)) := Iff.rfl

/-- Constructive sequence generated by constant-delay gradient descent starting from `x₀`, with
gradient oracle `g`, step size `γ`, and constant delay `τ`. -/
def delayedGradIter (g : E → E) (γ : ℝ) (τ : ℕ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => delayedGradIter g γ τ x₀ k - γ • g (delayedGradIter g γ τ x₀ (k - τ))
termination_by n => n
decreasing_by all_goals omega

/-- Initial iterate of `delayedGradIter`. -/
@[simp, grind =]
theorem delayedGradIter_zero (g : E → E) (γ : ℝ) (τ : ℕ) (x₀ : E) :
    delayedGradIter g γ τ x₀ 0 = x₀ := by
  rw [delayedGradIter]

/-- Recursive step of `delayedGradIter`. -/
@[simp, grind =]
theorem delayedGradIter_succ (g : E → E) (γ : ℝ) (τ : ℕ) (x₀ : E) (k : ℕ) :
    delayedGradIter g γ τ x₀ (k + 1) =
      delayedGradIter g γ τ x₀ k - γ • g (delayedGradIter g γ τ x₀ (k - τ)) := by
  rw [delayedGradIter]

/-- The constructively defined sequence `delayedGradIter` satisfies `IsDelayedGradIter`. -/
theorem isDelayedGradIter_delayedGradIter (g : E → E) (γ : ℝ) (τ : ℕ) (x₀ : E) :
    IsDelayedGradIter g γ τ (delayedGradIter g γ τ x₀) :=
  delayedGradIter_succ g γ τ x₀

private lemma sub_delayed_eq_neg_sum {g : E → E} {γ : ℝ} {τ : ℕ} {x : ℕ → E}
    (hiter : IsDelayedGradIter g γ τ x) (k : ℕ) :
    x k - x (k - τ) = -(∑ l ∈ Finset.Ico (k - τ) k, γ • g (x (l - τ))) := by
  rw [← sum_Ico_sub_eq_sub (Nat.sub_le k τ) x, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hiter l]
  abel

end DelayedIter

section DelayedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Delay perturbation term -/

/-- Perturbation term measuring the discrepancy between the delayed gradient step and the
synchronous gradient step at iteration `k` relative to `xStar`. -/
def delayedGradError (g : E → E) (γ : ℝ) (τ : ℕ) (x : ℕ → E) (xStar : E) (k : ℕ) : ℝ :=
  2 * γ * ⟪g (x k) - g (x (k - τ)), x k - γ • g (x k) - xStar⟫_ℝ +
    γ ^ 2 * ‖g (x k) - g (x (k - τ))‖ ^ 2

/-- Defining formula for `delayedGradError`. -/
theorem delayedGradError_def (g : E → E) (γ : ℝ) (τ : ℕ) (x : ℕ → E) (xStar : E) (k : ℕ) :
    delayedGradError g γ τ x xStar k =
      2 * γ * ⟪g (x k) - g (x (k - τ)), x k - γ • g (x k) - xStar⟫_ℝ +
        γ ^ 2 * ‖g (x k) - g (x (k - τ))‖ ^ 2 := rfl

/-- Exact decomposition of `‖x (k + 1) - xStar‖ ^ 2` for a delayed gradient iterate into the
synchronous gradient step error plus `delayedGradError`. -/
theorem norm_delayedGradIter_sub_sq {g : E → E} {γ : ℝ} {τ : ℕ} {x : ℕ → E}
    (hiter : IsDelayedGradIter g γ τ x) (xStar : E) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ 2 =
      ‖x k - γ • g (x k) - xStar‖ ^ 2 + delayedGradError g γ τ x xStar k := by
  have hsplit :
      x (k + 1) - xStar =
        (x k - γ • g (x k) - xStar) + γ • (g (x k) - g (x (k - τ))) := by
    rw [hiter k, smul_sub]
    abel
  rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm, delayedGradError_def]
  ring

/-! ### Private delay-window helpers -/

private lemma card_Ico_sub_le (k τ : ℕ) : (Finset.Ico (k - τ) k).card ≤ τ := by
  rw [Nat.card_Ico]
  omega

private lemma sub_mem_Icc_of_mem_Ico {k τ l : ℕ} (hl : l ∈ Finset.Ico (k - τ) k) :
    l - τ ∈ Finset.Icc (k - 2 * τ) k := by
  simp only [Finset.mem_Ico, Finset.mem_Icc] at hl ⊢
  omega

/-! ### Synchronous gradient descent inequalities -/

/-- One-step squared-distance inequality for synchronous gradient descent on a `μ`-strongly convex,
`L`-smooth objective with global minimizer `xStar` and step size `γ ≥ 0`. -/
theorem gradStep_stronglyConvex_sq_le {μ L γ : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f Set.univ xStar)
    (hγ : 0 ≤ γ) (x : E) :
    ‖x - γ • g x - xStar‖ ^ 2 ≤
      (1 - 2 * γ * μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 -
        γ * (2 / (μ + L) - γ) * ‖g x‖ ^ 2 := by
  have hg0 : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ hL hf hsmooth
    x xStar
  rw [hg0, sub_zero] at hnest
  have hstep : x - γ • g x - xStar = (x - xStar) - γ • g x := by abel
  have hexp :
      ‖x - γ • g x - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * γ * ⟪g x, x - xStar⟫_ℝ + γ ^ 2 * ‖g x‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
      real_inner_smul_right, real_inner_comm]
    ring
  have hmul :
      2 * γ * (μ * L / (μ + L) * ‖x - xStar‖ ^ 2 + 1 / (μ + L) * ‖g x‖ ^ 2) ≤
        2 * γ * ⟪g x, x - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hnest (by linarith)
  rw [hexp]
  have halg :
      ‖x - xStar‖ ^ 2 -
          2 * γ * (μ * L / (μ + L) * ‖x - xStar‖ ^ 2 + 1 / (μ + L) * ‖g x‖ ^ 2) +
          γ ^ 2 * ‖g x‖ ^ 2 =
        (1 - 2 * γ * μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 -
          γ * (2 / (μ + L) - γ) * ‖g x‖ ^ 2 := by
    ring
  linarith

/-- Linear convergence rate for synchronous gradient descent (`τ = 0`) on a `μ`-strongly convex,
`L`-smooth objective with global minimizer `xStar` and step size `0 ≤ γ ≤ 2 / (μ + L)`. -/
theorem gradStep_stronglyConvex_rate {μ L γ : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E} {xStar : E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f Set.univ xStar)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ + L)) (hiter : IsDelayedGradIter g γ 0 x) (k : ℕ) :
    ‖x k - xStar‖ ^ 2 ≤ (1 - 2 * γ * μ * L / (μ + L)) ^ k * ‖x 0 - xStar‖ ^ 2 := by
  set q : ℝ := 1 - 2 * γ * μ * L / (μ + L)
  have hsum_pos : 0 < μ + L := add_pos hμ hL
  have hγ_sum : γ * (μ + L) ≤ 2 := (le_div_iff₀ hsum_pos).1 hγ
  have hq_nonneg : 0 ≤ q := by
    have hmul : (2 * γ * μ * L) * (μ + L) ≤ (μ + L) * (μ + L) := by
      have h1 : (γ * (μ + L)) * (2 * μ * L) ≤ 2 * (2 * μ * L) :=
        mul_le_mul_of_nonneg_right hγ_sum (by positivity)
      have h2 : 0 ≤ (μ - L) ^ 2 := sq_nonneg (μ - L)
      nlinarith
    have hle : 2 * γ * μ * L / (μ + L) ≤ 1 :=
      (div_le_one hsum_pos).2 (le_of_mul_le_mul_right hmul hsum_pos)
    dsimp only [q]
    linarith
  induction k with
  | zero => simp
  | succ n ih =>
    have hxn : x (n + 1) = x n - γ • g (x n) := by
      simpa using hiter n
    have hstep := gradStep_stronglyConvex_sq_le hμ hL hf hsmooth hmin hγ0 (x n)
    have hdrop : 0 ≤ γ * (2 / (μ + L) - γ) * ‖g (x n)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hγ)) (sq_nonneg _)
    have hone : ‖x (n + 1) - xStar‖ ^ 2 ≤ q * ‖x n - xStar‖ ^ 2 := by
      rw [hxn]
      dsimp only [q]
      linarith
    calc
      ‖x (n + 1) - xStar‖ ^ 2
          ≤ q * ‖x n - xStar‖ ^ 2 := hone
      _ ≤ q * (q ^ n * ‖x 0 - xStar‖ ^ 2) := mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = q ^ (n + 1) * ‖x 0 - xStar‖ ^ 2 := by rw [← mul_assoc, ← pow_succ']

/-- One-step Lyapunov inequality for synchronous gradient descent on a convex, `L`-smooth
objective with global minimizer `xStar` and step size `γ ≥ 0`. -/
theorem gradStep_convex_sq_le {L γ : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ xStar) (hγ : 0 ≤ γ) (x : E) :
    2 * γ * (f x - f xStar) + ‖x - γ • g x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - γ * (1 / L - γ) * ‖g x‖ ^ 2 := by
  have hg0 : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq x xStar
  rw [hg0, zero_sub, norm_neg, show xStar - x = -(x - xStar) by abel, inner_neg_right] at hbreg
  have hinner : f x - f xStar + 1 / (2 * L) * ‖g x‖ ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ := by linarith
  have hstep : x - γ • g x - xStar = (x - xStar) - γ • g x := by abel
  have hexp :
      ‖x - γ • g x - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * γ * ⟪g x, x - xStar⟫_ℝ + γ ^ 2 * ‖g x‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
      real_inner_smul_right, real_inner_comm]
    ring
  have hmul :
      2 * γ * (f x - f xStar + 1 / (2 * L) * ‖g x‖ ^ 2) ≤ 2 * γ * ⟪g x, x - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hinner (by linarith)
  have hL0 : L ≠ 0 := hL.ne'
  have hcoef : 2 * γ * (1 / (2 * L)) = γ * (1 / L) := by
    field_simp
  rw [hexp]
  nlinarith

/-- Cumulative suboptimality telescoping bound for synchronous gradient descent (`τ = 0`) on a
convex, `L`-smooth objective with global minimizer `xStar` and step size `0 ≤ γ ≤ 1 / L`. -/
theorem gradStep_convex_sum_le {L γ : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E} {xStar : E}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ xStar) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / L)
    (hiter : IsDelayedGradIter g γ 0 x) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), 2 * γ * (f (x k) - f xStar)) + ‖x (K + 1) - xStar‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 := by
  have hone : ∀ k : ℕ, 2 * γ * (f (x k) - f xStar) + ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 := by
    intro k
    have hxk : x (k + 1) = x k - γ • g (x k) := by
      simpa using hiter k
    have hstep := gradStep_convex_sq_le hL hf hsmooth hmin hγ0 (x k)
    have hdrop : 0 ≤ γ * (1 / L - γ) * ‖g (x k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hγ)) (sq_nonneg _)
    rw [hxk]
    linarith
  induction K with
  | zero =>
    simpa using hone 0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hnext := hone (n + 1)
    linarith

/-! ### Strongly convex delayed gradient descent bounds -/

/-- Upper bound on the delay perturbation `delayedGradError` for a `μ`-strongly convex, `L`-smooth
objective under step size `0 < γ ≤ 2 / (μ + L)`. -/
theorem delayedGradError_le {μ L γ : ℝ} {τ : ℕ} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    {xStar : E} (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f Set.univ xStar)
    (hγ0 : 0 < γ) (hγ : γ ≤ 2 / (μ + L)) (hiter : IsDelayedGradIter g γ τ x) (k : ℕ) :
    delayedGradError g γ τ x xStar k ≤
      (γ ^ 4 * L ^ 4 * (τ : ℝ) ^ 2 + 2 * γ ^ 2 * L ^ 2 * (τ : ℝ)) *
        (Finset.Icc (k - 2 * τ) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k (2 * τ)))
          (fun l ↦ ‖x l - xStar‖ ^ 2) := by
  set s := Finset.Icc (k - 2 * τ) k
  have hs : s.Nonempty := Finset.nonempty_Icc.mpr (Nat.sub_le k (2 * τ))
  set M := s.sup' hs (fun l ↦ ‖x l - xStar‖ ^ 2)
  set M₁ := s.sup' hs (fun l ↦ ‖x l - xStar‖)
  have hk_mem : k ∈ s := Finset.mem_Icc.mpr ⟨Nat.sub_le k (2 * τ), le_rfl⟩
  have hM₁_nonneg : 0 ≤ M₁ := (norm_nonneg _).trans (Finset.le_sup' (fun l ↦ ‖x l - xStar‖) hk_mem)
  have hM₁_sq : M₁ ^ 2 ≤ M := by
    obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun l ↦ ‖x l - xStar‖)
    rw [show M₁ = ‖x l₀ - xStar‖ from hl₀_eq]
    exact Finset.le_sup' (fun l ↦ ‖x l - xStar‖ ^ 2) hl₀_mem
  have hg0 : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hstep_sq : ‖x k - γ • g (x k) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 := by
    have hsync := gradStep_stronglyConvex_sq_le hμ hL hf hsmooth hmin hγ0.le (x k)
    have hterm1 : 0 ≤ 2 * γ * μ * L / (μ + L) * ‖x k - xStar‖ ^ 2 := by positivity
    have hterm2 : 0 ≤ γ * (2 / (μ + L) - γ) * ‖g (x k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγ0.le (sub_nonneg.mpr hγ)) (sq_nonneg _)
    linarith
  have hstep_norm : ‖x k - γ • g (x k) - xStar‖ ≤ M₁ := by
    have hle_xk : ‖x k - γ • g (x k) - xStar‖ ≤ ‖x k - xStar‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hstep_sq
    exact hle_xk.trans (Finset.le_sup' (fun l ↦ ‖x l - xStar‖) hk_mem)
  have hgrad_diff : ‖g (x k) - g (x (k - τ))‖ ≤ γ * L ^ 2 * (τ : ℝ) * M₁ := by
    calc
      ‖g (x k) - g (x (k - τ))‖
          ≤ L * ‖x k - x (k - τ)‖ := hsmooth.lipschitz _ _
      _ = L * ‖∑ l ∈ Finset.Ico (k - τ) k, γ • g (x (l - τ))‖ := by
            rw [sub_delayed_eq_neg_sum hiter k, norm_neg]
      _ ≤ L * ∑ l ∈ Finset.Ico (k - τ) k, ‖γ • g (x (l - τ))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hL.le
      _ ≤ L * ∑ _l ∈ Finset.Ico (k - τ) k, (γ * L * M₁) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) hL.le
            rw [norm_smul, Real.norm_of_nonneg hγ0.le]
            have hgl : ‖g (x (l - τ))‖ ≤ L * ‖x (l - τ) - xStar‖ := by
              simpa [hg0] using hsmooth.lipschitz (x (l - τ)) xStar
            have hxl : ‖x (l - τ) - xStar‖ ≤ M₁ :=
              Finset.le_sup' (fun m ↦ ‖x m - xStar‖) (sub_mem_Icc_of_mem_Ico hl)
            have hgl' : ‖g (x (l - τ))‖ ≤ L * M₁ :=
              hgl.trans (mul_le_mul_of_nonneg_left hxl hL.le)
            calc
              γ * ‖g (x (l - τ))‖ ≤ γ * (L * M₁) := mul_le_mul_of_nonneg_left hgl' hγ0.le
              _ = γ * L * M₁ := by ring
      _ = L * ((Finset.Ico (k - τ) k).card : ℝ) * (γ * L * M₁) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ L * (τ : ℝ) * (γ * L * M₁) := by
            have hcard : ((Finset.Ico (k - τ) k).card : ℝ) ≤ (τ : ℝ) := by
              exact_mod_cast card_Ico_sub_le k τ
            have hnn : 0 ≤ γ * L * M₁ := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hL.le) hnn
      _ = γ * L ^ 2 * (τ : ℝ) * M₁ := by ring
  have hcs :
      delayedGradError g γ τ x xStar k ≤
        2 * γ * (‖g (x k) - g (x (k - τ))‖ * ‖x k - γ • g (x k) - xStar‖) +
          γ ^ 2 * ‖g (x k) - g (x (k - τ))‖ ^ 2 := by
    rw [delayedGradError_def]
    gcongr
    exact real_inner_le_norm _ _
  have hprod :
      ‖g (x k) - g (x (k - τ))‖ * ‖x k - γ • g (x k) - xStar‖ ≤
        γ * L ^ 2 * (τ : ℝ) * M₁ ^ 2 := by
    have hmul := mul_le_mul hgrad_diff hstep_norm (norm_nonneg _) (by positivity)
    linarith
  have hsq :
      ‖g (x k) - g (x (k - τ))‖ ^ 2 ≤ γ ^ 2 * L ^ 4 * (τ : ℝ) ^ 2 * M₁ ^ 2 := by
    have hpow : ‖g (x k) - g (x (k - τ))‖ ^ 2 ≤ (γ * L ^ 2 * (τ : ℝ) * M₁) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgrad_diff 2
    linarith
  have hM₁_bound :
      delayedGradError g γ τ x xStar k ≤
        (γ ^ 4 * L ^ 4 * (τ : ℝ) ^ 2 + 2 * γ ^ 2 * L ^ 2 * (τ : ℝ)) * M₁ ^ 2 := by
    have h1 :
        2 * γ * (‖g (x k) - g (x (k - τ))‖ * ‖x k - γ • g (x k) - xStar‖) ≤
          2 * γ * (γ * L ^ 2 * (τ : ℝ) * M₁ ^ 2) :=
      mul_le_mul_of_nonneg_left hprod (by linarith)
    have h2 :
        γ ^ 2 * ‖g (x k) - g (x (k - τ))‖ ^ 2 ≤
          γ ^ 2 * (γ ^ 2 * L ^ 4 * (τ : ℝ) ^ 2 * M₁ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    linarith
  exact hM₁_bound.trans (mul_le_mul_of_nonneg_left hM₁_sq (by positivity))

/-- Delayed Lyapunov recurrence for constant-delay gradient descent on a `μ`-strongly convex,
`L`-smooth objective under step size `0 < γ ≤ 2 / (μ + L)`. -/
theorem delayedGrad_stronglyConvex_recurrence {μ L γ : ℝ} {τ : ℕ} {f : E → ℝ} {g : E → E}
    {x : ℕ → E} {xStar : E} (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f Set.univ xStar)
    (hγ0 : 0 < γ) (hγ : γ ≤ 2 / (μ + L)) (hiter : IsDelayedGradIter g γ τ x) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 - 2 * γ * μ * L / (μ + L)) * ‖x k - xStar‖ ^ 2 +
        (γ ^ 4 * L ^ 4 * (τ : ℝ) ^ 2 + 2 * γ ^ 2 * L ^ 2 * (τ : ℝ)) *
          (Finset.Icc (k - 2 * τ) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k (2 * τ)))
            (fun l ↦ ‖x l - xStar‖ ^ 2) := by
  rw [norm_delayedGradIter_sub_sq hiter xStar k]
  have hsync := gradStep_stronglyConvex_sq_le hμ hL hf hsmooth hmin hγ0.le (x k)
  have hdrop : 0 ≤ γ * (2 / (μ + L) - γ) * ‖g (x k)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hγ0.le (sub_nonneg.mpr hγ)) (sq_nonneg _)
  have herr := delayedGradError_le hμ hL hf hsmooth hmin hγ0 hγ hiter k
  linarith

/-! ### Convex delayed gradient descent bounds -/

/-- Lower bound on `⟪g (x (k - τ)), x k - xStar⟫_ℝ` for constant-delay gradient descent on a
convex, `L`-smooth objective with global minimizer `xStar`. -/
theorem delayedGrad_inner_ge {L γ : ℝ} {τ : ℕ} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    {xStar : E} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f Set.univ xStar)
    (hiter : IsDelayedGradIter g γ τ x) (k : ℕ) :
    f (x k) - f xStar + 1 / (2 * L) * ‖g (x (k - τ))‖ ^ 2 -
        γ ^ 2 * L * (τ : ℝ) / 2 *
          (∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2) ≤
      ⟪g (x (k - τ)), x k - xStar⟫_ℝ := by
  have hg0 : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x (k - τ)) (x k)
  have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq (x (k - τ)) xStar
  rw [hg0, zero_sub, norm_neg] at hbreg
  have hin_split :
      ⟪g (x (k - τ)), x k - x (k - τ)⟫_ℝ - ⟪g (x (k - τ)), xStar - x (k - τ)⟫_ℝ =
        ⟪g (x (k - τ)), x k - xStar⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hnorm_sq :
      ‖x k - x (k - τ)‖ ^ 2 ≤
        γ ^ 2 * (τ : ℝ) * ∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2 := by
    have htri :
        ‖x k - x (k - τ)‖ ≤ ∑ l ∈ Finset.Ico (k - τ) k, |γ| * ‖g (x (l - τ))‖ := by
      rw [sub_delayed_eq_neg_sum hiter k, norm_neg]
      calc
        ‖∑ l ∈ Finset.Ico (k - τ) k, γ • g (x (l - τ))‖
            ≤ ∑ l ∈ Finset.Ico (k - τ) k, ‖γ • g (x (l - τ))‖ := norm_sum_le _ _
        _ = ∑ l ∈ Finset.Ico (k - τ) k, |γ| * ‖g (x (l - τ))‖ := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
    have hsq1 :
        ‖x k - x (k - τ)‖ ^ 2 ≤
          (∑ l ∈ Finset.Ico (k - τ) k, |γ| * ‖g (x (l - τ))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs :
        (∑ l ∈ Finset.Ico (k - τ) k, |γ| * ‖g (x (l - τ))‖) ^ 2 ≤
          ((Finset.Ico (k - τ) k).card : ℝ) *
            ∑ l ∈ Finset.Ico (k - τ) k, (|γ| * ‖g (x (l - τ))‖) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_eq :
        ∑ l ∈ Finset.Ico (k - τ) k, (|γ| * ‖g (x (l - τ))‖) ^ 2 =
          γ ^ 2 * ∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, sq_abs]
    have hcard : ((Finset.Ico (k - τ) k).card : ℝ) ≤ (τ : ℝ) := by
      exact_mod_cast card_Ico_sub_le k τ
    have hsum_nn : 0 ≤ γ ^ 2 * ∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      ‖x k - x (k - τ)‖ ^ 2
          ≤ ((Finset.Ico (k - τ) k).card : ℝ) *
              (γ ^ 2 * ∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2) := by
            rw [← hsum_eq]
            exact hsq1.trans hcs
      _ ≤ (τ : ℝ) * (γ ^ 2 * ∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard hsum_nn
      _ = γ ^ 2 * (τ : ℝ) * ∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2 := by ring
  have hscaled :
      L / 2 * ‖x k - x (k - τ)‖ ^ 2 ≤
        γ ^ 2 * L * (τ : ℝ) / 2 *
          ∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq (by linarith : 0 ≤ L / 2)
    linarith
  linarith

/-- Delayed Lyapunov recurrence for constant-delay gradient descent on a convex, `L`-smooth
objective with global minimizer `xStar` and step size `γ ≥ 0`. -/
theorem delayedGrad_convex_recurrence {L γ : ℝ} {τ : ℕ} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    {xStar : E} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f Set.univ xStar)
    (hγ : 0 ≤ γ) (hiter : IsDelayedGradIter g γ τ x) (k : ℕ) :
    2 * γ * (f (x k) - f xStar) + ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 +
        γ ^ 3 * L * (τ : ℝ) *
          (∑ l ∈ Finset.Ico (k - τ) k, ‖g (x (l - τ))‖ ^ 2) -
        γ * (1 / L - γ) * ‖g (x (k - τ))‖ ^ 2 := by
  have hstep : x (k + 1) - xStar = (x k - xStar) - γ • g (x (k - τ)) := by
    rw [hiter k]
    abel
  have hexp :
      ‖x (k + 1) - xStar‖ ^ 2 =
        ‖x k - xStar‖ ^ 2 - 2 * γ * ⟪g (x (k - τ)), x k - xStar⟫_ℝ +
          γ ^ 2 * ‖g (x (k - τ))‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
      real_inner_smul_right, real_inner_comm]
    ring
  have hinner := delayedGrad_inner_ge hL hf hsmooth hmin hiter k
  have hmul := mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ 2 * γ)
  have hL0 : L ≠ 0 := hL.ne'
  have hcoef1 : 2 * γ * (1 / (2 * L)) = γ * (1 / L) := by
    field_simp
  rw [hexp]
  nlinarith

end DelayedGradient

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic objective
`f x = (1 / 2) * ‖x‖ ^ 2` with gradient `id`, global minimizer `0`, delay `τ = 2`, step size
`γ = 1 / 2`, and nonzero initial iterate `EuclideanSpace.single 0 1` jointly satisfies all
hypotheses and conclusions of the strongly convex and convex delayed gradient recurrences. -/
theorem delayedGrad_quadratic_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := delayedGradIter id (1 / 2 : ℝ) 2 x₀
    x 0 ≠ 0 ∧
      StrongConvexOn Set.univ (1 : ℝ) f ∧
      ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) f id ∧
      IsMinOn f Set.univ 0 ∧
      IsDelayedGradIter id (1 / 2 : ℝ) 2 x ∧
      (∀ k : ℕ,
        ‖x (k + 1) - 0‖ ^ 2 ≤
          (1 - 2 * (1 / 2 : ℝ) * 1 * 1 / (1 + 1)) * ‖x k - 0‖ ^ 2 +
            ((1 / 2 : ℝ) ^ 4 * 1 ^ 4 * (2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) ^ 2 * 1 ^ 2 * (2 : ℝ)) *
              (Finset.Icc (k - 2 * 2) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k (2 * 2)))
                (fun l ↦ ‖x l - 0‖ ^ 2)) ∧
      (∀ k : ℕ,
        2 * (1 / 2 : ℝ) * (f (x k) - f 0) + ‖x (k + 1) - 0‖ ^ 2 ≤
          ‖x k - 0‖ ^ 2 +
            (1 / 2 : ℝ) ^ 3 * 1 * (2 : ℝ) *
              (∑ l ∈ Finset.Ico (k - 2) k, ‖id (x (l - 2))‖ ^ 2) -
            (1 / 2 : ℝ) * (1 / 1 - (1 / 2 : ℝ)) * ‖id (x (k - 2))‖ ^ 2) := by
  intro f x₀ x
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x₀] at h0
  have hsc : StrongConvexOn Set.univ (1 : ℝ) f := by
    simpa [f] using
      (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
  have hconv : ConvexOn ℝ Set.univ f := hsc.convexOn (fun r ↦ by positivity)
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) f id := by
    have heq : f = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2 := by
      ext y
      simp [f, div_eq_inv_mul]
    rw [heq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hmin : IsMinOn f Set.univ 0 := by
    intro y _
    change f 0 ≤ f y
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hiter : IsDelayedGradIter id (1 / 2 : ℝ) 2 x :=
    isDelayedGradIter_delayedGradIter id (1 / 2 : ℝ) 2 x₀
  refine ⟨by simpa [x] using hx₀, hsc, hconv, hsmooth, hmin, hiter, ?_, ?_⟩
  · intro k
    simpa using delayedGrad_stronglyConvex_recurrence (μ := 1) (L := 1) (γ := 1 / 2) (τ := 2)
      zero_lt_one zero_lt_one hsc hsmooth hmin (by norm_num) (by norm_num) hiter k
  · intro k
    simpa using delayedGrad_convex_recurrence (L := 1) (γ := 1 / 2) (τ := 2)
      zero_lt_one hconv hsmooth hmin (by norm_num) hiter k

end Witness

end Papers.arxiv_2109_04522
