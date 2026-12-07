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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Videnskii–Chebyshev Systems, Errata Counterexamples, and Parameter Domain

This module formalizes the foundational theory of `C¹` Chebyshev systems with the derivative Haar
property on `[a, b]` (`arXiv:2112.11029v3`, Section 9, `sec:app`, `thm:vid`), the algebraic
monomial instance, counterexamples for the omitted positivity and derivative-zero hypotheses,
the open convex parameter domain `videnskiiDomain`, and the unique interpolating coefficient map
`comboCoeff`, unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_11029.videnskiiCombo`,
  `Papers.arxiv_2112_11029.IsVidenskiiChebyshevSystem`,
  `Papers.arxiv_2112_11029.isVidenskiiChebyshevSystem_monomials`: basis combinations,
  Videnskii–Chebyshev systems, zero-count and derivative bounds, and monomial instance.
* `Papers.arxiv_2112_11029.videnskii_counterexample_zero_values`,
  `Papers.arxiv_2112_11029.videnskii_counterexample_nonpositive_values`,
  `Papers.arxiv_2112_11029.videnskii_counterexample_deriv_n_zeros`,
  `Papers.arxiv_2112_11029.videnskii_counterexample_all_interior_index_typo`: counterexamples
  for `v j > 0`, the `n - 1` interior critical-point bound, and `1 ≤ k ≤ n - 1`.
* `Papers.arxiv_2112_11029.isLocalHomeomorph_of_locally_injOn`,
  `Papers.arxiv_2112_11029.videnskiiDomain`,
  `Papers.arxiv_2112_11029.zeroNodes`, `Papers.arxiv_2112_11029.comboCoeff`: invariance of
  domain criterion, open convex parameter domain, and continuous interpolating coefficients.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:app` (`thm:vid`,
  `eq:Videnskiipolynomial`).

## Formalization Notes

* In `arXiv:2112.11029v3`, Section 9 (`thm:vid`), the statement omits positivity `v j > 0`
  (`videnskii_counterexample_zero_values`, `videnskii_counterexample_nonpositive_values`), states
  at most `n` zeros on `[a, b]` for `P'` instead of at most `n - 1` on `(a, b)`
  (`videnskii_counterexample_deriv_n_zeros`), and in the special case `i = 1, r = n - 1` writes
  `P'(ξ_k) = 0` for `1 ≤ k ≤ n` instead of `1 ≤ k ≤ n - 1`
  (`videnskii_counterexample_all_interior_index_typo`).
-/

public section
noncomputable section
namespace Papers.arxiv_2112_11029
open Filter Function Metric Set Topology

/-! ### 1. Basis Combinations and Videnskii–Chebyshev Systems -/

/-- Linear combination `x ↦ ∑ k, c k * φ k x` of a finite family of basis functions. -/
def videnskiiCombo {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), c k * φ k x

/-- Unapplied unfolding equation for `videnskiiCombo`. -/
theorem videnskiiCombo_def {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (c : Fin (n + 1) → ℝ) :
    videnskiiCombo φ c = fun x ↦ ∑ k : Fin (n + 1), c k * φ k x := by
  rfl

/-- Pointwise evaluation of `videnskiiCombo`. -/
@[simp, grind =]
theorem videnskiiCombo_apply {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    videnskiiCombo φ c x = ∑ k : Fin (n + 1), c k * φ k x := by
  rfl

/-- The zero linear combination evaluates to zero everywhere. -/
theorem videnskiiCombo_zero {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (x : ℝ) :
    videnskiiCombo φ 0 x = 0 := by simp

/-- Linearity of `videnskiiCombo` under subtraction of coefficient vectors. -/
theorem videnskiiCombo_sub {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (c₁ c₂ : Fin (n + 1) → ℝ)
    (x : ℝ) : videnskiiCombo φ (c₁ - c₂) x = videnskiiCombo φ c₁ x - videnskiiCombo φ c₂ x := by
  simp [sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `videnskiiCombo` under scalar multiplication of the coefficient vector. -/
theorem videnskiiCombo_smul {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (α : ℝ)
    (c : Fin (n + 1) → ℝ) (x : ℝ) :
    videnskiiCombo φ (α • c) x = α * videnskiiCombo φ c x := by
  simp [mul_assoc, Finset.mul_sum]

/-- A `C¹` Chebyshev system on `[a, b]` with the derivative Haar property on `(a, b)`: `a < b`,
every `φ k` is `C¹` on `[a, b]`, every nontrivial combination (`c ≠ 0`) has finitely many and at
most `n` zeros in `[a, b]`, and every combination whose derivative is not identically zero on
`(a, b)` has finitely many and at most `n - 1` critical points in `(a, b)`. -/
def IsVidenskiiChebyshevSystem {n : ℕ} (a b : ℝ) (φ : Fin (n + 1) → ℝ → ℝ) : Prop :=
  a < b ∧ (∀ k : Fin (n + 1), ContDiffOn ℝ 1 (φ k) (Icc a b)) ∧
    (∀ c : Fin (n + 1) → ℝ, c ≠ 0 → {x ∈ Icc a b | videnskiiCombo φ c x = 0}.Finite ∧
      {x ∈ Icc a b | videnskiiCombo φ c x = 0}.ncard ≤ n) ∧
    (∀ c : Fin (n + 1) → ℝ, (∃ x ∈ Ioo a b, deriv (videnskiiCombo φ c) x ≠ 0) →
      {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.Finite ∧
        {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.ncard ≤ n - 1)

/-- Unapplied unfolding equation for `IsVidenskiiChebyshevSystem`. -/
theorem isVidenskiiChebyshevSystem_def {n : ℕ} :
    (IsVidenskiiChebyshevSystem : ℝ → ℝ → (Fin (n + 1) → ℝ → ℝ) → Prop) = fun a b φ ↦
      a < b ∧ (∀ k : Fin (n + 1), ContDiffOn ℝ 1 (φ k) (Icc a b)) ∧
        (∀ c : Fin (n + 1) → ℝ, c ≠ 0 → {x ∈ Icc a b | videnskiiCombo φ c x = 0}.Finite ∧
          {x ∈ Icc a b | videnskiiCombo φ c x = 0}.ncard ≤ n) ∧
        (∀ c : Fin (n + 1) → ℝ, (∃ x ∈ Ioo a b, deriv (videnskiiCombo φ c) x ≠ 0) →
          {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.Finite ∧
            {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.ncard ≤ n - 1) := by
  rfl

/-- Unfolding characterization of `IsVidenskiiChebyshevSystem`. -/
@[grind =]
theorem isVidenskiiChebyshevSystem_iff {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ} :
    IsVidenskiiChebyshevSystem a b φ ↔
      a < b ∧ (∀ k : Fin (n + 1), ContDiffOn ℝ 1 (φ k) (Icc a b)) ∧
        (∀ c : Fin (n + 1) → ℝ, c ≠ 0 → {x ∈ Icc a b | videnskiiCombo φ c x = 0}.Finite ∧
          {x ∈ Icc a b | videnskiiCombo φ c x = 0}.ncard ≤ n) ∧
        (∀ c : Fin (n + 1) → ℝ, (∃ x ∈ Ioo a b, deriv (videnskiiCombo φ c) x ≠ 0) →
          {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.Finite ∧
            {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.ncard ≤ n - 1) := by
  rfl

/-- Left endpoint is strictly less than right endpoint in a Videnskii–Chebyshev system. -/
theorem IsVidenskiiChebyshevSystem.lt {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) : a < b := by exact hφ.1

/-- Every basis function in a Videnskii–Chebyshev system is `C¹` on `[a, b]`. -/
theorem IsVidenskiiChebyshevSystem.contDiffOn {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) (k : Fin (n + 1)) :
    ContDiffOn ℝ 1 (φ k) (Icc a b) := by exact hφ.2.1 k

/-- Every nontrivial combination in a Videnskii–Chebyshev system has finitely many and at most `n`
zeros in `[a, b]`. -/
theorem IsVidenskiiChebyshevSystem.zeros_ncard_le {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {c : Fin (n + 1) → ℝ} (hc : c ≠ 0) :
    {x ∈ Icc a b | videnskiiCombo φ c x = 0}.Finite ∧
      {x ∈ Icc a b | videnskiiCombo φ c x = 0}.ncard ≤ n := by exact hφ.2.2.1 c hc

/-- Every combination with non-identically-zero derivative on `(a, b)` has finitely many and at
most `n - 1` critical points in `(a, b)`. -/
theorem IsVidenskiiChebyshevSystem.deriv_zeros_ncard_le {n : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ) {c : Fin (n + 1) → ℝ}
    (hc : ∃ x ∈ Ioo a b, deriv (videnskiiCombo φ c) x ≠ 0) :
    {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.Finite ∧
      {x ∈ Ioo a b | deriv (videnskiiCombo φ c) x = 0}.ncard ≤ n - 1 := by exact hφ.2.2.2 c hc

/-- In a Videnskii–Chebyshev system on `[a, b]`, a combination vanishes at `n + 1` distinct points
of `[a, b]` only when its coefficient vector is zero. -/
theorem eq_zero_of_videnskiiCombo_eq_zero_at_nodes {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {c : Fin (n + 1) → ℝ} {ξ : Fin (n + 1) → ℝ}
    (hξ_inj : Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Icc a b)
    (hzero : ∀ j, videnskiiCombo φ c (ξ j) = 0) : c = 0 := by
  by_contra hc; obtain ⟨hfin, hcard⟩ := hφ.2.2.1 c hc
  have hle : (range ξ).ncard ≤ n := (ncard_le_ncard (by rintro _ ⟨j, rfl⟩; exact ⟨hξ_mem j,
    hzero j⟩ : range ξ ⊆ {x ∈ Icc a b | videnskiiCombo φ c x = 0}) hfin).trans hcard
  rw [ncard_range_of_injective hξ_inj, Nat.card_fin] at hle; omega

/-- Linear independence of a Videnskii–Chebyshev basis on `[a, b]`. -/
theorem exists_videnskiiCombo_ne_zero_iff {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) (c : Fin (n + 1) → ℝ) :
    (∃ x ∈ Icc a b, videnskiiCombo φ c x ≠ 0) ↔ c ≠ 0 := by
  refine ⟨fun ⟨x, _, hx⟩ ↦ by rintro rfl; exact hx (by simp), fun hc ↦ ?_⟩
  by_contra! hall; exact Icc_infinite hφ.1 ((sep_eq_self_iff_mem_true.mpr hall) ▸ (hφ.2.2.1 c hc).1)

/-- The algebraic monomial basis `1, x, ..., x ^ n` forms a Videnskii–Chebyshev system on every
nontrivial closed interval `[a, b]`. -/
theorem isVidenskiiChebyshevSystem_monomials (n : ℕ) {a b : ℝ} (hab : a < b) :
    IsVidenskiiChebyshevSystem a b (fun k : Fin (n + 1) ↦ fun x : ℝ ↦ x ^ (k : ℕ)) := by
  let poly (c : Fin (n + 1) → ℝ) : Polynomial ℝ :=
    ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hdeg (c : Fin (n + 1) → ℝ) : (poly c).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c k) (k : ℕ)).trans (Nat.lt_succ_iff.mp k.2)
  have hcard_le (p : Polynomial ℝ) (hp : p ≠ 0) {S : Set ℝ} (hS : ∀ x ∈ S, p.eval x = 0) :
      S.Finite ∧ S.ncard ≤ p.natDegree := by
    have hsub : S ⊆ (p.roots.toFinset : Set ℝ) := fun x hx ↦ by
      simpa [Polynomial.mem_roots hp, Polynomial.IsRoot.def] using hS x hx
    have hfin := Finset.finite_toSet p.roots.toFinset
    exact ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans
      (by rw [ncard_coe_finset]; exact (Multiset.toFinset_card_le _).trans p.card_roots')⟩
  refine ⟨hab, fun k ↦ (contDiff_id.pow (k : ℕ)).contDiffOn, fun c hc ↦ ?_, fun c ⟨_, _, hd⟩ ↦ ?_⟩
  · have hp_ne : poly c ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hc; intro hp0
      have hmap := map_sum (Polynomial.lcoeff ℝ (k₀ : ℕ))
        (fun k : Fin (n + 1) ↦ Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) Finset.univ
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero] at hmap
      have hcoeff : (poly c).coeff (k₀ : ℕ) = c k₀ := by
        dsimp only [poly]; rw [hmap, Finset.sum_eq_single k₀]
        · simp only [↓reduceIte]
        · intro k _ hk; simp [Fin.val_inj.ne.mpr hk.symm]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      exact hk₀ (hcoeff ▸ by simp [hp0])
    obtain ⟨hf, hc'⟩ := hcard_le (poly c) hp_ne
      (S := {x ∈ Icc a b | ∑ k : Fin (n + 1), c k * x ^ (k : ℕ) = 0}) fun x hx ↦ by
        change (Polynomial.evalRingHom x) (poly c) = 0; simp [poly, map_sum, hx.2]
    exact ⟨hf, hc'.trans (hdeg c)⟩
  · have hp_deriv (x : ℝ) :
        deriv (videnskiiCombo (fun k : Fin (n + 1) ↦ fun x : ℝ ↦ x ^ (k : ℕ)) c) x =
          (poly c).derivative.eval x := by
      have h1 : HasDerivAt (videnskiiCombo (fun k : Fin (n + 1) ↦ fun x : ℝ ↦ x ^ (k : ℕ)) c)
          (∑ k : Fin (n + 1), c k * ((k : ℝ) * x ^ ((k : ℕ) - 1))) x :=
        videnskiiCombo_def _ c ▸ HasDerivAt.fun_sum fun k _ ↦
          (hasDerivAt_pow (k : ℕ) x).const_mul (c k)
      have h2 : (poly c).derivative = ∑ k : Fin (n + 1),
          Polynomial.C (c k) * (Polynomial.C ((k : ℕ) : ℝ) * Polynomial.X ^ ((k : ℕ) - 1)) := by
        simp [poly, map_sum, Polynomial.derivative_X_pow]
      rw [h1.deriv]; change _ = (Polynomial.evalRingHom x) (poly c).derivative; simp [h2, map_sum]
    obtain ⟨hf, hc'⟩ := hcard_le (poly c).derivative
      (fun h0 ↦ hd (by rw [hp_deriv, h0, Polynomial.eval_zero]))
      (S := {x ∈ Ioo a b |
        deriv (videnskiiCombo (fun k : Fin (n + 1) ↦ fun x : ℝ ↦ x ^ (k : ℕ)) c) x = 0})
      fun x hx ↦ (hp_deriv x).symm.trans hx.2
    exact ⟨hf, hc'.trans ((Polynomial.natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right (hdeg c) 1))⟩

/-- Any linear combination of a Videnskii–Chebyshev system is continuous on `[a, b]`. -/
theorem videnskiiCombo_continuousOn {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) (c : Fin (n + 1) → ℝ) :
    ContinuousOn (videnskiiCombo φ c) (Icc a b) := by
  classical
  have hsum (s : Finset (Fin (n + 1))) : ContinuousOn (fun x ↦ ∑ k ∈ s, c k * φ k x) (Icc a b) :=
    Finset.induction_on s (by simpa using continuousOn_const) fun k s hk ih ↦ by
      simp only [Finset.sum_insert hk]
      exact (continuousOn_const.mul (hφ.2.1 k).continuousOn).add ih
  exact videnskiiCombo_def φ c ▸ hsum Finset.univ

/-- Joint convergence of `videnskiiCombo φ (cseq m) (pseq m)` when `cseq → c₀` and `pseq → p₀`
in `[a, b]`. -/
theorem tendsto_videnskiiCombo {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {cseq : ℕ → Fin (n + 1) → ℝ}
    {c₀ : Fin (n + 1) → ℝ} (hc : Tendsto cseq atTop (𝓝 c₀)) {pseq : ℕ → ℝ} {p₀ : ℝ}
    (hp_mem : ∀ m, pseq m ∈ Icc a b) (hp₀ : p₀ ∈ Icc a b) (hp : Tendsto pseq atTop (𝓝 p₀)) :
    Tendsto (fun m ↦ videnskiiCombo φ (cseq m) (pseq m)) atTop (𝓝 (videnskiiCombo φ c₀ p₀)) := by
  classical
  have hsum (s : Finset (Fin (n + 1))) :
      Tendsto (fun m ↦ ∑ k ∈ s, cseq m k * φ k (pseq m)) atTop (𝓝 (∑ k ∈ s, c₀ k * φ k p₀)) :=
    Finset.induction_on s (by simp) fun k s hk ih ↦ by
      simp only [Finset.sum_insert hk]
      exact (((continuous_apply k).continuousAt.tendsto.comp hc).mul
        (((hφ.2.1 k).continuousOn.continuousWithinAt hp₀).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
            (Eventually.of_forall hp_mem)))).add ih
  exact hsum Finset.univ

/-- Any linear combination of a Videnskii–Chebyshev system is differentiable at every interior
point `x ∈ (a, b)`. -/
theorem videnskiiCombo_differentiableAt {n : ℕ} {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) (c : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ∈ Ioo a b) :
    DifferentiableAt ℝ (videnskiiCombo φ c) x := by
  rw [videnskiiCombo_def]
  exact (HasDerivAt.fun_sum fun k _ ↦ (((hφ.2.1 k).contDiffAt
    (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt.const_mul
    (c k)).differentiableAt

/-- Maximum principle on `[α, β]` for a continuous function with nonvanishing derivative on
`(α, β)`: `|g x| ≤ max |g α| |g β|`. -/
theorem abs_le_max_of_deriv_ne_zero_on_Ioo {g : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hg_cont : ContinuousOn g (Icc α β)) (hderiv : ∀ x ∈ Ioo α β, deriv g x ≠ 0) :
    ∀ x ∈ Icc α β, |g x| ≤ max |g α| |g β| := by
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hαβ) hg_cont
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hαβ) hg_cont
  have hxmax_end : xmax = α ∨ xmax = β := by
    by_contra! h; have hxoo : xmax ∈ Ioo α β :=
      ⟨lt_of_le_of_ne hxmax_mem.1 h.1.symm, lt_of_le_of_ne hxmax_mem.2 h.2⟩
    exact hderiv xmax hxoo (hxmax.isLocalMax (Icc_mem_nhds hxoo.1 hxoo.2)).deriv_eq_zero
  have hxmin_end : xmin = α ∨ xmin = β := by
    by_contra! h; have hxoo : xmin ∈ Ioo α β :=
      ⟨lt_of_le_of_ne hxmin_mem.1 h.1.symm, lt_of_le_of_ne hxmin_mem.2 h.2⟩
    exact hderiv xmin hxoo (hxmin.isLocalMin (Icc_mem_nhds hxoo.1 hxoo.2)).deriv_eq_zero
  have hupper : g xmax ≤ max |g α| |g β| :=
    hxmax_end.elim (fun e ↦ e ▸ (le_abs_self _).trans (le_max_left _ _))
      fun e ↦ e ▸ (le_abs_self _).trans (le_max_right _ _)
  have hlower : -max |g α| |g β| ≤ g xmin :=
    hxmin_end.elim (fun e ↦ e ▸ (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _))
      fun e ↦ e ▸ (neg_le_neg (le_max_right _ _)).trans (neg_abs_le _)
  exact fun x hx ↦ abs_le.mpr ⟨hlower.trans (hxmin hx), (hxmax hx).trans hupper⟩

/-- When a combination satisfies `0 < P(a)` and vanishes at `n` strictly increasing interior
nodes `a < z 0 < ... < z (n - 1) < b`, its coefficient vector is nonzero and its zero set in
`[a, b]` equals `range z`. -/
theorem combo_zero_set_eq_range {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} {φ : Fin (n + 1) → ℝ → ℝ}
    (hφ : IsVidenskiiChebyshevSystem a b φ) {c : Fin (n + 1) → ℝ} {z : Fin n → ℝ}
    (ha_pos : 0 < videnskiiCombo φ c a) (hz_gt : a < z ⟨0, by omega⟩) (hz_mono : StrictMono z)
    (hz_lt : z ⟨n - 1, by omega⟩ < b) (hz_zero : ∀ m : Fin n, videnskiiCombo φ c (z m) = 0) :
    c ≠ 0 ∧ (∀ m : Fin n, z m ∈ Ioo a b) ∧ {x ∈ Icc a b | videnskiiCombo φ c x = 0} = range z := by
  have hc_ne : c ≠ 0 := fun hc0 ↦ ha_pos.ne' (by simp [hc0])
  have hz_mem (m : Fin n) : z m ∈ Ioo a b :=
    ⟨hz_gt.trans_le (hz_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))),
      (hz_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))).trans_lt hz_lt⟩
  obtain ⟨hfin, hcard⟩ := hφ.2.2.1 c hc_ne
  have hsub : range z ⊆ {x ∈ Icc a b | videnskiiCombo φ c x = 0} := by
    rintro _ ⟨m, rfl⟩; exact ⟨Ioo_subset_Icc_self (hz_mem m), hz_zero m⟩
  have hrcard : (range z).ncard = n := by
    rw [ncard_range_of_injective hz_mono.injective, Nat.card_fin]
  exact ⟨hc_ne, hz_mem, (Set.eq_of_subset_of_ncard_le hsub (hcard.trans_eq hrcard.symm) hfin).symm⟩

/-! ### 2. Counterexamples to Unconstrained Amplitudes and Weakened Derivative Zero Bounds -/

private theorem quad_basis_eq_monomials :
    (![(fun _ : ℝ ↦ (1 : ℝ)), id, fun x : ℝ ↦ x ^ 2] : Fin 3 → ℝ → ℝ) =
      fun k : Fin 3 ↦ fun x : ℝ ↦ x ^ (k : ℕ) := by ext k x; fin_cases k <;> simp

private theorem deriv_quad_combo (c : Fin 3 → ℝ) (x : ℝ) :
    deriv (videnskiiCombo ![fun _ ↦ (1 : ℝ), id, fun u ↦ u ^ 2] c) x = c 1 + 2 * c 2 * x := by
  have hd : HasDerivAt (videnskiiCombo ![fun _ ↦ (1 : ℝ), id, fun u ↦ u ^ 2] c)
      (0 + c 1 * 1 + c 2 * (2 * x ^ 1)) x := by
    rw [show videnskiiCombo ![fun _ ↦ (1 : ℝ), id, fun u ↦ u ^ 2] c =
        fun u ↦ c 0 + c 1 * u + c 2 * u ^ 2 by ext u; simp [Fin.sum_univ_three]]
    exact (((hasDerivAt_const x (c 0)).add ((hasDerivAt_id x).const_mul (c 1))).add
      ((hasDerivAt_pow 2 x).const_mul (c 2)))
  rw [hd.deriv]; ring

/-- When `v = ![0, 0, 0]` on `[0, 1]` for `1, x, x ^ 2`, every `ξ₁ ∈ (0, 1)` with `c = 0` solves
the system, refuting uniqueness without `v j > 0`. -/
theorem videnskii_counterexample_zero_values :
    let φ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, id, fun x ↦ x ^ 2]
    let v : Fin 3 → ℝ := ![0, 0, 0]
    IsVidenskiiChebyshevSystem 0 1 φ ∧ ∀ ξ₁ ∈ Ioo (0 : ℝ) 1, StrictMono ![0, ξ₁, 1] ∧
      (∀ j : Fin 3, videnskiiCombo φ 0 (![0, ξ₁, 1] j) = (-1 : ℝ) ^ (j : ℕ) * v j) ∧
      deriv (videnskiiCombo φ 0) ξ₁ = 0 := by
  dsimp only
  refine ⟨quad_basis_eq_monomials ▸ isVidenskiiChebyshevSystem_monomials 2 zero_lt_one,
    fun ξ₁ hξ₁ ↦ ⟨fun a b hab ↦ ?_, fun j ↦ by fin_cases j <;> simp,
      by rw [deriv_quad_combo]; simp⟩⟩
  fin_cases a <;> fin_cases b <;> simp_all [hξ₁.1, hξ₁.2, hξ₁.1.trans hξ₁.2]

/-- When `v = ![0, -1, 2]` on `[0, 1]` for `1, x, x ^ 2`, no `ξ₁ ∈ (0, 1)` and `c` solve the
system, refuting existence without `v j > 0`. -/
theorem videnskii_counterexample_nonpositive_values :
    let φ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, id, fun x ↦ x ^ 2]
    let v : Fin 3 → ℝ := ![0, -1, 2]
    IsVidenskiiChebyshevSystem 0 1 φ ∧ ¬ ∃ ξ₁ ∈ Ioo (0 : ℝ) 1, ∃ c : Fin 3 → ℝ,
      (∀ j : Fin 3, videnskiiCombo φ c (![0, ξ₁, 1] j) = (-1 : ℝ) ^ (j : ℕ) * v j) ∧
        deriv (videnskiiCombo φ c) ξ₁ = 0 := by
  dsimp only; refine ⟨quad_basis_eq_monomials ▸ isVidenskiiChebyshevSystem_monomials 2 zero_lt_one,
    fun ⟨ξ₁, _, c, hval, hder⟩ ↦ ?_⟩
  have h0 : c 0 = 0 := by simpa [Fin.sum_univ_three] using hval 0
  have h1 : c 0 + c 1 * ξ₁ + c 2 * ξ₁ ^ 2 = 1 := by simpa [Fin.sum_univ_three] using hval 1
  have h2 : c 0 + c 1 + c 2 = 2 := by simpa [Fin.sum_univ_three] using hval 2
  rw [deriv_quad_combo] at hder; nlinarith [sq_nonneg (2 * ξ₁ - 1)]

private theorem hasDerivAt_quartic_combo (c : Fin 3 → ℝ) (u : ℝ) :
    HasDerivAt (videnskiiCombo ![fun _ ↦ (1 : ℝ), fun u ↦ u ^ 3, fun u ↦ u ^ 4] c)
      (3 * c 1 * u ^ 2 + 4 * c 2 * u ^ 3) u := by
  have hd : HasDerivAt (videnskiiCombo ![fun _ ↦ (1 : ℝ), fun u ↦ u ^ 3, fun u ↦ u ^ 4] c)
      (0 + c 1 * (3 * u ^ 2) + c 2 * (4 * u ^ 3)) u := by
    rw [show videnskiiCombo ![fun _ ↦ (1 : ℝ), fun u ↦ u ^ 3, fun u ↦ u ^ 4] c =
        fun x ↦ c 0 + c 1 * x ^ 3 + c 2 * x ^ 4 by ext x; simp [Fin.sum_univ_three]]
    exact (((hasDerivAt_const u (c 0)).add ((hasDerivAt_pow 3 u).const_mul (c 1))).add
      ((hasDerivAt_pow 4 u).const_mul (c 2)))
  convert hd using 1; ring

private theorem quartic_combo_roots_le_two (c : Fin 3 → ℝ) (hc : c ≠ 0) :
    {u ∈ Icc (-1) 1 |
        videnskiiCombo ![fun _ ↦ (1 : ℝ), fun u ↦ u ^ 3, fun u ↦ u ^ 4] c u = 0}.Finite ∧
      {u ∈ Icc (-1) 1 |
        videnskiiCombo ![fun _ ↦ (1 : ℝ), fun u ↦ u ^ 3, fun u ↦ u ^ 4] c u = 0}.ncard ≤ 2 := by
  let φ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun u ↦ u ^ 3, fun u ↦ u ^ 4]
  have hP (u : ℝ) : videnskiiCombo φ c u = c 0 + c 1 * u ^ 3 + c 2 * u ^ 4 := by
    simp [φ, Fin.sum_univ_three]
  by_cases hc2 : c 2 = 0
  · have hsub : {u ∈ Icc (-1) 1 | videnskiiCombo φ c u = 0}.Subsingleton := fun x hx y hy ↦ by
      have hx0 := hx.2; have hy0 := hy.2; rw [hP, hc2] at hx0 hy0
      by_cases hc1 : c 1 = 0
      · exact False.elim (hc (by ext k; fin_cases k <;> simp_all))
      · exact (Odd.strictMono_pow (by decide : Odd 3)).injective (sub_eq_zero.mp
          ((mul_eq_zero.mp (show c 1 * (x ^ 3 - y ^ 3) = 0 by linarith)).resolve_left hc1))
    exact ⟨hsub.finite, ((ncard_le_one_iff hsub.finite).mpr fun hx hy ↦ hsub hx hy).trans
      (by omega)⟩
  · let r₀ : ℝ := -3 * c 1 / (4 * c 2); let f : ℝ → ℝ := fun u ↦ c 2 * videnskiiCombo φ c u
    have hf_der (u : ℝ) : HasDerivAt f (4 * c 2 ^ 2 * u ^ 2 * (u - r₀)) u := by
      convert (hasDerivAt_quartic_combo c u).const_mul (c 2) using 1; dsimp [r₀]; field_simp; ring
    have hf_cont := continuous_iff_continuousAt.mpr fun u ↦ (hf_der u).continuousAt
    have hanti : AntitoneOn f (Iic r₀) := antitoneOn_of_deriv_nonpos (convex_Iic r₀)
      hf_cont.continuousOn (fun u _ ↦ (hf_der u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ (hf_der u).deriv ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (interior_subset hu))
    have hmono : MonotoneOn f (Ici r₀) := monotoneOn_of_deriv_nonneg (convex_Ici r₀)
      hf_cont.continuousOn (fun u _ ↦ (hf_der u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ (hf_der u).deriv ▸ mul_nonneg (by positivity) (sub_nonneg.mpr (interior_subset hu))
    have hflat {u₁ u₂ : ℝ} (hlt : u₁ < u₂) (hz : ∀ v ∈ Ioo u₁ u₂, f v = 0 ∧ v ≠ r₀) : False := by
      have hv0 (v : ℝ) (hv : v ∈ Ioo u₁ u₂) : v = 0 := by
        have hmax : IsLocalMax f v := Filter.eventually_of_mem (Ioo_mem_nhds hv.1 hv.2)
          fun w hw ↦ by rw [(hz w hw).1, (hz v hv).1]
        have hd := hmax.deriv_eq_zero; rw [(hf_der v).deriv] at hd
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
          (sub_ne_zero.mpr (hz v hv).2))).resolve_left (by positivity))
      linarith [hv0 ((2 * u₁ + u₂) / 3) ⟨by linarith, by linarith⟩,
        hv0 ((u₁ + 2 * u₂) / 3) ⟨by linarith, by linarith⟩]
    have hsub_of (T : Set ℝ) (hT : ∀ u₁ ∈ T, ∀ u₂ ∈ T, u₁ < u₂ → ∀ v ∈ Ioo u₁ u₂,
        f v = 0 ∧ v ≠ r₀) : T.Subsingleton := fun u₁ hu₁ u₂ hu₂ ↦ by
      by_contra hne; wlog hlt : u₁ < u₂ generalizing u₁ u₂
      · exact this u₂ hu₂ u₁ hu₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      exact hflat hlt (hT u₁ hu₁ u₂ hu₂ hlt)
    let S₁ := {u ∈ Icc (-1) 1 | u ≤ r₀ ∧ videnskiiCombo φ c u = 0}
    let S₂ := {u ∈ Icc (-1) 1 | r₀ ≤ u ∧ videnskiiCombo φ c u = 0}
    have hS₁ : S₁.Subsingleton := hsub_of S₁ fun u₁ hu₁ u₂ hu₂ hlt v hv ↦
      ⟨le_antisymm ((hanti hu₁.2.1 (hv.2.le.trans hu₂.2.1) hv.1.le).trans
        (by dsimp [f]; rw [hu₁.2.2, mul_zero])) ((by dsimp [f]; rw [hu₂.2.2, mul_zero] :
          (0 : ℝ) = f u₂).trans_le (hanti (hv.2.le.trans hu₂.2.1) hu₂.2.1 hv.2.le)),
        (hv.2.trans_le hu₂.2.1).ne⟩
    have hS₂ : S₂.Subsingleton := hsub_of S₂ fun u₁ hu₁ u₂ hu₂ hlt v hv ↦
      ⟨le_antisymm ((hmono (hu₁.2.1.trans hv.1.le) hu₂.2.1 hv.2.le).trans
        (by dsimp [f]; rw [hu₂.2.2, mul_zero])) ((by dsimp [f]; rw [hu₁.2.2, mul_zero] :
          (0 : ℝ) = f u₁).trans_le (hmono hu₁.2.1 (hu₁.2.1.trans hv.1.le) hv.1.le)),
        (hu₁.2.1.trans_lt hv.1).ne'⟩
    have hunion : {u ∈ Icc (-1) 1 | videnskiiCombo φ c u = 0} = S₁ ∪ S₂ := by
      ext u; simp only [mem_sep_iff, mem_union, S₁, S₂]
      exact ⟨fun ⟨hu, h0⟩ ↦ (le_total u r₀).imp (fun h ↦ ⟨hu, h, h0⟩) (fun h ↦ ⟨hu, h, h0⟩),
        fun h ↦ h.elim (fun ⟨hu, _, h0⟩ ↦ ⟨hu, h0⟩) fun ⟨hu, _, h0⟩ ↦ ⟨hu, h0⟩⟩
    rw [hunion]; have h1 := (ncard_le_one_iff hS₁.finite).mpr fun hx hy ↦ hS₁ hx hy
    have h2 := (ncard_le_one_iff hS₂.finite).mpr fun hx hy ↦ hS₂ hx hy
    exact ⟨hS₁.finite.union hS₂.finite, (ncard_union_le S₁ S₂).trans (by omega)⟩

/-- On `[-1, 1]` with `n = 2`, `φ = ![1, u ↦ u ^ 3, u ↦ u ^ 4]` has at most `2` zeros for `c ≠ 0`
and at most `2` critical points (instead of `n - 1 = 1`), yet `v = ![1, 1, 3] > 0` admits two
distinct solutions `ξ₁ ≠ ξ₂` in `(-1, 1)`. -/
theorem videnskii_counterexample_deriv_n_zeros :
    let φ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun u ↦ u ^ 3, fun u ↦ u ^ 4]
    let v : Fin 3 → ℝ := ![1, 1, 3]
    (∀ k : Fin 3, ContDiffOn ℝ 1 (φ k) (Icc (-1) 1)) ∧ (∀ j : Fin 3, 0 < v j) ∧
      (∀ c : Fin 3 → ℝ, c ≠ 0 → {u ∈ Icc (-1) 1 | videnskiiCombo φ c u = 0}.Finite ∧
        {u ∈ Icc (-1) 1 | videnskiiCombo φ c u = 0}.ncard ≤ 2) ∧
      (∀ c : Fin 3 → ℝ, (∃ u ∈ Icc (-1) 1, deriv (videnskiiCombo φ c) u ≠ 0) →
        {u ∈ Icc (-1) 1 | deriv (videnskiiCombo φ c) u = 0}.Finite ∧
          {u ∈ Icc (-1) 1 | deriv (videnskiiCombo φ c) u = 0}.ncard ≤ 2) ∧
      ∃ ξ₁ ∈ Ioo (-1 : ℝ) 1, ∃ c₁ : Fin 3 → ℝ, ∃ ξ₂ ∈ Ioo (-1 : ℝ) 1, ∃ c₂ : Fin 3 → ℝ,
        ξ₁ ≠ ξ₂ ∧
          (∀ j : Fin 3, videnskiiCombo φ c₁ (![-1, ξ₁, 1] j) = (-1 : ℝ) ^ (j : ℕ) * v j) ∧
          deriv (videnskiiCombo φ c₁) ξ₁ = 0 ∧
          (∀ j : Fin 3, videnskiiCombo φ c₂ (![-1, ξ₂, 1] j) = (-1 : ℝ) ^ (j : ℕ) * v j) ∧
          deriv (videnskiiCombo φ c₂) ξ₂ = 0 := by
  dsimp only; let φ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun u ↦ u ^ 3, fun u ↦ u ^ 4]
  refine ⟨fun k ↦ by fin_cases k <;>
    first | exact contDiff_const.contDiffOn | exact (contDiff_id.pow _).contDiffOn,
    fun j ↦ by fin_cases j <;> norm_num, quartic_combo_roots_le_two, fun c ⟨u₀, _, hne⟩ ↦ ?_, ?_⟩
  · have hc12 : ¬ (c 1 = 0 ∧ c 2 = 0) := fun ⟨hc1, hc2⟩ ↦
      hne (by rw [(hasDerivAt_quartic_combo c u₀).deriv, hc1, hc2]; ring)
    let r₀ : ℝ := -3 * c 1 / (4 * c 2)
    have hsub : {u ∈ Icc (-1) 1 | deriv (videnskiiCombo φ c) u = 0} ⊆ ({0, r₀} : Set ℝ) := by
      rintro u ⟨_, hu⟩; rw [(hasDerivAt_quartic_combo c u).deriv] at hu
      simp only [mem_insert_iff, mem_singleton_iff]
      by_cases hu0 : u = 0; · exact Or.inl hu0
      · right; have hlin : 3 * c 1 + 4 * c 2 * u = 0 :=
          (mul_eq_zero.mp (show u ^ 2 * (3 * c 1 + 4 * c 2 * u) = 0 by linarith)).resolve_left
            (pow_ne_zero 2 hu0)
        by_cases hc2 : c 2 = 0
        · rw [hc2] at hlin; exact False.elim (hc12 ⟨by linarith, hc2⟩)
        · dsimp [r₀]; field_simp; linarith
    have hfin : ({0, r₀} : Set ℝ).Finite := (finite_singleton r₀).insert 0
    exact ⟨hfin.subset hsub,
      (ncard_le_ncard hsub hfin).trans ((ncard_insert_le 0 {r₀}).trans (by simp))⟩
  · have hcont : ContinuousOn (fun u : ℝ ↦ u ^ 4 + 12 * u + 3) (Icc (-1) 0) :=
      (((continuous_pow 4).add (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn
    obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont
      (by norm_num : (0 : ℝ) ∈ Icc ((-1 : ℝ) ^ 4 + 12 * (-1) + 3) ((0 : ℝ) ^ 4 + 12 * 0 + 3))
    have hu₂_gt : -1 < u₂ := lt_of_le_of_ne hu₂_mem.1 fun h ↦ by subst h; norm_num at hu₂_eq
    have hu₂_lt : u₂ < 0 := lt_of_le_of_ne hu₂_mem.2 fun h ↦ by subst h; norm_num at hu₂_eq
    have hu₂_ne : u₂ ≠ 0 := hu₂_lt.ne; dsimp only at hu₂_eq
    let c₂ : Fin 3 → ℝ := ![-1 - u₂ ^ 3 / 4, 1, -3 / (4 * u₂)]
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ![-1, 1, 3], u₂, ⟨hu₂_gt, hu₂_lt.trans zero_lt_one⟩,
      c₂, hu₂_ne.symm, fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_three]; norm_num,
      by rw [(hasDerivAt_quartic_combo _ _).deriv]; simp,
      fun j ↦ by fin_cases j <;> (simp [c₂, Fin.sum_univ_three]; field_simp; linarith), ?_⟩
    rw [(hasDerivAt_quartic_combo c₂ u₂).deriv]
    change 3 * 1 * u₂ ^ 2 + 4 * (-3 / (4 * u₂)) * u₂ ^ 3 = 0; field_simp; ring

/-- On `[0, 1]` with `n = 2`, `1, x, x ^ 2`, and `v = ![1, 1, 1] > 0`, no solution satisfies
`deriv P (ξ k) = 0` for `1 ≤ k ≤ n` (including `k = 2`), showing `1 ≤ k ≤ n - 1` is required. -/
theorem videnskii_counterexample_all_interior_index_typo :
    let φ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, id, fun x ↦ x ^ 2]
    let v : Fin 3 → ℝ := ![1, 1, 1]
    IsVidenskiiChebyshevSystem 0 1 φ ∧ (∀ j : Fin 3, 0 < v j) ∧
      ¬ ∃ ξ : Fin 3 → ℝ, ∃ c : Fin 3 → ℝ, ξ 0 = 0 ∧ ξ 2 = 1 ∧ StrictMono ξ ∧
        (∀ j : Fin 3, videnskiiCombo φ c (ξ j) = (-1 : ℝ) ^ (j : ℕ) * v j) ∧
        (∀ k : Fin 3, 1 ≤ (k : ℕ) → deriv (videnskiiCombo φ c) (ξ k) = 0) := by
  dsimp only; refine ⟨quad_basis_eq_monomials ▸ isVidenskiiChebyshevSystem_monomials 2 zero_lt_one,
    fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  rintro ⟨ξ, c, hξ0, hξ2, -, hval, hder⟩
  have h0 : c 0 = 1 := by have := hval 0; rw [hξ0] at this; simpa [Fin.sum_univ_three] using this
  have h1 : c 0 + c 1 * ξ 1 + c 2 * ξ 1 ^ 2 = -1 := by simpa [Fin.sum_univ_three] using hval 1
  have h2 : c 0 + c 1 + c 2 = 1 := by
    have := hval 2; rw [hξ2] at this; simpa [Fin.sum_univ_three] using this
  have hd2 := hder 2 (by decide); rw [hξ2, deriv_quad_combo] at hd2
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  rw [h0, hc1, hc2] at h1; linarith

/-! ### 3. Invariance of Domain Criterion, Parameter Domain, and Coefficient Map -/

/-- A continuous locally injective map from an open subset `Ω ⊆ ℝ^m` into `ℝ^m` is a local
homeomorphism. -/
theorem isLocalHomeomorph_of_locally_injOn {m : ℕ} {Ω : Set (Fin m → ℝ)}
    (hΩ : IsOpen Ω) {Ψ : Ω → (Fin m → ℝ)} (hΨ : Continuous Ψ)
    (hloc : ∀ x : Ω, ∃ V : Set Ω, IsOpen V ∧ x ∈ V ∧ InjOn Ψ V) : IsLocalHomeomorph Ψ := by
  classical
  refine IsLocalHomeomorph.mk Ψ fun x₀ ↦ ?_
  obtain ⟨V, hV_open, hx₀V, hV_inj⟩ := hloc x₀; have : Nonempty V := ⟨⟨x₀, hx₀V⟩⟩
  let U : Set (Fin m → ℝ) := Subtype.val '' V
  have hU_open : IsOpen U := hΩ.isOpenMap_subtype_val V hV_open
  have hU_sub : U ⊆ Ω := by rintro _ ⟨y, -, rfl⟩; exact y.2
  let Ψ_ext : (Fin m → ℝ) → (Fin m → ℝ) := fun w ↦ if hw : w ∈ Ω then Ψ ⟨w, hw⟩ else 0
  have hΨ_ext_eq : Ω.domRestrict Ψ_ext = Ψ := by ext y k; simp [Ψ_ext]
  have hΨ_ext_cont : ContinuousOn Ψ_ext U :=
    (continuousOn_iff_continuous_domRestrict.mpr (hΨ_ext_eq ▸ hΨ)).mono hU_sub
  have hΨ_ext_inj : InjOn Ψ_ext U := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
    simp only [Ψ_ext, y₁.2, y₂.2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (hV_inj hy₁ hy₂ heq)
  have h_emb_U := hU_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
    hΨ_ext_cont hΨ_ext_inj (rfl : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Fin m → ℝ))
  have hmem : ∀ u : U, (⟨u.1, hU_sub u.2⟩ : Ω) ∈ V := fun u ↦ by
    obtain ⟨y, hy, hyu⟩ := u.2; rwa [← (Subtype.ext hyu : y = ⟨u.1, hU_sub u.2⟩)]
  let eVU : V ≃ₜ U :=
    { toFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩, invFun := fun u ↦ ⟨⟨u.1, hU_sub u.2⟩, hmem u⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk (fun u : U ↦ hU_sub u.2)).subtype_mk hmem }
  let g : V → (Fin m → ℝ) := fun y ↦ Ψ y.1
  have hg_eq : g = U.domRestrict Ψ_ext ∘ eVU := by ext y k; simp [g, eVU, Set.domRestrict, Ψ_ext]
  let e₁ := hV_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → Ω)
  let e₂ := (hg_eq ▸ h_emb_U.comp eVU.isOpenEmbedding).toOpenPartialHomeomorph g
  refine ⟨e₁.symm.trans e₂, by simp [e₁, e₂, hx₀V], fun y hy ↦ ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, e₁, e₂,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
    OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Subtype.range_coe_subtype, ofPred_mem_eq] at hy
  simp only [OpenPartialHomeomorph.coe_trans, comp_apply, e₂,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply, g]
  exact congrArg Ψ (e₁.right_inv (by simp [e₁, hy])).symm

/-- Predicate identifying the fixed interior node indices `1 ≤ j < i` or `i + r ≤ j` in
`Fin n`. -/
def isFixedInteriorFin {n : ℕ} (i r : ℕ) (j : Fin n) : Prop :=
  (1 ≤ (j : ℕ) ∧ (j : ℕ) < i) ∨ i + r ≤ (j : ℕ)

/-- Unapplied unfolding equation for `isFixedInteriorFin`. -/
theorem isFixedInteriorFin_def {n : ℕ} (i r : ℕ) :
    isFixedInteriorFin i r = fun j : Fin n ↦ (1 ≤ (j : ℕ) ∧ (j : ℕ) < i) ∨ i + r ≤ (j : ℕ) := by
  rfl

/-- Characterization of `isFixedInteriorFin`. -/
@[simp, grind =]
theorem isFixedInteriorFin_iff {n : ℕ} {i r : ℕ} {j : Fin n} :
    isFixedInteriorFin i r j ↔ (1 ≤ (j : ℕ) ∧ (j : ℕ) < i) ∨ i + r ≤ (j : ℕ) := by
  rfl

/-- Parameter domain of vectors `(w₀, z₁, ..., zₙ)` where `0 < w₀`, `a < z₁ < ... < zₙ < b`,
and each fixed interior node `ξ₀ j` lies strictly between `zⱼ` and `zⱼ₊₁`. -/
def videnskiiDomain {n : ℕ} (_hn : 2 ≤ n) (i r : ℕ) (a b : ℝ)
    (ξ₀ : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {w | 0 < w 0 ∧ a < w (⟨0, by omega⟩ : Fin n).succ ∧
    StrictMono (fun m : Fin n ↦ w m.succ) ∧ w (⟨n - 1, by omega⟩ : Fin n).succ < b ∧
    ∀ j : Fin n, isFixedInteriorFin i r j →
      w j.castSucc < ξ₀ j.castSucc ∧ ξ₀ j.castSucc < w j.succ}

/-- Unapplied unfolding equation for `videnskiiDomain`. -/
theorem videnskiiDomain_def {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a b : ℝ)
    (ξ₀ : Fin (n + 1) → ℝ) :
    videnskiiDomain hn i r a b ξ₀ =
      {w | 0 < w 0 ∧ a < w (⟨0, by omega⟩ : Fin n).succ ∧
        StrictMono (fun m : Fin n ↦ w m.succ) ∧ w (⟨n - 1, by omega⟩ : Fin n).succ < b ∧
        ∀ j : Fin n, isFixedInteriorFin i r j →
          w j.castSucc < ξ₀ j.castSucc ∧ ξ₀ j.castSucc < w j.succ} := by
  rfl

/-- Membership characterization for `videnskiiDomain`. -/
@[grind =]
theorem mem_videnskiiDomain_iff {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {ξ₀ w : Fin (n + 1) → ℝ} :
    w ∈ videnskiiDomain hn i r a b ξ₀ ↔
      0 < w 0 ∧ a < w (⟨0, by omega⟩ : Fin n).succ ∧
        StrictMono (fun m : Fin n ↦ w m.succ) ∧ w (⟨n - 1, by omega⟩ : Fin n).succ < b ∧
        ∀ j : Fin n, isFixedInteriorFin i r j →
          w j.castSucc < ξ₀ j.castSucc ∧ ξ₀ j.castSucc < w j.succ := by
  rfl

private theorem convex_comb_lt {x₁ y₁ x₂ y₂ α β : ℝ} (h₁ : x₁ < y₁) (h₂ : x₂ < y₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) : α * x₁ + β * x₂ < α * y₁ + β * y₂ := by
  rcases eq_or_lt_of_le hα with rfl | _
  · obtain rfl : β = 1 := by linarith
    simpa using h₂
  · nlinarith

/-- The parameter domain `videnskiiDomain` is open in `Fin (n + 1) → ℝ`. -/
theorem videnskiiDomain_isOpen {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a b : ℝ)
    (ξ₀ : Fin (n + 1) → ℝ) : IsOpen (videnskiiDomain hn i r a b ξ₀) := by
  classical
  have h3 : IsOpen {w : Fin (n + 1) → ℝ | StrictMono (fun m : Fin n ↦ w m.succ)} := by
    rw [show {w : Fin (n + 1) → ℝ | StrictMono (fun m : Fin n ↦ w m.succ)} =
      ⋂ m₁ : Fin n, ⋂ m₂ : {m₂ : Fin n // m₁ < m₂}, {w | w m₁.succ < w m₂.1.succ} by
        ext w; simp [StrictMono]]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have h5 : IsOpen {w : Fin (n + 1) → ℝ | ∀ j : Fin n, isFixedInteriorFin i r j →
      w j.castSucc < ξ₀ j.castSucc ∧ ξ₀ j.castSucc < w j.succ} := by
    rw [show {w : Fin (n + 1) → ℝ | ∀ j : Fin n, isFixedInteriorFin i r j →
      w j.castSucc < ξ₀ j.castSucc ∧ ξ₀ j.castSucc < w j.succ} =
        ⋂ j : {j : Fin n // isFixedInteriorFin i r j},
          {w | w j.1.castSucc < ξ₀ j.1.castSucc ∧ ξ₀ j.1.castSucc < w j.1.succ} by ext w; simp]
    exact isOpen_iInter_of_finite fun _ ↦ (isOpen_lt (continuous_apply _) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply _))
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply _)).inter
      (h3.inter ((isOpen_lt (continuous_apply _) continuous_const).inter h5)))

/-- The parameter domain `videnskiiDomain` is convex in `Fin (n + 1) → ℝ`. -/
theorem videnskiiDomain_convex {n : ℕ} (hn : 2 ≤ n) (i r : ℕ) (a b : ℝ)
    (ξ₀ : Fin (n + 1) → ℝ) : Convex ℝ (videnskiiDomain hn i r a b ξ₀) := by
  intro w₁ hw₁ w₂ hw₂ α β hα hβ hαβ
  have hc (u : ℝ) : α * u + β * u = u := by linear_combination u * hαβ
  refine ⟨by simpa [hαβ] using convex_comb_lt hw₁.1 hw₂.1 hα hβ hαβ,
    by simpa [hc a] using convex_comb_lt hw₁.2.1 hw₂.2.1 hα hβ hαβ,
    fun _ _ hm ↦ convex_comb_lt (hw₁.2.2.1 hm) (hw₂.2.2.1 hm) hα hβ hαβ,
    by simpa [hc b] using convex_comb_lt hw₁.2.2.2.1 hw₂.2.2.2.1 hα hβ hαβ, fun j hj ↦
      ⟨by simpa [hc _] using convex_comb_lt (hw₁.2.2.2.2 j hj).1 (hw₂.2.2.2.2 j hj).1 hα hβ hαβ,
       by simpa [hc _] using convex_comb_lt (hw₁.2.2.2.2 j hj).2 (hw₂.2.2.2.2 j hj).2 hα hβ hαβ⟩⟩

/-- When the outer fixed nodes satisfy `a = ξ₀ 0 < ... < ξ₀ (i - 1) < ξ₀ (i + r) < ... < ξ₀ n = b`,
`videnskiiDomain` is nonempty. -/
theorem videnskiiDomain_nonempty {n i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hir : i + r ≤ n)
    {a b : ℝ} {ξ₀ : Fin (n + 1) → ℝ} (hξa : ξ₀ 0 = a) (hξb : ξ₀ (Fin.last n) = b)
    (hξ_mono : ∀ j k : Fin (n + 1), ((j : ℕ) < i ∨ i + r ≤ (j : ℕ)) →
      ((k : ℕ) < i ∨ i + r ≤ (k : ℕ)) → j < k → ξ₀ j < ξ₀ k) :
    (videnskiiDomain (by omega : 2 ≤ n) i r a b ξ₀).Nonempty := by
  have hξ_le {j k : Fin (n + 1)} (hj : (j : ℕ) < i ∨ i + r ≤ (j : ℕ))
      (hk : (k : ℕ) < i ∨ i + r ≤ (k : ℕ)) (h : j ≤ k) : ξ₀ j ≤ ξ₀ k :=
    (eq_or_lt_of_le h).elim (fun e ↦ by rw [e]) fun hlt ↦ (hξ_mono j k hj hk hlt).le
  let L : ℝ := ξ₀ ⟨i - 1, by omega⟩; let R : ℝ := ξ₀ ⟨i + r, by omega⟩
  have hLR : L < R := hξ_mono ⟨i - 1, by omega⟩ ⟨i + r, by omega⟩
    (Or.inl (by simp; omega)) (Or.inr (by simp)) (Fin.mk_lt_mk.mpr (by omega))
  let ξf : Fin (n + 1) → ℝ := fun j ↦ if (j : ℕ) < i ∨ i + r ≤ (j : ℕ) then ξ₀ j
    else L + (((j : ℕ) - (i - 1) : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) * (R - L)
  have hξf_mov (j : Fin (n + 1)) (hj : ¬ ((j : ℕ) < i ∨ i + r ≤ (j : ℕ))) :
      L < ξf j ∧ ξf j < R := by
    simp only [ξf, hj, ↓reduceIte]; have hden : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hd0 := div_pos (by exact_mod_cast (by omega : 0 < (j : ℕ) - (i - 1)) :
      (0 : ℝ) < (((j : ℕ) - (i - 1) : ℕ) : ℝ)) hden
    have hd1 := (div_lt_one hden).mpr (by exact_mod_cast (by omega : (j : ℕ) - (i - 1) < r + 1) :
      (((j : ℕ) - (i - 1) : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ))
    exact ⟨by nlinarith, by nlinarith⟩
  have hξf_mono : StrictMono ξf := fun j₁ j₂ hlt ↦ by
    have hj_lt : (j₁ : ℕ) < (j₂ : ℕ) := Fin.lt_def.mp hlt
    by_cases h1 : (j₁ : ℕ) < i ∨ i + r ≤ (j₁ : ℕ) <;>
      by_cases h2 : (j₂ : ℕ) < i ∨ i + r ≤ (j₂ : ℕ)
    · simp only [ξf, h1, h2, ↓reduceIte]; exact hξ_mono j₁ j₂ h1 h2 hlt
    · simp only [ξf, h1, ↓reduceIte]; exact (hξ_le h1 (Or.inl (by simp; omega))
        (Fin.le_iff_val_le_val.mpr (by simp; omega))).trans_lt (hξf_mov j₂ h2).1
    · simp only [ξf, h2, ↓reduceIte]; exact (hξf_mov j₁ h1).2.trans_le
        (hξ_le (Or.inr (by simp)) h2 (Fin.le_iff_val_le_val.mpr (by simp; omega)))
    · simp only [ξf, h1, h2, ↓reduceIte]
      have hdiv := div_lt_div_of_pos_right (by exact_mod_cast (by omega :
        (j₁ : ℕ) - (i - 1) < (j₂ : ℕ) - (i - 1)) :
        (((j₁ : ℕ) - (i - 1) : ℕ) : ℝ) < (((j₂ : ℕ) - (i - 1) : ℕ) : ℝ))
        (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))
      nlinarith
  let z₀ : Fin n → ℝ := fun m ↦ (ξf m.castSucc + ξf m.succ) / 2
  have hz_mid (m : Fin n) : ξf m.castSucc < z₀ m ∧ z₀ m < ξf m.succ := by
    have := hξf_mono m.castSucc_lt_succ; exact ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  refine ⟨Fin.cases 1 z₀, zero_lt_one, ?_, fun m₁ m₂ hm ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · simp only [Fin.cases_succ]
    exact (show ξf 0 = a by simp [ξf, show (0 : ℕ) < i by omega, hξa]) ▸ (hz_mid ⟨0, by omega⟩).1
  · simp only [Fin.cases_succ]; exact ((hz_mid m₁).2.trans_le (hξf_mono.monotone
      (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hm))))).trans (hz_mid m₂).1
  · simp only [Fin.cases_succ]
    have hlast : ξf (Fin.last n) = b := by simp [ξf, hir, hξb]
    exact (hz_mid ⟨n - 1, by omega⟩).2.trans_eq (by rw [show (⟨n - 1, by omega⟩ : Fin n).succ =
      Fin.last n from Fin.ext (by simp [Fin.last]; omega), hlast])
  · have hj_pos : 1 ≤ (j : ℕ) := by rcases hj with ⟨h, -⟩ | h <;> omega
    have hj_fix : (j.castSucc : ℕ) < i ∨ i + r ≤ (j.castSucc : ℕ) := by
      simp only [Fin.val_castSucc]; rcases hj with ⟨-, h⟩ | h <;> omega
    have hprev : j.castSucc = (⟨(j : ℕ) - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [hprev]; simp only [Fin.cases_succ, ← hprev, ← show ξf j.castSucc = ξ₀ j.castSucc by
      simp only [ξf, hj_fix, ↓reduceIte]]
    exact ⟨(hprev ▸ (hz_mid ⟨(j : ℕ) - 1, by omega⟩).2), (hz_mid j).1⟩

/-- The `(n + 1)`-tuple of interpolation nodes `(a, z₁, ..., zₙ)` formed from `w ∈ ℝ^{n+1}`. -/
def zeroNodes {n : ℕ} (a : ℝ) (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases a (fun m : Fin n ↦ w m.succ)

/-- Unapplied unfolding equation for `zeroNodes`. -/
theorem zeroNodes_def {n : ℕ} (a : ℝ) (w : Fin (n + 1) → ℝ) :
    zeroNodes a w = Fin.cases a (fun m : Fin n ↦ w m.succ) := by rfl

/-- Pointwise evaluation of `zeroNodes`. -/
@[simp, grind =]
theorem zeroNodes_apply {n : ℕ} (a : ℝ) (w : Fin (n + 1) → ℝ) (p : Fin (n + 1)) :
    zeroNodes a w p = Fin.cases a (fun m : Fin n ↦ w m.succ) p := by rfl

/-- Collocation matrix `[φ k (zeroNodes a w p)]` for `a` and the `n` zero nodes. -/
def evalMat {n : ℕ} (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun p k ↦ φ k (zeroNodes a w p)

/-- Unapplied unfolding equation for `evalMat`. -/
theorem evalMat_def {n : ℕ} (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ) (w : Fin (n + 1) → ℝ) :
    evalMat a φ w = fun p k ↦ φ k (zeroNodes a w p) := by rfl

/-- Entry evaluation of `evalMat`. -/
theorem evalMat_apply {n : ℕ} (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ) (w : Fin (n + 1) → ℝ)
    (p k : Fin (n + 1)) : evalMat a φ w p k = φ k (zeroNodes a w p) := by rfl

/-- Right-hand side vector `(w 0, 0, ..., 0)` imposing `P(a) = w 0` and `P(zₘ) = 0`. -/
def rhsVec {n : ℕ} (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := Fin.cases (w 0) (fun _ ↦ 0)

/-- Unapplied unfolding equation for `rhsVec`. -/
theorem rhsVec_def {n : ℕ} (w : Fin (n + 1) → ℝ) :
    rhsVec w = Fin.cases (w 0) (fun _ ↦ 0) := by rfl

/-- Pointwise evaluation of `rhsVec`. -/
@[simp, grind =]
theorem rhsVec_apply {n : ℕ} (w : Fin (n + 1) → ℝ) (p : Fin (n + 1)) :
    rhsVec w p = Fin.cases (w 0) (fun _ ↦ 0) p := by rfl

/-- Unique coefficient vector `c` solving `P(a) = w 0` and `P(zₘ) = 0` for `m : Fin n`. -/
def comboCoeff {n : ℕ} (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := (evalMat a φ w)⁻¹.mulVec (rhsVec w)

/-- Unapplied unfolding equation for `comboCoeff`. -/
theorem comboCoeff_def {n : ℕ} (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ) (w : Fin (n + 1) → ℝ) :
    comboCoeff a φ w = (evalMat a φ w)⁻¹.mulVec (rhsVec w) := by rfl

/-- On `videnskiiDomain`, the extended zero nodes `zeroNodes a w` are strictly increasing. -/
theorem zeroNodes_strictMono {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {ξ₀ w : Fin (n + 1) → ℝ} (hw : w ∈ videnskiiDomain hn i r a b ξ₀) :
    StrictMono (zeroNodes a w) := fun p₁ p₂ hp ↦ by
  cases p₁ using Fin.cases <;> cases p₂ using Fin.cases
  · exact absurd hp (lt_irrefl _)
  · exact hw.2.1.trans_le (hw.2.2.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  · exact absurd hp (not_lt_of_gt (Fin.succ_pos _))
  · exact hw.2.2.1 (Fin.succ_lt_succ_iff.mp hp)

/-- Every node in `zeroNodes a w` belongs to `[a, b]` when `w ∈ videnskiiDomain` and `a < b`. -/
theorem zeroNodes_mem_Icc {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ} (hab : a < b)
    {ξ₀ w : Fin (n + 1) → ℝ} (hw : w ∈ videnskiiDomain hn i r a b ξ₀) (p : Fin (n + 1)) :
    zeroNodes a w p ∈ Icc a b := by
  refine ⟨by simpa [zeroNodes] using (zeroNodes_strictMono hw).monotone (Fin.zero_le p), ?_⟩
  cases p using Fin.cases with
  | zero => exact hab.le
  | succ m => exact (hw.2.2.1.monotone (Fin.le_iff_val_le_val.mpr
      (show (m : ℕ) ≤ n - 1 by omega))).trans hw.2.2.2.1.le

/-- Each interior zero node `w m.succ` lies in `[a, b]` when `w ∈ videnskiiDomain` and `a < b`. -/
theorem succ_mem_Icc {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ} (hab : a < b)
    {ξ₀ w : Fin (n + 1) → ℝ} (hw : w ∈ videnskiiDomain hn i r a b ξ₀) (m : Fin n) :
    w m.succ ∈ Icc a b := by simpa [zeroNodes] using zeroNodes_mem_Icc hab hw m.succ

private theorem evalMat_mulVec {n : ℕ} (a : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (w c : Fin (n + 1) → ℝ) (p : Fin (n + 1)) :
    (evalMat a φ w).mulVec c p = videnskiiCombo φ c (zeroNodes a w p) := by
  simp [evalMat, Matrix.mulVec, dotProduct, mul_comm]

private theorem evalMat_det_ne_zero {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ w : Fin (n + 1) → ℝ} (hw : w ∈ videnskiiDomain hn i r a b ξ₀) :
    (evalMat a φ w).det ≠ 0 := fun hdet ↦ by
  obtain ⟨c, hc_ne, hc_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hc_ne (eq_zero_of_videnskiiCombo_eq_zero_at_nodes hφ (zeroNodes_strictMono hw).injective
    (zeroNodes_mem_Icc hφ.1 hw) fun p ↦ by rw [← evalMat_mulVec, hc_eq, Pi.zero_apply])

/-- On `videnskiiDomain`, `comboCoeff a φ w` is nonzero, attains `w 0` at `a`, and vanishes at
every `w m.succ`. -/
theorem comboCoeff_spec {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ)
    {ξ₀ w : Fin (n + 1) → ℝ} (hw : w ∈ videnskiiDomain hn i r a b ξ₀) :
    videnskiiCombo φ (comboCoeff a φ w) a = w 0 ∧
      (∀ m : Fin n, videnskiiCombo φ (comboCoeff a φ w) (w m.succ) = 0) ∧
      comboCoeff a φ w ≠ 0 := by
  have hmul : (evalMat a φ w).mulVec (comboCoeff a φ w) = rhsVec w := by
    rw [comboCoeff, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (evalMat_det_ne_zero hφ hw).isUnit, Matrix.one_mulVec]
  have ha : videnskiiCombo φ (comboCoeff a φ w) a = w 0 := by
    simpa [evalMat_mulVec, zeroNodes, rhsVec] using congrFun hmul 0
  refine ⟨ha, fun m ↦ by simpa [evalMat_mulVec, zeroNodes, rhsVec] using congrFun hmul m.succ,
    fun hc0 ↦ hw.1.ne' (by rw [← ha, hc0, videnskiiCombo_zero])⟩

/-- The coefficient map `w ↦ comboCoeff a φ w` is continuous on `videnskiiDomain`. -/
theorem continuous_comboCoeff {n : ℕ} {hn : 2 ≤ n} {i r : ℕ} {a b : ℝ}
    {φ : Fin (n + 1) → ℝ → ℝ} (hφ : IsVidenskiiChebyshevSystem a b φ) {ξ₀ : Fin (n + 1) → ℝ} :
    Continuous (fun x : videnskiiDomain hn i r a b ξ₀ ↦ comboCoeff a φ x.1) := by
  have hnode (p : Fin (n + 1)) :
      Continuous (fun x : videnskiiDomain hn i r a b ξ₀ ↦ zeroNodes a x.1 p) := by
    cases p using Fin.cases with
    | zero => exact continuous_const
    | succ m =>
      simp only [zeroNodes, Fin.cases_succ]
      exact (continuous_apply m.succ).comp continuous_subtype_val
  have hmat : Continuous (fun x : videnskiiDomain hn i r a b ξ₀ ↦ evalMat a φ x.1) :=
    continuous_matrix fun p k ↦
      (hφ.2.1 k).continuousOn.comp_continuous (hnode p) fun x ↦ zeroNodes_mem_Icc hφ.1 x.2 p
  have hinv : Continuous (fun x : videnskiiDomain hn i r a b ξ₀ ↦ (evalMat a φ x.1)⁻¹) := by
    rw [show (fun x : videnskiiDomain hn i r a b ξ₀ ↦ (evalMat a φ x.1)⁻¹) = fun x ↦
      ((evalMat a φ x.1).det)⁻¹ • (evalMat a φ x.1).adjugate by ext; simp [Matrix.inv_def]]
    exact (hmat.matrix_det.inv₀ fun x ↦ evalMat_det_ne_zero hφ x.2).smul hmat.matrix_adjugate
  refine hinv.matrix_mulVec (continuous_pi fun p ↦ ?_)
  cases p using Fin.cases with
  | zero =>
    simp only [rhsVec, Fin.cases_zero]; exact (continuous_apply 0).comp continuous_subtype_val
  | succ _ => simp only [rhsVec, Fin.cases_succ]; exact continuous_const

end Papers.arxiv_2112_11029
