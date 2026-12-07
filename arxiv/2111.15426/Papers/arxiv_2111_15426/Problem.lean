module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Darbon, Gabriel P. Langlois,
   "Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual
   hybrid gradient algorithms", arXiv:2111.15426, https://arxiv.org/abs/2111.15426. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Sparse Logistic Regression: Binary Entropy Conjugate, KL Bregman Divergence, and Norms

Formalizes the coordinate $\ell_1$ norm, the scalar logistic loss and its binary negative entropy
Fenchel conjugate $\psi$, the Kullback–Leibler Bregman divergence $D_H$ with its Bregman identity
and three-point identity, the Euclidean and repaired $4/m$ $\ell_1$-Pinsker strong-convexity
bounds on $[0, 1]^m$, and the induced $\ell_1 \to \ell_2$ matrix operator norm
$\|A\|_{\mathrm{op}}$.

## Main declarations

- `Papers.arxiv_2111_15426.l1Norm`, `Papers.arxiv_2111_15426.logisticLoss1D`,
  `Papers.arxiv_2111_15426.binaryNegEntropy1D`, `Papers.arxiv_2111_15426.psiFun`,
  `Papers.arxiv_2111_15426.psiFunReal`, `Papers.arxiv_2111_15426.gradPsi`: coordinate
  $\ell_1$ norm, scalar logistic loss, binary negative entropy, its coordinatewise sum $\psi$, and
  its gradient $\nabla\psi$ on $(0, 1)^m$.
- `Papers.arxiv_2111_15426.fenchelConjugate_logisticLoss1D`,
  `Papers.arxiv_2111_15426.fenchelConjugate_sum_logisticLoss`,
  `Papers.arxiv_2111_15426.sum_logisticLoss_eq_sSup`,
  `Papers.arxiv_2111_15426.mem_subdifferential_psiFun_iff_eq_gradPsi`: exact Fenchel
  conjugates and variational supremum representation of the logistic log-sum-exp loss.
- `Papers.arxiv_2111_15426.klBregmanDiv`, `Papers.arxiv_2111_15426.klBregmanDivReal`,
  `Papers.arxiv_2111_15426.klBregmanDivReal_eq_sum_log`,
  `Papers.arxiv_2111_15426.klBregmanDivReal_eq_bregman`,
  `Papers.arxiv_2111_15426.klBregmanDivReal_three_point`: KL Bregman divergence on $[0, 1]^m$,
  Bregman formula $\psi(s) - \psi(s') - \langle s - s', \nabla\psi(s')\rangle$, and three-point
  identity.
- `Papers.arxiv_2111_15426.two_mul_norm_sq_le_klBregmanDivReal`,
  `Papers.arxiv_2111_15426.two_div_m_mul_l1Norm_sq_le_klBregmanDivReal`,
  `Papers.arxiv_2111_15426.isStronglyConvexWrt_psiFunReal`: Euclidean and repaired $4/m$
  $\ell_1$-Pinsker strong-convexity bounds for $D_H$ and $\psi$ on $[0, 1]^m$.
- `Papers.arxiv_2111_15426.matOpNorm`,
  `Papers.arxiv_2111_15426.sSup_norm_adjoint_eq_matOpNorm`: induced $\ell_1 \to \ell_2$ matrix
  operator norm $\|A\|_{\mathrm{op}} = \max_i \|x_i\|_2$.

## Source correspondence

- `2_methodology.tex`, Section 3:
  Eq. (2) (`klBregmanDiv`), Eq. (3) (`psiFun`,
  `fenchelConjugate_sum_logisticLoss`), Eq. (7) (`klBregmanDivReal_eq_bregman`),
  repaired Pinsker bound (`two_div_m_mul_l1Norm_sq_le_klBregmanDivReal`), and
  Eq. (8) (`matOpNorm`, `sSup_norm_adjoint_eq_matOpNorm`).

## Formalization Notes

See `README.md#formalization-notes` (Section 3, unnumbered Pinsker inequality: the sharp
modulus on $[0, 1]^m$ with respect to $\|\cdot\|_1$ is $4/m$, giving
$D_H(s, s') \ge (2/m)\|s - s'\|_1^2$).
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

/-! ### 1. Coordinate $\ell_1$ norm and scalar logistic / binary-entropy functions -/

section ScalarDefs

/-- Coordinate $\ell_1$ norm $\|x\|_1 = \sum_i |x_i|$ on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def l1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, |x i|

/-- Definitional unfolding of `l1Norm`. -/
lemma l1Norm_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    l1Norm x = ∑ i : ι, |x i| := rfl

@[simp, grind =]
lemma l1Norm_zero {ι : Type*} [Fintype ι] : l1Norm (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [l1Norm_def]

@[simp, grind =]
lemma l1Norm_neg {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

lemma l1Norm_nonneg {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

lemma l1Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : EuclideanSpace ℝ ι) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    ← Finset.mul_sum]

lemma l1Norm_eq_weightedL1 {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    l1Norm x = Optimization.weightedL1 1 x := by
  rw [l1Norm_def, Optimization.weightedL1_def, one_mul]

/-- The $\ell_1$ norm dominates the Euclidean $\ell_2$ norm on `EuclideanSpace ℝ ι`. -/
lemma norm_le_l1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ l1Norm x := by
  rw [← sq_le_sq₀ (norm_nonneg x) (l1Norm_nonneg x), EuclideanSpace.real_norm_sq_eq, l1Norm_def]
  have hterm : ∀ i : ι, (x i) ^ 2 = |x i| * |x i| := fun i ↦ by rw [← sq_abs, sq]
  calc
    ∑ i : ι, (x i) ^ 2 ≤ ∑ i : ι, |x i| * (∑ j : ι, |x j|) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hterm]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i))
        (abs_nonneg (x i))
    _ = (∑ i : ι, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Cauchy–Schwarz inequality linking $\ell_1$ and $\ell_2$ norms:
$\|x\|_1^2 \le |\iota| \cdot \|x\|_2^2$ on `EuclideanSpace ℝ ι`. -/
lemma l1Norm_sq_le_card_mul_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    l1Norm x ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
  rw [l1Norm_def, EuclideanSpace.real_norm_sq_eq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
  simpa [sq_abs] using h

/-- Scalar logistic loss $u \mapsto \log(1 + \exp(u))$. -/
@[expose] noncomputable def logisticLoss1D (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp u)

/-- Definitional unfolding of `logisticLoss1D`. -/
lemma logisticLoss1D_def (u : ℝ) : logisticLoss1D u = Real.log (1 + Real.exp u) := rfl

lemma logisticLoss1D_pos (u : ℝ) : 0 < logisticLoss1D u :=
  Real.log_pos (by linarith [Real.exp_pos u])

lemma hasDerivAt_logisticLoss1D (u : ℝ) :
    HasDerivAt logisticLoss1D (Real.sigmoid u) u :=
  Real.hasDerivAt_log_one_add_exp u

lemma differentiable_logisticLoss1D : Differentiable ℝ logisticLoss1D :=
  fun u ↦ (hasDerivAt_logisticLoss1D u).differentiableAt

@[continuity, fun_prop]
lemma continuous_logisticLoss1D : Continuous logisticLoss1D :=
  differentiable_logisticLoss1D.continuous

lemma convexOn_logisticLoss1D : ConvexOn ℝ Set.univ logisticLoss1D := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ (f' := Real.sigmoid)
    (f'' := fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u))
    continuous_logisticLoss1D.continuousOn ?_ ?_ ?_
  · exact (fun _ _ ↦ (hasDerivAt_logisticLoss1D _).hasDerivWithinAt)
  · exact (fun _ _ ↦ (Real.hasDerivAt_sigmoid _).hasDerivWithinAt)
  · intro u _
    exact mul_nonneg (Real.sigmoid_nonneg u) (sub_nonneg.mpr (Real.sigmoid_le_one u))

/-- Negative binary entropy $s \mapsto s \log s + (1 - s) \log(1 - s)$ with $0 \log 0 = 0$. -/
@[expose] noncomputable def binaryNegEntropy1D (s : ℝ) : ℝ :=
  s * Real.log s + (1 - s) * Real.log (1 - s)

/-- Definitional unfolding of `binaryNegEntropy1D`. -/
lemma binaryNegEntropy1D_def (s : ℝ) :
    binaryNegEntropy1D s = s * Real.log s + (1 - s) * Real.log (1 - s) := rfl

@[simp, grind =]
lemma binaryNegEntropy1D_zero : binaryNegEntropy1D 0 = 0 := by
  simp [binaryNegEntropy1D_def]

@[simp, grind =]
lemma binaryNegEntropy1D_one : binaryNegEntropy1D 1 = 0 := by
  simp [binaryNegEntropy1D_def]

lemma binaryNegEntropy1D_eq_neg_negMulLog (s : ℝ) :
    binaryNegEntropy1D s = -(Real.negMulLog s + Real.negMulLog (1 - s)) := by
  rw [binaryNegEntropy1D_def, Real.negMulLog, Real.negMulLog]
  ring

@[continuity, fun_prop]
lemma continuous_binaryNegEntropy1D : Continuous binaryNegEntropy1D := by
  have heq : binaryNegEntropy1D = fun s ↦ -(Real.negMulLog s + Real.negMulLog (1 - s)) :=
    funext binaryNegEntropy1D_eq_neg_negMulLog
  rw [heq]
  fun_prop

lemma strictConvexOn_binaryNegEntropy1D :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) binaryNegEntropy1D := by
  have h1 : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s : ℝ ↦ s * Real.log s) :=
    Real.strictConvexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  have h2 : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s : ℝ ↦ (1 - s) * Real.log (1 - s)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h1x : (1 - x) ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hx.2
    have h1y : (1 - y) ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hy.2
    have hne : (1 - x) ≠ (1 - y) := fun h ↦ hxy (by linarith)
    have hsc := Real.strictConvexOn_mul_log.2 h1x h1y hne ha hb hab
    have hcomb : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by nlinarith
    simp only [smul_eq_mul] at hsc ⊢
    rwa [hcomb] at hsc
  exact h1.add h2

lemma convexOn_binaryNegEntropy1D : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) binaryNegEntropy1D :=
  strictConvexOn_binaryNegEntropy1D.convexOn

lemma hasDerivAt_binaryNegEntropy1D {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt binaryNegEntropy1D (Real.log (s / (1 - s))) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log s + 1) s :=
    Real.hasDerivAt_mul_log hs0.ne'
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h2comp : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      (-(Real.log (1 - s) + 1)) s := by
    have hc := (Real.hasDerivAt_mul_log h1s.ne').comp s h2comp
    simpa [Function.comp_def] using hc
  have heq : binaryNegEntropy1D = fun x ↦ x * Real.log x + (1 - x) * Real.log (1 - x) :=
    funext binaryNegEntropy1D_def
  rw [heq]
  convert h1.add h2 using 1
  rw [Real.log_div hs0.ne' h1s.ne']
  ring

lemma binaryNegEntropy1D_sigmoid_sub (u : ℝ) :
    Real.sigmoid u * u - logisticLoss1D u = binaryNegEntropy1D (Real.sigmoid u) := by
  have hs0 : 0 < Real.sigmoid u := Real.sigmoid_pos u
  have hs1 : Real.sigmoid u < 1 := Real.sigmoid_lt_one u
  have h1s : 0 < 1 - Real.sigmoid u := sub_pos.mpr hs1
  have hu : u = Real.log (Real.sigmoid u) - Real.log (1 - Real.sigmoid u) := by
    rw [← Real.log_div hs0.ne' h1s.ne', Real.log_sigmoid_div_one_sub u]
  have hlog : logisticLoss1D u = -Real.log (1 - Real.sigmoid u) := by
    rw [logisticLoss1D_def]
    have hexp : 1 + Real.exp u = (1 - Real.sigmoid u)⁻¹ := by
      rw [Real.sigmoid_def, Real.exp_neg]
      have hpos : 0 < 1 + (Real.exp u)⁻¹ := by positivity
      field_simp [hpos.ne', (Real.exp_pos u).ne']
      ring
    rw [hexp, Real.log_inv]
  have lhs_eq : Real.sigmoid u * u - logisticLoss1D u =
      Real.sigmoid u * (Real.log (Real.sigmoid u) - Real.log (1 - Real.sigmoid u)) -
        (-Real.log (1 - Real.sigmoid u)) := by
    rw [← hu, hlog]
  rw [lhs_eq, binaryNegEntropy1D_def]
  ring

/-- **1D Fenchel conjugate of the logistic loss** `log (1 + exp u)`: equals `binaryNegEntropy1D s`
for `s ∈ [0, 1]` and `⊤` otherwise. -/
theorem fenchelConjugate_logisticLoss1D (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun u : ℝ ↦ (logisticLoss1D u : EReal)) s =
      if s ∈ Set.Icc (0 : ℝ) 1 then (binaryNegEntropy1D s : EReal) else ⊤ := by
  classical
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · rw [ite_eq_left hs]
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [binaryNegEntropy1D_zero]
      refine le_antisymm ?_ ?_
      · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, EReal.coe_zero]
        have hpos := (logisticLoss1D_pos u).le
        exact_mod_cast (by linarith : 0 * u - logisticLoss1D u ≤ 0)
      · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
        by_cases hbot : t = ⊥
        · subst hbot; exact bot_le
        · have hne_top : t ≠ ⊤ := (ht.trans (EReal.coe_lt_top 0)).ne
          have hcoe : (t.toReal : EReal) = t := EReal.coe_toReal hne_top hbot
          have hr : t.toReal < 0 := EReal.coe_lt_coe_iff.mp (by simpa [hcoe] using ht)
          have htend : Tendsto logisticLoss1D atBot (𝓝 0) := by
            have hsum : Tendsto (fun x : ℝ ↦ (1 : ℝ) + Real.exp x) atBot (𝓝 1) := by
              simpa using tendsto_const_nhds.add Real.tendsto_exp_atBot
            have hcomp : Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + Real.exp x) atBot (𝓝 0) := by
              simpa using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsum
            exact hcomp.congr fun x ↦ (logisticLoss1D_def x).symm
          obtain ⟨u, hu⟩ :=
            (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < -t.toReal))).exists
          refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) _ u 0)
          rw [← hcoe, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
          exact_mod_cast (by linarith : t.toReal ≤ 0 * u - logisticLoss1D u)
    · rcases hs.2.eq_or_lt with rfl | hs1
      · rw [binaryNegEntropy1D_one]
        refine le_antisymm ?_ ?_
        · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, EReal.coe_zero]
          have hle : u ≤ logisticLoss1D u := by
            rw [logisticLoss1D_def, ← Real.exp_le_exp, Real.exp_log (by positivity)]
            linarith [Real.exp_pos u]
          exact_mod_cast (by linarith : 1 * u - logisticLoss1D u ≤ 0)
        · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
          by_cases hbot : t = ⊥
          · subst hbot; exact bot_le
          · have hne_top : t ≠ ⊤ := (ht.trans (EReal.coe_lt_top 0)).ne
            have hcoe : (t.toReal : EReal) = t := EReal.coe_toReal hne_top hbot
            have hr : t.toReal < 0 := EReal.coe_lt_coe_iff.mp (by simpa [hcoe] using ht)
            have hid : ∀ u : ℝ, u - logisticLoss1D u = -Real.log (1 + Real.exp (-u)) := fun u ↦ by
              rw [logisticLoss1D_def]
              have hpos2 : 0 < 1 + Real.exp (-u) := by positivity
              have heq : 1 + Real.exp u = Real.exp u * (1 + Real.exp (-u)) := by
                rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
              rw [heq, Real.log_mul (Real.exp_pos u).ne' hpos2.ne', Real.log_exp]
              ring
            have htend : Tendsto (fun u : ℝ ↦ u - logisticLoss1D u) atTop (𝓝 0) := by
              have hsum : Tendsto (fun u : ℝ ↦ (1 : ℝ) + Real.exp (-u)) atTop (𝓝 1) := by
                simpa using
                  tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
              have hcomp : Tendsto (Real.log ∘ fun u : ℝ ↦ 1 + Real.exp (-u)) atTop (𝓝 0) := by
                simpa using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsum
              have hneg : Tendsto (fun u : ℝ ↦ -Real.log (1 + Real.exp (-u))) atTop (𝓝 0) := by
                simpa using hcomp.neg
              exact hneg.congr fun u ↦ (hid u).symm
            obtain ⟨u, hu⟩ := (htend.eventually (lt_mem_nhds hr)).exists
            refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) _ u 1)
            rw [← hcoe, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
            exact_mod_cast (by linarith : t.toReal ≤ 1 * u - logisticLoss1D u)
      · set u₀ := Real.log (s / (1 - s))
        have hs_eq : Real.sigmoid u₀ = s := Real.sigmoid_log_div_one_sub hs0 hs1
        have hderiv : HasDerivAt (fun u : ℝ ↦ logisticLoss1D u - s * u) 0 u₀ := by
          have hmul : HasDerivAt (fun u : ℝ ↦ s * u) s u₀ := by
            simpa using (hasDerivAt_id u₀).const_mul s
          have hd := (hasDerivAt_logisticLoss1D u₀).sub hmul
          rw [hs_eq, sub_self] at hd
          exact hd
        have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ logisticLoss1D u - s * u) :=
          convexOn_logisticLoss1D.sub ((LinearMap.mul ℝ ℝ s).concaveOn convex_univ)
        have hmin : IsMinOn (fun u : ℝ ↦ logisticLoss1D u - s * u) Set.univ u₀ := fun u _ ↦ by
          have htan := StrongConvexOn.add_add_le_of_hasFDerivWithinAt
            (strongConvexOn_zero.mpr hconv) (Set.mem_univ u₀) (Set.mem_univ u)
            hderiv.hasFDerivAt.hasFDerivWithinAt
          simpa using htan
        have hval : s * u₀ - logisticLoss1D u₀ = binaryNegEntropy1D s := by
          rw [← hs_eq, binaryNegEntropy1D_sigmoid_sub]
        refine le_antisymm ?_ ?_
        · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_
          have hle := hmin (Set.mem_univ u)
          change logisticLoss1D u₀ - s * u₀ ≤ logisticLoss1D u - s * u at hle
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          linarith
        · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) _ u₀ s)
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          linarith
  · rw [ite_eq_right hs, TauCeti.fenchelConjugate_apply]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    refine eq_top_iff.mpr (le_iSup_iff.mpr fun b hb ↦ ?_)
    cases b using EReal.rec with
    | top => exact le_rfl
    | bot =>
      have h0 := hb 0
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_zero,
        ← EReal.coe_sub] at h0
      exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe _))
    | coe r =>
      exfalso
      rcases hs with hsneg | hsgt
      · have hexp_lim : Tendsto (fun u : ℝ ↦ u * s - logisticLoss1D u) atBot atTop := by
          have h1 : Tendsto (fun u : ℝ ↦ u * s) atBot atTop :=
            Tendsto.atBot_mul_const_of_neg hsneg tendsto_id
          have h2 : Tendsto logisticLoss1D atBot (𝓝 0) := by
            have hsum : Tendsto (fun x : ℝ ↦ (1 : ℝ) + Real.exp x) atBot (𝓝 1) := by
              simpa using tendsto_const_nhds.add Real.tendsto_exp_atBot
            have hcomp : Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + Real.exp x) atBot (𝓝 0) := by
              simpa using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsum
            exact hcomp.congr fun x ↦ (logisticLoss1D_def x).symm
          have hle_ev : ∀ᶠ u : ℝ in atBot, (-1 : ℝ) ≤ -logisticLoss1D u :=
            h2.neg.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < -0))
          exact (Filter.tendsto_atTop_add_right_of_le' atBot (-1) h1 hle_ev).congr
            fun u ↦ by ring
        obtain ⟨u, hu⟩ := (hexp_lim.eventually (eventually_gt_atTop r)).exists
        have hle := hb u
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          EReal.coe_le_coe_iff] at hle
        linarith
      · have hid : ∀ u : ℝ, u * s - logisticLoss1D u =
            u * (s - 1) - Real.log (1 + Real.exp (-u)) := fun u ↦ by
          rw [logisticLoss1D_def]
          have hpos2 : 0 < 1 + Real.exp (-u) := by positivity
          have heq : 1 + Real.exp u = Real.exp u * (1 + Real.exp (-u)) := by
            rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
          rw [heq, Real.log_mul (Real.exp_pos u).ne' hpos2.ne', Real.log_exp]
          ring
        have hexp_lim : Tendsto (fun u : ℝ ↦ u * s - logisticLoss1D u) atTop atTop := by
          simp_rw [hid]
          have h1 : Tendsto (fun u : ℝ ↦ u * (s - 1)) atTop atTop :=
            Tendsto.atTop_mul_const (sub_pos.mpr hsgt) tendsto_id
          have h2 : Tendsto (fun u : ℝ ↦ -Real.log (1 + Real.exp (-u))) atTop (𝓝 0) := by
            have hsum : Tendsto (fun u : ℝ ↦ (1 : ℝ) + Real.exp (-u)) atTop (𝓝 1) := by
              simpa using
                tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
            have hcomp : Tendsto (Real.log ∘ fun u : ℝ ↦ 1 + Real.exp (-u)) atTop (𝓝 0) := by
              simpa using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsum
            simpa using hcomp.neg
          have hle_ev : ∀ᶠ u : ℝ in atTop, (-1 : ℝ) ≤ -Real.log (1 + Real.exp (-u)) :=
            h2.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0))
          exact (Filter.tendsto_atTop_add_right_of_le' atTop (-1) h1 hle_ev).congr
            fun u ↦ by ring
        obtain ⟨u, hu⟩ := (hexp_lim.eventually (eventually_gt_atTop r)).exists
        have hle := hb u
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          EReal.coe_le_coe_iff] at hle
        linarith

end ScalarDefs

/-! ### 2. Sum-of-binary-entropies potential $\psi$ and conjugate representation -/

section PsiPotential

/-- Real-valued sum of negative binary entropies
$\psi_{\mathrm{real}}(s) = \sum_{i=1}^m (s_i \log s_i + (1 - s_i)\log(1 - s_i))$ on
`EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def psiFunReal (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, binaryNegEntropy1D (s i)

lemma psiFunReal_def (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) :
    psiFunReal m s = ∑ i : Fin m, binaryNegEntropy1D (s i) := rfl

@[continuity, fun_prop]
lemma continuous_psiFunReal (m : ℕ) : Continuous (psiFunReal m) := by
  have heq : psiFunReal m = fun s ↦ ∑ i : Fin m, binaryNegEntropy1D (s i) :=
    funext (psiFunReal_def m)
  rw [heq]
  have hcoord : ∀ i : Fin m, Continuous fun s : EuclideanSpace ℝ (Fin m) ↦ s i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
  fun_prop

lemma convexOn_psiFunReal (m : ℕ) :
    ConvexOn ℝ {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1} (psiFunReal m) := by
  refine ⟨fun s hs t ht a b ha hb hab i ↦ ?_, fun s hs t ht a b ha hb hab ↦ ?_⟩
  · exact convex_Icc 0 1 (hs i) (ht i) ha hb hab
  · simp only [psiFunReal_def, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ convexOn_binaryNegEntropy1D.2 (hs i) (ht i) ha hb hab

/-- Gradient of `psiFunReal` on `(0, 1)^m`: $(\nabla \psi(s))_i = \log(s_i / (1 - s_i))$. -/
@[expose] noncomputable def gradPsi (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ Real.log (s i / (1 - s i)))

lemma gradPsi_apply (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    gradPsi m s i = Real.log (s i / (1 - s i)) := rfl

lemma hasGradientAt_psiFunReal {m : ℕ} {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Ioo (0 : ℝ) 1) :
    HasGradientAt (psiFunReal m) (gradPsi m s) s := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i : Fin m,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ binaryNegEntropy1D (z i))
        ((gradPsi m s i) •
          ((EuclideanSpace.proj (ι := Fin m) i : StrongDual ℝ (EuclideanSpace ℝ (Fin m))))) s := by
    intro i
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z i)
        (EuclideanSpace.proj (ι := Fin m) i : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) s :=
      ((EuclideanSpace.proj (ι := Fin m) i :
        StrongDual ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt)
    have hd := (hasDerivAt_binaryNegEntropy1D (hs i).1 (hs i).2).comp_hasFDerivAt s hproj
    simpa only [Function.comp_def, gradPsi_apply] using hd
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have heq : psiFunReal m = ∑ i : Fin m, (fun z ↦ binaryNegEntropy1D (z i)) := by
    ext z
    simp [psiFunReal_def]
  rw [heq]
  convert hsum using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Extended-real Fenchel conjugate of the logistic loss sum:
$\psi(s) = \sum_{i=1}^m (s_i \log s_i + (1 - s_i)\log(1 - s_i))$ on $[0, 1]^m$, and $+\infty$
otherwise. -/
@[expose] noncomputable def psiFun (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) : EReal :=
  if ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1 then (psiFunReal m s : EReal) else ⊤

lemma psiFun_def (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) :
    psiFun m s = if ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1 then (psiFunReal m s : EReal) else ⊤ :=
  rfl

lemma psiFun_of_mem_Icc {m : ℕ} {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    psiFun m s = (psiFunReal m s : EReal) :=
  ite_eq_left hs

lemma psiFun_of_not_mem_Icc {m : ℕ} {s : EuclideanSpace ℝ (Fin m)}
    (hs : ¬ ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    psiFun m s = ⊤ :=
  ite_eq_right hs

lemma psiFun_ne_bot (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) : psiFun m s ≠ ⊥ := by
  rw [psiFun_def]
  split_ifs <;> simp

lemma isProper_psiFun (m : ℕ) : TauCeti.IsProper (psiFun m) :=
  TauCeti.isProper_iff.mpr ⟨psiFun_ne_bot m, 0, by simp [psiFun_def]⟩

lemma convex_epigraph_psiFun (m : ℕ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | psiFun m p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp_mem : ∀ i : Fin m, p.1 i ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hnot
    rw [psiFun_of_not_mem_Icc hnot] at hp
    exact not_le_of_gt (EReal.coe_lt_top p.2) hp
  have hq_mem : ∀ i : Fin m, q.1 i ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hnot
    rw [psiFun_of_not_mem_Icc hnot] at hq
    exact not_le_of_gt (EReal.coe_lt_top q.2) hq
  rw [psiFun_of_mem_Icc hp_mem, EReal.coe_le_coe_iff] at hp
  rw [psiFun_of_mem_Icc hq_mem, EReal.coe_le_coe_iff] at hq
  have hc_mem : ∀ i : Fin m, (a • p.1 + b • q.1) i ∈ Set.Icc (0 : ℝ) 1 :=
    (convexOn_psiFunReal m).1 hp_mem hq_mem ha hb hab
  rw [psiFun_of_mem_Icc hc_mem, EReal.coe_le_coe_iff]
  have hconv := (convexOn_psiFunReal m).2 hp_mem hq_mem ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hconv.trans (by nlinarith)

lemma lowerSemicontinuous_psiFun (m : ℕ) : LowerSemicontinuous (psiFun m) := by
  have hclosed : IsClosed {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [show {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1} =
        ⋂ i : Fin m, (fun s : EuclideanSpace ℝ (Fin m) ↦ s i) ⁻¹' Set.Icc 0 1 by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)))
  intro s a ha
  by_cases hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1
  · rw [psiFun_of_mem_Icc hs] at ha
    have hlt := (continuous_coe_real_ereal.comp (continuous_psiFunReal m)).continuousAt.eventually
      (isOpen_Ioi.mem_nhds ha)
    filter_upwards [hlt] with z hz
    rw [psiFun_def]
    split_ifs with hz_mem
    · exact hz
    · induction a using EReal.rec with
      | bot => exact (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
      | top => exact absurd ha (not_lt_of_ge le_top)
      | coe r => exact EReal.coe_lt_top r
  · have hopen : IsOpen {s : EuclideanSpace ℝ (Fin m) | ¬ ∀ i, s i ∈ Set.Icc (0 : ℝ) 1} :=
      hclosed.isOpen_compl
    rw [psiFun_of_not_mem_Icc hs] at ha
    filter_upwards [hopen.mem_nhds hs] with z hz
    rwa [psiFun_of_not_mem_Icc hz]

/-- **Multi-dimensional Fenchel conjugate of the logistic log-sum-exp loss**:
`psiFun m s` equals the Fenchel conjugate of `u ↦ ∑ i, log (1 + exp (u i))`. -/
theorem fenchelConjugate_sum_logisticLoss (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun u : EuclideanSpace ℝ (Fin m) ↦ ((∑ i : Fin m, logisticLoss1D (u i) : ℝ) : EReal))
        s =
      psiFun m s := by
  by_cases hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1
  · rw [psiFun_of_mem_Icc hs]
    have hupper : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun u : EuclideanSpace ℝ (Fin m) ↦ ((∑ i : Fin m, logisticLoss1D (u i) : ℝ) : EReal))
        s ≤ (psiFunReal m s : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin m))) fun u ↦ ?_
      simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub, EReal.coe_le_coe_iff, psiFunReal_def]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (logisticLoss1D x : EReal)) (u i) (s i)
      rw [fenchelConjugate_logisticLoss1D, ite_eq_left (hs i), innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hi
      linarith
    have hlower : (psiFunReal m s : EReal) ≤ TauCeti.fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun u : EuclideanSpace ℝ (Fin m) ↦ ((∑ i : Fin m, logisticLoss1D (u i) : ℝ) : EReal))
        s := by
      refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
      by_cases hbot : t = ⊥
      · subst hbot; exact bot_le
      · have hne_top : t ≠ ⊤ := (ht.trans (EReal.coe_lt_top _)).ne
        have hcoe : (t.toReal : EReal) = t := EReal.coe_toReal hne_top hbot
        have hr' : t.toReal < psiFunReal m s := EReal.coe_lt_coe_iff.mp (by simpa [hcoe] using ht)
        set δ : ℝ := (psiFunReal m s - t.toReal) / ((m : ℝ) + 1)
        have hδ : 0 < δ := div_pos (sub_pos.mpr hr') (by positivity)
        have hcoord : ∀ i : Fin m, ∃ u_i : ℝ,
            binaryNegEntropy1D (s i) - δ < s i * u_i - logisticLoss1D u_i := by
          intro i
          have h1d := fenchelConjugate_logisticLoss1D (s i)
          rw [ite_eq_left (hs i), TauCeti.fenchelConjugate_apply] at h1d
          have hlt : ((binaryNegEntropy1D (s i) - δ : ℝ) : EReal) <
              ⨆ u_i : ℝ, ((innerₗ ℝ u_i (s i) : ℝ) : EReal) - (logisticLoss1D u_i : EReal) := by
            rw [h1d, EReal.coe_lt_coe_iff]
            linarith
          obtain ⟨u_i, hu_i⟩ := lt_iSup_iff.mp hlt
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
            EReal.coe_lt_coe_iff] at hu_i
          exact ⟨u_i, by linarith⟩
        choose u hu using hcoord
        refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
          _ (WithLp.toLp 2 u) s)
        rw [← hcoe]
        simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hsum_lt : ∑ i : Fin m, (binaryNegEntropy1D (s i) - δ) ≤
            ∑ i : Fin m, (s i * u i - logisticLoss1D (u i)) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hu i]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← psiFunReal_def, Finset.sum_sub_distrib] at hsum_lt
        have hδm : (m : ℝ) * δ < psiFunReal m s - t.toReal := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [sub_pos.mpr hr']
        linarith
    exact le_antisymm hupper hlower
  · rw [psiFun_of_not_mem_Icc hs, TauCeti.fenchelConjugate_apply]
    push Not at hs
    obtain ⟨i₀, hi₀⟩ := hs
    refine eq_top_iff.mpr (le_iSup_iff.mpr fun b hb ↦ ?_)
    cases b with
    | top => exact le_rfl
    | bot =>
      have h0 := hb 0
      simp only [innerₗ_apply_apply, inner_zero_left, ← EReal.coe_sub] at h0
      exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe _))
    | coe r =>
      exfalso
      set C : ℝ := ∑ i ∈ Finset.univ.erase i₀, logisticLoss1D 0
      have h1d := fenchelConjugate_logisticLoss1D (s i₀)
      rw [ite_eq_right hi₀, TauCeti.fenchelConjugate_apply] at h1d
      have htop : ((r + C + 1 : ℝ) : EReal) <
          ⨆ x : ℝ, ((innerₗ ℝ x (s i₀) : ℝ) : EReal) - (logisticLoss1D x : EReal) := by
        rw [h1d]
        exact EReal.coe_lt_top _
      obtain ⟨x₀, hx₀⟩ := lt_iSup_iff.mp htop
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_lt_coe_iff] at hx₀
      let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update (fun _ ↦ (0 : ℝ)) i₀ x₀)
      have hle := hb u
      simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      have hsum_in : ∑ i : Fin m, s i * u i = s i₀ * x₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [u]
        · intro i _ hi; simp [u, Function.update_of_ne hi]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      have hsum_loss : ∑ i : Fin m, logisticLoss1D (u i) = logisticLoss1D x₀ + C := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [u]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [u, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hsum_in, hsum_loss] at hle
      linarith

/-- Dual variational representation of the logistic loss sum:
$\sum_{i=1}^m \log(1 + \exp((A\theta)_i)) = \sup_{s \in [0, 1]^m}
(\langle s, A\theta\rangle - \psi(s))$. -/
theorem sum_logisticLoss_eq_sSup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) =
      sSup ((fun s : EuclideanSpace ℝ (Fin m) ↦
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θ) - psiFunReal m s) ''
          {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) := by
  let u : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin θ
  let f : EuclideanSpace ℝ (Fin m) → EReal :=
    fun z ↦ ((∑ i : Fin m, logisticLoss1D (z i) : ℝ) : EReal)
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | f p.1 ≤ p.2} := by
    have hconv_real : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, logisticLoss1D (z i)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        convexOn_logisticLoss1D.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, f, EReal.coe_le_coe_iff] at hp hq ⊢
    have hc := hconv_real.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith
  have hf_lsc : LowerSemicontinuous f := by
    refine (continuous_coe_real_ereal.comp ?_).lowerSemicontinuous
    have hcoord : ∀ i : Fin m, Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ z i := fun i ↦
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
    fun_prop
  have hbiconj := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hf_conv hf_lsc (fun _ ↦ EReal.coe_ne_bot _)) u
  have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) f = psiFun m :=
    funext (fenchelConjugate_sum_logisticLoss m)
  rw [hconj] at hbiconj
  set S : Set ℝ := (fun s : EuclideanSpace ℝ (Fin m) ↦
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s u - psiFunReal m s) ''
      {s | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}
  have hs_ne : S.Nonempty := ⟨@inner ℝ (EuclideanSpace ℝ (Fin m)) _ 0 u - psiFunReal m 0, 0,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨(f u).toReal, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (psiFun m) s u
    rw [hbiconj, psiFun_of_mem_Icc hs, innerₗ_apply_apply] at hle
    simpa [f, ← EReal.coe_sub, EReal.coe_le_coe_iff] using hle
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    have hr_ereal : (r : EReal) <
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) (psiFun m) u := by
      rw [hbiconj]
      exact EReal.coe_lt_coe_iff.mpr hr
    rw [TauCeti.fenchelConjugate_apply] at hr_ereal
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hr_ereal
    by_cases hs_mem : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1
    · rw [psiFun_of_mem_Icc hs_mem, innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_lt_coe_iff] at hs
      exact hs.le.trans (le_csSup hbdd ⟨s, hs_mem, rfl⟩)
    · rw [psiFun_of_not_mem_Icc hs_mem, innerₗ_apply_apply] at hs
      have hbot : ((@inner ℝ (EuclideanSpace ℝ (Fin m)) _ s u : EReal) - ⊤) = ⊥ := by
        simp [EReal.sub_top]
      rw [hbot] at hs
      exact absurd hs (not_lt_of_ge bot_le)
  · refine csSup_le hs_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (psiFun m) s u
    rw [hbiconj, psiFun_of_mem_Icc hs, innerₗ_apply_apply] at hle
    have hle' : (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ s u - psiFunReal m s : ℝ) ≤
        ∑ i : Fin m, logisticLoss1D (u i) := by
      simp only [f, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      linarith
    exact hle'

/-- On $(0, 1)^m$, `gradPsi m s` is the unique element of `∂(psiFun m)(s)`. -/
theorem mem_subdifferential_psiFun_iff_eq_gradPsi {m : ℕ} {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Ioo (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (psiFun m) s ↔
      u = gradPsi m s := by
  have hs_mem : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ Set.Ioo_subset_Icc_self (hs i)
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [show {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i : Fin m, (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) ⁻¹' Set.Ioo 0 1 by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)))
  have hnhds : ∀ᶠ z in 𝓝 s, (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) := hopen.mem_nhds hs
  have hdom : ∀ᶠ z in 𝓝 s, psiFun m z ≠ ⊤ := by
    filter_upwards [hnhds] with z hz
    rw [psiFun_of_mem_Icc (fun i ↦ Set.Ioo_subset_Icc_self (hz i))]
    exact EReal.coe_ne_top _
  have htoReal : (fun z ↦ (psiFun m z).toReal) =ᶠ[𝓝 s] psiFunReal m := by
    filter_upwards [hnhds] with z hz
    rw [psiFun_of_mem_Icc (fun i ↦ Set.Ioo_subset_Icc_self (hz i)), EReal.toReal_coe]
  have hgrad : HasGradientAt (fun z ↦ (psiFun m z).toReal) (gradPsi m s) s :=
    (hasGradientAt_psiFunReal hs).congr_of_eventuallyEq htoReal
  constructor
  · intro hu
    exact (TauCeti.gradient_toReal_eq_of_mem_subdifferential hu hdom
      hgrad.differentiableAt).symm.trans hgrad.gradient
  · rintro rfl
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin m))) (psiFun_ne_bot m) ?_).mpr fun z hz ↦ ?_
    · rw [psiFun_of_mem_Icc hs_mem]
      exact EReal.coe_ne_top _
    · have hz_mem : ∀ i : Fin m, z i ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hnot
        exact hz (psiFun_of_not_mem_Icc hnot)
      rw [psiFun_of_mem_Icc hs_mem, psiFun_of_mem_Icc hz_mem, EReal.toReal_coe, EReal.toReal_coe,
        innerₗ_apply_apply]
      have htan := StrongConvexOn.add_add_le_of_hasFDerivWithinAt
        (strongConvexOn_zero.mpr (convexOn_psiFunReal m)) hs_mem hz_mem
        (hasGradientAt_psiFunReal hs).hasFDerivAt.hasFDerivWithinAt
      simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using htan

end PsiPotential

/-! ### 3. Kullback–Leibler Bregman divergence $D_H$ and sharp $4/m$ Pinsker bound -/

section KLBregman

/-- Kullback–Leibler Bregman divergence $D_H(s, s')$ on `EuclideanSpace ℝ (Fin m)`, defined as
$\sum_{i=1}^m \mathrm{binaryKL}(s_i, s'_i)$ for $s, s' \in [0, 1]^m$ and $\infty$ otherwise. -/
@[expose] noncomputable def klBregmanDiv (m : ℕ) (s s' : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  if h : (∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i : Fin m, s' i ∈ Set.Icc (0 : ℝ) 1) then
    ∑ i : Fin m, InformationTheory.binaryKL ⟨s i, h.1 i⟩ ⟨s' i, h.2 i⟩
  else ⊤

lemma klBregmanDiv_def (m : ℕ) (s s' : EuclideanSpace ℝ (Fin m)) :
    klBregmanDiv m s s' =
      if h : (∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i : Fin m, s' i ∈ Set.Icc (0 : ℝ) 1) then
        ∑ i : Fin m, InformationTheory.binaryKL ⟨s i, h.1 i⟩ ⟨s' i, h.2 i⟩
      else ⊤ := rfl

/-- Real representative of `klBregmanDiv` (meaningful when finite, e.g. $s \in [0,1]^m$ and
$s' \in (0,1)^m$). -/
@[expose] noncomputable def klBregmanDivReal (m : ℕ) (s s' : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (klBregmanDiv m s s').toReal

lemma klBregmanDivReal_def (m : ℕ) (s s' : EuclideanSpace ℝ (Fin m)) :
    klBregmanDivReal m s s' = (klBregmanDiv m s s').toReal := rfl

lemma klBregmanDiv_of_mem_Icc {m : ℕ} {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Icc (0 : ℝ) 1) :
    klBregmanDiv m s s' = ∑ i : Fin m, InformationTheory.binaryKL ⟨s i, hs i⟩ ⟨s' i, hs' i⟩ :=
  dite_eq_left ⟨hs, hs'⟩

lemma klBregmanDiv_ne_top_of_mem_Ioo {m : ℕ} {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Ioo (0 : ℝ) 1) :
    klBregmanDiv m s s' ≠ ⊤ := by
  rw [klBregmanDiv_of_mem_Icc hs (fun i ↦ Set.Ioo_subset_Icc_self (hs' i)),
    ENNReal.sum_ne_top]
  intro i _
  exact InformationTheory.binaryKL_ne_top_of_pos_of_lt_one ⟨s i, hs i⟩ (hs' i).1 (hs' i).2

@[simp, grind =]
lemma klBregmanDiv_self {m : ℕ} {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) :
    klBregmanDiv m s s = 0 := by
  rw [klBregmanDiv_of_mem_Icc hs hs]
  simp

@[simp, grind =]
lemma klBregmanDivReal_self {m : ℕ} {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) :
    klBregmanDivReal m s s = 0 := by
  simp [klBregmanDivReal_def, klBregmanDiv_self hs]

lemma klBregmanDivReal_nonneg (m : ℕ) (s s' : EuclideanSpace ℝ (Fin m)) :
    0 ≤ klBregmanDivReal m s s' :=
  ENNReal.toReal_nonneg

/-- Explicit log-ratio formula Eq. (2) for $D_H(s, s')$ when
$s \in [0, 1]^m$ and $s' \in (0, 1)^m$. -/
theorem klBregmanDivReal_eq_sum_log {m : ℕ} {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Ioo (0 : ℝ) 1) :
    klBregmanDivReal m s s' =
      ∑ i : Fin m, (s i * Real.log (s i / s' i) +
        (1 - s i) * Real.log ((1 - s i) / (1 - s' i))) := by
  have hs'_icc : ∀ i, s' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ Set.Ioo_subset_Icc_self (hs' i)
  rw [klBregmanDivReal_def, klBregmanDiv_of_mem_Icc hs hs'_icc]
  have hterm : ∀ i : Fin m,
      InformationTheory.binaryKL ⟨s i, hs i⟩ ⟨s' i, hs'_icc i⟩ =
        ENNReal.ofReal (s i * Real.log (s i / s' i) +
          (1 - s i) * Real.log ((1 - s i) / (1 - s' i))) := fun i ↦
    InformationTheory.binaryKL_of_pos_of_lt_one ⟨s i, hs i⟩ (hs' i).1 (hs' i).2
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnonneg : 0 ≤ s i * Real.log (s i / s' i) +
      (1 - s i) * Real.log ((1 - s i) / (1 - s' i)) := by
    by_contra hneg
    push Not at hneg
    have hzero : ENNReal.ofReal (s i * Real.log (s i / s' i) +
        (1 - s i) * Real.log ((1 - s i) / (1 - s' i))) = 0 := ENNReal.ofReal_of_nonpos hneg.le
    rw [← hterm i] at hzero
    have hbin := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL ⟨s i, hs i⟩ ⟨s' i, hs'_icc i⟩
    rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hbin
    have hsq0 : s i - s' i = 0 := by nlinarith [sq_nonneg (s i - s' i)]
    have hsi : s i = s' i := sub_eq_zero.mp hsq0
    rw [hsi, div_self (hs' i).1.ne', Real.log_one, mul_zero, zero_add,
      div_self (sub_pos.mpr (hs' i).2).ne', Real.log_one, mul_zero] at hneg
    exact lt_irrefl 0 hneg
  exact ENNReal.toReal_ofReal hnonneg

/-- Bregman identity Eq. (7):
$D_H(s, s') = \psi(s) - \psi(s') - \langle s - s', \nabla\psi(s')\rangle$ for $s \in [0, 1]^m$
and $s' \in (0, 1)^m$. -/
theorem klBregmanDivReal_eq_bregman {m : ℕ} {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Ioo (0 : ℝ) 1) :
    klBregmanDivReal m s s' =
      psiFunReal m s - psiFunReal m s' -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (s - s') (gradPsi m s') := by
  rw [klBregmanDivReal_eq_sum_log hs hs', psiFunReal_def, psiFunReal_def, PiLp.inner_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
    gradPsi_apply, binaryNegEntropy1D_def]
  have hs'0 : s' i ≠ 0 := (hs' i).1.ne'
  have h1s' : 1 - s' i ≠ 0 := (sub_pos.mpr (hs' i).2).ne'
  have hlog1 : s i * Real.log (s i / s' i) = s i * Real.log (s i) - s i * Real.log (s' i) := by
    rcases (hs i).1.eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' hs'0]; ring
  have hlog2 : (1 - s i) * Real.log ((1 - s i) / (1 - s' i)) =
      (1 - s i) * Real.log (1 - s i) - (1 - s i) * Real.log (1 - s' i) := by
    rcases (hs i).2.eq_or_lt with h1 | hlt
    · simp [h1]
    · rw [Real.log_div (sub_pos.mpr hlt).ne' h1s']; ring
  rw [hlog1, hlog2, Real.log_div hs'0 h1s']
  ring

/-- **Bregman three-point identity** for $D_H$: for $s \in [0, 1]^m$ and $s', s'' \in (0, 1)^m$,
$D_H(s, s'') = D_H(s, s') + D_H(s', s'') + \langle \nabla\psi(s') - \nabla\psi(s''),
s - s'\rangle$. -/
theorem klBregmanDivReal_three_point {m : ℕ} {s s' s'' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Ioo (0 : ℝ) 1)
    (hs'' : ∀ i, s'' i ∈ Set.Ioo (0 : ℝ) 1) :
    klBregmanDivReal m s s'' = klBregmanDivReal m s s' + klBregmanDivReal m s' s'' +
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (gradPsi m s' - gradPsi m s'') (s - s') := by
  rw [klBregmanDivReal_eq_bregman hs hs'', klBregmanDivReal_eq_bregman hs hs',
    klBregmanDivReal_eq_bregman (fun i ↦ Set.Ioo_subset_Icc_self (hs' i)) hs'']
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm (gradPsi m s') s, real_inner_comm (gradPsi m s'') s,
    real_inner_comm (gradPsi m s') s', real_inner_comm (gradPsi m s'') s']
  ring

/-- **Euclidean Pinsker lower bound** for $D_H$: for all $s, s' \in [0, 1]^m$,
$2 \|s - s'\|_2^2 \le D_H(s, s')$. -/
theorem ofReal_two_mul_norm_sq_le_klBregmanDiv {m : ℕ} {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * ‖s - s'‖ ^ 2) ≤ klBregmanDiv m s s' := by
  rw [klBregmanDiv_of_mem_Icc hs hs', EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL ⟨s i, hs i⟩ ⟨s' i, hs' i⟩

/-- Real-valued Euclidean Pinsker lower bound:
$2 \|s - s'\|_2^2 \le D_H(s, s')$ whenever $s \in [0, 1]^m$, $s' \in (0, 1)^m$
(or whenever $D_H(s, s') < \infty$). -/
theorem two_mul_norm_sq_le_klBregmanDivReal {m : ℕ} {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Icc (0 : ℝ) 1)
    (hfin : klBregmanDiv m s s' ≠ ⊤) :
    2 * ‖s - s'‖ ^ 2 ≤ klBregmanDivReal m s s' := by
  have hle := ENNReal.toReal_mono hfin (ofReal_two_mul_norm_sq_le_klBregmanDiv hs hs')
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

/-- **Repaired $\ell_1$-Pinsker lower bound**: for $0 < m$ and $s, s' \in [0, 1]^m$,
$(2 / m) \|s - s'\|_1^2 \le D_H(s, s')$, i.e., $D_H$ is $(4/m)$-strongly convex with respect to
$\|\cdot\|_1$ (repairing the missing $4/m$ factor in Section 3 of the paper). -/
theorem ofReal_two_div_m_mul_l1Norm_sq_le_klBregmanDiv {m : ℕ} (hm : 0 < m)
    {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal ((2 / (m : ℝ)) * l1Norm (s - s') ^ 2) ≤ klBregmanDiv m s s' := by
  have hcs := l1Norm_sq_le_card_mul_norm_sq (s - s')
  rw [Fintype.card_fin] at hcs
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : (2 / (m : ℝ)) * l1Norm (s - s') ^ 2 ≤ 2 * ‖s - s'‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
    nlinarith
  exact (ENNReal.ofReal_le_ofReal hle).trans (ofReal_two_mul_norm_sq_le_klBregmanDiv hs hs')

/-- Real-valued repaired $\ell_1$-Pinsker bound: $(2 / m) \|s - s'\|_1^2 \le D_H(s, s')$. -/
theorem two_div_m_mul_l1Norm_sq_le_klBregmanDivReal {m : ℕ} (hm : 0 < m)
    {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Icc (0 : ℝ) 1)
    (hfin : klBregmanDiv m s s' ≠ ⊤) :
    (2 / (m : ℝ)) * l1Norm (s - s') ^ 2 ≤ klBregmanDivReal m s s' := by
  have hle := ENNReal.toReal_mono hfin (ofReal_two_div_m_mul_l1Norm_sq_le_klBregmanDiv hm hs hs')
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

/-- Definiteness of `klBregmanDiv`: for $s, s' \in [0, 1]^m$, $D_H(s, s') = 0 \iff s = s'$. -/
theorem klBregmanDiv_eq_zero_iff {m : ℕ} {s s' : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hs' : ∀ i, s' i ∈ Set.Icc (0 : ℝ) 1) :
    klBregmanDiv m s s' = 0 ↔ s = s' := by
  constructor
  · intro h0
    have hfin : klBregmanDiv m s s' ≠ ⊤ := by simp [h0]
    have hle := two_mul_norm_sq_le_klBregmanDivReal hs hs' hfin
    rw [klBregmanDivReal_def, h0, ENNReal.toReal_zero] at hle
    have hnorm0 : ‖s - s'‖ = 0 := by nlinarith [sq_nonneg ‖s - s'‖, norm_nonneg (s - s')]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    exact klBregmanDiv_self hs

/-- `psiFunReal m` is $(4 / m)$-strongly convex on $[0, 1]^m$ with respect to `l1Norm`. -/
theorem isStronglyConvexWrt_psiFunReal {m : ℕ} (hm : 0 < m) :
    TauCeti.IsStronglyConvexWrt {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}
      l1Norm (4 / (m : ℝ)) (psiFunReal m) := by
  have hconv_set : Convex ℝ {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1} :=
    (convexOn_psiFunReal m).1
  have hsc_euc : StrongConvexOn {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}
      4 (psiFunReal m) := by
    have hdiff : (fun s : EuclideanSpace ℝ (Fin m) ↦ psiFunReal m s - 4 / 2 * ‖s‖ ^ 2) =
        fun s ↦ ∑ i : Fin m, (binaryNegEntropy1D (s i) - 2 * (s i) ^ 2) := by
      ext s
      rw [psiFunReal_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [strongConvexOn_iff_convex, hdiff]
    refine ⟨hconv_set, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1d : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ binaryNegEntropy1D t - 2 * t ^ 2) := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
        (f' := fun t ↦ Real.log (t / (1 - t)) - 4 * t)
        (f'' := fun t ↦ 1 / (t * (1 - t)) - 4) ?_ ?_ ?_ ?_
      · exact (continuous_binaryNegEntropy1D.sub
          (continuous_const.mul (continuous_pow 2))).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have hp : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
        exact ((hasDerivAt_binaryNegEntropy1D ht.1 ht.2).sub hp).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hdiv : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (1 / (t * (1 - t))) t := by
          have hlog : ∀ᶠ x in 𝓝 t, Real.log (x / (1 - x)) = Real.log x - Real.log (1 - x) := by
            filter_upwards [(isOpen_Ioo.mem_nhds ht)] with x hx
            exact Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne'
          have hcomp : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - t)⁻¹) t := by
            have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
              ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
            have h2 := (Real.hasDerivAt_log h1t.ne').comp t h1
            have heq_f : Real.log ∘ (fun x : ℝ ↦ 1 - x) = fun x : ℝ ↦ Real.log (1 - x) := rfl
            rw [heq_f] at h2
            simpa only [mul_neg, mul_one] using h2
          have hd := (Real.hasDerivAt_log ht.1.ne').sub hcomp
          refine (hd.congr_of_eventuallyEq hlog).congr_deriv ?_
          field_simp [ht.1.ne', h1t.ne']; ring
        have h4 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 t := by
          simpa using (hasDerivAt_id t).const_mul 4
        exact (hdiv.sub h4).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
        have h4 : 4 * (t * (1 - t)) ≤ 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
        rw [sub_nonneg, le_div_iff₀ ht1]
        exact h4
    exact h1d.2 (hx i) (hy i) ha hb hab
  refine ⟨hconv_set, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have he := hsc_euc.2 hx hy ha hb hab
  dsimp only at he
  have hcs := l1Norm_sq_le_card_mul_norm_sq (x - y)
  rw [Fintype.card_fin] at hcs
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbound : (4 / (m : ℝ)) / 2 * l1Norm (x - y) ^ 2 ≤ 4 / 2 * ‖x - y‖ ^ 2 := by
    rw [show (4 / (m : ℝ)) / 2 = 2 / (m : ℝ) by ring, show (4 : ℝ) / 2 = 2 by norm_num,
      div_mul_eq_mul_div, div_le_iff₀ hm_pos]
    nlinarith
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  have hmul_ab : a * b * ((4 / (m : ℝ)) / 2 * l1Norm (x - y) ^ 2) ≤
      a * b * (4 / 2 * ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hbound hab_nn
  simp only [smul_eq_mul] at he ⊢
  linarith

end KLBregman

/-! ### 4. Induced $\ell_1 \to \ell_2$ matrix operator norm -/

section MatrixOpNorm

/-- Induced $\ell_1 \to \ell_2$ operator norm of $A \in \mathbb{R}^{m \times n}$,
$\|A\|_{\mathrm{op}} = \max_{i \in \{1,\dots,m\}} \|x_i\|_2$ where $x_i$ are the rows of $A$. -/
@[expose] noncomputable def matOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup (fun i : Fin m ↦ ‖WithLp.toLp 2 (A i)‖₊) : ℝ≥0) : ℝ)

lemma matOpNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matOpNorm A = ((Finset.univ.sup (fun i : Fin m ↦ ‖WithLp.toLp 2 (A i)‖₊) : ℝ≥0) : ℝ) :=
  rfl

lemma matOpNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matOpNorm A :=
  NNReal.coe_nonneg _

lemma row_norm_le_matOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖WithLp.toLp 2 (A i)‖ ≤ matOpNorm A := by
  have hle : ‖WithLp.toLp 2 (A i)‖₊ ≤
      Finset.univ.sup (fun j : Fin m ↦ ‖WithLp.toLp 2 (A j)‖₊) :=
    Finset.le_sup (f := fun j : Fin m ↦ ‖WithLp.toLp 2 (A j)‖₊) (Finset.mem_univ i)
  exact_mod_cast hle

lemma matOpNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matOpNorm A = 0 ↔ A = 0 := by
  rw [matOpNorm_def, NNReal.coe_eq_zero]
  constructor
  · intro h
    ext i j
    have hle : ‖WithLp.toLp 2 (A i)‖₊ ≤
        Finset.univ.sup (fun k : Fin m ↦ ‖WithLp.toLp 2 (A k)‖₊) :=
      Finset.le_sup (f := fun k : Fin m ↦ ‖WithLp.toLp 2 (A k)‖₊) (Finset.mem_univ i)
    rw [h, nonpos_iff_eq_zero, nnNorm_eq_zero] at hle
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hle
  · rintro rfl
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) bot_le
    change ‖WithLp.toLp 2 (0 : Fin n → ℝ)‖₊ ≤ 0
    simp

lemma norm_adjoint_mul_le_matOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin m)) :
    ‖Aᵀ.toEuclideanLin s‖ ≤ matOpNorm A * l1Norm s := by
  have hdecomp : Aᵀ.toEuclideanLin s = ∑ i : Fin m, (s i) • WithLp.toLp 2 (A i) := by
    ext j
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply]
    have hsum : (∑ i : Fin m, (s i) • WithLp.toLp 2 (A i)) j =
        ∑ i : Fin m, s i * A i j := by
      have happ := Finset.sum_apply j (Finset.univ : Finset (Fin m))
        (fun i ↦ (s i • WithLp.toLp 2 (A i)).ofLp)
      have heq_sum : (∑ i : Fin m, (s i) • WithLp.toLp 2 (A i)).ofLp =
          ∑ i : Fin m, ((s i) • WithLp.toLp 2 (A i)).ofLp := by
        clear happ
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [heq_sum]
      exact happ
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdecomp]
  calc
    ‖∑ i : Fin m, (s i) • WithLp.toLp 2 (A i)‖
        ≤ ∑ i : Fin m, ‖(s i) • WithLp.toLp 2 (A i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |s i| * ‖WithLp.toLp 2 (A i)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin m, |s i| * matOpNorm A := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (row_norm_le_matOpNorm A i) (abs_nonneg _)
    _ = matOpNorm A * l1Norm s := by rw [← Finset.sum_mul, mul_comm, l1Norm_def]

lemma inner_le_matOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin n)) :
    |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θ)| ≤
      matOpNorm A * l1Norm s * ‖θ‖ := by
  have hadj : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θ) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin s) θ := by
    have hadj_eq : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
      have h0 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm
    have h2 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (A.toEuclideanLin θ) s =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θ (LinearMap.adjoint A.toEuclideanLin s) :=
      (LinearMap.adjoint_inner_right A.toEuclideanLin θ s).symm
    rw [real_inner_comm, h2, hadj_eq, real_inner_comm]
  rw [hadj]
  calc
    |@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin s) θ|
        ≤ ‖Aᵀ.toEuclideanLin s‖ * ‖θ‖ := abs_real_inner_le_norm _ _
    _ ≤ (matOpNorm A * l1Norm s) * ‖θ‖ :=
        mul_le_mul_of_nonneg_right (norm_adjoint_mul_le_matOpNorm A s) (norm_nonneg θ)

/-- **Induced matrix norm identity Eq. (8)**: for $0 < m$,
$\sup_{\|s\|_1 = 1} \|A^T s\|_2 = \max_{i \in \{1,\dots,m\}} \|x_i\|_2$. -/
theorem sSup_norm_adjoint_eq_matOpNorm {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    sSup {r : ℝ | ∃ s : EuclideanSpace ℝ (Fin m), l1Norm s = 1 ∧
      r = ‖Aᵀ.toEuclideanLin s‖} = matOpNorm A := by
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m)) hne_fin
    (fun i : Fin m ↦ ‖WithLp.toLp 2 (A i)‖₊)
  have hmax : ‖WithLp.toLp 2 (A i₀)‖ = matOpNorm A := by
    rw [matOpNorm_def, hi₀]; rfl
  let e₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have hl1 : l1Norm e₀ = 1 := by
    rw [l1Norm_def, Finset.sum_eq_single i₀]
    · simp [e₀]
    · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have he₀_norm : ‖Aᵀ.toEuclideanLin e₀‖ = matOpNorm A := by
    have hvec : Aᵀ.toEuclideanLin e₀ = WithLp.toLp 2 (A i₀) := by
      ext j
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply, e₀]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [hvec, hmax]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨matOpNorm A, e₀, hl1, he₀_norm.symm⟩ ?_
    rintro _ ⟨s, hs1, rfl⟩
    simpa [hs1] using norm_adjoint_mul_le_matOpNorm A s
  · refine le_csSup ⟨matOpNorm A, ?_⟩ ⟨e₀, hl1, he₀_norm.symm⟩
    rintro _ ⟨s, hs1, rfl⟩
    simpa [hs1] using norm_adjoint_mul_le_matOpNorm A s

end MatrixOpNorm

end Papers.arxiv_2111_15426
