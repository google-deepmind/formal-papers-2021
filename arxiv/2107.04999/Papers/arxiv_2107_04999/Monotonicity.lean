module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi,
   "On the Classification of Stable Solutions of some elliptic equations in half-space",
   arXiv:2107.04999, https://arxiv.org/abs/2107.04999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2107_04999.Defs
import PaperLib.Analysis.PDE.HalfBallDivergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Monotonicity Formula for Rescaled Half-Space Solutions

Formalizes Proposition 1.2 (Eq. (1.9)) and the scaling identities (Eqs. (2.6),
(2.13), and (2.10)) for $u^\tau$ from Mtiri–Selmi–Zaidi (`arXiv:2107.04999`).

## Main declarations

* `Papers.arxiv_2107_04999.rescaledSol_contDiffOn`,
  `Papers.arxiv_2107_04999.rescaledSol_pde`,
  `Papers.arxiv_2107_04999.rescaledSol_sigmaOne`,
  `Papers.arxiv_2107_04999.rescaledSol_sigmaTwo_neumann`,
  `Papers.arxiv_2107_04999.rescaledSol_sigmaTwo_dirichlet`: regularity, rescaled PDE, and
  boundary conditions Eq. (2.6) and Eq. (2.13) for $u^\tau$.
* `Papers.arxiv_2107_04999.rescaledTauDeriv`,
  `Papers.arxiv_2107_04999.hasDerivAt_rescaledSol`: the scaling derivative identity Eq. (2.10).
* `Papers.arxiv_2107_04999.hasDerivAt_monotonicityEnergy`,
  `Papers.arxiv_2107_04999.monotoneOn_monotonicityEnergy`,
  `Papers.arxiv_2107_04999.monotonicityEnergy_zero`,
  `Papers.arxiv_2107_04999.tendsto_monotonicityEnergy_nhdsWithin_zero`,
  `Papers.arxiv_2107_04999.monotonicityEnergy_nonneg`: Proposition 1.2, the
  monotonicity identity Eq. (1.9) and nonnegativity of $E(u, \tau)$.

## Source correspondence

From `main.tex` (`arXiv:2107.04999`):

* Proposition 1.2 (Eq. (1.9)) — `hasDerivAt_monotonicityEnergy`,
  `monotoneOn_monotonicityEnergy`, `monotonicityEnergy_zero`,
  `tendsto_monotonicityEnergy_nhdsWithin_zero`, `monotonicityEnergy_nonneg`.
* Eqs. (2.6), (2.13) — `rescaledSol_contDiffOn`, `rescaledSol_pde`,
  `rescaledSol_sigmaOne`, `rescaledSol_sigmaTwo_neumann`, `rescaledSol_sigmaTwo_dirichlet`.
* Eq. (2.10) — `rescaledTauDeriv`, `hasDerivAt_rescaledSol`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2107_04999

/-! ### Helper Extension, Measurability, and Calculus Identities -/

/-- Shorthand for `N`-dimensional real Euclidean space. -/
abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

lemma exists_global_contDiff_two {N : ℕ} (hN : 2 ≤ N)
    {u : Euc N → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN)) :
    ∃ uExt : Euc N → ℝ, ContDiff ℝ 2 uExt ∧ Set.EqOn uExt u (closedUpperHalfSpace hN) := by
  have hu' : ContDiffOn ℝ 2 u {x : Euc N | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} := by
    rwa [← closedUpperHalfSpace_eq_setOf_inner_nonneg hN]
  obtain ⟨uExt, hcd, heq⟩ :=
    EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace (norm_inwardUnitNormal hN) hu'
  exact ⟨uExt, hcd, by rwa [closedUpperHalfSpace_eq_setOf_inner_nonneg hN]⟩

private lemma uniqueDiffOn_closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N) :
    UniqueDiffOn ℝ (closedUpperHalfSpace hN) := by
  have hconv : Convex ℝ (closedUpperHalfSpace hN) := fun x hx y hy a b ha hb _ ↦ by
    simp only [mem_closedUpperHalfSpace_iff, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    positivity
  refine uniqueDiffOn_convex hconv ⟨inwardUnitNormal hN, mem_interior_iff_mem_nhds.mpr ?_⟩
  refine Filter.mem_of_superset ((isOpen_upperHalfSpace hN).mem_nhds ?_)
    (upperHalfSpace_subset_closedUpperHalfSpace hN)
  simp [upperHalfSpace_def, inwardUnitNormal_def]

lemma smul_mem_upperHalfSpace {N : ℕ} (hN : 2 ≤ N) {tau : ℝ} (htau : 0 < tau)
    {x : Euc N} (hx : x ∈ upperHalfSpace hN) : tau • x ∈ upperHalfSpace hN := by
  simp only [mem_upperHalfSpace_iff] at hx ⊢; exact mul_pos htau hx

private lemma smul_mem_closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N) {tau : ℝ} (htau : 0 ≤ tau)
    {x : Euc N} (hx : x ∈ closedUpperHalfSpace hN) : tau • x ∈ closedUpperHalfSpace hN := by
  simp only [mem_closedUpperHalfSpace_iff, PiLp.smul_apply, smul_eq_mul] at hx ⊢
  exact mul_nonneg htau hx

lemma smul_mem_sigmaOne {N : ℕ} (hN : 2 ≤ N) {tau : ℝ} (htau : 0 < tau)
    {x : Euc N} (hx : x ∈ sigmaOne hN) : tau • x ∈ sigmaOne hN := by
  simp only [mem_sigmaOne_iff] at hx ⊢
  exact ⟨mul_eq_zero_of_right tau hx.1, mul_pos htau hx.2⟩

private lemma smul_mem_sigmaTwo {N : ℕ} (hN : 2 ≤ N) {tau : ℝ} (htau : 0 < tau)
    {x : Euc N} (hx : x ∈ sigmaTwo hN) : tau • x ∈ sigmaTwo hN := by
  simp only [mem_sigmaTwo_iff, PiLp.smul_apply, smul_eq_mul] at hx ⊢
  exact ⟨mul_eq_zero_of_right tau hx.1, mul_neg_of_pos_of_neg htau hx.2⟩

private lemma measurableSet_halfBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfBall hN R) :=
  measurableSet_ball.inter (isOpen_upperHalfSpace hN).measurableSet

lemma measurableSet_halfSphere {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfSphere hN R) :=
  isClosed_sphere.measurableSet.inter (isOpen_upperHalfSpace hN).measurableSet

private lemma measurableSet_sigmaOneBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (sigmaOneBall hN R) :=
  measurableSet_ball.inter
    ((isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous
      continuous_const).measurableSet.inter (isOpen_lt continuous_const
        (EuclideanSpace.proj (firstIdx hN)).continuous).measurableSet)

private lemma measurableSet_halfAnnulus {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfAnnulus hN R) :=
  (isOpen_upperHalfSpace hN).measurableSet.inter
    ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet)

lemma continuous_gradient_of_contDiff_two {N : ℕ} {f : Euc N → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (Euc N)).symm.continuous.comp (hf.continuous_fderiv (by norm_num))

private lemma contDiff_one_gradient_of_contDiff_two {N : ℕ} {f : Euc N → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ (Euc N)).symm.contDiff.comp (hf.fderiv_right (by norm_num))

private lemma continuous_laplacian_of_contDiff_two {N : ℕ} {f : Euc N → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  let b := stdOrthonormalBasis ℝ (Euc N)
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have heq : Δ f = fun y ↦ ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ f z (b i)) y (b i) :=
    funext fun y ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (h1.differentiable one_ne_zero y)
  rw [heq]
  have hsum : Continuous (∑ i : Fin (Module.finrank ℝ (Euc N)),
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z (b i)) y (b i)) := by
    refine Finset.sum_induction _ (fun g : Euc N → ℝ ↦ Continuous g)
      (fun _ _ hf hg ↦ hf.add hg) continuous_const fun i _ ↦ ?_
    have hi : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z (b i)) := h1.clm_apply contDiff_const
    exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const
  convert hsum using 1
  ext y
  simp

lemma integrableOn_halfBall_of_continuous {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {g : Euc N → ℝ} (hg : Continuous g) : IntegrableOn g (halfBall hN R) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    (inter_subset_left.trans ball_subset_closedBall)

private lemma norm_setIntegral_le_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} {C : ℝ} (hs : μ s ≠ (∞ : ℝ≥0∞)) (hC : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖∫ x in s, f x ∂μ‖ ≤ C * μ.real s :=
  norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hs) hC

private lemma fderiv_const_mul_comp_smul_apply {N : ℕ} {f : Euc N → ℝ} (hf : Differentiable ℝ f)
    (c tau : ℝ) (x v : Euc N) :
    fderiv ℝ (fun y ↦ c * f (tau • y)) x v = c * tau * fderiv ℝ f (tau • x) v := by
  have h1 : HasFDerivAt (f ∘ fun y : Euc N ↦ tau • y)
      ((fderiv ℝ f (tau • x)).comp (tau • ContinuousLinearMap.id ℝ (Euc N))) x :=
    (hf (tau • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul tau)
  change fderiv ℝ (c • (f ∘ fun y : Euc N ↦ tau • y)) x v = _
  rw [(h1.const_smul c).fderiv]; simp [mul_assoc]

private lemma gradient_const_mul_comp_smul {N : ℕ} {f : Euc N → ℝ} (hf : Differentiable ℝ f)
    (c tau : ℝ) (x : Euc N) :
    gradient (fun y ↦ c * f (tau • y)) x = (c * tau) • gradient f (tau • x) := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, inner_smul_left, inner_gradient_left,
    fderiv_const_mul_comp_smul_apply hf c tau x v, RCLike.conj_to_real]

private lemma rescaledSol_eq_of_eqOn {N : ℕ} (hN : 2 ≤ N) (p : ℝ)
    {u uExt : Euc N → ℝ} (huExt_eq : Set.EqOn uExt u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 ≤ tau) {x : Euc N} (hx : x ∈ closedUpperHalfSpace hN) :
    rescaledSol p uExt tau x = rescaledSol p u tau x := by
  simp [rescaledSol_apply, huExt_eq (smul_mem_closedUpperHalfSpace hN htau hx)]

private lemma rescaledSol_eventuallyEq_of_eqOn {N : ℕ} (hN : 2 ≤ N) (p : ℝ)
    {u uExt : Euc N → ℝ} (huExt_eq : Set.EqOn uExt u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) {x : Euc N} (hx : x ∈ upperHalfSpace hN) :
    rescaledSol p u tau =ᶠ[𝓝 x] fun y ↦ tau ^ (2 / (p - 1)) * uExt (tau • y) := by
  filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds hx] with y hy
  exact (rescaledSol_eq_of_eqOn hN p huExt_eq htau.le
    (upperHalfSpace_subset_closedUpperHalfSpace hN hy)).symm

lemma gradient_rescaledSol_eq_of_eqOn {N : ℕ} (hN : 2 ≤ N) (p : ℝ)
    {u uExt : Euc N → ℝ} (huExt : ContDiff ℝ 2 uExt)
    (huExt_eq : Set.EqOn uExt u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) {x : Euc N} (hx : x ∈ upperHalfSpace hN) :
    gradient (rescaledSol p u tau) x =
      (tau ^ (2 / (p - 1)) * tau) • gradient uExt (tau • x) := by
  simp only [_root_.gradient, (rescaledSol_eventuallyEq_of_eqOn hN p huExt_eq htau hx).fderiv_eq]
  exact gradient_const_mul_comp_smul (huExt.differentiable (by norm_num))
    (tau ^ (2 / (p - 1))) tau x

private lemma gradient_rescaledSol_ext_eq {N : ℕ} (hN : 2 ≤ N) (p : ℝ)
    {u uExt : Euc N → ℝ} (huExt_eq : Set.EqOn uExt u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) {x : Euc N} (hx : x ∈ upperHalfSpace hN) :
    gradient (rescaledSol p uExt tau) x = gradient (rescaledSol p u tau) x := by
  have h1 : fderiv ℝ (rescaledSol p uExt tau) x = fderiv ℝ (rescaledSol p u tau) x :=
    (rescaledSol_eventuallyEq_of_eqOn hN p huExt_eq htau hx).symm.fderiv_eq
  simp only [_root_.gradient, h1]

lemma integrableOn_rescaledSol_sq {N : ℕ} (hN : 2 ≤ N) (p R : ℝ)
    {u uExt : Euc N → ℝ} (huExt : ContDiff ℝ 2 uExt)
    (huExt_eq : Set.EqOn uExt u (closedUpperHalfSpace hN)) {tau : ℝ} (htau : 0 < tau) :
    IntegrableOn (fun x : Euc N ↦ rescaledSol p u tau x ^ 2) (halfBall hN R) := by
  have hcont : Continuous fun x : Euc N ↦ (tau ^ (2 / (p - 1)) * uExt (tau • x)) ^ 2 := by fun_prop
  exact (integrableOn_halfBall_of_continuous hN R hcont).congr_fun
    (fun x hx ↦ by
      rw [← rescaledSol_eq_of_eqOn hN p huExt_eq htau.le
        (upperHalfSpace_subset_closedUpperHalfSpace hN hx.2), rescaledSol_apply])
    (measurableSet_halfBall hN R)

private lemma laplacian_const_mul_comp_smul {N : ℕ} {f : Euc N → ℝ} (hf : ContDiff ℝ 2 f)
    (c tau : ℝ) (x : Euc N) :
    Δ (fun y ↦ c * f (tau • y)) x = c * tau ^ 2 * Δ f (tau • x) := by
  let b := stdOrthonormalBasis ℝ (Euc N)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfg : ContDiff ℝ 2 (fun y ↦ c * f (tau • y)) :=
    contDiff_const.mul (hf.comp (contDiff_id.const_smul tau))
  have hfg1 : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ c * f (tau • y))) := hfg.fderiv_right (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hfg1.differentiable one_ne_zero x),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hf1.differentiable one_ne_zero (tau • x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (fun y : Euc N ↦ fderiv ℝ (fun z ↦ c * f (tau • z)) y (b i)) =
      (c * tau) • fun y ↦ fderiv ℝ f (tau • y) (b i) :=
    funext fun y ↦ fderiv_const_mul_comp_smul_apply (hf.differentiable (by norm_num)) c tau y (b i)
  rw [h1]
  have ha : HasFDerivAt ((fderiv ℝ f) ∘ fun y : Euc N ↦ tau • y)
      ((fderiv ℝ (fderiv ℝ f) (tau • x)).comp (tau • ContinuousLinearMap.id ℝ (Euc N))) x :=
    (hf1.differentiable one_ne_zero (tau • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul tau)
  have h2 : HasFDerivAt (fun y : Euc N ↦ fderiv ℝ f (tau • y) (b i))
      (((fderiv ℝ (fderiv ℝ f) (tau • x)).comp
        (tau • ContinuousLinearMap.id ℝ (Euc N))).flip (b i)) x := by
    simpa using ha.clm_apply (hasFDerivAt_const (b i) x)
  have hR : HasFDerivAt (fun y : Euc N ↦ fderiv ℝ f y (b i))
      ((fderiv ℝ (fderiv ℝ f) (tau • x)).flip (b i)) (tau • x) := by
    simpa using (hf1.differentiable one_ne_zero (tau • x)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (b i) (tau • x))
  rw [(h2.const_smul (c * tau)).fderiv, hR.fderiv]
  simp only [smul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]; ring

private lemma rpow_two_div_sub_one_mul {tau p : ℝ} (htau : 0 < tau) (r : ℝ) :
    (tau ^ (2 / (p - 1))) ^ r = tau ^ (2 * r / (p - 1)) := by
  rw [← Real.rpow_mul htau.le]; congr 1; ring

/-! ### Rescaled Solution Equations and Scaling Derivative -/

/-- The rescaled function $u^\tau(x) = \tau^{\frac{2}{p-1}} u(\tau x)$ is $C^2$ on the closed
upper half-space $\overline{\mathbb{R}^N_+}$ for every $\tau > 0$. -/
theorem rescaledSol_contDiffOn {N : ℕ} (hN : 2 ≤ N) {p : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) :
    ContDiffOn ℝ 2 (rescaledSol p u tau) (closedUpperHalfSpace hN) :=
  contDiffOn_const.mul (hu.comp (contDiff_id.const_smul tau).contDiffOn
    fun _ hx ↦ smul_mem_closedUpperHalfSpace hN htau.le hx)

/-- The rescaled solution $u^\tau$ satisfies
$-\Delta u^\tau + \lambda \tau^2 u^\tau = |u^\tau|^{p-1} u^\tau$ in $\mathbb{R}^N_+$. -/
theorem rescaledSol_pde {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    {tau : ℝ} (htau : 0 < tau) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ upperHalfSpace hN) :
    -Δ (rescaledSol p u tau) x + lam * tau ^ 2 * rescaledSol p u tau x =
      |rescaledSol p u tau x| ^ (p - 1) * rescaledSol p u tau x := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu.contDiffOn
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hΔ : Δ (rescaledSol p u tau) x = tau ^ (2 / (p - 1)) * tau ^ 2 * Δ uExt (tau • x) := by
    rw [(laplacian_congr_nhds (rescaledSol_eventuallyEq_of_eqOn hN p huExt_eq htau hx)).eq_of_nhds,
      laplacian_const_mul_comp_smul huExt (tau ^ (2 / (p - 1))) tau x]
  have hev_u : uExt =ᶠ[𝓝 (tau • x)] u := by
    filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds
      (smul_mem_upperHalfSpace hN htau hx)] with y hy
    exact huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
  rw [hΔ, (laplacian_congr_nhds hev_u).eq_of_nhds, rescaledSol_apply]
  have hpde := hu.pde_eq (smul_mem_upperHalfSpace hN htau hx)
  have htau_pos : 0 < tau ^ (2 / (p - 1)) := Real.rpow_pos_of_pos htau _
  calc
    -(tau ^ (2 / (p - 1)) * tau ^ 2 * Δ u (tau • x)) +
        lam * tau ^ 2 * (tau ^ (2 / (p - 1)) * u (tau • x))
      = tau ^ (2 / (p - 1)) * tau ^ 2 * (-Δ u (tau • x) + lam * u (tau • x)) := by ring
    _ = tau ^ (2 / (p - 1)) * tau ^ 2 * (|u (tau • x)| ^ (p - 1) * u (tau • x)) := by rw [hpde]
    _ = (tau ^ (2 / (p - 1))) ^ (p - 1) * tau ^ (2 / (p - 1)) *
          |u (tau • x)| ^ (p - 1) * u (tau • x) := by
      rw [rpow_two_div_sub_one_mul htau (p - 1),
        show 2 * (p - 1) / (p - 1) = (2 : ℝ) by field_simp [hp0], Real.rpow_two]; ring
    _ = |tau ^ (2 / (p - 1)) * u (tau • x)| ^ (p - 1) * (tau ^ (2 / (p - 1)) * u (tau • x)) := by
      rw [abs_mul, abs_of_pos htau_pos, Real.mul_rpow htau_pos.le (abs_nonneg _)]; ring

private lemma outwardNormalDeriv_rescaledSol {N : ℕ} (hN : 2 ≤ N) (p : ℝ)
    {u : Euc N → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) {x : Euc N} (hx : x ∈ closedUpperHalfSpace hN) :
    outwardNormalDeriv hN (rescaledSol p u tau) x =
      tau ^ (2 / (p - 1)) * tau * outwardNormalDeriv hN u (tau • x) := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu
  have hudiff := uniqueDiffOn_closedUpperHalfSpace hN
  have htx : tau • x ∈ closedUpperHalfSpace hN := smul_mem_closedUpperHalfSpace hN htau.le hx
  have hcongr1 : fderivWithin ℝ (rescaledSol p u tau) (closedUpperHalfSpace hN) x =
      fderiv ℝ (fun y ↦ tau ^ (2 / (p - 1)) * uExt (tau • y)) x := by
    have hcd : ContDiff ℝ 2 (fun y : Euc N ↦ tau ^ (2 / (p - 1)) * uExt (tau • y)) :=
      contDiff_const.mul (huExt.comp (contDiff_id.const_smul tau))
    have heq : Set.EqOn (rescaledSol p u tau)
        (fun y ↦ tau ^ (2 / (p - 1)) * uExt (tau • y)) (closedUpperHalfSpace hN) := fun y hy ↦
      (rescaledSol_eq_of_eqOn hN p huExt_eq htau.le hy).symm
    rw [fderivWithin_congr heq (heq hx),
      ((hcd.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hudiff x hx)]
  have hcongr2 :
      fderivWithin ℝ u (closedUpperHalfSpace hN) (tau • x) = fderiv ℝ uExt (tau • x) := by
    rw [fderivWithin_congr huExt_eq.symm (huExt_eq.symm htx),
      ((huExt.differentiable (by norm_num)) (tau • x)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hudiff (tau • x) htx)]
  simp only [outwardNormalDeriv_def, hcongr1, hcongr2]
  exact fderiv_const_mul_comp_smul_apply (huExt.differentiable (by norm_num))
    (tau ^ (2 / (p - 1))) tau x (outwardUnitNormal hN)

/-- On $\Sigma_1$, the rescaled solution $u^\tau$ satisfies
$\frac{\partial u^\tau}{\partial \nu} = \tau^{1 - 2\frac{q-1}{p-1}} |u^\tau|^{q-1} u^\tau$. -/
theorem rescaledSol_sigmaOne {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    {tau : ℝ} (htau : 0 < tau) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sigmaOne hN) :
    outwardNormalDeriv hN (rescaledSol p u tau) x =
      tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
        |rescaledSol p u tau x| ^ (q - 1) * rescaledSol p u tau x := by
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [outwardNormalDeriv_rescaledSol hN p hu.contDiffOn htau
      (sigmaOne_subset_closedUpperHalfSpace hN hx),
    hu.sigmaOne_eq (smul_mem_sigmaOne hN htau hx), rescaledSol_apply]
  have htau_pos : 0 < tau ^ (2 / (p - 1)) := Real.rpow_pos_of_pos htau _
  rw [abs_mul, abs_of_pos htau_pos, Real.mul_rpow htau_pos.le (abs_nonneg _),
    rpow_two_div_sub_one_mul htau (q - 1)]
  have hexp : 1 - 2 * ((q - 1) / (p - 1)) + 2 * (q - 1) / (p - 1) = (1 : ℝ) := by
    field_simp [hp0]; ring
  calc
    tau ^ (2 / (p - 1)) * tau * (|u (tau • x)| ^ (q - 1) * u (tau • x))
      = (tau ^ (1 - 2 * ((q - 1) / (p - 1))) * tau ^ (2 * (q - 1) / (p - 1))) *
          tau ^ (2 / (p - 1)) * |u (tau • x)| ^ (q - 1) * u (tau • x) := by
      rw [← Real.rpow_add htau, hexp, Real.rpow_one]; ring
    _ = tau ^ (1 - 2 * ((q - 1) / (p - 1))) *
          (tau ^ (2 * (q - 1) / (p - 1)) * |u (tau • x)| ^ (q - 1)) *
          (tau ^ (2 / (p - 1)) * u (tau • x)) := by ring

/-- On $\Sigma_2$, the rescaled mixed Neumann solution satisfies
$\frac{\partial u^\tau}{\partial \nu} = 0$. -/
theorem rescaledSol_sigmaTwo_neumann {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsMixedNeumannSol hN p q lam u)
    {tau : ℝ} (htau : 0 < tau) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sigmaTwo hN) :
    outwardNormalDeriv hN (rescaledSol p u tau) x = 0 := by
  obtain ⟨hcd, _, _, hsig2⟩ := hu
  rw [outwardNormalDeriv_rescaledSol hN p hcd htau (sigmaTwo_subset_closedUpperHalfSpace hN hx),
    hsig2 (tau • x) (smul_mem_sigmaTwo hN htau hx), mul_zero]

/-- On $\Sigma_2$, the rescaled mixed Dirichlet--Neumann solution satisfies $u^\tau = 0$. -/
theorem rescaledSol_sigmaTwo_dirichlet {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsMixedDirichletSol hN p q lam u)
    {tau : ℝ} (htau : 0 < tau) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sigmaTwo hN) :
    rescaledSol p u tau x = 0 := by
  obtain ⟨_, _, _, hsig2⟩ := hu
  rw [rescaledSol_apply, hsig2 (tau • x) (smul_mem_sigmaTwo hN htau hx), mul_zero]

/-- Scaling derivative $\frac{d u^\tau}{d\tau}(x) =
\tau^{-1}\bigl(\frac{2}{p-1} u^\tau(x) + \langle x, \nabla u^\tau(x)\rangle\bigr)$. -/
@[expose] def rescaledTauDeriv {N : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  tau⁻¹ * ((2 / (p - 1)) * rescaledSol p u tau x + ⟪x, gradient (rescaledSol p u tau) x⟫_ℝ)

/-- Unfolding lemma for `rescaledTauDeriv`. -/
lemma rescaledTauDeriv_def {N : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rescaledTauDeriv p u tau x =
      tau⁻¹ * ((2 / (p - 1)) * rescaledSol p u tau x + ⟪x, gradient (rescaledSol p u tau) x⟫_ℝ) :=
  rfl

private lemma hasDerivAt_rescaledSol_of_differentiable {N : ℕ} (p : ℝ)
    {u : Euc N → ℝ} (hu : Differentiable ℝ u) {tau : ℝ} (htau : 0 < tau) (x : Euc N) :
    HasDerivAt (fun t ↦ rescaledSol p u t x) (rescaledTauDeriv p u tau x) tau := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 / (p - 1)))
      ((2 / (p - 1)) * tau ^ (2 / (p - 1) - 1)) tau :=
    Real.hasDerivAt_rpow_const (Or.inl htau.ne')
  have h2 : HasDerivAt (u ∘ fun t : ℝ ↦ t • x) (fderiv ℝ u (tau • x) x) tau := by
    simpa using (hu (tau • x)).hasFDerivAt.comp_hasDerivAt tau ((hasDerivAt_id tau).smul_const x)
  refine (h1.mul h2).congr_deriv ?_
  have hfn : rescaledSol p u tau = fun y ↦ tau ^ (2 / (p - 1)) * u (tau • y) := rfl
  rw [rescaledTauDeriv_def, rescaledSol_apply, hfn,
    gradient_const_mul_comp_smul hu (tau ^ (2 / (p - 1))) tau x,
    real_inner_smul_right, real_inner_comm (gradient u (tau • x)) x, inner_gradient_left,
    show tau ^ (2 / (p - 1) - 1) = tau⁻¹ * tau ^ (2 / (p - 1)) by
      rw [sub_eq_add_neg, Real.rpow_add htau, Real.rpow_neg_one]; ring]
  simp only [Function.comp_apply]
  field_simp [htau.ne']

/-- Scaling derivative identity Eq. (2.10): for $x \in \mathbb{R}^N_+$ and $\tau > 0$,
$\frac{d}{d\tau} u^\tau(x) = \tau^{-1}\bigl(\frac{2}{p-1} u^\tau(x) +
\langle x, \nabla u^\tau(x)\rangle\bigr)$. -/
theorem hasDerivAt_rescaledSol {N : ℕ} (hN : 2 ≤ N) {p : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ upperHalfSpace hN) :
    HasDerivAt (fun t ↦ rescaledSol p u t x) (rescaledTauDeriv p u tau x) tau := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu
  have hev_t : (fun t ↦ rescaledSol p u t x) =ᶠ[𝓝 tau] (fun t ↦ rescaledSol p uExt t x) := by
    filter_upwards [Ioo_mem_nhds (half_lt_self htau) (lt_add_one tau)] with t ht
    have ht0 : 0 < t := lt_trans (half_pos htau) ht.1
    exact (rescaledSol_eq_of_eqOn hN p huExt_eq ht0.le
      (upperHalfSpace_subset_closedUpperHalfSpace hN hx)).symm
  have hev_x : rescaledSol p u tau =ᶠ[𝓝 x] rescaledSol p uExt tau :=
    rescaledSol_eventuallyEq_of_eqOn hN p huExt_eq htau hx
  have hgrad : gradient (rescaledSol p u tau) x = gradient (rescaledSol p uExt tau) x := by
    simp only [_root_.gradient, hev_x.fderiv_eq]
  have hderiv_eq : rescaledTauDeriv p u tau x = rescaledTauDeriv p uExt tau x := by
    simp only [rescaledTauDeriv_def, hev_x.eq_of_nhds, hgrad]
  rw [hderiv_eq]
  exact (hasDerivAt_rescaledSol_of_differentiable p (huExt.differentiable (by norm_num)) htau x)
    |>.congr_of_eventuallyEq hev_t

/-! ### Proposition 1.2: Monotonicity Identity Eq. (1.9) and Nonnegativity -/

private lemma hasDerivAt_abs_rpow_add_one {r : ℝ} (hr : 1 ≤ r) (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ (r + 1)) ((r + 1) * |z| ^ (r - 1) * z) z := by
  have heq : (fun y : ℝ ↦ |y| ^ (r + 1)) = fun y : ℝ ↦ (y * y) ^ ((r + 1) / 2) := by
    ext y; rw [← sq, ← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg y)]
    congr 1; push_cast; ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ((r + 1) / 2))
      (((r + 1) / 2) * (z * z) ^ ((r + 1) / 2 - 1)) (z * z) :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have hsq : HasDerivAt (fun y : ℝ ↦ y * y) (1 * z + z * 1) z :=
    (hasDerivAt_id z).mul (hasDerivAt_id z)
  have hcomp : HasDerivAt ((fun s : ℝ ↦ s ^ ((r + 1) / 2)) ∘ (fun y : ℝ ↦ y * y))
      (((r + 1) / 2 * (z * z) ^ ((r + 1) / 2 - 1)) * (1 * z + z * 1)) z :=
    HasDerivAt.comp (h := fun y : ℝ ↦ y * y) (h₂ := fun s : ℝ ↦ s ^ ((r + 1) / 2)) z h1 hsq
  refine hcomp.congr_deriv ?_
  have hpow : (z * z) ^ ((r + 1) / 2 - 1) = |z| ^ (r - 1) := by
    rw [← sq, ← sq_abs z, ← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
    congr 1; push_cast; ring
  rw [hpow]; ring

private lemma gradient_rescaledTauDeriv_eq {N : ℕ} (p : ℝ)
    {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u) {tau : ℝ} (htau : 0 < tau) (x : Euc N) :
    gradient (rescaledTauDeriv p u tau) x =
      (((2 / (p - 1)) * tau ^ (2 / (p - 1) - 1) * tau + tau ^ (2 / (p - 1)))) •
          gradient u (tau • x) +
        (tau ^ (2 / (p - 1)) * tau) • fderiv ℝ (gradient u) (tau • x) x := by
  have hudiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hgradu1 : ContDiff ℝ 1 (gradient u) := contDiff_one_gradient_of_contDiff_two hu
  have hsymm : IsSymmSndFDerivAt ℝ u (tau • x) := hu.contDiffAt.isSymmSndFDerivAt (by norm_num)
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real]
  have hfn' : rescaledTauDeriv p u tau =
      tau⁻¹ • (((2 / (p - 1)) * tau ^ (2 / (p - 1))) • (u ∘ fun y : Euc N ↦ tau • y) +
        (tau ^ (2 / (p - 1)) * tau) • fun y : Euc N ↦ fderiv ℝ u (tau • y) y) := by
    ext y
    have hfn : rescaledSol p u tau = fun z ↦ tau ^ (2 / (p - 1)) * u (tau • z) := rfl
    simp only [rescaledTauDeriv_def, rescaledSol_apply, hfn,
      gradient_const_mul_comp_smul hudiff (tau ^ (2 / (p - 1))) tau y,
      real_inner_smul_right, Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
    rw [real_inner_comm (gradient u (tau • y)) y, inner_gradient_left]; ring
  rw [hfn']
  have hd1 : HasFDerivAt (u ∘ fun y : Euc N ↦ tau • y)
      ((fderiv ℝ u (tau • x)).comp (tau • ContinuousLinearMap.id ℝ (Euc N))) x :=
    (hudiff (tau • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul tau)
  have hd2_left : HasFDerivAt ((fderiv ℝ u) ∘ fun y : Euc N ↦ tau • y)
      ((fderiv ℝ (fderiv ℝ u) (tau • x)).comp (tau • ContinuousLinearMap.id ℝ (Euc N))) x :=
    (hdu1.differentiable one_ne_zero (tau • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul tau)
  have hd2 : HasFDerivAt (fun y : Euc N ↦ fderiv ℝ u (tau • y) y)
      ((fderiv ℝ u (tau • x)).comp (ContinuousLinearMap.id ℝ (Euc N)) +
        ((fderiv ℝ (fderiv ℝ u) (tau • x)).comp
          (tau • ContinuousLinearMap.id ℝ (Euc N))).flip x) x := by
    simpa using hd2_left.clm_apply (hasFDerivAt_id x)
  rw [(((hd1.const_smul ((2 / (p - 1)) * tau ^ (2 / (p - 1)))).add
    (hd2.const_smul (tau ^ (2 / (p - 1)) * tau))).const_smul tau⁻¹).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hhess : ⟪fderiv ℝ (gradient u) (tau • x) x, v⟫_ℝ = fderiv ℝ (fderiv ℝ u) (tau • x) v x := by
    have hinner : ⇑(innerSL ℝ v) ∘ gradient u = fun y ↦ fderiv ℝ u y v := funext fun y ↦ by
      rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm, inner_gradient_left]
    have hL : HasFDerivAt (⇑(innerSL ℝ v) ∘ gradient u)
        ((innerSL ℝ v).comp (fderiv ℝ (gradient u) (tau • x))) (tau • x) :=
      (innerSL ℝ v).hasFDerivAt.comp (tau • x)
        (hgradu1.differentiable one_ne_zero (tau • x)).hasFDerivAt
    have hR : HasFDerivAt (fun y : Euc N ↦ fderiv ℝ u y v)
        ((fderiv ℝ (fderiv ℝ u) (tau • x)).flip v) (tau • x) := by
      simpa using (hdu1.differentiable one_ne_zero (tau • x)).hasFDerivAt.clm_apply
        (hasFDerivAt_const v (tau • x))
    have heq' : (fderiv ℝ (⇑(innerSL ℝ v) ∘ gradient u) (tau • x)) x =
        (fderiv ℝ (fun y : Euc N ↦ fderiv ℝ u y v) (tau • x)) x := by rw [hinner]
    rw [hL.fderiv, hR.fderiv] at heq'
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.flip_apply] at heq'
    rw [real_inner_comm] at heq'; rw [heq', hsymm.eq x v]
  rw [hhess, ← inner_gradient_left,
    show tau ^ (2 / (p - 1) - 1) = tau⁻¹ * tau ^ (2 / (p - 1)) by
      rw [sub_eq_add_neg, Real.rpow_add htau, Real.rpow_neg_one]; ring]
  field_simp [htau.ne']; ring

private lemma hasDerivAt_gradient_rescaledSol {N : ℕ} (p : ℝ)
    {u : Euc N → ℝ} (hu : ContDiff ℝ 2 u) {tau : ℝ} (htau : 0 < tau) (x : Euc N) :
    HasDerivAt (fun t ↦ gradient (rescaledSol p u t) x)
      (gradient (rescaledTauDeriv p u tau) x) tau := by
  have hudiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hgradu1 : ContDiff ℝ 1 (gradient u) := contDiff_one_gradient_of_contDiff_two hu
  have heq : (fun t ↦ gradient (rescaledSol p u t) x) =
      (fun t : ℝ ↦ t ^ (2 / (p - 1)) * t) • (gradient u ∘ fun t : ℝ ↦ t • x) := funext fun t ↦ by
    have hfn : rescaledSol p u t = fun y ↦ t ^ (2 / (p - 1)) * u (t • y) := rfl
    rw [hfn, gradient_const_mul_comp_smul hudiff (t ^ (2 / (p - 1))) t x]; rfl
  rw [heq, gradient_rescaledTauDeriv_eq p hu htau x]
  have hc : HasDerivAt (fun t : ℝ ↦ t ^ (2 / (p - 1)) * t)
      (((2 / (p - 1)) * tau ^ (2 / (p - 1) - 1)) * tau + tau ^ (2 / (p - 1)) * 1) tau :=
    (Real.hasDerivAt_rpow_const (Or.inl htau.ne')).mul (hasDerivAt_id tau)
  have hg : HasDerivAt (gradient u ∘ fun t : ℝ ↦ t • x)
      (fderiv ℝ (gradient u) (tau • x) x) tau := by
    simpa using (hgradu1.differentiable one_ne_zero (tau • x)).hasFDerivAt.comp_hasDerivAt tau
      ((hasDerivAt_id tau).smul_const x)
  refine (hc.smul hg).congr_deriv ?_; simp only [Function.comp_apply, mul_one]; abel

private lemma hausdorff_ridge_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    μHE[N - 1] {x : Euc N | x (lastIdx hN) = 0 ∧ x (firstIdx hN) = 0} = 0 := by
  let ridge : Submodule ℝ (Euc N) :=
    (LinearMap.ker (EuclideanSpace.proj (lastIdx hN)).toLinearMap) ⊓
    (LinearMap.ker (EuclideanSpace.proj (firstIdx hN)).toLinearMap)
  have hridge_eq : (ridge : Set (Euc N)) =
      {x | x (lastIdx hN) = 0 ∧ x (firstIdx hN) = 0} := by ext x; simp [ridge]
  have hdim_le : Module.finrank ℝ ridge ≤ N - 2 := by
    let f : ridge →ₗ[ℝ] ({i : Fin N // i ≠ lastIdx hN ∧ i ≠ firstIdx hN} → ℝ) :=
      { toFun := fun x i ↦ (x : Euc N) i.1
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
    have hinj : Function.Injective f := by
      intro x y hxy; ext i
      by_cases hi1 : i = lastIdx hN
      · subst hi1; exact x.2.1.trans y.2.1.symm
      · by_cases hi2 : i = firstIdx hN
        · subst hi2; exact x.2.2.trans y.2.2.symm
        · exact congrFun hxy ⟨i, hi1, hi2⟩
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi] at hle
    have hset : ({i : Fin N // i ≠ lastIdx hN ∧ i ≠ firstIdx hN}) ≃
        ({i : Fin N // i ∉ ({lastIdx hN, firstIdx hN} : Finset (Fin N))}) :=
      Equiv.subtypeEquivRight fun i ↦ by simp [not_or]
    have hcard : Fintype.card {i : Fin N // i ≠ lastIdx hN ∧ i ≠ firstIdx hN} = N - 2 := by
      rw [Fintype.card_congr hset, Fintype.card_subtype_compl, Fintype.card_fin]
      rw [Fintype.card_coe, Finset.card_pair (firstIdx_ne_lastIdx hN).symm]
    omega
  rw [← hridge_eq]
  have hfin_ball : ∀ R : ℝ, μHE[Module.finrank ℝ ridge]
      (Metric.ball (0 : Euc N) R ∩ ridge) ≠ (⊤ : ℝ≥0∞) := by
    intro R
    have hpre := (isometry_subtype_coe (α := Euc N) (s := (ridge : Set (Euc N))))
      |>.euclideanHausdorffMeasure_preimage
        (d := Module.finrank ℝ ridge) (Metric.ball (0 : Euc N) R)
    rw [Subtype.range_coe] at hpre
    rw [← hpre, InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ridge)]
    have hpre_ball : ((Subtype.val : ridge → Euc N) ⁻¹' Metric.ball (0 : Euc N) R) ⊆
        Metric.ball (0 : ridge) R := fun y hy ↦ by simpa using hy
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hpre_ball)
  have hsub : (ridge : Set (Euc N)) ⊆ ⋃ n : ℕ, Metric.ball (0 : Euc N) (n + 1) ∩ ridge := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n, ⟨mem_ball_zero_iff.mpr (by linarith), hx⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦
    (MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top
      (d₁ := Module.finrank ℝ ridge) (d₂ := N - 1) (by omega)
      (Metric.ball (0 : Euc N) (n + 1) ∩ ridge)).resolve_right (hfin_ball (n + 1)))

private lemma integrableOn_flatDisk_of_continuous {N : ℕ} (hN : 2 ≤ N)
    {g : Euc N → ℝ} (hg : Continuous g) :
    IntegrableOn g (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) μHE[N - 1] := by
  let D : Set (Euc N) := Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN
  have hmeas : MeasurableSet D :=
    measurableSet_ball.inter
      (isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous continuous_const).measurableSet
  let H := (ℝ ∙ inwardUnitNormal hN)ᗮ
  let emb : H → Euc N := Subtype.val
  have hemb_meas : MeasurableEmbedding emb :=
    H.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hsub : D ⊆ {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} := fun x hx ↦ by
    rw [mem_ofPred_eq, inner_inwardUnitNormal]; exact hx.2
  have hpre : emb ⁻¹' D ⊆ Metric.ball (0 : H) 1 := fun y hy ↦ by
    simpa [D, emb] using hy.1
  have hfin : μHE[N - 1] D ≠ (⊤ : ℝ≥0∞) := by
    have hfinE : Module.finrank ℝ (Euc N) - 1 = N - 1 := by rw [finrank_euclideanSpace_fin]
    have hres :
        (μHE[N - 1] : Measure (Euc N)).restrict {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} =
          (volume : Measure H).map emb := by
      rw [← hfinE, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq
        (norm_inwardUnitNormal hN) 0]
      simp [emb]; rfl
    have hcalc : μHE[N - 1] D ≤ (volume : Measure H) (Metric.ball (0 : H) 1) := by
      calc μHE[N - 1] D
          = ((μHE[N - 1] : Measure (Euc N)).restrict
              {x : Euc N | ⟪x, inwardUnitNormal hN⟫_ℝ = 0}) D := by
              rw [Measure.restrict_apply hmeas, inter_eq_left.mpr hsub]
        _ = (volume : Measure H) (emb ⁻¹' D) := by rw [hres, hemb_meas.map_apply]
        _ ≤ (volume : Measure H) (Metric.ball (0 : H) 1) := measure_mono hpre
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne hcalc
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : Euc N) 1).exists_bound_of_continuousOn hg.continuousOn
  exact Measure.integrableOn_of_bounded hfin hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem hmeas fun x hx ↦ hM x (ball_subset_closedBall hx.1))

private lemma hausdorff_flatDisk_one_ne_top {N : ℕ} (hN : 2 ≤ N) :
    μHE[N - 1] (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) ≠ (∞ : ℝ≥0∞) :=
  (((integrableOn_const_iff).mp (integrableOn_flatDisk_of_continuous hN
    (continuous_const (y := (1 : ℝ))))).resolve_left (by simp)).ne

private lemma hausdorff_halfSphere_one_ne_top {N : ℕ} (hN : 2 ≤ N) :
    μHE[N - 1] (halfSphere hN 1) ≠ (∞ : ℝ≥0∞) := by
  have hfinE : Module.finrank ℝ (Euc N) - 1 = N - 1 := by rw [finrank_euclideanSpace_fin]
  have hlt : μHE[N - 1] (Metric.sphere (0 : Euc N) 1) < (⊤ : ℝ≥0∞) := by
    rw [← hfinE, TauCeti.euclideanHausdorffMeasure_sphere 0 one_pos]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      measure_ball_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  exact (lt_of_le_of_lt (measure_mono inter_subset_left) hlt).ne

private lemma integrableOn_halfSphere_of_continuous {N : ℕ} (hN : 2 ≤ N)
    {g : Euc N → ℝ} (hg : Continuous g) :
    IntegrableOn g (halfSphere hN 1) μHE[N - 1] := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Euc N) 1).exists_bound_of_continuousOn hg.continuousOn
  exact Measure.integrableOn_of_bounded (hausdorff_halfSphere_one_ne_top hN) hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_halfSphere hN 1) fun x hx ↦ hM x hx.1)

private lemma continuousOn_rescaledSol_and_deriv {N : ℕ} (p : ℝ)
    {uExt : Euc N → ℝ} (huExt : ContDiff ℝ 2 uExt) :
    ContinuousOn (fun z : ℝ × Euc N ↦ rescaledSol p uExt z.1 z.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × Euc N ↦ gradient (rescaledSol p uExt z.1) z.2) (Ioi 0 ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × Euc N ↦ rescaledTauDeriv p uExt z.1 z.2) (Ioi 0 ×ˢ univ) := by
  have hudiff : Differentiable ℝ uExt := huExt.differentiable (by norm_num)
  have hrpow1 : ContinuousOn (fun z : ℝ × Euc N ↦ z.1 ^ (2 / (p - 1))) (Ioi 0 ×ˢ univ) :=
    fun z hz ↦ (Real.continuousAt_rpow_const z.1 _ (Or.inl hz.1.ne')).comp_continuousWithinAt
      continuous_fst.continuousWithinAt
  have hv : ContinuousOn (fun z : ℝ × Euc N ↦ rescaledSol p uExt z.1 z.2) (Ioi 0 ×ˢ univ) :=
    hrpow1.mul (huExt.continuous.comp (continuous_fst.smul continuous_snd)).continuousOn
  have hgv : ContinuousOn (fun z : ℝ × Euc N ↦ gradient (rescaledSol p uExt z.1) z.2)
      (Ioi 0 ×ˢ univ) := by
    have heq : (fun z : ℝ × Euc N ↦ gradient (rescaledSol p uExt z.1) z.2) =
        fun z ↦ (z.1 ^ (2 / (p - 1)) * z.1) • gradient uExt (z.1 • z.2) := by
      funext z; exact gradient_const_mul_comp_smul hudiff (z.1 ^ (2 / (p - 1))) z.1 z.2
    rw [heq]
    exact (hrpow1.mul continuous_fst.continuousOn).smul
      ((continuous_gradient_of_contDiff_two huExt).comp
        (continuous_fst.smul continuous_snd)).continuousOn
  have hv' : ContinuousOn (fun z : ℝ × Euc N ↦ rescaledTauDeriv p uExt z.1 z.2)
      (Ioi 0 ×ˢ univ) := by
    have hinv : ContinuousOn (fun z : ℝ × Euc N ↦ z.1⁻¹) (Ioi 0 ×ˢ univ) := fun z hz ↦
      (continuousAt_inv₀ hz.1.ne').comp_continuousWithinAt continuous_fst.continuousWithinAt
    exact hinv.mul ((continuousOn_const.mul hv).add (continuous_snd.continuousOn.inner hgv))
  exact ⟨hv, hgv, hv'⟩

private lemma hasDerivAt_integral_abs_rpow_rescaledSol {N : ℕ} (p r : ℝ) (hr : 1 ≤ r)
    {uExt : Euc N → ℝ} (huExt : ContDiff ℝ 2 uExt)
    {μ : Measure (Euc N)} {s : Set (Euc N)} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ Metric.closedBall 0 1) (hs_fin : μ s ≠ (∞ : ℝ≥0∞))
    (h_int_cont : ∀ g : Euc N → ℝ, Continuous g → IntegrableOn g s μ)
    {tau : ℝ} (htau : 0 < tau) :
    HasDerivAt (fun t ↦ ∫ x in s, |rescaledSol p uExt t x| ^ (r + 1) ∂μ)
      (∫ x in s, (r + 1) * |rescaledSol p uExt tau x| ^ (r - 1) *
        rescaledSol p uExt tau x * rescaledTauDeriv p uExt tau x ∂μ) tau := by
  have hudiff : Differentiable ℝ uExt := huExt.differentiable (by norm_num)
  obtain ⟨hv, _, hv'⟩ := continuousOn_rescaledSol_and_deriv p huExt
  let G' : ℝ → Euc N → ℝ := fun t x ↦
    (r + 1) * |rescaledSol p uExt t x| ^ (r - 1) *
      rescaledSol p uExt t x * rescaledTauDeriv p uExt t x
  have hG'_cont : ContinuousOn (fun z : ℝ × Euc N ↦ G' z.1 z.2) (Ioi 0 ×ˢ univ) :=
    ((continuousOn_const.mul (ContinuousOn.rpow_const hv.abs
      fun _ _ ↦ Or.inr (by linarith))).mul hv).mul hv'
  let I : Set ℝ := Ioo (tau / 2) (tau + 1)
  have hI : I ∈ 𝓝 tau := Ioo_mem_nhds (by linarith) (by linarith)
  have hI_sub : Icc (tau / 2) (tau + 1) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le (by linarith) ht.1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Euc N) 1))
    |>.exists_bound_of_continuousOn (hG'_cont.mono (Set.prod_mono hI_sub (subset_univ _)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := G') (bound := fun _ ↦ M) hI
    ?_ ?_ ?_ ?_ (integrableOn_const (hs := hs_fin)) ?_).2
  · filter_upwards [hI] with t ht
    have h2 : Continuous fun x : Euc N ↦ rescaledSol p uExt t x :=
      hv.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨hI_sub (Ioo_subset_Icc_self ht), trivial⟩
    exact (h2.abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn.aestronglyMeasurable
      hs_meas
  · have h2 : Continuous fun x : Euc N ↦ rescaledSol p uExt tau x :=
      hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨htau, trivial⟩
    exact h_int_cont _ (h2.abs.rpow_const fun _ ↦ Or.inr (by linarith))
  · exact (hG'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨htau, trivial⟩).continuousOn.aestronglyMeasurable hs_meas
  · filter_upwards [ae_restrict_mem hs_meas] with x hx t ht
    exact (Real.norm_eq_abs _).le.trans (hM (t, x) ⟨Ioo_subset_Icc_self ht, hs_sub hx⟩)
  · filter_upwards [ae_restrict_mem hs_meas] with x _ t ht
    exact (hasDerivAt_abs_rpow_add_one hr (rescaledSol p uExt t x)).comp t
      (hasDerivAt_rescaledSol_of_differentiable p hudiff (hI_sub (Ioo_subset_Icc_self ht)) x)

private lemma hasDerivAt_halfSphere_sq_of_ext {N : ℕ} (hN : 2 ≤ N) (p : ℝ)
    {uExt : Euc N → ℝ} (huExt : ContDiff ℝ 2 uExt) {tau : ℝ} (htau : 0 < tau) :
    HasDerivAt (fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p uExt t x| ^ 2 ∂μHE[N - 1])
      (∫ x in halfSphere hN 1,
        2 * rescaledSol p uExt tau x * rescaledTauDeriv p uExt tau x ∂μHE[N - 1]) tau := by
  have hd := hasDerivAt_integral_abs_rpow_rescaledSol p 1 le_rfl huExt
    (measurableSet_halfSphere hN 1) (fun _ hx ↦ sphere_subset_closedBall hx.1)
    (hausdorff_halfSphere_one_ne_top hN) (fun _ hg ↦ integrableOn_halfSphere_of_continuous hN hg)
    htau
  have heq_f :
      (fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p uExt t x| ^ ((1 : ℝ) + 1) ∂μHE[N - 1]) =
      fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p uExt t x| ^ 2 ∂μHE[N - 1] := by
    ext t; refine setIntegral_congr_fun (measurableSet_halfSphere hN 1) fun x _ ↦ ?_
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [heq_f] at hd
  refine hd.congr_deriv (setIntegral_congr_fun (measurableSet_halfSphere hN 1) fun x _ ↦ ?_)
  rw [sub_self, Real.rpow_zero]; ring

lemma differentiableAt_halfSphere_sq {N : ℕ} (hN : 2 ≤ N) {p : ℝ}
    {u : Euc N → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) :
    DifferentiableAt ℝ
      (fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1]) tau := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu
  have hev : (fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p uExt t x| ^ 2 ∂μHE[N - 1]) =ᶠ[𝓝 tau]
      fun t ↦ ∫ x in halfSphere hN 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1] := by
    filter_upwards [isOpen_Ioi.mem_nhds htau] with t ht
    refine setIntegral_congr_fun (measurableSet_halfSphere hN 1) fun x hx ↦ ?_
    rw [rescaledSol_eq_of_eqOn hN p huExt_eq ht.le
      (upperHalfSpace_subset_closedUpperHalfSpace hN hx.2)]
  exact ((hasDerivAt_halfSphere_sq_of_ext hN p huExt htau).congr_of_eventuallyEq hev.symm)
    |>.differentiableAt

private lemma hasDerivAt_bulk_monotonicity {N : ℕ} (hN : 2 ≤ N) {p lam : ℝ} (hp : 1 < p)
    {uExt : Euc N → ℝ} (huExt : ContDiff ℝ 2 uExt) {tau : ℝ} (htau : 0 < tau) :
    HasDerivAt
      (fun t ↦ ∫ x in halfBall hN 1,
        (1 / 2 * ‖gradient (rescaledSol p uExt t) x‖ ^ 2 +
          lam * t ^ 2 / 2 * |rescaledSol p uExt t x| ^ 2 -
          1 / (p + 1) * |rescaledSol p uExt t x| ^ (p + 1)))
      (∫ x in halfBall hN 1,
        (⟪gradient (rescaledSol p uExt tau) x, gradient (rescaledTauDeriv p uExt tau) x⟫_ℝ +
          lam * tau * rescaledSol p uExt tau x ^ 2 +
          lam * tau ^ 2 * rescaledSol p uExt tau x * rescaledTauDeriv p uExt tau x -
          |rescaledSol p uExt tau x| ^ (p - 1) * rescaledSol p uExt tau x *
            rescaledTauDeriv p uExt tau x))
      tau := by
  have hudiff : Differentiable ℝ uExt := huExt.differentiable (by norm_num)
  have hgradu1 : ContDiff ℝ 1 (gradient uExt) := contDiff_one_gradient_of_contDiff_two huExt
  obtain ⟨hv, hgv, hv'⟩ := continuousOn_rescaledSol_and_deriv p huExt
  have hrpow1 : ContinuousOn (fun z : ℝ × Euc N ↦ z.1 ^ (2 / (p - 1))) (Ioi 0 ×ˢ univ) :=
    fun z hz ↦ (Real.continuousAt_rpow_const z.1 _ (Or.inl hz.1.ne')).comp_continuousWithinAt
      continuous_fst.continuousWithinAt
  have hrpow2 : ContinuousOn (fun z : ℝ × Euc N ↦ z.1 ^ (2 / (p - 1) - 1)) (Ioi 0 ×ˢ univ) :=
    fun z hz ↦ (Real.continuousAt_rpow_const z.1 _ (Or.inl hz.1.ne')).comp_continuousWithinAt
      continuous_fst.continuousWithinAt
  have hgradv'_cont :
      ContinuousOn (fun z : ℝ × Euc N ↦ gradient (rescaledTauDeriv p uExt z.1) z.2)
        (Ioi 0 ×ˢ univ) := by
    refine ContinuousOn.congr ?_ fun z hz ↦ gradient_rescaledTauDeriv_eq p huExt hz.1 z.2
    have hfd_cont : Continuous fun z : ℝ × Euc N ↦ fderiv ℝ (gradient uExt) (z.1 • z.2) z.2 :=
      ((hgradu1.continuous_fderiv one_ne_zero).comp
        (continuous_fst.smul continuous_snd)).clm_apply continuous_snd
    exact (((continuousOn_const.mul hrpow2).mul continuous_fst.continuousOn).add hrpow1 |>.smul
      (hgradu1.continuous.comp (continuous_fst.smul continuous_snd)).continuousOn).add
      ((hrpow1.mul continuous_fst.continuousOn).smul hfd_cont.continuousOn)
  let G₁ : ℝ → Euc N → ℝ := fun t x ↦
    1 / 2 * ‖gradient (rescaledSol p uExt t) x‖ ^ 2 +
      lam * t ^ 2 / 2 * |rescaledSol p uExt t x| ^ 2 -
      1 / (p + 1) * |rescaledSol p uExt t x| ^ (p + 1)
  let G₁' : ℝ → Euc N → ℝ := fun t x ↦
    ⟪gradient (rescaledSol p uExt t) x, gradient (rescaledTauDeriv p uExt t) x⟫_ℝ +
      lam * t * rescaledSol p uExt t x ^ 2 +
      lam * t ^ 2 * rescaledSol p uExt t x * rescaledTauDeriv p uExt t x -
      |rescaledSol p uExt t x| ^ (p - 1) * rescaledSol p uExt t x *
        rescaledTauDeriv p uExt t x
  have hG₁'_cont : ContinuousOn (fun z : ℝ × Euc N ↦ G₁' z.1 z.2) (Ioi 0 ×ˢ univ) :=
    (((hgv.inner hgradv'_cont).add
      ((continuousOn_const.mul continuous_fst.continuousOn).mul (hv.pow 2))).add
      (((continuousOn_const.mul (continuous_fst.continuousOn.pow 2)).mul hv).mul hv')).sub
      (((ContinuousOn.rpow_const hv.abs fun _ _ ↦ Or.inr (by linarith)).mul hv).mul hv')
  let I : Set ℝ := Ioo (tau / 2) (tau + 1)
  have hI : I ∈ 𝓝 tau := Ioo_mem_nhds (by linarith) (by linarith)
  have hI_sub : Icc (tau / 2) (tau + 1) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le (by linarith) ht.1
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Euc N) 1))
    |>.exists_bound_of_continuousOn (hG₁'_cont.mono (Set.prod_mono hI_sub (subset_univ _)))
  have hbulk_meas := measurableSet_halfBall hN 1
  have hbulk_fin : volume (halfBall hN 1) ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G₁) (F' := G₁')
    (bound := fun _ ↦ M₁) hI ?_ ?_ ?_ ?_ (integrableOn_const (hs := hbulk_fin)) ?_).2
  · filter_upwards [hI] with t ht
    have ht0 : t ∈ Ioi 0 := hI_sub (Ioo_subset_Icc_self ht)
    have h1 : Continuous fun x : Euc N ↦ gradient (rescaledSol p uExt t) x :=
      hgv.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht0, trivial⟩
    have h2 : Continuous fun x : Euc N ↦ rescaledSol p uExt t x :=
      hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht0, trivial⟩
    exact (((continuous_const.mul (h1.norm.pow 2)).add
      (continuous_const.mul (h2.abs.pow 2))).sub
      (continuous_const.mul
        (h2.abs.rpow_const fun _ ↦ Or.inr (by linarith)))).continuousOn.aestronglyMeasurable
      hbulk_meas
  · have h1 : Continuous fun x : Euc N ↦ gradient (rescaledSol p uExt tau) x :=
      hgv.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨htau, trivial⟩
    have h2 : Continuous fun x : Euc N ↦ rescaledSol p uExt tau x :=
      hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨htau, trivial⟩
    exact integrableOn_halfBall_of_continuous hN 1
      (((continuous_const.mul (h1.norm.pow 2)).add
        (continuous_const.mul (h2.abs.pow 2))).sub
        (continuous_const.mul (h2.abs.rpow_const fun _ ↦ Or.inr (by linarith))))
  · exact (hG₁'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨htau, trivial⟩).continuousOn.aestronglyMeasurable hbulk_meas
  · filter_upwards [ae_restrict_mem hbulk_meas] with x hx t ht
    exact (Real.norm_eq_abs _).le.trans
      (hM₁ (t, x) ⟨Ioo_subset_Icc_self ht, ball_subset_closedBall hx.1⟩)
  · filter_upwards [ae_restrict_mem hbulk_meas] with x _ t ht
    have ht0 : 0 < t := hI_sub (Ioo_subset_Icc_self ht)
    have hv_d := hasDerivAt_rescaledSol_of_differentiable p hudiff ht0 x
    have hgv_d := hasDerivAt_gradient_rescaledSol p huExt ht0 x
    have hnorm : HasDerivAt (fun s ↦ 1 / 2 * ‖gradient (rescaledSol p uExt s) x‖ ^ 2)
        ⟪gradient (rescaledSol p uExt t) x, gradient (rescaledTauDeriv p uExt t) x⟫_ℝ t := by
      have hin := hgv_d.inner (𝕜 := ℝ) hgv_d
      rw [show (fun s ↦ 1 / 2 * ‖gradient (rescaledSol p uExt s) x‖ ^ 2) =
          fun s ↦ 1 / 2 * ⟪gradient (rescaledSol p uExt s) x,
            gradient (rescaledSol p uExt s) x⟫_ℝ from
        funext fun s ↦ by rw [real_inner_self_eq_norm_sq]]
      refine (hin.const_mul (1 / 2)).congr_deriv ?_
      rw [real_inner_comm (gradient (rescaledTauDeriv p uExt t) x)]; ring
    have hsq : HasDerivAt (fun s ↦ lam * s ^ 2 / 2 * |rescaledSol p uExt s x| ^ 2)
        (lam * t * rescaledSol p uExt t x ^ 2 +
          lam * t ^ 2 * rescaledSol p uExt t x * rescaledTauDeriv p uExt t x) t := by
      rw [show (fun s ↦ lam * s ^ 2 / 2 * |rescaledSol p uExt s x| ^ 2) =
          fun s ↦ (lam * s ^ 2 / 2) * (rescaledSol p uExt s x ^ 2) from
        funext fun s ↦ by rw [sq_abs]]
      have ha : HasDerivAt (fun s : ℝ ↦ lam * s ^ 2 / 2) (lam * t) t :=
        (((hasDerivAt_id t).pow 2).const_mul (lam / 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp; ring) |>.congr_deriv (by simp; ring)
      have hsq_u : HasDerivAt (fun s ↦ rescaledSol p uExt s x ^ 2)
          (2 * rescaledSol p uExt t x * rescaledTauDeriv p uExt t x) t := by
        simp only [sq]
        exact (hv_d.mul hv_d).congr_deriv (by ring)
      exact (ha.mul hsq_u).congr_deriv (by ring)
    have hp_term : HasDerivAt (fun s ↦ 1 / (p + 1) * |rescaledSol p uExt s x| ^ (p + 1))
        (|rescaledSol p uExt t x| ^ (p - 1) * rescaledSol p uExt t x *
          rescaledTauDeriv p uExt t x) t := by
      have hc :=
        ((hasDerivAt_abs_rpow_add_one hp.le (rescaledSol p uExt t x)).comp t hv_d).const_mul
        (1 / (p + 1))
      refine hc.congr_deriv ?_
      have hp1 : p + 1 ≠ 0 := by linarith
      field_simp [hp1]
    dsimp only [G₁, G₁']
    exact ((hnorm.add hsq).sub hp_term).congr_deriv (by ring)

private lemma green_ibp_monotonicity {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {u uExt : Euc N → ℝ}
    (hu : IsHalfSpaceMixedSol hN p q lam u) (huExt : ContDiff ℝ 2 uExt)
    (huExt_eq : Set.EqOn uExt u (closedUpperHalfSpace hN))
    {tau : ℝ} (htau : 0 < tau) :
    (∫ x in halfBall hN 1,
        (⟪gradient (rescaledSol p uExt tau) x, gradient (rescaledTauDeriv p uExt tau) x⟫_ℝ +
          lam * tau * rescaledSol p uExt tau x ^ 2 +
          lam * tau ^ 2 * rescaledSol p uExt tau x * rescaledTauDeriv p uExt tau x -
          |rescaledSol p uExt tau x| ^ (p - 1) * rescaledSol p uExt tau x *
            rescaledTauDeriv p uExt tau x)) -
      ((1 - 2 * ((q - 1) / (p - 1))) * tau ^ (-2 * ((q - 1) / (p - 1))) / (q + 1) *
          ∫ x in sigmaOneBall hN 1, |rescaledSol p uExt tau x| ^ (q + 1) ∂μHE[N - 1] +
        tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
          ∫ x in sigmaOneBall hN 1, (q + 1) * |rescaledSol p uExt tau x| ^ (q - 1) *
            rescaledSol p uExt tau x * rescaledTauDeriv p uExt tau x ∂μHE[N - 1]) +
      1 / (p - 1) * ∫ x in halfSphere hN 1,
        2 * rescaledSol p uExt tau x * rescaledTauDeriv p uExt tau x ∂μHE[N - 1] =
    tau * (∫ x in halfSphere hN 1, rescaledTauDeriv p u tau x ^ 2 ∂μHE[N - 1]) +
      lam * tau * (∫ x in halfBall hN 1, rescaledSol p u tau x ^ 2) +
      (2 * q - p - 1) / ((p - 1) * (q + 1)) * tau ^ (-2 * ((q - 1) / (p - 1))) *
        (∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]) := by
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hq0 : q + 1 ≠ 0 := by linarith
  have hudiff : Differentiable ℝ uExt := huExt.differentiable (by norm_num)
  have hgradu1 : ContDiff ℝ 1 (gradient uExt) := contDiff_one_gradient_of_contDiff_two huExt
  let w := rescaledSol p u tau
  let w' := rescaledTauDeriv p uExt tau
  have hw_cd : ContDiffOn ℝ 2 w {x : Euc N | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} := by
    rw [← closedUpperHalfSpace_eq_setOf_inner_nonneg hN]
    exact rescaledSol_contDiffOn hN hu.contDiffOn htau
  have hw'_cd1 : ContDiff ℝ 1 w' := by
    have hr : ContDiff ℝ 1 (fun y : Euc N ↦ tau ^ (2 / (p - 1)) * uExt (tau • y)) :=
      contDiff_const.mul ((huExt.of_le (by norm_num)).comp (contDiff_id.const_smul tau))
    have hg : ContDiff ℝ 1 (gradient (rescaledSol p uExt tau)) := by
      have heq : gradient (rescaledSol p uExt tau) =
          fun y ↦ (tau ^ (2 / (p - 1)) * tau) • gradient uExt (tau • y) := funext fun y ↦
        gradient_const_mul_comp_smul hudiff (tau ^ (2 / (p - 1))) tau y
      rw [heq]
      exact (contDiff_const (c := tau ^ (2 / (p - 1)) * tau)).smul
        (hgradu1.comp (contDiff_id.const_smul tau))
    exact contDiff_const.mul
      ((contDiff_const.mul hr).add (ContDiff.inner (𝕜 := ℝ) (n := 1) contDiff_id hg))
  have hgreen := EllipticPDE.integral_mul_laplacian_halfBall
    (E := Euc N) (by simpa [finrank_euclideanSpace_fin] using hN)
    (norm_inwardUnitNormal hN) one_pos hw_cd hw'_cd1.contDiffOn
  rw [finrank_euclideanSpace_fin, ← upperHalfSpace_eq_setOf_inner_pos hN,
    ← closedUpperHalfSpace_eq_setOf_inner_nonneg hN,
    ← flatBoundary_eq_setOf_inner_zero hN] at hgreen
  obtain ⟨wExt, hwExt, hwExt_eq⟩ := exists_global_contDiff_two hN
    (rescaledSol_contDiffOn hN (p := p) hu.contDiffOn htau)
  have hbulk_meas := measurableSet_halfBall hN 1
  have hsig1_meas := measurableSet_sigmaOneBall hN 1
  have hsph_meas := measurableSet_halfSphere hN 1
  have hint_w2 : IntegrableOn (fun x : Euc N ↦ w x ^ 2) (halfBall hN 1) := by
    have hcont : Continuous fun x : Euc N ↦ wExt x ^ 2 := hwExt.continuous.pow 2
    refine (integrableOn_halfBall_of_continuous hN 1 hcont).congr_fun (fun x hx ↦ ?_) hbulk_meas
    dsimp only
    rw [hwExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hx.2)]
  have hint_green_lhs : IntegrableOn
      (fun x : Euc N ↦ w' x * Δ w x + ⟪gradient w' x, gradient w x⟫_ℝ) (halfBall hN 1) := by
    have hcont : Continuous fun x : Euc N ↦ w' x * Δ wExt x + ⟪gradient w' x, gradient wExt x⟫_ℝ :=
      (hw'_cd1.continuous.mul (continuous_laplacian_of_contDiff_two hwExt)).add
        (((InnerProductSpace.toDual ℝ (Euc N)).symm.continuous.comp
          (hw'_cd1.continuous_fderiv one_ne_zero)).inner
        (continuous_gradient_of_contDiff_two hwExt))
    refine (integrableOn_halfBall_of_continuous hN 1 hcont).congr_fun (fun x hx ↦ ?_) hbulk_meas
    have hev : wExt =ᶠ[𝓝 x] w := Filter.eventually_of_mem
      ((isOpen_upperHalfSpace hN).mem_nhds hx.2) fun _ hy ↦
        hwExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
    have hgeq : gradient wExt x = gradient w x := by simp only [_root_.gradient, hev.fderiv_eq]
    dsimp only
    rw [(laplacian_congr_nhds hev).eq_of_nhds, hgeq]
  have hbulk_eq : (∫ x in halfBall hN 1,
        (⟪gradient (rescaledSol p uExt tau) x, gradient w' x⟫_ℝ +
          lam * tau * rescaledSol p uExt tau x ^ 2 +
          lam * tau ^ 2 * rescaledSol p uExt tau x * w' x -
          |rescaledSol p uExt tau x| ^ (p - 1) * rescaledSol p uExt tau x * w' x)) =
      (∫ x in halfBall hN 1, (w' x * Δ w x + ⟪gradient w' x, gradient w x⟫_ℝ)) +
        lam * tau * ∫ x in halfBall hN 1, w x ^ 2 := by
    have hpt : (∫ x in halfBall hN 1,
          (⟪gradient (rescaledSol p uExt tau) x, gradient w' x⟫_ℝ +
            lam * tau * rescaledSol p uExt tau x ^ 2 +
            lam * tau ^ 2 * rescaledSol p uExt tau x * w' x -
            |rescaledSol p uExt tau x| ^ (p - 1) * rescaledSol p uExt tau x * w' x)) =
        ∫ x in halfBall hN 1,
          ((w' x * Δ w x + ⟪gradient w' x, gradient w x⟫_ℝ) + lam * tau * w x ^ 2) := by
      refine setIntegral_congr_fun hbulk_meas fun x hx ↦ ?_
      have hx_cl := upperHalfSpace_subset_closedUpperHalfSpace hN hx.2
      rw [rescaledSol_eq_of_eqOn hN p huExt_eq htau.le hx_cl,
        gradient_rescaledSol_ext_eq hN p huExt_eq htau hx.2, real_inner_comm (gradient w x)]
      linear_combination w' x * rescaledSol_pde hN hp hu htau hx.2
    rw [hpt, integral_add hint_green_lhs (hint_w2.const_mul _), integral_const_mul]
  have hflat_meas : MeasurableSet (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) :=
    measurableSet_ball.inter
      (isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous continuous_const).measurableSet
  have hsig1_sub_flat : sigmaOneBall hN 1 ⊆ Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN :=
    fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hflat_eq : -(∫ x in Metric.ball 0 1 ∩ flatBoundary hN,
      w' x * fderivWithin ℝ w (closedUpperHalfSpace hN) x (inwardUnitNormal hN) ∂μHE[N - 1]) =
      tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
        ∫ x in sigmaOneBall hN 1, (q + 1) * |rescaledSol p uExt tau x| ^ (q - 1) *
          rescaledSol p uExt tau x * w' x ∂μHE[N - 1] := by
    have hneg : -(∫ x in Metric.ball 0 1 ∩ flatBoundary hN,
        w' x * fderivWithin ℝ w (closedUpperHalfSpace hN) x (inwardUnitNormal hN) ∂μHE[N - 1]) =
        ∫ x in Metric.ball 0 1 ∩ flatBoundary hN,
          w' x * outwardNormalDeriv hN w x ∂μHE[N - 1] := by
      rw [← integral_neg]; refine setIntegral_congr_fun hflat_meas fun x _ ↦ ?_
      simp only [outwardNormalDeriv_def, outwardUnitNormal_def, map_neg, mul_neg]
    rw [hneg]
    have hzero_diff : ∀ᵐ x ∂μHE[N - 1].restrict
        ((Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) \ sigmaOneBall hN 1),
        w' x * outwardNormalDeriv hN w x = 0 := by
      have hsub_ridge : (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) ∩
          {x : Euc N | x (firstIdx hN) = 0} ⊆
          {x : Euc N | x (lastIdx hN) = 0 ∧ x (firstIdx hN) = 0} :=
        fun _ hx ↦ ⟨hx.1.2, hx.2⟩
      have hridge_null : μHE[N - 1] ((Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) ∩
          {x : Euc N | x (firstIdx hN) = 0}) = 0 :=
        measure_mono_null hsub_ridge (hausdorff_ridge_eq_zero hN)
      rw [ae_restrict_iff' (hflat_meas.diff hsig1_meas)]
      have hae_ne : ∀ᵐ x ∂μHE[N - 1],
          x ∉ (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) ∩ {x : Euc N | x (firstIdx hN) = 0} :=
        compl_mem_ae_iff.mpr hridge_null
      filter_upwards [hae_ne] with x hx_not hx_diff
      have hx_ne0 : x (firstIdx hN) ≠ 0 := fun h0 ↦ hx_not ⟨hx_diff.1, h0⟩
      have hx_not_pos : ¬(0 < x (firstIdx hN)) :=
        fun hpos ↦ hx_diff.2 ⟨hx_diff.1.1, ⟨hx_diff.1.2, hpos⟩⟩
      have hx_sig2 : x ∈ sigmaTwo hN :=
        ⟨hx_diff.1.2, lt_of_le_of_ne (not_lt.mp hx_not_pos) hx_ne0⟩
      rcases hu with huN | huD
      · rw [rescaledSol_sigmaTwo_neumann hN huN htau hx_sig2, mul_zero]
      · have hw'0 : w' x = 0 := by
          have hconst : (fun t ↦ rescaledSol p uExt t x) =ᶠ[𝓝 tau] fun _ ↦ (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds htau] with t ht
            have ht_sig2 :=
              sigmaTwo_subset_closedUpperHalfSpace hN (smul_mem_sigmaTwo hN ht hx_sig2)
            simp only [rescaledSol_apply, huExt_eq ht_sig2,
              huD.2.2.2 (t • x) (smul_mem_sigmaTwo hN ht hx_sig2), mul_zero]
          exact (hasDerivAt_rescaledSol_of_differentiable p hudiff htau x).unique
            ((hasDerivAt_const tau (0 : ℝ)).congr_of_eventuallyEq hconst)
        rw [hw'0, zero_mul]
    have hint_flat : IntegrableOn (fun x : Euc N ↦ w' x * outwardNormalDeriv hN w x)
        (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) μHE[N - 1] := by
      have hfd_eq : EqOn (fun x : Euc N ↦ w' x * outwardNormalDeriv hN w x)
          (fun x : Euc N ↦ w' x * fderiv ℝ wExt x (outwardUnitNormal hN))
          (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) := by
        intro x hx
        have hx_cl : x ∈ closedUpperHalfSpace hN := le_of_eq hx.2.symm
        have hfd : fderivWithin ℝ w (closedUpperHalfSpace hN) x = fderiv ℝ wExt x := by
          rw [fderivWithin_congr hwExt_eq.symm (hwExt_eq.symm hx_cl),
            ((hwExt.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
              (uniqueDiffOn_closedUpperHalfSpace hN x hx_cl)]
        simp only [outwardNormalDeriv_def, hfd]
      exact (integrableOn_flatDisk_of_continuous hN
        (hw'_cd1.continuous.mul ((hwExt.continuous_fderiv (by norm_num)).clm_apply
          continuous_const))).congr_fun hfd_eq.symm hflat_meas
    rw [← Set.union_sdiff_cancel hsig1_sub_flat,
      setIntegral_union disjoint_sdiff_self_right (hflat_meas.diff hsig1_meas)
        (hint_flat.mono_set hsig1_sub_flat) (hint_flat.mono_set Set.sdiff_subset),
      integral_eq_zero_of_ae hzero_diff, add_zero, ← integral_const_mul]
    refine setIntegral_congr_fun hsig1_meas fun x hx ↦ ?_
    rw [rescaledSol_sigmaOne hN hp hu htau hx.2,
      rescaledSol_eq_of_eqOn hN p huExt_eq htau.le (sigmaOne_subset_closedUpperHalfSpace hN hx.2)]
    field_simp [hq0]
  have hsph_eq : (∫ x in halfSphere hN 1, w' x * ⟪gradient w x, (1 : ℝ)⁻¹ • x⟫_ℝ ∂μHE[N - 1]) +
      1 / (p - 1) * (∫ x in halfSphere hN 1, 2 * rescaledSol p uExt tau x * w' x ∂μHE[N - 1]) =
      tau * ∫ x in halfSphere hN 1, rescaledTauDeriv p u tau x ^ 2 ∂μHE[N - 1] := by
    have hint1 : IntegrableOn (fun x : Euc N ↦ w' x * ⟪gradient w x, (1 : ℝ)⁻¹ • x⟫_ℝ)
        (halfSphere hN 1) μHE[N - 1] := by
      have hcont : Continuous fun x : Euc N ↦ w' x * ⟪gradient wExt x, (1 : ℝ)⁻¹ • x⟫_ℝ :=
        hw'_cd1.continuous.mul ((continuous_gradient_of_contDiff_two hwExt).inner
          ((continuous_const (y := (1 : ℝ)⁻¹)).smul continuous_id))
      refine (integrableOn_halfSphere_of_continuous hN hcont).congr_fun (fun x hx ↦ ?_) hsph_meas
      have hev : wExt =ᶠ[𝓝 x] w := Filter.eventually_of_mem
        ((isOpen_upperHalfSpace hN).mem_nhds hx.2) fun _ hy ↦
          hwExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
      have hgeq : gradient wExt x = gradient w x := by simp only [_root_.gradient, hev.fderiv_eq]
      dsimp only
      rw [hgeq]
    have hint2 : IntegrableOn (fun x : Euc N ↦ 1 / (p - 1) * (2 * rescaledSol p uExt tau x * w' x))
        (halfSphere hN 1) μHE[N - 1] := by
      have hsol_cont : Continuous (rescaledSol p uExt tau) :=
        continuous_const.mul
          (huExt.continuous.comp ((continuous_const (y := tau)).smul continuous_id))
      have hcont : Continuous fun x : Euc N ↦
          1 / (p - 1) * (2 * rescaledSol p uExt tau x * w' x) :=
        continuous_const.mul
          (((continuous_const (y := (2 : ℝ))).mul hsol_cont).mul hw'_cd1.continuous)
      exact integrableOn_halfSphere_of_continuous hN hcont
    rw [← integral_const_mul, ← integral_add hint1 hint2, ← integral_const_mul]
    refine setIntegral_congr_fun hsph_meas fun x hx ↦ ?_
    have hv_eq := rescaledSol_eq_of_eqOn hN p huExt_eq htau.le
      (upperHalfSpace_subset_closedUpperHalfSpace hN hx.2)
    have hgrad_eq := gradient_rescaledSol_ext_eq hN p huExt_eq htau hx.2
    have hw'_eq : w' x = rescaledTauDeriv p u tau x := by
      simp only [w', rescaledTauDeriv_def, hv_eq, hgrad_eq]
    have hinner_eq : ⟪gradient w x, (1 : ℝ)⁻¹ • x⟫_ℝ = tau * w' x - (2 / (p - 1)) * w x := by
      rw [inv_one, one_smul, real_inner_comm]
      have hdef := rescaledTauDeriv_def p u tau x
      rw [← hw'_eq] at hdef
      change w' x = tau⁻¹ * ((2 / (p - 1)) * w x + ⟪x, gradient w x⟫_ℝ) at hdef
      have hmul := congrArg (tau * ·) hdef
      simp only [mul_inv_cancel_left₀ htau.ne'] at hmul; linarith
    rw [hv_eq, hinner_eq, hw'_eq]; dsimp only [w]; field_simp [hp0]; ring
  have hG₂_eq : ∫ x in sigmaOneBall hN 1, |rescaledSol p uExt tau x| ^ (q + 1) ∂μHE[N - 1] =
      ∫ x in sigmaOneBall hN 1, |w x| ^ (q + 1) ∂μHE[N - 1] :=
    setIntegral_congr_fun hsig1_meas fun x hx ↦ by
      rw [rescaledSol_eq_of_eqOn hN p huExt_eq htau.le
        (sigmaOne_subset_closedUpperHalfSpace hN hx.2)]
  dsimp only [w'] at hbulk_eq hsph_eq ⊢
  rw [halfBall_def] at hbulk_eq ⊢
  rw [halfSphere_def] at hsph_eq ⊢
  rw [hbulk_eq, hgreen, hG₂_eq]
  have hcoeff_eq : -((1 - 2 * ((q - 1) / (p - 1))) *
      tau ^ (-2 * ((q - 1) / (p - 1))) / (q + 1)) =
      (2 * q - p - 1) / ((p - 1) * (q + 1)) * tau ^ (-2 * ((q - 1) / (p - 1))) := by
    field_simp [hp0, hq0]; ring
  dsimp only [w] at hsph_eq ⊢
  linear_combination hsph_eq + hflat_eq +
    hcoeff_eq * ∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]

/-- Derivative formula Eq. (1.9) for the monotonicity energy $E(u, \tau)$ for $\tau > 0$. -/
theorem hasDerivAt_monotonicityEnergy {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsHalfSpaceMixedSol hN p q lam u) {tau : ℝ} (htau : 0 < tau) :
    HasDerivAt (monotonicityEnergy hN p q lam u)
      (tau * (∫ x in halfSphere hN 1, rescaledTauDeriv p u tau x ^ 2 ∂μHE[N - 1]) +
        lam * tau * (∫ x in halfBall hN 1, rescaledSol p u tau x ^ 2) +
        (2 * q - p - 1) / ((p - 1) * (q + 1)) * tau ^ (-2 * ((q - 1) / (p - 1))) *
          (∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]))
      tau := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu.contDiffOn
  have hsig1_sub_flat : sigmaOneBall hN 1 ⊆ Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN :=
    fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hd_bulk := hasDerivAt_bulk_monotonicity hN (lam := lam) hp huExt htau
  have hd_sig1 := hasDerivAt_integral_abs_rpow_rescaledSol p q hq.le huExt
    (measurableSet_sigmaOneBall hN 1) (fun _ hx ↦ ball_subset_closedBall hx.1)
    (ne_top_of_le_ne_top (hausdorff_flatDisk_one_ne_top hN) (measure_mono hsig1_sub_flat))
    (fun _ hg ↦ (integrableOn_flatDisk_of_continuous hN hg).mono_set hsig1_sub_flat) htau
  have hd_sph := hasDerivAt_halfSphere_sq_of_ext hN p huExt htau
  have hcoeff : HasDerivAt (fun t : ℝ ↦ t ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1))
      ((1 - 2 * ((q - 1) / (p - 1))) * tau ^ (-2 * ((q - 1) / (p - 1))) / (q + 1)) tau := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl htau.ne')
      (p := 1 - 2 * ((q - 1) / (p - 1)))).div_const (q + 1)).congr_deriv ?_
    rw [show 1 - 2 * ((q - 1) / (p - 1)) - 1 = -2 * ((q - 1) / (p - 1)) by ring]
  have hcomb := (hd_bulk.sub (hcoeff.mul hd_sig1)).add (hd_sph.const_mul (1 / (p - 1)))
  have hev_E : (fun t ↦ (∫ x in halfBall hN 1,
        (1 / 2 * ‖gradient (rescaledSol p uExt t) x‖ ^ 2 +
          lam * t ^ 2 / 2 * |rescaledSol p uExt t x| ^ 2 -
          1 / (p + 1) * |rescaledSol p uExt t x| ^ (p + 1))) -
      t ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
        (∫ x in sigmaOneBall hN 1, |rescaledSol p uExt t x| ^ (q + 1) ∂μHE[N - 1]) +
      1 / (p - 1) *
        (∫ x in halfSphere hN 1, |rescaledSol p uExt t x| ^ 2 ∂μHE[N - 1])) =ᶠ[𝓝 tau]
      monotonicityEnergy hN p q lam u := by
    filter_upwards [isOpen_Ioi.mem_nhds htau] with t ht
    have hI1 : ∫ x in halfBall hN 1,
          (1 / 2 * ‖gradient (rescaledSol p uExt t) x‖ ^ 2 +
            lam * t ^ 2 / 2 * |rescaledSol p uExt t x| ^ 2 -
            1 / (p + 1) * |rescaledSol p uExt t x| ^ (p + 1)) =
        ∫ x in halfBall hN 1,
          (1 / 2 * ‖gradient (rescaledSol p u t) x‖ ^ 2 +
            lam * t ^ 2 / 2 * |rescaledSol p u t x| ^ 2 -
            1 / (p + 1) * |rescaledSol p u t x| ^ (p + 1)) :=
      setIntegral_congr_fun (measurableSet_halfBall hN 1) fun x hx ↦ by
        rw [rescaledSol_eq_of_eqOn hN p huExt_eq ht.le
            (upperHalfSpace_subset_closedUpperHalfSpace hN hx.2),
          gradient_rescaledSol_ext_eq hN p huExt_eq ht hx.2]
    have hI2 : ∫ x in sigmaOneBall hN 1, |rescaledSol p uExt t x| ^ (q + 1) ∂μHE[N - 1] =
        ∫ x in sigmaOneBall hN 1, |rescaledSol p u t x| ^ (q + 1) ∂μHE[N - 1] :=
      setIntegral_congr_fun (measurableSet_sigmaOneBall hN 1) fun x hx ↦ by
        rw [rescaledSol_eq_of_eqOn hN p huExt_eq ht.le
          (sigmaOne_subset_closedUpperHalfSpace hN hx.2)]
    have hI3 : ∫ x in halfSphere hN 1, |rescaledSol p uExt t x| ^ 2 ∂μHE[N - 1] =
        ∫ x in halfSphere hN 1, |rescaledSol p u t x| ^ 2 ∂μHE[N - 1] :=
      setIntegral_congr_fun (measurableSet_halfSphere hN 1) fun x hx ↦ by
        rw [rescaledSol_eq_of_eqOn hN p huExt_eq ht.le
          (upperHalfSpace_subset_closedUpperHalfSpace hN hx.2)]
    simp only [monotonicityEnergy_def, bulkMonotonicityEnergy_def, hI1, hI2, hI3]
  exact (hcomb.congr_of_eventuallyEq hev_E.symm).congr_deriv
    (green_ibp_monotonicity hN hp hq hu huExt huExt_eq htau)

lemma monotonicityEnergy_deriv_terms_nonneg {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam) (hpq : 0 ≤ 2 * q - p - 1)
    (u : Euc N → ℝ) {tau : ℝ} (htau : 0 < tau) :
    (0 ≤ tau * ∫ x in halfSphere hN 1, rescaledTauDeriv p u tau x ^ 2 ∂μHE[N - 1]) ∧
      (0 ≤ lam * tau * ∫ x in halfBall hN 1, rescaledSol p u tau x ^ 2) ∧
      (0 ≤ (2 * q - p - 1) / ((p - 1) * (q + 1)) * tau ^ (-2 * ((q - 1) / (p - 1))) *
        ∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]) :=
  ⟨mul_nonneg htau.le (setIntegral_nonneg (measurableSet_halfSphere hN 1) fun _ _ ↦ sq_nonneg _),
    mul_nonneg (mul_nonneg hlam.le htau.le)
      (setIntegral_nonneg (measurableSet_halfBall hN 1) fun _ _ ↦ sq_nonneg _),
    mul_nonneg (mul_nonneg (div_nonneg hpq (mul_nonneg (by linarith) (by linarith)))
      (Real.rpow_nonneg htau.le _))
      (setIntegral_nonneg (measurableSet_sigmaOneBall hN 1)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)⟩

/-- The monotonicity energy $E(u, \tau)$ is nondecreasing on $(0, \infty)$ when $\lambda > 0$
and $2q - p - 1 \ge 0$. -/
theorem monotoneOn_monotonicityEnergy {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam) (hpq : 0 ≤ 2 * q - p - 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u) :
    MonotoneOn (monotonicityEnergy hN p q lam u) (Set.Ioi 0) := by
  have hdiff : ∀ tau ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (monotonicityEnergy hN p q lam u) tau :=
    fun tau htau ↦ (hasDerivAt_monotonicityEnergy hN hp hq hu htau).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun tau htau ↦ (hdiff tau htau).continuousAt.continuousWithinAt)
    (by rw [interior_Ioi]; exact fun tau htau ↦ (hdiff tau htau).differentiableWithinAt) ?_
  rw [interior_Ioi]; intro tau htau
  rw [(hasDerivAt_monotonicityEnergy hN hp hq hu htau).deriv]
  obtain ⟨h1, h2, h3⟩ := monotonicityEnergy_deriv_terms_nonneg hN hp hq hlam hpq u htau
  linarith

/-- At $\tau = 0$, the monotonicity energy vanishes for $p > 1$ and $q > 1$. -/
theorem monotonicityEnergy_zero {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    monotonicityEnergy hN p q lam u 0 = 0 := by
  have hp0 : 2 / (p - 1) ≠ 0 := div_ne_zero two_ne_zero (sub_ne_zero.mpr hp.ne')
  have hu0 : rescaledSol p u 0 = 0 := funext fun x ↦ by simp [rescaledSol_apply, Real.zero_rpow hp0]
  have hgrad0 : gradient (rescaledSol p u 0) = 0 := by rw [hu0]; ext x; simp [gradient]
  rw [monotonicityEnergy_def, bulkMonotonicityEnergy_def, hgrad0, hu0]
  simp [Real.zero_rpow (by linarith : p + 1 ≠ 0), Real.zero_rpow (by linarith : q + 1 ≠ 0)]

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun tau : ℝ ↦ tau ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Tendsto (fun tau : ℝ ↦ tau ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ r)) :=
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [Real.zero_rpow hr.ne'] at h

/-- As $\tau \to 0^+$, the monotonicity energy $E(u, \tau)$ converges to $0$. -/
theorem tendsto_monotonicityEnergy_nhdsWithin_zero {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN)) :
    Filter.Tendsto (monotonicityEnergy hN p q lam u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_global_contDiff_two hN hu
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euc N) 1).exists_bound_of_continuousOn
    huExt.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Euc N) 1).exists_bound_of_continuousOn
    (continuous_gradient_of_contDiff_two huExt).continuousOn
  let M := max (max |M₀| |M₁|) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM0_le : ∀ y ∈ Metric.closedBall (0 : Euc N) 1, |uExt y| ≤ M := fun y hy ↦
    (hM₀ y hy).trans ((le_abs_self M₀).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hM1_le : ∀ y ∈ Metric.closedBall (0 : Euc N) 1, ‖gradient uExt y‖ ≤ M := fun y hy ↦
    (hM₁ y hy).trans ((le_abs_self M₁).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hflat_fin := hausdorff_flatDisk_one_ne_top hN
  have hsph_all_fin : μHE[N - 1] (Metric.sphere (0 : Euc N) 1) ≠ (∞ : ℝ≥0∞) := by
    have hfin : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      (E := Euc N) (n := N - 1) (by omega)]
    exact ENNReal.ofReal_lt_top.ne
  have hbulk_fin : volume (halfBall hN 1) ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hsig1_fin : μHE[N - 1] (sigmaOneBall hN 1) ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hflat_fin (measure_mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
  have hbulk_vol : volume.real (halfBall hN 1) ≤ volume.real (Metric.closedBall (0 : Euc N) 1) :=
    measureReal_mono (inter_subset_left.trans ball_subset_closedBall) measure_closedBall_lt_top.ne
  have hsig1_vol : (μHE[N - 1]).real (sigmaOneBall hN 1) ≤
      (μHE[N - 1]).real (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) :=
    measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.1⟩) hflat_fin
  have hsph_vol : (μHE[N - 1]).real (halfSphere hN 1) ≤
      (μHE[N - 1]).real (Metric.sphere (0 : Euc N) 1) :=
    measureReal_mono inter_subset_left hsph_all_fin
  let C_tot := (1 / 2 * M ^ 2 + |lam| / 2 * M ^ 2 + 1 / (p + 1) * M ^ (p + 1)) *
      volume.real (Metric.closedBall (0 : Euc N) 1) +
    1 / (q + 1) * M ^ (q + 1) *
      (μHE[N - 1]).real (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) +
    1 / (p - 1) * M ^ 2 * (μHE[N - 1]).real (Metric.sphere (0 : Euc N) 1)
  have hbound : ∀ᶠ tau in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖monotonicityEnergy hN p q lam u tau‖ ≤
        C_tot * (tau ^ (4 / (p - 1)) + tau ^ (2 + 4 / (p - 1)) +
          tau ^ (2 * (p + 1) / (p - 1)) + tau ^ (1 + 4 / (p - 1))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with tau htau
    have htau0 : 0 < tau := htau.1
    have hpt_u : ∀ x ∈ Metric.closedBall (0 : Euc N) 1 ∩ closedUpperHalfSpace hN,
        |rescaledSol p u tau x| ≤ M * tau ^ (2 / (p - 1)) := by
      intro x hx
      have hx1 : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using hx.1
      have htx : tau • x ∈ Metric.closedBall (0 : Euc N) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg htau0.le]
        nlinarith [norm_nonneg x, htau.2.le]
      rw [rescaledSol_apply, ← huExt_eq (smul_mem_closedUpperHalfSpace hN htau0.le hx.2),
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos htau0 _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM0_le _ htx) (Real.rpow_nonneg htau0.le _)
    have hpt_grad : ∀ x ∈ halfBall hN 1,
        ‖gradient (rescaledSol p u tau) x‖ ≤ M * tau ^ (2 / (p - 1) + 1) := by
      intro x hx
      have hx1 := (mem_ball_zero_iff.mp hx.1).le
      have htx : tau • x ∈ Metric.closedBall (0 : Euc N) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg htau0.le]
        nlinarith [norm_nonneg x, htau.2.le]
      rw [gradient_rescaledSol_eq_of_eqOn hN p huExt huExt_eq htau0 hx.2, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg htau0.le _) htau0.le),
        show tau ^ (2 / (p - 1)) * tau = tau ^ (2 / (p - 1) + 1) by
          rw [Real.rpow_add htau0, Real.rpow_one], mul_comm]
      exact mul_le_mul_of_nonneg_right (hM1_le _ htx) (Real.rpow_nonneg htau0.le _)
    have hI1 : ‖∫ x in halfBall hN 1,
        (1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
          lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 -
          1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1))‖ ≤
        (1 / 2 * M ^ 2 * tau ^ (2 + 4 / (p - 1)) +
          |lam| / 2 * M ^ 2 * tau ^ (2 + 4 / (p - 1)) +
          1 / (p + 1) * M ^ (p + 1) * tau ^ (2 * (p + 1) / (p - 1))) *
        volume.real (Metric.closedBall (0 : Euc N) 1) := by
      refine (norm_setIntegral_le_of_bound hbulk_fin fun x hx ↦ ?_).trans
        (mul_le_mul_of_nonneg_left hbulk_vol (by positivity))
      have hx_cl : x ∈ Metric.closedBall (0 : Euc N) 1 ∩ closedUpperHalfSpace hN :=
        ⟨ball_subset_closedBall hx.1, upperHalfSpace_subset_closedUpperHalfSpace hN hx.2⟩
      have hg2 : ‖gradient (rescaledSol p u tau) x‖ ^ 2 ≤ M ^ 2 * tau ^ (2 + 4 / (p - 1)) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hpt_grad x hx) 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (tau ^ _) 2, ← Real.rpow_mul htau0.le]
        congr 2; push_cast; ring
      have hu2 : tau ^ 2 * |rescaledSol p u tau x| ^ 2 ≤ M ^ 2 * tau ^ (2 + 4 / (p - 1)) := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hpt_u x hx_cl) 2)
          (sq_nonneg _)).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (tau ^ _) 2, rpow_two_div_sub_one_mul htau0,
          ← Real.rpow_natCast tau 2]
        have hexp : tau ^ ((2 : ℕ) : ℝ) * tau ^ (2 * ((2 : ℕ) : ℝ) / (p - 1)) =
            tau ^ (2 + 4 / (p - 1)) := by
          rw [← Real.rpow_add htau0]; congr 1; push_cast; ring
        calc tau ^ ((2 : ℕ) : ℝ) * (M ^ 2 * tau ^ (2 * ((2 : ℕ) : ℝ) / (p - 1)))
            = M ^ 2 * (tau ^ ((2 : ℕ) : ℝ) * tau ^ (2 * ((2 : ℕ) : ℝ) / (p - 1))) := by ring
          _ = M ^ 2 * tau ^ (2 + 4 / (p - 1)) := by rw [hexp]
      have hup : |rescaledSol p u tau x| ^ (p + 1) ≤
          M ^ (p + 1) * tau ^ (2 * (p + 1) / (p - 1)) := by
        refine (Real.rpow_le_rpow (abs_nonneg _) (hpt_u x hx_cl) (by linarith)).trans_eq ?_
        rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg htau0.le _), rpow_two_div_sub_one_mul htau0]
      calc ‖1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
            lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 -
            1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1)‖
        _ ≤ ‖1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
              lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2‖ +
            ‖1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1)‖ := norm_sub_le _ _
        _ ≤ ‖1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2‖ +
            ‖lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2‖ +
            ‖1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1)‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ 1 / 2 * M ^ 2 * tau ^ (2 + 4 / (p - 1)) +
            |lam| / 2 * M ^ 2 * tau ^ (2 + 4 / (p - 1)) +
            1 / (p + 1) * M ^ (p + 1) * tau ^ (2 * (p + 1) / (p - 1)) := by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
            abs_of_pos (sq_pos_of_pos htau0), abs_two,
            abs_of_nonneg (sq_nonneg |rescaledSol p u tau x|),
            Real.norm_of_nonneg (by positivity)]
          have hlam_u2 : |lam| * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 ≤
              |lam| / 2 * M ^ 2 * tau ^ (2 + 4 / (p - 1)) := by nlinarith [abs_nonneg lam]
          refine add_le_add (add_le_add (by linarith [hg2]) hlam_u2) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hup (by positivity)
    have hI2 : ‖tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
        ∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]‖ ≤
        1 / (q + 1) * M ^ (q + 1) * tau ^ (1 + 4 / (p - 1)) *
        (μHE[N - 1]).real (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) := by
      have hpos_coeff : 0 ≤ tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) :=
        div_nonneg (Real.rpow_nonneg htau0.le _) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_coeff]
      have hpt : ∀ x ∈ sigmaOneBall hN 1,
          ‖|rescaledSol p u tau x| ^ (q + 1)‖ ≤ M ^ (q + 1) * tau ^ (2 * (q + 1) / (p - 1)) := by
        intro x hx; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        refine (Real.rpow_le_rpow (abs_nonneg _) (hpt_u x ⟨ball_subset_closedBall hx.1,
          sigmaOne_subset_closedUpperHalfSpace hN hx.2⟩) (by linarith)).trans_eq ?_
        rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg htau0.le _), rpow_two_div_sub_one_mul htau0]
      refine (mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_bound hsig1_fin hpt).trans
        (mul_le_mul_of_nonneg_left hsig1_vol (by positivity))) hpos_coeff).trans_eq ?_
      have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
      have hexp : tau ^ (1 - 2 * ((q - 1) / (p - 1))) * tau ^ (2 * (q + 1) / (p - 1)) =
          tau ^ (1 + 4 / (p - 1)) := by
        rw [← Real.rpow_add htau0]; congr 1; field_simp [hp0]; ring
      linear_combination (1 / (q + 1) * M ^ (q + 1) *
        (μHE[N - 1]).real (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN)) * hexp
    have hI3 : ‖1 / (p - 1) * ∫ x in halfSphere hN 1, |rescaledSol p u tau x| ^ 2 ∂μHE[N - 1]‖ ≤
        1 / (p - 1) * M ^ 2 * tau ^ (4 / (p - 1)) *
        (μHE[N - 1]).real (Metric.sphere (0 : Euc N) 1) := by
      have hpos_coeff : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_coeff]
      have hpt : ∀ x ∈ halfSphere hN 1,
          ‖|rescaledSol p u tau x| ^ 2‖ ≤ M ^ 2 * tau ^ (4 / (p - 1)) := by
        intro x hx; rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hpt_u x ⟨sphere_subset_closedBall hx.1,
          upperHalfSpace_subset_closedUpperHalfSpace hN hx.2⟩) 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (tau ^ _) 2, rpow_two_div_sub_one_mul htau0]
        congr 2; push_cast; ring
      refine (mul_le_mul_of_nonneg_left
        ((norm_setIntegral_le_of_bound (hausdorff_halfSphere_one_ne_top hN) hpt).trans
          (mul_le_mul_of_nonneg_left hsph_vol (by positivity))) hpos_coeff).trans_eq (by ring)
    have htri : ‖monotonicityEnergy hN p q lam u tau‖ ≤
        ‖∫ x in halfBall hN 1,
          (1 / 2 * ‖gradient (rescaledSol p u tau) x‖ ^ 2 +
            lam * tau ^ 2 / 2 * |rescaledSol p u tau x| ^ 2 -
            1 / (p + 1) * |rescaledSol p u tau x| ^ (p + 1))‖ +
        ‖tau ^ (1 - 2 * ((q - 1) / (p - 1))) / (q + 1) *
          ∫ x in sigmaOneBall hN 1, |rescaledSol p u tau x| ^ (q + 1) ∂μHE[N - 1]‖ +
        ‖1 / (p - 1) * ∫ x in halfSphere hN 1, |rescaledSol p u tau x| ^ 2 ∂μHE[N - 1]‖ := by
      simp only [monotonicityEnergy_def, bulkMonotonicityEnergy_def]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    refine htri.trans ((add_le_add (add_le_add hI1 hI2) hI3).trans ?_)
    dsimp [C_tot]
    let R_sum := tau ^ (4 / (p - 1)) + tau ^ (2 + 4 / (p - 1)) +
      tau ^ (2 * (p + 1) / (p - 1)) + tau ^ (1 + 4 / (p - 1))
    have hr1 : 0 ≤ tau ^ (4 / (p - 1)) := Real.rpow_nonneg htau0.le _
    have hr2 : 0 ≤ tau ^ (2 + 4 / (p - 1)) := Real.rpow_nonneg htau0.le _
    have hr3 : 0 ≤ tau ^ (2 * (p + 1) / (p - 1)) := Real.rpow_nonneg htau0.le _
    have hr4 : 0 ≤ tau ^ (1 + 4 / (p - 1)) := Real.rpow_nonneg htau0.le _
    have hle1 : tau ^ (4 / (p - 1)) ≤ R_sum := by dsimp [R_sum]; linarith
    have hle2 : tau ^ (2 + 4 / (p - 1)) ≤ R_sum := by dsimp [R_sum]; linarith
    have hle3 : tau ^ (2 * (p + 1) / (p - 1)) ≤ R_sum := by dsimp [R_sum]; linarith
    have hle4 : tau ^ (1 + 4 / (p - 1)) ≤ R_sum := by dsimp [R_sum]; linarith
    have hv1 : 0 ≤ volume.real (Metric.closedBall (0 : Euc N) 1) := measureReal_nonneg
    have hv2 : 0 ≤ (μHE[N - 1]).real (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) :=
      measureReal_nonneg
    have hv3 : 0 ≤ (μHE[N - 1]).real (Metric.sphere (0 : Euc N) 1) := measureReal_nonneg
    calc
      (1 / 2 * M ^ 2 * tau ^ (2 + 4 / (p - 1)) +
          |lam| / 2 * M ^ 2 * tau ^ (2 + 4 / (p - 1)) +
          1 / (p + 1) * M ^ (p + 1) * tau ^ (2 * (p + 1) / (p - 1))) *
        volume.real (Metric.closedBall (0 : Euc N) 1) +
        1 / (q + 1) * M ^ (q + 1) * tau ^ (1 + 4 / (p - 1)) *
          (μHE[N - 1]).real (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) +
        1 / (p - 1) * M ^ 2 * tau ^ (4 / (p - 1)) *
          (μHE[N - 1]).real (Metric.sphere (0 : Euc N) 1)
      ≤ (1 / 2 * M ^ 2 * R_sum + |lam| / 2 * M ^ 2 * R_sum +
          1 / (p + 1) * M ^ (p + 1) * R_sum) *
        volume.real (Metric.closedBall (0 : Euc N) 1) +
        1 / (q + 1) * M ^ (q + 1) * R_sum *
          (μHE[N - 1]).real (Metric.ball (0 : Euc N) 1 ∩ flatBoundary hN) +
        1 / (p - 1) * M ^ 2 * R_sum *
          (μHE[N - 1]).real (Metric.sphere (0 : Euc N) 1) := by gcongr
      _ = _ := by dsimp [R_sum]; ring
  have ht0 : Tendsto (fun tau : ℝ ↦
      C_tot * (tau ^ (4 / (p - 1)) + tau ^ (2 + 4 / (p - 1)) +
        tau ^ (2 * (p + 1) / (p - 1)) + tau ^ (1 + 4 / (p - 1))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsum := (((tendsto_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < 4 / (p - 1))).add
      (tendsto_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < 2 + 4 / (p - 1)))).add
      (tendsto_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < 2 * (p + 1) / (p - 1)))).add
      (tendsto_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < 1 + 4 / (p - 1)))
    simpa using hsum.const_mul C_tot
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ht0)

/-- For $\lambda > 0$ and $2q - p - 1 \ge 0$, $E(u, \tau) \ge 0$ for all $\tau > 0$. -/
theorem monotonicityEnergy_nonneg {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam) (hpq : 0 ≤ 2 * q - p - 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    {tau : ℝ} (htau : 0 < tau) :
    0 ≤ monotonicityEnergy hN p q lam u tau := by
  have hmono := monotoneOn_monotonicityEnergy hN hp hq hlam hpq hu
  have htend := tendsto_monotonicityEnergy_nhdsWithin_zero hN (lam := lam) hp hq hu.contDiffOn
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT htau] with t ht
  exact hmono ht.1 htau ht.2.le

end Papers.arxiv_2107_04999
