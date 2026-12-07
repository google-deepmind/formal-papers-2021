module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Forward--Backward Splitting with Deviations for Monotone Inclusions",
   arXiv:2112.00776 (v2), https://arxiv.org/abs/2112.00776. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.ChambollePock
public import Papers.arxiv_2112_00776.BackwardAndKM
public import Papers.arxiv_2112_00776.WeakConvergence

/-!
# Primal--Dual Splitting with Deviations and Inertial Primal--Dual Splitting

This module formalizes Section 5.1 (Primal--dual splitting with deviations: Assumption 3,
primal--dual monotone and cocoercive operators, the preconditioning metric $M$, the exact
cocoercivity modulus $\beta / (1 - \tau \sigma \|L\|^2)$, counterexamples to the unadjusted
$1/\beta$-cocoercivity claim and unadjusted Corollary 1, Algorithm 2, repaired Corollary 1, and
Remarks 2--4) and Section 6 (Novel inertial primal--dual splitting algorithm: Algorithm 4, weak
convergence via Corollary 1, and Section 6.1 efficient evaluation recursions) from
*Forward--Backward Splitting with Deviations for Monotone Inclusions* (`arXiv:2112.00776v2`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_00776.primalDualCompositeOp`,
  `Papers.arxiv_2112_00776.primalDualMonotoneOp`,
  `Papers.arxiv_2112_00776.primalDualCocoerciveOp`: the primal composite operator
  $A + L^* B L + C$ and its primal--dual splitting operators $\mathcal{A}$ and $\mathcal{C}$ on
  `WithLp 2 (H × K)`.
- `Papers.arxiv_2112_00776.mem_zeroSet_primalDualCompositeOp_iff_exists_zeroSet_opAdd` and
  `Papers.arxiv_2112_00776.isMaximalMonotone_primalDualMonotoneOp`: equivalence of primal and
  primal--dual zero sets and maximal monotonicity of $\mathcal{A}$.
- `Papers.arxiv_2112_00776.primalDualMetric`,
  `Papers.arxiv_2112_00776.isMetricOperator_primalDualMetric`,
  `Papers.arxiv_2112_00776.metricNorm_metricInv_primalDual_fst_sq_le`, and
  `Papers.arxiv_2112_00776.isMetricCocoercive_primalDualCocoerciveOp`: the primal--dual metric
  $M = \tau M_{\mathrm{CP}}$ and the exact cocoercivity modulus
  $\tilde{\beta} = \beta / (1 - \tau \sigma \|L\|^2)$ of $\mathcal{C}$ w.r.t. $\|\cdot\|_M$.
- `Papers.arxiv_2112_00776.counterexample_unadjusted_cocoercivity` and
  `Papers.arxiv_2112_00776.counterexample_unadjusted_cor_primal_dual_split`: explicit
  counterexamples on $H = K = \mathbb{R}$ showing that $\mathcal{C}$ is not $1/\beta$-cocoercive
  w.r.t. $\|\cdot\|_M$ and that unadjusted Corollary 1 diverges geometrically.
- `Papers.arxiv_2112_00776.IsPrimalDualDevSeq`,
  `Papers.arxiv_2112_00776.primalDual_step_eq_precondFBStep`,
  `Papers.arxiv_2112_00776.cor_primal_dual_split_repaired`,
  `Papers.arxiv_2112_00776.primalDual_zero_dev_eq_condatVu`,
  `Papers.arxiv_2112_00776.primalDual_zero_dev_zero_C_eq_chambollePock`, and
  `Papers.arxiv_2112_00776.primalDual_chambollePock_with_deviations`: Algorithm 2, step
  equivalence to `precondFBStep`, repaired Corollary 1, and Remarks 2--4.
- `Papers.arxiv_2112_00776.IsInertialPrimalDualSeq`,
  `Papers.arxiv_2112_00776.inertial_primal_dual_weak_convergence`, and
  `Papers.arxiv_2112_00776.inertial_L_xHat_eq` (with its companion Section 6.1 recursions):
  Algorithm 4, its weak convergence, and the linearity recursions for reusing $L$ and $L^*$.
- `Papers.arxiv_2112_00776.exists_nontrivial_primalDualDevSeq_weak_convergence` and
  `Papers.arxiv_2112_00776.exists_nontrivial_inertialPrimalDualSeq_weak_convergence`:
  non-degenerate witnesses for Algorithm 2 and Algorithm 4.

## Source correspondence

- `ms.tex` (`arXiv:2112.00776v2`), Section 5.1
  (`subsec:primal--dual`, lines 837--948: `assum:primal_dual_CondatVu`, `eq:inclusion_CondatVu`,
  `eq:primal-dual-inclusions`, `eq:primal_dual_inclusion`, `eq:new_A_C`, `eq:VuCondat_M`,
  `alg:CondatVu_corrected`, `eq:pd_deviations_bound`, `cor:primal_dual_split`, Remarks 2--4) and
  Section 6 (`sec:novel_inertial_pd_alg`, lines 997--1070: `alg:inertial_pd`,
  `eq:pd_deviations_bound_inertial`, `eq:recursion`).

## Formalization Notes

- In `ms.tex` line 872 and `cor:primal_dual_split` (lines 905--920), the authors state that
  $\mathcal{C}(x,\mu) = (Cx, 0)$ is $1/\beta$-cocoercive with respect to $\|\cdot\|_M$ whenever
  $C$ is $1/\beta$-cocoercive with respect to $\|\cdot\|$. In fact,
  $\|(y, 0)\|_{M^{-1}}^2 = \langle y, (I - \tau \sigma L^* L)^{-1} y \rangle \le
  (1 - \tau \sigma \|L\|^2)^{-1} \|y\|^2$, so $\mathcal{C}$ is
  $(1 - \tau \sigma \|L\|^2)/\beta$-cocoercive (i.e., $1/\tilde{\beta}$-cocoercive with
  $\tilde{\beta} = \beta / (1 - \tau \sigma \|L\|^2)$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_00776

open Filter Topology Set
open scoped InnerProductSpace

private lemma withLp_prod_ext {α β : Type*} {w₁ w₂ : WithLp 2 (α × β)}
    (h1 : w₁.ofLp.1 = w₂.ofLp.1) (h2 : w₁.ofLp.2 = w₂.ofLp.2) : w₁ = w₂ := by
  apply (WithLp.equiv 2 (α × β)).injective
  exact Prod.ext h1 h2

section PrimalDualCocoerciveOpDef

variable {H K : Type*}

/-- The primal--dual single-valued operator $\mathcal{C}(x, \mu) = (C x, 0)$ on
`WithLp 2 (H × K)` from `eq:new_A_C`. -/
def primalDualCocoerciveOp [Zero K] (C : H → H) (w : WithLp 2 (H × K)) : WithLp 2 (H × K) :=
  WithLp.toLp 2 (C w.ofLp.1, 0)

/-- Definitional unfolding of `primalDualCocoerciveOp`. -/
theorem primalDualCocoerciveOp_def [Zero K] (C : H → H) (w : WithLp 2 (H × K)) :
    primalDualCocoerciveOp C w = WithLp.toLp 2 (C w.ofLp.1, 0) := by
  rfl

/-- Evaluation formula for `primalDualCocoerciveOp`. -/
@[simp, grind =]
theorem primalDualCocoerciveOp_apply [Zero K] (C : H → H) (w : WithLp 2 (H × K)) :
    primalDualCocoerciveOp C w = WithLp.toLp 2 (C w.ofLp.1, 0) := by
  rfl

end PrimalDualCocoerciveOpDef

section PrimalDualOperators

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The primal composite monotone inclusion operator $x \mapsto A x + L^* B(L x) + C x$ from
`eq:inclusion_CondatVu`. -/
def primalDualCompositeOp (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K) (C : H → H)
    (x : H) : Set H :=
  {w | ∃ u ∈ A x, ∃ μ ∈ B (L x), u + L.adjoint μ + C x = w}

/-- Definitional unfolding of `primalDualCompositeOp`. -/
theorem primalDualCompositeOp_def (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K) (C : H → H)
    (x : H) :
    primalDualCompositeOp A B L C x =
      {w | ∃ u ∈ A x, ∃ μ ∈ B (L x), u + L.adjoint μ + C x = w} := by
  rfl

/-- Membership characterization for `primalDualCompositeOp`. -/
@[simp, grind =]
theorem mem_primalDualCompositeOp_iff {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K}
    {C : H → H} {x w : H} :
    w ∈ primalDualCompositeOp A B L C x ↔
      ∃ u ∈ A x, ∃ μ ∈ B (L x), u + L.adjoint μ + C x = w := by
  rfl

/-- Characterization of the zero set $\mathrm{zer}(A + L^* B L + C)$. -/
theorem mem_zeroSet_primalDualCompositeOp_iff {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K}
    {C : H → H} {x : H} :
    x ∈ MonotoneOperator.zeroSet (primalDualCompositeOp A B L C) ↔
      ∃ u ∈ A x, ∃ μ ∈ B (L x), u + L.adjoint μ + C x = 0 := by
  rfl

/-- The primal--dual monotone operator
$\mathcal{A}(x, \mu) = (A x + L^* \mu) \times (-L x + B^{-1} \mu)$ on `WithLp 2 (H × K)` from
`eq:new_A_C`. -/
def primalDualMonotoneOp (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K)
    (w : WithLp 2 (H × K)) : Set (WithLp 2 (H × K)) :=
  {w' | w'.ofLp.1 - L.adjoint w.ofLp.2 ∈ A w.ofLp.1 ∧
    w'.ofLp.2 + L w.ofLp.1 ∈ MonotoneOperator.opInv B w.ofLp.2}

/-- Definitional unfolding of `primalDualMonotoneOp`. -/
theorem primalDualMonotoneOp_def (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K)
    (w : WithLp 2 (H × K)) :
    primalDualMonotoneOp A B L w =
      {w' | w'.ofLp.1 - L.adjoint w.ofLp.2 ∈ A w.ofLp.1 ∧
        w'.ofLp.2 + L w.ofLp.1 ∈ MonotoneOperator.opInv B w.ofLp.2} := by
  rfl

/-- Membership characterization for `primalDualMonotoneOp`. -/
@[simp, grind =]
theorem mem_primalDualMonotoneOp_iff {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K}
    {w w' : WithLp 2 (H × K)} :
    w' ∈ primalDualMonotoneOp A B L w ↔
      w'.ofLp.1 - L.adjoint w.ofLp.2 ∈ A w.ofLp.1 ∧
        w'.ofLp.2 + L w.ofLp.1 ∈ MonotoneOperator.opInv B w.ofLp.2 := by
  rfl

/-- Characterization of $\mathrm{zer}(\mathcal{A})$. -/
theorem mem_zeroSet_primalDualMonotoneOp_iff {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K}
    {w : WithLp 2 (H × K)} :
    w ∈ MonotoneOperator.zeroSet (primalDualMonotoneOp A B L) ↔
      -L.adjoint w.ofLp.2 ∈ A w.ofLp.1 ∧
        L w.ofLp.1 ∈ MonotoneOperator.opInv B w.ofLp.2 := by
  simp only [MonotoneOperator.mem_zeroSet_iff, mem_primalDualMonotoneOp_iff, WithLp.ofLp_zero,
    Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]

/-- Primal--dual zero-set equivalence (`eq:inclusion_CondatVu`, `eq:primal-dual-inclusions`,
`eq:primal_dual_inclusion`): $x \in \mathrm{zer}(A + L^* B L + C)$ iff there exists $\mu \in K$
such that $(x, \mu) \in \mathrm{zer}(\mathcal{A} + \mathcal{C})$. -/
theorem mem_zeroSet_primalDualCompositeOp_iff_exists_zeroSet_opAdd
    (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K) (C : H → H) (x : H) :
    x ∈ MonotoneOperator.zeroSet (primalDualCompositeOp A B L C) ↔
      ∃ μ : K, WithLp.toLp 2 (x, μ) ∈
        MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (primalDualMonotoneOp A B L)
            (MonotoneOperator.ofFun (primalDualCocoerciveOp C))) := by
  rw [mem_zeroSet_primalDualCompositeOp_iff]
  simp only [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff,
    MonotoneOperator.mem_ofFun_iff, mem_primalDualMonotoneOp_iff, primalDualCocoerciveOp_apply,
    MonotoneOperator.mem_opInv_iff]
  constructor
  · rintro ⟨u, hu, μ, hμ, heq⟩
    refine ⟨μ, WithLp.toLp 2 (-C x, 0), ⟨?_, ?_⟩, WithLp.toLp 2 (C x, 0), rfl, ?_⟩
    · have hu_eq : -C x - L.adjoint μ = u := by
        have h1 : u + L.adjoint μ = -C x := eq_neg_of_add_eq_zero_left heq
        rw [← h1]
        abel
      simpa [hu_eq] using hu
    · simpa using hμ
    · apply withLp_prod_ext <;> simp
  · rintro ⟨μ, v, ⟨hv1, hv2⟩, _, rfl, hv_sum⟩
    have hv1_eq : v.ofLp.1 + C x = 0 := by
      simpa using congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.1) hv_sum
    have hv2_eq : v.ofLp.2 = 0 := by
      simpa using congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.2) hv_sum
    refine ⟨v.ofLp.1 - L.adjoint μ, hv1, μ, ?_, ?_⟩
    · rwa [hv2_eq, zero_add] at hv2
    · calc
        v.ofLp.1 - L.adjoint μ + L.adjoint μ + C x = v.ofLp.1 + C x := by abel
        _ = 0 := hv1_eq

private def prodPairOp {E₁ E₂ : Type*} (A₁ : E₁ → Set E₁) (A₂ : E₂ → Set E₂)
    (z : WithLp 2 (E₁ × E₂)) : Set (WithLp 2 (E₁ × E₂)) :=
  {w | w.ofLp.1 ∈ A₁ z.ofLp.1 ∧ w.ofLp.2 ∈ A₂ z.ofLp.2}

private lemma isMaximalMonotone_prodPairOp {A₁ : H → Set H} {A₂ : K → Set K}
    (h₁ : MonotoneOperator.IsMaximalMonotone A₁) (h₂ : MonotoneOperator.IsMaximalMonotone A₂) :
    MonotoneOperator.IsMaximalMonotone (prodPairOp A₁ A₂) := by
  rw [MonotoneOperator.isMaximalMonotone_iff_surjective_id_add]
  refine ⟨fun x y u v hu hv ↦ ?_, fun y ↦ ?_⟩
  · simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    exact add_nonneg (h₁.isSetMonotone hu.1 hv.1) (h₂.isSetMonotone hu.2 hv.2)
  · obtain ⟨x₁, hx₁⟩ := h₁.surjective_id_add y.ofLp.1
    obtain ⟨x₂, hx₂⟩ := h₂.surjective_id_add y.ofLp.2
    exact ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩

/-- Maximal monotonicity of $\mathcal{A}$ (`ms.tex` line 872): if $A$ and $B$ are maximally
monotone, then $\mathcal{A}(x, \mu) = (A x + L^* \mu) \times (-L x + B^{-1} \mu)$ is maximally
monotone on `WithLp 2 (H × K)`. -/
theorem isMaximalMonotone_primalDualMonotoneOp {A : H → Set H} {B : K → Set K}
    (L : H →L[ℝ] K) (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) :
    MonotoneOperator.IsMaximalMonotone (primalDualMonotoneOp A B L) := by
  let D := prodPairOp A (MonotoneOperator.opInv B)
  have hD : MonotoneOperator.IsMaximalMonotone D := isMaximalMonotone_prodPairOp hA hB.opInv
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H K
  let p₁ : WithLp 2 (H × K) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H K).comp e.toContinuousLinearMap
  let p₂ : WithLp 2 (H × K) →L[ℝ] K :=
    (ContinuousLinearMap.snd ℝ H K).comp e.toContinuousLinearMap
  let S : WithLp 2 (H × K) →L[ℝ] WithLp 2 (H × K) :=
    e.symm.toContinuousLinearMap.comp ((L.adjoint.comp p₂).prod (-L.comp p₁))
  have hS_apply (z : WithLp 2 (H × K)) :
      S z = WithLp.toLp 2 (L.adjoint z.ofLp.2, -L z.ofLp.1) := rfl
  have hS : ∀ z : WithLp 2 (H × K), 0 ≤ ⟪z, S z⟫_ℝ := fun z ↦ by
    have h0 : ⟪z, S z⟫_ℝ = 0 := by
      simp only [hS_apply, WithLp.prod_inner_apply, inner_neg_right,
        ContinuousLinearMap.adjoint_inner_right]
      linarith [real_inner_comm (L z.ofLp.1) z.ofLp.2]
    exact h0.ge
  have heq : primalDualMonotoneOp A B L =
      MonotoneOperator.opAdd D (MonotoneOperator.ofFun S) := by
    funext z; ext z'
    simp only [mem_primalDualMonotoneOp_iff, MonotoneOperator.mem_opAdd_iff,
      MonotoneOperator.mem_ofFun_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z' - S z, ⟨?_, ?_⟩, S z, rfl, sub_add_cancel z' (S z)⟩
      · simpa [WithLp.ofLp_sub, hS_apply] using h1
      · simpa [WithLp.ofLp_sub, hS_apply, sub_neg_eq_add] using h2
    · rintro ⟨w, ⟨hw1, hw2⟩, _, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [WithLp.ofLp_add, hS_apply] using hw1
      · simpa [WithLp.ofLp_add, hS_apply] using hw2
  rw [heq]
  exact hD.add_continuousLinearMap hS

end PrimalDualOperators

section PrimalDualMetricAndCocoercivity

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The primal--dual preconditioning metric operator $M = \tau M_{\mathrm{CP}}$ from
`eq:VuCondat_M`: $(x, \mu) \mapsto (x - \tau L^* \mu, -\tau L x + (\tau / \sigma) \mu)$. -/
noncomputable def primalDualMetric (L : H →L[ℝ] K) (τ σ : ℝ) :
    WithLp 2 (H × K) →L[ℝ] WithLp 2 (H × K) :=
  τ • Optimization.chambollePockMetric L τ σ

/-- Definitional unfolding of `primalDualMetric`. -/
theorem primalDualMetric_def (L : H →L[ℝ] K) (τ σ : ℝ) :
    primalDualMetric L τ σ = τ • Optimization.chambollePockMetric L τ σ := by
  rfl

/-- Evaluation formula for `primalDualMetric` when $\tau \ne 0$. -/
theorem primalDualMetric_apply (L : H →L[ℝ] K) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (w : WithLp 2 (H × K)) :
    primalDualMetric L τ σ w =
      WithLp.toLp 2 (w.ofLp.1 - τ • L.adjoint w.ofLp.2,
        -(τ • L w.ofLp.1) + (τ / σ) • w.ofLp.2) := by
  rw [primalDualMetric_def, smul_apply, Optimization.chambollePockMetric_apply]
  apply withLp_prod_ext
  · simp only [WithLp.ofLp_smul, Prod.smul_fst, smul_sub, smul_smul,
      mul_one_div_cancel hτ, one_smul]
  · simp only [WithLp.ofLp_smul, Prod.smul_snd, smul_add, smul_neg, smul_smul,
      mul_one_div]

/-- Under $\tau > 0$, $\sigma > 0$, and $\sigma \tau \|L\|^2 < 1$, `primalDualMetric L τ σ` is a
metric operator in the sense of `MonotoneOperator.IsMetricOperator`. -/
theorem isMetricOperator_primalDualMetric (L : H →L[ℝ] K) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1) :
    MonotoneOperator.IsMetricOperator (primalDualMetric L τ σ)
      (τ * ((1 - Real.sqrt (τ * σ) * ‖L‖) * min (1 / τ) (1 / σ)))
      (τ * ((1 + Real.sqrt (τ * σ) * ‖L‖) * max (1 / τ) (1 / σ))) := by
  have hstep' : τ * σ * ‖L‖ ^ 2 < 1 := by linarith [mul_comm σ τ]
  have hM0 := Optimization.isMetricOperator_chambollePockMetric L hτ hσ hstep'
  refine ⟨fun x y ↦ ?_, mul_pos hτ hM0.pos_lower, fun x ↦ ?_, fun x ↦ ?_⟩
  · change ⟪primalDualMetric L τ σ x, y⟫_ℝ = ⟪x, primalDualMetric L τ σ y⟫_ℝ
    rw [primalDualMetric_def, smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right,
      hM0.inner_symm]
  · rw [primalDualMetric_def, smul_apply, real_inner_smul_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM0.lower_le x) hτ.le
  · rw [primalDualMetric_def, smul_apply, real_inner_smul_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM0.le_upper x) hτ.le

private lemma metricNorm_primalDualMetric_sq (L : H →L[ℝ] K) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1) (w : WithLp 2 (H × K)) :
    MonotoneOperator.metricNorm (primalDualMetric L τ σ) w ^ 2 =
      ⟪w, primalDualMetric L τ σ w⟫_ℝ :=
  MonotoneOperator.metricNorm_sq (isMetricOperator_primalDualMetric L hτ hσ hstep) w

/-- On vectors of the form $(u, 0)$, the $M$-induced squared norm coincides with $\|u\|^2$. -/
theorem metricNorm_primalDualMetric_fst_sq (L : H →L[ℝ] K) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1) (u : H) :
    MonotoneOperator.metricNorm (primalDualMetric L τ σ) (WithLp.toLp 2 (u, 0)) ^ 2 =
      ‖u‖ ^ 2 := by
  rw [metricNorm_primalDualMetric_sq L hτ hσ hstep,
    primalDualMetric_apply L hτ.ne' σ, WithLp.prod_inner_apply]
  simp

/-- Sharp bound on $\|(y, 0)\|_{M^{-1}}^2$: for $\tau, \sigma > 0$ with
$\sigma \tau \|L\|^2 < 1$,
$\|(y, 0)\|_{M^{-1}}^2 \le \frac{1}{1 - \tau \sigma \|L\|^2} \|y\|^2$. -/
theorem metricNorm_metricInv_primalDual_fst_sq_le (L : H →L[ℝ] K) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1) (y : H) :
    MonotoneOperator.metricNorm (metricInv (primalDualMetric L τ σ))
      (WithLp.toLp 2 (y, 0)) ^ 2 ≤
      (1 / (1 - τ * σ * ‖L‖ ^ 2)) * ‖y‖ ^ 2 := by
  have hM := isMetricOperator_primalDualMetric L hτ hσ hstep
  set M := primalDualMetric L τ σ
  set w := metricInv M (WithLp.toLp 2 (y, 0))
  set u : H := w.ofLp.1
  set v : K := w.ofLp.2
  have hMw : M w = WithLp.toLp 2 (y, 0) := apply_metricInv hM (WithLp.toLp 2 (y, 0))
  rw [primalDualMetric_apply L hτ.ne' σ] at hMw
  have h1 : u - τ • L.adjoint v = y := by
    simpa [u, v] using congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.1) hMw
  have h2 : -(τ • L u) + (τ / σ) • v = 0 := by
    simpa [u, v] using congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.2) hMw
  have hv_eq : v = σ • L u := by
    have hmul := congrArg ((σ / τ) • ·) h2
    simp only [smul_add, smul_neg, smul_smul, smul_zero] at hmul
    have hc1 : (σ / τ) * τ = σ := by field_simp [hτ.ne']
    have hc2 : (σ / τ) * (τ / σ) = 1 := by field_simp [hτ.ne', hσ.ne']
    rw [hc1, hc2, one_smul] at hmul
    have hv := eq_neg_of_add_eq_zero_right hmul
    simpa using hv
  have hy_eq : y = u - (τ * σ) • L.adjoint (L u) := by
    rw [← h1, hv_eq, map_smul, smul_smul]
  have hnorm_eq :
      MonotoneOperator.metricNorm (metricInv M) (WithLp.toLp 2 (y, 0)) ^ 2 = ⟪u, y⟫_ℝ := by
    rw [← metricNorm_apply_metricInv hM, MonotoneOperator.metricNorm_sq hM]
    change ⟪w, M w⟫_ℝ = ⟪u, y⟫_ℝ
    have hMw' : M w = WithLp.toLp 2 (y, 0) := apply_metricInv hM (WithLp.toLp 2 (y, 0))
    rw [hMw', WithLp.prod_inner_apply]
    simp [u]
  have hinner_eq : ⟪u, y⟫_ℝ = ‖u‖ ^ 2 - (τ * σ) * ‖L u‖ ^ 2 := by
    rw [hy_eq, inner_sub_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hLu_sq : ‖L u‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 := sq_le_sq' (by nlinarith [norm_nonneg (L u), norm_nonneg L, norm_nonneg u])
      (L.le_opNorm u)
    simpa [mul_pow] using h1
  set c : ℝ := 1 - τ * σ * ‖L‖ ^ 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith [mul_comm σ τ]
  have hlow : c * ‖u‖ ^ 2 ≤ ⟪u, y⟫_ℝ := by
    have hτσ_nn : 0 ≤ τ * σ := (mul_pos hτ hσ).le
    have hmul : (τ * σ) * ‖L u‖ ^ 2 ≤ (τ * σ) * (‖L‖ ^ 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hLu_sq hτσ_nn
    dsimp only [c]
    nlinarith
  have hcs : ⟪u, y⟫_ℝ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
  rw [hnorm_eq]
  by_cases hu0 : ‖u‖ = 0
  · have hu_eq : u = 0 := norm_eq_zero.mp hu0
    simp only [hu_eq, inner_zero_left]
    exact mul_nonneg (one_div_nonneg.mpr hc_pos.le) (sq_nonneg _)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hcu_le : c * ‖u‖ ≤ ‖y‖ := by
      have h1 : (c * ‖u‖) * ‖u‖ ≤ ‖y‖ * ‖u‖ := by nlinarith
      exact le_of_mul_le_mul_right h1 hu_pos
    have hu_le : ‖u‖ ≤ (1 / c) * ‖y‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc_pos]
      linarith [mul_comm c ‖u‖]
    calc
      ⟪u, y⟫_ℝ ≤ ‖u‖ * ‖y‖ := hcs
      _ ≤ ((1 / c) * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg y)
      _ = (1 / c) * ‖y‖ ^ 2 := by ring

/-- Repaired cocoercivity modulus of $\mathcal{C}(x, \mu) = (C x, 0)$ with respect to
$\|\cdot\|_M$: if $C$ is $\frac{1}{\beta}$-cocoercive with respect to $\|\cdot\|$, then
$\mathcal{C}$ is $\frac{1}{\tilde{\beta}}$-cocoercive with respect to $\|\cdot\|_M$, where
$\tilde{\beta} = \frac{\beta}{1 - \tau \sigma \|L\|^2}$. -/
theorem isMetricCocoercive_primalDualCocoerciveOp (L : H →L[ℝ] K) {C : H → H} {β τ σ : ℝ}
    (hβ : 0 < β) (hC : IsCocoercive (1 / β) C) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : σ * τ * ‖L‖ ^ 2 < 1) :
    IsMetricCocoercive (primalDualMetric L τ σ) (1 / (β / (1 - τ * σ * ‖L‖ ^ 2)))
      (primalDualCocoerciveOp C) := by
  rw [isMetricCocoercive_iff]
  intro w₁ w₂
  have hc_pos : 0 < 1 - τ * σ * ‖L‖ ^ 2 := by linarith [mul_comm σ τ]
  have hdiff : primalDualCocoerciveOp C w₁ - primalDualCocoerciveOp C w₂ =
      WithLp.toLp 2 (C w₁.ofLp.1 - C w₂.ofLp.1, 0) := by
    apply withLp_prod_ext <;> simp
  rw [hdiff, WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero]
  have hbound := metricNorm_metricInv_primalDual_fst_sq_le L hτ hσ hstep (C w₁.ofLp.1 - C w₂.ofLp.1)
  have hcoeff_nn : 0 ≤ 1 / (β / (1 - τ * σ * ‖L‖ ^ 2)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hcoeff_nn
  have hcancel :
      (1 / (β / (1 - τ * σ * ‖L‖ ^ 2))) * ((1 / (1 - τ * σ * ‖L‖ ^ 2)) *
        ‖C w₁.ofLp.1 - C w₂.ofLp.1‖ ^ 2) =
      (1 / β) * ‖C w₁.ofLp.1 - C w₂.ofLp.1‖ ^ 2 := by
    field_simp [hβ.ne', hc_pos.ne']
  rw [hcancel] at hmul
  exact hmul.trans (hC w₁.ofLp.1 w₂.ofLp.1)

end PrimalDualMetricAndCocoercivity

section PrimalDualAlgorithm

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Predicate expressing that the sequences
$(x_n, \mu_n, \tilde{x}_n, \hat{x}_n, \hat{\mu}_n, p_{x,n}, p_{\mu,n}, u_{x,n}, v_{x,n},
v_{\mu,n})$ are generated by Algorithm 2 (`alg:CondatVu_corrected`, lines 888--897) with effective
cocoercivity parameter $\beta$. -/
structure IsPrimalDualDevSeq (L : H →L[ℝ] K) (A : H → Set H) (B : K → Set K) (C : H → H)
    (τ σ β : ℝ) (ζ lam : ℕ → ℝ) (x : ℕ → H) (μ : ℕ → K) (xTilde xHat : ℕ → H)
    (μHat : ℕ → K) (px : ℕ → H) (pμ : ℕ → K) (ux vx : ℕ → H) (vμ : ℕ → K) : Prop where
  /-- Initial primal forward deviation $u_{x,0} = 0$. -/
  ux_zero : ux 0 = 0
  /-- Initial primal backward deviation $v_{x,0} = 0$. -/
  vx_zero : vx 0 = 0
  /-- Initial dual backward deviation $v_{\mu,0} = 0$. -/
  vμ_zero : vμ 0 = 0
  /-- Forward evaluation point $\tilde{x}_n = x_n + u_{x,n}$. -/
  xTilde_eq : ∀ n : ℕ, xTilde n = x n + ux n
  /-- Primal backward base point
  $\hat{x}_n = x_n + \frac{(1 - \lambda_n)\tau\beta}{2 - \lambda_n\tau\beta} u_{x,n} + v_{x,n}$. -/
  xHat_eq : ∀ n : ℕ,
    xHat n = x n + ((1 - lam n) * τ * β / (2 - lam n * τ * β)) • ux n + vx n
  /-- Dual backward base point $\hat{\mu}_n = \mu_n + v_{\mu,n}$. -/
  μHat_eq : ∀ n : ℕ, μHat n = μ n + vμ n
  /-- Primal resolvent update
  $p_{x,n} = J_{\tau A}(\hat{x}_n - \tau L^* \hat{\mu}_n - \tau C \tilde{x}_n)$. -/
  px_eq : ∀ n : ℕ,
    px n = MonotoneOperator.resolvent A τ (xHat n - τ • L.adjoint (μHat n) - τ • C (xTilde n))
  /-- Dual resolvent update
  $p_{\mu,n} = J_{\sigma B^{-1}}(\hat{\mu}_n + \sigma L(2 p_{x,n} - \hat{x}_n))$. -/
  pμ_eq : ∀ n : ℕ,
    pμ n = MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μHat n + σ • L ((2 : ℝ) • px n - xHat n))
  /-- Relaxed primal iterate update $x_{n+1} = x_n + \lambda_n (p_{x,n} - \hat{x}_n)$. -/
  x_succ_eq : ∀ n : ℕ, x (n + 1) = x n + lam n • (px n - xHat n)
  /-- Relaxed dual iterate update $\mu_{n+1} = \mu_n + \lambda_n (p_{\mu,n} - \hat{\mu}_n)$. -/
  μ_succ_eq : ∀ n : ℕ, μ (n + 1) = μ n + lam n • (pμ n - μHat n)
  /-- Online safeguarding norm condition (`eq:pd_deviations_bound`). -/
  dev_bound : ∀ n : ℕ,
    (lam (n + 1) * τ * β / (2 - lam (n + 1) * τ * β)) * ‖ux (n + 1)‖ ^ 2 +
      (lam (n + 1) * (2 - lam (n + 1) * τ * β) / (4 - 2 * lam (n + 1) - τ * β)) *
        MonotoneOperator.metricNorm (primalDualMetric L τ σ)
          (WithLp.toLp 2 (vx (n + 1), vμ (n + 1))) ^ 2 ≤
    ζ n * (lam n * (4 - 2 * lam n - τ * β) / 2) *
      MonotoneOperator.metricNorm (primalDualMetric L τ σ)
        (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) +
          (lam n * τ * β / (2 - lam n * τ * β)) • WithLp.toLp 2 (ux n, 0) -
          (2 * (1 - lam n) / (4 - 2 * lam n - τ * β)) •
            WithLp.toLp 2 (vx n, vμ n)) ^ 2

/-- Step-equivalence lemma (lines 910--918): the sequential primal--dual resolvent updates of
Algorithm 2 coincide with the preconditioned forward--backward step
$(M + \tau \mathcal{A})^{-1}(M z_n - \tau \mathcal{C} y_n)$ on `WithLp 2 (H × K)`. -/
theorem primalDual_step_eq_precondFBStep {A : H → Set H} {B : K → Set K}
    (L : H →L[ℝ] K) (C : H → H) (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : σ * τ * ‖L‖ ^ 2 < 1) (xTilde : H) (μ : K) (xHat : H) (μHat : K) :
    let px := MonotoneOperator.resolvent A τ (xHat - τ • L.adjoint μHat - τ • C xTilde)
    let pμ := MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μHat + σ • L ((2 : ℝ) • px - xHat))
    WithLp.toLp 2 (px, pμ) =
      precondFBStep (primalDualMetric L τ σ) (primalDualMonotoneOp A B L)
        (primalDualCocoerciveOp C) τ (WithLp.toLp 2 (xTilde, μ))
        (WithLp.toLp 2 (xHat, μHat)) := by
  intro px pμ
  have hM := isMetricOperator_primalDualMetric L hτ hσ hstep
  have h𝒜 := isMaximalMonotone_primalDualMonotoneOp L hA hB
  rw [eq_precondFBStep_iff hM h𝒜 (primalDualCocoerciveOp C) hτ, mem_primalDualMonotoneOp_iff]
  simp only [primalDualMetric_apply L hτ.ne' σ, primalDualCocoerciveOp_apply,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
  constructor
  · have hpx : τ⁻¹ • ((xHat - τ • L.adjoint μHat - τ • C xTilde) - px) ∈ A px :=
      hA.sub_resolvent_mem hτ _
    have heq1 :
        (1 / τ) • (xHat - τ • L.adjoint μHat - (px - τ • L.adjoint pμ)) - C xTilde -
          L.adjoint pμ =
        τ⁻¹ • ((xHat - τ • L.adjoint μHat - τ • C xTilde) - px) := by
      simp only [one_div, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
      abel
    rwa [heq1]
  · have hpμ : σ⁻¹ • ((μHat + σ • L ((2 : ℝ) • px - xHat)) - pμ) ∈
        MonotoneOperator.opInv B pμ :=
      hB.opInv.sub_resolvent_mem hσ _
    have heq2 :
        (1 / τ) • (-(τ • L xHat) + (τ / σ) • μHat - (-(τ • L px) + (τ / σ) • pμ)) - 0 +
          L px =
        σ⁻¹ • ((μHat + σ • L ((2 : ℝ) • px - xHat)) - pμ) := by
      have hc : (1 / τ) * (τ / σ) = σ⁻¹ := by field_simp [hτ.ne', hσ.ne']
      simp only [sub_zero, smul_sub, smul_add, smul_neg, smul_smul, one_div_mul_cancel hτ.ne',
        inv_mul_cancel₀ hσ.ne', one_smul, hc, map_sub, map_add, two_smul]
      abel
    rwa [heq2]

/-- Bridge from Algorithm 2 (`IsPrimalDualDevSeq`) on `H × K` to Algorithm 1 (`IsFBDevSeq`) on
`WithLp 2 (H × K)`. -/
theorem IsPrimalDualDevSeq.toIsFBDevSeq {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    {C : H → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {τ σ β : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : σ * τ * ‖L‖ ^ 2 < 1) {ζ lam : ℕ → ℝ}
    {x xTilde xHat px ux vx : ℕ → H} {μ μHat pμ vμ : ℕ → K}
    (halg : IsPrimalDualDevSeq L A B C τ σ β ζ lam x μ xTilde xHat μHat px pμ ux vx vμ) :
    IsFBDevSeq (primalDualMetric L τ σ) (primalDualMonotoneOp A B L)
      (primalDualCocoerciveOp C) β ζ lam (fun _ ↦ τ)
      (fun n ↦ WithLp.toLp 2 (x n, μ n)) (fun n ↦ WithLp.toLp 2 (xTilde n, μ n))
      (fun n ↦ WithLp.toLp 2 (xHat n, μHat n)) (fun n ↦ WithLp.toLp 2 (px n, pμ n))
      (fun n ↦ WithLp.toLp 2 (ux n, 0)) (fun n ↦ WithLp.toLp 2 (vx n, vμ n)) := by
  refine ⟨?_, ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · apply withLp_prod_ext <;> simp [halg.ux_zero]
  · apply withLp_prod_ext <;> simp [halg.vx_zero, halg.vμ_zero]
  · apply withLp_prod_ext <;> simp [halg.xTilde_eq n]
  · apply withLp_prod_ext <;> simp [halg.xHat_eq n, halg.μHat_eq n]
  · simp only [halg.px_eq n, halg.pμ_eq n]
    exact primalDual_step_eq_precondFBStep L C hA hB hτ hσ hstep (xTilde n) (μ n) (xHat n) (μHat n)
  · apply withLp_prod_ext <;> simp [halg.x_succ_eq n, halg.μ_succ_eq n]
  · rw [metricNorm_primalDualMetric_fst_sq L hτ hσ hstep, ellSq_def]
    simpa only [mul_assoc] using halg.dev_bound n

/-- Repaired Corollary 1 (`cor:primal_dual_split`, lines 905--920): under Assumption 3 with
effective cocoercivity modulus $\tilde{\beta} = \beta / (1 - \tau \sigma \|L\|^2)$, the primal--dual
sequence $(x_n, \mu_n)$ converges weakly to a zero $(x^\star, \mu^\star) \in
\mathrm{zer}(\mathcal{A} + \mathcal{C})$, and $(x_n)$ converges weakly to
$x^\star \in \mathrm{zer}(A + L^* B L + C)$. -/
theorem cor_primal_dual_split_repaired {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    {C : H → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {β ε τ σ : ℝ} (hβ : 0 < β)
    (hC : IsCocoercive (1 / β) C)
    (hzer : (MonotoneOperator.zeroSet (primalDualCompositeOp A B L C)).Nonempty)
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1)
    {ζ lam : ℕ → ℝ}
    (hp : IsParameterSeq (β / (1 - τ * σ * ‖L‖ ^ 2)) ε ζ lam (fun _ ↦ τ))
    {x xTilde xHat px ux vx : ℕ → H} {μ μHat pμ vμ : ℕ → K}
    (halg : IsPrimalDualDevSeq L A B C τ σ (β / (1 - τ * σ * ‖L‖ ^ 2)) ζ lam
      x μ xTilde xHat μHat px pμ ux vx vμ) :
    (∃ wStar ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (primalDualMonotoneOp A B L)
          (MonotoneOperator.ofFun (primalDualCocoerciveOp C))),
      Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H × K)) (WithLp.toLp 2 (x n, μ n)))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × K)) wStar))) ∧
    (∃ xStar ∈ MonotoneOperator.zeroSet (primalDualCompositeOp A B L C),
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  have hc_pos : 0 < 1 - τ * σ * ‖L‖ ^ 2 := by linarith [mul_comm σ τ]
  have hβ_tilde : 0 < β / (1 - τ * σ * ‖L‖ ^ 2) := div_pos hβ hc_pos
  have hM := isMetricOperator_primalDualMetric L hτ hσ hstep
  have h𝒜 := isMaximalMonotone_primalDualMonotoneOp L hA hB
  have h𝒞 := isMetricCocoercive_primalDualCocoerciveOp L hβ hC hτ hσ hstep
  have hzer_pd :
      (MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (primalDualMonotoneOp A B L)
          (MonotoneOperator.ofFun (primalDualCocoerciveOp C)))).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hzer
    obtain ⟨μ₀, hμ₀⟩ :=
      (mem_zeroSet_primalDualCompositeOp_iff_exists_zeroSet_opAdd A B L C x₀).mp hx₀
    exact ⟨WithLp.toLp 2 (x₀, μ₀), hμ₀⟩
  have hfb := halg.toIsFBDevSeq hA hB hτ hσ hstep
  obtain ⟨wStar, hwStar_mem, hwStar_lim⟩ :=
    tendsto_toWeakSpace_zeroSet hM hβ_tilde h𝒜 h𝒞 hzer_pd hp hfb
  refine ⟨⟨wStar, hwStar_mem, hwStar_lim⟩, ⟨wStar.ofLp.1, ?_, ?_⟩⟩
  · rw [mem_zeroSet_primalDualCompositeOp_iff_exists_zeroSet_opAdd]
    refine ⟨wStar.ofLp.2, ?_⟩
    simpa only [WithLp.toLp_ofLp] using hwStar_mem
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hwStar_lim ⊢
    intro f
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H K
    let fstCLM : WithLp 2 (H × K) →L[ℝ] H :=
      (ContinuousLinearMap.fst ℝ H K).comp e.toContinuousLinearMap
    simpa [fstCLM, e] using hwStar_lim (f.comp fstCLM)

/-- Remark 3 (lines 928--935): when $u_{x,n} = 0$, $v_{x,n} = 0$, $v_{\mu,n} = 0$, and
$\lambda_n = 1$, Algorithm 2 reduces to the standard Condat--Vũ primal--dual algorithm. -/
theorem primalDual_zero_dev_eq_condatVu {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    {C : H → H} {τ σ β : ℝ} {ζ : ℕ → ℝ}
    {x xTilde xHat px ux vx : ℕ → H} {μ μHat pμ vμ : ℕ → K}
    (halg : IsPrimalDualDevSeq L A B C τ σ β ζ (fun _ ↦ 1) x μ xTilde xHat μHat px pμ ux vx vμ)
    (hux : ∀ n, ux n = 0) (hvx : ∀ n, vx n = 0) (hvμ : ∀ n, vμ n = 0) (n : ℕ) :
    x (n + 1) = MonotoneOperator.resolvent A τ (x n - τ • L.adjoint (μ n) - τ • C (x n)) ∧
    μ (n + 1) = MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μ n + σ • L ((2 : ℝ) • x (n + 1) - x n)) := by
  have hxt : xTilde n = x n := by rw [halg.xTilde_eq n, hux n, add_zero]
  have hxh : xHat n = x n := by rw [halg.xHat_eq n, hux n, hvx n, smul_zero, add_zero, add_zero]
  have hμh : μHat n = μ n := by rw [halg.μHat_eq n, hvμ n, add_zero]
  have hx1 : x (n + 1) = px n := by rw [halg.x_succ_eq n, hxh, one_smul, add_sub_cancel]
  have hμ1 : μ (n + 1) = pμ n := by rw [halg.μ_succ_eq n, hμh, one_smul, add_sub_cancel]
  exact ⟨by rw [hx1, halg.px_eq n, hxt, hxh, hμh],
    by rw [hμ1, halg.pμ_eq n, hμh, hxh, hx1]⟩

/-- Remark 3 (lines 934--935): additionally setting $C = 0$ reduces Algorithm 2 to the basic
Chambolle--Pock primal--dual method. -/
theorem primalDual_zero_dev_zero_C_eq_chambollePock {L : H →L[ℝ] K} {A : H → Set H}
    {B : K → Set K} {τ σ β : ℝ} {ζ : ℕ → ℝ}
    {x xTilde xHat px ux vx : ℕ → H} {μ μHat pμ vμ : ℕ → K}
    (halg : IsPrimalDualDevSeq L A B (0 : H → H) τ σ β ζ (fun _ ↦ 1)
      x μ xTilde xHat μHat px pμ ux vx vμ)
    (hux : ∀ n, ux n = 0) (hvx : ∀ n, vx n = 0) (hvμ : ∀ n, vμ n = 0) (n : ℕ) :
    x (n + 1) = MonotoneOperator.resolvent A τ (x n - τ • L.adjoint (μ n)) ∧
    μ (n + 1) = MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μ n + σ • L ((2 : ℝ) • x (n + 1) - x n)) := by
  obtain ⟨hx1, hμ1⟩ := primalDual_zero_dev_eq_condatVu halg hux hvx hvμ n
  simpa using And.intro hx1 hμ1

/-- Remark 4 (lines 941--948): setting $C = 0$, $\beta = 0$, and $u_{x,n} = 0$ yields the
Chambolle--Pock method with deviations, simplifying the safeguarding bound to `(945)` and
producing a valid `IsBackwardDevSeq` trajectory. -/
theorem primalDual_chambollePock_with_deviations {L : H →L[ℝ] K} {A : H → Set H}
    {B : K → Set K} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {ε τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : σ * τ * ‖L‖ ^ 2 < 1) {ζ lam : ℕ → ℝ}
    (hp : IsBackwardParameterSeq ε ζ lam (fun _ ↦ τ))
    {x xTilde xHat px vx : ℕ → H} {μ μHat pμ vμ : ℕ → K}
    (halg : IsPrimalDualDevSeq L A B (0 : H → H) τ σ 0 ζ lam
      x μ xTilde xHat μHat px pμ (fun _ ↦ 0) vx vμ) :
    (∀ n : ℕ,
      MonotoneOperator.metricNorm (primalDualMetric L τ σ)
        (WithLp.toLp 2 (vx (n + 1), vμ (n + 1))) ^ 2 ≤
      ζ n * ((2 - lam (n + 1)) * (2 - lam n) * lam n / lam (n + 1)) *
        MonotoneOperator.metricNorm (primalDualMetric L τ σ)
          (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
            ((1 - lam n) / (2 - lam n)) • WithLp.toLp 2 (vx n, vμ n)) ^ 2) ∧
    IsBackwardDevSeq (primalDualMetric L τ σ) (primalDualMonotoneOp A B L) ζ lam (fun _ ↦ τ)
      (fun n ↦ WithLp.toLp 2 (x n, μ n)) (fun n ↦ WithLp.toLp 2 (xHat n, μHat n))
      (fun n ↦ WithLp.toLp 2 (px n, pμ n)) (fun n ↦ WithLp.toLp 2 (vx n, vμ n)) := by
  have hdev_simp : ∀ n : ℕ,
      MonotoneOperator.metricNorm (primalDualMetric L τ σ)
        (WithLp.toLp 2 (vx (n + 1), vμ (n + 1))) ^ 2 ≤
      ζ n * ((2 - lam (n + 1)) * (2 - lam n) * lam n / lam (n + 1)) *
        MonotoneOperator.metricNorm (primalDualMetric L τ σ)
          (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
            ((1 - lam n) / (2 - lam n)) • WithLp.toLp 2 (vx n, vμ n)) ^ 2 := by
    intro n
    have hdev := halg.dev_bound n
    have hlam1_pos : 0 < lam (n + 1) := hp.lam_pos (n + 1)
    have h2_1_pos : 0 < 2 - lam (n + 1) := hp.two_sub_lam_pos (n + 1)
    have h2_0_pos : 0 < 2 - lam n := hp.two_sub_lam_pos n
    simp only [mul_zero, sub_zero, zero_div, zero_mul, zero_add, zero_smul, add_zero] at hdev
    have hd1 : 4 - 2 * lam (n + 1) = 2 * (2 - lam (n + 1)) := by ring
    have hd0 : 4 - 2 * lam n = 2 * (2 - lam n) := by ring
    have hc1 : 2 * (1 - lam n) / (2 * (2 - lam n)) = (1 - lam n) / (2 - lam n) := by
      field_simp [h2_0_pos.ne']
    rw [hd1, hd0, hc1] at hdev
    have hmul :=
      mul_le_mul_of_nonneg_left hdev (div_pos (mul_pos zero_lt_two h2_1_pos) hlam1_pos).le
    have hcancel_lhs :
        (2 * (2 - lam (n + 1)) / lam (n + 1)) *
          (lam (n + 1) * 2 / (2 * (2 - lam (n + 1)))) = 2 := by
      field_simp [hlam1_pos.ne', h2_1_pos.ne']
    have hcancel_rhs :
        (2 * (2 - lam (n + 1)) / lam (n + 1)) *
          (ζ n * (lam n * (2 * (2 - lam n)) / 2)) =
        2 * (ζ n * ((2 - lam (n + 1)) * (2 - lam n) * lam n / lam (n + 1))) := by
      field_simp [hlam1_pos.ne']
    have h1 :
        2 * MonotoneOperator.metricNorm (primalDualMetric L τ σ)
          (WithLp.toLp 2 (vx (n + 1), vμ (n + 1))) ^ 2 ≤
        2 * (ζ n * ((2 - lam (n + 1)) * (2 - lam n) * lam n / lam (n + 1)) *
          MonotoneOperator.metricNorm (primalDualMetric L τ σ)
            (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
              ((1 - lam n) / (2 - lam n)) • WithLp.toLp 2 (vx n, vμ n)) ^ 2) := by
      calc
        2 * MonotoneOperator.metricNorm (primalDualMetric L τ σ)
              (WithLp.toLp 2 (vx (n + 1), vμ (n + 1))) ^ 2 =
            (2 * (2 - lam (n + 1)) / lam (n + 1)) *
              ((lam (n + 1) * 2 / (2 * (2 - lam (n + 1)))) *
                MonotoneOperator.metricNorm (primalDualMetric L τ σ)
                  (WithLp.toLp 2 (vx (n + 1), vμ (n + 1))) ^ 2) := by
          rw [← mul_assoc, hcancel_lhs]
        _ ≤ (2 * (2 - lam (n + 1)) / lam (n + 1)) *
              (ζ n * (lam n * (2 * (2 - lam n)) / 2) *
                MonotoneOperator.metricNorm (primalDualMetric L τ σ)
                  (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
                    ((1 - lam n) / (2 - lam n)) • WithLp.toLp 2 (vx n, vμ n)) ^ 2) := hmul
        _ = _ := by
          calc
            (2 * (2 - lam (n + 1)) / lam (n + 1)) *
                (ζ n * (lam n * (2 * (2 - lam n)) / 2) *
                  MonotoneOperator.metricNorm (primalDualMetric L τ σ)
                    (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
                      ((1 - lam n) / (2 - lam n)) • WithLp.toLp 2 (vx n, vμ n)) ^ 2) =
              ((2 * (2 - lam (n + 1)) / lam (n + 1)) *
                (ζ n * (lam n * (2 * (2 - lam n)) / 2))) *
                MonotoneOperator.metricNorm (primalDualMetric L τ σ)
                  (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
                    ((1 - lam n) / (2 - lam n)) • WithLp.toLp 2 (vx n, vμ n)) ^ 2 := by ring
            _ = _ := by rw [hcancel_rhs]; ring
    linarith
  refine ⟨hdev_simp, ?_⟩
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · apply withLp_prod_ext <;> simp [halg.vx_zero, halg.vμ_zero]
  · apply withLp_prod_ext <;> simp [halg.xHat_eq n, halg.μHat_eq n]
  · simp only [halg.px_eq n, halg.pμ_eq n]
    have hC0 :
        primalDualCocoerciveOp (0 : H → H) = (0 : WithLp 2 (H × K) → WithLp 2 (H × K)) :=
      funext fun _ ↦ withLp_prod_ext rfl rfl
    rw [← precondFBStep_zero_C (primalDualMetric L τ σ) (primalDualMonotoneOp A B L) τ
      (WithLp.toLp 2 (xTilde n, μ n)), ← hC0]
    exact primalDual_step_eq_precondFBStep L (0 : H → H) hA hB hτ hσ hstep
      (xTilde n) (μ n) (xHat n) (μHat n)
  · apply withLp_prod_ext <;> simp [halg.x_succ_eq n, halg.μ_succ_eq n]
  · rw [backwardEllSq_def]
    have hlam1_pos : 0 < lam (n + 1) := hp.lam_pos (n + 1)
    have h2_1_pos : 0 < 2 - lam (n + 1) := hp.two_sub_lam_pos (n + 1)
    have hmul := mul_le_mul_of_nonneg_left (hdev_simp n) (div_pos hlam1_pos h2_1_pos).le
    have hcancel :
        (lam (n + 1) / (2 - lam (n + 1))) *
          (ζ n * ((2 - lam (n + 1)) * (2 - lam n) * lam n / lam (n + 1))) =
        ζ n * (lam n * (2 - lam n)) := by
      field_simp [hlam1_pos.ne', h2_1_pos.ne']
    calc
      (lam (n + 1) / (2 - lam (n + 1))) *
          MonotoneOperator.metricNorm (primalDualMetric L τ σ)
            (WithLp.toLp 2 (vx (n + 1), vμ (n + 1))) ^ 2 ≤
        (lam (n + 1) / (2 - lam (n + 1))) *
          (ζ n * ((2 - lam (n + 1)) * (2 - lam n) * lam n / lam (n + 1)) *
            MonotoneOperator.metricNorm (primalDualMetric L τ σ)
              (WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
                ((1 - lam n) / (2 - lam n)) • WithLp.toLp 2 (vx n, vμ n)) ^ 2) := hmul
      _ = _ := by
        rw [← mul_assoc, hcancel]
        ring

end PrimalDualAlgorithm

section Counterexamples

/-- Counterexample to unadjusted `ms.tex` line 872: with $H = K = \mathbb{R}$,
$L = \mathrm{Id}$, $C = \mathrm{Id}$ ($\beta = 1$), $\tau = 3/2$, and $\sigma = 3/5$
($\sigma \tau \|L\|^2 = 9/10 < 1$), the operator $\mathcal{C}(x, \mu) = (C x, 0)$ is **not**
$1/\beta$-cocoercive with respect to $\|\cdot\|_M$. -/
theorem counterexample_unadjusted_cocoercivity :
    ¬ IsMetricCocoercive
      (primalDualMetric (ContinuousLinearMap.id ℝ ℝ) (3 / 2 : ℝ) (3 / 5 : ℝ))
      (1 / 1 : ℝ) (primalDualCocoerciveOp (id : ℝ → ℝ)) := by
  intro hcoc
  set M := primalDualMetric (ContinuousLinearMap.id ℝ ℝ) (3 / 2 : ℝ) (3 / 5 : ℝ)
  have hM : MonotoneOperator.IsMetricOperator M
      ((3 / 2 : ℝ) * ((1 - Real.sqrt ((3 / 2 : ℝ) * (3 / 5 : ℝ)) *
        ‖ContinuousLinearMap.id ℝ ℝ‖) * min (1 / (3 / 2 : ℝ)) (1 / (3 / 5 : ℝ))))
      ((3 / 2 : ℝ) * ((1 + Real.sqrt ((3 / 2 : ℝ) * (3 / 5 : ℝ)) *
        ‖ContinuousLinearMap.id ℝ ℝ‖) * max (1 / (3 / 2 : ℝ)) (1 / (3 / 5 : ℝ)))) :=
    isMetricOperator_primalDualMetric (ContinuousLinearMap.id ℝ ℝ) (by norm_num) (by norm_num)
      (by norm_num)
  have hM_vec : M (WithLp.toLp 2 ((10 : ℝ), (6 : ℝ))) = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
    rw [primalDualMetric_apply (ContinuousLinearMap.id ℝ ℝ) (by norm_num) (3 / 5 : ℝ)]
    apply withLp_prod_ext <;> simp [ContinuousLinearMap.adjoint_id] <;> norm_num
  have hMinv_vec :
      metricInv M (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) = WithLp.toLp 2 ((10 : ℝ), (6 : ℝ)) := by
    rw [← hM_vec]
    exact metricInv_apply_self hM _
  have hnorm_sq :
      MonotoneOperator.metricNorm (metricInv M) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) ^ 2 = 10 := by
    rw [MonotoneOperator.metricNorm_sq (isMetricOperator_metricInv hM), hMinv_vec,
      WithLp.prod_inner_apply]
    norm_num
  have hineq := (isMetricCocoercive_iff.mp hcoc)
    (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
  have hsub :
      primalDualCocoerciveOp (id : ℝ → ℝ) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) -
        primalDualCocoerciveOp (id : ℝ → ℝ) (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) =
      WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
    apply withLp_prod_ext <;> simp
  rw [hsub, hnorm_sq, WithLp.prod_inner_apply] at hineq
  norm_num at hineq

/-- Counterexample to unadjusted Corollary 1 (`cor:primal_dual_split`, `ms.tex` lines 905--920):
with $H = K = \mathbb{R}$, $A = 0$, $B = N_{\{0\}}$ ($B^{-1} = 0$), $L = \mathrm{Id}$,
$C = \mathrm{Id}$ ($\beta = 1$), $\tau = 3/2$, $\sigma = 3/5$ ($\sigma \tau \|L\|^2 = 9/10 < 1$),
and unadjusted parameters $\epsilon = 1/4$, $\zeta_n = 0$, $\lambda_n = 1$, $\gamma_n = 3/2$, every
hypothesis of Assumption 3, unadjusted Assumption 2, and Algorithm 2 with zero deviations holds from
$(x_0, \mu_0) = (1, 1)$, yet $(x_n, \mu_n) = ((-2)^n, (-2)^n)$ diverges with $\|x_n\| = 2^n$. -/
theorem counterexample_unadjusted_cor_primal_dual_split :
    ∃ (L : ℝ →L[ℝ] ℝ) (A : ℝ → Set ℝ) (B : ℝ → Set ℝ) (C : ℝ → ℝ)
      (β ε τ σ : ℝ) (ζ lam : ℕ → ℝ) (x μ px pμ : ℕ → ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      MonotoneOperator.IsMaximalMonotone B ∧
      0 < β ∧
      IsCocoercive (1 / β) C ∧
      (MonotoneOperator.zeroSet (primalDualCompositeOp A B L C)).Nonempty ∧
      0 < τ ∧ 0 < σ ∧ σ * τ * ‖L‖ ^ 2 < 1 ∧
      IsParameterSeq β ε ζ lam (fun _ ↦ τ) ∧
      IsPrimalDualDevSeq L A B C τ σ β ζ lam x μ x x μ px pμ
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (∀ n : ℕ, x n = (-2 : ℝ) ^ n ∧ μ n = (-2 : ℝ) ^ n ∧ ‖x n‖ = (2 : ℝ) ^ n) := by
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun (0 : ℝ → ℝ)
  let B : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone ({0} : Set ℝ)
  let C : ℝ → ℝ := id
  let β : ℝ := 1
  let ε : ℝ := 1 / 4
  let τ : ℝ := 3 / 2
  let σ : ℝ := 3 / 5
  let ζ : ℕ → ℝ := fun _ ↦ 0
  let lam : ℕ → ℝ := fun _ ↦ 1
  let x : ℕ → ℝ := fun n ↦ (-2 : ℝ) ^ n
  let μ : ℕ → ℝ := fun n ↦ (-2 : ℝ) ^ n
  let px : ℕ → ℝ := fun n ↦ (-2 : ℝ) ^ (n + 1)
  let pμ : ℕ → ℝ := fun n ↦ (-2 : ℝ) ^ (n + 1)
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_zero
  have hB : MonotoneOperator.IsMaximalMonotone B :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone
      (singleton_nonempty 0) isClosed_singleton (convex_singleton 0)
  have hC : IsCocoercive (1 / β) C := by
    rw [isCocoercive_iff]
    intro a b
    dsimp only [β, C, id_eq]
    rw [real_inner_self_eq_norm_sq]
    norm_num
  have hzer : (MonotoneOperator.zeroSet (primalDualCompositeOp A B L C)).Nonempty := by
    refine ⟨0, 0, MonotoneOperator.mem_ofFun_iff.mpr rfl, 0, ?_, by simp [L, C]⟩
    simp [B, VariationalAnalysis.mem_convexNormalCone_iff]
  have hp : IsParameterSeq β ε ζ lam (fun _ ↦ τ) := by
    have hmin : ε < min 1 (4 / (3 + β)) := by
      dsimp only [ε, β]
      norm_num
    refine ⟨by norm_num [ε], hmin, fun _ ↦ by norm_num [ζ], fun _ ↦ by norm_num [ζ, ε],
      fun _ ↦ by norm_num [τ, ε], fun _ ↦ by norm_num [τ, ε, β],
      fun _ ↦ by norm_num [lam, ε], fun _ ↦ by norm_num [lam, τ, β, ε]⟩
  have hB_inv : MonotoneOperator.opInv B = MonotoneOperator.ofFun (0 : ℝ → ℝ) := by
    funext y
    ext w
    simp only [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, B,
      VariationalAnalysis.mem_convexNormalCone_iff, mem_singleton_iff]
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      exact ⟨rfl, fun z hz ↦ by simp [hz]⟩
  have hresB : ∀ z : ℝ, MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ z = z := by
    intro z
    symm
    rw [hB_inv, MonotoneOperator.isMaximalMonotone_zero.eq_resolvent_iff_mem (by norm_num [σ]),
      MonotoneOperator.mem_ofFun_iff]
    simp
  have hresA : ∀ z : ℝ, MonotoneOperator.resolvent A τ z = z := by
    intro z
    symm
    rw [hA.eq_resolvent_iff_mem (by norm_num [τ]), MonotoneOperator.mem_ofFun_iff]
    simp
  have halg : IsPrimalDualDevSeq L A B C τ σ β ζ lam x μ x x μ px pμ
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨rfl, rfl, rfl, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
      fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [hresA]
      dsimp only [px, x, μ, τ, L, C, id_eq]
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul,
        pow_succ]
      ring
    · rw [hresB]
      dsimp only [pμ, px, x, μ, σ, L]
      simp only [ContinuousLinearMap.id_apply, smul_eq_mul, pow_succ]
      ring
    · dsimp only [x, px, lam]
      simp
    · dsimp only [μ, pμ, lam]
      simp
    · have h0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
      simp only [h0, norm_zero, MonotoneOperator.metricNorm_zero, zero_pow two_ne_zero,
        mul_zero, zero_add, ζ]
      norm_num
  refine ⟨L, A, B, C, β, ε, τ, σ, ζ, lam, x, μ, px, pμ, hA, hB, by norm_num [β], hC, hzer,
    by norm_num [τ], by norm_num [σ], by norm_num [σ, τ, L], hp, halg, fun n ↦ ?_⟩
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [x]
  rw [norm_pow, Real.norm_eq_abs]
  norm_num

end Counterexamples

section InertialPrimalDual

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Predicate expressing that the sequences
$(x_n, \mu_n, \hat{x}_n, \hat{\mu}_n, p_{x,n}, p_{\mu,n})$ are generated by Algorithm 4
(`alg:inertial_pd`, lines 1003--1022), the inertial primal--dual splitting method for
$0 \in A x + L^* B(L x)$ with inertial coefficients $(a_n)$. -/
structure IsInertialPrimalDualSeq (L : H →L[ℝ] K) (A : H → Set H) (B : K → Set K)
    (τ σ : ℝ) (ζ lam a : ℕ → ℝ) (x : ℕ → H) (μ : ℕ → K) (xHat : ℕ → H) (μHat : ℕ → K)
    (px : ℕ → H) (pμ : ℕ → K) : Prop where
  /-- Initial inertial parameter $a_0 = 0$. -/
  a_zero : a 0 = 0
  /-- Primal inertial extrapolation $\hat{x}_n = x_n + a_n (x_n - x_{n-1})$. -/
  xHat_eq : ∀ n : ℕ, xHat n = x n + a n • (x n - x (n - 1))
  /-- Dual inertial extrapolation $\hat{\mu}_n = \mu_n + a_n (\mu_n - \mu_{n-1})$. -/
  μHat_eq : ∀ n : ℕ, μHat n = μ n + a n • (μ n - μ (n - 1))
  /-- Primal resolvent step $p_{x,n} = J_{\tau A}(\hat{x}_n - \tau L^* \hat{\mu}_n)$. -/
  px_eq : ∀ n : ℕ, px n = MonotoneOperator.resolvent A τ (xHat n - τ • L.adjoint (μHat n))
  /-- Dual resolvent step
  $p_{\mu,n} = J_{\sigma B^{-1}}(\hat{\mu}_n + \sigma L(2 p_{x,n} - \hat{x}_n))$. -/
  pμ_eq : ∀ n : ℕ,
    pμ n = MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μHat n + σ • L ((2 : ℝ) • px n - xHat n))
  /-- Relaxed primal iterate update $x_{n+1} = x_n + \lambda_n (p_{x,n} - \hat{x}_n)$. -/
  x_succ_eq : ∀ n : ℕ, x (n + 1) = x n + lam n • (px n - xHat n)
  /-- Relaxed dual iterate update $\mu_{n+1} = \mu_n + \lambda_n (p_{\mu,n} - \hat{\mu}_n)$. -/
  μ_succ_eq : ∀ n : ℕ, μ (n + 1) = μ n + lam n • (pμ n - μHat n)
  /-- Online inertial safeguarding condition (`eq:pd_deviations_bound_inertial`). -/
  inertial_bound : ∀ n : ℕ,
    a (n + 1) ^ 2 *
      MonotoneOperator.metricNorm (primalDualMetric L τ σ)
        (WithLp.toLp 2 (x (n + 1) - x n, μ (n + 1) - μ n)) ^ 2 ≤
    ζ n * (lam n * (2 - lam n) * (2 - lam (n + 1)) / lam (n + 1)) *
      MonotoneOperator.metricNorm (primalDualMetric L τ σ)
        (WithLp.toLp 2 (px n - x n, pμ n - μ n) +
          (((lam n - 1) / (2 - lam n)) * a n) •
            WithLp.toLp 2 (x n - x (n - 1), μ n - μ (n - 1))) ^ 2

/-- Bridge from Algorithm 4 (`IsInertialPrimalDualSeq`) to the $\beta = 0$ preconditioned
backward iteration with deviations (`IsBackwardDevSeq`) for $\mathcal{A}$ under metric $M$. -/
theorem IsInertialPrimalDualSeq.toIsBackwardDevSeq {L : H →L[ℝ] K} {A : H → Set H}
    {B : K → Set K} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {ε τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : σ * τ * ‖L‖ ^ 2 < 1) {ζ lam a : ℕ → ℝ}
    (hp : IsBackwardParameterSeq ε ζ lam (fun _ ↦ τ))
    {x xHat px : ℕ → H} {μ μHat pμ : ℕ → K}
    (halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ) :
    IsBackwardDevSeq (primalDualMetric L τ σ) (primalDualMonotoneOp A B L) ζ lam (fun _ ↦ τ)
      (fun n ↦ WithLp.toLp 2 (x n, μ n))
      (fun n ↦ WithLp.toLp 2 (xHat n, μHat n))
      (fun n ↦ WithLp.toLp 2 (px n, pμ n))
      (fun n ↦ a n • WithLp.toLp 2 (x n - x (n - 1), μ n - μ (n - 1))) := by
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · simp [halg.a_zero]
  · apply withLp_prod_ext <;> simp [halg.xHat_eq n, halg.μHat_eq n]
  · simp only [halg.px_eq n, halg.pμ_eq n]
    have hC0 :
        primalDualCocoerciveOp (0 : H → H) = (0 : WithLp 2 (H × K) → WithLp 2 (H × K)) :=
      funext fun _ ↦ withLp_prod_ext rfl rfl
    rw [← precondFBStep_zero_C (primalDualMetric L τ σ) (primalDualMonotoneOp A B L) τ
      (WithLp.toLp 2 (x n, μ n)), ← hC0]
    simpa using primalDual_step_eq_precondFBStep L (0 : H → H) hA hB hτ hσ hstep
      (x n) (μ n) (xHat n) (μHat n)
  · apply withLp_prod_ext <;> simp [halg.x_succ_eq n, halg.μ_succ_eq n]
  · rw [backwardEllSq_def, MonotoneOperator.metricNorm_smul, mul_pow, sq_abs]
    have hlam1_pos : 0 < lam (n + 1) := hp.lam_pos (n + 1)
    have h2_1_pos : 0 < 2 - lam (n + 1) := hp.two_sub_lam_pos (n + 1)
    have hvec :
        WithLp.toLp 2 (px n, pμ n) - WithLp.toLp 2 (x n, μ n) -
          ((1 - lam n) / (2 - lam n)) •
            (a n • WithLp.toLp 2 (x n - x (n - 1), μ n - μ (n - 1))) =
        WithLp.toLp 2 (px n - x n, pμ n - μ n) +
          (((lam n - 1) / (2 - lam n)) * a n) •
            WithLp.toLp 2 (x n - x (n - 1), μ n - μ (n - 1)) := by
      apply withLp_prod_ext
      · simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
          Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_smul]
        have hc : -(((1 - lam n) / (2 - lam n)) * a n) = ((lam n - 1) / (2 - lam n)) * a n := by
          ring
        rw [sub_eq_add_neg, ← neg_smul, hc]
      · simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
          Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_smul]
        have hc : -(((1 - lam n) / (2 - lam n)) * a n) = ((lam n - 1) / (2 - lam n)) * a n := by
          ring
        rw [sub_eq_add_neg, ← neg_smul, hc]
    rw [hvec]
    have hmul := mul_le_mul_of_nonneg_left (halg.inertial_bound n) (div_pos hlam1_pos h2_1_pos).le
    have hcancel :
        (lam (n + 1) / (2 - lam (n + 1))) *
          (ζ n * (lam n * (2 - lam n) * (2 - lam (n + 1)) / lam (n + 1))) =
        ζ n * (lam n * (2 - lam n)) := by
      field_simp [hlam1_pos.ne', h2_1_pos.ne']
    calc
      (lam (n + 1) / (2 - lam (n + 1))) *
          (a (n + 1) ^ 2 *
            MonotoneOperator.metricNorm (primalDualMetric L τ σ)
              (WithLp.toLp 2 (x (n + 1) - x n, μ (n + 1) - μ n)) ^ 2) ≤
        (lam (n + 1) / (2 - lam (n + 1))) *
          (ζ n * (lam n * (2 - lam n) * (2 - lam (n + 1)) / lam (n + 1)) *
            MonotoneOperator.metricNorm (primalDualMetric L τ σ)
              (WithLp.toLp 2 (px n - x n, pμ n - μ n) +
                (((lam n - 1) / (2 - lam n)) * a n) •
                  WithLp.toLp 2 (x n - x (n - 1), μ n - μ (n - 1))) ^ 2) := hmul
      _ = _ := by
        rw [← mul_assoc, hcancel]
        ring

/-- Weak convergence of Algorithm 4 (`alg:inertial_pd`, Section 6, lines 997--1022): for
maximally monotone $A, B$ with $\mathrm{zer}(A + L^* B L) \ne \emptyset$, step sizes
$\tau, \sigma > 0$ with $\sigma \tau \|L\|^2 < 1$, and parameter sequences satisfying
`IsBackwardParameterSeq`, any trajectory of Algorithm 4 has $(x_n, \mu_n)$ converging weakly to
a zero of $\mathcal{A}$ and $(x_n)$ converging weakly to a zero of $A + L^* B L$. -/
theorem inertial_primal_dual_weak_convergence {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hzer : (MonotoneOperator.zeroSet (primalDualCompositeOp A B L 0)).Nonempty)
    {ε τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1)
    {ζ lam a : ℕ → ℝ} (hp : IsBackwardParameterSeq ε ζ lam (fun _ ↦ τ))
    {x xHat px : ℕ → H} {μ μHat pμ : ℕ → K}
    (halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ) :
    (∃ wStar ∈ MonotoneOperator.zeroSet (primalDualMonotoneOp A B L),
      Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H × K)) (WithLp.toLp 2 (x n, μ n)))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × K)) wStar))) ∧
    (∃ xStar ∈ MonotoneOperator.zeroSet (primalDualCompositeOp A B L 0),
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar))) := by
  have hM := isMetricOperator_primalDualMetric L hτ hσ hstep
  have h𝒜 := isMaximalMonotone_primalDualMonotoneOp L hA hB
  have hzer_𝒜 : (MonotoneOperator.zeroSet (primalDualMonotoneOp A B L)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hzer
    obtain ⟨μ₀, hμ₀⟩ :=
      (mem_zeroSet_primalDualCompositeOp_iff_exists_zeroSet_opAdd A B L 0 x₀).mp hx₀
    refine ⟨WithLp.toLp 2 (x₀, μ₀), ?_⟩
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hμ₀
    obtain ⟨v, hv, _, rfl, hv_sum⟩ := hμ₀
    have hv0 : v = 0 := by
      have h0 : WithLp.toLp 2 ((0 : H), (0 : K)) = 0 := rfl
      simpa [primalDualCocoerciveOp_apply, h0] using hv_sum
    rw [MonotoneOperator.mem_zeroSet_iff]
    rwa [← hv0]
  have hback := halg.toIsBackwardDevSeq hA hB hτ hσ hstep hp
  obtain ⟨-, -, wStar, hwStar_mem, hwStar_lim⟩ :=
    backward_weak_convergence hM h𝒜 hzer_𝒜 hp hback
  refine ⟨⟨wStar, hwStar_mem, hwStar_lim⟩, ⟨wStar.ofLp.1, ?_, ?_⟩⟩
  · rw [mem_zeroSet_primalDualCompositeOp_iff_exists_zeroSet_opAdd]
    refine ⟨wStar.ofLp.2, ?_⟩
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨0, ?_, 0, rfl, add_zero 0⟩
    have hwStar_mem' : 0 ∈ primalDualMonotoneOp A B L wStar :=
      MonotoneOperator.mem_zeroSet_iff.mp hwStar_mem
    simpa only [WithLp.toLp_ofLp] using hwStar_mem'
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hwStar_lim ⊢
    intro f
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H K
    let fstCLM : WithLp 2 (H × K) →L[ℝ] H :=
      (ContinuousLinearMap.fst ℝ H K).comp e.toContinuousLinearMap
    simpa [fstCLM, e] using hwStar_lim (f.comp fstCLM)

/-- Corollary of `inertial_primal_dual_weak_convergence` assuming Assumption 2 (`IsParameterSeq`)
with $\beta > 0$. -/
theorem inertial_primal_dual_weak_convergence_of_isParameterSeq {L : H →L[ℝ] K}
    {A : H → Set H} {B : K → Set K} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B)
    (hzer : (MonotoneOperator.zeroSet (primalDualCompositeOp A B L 0)).Nonempty)
    {β ε τ σ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1)
    {ζ lam a : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam (fun _ ↦ τ))
    {x xHat px : ℕ → H} {μ μHat pμ : ℕ → K}
    (halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ) :
    (∃ wStar ∈ MonotoneOperator.zeroSet (primalDualMonotoneOp A B L),
      Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H × K)) (WithLp.toLp 2 (x n, μ n)))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × K)) wStar))) ∧
    (∃ xStar ∈ MonotoneOperator.zeroSet (primalDualCompositeOp A B L 0),
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar))) :=
  inertial_primal_dual_weak_convergence hA hB hzer hτ hσ hstep
    (hp.toBackwardParameterSeq hβ) halg

/-- Section 6.1 linearity recursion (`eq:recursion`, first identity):
$L \hat{x}_n = L x_n + a_n (L x_n - L x_{n-1})$. -/
theorem inertial_L_xHat_eq {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    {τ σ : ℝ} {ζ lam a : ℕ → ℝ} {x xHat px : ℕ → H} {μ μHat pμ : ℕ → K}
    (halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ) (n : ℕ) :
    L (xHat n) = L (x n) + a n • (L (x n) - L (x (n - 1))) := by
  rw [halg.xHat_eq n, map_add, map_smul, map_sub]

/-- Section 6.1 linearity recursion (`eq:recursion`, second identity):
$L^* \hat{\mu}_n = L^* \mu_n + a_n (L^* \mu_n - L^* \mu_{n-1})$. -/
theorem inertial_adjoint_μHat_eq {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    {τ σ : ℝ} {ζ lam a : ℕ → ℝ} {x xHat px : ℕ → H} {μ μHat pμ : ℕ → K}
    (halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ) (n : ℕ) :
    L.adjoint (μHat n) = L.adjoint (μ n) + a n • (L.adjoint (μ n) - L.adjoint (μ (n - 1))) := by
  rw [halg.μHat_eq n, map_add, map_smul, map_sub]

/-- Section 6.1 linearity recursion (`eq:recursion`, third identity):
$L x_{n+1} = L x_n + \lambda_n (L p_{x,n} - L \hat{x}_n)$. -/
theorem inertial_L_x_succ_eq {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    {τ σ : ℝ} {ζ lam a : ℕ → ℝ} {x xHat px : ℕ → H} {μ μHat pμ : ℕ → K}
    (halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ) (n : ℕ) :
    L (x (n + 1)) = L (x n) + lam n • (L (px n) - L (xHat n)) := by
  rw [halg.x_succ_eq n, map_add, map_smul, map_sub]

/-- Section 6.1 linearity recursion (`eq:recursion`, fourth identity):
$L^* \mu_{n+1} = L^* \mu_n + \lambda_n (L^* p_{\mu,n} - L^* \hat{\mu}_n)$. -/
theorem inertial_adjoint_μ_succ_eq {L : H →L[ℝ] K} {A : H → Set H} {B : K → Set K}
    {τ σ : ℝ} {ζ lam a : ℕ → ℝ} {x xHat px : ℕ → H} {μ μHat pμ : ℕ → K}
    (halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ) (n : ℕ) :
    L.adjoint (μ (n + 1)) =
      L.adjoint (μ n) + lam n • (L.adjoint (pμ n) - L.adjoint (μHat n)) := by
  rw [halg.μ_succ_eq n, map_add, map_smul, map_sub]

end InertialPrimalDual

section NontrivialWitnesses

private lemma resolvent_id_real {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun (id : ℝ → ℝ)) γ z =
      (1 / (1 + γ)) * z := by
  symm
  rw [MonotoneOperator.isMaximalMonotone_ofFun_id.eq_resolvent_iff_mem hγ,
    MonotoneOperator.mem_ofFun_iff]
  dsimp only [id_eq]
  rw [smul_eq_mul]
  field_simp [hγ.ne', (by linarith : 1 + γ ≠ 0)]
  ring

private lemma opInv_ofFun_id_real :
    MonotoneOperator.opInv (MonotoneOperator.ofFun (id : ℝ → ℝ)) =
      MonotoneOperator.ofFun (id : ℝ → ℝ) := by
  funext y
  ext x
  simp [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, eq_comm]

/-- Non-degenerate witness for Algorithm 2 (`alg:CondatVu_corrected`) and repaired Corollary 1:
with $H = K = \mathbb{R}$, $L = \mathrm{Id} \ne 0$, $A = \mathrm{Id}$, $B = \mathrm{Id}$,
$C = \mathrm{Id} \ne 0$, $\beta = 1$, $\tau = \sigma = 1/2$ ($\tilde{\beta} = 4/3$), nonzero initial
state $(x_0, \mu_0) = (1, 1)$, and genuinely nonzero deviations
$u_{x,1} = v_{x,1} = v_{\mu,1} = 1/10$, all hypotheses of repaired Corollary 1 hold and
$(x_n, \mu_n)$ converges weakly to a zero of $\mathcal{A} + \mathcal{C}$. -/
theorem exists_nontrivial_primalDualDevSeq_weak_convergence :
    ∃ (L : ℝ →L[ℝ] ℝ) (A : ℝ → Set ℝ) (B : ℝ → Set ℝ) (C : ℝ → ℝ)
      (β ε τ σ : ℝ) (ζ lam : ℕ → ℝ) (x μ xTilde xHat μHat px pμ ux vx vμ : ℕ → ℝ),
      L ≠ 0 ∧ C ≠ 0 ∧
      x 0 ≠ 0 ∧ μ 0 ≠ 0 ∧ ux 1 ≠ 0 ∧ vx 1 ≠ 0 ∧ vμ 1 ≠ 0 ∧
      MonotoneOperator.IsMaximalMonotone A ∧
      MonotoneOperator.IsMaximalMonotone B ∧
      0 < β ∧
      IsCocoercive (1 / β) C ∧
      (MonotoneOperator.zeroSet (primalDualCompositeOp A B L C)).Nonempty ∧
      0 < τ ∧ 0 < σ ∧ σ * τ * ‖L‖ ^ 2 < 1 ∧
      IsParameterSeq (β / (1 - τ * σ * ‖L‖ ^ 2)) ε ζ lam (fun _ ↦ τ) ∧
      IsPrimalDualDevSeq L A B C τ σ (β / (1 - τ * σ * ‖L‖ ^ 2)) ζ lam
        x μ xTilde xHat μHat px pμ ux vx vμ ∧
      (∃ xStar ∈ MonotoneOperator.zeroSet (primalDualCompositeOp A B L C),
        Tendsto (fun n ↦ toWeakSpace ℝ ℝ (x n)) atTop (𝓝 (toWeakSpace ℝ ℝ xStar))) := by
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun (id : ℝ → ℝ)
  let B : ℝ → Set ℝ := MonotoneOperator.ofFun (id : ℝ → ℝ)
  let C : ℝ → ℝ := id
  let β : ℝ := 1
  let ε : ℝ := 1 / 4
  let τ : ℝ := 1 / 2
  let σ : ℝ := 1 / 2
  let ζ : ℕ → ℝ := fun _ ↦ 3 / 4
  let lam : ℕ → ℝ := fun _ ↦ 1
  let ux : ℕ → ℝ := fun n ↦ if n = 1 then (1 / 10 : ℝ) else 0
  let vx : ℕ → ℝ := fun n ↦ if n = 1 then (1 / 10 : ℝ) else 0
  let vμ : ℕ → ℝ := fun n ↦ if n = 1 then (1 / 10 : ℝ) else 0
  let stepPair : ℕ → ℝ × ℝ → ℝ × ℝ := fun n q ↦
    let xtn := q.1 + ux n
    let xhn := q.1 + ((1 - lam n) * τ * (4 / 3 : ℝ) / (2 - lam n * τ * (4 / 3 : ℝ))) * ux n + vx n
    let μhn := q.2 + vμ n
    let pxn := MonotoneOperator.resolvent A τ (xhn - τ * L.adjoint μhn - τ * C xtn)
    let pμn := MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μhn + σ * L (2 * pxn - xhn))
    (q.1 + lam n * (pxn - xhn), q.2 + lam n * (pμn - μhn))
  let seq : ℕ → ℝ × ℝ := Nat.rec ((1 : ℝ), (1 : ℝ)) stepPair
  let x : ℕ → ℝ := fun n ↦ (seq n).1
  let μ : ℕ → ℝ := fun n ↦ (seq n).2
  let xTilde : ℕ → ℝ := fun n ↦ x n + ux n
  let xHat : ℕ → ℝ := fun n ↦
    x n + ((1 - lam n) * τ * (4 / 3 : ℝ) / (2 - lam n * τ * (4 / 3 : ℝ))) * ux n + vx n
  let μHat : ℕ → ℝ := fun n ↦ μ n + vμ n
  let px : ℕ → ℝ := fun n ↦
    MonotoneOperator.resolvent A τ (xHat n - τ * L.adjoint (μHat n) - τ * C (xTilde n))
  let pμ : ℕ → ℝ := fun n ↦
    MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μHat n + σ * L (2 * px n - xHat n))
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hB : MonotoneOperator.IsMaximalMonotone B := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hC : IsCocoercive (1 / β) C := by
    rw [isCocoercive_iff]
    intro a b
    dsimp only [β, C, id_eq]
    rw [real_inner_self_eq_norm_sq]
    norm_num
  have hzer : (MonotoneOperator.zeroSet (primalDualCompositeOp A B L C)).Nonempty := by
    refine ⟨0, 0, MonotoneOperator.mem_ofFun_iff.mpr rfl, 0,
      MonotoneOperator.mem_ofFun_iff.mpr rfl, by simp [L, C]⟩
  have hβ_tilde : β / (1 - τ * σ * ‖L‖ ^ 2) = 4 / 3 := by
    dsimp only [β, τ, σ, L]
    norm_num
  have hp : IsParameterSeq (β / (1 - τ * σ * ‖L‖ ^ 2)) ε ζ lam (fun _ ↦ τ) := by
    rw [hβ_tilde]
    have hmin : ε < min 1 (4 / (3 + (4 / 3 : ℝ))) := by
      dsimp only [ε]
      norm_num
    refine ⟨by norm_num [ε], hmin, fun _ ↦ by norm_num [ζ], fun _ ↦ by norm_num [ζ, ε],
      fun _ ↦ by norm_num [τ, ε], fun _ ↦ by norm_num [τ, ε],
      fun _ ↦ by norm_num [lam, ε], fun _ ↦ by norm_num [lam, τ, ε]⟩
  have hpx0 : px 0 = 0 := by
    dsimp only [px, xHat, μHat, xTilde, x, μ, seq, ux, vx, vμ, lam, τ, L, C, A, id_eq]
    rw [resolvent_id_real (by norm_num)]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    norm_num
  have hpμ0 : pμ 0 = 1 / 3 := by
    dsimp only [pμ]
    rw [opInv_ofFun_id_real, resolvent_id_real (by norm_num [σ]), hpx0]
    dsimp only [μHat, xHat, x, μ, seq, ux, vx, vμ, lam, τ, σ, L]
    norm_num
  have hnorm_pair : ∀ a b : ℝ,
      MonotoneOperator.metricNorm (primalDualMetric L τ σ) (WithLp.toLp 2 (a, b)) ^ 2 =
        a ^ 2 - a * b + b ^ 2 := by
    intro a b
    rw [metricNorm_primalDualMetric_sq L (by norm_num [τ]) (by norm_num [σ])
        (by norm_num [σ, τ, L]),
      primalDualMetric_apply L (by norm_num [τ]) σ, WithLp.prod_inner_apply]
    dsimp only [L, τ, σ]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  have halg : IsPrimalDualDevSeq L A B C τ σ (β / (1 - τ * σ * ‖L‖ ^ 2)) ζ lam
      x μ xTilde xHat μHat px pμ ux vx vμ := by
    rw [hβ_tilde]
    refine ⟨by simp [ux], by simp [vx], by simp [vμ], fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦ rfl, fun n ↦ rfl, fun n ↦ ?_⟩
    cases n with
    | zero =>
      have hux1 : ux 1 = 1 / 10 := by simp [ux]
      have hvx1 : vx 1 = 1 / 10 := by simp [vx]
      have hvμ1 : vμ 1 = 1 / 10 := by simp [vμ]
      have hux0 : ux 0 = 0 := by simp [ux]
      have hvx0 : vx 0 = 0 := by simp [vx]
      have hvμ0 : vμ 0 = 0 := by simp [vμ]
      have hx0 : x 0 = 1 := rfl
      have hμ0 : μ 0 = 1 := rfl
      have hsub :
          WithLp.toLp 2 (px 0, pμ 0) - WithLp.toLp 2 (x 0, μ 0) +
            (lam 0 * τ * (4 / 3 : ℝ) / (2 - lam 0 * τ * (4 / 3 : ℝ))) •
              WithLp.toLp 2 (ux 0, (0 : ℝ)) -
            (2 * (1 - lam 0) / (4 - 2 * lam 0 - τ * (4 / 3 : ℝ))) •
              WithLp.toLp 2 (vx 0, vμ 0) =
          WithLp.toLp 2 (px 0 - x 0, pμ 0 - μ 0) := by
        apply withLp_prod_ext <;> simp [hux0, hvx0, hvμ0]
      rw [hsub, hnorm_pair, hnorm_pair]
      simp only [hux1, hvx1, hvμ1, hpx0, hpμ0, hx0, hμ0, lam, τ, ζ]
      norm_num
    | succ k =>
      have hux_s : ux (k + 2) = 0 := by simp [ux]
      have hvx_s : vx (k + 2) = 0 := by simp [vx]
      have hvμ_s : vμ (k + 2) = 0 := by simp [vμ]
      rw [hux_s, hvx_s, hvμ_s, hnorm_pair]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero,
        zero_mul, lam, τ, ζ]
      norm_num
      exact sq_nonneg _
  have hL_ne : L ≠ 0 := by
    intro h
    have : L 1 = 0 := by simp [h]
    simp [L] at this
  have hC_ne : C ≠ 0 := by
    intro h
    have : C 1 = 0 := by simp [h]
    simp [C] at this
  obtain ⟨-, hconv⟩ :=
    cor_primal_dual_split_repaired hA hB (by norm_num [β]) hC hzer
      (by norm_num [τ]) (by norm_num [σ]) (by norm_num [σ, τ, L]) hp halg
  exact ⟨L, A, B, C, β, ε, τ, σ, ζ, lam, x, μ, xTilde, xHat, μHat, px, pμ, ux, vx, vμ,
    hL_ne, hC_ne, by simp [x, seq], by simp [μ, seq], by simp [ux], by simp [vx], by simp [vμ],
    hA, hB, by norm_num [β], hC, hzer, by norm_num [τ], by norm_num [σ],
    by norm_num [σ, τ, L], hp, halg, hconv⟩

/-- Non-degenerate witness for Algorithm 4 (`alg:inertial_pd`, Section 6): with
$H = K = \mathbb{R}$, $L = \mathrm{Id} \ne 0$, $A = \mathrm{Id}$, $B = \mathrm{Id}$,
$\tau = \sigma = 1/2$, nonzero initial point $(x_0, \mu_0) = (1, 1)$, and nonzero inertial
parameter $a_1 = 1/10 \ne 0$, all hypotheses of `inertial_primal_dual_weak_convergence` hold and
$(x_n, \mu_n)$ converges weakly to a zero of $\mathcal{A}$. -/
theorem exists_nontrivial_inertialPrimalDualSeq_weak_convergence :
    ∃ (L : ℝ →L[ℝ] ℝ) (A : ℝ → Set ℝ) (B : ℝ → Set ℝ)
      (ε τ σ : ℝ) (ζ lam a : ℕ → ℝ) (x μ xHat μHat px pμ : ℕ → ℝ),
      L ≠ 0 ∧ x 0 ≠ 0 ∧ μ 0 ≠ 0 ∧ a 1 ≠ 0 ∧
      MonotoneOperator.IsMaximalMonotone A ∧
      MonotoneOperator.IsMaximalMonotone B ∧
      (MonotoneOperator.zeroSet (primalDualCompositeOp A B L 0)).Nonempty ∧
      0 < τ ∧ 0 < σ ∧ σ * τ * ‖L‖ ^ 2 < 1 ∧
      IsBackwardParameterSeq ε ζ lam (fun _ ↦ τ) ∧
      IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ ∧
      (∃ wStar ∈ MonotoneOperator.zeroSet (primalDualMonotoneOp A B L),
        Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (ℝ × ℝ)) (WithLp.toLp 2 (x n, μ n)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (ℝ × ℝ)) wStar))) := by
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun (id : ℝ → ℝ)
  let B : ℝ → Set ℝ := MonotoneOperator.ofFun (id : ℝ → ℝ)
  let ε : ℝ := 1 / 4
  let τ : ℝ := 1 / 2
  let σ : ℝ := 1 / 2
  let ζ : ℕ → ℝ := fun _ ↦ 3 / 4
  let lam : ℕ → ℝ := fun _ ↦ 1
  let a : ℕ → ℝ := fun n ↦ if n = 1 then (1 / 10 : ℝ) else 0
  let stepState : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun n st ↦
    let curr := st.1
    let prev := st.2
    let xhn := curr.1 + a n * (curr.1 - prev.1)
    let μhn := curr.2 + a n * (curr.2 - prev.2)
    let pxn := MonotoneOperator.resolvent A τ (xhn - τ * L.adjoint μhn)
    let pμn := MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μhn + σ * L (2 * pxn - xhn))
    ((curr.1 + lam n * (pxn - xhn), curr.2 + lam n * (pμn - μhn)), curr)
  let state : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := Nat.rec (((1 : ℝ), (1 : ℝ)), ((1 : ℝ), (1 : ℝ))) stepState
  let x : ℕ → ℝ := fun n ↦ (state n).1.1
  let μ : ℕ → ℝ := fun n ↦ (state n).1.2
  let xHat : ℕ → ℝ := fun n ↦ x n + a n * (x n - x (n - 1))
  let μHat : ℕ → ℝ := fun n ↦ μ n + a n * (μ n - μ (n - 1))
  let px : ℕ → ℝ := fun n ↦ MonotoneOperator.resolvent A τ (xHat n - τ * L.adjoint (μHat n))
  let pμ : ℕ → ℝ := fun n ↦
    MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
      (μHat n + σ * L (2 * px n - xHat n))
  have hprev : ∀ n : ℕ, (state n).2 = (x (n - 1), μ (n - 1)) := by
    intro n
    cases n with
    | zero => rfl
    | succ k => rfl
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hB : MonotoneOperator.IsMaximalMonotone B := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hzer : (MonotoneOperator.zeroSet (primalDualCompositeOp A B L 0)).Nonempty := by
    refine ⟨0, 0, MonotoneOperator.mem_ofFun_iff.mpr rfl, 0,
      MonotoneOperator.mem_ofFun_iff.mpr rfl, by simp [L]⟩
  have hp : IsBackwardParameterSeq ε ζ lam (fun _ ↦ τ) := by
    refine ⟨by norm_num [ε], by norm_num [ε], fun _ ↦ by norm_num [ζ],
      fun _ ↦ by norm_num [ζ, ε], fun _ ↦ by norm_num [τ, ε],
      fun _ ↦ by norm_num [lam, ε], fun _ ↦ by norm_num [lam, ε]⟩
  have hpx0 : px 0 = 1 / 3 := by
    dsimp only [px, xHat, μHat, x, μ, state, a, τ, L, A, id_eq]
    rw [resolvent_id_real (by norm_num)]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    norm_num
  have hpμ0 : pμ 0 = 5 / 9 := by
    dsimp only [pμ]
    rw [opInv_ofFun_id_real, resolvent_id_real (by norm_num [σ]), hpx0]
    dsimp only [μHat, xHat, x, μ, state, a, τ, σ, L]
    norm_num
  have hnorm_pair : ∀ u v : ℝ,
      MonotoneOperator.metricNorm (primalDualMetric L τ σ) (WithLp.toLp 2 (u, v)) ^ 2 =
        u ^ 2 - u * v + v ^ 2 := by
    intro u v
    rw [metricNorm_primalDualMetric_sq L (by norm_num [τ]) (by norm_num [σ])
        (by norm_num [σ, τ, L]),
      primalDualMetric_apply L (by norm_num [τ]) σ, WithLp.prod_inner_apply]
    dsimp only [L, τ, σ]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  have halg : IsInertialPrimalDualSeq L A B τ σ ζ lam a x μ xHat μHat px pμ := by
    refine ⟨by simp [a], fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · have h1 : x (n + 1) = (stepState n (state n)).1.1 := rfl
      rw [h1]
      dsimp only [stepState]
      rw [hprev n]
      rfl
    · have h1 : μ (n + 1) = (stepState n (state n)).1.2 := rfl
      rw [h1]
      dsimp only [stepState]
      rw [hprev n]
      rfl
    · cases n with
      | zero =>
        have ha1 : a 1 = 1 / 10 := by simp [a]
        have ha0 : a 0 = 0 := by simp [a]
        have hx0 : x 0 = 1 := rfl
        have hμ0 : μ 0 = 1 := rfl
        have hx1 : x 1 = 1 / 3 := by
          change x 0 + lam 0 * (px 0 - xHat 0) = 1 / 3
          rw [hx0, hpx0]
          dsimp only [xHat, x, state, a, lam]
          norm_num
        have hμ1 : μ 1 = 5 / 9 := by
          change μ 0 + lam 0 * (pμ 0 - μHat 0) = 5 / 9
          rw [hμ0, hpμ0]
          dsimp only [μHat, μ, state, a, lam]
          norm_num
        have hrhs_vec :
            WithLp.toLp 2 (px 0 - x 0, pμ 0 - μ 0) +
              (((lam 0 - 1) / (2 - lam 0)) * a 0) •
                WithLp.toLp 2 (x 0 - x (0 - 1), μ 0 - μ (0 - 1)) =
            WithLp.toLp 2 (px 0 - x 0, pμ 0 - μ 0) := by
          apply withLp_prod_ext <;> simp [ha0]
        rw [hrhs_vec, hnorm_pair, hnorm_pair]
        simp only [ha1, hx1, hμ1, hx0, hμ0, hpx0, hpμ0, lam, ζ]
        norm_num
      | succ k =>
        have ha_s : a (k + 2) = 0 := by simp [a]
        rw [ha_s]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, lam, ζ]
        norm_num
        exact sq_nonneg _
  have hL_ne : L ≠ 0 := by
    intro h
    have : L 1 = 0 := by simp [h]
    simp [L] at this
  obtain ⟨hconv_w, -⟩ :=
    inertial_primal_dual_weak_convergence hA hB hzer
      (hτ := by norm_num [τ]) (hσ := by norm_num [σ]) (by norm_num [σ, τ, L]) hp halg
  exact ⟨L, A, B, ε, τ, σ, ζ, lam, a, x, μ, xHat, μHat, px, pμ,
    hL_ne, by simp [x, state], by simp [μ, state], by simp [a],
    hA, hB, hzer, by norm_num [τ], by norm_num [σ], by norm_num [σ, τ, L], hp, halg, hconv_w⟩

end NontrivialWitnesses

end Papers.arxiv_2112_00776
