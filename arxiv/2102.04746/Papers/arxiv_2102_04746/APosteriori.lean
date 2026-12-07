module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_04746.APosterioriEstimators

/-!
# Abstract A Posteriori Energy-Error Bounds via Equilibrated Fluxes

Formalizes the six-term residual decomposition, local orthogonality–Poincaré estimate, and abstract
guaranteed a posteriori energy-error upper bounds of Section 4.2 (Theorem 4.3) of Mats K. Brun,
Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth, *Modeling the process of speciation
using a multi-scale framework including error estimates* (`arXiv:2102.04746v2`), under standard
Lean axioms. Estimator definitions live in `Papers/arxiv-2102.04746/APosterioriEstimators.lean`,
and counterexamples to the literal Section 4.2 scaling and previous-step mismatch live in
`Papers/arxiv-2102.04746/APosterioriErrata.lean`.

## Main declarations

- `resTerm1`–`resTerm6`, `residualFunctional_eq_sum_six_terms`: six-term residual decomposition
  (`\label{resid_op_detailed}`, `M140522R.tex` lines 497–506).
- `abs_setIntegral_mul_value_le_oscWeight_mul_localEnergyNorm`: elementwise orthogonality–Poincaré
  estimate on general convex meshes `ConvexMesh`.
- `energyDualNorm_residualFunctional_le`, `energyDualNorm_residualFunctional_le_ortho`: energy
  dual-norm upper bounds on $\mathcal{R}^k(s_h^k)$ (`\label{res_estim1}`, `\label{res_estim2}`,
  `M140522R.tex` lines 508–522).
- `energy_error_bound_exact_prev`, `energy_error_bound_exact_prev_ortho`, `energy_error_bound`,
  `energy_error_bound_sq`: guaranteed a posteriori energy-error upper bounds on general convex
  meshes (`\label{first_estimate}`, `M140522R.tex` lines 469–552).

## Source correspondence

- Section 4.2 (`\label{resid_op_detailed}`, `\label{res_estim1}`, `\label{res_estim2}`,
  `\label{first_estimate}`, `M140522R.tex` lines 469–552): `resTerm1`–`resTerm6`,
  `residualFunctional_eq_sum_six_terms`, `energyDualNorm_residualFunctional_le`,
  `energyDualNorm_residualFunctional_le_ortho`, `energy_error_bound_exact_prev`,
  `energy_error_bound`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient ContDiff

variable {d : ℕ} {Ω : Opens (Euc d)} {ι : Type*} [Fintype ι]

/-! ### 1. Six-term residual decomposition (`\label{resid_op_detailed}`) -/
/-- First residual term $T_1^k$: interior residual tested against $v \in H_0^1(\Omega)$. -/
def resTerm1 (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) (u_prev s_curr : H01 d Ω)
    (divσ_h : L2Scalar d Ω) (v : H01 d Ω) : ℝ :=
  ∫ x, cellResidualIntegrand c approx u_prev s_curr divσ_h x * h01ValueL v x ∂(domainMeasure Ω)
/-- Second residual term $T_2^k$: $-\tau_k (g_h^k \nabla s_h^k + \boldsymbol{\sigma}_h^k,
\nabla v)$. -/
def resTerm2 (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) (s_curr : H01 d Ω)
    (σ_h : L2Vec d Ω) (v : H01 d Ω) : ℝ :=
  -c.τ * ∫ x, ⟪matVec (approx.g_h x) (h01GradL s_curr x) + σ_h x, h01GradL v x⟫_ℝ
    ∂(domainMeasure Ω)
/-- Third residual term $T_3^k$: $\tau_k ((r^k - r_h^k) s_h^k, v)$. -/
def resTerm3 (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) (s_curr v : H01 d Ω) : ℝ :=
  c.τ * ∫ x, (c.r x - approx.r_h x) * h01ValueL s_curr x * h01ValueL v x ∂(domainMeasure Ω)
/-- Fourth residual term $T_4^k$: $\tau_k \{(\Phi_h^k(s_h^k) s_h^k, v) -
\langle \Phi^k(s_h^k) s_h^k, v \rangle_k\}$. -/
def resTerm4 (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    (s_curr v : H01 d Ω) : ℝ :=
  c.τ * (l2Functional (approx.Φ_h s_curr s_curr) v - a.Φ s_curr s_curr v)
/-- Fifth residual term $T_5^k$: $\tau_k ((g_h^k - g^k) \nabla s_h^k, \nabla v)$. -/
def resTerm5 (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) (s_curr v : H01 d Ω) : ℝ :=
  c.τ * ∫ x, ⟪matVec (approx.g_h x - c.g x) (h01GradL s_curr x), h01GradL v x⟫_ℝ
    ∂(domainMeasure Ω)
/-- Sixth residual term $T_6^k$: $\tau_k \{\langle f^k, v \rangle_k - (f_h^k, v)\}$. -/
def resTerm6 (c : StepCoeff d Ω) (approx : DiscreteStepApprox d Ω) (v : H01 d Ω) : ℝ :=
  c.τ * (c.f v - l2Functional approx.f_h v)

private lemma int_add_smul {μ : Measure (Euc d)} (b : ℝ) {f g : Euc d → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, f x ∂μ + b * ∫ x, g x ∂μ = ∫ x, (f x + b * g x) ∂μ := by
  have hbg : Integrable (fun x => b * g x) μ := hg.const_mul b
  rw [← integral_const_mul b g, ← integral_add hf hbg]

private lemma eq_of_six_term_integrals {μ : Measure (Euc d)}
    {g₁ g₂ g₃ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : Euc d → ℝ} (τ A B : ℝ)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) (hg₃ : Integrable g₃ μ)
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (hf₃ : Integrable f₃ μ)
    (hf₄ : Integrable f₄ μ) (hf₅ : Integrable f₅ μ) (hf₆ : Integrable f₆ μ)
    (hf₇ : Integrable f₇ μ) (hf₈ : Integrable f₈ μ)
    (h₇₈ : ∫ x, f₇ x ∂μ + ∫ x, f₈ x ∂μ = 0)
    (hpt : ∀ x, ((g₁ x + (-1) * g₂ x) + (-τ) * g₃ x) =
      (((((((f₁ x + (-τ) * f₂ x) + τ * f₃ x) + τ * f₄ x) + τ * f₅ x) + (-τ) * f₆ x) +
        τ * f₇ x) + τ * f₈ x)) :
    (τ * A + ∫ x, g₁ x ∂μ) - (∫ x, g₂ x ∂μ + τ * ∫ x, g₃ x ∂μ) - τ * B =
      ∫ x, f₁ x ∂μ + (-τ * ∫ x, f₂ x ∂μ) + τ * ∫ x, f₃ x ∂μ +
        τ * (∫ x, f₄ x ∂μ - B) + τ * ∫ x, f₅ x ∂μ + τ * (A - ∫ x, f₆ x ∂μ) := by
  have j₂ : Integrable (fun x => g₁ x + (-1) * g₂ x) μ := hg₁.add (hg₂.const_mul (-1))
  have hL : ∫ x, g₁ x ∂μ + (-1) * ∫ x, g₂ x ∂μ + (-τ) * ∫ x, g₃ x ∂μ =
      ∫ x, ((g₁ x + (-1) * g₂ x) + (-τ) * g₃ x) ∂μ := by
    rw [int_add_smul (-1) hg₁ hg₂, int_add_smul (-τ) j₂ hg₃]
  have i₂ : Integrable (fun x => f₁ x + (-τ) * f₂ x) μ := hf₁.add (hf₂.const_mul (-τ))
  have i₃ : Integrable (fun x => (f₁ x + (-τ) * f₂ x) + τ * f₃ x) μ := i₂.add (hf₃.const_mul τ)
  have i₄ : Integrable (fun x => ((f₁ x + (-τ) * f₂ x) + τ * f₃ x) + τ * f₄ x) μ :=
    i₃.add (hf₄.const_mul τ)
  have i₅ : Integrable (fun x => (((f₁ x + (-τ) * f₂ x) + τ * f₃ x) + τ * f₄ x) + τ * f₅ x) μ :=
    i₄.add (hf₅.const_mul τ)
  have i₆ : Integrable (fun x => ((((f₁ x + (-τ) * f₂ x) + τ * f₃ x) + τ * f₄ x) + τ * f₅ x) +
      (-τ) * f₆ x) μ := i₅.add (hf₆.const_mul (-τ))
  have i₇ : Integrable (fun x => (((((f₁ x + (-τ) * f₂ x) + τ * f₃ x) + τ * f₄ x) + τ * f₅ x) +
      (-τ) * f₆ x) + τ * f₇ x) μ := i₆.add (hf₇.const_mul τ)
  have hR : ∫ x, f₁ x ∂μ + (-τ) * ∫ x, f₂ x ∂μ + τ * ∫ x, f₃ x ∂μ + τ * ∫ x, f₄ x ∂μ +
        τ * ∫ x, f₅ x ∂μ + (-τ) * ∫ x, f₆ x ∂μ + τ * ∫ x, f₇ x ∂μ + τ * ∫ x, f₈ x ∂μ =
      ∫ x, (((((((f₁ x + (-τ) * f₂ x) + τ * f₃ x) + τ * f₄ x) + τ * f₅ x) + (-τ) * f₆ x) +
        τ * f₇ x) + τ * f₈ x) ∂μ := by
    rw [int_add_smul (-τ) hf₁ hf₂, int_add_smul τ i₂ hf₃, int_add_smul τ i₃ hf₄,
      int_add_smul τ i₄ hf₅, int_add_smul (-τ) i₅ hf₆, int_add_smul τ i₆ hf₇, int_add_smul τ i₇ hf₈]
  have heq := hL.trans ((integral_congr_ae (Eventually.of_forall hpt)).trans hR.symm)
  linarith [congrArg (τ * ·) h₇₈]

/-- **Six-term decomposition of the step-$k$ residual operator** for any
$\boldsymbol{\sigma}_h^k \in \mathbf{H}(\mathrm{div}, \Omega)$. -/
theorem residualFunctional_eq_sum_six_terms (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) (u_prev s_curr : H01 d Ω) (σ_h : HDiv d Ω)
    (v : H01 d Ω) :
    residualFunctional c a u_prev s_curr v =
      resTerm1 c approx u_prev s_curr (SobolevDiv.HDiv.div σ_h) v +
        resTerm2 c approx s_curr (SobolevDiv.HDiv.field σ_h) v +
        resTerm3 c approx s_curr v + resTerm4 c a approx s_curr v +
        resTerm5 c approx s_curr v + resTerm6 c approx v := by
  let σF : L2Vec d Ω := SobolevDiv.HDiv.field σ_h
  let divσ : L2Scalar d Ω := SobolevDiv.HDiv.div σ_h
  have hv := Lp.memLp (h01ValueL v); have hgv := Lp.memLp (h01GradL v)
  have hg₁ : Integrable (fun x => h01ValueL u_prev x * h01ValueL v x) (domainMeasure Ω) :=
    (Lp.memLp (h01ValueL u_prev)).integrable_mul hv
  have hg₂_raw : Integrable (fun x =>
      ((1 - c.τ * (DiscreteStepApprox.ofExactLinear c 0).r_h x) * h01ValueL s_curr x) *
        h01ValueL v x) (domainMeasure Ω) :=
    (memLp_reaction_approx c (DiscreteStepApprox.ofExactLinear c 0) s_curr).integrable_mul hv
  have hg₂ : Integrable (fun x => (1 - c.τ * c.r x) * (h01ValueL s_curr x * h01ValueL v x))
      (domainMeasure Ω) := hg₂_raw.congr (Eventually.of_forall fun _ => by
        dsimp only; rw [DiscreteStepApprox.ofExactLinear_r_h, mul_assoc])
  have hg₃ := integrable_inner_of_memLp
    (memLp_matVec_of_bound c.g_measurable (fun _ hx ζ => c.norm_matVec_g_le hx ζ)
      (h01GradL s_curr)) hgv
  have hf₁ : Integrable (fun x =>
      cellResidualIntegrand c approx u_prev s_curr divσ x * h01ValueL v x) (domainMeasure Ω) :=
    (memLp_cellResidualIntegrand c approx u_prev s_curr divσ).integrable_mul hv
  have hF₂ : MemLp (fun x => matVec (approx.g_h x) (h01GradL s_curr x) + σF x) 2
      (domainMeasure Ω) := (memLp_matVec_of_bound approx.g_h_measurable approx.g_h_bound
    (h01GradL s_curr)).add (Lp.memLp σF)
  have hf₂ := integrable_inner_of_memLp hF₂ hgv
  have hf₃ : Integrable (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x * h01ValueL v x)
      (domainMeasure Ω) := (memLp_r_diff_mul c approx s_curr).integrable_mul hv
  have hf₄ : Integrable (fun x => approx.Φ_h s_curr s_curr x * h01ValueL v x) (domainMeasure Ω) :=
    (Lp.memLp (approx.Φ_h s_curr s_curr)).integrable_mul hv
  have hf₅ := integrable_inner_of_memLp (memLp_matVec_diff c approx (h01GradL s_curr)) hgv
  have hf₆ : Integrable (fun x => approx.f_h x * h01ValueL v x) (domainMeasure Ω) :=
    (Lp.memLp approx.f_h).integrable_mul hv
  have hf₇ := integrable_inner_of_memLp (Lp.memLp σF) hgv
  have hf₈ : Integrable (fun x => divσ x * h01ValueL v x) (domainMeasure Ω) :=
    (Lp.memLp divσ).integrable_mul hv
  have hLHS : residualFunctional c a u_prev s_curr v =
      (c.τ * c.f v + ∫ x, h01ValueL u_prev x * h01ValueL v x ∂(domainMeasure Ω)) -
        (∫ x, (1 - c.τ * c.r x) * (h01ValueL s_curr x * h01ValueL v x) ∂(domainMeasure Ω) +
          c.τ * ∫ x, ⟪matVec (c.g x) (h01GradL s_curr x), h01GradL v x⟫_ℝ ∂(domainMeasure Ω)) -
        c.τ * a.Φ s_curr s_curr v :=
    (residualFunctional_apply c a u_prev s_curr v).trans
      (congrArg₂ Sub.sub (congrArg₂ Sub.sub
        ((rhsFunctional_apply c u_prev v).trans
          (congrArg (c.τ * c.f v + ·)
            ((l2Functional_apply (h01ValueL u_prev) v).symm.trans
              (l2Functional_integral (h01ValueL u_prev) v))))
        (energyInner_def c s_curr v)) rfl)
  have hT4 : resTerm4 c a approx s_curr v = c.τ * (∫ x, approx.Φ_h s_curr s_curr x * h01ValueL v x
      ∂(domainMeasure Ω) - a.Φ s_curr s_curr v) :=
    congrArg (fun z => c.τ * (z - a.Φ s_curr s_curr v))
      (l2Functional_integral (approx.Φ_h s_curr s_curr) v)
  have hT6 : resTerm6 c approx v = c.τ * (c.f v - ∫ x, approx.f_h x * h01ValueL v x
      ∂(domainMeasure Ω)) :=
    congrArg (fun z => c.τ * (c.f v - z)) (l2Functional_integral approx.f_h v)
  exact hLHS.trans ((eq_of_six_term_integrals c.τ (c.f v) (a.Φ s_curr s_curr v)
    hg₁ hg₂ hg₃ hf₁ hf₂ hf₃ hf₄ hf₅ hf₆ hf₇ hf₈
    (hDiv_integral_inner_grad_add_mul_value_eq_zero σ_h v) fun x => by
      have ha : ⟪matVec (approx.g_h x) (h01GradL s_curr x) + σF x, h01GradL v x⟫_ℝ =
          ⟪matVec (approx.g_h x) (h01GradL s_curr x), h01GradL v x⟫_ℝ +
          ⟪σF x, h01GradL v x⟫_ℝ :=
        inner_add_left _ _ _
      have hb : ⟪matVec (approx.g_h x - c.g x) (h01GradL s_curr x), h01GradL v x⟫_ℝ =
          ⟪matVec (approx.g_h x) (h01GradL s_curr x), h01GradL v x⟫_ℝ -
          ⟪matVec (c.g x) (h01GradL s_curr x), h01GradL v x⟫_ℝ :=
        (congrArg (⟪·, h01GradL v x⟫_ℝ) (matVec_sub_left _ _ _)).trans (inner_sub_left _ _ _)
      have hc := cellResidualIntegrand_apply c approx u_prev s_curr divσ x
      linear_combination -(h01ValueL v x) * hc + c.τ * ha - c.τ * hb).trans
    (congrArg₂ Add.add (congrArg₂ Add.add (congrArg₂ Add.add rfl hT4.symm) rfl) hT6.symm))

/-! ### 2. Local orthogonality–Poincaré estimate and global energy-error bounds -/
/-- **Elementwise orthogonality–Poincaré bound**: any $f \in L^2(K)$ with $\int_K f = 0$ satisfies
$|\int_K f v| \le \omega_K^k \|f\|_K \vertiii{v}_{K, k}$ for every $v \in H_0^1(\Omega)$. -/
theorem abs_setIntegral_mul_value_le_oscWeight_mul_localEnergyNorm (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (K : ι) {f : Euc d → ℝ}
    (hf : MemLp f 2 (volume.restrict (mesh.cell K : Set (Euc d))))
    (horth : ∫ x in (mesh.cell K : Set (Euc d)), f x ∂volume = 0) (v : H01 d Ω) :
    |∫ x in (mesh.cell K : Set (Euc d)), f x * h01ValueL v x ∂volume| ≤
      oscWeight mesh c K * cellL2Norm (mesh.cell K) f * localEnergyNorm mesh c K v := by
  set Q : Set (Euc d) := (mesh.cell K : Set (Euc d))
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (mesh.volume_cell_ne_top K).lt_top⟩
  have hv : MemLp (h01ValueL v) 2 (volume.restrict Q) :=
    (Lp.memLp (h01ValueL v)).mono_measure (restrict_cell_le mesh K)
  have h1 := (abs_setIntegral_mul_le_cellL2Norm hf hv).trans
    ((mul_le_mul_of_nonneg_left (cellL2Norm_le_inv_sqrt_γ_mul_localEnergyNorm mesh c K v)
      (cellL2Norm_nonneg Q f)).trans_eq
      (by ring : _ = (1 / Real.sqrt c.γ) * (cellL2Norm Q f * localEnergyNorm mesh c K v)))
  let vK : ℝ := ⨍ y in Q, h01ValueL v y ∂volume
  have hmul : Integrable (fun x => f x * h01ValueL v x) (volume.restrict Q) := hf.integrable_mul hv
  have hshift : ∫ x in Q, f x * h01ValueL v x ∂volume =
      ∫ x in Q, f x * (h01ValueL v x - vK) ∂volume := by
    rw [show (fun x => f x * (h01ValueL v x - vK)) = fun x => f x * h01ValueL v x - f x * vK from
      funext fun _ => mul_sub _ _ _, integral_sub hmul ((hf.integrable one_le_two).mul_const vK),
      integral_mul_const, horth, zero_mul, sub_zero]
  have h2 : |∫ x in Q, f x * h01ValueL v x ∂volume| ≤
      ((1 / Real.sqrt (c.τ * c.G)) * (mesh.elemDiam K / Real.pi)) *
        (cellL2Norm Q f * localEnergyNorm mesh c K v) := by
    rw [hshift]
    exact (abs_setIntegral_mul_le_cellL2Norm hf (hv.sub (memLp_const vK))).trans
      ((mul_le_mul_of_nonneg_left ((cellL2Norm_sub_setAverage_le_elemDiam_div_pi mesh K v).trans
        (mul_le_mul_of_nonneg_left (cellVecL2Norm_grad_le_inv_sqrt_τG_mul_localEnergyNorm mesh c K
          v) (div_nonneg (mesh.elemDiam_nonneg K) Real.pi_pos.le)))
        (cellL2Norm_nonneg Q f)).trans_eq (by ring))
  rw [mul_assoc, oscWeight_def, min_mul_of_nonneg _ _
    (mul_nonneg (cellL2Norm_nonneg Q f) (localEnergyNorm_nonneg mesh c K v))]
  exact le_min h1 h2

private lemma tau_div_sqrt_tau_G_eq (c : StepCoeff d Ω) :
    c.τ * (1 / Real.sqrt (c.τ * c.G)) = Real.sqrt c.τ * (1 / Real.sqrt c.G) := by
  have hτ : 0 < Real.sqrt c.τ := Real.sqrt_pos.mpr c.τ_pos
  have hG : 0 < Real.sqrt c.G := Real.sqrt_pos.mpr c.G_pos
  calc c.τ * (1 / Real.sqrt (c.τ * c.G))
      = Real.sqrt c.τ ^ 2 * (1 / (Real.sqrt c.τ * Real.sqrt c.G)) := by
          rw [Real.sq_sqrt c.τ_pos.le, Real.sqrt_mul c.τ_pos.le]
    _ = Real.sqrt c.τ * (1 / Real.sqrt c.G) := by field_simp [hτ.ne', hG.ne']

private lemma sum_mul_localEnergyNorm_le (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (η : ι → ℝ)
    (v : H01 d Ω) :
    ∑ K : ι, η K * localEnergyNorm mesh c K v ≤ Real.sqrt (∑ K : ι, η K ^ 2) * energyNorm c v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ η (fun K => localEnergyNorm mesh c K v)
  rw [sum_localEnergyNorm_sq_eq_energyNorm_sq mesh c v] at hcs
  exact ((le_abs_self _).trans_eq (Real.sqrt_sq_eq_abs _).symm).trans
    ((Real.sqrt_le_sqrt hcs).trans_eq (by
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sqrt_sq (energyNorm_nonneg c v)]))

private lemma tau_abs_integral_inner_grad_le (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    {F : Euc d → Euc d} (hF : MemLp F 2 (domainMeasure Ω)) (v : H01 d Ω) :
    c.τ * |∫ x, ⟪F x, h01GradL v x⟫_ℝ ∂(domainMeasure Ω)| ≤
      ∑ K : ι, (Real.sqrt c.τ * (1 / Real.sqrt c.G) * cellVecL2Norm (mesh.cell K) F) *
        localEnergyNorm mesh c K v := by
  rw [mesh.integral_eq_sum_cells (integrable_inner_of_memLp hF (Lp.memLp (h01GradL v)))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) c.τ_pos.le).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun K _ => ?_
  have hmeas := restrict_cell_le mesh K
  have hcs := abs_setIntegral_inner_le_cellVecL2Norm (hF.mono_measure hmeas)
    ((Lp.memLp (h01GradL v)).mono_measure hmeas)
  exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left
    (cellVecL2Norm_grad_le_inv_sqrt_τG_mul_localEnergyNorm mesh c K v)
    (cellVecL2Norm_nonneg _ _))) c.τ_pos.le).trans_eq (by rw [← tau_div_sqrt_tau_G_eq c]; ring)

private lemma energyDualNorm_residualFunctional_le_of_term3 (mesh : ConvexMesh d Ω ι)
    (c : StepCoeff d Ω) (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω)
    {u_prev s_curr : H01 d Ω} {σ_h : HDiv d Ω}
    (heq : IsEquilibratedFlux mesh c approx u_prev s_curr σ_h) (η₃ : ι → ℝ)
    (h3 : ∀ v, resTerm3 c approx s_curr v ≤ ∑ K : ι, η₃ K * localEnergyNorm mesh c K v) :
    energyDualNorm c (residualFunctional c a u_prev s_curr) ≤
      Real.sqrt (∑ K : ι, (etaR mesh c approx u_prev s_curr (SobolevDiv.HDiv.div σ_h) K + η₃ K +
        etaDF mesh c approx s_curr (SobolevDiv.HDiv.field σ_h) K +
        etaG mesh c approx s_curr K) ^ 2) +
        etaPhi c a approx s_curr + etaF c approx := by
  let σF : L2Vec d Ω := SobolevDiv.HDiv.field σ_h
  let divσ : L2Scalar d Ω := SobolevDiv.HDiv.div σ_h
  refine energyDualNorm_le_of_forall_le c _
    (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (etaPhi_nonneg c a approx s_curr))
      (etaF_nonneg c approx)) fun v => ?_
  rw [residualFunctional_eq_sum_six_terms c a approx u_prev s_curr σ_h v]
  have hint1 : Integrable (fun x =>
      cellResidualIntegrand c approx u_prev s_curr divσ x * h01ValueL v x) (domainMeasure Ω) :=
    (memLp_cellResidualIntegrand c approx u_prev s_curr divσ).integrable_mul
      (Lp.memLp (h01ValueL v))
  have h1 : resTerm1 c approx u_prev s_curr divσ v ≤
      ∑ K : ι, etaR mesh c approx u_prev s_curr divσ K * localEnergyNorm mesh c K v := by
    dsimp only [resTerm1]; rw [mesh.integral_eq_sum_cells hint1]
    refine Finset.sum_le_sum fun K _ => (le_abs_self _).trans ?_
    simpa only [etaR_def] using abs_setIntegral_mul_value_le_oscWeight_mul_localEnergyNorm mesh c K
      (memLp_cellResidualIntegrand_cell mesh c approx u_prev s_curr divσ K)
      (heq.setIntegral_cellResidualIntegrand_eq_zero K) v
  have hF2 : MemLp (fun x => matVec (approx.g_h x) (h01GradL s_curr x) + σF x) 2
      (domainMeasure Ω) := (memLp_matVec_of_bound approx.g_h_measurable approx.g_h_bound
    (h01GradL s_curr)).add (Lp.memLp σF)
  have h2 : resTerm2 c approx s_curr σF v ≤
      ∑ K : ι, etaDF mesh c approx s_curr σF K * localEnergyNorm mesh c K v := by
    dsimp only [resTerm2]; simp_rw [etaDF_def]
    have hneg : -c.τ * ∫ x, ⟪matVec (approx.g_h x) (h01GradL s_curr x) + σF x, h01GradL v x⟫_ℝ
        ∂(domainMeasure Ω) ≤ c.τ * |∫ x, ⟪matVec (approx.g_h x) (h01GradL s_curr x) + σF x,
          h01GradL v x⟫_ℝ ∂(domainMeasure Ω)| := by
      have := neg_le_abs (∫ x, ⟪matVec (approx.g_h x) (h01GradL s_curr x) + σF x, h01GradL v x⟫_ℝ
        ∂(domainMeasure Ω)); nlinarith [c.τ_pos.le]
    exact hneg.trans (tau_abs_integral_inner_grad_le mesh c hF2 v)
  have h4 : resTerm4 c a approx s_curr v ≤ etaPhi c a approx s_curr * energyNorm c v := by
    dsimp only [resTerm4]; rw [etaPhi_def]
    rw [show l2Functional (approx.Φ_h s_curr s_curr) v - a.Φ s_curr s_curr v =
      -((a.Φ s_curr s_curr - l2Functional (approx.Φ_h s_curr s_curr)) v) by simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_dualPairing_le c _ v)) c.τ_pos.le
  have h5 : resTerm5 c approx s_curr v ≤
      ∑ K : ι, etaG mesh c approx s_curr K * localEnergyNorm mesh c K v := by
    dsimp only [resTerm5]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) c.τ_pos.le).trans
      ((tau_abs_integral_inner_grad_le mesh c (memLp_matVec_diff c approx (h01GradL s_curr))
        v).trans_eq (Finset.sum_congr rfl fun K _ => ?_))
    have hsymm : cellVecL2Norm (mesh.cell K)
        (fun x => matVec (approx.g_h x - c.g x) (h01GradL s_curr x)) =
        cellVecL2Norm (mesh.cell K)
          (fun x => matVec (c.g x - approx.g_h x) (h01GradL s_curr x)) := by
      rw [show (fun x => matVec (approx.g_h x - c.g x) (h01GradL s_curr x)) =
        fun x => (-1 : ℝ) • matVec (c.g x - approx.g_h x) (h01GradL s_curr x) by
          ext x j; simp [matVec_def, Matrix.sub_mulVec],
        cellVecL2Norm_const_smul, abs_neg, abs_one, one_mul]
    rw [hsymm, etaG_def]
  have h6 : resTerm6 c approx v ≤ etaF c approx * energyNorm c v := by
    dsimp only [resTerm6]; rw [etaF_def]
    rw [show c.f v - l2Functional approx.f_h v = (c.f - l2Functional approx.f_h) v from rfl,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_dualPairing_le c _ v)) c.τ_pos.le
  have hsum : (∑ K : ι, etaR mesh c approx u_prev s_curr divσ K * localEnergyNorm mesh c K v) +
      (∑ K : ι, etaDF mesh c approx s_curr σF K * localEnergyNorm mesh c K v) +
      (∑ K : ι, η₃ K * localEnergyNorm mesh c K v) +
      (∑ K : ι, etaG mesh c approx s_curr K * localEnergyNorm mesh c K v) =
      ∑ K : ι, (etaR mesh c approx u_prev s_curr divσ K + η₃ K +
        etaDF mesh c approx s_curr σF K + etaG mesh c approx s_curr K) *
        localEnergyNorm mesh c K v := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [h3 v, sum_mul_localEnergyNorm_le mesh c
    (fun K => etaR mesh c approx u_prev s_curr divσ K + η₃ K +
      etaDF mesh c approx s_curr σF K + etaG mesh c approx s_curr K) v]

/-- Energy dual-norm bound on `residualFunctional c a u_prev s_curr` under flux equilibration. -/
theorem energyDualNorm_residualFunctional_le (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω) {u_prev s_curr : H01 d Ω}
    {σ_h : HDiv d Ω} (heq : IsEquilibratedFlux mesh c approx u_prev s_curr σ_h) :
    energyDualNorm c (residualFunctional c a u_prev s_curr) ≤
      Real.sqrt (∑ K : ι,
        (etaR mesh c approx u_prev s_curr (SobolevDiv.HDiv.div σ_h) K +
          etaRData mesh c approx s_curr K +
          etaDF mesh c approx s_curr (SobolevDiv.HDiv.field σ_h) K +
          etaG mesh c approx s_curr K) ^ 2) +
        etaPhi c a approx s_curr + etaF c approx := by
  refine energyDualNorm_residualFunctional_le_of_term3 mesh c a approx heq _ fun v => ?_
  dsimp only [resTerm3]; have hf := memLp_r_diff_mul c approx s_curr
  have hint : Integrable (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x * h01ValueL v x)
      (domainMeasure Ω) := hf.integrable_mul (Lp.memLp (h01ValueL v))
  rw [mesh.integral_eq_sum_cells hint, Finset.mul_sum]; refine Finset.sum_le_sum fun K _ => ?_
  have hmeas := restrict_cell_le mesh K
  have hcs := (le_abs_self _).trans (abs_setIntegral_mul_le_cellL2Norm (hf.mono_measure hmeas)
    ((Lp.memLp (h01ValueL v)).mono_measure hmeas))
  exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left
    (cellL2Norm_le_inv_sqrt_γ_mul_localEnergyNorm mesh c K v) (cellL2Norm_nonneg _ _)))
    c.τ_pos.le).trans_eq (by rw [etaRData_def]; ring)

/-- Orthogonality-sharpened energy dual-norm bound when $(r^k - r_h^k) s_h^k$ is cellwise
mean-zero. -/
theorem energyDualNorm_residualFunctional_le_ortho (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω) {u_prev s_curr : H01 d Ω}
    {σ_h : HDiv d Ω} (heq : IsEquilibratedFlux mesh c approx u_prev s_curr σ_h)
    (horth : ∀ K : ι, ∫ x in (mesh.cell K : Set (Euc d)),
      (c.r x - approx.r_h x) * h01ValueL s_curr x ∂volume = 0) :
    energyDualNorm c (residualFunctional c a u_prev s_curr) ≤
      Real.sqrt (∑ K : ι,
        (etaR mesh c approx u_prev s_curr (SobolevDiv.HDiv.div σ_h) K +
          etaRDataOrtho mesh c approx s_curr K +
          etaDF mesh c approx s_curr (SobolevDiv.HDiv.field σ_h) K +
          etaG mesh c approx s_curr K) ^ 2) +
        etaPhi c a approx s_curr + etaF c approx := by
  refine energyDualNorm_residualFunctional_le_of_term3 mesh c a approx heq _ fun v => ?_
  dsimp only [resTerm3]; have hf := memLp_r_diff_mul c approx s_curr
  have hint : Integrable (fun x => (c.r x - approx.r_h x) * h01ValueL s_curr x * h01ValueL v x)
      (domainMeasure Ω) := hf.integrable_mul (Lp.memLp (h01ValueL v))
  rw [mesh.integral_eq_sum_cells hint, Finset.mul_sum]; refine Finset.sum_le_sum fun K _ => ?_
  have hloc := (le_abs_self _).trans (abs_setIntegral_mul_value_le_oscWeight_mul_localEnergyNorm
    mesh c K (hf.mono_measure (restrict_cell_le mesh K)) (horth K) v)
  simpa only [etaRDataOrtho_def, mul_assoc] using mul_le_mul_of_nonneg_left hloc c.τ_pos.le

/-- **Abstract a posteriori energy-error bound** (with flux equilibrated against $n^{k-1}$). -/
theorem energy_error_bound_exact_prev (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω) {n_prev n_curr s_curr : H01 d Ω}
    {σ_h : HDiv d Ω} (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsExactPrevEquilibratedFlux mesh c approx n_prev s_curr σ_h) :
    energyNorm c (n_curr - s_curr) ^ 2 + errorSemiMetric c a n_curr s_curr ≤
      (Real.sqrt (∑ K : ι,
        (etaR mesh c approx n_prev s_curr (SobolevDiv.HDiv.div σ_h) K +
          etaRData mesh c approx s_curr K +
          etaDF mesh c approx s_curr (SobolevDiv.HDiv.field σ_h) K +
          etaG mesh c approx s_curr K) ^ 2) +
        etaPhi c a approx s_curr + etaF c approx) ^ 2 :=
  (residual_error_identity c a hn s_curr).symm.trans_le
    (pow_le_pow_left₀ (energyDualNorm_nonneg c _)
      (energyDualNorm_residualFunctional_le mesh c a approx heq) 2)

/-- **Orthogonality-sharpened a posteriori energy-error bound**. -/
theorem energy_error_bound_exact_prev_ortho (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (approx : DiscreteStepApprox d Ω) {n_prev n_curr s_curr : H01 d Ω}
    {σ_h : HDiv d Ω} (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsExactPrevEquilibratedFlux mesh c approx n_prev s_curr σ_h)
    (horth : ∀ K : ι, ∫ x in (mesh.cell K : Set (Euc d)),
      (c.r x - approx.r_h x) * h01ValueL s_curr x ∂volume = 0) :
    energyNorm c (n_curr - s_curr) ^ 2 + errorSemiMetric c a n_curr s_curr ≤
      (Real.sqrt (∑ K : ι,
        (etaR mesh c approx n_prev s_curr (SobolevDiv.HDiv.div σ_h) K +
          etaRDataOrtho mesh c approx s_curr K +
          etaDF mesh c approx s_curr (SobolevDiv.HDiv.field σ_h) K +
          etaG mesh c approx s_curr K) ^ 2) +
        etaPhi c a approx s_curr + etaF c approx) ^ 2 :=
  (residual_error_identity c a hn s_curr).symm.trans_le
    (pow_le_pow_left₀ (energyDualNorm_nonneg c _)
      (energyDualNorm_residualFunctional_le_ortho mesh c a approx heq horth) 2)

/-- **General single-step a posteriori energy-error bound** for flux equilibration against an
arbitrary reconstructed previous-step density $s_h^{k-1} \in X_k$. -/
theorem energy_error_bound (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) {n_prev n_curr s_prev s_curr : H01 d Ω} {σ_h : HDiv d Ω}
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsEquilibratedFlux mesh c approx s_prev s_curr σ_h) :
    Real.sqrt (energyNorm c (n_curr - s_curr) ^ 2 + errorSemiMetric c a n_curr s_curr) ≤
      energyDualNorm c (l2PairingFunctional (n_prev - s_prev)) +
        Real.sqrt (∑ K : ι,
          (etaR mesh c approx s_prev s_curr (SobolevDiv.HDiv.div σ_h) K +
            etaRData mesh c approx s_curr K +
            etaDF mesh c approx s_curr (SobolevDiv.HDiv.field σ_h) K +
            etaG mesh c approx s_curr K) ^ 2) +
        etaPhi c a approx s_curr + etaF c approx := by
  have hid := (congrArg Real.sqrt (residual_error_identity c a hn s_curr).symm).trans
    (Real.sqrt_sq (energyDualNorm_nonneg c _))
  have hsplit : residualFunctional c a n_prev s_curr =
      l2PairingFunctional (n_prev - s_prev) + residualFunctional c a s_prev s_curr := by
    ext v; simp only [add_apply, residualFunctional_apply, rhsFunctional_apply,
      l2PairingFunctional_apply, map_sub, inner_sub_left]; ring
  linarith [hid, congrArg (energyDualNorm c) hsplit,
    energyDualNorm_add_le c (l2PairingFunctional (n_prev - s_prev))
      (residualFunctional c a s_prev s_curr),
    energyDualNorm_residualFunctional_le mesh c a approx heq]

/-- Squared form of `energy_error_bound` for flux equilibration against $s_h^{k-1} \in X_k$. -/
theorem energy_error_bound_sq (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (approx : DiscreteStepApprox d Ω) {n_prev n_curr s_prev s_curr : H01 d Ω} {σ_h : HDiv d Ω}
    (hn : IsWeakTimeDiscreteStepSol c a n_prev n_curr)
    (heq : IsEquilibratedFlux mesh c approx s_prev s_curr σ_h) :
    energyNorm c (n_curr - s_curr) ^ 2 + errorSemiMetric c a n_curr s_curr ≤
      (energyDualNorm c (l2PairingFunctional (n_prev - s_prev)) +
        Real.sqrt (∑ K : ι,
          (etaR mesh c approx s_prev s_curr (SobolevDiv.HDiv.div σ_h) K +
            etaRData mesh c approx s_curr K +
            etaDF mesh c approx s_curr (SobolevDiv.HDiv.field σ_h) K +
            etaG mesh c approx s_curr K) ^ 2) +
        etaPhi c a approx s_curr + etaF c approx) ^ 2 :=
  (Real.sq_sqrt (add_nonneg (sq_nonneg _) (errorSemiMetric_nonneg c a n_curr s_curr))).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (energy_error_bound mesh c a approx hn heq) 2)

end Papers.arxiv_2102_04746
