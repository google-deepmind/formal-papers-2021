module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Kevin Collins, Prachi
   Gupta, Christine M. Isborn, "Dynamic Learning of Correlation Potentials for a Time-Dependent
   Kohn-Sham System", arXiv:2112.07067 (v2), https://arxiv.org/abs/2112.07067. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_07067.Defs

/-!
# Fréchet Derivatives and Entrywise Gradients of Strang-Split TDKS Propagators

Formalizes the entrywise expansion of the second-order Strang-split TDKS propagator, its
Fréchet derivatives over $\mathbb{R}$ and entrywise partial derivatives with respect to
$\boldsymbol{\phi}^R$, $\boldsymbol{\phi}^I$, and $\mathbf{v}^C$, the $2(J+1) \times 2(J+1)$
real block Jacobian, and the chain-rule gradients for two-step memory correlation potential
models $v^C(\boldsymbol{\phi}, \boldsymbol{\phi}'; \boldsymbol{\theta})$ in
Bhat–Collins–Gupta–Isborn (`arXiv:2112.07067v2`, Appendix A.3–A.4).

## Main declarations

- `potentialPropagator_apply`, `tdksPropagator_apply`: entrywise expansion of the diagonal
  potential propagator $\exp(-i V \Delta t)$ and the Strang-split TDKS propagator
  $\mathbf{F}_{\Delta t}(\boldsymbol{\phi}, \mathbf{v}^C)$.
- `hasFDerivAt_effectivePotentialVec_real`, `hasFDerivAt_effectivePotentialVec_imag`,
  `hasFDerivAt_effectivePotentialVec_vC` and `effectivePotentialVec_partial_phiR`,
  `effectivePotentialVec_partial_phiI`, `effectivePotentialVec_partial_vC`: Fréchet and
  partial derivatives of the effective potential $V_{qq}(\boldsymbol{\phi}, \mathbf{v}^C)$.
- `hasFDerivAt_tdksPropagator_real`, `hasFDerivAt_tdksPropagator_imag`,
  `hasFDerivAt_tdksPropagator_vC` and `tdksPropagator_partial_phiR`,
  `tdksPropagator_partial_phiI`, `tdksPropagator_partial_vC`: Fréchet and partial derivatives
  of $\mathbf{F}_{\Delta t}(\boldsymbol{\phi}, \mathbf{v}^C)$ in the pointwise setting.
- `tdksJacRR`, `tdksJacRI`, `tdksJacIR`, `tdksJacII`, `tdksBlockJacobian`: the four
  $(J+1) \times (J+1)$ real Jacobian blocks and their directional-derivative identities.
- `hasFDerivAt_tdksMemoryPropagator_real`, `hasFDerivAt_tdksMemoryPropagator_imag`,
  `hasFDerivAt_tdksMemoryPropagator_prevReal`, `hasFDerivAt_tdksMemoryPropagator_prevImag`,
  `hasFDerivAt_tdksMemoryPropagator_theta` and corresponding `*_partial_*` theorems for
  memory-dependent correlation potential models.

## Source correspondence

- `adjtdks.tex`, Appendix A.3.
- `adjtdks.tex`, Appendix A.4.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_07067

open scoped Matrix

/-! ### 1. Entrywise Expansion of the Strang Propagator -/

/-- Entrywise evaluation of the diagonal potential propagator
`exp(-i V Δt)` (`adjtdks.tex`, Appendix A.4). -/
theorem potentialPropagator_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (dt : ℝ) (q r : ι) :
    potentialPropagator v dt q r =
      if q = r then Complex.exp (-Complex.I * (dt : ℂ) * (v q : ℂ)) else 0 := by
  rw [potentialPropagator_def]
  have hdiag :
      (-Complex.I * (dt : ℂ)) • Matrix.diagonal (fun s ↦ (v s : ℂ)) =
        Matrix.diagonal (fun s ↦ -Complex.I * (dt : ℂ) * (v s : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_assoc]
  rw [hdiag, Matrix.exp_diagonal, Matrix.diagonal_apply]
  split_ifs with hqr
  · subst hqr
    simp [← Complex.exp_eq_exp_ℂ]
  · rfl

/-- Entrywise expansion `[F_{Δt}(φ, v^C)]_ℓ = ∑_{q, r} P_{K;ℓ,q} exp(-i V_{qq} Δt) P_{K;q,r} φ_r`
of the second-order Strang-split TDKS propagator (`adjtdks.tex`, Appendix A.4). -/
theorem tdksPropagator_apply {J : ℕ} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) (ℓ : Fin (J + 1)) :
    tdksPropagator Lmin dx dt w φ vC ℓ =
      ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w φ vC q : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r * φ r := by
  rw [tdksPropagator_def, strangMatrix_def, Matrix.mulVec, dotProduct]
  have hmul : ∀ r : Fin (J + 1),
      (kineticPropagator (kineticOperator J dx) dt *
        potentialPropagator (effectivePotentialVec Lmin dx w φ vC) dt *
        kineticPropagator (kineticOperator J dx) dt) ℓ r =
      ∑ q : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w φ vC q : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r := by
    intro r
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mul_apply]
    have hinner :
        (∑ s : Fin (J + 1),
          kineticPropagator (kineticOperator J dx) dt ℓ s *
            potentialPropagator (effectivePotentialVec Lmin dx w φ vC) dt s q) =
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w φ vC q : ℂ)) := by
      simp_rw [potentialPropagator_apply, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    rw [hinner]
  simp_rw [hmul, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ### 2. Fréchet and Partial Derivatives of the Effective Potential -/

/-- Squared modulus `|φ^R_s + i φ^I_s|^2 = (φ^R_s)^2 + (φ^I_s)^2`. -/
theorem normSq_joinComplex_apply {ι : Type*} (φR φI : ι → ℝ) (s : ι) :
    Complex.normSq (joinComplex φR φI s) = φR s ^ 2 + φI s ^ 2 := by
  simp [Complex.normSq_apply, sq]

private noncomputable def coordProj {J : ℕ} (s : Fin (J + 1)) :
    (Fin (J + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) ↦ ℝ) s

/-- Fréchet derivative over `ℝ` of `φ^R ↦ V_{qq}(φ^R + i φ^I, v^C)`. -/
noncomputable def effectivePotentialRealDeriv {J : ℕ} (Lmin dx : ℝ)
    (w φR : Fin (J + 1) → ℝ) (q : Fin (J + 1)) : (Fin (J + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ s : Fin (J + 1),
    (interactionMatrix (J := J) Lmin dx q s * (2 * φR s * w s)) • coordProj s

@[simp]
theorem effectivePotentialRealDeriv_apply {J : ℕ} (Lmin dx : ℝ)
    (w φR : Fin (J + 1) → ℝ) (q : Fin (J + 1)) (δφR : Fin (J + 1) → ℝ) :
    effectivePotentialRealDeriv Lmin dx w φR q δφR =
      ∑ s : Fin (J + 1),
        interactionMatrix (J := J) Lmin dx q s * (2 * φR s * δφR s * w s) := by
  unfold effectivePotentialRealDeriv coordProj
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Fréchet derivative over `ℝ` of `φ^I ↦ V_{qq}(φ^R + i φ^I, v^C)`. -/
noncomputable def effectivePotentialImagDeriv {J : ℕ} (Lmin dx : ℝ)
    (w φI : Fin (J + 1) → ℝ) (q : Fin (J + 1)) : (Fin (J + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ s : Fin (J + 1),
    (interactionMatrix (J := J) Lmin dx q s * (2 * φI s * w s)) • coordProj s

@[simp]
theorem effectivePotentialImagDeriv_apply {J : ℕ} (Lmin dx : ℝ)
    (w φI : Fin (J + 1) → ℝ) (q : Fin (J + 1)) (δφI : Fin (J + 1) → ℝ) :
    effectivePotentialImagDeriv Lmin dx w φI q δφI =
      ∑ s : Fin (J + 1),
        interactionMatrix (J := J) Lmin dx q s * (2 * φI s * δφI s * w s) := by
  unfold effectivePotentialImagDeriv coordProj
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

private theorem hasFDerivAt_sq_proj {J : ℕ} (φ : Fin (J + 1) → ℝ) (s : Fin (J + 1)) :
    HasFDerivAt (fun ψ : Fin (J + 1) → ℝ ↦ ψ s ^ 2) ((2 * φ s) • coordProj s) φ := by
  have hmul : HasFDerivAt (fun ψ : Fin (J + 1) → ℝ ↦ ψ s * ψ s)
      (φ s • coordProj s + φ s • coordProj s) φ :=
    (hasFDerivAt_apply s φ).mul (hasFDerivAt_apply s φ)
  have hfn : (fun ψ : Fin (J + 1) → ℝ ↦ ψ s ^ 2) =
      (fun ψ : Fin (J + 1) → ℝ ↦ ψ s * ψ s) := by
    ext ψ; exact sq (ψ s)
  rw [hfn]
  convert hmul using 1
  ext δ
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem sum_single_weight {J : ℕ} (c : Fin (J + 1) → ℝ) (m : Fin (J + 1)) :
    (∑ s : Fin (J + 1), c s * (Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) s) = c m := by
  have h : ∀ s : Fin (J + 1),
      c s * (Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) s = if s = m then c m else 0 := by
    intro s
    by_cases hsm : s = m
    · subst hsm; simp
    · simp [hsm]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp

/-- Fréchet derivative over `ℝ` of `ψ^R ↦ V_{qq}(ψ^R + i φ^I, v^C)`
(`adjtdks.tex`, Appendix A.4). -/
theorem hasFDerivAt_effectivePotentialVec_real {J : ℕ} (Lmin dx : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) (q : Fin (J + 1)) :
    HasFDerivAt
      (fun ψR : Fin (J + 1) → ℝ ↦
        effectivePotentialVec Lmin dx w (joinComplex ψR φI) vC q)
      (effectivePotentialRealDeriv Lmin dx w φR q) φR := by
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin (J + 1))),
      HasFDerivAt
        (fun ψR : Fin (J + 1) → ℝ ↦
          interactionMatrix (J := J) Lmin dx q s * ((ψR s ^ 2 + φI s ^ 2) * w s))
        ((interactionMatrix (J := J) Lmin dx q s * (2 * φR s * w s)) • coordProj s) φR := by
    intro s _
    have h1 := ((hasFDerivAt_sq_proj φR s).add_const (φI s ^ 2)).mul_const (w s)
    have h2 := h1.const_mul (interactionMatrix (J := J) Lmin dx q s)
    convert h2 using 1
    ext δφR
    simp only [smul_apply, coordProj, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hfull := ((HasFDerivAt.sum hterm).const_add
    (softCoulombExt (spatialGrid Lmin dx q))).add_const (vC q)
  simpa only [effectivePotentialVec_apply, normSq_joinComplex_apply,
    effectivePotentialRealDeriv, Finset.sum_apply] using hfull

/-- Entrywise partial derivative `∂V_{qq}/∂φ^R_m = 2 W_{q,m} w_m φ^R_m`
(`adjtdks.tex`, Appendix A.4). -/
theorem effectivePotentialVec_partial_phiR {J : ℕ} (Lmin dx : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) (q m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψR : Fin (J + 1) → ℝ ↦
        effectivePotentialVec Lmin dx w (joinComplex ψR φI) vC q)
      φR (Pi.single m 1) =
    2 * interactionMatrix (J := J) Lmin dx q m * w m * φR m := by
  rw [(hasFDerivAt_effectivePotentialVec_real Lmin dx w φR φI vC q).fderiv,
    effectivePotentialRealDeriv_apply]
  have h :
      (∑ s : Fin (J + 1),
        interactionMatrix (J := J) Lmin dx q s *
          (2 * φR s * (Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) s * w s)) =
      ∑ s : Fin (J + 1),
        (interactionMatrix (J := J) Lmin dx q s * (2 * φR s * w s)) *
          (Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) s := by
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h, sum_single_weight]
  ring

/-- Fréchet derivative over `ℝ` of `ψ^I ↦ V_{qq}(φ^R + i ψ^I, v^C)`
(`adjtdks.tex`, Appendix A.4). -/
theorem hasFDerivAt_effectivePotentialVec_imag {J : ℕ} (Lmin dx : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) (q : Fin (J + 1)) :
    HasFDerivAt
      (fun ψI : Fin (J + 1) → ℝ ↦
        effectivePotentialVec Lmin dx w (joinComplex φR ψI) vC q)
      (effectivePotentialImagDeriv Lmin dx w φI q) φI := by
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin (J + 1))),
      HasFDerivAt
        (fun ψI : Fin (J + 1) → ℝ ↦
          interactionMatrix (J := J) Lmin dx q s * ((φR s ^ 2 + ψI s ^ 2) * w s))
        ((interactionMatrix (J := J) Lmin dx q s * (2 * φI s * w s)) • coordProj s) φI := by
    intro s _
    have h1 := ((hasFDerivAt_sq_proj φI s).const_add (φR s ^ 2)).mul_const (w s)
    have h2 := h1.const_mul (interactionMatrix (J := J) Lmin dx q s)
    convert h2 using 1
    ext δφI
    simp only [smul_apply, coordProj, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hfull := ((HasFDerivAt.sum hterm).const_add
    (softCoulombExt (spatialGrid Lmin dx q))).add_const (vC q)
  simpa only [effectivePotentialVec_apply, normSq_joinComplex_apply,
    effectivePotentialImagDeriv, Finset.sum_apply] using hfull

/-- Entrywise partial derivative `∂V_{qq}/∂φ^I_m = 2 W_{q,m} w_m φ^I_m`
(`adjtdks.tex`, Appendix A.4). -/
theorem effectivePotentialVec_partial_phiI {J : ℕ} (Lmin dx : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) (q m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψI : Fin (J + 1) → ℝ ↦
        effectivePotentialVec Lmin dx w (joinComplex φR ψI) vC q)
      φI (Pi.single m 1) =
    2 * interactionMatrix (J := J) Lmin dx q m * w m * φI m := by
  rw [(hasFDerivAt_effectivePotentialVec_imag Lmin dx w φR φI vC q).fderiv,
    effectivePotentialImagDeriv_apply]
  have h :
      (∑ s : Fin (J + 1),
        interactionMatrix (J := J) Lmin dx q s *
          (2 * φI s * (Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) s * w s)) =
      ∑ s : Fin (J + 1),
        (interactionMatrix (J := J) Lmin dx q s * (2 * φI s * w s)) *
          (Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) s := by
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h, sum_single_weight]
  ring

/-- Fréchet derivative over `ℝ` of `ψ^{vC} ↦ V_{qq}(φ, ψ^{vC})` (`adjtdks.tex`, Appendix A.4). -/
theorem hasFDerivAt_effectivePotentialVec_vC {J : ℕ} (Lmin dx : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) (q : Fin (J + 1)) :
    HasFDerivAt
      (fun ψvC : Fin (J + 1) → ℝ ↦ effectivePotentialVec Lmin dx w φ ψvC q)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J + 1) ↦ ℝ) q) vC := by
  have hfn :
      (fun ψvC : Fin (J + 1) → ℝ ↦ effectivePotentialVec Lmin dx w φ ψvC q) =
      (fun ψvC : Fin (J + 1) → ℝ ↦
        (softCoulombExt (spatialGrid Lmin dx q) +
          ∑ s : Fin (J + 1),
            interactionMatrix (J := J) Lmin dx q s * (Complex.normSq (φ s) * w s)) +
        ψvC q) := by
    ext ψvC
    simp only [effectivePotentialVec_apply]
  rw [hfn]
  exact (hasFDerivAt_apply q vC).const_add _

/-- Entrywise partial derivative `∂V_{qq}/∂v^C_m = δ_{qm}` (`adjtdks.tex`, Appendix A.4). -/
theorem effectivePotentialVec_partial_vC {J : ℕ} (Lmin dx : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) (q m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψvC : Fin (J + 1) → ℝ ↦ effectivePotentialVec Lmin dx w φ ψvC q)
      vC (Pi.single m 1) =
    if q = m then 1 else 0 := by
  rw [(hasFDerivAt_effectivePotentialVec_vC Lmin dx w φ vC q).fderiv]
  simp [Pi.single_apply]

/-! ### 3. Fréchet Derivatives, Partial Derivatives, and Block Jacobian of `tdksPropagator` -/

private theorem hasFDerivAt_exp_neg_I_dt_ofReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E} (dt : ℝ)
    (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y : E ↦ Complex.exp (-Complex.I * (dt : ℂ) * (g y : ℂ)))
      ((Complex.exp (-Complex.I * (dt : ℂ) * (g x : ℂ)) * (-Complex.I * (dt : ℂ))) •
        (Complex.ofRealCLM.comp g')) x := by
  have h1 : HasFDerivAt (fun y : E ↦ (g y : ℂ)) (Complex.ofRealCLM.comp g') x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hg
  have h2 : HasFDerivAt (fun y : E ↦ (-Complex.I * (dt : ℂ)) * (g y : ℂ))
      ((-Complex.I * (dt : ℂ)) • (Complex.ofRealCLM.comp g')) x :=
    h1.const_mul (-Complex.I * (dt : ℂ))
  have hexp : HasDerivAt Complex.exp
      (Complex.exp (-Complex.I * (dt : ℂ) * (g x : ℂ)))
      (-Complex.I * (dt : ℂ) * (g x : ℂ)) :=
    Complex.hasDerivAt_exp _
  have hcomp := hexp.comp_hasFDerivAt x h2
  rwa [← smul_smul]

private theorem hasFDerivAt_joinComplex_real {J : ℕ} (φR φI : Fin (J + 1) → ℝ)
    (r : Fin (J + 1)) :
    HasFDerivAt (fun ψR : Fin (J + 1) → ℝ ↦ joinComplex ψR φI r)
      (Complex.ofRealCLM.comp (coordProj r)) φR := by
  have hdecomp : (fun ψR : Fin (J + 1) → ℝ ↦ joinComplex ψR φI r) =
      (fun ψR : Fin (J + 1) → ℝ ↦ (ψR r : ℂ) + (φI r : ℂ) * Complex.I) := by
    ext ψR
    apply Complex.ext <;> simp [joinComplex_apply]
  rw [hdecomp]
  exact (Complex.ofRealCLM.hasFDerivAt.comp φR (hasFDerivAt_apply r φR)).add_const
    ((φI r : ℂ) * Complex.I)

private theorem hasFDerivAt_joinComplex_imag {J : ℕ} (φR φI : Fin (J + 1) → ℝ)
    (r : Fin (J + 1)) :
    HasFDerivAt (fun ψI : Fin (J + 1) → ℝ ↦ joinComplex φR ψI r)
      (Complex.I • (Complex.ofRealCLM.comp (coordProj r))) φI := by
  have hdecomp : (fun ψI : Fin (J + 1) → ℝ ↦ joinComplex φR ψI r) =
      (fun ψI : Fin (J + 1) → ℝ ↦ (φR r : ℂ) + Complex.I * (ψI r : ℂ)) := by
    ext ψI
    apply Complex.ext <;> simp [joinComplex_apply]
  rw [hdecomp]
  exact ((Complex.ofRealCLM.hasFDerivAt.comp φI (hasFDerivAt_apply r φI)).const_mul
    Complex.I).const_add (φR r : ℂ)

private theorem sum_single_complex_right {J : ℕ} (c : Fin (J + 1) → ℂ) (m : Fin (J + 1)) :
    (∑ r : Fin (J + 1),
      c r * ((Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) r : ℂ)) = c m := by
  have h : ∀ r : Fin (J + 1),
      c r * ((Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) r : ℂ) =
        if r = m then c m else 0 := by
    intro r
    by_cases hrm : r = m
    · subst hrm; simp
    · simp [hrm]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp

private theorem sum_single_complex_left {J : ℕ} (c : Fin (J + 1) → ℂ) (m : Fin (J + 1)) :
    (∑ q : Fin (J + 1),
      ((Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) q : ℂ) * c q) = c m := by
  have h : ∀ q : Fin (J + 1),
      ((Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) q : ℂ) * c q =
        if q = m then c m else 0 := by
    intro q
    by_cases hqm : q = m
    · subst hqm; simp
    · simp [hqm]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp

/-- Fréchet derivative over `ℝ` of `ψ^R ↦ F_{Δt}(ψ^R + i φ^I, v^C)`. -/
noncomputable def tdksPropagatorRealDeriv {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℂ) :=
  ContinuousLinearMap.pi fun ℓ : Fin (J + 1) ↦
    ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      (kineticPropagator (kineticOperator J dx) dt ℓ q *
        kineticPropagator (kineticOperator J dx) dt q r) •
        (joinComplex φR φI r •
          ((Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
            (-Complex.I * (dt : ℂ))) •
            (Complex.ofRealCLM.comp (effectivePotentialRealDeriv Lmin dx w φR q))) +
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) •
            (Complex.ofRealCLM.comp (coordProj r)))

@[simp]
theorem tdksPropagatorRealDeriv_apply {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC δφR : Fin (J + 1) → ℝ) (ℓ : Fin (J + 1)) :
    tdksPropagatorRealDeriv Lmin dx dt w φR φI vC δφR ℓ =
      (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
          (-Complex.I * (dt : ℂ) *
            (effectivePotentialRealDeriv Lmin dx w φR q δφR : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r) +
      (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r * (δφR r : ℂ)) := by
  unfold tdksPropagatorRealDeriv coordProj
  simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Fréchet derivative over `ℝ` of `ψ^I ↦ F_{Δt}(φ^R + i ψ^I, v^C)`. -/
noncomputable def tdksPropagatorImagDeriv {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℂ) :=
  ContinuousLinearMap.pi fun ℓ : Fin (J + 1) ↦
    ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      (kineticPropagator (kineticOperator J dx) dt ℓ q *
        kineticPropagator (kineticOperator J dx) dt q r) •
        (joinComplex φR φI r •
          ((Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
            (-Complex.I * (dt : ℂ))) •
            (Complex.ofRealCLM.comp (effectivePotentialImagDeriv Lmin dx w φI q))) +
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) •
            (Complex.I • (Complex.ofRealCLM.comp (coordProj r))))

@[simp]
theorem tdksPropagatorImagDeriv_apply {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC δφI : Fin (J + 1) → ℝ) (ℓ : Fin (J + 1)) :
    tdksPropagatorImagDeriv Lmin dx dt w φR φI vC δφI ℓ =
      (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
          (-Complex.I * (dt : ℂ) *
            (effectivePotentialImagDeriv Lmin dx w φI q δφI : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r) +
      (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r *
          ((δφI r : ℂ) * Complex.I)) := by
  unfold tdksPropagatorImagDeriv coordProj
  simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Fréchet derivative over `ℝ` of `ψ^{vC} ↦ F_{Δt}(φ, ψ^{vC})`. -/
noncomputable def tdksPropagatorVCDeriv {J : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℂ) :=
  ContinuousLinearMap.pi fun ℓ : Fin (J + 1) ↦
    ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      (kineticPropagator (kineticOperator J dx) dt ℓ q *
        kineticPropagator (kineticOperator J dx) dt q r * φ r) •
        ((Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w φ vC q : ℂ)) *
          (-Complex.I * (dt : ℂ))) •
          (Complex.ofRealCLM.comp (coordProj q)))

@[simp]
theorem tdksPropagatorVCDeriv_apply {J : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : Fin (J + 1) → ℂ) (vC δvC : Fin (J + 1) → ℝ)
    (ℓ : Fin (J + 1)) :
    tdksPropagatorVCDeriv Lmin dx dt w φ vC δvC ℓ =
      ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w φ vC q : ℂ)) *
          (-Complex.I * (dt : ℂ) * (δvC q : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r * φ r := by
  unfold tdksPropagatorVCDeriv coordProj
  simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private theorem hasFDerivAt_tdksPropagator_with_vC_real {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI : Fin (J + 1) → ℝ)
    {g : (Fin (J + 1) → ℝ) → Fin (J + 1) → ℝ}
    {dg : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hg : HasFDerivAt g dg φR) :
    HasFDerivAt
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex ψR φI) (g ψR))
      (tdksPropagatorRealDeriv Lmin dx dt w φR φI (g φR) +
        (tdksPropagatorVCDeriv Lmin dx dt w (joinComplex φR φI) (g φR)).comp dg) φR := by
  refine hasFDerivAt_pi'' fun ℓ ↦ ?_
  have hcoord :
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex ψR φI) (g ψR) ℓ) =
      (fun ψR : Fin (J + 1) → ℝ ↦
        ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
          (kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r) *
            (Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex ψR φI) (g ψR) q : ℂ)) *
              joinComplex ψR φI r)) := by
    ext ψR
    rw [tdksPropagator_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hcoord]
  have hterm : ∀ (q r : Fin (J + 1)),
      HasFDerivAt
        (fun ψR : Fin (J + 1) → ℝ ↦
          (kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r) *
            (Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex ψR φI) (g ψR) q : ℂ)) *
              joinComplex ψR φI r))
        ((kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r) •
          (joinComplex φR φI r •
            ((Complex.exp (-Complex.I * (dt : ℂ) *
                (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φR) q : ℂ)) *
              (-Complex.I * (dt : ℂ))) •
              (Complex.ofRealCLM.comp
                (effectivePotentialRealDeriv Lmin dx w φR q + (coordProj q).comp dg))) +
            Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φR) q : ℂ)) •
              (Complex.ofRealCLM.comp (coordProj r)))) φR := by
    intro q r
    have hVq :
        HasFDerivAt
          (fun ψR : Fin (J + 1) → ℝ ↦
            effectivePotentialVec Lmin dx w (joinComplex ψR φI) (g ψR) q)
          (effectivePotentialRealDeriv Lmin dx w φR q + (coordProj q).comp dg) φR := by
      have hsplit :
          (fun ψR : Fin (J + 1) → ℝ ↦
            effectivePotentialVec Lmin dx w (joinComplex ψR φI) (g ψR) q) =
          (fun ψR : Fin (J + 1) → ℝ ↦
            effectivePotentialVec Lmin dx w (joinComplex ψR φI) 0 q + g ψR q) := by
        ext ψR
        simp only [effectivePotentialVec_apply, Pi.zero_apply, add_zero]
      rw [hsplit]
      have hq : HasFDerivAt (fun ψ : Fin (J + 1) → ℝ ↦ ψ q) (coordProj q) (g φR) :=
        hasFDerivAt_apply q _
      exact (hasFDerivAt_effectivePotentialVec_real Lmin dx w φR φI 0 q).add (hq.comp φR hg)
    have hexp := hasFDerivAt_exp_neg_I_dt_ofReal dt hVq
    have hphi := hasFDerivAt_joinComplex_real φR φI r
    have hmul := (hexp.mul hphi).const_mul
      (kineticPropagator (kineticOperator J dx) dt ℓ q *
        kineticPropagator (kineticOperator J dx) dt q r)
    have hcomm :
        (Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φR) q : ℂ)) •
          (Complex.ofRealCLM.comp (coordProj r)) +
        joinComplex φR φI r •
          ((Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φR) q : ℂ)) *
            (-Complex.I * (dt : ℂ))) •
            (Complex.ofRealCLM.comp
              (effectivePotentialRealDeriv Lmin dx w φR q + (coordProj q).comp dg)))) =
        (joinComplex φR φI r •
          ((Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φR) q : ℂ)) *
            (-Complex.I * (dt : ℂ))) •
            (Complex.ofRealCLM.comp
              (effectivePotentialRealDeriv Lmin dx w φR q + (coordProj q).comp dg))) +
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φR) q : ℂ)) •
            (Complex.ofRealCLM.comp (coordProj r))) :=
      add_comm _ _
    rwa [hcomm] at hmul
  have hraw := HasFDerivAt.sum (fun q (_ : q ∈ Finset.univ) ↦
    HasFDerivAt.sum (fun r (_ : r ∈ Finset.univ) ↦ hterm q r))
  have hraw' : HasFDerivAt (fun ψR : Fin (J + 1) → ℝ ↦
      (∑ q ∈ Finset.univ, ∑ r ∈ Finset.univ, fun ψR : Fin (J + 1) → ℝ ↦
        (kineticPropagator (kineticOperator J dx) dt ℓ q *
          kineticPropagator (kineticOperator J dx) dt q r) *
          (Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex ψR φI) (g ψR) q : ℂ)) *
            joinComplex ψR φI r)) ψR) _ φR := hraw
  simp only [Finset.sum_apply] at hraw'
  convert hraw' using 1
  unfold tdksPropagatorRealDeriv tdksPropagatorVCDeriv
  ext δφR
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    sum_apply, smul_apply, coordProj, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private theorem hasFDerivAt_tdksPropagator_with_vC_imag {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI : Fin (J + 1) → ℝ)
    {g : (Fin (J + 1) → ℝ) → Fin (J + 1) → ℝ}
    {dg : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hg : HasFDerivAt g dg φI) :
    HasFDerivAt
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR ψI) (g ψI))
      (tdksPropagatorImagDeriv Lmin dx dt w φR φI (g φI) +
        (tdksPropagatorVCDeriv Lmin dx dt w (joinComplex φR φI) (g φI)).comp dg) φI := by
  refine hasFDerivAt_pi'' fun ℓ ↦ ?_
  have hcoord :
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR ψI) (g ψI) ℓ) =
      (fun ψI : Fin (J + 1) → ℝ ↦
        ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
          (kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r) *
            (Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR ψI) (g ψI) q : ℂ)) *
              joinComplex φR ψI r)) := by
    ext ψI
    rw [tdksPropagator_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hcoord]
  have hterm : ∀ (q r : Fin (J + 1)),
      HasFDerivAt
        (fun ψI : Fin (J + 1) → ℝ ↦
          (kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r) *
            (Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR ψI) (g ψI) q : ℂ)) *
              joinComplex φR ψI r))
        ((kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r) •
          (joinComplex φR φI r •
            ((Complex.exp (-Complex.I * (dt : ℂ) *
                (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φI) q : ℂ)) *
              (-Complex.I * (dt : ℂ))) •
              (Complex.ofRealCLM.comp
                (effectivePotentialImagDeriv Lmin dx w φI q + (coordProj q).comp dg))) +
            Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φI) q : ℂ)) •
              (Complex.I • (Complex.ofRealCLM.comp (coordProj r))))) φI := by
    intro q r
    have hVq :
        HasFDerivAt
          (fun ψI : Fin (J + 1) → ℝ ↦
            effectivePotentialVec Lmin dx w (joinComplex φR ψI) (g ψI) q)
          (effectivePotentialImagDeriv Lmin dx w φI q + (coordProj q).comp dg) φI := by
      have hsplit :
          (fun ψI : Fin (J + 1) → ℝ ↦
            effectivePotentialVec Lmin dx w (joinComplex φR ψI) (g ψI) q) =
          (fun ψI : Fin (J + 1) → ℝ ↦
            effectivePotentialVec Lmin dx w (joinComplex φR ψI) 0 q + g ψI q) := by
        ext ψI
        simp only [effectivePotentialVec_apply, Pi.zero_apply, add_zero]
      rw [hsplit]
      have hq : HasFDerivAt (fun ψ : Fin (J + 1) → ℝ ↦ ψ q) (coordProj q) (g φI) :=
        hasFDerivAt_apply q _
      exact (hasFDerivAt_effectivePotentialVec_imag Lmin dx w φR φI 0 q).add (hq.comp φI hg)
    have hexp := hasFDerivAt_exp_neg_I_dt_ofReal dt hVq
    have hphi := hasFDerivAt_joinComplex_imag φR φI r
    have hmul := (hexp.mul hphi).const_mul
      (kineticPropagator (kineticOperator J dx) dt ℓ q *
        kineticPropagator (kineticOperator J dx) dt q r)
    have hcomm :
        (Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φI) q : ℂ)) •
          (Complex.I • (Complex.ofRealCLM.comp (coordProj r))) +
        joinComplex φR φI r •
          ((Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φI) q : ℂ)) *
            (-Complex.I * (dt : ℂ))) •
            (Complex.ofRealCLM.comp
              (effectivePotentialImagDeriv Lmin dx w φI q + (coordProj q).comp dg)))) =
        (joinComplex φR φI r •
          ((Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φI) q : ℂ)) *
            (-Complex.I * (dt : ℂ))) •
            (Complex.ofRealCLM.comp
              (effectivePotentialImagDeriv Lmin dx w φI q + (coordProj q).comp dg))) +
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI) (g φI) q : ℂ)) •
            (Complex.I • (Complex.ofRealCLM.comp (coordProj r)))) :=
      add_comm _ _
    rwa [hcomm] at hmul
  have hraw := HasFDerivAt.sum (fun q (_ : q ∈ Finset.univ) ↦
    HasFDerivAt.sum (fun r (_ : r ∈ Finset.univ) ↦ hterm q r))
  have hraw' : HasFDerivAt (fun ψI : Fin (J + 1) → ℝ ↦
      (∑ q ∈ Finset.univ, ∑ r ∈ Finset.univ, fun ψI : Fin (J + 1) → ℝ ↦
        (kineticPropagator (kineticOperator J dx) dt ℓ q *
          kineticPropagator (kineticOperator J dx) dt q r) *
          (Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR ψI) (g ψI) q : ℂ)) *
            joinComplex φR ψI r)) ψI) _ φI := hraw
  simp only [Finset.sum_apply] at hraw'
  convert hraw' using 1
  unfold tdksPropagatorImagDeriv tdksPropagatorVCDeriv
  ext δφI
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    sum_apply, smul_apply, coordProj, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Fréchet derivative over `ℝ` of `ψ^R ↦ F_{Δt}(ψ^R + i φ^I, v^C)` (`eqn:dFdphiR`). -/
theorem hasFDerivAt_tdksPropagator_real {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex ψR φI) vC)
      (tdksPropagatorRealDeriv Lmin dx dt w φR φI vC) φR := by
  simpa only [ContinuousLinearMap.comp_zero, add_zero] using
    hasFDerivAt_tdksPropagator_with_vC_real Lmin dx dt w φR φI (hasFDerivAt_const vC φR)

/-- Entrywise partial derivative `∂[F_{Δt}(φ, v^C)]_ℓ / ∂φ^R_m` (`eqn:dFdphiR`, lines 428–431). -/
theorem tdksPropagator_partial_phiR {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) (ℓ m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex ψR φI) vC)
      φR (Pi.single m 1) ℓ =
    (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
        (-Complex.I * (dt : ℂ)) *
        ((2 * interactionMatrix (J := J) Lmin dx q m * w m * φR m : ℝ) : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r) +
    (∑ q : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q m) := by
  rw [(hasFDerivAt_tdksPropagator_real Lmin dx dt w φR φI vC).fderiv,
    tdksPropagatorRealDeriv_apply]
  congr 1
  · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hV :
        effectivePotentialRealDeriv Lmin dx w φR q (Pi.single m 1) =
          2 * interactionMatrix (J := J) Lmin dx q m * w m * φR m := by
      rw [← (hasFDerivAt_effectivePotentialVec_real Lmin dx w φR φI vC q).fderiv]
      exact effectivePotentialVec_partial_phiR Lmin dx w φR φI vC q m
    rw [hV]
    ring
  · refine Finset.sum_congr rfl fun q _ ↦ sum_single_complex_right _ m

/-- Fréchet derivative over `ℝ` of `ψ^I ↦ F_{Δt}(φ^R + i ψ^I, v^C)` (`eqn:dFdphiI`). -/
theorem hasFDerivAt_tdksPropagator_imag {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR ψI) vC)
      (tdksPropagatorImagDeriv Lmin dx dt w φR φI vC) φI := by
  simpa only [ContinuousLinearMap.comp_zero, add_zero] using
    hasFDerivAt_tdksPropagator_with_vC_imag Lmin dx dt w φR φI (hasFDerivAt_const vC φI)

/-- Entrywise partial derivative `∂[F_{Δt}(φ, v^C)]_ℓ / ∂φ^I_m` (`eqn:dFdphiI`, lines 438–441). -/
theorem tdksPropagator_partial_phiI {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) (ℓ m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR ψI) vC)
      φI (Pi.single m 1) ℓ =
    (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
        (-Complex.I * (dt : ℂ)) *
        ((2 * interactionMatrix (J := J) Lmin dx q m * w m * φI m : ℝ) : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r) +
    (∑ q : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q m * Complex.I) := by
  rw [(hasFDerivAt_tdksPropagator_imag Lmin dx dt w φR φI vC).fderiv,
    tdksPropagatorImagDeriv_apply]
  congr 1
  · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hV :
        effectivePotentialImagDeriv Lmin dx w φI q (Pi.single m 1) =
          2 * interactionMatrix (J := J) Lmin dx q m * w m * φI m := by
      rw [← (hasFDerivAt_effectivePotentialVec_imag Lmin dx w φR φI vC q).fderiv]
      exact effectivePotentialVec_partial_phiI Lmin dx w φR φI vC q m
    rw [hV]
    ring
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h := sum_single_complex_right
      (fun r ↦ kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI) vC q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q r * Complex.I) m
    convert h using 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Fréchet derivative over `ℝ` of `ψ^{vC} ↦ F_{Δt}(φ, ψ^{vC})` (`adjtdks.tex`, Appendix A.4). -/
theorem hasFDerivAt_tdksPropagator_vC {J : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun ψvC : Fin (J + 1) → ℝ ↦ tdksPropagator Lmin dx dt w φ ψvC)
      (tdksPropagatorVCDeriv Lmin dx dt w φ vC) vC := by
  refine hasFDerivAt_pi'' fun ℓ ↦ ?_
  have hcoord :
      (fun ψvC : Fin (J + 1) → ℝ ↦ tdksPropagator Lmin dx dt w φ ψvC ℓ) =
      (fun ψvC : Fin (J + 1) → ℝ ↦
        ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
          (kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r * φ r) *
            Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w φ ψvC q : ℂ))) := by
    ext ψvC
    rw [tdksPropagator_apply]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hcoord]
  have hterm : ∀ (q r : Fin (J + 1)),
      HasFDerivAt
        (fun ψvC : Fin (J + 1) → ℝ ↦
          (kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r * φ r) *
            Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w φ ψvC q : ℂ)))
        ((kineticPropagator (kineticOperator J dx) dt ℓ q *
            kineticPropagator (kineticOperator J dx) dt q r * φ r) •
          ((Complex.exp (-Complex.I * (dt : ℂ) *
              (effectivePotentialVec Lmin dx w φ vC q : ℂ)) *
            (-Complex.I * (dt : ℂ))) •
            (Complex.ofRealCLM.comp (coordProj q)))) vC := by
    intro q r
    have hexp := hasFDerivAt_exp_neg_I_dt_ofReal dt
      (hasFDerivAt_effectivePotentialVec_vC Lmin dx w φ vC q)
    exact hexp.const_mul
      (kineticPropagator (kineticOperator J dx) dt ℓ q *
        kineticPropagator (kineticOperator J dx) dt q r * φ r)
  have hraw := HasFDerivAt.sum (fun q (_ : q ∈ Finset.univ) ↦
    HasFDerivAt.sum (fun r (_ : r ∈ Finset.univ) ↦ hterm q r))
  have hraw' : HasFDerivAt (fun ψvC : Fin (J + 1) → ℝ ↦
      (∑ q ∈ Finset.univ, ∑ r ∈ Finset.univ, fun ψvC : Fin (J + 1) → ℝ ↦
        (kineticPropagator (kineticOperator J dx) dt ℓ q *
          kineticPropagator (kineticOperator J dx) dt q r * φ r) *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w φ ψvC q : ℂ))) ψvC) _ vC := hraw
  simp only [Finset.sum_apply] at hraw'
  unfold tdksPropagatorVCDeriv
  simpa only [ContinuousLinearMap.proj_pi] using hraw'

/-- Entrywise partial derivative `∂[F_{Δt}(φ, v^C)]_ℓ / ∂v^C_m` (`adjtdks.tex`, Appendix A.4). -/
theorem tdksPropagator_partial_vC {J : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ)
    (ℓ m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψvC : Fin (J + 1) → ℝ ↦ tdksPropagator Lmin dx dt w φ ψvC)
      vC (Pi.single m 1) ℓ =
    ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ m *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w φ vC m : ℂ)) *
        (-Complex.I * (dt : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt m r * φ r := by
  rw [(hasFDerivAt_tdksPropagator_vC Lmin dx dt w φ vC).fderiv,
    tdksPropagatorVCDeriv_apply]
  have h := sum_single_complex_left
    (fun q ↦ ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w φ vC q : ℂ)) *
        (-Complex.I * (dt : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q r * φ r) m
  convert h using 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-! ### 4. Real Block Jacobian `J_φ F_{Δt}` (`eqn:blockjacob`) -/

/-- Upper-left `(J+1) × (J+1)` Jacobian block `∇_{φ^R} F^R_{Δt}` (`eqn:blockjacob`). -/
noncomputable def tdksJacRR {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun ℓ m ↦
    (tdksPropagatorRealDeriv Lmin dx dt w φR φI vC (Pi.single m 1) ℓ).re

/-- Upper-right `(J+1) × (J+1)` Jacobian block `∇_{φ^I} F^R_{Δt}` (`eqn:blockjacob`). -/
noncomputable def tdksJacRI {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun ℓ m ↦
    (tdksPropagatorImagDeriv Lmin dx dt w φR φI vC (Pi.single m 1) ℓ).re

/-- Lower-left `(J+1) × (J+1)` Jacobian block `∇_{φ^R} F^I_{Δt}` (`eqn:blockjacob`). -/
noncomputable def tdksJacIR {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun ℓ m ↦
    (tdksPropagatorRealDeriv Lmin dx dt w φR φI vC (Pi.single m 1) ℓ).im

/-- Lower-right `(J+1) × (J+1)` Jacobian block `∇_{φ^I} F^I_{Δt}` (`eqn:blockjacob`). -/
noncomputable def tdksJacII {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun ℓ m ↦
    (tdksPropagatorImagDeriv Lmin dx dt w φR φI vC (Pi.single m 1) ℓ).im

/-- Full `2(J+1) × 2(J+1)` block Jacobian matrix
`J_φ F_{Δt} = [[∇_{φ^R} F^R_{Δt}, ∇_{φ^I} F^R_{Δt}], [∇_{φ^R} F^I_{Δt}, ∇_{φ^I} F^I_{Δt}]]`
(`eqn:blockjacob`, lines 408–410). -/
noncomputable def tdksBlockJacobian {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  Matrix.fromBlocks
    (tdksJacRR Lmin dx dt w φR φI vC) (tdksJacRI Lmin dx dt w φR φI vC)
    (tdksJacIR Lmin dx dt w φR φI vC) (tdksJacII Lmin dx dt w φR φI vC)

/-- Continuous `ℝ`-linear real-part projection `splitReal : (ι → ℂ) →L[ℝ] (ι → ℝ)`. -/
noncomputable def splitRealCLM {ι : Type*} : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    Complex.reCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j)

/-- Continuous `ℝ`-linear imaginary-part projection `splitImag : (ι → ℂ) →L[ℝ] (ι → ℝ)`. -/
noncomputable def splitImagCLM {ι : Type*} : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    Complex.imCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j)

/-- Fréchet derivative of `ψ^R ↦ splitReal (F_{Δt}(ψ^R + i φ^I, v^C))`. -/
theorem hasFDerivAt_splitReal_tdksPropagator_real {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun ψR : Fin (J + 1) → ℝ ↦
        splitReal (tdksPropagator Lmin dx dt w (joinComplex ψR φI) vC))
      (splitRealCLM.comp (tdksPropagatorRealDeriv Lmin dx dt w φR φI vC)) φR := by
  convert splitRealCLM.hasFDerivAt.comp φR
    (hasFDerivAt_tdksPropagator_real Lmin dx dt w φR φI vC) using 1
  ext ψR j
  simp [splitRealCLM, splitReal_apply]

/-- Fréchet derivative of `ψ^I ↦ splitReal (F_{Δt}(φ^R + i ψ^I, v^C))`. -/
theorem hasFDerivAt_splitReal_tdksPropagator_imag {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun ψI : Fin (J + 1) → ℝ ↦
        splitReal (tdksPropagator Lmin dx dt w (joinComplex φR ψI) vC))
      (splitRealCLM.comp (tdksPropagatorImagDeriv Lmin dx dt w φR φI vC)) φI := by
  convert splitRealCLM.hasFDerivAt.comp φI
    (hasFDerivAt_tdksPropagator_imag Lmin dx dt w φR φI vC) using 1
  ext ψI j
  simp [splitRealCLM, splitReal_apply]

/-- Fréchet derivative of `ψ^R ↦ splitImag (F_{Δt}(ψ^R + i φ^I, v^C))`. -/
theorem hasFDerivAt_splitImag_tdksPropagator_real {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun ψR : Fin (J + 1) → ℝ ↦
        splitImag (tdksPropagator Lmin dx dt w (joinComplex ψR φI) vC))
      (splitImagCLM.comp (tdksPropagatorRealDeriv Lmin dx dt w φR φI vC)) φR := by
  convert splitImagCLM.hasFDerivAt.comp φR
    (hasFDerivAt_tdksPropagator_real Lmin dx dt w φR φI vC) using 1
  ext ψR j
  simp [splitImagCLM, splitImag_apply]

/-- Fréchet derivative of `ψ^I ↦ splitImag (F_{Δt}(φ^R + i ψ^I, v^C))`. -/
theorem hasFDerivAt_splitImag_tdksPropagator_imag {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC : Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun ψI : Fin (J + 1) → ℝ ↦
        splitImag (tdksPropagator Lmin dx dt w (joinComplex φR ψI) vC))
      (splitImagCLM.comp (tdksPropagatorImagDeriv Lmin dx dt w φR φI vC)) φI := by
  convert splitImagCLM.hasFDerivAt.comp φI
    (hasFDerivAt_tdksPropagator_imag Lmin dx dt w φR φI vC) using 1
  ext ψI j
  simp [splitImagCLM, splitImag_apply]

private theorem clm_pi_vec_mulVec {J : ℕ}
    (L : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)) (δ : Fin (J + 1) → ℝ) :
    (Matrix.of fun ℓ m ↦ L (Pi.single m 1) ℓ) *ᵥ δ = L δ := by
  ext ℓ
  have hδ : δ = ∑ m : Fin (J + 1), δ m • (Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hδ]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Action of `∇_{φ^R} F^R_{Δt}` on `δφ^R` equals the Fréchet directional derivative of
`splitReal ∘ F_{Δt}` (`eqn:blockjacob`). -/
theorem tdksJacRR_mulVec {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC δφR : Fin (J + 1) → ℝ) :
    tdksJacRR Lmin dx dt w φR φI vC *ᵥ δφR =
      fderiv ℝ
        (fun ψR : Fin (J + 1) → ℝ ↦
          splitReal (tdksPropagator Lmin dx dt w (joinComplex ψR φI) vC))
        φR δφR := by
  rw [(hasFDerivAt_splitReal_tdksPropagator_real Lmin dx dt w φR φI vC).fderiv]
  exact clm_pi_vec_mulVec
    (splitRealCLM.comp (tdksPropagatorRealDeriv Lmin dx dt w φR φI vC)) δφR

/-- Action of `∇_{φ^I} F^R_{Δt}` on `δφ^I` equals the Fréchet directional derivative of
`splitReal ∘ F_{Δt}` (`eqn:blockjacob`). -/
theorem tdksJacRI_mulVec {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC δφI : Fin (J + 1) → ℝ) :
    tdksJacRI Lmin dx dt w φR φI vC *ᵥ δφI =
      fderiv ℝ
        (fun ψI : Fin (J + 1) → ℝ ↦
          splitReal (tdksPropagator Lmin dx dt w (joinComplex φR ψI) vC))
        φI δφI := by
  rw [(hasFDerivAt_splitReal_tdksPropagator_imag Lmin dx dt w φR φI vC).fderiv]
  exact clm_pi_vec_mulVec
    (splitRealCLM.comp (tdksPropagatorImagDeriv Lmin dx dt w φR φI vC)) δφI

/-- Action of `∇_{φ^R} F^I_{Δt}` on `δφ^R` equals the Fréchet directional derivative of
`splitImag ∘ F_{Δt}` (`eqn:blockjacob`). -/
theorem tdksJacIR_mulVec {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC δφR : Fin (J + 1) → ℝ) :
    tdksJacIR Lmin dx dt w φR φI vC *ᵥ δφR =
      fderiv ℝ
        (fun ψR : Fin (J + 1) → ℝ ↦
          splitImag (tdksPropagator Lmin dx dt w (joinComplex ψR φI) vC))
        φR δφR := by
  rw [(hasFDerivAt_splitImag_tdksPropagator_real Lmin dx dt w φR φI vC).fderiv]
  exact clm_pi_vec_mulVec
    (splitImagCLM.comp (tdksPropagatorRealDeriv Lmin dx dt w φR φI vC)) δφR

/-- Action of `∇_{φ^I} F^I_{Δt}` on `δφ^I` equals the Fréchet directional derivative of
`splitImag ∘ F_{Δt}` (`eqn:blockjacob`). -/
theorem tdksJacII_mulVec {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC δφI : Fin (J + 1) → ℝ) :
    tdksJacII Lmin dx dt w φR φI vC *ᵥ δφI =
      fderiv ℝ
        (fun ψI : Fin (J + 1) → ℝ ↦
          splitImag (tdksPropagator Lmin dx dt w (joinComplex φR ψI) vC))
        φI δφI := by
  rw [(hasFDerivAt_splitImag_tdksPropagator_imag Lmin dx dt w φR φI vC).fderiv]
  exact clm_pi_vec_mulVec
    (splitImagCLM.comp (tdksPropagatorImagDeriv Lmin dx dt w φR φI vC)) δφI

/-- Combined block-Jacobian action `J_φ F_{Δt} *ᵥ [δφ^R; δφ^I]`
(`eqn:blockjacob`, lines 408–410). -/
theorem tdksBlockJacobian_mulVec {J : ℕ} (Lmin dx dt : ℝ)
    (w φR φI vC δφR δφI : Fin (J + 1) → ℝ) :
    tdksBlockJacobian Lmin dx dt w φR φI vC *ᵥ Sum.elim δφR δφI =
      Sum.elim
        (tdksJacRR Lmin dx dt w φR φI vC *ᵥ δφR +
          tdksJacRI Lmin dx dt w φR φI vC *ᵥ δφI)
        (tdksJacIR Lmin dx dt w φR φI vC *ᵥ δφR +
          tdksJacII Lmin dx dt w φR φI vC *ᵥ δφI) := by
  unfold tdksBlockJacobian
  rw [Matrix.fromBlocks_mulVec]
  rfl

/-! ### 5. Chain-Rule Gradients for Two-Step Memory Correlation Models -/

/-- Lift a real-split memory correlation potential model
`v^C(φ^R, φ^I, φ'^R, φ'^I; θ)` to complex state arguments `(φ, φ', θ)`. -/
def liftMemoryModel {J M : ℕ}
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φ φ' : Fin (J + 1) → ℂ) (θ : Fin M → ℝ) : Fin (J + 1) → ℝ :=
  vCModel (splitReal φ) (splitImag φ) (splitReal φ') (splitImag φ') θ

@[simp]
theorem liftMemoryModel_apply {J M : ℕ}
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φ φ' : Fin (J + 1) → ℂ) (θ : Fin M → ℝ) :
    liftMemoryModel vCModel φ φ' θ =
      vCModel (splitReal φ) (splitImag φ) (splitReal φ') (splitImag φ') θ := by
  unfold liftMemoryModel; rfl

/-- Fréchet derivative over `ℝ` of `ψ^R ↦ F_{Δt}(ψ^R + i φ^I, φ'^R + i φ'^I; θ)`
for a differentiable memory model `v^C`. -/
theorem hasFDerivAt_tdksMemoryPropagator_real {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φR : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψR ↦ vCModel ψR φI φ'R φ'I θ) dvC_φR φR) :
    HasFDerivAt
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex ψR φI) (joinComplex φ'R φ'I) θ)
      (tdksPropagatorRealDeriv Lmin dx dt w φR φI (vCModel φR φI φ'R φ'I θ) +
        (tdksPropagatorVCDeriv Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI φ'R φ'I θ)).comp dvC_φR) φR := by
  have heq :
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex ψR φI) (joinComplex φ'R φ'I) θ) =
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex ψR φI)
          (vCModel ψR φI φ'R φ'I θ)) := by
    ext ψR
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact hasFDerivAt_tdksPropagator_with_vC_real Lmin dx dt w φR φI hvC

/-- Entrywise partial derivative `∂[F_{Δt}(φ, φ'; θ)]_ℓ / ∂φ^R_m`
for a memory correlation potential model (`eqn:newdFdphiR`, lines 461–468). -/
theorem tdksMemoryPropagator_partial_phiR {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φR : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψR ↦ vCModel ψR φI φ'R φ'I θ) dvC_φR φR)
    (ℓ m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψR : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex ψR φI) (joinComplex φ'R φ'I) θ)
      φR (Pi.single m 1) ℓ =
    (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        (-Complex.I * (dt : ℂ)) *
        ((2 * interactionMatrix (J := J) Lmin dx q m * w m * φR m +
          dvC_φR (Pi.single m 1) q : ℝ) : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r) +
    (∑ q : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q m) := by
  rw [(hasFDerivAt_tdksMemoryPropagator_real Lmin dx dt w vCModel φR φI φ'R φ'I θ hvC).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply,
    tdksPropagatorRealDeriv_apply, tdksPropagatorVCDeriv_apply, Complex.ofReal_add]
  have hsingle : ∀ q : Fin (J + 1),
      (∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI)
              (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r *
          ((Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) r : ℂ)) =
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q m :=
    fun q ↦ sum_single_complex_right _ m
  simp_rw [hsingle]
  have hV : ∀ q : Fin (J + 1),
      effectivePotentialRealDeriv Lmin dx w φR q (Pi.single m 1) =
        2 * interactionMatrix (J := J) Lmin dx q m * w m * φR m := by
    intro q
    rw [← (hasFDerivAt_effectivePotentialVec_real Lmin dx w φR φI
      (vCModel φR φI φ'R φ'I θ) q).fderiv]
    exact effectivePotentialVec_partial_phiR Lmin dx w φR φI (vCModel φR φI φ'R φ'I θ) q m
  rw [add_right_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hV q]
  ring

/-- Fréchet derivative over `ℝ` of `ψ^I ↦ F_{Δt}(φ^R + i ψ^I, φ'^R + i φ'^I; θ)`
for a differentiable memory model `v^C`. -/
theorem hasFDerivAt_tdksMemoryPropagator_imag {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φI : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψI ↦ vCModel φR ψI φ'R φ'I θ) dvC_φI φI) :
    HasFDerivAt
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR ψI) (joinComplex φ'R φ'I) θ)
      (tdksPropagatorImagDeriv Lmin dx dt w φR φI (vCModel φR φI φ'R φ'I θ) +
        (tdksPropagatorVCDeriv Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI φ'R φ'I θ)).comp dvC_φI) φI := by
  have heq :
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR ψI) (joinComplex φ'R φ'I) θ) =
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR ψI)
          (vCModel φR ψI φ'R φ'I θ)) := by
    ext ψI
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact hasFDerivAt_tdksPropagator_with_vC_imag Lmin dx dt w φR φI hvC

/-- Entrywise partial derivative `∂[F_{Δt}(φ, φ'; θ)]_ℓ / ∂φ^I_m`
for a memory correlation potential model (`eqn:newdFdphiI`, lines 471–478). -/
theorem tdksMemoryPropagator_partial_phiI {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φI : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψI ↦ vCModel φR ψI φ'R φ'I θ) dvC_φI φI)
    (ℓ m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψI : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR ψI) (joinComplex φ'R φ'I) θ)
      φI (Pi.single m 1) ℓ =
    (∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        (-Complex.I * (dt : ℂ)) *
        ((2 * interactionMatrix (J := J) Lmin dx q m * w m * φI m +
          dvC_φI (Pi.single m 1) q : ℝ) : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r) +
    (∑ q : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q m * Complex.I) := by
  rw [(hasFDerivAt_tdksMemoryPropagator_imag Lmin dx dt w vCModel φR φI φ'R φ'I θ hvC).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply,
    tdksPropagatorImagDeriv_apply, tdksPropagatorVCDeriv_apply, Complex.ofReal_add]
  have hsingle : ∀ q : Fin (J + 1),
      (∑ r : Fin (J + 1),
        kineticPropagator (kineticOperator J dx) dt ℓ q *
          Complex.exp (-Complex.I * (dt : ℂ) *
            (effectivePotentialVec Lmin dx w (joinComplex φR φI)
              (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
          kineticPropagator (kineticOperator J dx) dt q r *
          (((Pi.single m (1 : ℝ) : Fin (J + 1) → ℝ) r : ℂ) * Complex.I)) =
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q m * Complex.I := by
    intro q
    have h := sum_single_complex_right
      (fun r ↦ kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        kineticPropagator (kineticOperator J dx) dt q r * Complex.I) m
    convert h using 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hsingle]
  have hV : ∀ q : Fin (J + 1),
      effectivePotentialImagDeriv Lmin dx w φI q (Pi.single m 1) =
        2 * interactionMatrix (J := J) Lmin dx q m * w m * φI m := by
    intro q
    rw [← (hasFDerivAt_effectivePotentialVec_imag Lmin dx w φR φI
      (vCModel φR φI φ'R φ'I θ) q).fderiv]
    exact effectivePotentialVec_partial_phiI Lmin dx w φR φI (vCModel φR φI φ'R φ'I θ) q m
  rw [add_right_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hV q]
  ring

private theorem tdksPropagator_comp_vC_partial {N J : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ) (φ : Fin (J + 1) → ℂ)
    {g : (Fin N → ℝ) → Fin (J + 1) → ℝ}
    {dg : (Fin N → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)} {x : Fin N → ℝ}
    (hg : HasFDerivAt g dg x) (ℓ : Fin (J + 1)) (m : Fin N) :
    fderiv ℝ (fun y : Fin N → ℝ ↦ tdksPropagator Lmin dx dt w φ (g y))
      x (Pi.single m 1) ℓ =
    ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w φ (g x) q : ℂ)) *
        (-Complex.I * (dt : ℂ)) * (dg (Pi.single m 1) q : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * φ r := by
  have hf := ((hasFDerivAt_tdksPropagator_vC Lmin dx dt w φ (g x)).comp x hg).fderiv
  change fderiv ℝ (fun y : Fin N → ℝ ↦ tdksPropagator Lmin dx dt w φ (g y)) x = _ at hf
  rw [hf]
  simp only [ContinuousLinearMap.comp_apply, tdksPropagatorVCDeriv_apply]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Fréchet derivative over `ℝ` of `ψ'^R ↦ F_{Δt}(φ^R + i φ^I, ψ'^R + i φ'^I; θ)`. -/
theorem hasFDerivAt_tdksMemoryPropagator_prevReal {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φ'R : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψ'R ↦ vCModel φR φI ψ'R φ'I θ) dvC_φ'R φ'R) :
    HasFDerivAt
      (fun ψ'R : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex ψ'R φ'I) θ)
      ((tdksPropagatorVCDeriv Lmin dx dt w (joinComplex φR φI)
        (vCModel φR φI φ'R φ'I θ)).comp dvC_φ'R) φ'R := by
  have heq :
      (fun ψ'R : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex ψ'R φ'I) θ) =
      (fun ψ'R : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI ψ'R φ'I θ)) := by
    ext ψ'R
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact (hasFDerivAt_tdksPropagator_vC Lmin dx dt w (joinComplex φR φI)
    (vCModel φR φI φ'R φ'I θ)).comp φ'R hvC

/-- Entrywise partial derivative `∂[F_{Δt}(φ, φ'; θ)]_ℓ / ∂φ'^{,R}_m`
(`eqn:newdFdphiprime`, line 483). -/
theorem tdksMemoryPropagator_partial_phi'R {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φ'R : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψ'R ↦ vCModel φR φI ψ'R φ'I θ) dvC_φ'R φ'R)
    (ℓ m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψ'R : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex ψ'R φ'I) θ)
      φ'R (Pi.single m 1) ℓ =
    ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        (-Complex.I * (dt : ℂ)) * (dvC_φ'R (Pi.single m 1) q : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r := by
  have heq :
      (fun ψ'R : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex ψ'R φ'I) θ) =
      (fun ψ'R : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI ψ'R φ'I θ)) := by
    ext ψ'R
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact tdksPropagator_comp_vC_partial Lmin dx dt w (joinComplex φR φI) hvC ℓ m

/-- Fréchet derivative over `ℝ` of `ψ'^I ↦ F_{Δt}(φ^R + i φ^I, φ'^R + i ψ'^I; θ)`. -/
theorem hasFDerivAt_tdksMemoryPropagator_prevImag {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φ'I : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψ'I ↦ vCModel φR φI φ'R ψ'I θ) dvC_φ'I φ'I) :
    HasFDerivAt
      (fun ψ'I : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R ψ'I) θ)
      ((tdksPropagatorVCDeriv Lmin dx dt w (joinComplex φR φI)
        (vCModel φR φI φ'R φ'I θ)).comp dvC_φ'I) φ'I := by
  have heq :
      (fun ψ'I : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R ψ'I) θ) =
      (fun ψ'I : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI φ'R ψ'I θ)) := by
    ext ψ'I
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact (hasFDerivAt_tdksPropagator_vC Lmin dx dt w (joinComplex φR φI)
    (vCModel φR φI φ'R φ'I θ)).comp φ'I hvC

/-- Entrywise partial derivative `∂[F_{Δt}(φ, φ'; θ)]_ℓ / ∂φ'^{,I}_m`
(`eqn:newdFdphiprime`, line 484). -/
theorem tdksMemoryPropagator_partial_phi'I {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_φ'I : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ψ'I ↦ vCModel φR φI φ'R ψ'I θ) dvC_φ'I φ'I)
    (ℓ m : Fin (J + 1)) :
    fderiv ℝ
      (fun ψ'I : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R ψ'I) θ)
      φ'I (Pi.single m 1) ℓ =
    ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        (-Complex.I * (dt : ℂ)) * (dvC_φ'I (Pi.single m 1) q : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r := by
  have heq :
      (fun ψ'I : Fin (J + 1) → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R ψ'I) θ) =
      (fun ψ'I : Fin (J + 1) → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI φ'R ψ'I θ)) := by
    ext ψ'I
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact tdksPropagator_comp_vC_partial Lmin dx dt w (joinComplex φR φI) hvC ℓ m

/-- Fréchet derivative over `ℝ` of `ϑ ↦ F_{Δt}(φ^R + i φ^I, φ'^R + i φ'^I; ϑ)`. -/
theorem hasFDerivAt_tdksMemoryPropagator_theta {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_θ : (Fin M → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ϑ ↦ vCModel φR φI φ'R φ'I ϑ) dvC_θ θ) :
    HasFDerivAt
      (fun ϑ : Fin M → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R φ'I) ϑ)
      ((tdksPropagatorVCDeriv Lmin dx dt w (joinComplex φR φI)
        (vCModel φR φI φ'R φ'I θ)).comp dvC_θ) θ := by
  have heq :
      (fun ϑ : Fin M → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R φ'I) ϑ) =
      (fun ϑ : Fin M → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI φ'R φ'I ϑ)) := by
    ext ϑ
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact (hasFDerivAt_tdksPropagator_vC Lmin dx dt w (joinComplex φR φI)
    (vCModel φR φI φ'R φ'I θ)).comp θ hvC

/-- Entrywise partial derivative `∂[F_{Δt}(φ, φ'; θ)]_ℓ / ∂θ_m`
(`adjtdks.tex`, Appendix A.4, line 492). -/
theorem tdksMemoryPropagator_partial_theta {J M : ℕ} (Lmin dx dt : ℝ)
    (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →
      (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) → (Fin M → ℝ) → Fin (J + 1) → ℝ)
    (φR φI φ'R φ'I : Fin (J + 1) → ℝ) (θ : Fin M → ℝ)
    {dvC_θ : (Fin M → ℝ) →L[ℝ] (Fin (J + 1) → ℝ)}
    (hvC : HasFDerivAt (fun ϑ ↦ vCModel φR φI φ'R φ'I ϑ) dvC_θ θ)
    (ℓ : Fin (J + 1)) (m : Fin M) :
    fderiv ℝ
      (fun ϑ : Fin M → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R φ'I) ϑ)
      θ (Pi.single m 1) ℓ =
    ∑ q : Fin (J + 1), ∑ r : Fin (J + 1),
      kineticPropagator (kineticOperator J dx) dt ℓ q *
        Complex.exp (-Complex.I * (dt : ℂ) *
          (effectivePotentialVec Lmin dx w (joinComplex φR φI)
            (vCModel φR φI φ'R φ'I θ) q : ℂ)) *
        (-Complex.I * (dt : ℂ)) * (dvC_θ (Pi.single m 1) q : ℂ) *
        kineticPropagator (kineticOperator J dx) dt q r * joinComplex φR φI r := by
  have heq :
      (fun ϑ : Fin M → ℝ ↦
        tdksMemoryPropagator Lmin dx dt w (liftMemoryModel vCModel)
          (joinComplex φR φI) (joinComplex φ'R φ'I) ϑ) =
      (fun ϑ : Fin M → ℝ ↦
        tdksPropagator Lmin dx dt w (joinComplex φR φI)
          (vCModel φR φI φ'R φ'I ϑ)) := by
    ext ϑ
    simp [tdksMemoryPropagator_def]
  rw [heq]
  exact tdksPropagator_comp_vC_partial Lmin dx dt w (joinComplex φR φI) hvC ℓ m

end Papers.arxiv_2112_07067
