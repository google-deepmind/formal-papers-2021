module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.WeylOperators

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Stone Generator, Boson Vacuum, and Coherent States

This module formalizes the Stone generator formula for `weylOp`, the $n$-mode Fock vacuum state
`vacuumState n`, coherent states $\vert W(\mathbf{m})\Omega\rangle$, the coherent-state
annihilation eigenvalue equation (Eq. 2.4), and the Fock-space verification of the Gaussian
characteristic function formula (Eq. 2.17) from Section 2 of K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».hasDerivAt_weylOp_smul`: Stone generator identity
  $\left.\frac{d}{dt}\right|_{t=0} W(t\mathbf{u})\psi = (a^\dagger(\mathbf{u}) -
  a(\mathbf{u}))\psi$ (Eq. 2.1, 2.8, 2.14).
* `Papers.«arxiv-2102.06708».coeFn_vacuumState`, `Papers.«arxiv-2102.06708».norm_vacuumState`,
  `Papers.«arxiv-2102.06708».coherentState`, `Papers.«arxiv-2102.06708».norm_coherentState`:
  Fock vacuum and coherent states in `BosonFockSpace n`.
* `Papers.«arxiv-2102.06708».annihilateOp_weylOp_vacuum`: Eq. (2.4) coherent-state eigenvalue
  identity $a(\mathbf{u})(W(\mathbf{m})\Omega) = \langle \mathbf{u} \vert \mathbf{m} \rangle
  W(\mathbf{m})\Omega$.
* `Papers.«arxiv-2102.06708».inner_vacuumState_weylUnitary_vacuumState`,
  `Papers.«arxiv-2102.06708».inner_coherentState_weylUnitary`: Fock-space characteristic functions
  of the vacuum and coherent states (Eq. 2.17).

## Source correspondence

* Section 2, Eq. (2.1), (2.4), (2.8), (2.14), (2.17)–(2.18): all declarations above.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Stone generator of the one-parameter Weyl group -/

/-- **Stone generator formula** (Eq. 2.1, 2.8, 2.14): for any differentiable wavefunction
$\psi : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{C}$,
$\left.\frac{d}{dt}\right|_{t=0} W(t\mathbf{u})\psi(\xi) =
(a^\dagger(\mathbf{u}) - a(\mathbf{u}))\psi(\xi)$. -/
theorem hasDerivAt_weylOp_smul (u : Fin n → ℂ) {ψ : (Fin n → ℝ) → ℂ} {ξ : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ ξ) :
    HasDerivAt (fun t : ℝ ↦ weylOp (t • u) ψ ξ)
      (createOp u ψ ξ - annihilateOp u ψ ξ) 0 := by
  let θ : ℝ → ℂ := fun t ↦
    Complex.I * ((t * (Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k) -
      t ^ 2 * ∑ k : Fin n, (u k).re * (u k).im : ℝ) : ℂ)
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hθ : HasDerivAt θ
      (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k : ℝ) : ℂ)) 0 := by
    have hr : HasDerivAt (fun t : ℝ ↦ t * (Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k) -
        t ^ 2 * ∑ k : Fin n, (u k).re * (u k).im)
        (Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t * (Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k))
          (Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ∑ k : Fin n, (u k).re * (u k).im) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _
      simpa using hd1.fun_sub hd2
    simpa [θ] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (θ t))
      (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k : ℝ) : ℂ)) 0 := by
    simpa [hθ0] using hθ.cexp
  let g : ℝ → (Fin n → ℝ) := fun t k ↦ ξ k - t * (Real.sqrt 2 * (u k).re)
  have hg0 : g 0 = ξ := by
    ext k
    simp [g]
  have hg : HasDerivAt g (fun k ↦ -(Real.sqrt 2 * (u k).re)) 0 := by
    rw [hasDerivAt_pi]
    intro k
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.sqrt 2 * (u k).re)).const_sub (ξ k)
  have hψg : HasDerivAt (fun t : ℝ ↦ ψ (g t))
      (fderiv ℝ ψ ξ (fun k ↦ -(Real.sqrt 2 * (u k).re))) 0 := by
    have hf : HasFDerivAt ψ (fderiv ℝ ψ ξ) (g 0) := by
      rw [hg0]
      exact hψ.hasFDerivAt
    simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hg
  have hprod := hexp.mul hψg
  have hfun : ((fun t : ℝ ↦ Complex.exp (θ t)) * (fun t : ℝ ↦ ψ (g t))) =
      fun t : ℝ ↦ weylOp (t • u) ψ ξ := by
    ext t
    simp only [Pi.mul_apply, weylOp_def, θ, g, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    congr 2
    · refine congrArg (Complex.I * Complex.ofReal ·) ?_
      simp only [Finset.mul_sum]
      refine congr_arg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> ring
    · ext k
      ring
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hlin :
      fderiv ℝ ψ ξ (fun k : Fin n ↦ -(Real.sqrt 2 * (u k).re)) =
        -((Real.sqrt 2 : ℝ) : ℂ) * ∑ k : Fin n, ((u k).re : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) := by
    have hsum : (fun k : Fin n ↦ -(Real.sqrt 2 * (u k).re)) =
        ∑ k : Fin n, (-(Real.sqrt 2 * (u k).re)) • Pi.single k (1 : ℝ) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hjk.symm, mul_zero]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    rw [hsum, map_sum]
    simp only [map_smul, Complex.real_smul, Finset.mul_sum, Complex.ofReal_neg,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hg0, hθ0, Complex.exp_zero, one_mul, hlin, createOp_sub_annihilateOp_eq]
  ring

/-! ### 2. Fock vacuum, coherent states, and characteristic functions (Eq. 2.4, 2.16) -/

/-- Pointwise representative of `vacuumState n`. -/
theorem coeFn_vacuumState (n : ℕ) :
    ⇑(vacuumState n) =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)]
      fun ξ : Fin n → ℝ ↦ ((∏ k : Fin n, TauCeti.hermiteFunction 0 (ξ k) : ℝ) : ℂ) := by
  rw [vacuumState_def, fockBasis_def]
  filter_upwards [TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) 0] with ξ hξ
  rw [hξ]
  simp

@[simp]
theorem norm_vacuumState (n : ℕ) : ‖vacuumState n‖ = 1 := by
  rw [vacuumState_def, fockBasis_def]
  exact (TauCeti.hermiteFunctionPiBasis ℂ (Fin n)).orthonormal.norm_eq_one 0

/-- The coherent state $\vert W(\mathbf{m})\Omega \rangle \in \mathrm{BosonFockSpace}\,n$
(Section 2, lines 90–96). -/
def coherentState (m : Fin n → ℂ) : BosonFockSpace n :=
  weylUnitary m (vacuumState n)

theorem coherentState_def (m : Fin n → ℂ) :
    coherentState m = weylUnitary m (vacuumState n) := by rfl

@[simp]
theorem norm_coherentState (m : Fin n → ℂ) : ‖coherentState m‖ = 1 := by
  rw [coherentState_def, (weylUnitary m).norm_map, norm_vacuumState]

/-- **Equation (2.4) eigenvalue identity**: on the coherent state wavefunction
$W(\mathbf{m})\Omega$, $a(\mathbf{u})(W(\mathbf{m})\Omega) = \langle \mathbf{u} \vert \mathbf{m}
\rangle W(\mathbf{m})\Omega$. -/
theorem annihilateOp_weylOp_vacuum (u m : Fin n → ℂ) (ξ : Fin n → ℝ) :
    annihilateOp u (weylOp m (fun η : Fin n → ℝ ↦
      ((∏ k : Fin n, TauCeti.hermiteFunction 0 (η k) : ℝ) : ℂ))) ξ =
      diracInner u m *
        weylOp m (fun η : Fin n → ℝ ↦
          ((∏ k : Fin n, TauCeti.hermiteFunction 0 (η k) : ℝ) : ℂ)) ξ := by
  let c : ℂ := ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℝ) ^ n
  let E : (Fin n → ℝ) → ℂ := fun η ↦
    Complex.exp
      (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (m k).im * η k -
        ∑ k : Fin n, (m k).re * (m k).im : ℝ) : ℂ) -
        ((∑ k : Fin n, (η k - Real.sqrt 2 * (m k).re) ^ 2 / 2 : ℝ) : ℂ))
  have hfun :
      weylOp m (fun η : Fin n → ℝ ↦
        ((∏ k : Fin n, TauCeti.hermiteFunction 0 (η k) : ℝ) : ℂ)) =
      fun η ↦ c * E η := by
    ext η
    simp only [weylOp_def, TauCeti.hermiteFunction_zero, div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_exp]
    simp only [E, c]
    rw [← mul_assoc, mul_comm (Complex.exp _ * Complex.exp _), ← Complex.exp_add]
    congr 2
    push_cast
    simp only [Finset.sum_neg_distrib, div_eq_mul_inv]
    ring
  have hderiv (k : Fin n) :
      fderiv ℝ E ξ (Pi.single k 1) =
        (Complex.I * ((Real.sqrt 2 * (m k).im : ℝ) : ℂ) -
          ((ξ k - Real.sqrt 2 * (m k).re : ℝ) : ℂ)) * E ξ := by
    let φ : (Fin n → ℝ) → ℂ := fun η ↦
      Complex.I * ((Real.sqrt 2 * ∑ j : Fin n, (m j).im * η j -
        ∑ j : Fin n, (m j).re * (m j).im : ℝ) : ℂ) -
        ((∑ j : Fin n, (η j - Real.sqrt 2 * (m j).re) ^ 2 / 2 : ℝ) : ℂ)
    let L₁ : (Fin n → ℝ) →L[ℝ] ℝ :=
      Real.sqrt 2 • ∑ j : Fin n, (m j).im • ContinuousLinearMap.proj j
    let L₂ : (Fin n → ℝ) →L[ℝ] ℝ :=
      ∑ j : Fin n, (ξ j - Real.sqrt 2 * (m j).re) • ContinuousLinearMap.proj j
    have hL₁ : HasFDerivAt (fun η : Fin n → ℝ ↦
        Real.sqrt 2 * ∑ j : Fin n, (m j).im * η j - ∑ j : Fin n, (m j).re * (m j).im)
        L₁ ξ := by
      have hs : HasFDerivAt (∑ j : Fin n, fun η : Fin n → ℝ ↦ (m j).im * η j)
          (∑ j : Fin n, (m j).im • ContinuousLinearMap.proj j) ξ :=
        HasFDerivAt.sum fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt).const_mul _
      have hs' : HasFDerivAt (fun η : Fin n → ℝ ↦ ∑ j : Fin n, (m j).im * η j)
          (∑ j : Fin n, (m j).im •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) ξ := by
        convert hs
        simp [Finset.sum_apply]
      simpa [L₁] using (hs'.const_mul (Real.sqrt 2)).sub_const (∑ j : Fin n, (m j).re * (m j).im)
    have hL₂ : HasFDerivAt (fun η : Fin n → ℝ ↦
        ∑ j : Fin n, (η j - Real.sqrt 2 * (m j).re) ^ 2 / 2) L₂ ξ := by
      have hj (j : Fin n) :
          HasFDerivAt (fun η : Fin n → ℝ ↦ (η j - Real.sqrt 2 * (m j).re) ^ 2 / 2)
            ((ξ j - Real.sqrt 2 * (m j).re) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) ξ := by
        have hlin : HasFDerivAt (fun η : Fin n → ℝ ↦ η j - Real.sqrt 2 * (m j).re)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) ξ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.sub_const _
        have hsq := (hlin.pow 2).mul_const ((2 : ℝ)⁻¹)
        refine hsq.congr_fderiv ?_
        ext v
        simp [smul_eq_mul]
        ring
      have hs := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun j _ ↦ hj j
      convert hs
      simp [Finset.sum_apply]
    have hφ : HasFDerivAt φ
        (Complex.I • (Complex.ofRealCLM.comp L₁) - Complex.ofRealCLM.comp L₂) ξ :=
      ((Complex.ofRealCLM.hasFDerivAt.comp ξ hL₁).const_mul Complex.I).sub
        (Complex.ofRealCLM.hasFDerivAt.comp ξ hL₂)
    have hE : HasFDerivAt E (E ξ • (Complex.I • (Complex.ofRealCLM.comp L₁) -
        Complex.ofRealCLM.comp L₂)) ξ := by
      simpa [E, φ, mul_comm] using hφ.cexp
    rw [hE.fderiv]
    simp only [smul_apply, smul_eq_mul, sub_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, L₁, L₂, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply]
    have hsum1 :
        ∑ x : Fin n, (m x).im * (Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ) x) =
          (m k).im := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have hsum2 :
        ∑ x : Fin n,
          (ξ x - Real.sqrt 2 * (m x).re) * (Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ) x) =
        ξ k - Real.sqrt 2 * (m k).re := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    rw [hsum1, hsum2]
    push_cast
    ring
  rw [hfun, annihilateOp_def]
  have hfderiv (k : Fin n) :
      fderiv ℝ (fun η ↦ c * E η) ξ (Pi.single k 1) =
        c * ((Complex.I * ((Real.sqrt 2 * (m k).im : ℝ) : ℂ) -
          ((ξ k - Real.sqrt 2 * (m k).re : ℝ) : ℂ)) * E ξ) := by
    have hdiff : DifferentiableAt ℝ E ξ := by
      have hφ : DifferentiableAt ℝ (fun η : Fin n → ℝ ↦
          Complex.I * ((Real.sqrt 2 * ∑ j : Fin n, (m j).im * η j -
            ∑ j : Fin n, (m j).re * (m j).im : ℝ) : ℂ) -
            ((∑ j : Fin n, (η j - Real.sqrt 2 * (m j).re) ^ 2 / 2 : ℝ) : ℂ)) ξ := by
        fun_prop
      exact hφ.cexp
    rw [fderiv_const_mul hdiff, smul_apply, smul_eq_mul, hderiv]
  simp_rw [hfderiv]
  have hterm (k : Fin n) :
      star (u k) * ((ξ k : ℂ) * (c * E ξ) +
        c * ((Complex.I * ((Real.sqrt 2 * (m k).im : ℝ) : ℂ) -
          ((ξ k - Real.sqrt 2 * (m k).re : ℝ) : ℂ)) * E ξ)) =
        ((Real.sqrt 2 : ℝ) : ℂ) * (star (u k) * m k * (c * E ξ)) := by
    push_cast
    conv_rhs => rw [← Complex.re_add_im (m k)]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'), one_mul,
    ← diracInner_def]

private theorem integral_vacuum_weylOp_one (z : ℂ) :
    ∫ x : ℝ, (TauCeti.hermiteFunction 0 x : ℂ) *
        (Complex.exp (Complex.I * ((Real.sqrt 2 * z.im * x - z.re * z.im : ℝ) : ℂ)) *
          (TauCeti.hermiteFunction 0 (x - Real.sqrt 2 * z.re) : ℂ)) =
      Complex.exp (-(1 / 2 : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)) := by
  let normC : ℂ := ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹
  have hrewrite (x : ℝ) :
      (TauCeti.hermiteFunction 0 x : ℂ) *
          (Complex.exp (Complex.I * ((Real.sqrt 2 * z.im * x - z.re * z.im : ℝ) : ℂ)) *
            (TauCeti.hermiteFunction 0 (x - Real.sqrt 2 * z.re) : ℂ)) =
        normC * Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 +
          (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) + ((Real.sqrt 2 * z.re : ℝ) : ℂ)) *
            (x : ℂ) +
          (-((z.re ^ 2 : ℝ) : ℂ) - Complex.I * ((z.re * z.im : ℝ) : ℂ))) := by
    simp only [TauCeti.hermiteFunction_zero, Complex.ofReal_div, Complex.ofReal_exp]
    have hnorm : ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)⁻¹ = normC := by
      dsimp only [normC]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      Complex.exp ((-(x ^ 2 / 2) : ℝ) : ℂ) / (Real.sqrt (Real.sqrt Real.pi) : ℝ) *
          (Complex.exp (Complex.I * ↑(Real.sqrt 2 * z.im * x - z.re * z.im)) *
            (Complex.exp ((-((x - Real.sqrt 2 * z.re) ^ 2 / 2) : ℝ) : ℂ) /
              (Real.sqrt (Real.sqrt Real.pi) : ℝ)))
        = normC * (Complex.exp ((-(x ^ 2 / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ↑(Real.sqrt 2 * z.im * x - z.re * z.im)) *
              Complex.exp ((-((x - Real.sqrt 2 * z.re) ^ 2 / 2) : ℝ) : ℂ))) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← hnorm]
          ring
      _ = normC * Complex.exp ((-(x ^ 2 / 2) : ℝ) +
            Complex.I * ↑(Real.sqrt 2 * z.im * x - z.re * z.im) +
            (-((x - Real.sqrt 2 * z.re) ^ 2 / 2) : ℝ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          ring_nf
      _ = _ := by
          congr 2
          push_cast
          have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
            rw [← Complex.ofReal_pow, sq, hsq]
            norm_num
          linear_combination -((z.re : ℂ) ^ 2 / 2) * h2
  simp_rw [hrewrite, MeasureTheory.integral_const_mul]
  rw [integral_cexp_quadratic (by norm_num)]
  have hpi : ((Real.pi / -(-1 : ℂ)) ^ (1 / 2 : ℂ)) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / -(-1 : ℂ) = (Real.pi : ℂ) := by ring
    have h2 : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
  rw [hpi, show normC = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ from rfl, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'), one_mul]
  congr 1
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, sq, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination
    ((z.re : ℂ) * Complex.I * (z.im : ℂ) / 2 + (z.re : ℂ) ^ 2 / 4 +
      Complex.I ^ 2 * (z.im : ℂ) ^ 2 / 4) * hsq + (z.im : ℂ) ^ 2 / 2 * hI

/-- Vacuum expectation value of the Weyl unitary operator:
$\langle \Omega \vert W(\mathbf{u}) \vert \Omega \rangle =
\exp\left(-\frac{1}{2}\sum_{k=1}^n |u_k|^2\right)$. -/
theorem inner_vacuumState_weylUnitary_vacuumState (u : Fin n → ℂ) :
    ⟪vacuumState n, weylUnitary u (vacuumState n)⟫_ℂ =
      Complex.exp (-(1 / 2 : ℂ) *
        ∑ k : Fin n, (((u k).re ^ 2 + (u k).im ^ 2 : ℝ) : ℂ)) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hinner :
      ⟪vacuumState n, weylUnitary u (vacuumState n)⟫_ℂ =
        ∫ ξ : Fin n → ℝ,
          ∏ k : Fin n,
            (TauCeti.hermiteFunction 0 (ξ k) : ℂ) *
              (Complex.exp (Complex.I *
                ((Real.sqrt 2 * (u k).im * ξ k - (u k).re * (u k).im : ℝ) : ℂ)) *
                (TauCeti.hermiteFunction 0 (ξ k - Real.sqrt 2 * (u k).re) : ℂ)) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hmp :
        MeasurePreserving (fun ξ : Fin n → ℝ ↦ fun k ↦ ξ k - Real.sqrt 2 * (u k).re) μ μ :=
      MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
        (fun _ : Fin n ↦ (volume : Measure ℝ))
        (f := fun k x ↦ x - Real.sqrt 2 * (u k).re)
        fun k ↦ MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * (u k).re)
    have hT := hmp.quasiMeasurePreserving.tendsto_ae.eventually (coeFn_vacuumState n)
    filter_upwards [coeFn_vacuumState n, coeFn_weylUnitary u (vacuumState n), hT]
      with ξ hvac hweyl hshift
    rw [hweyl, weylOp_def, hvac, hshift, RCLike.inner_apply, starRingEnd_apply, star_def,
      Complex.conj_ofReal]
    have hexp :
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k -
          ∑ k : Fin n, (u k).re * (u k).im : ℝ) : ℂ)) =
        ∏ k : Fin n, Complex.exp (Complex.I * ((Real.sqrt 2 * (u k).im * ξ k -
          (u k).re * (u k).im : ℝ) : ℂ)) := by
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1
      simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      ext x
      ring
    have hprod_comm :
        (∏ k : Fin n, (TauCeti.hermiteFunction 0 (ξ k) : ℂ)) *
          ((∏ k : Fin n, Complex.exp (Complex.I * ((Real.sqrt 2 * (u k).im * ξ k -
              (u k).re * (u k).im : ℝ) : ℂ))) *
            ∏ k : Fin n, (TauCeti.hermiteFunction 0 (ξ k - Real.sqrt 2 * (u k).re) : ℂ)) =
        ∏ k : Fin n,
          (TauCeti.hermiteFunction 0 (ξ k) : ℂ) *
            (Complex.exp (Complex.I * ((Real.sqrt 2 * (u k).im * ξ k -
              (u k).re * (u k).im : ℝ) : ℂ)) *
              (TauCeti.hermiteFunction 0 (ξ k - Real.sqrt 2 * (u k).re) : ℂ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [Complex.ofReal_prod]
    rw [mul_comm _ (∏ k : Fin n, (TauCeti.hermiteFunction 0 (ξ k) : ℂ)), ← mul_assoc, hexp,
      mul_assoc, hprod_comm]
  rw [hinner]
  dsimp only [μ]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun k (x : ℝ) ↦ (TauCeti.hermiteFunction 0 x : ℂ) *
      (Complex.exp (Complex.I *
        ((Real.sqrt 2 * (u k).im * x - (u k).re * (u k).im : ℝ) : ℂ)) *
        (TauCeti.hermiteFunction 0 (x - Real.sqrt 2 * (u k).re) : ℂ)))]
  simp_rw [integral_vacuum_weylOp_one, ← Complex.exp_sum, Finset.mul_sum]

/-- **Equation (2.17) on Fock space**: for any coherent state $\vert W(\mathbf{m})\Omega\rangle$,
its quantum characteristic function $\langle W(\mathbf{m})\Omega \vert W(\mathbf{u}) \vert
W(\mathbf{m})\Omega \rangle$ equals `charFun (coherentGaussianState m) u`. -/
theorem inner_coherentState_weylUnitary (m u : Fin n → ℂ) :
    ⟪coherentState m, weylUnitary u (coherentState m)⟫_ℂ =
      charFun (coherentGaussianState m) u := by
  have hadj : ⟪weylUnitary m (vacuumState n), weylUnitary u (weylUnitary m (vacuumState n))⟫_ℂ =
      ⟪vacuumState n, weylUnitary (-m) (weylUnitary u (weylUnitary m (vacuumState n)))⟫_ℂ := by
    calc
      ⟪weylUnitary m (vacuumState n), weylUnitary u (weylUnitary m (vacuumState n))⟫_ℂ
        = ⟪(weylUnitary m).toLinearIsometry.toContinuousLinearMap (vacuumState n),
            weylUnitary u (weylUnitary m (vacuumState n))⟫_ℂ := rfl
      _ = ⟪vacuumState n,
            ContinuousLinearMap.adjoint (weylUnitary m).toLinearIsometry.toContinuousLinearMap
              (weylUnitary u (weylUnitary m (vacuumState n)))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪vacuumState n, weylUnitary (-m) (weylUnitary u (weylUnitary m (vacuumState n)))⟫_ℂ := by
          rw [adjoint_weylUnitary]
          rfl
  rw [coherentState_def, hadj, weylUnitary_comp, inner_smul_right,
    weylUnitary_comp, inner_smul_right, inner_vacuumState_weylUnitary_vacuumState]
  have hadd : -m + u + m = u := by abel
  have hω : symplecticForm (-m) u + symplecticForm (-m + u) m = 2 * symplecticForm u m := by
    rw [symplecticForm_add_left, show symplecticForm (-m) m = 0 by
      simpa using symplecticForm_smul_left (-1 : ℝ) m m, zero_add]
    have hneg : (-m) = (-1 : ℝ) • m := by ext k ; simp
    rw [hneg, symplecticForm_smul_left, symplecticForm_comm m u]
    ring
  rw [hadd, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have hexp_eq :
      -Complex.I * (symplecticForm (-m) u : ℂ) + -Complex.I * (symplecticForm (-m + u) m : ℂ) +
        -(1 / 2 : ℂ) * ∑ k : Fin n, (((u k).re ^ 2 + (u k).im ^ 2 : ℝ) : ℂ) =
      charExponent (coherentGaussianState m) u := by
    have hωC :
        -Complex.I * (symplecticForm (-m) u : ℂ) + -Complex.I * (symplecticForm (-m + u) m : ℂ) =
        -Complex.I * ((2 * symplecticForm u m : ℝ) : ℂ) := by
      have hcast := congrArg (fun r : ℝ ↦ -Complex.I * (r : ℂ)) hω
      simpa [mul_add] using hcast
    rw [hωC, charExponent_def, coherentGaussianState_mean, coherentGaussianState_cov]
    have hq : quadVar ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) u =
        (1 / 2 : ℝ) * ∑ k : Fin n, ((u k).re ^ 2 + (u k).im ^ 2) := by
      simp only [quadVar_def, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
        Fintype.sum_sum_type, toRealPhase_inl, toRealPhase_inr, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hq]
    push_cast
    ring
  rw [charFun_def, hexp_eq]

end Papers.arxiv_2102_06708
