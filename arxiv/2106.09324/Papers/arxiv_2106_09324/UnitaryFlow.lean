module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Sowa, J. Fransson, "Solving the
   Bose-Hubbard model in new ways", arXiv:2106.09324 (v3), https://arxiv.org/abs/2106.09324,
   DOI: https://doi.org/10.22331/q-2022-06-02-728. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2106_09324.BoseHubbardMatrix
public import Papers.arxiv_2106_09324.BoseHubbardSectors
public import Papers.arxiv_2106_09324.KastrupModel
public import Papers.arxiv_2106_09324.PositiveRationalsFourier

/-!
# Unitary Flows on Fock Space and Invariance of the Bose-Hubbard Model

This module formalizes Subsection 4.3 (`Subsection_flow`, `U_tau_flow`, `shift_flow`, lines
492–510) and the phase-invariance remark in Subsection 3.1 (line 256) of A. P. Sowa and
J. Fransson, *Solving the Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`), under standard
Lean axioms.

## Main declarations

* `flowDualTorus`, `flowDualTorusTheta`: dual-torus one-parameter flow characters
  $\tau \mapsto \chi_{\tau\vec{\nu}}$ and angle-parametrized characters
  $p \mapsto p^{i \theta_p \tau}$.
* `unitaryFlow`, `unitaryFlowTheta`, `unitaryFlowCore`: diagonal unitary automorphisms
  $\sigma_\tau$ on `ArithmeticHilbert` and `ArithmeticCore`, together with strong continuity
  (`continuous_unitaryFlow_orbit`, `continuous_unitaryFlowTheta_orbit`) and prime-mode /
  single-particle uniqueness (`posRatChar_eq_of_primes`, `unitaryFlow_determined_by_primes`,
  `unitaryFlow_eq_of_kParticleOne`).
* `leftTranslateLp_mem_heckeProductSubspace`, `heckeSubspaceEquivArithmetic_unitaryFlow_inv`,
  `fourierPosRatEquiv_symm_leftTranslateLp_flow`,
  `fourierTransformConj_symm_leftTranslateLp_arith`,
  `flow_sign_discrepancy_counterexample`: Hecke subspace invariance, Fourier-dual realizations
  under both (`FT_def2`) and (`FT_def1`), and the line 500 vs line 505 sign discrepancy.
* `bhFlowCore`, `bhFlowEntry`, `rowSupport_bhFlowCore_eq`, `unitaryFlowOnKParticle`,
  `bhFlowOnKParticle`, `spectrum_bhFlowOnKParticle`, `spectrum_bhFlowOnKParticle_one`,
  `inner_unitaryFlowCore_totalNumberCore`, `bhFlowCore_eigenvector_iff`,
  `trace_exp_diagPhase_conj`: conjugated Hamiltonian $\mathcal{H}_\tau = \sigma_\tau^\dagger
  \mathcal{H} \sigma_\tau$, phase-drift/sparsity invariance, $k$-particle spectral invariance,
  $\langle \hat{N} \rangle$ expectation invariance, and finite-matrix diagonal phase conjugation
  invariance of $\mathrm{trace}(\exp(-\beta \cdot))$.

## Source correspondence

Corresponds to Subsection 4.3 (`Subsection_flow`, `U_tau_flow`, `shift_flow`, lines 492–510) and
Subsection 3.1 (line 256) of `Bose-Hubbard_NT_Quanta_onecolumn.tex` (`arXiv:2106.09324v3`).
Although line 494 writes $\tau \in \mathbb{R}_+$, the dual-torus character flow extends naturally
to a strongly continuous one-parameter unitary group over all $\tau \in \mathbb{R}$.

## Formalization Notes

Under the direct-character Fourier convention (`FT_def2`, `fourierPosRatEquiv`), the dual torus
shift $\vec{\mu} \mapsto \vec{\mu} - \tau\vec{\nu}$ (`PontryaginDual.leftTranslateLp`)
multiplies arithmetic coordinates by $\exp(-2\pi i \tau \vec{a}\cdot\vec{\nu})$ (line 500), which
corresponds to $\sigma_\tau^\dagger = \mathrm{unitaryFlow}\,\chi^{-1}$ rather than
$\sigma_\tau = \mathrm{unitaryFlow}\,\chi$. The positive-exponent form $\prod_p p^{i a_p(n)
\theta_p \tau}$ in Eq. (`shift_flow`, line 505) comes from the conjugate-character Fourier
convention (`FT_def1`, `fourierTransformConj`), as witnessed by
`flow_sign_discrepancy_counterexample` at $\nu_2 = 1/4, \tau = 1, n = 2$ ($-i \ne i$).
-/

public section

namespace Papers.arxiv_2106_09324

open Complex Filter MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

/-! ### 1. Dual-Torus Flow Characters and Diagonal Unitary Operators -/

section DualTorusFlows

/-- One-parameter flow on the dual torus $\widehat{\mathbb{Q}}_+$ along frequency weights
$\nu : \mathcal{P} \to \mathbb{R}$, given by $p \mapsto \exp(2\pi i \tau \nu_p)$. -/
noncomputable def flowDualTorus (ν : Nat.Primes → ℝ) (τ : ℝ) : DualTorus :=
  fun p ↦ Circle.exp (2 * Real.pi * (τ * ν p))

theorem flowDualTorus_def :
    flowDualTorus = fun (ν : Nat.Primes → ℝ) (τ : ℝ) (p : Nat.Primes) ↦
      Circle.exp (2 * Real.pi * (τ * ν p)) := by rfl

@[simp]
theorem flowDualTorus_apply (ν : Nat.Primes → ℝ) (τ : ℝ) (p : Nat.Primes) :
    flowDualTorus ν τ p = Circle.exp (2 * Real.pi * (τ * ν p)) := by rfl

@[simp]
theorem flowDualTorus_zero (ν : Nat.Primes → ℝ) : flowDualTorus ν 0 = 1 := by
  ext p; simp

theorem flowDualTorus_add (ν : Nat.Primes → ℝ) (τ₁ τ₂ : ℝ) :
    flowDualTorus ν (τ₁ + τ₂) = flowDualTorus ν τ₁ * flowDualTorus ν τ₂ := by
  refine funext fun p ↦ ?_
  simp only [flowDualTorus_apply, Pi.mul_apply, ← Circle.exp_add]
  exact congrArg Circle.exp (by ring)

theorem flowDualTorus_neg (ν : Nat.Primes → ℝ) (τ : ℝ) :
    flowDualTorus ν (-τ) = (flowDualTorus ν τ)⁻¹ := by
  refine funext fun p ↦ ?_
  simp only [flowDualTorus_apply, Pi.inv_apply, ← Circle.exp_neg]
  exact congrArg Circle.exp (by ring)

theorem continuous_flowDualTorus (ν : Nat.Primes → ℝ) : Continuous (flowDualTorus ν) :=
  continuous_pi fun _ ↦
    Circle.exp.continuous.comp (continuous_const.mul (continuous_id.mul continuous_const))

/-- Angle-parametrized one-parameter flow on $\widehat{\mathbb{Q}}_+$, sending
$p \mapsto p^{i \theta_p \tau} = \exp(i \tau \theta_p \log p)$. -/
noncomputable def flowDualTorusTheta (θ : Nat.Primes → ℝ) (τ : ℝ) : DualTorus :=
  dualTorusCharOfTheta (fun p ↦ τ * θ p)

theorem flowDualTorusTheta_def :
    flowDualTorusTheta = fun (θ : Nat.Primes → ℝ) (τ : ℝ) ↦
      dualTorusCharOfTheta (fun p ↦ τ * θ p) := by rfl

@[simp]
theorem flowDualTorusTheta_apply (θ : Nat.Primes → ℝ) (τ : ℝ) (p : Nat.Primes) :
    flowDualTorusTheta θ τ p = Circle.exp (τ * θ p * Real.log (p : ℝ)) := by
  rw [flowDualTorusTheta, dualTorusCharOfTheta_apply]

theorem coe_flowDualTorusTheta_apply (θ : Nat.Primes → ℝ) (τ : ℝ) (p : Nat.Primes) :
    (flowDualTorusTheta θ τ p : ℂ) =
      ((p : ℕ) : ℂ) ^ (Complex.I * (θ p : ℂ) * (τ : ℂ)) := by
  rw [flowDualTorusTheta, coe_dualTorusCharOfTheta_apply_eq_cpow]
  congr 1; push_cast; ring

@[simp]
theorem flowDualTorusTheta_zero (θ : Nat.Primes → ℝ) : flowDualTorusTheta θ 0 = 1 := by
  ext p; simp

theorem flowDualTorusTheta_add (θ : Nat.Primes → ℝ) (τ₁ τ₂ : ℝ) :
    flowDualTorusTheta θ (τ₁ + τ₂) =
      flowDualTorusTheta θ τ₁ * flowDualTorusTheta θ τ₂ := by
  refine funext fun p ↦ ?_
  simp only [flowDualTorusTheta_apply, Pi.mul_apply, ← Circle.exp_add]
  exact congrArg Circle.exp (by ring)

theorem flowDualTorusTheta_neg (θ : Nat.Primes → ℝ) (τ : ℝ) :
    flowDualTorusTheta θ (-τ) = (flowDualTorusTheta θ τ)⁻¹ := by
  refine funext fun p ↦ ?_
  simp only [flowDualTorusTheta_apply, Pi.inv_apply, ← Circle.exp_neg]
  exact congrArg Circle.exp (by ring)

theorem continuous_flowDualTorusTheta (θ : Nat.Primes → ℝ) :
    Continuous (flowDualTorusTheta θ) :=
  continuous_pi fun p ↦ by
    simp_rw [flowDualTorusTheta_apply]
    exact Circle.exp.continuous.comp ((continuous_id.mul continuous_const).mul continuous_const)

end DualTorusFlows

section UnitaryFlowOperators

private lemma memℓp_posRatChar_mul (χ : DualTorus) (f : ArithmeticHilbert) :
    Memℓp (fun n : ℕ+ ↦ (posRatChar χ (posRatOfPNat n) : ℂ) * f n) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen (((lp.memℓp f).summable hpos).congr fun n ↦ ?_)
  simp [Circle.norm_coe]

private lemma norm_posRatChar_mul (χ : DualTorus) (f : ArithmeticHilbert) :
    ‖(⟨fun n : ℕ+ ↦ (posRatChar χ (posRatOfPNat n) : ℂ) * f n,
      memℓp_posRatChar_mul χ f⟩ : ArithmeticHilbert)‖ = ‖f‖ := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpos.ne',
    lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
  refine tsum_congr fun n ↦ ?_
  change ‖(posRatChar χ (posRatOfPNat n) : ℂ) * f n‖ ^ (2 : ℝ≥0∞).toReal =
    ‖f n‖ ^ (2 : ℝ≥0∞).toReal
  simp [Circle.norm_coe]

/-- Diagonal unitary automorphism $\sigma_\chi$ on `ArithmeticHilbert` (`U_tau_flow`), multiplying
each coordinate $f(n)$ by $\chi(n)$. -/
noncomputable def unitaryFlow (χ : DualTorus) :
    ArithmeticHilbert ≃ₗᵢ[ℂ] ArithmeticHilbert where
  toFun f := ⟨fun n ↦ (posRatChar χ (posRatOfPNat n) : ℂ) * f n, memℓp_posRatChar_mul χ f⟩
  invFun f :=
    ⟨fun n ↦ (posRatChar χ⁻¹ (posRatOfPNat n) : ℂ) * f n, memℓp_posRatChar_mul χ⁻¹ f⟩
  left_inv f := by
    ext n; dsimp only
    rw [← mul_assoc, posRatChar_inv_dual, Circle.coe_inv,
      inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
  right_inv f := by
    ext n; dsimp only
    rw [← mul_assoc, posRatChar_inv_dual, Circle.coe_inv,
      mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  map_add' f g := lp.ext <| funext fun n ↦ by
    change (posRatChar χ (posRatOfPNat n) : ℂ) * (f + g) n =
      (⟨fun n ↦ (posRatChar χ (posRatOfPNat n) : ℂ) * f n, memℓp_posRatChar_mul χ f⟩ +
        ⟨fun n ↦ (posRatChar χ (posRatOfPNat n) : ℂ) * g n,
          memℓp_posRatChar_mul χ g⟩ : ArithmeticHilbert) n
    rw [lp.coeFn_add, lp.coeFn_add]
    exact mul_add _ (f n) (g n)
  map_smul' c f := lp.ext <| funext fun n ↦ by
    change (posRatChar χ (posRatOfPNat n) : ℂ) * (c • f) n =
      ((RingHom.id ℂ c) • ⟨fun n ↦ (posRatChar χ (posRatOfPNat n) : ℂ) * f n,
        memℓp_posRatChar_mul χ f⟩ : ArithmeticHilbert) n
    rw [RingHom.id_apply, lp.coeFn_smul, lp.coeFn_smul]
    exact mul_left_comm _ c (f n)
  norm_map' f := norm_posRatChar_mul χ f

@[simp]
theorem unitaryFlow_apply (χ : DualTorus) (f : ArithmeticHilbert) (n : ℕ+) :
    unitaryFlow χ f n = (posRatChar χ (posRatOfPNat n) : ℂ) * f n := by rfl

@[simp]
theorem unitaryFlow_delta (χ : DualTorus) (n : ℕ+) :
    unitaryFlow χ (delta n) = (posRatChar χ (posRatOfPNat n) : ℂ) • delta n := by
  classical
  ext m
  simp only [unitaryFlow_apply, delta_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

@[simp]
theorem unitaryFlow_one :
    unitaryFlow 1 = LinearIsometryEquiv.refl ℂ ArithmeticHilbert :=
  LinearIsometryEquiv.ext fun f ↦ lp.ext <| funext fun n ↦ by simp

@[simp]
theorem unitaryFlow_symm (χ : DualTorus) : (unitaryFlow χ).symm = unitaryFlow χ⁻¹ :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

theorem unitaryFlow_mul (χ ν : DualTorus) (f : ArithmeticHilbert) :
    unitaryFlow (χ * ν) f = unitaryFlow χ (unitaryFlow ν f) := by
  ext n; simp [Circle.coe_mul, mul_assoc]

theorem inner_unitaryFlow_left (χ : DualTorus) (f g : ArithmeticHilbert) :
    ⟪unitaryFlow χ f, g⟫_ℂ = ⟪f, unitaryFlow χ⁻¹ g⟫_ℂ := by
  calc ⟪unitaryFlow χ f, g⟫_ℂ
      = ⟪unitaryFlow χ⁻¹ (unitaryFlow χ f), unitaryFlow χ⁻¹ g⟫_ℂ :=
          ((unitaryFlow χ⁻¹).inner_map_map _ _).symm
    _ = ⟪f, unitaryFlow χ⁻¹ g⟫_ℂ := by
          rw [← unitaryFlow_mul, inv_mul_cancel, unitaryFlow_one]; rfl

theorem unitaryFlow_adjoint_eq (χ : DualTorus) :
    ContinuousLinearMap.adjoint (unitaryFlow χ).toLinearIsometry.toContinuousLinearMap =
      (unitaryFlow χ⁻¹).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_unitaryFlow_left χ f g

/-- Angle-parametrized unitary flow $\sigma_\tau$ on `ArithmeticHilbert` (`shift_flow`). -/
noncomputable def unitaryFlowTheta (θ : Nat.Primes → ℝ) (τ : ℝ) :
    ArithmeticHilbert ≃ₗᵢ[ℂ] ArithmeticHilbert :=
  unitaryFlow (flowDualTorusTheta θ τ)

theorem unitaryFlowTheta_def (θ : Nat.Primes → ℝ) (τ : ℝ) :
    unitaryFlowTheta θ τ = unitaryFlow (flowDualTorusTheta θ τ) := by rfl

private lemma prod_posRatExp_support {M : Type*} [CommMonoid M] (n : ℕ+)
    (g : Nat.Primes → M) :
    (∏ p ∈ (posRatExp (posRatOfPNat n)).support, g p) =
      ∏ p ∈ (n : ℕ).primeFactors.attach,
        g ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ := by
  refine Finset.prod_bij (fun p _ ↦ ⟨(p : ℕ), by
      have hp := Finsupp.mem_support_iff.mp (by assumption)
      rw [posRatExp_posRatOfPNat, Int.natCast_ne_zero] at hp
      exact Nat.mem_primeFactors.mpr ⟨p.prop, Nat.dvd_of_factorization_pos hp, n.ne_zero⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ hab ↦ Nat.Primes.coe_nat_injective
      (congr_arg (fun x : { q // q ∈ (n : ℕ).primeFactors } ↦ (x : ℕ)) hab))
    (fun ⟨q, hq⟩ _ ↦ by
      let Q : Nat.Primes := ⟨q, Nat.prime_of_mem_primeFactors hq⟩
      refine ⟨Q, ?_, Subtype.ext rfl⟩
      rw [Finsupp.mem_support_iff, posRatExp_posRatOfPNat, Int.natCast_ne_zero]
      exact Finsupp.mem_support_iff.mp hq)
    (fun _ _ ↦ rfl)

private lemma sum_posRatExp_support {M : Type*} [AddCommMonoid M] (n : ℕ+)
    (g : Nat.Primes → M) :
    (∑ p ∈ (posRatExp (posRatOfPNat n)).support, g p) =
      ∑ p ∈ (n : ℕ).primeFactors.attach,
        g ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ := by
  simpa [toAdd_prod] using congrArg Multiplicative.toAdd
    (prod_posRatExp_support n (fun p ↦ Multiplicative.ofAdd (g p)))

private lemma posRatChar_flowDualTorusTheta (θ : Nat.Primes → ℝ) (τ : ℝ) (n : ℕ+) :
    (posRatChar (flowDualTorusTheta θ τ) (posRatOfPNat n) : ℂ) =
      ∏ p ∈ (n : ℕ).primeFactors.attach,
        ((p.1 : ℂ) ^ (Complex.I * ((n : ℕ).factorization p.1 : ℂ) *
          (θ ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : ℂ) * (τ : ℂ))) := by
  have hcoe : ((posRatChar (flowDualTorusTheta θ τ) (posRatOfPNat n) : Circle) : ℂ) =
      ∏ p ∈ (posRatExp (posRatOfPNat n)).support,
        ((flowDualTorusTheta θ τ p ^ posRatExp (posRatOfPNat n) p : Circle) : ℂ) := by
    rw [posRatChar_def, Finsupp.prod]
    exact map_prod Circle.coeHom _ _
  have hterm : ∀ p : Nat.Primes,
      ((flowDualTorusTheta θ τ p ^ posRatExp (posRatOfPNat n) p : Circle) : ℂ) =
        ((p : ℕ) : ℂ) ^ (Complex.I * ((n : ℕ).factorization (p : ℕ) : ℂ) *
          (θ p : ℂ) * (τ : ℂ)) := fun p ↦ by
    have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
    have hpC_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    rw [posRatExp_posRatOfPNat, zpow_natCast, Circle.coe_pow, coe_flowDualTorusTheta_apply,
      Complex.cpow_def_of_ne_zero hpC_ne, Complex.cpow_def_of_ne_zero hpC_ne,
      ← Complex.exp_nat_mul]
    exact congrArg Complex.exp (by ring)
  rw [hcoe, Finset.prod_congr rfl fun p _ ↦ hterm p]
  exact prod_posRatExp_support n fun p ↦
    ((p : ℕ) : ℂ) ^ (Complex.I * ((n : ℕ).factorization (p : ℕ) : ℂ) * (θ p : ℂ) * (τ : ℂ))

/-- Explicit finite-product formula for `unitaryFlowTheta` (`shift_flow`). -/
theorem unitaryFlowTheta_apply (θ : Nat.Primes → ℝ) (τ : ℝ) (f : ArithmeticHilbert) (n : ℕ+) :
    unitaryFlowTheta θ τ f n =
      (∏ p ∈ (n : ℕ).primeFactors.attach,
        ((p.1 : ℂ) ^ (Complex.I * ((n : ℕ).factorization p.1 : ℂ) *
          (θ ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : ℂ) * (τ : ℂ)))) * f n := by
  rw [unitaryFlowTheta_def, unitaryFlow_apply, posRatChar_flowDualTorusTheta]

private noncomputable def unitaryFlowCoreLM (χ : DualTorus) :
    ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    (posRatChar χ (posRatOfPNat n) : ℂ) • Finsupp.single n (1 : ℂ)

private lemma unitaryFlowCoreLM_apply (χ : DualTorus) (f : ArithmeticCore) (n : ℕ+) :
    unitaryFlowCoreLM χ f n = (posRatChar χ (posRatOfPNat n) : ℂ) * f n := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m a f' _ _ ih =>
      have ha : Finsupp.single m a = a • Finsupp.single m (1 : ℂ) := by
        simp [Finsupp.smul_single]
      rw [map_add, Finsupp.add_apply, ih, ha, map_smul]
      change (a • (unitaryFlowCoreLM χ (Finsupp.basisSingleOne m))) n +
        (posRatChar χ (posRatOfPNat n) : ℂ) * f' n = _
      rw [unitaryFlowCoreLM, Module.Basis.constr_basis]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h
      · subst h; ring
      · ring

/-- Diagonal unitary automorphism on the finitely supported dense core `ArithmeticCore`. -/
noncomputable def unitaryFlowCore (χ : DualTorus) : ArithmeticCore ≃ₗ[ℂ] ArithmeticCore :=
  LinearEquiv.ofLinearMap (unitaryFlowCoreLM χ) (unitaryFlowCoreLM χ⁻¹)
    (LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, unitaryFlowCoreLM_apply, ← mul_assoc,
        posRatChar_inv_dual, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul])
    (LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, unitaryFlowCoreLM_apply, ← mul_assoc,
        posRatChar_inv_dual, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul])

@[simp]
theorem unitaryFlowCore_apply (χ : DualTorus) (f : ArithmeticCore) (n : ℕ+) :
    unitaryFlowCore χ f n = (posRatChar χ (posRatOfPNat n) : ℂ) * f n :=
  unitaryFlowCoreLM_apply χ f n

@[simp]
theorem unitaryFlowCore_single (χ : DualTorus) (n : ℕ+) :
    unitaryFlowCore χ (Finsupp.single n 1) =
      (posRatChar χ (posRatOfPNat n) : ℂ) • Finsupp.single n 1 := by
  classical
  ext m
  simp only [unitaryFlowCore_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

@[simp]
theorem unitaryFlowCore_one :
    unitaryFlowCore 1 = LinearEquiv.refl ℂ ArithmeticCore :=
  LinearEquiv.ext fun f ↦ Finsupp.ext fun n ↦ by simp

@[simp]
theorem unitaryFlowCore_symm (χ : DualTorus) :
    (unitaryFlowCore χ).symm = unitaryFlowCore χ⁻¹ :=
  LinearEquiv.ext fun _ ↦ rfl

theorem unitaryFlowCore_mul (χ ν : DualTorus) (f : ArithmeticCore) :
    unitaryFlowCore (χ * ν) f = unitaryFlowCore χ (unitaryFlowCore ν f) := by
  ext n; simp [Circle.coe_mul, mul_assoc]

theorem coreToHilbert_unitaryFlowCore (χ : DualTorus) (f : ArithmeticCore) :
    coreToHilbert (unitaryFlowCore χ f) = unitaryFlow χ (coreToHilbert f) := by
  ext n; simp

/-- Any character on $\mathbb{Q}_+$ is uniquely determined by its values on primes. -/
theorem posRatChar_eq_of_primes {χ₁ χ₂ : DualTorus}
    (h : ∀ p : Nat.Primes,
      posRatChar χ₁ (posRatOfPrime p) = posRatChar χ₂ (posRatOfPrime p)) :
    posRatChar χ₁ = posRatChar χ₂ := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  rw [posRat_eq_prod_posRatOfPrime w, map_finsuppProd, map_finsuppProd, Finsupp.prod,
    Finsupp.prod]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [map_zpow, map_zpow, h p]

theorem unitaryFlow_eq_iff {χ₁ χ₂ : DualTorus} :
    unitaryFlow χ₁ = unitaryFlow χ₂ ↔ χ₁ = χ₂ := by
  refine ⟨fun h ↦ funext fun p ↦ ?_, fun h ↦ by subst h; rfl⟩
  have heval := congrArg (fun E : ArithmeticHilbert ≃ₗᵢ[ℂ] ArithmeticHilbert ↦
    E (delta (p : ℕ+)) (p : ℕ+)) h
  simp only [unitaryFlow_delta, lp.coeFn_smul, Pi.smul_apply, delta_apply, ↓reduceIte,
    smul_eq_mul, mul_one, ← posRatOfPrime_def, posRatChar_posRatOfPrime] at heval
  exact Circle.ext heval

/-- Unitary flow automorphisms are uniquely determined by their action on the single-particle
prime basis vectors $\delta_p$. -/
theorem unitaryFlow_determined_by_primes {χ₁ χ₂ : DualTorus}
    (h : ∀ p : Nat.Primes,
      unitaryFlow χ₁ (delta (p : ℕ+)) = unitaryFlow χ₂ (delta (p : ℕ+))) :
    unitaryFlow χ₁ = unitaryFlow χ₂ := by
  refine unitaryFlow_eq_iff.mpr (funext fun p ↦ Circle.ext ?_)
  have heval := congrArg (fun v : ArithmeticHilbert ↦ v (p : ℕ+)) (h p)
  simpa [← posRatOfPrime_def] using heval

/-- Unitary flow automorphisms are uniquely determined by their restriction to the single-particle
subspace `kParticleSpace 1`. -/
theorem unitaryFlow_eq_of_kParticleOne {χ₁ χ₂ : DualTorus}
    (h : ∀ v : kParticleSpace 1, unitaryFlow χ₁ v.1 = unitaryFlow χ₂ v.1) :
    unitaryFlow χ₁ = unitaryFlow χ₂ := by
  refine unitaryFlow_determined_by_primes fun p ↦ ?_
  have hp : delta (p : ℕ+) ∈ kParticleSpace 1 := by
    rw [mem_kParticleSpace_iff]
    intro n hn
    rw [delta_apply]
    exact ite_eq_right_iff.mpr fun hnp ↦ False.elim (hn (hnp ▸ totalOmega_prime p))
  exact h ⟨delta (p : ℕ+), hp⟩

end UnitaryFlowOperators

/-! ### 2. Hecke Subspace Invariance and Fourier-Dual Realizations -/

section HeckeDualRealization

/-- The Hecke product subspace $\bigotimes_{p} H_2(U(1))$ is invariant under dual-torus left
translations (`leftTranslateLp`). -/
theorem leftTranslateLp_mem_heckeProductSubspace (ν : DualTorus) {F : L2DualTorus}
    (hF : F ∈ heckeProductSubspace) :
    PontryaginDual.leftTranslateLp ν F ∈ heckeProductSubspace := by
  rw [mem_heckeProductSubspace_iff] at hF ⊢
  intro w hw
  have hrepr : torusCharBasis.repr (PontryaginDual.leftTranslateLp ν F) w =
      star (posRatChar ν w : ℂ) * torusCharBasis.repr F w := by
    simpa [fourierPosRatEquiv_def] using
      leftTranslateLp_fourierPosRatEquiv_symm ν (fourierPosRatEquiv.symm F) w
  rw [hrepr, hF w hw, mul_zero]

/-- Under the direct-character Fourier equivalence (`FT_def2`), left translation by $\chi$ on
$L^2(\widehat{\mathbb{Q}}_+, d\vec{\mu})$ intertwines $\sigma_\chi^\dagger =
\mathrm{unitaryFlow}\,\chi^{-1}$ on `ArithmeticHilbert`. -/
theorem heckeSubspaceEquivArithmetic_unitaryFlow_inv (χ : DualTorus) (f : ArithmeticHilbert) :
    (heckeSubspaceEquivArithmetic (unitaryFlow χ⁻¹ f) : L2DualTorus) =
      PontryaginDual.leftTranslateLp χ (heckeSubspaceEquivArithmetic f) := by
  apply fourierPosRatEquiv.symm.injective
  ext w
  rw [coe_heckeSubspaceEquivArithmetic_apply, coe_heckeSubspaceEquivArithmetic_apply,
    LinearIsometryEquiv.symm_apply_apply, leftTranslateLp_fourierPosRatEquiv_symm]
  by_cases hw : w ∈ Set.range posRatOfPNat
  · obtain ⟨n, rfl⟩ := hw
    rw [arithToPosRat_apply_posRatOfPNat, arithToPosRat_apply_posRatOfPNat, unitaryFlow_apply,
      posRatChar_inv_dual, Circle.coe_inv_eq_conj]
    rfl
  · rw [arithToPosRat_apply_of_notMem_range _ hw, arithToPosRat_apply_of_notMem_range _ hw,
      mul_zero]

/-- Explicit direct-character Fourier-coefficient formula under (`FT_def2`): translating by
`flowDualTorus ν τ` multiplies the $n$-th coordinate by
$\exp(-2\pi i \tau \sum_{p \mid n} a_p(n) \nu_p)$. -/
theorem fourierPosRatEquiv_symm_leftTranslateLp_flow
    (ν : Nat.Primes → ℝ) (τ : ℝ) (f : ArithmeticHilbert) (n : ℕ+) :
    (fourierPosRatEquiv.symm (PontryaginDual.leftTranslateLp (flowDualTorus ν τ)
      (fourierPosRatEquiv (arithToPosRat f)))) (posRatOfPNat n) =
      Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) *
        ∑ p ∈ (n : ℕ).primeFactors.attach,
          ((n : ℕ).factorization p.1 : ℂ) *
            (ν ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : ℂ)) * f n := by
  have hconj := congrArg (fun g : l2PosRat ↦ g (posRatOfPNat n))
    (congrArg fourierPosRatEquiv.symm
      (heckeSubspaceEquivArithmetic_unitaryFlow_inv (flowDualTorus ν τ) f))
  rw [coe_heckeSubspaceEquivArithmetic_apply, coe_heckeSubspaceEquivArithmetic_apply,
    LinearIsometryEquiv.symm_apply_apply, arithToPosRat_apply_posRatOfPNat,
    unitaryFlow_apply] at hconj
  rw [← hconj]
  congr 1
  have hcoe : ((posRatChar (flowDualTorus ν τ)⁻¹ (posRatOfPNat n) : Circle) : ℂ) =
      ∏ p ∈ (posRatExp (posRatOfPNat n)).support,
        (((flowDualTorus ν τ)⁻¹ p ^ posRatExp (posRatOfPNat n) p : Circle) : ℂ) := by
    rw [posRatChar_def, Finsupp.prod]
    exact map_prod Circle.coeHom _ _
  have hprod : (posRatChar (flowDualTorus ν τ)⁻¹ (posRatOfPNat n) : ℂ) =
      ∏ p ∈ (posRatExp (posRatOfPNat n)).support,
        Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) *
          (((n : ℕ).factorization (p : ℕ) : ℂ) * (ν p : ℂ))) := by
    rw [hcoe]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [posRatExp_posRatOfPNat, zpow_natCast, Circle.coe_pow, Pi.inv_apply, flowDualTorus_apply,
      ← Circle.exp_neg, Circle.coe_exp, ← Complex.exp_nat_mul]
    exact congrArg Complex.exp (by push_cast; ring)
  rw [hprod, ← Complex.exp_sum, ← Finset.mul_sum]
  congr 2
  exact sum_posRatExp_support n fun p ↦ ((n : ℕ).factorization (p : ℕ) : ℂ) * (ν p : ℂ)

/-- Under the conjugate-character Fourier equivalence (`FT_def1`), left translation by $\chi$ on
$L^2(\widehat{\mathbb{Q}}_+, d\vec{\mu})$ intertwines $\sigma_\chi = \mathrm{unitaryFlow}\,\chi$
on `ArithmeticHilbert`, matching (`shift_flow`). -/
theorem fourierTransformConj_symm_leftTranslateLp_arith
    (χ : DualTorus) (f : ArithmeticHilbert) :
    fourierTransformConj.symm
        (PontryaginDual.leftTranslateLp χ (fourierTransformConj (arithToPosRat f))) =
      arithToPosRat (unitaryFlow χ f) := by
  ext w
  rw [leftTranslateLp_fourierTransformConj_symm]
  by_cases hw : w ∈ Set.range posRatOfPNat
  · obtain ⟨n, rfl⟩ := hw
    rw [arithToPosRat_apply_posRatOfPNat, arithToPosRat_apply_posRatOfPNat, unitaryFlow_apply]
  · rw [arithToPosRat_apply_of_notMem_range _ hw, arithToPosRat_apply_of_notMem_range _ hw,
      mul_zero]

/-- Strong continuity of $\chi \mapsto \mathrm{unitaryFlow}\,\chi\,f$ on `DualTorus`. -/
theorem continuous_unitaryFlow_orbit (f : ArithmeticHilbert) :
    Continuous fun χ : DualTorus ↦ unitaryFlow χ f := by
  have hcont : Continuous fun χ : DualTorus ↦
      PontryaginDual.leftTranslateLp χ⁻¹ (heckeSubspaceEquivArithmetic f : L2DualTorus) :=
    (PontryaginDual.continuous_leftTranslateLp_orbit _).comp continuous_inv
  rw [continuous_iff_continuousAt]
  intro χ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hcont.continuousAt ε hε] with χ hχ
  have h1 : (heckeSubspaceEquivArithmetic (unitaryFlow χ f) : L2DualTorus) =
      PontryaginDual.leftTranslateLp χ⁻¹ (heckeSubspaceEquivArithmetic f : L2DualTorus) := by
    simpa using heckeSubspaceEquivArithmetic_unitaryFlow_inv χ⁻¹ f
  have h2 : (heckeSubspaceEquivArithmetic (unitaryFlow χ₀ f) : L2DualTorus) =
      PontryaginDual.leftTranslateLp χ₀⁻¹ (heckeSubspaceEquivArithmetic f : L2DualTorus) := by
    simpa using heckeSubspaceEquivArithmetic_unitaryFlow_inv χ₀⁻¹ f
  have hdist : dist (unitaryFlow χ f) (unitaryFlow χ₀ f) =
      dist (PontryaginDual.leftTranslateLp χ⁻¹ (heckeSubspaceEquivArithmetic f : L2DualTorus))
        (PontryaginDual.leftTranslateLp χ₀⁻¹ (heckeSubspaceEquivArithmetic f : L2DualTorus)) := by
    rw [dist_eq_norm, dist_eq_norm, ← heckeSubspaceEquivArithmetic.norm_map, map_sub,
      ← Submodule.norm_coe, Submodule.coe_sub, h1, h2]
  exact hdist ▸ hχ

/-- Strong continuity of the one-parameter unitary flow $\tau \mapsto \sigma_\tau f$. -/
theorem continuous_unitaryFlowTheta_orbit (θ : Nat.Primes → ℝ) (f : ArithmeticHilbert) :
    Continuous fun τ : ℝ ↦ unitaryFlowTheta θ τ f := by
  simp_rw [unitaryFlowTheta_def]
  exact (continuous_unitaryFlow_orbit f).comp (continuous_flowDualTorusTheta θ)

/-- Counterexample to the sign discrepancy between the (`FT_def2`) coordinate multiplier and the
(`FT_def1` / `shift_flow`) coordinate multiplier: for $\nu_2 = 1/4$, $\tau = 1$, $n = 2$, and
$\theta_p = 2\pi \nu_p / \log p$, the direct-character multiplier is $-i$ while the
conjugate-character multiplier is $+i$. -/
theorem flow_sign_discrepancy_counterexample :
    let ν : Nat.Primes → ℝ := fun p ↦ if (p : ℕ) = 2 then (1 / 4 : ℝ) else 0
    let θ : Nat.Primes → ℝ := fun p ↦ 2 * Real.pi * ν p / Real.log (p : ℝ)
    flowDualTorusTheta θ 1 = flowDualTorus ν 1 ∧
      (fourierPosRatEquiv.symm (PontryaginDual.leftTranslateLp (flowDualTorus ν 1)
        (fourierPosRatEquiv (arithToPosRat (delta 2))))) (posRatOfPNat 2) = -Complex.I ∧
      unitaryFlowTheta θ 1 (delta 2) 2 = Complex.I ∧
      -Complex.I ≠ Complex.I := by
  intro ν θ
  have hflow : flowDualTorusTheta θ 1 = flowDualTorus ν 1 := by
    refine funext fun p ↦ ?_
    have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr p.prop.one_lt)).ne'
    simp only [flowDualTorusTheta_apply, flowDualTorus_apply, one_mul, θ]
    exact congrArg Circle.exp (by field_simp [hlog])
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hchar : (posRatChar (flowDualTorus ν 1) (posRatOfPNat 2) : ℂ) = Complex.I := by
    rw [show (2 : ℕ+) = (p2 : ℕ+) from rfl, ← posRatOfPrime_def, posRatChar_posRatOfPrime,
      flowDualTorus_apply, Circle.coe_exp]
    have hnu : ν p2 = (1 / 4 : ℝ) := by simp [ν, p2]
    rw [hnu, one_mul, show (2 * Real.pi * (1 / 4 : ℝ) : ℝ) = Real.pi / 2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h500 : (fourierPosRatEquiv.symm (PontryaginDual.leftTranslateLp (flowDualTorus ν 1)
      (fourierPosRatEquiv (arithToPosRat (delta 2))))) (posRatOfPNat 2) = -Complex.I := by
    have h := congrArg (fun g : l2PosRat ↦ g (posRatOfPNat 2))
      (congrArg fourierPosRatEquiv.symm
        (heckeSubspaceEquivArithmetic_unitaryFlow_inv (flowDualTorus ν 1) (delta 2)))
    simp only [coe_heckeSubspaceEquivArithmetic_apply, LinearIsometryEquiv.symm_apply_apply,
      arithToPosRat_apply_posRatOfPNat, unitaryFlow_apply, delta_apply, ↓reduceIte, mul_one,
      posRatChar_inv_dual, Circle.coe_inv, hchar] at h
    rw [← h, inv_I]
  have h505 : unitaryFlowTheta θ 1 (delta 2) 2 = Complex.I := by
    simp [unitaryFlowTheta_def, hflow, hchar]
  exact ⟨hflow, h500, h505, by
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him⟩

end HeckeDualRealization

/-! ### 3. Conjugated Hamiltonian $\mathcal{H}_\tau$, Sparsity, and Sector/Spectral Invariance -/

section ConjugatedHamiltonian

/-- `unitaryFlowCore` commutes with the total particle number operator $\hat{N}$. -/
theorem unitaryFlowCore_commute_totalNumberCore (χ : DualTorus) :
    (unitaryFlowCore χ).toLinearMap ∘ₗ totalNumberCore =
      totalNumberCore ∘ₗ (unitaryFlowCore χ).toLinearMap := by
  refine LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, unitaryFlowCore_apply,
    totalNumberCore_apply]
  ring

theorem unitaryFlowCore_mem_kParticleCore {χ : DualTorus} {k : ℕ} {f : ArithmeticCore}
    (hf : f ∈ kParticleCore k) : unitaryFlowCore χ f ∈ kParticleCore k := by
  rw [mem_kParticleCore_iff] at hf ⊢
  intro n hn
  rw [unitaryFlowCore_apply, hf n hn, mul_zero]

theorem unitaryFlow_mem_kParticleSpace {χ : DualTorus} {k : ℕ} {f : ArithmeticHilbert}
    (hf : f ∈ kParticleSpace k) : unitaryFlow χ f ∈ kParticleSpace k := by
  rw [mem_kParticleSpace_iff] at hf ⊢
  intro n hn
  rw [unitaryFlow_apply, hf n hn, mul_zero]

/-- The diagonal on-site and chemical-potential term $\mathcal{H}_{\mathrm{order}}$ is strictly
invariant under conjugation by `unitaryFlowCore`. -/
theorem unitaryFlowCore_orderCore_conj (χ : DualTorus) (U μ : ℝ) :
    (unitaryFlowCore χ⁻¹).toLinearMap ∘ₗ orderCore U μ ∘ₗ (unitaryFlowCore χ).toLinearMap =
      orderCore U μ := by
  refine LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, unitaryFlowCore_apply, orderCore_apply]
  rw [posRatChar_inv_dual, Circle.coe_inv,
    mul_left_comm _ (posRatChar χ (posRatOfPNat n) : ℂ) (f n), ← mul_assoc,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]

/-- Conjugated Bose-Hubbard Hamiltonian $\mathcal{H}_\chi = \sigma_\chi^\dagger \mathcal{H}
\sigma_\chi$ on `ArithmeticCore` (`Subsection_flow`). -/
noncomputable def bhFlowCore (χ : DualTorus) (U μ t : ℝ) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (unitaryFlowCore χ⁻¹).toLinearMap ∘ₗ bhCore U μ t ∘ₗ (unitaryFlowCore χ).toLinearMap

theorem bhFlowCore_def (χ : DualTorus) (U μ t : ℝ) :
    bhFlowCore χ U μ t =
      (unitaryFlowCore χ⁻¹).toLinearMap ∘ₗ bhCore U μ t ∘ₗ
        (unitaryFlowCore χ).toLinearMap := by rfl

@[simp]
theorem bhFlowCore_one (U μ t : ℝ) : bhFlowCore 1 U μ t = bhCore U μ t := by
  refine LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ ?_
  simp [bhFlowCore_def]

theorem bhFlowCore_commute_totalNumberCore (χ : DualTorus) (U μ t : ℝ) :
    bhFlowCore χ U μ t ∘ₗ totalNumberCore = totalNumberCore ∘ₗ bhFlowCore χ U μ t := by
  calc bhFlowCore χ U μ t ∘ₗ totalNumberCore
      = (unitaryFlowCore χ⁻¹).toLinearMap ∘ₗ
          (bhCore U μ t ∘ₗ ((unitaryFlowCore χ).toLinearMap ∘ₗ totalNumberCore)) := by
          simp only [bhFlowCore_def, LinearMap.comp_assoc]
    _ = (unitaryFlowCore χ⁻¹).toLinearMap ∘ₗ
          ((bhCore U μ t ∘ₗ totalNumberCore) ∘ₗ (unitaryFlowCore χ).toLinearMap) := by
          rw [unitaryFlowCore_commute_totalNumberCore, LinearMap.comp_assoc]
    _ = ((unitaryFlowCore χ⁻¹).toLinearMap ∘ₗ totalNumberCore) ∘ₗ
          (bhCore U μ t ∘ₗ (unitaryFlowCore χ).toLinearMap) := by
          rw [bhCore_commute_totalNumberCore]
          simp only [LinearMap.comp_assoc]
    _ = totalNumberCore ∘ₗ bhFlowCore χ U μ t := by
          rw [unitaryFlowCore_commute_totalNumberCore]
          simp only [bhFlowCore_def, LinearMap.comp_assoc]

theorem bhFlowCore_mem_kParticleCore {χ : DualTorus} {U μ t : ℝ} {k : ℕ} {f : ArithmeticCore}
    (hf : f ∈ kParticleCore k) : bhFlowCore χ U μ t f ∈ kParticleCore k := by
  rw [bhFlowCore_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  exact unitaryFlowCore_mem_kParticleCore
    (bhCore_mem_kParticleCore (unitaryFlowCore_mem_kParticleCore hf))

/-- Formal symmetry of $\mathcal{H}_\chi$ on `ArithmeticCore`. -/
theorem inner_coreToHilbert_bhFlowCore (χ : DualTorus) (U μ t : ℝ) (f g : ArithmeticCore) :
    ⟪coreToHilbert (bhFlowCore χ U μ t f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (bhFlowCore χ U μ t g)⟫_ℂ := by
  simp only [bhFlowCore_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coreToHilbert_unitaryFlowCore]
  rw [inner_unitaryFlow_left, inv_inv, ← coreToHilbert_unitaryFlowCore,
    inner_coreToHilbert_bhCore, coreToHilbert_unitaryFlowCore, inner_unitaryFlow_left,
    ← coreToHilbert_unitaryFlowCore]

/-- Complex matrix entry $\langle \delta_m \mid \mathcal{H}_\chi \delta_r \rangle$ of the
flow-conjugated Bose-Hubbard Hamiltonian. -/
noncomputable def bhFlowEntry (χ : DualTorus) (U μ t : ℝ) (m r : ℕ+) : ℂ :=
  ⟪delta m, coreToHilbert (bhFlowCore χ U μ t (Finsupp.single r 1))⟫_ℂ

theorem bhFlowEntry_def (χ : DualTorus) (U μ t : ℝ) (m r : ℕ+) :
    bhFlowEntry χ U μ t m r =
      ⟪delta m, coreToHilbert (bhFlowCore χ U μ t (Finsupp.single r 1))⟫_ℂ := by rfl

/-- Off-diagonal phase-drift formula:
$(\mathcal{H}_\chi)_{m,r} = \chi(r / m) H_{m,r} = \chi(m)^* \chi(r) H_{m,r}$. -/
theorem bhFlowEntry_eq_phase_mul_bhEntry (χ : DualTorus) (U μ t : ℝ) (m r : ℕ+) :
    bhFlowEntry χ U μ t m r =
      (posRatChar χ (posRatOfPNat r / posRatOfPNat m) : ℂ) * (bhEntry U μ t m r : ℂ) := by
  rw [bhFlowEntry_def, bhFlowCore_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, unitaryFlowCore_single, map_smul, map_smul,
    map_smul, inner_smul_right, coreToHilbert_unitaryFlowCore, inner_delta_left,
    unitaryFlow_apply, coreToHilbert_apply, ofReal_bhEntry, posRatChar_inv_dual,
    Circle.coe_inv, div_eq_mul_inv, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
  ring

@[simp]
theorem bhFlowEntry_diag (χ : DualTorus) (U μ t : ℝ) (m : ℕ+) :
    bhFlowEntry χ U μ t m m = (bhEntry U μ t m m : ℂ) := by
  rw [bhFlowEntry_eq_phase_mul_bhEntry, div_self', map_one, Circle.coe_one, one_mul]

theorem norm_bhFlowEntry (χ : DualTorus) (U μ t : ℝ) (m r : ℕ+) :
    ‖bhFlowEntry χ U μ t m r‖ = |bhEntry U μ t m r| := by
  rw [bhFlowEntry_eq_phase_mul_bhEntry, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- Flow conjugation leaves the sparse row support of the Bose-Hubbard matrix invariant. -/
theorem rowSupport_bhFlowCore_eq (χ : DualTorus) (U μ t : ℝ) (m : ℕ+) :
    (bhFlowCore χ U μ t (Finsupp.single m 1)).support = rowSupport U μ t m := by
  ext r
  rw [Finsupp.mem_support_iff, mem_rowSupport_iff]
  have hco : bhFlowCore χ U μ t (Finsupp.single m 1) r = bhFlowEntry χ U μ t r m := by
    rw [bhFlowEntry_def, inner_delta_left, coreToHilbert_apply]
  rw [hco, bhFlowEntry_eq_phase_mul_bhEntry, bhEntry_symm U μ t m r]
  simp [Circle.coe_ne_zero, Complex.ofReal_eq_zero]

/-- Restriction of `unitaryFlow χ` to the $k$-particle Hilbert sector `kParticleSpace k`. -/
noncomputable def unitaryFlowOnKParticle (χ : DualTorus) (k : ℕ) :
    kParticleSpace k ≃ₗᵢ[ℂ] kParticleSpace k where
  toFun v := ⟨unitaryFlow χ v.1, unitaryFlow_mem_kParticleSpace v.2⟩
  invFun v := ⟨unitaryFlow χ⁻¹ v.1, unitaryFlow_mem_kParticleSpace v.2⟩
  left_inv v := Subtype.ext <| by
    change unitaryFlow χ⁻¹ (unitaryFlow χ v.1) = v.1
    rw [← unitaryFlow_mul, inv_mul_cancel, unitaryFlow_one]; rfl
  right_inv v := Subtype.ext <| by
    change unitaryFlow χ (unitaryFlow χ⁻¹ v.1) = v.1
    rw [← unitaryFlow_mul, mul_inv_cancel, unitaryFlow_one]; rfl
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  norm_map' v := (unitaryFlow χ).norm_map v.1

@[simp]
theorem coe_unitaryFlowOnKParticle_apply (χ : DualTorus) (k : ℕ) (v : kParticleSpace k) :
    (unitaryFlowOnKParticle χ k v : ArithmeticHilbert) = unitaryFlow χ v.1 := by rfl

@[simp]
theorem unitaryFlowOnKParticle_symm (χ : DualTorus) (k : ℕ) :
    (unitaryFlowOnKParticle χ k).symm = unitaryFlowOnKParticle χ⁻¹ k :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp]
theorem unitaryFlowOnKParticle_one (k : ℕ) :
    unitaryFlowOnKParticle 1 k = LinearIsometryEquiv.refl ℂ (kParticleSpace k) := by
  ext v n; simp

/-- Bounded flow-conjugated $k$-particle Hamiltonian
$\mathcal{H}_{\chi}|_{\mathbb{H}_{\mathrm{SP}}^{\odot k}} =
\sigma_\chi^\dagger \mathcal{H}|_{\mathbb{H}_{\mathrm{SP}}^{\odot k}} \sigma_\chi$. -/
noncomputable def bhFlowOnKParticle (χ : DualTorus) (U μ t : ℝ) (k : ℕ) :
    kParticleSpace k →L[ℂ] kParticleSpace k :=
  (unitaryFlowOnKParticle χ⁻¹ k).toLinearIsometry.toContinuousLinearMap ∘L
    bhOnKParticle U μ t k ∘L
    (unitaryFlowOnKParticle χ k).toLinearIsometry.toContinuousLinearMap

theorem bhFlowOnKParticle_def (χ : DualTorus) (U μ t : ℝ) (k : ℕ) :
    bhFlowOnKParticle χ U μ t k =
      (unitaryFlowOnKParticle χ⁻¹ k).toLinearIsometry.toContinuousLinearMap ∘L
        bhOnKParticle U μ t k ∘L
        (unitaryFlowOnKParticle χ k).toLinearIsometry.toContinuousLinearMap := by rfl

theorem bhFlowOnKParticle_apply_core (χ : DualTorus) (U μ t : ℝ) (k : ℕ)
    (f : ArithmeticCore) (hf : f ∈ kParticleCore k) :
    bhFlowOnKParticle χ U μ t k
        ⟨coreToHilbert f, coreToHilbert_mem_kParticleSpace hf⟩ =
      ⟨coreToHilbert (bhFlowCore χ U μ t f),
        coreToHilbert_mem_kParticleSpace (bhFlowCore_mem_kParticleCore hf)⟩ := by
  rw [bhFlowOnKParticle_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h1 : ((unitaryFlowOnKParticle χ k).toLinearIsometry.toContinuousLinearMap
      ⟨coreToHilbert f, coreToHilbert_mem_kParticleSpace hf⟩) =
      ⟨coreToHilbert (unitaryFlowCore χ f),
        coreToHilbert_mem_kParticleSpace (unitaryFlowCore_mem_kParticleCore hf)⟩ :=
    Subtype.ext (coreToHilbert_unitaryFlowCore χ f).symm
  rw [h1, bhOnKParticle_apply_core U μ t k _ (unitaryFlowCore_mem_kParticleCore hf)]
  refine Subtype.ext ?_
  change unitaryFlow χ⁻¹ (coreToHilbert (bhCore U μ t (unitaryFlowCore χ f))) =
    coreToHilbert (bhFlowCore χ U μ t f)
  rw [← coreToHilbert_unitaryFlowCore, bhFlowCore_def, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]

/-- Unitary flow conjugation preserves the exact spectrum of the $k$-particle Hamiltonian. -/
theorem spectrum_bhFlowOnKParticle (χ : DualTorus) (U μ t : ℝ) (k : ℕ) :
    spectrum ℂ (bhFlowOnKParticle χ U μ t k) = spectrum ℂ (bhOnKParticle U μ t k) := by
  rw [bhFlowOnKParticle_def,
    show unitaryFlowOnKParticle χ k = (unitaryFlowOnKParticle χ⁻¹ k).symm by simp]
  exact spectrum_conj_linearIsometryEquiv (unitaryFlowOnKParticle χ⁻¹ k) (bhOnKParticle U μ t k)

/-- Exact single-particle ($k = 1$) spectrum of the flow-conjugated Hamiltonian. -/
theorem spectrum_bhFlowOnKParticle_one (χ : DualTorus) (U μ t : ℝ) :
    spectrum ℂ (bhFlowOnKParticle χ U μ t 1) =
      Complex.ofReal '' Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|) := by
  rw [spectrum_bhFlowOnKParticle, spectrum_bhOnKParticle_one]

/-- Expectation value of the total particle number operator $\hat{N}$ is invariant under the
unitary flow: $\langle \sigma_\chi^\dagger \psi, \hat{N} \sigma_\chi^\dagger \psi \rangle =
\langle \psi, \hat{N} \psi \rangle$. -/
theorem inner_unitaryFlowCore_totalNumberCore (χ : DualTorus) (f : ArithmeticCore) :
    ⟪coreToHilbert (unitaryFlowCore χ⁻¹ f),
        coreToHilbert (totalNumberCore (unitaryFlowCore χ⁻¹ f))⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (totalNumberCore f)⟫_ℂ := by
  have hcomm : totalNumberCore (unitaryFlowCore χ⁻¹ f) =
      unitaryFlowCore χ⁻¹ (totalNumberCore f) := by
    simpa [LinearMap.comp_apply] using
      LinearMap.congr_fun (unitaryFlowCore_commute_totalNumberCore χ⁻¹).symm f
  rw [hcomm, coreToHilbert_unitaryFlowCore, coreToHilbert_unitaryFlowCore,
    (unitaryFlow χ⁻¹).inner_map_map]

/-- Eigenvector correspondence for the flow-conjugated Hamiltonian on `ArithmeticCore`. -/
theorem bhFlowCore_eigenvector_iff (χ : DualTorus) (U μ t : ℝ) (lam : ℂ) (f : ArithmeticCore) :
    bhFlowCore χ U μ t (unitaryFlowCore χ⁻¹ f) = lam • unitaryFlowCore χ⁻¹ f ↔
      bhCore U μ t f = lam • f := by
  rw [bhFlowCore_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, show unitaryFlowCore χ (unitaryFlowCore χ⁻¹ f) = f by
      rw [← unitaryFlowCore_mul, mul_inv_cancel, unitaryFlowCore_one]; rfl,
    ← map_smul (unitaryFlowCore χ⁻¹), (unitaryFlowCore χ⁻¹).injective.eq_iff]

/-- Eigenvector correspondence for `bhFlowOnKParticle` on `kParticleSpace k`. -/
theorem bhFlowOnKParticle_eigenvector_iff (χ : DualTorus) (U μ t : ℝ) (k : ℕ) (lam : ℂ)
    (v : kParticleSpace k) :
    bhFlowOnKParticle χ U μ t k (unitaryFlowOnKParticle χ⁻¹ k v) =
        lam • unitaryFlowOnKParticle χ⁻¹ k v ↔
      bhOnKParticle U μ t k v = lam • v := by
  rw [bhFlowOnKParticle_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hid : ((unitaryFlowOnKParticle χ k).toLinearIsometry.toContinuousLinearMap
      (unitaryFlowOnKParticle χ⁻¹ k v)) = v := by
    rw [show unitaryFlowOnKParticle χ k = (unitaryFlowOnKParticle χ⁻¹ k).symm by simp]
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    exact (unitaryFlowOnKParticle χ⁻¹ k).symm_apply_apply v
  rw [hid]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ← map_smul (unitaryFlowOnKParticle χ⁻¹ k)]
  exact (unitaryFlowOnKParticle χ⁻¹ k).injective.eq_iff

private lemma map_ofReal_matrix_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  let F : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  let g' : Matrix ι ι ℂ → Matrix ι ι ℝ := fun M ↦ M.map Complex.re
  have hg : Continuous F := Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have hg' : Continuous g' := Continuous.matrix_map continuous_id Complex.continuous_re
  have hinv : Function.LeftInverse g' F := fun M ↦ by ext i j; simp [F, g']
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  change F.toAddMonoidHom (∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • A ^ n) =
    ∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • (F A) ^ n
  rw [Function.LeftInverse.map_tsum (g := F.toAddMonoidHom) _ hg hg' hinv]
  refine tsum_congr fun n ↦ ?_
  have hpow := map_pow F A n
  ext i j
  have hpow_ij := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hpow
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Matrix.smul_apply,
    Rat.smul_def, F, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul, Complex.ofReal_ratCast] at hpow_ij ⊢
  rw [hpow_ij]

/-- Unitary diagonal phase conjugation preserves the grand-canonical matrix trace
$\mathrm{trace}(\exp(-\beta K))$ for any finite matrix $K$ and phase vector $\varphi$. -/
theorem trace_exp_diagPhase_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (K : Matrix ι ι ℝ) (φ : ι → Circle) :
    let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (φ i : ℂ)
    (NormedSpace.exp (-β • (D⁻¹ * K.map Complex.ofReal * D))).trace =
      ((NormedSpace.exp (-β • K)).trace : ℂ) := by
  intro D
  have hunit : IsUnit D :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ IsUnit.mk0 _ (Circle.coe_ne_zero (φ i)))
  have hsmul : -β • (D⁻¹ * K.map Complex.ofReal * D) =
      D⁻¹ * (-β • K.map Complex.ofReal) * D := by
    rw [← smul_mul_assoc, ← mul_smul_comm]
  rw [hsmul, Matrix.exp_conj' D _ hunit, Matrix.mul_assoc, Matrix.trace_mul_comm D⁻¹ _,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det D).mp hunit),
    Matrix.mul_one, show (-β • K.map Complex.ofReal) = (-β • K).map Complex.ofReal by
      ext i j; simp, ← map_ofReal_matrix_exp]
  simp [Matrix.trace]

/-- Unitary diagonal phase conjugation preserves Hermiticity of finite real Hermitian matrices. -/
theorem isHermitian_diagPhase_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (φ : ι → Circle) :
    let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (φ i : ℂ)
    (D⁻¹ * K.map Complex.ofReal * D).IsHermitian := by
  open scoped Matrix in
  intro D
  have hDinv : D⁻¹ = Dᴴ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (φ i : ℂ) * star (fun i ↦ (φ i : ℂ)) i) = fun _ ↦ 1 from
        funext fun i ↦ by
          rw [Pi.star_apply]
          change (φ i : ℂ) * starRingEnd ℂ (φ i : ℂ) = 1
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one],
      Matrix.diagonal_one]
  have hDinvH : D⁻¹ᴴ = D := by
    rw [hDinv, Matrix.conjTranspose_conjTranspose]
  have hKC : (K.map Complex.ofReal).IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal (hK.apply i j)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hKC.eq, hDinvH,
    ← hDinv, Matrix.mul_assoc]

end ConjugatedHamiltonian

end Papers.arxiv_2106_09324
