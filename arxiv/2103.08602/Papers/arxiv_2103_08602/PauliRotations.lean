module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albert T. Schmitz, Nicolas P. D. Sawaya,
Sonika Johri, and A.Y. Matsuura, "Graph Optimization Perspective for Low-Depth Trotter-Suzuki
Decomposition", arXiv:2103.08602 (v2), https://arxiv.org/abs/2103.08602.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ComplexSplitting
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2103_08602.CliffordGroup

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Pauli Rotations, Euler's Formula, Conjugation, and Trotter Error Bounds

This module formalizes the Banach-algebra operator-exponential Pauli rotations from Sections 3.3
and 5.1 of `arXiv:2103.08602v2`:
1. `exp_add_of_commute_clm` and `pauliRotationCLM p θ`
   ($\exp(-i \frac{\theta}{2} P_p)$ on `QuantumInformation.QubitSpace N`);
2. Euler's formula `pauliRotationCLM_eq_cos_sub_sin`, one-parameter group addition and inversion
   laws, norm preservation `norm_pauliRotationCLM_apply`, bundled unitaries `pauliRotationUnitary`,
   and commutation along symplectically orthogonal Pauli axes;
3. The single-qubit $Z_j$ conjugation equivalence `pauliRotationCLM_eq_conj_pauliZ_iff` and
   `pauliRotationCLM_eq_conj_pauliZ_iff_of_mem_Ioc` (Eq. 18), and the residual-Pauli pushing
   identity `pauliRotationCLM_mul_pauliHermitianCLM` (Eq. 19);
4. General non-commuting first-order Lie–Trotter (`O(|t|^2)`) and second-order symmetric
   Suzuki–Trotter (`O(|t|^3)`) truncation error bounds in complete normed `ℂ`-algebras.

## Main declarations

- `Papers.«arxiv-2103.08602».exp_add_of_commute_clm`,
  `Papers.«arxiv-2103.08602».pauliRotationGen`,
  `Papers.«arxiv-2103.08602».pauliRotationCLM`,
  `Papers.«arxiv-2103.08602».pauliRotationCLM_eq_cos_sub_sin`,
  `Papers.«arxiv-2103.08602».pauliRotationCLM_add`,
  `Papers.«arxiv-2103.08602».pauliRotationUnitary`,
  `Papers.«arxiv-2103.08602».commute_pauliRotationCLM_of_symplecticForm_eq_zero`
- `Papers.«arxiv-2103.08602».conj_pauliRotationCLM`,
  `Papers.«arxiv-2103.08602».pauliRotationCLM_eq_conj_pauliZ_iff`,
  `Papers.«arxiv-2103.08602».pauliRotationCLM_eq_conj_pauliZ_iff_of_mem_Ioc`,
  `Papers.«arxiv-2103.08602».pauliRotationCLM_mul_pauliHermitianCLM`
- `Papers.«arxiv-2103.08602».norm_exp_neg_I_smul_sum_sub_list_prod_isBigO_order1`,
  `Papers.«arxiv-2103.08602».norm_exp_neg_I_smul_sum_sub_symmetric_prod_isBigO_order2`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.3, Eq. (17) (`\label{eq:uni1}`): `pauliRotationGen`, `pauliRotationCLM`,
    `pauliRotationCLM_eq_cos_sub_sin`, `pauliRotationCLM_add`, `pauliRotationUnitary`
  - Section 3.3, Eq. (18) (line 319): `conj_pauliRotationCLM`,
    `pauliRotationCLM_eq_conj_pauliZ_iff`, `pauliRotationCLM_eq_conj_pauliZ_iff_of_mem_Ioc`
  - Section 3.3, Eq. (19) (line 325): `pauliRotationCLM_mul_pauliHermitianCLM`
  - Section 3.3.1 & Section 5.1 (lines 340–347, 463):
    `norm_exp_neg_I_smul_sum_sub_list_prod_isBigO_order1`,
    `norm_exp_neg_I_smul_sum_sub_symmetric_prod_isBigO_order2`
-/

public section

open scoped InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2103_08602

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

private lemma clm_one_apply {N : ℕ} (ψ : QubitSpace N) :
    (1 : QubitSpace N →L[ℂ] QubitSpace N) ψ = ψ :=
  rfl

private lemma clm_mul_apply {N : ℕ} (A B : QubitSpace N →L[ℂ] QubitSpace N) (ψ : QubitSpace N) :
    (A * B) ψ = A (B ψ) :=
  rfl

/-- Addition law for the Banach-algebra operator exponential on `QubitSpace N →L[ℂ] QubitSpace N`
for commuting bounded operators. -/
theorem exp_add_of_commute_clm {N : ℕ} {A B : QubitSpace N →L[ℂ] QubitSpace N}
    (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by simp [NormedSpace.expSeries_radius_eq_top])
    (by simp [NormedSpace.expSeries_radius_eq_top])

/-- Infinitesimal generator $-i \frac{\theta}{2} P_p$ of the Pauli rotation about $p$ by angle
$\theta$. -/
noncomputable def pauliRotationGen {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    QubitSpace N →L[ℂ] QubitSpace N :=
  (-Complex.I * ((θ : ℂ) / 2)) • pauliHermitianCLM p

lemma pauliRotationGen_def {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    pauliRotationGen p θ = (-Complex.I * ((θ : ℂ) / 2)) • pauliHermitianCLM p := by
  rfl

@[simp, grind =]
lemma pauliRotationGen_apply {N : ℕ} (p : PauliSpace N) (θ : ℝ) (ψ : QubitSpace N) :
    pauliRotationGen p θ ψ = (-Complex.I * ((θ : ℂ) / 2)) • pauliHermitianOp p ψ := by
  simp [pauliRotationGen]

/-- Multi-qubit Pauli rotation operator $\exp(-i \frac{\theta}{2} P_p)$ defined via the Banach
algebra exponential `NormedSpace.exp` on `QubitSpace N →L[ℂ] QubitSpace N`. -/
noncomputable def pauliRotationCLM {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    QubitSpace N →L[ℂ] QubitSpace N :=
  NormedSpace.exp (pauliRotationGen p θ)

lemma pauliRotationCLM_def {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    pauliRotationCLM p θ = NormedSpace.exp ((-Complex.I * ((θ : ℂ) / 2)) • pauliHermitianCLM p) :=
  by rw [pauliRotationCLM, pauliRotationGen]

/-- Spectral projection ring homomorphism $\mathbb{C} \times \mathbb{C} \to
(\mathrm{QubitSpace}\,N \to_L[\mathbb{C}] \mathrm{QubitSpace}\,N)$ sending $(z_+, z_-)$ to
$z_+ \frac{1 + P_p}{2} + z_- \frac{1 - P_p}{2}$. -/
private noncomputable def pauliSpectralHom {N : ℕ} (p : PauliSpace N) :
    ℂ × ℂ →+* (QubitSpace N →L[ℂ] QubitSpace N) where
  toFun z :=
    z.1 • ((2⁻¹ : ℂ) • (1 + pauliHermitianCLM p)) +
      z.2 • ((2⁻¹ : ℂ) • (1 - pauliHermitianCLM p))
  map_one' := by
    ext ψ x
    simp only [Prod.fst_one, Prod.snd_one, one_smul, add_apply, sub_apply, smul_apply,
      clm_one_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  map_zero' := by simp
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_mul' z w := by
    set P := pauliHermitianCLM p
    have hP2 : P * P = 1 := pauliHermitianCLM_mul_self p
    ext ψ x
    simp only [Prod.fst_mul, Prod.snd_mul, clm_mul_apply, add_apply, sub_apply, smul_apply,
      clm_one_apply, map_add, map_sub, map_smul]
    have hPP : P (P ψ) = ψ := DFunLike.congr_fun hP2 ψ
    rw [hPP]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Euler's formula for multi-qubit Pauli rotations:
$\exp(-i \frac{\theta}{2} P_p) = \cos(\theta / 2)\,I - i \sin(\theta / 2)\,P_p$. -/
theorem pauliRotationCLM_eq_cos_sub_sin {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    pauliRotationCLM p θ =
      (Real.cos (θ / 2) : ℂ) • (1 : QubitSpace N →L[ℂ] QubitSpace N) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliHermitianCLM p := by
  let f := pauliSpectralHom p
  have hf_cont : Continuous f := by
    change Continuous fun z : ℂ × ℂ ↦
      z.1 • ((2⁻¹ : ℂ) • (1 + pauliHermitianCLM p)) +
        z.2 • ((2⁻¹ : ℂ) • (1 - pauliHermitianCLM p))
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let φ : ℝ := θ / 2
  let z₀ : ℂ × ℂ := (-(φ : ℂ) * Complex.I, (φ : ℂ) * Complex.I)
  have harg : f z₀ = pauliRotationGen p θ := by
    ext ψ x
    change (((z₀.1 • ((2⁻¹ : ℂ) • (1 + pauliHermitianCLM p)) +
        z₀.2 • ((2⁻¹ : ℂ) • (1 - pauliHermitianCLM p))) ψ)).ofLp x =
      ((pauliRotationGen p θ) ψ).ofLp x
    simp only [z₀, pauliRotationGen, φ, Complex.ofReal_div, Complex.ofReal_ofNat,
      add_apply, sub_apply, smul_apply, clm_one_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf_exp : f (NormedSpace.exp z₀) = NormedSpace.exp (f z₀) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) f hf_cont z₀
      (by simp [NormedSpace.expSeries_radius_eq_top])
  have hfst_exp : (NormedSpace.exp z₀).1 = Complex.exp z₀.1 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (RingHom.fst ℂ ℂ) continuous_fst z₀
      (by simp [NormedSpace.expSeries_radius_eq_top])
  have hsnd_exp : (NormedSpace.exp z₀).2 = Complex.exp z₀.2 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (RingHom.snd ℂ ℂ) continuous_snd z₀
      (by simp [NormedSpace.expSeries_radius_eq_top])
  have hexp_pos : Complex.exp z₀.2 = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    dsimp only [z₀]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp z₀.1 = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    have h1 : z₀.1 = ((-φ : ℝ) : ℂ) * Complex.I := by dsimp only [z₀]; push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  rw [pauliRotationCLM, ← harg, ← hf_exp]
  have hz_eq : NormedSpace.exp z₀ =
      ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I,
       (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) :=
    Prod.ext (hfst_exp.trans hexp_neg) (hsnd_exp.trans hexp_pos)
  rw [hz_eq]
  ext ψ x
  let w : ℂ × ℂ := ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I,
    (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I)
  change ((w.1 • ((2⁻¹ : ℂ) • (1 + pauliHermitianCLM p)) +
      w.2 • ((2⁻¹ : ℂ) • (1 - pauliHermitianCLM p))) ψ).ofLp x = _
  simp only [w, φ, add_apply, sub_apply, smul_apply, clm_one_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp] theorem pauliRotationCLM_zero {N : ℕ} (p : PauliSpace N) :
    pauliRotationCLM p 0 = 1 := by
  simp [pauliRotationCLM, pauliRotationGen]

/-- One-parameter group law for Pauli rotations around the same axis $p$:
$R_p(\theta_1 + \theta_2) = R_p(\theta_1)\,R_p(\theta_2)$. -/
theorem pauliRotationCLM_add {N : ℕ} (p : PauliSpace N) (θ₁ θ₂ : ℝ) :
    pauliRotationCLM p (θ₁ + θ₂) = pauliRotationCLM p θ₁ * pauliRotationCLM p θ₂ := by
  have hgen : pauliRotationGen p (θ₁ + θ₂) = pauliRotationGen p θ₁ + pauliRotationGen p θ₂ := by
    simp only [pauliRotationGen, Complex.ofReal_add, add_div, mul_add, add_smul]
  have hcomm : Commute (pauliRotationGen p θ₁) (pauliRotationGen p θ₂) :=
    (Commute.refl (pauliHermitianCLM p)).smul_left _ |>.smul_right _
  rw [pauliRotationCLM, hgen, exp_add_of_commute_clm hcomm]
  rfl

@[simp] theorem pauliRotationCLM_neg_mul_self {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    pauliRotationCLM p (-θ) * pauliRotationCLM p θ = 1 := by
  rw [← pauliRotationCLM_add, neg_add_cancel, pauliRotationCLM_zero]

@[simp] theorem pauliRotationCLM_mul_neg_self {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    pauliRotationCLM p θ * pauliRotationCLM p (-θ) = 1 := by
  rw [← pauliRotationCLM_add, add_neg_cancel, pauliRotationCLM_zero]

/-- Pauli rotations along symplectically orthogonal axes commute. -/
theorem commute_pauliRotationCLM_of_symplecticForm_eq_zero {N : ℕ} {p q : PauliSpace N}
    (hpq : symplecticForm p q = 0) (θ₁ θ₂ : ℝ) :
    Commute (pauliRotationCLM p θ₁) (pauliRotationCLM q θ₂) := by
  have hP : pauliHermitianCLM p * pauliHermitianCLM q =
      pauliHermitianCLM q * pauliHermitianCLM p := by
    rw [pauliHermitianCLM_mul_comm, hpq, ZMod.val_zero, pow_zero, one_smul]
  rw [Commute, SemiconjBy, pauliRotationCLM_eq_cos_sub_sin, pauliRotationCLM_eq_cos_sub_sin]
  ext ψ x
  have hcomm_ψ : pauliHermitianCLM p (pauliHermitianCLM q ψ) =
      pauliHermitianCLM q (pauliHermitianCLM p ψ) :=
    DFunLike.congr_fun hP ψ
  simp only [clm_mul_apply, sub_apply, smul_apply, clm_one_apply, map_sub, map_smul, hcomm_ψ,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Every Pauli rotation `pauliRotationCLM p θ` preserves the Hilbert-space norm on
`QubitSpace N`. -/
@[simp] theorem norm_pauliRotationCLM_apply {N : ℕ} (p : PauliSpace N) (θ : ℝ)
    (ψ : QubitSpace N) : ‖pauliRotationCLM p θ ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  congr 2
  rw [pauliRotationCLM_eq_cos_sub_sin]
  set c : ℝ := Real.cos (θ / 2)
  set s : ℝ := Real.sin (θ / 2)
  set φ : QubitSpace N := pauliHermitianOp p ψ
  have hsymm : ⟪φ, ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ := isSymmetric_pauliHermitianOp p ψ ψ
  have hφφ : ⟪φ, φ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← isSymmetric_pauliHermitianOp p φ ψ]
    simp [φ]
  change ⟪(c : ℂ) • ψ - (Complex.I * (s : ℂ)) • φ,
    (c : ℂ) • ψ - (Complex.I * (s : ℂ)) • φ⟫_ℂ = ⟪ψ, ψ⟫_ℂ
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_mul,
    Complex.conj_I, Complex.conj_ofReal, hsymm, hφφ]
  have hcs : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq (θ / 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ⟪ψ, ψ⟫_ℂ * hcs - (⟪ψ, ψ⟫_ℂ * (s : ℂ) ^ 2) * hI2

/-- `pauliRotationCLM p θ` bundled as a unitary `LinearIsometryEquiv` on `QubitSpace N`. -/
noncomputable def pauliRotationUnitary {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N where
  toLinearEquiv :=
    { toFun := pauliRotationCLM p θ
      invFun := pauliRotationCLM p (-θ)
      left_inv := fun ψ ↦ DFunLike.congr_fun (pauliRotationCLM_neg_mul_self p θ) ψ
      right_inv := fun ψ ↦ DFunLike.congr_fun (pauliRotationCLM_mul_neg_self p θ) ψ
      map_add' := map_add (pauliRotationCLM p θ)
      map_smul' := map_smul (pauliRotationCLM p θ) }
  norm_map' := norm_pauliRotationCLM_apply p θ

@[simp, grind =] lemma pauliRotationUnitary_apply {N : ℕ} (p : PauliSpace N) (θ : ℝ)
    (ψ : QubitSpace N) : pauliRotationUnitary p θ ψ = pauliRotationCLM p θ ψ := by rfl

@[simp] lemma pauliRotationUnitary_symm {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    (pauliRotationUnitary p θ).symm = pauliRotationUnitary p (-θ) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp] lemma pauliRotationUnitary_inv {N : ℕ} (p : PauliSpace N) (θ : ℝ) :
    (pauliRotationUnitary p θ)⁻¹ = pauliRotationUnitary p (-θ) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Conjugation of a Pauli rotation by a unitary $V$ mapping $P_q$ to $(-1)^s P_p$:
$V^\dagger \exp(-i \frac{(-1)^s \theta}{2} P_q) V = \exp(-i \frac{\theta}{2} P_p)$. -/
theorem conj_pauliRotationCLM {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    {p q : PauliSpace N} {s : ZMod 2}
    (hV : ∀ ψ : QubitSpace N,
      V.symm (pauliHermitianOp q (V ψ)) = ((-1 : ℂ) ^ s.val) • pauliHermitianOp p ψ)
    (θ : ℝ) (ψ : QubitSpace N) :
    V.symm (pauliRotationCLM q ((-1 : ℝ) ^ s.val * θ) (V ψ)) = pauliRotationCLM p θ ψ := by
  rw [pauliRotationCLM_eq_cos_sub_sin, pauliRotationCLM_eq_cos_sub_sin]
  simp only [sub_apply, smul_apply, clm_one_apply, pauliHermitianCLM_apply, map_sub, map_smul,
    V.symm_apply_apply, hV ψ, smul_smul]
  rcases zmod_two_eq_zero_or_one s with rfl | rfl
  · simp
  · simp only [ZMod.val_one, pow_one, neg_one_mul, neg_div, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    congr 2
    ring

/-- Single-qubit $Z_j$ rotation synthesis equivalence: for any unitary $V$, Pauli operator $p$,
wire $j$, and angle $\theta$ with $\sin(\theta / 2) \ne 0$,
$\exp(-i \frac{\theta}{2} P_p) = V^\dagger \exp(-i \frac{\theta}{2} P_{Z_j}) V$ holds on
`QubitSpace N` if and only if $P_{Z_j} = V P_p V^\dagger$. -/
theorem pauliRotationCLM_eq_conj_pauliZ_iff {N : ℕ} (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N)
    (p : PauliSpace N) (j : Fin N) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    (∀ ψ : QubitSpace N,
      pauliRotationCLM p θ ψ = V.symm (pauliRotationCLM (pauliZ j) θ (V ψ))) ↔
    (∀ ψ : QubitSpace N,
      pauliHermitianOp (pauliZ j) ψ = V (pauliHermitianOp p (V.symm ψ))) := by
  constructor
  · intro hrot ψ
    have h1 := hrot (V.symm ψ)
    rw [V.apply_symm_apply, pauliRotationCLM_eq_cos_sub_sin,
      pauliRotationCLM_eq_cos_sub_sin] at h1
    simp only [sub_apply, smul_apply, clm_one_apply, pauliHermitianCLM_apply, map_sub,
      map_smul] at h1
    have hsub : (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliHermitianOp p (V.symm ψ) =
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • V.symm (pauliHermitianOp (pauliZ j) ψ) := by
      have h2 := congrArg (fun φ ↦ (Real.cos (θ / 2) : ℂ) • V.symm ψ - φ) h1
      simpa [sub_sub_cancel] using h2
    have hsc_ne : Complex.I * (Real.sin (θ / 2) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin)
    have heq := smul_right_injective (QubitSpace N) hsc_ne hsub
    have happ := congrArg V heq
    rw [V.apply_symm_apply] at happ
    exact happ.symm
  · intro hconj ψ
    have hsymm : ∀ φ : QubitSpace N,
        V.symm (pauliHermitianOp (pauliZ j) (V φ)) =
          ((-1 : ℂ) ^ (0 : ZMod 2).val) • pauliHermitianOp p φ := fun φ ↦ by
      rw [hconj (V φ), V.symm_apply_apply, V.symm_apply_apply, ZMod.val_zero, pow_zero, one_smul]
    have h := conj_pauliRotationCLM V hsymm θ ψ
    simpa using h.symm

/-- Specialization of `pauliRotationCLM_eq_conj_pauliZ_iff` to the paper's canonical angle
interval $\theta \in (-\pi, \pi]$ for any nonzero angle $\theta \ne 0$. -/
theorem pauliRotationCLM_eq_conj_pauliZ_iff_of_mem_Ioc {N : ℕ}
    (V : QubitSpace N ≃ₗᵢ[ℂ] QubitSpace N) (p : PauliSpace N) (j : Fin N)
    {θ : ℝ} (hIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hθ : θ ≠ 0) :
    (∀ ψ : QubitSpace N,
      pauliRotationCLM p θ ψ = V.symm (pauliRotationCLM (pauliZ j) θ (V ψ))) ↔
    (∀ ψ : QubitSpace N,
      pauliHermitianOp (pauliZ j) ψ = V (pauliHermitianOp p (V.symm ψ))) := by
  refine pauliRotationCLM_eq_conj_pauliZ_iff V p j ?_
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · have hpos_sin : 0 < Real.sin (-(θ / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hIoc.1]) (by linarith [hIoc.1, Real.pi_pos])
    rw [Real.sin_neg] at hpos_sin
    linarith
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hIoc.2]))

/-- Residual Pauli pushing identity: pushing a Pauli operator $P_r$ past a Pauli rotation
$\exp(-i \frac{\theta}{2} P_p)$ flips the rotation angle by $(-1)^{\lambda(p, r)}$:
$\exp(-i \frac{\theta}{2} P_p)\,P_r = P_r\,\exp(-i (-1)^{\lambda(p, r)} \frac{\theta}{2} P_p)$. -/
theorem pauliRotationCLM_mul_pauliHermitianCLM {N : ℕ} (p r : PauliSpace N) (θ : ℝ) :
    pauliRotationCLM p θ * pauliHermitianCLM r =
      pauliHermitianCLM r * pauliRotationCLM p ((-1 : ℝ) ^ (symplecticForm p r).val * θ) := by
  rw [pauliRotationCLM_eq_cos_sub_sin, pauliRotationCLM_eq_cos_sub_sin]
  have hcomm := pauliHermitianCLM_mul_comm p r
  rcases zmod_two_eq_zero_or_one (symplecticForm p r) with h0 | h1
  · rw [h0] at hcomm ⊢
    simp only [ZMod.val_zero, pow_zero, one_mul, one_smul] at hcomm ⊢
    ext ψ x
    have hc : pauliHermitianOp p (pauliHermitianOp r ψ) =
        pauliHermitianOp r (pauliHermitianOp p ψ) := DFunLike.congr_fun hcomm ψ
    simp only [clm_mul_apply, sub_apply, smul_apply, clm_one_apply, pauliHermitianCLM_apply,
      map_sub, map_smul, hc]
  · rw [h1] at hcomm ⊢
    simp only [ZMod.val_one, pow_one, neg_one_mul, neg_div, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, neg_one_smul] at hcomm ⊢
    ext ψ x
    have hc : pauliHermitianOp p (pauliHermitianOp r ψ) =
        -pauliHermitianOp r (pauliHermitianOp p ψ) := DFunLike.congr_fun hcomm ψ
    simp only [clm_mul_apply, sub_apply, smul_apply, clm_one_apply, pauliHermitianCLM_apply,
      map_sub, map_smul, hc, smul_neg, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring

/-! ### 4. General Non-Commuting First- and Second-Order Trotter-Suzuki Product Formula Bounds -/

private lemma exp_smul_isBigO_one {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (X : R) :
    (fun h : ℂ ↦ NormedSpace.exp (h • X)) =O[nhds (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have hcont : ContinuousAt (fun h : ℂ ↦ NormedSpace.exp (h • X)) 0 :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).continuousAt
  exact hcont.norm.isBoundedUnder_le.isBigO_one ℝ

private lemma exp_sum_sub_list_prod_isBigO_order1 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] :
    ∀ l : List R,
      (fun h : ℂ ↦ NormedSpace.exp (h • l.sum) - (l.map fun A ↦ NormedSpace.exp (h • A)).prod)
        =O[nhds (0 : ℂ)] fun h ↦ ‖h‖ ^ 2
  | [] => by simp [Asymptotics.isBigO_zero]
  | A :: rest => by
    have ih := exp_sum_sub_list_prod_isBigO_order1 rest
    have hsplit : (fun h : ℂ ↦
        NormedSpace.exp (h • (A :: rest).sum) -
          ((A :: rest).map fun X ↦ NormedSpace.exp (h • X)).prod) =
        fun h : ℂ ↦
          (NormedSpace.exp (h • (A + rest.sum)) -
            NormedSpace.exp (h • A) * NormedSpace.exp (h • rest.sum)) +
          NormedSpace.exp (h • A) *
            (NormedSpace.exp (h • rest.sum) -
              (rest.map fun X ↦ NormedSpace.exp (h • X)).prod) := by
      ext h
      simp only [List.sum_cons, List.map_cons, List.prod_cons]
      rw [mul_sub]
      abel
    rw [hsplit]
    have h1 : (fun h : ℂ ↦ NormedSpace.exp (h • (A + rest.sum)) -
        NormedSpace.exp (h • A) * NormedSpace.exp (h • rest.sum)) =O[nhds (0 : ℂ)]
        fun h ↦ ‖h‖ ^ 2 := by
      simpa only [NumericalAnalysis.eval_lieTrotterScheme] using
        NumericalAnalysis.lieTrotter_isBigO_order1 A rest.sum
    have h2 : (fun h : ℂ ↦ NormedSpace.exp (h • A) *
        (NormedSpace.exp (h • rest.sum) -
          (rest.map fun X ↦ NormedSpace.exp (h • X)).prod)) =O[nhds (0 : ℂ)]
        fun h ↦ ‖h‖ ^ 2 := by
      simpa using (exp_smul_isBigO_one A).mul ih
    exact h1.add h2

private lemma strang_split_sub_isBigO_order2 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (A B : R) :
    (fun h : ℂ ↦ NormedSpace.exp (h • (A + B)) -
      NormedSpace.exp (((1 / 2 : ℂ) * h) • A) *
        NormedSpace.exp (h • B) *
        NormedSpace.exp (((1 / 2 : ℂ) * h) • A)) =O[nhds (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
  simpa only [add_comm A B, NumericalAnalysis.eval_strangScheme] using
    NumericalAnalysis.strang_isBigO_order2 B A

private lemma exp_sum_sub_symmetric_list_prod_isBigO_order2 {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [CompleteSpace R] :
    ∀ l : List R,
      (fun h : ℂ ↦ NormedSpace.exp (h • l.sum) -
        ((l.map fun A ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • A)).prod *
          (l.reverse.map fun A ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • A)).prod))
        =O[nhds (0 : ℂ)] fun h ↦ ‖h‖ ^ 3
  | [] => by simp [Asymptotics.isBigO_zero]
  | A :: rest => by
    have ih := exp_sum_sub_symmetric_list_prod_isBigO_order2 rest
    have hsplit : (fun h : ℂ ↦
        NormedSpace.exp (h • (A :: rest).sum) -
          (((A :: rest).map fun X ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod *
            ((A :: rest).reverse.map fun X ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod)) =
        fun h : ℂ ↦
          (NormedSpace.exp (h • (A + rest.sum)) -
            NormedSpace.exp (((1 / 2 : ℂ) * h) • A) *
              NormedSpace.exp (h • rest.sum) *
              NormedSpace.exp (((1 / 2 : ℂ) * h) • A)) +
          NormedSpace.exp (((1 / 2 : ℂ) * h) • A) *
            ((NormedSpace.exp (h • rest.sum) -
              ((rest.map fun X ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod *
                (rest.reverse.map fun X ↦
                  NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod)) *
              NormedSpace.exp (((1 / 2 : ℂ) * h) • A)) := by
      ext h
      simp only [List.sum_cons, List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one]
      noncomm_ring
    rw [hsplit]
    have hhalf : (fun h : ℂ ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • A)) =O[nhds (0 : ℂ)]
        fun _ ↦ (1 : ℝ) := by
      have heq : (fun h : ℂ ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • A)) =
          fun h : ℂ ↦ NormedSpace.exp (h • ((1 / 2 : ℂ) • A)) := by
        ext h; rw [smul_smul, mul_comm]
      rw [heq]
      exact exp_smul_isBigO_one _
    have h1 := strang_split_sub_isBigO_order2 A rest.sum
    have h2 : (fun h : ℂ ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • A) *
        ((NormedSpace.exp (h • rest.sum) -
          ((rest.map fun X ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod *
            (rest.reverse.map fun X ↦
              NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod)) *
          NormedSpace.exp (((1 / 2 : ℂ) * h) • A))) =O[nhds (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
      have hmid : (fun h : ℂ ↦
          (NormedSpace.exp (h • rest.sum) -
            ((rest.map fun X ↦ NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod *
              (rest.reverse.map fun X ↦
                NormedSpace.exp (((1 / 2 : ℂ) * h) • X)).prod)) *
            NormedSpace.exp (((1 / 2 : ℂ) * h) • A)) =O[nhds (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
        simpa using ih.mul hhalf
      simpa using hhalf.mul hmid
    exact h1.add h2

/-- General first-order Lie–Trotter product-formula truncation error bound
$\|\exp(-i t \sum_k A_k) - \prod_k \exp(-i t A_k)\| = \mathcal{O}(|t|^2)$ as $t \to 0$ for
arbitrary (not necessarily commuting) bounded operators `ops`. -/
theorem norm_exp_neg_I_smul_sum_sub_list_prod_isBigO_order1
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (ops : List R) :
    (fun t : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • ops.sum) -
        (ops.map fun A ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)).prod)
      =O[nhds (0 : ℝ)] fun t ↦ |t| ^ 2 := by
  have hbase := exp_sum_sub_list_prod_isBigO_order1 ops
  have htend : Filter.Tendsto (fun t : ℝ ↦ (-Complex.I * (t : ℂ)))
      (nhds (0 : ℝ)) (nhds (0 : ℂ)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (-Complex.I * (t : ℂ))) 0 :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    have h0 : (-Complex.I * ((0 : ℝ) : ℂ)) = 0 := by simp
    exact h0 ▸ hcont
  have hcomp := hbase.comp_tendsto htend
  refine hcomp.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · simp
  · simp [Complex.norm_real]

/-- General second-order symmetric Suzuki–Trotter product-formula truncation error bound
$\|\exp(-i t \sum_k A_k) - (\prod_k \exp(-i \frac{t}{2} A_k)) (\prod_k^{\mathrm{rev}}
\exp(-i \frac{t}{2} A_k))\| = \mathcal{O}(|t|^3)$ as $t \to 0$ for arbitrary (not necessarily
commuting) bounded operators `ops`. -/
theorem norm_exp_neg_I_smul_sum_sub_symmetric_prod_isBigO_order2
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (ops : List R) :
    (fun t : ℝ ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • ops.sum) -
        ((ops.map fun A ↦ NormedSpace.exp ((-Complex.I * ((t : ℂ) / 2)) • A)).prod *
          (ops.reverse.map fun A ↦ NormedSpace.exp ((-Complex.I * ((t : ℂ) / 2)) • A)).prod))
      =O[nhds (0 : ℝ)] fun t ↦ |t| ^ 3 := by
  have hbase := exp_sum_sub_symmetric_list_prod_isBigO_order2 ops
  have htend : Filter.Tendsto (fun t : ℝ ↦ (-Complex.I * (t : ℂ)))
      (nhds (0 : ℝ)) (nhds (0 : ℂ)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (-Complex.I * (t : ℂ))) 0 :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    have h0 : (-Complex.I * ((0 : ℝ) : ℂ)) = 0 := by simp
    exact h0 ▸ hcont
  have hcomp := hbase.comp_tendsto htend
  have hhalf : ∀ t : ℝ, (1 / 2 : ℂ) * (-Complex.I * (t : ℂ)) = -Complex.I * ((t : ℂ) / 2) := by
    intro t; ring
  refine hcomp.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · simp only [Function.comp_def, hhalf]
  · simp [Complex.norm_real]

end Papers.arxiv_2103_08602
