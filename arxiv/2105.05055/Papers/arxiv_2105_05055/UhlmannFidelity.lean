module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.ParityTensorCalculus
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

/-!
# Operator-Theoretic Uhlmann Fidelity, Direct-Sum Additivity, and Qubit Formula

This module formalizes the general Uhlmann fidelity functional, its invariance and scaling
properties, block-diagonal direct-sum additivity, parity-projected tensor product fidelity
identities, and the $2 \times 2$ qubit Uhlmann fidelity formula from Section 1
(``) and Section 4 (``) of Białończyk, Gómez-Ruiz, and del
Campo, *Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.uhlmannSandwich`, `Papers.arxiv_2105_05055.uhlmannFidelity`:
  operator-theoretic Uhlmann sandwich $\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}$ and real-valued
  Uhlmann fidelity $F(\rho, \sigma) = \mathrm{Re}\,\mathrm{Tr}(\sqrt{\sqrt{\rho}\,\sigma\,
  \sqrt{\rho}})$, together with nonnegativity, self-fidelity, positive scalar / partition-function
  scaling (`uhlmannFidelity_smul`, `uhlmannFidelity_inv_smul`), and unitary invariance
  (`uhlmannFidelity_conj_of_unitary`).
* `Papers.arxiv_2105_05055.cfc_sqrt_fromBlocks_zero`,
  `Papers.arxiv_2105_05055.uhlmannSandwich_fromBlocks_zero`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_fromBlocks_zero`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_fromBlocks_zero_right`: block-diagonal square-root
  commutation and direct-sum additivity of Uhlmann fidelity.
* `Papers.arxiv_2105_05055.uhlmannFidelity_posParityTensor`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_negParityTensor`: multi-mode parity-projected Uhlmann
  fidelity trace formulas, together with `Fin 2` identity and `Fin 1` scalar specializations.
* `Papers.arxiv_2105_05055.trace_sq_eq_trace_mul_add_two_mul_det_fin_two`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_fin_two`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_fin_two_of_det_eq_one`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_fin_two_eq_sqrt_re_trace_add_two`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_fin_two_ne_literal_of_two_smul_one`: exact $2 \times 2$
  qubit Uhlmann fidelity formula, its unimodular specialization, and a counterexample to omitting
  the inner square root around $\det(AB)$.

## Source correspondence

* Section 1 (``) and Section 4 (``): `uhlmannSandwich`,
  `uhlmannFidelity`, `uhlmannFidelity_nonneg`, `uhlmannFidelity_self`,
  `uhlmannFidelity_self_of_isDensityMatrix`, `uhlmannFidelity_smul`, `uhlmannFidelity_inv_smul`,
  `uhlmannFidelity_conj_of_unitary`.
* Section 4 (``), direct-sum and parity-tensor decomposition:
  `cfc_sqrt_fromBlocks_zero`, `uhlmannSandwich_fromBlocks_zero`, `uhlmannFidelity_fromBlocks_zero`,
  `uhlmannSandwich_posParityTensor`, `uhlmannSandwich_negParityTensor`,
  `uhlmannFidelity_posParityTensor`, `uhlmannFidelity_negParityTensor`.
* Section 4 (``), $2 \times 2$ qubit fidelity formula:
  `trace_sq_eq_trace_mul_add_two_mul_det_fin_two`, `uhlmannFidelity_fin_two`,
  `uhlmannFidelity_fin_two_of_det_eq_one`, `uhlmannFidelity_fin_two_eq_sqrt_re_trace_add_two`,
  `uhlmannFidelity_fin_two_ne_literal_of_two_smul_one`.

## Formalization Notes

* In Section 4 (``), the $2 \times 2$ fidelity formula is printed as
  $\mathrm{Tr}(\sqrt{\sqrt{\tilde\rho_k^{(p)}}\tilde\sigma_k^{(p)}\sqrt{\tilde\rho_k^{(p)}}}) =
  [\mathrm{Tr}(\tilde\rho_k^{(p)}\tilde\sigma_k^{(p)}) +
  2\det(\tilde\rho_k^{(p)}\tilde\sigma_k^{(p)})]^{1/2}$, omitting the square root around
  $\det(\tilde\rho_k^{(p)}\tilde\sigma_k^{(p)})$. For general positive semidefinite $2 \times 2$
  matrices $A, B$, the exact formula is $\sqrt{\mathrm{Re}\,\mathrm{Tr}(AB) +
  2\sqrt{\mathrm{Re}\,\det(AB)}}$ (`uhlmannFidelity_fin_two`), and omitting the inner square
  root fails whenever $\det(AB) \notin \{0, 1\}$, e.g., for $A = B = 2 I_2$
  (`uhlmannFidelity_fin_two_ne_literal_of_two_smul_one`). On the unimodular thermal blocks
  $\tilde\rho_k^{(p)}$ and $\tilde\sigma_k^{(p)}$, $\det(\tilde\rho_k^{(p)}\tilde\sigma_k^{(p)})
  = 1$, so $\sqrt{\det} = \det = 1$ and the printed formula holds in that specialization
  (`uhlmannFidelity_fin_two_of_det_eq_one`).
-/

public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2105_05055

/-! ### 1. Operator-Theoretic Uhlmann Fidelity -/

section UhlmannFidelity

section ClassicalSqrt

private lemma cfc_sqrt_classical_eq {α : Type*} [Fintype α]
    (d : DecidableEq α := by infer_instance) (A : Matrix α α ℂ) :
    (have _ := Classical.decEq α; CFC.sqrt A) = (have _ := d; CFC.sqrt A) := by
  cases Subsingleton.elim (Classical.decEq α) d
  rfl

/-- For positive semidefinite $\sigma$, the sandwich $\sqrt{\rho}\,\sigma\,\sqrt{\rho}$ is
positive semidefinite. -/
theorem posSemidef_sqrt_mul_mul_sqrt {n : Type*} [Fintype n] (ρ : Matrix n n ℂ)
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    have _ := Classical.decEq n
    (CFC.sqrt ρ * σ * CFC.sqrt ρ).PosSemidef := by
  classical
  have h := hσ.conjTranspose_mul_mul_same (CFC.sqrt ρ)
  rwa [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq] at h

/-- Positive real scaling of the CFC square root:
`CFC.sqrt ((a : ℂ) • ρ) = (√a : ℂ) • CFC.sqrt ρ` for `0 ≤ a` and positive semidefinite `ρ`. -/
theorem cfc_sqrt_ofReal_smul {n : Type*} [Fintype n] {a : ℝ} (ha : 0 ≤ a)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    have _ := Classical.decEq n
    CFC.sqrt ((a : ℂ) • ρ) = (Real.sqrt a : ℂ) • CFC.sqrt ρ := by
  classical
  refine CFC.sqrt_unique ?_ ?_
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg,
      ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  · exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).smul (Real.sqrt_nonneg a)).nonneg

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) commutes with `CFC.sqrt` on positive
semidefinite matrices. -/
theorem cfc_sqrt_conj_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    have _ := Classical.decEq m
    CFC.sqrt (W * A * Wᴴ) = W * CFC.sqrt A * Wᴴ := by
  classical
  refine CFC.sqrt_unique ?_ ?_
  · calc (W * CFC.sqrt A * Wᴴ) * (W * CFC.sqrt A * Wᴴ)
        = W * CFC.sqrt A * (Wᴴ * W) * CFC.sqrt A * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (CFC.sqrt A * CFC.sqrt A) * Wᴴ := by
            rw [hW, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = W * A * Wᴴ := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
  · have hsqrt : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hconj := hsqrt.mul_mul_conjTranspose_same W
    exact hconj.nonneg

end ClassicalSqrt

section WithDecidableEq

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator-theoretic Uhlmann sandwich $\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}$ for complex
matrices $\rho, \sigma \in \mathrm{Matrix}\,n\,n\,\mathbb{C}$. -/
def uhlmannSandwich (ρ σ : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)

/-- Definitional expansion of `uhlmannSandwich`. -/
theorem uhlmannSandwich_def (ρ σ : Matrix n n ℂ) :
    uhlmannSandwich ρ σ = CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ) := by rfl

/-- The real-valued Uhlmann fidelity
$F(\rho, \sigma) = \mathrm{Re}\,\mathrm{Tr}(\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}})$ for
complex matrices $\rho, \sigma \in \mathrm{Matrix}\,n\,n\,\mathbb{C}$. -/
def uhlmannFidelity (ρ σ : Matrix n n ℂ) : ℝ :=
  RCLike.re (uhlmannSandwich ρ σ).trace

/-- Definitional expansion of `uhlmannFidelity`. -/
theorem uhlmannFidelity_def (ρ σ : Matrix n n ℂ) :
    uhlmannFidelity ρ σ = RCLike.re (uhlmannSandwich ρ σ).trace := by rfl

/-- The Uhlmann sandwich $\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}$ is always positive
semidefinite. -/
theorem posSemidef_uhlmannSandwich (ρ σ : Matrix n n ℂ) : (uhlmannSandwich ρ σ).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- For positive semidefinite $\sigma$, the square of `uhlmannSandwich ρ σ` equals
$\sqrt{\rho}\,\sigma\,\sqrt{\rho}$. -/
theorem uhlmannSandwich_mul_self (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    uhlmannSandwich ρ σ * uhlmannSandwich ρ σ = CFC.sqrt ρ * σ * CFC.sqrt ρ := by
  rw [uhlmannSandwich_def]
  have hpos : (CFC.sqrt ρ * σ * CFC.sqrt ρ).PosSemidef := by
    rw [← cfc_sqrt_classical_eq ‹_› ρ]
    exact posSemidef_sqrt_mul_mul_sqrt ρ hσ
  exact CFC.sqrt_mul_sqrt_self _ hpos.nonneg

/-- The trace of `uhlmannSandwich ρ σ` is real and equals `(uhlmannFidelity ρ σ : ℂ)`. -/
theorem trace_uhlmannSandwich (ρ σ : Matrix n n ℂ) :
    (uhlmannSandwich ρ σ).trace = (uhlmannFidelity ρ σ : ℂ) := by
  have htr : 0 ≤ (uhlmannSandwich ρ σ).trace := (posSemidef_uhlmannSandwich ρ σ).trace_nonneg
  obtain ⟨_, him⟩ := Complex.nonneg_iff.mp htr
  rw [uhlmannFidelity_def]
  exact Complex.ext rfl (by simp [him])

/-- The Uhlmann fidelity is nonnegative for all matrices $\rho, \sigma$. -/
theorem uhlmannFidelity_nonneg (ρ σ : Matrix n n ℂ) : 0 ≤ uhlmannFidelity ρ σ := by
  have htr : 0 ≤ (uhlmannSandwich ρ σ).trace := (posSemidef_uhlmannSandwich ρ σ).trace_nonneg
  exact (Complex.nonneg_iff.mp htr).1

/-- For positive semidefinite $\rho$, `uhlmannSandwich ρ ρ = ρ`. -/
theorem uhlmannSandwich_self {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    uhlmannSandwich ρ ρ = ρ := by
  rw [uhlmannSandwich_def]
  have hsq : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hsand : CFC.sqrt ρ * ρ * CFC.sqrt ρ = ρ * ρ := by
    calc
      CFC.sqrt ρ * ρ * CFC.sqrt ρ = CFC.sqrt ρ * (CFC.sqrt ρ * CFC.sqrt ρ) * CFC.sqrt ρ := by
        rw [hsq]
      _ = (CFC.sqrt ρ * CFC.sqrt ρ) * (CFC.sqrt ρ * CFC.sqrt ρ) := by simp only [Matrix.mul_assoc]
      _ = ρ * ρ := by rw [hsq]
  rw [hsand]
  exact CFC.sqrt_unique rfl hρ.nonneg

/-- For positive semidefinite $\rho$, `uhlmannFidelity ρ ρ = RCLike.re ρ.trace`. -/
theorem uhlmannFidelity_self {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    uhlmannFidelity ρ ρ = RCLike.re ρ.trace := by
  rw [uhlmannFidelity_def, uhlmannSandwich_self hρ]

/-- For a density matrix $\rho$, the self-fidelity equals $1$. -/
theorem uhlmannFidelity_self_of_isDensityMatrix {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    uhlmannFidelity ρ ρ = 1 := by
  rw [uhlmannFidelity_self hρ.posSemidef, hρ.re_trace]

/-- Positive scalar scaling of `uhlmannSandwich`: for `0 ≤ a`, `0 ≤ b` and positive semidefinite
$\rho, \sigma$,
`uhlmannSandwich ((a : ℂ) • ρ) ((b : ℂ) • σ) = (√(a * b) : ℂ) • uhlmannSandwich ρ σ`. -/
theorem uhlmannSandwich_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannSandwich ((a : ℂ) • ρ) ((b : ℂ) • σ) =
      (Real.sqrt (a * b) : ℂ) • uhlmannSandwich ρ σ := by
  rw [uhlmannSandwich_def, ← cfc_sqrt_classical_eq ‹_› ((a : ℂ) • ρ), cfc_sqrt_ofReal_smul ha hρ,
    cfc_sqrt_classical_eq ‹_› ρ]
  have hsand_eq :
      ((Real.sqrt a : ℂ) • CFC.sqrt ρ) * ((b : ℂ) • σ) * ((Real.sqrt a : ℂ) • CFC.sqrt ρ) =
        ((a * b : ℝ) : ℂ) • (CFC.sqrt ρ * σ * CFC.sqrt ρ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc
      Real.sqrt a * (b * Real.sqrt a) = (Real.sqrt a * Real.sqrt a) * b := by ring
      _ = a * b := by rw [Real.mul_self_sqrt ha]
  have hpos : (CFC.sqrt ρ * σ * CFC.sqrt ρ).PosSemidef := by
    rw [← cfc_sqrt_classical_eq ‹_› ρ]
    exact posSemidef_sqrt_mul_mul_sqrt ρ hσ
  rw [hsand_eq, ← cfc_sqrt_classical_eq ‹_› (((a * b : ℝ) : ℂ) • (CFC.sqrt ρ * σ * CFC.sqrt ρ)),
    cfc_sqrt_ofReal_smul (mul_nonneg ha hb) hpos, cfc_sqrt_classical_eq ‹_›, uhlmannSandwich_def]

/-- Positive scalar scaling of `uhlmannFidelity`: for `0 ≤ a`, `0 ≤ b` and positive semidefinite
$\rho, \sigma$, `uhlmannFidelity ((a : ℂ) • ρ) ((b : ℂ) • σ) = √(a * b) * uhlmannFidelity ρ σ`. -/
theorem uhlmannFidelity_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannFidelity ((a : ℂ) • ρ) ((b : ℂ) • σ) = Real.sqrt (a * b) * uhlmannFidelity ρ σ := by
  rw [uhlmannFidelity_def, uhlmannSandwich_smul ha hb hρ hσ, Matrix.trace_smul, smul_eq_mul,
    RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, uhlmannFidelity_def, RCLike.re_eq_complex_re]

/-- Partition-function normalization scaling of `uhlmannFidelity`: for `0 < Z₁`, `0 < Z₂` and
positive semidefinite $\rho, \sigma$,
`uhlmannFidelity ((Z₁ : ℂ)⁻¹ • ρ) ((Z₂ : ℂ)⁻¹ • σ) = uhlmannFidelity ρ σ / √(Z₁ * Z₂)`. -/
theorem uhlmannFidelity_inv_smul {Z₁ Z₂ : ℝ} (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannFidelity ((Z₁ : ℂ)⁻¹ • ρ) ((Z₂ : ℂ)⁻¹ • σ) =
      uhlmannFidelity ρ σ / Real.sqrt (Z₁ * Z₂) := by
  have h1 : ((Z₁ : ℂ)⁻¹) = ((Z₁⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv]
  have h2 : ((Z₂ : ℂ)⁻¹) = ((Z₂⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv]
  rw [h1, h2, uhlmannFidelity_smul (inv_nonneg.mpr hZ₁.le) (inv_nonneg.mpr hZ₂.le) hρ hσ,
    ← mul_inv, Real.sqrt_inv, ← div_eq_inv_mul, mul_comm, div_eq_mul_inv]

/-- Conjugation by an isometry `U : Matrix m n ℂ` (`Uᴴ * U = 1`) commutes with `uhlmannSandwich`
on positive semidefinite $\rho, \sigma$. -/
theorem uhlmannSandwich_conj_of_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m n ℂ} (hU₁ : Uᴴ * U = 1)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannSandwich (U * ρ * Uᴴ) (U * σ * Uᴴ) = U * uhlmannSandwich ρ σ * Uᴴ := by
  rw [uhlmannSandwich_def, ← cfc_sqrt_classical_eq ‹_› (U * ρ * Uᴴ),
    cfc_sqrt_conj_of_isometry hU₁ hρ, cfc_sqrt_classical_eq ‹_› ρ]
  have hsand :
      (U * CFC.sqrt ρ * Uᴴ) * (U * σ * Uᴴ) * (U * CFC.sqrt ρ * Uᴴ) =
        U * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Uᴴ := by
    calc (U * CFC.sqrt ρ * Uᴴ) * (U * σ * Uᴴ) * (U * CFC.sqrt ρ * Uᴴ)
        = U * CFC.sqrt ρ * (Uᴴ * U) * σ * (Uᴴ * U) * CFC.sqrt ρ * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Uᴴ := by
            rw [hU₁, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hpos : (CFC.sqrt ρ * σ * CFC.sqrt ρ).PosSemidef := by
    rw [← cfc_sqrt_classical_eq ‹_› ρ]
    exact posSemidef_sqrt_mul_mul_sqrt ρ hσ
  rw [hsand, ← cfc_sqrt_classical_eq ‹_› (U * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Uᴴ),
    cfc_sqrt_conj_of_isometry hU₁ hpos, cfc_sqrt_classical_eq ‹_›, uhlmannSandwich_def]

/-- Unitary/isometric invariance of `uhlmannFidelity`: for `U : Matrix m n ℂ` with `Uᴴ * U = 1`
and positive semidefinite $\rho, \sigma$,
`uhlmannFidelity (U * ρ * Uᴴ) (U * σ * Uᴴ) = uhlmannFidelity ρ σ`. -/
theorem uhlmannFidelity_conj_of_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m n ℂ} (hU₁ : Uᴴ * U = 1)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannFidelity (U * ρ * Uᴴ) (U * σ * Uᴴ) = uhlmannFidelity ρ σ := by
  rw [uhlmannFidelity_def, uhlmannSandwich_conj_of_unitary hU₁ hρ hσ,
    Matrix.trace_conj_of_conjTranspose_mul_self hU₁, uhlmannFidelity_def]

end WithDecidableEq
end UhlmannFidelity

/-! ### 2. Block-Diagonal Direct-Sum Additivity and Parity-Projected Tensor Fidelity -/

section DirectSumAndParity

/-- Block-diagonal square-root commutation: for positive semidefinite blocks $A$ and $B$,
$\sqrt{A \oplus B} = \sqrt{A} \oplus \sqrt{B}$. -/
theorem cfc_sqrt_fromBlocks_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    have _ := Classical.decEq m
    have _ := Classical.decEq n
    CFC.sqrt (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B) := by
  classical
  refine CFC.sqrt_unique ?_ ?_
  · simp [Matrix.fromBlocks_multiply, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  · exact (posSemidef_fromBlocks_zero
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))).nonneg

/-- Block-diagonal commutation for the Uhlmann sandwich: for positive semidefinite blocks
$\rho_1, \rho_2, \sigma_1, \sigma_2$,
`uhlmannSandwich (fromBlocks ρ₁ 0 0 ρ₂) (fromBlocks σ₁ 0 0 σ₂) =`
`fromBlocks (uhlmannSandwich ρ₁ σ₁) 0 0 (uhlmannSandwich ρ₂ σ₂)`. -/
theorem uhlmannSandwich_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ₁ σ₁ : Matrix m m ℂ} {ρ₂ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    uhlmannSandwich (Matrix.fromBlocks ρ₁ 0 0 ρ₂) (Matrix.fromBlocks σ₁ 0 0 σ₂) =
      Matrix.fromBlocks (uhlmannSandwich ρ₁ σ₁) 0 0 (uhlmannSandwich ρ₂ σ₂) := by
  rw [uhlmannSandwich_def, ← cfc_sqrt_classical_eq inferInstance (Matrix.fromBlocks ρ₁ 0 0 ρ₂),
    cfc_sqrt_fromBlocks_zero hρ₁ hρ₂, cfc_sqrt_classical_eq ‹_› ρ₁,
    cfc_sqrt_classical_eq ‹_› ρ₂]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hpos₁ : (CFC.sqrt ρ₁ * σ₁ * CFC.sqrt ρ₁).PosSemidef := by
    rw [← cfc_sqrt_classical_eq ‹_› ρ₁]
    exact posSemidef_sqrt_mul_mul_sqrt ρ₁ hσ₁
  have hpos₂ : (CFC.sqrt ρ₂ * σ₂ * CFC.sqrt ρ₂).PosSemidef := by
    rw [← cfc_sqrt_classical_eq ‹_› ρ₂]
    exact posSemidef_sqrt_mul_mul_sqrt ρ₂ hσ₂
  rw [← cfc_sqrt_classical_eq inferInstance
      (Matrix.fromBlocks (CFC.sqrt ρ₁ * σ₁ * CFC.sqrt ρ₁) 0 0
        (CFC.sqrt ρ₂ * σ₂ * CFC.sqrt ρ₂)),
    cfc_sqrt_fromBlocks_zero hpos₁ hpos₂, cfc_sqrt_classical_eq ‹_›, cfc_sqrt_classical_eq ‹_›]
  rfl

/-- Direct-sum additivity of Uhlmann fidelity: for positive semidefinite blocks
$\rho_1, \rho_2, \sigma_1, \sigma_2$,
$F(\rho_1 \oplus \rho_2, \sigma_1 \oplus \sigma_2) = F(\rho_1, \sigma_1) + F(\rho_2, \sigma_2)$. -/
theorem uhlmannFidelity_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ₁ σ₁ : Matrix m m ℂ} {ρ₂ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    uhlmannFidelity (Matrix.fromBlocks ρ₁ 0 0 ρ₂) (Matrix.fromBlocks σ₁ 0 0 σ₂) =
      uhlmannFidelity ρ₁ σ₁ + uhlmannFidelity ρ₂ σ₂ := by
  have htr : ∀ A : Matrix m m ℂ, ∀ D : Matrix n n ℂ,
      (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
    intro A D; simp [Matrix.trace]
  rw [uhlmannFidelity_def, uhlmannSandwich_fromBlocks_zero hρ₁ hρ₂ hσ₁ hσ₂,
    htr, map_add, uhlmannFidelity_def, uhlmannFidelity_def]

/-- Padding positive semidefinite matrices by a zero direct-sum block preserves Uhlmann fidelity. -/
theorem uhlmannFidelity_fromBlocks_zero_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannFidelity (Matrix.fromBlocks ρ 0 0 (0 : Matrix n n ℂ))
        (Matrix.fromBlocks σ 0 0 (0 : Matrix n n ℂ)) =
      uhlmannFidelity ρ σ := by
  rw [uhlmannFidelity_fromBlocks_zero hρ Matrix.PosSemidef.zero hσ Matrix.PosSemidef.zero,
    uhlmannFidelity_self Matrix.PosSemidef.zero, Matrix.trace_zero, map_zero, add_zero]

section ParityTensorFidelity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dp dn : ι → Type*}
  [∀ i, Fintype (dp i)] [∀ i, Fintype (dn i)]
  [∀ i, DecidableEq (dp i)] [∀ i, DecidableEq (dn i)]

/-- Uhlmann sandwich commutation for positive parity-projected tensor products. -/
theorem uhlmannSandwich_posParityTensor
    {ρp σp : ∀ i, Matrix (dp i) (dp i) ℂ} {ρn σn : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hρp : ∀ i, (ρp i).PosSemidef) (hρn : ∀ i, (ρn i).PosSemidef)
    (hσp : ∀ i, (σp i).PosSemidef) (hσn : ∀ i, (σn i).PosSemidef) :
    uhlmannSandwich (posParityTensor ρp ρn) (posParityTensor σp σn) =
      posParityTensor (fun i ↦ uhlmannSandwich (ρp i) (σp i))
        (fun i ↦ uhlmannSandwich (ρn i) (σn i)) := by
  simpa only [uhlmannSandwich_def] using cfc_sqrt_sandwich_posParityTensor hρp hρn hσp hσn

/-- Uhlmann sandwich commutation for negative parity-projected tensor products. -/
theorem uhlmannSandwich_negParityTensor
    {ρp σp : ∀ i, Matrix (dp i) (dp i) ℂ} {ρn σn : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hρp : ∀ i, (ρp i).PosSemidef) (hρn : ∀ i, (ρn i).PosSemidef)
    (hσp : ∀ i, (σp i).PosSemidef) (hσn : ∀ i, (σn i).PosSemidef) :
    uhlmannSandwich (negParityTensor ρp ρn) (negParityTensor σp σn) =
      negParityTensor (fun i ↦ uhlmannSandwich (ρp i) (σp i))
        (fun i ↦ uhlmannSandwich (ρn i) (σn i)) := by
  simpa only [uhlmannSandwich_def] using cfc_sqrt_sandwich_negParityTensor hρp hρn hσp hσn

/-- Positive parity-projected tensor Uhlmann fidelity formula: for positive semidefinite mode
blocks $\rho_i^{(p)}, \rho_i^{(n)}, \sigma_i^{(p)}, \sigma_i^{(n)}$,
$F(\mathcal{P}(\bigotimes_i \rho_i), \mathcal{P}(\bigotimes_i \sigma_i)) = \frac{1}{2}\left(
\prod_i (F(\rho_i^{(p)}, \sigma_i^{(p)}) + F(\rho_i^{(n)}, \sigma_i^{(n)})) +
\prod_i (F(\rho_i^{(p)}, \sigma_i^{(p)}) - F(\rho_i^{(n)}, \sigma_i^{(n)}))\right)$. -/
theorem uhlmannFidelity_posParityTensor
    {ρp σp : ∀ i, Matrix (dp i) (dp i) ℂ} {ρn σn : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hρp : ∀ i, (ρp i).PosSemidef) (hρn : ∀ i, (ρn i).PosSemidef)
    (hσp : ∀ i, (σp i).PosSemidef) (hσn : ∀ i, (σn i).PosSemidef) :
    uhlmannFidelity (posParityTensor ρp ρn) (posParityTensor σp σn) =
      (1 / 2 : ℝ) *
        (∏ i : ι, (uhlmannFidelity (ρp i) (σp i) + uhlmannFidelity (ρn i) (σn i)) +
          ∏ i : ι, (uhlmannFidelity (ρp i) (σp i) - uhlmannFidelity (ρn i) (σn i))) := by
  rw [uhlmannFidelity_def, uhlmannSandwich_posParityTensor hρp hρn hσp hσn, trace_posParityTensor]
  simp_rw [trace_uhlmannSandwich]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  norm_cast

/-- Negative parity-projected tensor Uhlmann fidelity formula: for positive semidefinite mode
blocks $\rho_i^{(p)}, \rho_i^{(n)}, \sigma_i^{(p)}, \sigma_i^{(n)}$,
$F(\mathcal{N}(\bigotimes_i \rho_i), \mathcal{N}(\bigotimes_i \sigma_i)) = \frac{1}{2}\left(
\prod_i (F(\rho_i^{(p)}, \sigma_i^{(p)}) + F(\rho_i^{(n)}, \sigma_i^{(n)})) -
\prod_i (F(\rho_i^{(p)}, \sigma_i^{(p)}) - F(\rho_i^{(n)}, \sigma_i^{(n)}))\right)$. -/
theorem uhlmannFidelity_negParityTensor
    {ρp σp : ∀ i, Matrix (dp i) (dp i) ℂ} {ρn σn : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hρp : ∀ i, (ρp i).PosSemidef) (hρn : ∀ i, (ρn i).PosSemidef)
    (hσp : ∀ i, (σp i).PosSemidef) (hσn : ∀ i, (σn i).PosSemidef) :
    uhlmannFidelity (negParityTensor ρp ρn) (negParityTensor σp σn) =
      (1 / 2 : ℝ) *
        (∏ i : ι, (uhlmannFidelity (ρp i) (σp i) + uhlmannFidelity (ρn i) (σn i)) -
          ∏ i : ι, (uhlmannFidelity (ρp i) (σp i) - uhlmannFidelity (ρn i) (σn i))) := by
  rw [uhlmannFidelity_def, uhlmannSandwich_negParityTensor hρp hρn hσp hσn, trace_negParityTensor]
  simp_rw [trace_uhlmannSandwich]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  norm_cast

end ParityTensorFidelity

/-- On `Fin 2`, the Uhlmann fidelity of the $2 \times 2$ identity matrix with itself equals $2$. -/
theorem uhlmannFidelity_one_fin_two :
    uhlmannFidelity (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 2 := by
  rw [uhlmannFidelity_self Matrix.PosSemidef.one]
  simp [Matrix.trace]

/-- On `Fin 1`, for nonnegative scalars `a, b : ℝ`, the Uhlmann fidelity of the $1 \times 1$
matrices with entries `a` and `b` equals `√(a * b)`. -/
theorem uhlmannFidelity_fin_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uhlmannFidelity (Matrix.of fun _ _ : Fin 1 ↦ (a : ℂ))
      (Matrix.of fun _ _ : Fin 1 ↦ (b : ℂ)) = Real.sqrt (a * b) := by
  have hA : (Matrix.of fun _ _ : Fin 1 ↦ (a : ℂ)) =
      (a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hB : (Matrix.of fun _ _ : Fin 1 ↦ (b : ℂ)) =
      (b : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hA, hB, uhlmannFidelity_smul ha hb Matrix.PosSemidef.one Matrix.PosSemidef.one,
    uhlmannFidelity_self Matrix.PosSemidef.one]
  simp [Matrix.trace]

end DirectSumAndParity

/-! ### 3. The $2 \times 2$ Qubit Uhlmann Fidelity Formula -/

section QubitFidelityFormula

/-- Entrywise $2 \times 2$ Cayley–Hamilton trace identity: for any $2 \times 2$ complex matrix
$S$, $(\mathrm{Tr}\,S)^2 = \mathrm{Tr}(S^2) + 2\det(S)$. -/
theorem trace_sq_eq_trace_mul_add_two_mul_det_fin_two (S : Matrix (Fin 2) (Fin 2) ℂ) :
    S.trace ^ 2 = (S * S).trace + 2 * S.det := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.det_fin_two,
    Fin.sum_univ_two]
  ring

/-- Exact $2 \times 2$ qubit Uhlmann fidelity formula: for any positive semidefinite $2 \times 2$
complex matrices $A$ and $B$,
$F(A, B) = \sqrt{\mathrm{Re}\,\mathrm{Tr}(AB) + 2\sqrt{\mathrm{Re}\,\det(AB)}}$. -/
theorem uhlmannFidelity_fin_two {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    uhlmannFidelity A B =
      Real.sqrt (RCLike.re (A * B).trace + 2 * Real.sqrt (RCLike.re (A * B).det)) := by
  set S : Matrix (Fin 2) (Fin 2) ℂ := uhlmannSandwich A B
  have hS_sq : S * S = CFC.sqrt A * B * CFC.sqrt A := uhlmannSandwich_mul_self A hB
  have htr_sq : (S * S).trace = (A * B).trace := by
    rw [hS_sq, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.trace_mul_comm]
  have hdet_S : S.det = RCLike.sqrt (CFC.sqrt A * B * CFC.sqrt A).det := by
    dsimp only [S]
    rw [uhlmannSandwich_def]
    exact (posSemidef_sqrt_mul_mul_sqrt A hB).det_sqrt
  have hdet_sand : (CFC.sqrt A * B * CFC.sqrt A).det = (A * B).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.det_mul]
  have hdet_nonneg : 0 ≤ (A * B).det := by
    rw [Matrix.det_mul]
    exact mul_nonneg hA.det_nonneg hB.det_nonneg
  have hdet_S_eq : S.det = (Real.sqrt (RCLike.re (A * B).det) : ℂ) := by
    rw [hdet_S, hdet_sand, RCLike.sqrt_of_nonneg hdet_nonneg]
    rfl
  have htr_eq : S.trace = (uhlmannFidelity A B : ℂ) := trace_uhlmannSandwich A B
  have htr_AB_real : (A * B).trace = (RCLike.re (A * B).trace : ℂ) := by
    have hnn : 0 ≤ (CFC.sqrt A * B * CFC.sqrt A).trace :=
      (posSemidef_sqrt_mul_mul_sqrt A hB).trace_nonneg
    rw [← hS_sq, htr_sq] at hnn
    obtain ⟨_, him⟩ := Complex.nonneg_iff.mp hnn
    exact Complex.ext rfl (by simp [him])
  have hid := trace_sq_eq_trace_mul_add_two_mul_det_fin_two S
  rw [htr_eq, htr_sq, htr_AB_real, hdet_S_eq] at hid
  have hre : uhlmannFidelity A B ^ 2 =
      RCLike.re (A * B).trace + 2 * Real.sqrt (RCLike.re (A * B).det) := by
    have hc := congrArg Complex.re hid
    simpa [sq] using hc
  rw [← hre, Real.sqrt_sq (uhlmannFidelity_nonneg A B)]

/-- Unimodular $2 \times 2$ qubit Uhlmann fidelity formula: for positive semidefinite $2 \times 2$
matrices $A, B$ with $\det(AB) = 1$,
$F(A, B) = \sqrt{\mathrm{Re}\,\mathrm{Tr}(AB) + 2\,\mathrm{Re}\,\det(AB)}$. -/
theorem uhlmannFidelity_fin_two_of_det_eq_one {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hdet : (A * B).det = 1) :
    uhlmannFidelity A B =
      Real.sqrt (RCLike.re (A * B).trace + 2 * RCLike.re (A * B).det) := by
  rw [uhlmannFidelity_fin_two hA hB, hdet]
  simp

/-- Unimodular $2 \times 2$ qubit Uhlmann fidelity formula in simplified form: for positive
semidefinite $2 \times 2$ matrices $A, B$ with $\det(AB) = 1$,
$F(A, B) = \sqrt{\mathrm{Re}\,\mathrm{Tr}(AB) + 2}$. -/
theorem uhlmannFidelity_fin_two_eq_sqrt_re_trace_add_two {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hdet : (A * B).det = 1) :
    uhlmannFidelity A B = Real.sqrt (RCLike.re (A * B).trace + 2) := by
  rw [uhlmannFidelity_fin_two_of_det_eq_one hA hB hdet, hdet]
  simp

/-- Counterexample to omitting the inner square root around $\det(AB)$ in the $2 \times 2$ qubit
fidelity formula: for $A = 2 I_2$, $\det(A^2) = 16 \neq 1$, and
$F(A, A) = 4 \neq \sqrt{40} = \sqrt{\mathrm{Re}\,\mathrm{Tr}(A^2) + 2\,\mathrm{Re}\,\det(A^2)}$. -/
theorem uhlmannFidelity_fin_two_ne_literal_of_two_smul_one :
    let A : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    uhlmannFidelity A A ≠ Real.sqrt (RCLike.re (A * A).trace + 2 * RCLike.re (A * A).det) := by
  intro A heq
  have hA_eq : A = ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [A]
  have hlhs : uhlmannFidelity A A = 4 := by
    rw [hA_eq, uhlmannFidelity_smul (by norm_num) (by norm_num)
      Matrix.PosSemidef.one Matrix.PosSemidef.one, uhlmannFidelity_one_fin_two,
      ← sq, Real.sqrt_sq (by norm_num)]
    norm_num
  have htr : RCLike.re (A * A).trace = 8 := by
    simp [A, Matrix.trace]
    norm_num
  have hdet : RCLike.re (A * A).det = 16 := by
    simp [A]
    norm_num
  rw [hlhs, htr, hdet] at heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end QubitFidelityFormula

end Papers.arxiv_2105_05055
