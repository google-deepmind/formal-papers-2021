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

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis

/-!
# Core Definitions for $n$-Mode Quantum Gaussian States and Entropies

This module collects the canonical definitions, carriers, and `@[simp]` / `@[ext]` APIs for the
formalization of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy
of two $n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `Papers.arxiv_2102_06708.canonicalBasis`, `Papers.arxiv_2102_06708.diracInner`,
  `Papers.arxiv_2102_06708.toRealPhase`, `Papers.arxiv_2102_06708.ofRealPhase`,
  `Papers.arxiv_2102_06708.symplecticForm`: complex phase space $\mathbb{C}^n \simeq
  \mathbb{R}^{2n}$, Dirac inner product, and symplectic form via `Matrix.symplecticJ`.
* `Papers.arxiv_2102_06708.uncertaintyMatrix`,
  `Papers.arxiv_2102_06708.IsGaussianCovariance`, `Papers.arxiv_2102_06708.GaussianState`,
  `Papers.arxiv_2102_06708.charFun`, `Papers.arxiv_2102_06708.weylShift`,
  `Papers.arxiv_2102_06708.symplecticAction`:
  quantum uncertainty condition $C + \frac{i}{2}J \ge 0$, $n$-mode Gaussian states, quantum
  characteristic function, Weyl translation, and symplectic symmetries.
* `Papers.arxiv_2102_06708.BosonFockSpace`, `Papers.arxiv_2102_06708.fockBasis`,
  `Papers.arxiv_2102_06708.vacuumState`, `Papers.arxiv_2102_06708.posOp`,
  `Papers.arxiv_2102_06708.momOp`, `Papers.arxiv_2102_06708.posFieldOp`,
  `Papers.arxiv_2102_06708.momFieldOp`, `Papers.arxiv_2102_06708.annihilateOp`,
  `Papers.arxiv_2102_06708.createOp`, `Papers.arxiv_2102_06708.weylOp`: $n$-mode boson Fock
  space $L^2(\mathbb{R}^n)$, Hermite Fock basis, canonical observables, and Weyl operators.
* `Papers.arxiv_2102_06708.thermalFockProb`,
  `Papers.arxiv_2102_06708.cothHalf`, `Papers.arxiv_2102_06708.thermalDiag`,
  `Papers.arxiv_2102_06708.extendedGaussianVonNeumannEntropy`: thermal Fock distributions,
  structure-theorem parametrization, and von Neumann entropy (using Mathlib's `Real.binEntropy`).
* `Papers.arxiv_2102_06708.extendedGaussianRelativeEntropy`,
  `Papers.arxiv_2102_06708.extendedSrcGaussianRelativeEntropy`,
  `Papers.arxiv_2102_06708.gaussianRelativeEntropy`,
  `Papers.arxiv_2102_06708.gaussianPetzRenyi`,
  `Papers.arxiv_2102_06708.extendedGaussianPetzRenyi`: Umegaki relative entropy and Petz–Rényi
  relative entropy formulas for $n$-mode Gaussian states.

## Source correspondence

* Sections 2–6 of `arXiv:2102.06708v2` (`main.tex`).

## Formalization notes

* See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Phase space $\mathbb{C}^n \simeq \mathbb{R}^{2n}$, inner product, symplectic form -/

/-- The $k$-th canonical basis vector $e_k = (0, \dots, 1, \dots, 0)^T \in \mathbb{C}^n$
(Section 2, lines 66–70). -/
def canonicalBasis (n : ℕ) (k : Fin n) : Fin n → ℂ :=
  Pi.single k 1

theorem canonicalBasis_def (n : ℕ) (k : Fin n) :
    canonicalBasis n k = Pi.single k 1 := by rfl

@[simp]
theorem canonicalBasis_apply_self (k : Fin n) : canonicalBasis n k k = 1 :=
  Pi.single_eq_same k 1

theorem canonicalBasis_apply_ne {j k : Fin n} (h : j ≠ k) : canonicalBasis n k j = 0 :=
  Pi.single_eq_of_ne h 1

/-- The physics-convention inner product $\langle \mathbf{u} \vert \mathbf{v} \rangle =
\sum_{k=1}^n \overline{u_k} v_k$ on $\mathbb{C}^n$, conjugate-linear in $\mathbf{u}$ and linear
in $\mathbf{v}$ (Section 2, lines 58–60). -/
def diracInner (u v : Fin n → ℂ) : ℂ :=
  ∑ k : Fin n, star (u k) * v k

theorem diracInner_def (u v : Fin n → ℂ) :
    diracInner u v = ∑ k : Fin n, star (u k) * v k := by rfl

/-- Real block phase-space vector $\binom{\mathbf{x}}{\mathbf{y}} : \mathrm{Fin}\,n \oplus
\mathrm{Fin}\,n \to \mathbb{R}$ associated to $\mathbf{u} = \mathbf{x} + i\mathbf{y} \in
\mathbb{C}^n$ (Section 2, line 109). -/
def toRealPhase (u : Fin n → ℂ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun k ↦ (u k).re) (fun k ↦ (u k).im)

theorem toRealPhase_def (u : Fin n → ℂ) :
    toRealPhase u = Sum.elim (fun k ↦ (u k).re) (fun k ↦ (u k).im) := by rfl

/-- Reconstruction of $\mathbf{u} = \mathbf{x} + i\mathbf{y} \in \mathbb{C}^n$ from its real block
phase-space vector $\binom{\mathbf{x}}{\mathbf{y}} : \mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \to
\mathbb{R}$. -/
def ofRealPhase (w : Fin n ⊕ Fin n → ℝ) : Fin n → ℂ :=
  fun k ↦ ⟨w (Sum.inl k), w (Sum.inr k)⟩

theorem ofRealPhase_def (w : Fin n ⊕ Fin n → ℝ) :
    ofRealPhase w = fun k ↦ ⟨w (Sum.inl k), w (Sum.inr k)⟩ := by rfl

@[simp]
theorem toRealPhase_inl (u : Fin n → ℂ) (k : Fin n) :
    toRealPhase u (Sum.inl k) = (u k).re := by rfl

@[simp]
theorem toRealPhase_inr (u : Fin n → ℂ) (k : Fin n) :
    toRealPhase u (Sum.inr k) = (u k).im := by rfl

@[simp]
theorem ofRealPhase_re (w : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    (ofRealPhase w k).re = w (Sum.inl k) := by rfl

@[simp]
theorem ofRealPhase_im (w : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    (ofRealPhase w k).im = w (Sum.inr k) := by rfl

@[simp]
theorem ofRealPhase_toRealPhase (u : Fin n → ℂ) :
    ofRealPhase (toRealPhase u) = u := by
  ext k; rfl

@[simp]
theorem toRealPhase_ofRealPhase (w : Fin n ⊕ Fin n → ℝ) :
    toRealPhase (ofRealPhase w) = w := by
  ext (k | k) <;> rfl

@[simp]
theorem toRealPhase_zero : toRealPhase (0 : Fin n → ℂ) = 0 := by
  ext (k | k) <;> rfl

@[simp]
theorem ofRealPhase_zero : ofRealPhase (0 : Fin n ⊕ Fin n → ℝ) = 0 := by
  ext k; rfl

@[simp]
theorem toRealPhase_add (u v : Fin n → ℂ) :
    toRealPhase (u + v) = toRealPhase u + toRealPhase v := by
  ext (k | k) <;> rfl

@[simp]
theorem ofRealPhase_add (w₁ w₂ : Fin n ⊕ Fin n → ℝ) :
    ofRealPhase (w₁ + w₂) = ofRealPhase w₁ + ofRealPhase w₂ := by
  ext k; rfl

@[simp]
theorem toRealPhase_sub (u v : Fin n → ℂ) :
    toRealPhase (u - v) = toRealPhase u - toRealPhase v := by
  ext (k | k) <;> rfl

@[simp]
theorem ofRealPhase_sub (w₁ w₂ : Fin n ⊕ Fin n → ℝ) :
    ofRealPhase (w₁ - w₂) = ofRealPhase w₁ - ofRealPhase w₂ := by
  ext k; rfl

@[simp]
theorem toRealPhase_neg (u : Fin n → ℂ) :
    toRealPhase (-u) = -toRealPhase u := by
  ext (k | k) <;> rfl

@[simp]
theorem toRealPhase_smul (t : ℝ) (u : Fin n → ℂ) :
    toRealPhase (t • u) = t • toRealPhase u := by
  ext (k | k) <;> simp [toRealPhase, Complex.real_smul]

/-- The canonical real symplectic form
$\omega(\mathbf{u}, \mathbf{v}) = \binom{\mathbf{x}_1}{\mathbf{y}_1}^T J
\binom{\mathbf{x}_2}{\mathbf{y}_2} = \mathbf{x}_1^T \mathbf{y}_2 - \mathbf{y}_1^T \mathbf{x}_2$
on $\mathbb{C}^n$, built on `Matrix.symplecticJ`. -/
def symplecticForm (u v : Fin n → ℂ) : ℝ :=
  dotProduct (toRealPhase u) ((Matrix.symplecticJ n).mulVec (toRealPhase v))

theorem symplecticForm_def (u v : Fin n → ℂ) :
    symplecticForm u v =
      dotProduct (toRealPhase u) ((Matrix.symplecticJ n).mulVec (toRealPhase v)) := by rfl

/-! ### 2. Quantum Gaussian states, characteristic functions, and symplectic symmetries -/

/-- The complexified Robertson–Schrödinger uncertainty matrix $C + \frac{i}{2} J$ of Eq. (2.12). -/
def uncertaintyMatrix (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  C.map Complex.ofReal + (Complex.I / 2) • (Matrix.symplecticJ n).map Complex.ofReal

theorem uncertaintyMatrix_def (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    uncertaintyMatrix C =
      C.map Complex.ofReal + (Complex.I / 2) • (Matrix.symplecticJ n).map Complex.ofReal := by rfl

/-- A $2n \times 2n$ real matrix $C$ is a quantum Gaussian covariance matrix if $C$ is positive
definite and $C + \frac{i}{2} J \ge 0$ (Section 2, lines 131–134, Eq. 2.12). -/
structure IsGaussianCovariance (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop where
  /-- The covariance matrix $C$ is real symmetric positive definite. -/
  posDef : C.PosDef
  /-- The Robertson–Schrödinger uncertainty matrix $C + \frac{i}{2} J$ is positive semidefinite
  (Eq. 2.12). -/
  uncertainty_posSemidef : (uncertaintyMatrix C).PosSemidef

/-- An $n$-mode quantum Gaussian state $\rho(\mathbf{m}, C)$ characterized by its annihilation mean
$\mathbf{m} \in \mathbb{C}^n$ and quantum Gaussian covariance matrix $C$ (Section 2, line 169). -/
@[ext]
structure GaussianState (n : ℕ) where
  /-- The annihilation mean $\mathbf{m} \in \mathbb{C}^n$ defined by
  $\langle a(\mathbf{u}) \rangle_\rho = \langle \mathbf{u} \vert \mathbf{m} \rangle$ (Eq. 2.4). -/
  mean : Fin n → ℂ
  /-- The $2n \times 2n$ real covariance matrix $C$ of the momentum observables $p(\mathbf{u})$
  (Eq. 2.11). -/
  cov : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  /-- Proof that `cov` is a valid quantum Gaussian covariance matrix ($C > 0$ and
  $C + \frac{i}{2} J \ge 0$). -/
  cov_isGaussian : IsGaussianCovariance cov

/-- The variance quadratic form $\binom{\mathbf{x}}{\mathbf{y}}^T C \binom{\mathbf{x}}{\mathbf{y}}$
of the observable $p(\mathbf{x} + i\mathbf{y})$ (Eq. 2.11, 2.15). -/
def quadVar (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (u : Fin n → ℂ) : ℝ :=
  dotProduct (toRealPhase u) (C.mulVec (toRealPhase u))

theorem quadVar_def (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (u : Fin n → ℂ) :
    quadVar C u = dotProduct (toRealPhase u) (C.mulVec (toRealPhase u)) := by rfl

/-- The exponent of the quantum characteristic function $\widehat{\rho}(\mathbf{x} + i\mathbf{y})$
following Eq. (2.17)–(2.18): $-2i\,\omega(\mathbf{u}, \mathbf{m}) - q_C(\mathbf{u})$. -/
def charExponent (ρ : GaussianState n) (u : Fin n → ℂ) : ℂ :=
  -2 * Complex.I * (symplecticForm u ρ.mean : ℂ) - (quadVar ρ.cov u : ℂ)

theorem charExponent_def (ρ : GaussianState n) (u : Fin n → ℂ) :
    charExponent ρ u =
      -2 * Complex.I * (symplecticForm u ρ.mean : ℂ) - (quadVar ρ.cov u : ℂ) := by rfl

/-- The quantum characteristic function $\widehat{\rho}(\mathbf{x} + i\mathbf{y}) =
\mathrm{Tr}\,W(\mathbf{x} + i\mathbf{y})\rho$ of an $n$-mode Gaussian state $\rho(\mathbf{m}, C)$
(Eq. 2.17–2.18). -/
def charFun (ρ : GaussianState n) (u : Fin n → ℂ) : ℂ :=
  Complex.exp (charExponent ρ u)

theorem charFun_def (ρ : GaussianState n) (u : Fin n → ℂ) :
    charFun ρ u = Complex.exp (charExponent ρ u) := by rfl

/-- Weyl translation $W(\mathbf{z}) \rho(\mathbf{m}, C) W(\mathbf{z})^\dagger =
\rho(\mathbf{m} + \mathbf{z}, C)$ of an $n$-mode Gaussian state (Eq. 2.21). -/
def weylShift (z : Fin n → ℂ) (ρ : GaussianState n) : GaussianState n where
  mean := ρ.mean + z
  cov := ρ.cov
  cov_isGaussian := ρ.cov_isGaussian

@[simp]
theorem weylShift_mean (z : Fin n → ℂ) (ρ : GaussianState n) :
    (weylShift z ρ).mean = ρ.mean + z := by rfl

@[simp]
theorem weylShift_cov (z : Fin n → ℂ) (ρ : GaussianState n) :
    (weylShift z ρ).cov = ρ.cov := by rfl

/-- The $\mathbb{R}$-linear action
$L \circ \mathbf{u} = (I_n, i I_n) L \binom{\mathbf{x}}{\mathbf{y}}$
of a $2n \times 2n$ real matrix $L$ on $\mathbf{u} = \mathbf{x} + i\mathbf{y} \in \mathbb{C}^n$
(Section 3, Theorem 1, Eq. 3.3, lines 211–217). -/
def symplecticAction (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (u : Fin n → ℂ) :
    Fin n → ℂ :=
  ofRealPhase (L.mulVec (toRealPhase u))

theorem symplecticAction_def (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (u : Fin n → ℂ) :
    symplecticAction L u = ofRealPhase (L.mulVec (toRealPhase u)) := by rfl

@[simp]
theorem toRealPhase_symplecticAction (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (u : Fin n → ℂ) :
    toRealPhase (symplecticAction L u) = L.mulVec (toRealPhase u) :=
  toRealPhase_ofRealPhase _

/-! ### 3. Boson Fock space $L^2(\mathbb{R}^n)$, canonical observables, and Weyl operators -/

/-- The $n$-mode boson Fock space $\mathcal{H} = \Gamma(\mathbb{C}^n) \simeq L^2(\mathbb{R}^n)$
equipped with the product Lebesgue measure on $\mathbb{R}^n$ (Section 2, line 64). -/
abbrev BosonFockSpace (n : ℕ) : Type :=
  Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))

/-- The canonical Fock number orthonormal basis $\{\vert\mathbf{k}\rangle : \mathbf{k} \in
\mathbb{N}^n\}$ of `BosonFockSpace n`, realized by the multidimensional Hermite functions
`TauCeti.hermiteFunctionPiBasis`. -/
def fockBasis (n : ℕ) : HilbertBasis (Fin n → ℕ) ℂ (BosonFockSpace n) :=
  TauCeti.hermiteFunctionPiBasis ℂ (Fin n)

theorem fockBasis_def (n : ℕ) :
    fockBasis n = TauCeti.hermiteFunctionPiBasis ℂ (Fin n) := by rfl

/-- The $n$-mode Fock vacuum vector $\vert\Omega\rangle = \vert 0, \dots, 0\rangle \in
\mathrm{BosonFockSpace}\,n$ (Section 4, line 238). -/
def vacuumState (n : ℕ) : BosonFockSpace n :=
  fockBasis n 0

theorem vacuumState_def (n : ℕ) : vacuumState n = fockBasis n 0 := by rfl

/-- The Schrödinger position field operator $(q(\mathbf{x})\psi)(\xi) = (\mathbf{x}^T \xi)\psi(\xi)$
acting on wavefunctions $\psi : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{C}$
(Section 2, lines 100, 110–115). -/
def posOp (x : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  (∑ k : Fin n, (x k : ℂ) * (ξ k : ℂ)) * ψ ξ

theorem posOp_def (x : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    posOp x ψ ξ = (∑ k : Fin n, (x k : ℂ) * (ξ k : ℂ)) * ψ ξ := by rfl

/-- The Schrödinger momentum field operator
$(p(\mathbf{y})\psi)(\xi) = -i \sum_{k=1}^n y_k \frac{\partial \psi}{\partial \xi_k}(\xi)$
acting on wavefunctions $\psi : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{C}$
(Section 2, lines 102, 110–115). -/
def momOp (y : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  -Complex.I * ∑ k : Fin n, (y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1)

theorem momOp_def (y : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    momOp y ψ ξ = -Complex.I * ∑ k : Fin n, (y k : ℂ) * fderiv ℝ ψ ξ (Pi.single k 1) := by rfl

/-- Single-mode position operator $q_k = q(e_k)$ (Section 2, line 117). -/
def posMode (n : ℕ) (k : Fin n) : ((Fin n → ℝ) → ℂ) → (Fin n → ℝ) → ℂ :=
  posOp (Pi.single k 1)

theorem posMode_def (n : ℕ) (k : Fin n) :
    posMode n k = posOp (Pi.single k 1) := by rfl

/-- Single-mode momentum operator $p_k = p(e_k)$ (Section 2, line 117). -/
def momMode (n : ℕ) (k : Fin n) : ((Fin n → ℝ) → ℂ) → (Fin n → ℝ) → ℂ :=
  momOp (Pi.single k 1)

theorem momMode_def (n : ℕ) (k : Fin n) :
    momMode n k = momOp (Pi.single k 1) := by rfl

/-- The Fock annihilation operator
$(a(\mathbf{u})\psi)(\xi) = \frac{1}{\sqrt{2}}\sum_{k=1}^n \overline{u_k}\left(\xi_k \psi(\xi) +
\frac{\partial \psi}{\partial \xi_k}(\xi)\right)$
on differentiable wavefunctions (Section 2, Eq. 2.1, 2.6–2.7). -/
def annihilateOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    ∑ k : Fin n, star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1))

theorem annihilateOp_def (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    annihilateOp u ψ ξ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin n, star (u k) * ((ξ k : ℂ) * ψ ξ + fderiv ℝ ψ ξ (Pi.single k 1)) := by rfl

/-- The Fock creation operator
$(a^\dagger(\mathbf{u})\psi)(\xi) = \frac{1}{\sqrt{2}}\sum_{k=1}^n u_k\left(\xi_k \psi(\xi) -
\frac{\partial \psi}{\partial \xi_k}(\xi)\right)$
on differentiable wavefunctions (Section 2, Eq. 2.1, 2.6–2.7). -/
def createOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    ∑ k : Fin n, u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1))

theorem createOp_def (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    createOp u ψ ξ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin n, u k * ((ξ k : ℂ) * ψ ξ - fderiv ℝ ψ ξ (Pi.single k 1)) := by rfl

/-- Complex-argument position quadrature field $q(\mathbf{u}) =
\frac{a(\mathbf{u}) + a^\dagger(\mathbf{u})}{\sqrt{2}}$ (Section 2, Eq. 2.6, line 101). -/
def posFieldOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (annihilateOp u ψ ξ + createOp u ψ ξ)

theorem posFieldOp_def (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    posFieldOp u ψ ξ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (annihilateOp u ψ ξ + createOp u ψ ξ) := by
  rfl

/-- Complex-argument momentum quadrature field $p(\mathbf{u}) =
\frac{a(\mathbf{u}) - a^\dagger(\mathbf{u})}{i\sqrt{2}}$ (Section 2, Eq. 2.7, line 102). -/
def momFieldOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (annihilateOp u ψ ξ - createOp u ψ ξ)

theorem momFieldOp_def (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    momFieldOp u ψ ξ =
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (annihilateOp u ψ ξ - createOp u ψ ξ) := by rfl

/-- The Weyl displacement operator $W(\mathbf{u}) = e^{a^\dagger(\mathbf{u}) - a(\mathbf{u})}$
acting on wavefunctions $\psi : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{C}$
(Eq. 2.1, 2.8, 2.14). -/
def weylOp (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  Complex.exp
      (Complex.I *
        ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k -
            ∑ k : Fin n, (u k).re * (u k).im : ℝ) : ℂ)) *
    ψ (fun k ↦ ξ k - Real.sqrt 2 * (u k).re)

theorem weylOp_def (u : Fin n → ℂ) (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) :
    weylOp u ψ ξ =
      Complex.exp
          (Complex.I *
            ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k -
                ∑ k : Fin n, (u k).re * (u k).im : ℝ) : ℂ)) *
        ψ (fun k ↦ ξ k - Real.sqrt 2 * (u k).re) := by rfl

/-! ### 4. Thermal states, structure-theorem parametrization, and entropies (Sections 4–6) -/

/-- The Fock-basis eigenvalue $p_s(m) = (1 - e^{-s}) e^{-m s}$ ($m \in \mathbb{N}$) of the
single-mode thermal state $\rho(s) = (1 - e^{-s}) e^{-s a^\dagger a}$ for $0 < s < \infty$
(Section 4, Eq. 4.1). -/
def thermalFockProb (s : ℝ) (m : ℕ) : ℝ :=
  (1 - Real.exp (-s)) * (Real.exp (-s)) ^ m

theorem thermalFockProb_def (s : ℝ) (m : ℕ) :
    thermalFockProb s m = (1 - Real.exp (-s)) * (Real.exp (-s)) ^ m := by rfl

/-- The Fock-basis distribution $p_\infty(m) = \delta_{m,0}$ of the vacuum state
$\rho(\infty) = \vert\Omega\rangle\langle\Omega\vert$ (Section 4, line 238). -/
def vacuumFockProb (m : ℕ) : ℝ :=
  if m = 0 then 1 else 0

theorem vacuumFockProb_def (m : ℕ) :
    vacuumFockProb m = if m = 0 then 1 else 0 := by rfl

@[simp]
theorem vacuumFockProb_zero : vacuumFockProb 0 = 1 := by rfl

theorem vacuumFockProb_ne_zero {m : ℕ} (hm : m ≠ 0) : vacuumFockProb m = 0 :=
  ite_eq_right hm

/-- The von Neumann entropy $S(\rho(s)) = -\mathrm{Tr}\,\rho(s)\log\rho(s) =
\sum_{m=0}^\infty -p_s(m)\log p_s(m)$ of the single-mode thermal state $\rho(s)$
(Section 4, Eq. 4.2). -/
def thermalVonNeumannEntropy (s : ℝ) : ℝ :=
  ∑' m : ℕ, Real.negMulLog (thermalFockProb s m)

theorem thermalVonNeumannEntropy_def (s : ℝ) :
    thermalVonNeumannEntropy s = ∑' m : ℕ, Real.negMulLog (thermalFockProb s m) := by rfl

/-- The single-mode thermal covariance entry
$\frac{1}{2}\coth\left(\frac{s}{2}\right) = \frac{1}{2}\frac{1 + e^{-s}}{1 - e^{-s}}$
appearing in Eq. (4.5), Eq. (5.21), and Eq. (6.6). -/
def cothHalf (s : ℝ) : ℝ :=
  (1 / 2) * ((1 + Real.exp (-s)) / (1 - Real.exp (-s)))

theorem cothHalf_def (s : ℝ) :
    cothHalf s = (1 / 2) * ((1 + Real.exp (-s)) / (1 - Real.exp (-s))) := by rfl

/-- The $n \times n$ diagonal matrix
$D_0(\mathbf{s}) = \mathrm{diag}\left[\frac{1}{2}\coth\left(\frac{s_k}{2}\right),
k = 1, \dots, n\right]$ of Eq. (4.5) and Eq. (6.6). -/
def thermalDiag0 (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k ↦ cothHalf (s k))

theorem thermalDiag0_def (s : Fin n → ℝ) :
    thermalDiag0 s = Matrix.diagonal (fun k ↦ cothHalf (s k)) := by rfl

/-- The $2n \times 2n$ block-diagonal thermal covariance matrix
$D(\mathbf{s}) = \begin{pmatrix} D_0(\mathbf{s}) & 0_n \\ 0_n & D_0(\mathbf{s}) \end{pmatrix}$
of Eq. (4.4) and Eq. (6.6). -/
def thermalDiag (s : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (thermalDiag0 s) 0 0 (thermalDiag0 s)

theorem thermalDiag_def (s : Fin n → ℝ) :
    thermalDiag s = Matrix.fromBlocks (thermalDiag0 s) 0 0 (thermalDiag0 s) := by rfl

/-- Extended-parameter thermal covariance entry for $0 < s \le \infty$ ($s \in \mathrm{EReal}$),
taking the vacuum value $\frac{1}{2}$ when $s = \infty$ (Section 4, lines 238, 251–261). -/
def extendedCothHalf (s : EReal) : ℝ :=
  if s = ⊤ then 1 / 2 else cothHalf s.toReal

theorem extendedCothHalf_def (s : EReal) :
    extendedCothHalf s = if s = ⊤ then 1 / 2 else cothHalf s.toReal := by rfl

@[simp]
theorem extendedCothHalf_top : extendedCothHalf ⊤ = 1 / 2 := ite_eq_left rfl

@[simp]
theorem extendedCothHalf_coe (s : ℝ) : extendedCothHalf (s : EReal) = cothHalf s := by
  simp [extendedCothHalf]

/-- Extended-parameter thermal particle probability $e^{-s}$ for $0 < s \le \infty$
($s \in \mathrm{EReal}$), taking the vacuum value $0$ when $s = \infty$ (Sections 4–5). -/
def extendedExpNeg (s : EReal) : ℝ :=
  if s = ⊤ then 0 else Real.exp (-s.toReal)

theorem extendedExpNeg_def (s : EReal) :
    extendedExpNeg s = if s = ⊤ then 0 else Real.exp (-s.toReal) := by rfl

@[simp]
theorem extendedExpNeg_top : extendedExpNeg ⊤ = 0 := ite_eq_left rfl

@[simp]
theorem extendedExpNeg_coe (s : ℝ) : extendedExpNeg (s : EReal) = Real.exp (-s) := by
  simp [extendedExpNeg]

/-- Extended-parameter $2n \times 2n$ block-diagonal thermal covariance matrix $D(\mathbf{s})$ for
$0 < s_k \le \infty$ (Eq. 4.4–4.5), built on `Matrix.williamsonDiag`. -/
def extendedThermalDiag (s : Fin n → EReal) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.williamsonDiag (fun k ↦ extendedCothHalf (s k))

theorem extendedThermalDiag_def (s : Fin n → EReal) :
    extendedThermalDiag s = Matrix.williamsonDiag (fun k ↦ extendedCothHalf (s k)) := by rfl

@[simp]
theorem extendedThermalDiag_coe (r : Fin n → ℝ) :
    extendedThermalDiag (fun k ↦ (r k : EReal)) = thermalDiag r := by
  ext (i | i) (j | j) <;>
    simp [extendedThermalDiag_def, thermalDiag_def, thermalDiag0_def, Matrix.williamsonDiag_def,
      extendedCothHalf_coe]

/-- Total von Neumann entropy $S(\rho) = \sum_{k=1}^n \frac{H(e^{-s_k})}{1 - e^{-s_k}}$ of an
$n$-mode Gaussian state with finite thermal parameters $0 < s_k < \infty$ (Eq. 4.6). -/
def gaussianVonNeumannEntropy (s : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, Real.binEntropy (Real.exp (-s k)) / (1 - Real.exp (-s k))

theorem gaussianVonNeumannEntropy_def (s : Fin n → ℝ) :
    gaussianVonNeumannEntropy s =
      ∑ k : Fin n, Real.binEntropy (Real.exp (-s k)) / (1 - Real.exp (-s k)) := by rfl

/-- Extended-parameter von Neumann entropy
$S(\rho) = \sum_{k : s_k < \infty} \frac{H(e^{-s_k})}{1 - e^{-s_k}}$ of an $n$-mode Gaussian state
with $0 < s_k \le \infty$, where vacuum modes ($s_k = \infty$) contribute $0$ (Eq. 4.6). -/
def extendedGaussianVonNeumannEntropy (s : Fin n → EReal) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s k < ⊤),
    Real.binEntropy (Real.exp (-(s k).toReal)) / (1 - Real.exp (-(s k).toReal))

theorem extendedGaussianVonNeumannEntropy_def (s : Fin n → EReal) :
    extendedGaussianVonNeumannEntropy s =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s k < ⊤),
        Real.binEntropy (Real.exp (-(s k).toReal)) / (1 - Real.exp (-(s k).toReal)) := by rfl

@[simp]
theorem extendedGaussianVonNeumannEntropy_coe (s : Fin n → ℝ) :
    extendedGaussianVonNeumannEntropy (fun k ↦ (s k : EReal)) = gaussianVonNeumannEntropy s := by
  simp [extendedGaussianVonNeumannEntropy, gaussianVonNeumannEntropy, EReal.coe_lt_top]

/-- The rank-1 pure-state projection matrix $\vert\psi\rangle\langle\psi\vert$ with entries
$(\vert\psi\rangle\langle\psi\vert)_{ij} = \psi_i \overline{\psi_j}$
(Section 5, Lemma 1, line 274). -/
def pureProjector {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

theorem pureProjector_def {ι : Type*} (ψ : ι → ℂ) :
    pureProjector ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

@[simp]
theorem pureProjector_apply {ι : Type*} (ψ : ι → ℂ) (i j : ι) :
    pureProjector ψ i j = ψ i * star (ψ j) := by rfl

/-- Expected photon number $\langle a^\dagger a \rangle_{\rho(m, T)} =
\frac{1}{2}(\mathrm{Tr}\,T + 2|m|^2 - 1)$ in a 1-mode Gaussian state $\rho(m, T)$ with mean
$m \in \mathbb{C}$ and $2 \times 2$ covariance matrix $T$ (Section 5, Eq. 5.10, lines 336–340). -/
def expectedPhotonNumber (m : ℂ) (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) : ℝ :=
  (1 / 2) * (T.trace + 2 * Complex.normSq m - 1)

theorem expectedPhotonNumber_def (m : ℂ) (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    expectedPhotonNumber m T = (1 / 2) * (T.trace + 2 * Complex.normSq m - 1) := by rfl

/-- The cross-trace formula $\mathrm{Tr}(\rho(m, T)\log\rho(t)) =
\log(1 - e^{-t}) - \frac{t}{2}(\mathrm{Tr}\,T + 2|m|^2 - 1)$ of **Lemma 3**
(Eq. 5.8). -/
def gaussianCrossLogThermal (m : ℂ) (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (t : ℝ) : ℝ :=
  Real.log (1 - Real.exp (-t)) - (t / 2) * (T.trace + 2 * Complex.normSq m - 1)

theorem gaussianCrossLogThermal_def (m : ℂ) (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (t : ℝ) :
    gaussianCrossLogThermal m T t =
      Real.log (1 - Real.exp (-t)) - (t / 2) * (T.trace + 2 * Complex.normSq m - 1) := by rfl

/-- Embedding of the $k$-th single-mode phase coordinates $\mathrm{Fin}\,1 \oplus \mathrm{Fin}\,1$
into the $n$-mode phase coordinates $\mathrm{Fin}\,n \oplus \mathrm{Fin}\,n$ at indices
$(k, k + n)$ (Section 5, line 395). -/
def modeEmbed (k : Fin n) : Fin 1 ⊕ Fin 1 → Fin n ⊕ Fin n :=
  Sum.map (fun _ ↦ k) (fun _ ↦ k)

theorem modeEmbed_def (k : Fin n) :
    modeEmbed k = Sum.map (fun _ ↦ k) (fun _ ↦ k) := by rfl

/-- The $k$-th 1-mode marginal covariance matrix $T_k$ of order $2$ extracted from the $(k, k)$,
$(k, k+n)$, $(k+n, k)$, and $(k+n, k+n)$ entries of $C'$ (Section 5, lines 393–396). -/
def marginalCov (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (k : Fin n) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  C'.submatrix (modeEmbed k) (modeEmbed k)

theorem marginalCov_def (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (k : Fin n) :
    marginalCov C' k = C'.submatrix (modeEmbed k) (modeEmbed k) := by rfl

/-- **Observations 3 & 4, Equation (5.16)**: the extended-real relative entropy
$S(\rho \parallel \sigma)$ of two $n$-mode Gaussian states when the thermal parameters
$s_k, t_k \in (0, \infty]$ may include vacuum modes ($t_k = \infty$). -/
def extendedGaussianRelativeEntropy (s t : Fin n → EReal) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : EReal :=
  if ∃ k : Fin n, t k = ⊤ ∧
      (m_ρ k ≠ 0 ∨
        marginalCov C' k ≠ (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) then
    ⊤
  else
    ((-extendedGaussianVonNeumannEntropy s +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          (-Real.log (1 - Real.exp (-(t k).toReal)) +
            ((t k).toReal / 2) *
              ((marginalCov C' k).trace + 2 * Complex.normSq (m_ρ k) - 1)) : ℝ) : EReal)

theorem extendedGaussianRelativeEntropy_def (s t : Fin n → EReal) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedGaussianRelativeEntropy s t m_ρ C' =
      if ∃ k : Fin n, t k = ⊤ ∧
          (m_ρ k ≠ 0 ∨
            marginalCov C' k ≠
              (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) then
        ⊤
      else
        ((-extendedGaussianVonNeumannEntropy s +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
              (-Real.log (1 - Real.exp (-(t k).toReal)) +
                ((t k).toReal / 2) *
                  ((marginalCov C' k).trace + 2 * Complex.normSq (m_ρ k) - 1)) : ℝ) : EReal) := by
          rfl

/-- **Equation (5.17)**: finite-temperature relative entropy
$S(\rho \parallel \sigma)$ of two $n$-mode Gaussian states with thermal parameters
$0 < s_k < \infty$ and $0 < t_k < \infty$, transformed mean $\mathbf{m}_\rho = L^{-1} \circ
(\mathbf{m} - \pmb{\ell})$, and transformed covariance matrix $C' = L^T C L$. -/
def gaussianRelativeEntropy (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : ℝ :=
  ∑ k : Fin n,
    (-Real.binEntropy (Real.exp (-s k)) / (1 - Real.exp (-s k)) -
      Real.log (1 - Real.exp (-t k)) +
      (t k / 2) * ((marginalCov C' k).trace + 2 * Complex.normSq (m_ρ k) - 1))

theorem gaussianRelativeEntropy_def (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    gaussianRelativeEntropy s t m_ρ C' =
      ∑ k : Fin n,
        (-Real.binEntropy (Real.exp (-s k)) / (1 - Real.exp (-s k)) -
          Real.log (1 - Real.exp (-t k)) +
          (t k / 2) * ((marginalCov C' k).trace + 2 * Complex.normSq (m_ρ k) - 1)) := by rfl

/-- The classical binary Shannon relative entropy (Kullback–Leibler divergence)
$H(p_1 : p_2) = p_1\log p_1 + (1 - p_1)\log(1 - p_1) - p_1\log p_2 - (1 - p_1)\log(1 - p_2)$
of a Bernoulli trial with success probability $p_1$ with respect to another with success
probability $p_2$ (Section 5, Eq. 5.20, line 464). -/
def shannonBinRelEntropy (p₁ p₂ : ℝ) : ℝ :=
  p₁ * Real.log p₁ + (1 - p₁) * Real.log (1 - p₁) -
    p₁ * Real.log p₂ - (1 - p₁) * Real.log (1 - p₂)

theorem shannonBinRelEntropy_def (p₁ p₂ : ℝ) :
    shannonBinRelEntropy p₁ p₂ =
      p₁ * Real.log p₁ + (1 - p₁) * Real.log (1 - p₁) -
        p₁ * Real.log p₂ - (1 - p₁) * Real.log (1 - p₂) := by rfl

/-- The **classical part** $\sum_{k=1}^n \frac{H(e^{-s_k} : e^{-t_k})}{1 - e^{-s_k}}$ of the
relative entropy $S(\rho \parallel \sigma)$ of two $n$-mode Gaussian states
(Section 5, Eq. 5.22 and Remark 1, line 480). -/
def gaussianRelEntropyClassicalPart (s t : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n,
    shannonBinRelEntropy (Real.exp (-s k)) (Real.exp (-t k)) / (1 - Real.exp (-s k))

theorem gaussianRelEntropyClassicalPart_def (s t : Fin n → ℝ) :
    gaussianRelEntropyClassicalPart s t =
      ∑ k : Fin n,
        shannonBinRelEntropy (Real.exp (-s k)) (Real.exp (-t k)) /
          (1 - Real.exp (-s k)) := by rfl

/-- The **quantum part**
$\sum_{k=1}^n \frac{t_k}{2}\left[\mathrm{Tr}\,T_k - \coth\left(\frac{s_k}{2}\right) +
2|(m_\rho)_k|^2\right]$ of the relative entropy $S(\rho \parallel \sigma)$ of two $n$-mode
Gaussian states (Section 5, Eq. 5.22 and Remark 1, line 480). -/
def gaussianRelEntropyQuantumPart (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : ℝ :=
  ∑ k : Fin n,
    (t k / 2) * ((marginalCov C' k).trace - 2 * cothHalf (s k) + 2 * Complex.normSq (m_ρ k))

theorem gaussianRelEntropyQuantumPart_def (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    gaussianRelEntropyQuantumPart s t m_ρ C' =
      ∑ k : Fin n,
        (t k / 2) *
          ((marginalCov C' k).trace - 2 * cothHalf (s k) + 2 * Complex.normSq (m_ρ k)) := by rfl

/-- **Equation (5.17)** with extended source parameters $0 < s_k \le \infty$
and finite target parameters $0 < t_k < \infty$:
$S(\rho \parallel \sigma) = \sum_{k=1}^n \left\{\frac{-H(e^{-s_k})}{1 - e^{-s_k}} -
\log(1 - e^{-t_k}) + \frac{t_k}{2}\left[\mathrm{Tr}\,T_k + 2|(m_\rho)_k|^2 - 1\right]\right\}$,
where vacuum source modes ($s_k = \infty$) have $e^{-s_k} = 0$ and $H(0) = 0$. -/
def extendedSrcGaussianRelativeEntropy (s : Fin n → EReal) (t : Fin n → ℝ)
    (m_ρ : Fin n → ℂ) (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : ℝ :=
  ∑ k : Fin n,
    (-Real.binEntropy (extendedExpNeg (s k)) / (1 - extendedExpNeg (s k)) -
      Real.log (1 - Real.exp (-t k)) +
      (t k / 2) * ((marginalCov C' k).trace + 2 * Complex.normSq (m_ρ k) - 1))

theorem extendedSrcGaussianRelativeEntropy_def (s : Fin n → EReal) (t : Fin n → ℝ)
    (m_ρ : Fin n → ℂ) (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedSrcGaussianRelativeEntropy s t m_ρ C' =
      ∑ k : Fin n,
        (-Real.binEntropy (extendedExpNeg (s k)) / (1 - extendedExpNeg (s k)) -
          Real.log (1 - Real.exp (-t k)) +
          (t k / 2) * ((marginalCov C' k).trace + 2 * Complex.normSq (m_ρ k) - 1)) := by rfl

@[simp]
theorem extendedSrcGaussianRelativeEntropy_coe (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedSrcGaussianRelativeEntropy (fun k ↦ (s k : EReal)) t m_ρ C' =
      gaussianRelativeEntropy s t m_ρ C' := by
  simp [extendedSrcGaussianRelativeEntropy, gaussianRelativeEntropy]

/-- The **classical part** $\sum_{k=1}^n \frac{H(e^{-s_k} : e^{-t_k})}{1 - e^{-s_k}}$ for
extended source parameters $0 < s_k \le \infty$ and finite target parameters $0 < t_k < \infty$
(Section 5, Eq. 5.22 and Remark 1). -/
def extendedSrcGaussianRelEntropyClassicalPart (s : Fin n → EReal) (t : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n,
    shannonBinRelEntropy (extendedExpNeg (s k)) (Real.exp (-t k)) / (1 - extendedExpNeg (s k))

theorem extendedSrcGaussianRelEntropyClassicalPart_def (s : Fin n → EReal) (t : Fin n → ℝ) :
    extendedSrcGaussianRelEntropyClassicalPart s t =
      ∑ k : Fin n,
        shannonBinRelEntropy (extendedExpNeg (s k)) (Real.exp (-t k)) /
          (1 - extendedExpNeg (s k)) := by rfl

@[simp]
theorem extendedSrcGaussianRelEntropyClassicalPart_coe (s t : Fin n → ℝ) :
    extendedSrcGaussianRelEntropyClassicalPart (fun k ↦ (s k : EReal)) t =
      gaussianRelEntropyClassicalPart s t := by
  simp [extendedSrcGaussianRelEntropyClassicalPart, gaussianRelEntropyClassicalPart]

/-- The **quantum part**
$\sum_{k=1}^n \frac{t_k}{2}\left[\mathrm{Tr}\,T_k - \coth\left(\frac{s_k}{2}\right) +
2|(m_\rho)_k|^2\right]$ for extended source parameters $0 < s_k \le \infty$ and finite target
parameters $0 < t_k < \infty$ (Section 5, Eq. 5.22 and Remark 1). -/
def extendedSrcGaussianRelEntropyQuantumPart (s : Fin n → EReal) (t : Fin n → ℝ)
    (m_ρ : Fin n → ℂ) (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : ℝ :=
  ∑ k : Fin n,
    (t k / 2) *
      ((marginalCov C' k).trace - 2 * extendedCothHalf (s k) + 2 * Complex.normSq (m_ρ k))

theorem extendedSrcGaussianRelEntropyQuantumPart_def (s : Fin n → EReal) (t : Fin n → ℝ)
    (m_ρ : Fin n → ℂ) (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedSrcGaussianRelEntropyQuantumPart s t m_ρ C' =
      ∑ k : Fin n,
        (t k / 2) *
          ((marginalCov C' k).trace - 2 * extendedCothHalf (s k) +
            2 * Complex.normSq (m_ρ k)) := by rfl

@[simp]
theorem extendedSrcGaussianRelEntropyQuantumPart_coe (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    extendedSrcGaussianRelEntropyQuantumPart (fun k ↦ (s k : EReal)) t m_ρ C' =
      gaussianRelEntropyQuantumPart s t m_ρ C' := by
  simp [extendedSrcGaussianRelEntropyQuantumPart, gaussianRelEntropyQuantumPart]

/-- Finite-dimensional Petz–Rényi relative entropy
$S_\alpha(\rho \parallel \sigma) = \frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha
\sigma^{1-\alpha}) = -\frac{1}{1 - \alpha}\log\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ for
$0 < \alpha < 1$, matching Equations (6.12)–(6.16) and repairing
the stray leading minus sign in printed Equation (6.1). -/
def matrixPetzRenyiRelativeEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (1 / (α - 1)) *
    Real.log
      (RCLike.re
        (cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).trace)

theorem matrixPetzRenyiRelativeEntropy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (ρ σ : Matrix ι ι ℂ) :
    matrixPetzRenyiRelativeEntropy α ρ σ =
      (1 / (α - 1)) *
        Real.log
          (RCLike.re
            (cfc (fun x : ℝ ↦ x ^ α) ρ * cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).trace) := by rfl

/-- The product normalization factor $p(\mathbf{r}) = \prod_{k=1}^n (1 - e^{-r_k})$ appearing in
the fractional powers $\rho^\alpha$ and $\sigma^{1-\alpha}$ of $n$-mode Gaussian states
(Section 6, line 553). -/
def thermalNormProd (r : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, (1 - Real.exp (-r k))

theorem thermalNormProd_def (r : Fin n → ℝ) :
    thermalNormProd r = ∏ k : Fin n, (1 - Real.exp (-r k)) := by rfl

/-- Extended-parameter product normalization factor
$p(\mathbf{r}) = \prod_{k : r_k < \infty} (1 - e^{-r_k})$ for $0 < r_k \le \infty$, where vacuum
modes ($r_k = \infty$) contribute factor $1$ (Section 6, lines 548–554). -/
def extendedThermalNormProd (r : Fin n → EReal) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ r k < ⊤), (1 - Real.exp (-(r k).toReal))

theorem extendedThermalNormProd_def (r : Fin n → EReal) :
    extendedThermalNormProd r =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ r k < ⊤), (1 - Real.exp (-(r k).toReal)) := by
  rfl

@[simp]
theorem extendedThermalNormProd_coe (r : Fin n → ℝ) :
    extendedThermalNormProd (fun k ↦ (r k : EReal)) = thermalNormProd r := by
  simp [extendedThermalNormProd, thermalNormProd, EReal.coe_lt_top]

/-- The shifted real phase-space mean vector
$\widetilde{\mathbf{m}}_\rho = (-\mathrm{Im}\,\mathbf{m}_\rho, \mathrm{Re}\,\mathbf{m}_\rho)^T \in
\mathbb{R}^{2n}$ of **Equation (6.11)** (line 564). -/
def tildeMean (m_ρ : Fin n → ℂ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun k ↦ -(m_ρ k).im) (fun k ↦ (m_ρ k).re)

theorem tildeMean_def (m_ρ : Fin n → ℂ) :
    tildeMean m_ρ = Sum.elim (fun k ↦ -(m_ρ k).im) (fun k ↦ (m_ρ k).re) := by rfl

@[simp]
theorem tildeMean_inl (m_ρ : Fin n → ℂ) (k : Fin n) :
    tildeMean m_ρ (Sum.inl k) = -(m_ρ k).im := by rfl

@[simp]
theorem tildeMean_inr (m_ρ : Fin n → ℂ) (k : Fin n) :
    tildeMean m_ρ (Sum.inr k) = (m_ρ k).re := by rfl

/-- The combined covariance sum
$L_\rho^T D(\alpha \mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t})$ appearing in **Equations
(6.11), (6.15), and (6.16)**. -/
def petzRenyiCovSum (α : ℝ) (s t : Fin n → ℝ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1 +
    thermalDiag (fun k ↦ (1 - α) * t k)

theorem petzRenyiCovSum_def (α : ℝ) (s t : Fin n → ℝ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    petzRenyiCovSum α s t L_ρ =
      L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1 +
        thermalDiag (fun k ↦ (1 - α) * t k) := by rfl

/-- Extended-parameter combined covariance sum
$L_\rho^T D(\alpha \mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t})$ for finite $0 < s_k < \infty$
and extended $0 < t_k \le \infty$ (Section 6, lines 548–564). -/
def extendedPetzRenyiCovSum (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1 +
    extendedThermalDiag (fun k ↦ ((1 - α : ℝ) : EReal) * t k)

theorem extendedPetzRenyiCovSum_def (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiCovSum α s t L_ρ =
      L_ρ.1ᵀ * thermalDiag (fun k ↦ α * s k) * L_ρ.1 +
        extendedThermalDiag (fun k ↦ ((1 - α : ℝ) : EReal) * t k) := by rfl

@[simp]
theorem extendedPetzRenyiCovSum_coe (α : ℝ) (s t : Fin n → ℝ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiCovSum α s (fun k ↦ (t k : EReal)) L_ρ = petzRenyiCovSum α s t L_ρ := by
  simp only [extendedPetzRenyiCovSum_def, petzRenyiCovSum_def, ← EReal.coe_mul,
    extendedThermalDiag_coe]

/-- **Equation (6.11)**: Wigner's Gaussian overlap formula for $\mathrm{Tr}(\rho^\alpha
\sigma^{1-\alpha})$. -/
def gaussianOverlapTrace (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  (thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)) *
    (thermalNormProd t ^ (1 - α) / thermalNormProd (fun k ↦ (1 - α) * t k)) *
    (Real.exp
        (-dotProduct (tildeMean m_ρ)
          ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
      Real.sqrt (petzRenyiCovSum α s t L_ρ).det)

theorem gaussianOverlapTrace_def (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    gaussianOverlapTrace α s t m_ρ L_ρ =
      (thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)) *
        (thermalNormProd t ^ (1 - α) / thermalNormProd (fun k ↦ (1 - α) * t k)) *
        (Real.exp
            (-dotProduct (tildeMean m_ρ)
              ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
          Real.sqrt (petzRenyiCovSum α s t L_ρ).det) := by rfl

/-- Extended-parameter Wigner overlap formula for $\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$
when $0 < s_k < \infty$ and $0 < t_k \le \infty$ (Section 6, line 548 and Eq. 6.11). -/
def extendedGaussianOverlapTrace (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  (thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)) *
    (extendedThermalNormProd t ^ (1 - α) /
      extendedThermalNormProd (fun k ↦ ((1 - α : ℝ) : EReal) * t k)) *
    (Real.exp
        (-dotProduct (tildeMean m_ρ)
          ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
      Real.sqrt (extendedPetzRenyiCovSum α s t L_ρ).det)

theorem extendedGaussianOverlapTrace_def (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedGaussianOverlapTrace α s t m_ρ L_ρ =
      (thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)) *
        (extendedThermalNormProd t ^ (1 - α) /
          extendedThermalNormProd (fun k ↦ ((1 - α : ℝ) : EReal) * t k)) *
        (Real.exp
            (-dotProduct (tildeMean m_ρ)
              ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
          Real.sqrt (extendedPetzRenyiCovSum α s t L_ρ).det) := by rfl

@[simp]
theorem extendedGaussianOverlapTrace_coe (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedGaussianOverlapTrace α s (fun k ↦ (t k : EReal)) m_ρ L_ρ =
      gaussianOverlapTrace α s t m_ρ L_ρ := by
  simp only [extendedGaussianOverlapTrace_def, gaussianOverlapTrace_def, ← EReal.coe_mul,
    extendedThermalNormProd_coe, extendedPetzRenyiCovSum_coe]

/-- **Equation (6.13)**: the first Petz–Rényi term
$\mathcal{R}_\alpha^I = -\frac{1}{1-\alpha}\sum_{k=1}^n [\alpha\log(1 - e^{-s_k}) -
\log(1 - e^{-\alpha s_k})]$. -/
def petzRenyiTermI (α : ℝ) (s : Fin n → ℝ) : ℝ :=
  -(1 / (1 - α)) *
    ∑ k : Fin n, (α * Real.log (1 - Real.exp (-s k)) - Real.log (1 - Real.exp (-(α * s k))))

theorem petzRenyiTermI_def (α : ℝ) (s : Fin n → ℝ) :
    petzRenyiTermI α s =
      -(1 / (1 - α)) *
        ∑ k : Fin n,
          (α * Real.log (1 - Real.exp (-s k)) - Real.log (1 - Real.exp (-(α * s k)))) := by rfl

/-- **Equation (6.14)**: the second Petz–Rényi term
$\mathcal{R}_\alpha^{II} = \sum_{k=1}^n [-\log(1 - e^{-t_k}) +
\frac{1}{1-\alpha}\log(1 - e^{-t_k(1-\alpha)})]$. -/
def petzRenyiTermII (α : ℝ) (t : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n,
    (-Real.log (1 - Real.exp (-t k)) +
      (1 / (1 - α)) * Real.log (1 - Real.exp (-t k * (1 - α))))

theorem petzRenyiTermII_def (α : ℝ) (t : Fin n → ℝ) :
    petzRenyiTermII α t =
      ∑ k : Fin n,
        (-Real.log (1 - Real.exp (-t k)) +
          (1 / (1 - α)) * Real.log (1 - Real.exp (-t k * (1 - α)))) := by rfl

/-- Extended-parameter second Petz–Rényi term summing over finite modes $t_k < \infty$
(Section 6, line 548 and Eq. 6.14). -/
def extendedPetzRenyiTermII (α : ℝ) (t : Fin n → EReal) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
    (-Real.log (1 - Real.exp (-(t k).toReal)) +
      (1 / (1 - α)) * Real.log (1 - Real.exp (-(t k).toReal * (1 - α))))

theorem extendedPetzRenyiTermII_def (α : ℝ) (t : Fin n → EReal) :
    extendedPetzRenyiTermII α t =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
        (-Real.log (1 - Real.exp (-(t k).toReal)) +
          (1 / (1 - α)) * Real.log (1 - Real.exp (-(t k).toReal * (1 - α)))) := by rfl

@[simp]
theorem extendedPetzRenyiTermII_coe (α : ℝ) (t : Fin n → ℝ) :
    extendedPetzRenyiTermII α (fun k ↦ (t k : EReal)) = petzRenyiTermII α t := by
  simp [extendedPetzRenyiTermII, petzRenyiTermII, EReal.coe_lt_top]

/-- **Equation (6.15)**: the third Petz–Rényi term
$\mathcal{R}_\alpha^{III} = \frac{1}{1-\alpha} \widetilde{\mathbf{m}}_\rho^T
\{L_\rho^T D(\alpha\mathbf{s}) L_\rho + D((1-\alpha)\mathbf{t})\}^{-1}
\widetilde{\mathbf{m}}_\rho$. -/
def petzRenyiTermIII (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  (1 / (1 - α)) *
    dotProduct (tildeMean m_ρ)
      ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))

theorem petzRenyiTermIII_def (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    petzRenyiTermIII α s t m_ρ L_ρ =
      (1 / (1 - α)) *
        dotProduct (tildeMean m_ρ)
          ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ)) := by rfl

/-- Extended-parameter third Petz–Rényi term for $0 < s_k < \infty$ and $0 < t_k \le \infty$
(Section 6, line 548 and Eq. 6.15). -/
def extendedPetzRenyiTermIII (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  (1 / (1 - α)) *
    dotProduct (tildeMean m_ρ)
      ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))

theorem extendedPetzRenyiTermIII_def (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiTermIII α s t m_ρ L_ρ =
      (1 / (1 - α)) *
        dotProduct (tildeMean m_ρ)
          ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ)) := by rfl

@[simp]
theorem extendedPetzRenyiTermIII_coe (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiTermIII α s (fun k ↦ (t k : EReal)) m_ρ L_ρ =
      petzRenyiTermIII α s t m_ρ L_ρ := by
  simp only [extendedPetzRenyiTermIII_def, petzRenyiTermIII_def, extendedPetzRenyiCovSum_coe]

/-- **Equation (6.16)**: the fourth Petz–Rényi term
$\mathcal{R}_\alpha^{IV} = \frac{1}{2(1-\alpha)}\log\det[L_\rho^T D(\alpha\mathbf{s}) L_\rho +
D((1-\alpha)\mathbf{t})]$. -/
def petzRenyiTermIV (α : ℝ) (s t : Fin n → ℝ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  (1 / (2 * (1 - α))) * Real.log (petzRenyiCovSum α s t L_ρ).det

theorem petzRenyiTermIV_def (α : ℝ) (s t : Fin n → ℝ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    petzRenyiTermIV α s t L_ρ =
      (1 / (2 * (1 - α))) * Real.log (petzRenyiCovSum α s t L_ρ).det := by rfl

/-- Extended-parameter fourth Petz–Rényi term for $0 < s_k < \infty$ and $0 < t_k \le \infty$
(Section 6, line 548 and Eq. 6.16). -/
def extendedPetzRenyiTermIV (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  (1 / (2 * (1 - α))) * Real.log (extendedPetzRenyiCovSum α s t L_ρ).det

theorem extendedPetzRenyiTermIV_def (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiTermIV α s t L_ρ =
      (1 / (2 * (1 - α))) * Real.log (extendedPetzRenyiCovSum α s t L_ρ).det := by rfl

@[simp]
theorem extendedPetzRenyiTermIV_coe (α : ℝ) (s t : Fin n → ℝ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedPetzRenyiTermIV α s (fun k ↦ (t k : EReal)) L_ρ = petzRenyiTermIV α s t L_ρ := by
  simp only [extendedPetzRenyiTermIV_def, petzRenyiTermIV_def, extendedPetzRenyiCovSum_coe]

/-- **Equation (6.12)**: the Petz–Rényi relative entropy
$S_\alpha(\rho \parallel \sigma) = \mathcal{R}_\alpha^I + \mathcal{R}_\alpha^{II} +
\mathcal{R}_\alpha^{III} + \mathcal{R}_\alpha^{IV}$ of two $n$-mode Gaussian states. -/
def gaussianPetzRenyi (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  petzRenyiTermI α s + petzRenyiTermII α t +
    petzRenyiTermIII α s t m_ρ L_ρ + petzRenyiTermIV α s t L_ρ

theorem gaussianPetzRenyi_def (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    gaussianPetzRenyi α s t m_ρ L_ρ =
      petzRenyiTermI α s + petzRenyiTermII α t +
        petzRenyiTermIII α s t m_ρ L_ρ + petzRenyiTermIV α s t L_ρ := by rfl

/-- Extended-parameter Petz–Rényi relative entropy formula for $0 < s_k < \infty$ and
$0 < t_k \le \infty$ (Section 6, line 548 and Eq. 6.12–6.16). -/
def extendedGaussianPetzRenyi (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) : ℝ :=
  petzRenyiTermI α s + extendedPetzRenyiTermII α t +
    extendedPetzRenyiTermIII α s t m_ρ L_ρ + extendedPetzRenyiTermIV α s t L_ρ

theorem extendedGaussianPetzRenyi_def (α : ℝ) (s : Fin n → ℝ) (t : Fin n → EReal)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedGaussianPetzRenyi α s t m_ρ L_ρ =
      petzRenyiTermI α s + extendedPetzRenyiTermII α t +
        extendedPetzRenyiTermIII α s t m_ρ L_ρ + extendedPetzRenyiTermIV α s t L_ρ := by rfl

@[simp]
theorem extendedGaussianPetzRenyi_coe (α : ℝ) (s t : Fin n → ℝ) (m_ρ : Fin n → ℂ)
    (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    extendedGaussianPetzRenyi α s (fun k ↦ (t k : EReal)) m_ρ L_ρ =
      gaussianPetzRenyi α s t m_ρ L_ρ := by
  simp only [extendedGaussianPetzRenyi_def, gaussianPetzRenyi_def, extendedPetzRenyiTermII_coe,
    extendedPetzRenyiTermIII_coe, extendedPetzRenyiTermIV_coe]

/-- **Equation (6.24)**: the diagonal scaling matrix
$B_\alpha = D((1-\alpha)\mathbf{t})^{-1/2}$ of order $2n$. -/
def petzRenyiB (α : ℝ) (t : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.diagonal
    (Sum.elim
      (fun k ↦ (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹)
      (fun k ↦ (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹))

theorem petzRenyiB_def (α : ℝ) (t : Fin n → ℝ) :
    petzRenyiB α t =
      Matrix.diagonal
        (Sum.elim
          (fun k ↦ (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹)
          (fun k ↦ (Real.sqrt (cothHalf ((1 - α) * t k)))⁻¹)) := by rfl

/-- Diagonal scaling matrix acting on finite-temperature modes $t_k < \infty$ via
$\mathrm{cothHalf}((1-\alpha)t_k)^{-1/2}$ and as $1$ on vacuum modes $t_k = \infty$
(Section 6 extension of Eq. 6.24). -/
def extendedPetzRenyiB (α : ℝ) (t : Fin n → EReal) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.diagonal
    (Sum.elim
      (fun k ↦ if t k < ⊤ then (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ else 1)
      (fun k ↦ if t k < ⊤ then (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ else 1))

theorem extendedPetzRenyiB_def (α : ℝ) (t : Fin n → EReal) :
    extendedPetzRenyiB α t =
      Matrix.diagonal
        (Sum.elim
          (fun k ↦ if t k < ⊤ then (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ else 1)
          (fun k ↦
            if t k < ⊤ then (Real.sqrt (cothHalf ((1 - α) * (t k).toReal)))⁻¹ else 1)) := by
  rfl

@[simp]
theorem extendedPetzRenyiB_coe (α : ℝ) (t : Fin n → ℝ) :
    extendedPetzRenyiB α (fun k ↦ (t k : EReal)) = petzRenyiB α t := by
  simp [extendedPetzRenyiB_def, petzRenyiB_def, EReal.coe_lt_top]

end Papers.arxiv_2102_06708
