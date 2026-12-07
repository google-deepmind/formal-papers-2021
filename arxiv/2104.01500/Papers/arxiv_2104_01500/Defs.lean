module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On Fundamental Solutions
   of Higher-Order Space-Fractional Dirac equations", arXiv:2104.01500,
   https://arxiv.org/abs/2104.01500, DOI: https://doi.org/10.1002/mma.7714. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.LinearAlgebra.CliffordAlgebra.Complexification
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Positivity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Preliminaries: Clifford Algebras, Function Spaces, Dirac Operator, and Fourier Transform

This module formalizes the preliminary algebraic and analytic structures from Sections 1.1, 2.1,
and 2.2 of Nelson Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac
equations* (`arXiv:2104.01500v2`):

* `cliffordForm`, `RealClifford`, `ComplexClifford`: the universal Clifford algebra
  $\mathcal{C}\ell_{0,n}$ of signature $(0, n)$ over $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`),
  its linear isomorphism with the exterior algebra $\bigwedge^*(\mathbb{R}^n)$ of dimension $2^n$,
  and its complexification $\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$ equipped with its canonical
  Hilbert space, topological ring, and Borel measurable structures.
* `stdBasisVec`, `cliffordVec`, `cliffordGen`, `multivectorBasis`: the standard orthonormal basis
  $\mathbf{e}_1, \ldots, \mathbf{e}_n$, graded anti-commutation relations, the central
  anti-commutator representation of the Euclidean inner product, and the $2^n$-element multivector
  basis $\{\mathbf{e}_J\}_{J \subseteq \{1,\ldots,n\}}$.
* `dagConj`, `scalarPart`: Hermitian $\dagger$-conjugation on
  $\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$, the counterexample showing $\Psi^\dagger \Psi$ need
  not be a real scalar for $n \ge 1$, the positive-definite scalar-part norm
  $\|\Psi\|^2 = [\Psi^\dagger \Psi]_0 = \sum_J |\psi_J|^2$, and left/right Clifford vector
  multiplication norm identities.
* `cliffordL2Pairing`, Schwartz density in Bochner
  $L^p(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$, and tempered distribution
  embeddings.
* `diracSchwartz`, `laplacianSchwartz`, `diracDist`, `paperFourier`, `paperFourierInv`: the
  Euclidean Dirac operator $\mathbf{D}$, its factorization $\mathbf{D}^2 = -\Delta$ and higher
  powers $\mathbf{D}^{2m} = (-\Delta)^m$, $\mathbf{D}^{2m+1} = (-\Delta)^m \mathbf{D}$, and the
  paper's $(2\pi)^{-n}$-normalized Fourier transform and inverse.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Complex LineDeriv Laplacian
open scoped InnerProductSpace TensorProduct ComplexConjugate ComplexOrder ENNReal SchwartzMap
  TemperedDistribution FourierTransform LineDeriv Laplacian

/-! ### 1. Universal Clifford Algebra $\mathcal{C}\ell_{0,n}$ and Complexification -/

/-- The negative-definite Euclidean quadratic form $Q(x) = -\|x\|^2$ on $\mathbb{R}^n$ generating
the universal Clifford algebra $\mathcal{C}\ell_{0,n}$ of signature $(0, n)$. -/
noncomputable def cliffordForm (n : ℕ) : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n)) :=
  -(QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n ↦ (1 : ℝ))).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

theorem cliffordForm_def (n : ℕ) :
    cliffordForm n =
      -(QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n ↦ (1 : ℝ))).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap := by rfl

@[simp] theorem cliffordForm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    cliffordForm n x = -‖x‖ ^ 2 := by
  rw [cliffordForm_def, neg_apply, QuadraticMap.comp_apply,
    QuadraticMap.weightedSumSquares_apply, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Real.norm_eq_abs, sq]

theorem cliffordForm_nonpos (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : cliffordForm n x ≤ 0 := by
  rw [cliffordForm_apply]; linarith [sq_nonneg ‖x‖]

theorem posDef_neg_cliffordForm (n : ℕ) : (-cliffordForm n).PosDef := fun x hx ↦ by
  simp only [neg_apply, cliffordForm_apply, neg_neg]
  exact pow_pos (norm_pos_iff.mpr hx) 2

@[simp] theorem associated_cliffordForm_apply (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    QuadraticMap.associated (cliffordForm n) x y = -⟪x, y⟫_ℝ := by
  rw [QuadraticMap.associated_apply, Module.End.smul_def,
    QuadraticMap.half_moduleEnd_apply_eq_half_smul]
  simp only [cliffordForm_apply, norm_add_sq_real, invOf_eq_inv, smul_eq_mul]
  ring

/-- The real universal Clifford algebra $\mathcal{C}\ell_{0,n}$ of signature $(0, n)$. -/
abbrev RealClifford (n : ℕ) : Type := CliffordAlgebra (cliffordForm n)

/-- Linear isomorphism between $\mathcal{C}\ell_{0,n}$ and the exterior algebra
$\bigwedge^*(\mathbb{R}^n)$. -/
noncomputable def realCliffordEquivExterior (n : ℕ) :
    RealClifford n ≃ₗ[ℝ] ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin n)) :=
  CliffordAlgebra.equivExterior (cliffordForm n)

theorem realCliffordEquivExterior_def (n : ℕ) :
    realCliffordEquivExterior n = CliffordAlgebra.equivExterior (cliffordForm n) := by rfl

@[simp] theorem realCliffordEquivExterior_apply (n : ℕ) (x : RealClifford n) :
    realCliffordEquivExterior n x = CliffordAlgebra.equivExterior (cliffordForm n) x := by rfl

@[simp] theorem finrank_realClifford (n : ℕ) : Module.finrank ℝ (RealClifford n) = 2 ^ n := by
  rw [CliffordAlgebra.finrank_eq_two_pow, finrank_euclideanSpace_fin]

/-- The complexified Clifford algebra $\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$, modeled on the
complex base-changed Clifford algebra and equipped with its canonical Hilbert space, algebra, and
Borel measurable structures. -/
def ComplexClifford (n : ℕ) : Type := CliffordAlgebra ((cliffordForm n).baseChange ℂ)

noncomputable instance instRingComplexClifford (n : ℕ) : Ring (ComplexClifford n) :=
  inferInstanceAs (Ring (CliffordAlgebra ((cliffordForm n).baseChange ℂ)))

noncomputable instance instAlgebraComplexComplexClifford (n : ℕ) :
    Algebra ℂ (ComplexClifford n) :=
  inferInstanceAs (Algebra ℂ (CliffordAlgebra ((cliffordForm n).baseChange ℂ)))

/-- Canonical $\mathbb{C}$-algebra isomorphism between `ComplexClifford n` and
`CliffordAlgebra ((cliffordForm n).baseChange ℂ)`. -/
noncomputable def complexCliffordAlgEquiv (n : ℕ) :
    ComplexClifford n ≃ₐ[ℂ] CliffordAlgebra ((cliffordForm n).baseChange ℂ) := AlgEquiv.refl

/-- Canonical $\mathbb{C}$-algebra isomorphism $\mathrm{ComplexClifford}\ n \simeq_{\mathbb{C}}
\mathbb{C} \otimes_{\mathbb{R}} \mathcal{C}\ell_{0,n}$. -/
noncomputable def complexCliffordTensorEquiv (n : ℕ) :
    ComplexClifford n ≃ₐ[ℂ] ℂ ⊗[ℝ] RealClifford n :=
  (complexCliffordAlgEquiv n).trans (CliffordAlgebra.equivBaseChange ℂ (cliffordForm n))

/-- Inner product core structure on `ComplexClifford n` given by $\langle \Psi, \Phi \rangle =
[\Psi^\dagger \Phi]_0$. -/
@[instance_reducible]
noncomputable def complexCliffordInnerCore (n : ℕ) :
    InnerProductSpace.Core ℂ (ComplexClifford n) where
  inner (x y : CliffordAlgebra ((cliffordForm n).baseChange ℂ)) :=
    CliffordAlgebra.scalarTrace ((cliffordForm n).baseChange ℂ)
      (CliffordAlgebra.conjStar (cliffordForm n) x * y)
  conj_inner_symm (x y : CliffordAlgebra ((cliffordForm n).baseChange ℂ)) := by
    change conj (CliffordAlgebra.scalarTrace ((cliffordForm n).baseChange ℂ)
      (CliffordAlgebra.conjStar (cliffordForm n) y * x)) = _
    rw [← CliffordAlgebra.scalarTrace_conjStar, CliffordAlgebra.conjStar_mul,
      CliffordAlgebra.conjStar_conjStar]
  re_inner_nonneg (x : CliffordAlgebra ((cliffordForm n).baseChange ℂ)) :=
    (Complex.le_def.mp
      (CliffordAlgebra.scalarTrace_conjStar_mul_self_nonneg (cliffordForm_nonpos n) x)).1
  add_left (x y z : CliffordAlgebra ((cliffordForm n).baseChange ℂ)) := by
    change CliffordAlgebra.scalarTrace _ (CliffordAlgebra.conjStar _ (x + y) * z) = _
    rw [map_add, add_mul, map_add]
  smul_left (x y : CliffordAlgebra ((cliffordForm n).baseChange ℂ)) (r : ℂ) := by
    change CliffordAlgebra.scalarTrace _ (CliffordAlgebra.conjStar _ (r • x) * y) = _
    rw [(CliffordAlgebra.conjStar (cliffordForm n)).map_smulₛₗ, smul_mul_assoc, map_smul,
      smul_eq_mul]
  definite (x : CliffordAlgebra ((cliffordForm n).baseChange ℂ)) hx :=
    (CliffordAlgebra.scalarTrace_conjStar_mul_self_eq_zero_iff
      (posDef_neg_cliffordForm n)).mp hx

noncomputable instance instNormedAddCommGroupComplexClifford (n : ℕ) :
    NormedAddCommGroup (ComplexClifford n) := (complexCliffordInnerCore n).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceComplexClifford (n : ℕ) :
    InnerProductSpace ℂ (ComplexClifford n) :=
  InnerProductSpace.ofCore (complexCliffordInnerCore n).toCore

noncomputable instance instAlgebraRealComplexClifford (n : ℕ) : Algebra ℝ (ComplexClifford n) :=
  Algebra.ofModule
    (fun r x y ↦ by rw [← Complex.coe_smul, smul_mul_assoc, Complex.coe_smul])
    (fun r x y ↦ by rw [← Complex.coe_smul, mul_smul_comm, Complex.coe_smul])

instance instModuleFiniteComplexComplexClifford (n : ℕ) : Module.Finite ℂ (ComplexClifford n) := by
  let e : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.baseChange ℂ).equivFun
  have _ : Module.Finite ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin n)) := Module.Finite.equiv e.symm
  exact Module.Finite.equiv (complexCliffordAlgEquiv n).toLinearEquiv.symm

instance instModuleFiniteRealComplexClifford (n : ℕ) : Module.Finite ℝ (ComplexClifford n) :=
  Module.Finite.trans ℂ (ComplexClifford n)

noncomputable instance instMeasurableSpaceComplexClifford (n : ℕ) :
    MeasurableSpace (ComplexClifford n) := borel (ComplexClifford n)

instance instBorelSpaceComplexClifford (n : ℕ) : BorelSpace (ComplexClifford n) := ⟨rfl⟩

@[simp] theorem finrank_complexClifford (n : ℕ) : Module.finrank ℂ (ComplexClifford n) = 2 ^ n := by
  rw [(complexCliffordAlgEquiv n).toLinearEquiv.finrank_eq]
  let e : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.baseChange ℂ).equivFun
  have _ : Module.Free ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin n)) := Module.Free.of_equiv e.symm
  have _ : Module.Finite ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin n)) := Module.Finite.equiv e.symm
  rw [CliffordAlgebra.finrank_eq_two_pow, e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

@[simp] theorem algebraMap_real_complexClifford_eq (n : ℕ) (r : ℝ) :
    algebraMap ℝ (ComplexClifford n) r = algebraMap ℂ (ComplexClifford n) (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

/-- Canonical $\mathbb{R}$-algebra embedding $\mathcal{C}\ell_{0,n} \hookrightarrow
\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
noncomputable def realToComplexClifford (n : ℕ) : RealClifford n →ₐ[ℝ] ComplexClifford n where
  toRingHom :=
    ((complexCliffordAlgEquiv n).symm.toAlgHom.toRingHom).comp
      (CliffordAlgebra.ofBaseChangeAux ℂ (cliffordForm n)).toRingHom
  commutes' r := by
    change (complexCliffordAlgEquiv n).symm
      (CliffordAlgebra.ofBaseChangeAux ℂ (cliffordForm n) (algebraMap ℝ _ r)) = _
    rw [AlgHom.commutes, algebraMap_real_complexClifford_eq]
    exact ((complexCliffordAlgEquiv n).symm.commutes (r : ℂ))

theorem realToComplexClifford_injective (n : ℕ) : Function.Injective (realToComplexClifford n) :=
  (complexCliffordAlgEquiv n).symm.injective.comp
    (CliffordAlgebra.ofBaseChangeAux_injective (cliffordForm n))

/-- The standard orthonormal basis of $\mathbb{R}^n$. -/
noncomputable def euclideanOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.basisFun (Fin n) ℝ

/-- The $j$-th standard orthonormal basis vector $\mathbf{e}_j \in \mathbb{R}^n$. -/
noncomputable def stdBasisVec (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j 1

theorem stdBasisVec_def (n : ℕ) (j : Fin n) : stdBasisVec n j = EuclideanSpace.single j 1 := by rfl

@[simp] theorem euclideanOrthonormalBasis_apply (n : ℕ) (j : Fin n) :
    euclideanOrthonormalBasis n j = stdBasisVec n j := by
  rw [euclideanOrthonormalBasis, EuclideanSpace.basisFun_apply, stdBasisVec_def]

@[simp] theorem stdBasisVec_apply (n : ℕ) (j k : Fin n) :
    stdBasisVec n j k = if k = j then 1 else 0 := by rw [stdBasisVec_def]; simp

@[simp] theorem norm_stdBasisVec (n : ℕ) (j : Fin n) : ‖stdBasisVec n j‖ = 1 := by
  rw [← euclideanOrthonormalBasis_apply]; exact (euclideanOrthonormalBasis n).orthonormal.1 j

theorem inner_stdBasisVec (n : ℕ) (j k : Fin n) :
    ⟪stdBasisVec n j, stdBasisVec n k⟫_ℝ = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk; rw [real_inner_self_eq_norm_sq, norm_stdBasisVec, one_pow]
  · rw [← euclideanOrthonormalBasis_apply, ← euclideanOrthonormalBasis_apply]
    exact (euclideanOrthonormalBasis n).orthonormal.2 hjk

private theorem isOrtho_stdBasis (n : ℕ) :
    (QuadraticMap.associated (cliffordForm n)).IsOrthoᵢ
      (euclideanOrthonormalBasis n).toBasis := fun i j hij ↦ by
  change QuadraticMap.associated (cliffordForm n)
    (euclideanOrthonormalBasis n i) (euclideanOrthonormalBasis n j) = 0
  rw [associated_cliffordForm_apply, (euclideanOrthonormalBasis n).orthonormal.2 hij, neg_zero]

/-- Linear embedding $\mathbb{R}^n \hookrightarrow \mathbb{C} \otimes \mathcal{C}\ell_{0,n}$
sending $x \mapsto \sum_{j=1}^n x_j \mathbf{e}_j$. -/
noncomputable def cliffordVec (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ComplexClifford n :=
  ((complexCliffordAlgEquiv n).symm.toLinearMap.restrictScalars ℝ).comp
    (((CliffordAlgebra.ι ((cliffordForm n).baseChange ℂ)).restrictScalars ℝ).comp
      (TensorProduct.mk ℝ ℂ (EuclideanSpace ℝ (Fin n)) 1))

theorem cliffordVec_def (n : ℕ) :
    cliffordVec n =
      ((complexCliffordAlgEquiv n).symm.toLinearMap.restrictScalars ℝ).comp
        (((CliffordAlgebra.ι ((cliffordForm n).baseChange ℂ)).restrictScalars ℝ).comp
          (TensorProduct.mk ℝ ℂ (EuclideanSpace ℝ (Fin n)) 1)) := by rfl

@[simp] theorem complexCliffordAlgEquiv_cliffordVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    complexCliffordAlgEquiv n (cliffordVec n x) =
      CliffordAlgebra.ι ((cliffordForm n).baseChange ℂ) (1 ⊗ₜ[ℝ] x) := by rw [cliffordVec_def]; simp

/-- The $j$-th Clifford generator $\mathbf{e}_j \in \mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
noncomputable def cliffordGen (n : ℕ) (j : Fin n) : ComplexClifford n :=
  cliffordVec n (stdBasisVec n j)

theorem cliffordGen_def (n : ℕ) (j : Fin n) :
    cliffordGen n j = cliffordVec n (stdBasisVec n j) := by rfl

theorem cliffordVec_eq_sum (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    cliffordVec n x = ∑ j : Fin n, x j • cliffordGen n j := by
  have hx : x = ∑ j : Fin n, x j • stdBasisVec n j := by ext k; simp [stdBasisVec_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, ← cliffordGen_def]

theorem cliffordVec_eq_sum_complex (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    cliffordVec n x = ∑ j : Fin n, (x j : ℂ) • cliffordGen n j := by
  rw [cliffordVec_eq_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.coe_smul]

@[simp] theorem cliffordVec_sq (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    cliffordVec n ξ * cliffordVec n ξ = -algebraMap ℝ (ComplexClifford n) (‖ξ‖ ^ 2) := by
  apply (complexCliffordAlgEquiv n).injective
  rw [map_mul, map_neg, complexCliffordAlgEquiv_cliffordVec, CliffordAlgebra.ι_sq_scalar,
    QuadraticForm.baseChange_tmul, one_mul, cliffordForm_apply, algebraMap_real_complexClifford_eq,
    AlgEquiv.commutes]
  simp

theorem cliffordVec_mul_add_swap (n : ℕ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    cliffordVec n x * cliffordVec n ξ + cliffordVec n ξ * cliffordVec n x =
      -algebraMap ℝ (ComplexClifford n) (2 * ⟪x, ξ⟫_ℝ) := by
  have hsq := cliffordVec_sq n (x + ξ)
  rw [map_add, mul_add, add_mul, add_mul, cliffordVec_sq, cliffordVec_sq, norm_add_sq_real] at hsq
  simp only [map_add, neg_add_rev] at hsq
  calc
    cliffordVec n x * cliffordVec n ξ + cliffordVec n ξ * cliffordVec n x =
        (-algebraMap ℝ (ComplexClifford n) (‖x‖ ^ 2) +
          (cliffordVec n x * cliffordVec n ξ + cliffordVec n ξ * cliffordVec n x) +
          -algebraMap ℝ (ComplexClifford n) (‖ξ‖ ^ 2)) +
          algebraMap ℝ (ComplexClifford n) (‖x‖ ^ 2) +
          algebraMap ℝ (ComplexClifford n) (‖ξ‖ ^ 2) := by abel
    _ = -algebraMap ℝ (ComplexClifford n) (2 * ⟪x, ξ⟫_ℝ) := by
        have hrearr :
            -algebraMap ℝ (ComplexClifford n) (‖x‖ ^ 2) +
              (cliffordVec n x * cliffordVec n ξ + cliffordVec n ξ * cliffordVec n x) +
              -algebraMap ℝ (ComplexClifford n) (‖ξ‖ ^ 2) =
            (-algebraMap ℝ (ComplexClifford n) (‖ξ‖ ^ 2) +
              (-algebraMap ℝ (ComplexClifford n) (2 * ⟪x, ξ⟫_ℝ) +
                -algebraMap ℝ (ComplexClifford n) (‖x‖ ^ 2))) := by
          simpa [add_assoc, add_comm, add_left_comm] using hsq
        rw [hrearr]; abel

/-- Graded anti-commutation relations $\mathbf{e}_j \mathbf{e}_k + \mathbf{e}_k \mathbf{e}_j =
-2\delta_{jk}$. -/
theorem cliffordGen_mul_add_swap (n : ℕ) (j k : Fin n) :
    cliffordGen n j * cliffordGen n k + cliffordGen n k * cliffordGen n j =
      if j = k then (-2 : ComplexClifford n) else 0 := by
  rw [cliffordGen_def, cliffordGen_def, cliffordVec_mul_add_swap, inner_stdBasisVec]
  split_ifs with hjk <;> simp [map_ofNat]

theorem cliffordGen_mul_comm_of_ne (n : ℕ) {j k : Fin n} (hjk : j ≠ k) :
    cliffordGen n j * cliffordGen n k = -(cliffordGen n k * cliffordGen n j) := by
  have h := cliffordGen_mul_add_swap n j k
  simp only [hjk, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp] theorem cliffordGen_sq (n : ℕ) (j : Fin n) : cliffordGen n j * cliffordGen n j = -1 := by
  rw [cliffordGen_def, cliffordVec_sq, norm_stdBasisVec, one_pow, map_one]

/-- Representation of the Euclidean inner product as the negative half anti-commutator
$-\frac{1}{2}(x\xi + \xi x) = \langle x, \xi \rangle_{\mathbb{R}}$ in
$\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
theorem cliffordVec_anticomm (n : ℕ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    -((1 / 2 : ℂ) • (cliffordVec n x * cliffordVec n ξ + cliffordVec n ξ * cliffordVec n x)) =
      algebraMap ℝ (ComplexClifford n) ⟪x, ξ⟫_ℝ := by
  rw [cliffordVec_mul_add_swap, smul_neg, neg_neg, algebraMap_real_complexClifford_eq,
    algebraMap_real_complexClifford_eq, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1; ring

theorem cliffordVec_anticomm_mem_center (n : ℕ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    -((1 / 2 : ℂ) • (cliffordVec n x * cliffordVec n ξ + cliffordVec n ξ * cliffordVec n x)) ∈
      Subalgebra.center ℂ (ComplexClifford n) := by
  rw [cliffordVec_anticomm, algebraMap_real_complexClifford_eq]
  exact Subalgebra.algebraMap_mem (Subalgebra.center ℂ (ComplexClifford n)) _

/-- The $2^n$-element multivector basis $\{\mathbf{e}_J\}_{J \subseteq \{1,\ldots,n\}}$ of
$\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
noncomputable def multivectorBasis (n : ℕ) :
    Module.Basis (Finset (Fin n)) ℂ (ComplexClifford n) :=
  (CliffordAlgebra.basis ((cliffordForm n).baseChange ℂ)
    ((euclideanOrthonormalBasis n).toBasis.baseChange ℂ)).map
    (complexCliffordAlgEquiv n).symm.toLinearEquiv

theorem multivectorBasis_def (n : ℕ) :
    multivectorBasis n =
      (CliffordAlgebra.basis ((cliffordForm n).baseChange ℂ)
        ((euclideanOrthonormalBasis n).toBasis.baseChange ℂ)).map
        (complexCliffordAlgEquiv n).symm.toLinearEquiv := by rfl

@[simp] theorem multivectorBasis_empty (n : ℕ) : multivectorBasis n ∅ = 1 := by
  rw [multivectorBasis_def, Module.Basis.map_apply, CliffordAlgebra.basis_empty]
  exact map_one (complexCliffordAlgEquiv n).symm

@[simp] theorem multivectorBasis_singleton (n : ℕ) (j : Fin n) :
    multivectorBasis n {j} = cliffordGen n j := by
  rw [multivectorBasis_def, Module.Basis.map_apply, CliffordAlgebra.basis_singleton,
    Module.Basis.baseChange_apply, OrthonormalBasis.coe_toBasis, euclideanOrthonormalBasis_apply]
  apply (complexCliffordAlgEquiv n).injective; simp [cliffordGen_def]

theorem multivectorBasis_eq_prod_sort (n : ℕ) (J : Finset (Fin n)) :
    multivectorBasis n J = ((J.sort (· ≤ ·)).map (cliffordGen n)).prod := by
  rw [multivectorBasis_def, Module.Basis.map_apply,
    CliffordAlgebra.basis_eq_prod_map_sort
      (QuadraticForm.isOrthoᵢ_associated_baseChange (isOrtho_stdBasis n))]
  apply (complexCliffordAlgEquiv n).injective
  simp only [AlgEquiv.toLinearEquiv_apply, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ ↦ by simp [cliffordGen_def, Module.Basis.baseChange_apply]

theorem multivector_sum_repr (n : ℕ) (Ψ : ComplexClifford n) :
    Ψ = ∑ J : Finset (Fin n), (multivectorBasis n).repr Ψ J • multivectorBasis n J :=
  ((multivectorBasis n).sum_repr Ψ).symm

/-- Multivector grade expansion $\Psi = \sum_{r=0}^n \sum_{|J|=r} \psi_J \mathbf{e}_J$. -/
theorem multivector_sum_card_repr (n : ℕ) (Ψ : ComplexClifford n) :
    Ψ = ∑ r ∈ Finset.range (n + 1),
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ J.card = r),
        (multivectorBasis n).repr Ψ J • multivectorBasis n J := by
  conv_lhs => rw [multivector_sum_repr n Ψ]
  exact (Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := Finset.range (n + 1))
    (fun J _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using J.card_le_univ)))
    (fun J ↦ (multivectorBasis n).repr Ψ J • multivectorBasis n J)).symm

/-! ### 2. Hermitian $\dagger$-Conjugation, Norm, Errata Counterexample, and Function Spaces -/

/-- Hermitian $\dagger$-conjugation $\Psi \mapsto \Psi^\dagger$ on
$\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
noncomputable def dagConj (n : ℕ) : ComplexClifford n →ₗ⋆[ℂ] ComplexClifford n :=
  (complexCliffordAlgEquiv n).symm.toLinearMap.comp
    ((CliffordAlgebra.conjStar (cliffordForm n)).comp
      (complexCliffordAlgEquiv n).toLinearMap)

theorem dagConj_def (n : ℕ) :
    dagConj n =
      (complexCliffordAlgEquiv n).symm.toLinearMap.comp
        ((CliffordAlgebra.conjStar (cliffordForm n)).comp
          (complexCliffordAlgEquiv n).toLinearMap) := by rfl

@[simp] theorem complexCliffordAlgEquiv_dagConj (n : ℕ) (Ψ : ComplexClifford n) :
    complexCliffordAlgEquiv n (dagConj n Ψ) =
      CliffordAlgebra.conjStar (cliffordForm n) (complexCliffordAlgEquiv n Ψ) := by
  rw [dagConj_def]; simp

/-- The $\mathbb{C}$-linear scalar part functional $[\Psi]_0$ on
$\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
noncomputable def scalarPart (n : ℕ) : ComplexClifford n →ₗ[ℂ] ℂ :=
  (CliffordAlgebra.scalarTrace ((cliffordForm n).baseChange ℂ)).comp
    (complexCliffordAlgEquiv n).toLinearMap

theorem scalarPart_def (n : ℕ) :
    scalarPart n =
      (CliffordAlgebra.scalarTrace ((cliffordForm n).baseChange ℂ)).comp
        (complexCliffordAlgEquiv n).toLinearMap := by rfl

theorem scalarPart_apply_raw (n : ℕ) (Ψ : ComplexClifford n) :
    scalarPart n Ψ =
      CliffordAlgebra.scalarTrace ((cliffordForm n).baseChange ℂ)
        (complexCliffordAlgEquiv n Ψ) := by rw [scalarPart_def]; simp

theorem inner_eq_scalarPart_dagConj_mul (n : ℕ) (Ψ Φ : ComplexClifford n) :
    ⟪Ψ, Φ⟫_ℂ = scalarPart n (dagConj n Ψ * Φ) := by
  change CliffordAlgebra.scalarTrace ((cliffordForm n).baseChange ℂ)
    (CliffordAlgebra.conjStar (cliffordForm n) (complexCliffordAlgEquiv n Ψ) *
      complexCliffordAlgEquiv n Φ) = _
  rw [scalarPart_apply_raw, map_mul (complexCliffordAlgEquiv n), complexCliffordAlgEquiv_dagConj]

@[simp] theorem dagConj_one (n : ℕ) : dagConj n 1 = 1 := by
  apply (complexCliffordAlgEquiv n).injective; simp

@[simp] theorem dagConj_dagConj (n : ℕ) (Ψ : ComplexClifford n) : dagConj n (dagConj n Ψ) = Ψ := by
  apply (complexCliffordAlgEquiv n).injective; simp

/-- Anti-multiplicativity $(\Phi \Psi)^\dagger = \Psi^\dagger \Phi^\dagger$. -/
@[simp] theorem dagConj_mul (n : ℕ) (Φ Ψ : ComplexClifford n) :
    dagConj n (Φ * Ψ) = dagConj n Ψ * dagConj n Φ := by
  apply (complexCliffordAlgEquiv n).injective; simp [CliffordAlgebra.conjStar_mul]

@[simp] theorem dagConj_algebraMap (n : ℕ) (z : ℂ) :
    dagConj n (algebraMap ℂ (ComplexClifford n) z) =
      algebraMap ℂ (ComplexClifford n) (conj z) := by
  apply (complexCliffordAlgEquiv n).injective; simp

@[simp] theorem dagConj_cliffordVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    dagConj n (cliffordVec n x) = -cliffordVec n x := by
  apply (complexCliffordAlgEquiv n).injective; simp

/-- Generator skew-Hermiticity $\mathbf{e}_j^\dagger = -\mathbf{e}_j$. -/
@[simp] theorem dagConj_cliffordGen (n : ℕ) (j : Fin n) :
    dagConj n (cliffordGen n j) = -cliffordGen n j := by rw [cliffordGen_def, dagConj_cliffordVec]

/-- Reversal and complex conjugation on scaled generator products
$(\psi_J \mathbf{e}_{j_1}\cdots \mathbf{e}_{j_r})^\dagger =
\overline{\psi_J}\,\mathbf{e}_{j_r}^\dagger \cdots \mathbf{e}_{j_1}^\dagger$. -/
theorem dagConj_smul_list_prod (n : ℕ) (c : ℂ) (l : List (Fin n)) :
    dagConj n (c • (l.map (cliffordGen n)).prod) =
      conj c • (l.reverse.map (fun j ↦ dagConj n (cliffordGen n j))).prod := by
  rw [LinearMap.map_smulₛₗ]; congr 1
  induction l with
  | nil => simp
  | cons j js ih => simp [List.prod_append, dagConj_mul, ih]

@[simp] theorem scalarPart_one (n : ℕ) : scalarPart n 1 = 1 := by
  rw [scalarPart_apply_raw]; simp

@[simp] theorem scalarPart_algebraMap (n : ℕ) (z : ℂ) :
    scalarPart n (algebraMap ℂ (ComplexClifford n) z) = z := by
  rw [scalarPart_apply_raw]; simp

theorem scalarPart_algebraMap_real (n : ℕ) (r : ℝ) :
    scalarPart n (algebraMap ℝ (ComplexClifford n) r) = (r : ℂ) := by
  rw [algebraMap_real_complexClifford_eq, scalarPart_algebraMap]

@[simp] theorem scalarPart_cliffordVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    scalarPart n (cliffordVec n x) = 0 := by rw [scalarPart_apply_raw]; simp

@[simp] theorem scalarPart_cliffordGen (n : ℕ) (j : Fin n) :
    scalarPart n (cliffordGen n j) = 0 := by rw [cliffordGen_def, scalarPart_cliffordVec]

theorem scalarPart_mul_comm (n : ℕ) (Φ Ψ : ComplexClifford n) :
    scalarPart n (Φ * Ψ) = scalarPart n (Ψ * Φ) := by
  rw [scalarPart_apply_raw, scalarPart_apply_raw]; simp [CliffordAlgebra.scalarTrace_mul_comm]

@[simp] theorem scalarPart_dagConj (n : ℕ) (Ψ : ComplexClifford n) :
    scalarPart n (dagConj n Ψ) = conj (scalarPart n Ψ) := by
  rw [scalarPart_apply_raw, scalarPart_apply_raw]; simp [CliffordAlgebra.scalarTrace_conjStar]

theorem multivectorBasis_repr_empty_eq_scalarPart (n : ℕ) (Ψ : ComplexClifford n) :
    (multivectorBasis n).repr Ψ ∅ = scalarPart n Ψ := by
  rw [multivectorBasis_def, Module.Basis.map_repr, LinearEquiv.trans_apply, scalarPart_apply_raw]
  simp [CliffordAlgebra.basis_repr_empty]

/-- Counterexample showing that for $n = 1$, the full Clifford product $\Psi^\dagger \Psi$ of a
nonzero complexified multivector $\Psi = 1 + i\mathbf{e}_1$ equals $2 + 2i\mathbf{e}_1$ and is
not a real scalar in $\mathbb{C} \otimes \mathcal{C}\ell_{0,1}$. -/
theorem exists_dagConj_mul_self_not_mem_real_scalars :
    ∃ Ψ : ComplexClifford 1,
      Ψ ≠ 0 ∧
      dagConj 1 Ψ * Ψ = 2 + (2 * Complex.I) • cliffordGen 1 0 ∧
      dagConj 1 Ψ * Ψ ∉ Set.range (algebraMap ℝ (ComplexClifford 1)) := by
  let e₀ : ComplexClifford 1 := cliffordGen 1 0
  have hprod : dagConj 1 (1 + Complex.I • e₀) * (1 + Complex.I • e₀) =
      2 + (2 * Complex.I) • e₀ := by
    have hdag : dagConj 1 (1 + Complex.I • e₀) = 1 + Complex.I • e₀ := by
      simp [e₀, map_add, LinearMap.map_smulₛₗ]
    rw [hdag]
    calc
      (1 + Complex.I • e₀) * (1 + Complex.I • e₀) =
          1 + Complex.I • e₀ + Complex.I • e₀ + (Complex.I * Complex.I) • (e₀ * e₀) := by
        simp [mul_add, add_mul, smul_smul, add_assoc]
      _ = 2 + (2 * Complex.I) • e₀ := by
        rw [show e₀ * e₀ = -1 from cliffordGen_sq 1 0, Complex.I_mul_I]
        simp only [neg_smul, one_smul, neg_neg]
        calc
          1 + Complex.I • e₀ + Complex.I • e₀ + 1 =
              (1 + 1) + (1 + 1 : ℂ) • (Complex.I • e₀) := by rw [add_smul, one_smul]; abel
          _ = 2 + (2 * Complex.I) • e₀ := by rw [smul_smul]; norm_num
  refine ⟨1 + Complex.I • e₀, ?_, hprod, ?_⟩
  · intro hzero
    have hrepr := congr_arg (fun x ↦ (multivectorBasis 1).repr x {0}) hzero
    have he₀ : e₀ = multivectorBasis 1 {0} := (multivectorBasis_singleton 1 0).symm
    have h1 : (1 : ComplexClifford 1) = multivectorBasis 1 ∅ := (multivectorBasis_empty 1).symm
    rw [he₀, h1, map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply] at hrepr
    simp [Complex.I_ne_zero] at hrepr
  · rintro ⟨r, hr⟩
    rw [hprod] at hr
    have hrepr := congr_arg (fun x ↦ (multivectorBasis 1).repr x {0}) hr
    have he₀ : e₀ = multivectorBasis 1 {0} := (multivectorBasis_singleton 1 0).symm
    have h2 : (2 : ComplexClifford 1) = (2 : ℂ) • multivectorBasis 1 ∅ := by
      rw [multivectorBasis_empty, Algebra.smul_def, map_ofNat, mul_one]
    have halg : algebraMap ℝ (ComplexClifford 1) r = (r : ℂ) • multivectorBasis 1 ∅ := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul, multivectorBasis_empty]
    rw [halg, h2, he₀, map_add, map_smul, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Module.Basis.repr_self_apply, Module.Basis.repr_self_apply] at hrepr
    simp [Complex.I_ne_zero] at hrepr

/-- Sharp scalar-part norm identity: $\|\Psi\|^2 = [\Psi^\dagger \Psi]_0$ in $\mathbb{C}$. -/
theorem norm_sq_eq_scalarPart_dagConj_mul_self (n : ℕ) (Ψ : ComplexClifford n) :
    ((‖Ψ‖ ^ 2 : ℝ) : ℂ) = scalarPart n (dagConj n Ψ * Ψ) := by
  rw [Complex.ofReal_pow, ← inner_eq_scalarPart_dagConj_mul, inner_self_eq_norm_sq_to_K]; rfl

theorem norm_sq_eq_re_scalarPart_dagConj_mul_self (n : ℕ) (Ψ : ComplexClifford n) :
    ‖Ψ‖ ^ 2 = (scalarPart n (dagConj n Ψ * Ψ)).re := by
  have h := congr_arg Complex.re (norm_sq_eq_scalarPart_dagConj_mul_self n Ψ)
  rwa [Complex.ofReal_re] at h

/-- Coordinate Parseval identity $\|\Psi\|^2 = \sum_J |\psi_J|^2$ in the multivector basis. -/
theorem norm_sq_eq_sum_multivectorBasis_repr (n : ℕ) (Ψ : ComplexClifford n) :
    ‖Ψ‖ ^ 2 = ∑ J : Finset (Fin n), ‖(multivectorBasis n).repr Ψ J‖ ^ 2 := by
  have hraw := CliffordAlgebra.scalarTrace_conjStar_mul_self (isOrtho_stdBasis n)
    (complexCliffordAlgEquiv n Ψ)
  have hrepr : (CliffordAlgebra.basis ((cliffordForm n).baseChange ℂ)
      ((euclideanOrthonormalBasis n).toBasis.baseChange ℂ)).repr (complexCliffordAlgEquiv n Ψ) =
      (multivectorBasis n).repr Ψ := rfl
  rw [hrepr] at hraw
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, -cliffordForm n ((euclideanOrthonormalBasis n).toBasis i)) = 1 :=
    fun s ↦ Finset.prod_eq_one fun i _ ↦ by simp
  simp only [hprod, mul_one] at hraw
  have hsum : (((multivectorBasis n).repr Ψ).sum fun _ z ↦ Complex.normSq z) =
      ∑ J : Finset (Fin n), ‖(multivectorBasis n).repr Ψ J‖ ^ 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun J _ ↦ Complex.normSq_eq_norm_sq _
  rw [hsum] at hraw
  have hlhs : scalarPart n (dagConj n Ψ * Ψ) =
      CliffordAlgebra.scalarTrace ((cliffordForm n).baseChange ℂ)
        (CliffordAlgebra.conjStar (cliffordForm n) (complexCliffordAlgEquiv n Ψ) *
          complexCliffordAlgEquiv n Ψ) := by rw [scalarPart_apply_raw]; simp
  rw [← hlhs, ← norm_sq_eq_scalarPart_dagConj_mul_self] at hraw
  exact Complex.ofReal_injective hraw

theorem norm_sq_pos_iff (n : ℕ) (Ψ : ComplexClifford n) : 0 < ‖Ψ‖ ^ 2 ↔ Ψ ≠ 0 := by
  simp [sq_pos_iff]

@[simp] theorem norm_one_complexClifford (n : ℕ) : ‖(1 : ComplexClifford n)‖ = 1 := by
  have hsq : ‖(1 : ComplexClifford n)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_scalarPart_dagConj_mul_self]; simp
  nlinarith [norm_nonneg (1 : ComplexClifford n)]

@[simp] theorem norm_algebraMap_complexClifford (n : ℕ) (z : ℂ) :
    ‖algebraMap ℂ (ComplexClifford n) z‖ = ‖z‖ := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one_complexClifford, mul_one]

@[simp] theorem norm_dagConj (n : ℕ) (Ψ : ComplexClifford n) : ‖dagConj n Ψ‖ = ‖Ψ‖ := by
  have hsq : ‖dagConj n Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_scalarPart_dagConj_mul_self, norm_sq_eq_re_scalarPart_dagConj_mul_self,
      dagConj_dagConj, scalarPart_mul_comm]
  nlinarith [norm_nonneg (dagConj n Ψ), norm_nonneg Ψ]

/-- Left Clifford multiplication by any Euclidean vector $v \in \mathbb{R}^n$ scales the
multivector norm by $\|v\|$. -/
@[simp] theorem norm_cliffordVec_mul (n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (Ψ : ComplexClifford n) : ‖cliffordVec n v * Ψ‖ = ‖v‖ * ‖Ψ‖ := by
  have hsq : ‖cliffordVec n v * Ψ‖ ^ 2 = (‖v‖ * ‖Ψ‖) ^ 2 := by
    rw [norm_sq_eq_re_scalarPart_dagConj_mul_self, dagConj_mul, dagConj_cliffordVec, mul_assoc,
      ← mul_assoc (-cliffordVec n v), neg_mul, cliffordVec_sq, neg_neg,
      algebraMap_real_complexClifford_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, mul_smul_comm, map_smul, smul_eq_mul,
      ← norm_sq_eq_scalarPart_dagConj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  nlinarith [norm_nonneg (cliffordVec n v * Ψ), mul_nonneg (norm_nonneg v) (norm_nonneg Ψ)]

/-- Right Clifford multiplication by any Euclidean vector $v \in \mathbb{R}^n$ scales the
multivector norm by $\|v\|$. -/
@[simp] theorem norm_mul_cliffordVec (n : ℕ) (Ψ : ComplexClifford n)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Ψ * cliffordVec n v‖ = ‖Ψ‖ * ‖v‖ := by
  rw [← norm_dagConj, dagConj_mul, dagConj_cliffordVec, neg_mul, norm_neg, norm_cliffordVec_mul,
    norm_dagConj, mul_comm]

@[simp] theorem norm_cliffordVec (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖cliffordVec n v‖ = ‖v‖ := by simpa using norm_cliffordVec_mul n v 1

@[simp] theorem norm_cliffordGen_mul (n : ℕ) (j : Fin n) (Ψ : ComplexClifford n) :
    ‖cliffordGen n j * Ψ‖ = ‖Ψ‖ := by
  rw [cliffordGen_def, norm_cliffordVec_mul, norm_stdBasisVec, one_mul]

@[simp] theorem norm_cliffordGen (n : ℕ) (j : Fin n) : ‖cliffordGen n j‖ = 1 := by
  rw [cliffordGen_def, norm_cliffordVec, norm_stdBasisVec]

@[simp] theorem norm_multivectorBasis_mul (n : ℕ) (J : Finset (Fin n)) (Ψ : ComplexClifford n) :
    ‖multivectorBasis n J * Ψ‖ = ‖Ψ‖ := by
  rw [multivectorBasis_eq_prod_sort]
  induction J.sort (· ≤ ·) with
  | nil => simp
  | cons j js ih => simp only [List.map_cons, List.prod_cons, mul_assoc, norm_cliffordGen_mul, ih]

@[simp] theorem norm_multivectorBasis (n : ℕ) (J : Finset (Fin n)) :
    ‖multivectorBasis n J‖ = 1 := by simpa using norm_multivectorBasis_mul n J 1

/-- Explicit submultiplicativity bound $\|\Phi \Psi\| \le 2^{n/2} \|\Phi\| \|\Psi\|$ on
$\mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
theorem norm_mul_le (n : ℕ) (Φ Ψ : ComplexClifford n) :
    ‖Φ * Ψ‖ ≤ Real.sqrt (2 ^ n) * ‖Φ‖ * ‖Ψ‖ := by
  conv_lhs => rw [multivector_sum_repr n Φ]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ J : Finset (Fin n),
      ‖(multivectorBasis n).repr Φ J • multivectorBasis n J * Ψ‖ =
        ‖(multivectorBasis n).repr Φ J‖ * ‖Ψ‖ := fun J ↦ by
    rw [smul_mul_assoc, norm_smul, norm_multivectorBasis_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Ψ)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Finset (Fin n)))
    (fun _ ↦ (1 : ℝ)) (fun J ↦ ‖(multivectorBasis n).repr Φ J‖)
  simp only [one_mul, sq, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcs
  have hsum_sq : (∑ J : Finset (Fin n),
      ‖(multivectorBasis n).repr Φ J‖ * ‖(multivectorBasis n).repr Φ J‖) = ‖Φ‖ ^ 2 := by
    rw [norm_sq_eq_sum_multivectorBasis_repr]
    exact Finset.sum_congr rfl fun J _ ↦ by ring
  rwa [hsum_sq, Real.sqrt_sq (norm_nonneg Φ)] at hcs

instance instContinuousMulComplexClifford (n : ℕ) : ContinuousMul (ComplexClifford n) :=
  ⟨continuous_iff_continuousAt.mpr fun p : ComplexClifford n × ComplexClifford n ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C : ℝ := Real.sqrt (2 ^ n)
    have hCpos : 0 < C := Real.sqrt_pos.mpr (by positivity)
    let M : ℝ := ‖p.1‖ + ‖p.2‖ + 1
    have hMpos : 0 < M := by positivity
    refine ⟨min 1 (ε / (2 * C * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
    rcases hq with ⟨hq1, hq2⟩
    have hdecomp : q.1 * q.2 - p.1 * p.2 = q.1 * (q.2 - p.2) + (q.1 - p.1) * p.2 := by
      noncomm_ring
    rw [dist_eq_norm, hdecomp]
    calc
      ‖q.1 * (q.2 - p.2) + (q.1 - p.1) * p.2‖ ≤
          ‖q.1 * (q.2 - p.2)‖ + ‖(q.1 - p.1) * p.2‖ := norm_add_le _ _
      _ ≤ C * ‖q.1‖ * ‖q.2 - p.2‖ + C * ‖q.1 - p.1‖ * ‖p.2‖ :=
          add_le_add (norm_mul_le n _ _) (norm_mul_le n _ _)
      _ ≤ C * M * ‖q.2 - p.2‖ + C * M * ‖q.1 - p.1‖ := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ hCpos.le) (norm_nonneg _)
            have h1 : ‖q.1‖ - ‖p.1‖ ≤ ‖q.1 - p.1‖ := norm_sub_norm_le q.1 p.1
            dsimp [M]; linarith [hq1.le.trans (min_le_left _ _), norm_nonneg p.2]
          · have : C * ‖q.1 - p.1‖ * ‖p.2‖ = C * ‖p.2‖ * ‖q.1 - p.1‖ := by ring
            rw [this]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg p.1]) hCpos.le
      _ < C * M * (ε / (2 * C * M)) + C * M * (ε / (2 * C * M)) := by
          have hCM : 0 < C * M := mul_pos hCpos hMpos
          exact add_lt_add
            (mul_lt_mul_of_pos_left (hq2.trans_le (min_le_right _ _)) hCM)
            (mul_lt_mul_of_pos_left (hq1.trans_le (min_le_right _ _)) hCM)
      _ = ε := by have hCMne : C * M ≠ 0 := (mul_pos hCpos hMpos).ne'; field_simp [hCMne]; ring⟩

instance instIsTopologicalRingComplexClifford (n : ℕ) :
    IsTopologicalRing (ComplexClifford n) where

/-- Left multiplication by $a \in \mathbb{C} \otimes \mathcal{C}\ell_{0,n}$ as a continuous
$\mathbb{C}$-linear map. -/
noncomputable def mulLeftCLM (n : ℕ) (a : ComplexClifford n) :
    ComplexClifford n →L[ℂ] ComplexClifford n := (LinearMap.mulLeft ℂ a).toContinuousLinearMap

theorem mulLeftCLM_def (n : ℕ) (a : ComplexClifford n) :
    mulLeftCLM n a = (LinearMap.mulLeft ℂ a).toContinuousLinearMap := by rfl

@[simp] theorem mulLeftCLM_apply (n : ℕ) (a Ψ : ComplexClifford n) :
    mulLeftCLM n a Ψ = a * Ψ := by rw [mulLeftCLM_def]; rfl

/-- Right multiplication by $a \in \mathbb{C} \otimes \mathcal{C}\ell_{0,n}$ as a continuous
$\mathbb{C}$-linear map. -/
noncomputable def mulRightCLM (n : ℕ) (a : ComplexClifford n) :
    ComplexClifford n →L[ℂ] ComplexClifford n := (LinearMap.mulRight ℂ a).toContinuousLinearMap

theorem mulRightCLM_def (n : ℕ) (a : ComplexClifford n) :
    mulRightCLM n a = (LinearMap.mulRight ℂ a).toContinuousLinearMap := by rfl

@[simp] theorem mulRightCLM_apply (n : ℕ) (a Ψ : ComplexClifford n) :
    mulRightCLM n a Ψ = Ψ * a := by rw [mulRightCLM_def]; rfl

/-- Scalar part $[\cdot]_0$ as a continuous $\mathbb{C}$-linear functional. -/
noncomputable def scalarPartCLM (n : ℕ) : ComplexClifford n →L[ℂ] ℂ :=
  (scalarPart n).toContinuousLinearMap

theorem scalarPartCLM_def (n : ℕ) :
    scalarPartCLM n = (scalarPart n).toContinuousLinearMap := by rfl

@[simp] theorem scalarPartCLM_apply (n : ℕ) (Ψ : ComplexClifford n) :
    scalarPartCLM n Ψ = scalarPart n Ψ := by rw [scalarPartCLM_def]; rfl

/-- Hermitian $\dagger$-conjugation as a continuous conjugate-linear isometry. -/
noncomputable def dagConjCLM (n : ℕ) : ComplexClifford n →L⋆[ℂ] ComplexClifford n :=
  LinearMap.mkContinuous (dagConj n) 1 fun Ψ ↦ by simp

theorem dagConjCLM_def (n : ℕ) :
    dagConjCLM n = LinearMap.mkContinuous (dagConj n) 1 (fun Ψ ↦ by simp) := by rfl

@[simp] theorem dagConjCLM_apply (n : ℕ) (Ψ : ComplexClifford n) :
    dagConjCLM n Ψ = dagConj n Ψ := by rw [dagConjCLM_def]; rfl

/-- The Clifford-valued sesquilinear $L^2$ pairing
$\langle \Psi, \Phi \rangle_{L^2} = \int_{\mathbb{R}^n} \Psi(x)^\dagger \Phi(x)\,dx$. -/
noncomputable def cliffordL2Pairing (n : ℕ)
    (Ψ Φ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) : ComplexClifford n :=
  ∫ x, dagConj n (Ψ x) * Φ x

theorem cliffordL2Pairing_def (n : ℕ)
    (Ψ Φ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) :
    cliffordL2Pairing n Ψ Φ = ∫ x, dagConj n (Ψ x) * Φ x := by rfl

theorem scalarPart_cliffordL2Pairing (n : ℕ)
    {Ψ Φ : EuclideanSpace ℝ (Fin n) → ComplexClifford n}
    (h : Integrable (fun x ↦ dagConj n (Ψ x) * Φ x)) :
    scalarPart n (cliffordL2Pairing n Ψ Φ) = ∫ x, ⟪Ψ x, Φ x⟫_ℂ := by
  rw [cliffordL2Pairing_def, ← scalarPartCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ h]
  simp only [scalarPartCLM_apply, ← inner_eq_scalarPart_dagConj_mul]

theorem integrable_dagConj_mul_schwartz (n : ℕ)
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    Integrable (fun x ↦ dagConj n (Ψ x) * Φ x) := by
  have hcont : Continuous (fun x ↦ dagConj n (Ψ x) * Φ x) :=
    ((dagConjCLM n).continuous.comp Ψ.continuous).mul Φ.continuous
  refine Integrable.mono'
    (((Ψ.integrable_pow_mul_norm_iteratedFDeriv 0 0).const_mul
      (Real.sqrt (2 ^ n))).const_mul (SchwartzMap.seminorm ℝ 0 0 Φ))
    hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have hΦ : ‖Φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 Φ := SchwartzMap.norm_le_seminorm ℝ Φ x
  calc
    ‖dagConj n (Ψ x) * Φ x‖ ≤ Real.sqrt (2 ^ n) * ‖dagConj n (Ψ x)‖ * ‖Φ x‖ := norm_mul_le n _ _
    _ = Real.sqrt (2 ^ n) * ‖Ψ x‖ * ‖Φ x‖ := by rw [norm_dagConj]
    _ ≤ Real.sqrt (2 ^ n) * ‖Ψ x‖ * SchwartzMap.seminorm ℝ 0 0 Φ := by gcongr
    _ = SchwartzMap.seminorm ℝ 0 0 Φ *
        (Real.sqrt (2 ^ n) * (‖x‖ ^ 0 * ‖iteratedFDeriv ℝ 0 Ψ x‖)) := by
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]; ring

/-- Density of the Clifford-valued Schwartz space $\mathcal{S}(\mathbb{R}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ in Bochner
$L^p(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ for $1 \le p < \infty$. -/
theorem denseRange_schwartz_toLp (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange
      (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin n)) (ComplexClifford n) p volume) :=
  SchwartzMap.denseRange_toLpCLM hp

/-- Continuous linear embedding of Bochner $L^p(\mathbb{R}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ into tempered distributions
$\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$ for $1 \le p \le \infty$. -/
noncomputable def lpToTemperedDistribution (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
  MeasureTheory.Lp.toTemperedDistributionCLM (ComplexClifford n) volume p

theorem lpToTemperedDistribution_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpToTemperedDistribution n p =
      MeasureTheory.Lp.toTemperedDistributionCLM (ComplexClifford n) volume p := by rfl

@[simp] theorem lpToTemperedDistribution_apply_apply (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    lpToTemperedDistribution n p f φ = ∫ x, φ x • f x := by
  rw [lpToTemperedDistribution_def, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]

theorem ker_lpToTemperedDistribution_eq_bot (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LinearMap.ker (lpToTemperedDistribution n p).toLinearMap = ⊥ :=
  MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot

/-! ### 3. Dirac Operator and Paper Fourier Transform -/

/-- Pointwise Euclidean Dirac operator $(\mathbf{D}\Psi)(x) = \sum_{j=1}^n \mathbf{e}_j
\partial_{x_j} \Psi(x)$ on functions $\mathbb{R}^n \to \mathbb{C} \otimes \mathcal{C}\ell_{0,n}$. -/
noncomputable def diracFun (n : ℕ) (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n)
    (x : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  ∑ j : Fin n, cliffordGen n j * lineDeriv ℝ Ψ x (stdBasisVec n j)

theorem diracFun_def (n : ℕ) (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) :
    diracFun n Ψ = fun x ↦ ∑ j : Fin n, cliffordGen n j * lineDeriv ℝ Ψ x (stdBasisVec n j) := by
  rfl

@[simp] theorem diracFun_apply (n : ℕ) (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n)
    (x : EuclideanSpace ℝ (Fin n)) :
    diracFun n Ψ x = ∑ j : Fin n, cliffordGen n j * lineDeriv ℝ Ψ x (stdBasisVec n j) := by rfl

/-- The Euclidean Dirac operator $\mathbf{D} = \sum_{j=1}^n \mathbf{e}_j \partial_{x_j}$ as a
continuous $\mathbb{C}$-linear operator on $\mathcal{S}(\mathbb{R}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{0,n})$. -/
noncomputable def diracSchwartz (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
  ∑ j : Fin n, SchwartzMap.postcompCLM (𝕜 := ℂ) (mulLeftCLM n (cliffordGen n j)) ∘L
    lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) (stdBasisVec n j)

theorem diracSchwartz_def (n : ℕ) :
    diracSchwartz n = ∑ j : Fin n,
      SchwartzMap.postcompCLM (𝕜 := ℂ) (mulLeftCLM n (cliffordGen n j)) ∘L
        lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) (stdBasisVec n j) := by rfl

theorem diracSchwartz_eq_sum (n : ℕ) (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    diracSchwartz n Ψ = ∑ j : Fin n,
      (∂_{stdBasisVec n j} Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)).postcompCLM
        (𝕜 := ℂ) (mulLeftCLM n (cliffordGen n j)) := by
  rw [diracSchwartz_def, sum_apply]; rfl

@[simp] theorem diracSchwartz_apply (n : ℕ) (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n))
    (x : EuclideanSpace ℝ (Fin n)) :
    diracSchwartz n Ψ x = ∑ j : Fin n, cliffordGen n j * ∂_{stdBasisVec n j} Ψ x := by
  rw [diracSchwartz_eq_sum]; simp

theorem coe_diracSchwartz_eq_diracFun (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    (diracSchwartz n Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) = diracFun n Ψ := by
  ext x; rw [diracSchwartz_apply, diracFun_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [SchwartzMap.lineDerivOp_apply]

/-- The Euclidean Laplacian $\Delta = \sum_{j=1}^n \partial_{x_j}^2$ as a continuous
$\mathbb{C}$-linear operator on $\mathcal{S}(\mathbb{R}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{0,n})$. -/
noncomputable def laplacianSchwartz (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
  laplacianCLM ℂ (EuclideanSpace ℝ (Fin n)) 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)

theorem laplacianSchwartz_def (n : ℕ) :
    laplacianSchwartz n =
      laplacianCLM ℂ (EuclideanSpace ℝ (Fin n)) 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) := by
  rfl

@[simp] theorem laplacianSchwartz_apply_eq_laplacian (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    laplacianSchwartz n Ψ = Δ Ψ := by
  rw [laplacianSchwartz_def, SchwartzMap.laplacianCLM_eq]

theorem laplacianSchwartz_eq_sum (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    laplacianSchwartz n Ψ = ∑ j : Fin n, ∂_{stdBasisVec n j} (∂_{stdBasisVec n j} Ψ) := by
  rw [laplacianSchwartz_apply_eq_laplacian,
    SchwartzMap.laplacian_eq_sum (euclideanOrthonormalBasis n) Ψ]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [euclideanOrthonormalBasis_apply]

private theorem lineDerivOp_postcompCLM_mulLeft (n : ℕ) (a : ComplexClifford n)
    (v : EuclideanSpace ℝ (Fin n)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    ∂_{v} (φ.postcompCLM (𝕜 := ℂ) (mulLeftCLM n a)) =
      (∂_{v} φ).postcompCLM (𝕜 := ℂ) (mulLeftCLM n a) := by
  have h1 : φ.postcompCLM (𝕜 := ℂ) (mulLeftCLM n a) =
      φ.postcompCLM (𝕜 := ℝ) ((mulLeftCLM n a).restrictScalars ℝ) := by ext; rfl
  have h2 : (∂_{v} φ).postcompCLM (𝕜 := ℂ) (mulLeftCLM n a) =
      (∂_{v} φ).postcompCLM (𝕜 := ℝ) ((mulLeftCLM n a).restrictScalars ℝ) := by ext; rfl
  rw [h1, h2, TauCeti.lineDerivOp_postcompCLM]

/-- Dirac factorization of the Euclidean Laplacian: $\mathbf{D}^2 \Psi = -\Delta \Psi$ on
$\mathcal{S}(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$. -/
@[simp] theorem diracSchwartz_sq (n : ℕ) (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    diracSchwartz n (diracSchwartz n Ψ) = -laplacianSchwartz n Ψ := by
  ext x
  have hexpand : diracSchwartz n (diracSchwartz n Ψ) x =
      ∑ j : Fin n, ∑ k : Fin n, (cliffordGen n j * cliffordGen n k) *
        (∂_{stdBasisVec n j} (∂_{stdBasisVec n k} Ψ) :
          𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x := by
    rw [diracSchwartz_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diracSchwartz_eq_sum, LineDeriv.lineDerivOp_sum, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lineDerivOp_postcompCLM_mulLeft, SchwartzMap.postcompCLM_apply, mulLeftCLM_apply, mul_assoc]
  have hswap : diracSchwartz n (diracSchwartz n Ψ) x =
      ∑ j : Fin n, ∑ k : Fin n, (cliffordGen n k * cliffordGen n j) *
        (∂_{stdBasisVec n j} (∂_{stdBasisVec n k} Ψ) :
          𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x := by
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_comm Ψ (stdBasisVec n k) (stdBasisVec n j)]
  have hdouble : (2 : ℂ) • diracSchwartz n (diracSchwartz n Ψ) x =
      (2 : ℂ) • ((-laplacianSchwartz n Ψ) x) := by
    rw [two_smul]
    conv_lhs => lhs; rw [hexpand]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    have hsum : (∑ j : Fin n, (∑ k : Fin n, (cliffordGen n j * cliffordGen n k) *
          (∂_{stdBasisVec n j} (∂_{stdBasisVec n k} Ψ) :
            𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x +
        ∑ k : Fin n, (cliffordGen n k * cliffordGen n j) *
          (∂_{stdBasisVec n j} (∂_{stdBasisVec n k} Ψ) :
            𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x)) =
        ∑ j : Fin n, (-2 : ComplexClifford n) *
          (∂_{stdBasisVec n j} (∂_{stdBasisVec n j} Ψ) :
            𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ k : Fin n,
          (cliffordGen n j * cliffordGen n k) *
              (∂_{stdBasisVec n j} (∂_{stdBasisVec n k} Ψ) :
                𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x +
            (cliffordGen n k * cliffordGen n j) *
              (∂_{stdBasisVec n j} (∂_{stdBasisVec n k} Ψ) :
                𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x =
            if j = k then (-2 : ComplexClifford n) *
              (∂_{stdBasisVec n j} (∂_{stdBasisVec n k} Ψ) :
                𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) x else 0 := by
        intro k; rw [← add_mul, cliffordGen_mul_add_swap]; split_ifs <;> simp
      simp_rw [hinner]; simp
    rw [hsum, neg_apply, laplacianSchwartz_eq_sum, sum_apply, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_ofNat, neg_mul]
  exact smul_right_injective (ComplexClifford n) (two_ne_zero' ℂ) hdouble

/-- Even iterates of the Dirac operator: $\mathbf{D}^{2m} \Psi = (-\Delta)^m \Psi$. -/
theorem diracSchwartz_iterate_even (n m : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    (diracSchwartz n)^[2 * m] Ψ = (-laplacianSchwartz n)^[m] Ψ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, show m + 1 = 1 + m by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, ih]
    simp [Function.iterate_succ_apply']

/-- Odd iterates of the Dirac operator: $\mathbf{D}^{2m+1} \Psi = (-\Delta)^m \mathbf{D} \Psi$. -/
theorem diracSchwartz_iterate_odd (n m : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    (diracSchwartz n)^[2 * m + 1] Ψ = (-laplacianSchwartz n)^[m] (diracSchwartz n Ψ) := by
  rw [Function.iterate_add_apply, Function.iterate_one, diracSchwartz_iterate_even]

/-- Distributional Euclidean Dirac operator $\mathbf{D}$ on tempered distributions
$\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$. -/
noncomputable def diracDist (n : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
  ∑ j : Fin n,
    PointwiseConvergenceCLM.postcomp 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
      (mulLeftCLM n (cliffordGen n j)) ∘L
      lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) (stdBasisVec n j)

theorem diracDist_def (n : ℕ) :
    diracDist n = ∑ j : Fin n,
      PointwiseConvergenceCLM.postcomp 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        (mulLeftCLM n (cliffordGen n j)) ∘L
        lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n) (stdBasisVec n j) := by
  rfl

@[simp] theorem diracDist_apply_apply (n : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    diracDist n T φ = ∑ j : Fin n, cliffordGen n j * T (-∂_{stdBasisVec n j} φ) := by
  simp only [diracDist_def, sum_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change mulLeftCLM n (cliffordGen n j) ((∂_{stdBasisVec n j} T) φ) = _
  rw [mulLeftCLM_apply, TemperedDistribution.lineDerivOp_apply_apply]

private theorem integrable_schwartz_smul (n : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    Integrable (fun x ↦ φ x • f x) :=
  Integrable.mono' ((f.integrable (μ := volume)).norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ))
    (φ.continuous.smul f.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ x) (norm_nonneg _))

theorem diracDist_toTemperedDistribution (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    diracDist n (Ψ : 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n)) =
      (diracSchwartz n Ψ : 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n)) := by
  ext φ; rw [diracDist_apply_apply, SchwartzMap.coe_apply]
  have h1 : ∀ j : Fin n,
      (Ψ : 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (-∂_{stdBasisVec n j} φ) =
        ((∂_{stdBasisVec n j} Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
          𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n)) φ := fun j ↦ by
    rw [← TemperedDistribution.lineDerivOp_apply_apply,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
  simp_rw [h1, SchwartzMap.coe_apply]
  have h2 : ∀ j : Fin n, cliffordGen n j * ∫ x, φ x • ∂_{stdBasisVec n j} Ψ x =
      ∫ x, φ x • (cliffordGen n j * ∂_{stdBasisVec n j} Ψ x) := fun j ↦ by
    rw [← mulLeftCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ (integrable_schwartz_smul n φ _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
  simp_rw [h2]; rw [← integral_finsetSum]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [diracSchwartz_apply, Finset.smul_sum])
  · intro j _
    simpa using integrable_schwartz_smul n φ
      ((∂_{stdBasisVec n j} Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)).postcompCLM
        (𝕜 := ℂ) (mulLeftCLM n (cliffordGen n j)))

/-- Distributional Dirac factorization $\mathbf{D}^2 T = -\Delta T$ on
$\mathcal{S}'(\mathbb{R}^n; \mathbb{C} \otimes \mathcal{C}\ell_{0,n})$. -/
@[simp] theorem diracDist_sq (n : ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    diracDist n (diracDist n T) = -Δ T := by
  ext φ
  have hexpand : diracDist n (diracDist n T) φ = ∑ j : Fin n, ∑ k : Fin n,
      (cliffordGen n j * cliffordGen n k) * T (∂_{stdBasisVec n k} (∂_{stdBasisVec n j} φ)) := by
    rw [diracDist_apply_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diracDist_apply_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, LineDeriv.lineDerivOp_neg, neg_neg]
  have hswap : diracDist n (diracDist n T) φ = ∑ j : Fin n, ∑ k : Fin n,
      (cliffordGen n k * cliffordGen n j) * T (∂_{stdBasisVec n k} (∂_{stdBasisVec n j} φ)) := by
    rw [hexpand, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [SchwartzMap.lineDerivOp_comm φ (stdBasisVec n j) (stdBasisVec n k)]
  have hdouble : (2 : ℂ) • diracDist n (diracDist n T) φ = (2 : ℂ) • ((-Δ T) φ) := by
    rw [two_smul]
    conv_lhs => lhs; rw [hexpand]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    have hsum : (∑ j : Fin n, (∑ k : Fin n, (cliffordGen n j * cliffordGen n k) *
          T (∂_{stdBasisVec n k} (∂_{stdBasisVec n j} φ)) +
        ∑ k : Fin n, (cliffordGen n k * cliffordGen n j) *
          T (∂_{stdBasisVec n k} (∂_{stdBasisVec n j} φ)))) =
        ∑ j : Fin n, (-2 : ComplexClifford n) *
          T (∂_{stdBasisVec n j} (∂_{stdBasisVec n j} φ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ k : Fin n,
          (cliffordGen n j * cliffordGen n k) * T (∂_{stdBasisVec n k} (∂_{stdBasisVec n j} φ)) +
            (cliffordGen n k * cliffordGen n j) * T (∂_{stdBasisVec n k} (∂_{stdBasisVec n j} φ)) =
            if j = k then (-2 : ComplexClifford n) *
              T (∂_{stdBasisVec n j} (∂_{stdBasisVec n j} φ)) else 0 := fun k ↦ by
        rw [← add_mul, cliffordGen_mul_add_swap]; split_ifs with hjk; · subst hjk; simp
        · simp
      simp_rw [hinner]; simp
    rw [hsum, neg_apply, TemperedDistribution.laplacian_apply_apply,
      SchwartzMap.laplacian_eq_sum (euclideanOrthonormalBasis n) φ, map_sum, smul_neg,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [euclideanOrthonormalBasis_apply, Algebra.smul_def, map_ofNat, neg_mul]
  exact smul_right_injective (ComplexClifford n) (two_ne_zero' ℂ) hdouble

theorem diracDist_iterate_even (n m : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    (diracDist n)^[2 * m] T =
      (-laplacianCLM ℂ (EuclideanSpace ℝ (Fin n))
        𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n))^[m] T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, show m + 1 = 1 + m by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, ih]
    simp [Function.iterate_succ_apply']

theorem diracDist_iterate_odd (n m : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    (diracDist n)^[2 * m + 1] T =
      (-laplacianCLM ℂ (EuclideanSpace ℝ (Fin n))
        𝓢'(EuclideanSpace ℝ (Fin n), ComplexClifford n))^[m] (diracDist n T) := by
  rw [Function.iterate_add_apply, Function.iterate_one, diracDist_iterate_even]

/-- The paper's Fourier transform $(\mathcal{F}\varphi)(\xi) = \int_{\mathbb{R}^n}
e^{-i\langle x, \xi \rangle} \varphi(x)\,dx$. -/
noncomputable def paperFourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) : E :=
  ∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • φ x

theorem paperFourier_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → E) :
    paperFourier φ = fun ξ ↦ ∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • φ x := by rfl

@[simp] theorem paperFourier_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier φ ξ = ∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • φ x := by rfl

/-- The paper's inverse Fourier transform $(\mathcal{F}^{-1}\psi)(x) = (2\pi)^{-n}
\int_{\mathbb{R}^n} e^{i\langle x, \xi \rangle} \psi(\xi)\,d\xi$. -/
noncomputable def paperFourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) : E :=
  ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • ψ ξ

theorem paperFourierInv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → E) :
    paperFourierInv ψ = fun x ↦
      ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • ψ ξ := by rfl

@[simp] theorem paperFourierInv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    paperFourierInv ψ x =
      ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • ψ ξ := by rfl

private theorem integral_smul_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → E) :
    (∫ η : EuclideanSpace ℝ (Fin n), g ((2 * Real.pi) • η)) =
      ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ : EuclideanSpace ℝ (Fin n), g ξ := by
  have hr : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smul (Units.mk0 (2 * Real.pi) hr)).toMeasurableEquiv
  have he : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ((2 * Real.pi) • ·) := rfl
  have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℤ))) • volume := by
    rw [he, Measure.map_addHaar_smul volume hr, finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg Real.two_pi_pos.le n)), zpow_neg, zpow_natCast]
  calc
    (∫ η : EuclideanSpace ℝ (Fin n), g ((2 * Real.pi) • η)) =
        ∫ ξ : EuclideanSpace ℝ (Fin n), g ξ ∂(Measure.map e volume) :=
      (MeasureTheory.integral_map_equiv e g).symm
    _ = ((2 * Real.pi) ^ (-(n : ℤ))) • ∫ ξ : EuclideanSpace ℝ (Fin n), g ξ := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (zpow_nonneg Real.two_pi_pos.le _)]

/-- Bridge between `paperFourier` and Mathlib's unitary-frequency Fourier transform `𝓕`:
$(\mathcal{F}\varphi)(\xi) = (\widehat{\varphi})((2\pi)^{-1}\xi)$. -/
theorem paperFourier_eq_fourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier φ ξ = 𝓕 φ ((2 * Real.pi)⁻¹ • ξ) := by
  rw [paperFourier_apply, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; congr 2; rw [real_inner_smul_right]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

theorem fourier_eq_paperFourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → E) (η : EuclideanSpace ℝ (Fin n)) :
    𝓕 φ η = paperFourier φ ((2 * Real.pi) • η) := by
  rw [paperFourier_eq_fourier, inv_smul_smul₀ Real.two_pi_pos.ne']

/-- Bridge between `paperFourierInv` and Mathlib's inverse Fourier transform `𝓕⁻`. -/
theorem paperFourierInv_eq_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    paperFourierInv ψ x = 𝓕⁻ (fun η ↦ ψ ((2 * Real.pi) • η)) x := by
  rw [Real.fourierInv_eq']
  have hcongr : (fun v : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (↑(2 * Real.pi * ⟪v, x⟫_ℝ) * Complex.I) • ψ ((2 * Real.pi) • v)) =
      fun v ↦ (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • ψ ξ) ((2 * Real.pi) • v) := by
    ext v; dsimp only; congr 2; rw [real_inner_comm, real_inner_smul_right]; push_cast; ring
  rw [hcongr, integral_smul_two_pi (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • ψ ξ),
    paperFourierInv_apply]

/-- $L^1 \to L^\infty$ mapping bound $\|\mathcal{F}\varphi(\xi)\| \le \int_{\mathbb{R}^n}
\|\varphi(x)\|\,dx$. -/
theorem norm_paperFourier_le_integral_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖paperFourier φ ξ‖ ≤ ∫ x, ‖φ x‖ := by
  rw [paperFourier_eq_fourier]; exact Real.norm_fourier_le_integral_norm φ _

private theorem integrable_comp_smul_iff {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {c : ℝ} (hc : c ≠ 0) (g : EuclideanSpace ℝ (Fin n) → E) :
    Integrable (fun η ↦ g (c • η)) ↔ Integrable g := by
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 c hc)
  have hcomp : (fun η ↦ g (c • η)) = g ∘ h := rfl
  have hh : (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = (c • ·) := rfl
  rw [hcomp, ← h.measurableEmbedding.integrable_map_iff, hh, Measure.map_addHaar_smul volume hc]
  have hpos : ENNReal.ofReal |(c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| ≠ 0 := by
    simp [hc]
  exact integrable_smul_measure hpos ENNReal.ofReal_ne_top

/-- Fourier inversion $\mathcal{F}^{-1}(\mathcal{F}\varphi) = \varphi$ for continuous integrable
functions with integrable Fourier transform. -/
theorem paperFourierInv_paperFourier_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → E}
    (hcont : Continuous φ) (hφ : Integrable φ) (hFφ : Integrable (paperFourier φ)) :
    paperFourierInv (paperFourier φ) = φ := by
  have h1 : 𝓕 φ = fun η ↦ paperFourier φ ((2 * Real.pi) • η) := funext (fourier_eq_paperFourier φ)
  have h𝓕 : Integrable (𝓕 φ) :=
    h1 ▸ (integrable_comp_smul_iff Real.two_pi_pos.ne' (paperFourier φ)).mpr hFφ
  ext x; rw [paperFourierInv_eq_fourierInv, ← h1, hcont.fourierInv_fourier_eq hφ h𝓕]

/-- Inverse Fourier inversion $\mathcal{F}(\mathcal{F}^{-1}\psi) = \psi$ for continuous integrable
functions with integrable inverse Fourier transform. -/
theorem paperFourier_paperFourierInv_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → E}
    (hcont : Continuous ψ) (hψ : Integrable ψ) (hFψ : Integrable (paperFourierInv ψ)) :
    paperFourier (paperFourierInv ψ) = ψ := by
  let g : EuclideanSpace ℝ (Fin n) → E := fun η ↦ ψ ((2 * Real.pi) • η)
  have hg_cont : Continuous g := hcont.comp (continuous_id.const_smul (2 * Real.pi))
  have hg_int : Integrable g := (integrable_comp_smul_iff Real.two_pi_pos.ne' ψ).mpr hψ
  have h𝓕inv_eq : paperFourierInv ψ = 𝓕⁻ g := funext (paperFourierInv_eq_fourierInv ψ)
  have h𝓕g_int : Integrable (𝓕 g) := by
    have hneg : 𝓕 g = fun x ↦ paperFourierInv ψ (-x) := by
      ext x; rw [h𝓕inv_eq, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hneg]
    let eneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))
    exact (eneg.measurePreserving.integrable_comp_emb
      eneg.toHomeomorph.measurableEmbedding).mpr hFψ
  ext ξ; rw [paperFourier_eq_fourier, h𝓕inv_eq, hg_cont.fourier_fourierInv_eq hg_int h𝓕g_int]
  dsimp only [g]; rw [smul_inv_smul₀ Real.two_pi_pos.ne']

/-- Scalar-multiplication continuous linear equivalence $x \mapsto c x$ on $\mathbb{R}^n$ for
$c \neq 0$. -/
noncomputable def euclideanScaleCLE (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (DistribMulAction.toLinearEquiv ℝ (EuclideanSpace ℝ (Fin n))
    (Units.mk0 c hc)).toContinuousLinearEquiv

/-- The paper's Fourier transform $\mathcal{F}$ as a continuous $\mathbb{C}$-linear operator on
$\mathcal{S}(\mathbb{R}^n; E)$. -/
noncomputable def paperFourierSchwartz (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), E) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), E) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (euclideanScaleCLE n (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')) ∘L
    SchwartzMap.fourierTransformCLM ℂ

theorem paperFourierSchwartz_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    paperFourierSchwartz E n = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (euclideanScaleCLE n (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')) ∘L
      SchwartzMap.fourierTransformCLM ℂ := by rfl

@[simp] theorem coe_paperFourierSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), E)) :
    (paperFourierSchwartz E n φ : EuclideanSpace ℝ (Fin n) → E) = paperFourier φ := by
  ext ξ
  rw [paperFourierSchwartz_def, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourier_coe, paperFourier_eq_fourier]; rfl

/-- The paper's inverse Fourier transform $\mathcal{F}^{-1}$ as a continuous $\mathbb{C}$-linear
operator on $\mathcal{S}(\mathbb{R}^n; E)$. -/
noncomputable def paperFourierInvSchwartz (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), E) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), E) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv ∘L
    SchwartzMap.fourierTransformCLM ℂ ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (euclideanScaleCLE n (2 * Real.pi) Real.two_pi_pos.ne')

theorem paperFourierInvSchwartz_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    paperFourierInvSchwartz E n = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv ∘L
      SchwartzMap.fourierTransformCLM ℂ ∘L
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (euclideanScaleCLE n (2 * Real.pi) Real.two_pi_pos.ne') := by rfl

@[simp] theorem coe_paperFourierInvSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), E)) :
    (paperFourierInvSchwartz E n ψ : EuclideanSpace ℝ (Fin n) → E) = paperFourierInv ψ := by
  ext x
  rw [paperFourierInvSchwartz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourier_coe, paperFourierInv_eq_fourierInv, Real.fourierInv_eq_fourier_neg]; rfl

@[simp] theorem paperFourierInvSchwartz_paperFourierSchwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), E)) :
    paperFourierInvSchwartz E n (paperFourierSchwartz E n φ) = φ := by
  ext x
  have h1 : paperFourier (φ : EuclideanSpace ℝ (Fin n) → E) = paperFourierSchwartz E n φ :=
    (coe_paperFourierSchwartz φ).symm
  rw [coe_paperFourierInvSchwartz, coe_paperFourierSchwartz,
    paperFourierInv_paperFourier_eq φ.continuous φ.integrable
      (h1 ▸ (paperFourierSchwartz E n φ).integrable)]

@[simp] theorem paperFourierSchwartz_paperFourierInvSchwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), E)) :
    paperFourierSchwartz E n (paperFourierInvSchwartz E n ψ) = ψ := by
  ext ξ
  have h1 : paperFourierInv (ψ : EuclideanSpace ℝ (Fin n) → E) = paperFourierInvSchwartz E n ψ :=
    (coe_paperFourierInvSchwartz ψ).symm
  rw [coe_paperFourierSchwartz, coe_paperFourierInvSchwartz,
    paperFourier_paperFourierInv_eq ψ.continuous ψ.integrable
      (h1 ▸ (paperFourierInvSchwartz E n ψ).integrable)]

@[simp] theorem paperFourierInv_paperFourier_schwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), E)) :
    paperFourierInv (paperFourier (φ : EuclideanSpace ℝ (Fin n) → E)) = φ := by
  rw [← coe_paperFourierSchwartz, ← coe_paperFourierInvSchwartz,
    paperFourierInvSchwartz_paperFourierSchwartz]

@[simp] theorem paperFourier_paperFourierInv_schwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), E)) :
    paperFourier (paperFourierInv (ψ : EuclideanSpace ℝ (Fin n) → E)) = ψ := by
  rw [← coe_paperFourierInvSchwartz, ← coe_paperFourierSchwartz,
    paperFourierSchwartz_paperFourierInvSchwartz]

/-- Plancherel identity on $\mathcal{S}(\mathbb{R}^n; H)$ for the paper's Fourier transform:
$(2\pi)^{-n} \int_{\mathbb{R}^n} \langle \mathcal{F}\Psi(\xi), \mathcal{F}\Phi(\xi) \rangle\,d\xi =
\int_{\mathbb{R}^n} \langle \Psi(x), \Phi(x) \rangle\,dx$. -/
theorem plancherel_paperFourier_schwartz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    (((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) * ∫ ξ, ⟪paperFourier Ψ ξ, paperFourier Φ ξ⟫_ℂ =
      ∫ x, ⟪Ψ x, Φ x⟫_ℂ := by
  rw [← SchwartzMap.integral_inner_fourier_fourier Ψ Φ]
  have hcongr : (fun η : EuclideanSpace ℝ (Fin n) ↦ ⟪(𝓕 Ψ : 𝓢(EuclideanSpace ℝ (Fin n), H)) η,
      (𝓕 Φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) η⟫_ℂ) =
      fun η ↦ (fun ξ ↦ ⟪paperFourier Ψ ξ, paperFourier Φ ξ⟫_ℂ) ((2 * Real.pi) • η) := by
    ext η
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_eq_paperFourier,
      fourier_eq_paperFourier]
  rw [hcongr, integral_smul_two_pi (fun ξ ↦ ⟪paperFourier Ψ ξ, paperFourier Φ ξ⟫_ℂ),
    Complex.real_smul]

/-- Clifford-valued Plancherel identity on $\mathcal{S}(\mathbb{R}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{0,n})$:
$(2\pi)^{-n} \langle \mathcal{F}\Psi, \mathcal{F}\Phi \rangle_{L^2} =
\langle \Psi, \Phi \rangle_{L^2}$. -/
theorem cliffordL2Pairing_paperFourier_schwartz (n : ℕ)
    (Ψ Φ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    ((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) • cliffordL2Pairing n (paperFourier Ψ) (paperFourier Φ) =
      cliffordL2Pairing n Ψ Φ := by
  let mulL : ComplexClifford n →ₗ[ℂ] (ComplexClifford n →L[ℂ] ComplexClifford n) :=
    { toFun := mulLeftCLM n
      map_add' := fun a b ↦ by ext x; simp [add_mul]
      map_smul' := fun c a ↦ by ext x; simp }
  let M : ComplexClifford n →L⋆[ℂ] ComplexClifford n →L[ℂ] ComplexClifford n :=
    mulL.toContinuousLinearMap.comp (dagConjCLM n)
  have hsesq := SchwartzMap.integral_sesq_fourier_fourier Ψ Φ M
  have hM : ∀ a b : ComplexClifford n, M a b = dagConj n a * b := fun a b ↦ rfl
  simp_rw [hM] at hsesq
  simp only [cliffordL2Pairing_def]
  rw [← hsesq]
  have hcongr : (fun η : EuclideanSpace ℝ (Fin n) ↦
      dagConj n ((𝓕 Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) η) *
        (𝓕 Φ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) η) =
      fun η ↦ (fun ξ ↦ dagConj n (paperFourier Ψ ξ) * paperFourier Φ ξ) ((2 * Real.pi) • η) := by
    ext η
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_eq_paperFourier,
      fourier_eq_paperFourier]
  rw [hcongr, integral_smul_two_pi (fun ξ ↦ dagConj n (paperFourier Ψ ξ) * paperFourier Φ ξ)]

/-- Action of `paperFourier` on directional derivatives:
$\mathcal{F}(\partial_v \Psi)(\xi) = i\langle \xi, v \rangle \mathcal{F}\Psi(\xi)$. -/
theorem paperFourier_lineDerivOp_schwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), E)) (v ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (∂_{v} Ψ : 𝓢(EuclideanSpace ℝ (Fin n), E)) ξ =
      (Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) • paperFourier Ψ ξ := by
  rw [paperFourier_eq_fourier, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply]
  have hsmul : SchwartzMap.smulLeftCLM E (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, v⟫_ℝ)
      (𝓕 Ψ) ((2 * Real.pi)⁻¹ • ξ) =
      ⟪(2 * Real.pi)⁻¹ • ξ, v⟫_ℝ • (𝓕 Ψ : 𝓢(EuclideanSpace ℝ (Fin n), E))
        ((2 * Real.pi)⁻¹ • ξ) :=
    SchwartzMap.smulLeftCLM_apply_apply (((innerSL ℝ).flip v).hasTemperateGrowth) _ _
  rw [hsmul, SchwartzMap.fourier_coe, ← paperFourier_eq_fourier, ← Complex.coe_smul, smul_smul,
    real_inner_smul_left]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

private theorem integrable_exp_smul_schwartz (n : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • φ x) := by
  have hcont : Continuous (fun x ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • φ x) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).smul φ.continuous
  refine Integrable.mono' (φ.integrable (μ := volume)).norm hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Complex.norm_exp]
  have hre : (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul]

/-- Fourier symbol of the Dirac operator on $\mathcal{S}(\mathbb{R}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{0,n})$:
$(\mathcal{F}(\mathbf{D}\Psi))(\xi) = (i\xi)\,\mathcal{F}\Psi(\xi)$. -/
theorem paperFourier_diracSchwartz (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (diracSchwartz n Ψ) ξ =
      (Complex.I • cliffordVec n ξ) * paperFourier Ψ ξ := by
  rw [diracSchwartz_eq_sum, paperFourier_apply]
  have hfun : (fun x ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
      (∑ j : Fin n,
        (∂_{stdBasisVec n j} Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)).postcompCLM
          (𝕜 := ℂ) (mulLeftCLM n (cliffordGen n j))) x) =
      fun x ↦ ∑ j : Fin n,
        ((∂_{stdBasisVec n j} Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)).postcompCLM
          (𝕜 := ℂ) (mulLeftCLM n (cliffordGen n j)) |> fun φ ↦
            Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • φ x) := by
    ext x; simp [Finset.smul_sum]
  rw [hfun, integral_finsetSum Finset.univ
    (fun j _ ↦ integrable_exp_smul_schwartz n _ ξ)]
  have hpull : ∀ j : Fin n,
      (∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) •
        ((∂_{stdBasisVec n j} Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)).postcompCLM
          (𝕜 := ℂ) (mulLeftCLM n (cliffordGen n j))) x) =
      cliffordGen n j * paperFourier (∂_{stdBasisVec n j} Ψ :
        𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) ξ := fun j ↦ by
    rw [paperFourier_apply, ← mulLeftCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _
        (integrable_exp_smul_schwartz n (∂_{stdBasisVec n j} Ψ) ξ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
  simp_rw [hpull, paperFourier_lineDerivOp_schwartz]
  rw [cliffordVec_eq_sum_complex, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪ξ, stdBasisVec n j⟫_ℝ = ξ j := by
    rw [stdBasisVec_def, EuclideanSpace.inner_single_right]; simp
  rw [hinner, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul]

/-- Extension of the paper's Fourier transform $\mathcal{F}$ to tempered distributions
$\mathcal{S}'(\mathbb{R}^n; E)$ via $(\mathcal{F}T)(\varphi) = T(\mathcal{F}\varphi)$. -/
noncomputable def paperFourierDist (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin n), E) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), E) :=
  PointwiseConvergenceCLM.precomp E (paperFourierSchwartz ℂ n)

theorem paperFourierDist_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    paperFourierDist E n = PointwiseConvergenceCLM.precomp E (paperFourierSchwartz ℂ n) := by rfl

@[simp] theorem paperFourierDist_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), E)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    paperFourierDist E n T φ = T (paperFourierSchwartz ℂ n φ) := by
  rw [paperFourierDist_def]; rfl

/-- Extension of the paper's inverse Fourier transform $\mathcal{F}^{-1}$ to tempered
distributions $\mathcal{S}'(\mathbb{R}^n; E)$ via
$(\mathcal{F}^{-1}T)(\varphi) = T(\mathcal{F}^{-1}\varphi)$. -/
noncomputable def paperFourierInvDist (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) : 𝓢'(EuclideanSpace ℝ (Fin n), E) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), E) :=
  PointwiseConvergenceCLM.precomp E (paperFourierInvSchwartz ℂ n)

theorem paperFourierInvDist_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    paperFourierInvDist E n = PointwiseConvergenceCLM.precomp E (paperFourierInvSchwartz ℂ n) := by
  rfl

@[simp] theorem paperFourierInvDist_apply_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), E))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    paperFourierInvDist E n T φ = T (paperFourierInvSchwartz ℂ n φ) := by
  rw [paperFourierInvDist_def]; rfl

@[simp] theorem paperFourierInvDist_paperFourierDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), E)) :
    paperFourierInvDist E n (paperFourierDist E n T) = T := by ext φ; simp

@[simp] theorem paperFourierDist_paperFourierInvDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), E)) :
    paperFourierDist E n (paperFourierInvDist E n T) = T := by ext φ; simp

end Papers.arxiv_2104_01500
