module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald S. Passman, "On the counterexamples
   to the unit conjecture for group rings", arXiv:2108.06570, https://arxiv.org/abs/2108.06570.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2108_06570.PromislowGroup
public import Papers.arxiv_2108_06570.SubgroupMatrixEmbedding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The $4 \times 4$ Laurent Matrix Representation and Murray's Unit Matrices

This module constructs the canonical faithful $4 \times 4$ trivariate Laurent matrix representation
of the group ring $R[\mathfrak{G}]$ of the Promislow group $\mathfrak{G}$ with respect to the
right-coset transversal $(1, a, b, c = a b)$ of the normal free abelian subgroup
$\mathfrak{H} = \langle x, y, z \rangle$, computes the explicit $4 \times 4$ matrices and unit
determinants of the group generators and elements of $\mathfrak{G}$, and defines Murray's primary
$(d, t, w)$ and generalized $(d, n, t, w)$ matrix families together with their explicit inverse
matrices over $\mathbb{F}_d[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$, proved under standard Lean axioms.

1. **Canonical $4 \times 4$ Laurent matrix embedding of $R[\mathfrak{G}]$**: instantiation of
   `IsRightCosetTransversal` for `promislowCosetRep`, the ring and $R$-algebra isomorphisms
   `abelianLaurentRingEquiv` and `abelianLaurentAlgEquiv` identifying $R[\mathfrak{H}]$ with
   `Laurent3 R`, and the injective inverse-closed $4 \times 4$ matrix embeddings
   `promislowMatrixRingHom` and `promislowMatrixAlgHom`.
2. **Explicit $4 \times 4$ generator matrices and unit determinants**: the matrices `matA`, `matB`,
   `matC`, `matAbelian`, `matX`, `matXInv`, `matY`, `matYInv`, `matZ`, `matZInv`, and `matZPow`,
   bridge theorems identifying them as images of the generators of $\mathfrak{G}$ under
   `promislowMatrixRingHom`, multiplication and coset-commutation identities ($A B = C$,
   $A^2 = X$, $B^2 = Y$, $C^2 = Z$), and the determinant theorems $\det A = \det B = \det C = 1$
   and `det_promislowMatrixRingHom_single` showing that every element of $\mathfrak{G}$ maps to a
   matrix of determinant $1$.
3. **Murray's matrix families and explicit inverse matrices**: the primary characteristic-$d$
   Laurent matrices `matH`, `matP`, `matQ`, `matR`, `matS`, `matU`, triviality of `matH` at $d = 2$
   (`matH_two`) versus non-scalarity for prime $d > 2$ (`matH_not_mem_range_scalar_of_two_lt`), the
   generalized $(d, n, t, w)$ family `matHGen`, `matPGen`, `matQGen`, `matRGen`, `matSGen`,
   `matUGen`, the explicit inverse matrices `matPInvGen`, `matQInvGen`, `matRInvGen`, `matSInvGen`,
   `matUInvGen` and `matPInv`, `matQInv`, `matRInv`, `matSInv`, `matUInv`, their $n = 1$
   specializations, and specialization evaluations under `evalZOneAlgHom` and `evalXYNegOneAlgHom`.

## Main declarations

- `Papers.arxiv_2108_06570.isRightCosetTransversal_promislowCosetRep`,
  `Papers.arxiv_2108_06570.abelianLaurentRingEquiv`,
  `Papers.arxiv_2108_06570.abelianLaurentAlgEquiv`,
  `Papers.arxiv_2108_06570.promislowMatrixRingHom`,
  `Papers.arxiv_2108_06570.promislowMatrixAlgHom`,
  `Papers.arxiv_2108_06570.promislowMatrixRingHom_injective`,
  `Papers.arxiv_2108_06570.isUnit_promislowMatrixRingHom_iff`: faithful $4 \times 4$ Laurent
  matrix embedding of $R[\mathfrak{G}]$.
- `Papers.arxiv_2108_06570.matA`, `Papers.arxiv_2108_06570.matB`,
  `Papers.arxiv_2108_06570.matC`, `Papers.arxiv_2108_06570.matAbelian`,
  `Papers.arxiv_2108_06570.matX`, `Papers.arxiv_2108_06570.matY`,
  `Papers.arxiv_2108_06570.matZ`, `Papers.arxiv_2108_06570.matZPow`: explicit $4 \times 4$
  generator and diagonal Laurent matrices.
- `Papers.arxiv_2108_06570.promislowMatrixRingHom_single_abelianElem`,
  `Papers.arxiv_2108_06570.promislowMatrixRingHom_single_genA`,
  `Papers.arxiv_2108_06570.promislowMatrixRingHom_single_genB`,
  `Papers.arxiv_2108_06570.promislowMatrixRingHom_single_genC`,
  `Papers.arxiv_2108_06570.det_matA`, `Papers.arxiv_2108_06570.det_matB`,
  `Papers.arxiv_2108_06570.det_matC`,
  `Papers.arxiv_2108_06570.det_promislowMatrixRingHom_single`: bridge theorems and unit
  determinants for all elements of $\mathfrak{G}$.
- `Papers.arxiv_2108_06570.matH`, `Papers.arxiv_2108_06570.matP`,
  `Papers.arxiv_2108_06570.matQ`, `Papers.arxiv_2108_06570.matR`,
  `Papers.arxiv_2108_06570.matS`, `Papers.arxiv_2108_06570.matU`,
  `Papers.arxiv_2108_06570.matH_two`,
  `Papers.arxiv_2108_06570.matH_not_mem_range_scalar_of_two_lt`,
  `Papers.arxiv_2108_06570.matHGen`, `Papers.arxiv_2108_06570.matUGen`,
  `Papers.arxiv_2108_06570.matUInvGen`, `Papers.arxiv_2108_06570.matUInv`: Murray's primary and
  generalized Laurent matrix families and their explicit inverse matrices.

## Source correspondence

All references are to D. S. Passman, *On the Counterexamples to the Unit Conjecture for Group
Rings*, `arXiv:2108.06570v2` (`main.tex`):
- Lines 68–79: `isRightCosetTransversal_promislowCosetRep`, `abelianLaurentRingEquiv`,
  `abelianLaurentAlgEquiv`, `promislowMatrixRingHom`, `promislowMatrixAlgHom`, and their
  injectivity and inverse-closedness.
- Lines 80–88 and 111–112: `matA`, `matB`, `matC`, `matAbelian`, `matX`, `matY`, `matZ`, `matZPow`,
  `matA_mul_matB`, `matA_sq`, `matB_sq`, `matC_sq`, `det_matA`, `det_matB`, `det_matC`, and
  `det_promislowMatrixRingHom_single`.
- Lines 89–102 and 195–201: `matH`, `matP`, `matQ`, `matR`, `matS`, `matU`,
  `matU_eq_mul_matA_matB`, `matH_two`, `matH_not_mem_range_scalar_of_two_lt`, `matHGen`,
  `matPGen`, `matQGen`, `matRGen`, `matSGen`, `matUGen`, `matPInvGen`, `matQInvGen`, `matRInvGen`,
  `matSInvGen`, `matUInvGen`, and `matUInv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06570

/-! ### 1. Canonical $4 \times 4$ Laurent Matrix Embedding of $R[\mathfrak{G}]$ -/

section MatrixEmbedding

/-- The canonical four-element family `(1, a, b, c = a b)` is a right-coset transversal of the
normal free abelian subgroup $\mathfrak{H} = \langle x, y, z \rangle$ in $\mathfrak{G}$. -/
theorem isRightCosetTransversal_promislowCosetRep :
    IsRightCosetTransversal abelianSubgroup promislowCosetRep := by
  rw [isRightCosetTransversal_def]
  exact promislowCosetRep_mul_bijective

/-- Inverse evaluation of `abelianSubgroupEquiv` on a subtype element `⟨x^i y^j z^k, h⟩`. -/
@[simp, grind =]
theorem abelianSubgroupEquiv_symm_mk (i j k : ℤ)
    (h : abelianElem i j k ∈ abelianSubgroup) :
    abelianSubgroupEquiv.symm ⟨abelianElem i j k, h⟩ = Multiplicative.ofAdd (i, j, k) := by
  apply abelianSubgroupEquiv.injective
  ext
  simp

/-- Canonical ring isomorphism $R[\mathfrak{H}] \simeq_{+\ast} R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$
identifying $x^i y^j z^k \in \mathfrak{H}$ with the Laurent monomial $x^i y^j z^k$. -/
noncomputable def abelianLaurentRingEquiv (R : Type*) [Semiring R] :
    MonoidAlgebra R abelianSubgroup ≃+* Laurent3 R :=
  laurent3RingEquiv R abelianSubgroupEquiv.symm

theorem abelianLaurentRingEquiv_def (R : Type*) [Semiring R] :
    abelianLaurentRingEquiv R = laurent3RingEquiv R abelianSubgroupEquiv.symm := by
  rfl

/-- Evaluation of `abelianLaurentRingEquiv` on an arbitrary monomial `single ⟨x^i y^j z^k, h⟩ r`. -/
theorem abelianLaurentRingEquiv_single_abelianElem_coeff (R : Type*) [Semiring R] (i j k : ℤ)
    (h : abelianElem i j k ∈ abelianSubgroup) (r : R) :
    abelianLaurentRingEquiv R (MonoidAlgebra.single ⟨abelianElem i j k, h⟩ r) =
      AddMonoidAlgebra.single (i, j, k) r := by
  simp [abelianLaurentRingEquiv]

/-- `abelianLaurentRingEquiv` maps the basis element `x^i y^j z^k` of $\mathfrak{H}$ to the monic
Laurent monomial `laurentMonomial R i j k`. -/
@[simp, grind =]
theorem abelianLaurentRingEquiv_single_abelianElem (R : Type*) [Semiring R] (i j k : ℤ)
    (h : abelianElem i j k ∈ abelianSubgroup) :
    abelianLaurentRingEquiv R (MonoidAlgebra.single ⟨abelianElem i j k, h⟩ 1) =
      laurentMonomial R i j k := by
  rw [laurentMonomial_def]
  simp [abelianLaurentRingEquiv]

/-- Canonical $R$-algebra isomorphism
$R[\mathfrak{H}] \simeq_{\mathrm{Alg}} R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$ over a commutative
semiring $R$. -/
noncomputable def abelianLaurentAlgEquiv (R : Type*) [CommSemiring R] :
    MonoidAlgebra R abelianSubgroup ≃ₐ[R] Laurent3 R :=
  { abelianLaurentRingEquiv R with
    commutes' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        MonoidAlgebra.one_def, AddMonoidAlgebra.one_def]
      simp [abelianLaurentRingEquiv] }

@[simp]
theorem coe_abelianLaurentAlgEquiv (R : Type*) [CommSemiring R] :
    ⇑(abelianLaurentAlgEquiv R) = ⇑(abelianLaurentRingEquiv R) := by
  rfl

/-- `abelianLaurentAlgEquiv` maps `x^i y^j z^k` to `laurentMonomial R i j k`. -/
theorem abelianLaurentAlgEquiv_single_abelianElem (R : Type*) [CommSemiring R] (i j k : ℤ)
    (h : abelianElem i j k ∈ abelianSubgroup) :
    abelianLaurentAlgEquiv R (MonoidAlgebra.single ⟨abelianElem i j k, h⟩ 1) =
      laurentMonomial R i j k := by
  simp

/-- Canonical injective covariant $4 \times 4$ Laurent matrix representation
$R[\mathfrak{G}] \to^{+\ast} \mathrm{M}_4(R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}])$ with respect to the
right-coset transversal `(1, a, b, c = a b)` of $\mathfrak{H}$ in $\mathfrak{G}$. -/
noncomputable def promislowMatrixRingHom (R : Type*) [Semiring R] :
    MonoidAlgebra R PromislowGroup →+* Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  (abelianLaurentRingEquiv R).toRingHom.mapMatrix.comp
    (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep)

theorem promislowMatrixRingHom_def (R : Type*) [Semiring R] :
    promislowMatrixRingHom R =
      (abelianLaurentRingEquiv R).toRingHom.mapMatrix.comp
        (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep) := by
  rfl

/-- Injectivity of the $4 \times 4$ Laurent matrix representation `promislowMatrixRingHom R` over
every semiring $R$. -/
theorem promislowMatrixRingHom_injective (R : Type*) [Semiring R] :
    Function.Injective (promislowMatrixRingHom R) :=
  (RingEquiv.mapMatrix (abelianLaurentRingEquiv R)).injective.comp
    (subgroupMatrixRingHom_injective isRightCosetTransversal_promislowCosetRep)

/-- Inverse-closedness of `promislowMatrixRingHom`: an element of $R[\mathfrak{G}]$ is a unit if
and only if its $4 \times 4$ Laurent matrix is invertible. -/
@[simp]
theorem isUnit_promislowMatrixRingHom_iff (R : Type*) [Semiring R]
    (x : MonoidAlgebra R PromislowGroup) :
    IsUnit (promislowMatrixRingHom R x) ↔ IsUnit x := by
  let E : Matrix (Fin 4) (Fin 4) (MonoidAlgebra R abelianSubgroup) ≃+*
      Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
    RingEquiv.mapMatrix (abelianLaurentRingEquiv R)
  change IsUnit (E (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep x)) ↔ IsUnit x
  refine ⟨fun h ↦ ?_, fun h ↦
    ((isUnit_subgroupMatrixRingHom_iff isRightCosetTransversal_promislowCosetRep x).mpr h).map E⟩
  have h' : IsUnit (E.symm
      (E (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep x))) :=
    h.map E.symm
  rw [RingEquiv.symm_apply_apply] at h'
  exact (isUnit_subgroupMatrixRingHom_iff isRightCosetTransversal_promislowCosetRep x).mp h'

/-- $R$-algebra enhancement of `promislowMatrixRingHom` over any commutative base semiring $R$. -/
noncomputable def promislowMatrixAlgHom (R : Type*) [CommSemiring R] :
    MonoidAlgebra R PromislowGroup →ₐ[R] Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  { promislowMatrixRingHom R with
    commutes' := fun r ↦ by
      change (abelianLaurentRingEquiv R).toRingHom.mapMatrix
        (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep
          (algebraMap R (MonoidAlgebra R PromislowGroup) r)) =
        algebraMap R (Matrix (Fin 4) (Fin 4) (Laurent3 R)) r
      rw [← coe_subgroupMatrixAlgHom, AlgHom.commutes]
      change (abelianLaurentAlgEquiv R).toAlgHom.mapMatrix
        (algebraMap R (Matrix (Fin 4) (Fin 4) (MonoidAlgebra R abelianSubgroup)) r) = _
      exact AlgHom.commutes _ r }

@[simp]
theorem coe_promislowMatrixAlgHom (R : Type*) [CommSemiring R] :
    ⇑(promislowMatrixAlgHom R) = ⇑(promislowMatrixRingHom R) := by
  rfl

theorem toRingHom_promislowMatrixAlgHom (R : Type*) [CommSemiring R] :
    (promislowMatrixAlgHom R).toRingHom = promislowMatrixRingHom R := by
  rfl

/-- Injectivity of `promislowMatrixAlgHom` over every commutative semiring $R$. -/
theorem promislowMatrixAlgHom_injective (R : Type*) [CommSemiring R] :
    Function.Injective (promislowMatrixAlgHom R) :=
  promislowMatrixRingHom_injective R

/-- Inverse-closedness of `promislowMatrixAlgHom` over every commutative semiring $R$. -/
theorem isUnit_promislowMatrixAlgHom_iff (R : Type*) [CommSemiring R]
    (x : MonoidAlgebra R PromislowGroup) :
    IsUnit (promislowMatrixAlgHom R x) ↔ IsUnit x :=
  isUnit_promislowMatrixRingHom_iff R x

end MatrixEmbedding

/-! ### 2. Explicit $4 \times 4$ Generator Matrices, Identities, and Unit Determinants -/

section GeneratorMatrices

/-- The $4 \times 4$ Laurent matrix $A$ representing right multiplication by the generator
$a \in \mathfrak{G}$ in the right-coset basis $(1, a, b, c)$. -/
noncomputable def matA (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.of
    ![![0, 1, 0, 0],
      ![laurentX R, 0, 0, 0],
      ![0, 0, 0, laurentMonomial R (-1) 1 (-1)],
      ![0, 0, laurentMonomial R 0 (-1) 1, 0]]

theorem matA_def (R : Type*) [Semiring R] :
    matA R =
      Matrix.of
        ![![0, 1, 0, 0],
          ![laurentX R, 0, 0, 0],
          ![0, 0, 0, laurentMonomial R (-1) 1 (-1)],
          ![0, 0, laurentMonomial R 0 (-1) 1, 0]] := by
  rfl

/-- The $4 \times 4$ Laurent matrix $B$ representing right multiplication by the generator
$b \in \mathfrak{G}$ in the right-coset basis $(1, a, b, c)$. -/
noncomputable def matB (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.of
    ![![0, 0, 1, 0],
      ![0, 0, 0, 1],
      ![laurentY R, 0, 0, 0],
      ![0, laurentYInv R, 0, 0]]

theorem matB_def (R : Type*) [Semiring R] :
    matB R =
      Matrix.of
        ![![0, 0, 1, 0],
          ![0, 0, 0, 1],
          ![laurentY R, 0, 0, 0],
          ![0, laurentYInv R, 0, 0]] := by
  rfl

/-- The $4 \times 4$ Laurent matrix $C = A B$ representing right multiplication by $c = a b \in
\mathfrak{G}$ in the right-coset basis $(1, a, b, c)$. -/
noncomputable def matC (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.of
    ![![0, 0, 0, 1],
      ![0, 0, laurentX R, 0],
      ![0, laurentMonomial R (-1) 0 (-1), 0, 0],
      ![laurentZ R, 0, 0, 0]]

theorem matC_def (R : Type*) [Semiring R] :
    matC R =
      Matrix.of
        ![![0, 0, 0, 1],
          ![0, 0, laurentX R, 0],
          ![0, laurentMonomial R (-1) 0 (-1), 0, 0],
          ![laurentZ R, 0, 0, 0]] := by
  rfl

/-- Diagonal $4 \times 4$ Laurent matrix representing right multiplication by the abelian subgroup
element $x^i y^j z^k \in \mathfrak{H}$:
$\mathrm{diag}(x^i y^j z^k,\, x^i y^{-j} z^{-k},\, x^{-i} y^j z^{-k},\, x^{-i} y^{-j} z^k)$. -/
noncomputable def matAbelian (R : Type*) [Semiring R] (i j k : ℤ) :
    Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal
    ![laurentMonomial R i j k,
      laurentMonomial R i (-j) (-k),
      laurentMonomial R (-i) j (-k),
      laurentMonomial R (-i) (-j) k]

theorem matAbelian_def (R : Type*) [Semiring R] (i j k : ℤ) :
    matAbelian R i j k =
      Matrix.diagonal
        ![laurentMonomial R i j k,
          laurentMonomial R i (-j) (-k),
          laurentMonomial R (-i) j (-k),
          laurentMonomial R (-i) (-j) k] := by
  rfl

/-- Diagonal matrix $X = \mathrm{diag}(x, x, x^{-1}, x^{-1})$ representing $x = a^2$. -/
noncomputable def matX (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal ![laurentX R, laurentX R, laurentXInv R, laurentXInv R]

theorem matX_def (R : Type*) [Semiring R] :
    matX R = Matrix.diagonal ![laurentX R, laurentX R, laurentXInv R, laurentXInv R] := by
  rfl

/-- Diagonal matrix $X^{-1} = \mathrm{diag}(x^{-1}, x^{-1}, x, x)$ representing
$x^{-1} = a^{-2}$. -/
noncomputable def matXInv (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal ![laurentXInv R, laurentXInv R, laurentX R, laurentX R]

theorem matXInv_def (R : Type*) [Semiring R] :
    matXInv R = Matrix.diagonal ![laurentXInv R, laurentXInv R, laurentX R, laurentX R] := by
  rfl

/-- Diagonal matrix $Y = \mathrm{diag}(y, y^{-1}, y, y^{-1})$ representing $y = b^2$. -/
noncomputable def matY (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal ![laurentY R, laurentYInv R, laurentY R, laurentYInv R]

theorem matY_def (R : Type*) [Semiring R] :
    matY R = Matrix.diagonal ![laurentY R, laurentYInv R, laurentY R, laurentYInv R] := by
  rfl

/-- Diagonal matrix $Y^{-1} = \mathrm{diag}(y^{-1}, y, y^{-1}, y)$ representing
$y^{-1} = b^{-2}$. -/
noncomputable def matYInv (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal ![laurentYInv R, laurentY R, laurentYInv R, laurentY R]

theorem matYInv_def (R : Type*) [Semiring R] :
    matYInv R = Matrix.diagonal ![laurentYInv R, laurentY R, laurentYInv R, laurentY R] := by
  rfl

/-- Diagonal matrix $Z = \mathrm{diag}(z, z^{-1}, z^{-1}, z)$ representing $z = c^2$. -/
noncomputable def matZ (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal ![laurentZ R, laurentZInv R, laurentZInv R, laurentZ R]

theorem matZ_def (R : Type*) [Semiring R] :
    matZ R = Matrix.diagonal ![laurentZ R, laurentZInv R, laurentZInv R, laurentZ R] := by
  rfl

/-- Diagonal matrix $Z^{-1} = \mathrm{diag}(z^{-1}, z, z, z^{-1})$ representing
$z^{-1} = c^{-2}$. -/
noncomputable def matZInv (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal ![laurentZInv R, laurentZ R, laurentZ R, laurentZInv R]

theorem matZInv_def (R : Type*) [Semiring R] :
    matZInv R = Matrix.diagonal ![laurentZInv R, laurentZ R, laurentZ R, laurentZInv R] := by
  rfl

/-- Diagonal matrix $Z^k = \mathrm{diag}(z^k, z^{-k}, z^{-k}, z^k)$ representing $z^k \in
\mathfrak{H}$ for $k \in \mathbb{Z}$. -/
noncomputable def matZPow (R : Type*) [Semiring R] (k : ℤ) :
    Matrix (Fin 4) (Fin 4) (Laurent3 R) :=
  Matrix.diagonal
    ![laurentMonomial R 0 0 k,
      laurentMonomial R 0 0 (-k),
      laurentMonomial R 0 0 (-k),
      laurentMonomial R 0 0 k]

theorem matZPow_def (R : Type*) [Semiring R] (k : ℤ) :
    matZPow R k =
      Matrix.diagonal
        ![laurentMonomial R 0 0 k,
          laurentMonomial R 0 0 (-k),
          laurentMonomial R 0 0 (-k),
          laurentMonomial R 0 0 k] := by
  rfl

@[simp]
theorem matAbelian_zero (R : Type*) [Semiring R] : matAbelian R 0 0 0 = 1 := by
  rw [matAbelian_def, ← Matrix.diagonal_one]
  congr 1
  ext m
  fin_cases m <;> simp

theorem matAbelian_one_zero_zero (R : Type*) [Semiring R] :
    matAbelian R 1 0 0 = matX R := by
  rw [matAbelian_def, matX_def]
  congr 1
  ext m
  fin_cases m <;> simp [laurentX_def, laurentXInv_def]

theorem matAbelian_neg_one_zero_zero (R : Type*) [Semiring R] :
    matAbelian R (-1) 0 0 = matXInv R := by
  rw [matAbelian_def, matXInv_def]
  congr 1
  ext m
  fin_cases m <;> simp [laurentX_def, laurentXInv_def]

theorem matAbelian_zero_one_zero (R : Type*) [Semiring R] :
    matAbelian R 0 1 0 = matY R := by
  rw [matAbelian_def, matY_def]
  congr 1
  ext m
  fin_cases m <;> simp [laurentY_def, laurentYInv_def]

theorem matAbelian_zero_neg_one_zero (R : Type*) [Semiring R] :
    matAbelian R 0 (-1) 0 = matYInv R := by
  rw [matAbelian_def, matYInv_def]
  congr 1
  ext m
  fin_cases m <;> simp [laurentY_def, laurentYInv_def]

theorem matAbelian_zero_zero_one (R : Type*) [Semiring R] :
    matAbelian R 0 0 1 = matZ R := by
  rw [matAbelian_def, matZ_def]
  congr 1
  ext m
  fin_cases m <;> simp [laurentZ_def, laurentZInv_def]

theorem matAbelian_zero_zero_neg_one (R : Type*) [Semiring R] :
    matAbelian R 0 0 (-1) = matZInv R := by
  rw [matAbelian_def, matZInv_def]
  congr 1
  ext m
  fin_cases m <;> simp [laurentZ_def, laurentZInv_def]

theorem matAbelian_zero_zero (R : Type*) [Semiring R] (k : ℤ) :
    matAbelian R 0 0 k = matZPow R k := by
  rfl

/-- Under `promislowMatrixRingHom`, every abelian subgroup monomial `x^i y^j z^k` maps to the
diagonal matrix `matAbelian R i j k`. -/
@[simp]
theorem promislowMatrixRingHom_single_abelianElem (R : Type*) [Semiring R] (i j k : ℤ) :
    promislowMatrixRingHom R (MonoidAlgebra.single (abelianElem i j k) 1) =
      matAbelian R i j k := by
  let φ : Fin 4 → abelianSubgroup :=
    ![⟨abelianElem i j k, abelianElem_mem_abelianSubgroup i j k⟩,
      ⟨abelianElem i (-j) (-k), abelianElem_mem_abelianSubgroup i (-j) (-k)⟩,
      ⟨abelianElem (-i) j (-k), abelianElem_mem_abelianSubgroup (-i) j (-k)⟩,
      ⟨abelianElem (-i) (-j) k, abelianElem_mem_abelianSubgroup (-i) (-j) k⟩]
  have hφ : ∀ m : Fin 4,
      promislowCosetRep m * abelianElem i j k = (φ m : PromislowGroup) * promislowCosetRep m := by
    intro m
    fin_cases m
    · simp [φ]
    · simpa [φ] using genA_mul_abelianElem i j k
    · simpa [φ] using genB_mul_abelianElem i j k
    · simpa [φ] using genC_mul_abelianElem i j k
  change (abelianLaurentRingEquiv R).toRingHom.mapMatrix
    (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep
      (MonoidAlgebra.single (abelianElem i j k) 1)) = matAbelian R i j k
  rw [subgroupMatrixRingHom_single_eq_diagonal isRightCosetTransversal_promislowCosetRep hφ 1]
  ext m n
  fin_cases m <;> fin_cases n <;> simp [φ, matAbelian]

/-- Under `promislowMatrixRingHom`, the generator `a` maps to `matA R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genA (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genA 1) = matA R := by
  let π : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  let φ : Fin 4 → abelianSubgroup :=
    ![⟨abelianElem 0 0 0, abelianElem_mem_abelianSubgroup 0 0 0⟩,
      ⟨abelianElem 1 0 0, abelianElem_mem_abelianSubgroup 1 0 0⟩,
      ⟨abelianElem (-1) 1 (-1), abelianElem_mem_abelianSubgroup (-1) 1 (-1)⟩,
      ⟨abelianElem 0 (-1) 1, abelianElem_mem_abelianSubgroup 0 (-1) 1⟩]
  have hφ : ∀ m : Fin 4,
      promislowCosetRep m * genA = (φ m : PromislowGroup) * promislowCosetRep (π m) := by
    intro m
    fin_cases m
    · simp [φ, π]
    · simp [φ, π, genA_mul_genA, abelianElem_one_zero_zero]
    · simpa [φ, π, abelianElem_def] using genB_mul_genA
    · simpa [φ, π, abelianElem_def] using genC_mul_genA
  change (abelianLaurentRingEquiv R).toRingHom.mapMatrix
    (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep
      (MonoidAlgebra.single genA 1)) = matA R
  refine Matrix.ext fun m n ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply,
    subgroupMatrixRingHom_single_of_rep_mul_eq isRightCosetTransversal_promislowCosetRep hφ 1 m n]
  fin_cases m <;> fin_cases n <;>
    simp [φ, π, matA, laurentX_def, -abelianElem_zero]

/-- Under `promislowMatrixRingHom`, the generator `b` maps to `matB R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genB (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genB 1) = matB R := by
  let π : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  let φ : Fin 4 → abelianSubgroup :=
    ![⟨abelianElem 0 0 0, abelianElem_mem_abelianSubgroup 0 0 0⟩,
      ⟨abelianElem 0 0 0, abelianElem_mem_abelianSubgroup 0 0 0⟩,
      ⟨abelianElem 0 1 0, abelianElem_mem_abelianSubgroup 0 1 0⟩,
      ⟨abelianElem 0 (-1) 0, abelianElem_mem_abelianSubgroup 0 (-1) 0⟩]
  have hφ : ∀ m : Fin 4,
      promislowCosetRep m * genB = (φ m : PromislowGroup) * promislowCosetRep (π m) := by
    intro m
    fin_cases m
    · simp [φ, π]
    · simp [φ, π, genA_mul_genB]
    · simp [φ, π, genB_mul_genB, abelianElem_zero_one_zero]
    · simpa [φ, π, abelianElem_def] using genC_mul_genB
  change (abelianLaurentRingEquiv R).toRingHom.mapMatrix
    (subgroupMatrixRingHom R isRightCosetTransversal_promislowCosetRep
      (MonoidAlgebra.single genB 1)) = matB R
  refine Matrix.ext fun m n ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply,
    subgroupMatrixRingHom_single_of_rep_mul_eq isRightCosetTransversal_promislowCosetRep hφ 1 m n]
  fin_cases m <;> fin_cases n <;>
    simp [φ, π, matB, laurentY_def, laurentYInv_def, -abelianElem_zero]

/-- Product identity $A B = C$ for the $4 \times 4$ Laurent generator matrices. -/
@[simp]
theorem matA_mul_matB (R : Type*) [Semiring R] : matA R * matB R = matC R := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp [matA, matB, matC, Matrix.mul_apply, Fin.sum_univ_four, laurentX_def, laurentY_def,
      laurentYInv_def, laurentZ_def]

/-- Under `promislowMatrixRingHom`, the coset representative $c = a b$ maps to `matC R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genC (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genC 1) = matC R := by
  have hc : MonoidAlgebra.single genC (1 : R) =
      MonoidAlgebra.single genA 1 * MonoidAlgebra.single genB 1 := by
    rw [MonoidAlgebra.single_mul_single, genA_mul_genB, one_mul]
  rw [hc, map_mul, promislowMatrixRingHom_single_genA, promislowMatrixRingHom_single_genB,
    matA_mul_matB]

/-- Under `promislowMatrixRingHom`, $x = a^2$ maps to `matX R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genX (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genX 1) = matX R := by
  rw [← abelianElem_one_zero_zero, promislowMatrixRingHom_single_abelianElem,
    matAbelian_one_zero_zero]

/-- Under `promislowMatrixRingHom`, $x^{-1}$ maps to `matXInv R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genX_inv (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genX⁻¹ 1) = matXInv R := by
  have hx : genX⁻¹ = abelianElem (-1) 0 0 := by
    rw [← abelianElem_one_zero_zero, abelianElem_inv]
    simp
  rw [hx, promislowMatrixRingHom_single_abelianElem, matAbelian_neg_one_zero_zero]

/-- Under `promislowMatrixRingHom`, $y = b^2$ maps to `matY R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genY (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genY 1) = matY R := by
  rw [← abelianElem_zero_one_zero, promislowMatrixRingHom_single_abelianElem,
    matAbelian_zero_one_zero]

/-- Under `promislowMatrixRingHom`, $y^{-1}$ maps to `matYInv R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genY_inv (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genY⁻¹ 1) = matYInv R := by
  have hy : genY⁻¹ = abelianElem 0 (-1) 0 := by
    rw [← abelianElem_zero_one_zero, abelianElem_inv]
    simp
  rw [hy, promislowMatrixRingHom_single_abelianElem, matAbelian_zero_neg_one_zero]

/-- Under `promislowMatrixRingHom`, $z = c^2$ maps to `matZ R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genZ (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genZ 1) = matZ R := by
  rw [← abelianElem_zero_zero_one, promislowMatrixRingHom_single_abelianElem,
    matAbelian_zero_zero_one]

/-- Under `promislowMatrixRingHom`, $z^{-1}$ maps to `matZInv R`. -/
@[simp]
theorem promislowMatrixRingHom_single_genZ_inv (R : Type*) [Semiring R] :
    promislowMatrixRingHom R (MonoidAlgebra.single genZ⁻¹ 1) = matZInv R := by
  have hz : genZ⁻¹ = abelianElem 0 0 (-1) := by
    rw [← abelianElem_zero_zero_one, abelianElem_inv]
    simp
  rw [hz, promislowMatrixRingHom_single_abelianElem, matAbelian_zero_zero_neg_one]

/-- Under `promislowMatrixRingHom`, $z^k$ maps to `matZPow R k` for every integer $k$. -/
@[simp]
theorem promislowMatrixRingHom_single_genZ_zpow (R : Type*) [Semiring R] (k : ℤ) :
    promislowMatrixRingHom R (MonoidAlgebra.single (genZ ^ k) 1) = matZPow R k := by
  have hzk : genZ ^ k = abelianElem 0 0 k := by simp [abelianElem_def]
  rw [hzk, promislowMatrixRingHom_single_abelianElem, matAbelian_zero_zero]

/-- Under `promislowMatrixRingHom`, $x^i$ maps to `matAbelian R i 0 0` for every integer $i$. -/
@[simp]
theorem promislowMatrixRingHom_single_genX_zpow (R : Type*) [Semiring R] (i : ℤ) :
    promislowMatrixRingHom R (MonoidAlgebra.single (genX ^ i) 1) = matAbelian R i 0 0 := by
  have hxi : genX ^ i = abelianElem i 0 0 := by simp [abelianElem_def]
  rw [hxi, promislowMatrixRingHom_single_abelianElem]

/-- Under `promislowMatrixRingHom`, $y^j$ maps to `matAbelian R 0 j 0` for every integer $j$. -/
@[simp]
theorem promislowMatrixRingHom_single_genY_zpow (R : Type*) [Semiring R] (j : ℤ) :
    promislowMatrixRingHom R (MonoidAlgebra.single (genY ^ j) 1) = matAbelian R 0 j 0 := by
  have hyj : genY ^ j = abelianElem 0 j 0 := by simp [abelianElem_def]
  rw [hyj, promislowMatrixRingHom_single_abelianElem]

/-- Square identity $A^2 = X$. -/
@[simp]
theorem matA_sq (R : Type*) [Semiring R] : matA R ^ 2 = matX R := by
  rw [← promislowMatrixRingHom_single_genA, ← map_pow, MonoidAlgebra.single_pow, one_pow,
    ← genX_def, promislowMatrixRingHom_single_genX]

/-- Square identity $B^2 = Y$. -/
@[simp]
theorem matB_sq (R : Type*) [Semiring R] : matB R ^ 2 = matY R := by
  rw [← promislowMatrixRingHom_single_genB, ← map_pow, MonoidAlgebra.single_pow, one_pow,
    ← genY_def, promislowMatrixRingHom_single_genY]

/-- Square identity $C^2 = Z$. -/
@[simp]
theorem matC_sq (R : Type*) [Semiring R] : matC R ^ 2 = matZ R := by
  rw [← promislowMatrixRingHom_single_genC, ← map_pow, MonoidAlgebra.single_pow, one_pow,
    ← genZ_def, promislowMatrixRingHom_single_genZ]

/-- Multiplication law for `matAbelian`. -/
@[simp]
theorem matAbelian_mul (R : Type*) [Semiring R] (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    matAbelian R i₁ j₁ k₁ * matAbelian R i₂ j₂ k₂ =
      matAbelian R (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) := by
  calc matAbelian R i₁ j₁ k₁ * matAbelian R i₂ j₂ k₂
      = promislowMatrixRingHom R (MonoidAlgebra.single (abelianElem i₁ j₁ k₁) 1) *
          promislowMatrixRingHom R (MonoidAlgebra.single (abelianElem i₂ j₂ k₂) 1) := by
        rw [promislowMatrixRingHom_single_abelianElem, promislowMatrixRingHom_single_abelianElem]
    _ = promislowMatrixRingHom R
          (MonoidAlgebra.single (abelianElem (i₁ + i₂) (j₁ + j₂) (k₁ + k₂)) 1) := by
        rw [← map_mul, MonoidAlgebra.single_mul_single, abelianElem_mul, one_mul]
    _ = matAbelian R (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) :=
        promislowMatrixRingHom_single_abelianElem R _ _ _

/-- All diagonal matrices `matAbelian R i j k` commute pairwise. -/
theorem matAbelian_comm (R : Type*) [Semiring R] (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    Commute (matAbelian R i₁ j₁ k₁) (matAbelian R i₂ j₂ k₂) := by
  change matAbelian R i₁ j₁ k₁ * matAbelian R i₂ j₂ k₂ =
    matAbelian R i₂ j₂ k₂ * matAbelian R i₁ j₁ k₁
  rw [matAbelian_mul, matAbelian_mul, add_comm i₁, add_comm j₁, add_comm k₁]

@[simp]
theorem matX_mul_matXInv (R : Type*) [Semiring R] : matX R * matXInv R = 1 := by
  rw [← matAbelian_one_zero_zero, ← matAbelian_neg_one_zero_zero, matAbelian_mul]
  simp

@[simp]
theorem matXInv_mul_matX (R : Type*) [Semiring R] : matXInv R * matX R = 1 := by
  rw [← matAbelian_neg_one_zero_zero, ← matAbelian_one_zero_zero, matAbelian_mul]
  simp

@[simp]
theorem matY_mul_matYInv (R : Type*) [Semiring R] : matY R * matYInv R = 1 := by
  rw [← matAbelian_zero_one_zero, ← matAbelian_zero_neg_one_zero, matAbelian_mul]
  simp

@[simp]
theorem matYInv_mul_matY (R : Type*) [Semiring R] : matYInv R * matY R = 1 := by
  rw [← matAbelian_zero_neg_one_zero, ← matAbelian_zero_one_zero, matAbelian_mul]
  simp

@[simp]
theorem matZ_mul_matZInv (R : Type*) [Semiring R] : matZ R * matZInv R = 1 := by
  rw [← matAbelian_zero_zero_one, ← matAbelian_zero_zero_neg_one, matAbelian_mul]
  simp

@[simp]
theorem matZInv_mul_matZ (R : Type*) [Semiring R] : matZInv R * matZ R = 1 := by
  rw [← matAbelian_zero_zero_neg_one, ← matAbelian_zero_zero_one, matAbelian_mul]
  simp

/-- Multiplication of integer powers `matZPow R k₁ * matZPow R k₂`. -/
@[simp]
theorem matZPow_mul (R : Type*) [Semiring R] (k₁ k₂ : ℤ) :
    matZPow R k₁ * matZPow R k₂ = matZPow R (k₁ + k₂) := by
  rw [← matAbelian_zero_zero, ← matAbelian_zero_zero, matAbelian_mul, add_zero,
    matAbelian_zero_zero]

/-- Exponent addition law `matZPow R (k₁ + k₂) = matZPow R k₁ * matZPow R k₂`. -/
theorem matZPow_add (R : Type*) [Semiring R] (k₁ k₂ : ℤ) :
    matZPow R (k₁ + k₂) = matZPow R k₁ * matZPow R k₂ :=
  (matZPow_mul R k₁ k₂).symm

@[simp]
theorem matZPow_zero (R : Type*) [Semiring R] : matZPow R 0 = 1 := by
  rw [← matAbelian_zero_zero, matAbelian_zero]

@[simp]
theorem matZPow_one (R : Type*) [Semiring R] : matZPow R 1 = matZ R := by
  rw [← matAbelian_zero_zero, matAbelian_zero_zero_one]

@[simp]
theorem matZPow_neg_one (R : Type*) [Semiring R] : matZPow R (-1) = matZInv R := by
  rw [← matAbelian_zero_zero, matAbelian_zero_zero_neg_one]

/-- Coset commutation rule $A \cdot \mathrm{matAbelian}(i, j, k) =
\mathrm{matAbelian}(i, -j, -k) \cdot A$. -/
theorem matA_mul_matAbelian (R : Type*) [Semiring R] (i j k : ℤ) :
    matA R * matAbelian R i j k = matAbelian R i (-j) (-k) * matA R := by
  rw [← promislowMatrixRingHom_single_genA, ← promislowMatrixRingHom_single_abelianElem R i j k,
    ← promislowMatrixRingHom_single_abelianElem R i (-j) (-k), ← map_mul, ← map_mul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    genA_mul_abelianElem]

/-- Coset commutation rule $B \cdot \mathrm{matAbelian}(i, j, k) =
\mathrm{matAbelian}(-i, j, -k) \cdot B$. -/
theorem matB_mul_matAbelian (R : Type*) [Semiring R] (i j k : ℤ) :
    matB R * matAbelian R i j k = matAbelian R (-i) j (-k) * matB R := by
  rw [← promislowMatrixRingHom_single_genB, ← promislowMatrixRingHom_single_abelianElem R i j k,
    ← promislowMatrixRingHom_single_abelianElem R (-i) j (-k), ← map_mul, ← map_mul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    genB_mul_abelianElem]

/-- Coset commutation rule $C \cdot \mathrm{matAbelian}(i, j, k) =
\mathrm{matAbelian}(-i, -j, k) \cdot C$. -/
theorem matC_mul_matAbelian (R : Type*) [Semiring R] (i j k : ℤ) :
    matC R * matAbelian R i j k = matAbelian R (-i) (-j) k * matC R := by
  rw [← promislowMatrixRingHom_single_genC, ← promislowMatrixRingHom_single_abelianElem R i j k,
    ← promislowMatrixRingHom_single_abelianElem R (-i) (-j) k, ← map_mul, ← map_mul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    genC_mul_abelianElem]

/-- Explicit polynomial expansion of the determinant of an arbitrary $4 \times 4$ matrix over a
commutative ring. -/
theorem det_matrix_fin_four {S : Type*} [CommRing S] (M : Matrix (Fin 4) (Fin 4) S) :
    M.det =
      M 0 0 *
        (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
          - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
          + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 *
        (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2
          - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0
          + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 *
        (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1
          - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0
          + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 *
        (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1
          - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0
          + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1 : S) ^ 0 * M 0 0 *
      (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
        - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
        + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
    (-1 : S) ^ 1 * M 0 1 *
      (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2
        - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0
        + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
    (-1 : S) ^ 2 * M 0 2 *
      (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1
        - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0
        + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
    (-1 : S) ^ 3 * M 0 3 *
      (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1
        - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0
        + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) = _
  ring

/-- The generator matrix $A$ has determinant $1$. -/
@[simp]
theorem det_matA (R : Type*) [CommRing R] : Matrix.det (matA R) = 1 := by
  rw [det_matrix_fin_four]
  simp [matA, laurentX_def]

/-- The generator matrix $B$ has determinant $1$. -/
@[simp]
theorem det_matB (R : Type*) [CommRing R] : Matrix.det (matB R) = 1 := by
  rw [det_matrix_fin_four]
  simp [matB, laurentY_def, laurentYInv_def]

/-- The product generator matrix $C = A B$ has determinant $1$. -/
@[simp]
theorem det_matC (R : Type*) [CommRing R] : Matrix.det (matC R) = 1 := by
  rw [← matA_mul_matB, Matrix.det_mul, det_matA, det_matB, mul_one]

/-- Every diagonal abelian subgroup matrix `matAbelian R i j k` has determinant $1$. -/
@[simp]
theorem det_matAbelian (R : Type*) [CommRing R] (i j k : ℤ) :
    Matrix.det (matAbelian R i j k) = 1 := by
  rw [matAbelian_def, Matrix.det_diagonal, Fin.prod_univ_four]
  change laurentMonomial R i j k * laurentMonomial R i (-j) (-k) *
      laurentMonomial R (-i) j (-k) * laurentMonomial R (-i) (-j) k = 1
  simp only [laurentMonomial_mul]
  have hi : i + i + -i + -i = 0 := by ring
  have hj : j + -j + j + -j = 0 := by ring
  have hk : k + -k + -k + k = 0 := by ring
  rw [hi, hj, hk, laurentMonomial_zero_zero_zero]

/-- Every integer power $Z^k$ has determinant $1$. -/
@[simp]
theorem det_matZPow (R : Type*) [CommRing R] (k : ℤ) : Matrix.det (matZPow R k) = 1 := by
  rw [← matAbelian_zero_zero, det_matAbelian]

@[simp]
theorem det_matX (R : Type*) [CommRing R] : Matrix.det (matX R) = 1 := by
  rw [← matAbelian_one_zero_zero, det_matAbelian]

@[simp]
theorem det_matXInv (R : Type*) [CommRing R] : Matrix.det (matXInv R) = 1 := by
  rw [← matAbelian_neg_one_zero_zero, det_matAbelian]

@[simp]
theorem det_matY (R : Type*) [CommRing R] : Matrix.det (matY R) = 1 := by
  rw [← matAbelian_zero_one_zero, det_matAbelian]

@[simp]
theorem det_matYInv (R : Type*) [CommRing R] : Matrix.det (matYInv R) = 1 := by
  rw [← matAbelian_zero_neg_one_zero, det_matAbelian]

@[simp]
theorem det_matZ (R : Type*) [CommRing R] : Matrix.det (matZ R) = 1 := by
  rw [← matAbelian_zero_zero_one, det_matAbelian]

@[simp]
theorem det_matZInv (R : Type*) [CommRing R] : Matrix.det (matZInv R) = 1 := by
  rw [← matAbelian_zero_zero_neg_one, det_matAbelian]

/-- Every group element $g \in \mathfrak{G}$ maps under `promislowMatrixRingHom` to a $4 \times 4$
Laurent matrix of determinant $1$. -/
@[simp]
theorem det_promislowMatrixRingHom_single (R : Type*) [CommRing R] (g : PromislowGroup) :
    Matrix.det (promislowMatrixRingHom R (MonoidAlgebra.single g 1)) = 1 := by
  rcases normalFormMap_surjective g with ⟨⟨⟨i, j, k⟩, m⟩, rfl⟩
  have hmul : MonoidAlgebra.single (normalFormMap ⟨⟨i, j, k⟩, m⟩) (1 : R) =
      MonoidAlgebra.single (abelianElem i j k) 1 *
        MonoidAlgebra.single (promislowCosetRep m) 1 := by
    rw [normalFormMap_apply, MonoidAlgebra.single_mul_single, one_mul]
  rw [hmul, map_mul, Matrix.det_mul, promislowMatrixRingHom_single_abelianElem, det_matAbelian,
    one_mul]
  fin_cases m
  · simp [← MonoidAlgebra.one_def]
  · simp
  · simp
  · simp

/-- Specialization of `matZPow R k` under `evalZOneAlgHom` ($z \mapsto 1$) yields the $4 \times 4$
identity matrix. -/
theorem evalZOneAlgHom_mapMatrix_matZPow (R : Type*) [CommRing R] (k : ℤ) :
    (evalZOneAlgHom R).mapMatrix (matZPow R k) = 1 := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp [matZPow, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

theorem evalZOneAlgHom_mapMatrix_matZ (R : Type*) [CommRing R] :
    (evalZOneAlgHom R).mapMatrix (matZ R) = 1 := by
  rw [← matZPow_one, evalZOneAlgHom_mapMatrix_matZPow]

theorem evalZOneAlgHom_mapMatrix_matZInv (R : Type*) [CommRing R] :
    (evalZOneAlgHom R).mapMatrix (matZInv R) = 1 := by
  rw [← matZPow_neg_one, evalZOneAlgHom_mapMatrix_matZPow]

/-- Specialization of `matX R` under `evalXYNegOneAlgHom` ($x, y \mapsto -1$, $z \mapsto z$) yields
$-I_4$. -/
theorem evalXYNegOneAlgHom_mapMatrix_matX (R : Type*) [CommRing R] :
    (evalXYNegOneAlgHom R).mapMatrix (matX R) = -1 := by
  ext m n
  fin_cases m <;> fin_cases n <;> simp [matX]

theorem evalXYNegOneAlgHom_mapMatrix_matXInv (R : Type*) [CommRing R] :
    (evalXYNegOneAlgHom R).mapMatrix (matXInv R) = -1 := by
  ext m n
  fin_cases m <;> fin_cases n <;> simp [matXInv]

theorem evalXYNegOneAlgHom_mapMatrix_matY (R : Type*) [CommRing R] :
    (evalXYNegOneAlgHom R).mapMatrix (matY R) = -1 := by
  ext m n
  fin_cases m <;> fin_cases n <;> simp [matY]

theorem evalXYNegOneAlgHom_mapMatrix_matYInv (R : Type*) [CommRing R] :
    (evalXYNegOneAlgHom R).mapMatrix (matYInv R) = -1 := by
  ext m n
  fin_cases m <;> fin_cases n <;> simp [matYInv]

end GeneratorMatrices

/-! ### 3. Murray's Matrix Components, Explicit Inverse $U'$, and Generalized $(n, t, w)$ Family -/

section MurrayMatrices

/-- Murray's diagonal matrix $H = (I - Z^{1 - 2t})^{d - 2}$ over
$\mathbb{Z}/d\mathbb{Z}[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$. -/
noncomputable def matH (d : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  (1 - matZPow (ZMod d) (1 - 2 * t)) ^ (d - 2)

theorem matH_def (d : ℕ) (t : ℤ) :
    matH d t = (1 - matZPow (ZMod d) (1 - 2 * t)) ^ (d - 2) := by
  rfl

/-- Murray's diagonal matrix $P = (I + X)(I + Y)(Z^t + Z^{1 - t}) H$. -/
noncomputable def matP (d : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  (1 + matX (ZMod d)) * (1 + matY (ZMod d)) *
    (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t)) * matH d t

theorem matP_def (d : ℕ) (t : ℤ) :
    matP d t =
      (1 + matX (ZMod d)) * (1 + matY (ZMod d)) *
        (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t)) * matH d t := by
  rfl

/-- Murray's diagonal matrix
$Q = Z^w \bigl[(I + X)(X^{-1} + Y^{-1}) + (I + Y^{-1})(I + Z^{2t - 1})\bigr] H$. -/
noncomputable def matQ (d : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matZPow (ZMod d) w *
    ((1 + matX (ZMod d)) * (matXInv (ZMod d) + matYInv (ZMod d)) +
      (1 + matYInv (ZMod d)) * (1 + matZPow (ZMod d) (2 * t - 1))) * matH d t

theorem matQ_def (d : ℕ) (t w : ℤ) :
    matQ d t w =
      matZPow (ZMod d) w *
        ((1 + matX (ZMod d)) * (matXInv (ZMod d) + matYInv (ZMod d)) +
          (1 + matYInv (ZMod d)) * (1 + matZPow (ZMod d) (2 * t - 1))) * matH d t := by
  rfl

/-- Murray's diagonal matrix
$R = Z^w \bigl[(I + Y^{-1})(X + Y) Z^t + (I + X)(Z^t + Z^{1 - t})\bigr] H$. -/
noncomputable def matR (d : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matZPow (ZMod d) w *
    ((1 + matYInv (ZMod d)) * (matX (ZMod d) + matY (ZMod d)) * matZPow (ZMod d) t +
      (1 + matX (ZMod d)) * (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t))) * matH d t

theorem matR_def (d : ℕ) (t w : ℤ) :
    matR d t w =
      matZPow (ZMod d) w *
        ((1 + matYInv (ZMod d)) * (matX (ZMod d) + matY (ZMod d)) * matZPow (ZMod d) t +
          (1 + matX (ZMod d)) * (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t))) * matH d t := by
  rfl

/-- Murray's diagonal matrix $S = Z^{2t - 1} + (4 I + X + X^{-1} + Y + Y^{-1}) H$. -/
noncomputable def matS (d : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matZPow (ZMod d) (2 * t - 1) +
    ((4 : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d))) + matX (ZMod d) + matXInv (ZMod d) +
      matY (ZMod d) + matYInv (ZMod d)) * matH d t

theorem matS_def (d : ℕ) (t : ℤ) :
    matS d t =
      matZPow (ZMod d) (2 * t - 1) +
        ((4 : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d))) + matX (ZMod d) + matXInv (ZMod d) +
          matY (ZMod d) + matYInv (ZMod d)) * matH d t := by
  rfl

/-- Murray's $4 \times 4$ Laurent matrix $U = P + Q A + R B + S C$. -/
noncomputable def matU (d : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matP d t + matQ d t w * matA (ZMod d) + matR d t w * matB (ZMod d) +
    matS d t * matC (ZMod d)

theorem matU_def (d : ℕ) (t w : ℤ) :
    matU d t w =
      matP d t + matQ d t w * matA (ZMod d) + matR d t w * matB (ZMod d) +
        matS d t * matC (ZMod d) := by
  rfl

/-- Equivalent decomposition $U = P + Q A + R B + S A B$ using $A B = C$. -/
theorem matU_eq_mul_matA_matB (d : ℕ) (t w : ℤ) :
    matU d t w =
      matP d t + matQ d t w * matA (ZMod d) + matR d t w * matB (ZMod d) +
        matS d t * (matA (ZMod d) * matB (ZMod d)) := by
  rw [matA_mul_matB]
  rfl

/-- In characteristic $d = 2$, the matrix $H = (I - Z^{1 - 2t})^{d - 2}$ equals the identity
matrix $I$. -/
@[simp]
theorem matH_two (t : ℤ) : matH 2 t = 1 := by
  simp [matH]

/-- `(0, 0)` diagonal entry of `matH d t`. -/
@[simp]
theorem matH_apply_zero_zero (d : ℕ) (t : ℤ) :
    matH d t 0 0 = (1 - laurentMonomial (ZMod d) 0 0 (1 - 2 * t)) ^ (d - 2) := by
  rw [matH_def, matZPow_def, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_pow,
    Matrix.diagonal_apply_eq, Pi.pow_apply]
  rfl

private theorem coeff_mul_laurentMonomial {R : Type*} [Semiring R] (f : Laurent3 R)
    (i₀ j₀ k₀ i j k : ℤ) :
    (f * laurentMonomial R i₀ j₀ k₀).coeff (i, j, k) =
      f.coeff (i - i₀, j - j₀, k - k₀) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [add_mul, hf, hg]
  | single p r =>
    rcases p with ⟨a, b, c⟩
    rw [laurentMonomial_def, AddMonoidAlgebra.single_mul_single, mul_one]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk_add_mk, Prod.mk.injEq]
    congr 1
    exact propext ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega, by omega⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega, by omega⟩⟩

private theorem coeff_one_sub_laurentMonomial_pow {R : Type*} [CommRing R] {s : ℤ} (hs : s ≠ 0)
    (m : ℕ) :
    (∀ j : ℕ, m < j →
      (((1 - laurentMonomial R 0 0 s) ^ m).coeff (0, 0, (j : ℤ) * s)) = 0) ∧
      (((1 - laurentMonomial R 0 0 s) ^ m).coeff (0, 0, (m : ℤ) * s)) = (-1 : R) ^ m := by
  induction m with
  | zero =>
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hjs : (j : ℤ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hs
      have hne : ((0 : ℤ), (0 : ℤ), (j : ℤ) * s) ≠ (0, 0, 0) :=
        fun h ↦ hjs (Prod.mk.inj (Prod.mk.inj h).2).2
      rw [pow_zero, AddMonoidAlgebra.one_def]
      change (AddMonoidAlgebra.single (0, 0, 0) (1 : R)).coeff (0, 0, (j : ℤ) * s) = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    · rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, AddMonoidAlgebra.one_def]
      change (AddMonoidAlgebra.single (0, 0, 0) (1 : R)).coeff (0, 0, 0) = 1
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  | succ m ih =>
    rcases ih with ⟨ih_gt, ih_eq⟩
    have hstep : ∀ j : ℕ,
        (((1 - laurentMonomial R 0 0 s) ^ (m + 1)).coeff (0, 0, ((j + 1 : ℕ) : ℤ) * s)) =
          (((1 - laurentMonomial R 0 0 s) ^ m).coeff (0, 0, ((j + 1 : ℕ) : ℤ) * s)) -
            (((1 - laurentMonomial R 0 0 s) ^ m).coeff (0, 0, (j : ℤ) * s)) := by
      intro j
      rw [pow_succ, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        coeff_mul_laurentMonomial, sub_zero]
      have hsub : ((j + 1 : ℕ) : ℤ) * s - s = (j : ℤ) * s := by push_cast; ring
      rw [hsub]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hstep j', ih_gt (j' + 1) (by omega), ih_gt j' (by omega), sub_zero]
    · rw [hstep m, ih_gt (m + 1) (Nat.lt_succ_self m), ih_eq, zero_sub, pow_succ, mul_neg_one]

/-- For every prime $d > 2$ and integer $t$, `matH d t` is a non-constant polynomial in $Z$ and
never equals a constant scalar multiple of the identity matrix. -/
theorem matH_not_mem_range_scalar_of_two_lt {d : ℕ} [Fact d.Prime] (hd : 2 < d) (t : ℤ) :
    ∀ c : ZMod d, matH d t ≠ Matrix.scalar (Fin 4) (AddMonoidAlgebra.single (0, 0, 0) c) := by
  intro c hEq
  have hs : (1 - 2 * t : ℤ) ≠ 0 := by omega
  have hm : ((d - 2 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ((d - 2 : ℕ) : ℤ) * (1 - 2 * t) ≠ 0 := mul_ne_zero hm hs
  have hne : ((0 : ℤ), (0 : ℤ), ((d - 2 : ℕ) : ℤ) * (1 - 2 * t)) ≠ (0, 0, 0) :=
    fun h ↦ hexp (Prod.mk.inj (Prod.mk.inj h).2).2
  have h00 := congrArg (fun M ↦ (M 0 0).coeff (0, 0, ((d - 2 : ℕ) : ℤ) * (1 - 2 * t))) hEq
  rw [matH_apply_zero_zero, (coeff_one_sub_laurentMonomial_pow hs (d - 2)).2,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne hne] at h00
  exact pow_ne_zero (d - 2) (neg_ne_zero.mpr one_ne_zero) h00

/-- Generalized diagonal matrix
$H_{d, n, t} = (I - Z^{1 - 2t})^{d - 2} \sum_{m = 0}^{n - 1} Z^{m d (1 - 2t)}$ for the triply
infinite family of group-ring units. -/
noncomputable def matHGen (d n : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  (1 - matZPow (ZMod d) (1 - 2 * t)) ^ (d - 2) *
    ∑ m ∈ Finset.range n, matZPow (ZMod d) ((m : ℤ) * (d : ℤ) * (1 - 2 * t))

theorem matHGen_def (d n : ℕ) (t : ℤ) :
    matHGen d n t =
      (1 - matZPow (ZMod d) (1 - 2 * t)) ^ (d - 2) *
        ∑ m ∈ Finset.range n, matZPow (ZMod d) ((m : ℤ) * (d : ℤ) * (1 - 2 * t)) := by
  rfl

/-- Generalized diagonal matrix $P_{d, n, t} = (I + X)(I + Y)(Z^t + Z^{1 - t}) H_{d, n, t}$. -/
noncomputable def matPGen (d n : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  (1 + matX (ZMod d)) * (1 + matY (ZMod d)) *
    (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t)) * matHGen d n t

theorem matPGen_def (d n : ℕ) (t : ℤ) :
    matPGen d n t =
      (1 + matX (ZMod d)) * (1 + matY (ZMod d)) *
        (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t)) * matHGen d n t := by
  rfl

/-- Generalized diagonal matrix
$Q_{d, n, t, w} = Z^w \bigl[(I + X)(X^{-1} + Y^{-1}) + (I + Y^{-1})(I + Z^{2t - 1})\bigr]
H_{d, n, t}$. -/
noncomputable def matQGen (d n : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matZPow (ZMod d) w *
    ((1 + matX (ZMod d)) * (matXInv (ZMod d) + matYInv (ZMod d)) +
      (1 + matYInv (ZMod d)) * (1 + matZPow (ZMod d) (2 * t - 1))) * matHGen d n t

theorem matQGen_def (d n : ℕ) (t w : ℤ) :
    matQGen d n t w =
      matZPow (ZMod d) w *
        ((1 + matX (ZMod d)) * (matXInv (ZMod d) + matYInv (ZMod d)) +
          (1 + matYInv (ZMod d)) * (1 + matZPow (ZMod d) (2 * t - 1))) * matHGen d n t := by
  rfl

/-- Generalized diagonal matrix
$R_{d, n, t, w} = Z^w \bigl[(I + Y^{-1})(X + Y) Z^t + (I + X)(Z^t + Z^{1 - t})\bigr]
H_{d, n, t}$. -/
noncomputable def matRGen (d n : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matZPow (ZMod d) w *
    ((1 + matYInv (ZMod d)) * (matX (ZMod d) + matY (ZMod d)) * matZPow (ZMod d) t +
      (1 + matX (ZMod d)) * (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t))) * matHGen d n t

theorem matRGen_def (d n : ℕ) (t w : ℤ) :
    matRGen d n t w =
      matZPow (ZMod d) w *
        ((1 + matYInv (ZMod d)) * (matX (ZMod d) + matY (ZMod d)) * matZPow (ZMod d) t +
          (1 + matX (ZMod d)) * (matZPow (ZMod d) t + matZPow (ZMod d) (1 - t))) *
        matHGen d n t := by
  rfl

/-- Generalized diagonal matrix
$S_{d, n, t} = Z^{2t - 1} + (4 I + X + X^{-1} + Y + Y^{-1}) H_{d, n, t}$. -/
noncomputable def matSGen (d n : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matZPow (ZMod d) (2 * t - 1) +
    ((4 : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d))) + matX (ZMod d) + matXInv (ZMod d) +
      matY (ZMod d) + matYInv (ZMod d)) * matHGen d n t

theorem matSGen_def (d n : ℕ) (t : ℤ) :
    matSGen d n t =
      matZPow (ZMod d) (2 * t - 1) +
        ((4 : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d))) + matX (ZMod d) + matXInv (ZMod d) +
          matY (ZMod d) + matYInv (ZMod d)) * matHGen d n t := by
  rfl

/-- Generalized $4 \times 4$ Laurent matrix
$U_{d, n, t, w} = P_{d, n, t} + Q_{d, n, t, w} A + R_{d, n, t, w} B + S_{d, n, t} C$. -/
noncomputable def matUGen (d n : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matPGen d n t + matQGen d n t w * matA (ZMod d) + matRGen d n t w * matB (ZMod d) +
    matSGen d n t * matC (ZMod d)

theorem matUGen_def (d n : ℕ) (t w : ℤ) :
    matUGen d n t w =
      matPGen d n t + matQGen d n t w * matA (ZMod d) + matRGen d n t w * matB (ZMod d) +
        matSGen d n t * matC (ZMod d) := by
  rfl

/-- Equivalent decomposition $U_{d, n, t, w} = P + Q A + R B + S A B$ using $A B = C$. -/
theorem matUGen_eq_mul_matA_matB (d n : ℕ) (t w : ℤ) :
    matUGen d n t w =
      matPGen d n t + matQGen d n t w * matA (ZMod d) + matRGen d n t w * matB (ZMod d) +
        matSGen d n t * (matA (ZMod d) * matB (ZMod d)) := by
  rw [matA_mul_matB]
  rfl

/-- Identity-coset component $P'_{d, n, t}$ of the explicit inverse matrix $U'_{d, n, t, w}$. -/
noncomputable def matPInvGen (d n : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  (1 + matXInv (ZMod d)) * (1 + matYInv (ZMod d)) *
    (matZPow (ZMod d) (-t) + matZPow (ZMod d) (t - 1)) * matHGen d n (1 - t)

theorem matPInvGen_def (d n : ℕ) (t : ℤ) :
    matPInvGen d n t =
      (1 + matXInv (ZMod d)) * (1 + matYInv (ZMod d)) *
        (matZPow (ZMod d) (-t) + matZPow (ZMod d) (t - 1)) * matHGen d n (1 - t) := by
  rfl

/-- $A$-coset component $Q'_{d, n, t, w} = -X^{-1} Q_{d, n, t, w}$ of the explicit inverse matrix
$U'_{d, n, t, w}$. -/
noncomputable def matQInvGen (d n : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  -(matXInv (ZMod d) * matQGen d n t w)

theorem matQInvGen_def (d n : ℕ) (t w : ℤ) :
    matQInvGen d n t w = -(matXInv (ZMod d) * matQGen d n t w) := by
  rfl

/-- $B$-coset component $R'_{d, n, t, w} = -Y^{-1} R_{d, n, t, w}$ of the explicit inverse matrix
$U'_{d, n, t, w}$. -/
noncomputable def matRInvGen (d n : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  -(matYInv (ZMod d) * matRGen d n t w)

theorem matRInvGen_def (d n : ℕ) (t w : ℤ) :
    matRInvGen d n t w = -(matYInv (ZMod d) * matRGen d n t w) := by
  rfl

/-- $C$-coset component $S'_{d, n, t}$ of the explicit inverse matrix $U'_{d, n, t, w}$. -/
noncomputable def matSInvGen (d n : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matZPow (ZMod d) (-2 * t) +
    matZPow (ZMod d) (-1) *
      ((4 : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d))) + matX (ZMod d) + matXInv (ZMod d) +
        matY (ZMod d) + matYInv (ZMod d)) * matHGen d n (1 - t)

theorem matSInvGen_def (d n : ℕ) (t : ℤ) :
    matSInvGen d n t =
      matZPow (ZMod d) (-2 * t) +
        matZPow (ZMod d) (-1) *
          ((4 : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d))) + matX (ZMod d) + matXInv (ZMod d) +
            matY (ZMod d) + matYInv (ZMod d)) * matHGen d n (1 - t) := by
  rfl

/-- Explicit inverse $4 \times 4$ Laurent matrix
$U'_{d, n, t, w} = P'_{d, n, t} + Q'_{d, n, t, w} A + R'_{d, n, t, w} B + S'_{d, n, t} C$ for the
generalized $(d, n, t, w)$ family. -/
noncomputable def matUInvGen (d n : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matPInvGen d n t + matQInvGen d n t w * matA (ZMod d) + matRInvGen d n t w * matB (ZMod d) +
    matSInvGen d n t * matC (ZMod d)

theorem matUInvGen_def (d n : ℕ) (t w : ℤ) :
    matUInvGen d n t w =
      matPInvGen d n t + matQInvGen d n t w * matA (ZMod d) + matRInvGen d n t w * matB (ZMod d) +
        matSInvGen d n t * matC (ZMod d) := by
  rfl

/-- Identity-coset component $P'$ of the primary ($n = 1$) inverse matrix $U'$. -/
noncomputable def matPInv (d : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matPInvGen d 1 t

/-- $A$-coset component $Q'$ of the primary ($n = 1$) inverse matrix $U'$. -/
noncomputable def matQInv (d : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matQInvGen d 1 t w

/-- $B$-coset component $R'$ of the primary ($n = 1$) inverse matrix $U'$. -/
noncomputable def matRInv (d : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matRInvGen d 1 t w

/-- $C$-coset component $S'$ of the primary ($n = 1$) inverse matrix $U'$. -/
noncomputable def matSInv (d : ℕ) (t : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matSInvGen d 1 t

/-- Explicit $4 \times 4$ Laurent inverse matrix $U' = P' + Q' A + R' B + S' C$ for the primary
$(d, t, w)$ family. -/
noncomputable def matUInv (d : ℕ) (t w : ℤ) : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d)) :=
  matUInvGen d 1 t w

/-- At $n = 1$, `matHGen d 1 t` specializes to `matH d t`. -/
@[simp]
theorem matHGen_one (d : ℕ) (t : ℤ) : matHGen d 1 t = matH d t := by
  simp [matHGen, matH]

/-- At $n = 1$, `matPGen d 1 t` specializes to `matP d t`. -/
@[simp]
theorem matPGen_one (d : ℕ) (t : ℤ) : matPGen d 1 t = matP d t := by
  simp [matPGen, matP]

/-- At $n = 1$, `matQGen d 1 t w` specializes to `matQ d t w`. -/
@[simp]
theorem matQGen_one (d : ℕ) (t w : ℤ) : matQGen d 1 t w = matQ d t w := by
  simp [matQGen, matQ]

/-- At $n = 1$, `matRGen d 1 t w` specializes to `matR d t w`. -/
@[simp]
theorem matRGen_one (d : ℕ) (t w : ℤ) : matRGen d 1 t w = matR d t w := by
  simp [matRGen, matR]

/-- At $n = 1$, `matSGen d 1 t` specializes to `matS d t`. -/
@[simp]
theorem matSGen_one (d : ℕ) (t : ℤ) : matSGen d 1 t = matS d t := by
  simp [matSGen, matS]

/-- At $n = 1$, `matUGen d 1 t w` specializes to `matU d t w`. -/
@[simp]
theorem matUGen_one (d : ℕ) (t w : ℤ) : matUGen d 1 t w = matU d t w := by
  simp [matUGen, matU]

@[simp]
theorem matPInvGen_one (d : ℕ) (t : ℤ) : matPInvGen d 1 t = matPInv d t := by
  rfl

@[simp]
theorem matQInvGen_one (d : ℕ) (t w : ℤ) : matQInvGen d 1 t w = matQInv d t w := by
  rfl

@[simp]
theorem matRInvGen_one (d : ℕ) (t w : ℤ) : matRInvGen d 1 t w = matRInv d t w := by
  rfl

@[simp]
theorem matSInvGen_one (d : ℕ) (t : ℤ) : matSInvGen d 1 t = matSInv d t := by
  rfl

/-- At $n = 1$, `matUInvGen d 1 t w` equals `matUInv d t w`. -/
@[simp]
theorem matUInvGen_one (d : ℕ) (t w : ℤ) : matUInvGen d 1 t w = matUInv d t w := by
  rfl

/-- Explicit expansion of `matPInv` in terms of `matH d (1 - t)`. -/
theorem matPInv_eq (d : ℕ) (t : ℤ) :
    matPInv d t =
      (1 + matXInv (ZMod d)) * (1 + matYInv (ZMod d)) *
        (matZPow (ZMod d) (-t) + matZPow (ZMod d) (t - 1)) * matH d (1 - t) := by
  simp [matPInv, matPInvGen]

/-- Explicit expansion of `matQInv` in terms of `matQ`. -/
theorem matQInv_eq (d : ℕ) (t w : ℤ) :
    matQInv d t w = -(matXInv (ZMod d) * matQ d t w) := by
  simp [matQInv, matQInvGen]

/-- Explicit expansion of `matRInv` in terms of `matR`. -/
theorem matRInv_eq (d : ℕ) (t w : ℤ) :
    matRInv d t w = -(matYInv (ZMod d) * matR d t w) := by
  simp [matRInv, matRInvGen]

/-- Explicit expansion of `matSInv` in terms of `matH d (1 - t)`. -/
theorem matSInv_eq (d : ℕ) (t : ℤ) :
    matSInv d t =
      matZPow (ZMod d) (-2 * t) +
        matZPow (ZMod d) (-1) *
          ((4 : Matrix (Fin 4) (Fin 4) (Laurent3 (ZMod d))) + matX (ZMod d) + matXInv (ZMod d) +
            matY (ZMod d) + matYInv (ZMod d)) * matH d (1 - t) := by
  simp [matSInv, matSInvGen]

/-- Coset decomposition $U' = P' + Q' A + R' B + S' C$ for the primary inverse matrix `matUInv`. -/
theorem matUInv_eq (d : ℕ) (t w : ℤ) :
    matUInv d t w =
      matPInv d t + matQInv d t w * matA (ZMod d) + matRInv d t w * matB (ZMod d) +
        matSInv d t * matC (ZMod d) := by
  rfl

end MurrayMatrices

end Papers.arxiv_2108_06570
