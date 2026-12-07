module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Puchinger, Johan Rosenkilde, Grigory
   Solomatov, "Improved Power Decoding of Algebraic Geometry Codes", arXiv:2105.00178 (v2),
   https://arxiv.org/abs/2105.00178. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2105_00178.KeyEquations

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Linear Algebra of the Key Equations and Power Decoding Algorithm

This module formalizes Section 4 of Puchinger, Rosenkilde, and Solomatov,
*Improved Power Decoding of Algebraic Geometry Codes* (`arXiv:2105.00178v2`), under standard Lean
axioms:

- **Canonical Riemann–Roch bases and multiplication matrices (`rrBasis`, `mulMatrix`)**:
  a basis selection `β_A` of `L(A)` satisfying `L(A) = L(B) ↔ β_A = β_B` (as ordered element
  lists), coordinate representation `coordVec` / `evalCoord`, and multiplication matrices `p_{B, A}`
  for `p ∈ L(B - A)`.
- **Interpolation linear system (`interpMatrix`)**: the `n × ℓ(G + ρ P_∞)` evaluation matrix `M`
  with `M *ᵥ z = r ↔ evalWord (β_H · z) = r`, and surjectivity for `ρ ≥ n - γ + 2g - 1`.
- **Linearized key-equation problem (`LinearizedKeyEqSpace`, `IsLinearizedKeyEqSolution`)**:
  the solution space of Problem 4.1, containment of the special solution `(Λ f^t, Λ (f - R)^j)`
  from `(2)`, the block matrices `U_t`, left kernel matrices `K_t`, and full system matrix `U`,
  proving `LinearizedKeyEqSpace ≃ₗ[k] ker U` (extending `Lemma 4.2` and `Corollary 4.3` to
  exact equivalence) and `ν > ε + 1 → 2 ≤ dim ker U`.
- **Power decoding algorithm (`powerDecode`)**: Algorithm 1 iterating `λ_s = 0, …, sn + g`,
  scalar-multiple invariance, soundness, and recovery when the first one-dimensional solution space
  occurs at a valid error locator degree.

## Main declarations

- `Papers.arxiv_2105_00178.PointedGoppaCode.rrBasis`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.list_ofFn_rrBasis_eq_iff`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.coordVec`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.evalCoord`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.mulLinearMap`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.mulMatrix`:
  canonical bases, coordinate maps, and multiplication matrices on Riemann–Roch spaces.
- `Papers.arxiv_2105_00178.PointedGoppaCode.interpMatrix`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.exists_interpMatrix_mulVec_eq`:
  interpolation linear system `M z = r`.
- `Papers.arxiv_2105_00178.PointedGoppaCode.keyEqResidual`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.LinearizedKeyEqSpace`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.IsLinearizedKeyEqSolution`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.specialSolution`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.specialSolution_isLinearizedKeyEqSolution`:
  the linearized key-equation problem and its special decoding solution.
- `Papers.arxiv_2105_00178.PointedGoppaCode.ColIndex`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.systemCols`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.uBlock`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.leftKernelRows`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.leftKernelBlock`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.RowIndex`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.systemRows`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.systemMatrix`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.linearizedKeyEqEquivKer`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.two_le_finrank_linearizedKeyEqSpace_of_rows_lt`:
  explicit linear system representation `U` and kernel equivalence.
- `Papers.arxiv_2105_00178.PointedGoppaCode.powerDecode`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.decodeFromOneDimSpace_eq_of_mem`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.powerDecode_sound`,
  `Papers.arxiv_2105_00178.PointedGoppaCode.powerDecode_recovers_unique`:
  Algorithm 1 and its correctness properties.

## Source correspondence

- `power-decoding-ag.tex` (`arXiv:2105.00178v2`, Section 4):
  - `Problem 4.1` (`power-decoding-ag.tex:289-301`): `LinearizedKeyEqSpace`,
    `IsLinearizedKeyEqSolution`.
  - `Eq. (2)` (`power-decoding-ag.tex:304-307`): `specialSolution`,
    `specialSolution_isLinearizedKeyEqSolution`.
  - `Algorithm 1` (`power-decoding-ag.tex:320-336`): `powerDecode`,
    `decodeFromOneDimSpace_eq_of_mem`, `powerDecode_sound`, `powerDecode_recovers_unique`.
  - Canonical bases & multiplication matrices: `rrBasis`, `list_ofFn_rrBasis_eq_iff`, `coordVec`,
    `evalCoord`, `mulMatrix`, `interpMatrix`.
  - `Lemma 4.2` & `Corollary 4.3` (`power-decoding-ag.tex:358-439`, `Eq. (3)`): `uBlock`,
    `uBlock_mulVec_packVec`, `leftKernelBlock`, `systemMatrix`,
    `systemMatrix_mulVec_packVec_eq_zero`, `linearizedKeyEqEquivKer`.

## Formalization Notes

- `Lemma 4.2` (`power-decoding-ag.tex:358-402`) requires `0 ≤ ρ` so that `V_t ≤ Q_t` and
  `1 ∈ L(Q_t - V_t)`.
- `Eq. (2)` and `Algorithm 1` require `1 ≤ s` for `ψ_0` to exist and be nonzero.
-/

public section

open scoped Matrix
open TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2105_00178

namespace PointedGoppaCode

/-! ### Canonical Riemann–Roch bases, coordinates, and multiplication matrices -/

section BasesAndMulMatrix

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

private noncomputable def submoduleBasisList (S : Submodule k F) : List F := by
  classical
  exact if hfin : FiniteDimensional k S then
    List.ofFn fun i : Fin (Module.finrank k S) ↦ (Module.finBasis k S i : F)
  else []

private lemma list_ofFn_finBasisOfFinrankEq_eq {S : Submodule k F}
    (hfin : FiniteDimensional k S) {m : ℕ} (hm : Module.finrank k S = m) :
    List.ofFn (fun i : Fin m ↦ (Module.finBasisOfFinrankEq k S hm i : F)) =
      submoduleBasisList S := by
  classical
  dsimp only [submoduleBasisList]
  split_ifs
  simp only [Module.finBasisOfFinrankEq, Module.Basis.coe_reindex, Function.comp_apply]
  refine List.ext_getElem (by simp [hm]) fun i h1 h2 ↦ ?_
  simp only [List.getElem_ofFn, finCongr_symm, finCongr_apply]
  rfl

/-- Canonical `k`-basis `β_A` of `L(A)`, depending only on the subspace `L(A) ⊆ F`. -/
noncomputable def rrBasis (A : TauCeti.Divisor k F) :
    Module.Basis (Fin A.dim) k (TauCeti.riemannRochSpace A) :=
  let _ := TauCeti.finiteDimensional_riemannRochSpace C.isFunctionField A
  Module.finBasisOfFinrankEq k (TauCeti.riemannRochSpace A) (TauCeti.Divisor.dim_def A).symm

/-- Definitional formula for `PointedGoppaCode.rrBasis`. -/
theorem rrBasis_def (A : TauCeti.Divisor k F) :
    let _ := TauCeti.finiteDimensional_riemannRochSpace C.isFunctionField A
    C.rrBasis A =
      Module.finBasisOfFinrankEq k (TauCeti.riemannRochSpace A) (TauCeti.Divisor.dim_def A).symm :=
  (rfl)

/-- Two divisors have equal Riemann–Roch spaces if and only if their canonical basis element
lists coincide (`L(A) = L(B) ↔ β_A = β_B`). -/
theorem list_ofFn_rrBasis_eq_iff (A B : TauCeti.Divisor k F) :
    TauCeti.riemannRochSpace A = TauCeti.riemannRochSpace B ↔
      List.ofFn (fun i ↦ (C.rrBasis A i : F)) = List.ofFn (fun i ↦ (C.rrBasis B i : F)) := by
  have hfinA := TauCeti.finiteDimensional_riemannRochSpace C.isFunctionField A
  have hfinB := TauCeti.finiteDimensional_riemannRochSpace C.isFunctionField B
  rw [rrBasis_def, rrBasis_def,
    list_ofFn_finBasisOfFinrankEq_eq hfinA (TauCeti.Divisor.dim_def A).symm,
    list_ofFn_finBasisOfFinrankEq_eq hfinB (TauCeti.Divisor.dim_def B).symm]
  constructor
  · intro h
    rw [h]
  · intro hlist
    have hspan (D : TauCeti.Divisor k F) :
        Submodule.span k {x : F | x ∈ List.ofFn fun i ↦ (C.rrBasis D i : F)} =
          TauCeti.riemannRochSpace D := by
      refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [Set.mem_ofPred_eq, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact (C.rrBasis D i).2
      · set x' : TauCeti.riemannRochSpace D := ⟨x, hx⟩
        have hsum : ∑ i : Fin D.dim, (C.rrBasis D).repr x' i • (C.rrBasis D i : F) = x := by
          have := congrArg Subtype.val ((C.rrBasis D).sum_repr x')
          simpa only [Submodule.coe_sum, SetLike.val_smul] using this
        rw [← hsum]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [Set.mem_ofPred_eq, List.mem_ofFn]
        exact ⟨i, rfl⟩
    rw [← hspan A, ← hspan B]
    congr 2
    ext x
    rw [rrBasis_def, rrBasis_def,
      list_ofFn_finBasisOfFinrankEq_eq hfinA (TauCeti.Divisor.dim_def A).symm,
      list_ofFn_finBasisOfFinrankEq_eq hfinB (TauCeti.Divisor.dim_def B).symm, hlist]

/-- Coordinate vector `h_A ∈ k^{ℓ(A)}` of `h ∈ L(A)` with respect to `C.rrBasis A`. -/
noncomputable def coordVec (A : TauCeti.Divisor k F) (h : TauCeti.riemannRochSpace A) :
    Fin A.dim → k :=
  (C.rrBasis A).equivFun h

/-- Definitional formula for `PointedGoppaCode.coordVec`. -/
theorem coordVec_def (A : TauCeti.Divisor k F) (h : TauCeti.riemannRochSpace A) :
    C.coordVec A h = (C.rrBasis A).equivFun h := (rfl)

/-- Evaluate coordinate vector `v ∈ k^{ℓ(A)}` along `β_A`: `evalCoord C A v = β_A · v ∈ L(A)`. -/
noncomputable def evalCoord (A : TauCeti.Divisor k F) (v : Fin A.dim → k) :
    TauCeti.riemannRochSpace A :=
  (C.rrBasis A).equivFun.symm v

/-- Definitional formula for `PointedGoppaCode.evalCoord`. -/
theorem evalCoord_def (A : TauCeti.Divisor k F) (v : Fin A.dim → k) :
    C.evalCoord A v = (C.rrBasis A).equivFun.symm v := (rfl)

@[simp]
theorem evalCoord_coordVec (A : TauCeti.Divisor k F) (h : TauCeti.riemannRochSpace A) :
    C.evalCoord A (C.coordVec A h) = h :=
  (C.rrBasis A).equivFun.symm_apply_apply h

@[simp]
theorem coordVec_evalCoord (A : TauCeti.Divisor k F) (v : Fin A.dim → k) :
    C.coordVec A (C.evalCoord A v) = v :=
  (C.rrBasis A).equivFun.apply_symm_apply v

/-- Expansion of `C.evalCoord A v` as a linear combination `∑ i, v i • β_A i` in `F`. -/
theorem evalCoord_eq_sum (A : TauCeti.Divisor k F) (v : Fin A.dim → k) :
    (C.evalCoord A v : F) = ∑ i : Fin A.dim, v i • (C.rrBasis A i : F) := by
  rw [evalCoord_def, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ rfl

@[simp]
theorem evalCoord_zero (A : TauCeti.Divisor k F) : C.evalCoord A 0 = 0 :=
  (C.rrBasis A).equivFun.symm.map_zero

@[simp]
theorem evalCoord_add (A : TauCeti.Divisor k F) (u v : Fin A.dim → k) :
    C.evalCoord A (u + v) = C.evalCoord A u + C.evalCoord A v :=
  (C.rrBasis A).equivFun.symm.map_add u v

@[simp]
theorem evalCoord_sub (A : TauCeti.Divisor k F) (u v : Fin A.dim → k) :
    C.evalCoord A (u - v) = C.evalCoord A u - C.evalCoord A v :=
  (C.rrBasis A).equivFun.symm.map_sub u v

@[simp]
theorem evalCoord_smul (A : TauCeti.Divisor k F) (c : k) (v : Fin A.dim → k) :
    C.evalCoord A (c • v) = c • C.evalCoord A v :=
  (C.rrBasis A).equivFun.symm.map_smul c v

/-- `k`-linear multiplication map `L(A) →ₗ[k] L(B)` by `p ∈ L(B - A)`. -/
noncomputable def mulLinearMap (A B : TauCeti.Divisor k F) {p : F}
    (hp : p ∈ TauCeti.riemannRochSpace (B - A)) :
    TauCeti.riemannRochSpace A →ₗ[k] TauCeti.riemannRochSpace B where
  toFun x := ⟨p * x.1,
    TauCeti.riemannRochSpace_mono (sub_add_cancel B A).le
      (TauCeti.mul_mem_riemannRochSpace_add hp x.2)⟩
  map_add' x y := Subtype.ext (mul_add p x.1 y.1)
  map_smul' c x := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])

@[simp]
theorem coe_mulLinearMap_apply (A B : TauCeti.Divisor k F) {p : F}
    (hp : p ∈ TauCeti.riemannRochSpace (B - A)) (x : TauCeti.riemannRochSpace A) :
    (mulLinearMap A B hp x : F) = p * x.1 := (rfl)

/-- Multiplication matrix `p_{B, A} ∈ k^{ℓ(B) × ℓ(A)}` representing multiplication by `p ∈ L(B - A)`
from `L(A)` to `L(B)` with respect to `C.rrBasis A` and `C.rrBasis B`. -/
noncomputable def mulMatrix (A B : TauCeti.Divisor k F) {p : F}
    (hp : p ∈ TauCeti.riemannRochSpace (B - A)) : Matrix (Fin B.dim) (Fin A.dim) k :=
  LinearMap.toMatrix (C.rrBasis A) (C.rrBasis B) (mulLinearMap A B hp)

/-- Definitional formula for `PointedGoppaCode.mulMatrix`. -/
theorem mulMatrix_def (A B : TauCeti.Divisor k F) {p : F}
    (hp : p ∈ TauCeti.riemannRochSpace (B - A)) :
    C.mulMatrix A B hp = LinearMap.toMatrix (C.rrBasis A) (C.rrBasis B) (mulLinearMap A B hp) :=
  (rfl)

/-- Matrix-vector action of `p_{B, A}` on coordinate vectors computes multiplication in `L(B)`. -/
theorem mulMatrix_mulVec_coordVec (A B : TauCeti.Divisor k F) {p : F}
    (hp : p ∈ TauCeti.riemannRochSpace (B - A)) (h : TauCeti.riemannRochSpace A) :
    C.mulMatrix A B hp *ᵥ C.coordVec A h = C.coordVec B (mulLinearMap A B hp h) := by
  simpa only [mulMatrix_def, coordVec_def, Module.Basis.equivFun_apply] using
    LinearMap.toMatrix_mulVec_repr (C.rrBasis A) (C.rrBasis B) (mulLinearMap A B hp) h

/-- Basis evaluation of `p_{B, A} *ᵥ v` equals `p * (β_A · v)` in `F`. -/
theorem evalCoord_mulMatrix_mulVec (A B : TauCeti.Divisor k F) {p : F}
    (hp : p ∈ TauCeti.riemannRochSpace (B - A)) (v : Fin A.dim → k) :
    (C.evalCoord B (C.mulMatrix A B hp *ᵥ v) : F) = p * (C.evalCoord A v : F) := by
  have hv : v = C.coordVec A (C.evalCoord A v) := (C.coordVec_evalCoord A v).symm
  conv_lhs => rw [hv, C.mulMatrix_mulVec_coordVec A B hp, C.evalCoord_coordVec,
    coe_mulLinearMap_apply]

/-- Multiplying by `1` from `L(A)` to `L(A)` gives the identity matrix `1`. -/
theorem mulMatrix_one_self (A : TauCeti.Divisor k F)
    (h1 : (1 : F) ∈ TauCeti.riemannRochSpace (A - A)) :
    C.mulMatrix A A h1 = 1 := by
  have hid : mulLinearMap A A h1 = LinearMap.id := by
    ext x
    simp [mulLinearMap]
  rw [mulMatrix_def, hid, LinearMap.toMatrix_id]

/-- For `A ≤ B`, the inclusion matrix `1_{B, A}` has trivial right kernel (`mulVec` injective). -/
theorem mulMatrix_one_injective {A B : TauCeti.Divisor k F}
    (h1 : (1 : F) ∈ TauCeti.riemannRochSpace (B - A)) :
    Function.Injective (C.mulMatrix A B h1).mulVec := by
  intro u v huv
  have hdiff : C.mulMatrix A B h1 *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hval := C.evalCoord_mulMatrix_mulVec A B h1 (u - v)
  rw [hdiff, C.evalCoord_zero, ZeroMemClass.coe_zero, one_mul] at hval
  have hsub0 : C.evalCoord A (u - v) = 0 := Subtype.ext hval.symm
  have huv0 : u - v = 0 := by
    have := congrArg (C.coordVec A) hsub0
    rwa [C.coordVec_evalCoord, C.coordVec_def, map_zero] at this
  exact sub_eq_zero.mp huv0

/-- Exact kernel characterization of `mulMatrix` for `1_{B, A}`: `w ∈ range (1_{B, A})` iff
`β_B · w ∈ L(A)`. -/
theorem mem_range_mulMatrix_one_iff {A B : TauCeti.Divisor k F}
    (h1 : (1 : F) ∈ TauCeti.riemannRochSpace (B - A)) (w : Fin B.dim → k) :
    w ∈ LinearMap.range (C.mulMatrix A B h1).mulVecLin ↔
      (C.evalCoord B w : F) ∈ TauCeti.riemannRochSpace A := by
  constructor
  · rintro ⟨u, hu⟩
    have hval := C.evalCoord_mulMatrix_mulVec A B h1 u
    rw [Matrix.mulVecLin_apply] at hu
    rw [hu, one_mul] at hval
    rw [hval]
    exact (C.evalCoord A u).2
  · intro hwA
    refine ⟨C.coordVec A ⟨(C.evalCoord B w : F), hwA⟩, ?_⟩
    rw [Matrix.mulVecLin_apply, C.mulMatrix_mulVec_coordVec]
    have hsub : mulLinearMap A B h1 ⟨(C.evalCoord B w : F), hwA⟩ = C.evalCoord B w := by
      ext
      simp
    rw [hsub, C.coordVec_evalCoord]

/-! ### Interpolation matrix `M` -/

/-- The `n × ℓ(G + ρ P_∞)` interpolation matrix `M` whose `j`-th column evaluates the `j`-th
basis vector of `L(G + ρ P_∞)` at `P_0, …, P_{n-1}`. -/
noncomputable def interpMatrix (ρ : ℤ) :
    Matrix (Fin n) (Fin (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).dim) k :=
  Matrix.of fun i j ↦
    C.evalWord (C.rrBasis (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) j).1 i

/-- Definitional entry formula for `PointedGoppaCode.interpMatrix`. -/
@[simp]
theorem interpMatrix_apply (ρ : ℤ) (i : Fin n)
    (j : Fin (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).dim) :
    C.interpMatrix ρ i j =
      C.evalWord (C.rrBasis (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) j).1 i := (rfl)

private lemma evalWord_sum_smul {A : TauCeti.Divisor k F}
    (hA : ∀ i : Fin n, A.coeff (C.places i) = 0)
    {ι : Type*} (s : Finset ι) (c : ι → k) (f : ι → TauCeti.riemannRochSpace A) (i : Fin n) :
    C.evalWord (∑ j ∈ s, c j • (f j : F)) i = ∑ j ∈ s, c j * C.evalWord (f j : F) i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, C.evalWord_zero, Pi.zero_apply]
  | insert a s ha ih =>
    have hmem_a : c a • (f a : F) ∈ (C.places i).integers := by
      rw [Algebra.smul_def]
      exact mul_mem ((C.places i).algebraMap_mem_integers (c a))
        (TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hA i) (f a).2)
    have hmem_s : (∑ j ∈ s, c j • (f j : F)) ∈ (C.places i).integers :=
      sum_mem fun j _ ↦ by
        rw [Algebra.smul_def]
        exact mul_mem ((C.places i).algebraMap_mem_integers (c j))
          (TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hA i) (f j).2)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, C.evalWord_add_apply hmem_a hmem_s,
      C.evalWord_smul_apply (c a)
        (TauCeti.Divisor.mem_integers_of_mem_riemannRochSpace (hA i) (f a).2),
      ih]

private lemma coeff_divisorG_add_zsmul_inftyPlace' (ρ : ℤ) (i : Fin n) :
    (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).coeff (C.places i) = 0 := by
  rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, C.coeff_divisorG_eq_zero i,
    WeilDivisor.coeff_ofPoint_of_ne (C.places_ne_inftyPlace i), mul_zero, add_zero]

/-- Multiplying `C.interpMatrix ρ` by `z` evaluates `β_H · z` at the places `P_0, …, P_{n-1}`. -/
theorem interpMatrix_mulVec (ρ : ℤ)
    (z : Fin (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).dim → k) :
    C.interpMatrix ρ *ᵥ z =
      C.evalWord (C.evalCoord (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) z).1 := by
  ext i
  rw [Matrix.mulVec, dotProduct, C.evalCoord_eq_sum,
    C.evalWord_sum_smul (C.coeff_divisorG_add_zsmul_inftyPlace' ρ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [interpMatrix_apply, mul_comm]

/-- A solution `z` to `M z = r` yields an `r`-interpolator of degree `ρ` whenever `β_H · z` does not
lie in `L(G + (ρ - 1) P_∞)`. -/
theorem isInterpolator_of_interpMatrix_mulVec {ρ : ℤ} {r : Fin n → k}
    {z : Fin (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).dim → k}
    (hmul : C.interpMatrix ρ *ᵥ z = r)
    (hnot : (C.evalCoord (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) z : F) ∉
      TauCeti.riemannRochSpace (C.divisorG + (ρ - 1) • WeilDivisor.ofPoint C.inftyPlace)) :
    C.IsInterpolator r ρ
      (C.evalCoord (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace) z).1 := by
  rw [C.isInterpolator_def]
  refine ⟨(C.evalCoord _ z).2, hnot, fun i ↦ ?_⟩
  rw [← C.interpMatrix_mulVec ρ z, hmul]

/-- Whenever `ρ ≥ n - γ + 2g - 1`, `M z = r` admits a solution `z` for every `r : Fin n → k`. -/
theorem exists_interpMatrix_mulVec_eq {ρ : ℤ}
    (hρ : (n : ℤ) - C.gamma + 2 * (C.genus : ℤ) - 1 ≤ ρ) (r : Fin n → k) :
    ∃ z : Fin (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace).dim → k,
      C.interpMatrix ρ *ᵥ z = r := by
  set H : TauCeti.Divisor k F := C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace
  have hHcoeff : ∀ i : Fin n, H.coeff (C.places i) = 0 :=
    C.coeff_divisorG_add_zsmul_inftyPlace' ρ
  let φ : TauCeti.riemannRochSpace H →ₗ[k] (Fin n → k) :=
    TauCeti.Divisor.goppaEvalLinearMap C.places_degree_eq_one hHcoeff
  have hdegH : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree H := by
    rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
      TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one, Nat.cast_one, mul_one,
      ← C.gamma_def, ← C.genus_def]
    omega
  have hdegHD : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree (H - C.evalDivisor) := by
    rw [TauCeti.Divisor.degree_sub, C.degree_evalDivisor, TauCeti.Divisor.degree_add,
      TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, C.inftyPlace_degree_eq_one,
      Nat.cast_one, mul_one, ← C.gamma_def, ← C.genus_def]
    omega
  have hdimH :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegH
  have hdimHD :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      C.isFunctionField C.isIntegrallyClosedIn hdegHD
  have hrange_fin : (Module.finrank k (LinearMap.range φ) : ℤ) = n := by
    rw [← TauCeti.Divisor.goppaEvalCode_def C.places_degree_eq_one hHcoeff,
      TauCeti.Divisor.intCast_finrank_goppaEvalCode C.isFunctionField C.places_injective
        C.places_degree_eq_one hHcoeff,
      ← C.evalDivisor_def, hdimH, hdimHD, TauCeti.Divisor.degree_sub, C.degree_evalDivisor]
    ring
  have htop : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact_mod_cast hrange_fin
  obtain ⟨R, hR⟩ := LinearMap.range_eq_top.mp htop r
  refine ⟨C.coordVec H R, ?_⟩
  rw [C.interpMatrix_mulVec, C.evalCoord_coordVec]
  ext i
  rw [C.evalWord_apply_of_mem_riemannRochSpace (hHcoeff i) R.2, C.evalAt_def,
    ← TauCeti.Divisor.goppaEvalLinearMap_apply C.places_degree_eq_one hHcoeff R]
  exact congr_fun hR i

end BasesAndMulMatrix

/-! ### Linearized key-equation problem and special solution -/

section LinearizedProblem

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

/-- Residual `φ_t - ∑_{j ≤ min(t, s - 1)} binom(t, j) ψ_j R^{t - j}` of the `t`-th linearized
key equation (`t` represented as `t.1 + 1` for `t : Fin l`). -/
noncomputable def keyEqResidual (s l : ℕ) (lam ρ : ℤ) (R : F) (t : Fin l)
    (φ : ∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1)))
    (ψ : ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) : F :=
  (φ t : F) - ∑ j : Fin s,
    if j.1 ≤ t.1 + 1 then
      (Nat.choose (t.1 + 1) j.1 : k) • ((ψ j : F) * R ^ (t.1 + 1 - j.1))
    else 0

/-- Definitional formula for `PointedGoppaCode.keyEqResidual`. -/
theorem keyEqResidual_def (s l : ℕ) (lam ρ : ℤ) (R : F) (t : Fin l)
    (φ : ∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1)))
    (ψ : ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) :
    C.keyEqResidual s l lam ρ R t φ ψ =
      (φ t : F) - ∑ j : Fin s,
        if j.1 ≤ t.1 + 1 then
          (Nat.choose (t.1 + 1) j.1 : k) • ((ψ j : F) * R ^ (t.1 + 1 - j.1))
        else 0 := (rfl)

private lemma keyEqResidual_add (s l : ℕ) (lam ρ : ℤ) (R : F) (t : Fin l)
    (φ₁ φ₂ : ∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1)))
    (ψ₁ ψ₂ : ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) :
    C.keyEqResidual s l lam ρ R t (φ₁ + φ₂) (ψ₁ + ψ₂) =
      C.keyEqResidual s l lam ρ R t φ₁ ψ₁ + C.keyEqResidual s l lam ρ R t φ₂ ψ₂ := by
  simp only [keyEqResidual_def, Pi.add_apply, Submodule.coe_add]
  have hsum : ∑ j : Fin s,
      (if j.1 ≤ t.1 + 1 then
        (Nat.choose (t.1 + 1) j.1 : k) • (((ψ₁ j : F) + (ψ₂ j : F)) * R ^ (t.1 + 1 - j.1))
      else 0) =
      ∑ j : Fin s,
        ((if j.1 ≤ t.1 + 1 then
          (Nat.choose (t.1 + 1) j.1 : k) • ((ψ₁ j : F) * R ^ (t.1 + 1 - j.1))
        else 0) +
        (if j.1 ≤ t.1 + 1 then
          (Nat.choose (t.1 + 1) j.1 : k) • ((ψ₂ j : F) * R ^ (t.1 + 1 - j.1))
        else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [add_mul, smul_add]
    · rw [add_zero]
  rw [hsum, Finset.sum_add_distrib]
  ring

private lemma keyEqResidual_smul (s l : ℕ) (lam ρ : ℤ) (R : F) (t : Fin l) (c : k)
    (φ : ∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1)))
    (ψ : ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) :
    C.keyEqResidual s l lam ρ R t (c • φ) (c • ψ) =
      c • C.keyEqResidual s l lam ρ R t φ ψ := by
  simp only [keyEqResidual_def, Pi.smul_apply, SetLike.val_smul, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [Algebra.smul_def, map_natCast]
    ring
  · simp

private lemma keyEqResidual_zero (s l : ℕ) (lam ρ : ℤ) (R : F) (t : Fin l) :
    C.keyEqResidual s l lam ρ R t 0 0 = 0 := by
  simp [keyEqResidual_def]

/-- The `k`-linear subspace of all tuples `(φ, ψ)` solving the homogeneous linearized key
equations (`0` included). -/
noncomputable def LinearizedKeyEqSpace (s l : ℕ) (lam ρ : ℤ) (R : F) :
    Submodule k
      ((∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
        ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) where
  carrier := {p | ∀ t : Fin l,
    (t.1 + 1 < s → C.keyEqResidual s l lam ρ R t p.1 p.2 = 0) ∧
    (s ≤ t.1 + 1 → C.keyEqResidual s l lam ρ R t p.1 p.2 ∈
      TauCeti.riemannRochSpace (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor))}
  zero_mem' t := ⟨fun _ ↦ C.keyEqResidual_zero s l lam ρ R t,
    fun _ ↦ by
      change C.keyEqResidual s l lam ρ R t 0 0 ∈ _
      rw [C.keyEqResidual_zero]
      exact Submodule.zero_mem _⟩
  add_mem' {p q} hp hq t := ⟨fun hlt ↦ by
    rw [Prod.fst_add, Prod.snd_add, C.keyEqResidual_add, (hp t).1 hlt, (hq t).1 hlt, add_zero],
    fun hge ↦ by
      rw [Prod.fst_add, Prod.snd_add, C.keyEqResidual_add]
      exact (TauCeti.riemannRochSpace _).add_mem ((hp t).2 hge) ((hq t).2 hge)⟩
  smul_mem' c p hp t := ⟨fun hlt ↦ by
    change C.keyEqResidual s l lam ρ R t (c • p.1) (c • p.2) = 0
    rw [C.keyEqResidual_smul, (hp t).1 hlt, smul_zero],
    fun hge ↦ by
      change C.keyEqResidual s l lam ρ R t (c • p.1) (c • p.2) ∈ _
      rw [C.keyEqResidual_smul]
      exact (TauCeti.riemannRochSpace _).smul_mem c ((hp t).2 hge)⟩

@[simp]
theorem mem_linearizedKeyEqSpace_iff (s l : ℕ) (lam ρ : ℤ) (R : F)
    (p : (∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) :
    p ∈ C.LinearizedKeyEqSpace s l lam ρ R ↔
      ∀ t : Fin l,
        (t.1 + 1 < s → C.keyEqResidual s l lam ρ R t p.1 p.2 = 0) ∧
        (s ≤ t.1 + 1 → C.keyEqResidual s l lam ρ R t p.1 p.2 ∈
          TauCeti.riemannRochSpace (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor)) :=
  (Iff.rfl)

/-- A nonzero element `(φ, ψ)` of `LinearizedKeyEqSpace` is a linearized key-equation solution. -/
def IsLinearizedKeyEqSolution (s l : ℕ) (lam ρ : ℤ) (R : F)
    (p : (∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) : Prop :=
  p ∈ C.LinearizedKeyEqSpace s l lam ρ R ∧ p ≠ 0

/-- Definitional characterization of `PointedGoppaCode.IsLinearizedKeyEqSolution`. -/
theorem isLinearizedKeyEqSolution_def (s l : ℕ) (lam ρ : ℤ) (R : F)
    (p : (∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) :
    C.IsLinearizedKeyEqSolution s l lam ρ R p ↔
      p ∈ C.LinearizedKeyEqSpace s l lam ρ R ∧ p ≠ 0 := (Iff.rfl)

private lemma vDivisor_mono_lam {lam' lam : ℤ} (hlam : lam' ≤ lam) (t : ℕ) :
    C.vDivisor lam' t ≤ C.vDivisor lam t := by
  simp only [vDivisor_def]
  exact add_le_add_left
    (smul_le_smul_of_nonneg_right hlam (WeilDivisor.ofPoint_nonneg C.inftyPlace)) _

private lemma wDivisor_mono_lam {lam' lam : ℤ} (hlam : lam' ≤ lam) (ρ : ℤ) (j : ℕ) :
    C.wDivisor lam' ρ j ≤ C.wDivisor lam ρ j := by
  simp only [wDivisor_def]
  exact add_le_add_left
    (smul_le_smul_of_nonneg_right hlam (WeilDivisor.ofPoint_nonneg C.inftyPlace))
    ((j : ℤ) • (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace - C.evalDivisor))

private lemma qDivisor_mono_lam {lam' lam : ℤ} (hlam : lam' ≤ lam) (ρ : ℤ) (t : ℕ) :
    C.qDivisor lam' ρ t ≤ C.qDivisor lam ρ t := by
  simp only [qDivisor_def]
  exact add_le_add_left
    (smul_le_smul_of_nonneg_right hlam (WeilDivisor.ofPoint_nonneg C.inftyPlace))
    ((t : ℤ) • (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))

/-- The special solution `(φ_t = Λ f ^ t, ψ_j = Λ (f - R) ^ j)` of the linearized key equations
associated to a decoding solution `(f, e)`, an interpolator `R` of degree `ρ ≥ 0`, and an error
locator `Λ` of degree `lam' ≤ lam`. -/
noncomputable def specialSolution {r e : Fin n → k} {s l : ℕ} {lam' lam ρ : ℤ} {Λ f R : F}
    (hρ : 0 ≤ ρ) (hsol : C.IsDecodingSolution r f e) (hR : C.IsInterpolator r ρ R)
    (hlam : lam' ≤ lam) (hΛ : C.IsErrorLocator e s lam' Λ) :
    (∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1) :=
  (fun t ↦ ⟨Λ * f ^ (t.1 + 1),
    TauCeti.riemannRochSpace_mono (C.vDivisor_mono_lam hlam (t.1 + 1))
      (C.mul_pow_mem_vDivisor hΛ ((C.isDecodingSolution_def r f e).mp hsol).1 (t.1 + 1))⟩,
   fun j ↦ ⟨Λ * (f - R) ^ j.1, by
    obtain ⟨hfG, hr_eq⟩ := (C.isDecodingSolution_def r f e).mp hsol
    have hmem := (C.mul_sub_pow_mul_pow_mem hρ hfG (hr_eq ▸ hR) hΛ (le_refl j.1)).1 j.2
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_smul, add_zero] at hmem
    exact TauCeti.riemannRochSpace_mono (C.wDivisor_mono_lam hlam ρ j.1) hmem⟩)

/-- For `1 ≤ s` and `0 ≤ ρ`, `C.specialSolution` satisfies `IsLinearizedKeyEqSolution`. -/
theorem specialSolution_isLinearizedKeyEqSolution {r e : Fin n → k} {s l : ℕ}
    {lam' lam ρ : ℤ} {Λ f R : F} (hs : 1 ≤ s) (hρ : 0 ≤ ρ)
    (hsol : C.IsDecodingSolution r f e) (hR : C.IsInterpolator r ρ R)
    (hlam : lam' ≤ lam) (hΛ : C.IsErrorLocator e s lam' Λ) :
    C.IsLinearizedKeyEqSolution s l lam ρ R
      (C.specialSolution (l := l) hρ hsol hR hlam hΛ) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hsum_eq :
        (∑ j : Fin s,
          if j.1 ≤ t.1 + 1 then
            (Nat.choose (t.1 + 1) j.1 : k) • (Λ * (f - R) ^ j.1 * R ^ (t.1 + 1 - j.1))
          else 0) =
        ∑ j ∈ Finset.range (min (t.1 + 1) (s - 1) + 1),
          (Nat.choose (t.1 + 1) j : k) • (Λ * (f - R) ^ j * R ^ (t.1 + 1 - j)) := by
      let g : ℕ → F := fun j ↦
        (Nat.choose (t.1 + 1) j : k) • (Λ * (f - R) ^ j * R ^ (t.1 + 1 - j))
      change (∑ j : Fin s, if j.1 ≤ t.1 + 1 then g j.1 else 0) =
        ∑ j ∈ Finset.range (min (t.1 + 1) (s - 1) + 1), g j
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ t.1 + 1 then g j else 0),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hres : C.keyEqResidual s l lam ρ R t
        (C.specialSolution (l := l) hρ hsol hR hlam hΛ).1
        (C.specialSolution (l := l) hρ hsol hR hlam hΛ).2 =
        Λ * f ^ (t.1 + 1) - ∑ j ∈ Finset.range (min (t.1 + 1) (s - 1) + 1),
          (Nat.choose (t.1 + 1) j : k) • (Λ * (f - R) ^ j * R ^ (t.1 + 1 - j)) := by
      simp only [keyEqResidual_def, specialSolution, ← hsum_eq]
    have hke := C.key_equations_of_isDecodingSolution hρ (Nat.succ_pos t.1) hsol hR hΛ
    rw [hres]
    refine ⟨fun hlt ↦ hke.1 (by omega), fun hge ↦ ?_⟩
    exact TauCeti.riemannRochSpace_mono (sub_le_sub_right (C.qDivisor_mono_lam hlam ρ (t.1 + 1)) _)
      (hke.2 hge)
  · intro hp0
    have h0 : ((C.specialSolution (l := l) hρ hsol hR hlam hΛ).2 ⟨0, hs⟩ : F) = 0 := by
      have := congrArg (fun p ↦ (p.2 ⟨0, hs⟩ : F)) hp0
      simpa using this
    simp only [specialSolution, pow_zero, mul_one] at h0
    exact C.isErrorLocator_ne_zero hΛ h0

end LinearizedProblem

/-! ### Explicit linear system `U` (`Lemma 4.2` and `Corollary 4.3`) -/

section MatrixU

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

/-- Column index type for `mat U_t` and `mat U`: `Fin ℓ` blocks of `L(V_{t+1})` coordinates
followed by `Fin s` blocks of `L(W_j)` coordinates. -/
abbrev ColIndex (s l : ℕ) (lam ρ : ℤ) : Type :=
  (Σ t : Fin l, Fin (C.vDivisor lam (t.1 + 1)).dim) ⊕
    (Σ j : Fin s, Fin (C.wDivisor lam ρ j.1).dim)

/-- Total column count `ν = ∑_{t=1}^ℓ ℓ(V_t) + ∑_{j=0}^{s-1} ℓ(W_j)` of `mat U`. -/
noncomputable def systemCols (s l : ℕ) (lam ρ : ℤ) : ℕ :=
  (∑ t : Fin l, (C.vDivisor lam (t.1 + 1)).dim) +
    (∑ j : Fin s, (C.wDivisor lam ρ j.1).dim)

/-- Definitional formula for `PointedGoppaCode.systemCols`. -/
theorem systemCols_def (s l : ℕ) (lam ρ : ℤ) :
    C.systemCols s l lam ρ =
      (∑ t : Fin l, (C.vDivisor lam (t.1 + 1)).dim) +
        (∑ j : Fin s, (C.wDivisor lam ρ j.1).dim) := (rfl)

/-- Cardinality of `ColIndex` equals `systemCols`. -/
theorem card_colIndex (s l : ℕ) (lam ρ : ℤ) :
    Fintype.card (C.ColIndex s l lam ρ) = C.systemCols s l lam ρ := by
  simp [ColIndex, systemCols_def]

/-- Linear equivalence packing candidate tuples `(φ, ψ)` into coordinate vectors
`ColIndex C s l lam ρ → k`. -/
noncomputable def packVecEquiv (s l : ℕ) (lam ρ : ℤ) :
    ((∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
        ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) ≃ₗ[k]
      (C.ColIndex s l lam ρ → k) where
  toFun p
    | Sum.inl ⟨r, b⟩ => C.coordVec (C.vDivisor lam (r.1 + 1)) (p.1 r) b
    | Sum.inr ⟨j, b⟩ => C.coordVec (C.wDivisor lam ρ j.1) (p.2 j) b
  invFun u :=
    (fun r ↦ C.evalCoord (C.vDivisor lam (r.1 + 1)) fun b ↦ u (Sum.inl ⟨r, b⟩),
     fun j ↦ C.evalCoord (C.wDivisor lam ρ j.1) fun b ↦ u (Sum.inr ⟨j, b⟩))
  map_add' p q := funext fun
    | Sum.inl ⟨r, b⟩ => by
      simp [coordVec_def, Pi.add_apply, map_add]
    | Sum.inr ⟨j, b⟩ => by
      simp [coordVec_def, Pi.add_apply, map_add]
  map_smul' c p := funext fun
    | Sum.inl ⟨r, b⟩ => by
      simp [coordVec_def, Pi.smul_apply, map_smul]
    | Sum.inr ⟨j, b⟩ => by
      simp [coordVec_def, Pi.smul_apply, map_smul]
  left_inv p := Prod.ext
    (funext fun r ↦ C.evalCoord_coordVec _ _)
    (funext fun j ↦ C.evalCoord_coordVec _ _)
  right_inv u := funext fun
    | Sum.inl ⟨r, b⟩ => by
      simp [C.coordVec_evalCoord]
    | Sum.inr ⟨j, b⟩ => by
      simp [C.coordVec_evalCoord]

@[simp]
theorem packVecEquiv_apply_inl (s l : ℕ) (lam ρ : ℤ)
    (p : (∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1))
    (r : Fin l) (b : Fin (C.vDivisor lam (r.1 + 1)).dim) :
    C.packVecEquiv s l lam ρ p (Sum.inl ⟨r, b⟩) =
      C.coordVec (C.vDivisor lam (r.1 + 1)) (p.1 r) b := (rfl)

@[simp]
theorem packVecEquiv_apply_inr (s l : ℕ) (lam ρ : ℤ)
    (p : (∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1))
    (j : Fin s) (b : Fin (C.wDivisor lam ρ j.1).dim) :
    C.packVecEquiv s l lam ρ p (Sum.inr ⟨j, b⟩) =
      C.coordVec (C.wDivisor lam ρ j.1) (p.2 j) b := (rfl)

private lemma vDivisor_le_qDivisor {lam ρ : ℤ} (hρ : 0 ≤ ρ) (t : ℕ) :
    C.vDivisor lam t ≤ C.qDivisor lam ρ t := by
  simp only [vDivisor_def, qDivisor_def]
  refine add_le_add_right ?_ (lam • WeilDivisor.ofPoint C.inftyPlace)
  rw [smul_add]
  refine le_add_of_nonneg_right (a := (t : ℤ) • C.divisorG) (WeilDivisor.le_iff.mpr fun P ↦ ?_)
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
  exact mul_nonneg (Int.natCast_nonneg t)
    (mul_nonneg hρ (WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg C.inftyPlace) P))

private lemma one_mem_qDivisor_sub_vDivisor {lam ρ : ℤ} (hρ : 0 ≤ ρ) (t : ℕ) :
    (1 : F) ∈ TauCeti.riemannRochSpace (C.qDivisor lam ρ t - C.vDivisor lam t) :=
  TauCeti.one_mem_riemannRochSpace_iff.mpr (sub_nonneg.mpr (C.vDivisor_le_qDivisor hρ t))

private lemma pow_mem_qDivisor_sub_wDivisor (lam ρ : ℤ) {R : F}
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    {j t : ℕ} (hjt : j ≤ t) :
    R ^ (t - j) ∈ TauCeti.riemannRochSpace (C.qDivisor lam ρ t - C.wDivisor lam ρ j) := by
  set H : TauCeti.Divisor k F := C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace
  have hpow := TauCeti.pow_mem_riemannRochSpace_zsmul hR (t - j)
  have hle : (((t - j : ℕ) : ℤ) • H) ≤ C.qDivisor lam ρ t - C.wDivisor lam ρ j := by
    have htj : (t : ℤ) - (j : ℤ) = ((t - j : ℕ) : ℤ) := by omega
    have hdiv : C.qDivisor lam ρ t - C.wDivisor lam ρ j =
        ((t - j : ℕ) : ℤ) • H + (j : ℤ) • C.evalDivisor := by
      simp only [qDivisor_def, wDivisor_def, H]
      ext P
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
      rw [← htj]
      ring
    rw [hdiv]
    refine le_add_of_nonneg_right (WeilDivisor.le_iff.mpr fun P ↦ ?_)
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
    exact mul_nonneg (Int.natCast_nonneg j) (WeilDivisor.coeff_le_coeff C.evalDivisor_nonneg P)
  exact TauCeti.riemannRochSpace_mono hle hpow

/-- The `ℓ(Q_{t+1}) × ν` block matrix `U_{t+1}` representing the `(t + 1)`-th linearized key
equation (`t : Fin l`, `0 ≤ ρ`). -/
noncomputable def uBlock (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (t : Fin l) : Matrix (Fin (C.qDivisor lam ρ (t.1 + 1)).dim) (C.ColIndex s l lam ρ) k :=
  Matrix.of fun a col ↦
    match col with
    | Sum.inl ⟨r, b⟩ =>
      if h : r = t then
        by
          subst h
          exact C.mulMatrix (C.vDivisor lam (r.1 + 1)) (C.qDivisor lam ρ (r.1 + 1))
            (C.one_mem_qDivisor_sub_vDivisor hρ (r.1 + 1)) a b
      else 0
    | Sum.inr ⟨j, b⟩ =>
      if hjt : j.1 ≤ t.1 + 1 then
        -(Nat.choose (t.1 + 1) j.1 : k) *
          C.mulMatrix (C.wDivisor lam ρ j.1) (C.qDivisor lam ρ (t.1 + 1))
            (C.pow_mem_qDivisor_sub_wDivisor lam ρ hR hjt) a b
      else 0

/-- Expanding `β_{Q_{t+1}} · (U_{t+1} u)` gives the exact `t`-th key-equation residual
`φ_{t+1} - ∑_{j ≤ min(t+1, s-1)} binom(t+1, j) ψ_j R^{t+1-j}`. -/
theorem uBlock_mulVec_packVec (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (t : Fin l)
    (p : (∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) :
    (C.evalCoord (C.qDivisor lam ρ (t.1 + 1))
        (C.uBlock s l lam ρ R hρ hR t *ᵥ C.packVecEquiv s l lam ρ p) : F) =
      C.keyEqResidual s l lam ρ R t p.1 p.2 := by
  have hmul_eq : C.uBlock s l lam ρ R hρ hR t *ᵥ C.packVecEquiv s l lam ρ p =
      (C.mulMatrix (C.vDivisor lam (t.1 + 1)) (C.qDivisor lam ρ (t.1 + 1))
          (C.one_mem_qDivisor_sub_vDivisor hρ (t.1 + 1)) *ᵥ
        C.coordVec (C.vDivisor lam (t.1 + 1)) (p.1 t)) -
      ∑ j : Fin s,
        if hjt : j.1 ≤ t.1 + 1 then
          (Nat.choose (t.1 + 1) j.1 : k) •
            (C.mulMatrix (C.wDivisor lam ρ j.1) (C.qDivisor lam ρ (t.1 + 1))
                (C.pow_mem_qDivisor_sub_wDivisor lam ρ hR hjt) *ᵥ
              C.coordVec (C.wDivisor lam ρ j.1) (p.2 j))
        else 0 := by
    ext a
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
      Pi.sub_apply, Finset.sum_apply]
    have hV : (∑ r : Fin l, ∑ b : Fin (C.vDivisor lam (r.1 + 1)).dim,
        C.uBlock s l lam ρ R hρ hR t a (Sum.inl ⟨r, b⟩) *
          C.packVecEquiv s l lam ρ p (Sum.inl ⟨r, b⟩)) =
        (C.mulMatrix (C.vDivisor lam (t.1 + 1)) (C.qDivisor lam ρ (t.1 + 1))
            (C.one_mem_qDivisor_sub_vDivisor hρ (t.1 + 1)) *ᵥ
          C.coordVec (C.vDivisor lam (t.1 + 1)) (p.1 t)) a := by
      rw [Finset.sum_eq_single t]
      · simp [uBlock, Matrix.mulVec, dotProduct]
      · intro r _ hr
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [uBlock, hr]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    have hW : (∑ j : Fin s, ∑ b : Fin (C.wDivisor lam ρ j.1).dim,
        C.uBlock s l lam ρ R hρ hR t a (Sum.inr ⟨j, b⟩) *
          C.packVecEquiv s l lam ρ p (Sum.inr ⟨j, b⟩)) =
        -(∑ j : Fin s,
          if hjt : j.1 ≤ t.1 + 1 then
            (Nat.choose (t.1 + 1) j.1 : k) *
              (C.mulMatrix (C.wDivisor lam ρ j.1) (C.qDivisor lam ρ (t.1 + 1))
                  (C.pow_mem_qDivisor_sub_wDivisor lam ρ hR hjt) *ᵥ
                C.coordVec (C.wDivisor lam ρ j.1) (p.2 j)) a
          else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjt
      · simp [uBlock, hjt, neg_mul, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct,
          ← Finset.mul_sum, mul_assoc]
      · simp [uBlock, hjt]
    rw [hV, hW, ← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [smul_eq_mul]
  rw [hmul_eq, C.evalCoord_sub, Submodule.coe_sub, C.evalCoord_mulMatrix_mulVec,
    C.evalCoord_coordVec, one_mul, C.evalCoord_def, map_sum, Submodule.coe_sum]
  rw [C.keyEqResidual_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjt
  · rw [← C.evalCoord_def, C.evalCoord_smul, SetLike.val_smul, C.evalCoord_mulMatrix_mulVec,
      C.evalCoord_coordVec, mul_comm (R ^ (t.1 + 1 - j.1))]
  · simp

/-- For any `(φ, ψ)` in `LinearizedKeyEqSpace`, `β_{Q_{t+1}} · (U_{t+1} u)` vanishes for
`t + 1 < s` and lies in `L(Q_{t+1} - s D)` for `s ≤ t + 1`. -/
theorem uBlock_mem_of_mem_linearizedKeyEqSpace (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (t : Fin l)
    {p : (∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)}
    (hp : p ∈ C.LinearizedKeyEqSpace s l lam ρ R) :
    (t.1 + 1 < s →
      (C.evalCoord (C.qDivisor lam ρ (t.1 + 1))
        (C.uBlock s l lam ρ R hρ hR t *ᵥ C.packVecEquiv s l lam ρ p) : F) = 0) ∧
    (s ≤ t.1 + 1 →
      (C.evalCoord (C.qDivisor lam ρ (t.1 + 1))
        (C.uBlock s l lam ρ R hρ hR t *ᵥ C.packVecEquiv s l lam ρ p) : F) ∈
        TauCeti.riemannRochSpace (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor)) := by
  rw [C.uBlock_mulVec_packVec]
  exact (C.mem_linearizedKeyEqSpace_iff s l lam ρ R p).mp hp t

private lemma one_mem_qDivisor_sub_evalDivisor (s : ℕ) (lam ρ : ℤ) (t : ℕ) :
    (1 : F) ∈ TauCeti.riemannRochSpace
      (C.qDivisor lam ρ t - (C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor)) := by
  rw [sub_sub_cancel]
  refine TauCeti.one_mem_riemannRochSpace_iff.mpr (WeilDivisor.le_iff.mpr fun P ↦ ?_)
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
  exact mul_nonneg (Int.natCast_nonneg s) (WeilDivisor.coeff_le_coeff C.evalDivisor_nonneg P)

private lemma qDivisor_sub_le_qDivisor (s : ℕ) (lam ρ : ℤ) (t : ℕ) :
    C.qDivisor lam ρ t - (s : ℤ) • C.evalDivisor ≤ C.qDivisor lam ρ t := by
  refine sub_le_self _ (WeilDivisor.le_iff.mpr fun P ↦ ?_)
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_zsmul]
  exact mul_nonneg (Int.natCast_nonneg s) (WeilDivisor.coeff_le_coeff C.evalDivisor_nonneg P)

/-- Row count of the left kernel block `K_{t+1}` (`ℓ(Q_{t+1})` for `t + 1 < s` and
`ℓ(Q_{t+1}) - ℓ(Q_{t+1} - s D)` for `s ≤ t + 1`). -/
noncomputable def leftKernelRows (s : ℕ) (lam ρ : ℤ) (t : ℕ) : ℕ :=
  if t + 1 < s then (C.qDivisor lam ρ (t + 1)).dim
  else (C.qDivisor lam ρ (t + 1)).dim -
    (C.qDivisor lam ρ (t + 1) - (s : ℤ) • C.evalDivisor).dim

/-- Definitional formula for `PointedGoppaCode.leftKernelRows`. -/
theorem leftKernelRows_def (s : ℕ) (lam ρ : ℤ) (t : ℕ) :
    C.leftKernelRows s lam ρ t =
      if t + 1 < s then (C.qDivisor lam ρ (t + 1)).dim
      else (C.qDivisor lam ρ (t + 1)).dim -
        (C.qDivisor lam ρ (t + 1) - (s : ℤ) • C.evalDivisor).dim := (rfl)

private lemma finrank_ker_inclusionTranspose_eq (s : ℕ) (lam ρ : ℤ) (t : ℕ) :
    Module.finrank k (LinearMap.ker
      (C.mulMatrix (C.qDivisor lam ρ (t + 1) - (s : ℤ) • C.evalDivisor)
        (C.qDivisor lam ρ (t + 1))
        (C.one_mem_qDivisor_sub_evalDivisor s lam ρ (t + 1)))ᵀ.mulVecLin) =
      (C.qDivisor lam ρ (t + 1)).dim -
        (C.qDivisor lam ρ (t + 1) - (s : ℤ) • C.evalDivisor).dim := by
  set Q := C.qDivisor lam ρ (t + 1)
  set Qs := Q - (s : ℤ) • C.evalDivisor
  set M := C.mulMatrix Qs Q (C.one_mem_qDivisor_sub_evalDivisor s lam ρ (t + 1))
  have hMinj : Function.Injective M.mulVec :=
    C.mulMatrix_one_injective (C.one_mem_qDivisor_sub_evalDivisor s lam ρ (t + 1))
  have hMker : LinearMap.ker M.mulVecLin = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.mpr fun v hv ↦ hMinj (hv.trans (Matrix.mulVec_zero M).symm)
  have hMrank_range : Module.finrank k (LinearMap.range M.mulVecLin) = M.rank := by
    rw [Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols]
  have hMnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hMker, finrank_bot, add_zero, hMrank_range, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hMnull
  have hMTnull := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have hMTrank : Module.finrank k (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose]
  rw [hMTrank, hMnull, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hMTnull
  dsimp only [Q, Qs] at hMTnull
  omega

/-- Left kernel matrix `K_{t+1}`: the identity matrix `1_{Q_{t+1}, Q_{t+1}}` when `t + 1 < s`,
and a basis matrix for the left kernel of `1_{Q_{t+1}, Q_{t+1} - s D}` when `s ≤ t + 1`. -/
noncomputable def leftKernelBlock (s : ℕ) {l : ℕ} (lam ρ : ℤ) (t : Fin l) :
    Matrix (Fin (C.leftKernelRows s lam ρ t.1)) (Fin (C.qDivisor lam ρ (t.1 + 1)).dim) k :=
  if h : t.1 + 1 < s then
    Matrix.reindex (finCongr (by simp [leftKernelRows_def, h])) (Equiv.refl _)
      (1 : Matrix (Fin (C.qDivisor lam ρ (t.1 + 1)).dim)
        (Fin (C.qDivisor lam ρ (t.1 + 1)).dim) k)
  else
    let M := C.mulMatrix (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor)
      (C.qDivisor lam ρ (t.1 + 1)) (C.one_mem_qDivisor_sub_evalDivisor s lam ρ (t.1 + 1))
    let b := Module.finBasisOfFinrankEq k (LinearMap.ker Mᵀ.mulVecLin)
      ((C.finrank_ker_inclusionTranspose_eq s lam ρ t.1).trans
        (by simp [leftKernelRows_def, h]))
    Matrix.of fun i a ↦ (b i : Fin (C.qDivisor lam ρ (t.1 + 1)).dim → k) a

/-- Exact kernel characterization for `K_{t+1}`: `K_{t+1} v = 0` iff `β_{Q_{t+1}} · v` is `0`
(for `t + 1 < s`) or lies in `L(Q_{t+1} - s D)` (for `s ≤ t + 1`). -/
theorem leftKernelBlock_mulVec_eq_zero_iff (s l : ℕ) (lam ρ : ℤ) (t : Fin l)
    (v : Fin (C.qDivisor lam ρ (t.1 + 1)).dim → k) :
    C.leftKernelBlock s lam ρ t *ᵥ v = 0 ↔
      (t.1 + 1 < s → (C.evalCoord (C.qDivisor lam ρ (t.1 + 1)) v : F) = 0) ∧
      (s ≤ t.1 + 1 → (C.evalCoord (C.qDivisor lam ρ (t.1 + 1)) v : F) ∈
        TauCeti.riemannRochSpace (C.qDivisor lam ρ (t.1 + 1) - (s : ℤ) • C.evalDivisor)) := by
  by_cases h : t.1 + 1 < s
  · have hK : ∀ w, C.leftKernelBlock s lam ρ t *ᵥ w = 0 ↔ w = 0 := fun w ↦ by
      dsimp only [leftKernelBlock]
      split_ifs
      constructor
      · intro hw
        ext a
        have ha := congrFun hw (finCongr (by simp [leftKernelRows_def, h]) a)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single a] at ha
        · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at ha
          change (1 : Matrix (Fin (C.qDivisor lam ρ (t.1 + 1)).dim)
            (Fin (C.qDivisor lam ρ (t.1 + 1)).dim) k) a a * w a = 0 at ha
          simpa using ha
        · intro b hba
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          change (1 : Matrix (Fin (C.qDivisor lam ρ (t.1 + 1)).dim)
            (Fin (C.qDivisor lam ρ (t.1 + 1)).dim) k) a b * w b = 0
          simp [Matrix.one_apply_ne (Ne.symm hba)]
      · rintro rfl
        exact Matrix.mulVec_zero _
    rw [hK]
    constructor
    · rintro rfl
      refine ⟨fun _ ↦ by simp, fun hge ↦ absurd h (not_lt.mpr hge)⟩
    · intro hv
      have h0 := hv.1 h
      have hcoord0 : C.evalCoord (C.qDivisor lam ρ (t.1 + 1)) v = 0 := Subtype.ext h0
      have := congrArg (C.coordVec (C.qDivisor lam ρ (t.1 + 1))) hcoord0
      rw [C.coordVec_evalCoord, C.coordVec_def, map_zero] at this
      exact this
  · have hge : s ≤ t.1 + 1 := Nat.le_of_not_lt h
    set Q := C.qDivisor lam ρ (t.1 + 1)
    set Qs := Q - (s : ℤ) • C.evalDivisor
    set M := C.mulMatrix Qs Q (C.one_mem_qDivisor_sub_evalDivisor s lam ρ (t.1 + 1))
    set hfin : Module.finrank k (LinearMap.ker Mᵀ.mulVecLin) = C.leftKernelRows s lam ρ t.1 :=
      (C.finrank_ker_inclusionTranspose_eq s lam ρ t.1).trans (by simp [leftKernelRows_def, h])
    set b := Module.finBasisOfFinrankEq k (LinearMap.ker Mᵀ.mulVecLin) hfin
    set K : Matrix (Fin (C.leftKernelRows s lam ρ t.1)) (Fin Q.dim) k :=
      Matrix.of fun i a ↦ (b i : Fin Q.dim → k) a
    have hKeq : C.leftKernelBlock s lam ρ t = K := by
      dsimp only [leftKernelBlock]
      split_ifs
      rfl
    have hKM : K * M = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have hbi : Mᵀ.mulVecLin (b i : Fin Q.dim → k) = 0 :=
        LinearMap.mem_ker.mp (b i).2
      have hcol := congrFun hbi j
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hcol
      rw [← hcol]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [K, Matrix.of_apply, Matrix.transpose_apply, mul_comm]
    have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker K.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hKM, Matrix.zero_mulVec]
    have hli : LinearIndependent k K.row := by
      have hsub : K.row = (Submodule.subtype (LinearMap.ker Mᵀ.mulVecLin)) ∘ b := rfl
      rw [hsub]
      exact ((Submodule.subtype _).linearIndependent_iff_of_injOn
        (fun _ _ _ _ heq ↦ Subtype.ext heq)).mpr b.linearIndependent
    have hKrank : K.rank = C.leftKernelRows s lam ρ t.1 := by
      simpa using hli.rank_matrix
    have hKrange : Module.finrank k (LinearMap.range K.mulVecLin) =
        C.leftKernelRows s lam ρ t.1 := by
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hKrank]
    have hKnull := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
    rw [hKrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hKnull
    have hdim_le : Qs.dim ≤ Q.dim :=
      TauCeti.Divisor.dim_mono C.isFunctionField (C.qDivisor_sub_le_qDivisor s lam ρ (t.1 + 1))
    have hrows : C.leftKernelRows s lam ρ t.1 = Q.dim - Qs.dim := by
      simp [leftKernelRows_def, h, Q, Qs]
    have hKker_fin : Module.finrank k (LinearMap.ker K.mulVecLin) = Qs.dim := by
      omega
    have hMinj : Function.Injective M.mulVec :=
      C.mulMatrix_one_injective (C.one_mem_qDivisor_sub_evalDivisor s lam ρ (t.1 + 1))
    have hMker : LinearMap.ker M.mulVecLin = ⊥ :=
      Matrix.ker_mulVecLin_eq_bot_iff.mpr fun u hu ↦ hMinj (hu.trans (Matrix.mulVec_zero M).symm)
    have hMnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hMker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hMnull
    have hker_eq : LinearMap.range M.mulVecLin = LinearMap.ker K.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle (hMnull.trans hKker_fin.symm)
    rw [hKeq, ← Matrix.mulVecLin_apply K, ← LinearMap.mem_ker, ← hker_eq,
      C.mem_range_mulMatrix_one_iff]
    exact ⟨fun hv ↦ ⟨fun hlt ↦ absurd hlt h, fun _ ↦ hv⟩, fun hv ↦ hv.2 hge⟩

/-- Row index type of the global system matrix `mat U`: vertical stacking of `Fin l` blocks
`K_{t+1} U_{t+1}`. -/
abbrev RowIndex (s l : ℕ) (lam ρ : ℤ) : Type :=
  Σ t : Fin l, Fin (C.leftKernelRows s lam ρ t.1)

/-- Total row count `ε = ∑_{t=1}^{s-1} ℓ(Q_t) + ∑_{t=s}^ℓ (ℓ(Q_t) - ℓ(Q_t - s D))` of `mat U`. -/
noncomputable def systemRows (s l : ℕ) (lam ρ : ℤ) : ℕ :=
  ∑ t : Fin l, C.leftKernelRows s lam ρ t.1

/-- Definitional formula for `PointedGoppaCode.systemRows`. -/
theorem systemRows_def (s l : ℕ) (lam ρ : ℤ) :
    C.systemRows s l lam ρ = ∑ t : Fin l, C.leftKernelRows s lam ρ t.1 := (rfl)

/-- Cardinality of `RowIndex` equals `systemRows`. -/
theorem card_rowIndex (s l : ℕ) (lam ρ : ℤ) :
    Fintype.card (C.RowIndex s l lam ρ) = C.systemRows s l lam ρ := by
  simp [RowIndex, systemRows_def]

/-- The global `ε × ν` matrix `mat U` stacked vertically from `K_{t+1} * U_{t+1}` (`t : Fin l`). -/
noncomputable def systemMatrix (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace)) :
    Matrix (C.RowIndex s l lam ρ) (C.ColIndex s l lam ρ) k :=
  Matrix.of fun row col ↦
    (C.leftKernelBlock s lam ρ row.1 * C.uBlock s l lam ρ R hρ hR row.1) row.2 col

/-- Block-row action of `mat U`: the `t`-th row block of `mat U *ᵥ u` equals
`K_{t+1} *ᵥ (U_{t+1} *ᵥ u)`. -/
theorem systemMatrix_mulVec_apply (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (u : C.ColIndex s l lam ρ → k) (t : Fin l)
    (i : Fin (C.leftKernelRows s lam ρ t.1)) :
    (C.systemMatrix s l lam ρ R hρ hR *ᵥ u) ⟨t, i⟩ =
      (C.leftKernelBlock s lam ρ t *ᵥ (C.uBlock s l lam ρ R hρ hR t *ᵥ u)) i := by
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Exact kernel characterization: a packed vector `packVecEquiv p` lies in `ker U` if and only
if `p ∈ LinearizedKeyEqSpace`. -/
theorem systemMatrix_mulVec_packVec_eq_zero_iff (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (p : (∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)) :
    C.systemMatrix s l lam ρ R hρ hR *ᵥ C.packVecEquiv s l lam ρ p = 0 ↔
      p ∈ C.LinearizedKeyEqSpace s l lam ρ R := by
  rw [funext_iff, C.mem_linearizedKeyEqSpace_iff]
  constructor
  · intro hu t
    have ht : C.leftKernelBlock s lam ρ t *ᵥ
        (C.uBlock s l lam ρ R hρ hR t *ᵥ C.packVecEquiv s l lam ρ p) = 0 := by
      ext i
      have hti := hu ⟨t, i⟩
      simp only [Pi.zero_apply] at hti ⊢
      rwa [← C.systemMatrix_mulVec_apply]
    have hker := (C.leftKernelBlock_mulVec_eq_zero_iff s l lam ρ t
      (C.uBlock s l lam ρ R hρ hR t *ᵥ C.packVecEquiv s l lam ρ p)).mp ht
    simpa only [C.uBlock_mulVec_packVec] using hker
  · rintro hp ⟨t, i⟩
    rw [C.systemMatrix_mulVec_apply, Pi.zero_apply]
    have hker : C.leftKernelBlock s lam ρ t *ᵥ
        (C.uBlock s l lam ρ R hρ hR t *ᵥ C.packVecEquiv s l lam ρ p) = 0 :=
      (C.leftKernelBlock_mulVec_eq_zero_iff s l lam ρ t _).mpr (by
        simpa only [C.uBlock_mulVec_packVec] using hp t)
    exact congrFun hker i

/-- Forward direction: every element of `LinearizedKeyEqSpace` satisfies `mat U *ᵥ u = 0`. -/
theorem systemMatrix_mulVec_packVec_eq_zero (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    {p : (∀ r : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (r.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)}
    (hp : p ∈ C.LinearizedKeyEqSpace s l lam ρ R) :
    C.systemMatrix s l lam ρ R hρ hR *ᵥ C.packVecEquiv s l lam ρ p = 0 :=
  (C.systemMatrix_mulVec_packVec_eq_zero_iff s l lam ρ R hρ hR p).mpr hp

/-- Linear isomorphism between the linearized key-equation solution space `LinearizedKeyEqSpace`
and the right kernel `ker (U.mulVecLin)`. -/
noncomputable def linearizedKeyEqEquivKer (s l : ℕ) (lam ρ : ℤ) (R : F) (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace)) :
    C.LinearizedKeyEqSpace s l lam ρ R ≃ₗ[k]
      LinearMap.ker (C.systemMatrix s l lam ρ R hρ hR).mulVecLin where
  toFun p := ⟨C.packVecEquiv s l lam ρ p.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      C.systemMatrix_mulVec_packVec_eq_zero_iff s l lam ρ R hρ hR]
    exact p.2⟩
  invFun u := ⟨(C.packVecEquiv s l lam ρ).symm u.1, by
    rw [← C.systemMatrix_mulVec_packVec_eq_zero_iff s l lam ρ R hρ hR,
      LinearEquiv.apply_symm_apply]
    exact LinearMap.mem_ker.mp u.2⟩
  map_add' p q := Subtype.ext ((C.packVecEquiv s l lam ρ).map_add p.1 q.1)
  map_smul' c p := Subtype.ext ((C.packVecEquiv s l lam ρ).map_smul c p.1)
  left_inv p := Subtype.ext ((C.packVecEquiv s l lam ρ).symm_apply_apply p.1)
  right_inv u := Subtype.ext ((C.packVecEquiv s l lam ρ).apply_symm_apply u.1)

/-- Equality of dimensions `dim_k LinearizedKeyEqSpace = dim_k ker U`. -/
theorem finrank_linearizedKeyEqSpace_eq_finrank_ker (s l : ℕ) (lam ρ : ℤ) (R : F)
    (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace)) :
    Module.finrank k (C.LinearizedKeyEqSpace s l lam ρ R) =
      Module.finrank k (LinearMap.ker (C.systemMatrix s l lam ρ R hρ hR).mulVecLin) :=
  (C.linearizedKeyEqEquivKer s l lam ρ R hρ hR).finrank_eq

/-- Whenever `ν > ε + 1` (`systemRows + 1 < systemCols`), `U u = 0` and the linearized key-equation
space have at least two linearly independent solutions. -/
theorem two_le_finrank_linearizedKeyEqSpace_of_rows_lt (s l : ℕ) (lam ρ : ℤ) (R : F)
    (hρ : 0 ≤ ρ)
    (hR : R ∈ TauCeti.riemannRochSpace (C.divisorG + ρ • WeilDivisor.ofPoint C.inftyPlace))
    (hdim : C.systemRows s l lam ρ + 1 < C.systemCols s l lam ρ) :
    2 ≤ Module.finrank k (C.LinearizedKeyEqSpace s l lam ρ R) := by
  set U := C.systemMatrix s l lam ρ R hρ hR
  have hnull := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  have hrange : Module.finrank k (LinearMap.range U.mulVecLin) ≤ C.systemRows s l lam ρ := by
    have hle := Submodule.finrank_le (LinearMap.range U.mulVecLin)
    rwa [Module.finrank_fintype_fun_eq_card, C.card_rowIndex] at hle
  rw [Module.finrank_fintype_fun_eq_card, C.card_colIndex,
    ← C.finrank_linearizedKeyEqSpace_eq_finrank_ker s l lam ρ R hρ hR] at hnull
  omega

end MatrixU

/-! ### Power decoding algorithm (`Algorithm 1`) -/

section PowerDecoder

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
variable (C : PointedGoppaCode k F n)

/-- Candidate message `f_hat = φ_1 / ψ_0` and validity check at fixed parameter `lam` for
`LinearizedKeyEqSpace`: returns `some (φ_1 / ψ_0)` when `dim LinearizedKeyEqSpace = 1`,
`φ_1 / ψ_0 ∈ L(G)`, and `ψ_0` is a valid error locator for `r - evalWord (φ_1 / ψ_0)`. -/
noncomputable def decodeFromOneDimSpace (r : Fin n → k) (s l : ℕ) (hs : 1 ≤ s) (hl : 1 ≤ l)
    (lam ρ : ℤ) (R : F)
    (hdim : Module.finrank k (C.LinearizedKeyEqSpace s l lam ρ R) = 1) : Option F := by
  classical
  have hne : C.LinearizedKeyEqSpace s l lam ρ R ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  let p := Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
  let φ1 : F := (p.1 ⟨0, hl⟩ : F)
  let ψ0 : F := (p.2 ⟨0, hs⟩ : F)
  let fhat : F := φ1 / ψ0
  exact if fhat ∈ TauCeti.riemannRochSpace C.divisorG ∧
      ∃ lam' : ℤ, C.IsErrorLocator (r - C.evalWord fhat) s lam' ψ0
    then some fhat else none

/-- Scalar invariance of `decodeFromOneDimSpace`: any nonzero vector `(φ, ψ)` in the
1-dimensional solution space determines the exact same decoder output. -/
theorem decodeFromOneDimSpace_eq_of_mem {r : Fin n → k} {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l)
    {lam ρ : ℤ} {R : F}
    (hdim : Module.finrank k (C.LinearizedKeyEqSpace s l lam ρ R) = 1)
    {p : (∀ t : Fin l, TauCeti.riemannRochSpace (C.vDivisor lam (t.1 + 1))) ×
      ∀ j : Fin s, TauCeti.riemannRochSpace (C.wDivisor lam ρ j.1)}
    (hp : C.IsLinearizedKeyEqSolution s l lam ρ R p) :
    C.decodeFromOneDimSpace r s l hs hl lam ρ R hdim =
      by
        classical
        exact if (p.1 ⟨0, hl⟩ : F) / (p.2 ⟨0, hs⟩ : F) ∈ TauCeti.riemannRochSpace C.divisorG ∧
            ∃ lam' : ℤ, C.IsErrorLocator (r - C.evalWord ((p.1 ⟨0, hl⟩ : F) / (p.2 ⟨0, hs⟩ : F)))
              s lam' (p.2 ⟨0, hs⟩ : F)
          then some ((p.1 ⟨0, hl⟩ : F) / (p.2 ⟨0, hs⟩ : F)) else none := by
  classical
  have hne : C.LinearizedKeyEqSpace s l lam ρ R ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  set p₀ := Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
  have hp₀_mem : p₀ ∈ C.LinearizedKeyEqSpace s l lam ρ R :=
    (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)).1
  have hp₀_ne : p₀ ≠ 0 :=
    (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)).2
  let q₀ : C.LinearizedKeyEqSpace s l lam ρ R := ⟨p₀, hp₀_mem⟩
  let q : C.LinearizedKeyEqSpace s l lam ρ R := ⟨p, hp.1⟩
  have hq₀_ne : q₀ ≠ 0 := fun h ↦ hp₀_ne (congrArg Subtype.val h)
  have hq_ne : q ≠ 0 := fun h ↦ hp.2 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' q₀ hq₀_ne).mp hdim q
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hq_ne hc.symm
  have hc_val : c • p₀ = p := congrArg Subtype.val hc
  have hφ1 : (p.1 ⟨0, hl⟩ : F) = algebraMap k F c * (p₀.1 ⟨0, hl⟩ : F) := by
    have h1 := congrArg (fun x ↦ (x.1 ⟨0, hl⟩ : F)) hc_val.symm
    simpa [Algebra.smul_def] using h1
  have hψ0 : (p.2 ⟨0, hs⟩ : F) = algebraMap k F c * (p₀.2 ⟨0, hs⟩ : F) := by
    have h2 := congrArg (fun x ↦ (x.2 ⟨0, hs⟩ : F)) hc_val.symm
    simpa [Algebra.smul_def] using h2
  have hcF : algebraMap k F c ≠ 0 := (map_ne_zero (algebraMap k F)).mpr hc0
  have hdiv : (p.1 ⟨0, hl⟩ : F) / (p.2 ⟨0, hs⟩ : F) =
      (p₀.1 ⟨0, hl⟩ : F) / (p₀.2 ⟨0, hs⟩ : F) := by
    rw [hφ1, hψ0, mul_div_mul_left _ _ hcF]
  have hloc : ∀ {e : Fin n → k} {lam' : ℤ},
      C.IsErrorLocator e s lam' (p₀.2 ⟨0, hs⟩ : F) ↔
      C.IsErrorLocator e s lam' (p.2 ⟨0, hs⟩ : F) := by
    intro e lam'
    rw [C.isErrorLocator_def, C.isErrorLocator_def, hψ0, ← Algebra.smul_def]
    constructor <;> rintro ⟨hm, hn⟩
    · refine ⟨(TauCeti.riemannRochSpace _).smul_mem c hm, fun hmem ↦ hn ?_⟩
      have hsm := (TauCeti.riemannRochSpace _).smul_mem c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
    · refine ⟨?_, fun hmem ↦ hn ((TauCeti.riemannRochSpace _).smul_mem c hmem)⟩
      have hsm := (TauCeti.riemannRochSpace _).smul_mem c⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
  dsimp only [decodeFromOneDimSpace]
  simp only [p₀, hdiv, ← hloc]

/-- Power decoder: iterate `λ_s = 0, …, s * n + g` and return the decoded message at the least
`λ_s` whose linearized key-equation space is 1-dimensional, provided `f_hat = φ_1 / ψ_0 ∈ L(G)`
and `ψ_0` is a valid error locator for `r - evalWord f_hat`. -/
noncomputable def powerDecode (r : Fin n → k) (s l : ℕ) (hs : 1 ≤ s) (hl : 1 ≤ l)
    (ρ : ℤ) (R : F) : Option F := by
  classical
  exact if h : ∃ lam : ℕ, lam ≤ s * n + C.genus ∧
      Module.finrank k (C.LinearizedKeyEqSpace s l (lam : ℤ) ρ R) = 1 then
    let lam₀ := Nat.find h
    have hlam₀ := (Nat.find_spec h).2
    C.decodeFromOneDimSpace r s l hs hl (lam₀ : ℤ) ρ R hlam₀
  else none

/-- Soundness of `powerDecode`: whenever it returns `some f_hat`, `f_hat ∈ L(G)` and
`(f_hat, r - evalWord f_hat)` is a valid decoding solution admitting an error locator. -/
theorem powerDecode_sound {r : Fin n → k} {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l)
    {ρ : ℤ} {R fhat : F} (hdec : C.powerDecode r s l hs hl ρ R = some fhat) :
    ∃ (e : Fin n → k) (lam' : ℤ) (Λ : F),
      C.IsDecodingSolution r fhat e ∧ C.IsErrorLocator e s lam' Λ := by
  classical
  dsimp only [powerDecode] at hdec
  split_ifs at hdec with hex
  · set lam₀ := Nat.find hex
    set hlam₀ := (Nat.find_spec hex).2
    dsimp only [decodeFromOneDimSpace] at hdec
    split_ifs at hdec with hvalid
    · have hfhat_eq := Option.some.inj hdec
      obtain ⟨lam', hloc⟩ := hvalid.2
      refine ⟨r - C.evalWord fhat, lam', _, (C.isDecodingSolution_def r fhat _).mpr
        ⟨hfhat_eq ▸ hvalid.1, ?_⟩, hfhat_eq ▸ hloc⟩
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel]

/-- Recovery theorem for `powerDecode`: if `C.IsDecodingSolution r f e` has an error locator `Λ` of
degree `lam' ≤ s * n + g` (`0 ≤ lam'`), and `lam'` (as a natural number) is the smallest degree
`≤ s * n + g` whose linearized key-equation space has dimension `1`, then `powerDecode` recovers
`some f`. -/
theorem powerDecode_recovers_unique {r e : Fin n → k} {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l)
    {ρ : ℤ} {R f Λ : F} (hρ : 0 ≤ ρ) (hsol : C.IsDecodingSolution r f e)
    (hR : C.IsInterpolator r ρ R) {lam' : ℕ} (hlam_le : lam' ≤ s * n + C.genus)
    (hΛ : C.IsErrorLocator e s (lam' : ℤ) Λ)
    (hdim : Module.finrank k (C.LinearizedKeyEqSpace s l (lam' : ℤ) ρ R) = 1)
    (hmin : ∀ m < lam', Module.finrank k (C.LinearizedKeyEqSpace s l (m : ℤ) ρ R) ≠ 1) :
    C.powerDecode r s l hs hl ρ R = some f := by
  classical
  have hex : ∃ lam : ℕ, lam ≤ s * n + C.genus ∧
      Module.finrank k (C.LinearizedKeyEqSpace s l (lam : ℤ) ρ R) = 1 :=
    ⟨lam', hlam_le, hdim⟩
  have hfind : Nat.find hex = lam' := by
    refine le_antisymm (Nat.find_le ⟨hlam_le, hdim⟩) ?_
    by_contra hlt
    push Not at hlt
    exact hmin (Nat.find hex) hlt (Nat.find_spec hex).2
  dsimp only [powerDecode]
  split_ifs
  have hspec := C.specialSolution_isLinearizedKeyEqSolution (l := l) hs hρ hsol hR le_rfl hΛ
  have hdiv : ((C.specialSolution (l := l) hρ hsol hR (le_refl (lam' : ℤ)) hΛ).1 ⟨0, hl⟩ : F) /
      ((C.specialSolution (l := l) hρ hsol hR (le_refl (lam' : ℤ)) hΛ).2 ⟨0, hs⟩ : F) = f := by
    simp only [specialSolution, zero_add, pow_zero, pow_one, mul_one]
    exact mul_div_cancel_left₀ f (C.isErrorLocator_ne_zero hΛ)
  have hψ0 : ((C.specialSolution (l := l) hρ hsol hR (le_refl (lam' : ℤ)) hΛ).2 ⟨0, hs⟩ : F) =
      Λ := by
    simp [specialSolution]
  have he : r - C.evalWord f = e := by
    ext i
    have hr_eq := ((C.isDecodingSolution_def r f e).mp hsol).2
    simp [hr_eq]
  have hcond : f ∈ TauCeti.riemannRochSpace C.divisorG ∧
      ∃ lam'' : ℤ, C.IsErrorLocator (r - C.evalWord f) s lam'' Λ :=
    ⟨((C.isDecodingSolution_def r f e).mp hsol).1, (lam' : ℤ), he ▸ hΛ⟩
  have hrew : ∀ (m : ℕ) (hm_eq : m = lam')
      (hm : Module.finrank k (C.LinearizedKeyEqSpace s l (m : ℤ) ρ R) = 1),
      C.decodeFromOneDimSpace r s l hs hl (m : ℤ) ρ R hm =
        C.decodeFromOneDimSpace r s l hs hl (lam' : ℤ) ρ R hdim := by
    rintro m rfl hm
    rfl
  rw [hrew (Nat.find hex) hfind (Nat.find_spec hex).2,
    C.decodeFromOneDimSpace_eq_of_mem hs hl hdim hspec, hdiv, hψ0]
  split_ifs
  rfl

end PowerDecoder

end PointedGoppaCode

end Papers.arxiv_2105_00178
