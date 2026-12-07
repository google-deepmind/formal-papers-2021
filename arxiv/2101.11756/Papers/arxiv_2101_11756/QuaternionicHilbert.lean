module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Iverson, Emily J. King, Dustin G.
   Mixon, "A note on tight projective 2-designs", arXiv:2101.11756 (v2),
   https://arxiv.org/abs/2101.11756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Defs
public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Potential
public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import PaperLib.LinearAlgebra.Quaternion.MatrixNorms
public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.Quaternion.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
import Mathlib.Tactic

/-!
# Quaternionic Matrix Hilbert Spaces, Division-Algebra $2$-Designs, and Fusion Frames

Foundational definitions and first two lemmas of Section 4 of Iverson–King–Mixon,
*A note on tight projective $2$-designs* (`arXiv:2101.11756v2`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2101_11756.quatRealInner`, `Papers.arxiv_2101_11756.quatMatRealEquiv`,
  `Papers.arxiv_2101_11756.QuatMatSpace`, and
  `Papers.arxiv_2101_11756.lem_quatMatrix_realHilbert`: $\mathbb{H}^{d \times d}$ as a real
  Hilbert space of dimension $4d^2$ with inner product $\langle A, B \rangle =
  \mathrm{Re}\,\mathrm{tr}(A^* B)$.
- `Papers.arxiv_2101_11756.lem_quat_re_trace_mul_comm`: cyclicity
  $\mathrm{Re}\,\mathrm{tr}(AB) = \mathrm{Re}\,\mathrm{tr}(BA)$ for
  $A \in \mathbb{H}^{m \times n}$, $B \in \mathbb{H}^{n \times m}$ via
  `Matrix.quatToComplex` and `Matrix.trace_quatToComplex`.
- `Papers.arxiv_2101_11756.divAlgHalfDim`: $m = \frac{1}{2}[\mathbb{F} : \mathbb{R}]$
  for $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$, together with
  `IsDivAlgProjectiveTwoDesign`, `IsDivAlgEquiangular`, `IsDivAlgTightProjectiveTwoDesign`,
  and the quaternionic specializations `QSpace`, `quatVecInner`,
  `IsQuatProjectiveTwoDesign`, `IsQuatEquiangular`, `IsQuatTightProjectiveTwoDesign`,
  `IsQuatProjectiveTwoDesign.card_ge`, and `isQuatTightProjectiveTwoDesign_iff_card_eq`.
- `Papers.arxiv_2101_11756.crossGramian`, `Papers.arxiv_2101_11756.IsEquiIsoclinic`, and
  `Papers.arxiv_2101_11756.IsTightFusionFrame`: cross-Gramians, basis-invariance, equi-isoclinic
  subspace arrangements, tight fusion frames in a finite-dimensional real inner product space,
  and equivalence bridge `isTightFusionFrame_iff_paperLib` to
  `PaperLib.InnerProductSpace.IsTightFusionFrame` via `PaperLib.FusionFrame.potential`.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 4 `L995-L1071`):
  - `L997-L1007`: projective $2$-designs over $\mathbb{F} \in \{\mathbb{R},\mathbb{C},\mathbb{H}\}$,
    equiangularity, tightness, and the Bannai–Hoggar bound $n \ge d + m(d^2 - d)$.
  - `L1009-L1018`: cross-Gramians $G_{k\ell}$, equi-isoclinic subspaces, and tight fusion frames.
  - Lemma 21 (`L1022-L1043`): $\mathbb{H}^{d \times d}$ real Hilbert space lemma
    (`lem_quatMatrix_realHilbert`).
  - Lemma 22 (`L1045-L1071`): $\mathrm{Re}\,\mathrm{tr}(AB) = \mathrm{Re}\,\mathrm{tr}(BA)$
    cyclicity lemma (`lem_quat_re_trace_mul_comm`).

## Formalization Notes

None (note prose `L124` and `L135` write `2d(d-1)` whereas Abstract `L55`, `L1007`
`d + m(d^2 - d)`, `L1177` `d(2d-1)`, and `L1179` (`6` for `d=2`, `15` for `d=3`) give the true
count `d(2d-1)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix Quaternion

/-! ### 1. Quaternionic Matrix Hilbert Space (Lemma 21, `L1022-L1043`) and Trace Cyclicity
(Lemma 22, `L1045-L1071`) -/

section QuaternionicHilbert

/-- The real-bilinear Frobenius inner product $\langle A, B \rangle =
\mathrm{Re}\,\mathrm{tr}(A^* B)$ on $M_{m \times n}(\mathbb{H})$. -/
def quatRealInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℍ[ℝ]) : ℝ :=
  (Matrix.quatFrobInner A B).re

theorem quatRealInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℍ[ℝ]) :
    quatRealInner A B = (Matrix.quatFrobInner A B).re := by rfl

/-- By `Matrix.quatFrobInner_eq_trace_conjTranspose_mul`, `quatRealInner A B = Re tr (Aᴴ * B)`. -/
theorem quatRealInner_eq_re_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℍ[ℝ]) :
    quatRealInner A B = ((Aᴴ * B).trace).re := by
  rw [quatRealInner_def, Matrix.quatFrobInner_eq_trace_conjTranspose_mul]

/-- Real-coordinate isomorphism $\mathrm{vec} \colon \mathbb{H}^{m \times n} \simeq_{\mathbb{R}}
\mathbb{R}^{m \times n \times 4}$ identifying `quatRealInner` with the Euclidean dot product. -/
def quatMatRealEquiv (m n : Type*) :
    Matrix m n ℍ[ℝ] ≃ₗ[ℝ] EuclideanSpace ℝ (m × n × Fin 4) where
  toFun A := WithLp.toLp 2 fun t ↦ match t.2.2 with
    | 0 => (A t.1 t.2.1).re
    | 1 => (A t.1 t.2.1).imI
    | 2 => (A t.1 t.2.1).imJ
    | 3 => (A t.1 t.2.1).imK
  invFun v := Matrix.of fun i j ↦
    ⟨v (i, j, 0), v (i, j, 1), v (i, j, 2), v (i, j, 3)⟩
  map_add' A B := by
    ext ⟨i, j, k⟩
    fin_cases k <;> simp
  map_smul' c A := by
    ext ⟨i, j, k⟩
    fin_cases k <;> simp
  left_inv A := by
    ext i j <;> rfl
  right_inv v := by
    ext ⟨i, j, k⟩
    fin_cases k <;> rfl

theorem quatMatRealEquiv_apply {m n : Type*} (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatMatRealEquiv m n A (i, j, 0) = (A i j).re ∧
      quatMatRealEquiv m n A (i, j, 1) = (A i j).imI ∧
      quatMatRealEquiv m n A (i, j, 2) = (A i j).imJ ∧
      quatMatRealEquiv m n A (i, j, 3) = (A i j).imK :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma quat_re_star_mul_eq_dot (u v : ℍ[ℝ]) :
    (star u * v).re = u.re * v.re + u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK := by
  simp

private lemma quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

/-- For $A, B \in \mathbb{H}^{m \times n}$, `quatRealInner A B` agrees with the Euclidean inner
product of `quatMatRealEquiv m n A` and `quatMatRealEquiv m n B`. -/
theorem quatRealInner_eq_realEquiv_inner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℍ[ℝ]) :
    quatRealInner A B = inner ℝ (quatMatRealEquiv m n A) (quatMatRealEquiv m n B) := by
  trans ∑ i : m, ∑ j : n, (star (A i j) * B i j).re
  · rw [quatRealInner_def, Matrix.quatFrobInner_def, quat_re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ quat_re_sum _ _
  · symm
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quat_re_star_mul_eq_dot, Fin.sum_univ_four]
    simp only [quatMatRealEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      RCLike.inner_apply, conj_trivial]
    ring

/-- The space $\mathbb{H}^{d \times d}$ of $d \times d$ quaternionic matrices equipped with the
real Hilbert space inner product $\langle A, B \rangle = \mathrm{Re}\,\mathrm{tr}(A^* B)$. -/
@[ext]
structure QuatMatSpace (d : ℕ) where
  /-- Construct an element of `QuatMatSpace d` from a $d \times d$ quaternionic matrix. -/
  ofMatrix ::
  /-- Underlying $d \times d$ quaternionic matrix. -/
  toMatrix : Matrix (Fin d) (Fin d) ℍ[ℝ]

/-- Additive identity on `QuatMatSpace d`. -/
instance instZeroQuatMatSpace (d : ℕ) : Zero (QuatMatSpace d) := ⟨⟨0⟩⟩
/-- Matrix addition on `QuatMatSpace d`. -/
instance instAddQuatMatSpace (d : ℕ) : Add (QuatMatSpace d) := ⟨fun A B ↦ ⟨A.1 + B.1⟩⟩
/-- Matrix negation on `QuatMatSpace d`. -/
instance instNegQuatMatSpace (d : ℕ) : Neg (QuatMatSpace d) := ⟨fun A ↦ ⟨-A.1⟩⟩
/-- Matrix subtraction on `QuatMatSpace d`. -/
instance instSubQuatMatSpace (d : ℕ) : Sub (QuatMatSpace d) := ⟨fun A B ↦ ⟨A.1 - B.1⟩⟩
/-- Natural-number scalar multiplication on `QuatMatSpace d`. -/
instance instSMulNatQuatMatSpace (d : ℕ) : SMul ℕ (QuatMatSpace d) := ⟨fun n A ↦ ⟨n • A.1⟩⟩
/-- Integer scalar multiplication on `QuatMatSpace d`. -/
instance instSMulIntQuatMatSpace (d : ℕ) : SMul ℤ (QuatMatSpace d) := ⟨fun z A ↦ ⟨z • A.1⟩⟩
/-- Real scalar multiplication on `QuatMatSpace d`. -/
instance instSMulRealQuatMatSpace (d : ℕ) : SMul ℝ (QuatMatSpace d) := ⟨fun r A ↦ ⟨r • A.1⟩⟩

@[simp, grind =] theorem QuatMatSpace.toMatrix_zero (d : ℕ) :
    (0 : QuatMatSpace d).toMatrix = 0 := rfl
@[simp, grind =] theorem QuatMatSpace.toMatrix_add {d : ℕ} (A B : QuatMatSpace d) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl
@[simp, grind =] theorem QuatMatSpace.toMatrix_neg {d : ℕ} (A : QuatMatSpace d) :
    (-A).toMatrix = -A.toMatrix := rfl
@[simp, grind =] theorem QuatMatSpace.toMatrix_sub {d : ℕ} (A B : QuatMatSpace d) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl
@[simp, grind =] theorem QuatMatSpace.toMatrix_smul {d : ℕ} (r : ℝ) (A : QuatMatSpace d) :
    (r • A).toMatrix = r • A.toMatrix := rfl

/-- Additive commutative group structure on `QuatMatSpace d`. -/
instance instAddCommGroupQuatMatSpace (d : ℕ) : AddCommGroup (QuatMatSpace d) :=
  Function.Injective.addCommGroup QuatMatSpace.toMatrix
    (fun _ _ h ↦ QuatMatSpace.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `QuatMatSpace d`. -/
instance instModuleRealQuatMatSpace (d : ℕ) : Module ℝ (QuatMatSpace d) :=
  Function.Injective.module ℝ
    { toFun := QuatMatSpace.toMatrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ QuatMatSpace.ext h) (fun _ _ ↦ rfl)

/-- Real Frobenius inner product $\langle A, B \rangle = \mathrm{Re}\,\mathrm{tr}(A^* B)$ on
`QuatMatSpace d`. -/
instance instInnerQuatMatSpace (d : ℕ) : Inner ℝ (QuatMatSpace d) :=
  ⟨fun A B ↦ quatRealInner A.toMatrix B.toMatrix⟩

theorem QuatMatSpace.inner_def {d : ℕ} (A B : QuatMatSpace d) :
    inner ℝ A B = quatRealInner A.toMatrix B.toMatrix := rfl

@[simp, grind =]
theorem QuatMatSpace.inner_eq_re_trace {d : ℕ} (A B : QuatMatSpace d) :
    inner ℝ A B = ((A.toMatrixᴴ * B.toMatrix).trace).re :=
  quatRealInner_eq_re_trace A.toMatrix B.toMatrix

/-- Normed additive commutative group structure on `QuatMatSpace d` induced by the real
Frobenius inner product. -/
instance instNormedAddCommGroupQuatMatSpace (d : ℕ) : NormedAddCommGroup (QuatMatSpace d) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (QuatMatSpace d) _ _ _
    { toInner := inferInstance
      conj_inner_symm := fun A B ↦ by
        simp only [conj_trivial, QuatMatSpace.inner_def, quatRealInner_eq_realEquiv_inner]
        exact real_inner_comm _ _
      re_inner_nonneg := fun A ↦ by
        simp only [RCLike.re_to_real, QuatMatSpace.inner_def, quatRealInner_eq_realEquiv_inner]
        exact real_inner_self_nonneg
      definite := fun A hA ↦ by
        rw [QuatMatSpace.inner_def, quatRealInner_eq_realEquiv_inner, inner_self_eq_zero] at hA
        exact QuatMatSpace.ext ((quatMatRealEquiv (Fin d) (Fin d)).map_eq_zero_iff.mp hA)
      add_left := fun A B C ↦ by
        simp only [QuatMatSpace.inner_def, QuatMatSpace.toMatrix_add,
          quatRealInner_eq_realEquiv_inner, map_add, inner_add_left]
      smul_left := fun A B r ↦ by
        simp only [QuatMatSpace.inner_def, QuatMatSpace.toMatrix_smul,
          quatRealInner_eq_realEquiv_inner, map_smul, inner_smul_left, conj_trivial] }

/-- Real inner product space structure on `QuatMatSpace d`. -/
instance instInnerProductSpaceQuatMatSpace (d : ℕ) : InnerProductSpace ℝ (QuatMatSpace d) :=
  InnerProductSpace.ofCore _

/-- Real linear isometric equivalence $\mathrm{vec} \colon \mathbb{H}^{d \times d}
\simeq_{\mathbb{R}} \mathbb{R}^{d \times d \times 4}$ preserving norms and inner products. -/
def quatMatLinearIsometryEquiv (d : ℕ) :
    QuatMatSpace d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin d × Fin 4) where
  toFun A := quatMatRealEquiv (Fin d) (Fin d) A.toMatrix
  invFun v := ⟨(quatMatRealEquiv (Fin d) (Fin d)).symm v⟩
  map_add' A B := by simp only [QuatMatSpace.toMatrix_add, map_add]
  map_smul' r A := by simp only [QuatMatSpace.toMatrix_smul, map_smul, RingHom.id_apply]
  left_inv A := QuatMatSpace.ext ((quatMatRealEquiv (Fin d) (Fin d)).left_inv A.toMatrix)
  right_inv v := (quatMatRealEquiv (Fin d) (Fin d)).right_inv v
  norm_map' A := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, QuatMatSpace.inner_def,
      quatRealInner_eq_realEquiv_inner]
    rfl

theorem quatMatLinearIsometryEquiv_apply (d : ℕ) (A : QuatMatSpace d) :
    quatMatLinearIsometryEquiv d A = quatMatRealEquiv (Fin d) (Fin d) A.toMatrix := by rfl

/-- Finite-dimensionality of `QuatMatSpace d` over $\mathbb{R}$. -/
instance instFiniteDimensionalQuatMatSpace (d : ℕ) : FiniteDimensional ℝ (QuatMatSpace d) :=
  (quatMatLinearIsometryEquiv d).symm.toLinearEquiv.finiteDimensional

/-- Completeness of the real inner product space `QuatMatSpace d`. -/
instance instCompleteSpaceQuatMatSpace (d : ℕ) : CompleteSpace (QuatMatSpace d) :=
  FiniteDimensional.completeSpace ℝ (QuatMatSpace d)

/-- The real Hilbert space $\mathbb{H}^{d \times d}$ has real dimension $4 d^2$. -/
@[simp, grind =]
theorem finrank_quatMatSpace (d : ℕ) : Module.finrank ℝ (QuatMatSpace d) = 4 * d ^ 2 := by
  rw [(quatMatLinearIsometryEquiv d).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- $\mathbb{H}^{d \times d}$ (`QuatMatSpace d`) is a $4d^2$-dimensional real Hilbert space whose
inner product $\langle A, B \rangle = \mathrm{Re}\,\mathrm{tr}(A^* B)$ equals the Euclidean dot
product $\mathrm{vec}(A) \cdot \mathrm{vec}(B)$. -/
theorem lem_quatMatrix_realHilbert (d : ℕ) (A B : QuatMatSpace d) :
    inner ℝ A B = ((A.toMatrixᴴ * B.toMatrix).trace).re ∧
      inner ℝ A B =
        inner ℝ (quatMatRealEquiv (Fin d) (Fin d) A.toMatrix)
          (quatMatRealEquiv (Fin d) (Fin d) B.toMatrix) :=
  ⟨QuatMatSpace.inner_eq_re_trace A B, quatRealInner_eq_realEquiv_inner A.toMatrix B.toMatrix⟩

/-- For $A \in \mathbb{H}^{m \times n}$ and $B \in \mathbb{H}^{n \times m}$,
$\mathrm{Re}\,\mathrm{tr}(AB) = \mathrm{Re}\,\mathrm{tr}(BA)$, proved via
the complex adjoint representation `Matrix.quatToComplex`. -/
theorem lem_quat_re_trace_mul_comm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n m ℍ[ℝ]) :
    ((A * B).trace).re = ((B * A).trace).re := by
  have h1 := Matrix.trace_quatToComplex (A * B)
  have h2 := Matrix.trace_quatToComplex (B * A)
  rw [Matrix.quatToComplex_mul, Matrix.trace_mul_comm, ← Matrix.quatToComplex_mul, h2] at h1
  have hre : 2 * ∑ r : n, ((B * A) r r).re = 2 * ∑ r : m, ((A * B) r r).re := by
    have h1' := congrArg Complex.re h1
    simpa [Complex.ofReal_re] using h1'
  have hsum1 : ((A * B).trace).re = ∑ r : m, ((A * B) r r).re := quat_re_sum Finset.univ _
  have hsum2 : ((B * A).trace).re = ∑ r : n, ((B * A) r r).re := quat_re_sum Finset.univ _
  linarith [hre, hsum1, hsum2]

end QuaternionicHilbert

/-! ### 2. Division-Algebra Projective $2$-Designs and Tightness -/

section DivisionAlgebraDesigns

/-- Standard $L^2$-normed coordinate space $\mathbb{F}^d$ over a normed division ring $\mathbb{F}$.
For $\mathbb{F} = \mathbb{R}$ and $\mathbb{F} = \mathbb{C}$, this coincides definitionally with
`EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℂ (Fin d)`. -/
abbrev DivAlgSpace (𝔽 : Type*) (d : ℕ) := PiLp 2 fun _ : Fin d ↦ 𝔽

/-- Standard quaternionic coordinate space $\mathbb{H}^d$ equipped with its $L^2$ norm. -/
abbrev QSpace (d : ℕ) := DivAlgSpace ℍ[ℝ] d

/-- Half the real dimension $m := \frac{1}{2} [\mathbb{F} : \mathbb{R}]$ for a real division
algebra $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$. -/
def divAlgHalfDim (𝔽 : Type*) [AddCommGroup 𝔽] [Module ℝ 𝔽] : ℝ :=
  (Module.finrank ℝ 𝔽 : ℝ) / 2

theorem divAlgHalfDim_def (𝔽 : Type*) [AddCommGroup 𝔽] [Module ℝ 𝔽] :
    divAlgHalfDim 𝔽 = (Module.finrank ℝ 𝔽 : ℝ) / 2 := by rfl

@[simp, grind =]
theorem divAlgHalfDim_real : divAlgHalfDim ℝ = 1 / 2 := by
  simp [divAlgHalfDim_def]

@[simp, grind =]
theorem divAlgHalfDim_complex : divAlgHalfDim ℂ = 1 := by
  rw [divAlgHalfDim_def, Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  norm_num

private lemma finrank_real_quaternion : Module.finrank ℝ ℍ[ℝ] = 4 := by
  rw [Module.finrank_eq_card_basis Quaternion.orthonormalBasisOneIJK.toBasis, Fintype.card_fin]

@[simp, grind =]
theorem divAlgHalfDim_quat : divAlgHalfDim ℍ[ℝ] = 2 := by
  rw [divAlgHalfDim_def, finrank_real_quaternion]
  norm_num

/-- Real-valued Frobenius inner product $\langle A, B \rangle := \mathrm{Re}\,\mathrm{tr}(A^* B)$
for $A, B \in \mathbb{F}^{m \times n}$, where $\mathrm{Re}(z) = \langle 1, z \rangle_{\mathbb{R}}$.
-/
def divAlgFrobInner {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽] [InnerProductSpace ℝ 𝔽]
    {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n 𝔽) : ℝ :=
  inner ℝ (1 : 𝔽) (Aᴴ * B).trace

theorem divAlgFrobInner_def {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n 𝔽) :
    divAlgFrobInner A B = inner ℝ (1 : 𝔽) (Aᴴ * B).trace := by rfl

/-- Rank-one outer product matrix $x x^* \in \mathbb{F}^{d \times d}$ with $(i, j)$ entry
$x_i \overline{x_j}$. -/
def divAlgRankOne {𝔽 : Type*} [Mul 𝔽] [Star 𝔽] {d : ℕ}
    (x : DivAlgSpace 𝔽 d) : Matrix (Fin d) (Fin d) 𝔽 :=
  Matrix.of fun i j ↦ x i * star (x j)

theorem divAlgRankOne_def {𝔽 : Type*} [Mul 𝔽] [Star 𝔽] {d : ℕ} (x : DivAlgSpace 𝔽 d) :
    divAlgRankOne x = Matrix.of fun i j ↦ x i * star (x j) := by rfl

@[simp, grind =]
theorem divAlgRankOne_apply {𝔽 : Type*} [Mul 𝔽] [Star 𝔽] {d : ℕ}
    (x : DivAlgSpace 𝔽 d) (i j : Fin d) :
    divAlgRankOne x i j = x i * star (x j) := by rfl

@[simp, grind =]
theorem divAlgRankOne_conjTranspose {𝔽 : Type*} [Semiring 𝔽] [StarRing 𝔽] {d : ℕ}
    (x : DivAlgSpace 𝔽 d) :
    (divAlgRankOne x)ᴴ = divAlgRankOne x := by
  ext i j
  simp [Matrix.conjTranspose_apply, star_mul]

/-- Unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{F}^d$ form a projective $2$-design over
$\mathbb{F}$ when the first and second frame-potential moments equal $m / N$ and
$m(m+1) / (N(N+1))$ with $m = \frac{1}{2}[\mathbb{F} : \mathbb{R}]$ and $N = m d$. -/
def IsDivAlgProjectiveTwoDesign {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) : Prop :=
  let m := divAlgHalfDim 𝔽
  let N := m * (d : ℝ)
  0 < n ∧ (∀ k, ‖x k‖ = 1) ∧
    (1 / (n : ℝ) ^ 2) *
        (∑ k : Fin n, ∑ ℓ : Fin n, divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ))) =
      m / N ∧
    (1 / (n : ℝ) ^ 2) *
        (∑ k : Fin n, ∑ ℓ : Fin n,
          divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ)) ^ 2) =
      m * (m + 1) / (N * (N + 1))

theorem isDivAlgProjectiveTwoDesign_def {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) :
    IsDivAlgProjectiveTwoDesign x =
      (let m := divAlgHalfDim 𝔽
       let N := m * (d : ℝ)
       0 < n ∧ (∀ k, ‖x k‖ = 1) ∧
        (1 / (n : ℝ) ^ 2) *
            (∑ k : Fin n, ∑ ℓ : Fin n,
              divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ))) =
          m / N ∧
        (1 / (n : ℝ) ^ 2) *
            (∑ k : Fin n, ∑ ℓ : Fin n,
              divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ)) ^ 2) =
          m * (m + 1) / (N * (N + 1))) := by rfl

theorem isDivAlgProjectiveTwoDesign_iff {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) :
    IsDivAlgProjectiveTwoDesign x ↔
      0 < n ∧ (∀ k, ‖x k‖ = 1) ∧
        (1 / (n : ℝ) ^ 2) *
            (∑ k : Fin n, ∑ ℓ : Fin n,
              divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ))) =
          divAlgHalfDim 𝔽 / (divAlgHalfDim 𝔽 * (d : ℝ)) ∧
        (1 / (n : ℝ) ^ 2) *
            (∑ k : Fin n, ∑ ℓ : Fin n,
              divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ)) ^ 2) =
          divAlgHalfDim 𝔽 * (divAlgHalfDim 𝔽 + 1) /
            ((divAlgHalfDim 𝔽 * (d : ℝ)) * (divAlgHalfDim 𝔽 * (d : ℝ) + 1)) := Iff.rfl

/-- Every division-algebra projective $2$-design lives in positive ambient dimension $0 < d$. -/
theorem IsDivAlgProjectiveTwoDesign.d_pos {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} {x : Fin n → DivAlgSpace 𝔽 d}
    (hx : IsDivAlgProjectiveTwoDesign x) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  subst hd0
  have hzero : x ⟨0, hx.1⟩ = 0 := Subsingleton.elim _ _
  have hnorm := hx.2.1 ⟨0, hx.1⟩
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- A family of unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{F}^d$ is equiangular when all
distinct pairs span distinct projective lines with a common off-diagonal overlap
$\langle x_k x_k^*, x_\ell x_\ell^* \rangle = c < 1$. -/
def IsDivAlgEquiangular {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) : Prop :=
  (∀ k, ‖x k‖ = 1) ∧
    ∃ c : ℝ, c < 1 ∧ ∀ k ℓ : Fin n, k ≠ ℓ →
      divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ)) = c

theorem isDivAlgEquiangular_def {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) :
    IsDivAlgEquiangular x =
      ((∀ k, ‖x k‖ = 1) ∧
        ∃ c : ℝ, c < 1 ∧ ∀ k ℓ : Fin n, k ≠ ℓ →
          divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ)) = c) := by rfl

theorem isDivAlgEquiangular_iff {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) :
    IsDivAlgEquiangular x ↔
      (∀ k, ‖x k‖ = 1) ∧
        ∃ c : ℝ, c < 1 ∧ ∀ k ℓ : Fin n, k ≠ ℓ →
          divAlgFrobInner (divAlgRankOne (x k)) (divAlgRankOne (x ℓ)) = c := Iff.rfl

/-- A projective $2$-design over $\mathbb{F}$ is tight when it is also equiangular. -/
def IsDivAlgTightProjectiveTwoDesign {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) : Prop :=
  IsDivAlgProjectiveTwoDesign x ∧ IsDivAlgEquiangular x

theorem isDivAlgTightProjectiveTwoDesign_def {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) :
    IsDivAlgTightProjectiveTwoDesign x =
      (IsDivAlgProjectiveTwoDesign x ∧ IsDivAlgEquiangular x) := by rfl

theorem isDivAlgTightProjectiveTwoDesign_iff {𝔽 : Type*} [NormedDivisionRing 𝔽] [StarRing 𝔽]
    [InnerProductSpace ℝ 𝔽] {d n : ℕ} (x : Fin n → DivAlgSpace 𝔽 d) :
    IsDivAlgTightProjectiveTwoDesign x ↔
      IsDivAlgProjectiveTwoDesign x ∧ IsDivAlgEquiangular x := Iff.rfl

/-- Quaternionic vector inner product $x^* y = \sum_{i \in [d]} \overline{x_i} y_i \in \mathbb{H}$.
-/
def quatVecInner {d : ℕ} (x y : QSpace d) : ℍ[ℝ] :=
  ∑ i : Fin d, star (x i) * y i

theorem quatVecInner_def {d : ℕ} (x y : QSpace d) :
    quatVecInner x y = ∑ i : Fin d, star (x i) * y i := by rfl

@[simp, grind =]
theorem star_quatVecInner {d : ℕ} (x y : QSpace d) :
    star (quatVecInner x y) = quatVecInner y x := by
  simp [quatVecInner_def, star_sum, star_mul]

@[simp, grind =]
theorem quatVecInner_self {d : ℕ} (x : QSpace d) :
    quatVecInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [quatVecInner_def, PiLp.norm_sq_eq_of_L2]
  change ∑ i : Fin d, star (x i) * x i = algebraMap ℝ ℍ[ℝ] (∑ i : Fin d, ‖x i‖ ^ 2)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  exact Quaternion.star_mul_self (x i)

private lemma divAlgFrobInner_rankOne_eq_norm_sq {𝔽 : Type*} [NormedDivisionRing 𝔽]
    [StarRing 𝔽] [InnerProductSpace ℝ 𝔽]
    (hcyc : ∀ p q : 𝔽, inner ℝ (1 : 𝔽) (p * q) = inner ℝ (1 : 𝔽) (q * p))
    (hself : ∀ p : 𝔽, inner ℝ (1 : 𝔽) (star p * p) = ‖p‖ ^ 2)
    {d : ℕ} (x y : DivAlgSpace 𝔽 d) :
    divAlgFrobInner (divAlgRankOne x) (divAlgRankOne y) =
      ‖∑ i : Fin d, star (x i) * y i‖ ^ 2 := by
  rw [divAlgFrobInner_def, divAlgRankOne_conjTranspose, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, divAlgRankOne_apply]
  rw [inner_sum]
  simp_rw [inner_sum]
  have hswap : ∀ i j : Fin d,
      inner ℝ (1 : 𝔽) (x i * star (x j) * (y j * star (y i))) =
        inner ℝ (1 : 𝔽) ((star (y i) * x i) * (star (x j) * y j)) := by
    intro i j
    have h1 := hcyc (x i * star (x j) * y j) (star (y i))
    simpa [mul_assoc] using h1
  simp_rw [hswap, ← inner_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  have hst : ∑ i : Fin d, star (y i) * x i = star (∑ j : Fin d, star (x j) * y j) := by
    simp [star_sum, star_mul]
  rw [hst, hself]

/-- On $\mathbb{H}^{m \times n}$, `divAlgFrobInner` equals `quatRealInner`. -/
theorem divAlgFrobInner_quat_eq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℍ[ℝ]) :
    divAlgFrobInner A B = quatRealInner A B := by
  rw [divAlgFrobInner_def, quatRealInner_eq_re_trace, Quaternion.inner_def, one_mul,
    Quaternion.re_star]

/-- For $x, y \in \mathbb{H}^d$, $\langle x x^*, y y^* \rangle = |x^* y|^2$. -/
@[simp, grind =]
theorem divAlgFrobInner_rankOne_quat {d : ℕ} (x y : QSpace d) :
    divAlgFrobInner (divAlgRankOne x) (divAlgRankOne y) = ‖quatVecInner x y‖ ^ 2 := by
  refine divAlgFrobInner_rankOne_eq_norm_sq (fun p q ↦ ?_) (fun p ↦ ?_) x y
  · simp [Quaternion.inner_def]
    ring
  · rw [Quaternion.inner_def, one_mul, Quaternion.re_star, Quaternion.star_mul_self,
      Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]

/-- For $x, y \in \mathbb{C}^d$, $\langle x x^*, y y^* \rangle = |\langle x, y \rangle|^2$. -/
@[simp, grind =]
theorem divAlgFrobInner_rankOne_complex {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    divAlgFrobInner (divAlgRankOne x) (divAlgRankOne y) = ‖inner ℂ x y‖ ^ 2 := by
  have heq : inner ℂ x y = ∑ i : Fin d, star (x i) * y i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]
  rw [heq]
  refine divAlgFrobInner_rankOne_eq_norm_sq (fun p q ↦ by rw [mul_comm]) (fun p ↦ ?_) x y
  simp [Complex.inner, Complex.conj_mul', sq]

/-- For $x, y \in \mathbb{R}^d$, $\langle x x^*, y y^* \rangle = \langle x, y \rangle^2$. -/
@[simp, grind =]
theorem divAlgFrobInner_rankOne_real {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    divAlgFrobInner (divAlgRankOne x) (divAlgRankOne y) = (inner ℝ x y) ^ 2 := by
  have heq : inner ℝ x y = ∑ i : Fin d, star (x i) * y i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [heq, ← sq_abs, ← Real.norm_eq_abs]
  refine divAlgFrobInner_rankOne_eq_norm_sq (fun p q ↦ by rw [mul_comm]) (fun p ↦ ?_) x y
  simp [Real.norm_eq_abs, sq]

/-- Compatibility with `PaperLib`: over $\mathbb{C}$, `IsDivAlgEquiangular` coincides with
`Projectivization.IsComplexEquiangularConfiguration` for $c < 1$. -/
theorem isDivAlgEquiangular_complex_iff {d n : ℕ} (x : Fin n → EuclideanSpace ℂ (Fin d)) :
    IsDivAlgEquiangular x ↔
      ∃ c : ℝ, c < 1 ∧ Projectivization.IsComplexEquiangularConfiguration d n c x := by
  simp only [isDivAlgEquiangular_iff, Projectivization.isComplexEquiangularConfiguration_iff,
    divAlgFrobInner_rankOne_complex]
  exact ⟨fun ⟨hn, c, hc, h⟩ ↦ ⟨c, hc, hn, h⟩, fun ⟨c, hc, hn, h⟩ ↦ ⟨hn, c, hc, h⟩⟩

/-- Compatibility with `PaperLib`: over $\mathbb{C}$, `IsDivAlgProjectiveTwoDesign` coincides
with the conjunction of `Projectivization.IsComplexProjectiveOneDesign` and
`Projectivization.IsComplexProjectiveTwoDesign`. -/
theorem isDivAlgProjectiveTwoDesign_complex_iff {d n : ℕ}
    (x : Fin n → EuclideanSpace ℂ (Fin d)) :
    IsDivAlgProjectiveTwoDesign x ↔
      Projectivization.IsComplexProjectiveOneDesign d n x ∧
        Projectivization.IsComplexProjectiveTwoDesign d n x := by
  refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hd : 0 < d := hx.d_pos
    rcases (isDivAlgProjectiveTwoDesign_iff x).mp hx with ⟨hn, hnorm, hm1, hm2⟩
    simp only [divAlgHalfDim_complex, one_mul, divAlgFrobInner_rankOne_complex] at hm1 hm2
    refine ⟨⟨hn, hd, hnorm, hm1⟩, ⟨hn, hd, hnorm, ?_⟩⟩
    simp only [← pow_mul] at hm2
    convert hm2 using 1
    ring
  · rw [isDivAlgProjectiveTwoDesign_iff]
    refine ⟨h1.1, h1.2.2.1, ?_, ?_⟩
    · simpa [divAlgHalfDim_complex, divAlgFrobInner_rankOne_complex] using h1.2.2.2
    · simp only [divAlgHalfDim_complex, one_mul, divAlgFrobInner_rankOne_complex, ← pow_mul]
      convert h2.2.2.2 using 1
      ring

/-- Quaternionic projective $2$-design in $\mathbb{H}^d$. -/
abbrev IsQuatProjectiveTwoDesign {d n : ℕ} (x : Fin n → QSpace d) : Prop :=
  IsDivAlgProjectiveTwoDesign (𝔽 := ℍ[ℝ]) x

/-- Quaternionic equiangular unit-vector configuration in $\mathbb{H}^d$. -/
abbrev IsQuatEquiangular {d n : ℕ} (x : Fin n → QSpace d) : Prop :=
  IsDivAlgEquiangular (𝔽 := ℍ[ℝ]) x

/-- Quaternionic tight projective $2$-design in $\mathbb{H}^d$. -/
abbrev IsQuatTightProjectiveTwoDesign {d n : ℕ} (x : Fin n → QSpace d) : Prop :=
  IsDivAlgTightProjectiveTwoDesign (𝔽 := ℍ[ℝ]) x

/-- Explicit overlap characterization of `IsQuatProjectiveTwoDesign` (`m = 2`, `N = 2d`). -/
theorem isQuatProjectiveTwoDesign_iff_quatVecInner {d n : ℕ} (x : Fin n → QSpace d) :
    IsQuatProjectiveTwoDesign x ↔
      0 < n ∧ (∀ k, ‖x k‖ = 1) ∧
        (1 / (n : ℝ) ^ 2) * (∑ k : Fin n, ∑ ℓ : Fin n, ‖quatVecInner (x k) (x ℓ)‖ ^ 2) =
          2 / (2 * (d : ℝ)) ∧
        (1 / (n : ℝ) ^ 2) * (∑ k : Fin n, ∑ ℓ : Fin n, ‖quatVecInner (x k) (x ℓ)‖ ^ 4) =
          6 / ((2 * (d : ℝ)) * (2 * (d : ℝ) + 1)) := by
  dsimp only [IsQuatProjectiveTwoDesign]
  rw [isDivAlgProjectiveTwoDesign_iff]
  simp only [divAlgHalfDim_quat, divAlgFrobInner_rankOne_quat, ← pow_mul]
  norm_num

/-- Explicit overlap characterization of `IsQuatEquiangular`. -/
theorem isQuatEquiangular_iff_quatVecInner {d n : ℕ} (x : Fin n → QSpace d) :
    IsQuatEquiangular x ↔
      (∀ k, ‖x k‖ = 1) ∧
        ∃ c : ℝ, c < 1 ∧ ∀ k ℓ : Fin n, k ≠ ℓ → ‖quatVecInner (x k) (x ℓ)‖ ^ 2 = c := by
  dsimp only [IsQuatEquiangular]
  simp [isDivAlgEquiangular_iff]

private lemma offDiag_variance_expand {n : ℕ} (hn1 : 1 < n) (f : Fin n → Fin n → ℝ) (c : ℝ) :
    ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ - c) ^ 2 =
      (∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2) -
        2 * c * (∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ) +
        ((n : ℝ) * ((n : ℝ) - 1) * c ^ 2) := by
  have hexp : ∀ k : Fin n,
      ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ - c) ^ 2 =
        (∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2) -
          2 * c * (∑ ℓ ∈ Finset.univ.erase k, f k ℓ) +
          (((n : ℝ) - 1) * c ^ 2) := by
    intro k
    have hcard : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      rcases n with _ | n
      · omega
      · push_cast; ring
    calc
      ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ - c) ^ 2
          = ∑ ℓ ∈ Finset.univ.erase k, ((f k ℓ) ^ 2 - 2 * c * f k ℓ + c ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2) -
            2 * c * (∑ ℓ ∈ Finset.univ.erase k, f k ℓ) +
            (((n : ℝ) - 1) * c ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul, hcard]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_offDiag_sq_ge_sq_div {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) - 1)) *
        ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2 := by
  by_cases hn1 : 1 < n
  · have hM : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
      have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
      nlinarith
    let c : ℝ := (∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ) / ((n : ℝ) * ((n : ℝ) - 1))
    have hnonneg : 0 ≤ ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ - c) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [offDiag_variance_expand hn1 f c] at hnonneg
    have hc_mul : c * ((n : ℝ) * ((n : ℝ) - 1)) =
        ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ := div_mul_cancel₀ _ hM.ne'
    have hmul := mul_nonneg hM.le hnonneg
    nlinarith [hc_mul, hmul]
  · have hempty : ∀ k : Fin n, Finset.univ.erase k = ∅ := by
      intro k
      ext ℓ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      omega
    simp_rw [hempty, Finset.sum_empty, Finset.sum_const_zero]
    simp

private lemma sum_offDiag_eq_const_of_sq_eq {n : ℕ} (f : Fin n → Fin n → ℝ)
    (heq : (∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ) ^ 2 =
      ((n : ℝ) * ((n : ℝ) - 1)) * ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2) :
    ∃ c : ℝ, (1 < n → c = (∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ) /
        ((n : ℝ) * ((n : ℝ) - 1))) ∧
      ∀ k ℓ : Fin n, k ≠ ℓ → f k ℓ = c := by
  by_cases hn1 : 1 < n
  · have hM : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
      have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
      nlinarith
    let c : ℝ := (∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ) / ((n : ℝ) * ((n : ℝ) - 1))
    refine ⟨c, fun _ ↦ rfl, fun k₀ ℓ₀ hne ↦ ?_⟩
    have hvar : ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ - c) ^ 2 = 0 := by
      rw [offDiag_variance_expand hn1 f c]
      have hc_mul : c * ((n : ℝ) * ((n : ℝ) - 1)) =
          ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ := div_mul_cancel₀ _ hM.ne'
      nlinarith [heq, hc_mul]
    have hnonneg_outer : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ - c) ^ 2 :=
      fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hk₀ := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hvar k₀ (Finset.mem_univ k₀)
    have hℓ₀ := (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦ sq_nonneg (f k₀ ℓ - c)).mp hk₀ ℓ₀
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ℓ₀⟩)
    nlinarith [hℓ₀]
  · refine ⟨0, fun h ↦ False.elim (hn1 h), fun k ℓ hne ↦ False.elim (hne ?_)⟩
    omega

private lemma bannai_hoggar_core {d n : ℕ} {m : ℝ} {f : Fin n → Fin n → ℝ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hm_pos : 0 < m)
    (hdiag : ∀ k : Fin n, f k k = 1)
    (hd1 : d = 1 → ∀ k ℓ : Fin n, f k ℓ = 1)
    (hm1 : (1 / (n : ℝ) ^ 2) * (∑ k : Fin n, ∑ ℓ : Fin n, f k ℓ) = m / (m * (d : ℝ)))
    (hm2 : (1 / (n : ℝ) ^ 2) * (∑ k : Fin n, ∑ ℓ : Fin n, (f k ℓ) ^ 2) =
      m * (m + 1) / ((m * (d : ℝ)) * (m * (d : ℝ) + 1))) :
    ((d : ℝ) + m * ((d : ℝ) ^ 2 - (d : ℝ)) ≤ (n : ℝ)) ∧
      ((∃ c : ℝ, c < 1 ∧ ∀ k ℓ : Fin n, k ≠ ℓ → f k ℓ = c) ↔
        (n : ℝ) = (d : ℝ) + m * ((d : ℝ) ^ 2 - (d : ℝ))) := by
  let S₁ : ℝ := ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ
  let S₂ : ℝ := ∑ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hmd1 : (0 : ℝ) < m * (d : ℝ) + 1 := by positivity
  have hsplit1 : (∑ k : Fin n, ∑ ℓ : Fin n, f k ℓ) = (n : ℝ) + S₁ := by
    have hrow : ∀ k : Fin n, ∑ ℓ : Fin n, f k ℓ = 1 + ∑ ℓ ∈ Finset.univ.erase k, f k ℓ := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag k]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rfl
  have hsplit2 : (∑ k : Fin n, ∑ ℓ : Fin n, (f k ℓ) ^ 2) = (n : ℝ) + S₂ := by
    have hrow : ∀ k : Fin n,
        ∑ ℓ : Fin n, (f k ℓ) ^ 2 = 1 + ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2 := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag k, one_pow]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rfl
  have hS1 : (d : ℝ) * S₁ = (n : ℝ) * ((n : ℝ) - (d : ℝ)) := by
    have h := hm1
    rw [hsplit1] at h
    field_simp [hnR.ne', hm_pos.ne', hdR.ne'] at h
    nlinarith
  have hS2 : (d : ℝ) * (m * (d : ℝ) + 1) * S₂ =
      (n : ℝ) * ((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) := by
    have h := hm2
    rw [hsplit2] at h
    field_simp [hnR.ne', hm_pos.ne', hdR.ne', hmd1.ne'] at h
    nlinarith
  have hcs : S₁ ^ 2 ≤ ((n : ℝ) * ((n : ℝ) - 1)) * S₂ := sum_offDiag_sq_ge_sq_div f
  have hpoly :
      (d : ℝ) ^ 2 * (m * (d : ℝ) + 1) * (((n : ℝ) * ((n : ℝ) - 1)) * S₂ - S₁ ^ 2) =
        (n : ℝ) ^ 3 * ((d : ℝ) - 1) * ((n : ℝ) - ((d : ℝ) + m * ((d : ℝ) ^ 2 - (d : ℝ)))) := by
    calc
      (d : ℝ) ^ 2 * (m * (d : ℝ) + 1) * (((n : ℝ) * ((n : ℝ) - 1)) * S₂ - S₁ ^ 2)
          = (d : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) * ((d : ℝ) * (m * (d : ℝ) + 1) * S₂) -
              (m * (d : ℝ) + 1) * ((d : ℝ) * S₁) ^ 2 := by ring
      _ = (d : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) *
              ((n : ℝ) * ((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1))) -
              (m * (d : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) - (d : ℝ))) ^ 2 := by rw [hS1, hS2]
      _ = (n : ℝ) ^ 3 * ((d : ℝ) - 1) *
            ((n : ℝ) - ((d : ℝ) + m * ((d : ℝ) ^ 2 - (d : ℝ)))) := by ring
  have hfactor_pos : (0 : ℝ) < (d : ℝ) ^ 2 * (m * (d : ℝ) + 1) := by positivity
  have hbound : (d : ℝ) + m * ((d : ℝ) ^ 2 - (d : ℝ)) ≤ (n : ℝ) := by
    rcases eq_or_ne d 1 with rfl | hd_ne1
    · simp only [Nat.cast_one, one_pow, sub_self, mul_zero, add_zero]
      exact_mod_cast hn_pos
    · have hd_gt1 : (1 : ℝ) < d := by
        have : 2 ≤ d := by omega
        exact_mod_cast this
      have hnonneg : 0 ≤
          (n : ℝ) ^ 3 * ((d : ℝ) - 1) *
            ((n : ℝ) - ((d : ℝ) + m * ((d : ℝ) ^ 2 - (d : ℝ)))) := by
        rw [← hpoly]
        exact mul_nonneg hfactor_pos.le (sub_nonneg.mpr hcs)
      have hpos_left : 0 < (n : ℝ) ^ 3 * ((d : ℝ) - 1) :=
        mul_pos (pow_pos hnR 3) (sub_pos.mpr hd_gt1)
      have hsub := nonneg_of_mul_nonneg_right hnonneg hpos_left
      linarith
  refine ⟨hbound, ?_⟩
  rcases eq_or_ne d 1 with rfl | hd_ne1
  · simp only [Nat.cast_one, one_pow, sub_self, mul_zero, add_zero]
    refine ⟨fun ⟨c, hc, hconst⟩ ↦ ?_, fun hn1 ↦ ?_⟩
    · by_contra hne
      have hn_ge2 : 2 ≤ n := by
        have hn_ne1 : n ≠ 1 := fun h ↦ hne (by exact_mod_cast h)
        omega
      have h01 := hconst ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; injection h with h'; omega)
      rw [hd1 rfl] at h01
      linarith
    · have hn_eq1 : n = 1 := by exact_mod_cast hn1
      subst hn_eq1
      exact ⟨0, zero_lt_one, fun k ℓ hne ↦ False.elim (hne (Subsingleton.elim k ℓ))⟩
  · have hd_gt1 : (1 : ℝ) < d := by
      have : 2 ≤ d := by omega
      exact_mod_cast this
    refine ⟨fun ⟨c, hc, hconst⟩ ↦ ?_, fun hcard ↦ ?_⟩
    · have hS1_eq : S₁ = ((n : ℝ) * ((n : ℝ) - 1)) * c := by
        have hrow : ∀ k : Fin n, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ = ((n : ℝ) - 1) * c := by
          intro k
          rw [Finset.sum_congr rfl fun ℓ hℓ ↦ hconst k ℓ (Finset.mem_erase.mp hℓ).1.symm,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rcases n with _ | n
          · omega
          · push_cast; ring
        dsimp only [S₁]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hS2_eq : S₂ = ((n : ℝ) * ((n : ℝ) - 1)) * c ^ 2 := by
        have hrow : ∀ k : Fin n,
            ∑ ℓ ∈ Finset.univ.erase k, (f k ℓ) ^ 2 = ((n : ℝ) - 1) * c ^ 2 := by
          intro k
          rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by
              rw [hconst k ℓ (Finset.mem_erase.mp hℓ).1.symm],
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rcases n with _ | n
          · omega
          · push_cast; ring
        dsimp only [S₂]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hcs_eq : ((n : ℝ) * ((n : ℝ) - 1)) * S₂ - S₁ ^ 2 = 0 := by
        rw [hS1_eq, hS2_eq]; ring
      rw [hcs_eq, mul_zero] at hpoly
      have hpos_left : (n : ℝ) ^ 3 * ((d : ℝ) - 1) ≠ 0 :=
        (mul_pos (pow_pos hnR 3) (sub_pos.mpr hd_gt1)).ne'
      have hsub : (n : ℝ) - ((d : ℝ) + m * ((d : ℝ) ^ 2 - (d : ℝ))) = 0 :=
        (mul_eq_zero.mp hpoly.symm).resolve_left hpos_left
      linarith
    · have hpoly0 :
          (d : ℝ) ^ 2 * (m * (d : ℝ) + 1) * (((n : ℝ) * ((n : ℝ) - 1)) * S₂ - S₁ ^ 2) = 0 := by
        rw [hpoly, hcard, sub_self, mul_zero]
      have hcs_eq : S₁ ^ 2 = ((n : ℝ) * ((n : ℝ) - 1)) * S₂ := by
        have h := (mul_eq_zero.mp hpoly0).resolve_left hfactor_pos.ne'
        linarith
      obtain ⟨c, hc_val, hconst⟩ := sum_offDiag_eq_const_of_sq_eq f hcs_eq
      have hn_gt1 : 1 < n := by
        have hdd : 0 ≤ (d : ℝ) ^ 2 - (d : ℝ) := by nlinarith
        have hge2 : (2 : ℝ) ≤ n := by
          have hd2 : (2 : ℝ) ≤ d := by
            have : 2 ≤ d := by omega
            exact_mod_cast this
          nlinarith [mul_nonneg hm_pos.le hdd]
        exact_mod_cast (show 2 ≤ n by exact_mod_cast hge2)
      refine ⟨c, ?_, hconst⟩
      rw [hc_val hn_gt1]
      change S₁ / ((n : ℝ) * ((n : ℝ) - 1)) < 1
      have hS1_val : S₁ = (n : ℝ) * m * ((d : ℝ) - 1) := by
        apply mul_left_cancel₀ hdR.ne'
        rw [hS1, hcard]
        ring
      have hden_val : (n : ℝ) * ((n : ℝ) - 1) =
          (n : ℝ) * ((d : ℝ) - 1) * (m * (d : ℝ) + 1) := by
        rw [hcard]; ring
      rw [hS1_val, hden_val]
      have hnz : (n : ℝ) * ((d : ℝ) - 1) ≠ 0 := mul_ne_zero hnR.ne' (sub_pos.mpr hd_gt1).ne'
      have hc_simp :
          (n : ℝ) * m * ((d : ℝ) - 1) / ((n : ℝ) * ((d : ℝ) - 1) * (m * (d : ℝ) + 1)) =
            m / (m * (d : ℝ) + 1) := by
        field_simp [hnz, hmd1.ne']
      rw [hc_simp, div_lt_one hmd1]
      nlinarith

private lemma quatVecInner_unit_fin_one {u v : QSpace 1} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖quatVecInner u v‖ ^ 2 = 1 := by
  have hu0 : ‖u 0‖ = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℍ[ℝ]) u
    rw [hu, Fin.sum_univ_one] at h
    nlinarith [norm_nonneg (u 0)]
  have hv0 : ‖v 0‖ = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℍ[ℝ]) v
    rw [hv, Fin.sum_univ_one] at h
    nlinarith [norm_nonneg (v 0)]
  rw [quatVecInner_def, Fin.sum_univ_one, norm_mul, Quaternion.norm_star, hu0, hv0]
  norm_num

private lemma quat_bannai_hoggar {d n : ℕ} {x : Fin n → QSpace d}
    (hx : IsQuatProjectiveTwoDesign x) :
    (d * (2 * d - 1) ≤ n) ∧ (IsQuatEquiangular x ↔ n = d * (2 * d - 1)) := by
  have hd_pos : 0 < d := hx.d_pos
  rcases (isQuatProjectiveTwoDesign_iff_quatVecInner x).mp hx with ⟨hn_pos, hnorm, hm1, hm2⟩
  have hm2' :
      (1 / (n : ℝ) ^ 2) * (∑ k : Fin n, ∑ ℓ : Fin n, (‖quatVecInner (x k) (x ℓ)‖ ^ 2) ^ 2) =
        (2 : ℝ) * (2 + 1) / ((2 * (d : ℝ)) * (2 * (d : ℝ) + 1)) := by
    simp only [← pow_mul]; convert hm2 using 1; ring
  have hbh := bannai_hoggar_core hn_pos hd_pos (m := 2) (by norm_num)
    (f := fun k ℓ ↦ ‖quatVecInner (x k) (x ℓ)‖ ^ 2)
    (fun k ↦ by rw [quatVecInner_self, Quaternion.norm_coe, hnorm k]; norm_num)
    (fun hd1 k ℓ ↦ by subst hd1; exact quatVecInner_unit_fin_one (hnorm k) (hnorm ℓ))
    hm1 hm2'
  have hcast : ((d * (2 * d - 1) : ℕ) : ℝ) = (d : ℝ) + 2 * ((d : ℝ) ^ 2 - (d : ℝ)) := by
    have hd1 : 1 ≤ 2 * d := by omega
    rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_mul]
    push_cast; ring
  refine ⟨by exact_mod_cast hcast.trans_le hbh.1, ?_⟩
  rw [isQuatEquiangular_iff_quatVecInner, and_iff_right hnorm, hbh.2, ← hcast]
  exact_mod_cast Iff.rfl

/-- Bannai–Hoggar lower bound for quaternionic projective $2$-designs:
every projective $2$-design $\{x_k\}_{k \in [n]}$ in $\mathbb{H}^d$ satisfies
$n \ge d + 2(d^2 - d) = d(2d - 1)$. -/
theorem IsQuatProjectiveTwoDesign.card_ge {d n : ℕ} {x : Fin n → QSpace d}
    (hx : IsQuatProjectiveTwoDesign x) : d * (2 * d - 1) ≤ n :=
  (quat_bannai_hoggar hx).1

/-- Tightness characterization for quaternionic projective $2$-designs:
a quaternionic projective $2$-design in $\mathbb{H}^d$ is tight (equiangular) if and only if
$n = d(2d - 1)$ ($= d + 2(d^2 - d)$). -/
theorem isQuatTightProjectiveTwoDesign_iff_card_eq {d n : ℕ} (x : Fin n → QSpace d) :
    IsQuatTightProjectiveTwoDesign x ↔
      IsQuatProjectiveTwoDesign x ∧ n = d * (2 * d - 1) := by
  dsimp only [IsQuatTightProjectiveTwoDesign]
  rw [isDivAlgTightProjectiveTwoDesign_iff]
  exact and_congr_right fun hx ↦ (quat_bannai_hoggar hx).2

end DivisionAlgebraDesigns

/-! ### 3. Equi-isoclinic Subspaces and Tight Fusion Frames -/

section FusionFrames

/-- Cross-Gramian $G_{k\ell} = [\langle x_{ki}, x_{\ell j} \rangle]_{i,j \in [r]}$ of a family of
$r$-dimensional subspaces $\{S_k\}_{k \in [n]}$ of a real inner product space $V$ with respect to
chosen orthonormal bases $b_k$ of $S_k$. -/
def crossGramian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ inner ℝ ((b k i : S k) : V) ((b ℓ j : S ℓ) : V)

theorem crossGramian_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n) :
    crossGramian b k ℓ =
      Matrix.of fun i j ↦ inner ℝ ((b k i : S k) : V) ((b ℓ j : S ℓ) : V) := by rfl

@[simp, grind =]
theorem crossGramian_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n) (i j : Fin r) :
    crossGramian b k ℓ i j = inner ℝ ((b k i : S k) : V) ((b ℓ j : S ℓ) : V) := by rfl

private lemma changeOfBasis_orth {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {r : ℕ} (b₁ b₂ : OrthonormalBasis (Fin r) ℝ W) :
    let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ inner ℝ (b₁ i) (b₂ j)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  intro U
  refine ⟨?_, ?_⟩
  · ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hexp : ∑ i : Fin r, (Uᵀ j₁ i) * (U i j₂) =
        inner ℝ (∑ i : Fin r, (b₁.repr (b₂ j₁)) i • b₁ i) (b₂ j₂) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U]
      simp only [Matrix.transpose_apply, Matrix.of_apply, inner_smul_left, conj_trivial,
        b₁.repr_apply_apply]
    rw [hexp, b₁.sum_repr, orthonormal_iff_ite.mp b₂.orthonormal j₁ j₂]
  · ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hexp : ∑ j : Fin r, (U i₁ j) * (Uᵀ j i₂) =
        inner ℝ (b₁ i₁) (∑ j : Fin r, (b₂.repr (b₁ i₂)) j • b₂ j) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [U]
      simp only [Matrix.transpose_apply, Matrix.of_apply, inner_smul_right, b₂.repr_apply_apply]
      rw [real_inner_comm (b₂ j) (b₁ i₂)]
      ring
    rw [hexp, b₂.sum_repr, orthonormal_iff_ite.mp b₁.orthonormal i₁ i₂]

private lemma crossGramian_change_bases {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b b' : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n) :
    crossGramian b' k ℓ =
      (Matrix.of fun i i' ↦ inner ℝ (b' k i) (b k i')) * crossGramian b k ℓ *
        (Matrix.of fun j' j ↦ inner ℝ (b ℓ j') (b' ℓ j)) := by
  ext i j
  rw [crossGramian_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.of_apply]
  have hbk : ((b' k i : S k) : V) =
      ∑ i' : Fin r, inner ℝ (b k i') (b' k i) • ((b k i' : S k) : V) := by
    have h := congrArg (Submodule.subtype (S k)) ((b k).sum_repr (b' k i))
    simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply] at h
    exact h.symm
  have hbℓ : ((b' ℓ j : S ℓ) : V) =
      ∑ j' : Fin r, inner ℝ (b ℓ j') (b' ℓ j) • ((b ℓ j' : S ℓ) : V) := by
    have h := congrArg (Submodule.subtype (S ℓ)) ((b ℓ).sum_repr (b' ℓ j))
    simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply] at h
    exact h.symm
  rw [hbk, hbℓ, sum_inner]
  simp_rw [inner_sum, inner_smul_left, conj_trivial, inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [crossGramian_apply, real_inner_comm (b k i') (b' k i)]
  ring

/-- Basis-invariance of the isoclinic condition $G_{k\ell}^T G_{k\ell} = \alpha I_r$. -/
theorem crossGramian_transpose_mul_self_eq_smul_one_iff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b b' : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n) (α : ℝ) :
    (crossGramian b k ℓ)ᵀ * crossGramian b k ℓ = α • 1 ↔
      (crossGramian b' k ℓ)ᵀ * crossGramian b' k ℓ = α • 1 := by
  have aux : ∀ (c c' : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)),
      (crossGramian c k ℓ)ᵀ * crossGramian c k ℓ = α • 1 →
        (crossGramian c' k ℓ)ᵀ * crossGramian c' k ℓ = α • 1 := by
    intro c c' hc
    rw [crossGramian_change_bases c c' k ℓ]
    let Q₁ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i i' ↦ inner ℝ (c' k i) (c k i')
    let Q₂ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j' j ↦ inner ℝ (c ℓ j') (c' ℓ j)
    have hQ₁ : Q₁ᵀ * Q₁ = 1 := (changeOfBasis_orth (c' k) (c k)).1
    have hQ₂ : Q₂ᵀ * Q₂ = 1 := (changeOfBasis_orth (c ℓ) (c' ℓ)).1
    change (Q₁ * crossGramian c k ℓ * Q₂)ᵀ * (Q₁ * crossGramian c k ℓ * Q₂) = α • 1
    calc
      (Q₁ * crossGramian c k ℓ * Q₂)ᵀ * (Q₁ * crossGramian c k ℓ * Q₂)
          = Q₂ᵀ * ((crossGramian c k ℓ)ᵀ * (Q₁ᵀ * Q₁) * crossGramian c k ℓ) * Q₂ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q₂ᵀ * ((crossGramian c k ℓ)ᵀ * crossGramian c k ℓ) * Q₂ := by rw [hQ₁, Matrix.mul_one]
      _ = Q₂ᵀ * (α • 1) * Q₂ := by rw [hc]
      _ = α • (Q₂ᵀ * Q₂) := by simp
      _ = α • 1 := by rw [hQ₂]
  exact ⟨aux b b', aux b' b⟩

/-- Basis-invariance of the squared Frobenius norm
$\|G_{k\ell}\|_F^2 = \sum_{i,j} (G_{k\ell})_{ij}^2$ of the cross-Gramian. -/
theorem sum_sq_crossGramian_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b b' : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n) :
    (∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r, (crossGramian b' k ℓ i j) ^ 2 := by
  have htr : ∀ M : Matrix (Fin r) (Fin r) ℝ,
      (∑ i : Fin r, ∑ j : Fin r, (M i j) ^ 2) = (Mᵀ * M).trace := by
    intro M
    rw [Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  rw [htr, htr, crossGramian_change_bases b b' k ℓ]
  let Q₁ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i i' ↦ inner ℝ (b' k i) (b k i')
  let Q₂ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j' j ↦ inner ℝ (b ℓ j') (b' ℓ j)
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := (changeOfBasis_orth (b' k) (b k)).1
  have hQ₂ : Q₂ * Q₂ᵀ = 1 := (changeOfBasis_orth (b ℓ) (b' ℓ)).2
  change ((crossGramian b k ℓ)ᵀ * crossGramian b k ℓ).trace =
    ((Q₁ * crossGramian b k ℓ * Q₂)ᵀ * (Q₁ * crossGramian b k ℓ * Q₂)).trace
  have hmid : (Q₁ * crossGramian b k ℓ * Q₂)ᵀ * (Q₁ * crossGramian b k ℓ * Q₂) =
      Q₂ᵀ * ((crossGramian b k ℓ)ᵀ * crossGramian b k ℓ * Q₂) := by
    calc
      (Q₁ * crossGramian b k ℓ * Q₂)ᵀ * (Q₁ * crossGramian b k ℓ * Q₂)
          = Q₂ᵀ * ((crossGramian b k ℓ)ᵀ * (Q₁ᵀ * Q₁) * crossGramian b k ℓ * Q₂) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q₂ᵀ * ((crossGramian b k ℓ)ᵀ * crossGramian b k ℓ * Q₂) := by rw [hQ₁, Matrix.mul_one]
  rw [hmid, Matrix.trace_mul_comm Q₂ᵀ, Matrix.mul_assoc, hQ₂, Matrix.mul_one]

/-- A family of $r$-dimensional subspaces $\{S_k\}_{k \in [n]}$ of a real inner product space $V$
is equi-isoclinic if there exists $\alpha \ge 0$ such that $G_{k\ell}^T G_{k\ell} = \alpha I_r$
for every $k \neq \ell$ (for all choices of orthonormal bases). -/
def IsEquiIsoclinic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) : Prop :=
  (∀ k, FiniteDimensional ℝ (S k) ∧ Module.finrank ℝ (S k) = r) ∧
    ∃ α : ℝ, 0 ≤ α ∧
      ∀ (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n),
        k ≠ ℓ → (crossGramian b k ℓ)ᵀ * crossGramian b k ℓ = α • 1

theorem isEquiIsoclinic_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) :
    IsEquiIsoclinic r S =
      ((∀ k, FiniteDimensional ℝ (S k) ∧ Module.finrank ℝ (S k) = r) ∧
        ∃ α : ℝ, 0 ≤ α ∧
          ∀ (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n),
            k ≠ ℓ → (crossGramian b k ℓ)ᵀ * crossGramian b k ℓ = α • 1) := by rfl

theorem isEquiIsoclinic_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) :
    IsEquiIsoclinic r S ↔
      (∀ k, FiniteDimensional ℝ (S k) ∧ Module.finrank ℝ (S k) = r) ∧
        ∃ α : ℝ, 0 ≤ α ∧
          ∀ (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n),
            k ≠ ℓ → (crossGramian b k ℓ)ᵀ * crossGramian b k ℓ = α • 1 := Iff.rfl

/-- Existential-basis characterization of `IsEquiIsoclinic`: checking $G_{k\ell}^T G_{k\ell} =
\alpha I_r$ for a single choice of orthonormal bases suffices. -/
theorem isEquiIsoclinic_iff_exists_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) :
    IsEquiIsoclinic r S ↔
      ∃ (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (α : ℝ),
        0 ≤ α ∧ ∀ k ℓ : Fin n, k ≠ ℓ → (crossGramian b k ℓ)ᵀ * crossGramian b k ℓ = α • 1 := by
  refine ⟨fun ⟨hdim, α, hα, hb⟩ ↦ ?_, fun ⟨b₀, α, hα, hb₀⟩ ↦ ?_⟩
  · let b₀ : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k) := fun k ↦ by
      have : FiniteDimensional ℝ (S k) := (hdim k).1
      exact (stdOrthonormalBasis ℝ (S k)).reindex (finCongr (hdim k).2)
    exact ⟨b₀, α, hα, hb b₀⟩
  · refine ⟨fun k ↦ ⟨Module.Finite.of_basis (b₀ k).toBasis,
        by rw [Module.finrank_eq_card_basis (b₀ k).toBasis, Fintype.card_fin]⟩,
      α, hα, fun b k ℓ hne ↦ ?_⟩
    exact (crossGramian_transpose_mul_self_eq_smul_one_iff b₀ b k ℓ α).mp (hb₀ k ℓ hne)

/-- A family of $r$-dimensional subspaces $\{S_k\}_{k \in [n]}$ of a positive-dimensional
finite-dimensional real inner product space $V$ forms a tight fusion frame if
$\frac{1}{n^2} \sum_{k,\ell \in [n]} \|G_{k\ell}\|_F^2 = \frac{r^2}{\dim V}$. -/
def IsTightFusionFrame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) : Prop :=
  0 < n ∧ 0 < Module.finrank ℝ V ∧ (∀ k, Module.finrank ℝ (S k) = r) ∧
    ∀ b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k),
      (1 / (n : ℝ) ^ 2) *
          (∑ k : Fin n, ∑ ℓ : Fin n, ∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
        (r : ℝ) ^ 2 / (Module.finrank ℝ V : ℝ)

theorem isTightFusionFrame_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) :
    IsTightFusionFrame r S =
      (0 < n ∧ 0 < Module.finrank ℝ V ∧ (∀ k, Module.finrank ℝ (S k) = r) ∧
        ∀ b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k),
          (1 / (n : ℝ) ^ 2) *
              (∑ k : Fin n, ∑ ℓ : Fin n, ∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
            (r : ℝ) ^ 2 / (Module.finrank ℝ V : ℝ)) := by rfl

theorem isTightFusionFrame_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) :
    IsTightFusionFrame r S ↔
      0 < n ∧ 0 < Module.finrank ℝ V ∧ (∀ k, Module.finrank ℝ (S k) = r) ∧
        ∀ b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k),
          (1 / (n : ℝ) ^ 2) *
              (∑ k : Fin n, ∑ ℓ : Fin n, ∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
            (r : ℝ) ^ 2 / (Module.finrank ℝ V : ℝ) := Iff.rfl

/-- Existential-basis characterization of `IsTightFusionFrame`. -/
theorem isTightFusionFrame_iff_exists_basis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (r : ℕ) {n : ℕ} (S : Fin n → Submodule ℝ V) :
    IsTightFusionFrame r S ↔
      0 < n ∧ 0 < Module.finrank ℝ V ∧
        ∃ b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k),
          (1 / (n : ℝ) ^ 2) *
              (∑ k : Fin n, ∑ ℓ : Fin n, ∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
            (r : ℝ) ^ 2 / (Module.finrank ℝ V : ℝ) := by
  refine ⟨fun ⟨hn, hV, hdim, hb⟩ ↦ ?_, fun ⟨hn, hV, b₀, hb₀⟩ ↦ ?_⟩
  · have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos hV
    let b₀ : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k) :=
      fun k ↦ (stdOrthonormalBasis ℝ (S k)).reindex (finCongr (hdim k))
    exact ⟨hn, hV, b₀, hb b₀⟩
  · refine ⟨hn, hV,
      fun k ↦ by rw [Module.finrank_eq_card_basis (b₀ k).toBasis, Fintype.card_fin],
      fun b ↦ ?_⟩
    simp_rw [← sum_sq_crossGramian_eq b₀ b]
    exact hb₀

/-- Squared Frobenius norm of the cross-Gramian equals the ambient real trace of the product of
the orthogonal projections `S k` and `S ℓ`. -/
theorem sum_sq_crossGramian_eq_re_trace_starProjection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) (k ℓ : Fin n) :
    (∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
      RCLike.re (LinearMap.trace ℝ V
        ((S k).starProjection.toLinearMap ∘ₗ (S ℓ).starProjection.toLinearMap)) := by
  change (∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
    LinearMap.trace ℝ V ((S k).starProjection.toLinearMap ∘ₗ (S ℓ).starProjection.toLinearMap)
  rw [← LinearMap.trace_starProjection_comp_starProjection ((S ℓ).starProjection.toLinearMap) (S k),
    LinearMap.trace_starProjection_comp_eq_sum_inner _ (S k) (b k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : ((S ℓ).starProjection.toLinearMap ((b k i : S k) : V)) =
      ∑ j : Fin r, inner ℝ ((b ℓ j : S ℓ) : V) ((b k i : S k) : V) • ((b ℓ j : S ℓ) : V) := by
    have hsub := congrArg (Submodule.subtype (S ℓ))
      ((b ℓ).sum_repr ((S ℓ).orthogonalProjectionOnto ((b k i : S k) : V)))
    simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply] at hsub
    refine hsub.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [(S ℓ).inner_orthogonalProjectionOnto_eq_of_mem_left (b ℓ j) ((b k i : S k) : V)]
    rfl
  rw [hproj, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, crossGramian_apply, real_inner_comm ((b ℓ j : S ℓ) : V), sq]

/-- Total squared Frobenius norm of the cross-Gramians equals the Casazza–Fickus fusion frame
potential `PaperLib.FusionFrame.potential ℝ S`. -/
theorem sum_sum_sq_crossGramian_eq_potential
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {r n : ℕ} {S : Fin n → Submodule ℝ V}
    (b : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k)) :
    (∑ k : Fin n, ∑ ℓ : Fin n, ∑ i : Fin r, ∑ j : Fin r, (crossGramian b k ℓ i j) ^ 2) =
      PaperLib.FusionFrame.potential ℝ S := by
  rw [PaperLib.FusionFrame.potential_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦
    sum_sq_crossGramian_eq_re_trace_starProjection b k ℓ

open PaperLib.FusionFrame in
/-- Bridge identifying the paper's equidimensional Frobenius tight fusion frame predicate
`IsTightFusionFrame r S` (for `0 < r`) with `PaperLib.InnerProductSpace.IsTightFusionFrame S 1`
via the Casazza–Fickus fusion frame potential theorem. -/
theorem isTightFusionFrame_iff_paperLib
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {r n : ℕ} (hr : 0 < r) (S : Fin n → Submodule ℝ V) :
    IsTightFusionFrame r S ↔
      0 < n ∧ 0 < Module.finrank ℝ V ∧ (∀ k, Module.finrank ℝ (S k) = r) ∧
        PaperLib.InnerProductSpace.IsTightFusionFrame S 1 := by
  rw [isTightFusionFrame_def, PaperLib.InnerProductSpace.isTightFusionFrame_iff]
  refine ⟨fun ⟨hn, hV, hdim, hb⟩ ↦ ⟨hn, hV, hdim, ?_⟩,
    fun ⟨hn, hV, hdim, htight⟩ ↦ ⟨hn, hV, hdim, ?_⟩⟩
  · have : Nontrivial V := Module.finrank_pos_iff.mp hV
    have hne : ∃ k : Fin n, S k ≠ ⊥ := by
      refine ⟨⟨0, hn⟩, fun hbot ↦ ?_⟩
      have hk := hdim ⟨0, hn⟩
      rw [hbot, finrank_bot] at hk
      omega
    let b₀ : ∀ k : Fin n, OrthonormalBasis (Fin r) ℝ (S k) :=
      fun k ↦ (stdOrthonormalBasis ℝ (S k)).reindex (finCongr (hdim k))
    have hpot := hb b₀
    rw [sum_sum_sq_crossGramian_eq_potential b₀] at hpot
    have hsum_dim : ∑ k : Fin n, (Module.finrank ℝ (S k) : ℝ) = (n : ℝ) * (r : ℝ) := by
      simp_rw [hdim]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine (potential_eq_sq_sum_finrank_div_finrank_iff_exists_isTightFusionFrameWithBound
      hne).mp ?_
    rw [hsum_dim]
    calc
      potential ℝ S
          = (n : ℝ) ^ 2 * ((1 / (n : ℝ) ^ 2) * potential ℝ S) := by field_simp [hn_ne]
      _ = (n : ℝ) ^ 2 * ((r : ℝ) ^ 2 / (Module.finrank ℝ V : ℝ)) := by rw [hpot]
      _ = ((n : ℝ) * (r : ℝ)) ^ 2 / (Module.finrank ℝ V : ℝ) := by ring
  · have : Nontrivial V := Module.finrank_pos_iff.mp hV
    have hne : ∃ k : Fin n, S k ≠ ⊥ := by
      refine ⟨⟨0, hn⟩, fun hbot ↦ ?_⟩
      have hk := hdim ⟨0, hn⟩
      rw [hbot, finrank_bot] at hk
      omega
    have hpot := (potential_eq_sq_sum_finrank_div_finrank_iff_exists_isTightFusionFrameWithBound
      hne).mpr htight
    have hsum_dim : ∑ k : Fin n, (Module.finrank ℝ (S k) : ℝ) = (n : ℝ) * (r : ℝ) := by
      simp_rw [hdim]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    intro b
    rw [sum_sum_sq_crossGramian_eq_potential b, hpot, hsum_dim]
    field_simp [hn_ne]

/-- Every equidimensional `IsTightFusionFrame r S` with `0 < r` in a finite-dimensional real inner
product space satisfies `PaperLib.InnerProductSpace.IsTightFusionFrame S 1`. -/
theorem IsTightFusionFrame.to_paperLib
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {r n : ℕ} (hr : 0 < r) {S : Fin n → Submodule ℝ V} (hS : IsTightFusionFrame r S) :
    PaperLib.InnerProductSpace.IsTightFusionFrame S 1 :=
  ((isTightFusionFrame_iff_paperLib hr S).mp hS).2.2.2

end FusionFrames

end Papers.arxiv_2101_11756
