module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Songfeng Lu, "Hash function
   based on controlled alternate quantum walks with memory", arXiv:2105.14788v2,
   https://arxiv.org/abs/2105.14788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# One-Dimensional Controlled Quantum Walk with One- and Two-Step Memory (CQWM)

This module formalizes Section 2 (`main.tex:146-204`, Equations (1)–(8)) of Qing Zhou and
Songfeng Lu, *Hash function based on controlled alternate quantum walks with memory*
(`arXiv:2105.14788v2`).

## Main definitions

- `Papers.arxiv_2105_14788.InternalState`: 4-term internal register `(dr₂, dr₁, c) ∈ ℤ₂³`.
- `Papers.arxiv_2105_14788.internalStateEquiv`: bijection between `InternalState` and `Fin 8`
  encoding `j = 4 * dr₁ + 2 * dr₂ + c` with Equation (5) decoding formulas.
- `Papers.arxiv_2105_14788.generalCoinMatrix`, `Papers.arxiv_2105_14788.coinMatrix`:
  general $2 \times 2$ coin and reflection coin operators $C^{(0)}, C^{(1)}$ (Equations (3)–(4)).
- `Papers.arxiv_2105_14788.dirPerm0`, `Papers.arxiv_2105_14788.dirPerm1`,
  `Papers.arxiv_2105_14788.dirMatrix`, `Papers.arxiv_2105_14788.dirOp`:
  direction-determine operators $D^{(0)}$ (QW1M) and $D^{(1)}$ (QW2M) (Equations (6)–(7)).
- `Papers.arxiv_2105_14788.lineShiftEquiv`, `Papers.arxiv_2105_14788.cycleShiftEquiv`,
  `Papers.arxiv_2105_14788.shiftOp`: conditional shift operators $S$ on $\mathbb{Z}$ and
  $\mathbb{Z}_n$ (Equation (8)).
- `Papers.arxiv_2105_14788.generalStepOp`, `Papers.arxiv_2105_14788.stepOp`,
  `Papers.arxiv_2105_14788.walkOp`: one-step $U^{(b)}$ and $t$-step $U_{msg}$ evolution
  operators (Equations (1)–(2)).

## Main results

- `Papers.arxiv_2105_14788.coinMatrix_mem_unitaryGroup`: $C(\theta) \in U(2)$.
- `Papers.arxiv_2105_14788.dirPerm0_encode`, `Papers.arxiv_2105_14788.dirPerm1_encode`:
  equivalence of 4-term and 2-term direction-determine maps (Equations (6)–(7)).
- `Papers.arxiv_2105_14788.dirMatrix_mem_unitaryGroup`: $D^{(0)}, D^{(1)} \in U(8)$.
- `Papers.arxiv_2105_14788.shiftOp_mem_unitaryGroup`: $S \in U(8n)$.
- `Papers.arxiv_2105_14788.stepOp_mem_unitaryGroup`,
  `Papers.arxiv_2105_14788.walkOp_mem_unitaryGroup`: unitarity and norm preservation of
  $U^{(b)}$ and $U_{msg}$.
-/

public section

namespace Papers.arxiv_2105_14788

open scoped Matrix ComplexOrder

/-! ### 4-term and 2-term internal basis correspondence (Equation (5)) -/

/-- Internal state `(dr₂, dr₁, c)` of the controlled quantum walk with one- and two-step memory:
`dr₂` is the penultimate step direction, `dr₁` is the most recent step direction (`0` left,
`1` right), and `c` is the coin state (`main.tex` §2, line 147). -/
@[ext]
structure InternalState where
  /-- Direction of the penultimate step (`dr₂ ∈ ℤ₂`). -/
  dr2 : Fin 2
  /-- Direction of the most recent step (`dr₁ ∈ ℤ₂`). -/
  dr1 : Fin 2
  /-- Coin state (`c ∈ ℤ₂`). -/
  coin : Fin 2
  deriving DecidableEq

/-- Encoding of a 4-term internal state `(dr₂, dr₁, c)` into `j = 4 dr₁ + 2 dr₂ + c ∈ ℤ₈`
(`main.tex` §2, line 177). -/
def encodeInternal (s : InternalState) : Fin 8 :=
  ⟨4 * s.dr1.val + 2 * s.dr2.val + s.coin.val, by omega⟩

/-- Decoding of a 2-term internal index `j ∈ ℤ₈` into `(dr₂, dr₁, c)` via Equation (5)
(`main.tex:178-184`):
- `c = j mod 2`
- `dr₂ = (j mod 4 - j mod 2) / 2`
- `dr₁ = (j - j mod 4) / 4`. -/
def decodeInternal (j : Fin 8) : InternalState where
  dr2 := ⟨(j.val % 4 - j.val % 2) / 2, by omega⟩
  dr1 := ⟨(j.val - j.val % 4) / 4, by omega⟩
  coin := ⟨j.val % 2, by omega⟩

/-- Equation (5) is the left inverse of `encodeInternal`. -/
theorem decodeInternal_encodeInternal (s : InternalState) :
    decodeInternal (encodeInternal s) = s := by
  rcases s with ⟨dr2, dr1, coin⟩
  fin_cases dr2 <;> fin_cases dr1 <;> fin_cases coin <;> decide

/-- Equation (5) is the right inverse of `encodeInternal`. -/
theorem encodeInternal_decodeInternal (j : Fin 8) :
    encodeInternal (decodeInternal j) = j := by
  fin_cases j <;> decide

/-- Canonical bijection between 4-term internal states `(dr₂, dr₁, c)` and 2-term indices `j ∈ ℤ₈`
(`main.tex:177-184`, Equation (5)). -/
def internalStateEquiv : InternalState ≃ Fin 8 where
  toFun := encodeInternal
  invFun := decodeInternal
  left_inv := decodeInternal_encodeInternal
  right_inv := encodeInternal_decodeInternal

instance instFintypeInternalState : Fintype InternalState :=
  Fintype.ofEquiv (Fin 8) internalStateEquiv.symm

/-- Value of `internalStateEquiv` on `(dr₂, dr₁, c)`. -/
theorem internalStateEquiv_apply (s : InternalState) :
    internalStateEquiv s = encodeInternal s := by rfl

/-- Explicit encoding value `internalStateEquiv ⟨dr₂, dr₁, c⟩ = 4 dr₁ + 2 dr₂ + c`. -/
theorem internalStateEquiv_mk (dr2 dr1 coin : Fin 2) :
    internalStateEquiv ⟨dr2, dr1, coin⟩ = ⟨4 * dr1.val + 2 * dr2.val + coin.val, by omega⟩ := by
  rfl

/-- Value of `internalStateEquiv.symm` on `j ∈ ℤ₈`. -/
theorem internalStateEquiv_symm_apply (j : Fin 8) :
    internalStateEquiv.symm j = decodeInternal j := by rfl

/-- Explicit Equation (5) component formulas for `decodeInternal j`. -/
theorem decodeInternal_components (j : Fin 8) :
    (decodeInternal j).coin.val = j.val % 2 ∧
    (decodeInternal j).dr2.val = (j.val % 4 - j.val % 2) / 2 ∧
    (decodeInternal j).dr1.val = (j.val - j.val % 4) / 4 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Decomposition `Fin 4 × Fin 2 ≃ Fin 8` splitting `j = 2 k + c` into the memory pair
`k = 2 dr₁ + dr₂ ∈ Fin 4` and the coin bit `c ∈ Fin 2`. -/
def memCoinEquiv : Fin 4 × Fin 2 ≃ Fin 8 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨k, c⟩
    fin_cases k <;> fin_cases c <;> decide
  right_inv j := by
    fin_cases j <;> decide

/-! ### Auxiliary unitarity lemmas for permutation and Kronecker operators -/

/-- Every permutation matrix over `ℂ` is unitary. -/
theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Reindexing a unitary matrix along a bijection preserves unitarity. -/
theorem reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_reindex]
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Equiv.sum_comp e.symm (fun k ↦ Uᴴ (e.symm i) k * U k (e.symm j))]
  have hij := congrFun (congrFun hU (e.symm i)) (e.symm j)
  simpa [Matrix.mul_apply, Matrix.one_apply] using hij

/-- The tensor product `I ⊗ U` (`Cslib.Quantum.oneKronecker U`) preserves unitarity. -/
theorem oneKronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    Cslib.Quantum.oneKronecker (ι := ι) U ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [← map_star, ← map_mul, hU, map_one]

/-- Action of a permutation matrix `σ⁻¹.permMatrix ℂ` on a computational basis ket. -/
theorem permMatrix_inv_toEuclideanLin_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    (σ⁻¹.permMatrix ℂ).toEuclideanLin (Cslib.Quantum.ket x) = Cslib.Quantum.ket (σ x) := by
  ext y
  change ((σ⁻¹.permMatrix ℂ) *ᵥ (Cslib.Quantum.ket x).ofLp) y = (Cslib.Quantum.ket (σ x)).ofLp y
  rw [Matrix.permMatrix_mulVec, Function.comp_apply, Cslib.Quantum.ket_apply,
    Cslib.Quantum.ket_apply]
  have hiff : σ.symm y = x ↔ y = σ x := Equiv.symm_apply_eq σ
  simp [hiff]

/-- Action of any matrix `M` on `ket x` expressed in coordinates. -/
theorem toEuclideanLin_ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : ι) :
    (M.toEuclideanLin (Cslib.Quantum.ket x)).ofLp y = M y x := by
  change (M *ᵥ (Cslib.Quantum.ket x).ofLp) y = M y x
  simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]

/-- Action of a matrix product on `EuclideanSpace ℂ ι`. -/
theorem toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  ext i
  change ((A * B) *ᵥ ψ.ofLp) i = (A *ᵥ (B *ᵥ ψ.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Unitary matrices preserve the `ℓ²` norm on `EuclideanSpace ℂ ι`. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖U.toEuclideanLin ψ‖ = ‖ψ‖ := by
  have hclm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU ψ
  simpa [Matrix.toEuclideanCLM_apply] using hclm

/-! ### Coin operators `C^{(0)}, C^{(1)}` (Equations (3)–(4)) -/

/-- General $2 \times 2$ coin matrix `[[a, b], [c, d]]` over `ℂ`
(`main.tex` §5.1, lines 460, 498). -/
def generalCoinMatrix (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

/-- Entry `(0, 0)` of `generalCoinMatrix`. -/
@[simp]
theorem generalCoinMatrix_zero_zero (a b c d : ℂ) : generalCoinMatrix a b c d 0 0 = a := by rfl

/-- Entry `(0, 1)` of `generalCoinMatrix`. -/
@[simp]
theorem generalCoinMatrix_zero_one (a b c d : ℂ) : generalCoinMatrix a b c d 0 1 = b := by rfl

/-- Entry `(1, 0)` of `generalCoinMatrix`. -/
@[simp]
theorem generalCoinMatrix_one_zero (a b c d : ℂ) : generalCoinMatrix a b c d 1 0 = c := by rfl

/-- Entry `(1, 1)` of `generalCoinMatrix`. -/
@[simp]
theorem generalCoinMatrix_one_one (a b c d : ℂ) : generalCoinMatrix a b c d 1 1 = d := by rfl

/-- Parameterized $2 \times 2$ reflection coin operator
`C(θ) = [[cos θ, sin θ], [sin θ, -cos θ]]` used for `C^{(0)} = C(θ₀)` and `C^{(1)} = C(θ₁)`
(`main.tex:158-172`, Equations (3)–(4)). -/
noncomputable def coinMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  generalCoinMatrix (Real.cos θ : ℂ) (Real.sin θ : ℂ) (Real.sin θ : ℂ) (-(Real.cos θ : ℂ))

/-- `coinMatrix θ` is Hermitian for every real angle `θ`. -/
theorem coinMatrix_isHermitian (θ : ℝ) : (coinMatrix θ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coinMatrix, Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- `coinMatrix θ` is an involution: `C(θ) * C(θ) = I₂`. -/
theorem coinMatrix_mul_self (θ : ℝ) : coinMatrix θ * coinMatrix θ = 1 := by
  ext i j
  have hcs : ((Real.cos θ : ℂ)) ^ 2 + ((Real.sin θ : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply,
      coinMatrix, generalCoinMatrix_zero_zero, generalCoinMatrix_zero_one,
      generalCoinMatrix_one_zero, generalCoinMatrix_one_one, Fin.zero_eta, Fin.mk_one]
  · simp only [↓reduceIte]
    linear_combination hcs
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    ring
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    ring
  · simp only [↓reduceIte]
    linear_combination hcs

/-- `coinMatrix θ` is unitary for every real angle `θ` (Equations (3)–(4)). -/
theorem coinMatrix_mem_unitaryGroup (θ : ℝ) :
    coinMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (coinMatrix_isHermitian θ).mem_unitaryGroup_of_mul_self (coinMatrix_mul_self θ)

/-- Determinant of `coinMatrix θ` equals `-1`. -/
theorem coinMatrix_det (θ : ℝ) : (coinMatrix θ).det = -1 := by
  have hcs : ((Real.cos θ : ℂ)) ^ 2 + ((Real.sin θ : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [Matrix.det_fin_two]
  simp only [coinMatrix, generalCoinMatrix_zero_zero, generalCoinMatrix_zero_one,
    generalCoinMatrix_one_zero, generalCoinMatrix_one_one]
  linear_combination -hcs

/-- Eight-dimensional coin block operator `I₄ ⊗ C` in 2-term basis `Fin 8`. -/
noncomputable def coinBlockMatrix (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.reindex memCoinEquiv memCoinEquiv (Cslib.Quantum.oneKronecker (ι := Fin 4) C)

/-- Unitarity of `coinBlockMatrix C` whenever `C` is unitary. -/
theorem coinBlockMatrix_mem_unitaryGroup {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    coinBlockMatrix C ∈ Matrix.unitaryGroup (Fin 8) ℂ :=
  reindex_mem_unitaryGroup memCoinEquiv (oneKronecker_mem_unitaryGroup hC)

/-- Cycle coin operator `I_{4n} ⊗ C = I_n ⊗ (I₄ ⊗ C)` on `ZMod n × Fin 8` (`main.tex:155`). -/
noncomputable def generalCoinOp (n : ℕ) [NeZero n] (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ZMod n × Fin 8) (ZMod n × Fin 8) ℂ :=
  Cslib.Quantum.oneKronecker (ι := ZMod n) (coinBlockMatrix C)

/-- Parameterized cycle coin operator `I_{4n} ⊗ C(θ)` on `ZMod n × Fin 8`. -/
noncomputable def coinOp (n : ℕ) [NeZero n] (θ : ℝ) :
    Matrix (ZMod n × Fin 8) (ZMod n × Fin 8) ℂ :=
  generalCoinOp n (coinMatrix θ)

/-- Unitarity of `generalCoinOp n C` whenever `C` is unitary. -/
theorem generalCoinOp_mem_unitaryGroup (n : ℕ) [NeZero n] {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    generalCoinOp n C ∈ Matrix.unitaryGroup (ZMod n × Fin 8) ℂ :=
  oneKronecker_mem_unitaryGroup (coinBlockMatrix_mem_unitaryGroup hC)

/-- Unitarity of `coinOp n θ` for every real angle `θ`. -/
theorem coinOp_mem_unitaryGroup (n : ℕ) [NeZero n] (θ : ℝ) :
    coinOp n θ ∈ Matrix.unitaryGroup (ZMod n × Fin 8) ℂ :=
  generalCoinOp_mem_unitaryGroup n (coinMatrix_mem_unitaryGroup θ)

/-- Entry evaluation of `generalCoinOp n C`. -/
theorem generalCoinOp_apply (n : ℕ) [NeZero n] (C : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : ZMod n) (i j : Fin 8) :
    generalCoinOp n C (x, i) (y, j) =
      if x = y then
        if i.val / 2 = j.val / 2 then C ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ else 0
      else 0 := by
  simp only [generalCoinOp, coinBlockMatrix, Cslib.Quantum.oneKronecker_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hf1 : ∀ k : Fin 8, (memCoinEquiv.symm k).1 = ⟨k.val / 2, by omega⟩ := fun _ ↦ rfl
  have hf2 : ∀ k : Fin 8, (memCoinEquiv.symm k).2 = ⟨k.val % 2, by omega⟩ := fun _ ↦ rfl
  simp only [hf1, hf2, Fin.mk.injEq]
  by_cases hxy : x = y
  · by_cases hij : i.val / 2 = j.val / 2
    · simp [hxy, hij]
    · simp [hxy, hij]
  · simp [hxy]

/-! ### Direction-determine operators `D^{(0)}, D^{(1)}` (Equations (6)–(7)) -/

/-- QW1M direction-determine map `DT₀ : (dr₁, c) ↦ (dr₁ ⊕ c̄, c)` (`main.tex:175`). -/
def dt0 (dr1 c : Fin 2) : Fin 2 × Fin 2 :=
  (dr1 + (1 + c), c)

/-- 4-term QW1M direction-determine map `D^{(0)} : (dr₂, dr₁, c) ↦ (dr₂, dr₁ ⊕ c̄, c)`
(`main.tex:175`). -/
def dirMap0FourTerm (s : InternalState) : InternalState :=
  ⟨s.dr2, s.dr1 + (1 + s.coin), s.coin⟩

/-- 4-term QW2M direction-determine map `D^{(1)} = DT₁ : (dr₂, dr₁, c) ↦ (dr₁, dr₂ ⊕ c̄, c)`
(`main.tex:175`). -/
def dirMap1FourTerm (s : InternalState) : InternalState :=
  ⟨s.dr1, s.dr2 + (1 + s.coin), s.coin⟩

/-- 2-term QW1M direction-determine map `D^{(0)}` from Equation (6) (`main.tex:190-192`):
`j ↦ 4 [(j - j mod 4)/4 ⊕ (j mod 2) ⊕ 1] + j mod 4`. -/
def dirPerm0 (j : Fin 8) : Fin 8 :=
  ⟨4 * (((j.val - j.val % 4) / 4 + j.val % 2 + 1) % 2) + j.val % 4, by omega⟩

/-- 2-term QW2M direction-determine map `D^{(1)}` from Equation (7) (`main.tex:194-196`):
`j ↦ 4 [(j mod 4 - j mod 2)/2 ⊕ (j mod 2) ⊕ 1] + (j - j mod 4)/2 + j mod 2`. -/
def dirPerm1 (j : Fin 8) : Fin 8 :=
  ⟨4 * (((j.val % 4 - j.val % 2) / 2 + j.val % 2 + 1) % 2) +
      (j.val - j.val % 4) / 2 + j.val % 2, by omega⟩

/-- Equivalence of 4-term and 2-term `D^{(0)}` under `internalStateEquiv` (Equation (6)). -/
theorem dirPerm0_encode (s : InternalState) :
    dirPerm0 (internalStateEquiv s) = internalStateEquiv (dirMap0FourTerm s) := by
  rcases s with ⟨dr2, dr1, coin⟩
  fin_cases dr2 <;> fin_cases dr1 <;> fin_cases coin <;> decide

/-- Equivalence of 4-term and 2-term `D^{(1)}` under `internalStateEquiv` (Equation (7)). -/
theorem dirPerm1_encode (s : InternalState) :
    dirPerm1 (internalStateEquiv s) = internalStateEquiv (dirMap1FourTerm s) := by
  rcases s with ⟨dr2, dr1, coin⟩
  fin_cases dr2 <;> fin_cases dr1 <;> fin_cases coin <;> decide

/-- `dirPerm0` is an involution on `Fin 8`. -/
theorem dirPerm0_involutive : Function.Involutive dirPerm0 := by
  intro j
  fin_cases j <;> decide

/-- `dirPerm0` as a permutation of `Fin 8`. -/
def dirEquiv0 : Equiv.Perm (Fin 8) :=
  dirPerm0_involutive.toPerm dirPerm0

/-- Explicit inverse of `dirPerm1` on `Fin 8` (`dirPerm1` has order 4). -/
def dirPerm1Inv (j : Fin 8) : Fin 8 :=
  dirPerm1 (dirPerm1 (dirPerm1 j))

/-- `dirPerm1` has order 4: fourfold iteration is the identity. -/
theorem dirPerm1_pow_four (j : Fin 8) :
    dirPerm1 (dirPerm1 (dirPerm1 (dirPerm1 j))) = j := by
  fin_cases j <;> decide

/-- `dirPerm1` as a permutation of `Fin 8`. -/
def dirEquiv1 : Equiv.Perm (Fin 8) where
  toFun := dirPerm1
  invFun := dirPerm1Inv
  left_inv := dirPerm1_pow_four
  right_inv j := by
    fin_cases j <;> decide

/-- Controlled direction-determine permutation: `false` selects `D^{(0)}` (QW1M) and `true`
selects `D^{(1)}` (QW2M). -/
def dirEquiv (b : Bool) : Equiv.Perm (Fin 8) :=
  if b then dirEquiv1 else dirEquiv0

/-- Explicit lookup table of `dirEquiv false` (`D^{(0)}`, Equation (6)). -/
theorem dirEquiv_false_table :
    dirEquiv false 0 = 4 ∧ dirEquiv false 1 = 1 ∧ dirEquiv false 2 = 6 ∧
    dirEquiv false 3 = 3 ∧ dirEquiv false 4 = 0 ∧ dirEquiv false 5 = 5 ∧
    dirEquiv false 6 = 2 ∧ dirEquiv false 7 = 7 := by
  decide

/-- Explicit lookup table of `dirEquiv true` (`D^{(1)}`, Equation (7)). -/
theorem dirEquiv_true_table :
    dirEquiv true 0 = 4 ∧ dirEquiv true 1 = 1 ∧ dirEquiv true 2 = 0 ∧
    dirEquiv true 3 = 5 ∧ dirEquiv true 4 = 6 ∧ dirEquiv true 5 = 3 ∧
    dirEquiv true 6 = 2 ∧ dirEquiv true 7 = 7 := by
  decide

/-- Controlled $8 \times 8$ direction-determine matrix `D^{(b)}` acting on basis states as
`|j⟩ ↦ |dirEquiv b j⟩` (`main.tex:190-197`, Equations (6)–(7)). -/
def dirMatrix (b : Bool) : Matrix (Fin 8) (Fin 8) ℂ :=
  (dirEquiv b)⁻¹.permMatrix ℂ

/-- Action of `dirMatrix b` on a 2-term basis ket `|j⟩`. -/
theorem dirMatrix_toEuclideanLin_ket (b : Bool) (j : Fin 8) :
    (dirMatrix b).toEuclideanLin (Cslib.Quantum.ket j) =
      Cslib.Quantum.ket (dirEquiv b j) :=
  permMatrix_inv_toEuclideanLin_ket (dirEquiv b) j

/-- Both `D^{(0)}` and `D^{(1)}` are unitary $8 \times 8$ matrices (`main.tex:197`). -/
theorem dirMatrix_mem_unitaryGroup (b : Bool) :
    dirMatrix b ∈ Matrix.unitaryGroup (Fin 8) ℂ :=
  permMatrix_mem_unitaryGroup (dirEquiv b)⁻¹

/-- Cycle direction-determine operator `I_n ⊗ D^{(b)}` on `ZMod n × Fin 8` (`main.tex:155`). -/
noncomputable def dirOp (n : ℕ) [NeZero n] (b : Bool) :
    Matrix (ZMod n × Fin 8) (ZMod n × Fin 8) ℂ :=
  Cslib.Quantum.oneKronecker (ι := ZMod n) (dirMatrix b)

/-- Unitarity of `I_n ⊗ D^{(b)}`. -/
theorem dirOp_mem_unitaryGroup (n : ℕ) [NeZero n] (b : Bool) :
    dirOp n b ∈ Matrix.unitaryGroup (ZMod n × Fin 8) ℂ :=
  oneKronecker_mem_unitaryGroup (dirMatrix_mem_unitaryGroup b)

/-- Action of `dirOp n b` on a basis ket `|x, j⟩`. -/
theorem dirOp_toEuclideanLin_ket (n : ℕ) [NeZero n] (b : Bool) (x : ZMod n) (j : Fin 8) :
    (dirOp n b).toEuclideanLin (Cslib.Quantum.ket (x, j)) =
      Cslib.Quantum.ket (x, dirEquiv b j) := by
  ext ⟨y, i⟩
  rw [toEuclideanLin_ket_apply, Cslib.Quantum.ket_apply]
  simp only [dirOp, Cslib.Quantum.oneKronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, dirMatrix]
  by_cases hxy : y = x
  · subst hxy
    have hiff : (dirEquiv b).symm i = j ↔ i = dirEquiv b j := Equiv.symm_apply_eq (dirEquiv b)
    simp [hiff]
  · simp [hxy]

/-! ### Conditional shift operator `S` on a line and on a cycle (Equation (8)) -/

/-- Step displacement `2 dr₁ - 1 = (j - j mod 4) / 2 - 1 ∈ {-1, +1}` in `ℤ`
(`main.tex:199-202`). -/
def shiftDelta (j : Fin 8) : ℤ :=
  (((j.val - j.val % 4) / 2 : ℕ) : ℤ) - 1

/-- Explicit sign of `shiftDelta j`: `-1` for `j < 4` (`dr₁ = 0`) and `+1` for `j ≥ 4`
(`dr₁ = 1`). -/
theorem shiftDelta_eq (j : Fin 8) :
    shiftDelta j = if j.val < 4 then -1 else 1 := by
  fin_cases j <;> decide

/-- `shiftDelta` agrees with `2 dr₁ - 1` under `internalStateEquiv`. -/
theorem shiftDelta_encode (s : InternalState) :
    shiftDelta (internalStateEquiv s) = 2 * (s.dr1.val : ℤ) - 1 := by
  rcases s with ⟨dr2, dr1, coin⟩
  fin_cases dr2 <;> fin_cases dr1 <;> fin_cases coin <;> decide

/-- 4-term shift map on the integer line `ℤ`: `(x, dr₂, dr₁, c) ↦ (x + 2 dr₁ - 1, dr₂, dr₁, c)`
(`main.tex:199`). -/
def lineShiftFourTerm (p : ℤ × InternalState) : ℤ × InternalState :=
  (p.1 + 2 * (p.2.dr1.val : ℤ) - 1, p.2)

/-- 2-term shift permutation on the integer line `ℤ × Fin 8` (`main.tex:199-201`). -/
def lineShiftEquiv : Equiv.Perm (ℤ × Fin 8) where
  toFun p := (p.1 + shiftDelta p.2, p.2)
  invFun p := (p.1 - shiftDelta p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Conjugation between 4-term and 2-term shift maps on the line `ℤ`. -/
theorem lineShiftEquiv_encode (x : ℤ) (s : InternalState) :
    lineShiftEquiv (x, internalStateEquiv s) =
      ((lineShiftFourTerm (x, s)).1, internalStateEquiv (lineShiftFourTerm (x, s)).2) := by
  rcases s with ⟨dr2, dr1, coin⟩
  simp only [lineShiftEquiv, Equiv.coe_fn_mk, lineShiftFourTerm, shiftDelta_encode]
  ring_nf

/-- 4-term shift map on the `n`-cycle `ZMod n` (`main.tex:199`). -/
def cycleShiftFourTerm (n : ℕ) (p : ZMod n × InternalState) :
    ZMod n × InternalState :=
  (p.1 + ((2 * p.2.dr1.val : ℕ) : ZMod n) - (1 : ZMod n), p.2)

/-- 2-term shift permutation on the `n`-cycle `ZMod n × Fin 8` from Equation (8)
(`main.tex:200-203`): `(x, j) ↦ (x + (j - j mod 4)/2 - 1 mod n, j)`. -/
def cycleShiftEquiv (n : ℕ) : Equiv.Perm (ZMod n × Fin 8) where
  toFun p := (p.1 + (shiftDelta p.2 : ZMod n), p.2)
  invFun p := (p.1 - (shiftDelta p.2 : ZMod n), p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Explicit Equation (8) formula for `cycleShiftEquiv`. -/
theorem cycleShiftEquiv_apply (n : ℕ) (x : ZMod n) (j : Fin 8) :
    cycleShiftEquiv n (x, j) =
      (x + (((j.val - j.val % 4) / 2 : ℕ) : ZMod n) - 1, j) := by
  simp only [cycleShiftEquiv, Equiv.coe_fn_mk, shiftDelta, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, add_sub_assoc]

/-- Conjugation between 4-term and 2-term shift maps on the `n`-cycle (Equation (8)). -/
theorem cycleShiftEquiv_encode (n : ℕ) (x : ZMod n) (s : InternalState) :
    cycleShiftEquiv n (x, internalStateEquiv s) =
      ((cycleShiftFourTerm n (x, s)).1, internalStateEquiv (cycleShiftFourTerm n (x, s)).2) := by
  rcases s with ⟨dr2, dr1, coin⟩
  simp only [cycleShiftEquiv, Equiv.coe_fn_mk, cycleShiftFourTerm, shiftDelta_encode]
  push_cast
  ring_nf

/-- Explicit action of `cycleShiftEquiv`: shifts left (`x - 1`) for `j < 4` and right (`x + 1`)
for `j ≥ 4`. -/
theorem cycleShiftEquiv_eq_ite (n : ℕ) (x : ZMod n) (j : Fin 8) :
    cycleShiftEquiv n (x, j) = (if j.val < 4 then x - 1 else x + 1, j) := by
  simp only [cycleShiftEquiv, Equiv.coe_fn_mk, shiftDelta_eq]
  split_ifs <;> simp [sub_eq_add_neg]

/-- Cycle conditional shift operator `S` as a matrix on `ZMod n × Fin 8` (Equation (8)). -/
def shiftOp (n : ℕ) : Matrix (ZMod n × Fin 8) (ZMod n × Fin 8) ℂ :=
  (cycleShiftEquiv n)⁻¹.permMatrix ℂ

/-- Action of `shiftOp n` on a basis ket `|x, j⟩`. -/
theorem shiftOp_toEuclideanLin_ket (n : ℕ) [NeZero n] (x : ZMod n) (j : Fin 8) :
    (shiftOp n).toEuclideanLin (Cslib.Quantum.ket (x, j)) =
      Cslib.Quantum.ket (cycleShiftEquiv n (x, j)) :=
  permMatrix_inv_toEuclideanLin_ket (cycleShiftEquiv n) (x, j)

/-- The conditional shift operator `S` on the `n`-cycle is unitary. -/
theorem shiftOp_mem_unitaryGroup (n : ℕ) [NeZero n] :
    shiftOp n ∈ Matrix.unitaryGroup (ZMod n × Fin 8) ℂ :=
  permMatrix_mem_unitaryGroup (cycleShiftEquiv n)⁻¹

/-! ### One-step `U^{(b)}` and `t`-step `U_{msg}` evolution operators (Equations (1)–(2)) -/

/-- General one-step CQWM evolution operator `S · (I_n ⊗ D^{(b)}) · (I_{4n} ⊗ C)` for an
arbitrary $2 \times 2$ coin matrix `C` (`main.tex:154-156, 460, 498`). -/
noncomputable def generalStepOp (n : ℕ) [NeZero n] (C : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    Matrix (ZMod n × Fin 8) (ZMod n × Fin 8) ℂ :=
  shiftOp n * dirOp n b * generalCoinOp n C

/-- Action of `generalStepOp n C b` factors as shift after direction-determine after coin. -/
theorem generalStepOp_toEuclideanLin_apply (n : ℕ) [NeZero n] (C : Matrix (Fin 2) (Fin 2) ℂ)
    (b : Bool) (ψ : EuclideanSpace ℂ (ZMod n × Fin 8)) :
    (generalStepOp n C b).toEuclideanLin ψ =
      (shiftOp n).toEuclideanLin ((dirOp n b).toEuclideanLin
        ((generalCoinOp n C).toEuclideanLin ψ)) := by
  unfold generalStepOp
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Parameterized one-step CQWM evolution operator `U^{(b)}` (`main.tex:154-156`, Equation (2)):
bit `false` (`0`) applies `θ₀` and `D^{(0)}` (QW1M); bit `true` (`1`) applies `θ₁` and
`D^{(1)}` (QW2M). -/
noncomputable def stepOp (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (b : Bool) :
    Matrix (ZMod n × Fin 8) (ZMod n × Fin 8) ℂ :=
  generalStepOp n (coinMatrix (if b then θ₁ else θ₀)) b

/-- Explicit expansion of `stepOp n θ₀ θ₁ false` (QW1M step). -/
theorem stepOp_false_eq (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) :
    stepOp n θ₀ θ₁ false =
      generalStepOp n (generalCoinMatrix (Real.cos θ₀ : ℂ) (Real.sin θ₀ : ℂ)
        (Real.sin θ₀ : ℂ) (-(Real.cos θ₀ : ℂ))) false := by
  rfl

/-- Explicit expansion of `stepOp n θ₀ θ₁ true` (QW2M step). -/
theorem stepOp_true_eq (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) :
    stepOp n θ₀ θ₁ true =
      generalStepOp n (generalCoinMatrix (Real.cos θ₁ : ℂ) (Real.sin θ₁ : ℂ)
        (Real.sin θ₁ : ℂ) (-(Real.cos θ₁ : ℂ))) true := by
  rfl

/-- `t`-step CQWM evolution operator `U_{msg} = U^{(m_t)} ⋯ U^{(m_2)} U^{(m_1)}` controlled by a
binary message `msg = [m₁, …, m_t]` (`main.tex:149-152`, Equation (1)). -/
noncomputable def walkOp (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (msg : List Bool) :
    Matrix (ZMod n × Fin 8) (ZMod n × Fin 8) ℂ :=
  msg.foldl (fun acc b ↦ stepOp n θ₀ θ₁ b * acc) 1

/-- Empty message produces the identity evolution `U_{[]} = I`. -/
@[simp]
theorem walkOp_nil (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) :
    walkOp n θ₀ θ₁ [] = 1 := by rfl

/-- Appending a single bit `b` left-multiplies by `U^{(b)}` (Equation (1)). -/
theorem walkOp_concat (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (msg : List Bool) (b : Bool) :
    walkOp n θ₀ θ₁ (msg ++ [b]) = stepOp n θ₀ θ₁ b * walkOp n θ₀ θ₁ msg := by
  simp [walkOp]

/-- Message concatenation composes evolutions in reverse order:
`U_{msg₁ ++ msg₂} = U_{msg₂} · U_{msg₁}`. -/
theorem walkOp_append (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (msg₁ msg₂ : List Bool) :
    walkOp n θ₀ θ₁ (msg₁ ++ msg₂) = walkOp n θ₀ θ₁ msg₂ * walkOp n θ₀ θ₁ msg₁ := by
  induction msg₂ using List.reverseRecOn with
  | nil => simp [walkOp]
  | append_singleton xs b ih =>
    rw [← List.append_assoc, walkOp_concat, walkOp_concat, ih, Matrix.mul_assoc]

/-- General one-step evolution operator is unitary whenever the coin `C` is unitary. -/
theorem generalStepOp_mem_unitaryGroup (n : ℕ) [NeZero n] {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) (b : Bool) :
    generalStepOp n C b ∈ Matrix.unitaryGroup (ZMod n × Fin 8) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (shiftOp_mem_unitaryGroup n) (dirOp_mem_unitaryGroup n b))
    (generalCoinOp_mem_unitaryGroup n hC)

/-- Each one-step evolution operator `U^{(b)}` is unitary (`main.tex:149-156`, Equation (2)). -/
theorem stepOp_mem_unitaryGroup (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (b : Bool) :
    stepOp n θ₀ θ₁ b ∈ Matrix.unitaryGroup (ZMod n × Fin 8) ℂ :=
  generalStepOp_mem_unitaryGroup n (coinMatrix_mem_unitaryGroup _) b

/-- The `t`-step CQWM evolution operator `U_{msg}` is unitary for every binary message `msg`
(`main.tex:149-152`, Equation (1)). -/
theorem walkOp_mem_unitaryGroup (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (msg : List Bool) :
    walkOp n θ₀ θ₁ msg ∈ Matrix.unitaryGroup (ZMod n × Fin 8) ℂ := by
  induction msg using List.reverseRecOn with
  | nil => exact Submonoid.one_mem _
  | append_singleton xs b ih =>
    rw [walkOp_concat]
    exact Submonoid.mul_mem _ (stepOp_mem_unitaryGroup n θ₀ θ₁ b) ih

/-- Applying `U_{msg}` preserves the `ℓ²` norm of any quantum state on `ZMod n × Fin 8`. -/
theorem norm_walkOp_toEuclideanLin (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (msg : List Bool)
    (ψ : EuclideanSpace ℂ (ZMod n × Fin 8)) :
    ‖(walkOp n θ₀ θ₁ msg).toEuclideanLin ψ‖ = ‖ψ‖ :=
  norm_toEuclideanLin_of_mem_unitaryGroup (walkOp_mem_unitaryGroup n θ₀ θ₁ msg) ψ

end Papers.arxiv_2105_14788
