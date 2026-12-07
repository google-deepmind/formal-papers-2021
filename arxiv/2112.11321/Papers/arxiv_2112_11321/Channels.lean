module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Papers.arxiv_2112_11321.Operations
public import TauCeti.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Channels, Choi Representation, Free Operations, and Convertibility (`arXiv:2112.11321v4`)

Formalization of the Choi–Jamiołkowski representation, Hilbert–Schmidt adjoints,
measure-and-prepare channels, completely positive trace non-increasing (CPTNI) maps, maximal
resource-non-generating operations `𝒪(F_in → F_out)`, and probabilistic state convertibility
from Section 2.1–2.2 of Bartosz Regula, *"Tight constraints on probabilistic convertibility of
quantum states"* (`arXiv:2112.11321v4`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_11321`:

- **Choi–Jamiołkowski matrix and evaluation**:
  `choiMatrix`, `choiMatrix_injective`, `choiMatrix_posSemidef`,
  `isClosed_range_choiMatrix_cp`.
- **Hilbert–Schmidt adjoint and measure-and-prepare maps**:
  `hsAdjoint`, `trace_mul_hsAdjoint`, `hermTraceInner_hsAdjoint`,
  `hsAdjoint_posSemidef`, `hsAdjoint_one_le_one_iff_trace_le`,
  `measurePrepareCP`, `hsAdjoint_measurePrepareCP`.
- **CPTNI maps**:
  `IsCPTNI`, `IsCPTNI.hsAdjoint_one_le_one`, `IsCPTNI.choiMatrix_le_card_smul_one`,
  `IsCPTNI.zero`, `IsCPTNI.id`, `IsCPTNI.comp`, `IsCPTNI.smul_of_mem_Icc`, `IsCPTNI.convex`.
- **Free operations and probabilistic convertibility**:
  `IsFreeOp`, `isCompact_choiMatrix_isFreeOp`, `ProbConvertsTo`,
  `probConvertsTo_of_exact`, `probConvertsTo_of_tendsto`, `probConvertsTo_iff_seq`,
  `probConvertsTo_refl`.

## Source correspondence

- `probabilistic_long_quantum.tex`, Section 2.1–2.2
  (`\label{sec:prelim}`, lines 428–482): `IsFreeOp` (Eq. 1) and `ProbConvertsTo` (Eq. 3).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder CStarAlgebra InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### 1. Choi–Jamiołkowski Matrix, Hilbert–Schmidt Adjoint, and Measure-and-Prepare Maps -/

section ChoiAndAdjoint

/-- The Choi–Jamiołkowski matrix `J_Φ ∈ M_{m × n}(ℂ)` of a `ℂ`-linear map
`Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)`, with entry `J_Φ((i, a), (j, b)) = Φ(E_{ij})_{ab}`. -/
def choiMatrix {m n : Type*} [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  fun (i, a) (j, b) ↦ Φ (Matrix.single i j 1) a b

/-- Definitional unfolding of `choiMatrix`. -/
theorem choiMatrix_def {m n : Type*} [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix Φ = fun (i, a) (j, b) ↦ Φ (Matrix.single i j 1) a b := rfl

/-- Entrywise evaluation of `choiMatrix Φ`. -/
@[simp, grind =]
theorem choiMatrix_apply {m n : Type*} [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (i : m) (a : n) (j : m) (b : n) :
    choiMatrix Φ (i, a) (j, b) = Φ (Matrix.single i j 1) a b := rfl

private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    X = ∑ i : m, ∑ j : m, X i j • Matrix.single i j 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; split_ifs with h <;> simp_all
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h <;> simp_all
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- `choiMatrix` is injective on `ℂ`-linear maps `M_m(ℂ) →ₗ[ℂ] M_n(ℂ)`. -/
theorem choiMatrix_injective {m n : Type*} [Finite m] [DecidableEq m] :
    Function.Injective (choiMatrix : (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) →
      Matrix (m × n) (m × n) ℂ) := by
  cases nonempty_fintype m
  intro Φ Ψ h
  ext X a b
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun (congrFun h (i, a)) (j, b)
  simp only [choiMatrix_apply] at hij
  rw [hij]

private lemma posSemidef_sum_conjTranspose_mul_mul_aux {k m n : Type*}
    [Fintype k] [Fintype m] [Finite n]
    (A : k → k → Matrix m m ℂ) (hA_sa : ∀ p q : k, (A p q)ᴴ = A q p)
    (hA_quad : ∀ x : k → Matrix m m ℂ,
      (∑ p : k, ∑ q : k, star (x p) * A p q * x q).PosSemidef)
    (Y : k → Matrix m n ℂ) :
    (∑ p : k, ∑ q : k, (Y p)ᴴ * A p q * Y q).PosSemidef := by
  classical
  cases nonempty_fintype n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum, Matrix.mul_apply,
      star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hqp : star (A q p r s) = A p q s r := by
      have h := congrFun (congrFun (hA_sa q p) s) r
      simpa only [Matrix.conjTranspose_apply] using h
    rw [hqp]
    ring
  · let w : k → m → ℂ := fun p ↦ Y p *ᵥ v
    have hterm : ∀ p q : k,
        star v ⬝ᵥ (((Y p)ᴴ * A p q * Y q) *ᵥ v) = star (w p) ⬝ᵥ (A p q *ᵥ w q) := by
      intro p q
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, hterm]
    rcases isEmpty_or_nonempty m with hm | hne
    · have hw0 : ∀ p, w p = 0 := fun p ↦ funext fun i ↦ isEmptyElim i
      simp [hw0]
    · obtain ⟨j₀⟩ := hne
      let Z : k → Matrix m m ℂ := fun p ↦ Matrix.of fun i _ ↦ w p i
      have hZ_entry : ∀ p q : k,
          star (w p) ⬝ᵥ (A p q *ᵥ w q) = (star (Z p) * A p q * Z q) j₀ j₀ := by
        intro p q
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.mul_apply,
          Matrix.star_apply, Pi.star_apply, Z, Matrix.of_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      simp_rw [hZ_entry]
      have hdiag := (hA_quad Z).diag_nonneg (i := j₀)
      simpa only [Matrix.sum_apply] using hdiag

private lemma posSemidef_sum_conjTranspose_mul_mul {k m n : Type*}
    [Fintype k] [Fintype m] [DecidableEq m] [Finite n]
    {M : CStarMatrix k k (Matrix m m ℂ)} (hM : 0 ≤ M) (Y : k → Matrix m n ℂ) :
    (∑ p : k, ∑ q : k, (Y p)ᴴ * M p q * Y q).PosSemidef := by
  cases nonempty_fintype n
  exact posSemidef_sum_conjTranspose_mul_mul_aux (fun p q ↦ M p q)
    (fun p q ↦ congrFun (congrFun (IsSelfAdjoint.of_nonneg hM).star_eq q) p)
    (fun x ↦ Matrix.nonneg_iff_posSemidef.mp (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM x))
    Y

private def krausLin {ι m n : Type*} [Fintype ι] [Fintype m]
    (K : ι → Matrix m n ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ r : ι, (K r)ᴴ * X * K r
  map_add' X₁ X₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

private def krausCP {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (K : ι → Matrix m n ℂ) : Matrix m m ℂ →CP Matrix n n ℂ where
  toLinearMap := krausLin K
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    have hterm : ∀ p q : Fin k,
        star (x p) * (∑ r : ι, (K r)ᴴ * M p q * K r) * x q =
          ∑ r : ι, (K r * x p)ᴴ * M p q * (K r * x q) := fun p q ↦ by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rfl
    have hswap : (∑ p : Fin k, ∑ q : Fin k,
          star (x p) * (M.map (krausLin K) p q) * x q) =
        ∑ r : ι, ∑ p : Fin k, ∑ q : Fin k, (K r * x p)ᴴ * M p q * (K r * x q) := by
      simp_rw [CStarMatrix.map_apply]
      change (∑ p : Fin k, ∑ q : Fin k,
          star (x p) * (∑ r : ι, (K r)ᴴ * M p q * K r) * x q) = _
      simp_rw [hterm]
      exact (Finset.sum_congr rfl fun p _ ↦
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)).trans
        (Finset.sum_comm (s := Finset.univ) (t := Finset.univ))
    change 0 ≤ ∑ p : Fin k, ∑ q : Fin k,
      star (x p) * (M.map (krausLin K) p q) * x q
    rw [hswap, Matrix.nonneg_iff_posSemidef]
    exact Matrix.posSemidef_sum Finset.univ fun r _ ↦
      posSemidef_sum_conjTranspose_mul_mul hM (fun p ↦ K r * x p)

/-- The Choi matrix of any completely positive map is positive semidefinite. -/
theorem choiMatrix_posSemidef {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : Matrix m m ℂ →CP Matrix n n ℂ) : (choiMatrix Φ.toLinearMap).PosSemidef := by
  classical
  let E : CStarMatrix m m (Matrix m m ℂ) :=
    CStarMatrix.ofMatrix (fun i j ↦ (Matrix.single i j 1 : Matrix m m ℂ))
  have hE_ij : ∀ i j : m, E i j = Matrix.single i j 1 := fun _ _ ↦ rfl
  have hE : 0 ≤ E := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    let w : m → ℂ := fun b ↦ ∑ j : m, x j j b
    have heq : (∑ i : m, ∑ j : m, star (x i) * E i j * x j) =
        Matrix.vecMulVec (star w) w := by
      ext a b
      have hterm : ∀ i j : m,
          (star (x i) * E i j * x j) a b = star (x i i a) * x j j b := fun i j ↦ by
        rw [hE_ij]
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.star_apply]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro u _ hui; simp [hui.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · intro l _ hlj
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          simp [hlj.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      simp only [Matrix.sum_apply, hterm, Matrix.vecMulVec_apply, Pi.star_apply, w, star_sum,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [heq, Matrix.nonneg_iff_posSemidef]
    simpa only [star_star] using Matrix.posSemidef_vecMulVec_self_star (star w)
  have hΦE : 0 ≤ E.map Φ := Φ.map_cstarMatrix_nonneg E hE
  have hΦE_sa : ∀ i j : m, (Φ (Matrix.single j i 1))ᴴ = Φ (Matrix.single i j 1) := by
    intro i j
    have hsa : star (E.map Φ) = E.map Φ := (IsSelfAdjoint.of_nonneg hΦE).star_eq
    exact congrFun (congrFun hsa i) j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.conjTranspose_apply, choiMatrix_apply]
    have h := congrFun (congrFun (hΦE_sa i j) a) b
    exact h
  · rcases isEmpty_or_nonempty n with hn | ⟨⟨b₀⟩⟩
    · have hv0 : v = 0 := funext fun p ↦ isEmptyElim p.2
      simp [hv0]
    · let y : m → Matrix n n ℂ := fun i ↦ Matrix.of fun a b ↦ if b = b₀ then v (i, a) else 0
      have hquad : star v ⬝ᵥ (choiMatrix Φ.toLinearMap *ᵥ v) =
          (∑ i : m, ∑ j : m, star (y i) * (E.map Φ) i j * y j) b₀ b₀ := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, choiMatrix_apply,
          Matrix.sum_apply, Matrix.mul_apply, CStarMatrix.map_apply, hE_ij, y, Matrix.of_apply,
          Matrix.star_apply, Pi.star_apply, ↓reduceIte, Finset.mul_sum, mul_assoc]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rfl
      rw [hquad]
      have hpos : (0 : Matrix n n ℂ) ≤ ∑ i : m, ∑ j : m, star (y i) * (E.map Φ) i j * y j :=
        CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hΦE y
      have hdiag := (Matrix.nonneg_iff_posSemidef.mp hpos).diag_nonneg (i := b₀)
      simpa only [Matrix.sum_apply] using hdiag

private lemma exists_cp_choiMatrix_eq_of_posSemidef {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {J : Matrix (m × n) (m × n) ℂ} (hJ : J.PosSemidef) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, choiMatrix Φ.toLinearMap = J := by
  classical
  let R : Matrix (m × n) (m × n) ℂ := CFC.sqrt J
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).isHermitian
  have hRR : R * R = J := CFC.sqrt_mul_sqrt_self J hJ.nonneg
  let K : (m × n) → Matrix m n ℂ := fun s i a ↦ R s (i, a)
  refine ⟨krausCP K, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [choiMatrix_apply]
  change (∑ r : m × n, (K r)ᴴ * Matrix.single i j (1 : ℂ) * K r) a b = J (i, a) (j, b)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  dsimp only [K]
  have hsum : (∑ s : m × n, ∑ v : m, (∑ u : m, star (R s (u, a)) * Matrix.single i j 1 u v) *
      R s (v, b)) = ∑ s : m × n, star (R s (i, a)) * R s (j, b) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hui; simp [hui.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro v _ hvj
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [hvj.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hsum, ← hRR, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hst : star (R s (i, a)) = R (i, a) s := by
    have h := congrFun (congrFun hR_herm.eq (i, a)) s
    simpa only [Matrix.conjTranspose_apply] using h
  rw [hst]

/-- The range of `choiMatrix` on completely positive maps is closed. -/
theorem isClosed_range_choiMatrix_cp {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    IsClosed (Set.range (fun Φ : Matrix m m ℂ →CP Matrix n n ℂ ↦ choiMatrix Φ.toLinearMap)) := by
  have heq : Set.range (fun Φ : Matrix m m ℂ →CP Matrix n n ℂ ↦ choiMatrix Φ.toLinearMap) =
      {J : Matrix (m × n) (m × n) ℂ | J.PosSemidef} := by
    ext J
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨Φ, hΦ⟩ ↦ hΦ ▸ choiMatrix_posSemidef Φ, exists_cp_choiMatrix_eq_of_posSemidef⟩
  rw [heq]
  exact isClosed_setOfPred_posSemidef

/-- The Hilbert–Schmidt adjoint `Φ† : M_n(ℂ) →ₗ[ℂ] M_m(ℂ)` of `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)`, defined by
`(Φ† Y)_{ij} = Tr(Φ(E_{ji}) Y)`. -/
def hsAdjoint {m n : Type*} [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun Y := Matrix.of fun i j ↦ (Φ (Matrix.single j i 1) * Y).trace
  map_add' Y₁ Y₂ := by ext i j; simp [Matrix.mul_add]
  map_smul' c Y := by ext i j; simp [Matrix.mul_smul]

/-- Definitional unfolding of `hsAdjoint`. -/
theorem hsAdjoint_def {m n : Type*} [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) :
    hsAdjoint Φ Y = fun i j ↦ (Φ (Matrix.single j i 1) * Y).trace := rfl

/-- Entrywise evaluation of `hsAdjoint Φ Y`. -/
@[simp, grind =]
theorem hsAdjoint_apply {m n : Type*} [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) (i j : m) :
    hsAdjoint Φ Y i j = (Φ (Matrix.single j i 1) * Y).trace := rfl

/-- Hilbert–Schmidt trace duality `Tr(Φ†(Y) X) = Tr(Y Φ(X))`. -/
theorem trace_mul_hsAdjoint {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (hsAdjoint Φ Y * X).trace = (Y * Φ X).trace := by
  have hX : Φ X = ∑ i : m, ∑ j : m, X i j • Φ (Matrix.single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul]
  rw [Matrix.trace_mul_comm Y (Φ X), hX]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hsAdjoint_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Hermitian trace inner product duality for `hsAdjoint` on Hermiticity-preserving maps. -/
theorem hermTraceInner_hsAdjoint {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {X : Matrix m m ℂ} {Y : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hΦ : ∀ H : Matrix m m ℂ, H.IsHermitian → (Φ H).IsHermitian) :
    Matrix.hermTraceInner (hsAdjoint Φ Y) X = Matrix.hermTraceInner Y (Φ X) := by
  have hΦX := hΦ X hX
  rw [hY.hermTraceInner_comm hΦX, Matrix.hermTraceInner_def, Matrix.hermTraceInner_def,
    trace_mul_hsAdjoint, Matrix.trace_mul_comm]

private lemma cp_map_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : Matrix m m ℂ →CP Matrix n n ℂ) (X : Matrix m m ℂ) :
    Φ Xᴴ = (Φ X)ᴴ := by
  have hchoi : (choiMatrix Φ.toLinearMap).IsHermitian := (choiMatrix_posSemidef Φ).isHermitian
  have hsingle (i j : m) : Φ (Matrix.single j i 1) = (Φ (Matrix.single i j 1))ᴴ := by
    ext a b
    have hij := congrFun (congrFun hchoi.eq (j, a)) (i, b)
    change Φ.toLinearMap (Matrix.single j i 1) a b = star (Φ.toLinearMap (Matrix.single i j 1) b a)
    exact hij.symm
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsing_ct : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
    ext r s; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [hsing_ct, hsingle i j]

/-- The Hilbert–Schmidt adjoint of a completely positive map preserves positive semidefiniteness. -/
theorem hsAdjoint_posSemidef {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : Matrix m m ℂ →CP Matrix n n ℂ) {Y : Matrix n n ℂ} (hY : Y.PosSemidef) :
    (hsAdjoint Φ.toLinearMap Y).PosSemidef := by
  have hherm : (hsAdjoint Φ.toLinearMap Y).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, hsAdjoint_apply]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hY.isHermitian.eq]
    have hsing_ct : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
      ext r s; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    have hct : (Φ.toLinearMap (Matrix.single i j 1))ᴴ = Φ.toLinearMap (Matrix.single j i 1) := by
      rw [← hsing_ct]; exact (cp_map_conjTranspose Φ (Matrix.single i j 1)).symm
    rw [hct, Matrix.trace_mul_comm]
  rw [hherm.posSemidef_iff_forall_hermTraceInner_nonneg]
  intro X hX
  rw [Matrix.hermTraceInner_def, trace_mul_hsAdjoint]
  have hΦX : (Φ X).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef] at hX ⊢; exact map_nonneg Φ hX
  exact hY.hermTraceInner_nonneg hΦX

/-- `Φ†(1) ≤ 1` if and only if `Φ` is trace non-increasing on positive semidefinite matrices. -/
theorem hsAdjoint_one_le_one_iff_trace_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : Matrix m m ℂ →CP Matrix n n ℂ) :
    hsAdjoint Φ.toLinearMap 1 ≤ 1 ↔
      ∀ X : Matrix m m ℂ, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re := by
  have hherm : (1 - hsAdjoint Φ.toLinearMap 1).IsHermitian :=
    Matrix.isHermitian_one.sub (hsAdjoint_posSemidef Φ Matrix.PosSemidef.one).isHermitian
  rw [Matrix.le_iff, hherm.posSemidef_iff_forall_hermTraceInner_nonneg]
  refine forall₂_congr fun X _ ↦ ?_
  rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_def, Matrix.hermTraceInner_def,
    Matrix.one_mul, trace_mul_hsAdjoint, Matrix.one_mul, sub_nonneg]
  rfl

/-- Measure-and-prepare completely positive map `X ↦ Tr(A X) • B` for positive semidefinite
operators `A` and `B`. -/
def measurePrepareCP {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix m m ℂ →CP Matrix n n ℂ where
  toFun X := (A * X).trace • B
  map_add' X₁ X₂ := by simp [Matrix.mul_add, add_smul]
  map_smul' c X := by simp [smul_smul]
  map_cstarMatrix_nonneg' k M hM := by
    classical
    let R : Matrix m m ℂ := CFC.sqrt A
    let S : Matrix n n ℂ := CFC.sqrt B
    have hR_herm : R.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    have hS_herm : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
    have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
    let K : (m × n) → Matrix m n ℂ := fun p i b ↦ R i p.1 * S p.2 b
    have hX_eq : ∀ X : Matrix m m ℂ, (A * X).trace • B = krausLin K X := fun X ↦ by
      ext b₁ b₂
      change ((A * X).trace • B) b₁ b₂ = (∑ p : m × n, (K p)ᴴ * X * K p) b₁ b₂
      simp only [Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      dsimp only [K]
      have hRu : ∀ i : m, ∀ u : m, star (R i u) = R u i := fun i u ↦ by
        have h := congrFun (congrFun hR_herm.eq u) i
        simpa only [Matrix.conjTranspose_apply] using h
      have hSa : ∀ a : n, star (S a b₁) = S b₁ a := fun a ↦ by
        have h := congrFun (congrFun hS_herm.eq b₁) a
        simpa only [Matrix.conjTranspose_apply] using h
      have hterm : ∀ u : m, ∀ a : n,
          (∑ j : m, (∑ i : m, star (R i u * S a b₁) * X i j) * (R j u * S a b₂)) =
            (R * X * R) u u * (S b₁ a * S a b₂) := fun u a ↦ by
        simp only [Matrix.mul_apply, star_mul', hRu, hSa, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp_rw [hterm]
      rw [← hRR, mul_assoc R R X, Matrix.trace_mul_comm R (R * X), ← hSS, Matrix.mul_apply]
      change (∑ u : m, (R * X * R) u u) * (∑ a : n, S b₁ a * S a b₂) = _
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hmap : M.map (fun X : Matrix m m ℂ ↦ (A * X).trace • B) =
        M.map (krausLin K) := by
      ext r s b₁ b₂
      rw [CStarMatrix.map_apply, CStarMatrix.map_apply, hX_eq]
    change 0 ≤ M.map (fun X : Matrix m m ℂ ↦ (A * X).trace • B)
    rw [hmap]
    exact (krausCP K).map_cstarMatrix_nonneg' k M hM

/-- Pointwise evaluation of `measurePrepareCP A B hA hB`. -/
@[simp, grind =]
theorem measurePrepareCP_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (X : Matrix m m ℂ) :
    measurePrepareCP A B hA hB X = (A * X).trace • B := rfl

/-- On Hermitian inputs `X`, `measurePrepareCP A B hA hB X` equals `hermTraceInner A X • B`. -/
theorem measurePrepareCP_hermitian_apply {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    measurePrepareCP A B hA hB X = Matrix.hermTraceInner A X • B := by
  rw [measurePrepareCP_apply, Matrix.hermTraceInner_def, ← Complex.coe_smul]
  congr 1
  refine Complex.ext rfl ?_
  simp only [Complex.ofReal_im]
  exact Complex.conj_eq_iff_im.mp (by rw [← RCLike.star_def, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, hX.eq, hA.isHermitian.eq, Matrix.trace_mul_comm])

/-- The Hilbert–Schmidt adjoint of `measurePrepareCP A B hA hB` sends `Y` to `Tr(B Y) • A`. -/
theorem hsAdjoint_measurePrepareCP {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (Y : Matrix n n ℂ) :
    hsAdjoint (measurePrepareCP A B hA hB).toLinearMap Y = (B * Y).trace • A := by
  ext i j
  rw [hsAdjoint_apply]
  have heq : (measurePrepareCP A B hA hB).toLinearMap (Matrix.single j i 1) =
      (A * Matrix.single j i 1).trace • B := rfl
  rw [heq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.smul_apply, smul_eq_mul]
  have htr : (A * Matrix.single j i 1).trace = A i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [htr, mul_comm]

end ChoiAndAdjoint

/-! ### 2. CPTNI Maps -/

section CPTNI

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A completely positive map `Φ : M_m(ℂ) →CP M_n(ℂ)` is *completely positive trace non-increasing*
(*CPTNI*) if `Re Tr(Φ(X)) ≤ Re Tr(X)` for all positive semidefinite `X`. -/
def IsCPTNI (Φ : Matrix m m ℂ →CP Matrix n n ℂ) : Prop :=
  ∀ X : Matrix m m ℂ, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re

/-- Definitional unfolding of `IsCPTNI`. -/
theorem isCPTNI_def (Φ : Matrix m m ℂ →CP Matrix n n ℂ) :
    IsCPTNI Φ = (∀ X : Matrix m m ℂ, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re) := rfl

/-- Characterization of `IsCPTNI`. -/
theorem isCPTNI_iff {Φ : Matrix m m ℂ →CP Matrix n n ℂ} :
    IsCPTNI Φ ↔ ∀ X : Matrix m m ℂ, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re := Iff.rfl

/-- Trace non-increasing bound for a CPTNI map on positive semidefinite inputs. -/
theorem IsCPTNI.le_trace_of_posSemidef {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsCPTNI Φ)
    {X : Matrix m m ℂ} (hX : X.PosSemidef) : (Φ X).trace.re ≤ X.trace.re := hΦ X hX

/-- A CPTNI map satisfies `Φ†(1) ≤ 1`. -/
theorem IsCPTNI.hsAdjoint_one_le_one {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsCPTNI Φ) :
    hsAdjoint Φ.toLinearMap 1 ≤ 1 := (hsAdjoint_one_le_one_iff_trace_le Φ).mpr hΦ

/-- The Choi matrix of a CPTNI map satisfies `J_Φ ≤ |m| • 1`. -/
theorem IsCPTNI.choiMatrix_le_card_smul_one {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsCPTNI Φ) :
    choiMatrix Φ.toLinearMap ≤ (Fintype.card m : ℝ) • (1 : Matrix (m × n) (m × n) ℂ) := by
  have h1 := posSemidef_le_trace_smul_one (choiMatrix_posSemidef Φ)
  have htr : (choiMatrix Φ.toLinearMap).trace = (Φ 1).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, choiMatrix_apply]
    change ∑ x : m, ∑ y : n, Φ (Matrix.single x x 1) y y = ∑ y : n, Φ 1 y y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsum1 : (∑ x : m, Matrix.single x x (1 : ℂ)) = 1 := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; split_ifs with h <;> simp_all
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hlin : (∑ x : m, Φ (Matrix.single x x 1)) = Φ 1 := by rw [← map_sum, hsum1]
    rw [← hlin, Matrix.sum_apply]
  have htr_le : (choiMatrix Φ.toLinearMap).trace.re ≤ (Fintype.card m : ℝ) := by
    rw [htr]; simpa using hΦ.le_trace_of_posSemidef Matrix.PosSemidef.one
  have h2 : (choiMatrix Φ.toLinearMap).trace.re • (1 : Matrix (m × n) (m × n) ℂ) ≤
      (Fintype.card m : ℝ) • (1 : Matrix (m × n) (m × n) ℂ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (sub_nonneg.mpr htr_le)
  exact h1.trans h2

private def cpOfLinearMapNonneg (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hΦ : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (Matrix m m ℂ)), 0 ≤ M → 0 ≤ M.map Φ) :
    Matrix m m ℂ →CP Matrix n n ℂ where
  toLinearMap := Φ
  map_cstarMatrix_nonneg' := hΦ

private def addLinearMap (a b : ℝ)
    (Φ₁ Φ₂ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := a • Φ₁ X + b • Φ₂ X
  map_add' X₁ X₂ := by simp [map_add, smul_add, add_add_add_comm]
  map_smul' r X := by
    simp only [RingHom.id_apply, map_smul, smul_add]; rw [smul_comm a r, smul_comm b r]

private lemma cp_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Φ₁ Φ₂ : Matrix m m ℂ →CP Matrix n n ℂ) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, ∀ X, Φ X = a • Φ₁ X + b • Φ₂ X := by
  refine ⟨cpOfLinearMapNonneg (addLinearMap a b Φ₁.toLinearMap Φ₂.toLinearMap) (fun k M hM ↦ ?_),
    fun _ ↦ rfl⟩
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  have hM₁ := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (Φ₁.map_cstarMatrix_nonneg' k M hM) x
  have hM₂ := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (Φ₂.map_cstarMatrix_nonneg' k M hM) x
  rw [Matrix.nonneg_iff_posSemidef] at hM₁ hM₂ ⊢
  have heq : (∑ i : Fin k, ∑ j : Fin k,
        star (x i) * (M.map (addLinearMap a b Φ₁.toLinearMap Φ₂.toLinearMap)) i j * x j) =
      a • (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map Φ₁.toLinearMap) i j * x j) +
      b • (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map Φ₂.toLinearMap) i j * x j) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change star (x i) * (a • Φ₁ (M i j) + b • Φ₂ (M i j)) * x j =
      a • (star (x i) * Φ₁ (M i j) * x j) + b • (star (x i) * Φ₂ (M i j) * x j)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [heq]; exact (hM₁.smul ha).add (hM₂.smul hb)

/-- Existence of the zero CPTNI map. -/
theorem IsCPTNI.zero :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsCPTNI Φ ∧ ∀ X, Φ X = 0 := by
  refine ⟨cpOfLinearMapNonneg 0 (fun k M _ ↦ by
    have h0 : M.map (0 : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) = 0 := by ext i j a b; rfl
    rw [h0]), ?_, fun _ ↦ rfl⟩
  intro X hX
  change (0 : Matrix n n ℂ).trace.re ≤ X.trace.re
  rw [Matrix.trace_zero, Complex.zero_re]
  simpa [Matrix.hermTraceInner_def] using hX.hermTraceInner_nonneg Matrix.PosSemidef.one

/-- Existence of the identity CPTNI map. -/
theorem IsCPTNI.id :
    ∃ Φ : Matrix m m ℂ →CP Matrix m m ℂ, IsCPTNI Φ ∧ ∀ X, Φ X = X := by
  refine ⟨cpOfLinearMapNonneg LinearMap.id (fun k M hM ↦ ?_), fun X _ ↦ le_rfl, fun _ ↦ rfl⟩
  have hid : M.map (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) = M := by ext i j a b; rfl
  rwa [hid]

/-- Composition of two CPTNI maps is CPTNI. -/
theorem IsCPTNI.comp {p : Type*} [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℂ →CP Matrix p p ℂ} {Φ : Matrix m m ℂ →CP Matrix n n ℂ}
    (hΨ : IsCPTNI Ψ) (hΦ : IsCPTNI Φ) :
    ∃ Θ : Matrix m m ℂ →CP Matrix p p ℂ, IsCPTNI Θ ∧ ∀ X, Θ X = Ψ (Φ X) := by
  refine ⟨cpOfLinearMapNonneg (Ψ.toLinearMap.comp Φ.toLinearMap) (fun k M hM ↦ ?_), ?_,
    fun _ ↦ rfl⟩
  · have hmap : M.map (Ψ.toLinearMap.comp Φ.toLinearMap) = (M.map Φ).map Ψ := by ext i j a b; rfl
    rw [hmap]
    exact Ψ.map_cstarMatrix_nonneg' k (M.map Φ) (Φ.map_cstarMatrix_nonneg' k M hM)
  · intro X hX
    have hΦX : (Φ X).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef] at hX ⊢; exact map_nonneg Φ hX
    exact (hΨ (Φ X) hΦX).trans (hΦ X hX)

/-- Scaling a CPTNI map by `c ∈ [0, 1]` yields a CPTNI map. -/
theorem IsCPTNI.smul_of_mem_Icc {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsCPTNI Φ)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Ψ : Matrix m m ℂ →CP Matrix n n ℂ, IsCPTNI Ψ ∧ ∀ X, Ψ X = c • Φ X := by
  obtain ⟨Ψ, hΨ_eq⟩ := cp_add_smul hc.1 le_rfl Φ Φ
  have hΨ : ∀ X, Ψ X = c • Φ X := fun X ↦ by rw [hΨ_eq X, zero_smul, add_zero]
  refine ⟨Ψ, fun X hX ↦ ?_, hΨ⟩
  have hΦX : (Φ X).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef] at hX ⊢; exact map_nonneg Φ hX
  have htr_nn : 0 ≤ (Φ X).trace.re := by
    simpa [Matrix.hermTraceInner_def] using hΦX.hermTraceInner_nonneg Matrix.PosSemidef.one
  rw [hΨ X]
  have h1 : (c • Φ X).trace.re = c * (Φ X).trace.re := by
    simp [Matrix.trace_smul, Complex.real_smul]
  rw [h1]
  exact (mul_le_mul_of_nonneg_right hc.2 htr_nn).trans ((one_mul _).trans_le (hΦ X hX))

/-- A convex combination of two CPTNI maps is CPTNI. -/
theorem IsCPTNI.convex {Φ₁ Φ₂ : Matrix m m ℂ →CP Matrix n n ℂ}
    (h₁ : IsCPTNI Φ₁) (h₂ : IsCPTNI Φ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsCPTNI Φ ∧ ∀ X, Φ X = a • Φ₁ X + b • Φ₂ X := by
  obtain ⟨Φ, hΦ_eq⟩ := cp_add_smul ha hb Φ₁ Φ₂
  refine ⟨Φ, fun X hX ↦ ?_, hΦ_eq⟩
  rw [hΦ_eq X]
  have htr : (a • Φ₁ X + b • Φ₂ X).trace.re = a * (Φ₁ X).trace.re + b * (Φ₂ X).trace.re := by
    simp [Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]
  rw [htr]
  calc a * (Φ₁ X).trace.re + b * (Φ₂ X).trace.re
      ≤ a * X.trace.re + b * X.trace.re :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ X hX) ha)
          (mul_le_mul_of_nonneg_left (h₂ X hX) hb)
    _ = (a + b) * X.trace.re := by ring
    _ = X.trace.re := by rw [hab, one_mul]

end CPTNI

/-! ### 3. Free Operations and Probabilistic Convertibility -/

private def choiEval {m n : Type*} [Fintype m]
    (J : Matrix (m × n) (m × n) ℂ) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  fun a b ↦ ∑ i : m, ∑ j : m, X i j * J (i, a) (j, b)

private lemma choiEval_choiMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) :
    choiEval (choiMatrix Φ) X = Φ X := by
  ext a b
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [choiEval, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    choiMatrix_apply]

private lemma continuous_choiEval {m n : Type*} [Fintype m] (X : Matrix m m ℂ) :
    Continuous (fun J : Matrix (m × n) (m × n) ℂ ↦ choiEval J X) := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact continuous_const.mul ((continuous_apply (j, b)).comp (continuous_apply (i, a)))

section FreeOpsAndConvertibility

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Maximal resource-non-generating operations `𝒪(F_in → F_out)` (Eq. 1): CPTNI maps `Φ`
mapping every `σ ∈ F_in` to `p • σ'` for some `σ' ∈ F_out` and `0 ≤ p ≤ 1`. -/
def IsFreeOp (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (Φ : Matrix m m ℂ →CP Matrix n n ℂ) : Prop :=
  IsCPTNI Φ ∧ ∀ σ ∈ F_in, ∃ σ' ∈ F_out, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ Φ σ = p • σ'

/-- Definitional unfolding of `IsFreeOp`. -/
theorem isFreeOp_def (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (Φ : Matrix m m ℂ →CP Matrix n n ℂ) :
    IsFreeOp F_in F_out Φ =
      (IsCPTNI Φ ∧ ∀ σ ∈ F_in, ∃ σ' ∈ F_out, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ Φ σ = p • σ') := rfl

/-- Characterization of `IsFreeOp`. -/
theorem isFreeOp_iff {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} :
    IsFreeOp F_in F_out Φ ↔
      IsCPTNI Φ ∧ ∀ σ ∈ F_in, ∃ σ' ∈ F_out, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ Φ σ = p • σ' := Iff.rfl

/-- Every free operation is CPTNI. -/
theorem IsFreeOp.isCPTNI {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ) : IsCPTNI Φ := hΦ.1

private lemma prod_mem_Icc_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 := ⟨mul_nonneg ha0 hb0, by nlinarith⟩

/-- Existence of the zero free operation whenever the target resource set `F_out` is nonempty. -/
theorem IsFreeOp.zero {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF : F_out.Nonempty) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧ ∀ X, Φ X = 0 := by
  obtain ⟨Φ, hΦ, h0⟩ := IsCPTNI.zero (m := m) (n := n)
  obtain ⟨σ₀, hσ₀⟩ := hF
  exact ⟨Φ, ⟨hΦ, fun σ _ ↦ ⟨σ₀, hσ₀, 0, le_rfl, zero_le_one, by rw [h0, zero_smul]⟩⟩, h0⟩

/-- Existence of the identity free operation on any resource set `F`. -/
theorem IsFreeOp.id {F : Set (Matrix m m ℂ)} :
    ∃ Φ : Matrix m m ℂ →CP Matrix m m ℂ, IsFreeOp F F Φ ∧ ∀ X, Φ X = X := by
  obtain ⟨Φ, hΦ, hid⟩ := IsCPTNI.id (m := m)
  exact ⟨Φ, ⟨hΦ, fun σ hσ ↦ ⟨σ, hσ, 1, zero_le_one, le_rfl, by rw [hid, one_smul]⟩⟩, hid⟩

/-- Composition of two free operations is a free operation. -/
theorem IsFreeOp.comp {p : Type*} [Fintype p] [DecidableEq p]
    {F₁ : Set (Matrix m m ℂ)} {F₂ : Set (Matrix n n ℂ)} {F₃ : Set (Matrix p p ℂ)}
    {Ψ : Matrix n n ℂ →CP Matrix p p ℂ} {Φ : Matrix m m ℂ →CP Matrix n n ℂ}
    (hΨ : IsFreeOp F₂ F₃ Ψ) (hΦ : IsFreeOp F₁ F₂ Φ) :
    ∃ Θ : Matrix m m ℂ →CP Matrix p p ℂ, IsFreeOp F₁ F₃ Θ ∧ ∀ X, Θ X = Ψ (Φ X) := by
  obtain ⟨Θ, hΘ_cptni, hΘ_eq⟩ := hΨ.isCPTNI.comp hΦ.isCPTNI
  refine ⟨Θ, ⟨hΘ_cptni, fun σ hσ ↦ ?_⟩, hΘ_eq⟩
  obtain ⟨σ₁, hσ₁, p₁, hp₁_nn, hp₁_le, hΦσ⟩ := hΦ.2 σ hσ
  obtain ⟨σ₂, hσ₂, p₂, hp₂_nn, hp₂_le, hΨσ₁⟩ := hΨ.2 σ₁ hσ₁
  obtain ⟨hprod_nn, hprod_le⟩ := prod_mem_Icc_unit hp₁_nn hp₁_le hp₂_nn hp₂_le
  refine ⟨σ₂, hσ₂, p₁ * p₂, hprod_nn, hprod_le, ?_⟩
  rw [hΘ_eq, hΦσ, ← Complex.coe_smul, map_smul, Complex.coe_smul, hΨσ₁, smul_smul]

/-- Scaling a free operation by `c ∈ [0, 1]` yields a free operation. -/
theorem IsFreeOp.smul_of_mem_Icc {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Ψ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Ψ ∧ ∀ X, Ψ X = c • Φ X := by
  obtain ⟨Ψ, hΨ_cptni, hΨ_eq⟩ := hΦ.isCPTNI.smul_of_mem_Icc hc
  refine ⟨Ψ, ⟨hΨ_cptni, fun σ hσ ↦ ?_⟩, hΨ_eq⟩
  obtain ⟨σ', hσ', p, hp_nn, hp_le, hΦσ⟩ := hΦ.2 σ hσ
  obtain ⟨hprod_nn, hprod_le⟩ := prod_mem_Icc_unit hc.1 hc.2 hp_nn hp_le
  refine ⟨σ', hσ', c * p, hprod_nn, hprod_le, ?_⟩
  rw [hΨ_eq, hΦσ, smul_smul]

/-- A convex combination of two free operations into a convex target set `F_out` is free. -/
theorem IsFreeOp.convex {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {Φ₁ Φ₂ : Matrix m m ℂ →CP Matrix n n ℂ}
    (h₁ : IsFreeOp F_in F_out Φ₁) (h₂ : IsFreeOp F_in F_out Φ₂) (hF : Convex ℝ F_out)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∀ X, Φ X = a • Φ₁ X + b • Φ₂ X := by
  obtain ⟨Φ, hΦ_cptni, hΦ_eq⟩ := h₁.isCPTNI.convex h₂.isCPTNI ha hb hab
  refine ⟨Φ, ⟨hΦ_cptni, fun σ hσ ↦ ?_⟩, hΦ_eq⟩
  obtain ⟨σ₁, hσ₁, p₁, hp₁_nn, hp₁_le, hΦ₁σ⟩ := h₁.2 σ hσ
  obtain ⟨σ₂, hσ₂, p₂, hp₂_nn, hp₂_le, hΦ₂σ⟩ := h₂.2 σ hσ
  let p : ℝ := a * p₁ + b * p₂
  have hp_nn : 0 ≤ p := add_nonneg (mul_nonneg ha hp₁_nn) (mul_nonneg hb hp₂_nn)
  have hp_le : p ≤ 1 := by
    calc a * p₁ + b * p₂ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁_le ha) (mul_le_mul_of_nonneg_left hp₂_le hb)
      _ = 1 := by linarith
  by_cases hp0 : p = 0
  · have hap1 : a * p₁ = 0 := by nlinarith [mul_nonneg ha hp₁_nn, mul_nonneg hb hp₂_nn]
    have hbp2 : b * p₂ = 0 := by nlinarith [mul_nonneg ha hp₁_nn, mul_nonneg hb hp₂_nn]
    refine ⟨σ₁, hσ₁, 0, le_rfl, zero_le_one, ?_⟩
    rw [hΦ_eq, hΦ₁σ, hΦ₂σ, smul_smul, smul_smul, hap1, hbp2, zero_smul, zero_smul, add_zero]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    let w₁ : ℝ := a * p₁ / p
    let w₂ : ℝ := b * p₂ / p
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg ha hp₁_nn) hp_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hb hp₂_nn) hp_pos.le
    have hw12 : w₁ + w₂ = 1 := by simp only [w₁, w₂, ← add_div]; exact div_self hp0
    refine ⟨w₁ • σ₁ + w₂ • σ₂, hF hσ₁ hσ₂ hw₁ hw₂ hw12, p, hp_nn, hp_le, ?_⟩
    rw [hΦ_eq, hΦ₁σ, hΦ₂σ, smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hp0, mul_div_cancel₀ _ hp0]

/-- When the target resource set `F_out` is a resource set (closed subset of density matrices),
the set of Choi matrices of free operations `IsFreeOp F_in F_out` is compact. -/
theorem isCompact_choiMatrix_isFreeOp
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_out : IsResourceSet F_out) :
    IsCompact {J : Matrix (m × n) (m × n) ℂ |
      ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧ J = choiMatrix Φ} := by
  classical
  let S : Set (Matrix (m × n) (m × n) ℂ) :=
    {J : Matrix (m × n) (m × n) ℂ |
      ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧ J = choiMatrix Φ}
  have hsub : S ⊆ Set.Icc (0 : Matrix (m × n) (m × n) ℂ)
      ((Fintype.card m : ℝ) • (1 : Matrix (m × n) (m × n) ℂ)) := by
    rintro J ⟨Φ, hΦ, rfl⟩
    exact ⟨(choiMatrix_posSemidef Φ).nonneg, hΦ.isCPTNI.choiMatrix_le_card_smul_one⟩
  have hclosed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro J_seq J hJ_mem hJ_tend
    have hrange : ∀ k : ℕ, J_seq k ∈
        Set.range (fun Φ : Matrix m m ℂ →CP Matrix n n ℂ ↦ choiMatrix Φ.toLinearMap) := fun k ↦ by
      obtain ⟨Φ, _, hΦ⟩ := hJ_mem k; exact ⟨Φ, hΦ.symm⟩
    obtain ⟨Φ, hΦ_eq⟩ := IsClosed.mem_of_tendsto (isClosed_range_choiMatrix_cp (m := m) (n := n))
      hJ_tend (Eventually.of_forall hrange)
    choose Φ_seq hΦ_seq_free hΦ_seq_eq using hJ_mem
    have heval_tend : ∀ X : Matrix m m ℂ, Tendsto (fun k ↦ Φ_seq k X) atTop (𝓝 (Φ X)) := by
      intro X
      have h1 : (fun k ↦ Φ_seq k X) = (fun k ↦ choiEval (J_seq k) X) :=
        funext fun k ↦ by rw [hΦ_seq_eq k]; exact (choiEval_choiMatrix (Φ_seq k).toLinearMap X).symm
      have h2 : Φ X = choiEval J X := by
        rw [← hΦ_eq]; exact (choiEval_choiMatrix Φ.toLinearMap X).symm
      rw [h1, h2]
      exact (continuous_choiEval X).tendsto J |>.comp hJ_tend
    have htr_cont : Continuous (fun Y : Matrix n n ℂ ↦ Y.trace.re) :=
      Complex.continuous_re.comp
        (LinearMap.continuous_of_finiteDimensional (Matrix.traceLinearMap n ℂ ℂ))
    have hΦ_cptni : IsCPTNI Φ := fun X hX ↦
      le_of_tendsto ((htr_cont.tendsto (Φ X)).comp (heval_tend X))
        (Eventually.of_forall fun k ↦ (hΦ_seq_free k).isCPTNI X hX)
    have hΦ_res : ∀ σ ∈ F_in, ∃ σ' ∈ F_out, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ Φ σ = p • σ' := by
      intro σ hσ
      choose σ'_seq hσ'_mem p_seq hp_nn hp_le hΦ_seq_σ using fun k ↦ (hΦ_seq_free k).2 σ hσ
      have hz_mem : ∀ k : ℕ, (p_seq k, σ'_seq k) ∈ Set.Icc (0 : ℝ) 1 ×ˢ F_out := fun k ↦
        ⟨⟨hp_nn k, hp_le k⟩, hσ'_mem k⟩
      obtain ⟨⟨p, σ'⟩, ⟨⟨hp0, hp1⟩, hσ'⟩, φ, hφ_mono, hz_tend⟩ :=
        (isCompact_Icc.prod hF_out.isCompact).tendsto_subseq hz_mem
      have hprod_tend : Tendsto (fun k ↦ p_seq (φ k) • σ'_seq (φ k)) atTop (𝓝 (p • σ')) :=
        (continuous_fst.tendsto (p, σ') |>.comp hz_tend).smul
          (continuous_snd.tendsto (p, σ') |>.comp hz_tend)
      have hsub_tend : Tendsto (fun k ↦ Φ_seq (φ k) σ) atTop (𝓝 (Φ σ)) :=
        (heval_tend σ).comp hφ_mono.tendsto_atTop
      have heq_seq : (fun k ↦ Φ_seq (φ k) σ) = fun k ↦ p_seq (φ k) • σ'_seq (φ k) :=
        funext fun k ↦ hΦ_seq_σ (φ k)
      rw [heq_seq] at hsub_tend
      exact ⟨σ', hσ', p, hp0, hp1, tendsto_nhds_unique hsub_tend hprod_tend⟩
    exact ⟨Φ, ⟨hΦ_cptni, hΦ_res⟩, hΦ_eq.symm⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- Probabilistic convertibility `ρ →^𝒪 ρ'` under free operations `IsFreeOp F_in F_out` (Eq. 3):
`ρ'` lies in the closure of normalized post-measurement states `(Re Tr Φ(ρ))⁻¹ • Φ(ρ)` with
`Φ ∈ 𝒪(F_in → F_out)` and `Re Tr Φ(ρ) > 0`. -/
def ProbConvertsTo (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (ρ' : Matrix n n ℂ) : Prop :=
  ρ' ∈ closure {τ : Matrix n n ℂ |
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ,
      IsFreeOp F_in F_out Φ ∧ 0 < (Φ ρ).trace.re ∧ τ = ((Φ ρ).trace.re)⁻¹ • Φ ρ}

/-- Definitional unfolding of `ProbConvertsTo`. -/
theorem probConvertsTo_def (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (ρ' : Matrix n n ℂ) :
    ProbConvertsTo F_in F_out ρ ρ' =
      (ρ' ∈ closure {τ : Matrix n n ℂ |
        ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ,
          IsFreeOp F_in F_out Φ ∧ 0 < (Φ ρ).trace.re ∧ τ = ((Φ ρ).trace.re)⁻¹ • Φ ρ}) := rfl

/-- Characterization of `ProbConvertsTo`. -/
theorem probConvertsTo_iff {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} :
    ProbConvertsTo F_in F_out ρ ρ' ↔
      ρ' ∈ closure {τ : Matrix n n ℂ |
        ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ,
          IsFreeOp F_in F_out Φ ∧ 0 < (Φ ρ).trace.re ∧ τ = ((Φ ρ).trace.re)⁻¹ • Φ ρ} := Iff.rfl

/-- Exact probabilistic conversion `Φ(ρ) = p • ρ'` with `p > 0` and `ρ'` a density matrix implies
`ProbConvertsTo F_in F_out ρ ρ'`. -/
theorem probConvertsTo_of_exact {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} {Φ : Matrix m m ℂ →CP Matrix n n ℂ}
    (hΦ : IsFreeOp F_in F_out Φ) {p : ℝ} (hp : 0 < p) (hρ' : ρ'.IsDensityMatrix)
    (heq : Φ ρ = p • ρ') : ProbConvertsTo F_in F_out ρ ρ' := by
  apply subset_closure
  have htr : (Φ ρ).trace.re = p := by
    have hre : ρ'.trace.re = 1 := by simpa using hρ'.re_trace
    rw [heq, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hre]
    ring
  refine ⟨Φ, hΦ, htr ▸ hp, ?_⟩
  rw [htr, heq, inv_smul_smul₀ hp.ne']

/-- Asymptotic convergence of normalized post-measurement states `((Φ_k ρ).trace.re)⁻¹ • Φ_k ρ → ρ'`
implies `ProbConvertsTo F_in F_out ρ ρ'`. -/
theorem probConvertsTo_of_tendsto {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} {Φ : ℕ → Matrix m m ℂ →CP Matrix n n ℂ}
    (hΦ : ∀ k : ℕ, IsFreeOp F_in F_out (Φ k)) (hpos : ∀ k : ℕ, 0 < (Φ k ρ).trace.re)
    (htend : Tendsto (fun k : ℕ ↦ ((Φ k ρ).trace.re)⁻¹ • Φ k ρ) atTop (𝓝 ρ')) :
    ProbConvertsTo F_in F_out ρ ρ' :=
  mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ⟨Φ k, hΦ k, hpos k, rfl⟩)

/-- Sequential characterization of `ProbConvertsTo F_in F_out ρ ρ'`. -/
theorem probConvertsTo_iff_seq {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} :
    ProbConvertsTo F_in F_out ρ ρ' ↔
      ∃ Φ : ℕ → Matrix m m ℂ →CP Matrix n n ℂ,
        (∀ k : ℕ, IsFreeOp F_in F_out (Φ k)) ∧
        (∀ k : ℕ, 0 < (Φ k ρ).trace.re) ∧
        Tendsto (fun k : ℕ ↦ ((Φ k ρ).trace.re)⁻¹ • Φ k ρ) atTop (𝓝 ρ') := by
  rw [probConvertsTo_iff, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨u, hu_mem, hu_tend⟩
    choose Φ hΦ_free hΦ_pos hΦ_eq using hu_mem
    refine ⟨Φ, hΦ_free, hΦ_pos, ?_⟩
    have heq : (fun k : ℕ ↦ ((Φ k ρ).trace.re)⁻¹ • Φ k ρ) = u := funext fun k ↦ (hΦ_eq k).symm
    rwa [heq]
  · rintro ⟨Φ, hΦ_free, hΦ_pos, htend⟩
    exact ⟨fun k ↦ ((Φ k ρ).trace.re)⁻¹ • Φ k ρ,
      fun k ↦ ⟨Φ k, hΦ_free k, hΦ_pos k, rfl⟩, htend⟩

/-- Every density matrix converts to itself under `IsFreeOp F F`. -/
theorem probConvertsTo_refl (F : Set (Matrix m m ℂ)) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ProbConvertsTo F F ρ ρ := by
  obtain ⟨Φ, hΦ, hΦ_id⟩ := IsFreeOp.id (F := F)
  exact probConvertsTo_of_exact hΦ zero_lt_one hρ (by rw [hΦ_id, one_smul])

end FreeOpsAndConvertibility

end Papers.arxiv_2112_11321
