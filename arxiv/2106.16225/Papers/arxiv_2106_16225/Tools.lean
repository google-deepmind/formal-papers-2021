module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidak Pal Singh, Gregor Bachmann, Thomas
   Hofmann, "Analytic Insights into Structure and Rank of Neural Network Hessian Maps",
   arXiv:2106.16225 (v2), https://arxiv.org/abs/2106.16225. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Analytical Tools for the Rank of Neural Network Hessian Maps

This module formalizes the linear-algebraic and probabilistic tools from Section 4.1 and
Appendix S2 of S. P. Singh, G. Bachmann, and T. Hofmann, *Analytic Insights into Structure and
Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.16225».IsInnerInverse.kronecker`,
  `Papers.«arxiv-2106.16225».exists_isInnerInverse`,
  `Papers.«arxiv-2106.16225».rank_one_sub_mul_of_isInnerInverse`,
  `Papers.«arxiv-2106.16225».rank_fromRows_eq_add_sub_mul_of_isInnerInverse`,
  `Papers.«arxiv-2106.16225».rank_fromRows_eq_right_add_sub_mul_of_isInnerInverse`:
  Kronecker stability and universal existence of Penrose `{1}`-inverses over any field, rank of
  complementary oblique projectors `I - A⁻ A`, and the Marsaglia–Styan rank formula for
  row-partitioned block matrices.
- `Papers.«arxiv-2106.16225».kroneckerBlockMatrix`,
  `Papers.«arxiv-2106.16225».rank_kroneckerBlockMatrix`,
  `Papers.«arxiv-2106.16225».rank_fromRows_one_kronecker_kronecker_one`,
  `Papers.«arxiv-2106.16225».rank_fromRows_kronecker_kronecker_one`,
  `Papers.«arxiv-2106.16225».rank_fromRows_kronecker_one_kronecker`:
  Chuai–Tian rank formulas for alternating Kronecker block matrices.
- `Papers.«arxiv-2106.16225».rank_fromRows_mul_self`,
  `Papers.«arxiv-2106.16225».rank_fromRows_one_left`,
  `Papers.«arxiv-2106.16225».rank_mul_posDef_mul_transpose`,
  `Papers.«arxiv-2106.16225».PosDef.kronecker`:
  shared-factor row-block rank identities and positive-definite congruence and Kronecker lemmas.
- `Papers.«arxiv-2106.16225».leftInverseOfFullColRank`,
  `Papers.«arxiv-2106.16225».rightInverseOfFullRowRank`,
  `Papers.«arxiv-2106.16225».blockRows`,
  `Papers.«arxiv-2106.16225».rank_blockRows_congr_left_mul`,
  `Papers.«arxiv-2106.16225».rank_blockRows_eq_of_subset_span`,
  `Papers.«arxiv-2106.16225».rank_blockRows_eq_rank_fromRows`:
  closed-form left/right pseudoinverses and rank-preserving block row factoring and deletion
  operations.
- `Papers.«arxiv-2106.16225».measure_pi_submodule_eq_zero`,
  `Papers.«arxiv-2106.16225».ae_rank_eq_min_of_indep_noAtoms`,
  `Papers.«arxiv-2106.16225».ae_rank_mul_eq_min_of_indep_noAtoms`,
  `Papers.«arxiv-2106.16225».ae_rank_chain_eq_min`,
  `Papers.«arxiv-2106.16225».exists_counterexample_corollary_22_omitted_last_dim`:
  almost-sure maximal rank of random weight matrices and matrix product chains under continuous
  independent entry distributions, together with the repaired statement and concrete counterexample
  for the final column dimension in Corollary 22.

## Source correspondence

- Section 4.1 (`\label{sec:rank}`, `main.tex:226-237`) and Appendix S2.2
  (`\label{supp:helper-lemmas}`, `supplementary.tex:96-122`):
  - Eq. `\label{eq:z-structure}` (`main.tex:228`): `kroneckerBlockMatrix`.
  - Marsaglia–Styan row-block rank formula (`supplementary.tex:106, 151`):
    `rank_fromRows_eq_add_sub_mul_of_isInnerInverse`,
    `rank_fromRows_eq_right_add_sub_mul_of_isInnerInverse`.
  - Projector rank formula (`supplementary.tex:120`):
    `range_one_sub_mul_of_isInnerInverse`, `rank_one_sub_mul_of_isInnerInverse`,
    `rank_one_sub_mul_left_of_isInnerInverse`.
  - Lemma 1 (`\label{lemma:kronecker-block}`, `main.tex:232-236`) and Lemma 14
    (`\label{lemma:supp-kronecker-block}`, `supplementary.tex:96-122`):
    `rank_kroneckerBlockMatrix`, `rank_fromRows_one_kronecker_kronecker_one`.
  - Lemma 15 (`\label{lemma:supp-kronecker-block-general}`, `supplementary.tex:124-156`):
    `rank_fromRows_kronecker_kronecker_one`, `rank_fromRows_kronecker_one_left`,
    `rank_fromRows_kronecker_one_kronecker`, `rank_fromRows_one_kronecker_kronecker`.
  - Lemma 16 (`\label{lemma:block-shared}`, `supplementary.tex:159-173`):
    `rank_fromRows_mul_self`, `rank_fromRows_self_mul`.
  - Corollary 17 (`supplementary.tex:174-179`):
    `rank_fromRows_one_left`, `rank_fromRows_one_right`.
  - Lemma 18 (`\label{lemma:outer-equality}`, `supplementary.tex:182-189`):
    `rank_mul_posDef_mul_transpose`, `rank_mul_transpose_self`, `rank_transpose_mul_self`,
    `PosDef.kronecker`, `PosDef.one_kronecker`.
- Appendix S2.3 (`supplementary.tex:191-204`):
  `leftInverseOfFullColRank`, `rightInverseOfFullRowRank`, `leftInverseOfFullColRank_mul`,
  `mul_rightInverseOfFullRowRank`, `leftInverseOfFullColRank_eq_pinv`,
  `rightInverseOfFullColRank_eq_pinv`.
- Appendix S2.4 (`\label{supp:row-col-ops}`, `supplementary.tex:205-315`):
  `rank_mul_eq_left_of_rank_eq_card`, `rank_kronecker_one_eq_card_of_rank_eq_card`,
  `rank_one_kronecker_eq_card_of_rank_eq_card`, `blockRows`,
  `rank_blockRows_eq_finrank_iSup_range_transpose`, `rank_blockRows_congr_left_mul`,
  `rank_blockRows_eq_of_subset_span`, `rank_blockRows_eq_rank_fromRows`.
- Appendix S2.6 (`\label{supp:full_rank_weight}`, `supplementary.tex:359-427`):
  - Lemma 20 (`\label{full_rank_weight}`, `supplementary.tex:361-390`):
    `ae_rank_eq_min_of_indep_noAtoms`.
  - Lemma 21 (`\label{two_matrix}`, `supplementary.tex:392-414`):
    `ae_rank_mul_eq_min_of_indep_noAtoms`.
  - Corollary 22 (`supplementary.tex:417-426`):
    `ae_rank_chain_eq_min`, `exists_counterexample_corollary_22_omitted_last_dim`.

## Formalization notes

- In Appendix S2.6, Corollary 22 (`supplementary.tex:417-426`), for $n$ random weight matrices
  $W^i \in \mathbb{R}^{m_i \times m_{i+1}}$ ($i = 1, \dots, n$) with product
  $W = W^1 \cdots W^n \in \mathbb{R}^{m_1 \times m_{n+1}}$, the displayed equation
  (`supplementary.tex:420`) writes $\mathrm{rank}(W) = \min(m_1, \dots, m_n)$, omitting the final
  column dimension $m_{n+1}$ from the minimum. Recursive application of Lemma 21 yields
  $\mathrm{rank}(W) = \min(m_1, \dots, m_n, m_{n+1})$ almost surely (`ae_rank_chain_eq_min`), and
  when $n = 1$, $m_1 = 2$, $m_2 = 1$, every $2 \times 1$ matrix $W^1 \in \mathbb{R}^{2 \times 1}$
  has $\mathrm{rank}(W^1) \le 1 < 2 = \min(m_1)$
  (`exists_counterexample_corollary_22_omitted_last_dim`).
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix Unitary MeasureTheory
open scoped Kronecker

/-! ### 1. Generalized inverse projectors and the Marsaglia–Styan rank formula -/

section GeneralizedInverseProjectors

/-- The Kronecker product of two inner `{1}`-inverses over a commutative semiring is an inner
`{1}`-inverse of the Kronecker product. -/
theorem IsInnerInverse.kronecker {R m n p q : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {A : Matrix m n R} {G : Matrix n m R} {B : Matrix p q R} {H : Matrix q p R}
    (hA : A.IsInnerInverse G) (hB : B.IsInnerInverse H) :
    (A ⊗ₖ B).IsInnerInverse (G ⊗ₖ H) := by
  rw [Matrix.isInnerInverse_iff, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hA.mul_mul_eq_self, hB.mul_mul_eq_self]

/-- Over any field `K`, every rectangular matrix `A : Matrix m n K` admits an inner `{1}`-inverse
`G : Matrix n m K` satisfying `A * G * A = A`. -/
theorem exists_isInnerInverse {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) : ∃ G : Matrix n m K, A.IsInnerInverse G := by
  classical
  obtain ⟨s, hs⟩ := A.toLin'.rangeRestrict.exists_rightInverse_of_surjective
    A.toLin'.range_rangeRestrict
  obtain ⟨p, hp⟩ := (LinearMap.range A.toLin').subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let gLin : (m → K) →ₗ[K] (n → K) := s.comp p
  have hcomp : (A.toLin'.comp gLin).comp A.toLin' = A.toLin' := by
    refine LinearMap.ext fun x ↦ ?_
    have hpx : p (A.toLin' x) = A.toLin'.rangeRestrict x := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hp (A.toLin'.rangeRestrict x)
    have hsx := LinearMap.congr_fun hs (A.toLin'.rangeRestrict x)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hsx
    change A.toLin' (s (p (A.toLin' x))) = A.toLin' x
    rw [hpx]
    exact congrArg Subtype.val hsx
  refine ⟨LinearMap.toMatrix' gLin, ?_⟩
  rw [Matrix.isInnerInverse_iff]
  have hmat := congrArg LinearMap.toMatrix' hcomp
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using hmat

/-- For any inner `{1}`-inverse `G` of `A` over a ring `R`, the column range of the complementary
idempotent `1 - G * A` equals the kernel of `A.mulVecLin`. -/
theorem range_one_sub_mul_of_isInnerInverse {R m n : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R} {G : Matrix n m R} (h : A.IsInnerInverse G) :
    LinearMap.range (1 - G * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.mul_mul_eq_self,
      sub_self, zero_mulVec]
  · rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero, sub_zero]

/-- Over a field `K`, if `G` is an inner `{1}`-inverse of `A : Matrix m n K`, then the
complementary projector `1 - G * A` has rank `Fintype.card n - A.rank`. -/
theorem rank_one_sub_mul_of_isInnerInverse {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n K} {G : Matrix n m K} (h : A.IsInnerInverse G) :
    (1 - G * A).rank = Fintype.card n - A.rank := by
  have hsum := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hsum
  rw [Matrix.rank, range_one_sub_mul_of_isInnerInverse h]
  omega

/-- Over a field `K`, if `G` is an inner `{1}`-inverse of `A : Matrix m n K`, then the
complementary left projector `1 - A * G` has rank `Fintype.card m - A.rank`. -/
theorem rank_one_sub_mul_left_of_isInnerInverse {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n K} {G : Matrix n m K} (h : A.IsInnerInverse G) :
    (1 - A * G).rank = Fintype.card m - A.rank := by
  rw [← Matrix.rank_transpose (1 - A * G), transpose_sub, transpose_one, transpose_mul,
    rank_one_sub_mul_of_isInnerInverse h.transpose, Matrix.rank_transpose]

/-- Swapping the top and bottom blocks of a row-partitioned matrix `Matrix.fromRows A C` preserves
its rank. -/
theorem rank_fromRows_comm {K m₁ m₂ n : Type*} [Field K] [Fintype n]
    (A : Matrix m₁ n K) (C : Matrix m₂ n K) :
    (Matrix.fromRows A C).rank = (Matrix.fromRows C A).rank := by
  let e : (m₁ ⊕ m₂ → K) ≃ₗ[K] (m₂ ⊕ m₁ → K) :=
    LinearEquiv.funCongrLeft K K (Equiv.sumComm m₂ m₁)
  have hcomp : e.toLinearMap.comp (Matrix.fromRows A C).mulVecLin =
      (Matrix.fromRows C A).mulVecLin := by
    ext x (i | j) <;> rfl
  rw [Matrix.rank, Matrix.rank, ← hcomp, LinearMap.range_comp]
  exact (e.submoduleMap (LinearMap.range (Matrix.fromRows A C).mulVecLin)).finrank_eq

/-- **Marsaglia–Styan rank formula for row-partitioned matrices (top pivot).** Over a field `K`,
for `A : Matrix m₁ n K`, `C : Matrix m₂ n K`, and any inner `{1}`-inverse `G : Matrix n m₁ K`
of `A`, `(Matrix.fromRows A C).rank = A.rank + (C - C * G * A).rank`. -/
theorem rank_fromRows_eq_add_sub_mul_of_isInnerInverse {K m₁ m₂ n : Type*} [Field K]
    [Fintype m₁] [Fintype n]
    {A : Matrix m₁ n K} (C : Matrix m₂ n K) {G : Matrix n m₁ K} (h : A.IsInnerInverse G) :
    (Matrix.fromRows A C).rank = A.rank + (C - C * G * A).rank := by
  let Φ : (m₁ ⊕ m₂ → K) ≃ₗ[K] (m₁ → K) × (m₂ → K) :=
    { toFun := fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr - (C * G) *ᵥ (w ∘ Sum.inl))
      invFun := fun uv ↦ Sum.elim uv.1 (uv.2 + (C * G) *ᵥ uv.1)
      map_add' := fun w₁ w₂ ↦ by
        ext i
        · rfl
        · have : (w₁ + w₂) ∘ Sum.inl = (w₁ ∘ Sum.inl) + (w₂ ∘ Sum.inl) := rfl
          change ((w₁ + w₂) ∘ Sum.inr - (C * G) *ᵥ ((w₁ + w₂) ∘ Sum.inl)) i =
            ((w₁ ∘ Sum.inr - (C * G) *ᵥ (w₁ ∘ Sum.inl)) +
              (w₂ ∘ Sum.inr - (C * G) *ᵥ (w₂ ∘ Sum.inl))) i
          rw [this, mulVec_add]
          simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
          ring
      map_smul' := fun c w ↦ by
        ext i
        · rfl
        · have : (c • w) ∘ Sum.inl = c • (w ∘ Sum.inl) := rfl
          change ((c • w) ∘ Sum.inr - (C * G) *ᵥ ((c • w) ∘ Sum.inl)) i =
            (c • (w ∘ Sum.inr - (C * G) *ᵥ (w ∘ Sum.inl))) i
          rw [this, mulVec_smul]
          simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
            smul_eq_mul, mul_sub]
      left_inv := fun w ↦ by
        ext (i | j)
        · rfl
        · simp
      right_inv := fun ⟨u, v⟩ ↦ by
        ext i <;> simp }
  have hΦ : ∀ x : n → K,
      Φ ((Matrix.fromRows A C).mulVecLin x) =
        (A.mulVecLin x, (C - C * G * A).mulVecLin x) := by
    intro x
    have hinl : ((Matrix.fromRows A C) *ᵥ x) ∘ Sum.inl = A *ᵥ x := by
      ext i; simp [fromRows_mulVec]
    have hinr : ((Matrix.fromRows A C) *ᵥ x) ∘ Sum.inr = C *ᵥ x := by
      ext j; simp [fromRows_mulVec]
    ext i
    · exact congr_fun hinl i
    · change (((Matrix.fromRows A C) *ᵥ x) ∘ Sum.inr -
        (C * G) *ᵥ (((Matrix.fromRows A C) *ᵥ x) ∘ Sum.inl)) i = ((C - C * G * A) *ᵥ x) i
      rw [hinl, hinr, sub_mulVec, mulVec_mulVec]
  have hrange : LinearMap.range (Φ.toLinearMap.comp (Matrix.fromRows A C).mulVecLin) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range (C - C * G * A).mulVecLin) := by
    ext ⟨u, v⟩
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, hΦ,
      Submodule.mem_prod, Prod.mk.injEq]
    refine ⟨fun ⟨x, hxu, hxv⟩ ↦ ⟨⟨x, hxu⟩, ⟨x, hxv⟩⟩, ?_⟩
    rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    refine ⟨G *ᵥ (A *ᵥ x) + (y - G *ᵥ (A *ᵥ y)), ?_, ?_⟩
    · simp only [mulVecLin_apply, mulVec_add, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
        h.mul_mul_eq_self, sub_self, add_zero]
    · have hCGA : ∀ z : n → K, (C - C * G * A) *ᵥ (G *ᵥ (A *ᵥ z)) = 0 := fun z ↦ by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.sub_mul, Matrix.sub_mul]
        have : C * G * A * G * A = C * G * A := by
          calc C * G * A * G * A = C * G * (A * G * A) := by simp only [Matrix.mul_assoc]
            _ = C * G * A := by rw [h.mul_mul_eq_self]
        rw [this, sub_self, zero_mulVec]
      simp only [mulVecLin_apply, mulVec_add, mulVec_sub, hCGA, sub_zero, zero_add]
  have hfin : (Matrix.fromRows A C).rank =
      Module.finrank K (LinearMap.range (Φ.toLinearMap.comp (Matrix.fromRows A C).mulVecLin)) := by
    rw [Matrix.rank, LinearMap.range_comp]
    exact (Φ.submoduleMap (LinearMap.range (Matrix.fromRows A C).mulVecLin)).finrank_eq
  rw [hfin, hrange, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    Matrix.rank, Matrix.rank]

/-- **Marsaglia–Styan rank formula for row-partitioned matrices (bottom pivot).** Over a field `K`,
for `A : Matrix m₁ n K`, `C : Matrix m₂ n K`, and any inner `{1}`-inverse `H : Matrix n m₂ K`
of `C`, `(Matrix.fromRows A C).rank = C.rank + (A - A * H * C).rank`. -/
theorem rank_fromRows_eq_right_add_sub_mul_of_isInnerInverse {K m₁ m₂ n : Type*} [Field K]
    [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) {C : Matrix m₂ n K} {H : Matrix n m₂ K} (h : C.IsInnerInverse H) :
    (Matrix.fromRows A C).rank = C.rank + (A - A * H * C).rank := by
  rw [rank_fromRows_comm, rank_fromRows_eq_add_sub_mul_of_isInnerInverse A h]

end GeneralizedInverseProjectors

/-! ### 2. Helper lemmas on Kronecker block matrices and positive-definite congruences -/

section KroneckerBlockLemmas

private lemma kronecker_sub_right {R m n p q : Type*} [NonUnitalNonAssocRing R]
    (A : Matrix m n R) (B₁ B₂ : Matrix p q R) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_sub]

private lemma sub_kronecker_left {R m n p q : Type*} [NonUnitalNonAssocRing R]
    (A₁ A₂ : Matrix m n R) (B : Matrix p q R) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [sub_mul]

/-- The alternating Kronecker row-partitioned matrix
`Z(C, D) = Matrix.fromRows (I_q ⊗ₖ C) (D ⊗ₖ I_n)` associated with `C : Matrix m n R` and
`D : Matrix p q R`. -/
def kroneckerBlockMatrix {R m n p q : Type*} [Semiring R] [DecidableEq q] [DecidableEq n]
    (C : Matrix m n R) (D : Matrix p q R) :
    Matrix ((q × m) ⊕ (p × n)) (q × n) R :=
  Matrix.fromRows ((1 : Matrix q q R) ⊗ₖ C) (D ⊗ₖ (1 : Matrix n n R))

/-- Definitional unfolding of `kroneckerBlockMatrix`. -/
theorem kroneckerBlockMatrix_def {R m n p q : Type*} [Semiring R] [DecidableEq q] [DecidableEq n]
    (C : Matrix m n R) (D : Matrix p q R) :
    kroneckerBlockMatrix C D =
      Matrix.fromRows ((1 : Matrix q q R) ⊗ₖ C) (D ⊗ₖ (1 : Matrix n n R)) := by
  rfl

/-- **Chuai–Tian rank formula for alternating Kronecker block matrices.** Over any field `K`, for
`C : Matrix m n K` and `D : Matrix p q K`,
`(Matrix.fromRows (1 ⊗ₖ C) (D ⊗ₖ 1)).rank = |q| * C.rank + |n| * D.rank - C.rank * D.rank`. -/
theorem rank_fromRows_one_kronecker_kronecker_one {K m n p q : Type*} [Field K]
    [Finite m] [Fintype n] [Fintype q] [DecidableEq q] [DecidableEq n]
    (C : Matrix m n K) (D : Matrix p q K) :
    (Matrix.fromRows ((1 : Matrix q q K) ⊗ₖ C) (D ⊗ₖ (1 : Matrix n n K))).rank =
      Fintype.card q * C.rank + Fintype.card n * D.rank - C.rank * D.rank := by
  have := Fintype.ofFinite m
  obtain ⟨G, hG⟩ := exists_isInnerInverse C
  have h1G : ((1 : Matrix q q K) ⊗ₖ C).IsInnerInverse ((1 : Matrix q q K) ⊗ₖ G) :=
    IsInnerInverse.kronecker Matrix.isInnerInverse_one hG
  rw [rank_fromRows_eq_add_sub_mul_of_isInnerInverse (D ⊗ₖ (1 : Matrix n n K)) h1G]
  have hmul : (D ⊗ₖ (1 : Matrix n n K)) * ((1 : Matrix q q K) ⊗ₖ G) * ((1 : Matrix q q K) ⊗ₖ C) =
      D ⊗ₖ (G * C) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  rw [hmul, ← kronecker_sub_right, Matrix.rank_kronecker, Matrix.rank_kronecker, Matrix.rank_one,
    rank_one_sub_mul_of_isInnerInverse hG]
  have hCD : C.rank * D.rank ≤ Fintype.card n * D.rank :=
    Nat.mul_le_mul_right D.rank C.rank_le_card_width
  rw [Nat.mul_sub, mul_comm D.rank (Fintype.card n), mul_comm D.rank C.rank]
  omega

/-- The rank of `kroneckerBlockMatrix C D` equals
`Fintype.card q * C.rank + Fintype.card n * D.rank - C.rank * D.rank`. -/
@[simp, grind =]
theorem rank_kroneckerBlockMatrix {K m n p q : Type*} [Field K]
    [Finite m] [Fintype n] [Fintype q] [DecidableEq q] [DecidableEq n]
    (C : Matrix m n K) (D : Matrix p q K) :
    (kroneckerBlockMatrix C D).rank =
      Fintype.card q * C.rank + Fintype.card n * D.rank - C.rank * D.rank :=
  rank_fromRows_one_kronecker_kronecker_one C D

/-- **General Kronecker row-partitioned rank formula (right identity in bottom block).** Over any
field `K`, for `A₁ : Matrix m₁ n₁ K`, `A₂ : Matrix m₂ n₂ K`, and `B : Matrix p n₁ K`,
`(Matrix.fromRows (A₁ ⊗ₖ A₂) (B ⊗ₖ 1)).rank =
  A₂.rank * ((Matrix.fromRows A₁ B).rank - B.rank) + |n₂| * B.rank`. -/
theorem rank_fromRows_kronecker_kronecker_one {K m₁ n₁ m₂ n₂ p : Type*} [Field K]
    [Fintype n₁] [Fintype n₂] [Finite p] [DecidableEq n₂]
    (A₁ : Matrix m₁ n₁ K) (A₂ : Matrix m₂ n₂ K) (B : Matrix p n₁ K) :
    (Matrix.fromRows (A₁ ⊗ₖ A₂) (B ⊗ₖ (1 : Matrix n₂ n₂ K))).rank =
      A₂.rank * ((Matrix.fromRows A₁ B).rank - B.rank) + Fintype.card n₂ * B.rank := by
  have := Fintype.ofFinite p
  obtain ⟨G, hG⟩ := exists_isInnerInverse B
  have hB1 : (B ⊗ₖ (1 : Matrix n₂ n₂ K)).IsInnerInverse (G ⊗ₖ (1 : Matrix n₂ n₂ K)) :=
    IsInnerInverse.kronecker hG Matrix.isInnerInverse_one
  rw [rank_fromRows_eq_right_add_sub_mul_of_isInnerInverse (A₁ ⊗ₖ A₂) hB1,
    rank_fromRows_eq_right_add_sub_mul_of_isInnerInverse A₁ hG]
  have hmul : (A₁ ⊗ₖ A₂) * (G ⊗ₖ (1 : Matrix n₂ n₂ K)) * (B ⊗ₖ (1 : Matrix n₂ n₂ K)) =
      (A₁ * G * B) ⊗ₖ A₂ := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hmul, ← sub_kronecker_left, Matrix.rank_kronecker, Matrix.rank_kronecker, Matrix.rank_one,
    Nat.add_sub_cancel_left]
  ring

/-- Row-swapped form of `rank_fromRows_kronecker_kronecker_one` with `B ⊗ₖ 1` in the top block. -/
theorem rank_fromRows_kronecker_one_left {K m₁ n₁ m₂ n₂ p : Type*} [Field K]
    [Fintype n₁] [Fintype n₂] [Finite p] [DecidableEq n₂]
    (B : Matrix p n₁ K) (A₁ : Matrix m₁ n₁ K) (A₂ : Matrix m₂ n₂ K) :
    (Matrix.fromRows (B ⊗ₖ (1 : Matrix n₂ n₂ K)) (A₁ ⊗ₖ A₂)).rank =
      A₂.rank * ((Matrix.fromRows A₁ B).rank - B.rank) + Fintype.card n₂ * B.rank := by
  rw [rank_fromRows_comm, rank_fromRows_kronecker_kronecker_one]

/-- **General Kronecker row-partitioned rank formula (left identity in bottom block).** Over any
field `K`, for `A₁ : Matrix m₁ n₁ K`, `A₂ : Matrix m₂ n₂ K`, and `B : Matrix p n₂ K`,
`(Matrix.fromRows (A₁ ⊗ₖ A₂) (1 ⊗ₖ B)).rank =
  A₁.rank * ((Matrix.fromRows A₂ B).rank - B.rank) + |n₁| * B.rank`. -/
theorem rank_fromRows_kronecker_one_kronecker {K m₁ n₁ m₂ n₂ p : Type*} [Field K]
    [Fintype n₁] [Fintype n₂] [Finite p] [DecidableEq n₁]
    (A₁ : Matrix m₁ n₁ K) (A₂ : Matrix m₂ n₂ K) (B : Matrix p n₂ K) :
    (Matrix.fromRows (A₁ ⊗ₖ A₂) ((1 : Matrix n₁ n₁ K) ⊗ₖ B)).rank =
      A₁.rank * ((Matrix.fromRows A₂ B).rank - B.rank) + Fintype.card n₁ * B.rank := by
  have := Fintype.ofFinite p
  obtain ⟨G, hG⟩ := exists_isInnerInverse B
  have h1B : ((1 : Matrix n₁ n₁ K) ⊗ₖ B).IsInnerInverse ((1 : Matrix n₁ n₁ K) ⊗ₖ G) :=
    IsInnerInverse.kronecker Matrix.isInnerInverse_one hG
  rw [rank_fromRows_eq_right_add_sub_mul_of_isInnerInverse (A₁ ⊗ₖ A₂) h1B,
    rank_fromRows_eq_right_add_sub_mul_of_isInnerInverse A₂ hG]
  have hmul : (A₁ ⊗ₖ A₂) * ((1 : Matrix n₁ n₁ K) ⊗ₖ G) * ((1 : Matrix n₁ n₁ K) ⊗ₖ B) =
      A₁ ⊗ₖ (A₂ * G * B) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hmul, ← kronecker_sub_right, Matrix.rank_kronecker, Matrix.rank_kronecker, Matrix.rank_one,
    Nat.add_sub_cancel_left]
  ring

/-- Row-swapped form of `rank_fromRows_kronecker_one_kronecker` with `1 ⊗ₖ B` in the top block. -/
theorem rank_fromRows_one_kronecker_kronecker {K m₁ n₁ m₂ n₂ p : Type*} [Field K]
    [Fintype n₁] [Fintype n₂] [Finite p] [DecidableEq n₁]
    (B : Matrix p n₂ K) (A₁ : Matrix m₁ n₁ K) (A₂ : Matrix m₂ n₂ K) :
    (Matrix.fromRows ((1 : Matrix n₁ n₁ K) ⊗ₖ B) (A₁ ⊗ₖ A₂)).rank =
      A₁.rank * ((Matrix.fromRows A₂ B).rank - B.rank) + Fintype.card n₁ * B.rank := by
  rw [rank_fromRows_comm, rank_fromRows_kronecker_one_kronecker]

/-- **Shared right-factor row-block rank identity.** Stacking `A` and `B * A` vertically does not
increase the rank beyond `A.rank`. -/
@[scoped simp, scoped grind =]
theorem rank_fromRows_mul_self {K p q m : Type*} [Field K] [Fintype p] [Fintype q]
    (A : Matrix p q K) (B : Matrix m p K) :
    (Matrix.fromRows A (B * A)).rank = A.rank := by
  obtain ⟨G, hG⟩ := exists_isInnerInverse A
  rw [rank_fromRows_eq_add_sub_mul_of_isInnerInverse (B * A) hG]
  have hBA : B * A * G * A = B * A := by
    calc B * A * G * A = B * (A * G * A) := by simp only [Matrix.mul_assoc]
      _ = B * A := by rw [hG.mul_mul_eq_self]
  rw [hBA, sub_self, Matrix.rank_zero, add_zero]

/-- Stacking `B * A` above `A` has rank equal to `A.rank`. -/
@[scoped simp, scoped grind =]
theorem rank_fromRows_self_mul {K p q m : Type*} [Field K] [Fintype p] [Fintype q]
    (A : Matrix p q K) (B : Matrix m p K) :
    (Matrix.fromRows (B * A) A).rank = A.rank := by
  rw [rank_fromRows_comm, rank_fromRows_mul_self]

/-- Stacking the identity matrix `1 : Matrix p p K` above any matrix `B : Matrix m p K` yields a
matrix of full column rank `Fintype.card p`. -/
@[scoped simp, scoped grind =]
theorem rank_fromRows_one_left {K p m : Type*} [Field K] [Fintype p] [DecidableEq p]
    (B : Matrix m p K) :
    (Matrix.fromRows (1 : Matrix p p K) B).rank = Fintype.card p := by
  simpa only [Matrix.mul_one, Matrix.rank_one] using rank_fromRows_mul_self (1 : Matrix p p K) B

/-- Stacking any matrix `B : Matrix m p K` above `1 : Matrix p p K` yields a matrix of full column
rank `Fintype.card p`. -/
@[scoped simp, scoped grind =]
theorem rank_fromRows_one_right {K p m : Type*} [Field K] [Fintype p] [DecidableEq p]
    (B : Matrix m p K) :
    (Matrix.fromRows B (1 : Matrix p p K)).rank = Fintype.card p := by
  rw [rank_fromRows_comm, rank_fromRows_one_left]

/-- For any real matrix `A : Matrix m n ℝ`, `(Aᵀ * A).rank = A.rank`. -/
@[scoped simp, scoped grind =]
theorem rank_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (Aᵀ * A).rank = A.rank :=
  A.rank_conjTranspose_mul_self

/-- For any real matrix `A : Matrix m n ℝ`, `(A * Aᵀ).rank = A.rank`. -/
theorem rank_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ).rank = A.rank :=
  A.rank_self_mul_conjTranspose

/-- **Rank invariance under positive-definite congruence.** For any real matrix `A : Matrix m n ℝ`
and any symmetric positive-definite matrix `B : Matrix n n ℝ`, `(A * B * Aᵀ).rank = A.rank`. -/
theorem rank_mul_posDef_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {B : Matrix n n ℝ} (hB : B.PosDef) :
    (A * B * Aᵀ).rank = A.rank := by
  have hker : LinearMap.ker (A * B * Aᵀ).mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [← mulVec_mulVec, hx, mulVec_zero]⟩
    by_contra hne
    have hpos : 0 < star (Aᵀ *ᵥ x) ⬝ᵥ (B *ᵥ (Aᵀ *ᵥ x)) := hB.dotProduct_mulVec_pos hne
    have hzero : star (Aᵀ *ᵥ x) ⬝ᵥ (B *ᵥ (Aᵀ *ᵥ x)) = 0 := by
      have : star (Aᵀ *ᵥ x) ⬝ᵥ (B *ᵥ (Aᵀ *ᵥ x)) = x ⬝ᵥ ((A * B * Aᵀ) *ᵥ x) := by
        rw [star_trivial]
        conv_rhs => rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose]
      rw [this, hx, dotProduct_zero]
    exact hpos.ne' hzero
  have h1 := (A * B * Aᵀ).mulVecLin.finrank_range_add_finrank_ker
  have h2 := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hker] at h1
  rw [← Matrix.rank, Matrix.rank_transpose] at h2
  omega

/-- Kronecker product of a positive diagonal matrix `diagonal d` (`∀ i, 0 < d i`) with a
positive-definite real matrix `B` is positive-definite. -/
theorem PosDef.diagonal_kronecker {m n : Type*} [Finite m] [Finite n] [DecidableEq m]
    {d : m → ℝ} (hd : ∀ i, 0 < d i) {B : Matrix n n ℝ} (hB : B.PosDef) :
    (diagonal d ⊗ₖ B).PosDef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hdH : (diagonal d).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ IsSelfAdjoint.of_nonneg (hd i).le)
  refine PosDef.of_dotProduct_mulVec_pos (hdH.kronecker hB.1) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ ((diagonal d ⊗ₖ B) *ᵥ x) =
      ∑ i : m, d i * ((fun j ↦ x (i, j)) ⬝ᵥ (B *ᵥ fun j ↦ x (i, j))) := by
    rw [star_trivial]
    simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : (∑ k : m, ∑ l : n, diagonal d i k * B j l * x (k, l)) =
        d i * ∑ l : n, B j l * x (i, l) := by
      rw [Finset.sum_eq_single i]
      · simp only [diagonal_apply_eq, Finset.mul_sum, mul_assoc]
      · intro k _ hki
        simp [diagonal_apply_ne _ hki.symm]
      · simp
    rw [hinner]
    ring
  rw [hquad]
  obtain ⟨⟨i₀, j₀⟩, hne⟩ : ∃ ij : m × n, x ij ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hxi₀ : (fun j ↦ x (i₀, j)) ≠ 0 := fun h ↦ hne (congr_fun h j₀)
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le ?_) ⟨i₀, Finset.mem_univ i₀,
    mul_pos (hd i₀) ?_⟩
  · simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ x (i, j))
  · simpa only [star_trivial] using hB.dotProduct_mulVec_pos hxi₀

/-- Kronecker product `(1 : Matrix m m ℝ) ⊗ₖ B` with an identity matrix on the left is
positive-definite whenever `B` is positive-definite. -/
theorem PosDef.one_kronecker (m : Type*) {n : Type*} [Finite m] [Finite n] [DecidableEq m]
    {B : Matrix n n ℝ} (hB : B.PosDef) :
    ((1 : Matrix m m ℝ) ⊗ₖ B).PosDef := by
  simpa only [diagonal_one] using PosDef.diagonal_kronecker (m := m) (fun _ ↦ zero_lt_one) hB

/-- Kronecker product `A ⊗ₖ (1 : Matrix n n ℝ)` with an identity matrix on the right is
positive-definite whenever `A` is positive-definite. -/
theorem PosDef.kronecker_one {m : Type*} (n : Type*) [Finite m] [Finite n] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.PosDef) :
    (A ⊗ₖ (1 : Matrix n n ℝ)).PosDef := by
  rw [← submatrix_swap_kronecker (1 : Matrix n n ℝ) A]
  exact (PosDef.one_kronecker n hA).submatrix (Equiv.prodComm m n).injective

/-- The Kronecker product `A ⊗ₖ B` of two real positive-definite matrices is positive-definite. -/
theorem PosDef.kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let U : Matrix m m ℝ := hA.1.eigenvectorUnitary
  let d : m → ℝ := hA.1.eigenvalues
  have hA_eq : A = U * diagonal d * Uᴴ := by
    have hsp := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, star_eq_conjTranspose, U, d] using hsp
  have hAB_eq : A ⊗ₖ B =
      (U ⊗ₖ (1 : Matrix n n ℝ)) * (diagonal d ⊗ₖ B) * (U ⊗ₖ (1 : Matrix n n ℝ))ᴴ := by
    calc A ⊗ₖ B
        = (U * diagonal d * Uᴴ) ⊗ₖ ((1 : Matrix n n ℝ) * B * (1 : Matrix n n ℝ)ᴴ) := by
            rw [← hA_eq, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = (U ⊗ₖ (1 : Matrix n n ℝ)) * (diagonal d ⊗ₖ B) * (Uᴴ ⊗ₖ (1 : Matrix n n ℝ)ᴴ) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = (U ⊗ₖ (1 : Matrix n n ℝ)) * (diagonal d ⊗ₖ B) * (U ⊗ₖ (1 : Matrix n n ℝ))ᴴ := by
            rw [conjTranspose_kronecker]
  have hdB : (diagonal d ⊗ₖ B).PosDef := PosDef.diagonal_kronecker hA.eigenvalues_pos hB
  have hvec_inj : Function.Injective (U ⊗ₖ (1 : Matrix n n ℝ)).vecMul := by
    intro v₁ v₂ hv
    have hcancel : (U ⊗ₖ (1 : Matrix n n ℝ)) * (Uᴴ ⊗ₖ (1 : Matrix n n ℝ)) = 1 := by
      have hUU : U * Uᴴ = 1 := by
        have h1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
        simpa only [Unitary.coe_star, star_eq_conjTranspose, U] using h1
      rw [← Matrix.mul_kronecker_mul, hUU, Matrix.mul_one, Matrix.one_kronecker_one]
    have hv' := congrArg (fun w ↦ w ᵥ* (Uᴴ ⊗ₖ (1 : Matrix n n ℝ))) hv
    simpa only [Matrix.vecMul_vecMul, hcancel, Matrix.vecMul_one] using hv'
  rw [hAB_eq]
  exact hdB.mul_mul_conjTranspose_same hvec_inj

/-- For any real matrix `A : Matrix m (q × n) ℝ` and any positive-definite covariance matrix
`Sxx : Matrix n n ℝ`, `(A * ((1 : Matrix q q ℝ) ⊗ₖ Sxx) * Aᵀ).rank = A.rank`. -/
theorem rank_mul_one_kronecker_posDef_mul_transpose {m q n : Type*}
    [Fintype m] [Fintype q] [Fintype n] [DecidableEq q]
    (A : Matrix m (q × n) ℝ) {Sxx : Matrix n n ℝ} (hS : Sxx.PosDef) :
    (A * ((1 : Matrix q q ℝ) ⊗ₖ Sxx) * Aᵀ).rank = A.rank :=
  rank_mul_posDef_mul_transpose A (PosDef.one_kronecker q hS)

end KroneckerBlockLemmas

/-! ### 3. Left/right/Moore–Penrose inverses and block row/column operations -/

section BlockRowColumnOperations

/-- Canonical closed-form left inverse `(Aᵀ * A)⁻¹ * Aᵀ` of a full-column-rank real matrix
`A : Matrix m n ℝ`. -/
noncomputable def leftInverseOfFullColRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix n m ℝ :=
  (Aᵀ * A)⁻¹ * Aᵀ

/-- Definitional unfolding of `leftInverseOfFullColRank`. -/
theorem leftInverseOfFullColRank_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    leftInverseOfFullColRank A = (Aᵀ * A)⁻¹ * Aᵀ := by
  rfl

/-- Canonical closed-form right inverse `Aᵀ * (A * Aᵀ)⁻¹` of a full-row-rank real matrix
`A : Matrix m n ℝ`. -/
noncomputable def rightInverseOfFullRowRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) : Matrix n m ℝ :=
  Aᵀ * (A * Aᵀ)⁻¹

/-- Definitional unfolding of `rightInverseOfFullRowRank`. -/
theorem rightInverseOfFullRowRank_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) :
    rightInverseOfFullRowRank A = Aᵀ * (A * Aᵀ)⁻¹ := by
  rfl

/-- If `A : Matrix m n ℝ` has full column rank `A.rank = Fintype.card n`, then
`leftInverseOfFullColRank A * A = 1`. -/
theorem leftInverseOfFullColRank_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n) :
    leftInverseOfFullColRank A * A = 1 := by
  have hunit : IsUnit (Aᵀ * A) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hA
  rw [leftInverseOfFullColRank_def, Matrix.mul_assoc,
    (Aᵀ * A).nonsing_inv_mul ((isUnit_iff_isUnit_det _).mp hunit)]

/-- If `A : Matrix m n ℝ` has full row rank `A.rank = Fintype.card m`, then
`A * rightInverseOfFullRowRank A = 1`. -/
theorem mul_rightInverseOfFullRowRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    A * rightInverseOfFullRowRank A = 1 := by
  have hunit : IsUnit (A * Aᵀ) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hA
  rw [rightInverseOfFullRowRank_def, ← Matrix.mul_assoc,
    (A * Aᵀ).mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hunit)]

/-- When `A : Matrix m n ℝ` has full column rank `A.rank = Fintype.card n`,
`leftInverseOfFullColRank A` coincides with the Moore–Penrose pseudoinverse `A.pinv`. -/
theorem leftInverseOfFullColRank_eq_pinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card n) :
    leftInverseOfFullColRank A = A.pinv := by
  have hinj : Function.Injective A.mulVec := (A.rank_eq_card_iff_mulVec_injective).mp hA
  simpa only [leftInverseOfFullColRank_def, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.pinv_eq_of_mulVec_injective hinj).symm

/-- When `A : Matrix m n ℝ` has full row rank `A.rank = Fintype.card m`,
`rightInverseOfFullRowRank A` coincides with the Moore–Penrose pseudoinverse `A.pinv`. -/
theorem rightInverseOfFullRowRank_eq_pinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    rightInverseOfFullRowRank A = A.pinv := by
  have hinj : Function.Injective A.vecMul := (A.rank_eq_card_iff_vecMul_injective).mp hA
  simpa only [rightInverseOfFullRowRank_def, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.pinv_eq_of_vecMul_injective hinj).symm

/-- Right multiplication by a full-row-rank matrix `B : Matrix r o K` (`B.rank = Fintype.card r`)
preserves matrix rank: `(A * B).rank = A.rank`. -/
theorem rank_mul_eq_left_of_rank_eq_card {K m r o : Type*} [Field K]
    [Finite m] [Fintype r] [Fintype o]
    (A : Matrix m r K) {B : Matrix r o K} (hB : B.rank = Fintype.card r) :
    (A * B).rank = A.rank := by
  have := Fintype.ofFinite m
  rw [← Matrix.rank_transpose (A * B), transpose_mul,
    Matrix.rank_mul_eq_right_of_rank_eq_card Bᵀ Aᵀ (by rw [Matrix.rank_transpose, hB]),
    Matrix.rank_transpose]

/-- If `A : Matrix m n K` has full column rank `A.rank = Fintype.card n`, then `A ⊗ₖ 1` has full
column rank `Fintype.card (n × p)`. -/
theorem rank_kronecker_one_eq_card_of_rank_eq_card {K m n : Type*} (p : Type*) [Field K]
    [Fintype n] [Fintype p] [DecidableEq p]
    {A : Matrix m n K} (hA : A.rank = Fintype.card n) :
    (A ⊗ₖ (1 : Matrix p p K)).rank = Fintype.card (n × p) := by
  rw [Matrix.rank_kronecker, hA, Matrix.rank_one, Fintype.card_prod]

/-- If `A : Matrix m n K` has full column rank `A.rank = Fintype.card n`, then `1 ⊗ₖ A` has full
column rank `Fintype.card (p × n)`. -/
theorem rank_one_kronecker_eq_card_of_rank_eq_card {K m n : Type*} (p : Type*) [Field K]
    [Fintype n] [Fintype p] [DecidableEq p]
    {A : Matrix m n K} (hA : A.rank = Fintype.card n) :
    ((1 : Matrix p p K) ⊗ₖ A).rank = Fintype.card (p × n) := by
  rw [Matrix.rank_kronecker, Matrix.rank_one, hA, Fintype.card_prod]

/-- Two matrices `M₁ : Matrix m₁ c K` and `M₂ : Matrix m₂ c K` with the same column index type `c`
and the same right nullspace `LinearMap.ker M₁.mulVecLin = LinearMap.ker M₂.mulVecLin` have equal
rank. -/
theorem rank_eq_of_ker_mulVecLin_eq {K m₁ m₂ c : Type*} [Field K] [Fintype c]
    {M₁ : Matrix m₁ c K} {M₂ : Matrix m₂ c K}
    (hker : LinearMap.ker M₁.mulVecLin = LinearMap.ker M₂.mulVecLin) :
    M₁.rank = M₂.rank := by
  have h1 := M₁.mulVecLin.finrank_range_add_finrank_ker
  have h2 := M₂.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hker] at h1
  rw [← Matrix.rank] at h2
  omega

/-- Vertically stacked indexed block matrix `P` with row blocks `R_blk i : Matrix (r i) c R`
indexed by `(⟨i, j⟩ : Σ i : ι, r i)`. -/
def blockRows {ι : Type*} {r : ι → Type*} {c R : Type*}
    (R_blk : ∀ i : ι, Matrix (r i) c R) : Matrix (Σ i : ι, r i) c R :=
  Matrix.of fun ij k ↦ R_blk ij.1 ij.2 k

/-- Definitional unfolding of `blockRows`. -/
theorem blockRows_def {ι : Type*} {r : ι → Type*} {c R : Type*}
    (R_blk : ∀ i : ι, Matrix (r i) c R) :
    blockRows R_blk = Matrix.of fun ij k ↦ R_blk ij.1 ij.2 k := by
  rfl

/-- Entrywise evaluation of `blockRows R_blk`. -/
@[simp, grind =]
theorem blockRows_apply {ι : Type*} {r : ι → Type*} {c R : Type*}
    (R_blk : ∀ i : ι, Matrix (r i) c R) (i : ι) (j : r i) (k : c) :
    blockRows R_blk ⟨i, j⟩ k = R_blk i j k := by
  rfl

/-- Matrix-vector multiplication of `blockRows R_blk` evaluated at block `i` and row `j`. -/
@[simp, grind =]
theorem blockRows_mulVec_apply {ι : Type*} {r : ι → Type*} {c R : Type*} [NonUnitalSemiring R]
    [Fintype c] (R_blk : ∀ i : ι, Matrix (r i) c R) (x : c → R) (i : ι) (j : r i) :
    (blockRows R_blk *ᵥ x) ⟨i, j⟩ = (R_blk i *ᵥ x) j := by
  rfl

/-- The kernel of `(blockRows R_blk).mulVecLin` is the intersection of the kernels of the individual
row blocks `(R_blk i).mulVecLin`. -/
theorem ker_blockRows_mulVecLin {ι : Type*} {r : ι → Type*} {c R : Type*}
    [CommSemiring R] [Fintype c]
    (R_blk : ∀ i : ι, Matrix (r i) c R) :
    LinearMap.ker (blockRows R_blk).mulVecLin = ⨅ i : ι, LinearMap.ker (R_blk i).mulVecLin := by
  ext x
  simp [Submodule.mem_iInf, funext_iff, Sigma.forall]

/-- The column range of the transpose `(blockRows R_blk)ᵀ` is the supremum of the column ranges of
`(R_blk i)ᵀ`. -/
theorem range_transpose_blockRows_mulVecLin {ι : Type*} {r : ι → Type*} {c R : Type*}
    [CommSemiring R] [Fintype ι] [∀ i, Fintype (r i)]
    (R_blk : ∀ i : ι, Matrix (r i) c R) :
    LinearMap.range (blockRows R_blk)ᵀ.mulVecLin =
      ⨆ i : ι, LinearMap.range (R_blk i)ᵀ.mulVecLin := by
  classical
  have hsum : ∀ y : (Σ i, r i) → R,
      (blockRows R_blk)ᵀ *ᵥ y = ∑ i : ι, (R_blk i)ᵀ *ᵥ fun j ↦ y ⟨i, j⟩ := by
    intro y
    ext k
    simp [mulVec, dotProduct, Fintype.sum_sigma]
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rintro _ ⟨y, rfl⟩
    rw [mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨fun j ↦ y ⟨i, j⟩, rfl⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨fun ij ↦ if h : ij.1 = i then z (h ▸ ij.2) else 0, ?_⟩
    rw [mulVecLin_apply, hsum, Finset.sum_eq_single i]
    · simp [mulVec_transpose]
    · intro i' _ hi'
      have : (fun j : r i' ↦
          if h : (⟨i', j⟩ : Σ i, r i).1 = i then z (h ▸ j) else 0) = 0 := by
        ext j; simp [hi']
      rw [this, mulVec_zero]
    · simp

/-- The rank of `blockRows R_blk` equals the dimension of the supremum of the transposed block
column spaces `⨆ i : ι, LinearMap.range (R_blk i)ᵀ.mulVecLin`. -/
theorem rank_blockRows_eq_finrank_iSup_range_transpose {ι : Type*} {r : ι → Type*} {c K : Type*}
    [Field K] [Finite ι] [∀ i, Fintype (r i)] [Fintype c]
    (R_blk : ∀ i : ι, Matrix (r i) c K) :
    (blockRows R_blk).rank =
      Module.finrank K ↥(⨆ i : ι, LinearMap.range (R_blk i)ᵀ.mulVecLin) := by
  have := Fintype.ofFinite ι
  rw [← Matrix.rank_transpose (blockRows R_blk), Matrix.rank,
    range_transpose_blockRows_mulVecLin]

/-- **Factoring-out block row operation.** If each row block factors as `R_blk i = L i * R'_blk i`
where `L i : Matrix (r i) (r' i) K` has full column rank `(L i).rank = Fintype.card (r' i)`, then
`(blockRows R_blk).rank = (blockRows R'_blk).rank`. -/
theorem rank_blockRows_congr_left_mul {ι : Type*} {r r' : ι → Type*} {c K : Type*}
    [Field K] [∀ i, Fintype (r' i)] [Fintype c]
    {R_blk : ∀ i : ι, Matrix (r i) c K} {L : ∀ i : ι, Matrix (r i) (r' i) K}
    {R'_blk : ∀ i : ι, Matrix (r' i) c K}
    (hfac : ∀ i : ι, R_blk i = L i * R'_blk i)
    (hL : ∀ i : ι, (L i).rank = Fintype.card (r' i)) :
    (blockRows R_blk).rank = (blockRows R'_blk).rank := by
  refine rank_eq_of_ker_mulVecLin_eq ?_
  rw [ker_blockRows_mulVecLin, ker_blockRows_mulVecLin]
  refine iInf_congr fun i ↦ ?_
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, hfac i, ← mulVec_mulVec]
  have hinj : Function.Injective (L i).mulVec :=
    ((L i).rank_eq_card_iff_mulVec_injective).mp (hL i)
  exact ⟨fun hx ↦ hinj (by rw [hx, mulVec_zero]), fun hx ↦ by rw [hx, mulVec_zero]⟩

/-- **Deletion block row operation (active subset).** If `S : Set ι` is a subset of block indices
such that every block `R_blk i` is a left multiple `M * R_blk j` of some block `j ∈ S`, then
restricting `blockRows R_blk` to `S` preserves its rank. -/
theorem rank_blockRows_eq_of_subset_span {ι : Type*} {r : ι → Type*} {c K : Type*}
    [Field K] [∀ i, Fintype (r i)] [Fintype c]
    (R_blk : ∀ i : ι, Matrix (r i) c K) (S : Set ι)
    (hspan : ∀ i : ι, ∃ j ∈ S, ∃ M : Matrix (r i) (r j) K, R_blk i = M * R_blk j) :
    (blockRows R_blk).rank = (blockRows (fun j : S ↦ R_blk j.1)).rank := by
  refine rank_eq_of_ker_mulVecLin_eq ?_
  rw [ker_blockRows_mulVecLin, ker_blockRows_mulVecLin]
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, Subtype.forall]
  refine ⟨fun hx j _ ↦ hx j, fun hx i ↦ ?_⟩
  obtain ⟨j, hjS, M, hM⟩ := hspan i
  rw [hM, ← mulVec_mulVec, hx j hjS, mulVec_zero]

/-- **Two-block reduction by block row deletion.** If every block `R_blk i` is a left multiple of
either `R_blk i₁` or `R_blk i₂`, then
`(blockRows R_blk).rank = (Matrix.fromRows (R_blk i₁) (R_blk i₂)).rank`. -/
theorem rank_blockRows_eq_rank_fromRows {ι : Type*} {r : ι → Type*} {c K : Type*}
    [Field K] [∀ i, Fintype (r i)] [Fintype c]
    (R_blk : ∀ i : ι, Matrix (r i) c K) (i₁ i₂ : ι)
    (hspan : ∀ i : ι,
      (∃ M₁ : Matrix (r i) (r i₁) K, R_blk i = M₁ * R_blk i₁) ∨
        (∃ M₂ : Matrix (r i) (r i₂) K, R_blk i = M₂ * R_blk i₂)) :
    (blockRows R_blk).rank = (Matrix.fromRows (R_blk i₁) (R_blk i₂)).rank := by
  refine rank_eq_of_ker_mulVecLin_eq ?_
  rw [ker_blockRows_mulVecLin]
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  have hfrom : (Matrix.fromRows (R_blk i₁) (R_blk i₂) *ᵥ x = 0) ↔
      (R_blk i₁ *ᵥ x = 0 ∧ R_blk i₂ *ᵥ x = 0) := by
    rw [fromRows_mulVec]
    refine ⟨fun h ↦ ⟨funext fun j ↦ congr_fun h (Sum.inl j),
      funext fun j ↦ congr_fun h (Sum.inr j)⟩,
      fun ⟨h₁, h₂⟩ ↦ by ext (j | j) <;> simp [h₁, h₂]⟩
  rw [hfrom]
  refine ⟨fun hx ↦ ⟨hx i₁, hx i₂⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
  rcases hspan i with ⟨M₁, hM₁⟩ | ⟨M₂, hM₂⟩
  · rw [hM₁, ← mulVec_mulVec, h₁, mulVec_zero]
  · rw [hM₂, ← mulVec_mulVec, h₂, mulVec_zero]

end BlockRowColumnOperations

/-! ### 4. Random weight matrices at initialization -/

section RandomWeightMatrices

/-- Scoped measurable space on `Matrix m n α` inherited from `m → n → α`. -/
scoped instance instMeasurableSpaceMatrix {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

/-- Scoped second-countable topology on `Matrix m n ℝ` inherited from `m → n → ℝ`. -/
scoped instance instSecondCountableTopologyMatrixReal {m n : Type*} [Countable m] [Countable n] :
    SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

/-- Scoped Borel space on `Matrix m n ℝ` inherited from `m → n → ℝ`. -/
scoped instance instBorelSpaceMatrixReal {m n : Type*} [Countable m] [Countable n] :
    BorelSpace (Matrix m n ℝ) :=
  inferInstanceAs (BorelSpace (m → n → ℝ))

/-- Under any finite product of atomless (`NullSingletonClass`) sigma-finite real measures, every
proper linear subspace `U < (m → ℝ)` has measure zero. -/
theorem measure_pi_submodule_eq_zero {m : Type*} [Fintype m]
    (p : m → Measure ℝ) [∀ i, SigmaFinite (p i)] [∀ i, NullSingletonClass (p i)]
    (U : Submodule ℝ (m → ℝ)) (hU : U ≠ ⊤) :
    Measure.pi p (U : Set (m → ℝ)) = 0 := by
  classical
  have hi₀ : ∃ i₀ : m, Pi.single i₀ (1 : ℝ) ∉ U := by
    by_contra! hall
    apply hU
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = ∑ i : m, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hx]
    exact U.sum_mem fun i _ ↦ U.smul_mem (x i) (hall i)
  obtain ⟨i₀, hi₀⟩ := hi₀
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : m ↦ ℝ) (· ≠ i₀)
  have hmp := (measurePreserving_piEquivPiSubtypeProd p (· ≠ i₀)).symm
  have hU_meas : MeasurableSet (U : Set (m → ℝ)) :=
    U.isClosed_of_finiteDimensional.measurableSet
  rw [← hmp.measure_preimage hU_meas.nullMeasurableSet]
  have hpre_meas : MeasurableSet (e.symm ⁻¹' (U : Set (m → ℝ))) :=
    hU_meas.preimage e.symm.measurable
  refine Measure.measure_prod_null_of_ae_null hpre_meas (Filter.Eventually.of_forall fun y ↦ ?_)
  let idx₀ : {i : m // ¬i ≠ i₀} := ⟨i₀, not_not.mpr rfl⟩
  have : NullSingletonClass (Measure.pi fun i : {i : m // ¬i ≠ i₀} ↦ p i.1) :=
    Measure.pi_nullSingletonClass idx₀
  refine Set.Subsingleton.measure_zero (fun z₁ hz₁ z₂ hz₂ ↦ ?_) _
  have hdiff : e.symm (y, z₁) - e.symm (y, z₂) =
      (z₁ idx₀ - z₂ idx₀) • Pi.single i₀ (1 : ℝ) := by
    ext i
    by_cases hi : i ≠ i₀
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
    · have hi' : i = i₀ := not_not.mp hi
      subst hi'
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, idx₀]
  have hmem : (z₁ idx₀ - z₂ idx₀) • Pi.single i₀ (1 : ℝ) ∈ U :=
    hdiff ▸ U.sub_mem hz₁ hz₂
  have hzeq : z₁ idx₀ = z₂ idx₀ := by
    by_contra hne
    have h1 : Pi.single i₀ (1 : ℝ) =
        (z₁ idx₀ - z₂ idx₀)⁻¹ • ((z₁ idx₀ - z₂ idx₀) • Pi.single i₀ (1 : ℝ)) := by
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
    exact hi₀ (h1 ▸ U.smul_mem (z₁ idx₀ - z₂ idx₀)⁻¹ hmem)
  ext ⟨i, hi⟩
  have hi' : ⟨i, hi⟩ = idx₀ := Subtype.ext (not_not.mp hi)
  rw [hi', hzeq]

/-- A measure `ν` on `n → ℝ` is *proper-subspace-null* if every proper linear subspace
`U : Submodule ℝ (n → ℝ)` (`U ≠ ⊤`) has `ν`-measure zero. -/
def IsSubspaceNull {n : Type*} (ν : Measure (n → ℝ)) : Prop :=
  ∀ U : Submodule ℝ (n → ℝ), U ≠ ⊤ → ν (U : Set (n → ℝ)) = 0

/-- Definitional unfolding of `IsSubspaceNull`. -/
theorem isSubspaceNull_def {n : Type*} (ν : Measure (n → ℝ)) :
    IsSubspaceNull ν ↔ ∀ U : Submodule ℝ (n → ℝ), U ≠ ⊤ → ν (U : Set (n → ℝ)) = 0 := by
  rfl

/-- Any product measure `Measure.pi p` of sigma-finite atomless real measures is
proper-subspace-null. -/
theorem isSubspaceNull_pi {n : Type*} [Fintype n]
    (p : n → Measure ℝ) [∀ j, SigmaFinite (p j)] [∀ j, NullSingletonClass (p j)] :
    IsSubspaceNull (Measure.pi p) :=
  measure_pi_submodule_eq_zero p

/-- The Lebesgue measure `volume` on `n → ℝ` is proper-subspace-null. -/
theorem isSubspaceNull_volume (n : Type*) [Fintype n] :
    IsSubspaceNull (volume : Measure (n → ℝ)) :=
  fun U hU ↦ Measure.addHaar_submodule volume U hU

/-- Product measure on `Matrix m n ℝ` (viewed as `m → n → ℝ`) with independent entry distributions
`p : m → n → Measure ℝ`. -/
noncomputable def matrixPiMeasure {m n : Type*} [Fintype m] [Fintype n]
    (p : m → n → Measure ℝ) : Measure (Matrix m n ℝ) :=
  Measure.pi fun i : m ↦ Measure.pi fun j : n ↦ p i j

/-- Definitional unfolding of `matrixPiMeasure`. -/
theorem matrixPiMeasure_def {m n : Type*} [Fintype m] [Fintype n]
    (p : m → n → Measure ℝ) :
    matrixPiMeasure p = Measure.pi fun i : m ↦ Measure.pi fun j : n ↦ p i j := by
  rfl

/-- `matrixPiMeasure p` is a probability measure whenever each entry measure `p i j` is a
probability measure. -/
instance instIsProbabilityMeasureMatrixPiMeasure {m n : Type*} [Fintype m] [Fintype n]
    (p : m → n → Measure ℝ) [∀ i j, IsProbabilityMeasure (p i j)] :
    IsProbabilityMeasure (matrixPiMeasure p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i : m ↦ Measure.pi fun j : n ↦ p i j))

private lemma comap_mulVecLin_ne_top_of_finrank_lt_rank {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {U : Submodule ℝ (m → ℝ)} (hlt : Module.finrank ℝ U < M.rank) :
    Submodule.comap M.mulVecLin U ≠ ⊤ := by
  have := Fintype.ofFinite m
  intro htop
  have hle : LinearMap.range M.mulVecLin ≤ U := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.comap M.mulVecLin U := by rw [htop]; trivial
    exact hx
  exact not_le_of_gt hlt (Submodule.finrank_mono hle)

private lemma isClosed_setOf_rank_le {m k : Type*} [Finite m] [Fintype k] (p : ℕ) :
    IsClosed {A : Matrix m k ℝ | A.rank ≤ p} := by
  simp only [Matrix.rank_le_iff_forall_det_submatrix_eq_zero, Set.ofPred_forall]
  exact isClosed_iInter fun r ↦ isClosed_iInter fun c ↦
    isClosed_eq (by fun_prop) continuous_const

private lemma measurableSet_setOf_rank_eq {m k : Type*} [Finite m] [Fintype k] (p : ℕ) :
    MeasurableSet {A : Matrix m k ℝ | A.rank = p} := by
  have h1 : {A : Matrix m k ℝ | A.rank = p} =
      {A : Matrix m k ℝ | A.rank ≤ p} ∩ {A : Matrix m k ℝ | p ≤ A.rank} := by
    ext A; simp [le_antisymm_iff]
  rw [h1]
  refine (isClosed_setOf_rank_le p).measurableSet.inter ?_
  rcases p with _ | p
  · simp
  · have h2 : {A : Matrix m k ℝ | p + 1 ≤ A.rank} = {A : Matrix m k ℝ | A.rank ≤ p}ᶜ := by
      ext A; simp
    rw [h2]
    exact (isClosed_setOf_rank_le p).measurableSet.compl

private lemma last_row_mem_span_castSucc_of_rank_le {M : ℕ} {k : Type*} [Fintype k]
    {A : Matrix (Fin (M + 1)) k ℝ}
    (hrank : A.rank ≤ (A.submatrix Fin.castSucc id).rank) :
    A (Fin.last M) ∈ Submodule.span ℝ (Set.range (A.submatrix Fin.castSucc id).row) := by
  let U₀ : Submodule ℝ (k → ℝ) := Submodule.span ℝ (Set.range (A.submatrix Fin.castSucc id).row)
  let U : Submodule ℝ (k → ℝ) := Submodule.span ℝ (Set.range A.row)
  have hsub : Set.range (A.submatrix Fin.castSucc id).row ⊆ Set.range A.row := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, rfl⟩
  have hU₀U : U₀ ≤ U := Submodule.span_mono hsub
  have hfin : Module.finrank ℝ U ≤ Module.finrank ℝ U₀ := by
    simpa only [U, U₀, ← Matrix.rank_eq_finrank_span_row] using hrank
  have heq : U₀ = U := Submodule.eq_of_le_of_finrank_le hU₀U hfin
  change A.row (Fin.last M) ∈ U₀
  rw [heq]
  exact Submodule.subset_span ⟨Fin.last M, rfl⟩

private lemma ae_rank_mul_fixed_fin_of_pi_subspaceNull {n k : Type*} [Fintype n] [Fintype k]
    (W : Matrix n k ℝ) :
    ∀ (M : ℕ) (ν : Fin M → Measure (n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, IsSubspaceNull (ν i)) →
      ∀ᵐ V ∂(Measure.pi ν), (Matrix.of V * W).rank = min M W.rank
  | 0, ν, _, _ => Filter.Eventually.of_forall fun V ↦ by
      have hle : (Matrix.of V * W).rank ≤ Fintype.card (Fin 0) :=
        (Matrix.of V * W).rank_le_card_height
      simp only [Fintype.card_fin, nonpos_iff_eq_zero] at hle
      exact hle.trans (by simp)
  | M + 1, ν, _, hnull => by
      let ν₀ : Fin M → Measure (n → ℝ) := fun i ↦ ν ((Fin.last M).succAbove i)
      have hih : ∀ᵐ V₀ ∂(Measure.pi ν₀), (Matrix.of V₀ * W).rank = min M W.rank :=
        ae_rank_mul_fixed_fin_of_pi_subspaceNull W M ν₀ (fun i ↦ hnull _)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ (n → ℝ)) (Fin.last M)
      have hmp := (measurePreserving_piFinSuccAbove ν (Fin.last M)).symm
      have htarget_meas : MeasurableSet
          {V : Fin (M + 1) → n → ℝ | (Matrix.of V * W).rank = min (M + 1) W.rank} :=
        (measurableSet_setOf_rank_eq (min (M + 1) W.rank)).preimage
          (Continuous.measurable (by fun_prop))
      have hmap : Measure.pi ν =
          Measure.map e.symm ((ν (Fin.last M)).prod (Measure.pi ν₀)) :=
        hmp.map_eq.symm
      rw [hmap, ae_map_iff hmp.measurable.aemeasurable htarget_meas]
      have hprod_meas : MeasurableSet
          {p : (n → ℝ) × (Fin M → n → ℝ) |
            (Matrix.of (e.symm p) * W).rank = min (M + 1) W.rank} :=
        htarget_meas.preimage e.symm.measurable
      rw [Measure.ae_prod_iff_ae_ae hprod_meas, Measure.ae_ae_comm hprod_meas]
      refine hih.mono fun V₀ hV₀ ↦ ?_
      have hcast : ∀ v : n → ℝ, (Matrix.of (e.symm (v, V₀))).submatrix Fin.castSucc id =
          Matrix.of V₀ := by
        intro v
        ext i j
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hlast : ∀ v : n → ℝ, (e.symm (v, V₀)) (Fin.last M) = v := by
        intro v
        exact congrArg Prod.fst (e.apply_symm_apply (v, V₀))
      by_cases hMW : W.rank ≤ M
      · refine Filter.Eventually.of_forall fun v ↦ ?_
        have hmin0 : min M W.rank = W.rank := min_eq_right hMW
        have hmin1 : min (M + 1) W.rank = W.rank := min_eq_right (by omega)
        rw [hmin0] at hV₀
        rw [hmin1]
        refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
        have hsub : ((Matrix.of (e.symm (v, V₀)) * W).submatrix Fin.castSucc id).rank ≤
            (Matrix.of (e.symm (v, V₀)) * W).rank :=
          Matrix.rank_submatrix_le _ (Fin.castSuccEmb) (Equiv.refl k).toEmbedding
        have hsub_eq : (Matrix.of (e.symm (v, V₀)) * W).submatrix Fin.castSucc id =
            Matrix.of V₀ * W := by
          rw [← hcast v]; rfl
        rwa [hsub_eq, hV₀] at hsub
      · push Not at hMW
        have hmin0 : min M W.rank = M := min_eq_left hMW.le
        have hmin1 : min (M + 1) W.rank = M + 1 := min_eq_left hMW
        rw [hmin0] at hV₀
        rw [hmin1]
        let U : Submodule ℝ (k → ℝ) := Submodule.span ℝ (Set.range (Matrix.of V₀ * W).row)
        have hU_dim : Module.finrank ℝ U < Wᵀ.rank := by
          rw [← Matrix.rank_eq_finrank_span_row, hV₀, Matrix.rank_transpose]
          exact hMW
        let S : Submodule ℝ (n → ℝ) := Submodule.comap Wᵀ.mulVecLin U
        have hS_ne : S ≠ ⊤ := comap_mulVecLin_ne_top_of_finrank_lt_rank Wᵀ hU_dim
        have hS_zero : ν (Fin.last M) (S : Set (n → ℝ)) = 0 :=
          hnull (Fin.last M) S hS_ne
        have hS_ae : ∀ᵐ v ∂(ν (Fin.last M)), v ∉ S :=
          compl_mem_ae_iff.mpr hS_zero
        refine hS_ae.mono fun v hv ↦ ?_
        have hle_top : (Matrix.of (e.symm (v, V₀)) * W).rank ≤ M + 1 := by
          simpa using (Matrix.of (e.symm (v, V₀)) * W).rank_le_card_height
        by_contra hne
        have hle_M : (Matrix.of (e.symm (v, V₀)) * W).rank ≤ M := by omega
        have hsub_eq : (Matrix.of (e.symm (v, V₀)) * W).submatrix Fin.castSucc id =
            Matrix.of V₀ * W := by
          rw [← hcast v]; rfl
        have hmem_U : (Matrix.of (e.symm (v, V₀)) * W) (Fin.last M) ∈ U := by
          have h1 := last_row_mem_span_castSucc_of_rank_le
            (A := Matrix.of (e.symm (v, V₀)) * W) (by rwa [hsub_eq, hV₀])
          rwa [hsub_eq] at h1
        have hlast_mul : (Matrix.of (e.symm (v, V₀)) * W) (Fin.last M) = Wᵀ.mulVecLin v := by
          ext j
          simp [Matrix.mul_apply, vecMul, dotProduct, hlast v, mul_comm]
        rw [hlast_mul] at hmem_U
        exact hv hmem_U

/-- **Almost-sure rank of a random matrix multiplying any fixed matrix.** If the rows of
`V : Matrix m n ℝ` are independent with proper-subspace-null distributions
`ν : m → Measure (n → ℝ)`, then for any fixed matrix `W : Matrix n k ℝ`,
`∀ᵐ V ∂(Measure.pi ν), (Matrix.of V * W).rank = min (Fintype.card m) W.rank`. -/
theorem ae_rank_mul_fixed_of_pi_subspaceNull {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k]
    (ν : m → Measure (n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (hnull : ∀ i, IsSubspaceNull (ν i))
    (W : Matrix n k ℝ) :
    ∀ᵐ V ∂(Measure.pi ν), (Matrix.of V * W).rank = min (Fintype.card m) W.rank := by
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  have hmp := measurePreserving_piCongrLeft ν e
  have hfin := ae_rank_mul_fixed_fin_of_pi_subspaceNull W (Fintype.card m)
    (fun i ↦ ν (e i)) (fun i ↦ hnull (e i))
  have hmeas : MeasurableSet
      {V : m → n → ℝ | (Matrix.of V * W).rank = min (Fintype.card m) W.rank} :=
    (measurableSet_setOf_rank_eq (min (Fintype.card m) W.rank)).preimage
      (Continuous.measurable (by fun_prop))
  have hmap : Measure.pi ν =
      Measure.map (MeasurableEquiv.piCongrLeft (fun _ : m ↦ (n → ℝ)) e)
        (Measure.pi fun i' ↦ ν (e i')) :=
    hmp.map_eq.symm
  rw [hmap, ae_map_iff hmp.measurable.aemeasurable hmeas]
  refine hfin.mono fun V₀ hV₀ ↦ ?_
  have hr : (Matrix.of (MeasurableEquiv.piCongrLeft (fun _ : m ↦ (n → ℝ)) e V₀) * W).rank =
      (Matrix.of V₀ * W).rank := by
    have hsub :
        (Matrix.of (MeasurableEquiv.piCongrLeft (fun _ : m ↦ (n → ℝ)) e V₀) * W).submatrix e id =
          Matrix.of V₀ * W := by
      ext i j
      simp [Matrix.mul_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [← hsub]
    exact (Matrix.rank_submatrix
      (Matrix.of (MeasurableEquiv.piCongrLeft (fun _ : m ↦ (n → ℝ)) e V₀) * W)
      e (Equiv.refl k)).symm
  exact hr.trans hV₀

/-- **Almost-sure full rank of a random weight matrix (canonical product space).** Under
`matrixPiMeasure p` with atomless probability entry measures `p : m → n → Measure ℝ`, a random
matrix `W : Matrix m n ℝ` almost surely has maximal rank `min (Fintype.card m) (Fintype.card n)`. -/
theorem ae_rank_eq_min_matrixPiMeasure {m n : Type*} [Fintype m] [Fintype n]
    (p : m → n → Measure ℝ) [∀ i j, IsProbabilityMeasure (p i j)]
    [∀ i j, NullSingletonClass (p i j)] :
    ∀ᵐ W : Matrix m n ℝ ∂(matrixPiMeasure p),
      W.rank = min (Fintype.card m) (Fintype.card n) := by
  classical
  have h := ae_rank_mul_fixed_of_pi_subspaceNull (fun i ↦ Measure.pi (p i))
    (fun i ↦ isSubspaceNull_pi (p i)) (1 : Matrix n n ℝ)
  change ∀ᵐ W : m → n → ℝ ∂(Measure.pi fun i : m ↦ Measure.pi fun j : n ↦ p i j),
    (Matrix.of W).rank = min (Fintype.card m) (Fintype.card n)
  simpa only [Matrix.mul_one, Matrix.rank_one] using h

/-- **Almost-sure full rank of a random weight matrix.** If `W : Ω → Matrix m n ℝ` is a random
matrix on `(Ω, μ)` with independent atomless entry distributions `p : m → n → Measure ℝ`
(`μ.map W = matrixPiMeasure p`), then almost surely
`(W ω).rank = min (Fintype.card m) (Fintype.card n)`. -/
theorem ae_rank_eq_min_of_indep_noAtoms {Ω m n : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype m] [Fintype n]
    {W : Ω → Matrix m n ℝ} (hW_meas : AEMeasurable W μ)
    (p : m → n → Measure ℝ) [∀ i j, IsProbabilityMeasure (p i j)]
    [∀ i j, NullSingletonClass (p i j)]
    (hlaw : μ.map W = matrixPiMeasure p) :
    ∀ᵐ ω ∂μ, (W ω).rank = min (Fintype.card m) (Fintype.card n) := by
  have hmeas : MeasurableSet
      {A : Matrix m n ℝ | A.rank = min (Fintype.card m) (Fintype.card n)} :=
    measurableSet_setOf_rank_eq _
  have hae := ae_rank_eq_min_matrixPiMeasure p
  rw [← hlaw, ae_map_iff hW_meas hmeas] at hae
  exact hae

/-- **Almost-sure rank of the product of two independent random matrices (canonical product
space).** Under `(matrixPiMeasure pV).prod (matrixPiMeasure pW)` with atomless probability entry
measures, `(V * W).rank = min |m| (min |n| |k|)` almost surely. -/
theorem ae_rank_mul_eq_min_matrixPiMeasure {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (pV : m → n → Measure ℝ) (pW : n → k → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (pV i j)] [∀ i j, NullSingletonClass (pV i j)]
    [∀ j l, IsProbabilityMeasure (pW j l)] [∀ j l, NullSingletonClass (pW j l)] :
    ∀ᵐ VW : Matrix m n ℝ × Matrix n k ℝ ∂((matrixPiMeasure pV).prod (matrixPiMeasure pW)),
      (VW.1 * VW.2).rank = min (Fintype.card m) (min (Fintype.card n) (Fintype.card k)) := by
  have hprod_meas : MeasurableSet
      {VW : Matrix m n ℝ × Matrix n k ℝ |
        (VW.1 * VW.2).rank = min (Fintype.card m) (min (Fintype.card n) (Fintype.card k))} :=
    (measurableSet_setOf_rank_eq _).preimage (Continuous.measurable (by fun_prop))
  rw [Measure.ae_prod_iff_ae_ae hprod_meas, Measure.ae_ae_comm hprod_meas]
  refine (ae_rank_eq_min_matrixPiMeasure pW).mono fun W hW ↦ ?_
  rw [← hW]
  exact ae_rank_mul_fixed_of_pi_subspaceNull (fun i ↦ Measure.pi (pV i))
    (fun i ↦ isSubspaceNull_pi (pV i)) W

/-- **Almost-sure rank of the product of two independent random matrices.** If
`V : Ω → Matrix m n ℝ` and `W : Ω → Matrix n k ℝ` are independent random matrices with atomless
entry distributions `pV` and `pW`
(`μ.map (fun ω ↦ (V ω, W ω)) = (matrixPiMeasure pV).prod (matrixPiMeasure pW)`), then almost surely
`(V ω * W ω).rank = min (Fintype.card m) (min (Fintype.card n) (Fintype.card k))`. -/
theorem ae_rank_mul_eq_min_of_indep_noAtoms {Ω m n k : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype m] [Fintype n] [Fintype k]
    {V : Ω → Matrix m n ℝ} {W : Ω → Matrix n k ℝ}
    (hVW_meas : AEMeasurable (fun ω ↦ (V ω, W ω)) μ)
    (pV : m → n → Measure ℝ) (pW : n → k → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (pV i j)] [∀ i j, NullSingletonClass (pV i j)]
    [∀ j l, IsProbabilityMeasure (pW j l)] [∀ j l, NullSingletonClass (pW j l)]
    (hlaw : μ.map (fun ω ↦ (V ω, W ω)) = (matrixPiMeasure pV).prod (matrixPiMeasure pW)) :
    ∀ᵐ ω ∂μ, (V ω * W ω).rank =
      min (Fintype.card m) (min (Fintype.card n) (Fintype.card k)) := by
  have hprod_meas : MeasurableSet
      {VW : Matrix m n ℝ × Matrix n k ℝ |
        (VW.1 * VW.2).rank = min (Fintype.card m) (min (Fintype.card n) (Fintype.card k))} :=
    (measurableSet_setOf_rank_eq _).preimage (Continuous.measurable (by fun_prop))
  have hae := ae_rank_mul_eq_min_matrixPiMeasure pV pW
  rw [← hlaw, ae_map_iff hVW_meas hprod_meas] at hae
  exact hae

/-- Ordered product chain `W 0 * W 1 * ⋯ * W (L - 1)` of `L` weight matrices with layer index types
`d : Fin (L + 1) → Type*`. -/
def matrixChainProd :
    ∀ {L : ℕ} {d : Fin (L + 1) → Type*} [∀ l, Fintype (d l)] [∀ l, DecidableEq (d l)],
      (∀ l : Fin L, Matrix (d l.castSucc) (d l.succ) ℝ) → Matrix (d 0) (d (Fin.last L)) ℝ
  | 0, d, _, _, _ => (1 : Matrix (d 0) (d 0) ℝ)
  | L + 1, d, _, _, W =>
      W 0 * matrixChainProd (L := L) (d := fun i : Fin (L + 1) ↦ d i.succ)
        (fun l : Fin L ↦ W l.succ)

/-- Minimum layer width `min (|d 0|, |d 1|, ..., |d L|)` across all `L + 1` dimensions of an
`L`-matrix product chain, including the final column dimension `|d L|`. -/
def minChainDim : ∀ (L : ℕ) (d : Fin (L + 1) → Type*) [∀ l, Fintype (d l)], ℕ
  | 0, d, _ => Fintype.card (d 0)
  | L + 1, d, _ => min (Fintype.card (d 0)) (minChainDim L (fun i : Fin (L + 1) ↦ d i.succ))

/-- For a single matrix (`L = 1`),
`minChainDim 1 d = min (Fintype.card (d 0)) (Fintype.card (d 1))`. -/
@[simp, grind =]
theorem minChainDim_one (d : Fin 2 → Type*) [∀ l, Fintype (d l)] :
    minChainDim 1 d = min (Fintype.card (d 0)) (Fintype.card (d 1)) := by
  rfl

/-- For a single matrix (`L = 1`), `matrixChainProd W = W 0`. -/
@[simp, grind =]
theorem matrixChainProd_one {d : Fin 2 → Type*} [∀ l, Fintype (d l)] [∀ l, DecidableEq (d l)]
    (W : ∀ l : Fin 1, Matrix (d l.castSucc) (d l.succ) ℝ) :
    matrixChainProd W = W 0 := by
  change W 0 * (1 : Matrix (d ((0 : Fin 1).succ)) (d ((0 : Fin 1).succ)) ℝ) = W 0
  exact Matrix.mul_one (W 0)

private lemma continuous_matrixChainProd :
    ∀ (L : ℕ) (d : Fin (L + 1) → Type*) [∀ l, Fintype (d l)] [∀ l, DecidableEq (d l)],
      Continuous (matrixChainProd (L := L) (d := d))
  | 0, _, _, _ => continuous_const
  | L + 1, d, _, _ => by
      have hih := continuous_matrixChainProd L (fun i : Fin (L + 1) ↦ d i.succ)
      exact (continuous_apply (0 : Fin (L + 1))).matrix_mul
        (hih.comp (continuous_pi fun l : Fin L ↦ continuous_apply l.succ))

/-- **Almost-sure rank of an arbitrary product chain of independent random weight matrices.** For
any `L : ℕ`, layer types `d : Fin (L + 1) → Type*`, and independent atomless entry distributions
`p`, the product chain `matrixChainProd W` almost surely has rank
`minChainDim L d = min_{0 ≤ l ≤ L} |d l|` (including the final column dimension `|d L|`). -/
theorem ae_rank_chain_eq_min :
    ∀ (L : ℕ) (d : Fin (L + 1) → Type*) [∀ l, Fintype (d l)] [∀ l, DecidableEq (d l)]
      (p : ∀ l : Fin L, d l.castSucc → d l.succ → Measure ℝ)
      [∀ l i j, IsProbabilityMeasure (p l i j)]
      [∀ l i j, NullSingletonClass (p l i j)],
      ∀ᵐ W ∂(Measure.pi fun l : Fin L ↦ matrixPiMeasure (p l)),
        (matrixChainProd W).rank = minChainDim L d
  | 0, d, _, _, _, _, _ => Filter.Eventually.of_forall fun _ ↦ by
      simp [matrixChainProd, minChainDim]
  | L + 1, d, _, _, p, _, _ => by
      let d' : Fin (L + 1) → Type _ := fun i ↦ d i.succ
      have hih : ∀ᵐ Wtail ∂(Measure.pi fun l : Fin L ↦ matrixPiMeasure (p (Fin.succAbove 0 l))),
          (matrixChainProd (L := L) (d := d') Wtail).rank = minChainDim L d' :=
        ae_rank_chain_eq_min L d' (fun l ↦ p l.succ)
      let e := MeasurableEquiv.piFinSuccAbove
        (fun l : Fin (L + 1) ↦ Matrix (d l.castSucc) (d l.succ) ℝ) 0
      have hmp := (measurePreserving_piFinSuccAbove
        (fun l : Fin (L + 1) ↦ matrixPiMeasure (p l)) 0).symm
      have htarget_meas : MeasurableSet
          {W : ∀ l : Fin (L + 1), Matrix (d l.castSucc) (d l.succ) ℝ |
            (matrixChainProd W).rank = minChainDim (L + 1) d} :=
        (measurableSet_setOf_rank_eq _).preimage
          (continuous_matrixChainProd (L + 1) d).measurable
      have hmap : (Measure.pi fun l : Fin (L + 1) ↦ matrixPiMeasure (p l)) =
          Measure.map e.symm
            ((matrixPiMeasure (p 0)).prod
              (Measure.pi fun j : Fin L ↦ matrixPiMeasure (p (Fin.succAbove 0 j)))) :=
        hmp.map_eq.symm
      rw [hmap, ae_map_iff hmp.measurable.aemeasurable htarget_meas]
      have hprod_meas : MeasurableSet
          {pair : Matrix (d (0 : Fin (L + 1)).castSucc) (d (0 : Fin (L + 1)).succ) ℝ ×
              (∀ j : Fin L,
                Matrix (d (Fin.succAbove 0 j).castSucc) (d (Fin.succAbove 0 j).succ) ℝ) |
            (matrixChainProd (e.symm pair)).rank = minChainDim (L + 1) d} :=
        htarget_meas.preimage e.symm.measurable
      change ∀ᵐ pair ∂((matrixPiMeasure (p 0)).prod
          (Measure.pi fun j : Fin L ↦ matrixPiMeasure (p (Fin.succAbove 0 j)))),
        (matrixChainProd (e.symm pair)).rank = minChainDim (L + 1) d
      rw [Measure.ae_prod_iff_ae_ae hprod_meas, Measure.ae_ae_comm hprod_meas]
      refine hih.mono fun Wtail hWtail ↦ ?_
      have hsymm : ∀ W₀ : Matrix (d (0 : Fin (L + 1)).castSucc) (d (0 : Fin (L + 1)).succ) ℝ,
          matrixChainProd (e.symm (W₀, Wtail)) =
            W₀ * matrixChainProd (L := L) (d := d') Wtail := by
        intro W₀
        have h0 : e.symm (W₀, Wtail) 0 = W₀ :=
          congrArg Prod.fst (e.apply_symm_apply (W₀, Wtail))
        have hsucc : (fun l : Fin L ↦ e.symm (W₀, Wtail) l.succ) = Wtail :=
          congrArg Prod.snd (e.apply_symm_apply (W₀, Wtail))
        change e.symm (W₀, Wtail) 0 *
          matrixChainProd (L := L) (d := d') (fun l : Fin L ↦ e.symm (W₀, Wtail) l.succ) =
          W₀ * matrixChainProd (L := L) (d := d') Wtail
        rw [h0, hsucc]
      have hae₀ := ae_rank_mul_fixed_of_pi_subspaceNull (fun i ↦ Measure.pi (p 0 i))
        (fun i ↦ isSubspaceNull_pi (p 0 i)) (matrixChainProd (L := L) (d := d') Wtail)
      refine hae₀.mono fun W₀ hW₀ ↦ ?_
      rw [hsymm W₀]
      exact hW₀.trans (by rw [hWtail]; rfl)

/-- **Sharpness of including the final column dimension $m_{n+1}$ in the random matrix chain rank
minimum.** For $n = 1$, $m_1 = 2$ (`Fin 2`), and $m_2 = 1$ (`Fin 1`), every $2 \times 1$ matrix
$W^1 : \mathrm{Matrix}\ (\mathrm{Fin}\ 2)\ (\mathrm{Fin}\ 1)\ \mathbb{R}$ has
$\mathrm{rank}(W^1) \le 1 < 2 = \min(m_1)$, and under any atomless i.i.d. entry distribution $p$ on
$\mathbb{R}$, almost surely $\mathrm{rank}(W^1) = 1 = \min(m_1, m_2) \ne \min(m_1) = 2$. -/
theorem exists_counterexample_corollary_22_omitted_last_dim
    (p : Measure ℝ) [IsProbabilityMeasure p] [NullSingletonClass p] :
    (∀ W : Matrix (Fin 2) (Fin 1) ℝ, W.rank ≠ Fintype.card (Fin 2)) ∧
      (∀ᵐ W : Matrix (Fin 2) (Fin 1) ℝ ∂(matrixPiMeasure (fun (_ : Fin 2) (_ : Fin 1) ↦ p)),
        W.rank = min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)) ∧
          W.rank ≠ Fintype.card (Fin 2)) := by
  have hd0 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hd1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hall : ∀ W : Matrix (Fin 2) (Fin 1) ℝ, W.rank ≠ Fintype.card (Fin 2) := by
    intro W
    have hle : W.rank ≤ Fintype.card (Fin 1) := W.rank_le_card_width
    omega
  refine ⟨hall, ?_⟩
  refine (ae_rank_eq_min_matrixPiMeasure (fun (_ : Fin 2) (_ : Fin 1) ↦ p)).mono fun W hW ↦
    ⟨hW, hall W⟩

end RandomWeightMatrices

end Papers.arxiv_2106_16225
