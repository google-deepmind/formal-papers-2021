module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wang, Chen Gong, Nuo Huang, Zhengyuan
   Xu, "Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS
   Environment", arXiv:2111.02921 (v5), https://arxiv.org/abs/2111.02921. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02921.OamChannel
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed

/-!
# Multi-Dimensional Constellation Design, Quadratic Reformulation, and MED Invariance

This module formalizes the multi-dimensional constellation optimization problem, real stacked
quadratic reformulation, successive convex approximation (SCA) minorizer, minimum Euclidean
distance (MED), normalized MED difference, and proportional link gain scaling invariance from
Sections IV-A, IV-B, and IV-C of
Yuan Wang, Chen Gong, Nuo Huang, and Zhengyuan Xu,
*Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment*
(`arXiv:2111.02921v5`).

## Main declarations

- `Papers.arxiv_2111_02921.Constellation`: $M$-point constellation in $\mathbb{C}^U$.
- `Papers.arxiv_2111_02921.stackConstellation`: real $2MU$-dimensional stacked vector
  $\mathbf{x_p} = [\mathrm{Re}(\mathbf{x}_1)^T, \mathrm{Im}(\mathbf{x}_1)^T, \dots]^T$.
- `Papers.arxiv_2111_02921.realGramVD` and `Papers.arxiv_2111_02921.blockE`: real block
  matrices $\mathbf{V}_D$ (`\eqref{equ.V_D}`) and $\mathbf{E}_{mn}$ (`\eqref{equ.E_ij}`).
- `Papers.arxiv_2111_02921.quadForm_blockE_eq_normSq`: exact identity
  $\mathbf{x_p}^T \mathbf{E}_{mn} \mathbf{x_p} = \|\mathbf{H}(\mathbf{x}_m - \mathbf{x}_n)\|_2^2$
  for diagonal channel matrices $\mathbf{H}$.
- `Papers.arxiv_2111_02921.sca_linearization_sound`: soundness of the first-order SCA
  constraint (`\eqref{equ.convexC}`) via positive semidefiniteness of $\mathbf{E}_{mn}$.
- `Papers.arxiv_2111_02921.med` and `Papers.arxiv_2111_02921.IsMedPair`: minimum Euclidean
  distance $d_{\min}(\mathbf{H}, \mathcal{C})$ and achieving constellation pairs.
- `Papers.arxiv_2111_02921.totalPowerBall`, `Papers.arxiv_2111_02921.perChannelPowerSet`,
  and `Papers.arxiv_2111_02921.IsOptimalConstellation`: constellation feasibility and
  MED optimality (`\eqref{equ.HighdimCons_original}`).
- `Papers.arxiv_2111_02921.normMedDiff`: normalized MED difference
  $\Delta\bar{d}_{\min}$ (`\eqref{equ.MED_distortion}`).
- `Papers.arxiv_2111_02921.oamChannelMatrix`, `Papers.arxiv_2111_02921.linkGainMatrix`,
  `Papers.arxiv_2111_02921.linkGainMatrix_proportional_of_uniform_ratios`,
  `Papers.arxiv_2111_02921.linkGainMatrix_proportional_zeroMode_of_same_beta`, and
  `Papers.arxiv_2111_02921.isOptimalConstellation_of_gram_proportional`: invariance of
  optimal constellations under proportional link gain matrices (`\eqref{equ.aij1_aij2}`–
  `Section IV-C`, lines 119–126).

## Source correspondence

- `chapters/Sec4_Constellation.tex`: Section IV-A (`\eqref{equ.E_ij}`–`\eqref{equ.convexC}`,
  lines 6–60), Section IV-B (`\eqref{equ.MED_distortion}`, lines 91–98), and Section IV-C
  (lines 119–126 and line 159).

## Formalization Notes

- None in Sections IV-A and IV-B; the real block matrix $\mathbf{V}_D$ in `\eqref{equ.V_D}`
  uses the standing assumption (`chapters/Sec4_Constellation.tex`, line 8) that $\mathbf{H}$ is
  diagonal so that $\mathbf{H}^H \mathbf{H}$ is real.
-/

@[expose] public section

namespace Papers.arxiv_2111_02921

open scoped Matrix

/-! ### Constellation Space and Stacked Real Vector (Section IV-A) -/

/-- A multi-dimensional constellation $\mathcal{C} = \{\mathbf{x}_1, \dots, \mathbf{x}_M\}$ of
$M$ complex symbol vectors in $\mathbb{C}^U$. -/
abbrev Constellation (U M : ℕ) : Type :=
  Fin M → EuclideanSpace ℂ (Fin U)

/-- Index equivalence separating symbol index `m : Fin M`, real/imaginary block `b : Fin 2`
(`0` for real part, `1` for imaginary part), and sub-channel `u : Fin U`. -/
def stackIndexEquiv (U M : ℕ) : Fin M × (Fin 2 × Fin U) ≃ Fin (M * (2 * U)) :=
  (Equiv.prodCongrRight (fun _ ↦ finProdFinEquiv)).trans finProdFinEquiv

/-- Stacked real $2MU$-dimensional vector
$\mathbf{x_p} = [\mathrm{Re}\{\mathbf{x}_1\}^T, \mathrm{Im}\{\mathbf{x}_1\}^T,
\dots, \mathrm{Re}\{\mathbf{x}_M\}^T, \mathrm{Im}\{\mathbf{x}_M\}^T]^T$
(`chapters/Sec4_Constellation.tex`, line 16). -/
noncomputable def stackConstellation {U M : ℕ} (C : Constellation U M) :
    EuclideanSpace ℝ (Fin (M * (2 * U))) :=
  (EuclideanSpace.equiv (Fin (M * (2 * U))) ℝ).symm fun k ↦
    let p := (stackIndexEquiv U M).symm k
    if p.2.1 = 0 then (C p.1 p.2.2).re else (C p.1 p.2.2).im

lemma stackConstellation_apply {U M : ℕ} (C : Constellation U M)
    (m : Fin M) (b : Fin 2) (u : Fin U) :
    stackConstellation C (stackIndexEquiv U M (m, (b, u))) =
      if b = 0 then (C m u).re else (C m u).im := by
  simp [stackConstellation]

/-- Squared Euclidean norm of the stacked vector $\mathbf{x_p}$ equals the sum of squared
Euclidean norms of all symbol vectors $\mathbf{x}_m \in \mathcal{C}$. -/
theorem stackConstellation_norm_sq {U M : ℕ} (C : Constellation U M) :
    ‖stackConstellation C‖ ^ 2 = ∑ m : Fin M, ‖C m‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp (stackIndexEquiv U M)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq]
  simp only [stackConstellation_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
    Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Average symbol transmit power $\frac{1}{M} \|\mathbf{x_p}\|_2^2$
(`\eqref{equ.HighdimCons_original}`, line 50). -/
noncomputable def avgConstellationPower {U M : ℕ} (C : Constellation U M) : ℝ :=
  (1 / (M : ℝ)) * ‖stackConstellation C‖ ^ 2

theorem avgConstellationPower_def {U M : ℕ} (C : Constellation U M) :
    avgConstellationPower C = (1 / (M : ℝ)) * ‖stackConstellation C‖ ^ 2 := rfl

lemma avgConstellationPower_nonneg {U M : ℕ} (C : Constellation U M) :
    0 ≤ avgConstellationPower C := by
  rw [avgConstellationPower_def]
  positivity

/-! ### Block Quadratic Form $\mathbf{V}_D$ and $\mathbf{E}_{mn}$ (Section IV-A) -/

/-- Real $2U \times 2U$ block-diagonal Gram matrix
$\mathbf{V}_D = \mathrm{diag}(\mathrm{Re}(\mathbf{H}^H\mathbf{H}),
\mathrm{Re}(\mathbf{H}^H\mathbf{H}))$ from Equation `\eqref{equ.V_D}`. For a diagonal
channel matrix $\mathbf{H}$, $\mathbf{H}^H \mathbf{H}$ is already real. -/
noncomputable def realGramVD {U : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) :
    Matrix (Fin 2 × Fin U) (Fin 2 × Fin U) ℝ :=
  fun p q ↦ if p.1 = q.1 then ((Hᴴ * H) p.2 q.2).re else 0

/-- $2MU \times 2MU$ block selection matrix $\mathbf{E}_{mn}$ from Equation `\eqref{equ.E_ij}`,
having $\mathbf{V}_D$ in blocks $(m, m)$ and $(n, n)$, $-\mathbf{V}_D$ in blocks $(m, n)$ and
$(n, m)$ (for $m \neq n$), and $0$ elsewhere. -/
noncomputable def blockE {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (m n : Fin M) :
    Matrix (Fin (M * (2 * U))) (Fin (M * (2 * U))) ℝ :=
  fun idx₁ idx₂ ↦
    let p := (stackIndexEquiv U M).symm idx₁
    let q := (stackIndexEquiv U M).symm idx₂
    let w : ℝ :=
      (if p.1 = m then 1 else 0) * (if q.1 = m then 1 else 0) +
      (if p.1 = n then 1 else 0) * (if q.1 = n then 1 else 0) -
      (if p.1 = m then 1 else 0) * (if q.1 = n then 1 else 0) -
      (if p.1 = n then 1 else 0) * (if q.1 = m then 1 else 0)
    w * realGramVD H p.2 q.2

lemma blockE_apply {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (m n : Fin M)
    (i j : Fin M) (p q : Fin 2 × Fin U) :
    blockE H m n (stackIndexEquiv U M (i, p)) (stackIndexEquiv U M (j, q)) =
      ((if i = m then 1 else 0) * (if j = m then 1 else 0) +
        (if i = n then 1 else 0) * (if j = n then 1 else 0) -
        (if i = m then 1 else 0) * (if j = n then 1 else 0) -
        (if i = n then 1 else 0) * (if j = m then 1 else 0)) * realGramVD H p q := by
  simp [blockE]

lemma realGramVD_isSymm {U : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) :
    (realGramVD H).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, realGramVD]
  split_ifs with h1 h2 h3
  · have hHerm : (Hᴴ * H).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self H
    have hentry := congrArg Complex.re (Matrix.IsHermitian.apply hHerm p.2 q.2)
    simpa [Complex.star_def] using hentry
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · rfl

lemma blockE_isSymm {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (m n : Fin M) :
    (blockE H m n).IsSymm := by
  ext idx₁ idx₂
  obtain ⟨⟨i, p⟩, rfl⟩ := (stackIndexEquiv U M).surjective idx₁
  obtain ⟨⟨j, q⟩, rfl⟩ := (stackIndexEquiv U M).surjective idx₂
  simp only [Matrix.transpose_apply, blockE_apply]
  have hVD : realGramVD H q p = realGramVD H p q :=
    congrFun (congrFun (realGramVD_isSymm H) p) q
  rw [hVD]
  ring

/-- Exact quadratic form identity $\mathbf{x_p}^T \mathbf{E}_{mn} \mathbf{x_p} =
\|\mathbf{H}(\mathbf{x}_m - \mathbf{x}_n)\|_2^2$ (`chapters/Sec4_Constellation.tex`, line 18)
for diagonal channel matrices $\mathbf{H}$. -/
theorem quadForm_blockE_eq_normSq {U M : ℕ} {H : Matrix (Fin U) (Fin U) ℂ}
    (hH : H.IsDiag) (C : Constellation U M) (m n : Fin M) :
    (stackConstellation C).ofLp ⬝ᵥ (blockE H m n *ᵥ (stackConstellation C).ofLp) =
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C m - C n).ofLp)‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec]
  rw [← Equiv.sum_comp (stackIndexEquiv U M)]
  rw [Fintype.sum_prod_type]
  have hweight : ∀ i j : Fin M,
      ((if i = m then (1 : ℝ) else 0) * (if j = m then 1 else 0) +
        (if i = n then 1 else 0) * (if j = n then 1 else 0) -
        (if i = m then 1 else 0) * (if j = n then 1 else 0) -
        (if i = n then 1 else 0) * (if j = m then 1 else 0)) =
      ((if i = m then 1 else 0) - (if i = n then 1 else 0)) *
        ((if j = m then 1 else 0) - (if j = n then 1 else 0)) := by
    intro i j; ring
  have hinner :
      (∑ i : Fin M, ∑ p : Fin 2 × Fin U,
        (if p.1 = 0 then (C i p.2).re else (C i p.2).im) *
          ∑ j : Fin M, ∑ q : Fin 2 × Fin U,
            ((if i = m then 1 else 0) * (if j = m then 1 else 0) +
              (if i = n then 1 else 0) * (if j = n then 1 else 0) -
              (if i = m then 1 else 0) * (if j = n then 1 else 0) -
              (if i = n then 1 else 0) * (if j = m then 1 else 0)) *
              realGramVD H p q * (if q.1 = 0 then (C j q.2).re else (C j q.2).im)) =
      ∑ p : Fin 2 × Fin U, ∑ q : Fin 2 × Fin U,
        (if p.1 = 0 then (C m p.2 - C n p.2).re else (C m p.2 - C n p.2).im) *
          realGramVD H p q *
          (if q.1 = 0 then (C m q.2 - C n q.2).re else (C m q.2 - C n q.2).im) := by
    have hsum_i : ∀ p : Fin 2 × Fin U,
        (∑ i : Fin M, ((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
          (if p.1 = 0 then (C i p.2).re else (C i p.2).im)) =
        (if p.1 = 0 then (C m p.2 - C n p.2).re else (C m p.2 - C n p.2).im) := by
      intro p
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs <;> simp
    have hexpand :
        (∑ i : Fin M, ∑ p : Fin 2 × Fin U,
          (if p.1 = 0 then (C i p.2).re else (C i p.2).im) *
            ∑ j : Fin M, ∑ q : Fin 2 × Fin U,
              ((if i = m then 1 else 0) * (if j = m then 1 else 0) +
                (if i = n then 1 else 0) * (if j = n then 1 else 0) -
                (if i = m then 1 else 0) * (if j = n then 1 else 0) -
                (if i = n then 1 else 0) * (if j = m then 1 else 0)) *
                realGramVD H p q * (if q.1 = 0 then (C j q.2).re else (C j q.2).im)) =
        ∑ p : Fin 2 × Fin U, ∑ q : Fin 2 × Fin U,
          (∑ i : Fin M, ((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
            (if p.1 = 0 then (C i p.2).re else (C i p.2).im)) *
          realGramVD H p q *
          (∑ j : Fin M, ((if j = m then (1 : ℝ) else 0) - (if j = n then 1 else 0)) *
            (if q.1 = 0 then (C j q.2).re else (C j q.2).im)) := by
      simp_rw [hweight]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℝ) rfl fun p _ ↦ ?_
      have hcomm1 : ∀ i : Fin M,
          (∑ j : Fin M, ∑ q : Fin 2 × Fin U,
            (if p.1 = 0 then (C i p.2).re else (C i p.2).im) *
              (((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
                ((if j = m then 1 else 0) - (if j = n then 1 else 0)) *
                realGramVD H p q * (if q.1 = 0 then (C j q.2).re else (C j q.2).im))) =
          ∑ q : Fin 2 × Fin U, ∑ j : Fin M,
            (if p.1 = 0 then (C i p.2).re else (C i p.2).im) *
              (((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
                ((if j = m then 1 else 0) - (if j = n then 1 else 0)) *
                realGramVD H p q * (if q.1 = 0 then (C j q.2).re else (C j q.2).im)) := by
        intro i; rw [Finset.sum_comm]
      simp_rw [hcomm1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℝ) rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      ring
    rw [hexpand]
    simp_rw [hsum_i]
  have hrew :
      (∑ x : Fin M, ∑ y : Fin 2 × Fin U,
        stackConstellation C (stackIndexEquiv U M (x, y)) *
          ∑ z : Fin (M * (2 * U)),
            blockE H m n (stackIndexEquiv U M (x, y)) z * stackConstellation C z) =
      ∑ i : Fin M, ∑ p : Fin 2 × Fin U,
        (if p.1 = 0 then (C i p.2).re else (C i p.2).im) *
          ∑ j : Fin M, ∑ q : Fin 2 × Fin U,
            ((if i = m then 1 else 0) * (if j = m then 1 else 0) +
              (if i = n then 1 else 0) * (if j = n then 1 else 0) -
              (if i = m then 1 else 0) * (if j = n then 1 else 0) -
              (if i = n then 1 else 0) * (if j = m then 1 else 0)) *
              realGramVD H p q * (if q.1 = 0 then (C j q.2).re else (C j q.2).im) := by
    refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun p ↦ ?_
    rw [stackConstellation_apply]
    congr 1
    rw [← Equiv.sum_comp (stackIndexEquiv U M), Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun j ↦ Fintype.sum_congr _ _ fun q ↦ ?_
    rw [blockE_apply, stackConstellation_apply]
  rw [hrew, hinner]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, realGramVD]
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  have hgram : ∀ u v : Fin U,
      ((Hᴴ * H) u v).re = if u = v then Complex.normSq (H u u) else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [Fintype.sum_eq_single u]
      · rw [Complex.normSq_apply]; ring
      · intro k hku
        rw [hH hku]
        simp
    · simp only [huv, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [Fintype.sum_eq_zero]
      intro k
      by_cases hku : k = u
      · subst hku
        rw [hH huv]
        simp
      · rw [hH hku]
        simp
  simp_rw [hgram]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmulVec : (H *ᵥ (C m - C n).ofLp) u = H u u * (C m u - C n u) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single u]
    · simp
    · intro k hku
      rw [hH hku.symm, zero_mul]
  have hcomp :
      ‖((EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C m - C n).ofLp)).ofLp u‖ ^ 2 =
        ‖(H *ᵥ (C m - C n).ofLp) u‖ ^ 2 := rfl
  rw [hcomp, hmulVec, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  ring

/-- Soundness of the first-order SCA minorizer constraint (`\eqref{equ.convexC}`, lines 53–56):
because $\mathbf{E}_{mn}$ is symmetric positive semidefinite, any point $\mathbf{x_p}^{(k)}$
satisfying $2 (\mathbf{x_p}^{(k-1)})^T \mathbf{E}_{mn} \mathbf{x_p}^{(k)} -
(\mathbf{x_p}^{(k-1)})^T \mathbf{E}_{mn} \mathbf{x_p}^{(k-1)} \ge d_{\min}^2$ automatically
satisfies $(\mathbf{x_p}^{(k)})^T \mathbf{E}_{mn} \mathbf{x_p}^{(k)} \ge d_{\min}^2$. -/
theorem sca_linearization_sound {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (m n : Fin M)
    (xPrev xCurr : Fin (M * (2 * U)) → ℝ) {dmin : ℝ}
    (hlin : dmin ^ 2 ≤
      2 * (xPrev ⬝ᵥ (blockE H m n *ᵥ xCurr)) - xPrev ⬝ᵥ (blockE H m n *ᵥ xPrev)) :
    dmin ^ 2 ≤ xCurr ⬝ᵥ (blockE H m n *ᵥ xCurr) := by
  have hsymm : (blockE H m n).IsSymm := blockE_isSymm H m n
  have hdiff_nonneg : 0 ≤ (xCurr - xPrev) ⬝ᵥ (blockE H m n *ᵥ (xCurr - xPrev)) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Equiv.sum_comp (stackIndexEquiv U M)]
    rw [Fintype.sum_prod_type]
    have hweight : ∀ i j : Fin M,
        ((if i = m then (1 : ℝ) else 0) * (if j = m then 1 else 0) +
          (if i = n then 1 else 0) * (if j = n then 1 else 0) -
          (if i = m then 1 else 0) * (if j = n then 1 else 0) -
          (if i = n then 1 else 0) * (if j = m then 1 else 0)) =
        ((if i = m then 1 else 0) - (if i = n then 1 else 0)) *
          ((if j = m then 1 else 0) - (if j = n then 1 else 0)) := by
      intro i j; ring
    let d : Fin 2 × Fin U → ℝ := fun p ↦
      (xCurr - xPrev) (stackIndexEquiv U M (m, p)) -
        (xCurr - xPrev) (stackIndexEquiv U M (n, p))
    have hred :
        (∑ i : Fin M, ∑ p : Fin 2 × Fin U,
          (xCurr - xPrev) (stackIndexEquiv U M (i, p)) *
            ∑ j : Fin M, ∑ q : Fin 2 × Fin U,
              ((if i = m then 1 else 0) * (if j = m then 1 else 0) +
                (if i = n then 1 else 0) * (if j = n then 1 else 0) -
                (if i = m then 1 else 0) * (if j = n then 1 else 0) -
                (if i = n then 1 else 0) * (if j = m then 1 else 0)) *
                realGramVD H p q * (xCurr - xPrev) (stackIndexEquiv U M (j, q))) =
        ∑ p : Fin 2 × Fin U, ∑ q : Fin 2 × Fin U, d p * realGramVD H p q * d q := by
      have hsum_i : ∀ p : Fin 2 × Fin U,
          (∑ i : Fin M, ((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
            (xCurr - xPrev) (stackIndexEquiv U M (i, p))) = d p := by
        intro p
        simp only [d, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hexpand :
          (∑ i : Fin M, ∑ p : Fin 2 × Fin U,
            (xCurr - xPrev) (stackIndexEquiv U M (i, p)) *
              ∑ j : Fin M, ∑ q : Fin 2 × Fin U,
                ((if i = m then 1 else 0) * (if j = m then 1 else 0) +
                  (if i = n then 1 else 0) * (if j = n then 1 else 0) -
                  (if i = m then 1 else 0) * (if j = n then 1 else 0) -
                  (if i = n then 1 else 0) * (if j = m then 1 else 0)) *
                  realGramVD H p q * (xCurr - xPrev) (stackIndexEquiv U M (j, q))) =
          ∑ p : Fin 2 × Fin U, ∑ q : Fin 2 × Fin U,
            (∑ i : Fin M, ((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
              (xCurr - xPrev) (stackIndexEquiv U M (i, p))) *
            realGramVD H p q *
            (∑ j : Fin M, ((if j = m then (1 : ℝ) else 0) - (if j = n then 1 else 0)) *
              (xCurr - xPrev) (stackIndexEquiv U M (j, q))) := by
        simp_rw [hweight]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr (M := ℝ) rfl fun p _ ↦ ?_
        have hcomm1 : ∀ i : Fin M,
            (∑ j : Fin M, ∑ q : Fin 2 × Fin U,
              (xCurr - xPrev) (stackIndexEquiv U M (i, p)) *
                (((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
                  ((if j = m then 1 else 0) - (if j = n then 1 else 0)) *
                  realGramVD H p q * (xCurr - xPrev) (stackIndexEquiv U M (j, q)))) =
            ∑ q : Fin 2 × Fin U, ∑ j : Fin M,
              (xCurr - xPrev) (stackIndexEquiv U M (i, p)) *
                (((if i = m then (1 : ℝ) else 0) - (if i = n then 1 else 0)) *
                  ((if j = m then 1 else 0) - (if j = n then 1 else 0)) *
                  realGramVD H p q * (xCurr - xPrev) (stackIndexEquiv U M (j, q))) := by
          intro i; rw [Finset.sum_comm]
        simp_rw [hcomm1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr (M := ℝ) rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
        refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
        ring
      rw [hexpand]
      simp_rw [hsum_i]
    have hrew :
        (∑ x : Fin M, ∑ y : Fin 2 × Fin U,
          (xCurr - xPrev) (stackIndexEquiv U M (x, y)) *
            ∑ z : Fin (M * (2 * U)),
              blockE H m n (stackIndexEquiv U M (x, y)) z * (xCurr - xPrev) z) =
        ∑ i : Fin M, ∑ p : Fin 2 × Fin U,
          (xCurr - xPrev) (stackIndexEquiv U M (i, p)) *
            ∑ j : Fin M, ∑ q : Fin 2 × Fin U,
              ((if i = m then 1 else 0) * (if j = m then 1 else 0) +
                (if i = n then 1 else 0) * (if j = n then 1 else 0) -
                (if i = m then 1 else 0) * (if j = n then 1 else 0) -
                (if i = n then 1 else 0) * (if j = m then 1 else 0)) *
                realGramVD H p q * (xCurr - xPrev) (stackIndexEquiv U M (j, q)) := by
      refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun p ↦ ?_
      congr 1
      rw [← Equiv.sum_comp (stackIndexEquiv U M), Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun j ↦ Fintype.sum_congr _ _ fun q ↦ ?_
      rw [blockE_apply]
    rw [hrew, hred, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, realGramVD]
    simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    have hpsd_blk : ∀ a : Fin 2, 0 ≤ ∑ u : Fin U, ∑ v : Fin U,
        d (a, u) * ((Hᴴ * H) u v).re * d (a, v) := by
      intro a
      let z : Fin U → ℂ := fun u ↦ (d (a, u) : ℂ)
      have hnorm_eq :
          (∑ u : Fin U, ∑ v : Fin U, d (a, u) * ((Hᴴ * H) u v).re * d (a, v)) =
            ∑ k : Fin U, Complex.normSq ((H *ᵥ z) k) := by
        have hre :
            (∑ u : Fin U, ∑ v : Fin U, d (a, u) * ((Hᴴ * H) u v).re * d (a, v)) =
              (∑ u : Fin U, ∑ v : Fin U, star (z u) * (Hᴴ * H) u v * z v).re := by
          simp only [z, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
            Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
        rw [hre]
        have hquad :
            (∑ u : Fin U, ∑ v : Fin U, star (z u) * (Hᴴ * H) u v * z v) =
              ∑ k : Fin U, star ((H *ᵥ z) k) * (H *ᵥ z) k := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hswap1 :
              (∑ v : Fin U, ∑ u : Fin U, ∑ k : Fin U,
                star (z u) * (star (H k u) * H k v) * z v) =
              ∑ v : Fin U, ∑ k : Fin U, ∑ u : Fin U,
                star (z u) * (star (H k u) * H k v) * z v := by
            refine Fintype.sum_congr _ _ fun v ↦ ?_
            rw [Finset.sum_comm]
          rw [hswap1, Finset.sum_comm]
          refine Fintype.sum_congr _ _ fun k ↦ ?_
          refine Fintype.sum_congr _ _ fun v ↦ Fintype.sum_congr _ _ fun u ↦ by ring
        rw [hquad, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [hnorm_eq]
      exact Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
    exact add_nonneg (hpsd_blk 0) (hpsd_blk 1)
  have hcross : xCurr ⬝ᵥ (blockE H m n *ᵥ xPrev) = xPrev ⬝ᵥ (blockE H m n *ᵥ xCurr) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : blockE H m n i j = blockE H m n j i :=
      congrFun (congrFun hsymm j) i
    rw [hij]
    ring
  have hexpand :
      (xCurr - xPrev) ⬝ᵥ (blockE H m n *ᵥ (xCurr - xPrev)) =
        xCurr ⬝ᵥ (blockE H m n *ᵥ xCurr) -
          (2 * (xPrev ⬝ᵥ (blockE H m n *ᵥ xCurr)) - xPrev ⬝ᵥ (blockE H m n *ᵥ xPrev)) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]
    ring
  linarith

/-! ### Minimum Euclidean Distance and Optimal Constellations (Sections IV-A & IV-B) -/

/-- Off-diagonal index pairs `(m, n) : Fin M × Fin M` with `m ≠ n`. -/
def offDiagPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)

theorem offDiagPairs_def (M : ℕ) :
    offDiagPairs M = Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2) := rfl

lemma offDiagPairs_nonempty {M : ℕ} (hM : 2 ≤ M) : (offDiagPairs M).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagPairs, Fin.ext_iff]

/-- Minimum Euclidean distance (MED) $d_{\min}(\mathbf{H}, \mathcal{C}) =
\min_{m \neq n} \|\mathbf{H}(\mathbf{x}_m - \mathbf{x}_n)\|_2$ (`chapters/Sec4_Constellation.tex`,
line 8), guarded to `0` when `M < 2`. -/
noncomputable def med {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (C : Constellation U M) : ℝ :=
  if hM : 2 ≤ M then
    (offDiagPairs M).inf' (offDiagPairs_nonempty hM)
      (fun p ↦ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖)
  else 0

theorem med_def {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (C : Constellation U M) :
    med H C = if hM : 2 ≤ M then
      (offDiagPairs M).inf' (offDiagPairs_nonempty hM)
        (fun p ↦ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖)
    else 0 := rfl

/-- Predicate asserting that `(x₁, x₂)` is an MED-achieving distinct constellation pair of
`C` under channel `H` (`chapters/Sec4_Constellation.tex`, lines 128 and 161). -/
def IsMedPair {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (C : Constellation U M)
    (x₁ x₂ : EuclideanSpace ℂ (Fin U)) : Prop :=
  ∃ m n : Fin M, m ≠ n ∧ C m = x₁ ∧ C n = x₂ ∧
    ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (x₁ - x₂).ofLp)‖ = med H C

lemma med_nonneg {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (C : Constellation U M) :
    0 ≤ med H C := by
  unfold med
  split_ifs with hM
  · obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty hM)
      (fun p ↦ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖)
    rw [heq]
    exact norm_nonneg _
  · exact le_refl 0

lemma med_le_norm {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (C : Constellation U M)
    {m n : Fin M} (hmn : m ≠ n) :
    med H C ≤ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C m - C n).ofLp)‖ := by
  have hM : 2 ≤ M := by
    have hm := m.isLt
    have hn := n.isLt
    by_contra hlt
    have hval : m.val = n.val := by omega
    exact hmn (Fin.ext hval)
  unfold med
  simp only [hM, ↓reduceDIte]
  let f : Fin M × Fin M → ℝ :=
    fun p ↦ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖
  have hp : (m, n) ∈ offDiagPairs M := by simp [offDiagPairs, hmn]
  change (offDiagPairs M).inf' (offDiagPairs_nonempty hM) f ≤ f (m, n)
  exact Finset.inf'_le f hp

theorem exists_isMedPair {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (C : Constellation U M)
    (hM : 2 ≤ M) :
    ∃ x₁ x₂ : EuclideanSpace ℂ (Fin U), IsMedPair H C x₁ x₂ := by
  obtain ⟨⟨m, n⟩, hp, heq⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty hM)
    (fun p ↦ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖)
  have hmn : m ≠ n := (Finset.mem_filter.mp hp).2
  refine ⟨C m, C n, m, n, hmn, rfl, rfl, ?_⟩
  unfold med
  simp only [hM, ↓reduceDIte, heq]

/-- Scaling the channel matrix by $\alpha \in \mathbb{C}$ scales the MED by $|\alpha|$. -/
theorem med_smul_left {U M : ℕ} (α : ℂ) (H : Matrix (Fin U) (Fin U) ℂ)
    (C : Constellation U M) :
    med (α • H) C = ‖α‖ * med H C := by
  unfold med
  split_ifs with hM
  · have hstep : ∀ p : Fin M × Fin M,
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((α • H) *ᵥ (C p.1 - C p.2).ofLp)‖ =
          ‖α‖ * ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖ := by
      intro p
      have hvec : (EuclideanSpace.equiv (Fin U) ℂ).symm ((α • H) *ᵥ (C p.1 - C p.2).ofLp) =
          α • ((EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)) := by
        ext u
        simp [Matrix.smul_mulVec]
      rw [hvec, norm_smul]
    simp_rw [hstep]
    obtain ⟨p₀, hp₀, heq₀⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty hM)
      (fun p ↦ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖)
    rw [heq₀]
    apply le_antisymm
    · exact Finset.inf'_le
        (fun p : Fin M × Fin M ↦
          ‖α‖ * ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C p.1 - C p.2).ofLp)‖) hp₀
    · refine Finset.le_inf' (offDiagPairs_nonempty hM) _ fun p hp ↦ ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg α)
      rw [← heq₀]
      exact Finset.inf'_le
        (fun q : Fin M × Fin M ↦
          ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (C q.1 - C q.2).ofLp)‖) hp
  · simp

/-- Total power constraint set $\left\{\mathcal{C} : \frac{1}{M}\|\mathbf{x_p}\|_2^2 \le
P_{\mathrm{sum}}\right\}$ from Equation `\eqref{equ.HighdimCons_original}`. -/
def totalPowerBall (U M : ℕ) (Psum : ℝ) : Set (Constellation U M) :=
  {C | avgConstellationPower C ≤ Psum}

/-- Per-subchannel power constraint set $\left\{\mathcal{S} : \frac{1}{M}\sum_{m=1}^M
|s_m(u)|^2 \le 1\right\}$ for pre-allocated power systems (`chapters/Sec4_Constellation.tex`,
line 159). -/
def perChannelPowerSet (U M : ℕ) : Set (Constellation U M) :=
  {S | ∀ u : Fin U, (1 / (M : ℝ)) * ∑ m : Fin M, ‖S m u‖ ^ 2 ≤ 1}

/-- Optimality of a constellation $\mathcal{C}^* \in \mathcal{F}$ for maximizing
$d_{\min}(\mathbf{H}, \mathcal{C})$ over a feasible constellation family $\mathcal{F}$
(`\eqref{equ.HighdimCons_original}`, lines 47–51). -/
def IsOptimalConstellation {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ)
    (F : Set (Constellation U M)) (Cstar : Constellation U M) : Prop :=
  Cstar ∈ F ∧ ∀ C ∈ F, med H C ≤ med H Cstar

/-- Normalized MED difference $\Delta\bar{d}_{\min}(\mathbf{H}, \mathcal{C}_1, \mathcal{C}_2) =
\left|1 - \frac{d_{\min}(\mathbf{H}, \mathcal{C}_1)}{d_{\min}(\mathbf{H}, \mathcal{C}_2)}\right|$
from Equation `\eqref{equ.MED_distortion}`. -/
noncomputable def normMedDiff {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ)
    (C₁ C₂ : Constellation U M) : ℝ :=
  |1 - med H C₁ / med H C₂|

theorem normMedDiff_def {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ)
    (C₁ C₂ : Constellation U M) :
    normMedDiff H C₁ C₂ = |1 - med H C₁ / med H C₂| := by
  simp [normMedDiff]

lemma normMedDiff_nonneg {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ)
    (C₁ C₂ : Constellation U M) :
    0 ≤ normMedDiff H C₁ C₂ :=
  abs_nonneg _

/-- When $\mathcal{C}^{(2)}$ maximizes MED over a feasible set containing $\mathcal{C}^{(1)}$ and
$d_{\min}(\mathbf{H}^{(2)}, \mathcal{C}^{(2)}) > 0$, the normalized MED difference satisfies
$0 \le 1 - d_{\min}(\mathbf{H}^{(2)}, \mathcal{C}^{(1)}) / d_{\min}(\mathbf{H}^{(2)},
\mathcal{C}^{(2)})$ (`chapters/Sec4_Constellation.tex`, line 141). -/
theorem normMedDiff_eq_one_sub_of_optimal {U M : ℕ} {H₂ : Matrix (Fin U) (Fin U) ℂ}
    {F : Set (Constellation U M)} {C₁ C₂ : Constellation U M}
    (hC₁ : C₁ ∈ F) (hopt₂ : IsOptimalConstellation H₂ F C₂) :
    normMedDiff H₂ C₁ C₂ = 1 - med H₂ C₁ / med H₂ C₂ := by
  rw [normMedDiff_def, abs_of_nonneg]
  by_cases hpos : 0 < med H₂ C₂
  · have hle : med H₂ C₁ / med H₂ C₂ ≤ 1 :=
      (div_le_one hpos).mpr (hopt₂.2 C₁ hC₁)
    linarith
  · have hzero : med H₂ C₂ = 0 := le_antisymm (le_of_not_gt hpos) (med_nonneg H₂ C₂)
    simp [hzero]

/-! ### Proportional Link Gain Matrices and Scaling Invariance (Section IV-C) -/

/-- Diagonal WDM–OAM channel matrix $\mathbf{H} = \mathrm{diag}(h_{i(u)}^{l(u)}(r, \phi_u,
z))$ for $U$ parallel sub-channels (`chapters/Sec2_SystemModel.tex`, line 29 and
`chapters/Sec4_Constellation.tex`, line 8). -/
noncomputable def oamChannelMatrix {U : ℕ} (zeta lam ω phi : Fin U → ℝ) (mode : Fin U → ℤ)
    (zR r z : ℝ) : Matrix (Fin U) (Fin U) ℂ :=
  Matrix.diagonal fun u ↦ oamChannelResponse (zeta u) (lam u) (ω u) zR (mode u) r (phi u) z

theorem oamChannelMatrix_def {U : ℕ} (zeta lam ω phi : Fin U → ℝ) (mode : Fin U → ℤ)
    (zR r z : ℝ) :
    oamChannelMatrix zeta lam ω phi mode zR r z =
      Matrix.diagonal fun u ↦ oamChannelResponse (zeta u) (lam u) (ω u) zR (mode u) r (phi u) z :=
  rfl

/-- Diagonal link gain matrix $\mathbf{G} = \mathrm{diag}(g_{i(u)}^{l(u)}(r, z))$
(`chapters/Sec4_Constellation.tex`, line 119). -/
noncomputable def linkGainMatrix {U : ℕ} (lam ω : Fin U → ℝ) (mode : Fin U → ℤ)
    (zR r z : ℝ) : Matrix (Fin U) (Fin U) ℝ :=
  Matrix.diagonal fun u ↦ oamLinkGain (lam u) (ω u) zR (mode u) r z

/-- Uniform link gain ratio implies proportional link gain matrices
(`chapters/Sec4_Constellation.tex`, lines 119–120): if two link gain profiles `g₁, g₂ : Fin U → ℝ`
preserve the pairwise link gain ratios relative to a non-degenerate reference sub-channel `u₀`
(`g₂ u * g₁ u₀ = g₁ u * g₂ u₀`) and `g₂ u₀ = α² g₁ u₀`, then `diag(g₂) = α² diag(g₁)`. -/
theorem linkGainMatrix_proportional_of_uniform_ratios {U : ℕ}
    (g₁ g₂ : Fin U → ℝ) (u₀ : Fin U) (α : ℝ)
    (hg₀ : g₁ u₀ ≠ 0)
    (href : g₂ u₀ = α ^ 2 * g₁ u₀)
    (hratio : ∀ u : Fin U, g₂ u * g₁ u₀ = g₁ u * g₂ u₀) :
    Matrix.diagonal g₂ = (α ^ 2) • Matrix.diagonal g₁ := by
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with huv
  · subst huv
    have hmul : g₂ u * g₁ u₀ = (α ^ 2 * g₁ u) * g₁ u₀ := by
      calc
        g₂ u * g₁ u₀ = g₁ u * g₂ u₀ := hratio u
        _ = g₁ u * (α ^ 2 * g₁ u₀) := by rw [href]
        _ = (α ^ 2 * g₁ u) * g₁ u₀ := by ring
    exact mul_right_cancel₀ hg₀ hmul
  · simp

/-- Exact two-position link gain matrix proportionality at equal normalized radius $\beta$ for
plane-wave modes $l = 0$ (`\eqref{equ.aij1_aij2}` and lines 119–120): for any two axial
distances $z_1, z_2 \neq 0$ with the same $\beta$, $\mathbf{G}(\beta, z_2) = (z_1 / z_2)^2
\mathbf{G}(\beta, z_1)$. -/
theorem linkGainMatrix_proportional_zeroMode_of_same_beta {U : ℕ}
    {lam ω : Fin U → ℝ} (hlam : ∀ u, 0 < lam u) (hω : ∀ u, 0 < ω u)
    {zR : ℝ} (hzR : ∀ u, Real.pi * (ω u) ^ 2 / lam u = zR)
    {lam_a ω_a : ℝ} (hlam_a : 0 < lam_a) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l_m : ℤ} (β z₁ z₂ : ℝ) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    linkGainMatrix lam ω (fun _ ↦ 0) zR (β * maxStrengthRadius ω_a zR l_m z₂) z₂ =
      ((z₁ / z₂) ^ 2) •
        linkGainMatrix lam ω (fun _ ↦ 0) zR (β * maxStrengthRadius ω_a zR l_m z₁) z₁ := by
  ext u v
  simp only [linkGainMatrix, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with huv
  · subst huv
    rw [oamLinkGain_radial_zero (hlam u) (hω u) hlam_a (hzR u) hzR_a l_m β z₂,
      oamLinkGain_radial_zero (hlam u) (hω u) hlam_a (hzR u) hzR_a l_m β z₁]
    field_simp [hz₁, hz₂]
  · simp

/-- Scaling invariance of quadratic constraints and optimal constellations under proportional
channel Gram matrices ${\mathbf{H}^{(2)}}^H \mathbf{H}^{(2)} = \alpha^2
{\mathbf{H}^{(1)}}^H \mathbf{H}^{(1)}$ (`chapters/Sec4_Constellation.tex`, lines 121–126):
(1) $\mathbf{x_p}^T \mathbf{E}_{mn}^{(2)} \mathbf{x_p} = \alpha^2 \, \mathbf{x_p}^T
\mathbf{E}_{mn}^{(1)} \mathbf{x_p}$;
(2) $d_{\min}(\mathbf{H}^{(2)}, \mathcal{C}) = |\alpha| \, d_{\min}(\mathbf{H}^{(1)}, \mathcal{C})$;
(3) every optimal constellation for $\mathbf{H}^{(1)}$ is also optimal for $\mathbf{H}^{(2)}$. -/
theorem isOptimalConstellation_of_gram_proportional {U M : ℕ}
    {H₁ H₂ : Matrix (Fin U) (Fin U) ℂ} (hH₁ : H₁.IsDiag) (hH₂ : H₂.IsDiag)
    (α : ℝ) (hgram : H₂ᴴ * H₂ = ((α ^ 2 : ℝ) : ℂ) • (H₁ᴴ * H₁)) :
    (∀ (C : Constellation U M) (m n : Fin M),
      (stackConstellation C).ofLp ⬝ᵥ (blockE H₂ m n *ᵥ (stackConstellation C).ofLp) =
        α ^ 2 * ((stackConstellation C).ofLp ⬝ᵥ (blockE H₁ m n *ᵥ (stackConstellation C).ofLp))) ∧
    (∀ C : Constellation U M, med H₂ C = |α| * med H₁ C) ∧
    (∀ (F : Set (Constellation U M)) (Cstar : Constellation U M),
      IsOptimalConstellation H₁ F Cstar → IsOptimalConstellation H₂ F Cstar) := by
  have hnorm_sq : ∀ v : EuclideanSpace ℂ (Fin U),
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ v.ofLp)‖ ^ 2 =
        (|α| * ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₁ *ᵥ v.ofLp)‖) ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    conv_rhs => rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hmul₂ : (H₂ *ᵥ v.ofLp) u = H₂ u u * v u := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_eq_single u]
      intro k hku; rw [hH₂ hku.symm, zero_mul]
    have hmul₁ : (H₁ *ᵥ v.ofLp) u = H₁ u u * v u := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_eq_single u]
      intro k hku; rw [hH₁ hku.symm, zero_mul]
    have hg_u : ((H₂ᴴ * H₂) u u).re = α ^ 2 * ((H₁ᴴ * H₁) u u).re := by
      have h := congrArg (fun M : Matrix (Fin U) (Fin U) ℂ ↦ (M u u).re) hgram
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at h
      exact h
    have hdiag₂ : ((H₂ᴴ * H₂) u u).re = ‖H₂ u u‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [Fintype.sum_eq_single u]
      · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      · intro k hku; rw [hH₂ hku]; simp
    have hdiag₁ : ((H₁ᴴ * H₁) u u).re = ‖H₁ u u‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [Fintype.sum_eq_single u]
      · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      · intro k hku; rw [hH₁ hku]; simp
    have hv₂ : ‖((EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ v.ofLp)).ofLp u‖ ^ 2 =
        ‖H₂ u u‖ ^ 2 * ‖v u‖ ^ 2 := by
      change ‖(H₂ *ᵥ v.ofLp) u‖ ^ 2 = _
      rw [hmul₂, norm_mul, mul_pow]
    have hv₁ : ‖((EuclideanSpace.equiv (Fin U) ℂ).symm (H₁ *ᵥ v.ofLp)).ofLp u‖ ^ 2 =
        ‖H₁ u u‖ ^ 2 * ‖v u‖ ^ 2 := by
      change ‖(H₁ *ᵥ v.ofLp) u‖ ^ 2 = _
      rw [hmul₁, norm_mul, mul_pow]
    rw [hv₂, hv₁, ← hdiag₂, ← hdiag₁, hg_u]
    ring
  have hnorm : ∀ v : EuclideanSpace ℂ (Fin U),
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ v.ofLp)‖ =
        |α| * ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₁ *ᵥ v.ofLp)‖ := by
    intro v
    have hsq := hnorm_sq v
    have h1 : 0 ≤ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ v.ofLp)‖ := norm_nonneg _
    have h2 : 0 ≤ |α| * ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₁ *ᵥ v.ofLp)‖ := by positivity
    nlinarith
  have hmed : ∀ C : Constellation U M, med H₂ C = |α| * med H₁ C := by
    intro C
    unfold med
    split_ifs with hM
    · simp_rw [hnorm]
      obtain ⟨p₀, hp₀, heq₀⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty hM)
        (fun p ↦ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₁ *ᵥ (C p.1 - C p.2).ofLp)‖)
      rw [heq₀]
      apply le_antisymm
      · exact Finset.inf'_le
          (fun p : Fin M × Fin M ↦
            |α| * ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₁ *ᵥ (C p.1 - C p.2).ofLp)‖) hp₀
      · refine Finset.le_inf' (offDiagPairs_nonempty hM) _ fun p hp ↦ ?_
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg α)
        rw [← heq₀]
        exact Finset.inf'_le
          (fun q : Fin M × Fin M ↦
            ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₁ *ᵥ (C q.1 - C q.2).ofLp)‖) hp
    · simp
  refine ⟨fun C m n ↦ ?_, hmed, fun F Cstar hopt ↦ ?_⟩
  · rw [quadForm_blockE_eq_normSq hH₂, quadForm_blockE_eq_normSq hH₁, hnorm_sq, mul_pow, sq_abs]
  · refine ⟨hopt.1, fun C hC ↦ ?_⟩
    rw [hmed C, hmed Cstar]
    exact mul_le_mul_of_nonneg_left (hopt.2 C hC) (abs_nonneg α)

end Papers.arxiv_2111_02921
