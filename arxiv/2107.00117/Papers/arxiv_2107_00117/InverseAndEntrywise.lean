module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.MatrixMappings
public import Papers.arxiv_2107_00117.SufficientConditions

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Inverse Matrix Mapping and Entry-Wise Convex Functions (Sections 4.4.3–4.4.4)

This module formalizes the remaining two examples of Section 4.4 (lines
1667–1748) of `arXiv:2107.00117v1` under standard Lean axioms:

1. **Inverse matrix mapping** (Section 4.4.3, lines 1667–1714):
   $F : \mathbb{S}^n_{++} \to \mathbb{S}^n$, $F(X) = X^{-1}$, proving
   $\hat{K}_F = K_F = \mathbb{S}^n_+$, $\mathbb{S}^n_+$-convexity and $\mathbb{S}^n_+$-closedness,
   and $\overline{\mathrm{conv}}(\mathrm{gph}\, F) = \mathbb{S}^n_+\text{-}\mathrm{epi}\, F$.
2. **Entry-wise convex functions** (Section 4.4.4, lines 1718–1747):
   $F(x) = \sum_{i=1}^m f_i(x) b_i$ with $K = \mathrm{cone}\{b_1, \dots, b_m\}$, proving
   $K$-convexity and $K$-closedness, self-subduality
   $K \subseteq -K^\circ \iff \forall i, j,\, \langle b_i, b_j \rangle \ge 0$, and
   $K\text{-}\mathrm{epi}\, F = \overline{\mathrm{conv}}(\mathrm{gph}\, F)$ when each
   $C_i = \bigcap_{j \ne i} \mathrm{argmin}\, f_j$ is nonempty and $f_i$ has no affine majorant
   on $C_i$ (proved directly from Theorems 32 and 38 without assuming $K \subseteq -K^\circ$ or
   $\min f_j = 0$).

## Main declarations

- Section 4.4.3: `invSymMap`, `invSymMap_def`, `invSymMap_apply_of_mem`,
  `invSymMap_apply_of_notMem`, `domMap_invSymMap`, `isProperMap_invSymMap`, `kFCone_invSymMap`,
  `isKClosed_psdCone_invSymMap`, `isKConvex_and_isKClosed_invSymMap`, `hatKFCone_invSymMap`,
  `closedConvexHull_graphMap_invSymMap`.
- Section 4.4.4: `entrywiseFun`, `entrywiseFun_def`, `entrywiseFun_apply`, `entrywiseArgminInter`,
  `entrywiseArgminInter_def`, `mem_entrywiseArgminInter_iff`, `isKConvex_entrywiseFun`,
  `isKClosed_entrywiseFun`, `isKConvex_and_isKClosed_entrywiseFun`,
  `coneHull_range_subset_dualCone_iff`, `kEpigraph_eq_closedConvexHull_entrywiseFun`.

## Source correspondence

- `arXiv:2107.00117v1`, Section 4.4.3 (Eq. (16), lines 1667–1714).
- `arXiv:2107.00117v1`, Section 4.4.4 (lines 1718–1747).

## Formalization Notes

- In `arXiv:2107.00117v1`, Section 4.4.3 (lines 1687–1702), the gradient-inequality expansion for
  $X \mapsto \mathrm{tr}(V X^{-1})$ omits $\mathrm{tr}(V X^{-1})$ when simplifying
  $\mathrm{tr}(V X^{-1}) - \mathrm{tr}(V Y^{-1}) - \mathrm{tr}(X^{-1} V X^{-1}(Y - X))$ and writes
  a missing right parenthesis in `line 1691`. Here Loewner convexity of matrix inversion and a
  midpoint rank-one test matrix establish $K_F = \mathbb{S}^n_+$ directly.
- In `arXiv:2107.00117v1`, Section 4.4.4 (line 1746), the proof of part (c) invokes Proposition 46
  via $C_i \subset F^{-1}(\mathbb{R}_+ \{b_i\})$ and $K \subseteq -K^\circ$, which only holds if
  $\min f_j = 0$ and $\langle b_i, b_j \rangle \ge 0$. Neither assumption is present in the
  statement (line 1732); our proof invokes Theorems 32 and 38 directly on each $C_i$.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Section 4.4.3: The inverse matrix mapping $F(X) = X^{-1}$ -/

section InverseMatrixMap

private def symId (n : ℕ) : SymMatrix n := ⟨1, IsSelfAdjoint.one _⟩

private lemma coe_symId (n : ℕ) :
    ((symId n : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) = 1 := rfl

private lemma symId_mem_pdCone (n : ℕ) : symId n ∈ pdCone n := by
  simpa [symId] using Matrix.PosDef.one (R := ℝ) (n := Fin n)

private def rankOneSym {n : ℕ} (u : Fin n → ℝ) : SymMatrix n :=
  ⟨Matrix.vecMulVec u u, Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp [Matrix.vecMulVec_apply, mul_comm]⟩

private lemma coe_rankOneSym {n : ℕ} (u : Fin n → ℝ) :
    ((rankOneSym u : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) = Matrix.vecMulVec u u := rfl

private lemma rankOneSym_mul_self {n : ℕ} {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) :
    Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc ∑ k : Fin n, (u i * u k) * (u k * u j)
      = (∑ k : Fin n, u k * u k) * (u i * u j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = u i * u j := by
        have hdot : ∑ k : Fin n, u k * u k = 1 := by simpa [dotProduct] using hu
        rw [hdot, one_mul]

private lemma inner_rankOneSym {n : ℕ} (u : Fin n → ℝ) (V : SymMatrix n) :
    inner ℝ (rankOneSym u) V = u ⬝ᵥ (V : Matrix (Fin n) (Fin n) ℝ) *ᵥ u := by
  rw [selfAdjoint.inner_eq_trace_mul, coe_rankOneSym]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [selfAdjoint.coe_apply_comm V j i]
  ring

private lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  have hsqrt_symm : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian.eq
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    nth_rw 1 [← hsqrt_symm]
    exact hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  exact hsand.trace_nonneg

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine lt_of_le_of_ne hnn fun heq ↦ hv ?_
  ext i
  exact mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp heq.symm i
      (Finset.mem_univ i)

/-- The inverse matrix mapping `F(X) = X⁻¹` on positive-definite symmetric matrices `pdCone n`,
extended by `⊤` outside `pdCone n` (Eq. (16), line 1672). -/
def invSymMap (n : ℕ) : SymMatrix n → WithTop (SymMatrix n) :=
  extendFromDom (pdCone n) fun X ↦
    ⟨((X : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ)⁻¹,
      Matrix.isHermitian_iff_isSelfAdjoint.1
        (Matrix.PosDef.inv (mem_pdCone_iff.mp X.2)).isHermitian⟩

lemma invSymMap_def (n : ℕ) :
    invSymMap n = extendFromDom (pdCone n) fun X ↦
      ⟨((X : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ)⁻¹,
        Matrix.isHermitian_iff_isSelfAdjoint.1
          (Matrix.PosDef.inv (mem_pdCone_iff.mp X.2)).isHermitian⟩ := by
  rfl

@[simp] lemma invSymMap_apply_of_mem {n : ℕ} {X : SymMatrix n} (hX : X ∈ pdCone n) :
    invSymMap n X =
      ((⟨(X : Matrix (Fin n) (Fin n) ℝ)⁻¹,
        Matrix.isHermitian_iff_isSelfAdjoint.1
          (Matrix.PosDef.inv (mem_pdCone_iff.mp hX)).isHermitian⟩ : SymMatrix n) :
        WithTop (SymMatrix n)) :=
  extendFromDom_apply_of_mem _ hX

@[simp] lemma invSymMap_apply_of_notMem {n : ℕ} {X : SymMatrix n} (hX : X ∉ pdCone n) :
    invSymMap n X = ⊤ :=
  extendFromDom_apply_of_notMem _ hX

@[simp] lemma domMap_invSymMap (n : ℕ) : domMap (invSymMap n) = pdCone n :=
  domMap_extendFromDom (pdCone n) _

lemma isProperMap_invSymMap (n : ℕ) : IsProperMap (invSymMap n) :=
  (isProperMap_extendFromDom_iff (pdCone n) _).mpr ⟨symId n, symId_mem_pdCone n⟩

private lemma dualCone_kFCone_invSymMap (n : ℕ) :
    dualCone (kFCone (invSymMap n)) = psdCone n := by
  rw [dualCone_kFCone_eq (by rw [domMap_invSymMap]; exact convex_pdCone n)]
  ext V
  rw [Set.mem_ofPred_eq, isConvexFun_iff_secant (scalarize_ne_bot V _), effDom_scalarize,
    domMap_invSymMap, mem_psdCone_iff]
  refine ⟨fun ⟨_, hsec⟩ ↦ ?_, fun hV ↦ ⟨convex_pdCone n, fun X hX Y hY α hα ↦ ?_⟩⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨V.2, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hvv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
      let s : ℝ := Real.sqrt (v ⬝ᵥ v)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hvv_pos
      let u : Fin n → ℝ := s⁻¹ • v
      have huu : u ⬝ᵥ u = 1 := by
        simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hs2 : s * s = v ⬝ᵥ v := Real.mul_self_sqrt hvv_pos.le
        field_simp [hs_pos.ne']
        nlinarith [hs2]
      let P : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u
      have hP_sym : IsSelfAdjoint P := (rankOneSym u).2
      have hPP : P * P = P := rankOneSym_mul_self huu
      have hP_psd : P.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hP_sym, fun x ↦ ?_⟩
        have hval : star x ⬝ᵥ P *ᵥ x = (x ⬝ᵥ u) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, P, Matrix.vecMulVec_apply, sq]
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hval]
        positivity
      let X : SymMatrix n := symId n
      have hX : X ∈ pdCone n := symId_mem_pdCone n
      let Y : SymMatrix n := ⟨1 + P, (IsSelfAdjoint.one _).add hP_sym⟩
      have hY : Y ∈ pdCone n := by
        rw [mem_pdCone_iff, Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨Y.2, fun x hx ↦ ?_⟩
        have h1 : 0 < star x ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x :=
          (Matrix.PosDef.one (R := ℝ) (n := Fin n)).dotProduct_mulVec_pos hx
        have hP_nn : 0 ≤ star x ⬝ᵥ P *ᵥ x := by
          simpa using hP_psd.re_dotProduct_nonneg x
        change 0 < star x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) + P) *ᵥ x
        rw [Matrix.add_mulVec, dotProduct_add]
        linarith
      let Z : SymMatrix n := (1 / 2 : ℝ) • X + (1 - 1 / 2 : ℝ) • Y
      have hZ : Z ∈ pdCone n := convex_pdCone n hX hY (by norm_num) (by norm_num) (by norm_num)
      have hZ_coe : (Z : Matrix (Fin n) (Fin n) ℝ) = 1 + (1 / 2 : ℝ) • P := by
        ext i j
        simp only [Z, X, Y, Submodule.coe_add, SetLike.val_smul, coe_symId, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        ring
      have hX_inv : (X : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := by simp [X, coe_symId]
      have hY_inv : (Y : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 - (1 / 2 : ℝ) • P := by
        refine Matrix.inv_eq_right_inv ?_
        calc (Y : Matrix (Fin n) (Fin n) ℝ) * (1 - (1 / 2 : ℝ) • P)
            = (1 + P) * (1 - (1 / 2 : ℝ) • P) := rfl
          _ = 1 + P - (1 / 2 : ℝ) • P - (1 / 2 : ℝ) • (P * P) := by
              rw [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul]
              module
          _ = 1 := by rw [hPP]; module
      have hZ_inv : (Z : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 - (1 / 3 : ℝ) • P := by
        refine Matrix.inv_eq_right_inv ?_
        calc (Z : Matrix (Fin n) (Fin n) ℝ) * (1 - (1 / 3 : ℝ) • P)
            = (1 + (1 / 2 : ℝ) • P) * (1 - (1 / 3 : ℝ) • P) := by rw [hZ_coe]
          _ = 1 + (1 / 2 : ℝ) • P - (1 / 3 : ℝ) • P - (1 / 6 : ℝ) • (P * P) := by
              rw [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, smul_add,
                smul_smul]
              norm_num
              module
          _ = 1 := by
              rw [hPP]
              ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
                smul_eq_mul]
              ring
      have hle := hsec X hX Y hY (1 / 2) ⟨by norm_num, by norm_num⟩
      change scalarize V (invSymMap n) Z ≤
        ((1 / 2 : ℝ) : EReal) * scalarize V (invSymMap n) X +
          ((1 - 1 / 2 : ℝ) : EReal) * scalarize V (invSymMap n) Y at hle
      rw [scalarize_of_eq_coe (invSymMap_apply_of_mem hX),
        scalarize_of_eq_coe (invSymMap_apply_of_mem hY),
        scalarize_of_eq_coe (invSymMap_apply_of_mem hZ),
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      have hX_inner : inner ℝ V ⟨(X : Matrix (Fin n) (Fin n) ℝ)⁻¹,
          Matrix.isHermitian_iff_isSelfAdjoint.1
            (Matrix.PosDef.inv (mem_pdCone_iff.mp hX)).isHermitian⟩ =
          inner ℝ V (symId n) := by
        rw [selfAdjoint.inner_eq_trace_mul, selfAdjoint.inner_eq_trace_mul]
        change ((X : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (V : Matrix (Fin n) (Fin n) ℝ)).trace =
          ((symId n : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)).trace
        rw [hX_inv, coe_symId]
      have hY_inner : inner ℝ V ⟨(Y : Matrix (Fin n) (Fin n) ℝ)⁻¹,
          Matrix.isHermitian_iff_isSelfAdjoint.1
            (Matrix.PosDef.inv (mem_pdCone_iff.mp hY)).isHermitian⟩ =
          inner ℝ V (symId n) - (1 / 2 : ℝ) * inner ℝ (rankOneSym u) V := by
        rw [selfAdjoint.inner_eq_trace_mul]
        change ((Y : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (V : Matrix (Fin n) (Fin n) ℝ)).trace = _
        rw [hY_inv, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, ← coe_symId, ← selfAdjoint.inner_eq_trace_mul]
        dsimp only [P]
        rw [← coe_rankOneSym, ← selfAdjoint.inner_eq_trace_mul, real_inner_comm V (rankOneSym u)]
      have hZ_inner : inner ℝ V ⟨(Z : Matrix (Fin n) (Fin n) ℝ)⁻¹,
          Matrix.isHermitian_iff_isSelfAdjoint.1
            (Matrix.PosDef.inv (mem_pdCone_iff.mp hZ)).isHermitian⟩ =
          inner ℝ V (symId n) - (1 / 3 : ℝ) * inner ℝ (rankOneSym u) V := by
        rw [selfAdjoint.inner_eq_trace_mul]
        change ((Z : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (V : Matrix (Fin n) (Fin n) ℝ)).trace = _
        rw [hZ_inv, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, ← coe_symId, ← selfAdjoint.inner_eq_trace_mul]
        dsimp only [P]
        rw [← coe_rankOneSym, ← selfAdjoint.inner_eq_trace_mul, real_inner_comm V (rankOneSym u)]
      rw [hZ_inner, hX_inner, hY_inner] at hle
      have hu_nn : 0 ≤ inner ℝ (rankOneSym u) V := by linarith
      rw [inner_rankOneSym] at hu_nn
      have hv_eq : v = s • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      have hquad : v ⬝ᵥ (V : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
          s ^ 2 * (u ⬝ᵥ (V : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) := by
        rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      simpa only [star_trivial, hquad] using mul_nonneg (sq_nonneg s) hu_nn
  · let Z : SymMatrix n := α • X + (1 - α) • Y
    have hZ : Z ∈ pdCone n :=
      convex_pdCone n hX hY hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
    change scalarize V (invSymMap n) Z ≤
      ((α : ℝ) : EReal) * scalarize V (invSymMap n) X +
        ((1 - α : ℝ) : EReal) * scalarize V (invSymMap n) Y
    rw [scalarize_of_eq_coe (invSymMap_apply_of_mem hX),
      scalarize_of_eq_coe (invSymMap_apply_of_mem hY),
      scalarize_of_eq_coe (invSymMap_apply_of_mem hZ),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    let XM : Matrix (Fin n) (Fin n) ℝ := (X : Matrix (Fin n) (Fin n) ℝ)
    let YM : Matrix (Fin n) (Fin n) ℝ := (Y : Matrix (Fin n) (Fin n) ℝ)
    have hX_pd : XM.PosDef := mem_pdCone_iff.mp hX
    have hY_pd : YM.PosDef := mem_pdCone_iff.mp hY
    have hloew := Matrix.PosDef.inv_one_sub_smul_add_smul_le hX_pd hY_pd (t := 1 - α)
      ⟨sub_nonneg.mpr hα.2.le, by linarith [hα.1]⟩
    have hcomb : (1 - (1 - α)) • XM + (1 - α) • YM = α • XM + (1 - α) • YM := by
      rw [sub_sub_cancel]
    have hcomb' : (1 - (1 - α)) • XM⁻¹ + (1 - α) • YM⁻¹ = α • XM⁻¹ + (1 - α) • YM⁻¹ := by
      rw [sub_sub_cancel]
    rw [hcomb, hcomb'] at hloew
    have hdiff_psd : (α • XM⁻¹ + (1 - α) • YM⁻¹ - (α • XM + (1 - α) • YM)⁻¹).PosSemidef :=
      Matrix.le_iff.mp hloew
    have htr_nn : 0 ≤
        ((V : Matrix (Fin n) (Fin n) ℝ) *
          (α • XM⁻¹ + (1 - α) • YM⁻¹ - (α • XM + (1 - α) • YM)⁻¹)).trace :=
      trace_mul_nonneg_of_posSemidef hV hdiff_psd
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr_nn
    rw [selfAdjoint.inner_eq_trace_mul, selfAdjoint.inner_eq_trace_mul,
      selfAdjoint.inner_eq_trace_mul]
    change ((α • XM + (1 - α) • YM)⁻¹ * (V : Matrix (Fin n) (Fin n) ℝ)).trace ≤
      α * (XM⁻¹ * (V : Matrix (Fin n) (Fin n) ℝ)).trace +
        (1 - α) * (YM⁻¹ * (V : Matrix (Fin n) (Fin n) ℝ)).trace
    rw [Matrix.trace_mul_comm _ (V : Matrix (Fin n) (Fin n) ℝ),
      Matrix.trace_mul_comm XM⁻¹ (V : Matrix (Fin n) (Fin n) ℝ),
      Matrix.trace_mul_comm YM⁻¹ (V : Matrix (Fin n) (Fin n) ℝ)]
    linarith

/-- Proposition 51a: `kFCone (invSymMap n) = psdCone n`. -/
theorem kFCone_invSymMap (n : ℕ) : kFCone (invSymMap n) = psdCone n := by
  have h1 := congrArg dualCone (dualCone_kFCone_invSymMap n)
  rwa [dualCone_dualCone_eq_self (isCone_kFCone _) (isClosed_kFCone _) (convex_kFCone _),
    dualCone_psdCone_eq_self] at h1

/-- Proposition 51b: `invSymMap n` is `(psdCone n)`-closed. -/
theorem isKClosed_psdCone_invSymMap (n : ℕ) : IsKClosed (psdCone n) (invSymMap n) := by
  rw [isKClosed_iff, ← isSeqClosed_iff_isClosed]
  intro seq ⟨X, Y⟩ hp_epi hp_lim
  have hseq_mem : ∀ k, (seq k).1 ∈ pdCone n ∧
      (⟨((seq k).2 : Matrix (Fin n) (Fin n) ℝ) -
          (((seq k).1 : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ)⁻¹,
        ((seq k).2).2.sub
          (Matrix.isHermitian_iff_isSelfAdjoint.1
            (Matrix.PosDef.inv (mem_pdCone_iff.mp
              (mem_kEpigraph_extendFromDom_iff.mp (hp_epi k)).1)).isHermitian)⟩ :
          SymMatrix n) ∈ psdCone n := fun k ↦ by
    obtain ⟨hxk, hlek⟩ := mem_kEpigraph_extendFromDom_iff.mp (hp_epi k)
    exact ⟨hxk, coneLE_iff.mp hlek⟩
  have hX_psd : X ∈ psdCone n := by
    rw [← closure_pdCone n]
    exact mem_closure_of_tendsto ((continuous_fst.tendsto (X, Y)).comp hp_lim)
      (Filter.Eventually.of_forall fun k ↦ (hseq_mem k).1)
  have hX_pd : X ∈ pdCone n := by
    by_contra hnot
    have hv_ex : ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ⬝ᵥ (X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = 0 := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [mem_pdCone_iff, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨X.2, fun v hv ↦ ?_⟩
      have hnn : 0 ≤ star v ⬝ᵥ (X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v :=
        (mem_psdCone_iff.mp hX_psd).re_dotProduct_nonneg v
      exact lt_of_le_of_ne hnn (Ne.symm (by simpa using hall v hv))
    obtain ⟨v, hv_ne, hv_zero⟩ := hv_ex
    have hvv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
    let s : ℝ := Real.sqrt (v ⬝ᵥ v)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hvv_pos
    let u : Fin n → ℝ := s⁻¹ • v
    have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hs_pos.ne') hv_ne
    have huu : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hs2 : s * s = v ⬝ᵥ v := Real.mul_self_sqrt hvv_pos.le
      field_simp [hs_pos.ne']
      nlinarith [hs2]
    have huX_zero : u ⬝ᵥ (X : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = 0 := by
      simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hv_zero,
        mul_zero]
    let c : ℕ → ℝ := fun k ↦ u ⬝ᵥ ((seq k).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u
    have hc_pos : ∀ k, 0 < c k := fun k ↦ by
      simpa only [c, star_trivial] using
        (mem_pdCone_iff.mp (hseq_mem k).1).dotProduct_mulVec_pos hu_ne
    have hc_lim : Tendsto c atTop (𝓝 0) := by
      have hX_lim : Tendsto (fun k ↦ ((seq k).1 : Matrix (Fin n) (Fin n) ℝ)) atTop
          (𝓝 (X : Matrix (Fin n) (Fin n) ℝ)) :=
        (continuous_subtype_val.tendsto X).comp ((continuous_fst.tendsto (X, Y)).comp hp_lim)
      have hcont_quad : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ u ⬝ᵥ M *ᵥ u :=
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      dsimp only [c]
      rw [← huX_zero]
      exact (hcont_quad.tendsto (X : Matrix (Fin n) (Fin n) ℝ)).comp hX_lim
    have hY_lim : Tendsto (fun k ↦ u ⬝ᵥ ((seq k).2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) atTop
        (𝓝 (u ⬝ᵥ (Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u)) := by
      have hYm_lim : Tendsto (fun k ↦ ((seq k).2 : Matrix (Fin n) (Fin n) ℝ)) atTop
          (𝓝 (Y : Matrix (Fin n) (Fin n) ℝ)) :=
        (continuous_subtype_val.tendsto Y).comp ((continuous_snd.tendsto (X, Y)).comp hp_lim)
      have hcont_quad : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ u ⬝ᵥ M *ᵥ u :=
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      exact (hcont_quad.tendsto (Y : Matrix (Fin n) (Fin n) ℝ)).comp hYm_lim
    have hbound : ∀ k : ℕ,
        1 ≤ c k * (u ⬝ᵥ ((seq k).2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) := fun k ↦ by
      let Xk : Matrix (Fin n) (Fin n) ℝ := ((seq k).1 : Matrix (Fin n) (Fin n) ℝ)
      let wk : Fin n → ℝ := Xk⁻¹ *ᵥ u
      let zk : Fin n → ℝ := c k • wk - u
      have hXk_pd : Xk.PosDef := mem_pdCone_iff.mp (hseq_mem k).1
      have hXk_det : IsUnit Xk.det := hXk_pd.det_pos.ne'.isUnit
      have hXkw : Xk *ᵥ wk = u := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hXk_det, Matrix.one_mulVec]
      have hquad_nn : 0 ≤ zk ⬝ᵥ Xk *ᵥ zk := by
        simpa using hXk_pd.posSemidef.re_dotProduct_nonneg zk
      have hwXu : wk ⬝ᵥ Xk *ᵥ u = 1 := by
        rw [Matrix.dotProduct_mulVec]
        have hXkT : Xkᵀ = Xk := selfAdjoint.transpose_coe (seq k).1
        rw [← Matrix.mulVec_transpose, hXkT, hXkw, huu]
      have hquad_eq : zk ⬝ᵥ Xk *ᵥ zk = c k * (c k * (u ⬝ᵥ Xk⁻¹ *ᵥ u) - 1) := by
        have hXkz : Xk *ᵥ zk = c k • u - Xk *ᵥ u := by
          simp only [zk, Matrix.mulVec_sub, Matrix.mulVec_smul, hXkw]
        have hwk_u : wk ⬝ᵥ u = u ⬝ᵥ Xk⁻¹ *ᵥ u := dotProduct_comm wk u
        have hc_eq : u ⬝ᵥ Xk *ᵥ u = c k := rfl
        rw [hXkz, dotProduct_sub, sub_dotProduct, sub_dotProduct]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hwXu, huu, hc_eq, hwk_u]
        ring
      have h1_le_inv : 1 ≤ c k * (u ⬝ᵥ Xk⁻¹ *ᵥ u) := by
        have hprod_nn : 0 ≤ c k * (c k * (u ⬝ᵥ Xk⁻¹ *ᵥ u) - 1) := hquad_eq ▸ hquad_nn
        linarith [nonneg_of_mul_nonneg_right hprod_nn (hc_pos k)]
      have hinv_le_Y : u ⬝ᵥ Xk⁻¹ *ᵥ u ≤ u ⬝ᵥ ((seq k).2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u := by
        have hdiff_nn : 0 ≤
            star u ⬝ᵥ (((seq k).2 : Matrix (Fin n) (Fin n) ℝ) - Xk⁻¹) *ᵥ u :=
          (mem_psdCone_iff.mp (hseq_mem k).2).re_dotProduct_nonneg u
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff_nn
        exact hdiff_nn
      exact h1_le_inv.trans (mul_le_mul_of_nonneg_left hinv_le_Y (hc_pos k).le)
    have hprod_lim : Tendsto
        (fun k ↦ c k * (u ⬝ᵥ ((seq k).2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hc_lim.mul hY_lim
    have hle_zero := le_of_tendsto_of_tendsto tendsto_const_nhds hprod_lim
      (Filter.Eventually.of_forall hbound)
    linarith
  have hX_det : (X : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
    (mem_pdCone_iff.mp hX_pd).det_pos.ne'
  have hX_lim : Tendsto (fun k ↦ ((seq k).1 : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (X : Matrix (Fin n) (Fin n) ℝ)) :=
    (continuous_subtype_val.tendsto X).comp ((continuous_fst.tendsto (X, Y)).comp hp_lim)
  have hX_inv_lim : Tendsto (fun k ↦ ((seq k).1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) atTop
      (𝓝 (X : Matrix (Fin n) (Fin n) ℝ)⁻¹) :=
    (ContinuousAt.matrix_inv continuousAt_id hX_det).tendsto.comp hX_lim
  have hY_lim : Tendsto (fun k ↦ ((seq k).2 : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (Y : Matrix (Fin n) (Fin n) ℝ)) :=
    (continuous_subtype_val.tendsto Y).comp ((continuous_snd.tendsto (X, Y)).comp hp_lim)
  have hdiff_lim : Tendsto
      (fun k ↦ (⟨((seq k).2 : Matrix (Fin n) (Fin n) ℝ) -
          (((seq k).1 : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ)⁻¹,
        ((seq k).2).2.sub
          (Matrix.isHermitian_iff_isSelfAdjoint.1
            (Matrix.PosDef.inv (mem_pdCone_iff.mp (hseq_mem k).1)).isHermitian)⟩ :
          SymMatrix n)) atTop
      (𝓝 (⟨(Y : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)⁻¹,
        Y.2.sub
          (Matrix.isHermitian_iff_isSelfAdjoint.1
            (Matrix.PosDef.inv (mem_pdCone_iff.mp hX_pd)).isHermitian)⟩ :
          SymMatrix n)) :=
    tendsto_subtype_rng.mpr (hY_lim.sub hX_inv_lim)
  have hdiff_psd : (⟨(Y : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)⁻¹,
      Y.2.sub
        (Matrix.isHermitian_iff_isSelfAdjoint.1
          (Matrix.PosDef.inv (mem_pdCone_iff.mp hX_pd)).isHermitian)⟩ :
      SymMatrix n) ∈ psdCone n :=
    (isClosed_psdCone n).mem_of_tendsto hdiff_lim
      (Filter.Eventually.of_forall fun k ↦ (hseq_mem k).2)
  exact mem_kEpigraph_extendFromDom_iff.mpr ⟨hX_pd, coneLE_iff.mpr hdiff_psd⟩

/-- Proposition 51b: `invSymMap n` is `(psdCone n)`-closed and
`(psdCone n)`-convex. -/
theorem isKClosed_and_isKConvex_invSymMap (n : ℕ) :
    IsKClosed (psdCone n) (invSymMap n) ∧ IsKConvex (psdCone n) (invSymMap n) :=
  ⟨isKClosed_psdCone_invSymMap n,
    kFCone_invSymMap n ▸ isKConvex_kFCone (by rw [domMap_invSymMap]; exact convex_pdCone n)⟩

/-- Proposition 51a: `hatKFCone (invSymMap n) = psdCone n`. -/
theorem hatKFCone_invSymMap (n : ℕ) : hatKFCone (invSymMap n) = psdCone n := by
  refine Set.Subset.antisymm ?_ ?_
  · exact hatKFCone_subset (isCone_psdCone n) (isClosed_psdCone n) (convex_psdCone n)
      (isKClosed_and_isKConvex_invSymMap n).2 (isKClosed_and_isKConvex_invSymMap n).1
  · rw [← kFCone_invSymMap n]
    exact kFCone_subset_hatKFCone (invSymMap n)

/-- Proposition 51c:
`closedConvexHull ℝ (graphMap (invSymMap n)) = kEpigraph (psdCone n) (invSymMap n)`. -/
theorem closedConvexHull_graphMap_invSymMap (n : ℕ) :
    closedConvexHull ℝ (graphMap (invSymMap n)) = kEpigraph (psdCone n) (invSymMap n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : ({0} : Set (SymMatrix 0)) ×ˢ psdCone 0 ⊆
        closedConvexHull ℝ (graphMap (invSymMap 0)) := by
      rintro ⟨Z, V⟩ ⟨_, _⟩
      have h0 : (Z, V) = ((0 : SymMatrix 0), (0 : SymMatrix 0)) := Subsingleton.elim _ _
      have hzero_pd : (0 : SymMatrix 0) ∈ pdCone 0 :=
        (Subsingleton.elim (0 : SymMatrix 0) (symId 0)).symm ▸ symId_mem_pdCone 0
      rw [h0]
      refine subset_closedConvexHull (𝕜 := ℝ) (mem_graphMap_iff.mpr ?_)
      rw [invSymMap_apply_of_mem hzero_pd]
      exact congrArg (WithTop.some : SymMatrix 0 → WithTop (SymMatrix 0)) (Subsingleton.elim _ _)
    symm
    exact kEpigraph_eq_closedConvexHull_of_subset (isCone_psdCone 0) (isClosed_psdCone 0)
      (convex_psdCone 0) (isKClosed_and_isKConvex_invSymMap 0).2
      (isKClosed_and_isKConvex_invSymMap 0).1 hsub
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    symm
    refine (kEpigraph_eq_closedConvexHull_of_intrinsicInterior_rayWitness (isCone_psdCone n)
      (isClosed_psdCone n) (convex_psdCone n) (dualCone_psdCone_eq_self n).symm.subset
      (isProperMap_invSymMap n) (isKClosed_and_isKConvex_invSymMap n).2
      (isKClosed_and_isKConvex_invSymMap n).1 ?_).1
    intro U hU
    rw [intrinsicInterior_psdCone] at hU
    have hU_pd : (U : Matrix (Fin n) (Fin n) ℝ).PosDef := mem_pdCone_iff.mp hU
    let UInv : SymMatrix n := ⟨(U : Matrix (Fin n) (Fin n) ℝ)⁻¹,
      Matrix.isHermitian_iff_isSelfAdjoint.1 hU_pd.inv.isHermitian⟩
    let C : Set (SymMatrix n) := {Z : SymMatrix n | ∃ t : ℝ, 0 < t ∧ Z = t • UInv}
    have hC_ne : C.Nonempty := ⟨UInv, 1, zero_lt_one, (one_smul ℝ UInv).symm⟩
    have hC_conv : Convex ℝ C := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, ?_, ?_⟩
      · rcases ha.eq_or_lt with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simpa using ht₂
        · rcases hb.eq_or_lt with rfl | hb_pos
          · rw [add_zero] at hab; subst hab; simpa using ht₁
          · positivity
      · module
    have hC_sub : C ⊆ domMap (invSymMap n) := by
      rintro Z ⟨t, ht, rfl⟩
      rw [domMap_invSymMap, mem_pdCone_iff]
      exact hU_pd.inv.smul ht
    have hC_ray : ∀ Z ∈ C, ∃ s : ℝ, 0 ≤ s ∧
        invSymMap n Z = ((s • U : SymMatrix n) : WithTop (SymMatrix n)) := by
      rintro Z ⟨t, ht, rfl⟩
      have hZ_pd : t • UInv ∈ pdCone n := (domMap_invSymMap n) ▸ hC_sub ⟨t, ht, rfl⟩
      refine ⟨t⁻¹, (inv_pos.mpr ht).le, ?_⟩
      rw [invSymMap_apply_of_mem hZ_pd, WithTop.coe_inj]
      ext i j
      have hmul_id : ((t • UInv : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) *
          ((t⁻¹ • U : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        rw [SetLike.val_smul, SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ ht.ne', one_smul]
        exact Matrix.nonsing_inv_mul _ hU_pd.det_pos.ne'.isUnit
      exact congrFun (congrFun (Matrix.inv_eq_right_inv hmul_id) i) j
    have hno_maj : ¬ HasAffineMajorantOn C
        (scalarize U (invSymMap n) + VariationalAnalysis.charIndicator C) := by
      intro hmaj
      obtain ⟨A, β, hle⟩ := hasAffineMajorantOn_iff_exists_inner.mp hmaj
      have hU_ne : U ≠ 0 := by
        intro hU0
        have htr := hU_pd.trace_pos
        simp [hU0] at htr
      have hU_norm : 0 < ‖U‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hU_ne)
      let M : ℝ := |inner ℝ A UInv| + |β| + 1
      have hM_pos : 0 < M := by positivity
      let t : ℝ := min 1 (‖U‖ ^ 2 / M)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hU_norm hM_pos)
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_le_div : t ≤ ‖U‖ ^ 2 / M := min_le_right _ _
      have htZ : t • UInv ∈ C := ⟨t, ht_pos, rfl⟩
      have hZ_pd : t • UInv ∈ pdCone n := (domMap_invSymMap n) ▸ hC_sub htZ
      obtain ⟨s, _, hs_eq⟩ := hC_ray (t • UInv) htZ
      have hs_inv : s • U = t⁻¹ • U := by
        rw [invSymMap_apply_of_mem hZ_pd, WithTop.coe_inj] at hs_eq
        rw [← hs_eq]
        ext i j
        have hmul_id : ((t • UInv : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) *
            ((t⁻¹ • U : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
          rw [SetLike.val_smul, SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_inv_cancel₀ ht_pos.ne', one_smul]
          exact Matrix.nonsing_inv_mul _ hU_pd.det_pos.ne'.isUnit
        exact congrFun (congrFun (Matrix.inv_eq_right_inv hmul_id) i) j
      have hZ_val : invSymMap n (t • UInv) = ((t⁻¹ • U : SymMatrix n) : WithTop (SymMatrix n)) := by
        rw [hs_eq, hs_inv]
      have hineq := hle (t • UInv) htZ
      simp only [Pi.add_apply, VariationalAnalysis.charIndicator_of_mem htZ, add_zero] at hineq
      rw [scalarize_of_eq_coe hZ_val, EReal.coe_le_coe_iff, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq] at hineq
      have hM_le : M ≤ t⁻¹ * ‖U‖ ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀ ht_pos, mul_comm]
        exact (mul_le_mul_of_nonneg_right ht_le_div hM_pos.le).trans_eq
          (div_mul_cancel₀ _ hM_pos.ne')
      have hrhs_lt : t * inner ℝ A UInv + β < M := by
        have h1 : t * inner ℝ A UInv ≤ |inner ℝ A UInv| := by
          calc t * inner ℝ A UInv ≤ |t * inner ℝ A UInv| := le_abs_self _
            _ = t * |inner ℝ A UInv| := by rw [abs_mul, abs_of_pos ht_pos]
            _ ≤ 1 * |inner ℝ A UInv| := mul_le_mul_of_nonneg_right ht_le_one (abs_nonneg _)
            _ = |inner ℝ A UInv| := one_mul _
        linarith [le_abs_self β]
      linarith
    exact ⟨C, hC_ne, hC_conv, hC_sub, hC_ray, hno_maj⟩

end InverseMatrixMap

/-! ### Section 4.4.4: Entry-wise convex functions -/

section EntrywiseConvex

/-- The entry-wise linear combination map `F(x) = ∑ i : Fin m, f i x • b i` into `E₂`. -/
def entrywiseFun {E₁ E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂] {m : ℕ}
    (b : Fin m → E₂) (f : Fin m → E₁ → ℝ) (x : E₁) : E₂ :=
  ∑ i : Fin m, f i x • b i

lemma entrywiseFun_def {E₁ E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂] {m : ℕ}
    (b : Fin m → E₂) (f : Fin m → E₁ → ℝ) :
    entrywiseFun b f = fun x ↦ ∑ i : Fin m, f i x • b i := by rfl

@[simp, grind =] lemma entrywiseFun_apply {E₁ E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂]
    {m : ℕ} (b : Fin m → E₂) (f : Fin m → E₁ → ℝ) (x : E₁) :
    entrywiseFun b f x = ∑ i : Fin m, f i x • b i := by rfl

/-- The intersection `C_i = ⋂_{j ≠ i} argmin f_j` of global minimizers of the remaining
components (`main.tex` line 1732). -/
def entrywiseArgminInter {E₁ : Type*} {m : ℕ} (f : Fin m → E₁ → ℝ) (i : Fin m) : Set E₁ :=
  {x : E₁ | ∀ j : Fin m, j ≠ i → IsMinOn (f j) Set.univ x}

lemma entrywiseArgminInter_def {E₁ : Type*} {m : ℕ} (f : Fin m → E₁ → ℝ) (i : Fin m) :
    entrywiseArgminInter f i =
      {x : E₁ | ∀ j : Fin m, j ≠ i → IsMinOn (f j) Set.univ x} := by rfl

@[simp, grind =] lemma mem_entrywiseArgminInter_iff {E₁ : Type*} {m : ℕ}
    {f : Fin m → E₁ → ℝ} {i : Fin m} {x : E₁} :
    x ∈ entrywiseArgminInter f i ↔ ∀ j : Fin m, j ≠ i → ∀ z : E₁, f j x ≤ f j z := by
  simp [entrywiseArgminInter, isMinOn_iff]

/-- Section 4.4.4a: `liftTotal (entrywiseFun b f)` is `(coneHull (Set.range b))`-convex when
each `f i` is convex on `Set.univ`. -/
theorem isKConvex_entrywiseFun {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {m : ℕ} (b : Fin m → E₂) {f : Fin m → E₁ → ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) :
    IsKConvex (coneHull (Set.range b)) (liftTotal (entrywiseFun b f)) := by
  by_cases hE₁ : Nonempty E₁
  · rw [isKConvex_iff_secant (isCone_coneHull _) (isProperMap_liftTotal _)]
    refine ⟨convex_coneHull _, by simp [convex_univ], fun x y yx yy hyx hyy α hα ↦ ?_⟩
    simp only [liftTotal_apply, WithTop.coe_inj] at hyx hyy
    subst hyx hyy
    refine ⟨entrywiseFun b f (α • x + (1 - α) • y), liftTotal_apply _ _, coneLE_iff.mpr ?_⟩
    have hdiff : α • entrywiseFun b f x + (1 - α) • entrywiseFun b f y -
        entrywiseFun b f (α • x + (1 - α) • y) =
        ∑ i : Fin m, (α * f i x + (1 - α) * f i y - f i (α • x + (1 - α) • y)) • b i := by
      simp only [entrywiseFun_apply, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, sub_smul, add_smul]
    rw [hdiff, coneHull_def]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hle := (hf i).2 (Set.mem_univ x) (Set.mem_univ y) hα.1.le (sub_nonneg.mpr hα.2.le)
      (add_sub_cancel α 1)
    simp only [smul_eq_mul] at hle
    exact PointedCone.smul_mem _ (sub_nonneg.mpr hle)
      (PointedCone.subset_hull (Set.mem_range_self i))
  · rw [isKConvex_iff]
    intro ⟨x, _⟩ _
    exact (hE₁ ⟨x⟩).elim

/-- Section 4.4.4a: `liftTotal (entrywiseFun b f)` is `(coneHull (Set.range b))`-closed on
finite-dimensional normed spaces. -/
theorem isKClosed_entrywiseFun {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {m : ℕ} (b : Fin m → E₂) {f : Fin m → E₁ → ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) :
    IsKClosed (coneHull (Set.range b)) (liftTotal (entrywiseFun b f)) := by
  have hf_cont : ∀ i : Fin m, Continuous (f i) := fun i ↦
    continuousOn_univ.mp ((hf i).continuousOn isOpen_univ)
  have hF_cont : Continuous (entrywiseFun b f) := by
    have hEq : entrywiseFun b f = ∑ i : Fin m, fun x ↦ f i x • b i := by
      ext x; simp
    rw [hEq]
    exact Finset.sum_induction _ (fun g : E₁ → E₂ ↦ Continuous g)
      (fun _ _ ha hb ↦ ha.add hb) continuous_const fun i _ ↦ (hf_cont i).smul continuous_const
  exact isKClosed_liftTotal_of_continuous (isClosed_coneHull_of_finite (Set.finite_range b))
    hF_cont

/-- Section 4.4.4a (`main.tex` line 1730): `liftTotal (entrywiseFun b f)` is both
`(coneHull (Set.range b))`-convex and `(coneHull (Set.range b))`-closed. -/
theorem isKConvex_and_isKClosed_entrywiseFun {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {m : ℕ} (b : Fin m → E₂) {f : Fin m → E₁ → ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) :
    IsKConvex (coneHull (Set.range b)) (liftTotal (entrywiseFun b f)) ∧
      IsKClosed (coneHull (Set.range b)) (liftTotal (entrywiseFun b f)) :=
  ⟨isKConvex_entrywiseFun b hf, isKClosed_entrywiseFun b hf⟩

/-- Section 4.4.4b (`main.tex` line 1731):
`coneHull (Set.range b) ⊆ dualCone (coneHull (Set.range b))` if and only if
`0 ≤ inner ℝ (b i) (b j)` for all `i, j : Fin m`. -/
theorem coneHull_range_subset_dualCone_iff {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] {m : ℕ} (b : Fin m → E₂) :
    coneHull (Set.range b) ⊆ dualCone (coneHull (Set.range b)) ↔
      ∀ i j : Fin m, 0 ≤ inner ℝ (b i) (b j) := by
  rw [coneHull_le_iff (isCone_dualCone _) (convex_dualCone _)]
  refine ⟨fun h i j ↦ mem_dualCone_iff.mp (h (Set.mem_range_self j)) (b i)
      (subset_coneHull _ (Set.mem_range_self i)), fun h _ ⟨j, hj⟩ ↦ ?_⟩
  subst hj
  rw [mem_dualCone_iff]
  intro y hy
  rw [coneHull_def, SetLike.mem_coe, PointedCone.mem_hull_set] at hy
  obtain ⟨c, hc_sub, hc_nn, rfl⟩ := hy
  rw [Finsupp.sum]
  refine Finset.sum_induction (fun x ↦ c x • x) (fun z : E₂ ↦ 0 ≤ inner ℝ z (b j))
    (fun _ _ h1 h2 ↦ by rw [inner_add_left]; exact add_nonneg h1 h2) (by simp) fun x hx ↦ ?_
  rw [real_inner_smul_left]
  obtain ⟨i, hi⟩ := hc_sub hx
  rw [← hi]
  exact mul_nonneg (hc_nn (b i)) (h i j)

/-- Section 4.4.4c (`main.tex` line 1732): if each `f i : E₁ → ℝ` is convex, each
`C i = entrywiseArgminInter f i` is nonempty, and `f i` has no affine majorant on `C i`, then
`kEpigraph (coneHull (Set.range b)) (liftTotal (entrywiseFun b f)) =`
`closedConvexHull ℝ (graphMap (liftTotal (entrywiseFun b f)))`. -/
theorem kEpigraph_eq_closedConvexHull_entrywiseFun {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {m : ℕ} (b : Fin m → E₂) {f : Fin m → E₁ → ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i))
    (hC_ne : ∀ i : Fin m, (entrywiseArgminInter f i).Nonempty)
    (hno_maj : ∀ i : Fin m, ¬ HasAffineMajorantOn (entrywiseArgminInter f i)
      (fun x ↦ (f i x : EReal))) :
    kEpigraph (coneHull (Set.range b)) (liftTotal (entrywiseFun b f)) =
      closedConvexHull ℝ (graphMap (liftTotal (entrywiseFun b f))) := by
  set K : Set E₂ := coneHull (Set.range b)
  set F : E₁ → WithTop E₂ := liftTotal (entrywiseFun b f)
  have hK_cone : IsCone K := isCone_coneHull _
  have hK_cl : IsClosed K := isClosed_coneHull_of_finite (Set.finite_range b)
  have hK_conv : Convex ℝ K := convex_coneHull _
  have hF_prop : IsProperMap F := isProperMap_liftTotal _
  have hF_conv : IsKConvex K F := isKConvex_entrywiseFun b hf
  have hF_cl : IsKClosed K F := isKClosed_entrywiseFun b hf
  refine (kEpigraph_eq_closedConvexHull_iff hK_cone hK_cl hK_conv hF_prop hF_conv hF_cl).mpr ?_
  have hsub_upper : K ⊆ kUpperFCone F := by
    rw [show K = coneHull (Set.range b) from rfl,
      coneHull_le_iff (isCone_kUpperFCone hF_prop) (convex_kUpperFCone F)]
    rintro _ ⟨i, rfl⟩
    rw [mem_kUpperFCone_iff]
    set C : Set E₁ := entrywiseArgminInter f i
    obtain ⟨x₀, hx₀⟩ := hC_ne i
    have hf_cont : ∀ j : Fin m, Continuous (f j) := fun j ↦
      continuousOn_univ.mp ((hf j).continuousOn isOpen_univ)
    have hC_cl : IsClosed C := by
      have hEq : C = ⋂ (j : Fin m) (_ : j ≠ i) (z : E₁), {x : E₁ | f j x ≤ f j z} := by
        ext x
        simp [C]
      rw [hEq]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun z ↦
        isClosed_le (hf_cont j) continuous_const
    have hC_conv : Convex ℝ C := by
      intro x hx y hy a b ha hb hab
      rw [mem_entrywiseArgminInter_iff] at hx hy ⊢
      intro j hji z
      have hcvx := (hf j).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hcvx
      calc f j (a • x + b • y) ≤ a * f j x + b * f j y := hcvx
        _ ≤ a * f j z + b * f j z :=
          add_le_add (mul_le_mul_of_nonneg_left (hx j hji z) ha)
            (mul_le_mul_of_nonneg_left (hy j hji z) hb)
        _ = f j z := by linear_combination f j z * hab
    let g : E₁ → EReal := fun x ↦ (f i x : EReal) + VariationalAnalysis.charIndicator C x
    have hg_ne_bot : ∀ x, g x ≠ ⊥ := fun x ↦ by
      by_cases hx : x ∈ C
      · simp [g, VariationalAnalysis.charIndicator_of_mem hx]
      · simp [g, VariationalAnalysis.charIndicator_of_notMem hx]
    have hg_dom : effDom g = C := by
      ext x
      rw [mem_effDom_iff]
      by_cases hx : x ∈ C
      · simp [g, EReal.coe_lt_top, hx]
      · simp [g, hx]
    have hg_gam0 : g ∈ gamma0Set E₁ := by
      refine mem_gamma0Set_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_iff.mpr
        ⟨⟨x₀, by rw [hg_dom]; exact hx₀⟩, hg_ne_bot⟩, ?_⟩, ?_⟩
      · rw [isConvexFun_iff_convexOn_toReal hg_ne_bot, hg_dom]
        refine ⟨hC_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
        have hxy : a • x + b • y ∈ C := hC_conv hx hy ha hb hab
        simp only [g, VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hy,
          VariationalAnalysis.charIndicator_of_mem hxy, add_zero, EReal.toReal_coe]
        exact (hf i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      · rw [isClosedFun_def]
        have hEq_epi : epigraph g = {p : E₁ × ℝ | f i p.1 ≤ p.2} ∩ (C ×ˢ Set.univ) := by
          ext ⟨x, r⟩
          simp only [mem_epigraph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
            Set.mem_univ, and_true, g]
          by_cases hx : x ∈ C
          · simp [hx]
          · simp [hx]
        rw [hEq_epi]
        exact (isClosed_le ((hf_cont i).comp continuous_fst) continuous_snd).inter
          (hC_cl.prod isClosed_univ)
    have hg_nomaj : ¬ HasAffineMajorantOn (effDom g) g := by
      rw [hg_dom]
      intro hmaj
      apply hno_maj i
      rw [hasAffineMajorantOn_iff] at hmaj ⊢
      obtain ⟨φ, hφ⟩ := hmaj
      refine ⟨φ, isAffineMajorantOn_iff.mpr fun x hx ↦ ?_⟩
      have hle := isAffineMajorantOn_iff.mp hφ x hx
      dsimp only [g] at hle
      rwa [VariationalAnalysis.charIndicator_of_mem hx, add_zero] at hle
    have hg_epi : epigraph g = closedConvexHull ℝ (graphEReal g) :=
      (epigraph_eq_closedConvexHull_graphEReal_iff hg_gam0).mpr hg_nomaj
    let v₀ : E₂ := ∑ j ∈ Finset.univ.erase i, f j x₀ • b j
    have hF_on_C : ∀ x ∈ C, entrywiseFun b f x = f i x • b i + v₀ := fun x hx ↦ by
      rw [entrywiseFun_apply, ← Finset.add_sum_erase Finset.univ (fun j ↦ f j x • b j)
        (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have h1 : f j x ≤ f j x₀ := (mem_entrywiseArgminInter_iff.mp hx) j hji x₀
      have h2 : f j x₀ ≤ f j x := (mem_entrywiseArgminInter_iff.mp hx₀) j hji x
      rw [le_antisymm h1 h2]
    let ΨL : (E₁ × ℝ) →L[ℝ] (E₁ × E₂) :=
      ContinuousLinearMap.fst ℝ E₁ ℝ |>.prod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i) |>.comp (ContinuousLinearMap.snd ℝ E₁ ℝ))
    let Ψ : (E₁ × ℝ) →ᵃ[ℝ] (E₁ × E₂) :=
      ΨL.toLinearMap.toAffineMap + AffineMap.const ℝ (E₁ × ℝ) (0, v₀)
    have hΨ_apply : ∀ p : E₁ × ℝ, Ψ p = (p.1, p.2 • b i + v₀) := fun p ↦ by
      simp [Ψ, ΨL]
    have hΨ_cont : Continuous Ψ := ΨL.continuous.add continuous_const
    have hΨ_gr : Ψ '' graphEReal g ⊆ graphMap F := by
      rintro _ ⟨⟨x, r⟩, hxr, rfl⟩
      rw [mem_graphEReal_iff] at hxr
      have hxC : x ∈ C := by
        rw [← hg_dom, mem_effDom_iff, hxr]
        exact EReal.coe_lt_top r
      have hfr : f i x = r := by
        have hcoe : ((f i x : ℝ) : EReal) = (r : EReal) := by
          simpa [g, VariationalAnalysis.charIndicator_of_mem hxC] using hxr
        exact EReal.coe_eq_coe_iff.mp hcoe
      rw [hΨ_apply, mem_graphMap_iff]
      dsimp only [F]
      rw [liftTotal_apply, WithTop.coe_inj, hF_on_C x hxC, hfr]
    have hΨ_clco : Ψ '' closedConvexHull ℝ (graphEReal g) ⊆ closedConvexHull ℝ (graphMap F) := by
      rintro _ ⟨p, hp, rfl⟩
      have hsub_pre : graphEReal g ⊆ Ψ ⁻¹' closedConvexHull ℝ (graphMap F) := fun q hq ↦
        subset_closedConvexHull (𝕜 := ℝ) (hΨ_gr ⟨q, hq, rfl⟩)
      have hconv_pre : Convex ℝ (Ψ ⁻¹' closedConvexHull ℝ (graphMap F)) :=
        convex_closedConvexHull.affine_preimage Ψ
      have hcl_pre : IsClosed (Ψ ⁻¹' closedConvexHull ℝ (graphMap F)) :=
        isClosed_closedConvexHull.preimage hΨ_cont
      exact closedConvexHull_min hsub_pre hconv_pre hcl_pre hp
    have hray : ∀ t : ℝ, 0 ≤ t →
        (x₀, entrywiseFun b f x₀) + t • ((0 : E₁), b i) ∈ closedConvexHull ℝ (graphMap F) := by
      intro t ht
      have hpt_epi : (x₀, f i x₀ + t) ∈ epigraph g := by
        rw [mem_epigraph_iff]
        dsimp only [g]
        rw [VariationalAnalysis.charIndicator_of_mem hx₀, add_zero, EReal.coe_le_coe_iff]
        linarith
      have hmem := hΨ_clco ⟨(x₀, f i x₀ + t), hg_epi ▸ hpt_epi, rfl⟩
      have hEq : Ψ (x₀, f i x₀ + t) = (x₀, entrywiseFun b f x₀) + t • ((0 : E₁), b i) := by
        rw [hΨ_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hF_on_C x₀ hx₀, add_smul]
        ext <;> simp [add_assoc, add_comm]
      rwa [← hEq]
    refine mem_horizonCone_iff_seq.mpr
      ⟨fun k ↦ 1 / ((k : ℝ) + 1),
        fun k ↦ (x₀, entrywiseFun b f x₀) + ((k : ℝ) + 1) • ((0 : E₁), b i),
        fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
        fun k ↦ hray ((k : ℝ) + 1) (by positivity), ?_⟩
    have hrewrite : (fun k : ℕ ↦
        (1 / ((k : ℝ) + 1)) • ((x₀, entrywiseFun b f x₀) + ((k : ℝ) + 1) • ((0 : E₁), b i))) =
        fun k : ℕ ↦ ((1 / ((k : ℝ) + 1)) • x₀,
          (1 / ((k : ℝ) + 1)) • entrywiseFun b f x₀ + b i) := by
      ext k <;> simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
        smul_add, smul_smul]
      simp [inv_mul_cancel₀ (by positivity : ((k : ℝ) + 1) ≠ 0)]
    rw [hrewrite]
    have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact Tendsto.prodMk_nhds (by simpa using ht0.smul_const x₀)
      (by simpa using (ht0.smul_const (entrywiseFun b f x₀)).add (tendsto_const_nhds (x := b i)))
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  subst hx
  exact mem_kUpperFCone_iff.mp (hsub_upper hy)

end EntrywiseConvex

end Papers.arxiv_2107_00117

end
