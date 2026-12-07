module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.HorizonCharacterization
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix Mappings (Sections 4.4.1–4.4.2)

This module formalizes symmetric-matrix cones and the first two matrix-mapping examples from
Section 4.4 (lines 1579–1663) of `arXiv:2107.00117v1` under standard Lean axioms
(Sections 4.4.3–4.4.4 are formalized in `InverseAndEntrywise`):

1. **Gram-matrix map** (Section 4.4.1): $F(X) = \frac{1}{2} X X^T$ on
   $\mathbb{R}^{n \times m}$ (with tacit positive dimension `0 < m`, matching $X_i =
   [x_i, 0, \dots, 0] \in \mathbb{R}^{n \times m}$ at `main.tex:1608`), showing $\hat{K}_F = K_F =
   \mathbb{S}^n_+ = \mathrm{co}(\mathrm{rge}\, F)$ (and $\mathbb{S}^n_+ = \mathrm{rge}\, F$ when
   $m = n$), $\mathbb{S}^n_+$-convexity and $\mathbb{S}^n_+$-closedness, and
   $\overline{\mathrm{conv}}(\mathrm{gph}\, F) = \mathbb{S}^n_+\text{-}\mathrm{epi}\, F$.
2. **Squared matrix mapping** (Section 4.4.2): $F(X) = X^2$ on $\mathbb{S}^n$,
   showing $\hat{K}_F = K_F = \mathbb{S}^n_+ = \mathrm{rge}\, F$, $\mathbb{S}^n_+$-convexity and
   $\mathbb{S}^n_+$-closedness, and $\overline{\mathrm{conv}}(\mathrm{gph}\, F) =
   \mathbb{S}^n_+\text{-}\mathrm{epi}\, F$.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Symmetric matrices, the PSD cone $\mathbb{S}^n_+$, and the PD cone $\mathbb{S}^n_{++}$ -/

section SymmetricCones

/-- The space $\mathbb{S}^n$ of $n \times n$ real symmetric matrices equipped with the Frobenius
inner product. -/
abbrev SymMatrix (n : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- The positive-semidefinite cone $\mathbb{S}^n_+ \subseteq \mathbb{S}^n$. -/
def psdCone (n : ℕ) : Set (SymMatrix n) :=
  {A : SymMatrix n | (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef}

/-- Definitional equality for `psdCone`. -/
lemma psdCone_def (n : ℕ) :
    psdCone n = {A : SymMatrix n | (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef} := by rfl

/-- Membership in `psdCone n`. -/
@[simp, grind =]
lemma mem_psdCone_iff {n : ℕ} {A : SymMatrix n} :
    A ∈ psdCone n ↔ (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by rfl

/-- The positive-definite cone $\mathbb{S}^n_{++} \subseteq \mathbb{S}^n$. -/
def pdCone (n : ℕ) : Set (SymMatrix n) :=
  {A : SymMatrix n | (A : Matrix (Fin n) (Fin n) ℝ).PosDef}

/-- Definitional equality for `pdCone`. -/
lemma pdCone_def (n : ℕ) :
    pdCone n = {A : SymMatrix n | (A : Matrix (Fin n) (Fin n) ℝ).PosDef} := by rfl

/-- Membership in `pdCone n`. -/
@[simp, grind =]
lemma mem_pdCone_iff {n : ℕ} {A : SymMatrix n} :
    A ∈ pdCone n ↔ (A : Matrix (Fin n) (Fin n) ℝ).PosDef := by rfl

/-- The identity matrix as an element of `SymMatrix n`. -/
private def symId (n : ℕ) : SymMatrix n := ⟨1, IsSelfAdjoint.one _⟩

private lemma symId_mem_pdCone (n : ℕ) : symId n ∈ pdCone n := by
  simpa [symId] using Matrix.PosDef.one (R := ℝ) (n := Fin n)

/-- Rank-one symmetric outer product `u uᵀ` in `SymMatrix n`. -/
private def rankOneSym {n : ℕ} (u : Fin n → ℝ) : SymMatrix n :=
  ⟨Matrix.vecMulVec u u, Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp [Matrix.vecMulVec_apply, mul_comm]⟩

private lemma coe_rankOneSym {n : ℕ} (u : Fin n → ℝ) :
    ((rankOneSym u : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) = Matrix.vecMulVec u u := rfl

private lemma rankOneSym_mem_psdCone {n : ℕ} (u : Fin n → ℝ) :
    rankOneSym u ∈ psdCone n := by
  rw [mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(rankOneSym u).2, fun x ↦ ?_⟩
  have hval : star x ⬝ᵥ (rankOneSym u : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = (x ⬝ᵥ u) ^ 2 := by
    rw [coe_rankOneSym]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval]
  positivity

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

/-- `psdCone n` is a cone. -/
theorem isCone_psdCone (n : ℕ) : IsCone (psdCone n) := by
  refine isCone_iff.mpr ⟨⟨0, by simp [Matrix.PosSemidef.zero]⟩, fun A hA t ht ↦ ?_⟩
  rw [mem_psdCone_iff] at hA ⊢
  exact hA.smul ht

/-- `psdCone n` is closed in `SymMatrix n`. -/
theorem isClosed_psdCone (n : ℕ) : IsClosed (psdCone n) :=
  isClosed_setOfPred_posSemidef.preimage continuous_subtype_val

/-- `psdCone n` is convex. -/
theorem convex_psdCone (n : ℕ) : Convex ℝ (psdCone n) := by
  intro A hA B hB a b ha hb _
  rw [mem_psdCone_iff] at hA hB ⊢
  exact (hA.smul ha).add (hB.smul hb)

/-- `psdCone n` is a pointed cone. -/
theorem isPointedCone_psdCone (n : ℕ) : IsPointedCone (psdCone n) := by
  refine isPointedCone_iff.mpr ⟨isCone_psdCone n, ?_⟩
  ext A
  simp only [Set.mem_inter_iff, Set.mem_neg, mem_psdCone_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hA, hneg⟩ ↦ Subtype.ext ?_,
    fun h ↦ by subst h; simp [Matrix.PosSemidef.zero]⟩
  have heig : hA.isHermitian.eigenvalues = 0 := by
    ext i
    rw [Pi.zero_apply]
    have hnonneg : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    have hq := hneg.re_dotProduct_nonneg (hA.isHermitian.eigenvectorBasis i)
    have hdiag : RCLike.re (star (⇑(hA.isHermitian.eigenvectorBasis i)) ⬝ᵥ
        (((-A : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          ⇑(hA.isHermitian.eigenvectorBasis i))) =
        -hA.isHermitian.eigenvalues i := by
      have hev := hA.isHermitian.eigenvalues_eq i
      simp only [Submodule.coe_neg, Matrix.neg_mulVec, dotProduct_neg, map_neg] at hev ⊢
      linarith
    linarith
  exact hA.isHermitian.eigenvalues_eq_zero_iff.mp heig

private lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  have hsqrt_symm : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian.eq
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    nth_rw 1 [← hsqrt_symm]
    exact hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  exact hsand.trace_nonneg

/-- The PSD cone $\mathbb{S}^n_+$ is self-dual with respect to the Frobenius inner product. -/
theorem dualCone_psdCone_eq_self (n : ℕ) : dualCone (psdCone n) = psdCone n := by
  ext V
  rw [mem_dualCone_iff, mem_psdCone_iff]
  refine ⟨fun hV ↦ ?_, fun hV A hA ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨V.2, fun x ↦ ?_⟩
    simpa only [star_trivial, inner_rankOneSym] using hV (rankOneSym x) (rankOneSym_mem_psdCone x)
  · rw [selfAdjoint.inner_eq_trace_mul]
    exact trace_mul_nonneg_of_posSemidef hV hA

/-- `pdCone n` is open in `SymMatrix n`. -/
theorem isOpen_pdCone (n : ℕ) : IsOpen (pdCone n) :=
  TauCeti.isOpen_posDefMatrix n

/-- The closure of `pdCone n` in `SymMatrix n` is `psdCone n`. -/
theorem closure_pdCone (n : ℕ) : closure (pdCone n) = psdCone n :=
  TauCeti.closure_posDefMatrix n

/-- `pdCone n` is convex. -/
theorem convex_pdCone (n : ℕ) : Convex ℝ (pdCone n) := by
  intro A hA B hB a b ha hb hab
  rw [mem_pdCone_iff] at hA hB ⊢
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hB
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hA
    · exact (hA.smul ha_pos).add (hB.smul hb_pos)

/-- The interior of `psdCone n` in `SymMatrix n` is `pdCone n`. -/
theorem interior_psdCone (n : ℕ) : interior (psdCone n) = pdCone n := by
  have hne : (interior (pdCone n)).Nonempty := by
    rw [(isOpen_pdCone n).interior_eq]
    exact ⟨symId n, symId_mem_pdCone n⟩
  rw [← closure_pdCone n, (convex_pdCone n).interior_closure_eq_interior_of_nonempty_interior hne,
    (isOpen_pdCone n).interior_eq]

/-- The relative interior of `psdCone n` in `SymMatrix n` is `pdCone n`. -/
theorem intrinsicInterior_psdCone (n : ℕ) : intrinsicInterior ℝ (psdCone n) = pdCone n := by
  have haff : affineSpan ℝ (psdCone n) = ⊤ := by
    refine affineSpan_eq_top_of_nonempty_interior ⟨symId n, ?_⟩
    have hsub : pdCone n ⊆ convexHull ℝ (psdCone n) :=
      Set.Subset.trans (fun _ h ↦ h.posSemidef) (subset_convexHull ℝ (psdCone n))
    exact interior_mono hsub ((isOpen_pdCone n).interior_eq.symm ▸ symId_mem_pdCone n)
  refine Set.Subset.antisymm ?_ ((interior_psdCone n) ▸ interior_subset_intrinsicInterior)
  intro A hA
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hA
  rw [← interior_psdCone n, mem_interior]
  rw [mem_interior] at hy
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := hy
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU_open
  refine ⟨V, fun z hz ↦ ?_, hV_open, ?_⟩
  · have hz_aff : z ∈ affineSpan ℝ (psdCone n) := by rw [haff]; trivial
    have hz_U : (⟨z, hz_aff⟩ : affineSpan ℝ (psdCone n)) ∈ U := by
      rw [← hV_eq]
      exact hz
    exact hU_sub hz_U
  · rw [← hV_eq] at hyU
    exact hyU

end SymmetricCones

/-! ### Section 4.4.1: The Gram-matrix mapping $F(X) = \frac{1}{2} X X^T$ -/

section GramMatrixMap

/-- The Gram-matrix mapping $F(X) = \frac{1}{2} X X^T$. -/
def gmfMap (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) : SymMatrix n :=
  ⟨(1 / 2 : ℝ) • (X * Xᵀ), by
    change star ((1 / 2 : ℝ) • (X * Xᵀ)) = (1 / 2 : ℝ) • (X * Xᵀ)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, star_trivial]⟩

lemma gmfMap_def (n m : ℕ) :
    gmfMap n m = fun X ↦ ⟨(1 / 2 : ℝ) • (X * Xᵀ), by
      change star ((1 / 2 : ℝ) • (X * Xᵀ)) = (1 / 2 : ℝ) • (X * Xᵀ)
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, star_trivial]⟩ := by
  rfl

@[simp, grind =]
lemma coe_gmfMap (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) :
    ((gmfMap n m X : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) = (1 / 2 : ℝ) • (X * Xᵀ) := by
  rfl

private lemma gmfMap_neg (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) :
    gmfMap n m (-X) = gmfMap n m X := by
  ext i j
  simp [Matrix.transpose_neg]

private lemma continuous_gmfMap (n m : ℕ) : Continuous (gmfMap n m) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun X : Matrix (Fin n) (Fin m) ℝ ↦ (1 / 2 : ℝ) • (X * Xᵀ)
  exact (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin m) ℝ ↦ (1 / 2 : ℝ)).smul
    ((continuous_id : Continuous (fun X : Matrix (Fin n) (Fin m) ℝ ↦ X)).matrix_mul
      (continuous_id : Continuous (fun X : Matrix (Fin n) (Fin m) ℝ ↦ X)).matrix_transpose)

private lemma gmf_secant_identity {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    α • (X * Xᵀ) + (1 - α) • (Y * Yᵀ) -
        (α • X + (1 - α) • Y) * (α • X + (1 - α) • Y)ᵀ =
      (α * (1 - α)) • ((X - Y) * (X - Y)ᵀ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma isKClosed_psdCone_gmfMap (n m : ℕ) :
    IsKClosed (psdCone n) (liftTotal (gmfMap n m)) :=
  isKClosed_liftTotal_of_continuous (isClosed_psdCone n) (continuous_gmfMap n m)

private lemma dualCone_kFCone_gmfMap {n m : ℕ} (hm : 0 < m) :
    dualCone (kFCone (liftTotal (gmfMap n m))) = psdCone n := by
  rw [dualCone_kFCone_eq (by simp [convex_univ])]
  ext V
  rw [Set.mem_ofPred_eq, isConvexFun_iff_secant (scalarize_ne_bot V _), effDom_scalarize,
    domMap_liftTotal, mem_psdCone_iff]
  refine ⟨fun ⟨_, hsec⟩ ↦ ?_, fun hV ↦ ⟨convex_univ, fun X _ Y _ α hα ↦ ?_⟩⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨V.2, fun v ↦ ?_⟩
    let X : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ if j = ⟨0, hm⟩ then v i else 0
    have hle := hsec X (Set.mem_univ X) 0 (Set.mem_univ 0) (1 / 2)
      ⟨by norm_num, by norm_num⟩
    simp only [scalarize_liftTotal_apply, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have hX0 : gmfMap n m 0 = 0 := by ext i j; simp
    have hXhalf : inner ℝ V (gmfMap n m ((1 / 2 : ℝ) • X + (1 - 1 / 2 : ℝ) • 0)) =
        (1 / 4 : ℝ) * inner ℝ V (gmfMap n m X) := by
      have hsub : (1 - 1 / 2 : ℝ) • (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by simp
      rw [hsub, add_zero]
      have hmul : ((1 / 2 : ℝ) • X) * ((1 / 2 : ℝ) • X)ᵀ = (1 / 4 : ℝ) • (X * Xᵀ) := by
        ext i j; simp [Matrix.mul_apply, Finset.mul_sum]; ring
      rw [selfAdjoint.inner_eq_trace_mul, coe_gmfMap, hmul, smul_smul,
        selfAdjoint.inner_eq_trace_mul, coe_gmfMap, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hX0, hXhalf] at hle
    have hinner_val : inner ℝ V (gmfMap n m X) =
        (1 / 2 : ℝ) * (v ⬝ᵥ (V : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
      rw [selfAdjoint.inner_eq_trace_mul, coe_gmfMap, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        X, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : ∀ j : Fin n,
          (∑ k : Fin m, (if k = ⟨0, hm⟩ then v j else 0) * (if k = ⟨0, hm⟩ then v i else 0)) *
            (V : Matrix (Fin n) (Fin n) ℝ) i j =
            v i * ((V : Matrix (Fin n) (Fin n) ℝ) i j * v j) := fun j ↦ by
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp only [↓reduceIte]; ring
        · intro k _ hk; simp [hk]
        · simp
      simp_rw [hrow]
    rw [hinner_val] at hle
    have h0V : inner ℝ V (0 : SymMatrix n) = 0 := by simp
    rw [h0V, mul_zero, add_zero] at hle
    simpa only [star_trivial] using
      (show 0 ≤ v ⬝ᵥ (V : Matrix (Fin n) (Fin n) ℝ) *ᵥ v by linarith)
  · simp only [scalarize_liftTotal_apply, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have htr : ((X - Y)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * (X - Y)).trace =
        ((X - Y) * (X - Y)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hdiff : α * inner ℝ V (gmfMap n m X) + (1 - α) * inner ℝ V (gmfMap n m Y) -
        inner ℝ V (gmfMap n m (α • X + (1 - α) • Y)) =
        (1 / 2 : ℝ) * (α * (1 - α)) *
          ((X - Y)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * (X - Y)).trace := by
      rw [selfAdjoint.inner_eq_trace_mul, selfAdjoint.inner_eq_trace_mul,
        selfAdjoint.inner_eq_trace_mul]
      simp only [coe_gmfMap, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [htr]
      have hsec_tr := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (M * (V : Matrix (Fin n) (Fin n) ℝ)).trace) (gmf_secant_identity X Y α)
      rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hsec_tr
      linarith
    have hpsd : ((X - Y)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * (X - Y)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hV.conjTranspose_mul_mul_same (X - Y)
    have hnn : 0 ≤ ((X - Y)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * (X - Y)).trace :=
      hpsd.trace_nonneg
    have hcoeff : 0 ≤ (1 / 2 : ℝ) * (α * (1 - α)) := by
      have ha1 := hα.1.le
      have ha2 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
      positivity
    linarith [mul_nonneg hcoeff hnn]

/-- Proposition 49a: `kFCone (liftTotal (gmfMap n m)) = psdCone n`
for `0 < m`. -/
theorem kFCone_gmfMap {n m : ℕ} (hm : 0 < m) :
    kFCone (liftTotal (gmfMap n m)) = psdCone n := by
  have h1 := congrArg dualCone (dualCone_kFCone_gmfMap (n := n) hm)
  rwa [dualCone_dualCone_eq_self (isCone_kFCone _) (isClosed_kFCone _) (convex_kFCone _),
    dualCone_psdCone_eq_self] at h1

/-- Proposition 49b: `liftTotal (gmfMap n m)` is `(psdCone n)`-closed
and `(psdCone n)`-convex. -/
theorem isKClosed_and_isKConvex_gmfMap (n m : ℕ) :
    IsKClosed (psdCone n) (liftTotal (gmfMap n m)) ∧
      IsKConvex (psdCone n) (liftTotal (gmfMap n m)) := by
  refine ⟨isKClosed_psdCone_gmfMap n m, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : gmfMap n 0 = 0 := by
      ext X i j
      simp
    rw [hzero, isKConvex_iff_secant (isCone_psdCone n) (isProperMap_liftTotal 0)]
    refine ⟨convex_psdCone n, by simp [convex_univ], fun X Y _ _ hX hY α _ ↦ ⟨0, by simp, ?_⟩⟩
    simp only [liftTotal_apply, Pi.zero_apply, WithTop.coe_inj] at hX hY
    subst hX hY
    simpa using coneLE_refl (isCone_psdCone n) 0
  · rw [← kFCone_gmfMap hm]
    exact isKConvex_kFCone (by simp [convex_univ])

/-- Proposition 49a: `hatKFCone (liftTotal (gmfMap n m)) = psdCone n`
for `0 < m`. -/
theorem hatKFCone_gmfMap {n m : ℕ} (hm : 0 < m) :
    hatKFCone (liftTotal (gmfMap n m)) = psdCone n := by
  refine Set.Subset.antisymm ?_ ?_
  · exact hatKFCone_subset (isCone_psdCone n) (isClosed_psdCone n) (convex_psdCone n)
      (isKClosed_and_isKConvex_gmfMap n m).2 (isKClosed_and_isKConvex_gmfMap n m).1
  · rw [← kFCone_gmfMap hm]
    exact kFCone_subset_hatKFCone (liftTotal (gmfMap n m))

private lemma gmf_mem_psdCone {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    gmfMap n m X ∈ psdCone n := by
  rw [mem_psdCone_iff, coe_gmfMap]
  have hgram : (X * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (Matrix.PosSemidef.one (R := ℝ) (n := Fin m)).mul_mul_conjTranspose_same X
  exact hgram.smul (by norm_num)

/-- Proposition 49a, square case (`m = n`):
`psdCone n = rangeMap (liftTotal (gmfMap n n))`. -/
theorem rangeMap_gmfMap_self (n : ℕ) :
    psdCone n = rangeMap (liftTotal (gmfMap n n)) := by
  ext V
  rw [mem_psdCone_iff, rangeMap_liftTotal, Set.mem_range]
  refine ⟨fun hV ↦ ?_, ?_⟩
  · let L : Matrix (Fin n) (Fin n) ℝ := Real.sqrt 2 • CFC.sqrt (V : Matrix (Fin n) (Fin n) ℝ)
    refine ⟨L, Subtype.ext ?_⟩
    rw [coe_gmfMap]
    simp only [L, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hV.sqrt_mul_transpose_sqrt]
    norm_num
  · rintro ⟨X, rfl⟩
    exact gmf_mem_psdCone X

/-- Proposition 49a:
`psdCone n = convexHull ℝ (rangeMap (liftTotal (gmfMap n m)))` for `0 < m`. -/
theorem psdCone_eq_convexHull_rangeMap_gmfMap {n m : ℕ} (hm : 0 < m) :
    psdCone n = convexHull ℝ (rangeMap (liftTotal (gmfMap n m))) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_psdCone n))
  · intro V hV
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : V = gmfMap 0 m 0 := Subsingleton.elim _ _
      rw [h0]
      exact subset_convexHull ℝ _ (by simp)
    · rw [mem_psdCone_iff] at hV
      let L : Matrix (Fin n) (Fin n) ℝ :=
        Real.sqrt 2 • CFC.sqrt (V : Matrix (Fin n) (Fin n) ℝ)
      have hLL : (1 / 2 : ℝ) • (L * Lᵀ) = (V : Matrix (Fin n) (Fin n) ℝ) := by
        simp only [L, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hV.sqrt_mul_transpose_sqrt]
        norm_num
      let X : Fin n → Matrix (Fin n) (Fin m) ℝ := fun k ↦
        Matrix.of fun i j ↦ if j = ⟨0, hm⟩ then Real.sqrt n * L i k else 0
      have hV_sum : V = ∑ k : Fin n, (1 / (n : ℝ)) • gmfMap n m (X k) := by
        ext i j
        rw [Submodule.coe_sum, Matrix.sum_apply]
        simp only [SetLike.val_smul, Matrix.smul_apply, coe_gmfMap, smul_eq_mul]
        rw [← hLL, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        have hcol : ∀ k : Fin n,
            ((1 / (n : ℝ)) * ((1 / 2 : ℝ) * (X k * (X k)ᵀ) i j)) =
              (1 / 2 : ℝ) * (L i k * L j k) := fun k ↦ by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hm⟩]
          · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            simp only [X, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte]
            calc (1 / (n : ℝ)) * ((1 / 2 : ℝ) * ((Real.sqrt n * L i k) * (Real.sqrt n * L j k)))
                = (1 / (n : ℝ)) * (Real.sqrt n * Real.sqrt n) * ((1 / 2 : ℝ) * (L i k * L j k)) :=
                  by ring
              _ = (1 / (n : ℝ)) * (n : ℝ) * ((1 / 2 : ℝ) * (L i k * L j k)) := by
                  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
              _ = (1 / 2 : ℝ) * (L i k * L j k) := by
                  rw [one_div_mul_cancel hn_ne, one_mul]
          · intro l _ hl; simp [X, hl]
          · simp
        simp_rw [hcol, ← Finset.mul_sum]
        rfl
      rw [hV_sum]
      refine (convex_convexHull ℝ _).sum_mem
        (fun _ _ ↦ by positivity)
        (by simp [Nat.cast_ne_zero.mpr hn.ne'])
        (fun k _ ↦ subset_convexHull ℝ _ (by simp))
  · rw [rangeMap_liftTotal]
    rintro _ ⟨X, rfl⟩
    exact gmf_mem_psdCone X

private lemma kEpigraph_eq_closedConvexHull_of_equiv {E₁ E₁' E₂ : Type*}
    [TopologicalSpace E₁] [AddCommGroup E₁] [Module ℝ E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁]
    [NormedAddCommGroup E₁'] [InnerProductSpace ℝ E₁'] [CompleteSpace E₁']
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃L[ℝ] E₁') {K : Set E₂} (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K)
    {F : E₁ → WithTop E₂} (hFconv : IsKConvex K F) (hFcl : IsKClosed K F)
    (hsub : ({0} : Set E₁) ×ˢ K ⊆ closedConvexHull ℝ (graphMap F)) :
    kEpigraph K F = closedConvexHull ℝ (graphMap F) := by
  let F' : E₁' → WithTop E₂ := fun y ↦ F (e.symm y)
  let Φ : (E₁ × E₂) ≃L[ℝ] (E₁' × E₂) := e.prodCongr (ContinuousLinearEquiv.refl ℝ E₂)
  have hΦ_epi : Φ '' kEpigraph K F = kEpigraph K F' := by
    ext ⟨y, v⟩
    simp only [Set.mem_image, Prod.exists, mem_kEpigraph_iff, Φ,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply, Prod.mk.injEq, F']
    exact ⟨fun ⟨x, v', hmem, hxe, hve⟩ ↦ by subst hve; rw [← hxe, e.symm_apply_apply]; exact hmem,
      fun hmem ↦ ⟨e.symm y, v, hmem, e.apply_symm_apply y, rfl⟩⟩
  have hΦ_gr : Φ '' graphMap F = graphMap F' := by
    ext ⟨y, v⟩
    simp only [Set.mem_image, Prod.exists, mem_graphMap_iff, Φ,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply, Prod.mk.injEq, F']
    exact ⟨fun ⟨x, v', hmem, hxe, hve⟩ ↦ by subst hve; rw [← hxe, e.symm_apply_apply]; exact hmem,
      fun hmem ↦ ⟨e.symm y, v, hmem, e.apply_symm_apply y, rfl⟩⟩
  have hΦ_clco : Φ '' closedConvexHull ℝ (graphMap F) = closedConvexHull ℝ (graphMap F') := by
    rw [closedConvexHull_eq_closure_convexHull, closedConvexHull_eq_closure_convexHull,
      Φ.image_closure, ← hΦ_gr]
    exact congrArg closure (Φ.toLinearEquiv.toLinearMap.image_convexHull (graphMap F))
  have hF'conv : IsKConvex K F' := by
    rw [isKConvex_iff, ← hΦ_epi]
    exact (isKConvex_iff.mp hFconv).linear_image Φ.toLinearEquiv.toLinearMap
  have hF'cl : IsKClosed K F' := by
    rw [isKClosed_iff, ← hΦ_epi]
    exact Φ.toHomeomorph.isClosed_image.mpr (isKClosed_iff.mp hFcl)
  have hsub' : ({0} : Set E₁') ×ˢ K ⊆ closedConvexHull ℝ (graphMap F') := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rw [← hΦ_clco]
    refine ⟨((0 : E₁), v), hsub ⟨Set.mem_singleton 0, hv⟩, ?_⟩
    simp [Φ]
  have hEq' := kEpigraph_eq_closedConvexHull_of_subset hK hcl hconv hF'conv hF'cl hsub'
  rw [← hΦ_epi, ← hΦ_clco] at hEq'
  exact Φ.injective.image_injective hEq'

private def matrixEquivEuclidean (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  let eFun : Matrix (Fin n) (Fin m) ℝ ≃L[ℝ] (Fin n × Fin m → ℝ) :=
    { toFun := fun X p ↦ X p.1 p.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun p ↦
        (continuous_id : Continuous (fun X : Matrix (Fin n) (Fin m) ℝ ↦ X)).matrix_elem p.1 p.2
      continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (i, j) }
  eFun.trans (EuclideanSpace.equiv (Fin n × Fin m) ℝ).symm

/-- Proposition 49c: for `0 < m`,
`closedConvexHull ℝ (graphMap (liftTotal (gmfMap n m))) =`
`kEpigraph (psdCone n) (liftTotal (gmfMap n m))`. -/
theorem closedConvexHull_graphMap_gmfMap {n m : ℕ} (hm : 0 < m) :
    closedConvexHull ℝ (graphMap (liftTotal (gmfMap n m))) =
      kEpigraph (psdCone n) (liftTotal (gmfMap n m)) := by
  symm
  refine kEpigraph_eq_closedConvexHull_of_equiv (matrixEquivEuclidean n m)
    (isCone_psdCone n) (isClosed_psdCone n) (convex_psdCone n)
    (isKClosed_and_isKConvex_gmfMap n m).2 (isKClosed_and_isKConvex_gmfMap n m).1 ?_
  rintro ⟨Z, V⟩ ⟨hZ, hV⟩
  rw [Set.mem_singleton_iff] at hZ
  subst hZ
  rw [psdCone_eq_convexHull_rangeMap_gmfMap hm, rangeMap_liftTotal,
    mem_convexHull_iff_exists_fintype] at hV
  obtain ⟨ι, _, w, y, hw0, hw1, hy_rng, hsum⟩ := hV
  choose X hX using hy_rng
  let w2 : Fin 2 × ι → ℝ := fun p ↦ w p.2 / 2
  let pts : Fin 2 × ι → Matrix (Fin n) (Fin m) ℝ × SymMatrix n := fun p ↦
    if p.1 = 0 then (X p.2, gmfMap n m (X p.2)) else (-X p.2, gmfMap n m (-X p.2))
  have hfst : ∑ p : Fin 2 × ι, w2 p • (pts p).1 = 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [w2, pts, smul_neg]
  have hsnd : ∑ p : Fin 2 × ι, w2 p • (pts p).2 = V := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [w2, pts, Fin.isValue, ↓reduceIte, one_ne_zero, gmfMap_neg, hX]
    have hhalf : ∑ i : ι, (w i / 2) • y i = (1 / 2 : ℝ) • ∑ i : ι, w i • y i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, div_eq_mul_inv, mul_comm (w i), one_div]
    rw [hhalf, ← two_smul ℝ, smul_smul, hsum]
    norm_num
  have hcomb : ∑ p : Fin 2 × ι, w2 p • pts p = ((0 : Matrix (Fin n) (Fin m) ℝ), V) :=
    Prod.ext (by simpa [Prod.fst_sum] using hfst) (by simpa [Prod.snd_sum] using hsnd)
  have hmem : ((0 : Matrix (Fin n) (Fin m) ℝ), V) ∈
      convexHull ℝ (graphMap (liftTotal (gmfMap n m))) := by
    rw [← hcomb]
    refine (convex_convexHull ℝ _).sum_mem
      (fun p _ ↦ div_nonneg (hw0 p.2) zero_le_two)
      (by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [w2, ← Finset.sum_div, hw1]
        norm_num)
      (fun p _ ↦ subset_convexHull ℝ _ ?_)
    dsimp only [pts]
    split_ifs <;> simp
  exact convexHull_subset_closedConvexHull hmem

end GramMatrixMap

/-! ### Section 4.4.2: The squared matrix mapping $F(X) = X^2$ -/

section SquaredMatrixMap

/-- The squared matrix mapping $F(X) = X^2$ on $\mathbb{S}^n$. -/
def sqSymMap (n : ℕ) (X : SymMatrix n) : SymMatrix n :=
  ⟨(X : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ), by
    change star ((X : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ)) =
      (X : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, selfAdjoint.transpose_coe]⟩

lemma sqSymMap_def (n : ℕ) :
    sqSymMap n = fun X ↦
      ⟨(X : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ), by
        change star ((X : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ)) =
          (X : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ)
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial, selfAdjoint.transpose_coe]⟩ := by
  rfl

@[simp, grind =]
lemma coe_sqSymMap (n : ℕ) (X : SymMatrix n) :
    ((sqSymMap n X : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

private lemma sqSymMap_neg (n : ℕ) (X : SymMatrix n) : sqSymMap n (-X) = sqSymMap n X := by
  ext i j
  simp

private lemma continuous_sqSymMap (n : ℕ) : Continuous (sqSymMap n) :=
  continuous_induced_rng.mpr (continuous_subtype_val.matrix_mul continuous_subtype_val)

private lemma sqSym_secant_identity {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    α • (X * X) + (1 - α) • (Y * Y) - (α • X + (1 - α) • Y) * (α • X + (1 - α) • Y) =
      (α * (1 - α)) • ((X - Y) * (X - Y)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma isKClosed_psdCone_sqSymMap (n : ℕ) :
    IsKClosed (psdCone n) (liftTotal (sqSymMap n)) :=
  isKClosed_liftTotal_of_continuous (isClosed_psdCone n) (continuous_sqSymMap n)

private lemma dualCone_kFCone_sqSymMap (n : ℕ) :
    dualCone (kFCone (liftTotal (sqSymMap n))) = psdCone n := by
  rw [dualCone_kFCone_eq (by simp [convex_univ])]
  ext V
  rw [Set.mem_ofPred_eq, isConvexFun_iff_secant (scalarize_ne_bot V _), effDom_scalarize,
    domMap_liftTotal, mem_psdCone_iff]
  refine ⟨fun ⟨_, hsec⟩ ↦ ?_, fun hV ↦ ⟨convex_univ, fun X _ Y _ α hα ↦ ?_⟩⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨V.2, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · let X : SymMatrix n := rankOneSym v
      have hle := hsec X (Set.mem_univ X) 0 (Set.mem_univ 0) (1 / 2)
        ⟨by norm_num, by norm_num⟩
      simp only [scalarize_liftTotal_apply, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle
      have hX0 : sqSymMap n 0 = 0 := by ext i j; simp
      have hXsq : sqSymMap n X = (v ⬝ᵥ v) • X := by
        ext i j
        rw [coe_sqSymMap, SetLike.val_smul, Matrix.smul_apply, coe_rankOneSym,
          Matrix.mul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dotProduct]
        simp_rw [Matrix.vecMulVec_apply]
        calc ∑ k, (v i * v k) * (v k * v j)
            = ∑ k, (v k * v k) * (v i * v j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
          _ = (∑ k, v k * v k) * (v i * v j) := (Finset.sum_mul _ _ _).symm
      have hXhalf : inner ℝ V (sqSymMap n ((1 / 2 : ℝ) • X + (1 - 1 / 2 : ℝ) • 0)) =
          (1 / 4 : ℝ) * inner ℝ V (sqSymMap n X) := by
        have hsub : (1 - 1 / 2 : ℝ) • (0 : SymMatrix n) = 0 := by simp
        rw [hsub, add_zero]
        have hsq_half : sqSymMap n ((1 / 2 : ℝ) • X) = (1 / 4 : ℝ) • sqSymMap n X := by
          ext i j
          simp only [coe_sqSymMap, SetLike.val_smul, Matrix.smul_apply, Matrix.mul_apply,
            smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hsq_half, real_inner_smul_right]
      have h0V : inner ℝ V (0 : SymMatrix n) = 0 := by simp
      rw [hX0, h0V, mul_zero, add_zero, hXhalf, hXsq, real_inner_smul_right,
        real_inner_comm, inner_rankOneSym] at hle
      have hvv_pos : 0 < v ⬝ᵥ v := by
        have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
        refine lt_of_le_of_ne hnn ?_
        intro heq
        apply hv
        ext i
        have hsq0 : v i * v i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp
            heq.symm i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hsq0
      have hmul_nn : 0 ≤ (v ⬝ᵥ v) * (v ⬝ᵥ (V : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by linarith
      simpa only [star_trivial] using nonneg_of_mul_nonneg_right hmul_nn hvv_pos
  · simp only [scalarize_liftTotal_apply, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    let Z : Matrix (Fin n) (Fin n) ℝ := ((X - Y : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    have htr : (Zᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * Z).trace =
        (Z * Z * (V : Matrix (Fin n) (Fin n) ℝ)).trace := by
      have hZt : Zᵀ = Z := selfAdjoint.transpose_coe (X - Y)
      rw [hZt, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hdiff : α * inner ℝ V (sqSymMap n X) + (1 - α) * inner ℝ V (sqSymMap n Y) -
        inner ℝ V (sqSymMap n (α • X + (1 - α) • Y)) =
        (α * (1 - α)) * (Zᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * Z).trace := by
      rw [selfAdjoint.inner_eq_trace_mul, selfAdjoint.inner_eq_trace_mul,
        selfAdjoint.inner_eq_trace_mul]
      simp only [coe_sqSymMap, Submodule.coe_add, SetLike.val_smul, htr]
      have hsec_tr := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (M * (V : Matrix (Fin n) (Fin n) ℝ)).trace)
        (sqSym_secant_identity (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) α)
      rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hsec_tr
      have hZ_sub : Z = (X : Matrix (Fin n) (Fin n) ℝ) - (Y : Matrix (Fin n) (Fin n) ℝ) := rfl
      rw [← hZ_sub] at hsec_tr
      exact hsec_tr
    have hpsd : (Zᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * Z).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hV.conjTranspose_mul_mul_same Z
    have hnn : 0 ≤ (Zᵀ * (V : Matrix (Fin n) (Fin n) ℝ) * Z).trace := hpsd.trace_nonneg
    have hcoeff : 0 ≤ α * (1 - α) := by
      have ha1 := hα.1.le
      have ha2 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
      positivity
    linarith [mul_nonneg hcoeff hnn]

/-- Proposition 50a: `kFCone (liftTotal (sqSymMap n)) = psdCone n`. -/
theorem kFCone_sqSymMap (n : ℕ) :
    kFCone (liftTotal (sqSymMap n)) = psdCone n := by
  have h1 := congrArg dualCone (dualCone_kFCone_sqSymMap n)
  rwa [dualCone_dualCone_eq_self (isCone_kFCone _) (isClosed_kFCone _) (convex_kFCone _),
    dualCone_psdCone_eq_self] at h1

/-- Proposition 50b: `liftTotal (sqSymMap n)` is `(psdCone n)`-closed
and `(psdCone n)`-convex. -/
theorem isKClosed_and_isKConvex_sqSymMap (n : ℕ) :
    IsKClosed (psdCone n) (liftTotal (sqSymMap n)) ∧
      IsKConvex (psdCone n) (liftTotal (sqSymMap n)) := by
  refine ⟨isKClosed_psdCone_sqSymMap n, ?_⟩
  rw [← kFCone_sqSymMap n]
  exact isKConvex_kFCone (by simp [convex_univ])

/-- Proposition 50a: `hatKFCone (liftTotal (sqSymMap n)) = psdCone n`. -/
theorem hatKFCone_sqSymMap (n : ℕ) :
    hatKFCone (liftTotal (sqSymMap n)) = psdCone n := by
  refine Set.Subset.antisymm ?_ ?_
  · exact hatKFCone_subset (isCone_psdCone n) (isClosed_psdCone n) (convex_psdCone n)
      (isKClosed_and_isKConvex_sqSymMap n).2 (isKClosed_and_isKConvex_sqSymMap n).1
  · rw [← kFCone_sqSymMap n]
    exact kFCone_subset_hatKFCone (liftTotal (sqSymMap n))

/-- Proposition 50a: `psdCone n = rangeMap (liftTotal (sqSymMap n))`. -/
theorem rangeMap_sqSymMap (n : ℕ) :
    psdCone n = rangeMap (liftTotal (sqSymMap n)) := by
  ext V
  rw [mem_psdCone_iff, rangeMap_liftTotal, Set.mem_range]
  refine ⟨fun hV ↦ ?_, ?_⟩
  · let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (V : Matrix (Fin n) (Fin n) ℝ)
    have hR_sym : IsSelfAdjoint R :=
      Matrix.isHermitian_iff_isSelfAdjoint.1
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
    refine ⟨⟨R, hR_sym⟩, Subtype.ext ?_⟩
    rw [coe_sqSymMap]
    exact CFC.sqrt_mul_sqrt_self _ hV.nonneg
  · rintro ⟨X, rfl⟩
    rw [coe_sqSymMap]
    have hgram : ((X : Matrix (Fin n) (Fin n) ℝ) *
        (X : Matrix (Fin n) (Fin n) ℝ)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
        (Matrix.PosSemidef.one (R := ℝ) (n := Fin n)).mul_mul_conjTranspose_same
          (X : Matrix (Fin n) (Fin n) ℝ)
    simpa only [selfAdjoint.transpose_coe] using hgram

/-- Proposition 50c:
`closedConvexHull ℝ (graphMap (liftTotal (sqSymMap n))) =`
`kEpigraph (psdCone n) (liftTotal (sqSymMap n))`. -/
theorem closedConvexHull_graphMap_sqSymMap (n : ℕ) :
    closedConvexHull ℝ (graphMap (liftTotal (sqSymMap n))) =
      kEpigraph (psdCone n) (liftTotal (sqSymMap n)) := by
  symm
  refine kEpigraph_eq_closedConvexHull_of_subset (isCone_psdCone n) (isClosed_psdCone n)
    (convex_psdCone n) (isKClosed_and_isKConvex_sqSymMap n).2
    (isKClosed_and_isKConvex_sqSymMap n).1 ?_
  rintro ⟨Z, V⟩ ⟨hZ, hV⟩
  rw [Set.mem_singleton_iff] at hZ
  subst hZ
  rw [rangeMap_sqSymMap n, rangeMap_liftTotal, Set.mem_range] at hV
  obtain ⟨X, rfl⟩ := hV
  have hmem : ((0 : SymMatrix n), sqSymMap n X) ∈
      convexHull ℝ (graphMap (liftTotal (sqSymMap n))) := by
    have hcomb : (1 / 2 : ℝ) • (X, sqSymMap n X) + (1 / 2 : ℝ) • (-X, sqSymMap n (-X)) =
        ((0 : SymMatrix n), sqSymMap n X) := by
      ext <;> simp [sqSymMap_neg, ← two_smul ℝ, smul_smul]
    rw [← hcomb]
    exact convex_convexHull ℝ _
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      (by positivity) (by positivity) (by norm_num)
  exact convexHull_subset_closedConvexHull hmem

end SquaredMatrixMap

end Papers.arxiv_2107_00117

end
