/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenan Fan, Huang Fang, Michael P.
   Friedlander, "Cardinality-constrained structured data-fitting problems", arXiv:2107.11373v2
   (2021-07-23), https://arxiv.org/abs/2107.11373. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.NuclearNorm
public import Papers.arxiv_2107_11373.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Atomic Dictionaries and Spectral Essential Cones

Asymmetric and symmetric rank-1 matrix dictionaries from Section 3, Table 1
(`\label{tab:common-atoms}`, Rows 3–4) and Section 6.2 (`\eqref{eq:asymmetric}`,
`\eqref{eq:symmetric}`), the Row 4 support counterexample and `{0} ∪ A` repair, and the reduced
spectral dictionaries and essential cones (`\eqref{eq:cone_spectral}`,
`\eqref{eq-spectral-reduced}`, and Section 6.2 `\label{sec:symmetric-matrices}` PSD recovery).

## Main declarations

* **Asymmetric**: `Papers.arxiv_2107_11373.rankOneMatrixAtoms`,
  `Papers.arxiv_2107_11373.supportFun_rankOneMatrixAtoms`,
  `Papers.arxiv_2107_11373.atomicGauge_rankOneMatrixAtoms`,
  `Papers.arxiv_2107_11373.atomicCard_rankOneMatrixAtoms`.
* **Symmetric & Row 4**: `Papers.arxiv_2107_11373.symmRankOneMatrixAtoms`,
  `Papers.arxiv_2107_11373.atomicGauge_symmRankOneMatrixAtoms`,
  `Papers.arxiv_2107_11373.atomicCard_symmRankOneMatrixAtoms_of_posSemidef`,
  `Papers.arxiv_2107_11373.supportFun_symmRankOneMatrixAtoms`,
  `Papers.arxiv_2107_11373.not_supportFun_symmRankOneMatrixAtoms_eq_max`,
  `Papers.arxiv_2107_11373.supportFun_insert_zero_symmRankOneMatrixAtoms`.
* **Spectral cones & SVD**: `Papers.arxiv_2107_11373.reducedSpectralAtoms`,
  `Papers.arxiv_2107_11373.essConeSpectral`, `Papers.arxiv_2107_11373.svdTopU`,
  `Papers.arxiv_2107_11373.svdTopV`, `Papers.arxiv_2107_11373.reducedSymmSpectralAtoms`,
  `Papers.arxiv_2107_11373.essConeSymmSpectral`,
  `Papers.arxiv_2107_11373.cone_reducedSpectralAtoms_eq_essConeSpectral`,
  `Papers.arxiv_2107_11373.cone_reducedSymmSpectralAtoms_eq_essConeSymmSpectral`.

## Source correspondence

Read against `main.tex` (`arXiv:2107.11373v2`):
`\label{tab:common-atoms}` (Rows 3–4), `\eqref{eq:asymmetric}`, `\eqref{eq:symmetric}`,
`\eqref{eq-svd}`, `\eqref{eq:cone_spectral}`,
`\label{sec:symmetric-matrices}`.

## Formalization Notes

* In `arXiv:2107.11373v2`, Table 1 Row 4 (`main.tex:317-318`) has `0 ∉ \conv(A)` and
  `\sigma_A(-1) = -1 \ne 0` (`n ≥ 1`, `not_supportFun_symmRankOneMatrixAtoms_eq_max`); adjoining
  `0` gives `\sigma_{\{0\} \cup A}(Z) = \max\{\lambda_{\max}(Z), 0\}`
  (`supportFun_insert_zero_symmRankOneMatrixAtoms`).
-/

public section
noncomputable section

namespace Papers.arxiv_2107_11373

open scoped Matrix Matrix.Norms.L2Operator in
private lemma exists_polar_factor_clmNorm_le_one {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ G : Matrix (Fin m) (Fin n) ℝ,
      ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧ (Gᵀ * X).trace = Matrix.nuclearNorm X := by
  obtain ⟨G, hG, htr⟩ := Matrix.exists_polar_factor_trace_eq X
  exact ⟨G, by rwa [Matrix.l2_opNorm_def] at hG, htr⟩

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Pointwise

private lemma exists_atomic_decomp_of_injective {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {A : Set E} {a : ι → E} {w : ι → ℝ} (ha : ∀ i, a i ∈ A)
    (hinj : Function.Injective a) (hw : ∀ i, 0 < w i) :
    ∃ (S : Set E) (c : A →₀ ℝ), S ⊆ A ∧ S.Finite ∧ S.ncard = Fintype.card ι ∧
      (∀ b, 0 ≤ c b) ∧ (∀ b : A, (b : E) ∈ S ↔ 0 < c b) ∧
      c.sum (fun b r ↦ r • (b : E)) = ∑ i : ι, w i • a i ∧ c.sum (fun _ r ↦ r) = ∑ i : ι, w i := by
  classical
  let e : ι ↪ A := ⟨fun i ↦ ⟨a i, ha i⟩, fun _ _ h ↦ hinj (congrArg Subtype.val h)⟩
  let w₀ : ι →₀ ℝ := Finsupp.equivFunOnFinite.symm w; let c : A →₀ ℝ := w₀.embDomain e
  have hc_e (i : ι) : c (e i) = w i := by simp [c, w₀]
  have hc_nn (b : A) : 0 ≤ c b := by
    by_cases hb : b ∈ Set.range e; · obtain ⟨i, rfl⟩ := hb; exact (hc_e i).symm ▸ (hw i).le
    · rw [Finsupp.embDomain_of_notMem_range e w₀ b hb]
  have hS_ncard : (Set.range a).ncard = Fintype.card ι := by
    have hcoe : ((Finset.univ.image a : Finset E) : Set E) = Set.range a := by ext; simp
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hc_supp (b : A) : (b : E) ∈ Set.range a ↔ 0 < c b := ⟨fun ⟨i, hi⟩ ↦ by
      have : e i = b := Subtype.ext hi; exact this ▸ hc_e i ▸ hw i, fun hpos ↦ by
      by_contra hnot
      have hb : b ∉ Set.range e := fun ⟨i, hi⟩ ↦ hnot ⟨i, congrArg Subtype.val hi⟩
      linarith [Finsupp.embDomain_of_notMem_range e w₀ b hb]⟩
  refine ⟨Set.range a, c, by rintro _ ⟨i, rfl⟩; exact ha i, Set.finite_range a, hS_ncard, hc_nn,
    hc_supp, ?_, by simp [c, w₀, Finsupp.sum_embDomain, Finsupp.sum_fintype]⟩
  rw [Finsupp.sum_embDomain, Finsupp.sum_fintype w₀ (fun i r ↦ r • (e i : E))
    fun i ↦ zero_smul ℝ (e i).1]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [w₀, e]; rfl
private lemma injective_of_inner_ite {E ι : Type*} [DecidableEq ι] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : ι → E} (h : ∀ i j, ⟪a i, a j⟫_ℝ = if i = j then 1 else 0) :
    Function.Injective a := fun i j hij ↦ by
  by_contra hne
  have h1 : ⟪a i, a i⟫_ℝ = 1 := by simpa using h i i
  have h0 : ⟪a i, a j⟫_ℝ = 0 := by simpa [hne] using h i j
  rw [hij] at h1 h0; linarith
private lemma finset_sum_mem_cone {E ι : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hAne : A.Nonempty) (s : Finset ι) {f : ι → E} (hf : ∀ i ∈ s, f i ∈ Convex.cone A) :
    ∑ i ∈ s, f i ∈ Convex.cone A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Convex.cone_def] using subset_convexHull ℝ _ (Convex.zero_mem_ray_of_nonempty hAne)
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]; simpa [smul_smul] using Convex.convex_cone A
      (Convex.smul_mem_cone (by norm_num : (0 : ℝ) ≤ 2) (hf i (Finset.mem_insert_self i t)))
      (Convex.smul_mem_cone (by norm_num : (0 : ℝ) ≤ 2)
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
private lemma continuous_vecMulVec_ofLp (m n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      Matrix.vecMulVec p.1.ofLp p.2.ofLp) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp continuous_snd)
private lemma isCompact_vecMulVec_mulVec {m n p q : ℕ} (U : Matrix (Fin m) (Fin p) ℝ)
    (V : Matrix (Fin n) (Fin q) ℝ) :
    IsCompact {X | ∃ (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ X = Matrix.vecMulVec (U *ᵥ x.ofLp) (V *ᵥ y.ofLp)} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ×ˢ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1
  let φ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → Matrix (Fin m) (Fin n) ℝ :=
    fun xy ↦ Matrix.vecMulVec (U *ᵥ xy.1.ofLp) (V *ᵥ xy.2.ofLp)
  have hcont : Continuous φ := (continuous_vecMulVec_ofLp m n).comp
    ((U.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).prodMk
      (V.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd))
  suffices φ '' S = {X | ∃ (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ X = Matrix.vecMulVec (U *ᵥ x.ofLp) (V *ᵥ y.ofLp)} from
    this ▸ ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).image hcont
  ext X; simp only [mem_image, mem_prod, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq, S, φ]
  exact ⟨fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ ⟨x, y, hx, hy, h.symm⟩,
    fun ⟨x, y, hx, hy, h⟩ ↦ ⟨⟨x, y⟩, ⟨hx, hy⟩, h.symm⟩⟩
private lemma isCompact_symm_vecMulVec_mulVec {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) :
    IsCompact {X | ∃ q : EuclideanSpace ℝ (Fin r),
      ‖q‖ = 1 ∧ X = Matrix.vecMulVec (V *ᵥ q.ofLp) (V *ᵥ q.ofLp)} := by
  let cV := V.toEuclideanLin.toContinuousLinearMap.continuous
  let φ : EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin n) ℝ :=
    fun q ↦ Matrix.vecMulVec (V *ᵥ q.ofLp) (V *ᵥ q.ofLp)
  suffices φ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 =
      {X | ∃ q : EuclideanSpace ℝ (Fin r),
        ‖q‖ = 1 ∧ X = Matrix.vecMulVec (V *ᵥ q.ofLp) (V *ᵥ q.ofLp)} from
    this ▸ (isCompact_sphere _ _).image ((continuous_vecMulVec_ofLp n n).comp (cV.prodMk cV))
  ext X; simp only [mem_image, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq, φ]
  exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, hq, h.symm⟩, fun ⟨q, hq, h⟩ ↦ ⟨q, hq, h.symm⟩⟩
private lemma inner_vecMulVec_eq {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin m) (Fin n) ℝ) :
    ⟪Matrix.vecMulVec u.ofLp v.ofLp, Z⟫_ℝ = ⟪u, Z.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma inner_vecMulVec_vecMulVec {m n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.vecMulVec u₁.ofLp v₁.ofLp, Matrix.vecMulVec u₂.ofLp v₂.ofLp⟫_ℝ =
      ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, PiLp.inner_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial]; ring
private lemma atomicCard_eq_rank_of_support {m n : ℕ} {A : Set (Matrix (Fin m) (Fin n) ℝ)}
    {X : Matrix (Fin m) (Fin n) ℝ} {S : Set (Matrix (Fin m) (Fin n) ℝ)}
    (hS : Convex.IsAtomicSupport A X S) (hcard : S.ncard = X.rank)
    (hA : ∀ Y ∈ A, ∃ (u : Fin m → ℝ) (v : Fin n → ℝ), Y = Matrix.vecMulVec u v) :
    Convex.atomicCard A X = (X.rank : ℕ∞) := by
  classical
  refine le_antisymm (hS.encard_ge_atomicCard.trans_eq (by rw [← hS.2.1.cast_ncard_eq, hcard])) ?_
  rw [Convex.atomicCard_def]; refine le_sInf fun k ⟨c, _, hsum, hk⟩ ↦ hk ▸ Nat.cast_le.2 ?_
  rw [← hsum]
  suffices ∀ s : Finset A, (∑ b ∈ s, c b • (b : Matrix (Fin m) (Fin n) ℝ)).rank ≤ s.card from
    this c.support
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert b t hbt ih =>
    obtain ⟨u, v, hb⟩ := hA b.1 b.2
    have h1 : (c b • (b : Matrix (Fin m) (Fin n) ℝ)).rank ≤ 1 := by
      rw [hb, show c b • Matrix.vecMulVec u v = Matrix.vecMulVec (c b • u) v by
        ext; simp [Matrix.vecMulVec_apply, mul_assoc]]
      exact Matrix.rank_vecMulVec_le _ _
    rw [Finset.sum_insert hbt, Finset.card_insert_of_notMem hbt]
    exact (Matrix.rank_add_le _ _).trans (by omega)
private lemma mul_vecMulVec_mul_transpose {m n p q : ℕ} (U : Matrix (Fin m) (Fin p) ℝ)
    (V : Matrix (Fin n) (Fin q) ℝ) (x : Fin p → ℝ) (y : Fin q → ℝ) :
    U * Matrix.vecMulVec x y * Vᵀ = Matrix.vecMulVec (U *ᵥ x) (V *ᵥ y) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma norm_toLp_mulVec_of_transpose_mul_self {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (p : EuclideanSpace ℝ (Fin r)) :
    ‖(WithLp.toLp 2 (U *ᵥ p.ofLp) : EuclideanSpace ℝ (Fin m))‖ = ‖p‖ := by
  have h := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) p
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU,
    show (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    show (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
private lemma inner_col_of_transpose_mul_self {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (k₁ k₂ : Fin r) :
    ⟪(WithLp.toLp 2 (fun i : Fin m ↦ U i k₁) : EuclideanSpace ℝ (Fin m)),
      WithLp.toLp 2 (fun i : Fin m ↦ U i k₂)⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
  have h := congrFun (congrFun hU k₁) k₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  rw [PiLp.inner_apply]; simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h
private lemma norm_col_eq_one_of_transpose_mul_self {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (k : Fin r) :
    ‖(WithLp.toLp 2 (fun i : Fin m ↦ U i k) : EuclideanSpace ℝ (Fin m))‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [← real_inner_self_eq_norm_sq, inner_col_of_transpose_mul_self hU]; simp
private lemma isHermitian_eq_sum_eigenvalues_vecMulVec {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) :
    X = ∑ k : Fin n, hX.eigenvalues k •
      Matrix.vecMulVec (hX.eigenvectorBasis k).ofLp (hX.eigenvectorBasis k).ofLp := by
  conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext i j; rw [Matrix.mul_apply, Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal]; simp [Matrix.vecMulVec_apply, mul_assoc, mul_left_comm]

/-! ### 1. Asymmetric Rank-1 Matrix Dictionary (Table 1 Row 3 & `\eqref{eq:asymmetric}`) -/

/-- Asymmetric rank-1 atomic set `{u vᵀ | ‖u‖ = 1, ‖v‖ = 1}` in `Matrix (Fin m) (Fin n) ℝ`. -/
def rankOneMatrixAtoms (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | ∃ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ X = Matrix.vecMulVec u.ofLp v.ofLp}
/-- Definitional formula for `Papers.arxiv_2107_11373.rankOneMatrixAtoms`. -/
theorem rankOneMatrixAtoms_def (m n : ℕ) :
    rankOneMatrixAtoms m n = {X | ∃ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ X = Matrix.vecMulVec u.ofLp v.ofLp} := by rfl
/-- Membership characterization for `Papers.arxiv_2107_11373.rankOneMatrixAtoms`. -/
@[simp, grind =] theorem mem_rankOneMatrixAtoms_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ rankOneMatrixAtoms m n ↔ ∃ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ X = Matrix.vecMulVec u.ofLp v.ofLp := by rfl
private lemma nonempty_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (rankOneMatrixAtoms m n).Nonempty :=
  ⟨_, EuclideanSpace.single ⟨0, hm⟩ 1, EuclideanSpace.single ⟨0, hn⟩ 1, by simp, by simp, rfl⟩

/-- `rankOneMatrixAtoms m n` is compact for all `m, n : ℕ`. -/
theorem isCompact_rankOneMatrixAtoms (m n : ℕ) : IsCompact (rankOneMatrixAtoms m n) := by
  simpa [rankOneMatrixAtoms_def] using
    isCompact_vecMulVec_mulVec (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)

/-- `rankOneMatrixAtoms m n` is centrosymmetric. -/
theorem isCentrosymmetric_rankOneMatrixAtoms (m n : ℕ) :
    IsCentrosymmetric (rankOneMatrixAtoms m n) := by
  have neg_mem : ∀ Y ∈ rankOneMatrixAtoms m n, -Y ∈ rankOneMatrixAtoms m n :=
    fun _ ⟨u, v, hu, hv, h⟩ ↦ ⟨-u, v, by simpa using hu, hv, by
      subst h; ext; simp [Matrix.vecMulVec_apply]⟩
  exact fun X ↦ ⟨neg_mem X, fun h ↦ by simpa using neg_mem (-X) h⟩

/-- When `0 < m` and `0 < n`, `0 ∈ convexHull ℝ (rankOneMatrixAtoms m n)`. -/
theorem zero_mem_convexHull_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (0 : Matrix (Fin m) (Fin n) ℝ) ∈ convexHull ℝ (rankOneMatrixAtoms m n) := by
  obtain ⟨X, hX⟩ := nonempty_rankOneMatrixAtoms hm hn
  simpa [smul_neg] using convex_convexHull ℝ (rankOneMatrixAtoms m n) (subset_convexHull ℝ _ hX)
    (subset_convexHull ℝ _ ((isCentrosymmetric_rankOneMatrixAtoms m n X).1 hX))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

/-- Every atom in `rankOneMatrixAtoms m n` has Frobenius norm `1`. -/
theorem norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ rankOneMatrixAtoms m n) : ‖X‖ = 1 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hX; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_vecMulVec_vecMulVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hu, hv]; norm_num

/-- Real support function of `rankOneMatrixAtoms m n` equals spectral norm (`0 < m`, `0 < n`). -/
theorem supportFun_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Matrix (Fin m) (Fin n) ℝ) : Convex.supportFun (rankOneMatrixAtoms m n) Z =
      ‖Z.toEuclideanLin.toContinuousLinearMap‖ := by
  have hAne := nonempty_rankOneMatrixAtoms hm hn
  have hAbd := (isCompact_rankOneMatrixAtoms m n).isBounded
  let T := Z.toEuclideanLin.toContinuousLinearMap
  refine le_antisymm ((Convex.supportFun_le_iff hAne hAbd).2 ?_) ?_
  · rintro _ ⟨u, v, hu, hv, rfl⟩; rw [inner_vecMulVec_eq]
    exact (real_inner_le_norm u (T v)).trans
      (by rw [hu, one_mul]; exact (T.le_opNorm v).trans_eq (by rw [hv, mul_one]))
  · have hs0 : 0 ≤ Convex.supportFun (rankOneMatrixAtoms m n) Z := by
      obtain ⟨X₀, hX₀⟩ := hAne
      have h2 := Convex.inner_le_supportFun hAbd
        ((isCentrosymmetric_rankOneMatrixAtoms m n X₀).1 hX₀) Z
      rw [inner_neg_left] at h2; linarith [Convex.inner_le_supportFun hAbd hX₀ Z]
    refine T.opNorm_le_bound hs0 fun v ↦ ?_; by_cases hTv : ‖T v‖ = 0
    · rw [hTv]; exact mul_nonneg hs0 (norm_nonneg v)
    · have hv0 : ‖v‖ ≠ 0 := fun hv0 ↦ hTv (by simp [norm_eq_zero.mp hv0])
      let u₀ := ‖T v‖⁻¹ • T v; let v₀ := ‖v‖⁻¹ • v
      have hmem : Matrix.vecMulVec u₀.ofLp v₀.ofLp ∈ rankOneMatrixAtoms m n :=
        ⟨u₀, v₀, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hTv],
          by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv0], rfl⟩
      have hinner : ⟪Matrix.vecMulVec u₀.ofLp v₀.ofLp, Z⟫_ℝ = ‖T v‖ * ‖v‖⁻¹ := by
        rw [inner_vecMulVec_eq, map_smul]; change ⟪‖T v‖⁻¹ • T v, ‖v‖⁻¹ • T v⟫_ℝ = ‖T v‖ * ‖v‖⁻¹
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hTv]
      have := mul_le_mul_of_nonneg_right (hinner ▸ Convex.inner_le_supportFun hAbd hmem Z)
        ((norm_nonneg v).lt_of_ne' hv0).le
      rwa [mul_assoc, inv_mul_cancel₀ hv0, mul_one] at this

/-- `EReal` support function of `rankOneMatrixAtoms m n` (`0 < m`, `0 < n`). -/
theorem erealSupportFun_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Matrix (Fin m) (Fin n) ℝ) : Convex.erealSupportFun (rankOneMatrixAtoms m n) Z =
      (‖Z.toEuclideanLin.toContinuousLinearMap‖ : EReal) := by
  rw [← Convex.coe_supportFun_eq_erealSupportFun (nonempty_rankOneMatrixAtoms hm hn)
    (isCompact_rankOneMatrixAtoms m n).isBounded Z, supportFun_rankOneMatrixAtoms hm hn Z]
private lemma exists_rank_decomposition_rankOneMatrixAtoms {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (S : Set (Matrix (Fin m) (Fin n) ℝ)) (c : rankOneMatrixAtoms m n →₀ ℝ),
      S ⊆ rankOneMatrixAtoms m n ∧ S.Finite ∧ S.ncard = X.rank ∧ (∀ b, 0 ≤ c b) ∧
      (∀ b : rankOneMatrixAtoms m n, (b : Matrix (Fin m) (Fin n) ℝ) ∈ S ↔ 0 < c b) ∧
      c.sum (fun b r ↦ r • (b : Matrix (Fin m) (Fin n) ℝ)) = X ∧
      c.sum (fun _ r ↦ r) = Matrix.nuclearNorm X := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := Matrix.exists_compactSVD_pos X
  let a : Fin X.rank → Matrix (Fin m) (Fin n) ℝ :=
    fun k ↦ Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k)
  have ha : ∀ k, a k ∈ rankOneMatrixAtoms m n := fun k ↦
    ⟨WithLp.toLp 2 (fun i ↦ U i k), WithLp.toLp 2 (fun j ↦ V j k),
      norm_col_eq_one_of_transpose_mul_self hU k, norm_col_eq_one_of_transpose_mul_self hV k, rfl⟩
  have hinj : Function.Injective a := injective_of_inner_ite fun k₁ k₂ ↦ by
    change ⟪Matrix.vecMulVec (WithLp.toLp 2 fun i ↦ U i k₁).ofLp
      (WithLp.toLp 2 fun j ↦ V j k₁).ofLp, Matrix.vecMulVec (WithLp.toLp 2 fun i ↦ U i k₂).ofLp
      (WithLp.toLp 2 fun j ↦ V j k₂).ofLp⟫_ℝ = _
    rw [inner_vecMulVec_vecMulVec, inner_col_of_transpose_mul_self hU,
      inner_col_of_transpose_mul_self hV]; split_ifs <;> simp
  obtain ⟨S, c, hSA, hSfin, hcard, hc_nn, hc_supp, hc_sum, hc_wt⟩ :=
    exists_atomic_decomp_of_injective ha hinj hσ
  refine ⟨S, c, hSA, hSfin, hcard.trans (Fintype.card_fin X.rank), hc_nn, hc_supp, ?_,
    hc_wt.trans (by conv_rhs => rw [hX, Matrix.nuclearNorm_of_svd hU hV fun k ↦ (hσ k).le])⟩
  refine hc_sum.trans ?_; ext i j; rw [Matrix.sum_apply]; conv_rhs => rw [hX, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [a, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]; ring

/-- For `0 < m` and `0 < n`, `Convex.atomicGauge (rankOneMatrixAtoms m n) X = X.nuclearNorm`. -/
theorem atomicGauge_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Convex.atomicGauge (rankOneMatrixAtoms m n) X = (Matrix.nuclearNorm X : EReal) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_, c, _, _, _, hc_nn, _, hc_sum, hc_wt⟩ :=
      exists_rank_decomposition_rankOneMatrixAtoms X
    exact hc_wt ▸ Convex.atomicGauge_le_of_finsupp hc_nn hc_sum
  · obtain ⟨G, hG_op, hG_tr⟩ := exists_polar_factor_clmNorm_le_one X
    have hG_sup : Convex.erealSupportFun (rankOneMatrixAtoms m n) G ≤ 1 := by
      rwa [erealSupportFun_rankOneMatrixAtoms hm hn G, ← EReal.coe_one, EReal.coe_le_coe_iff]
    have hG_atom (b : rankOneMatrixAtoms m n) : (Gᵀ * b.1).trace ≤ 1 := by
      have hle := (Convex.le_erealSupportFun b.2 G).trans hG_sup
      rwa [← EReal.coe_one, EReal.coe_le_coe_iff, real_inner_comm,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial] at hle
    rw [Convex.atomicGauge_def]
    refine le_sInf fun t ⟨c, hc_nn, hsum, ht⟩ ↦ ht ▸ EReal.coe_le_coe_iff.2 ?_
    rw [← hG_tr, ← hsum, Finsupp.sum, Finsupp.sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hG_atom b) (hc_nn b)).trans_eq (mul_one _)

/-- Atomic support `S` of `X` in `rankOneMatrixAtoms m n` with cardinality `X.rank`. -/
theorem exists_isAtomicSupport_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ S, Convex.IsAtomicSupport (rankOneMatrixAtoms m n) X S ∧ S.ncard = X.rank := by
  obtain ⟨S, c, hSA, hSfin, hS_ncard, hc_nn, hc_supp, hc_sum, hc_wt⟩ :=
    exists_rank_decomposition_rankOneMatrixAtoms X
  exact ⟨S, ⟨hSA, hSfin, c, hc_nn, hc_supp, hc_sum,
    by rw [hc_wt, atomicGauge_rankOneMatrixAtoms hm hn X]⟩, hS_ncard⟩

/-- For `0 < m` and `0 < n`, `Convex.atomicCard (rankOneMatrixAtoms m n) X = (X.rank : ℕ∞)`. -/
theorem atomicCard_rankOneMatrixAtoms {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Convex.atomicCard (rankOneMatrixAtoms m n) X = (X.rank : ℕ∞) := by
  obtain ⟨S, hS, hcard⟩ := exists_isAtomicSupport_rankOneMatrixAtoms hm hn X
  exact atomicCard_eq_rank_of_support hS hcard fun _ ⟨u, v, _, _, h⟩ ↦ ⟨u.ofLp, v.ofLp, h⟩

/-! ### 2. Symmetric Rank-1 Matrix Dictionary and Table 1 Row 4 Erratum -/

/-- Symmetric rank-1 matrix atomic set `{v vᵀ | ‖v‖ = 1}` in `Matrix (Fin n) (Fin n) ℝ`. -/
def symmRankOneMatrixAtoms (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ X = Matrix.vecMulVec v.ofLp v.ofLp}
/-- Definitional formula for `Papers.arxiv_2107_11373.symmRankOneMatrixAtoms`. -/
theorem symmRankOneMatrixAtoms_def (n : ℕ) : symmRankOneMatrixAtoms n =
    {X | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ X = Matrix.vecMulVec v.ofLp v.ofLp} := by rfl
/-- Membership characterization for `Papers.arxiv_2107_11373.symmRankOneMatrixAtoms`. -/
@[simp, grind =] theorem mem_symmRankOneMatrixAtoms_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ symmRankOneMatrixAtoms n ↔
      ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ X = Matrix.vecMulVec v.ofLp v.ofLp := by rfl
private lemma nonempty_symmRankOneMatrixAtoms {n : ℕ} (hn : 0 < n) :
    (symmRankOneMatrixAtoms n).Nonempty := ⟨_, EuclideanSpace.single ⟨0, hn⟩ 1, by simp, rfl⟩

/-- `symmRankOneMatrixAtoms n` is compact for every `n : ℕ`. -/
theorem isCompact_symmRankOneMatrixAtoms (n : ℕ) : IsCompact (symmRankOneMatrixAtoms n) := by
  simpa [symmRankOneMatrixAtoms_def] using
    isCompact_symm_vecMulVec_mulVec (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Every matrix in `convexHull ℝ (symmRankOneMatrixAtoms n)` has trace `1`. -/
theorem trace_eq_one_of_mem_convexHull_symmRankOneMatrixAtoms {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ convexHull ℝ (symmRankOneMatrixAtoms n)) :
    X.trace = 1 := by
  change X ∈ {Y : Matrix (Fin n) (Fin n) ℝ | Y.trace = 1}
  refine convexHull_min (fun Y hY ↦ ?_) (fun Y₁ h₁ Y₂ h₂ a b _ _ h ↦ by
    simp only [mem_ofPred_eq, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h₁ h₂ ⊢
    rw [h₁, h₂, mul_one, mul_one, h]) hX
  obtain ⟨v, hv, rfl⟩ := (mem_symmRankOneMatrixAtoms_iff).1 hY
  change (Matrix.vecMulVec v.ofLp v.ofLp).trace = 1
  rw [Matrix.trace, show ∑ i : Fin n, Matrix.diag (Matrix.vecMulVec v.ofLp v.ofLp) i = ‖v‖ ^ 2 by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Matrix.diag, Matrix.vecMulVec_apply, sq], hv, one_pow]

/-- `0 ∉ convexHull ℝ (symmRankOneMatrixAtoms n)` since every element of the hull has trace `1`. -/
theorem not_zero_mem_convexHull_symmRankOneMatrixAtoms (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∉ convexHull ℝ (symmRankOneMatrixAtoms n) := fun h0 ↦ by
  simpa using trace_eq_one_of_mem_convexHull_symmRankOneMatrixAtoms h0

/-- For `0 < n`, `symmRankOneMatrixAtoms n` is not centrosymmetric. -/
theorem not_isCentrosymmetric_symmRankOneMatrixAtoms {n : ℕ} (hn : 0 < n) :
    ¬ IsCentrosymmetric (symmRankOneMatrixAtoms n) := fun hsym ↦ by
  obtain ⟨X, hX⟩ := nonempty_symmRankOneMatrixAtoms hn
  have htr₁ := trace_eq_one_of_mem_convexHull_symmRankOneMatrixAtoms (subset_convexHull ℝ _ hX)
  have htr₂ := trace_eq_one_of_mem_convexHull_symmRankOneMatrixAtoms
    (subset_convexHull ℝ _ ((hsym X).1 hX))
  rw [Matrix.trace_neg, htr₁] at htr₂; norm_num at htr₂
private lemma sum_subtype_ne_zero_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (w : Fin n → ℝ)
    (f : Fin n → M) (hf : ∀ k, w k = 0 → f k = 0) :
    ∑ i : {k : Fin n // w k ≠ 0}, f i.1 = ∑ k : Fin n, f k := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0)
    (fun k ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ k, h⟩⟩) f]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
    hf k (by simpa [Finset.mem_filter] using hk)
private lemma exists_rank_decomposition_symmRankOneMatrixAtoms {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    ∃ (S : Set (Matrix (Fin n) (Fin n) ℝ)) (c : symmRankOneMatrixAtoms n →₀ ℝ),
      S ⊆ symmRankOneMatrixAtoms n ∧ S.Finite ∧ S.ncard = X.rank ∧ (∀ b, 0 ≤ c b) ∧
      (∀ b : symmRankOneMatrixAtoms n, (b : Matrix (Fin n) (Fin n) ℝ) ∈ S ↔ 0 < c b) ∧
      c.sum (fun b r ↦ r • (b : Matrix (Fin n) (Fin n) ℝ)) = X ∧
      c.sum (fun _ r ↦ r) = X.trace := by
  classical
  let hH := hX.isHermitian
  let idx := {i : Fin n // hH.eigenvalues i ≠ 0}
  let a : idx → Matrix (Fin n) (Fin n) ℝ := fun i ↦
    Matrix.vecMulVec (hH.eigenvectorBasis i.1).ofLp (hH.eigenvectorBasis i.1).ofLp
  have ha : ∀ i : idx, a i ∈ symmRankOneMatrixAtoms n := fun i ↦
    ⟨hH.eigenvectorBasis i.1, hH.eigenvectorBasis.norm_eq_one i.1, rfl⟩
  have hinj : Function.Injective a := injective_of_inner_ite fun i₁ i₂ ↦ by
    rw [inner_vecMulVec_vecMulVec, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i₁.1 i₂.1]
    by_cases h : i₁ = i₂
    · subst h; simp
    · have h' : i₁.1 ≠ i₂.1 := fun e ↦ h (Subtype.ext e); simp [h, h']
  obtain ⟨S, c, hSA, hSfin, hcard, hc_nn, hc_supp, hc_sum, hc_wt⟩ :=
    exists_atomic_decomp_of_injective ha hinj fun i ↦ (hX.eigenvalues_nonneg i.1).lt_of_ne' i.2
  have hwt : c.sum (fun _ r ↦ r) = X.trace := hc_wt.trans <| by
    rw [hH.trace_eq_sum_eigenvalues]
    simpa using (sum_subtype_ne_zero_eq hH.eigenvalues hH.eigenvalues fun _ hk ↦ hk)
  refine ⟨S, c, hSA, hSfin, hcard.trans hH.rank_eq_card_non_zero_eigs.symm, hc_nn, hc_supp,
    ?_, hwt⟩
  refine hc_sum.trans ?_; conv_rhs => rw [isHermitian_eq_sum_eigenvalues_vecMulVec hH]
  exact sum_subtype_ne_zero_eq hH.eigenvalues
    (fun k ↦ hH.eigenvalues k •
      Matrix.vecMulVec (hH.eigenvectorBasis k).ofLp (hH.eigenvectorBasis k).ofLp)
    fun k hk ↦ by rw [hk, zero_smul]

/-- For `0 < n`, `atomicGauge (symmRankOneMatrixAtoms n) X` equals `trace X + δ_{⪰ 0}(X)`. -/
theorem atomicGauge_symmRankOneMatrixAtoms {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Convex.atomicGauge (symmRankOneMatrixAtoms n) X = (X.trace : EReal) +
      TauCeti.erealIndicator {Y : Matrix (Fin n) (Fin n) ℝ | Y.PosSemidef} X := by
  by_cases hX : X.PosSemidef
  · rw [TauCeti.erealIndicator_of_mem hX, add_zero]; refine le_antisymm ?_ ?_
    · obtain ⟨_, c, _, _, _, hc_nn, _, hc_sum, hc_wt⟩ :=
        exists_rank_decomposition_symmRankOneMatrixAtoms hX
      exact hc_wt ▸ Convex.atomicGauge_le_of_finsupp hc_nn hc_sum
    · rw [Convex.atomicGauge_def]
      refine le_sInf fun t ⟨c, _, hsum, ht⟩ ↦ ht ▸ EReal.coe_le_coe_iff.2 (le_of_eq ?_)
      rw [← hsum, Finsupp.sum, Finsupp.sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.trace_smul,
        trace_eq_one_of_mem_convexHull_symmRankOneMatrixAtoms (subset_convexHull ℝ _ b.2),
        smul_eq_mul, mul_one]
  · rw [TauCeti.erealIndicator_of_notMem hX, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    by_contra hne; apply hX
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    have hmem := (Convex.atomicGauge_ne_top_iff_mem_cone (nonempty_symmRankOneMatrixAtoms hn) X).1
      hne
    rw [Convex.cone_def] at hmem; change X ∈ {Y : Matrix (Fin n) (Fin n) ℝ | Y.PosSemidef}
    refine convexHull_min (fun Y hY ↦ ?_)
      (fun _ h₁ _ h₂ _ _ ha hb _ ↦ (h₁.smul ha).add (h₂.smul hb)) hmem
    obtain ⟨t, ht, _, ⟨v, _, rfl⟩, rfl⟩ := (Convex.mem_ray_iff).1 hY
    exact (by simpa using Matrix.posSemidef_vecMulVec_self_star v.ofLp :
      (Matrix.vecMulVec v.ofLp v.ofLp).PosSemidef).smul ht

/-- Atomic support `S` of PSD `X` (`0 < n`) in `symmRankOneMatrixAtoms n` of size `X.rank`. -/
theorem exists_isAtomicSupport_symmRankOneMatrixAtoms {n : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    ∃ S, Convex.IsAtomicSupport (symmRankOneMatrixAtoms n) X S ∧ S.ncard = X.rank := by
  obtain ⟨S, c, hSA, hSfin, hS_ncard, hc_nn, hc_supp, hc_sum, hc_wt⟩ :=
    exists_rank_decomposition_symmRankOneMatrixAtoms hX
  exact ⟨S, ⟨hSA, hSfin, c, hc_nn, hc_supp, hc_sum, by
    rw [hc_wt, atomicGauge_symmRankOneMatrixAtoms hn X, TauCeti.erealIndicator_of_mem hX,
      add_zero]⟩, hS_ncard⟩

/-- For `0 < n` and PSD `X`, `Convex.atomicCard (symmRankOneMatrixAtoms n) X = (X.rank : ℕ∞)`. -/
theorem atomicCard_symmRankOneMatrixAtoms_of_posSemidef {n : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    Convex.atomicCard (symmRankOneMatrixAtoms n) X = (X.rank : ℕ∞) := by
  obtain ⟨S, hS, hcard⟩ := exists_isAtomicSupport_symmRankOneMatrixAtoms hn hX
  exact atomicCard_eq_rank_of_support hS hcard fun _ ⟨v, _, h⟩ ↦ ⟨v.ofLp, v.ofLp, h⟩

/-- Real support function of `symmRankOneMatrixAtoms n` at symmetric `Z` (`n ≥ 1`). -/
theorem supportFun_symmRankOneMatrixAtoms {n : ℕ} [NeZero n] {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) :
    Convex.supportFun (symmRankOneMatrixAtoms n) Z = hZ.maxEigenvalue := by
  have hAne := nonempty_symmRankOneMatrixAtoms (NeZero.pos n)
  have hAbd := (isCompact_symmRankOneMatrixAtoms n).isBounded
  refine le_antisymm ((Convex.supportFun_le_iff hAne hAbd).2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; rw [inner_vecMulVec_eq]; simpa [hv] using
      hZ.re_inner_le_maxEigenvalue_mul_norm_sq v
  · obtain ⟨i, hi⟩ := hZ.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v := hZ.eigenvectorBasis i; have hv_norm : ‖v‖ = 1 := hZ.eigenvectorBasis.norm_eq_one i
    have hZv : Z.toEuclideanLin v = hZ.maxEigenvalue • v :=
      hi ▸ WithLp.ofLp_injective 2 (hZ.mulVec_eigenvectorBasis i)
    have hinner : ⟪Matrix.vecMulVec v.ofLp v.ofLp, Z⟫_ℝ = hZ.maxEigenvalue := by
      rw [inner_vecMulVec_eq, hZv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
      norm_num
    exact hinner ▸ Convex.inner_le_supportFun hAbd ⟨v, hv_norm, rfl⟩ Z

/-- `EReal` support function of `symmRankOneMatrixAtoms n` at a symmetric matrix `Z`. -/
theorem erealSupportFun_symmRankOneMatrixAtoms {n : ℕ} [NeZero n] {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) :
    Convex.erealSupportFun (symmRankOneMatrixAtoms n) Z = (hZ.maxEigenvalue : EReal) := by
  rw [← Convex.coe_supportFun_eq_erealSupportFun
    (nonempty_symmRankOneMatrixAtoms (NeZero.pos n))
    (isCompact_symmRankOneMatrixAtoms n).isBounded Z, supportFun_symmRankOneMatrixAtoms hZ]

/-- At `Z = -1` (`n ≥ 1`), `Convex.supportFun (symmRankOneMatrixAtoms n) (-1) = -1`, which differs
from `max (λ_max (-1)) 0 = 0` because `0 ∉ convexHull ℝ (symmRankOneMatrixAtoms n)`. -/
theorem not_supportFun_symmRankOneMatrixAtoms_eq_max {n : ℕ} [NeZero n] :
    Convex.supportFun (symmRankOneMatrixAtoms n) (-1 : Matrix (Fin n) (Fin n) ℝ) = -1 ∧
      Convex.supportFun (symmRankOneMatrixAtoms n) (-1 : Matrix (Fin n) (Fin n) ℝ) ≠
        max ((Matrix.isHermitian_one.neg :
          (-1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).maxEigenvalue) 0 := by
  let h1 : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := Matrix.isHermitian_one
  have hneg : h1.neg.maxEigenvalue = -1 := by
    rw [h1.maxEigenvalue_neg, Matrix.IsHermitian.minEigenvalue_one]
  exact ⟨(supportFun_symmRankOneMatrixAtoms h1.neg).trans hneg,
    by rw [(supportFun_symmRankOneMatrixAtoms h1.neg).trans hneg, hneg]; norm_num⟩

/-- Adjoining `0` to `symmRankOneMatrixAtoms n` gives
`Convex.supportFun (insert 0 A) Z = max hZ.maxEigenvalue 0`. -/
theorem supportFun_insert_zero_symmRankOneMatrixAtoms {n : ℕ} [NeZero n]
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) :
    Convex.supportFun (insert 0 (symmRankOneMatrixAtoms n)) Z = max hZ.maxEigenvalue 0 := by
  have hAne := (nonempty_symmRankOneMatrixAtoms (NeZero.pos n)).image fun a ↦ ⟪a, Z⟫_ℝ
  have hAbd : BddAbove ((fun a ↦ ⟪a, Z⟫_ℝ) '' symmRankOneMatrixAtoms n) := ⟨‖Z‖, by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact (real_inner_le_norm _ Z).trans_eq
      (by rw [norm_frobenius_eq_one_of_mem_rankOneMatrixAtoms ⟨v, v, hv, hv, rfl⟩, one_mul])⟩
  rw [Convex.supportFun_def, Set.image_insert_eq, inner_zero_left, csSup_insert hAbd hAne,
    ← Convex.supportFun_def, supportFun_symmRankOneMatrixAtoms hZ, max_comm]

/-! ### 3. Spectral Essential Cones and Top-`k` SVD Column Extractors -/

/-- Reduced spectral atomic set `A_k = {u vᵀ | u ∈ range(Uk), v ∈ range(Vk), ‖u‖ = ‖v‖ = 1}`. -/
def reducedSpectralAtoms {m n r : ℕ} (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | ∃ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
    (∃ p : Fin r → ℝ, u.ofLp = Uk *ᵥ p) ∧ (∃ q : Fin r → ℝ, v.ofLp = Vk *ᵥ q) ∧
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ X = Matrix.vecMulVec u.ofLp v.ofLp}
/-- Membership characterization for `Papers.arxiv_2107_11373.reducedSpectralAtoms`. -/
@[simp, grind =] theorem mem_reducedSpectralAtoms_iff {m n r : ℕ} {Uk : Matrix (Fin m) (Fin r) ℝ}
    {Vk : Matrix (Fin n) (Fin r) ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ reducedSpectralAtoms Uk Vk ↔
      ∃ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
        (∃ p : Fin r → ℝ, u.ofLp = Uk *ᵥ p) ∧ (∃ q : Fin r → ℝ, v.ofLp = Vk *ᵥ q) ∧
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ X = Matrix.vecMulVec u.ofLp v.ofLp := by rfl

/-- `reducedSpectralAtoms Uk Vk` is contained in `rankOneMatrixAtoms m n`. -/
theorem reducedSpectralAtoms_subset {m n r : ℕ} (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) : reducedSpectralAtoms Uk Vk ⊆ rankOneMatrixAtoms m n :=
  fun _ ⟨u, v, _, _, hu, hv, h⟩ ↦ ⟨u, v, hu, hv, h⟩

/-- `reducedSpectralAtoms Uk Vk` is centrosymmetric. -/
theorem isCentrosymmetric_reducedSpectralAtoms {m n r : ℕ} (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) : IsCentrosymmetric (reducedSpectralAtoms Uk Vk) := by
  have neg_mem : ∀ Y ∈ reducedSpectralAtoms Uk Vk, -Y ∈ reducedSpectralAtoms Uk Vk := by
    rintro _ ⟨u, v, ⟨p, hp⟩, hq, hu, hv, rfl⟩
    exact ⟨-u, v, ⟨-p, by rw [Matrix.mulVec_neg, ← hp]; rfl⟩, hq, by simpa using hu, hv,
      by ext; simp [Matrix.vecMulVec_apply]⟩
  exact fun X ↦ ⟨neg_mem X, fun h ↦ by simpa using neg_mem (-X) h⟩

/-- When `Ukᵀ * Uk = 1` and `Vkᵀ * Vk = 1`, `reducedSpectralAtoms Uk Vk` is compact. -/
theorem isCompact_reducedSpectralAtoms {m n r : ℕ} {Uk : Matrix (Fin m) (Fin r) ℝ}
    {Vk : Matrix (Fin n) (Fin r) ℝ} (hU : Ukᵀ * Uk = 1) (hV : Vkᵀ * Vk = 1) :
    IsCompact (reducedSpectralAtoms Uk Vk) := by
  convert isCompact_vecMulVec_mulVec Uk Vk using 1; ext X; simp only [mem_reducedSpectralAtoms_iff,
    mem_ofPred_eq]; refine ⟨?_, fun ⟨p, q, hp, hq, h⟩ ↦ ⟨WithLp.toLp 2 (Uk *ᵥ p.ofLp),
      WithLp.toLp 2 (Vk *ᵥ q.ofLp), ⟨p.ofLp, rfl⟩, ⟨q.ofLp, rfl⟩,
      by rw [norm_toLp_mulVec_of_transpose_mul_self hU, hp],
      by rw [norm_toLp_mulVec_of_transpose_mul_self hV, hq], h⟩⟩
  rintro ⟨u, v, ⟨p, hp⟩, ⟨q, hq⟩, hu, hv, rfl⟩
  refine ⟨WithLp.toLp 2 p, WithLp.toLp 2 q, ?_, ?_, by simp [hp, hq]⟩
  · rw [← norm_toLp_mulVec_of_transpose_mul_self hU]; simpa [← hp] using hu
  · rw [← norm_toLp_mulVec_of_transpose_mul_self hV]; simpa [← hq] using hv

/-- Asymmetric spectral essential cone `{Uk * C * Vkᵀ | C}`. -/
def essConeSpectral {m n r : ℕ} (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | ∃ C : Matrix (Fin r) (Fin r) ℝ, X = Uk * C * Vkᵀ}
/-- Definitional formula for `Papers.arxiv_2107_11373.essConeSpectral`. -/
theorem essConeSpectral_def {m n r : ℕ} (Uk : Matrix (Fin m) (Fin r) ℝ)
    (Vk : Matrix (Fin n) (Fin r) ℝ) :
    essConeSpectral Uk Vk = {X | ∃ C : Matrix (Fin r) (Fin r) ℝ, X = Uk * C * Vkᵀ} := by rfl
/-- Membership characterization for `Papers.arxiv_2107_11373.essConeSpectral`. -/
@[simp, grind =] theorem mem_essConeSpectral_iff {m n r : ℕ} {Uk : Matrix (Fin m) (Fin r) ℝ}
    {Vk : Matrix (Fin n) (Fin r) ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ essConeSpectral Uk Vk ↔ ∃ C : Matrix (Fin r) (Fin r) ℝ, X = Uk * C * Vkᵀ := by rfl

/-- For `0 < r` and orthonormal columns `Ukᵀ * Uk = 1`, `Vkᵀ * Vk = 1`,
`Convex.cone (reducedSpectralAtoms Uk Vk)` equals `essConeSpectral Uk Vk`. -/
theorem cone_reducedSpectralAtoms_eq_essConeSpectral {m n r : ℕ} (hr : 0 < r)
    {Uk : Matrix (Fin m) (Fin r) ℝ} {Vk : Matrix (Fin n) (Fin r) ℝ}
    (hU : Ukᵀ * Uk = 1) (hV : Vkᵀ * Vk = 1) :
    Convex.cone (reducedSpectralAtoms Uk Vk) = essConeSpectral Uk Vk := by
  let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ 1
  have hAne : (reducedSpectralAtoms Uk Vk).Nonempty :=
    ⟨_, WithLp.toLp 2 (Uk *ᵥ e₀.ofLp), WithLp.toLp 2 (Vk *ᵥ e₀.ofLp), ⟨e₀.ofLp, rfl⟩,
      ⟨e₀.ofLp, rfl⟩, by rw [norm_toLp_mulVec_of_transpose_mul_self hU]; simp [e₀],
      by rw [norm_toLp_mulVec_of_transpose_mul_self hV]; simp [e₀], rfl⟩
  rw [(isCentrosymmetric_reducedSpectralAtoms Uk Vk).cone_eq_span hAne]
  refine Subset.antisymm (fun X hX ↦ ?_) ?_
  · induction hX using Submodule.span_induction with
    | mem _ hY =>
      obtain ⟨_, _, ⟨p, hp⟩, ⟨q, hq⟩, _, _, rfl⟩ := hY
      exact ⟨Matrix.vecMulVec p q, by rw [hp, hq, mul_vecMulVec_mul_transpose]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      rcases h₁, h₂ with ⟨⟨C₁, rfl⟩, ⟨C₂, rfl⟩⟩
      exact ⟨C₁ + C₂, by rw [Matrix.mul_add, Matrix.add_mul]⟩
    | smul t _ _ h₁ =>
      rcases h₁ with ⟨C, rfl⟩; exact ⟨t • C, by simp [Matrix.mul_smul, Matrix.smul_mul]⟩
  · rintro X ⟨C, rfl⟩; change Uk * C * Vkᵀ ∈ Submodule.span ℝ (reducedSpectralAtoms Uk Vk)
    have hsingle (a b : Fin r) : Matrix.single a b (C a b) =
        C a b • Matrix.vecMulVec (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
      ext i j; by_cases h1 : a = i <;> by_cases h2 : b = j <;>
        simp [Matrix.single, Matrix.vecMulVec_apply, h1, h2, eq_comm]
    have hC_eq : Uk * C * Vkᵀ = ∑ a : Fin r, ∑ b : Fin r, C a b • Matrix.vecMulVec
        (Uk *ᵥ Pi.single a (1 : ℝ)) (Vk *ᵥ Pi.single b (1 : ℝ)) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single C]
      simp only [hsingle, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_vecMulVec_mul_transpose]
    rw [hC_eq]; refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ (C a b) (Submodule.subset_span ?_)
    exact ⟨WithLp.toLp 2 (Uk *ᵥ (EuclideanSpace.single a (1 : ℝ)).ofLp),
      WithLp.toLp 2 (Vk *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp), ⟨_, rfl⟩, ⟨_, rfl⟩,
      by rw [norm_toLp_mulVec_of_transpose_mul_self hU]; simp,
      by rw [norm_toLp_mulVec_of_transpose_mul_self hV]; simp, rfl⟩

/-- Every `X ∈ essConeSpectral Uk Vk` (`0 < m`, `0 < n`) has `atomicCard ≤ r`. -/
theorem essConeSpectral_card_le {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Uk : Matrix (Fin m) (Fin r) ℝ) (Vk : Matrix (Fin n) (Fin r) ℝ)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ essConeSpectral Uk Vk) :
    Convex.atomicCard (rankOneMatrixAtoms m n) X ≤ (r : ℕ∞) := by
  obtain ⟨C, rfl⟩ := hX; rw [atomicCard_rankOneMatrixAtoms hm hn (Uk * C * Vkᵀ)]
  exact Nat.cast_le.2 ((Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (by simpa using C.rank_le_card_width)))

/-- Top-`k` left singular-vector matrix extracted from `D : Matrix.CompactSVD m n d`. -/
def svdTopU {m n d : ℕ} (D : Matrix.CompactSVD m n d) (k : ℕ) :
    Matrix (Fin m) (Fin (min k d)) ℝ := D.U.submatrix id (Fin.castLE (min_le_right k d))
/-- Entrywise evaluation of `Papers.arxiv_2107_11373.svdTopU`. -/
@[simp, grind =] theorem svdTopU_apply {m n d : ℕ} (D : Matrix.CompactSVD m n d) (k : ℕ)
    (i : Fin m) (j : Fin (min k d)) :
    svdTopU D k i j = D.U i (Fin.castLE (min_le_right k d) j) := by rfl

/-- Top-`k` right singular-vector matrix extracted from `D : Matrix.CompactSVD m n d`. -/
def svdTopV {m n d : ℕ} (D : Matrix.CompactSVD m n d) (k : ℕ) :
    Matrix (Fin n) (Fin (min k d)) ℝ := D.V.submatrix id (Fin.castLE (min_le_right k d))
/-- Entrywise evaluation of `Papers.arxiv_2107_11373.svdTopV`. -/
@[simp, grind =] theorem svdTopV_apply {m n d : ℕ} (D : Matrix.CompactSVD m n d) (k : ℕ)
    (i : Fin n) (j : Fin (min k d)) :
    svdTopV D k i j = D.V i (Fin.castLE (min_le_right k d) j) := by rfl

/-- Column orthonormality `(svdTopU D k)ᵀ * svdTopU D k = 1` for any compact SVD `D`. -/
theorem svdTopU_transpose_mul_self {m n d : ℕ} {D : Matrix.CompactSVD m n d}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD Z) (k : ℕ) :
    (svdTopU D k)ᵀ * svdTopU D k = 1 := by
  ext x y; simpa only [Matrix.mul_apply, Matrix.transpose_apply, svdTopU_apply, Matrix.one_apply,
    Fin.castLE_inj] using congrFun (congrFun (((Matrix.CompactSVD.isCompactSVD_iff D Z).mp hD).1)
      (Fin.castLE (min_le_right k d) x)) (Fin.castLE (min_le_right k d) y)

/-- Column orthonormality `(svdTopV D k)ᵀ * svdTopV D k = 1` for any compact SVD `D`. -/
theorem svdTopV_transpose_mul_self {m n d : ℕ} {D : Matrix.CompactSVD m n d}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD Z) (k : ℕ) :
    (svdTopV D k)ᵀ * svdTopV D k = 1 := by
  ext x y; simpa only [Matrix.mul_apply, Matrix.transpose_apply, svdTopV_apply, Matrix.one_apply,
    Fin.castLE_inj] using congrFun (congrFun (((Matrix.CompactSVD.isCompactSVD_iff D Z).mp hD).2.1)
      (Fin.castLE (min_le_right k d) x)) (Fin.castLE (min_le_right k d) y)

/-- Reduced symmetric spectral atomic set `A_k = {v vᵀ | v ∈ range(Vk), ‖v‖ = 1}`. -/
def reducedSymmSpectralAtoms {n r : ℕ} (Vk : Matrix (Fin n) (Fin r) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ v : EuclideanSpace ℝ (Fin n),
    (∃ q : Fin r → ℝ, v.ofLp = Vk *ᵥ q) ∧ ‖v‖ = 1 ∧ X = Matrix.vecMulVec v.ofLp v.ofLp}
/-- Membership characterization for `Papers.arxiv_2107_11373.reducedSymmSpectralAtoms`. -/
@[simp, grind =] theorem mem_reducedSymmSpectralAtoms_iff {n r : ℕ}
    {Vk : Matrix (Fin n) (Fin r) ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ reducedSymmSpectralAtoms Vk ↔ ∃ v : EuclideanSpace ℝ (Fin n),
      (∃ q : Fin r → ℝ, v.ofLp = Vk *ᵥ q) ∧ ‖v‖ = 1 ∧ X = Matrix.vecMulVec v.ofLp v.ofLp := by rfl

/-- `reducedSymmSpectralAtoms Vk` is contained in `symmRankOneMatrixAtoms n`. -/
theorem reducedSymmSpectralAtoms_subset {n r : ℕ} (Vk : Matrix (Fin n) (Fin r) ℝ) :
    reducedSymmSpectralAtoms Vk ⊆ symmRankOneMatrixAtoms n := fun _ ⟨v, _, hv, h⟩ ↦ ⟨v, hv, h⟩

/-- When `Vkᵀ * Vk = 1`, `reducedSymmSpectralAtoms Vk` is compact. -/
theorem isCompact_reducedSymmSpectralAtoms {n r : ℕ} {Vk : Matrix (Fin n) (Fin r) ℝ}
    (hV : Vkᵀ * Vk = 1) : IsCompact (reducedSymmSpectralAtoms Vk) := by
  convert isCompact_symm_vecMulVec_mulVec Vk using 1; ext X
  simp only [mem_reducedSymmSpectralAtoms_iff, mem_ofPred_eq]
  refine ⟨?_, fun ⟨q, hq, h⟩ ↦ ⟨WithLp.toLp 2 (Vk *ᵥ q.ofLp), ⟨q.ofLp, rfl⟩,
    by rw [norm_toLp_mulVec_of_transpose_mul_self hV, hq], h⟩⟩
  rintro ⟨v, ⟨q, hq⟩, hv, rfl⟩; refine ⟨WithLp.toLp 2 q, ?_, by simp [hq]⟩
  rw [← norm_toLp_mulVec_of_transpose_mul_self hV]; simpa [← hq] using hv

/-- Symmetric positive-semidefinite spectral essential cone `{Vk * C * Vkᵀ | C.PosSemidef}`. -/
def essConeSymmSpectral {n r : ℕ} (Vk : Matrix (Fin n) (Fin r) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∃ C : Matrix (Fin r) (Fin r) ℝ, C.PosSemidef ∧ X = Vk * C * Vkᵀ}
/-- Membership characterization for `Papers.arxiv_2107_11373.essConeSymmSpectral`. -/
@[simp, grind =] theorem mem_essConeSymmSpectral_iff {n r : ℕ} {Vk : Matrix (Fin n) (Fin r) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ essConeSymmSpectral Vk ↔
      ∃ C : Matrix (Fin r) (Fin r) ℝ, C.PosSemidef ∧ X = Vk * C * Vkᵀ := by rfl

/-- For `0 < r` and orthonormal columns `Vkᵀ * Vk = 1`,
`Convex.cone (reducedSymmSpectralAtoms Vk)` equals `essConeSymmSpectral Vk`. -/
theorem cone_reducedSymmSpectralAtoms_eq_essConeSymmSpectral {n r : ℕ} (hr : 0 < r)
    {Vk : Matrix (Fin n) (Fin r) ℝ} (hV : Vkᵀ * Vk = 1) :
    Convex.cone (reducedSymmSpectralAtoms Vk) = essConeSymmSpectral Vk := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ 1
  have hAne : (reducedSymmSpectralAtoms Vk).Nonempty :=
    ⟨_, WithLp.toLp 2 (Vk *ᵥ e₀.ofLp), ⟨e₀.ofLp, rfl⟩,
      by rw [norm_toLp_mulVec_of_transpose_mul_self hV]; simp [e₀], rfl⟩
  refine Subset.antisymm ?_ ?_
  · rw [Convex.cone_def]; refine convexHull_min (fun Y hY ↦ ?_) ?_
    · obtain ⟨t, ht, _, ⟨_, ⟨q, hq⟩, _, rfl⟩, rfl⟩ := (Convex.mem_ray_iff).1 hY
      refine ⟨t • Matrix.vecMulVec q q, (by simpa using Matrix.posSemidef_vecMulVec_self_star q :
        (Matrix.vecMulVec q q).PosSemidef).smul ht, ?_⟩
      rw [hq, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul_transpose]
    · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ a b ha hb _
      exact ⟨a • C₁ + b • C₂, (hC₁.smul ha).add (hC₂.smul hb),
        by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]⟩
  · rintro X ⟨C, hC, rfl⟩; let hH := hC.isHermitian
    have hX_eq : Vk * C * Vkᵀ = ∑ i : Fin r, hH.eigenvalues i • Matrix.vecMulVec
        (Vk *ᵥ (hH.eigenvectorBasis i).ofLp) (Vk *ᵥ (hH.eigenvectorBasis i).ofLp) := by
      conv_lhs => rw [isHermitian_eq_sum_eigenvalues_vecMulVec hH]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_vecMulVec_mul_transpose]
    rw [hX_eq]; refine finset_sum_mem_cone hAne Finset.univ fun i _ ↦
      Convex.smul_mem_cone (hC.eigenvalues_nonneg i) (Convex.subset_cone _ ?_)
    exact ⟨WithLp.toLp 2 (Vk *ᵥ (hH.eigenvectorBasis i).ofLp), ⟨_, rfl⟩,
      by rw [norm_toLp_mulVec_of_transpose_mul_self hV, hH.eigenvectorBasis.norm_eq_one i], rfl⟩

/-- Every `X ∈ essConeSymmSpectral Vk` (`0 < n`) has `atomicCard ≤ r`. -/
theorem essConeSymmSpectral_card_le {n r : ℕ} (hn : 0 < n) (Vk : Matrix (Fin n) (Fin r) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ essConeSymmSpectral Vk) :
    Convex.atomicCard (symmRankOneMatrixAtoms n) X ≤ (r : ℕ∞) := by
  obtain ⟨C, hC, rfl⟩ := hX; rw [atomicCard_symmRankOneMatrixAtoms_of_posSemidef hn
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same Vk)]
  exact Nat.cast_le.2 ((Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (by simpa using C.rank_le_card_width)))

end Papers.arxiv_2107_11373
end
