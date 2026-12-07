module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Trifonov, "Recursive Trellis
   Processing of Large Polarization Kernels", arXiv:2101.08081 (v2),
   https://arxiv.org/abs/2101.08081. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08081.ExtendedKernel

/-!
# Maximization Forests, Subforest Reduction (Lemma 2), and Remark 1

This module formalizes the second part of Section III-B.1 ("Reusing the CBTs": successive
maximization, maximization forests, Condition (7), Lemma 2, Equation (9), and Remark 1) of Peter
Trifonov, *Recursive Trellis Processing of Large Polarization Kernels* (`arXiv:2101.08081v2`).

## Main declarations

- `Papers.«arxiv-2101.08081».joinForestIndex`, `Papers.«arxiv-2101.08081».takeForestIndex`,
  `Papers.«arxiv-2101.08081».dropForestIndex`, `Papers.«arxiv-2101.08081».maxForestSubtreeQ`,
  `Papers.«arxiv-2101.08081».cbtMaxCorrelation_eq_max_maxForestSubtreeQ`,
  `Papers.«arxiv-2101.08081».maxForestSubtreeQ_step`:
  Equation (8) (`\label{mCBTMinSuccessive}`) and recursive binary tree maximization.
- `Papers.«arxiv-2101.08081».subforestM`, `Papers.«arxiv-2101.08081».subforestM_decomp`,
  `Papers.«arxiv-2101.08081».subforestM_unique`,
  `Papers.«arxiv-2101.08081».subforestM_eq_exact_of_mem_span`,
  `Papers.«arxiv-2101.08081».subforestM_top_rows_eq_id`,
  `Papers.«arxiv-2101.08081».lemma2_maxForest_subtree_reduction`,
  `Papers.«arxiv-2101.08081».lemma2_extendedKernelCode_subtree_reduction`:
  genuine **Lemma 2 (`\label{lReduceShortened}`)** and **Equation (9)**
  (`\label{mSubforestReduction}`) proved directly from `SplitSectionBasis` decompositions,
  Condition (7) (`\label{sSubsectionNoShortChange}`), and top-row nesting of $G_{i,x,y}''$ inside
  $G_{i_0,x,y}''$, constructing the unique design-time transition matrix $M_{i,x,y}$.
- `Papers.«arxiv-2101.08081».remark1_exists_nested_flag_bases`,
  `Papers.«arxiv-2101.08081».remark1_row_ops_equiv`:
  **Remark 1**, constructing simultaneously nested bases for any descending chain of subspaces
  and proving invertible row-operation equivalence.

## Source correspondence

- Section III-B.1, Equation (8) (`\label{mCBTMinSuccessive}`, lines 260–267):
  `maxForestSubtreeQ`, `cbtMaxCorrelation_eq_max_maxForestSubtreeQ`, `maxForestSubtreeQ_step`
- Section III-B.1, Condition (7) (`\label{sSubsectionNoShortChange}`), Lemma 2
  (`\label{lReduceShortened}`), Equation (9) (`\label{mSubforestReduction}`, lines 250–306):
  `subforestM`, `subforestM_decomp`, `subforestM_unique`, `subforestM_eq_exact_of_mem_span`,
  `subforestM_top_rows_eq_id`, `lemma2_maxForest_subtree_reduction`,
  `lemma2_extendedKernelCode_subtree_reduction`
- Section III-B.1, Remark 1 (lines 307–309):
  `remark1_exists_nested_flag_bases`, `remark1_row_ops_equiv`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset
open TauCeti (LinearCode)

/-! ### Section III-B.1: Successive Maximization and Maximization Forests (Equation (8)) -/

/-- Combines an inner maximization vector $w_{\mathrm{lo}} : \mathrm{Fin}\ k_{\mathrm{lo}} \to
\mathbb{F}_2$ (corresponding to the top $k_{\mathrm{lo}}$ rows of $G_{i_0,x,y}''$) and an outer
tree-path vector $w_{\mathrm{hi}} : \mathrm{Fin}\ k_{\mathrm{hi}} \to \mathbb{F}_2$ (corresponding
to the remaining $k_{\mathrm{hi}}$ rows of $G_{i_0,x,y}''$) into a full vector
$w : \mathrm{Fin}\ k'' \to \mathbb{F}_2$ when $k_{\mathrm{lo}} + k_{\mathrm{hi}} = k''$. -/
def joinForestIndex {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (wLo : Fin k_lo → ZMod 2) (wHi : Fin k_hi → ZMod 2) (j : Fin k'') : ZMod 2 :=
  if hlt : j.val < k_lo then
    wLo ⟨j.val, hlt⟩
  else
    wHi ⟨j.val - k_lo, by omega⟩

/-- Extracts the prefix $w_{\mathrm{lo}} : \mathrm{Fin}\ k_{\mathrm{lo}} \to \mathbb{F}_2$ of a
vector $w : \mathrm{Fin}\ k'' \to \mathbb{F}_2$. -/
def takeForestIndex {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (w : Fin k'' → ZMod 2) (j : Fin k_lo) : ZMod 2 :=
  w ⟨j.val, by omega⟩

/-- Extracts the suffix $w_{\mathrm{hi}} : \mathrm{Fin}\ k_{\mathrm{hi}} \to \mathbb{F}_2$ of a
vector $w : \mathrm{Fin}\ k'' \to \mathbb{F}_2$. -/
def dropForestIndex {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (w : Fin k'' → ZMod 2) (j : Fin k_hi) : ZMod 2 :=
  w ⟨k_lo + j.val, by omega⟩

theorem joinForestIndex_apply_lt {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (wLo : Fin k_lo → ZMod 2) (wHi : Fin k_hi → ZMod 2)
    (j : Fin k'') (hlt : j.val < k_lo) :
    joinForestIndex hk wLo wHi j = wLo ⟨j.val, hlt⟩ := by
  simp [joinForestIndex, hlt]

theorem joinForestIndex_apply_ge {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (wLo : Fin k_lo → ZMod 2) (wHi : Fin k_hi → ZMod 2)
    (j : Fin k'') (hge : ¬ (j.val < k_lo)) :
    joinForestIndex hk wLo wHi j = wHi ⟨j.val - k_lo, by omega⟩ := by
  simp [joinForestIndex, hge]

theorem takeForestIndex_apply {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (w : Fin k'' → ZMod 2) (j : Fin k_lo) :
    takeForestIndex hk w j = w ⟨j.val, by omega⟩ := by rfl

theorem dropForestIndex_apply {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (w : Fin k'' → ZMod 2) (j : Fin k_hi) :
    dropForestIndex hk w j = w ⟨k_lo + j.val, by omega⟩ := by rfl

@[simp]
theorem takeForestIndex_joinForestIndex {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (wLo : Fin k_lo → ZMod 2) (wHi : Fin k_hi → ZMod 2) :
    takeForestIndex hk (joinForestIndex hk wLo wHi) = wLo := by
  ext j
  simp [takeForestIndex, joinForestIndex, j.isLt]

@[simp]
theorem dropForestIndex_joinForestIndex {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (wLo : Fin k_lo → ZMod 2) (wHi : Fin k_hi → ZMod 2) :
    dropForestIndex hk (joinForestIndex hk wLo wHi) = wHi := by
  ext j
  have hnotlt : ¬ (k_lo + j.val < k_lo) := by omega
  simp [dropForestIndex, joinForestIndex, hnotlt]

@[simp]
theorem joinForestIndex_take_drop {k_lo k_hi k'' : ℕ} (hk : k_lo + k_hi = k'')
    (w : Fin k'' → ZMod 2) :
    joinForestIndex hk (takeForestIndex hk w) (dropForestIndex hk w) = w := by
  ext j
  by_cases hlt : j.val < k_lo
  · simp [joinForestIndex, takeForestIndex, hlt]
  · have heq : k_lo + (j.val - k_lo) = j.val := by omega
    simp [joinForestIndex, dropForestIndex, hlt, heq]

/-- The value stored at the root of the subtree indexed by $(w_{\mathrm{hi}}, v)$ in the
maximization forest for section $[x, y)$ of a `SplitSectionBasis`, obtained by maximizing over the
inner variables $w_{\mathrm{lo}} \in \mathbb{F}_2^{k_{\mathrm{lo}}}$ in Equation (8)
(`\label{mCBTMinSuccessive}`). -/
def maxForestSubtreeQ {n x z y kSL kSR kCL kCR k'' k' k_lo k_hi : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (hk : k_lo + k_hi = k'')
    (s : Fin n → ℝ) (wHi : Fin k_hi → ZMod 2) (v : Fin k' → ZMod 2) : ℝ :=
  univMax fun wLo : Fin k_lo → ZMod 2 ↦
    let w := joinForestIndex hk wLo wHi
    B.BL.cbtQ s (B.leftCosetIdx w v) + B.BR.cbtQ s (B.rightCosetIdx w v)

/-- Unfolding lemma for `maxForestSubtreeQ`. -/
theorem maxForestSubtreeQ_def {n x z y kSL kSR kCL kCR k'' k' k_lo k_hi : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (hk : k_lo + k_hi = k'')
    (s : Fin n → ℝ) (wHi : Fin k_hi → ZMod 2) (v : Fin k' → ZMod 2) :
    maxForestSubtreeQ B hk s wHi v =
      univMax fun wLo : Fin k_lo → ZMod 2 ↦
        let w := joinForestIndex hk wLo wHi
        B.BL.cbtQ s (B.leftCosetIdx w v) + B.BR.cbtQ s (B.rightCosetIdx w v) := by rfl

/-- **Equation (8) (`\label{mCBTMinSuccessive}`)**: The full CBT entry $T_{x,y}[v].q$ equals the
successive maximization over the outer tree path
$w_{\mathrm{hi}} \in \mathbb{F}_2^{k_{\mathrm{hi}}}$ of the inner maximization forest subtrees
`maxForestSubtreeQ B hk s wHi v`. -/
theorem cbtMaxCorrelation_eq_max_maxForestSubtreeQ
    {n x z y kSL kSR kCL kCR k'' k' k_lo k_hi : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (hk : k_lo + k_hi = k'')
    (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    B.cbtQ s v =
      univMax fun wHi : Fin k_hi → ZMod 2 ↦
        maxForestSubtreeQ B hk s wHi v := by
  rw [cbtMaxCorrelation_eq_max_add B s v]
  simp_rw [maxForestSubtreeQ_def]
  rw [← univMax_prod]
  let e : (Fin k_hi → ZMod 2) × (Fin k_lo → ZMod 2) ≃ (Fin k'' → ZMod 2) :=
    { toFun := fun p ↦ joinForestIndex hk p.2 p.1
      invFun := fun w ↦ (dropForestIndex hk w, takeForestIndex hk w)
      left_inv := fun ⟨wHi, wLo⟩ ↦ by simp
      right_inv := fun w ↦ joinForestIndex_take_drop hk w }
  exact (univMax_equiv e (fun w ↦
    B.BL.cbtQ s (B.leftCosetIdx w v) + B.BR.cbtQ s (B.rightCosetIdx w v))).symm

/-- Recursive binary-tree step of Equation (8) (`\label{mCBTMinSuccessive}`): each internal node
at depth $k_{\mathrm{lo}} + 1$ is the binary maximum of its two child subtrees at depth
$k_{\mathrm{lo}}$, indexed by the single bit $w_{k_{\mathrm{lo}}} \in \mathbb{F}_2$. -/
theorem maxForestSubtreeQ_step
    {n x z y kSL kSR kCL kCR k'' k' k_lo k_hi : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (hk : (k_lo + 1) + k_hi = k'')
    (s : Fin n → ℝ) (wHi : Fin k_hi → ZMod 2) (v : Fin k' → ZMod 2) :
    maxForestSubtreeQ B hk s wHi v =
      univMax fun b : ZMod 2 ↦
        maxForestSubtreeQ B (show k_lo + (k_hi + 1) = k'' by omega) s
          (Fin.cons b wHi) v := by
  simp_rw [maxForestSubtreeQ_def]
  rw [← univMax_prod]
  let e : ZMod 2 × (Fin k_lo → ZMod 2) ≃ (Fin (k_lo + 1) → ZMod 2) :=
    { toFun := fun p ↦ Fin.snoc p.2 p.1
      invFun := fun w ↦ (w (Fin.last k_lo), Fin.init w)
      left_inv := fun ⟨b, wLo⟩ ↦ Prod.ext (by simp) (by ext j; simp [Fin.init])
      right_inv := fun w ↦ Fin.snoc_init_self w }
  rw [← univMax_equiv e]
  refine univMax_congr fun ⟨b, wLo⟩ ↦ ?_
  have hw : joinForestIndex hk (e (b, wLo)) wHi =
      joinForestIndex (show k_lo + (k_hi + 1) = k'' by omega) wLo (Fin.cons b wHi) := by
    ext j
    by_cases hlt1 : j.val < k_lo
    · have hlt2 : j.val < k_lo + 1 := by omega
      simp [joinForestIndex, hlt1, hlt2, e, Fin.snoc]
    · by_cases heq : j.val = k_lo
      · have hlt2 : j.val < k_lo + 1 := by omega
        have hzero : (⟨j.val - k_lo, by omega⟩ : Fin (k_hi + 1)) = 0 := by ext; simp [heq]
        simp only [joinForestIndex, hlt1, hlt2, ↓reduceDIte, e, Equiv.coe_fn_mk, hzero,
          Fin.cons_zero]
        have hlast : (⟨j.val, hlt2⟩ : Fin (k_lo + 1)) = Fin.last k_lo := by ext; exact heq
        rw [hlast, Fin.snoc_last]
      · have hnot2 : ¬ (j.val < k_lo + 1) := by omega
        have hsucc : (⟨j.val - k_lo, by omega⟩ : Fin (k_hi + 1)) =
            (⟨j.val - (k_lo + 1), by omega⟩ : Fin k_hi).succ := by ext; dsimp; omega
        simp only [joinForestIndex, hlt1, hnot2, ↓reduceDIte, hsucc, Fin.cons_succ]
  rw [hw]

/-! ### Section III-B.1: Genuine Lemma 2 (`\label{lReduceShortened}`) & Equation (9) -/

private def splitEncodingEquiv {n x z y kSL kSR kCL kCR k'' k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k') :
    ((((Fin kSL ⊕ Fin kSR) ⊕ Fin k'') ⊕ Fin k') → ZMod 2) ≃ₗ[ZMod 2]
      puncturedSectionCode C x y hy :=
  B.Gp_gen_eq.encodingEquiv B.rows_linIndep_Gp

private lemma vecMul_splitGp_eq {n x z y kSL kSR kCL kCR k'' k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (uL : Fin kSL → ZMod 2) (uR : Fin kSR → ZMod 2)
    (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) :
    Sum.elim (Sum.elim (Sum.elim uL uR) w) v ᵥ* B.Gp =
      concatSectionWords hxz hzy (uL ᵥ* B.BL.Gs) (uR ᵥ* B.BR.Gs) +
        (Sum.elim w v ᵥ* Matrix.fromRows B.G'' B.G') := by
  have h1 : Sum.elim (Sum.elim (Sum.elim uL uR) w) v ᵥ* B.Gp =
      (uL ᵥ* concatCols hxz hzy B.BL.Gs 0) +
        (uR ᵥ* concatCols hxz hzy 0 B.BR.Gs) +
        ((w ᵥ* B.G'') + (v ᵥ* B.G')) := by
    ext j
    simp only [SplitSectionBasis.Gp_def, SplitSectionBasis.Gs_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Pi.add_apply]
    abel
  have h2 : Sum.elim w v ᵥ* Matrix.fromRows B.G'' B.G' = (w ᵥ* B.G'') + (v ᵥ* B.G') := by
    ext j
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rw [h1, h2, vecMul_concatCols, vecMul_concatCols, Matrix.vecMul_zero, Matrix.vecMul_zero,
    ← concatSectionWords_add, add_zero, zero_add]

private lemma splitRow_mem_punctured {n x z y kSL kSR kCL kCR k'' k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (r : Fin k'' ⊕ Fin k') :
    (Matrix.fromRows B.G'' B.G').row r ∈ puncturedSectionCode C x y hy := by
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B.Gp_gen_eq]
  cases r with
  | inl i =>
    have hrow : (Matrix.fromRows B.G'' B.G').row (Sum.inl i) = B.Gp.row (Sum.inl (Sum.inr i)) := by
      ext j; simp [SplitSectionBasis.Gp_def, SplitSectionBasis.Gs_def, Matrix.row]
    rw [hrow]
    exact Matrix.row_mem_generatedBy B.Gp (Sum.inl (Sum.inr i))
  | inr j =>
    have hrow : (Matrix.fromRows B.G'' B.G').row (Sum.inr j) = B.Gp.row (Sum.inr j) := by
      ext c; simp [SplitSectionBasis.Gp_def, Matrix.row]
    rw [hrow]
    exact Matrix.row_mem_generatedBy B.Gp (Sum.inr j)

/-- Left shortened-code residual matrix for projecting phase-$i$ rows into phase-$i_0$'s
`SplitSectionBasis` $G_{i_0,x,y}^{(p)}$. -/
def subforestShortL {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ') :
    Matrix (Fin kᵢ'' ⊕ Fin kᵢ') (Fin kSL₀) (ZMod 2) :=
  Matrix.of fun r c ↦
    (splitEncodingEquiv B₀).symm
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩
      (Sum.inl (Sum.inl (Sum.inl c)))

/-- Right shortened-code residual matrix for projecting phase-$i$ rows into phase-$i_0$'s
`SplitSectionBasis` $G_{i_0,x,y}^{(p)}$. -/
def subforestShortR {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ') :
    Matrix (Fin kᵢ'' ⊕ Fin kᵢ') (Fin kSR₀) (ZMod 2) :=
  Matrix.of fun r c ↦
    (splitEncodingEquiv B₀).symm
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩
      (Sum.inl (Sum.inl (Sum.inr c)))

/-- **Constructed design-time transition matrix $M_{i,x,y}$ of Lemma 2**
(`\label{lReduceShortened}`), mapping
$(\overline{w}, \overline{v}) \in \mathbb{F}_2^{k_i''} \times \mathbb{F}_2^{k_i'}$ to
$(w, v) \in \mathbb{F}_2^{k_{i_0}''} \times \mathbb{F}_2^{k_{i_0}'}$ in Equation (9)
(`\label{mSubforestReduction}`). -/
def subforestM {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ') :
    Matrix (Fin kᵢ'' ⊕ Fin kᵢ') (Fin k₀'' ⊕ Fin k₀') (ZMod 2) :=
  Matrix.of fun r c ↦
    let coeff := (splitEncodingEquiv B₀).symm
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩
    match c with
    | Sum.inl j => coeff (Sum.inl (Sum.inr j))
    | Sum.inr j => coeff (Sum.inr j)

/-- **Decomposition identity for `subforestM` (Lemma 2 proof)**: For every
$(\overline{w}, \overline{v})$, $(w, v) = (\overline{w}, \overline{v}) M_{i,x,y}$ satisfies
Equation (9) modulo $s_{x,z}(C_0) \oplus s_{z,y}(C_0)$. -/
theorem subforestM_decomp
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (wBar : Fin kᵢ'' → ZMod 2) (vBar : Fin kᵢ' → ZMod 2) :
    concatSectionWords hxz hzy
      ((Sum.elim wBar vBar ᵥ* subforestShortL hp B₀ Bᵢ) ᵥ* B₀.BL.Gs)
      ((Sum.elim wBar vBar ᵥ* subforestShortR hp B₀ Bᵢ) ᵥ* B₀.BR.Gs) +
    ((Sum.elim wBar vBar ᵥ* subforestM hp B₀ Bᵢ) ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
      (wBar ᵥ* Bᵢ.G'') + (vBar ᵥ* Bᵢ.G') := by
  have hrow : ∀ r : Fin kᵢ'' ⊕ Fin kᵢ',
      concatSectionWords hxz hzy
        ((subforestShortL hp B₀ Bᵢ).row r ᵥ* B₀.BL.Gs)
        ((subforestShortR hp B₀ Bᵢ).row r ᵥ* B₀.BR.Gs) +
      ((subforestM hp B₀ Bᵢ).row r ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
        (Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r := by
    intro r
    let coeff := (splitEncodingEquiv B₀).symm
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩
    have helim :
        Sum.elim (Sum.elim (Sum.elim ((subforestShortL hp B₀ Bᵢ).row r)
          ((subforestShortR hp B₀ Bᵢ).row r))
          ((subforestM hp B₀ Bᵢ).row r ∘ Sum.inl))
          ((subforestM hp B₀ Bᵢ).row r ∘ Sum.inr) = coeff := by
      ext x; rcases x with ((i | i) | i) | i <;> rfl
    have heq := B₀.Gp_gen_eq.vecMul_encodingEquiv_symm_apply B₀.rows_linIndep_Gp
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩
    have hMrow : Sum.elim ((subforestM hp B₀ Bᵢ).row r ∘ Sum.inl)
        ((subforestM hp B₀ Bᵢ).row r ∘ Sum.inr) = (subforestM hp B₀ Bᵢ).row r := by
      ext x; cases x <;> rfl
    rw [← hMrow, ← vecMul_splitGp_eq, helim]
    exact heq
  have hlin : ∀ (u : Fin kᵢ'' ⊕ Fin kᵢ' → ZMod 2),
      concatSectionWords hxz hzy
        ((u ᵥ* subforestShortL hp B₀ Bᵢ) ᵥ* B₀.BL.Gs)
        ((u ᵥ* subforestShortR hp B₀ Bᵢ) ᵥ* B₀.BR.Gs) +
      ((u ᵥ* subforestM hp B₀ Bᵢ) ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
        u ᵥ* Matrix.fromRows Bᵢ.G'' Bᵢ.G' := by
    intro u
    ext j
    have hsum :
        (concatSectionWords hxz hzy
          ((u ᵥ* subforestShortL hp B₀ Bᵢ) ᵥ* B₀.BL.Gs)
          ((u ᵥ* subforestShortR hp B₀ Bᵢ) ᵥ* B₀.BR.Gs) +
        ((u ᵥ* subforestM hp B₀ Bᵢ) ᵥ* Matrix.fromRows B₀.G'' B₀.G')) j =
          ∑ r : Fin kᵢ'' ⊕ Fin kᵢ', u r *
            (concatSectionWords hxz hzy
              ((subforestShortL hp B₀ Bᵢ).row r ᵥ* B₀.BL.Gs)
              ((subforestShortR hp B₀ Bᵢ).row r ᵥ* B₀.BR.Gs) +
            ((subforestM hp B₀ Bᵢ).row r ᵥ* Matrix.fromRows B₀.G'' B₀.G')) j := by
      by_cases hlt : j.val < z - x
      · simp only [Pi.add_apply, concatSectionWords_apply_lt hxz hzy _ _ j hlt, Matrix.vecMul,
          dotProduct, Matrix.row, Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> rw [Finset.sum_comm] <;> simp_rw [mul_assoc]
      · simp only [Pi.add_apply, concatSectionWords_apply_ge hxz hzy _ _ j hlt, Matrix.vecMul,
          dotProduct, Matrix.row, Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> rw [Finset.sum_comm] <;> simp_rw [mul_assoc]
    rw [hsum]
    simp_rw [hrow]
    rfl
  rw [hlin (Sum.elim wBar vBar)]
  ext j
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

/-- **Uniqueness of `subforestM` (Lemma 2 proof)**: Any matrix $M'$ satisfying Equation (9)
modulo $s_{x,z}(C_0) \oplus s_{z,y}(C_0)$ equals `subforestM hp B₀ Bᵢ`. -/
theorem subforestM_unique
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (SL' : Matrix (Fin kᵢ'' ⊕ Fin kᵢ') (Fin kSL₀) (ZMod 2))
    (SR' : Matrix (Fin kᵢ'' ⊕ Fin kᵢ') (Fin kSR₀) (ZMod 2))
    (M' : Matrix (Fin kᵢ'' ⊕ Fin kᵢ') (Fin k₀'' ⊕ Fin k₀') (ZMod 2))
    (h : ∀ wBar vBar,
      concatSectionWords hxz hzy
        ((Sum.elim wBar vBar ᵥ* SL') ᵥ* B₀.BL.Gs)
        ((Sum.elim wBar vBar ᵥ* SR') ᵥ* B₀.BR.Gs) +
      ((Sum.elim wBar vBar ᵥ* M') ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
        (wBar ᵥ* Bᵢ.G'') + (vBar ᵥ* Bᵢ.G')) :
    M' = subforestM hp B₀ Bᵢ := by
  ext r c
  have hrow_eq :
      concatSectionWords hxz hzy (SL'.row r ᵥ* B₀.BL.Gs) (SR'.row r ᵥ* B₀.BR.Gs) +
        (M'.row r ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
      (Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r := by
    cases r with
    | inl i =>
      have h1 := h (Pi.single i 1) 0
      have hsel : Sum.elim (Pi.single i (1 : ZMod 2)) (0 : Fin kᵢ' → ZMod 2) =
          Pi.single (Sum.inl i) 1 := by
        ext x; cases x <;> simp [Pi.single_apply]
      rw [hsel] at h1
      ext c
      have h1c := congr_fun h1 c
      simpa [Matrix.single_vecMul, Matrix.row, Matrix.fromRows_apply_inl] using h1c
    | inr j =>
      have h1 := h 0 (Pi.single j 1)
      have hsel : Sum.elim (0 : Fin kᵢ'' → ZMod 2) (Pi.single j (1 : ZMod 2)) =
          Pi.single (Sum.inr j) 1 := by
        ext x; cases x <;> simp [Pi.single_apply]
      rw [hsel] at h1
      ext c
      have h1c := congr_fun h1 c
      simpa [Matrix.single_vecMul, Matrix.row, Matrix.fromRows_apply_inr] using h1c
  let cVec : (((Fin kSL₀ ⊕ Fin kSR₀) ⊕ Fin k₀'') ⊕ Fin k₀') → ZMod 2 :=
    Sum.elim (Sum.elim (Sum.elim (SL'.row r) (SR'.row r)) (M'.row r ∘ Sum.inl))
      (M'.row r ∘ Sum.inr)
  have henc : splitEncodingEquiv B₀ cVec =
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩ := by
    apply Subtype.ext
    change ((B₀.Gp_gen_eq.encodingEquiv B₀.rows_linIndep_Gp) cVec : Fin (y - x) → ZMod 2) = _
    rw [B₀.Gp_gen_eq.coe_encodingEquiv_apply B₀.rows_linIndep_Gp]
    have hMrow : Sum.elim (M'.row r ∘ Sum.inl) (M'.row r ∘ Sum.inr) = M'.row r := by
      ext x; cases x <;> rfl
    change cVec ᵥ* B₀.Gp = _
    rw [vecMul_splitGp_eq, hMrow]
    exact hrow_eq
  have hsymm : cVec = (splitEncodingEquiv B₀).symm
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩ := by
    rw [← henc]
    exact ((splitEncodingEquiv B₀).symm_apply_apply cVec).symm
  cases c with
  | inl j =>
    have := congr_fun hsymm (Sum.inl (Sum.inr j))
    simpa [cVec, subforestM, Matrix.row] using this
  | inr j =>
    have := congr_fun hsymm (Sum.inr j)
    simpa [cVec, subforestM, Matrix.row] using this

/-- **Literal Equation (9) (`\label{mSubforestReduction}`)**: Whenever every row of
$\begin{pmatrix} G_{i,x,y}'' \\ G_{i,x,y}' \end{pmatrix}$ lies in the row span of
$\begin{pmatrix} G_{i_0,x,y}'' \\ G_{i_0,x,y}' \end{pmatrix}$ (i.e., reduced modulo
$s_{x,z}(C_0) \oplus s_{z,y}(C_0)$), the transition matrix `subforestM hp B₀ Bᵢ` satisfies
exact equality:
$\begin{pmatrix} w & v \end{pmatrix} \begin{pmatrix} G_{i_0,x,y}'' \\ G_{i_0,x,y}' \end{pmatrix} =
 \begin{pmatrix} \overline{w} & \overline{v} \end{pmatrix}
 \begin{pmatrix} G_{i,x,y}'' \\ G_{i,x,y}' \end{pmatrix}$. -/
theorem subforestM_eq_exact_of_mem_span
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hspan : ∀ r : Fin kᵢ'' ⊕ Fin kᵢ',
      (Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r ∈ (Matrix.fromRows B₀.G'' B₀.G').generatedBy)
    (wBar : Fin kᵢ'' → ZMod 2) (vBar : Fin kᵢ' → ZMod 2) :
    (Sum.elim wBar vBar ᵥ* subforestM hp B₀ Bᵢ) ᵥ* Matrix.fromRows B₀.G'' B₀.G' =
      (wBar ᵥ* Bᵢ.G'') + (vBar ᵥ* Bᵢ.G') := by
  have hzero : subforestShortL hp B₀ Bᵢ = 0 ∧ subforestShortR hp B₀ Bᵢ = 0 := by
    have hrow : ∀ r, (subforestShortL hp B₀ Bᵢ).row r = 0 ∧
        (subforestShortR hp B₀ Bᵢ).row r = 0 := by
      intro r
      rcases Matrix.mem_generatedBy_iff.mp (hspan r) with ⟨m, hm⟩
      let cVec : (((Fin kSL₀ ⊕ Fin kSR₀) ⊕ Fin k₀'') ⊕ Fin k₀') → ZMod 2 :=
        Sum.elim (Sum.elim (Sum.elim 0 0) (m ∘ Sum.inl)) (m ∘ Sum.inr)
      have henc : splitEncodingEquiv B₀ cVec =
          ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩ := by
        apply Subtype.ext
        change ((B₀.Gp_gen_eq.encodingEquiv B₀.rows_linIndep_Gp) cVec : Fin (y - x) → ZMod 2) = _
        rw [B₀.Gp_gen_eq.coe_encodingEquiv_apply B₀.rows_linIndep_Gp]
        have hmrow : Sum.elim (m ∘ Sum.inl) (m ∘ Sum.inr) = m := by
          ext x; cases x <;> rfl
        change cVec ᵥ* B₀.Gp = _
        rw [vecMul_splitGp_eq, hmrow, Matrix.zero_vecMul, Matrix.zero_vecMul,
          concatSectionWords_zero, zero_add]
        exact hm
      have hsymm : cVec = (splitEncodingEquiv B₀).symm
          ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row r, hp (splitRow_mem_punctured Bᵢ r)⟩ := by
        rw [← henc]
        exact ((splitEncodingEquiv B₀).symm_apply_apply cVec).symm
      constructor <;> ext c
      · have := congr_fun hsymm (Sum.inl (Sum.inl (Sum.inl c)))
        simpa [cVec, subforestShortL, Matrix.row] using this.symm
      · have := congr_fun hsymm (Sum.inl (Sum.inl (Sum.inr c)))
        simpa [cVec, subforestShortR, Matrix.row] using this.symm
    exact ⟨Matrix.ext fun r c ↦ congr_fun (hrow r).1 c,
      Matrix.ext fun r c ↦ congr_fun (hrow r).2 c⟩
  have hdec := subforestM_decomp hp B₀ Bᵢ wBar vBar
  rw [hzero.1, hzero.2, Matrix.vecMul_zero, Matrix.vecMul_zero, Matrix.zero_vecMul,
    Matrix.zero_vecMul, concatSectionWords_zero, zero_add] at hdec
  exact hdec

/-- **Top-row identity block of $M_{i,x,y}$ (Lemma 2 proof)**: When $G_{i,x,y}''$ occupies the
top $k_{i,x,y}''$ rows of $G_{i_0,x,y}''$, the top $k_{i,x,y}''$ rows of `subforestM hp B₀ Bᵢ`
form the block $\begin{pmatrix} I_{k_i''} & 0 & 0 \end{pmatrix}$. -/
theorem subforestM_top_rows_eq_id
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'')
    (hG''_nested : ∀ r : Fin kᵢ'', Bᵢ.G''.row r = B₀.G''.row ⟨r.val, by omega⟩)
    (r : Fin kᵢ'') :
    (∀ j : Fin k₀'', subforestM hp B₀ Bᵢ (Sum.inl r) (Sum.inl j) =
      if j.val = r.val then 1 else 0) ∧
    (∀ j : Fin k₀', subforestM hp B₀ Bᵢ (Sum.inl r) (Sum.inr j) = 0) := by
  let eIdx : (((Fin kSL₀ ⊕ Fin kSR₀) ⊕ Fin k₀'') ⊕ Fin k₀') :=
    Sum.inl (Sum.inr ⟨r.val, by omega⟩)
  have henc : splitEncodingEquiv B₀ (Pi.single eIdx 1) =
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row (Sum.inl r),
        hp (splitRow_mem_punctured Bᵢ (Sum.inl r))⟩ := by
    apply Subtype.ext
    change ((B₀.Gp_gen_eq.encodingEquiv B₀.rows_linIndep_Gp) (Pi.single eIdx 1) :
      Fin (y - x) → ZMod 2) = _
    rw [B₀.Gp_gen_eq.coe_encodingEquiv_apply B₀.rows_linIndep_Gp]
    change Pi.single eIdx 1 ᵥ* B₀.Gp = Bᵢ.G''.row r
    rw [Matrix.single_vecMul, hG''_nested r]
    ext c
    simp [SplitSectionBasis.Gp_def, SplitSectionBasis.Gs_def, Matrix.row, eIdx]
  have hsymm : Pi.single eIdx (1 : ZMod 2) = (splitEncodingEquiv B₀).symm
      ⟨(Matrix.fromRows Bᵢ.G'' Bᵢ.G').row (Sum.inl r),
        hp (splitRow_mem_punctured Bᵢ (Sum.inl r))⟩ := by
    rw [← henc]
    exact ((splitEncodingEquiv B₀).symm_apply_apply _).symm
  constructor
  · intro j
    have := congr_fun hsymm (Sum.inl (Sum.inr j))
    dsimp only [subforestM, Matrix.of_apply]
    rw [← this, Pi.single_apply]
    by_cases hj : j.val = r.val
    · have hfeq : (Sum.inl (Sum.inr j) : (((Fin kSL₀ ⊕ Fin kSR₀) ⊕ Fin k₀'') ⊕ Fin k₀')) =
          eIdx := by
        dsimp [eIdx]; congr 2; ext; exact hj
      simp [hfeq, hj]
    · have hfne : (Sum.inl (Sum.inr j) : (((Fin kSL₀ ⊕ Fin kSR₀) ⊕ Fin k₀'') ⊕ Fin k₀')) ≠
          eIdx := by
        intro h; apply hj
        have := congrArg Fin.val (Sum.inr.inj (Sum.inl.inj h))
        simpa using this
      simp [hfne, hj]
  · intro j
    have := congr_fun hsymm (Sum.inr j)
    dsimp only [subforestM, Matrix.of_apply]
    rw [← this, Pi.single_apply]
    simp [eIdx]

/-- Outer subtree path $w_{\mathrm{hi}}(\overline{v}) \in \mathbb{F}_2^{k_{\mathrm{rem}}}$
extracted from `subforestM hp B₀ Bᵢ` for phase-$i$ coset index $\overline{v}$. -/
def subforestWHi
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'') (vBar : Fin kᵢ' → ZMod 2) : Fin k_rem → ZMod 2 :=
  dropForestIndex hk ((Sum.elim 0 vBar ᵥ* subforestM hp B₀ Bᵢ) ∘ Sum.inl)

/-- Inner low-index shift $\Delta(\overline{v}) \in \mathbb{F}_2^{k_i''}$ extracted from
`subforestM hp B₀ Bᵢ` (vanishes whenever $G_{i,x,y}'$ is reduced modulo $G_{i,x,y}''$). -/
def subforestWLoShift
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'') (vBar : Fin kᵢ' → ZMod 2) : Fin kᵢ'' → ZMod 2 :=
  takeForestIndex hk ((Sum.elim 0 vBar ᵥ* subforestM hp B₀ Bᵢ) ∘ Sum.inl)

/-- Tree index $v(\overline{v}) \in \mathbb{F}_2^{k_{i_0}'}$ extracted from `subforestM hp B₀ Bᵢ`
for phase-$i$ coset index $\overline{v}$. -/
def subforestTreeIdx
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (vBar : Fin kᵢ' → ZMod 2) : Fin k₀' → ZMod 2 :=
  (Sum.elim 0 vBar ᵥ* subforestM hp B₀ Bᵢ) ∘ Sum.inr

/-- Under top-row nesting, $(\overline{w}, \overline{v}) M_{i,x,y}$ splits cleanly into
$w = \mathrm{joinForestIndex}(\overline{w} + \Delta(\overline{v}), w_{\mathrm{hi}}(\overline{v}))$
and $v = v(\overline{v})$ (so $w_{\mathrm{hi}}$ and $v$ depend only on $\overline{v}$, and
$w_j = \overline{w}_j$ whenever $\Delta(\overline{v}) = 0$). -/
theorem subforestM_vecMul_split
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'')
    (hG''_nested : ∀ r : Fin kᵢ'', Bᵢ.G''.row r = B₀.G''.row ⟨r.val, by omega⟩)
    (wBar : Fin kᵢ'' → ZMod 2) (vBar : Fin kᵢ' → ZMod 2) :
    ((Sum.elim wBar vBar ᵥ* subforestM hp B₀ Bᵢ) ∘ Sum.inl =
      joinForestIndex hk (wBar + subforestWLoShift hp B₀ Bᵢ hk vBar)
        (subforestWHi hp B₀ Bᵢ hk vBar)) ∧
    ((Sum.elim wBar vBar ᵥ* subforestM hp B₀ Bᵢ) ∘ Sum.inr =
      subforestTreeIdx hp B₀ Bᵢ vBar) := by
  have htop := subforestM_top_rows_eq_id hp B₀ Bᵢ hk hG''_nested
  constructor
  · ext j
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    have hL : ∑ r : Fin kᵢ'', wBar r * subforestM hp B₀ Bᵢ (Sum.inl r) (Sum.inl j) =
        if hlt : j.val < kᵢ'' then wBar ⟨j.val, hlt⟩ else 0 := by
      simp_rw [fun r ↦ (htop r).1 j]
      by_cases hlt : j.val < kᵢ''
      · rw [Fintype.sum_eq_single (⟨j.val, hlt⟩ : Fin kᵢ'')]
        · simp [hlt]
        · intro r hr
          have hne : j.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
          simp [hne]
      · simp only [hlt, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : j.val ≠ r.val := by omega
        simp [hne]
    rw [hL]
    by_cases hlt : j.val < kᵢ''
    · simp only [hlt, ↓reduceDIte, joinForestIndex, Pi.add_apply, subforestWLoShift,
        takeForestIndex, Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Fin.eta]
    · have heq : kᵢ'' + (j.val - kᵢ'') = j.val := by omega
      simp only [hlt, ↓reduceDIte, zero_add, joinForestIndex, subforestWHi, dropForestIndex,
        Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, heq, Fin.eta]
  · ext j
    simp only [Function.comp_apply, subforestTreeIdx, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add]
    have hL : ∑ r : Fin kᵢ'', wBar r * subforestM hp B₀ Bᵢ (Sum.inl r) (Sum.inr j) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [(htop r).2 j, mul_zero]
    rw [hL, zero_add]

/-- **Lemma 2 (`\label{lReduceShortened}`, Section III-B.1)**:
Given `SplitSectionBasis` decompositions $B_0$ (for $C_0$) and $B_i$ (for $C_i$) on a split
section $x \le z \le y \le n$ with $p_{x,y}(C_i) \le p_{x,y}(C_0)$, **Condition (7)**
(`\label{sSubsectionNoShortChange}`: $s_{x,z}(C_i) = s_{x,z}(C_0)$ and
$s_{z,y}(C_i) = s_{z,y}(C_0)$), and top-row nesting of $G_{i,x,y}''$ inside $G_{i_0,x,y}''$,
every phase-$i$ CBT entry `Bᵢ.cbtQ s vBar` equals the exact subtree root value `maxForestSubtreeQ`
of the phase-$i_0$ maximization forest at
$(w_{\mathrm{hi}}(\overline{v}), v(\overline{v}))$. -/
theorem lemma2_maxForest_subtree_reduction
    {n x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    {C₀ Cᵢ : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (hp : puncturedSectionCode Cᵢ x y hy ≤ puncturedSectionCode C₀ x y hy)
    (hL : shortenedSectionCode Cᵢ x z (hzy.trans hy) = shortenedSectionCode C₀ x z (hzy.trans hy))
    (hR : shortenedSectionCode Cᵢ z y hy = shortenedSectionCode C₀ z y hy)
    (B₀ : SplitSectionBasis C₀ hxz hzy hy kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis Cᵢ hxz hzy hy kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'')
    (hG''_nested : ∀ r : Fin kᵢ'', Bᵢ.G''.row r = B₀.G''.row ⟨r.val, by omega⟩)
    (s : Fin n → ℝ) (vBar : Fin kᵢ' → ZMod 2) :
    Bᵢ.cbtQ s vBar =
      maxForestSubtreeQ B₀ hk s (subforestWHi hp B₀ Bᵢ hk vBar)
        (subforestTreeIdx hp B₀ Bᵢ vBar) := by
  rw [cbtMaxCorrelation_eq_max_add Bᵢ s vBar, maxForestSubtreeQ_def]
  have hcosets : ∀ wBar : Fin kᵢ'' → ZMod 2,
      let w := joinForestIndex hk (wBar + subforestWLoShift hp B₀ Bᵢ hk vBar)
        (subforestWHi hp B₀ Bᵢ hk vBar)
      let v := subforestTreeIdx hp B₀ Bᵢ vBar
      Bᵢ.BL.cbtQ s (Bᵢ.leftCosetIdx wBar vBar) = B₀.BL.cbtQ s (B₀.leftCosetIdx w v) ∧
      Bᵢ.BR.cbtQ s (Bᵢ.rightCosetIdx wBar vBar) = B₀.BR.cbtQ s (B₀.rightCosetIdx w v) := by
    intro wBar
    dsimp only
    let w := joinForestIndex hk (wBar + subforestWLoShift hp B₀ Bᵢ hk vBar)
      (subforestWHi hp B₀ Bᵢ hk vBar)
    let v := subforestTreeIdx hp B₀ Bᵢ vBar
    have hsplit := subforestM_vecMul_split hp B₀ Bᵢ hk hG''_nested wBar vBar
    have hM : Sum.elim wBar vBar ᵥ* subforestM hp B₀ Bᵢ = Sum.elim w v := by
      ext r; cases r with
      | inl j => exact congr_fun hsplit.1 j
      | inr j => exact congr_fun hsplit.2 j
    have hdec := subforestM_decomp hp B₀ Bᵢ wBar vBar
    rw [hM] at hdec
    have hM_eq : Sum.elim w v ᵥ* Matrix.fromRows B₀.G'' B₀.G' = (w ᵥ* B₀.G'') + (v ᵥ* B₀.G') := by
      ext j; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
    rw [hM_eq] at hdec
    constructor
    · rw [SectionBasis.cbtQ_def, SectionBasis.cbtQ_def]
      apply cosetMaxCorrelation_congr_set
      ext c
      rw [mem_sectionCosetOfRep_iff, mem_sectionCosetOfRep_iff, hL]
      have hproj := congrArg (leftSectionProj hzy) hdec
      simp only [leftSectionProj_add, leftSectionProj_concatSectionWords,
        SplitSectionBasis.G''_def, SplitSectionBasis.G'_def,
        leftSectionProj_vecMul_concatCols] at hproj
      have htrᵢ := Bᵢ.left_transition_eq wBar vBar
      have htr₀ := B₀.left_transition_eq w v
      have hdiff : (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') -
          (B₀.leftCosetIdx w v ᵥ* B₀.BL.G') ∈ shortenedSectionCode C₀ x z (hzy.trans hy) := by
        have hEq : (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') -
            (B₀.leftCosetIdx w v ᵥ* B₀.BL.G') =
            ((Sum.elim wBar vBar ᵥ* subforestShortL hp B₀ Bᵢ) ᵥ* B₀.BL.Gs) +
              ((Sum.elim w v ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) -
              ((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) := by
          have h1 : (wBar ᵥ* Bᵢ.G00) + (vBar ᵥ* Bᵢ.G10) =
              ((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) +
                (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') := by
            rw [Bᵢ.leftCosetIdx_def]; exact htrᵢ.symm
          have h2 : (w ᵥ* B₀.G00) + (v ᵥ* B₀.G10) =
              ((Sum.elim w v ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) +
                (B₀.leftCosetIdx w v ᵥ* B₀.BL.G') := by
            rw [B₀.leftCosetIdx_def]; exact htr₀.symm
          rw [h1, h2] at hproj
          calc (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') - (B₀.leftCosetIdx w v ᵥ* B₀.BL.G')
              = (((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) +
                  (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G')) -
                (((Sum.elim w v ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) +
                  (B₀.leftCosetIdx w v ᵥ* B₀.BL.G')) +
                ((Sum.elim w v ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) -
                ((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) := by abel
            _ = _ := by rw [← hproj]; abel
        rw [hEq]
        refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B₀.BL.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
        · rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B₀.BL.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
        · rw [← hL, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp Bᵢ.BL.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
      constructor
      · intro hc
        have : c - (B₀.leftCosetIdx w v ᵥ* B₀.BL.G') =
            (c - (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G')) +
              ((Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') - (B₀.leftCosetIdx w v ᵥ* B₀.BL.G')) := by
          abel
        rw [this]; exact Submodule.add_mem _ hc hdiff
      · intro hc
        have : c - (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') =
            (c - (B₀.leftCosetIdx w v ᵥ* B₀.BL.G')) -
              ((Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') - (B₀.leftCosetIdx w v ᵥ* B₀.BL.G')) := by
          abel
        rw [this]; exact Submodule.sub_mem _ hc hdiff
    · rw [SectionBasis.cbtQ_def, SectionBasis.cbtQ_def]
      apply cosetMaxCorrelation_congr_set
      ext c
      rw [mem_sectionCosetOfRep_iff, mem_sectionCosetOfRep_iff, hR]
      have hproj := congrArg (rightSectionProj hxz) hdec
      simp only [rightSectionProj_add, rightSectionProj_concatSectionWords,
        SplitSectionBasis.G''_def, SplitSectionBasis.G'_def,
        rightSectionProj_vecMul_concatCols] at hproj
      have htrᵢ := Bᵢ.right_transition_eq wBar vBar
      have htr₀ := B₀.right_transition_eq w v
      have hdiff : (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') -
          (B₀.rightCosetIdx w v ᵥ* B₀.BR.G') ∈ shortenedSectionCode C₀ z y hy := by
        have hEq : (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') -
            (B₀.rightCosetIdx w v ᵥ* B₀.BR.G') =
            ((Sum.elim wBar vBar ᵥ* subforestShortR hp B₀ Bᵢ) ᵥ* B₀.BR.Gs) +
              ((Sum.elim w v ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) -
              ((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) := by
          have h1 : (wBar ᵥ* Bᵢ.G01) + (vBar ᵥ* Bᵢ.G11) =
              ((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) +
                (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') := by
            rw [Bᵢ.rightCosetIdx_def]; exact htrᵢ.symm
          have h2 : (w ᵥ* B₀.G01) + (v ᵥ* B₀.G11) =
              ((Sum.elim w v ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) +
                (B₀.rightCosetIdx w v ᵥ* B₀.BR.G') := by
            rw [B₀.rightCosetIdx_def]; exact htr₀.symm
          rw [h1, h2] at hproj
          calc (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') - (B₀.rightCosetIdx w v ᵥ* B₀.BR.G')
              = (((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) +
                  (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G')) -
                (((Sum.elim w v ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) +
                  (B₀.rightCosetIdx w v ᵥ* B₀.BR.G')) +
                ((Sum.elim w v ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) -
                ((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) := by abel
            _ = _ := by rw [← hproj]; abel
        rw [hEq]
        refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B₀.BR.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
        · rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B₀.BR.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
        · rw [← hR, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp Bᵢ.BR.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
      constructor
      · intro hc
        have : c - (B₀.rightCosetIdx w v ᵥ* B₀.BR.G') =
            (c - (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G')) +
              ((Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') - (B₀.rightCosetIdx w v ᵥ* B₀.BR.G')) := by
          abel
        rw [this]; exact Submodule.add_mem _ hc hdiff
      · intro hc
        have : c - (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') =
            (c - (B₀.rightCosetIdx w v ᵥ* B₀.BR.G')) -
              ((Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') - (B₀.rightCosetIdx w v ᵥ* B₀.BR.G')) := by
          abel
        rw [this]; exact Submodule.sub_mem _ hc hdiff
  let e : (Fin kᵢ'' → ZMod 2) ≃ (Fin kᵢ'' → ZMod 2) :=
    Equiv.addRight (subforestWLoShift hp B₀ Bᵢ hk vBar)
  symm
  rw [← univMax_equiv e]
  symm
  refine univMax_congr fun wBar ↦ ?_
  rw [(hcosets wBar).1, (hcosets wBar).2]
  rfl

/-- Monotonicity of punctured section codes of $\overline{\mathcal{C}}^{(i)}$ across arbitrary
phases $i_0 \le i \le l$. -/
theorem puncturedSectionCode_extendedKernelCode_antitone {l i₀ i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (h0i : i₀ ≤ i) (hi : i ≤ l) (hy : y ≤ l) :
    puncturedSectionCode (extendedKernelCode K i hi) x y (by omega) ≤
      puncturedSectionCode (extendedKernelCode K i₀ (by omega)) x y (by omega) := by
  induction i with
  | zero =>
    have h0 : i₀ = 0 := by omega
    subst h0; exact le_rfl
  | succ m ih =>
    by_cases hle : i₀ ≤ m
    · exact (puncturedSectionCode_extendedKernelCode_succ_le K hi hy).trans (ih hle (by omega))
    · have heq : i₀ = m + 1 := by omega
      subst heq; exact le_rfl

/-- **Lemma 2 instantiated on extended kernel codes $\overline{\mathcal{C}}^{(i_0)}$ and
$\overline{\mathcal{C}}^{(i)}$ ($i_0 \le i \le l$)**: For $y \le l$, the punctured-code
inclusion $p_{x,y}(\overline{\mathcal{C}}^{(i)}) \le p_{x,y}(\overline{\mathcal{C}}^{(i_0)})$
holds automatically, so Condition (7) and top-row nesting yield direct subforest reuse. -/
theorem lemma2_extendedKernelCode_subtree_reduction
    {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (h0i : i₀ ≤ i) (hi : i ≤ l)
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (hL : shortenedSectionCode (extendedKernelCode K i hi) x z (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) x z (by omega))
    (hR : shortenedSectionCode (extendedKernelCode K i hi) z y (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) z y (by omega))
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'')
    (hG''_nested : ∀ r : Fin kᵢ'', Bᵢ.G''.row r = B₀.G''.row ⟨r.val, by omega⟩)
    (s : Fin (l + 1) → ℝ) (vBar : Fin kᵢ' → ZMod 2) :
    let hp := puncturedSectionCode_extendedKernelCode_antitone K h0i hi hy
    Bᵢ.cbtQ s vBar =
      maxForestSubtreeQ B₀ hk s (subforestWHi hp B₀ Bᵢ hk vBar)
        (subforestTreeIdx hp B₀ Bᵢ vBar) :=
  lemma2_maxForest_subtree_reduction
    (puncturedSectionCode_extendedKernelCode_antitone K h0i hi hy)
    hL hR B₀ Bᵢ hk hG''_nested s vBar

/-! ### Section III-B.1: Remark 1 (Simultaneously Nested Bases via Elementary Row Operations) -/

private lemma exists_fin_compl_extension {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {U S P : Submodule (ZMod 2) V} (hUS : U ≤ S) (hSP : S ≤ P)
    {k : ℕ} {g : Fin k → V}
    (hg_in : ∀ i, g i ∈ S)
    (hg_li : LinearIndependent (ZMod 2) (fun i ↦ Submodule.Quotient.mk (p := U) (g i))) :
    ∃ (m : ℕ) (h : Fin m → V),
      (∀ j, h j ∈ P) ∧
      LinearIndependent (ZMod 2)
        (fun x : Fin k ⊕ Fin m ↦ Submodule.Quotient.mk (p := U) (Sum.elim g h x)) ∧
      U ⊔ Submodule.span (ZMod 2) (Set.range (Sum.elim g h)) = P := by
  let qg : Fin k → V ⧸ U := fun i ↦ Submodule.Quotient.mk (g i)
  let qP : Submodule (ZMod 2) (V ⧸ U) := P.map U.mkQ
  have hsub : Set.range qg ⊆ (qP : Set (V ⧸ U)) := by
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_map_of_mem (hSP (hg_in i))
  let hli_id := hg_li.linearIndepOn_id
  let t := hli_id.extend hsub
  have hqg_sub : Set.range qg ⊆ t := hli_id.subset_extend hsub
  have ht_sub : t ⊆ (qP : Set (V ⧸ U)) := hli_id.extend_subset hsub
  have ht_li : LinearIndepOn (ZMod 2) id t := hli_id.linearIndepOn_extend hsub
  have ht_span : Submodule.span (ZMod 2) t = qP := by
    rw [hli_id.span_extend_eq_span hsub, Submodule.span_eq]
  let rem : Set (V ⧸ U) := t \ Set.range qg
  let _ : Fintype rem := (Set.toFinite rem).fintype
  let e : Fin (Fintype.card rem) ≃ rem := (Fintype.equivFin rem).symm
  have hpre : ∀ j : Fin (Fintype.card rem), ∃ v ∈ P, U.mkQ v = (e j).1 := by
    intro j
    have hmem : (e j).1 ∈ qP := ht_sub (e j).2.1
    rcases Submodule.mem_map.mp hmem with ⟨v, hvP, hvq⟩
    exact ⟨v, hvP, hvq⟩
  choose h hhP hhq using hpre
  have hrange : Set.range (fun x : Fin k ⊕ Fin (Fintype.card rem) ↦
      Submodule.Quotient.mk (p := U) (Sum.elim g h x)) = t := by
    ext q
    simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hqg_sub ⟨i, rfl⟩
      · have : (Submodule.Quotient.mk (p := U) (h j)) = (e j).1 := hhq j
        rw [this]; exact (e j).2.1
    · intro hqt
      by_cases hqg : q ∈ Set.range qg
      · exact Or.inl hqg
      · refine Or.inr ⟨e.symm ⟨q, hqt, hqg⟩, ?_⟩
        have := hhq (e.symm ⟨q, hqt, hqg⟩)
        simpa using this
  have hinj : Function.Injective (fun x : Fin k ⊕ Fin (Fintype.card rem) ↦
      Submodule.Quotient.mk (p := U) (Sum.elim g h x)) := by
    intro x y hxy
    dsimp only at hxy
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact congrArg Sum.inl (hg_li.injective hxy)
      | inr j' =>
        have h1 : (Submodule.Quotient.mk (p := U) (h j')) = (e j').1 := hhq j'
        rw [Sum.elim_inl, Sum.elim_inr, h1] at hxy
        exact absurd ⟨i, hxy⟩ (e j').2.2
    | inr j =>
      cases y with
      | inl i' =>
        have h1 : (Submodule.Quotient.mk (p := U) (h j)) = (e j).1 := hhq j
        rw [Sum.elim_inr, Sum.elim_inl, h1] at hxy
        exact absurd ⟨i', hxy.symm⟩ (e j).2.2
      | inr j' =>
        have h1 : (Submodule.Quotient.mk (p := U) (h j)) = (e j).1 := hhq j
        have h2 : (Submodule.Quotient.mk (p := U) (h j')) = (e j').1 := hhq j'
        rw [Sum.elim_inr, Sum.elim_inr, h1, h2] at hxy
        exact congrArg Sum.inr (e.injective (Subtype.ext hxy))
  refine ⟨Fintype.card rem, h, hhP, ?_, ?_⟩
  · exact ht_li.linearIndependent.comp
      (fun x ↦ (⟨Submodule.Quotient.mk (p := U) (Sum.elim g h x), hrange ▸ ⟨x, rfl⟩⟩ : t))
      (fun x y hxy ↦ hinj (congrArg Subtype.val hxy))
  · apply le_antisymm
    · refine sup_le (hUS.trans hSP) (Submodule.span_le.mpr ?_)
      rintro _ ⟨x, rfl⟩
      cases x with
      | inl i => exact hSP (hg_in i)
      | inr j => exact hhP j
    · intro v hvP
      have hq : U.mkQ v ∈ Submodule.span (ZMod 2) t := ht_span ▸ Submodule.mem_map_of_mem hvP
      have himg : U.mkQ '' Set.range (Sum.elim g h) = t := by
        rw [← Set.range_comp]
        exact hrange
      rw [← himg, ← Submodule.map_span] at hq
      rcases Submodule.mem_map.mp hq with ⟨w, hwspan, hwq⟩
      have hdiff : v - w ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change U.mkQ (v - w) = 0
        rw [map_sub, hwq, sub_self]
      have hv : v = (v - w) + w := by abel
      rw [hv]
      exact Submodule.add_mem_sup hdiff hwspan

/-- **Remark 1 (Simultaneously Nested Bases for Any Descending Flag)**:
For any finite descending chain of subspaces $S_0 \ge S_1 \ge \dots \ge S_r \ge U$ of a finite
$\mathbb{F}_2$-vector space (e.g., $s_{x,y}(\overline{\mathcal{C}}^{(i_0)}) \ge \dots \ge
s_{x,y}(\overline{\mathcal{C}}^{(i_1)}) \ge s_{x,z} \oplus s_{z,y}$), there exist complementary
bases $g_j : \mathrm{Fin}\ k_j \to V$ of $S_j / U$ ($0 \le j \le r$) such that $k_{j+1} \le k_j$
and $g_{j+1}$ occupies the top $k_{j+1}$ rows of $g_j$ for every $j < r$. -/
theorem remark1_exists_nested_flag_bases
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {r : ℕ} (U : Submodule (ZMod 2) V) (S : Fin (r + 1) → Submodule (ZMod 2) V)
    (hU : ∀ j, U ≤ S j) (hanti : ∀ j : Fin r, S j.succ ≤ S j.castSucc) :
    ∃ (k : Fin (r + 1) → ℕ) (g : ∀ j : Fin (r + 1), Fin (k j) → V),
      (∀ j, (∀ t, g j t ∈ S j) ∧
        LinearIndependent (ZMod 2) (fun t ↦ Submodule.Quotient.mk (p := U) (g j t)) ∧
        U ⊔ Submodule.span (ZMod 2) (Set.range (g j)) = S j) ∧
      (∀ j : Fin r, ∃ hle : k j.succ ≤ k j.castSucc,
        ∀ t : Fin (k j.succ), g j.succ t = g j.castSucc ⟨t.val, lt_of_lt_of_le t.isLt hle⟩) := by
  induction r with
  | zero =>
    obtain ⟨k0, g0, hg0P, hg0li, hg0span⟩ := exists_fin_compl_extension (U := U) (S := U)
      (P := S 0) le_rfl (hU 0) (k := 0) (g := Fin.elim0)
      (fun i ↦ Fin.elim0 i) (linearIndependent_empty_type)
    refine ⟨fun _ ↦ k0, fun _ t ↦ g0 t, ?_, fun j ↦ Fin.elim0 j⟩
    intro j; fin_cases j
    refine ⟨hg0P, ?_, ?_⟩
    · exact hg0li.comp Sum.inr Sum.inr_injective
    · have hr : Set.range (Sum.elim Fin.elim0 g0) = Set.range g0 := by
        ext v; simp
      rwa [hr] at hg0span
  | succ r ih =>
    let S' : Fin (r + 1) → Submodule (ZMod 2) V := fun j ↦ S j.succ
    obtain ⟨k', g', hbasis', hnest'⟩ := ih S' (fun j ↦ hU j.succ) (fun j ↦ hanti j.succ)
    have h0 := hbasis' 0
    obtain ⟨m, h, hhP, hli, hspan⟩ := exists_fin_compl_extension (U := U) (S := S 1)
      (P := S 0) (hU 1) (hanti 0) h0.1 h0.2.1
    let e0 : Fin (k' 0 + m) ≃ Fin (k' 0) ⊕ Fin m := finSumFinEquiv.symm
    let g0 : Fin (k' 0 + m) → V := Sum.elim (g' 0) h ∘ e0
    let k : Fin (r + 2) → ℕ
      | ⟨0, _⟩ => k' 0 + m
      | ⟨j' + 1, hj⟩ => k' ⟨j', Nat.lt_of_succ_lt_succ hj⟩
    let g : ∀ j : Fin (r + 2), Fin (k j) → V
      | ⟨0, _⟩ => g0
      | ⟨j' + 1, hj⟩ => g' ⟨j', Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨k, g, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero =>
        refine ⟨fun t ↦ ?_, hli.comp e0 e0.injective, ?_⟩
        · dsimp only [g, g0, Function.comp_apply]
          cases hx : e0 t with
          | inl a => rw [Sum.elim_inl]; exact (hanti 0) (h0.1 a)
          | inr b => rw [Sum.elim_inr]; exact hhP b
        · have hr : Set.range g0 = Set.range (Sum.elim (g' 0) h) := by
            rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
          change U ⊔ Submodule.span (ZMod 2) (Set.range g0) = S 0
          rw [hr]
          exact hspan
      | succ j' =>
        exact hbasis' ⟨j', Nat.lt_of_succ_lt_succ hj⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero =>
        refine ⟨Nat.le_add_right (k' 0) m, fun t ↦ ?_⟩
        change g' 0 t = g0 ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_add_right (k' 0) m)⟩
        have he : e0 ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_add_right (k' 0) m)⟩ = Sum.inl t := by
          apply finSumFinEquiv.injective
          dsimp only [e0]
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          rfl
        dsimp only [g0, Function.comp_apply]
        rw [he]
        rfl
      | succ j' =>
        exact hnest' ⟨j', Nat.lt_of_succ_lt_succ hj⟩

/-- **Remark 1 (Invertible Row-Operation Equivalence)**: Any two complementary bases
$g, g' : \mathrm{Fin}\ k \to V$ of $S / U$ are related modulo $U$ by an invertible matrix
$P \in \mathrm{GL}_k(\mathbb{F}_2)$ (`IsUnit P`), i.e., via elementary row operations. -/
theorem remark1_row_ops_equiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {k : ℕ} {U S : Submodule (ZMod 2) V}
    {g g' : Fin k → V}
    (hg_in : ∀ i, g i ∈ S)
    (hg_li : LinearIndependent (ZMod 2) (fun i ↦ Submodule.Quotient.mk (p := U) (g i)))
    (hg_span : U ⊔ Submodule.span (ZMod 2) (Set.range g) = S)
    (hg'_in : ∀ i, g' i ∈ S)
    (hg'_li : LinearIndependent (ZMod 2) (fun i ↦ Submodule.Quotient.mk (p := U) (g' i)))
    (hg'_span : U ⊔ Submodule.span (ZMod 2) (Set.range g') = S) :
    ∃ P : Matrix (Fin k) (Fin k) (ZMod 2), IsUnit P ∧
      ∀ i : Fin k, Submodule.Quotient.mk (p := U) (g' i) =
        ∑ j : Fin k, P i j • Submodule.Quotient.mk (p := U) (g j) := by
  let qS : Submodule (ZMod 2) (V ⧸ U) := S.map U.mkQ
  have hspan_mk : ∀ (f : Fin k → V) (hf_in : ∀ i, f i ∈ S),
      U ⊔ Submodule.span (ZMod 2) (Set.range f) = S →
      ⊤ ≤ Submodule.span (ZMod 2) (Set.range fun i ↦
        (⟨Submodule.Quotient.mk (p := U) (f i), Submodule.mem_map_of_mem (hf_in i)⟩ : qS)) := by
    intro f hf_in hf_span
    rintro ⟨q, hqS⟩ _
    rcases Submodule.mem_map.mp hqS with ⟨v, hvS, rfl⟩
    rw [← hf_span] at hvS
    rcases Submodule.mem_sup.mp hvS with ⟨u, huU, w, hwspan, rfl⟩
    have huq : U.mkQ u = 0 := by
      change Submodule.Quotient.mk (p := U) u = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact huU
    have hw_mem : (⟨Submodule.Quotient.mk (p := U) w,
        Submodule.mem_map_of_mem (hf_span ▸ Submodule.mem_sup_right hwspan)⟩ : qS) ∈
        Submodule.span (ZMod 2) (Set.range fun i ↦
          (⟨Submodule.Quotient.mk (p := U) (f i), Submodule.mem_map_of_mem (hf_in i)⟩ : qS)) := by
      refine Submodule.span_induction ?_ ?_ (fun x y _ _ hx hy ↦ ?_)
        (fun a x _ hx ↦ ?_) hwspan
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · convert Submodule.add_mem _ hx hy using 1
        apply Subtype.ext; rfl
      · convert Submodule.smul_mem _ a hx using 1
        apply Subtype.ext; rfl
    convert hw_mem using 1
    apply Subtype.ext
    change U.mkQ (u + w) = U.mkQ w
    rw [map_add, huq, zero_add]
  let b : Module.Basis (Fin k) (ZMod 2) qS :=
    Module.Basis.mk
      (v := fun i ↦ (⟨Submodule.Quotient.mk (p := U) (g i),
        Submodule.mem_map_of_mem (hg_in i)⟩ : qS))
      (hg_li.of_comp qS.subtype) (hspan_mk g hg_in hg_span)
  let b' : Module.Basis (Fin k) (ZMod 2) qS :=
    Module.Basis.mk
      (v := fun i ↦ (⟨Submodule.Quotient.mk (p := U) (g' i),
        Submodule.mem_map_of_mem (hg'_in i)⟩ : qS))
      (hg'_li.of_comp qS.subtype) (hspan_mk g' hg'_in hg'_span)
  let P : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j ↦ b.equivFun (b' i) j
  let Q : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j ↦ b'.equivFun (b i) j
  have hPQ : P * Q = 1 := by
    ext i j
    have hsum : b' i = ∑ r, P i r • b r := by
      simp [P, Module.Basis.equivFun_apply]
    have hrepr := congr_arg (fun x ↦ b'.equivFun x j) hsum
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self] at hrepr
    simpa [Matrix.mul_apply, Matrix.one_apply, P, Q, eq_comm] using hrepr.symm
  have hQP : Q * P = 1 := by
    ext i j
    have hsum : b i = ∑ r, Q i r • b' r := by
      simp [Q, Module.Basis.equivFun_apply]
    have hrepr := congr_arg (fun x ↦ b.equivFun x j) hsum
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self] at hrepr
    simpa [Matrix.mul_apply, Matrix.one_apply, P, Q, eq_comm] using hrepr.symm
  refine ⟨P, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, fun i ↦ ?_⟩
  have hsum : b' i = ∑ j, P i j • b j := by
    simp [P, Module.Basis.equivFun_apply]
  have hval := congrArg Subtype.val hsum
  have hb : ∀ j, (b j : V ⧸ U) = Submodule.Quotient.mk (p := U) (g j) := fun j ↦ by
    simp [b, Module.Basis.mk_apply]
  have hb' : (b' i : V ⧸ U) = Submodule.Quotient.mk (p := U) (g' i) := by
    simp [b', Module.Basis.mk_apply]
  simpa [hb, hb', Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval

end Papers.arxiv_2101_08081

end
