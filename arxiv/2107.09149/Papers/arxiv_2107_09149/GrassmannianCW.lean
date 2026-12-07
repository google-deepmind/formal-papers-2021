module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.Topology.Grassmannian.Homogeneous
public import PaperLib.Topology.Grassmannian.SchubertRank
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Papers.arxiv_2107_09149.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Data.Fin.StrictMono

/-!
# Schubert Cells and Unitary CW Structure on Complex Grassmannians

This module formalizes the standard coordinate flag, the jump-pivot Schubert cell decomposition
of the complex Grassmannian `TauCeti.finiteGrassmannian ℂ k n`, the line-322 compiled-source
discrepancy counterexample, and an explicit unitary finite CW complex structure whose open
`2|λ|`-cells are the Schubert cells $X^\circ_\lambda$.

## Main declarations

- `Papers.«arxiv-2107.09149».stdFlagSubspace`: the standard coordinate flag subspace
  $E_j = \mathrm{span}\{e_1, \dots, e_j\}$ in $\mathbb{C}^n$.
- `Papers.«arxiv-2107.09149».literalPaperSchubertSet` and
  `Papers.«arxiv-2107.09149».erratum_literalPaperSchubertSet_not_disjoint`: formalization of the
  literal display at line 322 and explicit counterexample in $\mathrm{Gr}(1, \mathbb{C}^3)$
  showing why the jump condition at $E_{p_i - 1}$ is required for disjointness and cell structure.
- `Papers.«arxiv-2107.09149».schubertPivot`, `Papers.«arxiv-2107.09149».schubertCell`,
  `Papers.«arxiv-2107.09149».schubertRankLocus`: the jump-pivot Schubert cell
  $X^\circ_\lambda \subseteq \mathrm{Gr}(k, \mathbb{C}^n)$, pairwise disjointness, partition of
  $\mathrm{Gr}(k, \mathbb{C}^n)$, and rank-locus decomposition.
- `Papers.«arxiv-2107.09149».schubertCellMap`,
  `Papers.«arxiv-2107.09149».grassmannianCWComplex`: explicit unitary finite CW complex structure
  on $\mathrm{Gr}(k, \mathbb{C}^n)$ with cells of real dimension $2|\lambda|$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2.1 (pp. 5–6, lines 320–324, `\label{SS:Grassmannian}`): `stdFlagSubspace`,
  `schubertPivot`, `schubertCell`, `schubertCellMap`, `grassmannianCWComplex`.

## Formalization notes

- **Line 322 (`\label{SS:Grassmannian}`)**: `main_v3.tex` writes
  $X^\circ_\lambda := \{V \in \mathrm{Gr}(k, n) \mid \dim(V \cap E_{i + \lambda_{k + 1 - i}}) = i,\
  \text{for } 1 \le i \le k\}$. Without the jump condition
  $\dim(V \cap E_{i + \lambda_{k + 1 - i} - 1}) = i - 1$ (equivalently
  $\dim(V \cap E_j) = \#\{i \mid i + \lambda_{k + 1 - i} \le j\}$ for all $j$), distinct
  partitions in the $k \times (n - k)$ rectangle do not give disjoint cells: for $k = 1, n = 3$,
  $E_1 \in \mathrm{Gr}(1, \mathbb{C}^3)$ satisfies $\dim(E_1 \cap E_1) = 1$ and
  $\dim(E_1 \cap E_2) = 1$, so it belongs to both the $\emptyset$ set and the $(1)$ set
  (`erratum_literalPaperSchubertSet_not_disjoint`), and the $(1)$ set is compact
  ($\cong \mathbb{CP}^1$) rather than an open $2$-cell. Using the standard jump-pivot definition
  `schubertCell` resolves this discrepancy.
-/

public section

open Metric Set Topology InnerProductSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2107_09149

/-! ### 1. Standard Flag, Line-322 Discrepancy, and Jump-Pivot Schubert Cells -/

/-- Standard coordinate flag subspace $E_j = \mathrm{span}_{\mathbb{C}}\{e_0, \dots, e_{j-1}\}$
inside `Fin n → ℂ` (matching $E_j = \mathrm{span}\{e_1, \dots, e_j\}$ in 1-based indexing). -/
@[expose] noncomputable def stdFlagSubspace (n j : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ
    ((fun i : Fin n ↦ (Pi.single i (1 : ℂ) : Fin n → ℂ)) '' {i : Fin n | i.1 < j})

theorem stdFlagSubspace_def (n j : ℕ) : stdFlagSubspace n j = Submodule.span ℂ
    ((fun i : Fin n ↦ (Pi.single i (1 : ℂ) : Fin n → ℂ)) '' {i : Fin n | i.1 < j}) := rfl

@[simp, grind =]
theorem mem_stdFlagSubspace_iff {n j : ℕ} {v : Fin n → ℂ} :
    v ∈ stdFlagSubspace n j ↔ ∀ i : Fin n, j ≤ i.1 → v i = 0 := by
  rw [stdFlagSubspace_def]
  refine ⟨fun hv ↦ Submodule.span_induction (p := fun w _ ↦ ∀ i : Fin n, j ≤ i.1 → w i = 0)
    (by rintro _ ⟨a, ha, rfl⟩ i hi; simp only [Set.mem_ofPred_eq] at ha
        exact Pi.single_eq_of_ne (fun h ↦ by subst h; omega) 1)
    (fun _ _ ↦ rfl) (fun _ _ _ _ hu hv i hi ↦ by simp [hu i hi, hv i hi])
    (fun _ _ _ hu i hi ↦ by simp [hu i hi]) hv, fun hv ↦ ?_⟩
  have hsum : v = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j),
      v i • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    ext a; rw [Finset.sum_apply]; by_cases ha : a.1 < j
    · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm])
        (fun hna ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩) hna)]; simp
    · rw [hv a (Nat.not_lt.mp ha), Finset.sum_eq_zero]
      intro b hb; simp [show a ≠ b from fun h ↦ ha (h ▸ (Finset.mem_filter.mp hb).2)]
  rw [hsum]; exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)

theorem stdFlagSubspace_mono (n : ℕ) : Monotone (stdFlagSubspace n) := fun _ _ hab _ hv ↦
  mem_stdFlagSubspace_iff.mpr fun i hi ↦ (mem_stdFlagSubspace_iff.mp hv) i (hab.trans hi)

theorem stdFlagSubspace_eq_basisFlag {n j : ℕ} (hjn : j ≤ n) :
    stdFlagSubspace n j = (Pi.basisFun ℂ (Fin n)).flag ⟨j, Nat.lt_succ_of_le hjn⟩ := by
  rw [stdFlagSubspace_def, Module.Basis.flag]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Pi.basisFun_apply, Fin.lt_def, Fin.val_castSucc]

/-- Prefix coordinate finset `{i : Fin n | i.1 < j}`. -/
@[expose] def prefixFinset (n j : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < j

@[simp, grind =]
theorem mem_prefixFinset_iff {n j : ℕ} {i : Fin n} : i ∈ prefixFinset n j ↔ i.1 < j := by
  simp [prefixFinset]

theorem stdFlagSubspace_comap_toLp (n j : ℕ) :
    (stdFlagSubspace n j).comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap =
      TauCeti.finiteGrassmannian.coordSubspace ℂ n (prefixFinset n j) := by
  ext x; simp only [Submodule.mem_comap, LinearEquiv.coe_coe, WithLp.coe_linearEquiv,
    mem_stdFlagSubspace_iff, TauCeti.finiteGrassmannian.mem_coordSubspace_iff,
    mem_prefixFinset_iff, not_lt]

/-- Literal transcription of the line-322 formula in `main_v3.tex`. -/
@[expose] def literalPaperSchubertSet (k n : ℕ) (lam : YoungDiagram) :
    Set (TauCeti.finiteGrassmannian ℂ k n) := {V | ∀ i : Fin k,
  Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n (i.1 + 1 + lam.rowLen (k - 1 - i.1))) = i.1 + 1}

/-- **Line-322 erratum counterexample**: in `Gr(1, ℂ^3)`, $E_1$ lies in both
`literalPaperSchubertSet 1 3 ⊥` and `literalPaperSchubertSet 1 3 (rectDiagram 1 1)`, and the
latter also contains $E_2' = \mathrm{span}\{e_2\}$. -/
theorem erratum_literalPaperSchubertSet_not_disjoint :
    let lam₀ : YoungDiagram := ⊥; let lam₁ : YoungDiagram := rectDiagram 1 1
    lam₀ ≠ lam₁ ∧ lam₀.FitsInBox 1 (3 - 1) ∧ lam₁.FitsInBox 1 (3 - 1) ∧
      ∃ V₁ V₂ : TauCeti.finiteGrassmannian ℂ 1 3, V₁ ≠ V₂ ∧
        V₁ ∈ literalPaperSchubertSet 1 3 lam₀ ∧ V₁ ∈ literalPaperSchubertSet 1 3 lam₁ ∧
        V₂ ∈ literalPaperSchubertSet 1 3 lam₁ := by
  let lam₀ : YoungDiagram := ⊥; let lam₁ : YoungDiagram := rectDiagram 1 1
  have hne_lam : lam₀ ≠ lam₁ := fun h ↦ by
    have hrow := congrArg (fun d : YoungDiagram ↦ d.rowLen 0) h; simp [lam₀, lam₁] at hrow
  have hfit₀ : lam₀.FitsInBox 1 (3 - 1) := YoungDiagram.fitsInBox_bot 1 2
  have hfit₁ : lam₁.FitsInBox 1 (3 - 1) := by rw [YoungDiagram.fitsInBox_iff]; simp [lam₁]
  let f₁ : TauCeti.finiteFullRankFrame ℂ 1 3 :=
    ⟨fun _ ↦ Pi.single 0 1, linearIndependent_unique_iff.mpr (by simp)⟩
  let f₂ : TauCeti.finiteFullRankFrame ℂ 1 3 :=
    ⟨fun _ ↦ Pi.single 1 1, linearIndependent_unique_iff.mpr (by simp)⟩
  let V₁ := TauCeti.finiteGrassmannian.frameSpan f₁
  let V₂ := TauCeti.finiteGrassmannian.frameSpan f₂
  have hVne : V₁ ≠ V₂ := fun h ↦ by
    have hmem : (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) ∈ V₂.1 := by
      rw [← h, TauCeti.finiteGrassmannian.coe_frameSpan]; exact Submodule.subset_span ⟨0, rfl⟩
    rw [TauCeti.finiteGrassmannian.coe_frameSpan, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem; have hc0 := congrFun hc 0; simp [f₂] at hc0
  have hV1_le : V₁.1 ≤ stdFlagSubspace 3 1 := by
    rw [TauCeti.finiteGrassmannian.coe_frameSpan, Submodule.span_le]; rintro _ ⟨_, rfl⟩
    exact (mem_stdFlagSubspace_iff).mpr fun i hi ↦ Pi.single_eq_of_ne (by omega) 1
  have hV2_le : V₂.1 ≤ stdFlagSubspace 3 2 := by
    rw [TauCeti.finiteGrassmannian.coe_frameSpan, Submodule.span_le]; rintro _ ⟨_, rfl⟩
    exact (mem_stdFlagSubspace_iff).mpr fun i hi ↦ Pi.single_eq_of_ne (by omega) 1
  have hrow1 : lam₁.rowLen 0 = 1 := by simp [lam₁]
  refine ⟨hne_lam, hfit₀, hfit₁, V₁, V₂, hVne, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i
  · change Module.finrank ℂ ↥(V₁.1 ⊓ stdFlagSubspace 3 (0 + 1 + lam₀.rowLen (1 - 1 - 0))) = 1
    rw [show (0 : ℕ) + 1 + lam₀.rowLen (1 - 1 - 0) = 1 by simp [lam₀], inf_eq_left.mpr hV1_le, V₁.2]
  · change Module.finrank ℂ ↥(V₁.1 ⊓ stdFlagSubspace 3 (0 + 1 + lam₁.rowLen (1 - 1 - 0))) = 1
    rw [show (0 : ℕ) + 1 + lam₁.rowLen (1 - 1 - 0) = 2 by simp [hrow1],
      inf_eq_left.mpr (hV1_le.trans (stdFlagSubspace_mono 3 (by decide))), V₁.2]
  · change Module.finrank ℂ ↥(V₂.1 ⊓ stdFlagSubspace 3 (0 + 1 + lam₁.rowLen (1 - 1 - 0))) = 1
    rw [show (0 : ℕ) + 1 + lam₁.rowLen (1 - 1 - 0) = 2 by simp [hrow1],
      inf_eq_left.mpr hV2_le, V₂.2]

/-- Strictly increasing 0-based Schubert pivot sequence
`r ↦ r + lam.rowLen (k - 1 - r)` in `Fin n`, corresponding to 1-based $i + \lambda_{k+1-i}$. -/
@[expose] def schubertPivot {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun r ↦ ⟨r.1 + lam.1.rowLen (k - 1 - r.1), by
      have hr : r.1 < k := r.isLt; have hrow := lam.rowLen_le (k - 1 - r.1); omega⟩)
    (fun r₁ r₂ hlt ↦ by
      rw [Fin.lt_def] at hlt ⊢; dsimp only
      have hanti := lam.1.rowLen_anti (k - 1 - r₂.1) (k - 1 - r₁.1) (by omega); omega)

@[simp, grind =]
theorem coe_schubertPivot {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (r : Fin k) : (schubertPivot hkn lam r : ℕ) = r.1 + lam.1.rowLen (k - 1 - r.1) := rfl

theorem schubertPivot_le_iff {k n : ℕ} (hkn : k ≤ n)
    (μ lam : YoungDiagram.BoxDiagram k (n - k)) :
    (∀ r : Fin k, schubertPivot hkn μ r ≤ schubertPivot hkn lam r) ↔ μ.1 ≤ lam.1 := by
  refine ⟨fun h ↦ YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_,
    fun h r ↦ Nat.add_le_add_left (YoungDiagram.rowLen_le_of_le h (k - 1 - r.1)) r.1⟩
  by_cases hi : i < k
  · have hr := h ⟨k - 1 - i, by omega⟩
    rw [Fin.le_def, coe_schubertPivot, coe_schubertPivot] at hr; dsimp only at hr
    rw [show k - 1 - (k - 1 - i) = i by omega] at hr; omega
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans (Nat.not_lt.mp hi))]
    exact Nat.zero_le _

theorem schubertPivot_injective {k n : ℕ} (hkn : k ≤ n) :
    Function.Injective (schubertPivot hkn) := fun μ lam h ↦ Subtype.ext (le_antisymm
  ((schubertPivot_le_iff hkn μ lam).mp fun r ↦ by rw [h])
  ((schubertPivot_le_iff hkn lam μ).mp fun r ↦ by rw [h]))

/-- The open Schubert cell $X^\circ_\lambda \subseteq \mathrm{Gr}(k, \mathbb{C}^n)$ defined by
jump dimensions $\dim(V \cap E_j) = \#\{r \mid p_r < j\}$ for all $0 \le j \le n$. -/
@[expose] def schubertCell {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Set (TauCeti.finiteGrassmannian ℂ k n) :=
  {V | ∀ j ≤ n, Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n j) =
    (Finset.univ.filter fun r : Fin k ↦ (schubertPivot hkn lam r : ℕ) < j).card}

theorem schubertCell_def {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertCell hkn lam = {V | ∀ j ≤ n, Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n j) =
      (Finset.univ.filter fun r : Fin k ↦ (schubertPivot hkn lam r : ℕ) < j).card} := rfl

theorem mem_schubertCell_iff {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    {V : TauCeti.finiteGrassmannian ℂ k n} : V ∈ schubertCell hkn lam ↔
      ∀ j ≤ n, Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n j) =
        (Finset.univ.filter fun r : Fin k ↦ (schubertPivot hkn lam r : ℕ) < j).card := Iff.rfl

/-- Characterization of `schubertCell hkn lam` via `Module.Basis.flagPivots`. -/
theorem mem_schubertCell_iff_flagPivots {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {V : TauCeti.finiteGrassmannian ℂ k n} :
    V ∈ schubertCell hkn lam ↔
      (Pi.basisFun ℂ (Fin n)).flagPivots V.1 = Finset.univ.image (schubertPivot hkn lam) := by
  rw [mem_schubertCell_iff, Module.Basis.flagPivots_eq_image_iff (schubertPivot hkn lam).strictMono]
  refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
  · have hj' := h j.1 (Nat.le_of_lt_succ j.isLt)
    rw [stdFlagSubspace_eq_basisFlag (Nat.le_of_lt_succ j.isLt), Fin.eta] at hj'
    refine hj'.trans (congrArg Finset.card (Finset.ext fun r ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]
  · have hj' := h ⟨j, Nat.lt_succ_of_le hj⟩; rw [← stdFlagSubspace_eq_basisFlag hj] at hj'
    refine hj'.trans (congrArg Finset.card (Finset.ext fun r ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]

/-- Jump-dimension characterization of `schubertCell`. -/
theorem mem_schubertCell_iff_jumpDims {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {V : TauCeti.finiteGrassmannian ℂ k n} :
    V ∈ schubertCell hkn lam ↔ ∀ r : Fin k,
      Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n ((schubertPivot hkn lam r : ℕ) + 1)) = r.1 + 1 ∧
        Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n (schubertPivot hkn lam r : ℕ)) = r.1 := by
  refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
  · have hp1 := h ((schubertPivot hkn lam r : ℕ) + 1) (schubertPivot hkn lam r).isLt
    have hp0 := h (schubertPivot hkn lam r : ℕ) (schubertPivot hkn lam r).isLt.le
    have hc1 : (Finset.univ.filter fun s : Fin k ↦ (schubertPivot hkn lam s : ℕ) <
        (schubertPivot hkn lam r : ℕ) + 1) = Finset.Iic r := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
        Nat.lt_succ_iff, ← Fin.le_def, (schubertPivot hkn lam).le_iff_le]
    have hc0 : (Finset.univ.filter fun s : Fin k ↦ (schubertPivot hkn lam s : ℕ) <
        (schubertPivot hkn lam r : ℕ)) = Finset.Iio r := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
        ← Fin.lt_def, (schubertPivot hkn lam).lt_iff_lt]
    rw [hc1, Fin.card_Iic] at hp1; rw [hc0, Fin.card_Iio] at hp0; exact ⟨hp1, hp0⟩
  · rw [mem_schubertCell_iff_flagPivots]; let p := schubertPivot hkn lam
    have hsub : Finset.univ.image p ⊆ (Pi.basisFun ℂ (Fin n)).flagPivots V.1 := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨r, -, rfl⟩ := hx
      rw [Module.Basis.mem_flagPivots_iff_not_le]; intro hle; obtain ⟨hhi, hlo⟩ := h r
      have hle' : V.1 ⊓ stdFlagSubspace n ((p r : ℕ) + 1) ≤ V.1 ⊓ stdFlagSubspace n (p r : ℕ) := by
        rw [stdFlagSubspace_eq_basisFlag (p r).isLt, stdFlagSubspace_eq_basisFlag (p r).isLt.le]
        exact le_inf inf_le_left (hle.trans (le_of_eq (congrArg _ (Fin.ext rfl))))
      have hfin := Submodule.finrank_mono hle'
      change Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n ((schubertPivot hkn lam r : ℕ) + 1)) ≤
        Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n (schubertPivot hkn lam r : ℕ)) at hfin; omega
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Module.Basis.card_flagPivots, V.2, Finset.card_image_of_injective _ p.injective,
      Finset.card_univ, Fintype.card_fin]

theorem pairwiseDisjoint_schubertCell {k n : ℕ} (hkn : k ≤ n) :
    Pairwise fun lam μ : YoungDiagram.BoxDiagram k (n - k) ↦
      Disjoint (schubertCell hkn lam) (schubertCell hkn μ) := by
  intro lam μ hne; rw [Set.disjoint_left]; intro V hlam hμ
  rw [mem_schubertCell_iff_flagPivots] at hlam hμ; have himg := hlam.symm.trans hμ
  have hc₁ : (Finset.univ.image (schubertPivot hkn lam)).card = k :=
    (Finset.card_image_of_injective _ (schubertPivot hkn lam).injective).trans (Fintype.card_fin k)
  have hc₂ : (Finset.univ.image (schubertPivot hkn μ)).card = k :=
    (Finset.card_image_of_injective _ (schubertPivot hkn μ).injective).trans (Fintype.card_fin k)
  have hm₁ := Finset.orderEmbOfFin_unique' hc₁
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hm₂ := Finset.orderEmbOfFin_unique' hc₂
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact hne (schubertPivot_injective hkn (by rw [hm₁]; convert hm₂.symm))

private theorem antitone_pivotOrderEmb_sub {k n : ℕ} (p : Fin k ↪o Fin n) :
    Antitone fun i : Fin k ↦ (p ⟨k - 1 - i.1, by omega⟩ : ℕ) - (k - 1 - i.1) := fun i j hij ↦ by
  have h1 : (⟨k - 1 - j.1, by omega⟩ : Fin k) ≤ ⟨k - 1 - i.1, by omega⟩ := by
    rw [Fin.le_def]; dsimp only; omega
  have hp' : StrictMono (fun x : Fin k ↦ (p x : ℕ)) := Fin.val_strictMono.comp p.strictMono
  have hadd := StrictMono.add_sub_le_nat hp' h1; dsimp only at hadd ⊢; omega

private def pivotOrderEmbToBoxDiagram {k n : ℕ} (hkn : k ≤ n) (p : Fin k ↪o Fin n) :
    YoungDiagram.BoxDiagram k (n - k) :=
  ⟨YoungDiagram.ofRowLensFin (fun i : Fin k ↦ (p ⟨k - 1 - i.1, by omega⟩ : ℕ) - (k - 1 - i.1))
      (antitone_pivotOrderEmb_sub p),
   YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have h0 := YoungDiagram.rowLen_ofRowLensFin _ (antitone_pivotOrderEmb_sub p) ⟨0, hk⟩
        dsimp only at h0; rw [h0]; have hlt := (p ⟨k - 1 - 0, by omega⟩).isLt; omega⟩⟩

theorem iUnion_schubertCell_eq_univ {k n : ℕ} (hkn : k ≤ n) :
    (⋃ lam : YoungDiagram.BoxDiagram k (n - k), schubertCell hkn lam) = Set.univ := by
  refine Set.eq_univ_of_forall fun V ↦ Set.mem_iUnion.mpr ?_
  let S := (Pi.basisFun ℂ (Fin n)).flagPivots V.1
  have hS : S.card = k := (Module.Basis.card_flagPivots _ _).trans V.2
  let p := S.orderEmbOfFin hS; let lam := pivotOrderEmbToBoxDiagram hkn p
  refine ⟨lam, (mem_schubertCell_iff_flagPivots hkn lam).mpr ?_⟩
  have hp_eq : schubertPivot hkn lam = p := by
    ext r; rw [coe_schubertPivot]
    have hrow : lam.1.rowLen (k - 1 - r.1) = (p r : ℕ) - r.1 := by
      have h := YoungDiagram.rowLen_ofRowLensFin _ (antitone_pivotOrderEmb_sub p)
        ⟨k - 1 - r.1, by omega⟩
      change lam.1.rowLen (k - 1 - r.1) = _ at h; rw [h]
      have hfin : (⟨k - 1 - (k - 1 - r.1), by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
      rw [hfin]; dsimp only; omega
    have hp' : StrictMono (fun x : Fin k ↦ (p x : ℕ)) := Fin.val_strictMono.comp p.strictMono
    have h0 := hp'.add_sub_le_nat (show (⟨0, r.pos⟩ : Fin k) ≤ r from Nat.zero_le r.1)
    dsimp only at h0; rw [Nat.sub_zero] at h0; rw [hrow]; omega
  rw [hp_eq]; exact (Finset.image_orderEmbOfFin_univ S hS).symm

theorem exists_unique_mem_schubertCell {k n : ℕ} (hkn : k ≤ n)
    (V : TauCeti.finiteGrassmannian ℂ k n) :
    ∃! lam : YoungDiagram.BoxDiagram k (n - k), V ∈ schubertCell hkn lam := by
  obtain ⟨lam, hlam⟩ := Set.mem_iUnion.mp
    (show V ∈ ⋃ lam : YoungDiagram.BoxDiagram k (n - k), schubertCell hkn lam by
      rw [iUnion_schubertCell_eq_univ]; trivial)
  exact ⟨lam, hlam, fun μ hμ ↦ by_contra fun hne ↦
    (Set.disjoint_left.mp (pairwiseDisjoint_schubertCell hkn hne) hμ hlam).elim⟩

/-- Rank-condition locus
$\{V \in \mathrm{Gr}(k, \mathbb{C}^n) \mid \forall r,\, r + 1 \le \dim(V \cap E_{p_r + 1})\}$. -/
@[expose] def schubertRankLocus {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Set (TauCeti.finiteGrassmannian ℂ k n) := {V | ∀ r : Fin k,
  r.1 + 1 ≤ Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n ((schubertPivot hkn lam r : ℕ) + 1))}

theorem mem_schubertRankLocus_iff {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {V : TauCeti.finiteGrassmannian ℂ k n} :
    V ∈ schubertRankLocus hkn lam ↔ ∀ r : Fin k,
      r.1 + 1 ≤ Module.finrank ℂ ↥(V.1 ⊓ stdFlagSubspace n ((schubertPivot hkn lam r : ℕ) + 1)) :=
  Iff.rfl

theorem schubertCell_subset_schubertRankLocus_iff {k n : ℕ} (hkn : k ≤ n)
    (μ lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertCell hkn μ ⊆ schubertRankLocus hkn lam ↔ μ.1 ≤ lam.1 := by
  have hne : (schubertCell hkn μ).Nonempty := by
    let f : TauCeti.finiteFullRankFrame ℂ k n := ⟨fun r ↦ Pi.single (schubertPivot hkn μ r) 1, by
      simpa [Function.comp_def] using
        (Pi.basisFun ℂ (Fin n)).linearIndependent.comp _ (schubertPivot hkn μ).injective⟩
    let V := TauCeti.finiteGrassmannian.frameSpan f
    refine ⟨V, (mem_schubertCell_iff_flagPivots hkn μ).mpr ?_⟩
    let v : (Finset.univ.image (schubertPivot hkn μ)) → Fin n → ℂ := fun s ↦ Pi.single s.1 1
    have hspan : V.1 = Submodule.span ℂ (Set.range v) := by
      rw [TauCeti.finiteGrassmannian.coe_frameSpan]; congr 1; ext x; simp [v, f]
    rw [hspan]; refine Module.Basis.flagPivots_span_eq (b := Pi.basisFun ℂ (Fin n))
      (fun s ↦ by rw [show v s = (Pi.basisFun ℂ (Fin n)) s.1 by simp [v],
        Module.Basis.self_mem_flag_iff, Fin.castSucc_lt_succ_iff])
      (fun s t _ ↦ by simp [v, Finsupp.single_apply, Pi.single_apply, eq_comm])
  have hmem : ∀ V ∈ schubertCell hkn μ, (V ∈ schubertRankLocus hkn lam ↔ μ.1 ≤ lam.1) := by
    intro V hV; rw [mem_schubertRankLocus_iff, ← schubertPivot_le_iff hkn μ lam]
    refine forall_congr' fun r ↦ ?_
    rw [hV ((schubertPivot hkn lam r : ℕ) + 1) (schubertPivot hkn lam r).isLt]
    set F := Finset.univ.filter fun s : Fin k ↦
      (schubertPivot hkn μ s : ℕ) < (schubertPivot hkn lam r : ℕ) + 1
    refine ⟨fun hcard ↦ by_contra fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · have hgt : schubertPivot hkn lam r < schubertPivot hkn μ r := Fin.not_le.mp hlt
      have hsub : F ⊆ Finset.Iio r := fun s hs ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hs ⊢
        by_contra hge
        have h2 : (schubertPivot hkn lam r : ℕ) < (schubertPivot hkn μ s : ℕ) :=
          lt_of_lt_of_le hgt ((schubertPivot hkn μ).monotone (Fin.not_lt.mp hge))
        omega
      have hc := (Finset.card_le_card hsub).trans (Fin.card_Iio r).le; omega
    · have hsub : Finset.Iic r ⊆ F := fun s hs ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hs ⊢
        exact Nat.lt_succ_of_le (le_trans ((schubertPivot hkn μ).monotone hs) hle)
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
  refine ⟨fun hsub ↦ ?_, fun hle V hV ↦ (hmem V hV).mpr hle⟩
  obtain ⟨V, hV⟩ := hne; exact (hmem V hV).mp (hsub hV)

theorem schubertRankLocus_eq_biUnion_schubertCell {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertRankLocus hkn lam =
      ⋃ (μ : YoungDiagram.BoxDiagram k (n - k)) (_ : μ.1 ≤ lam.1), schubertCell hkn μ := by
  ext V; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hV ↦ ?_, fun ⟨μ, hle, hV⟩ ↦
    ((schubertCell_subset_schubertRankLocus_iff hkn μ lam).mpr hle) hV⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_mem_schubertCell hkn V
  refine ⟨μ, (schubertCell_subset_schubertRankLocus_iff hkn μ lam).mp fun W hW ↦ ?_, hμ⟩
  rw [mem_schubertRankLocus_iff] at hV ⊢; intro r
  rw [hW ((schubertPivot hkn lam r : ℕ) + 1) (schubertPivot hkn lam r).isLt,
    ← hμ ((schubertPivot hkn lam r : ℕ) + 1) (schubertPivot hkn lam r).isLt]; exact hV r

/-! ### 2. Unitary Bump Rotations and Ball Coordinates -/

private noncomputable def unitaryBumpFun {n : ℕ} (p : Fin n) (w : EuclideanSpace ℂ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single p (1 : ℂ)
  let z := ⟪e, x⟫_ℂ; let s := ⟪w, x⟫_ℂ
  x + (z - s / ((1 + t : ℝ) : ℂ)) • w + (((t - 1 : ℝ) : ℂ) * z - s) • e

private theorem inner_unitaryBumpFun {n : ℕ} {p : Fin n} {w : EuclideanSpace ℂ (Fin n)} {t : ℝ}
    (hw : w p = 0) (ht : 0 ≤ t) (hn : ‖w‖ ^ 2 + t ^ 2 = 1)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪unitaryBumpFun p w t x, unitaryBumpFun p w t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  dsimp only [unitaryBumpFun]; set e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single p (1 : ℂ)
  have hee : ⟪e, e⟫_ℂ = 1 := by simp [e]
  have hew : ⟪e, w⟫_ℂ = 0 := by simp [e, EuclideanSpace.inner_single_left, hw]
  have hwe : ⟪w, e⟫_ℂ = 0 := by simp [e, EuclideanSpace.inner_single_right, hw]
  have hww : ⟪w, w⟫_ℂ = ((1 - t ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self_ofReal_re, ← norm_sq_eq_re_inner (𝕜 := ℂ),
      show ‖w‖ ^ 2 = 1 - t ^ 2 by linarith]; rfl
  have hxw : ⟪x, w⟫_ℂ = starRingEnd ℂ ⟪w, x⟫_ℂ := (inner_conj_symm x w).symm
  have hxe : ⟪x, e⟫_ℂ = starRingEnd ℂ ⟪e, x⟫_ℂ := (inner_conj_symm x e).symm
  have h1tc : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + t ≠ 0)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee, hew, hwe,
    hww, hxw, hxe, mul_zero, add_zero, mul_one, map_sub, map_mul, map_div₀, Complex.conj_ofReal]
  push_cast; field_simp; ring

private theorem unitaryBumpFun_adjoint {n : ℕ} {p : Fin n} {w : EuclideanSpace ℂ (Fin n)} {t : ℝ}
    (ht : 0 ≤ t) (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪unitaryBumpFun p w t x, y⟫_ℂ = ⟪x, unitaryBumpFun p (-w) t y⟫_ℂ := by
  dsimp only [unitaryBumpFun]; set e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single p (1 : ℂ)
  have hxw : ⟪x, w⟫_ℂ = starRingEnd ℂ ⟪w, x⟫_ℂ := (inner_conj_symm x w).symm
  have hxe : ⟪x, e⟫_ℂ = starRingEnd ℂ ⟪e, x⟫_ℂ := (inner_conj_symm x e).symm
  have h1tc : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + t ≠ 0)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_neg_left, inner_neg_right, hxw, hxe, map_sub, map_mul, map_div₀, Complex.conj_ofReal]
  push_cast; field_simp; ring

private noncomputable def unitaryBump {n : ℕ} (p : Fin n) (w : EuclideanSpace ℂ (Fin n))
    (t : ℝ) (hw : w p = 0) (ht : 0 ≤ t) (hn : ‖w‖ ^ 2 + t ^ 2 = 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun := unitaryBumpFun p w t
  invFun := unitaryBumpFun p (-w) t
  map_add' x y := by dsimp only [unitaryBumpFun]; simp only [inner_add_right]; module
  map_smul' c x := by
    dsimp only [unitaryBumpFun]; simp only [inner_smul_right, RingHom.id_apply]; module
  left_inv x := ext_inner_right ℂ fun y ↦ by
    rw [unitaryBumpFun_adjoint (w := -w) ht, neg_neg, inner_unitaryBumpFun hw ht hn]
  right_inv x := ext_inner_right ℂ fun y ↦ by
    have hn' : ‖-w‖ ^ 2 + t ^ 2 = 1 := by simpa using hn
    rw [unitaryBumpFun_adjoint (w := w) ht, inner_unitaryBumpFun (by simp [hw]) ht hn']
  norm_map' x := by
    change ‖unitaryBumpFun p w t x‖ = ‖x‖
    have hsq : ‖unitaryBumpFun p w t x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        inner_unitaryBumpFun hw ht hn]
    nlinarith [norm_nonneg (unitaryBumpFun p w t x), norm_nonneg x]

private theorem unitaryBumpFun_single_self {n : ℕ} {p : Fin n} {w : EuclideanSpace ℂ (Fin n)}
    {t : ℝ} (hw : w p = 0) : unitaryBumpFun p w t (EuclideanSpace.single p (1 : ℂ)) =
      w + (t : ℂ) • EuclideanSpace.single p (1 : ℂ) := by
  dsimp only [unitaryBumpFun]
  have h1 : ⟪EuclideanSpace.single p (1 : ℂ), EuclideanSpace.single p (1 : ℂ)⟫_ℂ = 1 := by simp
  have h2 : ⟪w, EuclideanSpace.single p (1 : ℂ)⟫_ℂ = 0 := by
    simp [EuclideanSpace.inner_single_right, hw]
  rw [h1, h2, zero_div, sub_zero, one_smul, mul_one, sub_zero]
  ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring

private theorem unitaryBumpFun_coord_of_ne {n : ℕ} {p j : Fin n} (hjp : j ≠ p)
    {w : EuclideanSpace ℂ (Fin n)} (hwj : w j = 0) (t : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    unitaryBumpFun p w t x j = x j := by
  dsimp only [unitaryBumpFun]; simp [PiLp.add_apply, PiLp.smul_apply, hwj, hjp.symm]

private theorem unitaryBumpFun_single_of_ne {n : ℕ} {p j : Fin n} (hjp : j ≠ p)
    {w : EuclideanSpace ℂ (Fin n)} (hwj : w j = 0) (t : ℝ) :
    unitaryBumpFun p w t (EuclideanSpace.single j (1 : ℂ)) = EuclideanSpace.single j (1 : ℂ) := by
  dsimp only [unitaryBumpFun]
  have h1 : ⟪EuclideanSpace.single p (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ = 0 := by
    simp [EuclideanSpace.inner_single_left, hjp]
  have h2 : ⟪w, EuclideanSpace.single j (1 : ℂ)⟫_ℂ = 0 := by
    simp [EuclideanSpace.inner_single_right, hwj]
  rw [h1, h2, zero_div, sub_zero, zero_smul, add_zero, mul_zero, sub_self, zero_smul, add_zero]

private theorem continuous_unitaryBumpFun_sqrt {n : ℕ} (p : Fin n) :
    Continuous fun q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      unitaryBumpFun p q.1 (Real.sqrt (1 - ‖q.1‖ ^ 2)) q.2 := by
  unfold unitaryBumpFun
  have ht : Continuous fun q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      Real.sqrt (1 - ‖q.1‖ ^ 2) := by fun_prop
  have hden : ∀ q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n),
      ((1 + Real.sqrt (1 - ‖q.1‖ ^ 2) : ℝ) : ℂ) ≠ 0 := fun q ↦
    Complex.ofReal_ne_zero.mpr (by linarith [Real.sqrt_nonneg (1 - ‖q.1‖ ^ 2)])
  have hz : Continuous fun q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      ⟪EuclideanSpace.single p (1 : ℂ), q.2⟫_ℂ := continuous_const.inner continuous_snd
  have hs : Continuous fun q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      ⟪q.1, q.2⟫_ℂ := continuous_fst.inner continuous_snd
  exact (continuous_snd.add ((hz.sub (hs.div (Complex.continuous_ofReal.comp
    (continuous_const.add ht)) hden)).smul continuous_fst)).add
    ((((Complex.continuous_ofReal.comp (ht.sub continuous_const)).mul hz).sub hs).smul
      continuous_const)

private noncomputable def safeBump {n : ℕ} (p : Fin n) (w : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  if h : w p = 0 ∧ ‖w‖ ≤ 1 then unitaryBump p w (Real.sqrt (1 - ‖w‖ ^ 2)) h.1
    (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by nlinarith [norm_nonneg w])]; ring)
  else LinearIsometryEquiv.refl ℂ _

private theorem safeBump_apply_of_mem {n : ℕ} {p : Fin n} {w : EuclideanSpace ℂ (Fin n)}
    (hw : w p = 0) (hn : ‖w‖ ≤ 1) (x : EuclideanSpace ℂ (Fin n)) :
    safeBump p w x = unitaryBumpFun p w (Real.sqrt (1 - ‖w‖ ^ 2)) x := by
  rw [safeBump, dite_eq_left ⟨hw, hn⟩]; rfl

private theorem safeBump_symm_apply_of_mem {n : ℕ} {p : Fin n} {w : EuclideanSpace ℂ (Fin n)}
    (hw : w p = 0) (hn : ‖w‖ ≤ 1) (x : EuclideanSpace ℂ (Fin n)) :
    (safeBump p w).symm x = unitaryBumpFun p (-w) (Real.sqrt (1 - ‖w‖ ^ 2)) x := by
  rw [safeBump, dite_eq_left ⟨hw, hn⟩]; rfl

/-- Support coordinate indices `{j < p r | ∀ a < r, j ≠ p a}` for row `r` of cell `lam`. -/
def cellSupport {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k) :
    Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
  j < schubertPivot hkn lam r ∧ ∀ a : Fin k, a < r → j ≠ schubertPivot hkn lam a

@[simp, grind =]
theorem mem_cellSupport_iff {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (r : Fin k) {j : Fin n} : j ∈ cellSupport hkn lam r ↔
      j < schubertPivot hkn lam r ∧ ∀ a : Fin k, a < r → j ≠ schubertPivot hkn lam a := by
  simp [cellSupport]

theorem pivot_notMem_cellSupport {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (a r : Fin k) :
    schubertPivot hkn lam a ∉ cellSupport hkn lam r := by
  rw [mem_cellSupport_iff]; rintro ⟨hlt, hne⟩; rcases lt_or_ge a r with har | hra
  · exact hne a har rfl
  · exact absurd ((schubertPivot hkn lam).monotone hra) (not_le_of_gt hlt)

theorem gt_pivot_notMem_cellSupport {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {r : Fin k} {j : Fin n}
    (hj : (schubertPivot hkn lam r : ℕ) < j.1) : j ∉ cellSupport hkn lam r := by
  rw [mem_cellSupport_iff]; rintro ⟨hlt, _⟩; exact absurd hj (not_lt_of_gt hlt)

theorem card_cellSupport {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (r : Fin k) : (cellSupport hkn lam r).card = lam.1.rowLen (k - 1 - r.1) := by
  let p := schubertPivot hkn lam; let I := Finset.Iio (p r); let S := Finset.univ.image p
  have hcs : cellSupport hkn lam r = I.filter (· ∉ S) := by
    ext j; simp only [mem_cellSupport_iff, Finset.mem_filter, I, Finset.mem_Iio, S,
      Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    refine ⟨fun ⟨hj, hne⟩ ↦ ⟨hj, fun a ha ↦ ?_⟩, fun ⟨hj, hne⟩ ↦ ⟨hj, fun a _ h ↦ hne a h.symm⟩⟩
    rcases lt_or_ge a r with har | hra
    · exact hne a har ha.symm
    · rw [← ha] at hj; exact absurd (p.monotone hra) (not_le_of_gt hj)
  have hIS : I.filter (· ∈ S) = (Finset.Iio r).image p := by
    ext j; simp only [Finset.mem_filter, I, Finset.mem_Iio, S, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hj, a, ha⟩ ↦ ⟨a, ?_, ha⟩, fun ⟨a, ha, ha_eq⟩ ↦ ⟨ha_eq ▸ p.strictMono ha, a, ha_eq⟩⟩
    by_contra hge; rw [← ha] at hj; exact absurd (p.monotone (Fin.not_lt.mp hge)) (not_le_of_gt hj)
  have hsum := Finset.card_filter_add_card_filter_not (s := I) (p := (· ∈ S))
  rw [hIS, Finset.card_image_of_injective _ p.injective, Fin.card_Iio, ← hcs,
    Fin.card_Iio (p r), coe_schubertPivot] at hsum; omega

theorem sum_two_mul_card_cellSupport {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (∑ r : Fin k, 2 * (cellSupport hkn lam r).card) = 2 * lam.1.card := by
  simp_rw [← Finset.mul_sum, card_cellSupport]; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam.1.rowLen (k - 1 - i)) k,
    Finset.sum_range_reflect (fun i ↦ lam.1.rowLen i) k,
    YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le]

private noncomputable def embedCellVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k)
    (v : EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card)) : EuclideanSpace ℂ (Fin n) :=
  let e := (cellSupport hkn lam r).orderIsoOfFin rfl
  WithLp.toLp 2 fun j : Fin n ↦ if h : j ∈ cellSupport hkn lam r then v (e.symm ⟨j, h⟩) else 0

private theorem embedCellVec_apply_notMem {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k)
    (v : EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card)) {j : Fin n}
    (hj : j ∉ cellSupport hkn lam r) : embedCellVec hkn lam r v j = 0 := by
  change (if h : j ∈ cellSupport hkn lam r then _ else 0) = 0
  rw [dite_eq_right (fun h ↦ absurd h hj)]

private theorem norm_embedCellVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k)
    (v : EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card)) :
    ‖embedCellVec hkn lam r v‖ = ‖v‖ := by
  let e := (cellSupport hkn lam r).orderIsoOfFin rfl
  have hsq : ‖embedCellVec hkn lam r v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsum1 : (∑ j : Fin n, ‖embedCellVec hkn lam r v j‖ ^ 2) =
        ∑ j ∈ cellSupport hkn lam r, ‖embedCellVec hkn lam r v j‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [embedCellVec_apply_notMem hkn lam r v hj, norm_zero, sq, mul_zero]
    rw [hsum1, ← Finset.sum_coe_sort (cellSupport hkn lam r)]
    refine Fintype.sum_equiv e.symm.toEquiv _ _ fun j ↦ ?_
    change ‖if h : j.1 ∈ cellSupport hkn lam r then v (e.symm ⟨j.1, h⟩) else 0‖ ^ 2 = _
    rw [dite_eq_left j.2]; rfl
  nlinarith [norm_nonneg (embedCellVec hkn lam r v), norm_nonneg v]

private theorem continuous_embedCellVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k) :
    Continuous (embedCellVec hkn lam r) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j ∈ cellSupport hkn lam r
  · simp only [hj, ↓reduceDIte]
    exact (PiLp.continuous_apply 2 (fun _ : Fin _ ↦ ℂ) _).comp continuous_id
  · simp only [hj, ↓reduceDIte]; exact continuous_const

private noncomputable def extractCellVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k) (w : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card) :=
  let e := (cellSupport hkn lam r).orderIsoOfFin rfl; WithLp.toLp 2 fun i ↦ w (e i).1

private theorem extractCellVec_embedCellVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k)
    (v : EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card)) :
    extractCellVec hkn lam r (embedCellVec hkn lam r v) = v := by
  let e := (cellSupport hkn lam r).orderIsoOfFin rfl; ext i
  change (if h : (e i).1 ∈ cellSupport hkn lam r then v (e.symm ⟨(e i).1, h⟩) else 0) = v i
  rw [dite_eq_left (e i).2]; exact congrArg v (e.symm_apply_apply i)

private theorem embedCellVec_extractCellVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k) {w : EuclideanSpace ℂ (Fin n)}
    (hw : ∀ j, j ∉ cellSupport hkn lam r → w j = 0) :
    embedCellVec hkn lam r (extractCellVec hkn lam r w) = w := by
  let e := (cellSupport hkn lam r).orderIsoOfFin rfl; ext j
  by_cases hj : j ∈ cellSupport hkn lam r
  · change (if h : j ∈ cellSupport hkn lam r then w (e (e.symm ⟨j, h⟩)).1 else 0) = w j
    rw [dite_eq_left hj, e.apply_symm_apply]
  · rw [embedCellVec_apply_notMem hkn lam r _ hj, hw j hj]

private def cellCoordEquiv {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    {m : ℕ} (hm : 2 * lam.1.card = m) :
    (r : Fin k) × Fin (2 * (cellSupport hkn lam r).card) ≃ Fin m :=
  finSigmaFinEquiv.trans (finCongr ((sum_two_mul_card_cellSupport hkn lam).trans hm))

private noncomputable def splitBallVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m)
    (x : Fin m → ℝ) (r : Fin k) : EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card) :=
  (TauCeti.complexEuclideanRealCoords rfl).unitBallHomeomorph.symm
    (fun j ↦ x (cellCoordEquiv hkn lam hm ⟨r, j⟩))

private noncomputable def assembleBallVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m)
    (v : ∀ r : Fin k, EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card)) : Fin m → ℝ :=
  fun idx ↦ let p := (cellCoordEquiv hkn lam hm).symm idx
    (TauCeti.complexEuclideanRealCoords rfl).unitBallHomeomorph (v p.1) p.2

private theorem assembleBallVec_splitBallVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m) (x : Fin m → ℝ) :
    assembleBallVec hkn lam hm (splitBallVec hkn lam hm x) = x := by
  ext idx; dsimp only [assembleBallVec, splitBallVec]; rw [Homeomorph.apply_symm_apply]
  exact congrArg x ((cellCoordEquiv hkn lam hm).apply_symm_apply idx)

private theorem splitBallVec_assembleBallVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m)
    (v : ∀ r : Fin k, EuclideanSpace ℂ (Fin (cellSupport hkn lam r).card)) :
    splitBallVec hkn lam hm (assembleBallVec hkn lam hm v) = v := by
  funext r; dsimp only [splitBallVec, assembleBallVec]
  have hfun : (fun j : Fin (2 * (cellSupport hkn lam r).card) ↦
      (TauCeti.complexEuclideanRealCoords rfl).unitBallHomeomorph
        (v ((cellCoordEquiv hkn lam hm).symm (cellCoordEquiv hkn lam hm ⟨r, j⟩)).1)
        ((cellCoordEquiv hkn lam hm).symm (cellCoordEquiv hkn lam hm ⟨r, j⟩)).2) =
      (TauCeti.complexEuclideanRealCoords rfl).unitBallHomeomorph (v r) := by
    funext j; rw [(cellCoordEquiv hkn lam hm).symm_apply_apply]
  rw [hfun, Homeomorph.symm_apply_apply]

private theorem continuous_splitBallVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m) (r : Fin k) :
    Continuous fun x : Fin m → ℝ ↦ splitBallVec hkn lam hm x r :=
  (Homeomorph.continuous_symm _).comp (continuous_pi fun _ ↦ continuous_apply _)

private theorem norm_splitBallVec_le_one_iff {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m) (x : Fin m → ℝ) :
    ‖x‖ ≤ 1 ↔ ∀ r : Fin k, ‖splitBallVec hkn lam hm x r‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; constructor
  · intro hx r; rw [splitBallVec, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_le_one_iff,
      pi_norm_le_iff_of_nonneg zero_le_one]; exact fun j ↦ hx _
  · intro hv idx; obtain ⟨⟨r, j⟩, rfl⟩ := (cellCoordEquiv hkn lam hm).surjective idx
    have hr := hv r
    rw [splitBallVec, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_le_one_iff,
      pi_norm_le_iff_of_nonneg zero_le_one] at hr; exact hr j

private theorem norm_splitBallVec_lt_one_iff {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m) (x : Fin m → ℝ) :
    ‖x‖ < 1 ↔ ∀ r : Fin k, ‖splitBallVec hkn lam hm x r‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]; constructor
  · intro hx r; rw [splitBallVec, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_lt_one_iff,
      pi_norm_lt_iff zero_lt_one]; exact fun j ↦ hx _
  · intro hv idx; obtain ⟨⟨r, j⟩, rfl⟩ := (cellCoordEquiv hkn lam hm).surjective idx
    have hr := hv r
    rw [splitBallVec, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_lt_one_iff,
      pi_norm_lt_iff zero_lt_one] at hr; exact hr j

private theorem mem_sphere_iff_splitBallVec {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m) (x : Fin m → ℝ) :
    x ∈ sphere (0 : Fin m → ℝ) 1 ↔ (∀ r : Fin k, ‖splitBallVec hkn lam hm x r‖ ≤ 1) ∧
      ∃ r : Fin k, ‖splitBallVec hkn lam hm x r‖ = 1 := by
  rw [mem_sphere_zero_iff_norm, le_antisymm_iff]; constructor
  · rintro ⟨hle, hge⟩; have hle' := (norm_splitBallVec_le_one_iff hkn lam hm x).mp hle
    refine ⟨hle', by_contra fun hlt ↦ ?_⟩; push Not at hlt
    exact not_lt_of_ge hge ((norm_splitBallVec_lt_one_iff hkn lam hm x).mpr
      fun r ↦ lt_of_le_of_ne (hle' r) (hlt r))
  · rintro ⟨hle', r, hr⟩
    exact ⟨(norm_splitBallVec_le_one_iff hkn lam hm x).mpr hle', le_of_not_gt fun hlt ↦
      absurd hr ((norm_splitBallVec_lt_one_iff hkn lam hm x).mp hlt r).ne⟩

/-! ### 3. Unitary Frame Prefix Maps, Cell Homeomorphisms, and CW Structure -/

private noncomputable def evalCellPrefix {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (w : Fin k → EuclideanSpace ℂ (Fin n)) :
    ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)
  | 0, x => x
  | m + 1, x => if hm : m < k then evalCellPrefix hkn lam w m (unitaryBumpFun
      (schubertPivot hkn lam ⟨m, hm⟩) (w ⟨m, hm⟩) (Real.sqrt (1 - ‖w ⟨m, hm⟩‖ ^ 2)) x)
    else evalCellPrefix hkn lam w m x

private theorem continuous_evalCellPrefix {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (m : ℕ) :
    Continuous fun q : (Fin k → EuclideanSpace ℂ (Fin n)) × EuclideanSpace ℂ (Fin n) ↦
      evalCellPrefix hkn lam q.1 m q.2 := by
  induction m with
  | zero => exact continuous_snd
  | succ m ih =>
    dsimp only [evalCellPrefix]; split_ifs with hm
    · exact ih.comp (continuous_fst.prodMk ((continuous_unitaryBumpFun_sqrt
        (schubertPivot hkn lam ⟨m, hm⟩)).comp (((continuous_apply (⟨m, hm⟩ : Fin k)).comp
          continuous_fst).prodMk continuous_snd)))
    · exact ih

private noncomputable def framePrefixMap {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (w : Fin k → EuclideanSpace ℂ (Fin n)) :
    ℕ → (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
  | 0 => LinearIsometryEquiv.refl ℂ _
  | m + 1 => if hm : m < k then
      (safeBump (schubertPivot hkn lam ⟨m, hm⟩) (w ⟨m, hm⟩)).trans (framePrefixMap hkn lam w m)
    else framePrefixMap hkn lam w m

private theorem framePrefixMap_eq_evalCellPrefix {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hw : ∀ r : Fin k, w r (schubertPivot hkn lam r) = 0 ∧ ‖w r‖ ≤ 1)
    (m : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    framePrefixMap hkn lam w m x = evalCellPrefix hkn lam w m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    dsimp only [framePrefixMap, evalCellPrefix]; split_ifs with hm
    · rw [LinearIsometryEquiv.trans_apply, ih,
        safeBump_apply_of_mem (hw ⟨m, hm⟩).1 (hw ⟨m, hm⟩).2]
    · exact ih x

private theorem framePrefixMap_congr_lt {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w₁ w₂ : Fin k → EuclideanSpace ℂ (Fin n)}
    (m : ℕ) (h : ∀ a : Fin k, a.1 < m → w₁ a = w₂ a) :
    framePrefixMap hkn lam w₁ m = framePrefixMap hkn lam w₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [framePrefixMap]; split_ifs with hm
    · rw [ih (fun a ha ↦ h a (Nat.lt_succ_of_lt ha)), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · exact ih (fun a ha ↦ h a (Nat.lt_succ_of_lt ha))

private theorem framePrefixMap_coord_eq {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hsupp : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w r j = 0)
    (hnorm : ∀ r : Fin k, ‖w r‖ ≤ 1) (m : ℕ) {j : Fin n}
    (hj : ∀ a : Fin k, a.1 < m → j ≠ schubertPivot hkn lam a ∧ j ∉ cellSupport hkn lam a)
    (x : EuclideanSpace ℂ (Fin n)) :
    framePrefixMap hkn lam w m x j = x j ∧ (framePrefixMap hkn lam w m).symm x j = x j := by
  induction m generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    dsimp only [framePrefixMap]; split_ifs with hm
    · have hjm := hj ⟨m, hm⟩ (Nat.lt_succ_self m)
      have hwm : (-w ⟨m, hm⟩) j = 0 := by simp [hsupp _ _ hjm.2]
      have hsub := fun a ha ↦ hj a (Nat.lt_succ_of_lt ha); constructor
      · rw [LinearIsometryEquiv.trans_apply, (ih hsub _).1,
          safeBump_apply_of_mem (hsupp _ _ (pivot_notMem_cellSupport hkn lam _ _)) (hnorm _),
          unitaryBumpFun_coord_of_ne hjm.1 (hsupp _ _ hjm.2)]
      · rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
          safeBump_symm_apply_of_mem (hsupp _ _ (pivot_notMem_cellSupport hkn lam _ _)) (hnorm _),
          unitaryBumpFun_coord_of_ne hjm.1 hwm, (ih hsub _).2]
    · exact ih (fun a ha ↦ hj a (Nat.lt_succ_of_lt ha)) x

private theorem framePrefixMap_single_pivot_of_lt {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hsupp : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w r j = 0)
    (hnorm : ∀ r : Fin k, ‖w r‖ ≤ 1) (m : ℕ) {r : Fin k} (hrm : r.1 < m) :
    framePrefixMap hkn lam w m (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) =
      framePrefixMap hkn lam w r.1 (w r + (Real.sqrt (1 - ‖w r‖ ^ 2) : ℂ) •
        EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    dsimp only [framePrefixMap]; split_ifs with hm
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrm) with heq | hlt
      · have hfin : (⟨m, hm⟩ : Fin k) = r := Fin.ext heq.symm; subst hfin
        rw [LinearIsometryEquiv.trans_apply,
          safeBump_apply_of_mem (hsupp _ _ (pivot_notMem_cellSupport hkn lam _ _)) (hnorm _),
          unitaryBumpFun_single_self (hsupp _ _ (pivot_notMem_cellSupport hkn lam _ _))]
      · have hne : schubertPivot hkn lam r ≠ schubertPivot hkn lam ⟨m, hm⟩ :=
          (schubertPivot hkn lam).injective.ne (by rw [Fin.ne_iff_vne]; dsimp only; omega)
        rw [LinearIsometryEquiv.trans_apply, safeBump_apply_of_mem (hsupp _ _
          (pivot_notMem_cellSupport hkn lam _ _)) (hnorm _), unitaryBumpFun_single_of_ne hne
          (hsupp _ _ (pivot_notMem_cellSupport hkn lam r _)), ih hlt]
    · exact ih (by omega)

private theorem framePrefixMap_cell_gt_coord {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hsupp : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w r j = 0)
    (hnorm : ∀ r : Fin k, ‖w r‖ ≤ 1) (r : Fin k) {j : Fin n}
    (hj : (schubertPivot hkn lam r : ℕ) < j.1) :
    framePrefixMap hkn lam w k (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) j = 0 := by
  rw [framePrefixMap_single_pivot_of_lt hkn lam hsupp hnorm k r.isLt,
    (framePrefixMap_coord_eq hkn lam hsupp hnorm r.1 (fun a ha ↦ by
      have hpa : (schubertPivot hkn lam a : ℕ) < j.1 :=
        lt_trans ((schubertPivot hkn lam).strictMono (Fin.lt_def.mpr ha)) hj
      exact ⟨Fin.ne_of_gt hpa, gt_pivot_notMem_cellSupport hkn lam hpa⟩) _).1,
    PiLp.add_apply, PiLp.smul_apply, hsupp r j (gt_pivot_notMem_cellSupport hkn lam hj),
    PiLp.single_apply, ite_eq_right (Fin.ne_of_gt hj), smul_zero, add_zero]

private theorem framePrefixMap_cell_pivot_coord {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hsupp : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w r j = 0)
    (hnorm : ∀ r : Fin k, ‖w r‖ ≤ 1) (r : Fin k) :
    framePrefixMap hkn lam w k (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ))
        (schubertPivot hkn lam r) = (Real.sqrt (1 - ‖w r‖ ^ 2) : ℂ) := by
  rw [framePrefixMap_single_pivot_of_lt hkn lam hsupp hnorm k r.isLt,
    (framePrefixMap_coord_eq hkn lam hsupp hnorm r.1 (fun a ha ↦ by
      have hpa : (schubertPivot hkn lam a : ℕ) < (schubertPivot hkn lam r : ℕ) :=
        (schubertPivot hkn lam).strictMono (Fin.lt_def.mpr ha)
      exact ⟨Fin.ne_of_gt hpa, gt_pivot_notMem_cellSupport hkn lam hpa⟩) _).1,
    PiLp.add_apply, PiLp.smul_apply, hsupp r _ (pivot_notMem_cellSupport hkn lam r r),
    PiLp.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one, zero_add]

private theorem orthonormal_framePrefixMap_pivots {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (w : Fin k → EuclideanSpace ℂ (Fin n)) :
    Orthonormal ℂ fun r : Fin k ↦
      framePrefixMap hkn lam w k (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) := by
  refine (orthonormal_iff_ite (v := fun r : Fin k ↦ framePrefixMap hkn lam w k
    (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)))).mpr fun r s ↦ ?_
  rw [(framePrefixMap hkn lam w k).inner_map_map]; by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs, EuclideanSpace.inner_single_left, (schubertPivot hkn lam).injective.ne hrs]

private noncomputable def cellSpanPlane {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (w : Fin k → EuclideanSpace ℂ (Fin n)) :
    TauCeti.finiteGrassmannian ℂ k n := TauCeti.finiteGrassmannian.frameSpan
  ⟨fun r j ↦ framePrefixMap hkn lam w k (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) j,
    (orthonormal_framePrefixMap_pivots hkn lam w).linearIndependent.map'
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap (LinearEquiv.ker _)⟩

private theorem finrank_inf_stdFlag_ge {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (w : Fin k → EuclideanSpace ℂ (Fin n))
    (r : Fin k) (d : ℕ) (hd : ∀ s ≤ r, (fun j ↦ framePrefixMap hkn lam w k
      (EuclideanSpace.single (schubertPivot hkn lam s) (1 : ℂ)) j) ∈ stdFlagSubspace n d) :
    r.1 + 1 ≤ Module.finrank ℂ ↥((cellSpanPlane hkn lam w).1 ⊓ stdFlagSubspace n d) := by
  let u : Fin k → Fin n → ℂ := fun s j ↦
    framePrefixMap hkn lam w k (EuclideanSpace.single (schubertPivot hkn lam s) (1 : ℂ)) j
  have hu_li : LinearIndependent ℂ (fun s : Finset.Iic r ↦ u s.1) :=
    ((orthonormal_framePrefixMap_pivots hkn lam w).linearIndependent.map'
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap (LinearEquiv.ker _)).comp
      Subtype.val Subtype.val_injective
  have hfin : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun s : Finset.Iic r ↦ u s.1)) ≤
      Module.finrank ℂ ↥((cellSpanPlane hkn lam w).1 ⊓ stdFlagSubspace n d) :=
    Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s ↦
      ⟨by rw [cellSpanPlane, TauCeti.finiteGrassmannian.coe_frameSpan]
          exact Submodule.subset_span ⟨s.1, rfl⟩, hd s.1 (Finset.mem_Iic.mp s.2)⟩))
  rw [finrank_span_eq_card hu_li, Fintype.card_coe, Fin.card_Iic] at hfin; exact hfin

private theorem cellSpanPlane_mem_schubertRankLocus {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hsupp : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w r j = 0)
    (hnorm : ∀ r : Fin k, ‖w r‖ ≤ 1) : cellSpanPlane hkn lam w ∈ schubertRankLocus hkn lam :=
  fun r ↦ finrank_inf_stdFlag_ge hkn lam w r _ fun s hsr ↦ (mem_stdFlagSubspace_iff).mpr fun _ hj ↦
    framePrefixMap_cell_gt_coord hkn lam hsupp hnorm s
      (lt_of_le_of_lt ((schubertPivot hkn lam).monotone hsr) hj)

private theorem cellSpanPlane_mem_schubertCell {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hsupp : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w r j = 0)
    (hnorm : ∀ r : Fin k, ‖w r‖ < 1) : cellSpanPlane hkn lam w ∈ schubertCell hkn lam := by
  have hnorm_le : ∀ r : Fin k, ‖w r‖ ≤ 1 := fun r ↦ (hnorm r).le
  rw [mem_schubertCell_iff_flagPivots]
  let b := Pi.basisFun ℂ (Fin n); let p := schubertPivot hkn lam
  have hsub : Finset.univ.image p ⊆ b.flagPivots (cellSpanPlane hkn lam w).1 := by
    intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨r, -, rfl⟩
    rw [Module.Basis.mem_flagPivots]
    let ur : Fin n → ℂ := fun j ↦
      framePrefixMap hkn lam w k (EuclideanSpace.single (p r) (1 : ℂ)) j
    refine ⟨ur, ?_, ?_, ?_⟩
    · rw [cellSpanPlane, TauCeti.finiteGrassmannian.coe_frameSpan]
      exact Submodule.subset_span ⟨r, rfl⟩
    · rw [b.mem_flag_iff_repr_eq_zero]; intro j hj
      simpa [b, ur] using framePrefixMap_cell_gt_coord hkn lam hsupp hnorm_le r
        (Fin.lt_def.mp (Fin.succ_le_castSucc_iff.mp hj))
    · have hcoord := framePrefixMap_cell_pivot_coord hkn lam hsupp hnorm_le r
      change ur (p r) = (Real.sqrt (1 - ‖w r‖ ^ 2) : ℂ) at hcoord
      have hpos : 0 < Real.sqrt (1 - ‖w r‖ ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hnorm r, norm_nonneg (w r)])
      simpa [b, hcoord] using Complex.ofReal_ne_zero.mpr hpos.ne'
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Module.Basis.card_flagPivots, (cellSpanPlane hkn lam w).2,
    Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]

private theorem cellSpanPlane_notMem_schubertCell_of_norm_eq_one {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w : Fin k → EuclideanSpace ℂ (Fin n)}
    (hsupp : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w r j = 0)
    (hnorm : ∀ r : Fin k, ‖w r‖ ≤ 1) {r₀ : Fin k} (hr₀ : ‖w r₀‖ = 1) :
    cellSpanPlane hkn lam w ∉ schubertCell hkn lam := by
  intro hmem; have ⟨_, hlo⟩ := (mem_schubertCell_iff_jumpDims hkn lam).mp hmem r₀
  have hfin := finrank_inf_stdFlag_ge hkn lam w r₀ (schubertPivot hkn lam r₀ : ℕ) fun s hsr ↦ by
    rw [mem_stdFlagSubspace_iff]; intro j hj
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · rcases eq_or_lt_of_le hj with hjeq | hjgt
      · rw [show j = schubertPivot hkn lam s from Fin.ext hjeq.symm]
        simpa [hr₀] using framePrefixMap_cell_pivot_coord hkn lam hsupp hnorm s
      · exact framePrefixMap_cell_gt_coord hkn lam hsupp hnorm s hjgt
    · exact framePrefixMap_cell_gt_coord hkn lam hsupp hnorm s
        (lt_of_lt_of_le ((schubertPivot hkn lam).strictMono hlt) hj)
  omega

private theorem orthonormal_flag_basis_unique {k n : ℕ} (p : Fin k ↪o Fin n)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hV : Module.finrank ℂ V = k)
    {u₁ u₂ : Fin k → EuclideanSpace ℂ (Fin n)}
    (ho₁ : Orthonormal ℂ u₁) (ho₂ : Orthonormal ℂ u₂) (hm₁ : ∀ r, u₁ r ∈ V) (hm₂ : ∀ r, u₂ r ∈ V)
    (hv₁ : ∀ r : Fin k, ∀ j : Fin n, (p r : ℕ) < j.1 → u₁ r j = 0)
    (hv₂ : ∀ r : Fin k, ∀ j : Fin n, (p r : ℕ) < j.1 → u₂ r j = 0)
    (hp₁ : ∀ r : Fin k, ∃ a : ℝ, 0 < a ∧ u₁ r (p r) = (a : ℂ))
    (hp₂ : ∀ r : Fin k, ∃ a : ℝ, 0 < a ∧ u₂ r (p r) = (a : ℂ)) :
    ∀ r : Fin k, u₁ r = u₂ r := by
  have hli : LinearIndependent ℂ (fun r : Fin k ↦ (⟨u₁ r, hm₁ r⟩ : V)) :=
    linearIndependent_iff.mpr fun l hl ↦ linearIndependent_iff.mp ho₁.linearIndependent l
      (by simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        Submodule.coe_smul] using congrArg Subtype.val hl)
  have hspan : Submodule.span ℂ (Set.range (fun r : Fin k ↦ (⟨u₁ r, hm₁ r⟩ : V))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hV])
  have hstrong : ∀ m ≤ k, ∀ s : Fin k, s.1 < m → u₁ s = u₂ s := by
    intro m hm; induction m with
    | zero => intro s hs; omega
    | succ m ih =>
      intro s hs; rcases lt_or_ge s.1 m with hlt | hge
      · exact ih (Nat.le_of_succ_le hm) s hlt
      · have hmem : (⟨u₂ s, hm₂ s⟩ : V) ∈ Submodule.span ℂ
            (Set.range fun r : Fin k ↦ (⟨u₁ r, hm₁ r⟩ : V)) := hspan.symm ▸ Submodule.mem_top
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
        have hdecomp : u₂ s = ∑ t : Fin k, c t • u₁ t := by
          simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc.symm
        have hlt_zero : ∀ t : Fin k, t < s → c t = 0 := fun t hts ↦ by
          have hut := ih (Nat.le_of_succ_le hm) t (by rw [Fin.lt_def] at hts; omega)
          have hlhs : ⟪u₁ t, u₂ s⟫_ℂ = 0 := by
            rw [hut]; exact (orthonormal_iff_ite.mp ho₂ t s).trans (ite_eq_right hts.ne)
          have heq := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ ⟪u₁ t, z⟫_ℂ) hdecomp
          rw [hlhs, inner_sum] at heq
          simp only [inner_smul_right, orthonormal_iff_ite.mp ho₁, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at heq; exact heq.symm
        have hgt_zero : ∀ d : ℕ, ∀ t : Fin k, k - 1 - t.1 < d → s < t → c t = 0 := by
          intro d; induction d with
          | zero => intro t _ _; omega
          | succ d ihd =>
            intro t hd hst; by_cases hlt' : k - 1 - t.1 < d
            · exact ihd t hlt' hst
            · have heq := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦
                ⟪EuclideanSpace.single (p t) (1 : ℂ), z⟫_ℂ) hdecomp
              simp only [inner_sum, inner_smul_right, EuclideanSpace.inner_single_left,
                map_one, one_mul, hv₂ s (p t) (p.strictMono hst)] at heq
              rw [Finset.sum_eq_single t (fun i _ hit ↦ by
                rcases lt_or_gt_of_ne hit with hit' | hti'
                · rw [hv₁ i (p t) (p.strictMono hit'), mul_zero]
                · rw [ihd i (by rw [Fin.lt_def] at hti'; omega) (lt_trans hst hti'), zero_mul])
                (fun hnt ↦ absurd (Finset.mem_univ t) hnt)] at heq
              obtain ⟨a₁, ha₁, hup⟩ := hp₁ t; rw [hup] at heq
              exact (mul_eq_zero.mp heq.symm).resolve_right (Complex.ofReal_ne_zero.mpr ha₁.ne')
        have hc_eq : u₂ s = c s • u₁ s := by
          rw [hdecomp]; refine Finset.sum_eq_single s (fun t _ hts ↦ ?_)
            (fun hns ↦ absurd (Finset.mem_univ s) hns)
          rcases lt_or_gt_of_ne hts with hlt' | hgt'
          · rw [hlt_zero t hlt', zero_smul]
          · rw [hgt_zero k t (by omega) hgt', zero_smul]
        have hc_norm : ‖c s‖ = 1 := by
          have h1 := congrArg norm hc_eq; rw [norm_smul, ho₂.1 s, ho₁.1 s, mul_one] at h1
          exact h1.symm
        obtain ⟨a₁, ha₁, hup₁⟩ := hp₁ s; obtain ⟨a₂, ha₂, hup₂⟩ := hp₂ s
        have hcoord := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z (p s)) hc_eq
        rw [PiLp.smul_apply, smul_eq_mul, hup₁, hup₂] at hcoord
        have hcreal : c s = ((a₂ / a₁ : ℝ) : ℂ) := by
          have h1 : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁.ne'
          rw [← mul_div_cancel_right₀ (c s) h1, ← hcoord]; push_cast; rfl
        have ha_eq : a₂ / a₁ = 1 := by
          rw [hcreal, Complex.norm_real, Real.norm_of_nonneg (div_pos ha₂ ha₁).le] at hc_norm
          exact hc_norm
        rw [hcreal, ha_eq, Complex.ofReal_one, one_smul] at hc_eq; exact hc_eq.symm
  exact fun r ↦ hstrong k le_rfl r r.isLt

private theorem cellSpanPlane_inj {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {w₁ w₂ : Fin k → EuclideanSpace ℂ (Fin n)}
    (hs₁ : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w₁ r j = 0)
    (hs₂ : ∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → w₂ r j = 0)
    (hn₁ : ∀ r : Fin k, ‖w₁ r‖ < 1) (hn₂ : ∀ r : Fin k, ‖w₂ r‖ < 1)
    (heq : cellSpanPlane hkn lam w₁ = cellSpanPlane hkn lam w₂) : w₁ = w₂ := by
  let hn₁' := fun r ↦ (hn₁ r).le; let hn₂' := fun r ↦ (hn₂ r).le
  have hu_eq := orthonormal_flag_basis_unique (schubertPivot hkn lam)
    (cellSpanPlane hkn lam w₁).toEuclidean (TauCeti.finiteGrassmannian.finrank_toEuclidean _)
    (orthonormal_framePrefixMap_pivots hkn lam w₁) (orthonormal_framePrefixMap_pivots hkn lam w₂)
    (fun r ↦ by rw [TauCeti.finiteGrassmannian.mem_toEuclidean, cellSpanPlane,
      TauCeti.finiteGrassmannian.coe_frameSpan]; exact Submodule.subset_span ⟨r, rfl⟩)
    (fun r ↦ by rw [heq, TauCeti.finiteGrassmannian.mem_toEuclidean, cellSpanPlane,
      TauCeti.finiteGrassmannian.coe_frameSpan]; exact Submodule.subset_span ⟨r, rfl⟩)
    (fun r j hj ↦ framePrefixMap_cell_gt_coord hkn lam hs₁ hn₁' r hj)
    (fun r j hj ↦ framePrefixMap_cell_gt_coord hkn lam hs₂ hn₂' r hj)
    (fun r ↦ ⟨_, Real.sqrt_pos.mpr (by nlinarith [hn₁ r, norm_nonneg (w₁ r)]),
      framePrefixMap_cell_pivot_coord hkn lam hs₁ hn₁' r⟩)
    (fun r ↦ ⟨_, Real.sqrt_pos.mpr (by nlinarith [hn₂ r, norm_nonneg (w₂ r)]),
      framePrefixMap_cell_pivot_coord hkn lam hs₂ hn₂' r⟩)
  have hstrong : ∀ m ≤ k, ∀ r : Fin k, r.1 < m → w₁ r = w₂ r := by
    intro m hm; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rcases lt_or_ge r.1 m with hlt | hge
      · exact ih (Nat.le_of_succ_le hm) r hlt
      · have hpref := framePrefixMap_congr_lt hkn lam r.1 fun a ha ↦
          ih (Nat.le_of_succ_le hm) a (by omega)
        have hu' := hu_eq r
        rw [framePrefixMap_single_pivot_of_lt hkn lam hs₁ hn₁' k r.isLt,
          framePrefixMap_single_pivot_of_lt hkn lam hs₂ hn₂' k r.isLt, hpref] at hu'
        have hinj := (framePrefixMap hkn lam w₂ r.1).injective hu'
        ext j; by_cases hj : j ∈ cellSupport hkn lam r
        · have hj_ne : j ≠ schubertPivot hkn lam r :=
            fun h ↦ pivot_notMem_cellSupport hkn lam r r (h ▸ hj)
          simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hj_ne] using
            congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) hinj
        · rw [hs₁ r j hj, hs₂ r j hj]
  exact funext fun r ↦ hstrong k le_rfl r r.isLt

private noncomputable def stdOrthonormalFlagFrame {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (V : TauCeti.finiteGrassmannian ℂ k n) :
    Fin k → EuclideanSpace ℂ (Fin n) := gramSchmidtNormed ℂ fun r ↦
  WithLp.toLp 2 ((Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (schubertPivot hkn lam r))

private noncomputable def maskCellSupport {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k) (y : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ if j ∈ cellSupport hkn lam r then y j else 0

private noncomputable def recoverW {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (u : Fin k → EuclideanSpace ℂ (Fin n)) :
    ℕ → Fin k → EuclideanSpace ℂ (Fin n)
  | 0 => 0
  | m + 1 => if hm : m < k then let w := recoverW hkn lam u m
      Function.update w ⟨m, hm⟩ (maskCellSupport hkn lam ⟨m, hm⟩
        ((framePrefixMap hkn lam w m).symm (u ⟨m, hm⟩))) else recoverW hkn lam u m

private theorem recoverW_props {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {u : Fin k → EuclideanSpace ℂ (Fin n)}
    (ho : Orthonormal ℂ u)
    (hv : ∀ r : Fin k, ∀ j : Fin n, (schubertPivot hkn lam r : ℕ) < j.1 → u r j = 0)
    (hp : ∀ r : Fin k, ∃ a : ℝ, 0 < a ∧ u r (schubertPivot hkn lam r) = (a : ℂ)) :
    ∀ m ≤ k, (∀ r : Fin k, m ≤ r.1 → recoverW hkn lam u m r = 0) ∧
      (∀ r : Fin k, ∀ j : Fin n, j ∉ cellSupport hkn lam r → recoverW hkn lam u m r j = 0) ∧
      (∀ r : Fin k, ‖recoverW hkn lam u m r‖ < 1) ∧
      (∀ a : Fin k, a.1 < m → framePrefixMap hkn lam (recoverW hkn lam u m) m
        (EuclideanSpace.single (schubertPivot hkn lam a) (1 : ℂ)) = u a) := by
  intro m hm_le; induction m with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ ↦ by dsimp only [recoverW]; rw [Pi.zero_apply, norm_zero]; exact zero_lt_one,
      fun _ ha ↦ absurd ha (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨ih_z, ih_supp, ih_norm, ih_eq⟩ := ih (Nat.le_of_succ_le hm_le)
    have hm : m < k := Nat.lt_of_succ_le hm_le; dsimp only [recoverW]; rw [dite_eq_left hm]
    set w := recoverW hkn lam u m; let r₀ : Fin k := ⟨m, hm⟩
    let y := (framePrefixMap hkn lam w m).symm (u r₀); set w₀ := maskCellSupport hkn lam r₀ y
    set w' := Function.update w r₀ w₀; have hnorm_le : ∀ r, ‖w r‖ ≤ 1 := fun r ↦ (ih_norm r).le
    have hy_norm : ‖y‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ho.1 r₀]
    have hy_piv_lt : ∀ a : Fin k, a < r₀ → y (schubertPivot hkn lam a) = 0 := fun a ha ↦ by
      have hinner : ⟪EuclideanSpace.single (schubertPivot hkn lam a) (1 : ℂ), y⟫_ℂ = 0 := by
        calc ⟪EuclideanSpace.single (schubertPivot hkn lam a) (1 : ℂ), y⟫_ℂ
            = ⟪framePrefixMap hkn lam w m (EuclideanSpace.single (schubertPivot hkn lam a) 1),
                framePrefixMap hkn lam w m y⟫_ℂ :=
                ((framePrefixMap hkn lam w m).inner_map_map _ _).symm
          _ = ⟪u a, u r₀⟫_ℂ := by rw [ih_eq a ha, LinearIsometryEquiv.apply_symm_apply]
          _ = 0 := orthonormal_iff_ite.mp ho a r₀ |>.trans (ite_eq_right ha.ne)
      simpa [EuclideanSpace.inner_single_left, map_one, one_mul] using hinner
    have hy_coord : ∀ j : Fin n, (schubertPivot hkn lam r₀ : ℕ) ≤ j.1 → y j = u r₀ j := fun j hj ↦
      (framePrefixMap_coord_eq hkn lam ih_supp hnorm_le m (fun a ha ↦ by
        have hpa : (schubertPivot hkn lam a : ℕ) < j.1 :=
          lt_of_lt_of_le ((schubertPivot hkn lam).strictMono (Fin.lt_def.mpr ha)) hj
        exact ⟨Fin.ne_of_gt hpa, gt_pivot_notMem_cellSupport hkn lam hpa⟩) (u r₀)).2
    obtain ⟨a_pos, ha_pos, ha_eq⟩ := hp r₀
    have hy_decomp :
        y = w₀ + (a_pos : ℂ) • EuclideanSpace.single (schubertPivot hkn lam r₀) (1 : ℂ) := by
      ext j; change y j = (if j ∈ cellSupport hkn lam r₀ then y j else 0) +
        (a_pos : ℂ) * (EuclideanSpace.single (schubertPivot hkn lam r₀) (1 : ℂ)) j
      by_cases hj : j ∈ cellSupport hkn lam r₀
      · rw [ite_eq_left hj, PiLp.single_apply, ite_eq_right (fun h ↦ by
          rw [h] at hj; exact pivot_notMem_cellSupport hkn lam r₀ r₀ hj), mul_zero, add_zero]
      · rcases eq_or_ne j (schubertPivot hkn lam r₀) with rfl | hj_ne
        · rw [ite_eq_right (pivot_notMem_cellSupport hkn lam r₀ r₀), zero_add,
            PiLp.single_apply, ite_eq_left rfl, mul_one, hy_coord _ le_rfl, ha_eq]
        · have hy0 : y j = 0 := by
            rcases lt_trichotomy j (schubertPivot hkn lam r₀) with hlt | hjeq | hgt
            · simp only [mem_cellSupport_iff, not_and, not_forall, not_not] at hj
              obtain ⟨a, har, rfl⟩ := hj hlt; exact hy_piv_lt a har
            · exact absurd hjeq hj_ne
            · rw [hy_coord j hgt.le, hv r₀ j hgt]
          rw [ite_eq_right hj, PiLp.single_apply, ite_eq_right hj_ne, mul_zero, add_zero, hy0]
    have hw0_supp : ∀ j : Fin n, j ∉ cellSupport hkn lam r₀ → w₀ j = 0 := fun j hj ↦ by
      change (if j ∈ cellSupport hkn lam r₀ then y j else 0) = 0; rw [ite_eq_right hj]
    have hw0_norm_sq : ‖w₀‖ ^ 2 + a_pos ^ 2 = 1 := by
      have hw0p : ⟪w₀, EuclideanSpace.single (schubertPivot hkn lam r₀) (1 : ℂ)⟫_ℂ = 0 := by
        simp [EuclideanSpace.inner_single_right,
          hw0_supp _ (pivot_notMem_cellSupport hkn lam r₀ r₀)]
      have hw0p' : ⟪EuclideanSpace.single (schubertPivot hkn lam r₀) (1 : ℂ), w₀⟫_ℂ = 0 := by
        simp [EuclideanSpace.inner_single_left,
          hw0_supp _ (pivot_notMem_cellSupport hkn lam r₀ r₀)]
      have hsq : ((1 : ℝ) : ℂ) = ⟪y, y⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K, hy_norm]; norm_num
      have he : ⟪EuclideanSpace.single (schubertPivot hkn lam r₀) (1 : ℂ),
          EuclideanSpace.single (schubertPivot hkn lam r₀) (1 : ℂ)⟫_ℂ = 1 := by simp
      rw [hy_decomp, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, hw0p, hw0p'] at hsq; simp only [mul_zero, add_zero, zero_add] at hsq
      rw [inner_smul_left, inner_smul_right, he, mul_one, Complex.conj_ofReal,
        ← inner_self_ofReal_re w₀, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hsq
      exact (Complex.ofReal_injective (show ((1 : ℝ) : ℂ) = ((‖w₀‖ ^ 2 + a_pos ^ 2 : ℝ) : ℂ)
        from by push_cast; simpa [sq] using hsq)).symm
    have hw0_norm : ‖w₀‖ < 1 := by nlinarith [norm_nonneg w₀]
    refine ⟨fun r hr ↦ ?_, fun r j hj ↦ ?_, fun r ↦ ?_, fun a ha ↦ ?_⟩
    · dsimp only [w']; rw [Function.update_of_ne (Fin.ne_of_gt (Fin.lt_def.mpr (by
        dsimp only [r₀]; omega)))]; exact ih_z r (Nat.le_of_succ_le hr)
    · by_cases hr : r = r₀
      · subst hr; simp [w', hw0_supp j hj]
      · simp [w', Function.update_of_ne hr, ih_supp r j hj]
    · by_cases hr : r = r₀
      · subst hr; simpa [w'] using hw0_norm
      · simpa [w', Function.update_of_ne hr] using ih_norm r
    · have hpref_eq : framePrefixMap hkn lam w' m = framePrefixMap hkn lam w m :=
        framePrefixMap_congr_lt hkn lam m fun b hb ↦
          Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr hb)) w₀ w
      dsimp only [framePrefixMap]; rw [dite_eq_left hm, LinearIsometryEquiv.trans_apply, hpref_eq]
      have hwa : w' r₀ = w₀ := Function.update_self r₀ w₀ w
      rcases lt_or_ge a.1 m with hlt | hge
      · have hne : schubertPivot hkn lam a ≠ schubertPivot hkn lam r₀ :=
          (schubertPivot hkn lam).injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr hlt))
        change framePrefixMap hkn lam w m (safeBump (schubertPivot hkn lam r₀) (w' r₀)
          (EuclideanSpace.single (schubertPivot hkn lam a) (1 : ℂ))) = u a
        rw [hwa, safeBump_apply_of_mem (hw0_supp _ (pivot_notMem_cellSupport hkn lam r₀ r₀))
          hw0_norm.le, unitaryBumpFun_single_of_ne hne
            (hw0_supp _ (pivot_notMem_cellSupport hkn lam a r₀)), ih_eq a hlt]
      · have ha_eq : a = r₀ := Fin.ext (by dsimp only [r₀]; omega); subst ha_eq
        have hsqrt : Real.sqrt (1 - ‖w₀‖ ^ 2) = a_pos := by
          rw [show (1 - ‖w₀‖ ^ 2 : ℝ) = a_pos ^ 2 by linarith, Real.sqrt_sq ha_pos.le]
        change framePrefixMap hkn lam w m (safeBump (schubertPivot hkn lam r₀) (w' r₀)
          (EuclideanSpace.single (schubertPivot hkn lam r₀) (1 : ℂ))) = u r₀
        rw [hwa, safeBump_apply_of_mem (hw0_supp _ (pivot_notMem_cellSupport hkn lam r₀ r₀))
          hw0_norm.le, unitaryBumpFun_single_self
            (hw0_supp _ (pivot_notMem_cellSupport hkn lam r₀ r₀)),
          hsqrt, ← hy_decomp, LinearIsometryEquiv.apply_symm_apply]

private theorem stdOrthonormalFlagFrame_props {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {V : TauCeti.finiteGrassmannian ℂ k n}
    (hV : V ∈ schubertCell hkn lam) :
    let u := stdOrthonormalFlagFrame hkn lam V
    Orthonormal ℂ u ∧ (∀ r : Fin k, u r ∈ V.toEuclidean) ∧
      (∀ r : Fin k, ∀ j : Fin n, (schubertPivot hkn lam r : ℕ) < j.1 → u r j = 0) ∧
      (∀ r : Fin k, ∃ a : ℝ, 0 < a ∧ u r (schubertPivot hkn lam r) = (a : ℂ)) := by
  let p := schubertPivot hkn lam; let bas := Pi.basisFun ℂ (Fin n)
  have hpr_mem : ∀ r : Fin k, p r ∈ bas.flagPivots V.1 := fun r ↦
    ((mem_schubertCell_iff_flagPivots hkn lam).mp hV) ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ r)
  let b : Fin k → EuclideanSpace ℂ (Fin n) := fun r ↦ WithLp.toLp 2 (bas.flagEchelon V.1 (p r))
  have hb_li : LinearIndependent ℂ b := ((bas.linearIndependent_flagEchelon V.1).comp
    (fun r : Fin k ↦ (⟨p r, hpr_mem r⟩ : bas.flagPivots V.1))
    (fun r₁ r₂ h ↦ p.injective (congrArg Subtype.val h))).map'
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap (LinearEquiv.ker _)
  have hb_vanish : ∀ r : Fin k, ∀ j : Fin n, (p r : ℕ) < j.1 → b r j = 0 := fun r j hj ↦ by
    have hmem_flag : bas.flagEchelon V.1 (p r) ∈ bas.flag (p r).succ :=
      bas.flagEchelon_mem_flag V.1 (p r)
    simpa [b, bas] using
      (bas.mem_flag_iff_repr_eq_zero.mp hmem_flag)
      j (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr hj))
  have hb_piv : ∀ r : Fin k, b r (p r) = 1 := fun r ↦ by
    simpa [b, bas] using bas.repr_flagEchelon (p r) (hpr_mem r)
  have hgs_vanish : ∀ r : Fin k, ∀ j : Fin n, (p r : ℕ) < j.1 → gramSchmidt ℂ b r j = 0 := by
    intro r j hj; refine Submodule.span_induction (p := fun z _ ↦ z j = 0)
      (by rintro _ ⟨s, hs, rfl⟩; exact hb_vanish s j (lt_of_le_of_lt (p.monotone hs) hj))
      rfl (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx])
      (gramSchmidt_mem_span ℂ b (le_refl r))
  have hgs_piv : ∀ r : Fin k, gramSchmidt ℂ b r (p r) = 1 := fun r ↦ by
    have hdef := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦
      ⟪EuclideanSpace.single (p r) (1 : ℂ), z⟫_ℂ) (gramSchmidt_def'' ℂ b r)
    simp only [inner_add_right, inner_sum, inner_smul_right, EuclideanSpace.inner_single_left,
      map_one, one_mul] at hdef
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [hgs_vanish i (p r) (p.strictMono (Finset.mem_Iio.mp hi)), mul_zero],
      add_zero, hb_piv r] at hdef; exact hdef.symm
  refine ⟨gramSchmidtNormed_orthonormal hb_li, fun r ↦ ?_, fun r j hj ↦ ?_, fun r ↦ ?_⟩
  · have hmem : gramSchmidtNormed ℂ b r ∈ Submodule.span ℂ (Set.range b) := by
      rw [← span_gramSchmidt, ← span_gramSchmidtNormed_range b]
      exact Submodule.subset_span ⟨r, rfl⟩
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s ↦
      TauCeti.finiteGrassmannian.mem_toEuclidean.mpr (bas.flagEchelon_mem V.1 (p s))) hmem
  · dsimp only [stdOrthonormalFlagFrame, gramSchmidtNormed]
    rw [PiLp.smul_apply, smul_eq_mul, hgs_vanish r j hj, mul_zero]
  · refine ⟨_, inv_pos.mpr (norm_pos_iff.mpr (gramSchmidt_ne_zero r hb_li)), ?_⟩
    dsimp only [stdOrthonormalFlagFrame, gramSchmidtNormed]
    rw [PiLp.smul_apply, smul_eq_mul, hgs_piv r, mul_one]; push_cast; rfl

private theorem cellSpanPlane_recoverW {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {V : TauCeti.finiteGrassmannian ℂ k n}
    (hV : V ∈ schubertCell hkn lam) :
    cellSpanPlane hkn lam (recoverW hkn lam (stdOrthonormalFlagFrame hkn lam V) k) = V := by
  obtain ⟨ho, hm, hv, hp⟩ := stdOrthonormalFlagFrame_props hkn lam hV
  obtain ⟨_, _, _, heq⟩ := recoverW_props hkn lam ho hv hp k le_rfl; apply Subtype.ext
  have heu : (cellSpanPlane hkn lam
      (recoverW hkn lam (stdOrthonormalFlagFrame hkn lam V) k)).toEuclidean = V.toEuclidean := by
    refine Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) (by
      rw [TauCeti.finiteGrassmannian.finrank_toEuclidean,
        TauCeti.finiteGrassmannian.finrank_toEuclidean])
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean, cellSpanPlane,
      TauCeti.finiteGrassmannian.coe_frameSpan] at hx
    have hmap : x ∈ Submodule.span ℂ (Set.range fun r : Fin k ↦ framePrefixMap hkn lam
        (recoverW hkn lam (stdOrthonormalFlagFrame hkn lam V) k) k
        (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ))) := by
      have hx' : (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)) x ∈ Submodule.map
          (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap (Submodule.span ℂ (Set.range fun r ↦
            framePrefixMap hkn lam (recoverW hkn lam (stdOrthonormalFlagFrame hkn lam V) k) k
              (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)))) := by
        rw [Submodule.map_span, ← Set.range_comp]; exact hx
      obtain ⟨y, hy, hy_eq⟩ := Submodule.mem_map.mp hx'
      convert hy using 1; exact (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective hy_eq.symm
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r ↦ by rw [heq r r.isLt]; exact hm r)
      hmap
  exact Submodule.ext fun x ↦ by
    simpa [TauCeti.finiteGrassmannian.mem_toEuclidean] using
      SetLike.ext_iff.mp heu (WithLp.toLp 2 x)

private theorem continuousOn_symm_of_compact_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    {m : ℕ} (f : PartialEquiv (Fin m → ℝ) X) (hf_src : f.source = ball 0 1)
    (hf_cont : ContinuousOn f (closedBall 0 1)) (hf_sph : Disjoint (f '' sphere 0 1) f.target) :
    ContinuousOn f.symm f.target := by
  rw [continuousOn_iff_continuous_domRestrict]; refine continuous_iff_isClosed.mpr fun F hF ↦ ?_
  let K : Set (Fin m → ℝ) := (F ∩ closedBall 0 1) ∪ sphere 0 1
  have hK_sub : K ⊆ closedBall 0 1 := union_subset inter_subset_right sphere_subset_closedBall
  have hK_compact : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset
    ((hF.inter isClosed_closedBall).union isClosed_sphere) hK_sub
  have hfK_closed : IsClosed (f '' K) :=
    (hK_compact.image_of_continuousOn (hf_cont.mono hK_sub)).isClosed
  have hpre : f.target.domRestrict f.symm ⁻¹' F = Subtype.val ⁻¹' (f '' K) := by
    ext ⟨y, hy⟩; simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_image]; constructor
    · intro hyF; exact ⟨f.symm y,
        Or.inl ⟨hyF, ball_subset_closedBall (hf_src ▸ f.map_target hy)⟩, f.right_inv hy⟩
    · rintro ⟨x, (⟨hxF, hxD⟩ | hxS), rfl⟩
      · have hx_src : x ∈ f.source := by
          rw [hf_src, ← Metric.closedBall_sdiff_sphere]
          exact ⟨hxD, fun hxs ↦ Set.disjoint_left.mp hf_sph ⟨x, hxs, rfl⟩ hy⟩
        rwa [f.left_inv hx_src]
      · exact False.elim (Set.disjoint_left.mp hf_sph ⟨x, hxS, rfl⟩ hy)
  rw [hpre]; exact hfK_closed.preimage continuous_subtype_val

/-- Explicit characteristic `PartialEquiv` for the Schubert cell $X^\circ_\lambda$ of real
dimension `m = 2 * lam.1.card` inside `Gr(k, ℂ^n)`. -/
noncomputable def schubertCellMap {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m) :
    PartialEquiv (Fin m → ℝ) (TauCeti.finiteGrassmannian ℂ k n) where
  toFun x := cellSpanPlane hkn lam (fun r ↦ embedCellVec hkn lam r (splitBallVec hkn lam hm x r))
  invFun V := by
    classical
    exact if hV : V ∈ schubertCell hkn lam then assembleBallVec hkn lam hm fun r ↦
      extractCellVec hkn lam r (recoverW hkn lam (stdOrthonormalFlagFrame hkn lam V) k r) else 0
  source := ball 0 1
  target := schubertCell hkn lam
  map_source' x hx := cellSpanPlane_mem_schubertCell hkn lam
    (fun r _ hj ↦ embedCellVec_apply_notMem hkn lam r _ hj)
    (fun r ↦ (norm_embedCellVec hkn lam r _).trans_lt
      ((norm_splitBallVec_lt_one_iff hkn lam hm x).mp (mem_ball_zero_iff.mp hx) r))
  map_target' V hV := by
    classical
    rw [dite_eq_left hV, mem_ball_zero_iff, norm_splitBallVec_lt_one_iff hkn lam hm,
      splitBallVec_assembleBallVec]
    obtain ⟨ho, _, hv, hp⟩ := stdOrthonormalFlagFrame_props hkn lam hV
    obtain ⟨_, hsupp, hnorm, _⟩ := recoverW_props hkn lam ho hv hp k le_rfl
    exact fun r ↦ by
      rw [← norm_embedCellVec hkn lam r, embedCellVec_extractCellVec hkn lam r (hsupp r)]
      exact hnorm r
  left_inv' x hx := by
    classical
    let w := fun r ↦ embedCellVec hkn lam r (splitBallVec hkn lam hm x r)
    have hball : ∀ r, ‖w r‖ < 1 := fun r ↦ (norm_embedCellVec hkn lam r _).trans_lt
      ((norm_splitBallVec_lt_one_iff hkn lam hm x).mp (mem_ball_zero_iff.mp hx) r)
    have hV : cellSpanPlane hkn lam w ∈ schubertCell hkn lam := cellSpanPlane_mem_schubertCell
      hkn lam (fun r _ hj ↦ embedCellVec_apply_notMem hkn lam r _ hj) hball
    rw [dite_eq_left hV]; obtain ⟨ho, _, hv, hp⟩ := stdOrthonormalFlagFrame_props hkn lam hV
    obtain ⟨_, hsupp, hnorm, _⟩ := recoverW_props hkn lam ho hv hp k le_rfl
    have hw_eq := cellSpanPlane_inj hkn lam hsupp
      (fun r _ hj ↦ embedCellVec_apply_notMem hkn lam r _ hj) hnorm hball
      (cellSpanPlane_recoverW hkn lam hV)
    have hv_eq : (fun r ↦ extractCellVec hkn lam r
        (recoverW hkn lam (stdOrthonormalFlagFrame hkn lam (cellSpanPlane hkn lam w)) k r)) =
        splitBallVec hkn lam hm x := funext fun r ↦ by rw [hw_eq, extractCellVec_embedCellVec]
    rw [hv_eq, assembleBallVec_splitBallVec]
  right_inv' V hV := by
    classical
    rw [dite_eq_left hV]; obtain ⟨ho, _, hv, hp⟩ := stdOrthonormalFlagFrame_props hkn lam hV
    obtain ⟨_, hsupp, _, _⟩ := recoverW_props hkn lam ho hv hp k le_rfl
    have heq : (fun r ↦ embedCellVec hkn lam r (splitBallVec hkn lam hm
        (assembleBallVec hkn lam hm fun r ↦ extractCellVec hkn lam r
          (recoverW hkn lam (stdOrthonormalFlagFrame hkn lam V) k r)) r)) =
        recoverW hkn lam (stdOrthonormalFlagFrame hkn lam V) k := funext fun r ↦ by
      rw [splitBallVec_assembleBallVec, embedCellVec_extractCellVec hkn lam r (hsupp r)]
    change cellSpanPlane hkn lam _ = V; rw [heq, cellSpanPlane_recoverW hkn lam hV]

private theorem norm_embed_splitBallVec_le_one {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m)
    {x : Fin m → ℝ} (hx : x ∈ closedBall (0 : Fin m → ℝ) 1) (s : Fin k) :
    ‖embedCellVec hkn lam s (splitBallVec hkn lam hm x s)‖ ≤ 1 :=
  (norm_embedCellVec hkn lam s _).trans_le
    ((norm_splitBallVec_le_one_iff hkn lam hm x).mp (mem_closedBall_zero_iff.mp hx) s)

private theorem evalCellPrefix_embed_eq {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m)
    {x : Fin m → ℝ} (hx : x ∈ closedBall (0 : Fin m → ℝ) 1) (r : Fin k) :
    (fun j ↦ evalCellPrefix hkn lam (fun s ↦ embedCellVec hkn lam s (splitBallVec hkn lam hm x s))
        k (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) j) =
      (fun j ↦ framePrefixMap hkn lam (fun s ↦ embedCellVec hkn lam s (splitBallVec hkn lam hm x s))
        k (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) j) := by
  funext j; exact congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z j)
    (framePrefixMap_eq_evalCellPrefix hkn lam (fun s ↦
      ⟨embedCellVec_apply_notMem hkn lam s _ (pivot_notMem_cellSupport hkn lam s s),
        norm_embed_splitBallVec_le_one hkn lam hm hx s⟩) k _).symm

private theorem continuousOn_schubertCellMap {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m) :
    ContinuousOn (schubertCellMap hkn lam hm) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : closedBall (0 : Fin m → ℝ) 1 → TauCeti.finiteFullRankFrame ℂ k n := fun x ↦
    ⟨fun r j ↦ evalCellPrefix hkn lam
        (fun s ↦ embedCellVec hkn lam s (splitBallVec hkn lam hm x.1 s)) k
        (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) j,
      by
        have hfun : (fun r j ↦ evalCellPrefix hkn lam
            (fun s ↦ embedCellVec hkn lam s (splitBallVec hkn lam hm x.1 s)) k
            (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) j) =
            (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)) ∘ fun r ↦ framePrefixMap hkn lam
              (fun s ↦ embedCellVec hkn lam s (splitBallVec hkn lam hm x.1 s)) k
              (EuclideanSpace.single (schubertPivot hkn lam r) (1 : ℂ)) := by
          funext r j; exact congrFun (evalCellPrefix_embed_eq hkn lam hm x.2 r) j
        rw [hfun]; exact (orthonormal_framePrefixMap_pivots hkn lam _).linearIndependent.map'
          (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap (LinearEquiv.ker _)⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_pi fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) j).comp ((continuous_evalCellPrefix hkn lam k).comp
      ((continuous_pi fun s ↦ (continuous_embedCellVec hkn lam s).comp
        ((continuous_splitBallVec hkn lam hm s).comp continuous_subtype_val)).prodMk
          continuous_const))) _
  have hrestrict : (closedBall (0 : Fin m → ℝ) 1).domRestrict (schubertCellMap hkn lam hm) =
      fun x ↦ TauCeti.finiteGrassmannian.frameSpan (f x) := by
    funext x; apply Subtype.ext
    change (cellSpanPlane hkn lam
      (fun s ↦ embedCellVec hkn lam s (splitBallVec hkn lam hm x.1 s))).1 = _
    simp only [cellSpanPlane, TauCeti.finiteGrassmannian.coe_frameSpan]
    congr 1; ext v; simp only [Set.mem_range]; refine exists_congr fun r ↦ ?_
    rw [← evalCellPrefix_embed_eq hkn lam hm x.2 r]
  rw [hrestrict]; exact TauCeti.finiteGrassmannian.continuous_frameSpan.comp hf_cont

private theorem schubertCellMap_closedBall_mem_rankLocus {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m)
    {x : Fin m → ℝ} (hx : x ∈ closedBall (0 : Fin m → ℝ) 1) :
    schubertCellMap hkn lam hm x ∈ schubertRankLocus hkn lam :=
  cellSpanPlane_mem_schubertRankLocus hkn lam (fun r _ hj ↦
    embedCellVec_apply_notMem hkn lam r _ hj) (norm_embed_splitBallVec_le_one hkn lam hm hx)

private theorem schubertCellMap_sphere_mapsTo {k n : ℕ} (hkn : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {m : ℕ} (hm : 2 * lam.1.card = m)
    {x : Fin m → ℝ} (hx : x ∈ sphere (0 : Fin m → ℝ) 1) :
    ∃ μ : YoungDiagram.BoxDiagram k (n - k), μ.1 < lam.1 ∧
      schubertCellMap hkn lam hm x ∈ schubertCell hkn μ := by
  obtain ⟨hle, r₀, hr₀⟩ := (mem_sphere_iff_splitBallVec hkn lam hm x).mp hx
  have hle' : ∀ r : Fin k, ‖embedCellVec hkn lam r (splitBallVec hkn lam hm x r)‖ ≤ 1 :=
    fun r ↦ (norm_embedCellVec hkn lam r _).trans_le (hle r)
  have hV_locus := schubertCellMap_closedBall_mem_rankLocus hkn lam hm (sphere_subset_closedBall hx)
  have hV_nmem : schubertCellMap hkn lam hm x ∉ schubertCell hkn lam :=
    cellSpanPlane_notMem_schubertCell_of_norm_eq_one hkn lam
      (fun r _ hj ↦ embedCellVec_apply_notMem hkn lam r _ hj) hle'
      ((norm_embedCellVec hkn lam r₀ _).trans hr₀)
  rw [schubertRankLocus_eq_biUnion_schubertCell] at hV_locus
  simp only [Set.mem_iUnion, exists_prop] at hV_locus; obtain ⟨μ, hμ_le, hVμ⟩ := hV_locus
  exact ⟨μ, lt_of_le_of_ne hμ_le fun h ↦ hV_nmem (Subtype.ext h ▸ hVμ), hVμ⟩

private theorem mem_schubertCell_image_closedBall {k n : ℕ} (hkn : k ≤ n)
    {lam : YoungDiagram.BoxDiagram k (n - k)} {V : TauCeti.finiteGrassmannian ℂ k n}
    (hV : V ∈ schubertCell hkn lam) : V ∈ schubertCellMap hkn lam rfl '' closedBall 0 1 := by
  have htarget : V ∈ (schubertCellMap hkn lam rfl).target := hV
  rw [← (schubertCellMap hkn lam rfl).image_source_eq_target] at htarget
  obtain ⟨y, hy, hy_eq⟩ := htarget; exact hy_eq ▸ ⟨y, ball_subset_closedBall hy, rfl⟩

/-- Indexing type of `m`-dimensional Schubert cells of `Gr(k, ℂ^n)`. -/
@[expose] def SchubertCellIdx (k n m : ℕ) : Type :=
  {lam : YoungDiagram.BoxDiagram k (n - k) // 2 * lam.1.card = m}

theorem schubertCellIdx_finite (k n m : ℕ) : Finite (SchubertCellIdx k n m) :=
  Subtype.finite

theorem isEmpty_schubertCellIdx_of_odd {k n m : ℕ} (hm : Odd m) :
    IsEmpty (SchubertCellIdx k n m) :=
  ⟨fun c ↦ Nat.not_even_iff_odd.mpr hm ⟨c.1.1.card, by linarith [c.2]⟩⟩

theorem isEmpty_schubertCellIdx_of_lt {k n m : ℕ} (hm : 2 * (k * (n - k)) < m) :
    IsEmpty (SchubertCellIdx k n m) := ⟨fun c ↦ by
  have hle : c.1.1.card ≤ k * (n - k) := by
    simpa using Finset.card_le_card
      (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.BoxDiagram.le_boxTop c.1))
  linarith [c.2]⟩

private noncomputable def schubertCellUnivFinset (k n d : ℕ) :
    Finset (SchubertCellIdx k n d) :=
  have : Finite (SchubertCellIdx k n d) := schubertCellIdx_finite k n d
  (Set.toFinite (Set.univ : Set (SchubertCellIdx k n d))).toFinset

private theorem mem_schubertCellUnivFinset {k n d : ℕ}
    (c : SchubertCellIdx k n d) : c ∈ schubertCellUnivFinset k n d := by
  have : Finite (SchubertCellIdx k n d) := schubertCellIdx_finite k n d
  exact (Set.toFinite (Set.univ : Set (SchubertCellIdx k n d))).mem_toFinset.mpr (Set.mem_univ c)

/-- Explicit finite CW complex structure on `TauCeti.finiteGrassmannian ℂ k n` for `k ≤ n`,
whose `m`-cells are indexed by `SchubertCellIdx k n m` with open cells `schubertCell hkn c.1`. -/
@[expose, instance_reducible]
noncomputable def grassmannianCWComplex {k n : ℕ} (hkn : k ≤ n) :
    Topology.CWComplex (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)) where
  cell := SchubertCellIdx k n
  map _ c := schubertCellMap hkn c.1 c.2
  source_eq _ _ := by rfl
  continuousOn _ c := by exact continuousOn_schubertCellMap hkn c.1 c.2
  continuousOn_symm _ c := by
    refine continuousOn_symm_of_compact_ball (schubertCellMap hkn c.1 c.2) rfl
      (continuousOn_schubertCellMap hkn c.1 c.2) ?_
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hmem
    obtain ⟨μ, hlt, hμ⟩ := schubertCellMap_sphere_mapsTo hkn c.1 c.2 hx
    exact Set.disjoint_left.mp (pairwiseDisjoint_schubertCell hkn
      (fun h ↦ lt_irrefl c.1.1 (by rw [h] at hlt; exact hlt))) hμ hmem
  pairwiseDisjoint' := by
    rintro ⟨m₁, c₁⟩ _ ⟨m₂, c₂⟩ _ hne
    have hlam_ne : c₁.1 ≠ c₂.1 := fun h ↦ hne (by
      have hm_eq : m₁ = m₂ := by rw [← c₁.2, ← c₂.2, h]
      subst hm_eq; exact congrArg (Sigma.mk m₁) (Subtype.ext h))
    change Disjoint ((schubertCellMap hkn c₁.1 c₁.2) '' (schubertCellMap hkn c₁.1 c₁.2).source)
      ((schubertCellMap hkn c₂.1 c₂.2) '' (schubertCellMap hkn c₂.1 c₂.2).source)
    rw [(schubertCellMap hkn c₁.1 c₁.2).image_source_eq_target,
      (schubertCellMap hkn c₂.1 c₂.2).image_source_eq_target]
    exact pairwiseDisjoint_schubertCell hkn hlam_ne
  mapsTo' m c := by
    refine ⟨fun d ↦ schubertCellUnivFinset k n d, fun x hx ↦ ?_⟩
    obtain ⟨μ, hlt, hμ⟩ := schubertCellMap_sphere_mapsTo hkn c.1 c.2 hx
    have hcard : μ.1.card < c.1.1.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hlt.le, fun h ↦ hlt.ne (YoungDiagram.ext h)⟩)
    have hm_lt : 2 * μ.1.card < m := by rw [← c.2]; omega
    exact Set.mem_iUnion₂.mpr ⟨2 * μ.1.card, hm_lt, Set.mem_iUnion₂.mpr
      ⟨⟨μ, rfl⟩, mem_schubertCellUnivFinset ⟨μ, rfl⟩,
        mem_schubertCell_image_closedBall hkn hμ⟩⟩
  closed' A _ h := by
    let N := 2 * (k * (n - k)) + 1
    have heq : A = ⋃ m : {m : ℕ // m < N}, ⋃ c : SchubertCellIdx k n m.1,
        A ∩ schubertCellMap hkn c.1 c.2 '' closedBall 0 1 := by
      ext V; simp only [Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists]
      refine ⟨fun hV ↦ ?_, fun ⟨_, _, _, hV, _⟩ ↦ hV⟩
      obtain ⟨lam, hlam, _⟩ := exists_unique_mem_schubertCell hkn V
      have hcard : lam.1.card ≤ k * (n - k) := by
        simpa using Finset.card_le_card
          (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.BoxDiagram.le_boxTop lam))
      exact ⟨2 * lam.1.card, by omega, ⟨lam, rfl⟩, hV,
        mem_schubertCell_image_closedBall hkn hlam⟩
    rw [heq]; refine isClosed_iUnion_of_finite fun m ↦ ?_
    have : Finite (SchubertCellIdx k n m.1) := schubertCellIdx_finite k n m.1
    exact isClosed_iUnion_of_finite fun c ↦ h m.1 c
  union' := by
    refine Set.eq_univ_of_forall fun V ↦ ?_
    obtain ⟨lam, hlam, _⟩ := exists_unique_mem_schubertCell hkn V
    exact Set.mem_iUnion₂.mpr ⟨2 * lam.1.card, ⟨lam, rfl⟩,
      mem_schubertCell_image_closedBall hkn hlam⟩

theorem finite_grassmannianCWComplex {k n : ℕ} (hkn : k ≤ n) : let _ := grassmannianCWComplex hkn
    Topology.CWComplex.Finite (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)) :=
  let _ := grassmannianCWComplex hkn
  { eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨2 * (k * (n - k)) + 1,
      fun _ hm ↦ isEmpty_schubertCellIdx_of_lt (by omega)⟩
    finite_cell := fun m ↦ schubertCellIdx_finite k n m }

theorem cell_grassmannianCWComplex_eq {k n : ℕ} (hkn : k ≤ n) (m : ℕ) :
    let _ := grassmannianCWComplex hkn
    Topology.CWComplex.cell (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)) m =
      SchubertCellIdx k n m := rfl

theorem openCell_grassmannianCWComplex {k n : ℕ} (hkn : k ≤ n) {m : ℕ}
    (c : SchubertCellIdx k n m) : let _ := grassmannianCWComplex hkn
    Topology.RelCWComplex.openCell (C := (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)))
      m c = schubertCell hkn c.1 := by
  dsimp only
  change (schubertCellMap hkn c.1 c.2) '' (schubertCellMap hkn c.1 c.2).source =
    schubertCell hkn c.1; rw [(schubertCellMap hkn c.1 c.2).image_source_eq_target]; rfl

theorem closedCell_grassmannianCWComplex_subset {k n : ℕ} (hkn : k ≤ n) {m : ℕ}
    (c : SchubertCellIdx k n m) : let _ := grassmannianCWComplex hkn
    Topology.RelCWComplex.closedCell (C := (Set.univ : Set (TauCeti.finiteGrassmannian ℂ k n)))
      m c ⊆ schubertRankLocus hkn c.1 := by
  dsimp only; rintro _ ⟨x, hx, rfl⟩
  exact schubertCellMap_closedBall_mem_rankLocus hkn c.1 c.2 hx

end Papers.arxiv_2107_09149
