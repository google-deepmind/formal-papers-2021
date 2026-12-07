module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867 (v4), https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03867.Symmetries
public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf

/-!
# Square-Grid Ferrers Boards, Rook Fillings, and Dominant-Cell Fiber Bijections

Square-grid Ferrers board shapes `λ = (λ_1, ..., λ_k)`, rook fillings `S_λ`, the staircase
nonemptiness criterion, subdiagram matching for positional marked patterns on Ferrers boards, the
topmost-row peeling bijection, factored generating polynomial formulas for `pmp_{1\underline{2}}`
and `pmp_{\underline{2}1}`, and the Babson–West multi-dominant-cell Ferrers board decomposition with
explicit fiber bijections `S_n^Q ≃ S_{λ(Q)}` (`arXiv:2102.03867v4`).

## Main declarations

- **Ferrers shapes and fillings (`FerrersShape`, `FerrersFilling`)**: `FerrersShape`,
  `FerrersShape.Mem`, `FerrersShape.isFerrersBoard_mem`, `FerrersShape.ofList`,
  `FerrersShape.eraseTop`, `FerrersFilling`, `FerrersFilling.nonempty_iff`.
- **Board subdiagram matching**: `FerrersFilling.hasBoardPmpMatch`,
  `FerrersFilling.hasBoardMatch12At2`, `FerrersFilling.boardPmpCount12At2`,
  `FerrersFilling.hasBoardMatch21At1`, `FerrersFilling.boardPmpCount21At1`,
  `FerrersFilling.hasBoardPmpMatch_pmp12At2_iff`, `FerrersFilling.hasBoardPmpMatch_pmp21At1_iff`,
  `FerrersFilling.exampleFilling4421_matches`.
- **Peeling recursion and generating polynomials**: `FerrersFilling.peelTopEquiv`,
  `FerrersFilling.sum_boardPmpCount12At2_eq_prod`,
  `FerrersFilling.sum_boardPmpCount21At1_eq_prod`,
  `FerrersFilling.sum_boardPmpCount12At2_eq_sum_boardPmpCount21At1`.
- **Dominant cells and fiber bijection**: `isMultiDominantCell`,
  `isDominantCell`, `isFerrersBoard_isMultiDominantCell`,
  `nonDominantCrosses`, `exists_nonDominantCrosses_witness`,
  `isMultiDominantCell_eq_of_nonDominantCrosses_eq`, `activeCols`,
  `activeRows`, `boardShapeOfFiber`,
  `le_rowLen_boardShapeOfFiber`, `fiberEquivFerrersFilling`.

## Source correspondence

Corresponds to Section 5 (`\label{lenn}`, Definition 26, `ND(π)`, `S_n^Q`, `λ(Q)`, Definition 27,
subdiagram matching on `S_λ`, Lemma 28 `\label{bite}` bijection, and Lemma 29 `\label{equivla1221}`)
and Section 6 (multi-pattern dominant cells) of `arXiv:2102.03867v4`
(`pmp.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Square-Grid Ferrers Shapes, Fillings, and Subdiagram Matching -/

/-- A Ferrers board shape `λ = (λ_1, ..., λ_k)` inside a `k × k` grid, indexed from bottom to top
by `r : Fin k` with weakly decreasing row lengths `rowLen r ≤ k`. -/
@[ext]
structure FerrersShape (k : ℕ) where
  /-- Length of 0-indexed row `r : Fin k` (counted from bottom to top). -/
  rowLen : Fin k → ℕ
  /-- Row lengths decrease weakly from bottom to top. -/
  rowLen_antitone : Antitone rowLen
  /-- Every row fits inside the `k`-column grid. -/
  rowLen_le : ∀ r : Fin k, rowLen r ≤ k

namespace FerrersShape

section Basic

/-- Computable decidable equality on `FerrersShape k`. -/
instance instDecidableEq (k : ℕ) : DecidableEq (FerrersShape k) :=
  fun μ₁ μ₂ ↦ decidable_of_iff (μ₁.rowLen = μ₂.rowLen) FerrersShape.ext_iff.symm

/-- Cell `(col, row)` belongs to the Ferrers board `μ` when `col.val < μ.rowLen row`. -/
def Mem {k : ℕ} (μ : FerrersShape k) (col row : Fin k) : Prop :=
  col.val < μ.rowLen row

theorem mem_def {k : ℕ} (μ : FerrersShape k) (col row : Fin k) :
    μ.Mem col row ↔ col.val < μ.rowLen row := Iff.rfl

@[simp, grind =] theorem mem_iff {k : ℕ} (μ : FerrersShape k) (col row : Fin k) :
    μ.Mem col row ↔ col.val < μ.rowLen row := Iff.rfl

/-- Computable decidability of `FerrersShape.Mem`. -/
instance instDecidableMem {k : ℕ} (μ : FerrersShape k) (col row : Fin k) :
    Decidable (μ.Mem col row) :=
  inferInstanceAs (Decidable (col.val < μ.rowLen row))

/-- Membership in a `FerrersShape` is downward closed in both columns and rows. -/
theorem isFerrersBoard_mem {k : ℕ} (μ : FerrersShape k) : IsFerrersBoard μ.Mem := by
  rw [isFerrersBoard_def]
  intro c₁ c₂ r₁ r₂ hc hr hmem
  rw [mem_iff] at hmem ⊢
  exact lt_of_le_of_lt (Fin.le_def.mp hc) (lt_of_lt_of_le hmem (μ.rowLen_antitone hr))

/-- Construct a `FerrersShape` from a weakly decreasing list of row lengths bounded by `l.length`.
-/
def ofList (l : List ℕ) (hanti : l.Pairwise (· ≥ ·)) (hle : ∀ x ∈ l, x ≤ l.length) :
    FerrersShape l.length where
  rowLen r := l[r.val]
  rowLen_antitone r₁ r₂ hr := by
    rcases eq_or_lt_of_le (Fin.le_def.mp hr) with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hanti r₁.val r₂.val r₁.isLt r₂.isLt hlt
  rowLen_le r := hle l[r.val] (List.getElem_mem r.isLt)

@[simp, grind =] theorem rowLen_ofList (l : List ℕ) (hanti : l.Pairwise (· ≥ ·))
    (hle : ∀ x ∈ l, x ≤ l.length) (r : Fin l.length) :
    (ofList l hanti hle).rowLen r = l[r.val] := rfl

/-- The `(k - 1) × (k - 1)` Ferrers board `λ̄ = (λ_1 - 1, ..., λ_{k-1} - 1)` obtained by removing
the topmost row and leftmost column of `μ : FerrersShape (k + 1)`. -/
def eraseTop {k : ℕ} (μ : FerrersShape (k + 1)) : FerrersShape k where
  rowLen r := μ.rowLen r.castSucc - 1
  rowLen_antitone r₁ r₂ hr :=
    Nat.sub_le_sub_right (μ.rowLen_antitone (Fin.castSucc_le_castSucc_iff.mpr hr)) 1
  rowLen_le r := by
    have h := μ.rowLen_le r.castSucc
    omega

theorem rowLen_eraseTop_def {k : ℕ} (μ : FerrersShape (k + 1)) (r : Fin k) :
    μ.eraseTop.rowLen r = μ.rowLen r.castSucc - 1 := rfl

@[simp, grind =] theorem rowLen_eraseTop {k : ℕ} (μ : FerrersShape (k + 1)) (r : Fin k) :
    μ.eraseTop.rowLen r = μ.rowLen r.castSucc - 1 := rfl

end Basic

end FerrersShape

/-- A rook filling `π ∈ S_λ` of `μ : FerrersShape k`: a permutation `perm : Equiv.Perm (Fin k)`
such that every cross `(c, perm c)` lies inside `μ`. -/
@[ext]
structure FerrersFilling {k : ℕ} (μ : FerrersShape k) where
  /-- Underlying permutation placing one cross in every column and row. -/
  perm : Equiv.Perm (Fin k)
  /-- Every placed cross `(c, perm c)` lies inside the Ferrers board `μ`. -/
  lt_rowLen : ∀ c : Fin k, c.val < μ.rowLen (perm c)

namespace FerrersFilling

section Basic

/-- Computable decidable equality on `FerrersFilling μ`. -/
instance instDecidableEq {k : ℕ} (μ : FerrersShape k) : DecidableEq (FerrersFilling μ) :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.perm = π₂.perm) FerrersFilling.ext_iff.symm

/-- Canonical equivalence between `FerrersFilling μ` and the subtype of valid permutations. -/
def permSubtypeEquiv {k : ℕ} (μ : FerrersShape k) :
    FerrersFilling μ ≃ {p : Equiv.Perm (Fin k) // ∀ c : Fin k, c.val < μ.rowLen (p c)} where
  toFun π := ⟨π.perm, π.lt_rowLen⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `FerrersFilling μ`. -/
instance instFintype {k : ℕ} (μ : FerrersShape k) : Fintype (FerrersFilling μ) :=
  Fintype.ofEquiv {p : Equiv.Perm (Fin k) // ∀ c : Fin k, c.val < μ.rowLen (p c)}
    (permSubtypeEquiv μ).symm

/-- Every cross `(c, π.perm c)` of `π : FerrersFilling μ` lies in `μ`. -/
theorem mem_apply {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) (c : Fin k) :
    μ.Mem c (π.perm c) :=
  π.lt_rowLen c

/-- A Ferrers board `μ : FerrersShape k` admits at least one rook filling if and only if
`k - r.val ≤ μ.rowLen r` for every row `r : Fin k`. -/
theorem nonempty_iff {k : ℕ} (μ : FerrersShape k) :
    Nonempty (FerrersFilling μ) ↔ ∀ r : Fin k, k - r.val ≤ μ.rowLen r := by
  constructor
  · rintro ⟨π⟩ r
    let R : Finset (Fin k) := Finset.univ.filter (fun s : Fin k ↦ r ≤ s)
    have hR_card : R.card = k - r.val := by
      have hbij : R = (Finset.Ico r.val k).attach.map
          ⟨fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩,
           fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext s
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun hrs ↦ ⟨s.val, ⟨Fin.le_def.mp hrs, s.isLt⟩, rfl⟩,
          fun ⟨v, ⟨hrv, _⟩, hsv⟩ ↦ hsv ▸ Fin.le_def.mpr hrv⟩
      rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]
    let C : Finset ℕ := (R.image π.perm.symm).image Fin.val
    have hC_card : C.card = k - r.val := by
      rw [Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_image_of_injective _ π.perm.symm.injective, hR_card]
    have hC_sub : C ⊆ Finset.range (μ.rowLen r) := by
      intro x hx
      simp only [C, R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨c, ⟨s, hrs, rfl⟩, rfl⟩
      rw [Finset.mem_range]
      have hc : (π.perm.symm s).val < μ.rowLen s := by
        simpa using π.lt_rowLen (π.perm.symm s)
      exact lt_of_lt_of_le hc (μ.rowLen_antitone hrs)
    simpa [hC_card] using Finset.card_le_card hC_sub
  · intro hμ
    refine ⟨⟨Fin.revPerm, fun c ↦ ?_⟩⟩
    have hr := hμ c.rev
    simp only [Fin.revPerm_apply, Fin.val_rev] at hr ⊢
    omega

end Basic

section SubdiagramMatching

/-- General subdiagram matching for `p : MarkedPattern` on `π : FerrersFilling μ` at column `t`:
the entire `p.size × p.size` subdiagram (including empty cells) must lie inside `μ`. -/
def hasBoardPmpMatch {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) (p : MarkedPattern)
    (t : Fin k) : Prop :=
  ∃ (e r : Fin p.pattern.size ↪o Fin k),
    (∀ col row : Fin p.pattern.size, μ.Mem (e col) (r row)) ∧
    (∀ col row : Fin p.pattern.size,
      markedDiagramCell π.perm t (e col) (r row) = p.diagramCell col row)

theorem hasBoardPmpMatch_def {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ)
    (p : MarkedPattern) (t : Fin k) :
    π.hasBoardPmpMatch p t ↔
      ∃ (e r : Fin p.pattern.size ↪o Fin k),
        (∀ col row : Fin p.pattern.size, μ.Mem (e col) (r row)) ∧
        (∀ col row : Fin p.pattern.size,
          markedDiagramCell π.perm t (e col) (r row) = p.diagramCell col row) := Iff.rfl

/-- `π : FerrersFilling μ` has a `1\underline{2}`-match at column `t` when there exists `c < t`
with `π.perm c < π.perm t`. -/
def hasBoardMatch12At2 {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) (t : Fin k) : Prop :=
  ∃ c < t, π.perm c < π.perm t

theorem hasBoardMatch12At2_def {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) (t : Fin k) :
    π.hasBoardMatch12At2 t ↔ ∃ c < t, π.perm c < π.perm t := Iff.rfl

@[simp, grind =] theorem hasBoardMatch12At2_iff {k : ℕ} {μ : FerrersShape k}
    (π : FerrersFilling μ) (t : Fin k) :
    π.hasBoardMatch12At2 t ↔ ∃ c < t, π.perm c < π.perm t := Iff.rfl

/-- Computable decidability of `FerrersFilling.hasBoardMatch12At2`. -/
instance instDecidableHasBoardMatch12At2 {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ)
    (t : Fin k) : Decidable (π.hasBoardMatch12At2 t) :=
  inferInstanceAs (Decidable (∃ c < t, π.perm c < π.perm t))

/-- Number `pmp_{1\underline{2}}(π)` of columns `t` at which `π` has a `1\underline{2}`-match. -/
def boardPmpCount12At2 {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) : ℕ :=
  (Finset.univ.filter π.hasBoardMatch12At2).card

theorem boardPmpCount12At2_def {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) :
    π.boardPmpCount12At2 = (Finset.univ.filter π.hasBoardMatch12At2).card := rfl

/-- `π : FerrersFilling μ` has a `\underline{2}1`-match at column `t` when there exists `c > t`
with `π.perm c < π.perm t` such that the top-right cell `(c, π.perm t)` lies in `μ`. -/
def hasBoardMatch21At1 {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) (t : Fin k) : Prop :=
  ∃ c > t, π.perm c < π.perm t ∧ c.val < μ.rowLen (π.perm t)

theorem hasBoardMatch21At1_def {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) (t : Fin k) :
    π.hasBoardMatch21At1 t ↔ ∃ c > t, π.perm c < π.perm t ∧ c.val < μ.rowLen (π.perm t) := Iff.rfl

@[simp, grind =] theorem hasBoardMatch21At1_iff {k : ℕ} {μ : FerrersShape k}
    (π : FerrersFilling μ) (t : Fin k) :
    π.hasBoardMatch21At1 t ↔ ∃ c > t, π.perm c < π.perm t ∧ c.val < μ.rowLen (π.perm t) := Iff.rfl

/-- Computable decidability of `FerrersFilling.hasBoardMatch21At1`. -/
instance instDecidableHasBoardMatch21At1 {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ)
    (t : Fin k) : Decidable (π.hasBoardMatch21At1 t) :=
  inferInstanceAs (Decidable (∃ c > t, π.perm c < π.perm t ∧ c.val < μ.rowLen (π.perm t)))

/-- Number `pmp_{\underline{2}1}(π)` of columns `t` at which `π` has a `\underline{2}1`-match. -/
def boardPmpCount21At1 {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) : ℕ :=
  (Finset.univ.filter π.hasBoardMatch21At1).card

theorem boardPmpCount21At1_def {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ) :
    π.boardPmpCount21At1 = (Finset.univ.filter π.hasBoardMatch21At1).card := rfl

private def pairOrderEmb {m : ℕ} (hm : m = 2) {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) : Fin m ↪o α :=
  (Fin.castOrderIso hm).toOrderEmbedding.trans
    (OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then a else b)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all))

/-- Subdiagram matching of `1\underline{2}` on `π : FerrersFilling μ` agrees with
`hasBoardMatch12At2`. -/
theorem hasBoardPmpMatch_pmp12At2_iff {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ)
    (t : Fin k) :
    π.hasBoardPmpMatch MarkedPattern.pmp12At2 t ↔ π.hasBoardMatch12At2 t := by
  rw [hasBoardPmpMatch_def, hasBoardMatch12At2_def]
  constructor
  · rintro ⟨e, r, _, hcell⟩
    have hd1 : MarkedPattern.pmp12At2.diagramCell ⟨1, by decide⟩ ⟨1, by decide⟩ =
        MarkedCell.circle := by decide
    have hc1 := hcell ⟨1, by decide⟩ ⟨1, by decide⟩
    rw [hd1, markedDiagramCell_circle_iff] at hc1
    have hd0 : MarkedPattern.pmp12At2.diagramCell ⟨0, by decide⟩ ⟨0, by decide⟩ =
        MarkedCell.cross := by decide
    have hc0 := hcell ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [hd0, markedDiagramCell_cross_iff] at hc0
    refine ⟨e ⟨0, by decide⟩, ?_, ?_⟩
    · rw [← hc1.2]; exact e.strictMono (by decide)
    · rw [← hc1.2, hc0.1, hc1.1]; exact r.strictMono (by decide)
  · rintro ⟨c, hct, hval⟩
    let e := pairOrderEmb MarkedPattern.size_pmp12At2 hct
    let r := pairOrderEmb MarkedPattern.size_pmp12At2 hval
    refine ⟨e, r, fun col row ↦ ?_, fun col row ↦ ?_⟩
    · have h1 : e col ≤ t := by
        rcases col with ⟨_ | _ | n, hcol⟩
        · exact hct.le
        · exact le_rfl
        · exfalso; change n + 2 < 2 at hcol; omega
      have h2 : r row ≤ π.perm t := by
        rcases row with ⟨_ | _ | n, hrow⟩
        · exact hval.le
        · exact le_rfl
        · exfalso; change n + 2 < 2 at hrow; omega
      exact μ.isFerrersBoard_mem h1 h2 (π.mem_apply t)
    · rcases col with ⟨_ | _ | ncol, hcol⟩
      · rcases row with ⟨_ | _ | nrow, hrow⟩
        · have hd : MarkedPattern.pmp12At2.diagramCell ⟨0, hcol⟩ ⟨0, hrow⟩ =
              MarkedCell.cross := rfl
          rw [hd, markedDiagramCell_cross_iff]
          exact ⟨rfl, hct.ne⟩
        · have hd : MarkedPattern.pmp12At2.diagramCell ⟨0, hcol⟩ ⟨1, hrow⟩ =
              MarkedCell.empty := rfl
          rw [hd, markedDiagramCell_empty_iff]
          exact hval.ne
        · exfalso; change nrow + 2 < 2 at hrow; omega
      · rcases row with ⟨_ | _ | nrow, hrow⟩
        · have hd : MarkedPattern.pmp12At2.diagramCell ⟨1, hcol⟩ ⟨0, hrow⟩ =
              MarkedCell.empty := rfl
          rw [hd, markedDiagramCell_empty_iff]
          exact hval.ne'
        · have hd : MarkedPattern.pmp12At2.diagramCell ⟨1, hcol⟩ ⟨1, hrow⟩ =
              MarkedCell.circle := rfl
          rw [hd, markedDiagramCell_circle_iff]
          exact ⟨rfl, rfl⟩
        · exfalso; change nrow + 2 < 2 at hrow; omega
      · exfalso; change ncol + 2 < 2 at hcol; omega

/-- Subdiagram matching of `\underline{2}1` on `π : FerrersFilling μ` agrees with
`hasBoardMatch21At1`. -/
theorem hasBoardPmpMatch_pmp21At1_iff {k : ℕ} {μ : FerrersShape k} (π : FerrersFilling μ)
    (t : Fin k) :
    π.hasBoardPmpMatch MarkedPattern.pmp21At1 t ↔ π.hasBoardMatch21At1 t := by
  rw [hasBoardPmpMatch_def, hasBoardMatch21At1_def]
  constructor
  · rintro ⟨e, r, hmem, hcell⟩
    have hd0 : MarkedPattern.pmp21At1.diagramCell ⟨0, by decide⟩ ⟨1, by decide⟩ =
        MarkedCell.circle := rfl
    have hc0 := hcell ⟨0, by decide⟩ ⟨1, by decide⟩
    rw [hd0, markedDiagramCell_circle_iff] at hc0
    have hd1 : MarkedPattern.pmp21At1.diagramCell ⟨1, by decide⟩ ⟨0, by decide⟩ =
        MarkedCell.cross := rfl
    have hc1 := hcell ⟨1, by decide⟩ ⟨0, by decide⟩
    rw [hd1, markedDiagramCell_cross_iff] at hc1
    refine ⟨e ⟨1, by decide⟩, ?_, ?_, ?_⟩
    · rw [← hc0.2]; exact e.strictMono (by decide)
    · rw [← hc0.2, hc1.1, hc0.1]; exact r.strictMono (by decide)
    · have hm := hmem ⟨1, by decide⟩ ⟨1, by decide⟩
      rwa [FerrersShape.mem_iff, ← hc0.1, hc0.2] at hm
  · rintro ⟨c, htc, hval, htop⟩
    let e := pairOrderEmb MarkedPattern.size_pmp21At1 htc
    let r := pairOrderEmb MarkedPattern.size_pmp21At1 hval
    refine ⟨e, r, fun col row ↦ ?_, fun col row ↦ ?_⟩
    · have h1 : e col ≤ c := by
        rcases col with ⟨_ | _ | n, hcol⟩
        · exact htc.le
        · exact le_rfl
        · exfalso; change n + 2 < 2 at hcol; omega
      have h2 : r row ≤ π.perm t := by
        rcases row with ⟨_ | _ | n, hrow⟩
        · exact hval.le
        · exact le_rfl
        · exfalso; change n + 2 < 2 at hrow; omega
      exact μ.isFerrersBoard_mem h1 h2 htop
    · rcases col with ⟨_ | _ | ncol, hcol⟩
      · rcases row with ⟨_ | _ | nrow, hrow⟩
        · have hd : MarkedPattern.pmp21At1.diagramCell ⟨0, hcol⟩ ⟨0, hrow⟩ =
              MarkedCell.empty := rfl
          rw [hd, markedDiagramCell_empty_iff]
          exact hval.ne'
        · have hd : MarkedPattern.pmp21At1.diagramCell ⟨0, hcol⟩ ⟨1, hrow⟩ =
              MarkedCell.circle := rfl
          rw [hd, markedDiagramCell_circle_iff]
          exact ⟨rfl, rfl⟩
        · exfalso; change nrow + 2 < 2 at hrow; omega
      · rcases row with ⟨_ | _ | nrow, hrow⟩
        · have hd : MarkedPattern.pmp21At1.diagramCell ⟨1, hcol⟩ ⟨0, hrow⟩ =
              MarkedCell.cross := rfl
          rw [hd, markedDiagramCell_cross_iff]
          exact ⟨rfl, htc.ne'⟩
        · have hd : MarkedPattern.pmp21At1.diagramCell ⟨1, hcol⟩ ⟨1, hrow⟩ =
              MarkedCell.empty := rfl
          rw [hd, markedDiagramCell_empty_iff]
          exact hval.ne
        · exfalso; change nrow + 2 < 2 at hrow; omega
      · exfalso; change ncol + 2 < 2 at hcol; omega

/-- The `4 × 4` Ferrers shape `λ = (4, 4, 2, 1)` (ordered from bottom to top). -/
def exampleShape4421 : FerrersShape 4 :=
  FerrersShape.ofList [4, 4, 2, 1] (by decide) (by decide)

/-- The rook filling `[4, 3, 1, 2]` (`0 ↦ 3, 1 ↦ 2, 2 ↦ 0, 3 ↦ 1`) of `λ = (4, 4, 2, 1)`. -/
def exampleFilling4421 : FerrersFilling exampleShape4421 where
  perm := (PatternPerm.ofList [4, 3, 1, 2] (by decide) (by decide) (by decide)).perm
  lt_rowLen c := by fin_cases c <;> decide

/-- In `λ = (4, 4, 2, 1)`, the filling `[4, 3, 1, 2]` contains a `12` subdiagram (giving one
`1\underline{2}`-match at column `3` and one `\underline{1}2`-match at column `2`), while avoiding
all `21` subdiagrams inside `λ` (`boardPmpCount21At1 = 0`). -/
theorem exampleFilling4421_matches :
    exampleFilling4421.boardPmpCount12At2 = 1 ∧
      exampleFilling4421.boardPmpCount21At1 = 0 ∧
      exampleFilling4421.hasBoardPmpMatch MarkedPattern.pmp12At1 ⟨2, by decide⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  let e := pairOrderEmb MarkedPattern.size_pmp12At1 (a := (2 : Fin 4)) (b := (3 : Fin 4))
    (by decide)
  let r := pairOrderEmb MarkedPattern.size_pmp12At1 (a := (0 : Fin 4)) (b := (1 : Fin 4))
    (by decide)
  refine ⟨e, r, fun col row ↦ ?_, fun col row ↦ ?_⟩
  · rcases col with ⟨_ | _ | ncol, hcol⟩
    · rcases row with ⟨_ | _ | nrow, hrow⟩
      · exact (by decide : exampleShape4421.Mem (e ⟨0, by decide⟩) (r ⟨0, by decide⟩))
      · exact (by decide : exampleShape4421.Mem (e ⟨0, by decide⟩) (r ⟨1, by decide⟩))
      · exfalso; change nrow + 2 < 2 at hrow; omega
    · rcases row with ⟨_ | _ | nrow, hrow⟩
      · exact (by decide : exampleShape4421.Mem (e ⟨1, by decide⟩) (r ⟨0, by decide⟩))
      · exact (by decide : exampleShape4421.Mem (e ⟨1, by decide⟩) (r ⟨1, by decide⟩))
      · exfalso; change nrow + 2 < 2 at hrow; omega
    · exfalso; change ncol + 2 < 2 at hcol; omega
  · rcases col with ⟨_ | _ | ncol, hcol⟩
    · rcases row with ⟨_ | _ | nrow, hrow⟩
      · exact (by decide :
          markedDiagramCell exampleFilling4421.perm ⟨2, by decide⟩
            (e ⟨0, by decide⟩) (r ⟨0, by decide⟩) =
            MarkedPattern.pmp12At1.diagramCell ⟨0, by decide⟩ ⟨0, by decide⟩)
      · exact (by decide :
          markedDiagramCell exampleFilling4421.perm ⟨2, by decide⟩
            (e ⟨0, by decide⟩) (r ⟨1, by decide⟩) =
            MarkedPattern.pmp12At1.diagramCell ⟨0, by decide⟩ ⟨1, by decide⟩)
      · exfalso; change nrow + 2 < 2 at hrow; omega
    · rcases row with ⟨_ | _ | nrow, hrow⟩
      · exact (by decide :
          markedDiagramCell exampleFilling4421.perm ⟨2, by decide⟩
            (e ⟨1, by decide⟩) (r ⟨0, by decide⟩) =
            MarkedPattern.pmp12At1.diagramCell ⟨1, by decide⟩ ⟨0, by decide⟩)
      · exact (by decide :
          markedDiagramCell exampleFilling4421.perm ⟨2, by decide⟩
            (e ⟨1, by decide⟩) (r ⟨1, by decide⟩) =
            MarkedPattern.pmp12At1.diagramCell ⟨1, by decide⟩ ⟨1, by decide⟩)
      · exfalso; change nrow + 2 < 2 at hrow; omega
    · exfalso; change ncol + 2 < 2 at hcol; omega

end SubdiagramMatching

/-! ### 2. Topmost-Row Peeling Bijection and Generating Polynomials on `FerrersFilling` -/

section PeelingAndGenPoly

/-- Preimage of `x ≠ c₀` in `Fin k` under `c₀.succAbove`. -/
def predAboveCol {k : ℕ} (c₀ x : Fin (k + 1)) (hne : x ≠ c₀) : Fin k :=
  ⟨if x.val < c₀.val then x.val else x.val - 1, by
    have hx := x.isLt; have hc := c₀.isLt
    have hxv : x.val ≠ c₀.val := fun h ↦ hne (Fin.ext h)
    split_ifs <;> omega⟩

private lemma succAbove_predAboveCol {k : ℕ} (c₀ x : Fin (k + 1)) (hne : x ≠ c₀) :
    c₀.succAbove (predAboveCol c₀ x hne) = x := by
  have hxv : x.val ≠ c₀.val := fun h ↦ hne (Fin.ext h)
  ext
  simp only [Fin.succAbove, predAboveCol, Fin.lt_def, Fin.val_castSucc]
  by_cases hlt : x.val < c₀.val
  · simp [hlt]
  · have hgt : c₀.val < x.val := by omega
    have hnlt : ¬ (x.val - 1 < c₀.val) := by omega
    simp [hlt, hnlt]
    omega

private lemma predAboveCol_succAbove {k : ℕ} (c₀ : Fin (k + 1)) (c' : Fin k) :
    predAboveCol c₀ (c₀.succAbove c') (Fin.succAbove_ne c₀ c') = c' :=
  (Fin.succAbove_right_injective (p := c₀)) (succAbove_predAboveCol c₀ _ _)

/-- Deleting the cross `(c₀, k)` in the topmost row of `π : FerrersFilling μ` yields a filling of
`μ.eraseTop`. -/
def peelTopFilling {k : ℕ} {μ : FerrersShape (k + 1)} (π : FerrersFilling μ) :
    FerrersFilling μ.eraseTop :=
  let c₀ : Fin (k + 1) := π.perm.symm (Fin.last k)
  have hc₀_lt : c₀.val < μ.rowLen (Fin.last k) := by
    simpa [c₀] using π.lt_rowLen c₀
  have hne_last : ∀ c' : Fin k, π.perm (c₀.succAbove c') ≠ Fin.last k := fun c' h ↦
    Fin.succAbove_ne c₀ c' ((π.perm.symm_apply_eq.mpr h.symm).symm)
  let toF : Fin k → Fin k := fun c' ↦
    ⟨(π.perm (c₀.succAbove c')).val,
      lt_of_le_of_ne (Nat.le_of_lt_succ (π.perm (c₀.succAbove c')).isLt)
        (fun h ↦ hne_last c' (Fin.ext h))⟩
  have hne_c₀ : ∀ r' : Fin k, π.perm.symm r'.castSucc ≠ c₀ := fun r' h ↦
    (Fin.castSucc_ne_last r') (π.perm.injective (by simpa [c₀] using congrArg π.perm h))
  let invF : Fin k → Fin k := fun r' ↦ predAboveCol c₀ (π.perm.symm r'.castSucc) (hne_c₀ r')
  { perm :=
      { toFun := toF
        invFun := invF
        left_inv := fun c' ↦ by
          have hcs : (toF c').castSucc = π.perm (c₀.succAbove c') := Fin.ext rfl
          dsimp only [invF]
          have h1 : π.perm.symm (toF c').castSucc = c₀.succAbove c' := by
            rw [hcs, Equiv.symm_apply_apply]
          have hsub :
              (⟨π.perm.symm (toF c').castSucc, hne_c₀ (toF c')⟩ : {x // x ≠ c₀}) =
                ⟨c₀.succAbove c', Fin.succAbove_ne c₀ c'⟩ :=
            Subtype.ext h1
          exact (congrArg (fun z : {x // x ≠ c₀} ↦ predAboveCol c₀ z.1 z.2) hsub).trans
            (predAboveCol_succAbove c₀ c')
        right_inv := fun r' ↦ by
          ext
          change (π.perm (c₀.succAbove (predAboveCol c₀ (π.perm.symm r'.castSucc) _))).val = r'.val
          rw [succAbove_predAboveCol, Equiv.apply_symm_apply, Fin.val_castSucc] }
    lt_rowLen := fun c' ↦ by
      change c'.val < μ.eraseTop.rowLen (toF c')
      rw [FerrersShape.rowLen_eraseTop]
      have hcs : (toF c').castSucc = π.perm (c₀.succAbove c') := Fin.ext rfl
      have htop_le : μ.rowLen (Fin.last k) ≤ μ.rowLen (toF c').castSucc :=
        μ.rowLen_antitone (Fin.le_last _)
      have hcell : (c₀.succAbove c').val < μ.rowLen (toF c').castSucc := by
        rw [hcs]; exact π.lt_rowLen (c₀.succAbove c')
      by_cases hlt : c'.val < c₀.val
      · omega
      · have hval : (c₀.succAbove c').val = c'.val + 1 := by
          dsimp only [c₀] at hlt ⊢
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hlt, ↓reduceIte, Fin.val_succ]
        omega }

/-- Inserting a cross at `(c₀, k)` in the topmost row and shifting `π' : FerrersFilling μ.eraseTop`
around column `c₀` yields a filling of `μ`. -/
def unpeelTopFilling {k : ℕ} {μ : FerrersShape (k + 1)}
    (c₀ : Fin (μ.rowLen (Fin.last k))) (π' : FerrersFilling μ.eraseTop) :
    FerrersFilling μ :=
  let col₀ : Fin (k + 1) := ⟨c₀.val, lt_of_lt_of_le c₀.isLt (μ.rowLen_le (Fin.last k))⟩
  let toF : Fin (k + 1) → Fin (k + 1) := fun c ↦
    if h : c = col₀ then Fin.last k else (π'.perm (predAboveCol col₀ c h)).castSucc
  let invF : Fin (k + 1) → Fin (k + 1) :=
    Fin.lastCases col₀ (fun r' ↦ col₀.succAbove (π'.perm.symm r'))
  { perm :=
      { toFun := toF
        invFun := invF
        left_inv := fun c ↦ by
          dsimp only [toF, invF]
          split_ifs with h
          · rw [Fin.lastCases_last]; exact h.symm
          · rw [Fin.lastCases_castSucc, Equiv.symm_apply_apply, succAbove_predAboveCol]
        right_inv := fun r ↦ by
          refine Fin.lastCases ?_ (fun r' ↦ ?_) r
          · dsimp only [toF, invF]; rw [Fin.lastCases_last, dite_eq_left rfl]
          · dsimp only [toF, invF]
            rw [Fin.lastCases_castSucc, dite_eq_right (Fin.succAbove_ne col₀ _),
              predAboveCol_succAbove, Equiv.apply_symm_apply] }
    lt_rowLen := fun c ↦ by
      change c.val < μ.rowLen (toF c)
      dsimp only [toF]
      split_ifs with h
      · subst h; exact c₀.isLt
      · let c' := predAboveCol col₀ c h
        have hc : col₀.succAbove c' = c := succAbove_predAboveCol col₀ c h
        change c.val < μ.rowLen (π'.perm c').castSucc
        rw [← hc]
        have htop_le : μ.rowLen (Fin.last k) ≤ μ.rowLen (π'.perm c').castSucc :=
          μ.rowLen_antitone (Fin.le_last _)
        have hc' := π'.lt_rowLen c'
        rw [FerrersShape.rowLen_eraseTop] at hc'
        have hcol₀ : col₀.val < μ.rowLen (Fin.last k) := c₀.isLt
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs with hlt <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega }

/-- Bijection between `FerrersFilling μ` and
`Fin (μ.rowLen (Fin.last k)) × FerrersFilling μ.eraseTop` obtained by peeling off the topmost row
of `μ`. -/
def peelTopEquiv {k : ℕ} (μ : FerrersShape (k + 1)) :
    FerrersFilling μ ≃ Fin (μ.rowLen (Fin.last k)) × FerrersFilling μ.eraseTop where
  toFun π :=
    ⟨⟨(π.perm.symm (Fin.last k)).val, by simpa using π.lt_rowLen (π.perm.symm (Fin.last k))⟩,
     peelTopFilling π⟩
  invFun p := unpeelTopFilling p.1 p.2
  left_inv π := by
    ext c
    let c₀ : Fin (k + 1) := π.perm.symm (Fin.last k)
    change (if h : c = c₀ then Fin.last k
      else ((peelTopFilling π).perm (predAboveCol c₀ c h)).castSucc).val = (π.perm c).val
    split_ifs with h
    · subst h; simp [c₀]
    · change (π.perm (c₀.succAbove (predAboveCol c₀ c h))).val = (π.perm c).val
      rw [succAbove_predAboveCol]
  right_inv := fun ⟨c₀, π'⟩ ↦ by
    dsimp only
    let col₀ : Fin (k + 1) := ⟨c₀.val, lt_of_lt_of_le c₀.isLt (μ.rowLen_le (Fin.last k))⟩
    have hsymm : (unpeelTopFilling c₀ π').perm.symm (Fin.last k) = col₀ := by
      change Fin.lastCases col₀ _ (Fin.last k) = col₀; simp
    refine Prod.ext (Fin.ext ?_) (FerrersFilling.ext (Equiv.ext fun c' ↦ Fin.ext ?_))
    · exact congrArg (Fin.val (n := k + 1)) hsymm
    · change ((unpeelTopFilling c₀ π').perm
        (((unpeelTopFilling c₀ π').perm.symm (Fin.last k)).succAbove c')).val = (π'.perm c').val
      rw [hsymm]
      change (if h : col₀.succAbove c' = col₀ then Fin.last k
        else (π'.perm (predAboveCol col₀ (col₀.succAbove c') h)).castSucc).val = (π'.perm c').val
      rw [dite_eq_right (Fin.succAbove_ne col₀ c'), predAboveCol_succAbove]
      rfl

@[simp] theorem peelTopEquiv_symm_apply {k : ℕ} (μ : FerrersShape (k + 1))
    (p : Fin (μ.rowLen (Fin.last k)) × FerrersFilling μ.eraseTop) :
    (peelTopEquiv μ).symm p = unpeelTopFilling p.1 p.2 := rfl

@[simp] theorem unpeelTopFilling_apply_col₀ {k : ℕ} {μ : FerrersShape (k + 1)}
    (c₀ : Fin (μ.rowLen (Fin.last k))) (π' : FerrersFilling μ.eraseTop) :
    (unpeelTopFilling c₀ π').perm ⟨c₀.val, lt_of_lt_of_le c₀.isLt (μ.rowLen_le (Fin.last k))⟩ =
      Fin.last k := by
  change (if h : _ = _ then Fin.last k else _) = Fin.last k
  exact dite_eq_left rfl

@[simp] theorem unpeelTopFilling_apply_succAbove {k : ℕ} {μ : FerrersShape (k + 1)}
    (c₀ : Fin (μ.rowLen (Fin.last k))) (π' : FerrersFilling μ.eraseTop) (c' : Fin k) :
    (unpeelTopFilling c₀ π').perm
      ((⟨c₀.val, lt_of_lt_of_le c₀.isLt (μ.rowLen_le (Fin.last k))⟩ : Fin (k + 1)).succAbove c') =
      (π'.perm c').castSucc := by
  let col₀ : Fin (k + 1) := ⟨c₀.val, lt_of_lt_of_le c₀.isLt (μ.rowLen_le (Fin.last k))⟩
  change (if h : col₀.succAbove c' = col₀ then Fin.last k
    else (π'.perm (predAboveCol col₀ (col₀.succAbove c') h)).castSucc) = (π'.perm c').castSucc
  rw [dite_eq_right (Fin.succAbove_ne col₀ c'), predAboveCol_succAbove]

private lemma card_filter_succAbove {k : ℕ} (col₀ : Fin (k + 1)) (P : Fin (k + 1) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P col₀ then 1 else 0) +
        (Finset.univ.filter (fun c' : Fin k ↦ P (col₀.succAbove c'))).card := by
  have huniv : (Finset.univ : Finset (Fin (k + 1))) =
      insert col₀ (Finset.univ.map (col₀.succAboveOrderEmb.toEmbedding)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    by_cases hx : x = col₀
    · exact Or.inl hx
    · exact Or.inr ⟨predAboveCol col₀ x hx, succAbove_predAboveCol col₀ x hx⟩
  rw [huniv, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.filter_map,
      Finset.card_map, add_comm]
    rfl
  · rw [zero_add, Finset.filter_map, Finset.card_map]
    rfl

private lemma boardPmpCount12At2_unpeelTop {k : ℕ} {μ : FerrersShape (k + 1)}
    (c₀ : Fin (μ.rowLen (Fin.last k))) (π' : FerrersFilling μ.eraseTop) :
    (unpeelTopFilling c₀ π').boardPmpCount12At2 =
      (if 0 < c₀.val then 1 else 0) + π'.boardPmpCount12At2 := by
  let col₀ : Fin (k + 1) := ⟨c₀.val, lt_of_lt_of_le c₀.isLt (μ.rowLen_le (Fin.last k))⟩
  let π := unpeelTopFilling c₀ π'
  rw [boardPmpCount12At2_def, card_filter_succAbove col₀, boardPmpCount12At2_def]
  congr 1
  · congr 1; apply propext
    rw [hasBoardMatch12At2_iff]
    constructor
    · rintro ⟨c, hc, _⟩
      have hcv : c.val < col₀.val := Fin.lt_def.mp hc
      exact Nat.zero_lt_of_lt hcv
    · intro hpos
      have h0_lt : (0 : Fin (k + 1)) < col₀ := Fin.lt_def.mpr hpos
      refine ⟨0, h0_lt, ?_⟩
      have h0_ne : π.perm 0 ≠ Fin.last k := fun h ↦ by
        have hcol : π.perm col₀ = Fin.last k := unpeelTopFilling_apply_col₀ c₀ π'
        exact h0_lt.ne (π.perm.injective (h.trans hcol.symm))
      rw [show π.perm col₀ = Fin.last k from unpeelTopFilling_apply_col₀ c₀ π']
      exact lt_of_le_of_ne (Fin.le_last _) h0_ne
  · congr 1; ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasBoardMatch12At2_iff]
    constructor
    · rintro ⟨c, hct, hval⟩
      have hc_ne : c ≠ col₀ := fun h ↦ by
        subst h
        dsimp only [π, col₀] at hval
        rw [unpeelTopFilling_apply_col₀, unpeelTopFilling_apply_succAbove] at hval
        exact not_lt_of_ge (Fin.le_last _) hval
      let c' := predAboveCol col₀ c hc_ne
      have hc_eq : col₀.succAbove c' = c := succAbove_predAboveCol col₀ c hc_ne
      rw [← hc_eq, Fin.succAbove_lt_succAbove_iff] at hct
      dsimp only [π, col₀] at hval
      rw [← hc_eq, unpeelTopFilling_apply_succAbove, unpeelTopFilling_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff] at hval
      exact ⟨c', hct, hval⟩
    · rintro ⟨c', hct, hval⟩
      refine ⟨col₀.succAbove c', Fin.succAbove_lt_succAbove_iff.mpr hct, ?_⟩
      dsimp only [π, col₀]
      rw [unpeelTopFilling_apply_succAbove, unpeelTopFilling_apply_succAbove]
      exact Fin.castSucc_lt_castSucc_iff.mpr hval

private lemma boardPmpCount21At1_unpeelTop {k : ℕ} {μ : FerrersShape (k + 1)}
    (c₀ : Fin (μ.rowLen (Fin.last k))) (π' : FerrersFilling μ.eraseTop) :
    (unpeelTopFilling c₀ π').boardPmpCount21At1 =
      (if c₀.val + 1 < μ.rowLen (Fin.last k) then 1 else 0) + π'.boardPmpCount21At1 := by
  let L := μ.rowLen (Fin.last k)
  let col₀ : Fin (k + 1) := ⟨c₀.val, lt_of_lt_of_le c₀.isLt (μ.rowLen_le (Fin.last k))⟩
  let π := unpeelTopFilling c₀ π'
  rw [boardPmpCount21At1_def, card_filter_succAbove col₀, boardPmpCount21At1_def]
  congr 1
  · congr 1; apply propext
    rw [hasBoardMatch21At1_iff]
    constructor
    · rintro ⟨c, hcolc, _, hcL⟩
      dsimp only [π, col₀] at hcL
      rw [unpeelTopFilling_apply_col₀] at hcL
      have hcv : c₀.val < c.val := Fin.lt_def.mp hcolc
      omega
    · intro hlt
      have hL_le : L ≤ k + 1 := μ.rowLen_le (Fin.last k)
      let c : Fin (k + 1) := ⟨c₀.val + 1, by omega⟩
      have hcolc : col₀ < c := Fin.lt_def.mpr (Nat.lt_succ_self c₀.val)
      have hc_ne : π.perm c ≠ Fin.last k := fun h ↦ by
        have hcol : π.perm col₀ = Fin.last k := unpeelTopFilling_apply_col₀ c₀ π'
        exact hcolc.ne' (π.perm.injective (h.trans hcol.symm))
      refine ⟨c, hcolc, ?_, ?_⟩
      · dsimp only [π, col₀]
        rw [unpeelTopFilling_apply_col₀]
        exact lt_of_le_of_ne (Fin.le_last _) hc_ne
      · dsimp only [π, col₀]
        rw [unpeelTopFilling_apply_col₀]
        exact hlt
  · congr 1; ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasBoardMatch21At1_iff]
    have htop_le : L ≤ μ.rowLen (π'.perm t').castSucc := μ.rowLen_antitone (Fin.le_last _)
    have hcol_iff : ∀ c' : Fin k,
        (col₀.succAbove c').val < μ.rowLen (π'.perm t').castSucc ↔
          c'.val < μ.eraseTop.rowLen (π'.perm t') := fun c' ↦ by
      rw [FerrersShape.rowLen_eraseTop]
      have hc₀L : col₀.val < L := c₀.isLt
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs with h <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
    constructor
    · rintro ⟨c, htc, hval, hlen⟩
      have hc_ne : c ≠ col₀ := fun h ↦ by
        subst h
        dsimp only [π, col₀] at hval
        rw [unpeelTopFilling_apply_col₀, unpeelTopFilling_apply_succAbove] at hval
        exact not_lt_of_ge (Fin.le_last _) hval
      let c' := predAboveCol col₀ c hc_ne
      have hc_eq : col₀.succAbove c' = c := succAbove_predAboveCol col₀ c hc_ne
      have htc' : t' < c' := Fin.succAbove_lt_succAbove_iff.mp (hc_eq.symm ▸ htc)
      dsimp only [π, col₀] at hval hlen
      rw [← hc_eq, unpeelTopFilling_apply_succAbove, unpeelTopFilling_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff] at hval
      rw [← hc_eq, unpeelTopFilling_apply_succAbove] at hlen
      exact ⟨c', htc', hval, (hcol_iff c').mp hlen⟩
    · rintro ⟨c', htc, hval, hlen⟩
      refine ⟨col₀.succAbove c', Fin.succAbove_lt_succAbove_iff.mpr htc, ?_, ?_⟩
      · dsimp only [π, col₀]
        rw [unpeelTopFilling_apply_succAbove, unpeelTopFilling_apply_succAbove]
        exact Fin.castSucc_lt_castSucc_iff.mpr hval
      · dsimp only [π, col₀]
        rw [unpeelTopFilling_apply_succAbove]
        exact (hcol_iff c').mpr hlen

private lemma sum_fin_pos_pow_X {L : ℕ} (hL : 1 ≤ L) :
    ∑ c : Fin L, (Polynomial.X : Polynomial ℕ) ^ (if 0 < c.val then 1 else 0) =
      1 + ((L - 1 : ℕ) : Polynomial ℕ) * Polynomial.X := by
  rcases L with _ | m
  · omega
  · rw [Fin.sum_univ_succ]
    simp

private lemma sum_fin_lt_pred_pow_X {L : ℕ} (hL : 1 ≤ L) :
    ∑ c : Fin L, (Polynomial.X : Polynomial ℕ) ^ (if c.val + 1 < L then 1 else 0) =
      1 + ((L - 1 : ℕ) : Polynomial ℕ) * Polynomial.X := by
  rcases L with _ | m
  · omega
  · rw [Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin m,
        (Polynomial.X : Polynomial ℕ) ^ (if i.castSucc.val + 1 < m + 1 then 1 else 0) =
        ((m : ℕ) : Polynomial ℕ) * Polynomial.X := by
      simp
    rw [hsum]
    simp [add_comm]

/-- Product formula for the `1\underline{2}` generating polynomial over all rook fillings of
`μ : FerrersShape k` satisfying `∀ r : Fin k, k - r.val ≤ μ.rowLen r`. -/
theorem sum_boardPmpCount12At2_eq_prod {k : ℕ} (μ : FerrersShape k)
    (hμ : ∀ r : Fin k, k - r.val ≤ μ.rowLen r) :
    ∑ π : FerrersFilling μ, (Polynomial.X : Polynomial ℕ) ^ π.boardPmpCount12At2 =
      ∏ r : Fin k, (1 + ((μ.rowLen r - (k - r.val) : ℕ) : Polynomial ℕ) * Polynomial.X) := by
  induction k with
  | zero =>
    have huniq : Unique (FerrersFilling μ) :=
      { default := ⟨1, fun c ↦ Fin.elim0 c⟩
        uniq := fun π ↦ FerrersFilling.ext (Subsingleton.elim _ _) }
    rw [Fintype.sum_unique]
    have hc : (default : FerrersFilling μ).boardPmpCount12At2 = 0 := by
      rw [boardPmpCount12At2_def]; simp
    simp [hc]
  | succ k ih =>
    have hL : 1 ≤ μ.rowLen (Fin.last k) := by
      simpa using hμ (Fin.last k)
    have hμ' : ∀ r : Fin k, k - r.val ≤ μ.eraseTop.rowLen r := fun r ↦ by
      have hr := hμ r.castSucc
      rw [Fin.val_castSucc] at hr
      rw [FerrersShape.rowLen_eraseTop]
      omega
    rw [← Fintype.sum_equiv (peelTopEquiv μ).symm
      (fun p ↦ (Polynomial.X : Polynomial ℕ) ^ (unpeelTopFilling p.1 p.2).boardPmpCount12At2) _
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [boardPmpCount12At2_unpeelTop, pow_add, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_fin_pos_pow_X hL, ih μ.eraseTop hμ', Fin.prod_univ_castSucc]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr := hμ r.castSucc
      rw [Fin.val_castSucc] at hr
      rw [FerrersShape.rowLen_eraseTop, Fin.val_castSucc]
      have hsub : μ.rowLen r.castSucc - 1 - (k - r.val) =
          μ.rowLen r.castSucc - (k + 1 - r.val) := by omega
      rw [hsub]
    · simp

/-- Product formula for the `\underline{2}1` generating polynomial over all rook fillings of
`μ : FerrersShape k` satisfying `∀ r : Fin k, k - r.val ≤ μ.rowLen r`. -/
theorem sum_boardPmpCount21At1_eq_prod {k : ℕ} (μ : FerrersShape k)
    (hμ : ∀ r : Fin k, k - r.val ≤ μ.rowLen r) :
    ∑ π : FerrersFilling μ, (Polynomial.X : Polynomial ℕ) ^ π.boardPmpCount21At1 =
      ∏ r : Fin k, (1 + ((μ.rowLen r - (k - r.val) : ℕ) : Polynomial ℕ) * Polynomial.X) := by
  induction k with
  | zero =>
    have huniq : Unique (FerrersFilling μ) :=
      { default := ⟨1, fun c ↦ Fin.elim0 c⟩
        uniq := fun π ↦ FerrersFilling.ext (Subsingleton.elim _ _) }
    rw [Fintype.sum_unique]
    have hc : (default : FerrersFilling μ).boardPmpCount21At1 = 0 := by
      rw [boardPmpCount21At1_def]; simp
    simp [hc]
  | succ k ih =>
    have hL : 1 ≤ μ.rowLen (Fin.last k) := by
      simpa using hμ (Fin.last k)
    have hμ' : ∀ r : Fin k, k - r.val ≤ μ.eraseTop.rowLen r := fun r ↦ by
      have hr := hμ r.castSucc
      rw [Fin.val_castSucc] at hr
      rw [FerrersShape.rowLen_eraseTop]
      omega
    rw [← Fintype.sum_equiv (peelTopEquiv μ).symm
      (fun p ↦ (Polynomial.X : Polynomial ℕ) ^ (unpeelTopFilling p.1 p.2).boardPmpCount21At1) _
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [boardPmpCount21At1_unpeelTop, pow_add, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_fin_lt_pred_pow_X hL, ih μ.eraseTop hμ', Fin.prod_univ_castSucc]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr := hμ r.castSucc
      rw [Fin.val_castSucc] at hr
      rw [FerrersShape.rowLen_eraseTop, Fin.val_castSucc]
      have hsub : μ.rowLen r.castSucc - 1 - (k - r.val) =
          μ.rowLen r.castSucc - (k + 1 - r.val) := by omega
      rw [hsub]
    · simp

/-- For every `μ : FerrersShape k`, `boardPmpCount12At2` and `boardPmpCount21At1` have identical
generating polynomials over `FerrersFilling μ`. -/
theorem sum_boardPmpCount12At2_eq_sum_boardPmpCount21At1 {k : ℕ} (μ : FerrersShape k) :
    ∑ π : FerrersFilling μ, (Polynomial.X : Polynomial ℕ) ^ π.boardPmpCount12At2 =
      ∑ π : FerrersFilling μ, (Polynomial.X : Polynomial ℕ) ^ π.boardPmpCount21At1 := by
  by_cases hne : Nonempty (FerrersFilling μ)
  · have hμ := (nonempty_iff μ).mp hne
    rw [sum_boardPmpCount12At2_eq_prod μ hμ, sum_boardPmpCount21At1_eq_prod μ hμ]
  · have hemp : IsEmpty (FerrersFilling μ) := not_nonempty_iff.mp hne
    simp

end PeelingAndGenPoly

end FerrersFilling

/-! ### 3. Dominant / Multi-Dominant Cell Boards, `ND(π)`, and Fiber Bijection `S_n^Q ≃ S_{λ(Q)}` -/

section DominantFiberBijection

/-- Cell `(col, row)` in the diagram of `π : Perm (Fin n)` is multi-dominant for a finite pattern
set `T` when some `τ ∈ T` occurs strictly to the right of `col` and strictly above `row`. -/
def isMultiDominantCell {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n)) (col row : Fin n) :
    Prop :=
  ∃ τ ∈ T, ∃ e : Fin τ.size ↪o Fin n,
    (∀ a : Fin τ.size, col < e a ∧ row < π (e a)) ∧
    IsOrderIsomorphic (fun a ↦ π (e a)) τ.perm

theorem isMultiDominantCell_def {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n))
    (col row : Fin n) :
    isMultiDominantCell T π col row ↔
      ∃ τ ∈ T, ∃ e : Fin τ.size ↪o Fin n,
        (∀ a : Fin τ.size, col < e a ∧ row < π (e a)) ∧
        IsOrderIsomorphic (fun a ↦ π (e a)) τ.perm := Iff.rfl

@[simp, grind =] theorem isMultiDominantCell_iff {n : ℕ} (T : Finset PatternPerm)
    (π : Perm (Fin n)) (col row : Fin n) :
    isMultiDominantCell T π col row ↔
      ∃ τ ∈ T, ∃ e : Fin τ.size ↪o Fin n,
        (∀ a : Fin τ.size, col < e a ∧ row < π (e a)) ∧
        IsOrderIsomorphic (fun a ↦ π (e a)) τ.perm := Iff.rfl

/-- Cell `(col, row)` in the diagram of `π : Perm (Fin n)` is `τ`-dominant when `τ` occurs strictly
to the right of `col` and strictly above `row`. -/
def isDominantCell {n : ℕ} (τ : PatternPerm) (π : Perm (Fin n)) (col row : Fin n) : Prop :=
  isMultiDominantCell {τ} π col row

theorem isDominantCell_def {n : ℕ} (τ : PatternPerm) (π : Perm (Fin n)) (col row : Fin n) :
    isDominantCell τ π col row ↔ isMultiDominantCell {τ} π col row := Iff.rfl

@[simp, grind =] theorem isDominantCell_iff {n : ℕ} (τ : PatternPerm) (π : Perm (Fin n))
    (col row : Fin n) :
    isDominantCell τ π col row ↔
      ∃ e : Fin τ.size ↪o Fin n,
        (∀ a : Fin τ.size, col < e a ∧ row < π (e a)) ∧
        IsOrderIsomorphic (fun a ↦ π (e a)) τ.perm := by
  simp [isDominantCell_def]

theorem isMultiDominantCell_iff_exists_isDominantCell {n : ℕ} (T : Finset PatternPerm)
    (π : Perm (Fin n)) (col row : Fin n) :
    isMultiDominantCell T π col row ↔ ∃ τ ∈ T, isDominantCell τ π col row := by
  simp

/-- Computable decidability of `isMultiDominantCell`. -/
instance instDecidableIsMultiDominantCell {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n))
    (col row : Fin n) : Decidable (isMultiDominantCell T π col row) :=
  let hn : 0 < n := Nat.zero_lt_of_lt col.isLt
  decidable_of_iff
    (∃ τ ∈ T, ∃ f ∈ PatternPerm.embeddings τ (PatternPerm.ofPerm hn π),
      ∀ a : Fin τ.size, col < f a ∧ row < π (f a))
    ⟨fun ⟨τ, hτ, f, _, hcr⟩ ↦ ⟨τ, hτ, f.toOrderEmbedding, hcr, f.orderIso_values⟩,
     fun ⟨τ, hτ, e, hcr, hiso⟩ ↦
       let fEmb : PatternEmbedding τ (PatternPerm.ofPerm hn π) := ⟨e, hiso⟩
       ⟨τ, hτ, fEmb, PatternPerm.mem_embeddings fEmb, hcr⟩⟩

/-- Computable decidability of `isDominantCell`. -/
instance instDecidableIsDominantCell {n : ℕ} (τ : PatternPerm) (π : Perm (Fin n))
    (col row : Fin n) : Decidable (isDominantCell τ π col row) :=
  inferInstanceAs (Decidable (isMultiDominantCell {τ} π col row))

/-- The multi-dominant cells of `π` for any `T` form a downward-closed Ferrers board. -/
theorem isFerrersBoard_isMultiDominantCell {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n)) :
    IsFerrersBoard (isMultiDominantCell T π) := by
  rw [isFerrersBoard_def]
  rintro c₁ c₂ r₁ r₂ hc hr ⟨τ, hτ, e, hcr, hiso⟩
  exact ⟨τ, hτ, e, fun a ↦ ⟨lt_of_le_of_lt hc (hcr a).1, lt_of_le_of_lt hr (hcr a).2⟩, hiso⟩

/-- The `τ`-dominant cells of `π` form a downward-closed Ferrers board. -/
theorem isFerrersBoard_isDominantCell {n : ℕ} (τ : PatternPerm) (π : Perm (Fin n)) :
    IsFerrersBoard (isDominantCell τ π) :=
  isFerrersBoard_isMultiDominantCell {τ} π

/-- The finset `ND(π)` of non-dominant crosses `(i, π i)` of `π : Perm (Fin n)` with respect to
`T`. -/
def nonDominantCrosses {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  (Finset.univ.filter (fun i : Fin n ↦ ¬ isMultiDominantCell T π i (π i))).image
    (fun i ↦ (i, π i))

theorem nonDominantCrosses_def {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n)) :
    nonDominantCrosses T π =
      (Finset.univ.filter (fun i : Fin n ↦ ¬ isMultiDominantCell T π i (π i))).image
        (fun i ↦ (i, π i)) := rfl

@[simp, grind =] theorem mem_nonDominantCrosses_iff {n : ℕ} (T : Finset PatternPerm)
    (π : Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ nonDominantCrosses T π ↔ π p.1 = p.2 ∧ ¬ isMultiDominantCell T π p.1 (π p.1) := by
  rw [nonDominantCrosses_def, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  exact ⟨fun ⟨i, hnd, hi1, hi2⟩ ↦ ⟨hi1 ▸ hi2, hi1 ▸ hnd⟩,
    fun ⟨hp, hnd⟩ ↦ ⟨p.1, hnd, rfl, hp⟩⟩

/-- Rightmost-witness property: every multi-dominant cell `(col, row)` of `π` admits a witness
occurrence `(τ, e)` with `τ ∈ T` whose crosses `(e a, π (e a))` all lie in
`nonDominantCrosses T π`. -/
theorem exists_nonDominantCrosses_witness {n : ℕ} {T : Finset PatternPerm} {π : Perm (Fin n)}
    {col row : Fin n} (h : isMultiDominantCell T π col row) :
    ∃ τ ∈ T, ∃ e : Fin τ.size ↪o Fin n,
      (∀ a : Fin τ.size, col < e a ∧ row < π (e a)) ∧
      IsOrderIsomorphic (fun a ↦ π (e a)) τ.perm ∧
      ∀ a : Fin τ.size, (e a, π (e a)) ∈ nonDominantCrosses T π := by
  suffices haux : ∀ (d : ℕ) (c r : Fin n), n - c.val ≤ d → isMultiDominantCell T π c r →
      ∃ τ ∈ T, ∃ e : Fin τ.size ↪o Fin n,
        (∀ a : Fin τ.size, c < e a ∧ r < π (e a)) ∧
        IsOrderIsomorphic (fun a ↦ π (e a)) τ.perm ∧
        ∀ a : Fin τ.size, ¬ isMultiDominantCell T π (e a) (π (e a)) by
    obtain ⟨τ, hτ, e, hcr, hiso, hnd⟩ := haux (n - col.val) col row le_rfl h
    exact ⟨τ, hτ, e, hcr, hiso, fun a ↦ (mem_nonDominantCrosses_iff T π _).mpr ⟨rfl, hnd a⟩⟩
  intro d
  induction d with
  | zero =>
    intro c _ hd _
    have hc := c.isLt
    omega
  | succ d ih =>
    intro c r hd hdom
    rcases (isMultiDominantCell_iff T π c r).mp hdom with ⟨τ, hτ, e, hcr, hiso⟩
    by_cases hall : ∀ a : Fin τ.size, ¬ isMultiDominantCell T π (e a) (π (e a))
    · exact ⟨τ, hτ, e, hcr, hiso, hall⟩
    · push Not at hall
      rcases hall with ⟨a, ha⟩
      have hlt : c.val < (e a).val := Fin.lt_def.mp (hcr a).1
      obtain ⟨τ', hτ', e', hcr', hiso', hall'⟩ := ih (e a) (π (e a)) (by omega) ha
      exact ⟨τ', hτ', e',
        fun b ↦ ⟨(hcr a).1.trans (hcr' b).1, (hcr a).2.trans (hcr' b).2⟩, hiso', hall'⟩

/-- Singleton specialization of `exists_nonDominantCrosses_witness` for `isDominantCell τ π`. -/
theorem exists_nonDominantCrosses_witness_singleton {n : ℕ} {τ : PatternPerm} {π : Perm (Fin n)}
    {col row : Fin n} (h : isDominantCell τ π col row) :
    ∃ e : Fin τ.size ↪o Fin n,
      (∀ a : Fin τ.size, col < e a ∧ row < π (e a)) ∧
      IsOrderIsomorphic (fun a ↦ π (e a)) τ.perm ∧
      ∀ a : Fin τ.size, (e a, π (e a)) ∈ nonDominantCrosses {τ} π := by
  obtain ⟨τ', hτ', e, hcr, hiso, hnd⟩ := exists_nonDominantCrosses_witness h
  rw [Finset.mem_singleton] at hτ'
  subst hτ'
  exact ⟨e, hcr, hiso, hnd⟩

/-- Recovery predicate characterizing multi-dominant cells purely from a set `Q` of crosses. -/
def isDominantOfSet {n : ℕ} (T : Finset PatternPerm) (Q : Finset (Fin n × Fin n))
    (col row : Fin n) : Prop :=
  ∃ τ ∈ T, ∃ (e : Fin τ.size ↪o Fin n) (r : Fin τ.size → Fin n),
    (∀ a : Fin τ.size, col < e a ∧ row < r a ∧ (e a, r a) ∈ Q) ∧
    IsOrderIsomorphic r τ.perm

theorem isDominantOfSet_def {n : ℕ} (T : Finset PatternPerm) (Q : Finset (Fin n × Fin n))
    (col row : Fin n) :
    isDominantOfSet T Q col row ↔
      ∃ τ ∈ T, ∃ (e : Fin τ.size ↪o Fin n) (r : Fin τ.size → Fin n),
        (∀ a : Fin τ.size, col < e a ∧ row < r a ∧ (e a, r a) ∈ Q) ∧
        IsOrderIsomorphic r τ.perm := Iff.rfl

/-- `isMultiDominantCell T π` is completely determined by `nonDominantCrosses T π`. -/
theorem isMultiDominantCell_iff_isDominantOfSet {n : ℕ} (T : Finset PatternPerm)
    (π : Perm (Fin n)) (col row : Fin n) :
    isMultiDominantCell T π col row ↔ isDominantOfSet T (nonDominantCrosses T π) col row := by
  rw [isDominantOfSet_def]
  constructor
  · intro h
    obtain ⟨τ, hτ, e, hcr, hiso, hnd⟩ := exists_nonDominantCrosses_witness h
    exact ⟨τ, hτ, e, fun a ↦ π (e a), fun a ↦ ⟨(hcr a).1, (hcr a).2, hnd a⟩, hiso⟩
  · rintro ⟨τ, hτ, e, r, hcr, hiso⟩
    have hr : ∀ a : Fin τ.size, r a = π (e a) := fun a ↦
      ((mem_nonDominantCrosses_iff T π _).mp (hcr a).2.2).1.symm
    refine ⟨τ, hτ, e, fun a ↦ ⟨(hcr a).1, hr a ▸ (hcr a).2.1⟩, ?_⟩
    rw [isOrderIsomorphic_def] at hiso ⊢
    intro a b; rw [← hr a, ← hr b]; exact hiso a b

/-- Two permutations with the same non-dominant crosses `ND(π)` have identical multi-dominant cell
boards. -/
theorem isMultiDominantCell_eq_of_nonDominantCrosses_eq {n : ℕ} {T : Finset PatternPerm}
    {π₁ π₂ : Perm (Fin n)} (h : nonDominantCrosses T π₁ = nonDominantCrosses T π₂) :
    isMultiDominantCell T π₁ = isMultiDominantCell T π₂ := by
  ext col row
  rw [isMultiDominantCell_iff_isDominantOfSet, isMultiDominantCell_iff_isDominantOfSet, h]

/-- Active columns remaining after deleting all columns containing a cross of `Q`. -/
def activeCols {n : ℕ} (Q : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun c ↦ c ∉ Q.image Prod.fst)

/-- Active rows remaining after deleting all rows containing a cross of `Q`. -/
def activeRows {n : ℕ} (Q : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun r ↦ r ∉ Q.image Prod.snd)

theorem activeCols_def {n : ℕ} (Q : Finset (Fin n × Fin n)) :
    activeCols Q = Finset.univ.filter (fun c ↦ c ∉ Q.image Prod.fst) := rfl

theorem activeRows_def {n : ℕ} (Q : Finset (Fin n × Fin n)) :
    activeRows Q = Finset.univ.filter (fun r ↦ r ∉ Q.image Prod.snd) := rfl

/-- When `nonDominantCrosses T π = Q`, `activeCols Q` is the set of columns `c` whose cross
`(c, π c)` lies in the multi-dominant region. -/
theorem mem_activeCols_iff_of_eq {n : ℕ} {T : Finset PatternPerm} {π : Perm (Fin n)}
    {Q : Finset (Fin n × Fin n)} (hπ : nonDominantCrosses T π = Q) (c : Fin n) :
    c ∈ activeCols Q ↔ isMultiDominantCell T π c (π c) := by
  subst hπ
  simp only [activeCols_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    mem_nonDominantCrosses_iff, Prod.exists, not_exists, not_and]
  exact ⟨fun h ↦ Classical.byContradiction fun hnd ↦ h c (π c) ⟨rfl, hnd⟩ rfl,
    fun hdom a b ⟨_, hnd⟩ hac ↦ hnd (hac ▸ hdom)⟩

/-- When `nonDominantCrosses T π = Q`, `activeRows Q` is the image of `activeCols Q` under `π`. -/
theorem activeRows_eq_image_of_eq {n : ℕ} {T : Finset PatternPerm} {π : Perm (Fin n)}
    {Q : Finset (Fin n × Fin n)} (hπ : nonDominantCrosses T π = Q) :
    activeRows Q = (activeCols Q).image π := by
  ext r
  simp only [activeRows_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    mem_activeCols_iff_of_eq hπ]
  subst hπ
  simp only [mem_nonDominantCrosses_iff, Prod.exists, not_exists, not_and]
  constructor
  · intro h
    refine ⟨π.symm r, ?_, π.apply_symm_apply r⟩
    by_contra hnd
    exact h (π.symm r) r ⟨π.apply_symm_apply r, by simpa using hnd⟩ rfl
  · rintro ⟨c, hdom, rfl⟩ a b ⟨hab, hnd⟩ hbr
    have hac : a = c := π.injective (hab.trans hbr)
    exact hnd (hac ▸ hdom)

/-- For any nonempty fiber `S_n^Q`, `activeCols Q` and `activeRows Q` have equal cardinality. -/
theorem card_activeCols_eq_card_activeRows {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q) :
    (activeCols Q).card = (activeRows Q).card := by
  rcases hQ with ⟨π, hπ⟩
  rw [activeRows_eq_image_of_eq hπ, Finset.card_image_of_injective _ π.injective]

/-- Order isomorphism `Fin (activeCols Q).card ≃o activeCols Q`. -/
def activeColIso {n : ℕ} (Q : Finset (Fin n × Fin n)) :
    Fin (activeCols Q).card ≃o activeCols Q :=
  (activeCols Q).orderIsoOfFin rfl

/-- Order isomorphism `Fin (activeCols Q).card ≃o activeRows Q` for a nonempty fiber `S_n^Q`. -/
def activeRowIso {n : ℕ} {T : Finset PatternPerm} {Q : Finset (Fin n × Fin n)}
    (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q) :
    Fin (activeCols Q).card ≃o activeRows Q :=
  (activeRows Q).orderIsoOfFin (card_activeCols_eq_card_activeRows hQ).symm

private lemma mem_iff_val_lt_card_of_downward {k : ℕ} {P : Fin k → Prop} [DecidablePred P]
    (hdown : ∀ ⦃c₁ c₂ : Fin k⦄, c₁ ≤ c₂ → P c₂ → P c₁) (c : Fin k) :
    P c ↔ c.val < (Finset.univ.filter P).card := by
  constructor
  · intro hc
    have hsub : insert c (Finset.Iio c) ⊆ Finset.univ.filter P := fun x hx ↦ by
      rw [Finset.mem_insert, Finset.mem_Iio] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hx.elim (fun h ↦ h ▸ hc) (fun h ↦ hdown h.le hc)⟩
    have hcard : (insert c (Finset.Iio c)).card = c.val + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Fin.card_Iio]
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnc
    have hsub : Finset.univ.filter P ⊆ Finset.Iio c := fun x hx ↦ by
      rw [Finset.mem_Iio]
      by_contra hge
      exact hnc (hdown (not_lt.mp hge) (Finset.mem_filter.mp hx).2)
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio c)
    omega

/-- On any fiber `nonDominantCrosses T π = Q`, `isDominantOfSet T Q` agrees with
`isMultiDominantCell T π`. -/
theorem isDominantOfSet_iff_of_eq {n : ℕ} {T : Finset PatternPerm} {π : Perm (Fin n)}
    {Q : Finset (Fin n × Fin n)} (hπ : nonDominantCrosses T π = Q) (col row : Fin n) :
    isDominantOfSet T Q col row ↔ isMultiDominantCell T π col row := by
  subst hπ; exact (isMultiDominantCell_iff_isDominantOfSet T π col row).symm

/-- The Ferrers board shape `λ(Q)` obtained from the multi-dominant cells of a nonempty fiber
`S_n^Q` after eliminating all rows and columns of `Q`. -/
noncomputable def boardShapeOfFiber {n : ℕ} (T : Finset PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q) :
    FerrersShape (activeCols Q).card := by
  classical
  refine
    { rowLen := fun r ↦
        (Finset.univ.filter (fun c : Fin (activeCols Q).card ↦
          isDominantOfSet T Q (activeColIso Q c).1 (activeRowIso hQ r).1)).card
      rowLen_antitone := fun r₁ r₂ hr ↦ ?_
      rowLen_le := fun r ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _) }
  rcases hQ with ⟨π₀, hπ₀⟩
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  rw [isDominantOfSet_iff_of_eq hπ₀] at hc ⊢
  exact isFerrersBoard_isMultiDominantCell T π₀ le_rfl
    (Subtype.coe_le_coe.mpr ((activeRowIso ⟨π₀, hπ₀⟩).monotone hr)) hc

/-- Cell `(c, r)` lies in `boardShapeOfFiber T Q hQ` iff `(activeColIso Q c, activeRowIso hQ r)`
lies in `isDominantOfSet T Q`. -/
theorem val_lt_rowLen_boardShapeOfFiber_iff {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (c r : Fin (activeCols Q).card) :
    c.val < (boardShapeOfFiber T Q hQ).rowLen r ↔
      isDominantOfSet T Q (activeColIso Q c).1 (activeRowIso hQ r).1 := by
  classical
  have hrw : (boardShapeOfFiber T Q hQ).rowLen r =
      (Finset.univ.filter (fun c' : Fin (activeCols Q).card ↦
        isDominantOfSet T Q (activeColIso Q c').1 (activeRowIso hQ r).1)).card := by
    dsimp [boardShapeOfFiber]
  rw [hrw]
  rcases hQ with ⟨π₀, hπ₀⟩
  refine (mem_iff_val_lt_card_of_downward (fun c₁ c₂ hc hdom ↦ ?_) c).symm
  rw [isDominantOfSet_iff_of_eq hπ₀] at hdom ⊢
  exact isFerrersBoard_isMultiDominantCell T π₀
    (Subtype.coe_le_coe.mpr ((activeColIso Q).monotone hc)) le_rfl hdom

/-- Reconstruct `π ∈ S_n^Q` from a rook filling `f : FerrersFilling (boardShapeOfFiber T Q hQ)`. -/
noncomputable def permOfFerrersFilling {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (f : FerrersFilling (boardShapeOfFiber T Q hQ)) : Perm (Fin n) :=
  let π₀ := hQ.choose
  have hπ₀ : nonDominantCrosses T π₀ = Q := hQ.choose_spec
  { toFun := fun x ↦
      if hx : x ∈ activeCols Q then
        (activeRowIso hQ (f.perm ((activeColIso Q).symm ⟨x, hx⟩))).1
      else π₀ x
    invFun := fun y ↦
      if hy : y ∈ activeRows Q then
        (activeColIso Q (f.perm.symm ((activeRowIso hQ).symm ⟨y, hy⟩))).1
      else π₀.symm y
    left_inv := fun x ↦ by
      by_cases hx : x ∈ activeCols Q
      · have hy : (activeRowIso hQ (f.perm ((activeColIso Q).symm ⟨x, hx⟩))).1 ∈ activeRows Q :=
          (activeRowIso hQ _).2
        simp only [hx, ↓reduceDIte, hy, Subtype.coe_eta, OrderIso.symm_apply_apply,
          OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
      · have hy : π₀ x ∉ activeRows Q := by
          rw [activeRows_eq_image_of_eq hπ₀, Finset.mem_image]
          rintro ⟨a, ha, hax⟩
          exact hx (π₀.injective hax ▸ ha)
        simp only [hx, ↓reduceDIte, hy, Equiv.symm_apply_apply]
    right_inv := fun y ↦ by
      by_cases hy : y ∈ activeRows Q
      · have hx :
            (activeColIso Q (f.perm.symm ((activeRowIso hQ).symm ⟨y, hy⟩))).1 ∈ activeCols Q :=
          (activeColIso Q _).2
        simp only [hy, ↓reduceDIte, hx, Subtype.coe_eta, OrderIso.symm_apply_apply,
          OrderIso.apply_symm_apply, Equiv.apply_symm_apply]
      · have hx : π₀.symm y ∉ activeCols Q := fun h ↦ by
          rw [activeRows_eq_image_of_eq hπ₀] at hy
          exact hy (Finset.mem_image.mpr ⟨π₀.symm y, h, π₀.apply_symm_apply y⟩)
        simp only [hy, ↓reduceDIte, hx, Equiv.apply_symm_apply] }

private lemma permOfFerrersFilling_apply_active {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (f : FerrersFilling (boardShapeOfFiber T Q hQ)) (c : Fin (activeCols Q).card) :
    permOfFerrersFilling hQ f (activeColIso Q c).1 = (activeRowIso hQ (f.perm c)).1 := by
  have hx : (activeColIso Q c).1 ∈ activeCols Q := (activeColIso Q c).2
  change (if h : (activeColIso Q c).1 ∈ activeCols Q then
    (activeRowIso hQ (f.perm ((activeColIso Q).symm ⟨_, h⟩))).1 else _) = _
  simp only [hx, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]

private lemma permOfFerrersFilling_apply_notMem {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (f : FerrersFilling (boardShapeOfFiber T Q hQ)) {x : Fin n} (hx : x ∉ activeCols Q) :
    permOfFerrersFilling hQ f x = hQ.choose x := by
  change (if h : x ∈ activeCols Q then _ else hQ.choose x) = hQ.choose x
  simp [hx]

/-- Reconstructing `π` from any rook filling of `boardShapeOfFiber T Q hQ` preserves the
non-dominant cross finset `Q`. -/
theorem nonDominantCrosses_permOfFerrersFilling {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (f : FerrersFilling (boardShapeOfFiber T Q hQ)) :
    nonDominantCrosses T (permOfFerrersFilling hQ f) = Q := by
  let π₀ := hQ.choose
  have hπ₀ : nonDominantCrosses T π₀ = Q := hQ.choose_spec
  let π := permOfFerrersFilling hQ f
  have hQ_mem : ∀ p ∈ Q, p.1 ∉ activeCols Q ∧ π p.1 = p.2 := by
    intro p hp
    have hx : p.1 ∉ activeCols Q := by
      rw [activeCols_def, Finset.mem_filter, not_and]
      exact fun _ hnot ↦ hnot (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hp₀ : π₀ p.1 = p.2 := ((mem_nonDominantCrosses_iff T π₀ p).mp (hπ₀ ▸ hp)).1
    exact ⟨hx, (permOfFerrersFilling_apply_notMem hQ f hx).trans hp₀⟩
  have hdom_fwd : ∀ col row : Fin n,
      isDominantOfSet T Q col row → isMultiDominantCell T π col row := by
    rintro col row ⟨τ, hτ, e, r, hcr, hiso⟩
    have hr : ∀ a : Fin τ.size, π (e a) = r a := fun a ↦ (hQ_mem _ (hcr a).2.2).2
    refine ⟨τ, hτ, e, fun a ↦ ⟨(hcr a).1, (hr a).symm ▸ (hcr a).2.1⟩, ?_⟩
    rw [isOrderIsomorphic_def] at hiso ⊢
    intro a b; rw [hr a, hr b]; exact hiso a b
  have hact_dom : ∀ x ∈ activeCols Q, isMultiDominantCell T π x (π x) := by
    intro x hx
    let c := (activeColIso Q).symm ⟨x, hx⟩
    have hxc : (activeColIso Q c).1 = x := by simp [c]
    have hπx : π x = (activeRowIso hQ (f.perm c)).1 := by
      rw [← hxc]; exact permOfFerrersFilling_apply_active hQ f c
    rw [hπx, ← hxc]
    exact hdom_fwd _ _ ((val_lt_rowLen_boardShapeOfFiber_iff hQ c (f.perm c)).mp (f.lt_rowLen c))
  have hdom_bwd : ∀ col row : Fin n,
      isMultiDominantCell T π col row → isDominantOfSet T Q col row := by
    intro col row hdom
    obtain ⟨τ, hτ, e, hcr, hiso, hnd⟩ := exists_nonDominantCrosses_witness hdom
    refine ⟨τ, hτ, e, fun a ↦ π (e a), fun a ↦ ⟨(hcr a).1, (hcr a).2, ?_⟩, hiso⟩
    have hnd_a := ((mem_nonDominantCrosses_iff T π _).mp (hnd a)).2
    have hnot_act : e a ∉ activeCols Q := fun ha ↦ hnd_a (hact_dom (e a) ha)
    have hπa : π (e a) = π₀ (e a) := permOfFerrersFilling_apply_notMem hQ f hnot_act
    dsimp only
    rw [hπa, ← hπ₀, mem_nonDominantCrosses_iff]
    exact ⟨rfl, (mem_activeCols_iff_of_eq hπ₀ (e a)).not.mp hnot_act⟩
  ext p
  rw [mem_nonDominantCrosses_iff]
  constructor
  · rintro ⟨hp12, hnd⟩
    rcases p with ⟨x, y⟩
    dsimp only at hp12 hnd ⊢
    subst hp12
    have hx : x ∉ activeCols Q := fun ha ↦ hnd (hact_dom x ha)
    have hπx : π x = π₀ x := permOfFerrersFilling_apply_notMem hQ f hx
    rw [hπx, ← hπ₀, mem_nonDominantCrosses_iff]
    exact ⟨rfl, (mem_activeCols_iff_of_eq hπ₀ x).not.mp hx⟩
  · intro hp
    obtain ⟨hx, hπp⟩ := hQ_mem p hp
    refine ⟨hπp, fun hdom ↦ ?_⟩
    have hdom₀ : isMultiDominantCell T π₀ p.1 (π₀ p.1) := by
      have hp₀ : π₀ p.1 = p.2 := ((mem_nonDominantCrosses_iff T π₀ p).mp (hπ₀ ▸ hp)).1
      rw [hp₀, isMultiDominantCell_iff_isDominantOfSet, hπ₀, ← hπp]
      exact hdom_bwd p.1 (π p.1) hdom
    exact hx ((mem_activeCols_iff_of_eq hπ₀ p.1).mpr hdom₀)

/-- Explicit bijection `S_n^Q ≃ S_{λ(Q)}` between a nonempty fiber of `nonDominantCrosses T` and
rook fillings of `boardShapeOfFiber T Q hQ`. -/
noncomputable def fiberEquivFerrersFilling {n : ℕ} (T : Finset PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q) :
    {π : Perm (Fin n) // nonDominantCrosses T π = Q} ≃
      FerrersFilling (boardShapeOfFiber T Q hQ) where
  toFun := fun ⟨π, hπ⟩ ↦
    let toF : Fin (activeCols Q).card → Fin (activeCols Q).card := fun c ↦
      (activeRowIso hQ).symm ⟨π (activeColIso Q c).1, by
        rw [activeRows_eq_image_of_eq hπ]
        exact Finset.mem_image_of_mem π (activeColIso Q c).2⟩
    let invF : Fin (activeCols Q).card → Fin (activeCols Q).card := fun r ↦
      (activeColIso Q).symm ⟨π.symm (activeRowIso hQ r).1, by
        have hr' : (activeRowIso hQ r).1 ∈ (activeCols Q).image π :=
          activeRows_eq_image_of_eq hπ ▸ (activeRowIso hQ r).2
        rcases Finset.mem_image.mp hr' with ⟨c, hc, hcr⟩
        rwa [← hcr, Equiv.symm_apply_apply]⟩
    { perm :=
        { toFun := toF
          invFun := invF
          left_inv := fun c ↦ by simp [toF, invF]
          right_inv := fun r ↦ by simp [toF, invF] }
      lt_rowLen := fun c ↦ by
        change c.val < (boardShapeOfFiber T Q hQ).rowLen (toF c)
        rw [val_lt_rowLen_boardShapeOfFiber_iff hQ]
        have hrow : (activeRowIso hQ (toF c)).1 = π (activeColIso Q c).1 := by simp [toF]
        rw [hrow, isDominantOfSet_iff_of_eq hπ]
        exact (mem_activeCols_iff_of_eq hπ _).mp (activeColIso Q c).2 }
  invFun f := ⟨permOfFerrersFilling hQ f, nonDominantCrosses_permOfFerrersFilling hQ f⟩
  left_inv := fun ⟨π, hπ⟩ ↦ by
    ext x
    by_cases hx : x ∈ activeCols Q
    · let c := (activeColIso Q).symm ⟨x, hx⟩
      have hxc : (activeColIso Q c).1 = x := by simp [c]
      rw [← hxc, permOfFerrersFilling_apply_active]
      simp
    · rw [permOfFerrersFilling_apply_notMem hQ _ hx]
      have hπ₀ : nonDominantCrosses T hQ.choose = Q := hQ.choose_spec
      have hmem : x ∈ Q.image Prod.fst := by
        by_contra hnot
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
      have hp1 : π p.1 = p.2 := ((mem_nonDominantCrosses_iff T π p).mp (hπ.symm ▸ hp)).1
      have hp0 : hQ.choose p.1 = p.2 :=
        ((mem_nonDominantCrosses_iff T hQ.choose p).mp (hπ₀.symm ▸ hp)).1
      exact congrArg Fin.val (hp0.trans hp1.symm)
  right_inv f := by
    dsimp only
    ext c
    have h := permOfFerrersFilling_apply_active hQ f c
    change ((activeRowIso hQ).symm ⟨permOfFerrersFilling hQ f (activeColIso Q c).1, _⟩).val =
      (f.perm c).val
    simp [h]

@[simp] theorem activeRowIso_fiberEquivFerrersFilling_apply {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (π : {π : Perm (Fin n) // nonDominantCrosses T π = Q}) (c : Fin (activeCols Q).card) :
    (activeRowIso hQ ((fiberEquivFerrersFilling T Q hQ π).perm c)).1 =
      π.1 (activeColIso Q c).1 := by
  rcases π with ⟨π, hπ⟩
  dsimp only [fiberEquivFerrersFilling]
  simp

/-- For every nonempty fiber `S_n^Q`, the Ferrers board `boardShapeOfFiber T Q hQ` satisfies the
staircase lower bound `(activeCols Q).card - r.val ≤ rowLen r`. -/
theorem le_rowLen_boardShapeOfFiber {n : ℕ} {T : Finset PatternPerm}
    {Q : Finset (Fin n × Fin n)} (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (r : Fin (activeCols Q).card) :
    (activeCols Q).card - r.val ≤ (boardShapeOfFiber T Q hQ).rowLen r := by
  refine (FerrersFilling.nonempty_iff (boardShapeOfFiber T Q hQ)).mp ?_ r
  rcases hQ with ⟨π₀, hπ₀⟩
  exact ⟨fiberEquivFerrersFilling T Q ⟨π₀, hπ₀⟩ ⟨π₀, hπ₀⟩⟩

end DominantFiberBijection

end Papers.arxiv_2102_03867
