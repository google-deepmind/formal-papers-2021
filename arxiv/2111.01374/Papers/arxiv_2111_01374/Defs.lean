module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra Bhat, "A Game of Primes",
   arXiv:2111.01374 (v5), https://arxiv.org/abs/2111.01374. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Game of Primes Cellular Automaton

This module formalizes the foundational definitions of Raghavendra N. Bhat's
"Game of Primes" (`arXiv:2111.01374v5`, Section 1, Rules 1–11):
boustrophedon (snake-like) arithmetic-progression grids, the Moore 8-neighborhood,
boundary and corner cells, dormant/excited state evolution, and immortal cells.

## Main declarations

- `Papers.arxiv_2111_01374.GopmGrid`: an $n \times n$ Game of Primes setup with starting value and
  step gap.
- `Papers.arxiv_2111_01374.ngopm`: the natural Game of Primes setup starting at `1` with gap `1`.
- `Papers.arxiv_2111_01374.snakeIndex`: the boustrophedon row-alternating linear index on
  `Fin n × Fin n`.
- `Papers.arxiv_2111_01374.mooreNeighbors`: the Moore (Chebyshev distance `1`) neighborhood on
  `Fin n × Fin n`.
- `Papers.arxiv_2111_01374.IsBoundaryCell`, `Papers.arxiv_2111_01374.IsCornerCell`: boundary and
  corner predicates on `Fin n × Fin n`.
- `Papers.arxiv_2111_01374.GopmGrid.step`, `Papers.arxiv_2111_01374.GopmGrid.state`: single-day
  transition and multi-day trajectory from the all-dormant initial state.
- `Papers.arxiv_2111_01374.GopmGrid.IsImmortal`: permanence of excitement once activated.

## Source correspondence

- `main.tex`, Section 1 (`Introduction`, lines 44–67, Rules 1–11).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_01374

/-- A Game of Primes (GOPM) grid setup consisting of a square dimension `dim`,
the top-left starting natural number `start`, and the arithmetic-progression step `gap`
(Section 1, Rules 1, 2, 11). -/
@[ext]
structure GopmGrid where
  /-- Side length $n$ of the $n \times n$ grid. -/
  dim : ℕ
  /-- Top-left starting number at row `0`, column `0`. -/
  start : ℕ
  /-- Common difference between consecutive entries along the snake ordering. -/
  gap : ℕ
  deriving DecidableEq, Repr

/-- The natural Game of Primes (NGOPM) setup of dimension `n`, starting at `1` with gap `1`
and containing consecutive natural numbers from `1` to `n^2` (Section 1, Rule 10). -/
@[expose] def ngopm (n : ℕ) : GopmGrid where
  dim := n
  start := 1
  gap := 1

@[simp]
lemma ngopm_dim (n : ℕ) : (ngopm n).dim = n := rfl

@[simp]
lemma ngopm_start (n : ℕ) : (ngopm n).start = 1 := rfl

@[simp]
lemma ngopm_gap (n : ℕ) : (ngopm n).gap = 1 := rfl

/-- Zero-based boustrophedon (snake-like) linear index of a cell `c = (row, col)` in an
`n × n` grid: even-indexed rows run left-to-right and odd-indexed rows run right-to-left
(Section 1, Rule 2). -/
def snakeIndex (n : ℕ) (c : Fin n × Fin n) : ℕ :=
  c.1.val * n + if Even c.1.val then c.2.val else n - 1 - c.2.val

lemma snakeIndex_def (n : ℕ) (c : Fin n × Fin n) :
    snakeIndex n c = c.1.val * n + if Even c.1.val then c.2.val else n - 1 - c.2.val := by
  unfold snakeIndex; rfl

@[simp]
lemma snakeIndex_even_row {n : ℕ} (c : Fin n × Fin n) (h : Even c.1.val) :
    snakeIndex n c = c.1.val * n + c.2.val := by
  simp [snakeIndex, h]

@[simp]
lemma snakeIndex_odd_row {n : ℕ} (c : Fin n × Fin n) (h : ¬ Even c.1.val) :
    snakeIndex n c = c.1.val * n + (n - 1 - c.2.val) := by
  simp [snakeIndex, h]

lemma snakeIndex_lt {n : ℕ} (c : Fin n × Fin n) : snakeIndex n c < n * n := by
  have hr : c.1.val < n := c.1.isLt
  have hc : c.2.val < n := c.2.isLt
  have hrow : c.1.val * n + n ≤ n * n := by
    have hmul : (c.1.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
    linarith
  unfold snakeIndex
  split_ifs <;> omega

lemma snakeIndex_div_dim {n : ℕ} (c : Fin n × Fin n) :
    snakeIndex n c / n = c.1.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 c.1)
  have hc : c.2.val < n := c.2.isLt
  unfold snakeIndex
  split_ifs with he
  · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, add_zero]
  · have hsub : n - 1 - c.2.val < n := by omega
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hsub, add_zero]

lemma snakeIndex_injective (n : ℕ) : Function.Injective (snakeIndex n) := by
  intro c₁ c₂ h
  have hr : c₁.1 = c₂.1 := by
    apply Fin.ext
    have h1 := snakeIndex_div_dim c₁
    have h2 := snakeIndex_div_dim c₂
    rw [h] at h1
    exact h1.symm.trans h2
  have h1 := snakeIndex_def n c₁
  have h2 := snakeIndex_def n c₂
  rw [hr] at h1
  have hc1 : c₁.2.val < n := c₁.2.isLt
  have hc2 : c₂.2.val < n := c₂.2.isLt
  have hc : c₁.2 = c₂.2 := by
    apply Fin.ext
    by_cases he : Even c₂.1.val <;> simp only [he, ↓reduceIte] at h1 h2 <;> omega
  exact Prod.ext hr hc

/-- The natural number placed at cell `c` of the GOPM grid `G` (Section 1, Rules 1, 2, 11). -/
def GopmGrid.val (G : GopmGrid) (c : Fin G.dim × Fin G.dim) : ℕ :=
  G.start + G.gap * snakeIndex G.dim c

lemma GopmGrid.val_def (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    G.val c = G.start + G.gap * snakeIndex G.dim c := by
  unfold GopmGrid.val; rfl

lemma GopmGrid.val_injective {G : GopmGrid} (hgap : 0 < G.gap) : Function.Injective G.val := by
  intro c₁ c₂ h
  rw [GopmGrid.val_def, GopmGrid.val_def] at h
  have hs : snakeIndex G.dim c₁ = snakeIndex G.dim c₂ :=
    Nat.eq_of_mul_eq_mul_left hgap (Nat.add_left_cancel h)
  exact snakeIndex_injective G.dim hs

@[simp]
lemma ngopm_val (n : ℕ) (c : Fin n × Fin n) :
    (ngopm n).val c = 1 + snakeIndex n c := by
  simp [GopmGrid.val]

lemma ngopm_val_pos {n : ℕ} (c : Fin n × Fin n) : 1 ≤ (ngopm n).val c := by
  simp

lemma ngopm_val_le_sq {n : ℕ} (c : Fin n × Fin n) : (ngopm n).val c ≤ n * n := by
  have h := snakeIndex_lt c
  simp only [ngopm_val]
  omega

lemma ngopm_val_injective (n : ℕ) : Function.Injective (ngopm n).val :=
  GopmGrid.val_injective (by simp)

/-- The Moore (8-cell Chebyshev distance `1`) neighborhood of cell `c` in an `n × n` grid:
all distinct cells `q ≠ c` whose row and column coordinates each differ from `c` by at most `1`. -/
def mooreNeighbors (n : ℕ) (c : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q ↦
    q ≠ c ∧ Int.natAbs ((q.1 : ℤ) - c.1) ≤ 1 ∧ Int.natAbs ((q.2 : ℤ) - c.2) ≤ 1

lemma mooreNeighbors_def (n : ℕ) (c : Fin n × Fin n) :
    mooreNeighbors n c = Finset.univ.filter fun q ↦
      q ≠ c ∧ Int.natAbs ((q.1 : ℤ) - c.1) ≤ 1 ∧ Int.natAbs ((q.2 : ℤ) - c.2) ≤ 1 := by
  unfold mooreNeighbors; rfl

@[simp]
lemma mem_mooreNeighbors_iff {n : ℕ} {c q : Fin n × Fin n} :
    q ∈ mooreNeighbors n c ↔
      q ≠ c ∧ Int.natAbs ((q.1 : ℤ) - c.1) ≤ 1 ∧ Int.natAbs ((q.2 : ℤ) - c.2) ≤ 1 := by
  simp [mooreNeighbors]

lemma notMem_mooreNeighbors_self {n : ℕ} (c : Fin n × Fin n) :
    c ∉ mooreNeighbors n c := by
  simp

lemma mem_mooreNeighbors_symm {n : ℕ} {c q : Fin n × Fin n} (h : q ∈ mooreNeighbors n c) :
    c ∈ mooreNeighbors n q := by
  rw [mem_mooreNeighbors_iff] at h ⊢
  rcases h with ⟨hne, hr, hc⟩
  exact ⟨hne.symm, by omega, by omega⟩

/-- A cell `c` in an `n × n` grid is a boundary element if it lies on the top row, bottom row,
leftmost column, or rightmost column (Section 1, Rule 9). -/
def IsBoundaryCell (n : ℕ) (c : Fin n × Fin n) : Prop :=
  c.1.val = 0 ∨ c.1.val + 1 = n ∨ c.2.val = 0 ∨ c.2.val + 1 = n

lemma isBoundaryCell_def (n : ℕ) (c : Fin n × Fin n) :
    IsBoundaryCell n c = (c.1.val = 0 ∨ c.1.val + 1 = n ∨ c.2.val = 0 ∨ c.2.val + 1 = n) := by
  unfold IsBoundaryCell; rfl

@[simp]
lemma isBoundaryCell_iff {n : ℕ} {c : Fin n × Fin n} :
    IsBoundaryCell n c ↔ c.1.val = 0 ∨ c.1.val + 1 = n ∨ c.2.val = 0 ∨ c.2.val + 1 = n := by
  rw [isBoundaryCell_def]

lemma not_isBoundaryCell_iff {n : ℕ} {c : Fin n × Fin n} :
    ¬ IsBoundaryCell n c ↔
      0 < c.1.val ∧ c.1.val + 1 < n ∧ 0 < c.2.val ∧ c.2.val + 1 < n := by
  have h1 := c.1.isLt
  have h2 := c.2.isLt
  rw [isBoundaryCell_iff]
  omega

/-- Decidability of `IsBoundaryCell`. -/
instance instDecidableIsBoundaryCell (n : ℕ) (c : Fin n × Fin n) :
    Decidable (IsBoundaryCell n c) :=
  decidable_of_iff (c.1.val = 0 ∨ c.1.val + 1 = n ∨ c.2.val = 0 ∨ c.2.val + 1 = n)
    isBoundaryCell_iff.symm

/-- A cell `c` in an `n × n` grid is a corner element if both its row and column lie at an
extreme (`0` or `n - 1`) (Section 1, Rule 9; Section 4, Theorem 4.3). -/
def IsCornerCell (n : ℕ) (c : Fin n × Fin n) : Prop :=
  (c.1.val = 0 ∨ c.1.val + 1 = n) ∧ (c.2.val = 0 ∨ c.2.val + 1 = n)

lemma isCornerCell_def (n : ℕ) (c : Fin n × Fin n) :
    IsCornerCell n c = ((c.1.val = 0 ∨ c.1.val + 1 = n) ∧ (c.2.val = 0 ∨ c.2.val + 1 = n)) := by
  unfold IsCornerCell; rfl

@[simp]
lemma isCornerCell_iff {n : ℕ} {c : Fin n × Fin n} :
    IsCornerCell n c ↔ (c.1.val = 0 ∨ c.1.val + 1 = n) ∧ (c.2.val = 0 ∨ c.2.val + 1 = n) := by
  rw [isCornerCell_def]

/-- Decidability of `IsCornerCell`. -/
instance instDecidableIsCornerCell (n : ℕ) (c : Fin n × Fin n) : Decidable (IsCornerCell n c) :=
  decidable_of_iff ((c.1.val = 0 ∨ c.1.val + 1 = n) ∧ (c.2.val = 0 ∨ c.2.val + 1 = n))
    isCornerCell_iff.symm

lemma IsCornerCell.isBoundaryCell {n : ℕ} {c : Fin n × Fin n} (h : IsCornerCell n c) :
    IsBoundaryCell n c := by
  rw [isCornerCell_iff] at h
  rw [isBoundaryCell_iff]
  rcases h with ⟨h1 | h1, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)

private def cornerAdjCoord (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨n - 2, by omega⟩

private lemma cornerAdjCoord_val_zero {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i.val = 0) :
    (cornerAdjCoord n hn i).val = 1 := by
  simp [cornerAdjCoord, hi]

private lemma cornerAdjCoord_val_last {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i.val + 1 = n) :
    (cornerAdjCoord n hn i).val = n - 2 := by
  have h0 : i.val ≠ 0 := by omega
  simp [cornerAdjCoord, h0]

/-- Every corner cell in an `n × n` grid with `2 ≤ n` has exactly `3` Moore neighbors
(Section 4, proof of Theorem 4.3). -/
theorem card_mooreNeighbors_of_isCornerCell {n : ℕ} (hn : 2 ≤ n) {c : Fin n × Fin n}
    (hc : IsCornerCell n c) : (mooreNeighbors n c).card = 3 := by
  rw [isCornerCell_iff] at hc
  let r' : Fin n := cornerAdjCoord n hn c.1
  let c' : Fin n := cornerAdjCoord n hn c.2
  let L : List (Fin n × Fin n) := [(c.1, c'), (r', c.2), (r', c')]
  have hr'_ne : r'.val ≠ c.1.val ∧ Int.natAbs ((r' : ℤ) - c.1) = 1 := by
    rcases hc.1 with hr | hr
    · have hv := cornerAdjCoord_val_zero hn hr; exact ⟨by omega, by omega⟩
    · have hv := cornerAdjCoord_val_last hn hr; exact ⟨by omega, by omega⟩
  have hc'_ne : c'.val ≠ c.2.val ∧ Int.natAbs ((c' : ℤ) - c.2) = 1 := by
    rcases hc.2 with hcol | hcol
    · have hv := cornerAdjCoord_val_zero hn hcol; exact ⟨by omega, by omega⟩
    · have hv := cornerAdjCoord_val_last hn hcol; exact ⟨by omega, by omega⟩
  have hnodup : L.Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_nil⟩
    · intro hp
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff] at hp
      rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hr'_ne.1 h1.symm
    · intro hp
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff] at hp
      exact hc'_ne.1 hp.2.symm
    · simp
  have hset : mooreNeighbors n c = L.toFinset := by
    ext q
    rw [mem_mooreNeighbors_iff, List.mem_toFinset]
    simp only [L, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    constructor
    · rintro ⟨hne, hqr, hqc⟩
      have hqr' : q.1.val = c.1.val ∨ q.1.val = r'.val := by
        rcases hc.1 with hr | hr
        · have hv := cornerAdjCoord_val_zero hn hr; omega
        · have hv := cornerAdjCoord_val_last hn hr; omega
      have hqc' : q.2.val = c.2.val ∨ q.2.val = c'.val := by
        rcases hc.2 with hcol | hcol
        · have hv := cornerAdjCoord_val_zero hn hcol; omega
        · have hv := cornerAdjCoord_val_last hn hcol; omega
      rcases hqr' with h1 | h1 <;> rcases hqc' with h2 | h2
      · exfalso; exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨fun heq ↦ hc'_ne.1 ?_, by omega, by omega⟩
        have hv := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
        omega
      · refine ⟨fun heq ↦ hr'_ne.1 ?_, by omega, by omega⟩
        have hv := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
      · refine ⟨fun heq ↦ hr'_ne.1 ?_, by omega, by omega⟩
        have hv := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
  rw [hset, List.toFinset_card_of_nodup hnodup]
  rfl

/-- Every non-boundary cell in an `n × n` grid has exactly `8` Moore neighbors
(Section 4, proof of Theorem 4.4). -/
theorem card_mooreNeighbors_of_not_isBoundaryCell {n : ℕ} {c : Fin n × Fin n}
    (hc : ¬ IsBoundaryCell n c) : (mooreNeighbors n c).card = 8 := by
  have hb := not_isBoundaryCell_iff.mp hc
  let r0 : Fin n := ⟨c.1.val - 1, by omega⟩
  let r2 : Fin n := ⟨c.1.val + 1, by omega⟩
  let c0 : Fin n := ⟨c.2.val - 1, by omega⟩
  let c2 : Fin n := ⟨c.2.val + 1, by omega⟩
  let L : List (Fin n × Fin n) :=
    [(r0, c0), (r0, c.2), (r0, c2), (c.1, c0), (c.1, c2), (r2, c0), (r2, c.2), (r2, c2)]
  have hnodup : L.Nodup := by
    have hinj : Function.Injective (fun p : Fin n × Fin n ↦ (p.1.val, p.2.val)) := by
      intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
    rw [← List.nodup_map_iff hinj]
    simp only [L, List.map_cons, List.map_nil, r0, r2, c0, c2]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, Prod.mk.injEq, not_or, not_and]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> intro <;> omega
  have hset : mooreNeighbors n c = L.toFinset := by
    ext q
    rw [mem_mooreNeighbors_iff, List.mem_toFinset]
    simp only [L, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
    dsimp [r0, r2, c0, c2]
    constructor
    · rintro ⟨hne, hqr, hqc⟩
      have h1 : q.1.val = c.1.val - 1 ∨ q.1.val = c.1.val ∨ q.1.val = c.1.val + 1 := by omega
      have h2 : q.2.val = c.2.val - 1 ∨ q.2.val = c.2.val ∨ q.2.val = c.2.val + 1 := by omega
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exfalso; exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))))
    · intro hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        refine ⟨fun heq ↦ ?_, by omega, by omega⟩ <;>
        [have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq;
         have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq;
         have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq;
         have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq;
         have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq;
         have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq;
         have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq;
         have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq] <;>
        omega
  rw [hset, List.toFinset_card_of_nodup hnodup]
  rfl

/-- State configuration of an `n × n` GOPM grid, assigning `true` (Excited) or `false` (Dormant)
to each cell (Section 1, Rule 3). -/
abbrev GridState (n : ℕ) := Fin n × Fin n → Bool

/-- Day `0` configuration of an `n × n` GOPM grid, in which every cell is dormant
(Section 1, Rule 7). -/
def initialState (n : ℕ) : GridState n := fun _ ↦ false

@[simp]
lemma initialState_apply (n : ℕ) (c : Fin n × Fin n) : initialState n c = false := by
  unfold initialState; rfl

/-- The Moore neighbors of `c` in `G` whose grid entry is prime (Section 1, Rule 4;
Section 3, Axiom 3.2). -/
def GopmGrid.primeNeighbors (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    Finset (Fin G.dim × Fin G.dim) :=
  (mooreNeighbors G.dim c).filter fun q ↦ (G.val q).Prime

/-- Number of Moore neighbors of `c` in `G` whose grid entry is prime. -/
def GopmGrid.primeNeighborCount (G : GopmGrid) (c : Fin G.dim × Fin G.dim) : ℕ :=
  (G.primeNeighbors c).card

lemma GopmGrid.primeNeighborCount_def (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    G.primeNeighborCount c = (G.primeNeighbors c).card := by
  unfold GopmGrid.primeNeighborCount; rfl

@[simp]
lemma GopmGrid.mem_primeNeighbors_iff (G : GopmGrid) (c q : Fin G.dim × Fin G.dim) :
    q ∈ G.primeNeighbors c ↔ q ∈ mooreNeighbors G.dim c ∧ (G.val q).Prime := by
  simp [GopmGrid.primeNeighbors]

lemma GopmGrid.primeNeighborCount_le_card_mooreNeighbors (G : GopmGrid)
    (c : Fin G.dim × Fin G.dim) :
    G.primeNeighborCount c ≤ (mooreNeighbors G.dim c).card :=
  Finset.card_filter_le _ _

/-- The Moore neighbors of `c` in `G` that are either prime or excited in state `s`
(Section 1, Rules 4–6). -/
def GopmGrid.enablerNeighbors (G : GopmGrid) (s : GridState G.dim)
    (c : Fin G.dim × Fin G.dim) : Finset (Fin G.dim × Fin G.dim) :=
  (mooreNeighbors G.dim c).filter fun q ↦ (G.val q).Prime ∨ s q = true

/-- Number of Moore neighbors of `c` in `G` that are prime and/or excited in state `s`
(Section 1, Rules 4–6). -/
def GopmGrid.enablerCount (G : GopmGrid) (s : GridState G.dim)
    (c : Fin G.dim × Fin G.dim) : ℕ :=
  (G.enablerNeighbors s c).card

lemma GopmGrid.enablerCount_def (G : GopmGrid) (s : GridState G.dim)
    (c : Fin G.dim × Fin G.dim) :
    G.enablerCount s c = (G.enablerNeighbors s c).card := by
  unfold GopmGrid.enablerCount; rfl

@[simp]
lemma GopmGrid.mem_enablerNeighbors_iff (G : GopmGrid) (s : GridState G.dim)
    (c q : Fin G.dim × Fin G.dim) :
    q ∈ G.enablerNeighbors s c ↔ q ∈ mooreNeighbors G.dim c ∧ ((G.val q).Prime ∨ s q = true) := by
  simp [GopmGrid.enablerNeighbors]

lemma GopmGrid.primeNeighbors_subset_enablerNeighbors (G : GopmGrid) (s : GridState G.dim)
    (c : Fin G.dim × Fin G.dim) :
    G.primeNeighbors c ⊆ G.enablerNeighbors s c := by
  intro q hq
  rw [G.mem_primeNeighbors_iff] at hq
  rw [G.mem_enablerNeighbors_iff]
  exact ⟨hq.1, Or.inl hq.2⟩

lemma GopmGrid.primeNeighborCount_le_enablerCount (G : GopmGrid) (s : GridState G.dim)
    (c : Fin G.dim × Fin G.dim) :
    G.primeNeighborCount c ≤ G.enablerCount s c :=
  Finset.card_le_card (G.primeNeighbors_subset_enablerNeighbors s c)

lemma GopmGrid.enablerCount_le_card_mooreNeighbors (G : GopmGrid) (s : GridState G.dim)
    (c : Fin G.dim × Fin G.dim) :
    G.enablerCount s c ≤ (mooreNeighbors G.dim c).card :=
  Finset.card_filter_le _ _

@[simp]
lemma GopmGrid.enablerNeighbors_initialState (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    G.enablerNeighbors (initialState G.dim) c = G.primeNeighbors c := by
  ext q
  simp

@[simp]
lemma GopmGrid.enablerCount_initialState (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    G.enablerCount (initialState G.dim) c = G.primeNeighborCount c := by
  simp [GopmGrid.enablerCount, GopmGrid.primeNeighborCount]

/-- One-day cellular-automaton transition operator for `G` (Section 1, Rules 4–7):
- A dormant cell becomes excited iff it has at least `3` prime/excited neighbors (Rule 4).
- An excited cell stays excited iff it has `1`, `2`, or `3` prime/excited neighbors; it becomes
  dormant if it has `≥ 4` (overcrowding, Rule 5) or `0` (loneliness, Rule 6). -/
def GopmGrid.step (G : GopmGrid) (s : GridState G.dim) : GridState G.dim :=
  fun c ↦
    if s c = false then
      decide (3 ≤ G.enablerCount s c)
    else
      decide (1 ≤ G.enablerCount s c ∧ G.enablerCount s c ≤ 3)

lemma GopmGrid.step_apply (G : GopmGrid) (s : GridState G.dim) (c : Fin G.dim × Fin G.dim) :
    G.step s c =
      if s c = false then decide (3 ≤ G.enablerCount s c)
      else decide (1 ≤ G.enablerCount s c ∧ G.enablerCount s c ≤ 3) := by
  unfold GopmGrid.step; rfl

lemma GopmGrid.step_dormant_iff (G : GopmGrid) {s : GridState G.dim} {c : Fin G.dim × Fin G.dim}
    (hc : s c = false) :
    G.step s c = true ↔ 3 ≤ G.enablerCount s c := by
  simp [GopmGrid.step, hc]

lemma GopmGrid.step_excited_iff (G : GopmGrid) {s : GridState G.dim} {c : Fin G.dim × Fin G.dim}
    (hc : s c = true) :
    G.step s c = true ↔ 1 ≤ G.enablerCount s c ∧ G.enablerCount s c ≤ 3 := by
  simp [GopmGrid.step, hc]

@[simp]
lemma GopmGrid.step_initialState_apply (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    G.step (initialState G.dim) c = decide (3 ≤ G.primeNeighborCount c) := by
  simp [GopmGrid.step]

/-- State of the GOPM grid `G` on day `t`, obtained by iterating `G.step` `t` times from
`initialState G.dim` (Section 1, Rule 7). -/
def GopmGrid.state (G : GopmGrid) (t : ℕ) : GridState G.dim :=
  G.step^[t] (initialState G.dim)

lemma GopmGrid.state_def (G : GopmGrid) (t : ℕ) :
    G.state t = G.step^[t] (initialState G.dim) := by
  unfold GopmGrid.state; rfl

@[simp]
lemma GopmGrid.state_zero (G : GopmGrid) : G.state 0 = initialState G.dim := by
  unfold GopmGrid.state; rfl

@[simp]
lemma GopmGrid.state_succ (G : GopmGrid) (t : ℕ) : G.state (t + 1) = G.step (G.state t) := by
  simp [GopmGrid.state, Function.iterate_succ_apply']

lemma GopmGrid.state_add (G : GopmGrid) (t k : ℕ) : G.state (t + k) = G.step^[k] (G.state t) := by
  simp [GopmGrid.state, Nat.add_comm t k, Function.iterate_add_apply]

@[simp]
lemma GopmGrid.state_one_apply (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    G.state 1 c = decide (3 ≤ G.primeNeighborCount c) := by
  simp [GopmGrid.state, GopmGrid.step]

/-- Cell `c` is immortal in `G` if once it becomes excited on some day `t₀`, it remains excited
on every subsequent day `t ≥ t₀` (Section 1, Rule 8). -/
def GopmGrid.IsImmortal (G : GopmGrid) (c : Fin G.dim × Fin G.dim) : Prop :=
  ∀ t₀ t : ℕ, t₀ ≤ t → G.state t₀ c = true → G.state t c = true

lemma GopmGrid.isImmortal_def (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    G.IsImmortal c = ∀ t₀ t : ℕ, t₀ ≤ t → G.state t₀ c = true → G.state t c = true := by
  unfold GopmGrid.IsImmortal; rfl

end Papers.arxiv_2111_01374
