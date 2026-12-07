module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Adi Shraibman, "Larger
   Corner-Free Sets from Better NOF Exactly-$N$ Protocols", arXiv:2102.00421,
   https://arxiv.org/abs/2102.00421. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.FractionalSetCover
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid-Shift Covering of $[N] \times [N]$ via Greedy Fractional Set Cover

This module formalizes the planar grid-shift set-cover reduction used in the proof of
Proposition 2.1 (`\label{smear}`) of Linial and Shraibman (`arXiv:2102.00421v2`), under standard
Lean axioms:

1. **Integer grid square and shift boxes (`Papers.«arxiv-2102.00421»`)**:
   `gridSquare N = [1, N] × [1, N] ⊆ ℤ × ℤ`, the candidate shift box
   `shiftBox N = [-N, N] × [-N, N]`, and the interior active shift box
   `activeShiftBox N = [-(N - 1), N - 1] × [-(N - 1), N - 1]`.
2. **Clipped shifted grid sets and exact shift-multiplicity counting**:
   `shiftedGridSet N S Δ = (S + Δ) ∩ ([1, N] × [1, N])`, boundary vanishing
   `shiftedGridSet_eq_empty_of_notMem_activeShiftBox` (explaining why boundary shifts `|Δ_i| = N`
   contribute empty intersections), and the exact identity
   `card_activeShiftBox_covering_eq` / `card_shiftBox_covering_eq` proving that every point
   `p ∈ [1, N]^2` belongs to `(S + Δ) ∩ [1, N]^2` for `#S` shifts `Δ`.
3. **Fractional cover weights and computable greedy shift cover**:
   lexicographically indexed shift family `gridShiftFamily N S` on
   `Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)`, computable greedy shift selection
   `greedyGridShiftCover N S ⊆ shiftBox N`, fractional cost bound
   `minFractionalSetCoverCost ≤ 4 N^2 / #S`, the concrete `1/10`-density bounds
   `minFractionalSetCoverCost ≤ 40` and `#(greedyGridShiftCover N S) ≤ 80 * log_2 N`, the general
   `α`-density bound `#(greedyGridShiftCover N S) ≤ (8 / α) * log_2 N` for `N ≥ 2`, and the
   unified `N ≥ 1` shift-cover existence theorem `exists_gridShiftCover_le`.

## Main declarations

* `Papers.«arxiv-2102.00421».gridSquare`, `Papers.«arxiv-2102.00421».shiftBox`,
  `Papers.«arxiv-2102.00421».activeShiftBox`.
* `Papers.«arxiv-2102.00421».shiftedGridSet`,
  `Papers.«arxiv-2102.00421».mem_shiftedGridSet_iff_exists_add`,
  `Papers.«arxiv-2102.00421».shiftedGridSet_eq_empty_of_notMem_activeShiftBox`,
  `Papers.«arxiv-2102.00421».card_activeShiftBox_covering_eq`,
  `Papers.«arxiv-2102.00421».card_shiftBox_covering_eq`.
* `Papers.«arxiv-2102.00421».shiftOfFinIdx`, `Papers.«arxiv-2102.00421».gridShiftFamily`,
  `Papers.«arxiv-2102.00421».gridShiftWeight`, `Papers.«arxiv-2102.00421».greedyGridShiftCover`.
* `Papers.«arxiv-2102.00421».isFractionalSetCoverOn_gridShiftWeight`,
  `Papers.«arxiv-2102.00421».minFractionalSetCoverCost_gridShiftFamily_le`,
  `Papers.«arxiv-2102.00421».minFractionalSetCoverCost_gridShiftFamily_le_forty`,
  `Papers.«arxiv-2102.00421».card_greedyGridShiftCover_le_eighty_logb`,
  `Papers.«arxiv-2102.00421».greedyGridShiftCover_spec_of_density`,
  `Papers.«arxiv-2102.00421».exists_gridShiftCover_le`.

## Source correspondence

Corresponds to `shraibman2021.tex` (`arXiv:2102.00421v2`), proof of
Proposition `\label{smear}` (lines 474–498):
* Lines 475–481: shift covering family $F$ such that $\bigcup_{\Delta \in F} (S + \Delta) \supseteq
  [N] \times [N]$, i.e., $(x - \Delta_1, y - \Delta_2) \in S$.
* Lines 483–492: fractional set cover $c^*(\mathcal{X})$ and Lovász's greedy bound
  $c(\mathcal{X}) \le \log_2(|\Omega|) \cdot c^*(\mathcal{X})$ (imported from
  `PaperLib.Optimization.Combinatorial.FractionalSetCover`).
* Lines 494–498: $\Omega = [N] \times [N]$, $\mathcal{X} = \{(S + \Delta) \cap ([N] \times [N]) \mid
  \Delta \in [-N, N] \times [-N, N]\}$, fractional cost $c^*(\mathcal{X}) \le 40$ when
  $|S| \ge N^2 / 10$, and greedy cover bound $c(\mathcal{X}) \le 80 \log_2 N$ (and general
  $(8 / \alpha) \log_2 N$ for $|S| \ge \alpha N^2$).

## Formalization notes

Line 476 writes $\Delta \in [N] \times [N]$ informally before line 495 specifies the signed shift
domain $\Delta \in [-N, N] \times [-N, N]$; negative shifts are necessary (e.g., when $S$ lies in
the upper-right quadrant and $(1, 1) \in [N] \times [N]$ must be covered). Moreover, for
$S \subseteq [N] \times [N]$, every nonempty clipped shift $(S + \Delta) \cap ([N] \times [N])$
actually satisfies $\Delta \in [-(N - 1), N - 1]^2 \subseteq [-N, N]^2$ of cardinality
$(2N - 1)^2 \le 4N^2$, so assigning weight $10 / N^2$ to active shifts (and $0$ to the empty
boundary shifts $|\Delta_i| = N$) gives total weight $(2N - 1)^2 \cdot 10 / N^2 \le 40$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2102_00421

/-! ### 1. Planar grid square and signed shift boxes -/

/-- Discrete planar grid `[1, N] × [1, N]` inside `ℤ × ℤ`. -/
def gridSquare (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N

lemma gridSquare_def (N : ℕ) :
    gridSquare N = Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N := by
  rfl

@[simp, grind =]
lemma mem_gridSquare {N : ℕ} {p : ℤ × ℤ} :
    p ∈ gridSquare N ↔ (1 ≤ p.1 ∧ p.1 ≤ (N : ℤ)) ∧ (1 ≤ p.2 ∧ p.2 ≤ (N : ℤ)) := by
  simp [gridSquare_def]

/-- `#(gridSquare N) = N ^ 2` for every `N : ℕ`. -/
@[simp, grind =]
theorem card_gridSquare (N : ℕ) : #(gridSquare N) = N ^ 2 := by
  rw [gridSquare_def, Finset.card_product, Int.card_Icc]
  have hlen : ((N : ℤ) + 1 - 1).toNat = N := by omega
  rw [hlen, sq]

/-- `gridSquare N` is nonempty whenever `1 ≤ N`. -/
theorem gridSquare_nonempty {N : ℕ} (hN : 1 ≤ N) : (gridSquare N).Nonempty := by
  refine ⟨((1 : ℤ), (1 : ℤ)), ?_⟩
  rw [mem_gridSquare]
  omega

/-- Signed shift box `[-N, N] × [-N, N]` inside `ℤ × ℤ`. -/
def shiftBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

lemma shiftBox_def (N : ℕ) :
    shiftBox N = Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N := by
  rfl

@[simp, grind =]
lemma mem_shiftBox {N : ℕ} {Δ : ℤ × ℤ} :
    Δ ∈ shiftBox N ↔ (-(N : ℤ) ≤ Δ.1 ∧ Δ.1 ≤ (N : ℤ)) ∧ (-(N : ℤ) ≤ Δ.2 ∧ Δ.2 ≤ (N : ℤ)) := by
  simp [shiftBox_def]

/-- `#(shiftBox N) = (2 * N + 1) ^ 2` for every `N : ℕ`. -/
@[simp, grind =]
theorem card_shiftBox (N : ℕ) : #(shiftBox N) = (2 * N + 1) ^ 2 := by
  rw [shiftBox_def, Finset.card_product, Int.card_Icc]
  have hlen : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hlen, sq]

/-- Interior active shift box `[1 - N, N - 1] × [1 - N, N - 1]` containing all differences of
points in `gridSquare N`. -/
def activeShiftBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1) ×ˢ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)

lemma activeShiftBox_def (N : ℕ) :
    activeShiftBox N =
      Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1) ×ˢ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1) := by
  rfl

@[simp, grind =]
lemma mem_activeShiftBox {N : ℕ} {Δ : ℤ × ℤ} :
    Δ ∈ activeShiftBox N ↔
      (1 - (N : ℤ) ≤ Δ.1 ∧ Δ.1 ≤ (N : ℤ) - 1) ∧
      (1 - (N : ℤ) ≤ Δ.2 ∧ Δ.2 ≤ (N : ℤ) - 1) := by
  simp [activeShiftBox_def]

/-- Every active shift in `[1 - N, N - 1]^2` lies in `[-N, N]^2`. -/
theorem activeShiftBox_subset_shiftBox (N : ℕ) : activeShiftBox N ⊆ shiftBox N := by
  intro Δ hΔ
  rw [mem_activeShiftBox] at hΔ
  rw [mem_shiftBox]
  omega

/-- For `1 ≤ N`, `#(activeShiftBox N) = (2 * N - 1) ^ 2`. -/
theorem card_activeShiftBox {N : ℕ} (hN : 1 ≤ N) : #(activeShiftBox N) = (2 * N - 1) ^ 2 := by
  rw [activeShiftBox_def, Finset.card_product, Int.card_Icc]
  have hlen : ((N : ℤ) - 1 + 1 - (1 - (N : ℤ))).toNat = 2 * N - 1 := by omega
  rw [hlen, sq]

/-- For `1 ≤ N`, `#(activeShiftBox N) ≤ 4 * N ^ 2`. -/
theorem card_activeShiftBox_le_four_mul_sq {N : ℕ} (hN : 1 ≤ N) :
    #(activeShiftBox N) ≤ 4 * N ^ 2 := by
  rw [card_activeShiftBox hN]
  have hle : 2 * N - 1 ≤ 2 * N := Nat.sub_le (2 * N) 1
  calc
    (2 * N - 1) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 4 * N ^ 2 := by ring

/-! ### 2. Clipped shifted grid sets and exact shift-multiplicity counting -/

/-- Clipped translated set `(S + Δ) ∩ ([1, N] × [1, N])`, consisting of all `p ∈ gridSquare N`
such that `(p.1 - Δ.1, p.2 - Δ.2) ∈ S`. -/
def shiftedGridSet (N : ℕ) (S : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (gridSquare N).filter fun p ↦ (p.1 - Δ.1, p.2 - Δ.2) ∈ S

lemma shiftedGridSet_def (N : ℕ) (S : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    shiftedGridSet N S Δ = (gridSquare N).filter fun p ↦ (p.1 - Δ.1, p.2 - Δ.2) ∈ S := by
  rfl

@[simp, grind =]
lemma mem_shiftedGridSet {N : ℕ} {S : Finset (ℤ × ℤ)} {Δ p : ℤ × ℤ} :
    p ∈ shiftedGridSet N S Δ ↔ p ∈ gridSquare N ∧ (p.1 - Δ.1, p.2 - Δ.2) ∈ S := by
  simp [shiftedGridSet_def]

/-- Additive characterization of `(S + Δ) ∩ ([1, N] × [1, N])`. -/
theorem mem_shiftedGridSet_iff_exists_add {N : ℕ} {S : Finset (ℤ × ℤ)} {Δ p : ℤ × ℤ} :
    p ∈ shiftedGridSet N S Δ ↔
      p ∈ gridSquare N ∧ ∃ s ∈ S, s.1 + Δ.1 = p.1 ∧ s.2 + Δ.2 = p.2 := by
  rw [mem_shiftedGridSet]
  refine and_congr_right fun _ ↦ ⟨fun hmem ↦ ?_, ?_⟩
  · exact ⟨(p.1 - Δ.1, p.2 - Δ.2), hmem, sub_add_cancel p.1 Δ.1, sub_add_cancel p.2 Δ.2⟩
  · rintro ⟨⟨s₁, s₂⟩, hs, hx, hy⟩
    have h1 : p.1 - Δ.1 = s₁ := by omega
    have h2 : p.2 - Δ.2 = s₂ := by omega
    rwa [h1, h2]

theorem shiftedGridSet_subset_gridSquare (N : ℕ) (S : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    shiftedGridSet N S Δ ⊆ gridSquare N := by
  rw [shiftedGridSet_def]
  exact Finset.filter_subset _ _

/-- **Boundary shift vanishing**: if `S ⊆ gridSquare N` and `Δ ∉ activeShiftBox N` (in particular,
if `|Δ.1| = N` or `|Δ.2| = N`), then `shiftedGridSet N S Δ = ∅`. -/
theorem shiftedGridSet_eq_empty_of_notMem_activeShiftBox {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ gridSquare N) {Δ : ℤ × ℤ} (hΔ : Δ ∉ activeShiftBox N) :
    shiftedGridSet N S Δ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases mem_shiftedGridSet.mp hp with ⟨hpG, hsS⟩
  have hsG := hS hsS
  rw [mem_gridSquare] at hpG hsG
  refine hΔ ?_
  rw [mem_activeShiftBox]
  omega

/-- **Exact active-shift multiplicity**: for any `S ⊆ gridSquare N` and any point
`p ∈ gridSquare N`, the number of shifts `Δ ∈ activeShiftBox N` covering `p` equals `#S`. -/
theorem card_activeShiftBox_covering_eq {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ gridSquare N) {p : ℤ × ℤ} (hp : p ∈ gridSquare N) :
    #((activeShiftBox N).filter fun Δ ↦ p ∈ shiftedGridSet N S Δ) = #S := by
  let φ : ℤ × ℤ → ℤ × ℤ := fun s ↦ (p.1 - s.1, p.2 - s.2)
  have himg : S.image φ = (activeShiftBox N).filter fun Δ ↦ p ∈ shiftedGridSet N S Δ := by
    ext Δ
    simp only [Finset.mem_image, Finset.mem_filter, mem_shiftedGridSet, φ]
    constructor
    · rintro ⟨s, hsS, rfl⟩
      have hsG := hS hsS
      rw [mem_gridSquare] at hp hsG
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · rw [mem_activeShiftBox]
        omega
      · rw [mem_gridSquare]
        exact hp
      · have hsub : (p.1 - (p.1 - s.1), p.2 - (p.2 - s.2)) = s :=
          Prod.ext (by omega) (by omega)
        rwa [hsub]
    · rintro ⟨_, ⟨_, hsubS⟩⟩
      refine ⟨(p.1 - Δ.1, p.2 - Δ.2), hsubS, ?_⟩
      exact Prod.ext (by omega) (by omega)
  have hinj : Set.InjOn φ (S : Set (ℤ × ℤ)) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [φ, Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- **Exact full-box shift multiplicity**: for any `S ⊆ gridSquare N` and any `p ∈ gridSquare N`,
the number of shifts `Δ ∈ shiftBox N` covering `p` also equals `#S`. -/
theorem card_shiftBox_covering_eq {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ gridSquare N) {p : ℤ × ℤ} (hp : p ∈ gridSquare N) :
    #((shiftBox N).filter fun Δ ↦ p ∈ shiftedGridSet N S Δ) = #S := by
  have hsame :
      ((shiftBox N).filter fun Δ ↦ p ∈ shiftedGridSet N S Δ) =
        ((activeShiftBox N).filter fun Δ ↦ p ∈ shiftedGridSet N S Δ) := by
    ext Δ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hpΔ⟩
      refine ⟨?_, hpΔ⟩
      by_contra hnot
      rw [shiftedGridSet_eq_empty_of_notMem_activeShiftBox hS hnot] at hpΔ
      exact Finset.notMem_empty p hpΔ
    · rintro ⟨hact, hpΔ⟩
      exact ⟨activeShiftBox_subset_shiftBox N hact, hpΔ⟩
  rw [hsame, card_activeShiftBox_covering_eq hS hp]

/-! ### 3. Lexicographically indexed shift family, fractional cover, and greedy bound -/

/-- Canonical embedding from `Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)` onto `shiftBox N`. -/
def shiftOfFinIdx (N : ℕ) : (Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)) ↪ ℤ × ℤ where
  toFun idx := (((ofLex idx).1 : ℤ) - (N : ℤ), ((ofLex idx).2 : ℤ) - (N : ℤ))
  inj' i j hij := by
    simp only [Prod.mk.injEq] at hij
    have h1 : (ofLex i).1 = (ofLex j).1 := Fin.ext (by omega)
    have h2 : (ofLex i).2 = (ofLex j).2 := Fin.ext (by omega)
    exact (ofLex.injective (Prod.ext h1 h2))

@[simp, grind =]
lemma shiftOfFinIdx_apply (N : ℕ) (idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)) :
    shiftOfFinIdx N idx = (((ofLex idx).1 : ℤ) - (N : ℤ), ((ofLex idx).2 : ℤ) - (N : ℤ)) := by
  rfl

/-- `shiftOfFinIdx N` maps `Finset.univ` bijectively onto `shiftBox N`. -/
theorem map_shiftOfFinIdx_univ (N : ℕ) :
    (Finset.univ : Finset (Fin (2 * N + 1) ×ₗ Fin (2 * N + 1))).map (shiftOfFinIdx N) =
      shiftBox N := by
  ext ⟨dx, dy⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and, shiftOfFinIdx_apply, mem_shiftBox,
    Prod.mk.injEq]
  constructor
  · rintro ⟨idx, rfl, rfl⟩
    have hx := (ofLex idx).1.isLt
    have hy := (ofLex idx).2.isLt
    omega
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    let ix : Fin (2 * N + 1) := ⟨(dx + (N : ℤ)).toNat, by omega⟩
    let iy : Fin (2 * N + 1) := ⟨(dy + (N : ℤ)).toNat, by omega⟩
    refine ⟨toLex (ix, iy), ?_, ?_⟩
    · simp only [ofLex_toLex, ix]
      omega
    · simp only [ofLex_toLex, iy]
      omega

/-- Indexed shift-set family `idx ↦ (S + Δ_idx) ∩ ([1, N] × [1, N])` over
`Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)`. -/
def gridShiftFamily (N : ℕ) (S : Finset (ℤ × ℤ))
    (idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)) : Finset (ℤ × ℤ) :=
  shiftedGridSet N S (shiftOfFinIdx N idx)

lemma gridShiftFamily_def (N : ℕ) (S : Finset (ℤ × ℤ)) :
    gridShiftFamily N S = fun idx ↦ shiftedGridSet N S (shiftOfFinIdx N idx) := by
  rfl

@[simp, grind =]
lemma gridShiftFamily_apply (N : ℕ) (S : Finset (ℤ × ℤ))
    (idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)) :
    gridShiftFamily N S idx = shiftedGridSet N S (shiftOfFinIdx N idx) := by
  rfl

/-- Canonical fractional weight vector assigning `1 / #S` to each active shift in
`[1 - N, N - 1]^2` and `0` to boundary shifts `|Δ_i| = N`. -/
noncomputable def gridShiftWeight (N : ℕ) (S : Finset (ℤ × ℤ))
    (idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)) : ℝ :=
  if shiftOfFinIdx N idx ∈ activeShiftBox N then (1 : ℝ) / (#S : ℝ) else 0

lemma gridShiftWeight_def (N : ℕ) (S : Finset (ℤ × ℤ)) :
    gridShiftWeight N S =
      fun idx ↦ if shiftOfFinIdx N idx ∈ activeShiftBox N then (1 : ℝ) / (#S : ℝ) else 0 := by
  rfl

@[simp, grind =]
lemma gridShiftWeight_apply (N : ℕ) (S : Finset (ℤ × ℤ))
    (idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1)) :
    gridShiftWeight N S idx =
      if shiftOfFinIdx N idx ∈ activeShiftBox N then (1 : ℝ) / (#S : ℝ) else 0 := by
  rfl

/-- Computable greedy shift cover `F ⊆ shiftBox N` produced by running
`Optimization.greedySetCover` on `gridSquare N` and `gridShiftFamily N S`. -/
def greedyGridShiftCover (N : ℕ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (Optimization.greedySetCover (gridSquare N) (gridShiftFamily N S)).map (shiftOfFinIdx N)

lemma greedyGridShiftCover_def (N : ℕ) (S : Finset (ℤ × ℤ)) :
    greedyGridShiftCover N S =
      (Optimization.greedySetCover (gridSquare N) (gridShiftFamily N S)).map (shiftOfFinIdx N) := by
  rfl

theorem greedyGridShiftCover_subset_shiftBox (N : ℕ) (S : Finset (ℤ × ℤ)) :
    greedyGridShiftCover N S ⊆ shiftBox N := by
  rw [greedyGridShiftCover_def, ← map_shiftOfFinIdx_univ N]
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

private lemma card_univ_filter_activeShiftBox (N : ℕ) :
    #(Finset.univ.filter fun idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1) ↦
        shiftOfFinIdx N idx ∈ activeShiftBox N) = #(activeShiftBox N) := by
  have himg :
      (Finset.univ.filter fun idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1) ↦
          shiftOfFinIdx N idx ∈ activeShiftBox N).map (shiftOfFinIdx N) =
        activeShiftBox N := by
    ext Δ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, hmem, rfl⟩
      exact hmem
    · intro hact
      have hshift : Δ ∈ shiftBox N := activeShiftBox_subset_shiftBox N hact
      rw [← map_shiftOfFinIdx_univ N, Finset.mem_map] at hshift
      rcases hshift with ⟨idx, _, hidx⟩
      exact ⟨idx, hidx ▸ hact, hidx⟩
  exact (Finset.card_map (shiftOfFinIdx N)).symm.trans (congrArg Finset.card himg)

/-- Whenever `S ⊆ gridSquare N` is nonempty, `gridShiftWeight N S` is a valid fractional set cover
of `gridSquare N` for `gridShiftFamily N S`. -/
theorem isFractionalSetCoverOn_gridShiftWeight {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ gridSquare N) (hne : S.Nonempty) :
    Optimization.IsFractionalSetCoverOn (gridSquare N) (gridShiftFamily N S)
      (gridShiftWeight N S) := by
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  rw [Optimization.isFractionalSetCoverOn_iff]
  refine ⟨fun idx ↦ ?_, fun p hp ↦ ?_⟩
  · rw [gridShiftWeight_apply]
    split_ifs
    · positivity
    · norm_num
  · have hsum_eq :
        (∑ idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1),
            if p ∈ gridShiftFamily N S idx then gridShiftWeight N S idx else 0) =
          (#((activeShiftBox N).filter fun Δ ↦ p ∈ shiftedGridSet N S Δ) : ℝ) *
            ((1 : ℝ) / (#S : ℝ)) := by
      have hrew :
          (∑ idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1),
              if p ∈ gridShiftFamily N S idx then gridShiftWeight N S idx else 0) =
            ∑ idx ∈ Finset.univ.filter (fun idx ↦
                shiftOfFinIdx N idx ∈ activeShiftBox N ∧
                p ∈ shiftedGridSet N S (shiftOfFinIdx N idx)),
              ((1 : ℝ) / (#S : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [gridShiftFamily_apply, gridShiftWeight_apply]
        by_cases h1 : p ∈ shiftedGridSet N S (shiftOfFinIdx N idx) <;>
          by_cases h2 : shiftOfFinIdx N idx ∈ activeShiftBox N <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hmap :
          (Finset.univ.filter (fun idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1) ↦
              shiftOfFinIdx N idx ∈ activeShiftBox N ∧
              p ∈ shiftedGridSet N S (shiftOfFinIdx N idx))).map (shiftOfFinIdx N) =
            (activeShiftBox N).filter fun Δ ↦ p ∈ shiftedGridSet N S Δ := by
        ext Δ
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨idx, hcond, rfl⟩
          exact hcond
        · rintro ⟨hact, hpΔ⟩
          have hshift : Δ ∈ shiftBox N := activeShiftBox_subset_shiftBox N hact
          rw [← map_shiftOfFinIdx_univ N, Finset.mem_map] at hshift
          rcases hshift with ⟨idx, _, rfl⟩
          exact ⟨idx, ⟨hact, hpΔ⟩, rfl⟩
      exact_mod_cast (Finset.card_map (shiftOfFinIdx N)).symm.trans (congrArg Finset.card hmap)
    rw [hsum_eq, card_activeShiftBox_covering_eq hS hp, mul_one_div, div_self hS_pos.ne']

/-- Total fractional cost of `gridShiftWeight N S` is at most `4 * N^2 / #S`. -/
theorem fractionalSetCoverCost_gridShiftWeight_le {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hN : 1 ≤ N) :
    Optimization.fractionalSetCoverCost (gridShiftWeight N S) ≤
      4 * (N : ℝ) ^ 2 / (#S : ℝ) := by
  rw [Optimization.fractionalSetCoverCost_apply]
  have hsum :
      (∑ idx : Fin (2 * N + 1) ×ₗ Fin (2 * N + 1), gridShiftWeight N S idx) =
        (#(activeShiftBox N) : ℝ) * ((1 : ℝ) / (#S : ℝ)) := by
    simp only [gridShiftWeight_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [card_univ_filter_activeShiftBox]
  rw [hsum, mul_one_div]
  have hcard : (#(activeShiftBox N) : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
    exact_mod_cast card_activeShiftBox_le_four_mul_sq hN
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg #S)

/-- General LP upper bound `minFractionalSetCoverCost ≤ 4 * N^2 / #S` on `gridSquare N` for any
nonempty `S ⊆ gridSquare N`. -/
theorem minFractionalSetCoverCost_gridShiftFamily_le {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ gridSquare N) (hne : S.Nonempty) :
    Optimization.minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S) ≤
      4 * (N : ℝ) ^ 2 / (#S : ℝ) := by
  have hN : 1 ≤ N := by
    obtain ⟨p, hp⟩ := hne
    have hpG := hS hp
    rw [mem_gridSquare] at hpG
    omega
  exact (Optimization.minFractionalSetCoverCost_le_of_isFractionalSetCoverOn
    (isFractionalSetCoverOn_gridShiftWeight hS hne)).trans
    (fractionalSetCoverCost_gridShiftWeight_le hN)

/-- **Concrete `1/10`-density fractional bound** (`shraibman2021.tex` line 496): if `1 ≤ N`,
`S ⊆ gridSquare N`, and `N^2 / 10 ≤ #S`, then
`minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S) ≤ 40`. -/
theorem minFractionalSetCoverCost_gridShiftFamily_le_forty {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hN : 1 ≤ N) (hS : S ⊆ gridSquare N) (hdens : (N : ℝ) ^ 2 / 10 ≤ (#S : ℝ)) :
    Optimization.minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S) ≤ 40 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hS_pos : 0 < (#S : ℝ) := by linarith
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
  calc
    Optimization.minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S)
      ≤ 4 * (N : ℝ) ^ 2 / (#S : ℝ) := minFractionalSetCoverCost_gridShiftFamily_le hS hne
    _ ≤ 40 := by
      rw [div_le_iff₀ hS_pos]
      linarith

/-- Soundness of `greedyGridShiftCover N S`: whenever `S ⊆ gridSquare N` is nonempty, every grid
point `p ∈ gridSquare N` satisfies `(p.1 - Δ.1, p.2 - Δ.2) ∈ S` for some
`Δ ∈ greedyGridShiftCover N S`. -/
theorem mem_shifted_of_greedyGridShiftCover {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ gridSquare N) (hne : S.Nonempty) {p : ℤ × ℤ} (hp : p ∈ gridSquare N) :
    ∃ Δ ∈ greedyGridShiftCover N S, (p.1 - Δ.1, p.2 - Δ.2) ∈ S := by
  have hw := isFractionalSetCoverOn_gridShiftWeight hS hne
  have hcov : Optimization.IsSetCoverableOn (gridSquare N) (gridShiftFamily N S) :=
    Optimization.exists_isFractionalSetCoverOn_iff_isSetCoverableOn.mp ⟨_, hw⟩
  have hg := Optimization.isSetCoverOn_greedySetCover hcov
  obtain ⟨idx, hidx, hp_mem⟩ := Optimization.isSetCoverOn_iff.mp hg p hp
  refine ⟨shiftOfFinIdx N idx, ?_, (mem_shiftedGridSet.mp hp_mem).2⟩
  rw [greedyGridShiftCover_def]
  exact Finset.mem_map.mpr ⟨idx, hidx, rfl⟩

/-- **General `α`-density greedy shift-cover theorem**: if `2 ≤ N`, `S ⊆ gridSquare N`, `0 < α`,
and `α * N^2 ≤ #S`, then `greedyGridShiftCover N S ⊆ shiftBox N` covers `gridSquare N` using at
most `(8 / α) * log_2 N` shifts. -/
theorem greedyGridShiftCover_spec_of_density {N : ℕ} {S : Finset (ℤ × ℤ)} {α : ℝ}
    (hN : 2 ≤ N) (hS : S ⊆ gridSquare N) (hα : 0 < α)
    (hdens : α * (N : ℝ) ^ 2 ≤ (#S : ℝ)) :
    greedyGridShiftCover N S ⊆ shiftBox N ∧
      (∀ p ∈ gridSquare N, ∃ Δ ∈ greedyGridShiftCover N S, (p.1 - Δ.1, p.2 - Δ.2) ∈ S) ∧
      (#(greedyGridShiftCover N S) : ℝ) ≤ (8 / α) * Real.logb 2 (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hdens
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
  refine ⟨greedyGridShiftCover_subset_shiftBox N S,
    fun p hp ↦ mem_shifted_of_greedyGridShiftCover hS hne hp, ?_⟩
  have hΩ2 : 2 ≤ #(gridSquare N) := by
    rw [card_gridSquare]
    nlinarith
  have hw := isFractionalSetCoverOn_gridShiftWeight hS hne
  have hcov : Optimization.IsSetCoverableOn (gridSquare N) (gridShiftFamily N S) :=
    Optimization.exists_isFractionalSetCoverOn_iff_isSetCoverableOn.mp ⟨_, hw⟩
  have hlov :=
    (Optimization.card_greedySetCover_le_logb_two_mul_minFractionalSetCoverCost hΩ2 hcov).2
  have hcard_eq :
      (#(greedyGridShiftCover N S) : ℝ) =
        (#(Optimization.greedySetCover (gridSquare N) (gridShiftFamily N S)) : ℝ) := by
    rw [greedyGridShiftCover_def, Finset.card_map]
  have hlog_sq : Real.logb 2 (#(gridSquare N) : ℝ) = 2 * Real.logb 2 (N : ℝ) := by
    rw [card_gridSquare, Nat.cast_pow, ← Real.rpow_natCast,
      Real.logb_rpow_eq_mul_logb_of_pos hN_pos]
    norm_num
  have hlog_nonneg : 0 ≤ Real.logb 2 (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact Real.logb_nonneg (by norm_num) h1
  have hfrac_le :
      Optimization.minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S) ≤ 4 / α := by
    calc
      Optimization.minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S)
        ≤ 4 * (N : ℝ) ^ 2 / (#S : ℝ) := minFractionalSetCoverCost_gridShiftFamily_le hS hne
      _ ≤ 4 / α := by
        rw [div_le_div_iff₀ hS_pos hα]
        nlinarith
  calc
    (#(greedyGridShiftCover N S) : ℝ)
      ≤ Real.logb 2 (#(gridSquare N) : ℝ) *
          Optimization.minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S) := by
        rwa [hcard_eq]
    _ = 2 * Real.logb 2 (N : ℝ) *
          Optimization.minFractionalSetCoverCost (gridSquare N) (gridShiftFamily N S) := by
        rw [hlog_sq]
    _ ≤ 2 * Real.logb 2 (N : ℝ) * (4 / α) :=
        mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    _ = (8 / α) * Real.logb 2 (N : ℝ) := by ring

/-- **Concrete `1/10`-density greedy bound** (`shraibman2021.tex` line 497): if `2 ≤ N`,
`S ⊆ gridSquare N`, and `N^2 / 10 ≤ #S`, then `#(greedyGridShiftCover N S) ≤ 80 * log_2 N`. -/
theorem card_greedyGridShiftCover_le_eighty_logb {N : ℕ} {S : Finset (ℤ × ℤ)}
    (hN : 2 ≤ N) (hS : S ⊆ gridSquare N) (hdens : (N : ℝ) ^ 2 / 10 ≤ (#S : ℝ)) :
    (#(greedyGridShiftCover N S) : ℝ) ≤ 80 * Real.logb 2 (N : ℝ) := by
  have hdens' : (1 / 10 : ℝ) * (N : ℝ) ^ 2 ≤ (#S : ℝ) := by linarith
  have h := (greedyGridShiftCover_spec_of_density hN hS (by norm_num) hdens').2.2
  linarith

/-- **Unified `1 ≤ N` shift-cover existence theorem**: for every `1 ≤ N`, `S ⊆ gridSquare N`,
`0 < α`, and `α * N^2 ≤ #S`, there exists a nonempty shift set `F ⊆ shiftBox N` covering
`gridSquare N` with `#F ≤ max 1 ((8 / α) * log_2 N)`. -/
theorem exists_gridShiftCover_le {N : ℕ} {S : Finset (ℤ × ℤ)} {α : ℝ}
    (hN : 1 ≤ N) (hS : S ⊆ gridSquare N) (hα : 0 < α)
    (hdens : α * (N : ℝ) ^ 2 ≤ (#S : ℝ)) :
    ∃ F : Finset (ℤ × ℤ),
      F.Nonempty ∧
      F ⊆ shiftBox N ∧
      (∀ p ∈ gridSquare N, ∃ Δ ∈ F, (p.1 - Δ.1, p.2 - Δ.2) ∈ S) ∧
      (#F : ℝ) ≤ max 1 ((8 / α) * Real.logb 2 (N : ℝ)) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hdens
    have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
    obtain ⟨q, hqS⟩ := hne
    have hqG := hS hqS
    rw [mem_gridSquare] at hqG
    have hq1 : q = ((1 : ℤ), (1 : ℤ)) := Prod.ext (by omega) (by omega)
    subst hq1
    refine ⟨{((0 : ℤ), (0 : ℤ))}, Finset.singleton_nonempty _, ?_, ?_, ?_⟩
    · intro Δ hΔ
      rcases Finset.mem_singleton.mp hΔ with rfl
      rw [mem_shiftBox]
      omega
    · intro p hp
      rw [mem_gridSquare] at hp
      have hp1 : p = ((1 : ℤ), (1 : ℤ)) := Prod.ext (by omega) (by omega)
      subst hp1
      exact ⟨((0 : ℤ), (0 : ℤ)), Finset.mem_singleton_self _, by simpa using hqS⟩
    · simp
  · have hN_ge2 : 2 ≤ N := hN2
    obtain ⟨hsub, hcov, hcard⟩ := greedyGridShiftCover_spec_of_density hN_ge2 hS hα hdens
    have hF_ne : (greedyGridShiftCover N S).Nonempty := by
      obtain ⟨Δ, hΔ, _⟩ := hcov ((1 : ℤ), (1 : ℤ)) (by rw [mem_gridSquare]; omega)
      exact ⟨Δ, hΔ⟩
    exact ⟨greedyGridShiftCover N S, hF_ne, hsub, hcov, hcard.trans (le_max_right _ _)⟩

end Papers.arxiv_2102_00421
