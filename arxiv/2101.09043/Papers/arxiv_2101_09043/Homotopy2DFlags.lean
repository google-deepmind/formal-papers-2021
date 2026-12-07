module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2101_09043.Discretization
public import Papers.arxiv_2101_09043.Homotopy2DJacobian

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid Zero-Node Topology, Stencil Operators, and Flag Definitions in 2D

This module formalizes Section 3.2.1 (Definitions 3.6–3.9, Remark 3.10, Lemma 3.11,
Lemma 3.12(i), and Definition 3.13) of Xuping Zhang and Haimei Huo, *Homotopy Methods for
Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.09043».IsZeroNode`, `Papers.«arxiv-2101.09043».GridAdj`,
  `Papers.«arxiv-2101.09043».ZeroConnected`, `Papers.«arxiv-2101.09043».IsZeroConnectedSet`,
  `Papers.«arxiv-2101.09043».IsZeroConnectedComponent`: Definitions 3.6–3.9 describing the
  4-neighbor topology of zero-valued grid nodes.
* `Papers.«arxiv-2101.09043».IsStencilOp`, `Papers.«arxiv-2101.09043».homotopyOp2D`,
  `Papers.«arxiv-2101.09043».stencil_zero_propagation`: 5-point stencil operators
  `M = (1 - t) A(K) + D - λ I` and Remark 3.10.
* `Papers.«arxiv-2101.09043».zeroRowsOfSet`, `Papers.«arxiv-2101.09043».colSupportOfRows`,
  `Papers.«arxiv-2101.09043».rowsExceptFirstCol`, `Papers.«arxiv-2101.09043».rowsExceptLastCol`,
  `Papers.«arxiv-2101.09043».linearIndependent_rows_O1`,
  `Papers.«arxiv-2101.09043».linearIndependent_rows_Om`: Lemma 3.11.
* `Papers.«arxiv-2101.09043».IsCol0ZeroInterval`, `Papers.«arxiv-2101.09043».flagBottomCorner`,
  `Papers.«arxiv-2101.09043».flagTopCorner`, `Papers.«arxiv-2101.09043».flagInteriorEven`,
  `Papers.«arxiv-2101.09043».flagInteriorOdd`, `Papers.«arxiv-2101.09043».flagTip`: Definition 3.13
  and Lemma 3.12(i).

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Definitions 3.6–3.9: `IsZeroNode`, `GridAdj`, `ZeroConnected`, `IsZeroConnectedSet`,
    `IsZeroConnectedComponent`
  * Remark 3.10: `IsStencilOp`, `homotopyOp2D`, `stencil_zero_propagation`
  * Lemma 3.11: `zeroRowsOfSet`, `colSupportOfRows`, `gridCol`, `rowsExceptFirstCol`,
    `rowsExceptLastCol`, `linearIndependent_rows_O1`, `linearIndependent_rows_Om`
  * Lemma 3.12(i) and Definition 3.13: `IsCol0ZeroInterval`, `col0_zero_interval_lt_n`,
    `flagBottomCorner`, `flagTopCorner`, `flagInteriorEven`, `flagInteriorOdd`, `flagTip`

## Formalization notes

None.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2101_09043

/-! ### 1. Grid Zero-Node Topology (Definitions 3.6–3.9) -/

/-- **Definition 3.6**: A grid point `p : Fin m × Fin n` is a *zero-valued node* of `φ` if
`φ p = 0`. -/
@[expose] def IsZeroNode {m n : ℕ} (φ : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : Prop := φ p = 0

theorem isZeroNode_iff {m n : ℕ} (φ : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    IsZeroNode φ p ↔ φ p = 0 := Iff.rfl

/-- Two grid nodes `p, q : Fin m × Fin n` are 4-neighbor adjacent on the 5-point stencil if their
Manhattan distance `|p.1 - q.1| + |p.2 - q.2|` equals `1`. -/
@[expose] def GridAdj {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1

theorem gridAdj_iff {m n : ℕ} (p q : Fin m × Fin n) :
    GridAdj p q ↔ Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1 :=
  Iff.rfl

/-- 4-neighbor grid adjacency is symmetric. -/
theorem gridAdj_symm {m n : ℕ} {p q : Fin m × Fin n} (h : GridAdj p q) : GridAdj q p := by
  rw [gridAdj_iff] at h ⊢; omega

/-- Adjacent grid nodes are distinct. -/
theorem gridAdj_ne {m n : ℕ} {p q : Fin m × Fin n} (h : GridAdj p q) : p ≠ q := by
  rintro rfl; rw [gridAdj_iff] at h; omega

/-- Explicit 4-neighbor case split for `GridAdj p q`. -/
theorem gridAdj_iff_cases {m n : ℕ} (p q : Fin m × Fin n) :
    GridAdj p q ↔
      (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
        (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) := by
  rw [gridAdj_iff]; constructor
  · intro h; by_cases hp1 : p.1.1 = q.1.1
    · exact Or.inr ⟨Fin.ext hp1, by omega⟩
    · exact Or.inl ⟨Fin.ext (by omega), by omega⟩
  · rintro (⟨hp2, hp1⟩ | ⟨hp1, hp2⟩)
    · have : p.2.1 = q.2.1 := congrArg Fin.val hp2; omega
    · have : p.1.1 = q.1.1 := congrArg Fin.val hp1; omega

/-- **Definition 3.7**: Two zero-valued nodes `p` and `q` are *zero-valued connected* if there is
a sequence of zero-valued nodes from `p` to `q` whose consecutive steps have Manhattan distance
`1`. -/
@[expose] def ZeroConnected {m n : ℕ} (φ : Fin m × Fin n → ℝ) (p q : Fin m × Fin n) : Prop :=
  IsZeroNode φ p ∧
    Relation.ReflTransGen (fun u v ↦ IsZeroNode φ u ∧ IsZeroNode φ v ∧ GridAdj u v) p q

/-- Reflexivity of `ZeroConnected` on zero-valued nodes. -/
theorem zeroConnected_refl {m n : ℕ} {φ : Fin m × Fin n → ℝ} {p : Fin m × Fin n}
    (hp : IsZeroNode φ p) : ZeroConnected φ p p := ⟨hp, Relation.ReflTransGen.refl⟩

/-- Adjacent zero-valued nodes are zero-valued connected. -/
theorem zeroConnected_of_adj {m n : ℕ} {φ : Fin m × Fin n → ℝ} {p q : Fin m × Fin n}
    (hp : IsZeroNode φ p) (hq : IsZeroNode φ q) (hadj : GridAdj p q) : ZeroConnected φ p q :=
  ⟨hp, Relation.ReflTransGen.single ⟨hp, hq, hadj⟩⟩

/-- Transitivity of `ZeroConnected`. -/
theorem zeroConnected_trans {m n : ℕ} {φ : Fin m × Fin n → ℝ} {p q r : Fin m × Fin n}
    (hpq : ZeroConnected φ p q) (hqr : ZeroConnected φ q r) : ZeroConnected φ p r :=
  ⟨hpq.1, hpq.2.trans hqr.2⟩

/-- Symmetry of `ZeroConnected`. -/
theorem zeroConnected_symm {m n : ℕ} {φ : Fin m × Fin n → ℝ} {p q : Fin m × Fin n}
    (hpq : ZeroConnected φ p q) : ZeroConnected φ q p := by
  rcases hpq with ⟨hp, hpath⟩; induction hpath with
  | refl => exact zeroConnected_refl hp
  | @tail u v _ huv ih =>
    exact zeroConnected_trans (zeroConnected_of_adj huv.2.1 huv.1 (gridAdj_symm huv.2.2)) ih

/-- The target of a `ZeroConnected` path is a zero-valued node. -/
theorem zeroConnected_right {m n : ℕ} {φ : Fin m × Fin n → ℝ} {p q : Fin m × Fin n}
    (hpq : ZeroConnected φ p q) : IsZeroNode φ q := (zeroConnected_symm hpq).1

/-- **Definition 3.8**: A set `S` of grid points is a *zero-valued connected set* if every point
of `S` is zero-valued and any two points of `S` are zero-valued connected. -/
@[expose] def IsZeroConnectedSet {m n : ℕ} (φ : Fin m × Fin n → ℝ)
    (S : Set (Fin m × Fin n)) : Prop :=
  (∀ p ∈ S, IsZeroNode φ p) ∧ ∀ p ∈ S, ∀ q ∈ S, ZeroConnected φ p q

/-- **Definition 3.9**: A set `S` of grid points is a *zero-valued connected component* if `S` is
a zero-valued connected set and is maximal among zero-valued connected sets. -/
@[expose] def IsZeroConnectedComponent {m n : ℕ} (φ : Fin m × Fin n → ℝ)
    (S : Set (Fin m × Fin n)) : Prop :=
  IsZeroConnectedSet φ S ∧ ∀ T, IsZeroConnectedSet φ T → S ⊆ T → T = S

/-- A nonempty zero-valued connected set `S` whose external 4-neighbors all have nonzero values
is a zero-valued connected component. -/
theorem isZeroConnectedComponent_of_boundary {m n : ℕ} {φ : Fin m × Fin n → ℝ}
    {S : Set (Fin m × Fin n)} (hconn : IsZeroConnectedSet φ S) (hne : S.Nonempty)
    (hbnd : ∀ p ∈ S, ∀ q, GridAdj p q → q ∉ S → φ q ≠ 0) :
    IsZeroConnectedComponent φ S := by
  refine ⟨hconn, fun T hT hST ↦ Subset.antisymm (fun q hqT ↦ ?_) hST⟩
  obtain ⟨p₀, hp₀S⟩ := hne
  have hpath := (hT.2 p₀ (hST hp₀S) q hqT).2
  clear hqT
  induction hpath with
  | refl => exact hp₀S
  | @tail u v _ huv ih => by_contra hvS; exact hbnd u ih v huv.2.2 hvS huv.2.1

/-! ### 2. Five-Point Stencil Operators and Remark 3.10 -/

/-- A square matrix `M` on `Fin m × Fin n` is a *5-point stencil operator* at `φ` if all
4-neighbor off-diagonal entries are strictly negative, all non-adjacent distinct off-diagonal
entries vanish, and `(M *ᵥ φ) p = 0` at every zero-valued node `p` of `φ`. -/
structure IsStencilOp {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (φ : Fin m × Fin n → ℝ) : Prop where
  adj_neg : ∀ p q, GridAdj p q → M p q < 0
  not_adj_zero : ∀ p q, p ≠ q → ¬ GridAdj p q → M p q = 0
  mulVec_zero_at_zero : ∀ p, φ p = 0 → (M *ᵥ φ) p = 0

/-- 5-point stencil expansion `(M *ᵥ φ) (i, j) = cL * φL + cR * φR + cD * φD + cU * φU` at a
zero-valued node `(i, j)`. -/
theorem IsStencilOp.stencil_sum_at_zero {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (i : Fin m) (j : Fin n) (hφ : φ (i, j) = 0) :
    let φL : ℝ := if h : 0 < i.1 then φ (⟨i.1 - 1, by omega⟩, j) else 0
    let φR : ℝ := if h : i.1 + 1 < m then φ (⟨i.1 + 1, h⟩, j) else 0
    let φD : ℝ := if h : 0 < j.1 then φ (i, ⟨j.1 - 1, by omega⟩) else 0
    let φU : ℝ := if h : j.1 + 1 < n then φ (i, ⟨j.1 + 1, h⟩) else 0
    let cL : ℝ := if h : 0 < i.1 then M (i, j) (⟨i.1 - 1, by omega⟩, j) else -1
    let cR : ℝ := if h : i.1 + 1 < m then M (i, j) (⟨i.1 + 1, h⟩, j) else -1
    let cD : ℝ := if h : 0 < j.1 then M (i, j) (i, ⟨j.1 - 1, by omega⟩) else -1
    let cU : ℝ := if h : j.1 + 1 < n then M (i, j) (i, ⟨j.1 + 1, h⟩) else -1
    cL * φL + cR * φR + cD * φD + cU * φU = 0 := by
  intro φL φR φD φU cL cR cD cU
  have hmul : (M *ᵥ φ) (i, j) = 0 := hM.mulVec_zero_at_zero (i, j) hφ
  rw [Matrix.mulVec, dotProduct] at hmul
  let fL (_ : 0 < i.1) : Fin m × Fin n := (⟨i.1 - 1, by omega⟩, j)
  let fR (h : i.1 + 1 < m) : Fin m × Fin n := (⟨i.1 + 1, h⟩, j)
  let fD (_ : 0 < j.1) : Fin m × Fin n := (i, ⟨j.1 - 1, by omega⟩)
  let fU (h : j.1 + 1 < n) : Fin m × Fin n := (i, ⟨j.1 + 1, h⟩)
  let tL (q) := if h : 0 < i.1 then if q = fL h then cL * φ q else 0 else 0
  let tR (q) := if h : i.1 + 1 < m then if q = fR h then cR * φ q else 0 else 0
  let tD (q) := if h : 0 < j.1 then if q = fD h then cD * φ q else 0 else 0
  let tU (q) := if h : j.1 + 1 < n then if q = fU h then cU * φ q else 0 else 0
  have hterm : ∀ {p : Prop} [Decidable p] (f : p → Fin m × Fin n) (c : ℝ) (q : Fin m × Fin n),
      (∀ h : p, q ≠ f h) → (if h : p then if q = f h then c * φ q else 0 else 0) = 0 := by
    intro p _ f c q hne; split_ifs <;> simp_all
  have hhit : ∀ {p : Prop} [Decidable p] (f : p → Fin m × Fin n) (c : ℝ) (h₀ : p),
      (if h : p then if f h₀ = f h then c * φ (f h₀) else 0 else 0) = c * φ (f h₀) := by
    intro p _ f c h₀; split_ifs <;> simp_all
  have hsplit : ∀ q : Fin m × Fin n, M (i, j) q * φ q = tL q + tR q + tD q + tU q := by
    intro q; dsimp only [tL, tR, tD, tU]
    by_cases hq : q = (i, j)
    · subst hq
      rw [hterm fL _ _ (fun _ h ↦ by
            have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fL] at this; omega),
        hterm fR _ _ (fun _ h ↦ by
            have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fR] at this; omega),
        hterm fD _ _ (fun _ h ↦ by
            have := Fin.ext_iff.mp (Prod.mk.inj h).2; dsimp [fD] at this; omega),
        hterm fU _ _ (fun _ h ↦ by
            have := Fin.ext_iff.mp (Prod.mk.inj h).2; dsimp [fU] at this; omega),
        hφ, mul_zero]; ring
    · by_cases hadj : GridAdj (i, j) q
      · rcases (gridAdj_iff_cases (i, j) q).mp hadj with ⟨hq2, hR | hL⟩ | ⟨hq1, hU | hD⟩
        · dsimp only at hR; have hi1 : i.1 + 1 < m := by omega
          have hq_eq : q = fR hi1 := Prod.ext (Fin.ext hR.symm) hq2.symm; clear hR; subst hq_eq
          rw [hterm fL _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fL, fR] at this; omega),
            hhit fR _ hi1,
            hterm fD _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fD, fR] at this; omega),
            hterm fU _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fU, fR] at this; omega)]
          dsimp only [cR, fR]; split_ifs; ring
        · dsimp only at hL; have hi0 : 0 < i.1 := by omega
          have hq_eq : q = fL hi0 := Prod.ext (Fin.ext (by dsimp [fL]; omega)) hq2.symm
          clear hL; subst hq_eq
          rw [hhit fL _ hi0,
            hterm fR _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fL, fR] at this; omega),
            hterm fD _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fL, fD] at this; omega),
            hterm fU _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fL, fU] at this; omega)]
          dsimp only [cL, fL]; split_ifs; ring
        · dsimp only at hU; have hj1 : j.1 + 1 < n := by omega
          have hq_eq : q = fU hj1 := Prod.ext hq1.symm (Fin.ext hU.symm); clear hU; subst hq_eq
          rw [hterm fL _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fL, fU] at this; omega),
            hterm fR _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fR, fU] at this; omega),
            hterm fD _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).2; dsimp [fD, fU] at this; omega),
            hhit fU _ hj1]
          dsimp only [cU, fU]; split_ifs; ring
        · dsimp only at hD; have hj0 : 0 < j.1 := by omega
          have hq_eq : q = fD hj0 := Prod.ext hq1.symm (Fin.ext (by dsimp [fD]; omega))
          clear hD; subst hq_eq
          rw [hterm fL _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fL, fD] at this; omega),
            hterm fR _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).1; dsimp [fR, fD] at this; omega),
            hhit fD _ hj0,
            hterm fU _ _ (fun _ h ↦ by
                have := Fin.ext_iff.mp (Prod.mk.inj h).2; dsimp [fU, fD] at this; omega)]
          dsimp only [cD, fD]; split_ifs; ring
      · rw [hM.not_adj_zero (i, j) q (Ne.symm hq) hadj, zero_mul,
          hterm fL _ _ (fun h1 h ↦ by subst h; exact hadj ((gridAdj_iff_cases (i, j) (fL h1)).mpr
            (Or.inl ⟨rfl, Or.inr (by dsimp [fL]; omega)⟩))),
          hterm fR _ _ (fun h1 h ↦ by subst h; exact hadj ((gridAdj_iff_cases (i, j) (fR h1)).mpr
            (Or.inl ⟨rfl, Or.inl rfl⟩))),
          hterm fD _ _ (fun h1 h ↦ by subst h; exact hadj ((gridAdj_iff_cases (i, j) (fD h1)).mpr
            (Or.inr ⟨rfl, Or.inr (by dsimp [fD]; omega)⟩))),
          hterm fU _ _ (fun h1 h ↦ by subst h; exact hadj ((gridAdj_iff_cases (i, j) (fU h1)).mpr
            (Or.inr ⟨rfl, Or.inl rfl⟩)))]
        ring
  have hsum : (∑ q : Fin m × Fin n, M (i, j) q * φ q) =
      cL * φL + cR * φR + cD * φD + cU * φU := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    dsimp only [tL, tR, tD, tU, fL, fR, fD, fU, φL, φR, φD, φU]
    split_ifs <;> simp
  rw [← hsum, hmul]

/-- **Remark 3.10 (general 5-point stencil)**: At a zero-valued node `p = (i, j)`, if any three of
the four extended-grid neighbors have value `0`, then the fourth neighbor also has value `0`. -/
theorem IsStencilOp.three_neighbors {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (i : Fin m) (j : Fin n) (hφ : φ (i, j) = 0) :
    let φL : ℝ := if h : 0 < i.1 then φ (⟨i.1 - 1, by omega⟩, j) else 0
    let φR : ℝ := if h : i.1 + 1 < m then φ (⟨i.1 + 1, h⟩, j) else 0
    let φD : ℝ := if h : 0 < j.1 then φ (i, ⟨j.1 - 1, by omega⟩) else 0
    let φU : ℝ := if h : j.1 + 1 < n then φ (i, ⟨j.1 + 1, h⟩) else 0
    (φL = 0 ∧ φD = 0 ∧ φU = 0 → φR = 0) ∧
    (φR = 0 ∧ φD = 0 ∧ φU = 0 → φL = 0) ∧
    (φL = 0 ∧ φR = 0 ∧ φD = 0 → φU = 0) ∧
    (φL = 0 ∧ φR = 0 ∧ φU = 0 → φD = 0) := by
  intro φL φR φD φU
  have hst := hM.stencil_sum_at_zero i j hφ
  let cL : ℝ := if h : 0 < i.1 then M (i, j) (⟨i.1 - 1, by omega⟩, j) else -1
  let cR : ℝ := if h : i.1 + 1 < m then M (i, j) (⟨i.1 + 1, h⟩, j) else -1
  let cD : ℝ := if h : 0 < j.1 then M (i, j) (i, ⟨j.1 - 1, by omega⟩) else -1
  let cU : ℝ := if h : j.1 + 1 < n then M (i, j) (i, ⟨j.1 + 1, h⟩) else -1
  change cL * φL + cR * φR + cD * φD + cU * φU = 0 at hst
  have hcL : cL < 0 := by
    dsimp only [cL]; split_ifs with h
    · exact hM.adj_neg _ _ ((gridAdj_iff_cases _ _).mpr (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩))
    · norm_num
  have hcR : cR < 0 := by
    dsimp only [cR]; split_ifs with h
    · exact hM.adj_neg _ _ ((gridAdj_iff_cases _ _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · norm_num
  have hcD : cD < 0 := by
    dsimp only [cD]; split_ifs with h
    · exact hM.adj_neg _ _ ((gridAdj_iff_cases _ _).mpr (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩))
    · norm_num
  have hcU : cU < 0 := by
    dsimp only [cU]; split_ifs with h
    · exact hM.adj_neg _ _ ((gridAdj_iff_cases _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    · norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hL, hD, hU⟩
    have hmul0 : cR * φR = 0 := by rw [hL, hD, hU] at hst; linear_combination hst
    exact (mul_eq_zero.mp hmul0).resolve_left hcR.ne
  · rintro ⟨hR, hD, hU⟩
    have hmul0 : cL * φL = 0 := by rw [hR, hD, hU] at hst; linear_combination hst
    exact (mul_eq_zero.mp hmul0).resolve_left hcL.ne
  · rintro ⟨hL, hR, hD⟩
    have hmul0 : cU * φU = 0 := by rw [hL, hR, hD] at hst; linear_combination hst
    exact (mul_eq_zero.mp hmul0).resolve_left hcU.ne
  · rintro ⟨hL, hR, hU⟩
    have hmul0 : cD * φD = 0 := by rw [hL, hR, hU] at hst; linear_combination hst
    exact (mul_eq_zero.mp hmul0).resolve_left hcD.ne

/-- Active 5-point stencil operator `M = (1 - t) A(K) + D - λ I` governing the zero rows of the
2D homotopy Jacobian. -/
@[expose] noncomputable def homotopyOp2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (K : TridiagParam2D m n) (lam t : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (1 - t) • randomBlockTridiag2D K + D - lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)

theorem homotopyOp2D_def {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (K : TridiagParam2D m n) (lam t : ℝ) :
    homotopyOp2D D K lam t =
      (1 - t) • randomBlockTridiag2D K + D - lam • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :=
  rfl

/-- Pointwise three-term vertical formula for `randomBlockTridiag2D K *ᵥ u`. -/
theorem randomBlockTridiag2D_mulVec_apply {m n : ℕ} (K : TridiagParam2D m n)
    (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (randomBlockTridiag2D K *ᵥ u) p =
      K (p.1, ⟨2 * p.2.1, by omega⟩) * u p +
      (if hj1 : p.2.1 + 1 < n then
        K (p.1, ⟨2 * p.2.1 + 1, by omega⟩) * u (p.1, ⟨p.2.1 + 1, hj1⟩)
      else 0) +
      (if hj0 : 0 < p.2.1 then
        K (p.1, ⟨2 * (p.2.1 - 1) + 1, by omega⟩) * u (p.1, ⟨p.2.1 - 1, by omega⟩)
      else 0) := by
  rcases p with ⟨i, j⟩
  rw [← paramJac2D_mulVec]
  simp only [mulVec, dotProduct, paramJac2D_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Ne.symm hi'])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp only [ite_true, paramJacBlock1D_apply]
  have hsplit : ∀ c : Fin (2 * n - 1),
      (if c.1 = 2 * j.1 then u (i, j)
       else if h1 : c.1 = 2 * j.1 + 1 then u (i, ⟨j.1 + 1, by omega⟩)
       else if h2 : c.1 + 1 = 2 * j.1 then u (i, ⟨j.1 - 1, by omega⟩)
       else 0) * K (i, c) =
      (if c = ⟨2 * j.1, by omega⟩ then K (i, c) * u (i, j) else 0) +
      (if hj1 : j.1 + 1 < n then
        if c = ⟨2 * j.1 + 1, by omega⟩ then K (i, c) * u (i, ⟨j.1 + 1, hj1⟩) else 0
       else 0) +
      (if hj0 : 0 < j.1 then
        if c = ⟨2 * (j.1 - 1) + 1, by omega⟩ then K (i, c) * u (i, ⟨j.1 - 1, by omega⟩) else 0
       else 0) := by
    intro c
    simp only [Fin.ext_iff]
    split_ifs <;> try omega
    all_goals ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_ite_eq' Finset.univ (⟨2 * j.1, by omega⟩ : Fin (2 * n - 1))]; simp
    · split_ifs with hj1
      · rw [Finset.sum_ite_eq' Finset.univ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n - 1))]; simp
      · simp
  · split_ifs with hj0
    · rw [Finset.sum_ite_eq' Finset.univ (⟨2 * (j.1 - 1) + 1, by omega⟩ : Fin (2 * n - 1))]; simp
    · simp

/-- Pointwise five-point stencil formula for `stiffness2D h₁ h₂ v *ᵥ u`. -/
theorem stiffness2D_mulVec_apply {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (stiffness2D h₁ h₂ v *ᵥ u) p =
      (1 / 2 : ℝ) * NumericalAnalysis.dirichletLaplacian2DApply m n h₁ h₂ u p + v p * u p := by
  rw [stiffness2D_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply,
    Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]

/-- Diagonal entries of `homotopyOp2D (stiffness2D h₁ h₂ v) K lam t`. -/
theorem homotopyOp2D_stiffness2D_diag {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (K : TridiagParam2D m n) (lam t : ℝ) (p : Fin m × Fin n) :
    homotopyOp2D (stiffness2D h₁ h₂ v) K lam t p p =
      (1 - t) * K (p.1, ⟨2 * p.2.1, by omega⟩) + (1 / h₁ ^ 2 + 1 / h₂ ^ 2 + v p) - lam := by
  rw [homotopyOp2D_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, randomBlockTridiag2D_apply,
    ite_true, tridiagBlock1D_diag, smul_eq_mul, Matrix.one_apply_eq, mul_one, stiffness2D_apply,
    NumericalAnalysis.dirichletLaplacian2DMatrix_apply, Matrix.dirichletLaplacian1D_apply,
    Matrix.poissonTridiag_apply]
  ring

/-- Horizontal-neighbor entries of `homotopyOp2D (stiffness2D h₁ h₂ v) K lam t` equal
`-1 / (2 * h₁ ^ 2)`. -/
theorem homotopyOp2D_stiffness2D_horiz_adj {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (K : TridiagParam2D m n) (lam t : ℝ) (i₁ i₂ : Fin m) (j : Fin n)
    (hadj : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) :
    homotopyOp2D (stiffness2D h₁ h₂ v) K lam t (i₁, j) (i₂, j) = -1 / (2 * h₁ ^ 2) := by
  have hi : i₁ ≠ i₂ := by rintro rfl; omega
  have hpq : (i₁, j) ≠ (i₂, j) := fun h ↦ hi (congrArg Prod.fst h)
  have hne : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h)
  rw [homotopyOp2D_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, randomBlockTridiag2D_apply,
    smul_eq_mul, Matrix.one_apply_ne hpq, sub_zero, stiffness2D_apply,
    NumericalAnalysis.dirichletLaplacian2DMatrix_apply, ite_true,
    ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), ite_eq_right_iff.mpr (fun h ↦ (hpq h).elim),
    mul_zero, zero_add, add_zero, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim)]
  ring

/-- Upper vertical-neighbor entries of `homotopyOp2D (stiffness2D h₁ h₂ v) K lam t`. -/
theorem homotopyOp2D_stiffness2D_vert_super {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (K : TridiagParam2D m n) (lam t : ℝ) (i : Fin m) (j₁ j₂ : Fin n) (hadj : j₁.1 + 1 = j₂.1) :
    homotopyOp2D (stiffness2D h₁ h₂ v) K lam t (i, j₁) (i, j₂) =
      (1 - t) * K (i, ⟨2 * j₁.1 + 1, by omega⟩) - 1 / (2 * h₂ ^ 2) := by
  have hj : j₁ ≠ j₂ := by rintro rfl; omega
  have hpq : (i, j₁) ≠ (i, j₂) := fun h ↦ hj (congrArg Prod.snd h)
  have hne : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
  rw [homotopyOp2D_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, randomBlockTridiag2D_apply,
    ite_true, tridiagBlock1D_superdiag _ j₁ j₂ hadj, smul_eq_mul, Matrix.one_apply_ne hpq,
    stiffness2D_apply, NumericalAnalysis.dirichletLaplacian2DMatrix_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), ite_eq_right_iff.mpr (fun h ↦ (hpq h).elim),
    zero_add, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl hadj)).elim)]
  ring

/-- Lower vertical-neighbor entries of `homotopyOp2D (stiffness2D h₁ h₂ v) K lam t`. -/
theorem homotopyOp2D_stiffness2D_vert_sub {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (K : TridiagParam2D m n) (lam t : ℝ) (i : Fin m) (j₁ j₂ : Fin n) (hadj : j₂.1 + 1 = j₁.1) :
    homotopyOp2D (stiffness2D h₁ h₂ v) K lam t (i, j₁) (i, j₂) =
      (1 - t) * K (i, ⟨2 * j₂.1 + 1, by omega⟩) - 1 / (2 * h₂ ^ 2) := by
  have hj : j₁ ≠ j₂ := by rintro rfl; omega
  have hpq : (i, j₁) ≠ (i, j₂) := fun h ↦ hj (congrArg Prod.snd h)
  have hne : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
  rw [homotopyOp2D_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, randomBlockTridiag2D_apply,
    ite_true, tridiagBlock1D_subdiag _ j₁ j₂ hadj, smul_eq_mul, Matrix.one_apply_ne hpq,
    stiffness2D_apply, NumericalAnalysis.dirichletLaplacian2DMatrix_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), ite_eq_right_iff.mpr (fun h ↦ (hpq h).elim),
    zero_add, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr hadj)).elim)]
  ring

/-- Non-adjacent distinct entries of `homotopyOp2D (stiffness2D h₁ h₂ v) K lam t` vanish. -/
theorem homotopyOp2D_stiffness2D_of_not_adj {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (K : TridiagParam2D m n) (lam t : ℝ) (p q : Fin m × Fin n)
    (hpq : p ≠ q) (hnadj : ¬ GridAdj p q) :
    homotopyOp2D (stiffness2D h₁ h₂ v) K lam t p q = 0 := by
  rw [gridAdj_iff_cases, not_or] at hnadj; rw [homotopyOp2D_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, randomBlockTridiag2D_apply,
    Matrix.one_apply_ne hpq, smul_eq_mul, mul_zero, sub_zero, stiffness2D_apply,
    NumericalAnalysis.dirichletLaplacian2DMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hpq h).elim)]
  by_cases hp1 : p.1 = q.1
  · have hp2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hp1 h)
    have h2 : ¬ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) := fun h ↦ hnadj.2 ⟨hp1, h⟩
    have hne2 : p.2.1 ≠ q.2.1 := fun h ↦ hp2 (Fin.ext h)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hp1).elim), ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hp1).elim),
      tridiagBlock1D_of_ne _ _ _ hne2 (fun h ↦ h2 (Or.inl h)) (fun h ↦ h2 (Or.inr h))]
    simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hne2 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim),
      mul_zero, zero_add]
    by_cases hp2 : p.2 = q.2
    · have h1' : ¬ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) := fun h ↦ hnadj.1 ⟨hp2, h⟩
      have hne1 : p.1.1 ≠ q.1.1 := fun h ↦ hp1 (Fin.ext h)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hp2).elim)]
      simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h1' h).elim)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)]; ring

/-- Every 4-neighbor entry of `homotopyOp2D (stiffness2D h₁ h₂ v) K lam t` is strictly negative
when `h₁ ≠ 0`, `h₂ ≠ 0`, `t < 1`, and `K` has nonpositive off-diagonal entries. -/
theorem homotopyOp2D_stiffness2D_adj_neg {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (v : Fin m × Fin n → ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0)
    (lam : ℝ) {t : ℝ} (ht : t < 1) (p q : Fin m × Fin n) (hadj : GridAdj p q) :
    homotopyOp2D (stiffness2D h₁ h₂ v) K lam t p q < 0 := by
  rcases (gridAdj_iff_cases p q).mp hadj with ⟨hp2, hp1⟩ | ⟨hp1, hp2⟩
  · have heq : q = (q.1, p.2) := Prod.ext rfl hp2.symm
    rw [heq, homotopyOp2D_stiffness2D_horiz_adj h₁ h₂ v K lam t p.1 q.1 p.2 hp1, neg_div]
    have : 0 < 2 * h₁ ^ 2 := by positivity
    linarith [div_pos zero_lt_one this]
  · have heq : q = (p.1, q.2) := Prod.ext hp1.symm rfl; rw [heq]
    have ht' : 0 ≤ 1 - t := by linarith
    have : 0 < 2 * h₂ ^ 2 := by positivity
    have hdiv : 0 < 1 / (2 * h₂ ^ 2) := div_pos zero_lt_one this
    rcases hp2 with hup | hdn
    · rw [homotopyOp2D_stiffness2D_vert_super h₁ h₂ v K lam t p.1 p.2 q.2 hup]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht' (hK p.1 p.2.1 (by omega))]
    · rw [homotopyOp2D_stiffness2D_vert_sub h₁ h₂ v K lam t p.1 p.2 q.2 hdn]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht' (hK p.1 q.2.1 (by omega))]

/-- The active 2D block-tridiagonal homotopy matrix `homotopyOp2D (stiffness2D h₁ h₂ v) K lam t`
is a 5-point stencil operator along solutions of the 2D homotopy system. -/
theorem isStencilOp_homotopyOp2D {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0)
    (lam : ℝ) {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0) :
    IsStencilOp (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t) φ where
  adj_neg := homotopyOp2D_stiffness2D_adj_neg hh₁ hh₂ v hK lam ht
  not_adj_zero := homotopyOp2D_stiffness2D_of_not_adj h₁ h₂ v K lam t
  mulVec_zero_at_zero p hφ := by
    have hp := congrFun hsol p
    simp only [homotopyOp2D_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecCube_apply, hφ, Pi.zero_apply] at hp ⊢
    linear_combination hp

/-- **Remark 3.10**: At a zero-valued node `p = (i, j)`, if any three of the four extended-grid
neighbors `(i - 1, j)`, `(i + 1, j)`, `(i, j - 1)`, `(i, j + 1)` have value `0`, then the fourth
neighbor also has value `0`. -/
theorem stencil_zero_propagation {m n : ℕ} {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0)
    (lam : ℝ) {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    (i : Fin m) (j : Fin n) (hφ : φ (i, j) = 0) :
    let φL : ℝ := if h : 0 < i.1 then φ (⟨i.1 - 1, by omega⟩, j) else 0
    let φR : ℝ := if h : i.1 + 1 < m then φ (⟨i.1 + 1, h⟩, j) else 0
    let φD : ℝ := if h : 0 < j.1 then φ (i, ⟨j.1 - 1, by omega⟩) else 0
    let φU : ℝ := if h : j.1 + 1 < n then φ (i, ⟨j.1 + 1, h⟩) else 0
    (φL = 0 ∧ φD = 0 ∧ φU = 0 → φR = 0) ∧
    (φR = 0 ∧ φD = 0 ∧ φU = 0 → φL = 0) ∧
    (φL = 0 ∧ φR = 0 ∧ φD = 0 → φU = 0) ∧
    (φL = 0 ∧ φR = 0 ∧ φU = 0 → φD = 0) :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).three_neighbors i j hφ

/-! ### 3. Row/Column Sets `R_G`, `C_G`, `O_1`, `O_m` and Lemma 3.11 -/

/-- Row index set `R_G = {p ∈ G | B(p, :) = 0}` of nodes in `G` whose row in `paramJac2D φ`
vanishes identically. -/
@[expose] def zeroRowsOfSet {m n : ℕ} (φ : Fin m × Fin n → ℝ) (G : Set (Fin m × Fin n)) :
    Set (Fin m × Fin n) :=
  {p ∈ G | p ∈ zeroRowSet (paramJac2D φ)}

/-- Characterization of `zeroRowsOfSet φ G` via vertical neighbors. -/
theorem mem_zeroRowsOfSet_iff {m n : ℕ} (φ : Fin m × Fin n → ℝ) (G : Set (Fin m × Fin n))
    (p : Fin m × Fin n) :
    p ∈ zeroRowsOfSet φ G ↔
      p ∈ G ∧ φ p = 0 ∧ (∀ hj : p.2.1 + 1 < n, φ (p.1, ⟨p.2.1 + 1, hj⟩) = 0) ∧
        (∀ hj : 0 < p.2.1, φ (p.1, ⟨p.2.1 - 1, by omega⟩) = 0) := by
  simp only [zeroRowsOfSet, Set.mem_sep_iff]
  have hnot : p ∈ zeroRowSet (paramJac2D φ) ↔ p ∉ nonzeroRowSet (paramJac2D φ) := by
    rw [← compl_zeroRowSet_eq_nonzeroRowSet, Set.mem_compl_iff, not_not]
  rw [hnot, mem_nonzeroRowSet_paramJac2D_iff]; push Not; tauto

/-- Active column support `C_R = {q | ∃ p ∈ R, M p q ≠ 0}` of a row subset `R` of `M`. -/
@[expose] def colSupportOfRows {α β : Type*} (M : Matrix α β ℝ) (R : Set α) : Set β :=
  {q | ∃ p ∈ R, M p q ≠ 0}

theorem mem_colSupportOfRows_iff {α β : Type*} (M : Matrix α β ℝ) (R : Set α) (q : β) :
    q ∈ colSupportOfRows M R ↔ ∃ p ∈ R, M p q ≠ 0 :=
  Iff.rfl

/-- The `i`-th vertical column `g_i = {(i, j) | 0 ≤ j < n}` of the `m × n` grid. -/
@[expose] def gridCol (m n : ℕ) (i : Fin m) : Set (Fin m × Fin n) := {p | p.1 = i}

@[simp]
theorem mem_gridCol_iff {m n : ℕ} (i : Fin m) (p : Fin m × Fin n) :
    p ∈ gridCol m n i ↔ p.1 = i :=
  Iff.rfl

/-- Row index set `O_1 = G_a \ g_1` of all grid nodes outside the first column (`0 < i`). -/
@[expose] def rowsExceptFirstCol (m n : ℕ) : Set (Fin m × Fin n) := {p | 0 < p.1.1}

@[simp]
theorem mem_rowsExceptFirstCol_iff {m n : ℕ} (p : Fin m × Fin n) :
    p ∈ rowsExceptFirstCol m n ↔ 0 < p.1.1 :=
  Iff.rfl

/-- Row index set `O_m = G_a \ g_m` of all grid nodes outside the last column (`i + 1 < m`). -/
@[expose] def rowsExceptLastCol (m n : ℕ) : Set (Fin m × Fin n) := {p | p.1.1 + 1 < m}

@[simp]
theorem mem_rowsExceptLastCol_iff {m n : ℕ} (p : Fin m × Fin n) :
    p ∈ rowsExceptLastCol m n ↔ p.1.1 + 1 < m :=
  Iff.rfl

private lemma linearIndependent_rows_col_triang {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (hadj_horiz : ∀ (i₁ i₂ : Fin m) (j : Fin n),
      (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) → M (i₁, j) (i₂, j) ≠ 0)
    (hnot_adj : ∀ p q, p ≠ q → ¬ GridAdj p q → M p q = 0)
    (P : ℕ → Prop) (rank : ℕ → ℕ)
    (hpivot : ∀ k, k < m → P k → ∃ (k' : ℕ) (_hk' : k' < m),
      (k + 1 = k' ∨ k' + 1 = k) ∧
      ∀ a, a < m → P a → a ≠ k → ¬ (rank a < rank k) → a ≠ k' ∧ a + 1 ≠ k' ∧ k' + 1 ≠ a) :
    LinearIndependent ℝ
      (fun r : ({p : Fin m × Fin n | P p.1.1} : Set (Fin m × Fin n)) ↦ M r.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum ⟨⟨i, j⟩, hr⟩
  have hmain : ∀ (d k : ℕ) (hk : k < m) (hrk : P k) (hd : rank k = d) (j' : Fin n),
      c ⟨(⟨k, hk⟩, j'), hrk⟩ = 0 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk hrk hd j'
      obtain ⟨k', hk', hadj_k, htri⟩ := hpivot k hk hrk
      let i' : Fin m := ⟨k, hk⟩; let q : Fin m × Fin n := (⟨k', hk'⟩, j')
      have hcol := congrFun hsum q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
      rw [Finset.sum_eq_single ⟨(i', j'), hrk⟩] at hcol
      · exact (mul_eq_zero.mp hcol).resolve_right (hadj_horiz i' ⟨k', hk'⟩ j' hadj_k)
      · intro r _ hreq; rcases r with ⟨⟨a, b⟩, hra⟩
        by_cases hak : rank a.1 < rank k
        · rw [ih (rank a.1) (hd ▸ hak) a.1 a.2 hra rfl b, zero_mul]
        · by_cases ha_eq_k : a.1 = k
          · have hne : (a, b) ≠ q := fun h ↦ by
              have := congrArg (fun x : Fin m × Fin n ↦ x.1.1) h; dsimp [q] at this; omega
            have hnadj : ¬ GridAdj (a, b) q := by
              rw [gridAdj_iff_cases, not_or]
              refine ⟨fun ⟨hb, _⟩ ↦ hreq (Subtype.ext (Prod.ext (Fin.ext ha_eq_k) hb)),
                fun ⟨ha, _⟩ ↦ by have := congrArg Fin.val ha; dsimp [q] at this; omega⟩
            change c ⟨(a, b), hra⟩ * M (a, b) q = 0
            rw [hnot_adj (a, b) q hne hnadj, mul_zero]
          · obtain ⟨h1, h2, h3⟩ := htri a.1 a.2 hra ha_eq_k hak
            have hne : (a, b) ≠ q := fun h ↦ h1 (congrArg (fun x : Fin m × Fin n ↦ x.1.1) h)
            have hnadj : ¬ GridAdj (a, b) q := by
              rw [gridAdj_iff_cases, not_or]
              refine ⟨fun ⟨_, ha⟩ ↦ ?_, fun ⟨ha, _⟩ ↦ h1 (congrArg Fin.val ha)⟩
              dsimp [q] at ha; omega
            change c ⟨(a, b), hra⟩ * M (a, b) q = 0
            rw [hnot_adj (a, b) q hne hnadj, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  exact hmain (rank i.1) i.1 i.2 hr rfl j

/-- **Lemma 3.11 (part 1, general stencil)**: `M(O_1, :)` is row full rank for any 5-point
stencil operator `M`. -/
theorem IsStencilOp.linearIndependent_rows_O1 {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) :
    LinearIndependent ℝ (fun r : rowsExceptFirstCol m n ↦ M r.1) :=
  linearIndependent_rows_col_triang M
    (fun i₁ i₂ j hadj ↦
      (hM.adj_neg (i₁, j) (i₂, j) ((gridAdj_iff_cases _ _).mpr (Or.inl ⟨rfl, hadj⟩))).ne)
    hM.not_adj_zero (fun k ↦ 0 < k) id fun k hk hrk ↦
    ⟨k - 1, by omega, Or.inr (by omega), fun a _ _ _ _ ↦ by simp only [id_eq] at *; omega⟩

/-- **Lemma 3.11 (part 2, general stencil)**: `M(O_m, :)` is row full rank for any 5-point
stencil operator `M`. -/
theorem IsStencilOp.linearIndependent_rows_Om {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) :
    LinearIndependent ℝ (fun r : rowsExceptLastCol m n ↦ M r.1) :=
  linearIndependent_rows_col_triang M
    (fun i₁ i₂ j hadj ↦
      (hM.adj_neg (i₁, j) (i₂, j) ((gridAdj_iff_cases _ _).mpr (Or.inl ⟨rfl, hadj⟩))).ne)
    hM.not_adj_zero (fun k ↦ k + 1 < m) (fun k ↦ m - 1 - k)
    fun k hk hrk ↦ ⟨k + 1, hrk, Or.inl rfl, fun a _ _ _ _ ↦ by omega⟩

/-- Any row subset `R ⊆ O_1` has linearly independent rows for a 5-point stencil operator `M`. -/
theorem IsStencilOp.linearIndependent_rows_subset_O1 {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {R : Set (Fin m × Fin n)} (hR : R ⊆ rowsExceptFirstCol m n) :
    LinearIndependent ℝ (fun r : R ↦ M r.1) :=
  hM.linearIndependent_rows_O1.comp (Set.inclusion hR) (Set.inclusion_injective hR)

/-- Any row subset `R ⊆ O_m` has linearly independent rows for a 5-point stencil operator `M`. -/
theorem IsStencilOp.linearIndependent_rows_subset_Om {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) {R : Set (Fin m × Fin n)} (hR : R ⊆ rowsExceptLastCol m n) :
    LinearIndependent ℝ (fun r : R ↦ M r.1) :=
  hM.linearIndependent_rows_Om.comp (Set.inclusion hR) (Set.inclusion_injective hR)

/-- **Lemma 3.11 (part 1)**: When `h₁ ≠ 0`, `M(O_1, :)` is row full rank. -/
theorem linearIndependent_rows_O1 {m n : ℕ} {h₁ : ℝ} (hh₁ : h₁ ≠ 0) (h₂ : ℝ)
    (v : Fin m × Fin n → ℝ) (K : TridiagParam2D m n) (lam t : ℝ) :
    LinearIndependent ℝ
      (fun r : rowsExceptFirstCol m n ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) :=
  linearIndependent_rows_col_triang (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
    (fun i₁ i₂ j hadj ↦ by
      rw [homotopyOp2D_stiffness2D_horiz_adj h₁ h₂ v K lam t i₁ i₂ j hadj]
      exact div_ne_zero (by norm_num) (by positivity))
    (homotopyOp2D_stiffness2D_of_not_adj h₁ h₂ v K lam t)
    (fun k ↦ 0 < k) id fun k hk hrk ↦
    ⟨k - 1, by omega, Or.inr (by omega), fun a _ _ _ _ ↦ by simp only [id_eq] at *; omega⟩

/-- **Lemma 3.11 (part 2)**: When `h₁ ≠ 0`, `M(O_m, :)` is row full rank. -/
theorem linearIndependent_rows_Om {m n : ℕ} {h₁ : ℝ} (hh₁ : h₁ ≠ 0) (h₂ : ℝ)
    (v : Fin m × Fin n → ℝ) (K : TridiagParam2D m n) (lam t : ℝ) :
    LinearIndependent ℝ
      (fun r : rowsExceptLastCol m n ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) :=
  linearIndependent_rows_col_triang (homotopyOp2D (stiffness2D h₁ h₂ v) K lam t)
    (fun i₁ i₂ j hadj ↦ by
      rw [homotopyOp2D_stiffness2D_horiz_adj h₁ h₂ v K lam t i₁ i₂ j hadj]
      exact div_ne_zero (by norm_num) (by positivity))
    (homotopyOp2D_stiffness2D_of_not_adj h₁ h₂ v K lam t)
    (fun k ↦ k + 1 < m) (fun k ↦ m - 1 - k)
    fun k hk hrk ↦ ⟨k + 1, hrk, Or.inl rfl, fun a _ _ _ _ ↦ by omega⟩

/-- Any row subset `R ⊆ O_1` has linearly independent rows when `h₁ ≠ 0`. -/
theorem linearIndependent_rows_subset_O1 {m n : ℕ} {h₁ : ℝ} (hh₁ : h₁ ≠ 0) (h₂ : ℝ)
    (v : Fin m × Fin n → ℝ) (K : TridiagParam2D m n) (lam t : ℝ)
    {R : Set (Fin m × Fin n)} (hR : R ⊆ rowsExceptFirstCol m n) :
    LinearIndependent ℝ (fun r : R ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) :=
  (linearIndependent_rows_O1 hh₁ h₂ v K lam t).comp (Set.inclusion hR) (Set.inclusion_injective hR)

/-- Any row subset `R ⊆ O_m` has linearly independent rows when `h₁ ≠ 0`. -/
theorem linearIndependent_rows_subset_Om {m n : ℕ} {h₁ : ℝ} (hh₁ : h₁ ≠ 0) (h₂ : ℝ)
    (v : Fin m × Fin n → ℝ) (K : TridiagParam2D m n) (lam t : ℝ)
    {R : Set (Fin m × Fin n)} (hR : R ⊆ rowsExceptLastCol m n) :
    LinearIndependent ℝ (fun r : R ↦ homotopyOp2D (stiffness2D h₁ h₂ v) K lam t r.1) :=
  (linearIndependent_rows_Om hh₁ h₂ v K lam t).comp (Set.inclusion hR) (Set.inclusion_injective hR)

/-! ### 4. First-Column Zero Intervals, Lemma 3.12(i), and Flag Definitions (Definition 3.13) -/

/-- Maximal contiguous zero-valued component `γ = {(0, j) | t₀ ≤ j < t₀ + s}` in column `0`
(`g₁`). -/
@[expose] def IsCol0ZeroInterval {m n : ℕ} (hm : 0 < m) (φ : Fin m × Fin n → ℝ)
    (t₀ s : ℕ) : Prop :=
  t₀ + s ≤ n ∧
    (∀ (j : ℕ) (hj : j < n), t₀ ≤ j → j < t₀ + s → φ (⟨0, hm⟩, ⟨j, hj⟩) = 0) ∧
    (∀ (_ht : 0 < t₀) (h : t₀ - 1 < n), φ (⟨0, hm⟩, ⟨t₀ - 1, h⟩) ≠ 0) ∧
    (∀ (hts : t₀ + s < n), φ (⟨0, hm⟩, ⟨t₀ + s, hts⟩) ≠ 0)

/-- **Lemma 3.12(i) (general stencil)**: If `φ ≠ 0` satisfies `IsStencilOp M φ`, a zero-valued
interval in column `0` has length `s < n`. -/
theorem IsStencilOp.col0_zero_interval_lt_n {m n : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {φ : Fin m × Fin n → ℝ}
    (hM : IsStencilOp M φ) (hφne : φ ≠ 0)
    {t₀ s : ℕ} (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    s < n := by
  by_contra hns
  have hle := hγ.1
  have hs : s = n := by omega
  have ht₀ : t₀ = 0 := by omega
  have hall : ∀ (i : ℕ) (hi : i < m) (j : Fin n), φ (⟨i, hi⟩, j) = 0 := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi j
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hγ.2.1 j.1 j.2 (by omega) (by omega)
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
        simp only [Nat.succ_eq_add_one] at hi
        have hst := hM.three_neighbors ⟨i', by omega⟩ j (ih i' (by omega) (by omega) j)
        have hL : (if h : 0 < i' then φ (⟨i' - 1, by omega⟩, j) else 0) = 0 := by
          split_ifs; · exact ih (i' - 1) (by omega) (by omega) j
          · rfl
        have hD : (if h : 0 < j.1 then φ (⟨i', by omega⟩, ⟨j.1 - 1, by omega⟩) else 0) = 0 := by
          split_ifs; · exact ih i' (by omega) (by omega) _
          · rfl
        have hU : (if h : j.1 + 1 < n then φ (⟨i', by omega⟩, ⟨j.1 + 1, h⟩) else 0) = 0 := by
          split_ifs; · exact ih i' (by omega) (by omega) _
          · rfl
        have hR := hst.1 ⟨hL, hD, hU⟩
        dsimp only at hR; simp only [hi, ↓reduceDIte] at hR; exact hR
  exact hφne (funext fun ⟨i, j⟩ ↦ hall i.1 i.2 j)

/-- **Lemma 3.12(i)**: If `φ ≠ 0` solves the 2D homotopy stencil equation, a zero-valued interval
in column `0` has length `s < n`. -/
theorem col0_zero_interval_lt_n {m n : ℕ} (hm : 0 < m) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (v : Fin m × Fin n → ℝ) (β : ℝ) {K : TridiagParam2D m n}
    (hK : ∀ i (j : ℕ) (hj : 2 * j + 1 < 2 * n - 1), K (i, ⟨2 * j + 1, hj⟩) ≤ 0)
    (lam : ℝ) {t : ℝ} (ht : t < 1) (φ : Fin m × Fin n → ℝ) (hφne : φ ≠ 0)
    (hsol : (1 - t) • (randomBlockTridiag2D K *ᵥ φ) + stiffness2D h₁ h₂ v *ᵥ φ +
      (t * β) • vecCube φ - lam • φ = 0)
    {t₀ s : ℕ} (hγ : IsCol0ZeroInterval hm φ t₀ s) :
    s < n :=
  (isStencilOp_homotopyOp2D hh₁ hh₂ v β hK lam ht φ hsol).col0_zero_interval_lt_n hm hφne hγ

/-- **Definition 3.13 (bottom corner)**: Flag `F_γ = {(i, j) | i < s ∧ j < s - i}` for a zero
component `γ` starting at `(0, 0)`. -/
@[expose] def flagBottomCorner {m n : ℕ} (s : ℕ) : Set (Fin m × Fin n) :=
  {p | p.1.1 < s ∧ p.2.1 < s - p.1.1}

@[simp]
theorem mem_flagBottomCorner_iff {m n : ℕ} (s : ℕ) (p : Fin m × Fin n) :
    p ∈ (flagBottomCorner s : Set (Fin m × Fin n)) ↔ p.1.1 < s ∧ p.2.1 < s - p.1.1 :=
  Iff.rfl

/-- **Definition 3.13 (top corner)**: Flag `F_γ = {(i, j) | i < s ∧ n - s + i ≤ j}` for a zero
component `γ` ending at `(0, n - 1)`. -/
@[expose] def flagTopCorner {m : ℕ} (n s : ℕ) : Set (Fin m × Fin n) :=
  {p | p.1.1 < s ∧ n - s + p.1.1 ≤ p.2.1}

@[simp]
theorem mem_flagTopCorner_iff {m : ℕ} (n s : ℕ) (p : Fin m × Fin n) :
    p ∈ (flagTopCorner n s : Set (Fin m × Fin n)) ↔ p.1.1 < s ∧ n - s + p.1.1 ≤ p.2.1 :=
  Iff.rfl

/-- **Definition 3.13 (interior even)**: Flag `F_γ = {(i, j) | i < s / 2 ∧ t₀ + i ≤ j < t₀ + s - i}`
for an interior zero component `γ` of even length `s`. -/
@[expose] def flagInteriorEven {m n : ℕ} (t₀ s : ℕ) : Set (Fin m × Fin n) :=
  {p | p.1.1 < s / 2 ∧ t₀ + p.1.1 ≤ p.2.1 ∧ p.2.1 < t₀ + s - p.1.1}

@[simp]
theorem mem_flagInteriorEven_iff {m n : ℕ} (t₀ s : ℕ) (p : Fin m × Fin n) :
    p ∈ (flagInteriorEven t₀ s : Set (Fin m × Fin n)) ↔
      p.1.1 < s / 2 ∧ t₀ + p.1.1 ≤ p.2.1 ∧ p.2.1 < t₀ + s - p.1.1 :=
  Iff.rfl

/-- **Definition 3.13 (interior odd)**: Flag
`F_γ = {(i, j) | i < (s + 1) / 2 ∧ t₀ + i ≤ j < t₀ + s - i}` for an interior zero component `γ`
of odd length `s`. -/
@[expose] def flagInteriorOdd {m n : ℕ} (t₀ s : ℕ) : Set (Fin m × Fin n) :=
  {p | p.1.1 < (s + 1) / 2 ∧ t₀ + p.1.1 ≤ p.2.1 ∧ p.2.1 < t₀ + s - p.1.1}

@[simp]
theorem mem_flagInteriorOdd_iff {m n : ℕ} (t₀ s : ℕ) (p : Fin m × Fin n) :
    p ∈ (flagInteriorOdd t₀ s : Set (Fin m × Fin n)) ↔
      p.1.1 < (s + 1) / 2 ∧ t₀ + p.1.1 ≤ p.2.1 ∧ p.2.1 < t₀ + s - p.1.1 :=
  Iff.rfl

/-- Unique tip node `((s - 1) / 2, t₀ + (s - 1) / 2)` of an odd interior flag. -/
@[expose] def flagTip {m n : ℕ} (t₀ s : ℕ) (hm : (s - 1) / 2 < m) (hn : t₀ + (s - 1) / 2 < n) :
    Fin m × Fin n :=
  (⟨(s - 1) / 2, hm⟩, ⟨t₀ + (s - 1) / 2, hn⟩)

theorem flagTip_def {m n : ℕ} (t₀ s : ℕ) (hm : (s - 1) / 2 < m) (hn : t₀ + (s - 1) / 2 < n) :
    flagTip t₀ s hm hn = (⟨(s - 1) / 2, hm⟩, ⟨t₀ + (s - 1) / 2, hn⟩) :=
  rfl

end Papers.arxiv_2101_09043
