module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.ForestHook
public import PaperLib.Combinatorics.LabeledTree.ForestHookFormula
public import PaperLib.Combinatorics.LabeledTree.RootedForestPrufer
public import PaperLib.Combinatorics.ParkingFunction.FussCatalan
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.List

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Definitions and Basic API for Minimal `k`-Factorizations and Rooted `k`-Forests

This module establishes the foundational carriers, statistics, and basic structural identities for
the formalization of Irving and Rattan, *`$k$-Factorizations of the full cycle and generalized
Mahonian statistics on $k$-forests`* (`arXiv:2110.13906v2`).

Permutations are multiplied left-to-right via `permProdLR`, `(k + 1)`-cycles on `Fin (N + 1)` are
presented least-element-first via `cycleMin` and `cycleEntry`, and minimal `k`-factorizations of
`fullCycle (k * n)` are equipped with `areaK`, `coareaK`, `semiareaK`, and `cosemiareaK` alongside
`1`-factorization specializations and `k`-parking displacement compatibility. On the forest side,
`RootedKForest k n` specializes `SimpleGraph.DecoratedRootedForest` to `Fin k`-edge-colored rooted
forests on `Fin n` with chromatic depth/codepth (`chrK`, `cochrK`), generalized Mahonian
statistics (`invK`, `coinvK`, `majK`, `comajK`), and `k`-forest isomorphism invariance.

All results are proved under standard Lean axioms.

## Main declarations

* `permProdLR`, `fullCycle`, `IsKPlusOneCycle`, `cycleMin`, `cycleEntry`, `cycleOfTuple`:
  left-to-right permutation products, canonical full cycle, least-element-first `(k + 1)`-cycles,
  and lower/upper transposition decompositions.
* `IsMinKFactorization`, `minKFactorizations`, `IsMinFactorization`, `minFactorizations`,
  `minKFactorizationsOneEquiv`, `not_exists_shorter_kFactorization`, `minKFactorizations_nonempty`:
  minimal `k`-factorizations and `1`-factorizations, minimality of factor count, and nonemptiness.
* `leftEnd`, `rightEnd`, `area`, `coarea`, `areaK`, `coareaK`, `semiareaK`, `cosemiareaK`,
  `areaK_eq_mul_kParkingDisp`: factorization statistics, `k = 1` specializations, and `k`-parking
  displacement identity.
* `RootedForestN`, `RootedKForest`, `rootedKForestOneEquiv`, `card_rootedKForest`,
  `card_rootedForestN`, `edgeColor`, `chrK`, `cochrK`, `invK`, `coinvK`, `majK`, `comajK`,
  `IsKForestIso`: rooted `k`-forests, Prüfer enumeration, chromatic/Mahonian statistics, and
  isomorphism invariance.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 1:
  notational conventions, Mahonian statistics on rooted forests, minimal
  factorizations and lower/upper decompositions (`\label{sec:factorizations}`,
  `\eqref{eq:expdecomp}`, `\eqref{eq:upperdecomp}`), minimal `k`-factorizations and area/semiarea
  statistics, and rooted `k`-forests with chromatic and generalized Mahonian
  statistics (`\label{sec:kforests}`, `\eqref{eq:cdepth}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Left-to-Right Permutation Product and the Canonical Full Cycle -/

/-- Left-to-right product `f 0 · f 1 · ... · f (m - 1)` of a finite tuple of permutations, defined
as `((List.ofFn f).reverse).prod` so `f 0` acts first and `f (m - 1)` acts last. -/
def permProdLR {α : Type*} {m : ℕ} (f : Fin m → Equiv.Perm α) : Equiv.Perm α :=
  ((List.ofFn f).reverse).prod

/-- Definitional unfolding of `permProdLR`. -/
theorem permProdLR_def {α : Type*} {m : ℕ} (f : Fin m → Equiv.Perm α) :
    permProdLR f = ((List.ofFn f).reverse).prod := by rfl

/-- Left-to-right product of an empty tuple of permutations is `1`. -/
@[simp, grind =] theorem permProdLR_zero {α : Type*} (f : Fin 0 → Equiv.Perm α) :
    permProdLR f = 1 := by simp [permProdLR]

/-- Left-to-right product of a singleton tuple is `f 0`. -/
@[simp, grind =] theorem permProdLR_one {α : Type*} (f : Fin 1 → Equiv.Perm α) :
    permProdLR f = f 0 := by simp [permProdLR]

/-- Peeling the first factor `f 0` on the right of the group product (`f 0` acts first). -/
theorem permProdLR_succ_left {α : Type*} {m : ℕ} (f : Fin (m + 1) → Equiv.Perm α) :
    permProdLR f = permProdLR (fun i : Fin m ↦ f i.succ) * f 0 := by
  simp [permProdLR, List.ofFn_succ]

/-- Pointwise evaluation of `permProdLR`: `f 0` acts first, followed by the remaining factors. -/
theorem permProdLR_succ_left_apply {α : Type*} {m : ℕ} (f : Fin (m + 1) → Equiv.Perm α) (x : α) :
    permProdLR f x = permProdLR (fun i : Fin m ↦ f i.succ) (f 0 x) := by
  rw [permProdLR_succ_left, Equiv.Perm.mul_apply]

/-- Peeling the last factor `f (Fin.last m)` on the left of the group product (`f (Fin.last m)`
acts last). -/
theorem permProdLR_succ_right {α : Type*} {m : ℕ} (f : Fin (m + 1) → Equiv.Perm α) :
    permProdLR f = f (Fin.last m) * permProdLR (fun i : Fin m ↦ f i.castSucc) := by
  induction m with
  | zero => rw [permProdLR_one, permProdLR_zero, mul_one]; rfl
  | succ m ih =>
    have hfun : (fun i : Fin m ↦ f i.castSucc.succ) = (fun i : Fin m ↦ f i.succ.castSucc) :=
      funext fun i ↦ congrArg f (Fin.succ_castSucc i)
    rw [permProdLR_succ_left, ih (fun i : Fin (m + 1) ↦ f i.succ), hfun, mul_assoc]
    change f (Fin.last (m + 1)) * (permProdLR (fun i : Fin m ↦ f i.succ.castSucc) *
      f (0 : Fin (m + 1)).castSucc) = _
    rw [← permProdLR_succ_left (fun i : Fin (m + 1) ↦ f i.castSucc)]

/-- Conjugation by an equivalence `e : α ≃ β` distributes over `permProdLR`. -/
theorem permProdLR_permCongr {α β : Type*} (e : α ≃ β) {m : ℕ} (f : Fin m → Equiv.Perm α) :
    permProdLR (fun i : Fin m ↦ e.permCongr (f i)) = e.permCongr (permProdLR f) := by
  induction m with
  | zero => ext y; simp
  | succ m ih =>
    rw [permProdLR_succ_left, permProdLR_succ_left, ih]
    ext y; simp [Equiv.permCongr_apply]

private theorem permProdLR_add {α : Type*} {a b : ℕ} (g : Fin (a + b) → Equiv.Perm α) :
    permProdLR g =
      permProdLR (fun r : Fin b ↦ g ⟨a + r.1, Nat.add_lt_add_left r.2 a⟩) *
        permProdLR (fun i : Fin a ↦ g ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) := by
  induction b with
  | zero =>
    rw [permProdLR_zero, one_mul]
    exact congrArg permProdLR (funext fun i ↦ congrArg g (Fin.ext rfl))
  | succ b ih =>
    rw [permProdLR_succ_right (m := a + b) g, permProdLR_succ_right (m := b),
      ih (fun idx : Fin (a + b) ↦ g idx.castSucc), mul_assoc]
    rfl

/-- Associativity of `permProdLR` across `n` contiguous blocks of length `k`. -/
theorem permProdLR_blocks {α : Type*} {k n : ℕ} (g : Fin (k * n) → Equiv.Perm α) :
    permProdLR g = permProdLR (fun j : Fin n ↦ permProdLR (fun r : Fin k ↦
      g ⟨j.1 * k + r.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
          (Nat.mul_comm n k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩)) := by
  induction n with
  | zero => cases Nat.mul_zero k; simp
  | succ n ih =>
    let g' : Fin (k * n + k) → Equiv.Perm α := fun idx ↦
      g ⟨idx.1, by have := idx.2; linarith [Nat.mul_succ k n]⟩
    have hg : permProdLR g = permProdLR g' := by cases Nat.mul_succ k n; rfl
    rw [hg, permProdLR_add (a := k * n) (b := k) g', permProdLR_succ_right (m := n),
      ih (fun idx : Fin (k * n) ↦ g ⟨idx.1,
        Nat.lt_of_lt_of_le idx.2 (Nat.mul_le_mul_left k (Nat.le_succ n))⟩)]
    congr 1
    refine congrArg permProdLR (funext fun r ↦ congrArg g (Fin.ext ?_))
    simp [Fin.last, Nat.mul_comm]

/-- The canonical full cycle `(0 1 2 ... m)` on `Fin (m + 1)`. -/
def fullCycle (m : ℕ) : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1)

/-- Definitional unfolding of `fullCycle`. -/
theorem fullCycle_def (m : ℕ) : fullCycle m = finRotate (m + 1) := by rfl

/-- At `m = 0`, `fullCycle 0` on `Fin 1` is `1`. -/
@[simp, grind =] theorem fullCycle_zero : fullCycle 0 = 1 :=
  Equiv.Perm.ext fun x ↦ Fin.ext (by have := x.2; omega)

/-- On any `x : Fin (m + 1)` with `x.1 < m`, `fullCycle m` increments `x` by `1`. -/
theorem fullCycle_apply_lt {m : ℕ} (x : Fin (m + 1)) (hx : x.1 < m) :
    fullCycle m x = ⟨x.1 + 1, Nat.add_lt_add_right hx 1⟩ :=
  finRotate_of_lt hx

/-- At `Fin.last m`, `fullCycle m` wraps back to `0`. -/
@[simp] theorem fullCycle_apply_last (m : ℕ) : fullCycle m (Fin.last m) = 0 := by
  rw [fullCycle_def, finRotate_last]

/-! ### 2. Least-Element-First Cycles and Minimal `k`-Factorizations -/

/-- A permutation `τ` on `Fin (N + 1)` is a `(k + 1)`-cycle if it is a single cycle of support
cardinality `k + 1`. -/
def IsKPlusOneCycle (k : ℕ) {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) : Prop :=
  τ.IsCycle ∧ τ.support.card = k + 1

/-- Definitional unfolding of `IsKPlusOneCycle`. -/
theorem isKPlusOneCycle_def (k : ℕ) {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) :
    IsKPlusOneCycle k τ = (τ.IsCycle ∧ τ.support.card = k + 1) := by rfl

/-- Logical characterization of `IsKPlusOneCycle`. -/
@[simp, grind =] theorem isKPlusOneCycle_iff {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))} :
    IsKPlusOneCycle k τ ↔ τ.IsCycle ∧ τ.support.card = k + 1 := by rfl

/-- A `(k + 1)`-cycle is a cycle. -/
theorem IsKPlusOneCycle.isCycle {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (h : IsKPlusOneCycle k τ) : τ.IsCycle := h.1

/-- Support cardinality of a `(k + 1)`-cycle. -/
theorem IsKPlusOneCycle.card_support {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (h : IsKPlusOneCycle k τ) : τ.support.card = k + 1 := h.2

/-- Every `(k + 1)`-cycle forces `1 ≤ k`. -/
theorem IsKPlusOneCycle.one_le {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (h : IsKPlusOneCycle k τ) : 1 ≤ k := by
  have h2 := h.1.two_le_card_support; have h3 := h.2; omega

/-- Every `(k + 1)`-cycle has nonempty support. -/
theorem IsKPlusOneCycle.support_nonempty {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (h : IsKPlusOneCycle k τ) : τ.support.Nonempty :=
  Finset.card_pos.mp (by rw [h.2]; exact Nat.succ_pos k)

/-- At `k = 1`, `IsKPlusOneCycle 1 τ` is equivalent to `τ.IsSwap`. -/
theorem isKPlusOneCycle_one_iff_isSwap {N : ℕ} {τ : Equiv.Perm (Fin (N + 1))} :
    IsKPlusOneCycle 1 τ ↔ τ.IsSwap := by
  rw [isKPlusOneCycle_iff, Equiv.Perm.card_support_eq_two]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isCycle, h⟩⟩

/-- For `a < b` in `Fin (N + 1)`, `Equiv.swap a b` is a `2`-cycle (`IsKPlusOneCycle 1`). -/
theorem isKPlusOneCycle_one_swap {N : ℕ} {a b : Fin (N + 1)} (h : a < b) :
    IsKPlusOneCycle 1 (Equiv.swap a b) :=
  isKPlusOneCycle_one_iff_isSwap.mpr ⟨a, b, h.ne, rfl⟩

/-- Least element of the support of `τ` on `Fin (N + 1)` (defaulting to `0` when `τ = 1`). -/
def cycleMin {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) : Fin (N + 1) :=
  if h : τ.support.Nonempty then τ.support.min' h else 0

/-- Definitional unfolding of `cycleMin`. -/
theorem cycleMin_def {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) :
    cycleMin τ = if h : τ.support.Nonempty then τ.support.min' h else 0 := by rfl

/-- Formula for `cycleMin` when `τ.support` is nonempty. -/
theorem cycleMin_of_support_nonempty {N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (h : τ.support.Nonempty) : cycleMin τ = τ.support.min' h := by
  rw [cycleMin_def]; split_ifs; rfl

/-- `cycleMin τ` lies in `τ.support` whenever `τ.support` is nonempty. -/
theorem cycleMin_mem_support {N : ℕ} {τ : Equiv.Perm (Fin (N + 1))} (h : τ.support.Nonempty) :
    cycleMin τ ∈ τ.support := by
  rw [cycleMin_of_support_nonempty h]; exact Finset.min'_mem τ.support h

/-- `cycleMin τ` is at most every element of `τ.support`. -/
theorem cycleMin_le_of_mem_support {N : ℕ} {τ : Equiv.Perm (Fin (N + 1))} {x : Fin (N + 1)}
    (hx : x ∈ τ.support) : cycleMin τ ≤ x := by
  rw [cycleMin_of_support_nonempty ⟨x, hx⟩]; exact Finset.min'_le τ.support x hx

/-- For `a < b`, the least moved point of `Equiv.swap a b` is `a`. -/
@[simp] theorem cycleMin_swap_of_lt {N : ℕ} {a b : Fin (N + 1)} (h : a < b) :
    cycleMin (Equiv.swap a b) = a := by
  have hsupp : (Equiv.swap a b).support = {a, b} := Equiv.Perm.support_swap h.ne
  have ha : a ∈ (Equiv.swap a b).support := by simp [hsupp]
  have hle : cycleMin (Equiv.swap a b) ≤ a := cycleMin_le_of_mem_support ha
  have hmem : cycleMin (Equiv.swap a b) ∈ ({a, b} : Finset (Fin (N + 1))) :=
    hsupp ▸ cycleMin_mem_support ⟨a, ha⟩
  rcases Finset.mem_insert.mp hmem with heq | hb
  · exact heq
  · exact absurd ((Finset.mem_singleton.mp hb) ▸ hle) (not_le.mpr h)

/-- The `i`-th entry `(τ ^ i) (cycleMin τ)` in the least-element-first presentation of `τ`. -/
def cycleEntry (k : ℕ) {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) (i : Fin (k + 1)) : Fin (N + 1) :=
  (τ ^ i.1) (cycleMin τ)

/-- Unapplied definitional unfolding of `cycleEntry`. -/
theorem cycleEntry_def (k : ℕ) {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) :
    cycleEntry k τ = fun i : Fin (k + 1) ↦ (τ ^ i.1) (cycleMin τ) := by rfl

/-- Applied definitional unfolding of `cycleEntry`. -/
theorem cycleEntry_apply (k : ℕ) {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) (i : Fin (k + 1)) :
    cycleEntry k τ i = (τ ^ i.1) (cycleMin τ) := by rfl

/-- The `0`-th entry of `cycleEntry k τ` is `cycleMin τ`. -/
@[simp, grind =] theorem cycleEntry_zero (k : ℕ) {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) :
    cycleEntry k τ 0 = cycleMin τ := by simp [cycleEntry]

/-- When `1 ≤ k`, `cycleEntry k τ 1 = τ (cycleMin τ)`. -/
theorem cycleEntry_one {k N : ℕ} (hk : 1 ≤ k) (τ : Equiv.Perm (Fin (N + 1))) :
    cycleEntry k τ 1 = τ (cycleMin τ) := by
  have h1 : (1 : Fin (k + 1)).1 = 1 := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)
  rw [cycleEntry_apply, h1, pow_one]

/-- Stepping from `r.castSucc` to `r.succ` in `cycleEntry k τ` applies `τ`. -/
theorem cycleEntry_succ {k N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) (r : Fin k) :
    cycleEntry k τ r.succ = τ (cycleEntry k τ r.castSucc) := by
  rw [cycleEntry_apply, cycleEntry_apply, Fin.val_succ, pow_succ', Equiv.Perm.mul_apply]; rfl

/-- The `0`-th entry of `Equiv.swap a b` (`a < b`) is `a`. -/
theorem cycleEntry_swap_zero {N : ℕ} {a b : Fin (N + 1)} (h : a < b) :
    cycleEntry 1 (Equiv.swap a b) 0 = a := by simp [h]

/-- The `1`-st entry of `Equiv.swap a b` (`a < b`) is `b`. -/
@[simp] theorem cycleEntry_swap_one {N : ℕ} {a b : Fin (N + 1)} (h : a < b) :
    cycleEntry 1 (Equiv.swap a b) 1 = b := by
  rw [cycleEntry_one le_rfl, cycleMin_swap_of_lt h, Equiv.swap_apply_left]

/-- Every entry `cycleEntry k τ i` of a `(k + 1)`-cycle `τ` lies in `τ.support`. -/
theorem IsKPlusOneCycle.cycleEntry_mem_support {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) (i : Fin (k + 1)) : cycleEntry k τ i ∈ τ.support := by
  rw [cycleEntry_apply]
  have h0 : cycleMin τ ∈ τ.support := cycleMin_mem_support hτ.support_nonempty
  induction i.1 with
  | zero => simpa using h0
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact Equiv.Perm.apply_mem_support.mpr ih

/-- For a `(k + 1)`-cycle `τ`, `cycleEntry k τ : Fin (k + 1) → Fin (N + 1)` is injective. -/
theorem IsKPlusOneCycle.injective_cycleEntry {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) : Function.Injective (cycleEntry k τ) := by
  have hord : orderOf τ = k + 1 := hτ.isCycle.orderOf.trans hτ.card_support
  have h0 : cycleMin τ ∈ τ.support := cycleMin_mem_support hτ.support_nonempty
  have hfix : ∀ {m : ℕ}, 0 < m → m < k + 1 → (τ ^ m) (cycleMin τ) ≠ cycleMin τ := by
    intro m hm_pos hm_lt heq
    have hpow_one : τ ^ m = 1 := Equiv.Perm.ext fun y ↦ by
      by_cases hy : y ∈ τ.support
      · obtain ⟨r, hr⟩ := hτ.isCycle.sameCycle (Equiv.Perm.mem_support.mp h0)
          (Equiv.Perm.mem_support.mp hy)
        rw [← hr, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply]
        rw [show (τ ^ m : Equiv.Perm (Fin (N + 1))) * τ ^ r = τ ^ r * τ ^ m by
          rw [← zpow_natCast, ← zpow_add, Int.add_comm (m : ℤ) r, zpow_add, zpow_natCast]]
        simpa [Equiv.Perm.mul_apply] using congrArg (τ ^ r) heq
      · have hfy : τ y = y := Equiv.Perm.notMem_support.mp hy
        have hiter : ∀ t : ℕ, (τ ^ t) y = y := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', Equiv.Perm.mul_apply, iht, hfy]
        exact (hiter m).trans (Equiv.Perm.one_apply y).symm
    have := orderOf_le_of_pow_eq_one hm_pos hpow_one
    omega
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have h1 : (τ ^ j.1) (cycleMin τ) = (τ ^ i.1) (cycleMin τ) := hij.symm
    rw [show j.1 = i.1 + (j.1 - i.1) from (Nat.add_sub_of_le hlt.le).symm,
      pow_add, Equiv.Perm.mul_apply] at h1
    exact hfix (by omega) (by omega) ((τ ^ i.1).injective h1)
  · have h1 : (τ ^ i.1) (cycleMin τ) = (τ ^ j.1) (cycleMin τ) := hij
    rw [show i.1 = j.1 + (i.1 - j.1) from (Nat.add_sub_of_le hgt.le).symm,
      pow_add, Equiv.Perm.mul_apply] at h1
    exact hfix (by omega) (by omega) ((τ ^ j.1).injective h1)

/-- The image of `cycleEntry k τ` equals `τ.support` when `IsKPlusOneCycle k τ`. -/
theorem IsKPlusOneCycle.image_cycleEntry_eq_support {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) : Finset.univ.image (cycleEntry k τ) = τ.support := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hτ.cycleEntry_mem_support i
  · rw [Finset.card_image_of_injective _ hτ.injective_cycleEntry, Finset.card_univ,
      Fintype.card_fin, hτ.card_support]

/-- In a `(k + 1)`-cycle `τ`, `cycleEntry k τ 0 < cycleEntry k τ i` for every `i ≠ 0`. -/
theorem IsKPlusOneCycle.cycleEntry_zero_lt {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) {i : Fin (k + 1)} (hi : i ≠ 0) :
    cycleEntry k τ 0 < cycleEntry k τ i :=
  lt_of_le_of_ne (cycleEntry_zero k τ ▸ cycleMin_le_of_mem_support (hτ.cycleEntry_mem_support i))
    (hτ.injective_cycleEntry.ne hi.symm)

/-- Applying a `(k + 1)`-cycle `τ` to `cycleEntry k τ (Fin.last k)` returns `cycleEntry k τ 0`. -/
theorem IsKPlusOneCycle.apply_cycleEntry_last {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) : τ (cycleEntry k τ (Fin.last k)) = cycleEntry k τ 0 := by
  have hord : orderOf τ = k + 1 := hτ.isCycle.orderOf.trans hτ.card_support
  rw [cycleEntry_apply, cycleEntry_zero, Fin.val_last, ← Equiv.Perm.mul_apply, ← pow_succ',
    ← hord, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Cycle `(a 0, a 1, ..., a k)` formed from a `(k + 1)`-tuple `a : Fin (k + 1) → Fin (N + 1)`. -/
def cycleOfTuple {k N : ℕ} (a : Fin (k + 1) → Fin (N + 1)) : Equiv.Perm (Fin (N + 1)) :=
  (List.ofFn a).formPerm

/-- Definitional unfolding of `cycleOfTuple`. -/
theorem cycleOfTuple_def {k N : ℕ} (a : Fin (k + 1) → Fin (N + 1)) :
    cycleOfTuple a = (List.ofFn a).formPerm := by rfl

/-- On an injective tuple `a`, `cycleOfTuple a` sends `a r.castSucc` to `a r.succ`. -/
theorem cycleOfTuple_apply_castSucc {k N : ℕ} {a : Fin (k + 1) → Fin (N + 1)}
    (ha : Function.Injective a) (r : Fin k) : cycleOfTuple a (a r.castSucc) = a r.succ := by
  have h := List.formPerm_apply_lt_getElem (List.ofFn a) (List.nodup_ofFn.mpr ha) r.1
    (by simp [r.2])
  simp only [List.getElem_ofFn] at h
  exact h

/-- `cycleOfTuple a` sends the final entry `a (Fin.last k)` to `a 0`. -/
theorem cycleOfTuple_apply_last {k N : ℕ} (a : Fin (k + 1) → Fin (N + 1)) :
    cycleOfTuple a (a (Fin.last k)) = a 0 := by
  have hne : List.ofFn a ≠ [] := List.ofFn_succ (f := a) ▸ List.cons_ne_nil _ _
  have hlast : (List.ofFn a).getLast hne = a (Fin.last k) := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
    rfl
  rw [cycleOfTuple_def, ← hlast]
  have hcons : List.ofFn a = a 0 :: List.ofFn (fun i : Fin k ↦ a i.succ) := List.ofFn_succ
  have hgl : (List.ofFn a).getLast hne =
      (a 0 :: List.ofFn (fun i : Fin k ↦ a i.succ)).getLast (List.cons_ne_nil _ _) := by
    congr 1
  rw [hgl, hcons]
  exact List.formPerm_apply_getLast (a 0) (List.ofFn (fun i : Fin k ↦ a i.succ))

/-- `cycleOfTuple a` fixes every point outside `Set.range a`. -/
theorem cycleOfTuple_apply_of_notMem_range {k N : ℕ} (a : Fin (k + 1) → Fin (N + 1))
    {x : Fin (N + 1)} (hx : x ∉ Set.range a) : cycleOfTuple a x = x := by
  rw [cycleOfTuple_def]
  apply List.formPerm_apply_of_notMem
  rw [List.mem_ofFn]
  exact hx

/-- Lower swap product `(a 0, a 1)(a 0, a 2)...(a 0, a k)` equals `cycleOfTuple a` for any
injective tuple `a`. -/
theorem permProdLR_lower_swaps_eq_cycleOfTuple {k N : ℕ} {a : Fin (k + 1) → Fin (N + 1)}
    (ha : Function.Injective a) :
    permProdLR (fun r : Fin k ↦ Equiv.swap (a 0) (a r.succ)) = cycleOfTuple a := by
  induction k with
  | zero => ext x; simp [cycleOfTuple]
  | succ k ih =>
    rw [permProdLR_succ_right, Fin.succ_last]
    let a' : Fin (k + 1) → Fin (N + 1) := fun i ↦ a i.castSucc
    have ha' : Function.Injective a' := ha.comp (Fin.castSucc_injective (k + 1))
    have hcast : (fun r : Fin k ↦ Equiv.swap (a 0) (a r.castSucc.succ)) =
        (fun r : Fin k ↦ Equiv.swap (a' 0) (a' r.succ)) :=
      funext fun r ↦ by dsimp only [a']; rw [Fin.succ_castSucc]; rfl
    rw [hcast, ih ha']
    ext x
    by_cases hx : x ∈ Set.range a
    · rcases hx with ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last =>
        have hnot : a (Fin.last (k + 1)) ∉ Set.range a' :=
          fun ⟨j, hj⟩ ↦ Fin.castSucc_ne_last j (ha hj)
        rw [Equiv.Perm.mul_apply, cycleOfTuple_apply_of_notMem_range a' hnot,
          Equiv.swap_apply_right, cycleOfTuple_apply_last a]
      | cast r =>
        induction r using Fin.lastCases with
        | last =>
          have hl : cycleOfTuple a' (a' (Fin.last k)) = a 0 := cycleOfTuple_apply_last a'
          rw [Equiv.Perm.mul_apply]
          change (Equiv.swap (a 0) (a (Fin.last (k + 1))) (cycleOfTuple a' (a' (Fin.last k)))).1 =
            (cycleOfTuple a (a (Fin.last k).castSucc)).1
          rw [hl, Equiv.swap_apply_left, cycleOfTuple_apply_castSucc ha (Fin.last k),
            Fin.succ_last]
        | cast s =>
          have hs : cycleOfTuple a' (a' s.castSucc) = a s.succ.castSucc :=
            cycleOfTuple_apply_castSucc ha' s
          have hne0 : a s.succ.castSucc ≠ a 0 :=
            ha.ne fun heq ↦ Fin.succ_ne_zero s (Fin.castSucc_injective _ heq)
          have hnel : a s.succ.castSucc ≠ a (Fin.last (k + 1)) :=
            ha.ne (Fin.castSucc_ne_last s.succ)
          rw [Equiv.Perm.mul_apply]
          change (Equiv.swap (a 0) (a (Fin.last (k + 1))) (cycleOfTuple a' (a' s.castSucc))).1 = _
          rw [hs, Equiv.swap_apply_of_ne_of_ne hne0 hnel,
            cycleOfTuple_apply_castSucc ha s.castSucc, Fin.succ_castSucc]
    · have hx' : x ∉ Set.range a' := fun ⟨j, hj⟩ ↦ hx ⟨j.castSucc, hj⟩
      have hne0 : x ≠ a 0 := fun h ↦ hx ⟨0, h.symm⟩
      have hnel : x ≠ a (Fin.last (k + 1)) := fun h ↦ hx ⟨Fin.last (k + 1), h.symm⟩
      rw [Equiv.Perm.mul_apply, cycleOfTuple_apply_of_notMem_range a' hx',
        Equiv.swap_apply_of_ne_of_ne hne0 hnel, cycleOfTuple_apply_of_notMem_range a hx]

/-- Upper swap product `(a 0, a k)(a 1, a k)...(a (k - 1), a k)` equals `cycleOfTuple a` for any
injective tuple `a`. -/
theorem permProdLR_upper_swaps_eq_cycleOfTuple {k N : ℕ} {a : Fin (k + 1) → Fin (N + 1)}
    (ha : Function.Injective a) :
    permProdLR (fun r : Fin k ↦ Equiv.swap (a r.castSucc) (a (Fin.last k))) = cycleOfTuple a := by
  induction k with
  | zero => ext x; simp [cycleOfTuple]
  | succ k ih =>
    rw [permProdLR_succ_left]
    let a' : Fin (k + 1) → Fin (N + 1) := fun i ↦ a i.succ
    have ha' : Function.Injective a' := ha.comp (Fin.succ_injective (k + 1))
    have hcast : (fun r : Fin k ↦ Equiv.swap (a r.succ.castSucc) (a (Fin.last (k + 1)))) =
        (fun r : Fin k ↦ Equiv.swap (a' r.castSucc) (a' (Fin.last k))) :=
      funext fun r ↦ by dsimp only [a']; rw [← Fin.succ_castSucc, Fin.succ_last]
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [hcast, ih ha', h0]
    ext x
    by_cases hx : x ∈ Set.range a
    · rcases hx with ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero =>
        have hl : a (Fin.last (k + 1)) = a' (Fin.last k) := by dsimp only [a']; rw [Fin.succ_last]
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hl, cycleOfTuple_apply_last a']
        change (a' 0).1 = (cycleOfTuple a (a (0 : Fin (k + 1)).castSucc)).1
        rw [cycleOfTuple_apply_castSucc ha 0]
      | succ j =>
        induction j using Fin.lastCases with
        | last =>
          have hnot : a 0 ∉ Set.range a' := fun ⟨m, hm⟩ ↦ Fin.succ_ne_zero m (ha hm)
          rw [Fin.succ_last, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            cycleOfTuple_apply_of_notMem_range a' hnot, cycleOfTuple_apply_last a]
        | cast s =>
          have hne0 : a s.castSucc.succ ≠ a 0 := ha.ne (Fin.succ_ne_zero _)
          have hnel : a s.castSucc.succ ≠ a (Fin.last (k + 1)) := ha.ne fun heq ↦ by
            have := congrArg Fin.val heq; simp [Fin.last] at this; have := s.2; omega
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hnel]
          change (cycleOfTuple a' (a' s.castSucc)).1 = (cycleOfTuple a (a s.castSucc.succ)).1
          rw [cycleOfTuple_apply_castSucc ha' s, Fin.succ_castSucc,
            cycleOfTuple_apply_castSucc ha s.succ]
    · have hx' : x ∉ Set.range a' := fun ⟨j, hj⟩ ↦ hx ⟨j.succ, hj⟩
      have hne0 : x ≠ a 0 := fun h ↦ hx ⟨0, h.symm⟩
      have hnel : x ≠ a (Fin.last (k + 1)) := fun h ↦ hx ⟨Fin.last (k + 1), h.symm⟩
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hnel,
        cycleOfTuple_apply_of_notMem_range a' hx', cycleOfTuple_apply_of_notMem_range a hx]

/-- Reconstructing `τ` from its least-element-first tuple `cycleEntry k τ`. -/
theorem IsKPlusOneCycle.cycleOfTuple_cycleEntry {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) : cycleOfTuple (cycleEntry k τ) = τ := by
  have hinj := hτ.injective_cycleEntry
  refine Equiv.Perm.ext fun x ↦ ?_
  by_cases hx : x ∈ τ.support
  · rw [← hτ.image_cycleEntry_eq_support, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [cycleOfTuple_apply_last, hτ.apply_cycleEntry_last]
    | cast r => rw [cycleOfTuple_apply_castSucc hinj r, cycleEntry_succ]
  · have hnot : x ∉ Set.range (cycleEntry k τ) := fun ⟨i, hi⟩ ↦
      hx (hi ▸ hτ.cycleEntry_mem_support i)
    rw [cycleOfTuple_apply_of_notMem_range _ hnot, Equiv.Perm.notMem_support.mp hx]

/-- Lower swap decomposition `(a₀ a₁)(a₀ a₂)...(a₀ aₖ) = τ` of a `(k + 1)`-cycle `τ`. -/
theorem IsKPlusOneCycle.permProdLR_lower_swaps {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) :
    permProdLR (fun r : Fin k ↦ Equiv.swap (cycleEntry k τ 0) (cycleEntry k τ r.succ)) = τ :=
  (permProdLR_lower_swaps_eq_cycleOfTuple hτ.injective_cycleEntry).trans
    hτ.cycleOfTuple_cycleEntry

/-- Upper swap decomposition `(a₀ aₖ)(a₁ aₖ)...(aₖ₋₁ aₖ) = τ` of a `(k + 1)`-cycle `τ`. -/
theorem IsKPlusOneCycle.permProdLR_upper_swaps {k N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle k τ) :
    permProdLR (fun r : Fin k ↦
      Equiv.swap (cycleEntry k τ r.castSucc) (cycleEntry k τ (Fin.last k))) = τ :=
  (permProdLR_upper_swaps_eq_cycleOfTuple hτ.injective_cycleEntry).trans
    hτ.cycleOfTuple_cycleEntry

/-- Any injective `(k + 1)`-tuple `a` (`1 ≤ k`) with least entry `a 0` defines a `(k + 1)`-cycle
`cycleOfTuple a` whose least-element-first entry tuple is `a`. -/
theorem isKPlusOneCycle_cycleOfTuple {k N : ℕ} (hk : 1 ≤ k) {a : Fin (k + 1) → Fin (N + 1)}
    (ha : Function.Injective a) (hmin : ∀ i : Fin (k + 1), a 0 ≤ a i) :
    IsKPlusOneCycle k (cycleOfTuple a) ∧ cycleEntry k (cycleOfTuple a) = a := by
  have hpow : ∀ (m : ℕ) (hm : m < k + 1), ((cycleOfTuple a) ^ m) (a 0) = a ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hm)]
      exact cycleOfTuple_apply_castSucc ha ⟨m, Nat.lt_of_succ_lt_succ hm⟩
  have hnodup : (List.ofFn a).Nodup := List.nodup_ofFn.mpr ha
  have hsupp : (cycleOfTuple a).support = Finset.univ.image a := by
    rw [cycleOfTuple_def, List.support_formPerm_of_nodup (List.ofFn a) hnodup (fun x hx ↦ by
      have := congrArg List.length hx; simp at this; omega)]
    ext y; rw [List.mem_toFinset, List.mem_ofFn]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hcyc : (cycleOfTuple a).IsCycle := by
    refine ⟨a 0, ?_, fun y hy ↦ ?_⟩
    · rw [show a 0 = a (⟨0, hk⟩ : Fin k).castSucc from rfl,
        cycleOfTuple_apply_castSucc ha ⟨0, hk⟩]
      exact ha.ne (Fin.succ_ne_zero _)
    · have hyr : y ∈ Set.range a := by
        by_contra hnr; exact hy (cycleOfTuple_apply_of_notMem_range a hnr)
      rcases hyr with ⟨i, rfl⟩
      exact ⟨(i.1 : ℤ), by rw [zpow_natCast]; exact hpow i.1 i.2⟩
  have hcard : (cycleOfTuple a).support.card = k + 1 := by
    rw [hsupp, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨hcyc, hcard⟩, ?_⟩
  have ha0 : a 0 ∈ (cycleOfTuple a).support :=
    hsupp ▸ Finset.mem_image_of_mem a (Finset.mem_univ 0)
  have hmin_eq : cycleMin (cycleOfTuple a) = a 0 := by
    apply le_antisymm (cycleMin_le_of_mem_support ha0)
    have hmem := cycleMin_mem_support ⟨a 0, ha0⟩
    rw [hsupp, Finset.mem_image] at hmem
    rcases hmem with ⟨i, _, hi⟩; exact hi ▸ hmin i
  funext i; rw [cycleEntry_apply, hmin_eq]; exact hpow i.1 i.2

/-- Minimal `k`-factorization predicate on `Fin n → Equiv.Perm (Fin (k * n + 1))`. -/
def IsMinKFactorization (k n : ℕ) (f : Fin n → Equiv.Perm (Fin (k * n + 1))) : Prop :=
  (∀ j : Fin n, IsKPlusOneCycle k (f j)) ∧ permProdLR f = fullCycle (k * n)

/-- Definitional unfolding of `IsMinKFactorization`. -/
theorem isMinKFactorization_def (k n : ℕ) (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    IsMinKFactorization k n f =
      ((∀ j : Fin n, IsKPlusOneCycle k (f j)) ∧ permProdLR f = fullCycle (k * n)) := by rfl

/-- Logical characterization of `IsMinKFactorization`. -/
@[simp, grind =]
theorem isMinKFactorization_iff {k n : ℕ} {f : Fin n → Equiv.Perm (Fin (k * n + 1))} :
    IsMinKFactorization k n f ↔
      (∀ j : Fin n, IsKPlusOneCycle k (f j)) ∧ permProdLR f = fullCycle (k * n) := by rfl

/-- Finite set `𝓕_n^k` of minimal `k`-factorizations of `fullCycle (k * n)`. -/
noncomputable def minKFactorizations (k n : ℕ) :
    Finset (Fin n → Equiv.Perm (Fin (k * n + 1))) := by
  classical exact Finset.univ.filter (IsMinKFactorization k n)

/-- Membership in `minKFactorizations k n`. -/
@[simp, grind =]
theorem mem_minKFactorizations {k n : ℕ} {f : Fin n → Equiv.Perm (Fin (k * n + 1))} :
    f ∈ minKFactorizations k n ↔ IsMinKFactorization k n f := by
  classical simp [minKFactorizations]

/-- Minimal transposition factorization predicate (`k = 1`) on
`Fin n → Equiv.Perm (Fin (n + 1))`. -/
def IsMinFactorization (n : ℕ) (f : Fin n → Equiv.Perm (Fin (n + 1))) : Prop :=
  (∀ j : Fin n, IsKPlusOneCycle 1 (f j)) ∧ permProdLR f = fullCycle n

/-- Definitional unfolding of `IsMinFactorization`. -/
theorem isMinFactorization_def (n : ℕ) (f : Fin n → Equiv.Perm (Fin (n + 1))) :
    IsMinFactorization n f =
      ((∀ j : Fin n, IsKPlusOneCycle 1 (f j)) ∧ permProdLR f = fullCycle n) := by rfl

/-- Logical characterization of `IsMinFactorization`. -/
@[simp, grind =]
theorem isMinFactorization_iff {n : ℕ} {f : Fin n → Equiv.Perm (Fin (n + 1))} :
    IsMinFactorization n f ↔
      (∀ j : Fin n, IsKPlusOneCycle 1 (f j)) ∧ permProdLR f = fullCycle n := by rfl

/-- Finite set `𝓕_n` of minimal transposition factorizations of `fullCycle n`. -/
noncomputable def minFactorizations (n : ℕ) :
    Finset (Fin n → Equiv.Perm (Fin (n + 1))) := by
  classical exact Finset.univ.filter (IsMinFactorization n)

/-- Membership in `minFactorizations n`. -/
@[simp, grind =]
theorem mem_minFactorizations {n : ℕ} {f : Fin n → Equiv.Perm (Fin (n + 1))} :
    f ∈ minFactorizations n ↔ IsMinFactorization n f := by
  classical simp [minFactorizations]

private theorem isKPlusOneCycle_permCongr_finCongr {k M N : ℕ} (hMN : M + 1 = N + 1)
    (τ : Equiv.Perm (Fin (M + 1))) :
    IsKPlusOneCycle k ((finCongr hMN).permCongr τ) ↔ IsKPlusOneCycle k τ := by
  cases Nat.succ.inj hMN; rfl

private theorem permCongr_finCongr_fullCycle {M N : ℕ} (hMN : M = N) :
    (finCongr (congrArg (· + 1) hMN)).permCongr (fullCycle M) = fullCycle N := by
  cases hMN; rfl

/-- Canonical identification `𝓕_n^1 ≃ 𝓕_n` induced by `1 * n = n`. -/
def minKFactorizationsOneEquiv (n : ℕ) :
    {f // f ∈ minKFactorizations 1 n} ≃ {f // f ∈ minFactorizations n} where
  toFun f := ⟨fun j ↦ (finCongr (congrArg (· + 1) (one_mul n))).permCongr (f.1 j), by
    rcases mem_minKFactorizations.mp f.2 with ⟨hcyc, hprod⟩
    refine mem_minFactorizations.mpr ⟨fun j ↦ (isKPlusOneCycle_permCongr_finCongr _ _).mpr
      (hcyc j), ?_⟩
    rw [permProdLR_permCongr, hprod, permCongr_finCongr_fullCycle (one_mul n)]⟩
  invFun f := ⟨fun j ↦ (finCongr (congrArg (· + 1) (one_mul n).symm)).permCongr (f.1 j), by
    rcases mem_minFactorizations.mp f.2 with ⟨hcyc, hprod⟩
    refine mem_minKFactorizations.mpr ⟨fun j ↦ (isKPlusOneCycle_permCongr_finCongr _ _).mpr
      (hcyc j), ?_⟩
    rw [permProdLR_permCongr, hprod, permCongr_finCongr_fullCycle (one_mul n).symm]⟩
  left_inv f := Subtype.ext (funext fun j ↦ Equiv.Perm.ext fun x ↦ by
    simp [Equiv.permCongr_apply])
  right_inv f := Subtype.ext (funext fun j ↦ Equiv.Perm.ext fun x ↦ by
    simp [Equiv.permCongr_apply])

/-- Applying `minKFactorizationsOneEquiv n f` conjugates each factor along `1 * n + 1 = n + 1`. -/
theorem minKFactorizationsOneEquiv_apply_coe {n : ℕ} (f : {f // f ∈ minKFactorizations 1 n})
    (j : Fin n) :
    (minKFactorizationsOneEquiv n f).1 j =
      (finCongr (congrArg (· + 1) (one_mul n))).permCongr (f.1 j) := by rfl

/-- Applying `(minKFactorizationsOneEquiv n).symm` conjugates along `n + 1 = 1 * n + 1`. -/
theorem minKFactorizationsOneEquiv_symm_apply_coe {n : ℕ} (f : {f // f ∈ minFactorizations n})
    (j : Fin n) :
    ((minKFactorizationsOneEquiv n).symm f).1 j =
      (finCongr (congrArg (· + 1) (one_mul n).symm)).permCongr (f.1 j) := by rfl

/-- Minimality of length `n`: `fullCycle (k * n)` cannot be factored into fewer than `n`
`(k + 1)`-cycles when `1 ≤ k`. -/
theorem not_exists_shorter_kFactorization {k n m : ℕ} (hk : 1 ≤ k) (hm : m < n)
    (g : Fin m → Equiv.Perm (Fin (k * n + 1))) (hcyc : ∀ j : Fin m, IsKPlusOneCycle k (g j)) :
    permProdLR g ≠ fullCycle (k * n) := by
  intro hprod
  let S : Fin (k * m) → Equiv.Perm (Fin (k * n + 1)) := fun idx ↦
    let j : Fin m := ⟨idx.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (Nat.mul_comm k m ▸ idx.2)⟩
    let r : Fin k := ⟨idx.1 % k, Nat.mod_lt idx.1 hk⟩
    Equiv.swap (cycleEntry k (g j) 0) (cycleEntry k (g j) r.succ)
  have hS_blocks : permProdLR S = permProdLR g := by
    rw [permProdLR_blocks (k := k) (n := m) S]
    refine congrArg permProdLR (funext fun j ↦ ?_)
    have hinner : (fun r : Fin k ↦ S ⟨j.1 * k + r.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
          (Nat.mul_comm m k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩) =
        fun r : Fin k ↦ Equiv.swap (cycleEntry k (g j) 0) (cycleEntry k (g j) r.succ) := by
      funext r
      let idx : Fin (k * m) := ⟨j.1 * k + r.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
          (Nat.mul_comm m k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)⟩
      change S idx = _
      dsimp only [S]
      have hdiv : idx.1 / k = j.1 := by
        change (j.1 * k + r.1) / k = j.1
        rw [Nat.mul_comm j.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, add_zero]
      have hmod : idx.1 % k = r.1 := by
        change (j.1 * k + r.1) % k = r.1
        rw [Nat.mul_comm j.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      have hj_eq : (⟨idx.1 / k,
          (Nat.div_lt_iff_lt_mul hk).mpr (Nat.mul_comm k m ▸ idx.2)⟩ : Fin m) = j :=
        Fin.ext hdiv
      have hr_eq : (⟨idx.1 % k, Nat.mod_lt idx.1 hk⟩ : Fin k) = r := Fin.ext hmod
      rw [hj_eq, hr_eq]
    rw [hinner, (hcyc j).permProdLR_lower_swaps]
  let L : List (Equiv.Perm (Fin (k * n + 1))) := (List.ofFn S).reverse
  have hL_swap : ∀ σ ∈ L, σ.IsSwap := by
    intro σ hσ; rw [List.mem_reverse, List.mem_ofFn] at hσ; rcases hσ with ⟨idx, rfl⟩
    let j : Fin m := ⟨idx.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (Nat.mul_comm k m ▸ idx.2)⟩
    let r : Fin k := ⟨idx.1 % k, Nat.mod_lt idx.1 hk⟩
    exact ⟨_, _, ((hcyc j).cycleEntry_zero_lt (Fin.succ_ne_zero r)).ne, rfl⟩
  have hbound := TauCeti.card_le_orbitCount_add_length hL_swap
  have hL_prod : L.prod = fullCycle (k * n) := hS_blocks.trans hprod
  rw [hL_prod, fullCycle_def, TauCeti.orbitCount_finRotate (k * n + 1)] at hbound
  have hcard : Nat.card (Fin (k * n + 1)) = k * n + 1 := Nat.card_fin (k * n + 1)
  have hlen : L.length = k * m := by simp [L]
  have hne : k * n + 1 ≠ 0 := Nat.succ_ne_zero (k * n)
  simp only [hcard, hlen, hne, ↓reduceIte] at hbound
  have := Nat.mul_lt_mul_of_pos_left hm hk
  omega

/-- Nonemptiness of `minKFactorizations k n` for `1 ≤ k`, witnessed by the canonical contiguous
block cycles `(0, jk + 1, ..., (j + 1)k)`. -/
theorem minKFactorizations_nonempty (k n : ℕ) (hk : 1 ≤ k) :
    (minKFactorizations k n).Nonempty := by
  let a : Fin n → Fin (k + 1) → Fin (k * n + 1) := fun j i ↦
    Fin.cases 0 (fun r : Fin k ↦ ⟨j.1 * k + r.1 + 1, by
      have := Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 (j.1 * k))
        (Nat.mul_comm n k ▸ Nat.succ_mul j.1 k ▸ Nat.mul_le_mul_right k j.2)
      omega⟩) i
  have ha_inj : ∀ j : Fin n, Function.Injective (a j) := by
    intro j i₁ i₂ heq
    cases i₁ using Fin.cases with
    | zero =>
      cases i₂ using Fin.cases with
      | zero => rfl
      | succ r₂ => exfalso; have := congrArg Fin.val heq; simp [a] at this
    | succ r₁ =>
      cases i₂ using Fin.cases with
      | zero => exfalso; have := congrArg Fin.val heq; simp [a] at this
      | succ r₂ =>
        have := congrArg Fin.val heq; simp only [a, Fin.cases_succ] at this
        exact congrArg Fin.succ (Fin.ext (by omega))
  let f : Fin n → Equiv.Perm (Fin (k * n + 1)) := fun j ↦ cycleOfTuple (a j)
  refine ⟨f, mem_minKFactorizations.mpr ⟨fun j ↦
    (isKPlusOneCycle_cycleOfTuple hk (ha_inj j) (fun _ ↦ Fin.zero_le _)).1, ?_⟩⟩
  have hlow : permProdLR (fun idx : Fin (k * n) ↦ Equiv.swap (0 : Fin (k * n + 1)) idx.succ) =
      permProdLR f := by
    rw [permProdLR_blocks (k := k) (n := n)]
    refine congrArg permProdLR (funext fun j ↦ ?_)
    rw [show (fun r : Fin k ↦ Equiv.swap (0 : Fin (k * n + 1)) (⟨j.1 * k + r.1, _⟩ :
      Fin (k * n)).succ) = (fun r : Fin k ↦ Equiv.swap (a j 0) (a j r.succ)) from rfl]
    exact permProdLR_lower_swaps_eq_cycleOfTuple (ha_inj j)
  rw [← hlow, show (fun idx : Fin (k * n) ↦ Equiv.swap (0 : Fin (k * n + 1)) idx.succ) =
      (fun idx : Fin (k * n) ↦ Equiv.swap ((id : Fin (k * n + 1) → _) 0) (id idx.succ)) from rfl,
    permProdLR_lower_swaps_eq_cycleOfTuple Function.injective_id]
  refine Equiv.Perm.ext fun x ↦ ?_
  by_cases hx : x.1 < k * n
  · have h1 := cycleOfTuple_apply_castSucc (a := (id : Fin (k * n + 1) → _))
      Function.injective_id ⟨x.1, hx⟩
    have h2 := fullCycle_apply_lt x hx
    exact h1.trans h2.symm
  · have hxl : x = Fin.last (k * n) := Fin.ext (by simp [Fin.last]; have := x.2; omega)
    rw [hxl]
    exact (cycleOfTuple_apply_last (id : Fin (k * n + 1) → _)).trans
      (fullCycle_apply_last (k * n)).symm

/-! ### 3. Area, Coarea, Semiarea, and Cosemiarea Statistics -/

/-- Smaller moved entry `a` of a transposition `(a b)` (`a < b`) on `Fin (N + 1)`. -/
def leftEnd {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) : Fin (N + 1) := cycleMin τ

/-- Definitional unfolding of `leftEnd`. -/
theorem leftEnd_def {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) : leftEnd τ = cycleMin τ := by rfl

/-- Larger moved entry `b = τ a` of a transposition `(a b)` (`a < b`) on `Fin (N + 1)`. -/
def rightEnd {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) : Fin (N + 1) := τ (cycleMin τ)

/-- Definitional unfolding of `rightEnd`. -/
theorem rightEnd_def {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) :
    rightEnd τ = τ (cycleMin τ) := by rfl

/-- For `a < b`, `leftEnd (Equiv.swap a b) = a`. -/
@[simp] theorem leftEnd_swap_of_lt {N : ℕ} {a b : Fin (N + 1)} (h : a < b) :
    leftEnd (Equiv.swap a b) = a := by rw [leftEnd_def, cycleMin_swap_of_lt h]

/-- For `a < b`, `rightEnd (Equiv.swap a b) = b`. -/
@[simp] theorem rightEnd_swap_of_lt {N : ℕ} {a b : Fin (N + 1)} (h : a < b) :
    rightEnd (Equiv.swap a b) = b := by
  rw [rightEnd_def, cycleMin_swap_of_lt h, Equiv.swap_apply_left]

/-- Classical area statistic `binom(n, 2) - ∑ᵢ aᵢ` on `1`-factorizations. -/
def area {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))) : ℤ :=
  (Nat.choose n 2 : ℤ) - ∑ i : Fin n, ((leftEnd (f i)).1 : ℤ)

/-- Definitional unfolding of `area`. -/
theorem area_def {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))) :
    area f = (Nat.choose n 2 : ℤ) - ∑ i : Fin n, ((leftEnd (f i)).1 : ℤ) := by rfl

/-- Classical coarea statistic `∑ᵢ (bᵢ - 1) - binom(n, 2)` on `1`-factorizations. -/
def coarea {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))) : ℤ :=
  (∑ i : Fin n, (((rightEnd (f i)).1 : ℤ) - 1)) - (Nat.choose n 2 : ℤ)

/-- Definitional unfolding of `coarea`. -/
theorem coarea_def {n : ℕ} (f : Fin n → Equiv.Perm (Fin (n + 1))) :
    coarea f = (∑ i : Fin n, (((rightEnd (f i)).1 : ℤ) - 1)) - (Nat.choose n 2 : ℤ) := by rfl

/-- Generalized `k`-area statistic `binom(kn, 2) - n · binom(k, 2) - k · ∑ⱼ aⱼ⁰`. -/
def areaK (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) : ℤ :=
  (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ) -
    (k : ℤ) * ∑ j : Fin n, ((cycleEntry k (f j) 0).1 : ℤ)

/-- Definitional unfolding of `areaK`. -/
theorem areaK_def (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    areaK k f = (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ) -
      (k : ℤ) * ∑ j : Fin n, ((cycleEntry k (f j) 0).1 : ℤ) := by rfl

/-- Generalized `k`-coarea statistic `k · ∑ⱼ (aⱼᵏ - 1) - binom(kn, 2) - n · binom(k, 2)`. -/
def coareaK (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) : ℤ :=
  (k : ℤ) * (∑ j : Fin n, (((cycleEntry k (f j) (Fin.last k)).1 : ℤ) - 1)) -
    (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ)

/-- Definitional unfolding of `coareaK`. -/
theorem coareaK_def (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    coareaK k f = (k : ℤ) * (∑ j : Fin n, (((cycleEntry k (f j) (Fin.last k)).1 : ℤ) - 1)) -
      (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ) := by rfl

/-- Semiarea statistic `binom(kn, 2) - ∑_{r=0}^{k-1} ∑ⱼ aⱼʳ`. -/
def semiareaK (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) : ℤ :=
  (Nat.choose (k * n) 2 : ℤ) - ∑ r : Fin k, ∑ j : Fin n, ((cycleEntry k (f j) r.castSucc).1 : ℤ)

/-- Definitional unfolding of `semiareaK`. -/
theorem semiareaK_def (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    semiareaK k f = (Nat.choose (k * n) 2 : ℤ) -
      ∑ r : Fin k, ∑ j : Fin n, ((cycleEntry k (f j) r.castSucc).1 : ℤ) := by rfl

/-- Cosemiarea statistic `∑_{r=1}^k ∑ⱼ (aⱼʳ - 1) - binom(kn, 2)`. -/
def cosemiareaK (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) : ℤ :=
  (∑ r : Fin k, ∑ j : Fin n, (((cycleEntry k (f j) r.succ).1 : ℤ) - 1)) -
    (Nat.choose (k * n) 2 : ℤ)

/-- Definitional unfolding of `cosemiareaK`. -/
theorem cosemiareaK_def (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    cosemiareaK k f = (∑ r : Fin k, ∑ j : Fin n, (((cycleEntry k (f j) r.succ).1 : ℤ) - 1)) -
      (Nat.choose (k * n) 2 : ℤ) := by rfl

private theorem val_cycleMin_permCongr_finCongr {M N : ℕ} (hMN : M + 1 = N + 1)
    (τ : Equiv.Perm (Fin (M + 1))) :
    (cycleMin ((finCongr hMN).permCongr τ)).1 = (cycleMin τ).1 := by
  cases Nat.succ.inj hMN; rfl

private theorem val_apply_cycleMin_permCongr_finCongr {M N : ℕ} (hMN : M + 1 = N + 1)
    (τ : Equiv.Perm (Fin (M + 1))) :
    (((finCongr hMN).permCongr τ) (cycleMin ((finCongr hMN).permCongr τ))).1 =
      (τ (cycleMin τ)).1 := by
  cases Nat.succ.inj hMN; rfl

/-- At `k = 1`, `areaK 1` agrees with `area` across `minKFactorizationsOneEquiv`. -/
theorem areaK_one_eq_area {n : ℕ} (f : {f // f ∈ minKFactorizations 1 n}) :
    areaK 1 f.1 = area (minKFactorizationsOneEquiv n f).1 := by
  rw [areaK_def, area_def]
  have h1 : 1 * n = n := one_mul n
  have hc2 : Nat.choose 1 2 = 0 := rfl
  simp only [h1, hc2, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, one_mul, cycleEntry_zero,
    leftEnd_def, minKFactorizationsOneEquiv_apply_coe, val_cycleMin_permCongr_finCongr]

/-- At `k = 1`, `coareaK 1` agrees with `coarea` across `minKFactorizationsOneEquiv`. -/
theorem coareaK_one_eq_coarea {n : ℕ} (f : {f // f ∈ minKFactorizations 1 n}) :
    coareaK 1 f.1 = coarea (minKFactorizationsOneEquiv n f).1 := by
  rw [coareaK_def, coarea_def]
  have h1 : 1 * n = n := one_mul n
  have hc2 : Nat.choose 1 2 = 0 := rfl
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simp only [h1, hc2, hlast, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, one_mul,
    cycleEntry_one le_rfl, rightEnd_def, minKFactorizationsOneEquiv_apply_coe,
    val_apply_cycleMin_permCongr_finCongr]

/-- At `k = 1`, `semiareaK 1` agrees with `area` across `minKFactorizationsOneEquiv`. -/
theorem semiareaK_one_eq_area {n : ℕ} (f : {f // f ∈ minKFactorizations 1 n}) :
    semiareaK 1 f.1 = area (minKFactorizationsOneEquiv n f).1 := by
  rw [semiareaK_def, area_def, Fin.sum_univ_one]
  have h1 : 1 * n = n := one_mul n
  have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  simp only [h1, h0, cycleEntry_zero, leftEnd_def, minKFactorizationsOneEquiv_apply_coe,
    val_cycleMin_permCongr_finCongr]

/-- At `k = 1`, `cosemiareaK 1` agrees with `coarea` across `minKFactorizationsOneEquiv`. -/
theorem cosemiareaK_one_eq_coarea {n : ℕ} (f : {f // f ∈ minKFactorizations 1 n}) :
    cosemiareaK 1 f.1 = coarea (minKFactorizationsOneEquiv n f).1 := by
  rw [cosemiareaK_def, coarea_def, Fin.sum_univ_one]
  have h1 : 1 * n = n := one_mul n
  have h0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  simp only [h1, h0, cycleEntry_one le_rfl, rightEnd_def, minKFactorizationsOneEquiv_apply_coe,
    val_apply_cycleMin_permCongr_finCongr]

private theorem two_mul_choose_two_int (m : ℕ) :
    2 * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    have hnat : 2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' heven]
    have hint : (2 : ℤ) * (Nat.choose (m + 1) 2 : ℤ) = (((m + 1) * m : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [hint]; push_cast; ring

/-- Algebraic factorization `areaK k f = k · kParkingDisp k (j ↦ aⱼ⁰)`. -/
theorem areaK_eq_mul_kParkingDisp (k : ℕ) {n : ℕ} (f : Fin n → Equiv.Perm (Fin (k * n + 1))) :
    areaK k f =
      (k : ℤ) * Combinatorics.kParkingDisp k (fun j : Fin n ↦ (cycleEntry k (f j) 0).1) := by
  rw [areaK_def, Combinatorics.kParkingDisp_def]
  have h1 := two_mul_choose_two_int (k * n)
  have h2 := two_mul_choose_two_int k
  have h3 := two_mul_choose_two_int n
  push_cast at h1
  have hbinom : (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ) =
      (k : ℤ) * ((k : ℤ) * (Nat.choose n 2 : ℤ)) := by
    have hmul : 2 * ((Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ)) =
        2 * ((k : ℤ) * ((k : ℤ) * (Nat.choose n 2 : ℤ))) := by
      calc
        2 * ((Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ))
            = 2 * (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (2 * (Nat.choose k 2 : ℤ)) := by ring
        _ = (k : ℤ) * (n : ℤ) * ((k : ℤ) * (n : ℤ) - 1) -
              (n : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) := by rw [h1, h2]
        _ = (k : ℤ) * (k : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) := by ring
        _ = (k : ℤ) * (k : ℤ) * (2 * (Nat.choose n 2 : ℤ)) := by rw [← h3]
        _ = 2 * ((k : ℤ) * ((k : ℤ) * (Nat.choose n 2 : ℤ))) := by ring
    linarith
  rw [hbinom]; ring

/-! ### 4. Rooted `k`-Forests and Chromatic/Mahonian Statistics -/

/-- Rooted labeled forests `𝓡_n` on `Fin n`. -/
abbrev RootedForestN (n : ℕ) : Type := SimpleGraph.RootedForest (Fin n)

/-- Rooted `k`-forests `𝓡_n^k` on `Fin n` with edges colored by `Fin k`. -/
abbrev RootedKForest (k n : ℕ) : Type :=
  SimpleGraph.DecoratedRootedForest (Fin n) (Fin k) Unit

/-- Canonical bijection `𝓡_n^1 ≃ 𝓡_n` forgetting the unique `Fin 1` and `Unit` labels. -/
noncomputable def rootedKForestOneEquiv (n : ℕ) : RootedKForest 1 n ≃ RootedForestN n where
  toFun D := ⟨(D.graph, D.roots), D.isRootedForest⟩
  invFun F := ⟨F.1.1, F.1.2, F.2, fun _ ↦ 0, fun _ ↦ ()⟩
  left_inv D := by
    cases D; dsimp only; congr
    · funext e; exact Subsingleton.elim _ _
  right_inv _ := rfl

/-- Applying `rootedKForestOneEquiv n` returns the underlying `(graph, roots)` pair. -/
@[simp, grind =] theorem rootedKForestOneEquiv_apply_val {n : ℕ} (F : RootedKForest 1 n) :
    (rootedKForestOneEquiv n F).1 = (F.graph, F.roots) := by rfl

/-- Underlying graph of `(rootedKForestOneEquiv n).symm F`. -/
@[simp, grind =] theorem rootedKForestOneEquiv_symm_apply_graph {n : ℕ} (F : RootedForestN n) :
    ((rootedKForestOneEquiv n).symm F).graph = F.1.1 := by rfl

/-- Root set of `(rootedKForestOneEquiv n).symm F`. -/
@[simp, grind =] theorem rootedKForestOneEquiv_symm_apply_roots {n : ℕ} (F : RootedForestN n) :
    ((rootedKForestOneEquiv n).symm F).roots = F.1.2 := by rfl

/-- Generalized Prüfer enumeration `|𝓡_n^k| = (kn + 1)^(n - 1)` for `1 ≤ n`. -/
theorem card_rootedKForest (k n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (RootedKForest k n) = (k * n + 1) ^ (n - 1) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.card_decoratedRootedForest (Fin n) (Fin k) Unit]; simp [Nat.mul_comm]

/-- Classical rooted forest enumeration `|𝓡_n| = (n + 1)^(n - 1)` for `1 ≤ n`. -/
theorem card_rootedForestN (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (RootedForestN n) = (n + 1) ^ (n - 1) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m => rw [SimpleGraph.card_rootedForest (Fin (m + 1)), Fintype.card_fin]

/-- Color in `Fin k` of the unique parent edge attached to a non-root vertex `v ∉ F.roots`. -/
noncomputable def edgeColor {k n : ℕ} (F : RootedKForest k n) (v : Fin n) (hv : v ∉ F.roots) :
    Fin k :=
  F.edgeLabel (F.isRootedForest.edgeEquivNonRoot.symm ⟨v, hv⟩)

/-- Definitional unfolding of `edgeColor`. -/
theorem edgeColor_def {k n : ℕ} (F : RootedKForest k n) (v : Fin n) (hv : v ∉ F.roots) :
    edgeColor F v hv = F.edgeLabel (F.isRootedForest.edgeEquivNonRoot.symm ⟨v, hv⟩) := by rfl

/-- Chromatic depth `chr_k(F) = ∑_{e=(u,v)} col(e) · h(v)` of a rooted `k`-forest. -/
noncomputable def chrK {k n : ℕ} (F : RootedKForest k n) : ℕ := by
  classical
  exact ∑ v : {v : Fin n // v ∉ F.roots},
    (edgeColor F v.1 v.2).1 * F.isRootedForest.hookLength v.1

/-- Definitional unfolding of `chrK`. -/
theorem chrK_def {k n : ℕ} (F : RootedKForest k n) [DecidablePred (· ∉ F.roots)] :
    chrK F = ∑ v : {v : Fin n // v ∉ F.roots},
      (edgeColor F v.1 v.2).1 * F.isRootedForest.hookLength v.1 := by
  unfold chrK; congr 2; exact Subsingleton.elim _ _

/-- Chromatic codepth `cochr_k(F) = ∑_{e=(u,v)} (k - 1 - col(e)) · h(v)` of a `k`-forest. -/
noncomputable def cochrK {k n : ℕ} (F : RootedKForest k n) : ℕ := by
  classical
  exact ∑ v : {v : Fin n // v ∉ F.roots},
    (k - 1 - (edgeColor F v.1 v.2).1) * F.isRootedForest.hookLength v.1

/-- Definitional unfolding of `cochrK`. -/
theorem cochrK_def {k n : ℕ} (F : RootedKForest k n) [DecidablePred (· ∉ F.roots)] :
    cochrK F = ∑ v : {v : Fin n // v ∉ F.roots},
      (k - 1 - (edgeColor F v.1 v.2).1) * F.isRootedForest.hookLength v.1 := by
  unfold cochrK; congr 2; exact Subsingleton.elim _ _

/-- Edge-indexed formula `chr_k(F) = ∑_{e ∈ E(F)} col(e) · h(child(e))`. -/
theorem chrK_eq_sum_edgeSet {k n : ℕ} (F : RootedKForest k n) [Fintype F.graph.edgeSet] :
    chrK F = ∑ e : F.graph.edgeSet,
      (F.edgeLabel e).1 *
        F.isRootedForest.hookLength (F.isRootedForest.edgeEquivNonRoot e).1 := by
  classical
  rw [chrK_def]
  refine (Equiv.sum_comp F.isRootedForest.edgeEquivNonRoot
    (fun v : {v : Fin n // v ∉ F.roots} ↦
      (edgeColor F v.1 v.2).1 * F.isRootedForest.hookLength v.1)).symm.trans
    (Fintype.sum_congr _ _ fun e ↦ ?_)
  rw [edgeColor_def, Subtype.eta, Equiv.symm_apply_apply]

/-- Edge-indexed formula `cochr_k(F) = ∑_{e ∈ E(F)} (k - 1 - col(e)) · h(child(e))`. -/
theorem cochrK_eq_sum_edgeSet {k n : ℕ} (F : RootedKForest k n) [Fintype F.graph.edgeSet] :
    cochrK F = ∑ e : F.graph.edgeSet,
      (k - 1 - (F.edgeLabel e).1) *
        F.isRootedForest.hookLength (F.isRootedForest.edgeEquivNonRoot e).1 := by
  classical
  rw [cochrK_def]
  refine (Equiv.sum_comp F.isRootedForest.edgeEquivNonRoot
    (fun v : {v : Fin n // v ∉ F.roots} ↦
      (k - 1 - (edgeColor F v.1 v.2).1) * F.isRootedForest.hookLength v.1)).symm.trans
    (Fintype.sum_congr _ _ fun e ↦ ?_)
  rw [edgeColor_def, Subtype.eta, Equiv.symm_apply_apply]

/-- Sum identity `chr_k(F) + cochr_k(F) = (k - 1) · depth(F)` for `1 ≤ k`. -/
theorem chrK_add_cochrK {k n : ℕ} (hk : 1 ≤ k) (F : RootedKForest k n) :
    chrK F + cochrK F = (k - 1) * F.isRootedForest.depth := by
  classical
  rw [chrK_def, cochrK_def, ← Finset.sum_add_distrib, F.isRootedForest.depth_def, Finset.mul_sum]
  have hsub : ∑ v ∈ Finset.univ.filter (· ∉ F.roots), (k - 1) * F.isRootedForest.hookLength v =
      ∑ v : {v : Fin n // v ∉ F.roots}, (k - 1) * F.isRootedForest.hookLength v.1 :=
    Finset.sum_subtype (Finset.univ.filter (· ∉ F.roots)) (fun _ ↦ by simp) _
  rw [hsub]
  refine Fintype.sum_congr _ _ fun v ↦ ?_
  rw [← Nat.add_mul, Nat.add_sub_of_le (by have := (edgeColor F v.1 v.2).2; omega)]

/-- At `k = 1`, chromatic depth vanishes identically. -/
@[simp] theorem chrK_one_eq_zero {n : ℕ} (F : RootedKForest 1 n) : chrK F = 0 := by
  classical
  rw [chrK_def]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [Nat.lt_one_iff.mp (edgeColor F v.1 v.2).2, zero_mul]

/-- At `k = 1`, chromatic codepth vanishes identically. -/
@[simp] theorem cochrK_one_eq_zero {n : ℕ} (F : RootedKForest 1 n) : cochrK F = 0 := by
  classical rw [cochrK_def]; simp

/-- Generalized `k`-inversion index `inv_k(F) = inv(F) + chr_k(F)`. -/
noncomputable def invK {k n : ℕ} (F : RootedKForest k n) : ℕ := F.isRootedForest.inv + chrK F

/-- Definitional unfolding of `invK`. -/
theorem invK_def {k n : ℕ} (F : RootedKForest k n) : invK F = F.isRootedForest.inv + chrK F := by
  rfl

/-- Generalized `k`-coinversion index `coinv_k(F) = coinv(F) + cochr_k(F)`. -/
noncomputable def coinvK {k n : ℕ} (F : RootedKForest k n) : ℕ :=
  F.isRootedForest.coinv + cochrK F

/-- Definitional unfolding of `coinvK`. -/
theorem coinvK_def {k n : ℕ} (F : RootedKForest k n) :
    coinvK F = F.isRootedForest.coinv + cochrK F := by rfl

/-- Generalized `k`-major index `maj_k(F) = maj(F) + chr_k(F)`. -/
noncomputable def majK {k n : ℕ} (F : RootedKForest k n) : ℕ := F.isRootedForest.maj + chrK F

/-- Definitional unfolding of `majK`. -/
theorem majK_def {k n : ℕ} (F : RootedKForest k n) : majK F = F.isRootedForest.maj + chrK F := by
  rfl

/-- Generalized `k`-comajor index `comaj_k(F) = comaj(F) + cochr_k(F)`. -/
noncomputable def comajK {k n : ℕ} (F : RootedKForest k n) : ℕ :=
  F.isRootedForest.comaj + cochrK F

/-- Definitional unfolding of `comajK`. -/
theorem comajK_def {k n : ℕ} (F : RootedKForest k n) :
    comajK F = F.isRootedForest.comaj + cochrK F := by rfl

/-- Sum identity `inv_k(F) + coinv_k(F) = k · depth(F)` for `1 ≤ k`. -/
theorem invK_add_coinvK {k n : ℕ} (hk : 1 ≤ k) (F : RootedKForest k n) :
    invK F + coinvK F = k * F.isRootedForest.depth := by
  rw [invK_def, coinvK_def]
  calc
    (F.isRootedForest.inv + chrK F) + (F.isRootedForest.coinv + cochrK F)
        = 1 * (F.isRootedForest.inv + F.isRootedForest.coinv) + (chrK F + cochrK F) := by ring
    _ = (1 + (k - 1)) * F.isRootedForest.depth := by
          rw [F.isRootedForest.inv_add_coinv_eq_depth, chrK_add_cochrK hk F, Nat.add_mul]
    _ = k * F.isRootedForest.depth := by rw [Nat.add_sub_of_le hk]

/-- Sum identity `maj_k(F) + comaj_k(F) = k · depth(F)` for `1 ≤ k`. -/
theorem majK_add_comajK {k n : ℕ} (hk : 1 ≤ k) (F : RootedKForest k n) :
    majK F + comajK F = k * F.isRootedForest.depth := by
  rw [majK_def, comajK_def]
  calc
    (F.isRootedForest.maj + chrK F) + (F.isRootedForest.comaj + cochrK F)
        = 1 * (F.isRootedForest.maj + F.isRootedForest.comaj) + (chrK F + cochrK F) := by ring
    _ = (1 + (k - 1)) * F.isRootedForest.depth := by
          rw [F.isRootedForest.maj_add_comaj_eq_depth, chrK_add_cochrK hk F, Nat.add_mul]
    _ = k * F.isRootedForest.depth := by rw [Nat.add_sub_of_le hk]

/-- At `k = 1`, `invK` specializes to `inv`. -/
@[simp] theorem invK_one {n : ℕ} (F : RootedKForest 1 n) : invK F = F.isRootedForest.inv := by
  rw [invK_def, chrK_one_eq_zero, add_zero]

/-- At `k = 1`, `coinvK` specializes to `coinv`. -/
@[simp] theorem coinvK_one {n : ℕ} (F : RootedKForest 1 n) :
    coinvK F = F.isRootedForest.coinv := by
  rw [coinvK_def, cochrK_one_eq_zero, add_zero]

/-- At `k = 1`, `majK` specializes to `maj`. -/
@[simp] theorem majK_one {n : ℕ} (F : RootedKForest 1 n) : majK F = F.isRootedForest.maj := by
  rw [majK_def, chrK_one_eq_zero, add_zero]

/-- At `k = 1`, `comajK` specializes to `comaj`. -/
@[simp] theorem comajK_one {n : ℕ} (F : RootedKForest 1 n) :
    comajK F = F.isRootedForest.comaj := by
  rw [comajK_def, cochrK_one_eq_zero, add_zero]

/-- Predicate that `φ : F₁.graph ≃g F₂.graph` is a `k`-forest isomorphism preserving roots and
edge colors. -/
def IsKForestIso {k n : ℕ} (F₁ F₂ : RootedKForest k n) (φ : F₁.graph ≃g F₂.graph) : Prop :=
  (∀ v : Fin n, φ v ∈ F₂.roots ↔ v ∈ F₁.roots) ∧
    ∀ (u v : Fin n) (h : F₁.graph.Adj u v),
      F₂.edgeLabel ⟨s(φ u, φ v), F₂.graph.mem_edgeSet.mpr (φ.map_rel_iff.mpr h)⟩ =
        F₁.edgeLabel ⟨s(u, v), F₁.graph.mem_edgeSet.mpr h⟩

/-- Definitional unfolding of `IsKForestIso`. -/
theorem isKForestIso_def {k n : ℕ} (F₁ F₂ : RootedKForest k n) (φ : F₁.graph ≃g F₂.graph) :
    IsKForestIso F₁ F₂ φ =
      ((∀ v : Fin n, φ v ∈ F₂.roots ↔ v ∈ F₁.roots) ∧
        ∀ (u v : Fin n) (h : F₁.graph.Adj u v),
          F₂.edgeLabel ⟨s(φ u, φ v), F₂.graph.mem_edgeSet.mpr (φ.map_rel_iff.mpr h)⟩ =
            F₁.edgeLabel ⟨s(u, v), F₁.graph.mem_edgeSet.mpr h⟩) := by rfl

/-- Logical characterization of `IsKForestIso`. -/
@[simp, grind =]
theorem isKForestIso_iff {k n : ℕ} {F₁ F₂ : RootedKForest k n} {φ : F₁.graph ≃g F₂.graph} :
    IsKForestIso F₁ F₂ φ ↔
      (∀ v : Fin n, φ v ∈ F₂.roots ↔ v ∈ F₁.roots) ∧
        ∀ (u v : Fin n) (h : F₁.graph.Adj u v),
          F₂.edgeLabel ⟨s(φ u, φ v), F₂.graph.mem_edgeSet.mpr (φ.map_rel_iff.mpr h)⟩ =
            F₁.edgeLabel ⟨s(u, v), F₁.graph.mem_edgeSet.mpr h⟩ := by rfl

/-- Root-preservation projection of `IsKForestIso`. -/
theorem IsKForestIso.mem_roots_iff {k n : ℕ} {F₁ F₂ : RootedKForest k n}
    {φ : F₁.graph ≃g F₂.graph} (hφ : IsKForestIso F₁ F₂ φ) (v : Fin n) :
    φ v ∈ F₂.roots ↔ v ∈ F₁.roots :=
  (isKForestIso_iff.mp hφ).1 v

/-- Edge-color preservation projection of `IsKForestIso`. -/
theorem IsKForestIso.edgeLabel_eq {k n : ℕ} {F₁ F₂ : RootedKForest k n}
    {φ : F₁.graph ≃g F₂.graph} (hφ : IsKForestIso F₁ F₂ φ) {u v : Fin n}
    (h : F₁.graph.Adj u v) :
    F₂.edgeLabel ⟨s(φ u, φ v), F₂.graph.mem_edgeSet.mpr (φ.map_rel_iff.mpr h)⟩ =
      F₁.edgeLabel ⟨s(u, v), F₁.graph.mem_edgeSet.mpr h⟩ :=
  (isKForestIso_iff.mp hφ).2 u v h

/-- A `k`-forest isomorphism preserves `edgeColor` at every non-root vertex. -/
theorem IsKForestIso.edgeColor_eq {k n : ℕ} {F₁ F₂ : RootedKForest k n}
    {φ : F₁.graph ≃g F₂.graph} (hφ : IsKForestIso F₁ F₂ φ) {v : Fin n} (hv : v ∉ F₁.roots) :
    edgeColor F₂ (φ v) (mt (hφ.mem_roots_iff v).mp hv) = edgeColor F₁ v hv := by
  have hrootOf : F₂.isRootedForest.rootOf (φ v) = φ (F₁.isRootedForest.rootOf v) := by
    have hmem : φ (F₁.isRootedForest.rootOf v) ∈ F₂.roots :=
      (hφ.mem_roots_iff _).mpr (F₁.isRootedForest.rootOf_mem_roots v)
    have hreach : F₂.graph.Reachable (φ (F₁.isRootedForest.rootOf v)) (φ v) :=
      (F₁.isRootedForest.reachable_rootOf v).symm.map φ.toHom
    exact ((F₂.isRootedForest.existsUnique_root
      (F₂.graph.connectedComponentMk (φ v))).choose_spec.2
      (φ (F₁.isRootedForest.rootOf v)) ⟨hmem, SimpleGraph.ConnectedComponent.sound hreach⟩).symm
  have hv₂ : φ v ∉ F₂.roots := mt (hφ.mem_roots_iff v).mp hv
  have hne₂ : φ v ≠ F₂.isRootedForest.rootOf (φ v) :=
    fun h ↦ hv₂ (h ▸ F₂.isRootedForest.rootOf_mem_roots (φ v))
  have hadj₁ : F₁.graph.Adj v (F₁.isRootedForest.forestParent v) :=
    F₁.isRootedForest.adj_forestParent_of_notMem_roots hv
  have hpar : F₂.isRootedForest.forestParent (φ v) = φ (F₁.isRootedForest.forestParent v) := by
    refine (F₂.isRootedForest.forestParent_eq_iff (φ v)
      (φ (F₁.isRootedForest.forestParent v))).mpr
      (Or.inr ⟨hne₂, φ.map_rel_iff.mpr hadj₁, ?_⟩)
    rw [hrootOf, φ.dist_eq, φ.dist_eq]
    have := F₁.isRootedForest.dist_forestParent_add_one hv; omega
  rw [edgeColor_def, edgeColor_def]
  have hedge : F₂.isRootedForest.edgeEquivNonRoot.symm ⟨φ v, hv₂⟩ =
      ⟨s(φ v, φ (F₁.isRootedForest.forestParent v)),
        F₂.graph.mem_edgeSet.mpr (φ.map_rel_iff.mpr hadj₁)⟩ := by
    apply Subtype.ext; rw [F₂.isRootedForest.edgeEquivNonRoot_symm_apply, hpar]
  rw [hedge]; exact hφ.edgeLabel_eq hadj₁

/-- Chromatic depth `chrK` is invariant under `k`-forest isomorphisms. -/
theorem IsKForestIso.chrK_eq {k n : ℕ} {F₁ F₂ : RootedKForest k n}
    {φ : F₁.graph ≃g F₂.graph} (hφ : IsKForestIso F₁ F₂ φ) : chrK F₂ = chrK F₁ := by
  classical
  rw [chrK_def, chrK_def]
  let e : {v : Fin n // v ∉ F₁.roots} ≃ {w : Fin n // w ∉ F₂.roots} :=
    { toFun := fun v ↦ ⟨φ v.1, mt (hφ.mem_roots_iff v.1).mp v.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, fun h₁ ↦ w.2 (by simpa using (hφ.mem_roots_iff _).mpr h₁)⟩
      left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [hφ.edgeColor_eq v.2, F₁.isRootedForest.hookLength_iso F₂.isRootedForest φ hφ.mem_roots_iff]

/-- Chromatic codepth `cochrK` is invariant under root-and-color-preserving `k`-forest
isomorphisms. -/
theorem IsKForestIso.cochrK_eq {k n : ℕ} {F₁ F₂ : RootedKForest k n}
    {φ : F₁.graph ≃g F₂.graph} (hφ : IsKForestIso F₁ F₂ φ) : cochrK F₂ = cochrK F₁ := by
  classical
  rw [cochrK_def, cochrK_def]
  let e : {v : Fin n // v ∉ F₁.roots} ≃ {w : Fin n // w ∉ F₂.roots} :=
    { toFun := fun v ↦ ⟨φ v.1, mt (hφ.mem_roots_iff v.1).mp v.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, fun h₁ ↦ w.2 (by simpa using (hφ.mem_roots_iff _).mpr h₁)⟩
      left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [hφ.edgeColor_eq v.2, F₁.isRootedForest.hookLength_iso F₂.isRootedForest φ hφ.mem_roots_iff]

/-- If `F₁` and `F₂` are isomorphic as `k`-forests and `maj(F₁) = inv(F₂)`, then both
`maj_k(F₁) = inv_k(F₂)` and `comaj_k(F₁) = coinv_k(F₂)`. -/
theorem IsKForestIso.majK_eq_invK_and_comajK_eq_coinvK {k n : ℕ} {F₁ F₂ : RootedKForest k n}
    {φ : F₁.graph ≃g F₂.graph} (hφ : IsKForestIso F₁ F₂ φ)
    (hmaj : F₁.isRootedForest.maj = F₂.isRootedForest.inv) :
    majK F₁ = invK F₂ ∧ comajK F₁ = coinvK F₂ := by
  have hdep := F₁.isRootedForest.depth_iso F₂.isRootedForest φ hφ.mem_roots_iff
  have hmc := F₁.isRootedForest.maj_add_comaj_eq_depth
  have hic := F₂.isRootedForest.inv_add_coinv_eq_depth
  have hcomaj : F₁.isRootedForest.comaj = F₂.isRootedForest.coinv := by omega
  exact ⟨by rw [majK_def, invK_def, hmaj, hφ.chrK_eq],
    by rw [comajK_def, coinvK_def, hcomaj, hφ.cochrK_eq]⟩

end Papers.arxiv_2110_13906
