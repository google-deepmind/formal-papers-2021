module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.ExactHungarian
public import Papers.arxiv_2109_07524.MatchDSBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executed 3-Component Data Structure for Exact Planar Hungarian (`arXiv:2109.07524`, Section 3)

Implements and verifies the executed 3-component dynamic closest-pair decomposition
`𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)` (`main.tex:547-554`) driving Theorem 1 (`thm:exact-perfect`):

* **Black-box planar dynamic closest-pair interface (`DynamicBCP`)**: encapsulates Kaplan et al.'s
  planar `𝒟₁` (`kaplan2020dynamic`) on active `E₀ = (R₀ ∩ R') × (B₀ ∩ B')` with frozen
  potentials `(σR, σB)`, plus a canonical non-vacuity inhabitant `DynamicBCP.canonical`.
* **Executed priority queues and `O(1)` matching array (`ExactDS`)**: maintains `H₁ʳ`, `H₁ᵇ`,
  and `H₂₃` as verified `Cslib.DataStructure.AVLTree (ℝ ×ₗ ℕ)` structures together with a
  two-sided `Vector`-backed `MateTable nS nT`.
* **Executed Hungarian search & algorithm (`exactDSHungarian`)**: replaces noncomputable
  enumeration over `crossingEdges` with executable 3-component queries via `exactDS_min_iff`
  and `O(1)` partner lookups via `mate.getR`, proving full correctness and the
  `O(n² · (log n)^max(d, 1))` executed operation bound (`thm_exact_perfect_ds`).
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

section DynamicBCPInterface

/-- Abstract interface for Kaplan et al.'s planar dynamic bichromatic closest-pair data structure
`𝒟₁` (`kaplan2020dynamic`, `main.tex:547`) maintaining active subsets `R₀' ⊆ Fin nS`,
`B₀' ⊆ Fin nT` with frozen vertex weights `σR₀`, `σB₀` and returning `(u, v)` minimizing
`dist (s u) (t v) - σR₀ u - σB₀ v`. Every operation returns `(newState/result, opCost)`. -/
structure DynamicBCP (nS nT : ℕ) (s : Fin nS → Point2D) (t : Fin nT → Point2D) where
  /-- Internal state type of `𝒟₁`. -/
  State : Type
  /-- Representation invariant set connecting `(R₀', B₀', σR₀, σB₀)` to valid `State`s. -/
  invStates : Finset (Fin nS) → Finset (Fin nT) → (Fin nS → ℝ) → (Fin nT → ℝ) → Set State
  /-- Build `𝒟₁` for initial active subsets `(R₀', B₀')` and frozen weights `(σR₀, σB₀)`. -/
  init : Finset (Fin nS) → Finset (Fin nT) → (Fin nS → ℝ) → (Fin nT → ℝ) → State × ℕ
  /-- Insert left point `u` with frozen weight `val` into `R₀'`. -/
  insertR : State → Fin nS → ℝ → State × ℕ
  /-- Delete right point `v` from `B₀'`. -/
  eraseB : State → Fin nT → State × ℕ
  /-- Query a closest bichromatic pair `(u, v) ∈ R₀' × B₀'` under reduced cost
  `dist (s u) (t v) - σR₀ u - σB₀ v`. -/
  queryMin : State → Option (Fin nS × Fin nT) × ℕ
  /-- `init` establishes `invStates`. -/
  init_spec : ∀ R₀' B₀' σR₀ σB₀, (init R₀' B₀' σR₀ σB₀).1 ∈ invStates R₀' B₀' σR₀ σB₀
  /-- `insertR` preserves `invStates` for `(insert u R₀', B₀', update σR₀ u val, σB₀)`. -/
  insertR_spec : ∀ st R₀' B₀' σR₀ σB₀ u val, st ∈ invStates R₀' B₀' σR₀ σB₀ →
    (insertR st u val).1 ∈ invStates (insert u R₀') B₀' (Function.update σR₀ u val) σB₀
  /-- `eraseB` preserves `invStates` for `(R₀', B₀'.erase v, σR₀, σB₀)`. -/
  eraseB_spec : ∀ st R₀' B₀' σR₀ σB₀ v, st ∈ invStates R₀' B₀' σR₀ σB₀ →
    (eraseB st v).1 ∈ invStates R₀' (B₀'.erase v) σR₀ σB₀
  /-- `queryMin` returns `none` only when `R₀' × B₀'` is empty. -/
  queryMin_none : ∀ st R₀' B₀' σR₀ σB₀, st ∈ invStates R₀' B₀' σR₀ σB₀ →
    (queryMin st).1 = none → ¬ (R₀'.Nonempty ∧ B₀'.Nonempty)
  /-- Whenever `queryMin` returns `some (u, v)`, `(u, v) ∈ R₀' × B₀'` minimizes
  `dist (s u) (t v) - σR₀ u - σB₀ v`. -/
  queryMin_some : ∀ st R₀' B₀' σR₀ σB₀ u v, st ∈ invStates R₀' B₀' σR₀ σB₀ →
    (queryMin st).1 = some (u, v) →
    u ∈ R₀' ∧ v ∈ B₀' ∧
    ∀ u' ∈ R₀', ∀ v' ∈ B₀',
      dist (s u) (t v) - σR₀ u - σB₀ v ≤ dist (s u') (t v') - σR₀ u' - σB₀ v'

/-- Representation invariant predicate connecting `State` to `(R₀', B₀', σR₀, σB₀)`. -/
def DynamicBCP.Inv {nS nT : ℕ} {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (d1 : DynamicBCP nS nT s t) (st : d1.State)
    (R₀' : Finset (Fin nS)) (B₀' : Finset (Fin nT))
    (σR₀ : Fin nS → ℝ) (σB₀ : Fin nT → ℝ) : Prop :=
  st ∈ d1.invStates R₀' B₀' σR₀ σB₀

theorem DynamicBCP.Inv.insertR {nS nT : ℕ} {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} {st : d1.State}
    {R₀' : Finset (Fin nS)} {B₀' : Finset (Fin nT)} {σR₀ : Fin nS → ℝ} {σB₀ : Fin nT → ℝ}
    (u : Fin nS) (val : ℝ) (h : d1.Inv st R₀' B₀' σR₀ σB₀) :
    d1.Inv (d1.insertR st u val).1 (insert u R₀') B₀' (Function.update σR₀ u val) σB₀ :=
  d1.insertR_spec st R₀' B₀' σR₀ σB₀ u val h

theorem DynamicBCP.Inv.eraseB {nS nT : ℕ} {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} {st : d1.State}
    {R₀' : Finset (Fin nS)} {B₀' : Finset (Fin nT)} {σR₀ : Fin nS → ℝ} {σB₀ : Fin nT → ℝ}
    (v : Fin nT) (h : d1.Inv st R₀' B₀' σR₀ σB₀) :
    d1.Inv (d1.eraseB st v).1 R₀' (B₀'.erase v) σR₀ σB₀ :=
  d1.eraseB_spec st R₀' B₀' σR₀ σB₀ v h

/-- Cost-bound specification for `DynamicBCP`: initialization costs at most `d1Build (nS + nT)`
and each update/query costs at most `d1Op (nS + nT)`. -/
def DynamicBCP.HasCostBounds {nS nT : ℕ} {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (d1 : DynamicBCP nS nT s t) (d1Build d1Op : ℕ → ℕ) : Prop :=
  (∀ R₀' B₀' σR₀ σB₀, (d1.init R₀' B₀' σR₀ σB₀).2 ≤ d1Build (nS + nT)) ∧
  (∀ st u val, (d1.insertR st u val).2 ≤ d1Op (nS + nT)) ∧
  (∀ st v, (d1.eraseB st v).2 ≤ d1Op (nS + nT)) ∧
  (∀ st, (d1.queryMin st).2 ≤ d1Op (nS + nT))

theorem DynamicBCP.HasCostBounds.insertR_le {nS nT : ℕ} {s : Fin nS → Point2D}
    {t : Fin nT → Point2D} {d1 : DynamicBCP nS nT s t} {d1Build d1Op : ℕ → ℕ}
    (hd1 : d1.HasCostBounds d1Build d1Op) (st : d1.State) (u : Fin nS) (val : ℝ) :
    (d1.insertR st u val).2 ≤ d1Op (nS + nT) :=
  hd1.2.1 st u val

theorem DynamicBCP.HasCostBounds.eraseB_le {nS nT : ℕ} {s : Fin nS → Point2D}
    {t : Fin nT → Point2D} {d1 : DynamicBCP nS nT s t} {d1Build d1Op : ℕ → ℕ}
    (hd1 : d1.HasCostBounds d1Build d1Op) (st : d1.State) (v : Fin nT) :
    (d1.eraseB st v).2 ≤ d1Op (nS + nT) :=
  hd1.2.2.1 st v

/-- Valid operation execution trace of `d1` starting from `d1.init R₀' B₀' σR₀ σB₀`,
tracking `(state, totalCost, numOps, curR₀', curB₀', curσR₀, curσB₀)`. -/
inductive DynamicBCP.ValidReach {nS nT : ℕ} {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (d1 : DynamicBCP nS nT s t) (R₀' : Finset (Fin nS)) (B₀' : Finset (Fin nT))
    (σR₀ : Fin nS → ℝ) (σB₀ : Fin nT → ℝ) :
    d1.State → ℕ → ℕ → Finset (Fin nS) → Finset (Fin nT) →
    (Fin nS → ℝ) → (Fin nT → ℝ) → Prop
  | init :
      ValidReach d1 R₀' B₀' σR₀ σB₀
        (d1.init R₀' B₀' σR₀ σB₀).1 (d1.init R₀' B₀' σR₀ σB₀).2 0 R₀' B₀' σR₀ σB₀
  | insertR {st cost ops R₁ B₁ σR₁ σB₁} (u : Fin nS) (val : ℝ) :
      ValidReach d1 R₀' B₀' σR₀ σB₀ st cost ops R₁ B₁ σR₁ σB₁ →
      ValidReach d1 R₀' B₀' σR₀ σB₀ (d1.insertR st u val).1 (cost + (d1.insertR st u val).2)
        (ops + 1) (insert u R₁) B₁ (Function.update σR₁ u val) σB₁
  | eraseB {st cost ops R₁ B₁ σR₁ σB₁} (v : Fin nT) :
      ValidReach d1 R₀' B₀' σR₀ σB₀ st cost ops R₁ B₁ σR₁ σB₁ →
      ValidReach d1 R₀' B₀' σR₀ σB₀ (d1.eraseB st v).1 (cost + (d1.eraseB st v).2)
        (ops + 1) R₁ (B₁.erase v) σR₁ σB₁
  | queryMin {st cost ops R₁ B₁ σR₁ σB₁} :
      ValidReach d1 R₀' B₀' σR₀ σB₀ st cost ops R₁ B₁ σR₁ σB₁ →
      ValidReach d1 R₀' B₀' σR₀ σB₀ st (cost + (d1.queryMin st).2) (ops + 1) R₁ B₁ σR₁ σB₁

theorem DynamicBCP.ValidReach.inv {nS nT : ℕ} {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} {R₀' : Finset (Fin nS)} {B₀' : Finset (Fin nT)}
    {σR₀ : Fin nS → ℝ} {σB₀ : Fin nT → ℝ} {st : d1.State} {cost ops : ℕ}
    {R₁ : Finset (Fin nS)} {B₁ : Finset (Fin nT)} {σR₁ : Fin nS → ℝ} {σB₁ : Fin nT → ℝ}
    (h : d1.ValidReach R₀' B₀' σR₀ σB₀ st cost ops R₁ B₁ σR₁ σB₁) :
    d1.Inv st R₁ B₁ σR₁ σB₁ := by
  induction h with
  | init => exact d1.init_spec _ _ _ _
  | insertR u val _ ih => exact ih.insertR u val
  | eraseB v _ ih => exact ih.eraseB v
  | queryMin _ ih => exact ih

/-- **Amortized cost-bound specification for `DynamicBCP`** (`kaplan2020dynamic`, `main.tex:554`):
starting from `d1.init`, any valid sequence of `numOps` updates and queries has total cumulative
build-plus-operation cost at most `d1Build (nS + nT) + numOps * d1Op (nS + nT)`. -/
def DynamicBCP.HasAmortizedCostBounds {nS nT : ℕ} {s : Fin nS → Point2D}
    {t : Fin nT → Point2D} (d1 : DynamicBCP nS nT s t) (d1Build d1Op : ℕ → ℕ) : Prop :=
  ∀ R₀' B₀' σR₀ σB₀ st totalCost numOps R₁ B₁ σR₁ σB₁,
    d1.ValidReach R₀' B₀' σR₀ σB₀ st totalCost numOps R₁ B₁ σR₁ σB₁ →
    totalCost ≤ d1Build (nS + nT) + numOps * d1Op (nS + nT)

theorem DynamicBCP.HasAmortizedCostBounds.le {nS nT : ℕ} {s : Fin nS → Point2D}
    {t : Fin nT → Point2D} {d1 : DynamicBCP nS nT s t} {d1Build d1Op : ℕ → ℕ}
    (hd1 : d1.HasAmortizedCostBounds d1Build d1Op)
    {R₀' : Finset (Fin nS)} {B₀' : Finset (Fin nT)} {σR₀ : Fin nS → ℝ} {σB₀ : Fin nT → ℝ}
    {st : d1.State} {totalCost numOps : ℕ} {R₁ : Finset (Fin nS)} {B₁ : Finset (Fin nT)}
    {σR₁ : Fin nS → ℝ} {σB₁ : Fin nT → ℝ}
    (hreach : d1.ValidReach R₀' B₀' σR₀ σB₀ st totalCost numOps R₁ B₁ σR₁ σB₁) :
    totalCost ≤ d1Build (nS + nT) + numOps * d1Op (nS + nT) :=
  hd1 R₀' B₀' σR₀ σB₀ st totalCost numOps R₁ B₁ σR₁ σB₁ hreach

theorem DynamicBCP.HasCostBounds.hasAmortizedCostBounds {nS nT : ℕ} {s : Fin nS → Point2D}
    {t : Fin nT → Point2D} {d1 : DynamicBCP nS nT s t} {d1Build d1Op : ℕ → ℕ}
    (hd1 : d1.HasCostBounds d1Build d1Op) : d1.HasAmortizedCostBounds d1Build d1Op := by
  intro R₀' B₀' σR₀ σB₀ st totalCost numOps R₁ B₁ σR₁ σB₁ hreach
  induction hreach with
  | init => exact (hd1.1 _ _ _ _).trans (Nat.le_add_right _ _)
  | @insertR st cost ops R₁ B₁ σR₁ σB₁ u val _ ih =>
    have hstep := hd1.2.1 st u val
    have hmul : (ops + 1) * d1Op (nS + nT) = ops * d1Op (nS + nT) + d1Op (nS + nT) := by ring
    omega
  | @eraseB st cost ops R₁ B₁ σR₁ σB₁ v _ ih =>
    have hstep := hd1.2.2.1 st v
    have hmul : (ops + 1) * d1Op (nS + nT) = ops * d1Op (nS + nT) + d1Op (nS + nT) := by ring
    omega
  | @queryMin st cost ops R₁ B₁ σR₁ σB₁ _ ih =>
    have hstep := hd1.2.2.2 st
    have hmul : (ops + 1) * d1Op (nS + nT) = ops * d1Op (nS + nT) + d1Op (nS + nT) := by ring
    omega

/-- Non-vacuity canonical inhabitant of `DynamicBCP` for arbitrary planar point sets `(s, t)`. -/
noncomputable def DynamicBCP.canonical (nS nT : ℕ)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : DynamicBCP nS nT s t where
  State := Finset (Fin nS) × Finset (Fin nT) × (Fin nS → ℝ) × (Fin nT → ℝ)
  invStates R₀' B₀' σR₀ σB₀ :=
    { st | st.1 = R₀' ∧ st.2.1 = B₀' ∧ st.2.2.1 = σR₀ ∧ st.2.2.2 = σB₀ }
  init R₀' B₀' σR₀ σB₀ := ((R₀', B₀', σR₀, σB₀), nS + nT)
  insertR st u val := ((insert u st.1, st.2.1, Function.update st.2.2.1 u val, st.2.2.2), 1)
  eraseB st v := ((st.1, st.2.1.erase v, st.2.2.1, st.2.2.2), 1)
  queryMin st :=
    if h : (st.1 ×ˢ st.2.1).Nonempty then
      (some ((st.1 ×ˢ st.2.1).exists_min_image
        (fun p => dist (s p.1) (t p.2) - st.2.2.1 p.1 - st.2.2.2 p.2) h).choose, 1)
    else
      (none, 1)
  init_spec _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  insertR_spec _ _ _ _ _ _ _ h := by
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  eraseB_spec _ _ _ _ _ _ h := by
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  queryMin_none st R₀' B₀' σR₀ σB₀ h hnone := by
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rintro ⟨h1, h2⟩
    have hne : (st.1 ×ˢ st.2.1).Nonempty := h1.product h2
    simp only [hne, ↓reduceDIte] at hnone
    cases hnone
  queryMin_some st R₀' B₀' σR₀ σB₀ u v h hsome := by
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    split_ifs at hsome with hne
    simp only [Option.some.injEq] at hsome
    have hch := ((st.1 ×ˢ st.2.1).exists_min_image
      (fun p => dist (s p.1) (t p.2) - st.2.2.1 p.1 - st.2.2.2 p.2) hne).choose_spec
    have hmem : (u, v) ∈ st.1 ×ˢ st.2.1 := hsome ▸ hch.1
    refine ⟨(Finset.mem_product.mp hmem).1, (Finset.mem_product.mp hmem).2, fun u' hu' v' hv' => ?_⟩
    have hmin := hch.2 (u', v') (Finset.mem_product.mpr ⟨hu', hv'⟩)
    have hu_eq : ((st.1 ×ˢ st.2.1).exists_min_image
        (fun p => dist (s p.1) (t p.2) - st.2.2.1 p.1 - st.2.2.2 p.2) hne).choose.1 = u :=
      congrArg Prod.fst hsome
    have hv_eq : ((st.1 ×ˢ st.2.1).exists_min_image
        (fun p => dist (s p.1) (t p.2) - st.2.2.1 p.1 - st.2.2.2 p.2) hne).choose.2 = v :=
      congrArg Prod.snd hsome
    dsimp only at hmin
    rw [hu_eq, hv_eq] at hmin
    exact hmin

theorem DynamicBCP.canonical_hasCostBounds (nS nT : ℕ)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    (DynamicBCP.canonical nS nT s t).HasCostBounds (fun k => k) (fun _ => 1) :=
  ⟨fun _ _ _ _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _,
    fun _ _ => Nat.le_refl _, fun _ => by dsimp [DynamicBCP.canonical]; split_ifs <;> omega⟩

theorem DynamicBCP.canonical_hasAmortizedCostBounds (nS nT : ℕ)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    (DynamicBCP.canonical nS nT s t).HasAmortizedCostBounds (fun k => k) (fun _ => 1) :=
  (DynamicBCP.canonical_hasCostBounds nS nT s t).hasAmortizedCostBounds

end DynamicBCPInterface

section PQHelpers

variable {nS nT : ℕ}

/-- Lexicographic priority-queue key `(weight, id)` in `AVLTree` (max-heaps negate weight). -/
abbrev ExactPQKey := ℝ ×ₗ ℕ

/-- Active `R₀ ∩ R'` vertices (tracked in `𝒟₁`). -/
def r0Active (R' : Finset (LeftV nS nT)) : Finset (Fin nS) :=
  Finset.univ.filter fun u => Sum.inl u ∈ R'

@[simp] theorem mem_r0Active (R' : Finset (LeftV nS nT)) (u : Fin nS) :
    u ∈ r0Active R' ↔ Sum.inl u ∈ R' := by
  simp [r0Active]

/-- Active `B₀ ∩ B'` vertices (tracked in `𝒟₁`). -/
def b0Active (B' : Finset (RightV nS nT)) : Finset (Fin nT) :=
  Finset.univ.filter fun v => Sum.inl v ∈ B'

@[simp] theorem mem_b0Active (B' : Finset (RightV nS nT)) (v : Fin nT) :
    v ∈ b0Active B' ↔ Sum.inl v ∈ B' := by
  simp [b0Active]

/-- Canonical edge representation of an element of `E₂ ∪ E₃`. -/
def e23Pair : Fin nS ⊕ Fin nT → LeftV nS nT × RightV nS nT
  | Sum.inl u => (Sum.inl u, Sum.inr u)
  | Sum.inr v => (Sum.inr v, Sum.inl v)

@[simp] theorem e23Pair_inl (u : Fin nS) :
    e23Pair (nT := nT) (Sum.inl u) = (Sum.inl u, Sum.inr u) := by rfl

@[simp] theorem e23Pair_inr (v : Fin nT) :
    e23Pair (nS := nS) (Sum.inr v) = (Sum.inr v, Sum.inl v) := by rfl

/-- Unique `1`-based natural-number tag for `E₂ ∪ E₃` entries inside `H₂₃`. -/
def e23EdgeTag (nS : ℕ) : Fin nS ⊕ Fin nT → ℕ
  | Sum.inl u => u.val + 1
  | Sum.inr v => nS + v.val + 1

/-- Decode a `1`-based tag back into `Fin nS ⊕ Fin nT`. -/
def decodeE23Tag (nS nT : ℕ) (tag : ℕ) : Option (Fin nS ⊕ Fin nT) :=
  if h1 : 0 < tag ∧ tag - 1 < nS then
    some (Sum.inl ⟨tag - 1, h1.2⟩)
  else if h2 : nS < tag ∧ tag - nS - 1 < nT then
    some (Sum.inr ⟨tag - nS - 1, h2.2⟩)
  else
    none

theorem decodeE23Tag_e23EdgeTag (x : Fin nS ⊕ Fin nT) :
    decodeE23Tag nS nT (e23EdgeTag nS x) = some x := by
  cases x with
  | inl u =>
    have h1 : 0 < u.val + 1 ∧ (u.val + 1) - 1 < nS := ⟨Nat.succ_pos _, by simp⟩
    dsimp only [decodeE23Tag, e23EdgeTag]
    split_ifs
    exact congrArg (some ∘ Sum.inl) (Fin.ext (by dsimp))
  | inr v =>
    have h1 : ¬ (0 < nS + v.val + 1 ∧ (nS + v.val + 1) - 1 < nS) := by omega
    have h2 : nS < nS + v.val + 1 ∧ (nS + v.val + 1) - nS - 1 < nT :=
      ⟨by omega, by have := v.isLt; omega⟩
    dsimp only [decodeE23Tag, e23EdgeTag]
    split_ifs
    exact congrArg (some ∘ Sum.inr) (Fin.ext (by dsimp; omega))

theorem e23EdgeTag_inj : Function.Injective (e23EdgeTag (nT := nT) nS) := by
  intro a b h
  cases a <;> cases b <;> simp only [e23EdgeTag] at h
  · congr 1; exact Fin.ext (by omega)
  · exact absurd h (by have := ‹Fin nS›.isLt; omega)
  · exact absurd h (by have := ‹Fin nS›.isLt; omega)
  · congr 1; exact Fin.ext (by omega)

/-- Active `E₂ ∪ E₃` edges represented by `Fin nS ⊕ Fin nT`. -/
def e23Active (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    Finset (Fin nS ⊕ Fin nT) :=
  Finset.univ.filter fun x => (e23Pair x).1 ∈ R' ∧ (e23Pair x).2 ∈ B'

@[simp] theorem mem_e23Active (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (x : Fin nS ⊕ Fin nT) :
    x ∈ e23Active R' B' ↔ (e23Pair x).1 ∈ R' ∧ (e23Pair x).2 ∈ B' := by
  simp [e23Active]

theorem mem_e23Crossing_iff (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (e : LeftV nS nT × RightV nS nT) :
    e ∈ e23Crossing R' B' ↔ ∃ x ∈ e23Active R' B', e23Pair x = e := by
  simp only [mem_e23Crossing, mem_crossingEdges, mem_e23Active]
  constructor
  · rintro ⟨⟨heR, heB, heG⟩, htp⟩
    rcases e with ⟨u | v, v' | u'⟩
    · simp at htp
    · have hu : u = u' := (reductionGraph_inl_inr nS nT u u').mp heG
      subst hu
      exact ⟨Sum.inl u, ⟨heR, heB⟩, rfl⟩
    · have hv : v = v' := (reductionGraph_inr_inl nS nT v v').mp heG
      subst hv
      exact ⟨Sum.inr v, ⟨heR, heB⟩, rfl⟩
    · simp at htp
  · rintro ⟨x, ⟨hxR, hxB⟩, rfl⟩
    cases x with
    | inl u =>
      refine ⟨⟨hxR, hxB, (reductionGraph_inl_inr nS nT u u).mpr rfl⟩, ?_⟩
      simp
    | inr v =>
      refine ⟨⟨hxR, hxB, (reductionGraph_inr_inl nS nT v v).mpr rfl⟩, ?_⟩
      simp

/-- Key stored in `H₁ʳ` (min-key on negated `-σR (Sum.inr v)` gives max `σR`). -/
def h1RKey (σR : LeftV nS nT → ℝ) (v : Fin nT) : ExactPQKey :=
  toLex (-σR (Sum.inr v), v.val + 1)

theorem h1RKey_congr {σ₁ σ₂ : LeftV nS nT → ℝ} {v : Fin nT}
    (h : σ₁ (Sum.inr v) = σ₂ (Sum.inr v)) :
    h1RKey σ₁ v = h1RKey σ₂ v := by
  simp [h1RKey, h]

/-- Key stored in `H₁ᵇ` (min-key on negated `-σB (Sum.inr u)` gives max `σB`). -/
def h1BKey (σB : RightV nS nT → ℝ) (u : Fin nS) : ExactPQKey :=
  toLex (-σB (Sum.inr u), u.val + 1)

theorem h1BKey_congr {σ₁ σ₂ : RightV nS nT → ℝ} {u : Fin nS}
    (h : σ₁ (Sum.inr u) = σ₂ (Sum.inr u)) :
    h1BKey σ₁ u = h1BKey σ₂ u := by
  simp [h1BKey, h]

/-- Key stored in `H₂₃` (min-key on `c(e) - σR(e₁) - σB(e₂)`). -/
noncomputable def h23Key (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (σR : LeftV nS nT → ℝ) (σB : RightV nS nT → ℝ) (x : Fin nS ⊕ Fin nT) : ExactPQKey :=
  let e := e23Pair x
  toLex (reductionCost hnS hnT s t e - σR e.1 - σB e.2, e23EdgeTag nS x)

theorem h23Key_congr {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {σR₁ σR₂ : LeftV nS nT → ℝ} {σB₁ σB₂ : RightV nS nT → ℝ} {x : Fin nS ⊕ Fin nT}
    (hR : σR₁ (e23Pair x).1 = σR₂ (e23Pair x).1)
    (hB : σB₁ (e23Pair x).2 = σB₂ (e23Pair x).2) :
    h23Key hnS hnT s t σR₁ σB₁ x = h23Key hnS hnT s t σR₂ σB₂ x := by
  simp [h23Key, hR, hB]

theorem h1RKey_inj (σR : LeftV nS nT → ℝ) : Function.Injective (h1RKey σR) := by
  intro a b h
  have h2 := congrArg (fun k => (ofLex k).2) h
  simp only [h1RKey, ofLex_toLex] at h2
  exact Fin.ext (by omega)

theorem h1BKey_inj (σB : RightV nS nT → ℝ) : Function.Injective (h1BKey σB) := by
  intro a b h
  have h2 := congrArg (fun k => (ofLex k).2) h
  simp only [h1BKey, ofLex_toLex] at h2
  exact Fin.ext (by omega)

theorem h23Key_inj (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (σR : LeftV nS nT → ℝ) (σB : RightV nS nT → ℝ) :
    Function.Injective (h23Key hnS hnT s t σR σB) := by
  intro a b h
  have h2 := congrArg (fun k => (ofLex k).2) h
  simp only [h23Key, ofLex_toLex] at h2
  exact e23EdgeTag_inj h2

/-- Key stored in `H₂₃` using the `PlanarNN`-computed `ImplicitReduction` edge costs. -/
noncomputable def h23KeyOn (red : ImplicitReduction nS nT)
    (σR : LeftV nS nT → ℝ) (σB : RightV nS nT → ℝ) (x : Fin nS ⊕ Fin nT) : ExactPQKey :=
  let e := e23Pair x
  toLex (red.cost e - σR e.1 - σB e.2, e23EdgeTag nS x)

theorem h23KeyOn_congr {red : ImplicitReduction nS nT}
    {σR₁ σR₂ : LeftV nS nT → ℝ} {σB₁ σB₂ : RightV nS nT → ℝ} {x : Fin nS ⊕ Fin nT}
    (hR : σR₁ (e23Pair x).1 = σR₂ (e23Pair x).1)
    (hB : σB₁ (e23Pair x).2 = σB₂ (e23Pair x).2) :
    h23KeyOn red σR₁ σB₁ x = h23KeyOn red σR₂ σB₂ x := by
  simp [h23KeyOn, hR, hB]

theorem h23KeyOn_inj (red : ImplicitReduction nS nT)
    (σR : LeftV nS nT → ℝ) (σB : RightV nS nT → ℝ) :
    Function.Injective (h23KeyOn red σR σB) := by
  intro a b h
  have h2 := congrArg (fun k => (ofLex k).2) h
  simp only [h23KeyOn, ofLex_toLex] at h2
  exact e23EdgeTag_inj h2

theorem h23KeyOn_eq_h23Key {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D} {red : ImplicitReduction nS nT}
    (hcost : red.cost = reductionCost hnS hnT s t)
    (σR : LeftV nS nT → ℝ) (σB : RightV nS nT → ℝ) :
    h23KeyOn red σR σB = h23Key hnS hnT s t σR σB := by
  funext x
  simp [h23KeyOn, h23Key, hcost]

private theorem avlInsertMany_real_valid {xs : List ExactPQKey} {t : AVLTree ExactPQKey}
    (ht : t.Valid) : (avlInsertMany xs t).1.Valid :=
  valid_avlInsertMany xs ht

private theorem avlInsertMany_real_elements {xs : List ExactPQKey} {t : AVLTree ExactPQKey} :
    (avlInsertMany xs t).1.elements = t.elements ∪ xs.toFinset :=
  elements_avlInsertMany xs t

end PQHelpers

section ExecutedDS

variable {nS nT : ℕ}

/-- Full executed data-structure state for Section 3 (`𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)` plus `MateTable`
and exact operation counters). -/
structure ExactDS (nS nT : ℕ) (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (d1 : DynamicBCP nS nT s t) where
  /-- Current abstract Hungarian search state (`y`, `z`, `R'`, `B'`, `σR`, `σB`, `Δ`, paths). -/
  st : ExactSearchState nS nT
  /-- Two-sided `O(1)` `Vector`-backed matching lookup table. -/
  mate : MateTable nS nT
  /-- Current state of the external planar dynamic closest-pair structure `𝒟₁`. -/
  d1State : d1.State
  /-- `AVLTree` max-heap storing `-σR (Sum.inr v)` for active `v ∈ R₁ ∩ R'`. -/
  h1R : AVLTree ExactPQKey
  /-- `AVLTree` max-heap storing `-σB (Sum.inr u)` for active `u ∈ B₁ ∩ B'`. -/
  h1B : AVLTree ExactPQKey
  /-- `AVLTree` min-heap storing reduced costs of active crossing edges in `E₂ ∪ E₃`. -/
  h23 : AVLTree ExactPQKey
  /-- Accumulated `𝒟₁` build/preprocessing operation cost. -/
  d1BuildCost : ℕ
  /-- Accumulated `𝒟₁` update and query operation cost. -/
  d1OpCost : ℕ
  /-- Number of `𝒟₁` updates and queries executed in this search. -/
  d1Ops : ℕ
  /-- Accumulated `AVLTree` visit count across `H₁ʳ`, `H₁ᵇ`, and `H₂₃`. -/
  heapVisits : ℕ
  /-- Accumulated `MateTable` update operations (`O(1)` per edge). -/
  mateUpdates : ℕ

/-- Invariant tying the executed `ExactDS` state to `ExactSearchInv`, `IsMateTable`,
an amortized `d1.ValidReach` trace from `d1.init`, `red.cost = reductionCost`, and the exact
finite sets stored in `h1R`, `h1B`, `h23`. -/
structure ExactDSInvOn (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (red : ImplicitReduction nS nT) (d1 : DynamicBCP nS nT s t)
    (M : Finset (LeftV nS nT × RightV nS nT)) (ds : ExactDS nS nT s t d1) : Prop where
  red_cost : red.cost = reductionCost hnS hnT s t
  search : ExactSearchInv (reductionCost hnS hnT s t) M ds.st
  mate : IsMateTable M ds.mate
  d1_reach : ∃ (R₀' : Finset (Fin nS)) (B₀' : Finset (Fin nT))
    (σR₀₀ : Fin nS → ℝ) (σB₀₀ : Fin nT → ℝ) (σR₀ : Fin nS → ℝ) (σB₀ : Fin nT → ℝ),
    (∀ u ∈ r0Active ds.st.R', σR₀ u = ds.st.σR (Sum.inl u)) ∧
    (∀ v ∈ b0Active ds.st.B', σB₀ v = ds.st.σB (Sum.inl v)) ∧
    d1.ValidReach R₀' B₀' σR₀₀ σB₀₀ ds.d1State (ds.d1BuildCost + ds.d1OpCost) ds.d1Ops
      (r0Active ds.st.R') (b0Active ds.st.B') σR₀ σB₀
  h1R_valid : ds.h1R.Valid
  h1R_elems : ds.h1R.elements = (r1Active ds.st.R').image (h1RKey ds.st.σR)
  h1B_valid : ds.h1B.Valid
  h1B_elems : ds.h1B.elements = (b1Active ds.st.B').image (h1BKey ds.st.σB)
  h23_valid : ds.h23.Valid
  h23_elems : ds.h23.elements =
    (e23Active ds.st.R' ds.st.B').image (h23KeyOn red ds.st.σR ds.st.σB)

theorem ExactDSInvOn.d1_inv {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D} {red : ImplicitReduction nS nT}
    {d1 : DynamicBCP nS nT s t} {M : Finset (LeftV nS nT × RightV nS nT)}
    {ds : ExactDS nS nT s t d1} (hinv : ExactDSInvOn hnS hnT s t red d1 M ds) :
    ∃ σR₀ σB₀,
      (∀ u ∈ r0Active ds.st.R', σR₀ u = ds.st.σR (Sum.inl u)) ∧
      (∀ v ∈ b0Active ds.st.B', σB₀ v = ds.st.σB (Sum.inl v)) ∧
      d1.Inv ds.d1State (r0Active ds.st.R') (b0Active ds.st.B') σR₀ σB₀ := by
  obtain ⟨_, _, _, _, σR₀, σB₀, hσR, hσB, hreach⟩ := hinv.d1_reach
  exact ⟨σR₀, σB₀, hσR, hσB, hreach.inv⟩

/-- Specialization of `ExactDSInvOn` to the canonical `mkImplicitReduction`. -/
abbrev ExactDSInv (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (d1 : DynamicBCP nS nT s t) (M : Finset (LeftV nS nT × RightV nS nT))
    (ds : ExactDS nS nT s t d1) : Prop :=
  ExactDSInvOn hnS hnT s t (mkImplicitReduction hnS hnT s t) d1 M ds

theorem mkImplicitReduction_cost_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    (mkImplicitReduction hnS hnT s t).cost = reductionCost hnS hnT s t := by
  have h1 := mkImplicitReductionWithNN_fst (PlanarNN.canonical hnS s) (PlanarNN.canonical hnT t)
  have h2 := mkImplicitReductionWithNN_cost_eq (PlanarNN.canonical hnS s) (PlanarNN.canonical hnT t)
  rwa [h1] at h2

private theorem e0Crossing_mem_iff (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (u : Fin nS) (v : Fin nT) :
    (Sum.inl u, Sum.inl v) ∈ e0Crossing R' B' ↔ u ∈ r0Active R' ∧ v ∈ b0Active B' := by
  simp [mem_e0Crossing, mem_crossingEdges, mem_r0Active, mem_b0Active]

private noncomputable def exactDS_init_aux
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (red : ImplicitReduction nS nT)
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (mate : MateTable nS nT) :
    ExactDS nS nT s t d1 :=
  let st := exactSearchInit y z M
  let d1r := d1.init (r0Active st.R') (b0Active st.B')
    (fun u => st.σR (Sum.inl u)) (fun v => st.σB (Sum.inl v))
  let r1Ks := ((List.finRange nT).filter fun v => decide (Sum.inr v ∈ st.R')).map (h1RKey st.σR)
  let b1Ks := ((List.finRange nS).filter fun u => decide (Sum.inr u ∈ st.B')).map (h1BKey st.σB)
  let e23Xs := ((List.finRange nS).map Sum.inl ++ (List.finRange nT).map Sum.inr).filter
    (fun x => decide ((e23Pair x).1 ∈ st.R' ∧ (e23Pair x).2 ∈ st.B'))
  let e23Ks := e23Xs.map (h23KeyOn red st.σR st.σB)
  let tR := avlInsertMany r1Ks .nil
  let tB := avlInsertMany b1Ks .nil
  let t23 := avlInsertMany e23Ks .nil
  { st := st
    mate := mate
    d1State := d1r.1
    h1R := tR.1
    h1B := tB.1
    h23 := t23.1
    d1BuildCost := d1r.2
    d1OpCost := 0
    d1Ops := 0
    heapVisits := tR.2 + tB.2 + t23.2
    mateUpdates := 0 }

/-- Initialize `ExactDS` for one Hungarian search using prebuilt `ImplicitReduction` edge costs
(`main.tex:529, 533, 547-550`). -/
noncomputable def exactDSSearchInitOn
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (red : ImplicitReduction nS nT)
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (mate : MateTable nS nT) :
    ExactDS nS nT s t d1 :=
  exactDS_init_aux s t d1 red y z M mate

/-- Initialize `ExactDS` for one Hungarian search (`main.tex:529, 533, 547-550`). -/
noncomputable def exactDSSearchInit (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (mate : MateTable nS nT) :
    ExactDS nS nT s t d1 :=
  exactDSSearchInitOn s t d1 (mkImplicitReduction hnS hnT s t) y z M mate

@[simp] theorem exactDSSearchInitOn_B'
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (red : ImplicitReduction nS nT)
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (mate : MateTable nS nT) :
    (exactDSSearchInitOn s t d1 red y z M mate).st.B' = Finset.univ := by
  change (exactDS_init_aux s t d1 red y z M mate).st.B' = Finset.univ
  exact exactSearchInit_B' y z M

@[simp] theorem exactDSSearchInit_B' (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (mate : MateTable nS nT) :
    (exactDSSearchInit hnS hnT s t d1 y z M mate).st.B' = Finset.univ :=
  exactDSSearchInitOn_B' s t d1 (mkImplicitReduction hnS hnT s t) y z M mate

theorem exactDSSearchInitOn_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    {red : ImplicitReduction nS nT} (hred : red.cost = reductionCost hnS hnT s t)
    {M : Finset (LeftV nS nT × RightV nS nT)} {y : LeftV nS nT → ℝ} {z : RightV nS nT → ℝ}
    {mate : MateTable nS nT}
    (htight : IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) y z M)
    (hmate : IsMateTable M mate) :
    let ds := exactDSSearchInitOn s t d1 red y z M mate
    ExactDSInvOn hnS hnT s t red d1 M ds ∧
    ds.d1OpCost = 0 ∧
    ds.d1Ops = 0 ∧
    ds.heapVisits ≤ 2 * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    ds.mateUpdates = 0 := by
  dsimp only [exactDSSearchInitOn, exactDS_init_aux]
  set st := exactSearchInit y z M
  set d1r := d1.init (r0Active st.R') (b0Active st.B')
    (fun u => st.σR (Sum.inl u)) (fun v => st.σB (Sum.inl v))
  set r1Ks := ((List.finRange nT).filter fun v => decide (Sum.inr v ∈ st.R')).map (h1RKey st.σR)
  set b1Ks := ((List.finRange nS).filter fun u => decide (Sum.inr u ∈ st.B')).map (h1BKey st.σB)
  set e23Xs := ((List.finRange nS).map Sum.inl ++ (List.finRange nT).map Sum.inr).filter
    (fun x => decide ((e23Pair x).1 ∈ st.R' ∧ (e23Pair x).2 ∈ st.B'))
  set e23Ks := e23Xs.map (h23KeyOn red st.σR st.σB)
  set tR := avlInsertMany r1Ks .nil
  set tB := avlInsertMany b1Ks .nil
  set t23 := avlInsertMany e23Ks .nil
  have hr1_len : r1Ks.length ≤ nT := by
    have h1 := List.length_filter_le (fun v : Fin nT => decide (Sum.inr v ∈ st.R'))
      (List.finRange nT)
    simpa [r1Ks] using h1
  have hb1_len : b1Ks.length ≤ nS := by
    have h1 := List.length_filter_le (fun u : Fin nS => decide (Sum.inr u ∈ st.B'))
      (List.finRange nS)
    simpa [b1Ks] using h1
  have he23_len : e23Ks.length ≤ nS + nT := by
    have h1 := List.length_filter_le
      (fun x : Fin nS ⊕ Fin nT => decide ((e23Pair x).1 ∈ st.R' ∧ (e23Pair x).2 ∈ st.B'))
      ((List.finRange nS).map Sum.inl ++ (List.finRange nT).map Sum.inr)
    simpa [e23Ks, e23Xs] using h1
  have hr1_elems : tR.1.elements = (r1Active st.R').image (h1RKey st.σR) := by
    rw [avlInsertMany_real_elements, AVLTree.elements_nil, Finset.empty_union]
    ext k
    simp only [r1Ks, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and, Finset.mem_image, mem_r1Active]
  have hb1_elems : tB.1.elements = (b1Active st.B').image (h1BKey st.σB) := by
    rw [avlInsertMany_real_elements, AVLTree.elements_nil, Finset.empty_union]
    ext k
    simp only [b1Ks, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and, Finset.mem_image, mem_b1Active]
  have he23_elems : t23.1.elements =
      (e23Active st.R' st.B').image (h23KeyOn red st.σR st.σB) := by
    rw [avlInsertMany_real_elements, AVLTree.elements_nil, Finset.empty_union]
    ext k
    simp only [e23Ks, e23Xs, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_append,
      decide_eq_true_eq, Finset.mem_image, mem_e23Active]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨x, hx2, rfl⟩
    · rintro ⟨x, hx2, rfl⟩
      refine ⟨x, ⟨?_, hx2⟩, rfl⟩
      cases x with
      | inl u => exact Or.inl ⟨u, List.mem_finRange u, rfl⟩
      | inr v => exact Or.inr ⟨v, List.mem_finRange v, rfl⟩
  have hd1_reach : ∃ (R₀' : Finset (Fin nS)) (B₀' : Finset (Fin nT))
      (σR₀₀ : Fin nS → ℝ) (σB₀₀ : Fin nT → ℝ) (σR₀ : Fin nS → ℝ) (σB₀ : Fin nT → ℝ),
      (∀ u ∈ r0Active st.R', σR₀ u = st.σR (Sum.inl u)) ∧
      (∀ v ∈ b0Active st.B', σB₀ v = st.σB (Sum.inl v)) ∧
      d1.ValidReach R₀' B₀' σR₀₀ σB₀₀ d1r.1 (d1r.2 + 0) 0
        (r0Active st.R') (b0Active st.B') σR₀ σB₀ := by
    refine ⟨r0Active st.R', b0Active st.B', fun u => st.σR (Sum.inl u),
      fun v => st.σB (Sum.inl v), fun u => st.σR (Sum.inl u), fun v => st.σB (Sum.inl v),
      fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    simpa [Nat.add_zero] using DynamicBCP.ValidReach.init (d1 := d1)
      (R₀' := r0Active st.R') (B₀' := b0Active st.B')
      (σR₀ := fun u => st.σR (Sum.inl u)) (σB₀ := fun v => st.σB (Sum.inl v))
  have hvisR : tR.2 ≤ r1Ks.length * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
    visits_avlInsertMany_le r1Ks AVLTree.valid_nil (by simp [AVLTree.elements_nil]; omega)
  have hvisB : tB.2 ≤ b1Ks.length * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
    visits_avlInsertMany_le b1Ks AVLTree.valid_nil (by simp [AVLTree.elements_nil]; omega)
  have hvis23 : t23.2 ≤ e23Ks.length * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
    visits_avlInsertMany_le e23Ks AVLTree.valid_nil (by simp [AVLTree.elements_nil]; omega)
  have hvis_total : tR.2 + tB.2 + t23.2 ≤
      2 * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    calc tR.2 + tB.2 + t23.2
        ≤ (r1Ks.length + b1Ks.length + e23Ks.length) * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
          rw [Nat.add_mul, Nat.add_mul]
          omega
      _ ≤ (2 * (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) := rfl
  exact ⟨⟨hred, exactSearchInit_inv htight, hmate, hd1_reach,
    valid_avlInsertMany _ AVLTree.valid_nil, hr1_elems,
    valid_avlInsertMany _ AVLTree.valid_nil, hb1_elems,
    valid_avlInsertMany _ AVLTree.valid_nil, he23_elems⟩,
    rfl, rfl, hvis_total, rfl⟩

theorem exactDSSearchInit_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasCostBounds d1Build d1Op)
    {M : Finset (LeftV nS nT × RightV nS nT)} {y : LeftV nS nT → ℝ} {z : RightV nS nT → ℝ}
    {mate : MateTable nS nT}
    (htight : IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) y z M)
    (hmate : IsMateTable M mate) :
    let ds := exactDSSearchInit hnS hnT s t d1 y z M mate
    ExactDSInv hnS hnT s t d1 M ds ∧
    ds.d1BuildCost ≤ d1Build (nS + nT) ∧
    ds.d1OpCost = 0 ∧
    ds.heapVisits ≤ 2 * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    ds.mateUpdates = 0 := by
  have h := exactDSSearchInitOn_spec hnS hnT s t d1
    (mkImplicitReduction_cost_eq hnS hnT s t) htight hmate
  refine ⟨h.1, hd1.1 _ _ _ _, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

private def decodeH1R (nT : ℕ) (k : ExactPQKey) : Option (Fin nT) :=
  let idx := (ofLex k).2
  if h : 0 < idx ∧ idx - 1 < nT then some ⟨idx - 1, h.2⟩ else none

private theorem decodeH1R_h1RKey (σR : LeftV nS nT → ℝ) (v : Fin nT) :
    decodeH1R nT (h1RKey σR v) = some v := by
  simp [decodeH1R, h1RKey]

private def decodeH1B (nS : ℕ) (k : ExactPQKey) : Option (Fin nS) :=
  let idx := (ofLex k).2
  if h : 0 < idx ∧ idx - 1 < nS then some ⟨idx - 1, h.2⟩ else none

private theorem decodeH1B_h1BKey (σB : RightV nS nT → ℝ) (u : Fin nS) :
    decodeH1B nS (h1BKey σB u) = some u := by
  simp [decodeH1B, h1BKey]

private noncomputable def pickTwoEdge (w : LeftV nS nT × RightV nS nT → ℝ)
    (a b : Option (LeftV nS nT × RightV nS nT)) : Option (LeftV nS nT × RightV nS nT) :=
  match a, b with
  | none, x => x
  | x, none => x
  | some e₁, some e₂ => if w e₁ ≤ w e₂ then some e₁ else some e₂

private theorem pickTwoEdge_none_iff (w : LeftV nS nT × RightV nS nT → ℝ)
    (a b : Option (LeftV nS nT × RightV nS nT)) :
    pickTwoEdge w a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [pickTwoEdge]
  split_ifs <;> simp

private theorem pickTwoEdge_some_spec (w : LeftV nS nT × RightV nS nT → ℝ)
    {a b : Option (LeftV nS nT × RightV nS nT)} {e : LeftV nS nT × RightV nS nT}
    (h : pickTwoEdge w a b = some e) :
    (a = some e ∨ b = some e) ∧
    (∀ x, a = some x → w e ≤ w x) ∧
    (∀ y, b = some y → w e ≤ w y) := by
  cases a with
  | none =>
    cases b with
    | none => simp [pickTwoEdge] at h
    | some y =>
      simp only [pickTwoEdge, Option.some.injEq] at h
      subst h
      exact ⟨Or.inr rfl, fun _ hx => (by cases hx),
        fun _ hy => (by cases hy; exact le_rfl)⟩
  | some x =>
    cases b with
    | none =>
      simp only [pickTwoEdge, Option.some.injEq] at h
      subst h
      exact ⟨Or.inl rfl, fun _ hx => (by cases hx; exact le_rfl),
        fun _ hy => (by cases hy)⟩
    | some y =>
      simp only [pickTwoEdge] at h
      split_ifs at h with hxy
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨Or.inl rfl, fun _ hx => by cases hx; exact le_rfl,
          fun _ hy => by cases hy; exact hxy⟩
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨Or.inr rfl, fun _ hx => by cases hx; exact (not_le.mp hxy).le,
          fun _ hy => by cases hy; exact le_rfl⟩

/-- Result of querying the 3-component data structure `𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)`. -/
structure ExactDSQueryResult (nS nT : ℕ) where
  /-- Minimum-reduced-weight crossing edge across `𝒟₁`, `(H₁ʳ, H₁ᵇ)`, and `H₂₃`, if any. -/
  edge : Option (LeftV nS nT × RightV nS nT)
  /-- Operation cost charged by `d1.queryMin`. -/
  d1Cost : ℕ
  /-- Total `AVLTree.minimumVisits` across `H₁ʳ`, `H₁ᵇ`, and `H₂₃`. -/
  heapVis : ℕ

/-- Query `𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)` using the precomputed `ImplicitReduction` weights
(`main.tex:547-554`). Note `min` over `H₁ʳ`, `H₁ᵇ`, and `H₂₃` uses `AVLTree.minimum`. -/
noncomputable def exactDSQueryOn (red : ImplicitReduction nS nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (ds : ExactDS nS nT s t d1) : ExactDSQueryResult nS nT :=
  let q0 := d1.queryMin ds.d1State
  let c0 : Option (LeftV nS nT × RightV nS nT) :=
    q0.1.map fun p => (Sum.inl p.1, Sum.inl p.2)
  let m1R := ds.h1R.minimum
  let v1R := AVLTree.minimumVisits ds.h1R + 1
  let m1B := ds.h1B.minimum
  let v1B := AVLTree.minimumVisits ds.h1B + 1
  let c1 : Option (LeftV nS nT × RightV nS nT) :=
    match m1R, m1B with
    | some kR, some kB =>
      match decodeH1R nT kR, decodeH1B nS kB with
      | some v, some u => some (Sum.inr v, Sum.inr u)
      | _, _ => none
    | _, _ => none
  let m23 := ds.h23.minimum
  let v23 := AVLTree.minimumVisits ds.h23 + 1
  let c23 : Option (LeftV nS nT × RightV nS nT) :=
    m23.bind fun k => (decodeE23Tag nS nT (ofLex k).2).map e23Pair
  let w : LeftV nS nT × RightV nS nT → ℝ :=
    fun e => red.cost e - ds.st.σR e.1 - ds.st.σB e.2
  ⟨pickTwoEdge w c0 (pickTwoEdge w c1 c23), q0.2, v1R + v1B + v23⟩

theorem exactDSQueryOn_d1Cost (red : ImplicitReduction nS nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (ds : ExactDS nS nT s t d1) :
    (exactDSQueryOn red s t d1 ds).d1Cost = (d1.queryMin ds.d1State).2 := by rfl

/-- Query `𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)` for a minimum-reduced-weight crossing edge (`main.tex:547-554`).
Note `min` over `H₁ʳ`, `H₁ᵇ`, and `H₂₃` uses `AVLTree.minimum` (leftmost descent). -/
noncomputable def exactDSQuery (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    (ds : ExactDS nS nT s t d1) : ExactDSQueryResult nS nT :=
  exactDSQueryOn (mkImplicitReduction hnS hnT s t) s t d1 ds

theorem card_r1Active_le (R' : Finset (LeftV nS nT)) : (r1Active R').card ≤ nT :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin nT)

theorem card_b1Active_le (B' : Finset (RightV nS nT)) : (b1Active B').card ≤ nS :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin nS)

theorem card_e23Active_le (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    (e23Active R' B').card ≤ nS + nT :=
  (Finset.card_le_univ _).trans_eq (by simp)

private theorem minimumVisits_le_two_mul_log {α : Type*} [LinearOrder α]
    {t : AVLTree α} (ht : t.Valid) {cap : ℕ} (hcap : t.elements.card ≤ cap) :
    AVLTree.minimumVisits t + 1 ≤ 2 * Nat.log 2 (cap + 1) + 1 := by
  have h1 := AVLTree.minimumVisits_le_cachedHeight ht.heightConsistent
  have h2 := ht.cachedHeight_le_two_mul_log
  have hlog : Nat.log 2 (t.elements.card + 1) ≤ Nat.log 2 (cap + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right hcap 1)
  omega

theorem exactDSQueryOn_spec {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D} {red : ImplicitReduction nS nT}
    {d1 : DynamicBCP nS nT s t}
    {M : Finset (LeftV nS nT × RightV nS nT)} {ds : ExactDS nS nT s t d1}
    (hinv : ExactDSInvOn hnS hnT s t red d1 M ds) :
    let res := exactDSQueryOn red s t d1 ds
    let w : LeftV nS nT × RightV nS nT → ℝ :=
      fun e => reductionCost hnS hnT s t e - ds.st.σR e.1 - ds.st.σB e.2
    res.heapVis ≤ 3 * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    (res.edge = none → crossingEdges nS nT ds.st.R' ds.st.B' = ∅) ∧
    (∀ eStar, res.edge = some eStar →
      eStar ∈ crossingEdges nS nT ds.st.R' ds.st.B' ∧
      ∀ e ∈ crossingEdges nS nT ds.st.R' ds.st.B', w eStar ≤ w e) := by
  dsimp only [exactDSQueryOn]
  set q0 := d1.queryMin ds.d1State
  set c0 : Option (LeftV nS nT × RightV nS nT) := q0.1.map fun p => (Sum.inl p.1, Sum.inl p.2)
  set m1R := ds.h1R.minimum
  set v1R := AVLTree.minimumVisits ds.h1R + 1
  set m1B := ds.h1B.minimum
  set v1B := AVLTree.minimumVisits ds.h1B + 1
  set c1 : Option (LeftV nS nT × RightV nS nT) :=
    match m1R, m1B with
    | some kR, some kB =>
      match decodeH1R nT kR, decodeH1B nS kB with
      | some v, some u => some (Sum.inr v, Sum.inr u)
      | _, _ => none
    | _, _ => none
  set m23 := ds.h23.minimum
  set v23 := AVLTree.minimumVisits ds.h23 + 1
  set c23 : Option (LeftV nS nT × RightV nS nT) :=
    m23.bind fun k => (decodeE23Tag nS nT (ofLex k).2).map e23Pair
  let w : LeftV nS nT × RightV nS nT → ℝ :=
    fun e => reductionCost hnS hnT s t e - ds.st.σR e.1 - ds.st.σB e.2
  have hw_eq : (fun e => red.cost e - ds.st.σR e.1 - ds.st.σB e.2) = w := by
    funext e
    simp [w, hinv.red_cost]
  rw [hw_eq]
  have hv1R : v1R ≤ 2 * Nat.log 2 (nS + nT + 1) + 1 := by
    refine minimumVisits_le_two_mul_log hinv.h1R_valid ?_
    rw [hinv.h1R_elems]
    exact (Finset.card_image_le).trans ((card_r1Active_le _).trans (Nat.le_add_left _ _))
  have hv1B : v1B ≤ 2 * Nat.log 2 (nS + nT + 1) + 1 := by
    refine minimumVisits_le_two_mul_log hinv.h1B_valid ?_
    rw [hinv.h1B_elems]
    exact (Finset.card_image_le).trans ((card_b1Active_le _).trans (Nat.le_add_right _ _))
  have hv23 : v23 ≤ 2 * Nat.log 2 (nS + nT + 1) + 1 := by
    refine minimumVisits_le_two_mul_log hinv.h23_valid ?_
    rw [hinv.h23_elems]
    exact (Finset.card_image_le).trans (card_e23Active_le _ _)
  have hheap_vis : v1R + v1B + v23 ≤ 3 * (2 * Nat.log 2 (nS + nT + 1) + 1) := by omega
  obtain ⟨σR₀, σB₀, hσR₀, hσB₀, hd1_inv⟩ := hinv.d1_inv
  have hc0_spec :
      (c0 = none → ∀ e ∈ e0Crossing ds.st.R' ds.st.B', False) ∧
      (∀ e₀, c0 = some e₀ → e₀ ∈ e0Crossing ds.st.R' ds.st.B' ∧
        ∀ e ∈ e0Crossing ds.st.R' ds.st.B', w e₀ ≤ w e) := by
    constructor
    · intro hc0 e he
      have hq0_none : q0.1 = none := by
        cases hq : q0.1
        · rfl
        · simp [c0, hq] at hc0
      have hnot := d1.queryMin_none ds.d1State _ _ σR₀ σB₀ hd1_inv hq0_none
      rcases e with ⟨u | v', v | u'⟩
      · exact hnot ⟨⟨u, (e0Crossing_mem_iff _ _ u v).mp he |>.1⟩,
          ⟨v, (e0Crossing_mem_iff _ _ u v).mp he |>.2⟩⟩
      · simp at he
      · simp at he
      · simp at he
    · intro e₀ he₀
      cases hq : q0.1 with
      | none => simp [c0, hq] at he₀
      | some p =>
        simp only [c0, hq, Option.map_some, Option.some.injEq] at he₀
        rcases p with ⟨u₀, v₀⟩
        subst he₀
        obtain ⟨hu₀, hv₀, hmin⟩ := d1.queryMin_some ds.d1State _ _ σR₀ σB₀ u₀ v₀ hd1_inv hq
        refine ⟨(e0Crossing_mem_iff _ _ u₀ v₀).mpr ⟨hu₀, hv₀⟩, fun e he => ?_⟩
        rcases e with ⟨u | v', v | u'⟩
        · have ⟨hu, hv⟩ := (e0Crossing_mem_iff _ _ u v).mp he
          have hle := hmin u hu v hv
          simpa only [w, reductionCost_inl_inl, hσR₀ u₀ hu₀, hσB₀ v₀ hv₀,
            hσR₀ u hu, hσB₀ v hv] using hle
        · simp at he
        · simp at he
        · simp at he
  have hc1_spec :
      (c1 = none → ∀ v ∈ r1Active ds.st.R', ∀ u ∈ b1Active ds.st.B', False) ∧
      (∀ e₁, c1 = some e₁ → e₁ ∈ e1Crossing ds.st.R' ds.st.B' ∧
        ∀ v ∈ r1Active ds.st.R', ∀ u ∈ b1Active ds.st.B',
          w e₁ ≤ -(ds.st.σR (Sum.inr v) + ds.st.σB (Sum.inr u))) := by
    have hm1R : OrderedSet.LeastResult ds.h1R.elements m1R :=
      AVLTree.minimum_spec hinv.h1R_valid.ordered
    have hm1B : OrderedSet.LeastResult ds.h1B.elements m1B :=
      AVLTree.minimum_spec hinv.h1B_valid.ordered
    have hnone : c1 = none → r1Active ds.st.R' = ∅ ∨ b1Active ds.st.B' = ∅ := by
      intro hc1
      cases hmR : m1R with
      | none =>
        left
        have h_empty : ds.h1R.elements = ∅ := by rw [hmR] at hm1R; exact hm1R
        rw [hinv.h1R_elems, Finset.image_eq_empty] at h_empty
        exact h_empty
      | some kR =>
        cases hmB : m1B with
        | none =>
          right
          have h_empty : ds.h1B.elements = ∅ := by rw [hmB] at hm1B; exact hm1B
          rw [hinv.h1B_elems, Finset.image_eq_empty] at h_empty
          exact h_empty
        | some kB =>
          exfalso
          have hkR_mem : kR ∈ ds.h1R.elements := by rw [hmR] at hm1R; exact hm1R.1
          have hkB_mem : kB ∈ ds.h1B.elements := by rw [hmB] at hm1B; exact hm1B.1
          rw [hinv.h1R_elems, Finset.mem_image] at hkR_mem
          rw [hinv.h1B_elems, Finset.mem_image] at hkB_mem
          obtain ⟨v₀, _, rfl⟩ := hkR_mem
          obtain ⟨u₀, _, rfl⟩ := hkB_mem
          simp [c1, hmR, hmB, decodeH1R_h1RKey, decodeH1B_h1BKey] at hc1
    constructor
    · intro hc1 v hv u hu
      rcases hnone hc1 with hR | hB
      · simp [hR] at hv
      · simp [hB] at hu
    · intro e₁ he₁
      cases hmR : m1R with
      | none => simp [c1, hmR] at he₁
      | some kR =>
        cases hmB : m1B with
        | none => simp [c1, hmR, hmB] at he₁
        | some kB =>
          have hmR_spec : kR ∈ ds.h1R.elements ∧ ∀ b ∈ ds.h1R.elements, kR ≤ b := by
            rw [hmR] at hm1R; exact hm1R
          have hmB_spec : kB ∈ ds.h1B.elements ∧ ∀ b ∈ ds.h1B.elements, kB ≤ b := by
            rw [hmB] at hm1B; exact hm1B
          rw [hinv.h1R_elems, Finset.mem_image] at hmR_spec
          obtain ⟨⟨v₀, hv₀_mem, rfl⟩, hminR⟩ := hmR_spec
          rw [hinv.h1B_elems, Finset.mem_image] at hmB_spec
          obtain ⟨⟨u₀, hu₀_mem, rfl⟩, hminB⟩ := hmB_spec
          simp only [c1, hmR, hmB, decodeH1R_h1RKey, decodeH1B_h1BKey,
            Option.some.injEq] at he₁
          subst he₁
          refine ⟨?_, fun v hv u hu => ?_⟩
          · rw [mem_e1Crossing, mem_crossingEdges]
            exact ⟨⟨(mem_r1Active _ _).mp hv₀_mem, (mem_b1Active _ _).mp hu₀_mem,
              reductionGraph_inr_inr nS nT v₀ u₀⟩, rfl, rfl⟩
          · have hleR : h1RKey ds.st.σR v₀ ≤ h1RKey ds.st.σR v :=
              hminR _ (Finset.mem_image_of_mem _ hv)
            have hleB : h1BKey ds.st.σB u₀ ≤ h1BKey ds.st.σB u :=
              hminB _ (Finset.mem_image_of_mem _ hu)
            have hR_le : -ds.st.σR (Sum.inr v₀) ≤ -ds.st.σR (Sum.inr v) := by
              rw [h1RKey, h1RKey, Prod.Lex.le_iff] at hleR
              simp only [ofLex_toLex] at hleR
              rcases hleR with h | ⟨h, _⟩
              · exact h.le
              · exact h.le
            have hB_le : -ds.st.σB (Sum.inr u₀) ≤ -ds.st.σB (Sum.inr u) := by
              rw [h1BKey, h1BKey, Prod.Lex.le_iff] at hleB
              simp only [ofLex_toLex] at hleB
              rcases hleB with h | ⟨h, _⟩
              · exact h.le
              · exact h.le
            simp only [w, reductionCost_inr_inr, zero_sub]
            linarith
  have hh23_elems' : ds.h23.elements =
      (e23Active ds.st.R' ds.st.B').image (h23Key hnS hnT s t ds.st.σR ds.st.σB) := by
    rw [hinv.h23_elems, h23KeyOn_eq_h23Key hinv.red_cost]
  have hc23_spec :
      (c23 = none → ∀ e ∈ e23Crossing ds.st.R' ds.st.B', False) ∧
      (∀ e₂₃, c23 = some e₂₃ → e₂₃ ∈ e23Crossing ds.st.R' ds.st.B' ∧
        ∀ e ∈ e23Crossing ds.st.R' ds.st.B', w e₂₃ ≤ w e) := by
    have hm23 : OrderedSet.LeastResult ds.h23.elements m23 :=
      AVLTree.minimum_spec hinv.h23_valid.ordered
    constructor
    · intro hc23 e he
      cases hm : m23 with
      | none =>
        have h_empty : ds.h23.elements = ∅ := by rw [hm] at hm23; exact hm23
        rw [hh23_elems', Finset.image_eq_empty] at h_empty
        obtain ⟨x, hx, _⟩ := (mem_e23Crossing_iff ds.st.R' ds.st.B' e).mp he
        simp [h_empty] at hx
      | some k =>
        exfalso
        have hk_mem : k ∈ ds.h23.elements := by rw [hm] at hm23; exact hm23.1
        rw [hh23_elems', Finset.mem_image] at hk_mem
        obtain ⟨x₀, _, rfl⟩ := hk_mem
        simp [c23, hm, h23Key, decodeE23Tag_e23EdgeTag] at hc23
    · intro e₂₃ he₂₃
      cases hm : m23 with
      | none => simp [c23, hm] at he₂₃
      | some k =>
        have hm_spec : k ∈ ds.h23.elements ∧ ∀ b ∈ ds.h23.elements, k ≤ b := by
          rw [hm] at hm23; exact hm23
        rw [hh23_elems', Finset.mem_image] at hm_spec
        obtain ⟨⟨x₀, hx₀_mem, rfl⟩, hmin23⟩ := hm_spec
        simp only [c23, hm, Option.bind_some, h23Key, ofLex_toLex, decodeE23Tag_e23EdgeTag,
          Option.map_some, Option.some.injEq] at he₂₃
        subst he₂₃
        refine ⟨(mem_e23Crossing_iff ds.st.R' ds.st.B' _).mpr ⟨x₀, hx₀_mem, rfl⟩, fun e he => ?_⟩
        obtain ⟨x, hx_mem, rfl⟩ := (mem_e23Crossing_iff ds.st.R' ds.st.B' e).mp he
        have hle := hmin23 _ (Finset.mem_image_of_mem (h23Key hnS hnT s t ds.st.σR ds.st.σB) hx_mem)
        rw [h23Key, h23Key, Prod.Lex.le_iff] at hle
        simp only [ofLex_toLex] at hle
        rcases hle with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
  refine ⟨hheap_vis, ?_, ?_⟩
  · intro hnone
    rw [pickTwoEdge_none_iff, pickTwoEdge_none_iff] at hnone
    obtain ⟨hc0, hc1, hc23⟩ := hnone
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    rw [crossingEdges_eq_union] at he
    simp only [Finset.mem_union] at he
    rcases he with (he0 | he1) | he23
    · exact hc0_spec.1 hc0 e he0
    · rw [mem_e1Crossing, mem_crossingEdges] at he1
      rcases e with ⟨u | v, v' | u'⟩
      · simp at he1
      · simp at he1
      · simp at he1
      · exact hc1_spec.1 hc1 v ((mem_r1Active _ _).mpr he1.1.1)
          u' ((mem_b1Active _ _).mpr he1.1.2.1)
    · exact hc23_spec.1 hc23 e he23
  · intro eStar heStar
    obtain ⟨hmem_outer, hle0, hle123⟩ := pickTwoEdge_some_spec w heStar
    have heStar_mem : eStar ∈ crossingEdges nS nT ds.st.R' ds.st.B' := by
      rcases hmem_outer with hc0 | hc123
      · have h0 := (hc0_spec.2 eStar hc0).1
        rw [crossingEdges_eq_union]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
      · obtain ⟨hmem_inner, _, _⟩ := pickTwoEdge_some_spec w hc123
        rw [crossingEdges_eq_union]
        rcases hmem_inner with hc1 | hc23
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hc1_spec.2 eStar hc1).1)
        · exact Finset.mem_union_right _ (hc23_spec.2 eStar hc23).1
    refine ⟨heStar_mem, ?_⟩
    refine (exactDS_min_iff hnS hnT s t ds.st.R' ds.st.B' ds.st.σR ds.st.σB eStar).mpr
      ⟨?_, ?_, ?_⟩
    · intro e he
      by_cases hc0_eq : c0 = none
      · exact False.elim (hc0_spec.1 hc0_eq e he)
      · obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.mp hc0_eq
        exact (hle0 x₀ hx₀).trans ((hc0_spec.2 x₀ hx₀).2 e he)
    · intro v hv u hu
      by_cases hc1_eq : c1 = none
      · exact False.elim (hc1_spec.1 hc1_eq v hv u hu)
      · obtain ⟨x₁, hx₁⟩ := Option.ne_none_iff_exists'.mp hc1_eq
        have hle_c123 : w eStar ≤ w x₁ := by
          cases hc123 : pickTwoEdge w c1 c23 with
          | none =>
            rw [pickTwoEdge_none_iff] at hc123
            simp [hc123.1] at hx₁
          | some x123 =>
            have hx123_le := hle123 x123 hc123
            have ⟨_, hx₁_le, _⟩ := pickTwoEdge_some_spec w hc123
            exact hx123_le.trans (hx₁_le x₁ hx₁)
        exact hle_c123.trans ((hc1_spec.2 x₁ hx₁).2 v hv u hu)
    · intro e he
      by_cases hc23_eq : c23 = none
      · exact False.elim (hc23_spec.1 hc23_eq e he)
      · obtain ⟨x₂₃, hx₂₃⟩ := Option.ne_none_iff_exists'.mp hc23_eq
        have hle_c123 : w eStar ≤ w x₂₃ := by
          cases hc123 : pickTwoEdge w c1 c23 with
          | none =>
            rw [pickTwoEdge_none_iff] at hc123
            simp [hc123.2] at hx₂₃
          | some x123 =>
            have hx123_le := hle123 x123 hc123
            have ⟨_, _, hx₂₃_le⟩ := pickTwoEdge_some_spec w hc123
            exact hx123_le.trans (hx₂₃_le x₂₃ hx₂₃)
        exact hle_c123.trans ((hc23_spec.2 x₂₃ hx₂₃).2 e he)

theorem exactDSQuery_spec (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (d1 : DynamicBCP nS nT s t)
    {d1Build d1Op : ℕ → ℕ} (hd1 : d1.HasCostBounds d1Build d1Op)
    {M : Finset (LeftV nS nT × RightV nS nT)} {ds : ExactDS nS nT s t d1}
    (hinv : ExactDSInv hnS hnT s t d1 M ds) :
    let res := exactDSQuery hnS hnT s t d1 ds
    let w : LeftV nS nT × RightV nS nT → ℝ :=
      fun e => reductionCost hnS hnT s t e - ds.st.σR e.1 - ds.st.σB e.2
    res.d1Cost ≤ d1Op (nS + nT) ∧
    res.heapVis ≤ 3 * (2 * Nat.log 2 (nS + nT + 1) + 1) ∧
    (res.edge = none → crossingEdges nS nT ds.st.R' ds.st.B' = ∅) ∧
    (∀ eStar, res.edge = some eStar →
      eStar ∈ crossingEdges nS nT ds.st.R' ds.st.B' ∧
      ∀ e ∈ crossingEdges nS nT ds.st.R' ds.st.B', w eStar ≤ w e) := by
  have hq := exactDSQueryOn_spec hinv
  exact ⟨hd1.2.2.2 ds.d1State, hq.1, hq.2.1, hq.2.2⟩

/-- Dual adjustment on `ExactDS`: leaves `σR, σB, R', B'` and all `𝒟₁`/`H₁ʳ`/`H₁ᵇ`/`H₂₃`
structures completely untouched (`O(1)` update to `Δ, y, z`). -/
def exactDSDualAdjust {s : Fin nS → Point2D} {t : Fin nT → Point2D} {d1 : DynamicBCP nS nT s t}
    (ds : ExactDS nS nT s t d1) (δ : ℝ) : ExactDS nS nT s t d1 :=
  { ds with st := exactSearchDualAdjust ds.st δ }

@[simp] theorem exactDSDualAdjust_st {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).st = exactSearchDualAdjust ds.st δ := by rfl

@[simp] theorem exactDSDualAdjust_mate {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).mate = ds.mate := by rfl

@[simp] theorem exactDSDualAdjust_d1State {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).d1State = ds.d1State := by rfl

@[simp] theorem exactDSDualAdjust_h1R {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).h1R = ds.h1R := by rfl

@[simp] theorem exactDSDualAdjust_h1B {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).h1B = ds.h1B := by rfl

@[simp] theorem exactDSDualAdjust_h23 {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).h23 = ds.h23 := by rfl

@[simp] theorem exactDSDualAdjust_d1BuildCost {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).d1BuildCost = ds.d1BuildCost := by rfl

@[simp] theorem exactDSDualAdjust_d1OpCost {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).d1OpCost = ds.d1OpCost := by rfl

@[simp] theorem exactDSDualAdjust_d1Ops {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).d1Ops = ds.d1Ops := by rfl

@[simp] theorem exactDSDualAdjust_heapVisits {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).heapVisits = ds.heapVisits := by rfl

@[simp] theorem exactDSDualAdjust_mateUpdates {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {d1 : DynamicBCP nS nT s t} (ds : ExactDS nS nT s t d1) (δ : ℝ) :
    (exactDSDualAdjust ds δ).mateUpdates = ds.mateUpdates := by rfl

theorem exactDSDualAdjustOn_inv {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D} {red : ImplicitReduction nS nT}
    {d1 : DynamicBCP nS nT s t}
    {M : Finset (LeftV nS nT × RightV nS nT)} {ds : ExactDS nS nT s t d1}
    (hinv : ExactDSInvOn hnS hnT s t red d1 M ds) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hδ_le : ∀ e ∈ crossingEdges nS nT ds.st.R' ds.st.B',
      δ ≤ reductionCost hnS hnT s t e - ds.st.y e.1 - ds.st.z e.2) :
    ExactDSInvOn hnS hnT s t red d1 M (exactDSDualAdjust ds δ) := by
  refine ⟨hinv.red_cost, exactSearchDualAdjust_inv hinv.search hδ_nonneg hδ_le, hinv.mate, ?_,
    hinv.h1R_valid, ?_, hinv.h1B_valid, ?_, hinv.h23_valid, ?_⟩
  · simpa only [exactDSDualAdjust_st, exactDSDualAdjust_d1State, exactDSDualAdjust_d1BuildCost,
      exactDSDualAdjust_d1OpCost, exactDSDualAdjust_d1Ops,
      exactSearchDualAdjust_R', exactSearchDualAdjust_B',
      exactSearchDualAdjust_σR, exactSearchDualAdjust_σB]
      using hinv.d1_reach
  · simpa only [exactDSDualAdjust_st, exactDSDualAdjust_h1R, exactSearchDualAdjust_R',
      exactSearchDualAdjust_σR] using hinv.h1R_elems
  · simpa only [exactDSDualAdjust_st, exactDSDualAdjust_h1B, exactSearchDualAdjust_B',
      exactSearchDualAdjust_σB] using hinv.h1B_elems
  · simpa only [exactDSDualAdjust_st, exactDSDualAdjust_h23, exactSearchDualAdjust_R',
      exactSearchDualAdjust_B', exactSearchDualAdjust_σR, exactSearchDualAdjust_σB]
      using hinv.h23_elems

theorem exactDSDualAdjust_inv {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D} {d1 : DynamicBCP nS nT s t}
    {M : Finset (LeftV nS nT × RightV nS nT)} {ds : ExactDS nS nT s t d1}
    (hinv : ExactDSInv hnS hnT s t d1 M ds) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hδ_le : ∀ e ∈ crossingEdges nS nT ds.st.R' ds.st.B',
      δ ≤ reductionCost hnS hnT s t e - ds.st.y e.1 - ds.st.z e.2) :
    ExactDSInv hnS hnT s t d1 M (exactDSDualAdjust ds δ) :=
  exactDSDualAdjustOn_inv hinv hδ_nonneg hδ_le

end ExecutedDS

end Papers.arxiv_2109_07524
