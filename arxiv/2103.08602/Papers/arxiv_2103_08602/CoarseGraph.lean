module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albert T. Schmitz, Nicolas P. D. Sawaya,
Sonika Johri, and A.Y. Matsuura, "Graph Optimization Perspective for Low-Depth Trotter-Suzuki
Decomposition", arXiv:2103.08602 (v2), https://arxiv.org/abs/2103.08602.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2103_08602.ElementaryGates

/-!
# Traveling Shopper Problem, Non-Entangling Subgroup, and Coarse-Grained PFG

This module formalizes the combinatorial optimization model and non-entangling quotient graph from
Section 4 of `arXiv:2103.08602v2`:
1. The Traveling Shopper Problem (TShP), the Traveling Salesman Problem (TSP), and the exact
   reduction `tspToShopperInstance` under the unique-store promise;
2. The six single-qubit Clifford operations modulo Pauli phases, the backward group action
   `backwardAct` of `SymplecticAut N` on `PauliFrame N`, the non-entangling subgroup
   $\cancel{E}_N \le \mathrm{Sp}(2N, \mathbb{F}_2)$ (`nonEntanglingSubgroup`), the equivalence
   relation `EquallyEntangled` and quotient `EEF N`, and the coarse-grained Pauli Frame Graph
   $[\mathrm{PFG}_N]$ (`coarsePFG N`).

## Main declarations

- `Papers.«arxiv-2103.08602».TravelingShopperInstance`,
  `Papers.«arxiv-2103.08602».shopperTourCost`, `Papers.«arxiv-2103.08602».IsValidShopperTour`,
  `Papers.«arxiv-2103.08602».tspToShopperInstance`,
  `Papers.«arxiv-2103.08602».isValidShopperTour_tspToShopperInstance_iff`
- `Papers.«arxiv-2103.08602».SingleQubitClifford`, `Papers.«arxiv-2103.08602».backwardAct`,
  `Papers.«arxiv-2103.08602».nonEntanglingSubgroup`, `Papers.«arxiv-2103.08602».EquallyEntangled`,
  `Papers.«arxiv-2103.08602».equallyEntangled_iff_exists_mem_nonEntanglingSubgroup`
- `Papers.«arxiv-2103.08602».eefSetoid`, `Papers.«arxiv-2103.08602».EEF`,
  `Papers.«arxiv-2103.08602».toEEF`, `Papers.«arxiv-2103.08602».coarsePFG`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 4, lines 354–357: `TravelingShopperInstance`, `shopperTourCost`, `IsValidShopperTour`,
    `IsValidSalesmanTour`, `salesmanTourCost`, `tspToShopperInstance`,
    `existsUnique_store_sells_tspToShopperInstance`,
    `isValidShopperTour_tspToShopperInstance_iff`, `shopperTourCost_tspToShopperInstance`
  - Section 4, Eq. (22) and lines 358–366, 388: `SingleQubitClifford`, `backwardAct`,
    `nonEntanglingGenerators`, `nonEntanglingSubgroup`, `NonEntanglingStep`, `EquallyEntangled`,
    `equallyEntangled_iff_exists_mem_nonEntanglingSubgroup`, `eefSetoid`, `EEF`, `toEEF`,
    `coarsePFG`
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

/-! ### 1. The Traveling Shopper Problem (TShP) and Reduction from TSP -/

/-- An instance of the Traveling Shopper Problem (TShP) over a type `Store` of locations and a type
`Item` of required items: the shopper starts and finishes at `home`, store `s` sells item `x` when
`sells s x = true`, and traveling from store `s₁` to store `s₂` incurs cost `dist s₁ s₂`. -/
structure TravelingShopperInstance (Store Item : Type*) where
  /-- The shopper's starting and ending location. -/
  home : Store
  /-- Store-item availability indicator: `sells s x = true` iff store `s` carries item `x`. -/
  sells : Store → Item → Bool
  /-- Pairwise travel distance between stores. -/
  dist : Store → Store → ℕ

/-- Total travel distance along a sequence of visited stores `tour : List Store` under a pairwise
distance function `d : Store → Store → ℕ`. -/
def tourDistance {Store : Type*} (d : Store → Store → ℕ) : List Store → ℕ
  | [] => 0
  | [_] => 0
  | s₁ :: s₂ :: rest => d s₁ s₂ + tourDistance d (s₂ :: rest)

@[simp, grind =]
lemma tourDistance_nil {Store : Type*} (d : Store → Store → ℕ) :
    tourDistance d [] = 0 :=
  rfl

@[simp, grind =]
lemma tourDistance_singleton {Store : Type*} (d : Store → Store → ℕ) (s : Store) :
    tourDistance d [s] = 0 :=
  rfl

@[simp, grind =]
lemma tourDistance_cons_cons {Store : Type*} (d : Store → Store → ℕ) (s₁ s₂ : Store)
    (rest : List Store) :
    tourDistance d (s₁ :: s₂ :: rest) = d s₁ s₂ + tourDistance d (s₂ :: rest) :=
  rfl

/-- Total travel cost of a shopper tour `tour : List Store` in a `TravelingShopperInstance`. -/
def shopperTourCost {Store Item : Type*} (I : TravelingShopperInstance Store Item)
    (tour : List Store) : ℕ :=
  tourDistance I.dist tour

lemma shopperTourCost_def {Store Item : Type*} (I : TravelingShopperInstance Store Item)
    (tour : List Store) :
    shopperTourCost I tour = tourDistance I.dist tour :=
  rfl

/-- A store sequence `tour : List Store` is a valid shopper tour for `I` if it starts at `I.home`,
ends at `I.home`, and visits at least one store selling each item `x : Item`. -/
structure IsValidShopperTour {Store Item : Type*} (I : TravelingShopperInstance Store Item)
    (tour : List Store) : Prop where
  /-- The tour begins at `I.home`. -/
  head?_eq : tour.head? = some I.home
  /-- The tour returns to `I.home` at its final stop. -/
  getLast?_eq : tour.getLast? = some I.home
  /-- Every item on the shopping list is sold by at least one store visited along `tour`. -/
  covers_items : ∀ x : Item, ∃ s ∈ tour, I.sells s x = true

/-- Any valid shopper tour is non-empty. -/
lemma IsValidShopperTour.ne_nil {Store Item : Type*} {I : TravelingShopperInstance Store Item}
    {tour : List Store} (h : IsValidShopperTour I tour) : tour ≠ [] := by
  rintro rfl
  exact absurd h.head?_eq (by simp)

/-- The home location `I.home` belongs to any valid shopper tour. -/
lemma IsValidShopperTour.home_mem {Store Item : Type*} {I : TravelingShopperInstance Store Item}
    {tour : List Store} (h : IsValidShopperTour I tour) : I.home ∈ tour :=
  List.mem_of_head? h.head?_eq

/-- A valid Traveling Salesman Problem (TSP) tour starting and ending at `home` that visits every
required target location in `targets : Set Store`. -/
structure IsValidSalesmanTour {Store : Type*} (home : Store) (targets : Set Store)
    (tour : List Store) : Prop where
  /-- The salesman tour begins at `home`. -/
  head?_eq : tour.head? = some home
  /-- The salesman tour ends at `home`. -/
  getLast?_eq : tour.getLast? = some home
  /-- Every required target location is visited by the tour. -/
  visits_targets : ∀ s ∈ targets, s ∈ tour

/-- Total travel cost of a salesman tour `tour : List Store` under distance function `dist`. -/
def salesmanTourCost {Store : Type*} (dist : Store → Store → ℕ) (tour : List Store) : ℕ :=
  tourDistance dist tour

/-- Canonical reduction from the Traveling Salesman Problem to the Traveling Shopper Problem
obtained by adding the promise that each item `x : Item` is sold by a unique store `f x`. -/
noncomputable def tspToShopperInstance {Store Item : Type*} (home : Store)
    (dist : Store → Store → ℕ) (f : Item → Store) : TravelingShopperInstance Store Item where
  home := home
  sells s x := @decide (s = f x) (Classical.propDecidable _)
  dist := dist

@[simp, grind =]
lemma tspToShopperInstance_sells {Store Item : Type*} (home : Store) (dist : Store → Store → ℕ)
    (f : Item → Store) (s : Store) (x : Item) :
    (tspToShopperInstance home dist f).sells s x = true ↔ s = f x := by
  simp [tspToShopperInstance]

/-- Under `tspToShopperInstance home dist f`, each item `x` is sold by a unique store `f x`. -/
theorem existsUnique_store_sells_tspToShopperInstance {Store Item : Type*} (home : Store)
    (dist : Store → Store → ℕ) (f : Item → Store) (x : Item) :
    ∃! s : Store, (tspToShopperInstance home dist f).sells s x = true :=
  ⟨f x, (tspToShopperInstance_sells home dist f (f x) x).mpr rfl,
    fun _ hs ↦ (tspToShopperInstance_sells home dist f _ x).mp hs⟩

/-- A tour is a valid shopper tour for `tspToShopperInstance home dist f` if and only if it is a
valid salesman tour starting and ending at `home` that visits every target store in
`Set.range f`. -/
theorem isValidShopperTour_tspToShopperInstance_iff {Store Item : Type*} (home : Store)
    (dist : Store → Store → ℕ) (f : Item → Store) (tour : List Store) :
    IsValidShopperTour (tspToShopperInstance home dist f) tour ↔
      IsValidSalesmanTour home (Set.range f) tour := by
  constructor
  · rintro ⟨hhead, hlast, hcovers⟩
    refine ⟨hhead, hlast, ?_⟩
    rintro s ⟨x, rfl⟩
    rcases hcovers x with ⟨s', hs', hs'eq⟩
    rw [(tspToShopperInstance_sells home dist f s' x).mp hs'eq] at hs'
    exact hs'
  · rintro ⟨hhead, hlast, hvisits⟩
    exact ⟨hhead, hlast, fun x ↦ ⟨f x, hvisits (f x) ⟨x, rfl⟩,
      (tspToShopperInstance_sells home dist f (f x) x).mpr rfl⟩⟩

/-- The TSP-to-TShP reduction preserves exact tour travel costs. -/
@[simp, grind =]
theorem shopperTourCost_tspToShopperInstance {Store Item : Type*} (home : Store)
    (dist : Store → Store → ℕ) (f : Item → Store) (tour : List Store) :
    shopperTourCost (tspToShopperInstance home dist f) tour = salesmanTourCost dist tour :=
  rfl

/-! ### 2. Single-Qubit Cliffords, Backward Action, Non-Entangling Subgroup, and `coarsePFG` -/

/-- The six single-qubit Clifford operations modulo single-qubit Pauli operators:
$\{I, H, P, HP, PH, K = HPH\}$. -/
inductive SingleQubitClifford : Type
  /-- Identity gate $I$. -/
  | id : SingleQubitClifford
  /-- Hadamard gate $H$. -/
  | h : SingleQubitClifford
  /-- Phase gate $P = R_Z(\pi / 2)$. -/
  | p : SingleQubitClifford
  /-- Composite gate $H \circ P$. -/
  | hp : SingleQubitClifford
  /-- Composite gate $P \circ H$. -/
  | ph : SingleQubitClifford
  /-- $\pm$-basis phase gate $K = H \circ P \circ H$. -/
  | k : SingleQubitClifford
  deriving DecidableEq

/-- Explicit finite enumeration of the six `SingleQubitClifford` equivalence classes. -/
instance : Fintype SingleQubitClifford where
  elems := {.id, .h, .p, .hp, .ph, .k}
  complete g := by cases g <;> simp

/-- There are exactly $6$ single-qubit Clifford operations modulo Pauli operators. -/
@[simp]
theorem card_singleQubitClifford : Fintype.card SingleQubitClifford = 6 :=
  rfl

/-- Backward action of a single-qubit Clifford operation `g : SingleQubitClifford` at qubit `i` on
a Pauli frame `B : PauliFrame N`. -/
def SingleQubitClifford.act (g : SingleQubitClifford) {N : ℕ} (i : Fin N)
    (B : PauliFrame N) : PauliFrame N :=
  match g with
  | .id => B
  | .h => hGate i B
  | .p => pGate i B
  | .hp => hGate i (pGate i B)
  | .ph => pGate i (hGate i B)
  | .k => kGate i B

@[simp, grind =]
lemma SingleQubitClifford.act_id {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    SingleQubitClifford.id.act i B = B := rfl

@[simp, grind =]
lemma SingleQubitClifford.act_h {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    SingleQubitClifford.h.act i B = hGate i B := rfl

@[simp, grind =]
lemma SingleQubitClifford.act_p {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    SingleQubitClifford.p.act i B = pGate i B := rfl

@[simp, grind =]
lemma SingleQubitClifford.act_hp {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    SingleQubitClifford.hp.act i B = hGate i (pGate i B) := rfl

@[simp, grind =]
lemma SingleQubitClifford.act_ph {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    SingleQubitClifford.ph.act i B = pGate i (hGate i B) := rfl

@[simp, grind =]
lemma SingleQubitClifford.act_k {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    SingleQubitClifford.k.act i B = kGate i B := rfl

/-- Backward group action of a symplectic automorphism $\gamma \in \mathrm{Sp}(2N, \mathbb{F}_2)$
on a Pauli frame $B \in \mathcal{B}_N$, given by right-multiplying the frame's symplectic
automorphism by $\gamma^{-1}$:
$B \mapsto (\gamma_B \gamma^{-1}) \cdot B_0 = (\gamma_B \gamma^{-1} \gamma_B^{-1}) \cdot B$. -/
noncomputable def backwardAct {N : ℕ} (γ : SymplecticAut N) (B : PauliFrame N) : PauliFrame N :=
  (frameEquivSymplecticAut N B * γ⁻¹) • originFrame N

lemma backwardAct_def {N : ℕ} (γ : SymplecticAut N) (B : PauliFrame N) :
    backwardAct γ B = (frameEquivSymplecticAut N B * γ⁻¹) • originFrame N :=
  rfl

/-- Forward-backward conjugation identity for general symplectic automorphisms:
`backwardAct γ B` equals the conjugate `(γ_B * γ⁻¹ * γ_B⁻¹) • B`. -/
theorem backwardAct_eq_conj {N : ℕ} (γ : SymplecticAut N) (B : PauliFrame N) :
    backwardAct γ B =
      (frameEquivSymplecticAut N B * γ⁻¹ * (frameEquivSymplecticAut N B)⁻¹) • B := by
  set α := frameEquivSymplecticAut N B
  have hB : B = α • originFrame N := (frameEquivSymplecticAut_smul_originFrame B).symm
  conv_rhs => rw [hB]
  rw [← mul_smul]
  have hcancel : α * γ⁻¹ * α⁻¹ * α = α * γ⁻¹ := by group
  rw [hcancel, backwardAct_def]

@[simp]
lemma frameEquivSymplecticAut_smul_originFrame_eq {N : ℕ} (γ : SymplecticAut N) :
    frameEquivSymplecticAut N (γ • originFrame N) = γ :=
  (frameEquivSymplecticAut N).apply_symm_apply γ

@[simp]
theorem backwardAct_one {N : ℕ} (B : PauliFrame N) :
    backwardAct (1 : SymplecticAut N) B = B := by
  simp [backwardAct_def]

/-- Multiplicativity of `backwardAct`: applying $\gamma_2$ followed by $\gamma_1$ equals applying
$\gamma_1 \gamma_2$. -/
theorem backwardAct_mul {N : ℕ} (γ₁ γ₂ : SymplecticAut N) (B : PauliFrame N) :
    backwardAct (γ₁ * γ₂) B = backwardAct γ₁ (backwardAct γ₂ B) := by
  simp [backwardAct_def, mul_inv_rev, mul_assoc]

private lemma hAut_mul_self {N : ℕ} (i : Fin N) : hAut (N := N) i * hAut i = 1 := by
  apply (frameEquivSymplecticAut N).symm.injective
  change (hAut i * hAut i) • originFrame N = (1 : SymplecticAut N) • originFrame N
  have hh : hAut i • originFrame N = hGate i (originFrame N) :=
    symplecticAutBetweenFrames_smul (originFrame N) (hGate i (originFrame N))
  have hconj := hGate_eq_conj_hAut i (hGate i (originFrame N))
  have hγ : frameEquivSymplecticAut N (hGate i (originFrame N)) = hAut i := rfl
  rw [hGate_hGate, hγ, ← hh, ← mul_smul] at hconj
  have hcancel : hAut i * hAut i * (hAut i)⁻¹ * hAut i = hAut i * hAut i := by group
  rw [hcancel] at hconj
  rw [one_smul, ← hconj]

private lemma pAut_mul_self {N : ℕ} (i : Fin N) : pAut (N := N) i * pAut i = 1 := by
  apply (frameEquivSymplecticAut N).symm.injective
  change (pAut i * pAut i) • originFrame N = (1 : SymplecticAut N) • originFrame N
  have hp : pAut i • originFrame N = pGate i (originFrame N) :=
    symplecticAutBetweenFrames_smul (originFrame N) (pGate i (originFrame N))
  have hconj := pGate_eq_conj_pAut i (pGate i (originFrame N))
  have hγ : frameEquivSymplecticAut N (pGate i (originFrame N)) = pAut i := rfl
  rw [pGate_pGate, hγ, ← hp, ← mul_smul] at hconj
  have hcancel : pAut i * pAut i * (pAut i)⁻¹ * pAut i = pAut i * pAut i := by group
  rw [hcancel] at hconj
  rw [one_smul, ← hconj]

@[simp]
lemma hAut_inv {N : ℕ} (i : Fin N) : (hAut (N := N) i)⁻¹ = hAut i :=
  inv_eq_of_mul_eq_one_right (hAut_mul_self i)

@[simp]
lemma pAut_inv {N : ℕ} (i : Fin N) : (pAut (N := N) i)⁻¹ = pAut i :=
  inv_eq_of_mul_eq_one_right (pAut_mul_self i)

/-- The backward action of `hAut i` coincides with `hGate i`. -/
@[simp]
theorem backwardAct_hAut {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    backwardAct (hAut i) B = hGate i B := by
  rw [backwardAct_eq_conj, hAut_inv, ← hGate_eq_conj_hAut]

/-- The backward action of `pAut i` coincides with `pGate i`. -/
@[simp]
theorem backwardAct_pAut {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    backwardAct (pAut i) B = pGate i B := by
  rw [backwardAct_eq_conj, pAut_inv, ← pGate_eq_conj_pAut]

/-- The backward action of `permToSymplecticAut N (Equiv.swap i j)` coincides with
`swapGate i j`. -/
@[simp]
theorem backwardAct_swapAut {N : ℕ} (i j : Fin N) (B : PauliFrame N) :
    backwardAct (permToSymplecticAut N (Equiv.swap i j)) B = swapGate i j B := by
  have hinv : (permToSymplecticAut N (Equiv.swap i j))⁻¹ =
      permToSymplecticAut N (Equiv.swap i j) := by
    rw [← map_inv, Equiv.swap_inv]
  rw [backwardAct_eq_conj, hinv, ← swapGate_eq_conj_permToSymplecticAut]

/-- Generating set $\{\mathrm{H}_i, \mathrm{P}_i, \mathrm{SWAP}_{ij}\}_{0 \le i, j < N}$ of the
non-entangling subgroup $\cancel{E}_N \le \mathrm{Sp}(2N, \mathbb{F}_2)$. -/
noncomputable def nonEntanglingGenerators (N : ℕ) : Set (SymplecticAut N) :=
  (Set.range (hAut (N := N))) ∪ (Set.range (pAut (N := N))) ∪
    { γ | ∃ i j : Fin N, γ = permToSymplecticAut N (Equiv.swap i j) }

/-- The non-entangling subgroup $\cancel{E}_N = \langle \mathrm{SWAP}_{ij}, \mathrm{H}_i,
\mathrm{P}_i \rangle_{0 \le i, j < N} \le \mathrm{Sp}(2N, \mathbb{F}_2)$. -/
noncomputable def nonEntanglingSubgroup (N : ℕ) : Subgroup (SymplecticAut N) :=
  Subgroup.closure (nonEntanglingGenerators N)

lemma hAut_mem_nonEntanglingSubgroup {N : ℕ} (i : Fin N) :
    hAut i ∈ nonEntanglingSubgroup N :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))

lemma pAut_mem_nonEntanglingSubgroup {N : ℕ} (i : Fin N) :
    pAut i ∈ nonEntanglingSubgroup N :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))

lemma swapAut_mem_nonEntanglingSubgroup {N : ℕ} (i j : Fin N) :
    permToSymplecticAut N (Equiv.swap i j) ∈ nonEntanglingSubgroup N :=
  Subgroup.subset_closure (Or.inr ⟨i, j, rfl⟩)

/-- Elementary non-entangling step in $\cancel{E}_N$ between two Pauli frames. -/
inductive NonEntanglingStep {N : ℕ} : PauliFrame N → PauliFrame N → Prop
  /-- Single-qubit Hadamard gate step $B \mapsto \mathrm{H}_i(B)$. -/
  | h (i : Fin N) (B : PauliFrame N) : NonEntanglingStep B (hGate i B)
  /-- Single-qubit phase gate step $B \mapsto \mathrm{P}_i(B)$. -/
  | p (i : Fin N) (B : PauliFrame N) : NonEntanglingStep B (pGate i B)
  /-- Two-qubit SWAP gate step $B \mapsto \mathrm{SWAP}_{ij}(B)$. -/
  | swap (i j : Fin N) (B : PauliFrame N) : NonEntanglingStep B (swapGate i j B)

/-- Equivalence relation of equally entangled Pauli frames (EEFs): $B_1$ and $B_2$ are equally
entangled ($B_2 \in [B_1]$) if they are connected by non-entangling generators
$\mathrm{SWAP}_{ij}$, $\mathrm{H}_i$, and $\mathrm{P}_i$ in $\cancel{E}_N$. -/
def EquallyEntangled {N : ℕ} (B₁ B₂ : PauliFrame N) : Prop :=
  Relation.EqvGen NonEntanglingStep B₁ B₂

/-- Reflexivity of `EquallyEntangled`. -/
@[refl]
theorem EquallyEntangled.refl {N : ℕ} (B : PauliFrame N) : EquallyEntangled B B :=
  Relation.EqvGen.refl B

/-- Symmetry of `EquallyEntangled`. -/
@[symm]
theorem EquallyEntangled.symm {N : ℕ} {B₁ B₂ : PauliFrame N} (h : EquallyEntangled B₁ B₂) :
    EquallyEntangled B₂ B₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `EquallyEntangled`. -/
@[trans]
theorem EquallyEntangled.trans {N : ℕ} {B₁ B₂ B₃ : PauliFrame N}
    (h₁ : EquallyEntangled B₁ B₂) (h₂ : EquallyEntangled B₂ B₃) :
    EquallyEntangled B₁ B₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- `hGate i` preserves `EquallyEntangled`. -/
theorem EquallyEntangled.of_hGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    EquallyEntangled B (hGate i B) :=
  Relation.EqvGen.rel _ _ (NonEntanglingStep.h i B)

/-- `pGate i` preserves `EquallyEntangled`. -/
theorem EquallyEntangled.of_pGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    EquallyEntangled B (pGate i B) :=
  Relation.EqvGen.rel _ _ (NonEntanglingStep.p i B)

/-- `swapGate i j` preserves `EquallyEntangled`. -/
theorem EquallyEntangled.of_swapGate {N : ℕ} (i j : Fin N) (B : PauliFrame N) :
    EquallyEntangled B (swapGate i j B) :=
  Relation.EqvGen.rel _ _ (NonEntanglingStep.swap i j B)

/-- `kGate i` preserves `EquallyEntangled`. -/
theorem EquallyEntangled.of_kGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    EquallyEntangled B (kGate i B) :=
  ((EquallyEntangled.of_hGate i B).trans (EquallyEntangled.of_pGate i (hGate i B))).trans
    (EquallyEntangled.of_hGate i (pGate i (hGate i B)))

/-- Every single-qubit Clifford operation preserves `EquallyEntangled`. -/
theorem EquallyEntangled.of_singleQubitClifford {N : ℕ} (g : SingleQubitClifford) (i : Fin N)
    (B : PauliFrame N) :
    EquallyEntangled B (g.act i B) := by
  cases g with
  | id => exact EquallyEntangled.refl B
  | h => exact EquallyEntangled.of_hGate i B
  | p => exact EquallyEntangled.of_pGate i B
  | hp => exact (EquallyEntangled.of_pGate i B).trans (EquallyEntangled.of_hGate i (pGate i B))
  | ph => exact (EquallyEntangled.of_hGate i B).trans (EquallyEntangled.of_pGate i (hGate i B))
  | k => exact EquallyEntangled.of_kGate i B

/-- Two Pauli frames $B_1, B_2 \in \mathcal{B}_N$ are `EquallyEntangled` if and only if $B_2$ lies
in the `nonEntanglingSubgroup N` orbit of $B_1$ under `backwardAct`. -/
theorem equallyEntangled_iff_exists_mem_nonEntanglingSubgroup {N : ℕ} (B₁ B₂ : PauliFrame N) :
    EquallyEntangled B₁ B₂ ↔
      ∃ γ ∈ nonEntanglingSubgroup N, backwardAct γ B₁ = B₂ := by
  constructor
  · intro h
    induction h with
    | rel A C hstep =>
      rcases hstep with ⟨i⟩ | ⟨i⟩ | ⟨i, j⟩
      · exact ⟨hAut i, hAut_mem_nonEntanglingSubgroup i, backwardAct_hAut i A⟩
      · exact ⟨pAut i, pAut_mem_nonEntanglingSubgroup i, backwardAct_pAut i A⟩
      · exact ⟨permToSymplecticAut N (Equiv.swap i j), swapAut_mem_nonEntanglingSubgroup i j,
          backwardAct_swapAut i j A⟩
    | refl B => exact ⟨1, one_mem _, backwardAct_one B⟩
    | symm A C _ ih =>
      rcases ih with ⟨γ, hγ, rfl⟩
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      rw [← backwardAct_mul, inv_mul_cancel, backwardAct_one]
    | trans A C D _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨γ₁, hγ₁, rfl⟩
      rcases ih₂ with ⟨γ₂, hγ₂, rfl⟩
      exact ⟨γ₂ * γ₁, mul_mem hγ₂ hγ₁, backwardAct_mul γ₂ γ₁ A⟩
  · rintro ⟨γ, hγ, rfl⟩
    refine Subgroup.closure_induction (p := fun γ _ ↦ ∀ B, EquallyEntangled B (backwardAct γ B))
      ?_ ?_ ?_ ?_ hγ B₁
    · rintro γ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) B
      · rw [backwardAct_hAut]; exact EquallyEntangled.of_hGate i B
      · rw [backwardAct_pAut]; exact EquallyEntangled.of_pGate i B
      · rw [backwardAct_swapAut]; exact EquallyEntangled.of_swapGate i j B
    · intro B
      rw [backwardAct_one]
    · intro x y _ _ ihx ihy B
      rw [backwardAct_mul]
      exact (ihy B).trans (ihx (backwardAct y B))
    · intro x _ ihx B
      have hsymm := (ihx (backwardAct x⁻¹ B)).symm
      rwa [← backwardAct_mul, mul_inv_cancel, backwardAct_one] at hsymm

/-- The setoid on `PauliFrame N` defined by non-entangling equivalence `EquallyEntangled`. -/
def eefSetoid (N : ℕ) : Setoid (PauliFrame N) where
  r := EquallyEntangled
  iseqv := ⟨EquallyEntangled.refl, EquallyEntangled.symm, EquallyEntangled.trans⟩

/-- The quotient type of Equally Entangled Frames (EEFs) $[B] \in \mathcal{B}_N / \cancel{E}_N$,
forming the vertex set of the coarse-grained Pauli frame graph $[\mathrm{PFG}_N]$. -/
abbrev EEF (N : ℕ) : Type :=
  Quotient (eefSetoid N)

/-- Canonical projection $B \mapsto [B]$ from `PauliFrame N` to its EEF equivalence class. -/
def toEEF {N : ℕ} (B : PauliFrame N) : EEF N :=
  Quotient.mk (eefSetoid N) B

/-- Two Pauli frames project to the same EEF class if and only if they are `EquallyEntangled`. -/
@[simp, grind =]
theorem toEEF_eq_iff {N : ℕ} {B₁ B₂ : PauliFrame N} :
    toEEF B₁ = toEEF B₂ ↔ EquallyEntangled B₁ B₂ :=
  Quotient.eq (r := eefSetoid N)

@[simp]
lemma toEEF_hGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    toEEF (hGate i B) = toEEF B :=
  toEEF_eq_iff.mpr (EquallyEntangled.of_hGate i B).symm

@[simp]
lemma toEEF_pGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    toEEF (pGate i B) = toEEF B :=
  toEEF_eq_iff.mpr (EquallyEntangled.of_pGate i B).symm

@[simp]
lemma toEEF_kGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    toEEF (kGate i B) = toEEF B :=
  toEEF_eq_iff.mpr (EquallyEntangled.of_kGate i B).symm

@[simp]
lemma toEEF_swapGate {N : ℕ} (i j : Fin N) (B : PauliFrame N) :
    toEEF (swapGate i j B) = toEEF B :=
  toEEF_eq_iff.mpr (EquallyEntangled.of_swapGate i j B).symm

@[simp]
lemma toEEF_singleQubitClifford {N : ℕ} (g : SingleQubitClifford) (i : Fin N) (B : PauliFrame N) :
    toEEF (g.act i B) = toEEF B :=
  toEEF_eq_iff.mpr (EquallyEntangled.of_singleQubitClifford g i B).symm

/-- The coarse-grained Pauli Frame Graph $[\mathrm{PFG}_N]$ on `EEF N`: two distinct EEFs
$c_1 \ne c_2$ are adjacent if and only if they contain representatives $B_1 \in c_1$ and
$B_2 \in c_2$ connected by a controlled-NOT gate $\mathrm{CX}_{ij}$ ($i \ne j$). -/
def coarsePFG (N : ℕ) : SimpleGraph (EEF N) where
  Adj c₁ c₂ :=
    c₁ ≠ c₂ ∧
      ∃ (B₁ B₂ : PauliFrame N) (i j : Fin N) (hij : i ≠ j),
        toEEF B₁ = c₁ ∧ toEEF B₂ = c₂ ∧ B₂ = cxGate i j hij B₁
  symm :=
    ⟨fun c₁ c₂ ↦ by
      rintro ⟨hne, B₁, B₂, i, j, hij, rfl, rfl, rfl⟩
      exact ⟨hne.symm, cxGate i j hij B₁, B₁, i, j, hij, rfl, rfl,
        (cxGate_cxGate i j hij B₁).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma coarsePFG_adj_iff {N : ℕ} {c₁ c₂ : EEF N} :
    (coarsePFG N).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧
        ∃ (B₁ B₂ : PauliFrame N) (i j : Fin N) (hij : i ≠ j),
          toEEF B₁ = c₁ ∧ toEEF B₂ = c₂ ∧ B₂ = cxGate i j hij B₁ :=
  Iff.rfl

/-- Constructor for adjacency in `coarsePFG N` from a `cxGate` transition between two frames in
distinct EEFs. -/
theorem coarsePFG_adj_of_cxGate {N : ℕ} {B B' : PauliFrame N} (i j : Fin N) (hij : i ≠ j)
    (hB : EquallyEntangled B B') (hne : toEEF B ≠ toEEF (cxGate i j hij B')) :
    (coarsePFG N).Adj (toEEF B) (toEEF (cxGate i j hij B')) :=
  ⟨hne, B', cxGate i j hij B', i, j, hij, toEEF_eq_iff.mpr hB.symm, rfl, rfl⟩

end Papers.arxiv_2103_08602
