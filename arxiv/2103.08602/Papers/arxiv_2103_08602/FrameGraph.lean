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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2103_08602.CoarseDistance

import Mathlib.Tactic.FinCases

/-!
# The Pauli Frame Graph $\mathrm{PFG}_N$, Connectedness, and Symplectic Group Generation

This module formalizes the $N$-qubit Pauli Frame Graph $\mathrm{PFG}_N$, the walk-to-gate-list
correspondence, path-independence of the induced symplectic automorphism between fixed endpoints,
and constructive reachability between arbitrary Pauli frames—proving that the elementary Clifford
generators $\{\mathrm{CX}_{ij}, \mathrm{H}_i, \mathrm{P}_i\}$ generate the full symplectic group
$\mathrm{Sp}(2N, \mathbb{F}_2)$, that both $\mathrm{PFG}_N$ and $[\mathrm{PFG}_N]$ are connected
for all $N \in \mathbb{N}$, and that Proposition 1, item 4 holds unconditionally with respect to
`SimpleGraph.dist` on `coarsePFG N` for every $p \ne 0$.

## Main declarations

- `Papers.«arxiv-2103.08602».PfgGate`, `Papers.«arxiv-2103.08602».applyGateList`,
  `Papers.«arxiv-2103.08602».pauliFrameGraph`, `Papers.«arxiv-2103.08602».walkOfGateList`,
  `Papers.«arxiv-2103.08602».exists_gateList_of_walk`,
  `Papers.«arxiv-2103.08602».gateListSymplecticAut`,
  `Papers.«arxiv-2103.08602».gateListSymplecticAut_path_independent`
- `Papers.«arxiv-2103.08602».exists_gateList_applyGateList_eq_originFrame`,
  `Papers.«arxiv-2103.08602».exists_gateList_applyGateList_eq`,
  `Papers.«arxiv-2103.08602».connected_pauliFrameGraph`,
  `Papers.«arxiv-2103.08602».closure_pfgGenerators_eq_top`,
  `Papers.«arxiv-2103.08602».connected_coarsePFG`,
  `Papers.«arxiv-2103.08602».dist_coarsePFG_isMin_relSupport_sub_one`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.2, line 262: `closure_pfgGenerators_eq_top`
  - Section 3.3, line 308: `PfgGate`, `applyGateList`, `pauliFrameGraph`, `walkOfGateList`,
    `exists_gateList_of_walk`, `gateListSymplecticAut`, `gateListSymplecticAut_path_independent`,
    `exists_gateList_applyGateList_eq`, `connected_pauliFrameGraph`
  - Section 4, Proposition 1 (`\label{prop1}`), item 4: `connected_coarsePFG`,
    `dist_coarsePFG_isMin_relSupport_sub_one`
-/

public section

namespace Papers.arxiv_2103_08602

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

/-! ### 1. The Pauli Frame Graph $\mathrm{PFG}_N$ and Symplectic Path-Independence -/

/-- Elementary Clifford generators of $\mathrm{PFG}_N$: $\mathrm{CX}_{ij}$, $\mathrm{H}_i$, and
$\mathrm{P}_i$. -/
inductive PfgGate (N : ℕ) : Type
  /-- Controlled-NOT gate $\mathrm{CX}_{ij}$ on control qubit $i$ and target qubit $j \ne i$. -/
  | cx (i j : Fin N) (hij : i ≠ j) : PfgGate N
  /-- Single-qubit Hadamard gate $\mathrm{H}_i$ on qubit $i$. -/
  | h (i : Fin N) : PfgGate N
  /-- Single-qubit phase gate $\mathrm{P}_i$ on qubit $i$. -/
  | p (i : Fin N) : PfgGate N
  deriving DecidableEq

/-- Backward action of an elementary Clifford generator `g : PfgGate N` on `B : PauliFrame N`. -/
@[expose] def PfgGate.apply {N : ℕ} (g : PfgGate N) (B : PauliFrame N) : PauliFrame N :=
  match g with
  | .cx i j hij => cxGate i j hij B
  | .h i => hGate i B
  | .p i => pGate i B

@[simp, grind =] lemma PfgGate.apply_cx {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    (PfgGate.cx i j hij).apply B = cxGate i j hij B := by rfl
@[simp, grind =] lemma PfgGate.apply_h {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (PfgGate.h i).apply B = hGate i B := by rfl
@[simp, grind =] lemma PfgGate.apply_p {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (PfgGate.p i).apply B = pGate i B := by rfl

/-- Every elementary generator of $\mathrm{PFG}_N$ is an involution on `PauliFrame N`. -/
@[simp] theorem PfgGate.apply_apply {N : ℕ} (g : PfgGate N) (B : PauliFrame N) :
    g.apply (g.apply B) = B := by
  cases g with
  | cx i j hij => exact cxGate_cxGate i j hij B
  | h i => exact hGate_hGate i B
  | p i => exact pGate_pGate i B

/-- No elementary generator of $\mathrm{PFG}_N$ fixes any Pauli frame. -/
theorem PfgGate.apply_ne_self {N : ℕ} (g : PfgGate N) (B : PauliFrame N) : g.apply B ≠ B := by
  cases g with
  | cx i j hij => exact cxGate_ne_self i j hij B
  | h i => exact hGate_ne_self i B
  | p i => exact pGate_ne_self i B

/-- Forward symplectic automorphism in `SymplecticAut N` associated with `g : PfgGate N`. -/
noncomputable def PfgGate.toSymplecticAut {N : ℕ} (g : PfgGate N) : SymplecticAut N :=
  match g with
  | .cx i j hij => cxAut i j hij
  | .h i => hAut i
  | .p i => pAut i

@[simp, grind =] lemma PfgGate.toSymplecticAut_cx {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (PfgGate.cx i j hij).toSymplecticAut = cxAut i j hij := by rfl
@[simp, grind =] lemma PfgGate.toSymplecticAut_h {N : ℕ} (i : Fin N) :
    (PfgGate.h i).toSymplecticAut = hAut i := by rfl
@[simp, grind =] lemma PfgGate.toSymplecticAut_p {N : ℕ} (i : Fin N) :
    (PfgGate.p i).toSymplecticAut = pAut i := by rfl

@[simp] lemma PfgGate.toSymplecticAut_inv {N : ℕ} (g : PfgGate N) :
    g.toSymplecticAut⁻¹ = g.toSymplecticAut := by
  cases g with
  | cx i j hij =>
    have hmul : cxAut i j hij * cxAut i j hij = 1 := by
      apply (frameEquivSymplecticAut N).symm.injective
      change (cxAut i j hij * cxAut i j hij) • originFrame N =
        (1 : SymplecticAut N) • originFrame N
      have hcx : cxAut i j hij • originFrame N = cxGate i j hij (originFrame N) :=
        symplecticAutBetweenFrames_smul (originFrame N) (cxGate i j hij (originFrame N))
      have hconj := cxGate_eq_conj_cxAut i j hij (cxGate i j hij (originFrame N))
      have hγ : frameEquivSymplecticAut N (cxGate i j hij (originFrame N)) = cxAut i j hij := by
        rw [← hcx, frameEquivSymplecticAut_smul_originFrame_eq]
      rw [cxGate_cxGate, hγ, ← hcx, ← mul_smul] at hconj
      have hcancel : cxAut i j hij * cxAut i j hij * (cxAut i j hij)⁻¹ * cxAut i j hij =
          cxAut i j hij * cxAut i j hij := by
        simp [mul_assoc]
      rw [hcancel] at hconj; rw [one_smul, ← hconj]
    exact inv_eq_of_mul_eq_one_right hmul
  | h i => exact hAut_inv i
  | p i => exact pAut_inv i

/-- Forward-backward conjugation identity for any `g : PfgGate N`. -/
theorem PfgGate.apply_eq_conj {N : ℕ} (g : PfgGate N) (B : PauliFrame N) :
    g.apply B =
      (frameEquivSymplecticAut N B * g.toSymplecticAut *
        (frameEquivSymplecticAut N B)⁻¹) • B := by
  cases g with
  | cx i j hij => exact cxGate_eq_conj_cxAut i j hij B
  | h i => exact hGate_eq_conj_hAut i B
  | p i => exact pGate_eq_conj_pAut i B

/-- `g.apply` agrees with `backwardAct g.toSymplecticAut`. -/
theorem PfgGate.apply_eq_backwardAct {N : ℕ} (g : PfgGate N) (B : PauliFrame N) :
    g.apply B = backwardAct g.toSymplecticAut B := by
  rw [backwardAct_eq_conj, g.toSymplecticAut_inv, ← g.apply_eq_conj]

/-- Sequential backward action of `gates : List (PfgGate N)` starting from `B : PauliFrame N`. -/
@[expose] def applyGateList {N : ℕ} (gates : List (PfgGate N)) (B : PauliFrame N) :
    PauliFrame N :=
  gates.foldl (fun B' g ↦ g.apply B') B

@[simp, grind =] lemma applyGateList_nil {N : ℕ} (B : PauliFrame N) :
    applyGateList [] B = B := by rfl
@[simp, grind =] lemma applyGateList_cons {N : ℕ} (g : PfgGate N) (gs : List (PfgGate N))
    (B : PauliFrame N) : applyGateList (g :: gs) B = applyGateList gs (g.apply B) := by rfl
@[simp] lemma applyGateList_append {N : ℕ} (gs₁ gs₂ : List (PfgGate N)) (B : PauliFrame N) :
    applyGateList (gs₁ ++ gs₂) B = applyGateList gs₂ (applyGateList gs₁ B) := by
  simp [applyGateList]

/-- Reversing a gate list inverts its backward action on `PauliFrame N`. -/
@[simp] theorem applyGateList_reverse_applyGateList {N : ℕ} (gates : List (PfgGate N))
    (B : PauliFrame N) : applyGateList gates.reverse (applyGateList gates B) = B := by
  induction gates generalizing B with
  | nil => rfl
  | cons g gs ih => simp [ih (g.apply B)]

/-- The $N$-qubit Pauli Frame Graph $\mathrm{PFG}_N = (\mathcal{B}_N, \mathcal{E}_N)$. -/
def pauliFrameGraph (N : ℕ) : SimpleGraph (PauliFrame N) where
  Adj B₁ B₂ := ∃ g : PfgGate N, g.apply B₁ = B₂
  symm := ⟨fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg, g.apply_apply]⟩⟩
  loopless := ⟨fun B ⟨g, hg⟩ ↦ g.apply_ne_self B hg⟩

lemma pauliFrameGraph_adj_iff {N : ℕ} {B₁ B₂ : PauliFrame N} :
    (pauliFrameGraph N).Adj B₁ B₂ ↔ ∃ g : PfgGate N, g.apply B₁ = B₂ := by rfl

lemma pauliFrameGraph_adj_apply {N : ℕ} (g : PfgGate N) (B : PauliFrame N) :
    (pauliFrameGraph N).Adj B (g.apply B) := ⟨g, rfl⟩

/-- Canonical walk in `pauliFrameGraph N` from `B` to `applyGateList gates B`. -/
@[expose] def walkOfGateList {N : ℕ} :
    (gates : List (PfgGate N)) → (B : PauliFrame N) →
      (pauliFrameGraph N).Walk B (applyGateList gates B)
  | [], _ => .nil
  | g :: gs, B => .cons (pauliFrameGraph_adj_apply g B) (walkOfGateList gs (g.apply B))

/-- The walk `walkOfGateList gates B` has length equal to `gates.length`. -/
@[simp] theorem length_walkOfGateList {N : ℕ} (gates : List (PfgGate N)) (B : PauliFrame N) :
    (walkOfGateList gates B).length = gates.length := by
  induction gates generalizing B with
  | nil => rfl
  | cons g gs ih => exact congrArg (· + 1) (ih (g.apply B))

/-- Every walk in `pauliFrameGraph N` is realized by a gate list of the exact same length. -/
theorem exists_gateList_of_walk {N : ℕ} {B₁ B₂ : PauliFrame N}
    (w : (pauliFrameGraph N).Walk B₁ B₂) :
    ∃ gates : List (PfgGate N), applyGateList gates B₁ = B₂ ∧ gates.length = w.length := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons hadj _ ih =>
    rcases hadj with ⟨g, rfl⟩; rcases ih with ⟨gs, hgs, hlen⟩
    exact ⟨g :: gs, hgs, congrArg (· + 1) hlen⟩

/-- Overall symplectic automorphism accumulated along `gates` starting at `B`. -/
noncomputable def gateListSymplecticAut {N : ℕ} :
    PauliFrame N → List (PfgGate N) → SymplecticAut N
  | _, [] => 1
  | B, g :: gs =>
    gateListSymplecticAut (g.apply B) gs *
      (frameEquivSymplecticAut N B * g.toSymplecticAut * (frameEquivSymplecticAut N B)⁻¹)

@[simp] theorem gateListSymplecticAut_smul {N : ℕ} (B : PauliFrame N) (gates : List (PfgGate N)) :
    gateListSymplecticAut B gates • B = applyGateList gates B := by
  induction gates generalizing B with
  | nil => simp [gateListSymplecticAut]
  | cons g gs ih =>
    simp only [gateListSymplecticAut, mul_smul, ← g.apply_eq_conj, applyGateList_cons]
    exact ih (g.apply B)

/-- `gateListSymplecticAut` coincides with
`symplecticAutBetweenFrames B (applyGateList gates B)`. -/
theorem gateListSymplecticAut_eq_symplecticAutBetweenFrames {N : ℕ} (B : PauliFrame N)
    (gates : List (PfgGate N)) :
    gateListSymplecticAut B gates = symplecticAutBetweenFrames B (applyGateList gates B) :=
  (existsUnique_symplecticAut_smul_eq B (applyGateList gates B)).unique
    (gateListSymplecticAut_smul B gates) (symplecticAutBetweenFrames_smul B _)

/-- Path-independence of the symplectic action in $\mathrm{PFG}_N$: any two gate lists mapping
$B_1$ to $B_2$ induce the exact same symplectic automorphism on `PauliSpace N`. -/
theorem gateListSymplecticAut_path_independent {N : ℕ} {B₁ B₂ : PauliFrame N}
    {gates₁ gates₂ : List (PfgGate N)} (h₁ : applyGateList gates₁ B₁ = B₂)
    (h₂ : applyGateList gates₂ B₁ = B₂) :
    gateListSymplecticAut B₁ gates₁ = gateListSymplecticAut B₁ gates₂ := by
  rw [gateListSymplecticAut_eq_symplecticAutBetweenFrames, h₁,
    gateListSymplecticAut_eq_symplecticAutBetweenFrames, h₂]

/-! ### 2. Connectedness of $\mathrm{PFG}_N$ and $[\mathrm{PFG}_N]$, and Symplectic Generation -/

private def singleQubitCliffordGates {N : ℕ} (g : SingleQubitClifford) (i : Fin N) :
    List (PfgGate N) :=
  match g with
  | .id => []
  | .h => [.h i]
  | .p => [.p i]
  | .hp => [.p i, .h i]
  | .ph => [.h i, .p i]
  | .k => [.h i, .p i, .h i]

private lemma applyGateList_singleQubitCliffordGates {N : ℕ} (g : SingleQubitClifford) (i : Fin N)
    (B : PauliFrame N) :
    applyGateList (singleQubitCliffordGates g i) B = g.act i B := by
  cases g <;> rfl

private def gateAbove {N : ℕ} (k : ℕ) : PfgGate N → Prop
  | .cx i j _ => k ≤ i.1 ∧ k ≤ j.1
  | .h i => k ≤ i.1
  | .p i => k ≤ i.1

private lemma applyGateList_preserves_below {N : ℕ} {k : ℕ} {gates : List (PfgGate N)}
    (hgates : ∀ g ∈ gates, gateAbove k g) (B : PauliFrame N) {m : Fin N} (hm : m.1 < k) :
    (applyGateList gates B).s m = B.s m ∧ (applyGateList gates B).sTilde m = B.sTilde m := by
  induction gates generalizing B with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    have hg := hgates g List.mem_cons_self
    have hstep : (g.apply B).s m = B.s m ∧ (g.apply B).sTilde m = B.sTilde m := by
      cases g with
      | cx i j hij =>
        simp only [gateAbove] at hg
        have hmi : m ≠ i := fun h ↦ by subst h; omega
        have hmj : m ≠ j := fun h ↦ by subst h; omega
        simp [hmi, hmj]
      | h i =>
        simp only [gateAbove] at hg
        have hmi : m ≠ i := fun h ↦ by subst h; omega
        simp [hmi]
      | p i =>
        simp only [gateAbove] at hg
        have hmi : m ≠ i := fun h ↦ by subst h; omega
        simp [hmi]
    have hrest := ih (fun g' hg' ↦ hgates g' (List.mem_cons_of_mem g hg')) (g.apply B)
    exact ⟨hrest.1.trans hstep.1, hrest.2.trans hstep.2⟩

private lemma gateAbove_singleQubitCliffordGates {N : ℕ} {k : ℕ} (g : SingleQubitClifford)
    {i : Fin N} (hi : k ≤ i.1) :
    ∀ x ∈ singleQubitCliffordGates g i, gateAbove k x := by
  cases g <;> simp [singleQubitCliffordGates, gateAbove, hi]

private lemma le_of_mem_relSupportFinset_of_fixed_below {N : ℕ} {B : PauliFrame N} {k : Fin N}
    (hB : ∀ m : Fin N, m.1 < k.1 → B.s m = pauliZ m ∧ B.sTilde m = pauliX m)
    {p : PauliSpace N} (hp : ∀ m : Fin N, m.1 < k.1 → p.1 m = 0 ∧ p.2 m = 0)
    {i : Fin N} (hi : i ∈ relSupportFinset p B) : k.1 ≤ i.1 := by
  by_contra hlt
  have hi_lt : i.1 < k.1 := Nat.lt_of_not_le hlt
  rcases hB i hi_lt with ⟨hs, hT⟩
  rcases hp i hi_lt with ⟨hp1, hp2⟩
  rcases mem_relSupportFinset_iff.mp hi with h1 | h2
  · exact h1 (by rw [hs, symplecticForm_pauliZ_left, hp2])
  · exact h2 (by rw [hT, symplecticForm_pauliX_left, hp1])

private lemma pauliZ_zero_below {N : ℕ} (k : Fin N) :
    ∀ m : Fin N, m.1 < k.1 → (pauliZ k).1 m = 0 ∧ (pauliZ k).2 m = 0 := by
  intro m hm
  have hmk : m ≠ k := fun h ↦ by subst h; omega
  simp [hmk]

private lemma pauliX_zero_below {N : ℕ} (k : Fin N) :
    ∀ m : Fin N, m.1 < k.1 → (pauliX k).1 m = 0 ∧ (pauliX k).2 m = 0 := by
  intro m hm
  have hmk : m ≠ k := fun h ↦ by subst h; omega
  simp [hmk]

private lemma reduce_pauliZ_support_above {N : ℕ} (k : Fin N) :
    ∀ (d : ℕ) (B : PauliFrame N),
      (∀ m : Fin N, m.1 < k.1 → B.s m = pauliZ m ∧ B.sTilde m = pauliX m) →
      relSupport (pauliZ k) B = d + 1 →
      ∃ gates : List (PfgGate N),
        (∀ g ∈ gates, gateAbove k.1 g) ∧
        relSupport (pauliZ k) (applyGateList gates B) = 1
  | 0, _, _, h1 => ⟨[], by simp, h1⟩
  | d + 1, B, hB, hd => by
    have hcard : 1 < (relSupportFinset (pauliZ k) B).card := by rw [← relSupport_def]; omega
    rcases Finset.one_lt_card_iff.mp hcard with ⟨i, j, hi, hj, hij⟩
    have hik : k.1 ≤ i.1 := le_of_mem_relSupportFinset_of_fixed_below hB (pauliZ_zero_below k) hi
    have hjk : k.1 ≤ j.1 := le_of_mem_relSupportFinset_of_fixed_below hB (pauliZ_zero_below k) hj
    rcases exists_singleQubitClifford_localSupport_eq_zero_one (pauliZ k) B i
      (mem_relSupportFinset_iff_localSupport_ne_zero.mp hi) with ⟨g₁, hg₁⟩
    let B₁ := g₁.act i B
    have hj₁ : localSupport (pauliZ k) B₁ j ≠ (0, 0) := by
      rw [localSupport_singleQubitClifford_of_ne g₁ (pauliZ k) B hij.symm]
      exact mem_relSupportFinset_iff_localSupport_ne_zero.mp hj
    rcases exists_singleQubitClifford_localSupport_eq_zero_one (pauliZ k) B₁ j hj₁ with ⟨g₂, hg₂⟩
    let step := singleQubitCliffordGates g₁ i ++ singleQubitCliffordGates g₂ j ++ [.cx i j hij]
    have hstep_above : ∀ g ∈ step, gateAbove k.1 g := by
      intro g hg
      simp only [step, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | rfl
      · exact gateAbove_singleQubitCliffordGates g₁ hik g hg
      · exact gateAbove_singleQubitCliffordGates g₂ hjk g hg
      · exact ⟨hik, hjk⟩
    have hstep_B : applyGateList step B = cxGate i j hij (g₂.act j B₁) := by
      simp [step, B₁, applyGateList_singleQubitCliffordGates]
    have hi' : localSupport (pauliZ k) (g₂.act j B₁) i = (0, 1) := by
      rw [localSupport_singleQubitClifford_of_ne g₂ (pauliZ k) B₁ hij, hg₁]
    have hsupp' : relSupport (pauliZ k) (applyGateList step B) = d + 1 := by
      rw [hstep_B, relSupport_def,
        relSupportFinset_cxGate_eq_erase_of_localSupport_eq_zero_one hij hi' hg₂,
        relSupportFinset_singleQubitClifford, relSupportFinset_singleQubitClifford,
        Finset.card_erase_of_mem hi, ← relSupport_def, hd]
      rfl
    have hB' : ∀ m : Fin N, m.1 < k.1 →
        (applyGateList step B).s m = pauliZ m ∧ (applyGateList step B).sTilde m = pauliX m := by
      intro m hm
      rcases applyGateList_preserves_below hstep_above B hm with ⟨hs, hT⟩
      exact ⟨hs.trans (hB m hm).1, hT.trans (hB m hm).2⟩
    rcases reduce_pauliZ_support_above k d (applyGateList step B) hB' hsupp' with
      ⟨rest, hrest_above, hrest_supp⟩
    refine ⟨step ++ rest, fun g hg ↦ ?_, by simpa using hrest_supp⟩
    rcases List.mem_append.mp hg with h1 | h2
    · exact hstep_above g h1
    · exact hrest_above g h2

private lemma align_s_pauliZ_at {N : ℕ} (k : Fin N) (B : PauliFrame N)
    (hB : ∀ m : Fin N, m.1 < k.1 → B.s m = pauliZ m ∧ B.sTilde m = pauliX m) :
    ∃ gates : List (PfgGate N),
      (∀ g ∈ gates, gateAbove k.1 g) ∧ (applyGateList gates B).s k = pauliZ k := by
  have hpos : 0 < relSupport (pauliZ k) B := (relSupport_pos_iff (pauliZ k) B).mpr (by
    intro h0
    have := congrFun (congrArg Prod.fst h0) k
    simp at this)
  rcases reduce_pauliZ_support_above k (relSupport (pauliZ k) B - 1) B hB (by omega) with
    ⟨g₀, hg₀_above, hg₀_supp⟩
  let B₁ := applyGateList g₀ B
  have hB₁ : ∀ m : Fin N, m.1 < k.1 → B₁.s m = pauliZ m ∧ B₁.sTilde m = pauliX m := by
    intro m hm
    rcases applyGateList_preserves_below hg₀_above B hm with ⟨hs, hT⟩
    exact ⟨hs.trans (hB m hm).1, hT.trans (hB m hm).2⟩
  rcases Finset.card_eq_one.mp (relSupport_def (pauliZ k) B₁ ▸ hg₀_supp) with ⟨i, hi⟩
  have hi_mem : i ∈ relSupportFinset (pauliZ k) B₁ := by simp [hi]
  have hik : k.1 ≤ i.1 := le_of_mem_relSupportFinset_of_fixed_below hB₁ (pauliZ_zero_below k) hi_mem
  rcases exists_singleQubitClifford_localSupport_eq_zero_one (pauliZ k) B₁ i
    (mem_relSupportFinset_iff_localSupport_ne_zero.mp hi_mem) with ⟨g, hg⟩
  have hsi : (g.act i B₁).s i = pauliZ k := by
    have hsub : relSupportFinset (pauliZ k) (g.act i B₁) ⊆ {i} := by
      rw [relSupportFinset_singleQubitClifford, hi]
    have hexp := pauli_eq_of_relSupportFinset_subset_singleton hsub
    have hs0 : symplecticForm ((g.act i B₁).s i) (pauliZ k) = 0 := by
      simpa only [localSupport_fst] using congrArg Prod.fst hg
    have hT1 : symplecticForm ((g.act i B₁).sTilde i) (pauliZ k) = 1 := by
      simpa only [localSupport_snd] using congrArg Prod.snd hg
    rw [hs0, hT1, zero_smul, one_smul, zero_add] at hexp
    exact hexp.symm
  by_cases hik_eq : i = k
  · subst hik_eq
    refine ⟨g₀ ++ singleQubitCliffordGates g i, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hg₀_above x h1
      · exact gateAbove_singleQubitCliffordGates g hik x h2
    · simp [B₁, applyGateList_singleQubitCliffordGates, hsi]
  · have hki : k ≠ i := Ne.symm hik_eq
    let swapGates : List (PfgGate N) := [.cx k i hki, .cx i k hik_eq, .cx k i hki]
    refine ⟨g₀ ++ singleQubitCliffordGates g i ++ swapGates, fun x hx ↦ ?_, ?_⟩
    · simp only [swapGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (h1 | h2) | (rfl | rfl | rfl)
      · exact hg₀_above x h1
      · exact gateAbove_singleQubitCliffordGates g hik x h2
      · exact ⟨le_rfl, hik⟩
      · exact ⟨hik, le_rfl⟩
      · exact ⟨le_rfl, hik⟩
    · have hswap : applyGateList swapGates (g.act i B₁) = swapGate k i (g.act i B₁) :=
        (swapGate_eq_cxGate_comp k i hki (g.act i B₁)).symm
      simp [B₁, applyGateList_singleQubitCliffordGates, hswap, hsi]

private lemma clear_pauliX_off_support {N : ℕ} (k : Fin N) :
    ∀ (d : ℕ) (B : PauliFrame N),
      (∀ m : Fin N, m.1 < k.1 → B.s m = pauliZ m ∧ B.sTilde m = pauliX m) →
      B.s k = pauliZ k →
      ((relSupportFinset (pauliX k) B).erase k).card = d →
      ∃ gates : List (PfgGate N),
        (∀ g ∈ gates, gateAbove k.1 g) ∧
        (applyGateList gates B).s k = pauliZ k ∧
        (applyGateList gates B).sTilde k = pauliX k
  | 0, B, _, hsk, hcard => by
    have herase : (relSupportFinset (pauliX k) B).erase k = ∅ := Finset.card_eq_zero.mp hcard
    have hsub : relSupportFinset (pauliX k) B ⊆ {k} := fun j hj ↦ by
      by_cases hjk : j = k
      · exact Finset.mem_singleton.mpr hjk
      · exact False.elim (Finset.notMem_empty j (herase ▸ Finset.mem_erase.mpr ⟨hjk, hj⟩))
    have hsk_pair : symplecticForm (B.s k) (pauliX k) = 1 := by simp [hsk]
    rcases zmod_two_eq_zero_or_one (symplecticForm (B.sTilde k) (pauliX k)) with h0 | h1
    · refine ⟨[], by simp, hsk, ?_⟩
      have hexp := pauli_eq_of_relSupportFinset_subset_singleton hsub
      rw [hsk_pair, h0, one_smul, zero_smul, add_zero] at hexp
      exact hexp.symm
    · refine ⟨[.p k], fun g hg ↦ by
        rcases List.mem_singleton.mp hg with rfl; exact le_rfl, by simp [hsk], ?_⟩
      have hsub' : relSupportFinset (pauliX k) (pGate k B) ⊆ {k} := by
        rwa [relSupportFinset_pGate]
      have hexp := pauli_eq_of_relSupportFinset_subset_singleton hsub'
      have hs' : symplecticForm ((pGate k B).s k) (pauliX k) = 1 := by simp [hsk]
      have hT' : symplecticForm ((pGate k B).sTilde k) (pauliX k) = 0 := by
        rw [pGate_sTilde, Function.update_self, symplecticForm_add_left, hsk_pair, h1]; decide
      rw [hs', hT', one_smul, zero_smul, add_zero] at hexp
      simpa using hexp.symm
  | d + 1, B, hB, hsk, hcard => by
    have hne : ((relSupportFinset (pauliX k) B).erase k).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨j, hj_erase⟩
    rcases Finset.mem_erase.mp hj_erase with ⟨hjk, hj_mem⟩
    have hjk_le : k.1 ≤ j.1 :=
      le_of_mem_relSupportFinset_of_fixed_below hB (pauliX_zero_below k) hj_mem
    have hkj : k ≠ j := Ne.symm hjk
    rcases exists_singleQubitClifford_localSupport_eq_one_zero (pauliX k) B j
      (mem_relSupportFinset_iff_localSupport_ne_zero.mp hj_mem) with ⟨g, hg⟩
    let step := singleQubitCliffordGates g j ++ [.cx k j hkj]
    have hstep_above : ∀ x ∈ step, gateAbove k.1 x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact gateAbove_singleQubitCliffordGates g hjk_le x h1
      · rcases List.mem_singleton.mp h2 with rfl; exact ⟨le_rfl, hjk_le⟩
    let B₁ := g.act j B
    have hB₁_sk : B₁.s k = pauliZ k := by
      cases g <;> simp [B₁, hkj, hsk]
    have hstep_B : applyGateList step B = cxGate k j hkj B₁ := by
      simp [step, B₁, applyGateList_singleQubitCliffordGates]
    have hB'_sk : (applyGateList step B).s k = pauliZ k := by
      rw [hstep_B]; simp [hkj, hB₁_sk]
    have hB'_below : ∀ m : Fin N, m.1 < k.1 →
        (applyGateList step B).s m = pauliZ m ∧ (applyGateList step B).sTilde m = pauliX m := by
      intro m hm
      rcases applyGateList_preserves_below hstep_above B hm with ⟨hs, hT⟩
      exact ⟨hs.trans (hB m hm).1, hT.trans (hB m hm).2⟩
    have herase_eq : (relSupportFinset (pauliX k) (applyGateList step B)).erase k =
        ((relSupportFinset (pauliX k) B).erase k).erase j := by
      rw [hstep_B]
      ext m
      simp only [Finset.mem_erase]
      by_cases hmk : m = k
      · simp [hmk]
      · by_cases hmj : m = j
        · subst hmj
          have hj_zero : localSupport (pauliX k) (cxGate k m hkj B₁) m = (0, 0) := by
            rw [localSupport_cxGate_target, hg]
            have h1 : (localSupport (pauliX k) B₁ k).1 = 1 := by
              simp [localSupport_def, hB₁_sk]
            rw [h1]; rfl
          simp [notMem_relSupportFinset_iff_localSupport_eq_zero.mpr hj_zero]
        · rw [mem_relSupportFinset_cxGate_of_ne (pauliX k) k j hkj B₁ hmk hmj,
            relSupportFinset_singleQubitClifford]
          tauto
    have hcard' : ((relSupportFinset (pauliX k) (applyGateList step B)).erase k).card = d := by
      rw [herase_eq, Finset.card_erase_of_mem hj_erase]; omega
    rcases clear_pauliX_off_support k d (applyGateList step B) hB'_below hB'_sk hcard' with
      ⟨rest, hrest_above, hrest_sk, hrest_sT⟩
    refine ⟨step ++ rest, fun x hx ↦ ?_, by simpa using hrest_sk, by simpa using hrest_sT⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact hstep_above x h1
    · exact hrest_above x h2

private lemma exists_gateList_fix_prefix {N : ℕ} :
    ∀ (r : ℕ) (_hr : r ≤ N) (B : PauliFrame N),
      ∃ gates : List (PfgGate N),
        ∀ m : Fin N, m.1 < r →
          (applyGateList gates B).s m = pauliZ m ∧ (applyGateList gates B).sTilde m = pauliX m
  | 0, _, _ => ⟨[], fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)⟩
  | r + 1, hr, B => by
    rcases exists_gateList_fix_prefix r (Nat.le_of_succ_le hr) B with ⟨g₀, hg₀⟩
    let B₀ := applyGateList g₀ B
    let k : Fin N := ⟨r, hr⟩
    rcases align_s_pauliZ_at k B₀ hg₀ with ⟨g₁, hg₁_above, hg₁_sk⟩
    let B₁ := applyGateList g₁ B₀
    have hB₁_below : ∀ m : Fin N, m.1 < k.1 → B₁.s m = pauliZ m ∧ B₁.sTilde m = pauliX m := by
      intro m hm
      rcases applyGateList_preserves_below hg₁_above B₀ hm with ⟨hs, hT⟩
      exact ⟨hs.trans (hg₀ m hm).1, hT.trans (hg₀ m hm).2⟩
    rcases clear_pauliX_off_support k _ B₁ hB₁_below hg₁_sk rfl with
      ⟨g₂, hg₂_above, hg₂_sk, hg₂_sT⟩
    refine ⟨g₀ ++ g₁ ++ g₂, fun m hm ↦ ?_⟩
    have happ : applyGateList (g₀ ++ g₁ ++ g₂) B = applyGateList g₂ B₁ := by
      simp [B₀, B₁]
    rw [happ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
    · rcases applyGateList_preserves_below hg₂_above B₁ hlt with ⟨hs, hT⟩
      exact ⟨hs.trans (hB₁_below m hlt).1, hT.trans (hB₁_below m hlt).2⟩
    · have hmk : m = k := Fin.ext heq
      subst hmk
      exact ⟨hg₂_sk, hg₂_sT⟩

/-- Every Pauli frame $B \in \mathcal{B}_N$ can be mapped to `originFrame N` by a finite sequence
of elementary $\{\mathrm{CX}, \mathrm{H}, \mathrm{P}\}$ gates. -/
theorem exists_gateList_applyGateList_eq_originFrame {N : ℕ} (B : PauliFrame N) :
    ∃ gates : List (PfgGate N), applyGateList gates B = originFrame N := by
  rcases exists_gateList_fix_prefix N le_rfl B with ⟨gates, hgates⟩
  refine ⟨gates, PauliFrame.ext (funext fun m ↦ (hgates m m.2).1)
    (funext fun m ↦ (hgates m m.2).2)⟩

/-- Constructive transitivity of $\mathrm{PFG}_N$: for any $B_1, B_2 \in \mathcal{B}_N$, there
exists a finite gate list `gates : List (PfgGate N)` with `applyGateList gates B₁ = B₂`. -/
theorem exists_gateList_applyGateList_eq {N : ℕ} (B₁ B₂ : PauliFrame N) :
    ∃ gates : List (PfgGate N), applyGateList gates B₁ = B₂ := by
  rcases exists_gateList_applyGateList_eq_originFrame B₁ with ⟨g₁, hg₁⟩
  rcases exists_gateList_applyGateList_eq_originFrame B₂ with ⟨g₂, hg₂⟩
  refine ⟨g₁ ++ g₂.reverse, ?_⟩
  rw [applyGateList_append, hg₁, ← hg₂, applyGateList_reverse_applyGateList]

/-- Every pair of Pauli frames in `pauliFrameGraph N` is connected by a walk. -/
theorem reachable_pauliFrameGraph {N : ℕ} (B₁ B₂ : PauliFrame N) :
    (pauliFrameGraph N).Reachable B₁ B₂ := by
  rcases exists_gateList_applyGateList_eq B₁ B₂ with ⟨gates, hgates⟩
  exact ⟨hgates ▸ walkOfGateList gates B₁⟩

/-- The $N$-qubit Pauli Frame Graph $\mathrm{PFG}_N$ is connected for every $N \in \mathbb{N}$. -/
theorem connected_pauliFrameGraph (N : ℕ) : (pauliFrameGraph N).Connected where
  preconnected B₁ B₂ := reachable_pauliFrameGraph B₁ B₂
  nonempty := ⟨originFrame N⟩

private lemma backwardAct_mem_closure_pfgGenerators {N : ℕ} :
    ∀ (gates : List (PfgGate N)) (B : PauliFrame N),
      ∃ γ ∈ Subgroup.closure (Set.range (PfgGate.toSymplecticAut (N := N))),
        backwardAct γ B = applyGateList gates B
  | [], B => ⟨1, one_mem _, backwardAct_one B⟩
  | g :: gs, B => by
    rcases backwardAct_mem_closure_pfgGenerators gs (g.apply B) with ⟨γ, hγ, hact⟩
    refine ⟨γ * g.toSymplecticAut,
      mul_mem hγ (Subgroup.subset_closure ⟨g, rfl⟩), ?_⟩
    rw [backwardAct_mul, ← g.apply_eq_backwardAct, hact]
    rfl

/-- The elementary Clifford generators $\{\mathrm{CX}_{ij}, \mathrm{H}_i, \mathrm{P}_i\}$ generate
the entire symplectic group $\mathrm{Sp}(2N, \mathbb{F}_2)$ (`SymplecticAut N`). -/
theorem closure_pfgGenerators_eq_top (N : ℕ) :
    Subgroup.closure (Set.range (PfgGate.toSymplecticAut (N := N))) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro γ
  rcases exists_gateList_applyGateList_eq (originFrame N) (γ⁻¹ • originFrame N) with ⟨gates, hg⟩
  rcases backwardAct_mem_closure_pfgGenerators gates (originFrame N) with ⟨δ, hδ, hact⟩
  rw [hg, backwardAct_def] at hact
  have hf0 : frameEquivSymplecticAut N (originFrame N) = 1 :=
    (existsUnique_symplecticAut_smul_eq (originFrame N) (originFrame N)).unique
      (frameEquivSymplecticAut_smul_originFrame _) (one_smul _ _)
  rw [hf0, one_mul] at hact
  have hinv_eq : δ⁻¹ = γ⁻¹ :=
    (existsUnique_symplecticAut_smul_eq (originFrame N) _).unique hact rfl
  have hδ_eq : δ = γ := inv_injective hinv_eq
  exact hδ_eq ▸ hδ

private lemma reachable_coarsePFG_applyGateList {N : ℕ} :
    ∀ (gates : List (PfgGate N)) (B : PauliFrame N),
      (coarsePFG N).Reachable (toEEF B) (toEEF (applyGateList gates B))
  | [], B => SimpleGraph.Reachable.refl (toEEF B)
  | g :: gs, B => by
    have hstep : (coarsePFG N).Reachable (toEEF B) (toEEF (g.apply B)) := by
      cases g with
      | cx i j hij =>
        by_cases heq : toEEF B = toEEF (cxGate i j hij B)
        · exact heq ▸ SimpleGraph.Reachable.refl _
        · exact (coarsePFG_adj_of_cxGate i j hij (EquallyEntangled.refl B) heq).reachable
      | h i => simp
      | p i => simp
    exact hstep.trans (reachable_coarsePFG_applyGateList gs (g.apply B))

/-- Every pair of equally entangled frame classes in `coarsePFG N` is connected by a walk. -/
theorem reachable_coarsePFG {N : ℕ} (c₁ c₂ : EEF N) : (coarsePFG N).Reachable c₁ c₂ := by
  rcases Quotient.exists_rep c₁ with ⟨B₁, rfl⟩
  rcases Quotient.exists_rep c₂ with ⟨B₂, rfl⟩
  rcases exists_gateList_applyGateList_eq B₁ B₂ with ⟨gates, hgates⟩
  change (coarsePFG N).Reachable (toEEF B₁) (toEEF B₂)
  rw [← hgates]
  exact reachable_coarsePFG_applyGateList gates B₁

/-- The coarse-grained Pauli Frame Graph $[\mathrm{PFG}_N]$ is connected for every
$N \in \mathbb{N}$. -/
theorem connected_coarsePFG (N : ℕ) : (coarsePFG N).Connected where
  preconnected c₁ c₂ := reachable_coarsePFG c₁ c₂
  nonempty := ⟨toEEF (originFrame N)⟩

/-- Unconditional metric minimum-distance characterization on `coarsePFG N`: for every nonzero
Pauli operator $p \ne 0$ and frame $B \in \mathcal{B}_N$, every EEF $c$ containing $p$ has graph
distance at least $\mathrm{Supp}(p, B) - 1$ from $[B]$, and an EEF containing $p$ achieves exact
distance $\mathrm{Supp}(p, B) - 1$. -/
theorem dist_coarsePFG_isMin_relSupport_sub_one {N : ℕ} {p : PauliSpace N} (hp : p ≠ 0)
    (B : PauliFrame N) :
    (∀ c : EEF N, eefContainsPauli p c →
      relSupport p B - 1 ≤ (coarsePFG N).dist (toEEF B) c) ∧
    (∃ c : EEF N, eefContainsPauli p c ∧
      (coarsePFG N).dist (toEEF B) c = relSupport p B - 1) := by
  refine ⟨fun c hc ↦ relSupport_sub_one_le_dist_coarsePFG hc (reachable_coarsePFG _ c), ?_⟩
  rcases exists_eefContainsPauli_reachable_dist_eq_relSupport_sub_one hp B with ⟨c, hc, _, hd⟩
  exact ⟨c, hc, hd⟩

end Papers.arxiv_2103_08602
