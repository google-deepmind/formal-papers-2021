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

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2103_08602.RelativeSupport

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Minimum Walk and Graph Distance in the Coarse-Grained Pauli Frame Graph

This module formalizes Proposition 1, item 4 and the Traveling Shopper Problem (TShP)
instantiation on $[\mathrm{PFG}_N]$ from Section 4 of `arXiv:2103.08602v2`:
1. Characterization of unit relative support $\mathrm{Supp}(p, B) = 1$ via membership of $p$ in a
   frame equally entangled with $B$, and EEF Pauli membership `eefContainsPauli`;
2. The boundary behavior of Proposition 1, item 4 at the identity Pauli element $p = 0$;
3. The single-$\mathrm{CX}$ Lipschitz bound $|\mathrm{Supp}(p, \mathrm{CX}_{ij}(B)) -
   \mathrm{Supp}(p, B)| \le 1$ and the walk/metric lower bound $\mathrm{Supp}(p, B) - 1$;
4. Constructive support reduction for $\mathrm{Supp}(p, B) \ge 2$, exact achievability of
   $\mathrm{Supp}(p, B) - 1$ for every $p \ne 0$, and equivalence with `sInf` and
   `SimpleGraph.dist` on `coarsePFG N`;
5. Instantiation of `TravelingShopperInstance` on `EEF N` (`coarsePfgShopperInstance`) and
   two-qubit multi-store / shopper-tour verification.

## Main declarations

- `Papers.«arxiv-2103.08602».exists_equallyEntangled_mem_iff_relSupport_eq_one`,
  `Papers.«arxiv-2103.08602».eefContainsPauli`,
  `Papers.«arxiv-2103.08602».eefContainsPauli_iff_eefRelSupport_eq_one`
- `Papers.«arxiv-2103.08602».not_eefContainsPauli_zero`,
  `Papers.«arxiv-2103.08602».not_exists_walk_coarsePFG_zero_two`
- `Papers.«arxiv-2103.08602».relSupport_le_relSupport_cxGate_add_one`,
  `Papers.«arxiv-2103.08602».relSupport_sub_one_le_walk_length`,
  `Papers.«arxiv-2103.08602».relSupport_sub_one_le_dist_coarsePFG`
- `Papers.«arxiv-2103.08602».exists_equallyEntangled_relSupport_cxGate_eq_sub_one`,
  `Papers.«arxiv-2103.08602».exists_walk_coarsePFG_length_eq_relSupport_sub_one`,
  `Papers.«arxiv-2103.08602».relSupport_sub_one_isMinWalkLength_coarsePFG`,
  `Papers.«arxiv-2103.08602».coarsePFGWalkLengths`,
  `Papers.«arxiv-2103.08602».sInf_coarsePFGWalkLengths`,
  `Papers.«arxiv-2103.08602».exists_eefContainsPauli_reachable_dist_eq_relSupport_sub_one`
- `Papers.«arxiv-2103.08602».coarsePfgShopperInstance`,
  `Papers.«arxiv-2103.08602».multiStore_coarsePfgShopperInstance_two`,
  `Papers.«arxiv-2103.08602».isValidShopperTour_coarsePfgShopperInstance_two`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 4, lines 354–373: `eefContainsPauli`, `coarsePfgShopperInstance`,
    `multiStore_coarsePfgShopperInstance_two`, `isValidShopperTour_coarsePfgShopperInstance_two`
  - Section 4, Proposition 1 (`\label{prop1}`), item 4 (lines 374–384):
    `relSupport_le_relSupport_cxGate_add_one`, `relSupport_sub_one_le_walk_length`,
    `exists_walk_coarsePFG_length_eq_relSupport_sub_one`,
    `relSupport_sub_one_isMinWalkLength_coarsePFG`, `sInf_coarsePFGWalkLengths`,
    `relSupport_sub_one_le_dist_coarsePFG`,
    `exists_eefContainsPauli_reachable_dist_eq_relSupport_sub_one`

## Source notes

- Proposition 1 (`\label{prop1}`, lines 375 and 380 of `circsynth_paper.tex`) quantifies over all
  $p \in \mathcal{P}_N$, including $p = I$ ($0 \in \mathcal{P}_N$) covered explicitly in item 1.
  At $p = 0$, no Pauli frame contains $0$ (`not_eefContainsPauli_zero`,
  `not_exists_walk_coarsePFG_zero_two`), and $(\mathrm{Supp}(0, B_0) : \mathbb{Z}) - 1 = -1$
  (`relSupport_zero_originFrame_two_sub_one`). Adding $p \ne 0$ gives the exact minimum-distance
  characterization; see `Papers/arxiv-2103.08602/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

/-! ### 1. Unit Relative Support Characterization and EEF Pauli Membership -/

/-- The relative support finset of the $i$-th stabilizer $s_i$ in frame $B$ is `{i}`. -/
@[simp, grind =]
theorem relSupportFinset_s {N : ℕ} (B : PauliFrame N) (i : Fin N) :
    relSupportFinset (B.s i) B = {i} := by
  ext k; simp

/-- The relative support of the $i$-th stabilizer $s_i$ in frame $B$ is $1$. -/
@[simp, grind =]
theorem relSupport_s {N : ℕ} (B : PauliFrame N) (i : Fin N) :
    relSupport (B.s i) B = 1 := by
  rw [relSupport_def, relSupportFinset_s, Finset.card_singleton]

/-- The relative support finset of the $i$-th destabilizer $\tilde{s}_i$ in frame $B$ is `{i}`. -/
@[simp, grind =]
theorem relSupportFinset_sTilde {N : ℕ} (B : PauliFrame N) (i : Fin N) :
    relSupportFinset (B.sTilde i) B = {i} := by
  ext k; simp

/-- The relative support of the $i$-th destabilizer $\tilde{s}_i$ in frame $B$ is $1$. -/
@[simp, grind =]
theorem relSupport_sTilde {N : ℕ} (B : PauliFrame N) (i : Fin N) :
    relSupport (B.sTilde i) B = 1 := by
  rw [relSupport_def, relSupportFinset_sTilde, Finset.card_singleton]

/-- Any Pauli operator $p \in B$ belonging to a frame $B$ has unit relative support
$\mathrm{Supp}(p, B) = 1$. -/
theorem relSupport_eq_one_of_mem {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} (h : B.Mem p) :
    relSupport p B = 1 := by
  rcases (PauliFrame.mem_iff p B).mp h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact relSupport_s B i
  · exact relSupport_sTilde B i

/-- If `relSupportFinset p B` is contained in `{i}`, the symplectic frame expansion of $p$ in $B$
collapses to the single qubit site $i$. -/
theorem pauli_eq_of_relSupportFinset_subset_singleton {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} {i : Fin N} (h : relSupportFinset p B ⊆ {i}) :
    p = symplecticForm (B.s i) p • B.sTilde i + symplecticForm (B.sTilde i) p • B.s i := by
  conv_lhs => rw [pauli_eq_sum_frame_expansion B p]
  apply Finset.sum_eq_single i
  · intro k _ hki
    have hk : k ∉ relSupportFinset p B := fun hmem ↦ hki (Finset.mem_singleton.mp (h hmem))
    rcases notMem_relSupportFinset_iff.mp hk with ⟨hs, hT⟩
    simp [hs, hT]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- If `relSupport p B = 1`, there exist a qubit `i` and a frame `B'` equally entangled with `B`
such that `B'.s i = p`. -/
theorem exists_equallyEntangled_s_eq_of_relSupport_eq_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} (h : relSupport p B = 1) :
    ∃ (B' : PauliFrame N) (i : Fin N), EquallyEntangled B B' ∧ B'.s i = p := by
  rw [relSupport_def] at h
  rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
  have hloc : localSupport p B i ≠ (0, 0) :=
    mem_relSupportFinset_iff_localSupport_ne_zero.mp (by simp [hi])
  rcases exists_singleQubitClifford_localSupport_eq_zero_one p B i hloc with ⟨g, hg⟩
  refine ⟨g.act i B, i, EquallyEntangled.of_singleQubitClifford g i B, ?_⟩
  have hsub : relSupportFinset p (g.act i B) ⊆ {i} := by
    rw [relSupportFinset_singleQubitClifford, hi]
  have hexp := pauli_eq_of_relSupportFinset_subset_singleton hsub
  have hs0 : symplecticForm ((g.act i B).s i) p = 0 := by
    simpa only [localSupport_fst] using congrArg Prod.fst hg
  have hT1 : symplecticForm ((g.act i B).sTilde i) p = 1 := by
    simpa only [localSupport_snd] using congrArg Prod.snd hg
  rw [hs0, hT1, zero_smul, one_smul, zero_add] at hexp
  exact hexp.symm

/-- A Pauli vector $p$ has unit relative support $\mathrm{Supp}(p, B) = 1$ if and only if some
frame $B' \in [B]$ equally entangled with $B$ contains $p$. -/
theorem exists_equallyEntangled_mem_iff_relSupport_eq_one {N : ℕ} (p : PauliSpace N)
    (B : PauliFrame N) :
    (∃ B' : PauliFrame N, EquallyEntangled B B' ∧ B'.Mem p) ↔ relSupport p B = 1 := by
  constructor
  · rintro ⟨B', hBB', hmem⟩
    rw [relSupport_eq_of_equallyEntangled p hBB', relSupport_eq_one_of_mem hmem]
  · intro h
    rcases exists_equallyEntangled_s_eq_of_relSupport_eq_one h with ⟨B', i, hBB', hs⟩
    exact ⟨B', hBB', (PauliFrame.mem_iff p B').mpr (Or.inl ⟨i, hs⟩)⟩

/-- Predicate expressing that an EEF equivalence class $c \in \mathrm{EEF}\,N$ contains a Pauli
frame $B \in c$ of which $p \in \mathcal{P}_N$ is a member ($p \in B$). -/
def eefContainsPauli {N : ℕ} (p : PauliSpace N) (c : EEF N) : Prop :=
  ∃ B : PauliFrame N, toEEF B = c ∧ B.Mem p

/-- Definitional expansion of `eefContainsPauli`. -/
lemma eefContainsPauli_def {N : ℕ} (p : PauliSpace N) (c : EEF N) :
    eefContainsPauli p c ↔ ∃ B : PauliFrame N, toEEF B = c ∧ B.Mem p :=
  Iff.rfl

/-- If $p$ belongs to a Pauli frame $B$, then `toEEF B` contains $p$. -/
theorem eefContainsPauli_of_mem {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} (h : B.Mem p) :
    eefContainsPauli p (toEEF B) :=
  ⟨B, rfl, h⟩

/-- An EEF `toEEF B` contains `p` if and only if there exists `B'` equally entangled with `B` such
that `B'.Mem p`. -/
lemma eefContainsPauli_toEEF_iff {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    eefContainsPauli p (toEEF B) ↔ ∃ B' : PauliFrame N, EquallyEntangled B B' ∧ B'.Mem p := by
  rw [eefContainsPauli_def]
  exact ⟨fun ⟨B', hB', hmem⟩ ↦ ⟨B', (toEEF_eq_iff.mp hB').symm, hmem⟩,
    fun ⟨B', hB', hmem⟩ ↦ ⟨B', toEEF_eq_iff.mpr hB'.symm, hmem⟩⟩

/-- An EEF class $c \in \mathrm{EEF}\,N$ contains a frame having $p$ as a member if and only if
$\mathrm{Supp}(p, c) = 1$. -/
theorem eefContainsPauli_iff_eefRelSupport_eq_one {N : ℕ} (p : PauliSpace N) (c : EEF N) :
    eefContainsPauli p c ↔ eefRelSupport p c = 1 := by
  rcases Quotient.exists_rep c with ⟨B, rfl⟩
  change eefContainsPauli p (toEEF B) ↔ eefRelSupport p (toEEF B) = 1
  rw [eefContainsPauli_toEEF_iff, eefRelSupport_toEEF,
    exists_equallyEntangled_mem_iff_relSupport_eq_one]

/-- Every non-zero Pauli operator $p \ne 0$ satisfies $1 \le \mathrm{Supp}(p, B)$. -/
theorem one_le_relSupport_of_ne_zero {N : ℕ} {p : PauliSpace N} (hp : p ≠ 0) (B : PauliFrame N) :
    1 ≤ relSupport p B :=
  (relSupport_pos_iff p B).mpr hp

/-- Whenever $p$ belongs to some EEF $c$, $p \ne 0$ and $1 \le \mathrm{Supp}(p, B)$. -/
theorem one_le_relSupport_of_eefContainsPauli {N : ℕ} {p : PauliSpace N} {c : EEF N}
    (hc : eefContainsPauli p c) (B : PauliFrame N) :
    1 ≤ relSupport p B := by
  refine one_le_relSupport_of_ne_zero (fun hp ↦ ?_) B
  rcases hc with ⟨B', _, hmem⟩
  exact not_mem_zero B' (hp ▸ hmem)

/-! ### 2. Proposition 1(4) Domain Boundary at $p = 0$ -/

/-- No EEF equivalence class $c \in \mathrm{EEF}\,N$ contains $0 \in \mathcal{P}_N$. -/
theorem not_eefContainsPauli_zero {N : ℕ} (c : EEF N) :
    ¬ eefContainsPauli (0 : PauliSpace N) c := by
  rintro ⟨B, _, hmem⟩
  exact not_mem_zero B hmem

/-- Concrete two-qubit ($N = 2$) disproof of the unguarded $p = 0$ walk-existence claim:
from `[originFrame 2]`, there is no target EEF $c \in \mathrm{EEF}\,2$ and walk in `coarsePFG 2`
reaching a frame containing $0 \in \mathcal{P}_2$. -/
theorem not_exists_walk_coarsePFG_zero_two :
    ¬ ∃ (c : EEF 2) (_ : (coarsePFG 2).Walk (toEEF (originFrame 2)) c), eefContainsPauli 0 c := by
  rintro ⟨c, _, hc⟩
  exact not_eefContainsPauli_zero c hc

/-- At $p = 0$ and $B_0 = \mathrm{originFrame}\,2$, $(\mathrm{Supp}(0, B_0) : \mathbb{Z}) - 1$
evaluates to $-1$. -/
theorem relSupport_zero_originFrame_two_sub_one :
    (relSupport (0 : PauliSpace 2) (originFrame 2) : ℤ) - 1 = -1 := by
  simp

/-! ### 3. Single-CX Lipschitz Bound and Walk Lower Bound in $[\mathrm{PFG}_N]$ -/

/-- Effect of `cxGate i j hij` on `localSupport` at the control qubit `i`. -/
@[simp, grind =]
lemma localSupport_cxGate_control {N : ℕ} (p : PauliSpace N) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) :
    localSupport p (cxGate i j hij B) i =
      ((localSupport p B i).1, (localSupport p B i).2 + (localSupport p B j).2) := by
  simp [localSupport_def, hij]

/-- Effect of `cxGate i j hij` on `localSupport` at the target qubit `j`. -/
@[simp, grind =]
lemma localSupport_cxGate_target {N : ℕ} (p : PauliSpace N) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) :
    localSupport p (cxGate i j hij B) j =
      ((localSupport p B j).1 + (localSupport p B i).1, (localSupport p B j).2) := by
  simp [localSupport_def, Ne.symm hij]

/-- `cxGate i j hij` leaves `localSupport p B k` unchanged at all qubits $k \notin \{i, j\}$. -/
@[simp, grind =]
lemma localSupport_cxGate_of_ne {N : ℕ} (p : PauliSpace N) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) :
    localSupport p (cxGate i j hij B) k = localSupport p B k := by
  simp [localSupport_def, hki, hkj]

/-- At all qubits $k \notin \{i, j\}$, membership in `relSupportFinset` is unchanged by
`cxGate i j hij`. -/
theorem mem_relSupportFinset_cxGate_of_ne {N : ℕ} (p : PauliSpace N) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) :
    k ∈ relSupportFinset p (cxGate i j hij B) ↔ k ∈ relSupportFinset p B := by
  simp [hki, hkj]

/-- Outside `{i, j}`, `relSupportFinset p (cxGate i j hij B)` coincides with
`relSupportFinset p B`. -/
theorem relSupportFinset_cxGate_sdiff_pair {N : ℕ} (p : PauliSpace N) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) :
    relSupportFinset p (cxGate i j hij B) \ ({i, j} : Finset (Fin N)) =
      relSupportFinset p B \ ({i, j} : Finset (Fin N)) := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact and_congr_left fun hk ↦ mem_relSupportFinset_cxGate_of_ne p i j hij B hk.1 hk.2

/-- If neither `i` nor `j` belongs to `relSupportFinset p B`, then neither `i` nor `j` belongs to
`relSupportFinset p (cxGate i j hij B)`. -/
theorem notMem_relSupportFinset_cxGate_of_notMem {N : ℕ} {p : PauliSpace N} {i j : Fin N}
    (hij : i ≠ j) {B : PauliFrame N} (hi : i ∉ relSupportFinset p B)
    (hj : j ∉ relSupportFinset p B) :
    i ∉ relSupportFinset p (cxGate i j hij B) ∧ j ∉ relSupportFinset p (cxGate i j hij B) := by
  rw [notMem_relSupportFinset_iff_localSupport_eq_zero] at hi hj ⊢
  rw [notMem_relSupportFinset_iff_localSupport_eq_zero]
  simp [hi, hj]

/-- If $i \in \mathrm{relSupportFinset}(p, B)$ or $j \in \mathrm{relSupportFinset}(p, B)$, then at
least one of $i, j$ remains in `relSupportFinset p (cxGate i j hij B)`. -/
theorem mem_relSupportFinset_cxGate_or_of_mem_or {N : ℕ} {p : PauliSpace N} {i j : Fin N}
    (hij : i ≠ j) {B : PauliFrame N}
    (h : i ∈ relSupportFinset p B ∨ j ∈ relSupportFinset p B) :
    i ∈ relSupportFinset p (cxGate i j hij B) ∨ j ∈ relSupportFinset p (cxGate i j hij B) := by
  by_contra hnot
  rw [not_or] at hnot
  have hback := notMem_relSupportFinset_cxGate_of_notMem hij hnot.1 hnot.2
  rw [cxGate_cxGate] at hback
  exact h.elim hback.1 hback.2

/-- A single controlled-NOT gate decreases `relSupport p B` by at most $1$:
$\mathrm{Supp}(p, B) \le \mathrm{Supp}(p, \mathrm{CX}_{ij}(B)) + 1$. -/
theorem relSupport_le_relSupport_cxGate_add_one {N : ℕ} (p : PauliSpace N) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) :
    relSupport p B ≤ relSupport p (cxGate i j hij B) + 1 := by
  rw [relSupport_def, relSupport_def]
  let S := relSupportFinset p B
  let S' := relSupportFinset p (cxGate i j hij B)
  change S.card ≤ S'.card + 1
  have hsdiff : S' \ ({i, j} : Finset (Fin N)) = S \ ({i, j} : Finset (Fin N)) :=
    relSupportFinset_cxGate_sdiff_pair p i j hij B
  by_cases hmem : i ∈ S ∨ j ∈ S
  · have hmem' : i ∈ S' ∨ j ∈ S' := mem_relSupportFinset_cxGate_or_of_mem_or hij hmem
    have hupper : S.card ≤ (S \ ({i, j} : Finset (Fin N))).card + 2 := by
      have hsub : S ⊆ insert i (insert j (S \ ({i, j} : Finset (Fin N)))) := fun k hk ↦ by
        by_cases hki : k = i
        · subst hki; simp
        · by_cases hkj : k = j
          · subst hkj; simp
          · simp [hk, hki, hkj]
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    have hlower : (S' \ ({i, j} : Finset (Fin N))).card + 1 ≤ S'.card := by
      rcases hmem' with hi' | hj'
      · rw [← Finset.card_insert_of_notMem (a := i) (by simp)]
        exact Finset.card_le_card (Finset.insert_subset hi' Finset.sdiff_subset)
      · rw [← Finset.card_insert_of_notMem (a := j) (by simp)]
        exact Finset.card_le_card (Finset.insert_subset hj' Finset.sdiff_subset)
    rw [hsdiff] at hlower
    omega
  · rw [not_or] at hmem
    have hnot' := notMem_relSupportFinset_cxGate_of_notMem hij hmem.1 hmem.2
    have hS : S \ ({i, j} : Finset (Fin N)) = S :=
      Finset.sdiff_eq_self_iff_disjoint.mpr (by simp [hmem.1, hmem.2])
    have hS' : S' \ ({i, j} : Finset (Fin N)) = S' :=
      Finset.sdiff_eq_self_iff_disjoint.mpr (by dsimp only [S']; simp [hnot'.1, hnot'.2])
    rw [hS, hS'] at hsdiff
    rw [← hsdiff]
    exact Nat.le_succ S'.card

/-- A single controlled-NOT gate increases `relSupport p B` by at most $1$:
$\mathrm{Supp}(p, \mathrm{CX}_{ij}(B)) \le \mathrm{Supp}(p, B) + 1$. -/
theorem relSupport_cxGate_le_relSupport_add_one {N : ℕ} (p : PauliSpace N) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) :
    relSupport p (cxGate i j hij B) ≤ relSupport p B + 1 := by
  simpa using relSupport_le_relSupport_cxGate_add_one p i j hij (cxGate i j hij B)

/-- Along any edge of `coarsePFG N`, `eefRelSupport p` decreases by at most $1$. -/
theorem eefRelSupport_le_add_one_of_adj {N : ℕ} (p : PauliSpace N) {c₁ c₂ : EEF N}
    (h : (coarsePFG N).Adj c₁ c₂) :
    eefRelSupport p c₁ ≤ eefRelSupport p c₂ + 1 := by
  rcases (coarsePFG_adj_iff.mp h).2 with ⟨B₁, B₂, i, j, hij, rfl, rfl, rfl⟩
  simpa only [eefRelSupport_toEEF] using relSupport_le_relSupport_cxGate_add_one p i j hij B₁

/-- Symmetric Lipschitz bound along an edge of `coarsePFG N`. -/
theorem eefRelSupport_right_le_add_one_of_adj {N : ℕ} (p : PauliSpace N) {c₁ c₂ : EEF N}
    (h : (coarsePFG N).Adj c₁ c₂) :
    eefRelSupport p c₂ ≤ eefRelSupport p c₁ + 1 :=
  eefRelSupport_le_add_one_of_adj p h.symm

/-- Along any walk `w : (coarsePFG N).Walk c₁ c₂`,
$\mathrm{Supp}(p, c_1) \le \mathrm{Supp}(p, c_2) + w.\mathrm{length}$. -/
theorem eefRelSupport_le_add_walk_length {N : ℕ} (p : PauliSpace N) {c₁ c₂ : EEF N}
    (w : (coarsePFG N).Walk c₁ c₂) :
    eefRelSupport p c₁ ≤ eefRelSupport p c₂ + w.length := by
  induction w with
  | nil => simp
  | cons hadj w ih =>
    have hstep := eefRelSupport_le_add_one_of_adj p hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Subtraction-free walk bound: for any walk `w : (coarsePFG N).Walk (toEEF B) c` reaching an EEF
`c` that contains `p`, $\mathrm{Supp}(p, B) \le w.\mathrm{length} + 1$. -/
theorem relSupport_le_walk_length_add_one {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {c : EEF N} (hc : eefContainsPauli p c) (w : (coarsePFG N).Walk (toEEF B) c) :
    relSupport p B ≤ w.length + 1 := by
  have h1 : eefRelSupport p c = 1 := (eefContainsPauli_iff_eefRelSupport_eq_one p c).mp hc
  have hle := eefRelSupport_le_add_walk_length p w
  rw [eefRelSupport_toEEF, h1] at hle
  omega

/-- Along any walk `w : (coarsePFG N).Walk c₁ c₂` reaching an EEF `c₂` that contains `p`, the walk
length is at least $\mathrm{Supp}(p, c_1) - 1$. -/
theorem eefRelSupport_sub_one_le_walk_length {N : ℕ} {p : PauliSpace N} {c₁ c₂ : EEF N}
    (hc₂ : eefContainsPauli p c₂) (w : (coarsePFG N).Walk c₁ c₂) :
    eefRelSupport p c₁ - 1 ≤ w.length := by
  have h1 : eefRelSupport p c₂ = 1 := (eefContainsPauli_iff_eefRelSupport_eq_one p c₂).mp hc₂
  have hle := eefRelSupport_le_add_walk_length p w
  omega

/-- Every walk in $[\mathrm{PFG}_N]$ from $[B]$ to an EEF $c$ containing $p$ has length at least
$\mathrm{Supp}(p, B) - 1$. -/
theorem relSupport_sub_one_le_walk_length {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {c : EEF N} (hc : eefContainsPauli p c) (w : (coarsePFG N).Walk (toEEF B) c) :
    relSupport p B - 1 ≤ w.length := by
  simpa only [eefRelSupport_toEEF] using eefRelSupport_sub_one_le_walk_length hc w

/-! ### 4. Constructive Support Reduction and Exact Minimum Distance (Proposition 1, Item 4) -/

/-- If both qubits $i \ne j$ have local support $(0, 1)$ in frame $B'$, applying `cxGate i j hij`
eliminates qubit $i$ from `relSupportFinset` while keeping all other support qubits unchanged. -/
theorem relSupportFinset_cxGate_eq_erase_of_localSupport_eq_zero_one {N : ℕ} {p : PauliSpace N}
    {B' : PauliFrame N} {i j : Fin N} (hij : i ≠ j)
    (hi : localSupport p B' i = (0, 1)) (hj : localSupport p B' j = (0, 1)) :
    relSupportFinset p (cxGate i j hij B') = (relSupportFinset p B').erase i := by
  ext k
  rw [Finset.mem_erase, mem_relSupportFinset_iff_localSupport_ne_zero,
    mem_relSupportFinset_iff_localSupport_ne_zero]
  by_cases hki : k = i
  · subst hki
    have hzero : localSupport p (cxGate k j hij B') k = (0, 0) := by
      rw [localSupport_cxGate_control, hi, hj]; rfl
    simp [hzero]
  · by_cases hkj : k = j
    · subst hkj
      have htarget : localSupport p (cxGate i k hij B') k = (0, 1) := by
        rw [localSupport_cxGate_target, hi, hj]; rfl
      simp [Ne.symm hij, htarget, hj]
    · simp [hki, hkj]

/-- Whenever $\mathrm{Supp}(p, B) \ge 2$, there exist distinct qubits $i \ne j$ in
`relSupportFinset p B` and a frame $B' \in [B]$ equally entangled with $B$ such that
$\mathrm{Supp}(p, \mathrm{CX}_{ij}(B')) = \mathrm{Supp}(p, B) - 1$. -/
theorem exists_equallyEntangled_relSupport_cxGate_eq_sub_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} (h : 2 ≤ relSupport p B) :
    ∃ (B' : PauliFrame N) (i j : Fin N) (hij : i ≠ j),
      i ∈ relSupportFinset p B ∧ j ∈ relSupportFinset p B ∧
        EquallyEntangled B B' ∧ relSupport p (cxGate i j hij B') = relSupport p B - 1 := by
  have h1lt : 1 < (relSupportFinset p B).card := by rw [← relSupport_def]; omega
  rcases Finset.one_lt_card_iff.mp h1lt with ⟨i, j, hi, hj, hij⟩
  have hloc_i : localSupport p B i ≠ (0, 0) :=
    mem_relSupportFinset_iff_localSupport_ne_zero.mp hi
  have hloc_j : localSupport p B j ≠ (0, 0) :=
    mem_relSupportFinset_iff_localSupport_ne_zero.mp hj
  rcases exists_singleQubitClifford_localSupport_eq_zero_one p B i hloc_i with ⟨g₁, hg₁⟩
  let B₁ := g₁.act i B
  have hloc_j₁ : localSupport p B₁ j ≠ (0, 0) := by
    rwa [localSupport_singleQubitClifford_of_ne g₁ p B hij.symm]
  rcases exists_singleQubitClifford_localSupport_eq_zero_one p B₁ j hloc_j₁ with ⟨g₂, hg₂⟩
  let B' := g₂.act j B₁
  have hi' : localSupport p B' i = (0, 1) := by
    dsimp only [B']; rw [localSupport_singleQubitClifford_of_ne g₂ p B₁ hij, hg₁]
  have hEE : EquallyEntangled B B' :=
    (EquallyEntangled.of_singleQubitClifford g₁ i B).trans
      (EquallyEntangled.of_singleQubitClifford g₂ j B₁)
  have hfin : relSupportFinset p B' = relSupportFinset p B := by
    dsimp only [B', B₁]
    rw [relSupportFinset_singleQubitClifford, relSupportFinset_singleQubitClifford]
  refine ⟨B', i, j, hij, hi, hj, hEE, ?_⟩
  rw [relSupport_def,
    relSupportFinset_cxGate_eq_erase_of_localSupport_eq_zero_one hij hi' hg₂, hfin,
    Finset.card_erase_of_mem hi, ← relSupport_def]

/-- Whenever $\mathrm{Supp}(p, B) \ge 2$, there exists a frame $B'' \in \mathcal{B}_N$ whose EEF
$[B'']$ is adjacent to $[B]$ in `coarsePFG N` with
$\mathrm{Supp}(p, B'') = \mathrm{Supp}(p, B) - 1$. -/
theorem exists_adj_coarsePFG_relSupport_eq_sub_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} (h : 2 ≤ relSupport p B) :
    ∃ B'' : PauliFrame N,
      (coarsePFG N).Adj (toEEF B) (toEEF B'') ∧ relSupport p B'' = relSupport p B - 1 := by
  rcases exists_equallyEntangled_relSupport_cxGate_eq_sub_one h with
    ⟨B', i, j, hij, _, _, hEE, hcard⟩
  refine ⟨cxGate i j hij B', coarsePFG_adj_of_cxGate i j hij hEE fun heq ↦ ?_, hcard⟩
  have hsupp : relSupport p B = relSupport p (cxGate i j hij B') := by
    simpa only [eefRelSupport_toEEF] using congrArg (eefRelSupport p) heq
  omega

private lemma exists_walk_coarsePFG_aux {N : ℕ} (p : PauliSpace N) :
    ∀ (k : ℕ) (B : PauliFrame N),
      relSupport p B = k + 1 →
        ∃ (c : EEF N) (w : (coarsePFG N).Walk (toEEF B) c),
          eefContainsPauli p c ∧ w.length = k
  | 0, B, hB =>
    ⟨toEEF B, .nil,
      by rw [eefContainsPauli_iff_eefRelSupport_eq_one, eefRelSupport_toEEF, hB], rfl⟩
  | k + 1, B, hB => by
    rcases exists_adj_coarsePFG_relSupport_eq_sub_one (p := p) (B := B) (by omega) with
      ⟨B'', hadj, hcard⟩
    rcases exists_walk_coarsePFG_aux p k B'' (by omega) with ⟨c, w, hc, hw⟩
    exact ⟨c, .cons hadj w, hc, by simp [hw]⟩

/-- For every $p \ne 0$ and $B \in \mathcal{B}_N$, there exist an EEF $c$ containing $p$ and a
walk in $[\mathrm{PFG}_N]$ from $[B]$ to $c$ of exact length $\mathrm{Supp}(p, B) - 1$. -/
theorem exists_walk_coarsePFG_length_eq_relSupport_sub_one {N : ℕ} {p : PauliSpace N}
    (hp : p ≠ 0) (B : PauliFrame N) :
    ∃ (c : EEF N) (w : (coarsePFG N).Walk (toEEF B) c),
      eefContainsPauli p c ∧ w.length = relSupport p B - 1 := by
  have hpos : 0 < relSupport p B := (relSupport_pos_iff p B).mpr hp
  exact exists_walk_coarsePFG_aux p (relSupport p B - 1) B (by omega)

/-- Walk minimum-distance theorem in $[\mathrm{PFG}_N]$: for every $p \ne 0$ and
$B \in \mathcal{B}_N$, $1 \le \mathrm{Supp}(p, B)$, every walk from $[B]$ to an EEF containing $p$
has length at least $\mathrm{Supp}(p, B) - 1$, and an explicit walk achieves length
$\mathrm{Supp}(p, B) - 1$. -/
theorem relSupport_sub_one_isMinWalkLength_coarsePFG {N : ℕ} {p : PauliSpace N}
    (hp : p ≠ 0) (B : PauliFrame N) :
    1 ≤ relSupport p B ∧
      (∀ (c : EEF N) (w : (coarsePFG N).Walk (toEEF B) c),
        eefContainsPauli p c → relSupport p B - 1 ≤ w.length) ∧
      (∃ (c : EEF N) (w : (coarsePFG N).Walk (toEEF B) c),
        eefContainsPauli p c ∧ w.length = relSupport p B - 1) :=
  ⟨one_le_relSupport_of_ne_zero hp B,
    fun _ w hc ↦ relSupport_sub_one_le_walk_length hc w,
    exists_walk_coarsePFG_length_eq_relSupport_sub_one hp B⟩

/-- Set of lengths of walks in `coarsePFG N` from `toEEF B` to an EEF containing `p`. -/
def coarsePFGWalkLengths {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) : Set ℕ :=
  { n : ℕ | ∃ (c : EEF N) (w : (coarsePFG N).Walk (toEEF B) c),
    eefContainsPauli p c ∧ w.length = n }

@[simp, grind =]
lemma mem_coarsePFGWalkLengths_iff {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {n : ℕ} :
    n ∈ coarsePFGWalkLengths p B ↔
      ∃ (c : EEF N) (w : (coarsePFG N).Walk (toEEF B) c),
        eefContainsPauli p c ∧ w.length = n :=
  Iff.rfl

/-- For every non-zero Pauli operator $p \ne 0$, `coarsePFGWalkLengths p B` is non-empty. -/
theorem coarsePFGWalkLengths_nonempty {N : ℕ} {p : PauliSpace N} (hp : p ≠ 0)
    (B : PauliFrame N) :
    (coarsePFGWalkLengths p B).Nonempty := by
  rcases exists_walk_coarsePFG_length_eq_relSupport_sub_one hp B with ⟨c, w, hc, hw⟩
  exact ⟨relSupport p B - 1, c, w, hc, hw⟩

/-- Infimum walk-length formula in $[\mathrm{PFG}_N]$: for every $p \ne 0$ and
$B \in \mathcal{B}_N$, `sInf (coarsePFGWalkLengths p B) = relSupport p B - 1`. -/
theorem sInf_coarsePFGWalkLengths {N : ℕ} {p : PauliSpace N} (hp : p ≠ 0) (B : PauliFrame N) :
    sInf (coarsePFGWalkLengths p B) = relSupport p B - 1 := by
  rcases exists_walk_coarsePFG_length_eq_relSupport_sub_one hp B with ⟨c₀, w₀, hc₀, hw₀⟩
  have hmem : relSupport p B - 1 ∈ coarsePFGWalkLengths p B := ⟨c₀, w₀, hc₀, hw₀⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  rcases Nat.sInf_mem ⟨_, hmem⟩ with ⟨c, w, hc, hw⟩
  rw [← hw]
  exact relSupport_sub_one_le_walk_length hc w

/-- Lower bound on `(coarsePFG N).dist (toEEF B) c` for every reachable EEF $c$ containing $p$. -/
theorem relSupport_sub_one_le_dist_coarsePFG {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {c : EEF N} (hc : eefContainsPauli p c) (hr : (coarsePFG N).Reachable (toEEF B) c) :
    relSupport p B - 1 ≤ (coarsePFG N).dist (toEEF B) c := by
  rcases hr.exists_walk_length_eq_dist with ⟨w, hw⟩
  rw [← hw]
  exact relSupport_sub_one_le_walk_length hc w

/-- Subtraction-free `SimpleGraph.dist` lower bound on `coarsePFG N`. -/
theorem relSupport_le_dist_coarsePFG_add_one {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {c : EEF N} (hc : eefContainsPauli p c) (hr : (coarsePFG N).Reachable (toEEF B) c) :
    relSupport p B ≤ (coarsePFG N).dist (toEEF B) c + 1 := by
  rcases hr.exists_walk_length_eq_dist with ⟨w, hw⟩
  rw [← hw]
  exact relSupport_le_walk_length_add_one hc w

/-- Reachable metric minimum-distance realization in $[\mathrm{PFG}_N]$: for every $p \ne 0$ and
$B \in \mathcal{B}_N$, there exists a reachable EEF $c \in \mathrm{EEF}\,N$ containing $p$ at
exact graph distance `(coarsePFG N).dist (toEEF B) c = relSupport p B - 1`. -/
theorem exists_eefContainsPauli_reachable_dist_eq_relSupport_sub_one {N : ℕ}
    {p : PauliSpace N} (hp : p ≠ 0) (B : PauliFrame N) :
    ∃ c : EEF N,
      eefContainsPauli p c ∧ (coarsePFG N).Reachable (toEEF B) c ∧
        (coarsePFG N).dist (toEEF B) c = relSupport p B - 1 := by
  rcases exists_walk_coarsePFG_length_eq_relSupport_sub_one hp B with ⟨c, w, hc, hw⟩
  refine ⟨c, hc, w.reachable,
    le_antisymm ?_ (relSupport_sub_one_le_dist_coarsePFG hc w.reachable)⟩
  exact hw ▸ SimpleGraph.dist_le w

/-- Bridge equating the `SimpleGraph.dist` infimum over reachable EEFs containing $p$ with
`sInf (coarsePFGWalkLengths p B)` and `relSupport p B - 1`. -/
theorem sInf_dist_coarsePFG_eq_sInf_coarsePFGWalkLengths {N : ℕ} {p : PauliSpace N}
    (hp : p ≠ 0) (B : PauliFrame N) :
    sInf { d : ℕ | ∃ c : EEF N, eefContainsPauli p c ∧
      (coarsePFG N).Reachable (toEEF B) c ∧ (coarsePFG N).dist (toEEF B) c = d } =
      sInf (coarsePFGWalkLengths p B) := by
  rcases exists_eefContainsPauli_reachable_dist_eq_relSupport_sub_one hp B with
    ⟨c₀, hc₀, hr₀, hd₀⟩
  have hmem : relSupport p B - 1 ∈ { d : ℕ | ∃ c : EEF N, eefContainsPauli p c ∧
      (coarsePFG N).Reachable (toEEF B) c ∧ (coarsePFG N).dist (toEEF B) c = d } :=
    ⟨c₀, hc₀, hr₀, hd₀⟩
  rw [sInf_coarsePFGWalkLengths hp B]
  refine le_antisymm (Nat.sInf_le hmem) ?_
  rcases Nat.sInf_mem ⟨_, hmem⟩ with ⟨c, hc, hr, hd⟩
  rw [← hd]
  exact relSupport_sub_one_le_dist_coarsePFG hc hr

/-! ### 5. Traveling Shopper Problem Instantiation on `coarsePFG N` and Two-Qubit Verification -/

/-- The Traveling Shopper Problem (TShP) instance on `coarsePFG N` for a list `terms` of Pauli
operators: stores are EEFs `EEF N`, `home` is `toEEF (originFrame N)`, store `c` sells item `p`
when `eefContainsPauli p.1 c`, and travel distance is `(coarsePFG N).dist`. -/
noncomputable def coarsePfgShopperInstance {N : ℕ} (terms : List (PauliSpace N)) :
    TravelingShopperInstance (EEF N) { p : PauliSpace N // p ∈ terms } where
  home := toEEF (originFrame N)
  sells c p := decide (eefRelSupport p.1 c = 1)
  dist c₁ c₂ := (coarsePFG N).dist c₁ c₂

@[simp, grind =]
lemma coarsePfgShopperInstance_home {N : ℕ} (terms : List (PauliSpace N)) :
    (coarsePfgShopperInstance terms).home = toEEF (originFrame N) := rfl

@[simp, grind =]
lemma coarsePfgShopperInstance_sells {N : ℕ} (terms : List (PauliSpace N)) (c : EEF N)
    (p : { p : PauliSpace N // p ∈ terms }) :
    (coarsePfgShopperInstance terms).sells c p = true ↔ eefContainsPauli p.1 c := by
  simp [coarsePfgShopperInstance, eefContainsPauli_iff_eefRelSupport_eq_one]

@[simp, grind =]
lemma coarsePfgShopperInstance_dist {N : ℕ} (terms : List (PauliSpace N)) (c₁ c₂ : EEF N) :
    (coarsePfgShopperInstance terms).dist c₁ c₂ = (coarsePFG N).dist c₁ c₂ := rfl

/-- From any current frame `B`, the shortest reachable store distance in
`coarsePfgShopperInstance terms` to buy a non-zero item `x` is exactly `relSupport x.1 B - 1`. -/
theorem exists_sells_coarsePfgShopperInstance_dist_eq_relSupport_sub_one {N : ℕ}
    {terms : List (PauliSpace N)} (x : { p : PauliSpace N // p ∈ terms }) (hx : x.1 ≠ 0)
    (B : PauliFrame N) :
    ∃ c : EEF N,
      (coarsePfgShopperInstance terms).sells c x = true ∧
        (coarsePFG N).Reachable (toEEF B) c ∧
        (coarsePfgShopperInstance terms).dist (toEEF B) c = relSupport x.1 B - 1 ∧
        ∀ c' : EEF N, (coarsePfgShopperInstance terms).sells c' x = true →
          (coarsePFG N).Reachable (toEEF B) c' →
          relSupport x.1 B - 1 ≤ (coarsePfgShopperInstance terms).dist (toEEF B) c' := by
  rcases exists_eefContainsPauli_reachable_dist_eq_relSupport_sub_one hx B with ⟨c, hc, hr, hd⟩
  exact ⟨c, (coarsePfgShopperInstance_sells terms c x).mpr hc, hr, hd,
    fun c' hc' hr' ↦ relSupport_sub_one_le_dist_coarsePFG
      ((coarsePfgShopperInstance_sells terms c' x).mp hc') hr'⟩

private lemma relSupport_pauliZ_one_cxGate_two :
    relSupport (pauliZ 1) (cxGate 0 1 (by decide) (originFrame 2)) = 2 := by
  have hfin : relSupportFinset (pauliZ 1) (cxGate 0 1 (by decide) (originFrame 2)) =
      Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true, mem_relSupportFinset_iff_localSupport_ne_zero]
    fin_cases k
    · dsimp
      rw [localSupport_cxGate_control (pauliZ 1) 0 1 (by decide) (originFrame 2)]
      decide
    · dsimp
      rw [localSupport_cxGate_target (pauliZ 1) 0 1 (by decide) (originFrame 2)]
      decide
  rw [relSupport_def, hfin, Finset.card_univ, Fintype.card_fin]

private lemma relSupport_pauliZ_zero_add_one_originFrame_two :
    relSupport (pauliZ (N := 2) 0 + pauliZ 1) (originFrame 2) = 2 := by
  have hfin : relSupportFinset (pauliZ (N := 2) 0 + pauliZ 1) (originFrame 2) = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true, mem_relSupportFinset_iff_localSupport_ne_zero,
      localSupport_originFrame]
    fin_cases k <;> decide
  rw [relSupport_def, hfin, Finset.card_univ, Fintype.card_fin]

/-- In `EEF 2`, `toEEF (originFrame 2)` and `toEEF (cxGate 0 1 (by decide) (originFrame 2))` are
distinct EEFs, witnessed by `relSupport (pauliZ 1)` jumping from `1` to `2`. -/
theorem toEEF_originFrame_two_ne_cxGate :
    toEEF (originFrame 2) ≠ toEEF (cxGate 0 1 (by decide) (originFrame 2)) := by
  intro heq
  have h1 : relSupport (pauliZ 1) (originFrame 2) = 1 := relSupport_s (originFrame 2) 1
  have h2 := relSupport_pauliZ_one_cxGate_two
  have heq' : relSupport (pauliZ 1) (originFrame 2) =
      relSupport (pauliZ 1) (cxGate 0 1 (by decide) (originFrame 2)) := by
    simpa only [eefRelSupport_toEEF] using congrArg (eefRelSupport (pauliZ 1)) heq
  omega

/-- Concrete two-qubit ($N = 2$) multi-store verification for `coarsePfgShopperInstance`: the two
distinct EEFs `toEEF (originFrame 2)` and `toEEF (cxGate 0 1 (by decide) (originFrame 2))` both
sell `pauliZ 0`, confirming that items in TShP on `EEF 2` are not sold by a unique store. -/
theorem multiStore_coarsePfgShopperInstance_two :
    let c₀ : EEF 2 := toEEF (originFrame 2)
    let c₁ : EEF 2 := toEEF (cxGate 0 1 (by decide) (originFrame 2))
    c₀ ≠ c₁ ∧ eefContainsPauli (pauliZ 0) c₀ ∧ eefContainsPauli (pauliZ 0) c₁ := by
  refine ⟨toEEF_originFrame_two_ne_cxGate, ?_, ?_⟩
  · exact eefContainsPauli_of_mem ((PauliFrame.mem_iff _ _).mpr (Or.inl ⟨0, rfl⟩))
  · refine eefContainsPauli_of_mem ((PauliFrame.mem_iff _ _).mpr (Or.inl ⟨0, ?_⟩))
    simp

/-- Concrete two-qubit ($N = 2$) valid shopper tour on `coarsePfgShopperInstance`: for
`[pauliZ 0, pauliZ 1, pauliZ 0 + pauliZ 1]`, `home = toEEF (originFrame 2)` does not sell
`pauliZ 0 + pauliZ 1`, the adjacent store `c₁ = toEEF (cxGate 0 1 _ (originFrame 2))` does not
sell `pauliZ 1`, both sell `pauliZ 0`, and `[home, c₁, home]` is a valid shopper tour of cost
`2`. -/
theorem isValidShopperTour_coarsePfgShopperInstance_two :
    let terms : List (PauliSpace 2) := [pauliZ 0, pauliZ 1, pauliZ 0 + pauliZ 1]
    let I := coarsePfgShopperInstance terms
    let c₀ : EEF 2 := toEEF (originFrame 2)
    let c₁ : EEF 2 := toEEF (cxGate 0 1 (by decide) (originFrame 2))
    I.sells c₀ ⟨pauliZ 0 + pauliZ 1, by simp [terms]⟩ = false ∧
      I.sells c₁ ⟨pauliZ 1, by simp [terms]⟩ = false ∧
      IsValidShopperTour I [c₀, c₁, c₀] ∧
      shopperTourCost I [c₀, c₁, c₀] = 2 := by
  intro terms I c₀ c₁
  have hadj : (coarsePFG 2).Adj c₀ c₁ :=
    coarsePFG_adj_of_cxGate 0 1 (by decide) (EquallyEntangled.refl _)
      toEEF_originFrame_two_ne_cxGate
  have hd01 : (coarsePFG 2).dist c₀ c₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hd10 : (coarsePFG 2).dist c₁ c₀ = 1 := by rw [SimpleGraph.dist_comm, hd01]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    rw [coarsePfgShopperInstance_sells, eefContainsPauli_iff_eefRelSupport_eq_one,
      eefRelSupport_toEEF, relSupport_pauliZ_zero_add_one_originFrame_two] at h
    exact absurd h (by decide)
  · rw [Bool.eq_false_iff]
    intro h
    rw [coarsePfgShopperInstance_sells, eefContainsPauli_iff_eefRelSupport_eq_one,
      eefRelSupport_toEEF, relSupport_pauliZ_one_cxGate_two] at h
    exact absurd h (by decide)
  · refine ⟨rfl, rfl, ?_⟩
    rintro ⟨p, hp⟩
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨c₀, by simp, (coarsePfgShopperInstance_sells terms c₀ _).mpr
        (eefContainsPauli_of_mem ((PauliFrame.mem_iff _ _).mpr (Or.inl ⟨0, rfl⟩)))⟩
    · exact ⟨c₀, by simp, (coarsePfgShopperInstance_sells terms c₀ _).mpr
        (eefContainsPauli_of_mem ((PauliFrame.mem_iff _ _).mpr (Or.inl ⟨1, rfl⟩)))⟩
    · refine ⟨c₁, by simp, (coarsePfgShopperInstance_sells terms c₁ _).mpr
        (eefContainsPauli_of_mem ((PauliFrame.mem_iff _ _).mpr (Or.inl ⟨1, ?_⟩)))⟩
      simp [add_comm]
  · simp [shopperTourCost_def, I, hd01, hd10]

end Papers.arxiv_2103_08602
