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

public import Papers.arxiv_2103_08602.CoarseGraph

import Mathlib.Tactic.FinCases

/-!
# Local Symplectic Coordinates, Relative Support, and Proposition 1 (Parts 1–3)

This module formalizes local symplectic coordinates, the relative support $\mathrm{Supp}(p, B)$
(Eq. 23), single-qubit Clifford alignment, and parts (1), (2), and (3) of Proposition 1 from
Section 4 of `arXiv:2103.08602v2`.

## Main declarations

- `Papers.«arxiv-2103.08602».localSupport`, `Papers.«arxiv-2103.08602».relSupportFinset`,
  `Papers.«arxiv-2103.08602».relSupport`, `Papers.«arxiv-2103.08602».relSupport_eq_sum_ite`,
  `Papers.«arxiv-2103.08602».relSupport_originFrame`
- `Papers.«arxiv-2103.08602».exists_singleQubitClifford_localSupport_eq_zero_one`,
  `Papers.«arxiv-2103.08602».exists_singleQubitClifford_localSupport_eq_one_zero`,
  `Papers.«arxiv-2103.08602».exists_singleQubitClifford_localSupport_eq_one_one`
- `Papers.«arxiv-2103.08602».relSupport_nonneg`,
  `Papers.«arxiv-2103.08602».relSupport_eq_zero_iff`,
  `Papers.«arxiv-2103.08602».relSupport_add_le`,
  `Papers.«arxiv-2103.08602».relSupport_eq_of_equallyEntangled`,
  `Papers.«arxiv-2103.08602».relSupport_backwardAct_of_mem_nonEntanglingSubgroup`,
  `Papers.«arxiv-2103.08602».eefRelSupport`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 4, Eq. (23) and lines 366–373: `localSupport`, `relSupportFinset`, `relSupport`,
    `relSupport_eq_sum_ite`, `relSupport_originFrame`
  - Section 4, Proposition 1 (`\label{prop1}`), item 1 (line 377): `relSupport_nonneg`,
    `relSupport_zero`, `relSupport_eq_zero_iff`, `relSupport_pos_iff`, `relSupport_le`
  - Section 4, Proposition 1 (`\label{prop1}`), item 2 (line 378): `relSupportFinset_add_subset`,
    `relSupport_add_le`, `relSupport_le_add_right`, `relSupport_le_add_left`
  - Section 4, Proposition 1 (`\label{prop1}`), item 3 (line 379): `relSupport_hGate`,
    `relSupport_pGate`, `relSupport_kGate`, `relSupport_swapGate`,
    `relSupport_eq_of_equallyEntangled`, `relSupport_backwardAct_of_mem_nonEntanglingSubgroup`,
    `eefRelSupport`
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

/-! ### 1. Local Symplectic Coordinates and Single-Qubit Alignment -/

/-- Local symplectic coordinate pair $(\lambda(s_i, p), \lambda(\tilde{s}_i, p)) \in
\mathbb{F}_2 \times \mathbb{F}_2$ of a Pauli vector $p \in \mathcal{P}_N$ at qubit $i$ relative to
a Pauli frame $B \in \mathcal{B}_N$. -/
def localSupport {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i : Fin N) : ZMod 2 × ZMod 2 :=
  (symplecticForm (B.s i) p, symplecticForm (B.sTilde i) p)

lemma localSupport_def {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i : Fin N) :
    localSupport p B i = (symplecticForm (B.s i) p, symplecticForm (B.sTilde i) p) :=
  rfl

@[simp, grind =]
lemma localSupport_fst {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i : Fin N) :
    (localSupport p B i).1 = symplecticForm (B.s i) p := rfl

@[simp, grind =]
lemma localSupport_snd {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i : Fin N) :
    (localSupport p B i).2 = symplecticForm (B.sTilde i) p := rfl

/-- The finset of qubits $i \in \mathrm{Fin}\,N$ on which $p \in \mathcal{P}_N$ has non-zero
symplectic support relative to $B \in \mathcal{B}_N$:
$\{i \mid \lambda(s_i, p) \ne 0 \vee \lambda(\tilde{s}_i, p) \ne 0\}$. -/
def relSupportFinset {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ symplecticForm (B.s i) p ≠ 0 ∨ symplecticForm (B.sTilde i) p ≠ 0

@[simp, grind =]
lemma mem_relSupportFinset_iff {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {i : Fin N} :
    i ∈ relSupportFinset p B ↔
      symplecticForm (B.s i) p ≠ 0 ∨ symplecticForm (B.sTilde i) p ≠ 0 := by
  simp [relSupportFinset]

/-- The relative support $\mathrm{Supp}(p, B) = \sum_{i=0}^{N-1} (\lambda(s_i, p) \vee
\lambda(\tilde{s}_i, p)) \in \mathbb{N}$ of a Pauli vector $p \in \mathcal{P}_N$ with respect to a
Pauli frame $B \in \mathcal{B}_N$. -/
def relSupport {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) : ℕ :=
  (relSupportFinset p B).card

lemma relSupport_def {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    relSupport p B = (relSupportFinset p B).card :=
  rfl

@[simp, grind =]
lemma localSupport_hGate_self {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i : Fin N) :
    localSupport p (hGate i B) i = ((localSupport p B i).2, (localSupport p B i).1) := by
  simp [localSupport_def]

@[simp, grind =]
lemma localSupport_hGate_of_ne {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) {i k : Fin N}
    (hki : k ≠ i) :
    localSupport p (hGate i B) k = localSupport p B k := by
  simp [localSupport_def, hki]

@[simp, grind =]
lemma localSupport_pGate_self {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i : Fin N) :
    localSupport p (pGate i B) i =
      ((localSupport p B i).1, (localSupport p B i).1 + (localSupport p B i).2) := by
  simp [localSupport_def]

@[simp, grind =]
lemma localSupport_pGate_of_ne {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) {i k : Fin N}
    (hki : k ≠ i) :
    localSupport p (pGate i B) k = localSupport p B k := by
  simp [localSupport_def, hki]

@[simp, grind =]
lemma localSupport_kGate_self {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i : Fin N) :
    localSupport p (kGate i B) i =
      ((localSupport p B i).1 + (localSupport p B i).2, (localSupport p B i).2) := by
  simp [localSupport_def]

@[simp, grind =]
lemma localSupport_kGate_of_ne {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) {i k : Fin N}
    (hki : k ≠ i) :
    localSupport p (kGate i B) k = localSupport p B k := by
  simp [localSupport_def, hki]

@[simp, grind =]
lemma localSupport_singleQubitClifford_of_ne {N : ℕ} (g : SingleQubitClifford) (p : PauliSpace N)
    (B : PauliFrame N) {i k : Fin N} (hki : k ≠ i) :
    localSupport p (g.act i B) k = localSupport p B k := by
  cases g <;> simp [hki]

@[simp, grind =]
lemma localSupport_swapGate {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (i j k : Fin N) :
    localSupport p (swapGate i j B) k = localSupport p B (Equiv.swap i j k) := by
  simp [localSupport_def]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- If `p` has non-zero local support at qubit `i` in frame `B`, there exists a single-qubit
Clifford operation `g : SingleQubitClifford` at qubit `i` aligning `localSupport` to `(0, 1)`. -/
theorem exists_singleQubitClifford_localSupport_eq_zero_one {N : ℕ} (p : PauliSpace N)
    (B : PauliFrame N) (i : Fin N) (hi : localSupport p B i ≠ (0, 0)) :
    ∃ g : SingleQubitClifford, localSupport p (g.act i B) i = (0, 1) := by
  rcases zmod2_eq_zero_or_one (symplecticForm (B.s i) p) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (symplecticForm (B.sTilde i) p) with h2 | h2
  · exact False.elim (hi (Prod.ext h1 h2))
  · exact ⟨.id, Prod.ext h1 h2⟩
  · exact ⟨.h, by simp [h1, h2]⟩
  · refine ⟨.k, ?_⟩
    simp only [SingleQubitClifford.act_k, localSupport_kGate_self, localSupport_fst,
      localSupport_snd, h1, h2]
    rfl

/-- If `p` has non-zero local support at qubit `i` in frame `B`, there exists a single-qubit
Clifford operation `g : SingleQubitClifford` at qubit `i` aligning `localSupport` to `(1, 0)`. -/
theorem exists_singleQubitClifford_localSupport_eq_one_zero {N : ℕ} (p : PauliSpace N)
    (B : PauliFrame N) (i : Fin N) (hi : localSupport p B i ≠ (0, 0)) :
    ∃ g : SingleQubitClifford, localSupport p (g.act i B) i = (1, 0) := by
  rcases zmod2_eq_zero_or_one (symplecticForm (B.s i) p) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (symplecticForm (B.sTilde i) p) with h2 | h2
  · exact False.elim (hi (Prod.ext h1 h2))
  · exact ⟨.h, by simp [h1, h2]⟩
  · exact ⟨.id, Prod.ext h1 h2⟩
  · refine ⟨.p, ?_⟩
    simp only [SingleQubitClifford.act_p, localSupport_pGate_self, localSupport_fst,
      localSupport_snd, h1, h2]
    rfl

/-- If `p` has non-zero local support at qubit `i` in frame `B`, there exists a single-qubit
Clifford operation `g : SingleQubitClifford` at qubit `i` aligning `localSupport` to `(1, 1)`. -/
theorem exists_singleQubitClifford_localSupport_eq_one_one {N : ℕ} (p : PauliSpace N)
    (B : PauliFrame N) (i : Fin N) (hi : localSupport p B i ≠ (0, 0)) :
    ∃ g : SingleQubitClifford, localSupport p (g.act i B) i = (1, 1) := by
  rcases zmod2_eq_zero_or_one (symplecticForm (B.s i) p) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (symplecticForm (B.sTilde i) p) with h2 | h2
  · exact False.elim (hi (Prod.ext h1 h2))
  · exact ⟨.k, by simp [h1, h2]⟩
  · exact ⟨.p, by simp [h1, h2]⟩
  · exact ⟨.id, Prod.ext h1 h2⟩

/-! ### 2. Proposition 1, Parts 1–3: Faithfulness, Subadditivity, and $\cancel{E}_N$-Invariance -/

/-- A qubit `i` lies in `relSupportFinset p B` if and only if `localSupport p B i ≠ (0, 0)`. -/
theorem mem_relSupportFinset_iff_localSupport_ne_zero {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} {i : Fin N} :
    i ∈ relSupportFinset p B ↔ localSupport p B i ≠ (0, 0) := by
  rw [mem_relSupportFinset_iff, localSupport_def]
  by_cases h : symplecticForm (B.s i) p = 0 <;> simp [Prod.ext_iff, h]

lemma notMem_relSupportFinset_iff {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {i : Fin N} :
    i ∉ relSupportFinset p B ↔
      symplecticForm (B.s i) p = 0 ∧ symplecticForm (B.sTilde i) p = 0 := by
  rw [mem_relSupportFinset_iff, not_or, not_ne_iff, not_ne_iff]

lemma notMem_relSupportFinset_iff_localSupport_eq_zero {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} {i : Fin N} :
    i ∉ relSupportFinset p B ↔ localSupport p B i = (0, 0) := by
  rw [mem_relSupportFinset_iff_localSupport_ne_zero, not_ne_iff]

/-- Sum-of-indicators formula for the relative support $\mathrm{Supp}(p, B)$:
$\mathrm{Supp}(p, B) = \sum_{i=0}^{N-1} (\lambda(s_i, p) \vee \lambda(\tilde{s}_i, p))$. -/
theorem relSupport_eq_sum_ite {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    relSupport p B =
      ∑ i : Fin N,
        if (symplecticForm (B.s i) p ≠ 0 ∨ symplecticForm (B.sTilde i) p ≠ 0) then 1 else 0 := by
  rw [relSupport_def, relSupportFinset, Finset.card_filter]

@[simp, grind =]
lemma localSupport_originFrame {N : ℕ} (p : PauliSpace N) (i : Fin N) :
    localSupport p (originFrame N) i = (p.2 i, p.1 i) := by
  simp [localSupport_def]

/-- At the origin frame `originFrame N`, `relSupport p (originFrame N)` equals the standard
single-qubit Pauli weight of `p`. -/
theorem relSupport_originFrame {N : ℕ} (p : PauliSpace N) :
    relSupport p (originFrame N) =
      (Finset.univ.filter fun i : Fin N ↦ (p.1 i, p.2 i) ≠ (0, 0)).card := by
  rw [relSupport_def]
  congr 1
  ext i
  by_cases h : p.1 i = 0 <;> simp [Prod.ext_iff, h]

/-- Non-negativity of relative support: $0 \le \mathrm{Supp}(p, B)$. -/
theorem relSupport_nonneg {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    0 ≤ relSupport p B :=
  Nat.zero_le _

@[simp, grind =]
lemma relSupportFinset_zero {N : ℕ} (B : PauliFrame N) :
    relSupportFinset (0 : PauliSpace N) B = ∅ := by
  ext i
  simp

/-- The relative support of $0 \in \mathcal{P}_N$ vanishes: $\mathrm{Supp}(0, B) = 0$. -/
@[simp, grind =]
theorem relSupport_zero {N : ℕ} (B : PauliFrame N) :
    relSupport (0 : PauliSpace N) B = 0 := by
  simp [relSupport_def]

/-- `relSupportFinset p B` is empty if and only if $p = 0$. -/
theorem relSupportFinset_eq_empty_iff {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    relSupportFinset p B = ∅ ↔ p = 0 := by
  constructor
  · intro h
    rw [pauli_eq_sum_frame_expansion B p]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i ∉ relSupportFinset p B := by simp [h]
    rcases notMem_relSupportFinset_iff.mp hi with ⟨hs, hsTilde⟩
    simp [hs, hsTilde]
  · rintro rfl
    exact relSupportFinset_zero B

/-- Faithfulness of relative support: $\mathrm{Supp}(p, B) = 0$ if and only if $p = 0$. -/
@[simp]
theorem relSupport_eq_zero_iff {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    relSupport p B = 0 ↔ p = 0 := by
  rw [relSupport_def, Finset.card_eq_zero, relSupportFinset_eq_empty_iff]

/-- Strict positivity of relative support: $0 < \mathrm{Supp}(p, B)$ if and only if $p \ne 0$. -/
theorem relSupport_pos_iff {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    0 < relSupport p B ↔ p ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, relSupport_eq_zero_iff]

/-- Upper bound $\mathrm{Supp}(p, B) \le N$ on relative support. -/
theorem relSupport_le {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    relSupport p B ≤ N := by
  simpa [relSupport_def] using Finset.card_le_univ (relSupportFinset p B)

/-- Pointwise inclusion for the relative support finset of a sum. -/
theorem relSupportFinset_add_subset {N : ℕ} (p q : PauliSpace N) (B : PauliFrame N) :
    relSupportFinset (p + q) B ⊆ relSupportFinset p B ∪ relSupportFinset q B := by
  intro i hi
  by_contra hnot
  rw [Finset.mem_union, not_or] at hnot
  rcases notMem_relSupportFinset_iff.mp hnot.1 with ⟨hsp, hTp⟩
  rcases notMem_relSupportFinset_iff.mp hnot.2 with ⟨hsq, hTq⟩
  rcases mem_relSupportFinset_iff.mp hi with hs | hT
  · exact hs (by rw [symplecticForm_add_right, hsp, hsq, add_zero])
  · exact hT (by rw [symplecticForm_add_right, hTp, hTq, add_zero])

/-- Subadditivity of relative support:
$\mathrm{Supp}(p + q, B) \le \mathrm{Supp}(p, B) + \mathrm{Supp}(q, B)$. -/
theorem relSupport_add_le {N : ℕ} (p q : PauliSpace N) (B : PauliFrame N) :
    relSupport (p + q) B ≤ relSupport p B + relSupport q B :=
  (Finset.card_le_card (relSupportFinset_add_subset p q B)).trans
    (Finset.card_union_le (relSupportFinset p B) (relSupportFinset q B))

/-- Triangle inequality for relative support (right form). -/
theorem relSupport_le_add_right {N : ℕ} (p q : PauliSpace N) (B : PauliFrame N) :
    relSupport p B ≤ relSupport (p + q) B + relSupport q B := by
  have h : p + q + q = p := by rw [add_assoc, add_self_eq_zero, add_zero]
  simpa [h] using relSupport_add_le (p + q) q B

/-- Triangle inequality for relative support (left form). -/
theorem relSupport_le_add_left {N : ℕ} (p q : PauliSpace N) (B : PauliFrame N) :
    relSupport q B ≤ relSupport p B + relSupport (p + q) B := by
  have h : p + (p + q) = q := by rw [← add_assoc, add_self_eq_zero, zero_add]
  simpa [h] using relSupport_add_le p (p + q) B

@[simp, grind =]
theorem relSupportFinset_hGate {N : ℕ} (p : PauliSpace N) (i : Fin N) (B : PauliFrame N) :
    relSupportFinset p (hGate i B) = relSupportFinset p B := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [Or.comm]
  · simp [hki]

/-- `hGate i` preserves `relSupport p B`. -/
@[simp, grind =]
theorem relSupport_hGate {N : ℕ} (p : PauliSpace N) (i : Fin N) (B : PauliFrame N) :
    relSupport p (hGate i B) = relSupport p B := by
  simp [relSupport_def]

@[simp, grind =]
theorem relSupportFinset_pGate {N : ℕ} (p : PauliSpace N) (i : Fin N) (B : PauliFrame N) :
    relSupportFinset p (pGate i B) = relSupportFinset p B := by
  ext k
  rw [← not_iff_not, notMem_relSupportFinset_iff, notMem_relSupportFinset_iff]
  by_cases hki : k = i
  · subst hki
    simp only [pGate_s, pGate_sTilde, Function.update_self, symplecticForm_add_left]
    exact ⟨fun ⟨hs, hT⟩ ↦ ⟨hs, by simpa [hs] using hT⟩, fun ⟨hs, hT⟩ ↦ by simp [hs, hT]⟩
  · simp [hki]

/-- `pGate i` preserves `relSupport p B`. -/
@[simp, grind =]
theorem relSupport_pGate {N : ℕ} (p : PauliSpace N) (i : Fin N) (B : PauliFrame N) :
    relSupport p (pGate i B) = relSupport p B := by
  simp [relSupport_def]

@[simp, grind =]
theorem relSupportFinset_kGate {N : ℕ} (p : PauliSpace N) (i : Fin N) (B : PauliFrame N) :
    relSupportFinset p (kGate i B) = relSupportFinset p B := by
  simp [kGate_def]

/-- `kGate i` preserves `relSupport p B`. -/
@[simp, grind =]
theorem relSupport_kGate {N : ℕ} (p : PauliSpace N) (i : Fin N) (B : PauliFrame N) :
    relSupport p (kGate i B) = relSupport p B := by
  simp [kGate_def]

@[simp, grind =]
theorem relSupportFinset_singleQubitClifford {N : ℕ} (g : SingleQubitClifford) (p : PauliSpace N)
    (i : Fin N) (B : PauliFrame N) :
    relSupportFinset p (g.act i B) = relSupportFinset p B := by
  cases g <;> simp

@[simp, grind =]
theorem relSupport_singleQubitClifford {N : ℕ} (g : SingleQubitClifford) (p : PauliSpace N)
    (i : Fin N) (B : PauliFrame N) :
    relSupport p (g.act i B) = relSupport p B := by
  cases g <;> simp

lemma mem_relSupportFinset_swapGate_iff {N : ℕ} (p : PauliSpace N) (i j k : Fin N)
    (B : PauliFrame N) :
    k ∈ relSupportFinset p (swapGate i j B) ↔ Equiv.swap i j k ∈ relSupportFinset p B := by
  simp

/-- `swapGate i j` permutes `relSupportFinset p B` by `Equiv.swap i j`. -/
theorem relSupportFinset_swapGate {N : ℕ} (p : PauliSpace N) (i j : Fin N) (B : PauliFrame N) :
    relSupportFinset p (swapGate i j B) =
      (relSupportFinset p B).map (Equiv.swap i j).toEmbedding := by
  ext k
  simp only [mem_relSupportFinset_swapGate_iff, Finset.mem_map_equiv]
  rfl

/-- `swapGate i j` preserves `relSupport p B`. -/
@[simp, grind =]
theorem relSupport_swapGate {N : ℕ} (p : PauliSpace N) (i j : Fin N) (B : PauliFrame N) :
    relSupport p (swapGate i j B) = relSupport p B := by
  rw [relSupport_def, relSupportFinset_swapGate, Finset.card_map, ← relSupport_def]

/-- Invariance of relative support under `EquallyEntangled`:
$\mathrm{Supp}(p, B_1) = \mathrm{Supp}(p, B_2)$ whenever $B_1$ and $B_2$ are equally entangled. -/
theorem relSupport_eq_of_equallyEntangled {N : ℕ} (p : PauliSpace N) {B₁ B₂ : PauliFrame N}
    (h : EquallyEntangled B₁ B₂) :
    relSupport p B₁ = relSupport p B₂ := by
  induction h with
  | rel A _ hstep =>
    rcases hstep with ⟨i⟩ | ⟨i⟩ | ⟨i, j⟩
    · exact (relSupport_hGate p i A).symm
    · exact (relSupport_pGate p i A).symm
    · exact (relSupport_swapGate p i j A).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Invariance of relative support under the non-entangling subgroup $\cancel{E}_N$:
for every $\gamma \in \cancel{E}_N$, $\mathrm{Supp}(p, \gamma(B)) = \mathrm{Supp}(p, B)$. -/
theorem relSupport_backwardAct_of_mem_nonEntanglingSubgroup {N : ℕ} (p : PauliSpace N)
    (B : PauliFrame N) {γ : SymplecticAut N} (hγ : γ ∈ nonEntanglingSubgroup N) :
    relSupport p (backwardAct γ B) = relSupport p B :=
  (relSupport_eq_of_equallyEntangled p
    ((equallyEntangled_iff_exists_mem_nonEntanglingSubgroup B (backwardAct γ B)).mpr
      ⟨γ, hγ, rfl⟩)).symm

/-- Relative support $\mathrm{Supp}(p, c)$ lifted to EEF equivalence classes
$c \in \mathrm{EEF}\,N$. -/
def eefRelSupport {N : ℕ} (p : PauliSpace N) (c : EEF N) : ℕ :=
  Quotient.liftOn c (relSupport p) fun _ _ h ↦ relSupport_eq_of_equallyEntangled p h

@[simp, grind =]
lemma eefRelSupport_toEEF {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    eefRelSupport p (toEEF B) = relSupport p B :=
  rfl

@[simp]
theorem eefRelSupport_eq_zero_iff {N : ℕ} (p : PauliSpace N) (c : EEF N) :
    eefRelSupport p c = 0 ↔ p = 0 := by
  induction c using Quotient.inductionOn with
  | h B => exact relSupport_eq_zero_iff p B

/-- Subadditivity of `eefRelSupport` on EEF equivalence classes:
$\mathrm{Supp}(p + q, c) \le \mathrm{Supp}(p, c) + \mathrm{Supp}(q, c)$. -/
theorem eefRelSupport_add_le {N : ℕ} (p q : PauliSpace N) (c : EEF N) :
    eefRelSupport (p + q) c ≤ eefRelSupport p c + eefRelSupport q c := by
  induction c using Quotient.inductionOn with
  | h B => exact relSupport_add_le p q B

end Papers.arxiv_2103_08602
