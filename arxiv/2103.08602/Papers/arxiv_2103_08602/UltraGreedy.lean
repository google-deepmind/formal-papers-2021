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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2103_08602.CoarseDistance
public import Papers.arxiv_2103_08602.EntanglingGates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Four-of-Nine Support Reduction, ASAP Gate Pace, and Ultra-Greedy Trotter Synthesis

This module formalizes Section 5 (`circsynth_paper.tex` lines 449–469, Eq. 26) of
`arXiv:2103.08602v2`: local Pauli-axis classification and the unit-support single-qubit rotation
rule, the $\mathcal{O}(1)$ local two-qubit support-change formula under TQE gates, the
Four-of-Nine Support Reduction Theorem across all nine nonzero two-qubit bit configurations,
ASAP gate scheduling and gate pace, the ultra-greedy cost metric $\mathrm{cost}_c(g)$ (Eq. 26),
well-founded lexicographic termination, and the complete ultra-greedy search loop with
cost-optimality, halting, and target-coverage proofs.

## Main declarations

- `Papers.«arxiv-2103.08602».localAxisType`,
  `Papers.«arxiv-2103.08602».symplecticForm_axisPauli_eq_zero_iff`,
  `Papers.«arxiv-2103.08602».eq_axisPauli_localAxisType_of_relSupport_eq_one`
- `Papers.«arxiv-2103.08602».localDeltaSupport`, `Papers.«arxiv-2103.08602».deltaSupport`,
  `Papers.«arxiv-2103.08602».deltaSupport_tqeGate_eq_local`,
  `Papers.«arxiv-2103.08602».card_tqeGate_support_reduction_eq_four`,
  `Papers.«arxiv-2103.08602».card_tqeGate_support_preserved_eq_five`
- `Papers.«arxiv-2103.08602».QubitSchedule`, `Papers.«arxiv-2103.08602».circuitDepth`,
  `Papers.«arxiv-2103.08602».scheduleSingleQubitGate`,
  `Papers.«arxiv-2103.08602».scheduleTwoQubitGate`, `Papers.«arxiv-2103.08602».gatePace`,
  `Papers.«arxiv-2103.08602».avgDeltaSupport`, `Papers.«arxiv-2103.08602».ultraGreedyCost`
- `Papers.«arxiv-2103.08602».minSupport`, `Papers.«arxiv-2103.08602».greedyMeasure`,
  `Papers.«arxiv-2103.08602».greedyMeasure_erase_lt`,
  `Papers.«arxiv-2103.08602».exists_tqeMove_relSupport_sub_one_and_greedyMeasure_lt`
- `Papers.«arxiv-2103.08602».GreedyAction`, `Papers.«arxiv-2103.08602».applyGreedyActions`,
  `Papers.«arxiv-2103.08602».greedyActionsRotations`,
  `Papers.«arxiv-2103.08602».ultraGreedyCandidates`,
  `Papers.«arxiv-2103.08602».selectUltraGreedyMove`,
  `Papers.«arxiv-2103.08602».findUnitSupportWire`,
  `Papers.«arxiv-2103.08602».ultraGreedyRun`, `Papers.«arxiv-2103.08602».IsUltraGreedyTrace`,
  `Papers.«arxiv-2103.08602».isUltraGreedyTrace_ultraGreedyRun`,
  `Papers.«arxiv-2103.08602».greedyActionsRotations_perm_ultraGreedyRun`,
  `Papers.«arxiv-2103.08602».exists_prefix_rotate_of_mem_ultraGreedyRun`,
  `Papers.«arxiv-2103.08602».length_ultraGreedyRun_le`,
  `Papers.«arxiv-2103.08602».exists_nondegenerate_isUltraGreedyTrace`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 5, line 453: `card_nonzero_twoQubitSupportConfigs`, `localAxisType`,
    `card_localDeltaSupport_eq_neg_one`, `card_tqeGate_support_reduction_eq_four`,
    `card_tqeGate_support_preserved_eq_five`, `QubitSchedule`, `circuitDepth`,
    `scheduledGateTime`, `scheduleSingleQubitGate`, `scheduleTwoQubitGate`, `gatePace`,
    `ultraGreedyCandidates`
  - Section 5, Eq. (26) and line 456: `avgDeltaSupport`, `ultraGreedyCost`,
    `ultraGreedyCost_lt_of_pace_gt`, `selectUltraGreedyMove`,
    `ultraGreedyCost_selectUltraGreedyMove_le`
  - Section 5, line 459: `localAxisType_of_zero_one`, `localAxisType_of_one_zero`,
    `localAxisType_of_one_one`, `eq_axisPauli_localAxisType_of_relSupport_eq_one`,
    `greedyMeasure`, `greedyMeasure_erase_lt`,
    `exists_tqeMove_relSupport_sub_one_and_greedyMeasure_lt`, `GreedyAction`,
    `applyGreedyActions`, `greedyActionsRotations`, `findUnitSupportWire`, `ultraGreedyRun`,
    `IsUltraGreedyTrace`, `isUltraGreedyTrace_ultraGreedyRun`,
    `greedyActionsRotations_perm_ultraGreedyRun`, `exists_prefix_rotate_of_mem_ultraGreedyRun`
  - Section 5.2, line 467: `deltaSupport_tqeGate_eq_local`, `avgDeltaSupport_tqeGate_eq_local`
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

/-! ### 1. Local Axis Classification and the Unit-Support Rotation Rule (Section 5) -/

/-- Nonzero single-qubit symplectic support bit pair in
$(\mathbb{F}_2 \times \mathbb{F}_2) \setminus \{(0, 0)\} = \{(0, 1), (1, 0), (1, 1)\}$. -/
abbrev NonzeroBitPair : Type := { b : ZMod 2 × ZMod 2 // b ≠ (0, 0) }

/-- There are `3` nonzero single-qubit symplectic support bit pairs. -/
theorem card_nonzeroBitPair : Fintype.card NonzeroBitPair = 3 := by decide

/-- There are `9` nonzero four-bit support configurations on any pair of supported qubits. -/
theorem card_nonzero_twoQubitSupportConfigs :
    Fintype.card (NonzeroBitPair × NonzeroBitPair) = 9 := by decide

/-- Symplectic pairing bit $\lambda(\mathrm{axisPauli}(B, k, \tau), p)$ expressed purely as a
function of the local two-bit support $b = (\lambda(s_k, p), \lambda(\tilde{s}_k, p))$. -/
def axisBit (b : ZMod 2 × ZMod 2) : PauliAxisType → ZMod 2
  | .X => b.2
  | .Y => b.1 + b.2
  | .Z => b.1

@[simp, grind =] lemma axisBit_X (b : ZMod 2 × ZMod 2) : axisBit b .X = b.2 := rfl
@[simp, grind =] lemma axisBit_Y (b : ZMod 2 × ZMod 2) : axisBit b .Y = b.1 + b.2 := rfl
@[simp, grind =] lemma axisBit_Z (b : ZMod 2 × ZMod 2) : axisBit b .Z = b.1 := rfl

@[simp] lemma axisBit_localSupport {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (k : Fin N)
    (τ : PauliAxisType) :
    axisBit (localSupport p B k) τ = symplecticForm (axisPauli B k τ) p := by
  cases τ <;> simp [axisBit, localSupport_def, symplecticForm_add_left]

/-- Canonical Pauli axis associated with a local two-bit support pair $b \in \mathbb{F}_2^2$:
$(0, 1) \mapsto Z$, $(1, 0) \mapsto X$, and $(1, 1) \mapsto Y$. -/
def bitPairAxisType (b : ZMod 2 × ZMod 2) : PauliAxisType :=
  if b.1 = 0 then .Z else if b.2 = 0 then .X else .Y

@[simp] lemma bitPairAxisType_zero_one : bitPairAxisType (0, 1) = .Z := rfl
@[simp] lemma bitPairAxisType_one_zero : bitPairAxisType (1, 0) = .X := rfl
@[simp] lemma bitPairAxisType_one_one : bitPairAxisType (1, 1) = .Y := rfl

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

lemma axisBit_eq_ite {b : ZMod 2 × ZMod 2} (hb : b ≠ (0, 0)) (τ : PauliAxisType) :
    axisBit b τ = if τ = bitPairAxisType b then 0 else 1 := by
  rcases b with ⟨b₁, b₂⟩
  rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl
  · exact False.elim (hb rfl)
  · cases τ <;> decide
  · cases τ <;> decide
  · cases τ <;> decide

/-- Local Pauli axis type of `p` at qubit `k` relative to frame `B`, mapping local support
$(0, 1) \mapsto Z$, $(1, 0) \mapsto X$, and $(1, 1) \mapsto Y$. -/
def localAxisType {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (k : Fin N) : PauliAxisType :=
  bitPairAxisType (localSupport p B k)

lemma localAxisType_def {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) (k : Fin N) :
    localAxisType p B k = bitPairAxisType (localSupport p B k) := rfl

/-- Local support $(0, 1)$ selects the $Z$-rotation axis. -/
theorem localAxisType_of_zero_one {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {k : Fin N}
    (h : localSupport p B k = (0, 1)) : localAxisType p B k = .Z := by
  rw [localAxisType_def, h]; rfl

/-- Local support $(1, 0)$ selects the $X$-rotation axis. -/
theorem localAxisType_of_one_zero {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {k : Fin N}
    (h : localSupport p B k = (1, 0)) : localAxisType p B k = .X := by
  rw [localAxisType_def, h]; rfl

/-- Local support $(1, 1)$ selects the $Y$-rotation axis. -/
theorem localAxisType_of_one_one {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {k : Fin N}
    (h : localSupport p B k = (1, 1)) : localAxisType p B k = .Y := by
  rw [localAxisType_def, h]; rfl

/-- At any supported qubit $k \in \mathrm{relSupportFinset}(p, B)$, `axisPauli B k τ` commutes
with `p` ($\lambda = 0$) for `τ = localAxisType p B k` and anticommutes ($\lambda = 1$) for the
other two axes. -/
theorem symplecticForm_axisPauli_eq_ite {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {k : Fin N}
    (hk : k ∈ relSupportFinset p B) (τ : PauliAxisType) :
    symplecticForm (axisPauli B k τ) p = if τ = localAxisType p B k then 0 else 1 := by
  rw [← axisBit_localSupport, localAxisType_def]
  exact axisBit_eq_ite (mem_relSupportFinset_iff_localSupport_ne_zero.mp hk) τ

/-- At any supported qubit $k \in \mathrm{relSupportFinset}(p, B)$, `axisPauli B k τ` commutes with
`p` if and only if `τ = localAxisType p B k`. -/
theorem symplecticForm_axisPauli_eq_zero_iff {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {k : Fin N} (hk : k ∈ relSupportFinset p B) (τ : PauliAxisType) :
    symplecticForm (axisPauli B k τ) p = 0 ↔ τ = localAxisType p B k := by
  rw [symplecticForm_axisPauli_eq_ite hk]
  split_ifs with h <;> simp [h]

/-- At any supported qubit $k \in \mathrm{relSupportFinset}(p, B)$, there is a unique Pauli axis
type `τ` whose axis Pauli vector commutes with `p`. -/
theorem existsUnique_axisPauli_symplecticForm_eq_zero {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} {k : Fin N} (hk : k ∈ relSupportFinset p B) :
    ∃! τ : PauliAxisType, symplecticForm (axisPauli B k τ) p = 0 :=
  ⟨localAxisType p B k, (symplecticForm_axisPauli_eq_zero_iff hk _).mpr rfl,
    fun _ hτ ↦ (symplecticForm_axisPauli_eq_zero_iff hk _).mp hτ⟩

private lemma frame_expansion_term_eq_axisPauli {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {k : Fin N} (hk : k ∈ relSupportFinset p B) :
    symplecticForm (B.s k) p • B.sTilde k + symplecticForm (B.sTilde k) p • B.s k =
      axisPauli B k (localAxisType p B k) := by
  have hb := mem_relSupportFinset_iff_localSupport_ne_zero.mp hk
  rw [localSupport_def] at hb
  rw [localAxisType_def, localSupport_def]
  rcases zmod2_cases (symplecticForm (B.s k) p) with h₁ | h₁ <;>
    rcases zmod2_cases (symplecticForm (B.sTilde k) p) with h₂ | h₂ <;> rw [h₁, h₂]
  · exact False.elim (hb (Prod.ext h₁ h₂))
  · simp [bitPairAxisType]
  · simp [bitPairAxisType]
  · simp [bitPairAxisType, add_comm]

/-- Decomposition of any Pauli vector `p` over its supported qubits in frame `B` as a sum of its
aligned local axis Pauli vectors. -/
theorem pauli_eq_sum_relSupportFinset_axisPauli {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    p = ∑ k ∈ relSupportFinset p B, axisPauli B k (localAxisType p B k) := by
  conv_lhs => rw [pauli_eq_sum_frame_expansion B p]
  rw [← Finset.sum_subset (Finset.subset_univ (relSupportFinset p B))]
  · exact Finset.sum_congr rfl fun k hk ↦ frame_expansion_term_eq_axisPauli hk
  · intro k _ hk
    rcases notMem_relSupportFinset_iff.mp hk with ⟨hs, hT⟩
    simp [hs, hT]

/-- If `relSupport p B = 1`, `p` is supported on a unique qubit `k`. -/
theorem existsUnique_mem_relSupportFinset_of_relSupport_eq_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} (h1 : relSupport p B = 1) :
    ∃! k : Fin N, k ∈ relSupportFinset p B := by
  rcases Finset.card_eq_one.mp (relSupport_def p B ▸ h1) with ⟨k, hk⟩
  exact ⟨k, by simp [hk], fun m hm ↦ by simpa [hk] using hm⟩

/-- Unit-support single-qubit rotation axis rule: when `relSupport p B = 1` with support at qubit
`k`, `p` coincides with `axisPauli B k (localAxisType p B k)` ($R_Z$ for $(0, 1)$, $R_X$ for
$(1, 0)$, and $R_Y$ for $(1, 1)$). -/
theorem eq_axisPauli_localAxisType_of_relSupport_eq_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} {k : Fin N} (h1 : relSupport p B = 1) (hk : k ∈ relSupportFinset p B) :
    p = axisPauli B k (localAxisType p B k) := by
  rcases Finset.card_eq_one.mp (relSupport_def p B ▸ h1) with ⟨m, hm⟩
  have hkm : k = m := Finset.mem_singleton.mp (hm ▸ hk)
  subst hkm
  conv_lhs => rw [pauli_eq_sum_relSupportFinset_axisPauli p B, hm, Finset.sum_singleton]

/-! ### 2. Local Support Update and the Four-of-Nine Support Reduction Theorem -/

/-- Local two-bit support update at a qubit of gate axis type `τ` coupled to partner symplectic
bit `partnerBit`. -/
def tqeLocalUpdate (τ : PauliAxisType) (b : ZMod 2 × ZMod 2) (partnerBit : ZMod 2) :
    ZMod 2 × ZMod 2 :=
  (if τ = .Z then b.1 else b.1 + partnerBit,
   if τ = .X then b.2 else b.2 + partnerBit)

@[simp] theorem localSupport_tqeGate_left {N : ℕ} (p : PauliSpace N) (τ₁ τ₂ : PauliAxisType)
    (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    localSupport p (tqeGate τ₁ τ₂ i j hij B) i =
      tqeLocalUpdate τ₁ (localSupport p B i) (axisBit (localSupport p B j) τ₂) := by
  rw [axisBit_localSupport, localSupport_def, tqeGate_s_eq, tqeGate_sTilde_eq]
  cases τ₁ <;> simp [tqeLocalUpdate, localSupport_def, symplecticForm_add_left]

@[simp] theorem localSupport_tqeGate_right {N : ℕ} (p : PauliSpace N) (τ₁ τ₂ : PauliAxisType)
    (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    localSupport p (tqeGate τ₁ τ₂ i j hij B) j =
      tqeLocalUpdate τ₂ (localSupport p B j) (axisBit (localSupport p B i) τ₁) := by
  rw [← tqeGate_comm τ₂ τ₁ i j hij B]
  exact localSupport_tqeGate_left p τ₂ τ₁ j i hij.symm B

@[simp] theorem localSupport_tqeGate_of_ne {N : ℕ} (p : PauliSpace N) (τ₁ τ₂ : PauliAxisType)
    (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) :
    localSupport p (tqeGate τ₁ τ₂ i j hij B) k = localSupport p B k := by
  rw [localSupport_def, tqeGate_s_of_ne τ₁ τ₂ i j hij B hki hkj,
    tqeGate_sTilde_of_ne τ₁ τ₂ i j hij B hki hkj, ← localSupport_def]

/-- Characterization of when `tqeLocalUpdate` clears a nonzero local support pair `b`: iff
`τ = bitPairAxisType b` and `partnerBit = 1`. -/
theorem tqeLocalUpdate_eq_zero_iff {b : ZMod 2 × ZMod 2} (hb : b ≠ (0, 0)) (τ : PauliAxisType)
    (partnerBit : ZMod 2) :
    tqeLocalUpdate τ b partnerBit = (0, 0) ↔ τ = bitPairAxisType b ∧ partnerBit = 1 := by
  rcases b with ⟨b₁, b₂⟩
  rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl
  · exact False.elim (hb rfl)
  · rcases zmod2_cases partnerBit with rfl | rfl <;> cases τ <;> decide
  · rcases zmod2_cases partnerBit with rfl | rfl <;> cases τ <;> decide
  · rcases zmod2_cases partnerBit with rfl | rfl <;> cases τ <;> decide

/-- Indicator in `{0, 1} ⊂ ℤ` of whether a single-qubit two-bit support pair is nonzero. -/
def bitPairActive (b : ZMod 2 × ZMod 2) : ℤ :=
  if b = (0, 0) then 0 else 1

/-- Purely local $\mathcal{O}(1)$ change in support produced by a $(\tau_1, \tau_2)$ TQE gate on
two qubits whose pre-gate local support pairs are `bi` and `bj`. -/
def localDeltaSupport (τ₁ τ₂ : PauliAxisType) (bi bj : ZMod 2 × ZMod 2) : ℤ :=
  (bitPairActive (tqeLocalUpdate τ₁ bi (axisBit bj τ₂)) +
      bitPairActive (tqeLocalUpdate τ₂ bj (axisBit bi τ₁))) -
    (bitPairActive bi + bitPairActive bj)

/-- Signed change $\Delta \mathrm{Supp}(p; B \to B') = \mathrm{Supp}(p, B') - \mathrm{Supp}(p, B)$
in relative support between frames `B` and `B'`. -/
def deltaSupport {N : ℕ} (p : PauliSpace N) (B B' : PauliFrame N) : ℤ :=
  (relSupport p B' : ℤ) - (relSupport p B : ℤ)

lemma deltaSupport_def {N : ℕ} (p : PauliSpace N) (B B' : PauliFrame N) :
    deltaSupport p B B' = (relSupport p B' : ℤ) - (relSupport p B : ℤ) := rfl

private lemma intCast_relSupport_eq_sum_bitPairActive {N : ℕ} (p : PauliSpace N)
    (B : PauliFrame N) :
    (relSupport p B : ℤ) = ∑ k : Fin N, bitPairActive (localSupport p B k) := by
  rw [relSupport_eq_sum_ite, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff := mem_relSupportFinset_iff_localSupport_ne_zero (p := p) (B := B) (i := k)
  rw [mem_relSupportFinset_iff] at hiff
  by_cases h : localSupport p B k = (0, 0) <;> simp [bitPairActive, hiff, h]

/-- Local $\mathcal{O}(1)$ support-change theorem: the change in relative support of `p` under
`tqeGate τ₁ τ₂ i j hij B` depends exclusively on the four local bits
`(localSupport p B i, localSupport p B j)` at qubits `i` and `j`. -/
theorem deltaSupport_tqeGate_eq_local {N : ℕ} (p : PauliSpace N) (B : PauliFrame N)
    (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) :
    deltaSupport p B (tqeGate τ₁ τ₂ i j hij B) =
      localDeltaSupport τ₁ τ₂ (localSupport p B i) (localSupport p B j) := by
  set B' := tqeGate τ₁ τ₂ i j hij B
  rw [deltaSupport_def, intCast_relSupport_eq_sum_bitPairActive p B',
    intCast_relSupport_eq_sum_bitPairActive p B, ← Finset.sum_sub_distrib]
  have hsub : ∑ k : Fin N, (bitPairActive (localSupport p B' k) -
        bitPairActive (localSupport p B k)) =
      ∑ k ∈ ({i, j} : Finset (Fin N)), (bitPairActive (localSupport p B' k) -
        bitPairActive (localSupport p B k)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [localSupport_tqeGate_of_ne p τ₁ τ₂ i j hij B hk.1 hk.2, sub_self]
  rw [hsub, Finset.sum_pair hij, localSupport_tqeGate_left, localSupport_tqeGate_right,
    localDeltaSupport]
  ring

/-- `localDeltaSupport τ₁ τ₂ bi bj` always takes values in `{-1, 0, 1}`. -/
theorem localDeltaSupport_mem_range (τ₁ τ₂ : PauliAxisType) (bi bj : ZMod 2 × ZMod 2) :
    localDeltaSupport τ₁ τ₂ bi bj ∈ ({-1, 0, 1} : Finset ℤ) := by
  rcases bi with ⟨bi₁, bi₂⟩; rcases bj with ⟨bj₁, bj₂⟩
  rcases zmod2_cases bi₁ with rfl | rfl <;> rcases zmod2_cases bi₂ with rfl | rfl <;>
    rcases zmod2_cases bj₁ with rfl | rfl <;> rcases zmod2_cases bj₂ with rfl | rfl <;>
    cases τ₁ <;> cases τ₂ <;> decide

/-- Absolute bound `|localDeltaSupport τ₁ τ₂ bi bj| ≤ 1`. -/
theorem abs_localDeltaSupport_le_one (τ₁ τ₂ : PauliAxisType) (bi bj : ZMod 2 × ZMod 2) :
    |localDeltaSupport τ₁ τ₂ bi bj| ≤ 1 := by
  have hmem := localDeltaSupport_mem_range τ₁ τ₂ bi bj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h <;> simp [h]

/-- `deltaSupport p B (tqeGate τ₁ τ₂ i j hij B)` always takes values in `{-1, 0, 1}`. -/
theorem deltaSupport_tqeGate_mem_range {N : ℕ} (p : PauliSpace N) (B : PauliFrame N)
    (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) :
    deltaSupport p B (tqeGate τ₁ τ₂ i j hij B) ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [deltaSupport_tqeGate_eq_local]
  exact localDeltaSupport_mem_range τ₁ τ₂ _ _

/-- Any TQE gate changes `relSupport p B` by at most `1` in magnitude. -/
theorem abs_deltaSupport_tqeGate_le_one {N : ℕ} (p : PauliSpace N) (B : PauliFrame N)
    (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) :
    |deltaSupport p B (tqeGate τ₁ τ₂ i j hij B)| ≤ 1 := by
  rw [deltaSupport_tqeGate_eq_local]
  exact abs_localDeltaSupport_le_one τ₁ τ₂ _ _

/-- Local axis characterization of `localDeltaSupport = -1` on nonzero two-bit pairs `bi, bj`. -/
theorem localDeltaSupport_eq_neg_one_iff {bi bj : ZMod 2 × ZMod 2} (hbi : bi ≠ (0, 0))
    (hbj : bj ≠ (0, 0)) (τ₁ τ₂ : PauliAxisType) :
    localDeltaSupport τ₁ τ₂ bi bj = -1 ↔
      (τ₁ = bitPairAxisType bi ∧ τ₂ ≠ bitPairAxisType bj) ∨
        (τ₁ ≠ bitPairAxisType bi ∧ τ₂ = bitPairAxisType bj) := by
  rcases bi with ⟨bi₁, bi₂⟩; rcases bj with ⟨bj₁, bj₂⟩
  rcases zmod2_cases bi₁ with rfl | rfl <;> rcases zmod2_cases bi₂ with rfl | rfl <;>
    (try exact False.elim (hbi rfl)) <;>
    rcases zmod2_cases bj₁ with rfl | rfl <;> rcases zmod2_cases bj₂ with rfl | rfl <;>
    (try exact False.elim (hbj rfl)) <;>
    cases τ₁ <;> cases τ₂ <;> decide

/-- On nonzero two-bit support pairs `bi, bj`, every TQE gate yields `localDeltaSupport ∈ {-1, 0}`
and never increases support. -/
theorem localDeltaSupport_nonpos_of_ne_zero {bi bj : ZMod 2 × ZMod 2} (hbi : bi ≠ (0, 0))
    (hbj : bj ≠ (0, 0)) (τ₁ τ₂ : PauliAxisType) :
    localDeltaSupport τ₁ τ₂ bi bj = -1 ∨ localDeltaSupport τ₁ τ₂ bi bj = 0 := by
  rcases bi with ⟨bi₁, bi₂⟩; rcases bj with ⟨bj₁, bj₂⟩
  rcases zmod2_cases bi₁ with rfl | rfl <;> rcases zmod2_cases bi₂ with rfl | rfl <;>
    (try exact False.elim (hbi rfl)) <;>
    rcases zmod2_cases bj₁ with rfl | rfl <;> rcases zmod2_cases bj₂ with rfl | rfl <;>
    (try exact False.elim (hbj rfl)) <;>
    cases τ₁ <;> cases τ₂ <;> decide

/-- Four-of-nine rule on nonzero 4-bit configurations: for every pair of nonzero two-bit supports
`(bi, bj)`, exactly `4` of the `9` TQE axis types yield `localDeltaSupport = -1`. -/
theorem card_localDeltaSupport_eq_neg_one (bi bj : NonzeroBitPair) :
    (Finset.univ.filter fun τ : PauliAxisType × PauliAxisType ↦
      localDeltaSupport τ.1 τ.2 bi.1 bj.1 = -1).card = 4 := by
  rcases bi with ⟨⟨bi₁, bi₂⟩, hbi⟩; rcases bj with ⟨⟨bj₁, bj₂⟩, hbj⟩
  change (Finset.univ.filter fun τ : PauliAxisType × PauliAxisType ↦
    localDeltaSupport τ.1 τ.2 (bi₁, bi₂) (bj₁, bj₂) = -1).card = 4
  rcases zmod2_cases bi₁ with rfl | rfl <;> rcases zmod2_cases bi₂ with rfl | rfl <;>
    (try exact False.elim (hbi rfl)) <;>
    rcases zmod2_cases bj₁ with rfl | rfl <;> rcases zmod2_cases bj₂ with rfl | rfl <;>
    (try exact False.elim (hbj rfl)) <;> decide

/-- Complement of the four-of-nine rule on nonzero 4-bit configurations: the remaining `5` of the
`9` TQE axis types leave two-qubit support unchanged (`localDeltaSupport = 0`). -/
theorem card_localDeltaSupport_eq_zero (bi bj : NonzeroBitPair) :
    (Finset.univ.filter fun τ : PauliAxisType × PauliAxisType ↦
      localDeltaSupport τ.1 τ.2 bi.1 bj.1 = 0).card = 5 := by
  rcases bi with ⟨⟨bi₁, bi₂⟩, hbi⟩; rcases bj with ⟨⟨bj₁, bj₂⟩, hbj⟩
  change (Finset.univ.filter fun τ : PauliAxisType × PauliAxisType ↦
    localDeltaSupport τ.1 τ.2 (bi₁, bi₂) (bj₁, bj₂) = 0).card = 5
  rcases zmod2_cases bi₁ with rfl | rfl <;> rcases zmod2_cases bi₂ with rfl | rfl <;>
    (try exact False.elim (hbi rfl)) <;>
    rcases zmod2_cases bj₁ with rfl | rfl <;> rcases zmod2_cases bj₂ with rfl | rfl <;>
    (try exact False.elim (hbj rfl)) <;> decide

/-- Distinct supported qubits `i ≠ j` in `relSupportFinset p B` imply `2 ≤ relSupport p B`. -/
theorem two_le_relSupport_of_mem_ne {N : ℕ} {p : PauliSpace N} {B : PauliFrame N} {i j : Fin N}
    (hij : i ≠ j) (hi : i ∈ relSupportFinset p B) (hj : j ∈ relSupportFinset p B) :
    2 ≤ relSupport p B := by
  rw [relSupport_def, ← Finset.card_pair hij]
  exact Finset.card_le_card fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hi
    · exact Finset.mem_singleton.mp hk' ▸ hj

/-- Exact axis characterization of support reduction on distinct supported qubits `i ≠ j`: a TQE
gate `tqeGate τ₁ τ₂ i j hij` reduces `relSupport p` by `1` iff exactly one of `τ₁`, `τ₂` matches
the local Pauli axis of `p`. -/
theorem relSupport_tqeGate_eq_sub_one_iff {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {i j : Fin N} (hij : i ≠ j) (hi : i ∈ relSupportFinset p B) (hj : j ∈ relSupportFinset p B)
    (τ₁ τ₂ : PauliAxisType) :
    relSupport p (tqeGate τ₁ τ₂ i j hij B) = relSupport p B - 1 ↔
      (τ₁ = localAxisType p B i ∧ τ₂ ≠ localAxisType p B j) ∨
        (τ₁ ≠ localAxisType p B i ∧ τ₂ = localAxisType p B j) := by
  have h2 := two_le_relSupport_of_mem_ne hij hi hj
  have hbi := mem_relSupportFinset_iff_localSupport_ne_zero.mp hi
  have hbj := mem_relSupportFinset_iff_localSupport_ne_zero.mp hj
  have hdel := deltaSupport_tqeGate_eq_local p B τ₁ τ₂ i j hij
  rw [deltaSupport_def] at hdel
  rw [localAxisType_def, localAxisType_def, ← localDeltaSupport_eq_neg_one_iff hbi hbj τ₁ τ₂]
  omega

/-- A TQE gate leaves `relSupport p B` unchanged iff `localDeltaSupport` vanishes on the local
support pair at `(i, j)`. -/
theorem relSupport_tqeGate_eq_self_iff {N : ℕ} (p : PauliSpace N) (B : PauliFrame N)
    {i j : Fin N} (hij : i ≠ j) (τ₁ τ₂ : PauliAxisType) :
    relSupport p (tqeGate τ₁ τ₂ i j hij B) = relSupport p B ↔
      localDeltaSupport τ₁ τ₂ (localSupport p B i) (localSupport p B j) = 0 := by
  have hdel := deltaSupport_tqeGate_eq_local p B τ₁ τ₂ i j hij
  rw [deltaSupport_def] at hdel
  omega

/-- **Four-of-Nine Support Reduction Theorem**: for any Pauli operator `p`, frame `B`, and distinct
qubits `i ≠ j` in `relSupportFinset p B`, exactly `4` of the `9` TQE gates on `(i, j)` reduce
`relSupport p` by `1`. -/
theorem card_tqeGate_support_reduction_eq_four {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {i j : Fin N} (hij : i ≠ j) (hi : i ∈ relSupportFinset p B) (hj : j ∈ relSupportFinset p B) :
    (Finset.univ.filter fun τ : PauliAxisType × PauliAxisType ↦
      relSupport p (tqeGate τ.1 τ.2 i j hij B) = relSupport p B - 1).card = 4 := by
  have h2 := two_le_relSupport_of_mem_ne hij hi hj
  let bi : NonzeroBitPair := ⟨localSupport p B i,
    mem_relSupportFinset_iff_localSupport_ne_zero.mp hi⟩
  let bj : NonzeroBitPair := ⟨localSupport p B j,
    mem_relSupportFinset_iff_localSupport_ne_zero.mp hj⟩
  rw [← card_localDeltaSupport_eq_neg_one bi bj]
  congr 1; ext ⟨τ₁, τ₂⟩
  have hdel := deltaSupport_tqeGate_eq_local p B τ₁ τ₂ i j hij
  rw [deltaSupport_def] at hdel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bi, bj]
  omega

/-- Complement of the Four-of-Nine Support Reduction Theorem: for any distinct qubits `i ≠ j` in
`relSupportFinset p B`, the remaining `5` of the `9` TQE gates on `(i, j)` preserve
`relSupport p`. -/
theorem card_tqeGate_support_preserved_eq_five {N : ℕ} {p : PauliSpace N} {B : PauliFrame N}
    {i j : Fin N} (hij : i ≠ j) (hi : i ∈ relSupportFinset p B) (hj : j ∈ relSupportFinset p B) :
    (Finset.univ.filter fun τ : PauliAxisType × PauliAxisType ↦
      relSupport p (tqeGate τ.1 τ.2 i j hij B) = relSupport p B).card = 5 := by
  let bi : NonzeroBitPair := ⟨localSupport p B i,
    mem_relSupportFinset_iff_localSupport_ne_zero.mp hi⟩
  let bj : NonzeroBitPair := ⟨localSupport p B j,
    mem_relSupportFinset_iff_localSupport_ne_zero.mp hj⟩
  rw [← card_localDeltaSupport_eq_zero bi bj]
  congr 1; ext ⟨τ₁, τ₂⟩
  simp [relSupport_tqeGate_eq_self_iff p B hij τ₁ τ₂, bi, bj]

/-! ### 3. ASAP Scheduling, Gate Pace, Cost Metric (Eq. 26), and Termination -/

/-- ASAP qubit schedule tracking the discrete time step of the latest gate on each qubit. -/
abbrev QubitSchedule (N : ℕ) : Type := Fin N → ℕ

/-- Initial empty ASAP schedule with last-action time `0` on every qubit. -/
def emptySchedule (N : ℕ) : QubitSchedule N := fun _ ↦ 0

/-- Leading temporal edge (circuit depth) $\max_k \mathrm{sched}(k)$ of an ASAP schedule. -/
def circuitDepth {N : ℕ} (sched : QubitSchedule N) : ℕ := Finset.univ.sup sched

@[simp] theorem circuitDepth_emptySchedule (N : ℕ) : circuitDepth (emptySchedule N) = 0 := by
  simp [circuitDepth, emptySchedule]

lemma le_circuitDepth {N : ℕ} (sched : QubitSchedule N) (k : Fin N) :
    sched k ≤ circuitDepth sched :=
  Finset.le_sup (f := sched) (Finset.mem_univ k)

/-- ASAP scheduled execution layer $\max(\mathrm{sched}(i), \mathrm{sched}(j)) + 1$ of a two-qubit
gate acting on qubits `i` and `j`. -/
def scheduledGateTime {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) : ℕ :=
  max (sched i) (sched j) + 1

/-- Updated ASAP schedule after scheduling a unit-duration two-qubit gate on qubits `i` and `j`. -/
def scheduleTwoQubitGate {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) : QubitSchedule N :=
  Function.update (Function.update sched i (scheduledGateTime sched i j)) j
    (scheduledGateTime sched i j)

@[simp] lemma scheduleTwoQubitGate_right {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) :
    scheduleTwoQubitGate sched i j j = scheduledGateTime sched i j := by
  simp [scheduleTwoQubitGate]

@[simp] lemma scheduleTwoQubitGate_left {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) :
    scheduleTwoQubitGate sched i j i = scheduledGateTime sched i j := by
  by_cases hij : i = j <;> simp [scheduleTwoQubitGate, hij]

@[simp] lemma scheduleTwoQubitGate_of_ne {N : ℕ} (sched : QubitSchedule N) {i j k : Fin N}
    (hki : k ≠ i) (hkj : k ≠ j) :
    scheduleTwoQubitGate sched i j k = sched k := by
  simp [scheduleTwoQubitGate, hki, hkj]

/-- The circuit depth after scheduling a two-qubit gate on `(i, j)` is the maximum of the prior
depth and `scheduledGateTime sched i j`. -/
theorem circuitDepth_scheduleTwoQubitGate {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) :
    circuitDepth (scheduleTwoQubitGate sched i j) =
      max (circuitDepth sched) (scheduledGateTime sched i j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp
      · rw [scheduleTwoQubitGate_of_ne sched hki hkj]
        exact (le_circuitDepth sched k).trans (le_max_left _ _)
  · refine max_le (Finset.sup_le fun k _ ↦ ?_) ?_
    · by_cases hkj : k = j
      · subst hkj
        have hle := le_circuitDepth (scheduleTwoQubitGate sched i k) k
        rw [scheduleTwoQubitGate_right, scheduledGateTime] at hle
        omega
      · by_cases hki : k = i
        · subst hki
          have hle := le_circuitDepth (scheduleTwoQubitGate sched k j) k
          rw [scheduleTwoQubitGate_left, scheduledGateTime] at hle
          omega
        · rw [← scheduleTwoQubitGate_of_ne sched hki hkj]
          exact le_circuitDepth _ k
    · rw [← scheduleTwoQubitGate_right sched i j]
      exact le_circuitDepth _ j

/-- Pace of a candidate two-qubit gate on `(i, j)`: the signed difference between the gate's ASAP
scheduled time and the leading temporal edge of the scheduled circuit. -/
def gatePace {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) : ℤ :=
  (scheduledGateTime sched i j : ℤ) - (circuitDepth (scheduleTwoQubitGate sched i j) : ℤ)

/-- `gatePace sched i j` is always non-positive. -/
theorem gatePace_nonpos {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) :
    gatePace sched i j ≤ 0 := by
  rw [gatePace, circuitDepth_scheduleTwoQubitGate]
  omega

/-- When `scheduledGateTime sched i j ≤ circuitDepth sched`, `gatePace` equals the signed slack
between the gate time and `circuitDepth sched`. -/
theorem gatePace_eq_sub_circuitDepth_of_le {N : ℕ} {sched : QubitSchedule N} {i j : Fin N}
    (h : scheduledGateTime sched i j ≤ circuitDepth sched) :
    gatePace sched i j = (scheduledGateTime sched i j : ℤ) - (circuitDepth sched : ℤ) := by
  rw [gatePace, circuitDepth_scheduleTwoQubitGate, max_eq_left h]

/-- A gate extending or matching the leading edge (`circuitDepth sched ≤ scheduledGateTime`) has
`gatePace = 0`. -/
theorem gatePace_eq_zero_of_circuitDepth_le {N : ℕ} {sched : QubitSchedule N} {i j : Fin N}
    (h : circuitDepth sched ≤ scheduledGateTime sched i j) :
    gatePace sched i j = 0 := by
  rw [gatePace, circuitDepth_scheduleTwoQubitGate, max_eq_right h, sub_self]

/-- Magnitude `|gatePace sched i j|` equals the leading-edge slack
`circuitDepth (scheduleTwoQubitGate sched i j) - scheduledGateTime sched i j`. -/
theorem abs_gatePace_eq {N : ℕ} (sched : QubitSchedule N) (i j : Fin N) :
    |gatePace sched i j| =
      (circuitDepth (scheduleTwoQubitGate sched i j) : ℤ) - (scheduledGateTime sched i j : ℤ) := by
  rw [abs_of_nonpos (gatePace_nonpos sched i j), gatePace, neg_sub]

/-- Average change in relative support $\langle \Delta \mathrm{Supp}_g \rangle$ across a list of
remaining Pauli terms `terms` from frame `B` to `B'`. -/
noncomputable def avgDeltaSupport {N : ℕ} (terms : List (PauliSpace N))
    (B B' : PauliFrame N) : ℝ :=
  ((terms.map fun p ↦ deltaSupport p B B').sum : ℝ) / (terms.length : ℝ)

/-- $\mathcal{O}(\#(H))$ local evaluation formula for $\langle \Delta \mathrm{Supp}_g \rangle$
under a TQE gate. -/
theorem avgDeltaSupport_tqeGate_eq_local {N : ℕ} (terms : List (PauliSpace N)) (B : PauliFrame N)
    (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) :
    avgDeltaSupport terms B (tqeGate τ₁ τ₂ i j hij B) =
      ((terms.map fun p ↦
        localDeltaSupport τ₁ τ₂ (localSupport p B i) (localSupport p B j)).sum : ℝ) /
          (terms.length : ℝ) := by
  simp [avgDeltaSupport, deltaSupport_tqeGate_eq_local]

private lemma abs_list_sum_deltaSupport_tqeGate_le {N : ℕ} (terms : List (PauliSpace N))
    (B : PauliFrame N) (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) :
    |(terms.map fun p ↦ deltaSupport p B (tqeGate τ₁ τ₂ i j hij B)).sum| ≤
      (terms.length : ℤ) := by
  induction terms with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp := abs_deltaSupport_tqeGate_le_one p B τ₁ τ₂ i j hij
    have htri := abs_add_le (deltaSupport p B (tqeGate τ₁ τ₂ i j hij B))
      (ps.map fun q ↦ deltaSupport q B (tqeGate τ₁ τ₂ i j hij B)).sum
    omega

/-- For any non-empty list of Pauli terms, $|\langle \Delta \mathrm{Supp}_g \rangle| \le 1$. -/
theorem abs_avgDeltaSupport_tqeGate_le_one {N : ℕ} {terms : List (PauliSpace N)}
    (hterms : terms ≠ []) (B : PauliFrame N) (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) :
    |avgDeltaSupport terms B (tqeGate τ₁ τ₂ i j hij B)| ≤ 1 := by
  have hlen_pos : (0 : ℝ) < (terms.length : ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hterms)
  rw [avgDeltaSupport, abs_div, abs_of_pos hlen_pos, div_le_one hlen_pos, ← Int.cast_abs]
  exact_mod_cast abs_list_sum_deltaSupport_tqeGate_le terms B τ₁ τ₂ i j hij

/-- Ultra-greedy cost metric
$\mathrm{cost}_c(g) = \langle \Delta \mathrm{Supp}_g \rangle - c\,|\mathrm{pace}(g)|$ with
parallelization credit parameter $c$. -/
noncomputable def ultraGreedyCost {N : ℕ} (c : ℝ) (terms : List (PauliSpace N)) (B : PauliFrame N)
    (sched : QubitSchedule N) (m : TqeMove N) : ℝ :=
  avgDeltaSupport terms B (m.apply B) - c * |(gatePace sched m.1.1.1 m.1.1.2 : ℝ)|

lemma ultraGreedyCost_def {N : ℕ} (c : ℝ) (terms : List (PauliSpace N)) (B : PauliFrame N)
    (sched : QubitSchedule N) (m : TqeMove N) :
    ultraGreedyCost c terms B sched m =
      avgDeltaSupport terms B (m.apply B) - c * |(gatePace sched m.1.1.1 m.1.1.2 : ℝ)| := rfl

/-- With positive parallelization credit $c > 0$, larger parallel slack $|\mathrm{pace}(g)|$
strictly lowers `ultraGreedyCost` among gates with no worse average support change. -/
theorem ultraGreedyCost_lt_of_pace_gt {N : ℕ} {c : ℝ} (hc : 0 < c) (terms : List (PauliSpace N))
    (B : PauliFrame N) (sched : QubitSchedule N) {m₁ m₂ : TqeMove N}
    (havg : avgDeltaSupport terms B (m₁.apply B) ≤ avgDeltaSupport terms B (m₂.apply B))
    (hpace : |(gatePace sched m₂.1.1.1 m₂.1.1.2 : ℝ)| <
      |(gatePace sched m₁.1.1.1 m₁.1.1.2 : ℝ)|) :
    ultraGreedyCost c terms B sched m₁ < ultraGreedyCost c terms B sched m₂ := by
  rw [ultraGreedyCost_def, ultraGreedyCost_def]
  nlinarith [mul_lt_mul_of_pos_left hpace hc]

/-- Upper bound `ultraGreedyCost c terms B sched m ≤ 1 - c * |pace(m)|` on any non-empty list of
remaining Pauli terms. -/
theorem ultraGreedyCost_le_one_sub {N : ℕ} (c : ℝ) {terms : List (PauliSpace N)}
    (hterms : terms ≠ []) (B : PauliFrame N) (sched : QubitSchedule N) (m : TqeMove N) :
    ultraGreedyCost c terms B sched m ≤ 1 - c * |(gatePace sched m.1.1.1 m.1.1.2 : ℝ)| := by
  rw [ultraGreedyCost_def, TqeMove.apply_def]
  have habs := (abs_le.mp (abs_avgDeltaSupport_tqeGate_le_one hterms B m.2.1 m.2.2
    m.1.1.1 m.1.1.2 (ne_of_lt m.1.2))).2
  linarith

/-- Minimum relative support $\min_{p \in \mathrm{terms}} \mathrm{Supp}(p, B)$ across a list of
Pauli operators (`0` on the empty list). -/
def minSupport {N : ℕ} : List (PauliSpace N) → PauliFrame N → ℕ
  | [], _ => 0
  | [p], B => relSupport p B
  | p :: q :: rest, B => min (relSupport p B) (minSupport (q :: rest) B)

@[simp] lemma minSupport_nil {N : ℕ} (B : PauliFrame N) :
    minSupport ([] : List (PauliSpace N)) B = 0 :=
  rfl
@[simp] lemma minSupport_singleton {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    minSupport [p] B = relSupport p B := rfl

lemma minSupport_cons_of_ne_nil {N : ℕ} (p : PauliSpace N) {ps : List (PauliSpace N)}
    (hps : ps ≠ []) (B : PauliFrame N) :
    minSupport (p :: ps) B = min (relSupport p B) (minSupport ps B) := by
  rcases ps with _ | ⟨q, rest⟩
  · exact False.elim (hps rfl)
  · rfl

/-- `minSupport terms B` lower-bounds `relSupport p B` for every `p ∈ terms`. -/
theorem minSupport_le_of_mem {N : ℕ} {terms : List (PauliSpace N)} {p : PauliSpace N}
    (hp : p ∈ terms) (B : PauliFrame N) : minSupport terms B ≤ relSupport p B := by
  induction terms with
  | nil => simp at hp
  | cons a ps ih =>
    rcases ps with _ | ⟨b, rest⟩
    · rcases List.mem_singleton.mp hp with rfl; rfl
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact Nat.min_le_left _ _
      · exact (Nat.min_le_right _ _).trans (ih hp')

/-- Every non-empty list `terms` contains an element `p ∈ terms` attaining `minSupport terms B`. -/
theorem exists_mem_relSupport_eq_minSupport {N : ℕ} {terms : List (PauliSpace N)}
    (hterms : terms ≠ []) (B : PauliFrame N) :
    ∃ p ∈ terms, relSupport p B = minSupport terms B := by
  induction terms with
  | nil => exact False.elim (hterms rfl)
  | cons a ps ih =>
    rcases ps with _ | ⟨b, rest⟩
    · exact ⟨a, by simp, rfl⟩
    · rcases ih (List.cons_ne_nil b rest) with ⟨q, hq, hqeq⟩
      change ∃ p ∈ a :: b :: rest, relSupport p B = min (relSupport a B) (minSupport (b :: rest) B)
      by_cases hle : relSupport a B ≤ minSupport (b :: rest) B
      · exact ⟨a, List.mem_cons_self, (Nat.min_eq_left hle).symm⟩
      · exact ⟨q, List.mem_cons_of_mem a hq, by rw [hqeq, Nat.min_eq_right (le_of_not_ge hle)]⟩

/-- Universal lower-bound equivalence for `minSupport` on a non-empty list `terms`. -/
theorem le_minSupport_iff {N : ℕ} {terms : List (PauliSpace N)} (hterms : terms ≠ [])
    (B : PauliFrame N) (d : ℕ) :
    d ≤ minSupport terms B ↔ ∀ p ∈ terms, d ≤ relSupport p B :=
  ⟨fun hd _ hp ↦ hd.trans (minSupport_le_of_mem hp B), fun h ↦ by
    rcases exists_mem_relSupport_eq_minSupport hterms B with ⟨p, hp, heq⟩
    exact heq ▸ h p hp⟩

/-- Lexicographic termination measure `(|terms|, minSupport terms B)` in `ℕ ×ₗ ℕ` for the
ultra-greedy search loop. -/
def greedyMeasure {N : ℕ} (terms : List (PauliSpace N)) (B : PauliFrame N) : ℕ ×ₗ ℕ :=
  toLex (terms.length, minSupport terms B)

/-- Well-foundedness of the lexicographic termination relation induced by `greedyMeasure` on
ultra-greedy search states `(terms, B) : List (PauliSpace N) × PauliFrame N`. -/
theorem wellFounded_greedyMeasure (N : ℕ) :
    WellFounded (InvImage (· < ·)
      (fun s : List (PauliSpace N) × PauliFrame N ↦ greedyMeasure s.1 s.2)) :=
  InvImage.wf _ wellFounded_lt

/-- Applying and removing a unit-support Pauli term strictly decreases `greedyMeasure` in its first
component. -/
theorem greedyMeasure_erase_lt {N : ℕ} {terms : List (PauliSpace N)} {p : PauliSpace N}
    (hp : p ∈ terms) (B B' : PauliFrame N) :
    greedyMeasure (terms.erase p) B' < greedyMeasure terms B := by
  rw [greedyMeasure, greedyMeasure, Prod.Lex.toLex_lt_toLex]
  left
  have hpos : 0 < terms.length := List.length_pos_of_mem hp
  have herase : (terms.erase p).length = terms.length - 1 := List.length_erase_of_mem hp
  omega

/-- Any TQE move reducing the support of a minimum-support term `p ∈ terms` by `1` strictly
decreases `greedyMeasure` in its second component. -/
theorem greedyMeasure_tqeMove_lt_of_relSupport_sub_one {N : ℕ} {terms : List (PauliSpace N)}
    {p : PauliSpace N} (hp : p ∈ terms) {B : PauliFrame N}
    (hmin : relSupport p B = minSupport terms B)
    (hp_pos : 1 ≤ relSupport p B) {m : TqeMove N}
    (hm : relSupport p (m.apply B) = relSupport p B - 1) :
    greedyMeasure terms (m.apply B) < greedyMeasure terms B := by
  rw [greedyMeasure, greedyMeasure, Prod.Lex.toLex_lt_toLex]
  right
  refine ⟨rfl, ?_⟩
  have hle := minSupport_le_of_mem hp (m.apply B)
  omega

/-- Termination progress theorem for the ultra-greedy TQE selection step: whenever `terms` is
non-empty and all remaining terms have relative support strictly greater than `1`, there exists a
canonical TQE move `m : TqeMove N` reducing the support of a minimum-support term `p ∈ terms` by
`1` and strictly decreasing `greedyMeasure`. -/
theorem exists_tqeMove_relSupport_sub_one_and_greedyMeasure_lt {N : ℕ}
    {terms : List (PauliSpace N)} (hterms : terms ≠ []) {B : PauliFrame N}
    (hgt1 : ∀ q ∈ terms, 1 < relSupport q B) :
    ∃ m : TqeMove N,
      (∃ p ∈ terms, relSupport p B = minSupport terms B ∧
        relSupport p (m.apply B) = relSupport p B - 1) ∧
      greedyMeasure terms (m.apply B) < greedyMeasure terms B := by
  rcases exists_mem_relSupport_eq_minSupport hterms B with ⟨p, hp, hpmin⟩
  have hp_gt : 1 < relSupport p B := hgt1 p hp
  have hp2 : 1 < (relSupportFinset p B).card := relSupport_def p B ▸ hp_gt
  rcases Finset.one_lt_card.mp hp2 with ⟨u, hu, v, hv, huv⟩
  obtain ⟨i, j, hij, hi, hj⟩ :
      ∃ i j : Fin N, i < j ∧ i ∈ relSupportFinset p B ∧ j ∈ relSupportFinset p B := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, v, hlt, hu, hv⟩
    · exact ⟨v, u, hgt, hv, hu⟩
  have hcard := card_tqeGate_support_reduction_eq_four (ne_of_lt hij) hi hj
  have hnonempty : (Finset.univ.filter fun τ : PauliAxisType × PauliAxisType ↦
      relSupport p (tqeGate τ.1 τ.2 i j (ne_of_lt hij) B) = relSupport p B - 1).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hnonempty with ⟨⟨τ₁, τ₂⟩, hτ⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  let m : TqeMove N := (⟨(i, j), hij⟩, (τ₁, τ₂))
  have hm : relSupport p (m.apply B) = relSupport p B - 1 := hτ
  exact ⟨m, ⟨p, hp, hpmin, hm⟩,
    greedyMeasure_tqeMove_lt_of_relSupport_sub_one hp hpmin (le_of_lt hp_gt) hm⟩

/-! ### 4. Ultra-Greedy Search Loop, Cost-Optimality, Halting, and Target Coverage -/

/-- Updated ASAP qubit schedule after scheduling a unit-duration single-qubit gate on wire `i`. -/
def scheduleSingleQubitGate {N : ℕ} (sched : QubitSchedule N) (i : Fin N) : QubitSchedule N :=
  Function.update sched i (sched i + 1)

@[simp] lemma scheduleSingleQubitGate_self {N : ℕ} (sched : QubitSchedule N) (i : Fin N) :
    scheduleSingleQubitGate sched i i = sched i + 1 := by
  simp [scheduleSingleQubitGate]

@[simp] lemma scheduleSingleQubitGate_of_ne {N : ℕ} (sched : QubitSchedule N) {i k : Fin N}
    (hki : k ≠ i) :
    scheduleSingleQubitGate sched i k = sched k := by
  simp [scheduleSingleQubitGate, hki]

/-- One elementary action emitted by the ultra-greedy search loop: either a canonical two-qubit
entangling move updating the Pauli frame or a single-qubit Pauli rotation synthesizing a
unit-support target operator. -/
inductive GreedyAction (N : ℕ) : Type
  /-- Apply canonical two-qubit entangling move `m` to the current Pauli frame. -/
  | tqe (m : TqeMove N) : GreedyAction N
  /-- Emit a single-qubit rotation on `wire` along `axis` synthesizing `target`. -/
  | rotate (target : PauliSpace N) (wire : Fin N) (axis : PauliAxisType) : GreedyAction N
  deriving DecidableEq

/-- Execute a list of ultra-greedy actions on a Pauli frame `B`, updating `B` on each `tqe` step
and leaving `B` unchanged on single-qubit `rotate` steps. -/
def applyGreedyActions {N : ℕ} : List (GreedyAction N) → PauliFrame N → PauliFrame N
  | [], B => B
  | .tqe m :: rest, B => applyGreedyActions rest (m.apply B)
  | .rotate _ _ _ :: rest, B => applyGreedyActions rest B

@[simp] lemma applyGreedyActions_nil {N : ℕ} (B : PauliFrame N) :
    applyGreedyActions ([] : List (GreedyAction N)) B = B := rfl

@[simp] lemma applyGreedyActions_cons_tqe {N : ℕ} (m : TqeMove N) (rest : List (GreedyAction N))
    (B : PauliFrame N) :
    applyGreedyActions (.tqe m :: rest) B = applyGreedyActions rest (m.apply B) := rfl

@[simp] lemma applyGreedyActions_cons_rotate {N : ℕ} (p : PauliSpace N) (k : Fin N)
    (τ : PauliAxisType) (rest : List (GreedyAction N)) (B : PauliFrame N) :
    applyGreedyActions (.rotate p k τ :: rest) B = applyGreedyActions rest B := rfl

@[simp] lemma applyGreedyActions_append {N : ℕ} (xs ys : List (GreedyAction N))
    (B : PauliFrame N) :
    applyGreedyActions (xs ++ ys) B = applyGreedyActions ys (applyGreedyActions xs B) := by
  induction xs generalizing B with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | tqe m => exact ih (m.apply B)
    | rotate _ _ _ => exact ih B

/-- Advance an ASAP qubit schedule `sched` along a sequence of ultra-greedy actions. -/
def scheduleGreedyActions {N : ℕ} :
    List (GreedyAction N) → QubitSchedule N → QubitSchedule N
  | [], sched => sched
  | .tqe m :: rest, sched =>
    scheduleGreedyActions rest (scheduleTwoQubitGate sched m.1.1.1 m.1.1.2)
  | .rotate _ k _ :: rest, sched =>
    scheduleGreedyActions rest (scheduleSingleQubitGate sched k)

@[simp] lemma scheduleGreedyActions_nil {N : ℕ} (sched : QubitSchedule N) :
    scheduleGreedyActions ([] : List (GreedyAction N)) sched = sched := rfl

@[simp] lemma scheduleGreedyActions_cons_tqe {N : ℕ} (m : TqeMove N)
    (rest : List (GreedyAction N)) (sched : QubitSchedule N) :
    scheduleGreedyActions (.tqe m :: rest) sched =
      scheduleGreedyActions rest (scheduleTwoQubitGate sched m.1.1.1 m.1.1.2) := rfl

@[simp] lemma scheduleGreedyActions_cons_rotate {N : ℕ} (p : PauliSpace N) (k : Fin N)
    (τ : PauliAxisType) (rest : List (GreedyAction N)) (sched : QubitSchedule N) :
    scheduleGreedyActions (.rotate p k τ :: rest) sched =
      scheduleGreedyActions rest (scheduleSingleQubitGate sched k) := rfl

@[simp] lemma scheduleGreedyActions_append {N : ℕ} (xs ys : List (GreedyAction N))
    (sched : QubitSchedule N) :
    scheduleGreedyActions (xs ++ ys) sched =
      scheduleGreedyActions ys (scheduleGreedyActions xs sched) := by
  induction xs generalizing sched with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | tqe m => exact ih (scheduleTwoQubitGate sched m.1.1.1 m.1.1.2)
    | rotate _ k _ => exact ih (scheduleSingleQubitGate sched k)

/-- Sequence of target Pauli operators synthesized by the `.rotate` actions in a trace. -/
def greedyActionsRotations {N : ℕ} : List (GreedyAction N) → List (PauliSpace N)
  | [] => []
  | .tqe _ :: rest => greedyActionsRotations rest
  | .rotate p _ _ :: rest => p :: greedyActionsRotations rest

@[simp] lemma greedyActionsRotations_nil {N : ℕ} :
    greedyActionsRotations ([] : List (GreedyAction N)) = [] := rfl

@[simp] lemma greedyActionsRotations_cons_tqe {N : ℕ} (m : TqeMove N)
    (rest : List (GreedyAction N)) :
    greedyActionsRotations (.tqe m :: rest) = greedyActionsRotations rest := rfl

@[simp] lemma greedyActionsRotations_cons_rotate {N : ℕ} (p : PauliSpace N) (k : Fin N)
    (τ : PauliAxisType) (rest : List (GreedyAction N)) :
    greedyActionsRotations (.rotate p k τ :: rest) = p :: greedyActionsRotations rest := rfl

@[simp] lemma greedyActionsRotations_append {N : ℕ} (xs ys : List (GreedyAction N)) :
    greedyActionsRotations (xs ++ ys) =
      greedyActionsRotations xs ++ greedyActionsRotations ys := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | tqe _ => exact ih
    | rotate _ _ _ => simp [ih]

/-- Finite set of canonical TQE moves reducing the relative support of at least one
minimum-support term `p ∈ terms` by `1` from frame `B`. -/
def ultraGreedyCandidates {N : ℕ} (terms : List (PauliSpace N)) (B : PauliFrame N) :
    Finset (TqeMove N) :=
  Finset.univ.filter fun m ↦
    terms.any fun p ↦
      decide (relSupport p B = minSupport terms B ∧
        relSupport p (m.apply B) = relSupport p B - 1)

/-- Membership characterization for `ultraGreedyCandidates`. -/
theorem mem_ultraGreedyCandidates_iff {N : ℕ} {terms : List (PauliSpace N)} {B : PauliFrame N}
    {m : TqeMove N} :
    m ∈ ultraGreedyCandidates terms B ↔
      ∃ p ∈ terms, relSupport p B = minSupport terms B ∧
        relSupport p (m.apply B) = relSupport p B - 1 := by
  simp [ultraGreedyCandidates]

private lemma localDeltaSupport_ne_neg_one_of_eq_zero {τ₁ τ₂ : PauliAxisType}
    {bi bj : ZMod 2 × ZMod 2} (h : bi = (0, 0) ∨ bj = (0, 0)) :
    localDeltaSupport τ₁ τ₂ bi bj ≠ -1 := by
  rcases h with rfl | rfl
  · rcases bj with ⟨bj₁, bj₂⟩
    rcases zmod2_cases bj₁ with rfl | rfl <;> rcases zmod2_cases bj₂ with rfl | rfl <;>
      cases τ₁ <;> cases τ₂ <;> decide
  · rcases bi with ⟨bi₁, bi₂⟩
    rcases zmod2_cases bi₁ with rfl | rfl <;> rcases zmod2_cases bi₂ with rfl | rfl <;>
      cases τ₁ <;> cases τ₂ <;> decide

/-- Any canonical TQE move reducing `relSupport p B` by `1` (with `1 ≤ relSupport p B`) necessarily
acts on a pair of distinct qubits both belonging to `relSupportFinset p B`. -/
theorem mem_relSupportFinset_of_relSupport_tqeMove_eq_sub_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} (hpos : 1 ≤ relSupport p B) {m : TqeMove N}
    (hsub : relSupport p (m.apply B) = relSupport p B - 1) :
    m.1.1.1 ∈ relSupportFinset p B ∧ m.1.1.2 ∈ relSupportFinset p B := by
  have hdel : localDeltaSupport m.2.1 m.2.2
      (localSupport p B m.1.1.1) (localSupport p B m.1.1.2) = -1 := by
    have hloc := deltaSupport_tqeGate_eq_local p B m.2.1 m.2.2 m.1.1.1 m.1.1.2 (ne_of_lt m.1.2)
    rw [← TqeMove.apply_def, deltaSupport_def] at hloc
    omega
  rw [mem_relSupportFinset_iff_localSupport_ne_zero, mem_relSupportFinset_iff_localSupport_ne_zero]
  exact ⟨fun hi ↦ localDeltaSupport_ne_neg_one_of_eq_zero (Or.inl hi) hdel,
    fun hj ↦ localDeltaSupport_ne_neg_one_of_eq_zero (Or.inr hj) hdel⟩

/-- Whenever `terms` is non-empty and every term has relative support strictly greater than `1`,
the candidate TQE move set `ultraGreedyCandidates terms B` is non-empty. -/
theorem ultraGreedyCandidates_nonempty {N : ℕ} {terms : List (PauliSpace N)} (hterms : terms ≠ [])
    {B : PauliFrame N} (hgt1 : ∀ q ∈ terms, 1 < relSupport q B) :
    (ultraGreedyCandidates terms B).Nonempty := by
  rcases exists_tqeMove_relSupport_sub_one_and_greedyMeasure_lt hterms hgt1 with ⟨m, hm, _⟩
  exact ⟨m, mem_ultraGreedyCandidates_iff.mpr hm⟩

/-- Every move in `ultraGreedyCandidates terms B` strictly decreases `greedyMeasure` whenever
`0 < minSupport terms B`. -/
theorem greedyMeasure_lt_of_mem_ultraGreedyCandidates {N : ℕ} {terms : List (PauliSpace N)}
    {B : PauliFrame N} (hpos : 0 < minSupport terms B) {m : TqeMove N}
    (hm : m ∈ ultraGreedyCandidates terms B) :
    greedyMeasure terms (m.apply B) < greedyMeasure terms B := by
  rcases mem_ultraGreedyCandidates_iff.mp hm with ⟨p, hp, hmin, hsub⟩
  exact greedyMeasure_tqeMove_lt_of_relSupport_sub_one hp hmin (by omega) hsub

/-- An ultra-greedy TQE move minimizing `ultraGreedyCost c terms B sched` over
`ultraGreedyCandidates terms B`. -/
noncomputable def selectUltraGreedyMove {N : ℕ} (c : ℝ) (terms : List (PauliSpace N))
    (B : PauliFrame N) (sched : QubitSchedule N)
    (hc : (ultraGreedyCandidates terms B).Nonempty) : TqeMove N :=
  Classical.choose
    (Finset.exists_min_image (ultraGreedyCandidates terms B) (ultraGreedyCost c terms B sched) hc)

/-- `selectUltraGreedyMove` always belongs to `ultraGreedyCandidates terms B`. -/
theorem selectUltraGreedyMove_mem {N : ℕ} (c : ℝ) (terms : List (PauliSpace N))
    (B : PauliFrame N) (sched : QubitSchedule N)
    (hc : (ultraGreedyCandidates terms B).Nonempty) :
    selectUltraGreedyMove c terms B sched hc ∈ ultraGreedyCandidates terms B :=
  (Classical.choose_spec
    (Finset.exists_min_image (ultraGreedyCandidates terms B)
      (ultraGreedyCost c terms B sched) hc)).1

/-- `selectUltraGreedyMove` minimizes `ultraGreedyCost c terms B sched` among all moves in
`ultraGreedyCandidates terms B`. -/
theorem ultraGreedyCost_selectUltraGreedyMove_le {N : ℕ} (c : ℝ) (terms : List (PauliSpace N))
    (B : PauliFrame N) (sched : QubitSchedule N)
    (hc : (ultraGreedyCandidates terms B).Nonempty) {m' : TqeMove N}
    (hm' : m' ∈ ultraGreedyCandidates terms B) :
    ultraGreedyCost c terms B sched (selectUltraGreedyMove c terms B sched hc) ≤
      ultraGreedyCost c terms B sched m' :=
  (Classical.choose_spec
    (Finset.exists_min_image (ultraGreedyCandidates terms B)
      (ultraGreedyCost c terms B sched) hc)).2 m' hm'

/-- Computable lookup returning the first qubit `k : Fin N` in `relSupportFinset p B` (which is the
unique supported qubit whenever `relSupport p B = 1`). -/
def findUnitSupportWire {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) : Option (Fin N) :=
  (List.finRange N).find? fun k ↦ decide (k ∈ relSupportFinset p B)

/-- If `findUnitSupportWire p B = some k`, then `k ∈ relSupportFinset p B`. -/
theorem mem_relSupportFinset_of_findUnitSupportWire_eq_some {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} {k : Fin N} (h : findUnitSupportWire p B = some k) :
    k ∈ relSupportFinset p B := by
  rw [findUnitSupportWire] at h
  have hdec := List.find?_some h
  exact of_decide_eq_true hdec

/-- When `relSupport p B = 1` and `k ∈ relSupportFinset p B`, `findUnitSupportWire p B` returns
`some k`. -/
theorem findUnitSupportWire_eq_some_of_relSupport_eq_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} (h1 : relSupport p B = 1) {k : Fin N}
    (hk : k ∈ relSupportFinset p B) :
    findUnitSupportWire p B = some k := by
  rcases existsUnique_mem_relSupportFinset_of_relSupport_eq_one h1 with ⟨k₀, hk₀, huniq⟩
  have hkk₀ : k = k₀ := huniq k hk
  subst hkk₀
  cases hfind : findUnitSupportWire p B with
  | none =>
    have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
    exact False.elim (hnone (decide_eq_true hk))
  | some k' =>
    exact congrArg some (huniq k' (mem_relSupportFinset_of_findUnitSupportWire_eq_some hfind))

/-- When `relSupport p B = 1`, `findUnitSupportWire p B` locates the unique supported wire `k`,
aligning `p = axisPauli B k (localAxisType p B k)` and certifying `eefContainsPauli p (toEEF B)`. -/
theorem exists_findUnitSupportWire_eq_some_of_relSupport_eq_one {N : ℕ} {p : PauliSpace N}
    {B : PauliFrame N} (h1 : relSupport p B = 1) :
    ∃ k : Fin N, findUnitSupportWire p B = some k ∧
      k ∈ relSupportFinset p B ∧
      p = axisPauli B k (localAxisType p B k) ∧
      eefContainsPauli p (toEEF B) := by
  rcases existsUnique_mem_relSupportFinset_of_relSupport_eq_one h1 with ⟨k, hk, _⟩
  refine ⟨k, findUnitSupportWire_eq_some_of_relSupport_eq_one h1 hk, hk,
    eq_axisPauli_localAxisType_of_relSupport_eq_one h1 hk, ?_⟩
  exact (eefContainsPauli_iff_eefRelSupport_eq_one p (toEEF B)).mpr (by simpa using h1)

/-- Full ultra-greedy search loop: whenever a remaining Pauli term `p ∈ terms` has unit relative
support `relSupport p B = 1`, emit a single-qubit rotation on its unique supported wire and erase
`p` from `terms`; otherwise select a cost-minimizing support-reducing TQE move in
`ultraGreedyCandidates terms B`, update the Pauli frame and ASAP schedule, and recurse until no
applicable moves remain. -/
noncomputable def ultraGreedyRun {N : ℕ} (c : ℝ) (terms : List (PauliSpace N))
    (B : PauliFrame N) (sched : QubitSchedule N) : List (GreedyAction N) :=
  match _hfind : terms.find? (fun p ↦ relSupport p B == 1) with
  | some p =>
    match findUnitSupportWire p B with
    | some k =>
      .rotate p k (localAxisType p B k) ::
        ultraGreedyRun c (terms.erase p) B (scheduleSingleQubitGate sched k)
    | none => []
  | none =>
    if h : 1 < minSupport terms B ∧ (ultraGreedyCandidates terms B).Nonempty then
      let m := selectUltraGreedyMove c terms B sched h.2
      .tqe m :: ultraGreedyRun c terms (m.apply B)
        (scheduleTwoQubitGate sched m.1.1.1 m.1.1.2)
    else
      []
termination_by (terms.length, minSupport terms B)
decreasing_by
  · exact Prod.lex_def.mpr
      (Prod.Lex.toLex_lt_toLex.mp
        (greedyMeasure_erase_lt (List.mem_of_find?_eq_some _hfind) B B))
  · exact Prod.lex_def.mpr
      (Prod.Lex.toLex_lt_toLex.mp
        (greedyMeasure_lt_of_mem_ultraGreedyCandidates (Nat.zero_lt_of_lt h.1)
          (selectUltraGreedyMove_mem c terms B sched h.2)))

/-- Unfolding identity for `ultraGreedyRun` on the empty list of target terms. -/
@[simp] theorem ultraGreedyRun_nil {N : ℕ} (c : ℝ) (B : PauliFrame N) (sched : QubitSchedule N) :
    ultraGreedyRun c ([] : List (PauliSpace N)) B sched = [] := by
  rw [ultraGreedyRun]
  simp

/-- Step-by-step execution invariant for an ultra-greedy search trace starting from remaining terms
`terms`, Pauli frame `B`, and ASAP schedule `sched` with parallelization credit `c`. Every
`.rotate p k τ` step removes a unit-support term `p ∈ terms` aligned with `axisPauli B k τ`
(so `eefContainsPauli p (toEEF B)`) and advances `sched` on wire `k`; every `.tqe m` step runs
when all remaining terms have relative support strictly above `1`, selects an
`ultraGreedyCost`-minimizing move `m ∈ ultraGreedyCandidates terms B`, and updates the frame and
ASAP schedule; termination occurs once `terms = []`. -/
inductive IsUltraGreedyTrace {N : ℕ} (c : ℝ) :
    List (PauliSpace N) → PauliFrame N → QubitSchedule N → List (GreedyAction N) → Prop
  /-- Halting base case when all target Pauli terms have been synthesized. -/
  | nil (B : PauliFrame N) (sched : QubitSchedule N) :
      IsUltraGreedyTrace c [] B sched []
  /-- Single-qubit rotation step synthesizing a unit-support term `p ∈ terms`. -/
  | rotate {terms : List (PauliSpace N)} {B : PauliFrame N} {sched : QubitSchedule N}
      {p : PauliSpace N} {k : Fin N} {τ : PauliAxisType} {rest : List (GreedyAction N)}
      (hp : p ∈ terms)
      (hsupp : relSupport p B = 1)
      (hk : k ∈ relSupportFinset p B)
      (hτ : τ = localAxisType p B k)
      (haxis : p = axisPauli B k τ)
      (heef : eefContainsPauli p (toEEF B))
      (hrest : IsUltraGreedyTrace c (terms.erase p) B (scheduleSingleQubitGate sched k) rest) :
      IsUltraGreedyTrace c terms B sched (.rotate p k τ :: rest)
  /-- Cost-optimal TQE move step when every remaining term has relative support `> 1`. -/
  | tqe {terms : List (PauliSpace N)} {B : PauliFrame N} {sched : QubitSchedule N}
      {m : TqeMove N} {rest : List (GreedyAction N)}
      (hgt1 : ∀ q ∈ terms, 1 < relSupport q B)
      (hm : m ∈ ultraGreedyCandidates terms B)
      (hmin : ∀ m' ∈ ultraGreedyCandidates terms B,
        ultraGreedyCost c terms B sched m ≤ ultraGreedyCost c terms B sched m')
      (hrest : IsUltraGreedyTrace c terms (m.apply B)
        (scheduleTwoQubitGate sched m.1.1.1 m.1.1.2) rest) :
      IsUltraGreedyTrace c terms B sched (.tqe m :: rest)

/-- Main soundness and cost-optimality theorem for the ultra-greedy search loop: for any list of
nonzero Pauli terms `terms`, starting frame `B`, ASAP schedule `sched`, and credit parameter `c`,
`ultraGreedyRun c terms B sched` halts and satisfies the full `IsUltraGreedyTrace` invariant. -/
theorem isUltraGreedyTrace_ultraGreedyRun {N : ℕ} (c : ℝ) {terms : List (PauliSpace N)}
    (hnz : ∀ p ∈ terms, p ≠ 0) (B : PauliFrame N) (sched : QubitSchedule N) :
    IsUltraGreedyTrace c terms B sched (ultraGreedyRun c terms B sched) := by
  have hwf := wellFounded_greedyMeasure N
  suffices h : ∀ s : List (PauliSpace N) × PauliFrame N,
      (∀ p ∈ s.1, p ≠ 0) → ∀ sched : QubitSchedule N,
        IsUltraGreedyTrace c s.1 s.2 sched (ultraGreedyRun c s.1 s.2 sched) from
    h (terms, B) hnz sched
  intro s
  induction s using hwf.induction with
  | h s ih =>
    rcases s with ⟨ts, B⟩
    intro hts sched
    dsimp only at hts ⊢
    rw [ultraGreedyRun]
    split
    · rename_i p hfind
      have hp : p ∈ ts := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      have hsupp : relSupport p B = 1 := beq_iff_eq.mp hbeq
      rcases exists_findUnitSupportWire_eq_some_of_relSupport_eq_one hsupp with
        ⟨k, hwire, hk, haxis, heef⟩
      rw [hwire]
      refine IsUltraGreedyTrace.rotate hp hsupp hk rfl haxis heef ?_
      exact ih (ts.erase p, B) (greedyMeasure_erase_lt hp B B)
        (fun q hq ↦ hts q (List.mem_of_mem_erase hq)) (scheduleSingleQubitGate sched k)
    · rename_i hfind
      by_cases hnil : ts = []
      · subst hnil
        simp only [minSupport_nil, Nat.not_lt_zero, false_and, ↓reduceDIte]
        exact IsUltraGreedyTrace.nil B sched
      · have hgt1 : ∀ q ∈ ts, 1 < relSupport q B := by
          intro q hq
          have hpos : 0 < relSupport q B := (relSupport_pos_iff q B).mpr (hts q hq)
          have hne1 : relSupport q B ≠ 1 := by
            have hnone := List.find?_eq_none.mp hfind q hq
            simpa [beq_iff_eq] using hnone
          omega
        have hmin2 : 1 < minSupport ts B := by
          have hle2 : 2 ≤ minSupport ts B :=
            (le_minSupport_iff hnil B 2).mpr fun q hq ↦ hgt1 q hq
          omega
        have hcand : (ultraGreedyCandidates ts B).Nonempty :=
          ultraGreedyCandidates_nonempty hnil hgt1
        have hcond : 1 < minSupport ts B ∧ (ultraGreedyCandidates ts B).Nonempty := ⟨hmin2, hcand⟩
        simp only [hcond]
        let m := selectUltraGreedyMove c ts B sched hcond.2
        have hm : m ∈ ultraGreedyCandidates ts B := selectUltraGreedyMove_mem c ts B sched hcond.2
        refine IsUltraGreedyTrace.tqe hgt1 hm
          (fun m' hm' ↦ ultraGreedyCost_selectUltraGreedyMove_le c ts B sched hcond.2 hm') ?_
        exact ih (ts, m.apply B)
          (greedyMeasure_lt_of_mem_ultraGreedyCandidates (Nat.zero_lt_of_lt hmin2) hm)
          hts (scheduleTwoQubitGate sched m.1.1.1 m.1.1.2)

/-- Every valid ultra-greedy trace synthesizes a permutation of `terms` via its `.rotate` steps. -/
theorem IsUltraGreedyTrace.rotations_perm {N : ℕ} {c : ℝ} {terms : List (PauliSpace N)}
    {B : PauliFrame N} {sched : QubitSchedule N} {actions : List (GreedyAction N)}
    (h : IsUltraGreedyTrace c terms B sched actions) :
    (greedyActionsRotations actions).Perm terms := by
  induction h with
  | nil _ _ => exact List.Perm.refl []
  | rotate hp _ _ _ _ _ _ ih =>
    exact (ih.cons _).trans (List.perm_cons_erase hp).symm
  | tqe _ _ _ _ ih => exact ih

/-- Target-coverage permutation theorem: `ultraGreedyRun c terms B sched` rotates every nonzero
target Pauli operator in `terms` exactly once (preserving multiplicity). -/
theorem greedyActionsRotations_perm_ultraGreedyRun {N : ℕ} (c : ℝ) {terms : List (PauliSpace N)}
    (hnz : ∀ p ∈ terms, p ≠ 0) (B : PauliFrame N) (sched : QubitSchedule N) :
    (greedyActionsRotations (ultraGreedyRun c terms B sched)).Perm terms :=
  (isUltraGreedyTrace_ultraGreedyRun c hnz B sched).rotations_perm

/-- Every target `p ∈ terms` appears as a `.rotate p k τ` step in a valid ultra-greedy trace
at some prefix `pre` whose resulting Pauli frame `B' := applyGreedyActions pre B` has
`relSupport p B' = 1`, `p = axisPauli B' k τ`, and `eefContainsPauli p (toEEF B')`. -/
theorem IsUltraGreedyTrace.exists_prefix_rotate_of_mem {N : ℕ} {c : ℝ}
    {terms : List (PauliSpace N)} {B : PauliFrame N} {sched : QubitSchedule N}
    {actions : List (GreedyAction N)} (h : IsUltraGreedyTrace c terms B sched actions)
    {p : PauliSpace N} (hp : p ∈ terms) :
    ∃ (pre suf : List (GreedyAction N)) (k : Fin N) (τ : PauliAxisType),
      actions = pre ++ .rotate p k τ :: suf ∧
      relSupport p (applyGreedyActions pre B) = 1 ∧
      k ∈ relSupportFinset p (applyGreedyActions pre B) ∧
      τ = localAxisType p (applyGreedyActions pre B) k ∧
      p = axisPauli (applyGreedyActions pre B) k τ ∧
      eefContainsPauli p (toEEF (applyGreedyActions pre B)) := by
  induction h with
  | nil _ _ => simp at hp
  | @rotate ts B₀ sched₀ p₀ k₀ τ₀ rest _ hsupp hk hτ haxis heef _ ih =>
    by_cases hpp : p = p₀
    · subst hpp
      exact ⟨[], rest, k₀, τ₀, rfl, hsupp, hk, hτ, haxis, heef⟩
    · rcases ih ((List.mem_erase_of_ne hpp).mpr hp) with
        ⟨pre, suf, k, τ, hsplit, hsupp', hk', hτ', haxis', heef'⟩
      refine ⟨.rotate p₀ k₀ τ₀ :: pre, suf, k, τ, by simp [hsplit], ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hsupp'
      · simpa using hk'
      · simpa using hτ'
      · simpa using haxis'
      · simpa using heef'
  | @tqe ts B₀ sched₀ m rest _ _ _ _ ih =>
    rcases ih hp with ⟨pre, suf, k, τ, hsplit, hsupp', hk', hτ', haxis', heef'⟩
    refine ⟨.tqe m :: pre, suf, k, τ, by simp [hsplit], ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsupp'
    · simpa using hk'
    · simpa using hτ'
    · simpa using haxis'
    · simpa using heef'

/-- Completeness and frame-alignment theorem for `ultraGreedyRun`: every `p ∈ terms` is rotated in
`ultraGreedyRun c terms B sched` at a prefix `pre` whose resulting frame
`B' := applyGreedyActions pre B` achieves unit relative support `relSupport p B' = 1`, exact axis
alignment `p = axisPauli B' k τ`, and EEF membership `eefContainsPauli p (toEEF B')`. -/
theorem exists_prefix_rotate_of_mem_ultraGreedyRun {N : ℕ} (c : ℝ) {terms : List (PauliSpace N)}
    (hnz : ∀ q ∈ terms, q ≠ 0) (B : PauliFrame N) (sched : QubitSchedule N)
    {p : PauliSpace N} (hp : p ∈ terms) :
    ∃ (pre suf : List (GreedyAction N)) (k : Fin N) (τ : PauliAxisType),
      ultraGreedyRun c terms B sched = pre ++ .rotate p k τ :: suf ∧
      relSupport p (applyGreedyActions pre B) = 1 ∧
      k ∈ relSupportFinset p (applyGreedyActions pre B) ∧
      τ = localAxisType p (applyGreedyActions pre B) k ∧
      p = axisPauli (applyGreedyActions pre B) k τ ∧
      eefContainsPauli p (toEEF (applyGreedyActions pre B)) :=
  (isUltraGreedyTrace_ultraGreedyRun c hnz B sched).exists_prefix_rotate_of_mem hp

/-- Pointwise soundness of every `.rotate p k τ` step occurring anywhere in a valid ultra-greedy
trace. -/
theorem IsUltraGreedyTrace.rotate_spec_of_split {N : ℕ} {c : ℝ}
    {terms : List (PauliSpace N)} {B : PauliFrame N} {sched : QubitSchedule N}
    {pre suf : List (GreedyAction N)} {p : PauliSpace N} {k : Fin N} {τ : PauliAxisType}
    (h : IsUltraGreedyTrace c terms B sched (pre ++ .rotate p k τ :: suf)) :
    p ∈ terms ∧
      relSupport p (applyGreedyActions pre B) = 1 ∧
      k ∈ relSupportFinset p (applyGreedyActions pre B) ∧
      τ = localAxisType p (applyGreedyActions pre B) k ∧
      p = axisPauli (applyGreedyActions pre B) k τ ∧
      eefContainsPauli p (toEEF (applyGreedyActions pre B)) := by
  induction pre generalizing terms B sched with
  | nil =>
    cases h with
    | rotate hp hsupp hk hτ haxis heef _ =>
      exact ⟨hp, hsupp, hk, hτ, haxis, heef⟩
  | cons a pre' ih =>
    cases h with
    | rotate _ _ _ _ _ _ hrest =>
      rcases ih hrest with ⟨hp, hsupp, hk, hτ, haxis, heef⟩
      exact ⟨List.mem_of_mem_erase hp, hsupp, hk, hτ, haxis, heef⟩
    | tqe _ _ _ hrest =>
      exact ih hrest

/-- Pointwise soundness of every `.rotate p k τ` step emitted by `ultraGreedyRun`. -/
theorem ultraGreedyRun_rotate_spec_of_split {N : ℕ} (c : ℝ) {terms : List (PauliSpace N)}
    (hnz : ∀ q ∈ terms, q ≠ 0) (B : PauliFrame N) (sched : QubitSchedule N)
    {pre suf : List (GreedyAction N)} {p : PauliSpace N} {k : Fin N} {τ : PauliAxisType}
    (hsplit : ultraGreedyRun c terms B sched = pre ++ .rotate p k τ :: suf) :
    p ∈ terms ∧
      relSupport p (applyGreedyActions pre B) = 1 ∧
      k ∈ relSupportFinset p (applyGreedyActions pre B) ∧
      τ = localAxisType p (applyGreedyActions pre B) k ∧
      p = axisPauli (applyGreedyActions pre B) k τ ∧
      eefContainsPauli p (toEEF (applyGreedyActions pre B)) :=
  (hsplit ▸ isUltraGreedyTrace_ultraGreedyRun c hnz B sched).rotate_spec_of_split

private lemma minSupport_le_numQubits {N : ℕ} (terms : List (PauliSpace N)) (B : PauliFrame N) :
    minSupport terms B ≤ N := by
  cases terms with
  | nil => simp
  | cons p ps =>
    exact (minSupport_le_of_mem (List.mem_cons_self ..) B).trans (relSupport_le p B)

private lemma IsUltraGreedyTrace.ne_zero {N : ℕ} {c : ℝ} :
    ∀ {terms : List (PauliSpace N)} {B : PauliFrame N} {sched : QubitSchedule N}
      {actions : List (GreedyAction N)},
      IsUltraGreedyTrace c terms B sched actions → ∀ q ∈ terms, q ≠ 0
  | [], _, _, _, .nil _ _, _, hq => by simp at hq
  | terms, B, _, _, .rotate (p := p) hp hsupp _ _ _ _ hrest, q, hq => by
    by_cases hqp : q = p
    · subst hqp
      intro h0
      rw [h0, relSupport_zero] at hsupp
      omega
    · exact hrest.ne_zero q ((List.mem_erase_of_ne hqp).mpr hq)
  | terms, B, _, _, .tqe hgt1 _ _ _, q, hq => by
    have hq1 := hgt1 q hq
    intro h0
    rw [h0, relSupport_zero] at hq1
    omega

private theorem IsUltraGreedyTrace.length_le_mul_qubits {N : ℕ} {c : ℝ} :
    ∀ {terms : List (PauliSpace N)} {B : PauliFrame N} {sched : QubitSchedule N}
      {actions : List (GreedyAction N)},
      IsUltraGreedyTrace c terms B sched actions →
      actions.length ≤ (terms.length - 1) * N + minSupport terms B
  | [], _, _, _, .nil _ _ => by simp
  | terms, B, sched, _, .rotate (p := p) (rest := rest) hp hsupp _ _ _ _ hrest => by
    have ih := hrest.length_le_mul_qubits
    have herase : (terms.erase p).length = terms.length - 1 := List.length_erase_of_mem hp
    have hne : terms ≠ [] := List.ne_nil_of_mem hp
    have hmin_ge : 1 ≤ minSupport terms B :=
      (le_minSupport_iff hne B 1).mpr fun q hq ↦ by
        by_cases hqp : q = p
        · subst hqp; omega
        · exact one_le_relSupport_of_ne_zero
            (hrest.ne_zero q ((List.mem_erase_of_ne hqp).mpr hq)) B
    have hmin_le : minSupport terms B ≤ 1 := hsupp ▸ minSupport_le_of_mem hp B
    have hmin_eq : minSupport terms B = 1 := le_antisymm hmin_le hmin_ge
    rw [hmin_eq, List.length_cons]
    by_cases hrem : terms.erase p = []
    · rw [hrem] at ih
      simp only [List.length_nil, minSupport_nil] at ih
      omega
    · have hrem_pos : 1 ≤ (terms.erase p).length := List.length_pos_iff.mpr hrem
      have hmin_rem : minSupport (terms.erase p) B ≤ N := minSupport_le_numQubits _ B
      have hmul : ((terms.erase p).length - 1) * N + N = (terms.erase p).length * N := by
        cases hlen : (terms.erase p).length with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      rw [herase] at hmul ih
      omega
  | terms, B, sched, _, .tqe (m := m) (rest := rest) hgt1 hm _ hrest => by
    have ih := hrest.length_le_mul_qubits
    rcases (mem_ultraGreedyCandidates_iff).mp hm with ⟨p, hp, hmin, hsub⟩
    have hmin_gt : 1 < minSupport terms B := hmin ▸ hgt1 p hp
    have hmin_next : minSupport terms (m.apply B) ≤ minSupport terms B - 1 := by
      calc minSupport terms (m.apply B)
          ≤ relSupport p (m.apply B) := minSupport_le_of_mem hp (m.apply B)
        _ = relSupport p B - 1 := hsub
        _ = minSupport terms B - 1 := by rw [hmin]
    simp only [List.length_cons]
    omega

/-- Explicit worst-case step-count bound for `ultraGreedyRun`: each `.tqe` step strictly decreases
`minSupport terms B` (bounded above by `N`) until a `.rotate` step consumes one term, so the total
number of actions is at most `terms.length * N`. -/
theorem length_ultraGreedyRun_le {N : ℕ} (c : ℝ) {terms : List (PauliSpace N)}
    (hnz : ∀ p ∈ terms, p ≠ 0) (B : PauliFrame N) (sched : QubitSchedule N) :
    (ultraGreedyRun c terms B sched).length ≤ terms.length * N := by
  have hle := (isUltraGreedyTrace_ultraGreedyRun c hnz B sched).length_le_mul_qubits
  cases terms with
  | nil => simp
  | cons p ps =>
    have hmin : minSupport (p :: ps) B ≤ N := minSupport_le_numQubits _ B
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.succ_mul] at hle ⊢
    omega

/-- Unconditional non-degenerate joint-hypothesis witness for `IsUltraGreedyTrace` on the
two-term two-qubit Pauli list `[X₀ X₁, Z₀ Y₁]` with parallelization credit `c = 1 / 10`. -/
theorem exists_nondegenerate_isUltraGreedyTrace :
    ∃ (terms : List (PauliSpace 2)) (actions : List (GreedyAction 2)),
      terms.length = 2 ∧
      (∀ p ∈ terms, p ≠ 0) ∧
      (∀ p ∈ terms, relSupport p (originFrame 2) = 2) ∧
      IsUltraGreedyTrace (1 / 10) terms (originFrame 2) (emptySchedule 2) actions ∧
      actions.length ≥ 3 := by
  let p₁ : PauliSpace 2 := pauliX 0 + pauliX 1
  let p₂ : PauliSpace 2 := pauliZ 0 + pauliY 1
  let terms : List (PauliSpace 2) := [p₁, p₂]
  have hp₁ : p₁ ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [p₁] at h0
  have hp₂ : p₂ ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg Prod.fst h) 0
    simp [p₂] at h0
  have hnz : ∀ p ∈ terms, p ≠ 0 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hp₁
    · rcases List.mem_singleton.mp hp' with rfl
      exact hp₂
  have hsupp : ∀ p ∈ terms, relSupport p (originFrame 2) = 2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hfin : relSupportFinset p₁ (originFrame 2) = Finset.univ := by
        ext k
        fin_cases k <;> simp [p₁]
      rw [relSupport_def, hfin, Finset.card_univ, Fintype.card_fin]
    · rcases List.mem_singleton.mp hp' with rfl
      have hfin : relSupportFinset p₂ (originFrame 2) = Finset.univ := by
        ext k
        fin_cases k <;> simp [p₂]
      rw [relSupport_def, hfin, Finset.card_univ, Fintype.card_fin]
  let actions := ultraGreedyRun (1 / 10) terms (originFrame 2) (emptySchedule 2)
  have htrace : IsUltraGreedyTrace (1 / 10) terms (originFrame 2) (emptySchedule 2) actions :=
    isUltraGreedyTrace_ultraGreedyRun (1 / 10) hnz (originFrame 2) (emptySchedule 2)
  have hperm := htrace.rotations_perm
  have hlen_rot : (greedyActionsRotations actions).length = 2 := by
    simpa [terms] using hperm.length_eq
  have hlen : actions.length ≥ 3 := by
    cases hact : actions with
    | nil =>
      rw [hact, greedyActionsRotations_nil, List.length_nil] at hlen_rot
      omega
    | cons a rest =>
      cases a with
      | rotate p k τ =>
        exfalso
        rw [hact] at htrace
        have hspec := htrace.rotate_spec_of_split (pre := [])
        have h2 := hsupp p hspec.1
        have h1 : relSupport p (originFrame 2) = 1 := by simpa using hspec.2.1
        omega
      | tqe m =>
        rw [hact, greedyActionsRotations_cons_tqe] at hlen_rot
        have hle : (greedyActionsRotations rest).length ≤ rest.length := by
          clear hperm htrace hact hlen_rot
          induction rest with
          | nil => simp
          | cons x xs ih =>
            cases x with
            | tqe _ => simp; omega
            | rotate _ _ _ => simp; omega
        simp only [List.length_cons]
        omega
  exact ⟨terms, actions, rfl, hnz, hsupp, htrace, hlen⟩

end Papers.arxiv_2103_08602
