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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2103_08602.RelativeSupport

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# The Nine Two-Qubit Entangling Gates, Non-Normality of $\cancel{E}_N$, and Coordination Number

This module formalizes Section 4.0.1 (`circsynth_paper.tex` lines 386–446 and Figure 3 /
`2qEdef.tex`) of `arXiv:2103.08602v2`: the nine two-qubit entangling (TQE) gates, commutation of
$\mathrm{P}_i$, $\mathrm{K}_j$, and $\mathrm{SWAP}_{uv}$ with $\mathrm{CX}_{ij}$, non-normality of
$\cancel{E}_N$ ($N \ge 2$), explicit $\mathrm{CX}_{01}(B_0)$ vs. $\mathrm{CZ}_{01}(B_0)$ EEF
separation (Eqs. 24–25), and `tqeMoveEquivNeighborSet` proving `(coarsePFG N).degree c =
9 * (N * (N - 1) / 2)`.

## Main declarations

- `Papers.«arxiv-2103.08602».PauliAxisType`, `Papers.«arxiv-2103.08602».axisPauli`,
  `Papers.«arxiv-2103.08602».tqeGate`, `Papers.«arxiv-2103.08602».axGate`–`czGate`
- `Papers.«arxiv-2103.08602».pGate_cxGate_control`,
  `Papers.«arxiv-2103.08602».kGate_cxGate_target`, `Papers.«arxiv-2103.08602».swapGate_cxGate`,
  `Papers.«arxiv-2103.08602».not_normal_nonEntanglingSubgroup`
- `Papers.«arxiv-2103.08602».TqeMove`, `Papers.«arxiv-2103.08602».tqeMoveEquivNeighborSet`,
  `Papers.«arxiv-2103.08602».degree_coarsePFG`

## Source correspondence

- `circsynth_paper.tex` & `2qEdef.tex` (`arXiv:2103.08602v2`):
  - Section 4.0.1, line 388: `pGate_cxGate_control`, `kGate_cxGate_target`, `swapGate_cxGate`,
    `not_normal_nonEntanglingSubgroup`, `tqeMoveEquivNeighborSet`, `degree_coarsePFG`
  - Section 4.0.1, lines 389–446 & Figure 3 (`2qEdef.tex`, Eqs. 24–25): `PauliAxisType`,
    `tqeGate`, `axGate`–`czGate`, `not_equallyEntangled_cxGate_czGate_originFrame`
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

@[simp] private lemma pauli_add_cancel_right {N : ℕ} (a b : PauliSpace N) : a + b + b = a := by
  rw [add_assoc, add_self_eq_zero, add_zero]
@[simp] private lemma pauli_add_cancel_left {N : ℕ} (a b : PauliSpace N) : a + (a + b) = b := by
  rw [← add_assoc, add_self_eq_zero, zero_add]
@[simp] private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-! ### 1. The Nine Two-Qubit Entangling (TQE) Gates (Section 4.0.1, Figure 3) -/

/-- The three single-qubit Pauli axis types $X$, $Y$, and $Z$, indexing the row type ($A, B, C$ on
control qubit $i$) and column type ($X, Y, Z$ on target qubit $j$) of the nine TQE gates. -/
inductive PauliAxisType : Type
  /-- $X$-axis type (row $A$ / column $X$), associated with $\tilde{s}_k$. -/
  | X
  /-- $Y$-axis type (row $B$ / column $Y$), associated with $s_k + \tilde{s}_k$. -/
  | Y
  /-- $Z$-axis type (row $C$ / column $Z$), associated with $s_k$. -/
  | Z
  deriving DecidableEq, Repr

/-- Finite enumeration of the three Pauli axis types. -/
instance instFintypePauliAxisType : Fintype PauliAxisType where
  elems := {.X, .Y, .Z}
  complete τ := by cases τ <;> simp

@[simp] theorem card_pauliAxisType : Fintype.card PauliAxisType = 3 := rfl
@[simp] theorem card_pauliAxisType_prod : Fintype.card (PauliAxisType × PauliAxisType) = 9 := rfl

/-- Single-site Pauli vector of axis type $\tau \in \{X, Y, Z\}$ at qubit $k$ in $B$. -/
def axisPauli {N : ℕ} (B : PauliFrame N) (k : Fin N) : PauliAxisType → PauliSpace N
  | .X => B.sTilde k | .Y => B.s k + B.sTilde k | .Z => B.s k

@[simp, grind =] lemma axisPauli_X {N : ℕ} (B : PauliFrame N) (k : Fin N) :
    axisPauli B k .X = B.sTilde k := rfl
@[simp, grind =] lemma axisPauli_Y {N : ℕ} (B : PauliFrame N) (k : Fin N) :
    axisPauli B k .Y = B.s k + B.sTilde k := rfl
@[simp, grind =] lemma axisPauli_Z {N : ℕ} (B : PauliFrame N) (k : Fin N) :
    axisPauli B k .Z = B.s k := rfl
lemma axisPauli_originFrame_X {N : ℕ} (k : Fin N) :
    axisPauli (originFrame N) k .X = pauliX k := rfl
lemma axisPauli_originFrame_Y {N : ℕ} (k : Fin N) :
    axisPauli (originFrame N) k .Y = pauliY k := (pauliY_eq_pauliZ_add_pauliX k).symm
lemma axisPauli_originFrame_Z {N : ℕ} (k : Fin N) :
    axisPauli (originFrame N) k .Z = pauliZ k := rfl

/-- Symplectic pairing between axis Pauli vectors: $\lambda = 1$ iff $k_1 = k_2$ and
$\tau_1 \ne \tau_2$. -/
@[simp] theorem symplecticForm_axisPauli {N : ℕ} (B : PauliFrame N) (k₁ k₂ : Fin N)
    (τ₁ τ₂ : PauliAxisType) :
    symplecticForm (axisPauli B k₁ τ₁) (axisPauli B k₂ τ₂) =
      if k₁ = k₂ ∧ τ₁ ≠ τ₂ then 1 else 0 := by
  by_cases hk : k₁ = k₂
  · subst hk; cases τ₁ <;> cases τ₂ <;> simp
  · cases τ₁ <;> cases τ₂ <;> simp [hk]

@[simp] lemma symplecticForm_s_axisPauli {N : ℕ} (B : PauliFrame N) (k₁ k₂ : Fin N)
    (τ : PauliAxisType) :
    symplecticForm (B.s k₁) (axisPauli B k₂ τ) = if k₁ = k₂ ∧ τ ≠ .Z then 1 else 0 := by
  rw [← axisPauli_Z B k₁, symplecticForm_axisPauli]
  by_cases hk : k₁ = k₂ <;> cases τ <;> simp [hk]

@[simp] lemma symplecticForm_sTilde_axisPauli {N : ℕ} (B : PauliFrame N) (k₁ k₂ : Fin N)
    (τ : PauliAxisType) :
    symplecticForm (B.sTilde k₁) (axisPauli B k₂ τ) = if k₁ = k₂ ∧ τ ≠ .X then 1 else 0 := by
  rw [← axisPauli_X B k₁, symplecticForm_axisPauli]
  by_cases hk : k₁ = k₂ <;> cases τ <;> simp [hk]

lemma axisPauli_ne_zero {N : ℕ} (B : PauliFrame N) (k : Fin N) (τ : PauliAxisType) :
    axisPauli B k τ ≠ 0 := fun h ↦ by
  have h0 := symplecticForm_axisPauli B k k τ (if τ = .X then .Z else .X)
  cases τ <;> simp [h] at h0

/-- Control-qubit basis-change involution selecting row $A$ (`hGate`), $B$ (`kGate`), or $C$
(`id`). -/
def controlConjugate {N : ℕ} (τ : PauliAxisType) (i : Fin N) (B : PauliFrame N) : PauliFrame N :=
  match τ with | .X => hGate i B | .Y => kGate i B | .Z => B

@[simp] theorem controlConjugate_controlConjugate {N : ℕ} (τ : PauliAxisType) (i : Fin N)
    (B : PauliFrame N) : controlConjugate τ i (controlConjugate τ i B) = B := by
  cases τ <;> simp [controlConjugate]

/-- Any `controlConjugate τ i B` is equally entangled with `B`. -/
theorem EquallyEntangled.of_controlConjugate {N : ℕ} (τ : PauliAxisType) (i : Fin N)
    (B : PauliFrame N) : EquallyEntangled B (controlConjugate τ i B) := by
  cases τ with | X => exact .of_hGate i B | Y => exact .of_kGate i B | Z => exact .refl B

@[simp] lemma toEEF_controlConjugate {N : ℕ} (τ : PauliAxisType) (i : Fin N) (B : PauliFrame N) :
    toEEF (controlConjugate τ i B) = toEEF B :=
  toEEF_eq_iff.mpr (EquallyEntangled.of_controlConjugate τ i B).symm

/-- Target-qubit basis-change involution selecting column $X$ (`id`), $Y$ (`pGate`), or $Z$
(`hGate`). -/
def targetConjugate {N : ℕ} (τ : PauliAxisType) (j : Fin N) (B : PauliFrame N) : PauliFrame N :=
  match τ with | .X => B | .Y => pGate j B | .Z => hGate j B

@[simp] theorem targetConjugate_targetConjugate {N : ℕ} (τ : PauliAxisType) (j : Fin N)
    (B : PauliFrame N) : targetConjugate τ j (targetConjugate τ j B) = B := by
  cases τ <;> simp [targetConjugate]

/-- Any `targetConjugate τ j B` is equally entangled with `B`. -/
theorem EquallyEntangled.of_targetConjugate {N : ℕ} (τ : PauliAxisType) (j : Fin N)
    (B : PauliFrame N) : EquallyEntangled B (targetConjugate τ j B) := by
  cases τ with | X => exact .refl B | Y => exact .of_pGate j B | Z => exact .of_hGate j B

@[simp] lemma toEEF_targetConjugate {N : ℕ} (τ : PauliAxisType) (j : Fin N) (B : PauliFrame N) :
    toEEF (targetConjugate τ j B) = toEEF B :=
  toEEF_eq_iff.mpr (EquallyEntangled.of_targetConjugate τ j B).symm

/-- `controlConjugate` and `targetConjugate` commute whenever their qubit indices `i ≠ j` are
distinct. -/
theorem controlConjugate_targetConjugate_comm {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) :
    controlConjugate τ₁ i (targetConjugate τ₂ j B) =
      targetConjugate τ₂ j (controlConjugate τ₁ i B) := by
  cases τ₁ <;> cases τ₂ <;> refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [controlConjugate, targetConjugate, hki, hkj, hij, Ne.symm hij]

/-- The nine two-qubit entangling (TQE) gates on distinct qubits $i \ne j$. -/
def tqeGate {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) : PauliFrame N :=
  controlConjugate τ₁ i (targetConjugate τ₂ j
    (cxGate i j hij (targetConjugate τ₂ j (controlConjugate τ₁ i B))))

lemma tqeGate_def {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    tqeGate τ₁ τ₂ i j hij B = controlConjugate τ₁ i (targetConjugate τ₂ j
      (cxGate i j hij (targetConjugate τ₂ j (controlConjugate τ₁ i B)))) := rfl

@[simp] theorem tqeGate_tqeGate {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) : tqeGate τ₁ τ₂ i j hij (tqeGate τ₁ τ₂ i j hij B) = B := by
  simp [tqeGate_def]

/-- Every TQE gate `tqeGate τ₁ τ₂ i j hij` is an involution on `PauliFrame N`. -/
theorem tqeGate_involutive {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) :
    Function.Involutive (tqeGate (N := N) τ₁ τ₂ i j hij) := tqeGate_tqeGate τ₁ τ₂ i j hij

/-- Row $A$, Column $X$ two-qubit entangling gate $\mathrm{AX}_{ij}$. -/
def axGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .X .X i j hij B
/-- Row $A$, Column $Y$ two-qubit entangling gate $\mathrm{AY}_{ij}$. -/
def ayGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .X .Y i j hij B
/-- Row $A$, Column $Z$ two-qubit entangling gate $\mathrm{AZ}_{ij}$. -/
def azGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .X .Z i j hij B
/-- Row $B$, Column $X$ two-qubit entangling gate $\mathrm{BX}_{ij}$. -/
def bxGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .Y .X i j hij B
/-- Row $B$, Column $Y$ two-qubit entangling gate $\mathrm{BY}_{ij}$. -/
def byGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .Y .Y i j hij B
/-- Row $B$, Column $Z$ two-qubit entangling gate $\mathrm{BZ}_{ij}$. -/
def bzGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .Y .Z i j hij B
/-- Row $C$, Column $Y$ two-qubit entangling gate $\mathrm{CY}_{ij}$. -/
def cyGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .Z .Y i j hij B
/-- Row $C$, Column $Z$ controlled-$Z$ gate $\mathrm{CZ}_{ij}$. -/
def czGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N :=
  tqeGate .Z .Z i j hij B

@[simp] theorem tqeGate_Z_X {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    tqeGate .Z .X i j hij B = cxGate i j hij B := rfl

/-- Explicit stabilizer update formula `(tqeGate τ₁ τ₂ i j hij B).s k` for all qubits `k`. -/
theorem tqeGate_s_eq {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) (k : Fin N) :
    (tqeGate τ₁ τ₂ i j hij B).s k =
      if k = i then (if τ₁ = .Z then B.s i else B.s i + axisPauli B j τ₂)
      else if k = j then (if τ₂ = .Z then B.s j else B.s j + axisPauli B i τ₁)
      else B.s k := by
  by_cases hki : k = i
  · subst k; cases τ₁ <;> cases τ₂ <;>
      simp [tqeGate_def, controlConjugate, targetConjugate, hij, Ne.symm hij, ← add_assoc]
  · by_cases hkj : k = j
    · subst k; cases τ₁ <;> cases τ₂ <;>
        simp [tqeGate_def, controlConjugate, targetConjugate, hij, Ne.symm hij, ← add_assoc]
    · cases τ₁ <;> cases τ₂ <;> simp [tqeGate_def, controlConjugate, targetConjugate, hki, hkj]

/-- Explicit destabilizer update formula `(tqeGate τ₁ τ₂ i j hij B).sTilde k` for all `k`. -/
theorem tqeGate_sTilde_eq {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) (k : Fin N) :
    (tqeGate τ₁ τ₂ i j hij B).sTilde k =
      if k = i then (if τ₁ = .X then B.sTilde i else B.sTilde i + axisPauli B j τ₂)
      else if k = j then (if τ₂ = .X then B.sTilde j else B.sTilde j + axisPauli B i τ₁)
      else B.sTilde k := by
  have h2 : ∀ p : PauliSpace N, 2 * p = 0 := fun p ↦ by rw [two_mul, add_self_eq_zero]
  by_cases hki : k = i
  · subst k; cases τ₁ <;> cases τ₂ <;>
      simp [tqeGate_def, controlConjugate, targetConjugate, hij, Ne.symm hij, ← add_assoc]
  · by_cases hkj : k = j
    · subst k
      (cases τ₁ <;> cases τ₂ <;>
        simp only [tqeGate_def, controlConjugate, targetConjugate, Ne.symm hij, ↓reduceIte,
          hGate_s, hGate_sTilde, pGate_s, pGate_sTilde, kGate_s, kGate_sTilde, cxGate_s,
          cxGate_sTilde, Function.update_self, Function.update_of_ne hij,
          Function.update_of_ne (Ne.symm hij), axisPauli_X, axisPauli_Y, axisPauli_Z]);
      all_goals abel_nf; simp [h2]
    · cases τ₁ <;> cases τ₂ <;> simp [tqeGate_def, controlConjugate, targetConjugate, hki, hkj]

@[simp] lemma tqeGate_s_of_ne {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) :
    (tqeGate τ₁ τ₂ i j hij B).s k = B.s k := by simp [tqeGate_s_eq, hki, hkj]

@[simp] lemma tqeGate_sTilde_of_ne {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) :
    (tqeGate τ₁ τ₂ i j hij B).sTilde k = B.sTilde k := by simp [tqeGate_sTilde_eq, hki, hkj]

/-- Wire-exchange symmetry of TQE gates: swapping $(i, j)$ swaps $(\tau_1, \tau_2)$. -/
theorem tqeGate_comm {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) : tqeGate τ₁ τ₂ j i hij.symm B = tqeGate τ₂ τ₁ i j hij B := by
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    (try rw [tqeGate_s_eq, tqeGate_s_eq]) <;> (try rw [tqeGate_sTilde_eq, tqeGate_sTilde_eq]) <;>
    (by_cases hki : k = i; · subst k; simp [hij]
     · by_cases hkj : k = j; · subst k; simp [hki]
       · simp [hki, hkj])

/-- Identification $\mathrm{AZ}_{ij} = \mathrm{CX}_{ji}$. -/
theorem azGate_eq_cxGate_symm {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    azGate i j hij B = cxGate j i hij.symm B := by
  rw [azGate, ← tqeGate_Z_X j i hij.symm, tqeGate_comm]

/-- Identification $\mathrm{BZ}_{ij} = \mathrm{CY}_{ji}$. -/
theorem bzGate_eq_cyGate_symm {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    bzGate i j hij B = cyGate j i hij.symm B := by rw [bzGate, cyGate, tqeGate_comm]

@[simp] theorem axisPauli_tqeGate_left {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) (τ : PauliAxisType) :
    axisPauli (tqeGate τ₁ τ₂ i j hij B) i τ =
      if τ = τ₁ then axisPauli B i τ else axisPauli B i τ + axisPauli B j τ₂ := by
  have cancel_two : ∀ a b v : PauliSpace N, (a + v) + (b + v) = a + b := fun a b v ↦ by
    calc (a + v) + (b + v) = a + b + (v + v) := by abel
      _ = a + b := by rw [add_self_eq_zero, add_zero]
  (cases τ <;> cases τ₁ <;> simp [tqeGate_s_eq, tqeGate_sTilde_eq, cancel_two, ← add_assoc]);
  abel_nf

@[simp] theorem axisPauli_tqeGate_right {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) (τ : PauliAxisType) :
    axisPauli (tqeGate τ₁ τ₂ i j hij B) j τ =
      if τ = τ₂ then axisPauli B j τ else axisPauli B j τ + axisPauli B i τ₁ := by
  rw [← tqeGate_comm τ₂ τ₁ i j hij B]; exact axisPauli_tqeGate_left τ₂ τ₁ j i hij.symm B τ

@[simp] theorem axisPauli_tqeGate_of_ne {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) (τ : PauliAxisType) :
    axisPauli (tqeGate τ₁ τ₂ i j hij B) k τ = axisPauli B k τ := by cases τ <;> simp [hki, hkj]

/-! ### 2. Gate Commutations, Non-Normality, and $\mathrm{CX}$ vs. $\mathrm{CZ}$ Separation -/

/-- Phase gate $\mathrm{P}_i$ commutes with $\mathrm{CX}_{ij}$ on control qubit $i$. -/
theorem pGate_cxGate_control {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    pGate i (cxGate i j hij B) = cxGate i j hij (pGate i B) := by
  refine PauliFrame.ext rfl (funext fun k ↦ ?_)
  by_cases hki : k = i; · subst k; simp [hij, Ne.symm hij, add_assoc]
  · simp [hki]

/-- Phase gate $\mathrm{K}_j$ commutes with $\mathrm{CX}_{ij}$ on target qubit $j$. -/
theorem kGate_cxGate_target {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    kGate j (cxGate i j hij B) = cxGate i j hij (kGate j B) := by
  refine PauliFrame.ext (funext fun k ↦ ?_) (by simp)
  by_cases hkj : k = j
  · subst k; simp only [kGate_s, cxGate_s, cxGate_sTilde, Function.update_self,
      Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]; abel_nf
  · simp [hkj]

/-- $\mathrm{SWAP}_{uv}$ pushes past $\mathrm{CX}_{ij}$ by permuting $(i, j)$. -/
theorem swapGate_cxGate {N : ℕ} (u v i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    swapGate u v (cxGate i j hij B) =
      cxGate (Equiv.swap u v i) (Equiv.swap u v j) ((Equiv.swap u v).injective.ne hij)
        (swapGate u v B) := by
  let σ := Equiv.swap u v
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [swapGate_s, Function.comp_apply, cxGate_s]
    by_cases hkj : k = σ j; · subst k; simp [σ]
    · simp [hkj, show σ k ≠ j from fun h ↦ hkj (by simpa [σ] using congrArg σ h), σ]
  · simp only [swapGate_sTilde, Function.comp_apply, cxGate_sTilde]
    by_cases hki : k = σ i; · subst k; simp [σ]
    · simp [hki, show σ k ≠ i from fun h ↦ hki (by simpa [σ] using congrArg σ h), σ]

/-- Pushing $\mathrm{CX}_{ij}$ past $\mathrm{SWAP}_{uv}$ conjugates the control and target
wires by `Equiv.swap u v`. -/
theorem cxGate_swapGate {N : ℕ} (u v i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    cxGate i j hij (swapGate u v B) = swapGate u v
      (cxGate (Equiv.swap u v i) (Equiv.swap u v j) ((Equiv.swap u v).injective.ne hij) B) := by
  rw [← swapGate_swapGate u v (cxGate i j hij (swapGate u v B)), swapGate_cxGate,
    swapGate_swapGate]

@[simp] theorem relSupportFinset_axisPauli_self {N : ℕ} (B : PauliFrame N) (k : Fin N)
    (τ : PauliAxisType) : relSupportFinset (axisPauli B k τ) B = {k} := by
  ext m; simp only [mem_relSupportFinset_iff, symplecticForm_s_axisPauli,
    symplecticForm_sTilde_axisPauli, Finset.mem_singleton]
  by_cases hmk : m = k; · subst m; cases τ <;> simp
  · simp [hmk]

@[simp] theorem relSupport_axisPauli_self {N : ℕ} (B : PauliFrame N) (k : Fin N)
    (τ : PauliAxisType) : relSupport (axisPauli B k τ) B = 1 := by
  rw [relSupport_def, relSupportFinset_axisPauli_self, Finset.card_singleton]

@[simp] theorem relSupportFinset_axisPauli_tqeGate_of_ne {N : ℕ} (τ₁ τ₂ : PauliAxisType)
    (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (τ : PauliAxisType) :
    relSupportFinset (axisPauli B k τ) (tqeGate τ₁ τ₂ i j hij B) = {k} := by
  rw [← axisPauli_tqeGate_of_ne τ₁ τ₂ i j hij B hki hkj τ, relSupportFinset_axisPauli_self]

@[simp] theorem relSupport_axisPauli_tqeGate_of_ne {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (τ : PauliAxisType) : relSupport (axisPauli B k τ) (tqeGate τ₁ τ₂ i j hij B) = 1 := by
  rw [relSupport_def, relSupportFinset_axisPauli_tqeGate_of_ne τ₁ τ₂ i j hij B hki hkj τ,
    Finset.card_singleton]

/-- Relative support finset of the control-qubit axis vector `axisPauli B i τ` after applying
`tqeGate τ₁ τ₂ i j hij B`: `{i}` if `τ = τ₁`, and `{i, j}` otherwise. -/
theorem relSupportFinset_axisPauli_tqeGate_left {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) (τ : PauliAxisType) :
    relSupportFinset (axisPauli B i τ) (tqeGate τ₁ τ₂ i j hij B) =
      if τ = τ₁ then {i} else {i, j} := by
  ext m; simp only [mem_relSupportFinset_iff]
  by_cases hmi : m = i
  · subst m; cases τ₁ <;> cases τ₂ <;> cases τ <;>
      simp [tqeGate_s_eq, tqeGate_sTilde_eq, hij, Ne.symm hij]
  · by_cases hmj : m = j
    · subst m; cases τ₁ <;> cases τ₂ <;> cases τ <;> simp [tqeGate_s_eq, tqeGate_sTilde_eq, hmi]
    · split_ifs <;> simp [hmi, hmj]

@[simp] theorem relSupport_axisPauli_tqeGate_left {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) (τ : PauliAxisType) :
    relSupport (axisPauli B i τ) (tqeGate τ₁ τ₂ i j hij B) = if τ = τ₁ then 1 else 2 := by
  rw [relSupport_def, relSupportFinset_axisPauli_tqeGate_left]
  split_ifs; · exact Finset.card_singleton i
  · exact Finset.card_pair hij

/-- Relative support finset of the target-qubit axis vector `axisPauli B j τ` after applying
`tqeGate τ₁ τ₂ i j hij B`: `{j}` if `τ = τ₂`, and `{i, j}` otherwise. -/
theorem relSupportFinset_axisPauli_tqeGate_right {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) (τ : PauliAxisType) :
    relSupportFinset (axisPauli B j τ) (tqeGate τ₁ τ₂ i j hij B) =
      if τ = τ₂ then {j} else {i, j} := by
  rw [← tqeGate_comm τ₂ τ₁ i j hij B, relSupportFinset_axisPauli_tqeGate_left]
  split_ifs; · rfl
  · ext m; simp [or_comm]

@[simp] theorem relSupport_axisPauli_tqeGate_right {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) (τ : PauliAxisType) :
    relSupport (axisPauli B j τ) (tqeGate τ₁ τ₂ i j hij B) = if τ = τ₂ then 1 else 2 := by
  rw [← tqeGate_comm τ₂ τ₁ i j hij B, relSupport_axisPauli_tqeGate_left]

/-- Explicit stabilizer and destabilizer action of $\mathrm{CX}_{01}$ on `originFrame 2`. -/
theorem cxGate_originFrame_two :
    (cxGate (0 : Fin 2) 1 (by decide) (originFrame 2)).s 0 = pauliZ 0 ∧
    (cxGate (0 : Fin 2) 1 (by decide) (originFrame 2)).sTilde 0 = pauliX 0 + pauliX 1 ∧
    (cxGate (0 : Fin 2) 1 (by decide) (originFrame 2)).s 1 = pauliZ 1 + pauliZ 0 ∧
    (cxGate (0 : Fin 2) 1 (by decide) (originFrame 2)).sTilde 1 = pauliX 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Explicit stabilizer and destabilizer action of $\mathrm{CZ}_{01}$ on `originFrame 2`. -/
theorem czGate_originFrame_two :
    (czGate (0 : Fin 2) 1 (by decide) (originFrame 2)).s 0 = pauliZ 0 ∧
    (czGate (0 : Fin 2) 1 (by decide) (originFrame 2)).sTilde 0 = pauliX 0 + pauliZ 1 ∧
    (czGate (0 : Fin 2) 1 (by decide) (originFrame 2)).s 1 = pauliZ 1 ∧
    (czGate (0 : Fin 2) 1 (by decide) (originFrame 2)).sTilde 1 = pauliX 1 + pauliZ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [czGate, tqeGate_s_eq, tqeGate_sTilde_eq]

/-- Relative support of `pauliZ 1` in $\mathrm{CZ}_{01}(B_0)$ on `2` qubits equals `1`. -/
theorem relSupport_pauliZ_one_czGate_originFrame :
    relSupport (pauliZ (N := 2) 1) (czGate 0 1 (by decide) (originFrame 2)) = 1 := by
  simpa [czGate] using
    relSupport_axisPauli_tqeGate_right .Z .Z (0 : Fin 2) 1 (by decide) (originFrame 2) .Z

/-- Relative support of `pauliZ 1` in $\mathrm{CX}_{01}(B_0)$ on `2` qubits equals `2`. -/
theorem relSupport_pauliZ_one_cxGate_originFrame :
    relSupport (pauliZ (N := 2) 1) (cxGate 0 1 (by decide) (originFrame 2)) = 2 := by
  simpa [← tqeGate_Z_X] using
    relSupport_axisPauli_tqeGate_right .Z .X (0 : Fin 2) 1 (by decide) (originFrame 2) .Z

/-- $\mathrm{CX}_{01}(B_0)$ and $\mathrm{CZ}_{01}(B_0)$ lie in distinct EEFs. -/
theorem not_equallyEntangled_cxGate_czGate_originFrame :
    ¬ EquallyEntangled (cxGate (0 : Fin 2) 1 (by decide) (originFrame 2))
        (czGate (0 : Fin 2) 1 (by decide) (originFrame 2)) := fun h ↦ by
  have hsupp := relSupport_eq_of_equallyEntangled (pauliZ (N := 2) 1) h
  rw [relSupport_pauliZ_one_cxGate_originFrame, relSupport_pauliZ_one_czGate_originFrame] at hsupp
  omega

private lemma cxAut_mul_self {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    cxAut i j hij * cxAut i j hij = 1 := by
  apply (frameEquivSymplecticAut N).symm.injective
  change (cxAut i j hij * cxAut i j hij) • originFrame N = (1 : SymplecticAut N) • originFrame N
  have hcx : cxAut i j hij • originFrame N = cxGate i j hij (originFrame N) :=
    symplecticAutBetweenFrames_smul (originFrame N) (cxGate i j hij (originFrame N))
  have hconj := cxGate_eq_conj_cxAut i j hij (cxGate i j hij (originFrame N))
  have hγ : frameEquivSymplecticAut N (cxGate i j hij (originFrame N)) = cxAut i j hij := by
    rw [← hcx, frameEquivSymplecticAut_smul_originFrame_eq]
  rw [cxGate_cxGate, hγ, ← hcx, ← mul_smul] at hconj
  have hcancel : cxAut i j hij * cxAut i j hij * (cxAut i j hij)⁻¹ * cxAut i j hij =
      cxAut i j hij * cxAut i j hij := by group
  rw [hcancel] at hconj; rw [one_smul, ← hconj]

@[simp] lemma cxAut_inv {N : ℕ} (i j : Fin N) (hij : i ≠ j) : (cxAut i j hij)⁻¹ = cxAut i j hij :=
  inv_eq_of_mul_eq_one_right (cxAut_mul_self i j hij)

@[simp] theorem backwardAct_cxAut {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    backwardAct (cxAut i j hij) B = cxGate i j hij B := by
  rw [backwardAct_eq_conj, cxAut_inv, ← cxGate_eq_conj_cxAut]

private lemma not_equallyEntangled_cxGate_hGate_originFrame {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    ¬ EquallyEntangled (cxGate i j hij (originFrame N))
        (cxGate i j hij (hGate j (originFrame N))) := fun h ↦ by
  have hsupp := relSupport_eq_of_equallyEntangled (pauliZ j) h
  have h1 : relSupport (pauliZ j) (cxGate i j hij (originFrame N)) = 2 := by
    rw [← tqeGate_Z_X, ← axisPauli_originFrame_Z j, relSupport_axisPauli_tqeGate_right]; simp
  have h2 : relSupport (pauliZ j) (cxGate i j hij (hGate j (originFrame N))) = 1 := by
    have hcz : hGate j (cxGate i j hij (hGate j (originFrame N))) =
        tqeGate .Z .Z i j hij (originFrame N) := rfl
    rw [← relSupport_hGate (pauliZ j) j, hcz, ← axisPauli_originFrame_Z j,
      relSupport_axisPauli_tqeGate_right]; simp
  omega

/-- $\mathrm{CX}_{ij}$ can map members of the same EEF to distinct EEFs. -/
theorem exists_equallyEntangled_not_equallyEntangled_cxGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    ∃ B B' : PauliFrame N,
      EquallyEntangled B B' ∧ ¬ EquallyEntangled (cxGate i j hij B) (cxGate i j hij B') :=
  ⟨originFrame N, hGate j (originFrame N), .of_hGate j (originFrame N),
    not_equallyEntangled_cxGate_hGate_originFrame i j hij⟩

/-- $\cancel{E}_N$ is not a normal subgroup of $\mathrm{Sp}(2N, \mathbb{F}_2)$ for $N \ge 2$. -/
theorem not_normal_nonEntanglingSubgroup {N : ℕ} (hN : 2 ≤ N) :
    ¬ (nonEntanglingSubgroup N).Normal := fun hNorm ↦ by
  let i : Fin N := ⟨0, by omega⟩; let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hconj := hNorm.conj_mem _ (hAut_mem_nonEntanglingSubgroup j) (cxAut i j hij)
  refine not_equallyEntangled_cxGate_hGate_originFrame i j hij ?_
  rw [equallyEntangled_iff_exists_mem_nonEntanglingSubgroup]
  exact ⟨_, hconj, by simp [backwardAct_mul]⟩

/-! ### 3. Canonical TQE Moves, Neighbor-Set Bijection, and Exact Coordination Number -/

/-- No TQE gate `tqeGate τ₁ τ₂ i j hij` fixes the EEF equivalence class of `B`. -/
theorem not_equallyEntangled_tqeGate_self {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (B : PauliFrame N) :
    ¬ EquallyEntangled (tqeGate τ₁ τ₂ i j hij B) B := fun h ↦ by
  let τ : PauliAxisType := if τ₁ = .X then .Z else .X
  have hτ : τ ≠ τ₁ := by cases τ₁ <;> decide
  have hsupp := relSupport_eq_of_equallyEntangled (axisPauli B i τ) h
  rw [relSupport_axisPauli_tqeGate_left, ite_eq_right_iff.mpr fun hEq ↦ False.elim (hτ hEq),
    relSupport_axisPauli_self] at hsupp
  omega

/-- Every TQE gate induces an edge from `toEEF B` to `toEEF (tqeGate τ₁ τ₂ i j hij B)` in
`coarsePFG N`. -/
theorem coarsePFG_adj_tqeGate {N : ℕ} (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j)
    (B : PauliFrame N) : (coarsePFG N).Adj (toEEF B) (toEEF (tqeGate τ₁ τ₂ i j hij B)) := by
  set B' := targetConjugate τ₂ j (controlConjugate τ₁ i B)
  have hB' := (EquallyEntangled.of_controlConjugate τ₁ i B).trans (.of_targetConjugate τ₂ j _)
  have heq : toEEF (tqeGate τ₁ τ₂ i j hij B) = toEEF (cxGate i j hij B') := by
    simp [tqeGate_def, B']
  rw [heq]; refine coarsePFG_adj_of_cxGate i j hij hB' ?_; rw [← heq]
  exact fun hEq ↦ not_equallyEntangled_tqeGate_self τ₁ τ₂ i j hij B (toEEF_eq_iff.mp hEq.symm)

/-- On a fixed distinct pair of qubits `(i, j)`, equally entangled TQE outputs must share the
same axis types `(τ₁, τ₂)`. -/
theorem tqeGate_axis_eq_of_equallyEntangled {N : ℕ} {τ₁ τ₂ τ₁' τ₂' : PauliAxisType}
    (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N)
    (h : EquallyEntangled (tqeGate τ₁ τ₂ i j hij B) (tqeGate τ₁' τ₂' i j hij B)) :
    τ₁ = τ₁' ∧ τ₂ = τ₂' := by
  refine ⟨?_, ?_⟩
  · have hi := relSupport_eq_of_equallyEntangled (axisPauli B i τ₁) h
    by_contra hne; simp [hne] at hi
  · have hj := relSupport_eq_of_equallyEntangled (axisPauli B j τ₂) h
    by_contra hne; simp [hne] at hj

/-- The index type of the $\frac{9}{2} N(N-1)$ canonical two-qubit entangling moves on $N$
qubits. -/
abbrev TqeMove (N : ℕ) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 } × PauliAxisType × PauliAxisType

/-- Action of a canonical TQE move `m : TqeMove N` on a Pauli frame $B \in \mathcal{B}_N$. -/
def TqeMove.apply {N : ℕ} (m : TqeMove N) (B : PauliFrame N) : PauliFrame N :=
  tqeGate m.2.1 m.2.2 m.1.1.1 m.1.1.2 (ne_of_lt m.1.2) B

lemma TqeMove.apply_def {N : ℕ} (m : TqeMove N) (B : PauliFrame N) :
    m.apply B = tqeGate m.2.1 m.2.2 m.1.1.1 m.1.1.2 (ne_of_lt m.1.2) B := rfl

private lemma two_mul_card_lt_pairs (N : ℕ) :
    2 * Fintype.card { p : Fin N × Fin N // p.1 < p.2 } = N * (N - 1) := by
  let sLt : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sGt : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hGt : sGt.card = sLt.card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa [sLt, sGt] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [sLt, sGt] using hp, Prod.swap_swap p⟩)
  have hdisj : Disjoint sLt sGt := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  have hoff : sLt ∪ sGt = (Finset.univ : Finset (Fin N)).offDiag := by
    ext p; simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, lt_or_lt_iff_ne]
  have hcard := congrArg Finset.card hoff
  rw [Finset.card_union_of_disjoint hdisj, hGt, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, ← two_mul, ← Fintype.card_of_subtype sLt fun _ ↦ Finset.mem_filter_univ _]
    at hcard
  rcases N with _ | n
  · simp
  · have : (n + 1) * (n + 1) - (n + 1) = (n + 1) * n := by
      rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
    simpa [this] using hcard

private lemma even_mul_pred (N : ℕ) : Even (N * (N - 1)) :=
  ⟨Fintype.card { p : Fin N × Fin N // p.1 < p.2 }, by rw [← two_mul_card_lt_pairs, two_mul]⟩

/-- There are $\frac{9}{2} N(N-1)$ canonical TQE moves on $N$ qubits. -/
theorem card_tqeMove (N : ℕ) : Fintype.card (TqeMove N) = 9 * (N * (N - 1) / 2) := by
  have hpairs : Fintype.card { p : Fin N × Fin N // p.1 < p.2 } = N * (N - 1) / 2 := by
    have := two_mul_card_lt_pairs N; omega
  rw [Fintype.card_prod, hpairs, card_pauliAxisType_prod, mul_comm]

/-- There are `9 * Nat.choose N 2` canonical TQE moves on `N` qubits. -/
theorem card_tqeMove_eq_choose (N : ℕ) : Fintype.card (TqeMove N) = 9 * Nat.choose N 2 := by
  rw [card_tqeMove, Nat.choose_two_right]

/-- Every canonical TQE move `m` induces an edge in `coarsePFG N` from `toEEF B` to
`toEEF (m.apply B)`. -/
theorem coarsePFG_adj_tqeMove {N : ℕ} (B : PauliFrame N) (m : TqeMove N) :
    (coarsePFG N).Adj (toEEF B) (toEEF (m.apply B)) :=
  coarsePFG_adj_tqeGate m.2.1 m.2.2 m.1.1.1 m.1.1.2 (ne_of_lt m.1.2) B

/-- Distinct canonical TQE moves from $B$ land in distinct EEFs. -/
theorem tqeMove_eq_of_equallyEntangled {N : ℕ} (B : PauliFrame N) {m₁ m₂ : TqeMove N}
    (h : EquallyEntangled (m₁.apply B) (m₂.apply B)) : m₁ = m₂ := by
  rcases m₁ with ⟨⟨⟨i₁, j₁⟩, hij₁⟩, τ₁, τ₂⟩; rcases m₂ with ⟨⟨⟨i₂, j₂⟩, hij₂⟩, τ₁', τ₂'⟩
  rw [TqeMove.apply_def, TqeMove.apply_def] at h
  have hne₁ : i₁ ≠ j₁ := ne_of_lt hij₁; have hne₂ : i₂ ≠ j₂ := ne_of_lt hij₂
  have hmem : ∀ (u v : Fin N) (huv : u ≠ v) (α₁ α₂ : PauliAxisType) (k : Fin N),
      (∃ τ, relSupport (axisPauli B k τ) (tqeGate α₁ α₂ u v huv B) = 2) ↔ (k = u ∨ k = v) := by
    intro u v huv α₁ α₂ k; by_cases hku : k = u
    · subst k; refine iff_of_true ⟨if α₁ = .X then .Z else .X, ?_⟩ (.inl rfl)
      rw [relSupport_axisPauli_tqeGate_left]; cases α₁ <;> decide
    · by_cases hkv : k = v
      · subst k; refine iff_of_true ⟨if α₂ = .X then .Z else .X, ?_⟩ (.inr rfl)
        rw [relSupport_axisPauli_tqeGate_right]; cases α₂ <;> decide
      · simp [hku, hkv, relSupport_axisPauli_tqeGate_of_ne α₁ α₂ u v huv B hku hkv]
  have hset : ∀ k : Fin N, (k = i₁ ∨ k = j₁) ↔ (k = i₂ ∨ k = j₂) := fun k ↦ by
    rw [← hmem i₁ j₁ hne₁ τ₁ τ₂ k, ← hmem i₂ j₂ hne₂ τ₁' τ₂' k]
    exact exists_congr fun τ ↦ by rw [relSupport_eq_of_equallyEntangled (axisPauli B k τ) h]
  have hij_eq : i₁ = i₂ ∧ j₁ = j₂ := by
    rcases (hset i₁).mp (.inl rfl) with rfl | rfl <;>
      rcases (hset j₁).mp (.inr rfl) with rfl | rfl
    · exact False.elim (lt_irrefl _ hij₁)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (lt_asymm hij₁ hij₂)
    · exact False.elim (lt_irrefl _ hij₁)
  rcases hij_eq with ⟨rfl, rfl⟩
  rcases tqeGate_axis_eq_of_equallyEntangled i₁ j₁ hne₁ B h with ⟨rfl, rfl⟩; rfl

private lemma pauliFrame_ext_axisPauli {N : ℕ} {B₁ B₂ : PauliFrame N}
    (h : ∀ (m : Fin N) (τ : PauliAxisType), axisPauli B₁ m τ = axisPauli B₂ m τ) : B₁ = B₂ :=
  PauliFrame.ext (funext fun m ↦ h m .Z) (funext fun m ↦ h m .X)

private def PauliAxisType.swapXZ : PauliAxisType → PauliAxisType
  | .X => .Z | .Y => .Y | .Z => .X
private def PauliAxisType.swapXY : PauliAxisType → PauliAxisType
  | .X => .Y | .Y => .X | .Z => .Z

private lemma conj_tqeGate_of_axisPerm {N : ℕ} (k : Fin N) (g : PauliFrame N → PauliFrame N)
    (f : PauliAxisType → PauliAxisType) (hf : Function.Involutive f)
    (hg : ∀ (B : PauliFrame N) (m : Fin N) (τ : PauliAxisType),
      axisPauli (g B) m τ = if m = k then axisPauli B m (f τ) else axisPauli B m τ)
    (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) (A : PauliFrame N) :
    g (tqeGate τ₁ τ₂ i j hij (g A)) =
      tqeGate (if i = k then f τ₁ else τ₁) (if j = k then f τ₂ else τ₂) i j hij A := by
  have hff : ∀ α, f (f α) = α := hf
  have hf_eq : ∀ α β, f α = β ↔ α = f β := fun α β ↦
    ⟨fun h ↦ by rw [← h, hff], fun h ↦ by rw [h, hff]⟩
  refine pauliFrame_ext_axisPauli fun m τ ↦ ?_; rw [hg]
  by_cases hmi : m = i
  · subst m; by_cases hik : i = k
    · simp [hik, show j ≠ k from fun h ↦ hij (hik.trans h.symm), hg, hf_eq, hff]
    · by_cases hjk : j = k <;> simp [hik, hjk, hg]
  · by_cases hmj : m = j
    · subst m; by_cases hjk : j = k
      · simp [hjk, show i ≠ k from fun h ↦ hij (h.trans hjk.symm), hg, hf_eq, hff]
      · by_cases hik : i = k <;> simp [hjk, hik, hg]
    · rw [axisPauli_tqeGate_of_ne _ _ i j hij A hmi hmj]
      by_cases hmk : m = k
      · subst m
        simp only [↓reduceIte, axisPauli_tqeGate_of_ne _ _ i j hij (g A) hmi hmj, hg, hff]
      · simp only [hmk, ↓reduceIte, axisPauli_tqeGate_of_ne _ _ i j hij (g A) hmi hmj, hg]

private lemma hGate_tqeGate_hGate {N : ℕ} (k : Fin N) (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (A : PauliFrame N) :
    hGate k (tqeGate τ₁ τ₂ i j hij (hGate k A)) =
      tqeGate (if i = k then τ₁.swapXZ else τ₁) (if j = k then τ₂.swapXZ else τ₂) i j hij A :=
  conj_tqeGate_of_axisPerm k (hGate k) PauliAxisType.swapXZ (fun τ ↦ by cases τ <;> rfl)
    (fun B m τ ↦ by
      by_cases hmk : m = k; · subst m; cases τ <;> simp [PauliAxisType.swapXZ, add_comm]
      · cases τ <;> simp [hmk]) τ₁ τ₂ i j hij A

private lemma pGate_tqeGate_pGate {N : ℕ} (k : Fin N) (τ₁ τ₂ : PauliAxisType) (i j : Fin N)
    (hij : i ≠ j) (A : PauliFrame N) :
    pGate k (tqeGate τ₁ τ₂ i j hij (pGate k A)) =
      tqeGate (if i = k then τ₁.swapXY else τ₁) (if j = k then τ₂.swapXY else τ₂) i j hij A :=
  conj_tqeGate_of_axisPerm k (pGate k) PauliAxisType.swapXY (fun τ ↦ by cases τ <;> rfl)
    (fun B m τ ↦ by
      by_cases hmk : m = k; · subst m; cases τ <;> simp [PauliAxisType.swapXY]
      · cases τ <;> simp [hmk]) τ₁ τ₂ i j hij A

private lemma swapGate_tqeGate_swapGate {N : ℕ} (u v : Fin N) (τ₁ τ₂ : PauliAxisType)
    (i j : Fin N) (hij : i ≠ j) (A : PauliFrame N) :
    swapGate u v (tqeGate τ₁ τ₂ i j hij (swapGate u v A)) =
      tqeGate τ₁ τ₂ (Equiv.swap u v i) (Equiv.swap u v j)
        ((Equiv.swap u v).injective.ne hij) A := by
  let σ := Equiv.swap u v
  have haxis : ∀ (B : PauliFrame N) (x : Fin N) (τ : PauliAxisType),
      axisPauli (swapGate u v B) x τ = axisPauli B (σ x) τ := fun _ _ τ ↦ by cases τ <;> rfl
  refine pauliFrame_ext_axisPauli fun m τ ↦ ?_; rw [haxis]
  by_cases hmi : m = σ i; · subst m; simp [σ, haxis]
  · have hmi' : σ m ≠ i := fun h ↦ hmi (by simpa [σ] using congrArg σ h)
    by_cases hmj : m = σ j; · subst m; simp [σ, haxis]
    · have hmj' : σ m ≠ j := fun h ↦ hmj (by simpa [σ] using congrArg σ h)
      rw [axisPauli_tqeGate_of_ne _ _ _ _ _ _ hmi' hmj', haxis, Equiv.swap_apply_self,
        axisPauli_tqeGate_of_ne _ _ _ _ _ _ hmi hmj]

private lemma nonEntanglingStep_symm {N : ℕ} {A C : PauliFrame N}
    (h : NonEntanglingStep C A) : NonEntanglingStep A C := by
  rcases h with ⟨k, C⟩ | ⟨k, C⟩ | ⟨u, v, C⟩
  · simpa using NonEntanglingStep.h k (hGate k C)
  · simpa using NonEntanglingStep.p k (pGate k C)
  · simpa using NonEntanglingStep.swap u v (swapGate u v C)

private lemma exists_tqeGate_step {N : ℕ} {A C : PauliFrame N} (h : NonEntanglingStep A C)
    (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j) :
    ∃ (τ₁' τ₂' : PauliAxisType) (u v : Fin N) (huv : u ≠ v),
      EquallyEntangled (tqeGate τ₁ τ₂ i j hij A) (tqeGate τ₁' τ₂' u v huv C) := by
  rcases h with ⟨k, A⟩ | ⟨k, A⟩ | ⟨u, v, A⟩
  · refine ⟨if i = k then τ₁.swapXZ else τ₁, if j = k then τ₂.swapXZ else τ₂, i, j, hij, ?_⟩
    rw [← hGate_tqeGate_hGate k τ₁ τ₂ i j hij (hGate k A), hGate_hGate]; exact .of_hGate k _
  · refine ⟨if i = k then τ₁.swapXY else τ₁, if j = k then τ₂.swapXY else τ₂, i, j, hij, ?_⟩
    rw [← pGate_tqeGate_pGate k τ₁ τ₂ i j hij (pGate k A), pGate_pGate]; exact .of_pGate k _
  · refine ⟨τ₁, τ₂, Equiv.swap u v i, Equiv.swap u v j, (Equiv.swap u v).injective.ne hij, ?_⟩
    rw [← swapGate_tqeGate_swapGate u v τ₁ τ₂ i j hij (swapGate u v A), swapGate_swapGate]
    exact .of_swapGate u v _

private lemma exists_tqeGate_of_equallyEntangled_both {N : ℕ} {B₁ B₂ : PauliFrame N}
    (h : EquallyEntangled B₁ B₂) :
    (∀ (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j),
      ∃ (τ₁' τ₂' : PauliAxisType) (u v : Fin N) (huv : u ≠ v),
        EquallyEntangled (tqeGate τ₁ τ₂ i j hij B₁) (tqeGate τ₁' τ₂' u v huv B₂)) ∧
    (∀ (τ₁ τ₂ : PauliAxisType) (i j : Fin N) (hij : i ≠ j),
      ∃ (τ₁' τ₂' : PauliAxisType) (u v : Fin N) (huv : u ≠ v),
        EquallyEntangled (tqeGate τ₁ τ₂ i j hij B₂) (tqeGate τ₁' τ₂' u v huv B₁)) := by
  induction h with
  | rel _ _ hstep =>
    exact ⟨exists_tqeGate_step hstep, exists_tqeGate_step (nonEntanglingStep_symm hstep)⟩
  | refl _ => exact ⟨fun τ₁ τ₂ i j hij ↦ ⟨τ₁, τ₂, i, j, hij, .refl _⟩,
      fun τ₁ τ₂ i j hij ↦ ⟨τ₁, τ₂, i, j, hij, .refl _⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun τ₁ τ₂ i j hij ↦ ?_, fun τ₁ τ₂ i j hij ↦ ?_⟩
    · rcases ih₁.1 τ₁ τ₂ i j hij with ⟨α₁, α₂, u, v, huv, h₁⟩
      rcases ih₂.1 α₁ α₂ u v huv with ⟨β₁, β₂, w, z, hwz, h₂⟩
      exact ⟨β₁, β₂, w, z, hwz, h₁.trans h₂⟩
    · rcases ih₂.2 τ₁ τ₂ i j hij with ⟨α₁, α₂, u, v, huv, h₂⟩
      rcases ih₁.2 α₁ α₂ u v huv with ⟨β₁, β₂, w, z, hwz, h₁⟩
      exact ⟨β₁, β₂, w, z, hwz, h₂.trans h₁⟩

/-- Every neighbor of `[B]` in `coarsePFG N` is reached by a canonical `TqeMove N`. -/
theorem exists_tqeMove_of_coarsePFG_adj {N : ℕ} (B : PauliFrame N) {c' : EEF N}
    (hadj : (coarsePFG N).Adj (toEEF B) c') : ∃ m : TqeMove N, toEEF (m.apply B) = c' := by
  rcases (coarsePFG_adj_iff.mp hadj).2 with ⟨B₁, B₂, i, j, hij, hB₁, rfl, rfl⟩
  rcases (exists_tqeGate_of_equallyEntangled_both (toEEF_eq_iff.mp hB₁.symm)).2 .Z .X i j hij with
    ⟨τ₁, τ₂, u, v, huv, htqe⟩
  rw [tqeGate_Z_X] at htqe
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨(⟨(u, v), hlt⟩, (τ₁, τ₂)), toEEF_eq_iff.mpr htqe.symm⟩
  · refine ⟨(⟨(v, u), hgt⟩, (τ₂, τ₁)), ?_⟩
    rw [TqeMove.apply_def, tqeGate_comm τ₂ τ₁ u v huv B]; exact toEEF_eq_iff.mpr htqe.symm

/-- Canonical bijection from `TqeMove N` to `(coarsePFG N).neighborSet (toEEF B)`. -/
noncomputable def tqeMoveEquivNeighborSet {N : ℕ} (B : PauliFrame N) :
    TqeMove N ≃ (coarsePFG N).neighborSet (toEEF B) :=
  Equiv.ofBijective (fun m ↦ ⟨toEEF (m.apply B), coarsePFG_adj_tqeMove B m⟩)
    ⟨fun _ _ hm ↦ tqeMove_eq_of_equallyEntangled B (toEEF_eq_iff.mp (Subtype.mk.inj hm)),
     fun ⟨_, hc'⟩ ↦ let ⟨m, hm⟩ := exists_tqeMove_of_coarsePFG_adj B hc'; ⟨m, Subtype.ext hm⟩⟩

@[simp] lemma tqeMoveEquivNeighborSet_apply_coe {N : ℕ} (B : PauliFrame N) (m : TqeMove N) :
    ((tqeMoveEquivNeighborSet B m : (coarsePFG N).neighborSet (toEEF B)) : EEF N) =
      toEEF (m.apply B) := rfl

/-- Canonical bijection between `TqeMove N` and `(coarsePFG N).neighborSet c` for `c : EEF N`. -/
noncomputable def tqeMoveEquivNeighborSetEEF {N : ℕ} (c : EEF N) :
    TqeMove N ≃ (coarsePFG N).neighborSet c :=
  (tqeMoveEquivNeighborSet (Quotient.out c)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      have hout : toEEF (Quotient.out c) = c := Quotient.out_eq c
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, hout])

/-- `coarsePFG N` is locally finite at every vertex `c : EEF N`. -/
noncomputable instance instLocallyFiniteCoarsePFG (N : ℕ) : (coarsePFG N).LocallyFinite :=
  fun c ↦ Fintype.ofEquiv (TqeMove N) (tqeMoveEquivNeighborSetEEF c)

/-- Every vertex of `coarsePFG N` has neighbor-set cardinality $\frac{9}{2} N(N-1)$. -/
theorem natCard_neighborSet_coarsePFG {N : ℕ} (c : EEF N) :
    Nat.card ((coarsePFG N).neighborSet c) = 9 * (N * (N - 1) / 2) := by
  rw [← Nat.card_congr (tqeMoveEquivNeighborSetEEF c), Nat.card_eq_fintype_card, card_tqeMove]

/-- Exact coordination number of $[\mathrm{PFG}_N]$:
`(coarsePFG N).degree c = 9 * (N * (N - 1) / 2)`. -/
theorem degree_coarsePFG {N : ℕ} (c : EEF N) :
    (coarsePFG N).degree c = 9 * (N * (N - 1) / 2) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_coarsePFG]

/-- Exact coordination number of $[\mathrm{PFG}_N]$ written in binomial form:
`(coarsePFG N).degree c = 9 * Nat.choose N 2`. -/
theorem degree_coarsePFG_eq_choose {N : ℕ} (c : EEF N) :
    (coarsePFG N).degree c = 9 * Nat.choose N 2 := by
  rw [degree_coarsePFG, Nat.choose_two_right]

/-- `coarsePFG N` is a regular graph of degree `9 * (N * (N - 1) / 2)`. -/
theorem isRegularOfDegree_coarsePFG (N : ℕ) :
    (coarsePFG N).IsRegularOfDegree (9 * (N * (N - 1) / 2)) := degree_coarsePFG

end Papers.arxiv_2103_08602
