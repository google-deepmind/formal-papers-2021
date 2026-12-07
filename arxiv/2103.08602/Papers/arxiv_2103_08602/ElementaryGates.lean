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

public import Papers.arxiv_2103_08602.PauliFrames

/-!
# Elementary Clifford Gate Actions, Forward-Backward Conjugation, and Symmetric Subgroup

This module formalizes the elementary Clifford gate actions $\mathrm{CX}_{ij}$, $\mathrm{H}_i$,
$\mathrm{P}_i$, $\mathrm{K}_i = \mathrm{H}_i \mathrm{P}_i \mathrm{H}_i$, and $\mathrm{SWAP}_{ij}$
on `PauliFrame N` and `SymplecticAut N`, their involutivity and fixed-point freeness, the
three-CNOT decomposition of $\mathrm{SWAP}_{ij}$, the embedding $S_N \hookrightarrow
\mathrm{Sp}(2N, \mathbb{F}_2)$, and the forward-backward conjugation law.

## Main declarations

- `Papers.«arxiv-2103.08602».cxGate`, `Papers.«arxiv-2103.08602».hGate`,
  `Papers.«arxiv-2103.08602».pGate`, `Papers.«arxiv-2103.08602».kGate`,
  `Papers.«arxiv-2103.08602».swapGate`
- `Papers.«arxiv-2103.08602».swapGate_eq_cxGate_comp`,
  `Papers.«arxiv-2103.08602».swapGate_eq_cxGate_comp_symm`
- `Papers.«arxiv-2103.08602».hAut`, `Papers.«arxiv-2103.08602».pAut`,
  `Papers.«arxiv-2103.08602».kAut`, `Papers.«arxiv-2103.08602».cxAut`,
  `Papers.«arxiv-2103.08602».permToSymplecticAut`
- `Papers.«arxiv-2103.08602».backward_eq_forward_conj`,
  `Papers.«arxiv-2103.08602».not_backward_eq_rev_conj_symplectic`,
  `Papers.«arxiv-2103.08602».hGate_eq_conj_hAut`, `Papers.«arxiv-2103.08602».pGate_eq_conj_pAut`,
  `Papers.«arxiv-2103.08602».kGate_eq_conj_kAut`, `Papers.«arxiv-2103.08602».cxGate_eq_conj_cxAut`,
  `Papers.«arxiv-2103.08602».closure_swap_eq_range_permToSymplecticAut`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.2, Eq. (14) (lines 264–272): `backward_eq_forward_conj`,
    `not_backward_eq_rev_conj_symplectic` (counterexample to the literal conjugation order on
    line 271; see `Papers/arxiv-2103.08602/README.md` `## Formalization Notes`),
    `hGate_eq_conj_hAut`, `pGate_eq_conj_pAut`, `kGate_eq_conj_kAut`, `cxGate_eq_conj_cxAut`
  - Section 3.2, Eqs. (15a)–(15c) (lines 273–283): `cxGate`, `hGate`, `pGate`, `kGate`
  - Section 3.2, Eq. (16) (lines 284–293): `swapGate`, `swapGate_eq_cxGate_comp`,
    `swapGate_eq_cxGate_comp_symm`, `permToSymplecticAut`,
    `closure_swap_eq_range_permToSymplecticAut`
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

/-! ### 1. Elementary Backward Gate Actions on `PauliFrame N` -/

/-- Backward action of the controlled-NOT gate $\mathrm{CX}_{ij}$ ($i \ne j$) on a Pauli frame
$B \in \mathcal{B}_N$: $s_j \mapsto s_j + s_i$ and $\tilde{s}_i \mapsto \tilde{s}_i + \tilde{s}_j$,
leaving all other frame entries unchanged. -/
def cxGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) : PauliFrame N where
  s := Function.update B.s j (B.s j + B.s i)
  sTilde := Function.update B.sTilde i (B.sTilde i + B.sTilde j)
  symplectic_s_s a b := by
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb]
  symplectic_sTilde_sTilde a b := by
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
  symplectic_s_sTilde a b := by
    by_cases ha : a = j <;> by_cases hb : b = i
    · subst ha hb
      simp only [Function.update_self, symplecticForm_add_left, symplecticForm_add_right,
        B.symplectic_s_sTilde, ↓reduceIte, hij, Ne.symm hij, zero_add, add_zero]
      exact CharTwo.add_self_eq_zero 1
    · subst ha
      have hbi : i ≠ b := Ne.symm hb
      simp [hb, hbi]
    · subst hb
      simp [ha]
    · simp [ha, hb]

/-- Stabilizer tuple of `cxGate i j hij B`. -/
@[simp, grind =]
lemma cxGate_s {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    (cxGate i j hij B).s = Function.update B.s j (B.s j + B.s i) :=
  rfl

/-- Destabilizer tuple of `cxGate i j hij B`. -/
@[simp, grind =]
lemma cxGate_sTilde {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    (cxGate i j hij B).sTilde = Function.update B.sTilde i (B.sTilde i + B.sTilde j) :=
  rfl

/-- The backward $\mathrm{CX}_{ij}$ gate action is an involution on `PauliFrame N`. -/
@[simp]
theorem cxGate_cxGate {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    cxGate i j hij (cxGate i j hij B) = B := by
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · by_cases hk : k = j
    · subst hk; simp [hij, add_assoc]
    · simp [hk]
  · by_cases hk : k = i
    · subst hk; simp [Ne.symm hij, add_assoc]
    · simp [hk]

/-- `cxGate i j hij` is involutive on `PauliFrame N`. -/
theorem cxGate_involutive {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    Function.Involutive (cxGate i j hij) :=
  cxGate_cxGate i j hij

/-- The backward $\mathrm{CX}_{ij}$ gate action has no fixed points on `PauliFrame N`. -/
theorem cxGate_ne_self {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    cxGate i j hij B ≠ B := by
  intro h
  have hj := congrFun (congrArg PauliFrame.s h) j
  simp only [cxGate_s, Function.update_self] at hj
  have hi : B.s i = 0 := by
    calc
      B.s i = B.s j + B.s j + B.s i := by rw [add_self_eq_zero, zero_add]
      _ = B.s j + (B.s j + B.s i) := by rw [add_assoc]
      _ = B.s j + B.s j := by rw [hj]
      _ = 0 := add_self_eq_zero (B.s j)
  exact s_ne_zero B i hi

/-- Backward action of the Hadamard gate $\mathrm{H}_i$ on a Pauli frame $B \in \mathcal{B}_N$,
exchanging $s_i \leftrightarrow \tilde{s}_i$ and leaving all other entries unchanged. -/
def hGate {N : ℕ} (i : Fin N) (B : PauliFrame N) : PauliFrame N where
  s := Function.update B.s i (B.sTilde i)
  sTilde := Function.update B.sTilde i (B.s i)
  symplectic_s_s a b := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp
    · subst ha; simp [hb, Ne.symm hb]
    · subst hb; simp [ha]
    · simp [ha, hb]
  symplectic_sTilde_sTilde a b := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp
    · subst ha; simp [hb, Ne.symm hb]
    · subst hb; simp [ha]
    · simp [ha, hb]
  symplectic_s_sTilde a b := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp
    · subst ha; simp [hb, Ne.symm hb]
    · subst hb; simp [ha]
    · simp [ha, hb]

/-- Stabilizer tuple of `hGate i B`. -/
@[simp, grind =]
lemma hGate_s {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (hGate i B).s = Function.update B.s i (B.sTilde i) :=
  rfl

/-- Destabilizer tuple of `hGate i B`. -/
@[simp, grind =]
lemma hGate_sTilde {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (hGate i B).sTilde = Function.update B.sTilde i (B.s i) :=
  rfl

/-- The backward Hadamard gate action $\mathrm{H}_i$ is an involution on `PauliFrame N`. -/
@[simp]
theorem hGate_hGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    hGate i (hGate i B) = B := by
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    by_cases hk : k = i <;> simp [hk]

/-- `hGate i` is involutive on `PauliFrame N`. -/
theorem hGate_involutive {N : ℕ} (i : Fin N) :
    Function.Involutive (hGate (N := N) i) :=
  hGate_hGate i

/-- The backward Hadamard gate action $\mathrm{H}_i$ has no fixed points on `PauliFrame N`. -/
theorem hGate_ne_self {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    hGate i B ≠ B := by
  intro h
  have hi := congrFun (congrArg PauliFrame.s h) i
  simp only [hGate_s, Function.update_self] at hi
  exact s_ne_sTilde B i i hi.symm

/-- Backward action of the phase gate $\mathrm{P}_i = R_Z(\pi / 2)$ on a Pauli frame
$B \in \mathcal{B}_N$: $\tilde{s}_i \mapsto s_i + \tilde{s}_i$, leaving all stabilizers and all
other destabilizers unchanged. -/
def pGate {N : ℕ} (i : Fin N) (B : PauliFrame N) : PauliFrame N where
  s := B.s
  sTilde := Function.update B.sTilde i (B.s i + B.sTilde i)
  symplectic_s_s := B.symplectic_s_s
  symplectic_sTilde_sTilde a b := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp
    · subst ha; simp [hb, Ne.symm hb]
    · subst hb; simp [ha]
    · simp [ha, hb]
  symplectic_s_sTilde a b := by
    by_cases hb : b = i
    · subst hb; simp
    · simp [hb]

/-- Stabilizer tuple of `pGate i B`. -/
@[simp, grind =]
lemma pGate_s {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (pGate i B).s = B.s :=
  rfl

/-- Destabilizer tuple of `pGate i B`. -/
@[simp, grind =]
lemma pGate_sTilde {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (pGate i B).sTilde = Function.update B.sTilde i (B.s i + B.sTilde i) :=
  rfl

/-- The backward phase gate action $\mathrm{P}_i$ is an involution on `PauliFrame N`. -/
@[simp]
theorem pGate_pGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    pGate i (pGate i B) = B := by
  refine PauliFrame.ext (funext fun _ ↦ rfl) (funext fun k ↦ ?_)
  by_cases hk : k = i
  · subst hk; simp [← add_assoc]
  · simp [hk]

/-- `pGate i` is involutive on `PauliFrame N`. -/
theorem pGate_involutive {N : ℕ} (i : Fin N) :
    Function.Involutive (pGate (N := N) i) :=
  pGate_pGate i

/-- The backward phase gate action $\mathrm{P}_i$ has no fixed points on `PauliFrame N`. -/
theorem pGate_ne_self {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    pGate i B ≠ B := by
  intro h
  have hi := congrFun (congrArg PauliFrame.sTilde h) i
  simp only [pGate_sTilde, Function.update_self, add_eq_right] at hi
  exact s_ne_zero B i hi

/-- Backward action of the two-qubit $\mathrm{SWAP}_{ij}$ gate on a Pauli frame
$B \in \mathcal{B}_N$, exchanging $(s_i, \tilde{s}_i) \leftrightarrow (s_j, \tilde{s}_j)$. -/
def swapGate {N : ℕ} (i j : Fin N) (B : PauliFrame N) : PauliFrame N where
  s := B.s ∘ Equiv.swap i j
  sTilde := B.sTilde ∘ Equiv.swap i j
  symplectic_s_s a b := by simp
  symplectic_sTilde_sTilde a b := by simp
  symplectic_s_sTilde a b := by simp [(Equiv.swap i j).injective.eq_iff]

/-- Stabilizer tuple of `swapGate i j B`. -/
@[simp, grind =]
lemma swapGate_s {N : ℕ} (i j : Fin N) (B : PauliFrame N) :
    (swapGate i j B).s = B.s ∘ Equiv.swap i j :=
  rfl

/-- Destabilizer tuple of `swapGate i j B`. -/
@[simp, grind =]
lemma swapGate_sTilde {N : ℕ} (i j : Fin N) (B : PauliFrame N) :
    (swapGate i j B).sTilde = B.sTilde ∘ Equiv.swap i j :=
  rfl

/-- The backward $\mathrm{SWAP}_{ij}$ gate action is an involution on `PauliFrame N`. -/
@[simp]
theorem swapGate_swapGate {N : ℕ} (i j : Fin N) (B : PauliFrame N) :
    swapGate i j (swapGate i j B) = B := by
  refine PauliFrame.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> simp

/-- `swapGate i j` is involutive on `PauliFrame N`. -/
theorem swapGate_involutive {N : ℕ} (i j : Fin N) :
    Function.Involutive (swapGate (N := N) i j) :=
  swapGate_swapGate i j

/-- Three-CNOT decomposition of $\mathrm{SWAP}_{ij}$: for distinct qubits $i \ne j$,
$\mathrm{SWAP}_{ij} = \mathrm{CX}_{ij} \circ \mathrm{CX}_{ji} \circ \mathrm{CX}_{ij}$. -/
theorem swapGate_eq_cxGate_comp {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    swapGate i j B = cxGate i j hij (cxGate j i hij.symm (cxGate i j hij B)) := by
  have cancel_left : ∀ a b : PauliSpace N, a + (b + a) = b := fun a b ↦ by
    rw [add_comm b a, ← add_assoc, add_self_eq_zero, zero_add]
  have cancel_right : ∀ a b : PauliSpace N, (a + b) + a = b := fun a b ↦ by
    rw [add_comm a b, add_assoc, add_self_eq_zero, add_zero]
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [swapGate_s, Function.comp_apply, cxGate_s]
    by_cases hkj : k = j
    · subst hkj
      simp [hij, Ne.symm hij, Equiv.swap_apply_right, cancel_left, cancel_right]
    · by_cases hki : k = i
      · subst hki
        simp [hij, Equiv.swap_apply_left, cancel_left]
      · simp [hkj, hki, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · simp only [swapGate_sTilde, Function.comp_apply, cxGate_sTilde]
    by_cases hki : k = i
    · subst hki
      simp [hij, Ne.symm hij, Equiv.swap_apply_left, cancel_left, cancel_right]
    · by_cases hkj : k = j
      · subst hkj
        simp [Ne.symm hij, Equiv.swap_apply_right, cancel_left]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Symmetric three-CNOT decomposition of $\mathrm{SWAP}_{ij}$:
$\mathrm{SWAP}_{ij} = \mathrm{CX}_{ji} \circ \mathrm{CX}_{ij} \circ \mathrm{CX}_{ji}$. -/
theorem swapGate_eq_cxGate_comp_symm {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    swapGate i j B = cxGate j i hij.symm (cxGate i j hij (cxGate j i hij.symm B)) := by
  have hsw : swapGate i j B = swapGate j i B := by
    ext k <;> simp [Equiv.swap_comm]
  rw [hsw, swapGate_eq_cxGate_comp j i hij.symm B]

/-- Backward action of the $\pm$-basis phase gate $\mathrm{K}_i = \mathrm{H}_i \circ \mathrm{P}_i
\circ \mathrm{H}_i$ on a Pauli frame $B \in \mathcal{B}_N$: $s_i \mapsto s_i + \tilde{s}_i$,
leaving $\tilde{s}_i$ and all other entries unchanged. -/
def kGate {N : ℕ} (i : Fin N) (B : PauliFrame N) : PauliFrame N :=
  hGate i (pGate i (hGate i B))

/-- Definitional expansion of `kGate`. -/
lemma kGate_def {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    kGate i B = hGate i (pGate i (hGate i B)) :=
  rfl

/-- Stabilizer tuple of `kGate i B`. -/
@[simp, grind =]
lemma kGate_s {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (kGate i B).s = Function.update B.s i (B.s i + B.sTilde i) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [kGate_def, add_comm]
  · simp [kGate_def, hk]

/-- Destabilizer tuple of `kGate i B`. -/
@[simp, grind =]
lemma kGate_sTilde {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    (kGate i B).sTilde = B.sTilde := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [kGate_def]
  · simp [kGate_def, hk]

/-- The backward $\mathrm{K}_i$ gate action is an involution on `PauliFrame N`. -/
@[simp]
theorem kGate_kGate {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    kGate i (kGate i B) = B := by
  simp [kGate_def]

/-- `kGate i` is involutive on `PauliFrame N`. -/
theorem kGate_involutive {N : ℕ} (i : Fin N) :
    Function.Involutive (kGate (N := N) i) :=
  kGate_kGate i

/-! ### 2. Forward Symplectic Automorphisms, Symmetric Subgroup, and Conjugation Law -/

/-- Forward symplectic automorphism in `SymplecticAut N` associated with $\mathrm{H}_i$. -/
noncomputable def hAut {N : ℕ} (i : Fin N) : SymplecticAut N :=
  symplecticAutBetweenFrames (originFrame N) (hGate i (originFrame N))

/-- Forward symplectic automorphism in `SymplecticAut N` associated with $\mathrm{P}_i$. -/
noncomputable def pAut {N : ℕ} (i : Fin N) : SymplecticAut N :=
  symplecticAutBetweenFrames (originFrame N) (pGate i (originFrame N))

/-- Forward symplectic automorphism in `SymplecticAut N` associated with $\mathrm{K}_i$. -/
noncomputable def kAut {N : ℕ} (i : Fin N) : SymplecticAut N :=
  symplecticAutBetweenFrames (originFrame N) (kGate i (originFrame N))

/-- Forward symplectic automorphism in `SymplecticAut N` associated with $\mathrm{CX}_{ij}$. -/
noncomputable def cxAut {N : ℕ} (i j : Fin N) (hij : i ≠ j) : SymplecticAut N :=
  symplecticAutBetweenFrames (originFrame N) (cxGate i j hij (originFrame N))

@[simp]
private lemma frameEquivSymplecticAut_apply_pauliZ {N : ℕ} (B : PauliFrame N) (k : Fin N) :
    (frameEquivSymplecticAut N B).1 (pauliZ k) = B.s k :=
  symplecticAutBetweenFrames_apply_s (originFrame N) B k

@[simp]
private lemma frameEquivSymplecticAut_apply_pauliX {N : ℕ} (B : PauliFrame N) (k : Fin N) :
    (frameEquivSymplecticAut N B).1 (pauliX k) = B.sTilde k :=
  symplecticAutBetweenFrames_apply_sTilde (originFrame N) B k

/-- General symplectic forward-backward conjugation law (Eq. 14 repaired): applying a backward
symplectic automorphism $\gamma$ at frame $B = \gamma_B \cdot B_0$ (producing
$(\gamma_B \gamma) \cdot B_0$) equals the forward action of the conjugate
$\gamma_B \gamma \gamma_B^{-1}$ on $B$. -/
theorem backward_eq_forward_conj {N : ℕ} (γ : SymplecticAut N) (B : PauliFrame N) :
    (frameEquivSymplecticAut N B * γ) • originFrame N =
      (frameEquivSymplecticAut N B * γ * (frameEquivSymplecticAut N B)⁻¹) • B := by
  set γB := frameEquivSymplecticAut N B
  have hB : B = γB • originFrame N := (frameEquivSymplecticAut_smul_originFrame B).symm
  conv_rhs => rw [hB]
  rw [← mul_smul]
  have hcancel : γB * γ * γB⁻¹ * γB = γB * γ := by group
  rw [hcancel]

/-- Counterexample to the reversed conjugation order on `circsynth_paper.tex:271`
($V_g^{\mathrm{backward}} = (V_B V_g V_B^\dagger)^{\mathrm{forward}}$) at the symplectic level:
for $N = 1$, $B = (\mathrm{hAut}\,0 \cdot \mathrm{pAut}\,0) \cdot B_0$ and the involutive gate
$g = \mathrm{H}_0$, the reversed conjugate $\gamma_B^{-1} \mathrm{hAut}\,0 \gamma_B$ acting
forward on $B$ disagrees with the backward action $\mathrm{hGate}\,0\,B$. -/
theorem not_backward_eq_rev_conj_symplectic :
    let B : PauliFrame 1 := (hAut (0 : Fin 1) * pAut 0) • originFrame 1
    let γB : SymplecticAut 1 := frameEquivSymplecticAut 1 B
    hGate (0 : Fin 1) B ≠ (γB⁻¹ * hAut 0 * γB) • B := by
  intro B γB heq
  have hγB : γB = hAut (0 : Fin 1) * pAut 0 :=
    (existsUnique_symplecticAut_smul_eq (originFrame 1) B).unique
      (frameEquivSymplecticAut_smul_originFrame B) rfl
  have hhZ : (hAut (0 : Fin 1)).1 (pauliZ 0) = pauliX 0 := by
    simpa [hAut] using
      symplecticAutBetweenFrames_apply_s (originFrame 1) (hGate 0 (originFrame 1)) 0
  have hhX : (hAut (0 : Fin 1)).1 (pauliX 0) = pauliZ 0 := by
    simpa [hAut] using
      symplecticAutBetweenFrames_apply_sTilde (originFrame 1) (hGate 0 (originFrame 1)) 0
  have hpZ : (pAut (0 : Fin 1)).1 (pauliZ 0) = pauliZ 0 := by
    simpa [pAut] using
      symplecticAutBetweenFrames_apply_s (originFrame 1) (pGate 0 (originFrame 1)) 0
  have hpX : (pAut (0 : Fin 1)).1 (pauliX 0) = pauliZ 0 + pauliX 0 := by
    simpa [pAut] using
      symplecticAutBetweenFrames_apply_sTilde (originFrame 1) (pGate 0 (originFrame 1)) 0
  have hγZ : γB.1 (pauliZ 0) = pauliX 0 := by
    rw [hγB]
    change (hAut 0).1 ((pAut 0).1 (pauliZ 0)) = pauliX 0
    rw [hpZ, hhZ]
  have hγX : γB.1 (pauliX 0) = pauliZ 0 + pauliX 0 := by
    rw [hγB]
    change (hAut 0).1 ((pAut 0).1 (pauliX 0)) = pauliZ 0 + pauliX 0
    rw [hpX, map_add, hhZ, hhX, add_comm]
  have hγinvY : γB⁻¹.1 (pauliZ 0 + pauliX 0) = pauliX 0 := by
    have h1 := congrArg γB⁻¹.1 hγX
    simpa using h1.symm
  have hlhs : (hGate (0 : Fin 1) B).s 0 = pauliZ 0 + pauliX 0 := by
    simp [B, hGate, ← hγB, hγX]
  have hrhs : ((γB⁻¹ * hAut 0 * γB) • B).s 0 = pauliX 0 := by
    have hB : B = γB • originFrame 1 := (frameEquivSymplecticAut_smul_originFrame B).symm
    have hmul : ((γB⁻¹ * hAut 0 * γB) • B).s 0 =
        γB⁻¹.1 ((hAut 0).1 (γB.1 (γB.1 (pauliZ 0)))) := by
      rw [hB, ← mul_smul]; rfl
    rw [hmul, hγZ, hγX, map_add, hhZ, hhX, add_comm, hγinvY]
  have hs0 : (hGate (0 : Fin 1) B).s 0 = ((γB⁻¹ * hAut 0 * γB) • B).s 0 :=
    congrArg (fun F : PauliFrame 1 ↦ F.s 0) heq
  rw [hlhs, hrhs] at hs0
  have hfst := congrFun (congrArg Prod.fst hs0) 0
  simp at hfst

/-- Forward-backward conjugation law for $\mathrm{H}_i$: the backward action `hGate i B` equals
the conjugate of the forward automorphism `hAut i` by `frameEquivSymplecticAut N B`. -/
theorem hGate_eq_conj_hAut {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    hGate i B =
      (frameEquivSymplecticAut N B * hAut i * (frameEquivSymplecticAut N B)⁻¹) • B := by
  set γ := frameEquivSymplecticAut N B
  have hB : B = γ • originFrame N := (frameEquivSymplecticAut_smul_originFrame B).symm
  conv_rhs => rw [hB]
  rw [← mul_smul]
  have hcancel : γ * hAut i * γ⁻¹ * γ = γ * hAut i := by group
  rw [hcancel, mul_smul]
  have hh : hAut i • originFrame N = hGate i (originFrame N) :=
    symplecticAutBetweenFrames_smul (originFrame N) (hGate i (originFrame N))
  rw [hh]
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    by_cases hk : k = i <;> simp [hk, γ]

/-- Forward-backward conjugation law for $\mathrm{P}_i$: the backward action `pGate i B` equals
the conjugate of the forward automorphism `pAut i` by `frameEquivSymplecticAut N B`. -/
theorem pGate_eq_conj_pAut {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    pGate i B =
      (frameEquivSymplecticAut N B * pAut i * (frameEquivSymplecticAut N B)⁻¹) • B := by
  set γ := frameEquivSymplecticAut N B
  have hB : B = γ • originFrame N := (frameEquivSymplecticAut_smul_originFrame B).symm
  conv_rhs => rw [hB]
  rw [← mul_smul]
  have hcancel : γ * pAut i * γ⁻¹ * γ = γ * pAut i := by group
  rw [hcancel, mul_smul]
  have hp : pAut i • originFrame N = pGate i (originFrame N) :=
    symplecticAutBetweenFrames_smul (originFrame N) (pGate i (originFrame N))
  rw [hp]
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    by_cases hk : k = i <;> simp [hk, γ]

/-- Forward-backward conjugation law for $\mathrm{K}_i = \mathrm{H}_i \mathrm{P}_i \mathrm{H}_i$:
the backward action `kGate i B` equals the conjugate of `kAut i` by
`frameEquivSymplecticAut N B`. -/
theorem kGate_eq_conj_kAut {N : ℕ} (i : Fin N) (B : PauliFrame N) :
    kGate i B =
      (frameEquivSymplecticAut N B * kAut i * (frameEquivSymplecticAut N B)⁻¹) • B := by
  rw [← backward_eq_forward_conj (kAut i) B, mul_smul]
  have hk : kAut i • originFrame N = kGate i (originFrame N) :=
    symplecticAutBetweenFrames_smul (originFrame N) (kGate i (originFrame N))
  rw [hk]
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    by_cases hki : k = i <;> simp [hki]

/-- Forward-backward conjugation law for $\mathrm{CX}_{ij}$: the backward action
`cxGate i j hij B` equals the conjugate of `cxAut i j hij` by `frameEquivSymplecticAut N B`. -/
theorem cxGate_eq_conj_cxAut {N : ℕ} (i j : Fin N) (hij : i ≠ j) (B : PauliFrame N) :
    cxGate i j hij B =
      (frameEquivSymplecticAut N B * cxAut i j hij * (frameEquivSymplecticAut N B)⁻¹) • B := by
  set γ := frameEquivSymplecticAut N B
  have hB : B = γ • originFrame N := (frameEquivSymplecticAut_smul_originFrame B).symm
  conv_rhs => rw [hB]
  rw [← mul_smul]
  have hcancel : γ * cxAut i j hij * γ⁻¹ * γ = γ * cxAut i j hij := by group
  rw [hcancel, mul_smul]
  have hcx : cxAut i j hij • originFrame N = cxGate i j hij (originFrame N) :=
    symplecticAutBetweenFrames_smul (originFrame N) (cxGate i j hij (originFrame N))
  rw [hcx]
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [hki, hkj, hij, Ne.symm hij, γ]

/-- Qubit-permutation linear equivalence on `PauliSpace N` induced by $\sigma \in S_N$. -/
def permPauliEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    PauliSpace N ≃ₗ[ZMod 2] PauliSpace N where
  toFun p := (p.1 ∘ σ.symm, p.2 ∘ σ.symm)
  invFun p := (p.1 ∘ σ, p.2 ∘ σ)
  left_inv p := by ext i <;> simp
  right_inv p := by ext i <;> simp
  map_add' p q := rfl
  map_smul' c p := rfl

/-- Evaluating `permPauliEquiv σ` on `p : PauliSpace N`. -/
@[simp, grind =]
lemma permPauliEquiv_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : PauliSpace N) :
    permPauliEquiv σ p = (p.1 ∘ σ.symm, p.2 ∘ σ.symm) :=
  rfl

/-- Group homomorphism embedding the symmetric group $S_N$ into `SymplecticAut N` by permuting
qubit indices. -/
def permToSymplecticAut (N : ℕ) : Equiv.Perm (Fin N) →* SymplecticAut N where
  toFun σ :=
    ⟨permPauliEquiv σ, LinearMap.BilinForm.mem_isometryGroup_iff.mpr fun p q ↦ by
      simp only [symplecticBilin_apply, symplecticForm_def, permPauliEquiv_apply,
        Function.comp_apply]
      exact Equiv.sum_comp σ.symm fun k ↦ p.1 k * q.2 k + p.2 k * q.1 k⟩
  map_one' := by
    apply Subtype.ext
    ext p i <;> rfl
  map_mul' σ₁ σ₂ := by
    apply Subtype.ext
    ext p i <;> rfl

/-- Acting on `originFrame N` by `permToSymplecticAut N (Equiv.swap i j)` agrees with
`swapGate i j (originFrame N)`. -/
@[simp]
theorem permToSymplecticAut_swap_smul_originFrame {N : ℕ} (i j : Fin N) :
    permToSymplecticAut N (Equiv.swap i j) • originFrame N =
      swapGate i j (originFrame N) := by
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    ext x <;>
    simp [permToSymplecticAut, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- Forward-backward conjugation law for $\mathrm{SWAP}_{ij}$: the backward action
`swapGate i j B` equals the conjugate of `permToSymplecticAut N (Equiv.swap i j)` by
`frameEquivSymplecticAut N B`. -/
theorem swapGate_eq_conj_permToSymplecticAut {N : ℕ} (i j : Fin N) (B : PauliFrame N) :
    swapGate i j B =
      (frameEquivSymplecticAut N B * permToSymplecticAut N (Equiv.swap i j) *
        (frameEquivSymplecticAut N B)⁻¹) • B := by
  set γ := frameEquivSymplecticAut N B
  have hB : B = γ • originFrame N := (frameEquivSymplecticAut_smul_originFrame B).symm
  conv_rhs => rw [hB]
  rw [← mul_smul]
  have hcancel :
      γ * permToSymplecticAut N (Equiv.swap i j) * γ⁻¹ * γ =
        γ * permToSymplecticAut N (Equiv.swap i j) := by
    group
  rw [hcancel, mul_smul, permToSymplecticAut_swap_smul_originFrame]
  refine PauliFrame.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> simp [γ]

/-- The symmetric group embedding `permToSymplecticAut N` into `SymplecticAut N` is injective. -/
theorem permToSymplecticAut_injective (N : ℕ) :
    Function.Injective (permToSymplecticAut N) := by
  intro σ₁ σ₂ h
  apply Equiv.ext
  intro i
  have h1 : (permToSymplecticAut N σ₁).1 (pauliZ i) =
      (permToSymplecticAut N σ₂).1 (pauliZ i) := by
    rw [h]
  have heval : (permPauliEquiv σ₁ (pauliZ i)).1 (σ₁ i) =
      (permPauliEquiv σ₂ (pauliZ i)).1 (σ₁ i) :=
    congrFun (congrArg Prod.fst h1) (σ₁ i)
  simp only [permPauliEquiv_apply, pauliZ_fst, Function.comp_apply,
    Equiv.symm_apply_apply, Pi.single_eq_same] at heval
  by_contra hne
  have hzero : (Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) (σ₂.symm (σ₁ i)) = 0 :=
    Pi.single_eq_of_ne (fun hsymm ↦ hne ((Equiv.symm_apply_eq σ₂).mp hsymm)) _
  rw [hzero] at heval
  exact one_ne_zero heval

/-- Qubit swaps $\mathrm{SWAP}_{ij}$ generate the symmetric subgroup
$S_N \hookrightarrow \mathrm{Sp}(2N, \mathbb{F}_2)$ (`circsynth_paper.tex:292`). -/
theorem closure_swap_eq_range_permToSymplecticAut (N : ℕ) :
    Subgroup.closure
        {γ : SymplecticAut N | ∃ i j : Fin N, γ = permToSymplecticAut N (Equiv.swap i j)} =
      (permToSymplecticAut N).range := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, j, rfl⟩
    exact ⟨Equiv.swap i j, rfl⟩
  · rintro _ ⟨σ, rfl⟩
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · rw [map_one]
      exact Subgroup.one_mem _
    · intro τ i j _ hτ
      rw [map_mul]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, j, rfl⟩) hτ

end Papers.arxiv_2103_08602
