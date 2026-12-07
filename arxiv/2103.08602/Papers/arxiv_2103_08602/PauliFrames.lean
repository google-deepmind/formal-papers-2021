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

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Papers.arxiv_2103_08602.PauliSpace
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.LinearAlgebra.StdBasis

/-!
# Pauli Frames $\mathcal{B}_N$, Symplectic Automorphisms, and Signed Frames

This module formalizes Pauli frames $\mathcal{B}_N$, the origin frame $B_0$, symplectic basis
expansion, the free and transitive action of $\mathrm{Sp}(2N, \mathbb{F}_2)$ on $\mathcal{B}_N$
(via `LinearMap.BilinForm.isometryGroup` and `Matrix.symplecticGroup`), and signed Pauli frames
with their unique residual Pauli operators.

## Main declarations

- `Papers.«arxiv-2103.08602».PauliFrame`, `Papers.«arxiv-2103.08602».originFrame`,
  `Papers.«arxiv-2103.08602».PauliFrame.Mem`, `Papers.«arxiv-2103.08602».PauliFrame.toBasis`,
  `Papers.«arxiv-2103.08602».pauli_eq_sum_frame_expansion`
- `Papers.«arxiv-2103.08602».SymplecticAut`,
  `Papers.«arxiv-2103.08602».symplecticAutEquivMatrixSymplecticGroup`,
  `Papers.«arxiv-2103.08602».existsUnique_symplecticAut_smul_eq`,
  `Papers.«arxiv-2103.08602».frameEquivSymplecticAut`
- `Papers.«arxiv-2103.08602».SignedPauliFrame`, `Papers.«arxiv-2103.08602».residualPauli`,
  `Papers.«arxiv-2103.08602».existsUnique_symplecticForm_eq_signs`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.1, Eqs. (5)–(8) (lines 177–213): `PauliFrame`, `originFrame`, `PauliFrame.toBasis`,
    `pauli_eq_sum_frame_expansion`
  - Section 3.1, Eqs. (9), (11) and lines 244–245: `SymplecticAut`,
    `symplecticAutEquivMatrixSymplecticGroup`, `existsUnique_symplecticAut_smul_eq`,
    `frameEquivSymplecticAut`
  - Section 3.1, Eqs. (12)–(13) (lines 246–259): `SignedPauliFrame`, `residualPauli`,
    `symplecticForm_s_residualPauli`, `symplecticForm_sTilde_residualPauli`,
    `existsUnique_symplecticForm_eq_signs`
  - Section 3.3, line 316: `PauliFrame.Mem`
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

/-! ### 1. Pauli Frames $\mathcal{B}_N$, Origin Frame $B_0$, and Symplectic Expansion -/

/-- An $N$-qubit Pauli frame $B = \{(s_i, \tilde{s}_i)\}_{0 \le i < N} \in \mathcal{B}_N$ consisting
of $N$ stabilizer operators $s_i \in \mathcal{P}_N$ and $N$ destabilizer operators
$\tilde{s}_i \in \mathcal{P}_N$ satisfying the canonical symplectic pairing relations. -/
@[ext]
structure PauliFrame (N : ℕ) where
  /-- The stabilizer (left-column) operators $s_i \in \mathcal{P}_N$. -/
  s : Fin N → PauliSpace N
  /-- The destabilizer (right-column) operators $\tilde{s}_i \in \mathcal{P}_N$. -/
  sTilde : Fin N → PauliSpace N
  /-- Mutual commutation of stabilizers: $\lambda(s_i, s_j) = 0$. -/
  symplectic_s_s : ∀ i j : Fin N, symplecticForm (s i) (s j) = 0
  /-- Mutual commutation of destabilizers: $\lambda(\tilde{s}_i, \tilde{s}_j) = 0$. -/
  symplectic_sTilde_sTilde : ∀ i j : Fin N, symplecticForm (sTilde i) (sTilde j) = 0
  /-- Canonical pairing of stabilizers and destabilizers:
  $\lambda(s_i, \tilde{s}_j) = \delta_{ij}$. -/
  symplectic_s_sTilde : ∀ i j : Fin N, symplecticForm (s i) (sTilde j) = if i = j then 1 else 0

@[simp]
lemma PauliFrame.symplectic_s_s_apply {N : ℕ} (B : PauliFrame N) (i j : Fin N) :
    symplecticForm (B.s i) (B.s j) = 0 :=
  B.symplectic_s_s i j

@[simp]
lemma PauliFrame.symplectic_sTilde_sTilde_apply {N : ℕ} (B : PauliFrame N) (i j : Fin N) :
    symplecticForm (B.sTilde i) (B.sTilde j) = 0 :=
  B.symplectic_sTilde_sTilde i j

@[simp]
lemma PauliFrame.symplectic_s_sTilde_apply {N : ℕ} (B : PauliFrame N) (i j : Fin N) :
    symplecticForm (B.s i) (B.sTilde j) = if i = j then 1 else 0 :=
  B.symplectic_s_sTilde i j


/-- Canonical equivalence between `PauliFrame N` and the subtype of pairs of $N$-tuples in
$\mathcal{P}_N$ satisfying the symplectic frame axioms. -/
def pauliFrameEquivSubtype (N : ℕ) :
    PauliFrame N ≃
      { p : (Fin N → PauliSpace N) × (Fin N → PauliSpace N) //
        (∀ i j : Fin N, symplecticForm (p.1 i) (p.1 j) = 0) ∧
        (∀ i j : Fin N, symplecticForm (p.2 i) (p.2 j) = 0) ∧
        (∀ i j : Fin N, symplecticForm (p.1 i) (p.2 j) = if i = j then 1 else 0) } where
  toFun B := ⟨(B.s, B.sTilde), B.symplectic_s_s, B.symplectic_sTilde_sTilde, B.symplectic_s_sTilde⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `PauliFrame N` via its stabilizer and destabilizer components. -/
instance {N : ℕ} : DecidableEq (PauliFrame N) :=
  Function.Injective.decidableEq (f := fun B : PauliFrame N ↦ (B.s, B.sTilde)) fun _ _ h ↦
    PauliFrame.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

/-- Finite enumeration of `PauliFrame N` induced from `pauliFrameEquivSubtype N`. -/
instance {N : ℕ} : Fintype (PauliFrame N) :=
  Fintype.ofEquiv _ (pauliFrameEquivSubtype N).symm

/-- Canonical pairing of destabilizers with stabilizers:
$\lambda(\tilde{s}_i, s_j) = \delta_{ij}$. -/
@[simp]
lemma symplectic_sTilde_s {N : ℕ} (B : PauliFrame N) (i j : Fin N) :
    symplecticForm (B.sTilde i) (B.s j) = if i = j then 1 else 0 := by
  rw [symplecticForm_comm, B.symplectic_s_sTilde]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Every stabilizer operator $s_i$ in a Pauli frame $B$ is nonzero. -/
lemma s_ne_zero {N : ℕ} (B : PauliFrame N) (i : Fin N) : B.s i ≠ 0 := by
  intro h
  have hi := B.symplectic_s_sTilde i i
  simp [h] at hi

/-- Every destabilizer operator $\tilde{s}_i$ in a Pauli frame $B$ is nonzero. -/
lemma sTilde_ne_zero {N : ℕ} (B : PauliFrame N) (i : Fin N) : B.sTilde i ≠ 0 := by
  intro h
  have hi := B.symplectic_s_sTilde i i
  simp [h] at hi

/-- No stabilizer operator $s_i$ coincides with any destabilizer operator $\tilde{s}_j$ in a Pauli
frame $B$. -/
lemma s_ne_sTilde {N : ℕ} (B : PauliFrame N) (i j : Fin N) : B.s i ≠ B.sTilde j := by
  intro h
  have hi := B.symplectic_s_sTilde i i
  rw [h, B.symplectic_sTilde_sTilde] at hi
  simp at hi

/-- The stabilizer tuple $i \mapsto s_i$ of any Pauli frame $B$ is injective. -/
lemma s_injective {N : ℕ} (B : PauliFrame N) : Function.Injective B.s := by
  intro i j hij
  have hi := B.symplectic_s_sTilde i j
  rw [hij, B.symplectic_s_sTilde j j] at hi
  by_contra hne
  simp [hne] at hi

/-- The destabilizer tuple $i \mapsto \tilde{s}_i$ of any Pauli frame $B$ is injective. -/
lemma sTilde_injective {N : ℕ} (B : PauliFrame N) : Function.Injective B.sTilde := by
  intro i j hij
  have hi := B.symplectic_s_sTilde j i
  rw [hij, B.symplectic_s_sTilde j j] at hi
  by_contra hne
  simp [Ne.symm hne] at hi

/-- Membership of a Pauli operator $p \in \mathcal{P}_N$ in a Pauli frame $B \in \mathcal{B}_N$,
holding when $p$ occurs as a stabilizer $s_i$ or destabilizer $\tilde{s}_i$ of $B$. -/
def PauliFrame.Mem {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) : Prop :=
  (∃ i : Fin N, B.s i = p) ∨ (∃ i : Fin N, B.sTilde i = p)

/-- Definitional expansion of `PauliFrame.Mem`. -/
lemma PauliFrame.mem_iff {N : ℕ} (p : PauliSpace N) (B : PauliFrame N) :
    B.Mem p ↔ (∃ i : Fin N, B.s i = p) ∨ (∃ i : Fin N, B.sTilde i = p) :=
  Iff.rfl

/-- The identity Pauli element $0 \in \mathcal{P}_N$ never belongs to any Pauli frame. -/
lemma not_mem_zero {N : ℕ} (B : PauliFrame N) : ¬ B.Mem 0 := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · exact s_ne_zero B i hi
  · exact sTilde_ne_zero B i hi

/-- The origin Pauli frame $B_0 \in \mathcal{B}_N$ with stabilizers $s_i = Z_i$ and destabilizers
$\tilde{s}_i = X_i$. -/
def originFrame (N : ℕ) : PauliFrame N where
  s := pauliZ
  sTilde := pauliX
  symplectic_s_s i j := by simp
  symplectic_sTilde_sTilde i j := by simp
  symplectic_s_sTilde i j := symplecticForm_pauliZ_pauliX i j

/-- The $i$-th stabilizer of `originFrame N` is `pauliZ i`. -/
@[simp, grind =]
lemma originFrame_s {N : ℕ} (i : Fin N) : (originFrame N).s i = pauliZ i :=
  rfl

/-- The $i$-th destabilizer of `originFrame N` is `pauliX i`. -/
@[simp, grind =]
lemma originFrame_sTilde {N : ℕ} (i : Fin N) : (originFrame N).sTilde i = pauliX i :=
  rfl

/-- The $2N$ vectors $(s_0, \dots, s_{N-1}, \tilde{s}_0, \dots, \tilde{s}_{N-1})$ of a Pauli frame
$B \in \mathcal{B}_N$ are linearly independent over $\mathbb{F}_2$. -/
theorem PauliFrame.linearIndependent {N : ℕ} (B : PauliFrame N) :
    LinearIndependent (ZMod 2) (Sum.elim B.s B.sTilde) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  cases k with
  | inl j =>
    have hpair := congrArg (symplecticForm (B.sTilde j)) hc
    rw [symplecticForm_zero_right, symplecticForm_sum_right, Fintype.sum_sum_type] at hpair
    simp only [Sum.elim_inl, Sum.elim_inr, symplecticForm_smul_right, symplectic_sTilde_s,
      B.symplectic_sTilde_sTilde, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one]
      at hpair
    simpa using hpair
  | inr j =>
    have hpair := congrArg (symplecticForm (B.s j)) hc
    rw [symplecticForm_zero_right, symplecticForm_sum_right, Fintype.sum_sum_type] at hpair
    simp only [Sum.elim_inl, Sum.elim_inr, symplecticForm_smul_right, B.symplectic_s_s,
      B.symplectic_s_sTilde, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one] at hpair
    simpa using hpair

/-- Symplectic frame basis expansion theorem: every Pauli vector $p \in \mathcal{P}_N$ expands in
any Pauli frame $B = \{(s_i, \tilde{s}_i)\}_{i=0}^{N-1}$ as
$p = \sum_{i=0}^{N-1} (\lambda(s_i, p)\,\tilde{s}_i + \lambda(\tilde{s}_i, p)\,s_i)$. -/
theorem pauli_eq_sum_frame_expansion {N : ℕ} (B : PauliFrame N) (p : PauliSpace N) :
    p = ∑ i : Fin N, (symplecticForm (B.s i) p • B.sTilde i +
      symplecticForm (B.sTilde i) p • B.s i) := by
  let coords : PauliSpace N → (Fin N ⊕ Fin N → ZMod 2) :=
    fun r ↦ Sum.elim (fun i ↦ symplecticForm (B.sTilde i) r) (fun i ↦ symplecticForm (B.s i) r)
  let recon : (Fin N ⊕ Fin N → ZMod 2) → PauliSpace N :=
    fun c ↦ ∑ i : Fin N, (c (Sum.inr i) • B.sTilde i + c (Sum.inl i) • B.s i)
  have hleft : Function.LeftInverse coords recon := by
    intro c
    ext k
    cases k with
    | inl j =>
      change symplecticForm (B.sTilde j) (recon c) = c (Sum.inl j)
      simp [recon, symplecticForm_sum_right, mul_ite]
    | inr j =>
      change symplecticForm (B.s j) (recon c) = c (Sum.inr j)
      simp [recon, symplecticForm_sum_right, mul_ite]
  have hcard : Fintype.card (Fin N ⊕ Fin N → ZMod 2) = Fintype.card (PauliSpace N) := by
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_sum, Fintype.card_fin, card_pauliSpace,
      two_mul]
  have hbij : Function.Bijective recon :=
    (Fintype.bijective_iff_injective_and_card recon).mpr ⟨hleft.injective, hcard⟩
  rcases hbij.surjective p with ⟨c, rfl⟩
  exact (congrArg recon (hleft c)).symm

/-- Every Pauli frame $B \in \mathcal{B}_N$ spans `PauliSpace N` over $\mathbb{F}_2$. -/
theorem PauliFrame.span_eq_top {N : ℕ} (B : PauliFrame N) :
    ⊤ ≤ Submodule.span (ZMod 2) (Set.range (Sum.elim B.s B.sTilde)) := by
  intro p _
  rw [pauli_eq_sum_frame_expansion B p]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)

/-- Every Pauli frame $B \in \mathcal{B}_N$ forms an $\mathbb{F}_2$-basis of `PauliSpace N` indexed
by `Fin N ⊕ Fin N`. -/
noncomputable def PauliFrame.toBasis {N : ℕ} (B : PauliFrame N) :
    Module.Basis (Fin N ⊕ Fin N) (ZMod 2) (PauliSpace N) :=
  Module.Basis.mk B.linearIndependent B.span_eq_top

/-- Evaluating `B.toBasis` on `Sum.inl i` returns the stabilizer $s_i$. -/
@[simp, grind =]
lemma toBasis_inl {N : ℕ} (B : PauliFrame N) (i : Fin N) :
    B.toBasis (Sum.inl i) = B.s i := by
  simp [PauliFrame.toBasis]

/-- Evaluating `B.toBasis` on `Sum.inr i` returns the destabilizer $\tilde{s}_i$. -/
@[simp, grind =]
lemma toBasis_inr {N : ℕ} (B : PauliFrame N) (i : Fin N) :
    B.toBasis (Sum.inr i) = B.sTilde i := by
  simp [PauliFrame.toBasis]

/-! ### 2. Symplectic Group $\mathrm{Sp}(2N, \mathbb{F}_2)$ and Free, Transitive Frame Action -/

/-- The symplectic automorphism group $\mathrm{Sp}(2N, \mathbb{F}_2)$ realized as the canonical
isometry group `(symplecticBilin N).isometryGroup` of the alternating nondegenerate bilinear form
`symplecticBilin N`. -/
abbrev SymplecticAut (N : ℕ) : Type :=
  (symplecticBilin N).isometryGroup

/-- Every symplectic automorphism $\gamma \in \mathrm{Sp}(2N, \mathbb{F}_2)$ preserves
`symplecticForm`. -/
@[simp]
lemma symplecticForm_symplecticAut {N : ℕ} (γ : SymplecticAut N) (p q : PauliSpace N) :
    symplecticForm (γ.1 p) (γ.1 q) = symplecticForm p q :=
  LinearMap.BilinForm.mem_isometryGroup_iff.mp γ.2 p q

/-- Entrywise action of a symplectic automorphism $\gamma \in \mathrm{Sp}(2N, \mathbb{F}_2)$ on a
Pauli frame $B \in \mathcal{B}_N$. -/
instance {N : ℕ} : SMul (SymplecticAut N) (PauliFrame N) where
  smul γ B :=
    { s := fun i ↦ γ.1 (B.s i)
      sTilde := fun i ↦ γ.1 (B.sTilde i)
      symplectic_s_s := fun i j ↦ by simp
      symplectic_sTilde_sTilde := fun i j ↦ by simp
      symplectic_s_sTilde := fun i j ↦ by simp }

/-- Stabilizer evaluation of the symplectic group action on `PauliFrame N`. -/
@[simp, grind =]
lemma symplecticAut_smul_s {N : ℕ} (γ : SymplecticAut N) (B : PauliFrame N) (i : Fin N) :
    (γ • B).s i = γ.1 (B.s i) :=
  rfl

/-- Destabilizer evaluation of the symplectic group action on `PauliFrame N`. -/
@[simp, grind =]
lemma symplecticAut_smul_sTilde {N : ℕ} (γ : SymplecticAut N) (B : PauliFrame N) (i : Fin N) :
    (γ • B).sTilde i = γ.1 (B.sTilde i) :=
  rfl

/-- The entrywise action of `SymplecticAut N` on `PauliFrame N` is a group action. -/
instance {N : ℕ} : MulAction (SymplecticAut N) (PauliFrame N) where
  one_smul B := by ext i <;> rfl
  mul_smul γ₁ γ₂ B := by ext i <;> rfl

/-- The Gram matrix of `symplecticBilin N` in the origin frame basis `(originFrame N).toBasis` is
the canonical symplectic matrix `Matrix.J (Fin N) (ZMod 2)`. -/
theorem toMatrix_symplecticBilin_originFrame (N : ℕ) :
    LinearMap.BilinForm.toMatrix (originFrame N).toBasis (symplecticBilin N) =
      Matrix.J (Fin N) (ZMod 2) := by
  ext u v
  rw [LinearMap.BilinForm.toMatrix_apply, symplecticBilin_apply]
  rcases u with i | i <;> rcases v with j | j
  · simp [Matrix.J]
  · simp only [toBasis_inl, originFrame_s, toBasis_inr, originFrame_sTilde,
      symplecticForm_pauliZ_pauliX, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
      Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  · simp only [toBasis_inr, originFrame_sTilde, toBasis_inl, originFrame_s,
      symplecticForm_pauliX_pauliZ, Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
  · simp [Matrix.J]

/-- Canonical group isomorphism between `(symplecticBilin N).isometryGroup` and Mathlib's
symplectic matrix group `Matrix.symplecticGroup (Fin N) (ZMod 2)` via the origin frame basis. -/
noncomputable def symplecticAutEquivMatrixSymplecticGroup (N : ℕ) :
    SymplecticAut N ≃* Matrix.symplecticGroup (Fin N) (ZMod 2) where
  toFun γ :=
    ⟨LinearMap.toMatrix (originFrame N).toBasis (originFrame N).toBasis
      (γ.1 : PauliSpace N →ₗ[ZMod 2] PauliSpace N), by
      rw [SymplecticGroup.mem_iff', ← toMatrix_symplecticBilin_originFrame N,
        ← TauCeti.BilinForm.isIsometry_iff_toMatrix (originFrame N).toBasis]
      exact LinearMap.BilinForm.mem_isometryGroup.mp γ.2⟩
  invFun A :=
    let f : PauliSpace N →ₗ[ZMod 2] PauliSpace N :=
      Matrix.toLin (originFrame N).toBasis (originFrame N).toBasis A.1
    have hf : TauCeti.BilinForm.IsIsometry (symplecticBilin N) f := by
      rw [TauCeti.BilinForm.isIsometry_iff_toMatrix (originFrame N).toBasis,
        LinearMap.toMatrix_toLin, toMatrix_symplecticBilin_originFrame N,
        ← SymplecticGroup.mem_iff']
      exact A.2
    have hdet : IsUnit (LinearMap.det f) := by
      rw [hf.det_eq_one_of_toMatrix_eq_J (originFrame N).toBasis
        (toMatrix_symplecticBilin_originFrame N)]
      exact isUnit_one
    hf.toIsometryGroupOfIsUnitDet hdet
  left_inv γ := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_inj.mp
    rw [TauCeti.BilinForm.IsIsometry.coe_toIsometryGroupOfIsUnitDet]
    exact Matrix.toLin_toMatrix (originFrame N).toBasis (originFrame N).toBasis _
  right_inv A := by
    apply Subtype.ext
    change LinearMap.toMatrix (originFrame N).toBasis (originFrame N).toBasis
      ((( _ : SymplecticAut N) : PauliSpace N ≃ₗ[ZMod 2] PauliSpace N) :
        PauliSpace N →ₗ[ZMod 2] PauliSpace N) = A.1
    rw [TauCeti.BilinForm.IsIsometry.coe_toIsometryGroupOfIsUnitDet, LinearMap.toMatrix_toLin]
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext
    exact LinearMap.toMatrix_comp (originFrame N).toBasis (originFrame N).toBasis
      (originFrame N).toBasis
      (γ₁.1 : PauliSpace N →ₗ[ZMod 2] PauliSpace N)
      (γ₂.1 : PauliSpace N →ₗ[ZMod 2] PauliSpace N)

/-- The unique symplectic automorphism mapping a Pauli frame $B_1$ to a Pauli frame $B_2$. -/
noncomputable def symplecticAutBetweenFrames {N : ℕ} (B₁ B₂ : PauliFrame N) : SymplecticAut N := by
  let e : PauliSpace N ≃ₗ[ZMod 2] PauliSpace N :=
    B₁.toBasis.equiv B₂.toBasis (Equiv.refl (Fin N ⊕ Fin N))
  have hs : ∀ i : Fin N, e (B₁.s i) = B₂.s i := fun i ↦ by
    change (B₁.toBasis.equiv B₂.toBasis (Equiv.refl _)) (B₁.s i) = B₂.s i
    rw [← toBasis_inl B₁ i, Module.Basis.equiv_apply, Equiv.refl_apply, toBasis_inl]
  have hsTilde : ∀ i : Fin N, e (B₁.sTilde i) = B₂.sTilde i := fun i ↦ by
    change (B₁.toBasis.equiv B₂.toBasis (Equiv.refl _)) (B₁.sTilde i) = B₂.sTilde i
    rw [← toBasis_inr B₁ i, Module.Basis.equiv_apply, Equiv.refl_apply, toBasis_inr]
  refine ⟨e, LinearMap.BilinForm.mem_isometryGroup_iff.mpr fun p q ↦ ?_⟩
  simp only [symplecticBilin_apply]
  conv_lhs => rw [pauli_eq_sum_frame_expansion B₁ p, pauli_eq_sum_frame_expansion B₁ q]
  conv_rhs => rw [pauli_eq_sum_frame_expansion B₁ p, pauli_eq_sum_frame_expansion B₁ q]
  simp only [map_sum, map_add, map_smul, hs, hsTilde,
    symplecticForm_sum_left, symplecticForm_add_left, symplecticForm_smul_left,
    symplecticForm_sum_right, symplecticForm_add_right, symplecticForm_smul_right,
    B₂.symplectic_s_s, B₂.symplectic_sTilde_sTilde, B₂.symplectic_s_sTilde, symplectic_sTilde_s,
    B₁.symplectic_s_s, B₁.symplectic_sTilde_sTilde, B₁.symplectic_s_sTilde]

@[simp]
lemma symplecticAutBetweenFrames_apply_s {N : ℕ} (B₁ B₂ : PauliFrame N) (i : Fin N) :
    (symplecticAutBetweenFrames B₁ B₂).1 (B₁.s i) = B₂.s i := by
  change (B₁.toBasis.equiv B₂.toBasis (Equiv.refl _)) (B₁.s i) = B₂.s i
  rw [← toBasis_inl B₁ i, Module.Basis.equiv_apply, Equiv.refl_apply, toBasis_inl]

@[simp]
lemma symplecticAutBetweenFrames_apply_sTilde {N : ℕ} (B₁ B₂ : PauliFrame N) (i : Fin N) :
    (symplecticAutBetweenFrames B₁ B₂).1 (B₁.sTilde i) = B₂.sTilde i := by
  change (B₁.toBasis.equiv B₂.toBasis (Equiv.refl _)) (B₁.sTilde i) = B₂.sTilde i
  rw [← toBasis_inr B₁ i, Module.Basis.equiv_apply, Equiv.refl_apply, toBasis_inr]

@[simp]
lemma symplecticAutBetweenFrames_smul {N : ℕ} (B₁ B₂ : PauliFrame N) :
    symplecticAutBetweenFrames B₁ B₂ • B₁ = B₂ := by
  ext i <;> simp

/-- Free and transitive action theorem: for any two Pauli frames $B_1, B_2 \in \mathcal{B}_N$,
there exists a unique symplectic automorphism $\gamma \in \mathrm{Sp}(2N, \mathbb{F}_2)$ such that
$\gamma \cdot B_1 = B_2$. -/
theorem existsUnique_symplecticAut_smul_eq {N : ℕ} (B₁ B₂ : PauliFrame N) :
    ∃! γ : SymplecticAut N, γ • B₁ = B₂ := by
  refine ⟨symplecticAutBetweenFrames B₁ B₂, symplecticAutBetweenFrames_smul B₁ B₂, ?_⟩
  intro γ hγ
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_inj.mp
  refine B₁.toBasis.ext fun k ↦ ?_
  cases k with
  | inl i =>
    have hs := congrFun (congrArg PauliFrame.s hγ) i
    simpa [toBasis_inl] using hs
  | inr i =>
    have hsTilde := congrFun (congrArg PauliFrame.sTilde hγ) i
    simpa [toBasis_inr] using hsTilde

/-- Canonical bijection between `PauliFrame N` and `SymplecticAut N` given by the orbit map
$\gamma \mapsto \gamma \cdot B_0$ at the origin frame $B_0$. -/
noncomputable def frameEquivSymplecticAut (N : ℕ) : PauliFrame N ≃ SymplecticAut N where
  toFun B := symplecticAutBetweenFrames (originFrame N) B
  invFun γ := γ • originFrame N
  left_inv B := symplecticAutBetweenFrames_smul (originFrame N) B
  right_inv γ := ((existsUnique_symplecticAut_smul_eq (originFrame N) (γ • originFrame N)).unique
    (symplecticAutBetweenFrames_smul (originFrame N) (γ • originFrame N)) rfl)

/-- Acting on `originFrame N` by `frameEquivSymplecticAut N B` yields $B$. -/
@[simp]
lemma frameEquivSymplecticAut_smul_originFrame {N : ℕ} (B : PauliFrame N) :
    frameEquivSymplecticAut N B • originFrame N = B :=
  symplecticAutBetweenFrames_smul (originFrame N) B

/-- The inverse of `frameEquivSymplecticAut N` acts on `originFrame N`. -/
@[simp, grind =]
lemma frameEquivSymplecticAut_symm_apply {N : ℕ} (γ : SymplecticAut N) :
    (frameEquivSymplecticAut N).symm γ = γ • originFrame N :=
  rfl

/-! ### 3. Signed Pauli Frames and Residual Pauli Operator -/

/-- A signed Pauli frame $\underline{B}$ consisting of an underlying Pauli frame
$B \in \mathcal{B}_N$ together with sign bits $\mathrm{sgn}(\underline{s}_i),
\mathrm{sgn}(\underline{\tilde{s}}_i) \in \mathbb{F}_2$ for each stabilizer and destabilizer. -/
@[ext]
structure SignedPauliFrame (N : ℕ) where
  /-- The underlying unsigned Pauli frame $B \in \mathcal{B}_N$. -/
  frame : PauliFrame N
  /-- Sign bits $\mathrm{sgn}(\underline{s}_i) \in \mathbb{F}_2$ of the stabilizers. -/
  signS : Fin N → ZMod 2
  /-- Sign bits $\mathrm{sgn}(\underline{\tilde{s}}_i) \in \mathbb{F}_2$ of the destabilizers. -/
  signSTilde : Fin N → ZMod 2

/-- The residual Pauli operator
$p = \sum_{i=0}^{N-1} (\mathrm{sgn}(\underline{s}_i)\,\tilde{s}_i +
\mathrm{sgn}(\underline{\tilde{s}}_i)\,s_i) \in \mathcal{P}_N$ of a signed Pauli frame
$\underline{B}$. -/
def residualPauli {N : ℕ} (B : SignedPauliFrame N) : PauliSpace N :=
  ∑ i : Fin N, (B.signS i • B.frame.sTilde i + B.signSTilde i • B.frame.s i)

/-- Definitional expansion of `residualPauli`. -/
lemma residualPauli_def {N : ℕ} (B : SignedPauliFrame N) :
    residualPauli B =
      ∑ i : Fin N, (B.signS i • B.frame.sTilde i + B.signSTilde i • B.frame.s i) :=
  rfl

/-- Symplectic pairing of the $i$-th stabilizer $s_i$ with `residualPauli B` recovers
`B.signS i`. -/
@[simp]
theorem symplecticForm_s_residualPauli {N : ℕ} (B : SignedPauliFrame N) (i : Fin N) :
    symplecticForm (B.frame.s i) (residualPauli B) = B.signS i := by
  simp [residualPauli_def, symplecticForm_sum_right, mul_ite]

/-- Symplectic pairing of the $i$-th destabilizer $\tilde{s}_i$ with `residualPauli B` recovers
`B.signSTilde i`. -/
@[simp]
theorem symplecticForm_sTilde_residualPauli {N : ℕ} (B : SignedPauliFrame N) (i : Fin N) :
    symplecticForm (B.frame.sTilde i) (residualPauli B) = B.signSTilde i := by
  simp [residualPauli_def, symplecticForm_sum_right, mul_ite]

/-- Uniqueness of the residual Pauli operator: `residualPauli B` is the unique Pauli element
$p \in \mathcal{P}_N$ whose symplectic pairings with $s_i$ and $\tilde{s}_i$ reproduce
$\mathrm{sgn}(\underline{s}_i)$ and $\mathrm{sgn}(\underline{\tilde{s}}_i)$. -/
theorem existsUnique_symplecticForm_eq_signs {N : ℕ} (B : SignedPauliFrame N) :
    ∃! p : PauliSpace N,
      (∀ i : Fin N, symplecticForm (B.frame.s i) p = B.signS i) ∧
      (∀ i : Fin N, symplecticForm (B.frame.sTilde i) p = B.signSTilde i) := by
  refine ⟨residualPauli B,
    ⟨symplecticForm_s_residualPauli B, symplecticForm_sTilde_residualPauli B⟩, ?_⟩
  rintro p ⟨hs, hsTilde⟩
  rw [pauli_eq_sum_frame_expansion B.frame p, residualPauli_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hs i, hsTilde i]

end Papers.arxiv_2103_08602
