module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Forman Discrete Morse Foundations and Cubical Neighborhoods

This module formalizes the foundational cubical discrete Morse theory and neighborhood
operations from Lenseth and Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn
geometric parallelization"*, `arXiv:2111.09295v2` (Notation `QWRC`, Definition `Adj`, Definition
`klocal`, and the cubical Forman correspondence between acyclic discrete vector fields and discrete
Morse functions).

## Main declarations

- **Codimension-`1` cell pairs and discrete vector fields**:
  `CubicalCellPair`, `CubicalDiscreteVectorField`, `CubicalDiscreteVectorField.VStep`, and
  `CubicalDiscreteVectorField.IsAcyclic`.
- **Discrete Morse functions and Forman's theorem**:
  `CubicalDiscreteMorseFunction`, `CubicalDiscreteMorseFunction.vectorField`,
  `CubicalDiscreteMorseFunction.criticalCells`, and
  `exists_cubicalDiscreteMorseFunction_of_acyclic`.
- **Cubical `1`-stars and `k`-neighborhoods**:
  `cubicalStar`, `cubicalNbhd`, `mem_cubicalStar_iff`, `le_cubicalStar_self`, `cubicalStar_prod`,
  and `point_sumElim_eq_prod`.

## Source correspondence

- Notation `QWRC` and Definition `Adj` (`stubbornly.tex`):
  `CubicalCellPair`, `CubicalDiscreteVectorField`, `CubicalDiscreteMorseFunction`,
  `CubicalDiscreteMorseFunction.vectorField`, `cubicalStar`, `cubicalNbhd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

section FormanDiscreteMorse
variable {ι : Type*}

/-- A codimension-`1` face-coface pair `(face ≤ coface)` of subcubes of `{false, true} ^ ι`. -/
@[ext]
structure CubicalCellPair (ι : Type*) where
  /-- The lower-dimensional face cell `σ`. -/
  face : Subcube ι
  /-- The higher-dimensional coface cell `τ`. -/
  coface : Subcube ι
  /-- Face inclusion `σ ≤ τ`. -/
  face_le : face ≤ coface
  /-- Codimension-`1` condition `dim τ = dim σ + 1`. -/
  dim_eq : coface.dim = face.dim + 1

namespace CubicalCellPair

instance [DecidableEq (Subcube ι)] : DecidableEq (CubicalCellPair ι)
  | ⟨f₁, c₁, h₁, d₁⟩, ⟨f₂, c₂, h₂, d₂⟩ =>
    if hf : f₁ = f₂ then
      if hc : c₁ = c₂ then isTrue (by subst hf hc; rfl)
      else isFalse fun h ↦ hc (congrArg coface h)
    else isFalse fun h ↦ hf (congrArg face h)

theorem isFiniteDim_coface (p : CubicalCellPair ι) : p.coface.IsFiniteDim := by
  by_contra hinf
  have hzero : p.coface.dim = 0 := by
    rw [Subcube.dim_def, Set.Infinite.ncard (by simpa [Subcube.isFiniteDim_iff] using hinf)]
  have hdim := p.dim_eq
  omega

theorem isFiniteDim_face (p : CubicalCellPair ι) : p.face.IsFiniteDim :=
  p.isFiniteDim_coface.mono p.face_le

end CubicalCellPair

/-- A discrete vector field `V` on a cubical complex `K`: a collection of codimension-`1` cell
pairs in `K` such that each cell of `K` appears in at most one pair. -/
@[ext]
structure CubicalDiscreteVectorField (K : CubicalComplex ι) where
  /-- Underlying set of matched codimension-`1` cell pairs. -/
  pairs : Set (CubicalCellPair ι)
  /-- Every matched pair lies in `K`. -/
  mem_complex' : ∀ ⦃p : CubicalCellPair ι⦄, p ∈ pairs → p.coface ∈ K
  /-- Each cell appears as the face of at most one matched pair. -/
  face_inj' : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
    p₁ ∈ pairs → p₂ ∈ pairs → p₁.face = p₂.face → p₁ = p₂
  /-- Each cell appears as the coface of at most one matched pair. -/
  coface_inj' : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
    p₁ ∈ pairs → p₂ ∈ pairs → p₁.coface = p₂.coface → p₁ = p₂
  /-- No cell is simultaneously a face in one pair and a coface in another pair. -/
  disjoint_face_coface' : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
    p₁ ∈ pairs → p₂ ∈ pairs → p₁.face ≠ p₂.coface

namespace CubicalDiscreteVectorField

instance (K : CubicalComplex ι) : SetLike (CubicalDiscreteVectorField K) (CubicalCellPair ι) where
  coe V := V.pairs
  coe_injective | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl

@[simp, grind =]
theorem mem_pairs_iff {K : CubicalComplex ι} {V : CubicalDiscreteVectorField K}
    {p : CubicalCellPair ι} : p ∈ V.pairs ↔ p ∈ V := by rfl

theorem mem_complex {K : CubicalComplex ι} (V : CubicalDiscreteVectorField K)
    {p : CubicalCellPair ι} (hp : p ∈ V) : p.coface ∈ K :=
  V.mem_complex' hp

theorem face_inj {K : CubicalComplex ι} (V : CubicalDiscreteVectorField K)
    {p₁ p₂ : CubicalCellPair ι} (h₁ : p₁ ∈ V) (h₂ : p₂ ∈ V) (heq : p₁.face = p₂.face) :
    p₁ = p₂ :=
  V.face_inj' h₁ h₂ heq

theorem coface_inj {K : CubicalComplex ι} (V : CubicalDiscreteVectorField K)
    {p₁ p₂ : CubicalCellPair ι} (h₁ : p₁ ∈ V) (h₂ : p₂ ∈ V) (heq : p₁.coface = p₂.coface) :
    p₁ = p₂ :=
  V.coface_inj' h₁ h₂ heq

theorem disjoint_face_coface {K : CubicalComplex ι} (V : CubicalDiscreteVectorField K)
    {p₁ p₂ : CubicalCellPair ι} (h₁ : p₁ ∈ V) (h₂ : p₂ ∈ V) :
    p₁.face ≠ p₂.coface :=
  V.disjoint_face_coface' h₁ h₂

/-- Single step along a `V`-path in `K`: `σ₁ ⇝ σ₂` holds when `σ₁` is paired with a coface `τ`
in `V` and `σ₂ ≠ σ₁` is another codimension-`1` face of `τ`. -/
def VStep {K : CubicalComplex ι} (V : CubicalDiscreteVectorField K) (σ₁ σ₂ : K.Cell) : Prop :=
  ∃ p ∈ V, (σ₁ : Subcube ι) = p.face ∧ (σ₂ : Subcube ι) ≤ p.coface ∧
    p.coface.dim = (σ₂ : Subcube ι).dim + 1 ∧ (σ₂ : Subcube ι) ≠ p.face

/-- A discrete vector field `V` is acyclic (a discrete gradient vector field) iff it admits no
nontrivial closed `V`-path. -/
def IsAcyclic {K : CubicalComplex ι} (V : CubicalDiscreteVectorField K) : Prop :=
  ∀ σ : K.Cell, ¬ Relation.TransGen (VStep V) σ σ

end CubicalDiscreteVectorField

private theorem exists_codimOne_facet_of_lt {ν τ : Subcube ι} (hτ : τ.IsFiniteDim)
    (hle : ν ≤ τ) (hdim : τ.dim = ν.dim + 1) :
    ∃ (i : ι) (b : Bool), i ∈ τ.freeSet ∧ ν = τ.facet i b := by
  have hnot : ¬ τ.freeSet ⊆ ν.freeSet := fun hsub ↦ by
    have heq := Set.eq_of_subset_of_ncard_le (Subcube.freeSet_mono hle)
      (Set.ncard_le_ncard hsub (hτ.mono hle)) hτ
    have hdims : τ.dim = ν.dim := by rw [Subcube.dim_def, Subcube.dim_def, heq]
    omega
  obtain ⟨i, hiτ, hiν⟩ := Set.not_subset.mp hnot
  rw [Subcube.mem_freeSet_iff] at hiν
  cases hνi : ν i with
  | none => exact (hiν hνi).elim
  | some b =>
    refine ⟨i, b, hiτ, (hτ.isFiniteDim_facet i b).eq_of_le_of_dim_eq (fun k b' hk ↦ ?_)
      (by have := hτ.dim_facet_of_mem_freeSet hiτ b; omega)⟩
    by_cases hki : k = i
    · subst hki; rw [Subcube.facet_apply_self] at hk; exact hνi.trans hk
    · rw [Subcube.facet_apply_of_ne hki] at hk; exact hle k b' hk

private theorem exists_diamond_swap {ν σ τ : Subcube ι} (hτ : τ.IsFiniteDim)
    (hνσ : ν ≤ σ) (hdim₁ : σ.dim = ν.dim + 1) (hστ : σ ≤ τ) (hdim₂ : τ.dim = σ.dim + 1) :
    ∃ σ' : Subcube ι, ν ≤ σ' ∧ σ' ≤ τ ∧ σ' ≠ σ ∧ σ'.dim = ν.dim + 1 ∧ τ.dim = σ'.dim + 1 := by
  obtain ⟨j, b₂, hjτ, rfl⟩ := exists_codimOne_facet_of_lt hτ hστ hdim₂
  obtain ⟨i, b₁, hiσ, rfl⟩ :=
    exists_codimOne_facet_of_lt (hτ.isFiniteDim_facet j b₂) hνσ hdim₁
  have hij : i ≠ j := by
    rintro rfl
    rw [Subcube.mem_freeSet_iff, Subcube.facet_apply_self] at hiσ
    cases hiσ
  have hiτ : i ∈ τ.freeSet := Subcube.freeSet_mono (Subcube.facet_le_of_mem_freeSet hjτ b₂) hiσ
  refine ⟨τ.facet i b₁, ?_, Subcube.facet_le_of_mem_freeSet hiτ b₁, fun heq ↦ ?_,
    by have := hτ.dim_facet_of_mem_freeSet hiτ b₁; omega,
    (hτ.dim_facet_of_mem_freeSet hiτ b₁).symm⟩
  · rw [Subcube.facet_comm hij.symm b₂ b₁]
    exact Subcube.facet_le_of_mem_freeSet (by rw [Subcube.freeSet_facet]; exact ⟨hjτ, hij.symm⟩) b₂
  · have hval := congrArg (fun c : Subcube ι ↦ c j) heq
    rw [Subcube.facet_apply_of_ne hij.symm, Subcube.mem_freeSet_iff.mp hjτ,
      Subcube.facet_apply_self] at hval
    cases hval

/-- A discrete Morse function on a cubical complex `K`: a real-valued function on cells such that
for every cell `σ ∈ K`, at most one codimension-`1` coface `τ` satisfies `f τ ≤ f σ` and at most
one codimension-`1` face `ν` satisfies `f σ ≤ f ν`. -/
@[ext]
structure CubicalDiscreteMorseFunction (K : CubicalComplex ι) where
  /-- Underlying real-valued function on subcubes. -/
  toFun : Subcube ι → ℝ
  /-- At most one codimension-`1` coface in `K` has value at most `toFun σ`. -/
  coface_le_subsingleton' : ∀ ⦃σ : Subcube ι⦄, σ ∈ K.cells →
    {τ : Subcube ι | τ ∈ K.cells ∧ σ ≤ τ ∧ τ.dim = σ.dim + 1 ∧ toFun τ ≤ toFun σ}.Subsingleton
  /-- At most one codimension-`1` face in `K` has value at least `toFun τ`. -/
  le_face_subsingleton' : ∀ ⦃τ : Subcube ι⦄, τ ∈ K.cells →
    {σ : Subcube ι | σ ∈ K.cells ∧ σ ≤ τ ∧ τ.dim = σ.dim + 1 ∧ toFun τ ≤ toFun σ}.Subsingleton

namespace CubicalDiscreteMorseFunction

instance (K : CubicalComplex ι) : DFunLike (CubicalDiscreteMorseFunction K) (Subcube ι) (fun _ ↦ ℝ)
    where
  coe f := f.toFun
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[simp, grind =]
theorem coe_mk {K : CubicalComplex ι} (f : Subcube ι → ℝ) (h₁) (h₂) :
    ⇑(⟨f, h₁, h₂⟩ : CubicalDiscreteMorseFunction K) = f := by rfl

private theorem subsingleton_ncard_le_one {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  classical
  by_cases he : s.Nonempty
  · obtain ⟨x, hx⟩ := he
    have heq : s = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hs hy hx⟩
    rw [heq]
    simp
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    simp

theorem coface_le_ncard_le_one {K : CubicalComplex ι} (f : CubicalDiscreteMorseFunction K)
    {σ : Subcube ι} (hσ : σ ∈ K.cells) :
    {τ : Subcube ι | τ ∈ K.cells ∧ σ ≤ τ ∧ τ.dim = σ.dim + 1 ∧ f τ ≤ f σ}.ncard ≤ 1 :=
  subsingleton_ncard_le_one (f.coface_le_subsingleton' hσ)

theorem le_face_ncard_le_one {K : CubicalComplex ι} (f : CubicalDiscreteMorseFunction K)
    {τ : Subcube ι} (hτ : τ ∈ K.cells) :
    {σ : Subcube ι | σ ∈ K.cells ∧ σ ≤ τ ∧ τ.dim = σ.dim + 1 ∧ f τ ≤ f σ}.ncard ≤ 1 :=
  subsingleton_ncard_le_one (f.le_face_subsingleton' hτ)

/-- The discrete vector field induced by a cubical discrete Morse function `f`, consisting of all
codimension-`1` face-coface pairs `(σ ≤ τ)` in `K` with `f τ ≤ f σ`. -/
def vectorField {K : CubicalComplex ι} (f : CubicalDiscreteMorseFunction K) :
    CubicalDiscreteVectorField K where
  pairs := {p : CubicalCellPair ι | p.coface ∈ K ∧ f p.coface ≤ f p.face}
  mem_complex' _ hp := hp.1
  face_inj' p₁ p₂ hp₁ hp₂ hface := by
    have hsub := f.coface_le_subsingleton' (K.mem_of_le hp₁.1 p₁.face_le)
    apply CubicalCellPair.ext
    · exact hface
    · exact hsub ⟨hp₁.1, p₁.face_le, p₁.dim_eq, hp₁.2⟩
        ⟨hp₂.1, hface ▸ p₂.face_le, hface ▸ p₂.dim_eq, hface ▸ hp₂.2⟩
  coface_inj' p₁ p₂ hp₁ hp₂ hcoface := by
    have hsub := f.le_face_subsingleton' hp₁.1
    apply CubicalCellPair.ext
    · exact hsub ⟨K.mem_of_le hp₁.1 p₁.face_le, p₁.face_le, p₁.dim_eq, hp₁.2⟩
        ⟨K.mem_of_le hp₂.1 p₂.face_le, hcoface ▸ p₂.face_le, hcoface ▸ p₂.dim_eq, hcoface ▸ hp₂.2⟩
    · exact hcoface
  disjoint_face_coface' p₁ p₂ hp₁ hp₂ heq := by
    obtain ⟨σ', hνσ', hσ'τ, hne, hdim₁, hdim₂⟩ := exists_diamond_swap p₁.isFiniteDim_coface
      p₂.face_le p₂.dim_eq (heq ▸ p₁.face_le) (heq ▸ p₁.dim_eq)
    have hσ'K : σ' ∈ K.cells := K.mem_of_le hp₁.1 hσ'τ
    have h₁ : f σ' < f p₁.coface := by
      by_contra! hle
      exact hne (heq ▸ f.le_face_subsingleton' hp₁.1 ⟨hσ'K, hσ'τ, hdim₂, hle⟩
        ⟨K.mem_of_le hp₁.1 p₁.face_le, p₁.face_le, p₁.dim_eq, hp₁.2⟩)
    have h₂ : f p₂.face < f σ' := by
      by_contra! hle
      exact hne (f.coface_le_subsingleton' (K.mem_of_le hp₂.1 p₂.face_le)
        ⟨hσ'K, hνσ', hdim₁, hle⟩ ⟨hp₂.1, p₂.face_le, p₂.dim_eq, hp₂.2⟩)
    have hp₁le : f p₁.coface ≤ f p₁.face := hp₁.2
    have hp₂le : f p₂.coface ≤ f p₂.face := hp₂.2
    rw [← heq] at hp₂le
    linarith

@[simp, grind =]
theorem mem_vectorField_iff {K : CubicalComplex ι} (f : CubicalDiscreteMorseFunction K)
    (p : CubicalCellPair ι) :
    p ∈ f.vectorField ↔ p.coface ∈ K ∧ f p.coface ≤ f p.face := by rfl

/-- The set of critical cells of a cubical discrete Morse function `f`: all cells of `K` not
appearing in `f.vectorField`. -/
def criticalCells {K : CubicalComplex ι} (f : CubicalDiscreteMorseFunction K) : Set (Subcube ι) :=
  {σ ∈ K.cells | ∀ p ∈ f.vectorField, σ ≠ p.face ∧ σ ≠ p.coface}

@[simp, grind =]
theorem mem_criticalCells_iff {K : CubicalComplex ι} (f : CubicalDiscreteMorseFunction K)
    (σ : Subcube ι) :
    σ ∈ f.criticalCells ↔ σ ∈ K.cells ∧ ∀ p ∈ f.vectorField, σ ≠ p.face ∧ σ ≠ p.coface := by
  rfl

end CubicalDiscreteMorseFunction

private def morseDirEdge {K : CubicalComplex ι} (V : CubicalDiscreteVectorField K)
    (a b : K.Cell) : Prop :=
  (∃ p ∈ V, (a : Subcube ι) = p.coface ∧ (b : Subcube ι) = p.face) ∨
  ((a : Subcube ι) ≤ b ∧ (b : Subcube ι).dim = (a : Subcube ι).dim + 1 ∧
    ∀ p ∈ V, ¬ ((a : Subcube ι) = p.face ∧ (b : Subcube ι) = p.coface))

private lemma exists_fin_chain_of_transGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ (n : ℕ) (xs : Fin (n + 2) → α),
      xs 0 = a ∧ xs (Fin.last (n + 1)) = b ∧ ∀ k : Fin (n + 1), r (xs k.castSucc) (xs k.succ) := by
  induction h with
  | @single b hab =>
    refine ⟨0, ![a, b], rfl, rfl, fun k ↦ ?_⟩
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    exact hab
  | @tail c d _ hcd ih =>
    obtain ⟨n, xs, h0, hlast, hstep⟩ := ih
    refine ⟨n + 1, Fin.snoc xs d, by simp [Fin.snoc, h0], by simp, fun k ↦ ?_⟩
    refine Fin.lastCases (by simpa [hlast] using hcd) (fun j ↦ ?_) k
    rw [@Fin.snoc_castSucc (n + 2) (fun _ ↦ α) d xs, ← j.castSucc_succ,
      @Fin.snoc_castSucc (n + 2) (fun _ ↦ α) d xs]
    exact hstep j

private lemma irrefl_transGen_morseDirEdge {K : CubicalComplex ι}
    {V : CubicalDiscreteVectorField K} (hV : V.IsAcyclic) :
    ∀ x : K.Cell, ¬ Relation.TransGen (morseDirEdge V) x x := by
  classical
  intro x₀ hloop
  obtain ⟨n, xs, hfirst, hlast, hstep⟩ := exists_fin_chain_of_transGen hloop
  set N : ℕ := n + 1
  have hNpos : 0 < N := Nat.succ_pos n
  have hNz : (N : ℤ) ≠ 0 := by omega
  let idx : ℤ → Fin N := fun k ↦ ⟨Int.toNat (k % (N : ℤ)), by
    have hm := Int.emod_lt_of_pos k (by exact_mod_cast hNpos : (0 : ℤ) < N)
    have hn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hNz
    omega⟩
  let cyc : ℤ → K.Cell := fun k ↦ xs (idx k).castSucc
  have hidx_per : ∀ k : ℤ, idx (k + N) = idx k := fun k ↦ by ext; simp [idx]
  have hcyc_per : ∀ k : ℤ, cyc (k + N) = cyc k := fun k ↦ by simp [cyc, hidx_per]
  have hcyc_per_mul : ∀ (k : ℤ) (m : ℕ), cyc (k + (m : ℤ) * N) = cyc k := fun k m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : k + ((m + 1 : ℕ) : ℤ) * (N : ℤ) = (k + (m : ℤ) * (N : ℤ)) + (N : ℤ) := by
        push_cast; ring
      rw [h1, hcyc_per, ih]
  have hedge : ∀ k : ℤ, morseDirEdge V (cyc k) (cyc (k + 1)) := by
    intro k
    set r : ℕ := Int.toNat (k % (N : ℤ))
    have hr_lt : r < N := (idx k).2
    have hk_mod : k % (N : ℤ) = (r : ℤ) :=
      (Int.toNat_of_nonneg (Int.emod_nonneg k hNz)).symm
    have hidx_k : (idx k).castSucc = ⟨r, by omega⟩ := rfl
    by_cases hrn : r < n
    · have hmod1 : (k + 1) % (N : ℤ) = ((r + 1 : ℕ) : ℤ) := by
        have h1m : (1 : ℤ) % (N : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        have hrm : ((r : ℤ) + 1) % (N : ℤ) = ((r + 1 : ℕ) : ℤ) := by
          push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.add_emod, hk_mod, h1m, hrm]
      have hidx_k1 : idx (k + 1) = ⟨r + 1, by omega⟩ := by ext; simp [idx, hmod1]
      simpa [cyc, hidx_k, hidx_k1] using hstep ⟨r, hr_lt⟩
    · have hr_eq : r = n := by omega
      have hidx_kn : (idx k).castSucc = ⟨n, by omega⟩ := by ext; exact hr_eq
      have hmod1 : (k + 1) % (N : ℤ) = 0 := by
        rw [Int.add_emod, hk_mod, hr_eq]
        have hsum : ((n : ℤ) + 1) % (N : ℤ) = 0 := by
          have : (n : ℤ) + 1 = (N : ℤ) := by omega
          rw [this, Int.emod_self]
        simpa [Int.emod_add_emod] using hsum
      have hidx_k1 : idx (k + 1) = ⟨0, hNpos⟩ := by ext; simp [idx, hmod1]
      have hs := hstep ⟨n, by omega⟩
      have hsucc : (⟨n, by omega⟩ : Fin (n + 1)).succ = Fin.last (n + 1) := rfl
      have hcyc_k1 : cyc (k + 1) = x₀ := by simp [cyc, hidx_k1, hfirst]
      rw [hcyc_k1, ← hlast, ← hsucc]
      simpa [cyc, hidx_kn] using hs
  let isDown : ℤ → Prop := fun k ↦
    ∃ p ∈ V, (cyc k : Subcube ι) = p.coface ∧ (cyc (k + 1) : Subcube ι) = p.face
  let isUp : ℤ → Prop := fun k ↦
    (cyc k : Subcube ι) ≤ cyc (k + 1) ∧
    (cyc (k + 1) : Subcube ι).dim = (cyc k : Subcube ι).dim + 1 ∧
    ∀ p ∈ V, ¬ ((cyc k : Subcube ι) = p.face ∧ (cyc (k + 1) : Subcube ι) = p.coface)
  have hnot_both : ∀ k : ℤ, ¬ (isDown k ∧ isUp k) := by
    rintro k ⟨⟨p, _, ha, hb⟩, ⟨_, hdim, _⟩⟩
    rw [ha, hb, p.dim_eq] at hdim
    omega
  have hnot_dn_dn : ∀ k : ℤ, ¬ (isDown k ∧ isDown (k + 1)) := by
    rintro k ⟨⟨p₁, hp₁, _, hb₁⟩, ⟨p₂, hp₂, hb₂, _⟩⟩
    exact V.disjoint_face_coface hp₁ hp₂ (hb₁.symm.trans hb₂)
  let pot : ℤ → ℤ := fun k ↦
    (if isDown k then (1 : ℤ) else 0) - ((cyc k : Subcube ι).dim : ℤ)
  have hpot_per : ∀ k : ℤ, pot (k + N) = pot k := fun k ↦ by
    have hd : isDown (k + N) ↔ isDown k := by
      simp [isDown, hcyc_per, show k + (N : ℤ) + 1 = (k + 1) + (N : ℤ) by ring]
    simp [pot, hcyc_per, hd]
  have hpot_step : ∀ k : ℤ,
      pot (k + 1) ≤ pot k ∧ (isUp k → isUp (k + 1) → pot (k + 1) + 1 = pot k) := by
    intro k
    rcases hedge k with hk_dn | hk_up
    · have hk1_not_dn : ¬ isDown (k + 1) := fun h ↦ hnot_dn_dn k ⟨hk_dn, h⟩
      rcases hk_dn with ⟨p, hpV, ha, hb⟩
      have hk_dn' : isDown k := ⟨p, hpV, ha, hb⟩
      have hdim : ((cyc (k + 1) : Subcube ι).dim : ℤ) = ((cyc k : Subcube ι).dim : ℤ) - 1 := by
        rw [ha, hb, p.dim_eq]; omega
      refine ⟨?_, fun hku _ ↦ (hnot_both k ⟨hk_dn', hku⟩).elim⟩
      simp only [pot, ite_eq_left hk_dn', ite_eq_right hk1_not_dn, hdim]; omega
    · have hk_not_dn : ¬ isDown k := fun h ↦ hnot_both k ⟨h, hk_up⟩
      have hdim : ((cyc (k + 1) : Subcube ι).dim : ℤ) = ((cyc k : Subcube ι).dim : ℤ) + 1 := by
        rw [hk_up.2.1]; omega
      refine ⟨?_, fun _ hk1_up ↦ ?_⟩
      · by_cases hk1_dn : isDown (k + 1)
        · simp only [pot, ite_eq_right hk_not_dn, ite_eq_left hk1_dn, hdim]; omega
        · simp only [pot, ite_eq_right hk_not_dn, ite_eq_right hk1_dn, hdim]; omega
      · have hk1_not_dn : ¬ isDown (k + 1) := fun h ↦ hnot_both (k + 1) ⟨h, hk1_up⟩
        simp only [pot, ite_eq_right hk_not_dn, ite_eq_right hk1_not_dn, hdim]; omega
  have hpot_const : ∀ k : ℤ, pot (k + 1) = pot k := by
    intro k
    by_contra hne
    have hlt : pot (k + 1) < pot k := lt_of_le_of_ne (hpot_step k).1 hne
    have hmono : ∀ (a : ℤ) (m : ℕ), pot (a + m) ≤ pot a := fun a m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by push_cast; ring
        rw [h1]; exact (hpot_step (a + m)).1.trans ih
    have hback := hmono (k + 1) n
    have hsum : (k + 1) + (n : ℤ) = k + (N : ℤ) := by omega
    rw [hsum, hpot_per] at hback
    omega
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, isDown k₀ := by
    by_contra! hno
    have h0 :=
      (hpot_step 0).2 (Or.resolve_left (hedge 0) (hno 0)) (Or.resolve_left (hedge 1) (hno 1))
    have hc := hpot_const 0
    omega
  have halt : ∀ j : ℕ, isDown (k₀ + 2 * j) ∧ isUp (k₀ + 2 * j + 1) := fun j ↦ by
    induction j with
    | zero =>
      have hk1_up : isUp (k₀ + 1) :=
        Or.resolve_left (hedge (k₀ + 1)) fun h ↦ hnot_dn_dn k₀ ⟨hk₀, h⟩
      simpa using And.intro hk₀ hk1_up
    | succ j ih =>
      have hk1_dn : isDown (k₀ + 2 * (j : ℤ) + 2) := by
        by_contra hnot
        have h1 : isUp ((k₀ + 2 * (j : ℤ) + 1) + 1) := by
          have : (k₀ + 2 * (j : ℤ) + 1) + 1 = k₀ + 2 * (j : ℤ) + 2 := by ring
          rw [this]; exact Or.resolve_left (hedge _) hnot
        have hlt := (hpot_step (k₀ + 2 * (j : ℤ) + 1)).2 ih.2 h1
        have hc := hpot_const (k₀ + 2 * (j : ℤ) + 1)
        omega
      have hk1_up : isUp (k₀ + 2 * (j : ℤ) + 2 + 1) :=
        Or.resolve_left (hedge _) fun h ↦ hnot_dn_dn _ ⟨hk1_dn, h⟩
      have hk1' : k₀ + 2 * ((j + 1 : ℕ) : ℤ) = k₀ + 2 * (j : ℤ) + 2 := by push_cast; ring
      have hk2' : k₀ + 2 * ((j + 1 : ℕ) : ℤ) + 1 = k₀ + 2 * (j : ℤ) + 2 + 1 := by
        push_cast; ring
      exact ⟨hk1' ▸ hk1_dn, hk2' ▸ hk1_up⟩
  have hstep_v : ∀ j : ℕ,
      V.VStep (cyc (k₀ + 2 * ((j + 1 : ℕ) : ℤ) + 1)) (cyc (k₀ + 2 * (j : ℤ) + 1)) := fun j ↦ by
    have hdn := (halt (j + 1)).1
    have hup := (halt j).2
    have hk_eq : k₀ + 2 * ((j + 1 : ℕ) : ℤ) + 1 = (k₀ + 2 * ((j + 1 : ℕ) : ℤ)) + 1 := by
      push_cast; ring
    have hk_eq2 : k₀ + 2 * ((j + 1 : ℕ) : ℤ) = k₀ + 2 * (j : ℤ) + 2 := by push_cast; ring
    have hk_eq3 : (k₀ + 2 * (j : ℤ) + 1) + 1 = k₀ + 2 * (j : ℤ) + 2 := by ring
    obtain ⟨p, hpV, hco, hfa⟩ := hdn
    rw [hk_eq] at hfa ⊢
    rw [hk_eq2, ← hk_eq3] at hco
    exact ⟨p, hpV, hfa, hco ▸ hup.1, hco ▸ hup.2.1, fun heq ↦ hup.2.2 p hpV ⟨heq, hco⟩⟩
  have hvpath : ∀ m : ℕ,
      Relation.TransGen V.VStep (cyc (k₀ + 2 * ((m + 1 : ℕ) : ℤ) + 1)) (cyc (k₀ + 1)) := fun m ↦ by
    induction m with
    | zero =>
      have h0 : cyc (k₀ + 2 * ((0 : ℕ) : ℤ) + 1) = cyc (k₀ + 1) := by simp
      rw [← h0]; exact Relation.TransGen.single (hstep_v 0)
    | succ m ih => exact Relation.TransGen.head (hstep_v (m + 1)) ih
  have hloop_v := hvpath (N - 1)
  have hsum_v : k₀ + 2 * (((N - 1 + 1 : ℕ) : ℤ)) + 1 = (k₀ + 1) + (2 : ℕ) * (N : ℤ) := by
    rw [Nat.sub_add_cancel hNpos]; push_cast; ring
  rw [hsum_v, hcyc_per_mul] at hloop_v
  exact hV (cyc (k₀ + 1)) hloop_v

/-- **Forman's Theorem on Finite Cubical Complexes**: every acyclic discrete vector field `V`
on a finite cubical complex `K` is realized as `f.vectorField` for a genuine
`CubicalDiscreteMorseFunction K`. -/
theorem exists_cubicalDiscreteMorseFunction_of_acyclic {K : CubicalComplex ι}
    (hK : K.cells.Finite) (V : CubicalDiscreteVectorField K) (hV : V.IsAcyclic) :
    ∃ f : CubicalDiscreteMorseFunction K, f.vectorField = V := by
  classical
  have : Finite K.Cell := hK.to_subtype
  let anc : K.Cell → Set K.Cell := fun x ↦ {y : K.Cell | Relation.TransGen (morseDirEdge V) y x}
  let gfun : Subcube ι → ℝ := fun σ ↦
    if hσ : σ ∈ K.cells then ((anc ⟨σ, hσ⟩).ncard : ℝ) else 0
  have hlt_of_edge : ∀ {a b : K.Cell}, morseDirEdge V a b → gfun a.1 < gfun b.1 := by
    intro a b hab
    have hsub : anc a ⊆ anc b := fun y hy ↦ Relation.TransGen.tail hy hab
    have hamem : a ∈ anc b := Relation.TransGen.single hab
    have hanot : a ∉ anc a := irrefl_transGen_morseDirEdge hV a
    have hlt_nat : (anc a).ncard < (anc b).ncard :=
      Set.ncard_lt_ncard (LE.le.ssubset_of_ne hsub (fun h ↦ hanot (h ▸ hamem)))
        (Set.toFinite _)
    have ha' : gfun a.1 = ((anc a).ncard : ℝ) := dite_eq_left a.2
    have hb' : gfun b.1 = ((anc b).ncard : ℝ) := dite_eq_left b.2
    rw [ha', hb']
    exact_mod_cast hlt_nat
  have hpV_lt : ∀ {p : CubicalCellPair ι}, p ∈ V → gfun p.coface < gfun p.face :=
    fun {p} hpV ↦ hlt_of_edge (a := ⟨p.coface, V.mem_complex hpV⟩)
      (b := ⟨p.face, K.mem_of_le (V.mem_complex hpV) p.face_le⟩) (Or.inl ⟨p, hpV, rfl, rfl⟩)
  have hnot_lt : ∀ {σ τ : Subcube ι}, σ ∈ K.cells → τ ∈ K.cells → σ ≤ τ → τ.dim = σ.dim + 1 →
      (∀ p ∈ V, ¬ (σ = p.face ∧ τ = p.coface)) → gfun σ < gfun τ :=
    fun hσ hτ hle hdim hnot ↦ hlt_of_edge (a := ⟨_, hσ⟩) (b := ⟨_, hτ⟩) (Or.inr ⟨hle, hdim, hnot⟩)
  refine ⟨⟨gfun, ?_, ?_⟩, ?_⟩
  · intro σ hσ τ₁ h₁ τ₂ h₂
    by_contra hne
    have hex : ∀ τ, τ ∈ K.cells → σ ≤ τ → τ.dim = σ.dim + 1 → gfun τ ≤ gfun σ →
        ∃ p ∈ V, σ = p.face ∧ τ = p.coface := by
      intro τ hτ hle hdim hf
      by_contra hno
      push Not at hno
      linarith [hnot_lt hσ hτ hle hdim fun p hp ⟨h1, h2⟩ ↦ hno p hp h1 h2]
    obtain ⟨p₁, hp₁, hfa₁, hco₁⟩ := hex τ₁ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
    obtain ⟨p₂, hp₂, hfa₂, hco₂⟩ := hex τ₂ h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
    exact hne (hco₁.trans ((congrArg CubicalCellPair.coface
      (V.face_inj hp₁ hp₂ (hfa₁.symm.trans hfa₂))).trans hco₂.symm))
  · intro τ hτ σ₁ h₁ σ₂ h₂
    by_contra hne
    have hex : ∀ σ, σ ∈ K.cells → σ ≤ τ → τ.dim = σ.dim + 1 → gfun τ ≤ gfun σ →
        ∃ p ∈ V, σ = p.face ∧ τ = p.coface := by
      intro σ hσ hle hdim hf
      by_contra hno
      push Not at hno
      linarith [hnot_lt hσ hτ hle hdim fun p hp ⟨h1, h2⟩ ↦ hno p hp h1 h2]
    obtain ⟨p₁, hp₁, hfa₁, hco₁⟩ := hex σ₁ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
    obtain ⟨p₂, hp₂, hfa₂, hco₂⟩ := hex σ₂ h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
    exact hne (hfa₁.trans ((congrArg CubicalCellPair.face
      (V.coface_inj hp₁ hp₂ (hco₁.symm.trans hco₂))).trans hfa₂.symm))
  · ext p
    simp only [CubicalDiscreteMorseFunction.mem_vectorField_iff,
      CubicalDiscreteVectorField.mem_pairs_iff]
    refine ⟨fun ⟨hpK, hfle⟩ ↦ ?_, fun hpV ↦ ⟨V.mem_complex hpV, (hpV_lt hpV).le⟩⟩
    by_contra hpnot
    have hlt := hnot_lt (K.mem_of_le hpK p.face_le) hpK p.face_le p.dim_eq
      fun q hq ⟨hfa, hco⟩ ↦ hpnot ((CubicalCellPair.ext hfa hco) ▸ hq)
    have hfle' : gfun p.coface ≤ gfun p.face := hfle
    linarith

end FormanDiscreteMorse

section CubicalStarAndNeighborhood
variable {ι κ : Type*}

/-- The cubical `1`-star of a subcomplex `L` inside `K`: the smallest subcomplex of `K`
containing all cells of `K` that share at least one vertex with `L`. -/
def cubicalStar (K L : CubicalComplex ι) : CubicalComplex ι where
  cells := {τ ∈ K.cells | ∃ σ ∈ K.cells, (∃ v ∈ L.vertexSet, v ∈ σ.verts) ∧ τ ≤ σ}
  isFiniteDim_mem' _ h := K.isFiniteDim_of_mem h.1
  down_closed' _ _ h hle := ⟨K.mem_of_le h.1 hle, by
    obtain ⟨σ, hσK, hv, hτ⟩ := h.2
    exact ⟨σ, hσK, hv, hle.trans hτ⟩⟩

@[simp, grind =]
theorem mem_cubicalStar_iff {K L : CubicalComplex ι} {τ : Subcube ι} :
    τ ∈ cubicalStar K L ↔
      τ ∈ K.cells ∧ ∃ σ ∈ K.cells, (∃ v ∈ L.vertexSet, v ∈ σ.verts) ∧ τ ≤ σ := by rfl

theorem cubicalStar_le_left (K L : CubicalComplex ι) : cubicalStar K L ≤ K :=
  fun _ h ↦ h.1

theorem cubicalStar_mono_right (K : CubicalComplex ι) {L₁ L₂ : CubicalComplex ι} (hL : L₁ ≤ L₂) :
    cubicalStar K L₁ ≤ cubicalStar K L₂ := by
  intro τ h
  rw [mem_cubicalStar_iff] at h ⊢
  obtain ⟨hτK, σ, hσK, ⟨v, hvL, hvσ⟩, hτσ⟩ := h
  exact ⟨hτK, σ, hσK, ⟨v, hL hvL, hvσ⟩, hτσ⟩

theorem cubicalStar_mono_left {K₁ K₂ : CubicalComplex ι} (hK : K₁ ≤ K₂) (L : CubicalComplex ι) :
    cubicalStar K₁ L ≤ cubicalStar K₂ L := by
  intro τ h
  rw [mem_cubicalStar_iff] at h ⊢
  obtain ⟨hτK, σ, hσK, ⟨v, hvL, hvσ⟩, hτσ⟩ := h
  exact ⟨hK hτK, σ, hK hσK, ⟨v, hvL, hvσ⟩, hτσ⟩

theorem le_cubicalStar_self {K L : CubicalComplex ι} (hLK : L ≤ K) : L ≤ cubicalStar K L := by
  intro τ hτL
  obtain ⟨v, hvτ⟩ := τ.verts_nonempty
  rw [mem_cubicalStar_iff]
  exact ⟨hLK hτL, τ, hLK hτL, ⟨v, L.vertex_mem_of_mem_verts hτL hvτ, hvτ⟩, le_rfl⟩

/-- The `n`-neighborhood `cubicalNbhd K L n` (`L[n]` in `K`), defined inductively by `L[0] = L`
and `L[n + 1] = cubicalStar K L[n]`. -/
def cubicalNbhd (K L : CubicalComplex ι) : ℕ → CubicalComplex ι
  | 0 => L
  | n + 1 => cubicalStar K (cubicalNbhd K L n)

@[simp, grind =]
theorem cubicalNbhd_zero (K L : CubicalComplex ι) : cubicalNbhd K L 0 = L := by rfl

@[simp, grind =]
theorem cubicalNbhd_succ (K L : CubicalComplex ι) (n : ℕ) :
    cubicalNbhd K L (n + 1) = cubicalStar K (cubicalNbhd K L n) := by rfl

theorem cubicalNbhd_one (K L : CubicalComplex ι) :
    cubicalNbhd K L 1 = cubicalStar K L := by rfl

private theorem mem_verts_sumEquivProd_symm_iff {c₁ : Subcube ι} {c₂ : Subcube κ}
    {v : ι ⊕ κ → Bool} :
    v ∈ (Subcube.sumEquivProd.symm (c₁, c₂)).verts ↔
      (fun i ↦ v (Sum.inl i)) ∈ c₁.verts ∧ (fun j ↦ v (Sum.inr j)) ∈ c₂.verts := by
  have h1 : ∀ i, (Subcube.sumEquivProd.symm (c₁, c₂)) (Sum.inl i) = c₁ i := fun i ↦
    congrArg (fun p : Subcube ι × Subcube κ ↦ p.1 i)
      (Subcube.sumEquivProd.apply_symm_apply (c₁, c₂))
  have h2 : ∀ j, (Subcube.sumEquivProd.symm (c₁, c₂)) (Sum.inr j) = c₂ j := fun j ↦
    congrArg (fun p : Subcube ι × Subcube κ ↦ p.2 j)
      (Subcube.sumEquivProd.apply_symm_apply (c₁, c₂))
  simp only [Subcube.mem_verts_iff]
  refine ⟨fun hv ↦ ⟨fun i b hci ↦ hv (Sum.inl i) b ((h1 i).trans hci),
      fun j b hcj ↦ hv (Sum.inr j) b ((h2 j).trans hcj)⟩,
    fun ⟨hv₁, hv₂⟩ x b hx ↦ ?_⟩
  cases x with
  | inl i => exact hv₁ i b ((h1 i).symm.trans hx)
  | inr j => exact hv₂ j b ((h2 j).symm.trans hx)

theorem vertex_sumElim_eq_sumEquivProd_symm (x : ι → Bool) (y : κ → Bool) :
    Subcube.vertex (Sum.elim x y) =
      Subcube.sumEquivProd.symm (Subcube.vertex x, Subcube.vertex y) := by
  apply Subcube.verts_injective
  ext v
  simp only [Subcube.verts_vertex, Set.mem_singleton_iff, mem_verts_sumEquivProd_symm_iff]
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext z
  cases z with
  | inl i => exact congrFun h₁ i
  | inr j => exact congrFun h₂ j

/-- The cubical `1`-star commutes with Cartesian products of cubical complexes. -/
theorem cubicalStar_prod (K₁ L₁ : CubicalComplex ι) (K₂ L₂ : CubicalComplex κ) :
    cubicalStar (K₁.prod K₂) (L₁.prod L₂) = (cubicalStar K₁ L₁).prod (cubicalStar K₂ L₂) := by
  ext τ
  rw [mem_cubicalStar_iff]
  constructor
  · rintro ⟨hτP, σ, hσP, ⟨v, hvL, hvσ⟩, hτσ⟩
    rw [CubicalComplex.mem_cells_iff, CubicalComplex.mem_prod_iff] at hτP hσP
    have hvL' := hvL
    rw [CubicalComplex.mem_vertexSet_iff,
      show Subcube.vertex v = Subcube.vertex (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) by
        congr 1; ext z; cases z <;> rfl,
      vertex_sumElim_eq_sumEquivProd_symm, CubicalComplex.sumEquivProd_symm_mem_prod_iff] at hvL'
    have hσeq : σ = Subcube.sumEquivProd.symm
        ((Subcube.sumEquivProd σ).1, (Subcube.sumEquivProd σ).2) := by
      apply Subcube.ext; intro z; cases z <;> rfl
    rw [hσeq, mem_verts_sumEquivProd_symm_iff] at hvσ
    have hle : Subcube.sumEquivProd τ ≤ Subcube.sumEquivProd σ :=
      Subcube.sumEquivProd.monotone hτσ
    rw [CubicalComplex.mem_prod_iff, mem_cubicalStar_iff, mem_cubicalStar_iff]
    exact ⟨⟨hτP.1, _, hσP.1, ⟨_, hvL'.1, hvσ.1⟩, hle.1⟩,
      ⟨hτP.2, _, hσP.2, ⟨_, hvL'.2, hvσ.2⟩, hle.2⟩⟩
  · intro hP
    rw [CubicalComplex.mem_prod_iff, mem_cubicalStar_iff, mem_cubicalStar_iff] at hP
    rcases hP with ⟨⟨hτ₁, σ₁, hσ₁, ⟨v₁, hv₁L, hv₁σ⟩, hτ₁σ₁⟩,
      ⟨hτ₂, σ₂, hσ₂, ⟨v₂, hv₂L, hv₂σ⟩, hτ₂σ₂⟩⟩
    refine ⟨CubicalComplex.mem_prod_iff.mpr ⟨hτ₁, hτ₂⟩, Subcube.sumEquivProd.symm (σ₁, σ₂),
      CubicalComplex.sumEquivProd_symm_mem_prod_iff.mpr ⟨hσ₁, hσ₂⟩,
      ⟨Sum.elim v₁ v₂, ?_, ?_⟩, ?_⟩
    · rw [CubicalComplex.mem_vertexSet_iff, vertex_sumElim_eq_sumEquivProd_symm,
        CubicalComplex.sumEquivProd_symm_mem_prod_iff]
      exact ⟨hv₁L, hv₂L⟩
    · exact mem_verts_sumEquivProd_symm_iff.mpr ⟨hv₁σ, hv₂σ⟩
    · rw [← Subcube.sumEquivProd.map_rel_iff, OrderIso.apply_symm_apply]
      exact ⟨hτ₁σ₁, hτ₂σ₂⟩

/-- A point complex at `Sum.elim x y` decomposes as the Cartesian product of the factor points. -/
theorem point_sumElim_eq_prod (x : ι → Bool) (y : κ → Bool) :
    CubicalComplex.point (Sum.elim x y) =
      (CubicalComplex.point x).prod (CubicalComplex.point y) := by
  ext c
  rw [CubicalComplex.mem_point_iff, CubicalComplex.mem_prod_iff, CubicalComplex.mem_point_iff,
    CubicalComplex.mem_point_iff, vertex_sumElim_eq_sumEquivProd_symm]
  constructor
  · rintro rfl
    rw [OrderIso.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact Subcube.sumEquivProd.injective (by rw [OrderIso.apply_symm_apply]; exact Prod.ext h₁ h₂)

end CubicalStarAndNeighborhood

end Papers.arxiv_2111_09295
