module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter E. Frenkel, "Classical simulations of
   communication channels", arXiv:2101.10985 (v4), https://arxiv.org/abs/2101.10985, DOI:
   https://doi.org/10.22331/q-2022-06-29-751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10985.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# General Probabilistic Theory: Signalling Dimension vs. Information Storability

Formalizes Section 1.1 of Péter E. Frenkel, *Classical simulations of communication channels*
(`arXiv:2101.10985v4`), connecting the signalling dimension, affine and linear dimensions,
information storability, and Minkowski measure of asymmetry of a convex state space `S`, and
computing all five invariants for the regular octahedron.

## Main declarations
- `Papers.arxiv_2101_10985.affDim`, `Papers.arxiv_2101_10985.linDim`: affine and linear
  dimensions of a state space `S`.
- `Papers.arxiv_2101_10985.IsEffectOn`, `Papers.arxiv_2101_10985.IsPartitionOfUnity`,
  `Papers.arxiv_2101_10985.IsExtremalPartitionOfUnity`,
  `Papers.arxiv_2101_10985.channelOfConvexBody`: effects, partitions of unity, extremal
  partitions of unity, and the channel with state space `S`.
- `Papers.arxiv_2101_10985.effectMax`, `Papers.arxiv_2101_10985.infStor`,
  `Papers.arxiv_2101_10985.asymm`: information storability and Minkowski measure of asymmetry.
- `Papers.arxiv_2101_10985.linearIndependent_nonzero_of_isExtremalPartitionOfUnity`,
  `Papers.arxiv_2101_10985.card_nonzero_le_linDim_of_isExtremalPartitionOfUnity`: Proposition 1.1.
- `Papers.arxiv_2101_10985.infStor_le_signDim`, `Papers.arxiv_2101_10985.signDim_le_linDim`,
  `Papers.arxiv_2101_10985.signDim_le_affDim_of_infStor_le_affDim`: Theorem 1.2.

## Source correspondence
- `affDim`, `linDim`, `IsEffectOn`, `IsPartitionOfUnity`, `IsExtremalPartitionOfUnity`,
  `channelOfConvexBody`, `effectMax`, `infStor`, `asymm`:
  `main.tex`, Section 1.1 (lines 138–160, 196–198).
- `linearIndependent_nonzero_of_isExtremalPartitionOfUnity`,
  `card_nonzero_le_linDim_of_isExtremalPartitionOfUnity`: Proposition 1.1 (``).
- `infStor_le_signDim`, `signDim_le_linDim`, `signDim_le_affDim_of_infStor_le_affDim`:
  Theorem 1.2 (``).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix Pointwise

public section

section Definitions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine dimension `aff.dim S` of a subset `S`. -/
@[expose] noncomputable def affDim (S : Set V) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ S).direction

/-- Definitional expansion of `affDim`. -/
theorem affDim_def (S : Set V) :
    affDim S = Module.finrank ℝ (affineSpan ℝ S).direction := rfl

/-- The linear dimension `lin.dim S = aff.dim S + 1` of a subset `S`. -/
@[expose] noncomputable def linDim (S : Set V) : ℕ :=
  affDim S + 1

/-- Definitional expansion of `linDim`. -/
theorem linDim_def (S : Set V) :
    linDim S = affDim S + 1 := rfl

/-- The vector space of affine linear functions on `affineSpan ℝ S` has dimension `linDim S`. -/
theorem finrank_affineMap_affineSpan [FiniteDimensional ℝ V] {S : Set V}
    [Nonempty (affineSpan ℝ S)] :
    Module.finrank ℝ ((affineSpan ℝ S) →ᵃ[ℝ] ℝ) = linDim S := by
  rw [AffineMap.finrank_eq (V := (affineSpan ℝ S).direction), Module.finrank_self, mul_one,
    linDim_def, affDim_def]

/-- An affine linear function `e` on `affineSpan ℝ S` is an effect on `S` if `0 ≤ e x` on `S`. -/
@[expose] def IsEffectOn (S : Set V) [Nonempty (affineSpan ℝ S)]
    (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) : Prop :=
  ∀ x : affineSpan ℝ S, (x : V) ∈ S → 0 ≤ e x

/-- Definitional expansion of `IsEffectOn`. -/
theorem isEffectOn_def (S : Set V) [Nonempty (affineSpan ℝ S)] (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    IsEffectOn S e = ∀ x : affineSpan ℝ S, (x : V) ∈ S → 0 ≤ e x := rfl

/-- Characterization of `IsEffectOn`. -/
@[simp]
theorem isEffectOn_iff {S : Set V} [Nonempty (affineSpan ℝ S)] {e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ} :
    IsEffectOn S e ↔ ∀ x : affineSpan ℝ S, (x : V) ∈ S → 0 ≤ e x := Iff.rfl

/-- A partition of unity on `S` is a family of effects summing to the constant `1` function. -/
@[expose] def IsPartitionOfUnity (S : Set V) [Nonempty (affineSpan ℝ S)] (k : ℕ)
    (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) : Prop :=
  (∀ i, IsEffectOn S (e i)) ∧ ∑ i, e i = AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ)

/-- Definitional expansion of `IsPartitionOfUnity`. -/
theorem isPartitionOfUnity_def (S : Set V) [Nonempty (affineSpan ℝ S)] (k : ℕ)
    (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    IsPartitionOfUnity S k e =
      ((∀ i, IsEffectOn S (e i)) ∧ ∑ i, e i = AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ)) := rfl

/-- Characterization of `IsPartitionOfUnity`. -/
@[simp]
theorem isPartitionOfUnity_iff {S : Set V} [Nonempty (affineSpan ℝ S)] {k : ℕ}
    {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} :
    IsPartitionOfUnity S k e ↔
      (∀ i, IsEffectOn S (e i)) ∧ ∑ i, e i = AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ) := Iff.rfl

/-- A partition of unity `e` is extremal if it has no nontrivial convex decomposition. -/
@[expose] def IsExtremalPartitionOfUnity (S : Set V) [Nonempty (affineSpan ℝ S)] (k : ℕ)
    (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) : Prop :=
  IsPartitionOfUnity S k e ∧
    ∀ (f g : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) (t : ℝ),
      IsPartitionOfUnity S k f → IsPartitionOfUnity S k g →
      0 < t → t < 1 → (∀ i, e i = t • f i + (1 - t) • g i) → f = g

/-- Definitional expansion of `IsExtremalPartitionOfUnity`. -/
theorem isExtremalPartitionOfUnity_def (S : Set V) [Nonempty (affineSpan ℝ S)] (k : ℕ)
    (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    IsExtremalPartitionOfUnity S k e = (IsPartitionOfUnity S k e ∧
      ∀ (f g : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) (t : ℝ),
        IsPartitionOfUnity S k f → IsPartitionOfUnity S k g →
        0 < t → t < 1 → (∀ i, e i = t • f i + (1 - t) • g i) → f = g) := rfl

/-- Characterization of `IsExtremalPartitionOfUnity`. -/
@[simp]
theorem isExtremalPartitionOfUnity_iff {S : Set V} [Nonempty (affineSpan ℝ S)] {k : ℕ}
    {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} :
    IsExtremalPartitionOfUnity S k e ↔ IsPartitionOfUnity S k e ∧
      ∀ (f g : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) (t : ℝ),
        IsPartitionOfUnity S k f → IsPartitionOfUnity S k g →
        0 < t → t < 1 → (∀ i, e i = t • f i + (1 - t) • g i) → f = g := Iff.rfl

/-- The communication channel with state space `S`. -/
@[expose] def channelOfConvexBody (S : Set V) [Nonempty (affineSpan ℝ S)] : Channel :=
  fun k l ↦ {A | ∃ (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) (x : Fin l → affineSpan ℝ S),
    IsPartitionOfUnity S k e ∧ (∀ j, (x j : V) ∈ S) ∧ A = Matrix.of fun i j ↦ e i (x j)}

/-- Definitional expansion of `channelOfConvexBody`. -/
theorem channelOfConvexBody_def (S : Set V) [Nonempty (affineSpan ℝ S)] (k l : ℕ) :
    channelOfConvexBody S k l = {A | ∃ (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ)
      (x : Fin l → affineSpan ℝ S),
      IsPartitionOfUnity S k e ∧ (∀ j, (x j : V) ∈ S) ∧ A = Matrix.of fun i j ↦ e i (x j)} := rfl

/-- Membership in `channelOfConvexBody`. -/
@[simp]
theorem mem_channelOfConvexBody_iff {S : Set V} [Nonempty (affineSpan ℝ S)] {k l : ℕ}
    {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ channelOfConvexBody S k l ↔ ∃ (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ)
      (x : Fin l → affineSpan ℝ S),
      IsPartitionOfUnity S k e ∧ (∀ j, (x j : V) ∈ S) ∧ A = Matrix.of fun i j ↦ e i (x j) := Iff.rfl

/-- The supremum of an affine function `e` over `S`. -/
@[expose] noncomputable def effectMax (S : Set V) [Nonempty (affineSpan ℝ S)]
    (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) : ℝ :=
  sSup ((fun x : affineSpan ℝ S ↦ e x) '' {x | (x : V) ∈ S})

/-- Definitional expansion of `effectMax`. -/
theorem effectMax_def (S : Set V) [Nonempty (affineSpan ℝ S)] (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    effectMax S e = sSup ((fun x : affineSpan ℝ S ↦ e x) '' {x | (x : V) ∈ S}) := rfl

/-- The information storability `inf.stor S` of a state space `S`. -/
@[expose] noncomputable def infStor (S : Set V) [Nonempty (affineSpan ℝ S)] : ℝ :=
  sSup {∑ i : Fin k, effectMax S (e i) |
    (k : ℕ) (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) (_ : IsPartitionOfUnity S k e)}

/-- Definitional expansion of `infStor`. -/
theorem infStor_def (S : Set V) [Nonempty (affineSpan ℝ S)] :
    infStor S = sSup {∑ i : Fin k, effectMax S (e i) |
      (k : ℕ) (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) (_ : IsPartitionOfUnity S k e)} := rfl

/-- The Minkowski measure of asymmetry `asymm S` of `S`. -/
@[expose] noncomputable def asymm (S : Set V) : ℝ :=
  sInf {m : ℝ | 1 ≤ m ∧ ∃ O : affineSpan ℝ S, (O : V) ∈ S ∧
    ∀ x : affineSpan ℝ S, (x : V) ∈ S →
      ∃ y : affineSpan ℝ S, (y : V) ∈ S ∧ (x : V) - (O : V) = -m • ((y : V) - (O : V))}

/-- Definitional expansion of `asymm`. -/
theorem asymm_def (S : Set V) :
    asymm S = sInf {m : ℝ | 1 ≤ m ∧ ∃ O : affineSpan ℝ S, (O : V) ∈ S ∧
      ∀ x : affineSpan ℝ S, (x : V) ∈ S →
        ∃ y : affineSpan ℝ S, (y : V) ∈ S ∧ (x : V) - (O : V) = -m • ((y : V) - (O : V))} := rfl

end Definitions

section Proposition1_1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Proposition 1.1 (Part 1)**: The nonzero effects in an extremal partition of unity on `S`
are linearly independent over `ℝ`. -/
theorem linearIndependent_nonzero_of_isExtremalPartitionOfUnity
    {S : Set V} [Nonempty (affineSpan ℝ S)] {k : ℕ} {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ}
    (he : IsExtremalPartitionOfUnity S k e) :
    LinearIndependent ℝ (fun i : {i : Fin k // e i ≠ 0} ↦ e i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  by_contra hci
  let c_ext : Fin k → ℝ := fun j ↦ if hj : e j ≠ 0 then c ⟨j, hj⟩ else 0
  have hsum_ext : ∑ j : Fin k, c_ext j • e j = 0 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin k ↦ e j ≠ 0) Finset.univ)
      (fun j _ hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
                       simp [c_ext, hj])]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ e j ≠ 0), c_ext j • e j
        = ∑ j : {j : Fin k // e j ≠ 0}, c j • e j.1 :=
          Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : Fin k // e j ≠ 0}))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun j hj ↦ by simp [c_ext, (Finset.mem_filter.mp hj).2])
      _ = 0 := hsum
  let M : ℝ := ∑ j : Fin k, |c_ext j|
  have hM_pos : 0 < M := lt_of_lt_of_le (by simp [c_ext, i.2, abs_pos.mpr hci])
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c_ext j)) (Finset.mem_univ i.1))
  let ε : ℝ := (2 * M)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  have hε_bound : ∀ j : Fin k, ε * |c_ext j| ≤ 1 / 2 := fun j ↦
    calc ε * |c_ext j| ≤ ε * M := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun r _ ↦ abs_nonneg (c_ext r)) (Finset.mem_univ j)) hε_pos.le
      _ = 1 / 2 := by simp only [ε]; field_simp
  let f : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ := fun j ↦ (1 + ε * c_ext j) • e j
  let g : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ := fun j ↦ (1 - ε * c_ext j) • e j
  have hf : IsPartitionOfUnity S k f :=
    ⟨fun j x hx ↦ mul_nonneg (by have := neg_abs_le (c_ext j); have := hε_bound j; nlinarith)
      (he.1.1 j x hx),
     by simp only [f, add_smul, one_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
       he.1.2, hsum_ext, smul_zero, add_zero]⟩
  have hg : IsPartitionOfUnity S k g :=
    ⟨fun j x hx ↦ mul_nonneg (by have := le_abs_self (c_ext j); have := hε_bound j; nlinarith)
      (he.1.1 j x hx),
     by simp only [g, sub_smul, one_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
       he.1.2, hsum_ext, smul_zero, sub_zero]⟩
  have hfg : f = g := he.2 f g (1 / 2) hf hg (by norm_num) (by norm_num) fun j ↦ by
    ext x
    change e j x = (1 / 2) * ((1 + ε * c_ext j) * e j x) + (1 - 1 / 2) * ((1 - ε * c_ext j) * e j x)
    ring
  have hdiff : ((2 * ε * c i) • e i.1) = 0 := by
    have hsub : f i.1 - g i.1 = 0 := sub_eq_zero.mpr (congrFun hfg i.1)
    convert hsub using 1
    ext x
    have hci_eq : c_ext i.1 = c i := dite_eq_left i.2
    change (2 * ε * c i) * e i.1 x =
      (1 + ε * c_ext i.1) * e i.1 x - (1 - ε * c_ext i.1) * e i.1 x
    rw [hci_eq]
    ring
  rcases smul_eq_zero.mp hdiff with hcoeff | hzero
  · rcases mul_eq_zero.mp hcoeff with h2ε | hci'
    · linarith
    · exact hci hci'
  · exact i.2 hzero

/-- **Proposition 1.1 (Part 2)**: The number of nonzero effects in an extremal partition of unity
on `S` is at most `linDim S`. -/
theorem card_nonzero_le_linDim_of_isExtremalPartitionOfUnity [FiniteDimensional ℝ V]
    {S : Set V} [Nonempty (affineSpan ℝ S)] {k : ℕ}
    {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} (he : IsExtremalPartitionOfUnity S k e) :
    Nat.card {i : Fin k // e i ≠ 0} ≤ linDim S := by
  classical
  have hle := (linearIndependent_nonzero_of_isExtremalPartitionOfUnity he).fintype_card_le_finrank
  rwa [← Nat.card_eq_fintype_card, finrank_affineMap_affineSpan] at hle

end Proposition1_1

section CompactnessAndDecomposition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def affSub (S : Set V) : Set (affineSpan ℝ S) :=
  {x | (x : V) ∈ S}

private lemma affSub_nonempty {S : Set V} (hS : S.Nonempty) : (affSub S).Nonempty := by
  rcases hS with ⟨x, hx⟩
  exact ⟨⟨x, subset_affineSpan ℝ S hx⟩, hx⟩

private lemma val_image_affSub (S : Set V) :
    ((↑) : affineSpan ℝ S → V) '' affSub S = S := by
  ext y
  simp only [Set.mem_image, affSub, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
  exact ⟨fun ⟨_, _, hw, hwy⟩ ↦ hwy ▸ hw, fun hy ↦ ⟨y, subset_affineSpan ℝ S hy, hy, rfl⟩⟩

private lemma isCompact_affSub {S : Set V} (hS : IsCompact S) : IsCompact (affSub S) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, val_image_affSub]
  exact hS

private lemma sum_affineMap_apply {P V' : Type*} [AddCommGroup V'] [Module ℝ V']
    [AddTorsor V' P] {ι : Type*} (s : Finset ι) (f : ι → P →ᵃ[ℝ] ℝ) (x : P) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x + ·) ih

private lemma affineSpan_affSub (S : Set V) [Nonempty (affineSpan ℝ S)] :
    affineSpan ℝ (affSub S) = ⊤ := by
  rw [eq_top_iff]
  rintro x _
  have hmap : AffineSubspace.map (affineSpan ℝ S).subtype (affineSpan ℝ (affSub S)) =
      affineSpan ℝ S := by
    rw [AffineSubspace.map_span]
    change affineSpan ℝ (((↑) : affineSpan ℝ S → V) '' affSub S) = affineSpan ℝ S
    rw [val_image_affSub]
  have hx' : (x : V) ∈ AffineSubspace.map (affineSpan ℝ S).subtype (affineSpan ℝ (affSub S)) := by
    rw [hmap]; exact x.2
  rcases hx' with ⟨y, hy, hyx⟩
  rwa [← Subtype.ext hyx]

private def evalAffineLinear {S : Set V} [Nonempty (affineSpan ℝ S)] (x : affineSpan ℝ S) :
    ((affineSpan ℝ S) →ᵃ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isCompact_setOf_isPartitionOfUnity [FiniteDimensional ℝ V]
    {S : Set V} [Nonempty (affineSpan ℝ S)] (k : ℕ)
    (L : ((affineSpan ℝ S) →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (linDim S) → ℝ)) :
    IsCompact ((fun e i ↦ L (e i)) '' {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ |
      IsPartitionOfUnity S k e}) := by
  classical
  let Φ : (Fin k → (Fin (linDim S) → ℝ)) ≃ₗ[ℝ] (Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :=
    LinearEquiv.piCongrRight fun _ ↦ L.symm
  have himg_eq : ((fun e i ↦ L (e i)) '' {e | IsPartitionOfUnity S k e}) =
      {u : Fin k → (Fin (linDim S) → ℝ) | IsPartitionOfUnity S k (Φ u)} := by
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, Φ]
    constructor
    · rintro ⟨e, he, h_eq⟩
      subst h_eq
      convert he using 1
      ext i; simp
    · intro hu
      exact ⟨fun i ↦ L.symm (u i), hu, by ext i; simp⟩
  rw [himg_eq]
  have hclosed : IsClosed {u : Fin k → (Fin (linDim S) → ℝ) | IsPartitionOfUnity S k (Φ u)} := by
    have hset : {u : Fin k → (Fin (linDim S) → ℝ) | IsPartitionOfUnity S k (Φ u)} =
        (⋂ (i : Fin k) (x : affSub S),
          {u | 0 ≤ (evalAffineLinear x.1 ∘ₗ LinearMap.proj i ∘ₗ Φ.toLinearMap) u}) ∩
        (⋂ x : affineSpan ℝ S,
          {u |
            (∑ i : Fin k, (evalAffineLinear x ∘ₗ LinearMap.proj i ∘ₗ Φ.toLinearMap)) u = 1}) := by
      ext u
      simp only [isPartitionOfUnity_iff, isEffectOn_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, Subtype.forall, affSub, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearEquiv.coe_coe, LinearMap.sum_apply, evalAffineLinear, LinearMap.coe_mk,
        AddHom.coe_mk, ← sum_affineMap_apply]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      · have hx' := congrArg (fun a : (affineSpan ℝ S) →ᵃ[ℝ] ℝ ↦ a ⟨x, hx⟩) h2
        simpa [sum_affineMap_apply] using hx'
      · ext x
        simpa [sum_affineMap_apply] using h2 x.1 x.2
    rw [hset]
    refine IsClosed.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _))
      (isClosed_iInter fun _ ↦
        isClosed_eq (LinearMap.continuous_of_finiteDimensional _) continuous_const)
  obtain ⟨B, hB_sub, ⟨b, hb⟩⟩ := AffineBasis.exists_affine_subbasis (affineSpan_affSub S)
  have : Finite B := (finiteDimensional_iff_finite ℝ b.ind).mp inferInstance
  have : Fintype B := Fintype.ofFinite B
  have hbound : Bornology.IsBounded {u : Fin k → (Fin (linDim S) → ℝ) |
      IsPartitionOfUnity S k (Φ u)} := by
    let Ψ : (Fin k → (Fin (linDim S) → ℝ)) →ₗ[ℝ] (Fin k × B → ℝ) :=
      { toFun := fun u p ↦ Φ u p.1 (b p.2)
        map_add' := fun u v ↦ by ext p; simp [map_add]
        map_smul' := fun c u ↦ by ext p; simp [map_smul] }
    have hker : LinearMap.ker Ψ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker] at hu
      apply Φ.injective
      rw [map_zero]
      ext i x
      rw [← b.affineCombination_coord_eq_self x,
        (Finset.univ : Finset B).map_affineCombination b (fun j ↦ b.coord j x)
          (b.sum_coord_apply_eq_one x) (Φ u i)]
      have hzero : ∀ j : B, Φ u i (b j) = 0 := fun j ↦ congr_fun hu (i, j)
      simp [hzero]
    have hΨ_emb := LinearMap.isClosedEmbedding_of_injective hker
    have hcomp_box : IsCompact (Set.pi Set.univ fun _ : Fin k × B ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub_pre : {u : Fin k → (Fin (linDim S) → ℝ) | IsPartitionOfUnity S k (Φ u)} ⊆
        Ψ ⁻¹' (Set.pi Set.univ fun _ : Fin k × B ↦ Set.Icc (0 : ℝ) 1) := by
      intro u hu p _
      have hbp : (b p.2 : affineSpan ℝ S) ∈ affSub S := hB_sub (hb ▸ p.2.2)
      have hsum1 : ∑ i : Fin k, Φ u i (b p.2) = 1 := by
        rw [← sum_affineMap_apply, hu.2]; rfl
      exact ⟨hu.1 p.1 (b p.2) hbp,
        hsum1 ▸ Finset.single_le_sum (fun i _ ↦ hu.1 i (b p.2) hbp) (Finset.mem_univ p.1)⟩
    exact ((hΨ_emb.isCompact_preimage hcomp_box).isBounded).subset hsub_pre
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbound

private lemma mem_extremePoints_isPartitionOfUnity_iff {S : Set V} [Nonempty (affineSpan ℝ S)]
    {k : ℕ} {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} :
    e ∈ ({f | IsPartitionOfUnity S k f}).extremePoints ℝ ↔
      IsExtremalPartitionOfUnity S k e := by
  rw [mem_extremePoints, isExtremalPartitionOfUnity_iff]
  simp only [Set.mem_ofPred_eq, openSegment_eq_image, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨he, hext⟩
    refine ⟨he, fun f g t hf hg ht0 ht1 hconv ↦ ?_⟩
    have hseg : ∃ a ∈ Set.Ioo (0 : ℝ) 1, (1 - a) • g + a • f = e := by
      refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
      ext i x
      have hi := congr_arg (fun a : (affineSpan ℝ S) →ᵃ[ℝ] ℝ ↦ a x) (hconv i)
      change (1 - t) * g i x + t * f i x = e i x
      change e i x = t * f i x + (1 - t) * g i x at hi
      linarith
    exact (hext g hg f hf hseg).2.trans (hext g hg f hf hseg).1.symm
  · rintro ⟨he, hext⟩
    refine ⟨he, fun f hf g hg ⟨t, ⟨ht0, ht1⟩, hconv⟩ ↦ ?_⟩
    have hfg : g = f := hext g f t hg hf ht0 ht1 fun i ↦ by
      ext x
      have hx := congr_arg (fun a : (affineSpan ℝ S) →ᵃ[ℝ] ℝ ↦ a x) (congrFun hconv i)
      change e i x = t * g i x + (1 - t) * f i x
      change (1 - t) * f i x + t * g i x = e i x at hx
      linarith
    subst hfg
    have hfe : g = e := by
      ext i x
      have hx := congr_arg (fun a : (affineSpan ℝ S) →ᵃ[ℝ] ℝ ↦ a x) (congrFun hconv i)
      change (1 - t) * g i x + t * g i x = e i x at hx
      linarith
    exact ⟨hfe, hfe⟩

/-- Every partition of unity on `S` is a convex combination of extremal partitions of unity. -/
theorem isPartitionOfUnity_mem_convexHull_extremal [FiniteDimensional ℝ V]
    {S : Set V} [Nonempty (affineSpan ℝ S)] {k : ℕ}
    {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} (he : IsPartitionOfUnity S k e) :
    e ∈ convexHull ℝ {f | IsExtremalPartitionOfUnity S k f} := by
  let L : ((affineSpan ℝ S) →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (linDim S) → ℝ) :=
    LinearEquiv.ofFinrankEq ((affineSpan ℝ S) →ᵃ[ℝ] ℝ) (Fin (linDim S) → ℝ)
      (by rw [finrank_affineMap_affineSpan, Module.finrank_fin_fun])
  let Φ : (Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (Fin k → (Fin (linDim S) → ℝ)) :=
    LinearEquiv.piCongrRight fun _ ↦ L
  let P : Set (Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) := {f | IsPartitionOfUnity S k f}
  have hP_conv : Convex ℝ P := fun f hf g hg a b ha hb hab ↦
    ⟨fun i x hx ↦ add_nonneg (mul_nonneg ha (hf.1 i x hx)) (mul_nonneg hb (hg.1 i x hx)),
     by simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hf.2,
       hg.2, ← add_smul, hab, one_smul]⟩
  have hkm := (isCompact_setOf_isPartitionOfUnity k L).convexHull_extremePoints
    (hP_conv.linear_image Φ.toLinearMap)
  have hΦe : Φ e ∈ _root_.convexHull ℝ (Set.extremePoints ℝ (⇑Φ '' P)) := by
    change Φ e ∈ _root_.convexHull ℝ (Set.extremePoints ℝ
      ((fun e i ↦ L (e i)) '' {e | IsPartitionOfUnity S k e}))
    rw [hkm]
    exact ⟨e, he, rfl⟩
  rw [← image_extremePoints Φ P] at hΦe
  change Φ e ∈ _root_.convexHull ℝ (⇑Φ.toLinearMap '' Set.extremePoints ℝ P) at hΦe
  rw [← Φ.toLinearMap.image_convexHull] at hΦe
  rcases hΦe with ⟨w, hw, hwe⟩
  have hwe' : w = e := Φ.injective hwe
  subst hwe'
  convert hw using 2
  ext f
  exact (mem_extremePoints_isPartitionOfUnity_iff (S := S)).symm

end CompactnessAndDecomposition

section Theorem1_2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma effectMax_attained {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    ∃ x : affineSpan ℝ S, (x : V) ∈ S ∧ e x = effectMax S e := by
  have hcomp : IsCompact ((fun x : affineSpan ℝ S ↦ e x) '' affSub S) :=
    (isCompact_affSub hS_comp).image (AffineMap.continuous_of_finiteDimensional e)
  obtain ⟨x, hx, hxeq⟩ := hcomp.sSup_mem ((affSub_nonempty hS_ne).image _)
  exact ⟨x, hx, hxeq⟩

private lemma le_effectMax {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ)
    {x : affineSpan ℝ S} (hx : (x : V) ∈ S) :
    e x ≤ effectMax S e :=
  le_csSup ((isCompact_affSub hS_comp).image
    (AffineMap.continuous_of_finiteDimensional e)).bddAbove ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ V] in
private lemma effectMax_le {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_ne : S.Nonempty) (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ)
    {c : ℝ} (hc : ∀ x : affineSpan ℝ S, (x : V) ∈ S → e x ≤ c) :
    effectMax S e ≤ c := by
  refine csSup_le ((affSub_nonempty hS_ne).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

private lemma effectMax_zero {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    effectMax S (0 : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) = 0 := by
  apply le_antisymm (effectMax_le hS_ne _ fun _ _ ↦ le_rfl)
  rcases affSub_nonempty hS_ne with ⟨x, hx⟩
  exact le_effectMax hS_comp (0 : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) hx

omit [FiniteDimensional ℝ V] in
private lemma effectMax_le_one {S : Set V} [Nonempty (affineSpan ℝ S)] (hS_ne : S.Nonempty)
    {k : ℕ} {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} (he : IsPartitionOfUnity S k e) (i : Fin k) :
    effectMax S (e i) ≤ 1 := by
  refine effectMax_le hS_ne (e i) fun x hx ↦ ?_
  have hsum : ∑ j : Fin k, e j x = 1 := by rw [← sum_affineMap_apply, he.2]; rfl
  exact hsum ▸ Finset.single_le_sum (fun j _ ↦ he.1 j x hx) (Finset.mem_univ i)

private lemma effectMax_smul_nonneg {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (e : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    effectMax S (c • e) = c * effectMax S e := by
  apply le_antisymm
  · exact effectMax_le hS_ne (c • e) fun _ hx ↦
      mul_le_mul_of_nonneg_left (le_effectMax hS_comp e hx) hc
  · obtain ⟨x, hx, hxeq⟩ := effectMax_attained hS_comp hS_ne e
    rw [← hxeq]
    exact le_effectMax hS_comp (c • e) hx

private lemma effectMax_add_le {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (e₁ e₂ : (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :
    effectMax S (e₁ + e₂) ≤ effectMax S e₁ + effectMax S e₂ :=
  effectMax_le hS_ne (e₁ + e₂) fun _ hx ↦
    add_le_add (le_effectMax hS_comp e₁ hx) (le_effectMax hS_comp e₂ hx)

private lemma sum_effectMax_le_linDim {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    {k : ℕ} {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} (he : IsPartitionOfUnity S k e) :
    ∑ i : Fin k, effectMax S (e i) ≤ (linDim S : ℝ) := by
  classical
  let Q : Set (Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) :=
    {f | ∑ i : Fin k, effectMax S (f i) ≤ (linDim S : ℝ)}
  have hQ_conv : Convex ℝ Q := by
    intro f hf g hg a b ha hb hab
    calc ∑ i : Fin k, effectMax S ((a • f + b • g) i)
        ≤ ∑ i : Fin k, (a * effectMax S (f i) + b * effectMax S (g i)) :=
          Finset.sum_le_sum fun i _ ↦ le_trans (effectMax_add_le hS_comp hS_ne _ _)
            (add_le_add (effectMax_smul_nonneg hS_comp hS_ne ha _).le
              (effectMax_smul_nonneg hS_comp hS_ne hb _).le)
      _ = a * ∑ i : Fin k, effectMax S (f i) + b * ∑ i : Fin k, effectMax S (g i) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * (linDim S : ℝ) + b * (linDim S : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left hg hb)
      _ = (linDim S : ℝ) := by rw [← add_mul, hab, one_mul]
  have hsub : {f | IsExtremalPartitionOfUnity S k f} ⊆ Q := by
    intro f hf
    change ∑ i : Fin k, effectMax S (f i) ≤ (linDim S : ℝ)
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin k ↦ f i ≠ 0) Finset.univ)
      (fun i _ hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
                       rw [hi, effectMax_zero hS_comp hS_ne])]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ f i ≠ 0), effectMax S (f i)
        ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin k ↦ f i ≠ 0), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ effectMax_le_one hS_ne hf.1 i
      _ = ((Finset.univ.filter (fun i : Fin k ↦ f i ≠ 0)).card : ℝ) := by simp
      _ ≤ (linDim S : ℝ) := by
          exact_mod_cast (by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact card_nonzero_le_linDim_of_isExtremalPartitionOfUnity hf)
  exact convexHull_min hsub hQ_conv (isPartitionOfUnity_mem_convexHull_extremal he)

private lemma bddAbove_infStor {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    BddAbove {∑ i : Fin k, effectMax S (e i) |
      (k : ℕ) (e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) (_ : IsPartitionOfUnity S k e)} := by
  refine ⟨(linDim S : ℝ), ?_⟩
  rintro _ ⟨k, e, he, rfl⟩
  exact sum_effectMax_le_linDim hS_comp hS_ne he

/-- For any partition of unity `e` on a compact state space `S`,
`∑ i, effectMax S (e i) ≤ infStor S`. -/
theorem sum_effectMax_le_infStor {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    {k : ℕ} {e : Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ} (he : IsPartitionOfUnity S k e) :
    ∑ i : Fin k, effectMax S (e i) ≤ infStor S :=
  le_csSup (bddAbove_infStor hS_comp hS_ne) ⟨k, e, he, rfl⟩

private noncomputable def countNonZeroOne {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin k × Fin l ↦ A p.1 p.2 ≠ 0 ∧ A p.1 p.2 ≠ 1).card

private lemma mem_convexHull_classicalChannel_of_hasAtMostNonzeroRows
    {n k l : ℕ} (hl : 0 < l) {A : Matrix (Fin k) (Fin l) ℝ}
    (hcol : IsColStochastic A) (hrows : HasAtMostNonzeroRows n A) :
    A ∈ convexHull ℝ (classicalChannel n k l) := by
  classical
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  rcases hrows with ⟨R, hR_card, hR_zero⟩
  induction hm : countNonZeroOne A using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases hall01 : ∀ i j, A i j = 0 ∨ A i j = 1
    · exact subset_convexHull ℝ (classicalChannel n k l) ⟨⟨hcol, hall01⟩, ⟨R, hR_card, hR_zero⟩⟩
    · push Not at hall01
      rcases hall01 with ⟨i_star, j_star, hne0, hne1⟩
      have hcol_ex : ∀ j : Fin l, ∃ i ∈ R, 0 < A i j ∧
          ((∃ i', A i' j ≠ 0 ∧ A i' j ≠ 1) → A i j < 1) := by
        intro j
        by_cases hcol_frac : ∃ i', A i' j ≠ 0 ∧ A i' j ≠ 1
        · rcases hcol_frac with ⟨i', hi'0, hi'1⟩
          have hi'R : i' ∈ R := by
            by_contra hi'R; exact hi'0 (hR_zero i' hi'R j)
          exact ⟨i', hi'R, lt_of_le_of_ne (hcol.1 i' j) hi'0.symm,
            fun _ ↦ lt_of_le_of_ne (hcol.le_one i' j) hi'1⟩
        · push Not at hcol_frac
          by_contra hall_le0
          push Not at hall_le0
          have hsum := hcol.2 j
          have hzero : ∀ i ∈ Finset.univ, A i j = 0 := by
            intro i _
            by_cases hi : i ∈ R
            · by_contra hne
              have hpos : 0 < A i j := lt_of_le_of_ne (hcol.1 i j) (Ne.symm hne)
              rcases (hall_le0 i hi hpos).1 with ⟨i', hi'0, hi'1⟩
              exact hi'1 (hcol_frac i' hi'0)
            · exact hR_zero i hi j
          rw [Finset.sum_eq_zero hzero] at hsum
          norm_num at hsum
      let i₀ : Fin l → Fin k := fun j ↦ (hcol_ex j).choose
      have hi₀_mem : ∀ j, i₀ j ∈ R := fun j ↦ (hcol_ex j).choose_spec.1
      have hi₀_pos : ∀ j, 0 < A (i₀ j) j := fun j ↦ (hcol_ex j).choose_spec.2.1
      have hi₀_jstar_lt : A (i₀ j_star) j_star < 1 :=
        (hcol_ex j_star).choose_spec.2.2 ⟨i_star, hne0, hne1⟩
      let E : Matrix (Fin k) (Fin l) ℝ := Matrix.of fun i j ↦ if i = i₀ j then (1 : ℝ) else 0
      have hE_mem : E ∈ classicalChannel n k l :=
        ⟨⟨⟨fun i j ↦ by simp only [E, Matrix.of_apply]; split_ifs <;> norm_num,
           fun j ↦ by simp [E, Matrix.of_apply]⟩,
          fun i j ↦ by simp only [E, Matrix.of_apply]; split_ifs <;> simp⟩,
         ⟨R, hR_card, fun i hi j ↦ by
           simp only [E, Matrix.of_apply, ite_eq_right_iff]
           rintro rfl; exact absurd (hi₀_mem j) hi⟩⟩
      let t : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin l ↦ A (i₀ j) j)
      have ht_pos : 0 < t := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hi₀_pos j
      have ht_lt_one : t < 1 :=
        lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ j_star)) hi₀_jstar_lt
      have ht_le : ∀ j : Fin l, t ≤ A (i₀ j) j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
      have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
      let B : Matrix (Fin k) (Fin l) ℝ := (1 - t)⁻¹ • (A - t • E)
      have hB_col : IsColStochastic B := by
        refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
        · simp only [B, E, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
          refine mul_nonneg (inv_nonneg.mpr h1mt_pos.le) ?_
          split_ifs with hi
          · subst hi; linarith [ht_le j]
          · linarith [hcol.1 i j]
        · simp only [B, E, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
            ← Finset.mul_sum, Finset.sum_sub_distrib, hcol.2 j, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          field_simp
      have hB_zero : ∀ i ∉ R, ∀ j, B i j = 0 := fun i hi j ↦ by
        have hne : i ≠ i₀ j := fun h ↦ hi (h ▸ hi₀_mem j)
        simp [B, E, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, hR_zero i hi j, hne]
      have hB_sub : (Finset.univ.filter fun p : Fin k × Fin l ↦ B p.1 p.2 ≠ 0 ∧ B p.1 p.2 ≠ 1) ⊂
          (Finset.univ.filter fun p : Fin k × Fin l ↦ A p.1 p.2 ≠ 0 ∧ A p.1 p.2 ≠ 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨fun hA0 ↦ hp.1 ?_, fun hA1 ↦ hp.2 ?_⟩
          · have hne : p.1 ≠ i₀ p.2 := fun h ↦ (hi₀_pos p.2).ne' (h ▸ hA0)
            simp [B, E, hA0, hne]
          · by_cases hpeq : p.1 = i₀ p.2
            · rw [hpeq] at hA1
              simp only [B, E, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, hpeq,
                ↓reduceIte, hA1, mul_one, smul_eq_mul]
              exact inv_mul_cancel₀ h1mt_pos.ne'
            · exfalso
              have hsum := hcol.2 p.2
              have hge : A p.1 p.2 + A (i₀ p.2) p.2 ≤ ∑ i', A i' p.2 :=
                Finset.add_le_sum (fun i' _ ↦ hcol.1 i' p.2) (Finset.mem_univ _)
                  (Finset.mem_univ _) hpeq
              linarith [hi₀_pos p.2]
        · intro heq
          obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (fun j : Fin l ↦ A (i₀ j) j)
          have hmemA : (i₀ j_min, j_min) ∈
              Finset.univ.filter fun p : Fin k × Fin l ↦ A p.1 p.2 ≠ 0 ∧ A p.1 p.2 ≠ 1 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(hi₀_pos j_min).ne', by linarith⟩
          have hB0 : B (i₀ j_min) j_min = 0 := by
            have : B (i₀ j_min) j_min = (1 - t)⁻¹ * (A (i₀ j_min) j_min - t * 1) := by
              simp [B, E]
            rw [this, ← hj_min]; ring
          have hnotB : (i₀ j_min, j_min) ∉
              Finset.univ.filter fun p : Fin k × Fin l ↦ B p.1 p.2 ≠ 0 ∧ B p.1 p.2 ≠ 1 := by
            simp [hB0]
          rw [heq] at hnotB
          exact hnotB hmemA
      have hB_lt : countNonZeroOne B < m := by
        rw [← hm]; exact Finset.card_lt_card hB_sub
      have hA_eq : A = t • E + (1 - t) • B := by
        ext i j
        simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        have hne : 1 - t ≠ 0 := h1mt_pos.ne'
        field_simp; ring
      rw [hA_eq]
      exact (convex_convexHull ℝ (classicalChannel n k l)) (subset_convexHull ℝ _ hE_mem)
        (ih (countNonZeroOne B) hB_lt hB_col hB_zero rfl) ht_pos.le h1mt_pos.le (by ring)

/-- Any transition matrix afforded by `channelOfConvexBody S` lies in the convex hull of
matrices afforded by the classical channel with `linDim S` states. -/
theorem channelOfConvexBody_subset_convexHull_classical_linDim
    {S : Set V} [Nonempty (affineSpan ℝ S)] {k l : ℕ} (hl : 0 < l) :
    channelOfConvexBody S k l ⊆ convexHull ℝ (classicalChannel (linDim S) k l) := by
  rintro A ⟨e, x, he, hx, rfl⟩
  let M_of : (Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin l) ℝ :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f i (x j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have himg : M_of e ∈ convexHull ℝ (M_of '' {f | IsExtremalPartitionOfUnity S k f}) := by
    rw [← M_of.image_convexHull]
    exact ⟨e, isPartitionOfUnity_mem_convexHull_extremal he, rfl⟩
  refine convexHull_min ?_ (convex_convexHull ℝ (classicalChannel (linDim S) k l)) himg
  rintro _ ⟨f, hf, rfl⟩
  apply mem_convexHull_classicalChannel_of_hasAtMostNonzeroRows hl
  · refine ⟨fun i j ↦ hf.1.1 i (x j) (hx j), fun j ↦ ?_⟩
    have hsum : ∑ i : Fin k, f i (x j) = 1 := by rw [← sum_affineMap_apply, hf.1.2]; rfl
    exact hsum
  · classical
    refine ⟨Finset.univ.filter fun i : Fin k ↦ f i ≠ 0, ?_, fun i hi j ↦ ?_⟩
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_nonzero_le_linDim_of_isExtremalPartitionOfUnity hf
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      change f i (x j) = 0; rw [hi]; rfl

/-- **Theorem 1.2 (Part 1a)**: The information storability of a compact state space `S` is at
most its signalling dimension. -/
theorem infStor_le_signDim {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    infStor S ≤ (signDim (channelOfConvexBody S) : ℝ) := by
  obtain ⟨_, hsim⟩ := signDim_spec ⟨linDim S, Nat.succ_pos _, fun _ _ _ hl _ hA ↦
    channelOfConvexBody_subset_convexHull_classical_linDim hl hA⟩
  let n := signDim (channelOfConvexBody S)
  let c1 := AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ)
  refine csSup_le ⟨∑ _ : Fin 1, effectMax S c1, ⟨1, fun _ ↦ c1,
    ⟨fun _ _ _ ↦ zero_le_one, by ext z; simp [c1]⟩, rfl⟩⟩ ?_
  rintro _ ⟨k, e, he, rfl⟩
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hatt : ∀ i : Fin k, ∃ x : affineSpan ℝ S, (x : V) ∈ S ∧ e i x = effectMax S (e i) :=
      fun i ↦ effectMax_attained hS_comp hS_ne (e i)
    let x : Fin k → affineSpan ℝ S := fun i ↦ (hatt i).choose
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ e i (x j)
    let Q : Set (Matrix (Fin k) (Fin k) ℝ) := {B | ∑ i : Fin k, B i i ≤ (n : ℝ)}
    have hQ_conv : Convex ℝ Q := fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ by
      calc ∑ i : Fin k, (a • B₁ + b • B₂) i i
          = a * ∑ i : Fin k, B₁ i i + b * ∑ i : Fin k, B₂ i i := by
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              Finset.mul_sum]
        _ ≤ a * (n : ℝ) + b * (n : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hB₁ ha) (mul_le_mul_of_nonneg_left hB₂ hb)
        _ = (n : ℝ) := by rw [← add_mul, hab, one_mul]
    have hsub : classicalChannel n k k ⊆ Q := by
      rintro B ⟨hB01, R, hR_card, hR_zero⟩
      calc ∑ i : Fin k, B i i = ∑ i ∈ R, B i i :=
            (Finset.sum_subset (Finset.subset_univ R) fun i _ hi ↦ hR_zero i hi i).symm
        _ ≤ ∑ _ ∈ R, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hB01.1.le_one i i
        _ = (R.card : ℝ) := by simp
        _ ≤ (n : ℝ) := by exact_mod_cast hR_card
    have hAQ : A ∈ Q := convexHull_min hsub hQ_conv
      (hsim k k hk hk ⟨e, x, he, fun i ↦ (hatt i).choose_spec.1, rfl⟩)
    calc ∑ i : Fin k, effectMax S (e i)
        = ∑ i : Fin k, A i i := Finset.sum_congr rfl fun i _ ↦ (hatt i).choose_spec.2.symm
      _ ≤ (n : ℝ) := hAQ

/-- **Theorem 1.2 (Part 1b)**: The signalling dimension of a state space `S` is at most its
linear dimension `linDim S`. -/
theorem signDim_le_linDim {S : Set V} [Nonempty (affineSpan ℝ S)] :
    signDim (channelOfConvexBody S) ≤ linDim S :=
  signDim_le (Nat.succ_pos _) fun _ _ _ hl _ hA ↦
    channelOfConvexBody_subset_convexHull_classical_linDim hl hA

private lemma exists_offDiag_coupling {n : ℕ} (hn : 1 ≤ n)
    {p a : Fin (n + 1) → ℝ} (hp_nonneg : ∀ r, 0 ≤ p r) (hp_sum : ∑ r, p r = 1)
    (ha_nonneg : ∀ r, 0 ≤ a r) (ha_sum : ∑ r, a r = 1)
    (hpa : ∀ r, p r ≤ 1 - a r) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ r' r, 0 ≤ B r' r) ∧ (∀ r, B r r = 0) ∧
      (∀ r, ∑ r', B r' r = 1) ∧ (∀ r', ∑ r, p r * B r' r = a r') := by
  classical
  have hcard : 1 < Fintype.card (Fin (n + 1)) := by simp; omega
  by_cases ha_one : ∃ r₀ : Fin (n + 1), a r₀ = 1
  · rcases ha_one with ⟨r₀, har₀⟩
    obtain ⟨r₁, hr₁⟩ := Fintype.exists_ne_of_one_lt_card hcard r₀
    have hpr₀ : p r₀ = 0 := le_antisymm (by linarith [hpa r₀]) (hp_nonneg r₀)
    have ha_other : ∀ r' ≠ r₀, a r' = 0 := fun r' hr' ↦ by
      have hle : a r₀ + a r' ≤ ∑ s, a s :=
        Finset.add_le_sum (fun s _ ↦ ha_nonneg s) (Finset.mem_univ _) (Finset.mem_univ _) hr'.symm
      linarith [ha_nonneg r']
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r' r ↦
      if r = r₀ then (if r' = r₁ then 1 else 0) else (if r' = r₀ then 1 else 0)
    refine ⟨B, fun r' r ↦ by simp only [B, Matrix.of_apply]; split_ifs <;> norm_num,
      fun r ↦ by simp only [B, Matrix.of_apply]; split_ifs with hr hr' <;> simp_all,
      fun r ↦ by simp only [B, Matrix.of_apply]; split_ifs <;> simp,
      fun r' ↦ ?_⟩
    simp only [B, Matrix.of_apply]
    rcases eq_or_ne r' r₀ with rfl | hr'
    · have hsum : ∑ r : Fin (n + 1), p r * (if r = r' then (if r' = r₁ then (1 : ℝ) else 0)
          else if r' = r' then 1 else 0) = ∑ r ∈ Finset.univ.erase r', p r := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r')]
        simp only [↓reduceIte, hr₁.symm, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
      rw [hsum, ← Finset.sum_erase_add Finset.univ p (Finset.mem_univ r')] at *
      linarith
    · rw [ha_other r' hr', ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r₀)]
      simp only [↓reduceIte, hpr₀, zero_mul, add_zero]
      exact Finset.sum_eq_zero fun r hr ↦ by simp [Finset.ne_of_mem_erase hr, hr']
  · push Not at ha_one
    have ha_lt_one : ∀ r, a r < 1 := fun r ↦
      lt_of_le_of_ne (ha_sum ▸ Finset.single_le_sum (fun s _ ↦ ha_nonneg s) (Finset.mem_univ r))
        (ha_one r)
    let Off := {q : Fin (n + 1) × Fin (n + 1) // q.1 ≠ q.2}
    let Row := Off ⊕ ((Fin (n + 1) ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))
    let D : Matrix Row Off ℝ := Matrix.of fun idx q ↦ match idx with
      | .inl q' => if q' = q then (-1 : ℝ) else 0
      | .inr (.inl (.inl r)) => if q.1.2 = r then (1 : ℝ) else 0
      | .inr (.inl (.inr r)) => if q.1.2 = r then (-1 : ℝ) else 0
      | .inr (.inr (.inl r')) => if q.1.1 = r' then p q.1.2 else 0
      | .inr (.inr (.inr r')) => if q.1.1 = r' then -p q.1.2 else 0
    let d : Row → ℝ := fun idx ↦ match idx with
      | .inl _ => 0
      | .inr (.inl (.inl _)) => 1
      | .inr (.inl (.inr _)) => -1
      | .inr (.inr (.inl r')) => a r'
      | .inr (.inr (.inr r')) => -a r'
    have hex_x : ∃ x : Off → ℝ, D *ᵥ x ≤ d := by
      rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
      rintro ⟨w, hw_nonneg, hwD, hwd⟩
      let u : Fin (n + 1) → ℝ := fun r ↦ w (.inr (.inl (.inl r))) - w (.inr (.inl (.inr r)))
      let v : Fin (n + 1) → ℝ := fun r' ↦ w (.inr (.inr (.inl r'))) - w (.inr (.inr (.inr r')))
      have huv_nonneg : ∀ r' r : Fin (n + 1), r' ≠ r → 0 ≤ u r + p r * v r' := by
        intro r' r hne
        let q : Off := ⟨(r', r), hne⟩
        have hq := congrFun hwD q
        simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, Matrix.transpose_apply,
          Pi.zero_apply] at hq
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type] at hq
        simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hq
        have hwn : 0 ≤ w (.inl q) := hw_nonneg (.inl q)
        dsimp only [u, v]
        linarith
      have hwd_eq : w ⬝ᵥ d = ∑ r, u r + ∑ r', a r' * v r' := by
        simp only [dotProduct, d, u, v]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type]
        simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_one, mul_neg,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg, mul_add]
        simp_rw [mul_comm (w _) (a _)]
      obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
      let v' : Fin (n + 1) → ℝ := fun r' ↦ v r' - v r₀
      let u' : Fin (n + 1) → ℝ := fun r ↦ u r + v r₀ * p r
      have hv'_nonneg : ∀ r', 0 ≤ v' r' := fun r' ↦ sub_nonneg.mpr (hr₀_min r' (Finset.mem_univ r'))
      have hv'_r₀ : v' r₀ = 0 := sub_self _
      have hu'v'_nonneg : ∀ r' r, r' ≠ r → 0 ≤ u' r + p r * v' r' := fun r' r hne ↦ by
        have h := huv_nonneg r' r hne; dsimp [u', v']; linarith
      have hu'_other : ∀ r, r ≠ r₀ → 0 ≤ u' r := fun r hne ↦ by
        have h := hu'v'_nonneg r₀ r hne.symm; rw [hv'_r₀, mul_zero, add_zero] at h; exact h
      have hsum_eq : ∑ r, u r + ∑ r', a r' * v r' = ∑ r, u' r + ∑ r', a r' * v' r' := by
        have hu_sum : ∑ r, u' r = ∑ r, u r + v r₀ := by
          simp only [u', Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one]
        have hv_sum : ∑ r', a r' * v' r' = ∑ r', a r' * v r' - v r₀ := by
          simp only [v', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha_sum, one_mul]
        linarith
      have htotal_nonneg : 0 ≤ ∑ r, u' r + ∑ r', a r' * v' r' := by
        by_cases hu'_r₀ : 0 ≤ u' r₀
        · exact add_nonneg (Finset.sum_nonneg fun r _ ↦ if hr : r = r₀ then hr ▸ hu'_r₀
              else hu'_other r hr)
            (Finset.sum_nonneg fun r' _ ↦ mul_nonneg (ha_nonneg r') (hv'_nonneg r'))
        · push Not at hu'_r₀
          have hweighted : 0 ≤ ∑ r' ∈ Finset.univ.erase r₀, a r' * (u' r₀ + p r₀ * v' r') :=
            Finset.sum_nonneg fun r' hr' ↦
              mul_nonneg (ha_nonneg r') (hu'v'_nonneg r' r₀ (Finset.ne_of_mem_erase hr'))
          have ha_compl : ∑ r' ∈ Finset.univ.erase r₀, a r' = 1 - a r₀ := by
            rw [← Finset.sum_erase_add Finset.univ a (Finset.mem_univ r₀)] at ha_sum; linarith
          have hrel : 0 ≤ (1 - a r₀) * u' r₀ +
              p r₀ * ∑ r' ∈ Finset.univ.erase r₀, a r' * v' r' := by
            have hexp : ∑ r' ∈ Finset.univ.erase r₀, a r' * (u' r₀ + p r₀ * v' r') =
                (∑ r' ∈ Finset.univ.erase r₀, a r') * u' r₀ +
                  p r₀ * ∑ r' ∈ Finset.univ.erase r₀, a r' * v' r' := by
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
              exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r' _ ↦ by ring)
            rwa [hexp, ha_compl] at hweighted
          have hsum_v' : ∑ r', a r' * v' r' = ∑ r' ∈ Finset.univ.erase r₀, a r' * v' r' := by
            rw [← Finset.sum_erase_add Finset.univ (fun r' ↦ a r' * v' r') (Finset.mem_univ r₀),
              hv'_r₀, mul_zero, add_zero]
          have hsum_u' : u' r₀ ≤ ∑ r, u' r := by
            rw [← Finset.sum_erase_add Finset.univ u' (Finset.mem_univ r₀)]
            linarith [Finset.sum_nonneg fun r (hr : r ∈ Finset.univ.erase r₀) ↦
              hu'_other r (Finset.ne_of_mem_erase hr)]
          rcases eq_or_lt_of_le (hp_nonneg r₀) with hp0 | hp_pos
          · rw [← hp0, zero_mul, add_zero] at hrel
            have h1ma : 1 - a r₀ ≤ 0 := nonpos_of_mul_nonneg_left hrel hu'_r₀
            linarith [ha_lt_one r₀]
          · have hmul : p r₀ * u' r₀ ≥ (1 - a r₀) * u' r₀ :=
              mul_le_mul_of_nonpos_right (hpa r₀) hu'_r₀.le
            have hcomb : 0 ≤ p r₀ * (u' r₀ + ∑ r' ∈ Finset.univ.erase r₀, a r' * v' r') := by
              nlinarith
            have hinner := nonneg_of_mul_nonneg_right hcomb hp_pos
            linarith
      linarith
    rcases hex_x with ⟨x, hx⟩
    refine ⟨Matrix.of fun r' r ↦ if h : r' = r then 0 else x ⟨(r', r), h⟩,
      fun r' r ↦ ?_, fun r ↦ by simp, fun r ↦ ?_, fun r' ↦ ?_⟩
    · simp only [Matrix.of_apply]
      split_ifs with h
      · exact le_rfl
      · have hneg := hx (.inl ⟨(r', r), h⟩)
        simp only [Matrix.mulVec, dotProduct, D, d, Matrix.of_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hneg
        linarith
    · simp only [Matrix.of_apply]
      have hup := hx (.inr (.inl (.inl r)))
      have hlo := hx (.inr (.inl (.inr r)))
      simp only [Matrix.mulVec, dotProduct, D, d, Matrix.of_apply, ite_mul, one_mul, neg_mul,
        zero_mul] at hup hlo
      have hlo' : ∑ q : Off, (if q.1.2 = r then -x q else 0) =
          -(∑ q : Off, if q.1.2 = r then x q else 0) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
      have hcol_sum : ∑ q : Off, (if q.1.2 = r then x q else 0) =
          ∑ r' : Fin (n + 1), if h : r' = r then 0 else x ⟨(r', r), h⟩ := by
        rw [← Finset.sum_filter, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r)]
        simp only [↓reduceDIte, add_zero]
        refine Finset.sum_bij (fun q _ ↦ q.1.1)
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact Finset.mem_erase.mpr ⟨hq ▸ q.2, Finset.mem_univ _⟩)
          (fun q₁ hq₁ q₂ hq₂ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
            exact Subtype.ext (Prod.ext h (hq₁.trans hq₂.symm)))
          (fun r' hr' ↦ ⟨⟨(r', r), (Finset.mem_erase.mp hr').1⟩, by simp, rfl⟩)
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            split_ifs with h
            · exact absurd h (hq ▸ q.2)
            · exact congrArg x (Subtype.ext (Prod.ext rfl hq)))
      linarith
    · simp only [Matrix.of_apply]
      have hup := hx (.inr (.inr (.inl r')))
      have hlo := hx (.inr (.inr (.inr r')))
      simp only [Matrix.mulVec, dotProduct, D, d, Matrix.of_apply, ite_mul, neg_mul,
        zero_mul] at hup hlo
      have hrow_sum : ∑ q : Off, (if q.1.1 = r' then p q.1.2 else 0) * x q =
          ∑ r : Fin (n + 1), p r * (if h : r' = r then 0 else x ⟨(r', r), h⟩) := by
        simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r')]
        simp only [↓reduceDIte, mul_zero, add_zero]
        refine Finset.sum_bij (fun q _ ↦ q.1.2)
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact Finset.mem_erase.mpr ⟨(hq ▸ q.2).symm, Finset.mem_univ _⟩)
          (fun q₁ hq₁ q₂ hq₂ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
            exact Subtype.ext (Prod.ext (hq₁.trans hq₂.symm) h))
          (fun r hr ↦ ⟨⟨(r', r), (Finset.mem_erase.mp hr).1.symm⟩, by simp, rfl⟩)
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            split_ifs with h
            · exact absurd h (hq ▸ q.2)
            · congr 2
              exact Subtype.ext (Prod.ext hq rfl))
      have hup' : ∑ q : Off, (if q.1.1 = r' then p q.1.2 else 0) * x q ≤ a r' := by
        simpa only [ite_mul, zero_mul] using hup
      have hlo' : (∑ q : Off, if q.1.1 = r' then -(p q.1.2 * x q) else 0) =
          -(∑ q : Off, (if q.1.1 = r' then p q.1.2 else 0) * x q) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
      rw [hlo', hrow_sum] at hlo
      rw [hrow_sum] at hup'
      linarith

/-- **Theorem 1.2 (Part 2)**: If `infStor S ≤ affDim S`, then `signDim S ≤ affDim S`. -/
theorem signDim_le_affDim_of_infStor_le_affDim {S : Set V} [Nonempty (affineSpan ℝ S)]
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (hinf : infStor S ≤ (affDim S : ℝ)) :
    signDim (channelOfConvexBody S) ≤ affDim S := by
  classical
  have haff_pos : 1 ≤ affDim S := by
    by_contra h0
    push Not at h0
    have haff0 : affDim S = 0 := Nat.lt_one_iff.mp h0
    let c1 := AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ)
    have h1 : effectMax S c1 = 1 := by
      apply le_antisymm (effectMax_le hS_ne c1 fun _ _ ↦ le_rfl)
      rcases affSub_nonempty hS_ne with ⟨x, hx⟩
      exact le_effectMax hS_comp c1 hx
    have hge1 : (1 : ℝ) ≤ infStor S :=
      calc (1 : ℝ) = ∑ _ : Fin 1, effectMax S c1 := by simp [h1]
        _ ≤ infStor S := sum_effectMax_le_infStor hS_comp hS_ne
            ⟨fun _ _ _ ↦ zero_le_one, by ext z; simp [c1]⟩
    rw [haff0] at hinf
    norm_num at hinf
    linarith
  let n := affDim S
  refine signDim_le haff_pos fun k l _ hl A hA ↦ ?_
  rcases hA with ⟨e, x, he, hx, rfl⟩
  let M_of : (Fin k → (affineSpan ℝ S) →ᵃ[ℝ] ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin l) ℝ :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f i (x j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have himg : M_of e ∈ convexHull ℝ (M_of '' {f | IsExtremalPartitionOfUnity S k f}) := by
    rw [← M_of.image_convexHull]
    exact ⟨e, isPartitionOfUnity_mem_convexHull_extremal he, rfl⟩
  refine convexHull_min ?_ (convex_convexHull ℝ (classicalChannel n k l)) himg
  rintro _ ⟨f, hf, rfl⟩
  let nz := Finset.univ.filter fun i : Fin k ↦ f i ≠ 0
  have hnz_le : nz.card ≤ n + 1 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_nonzero_le_linDim_of_isExtremalPartitionOfUnity hf
  have hcol_Mf : IsColStochastic (M_of f) :=
    ⟨fun i j ↦ hf.1.1 i (x j) (hx j),
     fun j ↦ by have hsum : ∑ i : Fin k, f i (x j) = 1 := by
                  rw [← sum_affineMap_apply, hf.1.2]; rfl
                exact hsum⟩
  by_cases hle_n : nz.card ≤ n
  · exact mem_convexHull_classicalChannel_of_hasAtMostNonzeroRows hl hcol_Mf
      ⟨nz, hle_n, fun i hi j ↦ by
        simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        change f i (x j) = 0; rw [hi]; rfl⟩
  · have hnz_eq : nz.card = n + 1 := by omega
    let emb := nz.orderIsoOfFin hnz_eq
    let f' : Fin (n + 1) → (affineSpan ℝ S) →ᵃ[ℝ] ℝ := fun r ↦ f (emb r).1
    have hf'_pu : IsPartitionOfUnity S (n + 1) f' := by
      refine ⟨fun r z hz ↦ hf.1.1 (emb r).1 z hz, ?_⟩
      have hsum_nz : ∑ i ∈ nz, f i = AffineMap.const ℝ (affineSpan ℝ S) (1 : ℝ) := by
        rw [← hf.1.2]
        exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
      rw [← hsum_nz]
      exact Finset.sum_bij (fun r _ ↦ (emb r).1) (fun r _ ↦ (emb r).2)
        (fun _ _ _ _ h ↦ emb.injective (Subtype.ext h))
        (fun i hi ↦ ⟨emb.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    let m : Fin (n + 1) → ℝ := fun r ↦ effectMax S (f' r)
    have hm_le_one : ∀ r, m r ≤ 1 := fun r ↦ effectMax_le_one hS_ne hf'_pu r
    have hm_sum : ∑ r, m r ≤ (n : ℝ) :=
      le_trans (sum_effectMax_le_infStor hS_comp hS_ne hf'_pu) hinf
    let C : ℝ := ∑ r : Fin (n + 1), (1 - m r)
    have hC_ge_one : 1 ≤ C := by
      simp only [C, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      linarith
    have hC_pos : 0 < C := by linarith
    let p : Fin (n + 1) → ℝ := fun r ↦ (1 - m r) / C
    have hp_nonneg : ∀ r, 0 ≤ p r := fun r ↦ div_nonneg (sub_nonneg.mpr (hm_le_one r)) hC_pos.le
    have hp_sum : ∑ r, p r = 1 := by simp only [p, ← Finset.sum_div]; exact div_self hC_pos.ne'
    have hcoup : ∀ j : Fin l, ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        (∀ r' r, 0 ≤ B r' r) ∧ (∀ r, B r r = 0) ∧
        (∀ r, ∑ r', B r' r = 1) ∧ (∀ r', ∑ r, p r * B r' r = f' r' (x j)) := by
      intro j
      refine exists_offDiag_coupling haff_pos hp_nonneg hp_sum
        (fun r ↦ hf'_pu.1 r (x j) (hx j)) ?_ fun r ↦ ?_
      · have hsum : ∑ r : Fin (n + 1), f' r (x j) = 1 := by
          rw [← sum_affineMap_apply, hf'_pu.2]; rfl
        exact hsum
      · have h1 : p r ≤ 1 - m r := div_le_self (sub_nonneg.mpr (hm_le_one r)) hC_ge_one
        have h2 : f' r (x j) ≤ m r := le_effectMax hS_comp (f' r) (hx j)
        linarith
    let liftMat : Matrix (Fin (n + 1)) (Fin l) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin l) ℝ :=
      { toFun := fun M ↦ Matrix.of fun i j ↦ if hi : i ∈ nz then M (emb.symm ⟨i, hi⟩) j else 0
        map_add' := fun _ _ ↦ by
          ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
        map_smul' := fun _ _ ↦ by
          ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> simp }
    let B : Fin (n + 1) → Matrix (Fin k) (Fin l) ℝ := fun r ↦
      liftMat (Matrix.of fun r' j ↦ (hcoup j).choose r' r)
    have hB_mem : ∀ r : Fin (n + 1), B r ∈ convexHull ℝ (classicalChannel n k l) := by
      intro r
      apply mem_convexHull_classicalChannel_of_hasAtMostNonzeroRows hl
      · refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
        · simp only [B, liftMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          split_ifs
          · exact (hcoup j).choose_spec.1 _ _
          · exact le_rfl
        · simp only [B, liftMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          have hsum_nz : (∑ i : Fin k,
              if hi : i ∈ nz then (hcoup j).choose (emb.symm ⟨i, hi⟩) r else 0) =
              ∑ r' : Fin (n + 1), (hcoup j).choose r' r := by
            rw [← Finset.sum_subset (Finset.subset_univ nz) (fun i _ hi ↦ dite_eq_right hi)]
            refine Finset.sum_bij (fun i hi ↦ emb.symm ⟨i, hi⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val (emb.symm.injective h))
              (fun r' _ ↦ ⟨(emb r').1, (emb r').2, by simp⟩)
              (fun i hi ↦ dite_eq_left hi)
          rw [hsum_nz, (hcoup j).choose_spec.2.2.1 r]
      · refine ⟨nz.erase (emb r).1, ?_, fun i hi j ↦ ?_⟩
        · rw [Finset.card_erase_of_mem (emb r).2, hnz_eq]; omega
        · simp only [B, liftMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          split_ifs with hinz
          · have heq_i : i = (emb r).1 := by
              by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, hinz⟩)
            have hsymm_eq : emb.symm ⟨i, hinz⟩ = r := emb.injective (by
              rw [emb.apply_symm_apply]; exact Subtype.ext heq_i)
            rw [hsymm_eq]
            exact (hcoup j).choose_spec.2.1 r
          · rfl
    have hMf_eq : M_of f = ∑ r : Fin (n + 1), p r • B r := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      change f i (x j) = ∑ r : Fin (n + 1),
        p r * (if hi : i ∈ nz then (hcoup j).choose (emb.symm ⟨i, hi⟩) r else 0)
      split_ifs with hi
      · have h_eq : f i (x j) = f' (emb.symm ⟨i, hi⟩) (x j) := by simp [f']
        rw [h_eq, ← (hcoup j).choose_spec.2.2.2 (emb.symm ⟨i, hi⟩)]
      · simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [hi]
    rw [hMf_eq]
    simpa [Finset.centerMass, hp_sum] using
      Finset.centerMass_mem_convexHull Finset.univ (fun r _ ↦ hp_nonneg r) (by linarith)
        (fun r _ ↦ subset_convexHull ℝ _ (hB_mem r))

end Theorem1_2

end

end Papers.arxiv_2101_10985
