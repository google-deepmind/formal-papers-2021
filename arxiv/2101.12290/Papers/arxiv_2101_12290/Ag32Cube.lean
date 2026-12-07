module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidRelaxation.Obstruction
public import Papers.arxiv_2101_12290.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour


/-!
# Binary Affine Cube `AG(3, 2)` and Relaxation `AG(3, 2)'` (`arXiv:2101.12290v1` §2)

This module constructs the coordinate realization of the binary affine cube $AG(3, 2)$ and its
circuit–hyperplane relaxation $AG(3, 2)'$ from Section 2 and Figure 3
of Lamar Chidiac and Winfried Hochstättler's *Independent Hyperplanes in
Oriented Paving Matroids* (`arXiv:2101.12290v1`), bridges them via explicit `Matroid.Iso`
equivalences to canonical `Matroid.ag32Matroid` and `Matroid.ag32PrimeMatroid`, and proves
uniqueness of circuit–hyperplane relaxation of $AG(3, 2)$ up to matroid isomorphism.

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex`,
Section 2 and Figure 3:

- Cube coordinates and affine binary matroid: `ag32CubeVec`, `ag32CubeVecInv`, `ag32CubeMatroid`,
  `ag32CubeMatroid_rank`, `ag32CubeMatroid_isPaving`, `ag32CubeMatroid_simple`,
  `ag32CubeMatroid_isCircuitHyperplane_iff`.
- Relaxed and twisted planes: `ag32RelaxedPlane`, `ag32TwistedPlane`, `ag32CubePrimeMatroid`,
  `ag32CubePrimeMatroid_rank`.
- Canonical bridges and uniqueness of relaxation: `ag32CubeMatroidIsoAg32Matroid`,
  `ag32CubePrimeMatroidIsoAg32PrimeMatroid`, `ag32CubeMatroid_relax_isIso_ag32PrimeMatroid`,
  `ag32Matroid_relax_isIso_ag32PrimeMatroid`.
-/

public section

open Set Matroid Submodule

namespace Papers.arxiv_2101_12290

/-! ### 1. Binary Affine Cube `AG(3, 2)` and Relaxation `AG(3, 2)'` (Figure 3) -/

section BinaryAffineCube

/-- Affine binary coordinates `(x/2, y/2, z/2, 1) : Fin 4 → ZMod 2` for the `8` vertices
`1..8` (0-indexed `0..7`) of Figure 3. -/
def ag32CubeVec : Fin 8 → (Fin 4 → ZMod 2)
  | 0 => ![0, 0, 1, 1]
  | 1 => ![1, 0, 1, 1]
  | 2 => ![1, 0, 0, 1]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![0, 1, 1, 1]
  | 5 => ![1, 1, 1, 1]
  | 6 => ![1, 1, 0, 1]
  | 7 => ![0, 1, 0, 1]

/-- Unfolded definition of `ag32CubeVec`. -/
theorem ag32CubeVec_def :
    ag32CubeVec = fun i : Fin 8 ↦ match i with
      | 0 => ![0, 0, 1, 1]
      | 1 => ![1, 0, 1, 1]
      | 2 => ![1, 0, 0, 1]
      | 3 => ![0, 0, 0, 1]
      | 4 => ![0, 1, 1, 1]
      | 5 => ![1, 1, 1, 1]
      | 6 => ![1, 1, 0, 1]
      | 7 => ![0, 1, 0, 1] := by rfl

/-- Vertex `0` (Figure 3 label `1`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_zero : ag32CubeVec 0 = ![0, 0, 1, 1] := by rfl
/-- Vertex `1` (Figure 3 label `2`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_one : ag32CubeVec 1 = ![1, 0, 1, 1] := by rfl
/-- Vertex `2` (Figure 3 label `3`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_two : ag32CubeVec 2 = ![1, 0, 0, 1] := by rfl
/-- Vertex `3` (Figure 3 label `4`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_three : ag32CubeVec 3 = ![0, 0, 0, 1] := by rfl
/-- Vertex `4` (Figure 3 label `5`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_four : ag32CubeVec 4 = ![0, 1, 1, 1] := by rfl
/-- Vertex `5` (Figure 3 label `6`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_five : ag32CubeVec 5 = ![1, 1, 1, 1] := by rfl
/-- Vertex `6` (Figure 3 label `7`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_six : ag32CubeVec 6 = ![1, 1, 0, 1] := by rfl
/-- Vertex `7` (Figure 3 label `8`) of `ag32CubeVec`. -/
@[simp] theorem ag32CubeVec_seven : ag32CubeVec 7 = ![0, 1, 0, 1] := by rfl

/-- Homogeneous coordinate `3` of every vertex in `ag32CubeVec` is `1`. -/
@[simp]
theorem ag32CubeVec_last (i : Fin 8) : ag32CubeVec i 3 = 1 := by
  fin_cases i <;> rfl

/-- The `8` affine binary cube vectors `ag32CubeVec` are pairwise distinct. -/
theorem ag32CubeVec_injective : Function.Injective ag32CubeVec := by
  decide

/-- Coordinate decoding map inverse to `ag32CubeVec` on affine binary vectors with last
coordinate `1`. -/
def ag32CubeVecInv (w : Fin 4 → ZMod 2) : Fin 8 :=
  if w 0 = 0 then
    if w 1 = 0 then if w 2 = 1 then 0 else 3 else if w 2 = 1 then 4 else 7
  else
    if w 1 = 0 then if w 2 = 1 then 1 else 2 else if w 2 = 1 then 5 else 6

/-- Unfolded definition of `ag32CubeVecInv`. -/
theorem ag32CubeVecInv_def :
    ag32CubeVecInv = fun w : Fin 4 → ZMod 2 ↦
      if w 0 = 0 then
        if w 1 = 0 then if w 2 = 1 then 0 else 3 else if w 2 = 1 then 4 else 7
      else
        if w 1 = 0 then if w 2 = 1 then 1 else 2 else if w 2 = 1 then 5 else 6 := by rfl

/-- Left-inverse property of `ag32CubeVecInv` with respect to `ag32CubeVec`. -/
@[simp]
theorem ag32CubeVecInv_ag32CubeVec (i : Fin 8) :
    ag32CubeVecInv (ag32CubeVec i) = i := by
  fin_cases i <;> decide

/-- Right-inverse property of `ag32CubeVecInv` on vectors with last coordinate `1`. -/
theorem ag32CubeVec_ag32CubeVecInv {w : Fin 4 → ZMod 2} (hw : w 3 = 1) :
    ag32CubeVec (ag32CubeVecInv w) = w := by
  have hall : ∀ (a b c : ZMod 2),
      ag32CubeVec (ag32CubeVecInv ![a, b, c, 1]) = ![a, b, c, 1] := by decide
  have hw_eq : w = ![w 0, w 1, w 2, 1] := by
    ext k; fin_cases k <;> simp [hw]
  rw [hw_eq]
  exact hall (w 0) (w 1) (w 2)

/-- The binary affine cube `AG(3, 2)` realized on `Fin 8` from Figure 3. -/
def ag32CubeMatroid : Matroid (Fin 8) :=
  Matroid.vectorMatroid (ZMod 2) ag32CubeVec Set.univ

/-- Unfolded definition of `ag32CubeMatroid`. -/
theorem ag32CubeMatroid_def :
    ag32CubeMatroid = Matroid.vectorMatroid (ZMod 2) ag32CubeVec Set.univ := by rfl

/-- Ground set of `ag32CubeMatroid`. -/
@[simp]
theorem ag32CubeMatroid_ground : ag32CubeMatroid.E = Set.univ := by rfl

/-- Finiteness of `ag32CubeMatroid`. -/
instance instFiniteAg32CubeMatroid : ag32CubeMatroid.Finite := ⟨Set.finite_univ⟩

/-- Ground-set cardinality of `ag32CubeMatroid`. -/
theorem ag32CubeMatroid_ncard_ground : ag32CubeMatroid.E.ncard = 8 := by
  rw [ag32CubeMatroid_ground, ncard_univ, Nat.card_fin]

/-- The `4`-element twisted plane `{1, 3, 4, 6}` (1-indexed `{2, 4, 5, 7}`) relaxed to form
`ag32CubePrimeMatroid`, whose four `3`-element subsets are the independent hyperplanes of Section 2.
-/
def ag32RelaxedPlane : Set (Fin 8) := {1, 3, 4, 6}

/-- Unfolded definition of `ag32RelaxedPlane`. -/
theorem ag32RelaxedPlane_def : ag32RelaxedPlane = ({1, 3, 4, 6} : Set (Fin 8)) := by rfl

/-- The remaining `4`-element twisted plane `{0, 2, 5, 7}` (1-indexed `{1, 8, 3, 6}`) of Figure 3.
-/
def ag32TwistedPlane : Set (Fin 8) := {0, 2, 5, 7}

/-- Unfolded definition of `ag32TwistedPlane`. -/
theorem ag32TwistedPlane_def : ag32TwistedPlane = ({0, 2, 5, 7} : Set (Fin 8)) := by rfl

private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- Every subset of `ag32CubeMatroid` of cardinality at most `3` is independent. -/
theorem ag32CubeMatroid_indep_of_ncard_le_three {I : Set (Fin 8)} (hI : I.ncard ≤ 3) :
    ag32CubeMatroid.Indep I := by
  classical
  rw [ag32CubeMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  let _ : Fintype I := Fintype.ofFinite I
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  by_contra hci
  let S : Finset I := Finset.univ.filter fun x ↦ c x = 1
  have hiS : i ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (zmod2_eq_zero_or_one (c i)).resolve_left hci
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hiS⟩
  have hScard_le : S.card ≤ 3 := by
    refine (Finset.card_le_univ S).trans ?_
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hS_sum : ∑ x ∈ S, ag32CubeVec x.1 = 0 := by
    rw [← hc]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hcx : c x = 1 := (Finset.mem_filter.mp hx).2
      rw [hcx, one_smul]
    · intro x _ hxS
      have hcx0 : c x = 0 := (zmod2_eq_zero_or_one (c x)).resolve_right
        fun h1 ↦ hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
      rw [hcx0, zero_smul]
  have hlast := congr_fun hS_sum 3
  simp only [Finset.sum_apply, ag32CubeVec_last, Finset.sum_const, nsmul_eq_mul, mul_one,
    Pi.zero_apply] at hlast
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h1 | h2 | h3
  · rw [h1, Nat.cast_one] at hlast
    exact one_ne_zero hlast
  · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
    rw [hSab, Finset.sum_pair hab] at hS_sum
    have heq : ag32CubeVec a.1 = ag32CubeVec b.1 := by
      ext k
      have hk := congr_fun hS_sum k
      simp only [Pi.add_apply, Pi.zero_apply] at hk
      exact (by decide : ∀ u v : ZMod 2, u + v = 0 → u = v) _ _ hk
    exact hab (Subtype.ext (ag32CubeVec_injective heq))
  · rw [h3] at hlast
    exact (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) hlast

private lemma ag32CubeMatroid_indep_basis0 :
    ag32CubeMatroid.Indep ({0, 3, 5, 7} : Set (Fin 8)) := by
  rw [ag32CubeMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
  let f : Fin 4 → ({0, 3, 5, 7} : Set (Fin 8)) :=
    ![⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]
  let e : Fin 4 ≃ ({0, 3, 5, 7} : Set (Fin 8)) :=
    { toFun := f
      invFun := fun x ↦
        if x.1 = 0 then 0 else if x.1 = 3 then 1 else if x.1 = 5 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        rcases hx with rfl | rfl | rfl | rfl <;> rfl) }
  rw [← linearIndependent_equiv e]
  have hcomp : (fun x : ({0, 3, 5, 7} : Set (Fin 8)) ↦ ag32CubeVec x.1) ∘ e =
      fun i : Fin 4 ↦ ag32CubeVec (f i).1 := rfl
  rw [hcomp]
  refine Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun i j ↦
    ag32CubeVec (f i).1 j) ?_
  rw [Matrix.det_fin_four]
  decide

/-- `ag32CubeMatroid` has rank `4`. -/
theorem ag32CubeMatroid_rank : ag32CubeMatroid.rank = 4 := by
  have hle : ag32CubeMatroid.rank ≤ 4 := by
    rw [ag32CubeMatroid_def, Matroid.vectorMatroid_rank_eq_finrank]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (ZMod 2))
  have hge : 4 ≤ ag32CubeMatroid.rank := by
    have hcard : ({0, 3, 5, 7} : Set (Fin 8)).ncard = 4 := by
      rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
        ncard_insert_of_notMem (by decide), ncard_singleton]
    rw [← hcard, ← ag32CubeMatroid_indep_basis0.rk_eq_ncard]
    exact ag32CubeMatroid.rk_le_rank _
  omega

/-- `ag32CubeMatroid` is a paving matroid. -/
theorem ag32CubeMatroid_isPaving : ag32CubeMatroid.IsPaving := by
  rw [Matroid.isPaving_iff_forall_indep]
  intro I _ hlt
  rw [← ag32CubeMatroid.cast_rank_eq, ag32CubeMatroid_rank,
    ← (Set.toFinite I).cast_ncard_eq] at hlt
  have hnat : I.ncard < 4 := Nat.cast_lt.mp hlt
  exact ag32CubeMatroid_indep_of_ncard_le_three (by omega)

/-- `ag32CubeMatroid` is simple. -/
theorem ag32CubeMatroid_simple : ag32CubeMatroid.Simple :=
  ag32CubeMatroid_isPaving.simple_of_three_le_rank (by rw [ag32CubeMatroid_rank]; omega)

/-- Any dependent `4`-element subset `S` of `ag32CubeMatroid` satisfies
`∑ x ∈ S, ag32CubeVec x = 0`. -/
theorem ag32CubeVec_sum_four_zero_of_dep {S : Finset (Fin 8)} (hcard : S.card = 4)
    (hdep : ¬ ag32CubeMatroid.Indep (S : Set (Fin 8))) :
    ∑ x ∈ S, ag32CubeVec x = 0 := by
  classical
  rw [ag32CubeMatroid_def, Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ _),
    Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc, i, hci⟩ := hdep
  let T : Finset (S : Set (Fin 8)) := Finset.univ.filter fun x ↦ c x = 1
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (zmod2_eq_zero_or_one (c i)).resolve_left hci⟩
  have hT_sum : ∑ x ∈ T, ag32CubeVec x.1 = 0 := by
    rw [← hc]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2, one_smul]
    · intro x _ hxT
      have hcx0 : c x = 0 := (zmod2_eq_zero_or_one (c x)).resolve_right
        fun h1 ↦ hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
      rw [hcx0, zero_smul]
  by_cases hTu : T = Finset.univ
  · rw [hTu] at hT_sum
    have hattach : (Finset.univ : Finset (S : Set (Fin 8))) = S.attach := rfl
    rw [hattach] at hT_sum
    exact (Finset.sum_attach S ag32CubeVec).symm.trans hT_sum
  · have hTlt : T.card < 4 := by
      have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTu⟩)
      have huniv : (Finset.univ : Finset (S : Set (Fin 8))).card = S.card := Finset.card_attach
      omega
    let U : Set (Fin 8) := Subtype.val '' (T : Set (S : Set (Fin 8)))
    have hUcard : U.ncard ≤ 3 := by
      rw [ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
      omega
    have hUind := ag32CubeMatroid_indep_of_ncard_le_three hUcard
    rw [ag32CubeMatroid_def, Matroid.vectorMatroid_indep_iff] at hUind
    let emb : T → U := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
      have hv : x.1.1 = y.1.1 := congrArg (fun z : U ↦ z.1) hxy
      exact Subtype.ext (Subtype.ext hv)
    have hTli : LinearIndependent (ZMod 2) (fun x : T ↦ ag32CubeVec x.1.1) :=
      hUind.2.comp emb hemb_inj
    have hsum_univ : ∑ x : T, (1 : ZMod 2) • ag32CubeVec x.1.1 = 0 := by
      have h1 : (∑ x : T, (1 : ZMod 2) • ag32CubeVec x.1.1) =
          ∑ x ∈ T.attach, ag32CubeVec x.1.1 := by simp
      rw [h1]
      exact (Finset.sum_attach T (fun x : (S : Set (Fin 8)) ↦ ag32CubeVec x.1)).trans hT_sum
    have h0 := Fintype.linearIndependent_iff.mp hTli (fun _ ↦ 1) hsum_univ ⟨i, hiT⟩
    exact absurd h0 one_ne_zero

private lemma ag32CubeMatroid_not_indep_of_sum_four_zero {S : Finset (Fin 8)}
    (hcard : S.card = 4) (hsum : ∑ x ∈ S, ag32CubeVec x = 0) :
    ¬ ag32CubeMatroid.Indep (S : Set (Fin 8)) := by
  intro hind
  rw [ag32CubeMatroid_def, Matroid.vectorMatroid_indep_iff] at hind
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hsum_univ : ∑ x : (S : Set (Fin 8)), (1 : ZMod 2) • ag32CubeVec x.1 = 0 := by
    have h1 : (∑ x : (S : Set (Fin 8)), (1 : ZMod 2) • ag32CubeVec x.1) =
        ∑ x ∈ S.attach, ag32CubeVec x.1 := by simp
    rw [h1]
    exact (Finset.sum_attach S ag32CubeVec).trans hsum
  have h0 := Fintype.linearIndependent_iff.mp hind.2 (fun _ ↦ 1) hsum_univ ⟨x₀, hx₀⟩
  exact one_ne_zero h0

/-- A subset `H : Set (Fin 8)` is a circuit–hyperplane of `ag32CubeMatroid` if and only if
`H.ncard = 4` and the `4` binary vectors `ag32CubeVec x` (`x ∈ H`) sum to `0`. -/
theorem ag32CubeMatroid_isCircuitHyperplane_iff {H : Set (Fin 8)} :
    ag32CubeMatroid.IsCircuitHyperplane H ↔
      H.ncard = 4 ∧ ∑ x ∈ (Set.toFinite H).toFinset, ag32CubeVec x = 0 := by
  let S : Finset (Fin 8) := (Set.toFinite H).toFinset
  have hSH : (S : Set (Fin 8)) = H := Set.Finite.coe_toFinset _
  have hScard : S.card = H.ncard := (ncard_eq_toFinset_card H (Set.toFinite H)).symm
  constructor
  · intro hCH
    have hcard : H.ncard = 4 := hCH.ncard_eq_rank.trans ag32CubeMatroid_rank
    refine ⟨hcard, ag32CubeVec_sum_four_zero_of_dep (hScard.trans hcard) ?_⟩
    rw [hSH]
    exact hCH.isCircuit.not_indep
  · rintro ⟨hcard, hsum⟩
    have hsumS : ∑ x ∈ S, ag32CubeVec x = 0 := hsum
    have hS4 : S.card = 4 := hScard.trans hcard
    have hnot_indep : ¬ ag32CubeMatroid.Indep H := by
      rw [← hSH]
      exact ag32CubeMatroid_not_indep_of_sum_four_zero hS4 hsumS
    have hdep : ag32CubeMatroid.Dep H := (not_indep_iff (subset_univ H)).mp hnot_indep
    have hC : ag32CubeMatroid.IsCircuit H := by
      rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨hdep, fun e heH ↦ ag32CubeMatroid_indep_of_ncard_le_three ?_⟩
      have := ncard_sdiff_singleton_add_one heH (Set.toFinite H)
      omega
    obtain ⟨hHhyp, _, _⟩ := ag32CubeMatroid_isPaving.isHyperplane_closure_of_dep_finite
      hdep (hcard.trans ag32CubeMatroid_rank.symm)
    have hsub : H ⊆ ag32CubeMatroid.closure H := ag32CubeMatroid.subset_closure H (subset_univ H)
    by_cases hEq : ag32CubeMatroid.closure H = H
    · exact ⟨hC, hEq ▸ hHhyp⟩
    · exfalso
      obtain ⟨z, hzcl, hzH⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub (Ne.symm hEq))
      obtain ⟨e₀, he₀H⟩ := nonempty_of_ncard_ne_zero (by omega : H.ncard ≠ 0)
      have hH_cl : ag32CubeMatroid.closure (H \ {e₀}) = ag32CubeMatroid.closure H :=
        (ag32CubeMatroid.mem_closure_sdiff_singleton_iff_closure he₀H (mem_univ e₀)).mp
          (hC.mem_closure_sdiff_singleton_of_mem he₀H)
      have hzcl' : z ∈ ag32CubeMatroid.closure (H \ {e₀}) := hH_cl.symm ▸ hzcl
      have hnot_ins : ¬ ag32CubeMatroid.Indep (insert z (H \ {e₀})) := fun hind ↦
        ((hC.sdiff_singleton_indep he₀H).notMem_closure_iff_of_notMem
          (fun h ↦ hzH h.1) (mem_univ z) |>.mpr hind) hzcl'
      let S' : Finset (Fin 8) := insert z (S.erase e₀)
      have he₀S : e₀ ∈ S := (Set.Finite.mem_toFinset _).mpr he₀H
      have hzS : z ∉ S := fun h ↦ hzH ((Set.Finite.mem_toFinset _).mp h)
      have hS'_coe : (S' : Set (Fin 8)) = insert z (H \ {e₀}) := by
        ext x; simp [S', S, mem_sdiff, mem_singleton_iff]
      have hS'4 : S'.card = 4 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ hzS (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem he₀S, hS4]
      have hsum' : ∑ x ∈ S', ag32CubeVec x = 0 :=
        ag32CubeVec_sum_four_zero_of_dep hS'4 (hS'_coe.symm ▸ hnot_ins)
      have hzeq : ag32CubeVec z = ag32CubeVec e₀ := by
        ext k
        have h1 := congr_fun hsumS k
        have h2 := congr_fun hsum' k
        rw [← Finset.insert_erase he₀S,
          Finset.sum_insert (Finset.notMem_erase e₀ S)] at h1
        rw [Finset.sum_insert (fun h ↦ hzS (Finset.mem_of_mem_erase h))] at h2
        simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
        exact (by decide : ∀ a b r : ZMod 2, a + r = 0 → b + r = 0 → a = b) _ _ _ h2 h1
      exact hzH (ag32CubeVec_injective hzeq ▸ he₀H)

/-- `ag32RelaxedPlane = {1, 3, 4, 6}` is a circuit–hyperplane of `ag32CubeMatroid`. -/
theorem isCircuitHyperplane_ag32RelaxedPlane :
    ag32CubeMatroid.IsCircuitHyperplane ag32RelaxedPlane := by
  rw [ag32CubeMatroid_isCircuitHyperplane_iff]
  have hfin : (Set.toFinite ag32RelaxedPlane).toFinset = ({1, 3, 4, 6} : Finset (Fin 8)) := by
    ext x; simp [ag32RelaxedPlane_def]
  refine ⟨?_, ?_⟩
  · rw [ncard_eq_toFinset_card _ (Set.toFinite _), hfin]; decide
  · rw [hfin]; decide

/-- `ag32TwistedPlane = {0, 2, 5, 7}` is a circuit–hyperplane of `ag32CubeMatroid`. -/
theorem isCircuitHyperplane_ag32TwistedPlane :
    ag32CubeMatroid.IsCircuitHyperplane ag32TwistedPlane := by
  rw [ag32CubeMatroid_isCircuitHyperplane_iff]
  have hfin : (Set.toFinite ag32TwistedPlane).toFinset = ({0, 2, 5, 7} : Finset (Fin 8)) := by
    ext x; simp [ag32TwistedPlane_def]
  refine ⟨?_, ?_⟩
  · rw [ncard_eq_toFinset_card _ (Set.toFinite _), hfin]; decide
  · rw [hfin]; decide

/-- The matroid `AG(3, 2)'` on `Fin 8` from Figure 3, obtained from
`ag32CubeMatroid` by relaxing `ag32RelaxedPlane = {1, 3, 4, 6}` (vertices `{2, 4, 5, 7}`). -/
noncomputable def ag32CubePrimeMatroid : Matroid (Fin 8) :=
  ag32CubeMatroid.relax ag32RelaxedPlane

/-- Unfolded definition of `ag32CubePrimeMatroid`. -/
theorem ag32CubePrimeMatroid_def :
    ag32CubePrimeMatroid = ag32CubeMatroid.relax ag32RelaxedPlane := by rfl

/-- Ground set of `ag32CubePrimeMatroid`. -/
@[simp]
theorem ag32CubePrimeMatroid_ground : ag32CubePrimeMatroid.E = Set.univ := by
  rw [ag32CubePrimeMatroid_def, Matroid.relax_ground, ag32CubeMatroid_ground]

/-- Finiteness of `ag32CubePrimeMatroid`. -/
instance instFiniteAg32CubePrimeMatroid : ag32CubePrimeMatroid.Finite := by
  rw [ag32CubePrimeMatroid_def]; infer_instance

/-- Ground-set cardinality of `ag32CubePrimeMatroid`. -/
theorem ag32CubePrimeMatroid_ncard_ground : ag32CubePrimeMatroid.E.ncard = 8 := by
  rw [ag32CubePrimeMatroid_ground, ncard_univ, Nat.card_fin]

/-- Rank of `ag32CubePrimeMatroid`. -/
theorem ag32CubePrimeMatroid_rank : ag32CubePrimeMatroid.rank = 4 := by
  rw [ag32CubePrimeMatroid_def, isCircuitHyperplane_ag32RelaxedPlane.relax_rank,
    ag32CubeMatroid_rank]

end BinaryAffineCube

/-! ### 2. Canonical Bridge to `Matroid.ag32Matroid` / `Matroid.ag32PrimeMatroid` and Uniqueness -/

section CanonicalBridgeAndUniqueness

private def ag32CubeToCanonicalEquiv : Fin 8 ≃ (Fin 4 ⊕ Fin 4) where
  toFun i :=
    if i = 0 then Sum.inr 2
    else if i = 1 then Sum.inl 2
    else if i = 2 then Sum.inl 0
    else if i = 3 then Sum.inl 1
    else if i = 4 then Sum.inl 3
    else if i = 5 then Sum.inr 1
    else if i = 6 then Sum.inr 0
    else Sum.inr 3
  invFun
    | Sum.inl i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 1 else 4
    | Sum.inr j => if j = 0 then 6 else if j = 1 then 5 else if j = 2 then 0 else 7
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    cases x with
    | inl i => fin_cases i <;> rfl
    | inr j => fin_cases j <;> rfl

private def ag32CubeBridgeLinEquiv : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun v := ![v 0 + v 1 + v 2, v 0 + v 1 + v 3, v 2 + v 1, v 1]
  invFun w := ![w 0 + w 2, w 3, w 2 + w 3, w 1 + w 0 + w 2 + w 3]
  map_add' u v := by
    ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> dsimp <;> ring
  left_inv v := by
    ext i; fin_cases i
    · exact (by decide : ∀ a b c : ZMod 2, a + b + c + (c + b) = a) (v 0) (v 1) (v 2)
    · rfl
    · exact (by decide : ∀ b c : ZMod 2, c + b + b = c) (v 1) (v 2)
    · exact (by decide : ∀ a b c d : ZMod 2, a + b + d + (a + b + c) + (c + b) + b = d)
        (v 0) (v 1) (v 2) (v 3)
  right_inv w := by
    ext i; fin_cases i
    · exact (by decide : ∀ a b c : ZMod 2, a + b + c + (b + c) = a) (w 0) (w 2) (w 3)
    · exact (by decide : ∀ a b c d : ZMod 2, a + c + d + (b + a + c + d) = b)
        (w 0) (w 1) (w 2) (w 3)
    · exact (by decide : ∀ b c : ZMod 2, b + c + c = b) (w 2) (w 3)
    · rfl

private lemma ag32CubeBridgeLinEquiv_vec (i : Fin 8) :
    ag32CubeBridgeLinEquiv (ag32CubeVec i) =
      Matroid.ag32Matrix.reducedCols.col (ag32CubeToCanonicalEquiv i) := by
  fin_cases i <;> ext k <;> fin_cases k <;> decide

private lemma ag32CubeMatroid_mapEquiv_eq :
    ag32CubeMatroid.mapEquiv ag32CubeToCanonicalEquiv = Matroid.ag32Matroid := by
  rw [ag32CubeMatroid_def, Matroid.ag32Matroid_def, Matroid.reducedVectorMatroid_def]
  refine Matroid.ext_indep (by simp) fun J _ ↦ ?_
  rw [Matroid.mapEquiv_indep_iff, Matroid.vectorMatroid_indep_iff,
    Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ _),
    and_iff_right (subset_univ _)]
  let g : (ag32CubeToCanonicalEquiv.symm '' J : Set (Fin 8)) ≃ J :=
    { toFun := fun x ↦ ⟨ag32CubeToCanonicalEquiv x.1, by
        rcases x.2 with ⟨y, hy, hxy⟩; rwa [← hxy, Equiv.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨ag32CubeToCanonicalEquiv.symm y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (ag32CubeToCanonicalEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ag32CubeToCanonicalEquiv.apply_symm_apply y.1) }
  have hcomp :
      (fun y : J ↦ fun k ↦ Matroid.ag32Matrix.reducedCols k y.1) ∘ g =
        ag32CubeBridgeLinEquiv.toLinearMap ∘
          (fun x : (ag32CubeToCanonicalEquiv.symm '' J : Set (Fin 8)) ↦ ag32CubeVec x.1) := by
    ext x k
    simpa [g, Matrix.col_apply] using (congr_fun (ag32CubeBridgeLinEquiv_vec x.1) k).symm
  rw [← linearIndependent_equiv g, hcomp,
    LinearMap.linearIndependent_iff ag32CubeBridgeLinEquiv.toLinearMap
      ag32CubeBridgeLinEquiv.ker]

/-- Explicit matroid isomorphism between Figure 3's `ag32CubeMatroid` on `Fin 8` and the canonical
`Matroid.ag32Matroid` on `Fin 4 ⊕ Fin 4`. -/
noncomputable def ag32CubeMatroidIsoAg32Matroid : ag32CubeMatroid.Iso Matroid.ag32Matroid :=
  Matroid.Iso.ofEquiv ag32CubeMatroid_mapEquiv_eq

/-- `ag32CubeMatroid` is isomorphic to `Matroid.ag32Matroid`. -/
theorem ag32CubeMatroid_isIso_ag32Matroid : ag32CubeMatroid.IsIso Matroid.ag32Matroid :=
  ⟨ag32CubeMatroidIsoAg32Matroid⟩

private lemma ag32CubeMatroid_iso_image_relaxedPlane :
    ag32CubeMatroidIsoAg32Matroid.image ag32RelaxedPlane =
      Matroid.singleExchangeSet (0 : Fin 4) (0 : Fin 4) := by
  have hto : ∀ x : ag32CubeMatroid.E,
      (ag32CubeMatroidIsoAg32Matroid.toEquiv x : Fin 4 ⊕ Fin 4) =
        ag32CubeToCanonicalEquiv x.1 := fun _ ↦ rfl
  ext y
  rw [Matroid.Iso.image_def]
  constructor
  · rintro ⟨_, ⟨⟨a, ha⟩, haH, rfl⟩, rfl⟩
    rw [hto]
    change ag32CubeToCanonicalEquiv a ∈ Matroid.singleExchangeSet 0 0
    rw [mem_preimage, ag32RelaxedPlane_def] at haH
    rcases haH with rfl | rfl | rfl | rfl <;> simp [ag32CubeToCanonicalEquiv]
  · intro hy
    let a : Fin 8 := ag32CubeToCanonicalEquiv.symm y
    have haH : a ∈ ag32RelaxedPlane := by
      rw [ag32RelaxedPlane_def]
      cases y with
      | inl i => fin_cases i <;> simp_all [a, ag32CubeToCanonicalEquiv]
      | inr j => fin_cases j <;> simp_all [a, ag32CubeToCanonicalEquiv]
    refine ⟨ag32CubeMatroidIsoAg32Matroid.toEquiv ⟨a, by simp⟩,
      ⟨⟨a, by simp⟩, haH, rfl⟩, ?_⟩
    rw [hto]
    exact ag32CubeToCanonicalEquiv.apply_symm_apply y

/-- Explicit matroid isomorphism between Figure 3's `ag32CubePrimeMatroid` on `Fin 8` and the
canonical `Matroid.ag32PrimeMatroid` on `Fin 4 ⊕ Fin 4`. -/
noncomputable def ag32CubePrimeMatroidIsoAg32PrimeMatroid :
    ag32CubePrimeMatroid.Iso Matroid.ag32PrimeMatroid := by
  rw [ag32CubePrimeMatroid_def, Matroid.ag32PrimeMatroid_def,
    ← ag32CubeMatroid_iso_image_relaxedPlane]
  exact ag32CubeMatroidIsoAg32Matroid.relax isCircuitHyperplane_ag32RelaxedPlane

/-- `ag32CubePrimeMatroid` is isomorphic to `Matroid.ag32PrimeMatroid`. -/
theorem ag32CubePrimeMatroid_isIso_ag32PrimeMatroid :
    ag32CubePrimeMatroid.IsIso Matroid.ag32PrimeMatroid :=
  ⟨ag32CubePrimeMatroidIsoAg32PrimeMatroid⟩

private lemma ag32CubeMatroid_automorphism_of_linearEquiv
    (L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2))
    (hlast : ∀ v : Fin 4 → ZMod 2, (L v) 3 = v 3) :
    ∃ e : ag32CubeMatroid.Iso ag32CubeMatroid,
      ∀ i : Fin 8, (e.toEquiv ⟨i, by simp⟩ : Fin 8) = ag32CubeVecInv (L (ag32CubeVec i)) := by
  let σ : Fin 8 ≃ Fin 8 :=
    { toFun := fun i ↦ ag32CubeVecInv (L (ag32CubeVec i))
      invFun := fun j ↦ ag32CubeVecInv (L.symm (ag32CubeVec j))
      left_inv := fun i ↦ by
        dsimp only
        have h3 : (L (ag32CubeVec i)) 3 = 1 := (hlast _).trans (ag32CubeVec_last i)
        rw [ag32CubeVec_ag32CubeVecInv h3, L.symm_apply_apply, ag32CubeVecInv_ag32CubeVec]
      right_inv := fun j ↦ by
        dsimp only
        have h3 : (L.symm (ag32CubeVec j)) 3 = 1 := by
          have h := (hlast (L.symm (ag32CubeVec j))).symm
          rwa [L.apply_symm_apply, ag32CubeVec_last] at h
        rw [ag32CubeVec_ag32CubeVecInv h3, L.apply_symm_apply, ag32CubeVecInv_ag32CubeVec] }
  have hσvec : ∀ i : Fin 8, ag32CubeVec (σ i) = L (ag32CubeVec i) := fun i ↦
    ag32CubeVec_ag32CubeVecInv ((hlast _).trans (ag32CubeVec_last i))
  have hmap : ag32CubeMatroid.mapEquiv σ = ag32CubeMatroid := by
    rw [ag32CubeMatroid_def]
    refine Matroid.ext_indep (by simp) fun J _ ↦ ?_
    rw [Matroid.mapEquiv_indep_iff, Matroid.vectorMatroid_indep_iff,
      Matroid.vectorMatroid_indep_iff, and_iff_right (subset_univ _),
      and_iff_right (subset_univ _)]
    let g : (σ.symm '' J : Set (Fin 8)) ≃ J :=
      { toFun := fun x ↦ ⟨σ x.1, by rcases x.2 with ⟨y, hy, hxy⟩; rwa [← hxy, σ.apply_symm_apply]⟩
        invFun := fun y ↦ ⟨σ.symm y.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
    have hcomp : (fun y : J ↦ ag32CubeVec y.1) ∘ g =
        L.toLinearMap ∘ (fun x : (σ.symm '' J : Set (Fin 8)) ↦ ag32CubeVec x.1) :=
      funext fun x ↦ hσvec x.1
    rw [← linearIndependent_equiv g, hcomp,
      LinearMap.linearIndependent_iff L.toLinearMap L.ker]
  exact ⟨Matroid.Iso.ofEquiv hmap, fun _ ↦ rfl⟩

private lemma finset_card_three_eq {S : Finset (Fin 8)} (h : S.card = 3) :
    ∃ a b c : Fin 8, a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
  rcases lt_trichotomy a b with hab' | rfl | hba'
  · rcases lt_trichotomy b c with hbc' | rfl | hcb'
    · exact ⟨a, b, c, hab', hbc', rfl⟩
    · exact absurd rfl hbc
    · rcases lt_trichotomy a c with hac' | rfl | hca'
      · refine ⟨a, c, b, hac', hcb', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hac
      · refine ⟨c, a, b, hca', hab', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd rfl hab
  · rcases lt_trichotomy a c with hac' | rfl | hca'
    · refine ⟨b, a, c, hba', hac', ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact absurd rfl hac
    · rcases lt_trichotomy b c with hbc' | rfl | hcb'
      · refine ⟨b, c, a, hbc', hca', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · exact absurd rfl hbc
      · refine ⟨c, b, a, hcb', hba', ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma ag32CubeMatroid_transitivity_circuitHyperplane {H : Set (Fin 8)}
    (hH : ag32CubeMatroid.IsCircuitHyperplane H) :
    ∃ e : ag32CubeMatroid.Iso ag32CubeMatroid, e.image H = ag32RelaxedPlane := by
  obtain ⟨hcard, hsum⟩ := ag32CubeMatroid_isCircuitHyperplane_iff.mp hH
  obtain ⟨d, hdH⟩ := hH.nonempty
  let S₀ : Finset (Fin 8) := ((Set.toFinite H).toFinset).erase d
  have hd_fin : d ∈ (Set.toFinite H).toFinset := (Set.Finite.mem_toFinset _).mpr hdH
  have hS₀card : S₀.card = 3 := by
    rw [Finset.card_erase_of_mem hd_fin, ← ncard_eq_toFinset_card H (Set.toFinite H), hcard]
  obtain ⟨a, b, c, hab, hbc, hS₀eq⟩ := finset_card_three_eq hS₀card
  have had : a ≠ d := Finset.ne_of_mem_erase (hS₀eq ▸ by simp : a ∈ S₀)
  have hbd : b ≠ d := Finset.ne_of_mem_erase (hS₀eq ▸ by simp : b ∈ S₀)
  have hcd : c ≠ d := Finset.ne_of_mem_erase (hS₀eq ▸ by simp : c ∈ S₀)
  have hSfin : (Set.toFinite H).toFinset = {a, b, c, d} := by
    rw [← Finset.insert_erase hd_fin]; change insert d S₀ = _
    rw [hS₀eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hHeq : H = {a, b, c, d} := by
    rw [← Set.Finite.coe_toFinset (Set.toFinite H), hSfin]; simp
  have haH : a ∈ H := hHeq ▸ by simp
  have hbH : b ∈ H := hHeq ▸ by simp
  have hcH : c ∈ H := hHeq ▸ by simp
  rw [hSfin, Finset.sum_insert (by simp [hab.ne, (hab.trans hbc).ne, had]),
    Finset.sum_insert (by simp [hbc.ne, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton] at hsum
  have hd_vec : ag32CubeVec d = ag32CubeVec a + ag32CubeVec b + ag32CubeVec c := by
    ext k; have hk := congr_fun hsum k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    exact (by decide : ∀ x y z w : ZMod 2, x + (y + (z + w)) = 0 → w = x + y + z) _ _ _ _ hk
  obtain ⟨p, -, hp_not⟩ := exists_of_ssubset hH.ssubset_ground
  have hind_abcp : ag32CubeMatroid.Indep ({p, a, b, c} : Set (Fin 8)) := by
    refine (hH.isBase_insert_sdiff hdH ⟨mem_univ p, hp_not⟩).indep.subset fun x hx ↦ ?_
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_insert x _
    · exact mem_insert_of_mem p ⟨haH, had⟩
    · exact mem_insert_of_mem p ⟨hbH, hbd⟩
    · exact mem_insert_of_mem p ⟨hcH, hcd⟩
  rw [ag32CubeMatroid_def, Matroid.vectorMatroid_indep_iff] at hind_abcp
  let f : Fin 4 → ({p, a, b, c} : Set (Fin 8)) :=
    ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩, ⟨p, by simp⟩]
  have hf_inj : Function.Injective f := by
    have hac : a ≠ c := (hab.trans hbc).ne
    have hpa : p ≠ a := fun h ↦ hp_not (h ▸ haH)
    have hpb : p ≠ b := fun h ↦ hp_not (h ▸ hbH)
    have hpc : p ≠ c := fun h ↦ hp_not (h ▸ hcH)
    intro i j hij
    have hv : (f i).1 = (f j).1 := congr_arg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hv
    all_goals first
      | rfl
      | exact absurd hv hab.ne
      | exact absurd hv.symm hab.ne
      | exact absurd hv hbc.ne
      | exact absurd hv.symm hbc.ne
      | exact absurd hv hac
      | exact absurd hv.symm hac
      | exact absurd hv hpa
      | exact absurd hv.symm hpa
      | exact absurd hv hpb
      | exact absurd hv.symm hpb
      | exact absurd hv hpc
      | exact absurd hv.symm hpc
  have hli_src : LinearIndependent (ZMod 2) (fun i : Fin 4 ↦ ag32CubeVec (f i).1) :=
    hind_abcp.2.comp f hf_inj
  let M_src : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ ag32CubeVec (f i).1 j
  let g_tgt : Fin 4 → Fin 8 := ![1, 3, 4, 0]
  let M_tgt : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ ag32CubeVec (g_tgt i) j
  have hdet_src : M_src.det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff,
      Matrix.linearIndependent_col_iff_row]; exact hli_src
  have hu_src : IsUnit M_src.det := isUnit_iff_ne_zero.mpr hdet_src
  have hu_tgt : IsUnit M_tgt.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_four]; decide)
  let A : Matrix (Fin 4) (Fin 4) (ZMod 2) := M_tgt.transpose * (M_src⁻¹).transpose
  let A_inv : Matrix (Fin 4) (Fin 4) (ZMod 2) := M_src.transpose * (M_tgt⁻¹).transpose
  have hAA : A * A_inv = 1 := by
    have h : M_tgt⁻¹ * M_src * M_src⁻¹ * M_tgt = 1 := by
      rw [Matrix.mul_assoc (M_tgt⁻¹), Matrix.mul_nonsing_inv _ hu_src, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hu_tgt]
    simpa [A, A_inv, Matrix.transpose_mul, Matrix.mul_assoc] using congr_arg Matrix.transpose h
  have hA_invA : A_inv * A = 1 := by
    have h : M_src⁻¹ * M_tgt * M_tgt⁻¹ * M_src = 1 := by
      rw [Matrix.mul_assoc (M_src⁻¹), Matrix.mul_nonsing_inv _ hu_tgt, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hu_src]
    simpa [A, A_inv, Matrix.transpose_mul, Matrix.mul_assoc] using congr_arg Matrix.transpose h
  let L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := A.mulVec, invFun := A_inv.mulVec, map_add' := A.mulVec_add
      map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul]
      left_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hA_invA, Matrix.one_mulVec]
      right_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec] }
  have hL_apply : ∀ i : Fin 4, L (ag32CubeVec (f i).1) = ag32CubeVec (g_tgt i) := fun i ↦ by
    change (M_tgt.transpose * (M_src⁻¹).transpose).mulVec (fun j ↦ M_src i j) =
      fun j ↦ M_tgt i j
    have hrow : (fun j ↦ M_src i j) = M_src.transpose.mulVec (Pi.single i 1) := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    have hrow_tgt : (fun j ↦ M_tgt i j) = M_tgt.transpose.mulVec (Pi.single i 1) := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    rw [hrow, hrow_tgt, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hu_src, Matrix.transpose_one, Matrix.mul_one]
  have hlast : ∀ v : Fin 4 → ZMod 2, (L v) 3 = v 3 := by
    have hspan : Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ ag32CubeVec (f i).1) = ⊤ :=
      hli_src.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    intro v
    have hv : v ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ ag32CubeVec (f i).1) :=
      hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ ↦ (L w) 3 = w 3) ?_
      (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun c x _ hx ↦ by simp [hx]) hv
    rintro _ ⟨i, rfl⟩; dsimp only; rw [hL_apply i, ag32CubeVec_last, ag32CubeVec_last]
  obtain ⟨e, he⟩ := ag32CubeMatroid_automorphism_of_linearEquiv L hlast
  refine ⟨e, ?_⟩
  have hLa : L (ag32CubeVec a) = ag32CubeVec 1 := hL_apply 0
  have hLb : L (ag32CubeVec b) = ag32CubeVec 3 := hL_apply 1
  have hLc : L (ag32CubeVec c) = ag32CubeVec 4 := hL_apply 2
  have hLd : L (ag32CubeVec d) = ag32CubeVec 6 := by
    rw [hd_vec, map_add, map_add, hLa, hLb, hLc]; decide
  have hea : (e.toEquiv ⟨a, by simp⟩ : Fin 8) = 1 := by rw [he, hLa, ag32CubeVecInv_ag32CubeVec]
  have heb : (e.toEquiv ⟨b, by simp⟩ : Fin 8) = 3 := by rw [he, hLb, ag32CubeVecInv_ag32CubeVec]
  have hec : (e.toEquiv ⟨c, by simp⟩ : Fin 8) = 4 := by rw [he, hLc, ag32CubeVecInv_ag32CubeVec]
  have hed : (e.toEquiv ⟨d, by simp⟩ : Fin 8) = 6 := by rw [he, hLd, ag32CubeVecInv_ag32CubeVec]
  rw [hHeq, ag32RelaxedPlane_def]; ext y; rw [Matroid.Iso.image_def]
  constructor
  · rintro ⟨_, ⟨⟨x, _⟩, rfl | rfl | rfl | rfl, rfl⟩, rfl⟩ <;> simp [hea, heb, hec, hed]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨e.toEquiv ⟨a, by simp⟩, ⟨⟨a, by simp⟩, Or.inl rfl, rfl⟩, hea⟩
    · exact ⟨e.toEquiv ⟨b, by simp⟩, ⟨⟨b, by simp⟩, Or.inr (Or.inl rfl), rfl⟩, heb⟩
    · exact ⟨e.toEquiv ⟨c, by simp⟩, ⟨⟨c, by simp⟩, Or.inr (Or.inr (Or.inl rfl)), rfl⟩, hec⟩
    · exact ⟨e.toEquiv ⟨d, by simp⟩, ⟨⟨d, by simp⟩, Or.inr (Or.inr (Or.inr rfl)), rfl⟩, hed⟩

/-- **Uniqueness of Relaxation of `AG(3, 2)` (`ag32CubeMatroid`)**: relaxing *any*
circuit–hyperplane `H` of `ag32CubeMatroid` yields a matroid isomorphic to
`Matroid.ag32PrimeMatroid` (and hence to `ag32CubePrimeMatroid`). -/
theorem ag32CubeMatroid_relax_isIso_ag32PrimeMatroid {H : Set (Fin 8)}
    (hH : ag32CubeMatroid.IsCircuitHyperplane H) :
    (ag32CubeMatroid.relax H).IsIso Matroid.ag32PrimeMatroid := by
  obtain ⟨e, he⟩ := ag32CubeMatroid_transitivity_circuitHyperplane hH
  have h1 : (ag32CubeMatroid.relax H).IsIso ag32CubePrimeMatroid := by
    rw [ag32CubePrimeMatroid_def, ← he]
    exact ⟨e.relax hH⟩
  exact h1.trans ag32CubePrimeMatroid_isIso_ag32PrimeMatroid

/-- **Uniqueness of Relaxation of `Matroid.ag32Matroid`**: relaxing *any* circuit–hyperplane `H`
of the canonical `Matroid.ag32Matroid` yields a matroid isomorphic to `Matroid.ag32PrimeMatroid`.
-/
theorem ag32Matroid_relax_isIso_ag32PrimeMatroid {H : Set (Fin 4 ⊕ Fin 4)}
    (hH : Matroid.ag32Matroid.IsCircuitHyperplane H) :
    (Matroid.ag32Matroid.relax H).IsIso Matroid.ag32PrimeMatroid := by
  let e := ag32CubeMatroidIsoAg32Matroid.symm
  have hH' : ag32CubeMatroid.IsCircuitHyperplane (e.image H) :=
    (e.isCircuitHyperplane_image_iff hH.subset_ground).mpr hH
  have h1 : (Matroid.ag32Matroid.relax H).IsIso (ag32CubeMatroid.relax (e.image H)) :=
    ⟨e.relax hH⟩
  exact h1.trans (ag32CubeMatroid_relax_isIso_ag32PrimeMatroid hH')

end CanonicalBridgeAndUniqueness

end Papers.arxiv_2101_12290
