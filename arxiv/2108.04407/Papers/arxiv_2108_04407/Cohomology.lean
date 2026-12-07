module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Reynolds $n$-Lie
   algebras and NS-$n$-Lie algebras", arXiv:2108.04407 (v2), https://arxiv.org/abs/2108.04407,
   DOI: https://doi.org/10.1080/00927872.2022.2113403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FilippovAlgebra.Cohomology
public import Papers.arxiv_2108_04407.ReynoldsOperator

/-!
# Cohomology of Reynolds Operators on Filippov Algebras

Formalization of Section 2.2 (`main.tex`, lines 552–673) of
Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*,
`arXiv:2108.04407v2`, under standard Lean axioms.

Given a Reynolds operator `R` on an $n$-ary Filippov ($n$-Lie) algebra `L` over a commutative ring
`K`, we construct the Kasymov representation `reynoldsRepresentation R` of the induced $n$-Lie
algebra `ReynoldsInduced R` on `L`, study the associated Takhtajan coboundary operator `d_R` and
its explicit closed $1$-cochain characterization, define the degree-$0$ differential
`reynoldsZeroDifferential R : ⋀[K]^(n - 1) L →ₗ[K] (L →ₗ[K] L)`, prove that every `δ_R(X)` is a
$1$-cocycle, and assemble the graded Reynolds cochain complex `(ReynoldsCochain R,
reynoldsCoboundary R)` together with its cocycle, coboundary, and cohomology `K`-modules.

## Main declarations
- `Papers.arxiv_2108_04407.reynoldsRepAlternating`,
  `Papers.arxiv_2108_04407.reynoldsRepresentation`,
  `Papers.arxiv_2108_04407.IsReynoldsOperator.reynoldsRepresentation`
- `Papers.arxiv_2108_04407.reynoldsInducedCoboundary`,
  `Papers.arxiv_2108_04407.reynoldsCochainOneEquiv`,
  `Papers.arxiv_2108_04407.one_cocycle_reynolds_iff`,
  `Papers.arxiv_2108_04407.one_cocycle_reynolds_iff_update`
- `Papers.arxiv_2108_04407.reynoldsZeroDifferential`,
  `Papers.arxiv_2108_04407.derivation_reynolds_cocycle_eq`,
  `Papers.arxiv_2108_04407.reynoldsZeroDifferential_mem_cocycles`,
  `Papers.arxiv_2108_04407.coboundary_reynoldsZeroDifferential_eq_zero`
- `Papers.arxiv_2108_04407.ReynoldsCochain`,
  `Papers.arxiv_2108_04407.reynoldsCoboundary`,
  `Papers.arxiv_2108_04407.reynoldsCoboundary_comp_reynoldsCoboundary`,
  `Papers.arxiv_2108_04407.reynoldsCocycles`,
  `Papers.arxiv_2108_04407.reynoldsCoboundaries`,
  `Papers.arxiv_2108_04407.reynoldsCoboundaries_le_cocycles`,
  `Papers.arxiv_2108_04407.ReynoldsCohomology`,
  `Papers.arxiv_2108_04407.reynoldsCohomologyClass`

## Source correspondence
- Lemma 2.10 (``, `main.tex` L554–610): `reynoldsRepAlternating`,
  `reynoldsRepresentation`, `IsReynoldsOperator.reynoldsRepresentation`.
- Coboundary operator `d_R` & closed `1`-cochains (`main.tex` L611–628):
  `reynoldsInducedCoboundary`, `reynoldsInducedCoboundary_snoc_ιMulti`,
  `reynoldsCochainOneEquiv`, `one_cocycle_reynolds_iff`, `one_cocycle_reynolds_iff_update`.
- Degree-`0` differential `δ_R` & Proposition 2.11 (``, `main.tex` L630–640):
  `reynoldsZeroDifferential`, `reynoldsZeroDifferential_mem_cocycles`,
  `coboundary_reynoldsZeroDifferential_eq_zero`.
- Theorem 2.12 (``, `main.tex` L642–661) & Definition 2.13 (`main.tex`
  L662–669): `ReynoldsCochain`, `reynoldsCoboundary`,
  `reynoldsCoboundary_apply_reynoldsCoboundary`, `reynoldsCoboundary_comp_reynoldsCoboundary`,
  `reynoldsCocycles`, `reynoldsCoboundaries`, `reynoldsCoboundaries_le_cocycles`,
  `ReynoldsCohomology`, `reynoldsCohomologyClass`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_04407

open Algebra
open scoped Matrix

/-! ### 1. Representation Induced by a Reynolds Operator (``) -/

section Representation
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

private theorem reynoldsSlotSumRaw_eq (f : L →ₗ[K] L) (v : Fin (n - 1) → L) :
    (∑ i : Fin (n - 1),
      FilippovAlgebra.adAlternating K n L (Function.update (f ∘ v) i (v i))) =
    (∑ i : Fin (n - 1),
      (FilippovAlgebra.adAlternating K n L).toMultilinearMap.compLinearMap
        (fun r : Fin (n - 1) ↦ if r = i then (LinearMap.id : L →ₗ[K] L) else f)) v := by
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap]
  congr 1; ext r; rcases eq_or_ne r i with rfl | hri <;> simp [*]

private def reynoldsSlotSumAlternating (f : L →ₗ[K] L) :
    L [⋀^Fin (n - 1)]→ₗ[K] Module.End K L where
  toFun u :=
    ∑ i : Fin (n - 1), FilippovAlgebra.adAlternating K n L (Function.update (f ∘ u) i (u i))
  map_update_add' u j a b := by
    simp only [reynoldsSlotSumRaw_eq f]; exact MultilinearMap.map_update_add _ u j a b
  map_update_smul' u j c a := by
    simp only [reynoldsSlotSumRaw_eq f]; exact MultilinearMap.map_update_smul _ u j c a
  map_eq_zero_of_eq' u a b hEq hab := by
    let α := FilippovAlgebra.adAlternating K n L
    change (∑ i : Fin (n - 1), α (Function.update (f ∘ u) i (u i))) = 0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : (∑ i ∈ (Finset.univ.erase a).erase b,
        α (Function.update (f ∘ u) i (u i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ α.map_eq_zero_of_eq _ ?_ hab
      have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hib : i ≠ b := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hia.symm, Function.update_of_ne hib.symm, hEq]
    have hswap : Function.update (f ∘ u) b (u b) =
        Function.update (f ∘ u) a (u a) ∘ Equiv.swap a b := by
      ext r; rcases eq_or_ne r a with rfl | hra
      · simp [Function.update_of_ne hab, Function.update_of_ne hab.symm, hEq]
      · rcases eq_or_ne r b with rfl | hrb
        · simp [hEq]
        · simp [Equiv.swap_apply_of_ne_of_ne hra hrb, hra, hrb]
    rw [hrest, add_zero, hswap, α.map_swap _ hab, add_neg_cancel]

/-- Alternating `(n - 1)`-multilinear operator map `ϱ_R` on `ReynoldsInduced R` with values in
`Module.End K L`:
`ϱ_R(x₁, …, x_{n-1})(z) = [R x₁, …, R x_{n-1}, z] + R [R x₁, …, R x_{n-1}, z]`
`- ∑ i, R [R x₁, …, xᵢ, …, R x_{n-1}, z]`. -/
def reynoldsRepAlternating (R : ReynoldsOperator K n L) :
    (ReynoldsInduced R) [⋀^Fin (n - 1)]→ₗ[K] Module.End K L :=
  let v : ReynoldsInduced R →ₗ[K] L := (ReynoldsInduced.linearEquiv R).symm.toLinearMap
  let α := FilippovAlgebra.adAlternating K n L
  let mR : Module.End K L →ₗ[K] Module.End K L := LinearMap.mulLeft K R.toLinearMap
  (α.compLinearMap (R.toLinearMap ∘ₗ v)) +
    mR.compAlternatingMap (α.compLinearMap (R.toLinearMap ∘ₗ v)) -
    (mR.compAlternatingMap (reynoldsSlotSumAlternating R.toLinearMap)).compLinearMap v

/-- Unapplied formula for `reynoldsRepAlternating R x` in `Module.End K L`. -/
theorem reynoldsRepAlternating_def (R : ReynoldsOperator K n L)
    (x : Fin (n - 1) → ReynoldsInduced R) :
    reynoldsRepAlternating R x =
      FilippovAlgebra.adAlternating K n L (fun i ↦ R (x i).val) +
        R.toLinearMap ∘ₗ FilippovAlgebra.adAlternating K n L (fun i ↦ R (x i).val) -
        ∑ i : Fin (n - 1), R.toLinearMap ∘ₗ FilippovAlgebra.adAlternating K n L
          (Function.update (fun j ↦ R (x j).val) i (x i).val) := by
  ext z
  simp [reynoldsRepAlternating, reynoldsSlotSumAlternating, Function.comp_def,
    LinearMap.sum_apply]

@[simp, grind =]
theorem reynoldsRepAlternating_apply (R : ReynoldsOperator K n L)
    (x : Fin (n - 1) → ReynoldsInduced R) (z : L) :
    reynoldsRepAlternating R x z =
      FilippovAlgebra.adAlternating K n L (fun i ↦ R (x i).val) z +
        R (FilippovAlgebra.adAlternating K n L (fun i ↦ R (x i).val) z) -
        ∑ i : Fin (n - 1), R (FilippovAlgebra.adAlternating K n L
          (Function.update (fun j ↦ R (x j).val) i (x i).val) z) := by
  rw [reynoldsRepAlternating_def]; simp [LinearMap.sum_apply]

/-- Explicit `Fin.snoc` bracket formula for `reynoldsRepAlternating` at positive arity `m + 1`. -/
@[grind =]
theorem reynoldsRepAlternating_succ_apply {m : ℕ} {L' : Type*} [AddCommGroup L'] [Module K L']
    [FilippovAlgebra K (m + 1) L'] (R : ReynoldsOperator K (m + 1) L')
    (x : Fin m → ReynoldsInduced R) (z : L') :
    reynoldsRepAlternating R x z =
      FilippovAlgebra.bracket K (Fin.snoc (fun i ↦ R (x i).val) z) +
        R (FilippovAlgebra.bracket K (Fin.snoc (fun i ↦ R (x i).val) z)) -
        ∑ i : Fin m, R (FilippovAlgebra.bracket K
          (Fin.snoc (Function.update (fun j ↦ R (x j).val) i (x i).val) z)) := by
  rw [reynoldsRepAlternating_apply]; rfl

/-- Intertwining property `ϱ_R(x)(R z) = R [R x₁, …, R x_{n-1}, z]` for every `x` and `z`. -/
theorem reynoldsRepAlternating_apply_reynolds (R : ReynoldsOperator K n L)
    (x : Fin (n - 1) → ReynoldsInduced R) (z : L) :
    reynoldsRepAlternating R x (R z) =
      R (FilippovAlgebra.adAlternating K n L (fun i ↦ R (x i).val) z) := by
  revert x; rcases n with _ | m <;> intro x
  · rw [reynoldsRepAlternating_apply]; simp
  · dsimp at x
    rw [reynoldsRepAlternating_succ_apply, FilippovAlgebra.adAlternating_apply]
    let u : Fin (m + 1) → L := Fin.snoc (fun i ↦ (x i).val) z
    have hRu : (R ∘ u) = Fin.snoc (fun i ↦ R (x i).val) (R z) := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [u]
    have hid := R.bracket_comp_eq_update u
    rw [hRu, Fin.sum_univ_castSucc] at hid
    have hcast (i : Fin m) :
        Function.update (Fin.snoc (α := fun _ ↦ L) (fun j ↦ R (x j).val) (R z))
            i.castSucc (u i.castSucc) =
          Fin.snoc (Function.update (fun j ↦ R (x j).val) i (x i).val) (R z) := by
      ext j; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne.symm]) (fun r ↦ ?_) j
      rcases eq_or_ne r i with rfl | hri <;> simp [u, *]
    have hlast :
        Function.update (Fin.snoc (α := fun _ ↦ L) (fun j ↦ R (x j).val) (R z))
            (Fin.last m) (u (Fin.last m)) = Fin.snoc (fun j ↦ R (x j).val) z := by
      ext j; refine Fin.lastCases (by simp [u]) (fun r ↦ by simp) j
    simp_rw [hcast, hlast] at hid
    nth_rw 1 [hid]; abel

section SuccTwoHelpers
variable {m : ℕ} {L₂ : Type*} [AddCommGroup L₂] [Module K L₂] [FilippovAlgebra K (m + 2) L₂]

private def repA (R : ReynoldsOperator K (m + 2) L₂) (u : Fin (m + 1) → L₂) : Module.End K L₂ :=
  FilippovAlgebra.adAlternating K (m + 2) L₂ (R ∘ u)

private def repC (R : ReynoldsOperator K (m + 2) L₂) (u : Fin (m + 1) → L₂) : Module.End K L₂ :=
  (∑ i : Fin (m + 1),
    FilippovAlgebra.adAlternating K (m + 2) L₂ (Function.update (R ∘ u) i (u i))) -
    FilippovAlgebra.adAlternating K (m + 2) L₂ (R ∘ u)

private theorem rep_eq_sub_comp_repC (R : ReynoldsOperator K (m + 2) L₂)
    (x : Fin (m + 1) → ReynoldsInduced R) :
    reynoldsRepAlternating R x =
      repA R (ReynoldsInduced.val ∘ x) - R.toLinearMap ∘ₗ repC R (ReynoldsInduced.val ∘ x) := by
  ext z
  rw [reynoldsRepAlternating_apply]
  simp only [repA, repC, Function.comp_def, LinearMap.sub_apply, LinearMap.comp_apply,
    R.toLinearMap_apply, LinearMap.sum_apply, map_sub, map_sum]
  abel

private theorem rep_comp_rep (R : ReynoldsOperator K (m + 2) L₂)
    (x y : Fin (m + 1) → ReynoldsInduced R) :
    reynoldsRepAlternating R x ∘ₗ reynoldsRepAlternating R y =
      let u := ReynoldsInduced.val ∘ x
      let v := ReynoldsInduced.val ∘ y
      repA R u ∘ₗ repA R v -
        R.toLinearMap ∘ₗ (repC R u ∘ₗ repA R v + repA R u ∘ₗ repC R v) := by
  ext z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    R.toLinearMap_apply, map_add]
  have hy : reynoldsRepAlternating R y z =
      repA R (ReynoldsInduced.val ∘ y) z - R (repC R (ReynoldsInduced.val ∘ y) z) := by
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply, R.toLinearMap_apply] using
      congr($(rep_eq_sub_comp_repC R y) z)
  have hxA : reynoldsRepAlternating R x (repA R (ReynoldsInduced.val ∘ y) z) =
      repA R (ReynoldsInduced.val ∘ x) (repA R (ReynoldsInduced.val ∘ y) z) -
        R (repC R (ReynoldsInduced.val ∘ x) (repA R (ReynoldsInduced.val ∘ y) z)) := by
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply, R.toLinearMap_apply] using
      congr($(rep_eq_sub_comp_repC R x) (repA R (ReynoldsInduced.val ∘ y) z))
  rw [hy, map_sub, hxA, reynoldsRepAlternating_apply_reynolds]
  simp only [repA, Function.comp_def]; abel

private theorem adInduced_val_eq (R : ReynoldsOperator K (m + 2) L₂)
    (x : Fin (m + 1) → ReynoldsInduced R) (b : ReynoldsInduced R) :
    (FilippovAlgebra.adAlternating K (m + 2) (ReynoldsInduced R) x b).val =
      repA R (ReynoldsInduced.val ∘ x) b.val + repC R (ReynoldsInduced.val ∘ x) (R b.val) := by
  let u := ReynoldsInduced.val ∘ x
  change (FilippovAlgebra.bracket K (Fin.snoc x b)).val = _
  rw [ReynoldsInduced.val_bracket, reynoldsInducedBracket_apply_update]
  have hval : ReynoldsInduced.val ∘ Fin.snoc x b = Fin.snoc u b.val := by
    ext j; refine Fin.lastCases (by simp [u]) (fun i ↦ by simp [u]) j
  have hRval : R.toLinearMap ∘ Fin.snoc u b.val = Fin.snoc (R ∘ u) (R b.val) := by
    ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
  rw [hval, hRval, Fin.sum_univ_castSucc]
  have hcast (i : Fin (m + 1)) :
      Function.update (Fin.snoc (α := fun _ ↦ L₂) (R ∘ u) (R b.val))
          i.castSucc (Fin.snoc (α := fun _ ↦ L₂) u b.val i.castSucc) =
        Fin.snoc (Function.update (R ∘ u) i (u i)) (R b.val) := by
    ext j; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne.symm]) (fun r ↦ ?_) j
    rcases eq_or_ne r i with rfl | hri <;> simp [*]
  have hlast :
      Function.update (Fin.snoc (α := fun _ ↦ L₂) (R ∘ u) (R b.val))
          (Fin.last (m + 1)) (Fin.snoc (α := fun _ ↦ L₂) u b.val (Fin.last (m + 1))) =
        Fin.snoc (R ∘ u) b.val := by
    ext j; refine Fin.lastCases (by simp) (fun r ↦ by simp [(Fin.castSucc_lt_last r).ne]) j
  simp_rw [hcast, hlast]
  simp only [repA, repC, LinearMap.sub_apply, LinearMap.sum_apply,
    FilippovAlgebra.adAlternating_apply]
  abel

private theorem map_adInduced_val_eq (R : ReynoldsOperator K (m + 2) L₂)
    (x : Fin (m + 1) → ReynoldsInduced R) (b : ReynoldsInduced R) :
    R (FilippovAlgebra.adAlternating K (m + 2) (ReynoldsInduced R) x b).val =
      repA R (ReynoldsInduced.val ∘ x) (R b.val) := by
  let u := ReynoldsInduced.val ∘ x
  change R (FilippovAlgebra.bracket K (Fin.snoc x b)).val = _
  rw [ReynoldsInduced.val_bracket, ← R.toLinearMap_apply,
    ← R.isReynolds.bracket_comp_eq_map_reynoldsInducedBracket]
  have hRval : (R.toLinearMap ∘ (ReynoldsInduced.val ∘ Fin.snoc x b)) =
      Fin.snoc (R ∘ u) (R b.val) := by
    ext j; refine Fin.lastCases (by simp [u]) (fun i ↦ by simp [u]) j
  rw [hRval]; rfl

private theorem comp_sum_end {ι : Type*} (s : Finset ι) (g : Module.End K L₂)
    (f : ι → Module.End K L₂) : g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by
  ext z; simp [LinearMap.sum_apply, map_sum]

private theorem sum_comp_end {ι : Type*} (s : Finset ι) (f : ι → Module.End K L₂)
    (g : Module.End K L₂) : (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext z; simp [LinearMap.sum_apply]

private theorem reynoldsRep_commutator (R : ReynoldsOperator K (m + 2) L₂)
    (x y : Fin (m + 1) → ReynoldsInduced R) :
    reynoldsRepAlternating R x ∘ₗ reynoldsRepAlternating R y -
        reynoldsRepAlternating R y ∘ₗ reynoldsRepAlternating R x =
      ∑ i : Fin (m + 1), reynoldsRepAlternating R (Function.update y i
        (FilippovAlgebra.adAlternating K (m + 2) (ReynoldsInduced R) x (y i))) := by
  let u := ReynoldsInduced.val ∘ x
  let v := ReynoldsInduced.val ∘ y
  let α := FilippovAlgebra.adAlternating K (m + 2) L₂
  have hadj (p q : Fin (m + 1) → L₂) :
      α p ∘ₗ α q - α q ∘ₗ α p = ∑ i : Fin (m + 1), α (Function.update q i (α p (q i))) := by
    have h := (FilippovRepresentation.adjoint K (m + 2) L₂).commutator_eq p q
    rw [FilippovRepresentation.toAlternatingMap_adjoint] at h; exact h
  let w (i : Fin (m + 1)) : ReynoldsInduced R :=
    FilippovAlgebra.adAlternating K (m + 2) (ReynoldsInduced R) x (y i)
  have hw_R (i : Fin (m + 1)) : R (w i).val = repA R u (R (v i)) :=
    map_adInduced_val_eq R x (y i)
  have hw_val (i : Fin (m + 1)) : (w i).val = repA R u (v i) + repC R u (R (v i)) :=
    adInduced_val_eq R x (y i)
  have hval_upd (i : Fin (m + 1)) :
      ReynoldsInduced.val ∘ Function.update y i (w i) = Function.update v i (w i).val :=
    Function.comp_update ReynoldsInduced.val y i (w i)
  have hR_upd (i : Fin (m + 1)) :
      R ∘ Function.update v i (w i).val = Function.update (R ∘ v) i (repA R u (R (v i))) := by
    rw [Function.comp_update, hw_R]
  have hA : repA R u ∘ₗ repA R v - repA R v ∘ₗ repA R u =
      ∑ i : Fin (m + 1), repA R (ReynoldsInduced.val ∘ Function.update y i (w i)) := by
    change α (R ∘ u) ∘ₗ α (R ∘ v) - α (R ∘ v) ∘ₗ α (R ∘ u) = _
    rw [hadj (R ∘ u) (R ∘ v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [repA, hval_upd, hR_upd, Function.comp_apply]; rfl
  have hCA_comm : repC R u ∘ₗ repA R v - repA R v ∘ₗ repC R u =
      ∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (repC R u (R (v i)))) := by
    simp only [repC, LinearMap.sub_comp, LinearMap.comp_sub, sum_comp_end, comp_sum_end]
    have hsum_comm :
        (∑ j : Fin (m + 1), α (Function.update (R ∘ u) j (u j)) ∘ₗ α (R ∘ v)) -
          (∑ j : Fin (m + 1), α (R ∘ v) ∘ₗ α (Function.update (R ∘ u) j (u j))) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          α (Function.update (R ∘ v) i (α (Function.update (R ∘ u) j (u j)) (R (v i)))) := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hadj _ (R ∘ v)]; exact Finset.sum_comm
    change (∑ j : Fin (m + 1), α (Function.update (R ∘ u) j (u j)) ∘ₗ α (R ∘ v) -
        α (R ∘ u) ∘ₗ α (R ∘ v)) -
      (∑ j : Fin (m + 1), α (R ∘ v) ∘ₗ α (Function.update (R ∘ u) j (u j)) -
        α (R ∘ v) ∘ₗ α (R ∘ u)) = _
    rw [sub_sub_sub_comm, hsum_comm, hadj (R ∘ u) (R ∘ v), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, α.map_update_sub, α.map_update_sum,
      Function.comp_apply, α]
  have hAC_comm : repA R u ∘ₗ repC R v - repC R v ∘ₗ repA R u =
      (∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (repA R u (v i)))) +
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i,
        α (Function.update (Function.update (R ∘ v) i (repA R u (R (v i)))) j (v j))) -
      (∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (repA R u (R (v i))))) := by
    simp only [repC, LinearMap.comp_sub, LinearMap.sub_comp, comp_sum_end, sum_comp_end]
    change (∑ j : Fin (m + 1), α (R ∘ u) ∘ₗ α (Function.update (R ∘ v) j (v j)) -
        α (R ∘ u) ∘ₗ α (R ∘ v)) -
      (∑ j : Fin (m + 1), α (Function.update (R ∘ v) j (v j)) ∘ₗ α (R ∘ u) -
        α (R ∘ v) ∘ₗ α (R ∘ u)) = _
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, hadj (R ∘ u) (R ∘ v)]
    congr 1
    have hinner :
        (∑ j : Fin (m + 1), (α (R ∘ u) ∘ₗ α (Function.update (R ∘ v) j (v j)) -
          α (Function.update (R ∘ v) j (v j)) ∘ₗ α (R ∘ u))) =
        ∑ j : Fin (m + 1), (α (Function.update (R ∘ v) j (repA R u (v j))) +
          ∑ i ∈ Finset.univ.erase j,
            α (Function.update (Function.update (R ∘ v) i (repA R u (R (v i)))) j (v j))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hadj (R ∘ u) (Function.update (R ∘ v) j (v j)),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp [repA, α]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rw [Function.update_of_ne hij, Function.update_comm hij.symm]; rfl
    rw [hinner, Finset.sum_add_distrib]; congr 1
    simp_rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_sub_distrib]
  have hC : (repC R u ∘ₗ repA R v + repA R u ∘ₗ repC R v) -
        (repC R v ∘ₗ repA R u + repA R v ∘ₗ repC R u) =
      ∑ i : Fin (m + 1), repC R (ReynoldsInduced.val ∘ Function.update y i (w i)) := by
    have hrearr : (repC R u ∘ₗ repA R v + repA R u ∘ₗ repC R v) -
        (repC R v ∘ₗ repA R u + repA R v ∘ₗ repC R u) =
      (repA R u ∘ₗ repC R v - repC R v ∘ₗ repA R u) +
        (repC R u ∘ₗ repA R v - repA R v ∘ₗ repC R u) := by abel
    rw [hrearr, hAC_comm, hCA_comm]
    have hmerge :
        (∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (repA R u (v i)))) +
          (∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (repC R u (R (v i))))) =
        ∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (w i).val) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← α.map_update_add, hw_val]
    have hRHS :
        (∑ i : Fin (m + 1), repC R (ReynoldsInduced.val ∘ Function.update y i (w i))) =
        (∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (w i).val)) +
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i,
          α (Function.update (Function.update (R ∘ v) i (repA R u (R (v i)))) j (v j))) -
        (∑ i : Fin (m + 1), α (Function.update (R ∘ v) i (repA R u (R (v i))))) := by
      simp_rw [repC, hval_upd, hR_upd]
      rw [Finset.sum_sub_distrib]; congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; congr 1
      · simp [α]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hRHS, ← hmerge]; abel
  rw [rep_comp_rep R x y, rep_comp_rep R y x, sub_sub_sub_comm, ← LinearMap.comp_sub,
    hA, hC, comp_sum_end, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (rep_eq_sub_comp_repC R (Function.update y i (w i))).symm

private theorem repC_snoc_eq (R : ReynoldsOperator K (m + 2) L₂) (u : Fin m → L₂) (w : L₂) :
    repC R (Fin.snoc u w) =
      (∑ r : Fin m, FilippovAlgebra.adAlternating K (m + 2) L₂
        (Fin.snoc (Function.update (R ∘ u) r (u r)) (R w))) +
      FilippovAlgebra.adAlternating K (m + 2) L₂ (Fin.snoc (R ∘ u) w) -
      FilippovAlgebra.adAlternating K (m + 2) L₂ (Fin.snoc (R ∘ u) (R w)) := by
  have hRsnoc : R ∘ Fin.snoc u w = Fin.snoc (R ∘ u) (R w) := by
    ext j; refine Fin.lastCases (by simp) (fun r ↦ by simp) j
  simp only [repC, hRsnoc, Fin.sum_univ_castSucc]; congr 1; congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; ext j
    refine Fin.lastCases (by simp [(Fin.castSucc_lt_last r).ne.symm]) (fun s ↦ ?_) j
    rcases eq_or_ne s r with rfl | hsr <;> simp [*]
  · congr 1; ext j
    refine Fin.lastCases (by simp) (fun s ↦ by simp [(Fin.castSucc_lt_last s).ne]) j

private theorem reynoldsRep_snoc_bracket (R : ReynoldsOperator K (m + 2) L₂)
    (x : Fin m → ReynoldsInduced R) (y : Fin (m + 2) → ReynoldsInduced R) :
    reynoldsRepAlternating R (Fin.snoc x (FilippovAlgebra.bracket K y)) =
      ∑ i : Fin (m + 2), (-1 : K) ^ (m + 1 - i.val) •
        (reynoldsRepAlternating R (i.removeNth y) ∘ₗ
          reynoldsRepAlternating R (Fin.snoc x (y i))) := by
  let u := ReynoldsInduced.val ∘ x
  let v := ReynoldsInduced.val ∘ y
  let α := FilippovAlgebra.adAlternating K (m + 2) L₂
  have hadj_snoc (p : Fin m → L₂) (q : Fin (m + 2) → L₂) :
      α (Fin.snoc p (FilippovAlgebra.bracket K q)) =
        ∑ i : Fin (m + 2), (-1 : K) ^ (m + 1 - i.val) •
          (α (i.removeNth q) ∘ₗ α (Fin.snoc p (q i))) := by
    simpa only [FilippovRepresentation.toAlternatingMap_adjoint] using
      (FilippovRepresentation.adjoint K (m + 2) L₂).map_snoc_bracket p q
  have hval_snoc (b : ReynoldsInduced R) :
      ReynoldsInduced.val ∘ Fin.snoc x b = Fin.snoc u b.val := by
    ext j; refine Fin.lastCases (by simp [u]) (fun r ↦ by simp [u]) j
  have hR_rem (i : Fin (m + 2)) : R ∘ i.removeNth v = i.removeNth (R ∘ v) := rfl
  have hR_br : R (FilippovAlgebra.bracket K y).val = FilippovAlgebra.bracket K (R ∘ v) := by
    rw [ReynoldsInduced.val_bracket]
    exact (R.isReynolds.bracket_comp_eq_map_reynoldsInducedBracket v).symm
  have hA : repA R (ReynoldsInduced.val ∘ Fin.snoc x (FilippovAlgebra.bracket K y)) =
      ∑ i : Fin (m + 2), (-1 : K) ^ (m + 1 - i.val) •
        (repA R (i.removeNth v) ∘ₗ repA R (Fin.snoc u (v i))) := by
    have hRlhs : R ∘ (ReynoldsInduced.val ∘ Fin.snoc x (FilippovAlgebra.bracket K y)) =
        Fin.snoc (R ∘ u) (FilippovAlgebra.bracket K (R ∘ v)) := by
      rw [hval_snoc]; ext j; refine Fin.lastCases ?_ (fun r ↦ by simp) j
      simpa only [Function.comp_apply, Fin.snoc_last] using hR_br
    change α (R ∘ (ReynoldsInduced.val ∘ Fin.snoc x (FilippovAlgebra.bracket K y))) = _
    rw [hRlhs, hadj_snoc (R ∘ u) (R ∘ v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hRyi : R ∘ Fin.snoc u (v i) = Fin.snoc (R ∘ u) (R (v i)) := by
      ext j; refine Fin.lastCases (by simp) (fun r ↦ by simp) j
    congr 1; simp only [repA, hR_rem, hRyi, Function.comp_apply]; rfl
  have hC : repC R (ReynoldsInduced.val ∘ Fin.snoc x (FilippovAlgebra.bracket K y)) =
      ∑ i : Fin (m + 2), (-1 : K) ^ (m + 1 - i.val) •
        (repC R (i.removeNth v) ∘ₗ repA R (Fin.snoc u (v i)) +
          repA R (i.removeNth v) ∘ₗ repC R (Fin.snoc u (v i))) := by
    rw [hval_snoc, repC_snoc_eq, hR_br]
    have hval_br : (FilippovAlgebra.bracket K y).val =
        (∑ j : Fin (m + 2), FilippovAlgebra.bracket K (Function.update (R ∘ v) j (v j))) -
          FilippovAlgebra.bracket K (R ∘ v) := by
      rw [ReynoldsInduced.val_bracket, reynoldsInducedBracket_apply_update]; rfl
    have hsnoc_br : α (Fin.snoc (R ∘ u) (FilippovAlgebra.bracket K y).val) =
        (∑ j : Fin (m + 2),
          α (Fin.snoc (R ∘ u) (FilippovAlgebra.bracket K (Function.update (R ∘ v) j (v j))))) -
          α (Fin.snoc (R ∘ u) (FilippovAlgebra.bracket K (R ∘ v))) := by
      have hupd (w : L₂) : Fin.snoc (α := fun _ ↦ L₂) (R ∘ u) w =
          Function.update (Fin.snoc (α := fun _ ↦ L₂) (R ∘ u) (0 : L₂)) (Fin.last m) w := by
        ext j; refine Fin.lastCases (by simp) (fun r ↦ by simp [(Fin.castSucc_lt_last r).ne]) j
      rw [hval_br, hupd (_ - _), α.map_update_sub, α.map_update_sum]; simp_rw [← hupd]
    rw [hsnoc_br]
    have hTerm1 : (∑ r : Fin m, α (Fin.snoc (Function.update (R ∘ u) r (u r))
          (FilippovAlgebra.bracket K (R ∘ v)))) =
        ∑ i : Fin (m + 2), (-1 : K) ^ (m + 1 - i.val) •
          (α (i.removeNth (R ∘ v)) ∘ₗ
            ∑ r : Fin m, α (Fin.snoc (Function.update (R ∘ u) r (u r)) (R (v i)))) := by
      simp_rw [hadj_snoc _ (R ∘ v), comp_sum_end, Finset.smul_sum]; exact Finset.sum_comm
    have hTerm3 : α (Fin.snoc (R ∘ u) (FilippovAlgebra.bracket K (R ∘ v))) =
        ∑ i : Fin (m + 2), (-1 : K) ^ (m + 1 - i.val) •
          (α (i.removeNth (R ∘ v)) ∘ₗ α (Fin.snoc (R ∘ u) (R (v i)))) :=
      hadj_snoc (R ∘ u) (R ∘ v)
    have hTerm2 : (∑ j : Fin (m + 2),
          α (Fin.snoc (R ∘ u) (FilippovAlgebra.bracket K (Function.update (R ∘ v) j (v j))))) =
        ∑ i : Fin (m + 2), (-1 : K) ^ (m + 1 - i.val) •
          (α (i.removeNth (R ∘ v)) ∘ₗ α (Fin.snoc (R ∘ u) (v i)) +
            (∑ s : Fin (m + 1),
              α (Function.update (i.removeNth (R ∘ v)) s (i.removeNth v s))) ∘ₗ
              α (Fin.snoc (R ∘ u) (R (v i)))) := by
      simp_rw [hadj_snoc (R ∘ u) _]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.smul_sum, Fin.sum_univ_succAbove _ i]; congr 1
      have hdiag : i.removeNth (Function.update (R ∘ v) i (v i)) = i.removeNth (R ∘ v) := by
        ext s; simp [Fin.removeNth, Fin.succAbove_ne]
      rw [hdiag, Function.update_self]; congr 1; rw [sum_comp_end]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Function.update_of_ne (i.succAbove_ne s).symm]; congr 2; ext t
      rcases eq_or_ne t s with rfl | hts
      · simp [Fin.removeNth]
      · simp [Fin.removeNth, Function.update_of_ne (Fin.succAbove_right_injective.ne hts),
          Function.update_of_ne hts]
    rw [hTerm1, hTerm2, hTerm3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, ← smul_add, ← smul_sub]; congr 1
    have hRyi : R ∘ Fin.snoc u (v i) = Fin.snoc (R ∘ u) (R (v i)) := by
      ext j; refine Fin.lastCases (by simp) (fun r ↦ by simp) j
    rw [repC_snoc_eq R u (v i)]
    simp only [repA, repC, hR_rem, hRyi, LinearMap.sub_comp, LinearMap.comp_sub,
      LinearMap.comp_add, α]
    abel
  rw [rep_eq_sub_comp_repC R (Fin.snoc x (FilippovAlgebra.bracket K y)), hA, hC, comp_sum_end]
  simp_rw [LinearMap.comp_smul, rep_comp_rep R _ _, hval_snoc, smul_sub]
  rw [Finset.sum_sub_distrib]; rfl

end SuccTwoHelpers

/-- `reynoldsRepAlternating R` defines a Kasymov representation of the induced Filippov algebra
`ReynoldsInduced R` on the underlying `K`-module `L`. -/
def reynoldsRepresentation :
    {n : ℕ} → {L : Type*} → [AddCommGroup L] → [Module K L] → [FilippovAlgebra K n L] →
      (R : ReynoldsOperator K n L) → FilippovRepresentation K n (ReynoldsInduced R) L
  | 0, _, _, _, _, R =>
    { toAlternatingMap := reynoldsRepAlternating R
      commutator_eq' := fun x y ↦ by
        rw [show x = y from funext fun i ↦ i.elim0, sub_self]
        exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
      map_update_bracket' := fun _ k _ ↦ k.elim0 }
  | 1, _, _, _, _, R =>
    { toAlternatingMap := reynoldsRepAlternating R
      commutator_eq' := fun x y ↦ by
        rw [show x = y from funext fun i ↦ i.elim0, sub_self]
        exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
      map_update_bracket' := fun _ k _ ↦ k.elim0 }
  | m + 2, _, _, _, _, R =>
    FilippovRepresentation.ofSnoc (reynoldsRepAlternating R)
      (reynoldsRep_commutator R) (reynoldsRep_snoc_bracket R)

@[simp, grind =]
theorem toAlternatingMap_reynoldsRepresentation (R : ReynoldsOperator K n L) :
    (reynoldsRepresentation R).toAlternatingMap = reynoldsRepAlternating R := by
  rcases n with _ | _ | m <;>
    [rfl; rfl; exact FilippovRepresentation.toAlternatingMap_ofSnoc _ _ _]

/-- Unbundled predicate version constructing the Kasymov representation associated to
`(R : L →ₗ[K] L)` satisfying `IsReynoldsOperator K n R`. -/
def IsReynoldsOperator.reynoldsRepresentation {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R) :
    FilippovRepresentation K n (ReynoldsInduced (ReynoldsOperator.mk R hR)) L :=
  Papers.arxiv_2108_04407.reynoldsRepresentation (ReynoldsOperator.mk R hR)

@[simp, grind =]
theorem IsReynoldsOperator.toAlternatingMap_reynoldsRepresentation {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) :
    hR.reynoldsRepresentation.toAlternatingMap =
      reynoldsRepAlternating (ReynoldsOperator.mk R hR) :=
  Papers.arxiv_2108_04407.toAlternatingMap_reynoldsRepresentation (ReynoldsOperator.mk R hR)

end Representation

/-! ### 2. Coboundary Operator `d_R` and Closed `1`-Cochains -/

section CoboundaryAndOneCocycles
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Takhtajan coboundary operator `d_R` on skew `(k + 1)`-cochains of `ReynoldsInduced R` with
coefficients in `(L, reynoldsRepresentation R)`. -/
noncomputable def reynoldsInducedCoboundary (R : ReynoldsOperator K n L) (k : ℕ) :
    FilippovCohomology.SkewCochain K n (ReynoldsInduced R) L k →ₗ[K]
      FilippovCohomology.SkewCochain K n (ReynoldsInduced R) L (k + 1) :=
  FilippovCohomology.skewCoboundary (reynoldsRepresentation R) k

/-- Definitional unfolding of `reynoldsInducedCoboundary`. -/
theorem reynoldsInducedCoboundary_def (R : ReynoldsOperator K n L) (k : ℕ) :
    reynoldsInducedCoboundary R k =
      FilippovCohomology.skewCoboundary (reynoldsRepresentation R) k := by rfl

@[simp, grind =]
theorem coe_reynoldsInducedCoboundary (R : ReynoldsOperator K n L) (k : ℕ)
    (f : FilippovCohomology.SkewCochain K n (ReynoldsInduced R) L k) :
    (reynoldsInducedCoboundary R k f).1 =
      FilippovCohomology.coboundary (reynoldsRepresentation R) k f.1 :=
  FilippovCohomology.coe_skewCoboundary (reynoldsRepresentation R) k f

/-- Explicit 4-sum Takhtajan formula for `reynoldsInducedCoboundary R k f` evaluated on a pure
wedge `exteriorPower.ιMulti K (n - 1) u` in the final exterior slot. -/
theorem reynoldsInducedCoboundary_snoc_ιMulti (R : ReynoldsOperator K n L) (k : ℕ)
    (f : FilippovCohomology.SkewCochain K n (ReynoldsInduced R) L k)
    (X : Fin k → ⋀[K]^(n - 1) (ReynoldsInduced R)) (u : Fin (n - 1) → ReynoldsInduced R)
    (z : ReynoldsInduced R) :
    let Y := Fin.snoc (α := fun _ ↦ ⋀[K]^(n - 1) (ReynoldsInduced R))
      X (exteriorPower.ιMulti K (n - 1) u)
    (reynoldsInducedCoboundary R k f).1 Y z =
      (∑ j : Fin (k + 1), ∑ r ∈ Finset.univ.filter (j < ·), (-1 : K) ^ (j.val + 1) •
        f.1 (j.removeNth (Function.update Y r
          (FilippovAlgebra.fundamentalMul K n (ReynoldsInduced R) (Y j) (Y r)))) z)
      + (∑ j : Fin (k + 1), (-1 : K) ^ (j.val + 1) •
          f.1 (j.removeNth (α := fun _ ↦ ⋀[K]^(n - 1) (ReynoldsInduced R)) Y)
            (FilippovAlgebra.adExterior K n (ReynoldsInduced R) (Y j) z))
      + (∑ j : Fin (k + 1), (-1 : K) ^ j.val •
          (reynoldsRepresentation R).exteriorAct (Y j)
            (f.1 (j.removeNth (α := fun _ ↦ ⋀[K]^(n - 1) (ReynoldsInduced R)) Y) z))
      + (∑ i : Fin (n - 1), (-1 : K) ^ (k + (n - 1 - i.val)) •
          reynoldsRepAlternating R (FilippovAlgebra.snocRemoveNth i u z) (f.1 X (u i))) := by
  intro Y
  rw [coe_reynoldsInducedCoboundary,
    FilippovCohomology.coboundary_snoc_ιMulti (reynoldsRepresentation R) k f.1 X u z,
    toAlternatingMap_reynoldsRepresentation]

/-- Canonical `K`-linear equivalence identifying degree-`1` skew cochains of `ReynoldsInduced R`
with `K`-linear endomorphisms `L →ₗ[K] L`. -/
def reynoldsCochainOneEquiv (R : ReynoldsOperator K n L) :
    FilippovCohomology.SkewCochain K n (ReynoldsInduced R) L 0 ≃ₗ[K] (L →ₗ[K] L) :=
  (FilippovCohomology.cochainOneEquiv K (ReynoldsInduced R) L n).trans
    (LinearEquiv.arrowCongr (ReynoldsInduced.linearEquiv R).symm (LinearEquiv.refl K L))

@[simp, grind =]
theorem reynoldsCochainOneEquiv_apply (R : ReynoldsOperator K n L)
    (c : FilippovCohomology.SkewCochain K n (ReynoldsInduced R) L 0) (x : L) :
    reynoldsCochainOneEquiv R c x = c.1 ![] ⟨x⟩ := by
  simp [reynoldsCochainOneEquiv]

@[simp, grind =]
theorem reynoldsCochainOneEquiv_symm_apply (R : ReynoldsOperator K n L) (f : L →ₗ[K] L)
    (X : Fin 0 → ⋀[K]^(n - 1) (ReynoldsInduced R)) (a : ReynoldsInduced R) :
    ((reynoldsCochainOneEquiv R).symm f).1 X a = f a.val := by
  simp [reynoldsCochainOneEquiv]

/-- Identifying the Reynolds `1`-cochain embedding under `FilippovCohomology.cochainOneEquiv`
returns the underlying linear map. -/
theorem cochainOneEquiv_reynoldsCochainOneEquiv_symm (R : ReynoldsOperator K n L)
    (f : L →ₗ[K] L) (a : ReynoldsInduced R) :
    FilippovCohomology.cochainOneEquiv K (ReynoldsInduced R) L n
      ((reynoldsCochainOneEquiv R).symm f) a = f a.val := by
  simp [FilippovCohomology.cochainOneEquiv_apply]

/-- Slot-replacement (`Function.update`) characterization of closed `1`-cochains (`1`-cocycles)
for `(ReynoldsInduced R, reynoldsRepresentation R)` when `1 ≤ n`. -/
theorem one_cocycle_reynolds_iff_update (hn : 1 ≤ n) (R : ReynoldsOperator K n L)
    (f : L →ₗ[K] L) :
    (reynoldsCochainOneEquiv R).symm f ∈
        FilippovCohomology.cocycles (reynoldsRepresentation R) 0 ↔
      ∀ x : Fin n → L,
        ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update (R ∘ x) i (f (x i))) =
          ∑ i : Fin n, f (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) -
            f (FilippovAlgebra.bracket K (R ∘ x)) -
            ∑ i : Fin n, R (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (f (x i)))) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              R (FilippovAlgebra.bracket K
                (Function.update (Function.update (R ∘ x) i (x i)) j (f (x j)))) := by
  rw [FilippovCohomology.one_cocycle_iff hn (reynoldsRepresentation R),
    toAlternatingMap_reynoldsRepresentation]
  rcases n with _ | q
  · omega
  · let B := FilippovAlgebra.bracket K (n := q + 1) (L := L)
    have hquant :
        (∀ u : Fin (q + 1) → ReynoldsInduced R,
          FilippovCohomology.cochainOneEquiv K (ReynoldsInduced R) L (q + 1)
              ((reynoldsCochainOneEquiv R).symm f) (FilippovAlgebra.bracket K u) =
            ∑ i : Fin (q + 1), (-1 : K) ^ (q + 1 - 1 - i.val) •
              reynoldsRepAlternating R (FilippovAlgebra.removeNth i u)
                (FilippovCohomology.cochainOneEquiv K (ReynoldsInduced R) L (q + 1)
                  ((reynoldsCochainOneEquiv R).symm f) (u i))) ↔
        ∀ x : Fin (q + 1) → L,
          f (reynoldsInducedBracket K R.toLinearMap x) =
            ∑ i : Fin (q + 1), (-1 : K) ^ (q - i.val) •
              reynoldsRepAlternating R (FilippovAlgebra.removeNth i (ReynoldsInduced.ofOrig ∘ x))
                (f (x i)) := by
      constructor
      · intro hu x
        simpa only [cochainOneEquiv_reynoldsCochainOneEquiv_symm, ReynoldsInduced.val_bracket,
          Nat.add_sub_cancel, Function.comp_def] using hu (ReynoldsInduced.ofOrig ∘ x)
      · intro hx u
        have hu_eq : u = ReynoldsInduced.ofOrig ∘ (ReynoldsInduced.val ∘ u) := by
          ext i; rfl
        rw [hu_eq]
        simpa only [cochainOneEquiv_reynoldsCochainOneEquiv_symm, ReynoldsInduced.val_bracket,
          Nat.add_sub_cancel, Function.comp_def] using hx (ReynoldsInduced.val ∘ u)
    rw [hquant]
    refine forall_congr' fun x ↦ ?_
    have hLHS : f (reynoldsInducedBracket K R.toLinearMap x) =
        ∑ i : Fin (q + 1), f (B (Function.update (R ∘ x) i (x i))) - f (B (R ∘ x)) := by
      rw [reynoldsInducedBracket_apply_update, map_sub, map_sum]; rfl
    have hRHS_term (i : Fin (q + 1)) :
        (-1 : K) ^ (q - i.val) • reynoldsRepAlternating R
            (FilippovAlgebra.removeNth i (ReynoldsInduced.ofOrig ∘ x)) (f (x i)) =
          B (Function.update (R ∘ x) i (f (x i))) + R (B (Function.update (R ∘ x) i (f (x i)))) -
            ∑ j ∈ Finset.univ.erase i,
              R (B (Function.update (Function.update (R ∘ x) j (x j)) i (f (x i)))) := by
      rw [FilippovAlgebra.removeNth_succ, reynoldsRepAlternating_succ_apply R]
      have hremR : (fun k : Fin q ↦
          R ((i.removeNth (ReynoldsInduced.ofOrig (R := R) ∘ x)) k).val) =
          i.removeNth (R ∘ x) := rfl
      rw [hremR, smul_sub, smul_add,
        FilippovAlgebra.smul_bracket_snoc_removeNth K i (R ∘ x) (f (x i)), ← map_smul R,
        FilippovAlgebra.smul_bracket_snoc_removeNth K i (R ∘ x) (f (x i)), Finset.smul_sum]
      congr 1
      have herase_eq :
          (∑ j ∈ Finset.univ.erase i,
            R (B (Function.update (Function.update (R ∘ x) j (x j)) i (f (x i))))) =
          ∑ k : Fin q, R (B (Function.update (Function.update (R ∘ x) (i.succAbove k)
            (x (i.succAbove k))) i (f (x i)))) := by
        let g (j : Fin (q + 1)) :=
          R (B (Function.update (Function.update (R ∘ x) j (x j)) i (f (x i))))
        apply add_left_cancel (a := g i)
        rw [Finset.add_sum_erase Finset.univ g (Finset.mem_univ i), Fin.sum_univ_succAbove g i]
      rw [herase_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      set j := i.succAbove k
      rw [← map_smul R]; congr 1
      have hrem_upd : Function.update (i.removeNth (R ∘ x)) k
            ((i.removeNth (ReynoldsInduced.ofOrig (R := R) ∘ x) k).val) =
          i.removeNth (Function.update (R ∘ x) j (x j)) := by
        ext s; rcases eq_or_ne s k with rfl | hsk
        · simp [Fin.removeNth, j]
        · have hsj : i.succAbove s ≠ j := Fin.succAbove_right_injective.ne hsk
          simp [Fin.removeNth, Function.update_of_ne hsk, Function.update_of_ne hsj]
      rw [hrem_upd]
      exact FilippovAlgebra.smul_bracket_snoc_removeNth K i
        (Function.update (R ∘ x) j (x j)) (f (x i))
    have hRHS : (∑ i : Fin (q + 1), (-1 : K) ^ (q - i.val) • reynoldsRepAlternating R
          (FilippovAlgebra.removeNth i (ReynoldsInduced.ofOrig ∘ x)) (f (x i))) =
        (∑ i : Fin (q + 1), B (Function.update (R ∘ x) i (f (x i)))) +
          (∑ i : Fin (q + 1), R (B (Function.update (R ∘ x) i (f (x i))))) -
          ∑ i : Fin (q + 1), ∑ j ∈ Finset.univ.erase i,
            R (B (Function.update (Function.update (R ∘ x) i (x i)) j (f (x j)))) := by
      simp_rw [hRHS_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]; congr 1
      simp_rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ _)]
      rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_sub_distrib]
    rw [hLHS, hRHS]; dsimp only [B] at *
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;>
      convert neg_eq_zero.mpr h using 1 <;> abel

/-- Signed omitted-slot characterization of closed `1`-cochains (`1`-cocycles) matching the
formula of Section 2.2 (`1 ≤ n`). -/
theorem one_cocycle_reynolds_iff (hn : 1 ≤ n) (R : ReynoldsOperator K n L) (f : L →ₗ[K] L) :
    (reynoldsCochainOneEquiv R).symm f ∈
        FilippovCohomology.cocycles (reynoldsRepresentation R) 0 ↔
      ∀ x : Fin n → L,
        f (∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
            FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) =
          f (FilippovAlgebra.bracket K (R ∘ x)) +
            ∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
              FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth i (R ∘ x) (f (x i))) -
            R (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (-1 : K) ^ (n - 1 - j.val) •
              FilippovAlgebra.bracket K
                (FilippovAlgebra.snocRemoveNth j (Function.update (R ∘ x) i (f (x i))) (x j))) +
            ∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
              R (FilippovAlgebra.bracket K
                (FilippovAlgebra.snocRemoveNth i (R ∘ x) (f (x i)))) := by
  rw [one_cocycle_reynolds_iff_update hn R f]
  refine forall_congr' fun x ↦ ?_
  let B := FilippovAlgebra.bracket K (n := n) (L := L)
  have h1 : f (∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
      B (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) =
      ∑ i : Fin n, f (B (Function.update (R ∘ x) i (x i))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [B.smul_map_snocRemoveNth]
  have h2 : (∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
      B (FilippovAlgebra.snocRemoveNth i (R ∘ x) (f (x i)))) =
      ∑ i : Fin n, B (Function.update (R ∘ x) i (f (x i))) :=
    Finset.sum_congr rfl fun i _ ↦ B.smul_map_snocRemoveNth i (R ∘ x) (f (x i))
  have h3 : (∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) •
      R (B (FilippovAlgebra.snocRemoveNth i (R ∘ x) (f (x i))))) =
      ∑ i : Fin n, R (B (Function.update (R ∘ x) i (f (x i)))) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← map_smul R, B.smul_map_snocRemoveNth]
  have h4 : R (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (-1 : K) ^ (n - 1 - j.val) •
      B (FilippovAlgebra.snocRemoveNth j (Function.update (R ∘ x) i (f (x i))) (x j))) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        R (B (Function.update (Function.update (R ∘ x) i (x i)) j (f (x j)))) := by
    rw [map_sum]
    have hinner (i : Fin n) : R (∑ j ∈ Finset.univ.erase i, (-1 : K) ^ (n - 1 - j.val) •
          B (FilippovAlgebra.snocRemoveNth j (Function.update (R ∘ x) i (f (x i))) (x j))) =
        ∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) j (x j)) i (f (x i)))) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [B.smul_map_snocRemoveNth, Function.update_comm (Finset.ne_of_mem_erase hj).symm]
    simp_rw [hinner, Finset.sum_erase_eq_sub (h := Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_sub_distrib]
  dsimp only [B] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;>
    convert neg_eq_zero.mpr h using 1 <;> abel

end CoboundaryAndOneCocycles

/-! ### 3. Degree-`0` Differential `δ_R` (``) and Proposition 2.11 -/

section ZeroDifferential
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Degree-`0` Reynolds differential `δ_R : ⋀[K]^(n - 1) L →ₗ[K] (L →ₗ[K] L)` sending
`X : ⋀[K]^(n - 1) L` to `x ↦ R [X, x] - [X, R x] - R [X, R x]`. -/
noncomputable def reynoldsZeroDifferential (R : ReynoldsOperator K n L) :
    ⋀[K]^(n - 1) L →ₗ[K] (L →ₗ[K] L) where
  toFun X :=
    R.toLinearMap ∘ₗ FilippovAlgebra.adExterior K n L X -
      FilippovAlgebra.adExterior K n L X ∘ₗ R.toLinearMap -
      R.toLinearMap ∘ₗ FilippovAlgebra.adExterior K n L X ∘ₗ R.toLinearMap
  map_add' X₁ X₂ := by ext x; simp [sub_add_sub_comm]
  map_smul' c X := by ext x; simp [smul_sub]

/-- Unapplied linear-map formula for `reynoldsZeroDifferential R X`. -/
theorem reynoldsZeroDifferential_def (R : ReynoldsOperator K n L) (X : ⋀[K]^(n - 1) L) :
    reynoldsZeroDifferential R X =
      R.toLinearMap ∘ₗ FilippovAlgebra.adExterior K n L X -
        FilippovAlgebra.adExterior K n L X ∘ₗ R.toLinearMap -
        R.toLinearMap ∘ₗ FilippovAlgebra.adExterior K n L X ∘ₗ R.toLinearMap := by rfl

@[simp, grind =]
theorem reynoldsZeroDifferential_apply (R : ReynoldsOperator K n L)
    (X : ⋀[K]^(n - 1) L) (x : L) :
    reynoldsZeroDifferential R X x =
      R (FilippovAlgebra.adExterior K n L X x) - FilippovAlgebra.adExterior K n L X (R x) -
        R (FilippovAlgebra.adExterior K n L X (R x)) := by rfl

/-- For any derivation `D` of `L` and Reynolds operator `R` on `L`, the linear endomorphism
`f := R ∘ₗ D - D ∘ₗ R - R ∘ₗ D ∘ₗ R` satisfies the closed `1`-cochain identity in slot-replacement
form at every arity `n : ℕ`. -/
theorem derivation_reynolds_cocycle_eq (R : ReynoldsOperator K n L)
    {D : L →ₗ[K] L} (hD : FilippovAlgebra.IsDerivation K n D) (x : Fin n → L) :
    let f : L →ₗ[K] L := R.toLinearMap ∘ₗ D - D ∘ₗ R.toLinearMap -
      R.toLinearMap ∘ₗ D ∘ₗ R.toLinearMap
    ∑ i : Fin n, FilippovAlgebra.bracket K (Function.update (R ∘ x) i (f (x i))) =
      ∑ i : Fin n, f (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (x i))) -
        f (FilippovAlgebra.bracket K (R ∘ x)) -
        ∑ i : Fin n, R (FilippovAlgebra.bracket K (Function.update (R ∘ x) i (f (x i)))) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, R (FilippovAlgebra.bracket K
          (Function.update (Function.update (R ∘ x) i (x i)) j (f (x j)))) := by
  intro f
  let B := FilippovAlgebra.bracket K (n := n) (L := L)
  let g : L →ₗ[K] L := D - D ∘ₗ R.toLinearMap
  have hf_eq (w : L) : f w = R (g w) - D (R w) := by
    simp only [f, g, LinearMap.sub_apply, LinearMap.comp_apply, R.toLinearMap_apply, map_sub]
    abel
  have hsum_f : (∑ i : Fin n, B (Function.update (R ∘ x) i (f (x i)))) =
      (∑ i : Fin n, B (Function.update (R ∘ x) i (R (g (x i))))) - D (B (R ∘ x)) := by
    simp_rw [hf_eq, B.map_update_sub, Finset.sum_sub_distrib]; congr 1; exact (hD (R ∘ x)).symm
  have hRey_i (i : Fin n) :
      B (Function.update (R ∘ x) i (R (g (x i)))) +
        R (B (Function.update (R ∘ x) i (R (g (x i))))) =
      R (B (Function.update (R ∘ x) i (g (x i)))) +
        ∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) j (x j)) i (R (g (x i))))) := by
    have hcomp : (R ∘ Function.update x i (g (x i))) =
        Function.update (R ∘ x) i (R (g (x i))) := Function.comp_update R x i (g (x i))
    have hid := R.bracket_comp_eq_update (Function.update x i (g (x i)))
    rw [hcomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hid
    have hdiag : Function.update (Function.update (R ∘ x) i (R (g (x i)))) i
        (Function.update x i (g (x i)) i) = Function.update (R ∘ x) i (g (x i)) := by simp
    have hoff : (∑ j ∈ Finset.univ.erase i,
        R (B (Function.update (Function.update (R ∘ x) i (R (g (x i)))) j
          (Function.update x i (g (x i)) j)))) =
        ∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) j (x j)) i (R (g (x i))))) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        rw [Function.update_of_ne hji, Function.update_comm hji.symm]
    change B (Function.update (R ∘ x) i (R (g (x i)))) = _ at hid
    rw [hdiag, hoff] at hid; dsimp only [B] at hid ⊢; nth_rw 1 [hid]; abel
  have hdouble : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        R (B (Function.update (Function.update (R ∘ x) j (x j)) i (R (g (x i)))))) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        R (B (Function.update (Function.update (R ∘ x) i (x i)) j (f (x j))))) +
      (∑ i : Fin n, R (D (B (Function.update (R ∘ x) i (x i))))) -
      (∑ i : Fin n, R (B (Function.update (R ∘ x) i (D (x i))))) := by
    have hswap_ij : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) j (x j)) i (R (g (x i)))))) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) i (x i)) j (R (g (x j))))) := by
      simp_rw [Finset.sum_erase_eq_sub (h := Finset.mem_univ _)]
      rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_sub_distrib]
    rw [hswap_ij]
    have hsplit_i (i : Fin n) : (∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) i (x i)) j (R (g (x j)))))) =
        (∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) i (x i)) j (f (x j))))) +
        R (D (B (Function.update (R ∘ x) i (x i)))) -
        R (B (Function.update (R ∘ x) i (D (x i)))) := by
      have hRg (w : L) : R (g w) = f w + D (R w) := by rw [hf_eq]; abel
      simp_rw [hRg, B.map_update_add, map_add, Finset.sum_add_distrib]
      have hder_i := congrArg R (hD (Function.update (R ∘ x) i (x i)))
      rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self, Function.update_idem] at hder_i
      have herase_der : (∑ j ∈ Finset.univ.erase i,
            R (B (Function.update (Function.update (R ∘ x) i (x i)) j
              (D (Function.update (R ∘ x) i (x i) j))))) =
          ∑ j ∈ Finset.univ.erase i,
            R (B (Function.update (Function.update (R ∘ x) i (x i)) j (D (R (x j))))) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; rfl
      dsimp only [B] at herase_der ⊢; rw [herase_der] at hder_i; rw [hder_i]; abel
    simp_rw [hsplit_i, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hf_ind : (∑ i : Fin n, f (B (Function.update (R ∘ x) i (x i)))) - f (B (R ∘ x)) =
      (∑ i : Fin n, R (D (B (Function.update (R ∘ x) i (x i))))) -
        D (B (R ∘ x)) - 2 • R (D (B (R ∘ x))) := by
    rw [← map_sum, ← map_sub]
    set S := (∑ i : Fin n, B (Function.update (R ∘ x) i (x i))) - B (R ∘ x)
    have hRS : R S = B (R ∘ x) := by
      have hid := R.bracket_comp_eq_update x
      simp only [S, map_sub, map_sum]; dsimp only [B] at *
      rw [← sub_eq_zero] at hid ⊢; convert neg_eq_zero.mpr hid using 1; abel
    change f S = _
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, R.toLinearMap_apply, hRS]
    simp only [S, map_sub, map_sum, two_smul]; abel
  have hg_sub : (∑ i : Fin n, R (B (Function.update (R ∘ x) i (g (x i))))) -
        (∑ i : Fin n, R (B (Function.update (R ∘ x) i (D (x i))))) = -R (D (B (R ∘ x))) := by
    rw [← Finset.sum_sub_distrib]
    have hterm (i : Fin n) : R (B (Function.update (R ∘ x) i (g (x i)))) -
          R (B (Function.update (R ∘ x) i (D (x i)))) =
        -R (B (Function.update (R ∘ x) i (D (R (x i))))) := by
      have hgD : g (x i) - D (x i) = -D (R (x i)) := by
        simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, R.toLinearMap_apply]; abel
      rw [← map_sub, ← B.map_update_sub, hgD, B.map_update_neg, map_neg]
    simp_rw [hterm, Finset.sum_neg_distrib]; rw [← map_sum R]; congr 2; exact (hD (R ∘ x)).symm
  have hLHS_plus_R : (∑ i : Fin n, B (Function.update (R ∘ x) i (f (x i)))) +
        (∑ i : Fin n, R (B (Function.update (R ∘ x) i (f (x i))))) =
      (∑ i : Fin n, R (B (Function.update (R ∘ x) i (g (x i))))) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          R (B (Function.update (Function.update (R ∘ x) j (x j)) i (R (g (x i)))))) -
        D (B (R ∘ x)) - R (D (B (R ∘ x))) := by
    have hsum_Rf : (∑ i : Fin n, R (B (Function.update (R ∘ x) i (f (x i))))) =
        (∑ i : Fin n, R (B (Function.update (R ∘ x) i (R (g (x i)))))) - R (D (B (R ∘ x))) := by
      rw [← map_sum R, hsum_f, map_sub, map_sum]
    have hsum_Rey := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hRey_i i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_Rey
    rw [hsum_f, hsum_Rf]; rw [← sub_eq_zero] at hsum_Rey ⊢; convert hsum_Rey using 1; abel
  have hLHS := eq_sub_of_add_eq hLHS_plus_R
  dsimp only [B] at hLHS hdouble hf_ind hg_sub ⊢
  rw [hLHS, hdouble, hf_ind, two_smul]; rw [← sub_eq_zero] at hg_sub ⊢
  convert hg_sub using 1; abel

/-- Every element `X : ⋀[K]^(n - 1) L` maps under `reynoldsZeroDifferential R` to a `1`-cocycle of
`ReynoldsInduced R` with coefficients in `(L, reynoldsRepresentation R)`. -/
theorem reynoldsZeroDifferential_mem_cocycles (R : ReynoldsOperator K n L)
    (X : ⋀[K]^(n - 1) L) :
    (reynoldsCochainOneEquiv R).symm (reynoldsZeroDifferential R X) ∈
      FilippovCohomology.cocycles (reynoldsRepresentation R) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : reynoldsZeroDifferential R X = 0 := by
      ext z
      rw [reynoldsZeroDifferential_apply, FilippovAlgebra.adExterior_def,
        FilippovAlgebra.adAlternating_zero]
      simp
    rw [hzero, map_zero]; exact Submodule.zero_mem _
  · rw [one_cocycle_reynolds_iff_update hn R (reynoldsZeroDifferential R X)]
    exact fun x ↦
      derivation_reynolds_cocycle_eq R (FilippovAlgebra.isDerivation_adExterior K n L X) x

/-- Coboundary vanishing form `d_R (δ_R X) = 0` for every `X : ⋀[K]^(n - 1) L`. -/
@[simp]
theorem coboundary_reynoldsZeroDifferential_eq_zero (R : ReynoldsOperator K n L)
    (X : ⋀[K]^(n - 1) L) :
    FilippovCohomology.skewCoboundary (reynoldsRepresentation R) 0
      ((reynoldsCochainOneEquiv R).symm (reynoldsZeroDifferential R X)) = 0 :=
  (FilippovCohomology.mem_cocycles_iff (reynoldsRepresentation R) 0).mp
    (reynoldsZeroDifferential_mem_cocycles R X)

end ZeroDifferential

/-! ### 4. Reynolds Cochain Complex and Cohomology (``) -/

section CochainComplex
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Graded `K`-module `C_R^m(L; L)` of `m`-cochains of a Reynolds operator `R : ReynoldsOperator K
n L`, equal to `⋀[K]^(n - 1) L` in degree `0` and `FilippovCohomology.SkewCochain K n
(ReynoldsInduced R) L m` in degree `m + 1`. -/
abbrev ReynoldsCochain (R : ReynoldsOperator K n L) : ℕ → Type _
  | 0 => ⋀[K]^(n - 1) L
  | m + 1 => FilippovCohomology.SkewCochain K n (ReynoldsInduced R) L m

/-- Additive commutative group structure on `ReynoldsCochain R m` in every degree `m : ℕ`. -/
noncomputable instance instAddCommGroupReynoldsCochain (R : ReynoldsOperator K n L) :
    (m : ℕ) → AddCommGroup (ReynoldsCochain R m)
  | 0 => inferInstanceAs (AddCommGroup (⋀[K]^(n - 1) L))
  | m + 1 => FilippovCohomology.instAddCommGroupSkewCochain K n (ReynoldsInduced R) L m

/-- `K`-module structure on `ReynoldsCochain R m` in every degree `m : ℕ`. -/
noncomputable instance instModuleReynoldsCochain (R : ReynoldsOperator K n L) :
    (m : ℕ) → Module K (ReynoldsCochain R m)
  | 0 => inferInstanceAs (Module K (⋀[K]^(n - 1) L))
  | m + 1 => FilippovCohomology.instModuleSkewCochain K n (ReynoldsInduced R) L m

/-- Graded Reynolds coboundary operator `d : C_R^m(L; L) →ₗ[K] C_R^{m+1}(L; L)`, given by `δ_R`
in degree `0` and `d_R` (`reynoldsInducedCoboundary R k`) in degree `k + 1`. -/
noncomputable def reynoldsCoboundary (R : ReynoldsOperator K n L) :
    (m : ℕ) → ReynoldsCochain R m →ₗ[K] ReynoldsCochain R (m + 1)
  | 0 => (reynoldsCochainOneEquiv R).symm.toLinearMap ∘ₗ reynoldsZeroDifferential R
  | k + 1 => reynoldsInducedCoboundary R k

/-- In degree `0`, `reynoldsCoboundary R 0` sends `X` to `reynoldsZeroDifferential R X` viewed as a
`1`-cochain via `reynoldsCochainOneEquiv`. -/
@[grind =]
theorem reynoldsCoboundary_zero_apply (R : ReynoldsOperator K n L) (X : ⋀[K]^(n - 1) L) :
    reynoldsCoboundary R 0 X =
      (reynoldsCochainOneEquiv R).symm (reynoldsZeroDifferential R X) := by rfl

/-- In positive degrees `k + 1`, `reynoldsCoboundary R (k + 1)` coincides with
`reynoldsInducedCoboundary R k`. -/
@[grind =]
theorem reynoldsCoboundary_succ (R : ReynoldsOperator K n L) (k : ℕ) :
    reynoldsCoboundary R (k + 1) = reynoldsInducedCoboundary R k := by rfl

/-- Pointwise cochain complex identity `d (d c) = 0` in every degree `m : ℕ`. -/
theorem reynoldsCoboundary_apply_reynoldsCoboundary (R : ReynoldsOperator K n L) (m : ℕ)
    (c : ReynoldsCochain R m) :
    reynoldsCoboundary R (m + 1) (reynoldsCoboundary R m c) = 0 := by
  rcases m with _ | k
  · exact coboundary_reynoldsZeroDifferential_eq_zero R c
  · exact FilippovCohomology.skewCoboundary_apply_skewCoboundary (reynoldsRepresentation R) k c

/-- Operator cochain complex identity `d_{m+1} ∘ₗ d_m = 0` in every degree `m : ℕ`, making
`(bigoplus_{m ≥ 0} C_R^m(L; L), d)` a cochain complex of `K`-modules. -/
theorem reynoldsCoboundary_comp_reynoldsCoboundary (R : ReynoldsOperator K n L) (m : ℕ) :
    (reynoldsCoboundary R (m + 1)).comp (reynoldsCoboundary R m) = 0 := by
  ext c; exact reynoldsCoboundary_apply_reynoldsCoboundary R m c

/-- Submodule `Z_R^m(L; L) := ker(d_m)` of Reynolds `m`-cocycles. -/
noncomputable def reynoldsCocycles (R : ReynoldsOperator K n L) (m : ℕ) :
    Submodule K (ReynoldsCochain R m) :=
  LinearMap.ker (reynoldsCoboundary R m)

@[simp, grind =]
theorem mem_reynoldsCocycles_iff (R : ReynoldsOperator K n L) (m : ℕ)
    {c : ReynoldsCochain R m} :
    c ∈ reynoldsCocycles R m ↔ reynoldsCoboundary R m c = 0 := Iff.rfl

/-- Degree-`0` Reynolds cocycles coincide with `ker(reynoldsZeroDifferential R)`. -/
theorem mem_reynoldsCocycles_zero_iff (R : ReynoldsOperator K n L) {X : ⋀[K]^(n - 1) L} :
    X ∈ reynoldsCocycles R 0 ↔ reynoldsZeroDifferential R X = 0 := by
  rw [mem_reynoldsCocycles_iff, reynoldsCoboundary_zero_apply, LinearEquiv.map_eq_zero_iff]

/-- Degree-`(k + 1)` Reynolds cocycles coincide with Takhtajan cocycles of
`reynoldsRepresentation R`. -/
theorem reynoldsCocycles_succ (R : ReynoldsOperator K n L) (k : ℕ) :
    reynoldsCocycles R (k + 1) = FilippovCohomology.cocycles (reynoldsRepresentation R) k := by
  ext c
  rw [mem_reynoldsCocycles_iff, reynoldsCoboundary_succ, reynoldsInducedCoboundary_def,
    FilippovCohomology.mem_cocycles_iff]

/-- Submodule `B_R^m(L; L)` of Reynolds `m`-coboundaries: `⊥` at `m = 0`, and `range(d_k)` at
`m = k + 1`. -/
noncomputable def reynoldsCoboundaries (R : ReynoldsOperator K n L) :
    (m : ℕ) → Submodule K (ReynoldsCochain R m)
  | 0 => ⊥
  | k + 1 => LinearMap.range (reynoldsCoboundary R k)

@[simp]
theorem reynoldsCoboundaries_zero (R : ReynoldsOperator K n L) :
    reynoldsCoboundaries R 0 = ⊥ := by rfl

@[simp]
theorem reynoldsCoboundaries_succ (R : ReynoldsOperator K n L) (k : ℕ) :
    reynoldsCoboundaries R (k + 1) = LinearMap.range (reynoldsCoboundary R k) := by rfl

/-- Every Reynolds `m`-coboundary is a Reynolds `m`-cocycle: `B_R^m(L; L) ≤ Z_R^m(L; L)`. -/
theorem reynoldsCoboundaries_le_cocycles (R : ReynoldsOperator K n L) (m : ℕ) :
    reynoldsCoboundaries R m ≤ reynoldsCocycles R m := by
  rcases m with _ | k
  · exact bot_le
  · rintro _ ⟨c, rfl⟩; exact reynoldsCoboundary_apply_reynoldsCoboundary R k c

/-- `m`-th Reynolds cohomology `K`-module `H_R^m(L; L) := Z_R^m(L; L) / B_R^m(L; L)`. -/
abbrev ReynoldsCohomology (R : ReynoldsOperator K n L) (m : ℕ) :=
  ↥(reynoldsCocycles R m) ⧸ (reynoldsCoboundaries R m).comap (reynoldsCocycles R m).subtype

/-- Canonical `K`-linear quotient projection from `m`-cocycles `Z_R^m(L; L)` onto the `m`-th
Reynolds cohomology `K`-module `ReynoldsCohomology R m`. -/
noncomputable def reynoldsCohomologyClass (R : ReynoldsOperator K n L) (m : ℕ) :
    ↥(reynoldsCocycles R m) →ₗ[K] ReynoldsCohomology R m :=
  Submodule.mkQ ((reynoldsCoboundaries R m).comap (reynoldsCocycles R m).subtype)

/-- Two Reynolds `m`-cocycles represent the same cohomology class in `ReynoldsCohomology R m` if
and only if their difference is a Reynolds `m`-coboundary. -/
theorem reynoldsCohomologyClass_eq_iff (R : ReynoldsOperator K n L) (m : ℕ)
    (z₁ z₂ : ↥(reynoldsCocycles R m)) :
    reynoldsCohomologyClass R m z₁ = reynoldsCohomologyClass R m z₂ ↔
      (z₁ : ReynoldsCochain R m) - (z₂ : ReynoldsCochain R m) ∈ reynoldsCoboundaries R m := by
  rw [reynoldsCohomologyClass, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub]

/-- Two `1`-cocycles `f₁, f₂ : L →ₗ[K] L` determine equal classes in `ReynoldsCohomology R 1` if
and only if `f₁ = f₂ + reynoldsZeroDifferential R X` for some `X : ⋀[K]^(n - 1) L`. -/
theorem reynoldsCohomologyClass_one_eq_iff (R : ReynoldsOperator K n L) {f₁ f₂ : L →ₗ[K] L}
    (hf₁ : (reynoldsCochainOneEquiv R).symm f₁ ∈ reynoldsCocycles R 1)
    (hf₂ : (reynoldsCochainOneEquiv R).symm f₂ ∈ reynoldsCocycles R 1) :
    reynoldsCohomologyClass R 1 ⟨(reynoldsCochainOneEquiv R).symm f₁, hf₁⟩ =
        reynoldsCohomologyClass R 1 ⟨(reynoldsCochainOneEquiv R).symm f₂, hf₂⟩ ↔
      ∃ X : ⋀[K]^(n - 1) L, f₁ = f₂ + reynoldsZeroDifferential R X := by
  rw [reynoldsCohomologyClass_eq_iff, reynoldsCoboundaries_succ, LinearMap.mem_range]
  constructor
  · rintro ⟨X, hX⟩
    have happly := congrArg (reynoldsCochainOneEquiv R) hX
    rw [reynoldsCoboundary_zero_apply, map_sub, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at happly
    exact ⟨X, by calc f₁ = f₂ + (f₁ - f₂) := by abel
      _ = f₂ + reynoldsZeroDifferential R X := by rw [happly]⟩
  · rintro ⟨X, rfl⟩
    exact ⟨X, by
      change reynoldsCoboundary R 0 X =
        (reynoldsCochainOneEquiv R).symm (f₂ + reynoldsZeroDifferential R X) -
          (reynoldsCochainOneEquiv R).symm f₂
      rw [reynoldsCoboundary_zero_apply, map_add, add_sub_cancel_left]⟩

end CochainComplex

end Papers.arxiv_2108_04407
