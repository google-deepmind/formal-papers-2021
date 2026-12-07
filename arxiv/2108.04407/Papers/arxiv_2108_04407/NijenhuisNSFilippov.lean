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

public import PaperLib.Algebra.Lie.FilippovAlgebra.Nijenhuis
public import Papers.arxiv_2108_04407.NSFilippovAlgebra

/-!
# Nijenhuis Representations and Nijenhuis NS-$n$-Lie Algebras

Formalization of Section 3.2 (`main.tex`, lines 869–939) of
Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*,
`arXiv:2108.04407v2`, under standard Lean axioms.

Given a Nijenhuis operator `N` on an $n$-ary Filippov algebra `L` over a commutative ring `K`, we
pull back the adjoint Kasymov representation along the Nijenhuis deformation homomorphism
`FilippovAlgebra.nijenhuisDeformedHom K n L N` to construct `nijenhuisRepresentation` (Lemma 3.6),
equip `L` and `NijenhuisNSFilippov K n L N` with an NS-$n$-Lie algebra structure (`2 ≤ n`) whose
sub-adjacent bracket equals `iteratedNijenhuisBracket K n N (n - 1)` (Theorem 3.7), and construct a
non-degenerate intended-domain witness with both `leftBracket ≠ 0` and `skewBracket ≠ 0`.

## Main declarations
- `Papers.arxiv_2108_04407.nijenhuisRepMap`,
  `Papers.arxiv_2108_04407.nijenhuisRepMap_apply_of_one_le`,
  `Papers.arxiv_2108_04407.nijenhuisRepresentation`,
  `Papers.arxiv_2108_04407.nijenhuisRepresentationOfProof`
- `Papers.arxiv_2108_04407.nijenhuisNSSkewBracket`,
  `Papers.arxiv_2108_04407.nsAntisymBracket_nijenhuisRepMap`,
  `Papers.arxiv_2108_04407.nijenhuisNS_subAdjacentBracket`,
  `Papers.arxiv_2108_04407.nijenhuisNSFilippovAlgebra`,
  `Papers.arxiv_2108_04407.NijenhuisNSFilippov`,
  `Papers.arxiv_2108_04407.detProdProjNijenhuisNSFilippov_nondegenerate`

## Source correspondence
- Section 3.2, Definition 3.5 (``–``,
  ``, `main.tex` L871–890): `FilippovAlgebra.iteratedNijenhuisBracket`,
  `FilippovAlgebra.IsNijenhuis`, `FilippovAlgebra.NijenhuisDeformed`,
  `FilippovAlgebra.nijenhuisDeformedHom`.
- Lemma 3.6 (``, `main.tex` L891–910): `nijenhuisRepMap`,
  `nijenhuisRepresentation`, `nijenhuisRepresentationOfProof`.
- Theorem 3.7 (``, `main.tex` L913–938): `nijenhuisNSSkewBracket`,
  `nijenhuisNS_subAdjacentBracket`, `nijenhuisNSFilippovAlgebra`, `NijenhuisNSFilippov`,
  `detProdProjNijenhuisNSFilippov_nondegenerate`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_04407
open Algebra

/-! ### 1. Representation Pullback and Nijenhuis NS-$n$-Lie Constructions -/

private theorem nns_comp_update {α β γ : Type*} [DecidableEq α] (f : β → γ)
    (u : α → β) (i : α) (v : β) :
    f ∘ Function.update u i v = Function.update (f ∘ u) i (f v) := by
  ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]

private theorem nns_removeNth_comp {n : ℕ} {α β : Type*} (i : Fin n) (f : α → β)
    (u : Fin n → α) :
    FilippovAlgebra.removeNth i (f ∘ u) = f ∘ FilippovAlgebra.removeNth i u := by
  rcases n with _ | m; · exact i.elim0
  ext j; rfl

private theorem pullbackRep_comm_succ {K : Type*} {m : ℕ} {L₁ L₂ V : Type*} [CommRing K]
    [AddCommGroup L₁] [Module K L₁] [FilippovAlgebra K (m + 1) L₁]
    [AddCommGroup L₂] [Module K L₂] [FilippovAlgebra K (m + 1) L₂] [AddCommGroup V] [Module K V]
    (ρ : FilippovRepresentation K (m + 1) L₂ V) (φ : FilippovHom K (m + 1) L₁ L₂)
    (x y : Fin m → L₁) :
    let ψ : L₁ [⋀^Fin m]→ₗ[K] Module.End K V := ρ.toAlternatingMap.compLinearMap φ.toLinearMap
    ψ x ∘ₗ ψ y - ψ y ∘ₗ ψ x = ∑ i : Fin m,
      ψ (Function.update y i (FilippovAlgebra.adAlternating K (m + 1) L₁ x (y i))) := by
  intro ψ; dsimp only [ψ]; simp only [AlternatingMap.compLinearMap_apply]
  rw [ρ.commutator_eq]; refine Finset.sum_congr rfl fun (i : Fin m) _ ↦ ?_
  congr 1; ext (k : Fin m)
  rcases eq_or_ne k i with rfl | hki
  · have had : φ.toLinearMap (FilippovAlgebra.adAlternating K (m + 1) L₁ x (y k)) =
        FilippovAlgebra.adAlternating K (m + 1) L₂ (fun j ↦ φ.toLinearMap (x j))
          (φ.toLinearMap (y k)) := by
      rw [FilippovHom.toLinearMap_apply, FilippovAlgebra.adAlternating_apply, φ.map_bracket,
        FilippovAlgebra.adAlternating_apply]
      congr 1; ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
    rw [Function.update_self, Function.update_self, had]
  · simp [hki]

private def pullbackFilippovRepresentation {K : Type*} {n : ℕ} {L₁ L₂ V : Type*} [CommRing K]
    [AddCommGroup L₁] [Module K L₁] [FilippovAlgebra K n L₁]
    [AddCommGroup L₂] [Module K L₂] [FilippovAlgebra K n L₂] [AddCommGroup V] [Module K V]
    (ρ : FilippovRepresentation K n L₂ V) (φ : FilippovHom K n L₁ L₂) :
    FilippovRepresentation K n L₁ V where
  toAlternatingMap := ρ.toAlternatingMap.compLinearMap φ.toLinearMap
  commutator_eq' x y := by
    rcases n with _ | m
    · simp only [AlternatingMap.compLinearMap_apply]
      have hxy : (fun i : Fin 0 ↦ φ.toLinearMap (x i)) = fun i ↦ φ.toLinearMap (y i) :=
        funext fun i ↦ i.elim0
      rw [hxy, sub_self]; ext z; simp
    · exact pullbackRep_comm_succ (m := m) ρ φ x y
  map_update_bracket' x k y := by
    simp only [AlternatingMap.compLinearMap_apply]
    have hupd0 : (fun i ↦ φ.toLinearMap (Function.update x k (FilippovAlgebra.bracket K y) i)) =
        Function.update (fun i ↦ φ.toLinearMap (x i)) k
          (FilippovAlgebra.bracket K (fun j ↦ φ.toLinearMap (y j))) := by
      ext i; rcases eq_or_ne i k with rfl | hik <;> simp [*, φ.map_bracket, Function.comp_def]
    rw [hupd0, ρ.map_update_bracket]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hupd1 : (fun i ↦ φ.toLinearMap (Function.update x k (y j) i)) =
        Function.update (fun i ↦ φ.toLinearMap (x i)) k (φ.toLinearMap (y j)) :=
      nns_comp_update φ.toLinearMap x k _
    rw [show (fun i ↦ φ.toLinearMap (FilippovAlgebra.removeNth j y i)) =
        FilippovAlgebra.removeNth j (fun i ↦ φ.toLinearMap (y i)) from
      (nns_removeNth_comp j φ.toLinearMap y).symm, hupd1]

section NijenhuisOps
variable (K : Type*) (n : ℕ) {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Alternating `(n - 1)`-multilinear operator map
`ρ_N(x₁, …, x_{n-1})(z) = [N x₁, …, N x_{n-1}, z]_g` associated to `N : Module.End K L`. -/
def nijenhuisRepMap (N : Module.End K L) : L [⋀^Fin (n - 1)]→ₗ[K] Module.End K L :=
  (FilippovAlgebra.adAlternating K n L).compLinearMap N

/-- Definitional unfolding of `nijenhuisRepMap`. -/
theorem nijenhuisRepMap_def (N : Module.End K L) :
    nijenhuisRepMap K n N = (FilippovAlgebra.adAlternating K n L).compLinearMap N := by rfl

@[simp, grind =] theorem nijenhuisRepMap_apply (N : Module.End K L) (x : Fin (n - 1) → L)
    (z : L) : nijenhuisRepMap K n N x z = FilippovAlgebra.adAlternating K n L (N ∘ x) z := by rfl

variable {n} in
/-- Evaluation of `nijenhuisRepMap` for positive arity `1 ≤ n`. -/
theorem nijenhuisRepMap_apply_of_one_le (hn : 1 ≤ n) (N : Module.End K L)
    (x : Fin (n - 1) → L) (z : L) :
    nijenhuisRepMap K n N x z = FilippovAlgebra.bracket K (nsSnoc hn (N ∘ x) z) := by
  rw [nijenhuisRepMap_apply, FilippovAlgebra.adAlternating_apply_of_one_le K hn, nsSnoc_def]

/-- Skew NS-$n$-Lie bracket `[x₁, …, xₙ] = -N ([x₁, …, xₙ]_N^{n-2})` associated to `N`. -/
def nijenhuisNSSkewBracket (N : Module.End K L) : L [⋀^Fin n]→ₗ[K] L :=
  -(N.compAlternatingMap (FilippovAlgebra.iteratedNijenhuisBracket K n N (n - 2)))

/-- Definitional unfolding of `nijenhuisNSSkewBracket`. -/
theorem nijenhuisNSSkewBracket_def (N : Module.End K L) : nijenhuisNSSkewBracket K n N =
    -(N.compAlternatingMap (FilippovAlgebra.iteratedNijenhuisBracket K n N (n - 2))) := by rfl

@[simp, grind =] theorem nijenhuisNSSkewBracket_apply (N : Module.End K L) (x : Fin n → L) :
    nijenhuisNSSkewBracket K n N x =
      -N (FilippovAlgebra.iteratedNijenhuisBracket K n N (n - 2) x) := by rfl

variable {n} in
/-- For `1 ≤ n`, the antisymmetrization of `nijenhuisRepMap K n N` coincides with
`FilippovAlgebra.nijenhuisSubsetBracket K n N (n - 1)`. -/
theorem nsAntisymBracket_nijenhuisRepMap (hn : 1 ≤ n) (N : Module.End K L) :
    nsAntisymBracket (nijenhuisRepMap K n N) =
      FilippovAlgebra.nijenhuisSubsetBracket K n N (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  ext y; rw [nsAntisymBracket_apply, FilippovAlgebra.nijenhuisSubsetBracket_apply]
  refine Finset.sum_bij (fun (i : Fin (m + 1)) _ ↦ Finset.univ.erase i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  · intro i₁ _ i₂ _ heq; by_contra hne
    have hmem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← heq] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
  · intro s hs
    have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨i, hi⟩ : (Finset.univ \ s).Nonempty := Finset.card_pos.mp <| by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]; omega
    have his : i ∉ s := (Finset.mem_sdiff.mp hi).2
    exact ⟨i, Finset.mem_univ i, (Finset.eq_of_subset_of_card_le
      (fun k hk ↦ Finset.mem_erase.mpr ⟨by rintro rfl; exact his hk, Finset.mem_univ k⟩)
      (by simp [hcard])).symm⟩
  · intro i _; simp only [nijenhuisRepMap_apply, FilippovAlgebra.adAlternating_apply,
      FilippovAlgebra.removeNth_succ]
    have hfun : (fun k : Fin (m + 1) ↦ if k ∈ Finset.univ.erase i then N (y k) else y k) =
        Function.update (⇑N ∘ y) i (y i) := by
      ext k; rcases eq_or_ne k i with rfl | hki <;> simp [*]
    rw [hfun, ← FilippovAlgebra.smul_bracket_snoc_removeNth K i (⇑N ∘ y) (y i)]; rfl

variable {n} in
/-- For `2 ≤ n`, the sub-adjacent bracket of `nijenhuisRepMap K n N` and
`nijenhuisNSSkewBracket K n N` equals `FilippovAlgebra.iteratedNijenhuisBracket K n N (n - 1)`. -/
theorem nijenhuisNS_subAdjacentBracket (hn : 2 ≤ n) (N : Module.End K L) :
    nsSubAdjacentBracket (nijenhuisRepMap K n N) (nijenhuisNSSkewBracket K n N) =
      FilippovAlgebra.iteratedNijenhuisBracket K n N (n - 1) := by
  have h1 : n - 1 = (n - 2) + 1 := by omega
  rw [nsSubAdjacentBracket_def, nsAntisymBracket_nijenhuisRepMap K (by omega) N,
    nijenhuisNSSkewBracket_def, h1, FilippovAlgebra.iteratedNijenhuisBracket_succ, sub_eq_add_neg]

variable {K n} in
/-- Explicit-hypothesis version of `nijenhuisRepresentation` directly on the carrier `L` equipped
with `FilippovAlgebra.nijenhuisDeformedFilippovAlgebra hN`. -/
def nijenhuisRepresentationOfProof {N : Module.End K L}
    (hN : FilippovAlgebra.IsNijenhuis K n N) :
    @FilippovRepresentation K n L L _ _ _
      (FilippovAlgebra.nijenhuisDeformedFilippovAlgebra hN) _ _ :=
  @pullbackFilippovRepresentation K n L L L _ _ _
    (FilippovAlgebra.nijenhuisDeformedFilippovAlgebra hN) _ _ _ _ _
    (FilippovRepresentation.adjoint K n L)
    (@FilippovHom.mk K n L L _ _ _ (FilippovAlgebra.nijenhuisDeformedFilippovAlgebra hN) _ _ _ N
      fun x ↦ by
        rw [FilippovAlgebra.nijenhuisDeformedFilippovAlgebra_bracket_apply]
        exact ((FilippovAlgebra.isNijenhuis_iff K n N).mp hN x).symm)

variable {K n} in
/-- Underlying alternating map of `nijenhuisRepresentationOfProof`. -/
theorem nijenhuisRepresentationOfProof_toAlternatingMap {N : Module.End K L}
    (hN : FilippovAlgebra.IsNijenhuis K n N) :
    @FilippovRepresentation.toAlternatingMap K n L L _ _ _
      (FilippovAlgebra.nijenhuisDeformedFilippovAlgebra hN) _ _
      (nijenhuisRepresentationOfProof hN) = nijenhuisRepMap K n N := by
  change (FilippovRepresentation.adjoint K n L).toAlternatingMap.compLinearMap N = _
  rw [FilippovRepresentation.toAlternatingMap_adjoint, nijenhuisRepMap_def]

variable {K n} in
/-- For `2 ≤ n`, a Nijenhuis operator `N` on `L` induces an `NSFilippovAlgebra K n L` structure
whose sub-adjacent bracket is `iteratedNijenhuisBracket K n N (n - 1)`. -/
@[instance_reducible]
def nijenhuisNSFilippovAlgebra (hn : 2 ≤ n) {N : Module.End K L}
    (hN : FilippovAlgebra.IsNijenhuis K n N) : NSFilippovAlgebra K n L :=
  nsFilippovAlgebraOfAdjointComp N (nijenhuisNSSkewBracket K n N)
    (FilippovAlgebra.iteratedNijenhuisBracket K n N (n - 1))
    (by rw [← nijenhuisRepMap_def]; exact nijenhuisNS_subAdjacentBracket K hn N)
    ((FilippovAlgebra.isNijenhuis_iff K n N).mp hN)
    (FilippovAlgebra.iteratedNijenhuisBracket_filippov hN)
end NijenhuisOps

/-- Pulling back the adjoint representation along `FilippovAlgebra.nijenhuisDeformedHom K n L N`
defines the Kasymov representation `ρ_N` of `FilippovAlgebra.NijenhuisDeformed K n L N` on `L`. -/
def nijenhuisRepresentation (K : Type*) (n : ℕ) (L : Type*) [CommRing K] [AddCommGroup L]
    [Module K L] [FilippovAlgebra K n L] (N : Module.End K L)
    [Fact (FilippovAlgebra.IsNijenhuis K n N)] :
    FilippovRepresentation K n (FilippovAlgebra.NijenhuisDeformed K n L N) L :=
  pullbackFilippovRepresentation (FilippovRepresentation.adjoint K n L)
    (FilippovAlgebra.nijenhuisDeformedHom K n L N)

@[simp, grind =] theorem nijenhuisRepresentation_apply (K : Type*) {n : ℕ} {L : Type*}
    [CommRing K] [AddCommGroup L] [Module K L] [FilippovAlgebra K n L] (N : Module.End K L)
    [Fact (FilippovAlgebra.IsNijenhuis K n N)]
    (x : Fin (n - 1) → FilippovAlgebra.NijenhuisDeformed K n L N) (z : L) :
    (nijenhuisRepresentation K n L N).toAlternatingMap x z =
      nijenhuisRepMap K n N (FilippovAlgebra.NijenhuisDeformed.val ∘ x) z := by
  change ((FilippovRepresentation.adjoint K n L).toAlternatingMap.compLinearMap
    (FilippovAlgebra.nijenhuisDeformedHom K n L N).toLinearMap) x z = _
  rw [FilippovRepresentation.toAlternatingMap_adjoint, AlternatingMap.compLinearMap_apply,
    nijenhuisRepMap_apply]
  simp only [FilippovHom.toLinearMap_apply, FilippovAlgebra.nijenhuisDeformedHom_apply]; rfl

/-- Type wrapper equipping `L` with the NS-$n$-Lie algebra structure induced by `N`. -/
structure NijenhuisNSFilippov (K : Type*) (n : ℕ) (L : Type*) [CommRing K] [AddCommGroup L]
    [Module K L] (N : Module.End K L) where
  /-- Wrap an element of `L` in `NijenhuisNSFilippov K n L N`. -/
  ofOrig ::
  /-- Underlying element of `L`. -/
  val : L

namespace NijenhuisNSFilippov
section Structure
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  {N : Module.End K L}

@[ext] theorem ext {a b : NijenhuisNSFilippov K n L N} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `NijenhuisNSFilippov K n L N`. -/
instance : AddCommGroup (NijenhuisNSFilippov K n L N) :=
  { add a b := ⟨a.val + b.val⟩, zero := ⟨0⟩, neg a := ⟨-a.val⟩, sub a b := ⟨a.val - b.val⟩,
    nsmul k a := ⟨k • a.val⟩, zsmul k a := ⟨k • a.val⟩, add_assoc _ _ _ := ext (add_assoc _ _ _),
    zero_add _ := ext (zero_add _), add_zero _ := ext (add_zero _),
    nsmul_zero _ := ext (zero_smul ℕ _), nsmul_succ _ _ := ext (succ_nsmul _ _),
    zsmul_zero' _ := ext (zero_smul ℤ _), zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel _ := ext (neg_add_cancel _), sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _),
    add_comm _ _ := ext (add_comm _ _) }

/-- `K`-module structure on `NijenhuisNSFilippov K n L N`. -/
instance : Module K (NijenhuisNSFilippov K n L N) :=
  { smul c a := ⟨c • a.val⟩, one_smul _ := ext (one_smul K _),
    mul_smul _ _ _ := ext (mul_smul _ _ _), smul_zero _ := ext (smul_zero _),
    smul_add _ _ _ := ext (smul_add _ _ _), add_smul _ _ _ := ext (add_smul _ _ _),
    zero_smul _ := ext (zero_smul K _) }

@[simp] theorem val_zero : (0 : NijenhuisNSFilippov K n L N).val = 0 := by rfl
@[simp] theorem val_add (a b : NijenhuisNSFilippov K n L N) :
    (a + b).val = a.val + b.val := by rfl
@[simp] theorem val_neg (a : NijenhuisNSFilippov K n L N) : (-a).val = -a.val := by rfl
@[simp] theorem val_sub (a b : NijenhuisNSFilippov K n L N) :
    (a - b).val = a.val - b.val := by rfl
@[simp] theorem val_smul (c : K) (a : NijenhuisNSFilippov K n L N) :
    (c • a).val = c • a.val := by rfl
variable (K n L N) in
/-- Canonical `K`-linear equivalence identifying `L` with `NijenhuisNSFilippov K n L N`. -/
def linearEquiv : L ≃ₗ[K] NijenhuisNSFilippov K n L N :=
  { toFun := ofOrig, invFun := val, left_inv _ := rfl, right_inv _ := rfl,
    map_add' _ _ := rfl, map_smul' _ _ := rfl }
@[simp] theorem linearEquiv_apply (x : L) : linearEquiv K n L N x = ⟨x⟩ := by rfl
@[simp] theorem linearEquiv_symm_apply (a : NijenhuisNSFilippov K n L N) :
    (linearEquiv K n L N).symm a = a.val := by rfl
variable (K n N) in
/-- Canonical `NSFilippovAlgebra` instance on `NijenhuisNSFilippov K n L N`. -/
instance instNSFilippovAlgebra [FilippovAlgebra K n L] [hn : Fact (2 ≤ n)]
    [hN : Fact (FilippovAlgebra.IsNijenhuis K n N)] :
    NSFilippovAlgebra K n (NijenhuisNSFilippov K n L N) :=
  let _ : NSFilippovAlgebra K n L := nijenhuisNSFilippovAlgebra hn.out hN.out
  NSFilippovAlgebra.ofLinearEquiv (linearEquiv K n L N)
variable (K n N) in
/-- Left NS-$n$-Lie bracket evaluation on `NijenhuisNSFilippov K n L N`. -/
@[simp, grind =] theorem val_leftBracket [FilippovAlgebra K n L] [hn : Fact (2 ≤ n)]
    [hN : Fact (FilippovAlgebra.IsNijenhuis K n N)] (x : Fin (n - 1) → NijenhuisNSFilippov K n L N)
    (z : NijenhuisNSFilippov K n L N) :
    (NSFilippovAlgebra.leftBracket K n x z).val = nijenhuisRepMap K n N (val ∘ x) z.val := by
  have h1 := @NSFilippovAlgebra.ofLinearEquiv_leftBracket K n L (NijenhuisNSFilippov K n L N)
    _ _ _ _ _ (nijenhuisNSFilippovAlgebra hn.out hN.out) (linearEquiv K n L N) x z
  have h2 := congrArg (linearEquiv K n L N).symm h1
  change (NSFilippovAlgebra.leftBracket K n x z).val = _
  rw [← linearEquiv_symm_apply, h2, LinearEquiv.symm_apply_apply]
  change (@NSFilippovAlgebra.leftBracket K n L _ _ _
    (nijenhuisNSFilippovAlgebra hn.out hN.out) (val ∘ x) z.val) = _
  rw [nijenhuisNSFilippovAlgebra, nsFilippovAlgebraOfAdjointComp_leftBracket]
  rfl
variable (K n N) in
/-- Skew NS-$n$-Lie bracket evaluation on `NijenhuisNSFilippov K n L N`. -/
@[simp, grind =] theorem val_skewBracket [FilippovAlgebra K n L] [hn : Fact (2 ≤ n)]
    [hN : Fact (FilippovAlgebra.IsNijenhuis K n N)] (x : Fin n → NijenhuisNSFilippov K n L N) :
    (NSFilippovAlgebra.skewBracket K x).val = nijenhuisNSSkewBracket K n N (val ∘ x) := by
  have h1 := @NSFilippovAlgebra.ofLinearEquiv_skewBracket K n L (NijenhuisNSFilippov K n L N)
    _ _ _ _ _ (nijenhuisNSFilippovAlgebra hn.out hN.out) (linearEquiv K n L N) x
  have h2 := congrArg (linearEquiv K n L N).symm h1
  change (NSFilippovAlgebra.skewBracket K x).val = _
  rw [← linearEquiv_symm_apply, h2, LinearEquiv.symm_apply_apply]
  change (@NSFilippovAlgebra.skewBracket K n L _ _ _
    (nijenhuisNSFilippovAlgebra hn.out hN.out) (val ∘ x)) = _
  rw [nijenhuisNSFilippovAlgebra, nsFilippovAlgebraOfAdjointComp_skewBracket]
variable (K n N) in
/-- The sub-adjacent bracket on `NijenhuisNSFilippov K n L N` is the `(n - 1)`-st Nijenhuis
deformed bracket on `L`. -/
@[grind =] theorem val_subAdjacentBracket [FilippovAlgebra K n L] [hn : Fact (2 ≤ n)]
    [Fact (FilippovAlgebra.IsNijenhuis K n N)] (x : Fin n → NijenhuisNSFilippov K n L N) :
    (subAdjacentBracket K x).val =
      FilippovAlgebra.iteratedNijenhuisBracket K n N (n - 1) (val ∘ x) := by
  change (linearEquiv K n L N).symm (subAdjacentBracket K x) = _
  rw [subAdjacentBracket_apply, map_add, map_sum, ← nijenhuisNS_subAdjacentBracket K hn.out N,
    nsSubAdjacentBracket_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    change (-1 : K) ^ (n - 1 - i.val) •
      (NSFilippovAlgebra.leftBracket K n (FilippovAlgebra.removeNth i x) (x i)).val = _
    rw [val_leftBracket, nns_removeNth_comp]; rfl
  · exact val_skewBracket K n N x
end Structure
end NijenhuisNSFilippov

/-! ### 2. Non-Degenerate Nijenhuis NS-$n$-Lie Witness -/

/-- For `n ≥ 2` and any commutative ring `K` in which `((n - 1 : ℕ) : K) ≠ 0`, the Nijenhuis
NS-$n$-Lie algebra on `DetFilippov K n × DetFilippov K n` induced by `detProdProjNijenhuis K n`
has both `leftBracket ≠ 0` and `skewBracket ≠ 0`. -/
theorem detProdProjNijenhuisNSFilippov_nondegenerate {K : Type*} {n : ℕ} [CommRing K]
    [Nontrivial K] (hn : 2 ≤ n) (hnK : ((n - 1 : ℕ) : K) ≠ 0) :
    let _ : Fact (2 ≤ n) := ⟨hn⟩
    let _ : Fact (FilippovAlgebra.IsNijenhuis K n (FilippovAlgebra.detProdProjNijenhuis K n)) :=
      ⟨FilippovAlgebra.isNijenhuis_detProdProjNijenhuis K n (by omega)⟩
    let A := NijenhuisNSFilippov K n (DetFilippov K n × DetFilippov K n)
      (FilippovAlgebra.detProdProjNijenhuis K n)
    (∃ (x : Fin (n - 1) → A) (z : A), NSFilippovAlgebra.leftBracket K n x z ≠ 0) ∧
    (∃ y : Fin n → A, NSFilippovAlgebra.skewBracket K y ≠ 0) := by
  let _ : Fact (2 ≤ n) := ⟨hn⟩
  let _ : Fact (FilippovAlgebra.IsNijenhuis K n (FilippovAlgebra.detProdProjNijenhuis K n)) :=
    ⟨FilippovAlgebra.isNijenhuis_detProdProjNijenhuis K n (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let u : Fin (m + 1) → DetFilippov K (m + 1) :=
    fun i ↦ DetFilippov.ofPi K (m + 1) (Pi.single i.castSucc 1)
  have hbr_last : DetFilippov.toPi K (m + 1) (FilippovAlgebra.bracket K u) (Fin.last (m + 1)) =
      (-1 : K) ^ (m + 1) := by
    simp only [u, DetFilippov.toPi_bracket, Function.comp_def, DetFilippov.toPi_ofPi,
      FilippovAlgebra.detBracket_apply, Fin.val_last, Fin.succAbove_last]
    have hone : (Matrix.of fun (i j : Fin (m + 1)) ↦
        (Pi.single i.castSucc (1 : K) : Fin (m + 2) → K) j.castSucc) = 1 := by
      ext i j; simp [Matrix.one_apply, Pi.single_apply, Fin.castSucc_inj, eq_comm]
    rw [hone, Matrix.det_one, mul_one]
  have hu : FilippovAlgebra.bracket K u ≠ 0 := fun h ↦ (isUnit_one.neg.pow (m + 1)).ne_zero <| by
    have hlast := congrArg (fun v ↦ DetFilippov.toPi K (m + 1) v (Fin.last (m + 1))) h
    rwa [map_zero, Pi.zero_apply, hbr_last] at hlast
  refine ⟨⟨fun i : Fin m ↦ ⟨(u i.castSucc, 0)⟩, ⟨(u (Fin.last m), 0)⟩, fun h ↦ hu ?_⟩,
    ⟨fun i : Fin (m + 1) ↦ ⟨(u i, 0)⟩, fun h ↦ ?_⟩⟩
  · have hfst := congrArg (fun a ↦ a.val.1) h
    simp only [NijenhuisNSFilippov.val_leftBracket, NijenhuisNSFilippov.val_zero, Prod.fst_zero,
      nijenhuisRepMap_apply, FilippovAlgebra.adAlternating_apply,
      FilippovAlgebra.fst_bracket] at hfst
    have harg : (Prod.fst ∘ Fin.snoc
        (⇑(FilippovAlgebra.detProdProjNijenhuis K (m + 1)) ∘ NijenhuisNSFilippov.val ∘
          fun i : Fin m ↦ (⟨(u i.castSucc, 0)⟩ :
            NijenhuisNSFilippov K (m + 1) (DetFilippov K (m + 1) × DetFilippov K (m + 1))
              (FilippovAlgebra.detProdProjNijenhuis K (m + 1))))
        (u (Fin.last m), 0)) = u := by
      ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
    rwa [harg] at hfst
  · have hfst := congrArg (fun a ↦ a.val.1) h
    simp only [NijenhuisNSFilippov.val_skewBracket, NijenhuisNSFilippov.val_zero, Prod.fst_zero,
      nijenhuisNSSkewBracket_apply, Prod.fst_neg, neg_eq_zero,
      FilippovAlgebra.detProdProjNijenhuis_apply] at hfst
    rw [FilippovAlgebra.detProdProjNijenhuis_def,
      FilippovAlgebra.fst_iteratedNijenhuisBracket_prodMap] at hfst
    have hid := FilippovAlgebra.iteratedNijenhuisBracket_smul_id
      (L := DetFilippov K (m + 1)) (Nat.succ_pos m) (1 : K) (m - 1)
    have hchoose : (m + 1 - 1).choose (m - 1) = m := by
      rcases m with _ | q; · omega
      simp [Nat.choose_succ_self_right]
    have hm_eq : m + 1 - 2 = m - 1 := by omega
    rw [one_smul, one_pow, mul_one, hchoose] at hid; rw [hm_eq, hid, smul_apply] at hfst
    replace hfst : (m : K) • FilippovAlgebra.bracket K u = 0 := hfst
    have hlast := congrArg (fun v ↦ DetFilippov.toPi K (m + 1) v (Fin.last (m + 1))) hfst
    simp only [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hbr_last] at hlast
    rw [mul_comm] at hlast
    exact hnK (by simpa only [Nat.add_sub_cancel] using
      (isUnit_one.neg.pow (m + 1)).mul_right_eq_zero.mp hlast)

end Papers.arxiv_2108_04407
