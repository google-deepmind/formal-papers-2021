module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06652.AbelianHiggsCuts
public import Papers.arxiv_2110_06652.HiggsSelfStability
import Papers.arxiv_2110_06652.NonAbelianKempfNess
import PaperLib.RepresentationTheory.Quiver.Brick
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Non-Abelian Cycle-Arrow Vanishing Assumption and Conditional Higgs Cut Inequalities

This module formalizes the non-Abelian cycle-arrow vanishing assumption and the conditional
non-Abelian Higgs-branch cut dimension inequality from Section 3.3 of Pierre Descombes and Boris
Pioline, *On the existence of scaling multi-centered black holes* (`arXiv:2110.06652v3`). All
definitions and theorems in this module are verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.CycleArrowVanishingAssumption`: Section 3.3 cycle-arrow vanishing
  assumption (Assumption 3.3) for generic potentials `genericPotentialSetFor V d` and
  King-stable non-Abelian representations.
* `Papers.arxiv_2110_06652.cut_dim_bound_of_cycleArrowVanishingAssumption`,
  `Papers.arxiv_2110_06652.cut_dim_le_compl_of_cycleArrowVanishingAssumption`: conditional
  non-Abelian Higgs cut dimension inequality (Eq. (3.14)).

## Source correspondence

* Section 3.3 (Assumption 3.3, Eq. (3.14))

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

universe u v

section NonAbelianCutBound

private theorem existsUnique_inter_of_card_one {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : (s ∩ t).card = 1) : ∃ b, b ∈ s ∧ b ∈ t ∧ s ∩ t = {b} := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h
  have hmem := Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b)
  exact ⟨b, hmem.1, hmem.2, hb⟩

/-- Non-Abelian cycle-arrow vanishing assumption (Assumption 3.3): the non-Abelian analogue
of Lemma A.8: for a generic potential `ν ∈ genericPotentialSetFor V d`,
any subset of arrows `I` with cycle subset `C ⊆ cutSupportedCycles I`, any sub-potential `μ`
agreeing with `ν` on `C` and vanishing outside `C`, and any King-stable $d$-dimensional
representation `φ` solving `IsPotentialSolution μ φ`, every simple oriented cycle `w ∈ C`
contains at least one arrow on which `φ` vanishes. -/
@[expose]
def CycleArrowVanishingAssumption (V : Type u) [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (d : V → ℕ) : Prop :=
  ∀ ν ∈ genericPotentialSetFor V d,
    ∀ (I : Finset (Total V)) (C : Finset (SimpleCycle V)), C ⊆ cutSupportedCycles I →
      ∀ μ : SimpleCycle V → ℂ, (∀ w ∈ C, μ w = ν w) → (∀ w, w ∉ C → μ w = 0) →
        ∀ (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d),
          IsPotentialSolution μ φ → TauCeti.IsKingStable ζ φ.toQuiverRep →
            ∀ w ∈ C, ∃ a ∈ w.arrows, φ a.left a.right a.hom = 0

/-- Characterization of `CycleArrowVanishingAssumption`. -/
theorem cycleArrowVanishingAssumption_iff (V : Type u) [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (d : V → ℕ) :
    CycleArrowVanishingAssumption V d ↔
      ∀ ν ∈ genericPotentialSetFor V d,
        ∀ (I : Finset (Total V)) (C : Finset (SimpleCycle V)), C ⊆ cutSupportedCycles I →
          ∀ μ : SimpleCycle V → ℂ, (∀ w ∈ C, μ w = ν w) → (∀ w, w ∉ C → μ w = 0) →
            ∀ (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d),
              IsPotentialSolution μ φ → TauCeti.IsKingStable ζ φ.toQuiverRep →
                ∀ w ∈ C, ∃ a ∈ w.arrows, φ a.left a.right a.hom = 0 := Iff.rfl

private theorem toQuiverRep_map_eq_evalPath {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ : TauCeti.dimensionRepSpace ℂ V d) {x y : V} (p : Path x y) (z : Fin (d x) → ℂ) :
    φ.toQuiverRep.map p z = φ.evalPath p z :=
  (TauCeti.QuiverRep.mapₗ_apply ℂ V φ.toQuiverRep p z).symm.trans
    (congrArg (fun f ↦ f z) (TauCeti.RepSpace.mapₗ_toQuiverRep φ p))

private def pathDerivAux {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ δφ : TauCeti.dimensionRepSpace ℂ V d) :
    ∀ {x y : V}, Path x y → ((Fin (d x) → ℂ) →ₗ[ℂ] (Fin (d y) → ℂ))
  | _, _, .nil => 0
  | _, _, .cons p e => (δφ _ _ e).comp (φ.evalPath p) + (φ _ _ e).comp (pathDerivAux φ δφ p)

private theorem pathDerivAux_add {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ δ₁ δ₂ : TauCeti.dimensionRepSpace ℂ V d) {x y : V} (p : Path x y) :
    pathDerivAux φ (δ₁ + δ₂) p = pathDerivAux φ δ₁ p + pathDerivAux φ δ₂ p := by
  induction p with
  | nil => simp [pathDerivAux]
  | cons q e ih =>
    simp only [pathDerivAux, TauCeti.RepSpace.add_apply, LinearMap.add_comp, LinearMap.comp_add, ih]
    abel

private theorem pathDerivAux_smul {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ δ : TauCeti.dimensionRepSpace ℂ V d) (r : ℂ) {x y : V} (p : Path x y) :
    pathDerivAux φ (r • δ) p = r • pathDerivAux φ δ p := by
  induction p with
  | nil => simp [pathDerivAux]
  | cons q e ih =>
    simp only [pathDerivAux, TauCeti.RepSpace.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_add, ih]

private theorem pathDerivAux_orbitTangentMap {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ : TauCeti.dimensionRepSpace ℂ V d)
    (ξ : TauCeti.GaugeLieAlgebra ℂ (fun i : V ↦ Fin (d i) → ℂ)) {x y : V} (p : Path x y) :
    pathDerivAux φ (φ.orbitTangentMap ξ) p =
      (ξ y).comp (φ.evalPath p) - (φ.evalPath p).comp (ξ x) := by
  induction p with
  | nil => simp [pathDerivAux]
  | cons q e ih =>
    simp only [pathDerivAux, TauCeti.RepSpace.orbitTangentMap_apply, ih,
      TauCeti.RepSpace.evalPath_cons, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
    abel

private theorem vec_basis_sum_fin {n : ℕ} (u : Fin n → ℂ) :
    u = ∑ k : Fin n, u k • Pi.single k (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]

private theorem hasDerivAt_evalPath_entry_aux {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (φ δφ : TauCeti.dimensionRepSpace ℂ V d) {x y : V} (p : Path x y)
    (u : Fin (d x) → ℂ) (j : Fin (d y)) :
    HasDerivAt (fun t : ℂ ↦ (φ + t • δφ).evalPath p u j) (pathDerivAux φ δφ p u j) 0 := by
  induction p with
  | nil => simpa [TauCeti.RepSpace.evalPath_nil, pathDerivAux] using hasDerivAt_const (0 : ℂ) (u j)
  | @cons x' z q e ih =>
    have hfun : (fun t : ℂ ↦ (φ + t • δφ).evalPath (q.cons e) u j) = fun t : ℂ ↦ ∑ k : Fin (d x'),
        ((φ + t • δφ).evalPath q u k * φ x' z e (Pi.single k 1) j +
          (t * (φ + t • δφ).evalPath q u k) * δφ x' z e (Pi.single k 1) j) := by
      ext t; rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply, TauCeti.RepSpace.add_apply,
        TauCeti.RepSpace.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [vec_basis_sum_fin ((φ + t • δφ).evalPath q u)]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun]
    have hsum : HasDerivAt
        (fun t : ℂ ↦ ∑ k : Fin (d x'),
          ((φ + t • δφ).evalPath q u k * φ x' z e (Pi.single k 1) j +
            (t * (φ + t • δφ).evalPath q u k) * δφ x' z e (Pi.single k 1) j))
        (∑ k : Fin (d x'),
          (pathDerivAux φ δφ q u k * φ x' z e (Pi.single k 1) j +
            (1 * (φ + (0 : ℂ) • δφ).evalPath q u k + 0 * pathDerivAux φ δφ q u k) *
              δφ x' z e (Pi.single k 1) j)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦
        ((ih k).mul_const _).add (((hasDerivAt_id (0 : ℂ)).mul (ih k)).mul_const _)
    convert hsum using 1
    simp only [zero_smul, add_zero, one_mul, zero_mul, pathDerivAux, LinearMap.add_apply,
      LinearMap.comp_apply, Pi.add_apply]
    have hφ : φ x' z e (pathDerivAux φ δφ q u) j =
        ∑ k : Fin (d x'), pathDerivAux φ δφ q u k * φ x' z e (Pi.single k 1) j := by
      conv_lhs => rw [vec_basis_sum_fin (pathDerivAux φ δφ q u)]
      simp [map_sum, map_smul, Finset.sum_apply]
    have hδ : δφ x' z e (φ.evalPath q u) j =
        ∑ k : Fin (d x'), φ.evalPath q u k * δφ x' z e (Pi.single k 1) j := by
      conv_lhs => rw [vec_basis_sum_fin (φ.evalPath q u)]
      simp [map_sum, map_smul, Finset.sum_apply]
    rw [hφ, hδ, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

private theorem trace_comp_eq_double_sum {m n : ℕ}
    (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (B : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ (Fin m → ℂ) (A.comp B) =
      ∑ k : Fin m, ∑ l : Fin n, B (Pi.single k 1) l * A (Pi.single l 1) k := by
  have htr := Matrix.trace_toLin'_eq (LinearMap.toMatrix' (A.comp B))
  rw [Matrix.toLin'_toMatrix'] at htr; rw [htr]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (A.comp B) (Pi.single k 1) k = _; rw [LinearMap.comp_apply]
  conv_lhs => rw [vec_basis_sum_fin (B (Pi.single k 1))]
  simp [map_sum, map_smul, Finset.sum_apply]

private theorem eq_zero_of_forall_trace_comp_eq_zero_fin {m n : ℕ}
    {A : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : ∀ B : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ),
      LinearMap.trace ℂ (Fin n → ℂ) (A.comp B) = 0) : A = 0 := by
  apply LinearMap.toMatrix'.injective; rw [map_zero]; ext r s
  let E : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun p q ↦ if p = s ∧ q = r then 1 else 0
  have htr := h (Matrix.toLin' E)
  rw [← Matrix.toLin'_toMatrix' A, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at htr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E, Matrix.of_apply, mul_ite,
    mul_one, mul_zero] at htr
  have hinner (i : Fin n) :
      (∑ k : Fin m, if k = s ∧ i = r then LinearMap.toMatrix' A i k else 0) =
        if i = r then LinearMap.toMatrix' A r s else 0 := by
    by_cases hir : i = r
    · subst hir; exact (Finset.sum_eq_single s (fun k _ hks ↦ by simp [hks])
        (fun hs ↦ (hs (Finset.mem_univ s)).elim)).trans (by simp)
    · simp [hir]
  simp_rw [hinner] at htr; rw [Finset.sum_ite_eq' Finset.univ r] at htr; simpa using htr

private noncomputable def potentialDerivLinear {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ δφ : TauCeti.dimensionRepSpace ℂ V d) (b : Total V) :
    (Fin (d b.right) → ℂ) →ₗ[ℂ] (Fin (d b.left) → ℂ) := by
  classical exact ∑ w : SimpleCycle V,
    if hb : b ∈ w.arrows then ν w • pathDerivAux φ δφ (complPath w hb) else 0

private theorem hasDerivAt_trace_comp_potentialDeriv {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (ν : SimpleCycle V → ℂ)
    (φ δφ : TauCeti.dimensionRepSpace ℂ V d) (b : Total V)
    (A : (Fin (d b.left) → ℂ) →ₗ[ℂ] (Fin (d b.right) → ℂ)) :
    HasDerivAt
      (fun t : ℂ ↦ LinearMap.trace ℂ (Fin (d b.right) → ℂ)
        (A.comp (potentialDeriv ν b (φ + t • δφ))))
      (LinearMap.trace ℂ (Fin (d b.right) → ℂ)
        (A.comp (potentialDerivLinear ν φ δφ b))) 0 := by
  classical
  have hfun (t : ℂ) : LinearMap.trace ℂ (Fin (d b.right) → ℂ)
      (A.comp (potentialDeriv ν b (φ + t • δφ))) = ∑ w : SimpleCycle V, if hb : b ∈ w.arrows then
        ν w * LinearMap.trace ℂ (Fin (d b.right) → ℂ)
          (A.comp ((φ + t • δφ).evalPath (complPath w hb))) else 0 := by
    have hcomp : A.comp (potentialDeriv ν b (φ + t • δφ)) =
        ∑ w : SimpleCycle V, ν w • A.comp (cycleDeriv w b (φ + t • δφ)) := by
      change A.comp (∑ w : SimpleCycle V, ν w • cycleDeriv w b (φ + t • δφ)) = _
      ext u k; simp [Finset.sum_apply, map_sum, map_smul]
    rw [hcomp, map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hb : b ∈ w.arrows
    · rw [dite_eq_left hb, cycleDeriv_of_mem w hb, map_smul, smul_eq_mul]
    · rw [dite_eq_right hb, cycleDeriv_of_not_mem w hb, LinearMap.comp_zero, smul_zero, map_zero]
  have hlin : LinearMap.trace ℂ (Fin (d b.right) → ℂ) (A.comp (potentialDerivLinear ν φ δφ b)) =
      ∑ w : SimpleCycle V, if hb : b ∈ w.arrows then ν w * LinearMap.trace ℂ (Fin (d b.right) → ℂ)
          (A.comp (pathDerivAux φ δφ (complPath w hb))) else 0 := by
    have hcomp : A.comp (potentialDerivLinear ν φ δφ b) = ∑ w : SimpleCycle V, A.comp
        (if hb : b ∈ w.arrows then ν w • pathDerivAux φ δφ (complPath w hb) else 0) := by
      dsimp only [potentialDerivLinear]; ext u k; simp [Finset.sum_apply, map_sum]
    rw [hcomp, map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hb : b ∈ w.arrows
    · rw [dite_eq_left hb, dite_eq_left hb, LinearMap.comp_smul, map_smul, smul_eq_mul]
    · rw [dite_eq_right hb, dite_eq_right hb, LinearMap.comp_zero, map_zero]
  simp_rw [hfun]; rw [hlin]; refine HasDerivAt.fun_sum fun w _ ↦ ?_
  by_cases hb : b ∈ w.arrows
  · simp only [hb, ↓reduceDIte]; refine HasDerivAt.const_mul (ν w) ?_
    simp_rw [trace_comp_eq_double_sum]
    exact HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_evalPath_entry_aux φ δφ (complPath w hb) (Pi.single k 1) l).mul_const _
  · simp only [hb, ↓reduceDIte]; exact hasDerivAt_const 0 0

private theorem finrank_range_orbitTangentMap_of_selfStable {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    {φ : TauCeti.dimensionRepSpace ℂ V d}
    (hstab : TauCeti.IsKingStable (selfStabilityZeta V d) φ.toQuiverRep) :
    Module.finrank ℂ (LinearMap.range φ.orbitTangentMap) + 1 = ∑ i : V, d i ^ 2 := by
  classical
  let θZ : V → ℤ := fun i ↦ (∑ a : Total V, if a.right = i then (d a.left : ℤ) else 0) -
    ∑ a : Total V, if a.left = i then (d a.right : ℤ) else 0
  have hcast_pair (N : TauCeti.QuiverSubrep φ.toQuiverRep) :
      ((TauCeti.kingPairing θZ N : ℤ) : ℝ) = TauCeti.kingPairing (selfStabilityZeta V d) N := by
    rw [TauCeti.kingPairing_def, TauCeti.kingPairing_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, selfStabilityZeta_apply]
    congr 1; simp only [θZ, Int.cast_sub, Int.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  rw [TauCeti.isKingStable_iff] at hstab
  have hstabZ : TauCeti.IsKingStable θZ φ.toQuiverRep := TauCeti.isKingStable_iff.mpr
    ⟨hstab.1, by exact_mod_cast (hcast_pair ⊤).trans hstab.2.1,
      fun N hb ht ↦ by exact_mod_cast (hcast_pair N).trans_lt (hstab.2.2 N hb ht)⟩
  have hfd : TauCeti.IsFinDim ℂ V φ.toQuiverRep :=
    TauCeti.isFinDim_iff.mpr fun i ↦ inferInstanceAs (FiniteDimensional ℂ (Fin (d i) → ℂ))
  have hvoigt := φ.finrank_range_orbitTangentMap_add_finrank_end
  rw [(hstabZ.isBrick hfd).finrank_end_eq_one hfd] at hvoigt
  exact hvoigt.trans (Finset.sum_congr rfl fun i _ ↦ by rw [Module.finrank_fin_fun])

/-- Helper form of the conditional non-Abelian Higgs-branch cut bound assuming an explicit
D-term solution in the gauge orbit. -/
private theorem cut_dim_bound_of_cycleArrowVanishingAssumption_aux {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i)
    (hassum : CycleArrowVanishingAssumption V d) {ν : SimpleCycle V → ℂ}
    (hν : ν ∈ genericPotentialSetFor V d) {φ : TauCeti.dimensionRepSpace ℂ V d}
    (hpot : IsPotentialSolution ν φ) (hD : IsDTermSolution (selfStabilityZeta V d) φ)
    (hstab : TauCeti.IsKingStable (selfStabilityZeta V d) φ.toQuiverRep)
    {I : Finset (Total V)} (hI : IsCut I) :
    2 * (∑ a ∈ I, d a.left * d a.right) + ∑ i : V, d i ^ 2 ≤
      (∑ a : Total V, d a.left * d a.right) + 1 := by
  classical
  let lam := higgsCurrent (fun a ↦ (d a.left : ℝ) * (d a.right : ℝ)) φ
  have hlam_pos : IsPosConservedCurrent lam :=
    isPosConservedCurrent_higgsCurrent_selfStability hd hD
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := exists_pos_cycle_decomposition hlam_pos
  let J : Finset (Total V) := Finset.univ.filter fun a ↦ φ a.left a.right a.hom = 0
  have hJ_zero : ∀ a : Total V, a ∈ J ↔ φ a.left a.right a.hom = 0 := fun a ↦ by simp [J]
  have huniv_cut : (Finset.univ : Finset (SimpleCycle V)) ⊆ cutSupportedCycles I :=
    fun w _ ↦ (mem_cutSupportedCycles_iff I w).mpr ((isCut_iff I).mp hI w)
  have hJ_strong : IsStrongCut J := fun w ↦ by
    obtain ⟨a, haw, ha0⟩ := hassum ν hν I Finset.univ huniv_cut ν (fun _ _ ↦ rfl)
      (fun u hu ↦ (hu (Finset.mem_univ u)).elim) (selfStabilityZeta V d) φ hpot hstab w
      (Finset.mem_univ w)
    exact ⟨a, haw, (hJ_zero a).mpr ha0⟩
  let Cstar : Finset (SimpleCycle V) := cutSupportedCycles J
  let L : Finset (Total V) := J.filter fun a ↦ ∃ w ∈ Cstar, a ∈ w.arrows
  let μStar : SimpleCycle V → ℂ := fun w ↦ if w ∈ Cstar then ν w else 0
  have hLJ : L ⊆ J := Finset.filter_subset _ J
  have hderiv_L : ∀ a ∈ L, potentialDeriv μStar a φ = 0 := fun a haL ↦ by
    have haJ : a ∈ J := hLJ haL
    have hpot_a : (∑ w : SimpleCycle V, ν w • cycleDeriv w a φ) = 0 := hpot a
    change (∑ w : SimpleCycle V, (if w ∈ Cstar then ν w else 0) • cycleDeriv w a φ) = 0
    rw [← hpot_a]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwC : w ∈ Cstar
    · rw [ite_eq_left hwC]
    · rw [ite_eq_right hwC, zero_smul]
      by_cases haw : a ∈ w.arrows
      · have hpos : 0 < (w.arrows ∩ J).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haw, haJ⟩⟩
        have hne1 : (w.arrows ∩ J).card ≠ 1 :=
          fun h1 ↦ hwC ((mem_cutSupportedCycles_iff J w).mpr h1)
        obtain ⟨e, he_in, hea⟩ := Finset.exists_mem_ne (by omega : 1 < (w.arrows ∩ J).card) a
        have he_er : e ∈ w.arrows.erase a :=
          Finset.mem_erase.mpr ⟨hea, (Finset.mem_inter.mp he_in).1⟩
        have he0 : φ e.left e.right e.hom = 0 :=
          (hJ_zero e).mp (Finset.mem_inter.mp he_in).2
        have he_list : e ∈ (complPath w haw).toTotalList :=
          (mem_toTotalList_complPath_iff w haw e).mpr ⟨(Finset.mem_inter.mp he_in).1, hea⟩
        have hzero_path : ∀ {x y : V} (p : Path x y),
            (∃ f ∈ p.toTotalList, φ f.left f.right f.hom = 0) → φ.evalPath p = 0 := by
          intro x y p
          induction p with
          | nil =>
            rintro ⟨f, hf, _⟩
            rw [Path.toTotalList_nil] at hf
            exact (List.not_mem_nil hf).elim
          | @cons u z q f' ih =>
            rintro ⟨f, hf, hf0⟩
            rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hf
            rw [TauCeti.RepSpace.evalPath_cons]
            rcases hf with hf | rfl
            · rw [ih ⟨f, hf, hf0⟩, LinearMap.comp_zero]
            · rw [hf0, LinearMap.zero_comp]
        rw [cycleDeriv_of_mem w haw φ, hzero_path (complPath w haw) ⟨e, he_list, he0⟩, smul_zero]
      · rw [cycleDeriv_of_not_mem w haw, smul_zero]
  let E' : Finset (Total V) := Finset.univ \ J
  let DomE' := ∀ a : E', (Fin (d a.1.left) → ℂ) →ₗ[ℂ] (Fin (d a.1.right) → ℂ)
  let CodL := ∀ b : L, (Fin (d b.1.right) → ℂ) →ₗ[ℂ] (Fin (d b.1.left) → ℂ)
  let DualL := ∀ b : L, (Fin (d b.1.left) → ℂ) →ₗ[ℂ] (Fin (d b.1.right) → ℂ)
  let extE'Fun (δ : DomE') : TauCeti.dimensionRepSpace ℂ V d := fun i j e ↦
    if h : (⟨i, j, e⟩ : Total V) ∈ E' then δ ⟨⟨i, j, e⟩, h⟩ else 0
  let extE' : DomE' →ₗ[ℂ] TauCeti.dimensionRepSpace ℂ V d :=
    { toFun := extE'Fun
      map_add' δ₁ δ₂ := TauCeti.RepSpace.ext fun i j e ↦ by
        rw [TauCeti.RepSpace.add_apply]; dsimp only [extE'Fun]; split_ifs <;> [rfl; simp]
      map_smul' r δ := TauCeti.RepSpace.ext fun i j e ↦ by
        rw [TauCeti.RepSpace.smul_apply]; dsimp only [extE'Fun]; split_ifs <;> [rfl; simp] }
  let linF : DomE' →ₗ[ℂ] CodL :=
    { toFun δ b := potentialDerivLinear μStar φ (extE' δ) b.1
      map_add' δ₁ δ₂ := funext fun b ↦ by
        rw [Pi.add_apply, map_add]; dsimp only [potentialDerivLinear]
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs with hb <;> [rw [pathDerivAux_add, smul_add]; simp]
      map_smul' r δ := funext fun b ↦ by
        rw [Pi.smul_apply, map_smul]; dsimp only [potentialDerivLinear, RingHom.id_apply]
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs with hb <;> [rw [pathDerivAux_smul, smul_comm]; simp] }
  let Gmap : TauCeti.GaugeLieAlgebra ℂ (fun i : V ↦ Fin (d i) → ℂ) →ₗ[ℂ] DomE' :=
    { toFun ξ a := φ.orbitTangentMap ξ a.1.left a.1.right a.1.hom
      map_add' _ _ := funext fun _ ↦ by rw [map_add]; rfl
      map_smul' _ _ := funext fun _ ↦ by rw [map_smul]; rfl }
  have hext_Gmap : ∀ ξ, extE' (Gmap ξ) = φ.orbitTangentMap ξ := fun ξ ↦
    TauCeti.RepSpace.ext fun i j e ↦ by
      change (if h : (⟨i, j, e⟩ : Total V) ∈ E' then
        φ.orbitTangentMap ξ i j e else 0) = φ.orbitTangentMap ξ i j e
      by_cases hE' : (⟨i, j, e⟩ : Total V) ∈ E'
      · exact dite_eq_left hE'
      · rw [dite_eq_right hE']
        have haJ : (⟨i, j, e⟩ : Total V) ∈ J := by
          by_contra hn; exact hE' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
        rw [TauCeti.RepSpace.orbitTangentMap_apply, (hJ_zero ⟨i, j, e⟩).mp haJ,
          LinearMap.comp_zero, LinearMap.zero_comp, sub_self]
  have hF_G : ∀ ξ, linF (Gmap ξ) = 0 := fun ξ ↦ funext fun b ↦ by
    change potentialDerivLinear μStar φ (extE' (Gmap ξ)) b.1 = 0
    rw [hext_Gmap ξ]; dsimp only [potentialDerivLinear]
    have hterm (w : SimpleCycle V) :
        (if hb : b.1 ∈ w.arrows then
          μStar w • pathDerivAux φ (φ.orbitTangentMap ξ) (complPath w hb) else 0) =
        (ξ b.1.left).comp (μStar w • cycleDeriv w b.1 φ) -
          (μStar w • cycleDeriv w b.1 φ).comp (ξ b.1.right) := by
      by_cases hb : b.1 ∈ w.arrows
      · rw [dite_eq_left hb, pathDerivAux_orbitTangentMap, cycleDeriv_of_mem w hb, smul_sub,
          LinearMap.comp_smul, LinearMap.smul_comp]
      · rw [dite_eq_right hb, cycleDeriv_of_not_mem w hb, smul_zero, LinearMap.comp_zero,
          LinearMap.zero_comp, sub_self]
    have hsum_eq : (∑ w : SimpleCycle V, ((ξ b.1.left).comp (μStar w • cycleDeriv w b.1 φ) -
        (μStar w • cycleDeriv w b.1 φ).comp (ξ b.1.right))) =
        (ξ b.1.left).comp (potentialDeriv μStar b.1 φ) -
          (potentialDeriv μStar b.1 φ).comp (ξ b.1.right) := by
      change _ = (ξ b.1.left).comp (∑ w : SimpleCycle V, μStar w • cycleDeriv w b.1 φ) -
        (∑ w : SimpleCycle V, μStar w • cycleDeriv w b.1 φ).comp (ξ b.1.right)
      ext u k; simp [Finset.sum_apply, map_sum]
    simp_rw [hterm]
    rw [hsum_eq, hderiv_L b.1 b.2, LinearMap.comp_zero, LinearMap.zero_comp, sub_self]
  have hG_rank : Module.finrank ℂ (LinearMap.range Gmap) + 1 = ∑ i : V, d i ^ 2 := by
    let _ : FiniteDimensional ℂ (TauCeti.GaugeLieAlgebra ℂ (fun i : V ↦ Fin (d i) → ℂ)) :=
      inferInstanceAs (FiniteDimensional ℂ (∀ i : V, (Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ)))
    have hker_eq : LinearMap.ker Gmap = LinearMap.ker φ.orbitTangentMap := by
      ext ξ; simp only [LinearMap.mem_ker]
      exact ⟨fun h ↦ by rw [← hext_Gmap ξ, h, map_zero],
        fun h ↦ funext fun _ ↦ by change φ.orbitTangentMap ξ _ _ _ = 0; rw [h]; rfl⟩
    have hr1 := LinearMap.finrank_range_add_finrank_ker Gmap
    have hr2 := LinearMap.finrank_range_add_finrank_ker φ.orbitTangentMap
    have hvoigt := finrank_range_orbitTangentMap_of_selfStable hstab
    rw [hker_eq] at hr1; omega
  have hc_orth_zero : ∀ c : DualL,
      (∀ δ : DomE', (∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ)
        ((c b).comp (linF δ b))) = 0) → c = 0 := fun c horth ↦ by
    let cExt : TauCeti.dimensionRepSpace ℂ V d := fun i j e ↦
      if h : (⟨i, j, e⟩ : Total V) ∈ L then c ⟨⟨i, j, e⟩, h⟩ else 0
    let φHat : TauCeti.dimensionRepSpace ℂ V d := φ + cExt
    have hφHat_L : ∀ b : L, φHat b.1.left b.1.right b.1.hom = c b := fun ⟨b, hb⟩ ↦ by
      change φ b.left b.right b.hom + cExt b.left b.right b.hom = c ⟨b, hb⟩
      rw [(hJ_zero b).mp (hLJ hb), zero_add]; exact dite_eq_left hb
    have hφHat_notJ : ∀ a : Total V, a ∉ J →
        φHat a.left a.right a.hom = φ a.left a.right a.hom := fun a ha ↦ by
      change φ a.left a.right a.hom + cExt a.left a.right a.hom = _
      rw [show cExt a.left a.right a.hom = 0 from dite_eq_right fun hL ↦ ha (hLJ hL), add_zero]
    have hderiv_Cstar_J_eq (b : J) (ψ : TauCeti.dimensionRepSpace ℂ V d) :
        potentialDeriv μStar b.1 (φHat + ψ) = potentialDeriv μStar b.1 (φ + ψ) := by
      change (∑ w : SimpleCycle V, μStar w • cycleDeriv w b.1 (φHat + ψ)) =
        ∑ w : SimpleCycle V, μStar w • cycleDeriv w b.1 (φ + ψ)
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwC : w ∈ Cstar
      · by_cases hbw : b.1 ∈ w.arrows
        · congr 1
          obtain ⟨x₀, _, _, hx₀⟩ :=
            existsUnique_inter_of_card_one ((mem_cutSupportedCycles_iff J w).mp hwC)
          have hbx : b.1 = x₀ := Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_inter.mpr ⟨hbw, b.2⟩)
          refine cycleDeriv_congr w b.1 fun e hew hneb ↦ ?_
          have he_notJ : e ∉ J := fun heJ ↦
            hneb ((Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_inter.mpr ⟨hew, heJ⟩)).trans
              hbx.symm)
          rw [TauCeti.RepSpace.add_apply, TauCeti.RepSpace.add_apply, hφHat_notJ e he_notJ]
        · rw [cycleDeriv_of_not_mem w hbw, cycleDeriv_of_not_mem w hbw]
      · simp [μStar, hwC]
    have hsol_hat : IsPotentialSolution μStar φHat := by
      have hCstar_cut : ∀ w ∈ Cstar, (w.arrows ∩ J).card = 1 :=
        fun w hw ↦ (mem_cutSupportedCycles_iff J w).mp hw
      have hμStar_supp : ∀ w : SimpleCycle V, w ∉ Cstar → μStar w = 0 :=
        fun w hw ↦ ite_eq_right hw
      have hdir_E' : ∀ δ : DomE', potentialDirectionalDeriv μStar φHat (extE' δ) = 0 := fun δ ↦ by
        have htrace_t (t : ℂ) : potentialTraceVal μStar (φHat + t • extE' δ) =
            ∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ)
              ((c b).comp (potentialDeriv μStar b.1 (φ + t • extE' δ))) := by
          rw [potentialTraceVal_eq_sum_trace_comp_potentialDeriv hCstar_cut hμStar_supp
            (φHat + t • extE' δ), ← Finset.sum_coe_sort J]
          have hterm_eq (b : J) :
              LinearMap.trace ℂ (Fin (d b.1.right) → ℂ)
                (((φHat + t • extE' δ) b.1.left b.1.right b.1.hom).comp
                  (potentialDeriv μStar b.1 (φHat + t • extE' δ))) =
              if hbL : b.1 ∈ L then
                LinearMap.trace ℂ (Fin (d b.1.right) → ℂ)
                  ((c ⟨b.1, hbL⟩).comp (potentialDeriv μStar b.1 (φ + t • extE' δ)))
              else 0 := by
            have hδ_J : extE' δ b.1.left b.1.right b.1.hom = 0 :=
              dite_eq_right fun h ↦ (Finset.mem_sdiff.mp h).2 b.2
            by_cases hbL : b.1 ∈ L
            · rw [dite_eq_left hbL, TauCeti.RepSpace.add_apply, TauCeti.RepSpace.smul_apply,
                hφHat_L ⟨b.1, hbL⟩, hδ_J, smul_zero, add_zero,
                hderiv_Cstar_J_eq b (t • extE' δ)]
            · rw [dite_eq_right hbL]
              have hcExt0 : cExt b.1.left b.1.right b.1.hom = 0 := dite_eq_right hbL
              have hφ0 : φ b.1.left b.1.right b.1.hom = 0 := (hJ_zero b.1).mp b.2
              have hφHat0 : (φHat + t • extE' δ) b.1.left b.1.right b.1.hom = 0 := by
                change (φ b.1.left b.1.right b.1.hom + cExt b.1.left b.1.right b.1.hom) +
                  t • extE' δ b.1.left b.1.right b.1.hom = 0
                rw [hφ0, hcExt0, hδ_J, smul_zero, add_zero, add_zero]
              rw [hφHat0, LinearMap.zero_comp, map_zero]
          simp_rw [hterm_eq]
          let embL : L ↪ J := ⟨fun b ↦ ⟨b.1, hLJ b.2⟩, fun ⟨x, _⟩ ⟨y, _⟩ h ↦
            Subtype.ext (by injection h)⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embL))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            exact dite_eq_left b.2
          · intro b _ hb_not
            have hb_notL : b.1 ∉ L := fun hbL ↦
              hb_not (Finset.mem_map.mpr ⟨⟨b.1, hbL⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            exact dite_eq_right hb_notL
        have hd_lhs := hasDerivAt_potentialTraceVal μStar φHat (extE' δ)
        simp_rw [htrace_t] at hd_lhs
        exact (hd_lhs.unique (HasDerivAt.fun_sum fun b _ ↦
          hasDerivAt_trace_comp_potentialDeriv μStar φ (extE' δ) b.1 (c b))).trans (horth δ)
      refine (isPotentialSolution_iff_forall_potentialDirectionalDeriv_eq_zero μStar φHat).mpr
        fun δφ ↦ ?_
      let δres : DomE' := fun e ↦ δφ e.1.left e.1.right e.1.hom
      have heq_dir : potentialDirectionalDeriv μStar φHat δφ =
          potentialDirectionalDeriv μStar φHat (extE' δres) := by
        rw [potentialDirectionalDeriv_apply, potentialDirectionalDeriv_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases haJ : a ∈ J
        · have h0 := hderiv_Cstar_J_eq ⟨a, haJ⟩ 0; rw [add_zero, add_zero] at h0
          by_cases haL : a ∈ L
          · rw [h0.trans (hderiv_L a haL), LinearMap.zero_comp, LinearMap.zero_comp]
          · have hderiv_notL : potentialDeriv μStar a φ = 0 := by
              change (∑ w : SimpleCycle V, μStar w • cycleDeriv w a φ) = 0
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              by_cases hwC : w ∈ Cstar
              · have haw : a ∉ w.arrows := fun haw ↦
                  haL (Finset.mem_filter.mpr ⟨haJ, w, hwC, haw⟩)
                rw [cycleDeriv_of_not_mem w haw, smul_zero]
              · simp [μStar, hwC]
            rw [h0.trans hderiv_notL, LinearMap.zero_comp, LinearMap.zero_comp]
        · have hδa : extE' δres a.left a.right a.hom = δφ a.left a.right a.hom :=
            dite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haJ⟩)
          rw [hδa]
      rw [heq_dir, hdir_E' δres]
    have hstab_hat : TauCeti.IsKingStable (selfStabilityZeta V d) φHat.toQuiverRep := by
      have hstab0 := hstab; rw [TauCeti.isKingStable_iff] at hstab0 ⊢
      have hdim_eq : (⊤ : TauCeti.QuiverSubrep φHat.toQuiverRep).totalDim =
          (⊤ : TauCeti.QuiverSubrep φ.toQuiverRep).totalDim := by
        rw [TauCeti.QuiverSubrep.totalDim_top, TauCeti.QuiverSubrep.totalDim_top]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [dimVector_toQuiverRep, dimVector_toQuiverRep]
      refine ⟨hdim_eq ▸ hstab0.1, kingPairing_selfStabilityZeta_top φHat, fun N hbot htop ↦ ?_⟩
      have hstep : ∀ {u v : V} (p : Path u v) {x : Fin (d u) → ℂ},
          x ∈ N.toSubmodule u → φ.evalPath p x ∈ N.toSubmodule v := by
        intro u v p; induction p with
        | nil => intro x hx; simpa [TauCeti.RepSpace.evalPath_nil] using hx
        | @cons y z q e ih =>
          intro x hx; rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply]
          by_cases heJ : (⟨y, z, e⟩ : Total V) ∈ J
          · rw [(hJ_zero ⟨y, z, e⟩).mp heJ, LinearMap.zero_apply]; exact (N.toSubmodule z).zero_mem
          · have h_eq : φHat y z e = φ y z e := hφHat_notJ ⟨y, z, e⟩ heJ
            rw [← h_eq]
            have hm := N.map_mem e.toPath (ih hx)
            rwa [toQuiverRep_map_eq_evalPath, TauCeti.RepSpace.evalPath_toPath] at hm
      let N' : TauCeti.QuiverSubrep φ.toQuiverRep :=
        { toSubmodule := N.toSubmodule
          map_mem {_ _} p {z} hz := (toQuiverRep_map_eq_evalPath φ p z).symm ▸ hstep p hz }
      have hb' : ⊥ < N' := lt_of_le_of_ne bot_le fun h ↦
        hbot.ne (TauCeti.QuiverSubrep.ext fun i ↦ congrArg (fun M ↦ M.toSubmodule i) h)
      have ht' : N' < ⊤ := lt_of_le_of_ne le_top fun h ↦
        htop.ne (TauCeti.QuiverSubrep.ext fun i ↦ congrArg (fun M ↦ M.toSubmodule i) h)
      exact hstab0.2.2 N' hb' ht'
    refine funext fun ⟨b, hbL⟩ ↦ ?_
    obtain ⟨w, hwC, hbw⟩ := (Finset.mem_filter.mp hbL).2
    obtain ⟨a₀, ha₀w, ha₀0⟩ := hassum ν hν J Cstar (Finset.Subset.refl _) μStar
      (fun u hu ↦ ite_eq_left hu) (fun u hu ↦ ite_eq_right hu)
      (selfStabilityZeta V d) φHat hsol_hat hstab_hat w hwC
    have ha₀_eq : a₀ = b := by
      by_contra hne
      obtain ⟨x₀, _, _, hx₀⟩ :=
        existsUnique_inter_of_card_one ((mem_cutSupportedCycles_iff J w).mp hwC)
      have hbx : b = x₀ := Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_inter.mpr ⟨hbw, hLJ hbL⟩)
      have ha₀_notJ : a₀ ∉ J := fun ha₀J ↦ by
        have ha₀_in : a₀ ∈ ({x₀} : Finset (Total V)) := hx₀ ▸ Finset.mem_inter.mpr ⟨ha₀w, ha₀J⟩
        exact hne ((Finset.mem_singleton.mp ha₀_in).trans hbx.symm)
      rw [hφHat_notJ a₀ ha₀_notJ] at ha₀0; exact ha₀_notJ ((hJ_zero a₀).mpr ha₀0)
    subst ha₀_eq; rw [Pi.zero_apply, ← hφHat_L ⟨a₀, hbL⟩]; exact ha₀0
  have hF_surj : Module.finrank ℂ (LinearMap.range linF) = ∑ b ∈ L, d b.left * d b.right := by
    let toDualCod : DualL →ₗ[ℂ] (CodL →ₗ[ℂ] ℂ) :=
      { toFun c :=
          { toFun y := ∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ) ((c b).comp (y b))
            map_add' y₁ y₂ := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by
                rw [Pi.add_apply, LinearMap.comp_add, map_add]
            map_smul' r y := by
              rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ by
                rw [Pi.smul_apply, LinearMap.comp_smul, map_smul, smul_eq_mul] }
        map_add' c₁ c₂ := LinearMap.ext fun y ↦ by
          change (∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ) (((c₁ + c₂) b).comp (y b))) =
            (∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ) ((c₁ b).comp (y b))) +
              ∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ) ((c₂ b).comp (y b))
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [Pi.add_apply, LinearMap.add_comp, map_add]
        map_smul' r c := LinearMap.ext fun y ↦ by
          change (∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ) (((r • c) b).comp (y b))) =
            r * ∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ) ((c b).comp (y b))
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
            rw [Pi.smul_apply, LinearMap.smul_comp, map_smul, smul_eq_mul] }
    have hfin_CodL : Module.finrank ℂ CodL = ∑ b ∈ L, d b.left * d b.right := by
      rw [Module.finrank_pi_fintype ℂ, ← Finset.sum_coe_sort L]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Module.finrank_linearMap ℂ ℂ, Module.finrank_fin_fun, Module.finrank_fin_fun, mul_comm]
    have hfin_DualL : Module.finrank ℂ DualL = ∑ b ∈ L, d b.left * d b.right := by
      rw [Module.finrank_pi_fintype ℂ, ← Finset.sum_coe_sort L]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Module.finrank_linearMap ℂ ℂ, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have htoDual_inj : Function.Injective toDualCod := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      rw [LinearMap.mem_ker] at hc; refine funext fun b₀ ↦ ?_
      refine eq_zero_of_forall_trace_comp_eq_zero_fin fun B ↦ ?_
      let yB : CodL :=
        Pi.single (M := fun b : L ↦ (Fin (d b.1.right) → ℂ) →ₗ[ℂ] (Fin (d b.1.left) → ℂ)) b₀ B
      have hy0 := LinearMap.congr_fun hc yB
      change (∑ b : L, LinearMap.trace ℂ (Fin (d b.1.right) → ℂ) ((c b).comp (yB b))) = 0 at hy0
      rw [Finset.sum_eq_single b₀ (fun b _ hne ↦ by simp [yB, Pi.single_eq_of_ne hne])
        (fun hb ↦ (hb (Finset.mem_univ b₀)).elim)] at hy0
      simpa [yB] using hy0
    have htoDual_top : LinearMap.range toDualCod = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hr := LinearMap.finrank_range_add_finrank_ker toDualCod
      rw [LinearMap.ker_eq_bot.mpr htoDual_inj, finrank_bot, add_zero, hfin_DualL] at hr
      rw [hr, Subspace.dual_finrank_eq, hfin_CodL]
    have hquot_sub : Subsingleton ((CodL ⧸ LinearMap.range linF) →ₗ[ℂ] ℂ) := by
      refine ⟨fun g₁ g₂ ↦ ?_⟩
      suffices h0 : ∀ g : (CodL ⧸ LinearMap.range linF) →ₗ[ℂ] ℂ, g = 0 by rw [h0 g₁, h0 g₂]
      intro g
      obtain ⟨c, hc⟩ : g.comp (LinearMap.range linF).mkQ ∈ LinearMap.range toDualCod := by
        rw [htoDual_top]; trivial
      have hc0 : c = 0 := hc_orth_zero c fun δ ↦ by
        change toDualCod c (linF δ) = 0
        rw [hc, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self linF δ), map_zero]
      rw [hc0, map_zero] at hc
      exact LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range linF) q
        exact (LinearMap.congr_fun hc y).symm.trans rfl
    have hq_dim : Module.finrank ℂ (CodL ⧸ LinearMap.range linF) = 0 := by
      rw [← Subspace.dual_finrank_eq]; exact Module.finrank_zero_of_subsingleton
    have hq_add := Submodule.finrank_quotient_add_finrank (LinearMap.range linF)
    rw [hq_dim, zero_add, hfin_CodL] at hq_add; exact hq_add
  have hfin_DomE' : Module.finrank ℂ DomE' = ∑ a ∈ E', d a.left * d a.right := by
    rw [Module.finrank_pi_fintype ℂ, ← Finset.sum_coe_sort E']
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Module.finrank_linearMap ℂ ℂ, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hJL_bound : (∑ b ∈ J, d b.left * d b.right) + (∑ b ∈ L, d b.left * d b.right) +
      (∑ i : V, d i ^ 2) ≤ (∑ a : Total V, d a.left * d a.right) + 1 := by
    have hdim_le :
        Module.finrank ℂ (LinearMap.range Gmap) ≤ Module.finrank ℂ (LinearMap.ker linF) := by
      apply Submodule.finrank_mono; rintro _ ⟨ξ, rfl⟩; exact hF_G ξ
    have hrn := LinearMap.finrank_range_add_finrank_ker linF
    rw [hF_surj, hfin_DomE'] at hrn
    have hpart : (∑ a ∈ E', d a.left * d a.right) + ∑ b ∈ J, d b.left * d b.right =
        ∑ a : Total V, d a.left * d a.right := Finset.sum_sdiff (Finset.subset_univ J)
    omega
  let Rfn : Total V → ℝ := fun a ↦ if a ∈ J then if a ∈ L then 2 else 1 else 0
  have hR_sum_nat : (∑ a : Total V, (d a.left : ℝ) * (d a.right : ℝ) * Rfn a) =
      (((∑ b ∈ J, d b.left * d b.right : ℕ) : ℝ) +
       ((∑ b ∈ L, d b.left * d b.right : ℕ) : ℝ)) := by
    have hsplit (a : Total V) : (d a.left : ℝ) * (d a.right : ℝ) * Rfn a =
        (if a ∈ J then (d a.left : ℝ) * (d a.right : ℝ) else 0) +
        (if a ∈ L then (d a.left : ℝ) * (d a.right : ℝ) else 0) := by
      dsimp only [Rfn]
      by_cases haJ : a ∈ J <;> by_cases haL : a ∈ L
      · simp only [haJ, haL, ↓reduceIte]; ring
      · simp [haJ, haL]
      · exact (haJ (hLJ haL)).elim
      · simp [haJ, haL]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      show Finset.univ.filter (· ∈ J) = J from Finset.ext fun a ↦ by simp,
      show Finset.univ.filter (· ∈ L) = L from Finset.ext fun a ↦ by simp]
    push_cast; rfl
  have hRI_le_R : ∀ w : SimpleCycle V,
      cycleCharge (cutCharge I) w ≤ cycleCharge Rfn w := fun w ↦ by
    rw [cycleCharge_cutCharge, (isCut_iff I).mp hI w, Nat.cast_one, mul_one]
    obtain ⟨a₀, ha₀w, ha₀J⟩ := hJ_strong w
    by_cases hJ1 : (w.arrows ∩ J).card = 1
    · have hwC : w ∈ Cstar := (mem_cutSupportedCycles_iff J w).mpr hJ1
      have ha₀L : a₀ ∈ L := Finset.mem_filter.mpr ⟨ha₀J, w, hwC, ha₀w⟩
      have ha₀_val : Rfn a₀ = 2 := by simp [Rfn, ha₀J, ha₀L]
      rw [cycleCharge_def]
      exact ha₀_val.symm.trans_le (Finset.single_le_sum (f := Rfn)
        (fun a _ ↦ by dsimp only [Rfn]; split_ifs <;> norm_num) ha₀w)
    · have hpos : 0 < (w.arrows ∩ J).card :=
        Finset.card_pos.mpr ⟨a₀, Finset.mem_inter.mpr ⟨ha₀w, ha₀J⟩⟩
      have hge2 : 2 ≤ (w.arrows ∩ J).card := by omega
      have h1 : ∀ a ∈ w.arrows ∩ J, (1 : ℝ) ≤ Rfn a := fun a ha ↦ by
        have haJ := (Finset.mem_inter.mp ha).2
        dsimp only [Rfn]; split_ifs <;> norm_num
      have hsum_ge : 2 ≤ ∑ a ∈ w.arrows ∩ J, Rfn a :=
        calc (2 : ℝ) ≤ ((w.arrows ∩ J).card : ℝ) := by exact_mod_cast hge2
          _ = ∑ _a ∈ w.arrows ∩ J, (1 : ℝ) := by simp
          _ ≤ ∑ a ∈ w.arrows ∩ J, Rfn a := Finset.sum_le_sum h1
      rw [cycleCharge_def]
      exact hsum_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun a _ _ ↦ by dsimp only [Rfn]; split_ifs <;> norm_num)
  have hpair_le : (∑ a : Total V, cutCharge I a * lam a) ≤ ∑ a : Total V, Rfn a * lam a := by
    rw [← hμ_eq, sum_mul_boundaryMap₂, sum_mul_boundaryMap₂]
    exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hRI_le_R w) (hμ_pos w).le
  have hI_sum : 2 * (∑ a ∈ I, (d a.left : ℝ) * (d a.right : ℝ)) ≤
      ∑ a : Total V, cutCharge I a * lam a := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ I)
      (fun a _ ha_notI ↦ by rw [cutCharge_apply, ite_eq_right ha_notI, zero_mul])]
    refine Finset.sum_le_sum fun a haI ↦ ?_
    rw [cutCharge_apply, ite_eq_left haI]; dsimp only [lam]; rw [higgsCurrent_apply]
    linarith [arrowNormSq_nonneg (φ a.left a.right a.hom)]
  have hR_sum : (∑ a : Total V, Rfn a * lam a) =
      ∑ a : Total V, (d a.left : ℝ) * (d a.right : ℝ) * Rfn a :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases haJ : a ∈ J
      · have ha0 : φ a.left a.right a.hom = 0 := (hJ_zero a).mp haJ
        change Rfn a * higgsCurrent (fun b ↦ (d b.left : ℝ) * (d b.right : ℝ)) φ a = _
        rw [higgsCurrent_apply, arrowNormSq_eq_zero_iff.mpr ha0, add_zero]
        ring
      · simp [Rfn, haJ]
  have hreal : (2 * ((∑ a ∈ I, d a.left * d a.right : ℕ) : ℝ)) ≤
      (((∑ b ∈ J, d b.left * d b.right : ℕ) : ℝ) +
       ((∑ b ∈ L, d b.left * d b.right : ℕ) : ℝ)) := by
    have h2I : (2 * ((∑ a ∈ I, d a.left * d a.right : ℕ) : ℝ)) =
        2 * (∑ a ∈ I, (d a.left : ℝ) * (d a.right : ℝ)) := by push_cast; rfl
    rw [h2I, ← hR_sum_nat]
    linarith
  have hnat : 2 * (∑ a ∈ I, d a.left * d a.right) ≤
      (∑ b ∈ J, d b.left * d b.right) + ∑ b ∈ L, d b.left * d b.right := by
    exact_mod_cast hreal
  omega

/-- **Conditional non-Abelian Higgs-branch cut bound** (Eq. (3.14), Section 3.3):
under `CycleArrowVanishingAssumption V d`, if `φ` is a $d$-dimensional (`∀ i, 1 ≤ d i`) King
self-stable potential solution for a generic potential `ν ∈ genericPotentialSetFor V d`,
then every cut `I` (`IsCut I`) satisfies
$2 \sum_{a \in I} d_{s(a)} d_{t(a)} + \sum_{i \in V} d_i^2 \le
\sum_{a \in Q_1} d_{s(a)} d_{t(a)} + 1$.
By King's Proposition 6.5 (`exists_gauge_isDTermSolution_of_isKingStable`), the `TauCeti.GaugeGroup`
orbit of `φ` contains a D-term solution, and F-term criticality and King stability are
gauge-invariant. -/
theorem cut_dim_bound_of_cycleArrowVanishingAssumption {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i)
    (hassum : CycleArrowVanishingAssumption V d) {ν : SimpleCycle V → ℂ}
    (hν : ν ∈ genericPotentialSetFor V d) {φ : TauCeti.dimensionRepSpace ℂ V d}
    (hpot : IsPotentialSolution ν φ)
    (hstab : TauCeti.IsKingStable (selfStabilityZeta V d) φ.toQuiverRep)
    {I : Finset (Total V)} (hI : IsCut I) :
    2 * (∑ a ∈ I, d a.left * d a.right) + ∑ i : V, d i ^ 2 ≤
      (∑ a : Total V, d a.left * d a.right) + 1 := by
  obtain ⟨g, hDψ⟩ := exists_gauge_isDTermSolution_of_isKingStable (selfStabilityZeta V d) φ hstab
  have hpotψ : IsPotentialSolution ν (g • φ) := isPotentialSolution_gauge_smul g hpot
  have hstabψ : TauCeti.IsKingStable (selfStabilityZeta V d) (g • φ).toQuiverRep :=
    (TauCeti.isKingStable_congr (TauCeti.RepSpace.isoOfSmulEq g rfl)
      (selfStabilityZeta V d)).mp hstab
  exact cut_dim_bound_of_cycleArrowVanishingAssumption_aux hd hassum hν hpotψ hDψ hstabψ hI

/-- Subtracted integral form of `cut_dim_bound_of_cycleArrowVanishingAssumption`
(Eq. (3.14)):
$\sum_{a \in I} d_{s(a)} d_{t(a)} \le \sum_{a \in Q_1 \setminus I} d_{s(a)} d_{t(a)} -
\sum_{i \in V} d_i^2 + 1$. -/
theorem cut_dim_le_compl_of_cycleArrowVanishingAssumption {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i) (hassum : CycleArrowVanishingAssumption V d)
    {ν : SimpleCycle V → ℂ} (hν : ν ∈ genericPotentialSetFor V d)
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hpot : IsPotentialSolution ν φ)
    (hstab : TauCeti.IsKingStable (selfStabilityZeta V d) φ.toQuiverRep)
    {I : Finset (Total V)} (hI : IsCut I) :
    (∑ a ∈ I, (d a.left * d a.right : ℤ)) ≤
      (∑ a ∈ Finset.univ \ I, (d a.left * d a.right : ℤ)) - (∑ i : V, (d i : ℤ) ^ 2) + 1 := by
  have hbd := cut_dim_bound_of_cycleArrowVanishingAssumption hd hassum hν hpot hstab hI
  have hpart := Finset.sum_sdiff (f := fun a : Total V ↦ d a.left * d a.right)
    (Finset.subset_univ I)
  have hbdZ : ((2 * (∑ a ∈ I, d a.left * d a.right) + ∑ i : V, d i ^ 2 : ℕ) : ℤ) ≤
      (((∑ a : Total V, d a.left * d a.right) + 1 : ℕ) : ℤ) := by exact_mod_cast hbd
  rw [← hpart] at hbdZ; push_cast at hbdZ; linarith

/-- Joint non-vacuity witness for `cut_dim_bound_of_cycleArrowVanishingAssumption` and
`cut_dim_le_compl_of_cycleArrowVanishingAssumption` on `Cyclic433` with `d = fun _ ↦ 1`: all
hypotheses (`1 ≤ d i`, `CycleArrowVanishingAssumption`, `ν ∈ genericPotentialSetFor`,
`IsPotentialSolution`, `IsKingStable`, and `IsCut`) hold simultaneously. -/
theorem nonvacuity_cut_dim_le_compl_of_cycleArrowVanishingAssumption :
    ∃ (ν : SimpleCycle Cyclic433 → ℂ)
      (φ : TauCeti.dimensionRepSpace ℂ Cyclic433 (fun _ ↦ 1)),
      (∀ _ : Cyclic433, 1 ≤ (1 : ℕ)) ∧
      CycleArrowVanishingAssumption Cyclic433 (fun _ ↦ 1) ∧
      ν ∈ genericPotentialSetFor Cyclic433 (fun _ ↦ 1) ∧
      IsPotentialSolution ν φ ∧
      TauCeti.IsKingStable (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) φ.toQuiverRep ∧
      IsCut Cyclic433.cut01 := by
  obtain ⟨ν, ψ, hν, hpot, _, hstab, _⟩ := exists_generic_selfStable_dterm_cut_cyclic433
  refine ⟨ν, ψ, fun _ ↦ le_rfl, ?_, hν, hpot, hstab, Cyclic433.isCut_cut01.1⟩
  intro ν' hν' I' C' hC' μ hμ_in hμ_out ζ' φ' hpot' _ w hwC
  exact (simpleCycleTrace_eq_zero_of_mem_genericPotentialSet hν' I' hC' hμ_in hμ_out hpot' hwC).2

end NonAbelianCutBound

end Papers.arxiv_2110_06652
