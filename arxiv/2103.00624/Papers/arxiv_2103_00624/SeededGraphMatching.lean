module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donniell E. Fishkind, Felix Parker,
   Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey E. Priebe, Vince
   Lyzinski, "The Phantom Alignment Strength Conjecture: Practical use of graph matching
   alignment strength to indicate a meaningful graph match", arXiv:2103.00624v2,
   https://arxiv.org/abs/2103.00624, DOI: https://doi.org/10.1007/s41109-021-00398-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Seeded Graph Matching, Disagreements, and Alignment Strength

This module formalizes the deterministic seeded graph matching framework, edge disagreement counts,
graph densities, and full and restricted alignment strength statistics from Section 2 of Donniell
E. Fishkind, Felix Parker, Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey
Priebe, and Vince Lyzinski, *"The Phantom Alignment Strength Conjecture: Practical use of graph
matching alignment strength to indicate a meaningful graph match"* (`arXiv:2103.00624v2`):

1. **Seeded bijections and match ratio**: the seed-agreement predicate
   `Papers.«arxiv-2103.00624».IsSeededBijection`, the finset
   `Papers.«arxiv-2103.00624».seededBijections` (`Π^S`), the nonseed restriction equivalence
   `Papers.«arxiv-2103.00624».seededBijectionsEquiv`, its factorial cardinality
   `(Fintype.card V₁ - #S).factorial`, and the nonseed `Papers.«arxiv-2103.00624».matchRatio` in
   `[0, 1]` with exact recovery characterization.
2. **Edge, full, and restricted disagreements**: single-pair indicator
   `Papers.«arxiv-2103.00624».edgeDisagreement` and its quadratic `{0, 1}` identity
   `a + b - 2 * a * b`, `Papers.«arxiv-2103.00624».fullDisagreements` (`𝒟'`),
   `Papers.«arxiv-2103.00624».restrictedDisagreements` (`𝒟`), induced nonseed subgraph bridges, and
   the three-way partition of `fullDisagreements` into seed–seed, seed–nonseed, and
   nonseed–nonseed pairs.
3. **Seeded graph matching optimization**: `Papers.«arxiv-2103.00624».IsOptimalSeededMatch`,
   existence of optimal seeded matchings, canonical selector
   `Papers.«arxiv-2103.00624».optimalSeededMatch` (`φ̂`), and strict-minimum uniqueness criteria.
4. **Graph densities and alignment strength**: `Papers.«arxiv-2103.00624».fullDensity` (`𝔡'`),
   `Papers.«arxiv-2103.00624».restrictedDensity` (`𝔡`),
   `Papers.«arxiv-2103.00624».fullAlignmentStrength` (`𝔰𝔱𝔯'`), and
   `Papers.«arxiv-2103.00624».restrictedAlignmentStrength` (`𝔰𝔱𝔯`), together with the exact
   permutation-average disagreement identity, the closed-form density formulas for full and
   restricted alignment strength, isomorphism and average-disagreement evaluations, and concrete
   benchmarks on `SimpleGraph.pathGraph 4`.

## Main declarations

- `Papers.«arxiv-2103.00624».IsSeededBijection`, `Papers.«arxiv-2103.00624».seededBijections`,
  `Papers.«arxiv-2103.00624».seededBijectionsEquiv`,
  `Papers.«arxiv-2103.00624».card_seededBijections`, `Papers.«arxiv-2103.00624».matchRatio`,
  `Papers.«arxiv-2103.00624».matchRatio_eq_one_iff`.
- `Papers.«arxiv-2103.00624».edgeDisagreement`, `Papers.«arxiv-2103.00624».fullDisagreements`,
  `Papers.«arxiv-2103.00624».restrictedDisagreements`,
  `Papers.«arxiv-2103.00624».seedSeedDisagreements`,
  `Papers.«arxiv-2103.00624».seedNonseedDisagreements`,
  `Papers.«arxiv-2103.00624».fullDisagreements_eq_add_seed_nonseed`.
- `Papers.«arxiv-2103.00624».IsOptimalSeededMatch`,
  `Papers.«arxiv-2103.00624».exists_isOptimalSeededMatch`,
  `Papers.«arxiv-2103.00624».optimalSeededMatch`,
  `Papers.«arxiv-2103.00624».forall_isOptimalSeededMatch_eq_iff`,
  `Papers.«arxiv-2103.00624».optimalSeededMatch_eq_of_strict_min`.
- `Papers.«arxiv-2103.00624».fullDensity`, `Papers.«arxiv-2103.00624».restrictedDensity`,
  `Papers.«arxiv-2103.00624».fullAlignmentStrength`,
  `Papers.«arxiv-2103.00624».restrictedAlignmentStrength`,
  `Papers.«arxiv-2103.00624».inv_factorial_mul_sum_fullDisagreements`,
  `Papers.«arxiv-2103.00624».inv_factorial_mul_sum_restrictedDisagreements`,
  `Papers.«arxiv-2103.00624».fullAlignmentStrength_eq_density_formula`,
  `Papers.«arxiv-2103.00624».restrictedAlignmentStrength_eq_density_formula`,
  `Papers.«arxiv-2103.00624».restrictedAlignmentStrength_refl_eq_density_formula`,
  `Papers.«arxiv-2103.00624».fullAlignmentStrength_eq_one_of_iso`,
  `Papers.«arxiv-2103.00624».optimalSeededMatch_pathGraph_four_singleton_zero`.

## Source correspondence

`manuscript.tex` (`arXiv:2103.00624v2`, `\label{sec:overview}`):
- `\label{sec:overview}` (seed-preserving bijections `Π^S` and match ratio):
  `Papers.«arxiv-2103.00624».IsSeededBijection`, `Papers.«arxiv-2103.00624».seededBijections`,
  `Papers.«arxiv-2103.00624».seededBijectionsEquiv`,
  `Papers.«arxiv-2103.00624».card_seededBijections`, `Papers.«arxiv-2103.00624».matchRatio`,
  `Papers.«arxiv-2103.00624».matchRatio_eq_one_iff`.
- `\label{eqn:dis}`, `\label{eqn:dis2}`: `Papers.«arxiv-2103.00624».edgeDisagreement`,
  `Papers.«arxiv-2103.00624».fullDisagreements`,
  `Papers.«arxiv-2103.00624».restrictedDisagreements`,
  `Papers.«arxiv-2103.00624».restrictedDisagreements_eq_fullDisagreements_induce`,
  `Papers.«arxiv-2103.00624».fullDisagreements_eq_add_seed_nonseed`.
- `\label{eqn:optim}`: `Papers.«arxiv-2103.00624».IsOptimalSeededMatch`,
  `Papers.«arxiv-2103.00624».exists_isOptimalSeededMatch`,
  `Papers.«arxiv-2103.00624».optimalSeededMatch`,
  `Papers.«arxiv-2103.00624».forall_isOptimalSeededMatch_eq_iff`,
  `Papers.«arxiv-2103.00624».optimalSeededMatch_eq_of_strict_min`.
- `\label{eqn:as}`, `\label{eqn:asf}`: `Papers.«arxiv-2103.00624».fullDensity`,
  `Papers.«arxiv-2103.00624».restrictedDensity`, `Papers.«arxiv-2103.00624».fullAlignmentStrength`,
  `Papers.«arxiv-2103.00624».restrictedAlignmentStrength`,
  `Papers.«arxiv-2103.00624».inv_factorial_mul_sum_fullDisagreements`,
  `Papers.«arxiv-2103.00624».inv_factorial_mul_sum_restrictedDisagreements`,
  `Papers.«arxiv-2103.00624».fullAlignmentStrength_eq_density_formula`,
  `Papers.«arxiv-2103.00624».restrictedAlignmentStrength_eq_density_formula`,
  `Papers.«arxiv-2103.00624».restrictedAlignmentStrength_refl_eq_density_formula`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open SimpleGraph
open scoped Finset

/-! ### 1. Seeded bijections (`Π^S`) -/

section SeededBijections

variable {V₁ V₂ : Type*}

/-- A bijection `φ : V₁ ≃ V₂` agrees with the ground-truth bijection `φStar` on every vertex in the
seed finset `S`. -/
def IsSeededBijection (S : Finset V₁) (φStar φ : V₁ ≃ V₂) : Prop :=
  ∀ v ∈ S, φ v = φStar v

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».IsSeededBijection`. -/
theorem isSeededBijection_def (S : Finset V₁) (φStar φ : V₁ ≃ V₂) :
    IsSeededBijection S φStar φ = ∀ v ∈ S, φ v = φStar v := rfl

/-- Pointwise seed-agreement characterization of `Papers.«arxiv-2103.00624».IsSeededBijection`. -/
@[grind =]
theorem isSeededBijection_iff {S : Finset V₁} {φStar φ : V₁ ≃ V₂} :
    IsSeededBijection S φStar φ ↔ ∀ v ∈ S, φ v = φStar v := Iff.rfl

/-- Decidability of `IsSeededBijection S φStar` when equality on `V₂` is decidable. -/
instance instDecidablePredIsSeededBijection [DecidableEq V₂]
    (S : Finset V₁) (φStar : V₁ ≃ V₂) : DecidablePred (IsSeededBijection S φStar) :=
  fun φ ↦ inferInstanceAs (Decidable (∀ v ∈ S, φ v = φStar v))

/-- Every bijection `φStar` agrees with itself on any seed finset `S`. -/
@[simp]
theorem isSeededBijection_self (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    IsSeededBijection S φStar φStar := fun _ _ ↦ rfl

/-- Every bijection `φ : V₁ ≃ V₂` vacuously agrees with `φStar` on the empty seed finset. -/
@[simp]
theorem isSeededBijection_empty (φStar φ : V₁ ≃ V₂) :
    IsSeededBijection ∅ φStar φ := fun _ hv ↦ (Finset.notMem_empty _ hv).elim

/-- If `φ` agrees with `φStar` on `S`, any nonseed `v ∉ S` maps outside `φStar '' S`. -/
theorem IsSeededBijection.apply_ne_of_notMem {S : Finset V₁} {φStar φ : V₁ ≃ V₂}
    (hφ : IsSeededBijection S φStar φ) {v : V₁} (hv : v ∉ S) {s : V₁} (hs : s ∈ S) :
    φ v ≠ φStar s := by rw [← hφ s hs]; exact fun h ↦ hv (φ.injective h ▸ hs)

/-- If `φ` agrees with `φStar` on `S`, any `w : V₂` outside `φStar '' S` has preimage off `S`. -/
theorem IsSeededBijection.symm_apply_notMem {S : Finset V₁} {φStar φ : V₁ ≃ V₂}
    (hφ : IsSeededBijection S φStar φ) {w : V₂} (hw : ∀ s ∈ S, w ≠ φStar s) : φ.symm w ∉ S :=
  fun hs ↦ hw (φ.symm w) hs (by rw [← hφ _ hs, φ.apply_symm_apply])

/-- The finset `Π^S` of bijections `φ : V₁ ≃ V₂` agreeing with `φStar` on the seed finset `S`. -/
noncomputable def seededBijections [Fintype V₁] [Fintype V₂]
    (S : Finset V₁) (φStar : V₁ ≃ V₂) : Finset (V₁ ≃ V₂) :=
  let _ := Classical.decEq V₁
  let _ := Classical.decEq V₂
  Finset.univ.filter (IsSeededBijection S φStar)

/-- Definitional filter formula for `Papers.«arxiv-2103.00624».seededBijections` under
`[DecidableEq]`. -/
theorem seededBijections_def [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    seededBijections S φStar = Finset.univ.filter (IsSeededBijection S φStar) := by
  unfold seededBijections; ext φ; simp

/-- Membership in `seededBijections S φStar` is equivalent to `IsSeededBijection S φStar`. -/
@[simp, grind =]
theorem mem_seededBijections_iff [Fintype V₁] [Fintype V₂] {S : Finset V₁} {φStar φ : V₁ ≃ V₂} :
    φ ∈ seededBijections S φStar ↔ IsSeededBijection S φStar φ := by
  classical simp [seededBijections_def]

/-- With an empty seed set, `seededBijections ∅ φStar` is the finset of all bijections `V₁ ≃ V₂`. -/
@[simp]
theorem seededBijections_empty [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (φStar : V₁ ≃ V₂) : seededBijections (∅ : Finset V₁) φStar = Finset.univ := by ext φ; simp

/-- `seededBijections S φStar` is always nonempty since it contains `φStar`. -/
theorem seededBijections_nonempty [Fintype V₁] [Fintype V₂] (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    (seededBijections S φStar).Nonempty :=
  ⟨φStar, mem_seededBijections_iff.mpr (isSeededBijection_self S φStar)⟩

/-- Restricting a seeded bijection `φ ∈ seededBijections S φStar` to nonseeds yields an equivalence
between `seededBijections S φStar` and bijections between the nonseed subtypes
`{v : V₁ // v ∉ S}` and `{w : V₂ // ∀ s ∈ S, w ≠ φStar s}`. -/
noncomputable def seededBijectionsEquiv [Fintype V₁] [Fintype V₂]
    (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    seededBijections S φStar ≃ ({v : V₁ // v ∉ S} ≃ {w : V₂ // ∀ s ∈ S, w ≠ φStar s}) where
  toFun φ :=
    { toFun := fun v ↦
        ⟨φ.1 v.1, fun _s hs ↦ (mem_seededBijections_iff.mp φ.2).apply_ne_of_notMem v.2 hs⟩
      invFun := fun w ↦ ⟨φ.1.symm w.1, (mem_seededBijections_iff.mp φ.2).symm_apply_notMem w.2⟩
      left_inv := fun v ↦ Subtype.ext (φ.1.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.1.apply_symm_apply w.1) }
  invFun ψ := by
    classical
    refine ⟨{
      toFun := fun v ↦ if hv : v ∈ S then φStar v else (ψ ⟨v, hv⟩).1
      invFun := fun w ↦
        if hw : φStar.symm w ∈ S then φStar.symm w
        else (ψ.symm ⟨w, fun _s hs hEq ↦ hw (by simpa [hEq] using hs)⟩).1
      left_inv := fun v ↦ ?_
      right_inv := fun w ↦ ?_ }, ?_⟩
    · by_cases hv : v ∈ S
      · simp [hv]
      · have hw : φStar.symm (ψ ⟨v, hv⟩).1 ∉ S := fun hs ↦
          (ψ ⟨v, hv⟩).2 (φStar.symm (ψ ⟨v, hv⟩).1) hs (φStar.apply_symm_apply _).symm
        simp [hv, hw]
    · by_cases hw : φStar.symm w ∈ S
      · simp [hw]
      · simp [hw, (ψ.symm ⟨w, fun _s hs hEq ↦ hw (by simpa [hEq] using hs)⟩).2]
    · rw [mem_seededBijections_iff, isSeededBijection_iff]; intro v hv; simp [hv]
  left_inv φ := by
    classical
    ext v
    by_cases hv : v ∈ S
    · exact ((by simp [hv] : _ = φStar v).trans ((mem_seededBijections_iff.mp φ.2) v hv).symm)
    · simp [hv]
  right_inv ψ := by classical ext v; simp [v.2]

/-- Evaluating `seededBijectionsEquiv S φStar φ` at a nonseed `v` applies `φ`. -/
@[simp]
theorem coe_seededBijectionsEquiv_apply [Fintype V₁] [Fintype V₂]
    (S : Finset V₁) (φStar : V₁ ≃ V₂) (φ : seededBijections S φStar) (v : {v : V₁ // v ∉ S}) :
    ((seededBijectionsEquiv S φStar φ v : {w : V₂ // ∀ s ∈ S, w ≠ φStar s}) : V₂) = φ.1 v.1 := rfl

/-- Evaluating `(seededBijectionsEquiv S φStar).symm ψ` on a seed `v ∈ S` returns `φStar v`. -/
@[simp]
theorem coe_seededBijectionsEquiv_symm_apply_of_mem [Fintype V₁] [Fintype V₂]
    (S : Finset V₁) (φStar : V₁ ≃ V₂)
    (ψ : {v : V₁ // v ∉ S} ≃ {w : V₂ // ∀ s ∈ S, w ≠ φStar s}) {v : V₁} (hv : v ∈ S) :
    ((seededBijectionsEquiv S φStar).symm ψ : V₁ ≃ V₂) v = φStar v := by
  classical simp [seededBijectionsEquiv, hv]

/-- Evaluating `(seededBijectionsEquiv S φStar).symm ψ` on a nonseed `v ∉ S` applies `ψ`. -/
@[simp]
theorem coe_seededBijectionsEquiv_symm_apply_of_notMem [Fintype V₁] [Fintype V₂]
    (S : Finset V₁) (φStar : V₁ ≃ V₂)
    (ψ : {v : V₁ // v ∉ S} ≃ {w : V₂ // ∀ s ∈ S, w ≠ φStar s}) {v : V₁} (hv : v ∉ S) :
    ((seededBijectionsEquiv S φStar).symm ψ : V₁ ≃ V₂) v = (ψ ⟨v, hv⟩ : V₂) := by
  classical simp [seededBijectionsEquiv, hv]

/-- The number of seeded bijections in `Π^S` is `(|V₁| - |S|)!`. -/
@[simp]
theorem card_seededBijections [Fintype V₁] [Fintype V₂] (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    #(seededBijections S φStar) = (Fintype.card V₁ - #S).factorial := by
  classical
  let e₀ := seededBijectionsEquiv S φStar
    ⟨φStar, mem_seededBijections_iff.mpr (isSeededBijection_self S φStar)⟩
  rw [← Fintype.card_coe, Fintype.card_congr (seededBijectionsEquiv S φStar),
    Fintype.card_equiv e₀, Fintype.card_subtype_compl, Fintype.card_coe]

end SeededBijections

/-! ### 2. Match ratio -/

section MatchRatio

variable {V₁ V₂ : Type*} [Fintype V₁]

/-- The match ratio of `φ : V₁ ≃ V₂` relative to ground truth `φStar` and seed finset `S`: the
fraction of nonseeds `v ∉ S` correctly matched (`φ v = φStar v`). -/
noncomputable def matchRatio (S : Finset V₁) (φStar φ : V₁ ≃ V₂) : ℝ :=
  let _ := Classical.decPred fun v : V₁ ↦ v ∉ S ∧ φ v = φStar v
  (#(Finset.univ.filter fun v : V₁ ↦ v ∉ S ∧ φ v = φStar v) : ℝ) / (Fintype.card V₁ - #S : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».matchRatio` under `[DecidableEq]`
instances. -/
theorem matchRatio_def [DecidableEq V₁] [DecidableEq V₂] (S : Finset V₁) (φStar φ : V₁ ≃ V₂) :
    matchRatio S φStar φ =
      (#(Finset.univ.filter fun v : V₁ ↦ v ∉ S ∧ φ v = φStar v) : ℝ) /
        (Fintype.card V₁ - #S : ℝ) := by
  unfold matchRatio; dsimp only; congr 3; ext v; simp

/-- `matchRatio S φStar φ` is always nonnegative. -/
theorem matchRatio_nonneg (S : Finset V₁) (φStar φ : V₁ ≃ V₂) : 0 ≤ matchRatio S φStar φ := by
  classical
  rw [matchRatio_def]
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_univ S)))

/-- `matchRatio S φStar φ` is at most `1`. -/
theorem matchRatio_le_one (S : Finset V₁) (φStar φ : V₁ ≃ V₂) : matchRatio S φStar φ ≤ 1 := by
  classical
  rw [matchRatio_def]
  rcases eq_or_lt_of_le (Finset.card_le_univ S) with hEq | hlt
  · simp [hEq]
  · refine div_le_one_of_le₀ ?_ (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
    have hsub : (Finset.univ.filter fun v : V₁ ↦ v ∉ S ∧ φ v = φStar v) ⊆ Sᶜ := fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hv ⊢
      exact hv.1
    calc (#(Finset.univ.filter fun v : V₁ ↦ v ∉ S ∧ φ v = φStar v) : ℝ)
        ≤ (#(Sᶜ) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (Fintype.card V₁ - #S : ℝ) := by rw [Finset.card_compl, Nat.cast_sub hlt.le]

/-- When there is at least one nonseed (`#S < Fintype.card V₁`), `φStar` has match ratio `1`. -/
theorem matchRatio_self {S : Finset V₁} (hS : #S < Fintype.card V₁) (φStar : V₁ ≃ V₂) :
    matchRatio S φStar φStar = 1 := by
  classical
  rw [matchRatio_def]
  have hfilter : (Finset.univ.filter fun v : V₁ ↦ v ∉ S ∧ φStar v = φStar v) = Sᶜ := by
    ext v; simp
  have hpos : (0 : ℝ) < (Fintype.card V₁ - #S : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hS)
  rw [hfilter, Finset.card_compl, Nat.cast_sub hS.le, div_self hpos.ne']

/-- For a seeded bijection `φ ∈ Π^S` when `#S < Fintype.card V₁`, the match ratio equals `1` if and
only if `φ = φStar`. -/
theorem matchRatio_eq_one_iff {S : Finset V₁} {φStar φ : V₁ ≃ V₂}
    (hφ : IsSeededBijection S φStar φ) (hS : #S < Fintype.card V₁) :
    matchRatio S φStar φ = 1 ↔ φ = φStar := by
  refine ⟨fun h1 ↦ ?_, fun hEq ↦ hEq ▸ matchRatio_self hS φStar⟩
  classical
  rw [matchRatio_def] at h1
  have hpos : (0 : ℝ) < (Fintype.card V₁ - #S : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hS)
  have hnum := (div_eq_one_iff_eq hpos.ne').mp h1
  rw [← Nat.cast_sub hS.le, ← Finset.card_compl] at hnum
  have hsub : (Finset.univ.filter fun v : V₁ ↦ v ∉ S ∧ φ v = φStar v) ⊆ Sᶜ := fun v hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hv ⊢
    exact hv.1
  have hEqFinset := Finset.eq_of_subset_of_card_le hsub (Nat.cast_injective hnum).ge
  ext v
  by_cases hv : v ∈ S
  · exact hφ v hv
  · have hv' : v ∈ Finset.univ.filter fun u : V₁ ↦ u ∉ S ∧ φ u = φStar u := by
      rw [hEqFinset]; exact Finset.mem_compl.mpr hv
    exact (Finset.mem_filter.mp hv').2.2

end MatchRatio

/-! ### 3. Edge, full, and restricted disagreements (`𝒟'` and `𝒟`) -/

section Disagreements

variable {V₁ V₂ : Type*}

/-- Single-pair adjacency disagreement indicator in `{0, 1}` between `G₁` and `G₂` through `φ` at
an unordered pair `e : Sym2 V₁`. -/
noncomputable def edgeDisagreement
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) (e : Sym2 V₁) : ℕ :=
  @ite _
    (¬ e.IsDiag ∧ ((e ∈ G₁.edgeSet ∧ Sym2.map φ e ∉ G₂.edgeSet) ∨
      (e ∉ G₁.edgeSet ∧ Sym2.map φ e ∈ G₂.edgeSet)))
    (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».edgeDisagreement`. -/
theorem edgeDisagreement_def
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) (e : Sym2 V₁) :
    edgeDisagreement G₁ G₂ φ e =
      @ite _
        (¬ e.IsDiag ∧ ((e ∈ G₁.edgeSet ∧ Sym2.map φ e ∉ G₂.edgeSet) ∨
          (e ∉ G₁.edgeSet ∧ Sym2.map φ e ∈ G₂.edgeSet)))
        (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `edgeDisagreement` on `s(u, v)` under decidable adjacency. -/
@[simp]
theorem edgeDisagreement_mk (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : V₁ ≃ V₂) (u v : V₁) :
    edgeDisagreement G₁ G₂ φ s(u, v) =
      if (G₁.Adj u v ∧ ¬ G₂.Adj (φ u) (φ v)) ∨ (¬ G₁.Adj u v ∧ G₂.Adj (φ u) (φ v)) then 1
      else 0 := by
  rw [edgeDisagreement_def]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [Sym2.mk_isDiag_iff, huv, not_false_eq_true, true_and, Sym2.map_mk, mem_edgeSet]

/-- On a diagonal pair `s(u, u)`, `edgeDisagreement` vanishes. -/
@[simp]
theorem edgeDisagreement_mk_self
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) (u : V₁) :
    edgeDisagreement G₁ G₂ φ s(u, u) = 0 := by simp [edgeDisagreement_def]

/-- `edgeDisagreement` vanishes on any diagonal element of `Sym2 V₁`. -/
theorem edgeDisagreement_of_isDiag
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) {e : Sym2 V₁} (he : e.IsDiag) :
    edgeDisagreement G₁ G₂ φ e = 0 := by simp [edgeDisagreement_def, he]

/-- `edgeDisagreement` is bounded above by `1`. -/
theorem edgeDisagreement_le_one
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) (e : Sym2 V₁) :
    edgeDisagreement G₁ G₂ φ e ≤ 1 := by rw [edgeDisagreement_def]; split_ifs <;> omega

/-- `edgeDisagreement` equals `0` iff `G₁` and `G₂` agree on `e`. -/
theorem edgeDisagreement_eq_zero_iff
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : V₁ ≃ V₂} {e : Sym2 V₁} :
    edgeDisagreement G₁ G₂ φ e = 0 ↔ (e ∈ G₁.edgeSet ↔ Sym2.map φ e ∈ G₂.edgeSet) := by
  rw [edgeDisagreement_def]
  split_ifs with h
  · simp only [false_iff]; rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
  · simp only [true_iff]
    by_cases hd : e.IsDiag
    · have hd2 : (Sym2.map φ e).IsDiag := by
        induction e using Sym2.ind with | _ u v => rw [Sym2.mk_isDiag_iff] at hd; subst hd; simp
      exact ⟨fun h1 ↦ (G₁.not_isDiag_of_mem_edgeSet h1 hd).elim,
        fun h2 ↦ (G₂.not_isDiag_of_mem_edgeSet h2 hd2).elim⟩
    · push Not at h; have h' := h hd; tauto

/-- Symmetry of `edgeDisagreement` under `φ.symm` on `Sym2.map φ e`. -/
theorem edgeDisagreement_symm_map
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) (e : Sym2 V₁) :
    edgeDisagreement G₂ G₁ φ.symm (Sym2.map φ e) = edgeDisagreement G₁ G₂ φ e := by
  have hdiag : (Sym2.map φ e).IsDiag ↔ e.IsDiag := by
    induction e using Sym2.ind with | _ u v => simp
  have hmap : Sym2.map φ.symm (Sym2.map φ e) = e := by
    induction e using Sym2.ind with | _ u v => simp
  rw [edgeDisagreement_def, edgeDisagreement_def]
  split_ifs with h1 h2
  · rfl
  · exfalso; apply h2; rw [hdiag, hmap] at h1; tauto
  · exfalso; apply h1; rw [hdiag, hmap]; tauto
  · rfl

/-- Quadratic `{0, 1}` algebraic formula for `edgeDisagreement` over `ℤ`:
`edgeDisagreement = a + b - 2 * a * b` where `a, b ∈ {0, 1}` are the edge-membership indicators. -/
theorem cast_edgeDisagreement_int (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidablePred (· ∈ G₁.edgeSet)] [DecidablePred (· ∈ G₂.edgeSet)]
    (φ : V₁ ≃ V₂) (e : Sym2 V₁) :
    (edgeDisagreement G₁ G₂ φ e : ℤ) =
      (if e ∈ G₁.edgeSet then 1 else 0) + (if Sym2.map φ e ∈ G₂.edgeSet then 1 else 0) -
        2 * (if e ∈ G₁.edgeSet then 1 else 0) * (if Sym2.map φ e ∈ G₂.edgeSet then 1 else 0) := by
  rw [edgeDisagreement_def]
  by_cases hd : e.IsDiag
  · have h1 : e ∉ G₁.edgeSet := fun hm ↦ G₁.not_isDiag_of_mem_edgeSet hm hd
    have hd2 : (Sym2.map φ e).IsDiag := by
      induction e using Sym2.ind with | _ u v => rw [Sym2.mk_isDiag_iff] at hd; subst hd; simp
    have h2 : Sym2.map φ e ∉ G₂.edgeSet := fun hm ↦ G₂.not_isDiag_of_mem_edgeSet hm hd2
    simp [hd, h1, h2]
  · by_cases h1 : e ∈ G₁.edgeSet <;> by_cases h2 : Sym2.map φ e ∈ G₂.edgeSet <;> simp [hd, h1, h2]

/-- Quadratic `{0, 1}` algebraic formula for `edgeDisagreement` over `ℝ`:
`edgeDisagreement = a + b - 2 * a * b` where `a, b ∈ {0, 1}` are the edge-membership indicators. -/
theorem cast_edgeDisagreement_real (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidablePred (· ∈ G₁.edgeSet)] [DecidablePred (· ∈ G₂.edgeSet)]
    (φ : V₁ ≃ V₂) (e : Sym2 V₁) :
    (edgeDisagreement G₁ G₂ φ e : ℝ) =
      (if e ∈ G₁.edgeSet then 1 else 0) + (if Sym2.map φ e ∈ G₂.edgeSet then 1 else 0) -
        2 * (if e ∈ G₁.edgeSet then 1 else 0) * (if Sym2.map φ e ∈ G₂.edgeSet then 1 else 0) := by
  have h := congrArg (Int.cast (R := ℝ)) (cast_edgeDisagreement_int G₁ G₂ φ e)
  push_cast at h; exact h

/-- The full number of edge disagreements `𝒟'(φ)` between `G₁` and `G₂` through `φ : V₁ ≃ V₂`,
summed over all unordered pairs of distinct vertices of `V₁`. -/
noncomputable def fullDisagreements [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) : ℕ :=
  @Finset.sum _ _ _ (@nonDiagSym2Finset V₁ _ (Classical.decEq V₁))
    (fun e ↦ edgeDisagreement G₁ G₂ φ e)

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».fullDisagreements`. -/
theorem fullDisagreements_def [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    fullDisagreements G₁ G₂ φ =
      @Finset.sum _ _ _ (@nonDiagSym2Finset V₁ _ (Classical.decEq V₁))
        (fun e ↦ edgeDisagreement G₁ G₂ φ e) := rfl

/-- Sum-over-`nonDiagSym2Finset` expression for `fullDisagreements` under `[DecidableEq V₁]`. -/
theorem fullDisagreements_eq_sum_nonDiagSym2Finset [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    fullDisagreements G₁ G₂ φ = ∑ e ∈ nonDiagSym2Finset V₁, edgeDisagreement G₁ G₂ φ e := by
  rw [fullDisagreements_def]
  exact Finset.sum_congr (by ext e; simp [nonDiagSym2Finset_def]) fun _ _ ↦ rfl

/-- Two-indicator sum form of `fullDisagreements` over `nonDiagSym2Finset V₁`. -/
theorem fullDisagreements_eq_sum_indicators [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidablePred (· ∈ G₁.edgeSet)] [DecidablePred (· ∈ G₂.edgeSet)] (φ : V₁ ≃ V₂) :
    fullDisagreements G₁ G₂ φ =
      ∑ e ∈ nonDiagSym2Finset V₁,
        ((if e ∈ G₁.edgeSet ∧ Sym2.map φ e ∉ G₂.edgeSet then 1 else 0) +
          (if e ∉ G₁.edgeSet ∧ Sym2.map φ e ∈ G₂.edgeSet then 1 else 0)) := by
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hnd := mem_nonDiagSym2Finset_iff.mp he
  rw [edgeDisagreement_def]
  by_cases h1 : e ∈ G₁.edgeSet <;> by_cases h2 : Sym2.map φ e ∈ G₂.edgeSet <;> simp [hnd, h1, h2]

/-- Real-cast sum-over-`nonDiagSym2Finset` bridge for `fullDisagreements`. -/
theorem cast_fullDisagreements_real_eq_sum [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    (fullDisagreements G₁ G₂ φ : ℝ) =
      ∑ e ∈ nonDiagSym2Finset V₁, (edgeDisagreement G₁ G₂ φ e : ℝ) := by
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset, Nat.cast_sum]

/-- Integer-cast sum-over-`nonDiagSym2Finset` bridge for `fullDisagreements`. -/
theorem cast_fullDisagreements_int_eq_sum [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    (fullDisagreements G₁ G₂ φ : ℤ) =
      ∑ e ∈ nonDiagSym2Finset V₁, (edgeDisagreement G₁ G₂ φ e : ℤ) := by
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset, Nat.cast_sum]

/-- Symmetry of `fullDisagreements` when inverting the bijection `φ : V₁ ≃ V₂`. -/
theorem fullDisagreements_symm [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    fullDisagreements G₂ G₁ φ.symm = fullDisagreements G₁ G₂ φ := by
  classical
  let eSym2 : Sym2 V₂ ≃ Sym2 V₁ :=
    { toFun := Sym2.map φ.symm
      invFun := Sym2.map φ
      left_inv := fun e ↦ by induction e using Sym2.ind with | _ a b => simp
      right_inv := fun e ↦ by induction e using Sym2.ind with | _ a b => simp }
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset, fullDisagreements_eq_sum_nonDiagSym2Finset]
  refine Finset.sum_equiv eSym2 (fun e₂ ↦ ?_) (fun e₂ _ ↦ ?_)
  · simp only [mem_nonDiagSym2Finset_iff, eSym2]
    induction e₂ using Sym2.ind with | _ w₁ w₂ => simp
  · have hEq : Sym2.map φ (eSym2 e₂) = e₂ := eSym2.left_inv e₂
    simpa [hEq] using edgeDisagreement_symm_map G₁ G₂ φ (eSym2 e₂)

/-- `fullDisagreements G₁ G₂ φ` is bounded above by `C(|V₁|, 2)`. -/
theorem fullDisagreements_le_choose_two [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    fullDisagreements G₁ G₂ φ ≤ (Fintype.card V₁).choose 2 := by
  classical
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset, ← card_nonDiagSym2Finset V₁]
  simpa using Finset.sum_le_card_nsmul (nonDiagSym2Finset V₁)
    (fun e ↦ edgeDisagreement G₁ G₂ φ e) 1 (fun e _ ↦ edgeDisagreement_le_one G₁ G₂ φ e)

/-- `fullDisagreements G₁ G₂ φ = 0` if and only if `φ` preserves and reflects adjacency. -/
theorem fullDisagreements_eq_zero_iff [Fintype V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : V₁ ≃ V₂} :
    fullDisagreements G₁ G₂ φ = 0 ↔ ∀ u v, G₁.Adj u v ↔ G₂.Adj (φ u) (φ v) := by
  classical
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset, Finset.sum_eq_zero_iff]
  refine ⟨fun h u v ↦ ?_, fun hadj e _ ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; simp
    · simpa using edgeDisagreement_eq_zero_iff.mp
        (h s(u, v) (mem_nonDiagSym2Finset_iff.mpr (by simpa using huv)))
  · induction e using Sym2.ind with | _ u v =>
    exact edgeDisagreement_eq_zero_iff.mpr (by simpa using hadj u v)

/-- Any graph isomorphism `e : G₁ ≃g G₂` has zero full disagreements. -/
@[simp]
theorem fullDisagreements_iso [Fintype V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    fullDisagreements G₁ G₂ e.toEquiv = 0 :=
  fullDisagreements_eq_zero_iff.mpr fun _ _ ↦ e.map_adj_iff.symm

private lemma map_subtype_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] :
    (nonDiagSym2Finset {v : V | P v}).map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ =
      (nonDiagSym2Finset V).filter (fun e ↦ ∀ v ∈ e, P v) := by
  ext e
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
    mem_nonDiagSym2Finset_iff]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ u v =>
    refine ⟨fun h ↦ he₀ (Sym2.mk_isDiag_iff.mpr (Subtype.ext (Sym2.mk_isDiag_iff.mp h))), ?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp (by simpa using hx) with rfl | rfl
    · exact u.2
    · exact v.2
  · rintro ⟨hnd, hP⟩
    induction e using Sym2.ind with | _ u v =>
    refine ⟨s(⟨u, hP u (Sym2.mem_mk_left u v)⟩, ⟨v, hP v (Sym2.mem_mk_right u v)⟩), ?_, by simp⟩
    exact fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h)))

/-- The restricted number of edge disagreements `𝒟(φ)` between `G₁` and `G₂` through `φ`, summed
over unordered pairs of distinct nonseed vertices (`v ∉ S`). -/
noncomputable def restrictedDisagreements [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) : ℕ :=
  @Finset.sum _ _ _
    (@Finset.filter _ (fun e : Sym2 V₁ ↦ ∀ v ∈ e, v ∉ S)
      (Classical.decPred _) (@nonDiagSym2Finset V₁ _ (Classical.decEq V₁)))
    (fun e ↦ edgeDisagreement G₁ G₂ φ e)

/-- Definitional filtered-sum unfolding of
`Papers.«arxiv-2103.00624».restrictedDisagreements`. -/
theorem restrictedDisagreements_def [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    restrictedDisagreements G₁ G₂ S φ =
      ∑ e ∈ (nonDiagSym2Finset V₁).filter (fun e ↦ ∀ v ∈ e, v ∉ S),
        edgeDisagreement G₁ G₂ φ e := by
  unfold restrictedDisagreements
  exact Finset.sum_congr (by ext e; simp [nonDiagSym2Finset_def]) fun _ _ ↦ rfl

/-- Sum-over-`nonDiagSym2Finset` expression for `restrictedDisagreements`. -/
theorem restrictedDisagreements_eq_sum_nonDiagSym2Finset [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    restrictedDisagreements G₁ G₂ S φ =
      ∑ e ∈ nonDiagSym2Finset V₁, if ∀ v ∈ e, v ∉ S then edgeDisagreement G₁ G₂ φ e else 0 := by
  rw [restrictedDisagreements_def, Finset.sum_filter]

/-- Real-cast sum-over-`nonDiagSym2Finset` bridge for `restrictedDisagreements`. -/
theorem cast_restrictedDisagreements_real_eq_sum [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    (restrictedDisagreements G₁ G₂ S φ : ℝ) =
      ∑ e ∈ nonDiagSym2Finset V₁,
        if ∀ v ∈ e, v ∉ S then (edgeDisagreement G₁ G₂ φ e : ℝ) else 0 := by
  rw [restrictedDisagreements_eq_sum_nonDiagSym2Finset, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp

/-- Integer-cast sum-over-`nonDiagSym2Finset` bridge for `restrictedDisagreements`. -/
theorem cast_restrictedDisagreements_int_eq_sum [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    (restrictedDisagreements G₁ G₂ S φ : ℤ) =
      ∑ e ∈ nonDiagSym2Finset V₁,
        if ∀ v ∈ e, v ∉ S then (edgeDisagreement G₁ G₂ φ e : ℤ) else 0 := by
  rw [restrictedDisagreements_eq_sum_nonDiagSym2Finset, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp

/-- With an empty seed set, `restrictedDisagreements` coincides with `fullDisagreements`. -/
@[simp]
theorem restrictedDisagreements_empty [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    restrictedDisagreements G₁ G₂ ∅ φ = fullDisagreements G₁ G₂ φ := by
  classical
  rw [restrictedDisagreements_def, fullDisagreements_eq_sum_nonDiagSym2Finset]
  exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

/-- Canonical restriction of any bijection `φ : V₁ ≃ V₂` to nonseed subtypes
`{v : V₁ | v ∉ S} ≃ {w : V₂ | ∀ s ∈ S, w ≠ φ s}`. -/
def nonseedEquiv (S : Finset V₁) (φ : V₁ ≃ V₂) :
    {v : V₁ | v ∉ S} ≃ {w : V₂ | ∀ s ∈ S, w ≠ φ s} where
  toFun v := ⟨φ v.1, fun _s hs hEq ↦ v.2 (φ.injective hEq ▸ hs)⟩
  invFun w := ⟨φ.symm w.1, fun hs ↦ w.2 (φ.symm w.1) hs (φ.apply_symm_apply w.1).symm⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)

/-- Evaluating `nonseedEquiv S φ` at `v` applies `φ`. -/
@[simp]
theorem coe_nonseedEquiv_apply (S : Finset V₁) (φ : V₁ ≃ V₂) (v : {v : V₁ | v ∉ S}) :
    ((nonseedEquiv S φ v : {w : V₂ | ∀ s ∈ S, w ≠ φ s}) : V₂) = φ v.1 := rfl

/-- Evaluating `(nonseedEquiv S φ).symm` at `w` applies `φ.symm`. -/
@[simp]
theorem coe_nonseedEquiv_symm_apply (S : Finset V₁) (φ : V₁ ≃ V₂)
    (w : {w : V₂ | ∀ s ∈ S, w ≠ φ s}) :
    (((nonseedEquiv S φ).symm w : {v : V₁ | v ∉ S}) : V₁) = φ.symm w.1 := rfl

/-- `restrictedDisagreements G₁ G₂ S φ` equals `fullDisagreements` of the induced nonseed subgraphs
`G₁.induce {v | v ∉ S}` and `G₂.induce {w | ∀ s ∈ S, w ≠ φ s}` along `nonseedEquiv S φ`. -/
theorem restrictedDisagreements_eq_fullDisagreements_induce [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    restrictedDisagreements G₁ G₂ S φ =
      fullDisagreements (G₁.induce {v : V₁ | v ∉ S})
        (G₂.induce {w : V₂ | ∀ s ∈ S, w ≠ φ s}) (nonseedEquiv S φ) := by
  classical
  rw [restrictedDisagreements_def, ← map_subtype_nonDiagSym2Finset (· ∉ S),
    Finset.sum_map, fullDisagreements_eq_sum_nonDiagSym2Finset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, edgeDisagreement_mk, induce_adj,
    coe_nonseedEquiv_apply]

/-- For a seeded bijection `φ ∈ seededBijections S φStar`, `restrictedDisagreements G₁ G₂ S φ.1`
equals `fullDisagreements` of the fixed induced nonseed subgraphs `G₁.induce {v | v ∉ S}` and
`G₂.induce {w | ∀ s ∈ S, w ≠ φStar s}` along `seededBijectionsEquiv S φStar φ`. -/
theorem restrictedDisagreements_eq_fullDisagreements_induce_seeded
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S : Finset V₁) (φStar : V₁ ≃ V₂) (φ : seededBijections S φStar) :
    restrictedDisagreements G₁ G₂ S φ.1 =
      fullDisagreements (G₁.induce {v : V₁ | v ∉ S})
        (G₂.induce {w : V₂ | ∀ s ∈ S, w ≠ φStar s}) (seededBijectionsEquiv S φStar φ) := by
  classical
  rw [restrictedDisagreements_def, ← map_subtype_nonDiagSym2Finset (· ∉ S),
    Finset.sum_map, fullDisagreements_eq_sum_nonDiagSym2Finset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, edgeDisagreement_mk, induce_adj]; rfl

/-- Seed–seed edge disagreements between `G₁` and `G₂` through `φ`, summed over unordered pairs of
distinct vertices both belonging to `S`. -/
noncomputable def seedSeedDisagreements [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) : ℕ :=
  @Finset.sum _ _ _
    (@Finset.filter _ (fun e : Sym2 V₁ ↦ ∀ v ∈ e, v ∈ S)
      (Classical.decPred _) (@nonDiagSym2Finset V₁ _ (Classical.decEq V₁)))
    (fun e ↦ edgeDisagreement G₁ G₂ φ e)

/-- Definitional filtered-sum unfolding of `Papers.«arxiv-2103.00624».seedSeedDisagreements`. -/
theorem seedSeedDisagreements_def [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    seedSeedDisagreements G₁ G₂ S φ =
      ∑ e ∈ (nonDiagSym2Finset V₁).filter (fun e ↦ ∀ v ∈ e, v ∈ S),
        edgeDisagreement G₁ G₂ φ e := by
  unfold seedSeedDisagreements
  exact Finset.sum_congr (by ext e; simp [nonDiagSym2Finset_def]) fun _ _ ↦ rfl

/-- Sum-over-`nonDiagSym2Finset` expression for `seedSeedDisagreements`. -/
theorem seedSeedDisagreements_eq_sum_nonDiagSym2Finset [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    seedSeedDisagreements G₁ G₂ S φ =
      ∑ e ∈ nonDiagSym2Finset V₁, if ∀ v ∈ e, v ∈ S then edgeDisagreement G₁ G₂ φ e else 0 := by
  rw [seedSeedDisagreements_def, Finset.sum_filter]

/-- `seedSeedDisagreements` vanishes when the seed finset is empty. -/
@[simp]
theorem seedSeedDisagreements_empty [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    seedSeedDisagreements G₁ G₂ ∅ φ = 0 := by
  classical
  rw [seedSeedDisagreements_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  exact absurd ((Finset.mem_filter.mp he).2 u (Sym2.mem_mk_left u v)) (Finset.notMem_empty u)

/-- Seed–nonseed (cross) edge disagreements between `G₁` and `G₂` through `φ`, summed over
unordered pairs with one endpoint in `S` and one endpoint outside `S`. -/
noncomputable def seedNonseedDisagreements [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) : ℕ :=
  @Finset.sum _ _ _
    (@Finset.filter _ (fun e : Sym2 V₁ ↦ (∃ v ∈ e, v ∈ S) ∧ (∃ v ∈ e, v ∉ S))
      (Classical.decPred _) (@nonDiagSym2Finset V₁ _ (Classical.decEq V₁)))
    (fun e ↦ edgeDisagreement G₁ G₂ φ e)

/-- Definitional filtered-sum unfolding of
`Papers.«arxiv-2103.00624».seedNonseedDisagreements`. -/
theorem seedNonseedDisagreements_def [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    seedNonseedDisagreements G₁ G₂ S φ =
      ∑ e ∈ (nonDiagSym2Finset V₁).filter (fun e ↦ (∃ v ∈ e, v ∈ S) ∧ (∃ v ∈ e, v ∉ S)),
        edgeDisagreement G₁ G₂ φ e := by
  unfold seedNonseedDisagreements
  exact Finset.sum_congr (by ext e; simp [nonDiagSym2Finset_def]) fun _ _ ↦ rfl

/-- Sum-over-`nonDiagSym2Finset` expression for `seedNonseedDisagreements`. -/
theorem seedNonseedDisagreements_eq_sum_nonDiagSym2Finset [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    seedNonseedDisagreements G₁ G₂ S φ =
      ∑ e ∈ nonDiagSym2Finset V₁,
        if (∃ v ∈ e, v ∈ S) ∧ (∃ v ∈ e, v ∉ S) then edgeDisagreement G₁ G₂ φ e else 0 := by
  rw [seedNonseedDisagreements_def, Finset.sum_filter]

/-- `seedNonseedDisagreements` vanishes when the seed finset is empty. -/
@[simp]
theorem seedNonseedDisagreements_empty [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    seedNonseedDisagreements G₁ G₂ ∅ φ = 0 := by
  classical rw [seedNonseedDisagreements_eq_sum_nonDiagSym2Finset]; simp

/-- Three-way partition of `fullDisagreements` into seed–seed, seed–nonseed, and nonseed–nonseed
(`restrictedDisagreements`) pairs. -/
theorem fullDisagreements_eq_add_seed_nonseed [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φ : V₁ ≃ V₂) :
    fullDisagreements G₁ G₂ φ =
      seedSeedDisagreements G₁ G₂ S φ + seedNonseedDisagreements G₁ G₂ S φ +
        restrictedDisagreements G₁ G₂ S φ := by
  classical
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset, seedSeedDisagreements_eq_sum_nonDiagSym2Finset,
    seedNonseedDisagreements_eq_sum_nonDiagSym2Finset,
    restrictedDisagreements_eq_sum_nonDiagSym2Finset,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- The seed–seed disagreement count is constant across all seeded bijections `φ ∈ Π^S`. -/
theorem seedSeedDisagreements_eq_of_isSeededBijection [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {S : Finset V₁} {φStar φ : V₁ ≃ V₂}
    (hφ : IsSeededBijection S φStar φ) :
    seedSeedDisagreements G₁ G₂ S φ = seedSeedDisagreements G₁ G₂ S φStar := by
  classical
  rw [seedSeedDisagreements_def, seedSeedDisagreements_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hmem := (Finset.mem_filter.mp he).2
  induction e using Sym2.ind with | _ u v =>
  simp [edgeDisagreement_mk, hφ u (hmem u (Sym2.mem_mk_left u v)),
    hφ v (hmem v (Sym2.mem_mk_right u v))]

/-- For any seeded bijection `φ ∈ Π^S`, `fullDisagreements G₁ G₂ φ` decomposes as the constant
`seedSeedDisagreements G₁ G₂ S φStar` plus `seedNonseedDisagreements` plus
`restrictedDisagreements`. -/
theorem fullDisagreements_eq_seedSeed_add_of_isSeededBijection [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {S : Finset V₁} {φStar φ : V₁ ≃ V₂}
    (hφ : IsSeededBijection S φStar φ) :
    fullDisagreements G₁ G₂ φ =
      seedSeedDisagreements G₁ G₂ S φStar + seedNonseedDisagreements G₁ G₂ S φ +
        restrictedDisagreements G₁ G₂ S φ := by
  rw [fullDisagreements_eq_add_seed_nonseed G₁ G₂ S φ,
    seedSeedDisagreements_eq_of_isSeededBijection G₁ G₂ hφ]

end Disagreements

/-! ### 4. Seeded graph matching optimization (`φ̂ ∈ argmin_{φ ∈ Π^S} 𝒟'(φ)`) -/

section Optimization

variable {V₁ V₂ : Type*} [Fintype V₁]

/-- `φHat` solves the seeded graph matching optimization problem: it agrees with `φStar` on `S`
and minimizes `fullDisagreements G₁ G₂` over all seeded bijections `φ ∈ Π^S`. -/
def IsOptimalSeededMatch (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁)
    (φStar φHat : V₁ ≃ V₂) : Prop :=
  IsSeededBijection S φStar φHat ∧
    ∀ φ, IsSeededBijection S φStar φ → fullDisagreements G₁ G₂ φHat ≤ fullDisagreements G₁ G₂ φ

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».IsOptimalSeededMatch`. -/
theorem isOptimalSeededMatch_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁)
    (φStar φHat : V₁ ≃ V₂) :
    IsOptimalSeededMatch G₁ G₂ S φStar φHat =
      (IsSeededBijection S φStar φHat ∧
        ∀ φ, IsSeededBijection S φStar φ →
          fullDisagreements G₁ G₂ φHat ≤ fullDisagreements G₁ G₂ φ) := rfl

/-- Characterization of `Papers.«arxiv-2103.00624».IsOptimalSeededMatch`. -/
@[grind =]
theorem isOptimalSeededMatch_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S : Finset V₁}
    {φStar φHat : V₁ ≃ V₂} :
    IsOptimalSeededMatch G₁ G₂ S φStar φHat ↔
      IsSeededBijection S φStar φHat ∧
        ∀ φ, IsSeededBijection S φStar φ →
          fullDisagreements G₁ G₂ φHat ≤ fullDisagreements G₁ G₂ φ := Iff.rfl

/-- An optimal seeded graph matching always exists because `Π^S` is nonempty and
`fullDisagreements` takes values in `ℕ`. -/
theorem exists_isOptimalSeededMatch
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    ∃ φHat : V₁ ≃ V₂, IsOptimalSeededMatch G₁ G₂ S φStar φHat := by
  classical
  let _ : Fintype V₂ := Fintype.ofEquiv V₁ φStar
  obtain ⟨φHat, hmem, hmin⟩ :=
    (seededBijections S φStar).exists_min_image (fullDisagreements G₁ G₂)
      (seededBijections_nonempty S φStar)
  exact ⟨φHat, mem_seededBijections_iff.mp hmem,
    fun φ hφ ↦ hmin φ (mem_seededBijections_iff.mpr hφ)⟩

/-- Canonical choice of an optimal seeded graph matching `φ̂ ∈ argmin_{φ ∈ Π^S} 𝒟'(φ)`. -/
noncomputable def optimalSeededMatch
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂) : V₁ ≃ V₂ :=
  (exists_isOptimalSeededMatch G₁ G₂ S φStar).choose

/-- `optimalSeededMatch G₁ G₂ S φStar` is an optimal seeded matching. -/
theorem isOptimalSeededMatch_optimalSeededMatch
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    IsOptimalSeededMatch G₁ G₂ S φStar (optimalSeededMatch G₁ G₂ S φStar) :=
  (exists_isOptimalSeededMatch G₁ G₂ S φStar).choose_spec

/-- `optimalSeededMatch G₁ G₂ S φStar` agrees with `φStar` on the seed finset `S`. -/
@[simp]
theorem isSeededBijection_optimalSeededMatch
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    IsSeededBijection S φStar (optimalSeededMatch G₁ G₂ S φStar) :=
  (isOptimalSeededMatch_optimalSeededMatch G₁ G₂ S φStar).1

/-- `optimalSeededMatch G₁ G₂ S φStar` has no more full disagreements than any seeded bijection. -/
theorem fullDisagreements_optimalSeededMatch_le
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {S : Finset V₁} {φStar φ : V₁ ≃ V₂}
    (hφ : IsSeededBijection S φStar φ) :
    fullDisagreements G₁ G₂ (optimalSeededMatch G₁ G₂ S φStar) ≤ fullDisagreements G₁ G₂ φ :=
  (isOptimalSeededMatch_optimalSeededMatch G₁ G₂ S φStar).2 φ hφ

/-- Every optimal seeded match equals the ground truth `φStar` if and only if `φStar` has strictly
fewer full disagreements than every other seeded bijection `φ ∈ Π^S \ {φStar}`. -/
theorem forall_isOptimalSeededMatch_eq_iff
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    (∀ φHat, IsOptimalSeededMatch G₁ G₂ S φStar φHat → φHat = φStar) ↔
      ∀ φ, IsSeededBijection S φStar φ → φ ≠ φStar →
        fullDisagreements G₁ G₂ φStar < fullDisagreements G₁ G₂ φ := by
  constructor
  · intro huniq φ hφ hne
    have hStarOpt : IsOptimalSeededMatch G₁ G₂ S φStar φStar := by
      have hOpt := isOptimalSeededMatch_optimalSeededMatch G₁ G₂ S φStar
      rwa [huniq _ hOpt] at hOpt
    exact lt_of_le_of_ne (hStarOpt.2 φ hφ) fun hEq ↦ hne <| huniq φ
      ⟨hφ, fun ψ hψ ↦ hEq.symm.trans_le (hStarOpt.2 ψ hψ)⟩
  · intro hstrict φHat hOpt
    by_contra hne
    have := hstrict φHat hOpt.1 hne
    have := hOpt.2 φStar (isSeededBijection_self S φStar)
    omega

/-- If `φStar` strictly minimizes `fullDisagreements` over `Π^S`, then `optimalSeededMatch`
recovers `φStar` exactly. -/
theorem optimalSeededMatch_eq_of_strict_min
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S : Finset V₁} {φStar : V₁ ≃ V₂}
    (hstrict : ∀ φ, IsSeededBijection S φStar φ → φ ≠ φStar →
      fullDisagreements G₁ G₂ φStar < fullDisagreements G₁ G₂ φ) :
    optimalSeededMatch G₁ G₂ S φStar = φStar :=
  (forall_isOptimalSeededMatch_eq_iff G₁ G₂ S φStar).mpr hstrict _
    (isOptimalSeededMatch_optimalSeededMatch G₁ G₂ S φStar)

end Optimization

/-! ### 5. Graph densities and alignment strength (`𝔡'`, `𝔡`, `𝔰𝔱𝔯'`, `𝔰𝔱𝔯`) -/

section AlignmentStrength

private lemma edgeSet_eq_coe_filter_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] :
    G.edgeSet =
      (((nonDiagSym2Finset V).filter (· ∈ G.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  ext e
  simp only [Finset.mem_coe, Finset.mem_filter, mem_nonDiagSym2Finset_iff]
  exact ⟨fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩, fun h ↦ h.2⟩

private lemma ncard_edgeSet_eq_card_filter_nonDiagSym2Finset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] :
    G.edgeSet.ncard = #((nonDiagSym2Finset V).filter (· ∈ G.edgeSet)) := by
  conv_lhs => rw [edgeSet_eq_coe_filter_nonDiagSym2Finset G]
  exact Set.ncard_coe_finset _

private lemma ncard_edgeSet_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] (P : V → Prop) [DecidablePred P] :
    (G.induce {v : V | P v}).edgeSet.ncard =
      #((nonDiagSym2Finset V).filter (fun e ↦ (∀ v ∈ e, P v) ∧ e ∈ G.edgeSet)) := by
  classical
  rw [ncard_edgeSet_eq_card_filter_nonDiagSym2Finset]
  let emb : Sym2 {v : V | P v} ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  rw [← Finset.card_map emb]
  congr 1
  have h1 : ((nonDiagSym2Finset {v : V | P v}).filter
      (· ∈ (G.induce {v : V | P v}).edgeSet)).map emb =
      ((nonDiagSym2Finset {v : V | P v}).map emb).filter (· ∈ G.edgeSet) := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, emb, Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, ⟨hnd, he₀⟩, rfl⟩
      exact ⟨⟨e₀, hnd, rfl⟩, by induction e₀ using Sym2.ind with | _ u v => exact he₀⟩
    · rintro ⟨⟨e₀, hnd, rfl⟩, he⟩
      exact ⟨e₀, ⟨hnd, by induction e₀ using Sym2.ind with | _ u v => exact he⟩, rfl⟩
  rw [h1, map_subtype_nonDiagSym2Finset P, Finset.filter_filter]

private lemma ncard_edgeSet_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical
  rw [ncard_edgeSet_eq_card_filter_nonDiagSym2Finset, ← card_nonDiagSym2Finset V]
  exact Finset.card_filter_le _ _

/-- The full edge density `𝔡' G = |E(G)| / C(|V|, 2)` of a simple graph on a finite vertex type. -/
noncomputable def fullDensity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».fullDensity`. -/
theorem fullDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    fullDensity G = (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ) := rfl

/-- `fullDensity G` always lies in `[0, 1]`. -/
theorem fullDensity_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    fullDensity G ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fullDensity_def, Set.mem_Icc]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos ((Fintype.card V).choose 2) with h0 | _hpos
  · simp [h0]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (ncard_edgeSet_le_choose_two G)) (Nat.cast_nonneg _)

/-- The edgeless graph `⊥` has full density `0`. -/
@[simp]
theorem fullDensity_bot (V : Type*) [Fintype V] : fullDensity (⊥ : SimpleGraph V) = 0 := by
  simp [fullDensity_def]

/-- On a vertex type of size at least `2`, the complete graph `⊤` has full density `1`. -/
theorem fullDensity_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    fullDensity (⊤ : SimpleGraph V) = 1 := by
  classical
  rw [fullDensity_def, ncard_edgeSet_eq_card_filter_nonDiagSym2Finset]
  have hfilter : (nonDiagSym2Finset V).filter (· ∈ (⊤ : SimpleGraph V).edgeSet) =
      nonDiagSym2Finset V := by ext e; simp [mem_nonDiagSym2Finset_iff]
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hV)
  rw [hfilter, card_nonDiagSym2Finset, div_self hpos.ne']

/-- Sum-over-`nonDiagSym2Finset` expression for `fullDensity G`. -/
theorem fullDensity_eq_sum_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] :
    fullDensity G =
      ∑ e ∈ nonDiagSym2Finset V,
        (if e ∈ G.edgeSet then (1 : ℝ) else 0) / ((Fintype.card V).choose 2 : ℝ) := by
  rw [fullDensity_def, ncard_edgeSet_eq_card_filter_nonDiagSym2Finset, ← Finset.sum_div,
    Finset.card_filter, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp

private lemma choose_two_mul_fullDensity {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((Fintype.card V).choose 2 : ℝ) * fullDensity G = (G.edgeSet.ncard : ℝ) := by
  rw [fullDensity_def]
  rcases Nat.eq_zero_or_pos ((Fintype.card V).choose 2) with h0 | hpos
  · have := ncard_edgeSet_le_choose_two G
    have he0 : G.edgeSet.ncard = 0 := by omega
    simp [h0, he0]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')

/-- The restricted edge density `𝔡 G` of `G` on the nonseed vertex set `{v | v ∉ S}`: the number
of edges of `G.induce {v | v ∉ S}` divided by `C(|V| - |S|, 2)`. -/
noncomputable def restrictedDensity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ((G.induce {v : V | v ∉ S}).edgeSet.ncard : ℝ) / ((Fintype.card V - #S).choose 2 : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».restrictedDensity`. -/
theorem restrictedDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    restrictedDensity G S =
      ((G.induce {v : V | v ∉ S}).edgeSet.ncard : ℝ) / ((Fintype.card V - #S).choose 2 : ℝ) := rfl

private lemma card_nonseed_set {V : Type*} [Fintype V] (S : Finset V)
    [Fintype {v : V | v ∉ S}] : Fintype.card {v : V | v ∉ S} = Fintype.card V - #S := by
  classical
  have h1 : Fintype.card {v : V // v ∉ S} = Fintype.card V - #S := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.refl {v : V // v ∉ S})).trans h1

/-- Bridge identifying `restrictedDensity G S` with `fullDensity` of the induced subgraph. -/
theorem restrictedDensity_eq_fullDensity_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    restrictedDensity G S = fullDensity (G.induce {v : V | v ∉ S}) := by
  rw [restrictedDensity_def, fullDensity_def, card_nonseed_set]

/-- With an empty seed set, `restrictedDensity G ∅` coincides with `fullDensity G`. -/
@[simp]
theorem restrictedDensity_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    restrictedDensity G ∅ = fullDensity G := by
  classical
  rw [restrictedDensity_def, fullDensity_def, Finset.card_empty, Nat.sub_zero,
    ncard_edgeSet_induce, ncard_edgeSet_eq_card_filter_nonDiagSym2Finset]
  congr 3; ext e; simp

/-- `restrictedDensity G S` always lies in `[0, 1]`. -/
theorem restrictedDensity_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    restrictedDensity G S ∈ Set.Icc (0 : ℝ) 1 := by
  classical rw [restrictedDensity_eq_fullDensity_induce]; exact fullDensity_mem_Icc _

/-- Sum-over-`nonDiagSym2Finset` expression for `restrictedDensity G S`. -/
theorem restrictedDensity_eq_sum_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] (S : Finset V) :
    restrictedDensity G S =
      ∑ e ∈ nonDiagSym2Finset V,
        (if (∀ v ∈ e, v ∉ S) ∧ e ∈ G.edgeSet then (1 : ℝ) else 0) /
          ((Fintype.card V - #S).choose 2 : ℝ) := by
  rw [restrictedDensity_def, ncard_edgeSet_induce, ← Finset.sum_div,
    Finset.card_filter, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp

/-- The full alignment strength `𝔰𝔱𝔯'(φ)` of a bijection `φ : V₁ ≃ V₂` between `G₁` and `G₂`:
one minus `𝒟'(φ)` divided by the uniform average of `𝒟'(ϕ)` over all bijections `ϕ : V₁ ≃ V₂`. -/
noncomputable def fullAlignmentStrength {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) : ℝ :=
  let _ := Classical.decEq V₁
  let _ := Classical.decEq V₂
  1 - (fullDisagreements G₁ G₂ φ : ℝ) /
    (((Fintype.card V₁).factorial : ℝ)⁻¹ * ∑ ϕ : V₁ ≃ V₂, (fullDisagreements G₁ G₂ ϕ : ℝ))

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».fullAlignmentStrength` under
`[DecidableEq]`. -/
theorem fullAlignmentStrength_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    fullAlignmentStrength G₁ G₂ φ =
      1 - (fullDisagreements G₁ G₂ φ : ℝ) /
        (((Fintype.card V₁).factorial : ℝ)⁻¹ * ∑ ϕ : V₁ ≃ V₂, (fullDisagreements G₁ G₂ ϕ : ℝ)) := by
  unfold fullAlignmentStrength; dsimp only; congr 3
  exact Finset.sum_congr (by ext ϕ; simp) fun _ _ ↦ rfl

/-- The restricted alignment strength `𝔰𝔱𝔯(φ)` of a bijection `φ : V₁ ≃ V₂` relative to seed
finset `S` and ground-truth bijection `φStar`: one minus `𝒟(φ)` divided by the uniform average of
`𝒟(ϕ)` over all seeded bijections `ϕ ∈ Π^S`. -/
noncomputable def restrictedAlignmentStrength {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar φ : V₁ ≃ V₂) : ℝ :=
  1 - (restrictedDisagreements G₁ G₂ S φ : ℝ) /
    (((Fintype.card V₁ - #S).factorial : ℝ)⁻¹ *
      ∑ ϕ ∈ seededBijections S φStar, (restrictedDisagreements G₁ G₂ S ϕ : ℝ))

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».restrictedAlignmentStrength`. -/
theorem restrictedAlignmentStrength_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar φ : V₁ ≃ V₂) :
    restrictedAlignmentStrength G₁ G₂ S φStar φ =
      1 - (restrictedDisagreements G₁ G₂ S φ : ℝ) /
        (((Fintype.card V₁ - #S).factorial : ℝ)⁻¹ *
          ∑ ϕ ∈ seededBijections S φStar, (restrictedDisagreements G₁ G₂ S ϕ : ℝ)) := rfl

/-- With an empty seed set, `restrictedAlignmentStrength` coincides with `fullAlignmentStrength`. -/
@[simp]
theorem restrictedAlignmentStrength_empty {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φStar φ : V₁ ≃ V₂) :
    restrictedAlignmentStrength G₁ G₂ ∅ φStar φ = fullAlignmentStrength G₁ G₂ φ := by
  classical simp [restrictedAlignmentStrength_def, fullAlignmentStrength_def]

private lemma exists_perm_map_sym2_eq {V : Type*} {e e' : Sym2 V}
    (he : ¬ e.IsDiag) (he' : ¬ e'.IsDiag) : ∃ σ : Equiv.Perm V, Sym2.map σ e = e' := by
  classical
  induction e using Sym2.ind with | _ a b =>
  induction e' using Sym2.ind with | _ a' b' =>
  have hab : a ≠ b := by simpa using he
  have hab' : a' ≠ b' := by simpa using he'
  let σ₁ : Equiv.Perm V := Equiv.swap a a'
  have h1 : σ₁ b ≠ a' := fun h ↦ hab (σ₁.injective ((Equiv.swap_apply_left a a').trans h.symm))
  let σ₂ : Equiv.Perm V := Equiv.swap (σ₁ b) b'
  refine ⟨σ₁.trans σ₂, ?_⟩
  have ha : σ₂ (σ₁ a) = a' := by simp [σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne h1.symm hab']
  have hb : σ₂ (σ₁ b) = b' := by simp [σ₂]
  simp [Equiv.trans_apply, ha, hb]

private lemma avg_equiv_edge_indicator {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₂ : SimpleGraph V₂) [DecidablePred (· ∈ G₂.edgeSet)]
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ nonDiagSym2Finset V₁) :
    ((Fintype.card V₁).factorial : ℝ)⁻¹ *
      (∑ ϕ : V₁ ≃ V₂, if Sym2.map ϕ e₁ ∈ G₂.edgeSet then (1 : ℝ) else 0) =
      fullDensity G₂ := by
  let φ₀ : V₁ ≃ V₂ := Fintype.equivOfCardEq hcard
  have hnd₁ : ¬ e₁.IsDiag := mem_nonDiagSym2Finset_iff.mp he₁
  have hmap_nd : ∀ ϕ : V₁ ≃ V₂, Sym2.map ϕ e₁ ∈ nonDiagSym2Finset V₂ := fun ϕ ↦ by
    rw [mem_nonDiagSym2Finset_iff]
    induction e₁ using Sym2.ind with | _ u v => rw [Sym2.mk_isDiag_iff] at hnd₁; simp [hnd₁]
  let e₀ : Sym2 V₂ := Sym2.map φ₀ e₁
  have he₀ : e₀ ∈ nonDiagSym2Finset V₂ := hmap_nd φ₀
  let k : ℕ := #(Finset.univ.filter fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ = e₀)
  have hfiber : ∀ e₂ ∈ nonDiagSym2Finset V₂,
      #(Finset.univ.filter fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ = e₂) = k := fun e₂ he₂ ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_map_sym2_eq
      (mem_nonDiagSym2Finset_iff.mp he₀) (mem_nonDiagSym2Finset_iff.mp he₂)
    let ePerm : (V₁ ≃ V₂) ≃ (V₁ ≃ V₂) :=
      { toFun := fun ϕ ↦ ϕ.trans σ
        invFun := fun ϕ ↦ ϕ.trans σ.symm
        left_inv := fun ϕ ↦ by ext x; simp
        right_inv := fun ϕ ↦ by ext x; simp }
    symm
    refine Finset.card_equiv ePerm (fun ϕ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ePerm, Equiv.coe_fn_mk]
    have hcomp : Sym2.map (ϕ.trans σ) e₁ = Sym2.map σ (Sym2.map ϕ e₁) := by
      induction e₁ using Sym2.ind with | _ u v => simp
    rw [hcomp, ← hσ, (Sym2.map.injective σ.injective).eq_iff]
  have htot : (Fintype.card V₁).factorial = (Fintype.card V₂).choose 2 * k := by
    have huniv : #(Finset.univ : Finset (V₁ ≃ V₂)) = (Fintype.card V₁).factorial := by
      rw [Finset.card_univ, Fintype.card_equiv φ₀]
    rw [← huniv, Finset.card_eq_sum_card_fiberwise
      (f := fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁) (t := nonDiagSym2Finset V₂) (fun ϕ _ ↦ hmap_nd ϕ)]
    simp only [Finset.sum_congr rfl hfiber, Finset.sum_const, card_nonDiagSym2Finset, smul_eq_mul]
  let E₂ : Finset (Sym2 V₂) := (nonDiagSym2Finset V₂).filter (· ∈ G₂.edgeSet)
  have hedge : #(Finset.univ.filter fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ ∈ G₂.edgeSet) =
      G₂.edgeSet.ncard * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁) (t := E₂)
      (fun ϕ hϕ ↦ Finset.mem_filter.mpr ⟨hmap_nd ϕ, (Finset.mem_filter.mp hϕ).2⟩)]
    have hfibE : ∀ e₂ ∈ E₂,
        #((Finset.univ.filter fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ ∈ G₂.edgeSet).filter
          (fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ = e₂)) = k := fun e₂ he₂ ↦ by
      have he₂' := Finset.mem_filter.mp he₂
      have hEqFilter : ((Finset.univ.filter fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ ∈ G₂.edgeSet).filter
          (fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ = e₂)) =
          Finset.univ.filter (fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ = e₂) := by
        ext ϕ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hEq; simpa [hEq] using he₂'.2
      rw [hEqFilter, hfiber e₂ he₂'.1]
    rw [Finset.sum_congr rfl hfibE, Finset.sum_const, smul_eq_mul,
      ncard_edgeSet_eq_card_filter_nonDiagSym2Finset]
  have hsum : (∑ ϕ : V₁ ≃ V₂, if Sym2.map ϕ e₁ ∈ G₂.edgeSet then (1 : ℝ) else 0) =
      (G₂.edgeSet.ncard : ℝ) * (k : ℝ) := by
    have hc : (∑ ϕ : V₁ ≃ V₂, if Sym2.map ϕ e₁ ∈ G₂.edgeSet then (1 : ℝ) else 0) =
        (#(Finset.univ.filter fun ϕ : V₁ ≃ V₂ ↦ Sym2.map ϕ e₁ ∈ G₂.edgeSet) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ϕ _ ↦ ?_; split_ifs <;> simp
    rw [hc, hedge, Nat.cast_mul]
  have hfac_pos : (0 : ℝ) < ((Fintype.card V₁).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have htotR : ((Fintype.card V₁).factorial : ℝ) =
      ((Fintype.card V₂).choose 2 : ℝ) * (k : ℝ) := by exact_mod_cast htot
  have hk0 : (k : ℝ) ≠ 0 := fun hk ↦ hfac_pos.ne' (by rw [hk, mul_zero] at htotR; exact htotR)
  rw [hsum, htotR, fullDensity_def, ← div_eq_inv_mul, mul_div_mul_right _ _ hk0]

/-- Exact permutation-average disagreement identity: the uniform average of `fullDisagreements`
over all bijections `ϕ : V₁ ≃ V₂` equals `C(|V₁|, 2) * (𝔡' G₁ (1 - 𝔡' G₂) + (1 - 𝔡' G₁) 𝔡' G₂)`. -/
theorem inv_factorial_mul_sum_fullDisagreements {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (hcard : Fintype.card V₁ = Fintype.card V₂) :
    ((Fintype.card V₁).factorial : ℝ)⁻¹ * (∑ ϕ : V₁ ≃ V₂, (fullDisagreements G₁ G₂ ϕ : ℝ)) =
      ((Fintype.card V₁).choose 2 : ℝ) *
        (fullDensity G₁ * (1 - fullDensity G₂) + (1 - fullDensity G₁) * fullDensity G₂) := by
  classical
  let φ₀ : V₁ ≃ V₂ := Fintype.equivOfCardEq hcard
  have hcard_equiv : (∑ _ϕ : V₁ ≃ V₂, (1 : ℝ)) = ((Fintype.card V₁).factorial : ℝ) := by
    simp [Fintype.card_equiv φ₀]
  have hfac_ne : ((Fintype.card V₁).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  simp_rw [cast_fullDisagreements_real_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ e₁ ∈ nonDiagSym2Finset V₁,
      ((Fintype.card V₁).factorial : ℝ)⁻¹ *
        (∑ ϕ : V₁ ≃ V₂, (edgeDisagreement G₁ G₂ ϕ e₁ : ℝ)) =
        (if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) + fullDensity G₂ -
          2 * (if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) * fullDensity G₂ := fun e₁ he₁ ↦ by
    simp_rw [cast_edgeDisagreement_real]
    have hsplit : (∑ ϕ : V₁ ≃ V₂,
        ((if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) +
          (if Sym2.map ϕ e₁ ∈ G₂.edgeSet then 1 else 0) -
          2 * (if e₁ ∈ G₁.edgeSet then 1 else 0) *
            (if Sym2.map ϕ e₁ ∈ G₂.edgeSet then 1 else 0))) =
        (if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) * (∑ _ϕ : V₁ ≃ V₂, (1 : ℝ)) +
          (1 - 2 * (if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0)) *
            (∑ ϕ : V₁ ≃ V₂, if Sym2.map ϕ e₁ ∈ G₂.edgeSet then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ϕ _ ↦ ?_; ring
    rw [hsplit, mul_add, hcard_equiv, ← mul_assoc,
      mul_comm (((Fintype.card V₁).factorial : ℝ)⁻¹) (if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0),
      mul_assoc, inv_mul_cancel₀ hfac_ne, mul_one,
      mul_left_comm (((Fintype.card V₁).factorial : ℝ)⁻¹),
      avg_equiv_edge_indicator G₂ hcard he₁]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsum1 : (∑ e₁ ∈ nonDiagSym2Finset V₁, if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) =
      ((Fintype.card V₁).choose 2 : ℝ) * fullDensity G₁ := by
    rw [choose_two_mul_fullDensity, ncard_edgeSet_eq_card_filter_nonDiagSym2Finset,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp
  have hsum_all : (∑ e₁ ∈ nonDiagSym2Finset V₁,
      ((if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) + fullDensity G₂ -
        2 * (if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) * fullDensity G₂)) =
      (1 - 2 * fullDensity G₂) *
        (∑ e₁ ∈ nonDiagSym2Finset V₁, if e₁ ∈ G₁.edgeSet then (1 : ℝ) else 0) +
        (∑ _e₁ ∈ nonDiagSym2Finset V₁, fullDensity G₂) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_; ring
  rw [hsum_all, hsum1, Finset.sum_const, card_nonDiagSym2Finset, nsmul_eq_mul]
  ring

/-- Closed-form density formula for `fullAlignmentStrength`:
`𝔰𝔱𝔯'(φ) = 1 - (𝒟'(φ) / C(|V₁|, 2)) / (𝔡' G₁ (1 - 𝔡' G₂) + (1 - 𝔡' G₁) 𝔡' G₂)`. -/
theorem fullAlignmentStrength_eq_density_formula {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    fullAlignmentStrength G₁ G₂ φ =
      1 - ((fullDisagreements G₁ G₂ φ : ℝ) / ((Fintype.card V₁).choose 2 : ℝ)) /
        (fullDensity G₁ * (1 - fullDensity G₂) + (1 - fullDensity G₁) * fullDensity G₂) := by
  classical
  rw [fullAlignmentStrength_def,
    inv_factorial_mul_sum_fullDisagreements G₁ G₂ (Fintype.card_congr φ), div_div]

private lemma restrictedDensity_map_eq_fullDensity_induce {V₁ V₂ : Type*}
    [Fintype V₂] (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂)
    [Fintype {w : V₂ | ∀ s ∈ S, w ≠ φStar s}] :
    restrictedDensity G₂ (S.map φStar.toEmbedding) =
      fullDensity (G₂.induce {w : V₂ | ∀ s ∈ S, w ≠ φStar s}) := by
  classical
  rw [restrictedDensity_def, fullDensity_def, ncard_edgeSet_induce, ncard_edgeSet_induce]
  have hmem : ∀ w : V₂, w ∉ S.map φStar.toEmbedding ↔ ∀ s ∈ S, w ≠ φStar s := fun w ↦ by
    simp only [Finset.mem_map_equiv]
    exact ⟨fun h s hs hEq ↦ h (by simpa [hEq] using hs),
      fun h hs ↦ h (φStar.symm w) hs (φStar.apply_symm_apply w).symm⟩
  have hcard : Fintype.card {w : V₂ | ∀ s ∈ S, w ≠ φStar s} =
      Fintype.card V₂ - #(S.map φStar.toEmbedding) := by
    have h1 : Fintype.card {w : V₂ // w ∉ S.map φStar.toEmbedding} =
        Fintype.card V₂ - #(S.map φStar.toEmbedding) := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ (hmem w).symm)).trans h1
  rw [hcard]; congr 3; ext e; simp only [Finset.mem_filter, hmem]

private lemma sum_seededBijections_restrictedDisagreements {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    (∑ ϕ ∈ seededBijections S φStar, (restrictedDisagreements G₁ G₂ S ϕ : ℝ)) =
      ∑ ψ : {v : V₁ | v ∉ S} ≃ {w : V₂ | ∀ s ∈ S, w ≠ φStar s},
        (fullDisagreements (G₁.induce {v : V₁ | v ∉ S})
          (G₂.induce {w : V₂ | ∀ s ∈ S, w ≠ φStar s}) ψ : ℝ) := by
  rw [← Finset.sum_coe_sort (seededBijections S φStar)]
  refine Fintype.sum_equiv (seededBijectionsEquiv S φStar) _ _ fun ϕ ↦ ?_
  exact_mod_cast restrictedDisagreements_eq_fullDisagreements_induce_seeded G₁ G₂ S φStar ϕ

/-- Bridge identifying `restrictedAlignmentStrength` of a seeded bijection `φ ∈ Π^S` with
`fullAlignmentStrength` of the induced nonseed subgraphs along `seededBijectionsEquiv`. -/
theorem restrictedAlignmentStrength_eq_fullAlignmentStrength_induce {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁)
    {φStar φ : V₁ ≃ V₂} (hφ : IsSeededBijection S φStar φ) :
    restrictedAlignmentStrength G₁ G₂ S φStar φ =
      fullAlignmentStrength (G₁.induce {v : V₁ | v ∉ S})
        (G₂.induce {w : V₂ | ∀ s ∈ S, w ≠ φStar s})
        (seededBijectionsEquiv S φStar ⟨φ, mem_seededBijections_iff.mpr hφ⟩) := by
  rw [restrictedAlignmentStrength_def, fullAlignmentStrength_def, card_nonseed_set,
    restrictedDisagreements_eq_fullDisagreements_induce_seeded G₁ G₂ S φStar
      ⟨φ, mem_seededBijections_iff.mpr hφ⟩,
    sum_seededBijections_restrictedDisagreements]

/-- Exact seeded-bijection average disagreement identity over `Π^S`, deduced by transporting along
`seededBijectionsEquiv` to the induced nonseed subgraphs. -/
theorem inv_factorial_mul_sum_restrictedDisagreements {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar : V₁ ≃ V₂) :
    ((Fintype.card V₁ - #S).factorial : ℝ)⁻¹ *
      (∑ ϕ ∈ seededBijections S φStar, (restrictedDisagreements G₁ G₂ S ϕ : ℝ)) =
      ((Fintype.card V₁ - #S).choose 2 : ℝ) *
        (restrictedDensity G₁ S * (1 - restrictedDensity G₂ (S.map φStar.toEmbedding)) +
          (1 - restrictedDensity G₁ S) * restrictedDensity G₂ (S.map φStar.toEmbedding)) := by
  classical
  let e₀ : {v : V₁ | v ∉ S} ≃ {w : V₂ | ∀ s ∈ S, w ≠ φStar s} :=
    seededBijectionsEquiv S φStar
      ⟨φStar, mem_seededBijections_iff.mpr (isSeededBijection_self S φStar)⟩
  rw [sum_seededBijections_restrictedDisagreements, ← card_nonseed_set S,
    inv_factorial_mul_sum_fullDisagreements (G₁.induce {v : V₁ | v ∉ S})
      (G₂.induce {w : V₂ | ∀ s ∈ S, w ≠ φStar s}) (Fintype.card_congr e₀),
    card_nonseed_set S, ← restrictedDensity_eq_fullDensity_induce G₁ S,
    ← restrictedDensity_map_eq_fullDensity_induce G₂ S φStar]

/-- Closed-form density formula for `restrictedAlignmentStrength`:
`𝔰𝔱𝔯(φ) = 1 - (𝒟(φ) / C(n, 2)) / (𝔡 G₁ (1 - 𝔡 G₂) + (1 - 𝔡 G₁) 𝔡 G₂)` with `n = |V₁| - |S|`. -/
theorem restrictedAlignmentStrength_eq_density_formula {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Finset V₁) (φStar φ : V₁ ≃ V₂) :
    restrictedAlignmentStrength G₁ G₂ S φStar φ =
      1 - ((restrictedDisagreements G₁ G₂ S φ : ℝ) / ((Fintype.card V₁ - #S).choose 2 : ℝ)) /
        (restrictedDensity G₁ S * (1 - restrictedDensity G₂ (S.map φStar.toEmbedding)) +
          (1 - restrictedDensity G₁ S) * restrictedDensity G₂ (S.map φStar.toEmbedding)) := by
  rw [restrictedAlignmentStrength_def,
    inv_factorial_mul_sum_restrictedDisagreements G₁ G₂ S φStar, div_div]

/-- Closed-form density formula for `restrictedAlignmentStrength` on a common vertex type `V` when
the ground-truth bijection is `Equiv.refl V`. -/
theorem restrictedAlignmentStrength_refl_eq_density_formula {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) (S : Finset V) (φ : V ≃ V) :
    restrictedAlignmentStrength G₁ G₂ S (Equiv.refl V) φ =
      1 - ((restrictedDisagreements G₁ G₂ S φ : ℝ) / ((Fintype.card V - #S).choose 2 : ℝ)) /
        (restrictedDensity G₁ S * (1 - restrictedDensity G₂ S) +
          (1 - restrictedDensity G₁ S) * restrictedDensity G₂ S) := by
  simpa using restrictedAlignmentStrength_eq_density_formula G₁ G₂ S (Equiv.refl V) φ

/-- Any graph isomorphism `e : G₁ ≃g G₂` has full alignment strength equal to `1`. -/
theorem fullAlignmentStrength_eq_one_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    fullAlignmentStrength G₁ G₂ e.toEquiv = 1 := by
  classical simp [fullAlignmentStrength_def]

/-- Any bijection `φ` preserving and reflecting adjacency has full alignment strength `1`. -/
theorem fullAlignmentStrength_eq_one_of_adj_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : V₁ ≃ V₂}
    (hiso : ∀ u v, G₁.Adj u v ↔ G₂.Adj (φ u) (φ v)) :
    fullAlignmentStrength G₁ G₂ φ = 1 :=
  fullAlignmentStrength_eq_one_of_iso ⟨φ, fun {u v} ↦ (hiso u v).symm⟩

/-- When `fullDisagreements G₁ G₂ φ` is nonzero and equals the uniform average over all bijections,
`fullAlignmentStrength G₁ G₂ φ = 0`. -/
theorem fullAlignmentStrength_eq_zero_of_eq_avg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {φ : V₁ ≃ V₂}
    (hne : fullDisagreements G₁ G₂ φ ≠ 0)
    (havg : (fullDisagreements G₁ G₂ φ : ℝ) =
      ((Fintype.card V₁).factorial : ℝ)⁻¹ * ∑ ϕ : V₁ ≃ V₂, (fullDisagreements G₁ G₂ ϕ : ℝ)) :
    fullAlignmentStrength G₁ G₂ φ = 0 := by
  rw [fullAlignmentStrength_def, ← havg, div_self (Nat.cast_ne_zero.mpr hne), sub_self]

/-- When `restrictedDisagreements G₁ G₂ S φ` is nonzero and equals the uniform average over all
seeded bijections `Π^S`, `restrictedAlignmentStrength G₁ G₂ S φStar φ = 0`. -/
theorem restrictedAlignmentStrength_eq_zero_of_eq_avg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S : Finset V₁} {φStar φ : V₁ ≃ V₂}
    (hne : restrictedDisagreements G₁ G₂ S φ ≠ 0)
    (havg : (restrictedDisagreements G₁ G₂ S φ : ℝ) =
      ((Fintype.card V₁ - #S).factorial : ℝ)⁻¹ *
        ∑ ϕ ∈ seededBijections S φStar, (restrictedDisagreements G₁ G₂ S ϕ : ℝ)) :
    restrictedAlignmentStrength G₁ G₂ S φStar φ = 0 := by
  rw [restrictedAlignmentStrength_def, ← havg, div_self (Nat.cast_ne_zero.mpr hne), sub_self]

end AlignmentStrength

/-! ### 6. Concrete benchmark on the four-vertex path graph `pathGraph 4` -/

section PathGraphFourBenchmark

/-- The four-vertex path graph `P₄` has `3` edges out of `C(4, 2) = 6`, hence full density `1 / 2`.
-/
theorem fullDensity_pathGraph_four : fullDensity (pathGraph 4) = 1 / 2 := by
  rw [fullDensity_def, ncard_edgeSet_eq_card_filter_nonDiagSym2Finset]
  have he : #((nonDiagSym2Finset (Fin 4)).filter (· ∈ (pathGraph 4).edgeSet)) = 3 := by decide
  have hc : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [he, hc]; norm_num

/-- Pinning seed `S = {0}` on `P₄` leaves the induced `3`-vertex path on `{1, 2, 3}` with `2`
edges out of `C(3, 2) = 3`, hence restricted density `2 / 3`. -/
theorem restrictedDensity_pathGraph_four_singleton_zero :
    restrictedDensity (pathGraph 4) ({0} : Finset (Fin 4)) = 2 / 3 := by
  have he : ((pathGraph 4).induce
      {v : Fin 4 | v ∉ ({0} : Finset (Fin 4))}).edgeSet.ncard = 2 := by
    rw [ncard_edgeSet_induce]; decide
  have hc : (Fintype.card (Fin 4) - #({0} : Finset (Fin 4))).choose 2 = 3 := by decide
  rw [restrictedDensity_def, he, hc]; norm_num

/-- On `P₄`, the identity bijection has full alignment strength `1`. -/
theorem fullAlignmentStrength_pathGraph_four_refl :
    fullAlignmentStrength (pathGraph 4) (pathGraph 4) (Equiv.refl (Fin 4)) = 1 :=
  fullAlignmentStrength_eq_one_of_adj_iff fun _ _ ↦ Iff.rfl

/-- Swapping vertices `0` and `1` on `P₄` yields `2` full disagreements and full alignment strength
`1 / 3` (since the uniform permutation average of disagreements on `P₄` is `6 * (1 / 2) = 3`). -/
theorem fullAlignmentStrength_pathGraph_four_swap :
    fullAlignmentStrength (pathGraph 4) (pathGraph 4) (Equiv.swap (0 : Fin 4) 1) = 1 / 3 := by
  rw [fullAlignmentStrength_eq_density_formula, fullDensity_pathGraph_four]
  have hdis : fullDisagreements (pathGraph 4) (pathGraph 4) (Equiv.swap (0 : Fin 4) 1) = 2 := by
    rw [fullDisagreements_eq_sum_indicators]; decide
  have hc : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [hdis, hc]; norm_num

/-- Without seeds (`S = ∅`), optimal graph matching on `P₄` is non-unique because the reversal
automorphism `Fin.revPerm ≠ Equiv.refl (Fin 4)` also achieves zero disagreements. -/
theorem exists_ne_isOptimalSeededMatch_pathGraph_four_empty :
    ∃ φHat : Fin 4 ≃ Fin 4,
      φHat ≠ Equiv.refl (Fin 4) ∧
        IsOptimalSeededMatch (pathGraph 4) (pathGraph 4) ∅ (Equiv.refl (Fin 4)) φHat := by
  refine ⟨Fin.revPerm, ?_, isSeededBijection_empty _ _, fun φ _ ↦ ?_⟩
  · intro hEq; have h0 := Equiv.congr_fun hEq 0; revert h0; decide
  · have hzero : fullDisagreements (pathGraph 4) (pathGraph 4) Fin.revPerm = 0 := by
      rw [fullDisagreements_eq_zero_iff]; decide
    rw [hzero]; exact Nat.zero_le _

/-- Pinning the single seed `{0}` breaks the reversal symmetry of `P₄`, so `optimalSeededMatch`
uniquely recovers the ground-truth identity bijection on `Fin 4`. -/
theorem optimalSeededMatch_pathGraph_four_singleton_zero :
    optimalSeededMatch (pathGraph 4) (pathGraph 4) ({0} : Finset (Fin 4)) (Equiv.refl (Fin 4)) =
      Equiv.refl (Fin 4) := by
  refine optimalSeededMatch_eq_of_strict_min fun φ hφ hne ↦ ?_
  rw [fullDisagreements_eq_zero_iff.mpr fun _ _ ↦ Iff.rfl]
  refine Nat.pos_of_ne_zero fun h0 ↦ hne ?_
  have huniq : ∀ ψ ∈ seededBijections ({0} : Finset (Fin 4)) (Equiv.refl (Fin 4)),
      (∀ u v : Fin 4, (pathGraph 4).Adj u v ↔ (pathGraph 4).Adj (ψ u) (ψ v)) →
        ψ = Equiv.refl (Fin 4) := by
    rw [seededBijections_def]; decide
  exact huniq φ (mem_seededBijections_iff.mpr hφ) (fullDisagreements_eq_zero_iff.mp h0)

end PathGraphFourBenchmark

end Papers.arxiv_2103_00624
