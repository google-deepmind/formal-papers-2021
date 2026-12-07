module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Luca Ferrarini, Stefano
   Gualandi, Greta Lanzarotto, Ludovico Pernazza, "A SAT Encoding to Compute Aperiodic Tiling
   Rhythmic Canons", arXiv:2112.05249 (v1), https://arxiv.org/abs/2112.05249. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CyclicTiling

/-!
# Rhythmic Canons, Periodicity, and Aperiodic Complements: Core Definitions

This module formalizes the foundational definitions of Section 2 of Auricchio, Ferrarini,
Gualandi, Lanzarotto, and Pernazza (`arXiv:2112.05249v1`): rhythms in `ZMod n`, the addition map
`σ : A × B → ZMod n`, sumsets and direct sums `A ⊕ B`, tiling rhythmic canons, voice-onset grids,
periodic and aperiodic rhythms, characteristic polynomials, Vuza canons, maximal proper divisors
`𝒟_n`, and the Aperiodic Tiling Complements Problem.

## Main declarations

- `Papers.arxiv_2112_05249.sumMap`, `sumset`, `IsDirectSum`, `directSum`,
  `IsTilingRhythmicCanon`: direct sums and tiling rhythmic canons of period `n`.
- `Papers.arxiv_2112_05249.voiceOnsetGrid`: voice-onset occupancy grid for a canon `(A, B)`.
- `Papers.arxiv_2112_05249.IsPeriodicMod`, `IsPeriodicRhythm`, `IsAperiodicRhythm`:
  periodicity modulo `z ∈ ZMod n` and aperiodicity of rhythms.
- `Papers.arxiv_2112_05249.charPoly`: characteristic polynomial `p_A(x) = ∑ k ∈ A, x ^ k.val`.
- `Papers.arxiv_2112_05249.IsVuzaCanon`: tiling rhythmic canons where both `A` and `B` are
  aperiodic.
- `Papers.arxiv_2112_05249.maximalDivisors`, `primeFactorCount`: the set `𝒟_n = {n / p}` of
  maximal proper divisors of `n` and its cardinality `k_n`.
- `Papers.arxiv_2112_05249.aperiodicComplements`: the solution set of the Aperiodic Tiling
  Complements Problem for `(n, A)`.

## Source correspondence

- Section 2, Definitions 1–4 (), Lemma 1, Remark 2,
  and Figures 1–2 (`inner-outer-image.tex`, , ) of `paper_v2.tex`.
-/

@[expose] public section

open scoped Pointwise Polynomial

namespace Papers.arxiv_2112_05249

/-- A rhythm of period `n` is a subset `A ⊆ ℤ_n`. -/
abbrev Rhythm (n : ℕ) := Finset (ZMod n)

/-- The addition map `σ : A × B → ℤ_n, (a, b) ↦ a + b` of Definition 1. -/
def sumMap (n : ℕ) (A B : Rhythm n) (p : A × B) : ZMod n :=
  (p.1 : ZMod n) + (p.2 : ZMod n)

theorem sumMap_def (n : ℕ) (A B : Rhythm n) (p : A × B) :
    sumMap n A B p = (p.1 : ZMod n) + (p.2 : ZMod n) := rfl

@[simp]
theorem sumMap_apply (n : ℕ) (A B : Rhythm n) (p : A × B) :
    sumMap n A B p = (p.1 : ZMod n) + (p.2 : ZMod n) := rfl

/-- The Minkowski sumset `A + B = Im(σ)` in `ℤ_n` of Definition 1. -/
def sumset (n : ℕ) (A B : Rhythm n) : Rhythm n :=
  A + B

theorem sumset_def (n : ℕ) (A B : Rhythm n) :
    sumset n A B = A + B := rfl

@[simp]
theorem mem_sumset {n : ℕ} {A B : Rhythm n} {x : ZMod n} :
    x ∈ sumset n A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x :=
  Finset.mem_add

theorem sumset_eq_image_sumMap (n : ℕ) (A B : Rhythm n) :
    sumset n A B = Finset.univ.image (sumMap n A B) := by
  ext x
  simp only [mem_sumset, Finset.mem_image, Finset.mem_univ, true_and, sumMap_apply, Prod.exists,
    Subtype.exists]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩⟩

/-- `A` and `B` are in direct sum (`A ⊕ B` defined) when `σ : A × B → ℤ_n` is injective
(and hence bijective onto `Im(σ)`), matching Definition 1. -/
def IsDirectSum (n : ℕ) (A B : Rhythm n) : Prop :=
  A.IsDirectSum B

theorem isDirectSum_def (n : ℕ) (A B : Rhythm n) :
    IsDirectSum n A B = A.IsDirectSum B := rfl

@[simp]
theorem isDirectSum_iff {n : ℕ} {A B : Rhythm n} :
    IsDirectSum n A B ↔ Function.Injective (sumMap n A B) := Iff.rfl

/-- The direct sum `A ⊕ B := Im(σ)` of two rhythms in `ℤ_n` (Definition 1, ). -/
def directSum (n : ℕ) (A B : Rhythm n) : Rhythm n :=
  sumset n A B

theorem directSum_def (n : ℕ) (A B : Rhythm n) :
    directSum n A B = sumset n A B := rfl

/-- `(A, B)` is a tiling rhythmic canon of period `n` with inner voice `A` and outer voice `B`
if `σ : A × B → ℤ_n` is bijective, i.e. `ℤ_n = A ⊕ B` (Definition 1, ). -/
def IsTilingRhythmicCanon (n : ℕ) (A B : Rhythm n) : Prop :=
  A.IsDirectSumTiling B

theorem isTilingRhythmicCanon_def (n : ℕ) (A B : Rhythm n) :
    IsTilingRhythmicCanon n A B = A.IsDirectSumTiling B := rfl

@[simp]
theorem isTilingRhythmicCanon_iff {n : ℕ} {A B : Rhythm n} :
    IsTilingRhythmicCanon n A B ↔ Function.Bijective (sumMap n A B) := Iff.rfl

theorem isTilingRhythmicCanon_iff_directSum_eq_univ {n : ℕ} [NeZero n] {A B : Rhythm n} :
    IsTilingRhythmicCanon n A B ↔ IsDirectSum n A B ∧ directSum n A B = Finset.univ :=
  Finset.isDirectSumTiling_iff_isDirectSum_and_sum_eq_univ

/-- The voice-onset grid occupancy function: for inner voice `A` and outer voice `B`,
`voiceOnsetGrid n A b t` is `true` iff the voice entering at onset `b` plays at instant `t`
(i.e. `t ∈ b + A`, matching the black squares in Figures 1 and 2, `inner-outer-image.tex`). -/
def voiceOnsetGrid (n : ℕ) (A : Rhythm n) (b t : ZMod n) : Bool :=
  decide (t - b ∈ A)

theorem voiceOnsetGrid_def (n : ℕ) (A : Rhythm n) (b t : ZMod n) :
    voiceOnsetGrid n A b t = decide (t - b ∈ A) := rfl

@[simp]
theorem voiceOnsetGrid_eq_true_iff {n : ℕ} {A : Rhythm n} {b t : ZMod n} :
    voiceOnsetGrid n A b t = true ↔ t - b ∈ A :=
  decide_eq_true_iff

/-- A rhythm `A ⊆ ℤ_n` is periodic of period `z ∈ ℤ_n` (periodic modulo `z`) if `z ≠ 0` and
`z + A = A` (Definition 2, ). -/
def IsPeriodicMod (n : ℕ) (A : Rhythm n) (z : ZMod n) : Prop :=
  A.IsPeriodicAt z

theorem isPeriodicMod_def (n : ℕ) (A : Rhythm n) (z : ZMod n) :
    IsPeriodicMod n A z = A.IsPeriodicAt z := rfl

@[simp]
theorem isPeriodicMod_iff {n : ℕ} {A : Rhythm n} {z : ZMod n} :
    IsPeriodicMod n A z ↔ z ≠ 0 ∧ A.image (· + z) = A := Iff.rfl

/-- A rhythm `A ⊆ ℤ_n` is periodic if there exists `z ∈ ℤ_n \ {0}` such that `z + A = A`
(Definition 2, ). -/
def IsPeriodicRhythm (n : ℕ) (A : Rhythm n) : Prop :=
  A.IsPeriodicSet

theorem isPeriodicRhythm_def (n : ℕ) (A : Rhythm n) :
    IsPeriodicRhythm n A = A.IsPeriodicSet := rfl

@[simp]
theorem isPeriodicRhythm_iff {n : ℕ} {A : Rhythm n} :
    IsPeriodicRhythm n A ↔ ∃ z : ZMod n, IsPeriodicMod n A z := Iff.rfl

/-- A rhythm `A ⊆ ℤ_n` is aperiodic if it is not periodic (Definition 2, ). -/
def IsAperiodicRhythm (n : ℕ) (A : Rhythm n) : Prop :=
  A.IsAperiodicSet

theorem isAperiodicRhythm_def (n : ℕ) (A : Rhythm n) :
    IsAperiodicRhythm n A = A.IsAperiodicSet := rfl

@[simp]
theorem isAperiodicRhythm_iff {n : ℕ} {A : Rhythm n} :
    IsAperiodicRhythm n A ↔ ¬ IsPeriodicRhythm n A := Iff.rfl

/-- The characteristic polynomial `p_A(x) = ∑ k ∈ A, x ^ k.val` of a rhythm `A ⊆ ℤ_n`
(Lemma 1, ). -/
noncomputable def charPoly (n : ℕ) (A : Rhythm n) : ℤ[X] :=
  A.zmodCharPoly ℤ

theorem charPoly_def (n : ℕ) (A : Rhythm n) :
    charPoly n A = A.zmodCharPoly ℤ := rfl

@[simp]
theorem charPoly_eq_zmodCharPoly (n : ℕ) (A : Rhythm n) :
    charPoly n A = A.zmodCharPoly ℤ := rfl

/-- A tiling rhythmic canon `(A, B)` in `ℤ_n` is a Vuza canon if both `A` and `B` are aperiodic
(Definition 3). -/
def IsVuzaCanon (n : ℕ) (A B : Rhythm n) : Prop :=
  IsTilingRhythmicCanon n A B ∧ IsAperiodicRhythm n A ∧ IsAperiodicRhythm n B

theorem isVuzaCanon_def (n : ℕ) (A B : Rhythm n) :
    IsVuzaCanon n A B =
      (IsTilingRhythmicCanon n A B ∧ IsAperiodicRhythm n A ∧ IsAperiodicRhythm n B) := rfl

@[simp]
theorem isVuzaCanon_iff {n : ℕ} {A B : Rhythm n} :
    IsVuzaCanon n A B ↔
      IsTilingRhythmicCanon n A B ∧ IsAperiodicRhythm n A ∧ IsAperiodicRhythm n B := Iff.rfl

/-- The set `𝒟_n := {n / p | p prime factor of n}` of maximal proper divisors of `n`
(Remark 2, ). -/
def maximalDivisors (n : ℕ) : Finset ℕ :=
  n.maximalDivisors

theorem maximalDivisors_def (n : ℕ) :
    maximalDivisors n = n.maximalDivisors := rfl

@[simp]
theorem mem_maximalDivisors {n d : ℕ} :
    d ∈ maximalDivisors n ↔ d ∈ n.maximalDivisors := Iff.rfl

/-- The number `k_n := |𝒟_n|` of distinct prime factors / maximal proper divisors of `n`
(Remark 2, ). -/
def primeFactorCount (n : ℕ) : ℕ :=
  (maximalDivisors n).card

theorem primeFactorCount_def (n : ℕ) :
    primeFactorCount n = (maximalDivisors n).card := rfl

/-- The solution set of the Aperiodic Tiling Complements Problem for `(n, A)`: all aperiodic
subsets `B ⊆ ℤ_n` satisfying `A ⊕ B = ℤ_n` (Definition 4). -/
def aperiodicComplements (n : ℕ) (A : Rhythm n) : Set (Rhythm n) :=
  {B : Rhythm n | IsTilingRhythmicCanon n A B ∧ IsAperiodicRhythm n B}

theorem aperiodicComplements_def (n : ℕ) (A : Rhythm n) :
    aperiodicComplements n A =
      {B : Rhythm n | IsTilingRhythmicCanon n A B ∧ IsAperiodicRhythm n B} := rfl

@[simp]
theorem mem_aperiodicComplements {n : ℕ} {A B : Rhythm n} :
    B ∈ aperiodicComplements n A ↔ IsTilingRhythmicCanon n A B ∧ IsAperiodicRhythm n B := Iff.rfl

end Papers.arxiv_2112_05249
