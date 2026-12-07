module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Piotrowski, Renato L. G. Cavalcante,
   "The fixed point iteration of positive concave mappings converges geometrically if a fixed
   point exists: implications to wireless systems", arXiv:2110.11055 (v6),
   https://arxiv.org/abs/2110.11055, DOI: https://doi.org/10.1109/TSP.2022.3207291. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11055.Defs
public import Papers.arxiv_2110_11055.AsymptoticSpectrum
public import Papers.arxiv_2110_11055.LocalContractivity
public import Papers.arxiv_2110_11055.GeometricConvergence
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Massive MIMO Power Control, User-Base Station Assignment, and Receive Beamforming

Formalization of Section 4.1 (`p19.tex`, lines 665–761) of Piotrowski and Cavalcante
(`arXiv:2110.11055v6`, DOI `10.1109/TSP.2022.3207291`) under standard Lean axioms:

1. **System Model (`p19.tex:670–698`)**:
   - `MimoNetwork`: uplink massive MIMO network parameters `(B_u, R_{u,b}, V_u, σ², γ_u)`.
   - `mimoQuad`, `mimoNormSq`, `mimoDenom`, `mimoSinr`, `mimoTerm`, `mimoMap`.
   - `MimoArgmaxAssumption` (`Assumption 1`), `MimoFeasible`, and `MimoOptimal` (`problem.opt`).
2. **Attainment, Equality Characterization, and Positive Concavity (`p19.tex:699–729`)**:
   - `exists_isLeast_mimoTerm` via the single-coordinate update `Function.update x u 1`.
   - `mimoFeasible_iff_le`, `mimoOptimal_eq_target` (`eq.constraint`),
     `mimoConstraint_eq_iff_fixedPoint` (`equivalent.constraint`),
     `mimoMap_ge_zero_apply_pos` (`eq.bounded_away`), `mimoMap_isPositiveConcave`, and
     `mimoOptimal_iff_fixedPoint`.
3. **Lemmens–Nussbaum Continuous Extension & Compact Continuity (`p19.tex:729`)**:
   - `concavePCContinuousExtension` and `concavePCContinuousExtension_properties` establishing
     positive concavity, boundary-continuous extension on `nonnegOrthant ι`, agreement on
     `PosOrthant ι`, fixed-point equivalence, and iterate coincidence
     `f^[n + 1] x₁ = fExt^[n] (f x₁)`.
   - `mimoMap_continuousOn_of_compact`: direct Lipschitz continuity on `nonnegOrthant U` when
     each beamformer set `V_u u` is compact.
4. **Convergence, Contraction Bounds, and Capped Power Control (`p19.tex:733–761`)**:
   - `mimo_advantages` (`Remark remark.advantages` (i)–(iv)), `mimo_compact_neighborhood_rate`
     (`Remark remark.beyond` (iii)), `mimo_advantages_of_compact`, and `mimoCappedMap` with
     `mimoCappedMap_properties`.
5. **Concrete `Fin 2` Non-Vacuity Witness**:
   - `mimoWitnessNet` (`2` users, `1` base station, `L = 2` antennas, `V_u _ = sphere 0 1`) and
     `mimoWitnessNet_properties`.
-/

public section

namespace Papers.arxiv_2110_11055

open Filter Set Topology
open scoped BigOperators ComplexOrder Matrix

/-! ### 1. System Model (`p19.tex:670–698`) -/

section SystemModel

/-- Parameters of an uplink massive MIMO wireless network with user set `U`, base station set `B`,
and `L` antennas per base station (`p19.tex:670–680`). -/
structure MimoNetwork (U B : Type*) (L : ℕ) [Fintype U] [Fintype B] where
  /-- Candidate base stations to which user `u` is allowed to connect. -/
  B_u : U → Finset B
  /-- Each user has at least one candidate base station. -/
  B_u_nonempty : ∀ u, (B_u u).Nonempty
  /-- Positive definite channel covariance matrix `R_{u,b} ∈ ℂ^{L×L}`. -/
  R : U → B → Matrix (Fin L) (Fin L) ℂ
  /-- Positive definiteness of every channel covariance matrix. -/
  R_posDef : ∀ u b, (R u b).PosDef
  /-- Allowed receive beamformers `V_u ⊆ ℂ^L` for user `u`. -/
  V_u : U → Set (Fin L → ℂ)
  /-- Zero vector is excluded from every beamformer set (`p19.tex:723`). -/
  zero_notMem_V_u : ∀ u, (0 : Fin L → ℂ) ∉ V_u u
  /-- Additive noise power `σ² > 0`. -/
  σsq : ℝ
  /-- Strict positivity of noise power `σ²`. -/
  σsq_pos : 0 < σsq
  /-- Minimum SINR target `γ_u > 0` for each user `u`. -/
  γ : U → ℝ
  /-- Strict positivity of each user's SINR target. -/
  γ_pos : ∀ u, 0 < γ u

/-- Real part of the Hermitian quadratic form `v^H R v` (`v : Fin L → ℂ`). -/
noncomputable def mimoQuad {L : ℕ} (R : Matrix (Fin L) (Fin L) ℂ) (v : Fin L → ℂ) : ℝ :=
  Complex.re (star v ⬝ᵥ (R *ᵥ v))

/-- Definitional expansion of `mimoQuad`. -/
theorem mimoQuad_def {L : ℕ} (R : Matrix (Fin L) (Fin L) ℂ) :
    mimoQuad R = fun v ↦ Complex.re (star v ⬝ᵥ (R *ᵥ v)) := by rfl

/-- Evaluation of `mimoQuad`. -/
@[simp]
theorem mimoQuad_apply {L : ℕ} (R : Matrix (Fin L) (Fin L) ℂ) (v : Fin L → ℂ) :
    mimoQuad R v = Complex.re (star v ⬝ᵥ (R *ᵥ v)) := by rfl

/-- Nonnegativity of `mimoQuad R v` for positive definite `R`. -/
theorem mimoQuad_nonneg {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ} (hR : R.PosDef)
    (v : Fin L → ℂ) : 0 ≤ mimoQuad R v :=
  hR.posSemidef.re_dotProduct_nonneg v

/-- Strict positivity of `mimoQuad R v` for positive definite `R` and nonzero `v`. -/
theorem mimoQuad_pos {L : ℕ} {R : Matrix (Fin L) (Fin L) ℂ} (hR : R.PosDef)
    {v : Fin L → ℂ} (hv : v ≠ 0) : 0 < mimoQuad R v :=
  hR.re_dotProduct_pos hv

/-- Squared Euclidean norm `v^H v` of a complex beamformer `v : Fin L → ℂ`. -/
noncomputable def mimoNormSq {L : ℕ} (v : Fin L → ℂ) : ℝ :=
  Complex.re (star v ⬝ᵥ v)

/-- Definitional expansion of `mimoNormSq`. -/
theorem mimoNormSq_def {L : ℕ} :
    (mimoNormSq : (Fin L → ℂ) → ℝ) = fun v ↦ Complex.re (star v ⬝ᵥ v) := by rfl

/-- Evaluation of `mimoNormSq`. -/
@[simp]
theorem mimoNormSq_apply {L : ℕ} (v : Fin L → ℂ) :
    mimoNormSq v = Complex.re (star v ⬝ᵥ v) := by rfl

/-- Expression of `mimoNormSq v` as the sum of squared moduli `∑ l, Complex.normSq (v l)`. -/
theorem mimoNormSq_eq_sum_normSq {L : ℕ} (v : Fin L → ℂ) :
    mimoNormSq v = ∑ l : Fin L, Complex.normSq (v l) := by
  rw [mimoNormSq_apply, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : star (v l) * v l = (Complex.normSq (v l) : ℂ) :=
    (Complex.normSq_eq_conj_mul_self).symm
  rw [Pi.star_apply, hterm, Complex.ofReal_re]

/-- Nonnegativity of `mimoNormSq v`. -/
theorem mimoNormSq_nonneg {L : ℕ} (v : Fin L → ℂ) : 0 ≤ mimoNormSq v :=
  mimoNormSq_eq_sum_normSq v ▸ Finset.sum_nonneg fun l _ ↦ Complex.normSq_nonneg (v l)

/-- Strict positivity of `mimoNormSq v` for nonzero `v : Fin L → ℂ`. -/
theorem mimoNormSq_pos {L : ℕ} {v : Fin L → ℂ} (hv : v ≠ 0) : 0 < mimoNormSq v := by
  rw [mimoNormSq_eq_sum_normSq]
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun l _ ↦ Complex.normSq_nonneg (v l))
    ⟨l₀, Finset.mem_univ l₀, Complex.normSq_pos.mpr hl₀⟩

/-- Interference-plus-noise denominator `∑_{j ≠ u} (x j * v^H R_{j,b} v + σ² * v^H v)` for
user `u`, beamformer `v`, and base station `b` (`p19.tex:674`). -/
noncomputable def mimoDenom {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) (v : Fin L → ℂ) (b : B) : ℝ :=
  ∑ j ∈ Finset.univ.erase u, (x j * mimoQuad (net.R j b) v + net.σsq * mimoNormSq v)

/-- Definitional expansion of `mimoDenom`. -/
theorem mimoDenom_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) : mimoDenom net = fun x u v b ↦
      ∑ j ∈ Finset.univ.erase u, (x j * mimoQuad (net.R j b) v + net.σsq * mimoNormSq v) := by
  rfl

/-- Evaluation of `mimoDenom`. -/
theorem mimoDenom_apply {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) (v : Fin L → ℂ) (b : B) :
    mimoDenom net x u v b =
      ∑ j ∈ Finset.univ.erase u, (x j * mimoQuad (net.R j b) v + net.σsq * mimoNormSq v) := by
  rfl

/-- Strict positivity of `mimoDenom net x u v b` when `2 ≤ Fintype.card U`,
`x ∈ OrthantMonotone.nonnegOrthant U`, and `v ≠ 0`. -/
theorem mimoDenom_pos {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U)
    {x : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U) (u : U)
    {v : Fin L → ℂ} (hv : v ≠ 0) (b : B) : 0 < mimoDenom net x u v b := by
  rw [mimoDenom_apply]
  have hne : (Finset.univ.erase u).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega)
  refine Finset.sum_pos (fun j _ ↦ ?_) hne
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (hx j) (mimoQuad_nonneg (net.R_posDef j b) v))
    (mul_pos net.σsq_pos (mimoNormSq_pos hv))

/-- Evaluation of `mimoDenom` at `x = 0`. -/
theorem mimoDenom_zero {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (u : U) (v : Fin L → ℂ) (b : B) :
    mimoDenom net 0 u v b = ((Fintype.card U - 1 : ℕ) : ℝ) * (net.σsq * mimoNormSq v) := by
  simp [mimoDenom_apply, Finset.card_erase_of_mem (Finset.mem_univ u)]

/-- Uplink SINR `s_u(x, v, b)` of user `u` (`p19.tex:674`). -/
noncomputable def mimoSinr {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) (v : Fin L → ℂ) (b : B) : ℝ :=
  x u * mimoQuad (net.R u b) v / mimoDenom net x u v b

/-- Definitional expansion of `mimoSinr`. -/
theorem mimoSinr_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) :
    mimoSinr net = fun x u v b ↦ x u * mimoQuad (net.R u b) v / mimoDenom net x u v b := by rfl

/-- Evaluation of `mimoSinr`. -/
theorem mimoSinr_apply {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) (v : Fin L → ℂ) (b : B) :
    mimoSinr net x u v b = x u * mimoQuad (net.R u b) v / mimoDenom net x u v b := by rfl

/-- Single-beamformer interference term `γ_u * mimoDenom net x u v b / v^H R_{u,b} v` appearing
in the infimum defining `mimoMap` (`p19.tex:720`). -/
noncomputable def mimoTerm {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) (v : Fin L → ℂ) (b : B) : ℝ :=
  net.γ u * mimoDenom net x u v b / mimoQuad (net.R u b) v

/-- Definitional expansion of `mimoTerm`. -/
theorem mimoTerm_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) : mimoTerm net = fun x u v b ↦
      net.γ u * mimoDenom net x u v b / mimoQuad (net.R u b) v := by rfl

/-- Evaluation of `mimoTerm`. -/
theorem mimoTerm_apply {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) (v : Fin L → ℂ) (b : B) :
    mimoTerm net x u v b = net.γ u * mimoDenom net x u v b / mimoQuad (net.R u b) v := by rfl

/-- Massive MIMO power control interference mapping `f(x)_u` (`eq.int_map_pc`, `p19.tex:720`). -/
noncomputable def mimoMap {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) : ℝ :=
  sInf ((fun vb : (Fin L → ℂ) × B ↦ mimoTerm net x u vb.1 vb.2) ''
    (net.V_u u ×ˢ (net.B_u u : Set B)))

/-- Definitional expansion of `mimoMap`. -/
theorem mimoMap_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) :
    mimoMap net = fun x u ↦ sInf ((fun vb : (Fin L → ℂ) × B ↦
      mimoTerm net x u vb.1 vb.2) '' (net.V_u u ×ˢ (net.B_u u : Set B))) := by rfl

/-- Coordinatewise evaluation of `mimoMap`. -/
theorem mimoMap_apply {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) :
    mimoMap net x u = sInf ((fun vb : (Fin L → ℂ) × B ↦
      mimoTerm net x u vb.1 vb.2) '' (net.V_u u ×ˢ (net.B_u u : Set B))) := by rfl

/-- `Assumption 1` (`assumption.beamformers`, `p19.tex:694–697`): for every user `u` and
nonnegative power vector `x`, the SINR maximizer set `argmax_{(v,b) ∈ V_u × B_u} s_u(x, v, b)`
is nonempty. -/
def MimoArgmaxAssumption {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) : Prop :=
  ∀ u, ∀ x ∈ OrthantMonotone.nonnegOrthant U,
    ∃ v ∈ net.V_u u, ∃ b ∈ net.B_u u,
      ∀ v' ∈ net.V_u u, ∀ b' ∈ net.B_u u,
        mimoSinr net x u v' b' ≤ mimoSinr net x u v b

/-- Definitional expansion of `MimoArgmaxAssumption`. -/
theorem mimoArgmaxAssumption_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) :
    MimoArgmaxAssumption net = (∀ u, ∀ x ∈ OrthantMonotone.nonnegOrthant U,
      ∃ v ∈ net.V_u u, ∃ b ∈ net.B_u u, ∀ v' ∈ net.V_u u, ∀ b' ∈ net.B_u u,
        mimoSinr net x u v' b' ≤ mimoSinr net x u v b) := by rfl

/-- Characterization of `MimoArgmaxAssumption`. -/
@[simp]
theorem mimoArgmaxAssumption_iff {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) :
    MimoArgmaxAssumption net ↔ ∀ u, ∀ x ∈ OrthantMonotone.nonnegOrthant U,
      ∃ v ∈ net.V_u u, ∃ b ∈ net.B_u u, ∀ v' ∈ net.V_u u, ∀ b' ∈ net.B_u u,
        mimoSinr net x u v' b' ≤ mimoSinr net x u v b := Iff.rfl

/-- Feasibility of a power allocation `x` for the MIMO optimization problem (`problem.opt`,
`p19.tex:681–688`). -/
def MimoFeasible {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) : Prop :=
  x ∈ OrthantMonotone.nonnegOrthant U ∧
    ∀ u, net.γ u ≤ sSup ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net x u vb.1 vb.2) ''
      (net.V_u u ×ˢ (net.B_u u : Set B)))

/-- Definitional expansion of `MimoFeasible`. -/
theorem mimoFeasible_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) :
    MimoFeasible net x = (x ∈ OrthantMonotone.nonnegOrthant U ∧ ∀ u, net.γ u ≤ sSup
      ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net x u vb.1 vb.2) ''
        (net.V_u u ×ˢ (net.B_u u : Set B)))) := by rfl

/-- Characterization of `MimoFeasible`. -/
theorem mimoFeasible_iff {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) :
    MimoFeasible net x ↔ x ∈ OrthantMonotone.nonnegOrthant U ∧ ∀ u, net.γ u ≤ sSup
      ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net x u vb.1 vb.2) ''
        (net.V_u u ×ˢ (net.B_u u : Set B))) := Iff.rfl

/-- Optimality of a power allocation `xStar` for the MIMO sum-power minimization problem
(`problem.opt`, `p19.tex:681–688`). -/
def MimoOptimal {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (xStar : U → ℝ) : Prop :=
  MimoFeasible net xStar ∧ ∀ x, MimoFeasible net x → ∑ u, xStar u ≤ ∑ u, x u

/-- Definitional expansion of `MimoOptimal`. -/
theorem mimoOptimal_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (xStar : U → ℝ) :
    MimoOptimal net xStar =
      (MimoFeasible net xStar ∧ ∀ x, MimoFeasible net x → ∑ u, xStar u ≤ ∑ u, x u) := by rfl

/-- Characterization of `MimoOptimal`. -/
@[simp]
theorem mimoOptimal_iff {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (xStar : U → ℝ) :
    MimoOptimal net xStar ↔
      MimoFeasible net xStar ∧ ∀ x, MimoFeasible net x → ∑ u, xStar u ≤ ∑ u, x u := Iff.rfl

end SystemModel

/-! ### 2. Attainment, Constraint Equivalence, and Positive Concavity (`p19.tex:699–729`) -/

section AttainmentAndPC

private lemma convex_nonnegOrthant (ι : Type*) : Convex ℝ (OrthantMonotone.nonnegOrthant ι) :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

private lemma mimoDenom_update {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (x : U → ℝ) (u : U) (t : ℝ) (v : Fin L → ℂ) (b : B) :
    mimoDenom net (Function.update x u t) u v b = mimoDenom net x u v b := by
  rw [mimoDenom_apply, mimoDenom_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma mimoDenom_nonneg {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) {x : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U)
    (u : U) (v : Fin L → ℂ) (b : B) : 0 ≤ mimoDenom net x u v b :=
  mimoDenom_apply net x u v b ▸ Finset.sum_nonneg fun j _ ↦ add_nonneg
    (mul_nonneg (hx j) (mimoQuad_nonneg (net.R_posDef j b) v))
    (mul_nonneg net.σsq_pos.le (mimoNormSq_nonneg v))

private lemma mimoTerm_pos {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U)
    {x : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U) (u : U)
    {v : Fin L → ℂ} (hv : v ∈ net.V_u u) (b : B) : 0 < mimoTerm net x u v b := by
  have hv_ne : v ≠ 0 := fun h0 ↦ net.zero_notMem_V_u u (h0 ▸ hv)
  rw [mimoTerm_apply]
  exact div_pos (mul_pos (net.γ_pos u) (mimoDenom_pos net hU hx u hv_ne b))
    (mimoQuad_pos (net.R_posDef u b) hv_ne)

private lemma mimoTerm_bddBelow {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) {x : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U) (u : U) :
    BddBelow ((fun vb : (Fin L → ℂ) × B ↦ mimoTerm net x u vb.1 vb.2) ''
      (net.V_u u ×ˢ (net.B_u u : Set B))) := by
  refine ⟨0, fun _ ⟨⟨v, b⟩, _, hr⟩ ↦ ?_⟩
  rw [← hr]; dsimp only; rw [mimoTerm_apply]
  exact div_nonneg (mul_nonneg (net.γ_pos u).le (mimoDenom_nonneg net hx u v b))
    (mimoQuad_nonneg (net.R_posDef u b) v)

private lemma mimoSinr_le_iff_le_mimoTerm {U B : Type*} {L : ℕ} [Fintype U] [Fintype B]
    [DecidableEq U] (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U)
    {x : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U) (u : U)
    {v : Fin L → ℂ} (hv : v ∈ net.V_u u) (b : B) :
    (net.γ u ≤ mimoSinr net x u v b ↔ mimoTerm net x u v b ≤ x u) ∧
      (mimoSinr net x u v b ≤ net.γ u ↔ x u ≤ mimoTerm net x u v b) := by
  have hv_ne : v ≠ 0 := fun h0 ↦ net.zero_notMem_V_u u (h0 ▸ hv)
  have hQ := mimoQuad_pos (net.R_posDef u b) hv_ne
  have hD := mimoDenom_pos net hU hx u hv_ne b
  rw [mimoSinr_apply, mimoTerm_apply]
  exact ⟨by rw [le_div_iff₀ hD, div_le_iff₀ hQ], by rw [div_le_iff₀ hD, le_div_iff₀ hQ]⟩

private lemma exists_isGreatest_mimoSinr {U B : Type*} {L : ℕ} [Fintype U] [Fintype B]
    [DecidableEq U] (net : MimoNetwork U B L) (harg : MimoArgmaxAssumption net)
    {x : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U) (u : U) :
    ∃ vStar ∈ net.V_u u, ∃ bStar ∈ net.B_u u,
      IsGreatest ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net x u vb.1 vb.2) ''
        (net.V_u u ×ˢ (net.B_u u : Set B))) (mimoSinr net x u vStar bStar) ∧
      sSup ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net x u vb.1 vb.2) ''
        (net.V_u u ×ˢ (net.B_u u : Set B))) = mimoSinr net x u vStar bStar := by
  obtain ⟨vStar, hvStar, bStar, hbStar, hmax⟩ := harg u x hx
  have hgr : IsGreatest ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net x u vb.1 vb.2) ''
      (net.V_u u ×ˢ (net.B_u u : Set B))) (mimoSinr net x u vStar bStar) :=
    ⟨⟨(vStar, bStar), ⟨hvStar, hbStar⟩, rfl⟩,
      by rintro _ ⟨⟨v, b⟩, ⟨hv, hb⟩, rfl⟩; exact hmax v hv b hb⟩
  exact ⟨vStar, hvStar, bStar, hbStar, hgr, hgr.csSup_eq⟩

/-- **Attainment lemma via `Function.update x u 1`**: under `2 ≤ Fintype.card U` and
`MimoArgmaxAssumption net`, the infimum defining `mimoMap net x u` is attained at some pair
`(vStar, bStar) ∈ net.V_u u × net.B_u u` for every `x ∈ OrthantMonotone.nonnegOrthant U`. -/
theorem exists_isLeast_mimoTerm {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net)
    {x : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U) (u : U) :
    ∃ vStar ∈ net.V_u u, ∃ bStar ∈ net.B_u u,
      IsLeast ((fun vb : (Fin L → ℂ) × B ↦ mimoTerm net x u vb.1 vb.2) ''
        (net.V_u u ×ˢ (net.B_u u : Set B))) (mimoTerm net x u vStar bStar) ∧
      mimoMap net x u = mimoTerm net x u vStar bStar := by
  obtain ⟨vStar, hvStar, bStar, hbStar, hmax⟩ := harg u (Function.update x u 1)
    (OrthantMonotone.update_mem_nonnegOrthant hx u zero_le_one)
  have hleast : IsLeast ((fun vb : (Fin L → ℂ) × B ↦ mimoTerm net x u vb.1 vb.2) ''
      (net.V_u u ×ˢ (net.B_u u : Set B))) (mimoTerm net x u vStar bStar) := by
    refine ⟨⟨(vStar, bStar), ⟨hvStar, hbStar⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨v, b⟩, ⟨hv, hb⟩, rfl⟩
    dsimp only
    have hv_ne : v ≠ 0 := fun h0 ↦ net.zero_notMem_V_u u (h0 ▸ hv)
    have hvStar_ne : vStar ≠ 0 := fun h0 ↦ net.zero_notMem_V_u u (h0 ▸ hvStar)
    have hQv := mimoQuad_pos (net.R_posDef u b) hv_ne
    have hQStar := mimoQuad_pos (net.R_posDef u bStar) hvStar_ne
    have hDv := mimoDenom_pos net hU hx u hv_ne b
    have hDStar := mimoDenom_pos net hU hx u hvStar_ne bStar
    have hsinr := hmax v hv b hb
    rw [mimoSinr_apply, mimoSinr_apply, mimoDenom_update, mimoDenom_update,
      Function.update_self, one_mul, one_mul] at hsinr
    have hmul := (div_le_div_iff₀ hDv hDStar).mp hsinr
    rw [mimoTerm_apply, mimoTerm_apply, div_le_div_iff₀ hQStar hQv]
    calc
      net.γ u * mimoDenom net x u vStar bStar * mimoQuad (net.R u b) v
          = net.γ u * (mimoQuad (net.R u b) v * mimoDenom net x u vStar bStar) := by ring
      _ ≤ net.γ u * (mimoQuad (net.R u bStar) vStar * mimoDenom net x u v b) :=
          mul_le_mul_of_nonneg_left hmul (net.γ_pos u).le
      _ = net.γ u * mimoDenom net x u v b * mimoQuad (net.R u bStar) vStar := by ring
  exact ⟨vStar, hvStar, bStar, hbStar, hleast, by rw [mimoMap_apply]; exact hleast.csInf_eq⟩

/-- Monotonicity of `mimoMap net` on `OrthantMonotone.nonnegOrthant U`. -/
theorem mimoMap_mono {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net)
    {x y : U → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant U)
    (hy : y ∈ OrthantMonotone.nonnegOrthant U) (hxy : x ≤ y) :
    mimoMap net x ≤ mimoMap net y := by
  intro u
  obtain ⟨vStar, hvStar, bStar, hbStar, -, hy_eq⟩ := exists_isLeast_mimoTerm net hU harg hy u
  rw [hy_eq]
  have hQ := mimoQuad_pos (net.R_posDef u bStar) (fun h0 ↦ net.zero_notMem_V_u u (h0 ▸ hvStar))
  have hD_le : mimoDenom net x u vStar bStar ≤ mimoDenom net y u vStar bStar := by
    rw [mimoDenom_apply, mimoDenom_apply]
    exact Finset.sum_le_sum fun j _ ↦ add_le_add
      (mul_le_mul_of_nonneg_right (hxy j) (mimoQuad_nonneg (net.R_posDef j bStar) vStar)) le_rfl
  have hterm_le : mimoTerm net x u vStar bStar ≤ mimoTerm net y u vStar bStar := by
    rw [mimoTerm_apply, mimoTerm_apply]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le (net.γ_pos u).le) hQ.le
  rw [mimoMap_apply]
  exact (csInf_le (mimoTerm_bddBelow net hx u) ⟨(vStar, bStar), ⟨hvStar, hbStar⟩, rfl⟩).trans
    hterm_le

/-- Equivalence between feasibility for `problem.opt` and the fixed-point inequality
`mimoMap net x ≤ x` (`p19.tex:706–720`). -/
theorem mimoFeasible_iff_le {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net)
    (x : U → ℝ) :
    MimoFeasible net x ↔ x ∈ OrthantMonotone.nonnegOrthant U ∧ mimoMap net x ≤ x := by
  rw [mimoFeasible_iff]
  refine and_congr_right fun hx ↦ forall_congr' fun u ↦ ?_
  obtain ⟨v_s, hv_s, b_s, hb_s, hgr_s, hsup_eq⟩ := exists_isGreatest_mimoSinr net harg hx u
  obtain ⟨v_t, hv_t, b_t, hb_t, hleast_t, hinf_eq⟩ := exists_isLeast_mimoTerm net hU harg hx u
  rw [hsup_eq, hinf_eq]
  exact ⟨fun hγ ↦ (hleast_t.2 ⟨(v_s, b_s), ⟨hv_s, hb_s⟩, rfl⟩).trans
      ((mimoSinr_le_iff_le_mimoTerm net hU hx u hv_s b_s).1.mp hγ),
    fun hle ↦ ((mimoSinr_le_iff_le_mimoTerm net hU hx u hv_t b_t).1.mpr hle).trans
      (hgr_s.2 ⟨(v_t, b_t), ⟨hv_t, hb_t⟩, rfl⟩)⟩

/-- **Equality at optimal solutions (`eq.constraint`, `p19.tex:700–705`)**: every solution
`xStar` of `problem.opt` satisfies all SINR constraints with equality. -/
theorem mimoOptimal_eq_target {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net)
    {xStar : U → ℝ} (hopt : MimoOptimal net xStar) :
    ∀ u, sSup ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net xStar u vb.1 vb.2) ''
      (net.V_u u ×ˢ (net.B_u u : Set B))) = net.γ u := by
  obtain ⟨hxStar, hle⟩ := (mimoFeasible_iff_le net hU harg xStar).mp hopt.1
  have hfix : mimoMap net xStar = xStar := by
    ext u₀
    refine le_antisymm (hle u₀) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨vStar, hvStar, bStar, -, -, heq⟩ := exists_isLeast_mimoTerm net hU harg hxStar u₀
    have hmap_nn : 0 ≤ mimoMap net xStar u₀ :=
      heq ▸ (mimoTerm_pos net hU hxStar u₀ hvStar bStar).le
    let x' : U → ℝ := Function.update xStar u₀ (mimoMap net xStar u₀)
    have hx' := OrthantMonotone.update_mem_nonnegOrthant hxStar u₀ hmap_nn
    have hx'_le : x' ≤ xStar := fun u ↦ by
      by_cases hu : u = u₀
      · subst hu; simpa [x'] using hlt.le
      · simp [x', hu]
    have hmap_x' : mimoMap net x' ≤ x' := fun u ↦ by
      have hmono := mimoMap_mono net hU harg hx' hxStar hx'_le u
      by_cases hu : u = u₀
      · subst hu; simpa [x'] using hmono
      · simpa [x', hu] using hmono.trans (hle u)
    have hsum_le := hopt.2 x' ((mimoFeasible_iff_le net hU harg x').mpr ⟨hx', hmap_x'⟩)
    have hsum_lt : ∑ u, x' u < ∑ u, xStar u :=
      Finset.sum_lt_sum (fun u _ ↦ hx'_le u) ⟨u₀, Finset.mem_univ u₀, by simpa [x'] using hlt⟩
    linarith
  intro u
  obtain ⟨v_s, hv_s, b_s, hb_s, _, hsup_eq⟩ := exists_isGreatest_mimoSinr net harg hxStar u
  rw [hsup_eq]
  refine le_antisymm ?_ ((hopt.1.2 u).trans_eq hsup_eq)
  rw [(mimoSinr_le_iff_le_mimoTerm net hU hxStar u hv_s b_s).2, ← congrFun hfix u]
  obtain ⟨v_t, hv_t, b_t, hb_t, hleast_t, hinf_eq⟩ := exists_isLeast_mimoTerm net hU harg hxStar u
  exact hinf_eq ▸ hleast_t.2 ⟨(v_s, b_s), ⟨hv_s, hb_s⟩, rfl⟩

/-- **Equivalent fixed-point formulation (`equivalent.constraint`, `p19.tex:707–710`)**:
satisfying all SINR constraints with equality is equivalent to being a fixed point of
`mimoMap net`. -/
theorem mimoConstraint_eq_iff_fixedPoint {U B : Type*} {L : ℕ} [Fintype U] [Fintype B]
    [DecidableEq U] (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U)
    (harg : MimoArgmaxAssumption net) (xStar : U → ℝ) :
    (xStar ∈ OrthantMonotone.nonnegOrthant U ∧
      ∀ u, sSup ((fun vb : (Fin L → ℂ) × B ↦ mimoSinr net xStar u vb.1 vb.2) ''
        (net.V_u u ×ˢ (net.B_u u : Set B))) = net.γ u) ↔
      xStar ∈ OrthantMonotone.nonnegOrthant U ∧ mimoMap net xStar = xStar := by
  refine and_congr_right fun hxStar ↦ ⟨fun heq ↦ funext fun u ↦ ?_, fun hfix u ↦ ?_⟩
  · obtain ⟨v_s, hv_s, b_s, hb_s, hgr_s, hsup_eq⟩ := exists_isGreatest_mimoSinr net harg hxStar u
    obtain ⟨v_t, hv_t, b_t, hb_t, hleast_t, hinf_eq⟩ :=
      exists_isLeast_mimoTerm net hU harg hxStar u
    have hs_eq : mimoSinr net xStar u v_s b_s = net.γ u := hsup_eq.symm.trans (heq u)
    refine le_antisymm ?_ ?_
    · rw [hinf_eq]
      exact (hleast_t.2 ⟨(v_s, b_s), ⟨hv_s, hb_s⟩, rfl⟩).trans
        ((mimoSinr_le_iff_le_mimoTerm net hU hxStar u hv_s b_s).1.mp hs_eq.ge)
    · rw [hinf_eq, ← (mimoSinr_le_iff_le_mimoTerm net hU hxStar u hv_t b_t).2]
      exact (hgr_s.2 ⟨(v_t, b_t), ⟨hv_t, hb_t⟩, rfl⟩).trans_eq hs_eq
  · obtain ⟨v_s, hv_s, b_s, hb_s, hgr_s, hsup_eq⟩ := exists_isGreatest_mimoSinr net harg hxStar u
    obtain ⟨v_t, hv_t, b_t, hb_t, hleast_t, hinf_eq⟩ :=
      exists_isLeast_mimoTerm net hU harg hxStar u
    have hmap_eq : mimoMap net xStar u = xStar u := congrFun hfix u
    rw [hsup_eq]
    refine le_antisymm ?_ ?_
    · rw [(mimoSinr_le_iff_le_mimoTerm net hU hxStar u hv_s b_s).2, ← hmap_eq, hinf_eq]
      exact hleast_t.2 ⟨(v_s, b_s), ⟨hv_s, hb_s⟩, rfl⟩
    · have h1 : mimoTerm net xStar u v_t b_t ≤ xStar u := hinf_eq ▸ hmap_eq.le
      rw [← (mimoSinr_le_iff_le_mimoTerm net hU hxStar u hv_t b_t).1] at h1
      exact h1.trans (hgr_s.2 ⟨(v_t, b_t), ⟨hv_t, hb_t⟩, rfl⟩)

/-- **Uniform positivity lower bound (`eq.bounded_away`, `p19.tex:724–728`)**: for every
`x ∈ OrthantMonotone.nonnegOrthant U` and user `u`, `0 < mimoMap net 0 u ≤ mimoMap net x u`. -/
theorem mimoMap_ge_zero_apply_pos {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net) :
    ∀ x ∈ OrthantMonotone.nonnegOrthant U, ∀ u,
      0 < mimoMap net 0 u ∧ mimoMap net 0 u ≤ mimoMap net x u := by
  intro x hx u
  have h0 := OrthantMonotone.zero_mem_nonnegOrthant U
  obtain ⟨v0, hv0, _, _, -, heq0⟩ := exists_isLeast_mimoTerm net hU harg h0 u
  exact ⟨heq0 ▸ mimoTerm_pos net hU h0 u hv0 _, mimoMap_mono net hU harg h0 hx hx u⟩

/-- **Positive concavity (`p19.tex:729`)**: under `2 ≤ Fintype.card U` and
`MimoArgmaxAssumption net`, `mimoMap net` is positive concave on
`OrthantMonotone.nonnegOrthant U`. -/
theorem mimoMap_isPositiveConcave {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net) :
    Optimization.IsPositiveConcave (mimoMap net) := by
  refine ⟨fun x hx u ↦ (mimoMap_ge_zero_apply_pos net hU harg x hx u).1.trans_le
      (mimoMap_ge_zero_apply_pos net hU harg x hx u).2,
    fun u ↦ ⟨convex_nonnegOrthant U, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  have hcomb_nn : a • x + b • y ∈ OrthantMonotone.nonnegOrthant U :=
    convex_nonnegOrthant U hx hy ha hb hab
  obtain ⟨vStar, hvStar, bStar, hbStar, -, hcomb_eq⟩ :=
    exists_isLeast_mimoTerm net hU harg hcomb_nn u
  dsimp only
  rw [hcomb_eq]
  have hD_affine : mimoDenom net (a • x + b • y) u vStar bStar =
      a * mimoDenom net x u vStar bStar + b * mimoDenom net y u vStar bStar := by
    rw [mimoDenom_apply, mimoDenom_apply, mimoDenom_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : net.σsq * mimoNormSq vStar = (a + b) * (net.σsq * mimoNormSq vStar) := by
      rw [hab, one_mul]
    nth_rw 1 [h1]; ring
  have hterm_affine : mimoTerm net (a • x + b • y) u vStar bStar =
      a * mimoTerm net x u vStar bStar + b * mimoTerm net y u vStar bStar := by
    rw [mimoTerm_apply, mimoTerm_apply, mimoTerm_apply, hD_affine]; ring
  have hle_x : mimoMap net x u ≤ mimoTerm net x u vStar bStar := mimoMap_apply net x u ▸
    csInf_le (mimoTerm_bddBelow net hx u) ⟨(vStar, bStar), ⟨hvStar, hbStar⟩, rfl⟩
  have hle_y : mimoMap net y u ≤ mimoTerm net y u vStar bStar := mimoMap_apply net y u ▸
    csInf_le (mimoTerm_bddBelow net hy u) ⟨(vStar, bStar), ⟨hvStar, hbStar⟩, rfl⟩
  rw [hterm_affine, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hle_x ha) (mul_le_mul_of_nonneg_left hle_y hb)

/-- Equivalence between optimality for `problem.opt` and being a nonnegative fixed point of
`mimoMap net` (`p19.tex:700–729`). -/
theorem mimoOptimal_iff_fixedPoint {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net)
    (xStar : U → ℝ) :
    MimoOptimal net xStar ↔
      xStar ∈ OrthantMonotone.nonnegOrthant U ∧ mimoMap net xStar = xStar := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hopt
    exact (mimoConstraint_eq_iff_fixedPoint net hU harg xStar).mp
      ⟨hopt.1.1, mimoOptimal_eq_target net hU harg hopt⟩
  · rintro ⟨hxStar, hfix⟩
    refine ⟨(mimoFeasible_iff_le net hU harg xStar).mpr ⟨hxStar, hfix.le⟩, fun x hx ↦ ?_⟩
    have hx_le := (mimoFeasible_iff_le net hU harg x).mp hx
    have hsi := (mimoMap_isPositiveConcave net hU harg).isStandardInterference
    obtain ⟨qStar, hqStar_pos, hqStar_fix, hqStar_min⟩ :=
      hsi.exists_fixedPoint_le_of_subinvariant ⟨x, hx_le.1, hx_le.2⟩
    have hx_eq_q := hsi.fixedPoint_unique hxStar (fun u ↦ (hqStar_pos u).le) hfix hqStar_fix
    exact Finset.sum_le_sum fun u _ ↦ (hx_eq_q ▸ hqStar_min x hx_le.1 hx_le.2) u

end AttainmentAndPC

/-! ### 3. Lemmens–Nussbaum Theorem 5.1.5 Continuous Extension & Compact Continuity
(`p19.tex:729`) -/

section ContinuousExtension

/-- Continuous extension of a positive concave mapping from `Metric.PosOrthant ι` to
`OrthantMonotone.nonnegOrthant ι` (Lemmens–Nussbaum, Theorem 5.1.5, `p19.tex:729`), defined by
taking the monotonically decreasing limit `⨅ ε > 0, f (x + ε • 1) i`. -/
noncomputable def concavePCContinuousExtension {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (i : ι) : ℝ :=
  ⨅ ε : {ε : ℝ // 0 < ε}, f (x + (ε : ℝ) • 1) i

/-- Definitional expansion of `concavePCContinuousExtension`. -/
theorem concavePCContinuousExtension_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    concavePCContinuousExtension f = fun x i ↦
      ⨅ ε : {ε : ℝ // 0 < ε}, f (x + (ε : ℝ) • 1) i := by rfl

/-- Coordinatewise evaluation of `concavePCContinuousExtension`. -/
@[simp]
theorem concavePCContinuousExtension_apply {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (i : ι) :
    concavePCContinuousExtension f x i = ⨅ ε : {ε : ℝ // 0 < ε}, f (x + (ε : ℝ) • 1) i := by rfl

private lemma add_smul_one_mem {ι : Type*} {x : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι) {ε : ℝ} (hε : 0 ≤ ε) :
    x + ε • (1 : ι → ℝ) ∈ OrthantMonotone.nonnegOrthant ι :=
  fun j ↦ add_nonneg (hx j) (mul_nonneg hε zero_le_one)

private lemma tendsto_add_inv_one {ι : Type*} (x : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ x + ((n + 1 : ℝ)⁻¹) • (1 : ι → ℝ)) atTop (𝓝 x) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hinv.smul_const (1 : ι → ℝ))

private lemma concavePCExtension_bddBelow {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    {x : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι) (i : ι) :
    BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ f (x + (ε : ℝ) • 1) i) := by
  have := Fintype.ofFinite ι
  refine ⟨f x i, ?_⟩
  rintro _ ⟨ε, rfl⟩
  exact hf.isStandardInterference.mono (x + (ε : ℝ) • 1) x hx
    (fun _ ↦ le_add_of_nonneg_right (mul_nonneg ε.2.le zero_le_one)) i

private lemma concavePCExtension_le_self_add {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    {x : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι) {ε : ℝ} (hε : 0 < ε) (i : ι) :
    concavePCContinuousExtension f x i ≤ f (x + ε • 1) i :=
  concavePCContinuousExtension_apply f x i ▸
    ciInf_le (concavePCExtension_bddBelow hf hx i) ⟨ε, hε⟩

private lemma le_concavePCExtension {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    {x : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι) (i : ι) :
    f x i ≤ concavePCContinuousExtension f x i := by
  have := Fintype.ofFinite ι
  exact concavePCContinuousExtension_apply f x i ▸ le_ciInf fun ε ↦
    hf.isStandardInterference.mono (x + (ε : ℝ) • 1) x hx
      (fun _ ↦ le_add_of_nonneg_right (mul_nonneg ε.2.le zero_le_one)) i

private lemma tendsto_concavePCExtension_seq {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    {x : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι) (i : ι) :
    Tendsto (fun n : ℕ ↦ f (x + ((n + 1 : ℝ)⁻¹) • 1) i) atTop
      (𝓝 (concavePCContinuousExtension f x i)) := by
  have := Fintype.ofFinite ι
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hex : ∃ ε₀ : {ε : ℝ // 0 < ε},
      f (x + (ε₀ : ℝ) • 1) i < concavePCContinuousExtension f x i + δ := by
    by_contra hno
    push Not at hno
    have hle : concavePCContinuousExtension f x i + δ ≤ concavePCContinuousExtension f x i :=
      concavePCContinuousExtension_apply f x i ▸ le_ciInf hno
    linarith
  obtain ⟨⟨ε₀, hε₀⟩, hlt⟩ := hex
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε₀
  refine ⟨N, fun n hn ↦ ?_⟩
  have hinv_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_le : (n + 1 : ℝ)⁻¹ ≤ ε₀ := by
    have h1 : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact h1.trans (one_div ((N : ℝ) + 1) ▸ hN.le)
  have hhi := hf.isStandardInterference.mono (x + ε₀ • 1) (x + (n + 1 : ℝ)⁻¹ • 1)
    (add_smul_one_mem hx hinv_pos.le)
    (fun j ↦ add_le_add_right (mul_le_mul_of_nonneg_right hinv_le zero_le_one) _) i
  have hlo := concavePCExtension_le_self_add hf hx hinv_pos i
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Lemmens–Nussbaum Theorem 5.1.5 (`p19.tex:729`)**: for any positive concave mapping `f` on
`OrthantMonotone.nonnegOrthant ι`, `concavePCContinuousExtension f` is positive concave and
continuous on the entire closed nonnegative orthant, coincides with `f` on `Metric.PosOrthant ι`,
preserves the `f 0 ≤ ·` positivity lower bound, has the exact same nonnegative fixed points as
`f`, and agrees with `f` on all iterates `f^[n + 1] x₁ = fExt^[n] (f x₁)` from any
`x₁ ∈ OrthantMonotone.nonnegOrthant ι`. -/
theorem concavePCContinuousExtension_properties {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f) :
    let fExt := concavePCContinuousExtension f
    Optimization.IsPositiveConcave fExt ∧
      ContinuousOn fExt (OrthantMonotone.nonnegOrthant ι) ∧
      (∀ x ∈ Metric.PosOrthant ι, fExt x = f x) ∧
      (∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ i, f 0 i ≤ fExt x i) ∧
      (∀ x ∈ OrthantMonotone.nonnegOrthant ι, fExt x = x ↔ f x = x) ∧
      (∀ x₁ ∈ OrthantMonotone.nonnegOrthant ι, ∀ n : ℕ,
        f^[n + 1] x₁ = fExt^[n] (f x₁)) := by
  have := Fintype.ofFinite ι
  have hsi := hf.isStandardInterference
  let fExt := concavePCContinuousExtension f
  have hpos_ext : ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ i, 0 < fExt x i := fun x hx i ↦
    (hf.pos x hx i).trans_le (le_concavePCExtension hf hx i)
  have hconc_ext : ∀ i : ι, ConcaveOn ℝ (OrthantMonotone.nonnegOrthant ι) (fun x ↦ fExt x i) := by
    intro i
    refine ⟨convex_nonnegOrthant ι, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb_nn := convex_nonnegOrthant ι hx hy ha hb hab
    have ht_lhs := ((tendsto_concavePCExtension_seq hf hx i).const_mul a).add
      ((tendsto_concavePCExtension_seq hf hy i).const_mul b)
    have ht_rhs := tendsto_concavePCExtension_seq hf hcomb_nn i
    have hle_n : ∀ n : ℕ, a * f (x + (n + 1 : ℝ)⁻¹ • 1) i + b * f (y + (n + 1 : ℝ)⁻¹ • 1) i ≤
        f ((a • x + b • y) + (n + 1 : ℝ)⁻¹ • 1) i := fun n ↦ by
      have heps : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
      have hcomb_eps : a • (x + (n + 1 : ℝ)⁻¹ • 1) + b • (y + (n + 1 : ℝ)⁻¹ • 1) =
          (a • x + b • y) + (n + 1 : ℝ)⁻¹ • 1 := funext fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        calc a * (x j + (n + 1 : ℝ)⁻¹) + b * (y j + (n + 1 : ℝ)⁻¹)
            = a * x j + b * y j + (a + b) * (n + 1 : ℝ)⁻¹ := by ring
          _ = a * x j + b * y j + (n + 1 : ℝ)⁻¹ := by rw [hab, one_mul]
      have hc := (hf.concaveOn i).2 (add_smul_one_mem hx heps) (add_smul_one_mem hy heps)
        ha hb hab
      rwa [hcomb_eps, smul_eq_mul, smul_eq_mul] at hc
    simpa only [smul_eq_mul] using
      le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hle_n)
  have hfExt_pc : Optimization.IsPositiveConcave fExt := ⟨hpos_ext, hconc_ext⟩
  have hfExt_si := hfExt_pc.isStandardInterference
  have hcont : ContinuousOn fExt (OrthantMonotone.nonnegOrthant ι) := by
    rw [continuousOn_pi]
    intro i x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro δ hδ
    have hupper : ∀ᶠ y in 𝓝[OrthantMonotone.nonnegOrthant ι] x, fExt y i < fExt x i + δ := by
      have hex : ∃ ε : {ε : ℝ // 0 < ε}, f (x + (ε : ℝ) • 1) i < fExt x i + δ := by
        by_contra hno
        push Not at hno
        have hle : fExt x i + δ ≤ fExt x i := by
          dsimp [fExt]; rw [concavePCContinuousExtension_apply]; exact le_ciInf hno
        linarith
      obtain ⟨⟨ε, hε⟩, hlt⟩ := hex
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hε)),
        self_mem_nhdsWithin] with y hy_dist hy_nn
      have hhalf := half_pos hε
      have hy_le : y + (ε / 2) • 1 ≤ x + ε • 1 := fun j ↦ by
        have hdist_j : |y j - x j| < ε / 2 := by
          simpa [Real.dist_eq] using
            (norm_le_pi_norm (y - x) j).trans_lt (dist_eq_norm y x ▸ hy_dist)
        have hj := (abs_sub_lt_iff.mp hdist_j).1
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
      have h1 := concavePCExtension_le_self_add hf hy_nn hhalf i
      have h2 := hsi.mono (x + ε • 1) (y + (ε / 2) • 1) (add_smul_one_mem hy_nn hhalf.le) hy_le i
      exact (h1.trans h2).trans_lt hlt
    have hlower : ∀ᶠ y in 𝓝[OrthantMonotone.nonnegOrthant ι] x, fExt x i - δ < fExt y i := by
      let a := fExt x i
      have ha_pos : 0 < a := hpos_ext x hx i
      let t : ℝ := min (1 / 2 : ℝ) (δ / (2 * (a + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
      have ht_delta : t * a < δ := by
        have hmul : t * (a + 1) ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (by linarith)).trans_eq (by field_simp [(by linarith : a + 1 ≠ 0)])
        nlinarith
      have hcoord : ∀ j : ι, ∀ᶠ y in 𝓝 x, 0 < x j → |y j - x j| < t * x j := fun j ↦ by
        by_cases hxj : 0 < x j
        · exact ((continuous_apply j).continuousAt.tendsto.eventually
            (Metric.ball_mem_nhds (x j) (mul_pos ht_pos hxj))).mono fun y hy _ ↦ by
              simpa [Real.dist_eq] using hy
        · exact Filter.Eventually.of_forall fun _ hpos ↦ absurd hpos hxj
      filter_upwards [nhdsWithin_le_nhds (eventually_all.mpr hcoord), self_mem_nhdsWithin] with
        y hy_nbhd hy_nn
      have h1t_nn : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * (a + 1)))]
      have hle_y : (1 - t) • x ≤ y := fun j ↦ by
        rw [Pi.smul_apply, smul_eq_mul]
        rcases (hx j).eq_or_lt with hxj0 | hxj_pos
        · exact hxj0 ▸ (mul_zero (1 - t)).symm ▸ hy_nn j
        · linarith [(abs_sub_lt_iff.mp (hy_nbhd j hxj_pos)).2]
      have hmono := hfExt_si.mono y ((1 - t) • x) (fun j ↦ mul_nonneg h1t_nn (hx j)) hle_y i
      have h0_mem := OrthantMonotone.zero_mem_nonnegOrthant ι
      have hconc := (hfExt_pc.concaveOn i).2 hx h0_mem h1t_nn ht_pos.le (by ring)
      rw [smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at hconc
      have hlt_a : a - δ < (1 - t) * a + t * fExt 0 i := by
        linarith [mul_nonneg ht_pos.le (hpos_ext 0 h0_mem i).le]
      exact hlt_a.trans_le (hconc.trans hmono)
    filter_upwards [hupper, hlower] with y hyu hyl
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hagree : ∀ x ∈ Metric.PosOrthant ι, fExt x = f x := fun x hx_pos ↦ funext fun i ↦
    tendsto_nhds_unique (tendsto_concavePCExtension_seq hf (fun j ↦ (hx_pos j).le) i)
      (((continuous_apply i).continuousAt.comp (hsi.continuousAt_of_pos hx_pos)).tendsto.comp
        (tendsto_add_inv_one x))
  have hge_zero : ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ i, f 0 i ≤ fExt x i := fun x hx i ↦
    (hsi.mono x 0 (OrthantMonotone.zero_mem_nonnegOrthant ι) hx i).trans
      (le_concavePCExtension hf hx i)
  have hfix_iff : ∀ x ∈ OrthantMonotone.nonnegOrthant ι, fExt x = x ↔ f x = x := fun x hx ↦
    ⟨fun hfx ↦ by rwa [← hagree x (fun i ↦ congrFun hfx i ▸ hpos_ext x hx i)],
      fun hfx ↦ by rwa [hagree x (fun i ↦ congrFun hfx i ▸ hf.pos x hx i)]⟩
  have hiter : ∀ x₁ ∈ OrthantMonotone.nonnegOrthant ι, ∀ n : ℕ,
      f^[n + 1] x₁ = fExt^[n] (f x₁) := by
    intro x₁ hx₁ n
    induction n with
    | zero => simp
    | succ n ih =>
      have hfn1_pos : f^[n + 1] x₁ ∈ Metric.PosOrthant ι := fun i ↦
        Function.iterate_succ_apply' f n x₁ ▸ hf.pos (f^[n] x₁) (hsi.iterate_nonneg hx₁ n) i
      rw [Function.iterate_succ_apply' f (n + 1) x₁,
        Function.iterate_succ_apply' fExt n (f x₁), ← ih]
      exact (hagree (f^[n + 1] x₁) hfn1_pos).symm
  exact ⟨hfExt_pc, hcont, hagree, hge_zero, hfix_iff, hiter⟩

/-- If `f` is already `ContinuousOn` on `OrthantMonotone.nonnegOrthant ι`, then
`concavePCContinuousExtension f` agrees with `f` on the entire `nonnegOrthant ι`. -/
theorem concavePCContinuousExtension_eq_of_continuousOn {ι : Type*} [Finite ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsPositiveConcave f)
    (hf_cont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι)) :
    EqOn (concavePCContinuousExtension f) f (OrthantMonotone.nonnegOrthant ι) := by
  have := Fintype.ofFinite ι
  intro x hx
  ext i
  have hev_mem : ∀ᶠ n : ℕ in atTop,
      x + ((n + 1 : ℝ)⁻¹) • (1 : ι → ℝ) ∈ OrthantMonotone.nonnegOrthant ι :=
    Eventually.of_forall fun n ↦ add_smul_one_mem hx (inv_nonneg.mpr (by positivity))
  have hcont_i := (continuous_apply i).continuousAt.comp_continuousWithinAt (hf_cont x hx)
  exact tendsto_nhds_unique (tendsto_concavePCExtension_seq hf hx i)
    (hcont_i.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_inv_one x) hev_mem))

private lemma continuous_sum_finset {α ι' : Type*} [TopologicalSpace α]
    (s : Finset ι') {g : ι' → α → ℝ} (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous (fun t ↦ ∑ j ∈ s, g j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuous_mimoQuad {L : ℕ} (R : Matrix (Fin L) (Fin L) ℂ) :
    Continuous (mimoQuad R) := by
  have hre : mimoQuad R = fun v ↦
      ∑ l : Fin L, ∑ k : Fin L, Complex.re (star (v l) * (R l k * v k)) := funext fun v ↦ by
    rw [mimoQuad_apply, dotProduct]
    simp only [Complex.re_sum, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  rw [hre]
  exact continuous_sum_finset Finset.univ fun l _ ↦ continuous_sum_finset Finset.univ fun k _ ↦
    Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_apply l)).mul
      (continuous_const.mul (continuous_apply k)))

/-- **Direct continuity under compact beamformers (`p19.tex:729`)**: if every allowed beamformer
set `net.V_u u` is compact, then `mimoMap net` is globally Lipschitz and continuous on
`OrthantMonotone.nonnegOrthant U`. -/
theorem mimoMap_continuousOn_of_compact {U B : Type*} {L : ℕ} [Fintype U] [Fintype B]
    [DecidableEq U] (net : MimoNetwork U B L) (hcomp : ∀ u, IsCompact (net.V_u u)) :
    ContinuousOn (mimoMap net) (OrthantMonotone.nonnegOrthant U) := by
  rw [continuousOn_pi]
  intro u
  by_cases hVne : (net.V_u u).Nonempty
  · let ratio : U → B → (Fin L → ℂ) → ℝ := fun j b v ↦
      net.γ u * mimoQuad (net.R j b) v / mimoQuad (net.R u b) v
    have hratio_cont : ∀ j b, ContinuousOn (ratio j b) (net.V_u u) := fun j b ↦
      (continuous_const.mul (continuous_mimoQuad (net.R j b))).continuousOn.div
        (continuous_mimoQuad (net.R u b)).continuousOn fun v hv ↦
        (mimoQuad_pos (net.R_posDef u b) (fun h0 ↦ net.zero_notMem_V_u u (h0 ▸ hv))).ne'
    have hmax_ex : ∀ j b, ∃ vMax ∈ net.V_u u, IsMaxOn (ratio j b) (net.V_u u) vMax :=
      fun j b ↦ (hcomp u).exists_isMaxOn hVne (hratio_cont j b)
    choose vMax hvMax_mem hvMax_isMax using hmax_ex
    let Mj : U → ℝ := fun j ↦
      (net.B_u u).sup' (net.B_u_nonempty u) fun b ↦ ratio j b (vMax j b)
    let M : ℝ := ∑ j ∈ Finset.univ.erase u, Mj j
    have hratio_nn : ∀ j b v, 0 ≤ ratio j b v := fun j b v ↦
      div_nonneg (mul_nonneg (net.γ_pos u).le (mimoQuad_nonneg (net.R_posDef j b) v))
        (mimoQuad_nonneg (net.R_posDef u b) v)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by
      obtain ⟨b₀, hb₀⟩ := net.B_u_nonempty u
      exact (hratio_nn j b₀ (vMax j b₀)).trans
        (Finset.le_sup' (fun b ↦ ratio j b (vMax j b)) hb₀)
    have hle_diff : ∀ {x y : U → ℝ},
        x ∈ OrthantMonotone.nonnegOrthant U → y ∈ OrthantMonotone.nonnegOrthant U →
          mimoMap net x u - mimoMap net y u ≤ M * ‖x - y‖ := by
      intro x y hx _
      obtain ⟨v₀, hv₀⟩ := hVne
      obtain ⟨b₀, hb₀⟩ := net.B_u_nonempty u
      have hKy_ne : ((fun vb : (Fin L → ℂ) × B ↦ mimoTerm net y u vb.1 vb.2) ''
          (net.V_u u ×ˢ (net.B_u u : Set B))).Nonempty := ⟨_, ⟨(v₀, b₀), ⟨hv₀, hb₀⟩, rfl⟩⟩
      have hinf_le : mimoMap net x u - M * ‖x - y‖ ≤ mimoMap net y u := by
        nth_rw 2 [mimoMap_apply]
        refine le_csInf hKy_ne ?_
        rintro _ ⟨⟨v, b⟩, ⟨hv, hb⟩, rfl⟩
        dsimp only
        have hterm_le_x : mimoMap net x u ≤ mimoTerm net x u v b :=
          mimoMap_apply net x u ▸ csInf_le (mimoTerm_bddBelow net hx u) ⟨(v, b), ⟨hv, hb⟩, rfl⟩
        have hterm_diff : mimoTerm net x u v b - mimoTerm net y u v b =
            ∑ j ∈ Finset.univ.erase u, (x j - y j) * ratio j b v := by
          rw [mimoTerm_apply, mimoTerm_apply, mimoDenom_apply, mimoDenom_apply,
            ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [ratio]; ring
        have hdiff_le : mimoTerm net x u v b - mimoTerm net y u v b ≤ M * ‖x - y‖ := by
          rw [hterm_diff]
          dsimp [M]; rw [mul_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine (mul_le_mul_of_nonneg_right (le_abs_self _) (hratio_nn j b v)).trans
            (mul_le_mul ?_ ?_ (hratio_nn j b v) (norm_nonneg (x - y)))
          · simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
          · exact (hvMax_isMax j b hv).trans
              (Finset.le_sup' (fun b' ↦ ratio j b' (vMax j b')) hb)
        linarith
      linarith
    refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦
      ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
    have hxy := hle_diff hy hx
    have hyx := norm_sub_rev y x ▸ hle_diff hx hy
    rw [Real.dist_eq]
    have hlt : M * ‖y - x‖ < ε := calc
      M * ‖y - x‖ ≤ (M + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_left (dist_eq_norm y x ▸ hdist) (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hlt
  · have hVemp : net.V_u u = ∅ := Set.not_nonempty_iff_eq_empty.mp hVne
    have hconst : (fun x : U → ℝ ↦ mimoMap net x u) = fun _ ↦ (0 : ℝ) :=
      funext fun x ↦ by simp [mimoMap_apply, hVemp]
    exact hconst ▸ continuousOn_const

end ContinuousExtension

/-! ### 4. Convergence Advantages, Contraction Bounds, and Capped Power Control
(`p19.tex:733–761`) -/

section AdvantagesAndCapped

private lemma convergesGeometrically_of_succ_eq {ι : Type*} {f g : (ι → ℝ) → (ι → ℝ)}
    {x₁ xStar : ι → ℝ} {norm : Seminorm ℝ (ι → ℝ)} {c : ℝ} (hc_pos : 0 < c)
    (hconv : ConvergesGeometrically norm (fun n ↦ g^[n] (f x₁)) xStar c)
    (hiter : ∀ n : ℕ, f^[n + 1] x₁ = g^[n] (f x₁)) :
    ConvergesGeometrically norm (fun n ↦ f^[n] x₁) xStar c := by
  obtain ⟨hc_Ico, γ₀, hγ₀_pos, hγ₀⟩ := convergesGeometrically_iff.mp hconv
  let γ : ℝ := max (norm (f x₁ - xStar) / c) (γ₀ / c)
  refine convergesGeometrically_iff.mpr ⟨hc_Ico, γ,
    lt_of_lt_of_le (div_pos hγ₀_pos hc_pos) (le_max_right _ _), fun n hn1 ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hiter m]
  have hcp : 0 ≤ c ^ (m + 1) := pow_nonneg hc_pos.le (m + 1)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simpa [pow_one, div_mul_cancel₀ _ hc_pos.ne'] using
      mul_le_mul_of_nonneg_right (le_max_left (norm (f x₁ - xStar) / c) (γ₀ / c)) hcp
  · have h2 : γ₀ * c ^ m = (γ₀ / c) * c ^ (m + 1) := by
      rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hc_pos.ne']
    exact (hγ₀ m hm_pos).trans (h2 ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) hcp)

private lemma nonlinearSpectralRadius_congrOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : (ι → ℝ) → (ι → ℝ)} (hf : Optimization.IsStandardInterference f)
    (hg : Optimization.IsStandardInterference g)
    (heq : EqOn f g (OrthantMonotone.nonnegOrthant ι)) :
    nonlinearSpectralRadius f = nonlinearSpectralRadius g := by
  have hasym : ∀ x ∈ OrthantMonotone.nonnegOrthant ι, asymptoticMap f x = asymptoticMap g x :=
    fun x hx ↦ tendsto_nhds_unique (tendsto_asymptoticMap hf hx)
      ((tendsto_asymptoticMap hg hx).congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun p hp ↦ by
        have hpx : p • x ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦ mul_nonneg hp.le (hx j)
        dsimp only; rw [heq hpx])
  have heig : asymptoticEigenvalues f = asymptoticEigenvalues g := by
    ext lam; simp only [mem_asymptoticEigenvalues_iff]
    exact ⟨fun ⟨h, x, hx, hn, hf⟩ ↦ ⟨h, x, hx, hn, (hasym x hx).symm.trans hf⟩,
      fun ⟨h, x, hx, hn, hg⟩ ↦ ⟨h, x, hx, hn, (hasym x hx).trans hg⟩⟩
  rw [nonlinearSpectralRadius_def, nonlinearSpectralRadius_def, heig]

/-- **Advantages of the fixed-point characterization (`Remark remark.advantages` (i)–(iv),
`p19.tex:733–741`)**: under `2 ≤ Fintype.card U` and `MimoArgmaxAssumption net`, with
`fExt := concavePCContinuousExtension (mimoMap net)`, (i) `problem.opt` has at most one solution,
(ii) `problem.opt` has a solution iff it is feasible iff `nonlinearSpectralRadius fExt < 1`, and
(iii)–(iv) whenever `MimoOptimal net xStar`, there exists `c ∈ (0, 1)` such that from every
`x₁ ∈ OrthantMonotone.nonnegOrthant U` and in every definite vector norm `norm`,
`(mimoMap net)^[n] x₁` converges to `xStar` both asymptotically and geometrically with factor
`c`. -/
theorem mimo_advantages {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net) :
    let fExt := concavePCContinuousExtension (mimoMap net)
    (∀ x y, MimoOptimal net x → MimoOptimal net y → x = y) ∧
      ((∃ x, MimoOptimal net x) ↔ (∃ x, MimoFeasible net x)) ∧
      ((∃ x, MimoFeasible net x) ↔ nonlinearSpectralRadius fExt < 1) ∧
      (∀ {xStar}, MimoOptimal net xStar →
        ∃ c ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x₁ ∈ OrthantMonotone.nonnegOrthant U,
            ∀ (norm : Seminorm ℝ (U → ℝ)), IsVectorNorm norm →
              Tendsto (fun n ↦ norm ((mimoMap net)^[n] x₁ - xStar)) atTop (𝓝 0) ∧
              ConvergesGeometrically norm (fun n ↦ (mimoMap net)^[n] x₁) xStar c) := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hpc := mimoMap_isPositiveConcave net hU harg
  have hsi := hpc.isStandardInterference
  obtain ⟨hfExt_pc, hfExt_cont, _, _, hfExt_fix_iff, hfExt_iter⟩ :=
    concavePCContinuousExtension_properties hpc
  have hfExt_si := hfExt_pc.isStandardInterference
  have huniq : ∀ x y, MimoOptimal net x → MimoOptimal net y → x = y := fun x y hx hy ↦ by
    have hx' := (mimoOptimal_iff_fixedPoint net hU harg x).mp hx
    have hy' := (mimoOptimal_iff_fixedPoint net hU harg y).mp hy
    exact hsi.fixedPoint_unique hx'.1 hy'.1 hx'.2 hy'.2
  have hopt_feas : (∃ x, MimoOptimal net x) ↔ (∃ x, MimoFeasible net x) :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.1⟩, fun ⟨x, hx⟩ ↦ by
      have hx_le := (mimoFeasible_iff_le net hU harg x).mp hx
      obtain ⟨xStar, hxStar_pos, hxStar_fix, -⟩ :=
        hsi.exists_fixedPoint_le_of_subinvariant ⟨x, hx_le.1, hx_le.2⟩
      exact ⟨xStar, (mimoOptimal_iff_fixedPoint net hU harg xStar).mpr
        ⟨fun u ↦ (hxStar_pos u).le, hxStar_fix⟩⟩⟩
  have hfeas_rho : (∃ x, MimoFeasible net x) ↔
      nonlinearSpectralRadius (concavePCContinuousExtension (mimoMap net)) < 1 := by
    rw [← hopt_feas, ← exists_fixedPoint_iff_nonlinearSpectralRadius_lt_one hfExt_si hfExt_cont]
    exact ⟨fun ⟨x, hx⟩ ↦ let hx' := (mimoOptimal_iff_fixedPoint net hU harg x).mp hx
        ⟨x, hx'.1, (hfExt_fix_iff x hx'.1).mpr hx'.2⟩,
      fun ⟨x, hx_nn, hfix⟩ ↦
        ⟨x, (mimoOptimal_iff_fixedPoint net hU harg x).mpr
          ⟨hx_nn, (hfExt_fix_iff x hx_nn).mp hfix⟩⟩⟩
  refine ⟨huniq, hopt_feas, hfeas_rho, fun {xStar} hopt ↦ ?_⟩
  obtain ⟨hxStar_nn, hfix⟩ := (mimoOptimal_iff_fixedPoint net hU harg xStar).mp hopt
  obtain ⟨c, hc_Ioo, hgeom⟩ := isPositiveConcave_convergesGeometrically hfExt_pc hfExt_cont
    hxStar_nn ((hfExt_fix_iff xStar hxStar_nn).mpr hfix)
  refine ⟨c, hc_Ioo, fun x₁ hx₁ norm hn ↦ ⟨iterate_tendsto_seminorm_of_isFixedPt hsi hxStar_nn
    hfix hx₁ norm, convergesGeometrically_of_succ_eq hc_Ioo.1
      (hgeom (mimoMap net x₁) (fun u ↦ (hpc.pos x₁ hx₁ u).le) norm hn) (hfExt_iter x₁ hx₁)⟩⟩

/-- **Explicit neighborhood contraction bound (`Remark remark.beyond` (iii), `p19.tex:750`)**:
for any optimal allocation `xStar` and any compact neighborhood `U_nb ⊆ Metric.PosOrthant U` of
`xStar` with Thompson diameter `≤ d₀` (`0 < d₀`) and `μ ∈ (0, 1)` satisfying
`μ • mimoMap net x ≤ mimoMap net 0` on `U_nb`, `c := contractionRateFun μ (Real.exp d₀)` lies in
`[ρ(fExt_∞), 1)`, serves as a local Thompson contraction factor of `mimoMap net` on `U_nb`, and
governs global geometric convergence in every definite vector norm (approaching `1 - μ` as
`λ → 1⁺`). -/
theorem mimo_compact_neighborhood_rate {U B : Type*} {L : ℕ} [Fintype U] [Fintype B]
    [DecidableEq U] (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U)
    (harg : MimoArgmaxAssumption net) {xStar : U → ℝ} (hopt : MimoOptimal net xStar)
    {U_nb : Set (U → ℝ)} (hU_comp : IsCompact U_nb) (hU_sub : U_nb ⊆ Metric.PosOrthant U)
    (hU_nhds : U_nb ∈ 𝓝 xStar) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hU_diam : ∀ x ∈ U_nb, ∀ y ∈ U_nb, Metric.thompsonDist x y ≤ d₀)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hμ_bd : ∀ x ∈ U_nb, μ • mimoMap net x ≤ mimoMap net 0) :
    let fExt := concavePCContinuousExtension (mimoMap net)
    let c := contractionRateFun μ (Real.exp d₀)
    c ∈ Set.Ico (nonlinearSpectralRadius fExt) 1 ∧
      IsLocalThompsonContraction (mimoMap net) U_nb c ∧
      (∀ x₁ ∈ OrthantMonotone.nonnegOrthant U,
        ∀ (norm : Seminorm ℝ (U → ℝ)), IsVectorNorm norm →
          ConvergesGeometrically norm (fun n ↦ (mimoMap net)^[n] x₁) xStar c) ∧
      Tendsto (contractionRateFun μ) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (1 - μ)) := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hpc := mimoMap_isPositiveConcave net hU harg
  obtain ⟨hfExt_pc, hfExt_cont, hfExt_agree, hfExt_ge0, hfExt_fix_iff, hfExt_iter⟩ :=
    concavePCContinuousExtension_properties hpc
  obtain ⟨hxStar_nn, hfix⟩ := (mimoOptimal_iff_fixedPoint net hU harg xStar).mp hopt
  have hμ_ext : ∀ x ∈ U_nb, μ • concavePCContinuousExtension (mimoMap net) x ≤
      concavePCContinuousExtension (mimoMap net) 0 := fun x hxU u ↦ by
    have hbd_u := hμ_bd x hxU u
    simp only [Pi.smul_apply, smul_eq_mul] at hbd_u ⊢
    exact (congrFun (hfExt_agree x (hU_sub hxU)) u).symm ▸
      hbd_u.trans (hfExt_ge0 0 (OrthantMonotone.zero_mem_nonnegOrthant U) u)
  obtain ⟨hc_Ico, hcontr_ext, hconv_ext, htend_one⟩ :=
    localContractionFactor_consistency_remark hfExt_pc hfExt_cont hxStar_nn
      ((hfExt_fix_iff xStar hxStar_nn).mpr hfix) hU_comp hU_sub hU_nhds hd₀ hU_diam hμ hμ_ext
  have hc_pos : 0 < contractionRateFun μ (Real.exp d₀) :=
    (sub_pos.mpr hμ.2).trans (contractionRateFun_mem_Ioo hμ (Real.one_lt_exp_iff.mpr hd₀)).1
  have hcontr_f : IsLocalThompsonContraction (mimoMap net) U_nb
      (contractionRateFun μ (Real.exp d₀)) := by
    rw [isLocalThompsonContraction_iff] at hcontr_ext ⊢
    refine ⟨hcontr_ext.1, fun x hx y hy ↦ ?_⟩
    simpa [hfExt_agree x (hU_sub hx), hfExt_agree y (hU_sub hy)] using hcontr_ext.2 x hx y hy
  exact ⟨hc_Ico, hcontr_f, fun x₁ hx₁ norm hn ↦ convergesGeometrically_of_succ_eq hc_pos
    (hconv_ext (mimoMap net x₁) (fun u ↦ (hpc.pos x₁ hx₁ u).le) norm hn) (hfExt_iter x₁ hx₁),
    htend_one⟩

/-- **Unshifted compact-beamformer form (`Remark remark.advantages`,
`Remark remark.beyond` (iii))**: when every beamformer set `net.V_u u` is compact, `mimoMap net`
is continuous on `nonnegOrthant U`, the nonlinear spectral radius condition uses
`nonlinearSpectralRadius (mimoMap net)` directly, and every compact neighborhood
`U_nb ⊆ Metric.PosOrthant U` of an optimal solution `xStar` admits a local contraction factor
`c ∈ [ρ((mimoMap net)_∞), 1)` governing unshifted geometric convergence. -/
theorem mimo_advantages_of_compact {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net)
    (hcomp : ∀ u, IsCompact (net.V_u u)) :
    ContinuousOn (mimoMap net) (OrthantMonotone.nonnegOrthant U) ∧
      ((∃ x, MimoOptimal net x) ↔ (∃ x, MimoFeasible net x)) ∧
      ((∃ x, MimoFeasible net x) ↔ nonlinearSpectralRadius (mimoMap net) < 1) ∧
      (∀ {xStar}, MimoOptimal net xStar → ∀ {U_nb : Set (U → ℝ)},
        IsCompact U_nb → U_nb ⊆ Metric.PosOrthant U → U_nb ∈ 𝓝 xStar →
        ∃ c ∈ Set.Ico (nonlinearSpectralRadius (mimoMap net)) 1,
          IsLocalThompsonContraction (mimoMap net) U_nb c ∧
          ∀ x₁ ∈ OrthantMonotone.nonnegOrthant U,
            ∀ (norm : Seminorm ℝ (U → ℝ)), IsVectorNorm norm →
              Tendsto (fun n ↦ norm ((mimoMap net)^[n] x₁ - xStar)) atTop (𝓝 0) ∧
              ConvergesGeometrically norm (fun n ↦ (mimoMap net)^[n] x₁) xStar c) := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hpc := mimoMap_isPositiveConcave net hU harg
  have hsi := hpc.isStandardInterference
  have hcont := mimoMap_continuousOn_of_compact net hcomp
  have hrad_eq := nonlinearSpectralRadius_congrOn
    (concavePCContinuousExtension_properties hpc).1.isStandardInterference hsi
    (concavePCContinuousExtension_eq_of_continuousOn hpc hcont)
  have hadv := mimo_advantages net hU harg
  refine ⟨hcont, hadv.2.1, by simpa [hrad_eq] using hadv.2.2.1,
    fun {xStar} hopt {U_nb} hU_comp hU_sub hU_nhds ↦ ?_⟩
  obtain ⟨hxStar_nn, hfix⟩ := (mimoOptimal_iff_fixedPoint net hU harg xStar).mp hopt
  obtain ⟨V, hV_sub, hV_open, hxStarV⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨d₀, hd₀, hU_diam, -⟩ :=
    exists_max_thompsonDist_of_compact_open hU_comp hU_sub ⟨V, hV_open, ⟨xStar, hxStarV⟩, hV_sub⟩
  obtain ⟨μ, hμ, hμ_bd⟩ := exists_mu_bounded_away_on_compact hpc hcont hU_comp
    ⟨xStar, hV_sub hxStarV⟩ (fun x hx i ↦ (hU_sub hx i).le)
  obtain ⟨hc_Ico, hcontr, hconv, -⟩ :=
    localContractionFactor_consistency_remark hpc hcont hxStar_nn hfix hU_comp hU_sub hU_nhds
      hd₀ hU_diam hμ hμ_bd
  exact ⟨_, hc_Ico, hcontr, fun x₁ hx₁ norm hn ↦
    ⟨iterate_tendsto_seminorm_of_isFixedPt hsi hxStar_nn hfix hx₁ norm, hconv x₁ hx₁ norm hn⟩⟩

/-- Capped massive MIMO power control mapping `x ↦ (u ↦ min (mimoMap net x u) pBar)`
(`p19.tex:756–761`). -/
noncomputable def mimoCappedMap {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (pBar : ℝ) (x : U → ℝ) (u : U) : ℝ :=
  min (mimoMap net x u) pBar

/-- Definitional expansion of `mimoCappedMap`. -/
theorem mimoCappedMap_def {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (pBar : ℝ) :
    mimoCappedMap net pBar = fun x u ↦ min (mimoMap net x u) pBar := by rfl

/-- Coordinatewise evaluation of `mimoCappedMap`. -/
@[simp]
theorem mimoCappedMap_apply {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (pBar : ℝ) (x : U → ℝ) (u : U) :
    mimoCappedMap net pBar x u = min (mimoMap net x u) pBar := by rfl

/-- **Properties of capped power control (`p19.tex:756–761`)**: for every `0 < pBar`,
`fBar := mimoCappedMap net pBar` is positive concave, satisfies `asymptoticMap fBar x = 0` and
`asymptoticMap fBarExt x = 0` on `nonnegOrthant U`, has `nonlinearSpectralRadius fBar = 0` and
`nonlinearSpectralRadius fBarExt = 0 < 1`, admits a unique nonnegative fixed point
`xStar ∈ PosOrthant U`, and converges geometrically to `xStar` from every `x₁ ∈ nonnegOrthant U`
in every definite vector norm. -/
theorem mimoCappedMap_properties {U B : Type*} {L : ℕ} [Fintype U] [Fintype B] [DecidableEq U]
    (net : MimoNetwork U B L) (hU : 2 ≤ Fintype.card U) (harg : MimoArgmaxAssumption net)
    {pBar : ℝ} (hpBar : 0 < pBar) :
    let fBar := mimoCappedMap net pBar
    let fBarExt := concavePCContinuousExtension fBar
    Optimization.IsPositiveConcave fBar ∧
      (∀ x ∈ OrthantMonotone.nonnegOrthant U,
        asymptoticMap fBar x = 0 ∧ asymptoticMap fBarExt x = 0) ∧
      nonlinearSpectralRadius fBar = 0 ∧
      nonlinearSpectralRadius fBarExt = 0 ∧
      (∃! xStar ∈ OrthantMonotone.nonnegOrthant U, fBar xStar = xStar) ∧
      ∀ xStar ∈ OrthantMonotone.nonnegOrthant U, fBar xStar = xStar →
        xStar ∈ Metric.PosOrthant U ∧
        ∃ c ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x₁ ∈ OrthantMonotone.nonnegOrthant U,
            ∀ (norm : Seminorm ℝ (U → ℝ)), IsVectorNorm norm →
              Tendsto (fun n ↦ norm (fBar^[n] x₁ - xStar)) atTop (𝓝 0) ∧
              ConvergesGeometrically norm (fun n ↦ fBar^[n] x₁) xStar c := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hpc := mimoMap_isPositiveConcave net hU harg
  let fBar := mimoCappedMap net pBar
  have hfBar_pc : Optimization.IsPositiveConcave fBar := by
    refine ⟨fun x hx u ↦ lt_min (hpc.pos x hx u) hpBar,
      fun u ↦ ⟨(hpc.concaveOn u).1, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
    simp only [fBar, mimoCappedMap_apply, smul_eq_mul]
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (mimoMap net x u) pBar) ha)
      (mul_le_mul_of_nonneg_left (min_le_left (mimoMap net y u) pBar) hb)
    have h2 : a * min (mimoMap net x u) pBar + b * min (mimoMap net y u) pBar ≤ pBar :=
      (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans_eq
        (by rw [← add_mul, hab, one_mul])
    exact le_min (h1.trans ((hpc.concaveOn u).2 hx hy ha hb hab)) h2
  have hfBar_si := hfBar_pc.isStandardInterference
  obtain ⟨hfBarExt_pc, hfBarExt_cont, _, _, hfBarExt_fix_iff, hfBarExt_iter⟩ :=
    concavePCContinuousExtension_properties hfBar_pc
  have hfBarExt_si := hfBarExt_pc.isStandardInterference
  have hasym : ∀ x ∈ OrthantMonotone.nonnegOrthant U,
      asymptoticMap fBar x = 0 ∧ asymptoticMap (concavePCContinuousExtension fBar) x = 0 := by
    intro x hx
    refine ⟨asymptoticMap_zero_of_bounded hfBar_si (fun y _ u ↦ min_le_right _ _) hx, ?_⟩
    refine asymptoticMap_zero_of_bounded hfBarExt_si (M := pBar) (fun y hy u ↦ ?_) hx
    rw [concavePCContinuousExtension_apply]
    have hbdd : BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ fBar (y + (ε : ℝ) • 1) u) :=
      ⟨0, by rintro _ ⟨ε, rfl⟩; exact (hfBar_pc.pos _ (add_smul_one_mem hy ε.2.le) u).le⟩
    exact (ciInf_le hbdd ⟨1, zero_lt_one⟩).trans (min_le_right _ _)
  have hrho_zero : ∀ {g : (U → ℝ) → (U → ℝ)},
      (∀ x ∈ OrthantMonotone.nonnegOrthant U, asymptoticMap g x = 0) →
      nonlinearSpectralRadius g = 0 := fun {g} hg ↦ by
    refine le_antisymm ?_ (nonlinearSpectralRadius_nonneg g)
    rw [nonlinearSpectralRadius_def]
    refine Real.sSup_le (fun lam hlam ↦ ?_) le_rfl
    rw [mem_asymptoticEigenvalues_iff] at hlam
    obtain ⟨_, v, hv_nn, hv_ne, hgv⟩ := hlam
    rw [hg v hv_nn] at hgv
    exact ((smul_eq_zero.mp hgv.symm).resolve_right hv_ne).le
  have hrho_bar := hrho_zero fun x hx ↦ (hasym x hx).1
  have hrho_ext := hrho_zero fun x hx ↦ (hasym x hx).2
  obtain ⟨xStar0, hxStar0_pos, hfix0, huniq0, c, hc_Ioo, hconv0⟩ :=
    isPositiveConcave_convergesGeometrically_of_spectralRadius_lt_one hfBarExt_pc hfBarExt_cont
      (hrho_ext ▸ zero_lt_one)
  have hxStar0_nn : xStar0 ∈ OrthantMonotone.nonnegOrthant U := fun u ↦ (hxStar0_pos u).le
  refine ⟨hfBar_pc, hasym, hrho_bar, hrho_ext,
    ⟨xStar0, ⟨hxStar0_nn, (hfBarExt_fix_iff xStar0 hxStar0_nn).mp hfix0⟩, fun y ⟨hy_nn, hy_fix⟩ ↦
      huniq0 y hy_nn ((hfBarExt_fix_iff y hy_nn).mpr hy_fix)⟩, fun xStar hxStar_nn hfix ↦ ?_⟩
  have hx_eq := huniq0 xStar hxStar_nn ((hfBarExt_fix_iff xStar hxStar_nn).mpr hfix)
  subst hx_eq
  exact ⟨hxStar0_pos, c, hc_Ioo, fun x₁ hx₁ norm hn ↦
    ⟨iterate_tendsto_seminorm_of_isFixedPt hfBar_si hxStar0_nn hfix hx₁ norm,
      convergesGeometrically_of_succ_eq hc_Ioo.1
        (hconv0 (fBar x₁) (fun u ↦ (hfBar_pc.pos x₁ hx₁ u).le) norm hn)
        (hfBarExt_iter x₁ hx₁)⟩⟩

end AdvantagesAndCapped

/-! ### 5. Non-Vacuity Witness (`Fin 2` users, `Fin 1` BS, `L = 2`, digital unit sphere) -/

section NonVacuityWitness

/-- Concrete symmetric two-user massive MIMO network (`Fin 2` users, `Fin 1` base station,
`L = 2` antennas) with uncountable digital unit-sphere beamformers `V_u u = sphere 0 1`,
identity channel covariance matrices, `σ² = 1`, and SINR targets `γ_u = 1 / 2`. -/
noncomputable def mimoWitnessNet : MimoNetwork (Fin 2) (Fin 1) 2 where
  B_u := fun _ ↦ {0}
  B_u_nonempty := fun _ ↦ Finset.singleton_nonempty 0
  R := fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  R_posDef := fun _ _ ↦ Matrix.PosDef.one
  V_u := fun _ ↦ Metric.sphere (0 : Fin 2 → ℂ) 1
  zero_notMem_V_u := fun _ h ↦ by simp at h
  σsq := 1
  σsq_pos := zero_lt_one
  γ := fun _ ↦ 1 / 2
  γ_pos := fun _ ↦ by norm_num

/-- Verification of every `MimoNetwork` and convergence property on `mimoWitnessNet`:
`V_u u` is compact and infinite, `MimoArgmaxAssumption mimoWitnessNet` holds,
`mimoMap mimoWitnessNet x i = (x (1 - i) + 1) / 2`, `fun _ ↦ 1` is optimal,
`nonlinearSpectralRadius (mimoMap mimoWitnessNet) = 1 / 2 < 1`, and fixed-point iterates
converge geometrically with factor `1 / 2` in every definite vector norm. -/
theorem mimoWitnessNet_properties :
    (∀ u, IsCompact (mimoWitnessNet.V_u u) ∧ Set.Infinite (mimoWitnessNet.V_u u)) ∧
      MimoArgmaxAssumption mimoWitnessNet ∧
      (∀ x (i : Fin 2), mimoMap mimoWitnessNet x i = (x (1 - i) + 1) / 2) ∧
      MimoOptimal mimoWitnessNet (fun _ ↦ 1) ∧
      nonlinearSpectralRadius (mimoMap mimoWitnessNet) = 1 / 2 ∧
      nonlinearSpectralRadius (mimoMap mimoWitnessNet) < 1 ∧
      (∀ x₁ ∈ OrthantMonotone.nonnegOrthant (Fin 2),
        ∀ (norm : Seminorm ℝ (Fin 2 → ℝ)), IsVectorNorm norm →
          ConvergesGeometrically norm (fun n ↦ (mimoMap mimoWitnessNet)^[n] x₁)
            (fun _ ↦ 1) (1 / 2)) := by
  have hcomp_inf : ∀ u,
      IsCompact (mimoWitnessNet.V_u u) ∧ Set.Infinite (mimoWitnessNet.V_u u) := fun u ↦ by
    refine ⟨isCompact_sphere (0 : Fin 2 → ℂ) 1, ?_⟩
    let seq : ℕ → Fin 2 → ℂ := fun n i ↦
      if i.val = 0 then 1 else Complex.ofReal ((n : ℝ) + 1)⁻¹
    refine Set.infinite_of_injective_forall_mem (f := seq) (fun m n hmn ↦ ?_) (fun n ↦ ?_)
    · have h1 := congrFun hmn 1
      simp only [seq, Fin.val_one, one_ne_zero, ↓reduceIte] at h1
      exact_mod_cast add_right_cancel (inv_injective (congrArg Complex.re h1))
    · rw [mimoWitnessNet, Metric.mem_sphere, dist_zero_right]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
        (by simpa [seq] using norm_le_pi_norm (seq n) 0)
      fin_cases i
      · simp [seq]
      · simp only [seq, one_ne_zero, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)]
        exact inv_le_one_of_one_le₀ (by linarith)
  have hquad_one : ∀ v : Fin 2 → ℂ, mimoQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) v = mimoNormSq v :=
    fun v ↦ by rw [mimoQuad_apply, mimoNormSq_apply, Matrix.one_mulVec]
  have hdenom : ∀ x (i : Fin 2) v b,
      mimoDenom mimoWitnessNet x i v b = (x (1 - i) + 1) * mimoNormSq v := fun x i v b ↦ by
    have herase : Finset.univ.erase i = {1 - i} := by fin_cases i <;> decide
    rw [mimoDenom_apply, herase, Finset.sum_singleton]
    dsimp [mimoWitnessNet]; rw [hquad_one]; ring
  have hsinr : ∀ x (i : Fin 2) {v : Fin 2 → ℂ}, v ≠ 0 → ∀ b,
      mimoSinr mimoWitnessNet x i v b = x i / (x (1 - i) + 1) := fun x i {v} hv b ↦ by
    rw [mimoSinr_apply, hdenom]; dsimp [mimoWitnessNet]; rw [hquad_one]
    exact mul_div_mul_right (x i) (x (1 - i) + 1) (mimoNormSq_pos hv).ne'
  have hterm : ∀ x (i : Fin 2) {v : Fin 2 → ℂ}, v ≠ 0 → ∀ b,
      mimoTerm mimoWitnessNet x i v b = (x (1 - i) + 1) / 2 := fun x i {v} hv b ↦ by
    rw [mimoTerm_apply, hdenom]; dsimp [mimoWitnessNet]
    rw [hquad_one, ← mul_assoc, mul_div_cancel_right₀ _ (mimoNormSq_pos hv).ne']; ring
  let v₀ : Fin 2 → ℂ := fun _ ↦ 1
  have hv₀_mem : ∀ u, v₀ ∈ mimoWitnessNet.V_u u := fun u ↦ by
    rw [mimoWitnessNet, Metric.mem_sphere, dist_zero_right, pi_norm_const, norm_one]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simpa [v₀] using congrFun h 0
  have harg : MimoArgmaxAssumption mimoWitnessNet := fun u x _ ↦
    ⟨v₀, hv₀_mem u, 0, Finset.mem_singleton_self 0, fun v' hv' b' _ ↦ by
      rw [hsinr x u (fun h0 ↦ mimoWitnessNet.zero_notMem_V_u u (h0 ▸ hv')) b',
        hsinr x u hv₀_ne 0]⟩
  have hmap : ∀ x (i : Fin 2), mimoMap mimoWitnessNet x i = (x (1 - i) + 1) / 2 := fun x i ↦ by
    have hS : (fun vb : (Fin 2 → ℂ) × Fin 1 ↦ mimoTerm mimoWitnessNet x i vb.1 vb.2) ''
        (mimoWitnessNet.V_u i ×ˢ (mimoWitnessNet.B_u i : Set (Fin 1))) =
        {(x (1 - i) + 1) / 2} := by
      ext r; constructor
      · rintro ⟨⟨v, b⟩, ⟨hv, _⟩, rfl⟩
        exact hterm x i (fun h0 ↦ mimoWitnessNet.zero_notMem_V_u i (h0 ▸ hv)) b
      · rintro rfl; exact ⟨(v₀, 0), ⟨hv₀_mem i, Finset.mem_singleton_self 0⟩, hterm x i hv₀_ne 0⟩
    rw [mimoMap_apply, hS, csInf_singleton]
  have hopt : MimoOptimal mimoWitnessNet (fun _ ↦ 1) :=
    (mimoOptimal_iff_fixedPoint mimoWitnessNet (by simp) harg (fun _ ↦ 1)).mpr
      ⟨fun _ ↦ zero_le_one, funext fun i ↦ by rw [hmap]; norm_num⟩
  have hasym : ∀ x ∈ OrthantMonotone.nonnegOrthant (Fin 2),
      asymptoticMap (mimoMap mimoWitnessNet) x = fun i ↦ x (1 - i) / 2 := fun x _ ↦
    funext fun i ↦ by
      have hval : ∀ {p : ℝ}, p ≠ 0 →
          p⁻¹ * mimoMap mimoWitnessNet (p • x) i = x (1 - i) / 2 + (2 * p)⁻¹ := fun {p} hp ↦ by
        rw [hmap, Pi.smul_apply, smul_eq_mul]; field_simp [hp]
      rw [asymptoticMap_apply]
      have hbdd : BddBelow (Set.range fun p : {p : ℝ // 0 < p} ↦
          (p : ℝ)⁻¹ * mimoMap mimoWitnessNet ((p : ℝ) • x) i) := by
        refine ⟨x (1 - i) / 2, ?_⟩
        rintro _ ⟨p, rfl⟩; dsimp only; rw [hval p.2.ne']
        linarith [inv_pos.mpr (by linarith [p.2] : 0 < 2 * (p : ℝ))]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf fun p ↦ ?_)
      · have hle := ciInf_le hbdd ⟨ε⁻¹, inv_pos.mpr hε⟩
        dsimp only at hle; rw [hval (inv_pos.mpr hε).ne'] at hle
        have h2 : (2 * ε⁻¹)⁻¹ = ε / 2 := by field_simp [hε.ne']
        linarith
      · rw [hval p.2.ne']; linarith [inv_pos.mpr (by linarith [p.2] : 0 < 2 * (p : ℝ))]
  have hrho : nonlinearSpectralRadius (mimoMap mimoWitnessNet) = 1 / 2 := by
    rw [nonlinearSpectralRadius_def]
    refine IsGreatest.csSup_eq ⟨?_, fun lam hlam ↦ ?_⟩
    · rw [mem_asymptoticEigenvalues_iff]
      refine ⟨by norm_num, fun _ ↦ 1, fun _ ↦ zero_le_one,
        fun h ↦ by simpa using congrFun h 0, ?_⟩
      rw [hasym _ (fun _ ↦ zero_le_one)]; funext i; simp
    · rw [mem_asymptoticEigenvalues_iff] at hlam
      rcases hlam with ⟨-, v, hv_nn, hv_ne, hfv⟩
      rw [hasym v hv_nn] at hfv
      have h0' : v 1 / 2 = lam * v 0 := by simpa using congrFun hfv 0
      have h1' : v 0 / 2 = lam * v 1 := by simpa using congrFun hfv 1
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      have hsum_pos : 0 < v 0 + v 1 := by
        fin_cases i₀
        · exact add_pos_of_pos_of_nonneg ((hv_nn 0).lt_of_ne' hi₀) (hv_nn 1)
        · exact add_pos_of_nonneg_of_pos (hv_nn 0) ((hv_nn 1).lt_of_ne' hi₀)
      have hmul : (lam - 1 / 2) * (v 0 + v 1) = 0 := by linarith
      exact le_of_eq (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum_pos.ne'))
  refine ⟨hcomp_inf, harg, hmap, hopt, hrho, by rw [hrho]; norm_num, fun x₁ _ norm hn ↦ ?_⟩
  obtain ⟨_, _, c₂, hc₂, heq⟩ := hn.exists_norm_equiv
  have hpi_le : ∀ n : ℕ, ‖(mimoMap mimoWitnessNet)^[n] x₁ - fun _ ↦ 1‖ ≤
      ‖x₁ - fun _ ↦ 1‖ * (1 / 2 : ℝ) ^ n := fun n ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))).mpr fun i ↦ by
      induction n generalizing i with
      | zero => rw [Function.iterate_zero_apply, pow_zero, mul_one]; exact norm_le_pi_norm _ i
      | succ n ih =>
        rw [Function.iterate_succ_apply', Pi.sub_apply, hmap, Real.norm_eq_abs]
        have heq1 : ((mimoMap mimoWitnessNet)^[n] x₁ (1 - i) + 1) / 2 - 1 =
            (1 / 2 : ℝ) * ((mimoMap mimoWitnessNet)^[n] x₁ (1 - i) - 1) := by ring
        have ih1 := ih (1 - i)
        simp only [Pi.sub_apply, Real.norm_eq_abs] at ih1
        rw [heq1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact (mul_le_mul_of_nonneg_left ih1 (by norm_num)).trans_eq (by rw [pow_succ']; ring)
  refine convergesGeometrically_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
    c₂ * (‖x₁ - fun _ ↦ 1‖ + 1), mul_pos hc₂ (by positivity), fun n _ ↦ ?_⟩
  refine (heq _).2.trans ((mul_le_mul_of_nonneg_left (hpi_le n) hc₂.le).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hc₂.le

end NonVacuityWitness

end Papers.arxiv_2110_11055
