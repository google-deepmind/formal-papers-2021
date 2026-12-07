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

public import PaperLib.Optimization.MonotoneOperator.OrthantMonotone
public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import PaperLib.Optimization.MonotoneOperator.ConditionalEigenvalue
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Mappings, Nonlinear Spectral Radius, and Weak Perron-Frobenius Theory

Formalization of the standard-interference spectral theory from Section 2 (`p19.tex` lines
177–210) and the linear Perron-Frobenius / similarity invariance tools used in Section 4.2
(`p19.tex` lines 820–835) of Piotrowski and Cavalcante (`arXiv:2110.11055v6`), proved under
standard Lean axioms:

1. **Leung (2004) Positivity Derivation (`Fact` at `p19.tex:179–181`)**:
   - `IsSIWithoutPos`, `IsSIWithoutPos.pos_of_mem_nonnegOrthant`, and
     `IsSIWithoutPos.isStandardInterference`.
2. **Asymptotic Mapping `f_∞` (`Definition` at `p19.tex:187–193`)**:
   - `asymptoticMap` (`x ↦ ⨅ p > 0, p⁻¹ • f (p • x)`), `antitoneOn_scaled_apply`,
     `tendsto_asymptoticMap`, `asymptoticMap_mem_nonnegOrthant`, `asymptoticMap_le_scaled`,
     `asymptoticMap_mono`, `asymptoticMap_smul`, `continuousOn_asymptoticMap`,
     `le_add_asymptoticMap_of_concave`, and `asymptoticMap_zero_of_bounded`.
3. **Nonlinear Spectral Radius & Largest Eigenpair (`Definition def.spec_rad`, `Oshime1992`)**:
   - `asymptoticEigenvalues`, `nonlinearSpectralRadius`, `nonlinearSpectralRadius_nonneg`, and
     `exists_eigenpair_nonlinearSpectralRadius`.
4. **Fixed-Point Existence Characterization (`Fact sr1`, `p19.tex:205–207`)**:
   - `exists_fixedPoint_iff_nonlinearSpectralRadius_lt_one` and `fixedPoint_unique`.
5. **Weak Perron-Frobenius & Diagonal Similarity Invariance**:
   - `exists_nonneg_eigenvector_perronRoot`, `nonlinearSpectralRadius_of_asymptotic_eq_mulVec`,
     and `perronRoot_diag_conj_eq`.
-/

public section

namespace Papers.arxiv_2110_11055

open Filter Set Topology
open scoped BigOperators Matrix

/-! ### 1. Leung (2004) positivity derivation -/

section LeungPositivity

/-- Standard interference mapping without an explicit strict-positivity assumption
(`Definition def.si`, `p19.tex:158–171`): `f` maps the nonnegative orthant into itself, is
monotone on the nonnegative orthant, and is strictly scalable (`f (lam • x) ≪ lam • f x`)
for every `lam > 1`. -/
def IsSIWithoutPos {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) : Prop :=
  (∀ x ∈ OrthantMonotone.nonnegOrthant ι, f x ∈ OrthantMonotone.nonnegOrthant ι) ∧
    (∀ x ∈ OrthantMonotone.nonnegOrthant ι,
      ∀ y ∈ OrthantMonotone.nonnegOrthant ι, x ≤ y → f x ≤ f y) ∧
    (∀ x ∈ OrthantMonotone.nonnegOrthant ι,
      ∀ lam : ℝ, 1 < lam → ∀ i, f (lam • x) i < lam * f x i)

/-- Definitional expansion of `IsSIWithoutPos`. -/
theorem isSIWithoutPos_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    IsSIWithoutPos f =
      ((∀ x ∈ OrthantMonotone.nonnegOrthant ι, f x ∈ OrthantMonotone.nonnegOrthant ι) ∧
        (∀ x ∈ OrthantMonotone.nonnegOrthant ι,
          ∀ y ∈ OrthantMonotone.nonnegOrthant ι, x ≤ y → f x ≤ f y) ∧
        (∀ x ∈ OrthantMonotone.nonnegOrthant ι,
          ∀ lam : ℝ, 1 < lam → ∀ i, f (lam • x) i < lam * f x i)) := by rfl

/-- Characterization of `IsSIWithoutPos` in coordinatewise nonnegativity form. -/
@[simp]
theorem isSIWithoutPos_iff {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    IsSIWithoutPos f ↔
      (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ f x i) ∧
        (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
          ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → x ≤ y → f x ≤ f y) ∧
        (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
          ∀ lam : ℝ, 1 < lam → ∀ i, f (lam • x) i < lam * f x i) := Iff.rfl

/-- **Leung (2004) (`Fact` at `p19.tex:179–181`)**: any mapping satisfying `IsSIWithoutPos`
is automatically strictly positive on the entire nonnegative orthant. -/
theorem IsSIWithoutPos.pos_of_mem_nonnegOrthant {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : IsSIWithoutPos f) {x : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι) (i : ι) :
    0 < f x i := by
  have h0 : (0 : ι → ℝ) ∈ OrthantMonotone.nonnegOrthant ι :=
    OrthantMonotone.zero_mem_nonnegOrthant ι
  have hscal := hf.2.2 0 h0 2 one_lt_two i
  rw [smul_zero] at hscal
  have hf0_pos : 0 < f 0 i := by linarith
  have hmono : f 0 i ≤ f x i := hf.2.1 0 h0 x hx (fun j ↦ hx j) i
  exact hf0_pos.trans_le hmono

/-- Every mapping satisfying `IsSIWithoutPos` on a nonempty finite index type satisfies
`Optimization.IsStandardInterference`. -/
theorem IsSIWithoutPos.isStandardInterference {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : IsSIWithoutPos f) :
    Optimization.IsStandardInterference f := by
  refine ⟨fun q hq i ↦ hf.pos_of_mem_nonnegOrthant hq i, ?_, ?_⟩
  · intro q₁ q₂ hq₂ hle
    have hq₁ : q₁ ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ (hq₂ i).trans (hle i)
    exact hf.2.1 q₂ hq₂ q₁ hq₁ hle
  · intro q c hq hc i
    exact hf.2.2 q hq c hc i

end LeungPositivity

/-! ### 2. Asymptotic mapping `f_∞` -/

section AsymptoticMap

/-- The asymptotic mapping `f_∞` associated with `f` (`p19.tex:187–193`), defined on each
coordinate via the infimum `⨅ p > 0, p⁻¹ * f (p • x) i`. -/
noncomputable def asymptoticMap {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (i : ι) : ℝ :=
  ⨅ p : {p : ℝ // 0 < p}, (p : ℝ)⁻¹ * f ((p : ℝ) • x) i

/-- Definitional expansion of `asymptoticMap`. -/
theorem asymptoticMap_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    asymptoticMap f = fun x i ↦ ⨅ p : {p : ℝ // 0 < p}, (p : ℝ)⁻¹ * f ((p : ℝ) • x) i := by
  rfl

/-- Coordinatewise evaluation of `asymptoticMap`. -/
@[simp]
theorem asymptoticMap_apply {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    asymptoticMap f x i = ⨅ p : {p : ℝ // 0 < p}, (p : ℝ)⁻¹ * f ((p : ℝ) • x) i := by rfl

section SIProps

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For a standard interference function `f` and `x ∈ ℝ^ι_+`, `p ↦ p⁻¹ * f (p • x) i` is
antitone on `(0, ∞)`. -/
theorem antitoneOn_scaled_apply {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {x : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι) (i : ι) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    q⁻¹ * f (q • x) i ≤ p⁻¹ * f (p • x) i := by
  have hq : 0 < q := hp.trans_le hpq
  have hpx : ∀ j, 0 ≤ (p • x) j := fun j ↦ mul_nonneg hp.le (hx j)
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have hsmul := hf.smul_le_of_one_le hpx hqp i
  have heq : (q / p) • (p • x) = q • x := by
    rw [smul_smul, div_mul_cancel₀ _ hp.ne']
  rw [heq, Pi.smul_apply, smul_eq_mul] at hsmul
  have hmul := mul_le_mul_of_nonneg_left hsmul (inv_nonneg.mpr hq.le)
  calc
    q⁻¹ * f (q • x) i ≤ q⁻¹ * (q / p * f (p • x) i) := hmul
    _ = p⁻¹ * f (p • x) i := by field_simp [hq.ne', hp.ne']

/-- The scaled family `p ↦ p⁻¹ • f (p • x)` converges to `asymptoticMap f x` as `p → ∞`. -/
theorem tendsto_asymptoticMap {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {x : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι) :
    Tendsto (fun p : ℝ ↦ p⁻¹ • f (p • x)) atTop (𝓝 (asymptoticMap f x)) := by
  rw [tendsto_pi_nhds]
  intro i
  let g : {p : ℝ // 0 < p} → ℝ := fun p ↦ (p : ℝ)⁻¹ * f ((p : ℝ) • x) i
  have hbdd : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hpx : ∀ j, 0 ≤ ((p : ℝ) • x) j := fun j ↦ mul_nonneg p.2.le (hx j)
    exact mul_nonneg (inv_nonneg.mpr p.2.le) (hf.pos ((p : ℝ) • x) hpx i).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : ∃ p₀ : {p : ℝ // 0 < p}, g p₀ < asymptoticMap f x i + ε := by
    by_contra hno
    push Not at hno
    have hle : asymptoticMap f x i + ε ≤ asymptoticMap f x i := by
      rw [asymptoticMap_apply]
      exact le_csInf ⟨g ⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, rfl⟩
        (by rintro _ ⟨p, rfl⟩; exact hno p)
    linarith
  obtain ⟨p₀, hp₀⟩ := hmem
  refine ⟨p₀.1, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := p₀.2.trans_le hp
  have hlow : asymptoticMap f x i ≤ p⁻¹ * f (p • x) i := by
    rw [asymptoticMap_apply]
    exact ciInf_le hbdd ⟨p, hp_pos⟩
  have hhigh : p⁻¹ * f (p • x) i ≤ g p₀ :=
    antitoneOn_scaled_apply hf hx i p₀.2 hp
  rw [Pi.smul_apply, smul_eq_mul, Real.dist_eq, abs_lt]
  refine ⟨by linarith, by linarith⟩

/-- For any standard interference function `f` and `x ∈ ℝ^ι_+`, `asymptoticMap f x` lies in
`ℝ^ι_+`. -/
theorem asymptoticMap_mem_nonnegOrthant {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {x : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι) :
    asymptoticMap f x ∈ OrthantMonotone.nonnegOrthant ι := by
  intro i
  rw [asymptoticMap_apply]
  refine le_ciInf fun p ↦ ?_
  have hpx : ∀ j, 0 ≤ ((p : ℝ) • x) j := fun j ↦ mul_nonneg p.2.le (hx j)
  exact mul_nonneg (inv_nonneg.mpr p.2.le) (hf.pos ((p : ℝ) • x) hpx i).le

/-- Upper bound `asymptoticMap f x ≤ p⁻¹ • f (p • x)` for every `p > 0`. -/
theorem asymptoticMap_le_scaled {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {x : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι) {p : ℝ} (hp : 0 < p) :
    asymptoticMap f x ≤ p⁻¹ • f (p • x) := by
  intro i
  rw [asymptoticMap_apply, Pi.smul_apply, smul_eq_mul]
  have hbdd : BddBelow
      (Set.range fun q : {q : ℝ // 0 < q} ↦ (q : ℝ)⁻¹ * f ((q : ℝ) • x) i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hqx : ∀ j, 0 ≤ ((q : ℝ) • x) j := fun j ↦ mul_nonneg q.2.le (hx j)
    exact mul_nonneg (inv_nonneg.mpr q.2.le) (hf.pos ((q : ℝ) • x) hqx i).le
  exact ciInf_le hbdd ⟨p, hp⟩

/-- Monotonicity of `asymptoticMap f` on the nonnegative orthant. -/
theorem asymptoticMap_mono {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {x y : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι)
    (_hy : y ∈ OrthantMonotone.nonnegOrthant ι) (hxy : x ≤ y) :
    asymptoticMap f x ≤ asymptoticMap f y := by
  intro i
  rw [asymptoticMap_apply, asymptoticMap_apply]
  refine le_ciInf fun p ↦ ?_
  have hpx_le : p.1 • x ≤ p.1 • y := fun j ↦ mul_le_mul_of_nonneg_left (hxy j) p.2.le
  have hpx_nn : ∀ j, 0 ≤ (p.1 • x) j := fun j ↦ mul_nonneg p.2.le (hx j)
  have hle : (p : ℝ)⁻¹ * f ((p : ℝ) • x) i ≤ (p : ℝ)⁻¹ * f ((p : ℝ) • y) i :=
    mul_le_mul_of_nonneg_left (hf.mono (p.1 • y) (p.1 • x) hpx_nn hpx_le i)
      (inv_nonneg.mpr p.2.le)
  have hbdd : BddBelow
      (Set.range fun q : {q : ℝ // 0 < q} ↦ (q : ℝ)⁻¹ * f ((q : ℝ) • x) i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr q.2.le)
      (hf.pos ((q : ℝ) • x) (fun j ↦ mul_nonneg q.2.le (hx j)) i).le
  exact (ciInf_le hbdd p).trans hle

/-- The asymptotic mapping vanishes at the origin: `asymptoticMap f 0 = 0`. -/
theorem asymptoticMap_zero {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) : asymptoticMap f 0 = 0 := by
  ext i
  refine le_antisymm ?_
    (asymptoticMap_mem_nonnegOrthant hf (OrthantMonotone.zero_mem_nonnegOrthant ι) i)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  simp only [Pi.zero_apply, zero_add]
  have hf0 : 0 < f 0 i := hf.pos 0 (fun _ ↦ le_rfl) i
  let p : ℝ := (f 0 i + 1) / ε
  have hp : 0 < p := div_pos (by linarith) hε
  have hle := asymptoticMap_le_scaled hf (OrthantMonotone.zero_mem_nonnegOrthant ι) hp i
  rw [smul_zero, Pi.smul_apply, smul_eq_mul] at hle
  have hbound : p⁻¹ * f 0 i ≤ ε := by
    dsimp [p]
    rw [inv_div]
    calc
      ε / (f 0 i + 1) * f 0 i = ε * (f 0 i / (f 0 i + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  exact hle.trans hbound

/-- Positive homogeneity of `asymptoticMap f` on the nonnegative orthant:
for `0 ≤ t`, `asymptoticMap f (t • x) = t • asymptoticMap f x`. -/
theorem asymptoticMap_smul {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {x : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι) {t : ℝ} (ht : 0 ≤ t) :
    asymptoticMap f (t • x) = t • asymptoticMap f x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, zero_smul]
    exact asymptoticMap_zero hf
  · have htx : t • x ∈ OrthantMonotone.nonnegOrthant ι :=
      fun j ↦ mul_nonneg ht_pos.le (hx j)
    have h1 : Tendsto (fun p : ℝ ↦ p⁻¹ • f (p • (t • x))) atTop
        (𝓝 (asymptoticMap f (t • x))) :=
      tendsto_asymptoticMap hf htx
    have hmul_top : Tendsto (fun p : ℝ ↦ p * t) atTop atTop :=
      tendsto_id.atTop_mul_const ht_pos
    have h2 : Tendsto (fun p : ℝ ↦ t • ((p * t)⁻¹ • f ((p * t) • x))) atTop
        (𝓝 (t • asymptoticMap f x)) :=
      ((tendsto_asymptoticMap hf hx).comp hmul_top).const_smul t
    have hcongr : (fun p : ℝ ↦ p⁻¹ • f (p • (t • x))) =ᶠ[atTop]
        (fun p : ℝ ↦ t • ((p * t)⁻¹ • f ((p * t) • x))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p _
      rw [smul_smul, smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
    exact tendsto_nhds_unique (h1.congr' hcongr) h2

/-- Continuity of `asymptoticMap f` on the nonnegative orthant (`p19.tex:188`), proved via
upper semicontinuity from `⨅` of continuous scaled maps and lower semicontinuity from
`(1 - δ) • x ≤ y` on a relative neighborhood of `x`. -/
theorem continuousOn_asymptoticMap {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f)
    (hcont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι)) :
    ContinuousOn (asymptoticMap f) (OrthantMonotone.nonnegOrthant ι) := by
  rw [continuousOn_pi]
  intro i x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hupper : ∀ᶠ y in 𝓝[OrthantMonotone.nonnegOrthant ι] x,
      asymptoticMap f y i < asymptoticMap f x i + ε := by
    have htend := (tendsto_pi_nhds.mp (tendsto_asymptoticMap hf hx)) i
    obtain ⟨p, hp⟩ := (htend.eventually (gt_mem_nhds (by linarith :
      asymptoticMap f x i < asymptoticMap f x i + ε))).exists_forall_of_atTop
    let p₀ : ℝ := max p 1
    have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one (le_max_right p 1)
    have hp₀_lt : p₀⁻¹ * f (p₀ • x) i < asymptoticMap f x i + ε := by
      simpa [Pi.smul_apply, smul_eq_mul] using hp p₀ (le_max_left p 1)
    have hsmul_cont : ContinuousWithinAt (fun y : ι → ℝ ↦ p₀ • y)
        (OrthantMonotone.nonnegOrthant ι) x :=
      (continuous_const_smul p₀).continuousWithinAt
    have hsmul_maps : MapsTo (fun y : ι → ℝ ↦ p₀ • y)
        (OrthantMonotone.nonnegOrthant ι) (OrthantMonotone.nonnegOrthant ι) :=
      fun y hy j ↦ mul_nonneg hp₀_pos.le (hy j)
    have hf_cont : ContinuousWithinAt (fun y : ι → ℝ ↦ p₀⁻¹ * f (p₀ • y) i)
        (OrthantMonotone.nonnegOrthant ι) x := by
      have hcomp := (hcont (p₀ • x) (hsmul_maps hx)).comp hsmul_cont hsmul_maps
      exact ((continuous_apply i).continuousAt.comp_continuousWithinAt hcomp).const_mul p₀⁻¹
    have hev_g : ∀ᶠ y in 𝓝[OrthantMonotone.nonnegOrthant ι] x,
        p₀⁻¹ * f (p₀ • y) i < asymptoticMap f x i + ε :=
      hf_cont.tendsto.eventually (gt_mem_nhds hp₀_lt)
    filter_upwards [hev_g, self_mem_nhdsWithin] with y hy_lt hy_nn
    exact (asymptoticMap_le_scaled hf hy_nn hp₀_pos i).trans_lt hy_lt
  have hlower : ∀ᶠ y in 𝓝[OrthantMonotone.nonnegOrthant ι] x,
      asymptoticMap f x i - ε < asymptoticMap f y i := by
    let a : ℝ := asymptoticMap f x i
    have ha_nn : 0 ≤ a := asymptoticMap_mem_nonnegOrthant hf hx i
    let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (a + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : δ * (a + 1) ≤ ε / 2 := by
      have h1 : δ ≤ ε / (2 * (a + 1)) := min_le_right _ _
      calc
        δ * (a + 1) ≤ ε / (2 * (a + 1)) * (a + 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = ε / 2 := by field_simp [(by linarith : a + 1 ≠ 0)]
    have hcoord : ∀ j : ι, ∀ᶠ y in 𝓝 x, 0 < x j → |y j - x j| < δ * x j := by
      intro j
      by_cases hxj : 0 < x j
      · have hev : ∀ᶠ y in 𝓝 x, dist (y j) (x j) < δ * x j :=
          (continuous_apply j).continuousAt.tendsto.eventually
            (Metric.ball_mem_nhds (x j) (mul_pos hδ_pos hxj))
        refine hev.mono fun y hy _ ↦ ?_
        simpa [Real.dist_eq] using hy
      · exact Filter.Eventually.of_forall fun _ hpos ↦ absurd hpos hxj
    have hev_all : ∀ᶠ y in 𝓝 x, ∀ j : ι, 0 < x j → |y j - x j| < δ * x j :=
      eventually_all.mpr hcoord
    filter_upwards [nhdsWithin_le_nhds hev_all, self_mem_nhdsWithin] with y hy_nbhd hy_nn
    have h1δ_nn : 0 ≤ 1 - δ := by linarith
    have hle_y : (1 - δ) • x ≤ y := by
      intro j
      rw [Pi.smul_apply, smul_eq_mul]
      rcases (hx j).eq_or_lt with hxj0 | hxj_pos
      · rw [← hxj0, mul_zero]
        exact hy_nn j
      · have habs := (abs_sub_lt_iff.mp (hy_nbhd j hxj_pos)).2
        linarith
    have h1δ_mem : (1 - δ) • x ∈ OrthantMonotone.nonnegOrthant ι :=
      fun j ↦ mul_nonneg h1δ_nn (hx j)
    have hmono := asymptoticMap_mono hf h1δ_mem hy_nn hle_y i
    rw [asymptoticMap_smul hf hx h1δ_nn, Pi.smul_apply, smul_eq_mul] at hmono
    have hlt_a : a - ε < (1 - δ) * a := by
      have : δ * a < δ * (a + 1) := by linarith
      linarith
    exact hlt_a.trans_le hmono
  filter_upwards [hupper, hlower] with y hyu hyl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- If a standard interference mapping `f` is uniformly bounded above on `ℝ^ι_+`, then its
asymptotic mapping vanishes identically on `ℝ^ι_+`. -/
theorem asymptoticMap_zero_of_bounded {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {M : ℝ}
    (hM : ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ i, f x i ≤ M)
    {x : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι) :
    asymptoticMap f x = 0 := by
  ext i
  refine le_antisymm ?_ (asymptoticMap_mem_nonnegOrthant hf hx i)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  simp only [Pi.zero_apply, zero_add]
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let p : ℝ := M' / ε
  have hp : 0 < p := div_pos hM' hε
  have hpx : p • x ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦ mul_nonneg hp.le (hx j)
  have hle := asymptoticMap_le_scaled hf hx hp i
  rw [Pi.smul_apply, smul_eq_mul] at hle
  have hbound : p⁻¹ * f (p • x) i ≤ ε := by
    calc
      p⁻¹ * f (p • x) i ≤ p⁻¹ * M' :=
        mul_le_mul_of_nonneg_left ((hM (p • x) hpx i).trans (le_max_left M 1))
          (inv_nonneg.mpr hp.le)
      _ = ε := by dsimp [p]; field_simp [hM'.ne', hε.ne']
  exact hle.trans hbound

end SIProps

/-- Superadditivity with the asymptotic mapping for positive concave mappings (`Prop prop.linearc`
prerequisite): `f x + asymptoticMap f w ≤ f (x + w)` for `x, w ∈ ℝ^ι_+`. -/
theorem le_add_asymptoticMap_of_concave {ι : Type*} [Finite ι] {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsPositiveConcave f) {x w : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι)
    (hw : w ∈ OrthantMonotone.nonnegOrthant ι) :
    f x + asymptoticMap f w ≤ f (x + w) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro i
  let _ : Nonempty ι := ⟨i⟩
  have hsi := hf.isStandardInterference
  rw [Pi.add_apply]
  have hbound : ∀ᶠ p : ℝ in atTop,
      (1 - p⁻¹) * f x i + p⁻¹ * f (p • w) i ≤ f (x + w) i := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hp_pos : 0 < p := zero_lt_one.trans hp
    have hinv_pos : 0 < p⁻¹ := inv_pos.mpr hp_pos
    have hinv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    have h1m_nn : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr hinv_lt.le
    let z : ι → ℝ := x + p • w
    have hz : z ∈ OrthantMonotone.nonnegOrthant ι :=
      fun j ↦ add_nonneg (hx j) (mul_nonneg hp_pos.le (hw j))
    have hcomb : (1 - p⁻¹) • x + p⁻¹ • z = x + w := by
      ext j
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hp_pos.ne']
      ring
    have hconc := (hf.concaveOn i).2 hx hz h1m_nn hinv_pos.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have hpw_nn : ∀ j, 0 ≤ (p • w) j := fun j ↦ mul_nonneg hp_pos.le (hw j)
    have hpw_le : p • w ≤ z := fun j ↦ le_add_of_nonneg_left (hx j)
    have hmono : f (p • w) i ≤ f z i := hsi.mono z (p • w) hpw_nn hpw_le i
    have hmul : p⁻¹ * f (p • w) i ≤ p⁻¹ * f z i :=
      mul_le_mul_of_nonneg_left hmono hinv_pos.le
    linarith
  have htend1 : Tendsto (fun p : ℝ ↦ (1 - p⁻¹) * f x i) atTop (𝓝 (f x i)) := by
    have h : Tendsto (fun p : ℝ ↦ ((1 : ℝ) - p⁻¹) * f x i) atTop
        (𝓝 (((1 : ℝ) - 0) * f x i)) :=
      (tendsto_const_nhds.sub tendsto_inv_atTop_zero).mul_const (f x i)
    simpa only [sub_zero, one_mul] using h
  have htend2 : Tendsto (fun p : ℝ ↦ p⁻¹ * f (p • w) i) atTop (𝓝 (asymptoticMap f w i)) := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      (tendsto_pi_nhds.mp (tendsto_asymptoticMap hsi hw)) i
  exact le_of_tendsto (htend1.add htend2) hbound

end AsymptoticMap

/-! ### 3. Nonlinear spectral radius and largest eigenpair -/

section SpectralRadius

/-- The set of nonnegative eigenvalues of `asymptoticMap f` on `ℝ^ι_+ \ {0}`
(`Definition def.spec_rad`, `p19.tex:197–203`). -/
def asymptoticEigenvalues {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) : Set ℝ :=
  {lam : ℝ | 0 ≤ lam ∧
    ∃ x ∈ OrthantMonotone.nonnegOrthant ι, x ≠ 0 ∧ asymptoticMap f x = lam • x}

/-- Definitional expansion of `asymptoticEigenvalues`. -/
theorem asymptoticEigenvalues_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    asymptoticEigenvalues f =
      {lam : ℝ | 0 ≤ lam ∧
        ∃ x ∈ OrthantMonotone.nonnegOrthant ι, x ≠ 0 ∧ asymptoticMap f x = lam • x} := by rfl

/-- Membership characterization for `asymptoticEigenvalues`. -/
@[simp]
theorem mem_asymptoticEigenvalues_iff {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (lam : ℝ) :
    lam ∈ asymptoticEigenvalues f ↔
      0 ≤ lam ∧ ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ asymptoticMap f x = lam • x :=
  Iff.rfl

/-- The nonlinear spectral radius `ρ(f_∞)` of `f` (`Definition def.spec_rad`,
`p19.tex:197–203`). -/
noncomputable def nonlinearSpectralRadius {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) : ℝ :=
  sSup (asymptoticEigenvalues f)

/-- Definitional expansion of `nonlinearSpectralRadius`. -/
theorem nonlinearSpectralRadius_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    nonlinearSpectralRadius f = sSup (asymptoticEigenvalues f) := by rfl

/-- The nonlinear spectral radius is always nonnegative. -/
theorem nonlinearSpectralRadius_nonneg {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) :
    0 ≤ nonlinearSpectralRadius f := by
  rw [nonlinearSpectralRadius_def]
  exact Real.sSup_nonneg fun _ hx ↦ hx.1

section EigenpairProof

private noncomputable def l1NormSeminorm (ι : Type*) [Fintype ι] :
    Seminorm ℝ (ι → ℝ) :=
  Optimization.weightedL1Seminorm (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)

private lemma isMonotoneNorm_l1NormSeminorm {ι : Type*} [Fintype ι] :
    Optimization.IsMonotoneNorm (l1NormSeminorm ι) := by
  rw [Optimization.isMonotoneNorm_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · ext i
    simp only [l1NormSeminorm, Optimization.weightedL1Seminorm_apply, one_mul] at hx
    have hterm : |x i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (x j))).mp hx i
        (Finset.mem_univ i)
    exact abs_eq_zero.mp hterm
  · simp only [l1NormSeminorm, Optimization.weightedL1Seminorm_apply, one_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_of_nonneg (hx i), abs_of_nonneg (hy i)]
    exact hxy i

private lemma l1NormSeminorm_apply_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι) :
    l1NormSeminorm ι x = ∑ i : ι, x i := by
  simp only [l1NormSeminorm, Optimization.weightedL1Seminorm_apply, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

private noncomputable def perturbedAsymptoticMap {ι : Type*}
    (f : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (x : ι → ℝ) : ι → ℝ :=
  asymptoticMap f x + ((m + 1 : ℝ)⁻¹ • fun _ : ι ↦ (1 : ℝ))

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma isStandardInterference_perturbedAsymptoticMap {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) (m : ℕ) :
    Optimization.IsStandardInterference (perturbedAsymptoticMap f m) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq i
    have hnn : 0 ≤ asymptoticMap f q i := asymptoticMap_mem_nonnegOrthant hf hq i
    dsimp [perturbedAsymptoticMap]
    simp only [mul_one]
    linarith
  · intro q₁ q₂ hq₂ hle i
    have hq₁ : q₁ ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦ (hq₂ j).trans (hle j)
    have hmono := asymptoticMap_mono hf hq₂ hq₁ hle i
    dsimp [perturbedAsymptoticMap]
    linarith
  · intro q c hq hc i
    dsimp [perturbedAsymptoticMap]
    simp only [mul_one]
    have hsmul := congrFun (asymptoticMap_smul hf hq (zero_lt_one.trans hc).le) i
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul]
    have hlt : (m + 1 : ℝ)⁻¹ < c * (m + 1 : ℝ)⁻¹ := by
      simpa [one_mul] using mul_lt_mul_of_pos_right hc hm_pos
    linarith

private lemma continuousOn_perturbedAsymptoticMap {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f)
    (hcont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι)) (m : ℕ) :
    ContinuousOn (perturbedAsymptoticMap f m) (OrthantMonotone.nonnegOrthant ι) :=
  (continuousOn_asymptoticMap hf hcont).add continuousOn_const

private lemma exists_approx_eigenpairs {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f)
    (hcont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι)) :
    ∃ (lam : ℕ → ℝ) (v : ℕ → ι → ℝ) (φ : ℕ → ℕ),
      (∀ m, 0 < lam m ∧ (∀ i, 0 < v m i) ∧
        perturbedAsymptoticMap f m (v m) = lam m • v m ∧ l1NormSeminorm ι (v m) = 1) ∧
      StrictMono φ ∧ Tendsto (lam ∘ φ) atTop (𝓝 (nonlinearSpectralRadius f)) ∧
      IsGreatest (asymptoticEigenvalues f) (nonlinearSpectralRadius f) := by
  let n := l1NormSeminorm ι
  have hn := isMonotoneNorm_l1NormSeminorm (ι := ι)
  have hex : ∀ m : ℕ, ∃ p : ℝ × (ι → ℝ),
      0 < p.1 ∧ (∀ i, 0 < p.2 i) ∧
        perturbedAsymptoticMap f m p.2 = p.1 • p.2 ∧ n p.2 = 1 := fun m ↦
    (Optimization.existsUnique_conditional_eigenvalue
      (isStandardInterference_perturbedAsymptoticMap hf m)
      (continuousOn_perturbedAsymptoticMap hf hcont m) hn).exists
  choose p hp using hex
  let lam : ℕ → ℝ := fun m ↦ (p m).1
  let v : ℕ → ι → ℝ := fun m ↦ (p m).2
  have hlam_pos : ∀ m, 0 < lam m := fun m ↦ (hp m).1
  have hv_pos : ∀ m i, 0 < v m i := fun m ↦ (hp m).2.1
  have heig : ∀ m, perturbedAsymptoticMap f m (v m) = lam m • v m := fun m ↦ (hp m).2.2.1
  have hnv : ∀ m, n (v m) = 1 := fun m ↦ (hp m).2.2.2
  let ones : ι → ℝ := fun _ ↦ 1
  have hones_nn : ones ∈ OrthantMonotone.nonnegOrthant ι := fun _ ↦ zero_le_one
  let M : ℝ := n (asymptoticMap f ones) + n ones
  have hlam_le : ∀ m : ℕ, lam m ≤ M := by
    intro m
    have hv_nn : v m ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ (hv_pos m i).le
    have hv_le_ones : v m ≤ ones := fun i ↦ by
      have hsum : ∑ j : ι, v m j = 1 := by
        rw [← l1NormSeminorm_apply_nonneg hv_nn]; exact hnv m
      calc
        v m i ≤ ∑ j : ι, v m j := Finset.single_le_sum (fun j _ ↦ hv_nn j) (Finset.mem_univ i)
        _ = ones i := hsum
    have hT_norm : n (perturbedAsymptoticMap f m (v m)) = lam m := by
      rw [heig m, map_smul_eq_mul, Real.norm_of_nonneg (hlam_pos m).le, hnv m, mul_one]
    have hadd : n (perturbedAsymptoticMap f m (v m)) ≤
        n (asymptoticMap f (v m)) + n ((m + 1 : ℝ)⁻¹ • ones) := by
      dsimp [perturbedAsymptoticMap]
      exact map_add_le_add n _ _
    have hmono : n (asymptoticMap f (v m)) ≤ n (asymptoticMap f ones) :=
      hn.le_of_forall_le (asymptoticMap_mem_nonnegOrthant hf hv_nn)
        (asymptoticMap_mem_nonnegOrthant hf hones_nn)
        (asymptoticMap_mono hf hv_nn hones_nn hv_le_ones)
    have hpert : n ((m + 1 : ℝ)⁻¹ • ones) ≤ n ones := by
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hm_le : (m + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [map_smul_eq_mul, Real.norm_of_nonneg hm_pos.le]
      exact mul_le_of_le_one_left (apply_nonneg n ones) hm_le
    linarith
  let K : Set (ℝ × (ι → ℝ)) :=
    Set.Icc 0 M ×ˢ {x : ι → ℝ | x ∈ OrthantMonotone.nonnegOrthant ι ∧ n x ≤ 1}
  have hK_compact : IsCompact K := isCompact_Icc.prod hn.isCompact_nonneg_unitBall
  have hmem_K : ∀ m : ℕ, (lam m, v m) ∈ K := fun m ↦
    ⟨⟨(hlam_pos m).le, hlam_le m⟩, fun i ↦ (hv_pos m i).le, (hnv m).le⟩
  obtain ⟨⟨lamStar, vStar⟩, hvK, φ, hφ, htend⟩ := hK_compact.tendsto_subseq hmem_K
  have htend_lam : Tendsto (lam ∘ φ) atTop (𝓝 lamStar) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have htend_v : Tendsto (v ∘ φ) atTop (𝓝 vStar) :=
    continuous_snd.continuousAt.tendsto.comp htend
  have hlamStar_nn : 0 ≤ lamStar := hvK.1.1
  have hvStar_nn : vStar ∈ OrthantMonotone.nonnegOrthant ι := hvK.2.1
  have hnvStar : n vStar = 1 := by
    have hn_tend : Tendsto (fun k ↦ n (v (φ k))) atTop (𝓝 (n vStar)) :=
      (Optimization.continuous_seminorm n).continuousAt.tendsto.comp htend_v
    have hconst : (fun k ↦ n (v (φ k))) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hnv (φ k)
    rw [hconst] at hn_tend
    exact tendsto_nhds_unique hn_tend tendsto_const_nhds
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hnvStar
    norm_num at hnvStar
  have heig_star : asymptoticMap f vStar = lamStar • vStar := by
    have hcont_at : ContinuousWithinAt (asymptoticMap f)
        (OrthantMonotone.nonnegOrthant ι) vStar :=
      continuousOn_asymptoticMap hf hcont vStar hvStar_nn
    have h_f_tend : Tendsto (fun k ↦ asymptoticMap f (v (φ k))) atTop
        (𝓝 (asymptoticMap f vStar)) :=
      hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_v
        (Eventually.of_forall fun k i ↦ (hv_pos (φ k) i).le))
    have h_pert_tend : Tendsto (fun k ↦ ((φ k + 1 : ℝ)⁻¹ • ones)) atTop (𝓝 (0 : ι → ℝ)) := by
      have hcast : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hcast
      simpa only [zero_smul] using hinv.smul_const ones
    have h_lhs : Tendsto (fun k ↦ perturbedAsymptoticMap f (φ k) (v (φ k))) atTop
        (𝓝 (asymptoticMap f vStar)) := by
      simpa only [perturbedAsymptoticMap, Nat.cast_add, Nat.cast_one, add_zero] using
        h_f_tend.add h_pert_tend
    have h_rhs : Tendsto (fun k ↦ lam (φ k) • v (φ k)) atTop (𝓝 (lamStar • vStar)) :=
      htend_lam.smul htend_v
    have h_eq : (fun k ↦ perturbedAsymptoticMap f (φ k) (v (φ k))) =
        (fun k ↦ lam (φ k) • v (φ k)) := funext fun k ↦ heig (φ k)
    rw [h_eq] at h_lhs
    exact tendsto_nhds_unique h_lhs h_rhs
  have hmax : ∀ μ ∈ asymptoticEigenvalues f, μ ≤ lamStar := by
    rintro μ ⟨hμ_nn, w, hw_nn, hw_ne, hfw⟩
    have hlt_m : ∀ m : ℕ, μ < lam m := by
      intro m
      let r : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / v m i)
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ w i / v m i)
      have hr_pos : 0 < r := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
        have hj_pos : 0 < w j := (hw_nn j).lt_of_ne' hj
        exact lt_of_lt_of_le (div_pos hj_pos (hv_pos m j))
          (Finset.le_sup' (fun i ↦ w i / v m i) (Finset.mem_univ j))
      have hw_le : w ≤ r • v m := fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul]
        exact (div_le_iff₀ (hv_pos m i)).mp
          (Finset.le_sup' (fun j ↦ w j / v m j) (Finset.mem_univ i))
      have hw_i₀ : w i₀ = r * v m i₀ := (div_eq_iff (hv_pos m i₀).ne').mp hi₀.symm
      have hw_i₀_pos : 0 < w i₀ := by rw [hw_i₀]; exact mul_pos hr_pos (hv_pos m i₀)
      have hrv_nn : r • v m ∈ OrthantMonotone.nonnegOrthant ι :=
        fun i ↦ mul_nonneg hr_pos.le (hv_pos m i).le
      have hmono := asymptoticMap_mono hf hw_nn hrv_nn hw_le i₀
      rw [asymptoticMap_smul hf (fun i ↦ (hv_pos m i).le) hr_pos.le] at hmono
      have hT_i₀ := congrFun (heig m) i₀
      dsimp [perturbedAsymptoticMap] at hT_i₀
      simp only [mul_one] at hT_i₀
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hmul_lt : μ * w i₀ < lam m * w i₀ := by
        calc
          μ * w i₀ = asymptoticMap f w i₀ := by rw [hfw, Pi.smul_apply, smul_eq_mul]
          _ ≤ r * asymptoticMap f (v m) i₀ := by simpa [Pi.smul_apply, smul_eq_mul] using hmono
          _ < r * (asymptoticMap f (v m) i₀ + (m + 1 : ℝ)⁻¹) :=
              mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hm_pos) hr_pos
          _ = r * (lam m * v m i₀) := by rw [hT_i₀]
          _ = lam m * (r * v m i₀) := by ring
          _ = lam m * w i₀ := by rw [← hw_i₀]
      exact lt_of_mul_lt_mul_right hmul_lt hw_i₀_pos.le
    exact ge_of_tendsto htend_lam (Eventually.of_forall fun k ↦ (hlt_m (φ k)).le)
  have hgr : IsGreatest (asymptoticEigenvalues f) lamStar :=
    ⟨⟨hlamStar_nn, vStar, hvStar_nn, hvStar_ne, heig_star⟩, hmax⟩
  have hrho : nonlinearSpectralRadius f = lamStar := by
    rw [nonlinearSpectralRadius_def]
    exact hgr.csSup_eq
  rw [← hrho] at htend_lam hgr
  exact ⟨lam, v, φ, hp, hφ, htend_lam, hgr⟩

/-- **Oshime (1992) / Nussbaum (1986) (`Definition def.spec_rad`, `p19.tex:197–203`)**:
for any continuous standard interference mapping `f` on `ℝ^ι_+`, `nonlinearSpectralRadius f`
is the greatest eigenvalue of `asymptoticMap f` on `ℝ^ι_+ \ {0}`. -/
theorem exists_eigenpair_nonlinearSpectralRadius {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f)
    (hcont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι)) :
    IsGreatest (asymptoticEigenvalues f) (nonlinearSpectralRadius f) := by
  obtain ⟨_, _, _, _, _, _, hgr⟩ := exists_approx_eigenpairs hf hcont
  exact hgr

end EigenpairProof

end SpectralRadius

/-! ### 4. Fixed-point existence characterization (`Fact sr1`) -/

section FixedPointCharacterization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Uniqueness of the nonnegative fixed point of a standard interference mapping (`Fact sr1`,
`p19.tex:206–207`). -/
theorem fixedPoint_unique {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {x y : ι → ℝ}
    (hx : x ∈ OrthantMonotone.nonnegOrthant ι)
    (hy : y ∈ OrthantMonotone.nonnegOrthant ι) (hfx : f x = x) (hfy : f y = y) :
    x = y :=
  hf.fixedPoint_unique hx hy hfx hfy

private noncomputable def scaledMap (f : (ι → ℝ) → (ι → ℝ)) (R : ℝ) (x : ι → ℝ) : ι → ℝ :=
  R⁻¹ • f (R • x)

private lemma isStandardInterference_scaledMap {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f) {R : ℝ} (hR : 0 < R) :
    Optimization.IsStandardInterference (scaledMap f R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq i
    have hRq : ∀ j, 0 ≤ (R • q) j := fun j ↦ mul_nonneg hR.le (hq j)
    dsimp [scaledMap]
    exact mul_pos (inv_pos.mpr hR) (hf.pos (R • q) hRq i)
  · intro q₁ q₂ hq₂ hle i
    have hRq₂ : ∀ j, 0 ≤ (R • q₂) j := fun j ↦ mul_nonneg hR.le (hq₂ j)
    have hRle : R • q₂ ≤ R • q₁ := fun j ↦ mul_le_mul_of_nonneg_left (hle j) hR.le
    dsimp [scaledMap]
    exact mul_le_mul_of_nonneg_left
      (hf.mono (R • q₁) (R • q₂) hRq₂ hRle i) (inv_nonneg.mpr hR.le)
  · intro q c hq hc i
    have hRq : ∀ j, 0 ≤ (R • q) j := fun j ↦ mul_nonneg hR.le (hq j)
    dsimp [scaledMap]
    have hcomm : R • (c • q) = c • (R • q) := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomm]
    have hsc : f (c • (R • q)) i < c * f (R • q) i := hf.scalable (R • q) c hRq hc i
    have hmul := mul_lt_mul_of_pos_left hsc (inv_pos.mpr hR)
    change R⁻¹ * f (c • (R • q)) i < c * (R⁻¹ * f (R • q) i)
    linarith [mul_left_comm R⁻¹ c (f (R • q) i)]

omit [Fintype ι] [Nonempty ι] in
private lemma continuousOn_scaledMap {f : (ι → ℝ) → (ι → ℝ)}
    (hcont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι)) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (scaledMap f R) (OrthantMonotone.nonnegOrthant ι) := by
  have hmaps : MapsTo (fun x : ι → ℝ ↦ R • x)
      (OrthantMonotone.nonnegOrthant ι) (OrthantMonotone.nonnegOrthant ι) :=
    fun x hx j ↦ mul_nonneg hR.le (hx j)
  exact (hcont.comp (continuous_const_smul R).continuousOn hmaps).const_smul R⁻¹

/-- **Fixed-point existence characterization (`Fact sr1`, `p19.tex:205–207`)**: a continuous
standard interference mapping `f` on `ℝ^ι_+` admits a fixed point in `ℝ^ι_+` if and only if
`nonlinearSpectralRadius f < 1`. -/
theorem exists_fixedPoint_iff_nonlinearSpectralRadius_lt_one {f : (ι → ℝ) → (ι → ℝ)}
    (hf : Optimization.IsStandardInterference f)
    (hcont : ContinuousOn f (OrthantMonotone.nonnegOrthant ι)) :
    (∃ x ∈ OrthantMonotone.nonnegOrthant ι, f x = x) ↔ nonlinearSpectralRadius f < 1 := by
  constructor
  · rintro ⟨xStar, hxStar, hfix⟩
    have hxStar_pos : ∀ i, 0 < xStar i := fun i ↦ by
      rw [← congrFun hfix i]; exact hf.pos xStar hxStar i
    obtain ⟨hv_eig, _⟩ := exists_eigenpair_nonlinearSpectralRadius hf hcont
    obtain ⟨_, v, hv_nn, hv_ne, hfv⟩ := hv_eig
    let ρ := nonlinearSpectralRadius f
    let α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i / xStar i)
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ v i / xStar i)
    have hα_pos : 0 < α := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
      exact lt_of_lt_of_le (div_pos ((hv_nn j).lt_of_ne' hj) (hxStar_pos j))
        (Finset.le_sup' (fun i ↦ v i / xStar i) (Finset.mem_univ j))
    have hv_le : v ≤ α • xStar := fun i ↦ by
      rw [Pi.smul_apply, smul_eq_mul]
      exact (div_le_iff₀ (hxStar_pos i)).mp
        (Finset.le_sup' (fun j ↦ v j / xStar j) (Finset.mem_univ i))
    have hv_i₀ : v i₀ = α * xStar i₀ := (div_eq_iff (hxStar_pos i₀).ne').mp hi₀.symm
    have hv_i₀_pos : 0 < v i₀ := by rw [hv_i₀]; exact mul_pos hα_pos (hxStar_pos i₀)
    let p : ℝ := 2 / α
    have hp_pos : 0 < p := div_pos zero_lt_two hα_pos
    have hpα : 1 < p * α := by
      dsimp [p]; rw [div_mul_cancel₀ _ hα_pos.ne']; exact one_lt_two
    have hscaled := asymptoticMap_le_scaled hf hv_nn hp_pos i₀
    have hpv_nn : ∀ j, 0 ≤ (p • v) j := fun j ↦ mul_nonneg hp_pos.le (hv_nn j)
    have hpv_le : p • v ≤ (p * α) • xStar := fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Pi.smul_apply, smul_eq_mul] using hv_le j)
        hp_pos.le
    have hmono := hf.mono ((p * α) • xStar) (p • v) hpv_nn hpv_le i₀
    have hsc := hf.scalable xStar (p * α) hxStar hpα i₀
    rw [congrFun hfix i₀] at hsc
    have hlt : ρ * v i₀ < v i₀ := by
      calc
        ρ * v i₀ = asymptoticMap f v i₀ := by rw [hfv, Pi.smul_apply, smul_eq_mul]
        _ ≤ p⁻¹ * f (p • v) i₀ := by simpa [Pi.smul_apply, smul_eq_mul] using hscaled
        _ ≤ p⁻¹ * f ((p * α) • xStar) i₀ :=
            mul_le_mul_of_nonneg_left hmono (inv_pos.mpr hp_pos).le
        _ < p⁻¹ * ((p * α) * xStar i₀) := mul_lt_mul_of_pos_left hsc (inv_pos.mpr hp_pos)
        _ = α * xStar i₀ := by field_simp [hp_pos.ne']
        _ = v i₀ := hv_i₀.symm
    have hlt' : ρ * v i₀ < 1 * v i₀ := by simpa only [one_mul] using hlt
    exact lt_of_mul_lt_mul_right hlt' hv_i₀_pos.le
  · intro hrho_lt
    by_contra hno_fix
    let n := l1NormSeminorm ι
    have hn := isMonotoneNorm_l1NormSeminorm (ι := ι)
    have hex : ∀ m : ℕ, ∃ p : ℝ × (ι → ℝ),
        0 < p.1 ∧ (∀ i, 0 < p.2 i) ∧
          scaledMap f ((m : ℝ) + 1) p.2 = p.1 • p.2 ∧ n p.2 = 1 := fun m ↦
      (Optimization.existsUnique_conditional_eigenvalue
        (isStandardInterference_scaledMap hf (by positivity : (0 : ℝ) < (m : ℝ) + 1))
        (continuousOn_scaledMap hcont (by positivity : (0 : ℝ) < (m : ℝ) + 1)) hn).exists
    choose p hp using hex
    let lam : ℕ → ℝ := fun m ↦ (p m).1
    let x : ℕ → ι → ℝ := fun m ↦ (p m).2
    have hlam_pos : ∀ m, 0 < lam m := fun m ↦ (hp m).1
    have hx_pos : ∀ m i, 0 < x m i := fun m ↦ (hp m).2.1
    have heig : ∀ m : ℕ, scaledMap f ((m : ℝ) + 1) (x m) = lam m • x m :=
      fun m ↦ (hp m).2.2.1
    have hnx : ∀ m, n (x m) = 1 := fun m ↦ (hp m).2.2.2
    have hlam_gt : ∀ m : ℕ, 1 < lam m := by
      intro m
      by_contra hle
      push Not at hle
      let R : ℝ := (m : ℝ) + 1
      have hR : 0 < R := by positivity
      let q : ι → ℝ := R • x m
      have hq_nn : q ∈ OrthantMonotone.nonnegOrthant ι :=
        fun i ↦ mul_nonneg hR.le (hx_pos m i).le
      have hfq : f q ≤ q := by
        have h1 := congrArg (fun z : ι → ℝ ↦ R • z) (heig m)
        dsimp [scaledMap] at h1
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at h1
        intro i
        have h1i := congrFun h1 i
        simp only [q, Pi.smul_apply, smul_eq_mul] at h1i ⊢
        rw [h1i]
        calc
          R * (lam m * x m i) = lam m * (R * x m i) := by ring
          _ ≤ 1 * (R * x m i) :=
              mul_le_mul_of_nonneg_right hle (mul_nonneg hR.le (hx_pos m i).le)
          _ = R * x m i := one_mul _
      obtain ⟨xStar, hxStar_pos, hfix, -⟩ :=
        hf.exists_fixedPoint_le_of_subinvariant ⟨q, hq_nn, hfq⟩
      exact hno_fix ⟨xStar, fun i ↦ (hxStar_pos i).le, hfix⟩
    have hmem_ball : ∀ m : ℕ,
        x m ∈ {z : ι → ℝ | z ∈ OrthantMonotone.nonnegOrthant ι ∧ n z ≤ 1} :=
      fun m ↦ ⟨fun i ↦ (hx_pos m i).le, (hnx m).le⟩
    obtain ⟨xStar, hxStar_ball, φ, hφ, htend_x⟩ :=
      hn.isCompact_nonneg_unitBall.tendsto_subseq hmem_ball
    have hxStar_nn : xStar ∈ OrthantMonotone.nonnegOrthant ι := hxStar_ball.1
    have hnxStar : n xStar = 1 := by
      have hn_tend : Tendsto (fun k ↦ n (x (φ k))) atTop (𝓝 (n xStar)) :=
        (Optimization.continuous_seminorm n).continuousAt.tendsto.comp htend_x
      have hconst : (fun k ↦ n (x (φ k))) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hnx (φ k)
      rw [hconst] at hn_tend
      exact tendsto_nhds_unique hn_tend tendsto_const_nhds
    have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hnxStar
      norm_num at hnxStar
    have hxStar_le_asym : xStar ≤ asymptoticMap f xStar := by
      intro i
      rw [asymptoticMap_apply]
      refine le_ciInf fun q ↦ ?_
      have hq_pos : 0 < (q : ℝ) := q.2
      have hev_le : ∀ᶠ k : ℕ in atTop,
          x (φ k) i ≤ (q : ℝ)⁻¹ * f ((q : ℝ) • x (φ k)) i := by
        have hcast : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
        filter_upwards [hcast.eventually (eventually_ge_atTop (q : ℝ))] with k hk
        have hx_nn_k : x (φ k) ∈ OrthantMonotone.nonnegOrthant ι :=
          fun j ↦ (hx_pos (φ k) j).le
        have hstep1 : x (φ k) i ≤ lam (φ k) * x (φ k) i :=
          le_mul_of_one_le_left (hx_pos (φ k) i).le (hlam_gt (φ k)).le
        have hstep2 : lam (φ k) * x (φ k) i =
            ((φ k : ℝ) + 1)⁻¹ * f (((φ k : ℝ) + 1) • x (φ k)) i := by
          have h := congrFun (heig (φ k)) i
          dsimp [scaledMap] at h
          simpa [Pi.smul_apply, smul_eq_mul] using h.symm
        have hstep3 := antitoneOn_scaled_apply hf hx_nn_k i hq_pos hk
        exact hstep1.trans (hstep2.trans_le hstep3)
      have htend_lhs : Tendsto (fun k ↦ x (φ k) i) atTop (𝓝 (xStar i)) :=
        (continuous_apply i).continuousAt.tendsto.comp htend_x
      have hsmul_maps : MapsTo (fun y : ι → ℝ ↦ (q : ℝ) • y)
          (OrthantMonotone.nonnegOrthant ι) (OrthantMonotone.nonnegOrthant ι) :=
        fun y hy j ↦ mul_nonneg hq_pos.le (hy j)
      have hcont_g : ContinuousWithinAt (fun y : ι → ℝ ↦ (q : ℝ)⁻¹ * f ((q : ℝ) • y) i)
          (OrthantMonotone.nonnegOrthant ι) xStar := by
        have hcomp := (hcont ((q : ℝ) • xStar) (hsmul_maps hxStar_nn)).comp
          (continuous_const_smul (q : ℝ)).continuousWithinAt hsmul_maps
        exact ((continuous_apply i).continuousAt.comp_continuousWithinAt hcomp).const_mul _
      have htend_rhs : Tendsto (fun k ↦ (q : ℝ)⁻¹ * f ((q : ℝ) • x (φ k)) i) atTop
          (𝓝 ((q : ℝ)⁻¹ * f ((q : ℝ) • xStar) i)) :=
        hcont_g.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_x
          (Eventually.of_forall fun k j ↦ (hx_pos (φ k) j).le))
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_le
    obtain ⟨lam', v', ψ, hp', _, htend_lam', _⟩ := exists_approx_eigenpairs hf hcont
    have hge_one : ∀ k : ℕ, 1 < lam' (ψ k) := by
      intro k
      let m := ψ k
      have hlam'_pos := (hp' m).1
      have hv'_pos := (hp' m).2.1
      have heig' := (hp' m).2.2.1
      let r : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ xStar i / v' m i)
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ xStar i / v' m i)
      have hr_pos : 0 < r := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hxStar_ne
        exact lt_of_lt_of_le (div_pos ((hxStar_nn j).lt_of_ne' hj) (hv'_pos j))
          (Finset.le_sup' (fun i ↦ xStar i / v' m i) (Finset.mem_univ j))
      have hxStar_le : xStar ≤ r • v' m := fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul]
        exact (div_le_iff₀ (hv'_pos i)).mp
          (Finset.le_sup' (fun j ↦ xStar j / v' m j) (Finset.mem_univ i))
      have hx_i₀ : xStar i₀ = r * v' m i₀ := (div_eq_iff (hv'_pos i₀).ne').mp hi₀.symm
      have hx_i₀_pos : 0 < xStar i₀ := by rw [hx_i₀]; exact mul_pos hr_pos (hv'_pos i₀)
      have hrv_nn : r • v' m ∈ OrthantMonotone.nonnegOrthant ι :=
        fun i ↦ mul_nonneg hr_pos.le (hv'_pos i).le
      have hmono := asymptoticMap_mono hf hxStar_nn hrv_nn hxStar_le i₀
      rw [asymptoticMap_smul hf (fun i ↦ (hv'_pos i).le) hr_pos.le] at hmono
      have hT_i₀ := congrFun heig' i₀
      dsimp [perturbedAsymptoticMap] at hT_i₀
      simp only [mul_one] at hT_i₀
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hmul_lt : 1 * xStar i₀ < lam' m * xStar i₀ := by
        calc
          1 * xStar i₀ = xStar i₀ := one_mul _
          _ ≤ asymptoticMap f xStar i₀ := hxStar_le_asym i₀
          _ ≤ r * asymptoticMap f (v' m) i₀ := by simpa [Pi.smul_apply, smul_eq_mul] using hmono
          _ < r * (asymptoticMap f (v' m) i₀ + (m + 1 : ℝ)⁻¹) :=
              mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hm_pos) hr_pos
          _ = r * (lam' m * v' m i₀) := by rw [hT_i₀]
          _ = lam' m * (r * v' m i₀) := by ring
          _ = lam' m * xStar i₀ := by rw [← hx_i₀]
      exact lt_of_mul_lt_mul_right hmul_lt hx_i₀_pos.le
    have hone_le : 1 ≤ nonlinearSpectralRadius f :=
      ge_of_tendsto htend_lam' (Eventually.of_forall fun k ↦ (hge_one k).le)
    linarith

end FixedPointCharacterization

/-! ### 5. Weak Perron-Frobenius and diagonal similarity invariance -/

section PerronFrobeniusWeak

private lemma continuous_sum_finset {α ι' : Type*} [TopologicalSpace α]
    (s : Finset ι') {g : ι' → α → ℝ} (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous (fun t ↦ ∑ j ∈ s, g j t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_finset {α ι' : Type*} {l : Filter α}
    (s : Finset ι') {g : ι' → α → ℝ} {L : ι' → ℝ}
    (hg : ∀ j ∈ s, Tendsto (g j) l (𝓝 (L j))) :
    Tendsto (fun k ↦ ∑ j ∈ s, g j k) l (𝓝 (∑ j ∈ s, L j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma matrix_map_ofReal_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma matrix_map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← matrix_map_ofReal_mul]

private lemma pow_entry_nonneg_and_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j ∧ (A ^ k) i j ≤ (B ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l).1 (hA l j), ?_⟩
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul (ih i l).2 (hAB l j) (hA l j) ((ih i l).1.trans (ih i l).2)

private lemma continuous_pow_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M J : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    Continuous (fun t : ℝ ↦ ((M + t • J) ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero]
    exact continuous_const
  | succ k ih =>
    simp_rw [pow_succ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine continuous_sum_finset Finset.univ fun l _ ↦ ?_
    exact (ih i l).mul (continuous_const.add (continuous_id.mul continuous_const))

/-- **Weak Perron-Frobenius theorem**: every entrywise nonnegative real square matrix `M` on a
nonempty finite index type admits a nonzero nonnegative eigenvector for `Matrix.perronRoot M`.
-/
theorem exists_nonneg_eigenvector_perronRoot {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∃ v ∈ OrthantMonotone.nonnegOrthant ι, v ≠ 0 ∧ M *ᵥ v = Matrix.perronRoot M • v := by
  classical
  let J : Matrix ι ι ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let eps : ℕ → ℝ := fun m ↦ (m + 1 : ℝ)⁻¹
  let Mseq : ℕ → Matrix ι ι ℝ := fun m ↦ M + eps m • J
  have hMseq_pos : ∀ m i j, 0 < Mseq m i j := fun m i j ↦ by
    have heps : 0 < eps m := inv_pos.mpr (by positivity)
    change 0 < M i j + eps m * 1
    linarith [hM i j]
  have hMseq_nn : ∀ m i j, 0 ≤ Mseq m i j := fun m i j ↦ (hMseq_pos m i j).le
  have hex : ∀ m : ℕ, ∃ p : ℝ × (ι → ℝ),
      0 < p.1 ∧ (∀ i, 0 < p.2 i) ∧ Mseq m *ᵥ p.2 = p.1 • p.2 ∧ l1NormSeminorm ι p.2 = 1 := by
    intro m
    obtain ⟨r, hr, u, hu, hMu⟩ := Matrix.exists_mulVec_eq_smul_of_pos (hMseq_pos m)
    let s : ℝ := ∑ i : ι, u i
    have hs : 0 < s := Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty
    let w : ι → ℝ := s⁻¹ • u
    have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (inv_pos.mpr hs) (hu i)
    have hw_eig : Mseq m *ᵥ w = r • w := by
      dsimp [w]
      rw [Matrix.mulVec_smul, hMu, smul_comm]
    have hnw : l1NormSeminorm ι w = 1 := by
      rw [l1NormSeminorm_apply_nonneg (fun i ↦ (hw_pos i).le)]
      simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    exact ⟨(r, w), hr, hw_pos, hw_eig, hnw⟩
  choose p hp using hex
  let r : ℕ → ℝ := fun m ↦ (p m).1
  let v : ℕ → ι → ℝ := fun m ↦ (p m).2
  have hr_pos : ∀ m, 0 < r m := fun m ↦ (hp m).1
  have hv_pos : ∀ m i, 0 < v m i := fun m ↦ (hp m).2.1
  have heig : ∀ m, Mseq m *ᵥ v m = r m • v m := fun m ↦ (hp m).2.2.1
  have hnv : ∀ m, l1NormSeminorm ι (v m) = 1 := fun m ↦ (hp m).2.2.2
  have hr_eq_perron : ∀ m, Matrix.perronRoot (Mseq m) = r m := fun m ↦ by
    have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (hMseq_nn m) (hv_pos m) (heig m)
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (hr_pos m).le]
  let B : ℝ := ∑ i : ι, ∑ j : ι, (M i j + 1)
  have hr_le : ∀ m : ℕ, r m ≤ B := by
    intro m
    have hv_nn : v m ∈ OrthantMonotone.nonnegOrthant ι := fun i ↦ (hv_pos m i).le
    have hv_sum : ∑ i : ι, v m i = 1 := by
      rw [← l1NormSeminorm_apply_nonneg hv_nn]; exact hnv m
    have hv_le1 : ∀ j, v m j ≤ 1 := fun j ↦ by
      calc
        v m j ≤ ∑ i : ι, v m i := Finset.single_le_sum (fun i _ ↦ hv_nn i) (Finset.mem_univ j)
        _ = 1 := hv_sum
    have heps_le : eps m ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc
      r m = r m * ∑ i : ι, v m i := by rw [hv_sum, mul_one]
      _ = ∑ i : ι, (r m • v m) i := by
          simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      _ = ∑ i : ι, (Mseq m *ᵥ v m) i := by rw [heig m]
      _ = ∑ i : ι, ∑ j : ι, Mseq m i j * v m j := rfl
      _ ≤ ∑ i : ι, ∑ j : ι, (M i j + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hMle : Mseq m i j ≤ M i j + 1 := by
            change M i j + eps m * 1 ≤ M i j + 1
            linarith
          exact (mul_le_of_le_one_right (hMseq_nn m i j) (hv_le1 j)).trans hMle
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by linarith [hM i j]
  let n := l1NormSeminorm ι
  have hn := isMonotoneNorm_l1NormSeminorm (ι := ι)
  let K : Set (ℝ × (ι → ℝ)) :=
    Set.Icc 0 B ×ˢ {x : ι → ℝ | x ∈ OrthantMonotone.nonnegOrthant ι ∧ n x ≤ 1}
  have hK_compact : IsCompact K := isCompact_Icc.prod hn.isCompact_nonneg_unitBall
  have hmem_K : ∀ m : ℕ, (r m, v m) ∈ K := fun m ↦
    ⟨⟨(hr_pos m).le, hr_le m⟩, fun i ↦ (hv_pos m i).le, (hnv m).le⟩
  obtain ⟨⟨rStar, vStar⟩, hvK, φ, hφ, htend⟩ := hK_compact.tendsto_subseq hmem_K
  have htend_r : Tendsto (r ∘ φ) atTop (𝓝 rStar) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have htend_v : Tendsto (v ∘ φ) atTop (𝓝 vStar) :=
    continuous_snd.continuousAt.tendsto.comp htend
  have hvStar_nn : vStar ∈ OrthantMonotone.nonnegOrthant ι := hvK.2.1
  have hnvStar : n vStar = 1 := by
    have hn_tend : Tendsto (fun k ↦ n (v (φ k))) atTop (𝓝 (n vStar)) :=
      (Optimization.continuous_seminorm n).continuousAt.tendsto.comp htend_v
    have hconst : (fun k ↦ n (v (φ k))) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hnv (φ k)
    rw [hconst] at hn_tend
    exact tendsto_nhds_unique hn_tend tendsto_const_nhds
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hnvStar
    norm_num at hnvStar
  have htend_eps : Tendsto (eps ∘ φ) atTop (𝓝 0) := by
    have hcast : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hcast
  have heig_star : M *ᵥ vStar = rStar • vStar := by
    ext i
    have htend_lhs : Tendsto (fun k ↦ (Mseq (φ k) *ᵥ v (φ k)) i) atTop (𝓝 ((M *ᵥ vStar) i)) := by
      have htend_term : ∀ j : ι,
          Tendsto (fun k ↦ Mseq (φ k) i j * v (φ k) j) atTop (𝓝 (M i j * vStar j)) := by
        intro j
        have hM_eq : (fun k ↦ Mseq (φ k) i j) = fun k ↦ M i j + eps (φ k) * 1 := rfl
        have h1 : Tendsto (fun k ↦ Mseq (φ k) i j) atTop (𝓝 (M i j + 0 * 1)) := by
          rw [hM_eq]
          exact tendsto_const_nhds.add (htend_eps.mul_const 1)
        have h2 : Tendsto (fun k ↦ v (φ k) j) atTop (𝓝 (vStar j)) :=
          (continuous_apply j).continuousAt.tendsto.comp htend_v
        simpa only [zero_mul, add_zero] using h1.mul h2
      simpa only [Matrix.mulVec, dotProduct] using tendsto_sum_finset Finset.univ fun j _ ↦
        htend_term j
    have htend_rhs : Tendsto (fun k ↦ (r (φ k) • v (φ k)) i) atTop (𝓝 ((rStar • vStar) i)) :=
      (continuous_apply i).continuousAt.tendsto.comp (htend_r.smul htend_v)
    have heq_seq : (fun k ↦ (Mseq (φ k) *ᵥ v (φ k)) i) =
        (fun k ↦ (r (φ k) • v (φ k)) i) := funext fun k ↦ congrFun (heig (φ k)) i
    rw [heq_seq] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have hr_lower : ∀ m : ℕ, Matrix.perronRoot M ≤ r m := by
    intro m
    rw [← hr_eq_perron m]
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
    refine gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_
    rw [one_mul, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
    have hM_le_seq : ∀ i j, M i j ≤ Mseq m i j := fun i j ↦ by
      have heps : 0 < eps m := inv_pos.mpr (by positivity)
      change M i j ≤ M i j + eps m * 1
      linarith
    have hpow_le := pow_entry_nonneg_and_le hM hM_le_seq k
    rw [matrix_map_ofReal_pow M k, matrix_map_ofReal_pow (Mseq m) k]
    refine Finset.sup_le fun i _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup (f := fun x : ι ↦
      ∑ j : ι, ‖((Mseq m ^ k).map Complex.ofReal) x j‖₊) (Finset.mem_univ i))
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum]
    calc
      ∑ j : ι, (‖((M ^ k).map Complex.ofReal) i j‖₊ : ℝ)
          = ∑ j : ι, (M ^ k) i j := Finset.sum_congr rfl fun j _ ↦ by
            rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
              Real.norm_of_nonneg (hpow_le i j).1]
      _ ≤ ∑ j : ι, (Mseq m ^ k) i j := Finset.sum_le_sum fun j _ ↦ (hpow_le i j).2
      _ = ∑ j : ι, (‖((Mseq m ^ k).map Complex.ofReal) i j‖₊ : ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
                Real.norm_of_nonneg ((hpow_le i j).1.trans (hpow_le i j).2)]
  have hrStar_ge : Matrix.perronRoot M ≤ rStar :=
    ge_of_tendsto htend_r (Eventually.of_forall fun k ↦ hr_lower (φ k))
  have hrStar_le : rStar ≤ Matrix.perronRoot M := by
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ :=
      Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
    have hθ_pos : 0 < θ := (Matrix.perronRoot_nonneg M).trans_lt hθ
    have hratio_lt : ρ / θ < 1 := (div_lt_one hθ_pos).mpr hρ_lt
    have hratio_nn : 0 ≤ ρ / θ := div_nonneg hρ_pos.le hθ_pos.le
    have htend_pow : Tendsto (fun N : ℕ ↦ (Fintype.card ι : ℝ) * C * (ρ / θ) ^ N)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul
          ((Fintype.card ι : ℝ) * C))
    obtain ⟨N₀, hN₀⟩ :=
      (htend_pow.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists_forall_of_atTop
    let N : ℕ := max N₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
    have hN_lt : (Fintype.card ι : ℝ) * C * (ρ / θ) ^ N < 1 := hN₀ N (le_max_left N₀ 1)
    have hrow_M : ∀ i : ι, ∑ j : ι, (M ^ N) i j < θ ^ N := by
      intro i
      have hsum_le : ∑ j : ι, (M ^ N) i j ≤ (Fintype.card ι : ℝ) * C * ρ ^ N := by
        calc
          ∑ j : ι, (M ^ N) i j ≤ ∑ j : ι, |(M ^ N) i j| :=
            Finset.sum_le_sum fun j _ ↦ le_abs_self _
          _ ≤ ∑ _j : ι, C * ρ ^ N := Finset.sum_le_sum fun j _ ↦ hbound N i j
          _ = (Fintype.card ι : ℝ) * C * ρ ^ N := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hpow_lt : (Fintype.card ι : ℝ) * C * ρ ^ N < θ ^ N := by
        have h1 : (Fintype.card ι : ℝ) * C * (ρ / θ) ^ N * θ ^ N < 1 * θ ^ N :=
          mul_lt_mul_of_pos_right hN_lt (pow_pos hθ_pos N)
        have h2 : (ρ / θ) ^ N * θ ^ N = ρ ^ N := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero N hθ_pos.ne')]
        have h3 : (Fintype.card ι : ℝ) * C * ρ ^ N =
            (Fintype.card ι : ℝ) * C * (ρ / θ) ^ N * θ ^ N := by
          rw [← h2]; ring
        linarith
      exact hsum_le.trans_lt hpow_lt
    have hev_all : ∀ᶠ k : ℕ in atTop, ∀ i : ι, ∑ j : ι, (Mseq (φ k) ^ N) i j < θ ^ N := by
      refine eventually_all.mpr fun i ↦ ?_
      have hcont_row : Continuous (fun t : ℝ ↦ ∑ j : ι, ((M + t • J) ^ N) i j) :=
        continuous_sum_finset Finset.univ fun j _ ↦ continuous_pow_entry M J N i j
      have htend_row : Tendsto (fun k : ℕ ↦ ∑ j : ι, (Mseq (φ k) ^ N) i j) atTop
          (𝓝 (∑ j : ι, (M ^ N) i j)) := by
        have hcomp := (hcont_row.tendsto 0).comp htend_eps
        simpa only [Function.comp_def, zero_smul, add_zero] using hcomp
      exact htend_row.eventually (gt_mem_nhds (hrow_M i))
    have hev_r : ∀ᶠ k : ℕ in atTop, r (φ k) ≤ θ := by
      refine hev_all.mono fun k hk ↦ ?_
      have hpow_lt : Matrix.perronRoot (Mseq (φ k)) ^ N < θ ^ N :=
        Matrix.perronRoot_lt_of_pow_rowSum_lt (hMseq_nn (φ k)) hN_pos hk
      have hlt_perron : Matrix.perronRoot (Mseq (φ k)) < θ :=
        lt_of_pow_lt_pow_left₀ N hθ_pos.le hpow_lt
      rw [hr_eq_perron (φ k)] at hlt_perron
      exact hlt_perron.le
    exact le_of_tendsto htend_r hev_r
  have hrStar_eq : rStar = Matrix.perronRoot M := le_antisymm hrStar_le hrStar_ge
  refine ⟨vStar, hvStar_nn, hvStar_ne, ?_⟩
  rw [← hrStar_eq]
  exact heig_star

/-- For a mapping `f` whose asymptotic mapping coincides on `ℝ^ι_+` with multiplication by an
entrywise nonnegative matrix `A` (`p19.tex:820–832`), the nonlinear spectral radius
`nonlinearSpectralRadius f` equals `Matrix.perronRoot A`. -/
theorem nonlinearSpectralRadius_of_asymptotic_eq_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hfasym : ∀ x ∈ OrthantMonotone.nonnegOrthant ι, asymptoticMap f x = A *ᵥ x) :
    nonlinearSpectralRadius f = Matrix.perronRoot A := by
  classical
  obtain ⟨v, hv_nn, hv_ne, hAv⟩ := exists_nonneg_eigenvector_perronRoot hA
  have hmem : Matrix.perronRoot A ∈ asymptoticEigenvalues f :=
    ⟨Matrix.perronRoot_nonneg A, v, hv_nn, hv_ne, (hfasym v hv_nn).trans hAv⟩
  have hle_eig : ∀ lam ∈ asymptoticEigenvalues f, lam ≤ Matrix.perronRoot A := by
    rintro lam ⟨hlam_nn, x, hx_nn, hx_ne, hfx⟩
    have hAx : A *ᵥ x = lam • x := (hfasym x hx_nn).symm.trans hfx
    have hpow_mulVec : ∀ k : ℕ, (A ^ k) *ᵥ x = lam ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAx, smul_smul,
          ← pow_succ]
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hx_ne
    have hi₀_pos : 0 < x i₀ := (hx_nn i₀).lt_of_ne' hi₀_ne
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ :=
      Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
    by_contra hnot
    push Not at hnot
    have hρ_lt_lam : ρ < lam := hρ_lt.trans hnot
    have hratio_gt : 1 < lam / ρ := (one_lt_div hρ_pos).mpr hρ_lt_lam
    let S : ℝ := ∑ j : ι, x j
    let K : ℝ := C * S / x i₀
    obtain ⟨k, hk⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hratio_gt).eventually_gt_atTop K).exists
    have hlam_pow : lam ^ k * x i₀ ≤ C * S * ρ ^ k := by
      have hrow_eq : lam ^ k * x i₀ = ∑ j : ι, (A ^ k) i₀ j * x j := by
        have h := congrFun (hpow_mulVec k) i₀
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
        exact h.symm
      rw [hrow_eq]
      calc
        ∑ j : ι, (A ^ k) i₀ j * x j ≤ ∑ j : ι, (C * ρ ^ k) * x j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbound k i₀ j)) (hx_nn j)
        _ = C * S * ρ ^ k := by rw [← Finset.mul_sum]; ring
    have hdiv_le : (lam / ρ) ^ k ≤ K := by
      rw [div_pow, div_le_iff₀ (pow_pos hρ_pos k)]
      have hle' : lam ^ k ≤ K * ρ ^ k := by
        dsimp [K]
        rw [div_mul_eq_mul_div, le_div_iff₀ hi₀_pos]
        exact hlam_pow
      exact hle'
    linarith
  have hgr : IsGreatest (asymptoticEigenvalues f) (Matrix.perronRoot A) := ⟨hmem, hle_eig⟩
  rw [nonlinearSpectralRadius_def]
  exact hgr.csSup_eq

/-- Diagonal similarity invariance of the Perron root (`p19.tex:829`): for any strictly positive
vector `p : ι → ℝ`, `Matrix.perronRoot (diag(p)⁻¹ * M * diag(p)) = Matrix.perronRoot M`. -/
theorem perronRoot_diag_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (M : Matrix ι ι ℝ) :
    Matrix.perronRoot (Matrix.diagonal (fun i ↦ (p i)⁻¹) * M * Matrix.diagonal p) =
      Matrix.perronRoot M := by
  let D : Matrix ι ι ℝ := Matrix.diagonal p
  let Dinv : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (p i)⁻¹)
  let A : Matrix ι ι ℝ := Dinv * M * D
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Dinv, mul_inv_cancel₀ (hp i).ne']
    · simp [D, Dinv, hij]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Dinv, inv_mul_cancel₀ (hp i).ne']
    · simp [D, Dinv, hij]
  have hApow : ∀ k : ℕ, A ^ k = Dinv * M ^ k * D := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, hDinvD]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc
        Dinv * M ^ k * D * (Dinv * M * D)
            = Dinv * M ^ k * (D * Dinv) * M * D := by simp only [Matrix.mul_assoc]
        _ = Dinv * (M ^ k * M) * D := by
            rw [hDDinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hMpow : ∀ k : ℕ, M ^ k = D * A ^ k * Dinv := fun k ↦ by
    rw [hApow k]
    calc
      M ^ k = (D * Dinv) * M ^ k * (D * Dinv) := by rw [hDDinv, Matrix.one_mul, Matrix.mul_one]
      _ = D * (Dinv * M ^ k * D) * Dinv := by simp only [Matrix.mul_assoc]
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let Ac : Matrix ι ι ℂ := A.map Complex.ofReal
  let Mc : Matrix ι ι ℂ := M.map Complex.ofReal
  let Dc : Matrix ι ι ℂ := D.map Complex.ofReal
  let Dinvc : Matrix ι ι ℂ := Dinv.map Complex.ofReal
  have hle1 : gelfandRadius Ac ≤ gelfandRadius Mc := by
    refine gelfandRadius_le_of_norm_pow_le (‖Dinvc‖ * ‖Dc‖) fun k ↦ ?_
    have hpowc : Ac ^ k = Dinvc * Mc ^ k * Dc := by
      dsimp [Ac, Mc, Dc, Dinvc]
      rw [matrix_map_ofReal_pow, matrix_map_ofReal_pow, hApow k,
        matrix_map_ofReal_mul, matrix_map_ofReal_mul]
    rw [hpowc]
    calc
      ‖Dinvc * Mc ^ k * Dc‖ ≤ ‖Dinvc * Mc ^ k‖ * ‖Dc‖ := norm_mul_le _ _
      _ ≤ (‖Dinvc‖ * ‖Mc ^ k‖) * ‖Dc‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖Dinvc‖ * ‖Dc‖ * ‖Mc ^ k‖ := by ring
  have hle2 : gelfandRadius Mc ≤ gelfandRadius Ac := by
    refine gelfandRadius_le_of_norm_pow_le (‖Dc‖ * ‖Dinvc‖) fun k ↦ ?_
    have hpowc : Mc ^ k = Dc * Ac ^ k * Dinvc := by
      dsimp [Ac, Mc, Dc, Dinvc]
      rw [matrix_map_ofReal_pow, matrix_map_ofReal_pow, hMpow k,
        matrix_map_ofReal_mul, matrix_map_ofReal_mul]
    rw [hpowc]
    calc
      ‖Dc * Ac ^ k * Dinvc‖ ≤ ‖Dc * Ac ^ k‖ * ‖Dinvc‖ := norm_mul_le _ _
      _ ≤ (‖Dc‖ * ‖Ac ^ k‖) * ‖Dinvc‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖Dc‖ * ‖Dinvc‖ * ‖Ac ^ k‖ := by ring
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  exact le_antisymm hle1 hle2

end PerronFrobeniusWeak

end Papers.arxiv_2110_11055
