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

public import Papers.arxiv_2103_00624.CorrelatedBernoulli
public import Papers.arxiv_2103_00624.SeededGraphMatching

import Mathlib.Analysis.PSeries
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Strong Consistency of Full Alignment Strength for Graph Total Correlation

This module proves the strong consistency of the full alignment strength of the ground-truth
bijection as an estimator of graph total correlation in the correlated Bernoulli random graph
model, formalizing Section 3 (`\label{thm:theresult}`) of Donniell E. Fishkind, Felix Parker,
Hamilton Sawczuk, Lingyao Meng, Eric Bridgeford, Avanti Athreya, Carey Priebe, and Vince Lyzinski,
*"The Phantom Alignment Strength Conjecture: Practical use of graph matching alignment strength to
indicate a meaningful graph match"* (`arXiv:2103.00624v2`) under standard Lean axioms:

1. **Relabelling invariance along vertex bijections**: invariance of
   `Papers.«arxiv-2103.00624».edgeDisagreement`, `Papers.«arxiv-2103.00624».fullDisagreements`,
   `Papers.«arxiv-2103.00624».fullDensity`, and
   `Papers.«arxiv-2103.00624».fullAlignmentStrength` when pulling the second graph back along a
   ground-truth bijection `φStar : V₁ ≃ V₂` via `SimpleGraph.comap`.
2. **Exact finite-`n` moment and variance bounds on
   `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair`**: expectations and
   $O(1 / \binom{|V|}{2})$ central second-moment bounds for marginal graph densities
   `Papers.«arxiv-2103.00624».fullDensity` and normalized ground-truth edge disagreements,
   established by pushing forward to `Papers.«arxiv-2103.00624».correlatedBernoulliMeasure` and
   exploiting mutual independence of off-diagonal edge-indicator pairs.
3. **Almost-sure convergence of full alignment strength to total correlation**: first
   Borel–Cantelli convergence from $O(1 / \binom{n}{2})$ second moments without requiring
   independence across $n$, yielding the general eventual consistency theorem
   `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr_eventually`, the
   direct statement `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr`
   when the Bernoulli mean is uniformly bounded away from $0$ and $1$, and the isomorphic-vertex-set
   form `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_φStar_sub_graphTotalCorr`.
4. **Concrete heterogeneous example**: an infinite product probability space built with
   `MeasureTheory.Measure.infinitePi` and genuinely heterogeneous star-structured edge parameters
   `Papers.«arxiv-2103.00624».heterogeneousStarParam` on `Fin n` satisfying $\varrho_h > 0$
   for all $n \ge 3$ and $\mu \in [1 / 4, 3 / 4]$ for all $n \ge 2$.

## Main declarations

- `Papers.«arxiv-2103.00624».edgeDisagreement_comap`,
  `Papers.«arxiv-2103.00624».fullDisagreements_comap`,
  `Papers.«arxiv-2103.00624».fullDensity_comap`,
  `Papers.«arxiv-2103.00624».fullAlignmentStrength_comap`,
  `Papers.«arxiv-2103.00624».fullAlignmentStrength_comap_refl`.
- `Papers.«arxiv-2103.00624».IsCorrelatedBernoulliPair.symm`,
  `Papers.«arxiv-2103.00624».integral_fullDensity_fst_of_isCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».integral_fullDensity_snd_of_isCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».integral_sub_bernoulliMean_sq_fst_le`,
  `Papers.«arxiv-2103.00624».integral_sub_bernoulliMean_sq_snd_le`,
  `Papers.«arxiv-2103.00624».integral_fullDisagreements_refl_of_isCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».integral_normalized_fullDisagreements_refl`,
  `Papers.«arxiv-2103.00624».integral_sub_normalized_fullDisagreements_refl_sq_le`.
- `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr_eventually`,
  `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr`,
  `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_φStar_sub_graphTotalCorr`.
- `Papers.«arxiv-2103.00624».heterogeneousStarParam`,
  `Papers.«arxiv-2103.00624».bernoulliMean_heterogeneousStarParam_mem_Icc`,
  `Papers.«arxiv-2103.00624».heterogeneityCorr_heterogeneousStarParam_pos`,
  `Papers.«arxiv-2103.00624».isCorrelatedBernoulliPair_infinitePi_eval`,
  `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_heterogeneousStarParam_infinitePi`.

## Source correspondence

`manuscript.tex` (`arXiv:2103.00624v2`, `\label{sec:cbrg}`):
- `\label{sec:cbrg}` (finite-sample density and disagreement moments under correlated Bernoulli
  random graph laws):
  `Papers.«arxiv-2103.00624».integral_fullDensity_fst_of_isCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».integral_fullDensity_snd_of_isCorrelatedBernoulliPair`,
  `Papers.«arxiv-2103.00624».integral_sub_bernoulliMean_sq_fst_le`,
  `Papers.«arxiv-2103.00624».integral_sub_bernoulliMean_sq_snd_le`,
  `Papers.«arxiv-2103.00624».integral_normalized_fullDisagreements_refl`,
  `Papers.«arxiv-2103.00624».integral_sub_normalized_fullDisagreements_refl_sq_le`.
- `\label{thm:theresult}`:
  `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr_eventually`,
  `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr`,
  `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_φStar_sub_graphTotalCorr`,
  `Papers.«arxiv-2103.00624».tendsto_ae_fullAlignmentStrength_heterogeneousStarParam_infinitePi`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00624

open MeasureTheory Measure ProbabilityTheory Filter SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Relabelling invariance under vertex bijections -/

section RelabellingInvariance

variable {V₁ V₂ : Type*}

private lemma mem_edgeSet_comap_iff (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) (e : Sym2 V₁) :
    e ∈ (G₂.comap φStar).edgeSet ↔ Sym2.map φStar e ∈ G₂.edgeSet := by
  induction e using Sym2.ind with | _ u v => simp

/-- Pulling `G₂` back along `φStar : V₁ ≃ V₂` identifies `edgeDisagreement` along `ψ : V₁ ≃ V₁`
with `edgeDisagreement` along `ψ.trans φStar`. -/
theorem edgeDisagreement_comap
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) (ψ : V₁ ≃ V₁) (e : Sym2 V₁) :
    edgeDisagreement G₁ (G₂.comap φStar) ψ e = edgeDisagreement G₁ G₂ (ψ.trans φStar) e := by
  have hmap : Sym2.map (ψ.trans φStar) e = Sym2.map φStar (Sym2.map ψ e) := by
    induction e using Sym2.ind with | _ u v => rfl
  have hmem := mem_edgeSet_comap_iff G₂ φStar (Sym2.map ψ e)
  have hiff : (¬ e.IsDiag ∧
      ((e ∈ G₁.edgeSet ∧ Sym2.map ψ e ∉ (G₂.comap φStar).edgeSet) ∨
        (e ∉ G₁.edgeSet ∧ Sym2.map ψ e ∈ (G₂.comap φStar).edgeSet))) ↔
      (¬ e.IsDiag ∧
      ((e ∈ G₁.edgeSet ∧ Sym2.map (ψ.trans φStar) e ∉ G₂.edgeSet) ∨
        (e ∉ G₁.edgeSet ∧ Sym2.map (ψ.trans φStar) e ∈ G₂.edgeSet))) := by
    rw [hmap, hmem]
  rw [edgeDisagreement_def, edgeDisagreement_def]
  by_cases h1 : ¬ e.IsDiag ∧
      ((e ∈ G₁.edgeSet ∧ Sym2.map ψ e ∉ (G₂.comap φStar).edgeSet) ∨
        (e ∉ G₁.edgeSet ∧ Sym2.map ψ e ∈ (G₂.comap φStar).edgeSet))
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

/-- Evaluating `edgeDisagreement` against `G₂.comap φStar` at `Equiv.refl V₁` recovers
`edgeDisagreement G₁ G₂ φStar`. -/
@[simp]
theorem edgeDisagreement_comap_refl
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) (e : Sym2 V₁) :
    edgeDisagreement G₁ (G₂.comap φStar) (Equiv.refl V₁) e = edgeDisagreement G₁ G₂ φStar e :=
  edgeDisagreement_comap G₁ G₂ φStar (Equiv.refl V₁) e

/-- Pulling `G₂` back along `φStar : V₁ ≃ V₂` identifies `fullDisagreements` along `ψ : V₁ ≃ V₁`
with `fullDisagreements` along `ψ.trans φStar`. -/
theorem fullDisagreements_comap [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) (ψ : V₁ ≃ V₁) :
    fullDisagreements G₁ (G₂.comap φStar) ψ = fullDisagreements G₁ G₂ (ψ.trans φStar) := by
  classical
  rw [fullDisagreements_eq_sum_nonDiagSym2Finset, fullDisagreements_eq_sum_nonDiagSym2Finset]
  exact Finset.sum_congr rfl fun e _ ↦ edgeDisagreement_comap G₁ G₂ φStar ψ e

/-- Evaluating `fullDisagreements` against `G₂.comap φStar` at `Equiv.refl V₁` recovers
`fullDisagreements G₁ G₂ φStar`. -/
@[simp]
theorem fullDisagreements_comap_refl [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) :
    fullDisagreements G₁ (G₂.comap φStar) (Equiv.refl V₁) = fullDisagreements G₁ G₂ φStar :=
  fullDisagreements_comap G₁ G₂ φStar (Equiv.refl V₁)

/-- Pulling a graph back along a vertex bijection `φStar : V₁ ≃ V₂` preserves `fullDensity`. -/
@[simp]
theorem fullDensity_comap [Fintype V₁] [Fintype V₂]
    (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) :
    fullDensity (G₂.comap φStar) = fullDensity G₂ := by
  classical
  let eSym2 : Sym2 V₁ ≃ Sym2 V₂ :=
    { toFun := Sym2.map φStar
      invFun := Sym2.map φStar.symm
      left_inv := fun e ↦ by induction e using Sym2.ind with | _ u v => simp
      right_inv := fun e ↦ by induction e using Sym2.ind with | _ u v => simp }
  rw [fullDensity_eq_sum_nonDiagSym2Finset, fullDensity_eq_sum_nonDiagSym2Finset,
    Fintype.card_congr φStar]
  refine Finset.sum_equiv eSym2 (fun e ↦ ?_) (fun e _ ↦ ?_)
  · simp only [mem_nonDiagSym2Finset_iff, eSym2]
    induction e using Sym2.ind with | _ u v => simp
  · simp only [eSym2, Equiv.coe_fn_mk, mem_edgeSet_comap_iff]

/-- Pulling `G₂` back along `φStar : V₁ ≃ V₂` identifies `fullAlignmentStrength` along
`ψ : V₁ ≃ V₁` with `fullAlignmentStrength` along `ψ.trans φStar`. -/
theorem fullAlignmentStrength_comap [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) (ψ : V₁ ≃ V₁) :
    fullAlignmentStrength G₁ (G₂.comap φStar) ψ =
      fullAlignmentStrength G₁ G₂ (ψ.trans φStar) := by
  rw [fullAlignmentStrength_eq_density_formula, fullAlignmentStrength_eq_density_formula,
    fullDisagreements_comap, fullDensity_comap]

/-- Evaluating `fullAlignmentStrength` against `G₂.comap φStar` at `Equiv.refl V₁` recovers
`fullAlignmentStrength G₁ G₂ φStar`. -/
@[simp]
theorem fullAlignmentStrength_comap_refl [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φStar : V₁ ≃ V₂) :
    fullAlignmentStrength G₁ (G₂.comap φStar) (Equiv.refl V₁) =
      fullAlignmentStrength G₁ G₂ φStar :=
  fullAlignmentStrength_comap G₁ G₂ φStar (Equiv.refl V₁)

end RelabellingInvariance

/-! ### 2. Finite-`n` density and disagreement moments on `IsCorrelatedBernoulliPair` -/

section PairSymmetry

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type*} [Finite V] {p : Sym2 V → unitInterval} {ρe : unitInterval}
  {G₁ G₂ : Ω → SimpleGraph V}

/-- `IsCorrelatedBernoulliPair` is symmetric in the two random graphs `(G₁, G₂)`. -/
theorem IsCorrelatedBernoulliPair.symm (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) :
    IsCorrelatedBernoulliPair P p ρe G₂ G₁ := by
  let _ := Fintype.ofFinite V
  obtain ⟨hG₁, hG₂, hmap⟩ := isCorrelatedBernoulliPair_iff_map_eq.mp h
  refine isCorrelatedBernoulliPair_iff_map_eq.mpr ⟨hG₂, hG₁, ?_⟩
  have hcomp : (fun ω ↦ (G₂ ω, G₁ ω)) = Prod.swap ∘ (fun ω ↦ (G₁ ω, G₂ ω)) := rfl
  rw [hcomp, ← Measure.map_map measurable_swap (hG₁.prodMk hG₂), hmap,
    map_swap_correlatedBernoulliMeasure]

end PairSymmetry

section FiniteSampleMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type*} [Fintype V] {p : Sym2 V → unitInterval} {ρe : unitInterval}
  {G₁ G₂ : Ω → SimpleGraph V}

private lemma integral_pair_of_isCorrelatedBernoulliPair
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) (f : SimpleGraph V × SimpleGraph V → ℝ) :
    ∫ ω, f (G₁ ω, G₂ ω) ∂P = ∫ x, f x ∂(correlatedBernoulliMeasure V p ρe) := by
  have : Countable V := Finite.to_countable
  obtain ⟨hG₁, hG₂, hmap⟩ := isCorrelatedBernoulliPair_iff_map_eq.mp h
  have hf : Measurable f := measurable_of_countable f
  rw [← hmap, integral_map (hG₁.prodMk hG₂).aemeasurable hf.aestronglyMeasurable]

private lemma integral_sub_mean_sq_of_edgePair_avg [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (g : Bool × Bool → ℝ)
    (hg : ∀ b : Bool × Bool, g b ∈ Set.Icc (0 : ℝ) 1)
    (Z : SimpleGraph V × SimpleGraph V → ℝ)
    (hZ : ∀ x : SimpleGraph V × SimpleGraph V,
      Z x = (∑ e : {e : Sym2 V // ¬ e.IsDiag},
        g (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
          @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _))) /
        ((Fintype.card V).choose 2 : ℝ))
    (m : ℝ) (hm : ∫ y, Z y ∂(correlatedBernoulliMeasure V p ρe) = m) :
    ∫ x, (Z x - m) ^ 2 ∂(correlatedBernoulliMeasure V p ρe) ≤
      1 / (4 * ((Fintype.card V).choose 2 : ℝ)) := by
  have : Countable V := Finite.to_countable
  set μ := correlatedBernoulliMeasure V p ρe
  set C : ℝ := ((Fintype.card V).choose 2 : ℝ)
  have hC : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hcard)
  let _ : ∀ (e : Sym2 V) (G : SimpleGraph V), Decidable (e ∈ G.edgeSet) :=
    fun _ _ ↦ Classical.propDecidable _
  let Y : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V × SimpleGraph V → Bool × Bool :=
    fun e x ↦ (@decide (e.1 ∈ x.1.edgeSet) (Classical.propDecidable _),
      @decide (e.1 ∈ x.2.edgeSet) (Classical.propDecidable _))
  have hIndep : ProbabilityTheory.iIndepFun Y μ :=
    iIndepFun_edgePair_correlatedBernoulliMeasure p ρe
  have hg_meas : Measurable g := measurable_of_countable g
  let X : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V × SimpleGraph V → ℝ :=
    fun e ↦ g ∘ Y e
  have hX_meas : ∀ e, Measurable (X e) := fun _ ↦ measurable_of_countable _
  let sUniv : Finset {e : Sym2 V // ¬ e.IsDiag} := Finset.univ
  have hX_lp : ∀ e ∈ sUniv, MemLp (X e) 2 μ :=
    fun e _ ↦ MemLp.of_bound (hX_meas e).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        dsimp only [X, Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (hg (Y e x)).1]
        exact (hg (Y e x)).2)
  have hX_pair : Set.Pairwise (sUniv : Set {e : Sym2 V // ¬ e.IsDiag})
      (fun e₁ e₂ ↦ X e₁ ⟂ᵢ[μ] X e₂) :=
    fun _ _ _ _ hne ↦ (hIndep.indepFun hne).comp hg_meas hg_meas
  have hvar_sum : Var[∑ e ∈ sUniv, X e; μ] ≤ C / 4 := by
    rw [IndepFun.variance_sum hX_lp hX_pair]
    have hterm : ∀ e ∈ sUniv, Var[X e; μ] ≤ 1 / 4 := fun e _ ↦ by
      calc Var[X e; μ]
          ≤ ((1 - (0 : ℝ)) / 2) ^ 2 :=
            variance_le_sq_of_bounded (Eventually.of_forall fun x ↦ hg (Y e x))
              (hX_meas e).aemeasurable
        _ = 1 / 4 := by norm_num
    calc ∑ e ∈ sUniv, Var[X e; μ]
        ≤ ∑ _e ∈ sUniv, (1 / 4 : ℝ) := Finset.sum_le_sum hterm
      _ = (Fintype.card {e : Sym2 V // ¬ e.IsDiag} : ℝ) * (1 / 4) := by simp [sUniv]
      _ = C / 4 := by
          have hcard_nd : Fintype.card {e : Sym2 V // ¬ e.IsDiag} = (Fintype.card V).choose 2 :=
            Sym2.card_subtype_not_diag
          rw [hcard_nd]; ring
  have hZ_eq : Z = fun x ↦ (∑ e ∈ sUniv, X e) x * C⁻¹ := by
    ext x; rw [hZ x]; simp [sUniv, X, Y, C, div_eq_mul_inv]
  have hZ_meas : Measurable Z := measurable_of_countable Z
  rw [← hm, ← variance_eq_integral hZ_meas.aemeasurable, hZ_eq, variance_mul_const]
  calc Var[∑ e ∈ sUniv, X e; μ] * C⁻¹ ^ 2
      ≤ (C / 4) * C⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hvar_sum (sq_nonneg _)
    _ = 1 / (4 * C) := by field_simp [hC.ne']

/-- Under `IsCorrelatedBernoulliPair P p ρe G₁ G₂`, the expected full edge density of `G₁` equals
`bernoulliMean p`. -/
theorem integral_fullDensity_fst_of_isCorrelatedBernoulliPair
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) :
    ∫ ω, fullDensity (G₁ ω) ∂P = bernoulliMean p := by
  classical
  have : Countable V := Finite.to_countable
  rw [integral_pair_of_isCorrelatedBernoulliPair h (fun x ↦ fullDensity x.1)]
  have hfst : ∫ x, fullDensity x.1 ∂(correlatedBernoulliMeasure V p ρe) =
      ∫ G, fullDensity G ∂(inhomogeneousRandomMeasure V p) := by
    rw [← map_fst_correlatedBernoulliMeasure (V := V) p ρe,
      integral_map measurable_fst.aemeasurable
        (measurable_of_countable fullDensity).aestronglyMeasurable]
  rw [hfst]
  simp_rw [fullDensity_def]
  rw [integral_div, integral_ncard_edgeSet_inhomogeneousRandomMeasure, bernoulliMean_def]

/-- Under `IsCorrelatedBernoulliPair P p ρe G₁ G₂`, the expected full edge density of `G₂` equals
`bernoulliMean p`. -/
theorem integral_fullDensity_snd_of_isCorrelatedBernoulliPair
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) :
    ∫ ω, fullDensity (G₂ ω) ∂P = bernoulliMean p :=
  integral_fullDensity_fst_of_isCorrelatedBernoulliPair h.symm

/-- On a vertex set of size at least `2`, the central second moment of `fullDensity (G₁ ω)` around
`bernoulliMean p` is at most `1 / (4 * C(|V|, 2))`. -/
theorem integral_sub_bernoulliMean_sq_fst_le
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) (hcard : 2 ≤ Fintype.card V) :
    ∫ ω, (fullDensity (G₁ ω) - bernoulliMean p) ^ 2 ∂P ≤
      1 / (4 * ((Fintype.card V).choose 2 : ℝ)) := by
  classical
  rw [integral_pair_of_isCorrelatedBernoulliPair h
    (fun x ↦ (fullDensity x.1 - bernoulliMean p) ^ 2)]
  let g₁ : Bool × Bool → ℝ := fun b ↦ if b.1 then 1 else 0
  have hg₁ : ∀ b : Bool × Bool, g₁ b ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨b₁, b₂⟩; cases b₁ <;> norm_num [g₁]
  refine integral_sub_mean_sq_of_edgePair_avg hcard g₁ hg₁ (fun x ↦ fullDensity x.1) (fun x ↦ ?_)
    (bernoulliMean p)
    (integral_fullDensity_fst_of_isCorrelatedBernoulliPair (isCorrelatedBernoulliPair_fst_snd p ρe))
  rw [fullDensity_eq_sum_nonDiagSym2Finset, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_subtype (nonDiagSym2Finset V) (fun _ ↦ mem_nonDiagSym2Finset_iff)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.1 ∈ x.1.edgeSet <;> simp [g₁, he]

/-- On a vertex set of size at least `2`, the central second moment of `fullDensity (G₂ ω)` around
`bernoulliMean p` is at most `1 / (4 * C(|V|, 2))`. -/
theorem integral_sub_bernoulliMean_sq_snd_le
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) (hcard : 2 ≤ Fintype.card V) :
    ∫ ω, (fullDensity (G₂ ω) - bernoulliMean p) ^ 2 ∂P ≤
      1 / (4 * ((Fintype.card V).choose 2 : ℝ)) :=
  integral_sub_bernoulliMean_sq_fst_le h.symm hcard

private lemma integral_edgeDisagreement_refl_correlatedBernoulliMeasure
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    ∫ x, (edgeDisagreement x.1 x.2 (Equiv.refl V) e : ℝ)
        ∂(correlatedBernoulliMeasure V p ρe) =
      2 * (1 - (ρe : ℝ)) * ((p e : ℝ) * (1 - (p e : ℝ))) := by
  have : Countable V := Finite.to_countable
  set A₁₂ : Set (SimpleGraph V × SimpleGraph V) := {x | e ∈ x.1.edgeSet ∧ e ∉ x.2.edgeSet}
  set A₂₁ : Set (SimpleGraph V × SimpleGraph V) := {x | e ∉ x.1.edgeSet ∧ e ∈ x.2.edgeSet}
  have hm₁₂ : MeasurableSet A₁₂ := (Set.toFinite A₁₂).measurableSet
  have hm₂₁ : MeasurableSet A₂₁ := (Set.toFinite A₂₁).measurableSet
  have hpt : (fun x : SimpleGraph V × SimpleGraph V ↦
      (edgeDisagreement x.1 x.2 (Equiv.refl V) e : ℝ)) =
      fun x ↦ A₁₂.indicator 1 x + A₂₁.indicator 1 x := by
    ext x
    rw [edgeDisagreement_def]
    by_cases h1 : e ∈ x.1.edgeSet <;> by_cases h2 : e ∈ x.2.edgeSet <;>
      simp [A₁₂, A₂₁, he, h1, h2]
  rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator_one hm₁₂, integral_indicator_one hm₂₁,
    correlatedBernoulliMeasure_real_mem_and_notMem p ρe he,
    correlatedBernoulliMeasure_real_notMem_and_mem p ρe he]
  ring

/-- Exact expected number of ground-truth edge disagreements under `IsCorrelatedBernoulliPair`:
`𝔼[𝒟'(id)] = C(|V|, 2) * 2 μ (1 - μ) (1 - ϱ_T)`. -/
theorem integral_fullDisagreements_refl_of_isCorrelatedBernoulliPair
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) :
    ∫ ω, (fullDisagreements (G₁ ω) (G₂ ω) (Equiv.refl V) : ℝ) ∂P =
      ((Fintype.card V).choose 2 : ℝ) *
        (2 * bernoulliMean p * (1 - bernoulliMean p) * (1 - graphTotalCorr p ρe)) := by
  classical
  have : Countable V := Finite.to_countable
  rw [integral_pair_of_isCorrelatedBernoulliPair h
    (fun x ↦ (fullDisagreements x.1 x.2 (Equiv.refl V) : ℝ))]
  simp_rw [cast_fullDisagreements_real_eq_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hsum : ∑ e ∈ nonDiagSym2Finset V,
      ∫ x, (edgeDisagreement x.1 x.2 (Equiv.refl V) e : ℝ)
        ∂(correlatedBernoulliMeasure V p ρe) =
      2 * (1 - (ρe : ℝ)) * ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) * (1 - (p e : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦
      integral_edgeDisagreement_refl_correlatedBernoulliMeasure (mem_nonDiagSym2Finset_iff.mp he)
  rw [hsum, sum_mul_one_sub_eq_choose_two_mul_one_sub_heterogeneityCorr, one_sub_graphTotalCorr]
  ring

/-- On a vertex set of size at least `2`, the expected normalized ground-truth disagreement count
`𝒟'(id) / C(|V|, 2)` equals `2 μ (1 - μ) (1 - ϱ_T)`. -/
theorem integral_normalized_fullDisagreements_refl
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) (hcard : 2 ≤ Fintype.card V) :
    ∫ ω, (fullDisagreements (G₁ ω) (G₂ ω) (Equiv.refl V) : ℝ) /
        ((Fintype.card V).choose 2 : ℝ) ∂P =
      2 * bernoulliMean p * (1 - bernoulliMean p) * (1 - graphTotalCorr p ρe) := by
  have hC : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hcard)
  rw [integral_div, integral_fullDisagreements_refl_of_isCorrelatedBernoulliPair h,
    mul_div_cancel_left₀ _ hC.ne']

/-- On a vertex set of size at least `2`, the central second moment of the normalized ground-truth
disagreement count `𝒟'(id) / C(|V|, 2)` around `2 μ (1 - μ) (1 - ϱ_T)` is at most
`1 / (4 * C(|V|, 2))`. -/
theorem integral_sub_normalized_fullDisagreements_refl_sq_le
    (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂) (hcard : 2 ≤ Fintype.card V) :
    ∫ ω, ((fullDisagreements (G₁ ω) (G₂ ω) (Equiv.refl V) : ℝ) /
          ((Fintype.card V).choose 2 : ℝ) -
        2 * bernoulliMean p * (1 - bernoulliMean p) * (1 - graphTotalCorr p ρe)) ^ 2 ∂P ≤
      1 / (4 * ((Fintype.card V).choose 2 : ℝ)) := by
  classical
  set m : ℝ := 2 * bernoulliMean p * (1 - bernoulliMean p) * (1 - graphTotalCorr p ρe)
  rw [integral_pair_of_isCorrelatedBernoulliPair h
    (fun x ↦ ((fullDisagreements x.1 x.2 (Equiv.refl V) : ℝ) /
      ((Fintype.card V).choose 2 : ℝ) - m) ^ 2)]
  let g₂ : Bool × Bool → ℝ := fun b ↦ if b.1 != b.2 then 1 else 0
  have hg₂ : ∀ b : Bool × Bool, g₂ b ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> norm_num [g₂]
  refine integral_sub_mean_sq_of_edgePair_avg hcard g₂ hg₂
    (fun x ↦ (fullDisagreements x.1 x.2 (Equiv.refl V) : ℝ) / ((Fintype.card V).choose 2 : ℝ))
    (fun x ↦ ?_) m
    (integral_normalized_fullDisagreements_refl (isCorrelatedBernoulliPair_fst_snd p ρe) hcard)
  congr 1
  rw [cast_fullDisagreements_real_eq_sum,
    Finset.sum_subtype (nonDiagSym2Finset V) (fun _ ↦ mem_nonDiagSym2Finset_iff)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeDisagreement_def]
  by_cases h1 : e.1 ∈ x.1.edgeSet <;> by_cases h2 : e.1 ∈ x.2.edgeSet <;>
    simp [g₂, e.2, h1, h2]

end FiniteSampleMoments

/-! ### 3. Almost-sure strong consistency of full alignment strength -/

section StrongConsistency

private lemma two_mul_choose_two_add_two (k : ℕ) :
    2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right, mul_add, ih]
    ring

private lemma summable_one_div_choose_two :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (n.choose 2 : ℝ)) := by
  have hpow : Summable (fun n : ℕ ↦ 4 * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two).mul_left 4
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hpow
  rcases lt_or_ge n 2 with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, div_zero]
    positivity
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hc : 2 * ((k + 2).choose 2 : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two_add_two k
    have hk_ge : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hc' : 2 * ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
      push_cast at hc; exact hc
    have hn_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have h4c : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 2).choose 2 : ℝ) := by
      rw [hn_cast]; nlinarith
    have hc_pos : (0 : ℝ) < ((k + 2).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hge)
    rw [mul_one_div, div_le_div_iff₀ hc_pos (sq_pos_of_pos hk_pos)]
    linarith

private lemma integrable_sub_sq_of_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hX_Icc : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ (X ω - c) ^ 2) P :=
  Integrable.of_bound ((hX.sub measurable_const).pow_const 2).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hX_Icc ω).1, (hX_Icc ω).2, hc.1, hc.2])

private lemma tendsto_ae_sub_zero_of_integral_sub_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {m : ℕ → ℝ}
    (h_int : ∀ᶠ n in atTop, Integrable (fun ω ↦ (Y n ω - m n) ^ 2) P)
    (h_sq : ∀ᶠ n in atTop, ∫ ω, (Y n ω - m n) ^ 2 ∂P ≤ 1 / (4 * (n.choose 2 : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω - m n) atTop (nhds 0) := by
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Y n ω - m n| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_int.and (h_sq.and (eventually_ge_atTop 2)))
    let s : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |Y n ω - m n|}
    have hmeas_le : ∀ n : ℕ, P (s n) ≤
        (if n < N then (1 : ℝ≥0∞) else 0) +
          ENNReal.ofReal ((1 / (4 * ε ^ 2)) * ((1 : ℝ) / (n.choose 2 : ℝ))) := fun n ↦ by
      by_cases hn : n < N
      · simp only [hn, ↓reduceIte]
        exact (measure_mono (Set.subset_univ _)).trans (by simp)
      · simp only [hn, ↓reduceIte, zero_add]
        obtain ⟨hint_n, hsq_n, _⟩ := hN n (not_lt.mp hn)
        have hset : s n = {ω | ε ^ 2 ≤ (Y n ω - m n) ^ 2} := by
          ext ω
          simp only [s, Set.mem_ofPred_eq, ← sq_abs (Y n ω - m n)]
          exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
            fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) h⟩
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
          (Eventually.of_forall fun ω ↦ sq_nonneg (Y n ω - m n)) hint_n (ε ^ 2)
        rw [← hset] at hmarkov
        have hreal_le : P.real (s n) ≤ (1 / (4 * ε ^ 2)) * ((1 : ℝ) / (n.choose 2 : ℝ)) := by
          have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
          rw [← le_div_iff₀' hε2] at hmarkov
          refine hmarkov.trans ((div_le_div_of_nonneg_right hsq_n hε2.le).trans_eq ?_)
          field_simp [hε.ne']
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hreal_le
    have htsum_fin : (∑' n : ℕ, P (s n)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmeas_le)
      rw [tsum_add]
      refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
      · rw [tsum_eq_sum (s := Finset.range N)
          (fun n hn ↦ ite_eq_right (by simpa [Finset.mem_range] using hn))]
        exact (ENNReal.sum_lt_top.mpr fun n hn ↦ by simp [Finset.mem_range.mp hn]).ne
      · have hsum_c : Summable (fun n : ℕ ↦
            (1 / (4 * ε ^ 2)) * ((1 : ℝ) / (n.choose 2 : ℝ))) :=
          summable_one_div_choose_two.mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_c]
        exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum_fin] with ω hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN n hn).trans hk

private lemma tendsto_one_sub_div_sub_of_tendsto
    {d₁ d₂ A μ ρT : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hμ_Icc : ∀ n, μ n ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ᶠ n in atTop, δ ≤ μ n ∧ μ n ≤ 1 - δ)
    (hρT : ∀ᶠ n in atTop, ρT n ∈ Set.Icc (0 : ℝ) 1)
    (hd₁ : Tendsto (fun n ↦ d₁ n - μ n) atTop (nhds 0))
    (hd₂ : Tendsto (fun n ↦ d₂ n - μ n) atTop (nhds 0))
    (hA : Tendsto (fun n ↦ A n - 2 * μ n * (1 - μ n) * (1 - ρT n)) atTop (nhds 0)) :
    Tendsto
      (fun n ↦ 1 - A n / (d₁ n * (1 - d₂ n) + (1 - d₁ n) * d₂ n) - ρT n)
      atTop (nhds 0) := by
  let B : ℕ → ℝ := fun n ↦ d₁ n * (1 - d₂ n) + (1 - d₁ n) * d₂ n
  let B₀ : ℕ → ℝ := fun n ↦ 2 * μ n * (1 - μ n)
  let A₀ : ℕ → ℝ := fun n ↦ 2 * μ n * (1 - μ n) * (1 - ρT n)
  have hB_diff : Tendsto (fun n ↦ B n - B₀ n) atTop (nhds 0) := by
    have hupper : Tendsto
        (fun n ↦ |d₁ n - μ n| + |d₂ n - μ n| + 2 * |d₁ n - μ n| * |d₂ n - μ n|)
        atTop (nhds 0) := by
      simpa using (hd₁.abs.add hd₂.abs).add ((tendsto_const_nhds.mul hd₁.abs).mul hd₂.abs)
    refine squeeze_zero_norm (fun n ↦ ?_) hupper
    have hid : B n - B₀ n =
        (1 - 2 * μ n) * (d₁ n - μ n) + (1 - 2 * μ n) * (d₂ n - μ n) -
          2 * (d₁ n - μ n) * (d₂ n - μ n) := by
      dsimp only [B, B₀]; ring
    have hp := hμ_Icc n
    have h12 : |1 - 2 * μ n| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    rw [Real.norm_eq_abs, hid]
    calc |(1 - 2 * μ n) * (d₁ n - μ n) + (1 - 2 * μ n) * (d₂ n - μ n) -
            2 * (d₁ n - μ n) * (d₂ n - μ n)|
        ≤ |(1 - 2 * μ n) * (d₁ n - μ n) + (1 - 2 * μ n) * (d₂ n - μ n)| +
            |2 * (d₁ n - μ n) * (d₂ n - μ n)| := abs_sub _ _
      _ ≤ |(1 - 2 * μ n) * (d₁ n - μ n)| + |(1 - 2 * μ n) * (d₂ n - μ n)| +
            2 * |d₁ n - μ n| * |d₂ n - μ n| := by
          gcongr
          · exact abs_add_le _ _
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 1 * |d₁ n - μ n| + 1 * |d₂ n - μ n| + 2 * |d₁ n - μ n| * |d₂ n - μ n| := by
          rw [abs_mul, abs_mul]; gcongr
      _ = |d₁ n - μ n| + |d₂ n - μ n| + 2 * |d₁ n - μ n| * |d₂ n - μ n| := by ring
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hB_near : ∀ᶠ n in atTop, |B n - B₀ n| < δ ^ 2 :=
    ((Metric.tendsto_nhds.mp hB_diff) (δ ^ 2) hδ2).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  have hupper_final : Tendsto (fun n ↦ (|B n - B₀ n| + |A n - A₀ n|) / δ ^ 2) atTop (nhds 0) := by
    simpa using (hB_diff.abs.add hA.abs).div_const (δ ^ 2)
  refine squeeze_zero_norm' ((hμ.and (hρT.and hB_near)).mono fun n ⟨hμn, hρTn, hBn_near⟩ ↦ ?_)
    hupper_final
  have hB₀_ge : 2 * δ ^ 2 ≤ B₀ n := by dsimp only [B₀]; nlinarith [hμn.1, hμn.2, hδ]
  have hBn_ge : δ ^ 2 ≤ B n := by linarith [(abs_lt.mp hBn_near).1]
  have hBn_pos : 0 < B n := lt_of_lt_of_le hδ2 hBn_ge
  have h1ρT : |1 - ρT n| ≤ 1 := abs_le.mpr ⟨by linarith [hρTn.2], by linarith [hρTn.1]⟩
  have hfrac : 1 - A n / B n - ρT n =
      ((1 - ρT n) * (B n - B₀ n) - (A n - A₀ n)) / B n := by
    dsimp only [A₀, B₀]
    field_simp [hBn_pos.ne']
    ring
  change ‖1 - A n / B n - ρT n‖ ≤ _
  rw [Real.norm_eq_abs, hfrac, abs_div, abs_of_pos hBn_pos]
  calc |(1 - ρT n) * (B n - B₀ n) - (A n - A₀ n)| / B n
      ≤ (|1 - ρT n| * |B n - B₀ n| + |A n - A₀ n|) / B n := by
        gcongr; exact (abs_sub _ _).trans_eq (by rw [abs_mul])
    _ ≤ (1 * |B n - B₀ n| + |A n - A₀ n|) / B n := by gcongr
    _ = (|B n - B₀ n| + |A n - A₀ n|) / B n := by ring
    _ ≤ (|B n - B₀ n| + |A n - A₀ n|) / δ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hδ2 hBn_ge

private lemma integrable_fullDensity_sub_bernoulliMean_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Type*} [Fintype W] (p : Sym2 W → unitInterval) {G : Ω → SimpleGraph W}
    (hG : Measurable G) :
    Integrable (fun ω ↦ (fullDensity (G ω) - bernoulliMean p) ^ 2) P := by
  have : Countable W := Finite.to_countable
  have : Countable (SimpleGraph W) := Finite.to_countable
  exact integrable_sub_sq_of_mem_Icc ((measurable_of_countable fullDensity).comp hG)
    (fun ω ↦ fullDensity_mem_Icc (G ω)) (bernoulliMean_mem_Icc p)

private lemma two_mul_one_sub_mul_one_sub_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    2 * a * (1 - a) * (1 - b) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (mul_nonneg (by linarith [ha.1]) (by linarith [ha.2])) (by linarith [hb.2]),
    ?_⟩
  have h2a : 2 * a * (1 - a) ≤ 1 := by nlinarith [sq_nonneg (2 * a - 1)]
  calc 2 * a * (1 - a) * (1 - b)
      ≤ 1 * 1 := mul_le_mul h2a (by linarith [hb.1]) (by linarith [hb.2]) zero_le_one
    _ = 1 := one_mul 1

private lemma normalized_fullDisagreements_mem_Icc {V₁ V₂ : Type*} [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : V₁ ≃ V₂) :
    ((fullDisagreements G₁ G₂ φ : ℝ) / ((Fintype.card V₁).choose 2 : ℝ)) ∈
      Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc]
  have hle : (fullDisagreements G₁ G₂ φ : ℝ) ≤ ((Fintype.card V₁).choose 2 : ℝ) :=
    Nat.cast_le.mpr (fullDisagreements_le_choose_two G₁ G₂ φ)
  have hnn : (0 : ℝ) ≤ ((Fintype.card V₁).choose 2 : ℝ) := Nat.cast_nonneg _
  exact ⟨div_nonneg (Nat.cast_nonneg _) hnn, div_le_one_of_le₀ hle hnn⟩

private lemma integrable_normalized_fullDisagreements_sub_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Type*} [Fintype W] {p : Sym2 W → unitInterval} {ρe : unitInterval}
    {G₁ G₂ : Ω → SimpleGraph W} (h : IsCorrelatedBernoulliPair P p ρe G₁ G₂)
    (hμ0 : bernoulliMean p ≠ 0) (hμ1 : bernoulliMean p ≠ 1) :
    Integrable (fun ω ↦
      ((fullDisagreements (G₁ ω) (G₂ ω) (Equiv.refl W) : ℝ) /
          ((Fintype.card W).choose 2 : ℝ) -
        2 * bernoulliMean p * (1 - bernoulliMean p) * (1 - graphTotalCorr p ρe)) ^ 2) P := by
  have : Countable W := Finite.to_countable
  obtain ⟨hG₁, hG₂, _⟩ := isCorrelatedBernoulliPair_iff_map_eq.mp h
  let fDis : SimpleGraph W × SimpleGraph W → ℝ := fun x ↦
    (fullDisagreements x.1 x.2 (Equiv.refl W) : ℝ) / ((Fintype.card W).choose 2 : ℝ)
  exact integrable_sub_sq_of_mem_Icc ((measurable_of_countable fDis).comp (hG₁.prodMk hG₂))
    (fun ω ↦ normalized_fullDisagreements_mem_Icc (G₁ ω) (G₂ ω) (Equiv.refl W))
    (two_mul_one_sub_mul_one_sub_mem_Icc (bernoulliMean_mem_Icc p)
      (graphTotalCorr_mem_Icc hμ0 hμ1 ρe))

/-- **Eventual strong consistency of full alignment strength**: if eventually `|V n| = n`,
`(G₁ n, G₂ n)` has the correlated Bernoulli random graph distribution with parameters `(p n, ρe n)`,
and `bernoulliMean (p n)` stays in `[δ, 1 - δ]` for some `δ > 0`, then
`fullAlignmentStrength (G₁ n ω) (G₂ n ω) (Equiv.refl (V n)) - graphTotalCorr (p n) (ρe n) → 0`
almost surely as `n → ∞`, without requiring any independence across `n`. -/
theorem tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (hcard : ∀ᶠ n in atTop, Fintype.card (V n) = n)
    {p : (n : ℕ) → Sym2 (V n) → unitInterval} {ρe : ℕ → unitInterval}
    {G₁ G₂ : (n : ℕ) → Ω → SimpleGraph (V n)}
    (hLaw : ∀ᶠ n in atTop, IsCorrelatedBernoulliPair P (p n) (ρe n) (G₁ n) (G₂ n))
    (hμ : ∃ δ > 0, ∀ᶠ n in atTop,
      δ ≤ bernoulliMean (p n) ∧ bernoulliMean (p n) ≤ 1 - δ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ fullAlignmentStrength (G₁ n ω) (G₂ n ω) (Equiv.refl (V n)) -
        graphTotalCorr (p n) (ρe n))
      atTop (nhds 0) := by
  obtain ⟨δ, hδ, hμ_ev⟩ := hμ
  have hbase := hcard.and (hLaw.and ((eventually_ge_atTop 2).and hμ_ev))
  have hρT_ev : ∀ᶠ n in atTop, graphTotalCorr (p n) (ρe n) ∈ Set.Icc (0 : ℝ) 1 :=
    hμ_ev.mono fun n hμn ↦
      graphTotalCorr_mem_Icc (by linarith [hμn.1]) (by linarith [hμn.2]) (ρe n)
  have hd₁ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fullDensity (G₁ n ω) - bernoulliMean (p n))
      atTop (nhds 0) := by
    refine tendsto_ae_sub_zero_of_integral_sub_sq_le
      (hbase.mono fun n ⟨_, hL, _, _⟩ ↦ ?_) (hbase.mono fun n ⟨hc, hL, hn2, _⟩ ↦ ?_)
    · exact integrable_fullDensity_sub_bernoulliMean_sq (p n)
        (isCorrelatedBernoulliPair_iff_map_eq.mp hL).1
    · have hcard_n : 2 ≤ Fintype.card (V n) := by omega
      simpa only [hc] using integral_sub_bernoulliMean_sq_fst_le hL hcard_n
  have hd₂ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fullDensity (G₂ n ω) - bernoulliMean (p n))
      atTop (nhds 0) := by
    refine tendsto_ae_sub_zero_of_integral_sub_sq_le
      (hbase.mono fun n ⟨_, hL, _, _⟩ ↦ ?_) (hbase.mono fun n ⟨hc, hL, hn2, _⟩ ↦ ?_)
    · exact integrable_fullDensity_sub_bernoulliMean_sq (p n)
        (isCorrelatedBernoulliPair_iff_map_eq.mp hL).2.1
    · have hcard_n : 2 ≤ Fintype.card (V n) := by omega
      simpa only [hc] using integral_sub_bernoulliMean_sq_snd_le hL hcard_n
  have hA : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (fullDisagreements (G₁ n ω) (G₂ n ω) (Equiv.refl (V n)) : ℝ) /
          ((Fintype.card (V n)).choose 2 : ℝ) -
        2 * bernoulliMean (p n) * (1 - bernoulliMean (p n)) *
          (1 - graphTotalCorr (p n) (ρe n)))
      atTop (nhds 0) := by
    refine tendsto_ae_sub_zero_of_integral_sub_sq_le
      (hbase.mono fun n ⟨_, hL, _, hμn⟩ ↦
        integrable_normalized_fullDisagreements_sub_sq hL
          (by linarith [hμn.1]) (by linarith [hμn.2]))
      (hbase.mono fun n ⟨hc, hL, hn2, _⟩ ↦ ?_)
    have hcard_n : 2 ≤ Fintype.card (V n) := by omega
    simpa only [hc] using integral_sub_normalized_fullDisagreements_refl_sq_le hL hcard_n
  filter_upwards [hd₁, hd₂, hA] with ω hd₁ω hd₂ω hAω
  simp_rw [fullAlignmentStrength_eq_density_formula]
  exact tendsto_one_sub_div_sub_of_tendsto hδ (fun n ↦ bernoulliMean_mem_Icc (p n))
    hμ_ev hρT_ev hd₁ω hd₂ω hAω

/-- **Strong consistency of full alignment strength**: on any probability space carrying correlated
Bernoulli random graph pairs `(G₁ n, G₂ n)` on `n`-vertex sets `V n` for every `n ≥ 1`, if the
Bernoulli means `bernoulliMean (p n)` are uniformly bounded away from `0` and `1` across all
`n ≥ 2`, then `fullAlignmentStrength (G₁ n ω) (G₂ n ω) (Equiv.refl (V n)) - graphTotalCorr (p n)
(ρe n)` converges almost surely to `0` as `n → ∞`. -/
theorem tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {p : (n : ℕ) → Sym2 (V n) → unitInterval} {ρe : ℕ → unitInterval}
    {G₁ G₂ : (n : ℕ) → Ω → SimpleGraph (V n)}
    (hLaw : ∀ n, 1 ≤ n → IsCorrelatedBernoulliPair P (p n) (ρe n) (G₁ n) (G₂ n))
    (hμ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₂ < 1 ∧ ∀ n, 2 ≤ n → bernoulliMean (p n) ∈ Set.Icc c₁ c₂) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ fullAlignmentStrength (G₁ n ω) (G₂ n ω) (Equiv.refl (V n)) -
        graphTotalCorr (p n) (ρe n))
      atTop (nhds 0) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hIcc⟩ := hμ
  refine tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr_eventually
    (eventually_atTop.mpr ⟨1, hcard⟩) (eventually_atTop.mpr ⟨1, hLaw⟩)
    ⟨min c₁ (1 - c₂), lt_min hc₁ (sub_pos.mpr hc₂), eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  exact ⟨(min_le_left _ _).trans (hIcc n hn).1,
    (hIcc n hn).2.trans (by linarith [min_le_right c₁ (1 - c₂)])⟩

/-- **Strong consistency of full alignment strength across isomorphic vertex types**: for sequences
of `n`-vertex types `V₁ n`, `V₂ n` linked by ground-truth bijections `φStar n : V₁ n ≃ V₂ n` such
that `(G₁ n ω, (G₂ n ω).comap (φStar n))` is a correlated Bernoulli pair with Bernoulli mean
uniformly bounded away from `0` and `1`, `fullAlignmentStrength (G₁ n ω) (G₂ n ω) (φStar n) -
graphTotalCorr (p n) (ρe n)` converges almost surely to `0` as `n → ∞`. -/
theorem tendsto_ae_fullAlignmentStrength_φStar_sub_graphTotalCorr
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V₁ V₂ : ℕ → Type*} [∀ n, Fintype (V₁ n)] [∀ n, Fintype (V₂ n)]
    {φStar : (n : ℕ) → V₁ n ≃ V₂ n}
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V₁ n) = n)
    {p : (n : ℕ) → Sym2 (V₁ n) → unitInterval} {ρe : ℕ → unitInterval}
    {G₁ : (n : ℕ) → Ω → SimpleGraph (V₁ n)}
    {G₂ : (n : ℕ) → Ω → SimpleGraph (V₂ n)}
    (hLaw : ∀ n, 1 ≤ n →
      IsCorrelatedBernoulliPair P (p n) (ρe n) (G₁ n) (fun ω ↦ (G₂ n ω).comap (φStar n)))
    (hμ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₂ < 1 ∧ ∀ n, 2 ≤ n → bernoulliMean (p n) ∈ Set.Icc c₁ c₂) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ fullAlignmentStrength (G₁ n ω) (G₂ n ω) (φStar n) -
        graphTotalCorr (p n) (ρe n))
      atTop (nhds 0) := by
  simpa only [fullAlignmentStrength_comap_refl] using
    tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr hcard hLaw hμ

end StrongConsistency

/-! ### 4. Concrete intended-domain witness on an infinite product probability space -/

section ConcreteWitness

/-- Heterogeneous star-structured edge-probability assignment on `Fin n`: unordered pairs incident
to vertex `0` have edge probability `1 / 4`, and all other pairs have edge probability `3 / 4`. -/
noncomputable def heterogeneousStarParam (n : ℕ) : Sym2 (Fin n) → unitInterval :=
  Sym2.lift ⟨fun i j : Fin n ↦
    if i.1 = 0 ∨ j.1 = 0 then ⟨1 / 4, by norm_num, by norm_num⟩
    else ⟨3 / 4, by norm_num, by norm_num⟩,
    fun i j ↦ by simp only [or_comm]⟩

/-- Definitional unfolding of `Papers.«arxiv-2103.00624».heterogeneousStarParam`. -/
theorem heterogeneousStarParam_def (n : ℕ) :
    heterogeneousStarParam n = Sym2.lift ⟨fun i j : Fin n ↦
      if i.1 = 0 ∨ j.1 = 0 then ⟨1 / 4, by norm_num, by norm_num⟩
      else ⟨3 / 4, by norm_num, by norm_num⟩,
      fun i j ↦ by simp only [or_comm]⟩ := rfl

/-- Evaluation of `heterogeneousStarParam n` on an unordered pair `s(i, j)`. -/
@[simp, grind =]
theorem heterogeneousStarParam_mk {n : ℕ} (i j : Fin n) :
    (heterogeneousStarParam n s(i, j) : ℝ) = if i.1 = 0 ∨ j.1 = 0 then 1 / 4 else 3 / 4 := by
  rw [heterogeneousStarParam_def, Sym2.lift_mk]
  dsimp only
  split_ifs <;> rfl

/-- For every `n ≥ 2`, `bernoulliMean (heterogeneousStarParam n)` lies in `[1 / 4, 3 / 4]`. -/
theorem bernoulliMean_heterogeneousStarParam_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    bernoulliMean (heterogeneousStarParam n) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hC : (0 : ℝ) < ((Fintype.card (Fin n)).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hcard)
  have hpt : ∀ e ∈ nonDiagSym2Finset (Fin n),
      (1 / 4 : ℝ) ≤ (heterogeneousStarParam n e : ℝ) ∧
        (heterogeneousStarParam n e : ℝ) ≤ 3 / 4 := fun e _ ↦ by
    induction e using Sym2.ind with | _ i j =>
    rw [heterogeneousStarParam_mk]
    split_ifs <;> constructor <;> norm_num
  rw [bernoulliMean_def, Set.mem_Icc, le_div_iff₀ hC, div_le_iff₀ hC]
  refine ⟨?_, ?_⟩
  · calc (1 / 4 : ℝ) * ((Fintype.card (Fin n)).choose 2 : ℝ)
        = ∑ _e ∈ nonDiagSym2Finset (Fin n), (1 / 4 : ℝ) := by
          rw [Finset.sum_const, card_nonDiagSym2Finset, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ nonDiagSym2Finset (Fin n), (heterogeneousStarParam n e : ℝ) :=
          Finset.sum_le_sum fun e he ↦ (hpt e he).1
  · calc ∑ e ∈ nonDiagSym2Finset (Fin n), (heterogeneousStarParam n e : ℝ)
        ≤ ∑ _e ∈ nonDiagSym2Finset (Fin n), (3 / 4 : ℝ) :=
          Finset.sum_le_sum fun e he ↦ (hpt e he).2
      _ = (3 / 4 : ℝ) * ((Fintype.card (Fin n)).choose 2 : ℝ) := by
          rw [Finset.sum_const, card_nonDiagSym2Finset, nsmul_eq_mul, mul_comm]

/-- For every `n ≥ 3`, `heterogeneousStarParam n` has strictly positive heterogeneity correlation
`0 < heterogeneityCorr (heterogeneousStarParam n)` (strictly outside the homogeneous Erdős–Rényi
subfamily). -/
theorem heterogeneityCorr_heterogeneousStarParam_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < heterogeneityCorr (heterogeneousStarParam n) := by
  have hIcc := bernoulliMean_heterogeneousStarParam_mem_Icc (by omega : 2 ≤ n)
  have hμ0 : bernoulliMean (heterogeneousStarParam n) ≠ 0 := by linarith [hIcc.1]
  have hμ1 : bernoulliMean (heterogeneousStarParam n) ≠ 1 := by linarith [hIcc.2]
  have hnonneg := (heterogeneityCorr_mem_Icc hμ0 hμ1).1
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ ?_)
  have hconst := (heterogeneityCorr_eq_zero_iff hμ0 hμ1).mp hzero
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have hnd₀₁ : ¬ (s(v₀, v₁)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]; exact Fin.ne_of_val_ne (by simp [v₀, v₁])
  have hnd₁₂ : ¬ (s(v₁, v₂)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]; exact Fin.ne_of_val_ne (by simp [v₁, v₂])
  have hEq := congrArg (Subtype.val : unitInterval → ℝ) (hconst s(v₀, v₁) s(v₁, v₂) hnd₀₁ hnd₁₂)
  simp only [heterogeneousStarParam_mk, v₀, v₁, v₂] at hEq
  norm_num at hEq

/-- Coordinate projections at every level `n : ℕ` on the infinite product space
`Measure.infinitePi (fun n ↦ correlatedBernoulliMeasure (V n) (p n) (ρe n))` satisfy
`IsCorrelatedBernoulliPair`. -/
theorem isCorrelatedBernoulliPair_infinitePi_eval
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (p : (n : ℕ) → Sym2 (V n) → unitInterval) (ρe : ℕ → unitInterval) (n : ℕ) :
    IsCorrelatedBernoulliPair
      (Measure.infinitePi (fun k ↦ correlatedBernoulliMeasure (V k) (p k) (ρe k)))
      (p n) (ρe n) (fun ω ↦ (ω n).1) (fun ω ↦ (ω n).2) := by
  refine isCorrelatedBernoulliPair_iff_map_eq.mpr
    ⟨measurable_fst.comp (measurable_pi_apply n),
     measurable_snd.comp (measurable_pi_apply n), ?_⟩
  exact Measure.infinitePi_map_eval (fun k ↦ correlatedBernoulliMeasure (V k) (p k) (ρe k)) n

/-- **Concrete intended-domain strong-consistency instantiation**: on the infinite product
probability space of correlated Bernoulli random graph pairs on `Fin n` with heterogeneous
star-structured edge parameters `heterogeneousStarParam n` (which satisfy `ϱ_h > 0` for all
`n ≥ 3` and `μ ∈ [1 / 4, 3 / 4]` for all `n ≥ 2`) and any edge-correlation sequence
`ρe : ℕ → unitInterval`, full alignment strength along `Equiv.refl (Fin n)` minus `graphTotalCorr`
converges almost surely to `0`. -/
theorem tendsto_ae_fullAlignmentStrength_heterogeneousStarParam_infinitePi
    (ρe : ℕ → unitInterval) :
    ∀ᵐ ω ∂Measure.infinitePi
        (fun n : ℕ ↦ correlatedBernoulliMeasure (Fin n) (heterogeneousStarParam n) (ρe n)),
      Tendsto
        (fun n ↦ fullAlignmentStrength (ω n).1 (ω n).2 (Equiv.refl (Fin n)) -
          graphTotalCorr (heterogeneousStarParam n) (ρe n))
        atTop (nhds 0) :=
  tendsto_ae_fullAlignmentStrength_sub_graphTotalCorr
    (V := Fin)
    (fun n _ ↦ Fintype.card_fin n)
    (fun n _ ↦ isCorrelatedBernoulliPair_infinitePi_eval heterogeneousStarParam ρe n)
    ⟨1 / 4, 3 / 4, by norm_num, by norm_num,
      fun n hn ↦ bernoulliMean_heterogeneousStarParam_mem_Icc hn⟩

end ConcreteWitness

end Papers.arxiv_2103_00624
