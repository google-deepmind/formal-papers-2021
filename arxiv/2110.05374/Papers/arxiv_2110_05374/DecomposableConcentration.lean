module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2110_05374.FractionalCover

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2110_05374.MartonCoupling

/-!
# Concentration for Forest-Decomposable Functions, Janson's Bound, and Vertex Arboricity

Formalizes concentration for forest-decomposable `c`-Lipschitz observables, interval-bounded
sums, Janson's inequality
(`\label{Janson inequality}` / `\label{eq:janson}`), the `K_3 ⊔ 6 K_1` example, and vertex
arboricity bounds in *When Janson meets McDiarmid: Bounded difference
inequalities under graph-dependence* (`arXiv:2110.05374v2`, Rui-Ray Zhang;
`main1.tex`), proved under standard Lean axioms.

## Main declarations

- `mgf_le_of_isForestDecomposable`, `hasSubgaussianMGF_of_isForestDecomposable`,
  `decomposable_bounded_differences_inequality`, `sum_bounded_differences_inequality`,
  `janson_concentration_inequality`.
- `exampleGraph`, `exampleGraph_fractionalChromaticNumber`, `exampleF1`, `exampleF2`,
  `exampleF3`, `exampleWeight`, `exampleWeight_isFractionalForestCover`,
  `exampleGraph_forestCoverBound_eq`, `exampleGraph_forestDecompConst_le`,
  `exampleGraph_forestDecompConst_lt_janson`, `exampleGraph_sum_tail_le`.
- `exampleMeasure`, `exampleX`, `isStrongDependencyGraph_exampleX`, `exampleX_sum_tail_le`.
- `vertexArboricity`, `exists_acyclic_partition_eq_vertexArboricity`,
  `vertexArboricity_eq_one_iff_isAcyclic`, `fractionalVertexArboricity`,
  `exists_isFractionalForestCover_eq_fractionalVertexArboricity`,
  `fractionalVertexArboricity_le_vertexArboricity`,
  `fractionalVertexArboricity_le_fractionalChromaticNumber`,
  `fractionalVertexArboricity_eq_one_iff_isAcyclic`,
  `forestDecompConst_le_four_mul_fractionalVertexArboricity_mul_card_sq`.

## Source correspondence & errata

Corresponds to `main1.tex` (`arXiv:2110.05374v2`):
- Section 1, Theorem `\label{Janson inequality}` / Eq. `\label{eq:janson}` (lines 283--295):
  `janson_concentration_inequality`.
- Section 2.2, Theorem `\label{decom}` / Eq. `\label{T}` (lines 452--469, proof lines 1111--1154):
  `mgf_le_of_isForestDecomposable`, `hasSubgaussianMGF_of_isForestDecomposable`,
  `decomposable_bounded_differences_inequality`.
- Section 2.2.1, Corollary `\label{sum}` (lines 524--545): `sum_bounded_differences_inequality`.
- Section 2.2.1, Example (`K_3 ⊔ 6 K_1`, lines 549--608): `exampleGraph` through
  `exampleX_sum_tail_le`.
- Section 4, vertex arboricity `a(G)` and fractional vertex arboricity `a_f(G)` (lines 1173--1185):
  `vertexArboricity`, `fractionalVertexArboricity`, and comparison bounds.
Errata: None.
-/

public section

namespace Papers.arxiv_2110_05374

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Induced-Forest MGF Bridge and Decomposable Concentration -/

private lemma abs_integral_le_of_abs_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [IsProbabilityMeasure ν] {h : Ω₀ → ℝ} {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) : |∫ ω, h ω ∂ν| ≤ B :=
  abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg (Filter.Eventually.of_forall
    fun _ ↦ abs_nonneg _) (integrable_const _) (Filter.Eventually.of_forall hB)).trans_eq (by simp)

private lemma integrable_exp_sub_mean {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [IsProbabilityMeasure ν] {h : Ω₀ → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ ω, |h ω| ≤ B)
    (r : ℝ) : Integrable (fun ω ↦ Real.exp (r * (h ω - ∫ ω', h ω' ∂ν))) ν := by
  refine Integrable.of_bound (Real.measurable_exp.comp
    (measurable_const.mul (hm.sub measurable_const))).aestronglyMeasurable
    (Real.exp (|r| * (2 * B))) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((abs_sub_le (h ω) 0 _).trans ?_) (abs_nonneg r)
  simp only [sub_zero, zero_sub, abs_neg]; linarith [hB ω, abs_integral_le_of_abs_le (ν := ν) hB]

private lemma mgf_le_of_isAcyclic {V Ω₀ : Type*} [Finite V] [MeasurableSpace Ω₀]
    {α : V → Type*} [∀ v, MeasurableSpace (α v)] [∀ v, StandardBorelSpace (α v)]
    {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G X μ) (F : Finset V)
    (hF : (G.induce (F : Set V)).IsAcyclic) {c : V → ℝ}
    {g : (∀ u : F, α u.1) → ℝ} (hg_meas : Measurable g)
    (hg_lip : IsHammingLipschitz g (fun u : F ↦ c u.1)) (s : ℝ) :
    ∫ ω, Real.exp (s * (g (fun u : F ↦ X u.1 ω) - ∫ ω', g (fun u : F ↦ X u.1 ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * forestVarianceCost G c F) := by
  let _ := Fintype.ofFinite V
  let G' := G.induce (F : Set V); let X' : ∀ u : F, Ω₀ → α u.1 := fun u ω ↦ X u.1 ω
  let c' : F → ℝ := fun u ↦ c u.1; have hdep' := isStrongDependencyGraph_induce hdep (F : Set V)
  have hg'_meas : Measurable (forestReindexedObs G' c' g) := by
    rw [forestReindexedObs_def]
    exact hg_meas.comp (MeasurableEquiv.piCongrLeft _ (forestOrder G' c')).measurable
  have hg'_lip : IsHammingLipschitz (forestReindexedObs G' c' g)
      (fun j ↦ c' (forestOrder G' c' j)) := by
    rw [forestReindexedObs_def]; exact hg_lip.comp_piCongrLeft (forestOrder G' c')
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hmgf := mcdiarmid_martingale_mgf_le_of_ae (Y := forestReindexedVec G' c' X') (μ := μ)
    hg'_meas (fun y ↦ hg'_lip.abs_le_sum_add_abs (vecY (forestReindexedVec G' c' X') ω₀) y)
    (fun j ↦ by rw [forestReindexedVec_def]; exact hdep'.measurable _)
    (stepCost_nonneg hF fun u ↦ hg_lip.nonneg u)
    (condExpPrefix_sub_le_stepCost hF hdep' hg_meas hg_lip) s
  simp_rw [forestReindexedObs_vecY] at hmgf
  have _ := Fintype.ofFinite G'.edgeSet; have _ := Fintype.ofFinite G'.ConnectedComponent
  refine hmgf.trans_eq (congrArg (fun r ↦ Real.exp (s ^ 2 / 8 * r)) ?_)
  simp_rw [stepCost_def]
  exact (sum_step_variance_eq_compMin_add_edgeFinset hF c').trans
    (forestVarianceCost_eq_compMin_add_edgeFinset G c F).symm

section Core

variable {V Ω₀ : Type*} [Fintype V] [MeasurableSpace Ω₀] {α : V → Type*}
  [∀ v, MeasurableSpace (α v)] [∀ v, StandardBorelSpace (α v)]

private lemma mgf_le_of_isForestDecomposable_cover {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    {f : (∀ v, α v) → ℝ} {c : V → ℝ} (hf_dec : IsForestDecomposable G f c)
    {w : Finset V → ℝ} (hw : IsFractionalForestCover G w) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * forestCoverBound G c w) := by
  classical
  obtain ⟨g, hg, hsum⟩ := ((isForestDecomposable_def G f c).mp hf_dec).2 w hw
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let Xv (ω : Ω₀) : ∀ v, α v := fun v ↦ X v ω; let m : ℝ := ∫ ω', f (Xv ω') ∂μ
  let XF (F : acyclicFinsets G) (ω : Ω₀) : ℝ := g F (fun i : F.1 ↦ X i.1 ω)
  let YF (F : acyclicFinsets G) (ω : Ω₀) : ℝ := XF F ω - ∫ ω', XF F ω' ∂μ
  have hdiff (ω : Ω₀) : f (Xv ω) - m = ∑ F : acyclicFinsets G, w F.1 * YF F ω := by
    have hmean : m = ∑ F : acyclicFinsets G, w F.1 * ∫ ω', XF F ω' ∂μ := by
      simp_rw [m, Xv, hsum]
      rw [integral_finsetSum _ fun F _ ↦ (integrable_comp_of_isHammingLipschitz
        (fun i : F.1 ↦ hdep.measurable i.1) (hg F).1 (hg F).2).const_mul (w F.1)]
      exact Finset.sum_congr rfl fun F _ ↦ integral_const_mul (w F.1) (XF F)
    rw [hsum, hmean, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun F _ ↦ by dsimp [YF]; ring
  let a (F : acyclicFinsets G) : ℝ := w F.1 * Real.sqrt (forestVarianceCost G c F.1)
  have ha0 (F : acyclicFinsets G) : 0 ≤ a F := mul_nonneg (hw.nonneg F.1) (Real.sqrt_nonneg _)
  let Z : ℝ := ∑ F : acyclicFinsets G, a F
  have hZ_sq : Z ^ 2 = forestCoverBound G c w := by
    rw [forestCoverBound_def, ← Finset.sum_coe_sort (acyclicFinsets G)]
  let Apos : Finset (acyclicFinsets G) := Finset.univ.filter fun F ↦ 0 < a F
  have hsum_Apos (ω : Ω₀) :
      ∑ F : acyclicFinsets G, w F.1 * YF F ω = ∑ F ∈ Apos, w F.1 * YF F ω := by
    symm; refine Finset.sum_subset (Finset.subset_univ Apos) fun F _ hF ↦ ?_
    rcases mul_eq_zero.mp (le_antisymm (by simpa [Apos] using hF) (ha0 F)) with hw0 | hsq0
    · simp [hw0]
    · have hcost0 := (Real.sqrt_eq_zero (forestVarianceCost_nonneg G c F.1)).mp hsq0
      have hcF0 : ∀ u : F.1, c u.1 = 0 := fun u ↦ sq_eq_zero_iff.mp <| le_antisymm
        ((sq_le_forestVarianceCost_of_mem G hf_dec.nonneg u.2).trans_eq hcost0) (sq_nonneg _)
      have hconst : XF F = fun _ ↦ XF F ω₀ := funext fun ω' ↦ sub_eq_zero.mp <|
        abs_nonpos_iff.mp <| ((hg F).2.abs_sub_le_sum _ _).trans_eq
          (Finset.sum_eq_zero fun u _ ↦ hcF0 u)
      have hYF0 : YF F ω = 0 := by dsimp only [YF]; rw [hconst]; simp
      rw [hYF0, mul_zero]
  change ∫ ω, Real.exp (s * (f (Xv ω) - m)) ∂μ ≤ _
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun F _ ↦ ha0 F : 0 ≤ Z) with hZ0 | hZpos
  · have hA_empty : Apos = ∅ := Finset.eq_empty_of_forall_notMem fun F hF ↦ not_lt_of_ge
      ((Finset.single_le_sum (fun G' _ ↦ ha0 G') (Finset.mem_univ F)).trans_eq hZ0.symm)
      (Finset.mem_filter.mp hF).2
    have h0 : ∀ ω, f (Xv ω) - m = 0 := fun ω ↦ by
      rw [hdiff ω, hsum_Apos ω, hA_empty, Finset.sum_empty]
    simp_rw [h0, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
    have hZeq : Z = 0 := hZ0.symm
    rw [← hZ_sq, hZeq]; simp
  · have hZ_Apos : Z = ∑ F ∈ Apos, a F := (Finset.sum_subset (Finset.subset_univ Apos)
      fun F _ hF ↦ le_antisymm (by simpa [Apos] using hF) (ha0 F)).symm
    let z (F : acyclicFinsets G) : ℝ := a F / Z
    have hz_pos (F : acyclicFinsets G) (hF : F ∈ Apos) : 0 < z F :=
      div_pos (Finset.mem_filter.mp hF).2 hZpos
    have hz_sum : ∑ F ∈ Apos, z F = 1 := by
      dsimp only [z]; rw [← Finset.sum_div, ← hZ_Apos, div_self hZpos.ne']
    have hpt (ω : Ω₀) : Real.exp (s * (f (Xv ω) - m)) ≤
        ∑ F ∈ Apos, z F * Real.exp ((s * w F.1 / z F) * YF F ω) := by
      rw [show s * (f (Xv ω) - m) = ∑ F ∈ Apos, z F • ((s * w F.1 / z F) * YF F ω) by
        rw [hdiff ω, hsum_Apos ω, Finset.mul_sum]; refine Finset.sum_congr rfl fun F hF ↦ ?_
        calc s * (w F.1 * YF F ω) = (z F * (s * w F.1 / z F)) * YF F ω := by
              rw [mul_div_cancel₀ _ (hz_pos F hF).ne', mul_assoc]
          _ = z F • ((s * w F.1 / z F) * YF F ω) := by rw [smul_eq_mul, mul_assoc]]
      exact (convexOn_exp.map_sum_le (fun F hF ↦ (hz_pos F hF).le) hz_sum
        (fun _ _ ↦ Set.mem_univ _)).trans_eq (Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _)
    have hint_F (F : acyclicFinsets G) :
        Integrable (fun ω ↦ z F * Real.exp ((s * w F.1 / z F) * YF F ω)) μ :=
      (integrable_exp_sub_mean ((hg F).1.comp (Measurable.of_eval fun i ↦ hdep.measurable i.1))
        (fun ω ↦ (hg F).2.abs_le_sum_add_abs (fun i : F.1 ↦ X i.1 ω₀) _) _).const_mul _
    have hterm (F : acyclicFinsets G) (hF : F ∈ Apos) :
        z F * ∫ ω, Real.exp ((s * w F.1 / z F) * YF F ω) ∂μ ≤
          z F * Real.exp (s ^ 2 / 8 * Z ^ 2) := by
      refine mul_le_mul_of_nonneg_left ((mgf_le_of_isAcyclic hdep F.1
        (mem_acyclicFinsets_iff.mp F.2) (hg F).1 (hg F).2 (s * w F.1 / z F)).trans_eq ?_)
        (hz_pos F hF).le
      congr 1; have haF : 0 < a F := (Finset.mem_filter.mp hF).2
      have hsq_pos := pos_of_mul_pos_right haF (hw.nonneg F.1)
      have hw_pos := pos_of_mul_pos_left haF (Real.sqrt_nonneg _)
      dsimp only [z, a]
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (forestVarianceCost_nonneg G c F.1)]
      field_simp [hw_pos.ne', hsq_pos.ne', hZpos.ne', (Real.sqrt_pos.mp hsq_pos).ne']
    refine (integral_mono
      (integrable_exp_sub_mean (hf_dec.measurable.comp (Measurable.of_eval hdep.measurable))
        (fun ω' ↦ hf_dec.isHammingLipschitz.abs_le_sum_add_abs (Xv ω₀) _) s)
      (integrable_finsetSum Apos fun F _ ↦ hint_F F) hpt).trans ?_
    rw [integral_finsetSum Apos fun F _ ↦ hint_F F]
    calc ∑ F ∈ Apos, ∫ ω, z F * Real.exp ((s * w F.1 / z F) * YF F ω) ∂μ
        = ∑ F ∈ Apos, z F * ∫ ω, Real.exp ((s * w F.1 / z F) * YF F ω) ∂μ :=
          Finset.sum_congr rfl fun F _ ↦ integral_const_mul _ _
      _ ≤ ∑ F ∈ Apos, z F * Real.exp (s ^ 2 / 8 * Z ^ 2) := Finset.sum_le_sum hterm
      _ = Real.exp (s ^ 2 / 8 * forestCoverBound G c w) := by
          rw [← Finset.sum_mul, hz_sum, one_mul, hZ_sq]

/-- Moment-generating function bound for forest-decomposable `c`-Lipschitz functions. -/
theorem mgf_le_of_isForestDecomposable {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ}
    {c : V → ℝ} (hf_dec : IsForestDecomposable G f c) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * forestDecompConst G c) := by
  obtain ⟨w₀, hw₀, hweq⟩ := exists_isFractionalForestCover_eq_forestDecompConst G c
  simpa only [hweq] using mgf_le_of_isForestDecomposable_cover hdep hf_dec hw₀ s

/-- Sub-Gaussian MGF property with parameter `D(G, c) / 4` for forest-decomposable functions. -/
theorem hasSubgaussianMGF_of_isForestDecomposable {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    {f : (∀ v, α v) → ℝ} {c : V → ℝ} (hf_dec : IsForestDecomposable G f c) :
    HasSubgaussianMGF (fun ω ↦ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)
      ((forestDecompConst G c).toNNReal / 4) μ := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine ⟨fun s ↦ integrable_exp_sub_mean (hf_dec.measurable.comp (Measurable.of_eval
    hdep.measurable)) (fun ω ↦ hf_dec.isHammingLipschitz.abs_le_sum_add_abs (fun v ↦ X v ω₀) _) s,
    fun s ↦ (mgf_le_of_isForestDecomposable hdep hf_dec s).trans_eq ?_⟩
  congr 1; simp only [NNReal.coe_div, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (forestDecompConst_nonneg G c)]; ring

/-- Concentration inequality for forest-decomposable `c`-Lipschitz observables. -/
theorem decomposable_bounded_differences_inequality {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    {f : (∀ v, α v) → ℝ} {c : V → ℝ} (hf_dec : IsForestDecomposable G f c)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / forestDecompConst G c) := by
  refine ((hasSubgaussianMGF_of_isForestDecomposable hdep hf_dec).measure_ge_le ht.le).trans_eq ?_
  congr 1; simp only [NNReal.coe_div, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (forestDecompConst_nonneg G c)]
  by_cases hD : forestDecompConst G c = 0
  · simp [hD]
  · field_simp [hD]; ring

end Core

/-! ### 2. Sums of Interval-Bounded Variables and Janson's Concentration Inequality -/

section SumAndJanson

variable {V Ω₀ : Type*} [Fintype V] [MeasurableSpace Ω₀]

/-- Concentration inequality for sums of interval-bounded `G`-dependent variables. -/
theorem sum_bounded_differences_inequality {G : SimpleGraph V} {X : V → Ω₀ → ℝ}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    (a c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hX_int : ∀ v ω, X v ω ∈ Set.Icc (a v) (a v + c v)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ (∑ v, X v ω) - ∫ ω', (∑ v, X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / forestDecompConst G c) := by
  let φ (v : V) (y : ℝ) : ℝ := min (max y (a v)) (a v + c v)
  have hφ_mem (v : V) (y : ℝ) : φ v y ∈ Set.Icc (a v) (a v + c v) :=
    ⟨le_min (le_max_right y (a v)) (by linarith [hc v]), min_le_right _ _⟩
  have hf_dec : IsForestDecomposable G (fun x : V → ℝ ↦ ∑ v, φ v (x v)) c :=
    isForestDecomposable_sum_coord G hc
      (fun _ ↦ (measurable_id.max measurable_const).min measurable_const)
      (fun v y y' ↦ abs_sub_le_iff.mpr ⟨by linarith [(hφ_mem v y).2, (hφ_mem v y').1],
        by linarith [(hφ_mem v y').2, (hφ_mem v y).1]⟩)
  have heq (ω : Ω₀) : (∑ v, φ v (X v ω)) = ∑ v, X v ω := Finset.sum_congr rfl fun v _ ↦ by
    simp [φ, max_eq_left (hX_int v ω).1, min_eq_left (hX_int v ω).2]
  have h := decomposable_bounded_differences_inequality hdep hf_dec ht
  simp_rw [heq] at h; exact h

/-- **Janson's concentration inequality** for `G`-dependent sums. -/
theorem janson_concentration_inequality {G : SimpleGraph V} {X : V → Ω₀ → ℝ}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ)
    (a c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hX_int : ∀ v ω, X v ω ∈ Set.Icc (a v) (a v + c v)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ (∑ v, X v ω) - ∫ ω', (∑ v, X v ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / (G.fractionalChromaticNumber * ∑ v, c v ^ 2)) := by
  refine (sum_bounded_differences_inequality hdep a c hc hX_int ht).trans ?_
  rcases eq_or_lt_of_le (forestDecompConst_nonneg G c) with hD0 | hDpos
  · simp [← hD0, (forestDecompConst_eq_zero_iff G hc).mp hD0.symm]
  · simp only [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 2 * t ^ 2) hDpos
      (forestDecompConst_le_fractionalChromaticNumber_mul_sum_sq G c)))

end SumAndJanson

/-! ### 3. Example on `K_3 ⊔ 6 K_1` (`Fin 9`) -/

/-- The `9`-vertex dependency graph `K_3 ⊔ 6 K_1` on `Fin 9`. -/
def exampleGraph : SimpleGraph (Fin 9) where
  Adj u v := u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

@[simp, grind =]
theorem exampleGraph_adj {u v : Fin 9} :
    exampleGraph.Adj u v ↔ u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v := Iff.rfl

instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v))

/-- The fractional chromatic number of `exampleGraph` (`K_3 ⊔ 6 K_1`) equals `3`. -/
theorem exampleGraph_fractionalChromaticNumber : exampleGraph.fractionalChromaticNumber = 3 := by
  classical
  let col : exampleGraph.Coloring (Fin 3) :=
    Coloring.mk (fun u ↦ ⟨if u.1 < 3 then u.1 else 0, by split_ifs <;> omega⟩)
      fun {u v} hadj hEq ↦ hadj.2.2 (Fin.ext (by
        have := congrArg Fin.val hEq; simpa [hadj.1, hadj.2.1] using this))
  refine le_antisymm ((col.fractionalChromaticNumber_le).trans_eq (by simp)) ?_
  refine le_fractionalChromaticNumber_of_forall fun γ hγ ↦ ?_
  have hvw (v : Fin 9) :
      exampleGraph.vertexWeight γ v = ∑ S ∈ exampleGraph.indepSets, if v ∈ S then γ S else 0 := by
    rw [vertexWeight_def, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext S; simp [mem_indepSets_iff]) fun _ _ ↦ rfl
  have hsum_le : (∑ S ∈ exampleGraph.indepSets, ((if (0 : Fin 9) ∈ S then γ S else 0) +
      (if (1 : Fin 9) ∈ S then γ S else 0) + (if (2 : Fin 9) ∈ S then γ S else 0))) ≤
      exampleGraph.totalWeight γ := by
    rw [totalWeight_def]; refine Finset.sum_le_sum fun S hS ↦ ?_
    have hS' : exampleGraph.IsIndepSet (S : Set (Fin 9)) := mem_indepSets_iff.mp hS
    by_cases h0 : (0 : Fin 9) ∈ S <;> by_cases h1 : (1 : Fin 9) ∈ S <;>
      by_cases h2 : (2 : Fin 9) ∈ S
    all_goals try exact False.elim (hS' h0 h1 (by decide) (by simp))
    all_goals try exact False.elim (hS' h0 h2 (by decide) (by simp))
    all_goals try exact False.elim (hS' h1 h2 (by decide) (by simp))
    all_goals simp [h0, h1, h2, hγ.nonneg hS]
  calc (3 : ℝ) ≤ exampleGraph.vertexWeight γ 0 + exampleGraph.vertexWeight γ 1 +
          exampleGraph.vertexWeight γ 2 := by
        linarith [hγ.one_le_vertexWeight 0, hγ.one_le_vertexWeight 1, hγ.one_le_vertexWeight 2]
    _ = _ := by simp_rw [hvw, ← Finset.sum_add_distrib]
    _ ≤ exampleGraph.totalWeight γ := hsum_le

/-- First `6`-vertex forest subset `{0, 1, 3, 4, 5, 6}` of `exampleGraph`. -/
def exampleF1 : Finset (Fin 9) := {0, 1, 3, 4, 5, 6}

/-- Second `6`-vertex forest subset `{0, 2, 3, 4, 7, 8}` of `exampleGraph`. -/
def exampleF2 : Finset (Fin 9) := {0, 2, 3, 4, 7, 8}

/-- Third `6`-vertex forest subset `{1, 2, 5, 6, 7, 8}` of `exampleGraph`. -/
def exampleF3 : Finset (Fin 9) := {1, 2, 5, 6, 7, 8}

private lemma isAcyclic_of_sym2_edge_unique {W : Type*} {H : SimpleGraph W} (a b : W)
    (huniq : ∀ x y : W, H.Adj x y → s(x, y) = s(a, b)) : H.IsAcyclic := by
  intro u p hp; cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ v _ hadj q =>
    cases q with
    | nil => exact hadj.ne rfl
    | @cons _ w _ hadj₂ r =>
      have hnd := hp.isTrail.edges_nodup
      rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_cons.mpr (Or.inl ((huniq _ _ hadj).trans (huniq _ _ hadj₂).symm)))

private lemma induced_single_edge_props {F : Finset (Fin 9)} {a b : Fin 9} (ha : a ∈ F) (hb : b ∈ F)
    (hadj_ab : exampleGraph.Adj a b) (hF3 : ∀ x ∈ F, x.1 < 3 → x = a ∨ x = b)
    (hcard : F.card = 6) (c₀ : ℝ) :
    (exampleGraph.induce (F : Set (Fin 9))).IsAcyclic ∧
      forestVarianceCost exampleGraph (fun _ ↦ c₀) F = 9 * c₀ ^ 2 := by
  let H := exampleGraph.induce (F : Set (Fin 9)); let aF : F := ⟨a, ha⟩; let bF : F := ⟨b, hb⟩
  have huniqF : ∀ x y : F, H.Adj x y → s(x, y) = s(aF, bF) := fun x y hxy ↦ by
    rcases hF3 x.1 x.2 hxy.1 with hx | hx <;> rcases hF3 y.1 y.2 hxy.2.1 with hy | hy
    · exact False.elim (hxy.2.2 (hx.trans hy.symm))
    · have hxa : x = aF := Subtype.ext hx
      have hyb : y = bF := Subtype.ext hy
      rw [hxa, hyb]
    · have hxb : x = bF := Subtype.ext hx
      have hya : y = aF := Subtype.ext hy
      rw [hxb, hya, Sym2.eq_swap]
    · exact False.elim (hxy.2.2 (hx.trans hy.symm))
  have hacyc : H.IsAcyclic := isAcyclic_of_sym2_edge_unique aF bF huniqF
  refine ⟨hacyc, ?_⟩
  have _ := Fintype.ofFinite H.edgeSet; have _ := Fintype.ofFinite H.ConnectedComponent
  have hedge : H.edgeFinset = {s(aF, bF)} := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_singleton]
      exact ⟨huniqF x y, fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hadj_ab, hadj_ab.symm]⟩
  have hcomp_card : Fintype.card H.ConnectedComponent = 5 := by
    have hsum := card_edgeFinset_add_card_connectedComponent_of_isAcyclic (G := H) hacyc
    have hcardF : Fintype.card (F : Set (Fin 9)) = 6 := (Fintype.card_coe F).trans hcard
    rw [hedge, Finset.card_singleton, hcardF] at hsum; omega
  rw [forestVarianceCost_eq_compMin_add_edgeFinset, hedge, Finset.sum_singleton, Sym2.lift_mk]
  have hcomp_sum :
      (∑ C : H.ConnectedComponent, (sInf ((fun _ : F ↦ c₀) '' C.supp)) ^ 2) = 5 * c₀ ^ 2 := by
    have hconst : ∀ C : H.ConnectedComponent,
        (sInf ((fun _ : F ↦ c₀) '' C.supp)) ^ 2 = c₀ ^ 2 := fun C ↦ by
      obtain ⟨u, hu⟩ := C.nonempty_supp
      rw [show ((fun _ : F ↦ c₀) '' C.supp) = {c₀} by
        ext r; exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨u, hu, hr.symm⟩⟩, csInf_singleton]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, hcomp_card, nsmul_eq_mul]; norm_num
  rw [hcomp_sum]; ring

private lemma exampleF_props (c₀ : ℝ) :
    ((exampleGraph.induce (exampleF1 : Set (Fin 9))).IsAcyclic ∧
      forestVarianceCost exampleGraph (fun _ ↦ c₀) exampleF1 = 9 * c₀ ^ 2) ∧
    ((exampleGraph.induce (exampleF2 : Set (Fin 9))).IsAcyclic ∧
      forestVarianceCost exampleGraph (fun _ ↦ c₀) exampleF2 = 9 * c₀ ^ 2) ∧
    ((exampleGraph.induce (exampleF3 : Set (Fin 9))).IsAcyclic ∧
      forestVarianceCost exampleGraph (fun _ ↦ c₀) exampleF3 = 9 * c₀ ^ 2) :=
  ⟨induced_single_edge_props (a := 0) (b := 1) (by decide) (by decide) (by simp)
    (fun x hx h3 ↦ by fin_cases x <;> simp_all [exampleF1]) (by decide) c₀,
   induced_single_edge_props (a := 0) (b := 2) (by decide) (by decide) (by simp)
    (fun x hx h3 ↦ by fin_cases x <;> simp_all [exampleF2]) (by decide) c₀,
   induced_single_edge_props (a := 1) (b := 2) (by decide) (by decide) (by simp [Fin.ext_iff])
    (fun x hx h3 ↦ by fin_cases x <;> simp_all [exampleF3]) (by decide) c₀⟩

/-- `exampleF1` induces an acyclic subgraph of `exampleGraph`. -/
theorem exampleF1_isAcyclic :
    (exampleGraph.induce (exampleF1 : Set (Fin 9))).IsAcyclic := (exampleF_props 0).1.1

/-- `exampleF2` induces an acyclic subgraph of `exampleGraph`. -/
theorem exampleF2_isAcyclic :
    (exampleGraph.induce (exampleF2 : Set (Fin 9))).IsAcyclic := (exampleF_props 0).2.1.1

/-- `exampleF3` induces an acyclic subgraph of `exampleGraph`. -/
theorem exampleF3_isAcyclic :
    (exampleGraph.induce (exampleF3 : Set (Fin 9))).IsAcyclic := (exampleF_props 0).2.2.1

/-- Equal weight `1 / 2` on `exampleF1`, `exampleF2`, and `exampleF3`. -/
noncomputable def exampleWeight (F : Finset (Fin 9)) : ℝ :=
  if F = exampleF1 ∨ F = exampleF2 ∨ F = exampleF3 then 1 / 2 else 0

theorem exampleWeight_def (F : Finset (Fin 9)) :
    exampleWeight F = if F = exampleF1 ∨ F = exampleF2 ∨ F = exampleF3 then 1 / 2 else 0 := by rfl

private lemma exampleWeight_eq_half :
    exampleWeight exampleF1 = 1 / 2 ∧ exampleWeight exampleF2 = 1 / 2 ∧
      exampleWeight exampleF3 = 1 / 2 := by simp [exampleWeight_def]

private lemma sum_acyclic_exampleGraph (g : Finset (Fin 9) → ℝ)
    (hg : ∀ F, F ≠ exampleF1 → F ≠ exampleF2 → F ≠ exampleF3 → g F = 0) :
    ∑ F ∈ acyclicFinsets exampleGraph, g F = g exampleF1 + g exampleF2 + g exampleF3 := by
  have hsub : ({exampleF1, exampleF2, exampleF3} : Finset _) ⊆ acyclicFinsets exampleGraph := by
    intro F hF; rcases (by simpa using hF : F = exampleF1 ∨ F = exampleF2 ∨ F = exampleF3) with
      rfl | rfl | rfl
    exacts [mem_acyclicFinsets_iff.mpr exampleF1_isAcyclic,
      mem_acyclicFinsets_iff.mpr exampleF2_isAcyclic,
      mem_acyclicFinsets_iff.mpr exampleF3_isAcyclic]
  rw [← Finset.sum_subset hsub fun F _ hF ↦
    hg F (by simp_all) (by simp_all) (by simp_all)]
  have hne : exampleF1 ≠ exampleF2 ∧ exampleF1 ≠ exampleF3 ∧ exampleF2 ≠ exampleF3 := by decide
  simp [hne.1, hne.2.1, hne.2.2]; ring

/-- `exampleWeight` is a valid fractional forest vertex cover of `exampleGraph`. -/
theorem exampleWeight_isFractionalForestCover :
    IsFractionalForestCover exampleGraph exampleWeight := by
  classical
  refine isFractionalForestCover_iff_sum_ite.mpr ⟨fun F ↦ by
      rw [exampleWeight_def]; split_ifs <;> norm_num,
    fun F hF ↦ by
      rw [exampleWeight_def]; refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
      rcases h with rfl | rfl | rfl
      exacts [hF (mem_acyclicFinsets_iff.mpr exampleF1_isAcyclic),
        hF (mem_acyclicFinsets_iff.mpr exampleF2_isAcyclic),
        hF (mem_acyclicFinsets_iff.mpr exampleF3_isAcyclic)],
    fun v ↦ ?_⟩
  rw [sum_acyclic_exampleGraph _ fun F h1 h2 h3 ↦ by simp [exampleWeight_def, h1, h2, h3],
    exampleWeight_eq_half.1, exampleWeight_eq_half.2.1, exampleWeight_eq_half.2.2]
  fin_cases v <;> simp [exampleF1, exampleF2, exampleF3] <;> norm_num

/-- Exact forest-cover bound `81 * c₀ ^ 2 / 4` for `exampleWeight` on `exampleGraph`. -/
theorem exampleGraph_forestCoverBound_eq {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    forestCoverBound exampleGraph (fun _ ↦ c₀) exampleWeight = 81 * c₀ ^ 2 / 4 := by
  rw [forestCoverBound_def, sum_acyclic_exampleGraph _ fun F h1 h2 h3 ↦ by
    simp [exampleWeight_def, h1, h2, h3]]
  obtain ⟨⟨_, hc1⟩, ⟨_, hc2⟩, ⟨_, hc3⟩⟩ := exampleF_props c₀
  have hsqrt : Real.sqrt (9 * c₀ ^ 2) = 3 * c₀ := by
    rw [show 9 * c₀ ^ 2 = (3 * c₀) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [exampleWeight_eq_half.1, exampleWeight_eq_half.2.1, exampleWeight_eq_half.2.2,
    hc1, hc2, hc3, hsqrt]; ring

/-- Upper bound `forestDecompConst exampleGraph (fun _ ↦ c₀) ≤ 81 * c₀ ^ 2 / 4`. -/
theorem exampleGraph_forestDecompConst_le {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    forestDecompConst exampleGraph (fun _ ↦ c₀) ≤ 81 * c₀ ^ 2 / 4 :=
  (forestDecompConst_le_forestCoverBound exampleGraph (fun _ ↦ c₀)
    exampleWeight_isFractionalForestCover).trans_eq (exampleGraph_forestCoverBound_eq hc₀)

/-- Strict improvement of `forestDecompConst` over Janson's denominator on `exampleGraph`. -/
theorem exampleGraph_forestDecompConst_lt_janson {c₀ : ℝ} (hc₀ : 0 < c₀) :
    forestDecompConst exampleGraph (fun _ ↦ c₀) <
      exampleGraph.fractionalChromaticNumber * ∑ _ : Fin 9, c₀ ^ 2 := by
  rw [exampleGraph_fractionalChromaticNumber]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (exampleGraph_forestDecompConst_le hc₀.le).trans_lt (by nlinarith [sq_pos_of_pos hc₀])

/-- Tail bound `exp(-(8 * t ^ 2) / (81 * c₀ ^ 2))` for `exampleGraph`-dependent interval sums. -/
theorem exampleGraph_sum_tail_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {X : Fin 9 → Ω₀ → ℝ}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph exampleGraph X μ)
    (a : Fin 9 → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hX_int : ∀ v ω, X v ω ∈ Set.Icc (a v) (a v + c₀)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ (∑ v, X v ω) - ∫ ω', (∑ v, X v ω') ∂μ} ≤
      Real.exp (-(8 * t ^ 2) / (81 * c₀ ^ 2)) := by
  refine (sum_bounded_differences_inequality hdep a (fun _ ↦ c₀) (fun _ ↦ hc₀.le) hX_int ht
    ).trans (Real.exp_le_exp.mpr ?_)
  have hDpos := forestDecompConst_pos_of_exists_pos exampleGraph (fun _ ↦ hc₀.le) ⟨0, hc₀⟩
  simp only [neg_div]; refine (neg_le_neg (div_le_div_of_nonneg_left
    (by positivity) hDpos (exampleGraph_forestDecompConst_le hc₀.le))).trans_eq ?_
  field_simp [hc₀.ne']; ring

/-- Canonical product measure `(Fin 8 → Bool, exampleMeasure)` of `8` fair Bernoulli bits. -/
noncomputable def exampleMeasure : Measure (Fin 8 → Bool) :=
  Measure.pi fun _ : Fin 8 ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

instance instIsProbabilityMeasureExampleMeasure : IsProbabilityMeasure exampleMeasure := by
  unfold exampleMeasure; infer_instance

private def exampleIdx (v : Fin 9) : Fin 8 :=
  if h : v.1 < 2 then ⟨v.1, by omega⟩ else ⟨v.1 - 1, by omega⟩

/-- Concrete `9`-variable random vector on `exampleMeasure` with `K_3` parity on `{0, 1, 2}`. -/
def exampleX (c₀ : ℝ) (v : Fin 9) (ω : Fin 8 → Bool) : ℝ :=
  if v = 2 then (if xor (ω 0) (ω 1) then c₀ else 0) else if ω (exampleIdx v) then c₀ else 0

theorem exampleX_def (c₀ : ℝ) (v : Fin 9) (ω : Fin 8 → Bool) :
    exampleX c₀ v ω = if v = 2 then (if xor (ω 0) (ω 1) then c₀ else 0)
      else if ω (if h : v.1 < 2 then ⟨v.1, by omega⟩ else ⟨v.1 - 1, by omega⟩) then c₀ else 0 := by
  simp [exampleX, exampleIdx]

/-- Each coordinate of `exampleX c₀` takes values in `[0, c₀]` when `0 ≤ c₀`. -/
theorem exampleX_mem_Icc {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (v : Fin 9) (ω : Fin 8 → Bool) :
    exampleX c₀ v ω ∈ Set.Icc 0 c₀ := by
  rw [exampleX_def]; split_ifs <;> simp [hc₀]

/-- Deterministic parity relation `X_2 = 1_{X_0 ≠ X_1} c₀` on the `K_3` block for `c₀ ≠ 0`. -/
theorem exampleX_two_eq_of_ne_zero {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (ω : Fin 8 → Bool) :
    exampleX c₀ 2 ω = if exampleX c₀ 0 ω = exampleX c₀ 1 ω then 0 else c₀ := by
  have hx0 : exampleX c₀ 0 ω = if ω 0 then c₀ else 0 := by rw [exampleX_def]; rfl
  have hx1 : exampleX c₀ 1 ω = if ω 1 then c₀ else 0 := by rw [exampleX_def]; rfl
  have hx2 : exampleX c₀ 2 ω = if xor (ω 0) (ω 1) then c₀ else 0 := by rw [exampleX_def]; rfl
  rw [hx0, hx1, hx2]; cases ω 0 <;> cases ω 1 <;> simp [hc₀.symm]

private def exampleSupport (v : Fin 9) : Finset (Fin 8) :=
  if v = 2 then {0, 1} else {exampleIdx v}

private def exampleFactor (c₀ : ℝ) (v : Fin 9) (y : ∀ _ : exampleSupport v, Bool) : ℝ :=
  if hv : v = 2 then
    if xor (y ⟨0, by simp [exampleSupport, hv]⟩) (y ⟨1, by simp [exampleSupport, hv]⟩) then
      c₀ else 0
  else if y ⟨exampleIdx v, by simp [exampleSupport, hv]⟩ then c₀ else 0

/-- `exampleGraph` is a valid strong dependency graph for `exampleX c₀` under `exampleMeasure`. -/
theorem isStrongDependencyGraph_exampleX (c₀ : ℝ) :
    IsStrongDependencyGraph exampleGraph (exampleX c₀) exampleMeasure := by
  have hind : iIndepFun (fun (i : Fin 8) (ω : Fin 8 → Bool) ↦ ω i) exampleMeasure := by
    simpa [exampleMeasure] using
      iIndepFun_pi (μ := fun _ : Fin 8 ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
        (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  refine isStrongDependencyGraph_blockFactor (fun i ↦ measurable_pi_apply i) hind
    exampleSupport (exampleFactor c₀) (fun _ ↦ Measurable.of_discrete)
    (fun v ω ↦ by rw [exampleX_def]; by_cases hv : v = 2 <;> simp [exampleFactor, exampleIdx, hv])
    exampleGraph (fun u v huv hnd ↦ ?_)
  rw [Finset.not_disjoint_iff] at hnd; obtain ⟨i, hiu, hiv⟩ := hnd
  have hmem (w : Fin 9) (hi : i ∈ exampleSupport w) :
      (w.1 < 3 ∧ i.1 < 2) ∨ (3 ≤ w.1 ∧ i.1 = w.1 - 1) := by
    fin_cases w <;> simp [exampleSupport, exampleIdx] at hi ⊢ <;> omega
  have hlt3 (x y : Fin 9) (hxy : x ≠ y) (hix : i ∈ exampleSupport x)
      (hiy : i ∈ exampleSupport y) : x.1 < 3 := by
    rcases hmem x hix with ⟨hx, _⟩ | ⟨_, _⟩; · exact hx
    rcases hmem y hiy with ⟨_, _⟩ | ⟨_, _⟩; · omega
    exact False.elim (hxy (Fin.ext (by omega)))
  exact ⟨hlt3 u v huv hiu hiv, hlt3 v u huv.symm hiv hiu, huv⟩

/-- Instantiation of the improved sum concentration inequality on
`(exampleMeasure, exampleX c₀)`. -/
theorem exampleX_sum_tail_le {c₀ : ℝ} (hc₀ : 0 < c₀) {t : ℝ} (ht : 0 < t) :
    exampleMeasure.real
        {ω | t ≤ (∑ v, exampleX c₀ v ω) - ∫ ω', (∑ v, exampleX c₀ v ω') ∂exampleMeasure} ≤
      Real.exp (-(8 * t ^ 2) / (81 * c₀ ^ 2)) :=
  exampleGraph_sum_tail_le (isStrongDependencyGraph_exampleX c₀) (fun _ ↦ 0) hc₀
    (fun v ω ↦ by simpa using exampleX_mem_Icc hc₀.le v ω) ht

/-! ### 4. Vertex Arboricity and Fractional Vertex Arboricity -/

/-- The **vertex arboricity** `a(G)` of `G`: minimum acyclic-induced vertex partition size. -/
noncomputable def vertexArboricity {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : V → Fin k, ∀ i : Fin k, (G.induce {v : V | c v = i}).IsAcyclic}

theorem vertexArboricity_def {V : Type*} (G : SimpleGraph V) :
    vertexArboricity G =
      sInf {k : ℕ | ∃ c : V → Fin k, ∀ i : Fin k, (G.induce {v : V | c v = i}).IsAcyclic} := by
  rfl

private lemma card_mem_vertexArboricity_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ∈
      {k : ℕ | ∃ c : V → Fin k, ∀ i : Fin k, (G.induce {v : V | c v = i}).IsAcyclic} := by
  refine ⟨Fintype.equivFin V, fun i ↦ ?_⟩
  have _ : Subsingleton ({v : V | Fintype.equivFin V v = i} : Set V) :=
    ⟨fun a b ↦ Subtype.ext ((Fintype.equivFin V).injective (a.2.trans b.2.symm))⟩
  exact IsAcyclic.of_subsingleton

/-- The vertex arboricity of a finite simple graph is at most its number of vertices. -/
theorem vertexArboricity_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    vertexArboricity G ≤ Fintype.card V :=
  Nat.sInf_le (card_mem_vertexArboricity_set G)

/-- Every finite simple graph admits an acyclic vertex partition indexed by `vertexArboricity G`. -/
theorem exists_coloring_eq_vertexArboricity {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ c : V → Fin (vertexArboricity G),
      ∀ i : Fin (vertexArboricity G), (G.induce {v : V | c v = i}).IsAcyclic := by
  let _ := Fintype.ofFinite V
  exact Nat.sInf_mem ⟨Fintype.card V, card_mem_vertexArboricity_set G⟩

/-- Partition of a finite graph into `vertexArboricity G` nonempty disjoint acyclic subsets. -/
theorem exists_acyclic_partition_eq_vertexArboricity {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ S : Fin (vertexArboricity G) → Set V,
      (∀ i, (S i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = Set.univ ∧ ∀ i, (G.induce (S i)).IsAcyclic := by
  obtain ⟨c, hc⟩ := exists_coloring_eq_vertexArboricity G
  refine ⟨fun i ↦ {v : V | c v = i}, fun i ↦ ?_,
    fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ hij (hvi.symm.trans hvj),
    by ext v; simp, hc⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hne : ∀ v : V, c v ≠ i := fun v hv ↦ (Set.eq_empty_iff_forall_notMem.mp hemp v) hv
  obtain ⟨k', hk'⟩ : ∃ k', vertexArboricity G = k' + 1 := Nat.exists_eq_add_one.mpr (Fin.pos i)
  let e : Fin k' → Fin (vertexArboricity G) :=
    fun q ↦ ⟨if h : q.1 < i.1 then q.1 else q.1 + 1, by split_ifs <;> omega⟩
  have hc_lt (v : V) : (c v).1 < k' + 1 := hk' ▸ (c v).2
  let g : V → Fin k' := fun v ↦ ⟨if h : (c v).1 < i.1 then (c v).1 else (c v).1 - 1, by
    have hlt := hc_lt v
    have hneq : (c v).1 ≠ i.1 := fun h ↦ hne v (Fin.ext h)
    split_ifs <;> omega⟩
  have hsub : ∀ q : Fin k', {v : V | g v = q} ⊆ {v : V | c v = e q} := by
    intro q v hv
    have hne_val : (c v).1 ≠ i.1 := fun h ↦ hne v (Fin.ext h)
    have hval := congrArg Fin.val (hv : g v = q); dsimp [g] at hval
    exact Fin.ext (by dsimp [e]; split_ifs at hval ⊢ <;> omega)
  have hle : vertexArboricity G ≤ k' := Nat.sInf_le ⟨g, fun q ↦ IsAcyclic.comap
    ⟨fun x ↦ ⟨x.1, hsub q x.2⟩, fun h ↦ h⟩ (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) (hc (e q))⟩
  omega

/-- On a nonempty finite vertex type, `1 ≤ vertexArboricity G`. -/
theorem one_le_vertexArboricity {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ vertexArboricity G := by
  obtain ⟨c, _⟩ := exists_coloring_eq_vertexArboricity G
  obtain ⟨v₀⟩ := ‹Nonempty V›; exact Fin.pos (c v₀)

/-- On a nonempty finite vertex type, `vertexArboricity G = 1` if and only if `G` is acyclic. -/
theorem vertexArboricity_eq_one_iff_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : vertexArboricity G = 1 ↔ G.IsAcyclic := by
  refine ⟨fun h1 ↦ ?_, fun hacyc ↦ le_antisymm (Nat.sInf_le ⟨fun _ ↦ (0 : Fin 1), fun _ ↦
    IsAcyclic.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective hacyc⟩)
    (one_le_vertexArboricity G)⟩
  obtain ⟨c, hc⟩ := exists_coloring_eq_vertexArboricity G
  have h0 : Fin (vertexArboricity G) := ⟨0, by omega⟩
  have huniv : {v : V | c v = h0} = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ Fin.ext (by have := (c v).2; omega)
  exact IsAcyclic.comap ⟨fun v ↦ ⟨v, huniv ▸ Set.mem_univ v⟩, fun h ↦ h⟩
    (fun _ _ h ↦ Subtype.mk.inj h) (hc h0)

section FractionalVertexArboricity

variable {V : Type*} [Fintype V]

/-- The **fractional vertex arboricity** `a_f(G)`: infimum weight of fractional forest covers. -/
noncomputable def fractionalVertexArboricity (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ w : Finset V → ℝ, IsFractionalForestCover G w ∧ ∑ F ∈ acyclicFinsets G, w F = t}

theorem fractionalVertexArboricity_def (G : SimpleGraph V) :
    fractionalVertexArboricity G = sInf {t : ℝ | ∃ w : Finset V → ℝ,
      IsFractionalForestCover G w ∧ ∑ F ∈ acyclicFinsets G, w F = t} := by rfl

/-- The fractional vertex arboricity of a finite simple graph is nonnegative. -/
theorem fractionalVertexArboricity_nonneg (G : SimpleGraph V) :
    0 ≤ fractionalVertexArboricity G :=
  le_csInf ⟨_, singletonWeight, singletonWeight_isFractionalForestCover G, rfl⟩
    fun _ ⟨_, hw, hweq⟩ ↦ hweq ▸ Finset.sum_nonneg fun F _ ↦ hw.nonneg F

/-- Every fractional forest cover bounds `fractionalVertexArboricity G` above by its total
weight. -/
theorem fractionalVertexArboricity_le_totalWeight (G : SimpleGraph V) {w : Finset V → ℝ}
    (hw : IsFractionalForestCover G w) :
    fractionalVertexArboricity G ≤ ∑ F ∈ acyclicFinsets G, w F :=
  csInf_le ⟨0, fun _ ⟨_, hw', hweq⟩ ↦ hweq ▸ Finset.sum_nonneg fun F _ ↦ hw'.nonneg F⟩
    ⟨w, hw, rfl⟩

/-- Compactness of the fractional forest cover polytope yields an optimal cover attaining
`a_f(G)`. -/
theorem exists_isFractionalForestCover_eq_fractionalVertexArboricity (G : SimpleGraph V) :
    ∃ w : Finset V → ℝ, IsFractionalForestCover G w ∧
      ∑ F ∈ acyclicFinsets G, w F = fractionalVertexArboricity G := by
  classical
  let K : Set (acyclicFinsets G → ℝ) := (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩
    ⋂ v : V, {u | (∑ F : acyclicFinsets G, if v ∈ F.1 then u F else 0) = 1}
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_iInter fun v ↦ isClosed_eq (continuous_finsetSum Finset.univ fun F _ ↦ by
      by_cases hv : v ∈ F.1 <;> simp only [hv, ↓reduceIte]
      exacts [continuous_apply F, continuous_const]) continuous_const)
  have hmem {w : Finset V → ℝ} (hw : IsFractionalForestCover G w) :
      (fun F : acyclicFinsets G ↦ w F.1) ∈ K :=
    ⟨fun F _ ↦ ((isFractionalForestCover_def G w).mp hw).1 F.1, Set.mem_iInter.mpr fun v ↦ by
      simpa [← Finset.sum_coe_sort (acyclicFinsets G)] using hw.sum_ite_eq_one v⟩
  obtain ⟨u₀, hu₀K, hu₀_min⟩ := hK.exists_isMinOn
    ⟨_, hmem (singletonWeight_isFractionalForestCover G)⟩
    (continuous_finsetSum Finset.univ fun F _ ↦ continuous_apply F).continuousOn
  let w₀ (F : Finset V) : ℝ := if hF : F ∈ acyclicFinsets G then u₀ ⟨F, hF⟩ else 0
  have hw₀ : IsFractionalForestCover G w₀ := isFractionalForestCover_iff_sum_ite.mpr ⟨fun F ↦ by
      by_cases hF : F ∈ acyclicFinsets G
      · simpa only [w₀, hF, ↓reduceDIte] using Set.mem_Icc.mp (hu₀K.1 ⟨F, hF⟩ (Set.mem_univ _))
      · simp only [w₀, hF, ↓reduceDIte, le_rfl, zero_le_one, and_self],
    fun F hF ↦ by simp only [w₀, hF, ↓reduceDIte], fun v ↦ by
      rw [← Finset.sum_coe_sort (acyclicFinsets G), ← Set.mem_iInter.mp hu₀K.2 v]
      exact Finset.sum_congr rfl fun F _ ↦ by simp only [w₀, F.2, ↓reduceDIte]⟩
  refine ⟨w₀, hw₀, Eq.symm (IsLeast.csInf_eq ⟨⟨w₀, hw₀, rfl⟩, fun _ ⟨w, hw, hwt⟩ ↦ hwt ▸ ?_⟩)⟩
  rw [← Finset.sum_coe_sort (acyclicFinsets G), ← Finset.sum_coe_sort (acyclicFinsets G),
    show (fun F : acyclicFinsets G ↦ w₀ F.1) = u₀ from
      funext fun F ↦ by simp only [w₀, F.2, ↓reduceDIte]]
  exact hu₀_min (hmem hw)

/-- Fractional vertex arboricity is at most vertex arboricity: `a_f(G) ≤ a(G)`. -/
theorem fractionalVertexArboricity_le_vertexArboricity (G : SimpleGraph V) :
    fractionalVertexArboricity G ≤ (vertexArboricity G : ℝ) := by
  classical
  obtain ⟨c, hc⟩ := exists_coloring_eq_vertexArboricity G
  let F : Fin (vertexArboricity G) → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  have hF_acyc (i : Fin (vertexArboricity G)) : F i ∈ acyclicFinsets G :=
    mem_acyclicFinsets_iff.mpr <| IsAcyclic.comap ⟨fun x ↦ ⟨x.1, by simpa [F] using x.2⟩,
      fun h ↦ h⟩ (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) (hc i)
  let w (S : Finset V) : ℝ := if ∃ i, F i = S ∧ S.Nonempty then 1 else 0
  have hw : IsFractionalForestCover G w := isFractionalForestCover_iff_sum_ite.mpr
    ⟨fun S ↦ by dsimp [w]; split_ifs <;> norm_num,
    fun S hS ↦ by
      dsimp [w]; refine ite_eq_right_iff.mpr fun ⟨i, hi, _⟩ ↦ False.elim (hS (hi ▸ hF_acyc i)),
    fun v ↦ by
      rw [Finset.sum_eq_single (F (c v)) (fun S _ hne ↦ by
        by_cases hvS : v ∈ S
        · refine ite_eq_right_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun ⟨i, hi, _⟩ ↦ ?_
          have hci : c v = i := by simpa [F, ← hi] using hvS
          exact False.elim (hne (hi ▸ congrArg F hci.symm))
        · simp [hvS]) (fun hnot ↦ False.elim (hnot (hF_acyc (c v))))]
      have hne : (F (c v)).Nonempty := ⟨v, by simp [F]⟩
      simp [w, hne, F]⟩
  refine (fractionalVertexArboricity_le_totalWeight G hw).trans ?_
  calc ∑ S ∈ acyclicFinsets G, w S
      ≤ ∑ S ∈ acyclicFinsets G,
          ∑ i : Fin (vertexArboricity G), if S = F i then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        dsimp only [w]
        by_cases hS : ∃ i, F i = S ∧ S.Nonempty
        · rcases hS with ⟨i₀, hi₀, hne⟩; rw [ite_eq_left_iff.mpr (absurd ⟨i₀, hi₀, hne⟩)]
          exact (Finset.single_le_sum (fun i _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_univ i₀)).trans_eq' (by simp [hi₀])
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    _ = ∑ i : Fin (vertexArboricity G), ∑ S ∈ acyclicFinsets G, if S = F i then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _i : Fin (vertexArboricity G), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_eq_single_of_mem (F i) (hF_acyc i) fun S _ hne ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        simp
    _ = (vertexArboricity G : ℝ) := by simp

/-- Fractional vertex arboricity is at most the fractional chromatic number: `a_f(G) ≤ χ_f(G)`. -/
theorem fractionalVertexArboricity_le_fractionalChromaticNumber (G : SimpleGraph V) :
    fractionalVertexArboricity G ≤ G.fractionalChromaticNumber := by
  obtain ⟨w, hw, hwt⟩ := exists_isFractionalIndepCover_eq_fractionalChromaticNumber G
  refine (fractionalVertexArboricity_le_totalWeight G hw.isFractionalForestCover).trans_eq ?_
  rw [← hwt, totalWeight_def]
  exact (Finset.sum_subset (indepSets_subset_acyclicFinsets G) fun F _ hF ↦
    ((isFractionalIndepCover_def G w).mp hw).2.1 F hF).symm

/-- On a nonempty vertex type, `fractionalVertexArboricity G = 1` if and only if `G` is acyclic. -/
theorem fractionalVertexArboricity_eq_one_iff_isAcyclic [Nonempty V] (G : SimpleGraph V) :
    fractionalVertexArboricity G = 1 ↔ G.IsAcyclic := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun h1 ↦ ?_, fun hacyc ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨w, hw, hsum⟩ := exists_isFractionalForestCover_eq_fractionalVertexArboricity G
    rw [h1] at hsum
    obtain ⟨F₀, hF₀_mem, hwF₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
    have huniv : F₀ = Finset.univ := Finset.eq_univ_of_forall fun v ↦ by
      have heq_all := (Finset.sum_eq_sum_iff_of_le (fun F _ ↦ by
        split_ifs <;> [exact le_rfl; exact hw.nonneg F])).mp
        ((hw.sum_ite_eq_one v).trans hsum.symm) F₀ hF₀_mem
      by_contra hv; simp only [hv, ↓reduceIte] at heq_all; exact hwF₀ heq_all.symm
    have hF₀_acyc := mem_acyclicFinsets_iff.mp hF₀_mem; rw [huniv] at hF₀_acyc
    exact IsAcyclic.comap ⟨fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩, fun h ↦ h⟩
      (fun _ _ h ↦ Subtype.mk.inj h) hF₀_acyc
  · exact (fractionalVertexArboricity_le_vertexArboricity G).trans_eq
      (by exact_mod_cast (vertexArboricity_eq_one_iff_isAcyclic G).mpr hacyc)
  · refine le_csInf ⟨_, singletonWeight, singletonWeight_isFractionalForestCover G, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hw.sum_ite_eq_one v₀).symm.trans_le
      (Finset.sum_le_sum fun F _ ↦ by split_ifs <;> [exact le_rfl; exact hw.nonneg F])

/-- Cauchy-Schwarz bound `D(G, c) ≤ 4 * a_f(G) * |V| * M ^ 2` when `0 ≤ c v ≤ M`. -/
theorem forestDecompConst_le_four_mul_fractionalVertexArboricity_mul_card_sq
    (G : SimpleGraph V) {c : V → ℝ} {M : ℝ} (hc0 : ∀ v, 0 ≤ c v) (hcM : ∀ v, c v ≤ M) :
    forestDecompConst G c ≤ 4 * fractionalVertexArboricity G * (Fintype.card V : ℝ) * M ^ 2 := by
  classical
  rcases isEmpty_or_nonempty V with hV | _
  · simp [(forestDecompConst_eq_zero_iff G hc0).mpr fun v ↦ False.elim (IsEmpty.false v)]
  · obtain ⟨w, hw, hwt⟩ := exists_isFractionalForestCover_eq_fractionalVertexArboricity G
    have hvar_le (F : Finset V) (hF : F ∈ acyclicFinsets G) :
        forestVarianceCost G c F ≤ 4 * M ^ 2 * (F.card : ℝ) := by
      let H := G.induce (F : Set V); have hacyc : H.IsAcyclic := mem_acyclicFinsets_iff.mp hF
      have _ := Fintype.ofFinite H.edgeSet; have _ := Fintype.ofFinite H.ConnectedComponent
      rw [forestVarianceCost_eq_compMin_add_edgeFinset]
      have hcomp_each (C : H.ConnectedComponent) :
          (sInf ((fun u : F ↦ c u.1) '' C.supp)) ^ 2 ≤ 4 * M ^ 2 := by
        obtain ⟨u, hu⟩ := C.nonempty_supp
        have hbdd : BddBelow ((fun u : F ↦ c u.1) '' C.supp) :=
          ⟨0, fun _ ⟨x, _, hx⟩ ↦ hx ▸ hc0 x.1⟩
        have hinf0 : 0 ≤ sInf ((fun u : F ↦ c u.1) '' C.supp) :=
          le_csInf ⟨c u.1, u, hu, rfl⟩ fun _ ⟨x, _, hx⟩ ↦ hx ▸ hc0 x.1
        have hinfM : sInf ((fun u : F ↦ c u.1) '' C.supp) ≤ M :=
          (csInf_le hbdd ⟨u, hu, rfl⟩).trans (hcM u.1)
        nlinarith
      have hcomp : (∑ C : H.ConnectedComponent, (sInf ((fun u : F ↦ c u.1) '' C.supp)) ^ 2) ≤
          (Fintype.card H.ConnectedComponent : ℝ) * (4 * M ^ 2) :=
        (Finset.sum_le_sum fun C _ ↦ hcomp_each C).trans_eq (by simp)
      have hedge_each (e : Sym2 F) :
          Sym2.lift ⟨fun u v : F ↦ (c u.1 + c v.1) ^ 2, fun u v ↦ by ring⟩ e ≤ 4 * M ^ 2 := by
        induction e using Sym2.inductionOn with
        | _ u v => rw [Sym2.lift_mk]; dsimp only; nlinarith [hc0 u.1, hc0 v.1, hcM u.1, hcM v.1]
      have hedge : (∑ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v : F ↦ (c u.1 + c v.1) ^ 2, fun u v ↦ by ring⟩ e) ≤
          (H.edgeFinset.card : ℝ) * (4 * M ^ 2) :=
        (Finset.sum_le_sum fun e _ ↦ hedge_each e).trans_eq (by simp)
      have hcard_eq :
          (H.edgeFinset.card : ℝ) + (Fintype.card H.ConnectedComponent : ℝ) = F.card := by
        exact_mod_cast (card_edgeFinset_add_card_connectedComponent_of_isAcyclic
          (G := H) hacyc).trans (Fintype.card_coe F)
      exact (add_le_add hcomp hedge).trans_eq (by linear_combination (4 * M ^ 2) * hcard_eq)
    have hsum_card : (∑ F ∈ acyclicFinsets G, w F * (F.card : ℝ)) = (Fintype.card V : ℝ) := by
      have h1 : ∀ F ∈ acyclicFinsets G, w F * (F.card : ℝ) = ∑ v : V, if v ∈ F then w F else 0 :=
        fun F _ ↦ by simp [Finset.sum_ite_mem, mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      simp_rw [hw.sum_ite_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsum_cost : ∑ F ∈ acyclicFinsets G, w F * forestVarianceCost G c F ≤
        4 * M ^ 2 * (Fintype.card V : ℝ) := by
      calc ∑ F ∈ acyclicFinsets G, w F * forestVarianceCost G c F
          ≤ ∑ F ∈ acyclicFinsets G, w F * (4 * M ^ 2 * (F.card : ℝ)) :=
            Finset.sum_le_sum fun F hF ↦ mul_le_mul_of_nonneg_left (hvar_le F hF) (hw.nonneg F)
        _ = 4 * M ^ 2 * ∑ F ∈ acyclicFinsets G, w F * (F.card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 4 * M ^ 2 * (Fintype.card V : ℝ) := by rw [hsum_card]
    refine (forestDecompConst_le_forestCoverBound G c hw).trans
      ((forestCoverBound_le_sum_mul_sum G c hw.nonneg).trans ?_)
    rw [hwt]
    refine (mul_le_mul_of_nonneg_left hsum_cost (fractionalVertexArboricity_nonneg G)).trans_eq ?_
    ring

end FractionalVertexArboricity

end Papers.arxiv_2110_05374
