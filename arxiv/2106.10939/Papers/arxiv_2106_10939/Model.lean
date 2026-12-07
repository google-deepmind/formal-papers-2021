module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.MarkovProcess.Coalescent.Cannings
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Independence.InfinitePi
import PaperLib.Probability.Moments.BinghamDoney
import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Wright–Fisher Mixed Multinomial Cannings Model

This module formalizes the population-genetic model, simplex weights, offspring distribution,
collision probability family, pair coalescence probability, effective population size, regular-tail
assumptions, and log-integral slowly varying functions from Sections 1 and 2 of Thierry Huillet and
Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher models*
(`arXiv:2106.10939v2`).

## Main declarations

* `Papers.arxiv_2106_10939.IsIIDPosSeq`: sequence of independent, identically distributed,
  almost surely positive real random variables $(X_k)_{k \in \mathbb{N}}$, together with its
  canonical realization `canonicalIIDMeasure` and `canonicalIIDSeq` on `ℕ → ℝ`.
* `Papers.arxiv_2106_10939.partialSum`, `Papers.arxiv_2106_10939.simplicialWeight`: partial
  sums $S_N = \sum_{i=0}^{N-1} X_i$ and normalized simplex weights $W_i = X_i / S_N$, proved to
  form exchangeable simplex weights with expectation $1 / N$.
* `Papers.arxiv_2106_10939.offspringLaw`, `Papers.arxiv_2106_10939.modelPhi`,
  `Papers.arxiv_2106_10939.modelCoalescenceProb`,
  `Papers.arxiv_2106_10939.modelEffectivePopSize`: mixed multinomial offspring distribution,
  ancestral merger probabilities $\Phi_j^{(N)}(k_1, \dots, k_j)$, pair coalescence probability
  $c_N$, and effective population size $N_e = 1 / c_N$, including the degenerate Wright–Fisher
  case and the Gamma and conditional negative binomial constructions of the Dirichlet-multinomial
  offspring law.
* `Papers.arxiv_2106_10939.ennrealMean`, `Papers.arxiv_2106_10939.meanX`,
  `Papers.arxiv_2106_10939.secondMomentX`, `Papers.arxiv_2106_10939.laplaceX`,
  `Papers.arxiv_2106_10939.HasRegularTail`, `Papers.arxiv_2106_10939.logIntegralStar`:
  moments, Laplace transform, regular-variation tail condition
  $\mathbb{P}(X > x) \sim x^{-\alpha} \ell(x)$, and log-integral $\ell^*(x) = \int_1^x (\ell(t)/t)$
  with monotonicity, de Haan $\Pi$-variation, slow variation, and $\ell(x) / \ell^*(x) \to 0$.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 1 (`\label{intro}`,
  lines 166–304): Eqs. `\label{offspringdist}`, descending factorial moments, Dirichlet-multinomial
  Gamma and negative-binomial constructions, and bounds $c_N \ge 1 / N$, $N_e \le N$.
* `main.tex` (`arXiv:2106.10939v2`), Section 2 (`\label{results}`,
  lines 380–415): Eqs. `\label{maincond}` and `\label{lstar}` and de Haan / slow-variation
  properties of $\ell^*$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal NNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics Polynomial

/-! ### 1. I.i.d. positive weight sequences and canonical realization -/

/-- Hypothesis bundle for an i.i.d. sequence `X : ℕ → Ω → ℝ` of almost surely positive random
variables on `(Ω, μ)`: each `X k` is Borel measurable, the family `X` is mutually independent under
`μ`, each `X k` has the same distribution as `X 0`, and `0 < X 0 ω` almost everywhere. -/
structure IsIIDPosSeq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) : Prop where
  /-- Measurability of each coordinate `X k`. -/
  measurable : ∀ k : ℕ, Measurable (X k)
  /-- Mutual independence of the sequence `(X k)_{k ∈ ℕ}` under `μ`. -/
  iIndep : iIndepFun X μ
  /-- Identical distribution of each `X k` with `X 0`. -/
  ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ
  /-- Almost-sure strict positivity of `X 0`. -/
  pos_ae : ∀ᵐ ω ∂μ, 0 < X 0 ω

@[simp, grind =]
lemma isIIDPosSeq_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} :
    IsIIDPosSeq μ X ↔
      (∀ k : ℕ, Measurable (X k)) ∧ iIndepFun X μ ∧
      (∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ) ∧ (∀ᵐ ω ∂μ, 0 < X 0 ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

lemma isIIDPosSeq_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    IsIIDPosSeq μ X =
      ((∀ k : ℕ, Measurable (X k)) ∧ iIndepFun X μ ∧
        (∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ) ∧ (∀ᵐ ω ∂μ, 0 < X 0 ω)) :=
  propext isIIDPosSeq_iff

/-- Common marginal law `μ.map (X 0)` on `ℝ` of the i.i.d. sequence `X`. -/
noncomputable def lawX {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    Measure ℝ :=
  μ.map (X 0)

lemma lawX_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    lawX μ X = μ.map (X 0) := by rfl

section IIDBasic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- Every coordinate `X k` of an `IsIIDPosSeq` is almost surely strictly positive. -/
theorem IsIIDPosSeq.pos_ae_all (hX : IsIIDPosSeq μ X) (k : ℕ) : ∀ᵐ ω ∂μ, 0 < X k ω := by
  have h0 : μ (X 0 ⁻¹' Iic 0) = 0 := by
    have hp : X 0 ⁻¹' Iic 0 = {ω | ¬ 0 < X 0 ω} := by ext ω; simp
    rw [hp]; exact ae_iff.mp hX.pos_ae
  rw [ae_iff]
  have hp : {ω | ¬ 0 < X k ω} = X k ⁻¹' Iic 0 := by ext ω; simp
  rw [hp]
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν (Iic 0)) (hX.ident k).map_eq
  rwa [Measure.map_apply (hX.measurable k) measurableSet_Iic,
    Measure.map_apply (hX.measurable 0) measurableSet_Iic, h0] at hmap

lemma IsIIDPosSeq.nonneg_ae_all (hX : IsIIDPosSeq μ X) (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ X k ω :=
  (hX.pos_ae_all k).mono fun _ h ↦ h.le

lemma IsIIDPosSeq.ident_pair (hX : IsIIDPosSeq μ X) (j k : ℕ) : IdentDistrib (X j) (X k) μ μ :=
  (hX.ident j).trans (hX.ident k).symm

lemma IsIIDPosSeq.map_eq_lawX (hX : IsIIDPosSeq μ X) (k : ℕ) : μ.map (X k) = lawX μ X := by
  rw [lawX_def]; exact (hX.ident k).map_eq

/-- The marginal law `lawX μ X` assigns measure zero to `(-∞, 0]`. -/
theorem IsIIDPosSeq.lawX_Iic_zero (hX : IsIIDPosSeq μ X) : lawX μ X (Iic 0) = 0 := by
  rw [lawX_def, Measure.map_apply (hX.measurable 0) measurableSet_Iic]
  have hp : X 0 ⁻¹' Iic 0 = {ω | ¬ 0 < X 0 ω} := by ext ω; simp
  rw [hp]; exact ae_iff.mp hX.pos_ae

/-- The marginal law `lawX μ X` assigns measure zero to `(-∞, 0)`. -/
theorem IsIIDPosSeq.lawX_Iio_zero (hX : IsIIDPosSeq μ X) : lawX μ X (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self hX.lawX_Iic_zero

lemma IsIIDPosSeq.lawX_singleton_zero (hX : IsIIDPosSeq μ X) : lawX μ X {0} = 0 :=
  measure_mono_null (singleton_subset_iff.mpr le_rfl) hX.lawX_Iic_zero

/-- Under a probability measure `μ`, `lawX μ X` is a probability measure on `ℝ`. -/
theorem IsIIDPosSeq.isProbabilityMeasure_lawX [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) :
    IsProbabilityMeasure (lawX μ X) where
  measure_univ := by
    rw [lawX_def, Measure.map_apply (hX.measurable 0) MeasurableSet.univ,
      preimage_univ, measure_univ]

/-- Under a probability measure `μ`, `lawX μ X` assigns mass `1` to `(0, ∞)`. -/
theorem IsIIDPosSeq.lawX_Ioi_zero [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) :
    lawX μ X (Ioi 0) = 1 := by
  have := hX.isProbabilityMeasure_lawX
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), hX.lawX_Iic_zero,
    measure_univ, tsub_zero]

end IIDBasic

/-- Canonical infinite-product probability measure on `ℕ → ℝ` realizing i.i.d. copies of `ν`. -/
noncomputable def canonicalIIDMeasure (ν : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)

lemma canonicalIIDMeasure_def (ν : Measure ℝ) :
    canonicalIIDMeasure ν = Measure.infinitePi (fun _ : ℕ ↦ ν) := by rfl

/-- When `ν` is a probability measure, `canonicalIIDMeasure ν` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalIIDMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (canonicalIIDMeasure ν) := by
  rw [canonicalIIDMeasure_def]; infer_instance

/-- Coordinate evaluation sequence `fun k ω ↦ ω k` on `ℕ → ℝ`. -/
def canonicalIIDSeq : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k

lemma canonicalIIDSeq_def : canonicalIIDSeq = fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k := by rfl

@[simp, grind =]
lemma canonicalIIDSeq_apply (k : ℕ) (ω : ℕ → ℝ) : canonicalIIDSeq k ω = ω k := by rfl

/-- For any probability measure `ν` on `ℝ` concentrated on `(0, ∞)`, `(canonicalIIDMeasure ν,
canonicalIIDSeq)` satisfies `IsIIDPosSeq`. -/
theorem isIIDPosSeq_canonicalIID {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ x ∂ν, 0 < x) :
    IsIIDPosSeq (canonicalIIDMeasure ν) canonicalIIDSeq where
  measurable k := by rw [canonicalIIDSeq_def]; exact measurable_pi_apply k
  iIndep := by
    rw [canonicalIIDMeasure_def, canonicalIIDSeq_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)
  ident k :=
    { aemeasurable_fst := by rw [canonicalIIDSeq_def]; exact (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := by rw [canonicalIIDSeq_def]; exact (measurable_pi_apply 0).aemeasurable
      map_eq := by
        rw [canonicalIIDMeasure_def, canonicalIIDSeq_def,
          Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  pos_ae := by
    have hmap : (canonicalIIDMeasure ν).map (canonicalIIDSeq 0) = ν := by
      rw [canonicalIIDMeasure_def, canonicalIIDSeq_def, Measure.infinitePi_map_eval]
    rw [← hmap] at hpos
    have hm : Measurable (canonicalIIDSeq 0) := by
      rw [canonicalIIDSeq_def]; exact measurable_pi_apply 0
    exact ae_of_ae_map hm.aemeasurable hpos

@[simp]
lemma lawX_canonicalIID (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    lawX (canonicalIIDMeasure ν) canonicalIIDSeq = ν := by
  rw [lawX_def, canonicalIIDMeasure_def, canonicalIIDSeq_def, Measure.infinitePi_map_eval]

/-! ### 2. Partial sums $S_N$ and normalized simplex weights $W_i = X_i / S_N$ -/

/-- Partial sum $S_N(\omega) = \sum_{i=0}^{N-1} X_i(\omega)$ of the first `N` coordinates. -/
def partialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, X i ω

lemma partialSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) :
    partialSum X N = fun ω ↦ ∑ i ∈ Finset.range N, X i ω := by rfl

@[simp, grind =]
lemma partialSum_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    partialSum X N ω = ∑ i ∈ Finset.range N, X i ω := by rfl

lemma partialSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : partialSum X 0 ω = 0 := by simp

lemma partialSum_one {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : partialSum X 1 ω = X 0 ω := by simp

lemma partialSum_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    partialSum X (N + 1) ω = partialSum X N ω + X N ω :=
  Finset.sum_range_succ (fun i ↦ X i ω) N

lemma partialSum_add {Ω : Type*} (X : ℕ → Ω → ℝ) (k m : ℕ) (ω : Ω) :
    partialSum X (k + m) ω = partialSum X k ω + ∑ i ∈ Finset.Ico k (k + m), X i ω := by
  rw [partialSum_apply, partialSum_apply, Finset.sum_range_add_sum_Ico _ (Nat.le_add_right k m)]

/-- Normalized simplex weight $W_i(\omega) = X_i(\omega) / S_N(\omega)$ for
$i \in \mathrm{Fin}\,N$. -/
noncomputable def simplicialWeight {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (i : Fin N) (ω : Ω) : ℝ :=
  X i.1 ω / partialSum X N ω

lemma simplicialWeight_def {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) :
    simplicialWeight X N = fun (i : Fin N) ω ↦ X i.1 ω / partialSum X N ω := by rfl

@[simp, grind =]
lemma simplicialWeight_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (i : Fin N) (ω : Ω) :
    simplicialWeight X N i ω = X i.1 ω / partialSum X N ω := by rfl

section Weights

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

lemma IsIIDPosSeq.measurable_partialSum (hX : IsIIDPosSeq μ X) (N : ℕ) :
    Measurable (partialSum X N) := by
  rw [partialSum_def]; exact Finset.measurable_sum (Finset.range N) fun i _ ↦ hX.measurable i

lemma IsIIDPosSeq.partialSum_nonneg_ae (hX : IsIIDPosSeq μ X) (N : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ partialSum X N ω :=
  ((eventually_all_finset (Finset.range N)).mpr fun i _ ↦ hX.nonneg_ae_all i).mono
    fun ω hω ↦ by rw [partialSum_apply]; exact Finset.sum_nonneg hω

/-- For `1 ≤ N`, the partial sum `partialSum X N` is almost surely strictly positive. -/
theorem IsIIDPosSeq.partialSum_pos_ae (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂μ, 0 < partialSum X N ω := by
  filter_upwards [hX.pos_ae,
    (eventually_all_finset (Finset.range N)).mpr fun i _ ↦ hX.nonneg_ae_all i] with ω h0 hall
  rw [partialSum_apply]
  exact lt_of_lt_of_le h0 (Finset.single_le_sum hall (Finset.mem_range.mpr (by omega)))

lemma IsIIDPosSeq.map_fin_tuple_eq_pi [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {m : ℕ}
    {f : Fin m → ℕ} (hf : Function.Injective f) :
    μ.map (fun ω (i : Fin m) ↦ X (f i) ω) = Measure.pi (fun _ : Fin m ↦ lawX μ X) := by
  have hind : iIndepFun (fun (i : Fin m) ω ↦ X (f i) ω) μ := hX.iIndep.precomp hf
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX.measurable (f i)).aemeasurable)).mp hind]
  congr 1; ext i : 1; exact hX.map_eq_lawX (f i)

/-- Shifted block sums `∑ i ∈ Finset.Ico k (k + m), X i` have the same distribution as
`partialSum X m`. -/
theorem IsIIDPosSeq.identDistrib_sum_Ico [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (k m : ℕ) :
    IdentDistrib (fun ω ↦ ∑ i ∈ Finset.Ico k (k + m), X i ω) (partialSum X m) μ μ := by
  let g : (Fin m → ℝ) → ℝ := fun y ↦ ∑ i : Fin m, y i
  have hg : Measurable g := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have h1 : (fun ω ↦ ∑ i ∈ Finset.Ico k (k + m), X i ω) =
      g ∘ (fun ω (i : Fin m) ↦ X (k + i.1) ω) := by
    ext ω; simp [g, Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have h2 : partialSum X m = g ∘ (fun ω (i : Fin m) ↦ X i.1 ω) := by
    ext ω; simp [partialSum_apply, g, ← Fin.sum_univ_eq_sum_range]
  refine
    { aemeasurable_fst := (Finset.measurable_sum _ fun i _ ↦ hX.measurable i).aemeasurable
      aemeasurable_snd := (hX.measurable_partialSum m).aemeasurable
      map_eq := ?_ }
  rw [h1, h2, ← Measure.map_map hg (measurable_pi_iff.mpr fun i ↦ hX.measurable (k + i.1)),
    ← Measure.map_map hg (measurable_pi_iff.mpr fun i ↦ hX.measurable i.1),
    hX.map_fin_tuple_eq_pi (fun i j hij ↦ Fin.ext (Nat.add_left_cancel hij)),
    hX.map_fin_tuple_eq_pi Fin.val_injective]

/-- The shifted block sum `∑ i ∈ Finset.Ico k (k + m), X i` is independent of
`(X 0, ..., X (k - 1))`. -/
theorem IsIIDPosSeq.indepFun_tuple_sum_Ico (hX : IsIIDPosSeq μ X) (k m : ℕ) :
    IndepFun (fun ω (i : Fin k) ↦ X i.1 ω)
      (fun ω ↦ ∑ i ∈ Finset.Ico k (k + m), X i ω) μ := by
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (k + m)) :=
    Finset.disjoint_left.mpr fun a ha hb ↦ (Finset.mem_Ico.mp hb).1.not_gt (Finset.mem_range.mp ha)
  have hind := hX.iIndep.indepFun_finset (Finset.range k) (Finset.Ico k (k + m)) hdisj hX.measurable
  have hcomp := hind.comp
    (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply ⟨i.1, Finset.mem_range.mpr i.2⟩)
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  convert hcomp using 1
  · rfl
  · ext ω; exact (Finset.sum_attach (Finset.Ico k (k + m)) (fun i ↦ X i ω)).symm

/-- `X 0` is independent of `∑ i ∈ Finset.Ico 1 (1 + m), X i`. -/
theorem IsIIDPosSeq.indepFun_zero_sum_Ico (hX : IsIIDPosSeq μ X) (m : ℕ) :
    IndepFun (X 0) (fun ω ↦ ∑ i ∈ Finset.Ico 1 (1 + m), X i ω) μ := by
  simpa [Function.comp_def] using
    (hX.indepFun_tuple_sum_Ico 1 m).comp (measurable_pi_apply (0 : Fin 1)) measurable_id

/-- For `1 ≤ N` and `hX : IsIIDPosSeq μ X`, `simplicialWeight X N` forms an exchangeable simplex
weight vector on `(Ω, μ)`. -/
theorem isExchangeableSimplexWeights_simplicialWeight [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    IsExchangeableSimplexWeights μ (simplicialWeight X N) where
  measurable i := by
    rw [simplicialWeight_def]; exact (hX.measurable i.1).div (hX.measurable_partialSum N)
  nonneg_ae i := by
    filter_upwards [hX.nonneg_ae_all i.1, hX.partialSum_pos_ae hN] with ω hi hS
    rw [simplicialWeight_apply]; exact div_nonneg hi hS.le
  sum_eq_one_ae := by
    filter_upwards [hX.partialSum_pos_ae hN] with ω hS
    simp only [simplicialWeight_apply, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ X m ω) N, ← partialSum_apply]
    exact div_self hS.ne'
  exchangeable σ := by
    let Φ : (Fin N → ℝ) → (Fin N → ℝ) := fun y i ↦ y i / ∑ j : Fin N, y j
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i).div
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    have hL : (fun ω (i : Fin N) ↦ simplicialWeight X N (σ i) ω) =
        Φ ∘ (fun ω (i : Fin N) ↦ X (σ i).1 ω) := by
      ext ω i; dsimp only [Φ, Function.comp_apply]
      rw [simplicialWeight_apply, Equiv.sum_comp σ (fun j : Fin N ↦ X j.1 ω),
        Fin.sum_univ_eq_sum_range (fun m ↦ X m ω) N, ← partialSum_apply]
    have hR : (fun ω (i : Fin N) ↦ simplicialWeight X N i ω) =
        Φ ∘ (fun ω (i : Fin N) ↦ X i.1 ω) := by
      ext ω i; dsimp only [Φ, Function.comp_apply]
      rw [simplicialWeight_apply, partialSum_apply, ← Fin.sum_univ_eq_sum_range (fun m ↦ X m ω) N]
    rw [hL, hR, ← Measure.map_map hΦ (measurable_pi_iff.mpr fun i ↦ hX.measurable (σ i).1),
      ← Measure.map_map hΦ (measurable_pi_iff.mpr fun i ↦ hX.measurable i.1),
      hX.map_fin_tuple_eq_pi (f := fun i : Fin N ↦ (σ i).1) (Fin.val_injective.comp σ.injective),
      hX.map_fin_tuple_eq_pi Fin.val_injective]

/-- Each simplex weight $W_i = X_i / S_N$ has expectation $\mathbb{E}[W_i] = 1 / N$ (`1 ≤ N`). -/
theorem integral_simplicialWeight_eq_one_div [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ∫ ω, simplicialWeight X N i ω ∂μ = 1 / (N : ℝ) := by
  have hW := isExchangeableSimplexWeights_simplicialWeight hX hN
  have hconst : ∀ j : Fin N, ∫ ω, simplicialWeight X N j ω ∂μ =
      ∫ ω, simplicialWeight X N i ω ∂μ := fun j ↦ by
    simpa only [Fin.prod_univ_one, Matrix.cons_val_zero, pow_one] using
      hW.integral_prod_pow_injective_eq (j := 1)
        (f₁ := fun _ ↦ j) (f₂ := fun _ ↦ i)
        (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b) ![1]
  have hsum : ∑ j : Fin N, ∫ ω, simplicialWeight X N j ω ∂μ = 1 := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦
      by simpa only [Fin.prod_univ_one, Matrix.cons_val_zero, pow_one] using
        hW.integrable_prod_pow (j := 1) (fun _ ↦ j) ![1]]
    rw [integral_congr_ae hW.sum_eq_one_ae, integral_const, probReal_univ, one_smul]
  rw [Fintype.sum_congr _ _ hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  exact eq_one_div_of_mul_eq_one_right hsum

end Weights

/-! ### 3. Offspring law, collision probabilities, Wright–Fisher, and Dirichlet-multinomial -/

/-- Mixed multinomial offspring distribution on `Fin N → ℕ` for the generalized Wright–Fisher model
with weights `simplicialWeight X N` (`1 ≤ N`). -/
noncomputable def offspringLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 1 ≤ N) (X : ℕ → Ω → ℝ) : Measure (Fin N → ℕ) :=
  mixedMultinomialOffspringLaw μ hN (simplicialWeight X N)

lemma offspringLaw_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 1 ≤ N) (X : ℕ → Ω → ℝ) :
    offspringLaw μ hN X = mixedMultinomialOffspringLaw μ hN (simplicialWeight X N) := by rfl

/-- Ancestral collision probability $\Phi_j^{(N)}(k_1, \dots, k_j) = (N)_j \mathbb{E}[W_1^{k_1}
\cdots W_j^{k_j}]$ of the generalized Wright–Fisher Cannings model. -/
noncomputable def modelPhi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) (j : ℕ) (k : Fin j → ℕ) : ℝ :=
  mixedMultinomialPhi μ (simplicialWeight X N) j k

lemma modelPhi_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) (j : ℕ) (k : Fin j → ℕ) :
    modelPhi μ X N j k = mixedMultinomialPhi μ (simplicialWeight X N) j k := by rfl

lemma modelPhi_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {N j : ℕ} (h : j ≤ N) (k : Fin j → ℕ) :
    modelPhi μ X N j k = (Nat.descFactorial N j : ℝ) *
      ∫ ω, ∏ i : Fin j, (simplicialWeight X N (Fin.castLE h i) ω) ^ (k i) ∂μ := by
  rw [modelPhi_def]; exact mixedMultinomialPhi_of_le μ (simplicialWeight X N) h k

lemma modelPhi_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {N j : ℕ} (h : N < j) (k : Fin j → ℕ) :
    modelPhi μ X N j k = 0 := by
  rw [modelPhi_def]; exact mixedMultinomialPhi_of_lt μ (simplicialWeight X N) h k

/-- Pair coalescence probability $c_N = \Phi_1^{(N)}(2) = N \mathbb{E}[W_1^2]$ of the model. -/
noncomputable def modelCoalescenceProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) : ℝ :=
  coalescenceProb μ (simplicialWeight X N)

lemma modelCoalescenceProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) :
    modelCoalescenceProb μ X N = coalescenceProb μ (simplicialWeight X N) := by rfl

lemma modelCoalescenceProb_eq_modelPhi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) :
    modelCoalescenceProb μ X N = modelPhi μ X N 1 ![2] := by
  rw [modelCoalescenceProb_def, modelPhi_def, coalescenceProb_def]

/-- Explicit expectation representation $c_N = N \mathbb{E}[W_1^2]$ (`1 ≤ N`). -/
theorem modelCoalescenceProb_eq_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    modelCoalescenceProb μ X N = (N : ℝ) * ∫ ω, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ := by
  rw [modelCoalescenceProb_def]
  exact coalescenceProb_eq_mul_integral_sq μ hN (simplicialWeight X N)

/-- Effective population size $N_e = 1 / c_N$ of the generalized Wright–Fisher model. -/
noncomputable def modelEffectivePopSize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) : ℝ :=
  effectivePopSize μ (simplicialWeight X N)

lemma modelEffectivePopSize_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) :
    modelEffectivePopSize μ X N = effectivePopSize μ (simplicialWeight X N) := by rfl

lemma modelEffectivePopSize_eq_one_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) :
    modelEffectivePopSize μ X N = 1 / modelCoalescenceProb μ X N := by
  rw [modelEffectivePopSize_def, modelCoalescenceProb_def, effectivePopSize_def]

/-- Discrete-time $n$-coalescent transition matrix entry: when `π ≤ π'`, the
transition probability equals $\Phi_{|\pi'|}^{(N)}(k_1, \dots, k_{|\pi'|})$. -/
theorem model_coalescentTransitionMatrix_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (N : ℕ) {n : ℕ} {π π' : FinPartition n} (h : π ≤ π') :
    coalescentTransitionMatrix (modelPhi μ X N) n π π' =
      modelPhi μ X N π'.numBlocks (FinPartition.mergerSizes π π') :=
  coalescentTransitionMatrix_of_le (modelPhi μ X N) h

section CanningsModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}

/-- Under `IsIIDPosSeq`, `offspringLaw μ hN X` is a probability measure on `Fin N → ℕ`. -/
theorem isProbabilityMeasure_offspringLaw (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (offspringLaw μ hN X) := by
  rw [offspringLaw_def]
  exact isProbabilityMeasure_mixedMultinomialOffspringLaw hN
    (isExchangeableSimplexWeights_simplicialWeight hX hN).measurable

/-- Exact offspring singleton probability formula
$\mathbb{P}(\nu_1 = i_1, \dots, \nu_N = i_N) = \frac{N!}{i_1! \cdots i_N!}
\mathbb{E}[W_1^{i_1} \cdots W_N^{i_N}]$ when $\sum_m i_m = N$. -/
theorem offspringLaw_real_singleton_of_sum_eq (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N)
    {i : Fin N → ℕ} (hi : ∑ m : Fin N, i m = N) :
    (offspringLaw μ hN X).real {i} =
      ((N.factorial : ℝ) / ∏ m : Fin N, ((i m).factorial : ℝ)) *
        ∫ ω, ∏ m : Fin N, (simplicialWeight X N m ω) ^ (i m) ∂μ := by
  rw [offspringLaw_def, mixedMultinomialOffspringLaw_real_singleton_of_sum_eq hN
    (isExchangeableSimplexWeights_simplicialWeight hX hN) hi]
  congr 1
  have hspec : (∏ m : Fin N, ((i m).factorial : ℝ)) * (Nat.multinomial Finset.univ i : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast (hi ▸ Nat.multinomial_spec Finset.univ i)
  have hpos : (0 : ℝ) < ∏ m : Fin N, ((i m).factorial : ℝ) :=
    Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (i m))
  exact eq_div_of_mul_eq hpos.ne' (mul_comm _ _ |>.trans hspec)

/-- Degenerate constant-$c$ case ($X = c > 0$ almost surely): the weights reduce almost surely to
$W_i = 1 / N$, recovering the classical Wright–Fisher offspring law, $c_N = 1 / N$, and
$N_e = N$. -/
theorem wrightFisher_reduction_of_const_ae (hX : IsIIDPosSeq μ X) {c : ℝ} (hc : 0 < c)
    (hconst : ∀ᵐ ω ∂μ, X 0 ω = c) {N : ℕ} (hN : 1 ≤ N) :
    (∀ i : Fin N, ∀ᵐ ω ∂μ, simplicialWeight X N i ω = 1 / (N : ℝ)) ∧
      offspringLaw μ hN X = mixedMultinomialOffspringLaw μ hN (wrightFisherWeights Ω N) ∧
      modelCoalescenceProb μ X N = 1 / (N : ℝ) ∧
      modelEffectivePopSize μ X N = N := by
  have hconst_all : ∀ k : ℕ, ∀ᵐ ω ∂μ, X k ω = c := fun k ↦ by
    have h0 : μ (X 0 ⁻¹' ({c}ᶜ)) = 0 := ae_iff.mp hconst
    rw [ae_iff]; change μ (X k ⁻¹' ({c}ᶜ)) = 0
    have hmap := congrArg (fun ν : Measure ℝ ↦ ν ({c}ᶜ)) (hX.ident k).map_eq
    rwa [Measure.map_apply (hX.measurable k) (measurableSet_singleton c).compl,
      Measure.map_apply (hX.measurable 0) (measurableSet_singleton c).compl, h0] at hmap
  have hae_all : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.range N, X m ω = c :=
    (eventually_all_finset (Finset.range N)).mpr fun m _ ↦ hconst_all m
  have hW_ae : ∀ᵐ ω ∂μ, ∀ i : Fin N, simplicialWeight X N i ω = 1 / (N : ℝ) := by
    filter_upwards [hae_all] with ω hω i
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [simplicialWeight_apply, partialSum_apply, hω i.1 (Finset.mem_range.mpr i.2),
      Finset.sum_congr rfl (fun m hm ↦ hω m hm), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hc.ne']
  have hparam_ae : simplexParamOfWeights hN (simplicialWeight X N) =ᵐ[μ]
      simplexParamOfWeights hN (wrightFisherWeights Ω N) := by
    filter_upwards [hW_ae,
      ae_weights_simplexParamOfWeights hN (isExchangeableSimplexWeights_simplicialWeight hX hN),
      ae_weights_simplexParamOfWeights hN (isExchangeableSimplexWeights_wrightFisherWeights μ hN)]
      with ω h1 h2 h3
    ext i : 2; exact NNReal.coe_injective (by rw [h2 i, h1 i, h3 i, wrightFisherWeights_apply])
  have hoff : offspringLaw μ hN X =
      mixedMultinomialOffspringLaw μ hN (wrightFisherWeights Ω N) := by
    rw [offspringLaw_def, mixedMultinomialOffspringLaw_def, mixedMultinomialOffspringLaw_def]
    exact Measure.bind_congr_right (hparam_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hcN : modelCoalescenceProb μ X N = 1 / (N : ℝ) := by
    rw [modelCoalescenceProb_eq_mul_integral_sq μ X hN,
      integral_congr_ae (hW_ae.mono fun ω hω ↦ by
        rw [hω ⟨0, hN⟩, ← wrightFisherWeights_apply (Ω := Ω)]),
      ← coalescenceProb_eq_mul_integral_sq μ hN (wrightFisherWeights Ω N),
      coalescenceProb_wrightFisherWeights μ hN]
  exact ⟨fun i ↦ hW_ae.mono fun ω hω ↦ hω i, hoff, hcN,
    by rw [modelEffectivePopSize_eq_one_div, hcN, one_div_one_div]⟩

/-- Joint descending factorial moments of the offspring counts:
$\mathbb{E}[(\nu_1)_{k_1} \cdots (\nu_N)_{k_N}] = (N)_{k_1 + \cdots + k_N}
\mathbb{E}[W_1^{k_1} \cdots W_N^{k_N}]$. -/
theorem integral_descFactorial_offspringLaw (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N)
    (k : Fin N → ℕ) :
    (∫ ν, ∏ m : Fin N, (Nat.descFactorial (ν m) (k m) : ℝ) ∂offspringLaw μ hN X) =
      (Nat.descFactorial N (∑ m : Fin N, k m) : ℝ) *
        ∫ ω, ∏ m : Fin N, (simplicialWeight X N m ω) ^ (k m) ∂μ := by
  rw [offspringLaw_def]; exact integral_descFactorial_mixedMultinomialOffspringLaw hN
    (isExchangeableSimplexWeights_simplicialWeight hX hN) k

/-- For `1 ≤ N`, `modelPhi μ X N` forms a valid coalescent collision probability family. -/
theorem isCoalescentProbFamily_modelPhi (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    IsCoalescentProbFamily (modelPhi μ X N) := by
  rw [funext₂ fun j k ↦ modelPhi_def μ X N j k]
  exact isCoalescentProbFamily_mixedMultinomialPhi hN
    (isExchangeableSimplexWeights_simplicialWeight hX hN)

/-- Consistency relation for $\Phi_j^{(N)}$:
$\Phi_j^{(N)}(k_1, \dots, k_j) = \Phi_{j+1}^{(N)}(k_1, \dots, k_j, 1) +
\sum_{i=1}^j \Phi_j^{(N)}(k_1, \dots, k_i + 1, \dots, k_j)$. -/
theorem modelPhi_consistent (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ) {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i) :
    modelPhi μ X N j k = modelPhi μ X N (j + 1) (Fin.snoc k 1) +
      ∑ i : Fin j, modelPhi μ X N j (Function.update k i (k i + 1)) :=
  (isCoalescentProbFamily_modelPhi hX hN).consistent j k hk

/-- Monotonicity relation for $\Phi_j^{(N)}$:
for $l \le j$ and $1 \le m_i \le k_i$, $\Phi_j^{(N)}(k_1, \dots, k_j) \le
\Phi_l^{(N)}(m_1, \dots, m_l)$. -/
theorem modelPhi_mono (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N)
    {l j : ℕ} (hlj : l ≤ j) {m : Fin l → ℕ} {k : Fin j → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hk : ∀ i, 1 ≤ k i)
    (hmk : ∀ i : Fin l, m i ≤ k (Fin.castLE hlj i)) :
    modelPhi μ X N j k ≤ modelPhi μ X N l m :=
  (isCoalescentProbFamily_modelPhi hX hN).mono hlj hm hk hmk

/-- Lower bound $c_N \ge 1 / N$ on the pair coalescence probability (`1 ≤ N`). -/
theorem one_div_le_modelCoalescenceProb (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    1 / (N : ℝ) ≤ modelCoalescenceProb μ X N := by
  rw [modelCoalescenceProb_def]
  exact one_div_le_coalescenceProb hN (isExchangeableSimplexWeights_simplicialWeight hX hN)

/-- Strict positivity $0 < c_N$ of the pair coalescence probability (`1 ≤ N`). -/
theorem modelCoalescenceProb_pos (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    0 < modelCoalescenceProb μ X N := by
  rw [modelCoalescenceProb_def]
  exact coalescenceProb_pos hN (isExchangeableSimplexWeights_simplicialWeight hX hN)

/-- Upper bound $c_N \le 1$ on the pair coalescence probability (`1 ≤ N`). -/
theorem modelCoalescenceProb_le_one (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    modelCoalescenceProb μ X N ≤ 1 := by
  rw [modelCoalescenceProb_def]
  exact coalescenceProb_le_one hN (isExchangeableSimplexWeights_simplicialWeight hX hN)

/-- Upper bound $N_e \le N$ on the effective population size (`1 ≤ N`). -/
theorem modelEffectivePopSize_le (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    modelEffectivePopSize μ X N ≤ N := by
  rw [modelEffectivePopSize_def]
  exact effectivePopSize_le hN (isExchangeableSimplexWeights_simplicialWeight hX hN)

/-- Lower bound $1 \le N_e$ on the effective population size (`1 ≤ N`). -/
theorem one_le_modelEffectivePopSize (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ modelEffectivePopSize μ X N := by
  rw [modelEffectivePopSize_def]
  exact one_le_effectivePopSize hN (isExchangeableSimplexWeights_simplicialWeight hX hN)

/-- Simultaneous pair-merger Cauchy–Schwarz bound $\Phi_2^{(N)}(2, 2) \le \Phi_1^{(N)}(3)$. -/
theorem modelPhi_two_two_le_three (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    modelPhi μ X N 2 ![2, 2] ≤ modelPhi μ X N 1 ![3] := by
  rw [modelPhi_def, modelPhi_def]
  exact mixedMultinomialPhi_two_two_le_three hN
    (isExchangeableSimplexWeights_simplicialWeight hX hN)

/-- Kingman-regime bound $c_N^2 \le \Phi_1^{(N)}(3)$. -/
theorem modelCoalescenceProb_sq_le_three (hX : IsIIDPosSeq μ X) {N : ℕ} (hN : 1 ≤ N) :
    modelCoalescenceProb μ X N ^ 2 ≤ modelPhi μ X N 1 ![3] := by
  rw [modelCoalescenceProb_def, modelPhi_def]
  exact coalescenceProb_sq_le_three hN (isExchangeableSimplexWeights_simplicialWeight hX hN)

end CanningsModel

/-! #### Dirichlet-multinomial constructions (Gamma sampling and negative binomial conditioning) -/

private lemma integral_pow_mul_exp_gammaMeasure {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (k : ℕ) :
    (∫ x, x ^ k * Real.exp (-u * x) ∂gammaMeasure r 1) =
      (ascPochhammer ℝ k).eval r * (1 + u) ^ (-(r + (k : ℝ))) := by
  have hm_pdf : Measurable (gammaPDF r 1) :=
    (show gammaPDF r 1 = fun x ↦ ENNReal.ofReal (gammaPDFReal r 1 x) from rfl) ▸
      (measurable_gammaPDFReal r 1).ennreal_ofReal
  have hlt_pdf : ∀ᵐ x ∂volume, gammaPDF r 1 x < ⊤ :=
    Eventually.of_forall fun x ↦ by rw [gammaPDF_eq]; exact ENNReal.ofReal_lt_top
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm_pdf hlt_pdf]
  have hae : (fun x : ℝ ↦ (gammaPDF r 1 x).toReal • (x ^ k * Real.exp (-u * x))) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator
        (fun x ↦ (Real.Gamma r)⁻¹ * (x ^ ((r + k) - 1) * Real.exp (-((1 + u) * x)))) := by
    filter_upwards [Ioi_ae_eq_Ici.symm] with x hx
    by_cases hx0 : 0 < x
    · rw [Set.indicator_of_mem hx0, gammaPDF_of_nonneg hx0.le,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.one_rpow, one_div, one_mul]
      have hpow : x ^ (r - 1) * x ^ k = x ^ ((r + (k : ℝ)) - 1) := by
        rw [← Real.rpow_natCast x k, ← Real.rpow_add hx0]; congr 1; ring
      have hexp : Real.exp (-x) * Real.exp (-u * x) = Real.exp (-((1 + u) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.Gamma r)⁻¹ * x ^ (r - 1) * Real.exp (-x) * (x ^ k * Real.exp (-u * x))
          = (Real.Gamma r)⁻¹ * ((x ^ (r - 1) * x ^ k) * (Real.exp (-x) * Real.exp (-u * x))) := by
            ring
        _ = (Real.Gamma r)⁻¹ * (x ^ ((r + (k : ℝ)) - 1) * Real.exp (-((1 + u) * x))) := by
            rw [hpow, hexp]
    · rw [Set.indicator_of_notMem hx0]
      rcases lt_or_eq_of_le (not_lt.mp hx0) with hlt | rfl
      · rw [gammaPDF_of_neg hlt, ENNReal.toReal_zero, zero_smul]
      · exact False.elim (hx0 (hx.mp (le_rfl : (0 : ℝ) ∈ Ici 0)))
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < r + (k : ℝ))
      (by linarith : 0 < 1 + u)]
  have hpoch : Real.Gamma (r + (k : ℝ)) / Real.Gamma r = (ascPochhammer ℝ k).eval r :=
    Real.Gamma_add_nat_div_Gamma_eq r fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [one_div, Real.inv_rpow (by linarith : 0 ≤ 1 + u), ← Real.rpow_neg (by linarith : 0 ≤ 1 + u)]
  calc (Real.Gamma r)⁻¹ * ((1 + u) ^ (-(r + (k : ℝ))) * Real.Gamma (r + (k : ℝ)))
      = (Real.Gamma (r + (k : ℝ)) / Real.Gamma r) * (1 + u) ^ (-(r + (k : ℝ))) := by ring
    _ = (ascPochhammer ℝ k).eval r * (1 + u) ^ (-(r + (k : ℝ))) := by rw [hpoch]

private lemma pow_mul_exp_neg_mul_le {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-u * x) ≤ (max 1 ((k : ℝ) / u)) ^ k := by
  rcases eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : u * x / k ≤ Real.exp (u * x / k) :=
      (le_add_of_nonneg_left zero_le_one).trans (by simpa [add_comm] using Real.add_one_le_exp _)
    have hpow := pow_le_pow_left₀ (by positivity) h1 k
    rw [div_pow, ← Real.exp_nat_mul] at hpow
    have hmul : (u * x) ^ k / (k : ℝ) ^ k * Real.exp (-u * x) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-u * x)).le
      have hexp : Real.exp ((k : ℝ) * (u * x / k)) * Real.exp (-u * x) = 1 := by
        rw [← Real.exp_add, mul_div_cancel₀ _ hk_pos.ne']
        ring_nf; exact Real.exp_zero
      rwa [hexp] at h2
    have hxk : x ^ k * Real.exp (-u * x) ≤ ((k : ℝ) / u) ^ k := by
      rw [div_pow, le_div_iff₀ (pow_pos hu k)]
      have h3 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hk_pos.le k)
      have h4 : (u * x) ^ k / (k : ℝ) ^ k * Real.exp (-u * x) * (k : ℝ) ^ k =
          x ^ k * Real.exp (-u * x) * u ^ k := by rw [mul_pow]; field_simp [hk_pos.ne']
      rwa [h4, one_mul] at h3
    exact hxk.trans (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) k)

/-- Gamma construction of the symmetric Dirichlet-multinomial Cannings offspring law: if
$X \sim \mathrm{Gamma}(r, 1)$ ($r > 0$), then for $N \ge 1$ and $(i_1, \dots, i_N) \in \mathbb{N}^N$
with $\sum_m i_m = N$,
$\mathbb{P}(\nu = i) = \frac{N!}{i_1! \cdots i_N!}
\frac{[r]_{i_1} \cdots [r]_{i_N}}{[r N]_N}$. -/
theorem offspringLaw_real_singleton_of_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X)
    {r : ℝ} (hr : 0 < r) (hlaw : lawX μ X = gammaMeasure r 1)
    {N : ℕ} (hN : 1 ≤ N) {i : Fin N → ℕ} (hi : ∑ m : Fin N, i m = N) :
    (offspringLaw μ hN X).real {i} =
      (N.factorial : ℝ) / (∏ m : Fin N, ((i m).factorial : ℝ)) *
        (∏ m : Fin N, (ascPochhammer ℝ (i m)).eval r) / (ascPochhammer ℝ N).eval (r * N) := by
  rw [offspringLaw_real_singleton_of_sum_eq hX hN hi]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrN_pos : 0 < r * N := mul_pos hr hN_pos
  let F : ℝ × Ω → ℝ := fun p ↦ p.1 ^ ((N : ℝ) - 1) *
    ∏ m : Fin N, ((X m.1 p.2) ^ (i m) * Real.exp (-p.1 * X m.1 p.2))
  have hlap_S : ∀ᵐ ω ∂μ, ∏ m : Fin N, (simplicialWeight X N m ω) ^ (i m) =
      (Real.Gamma N)⁻¹ * ∫ u in Ioi (0 : ℝ), F (u, ω) := by
    filter_upwards [(eventually_all_finset (Finset.range N)).mpr fun m _ ↦ hX.pos_ae_all m]
      with ω hpos
    have hS : 0 < partialSum X N ω := by
      rw [partialSum_apply]
      exact lt_of_lt_of_le (hpos 0 (Finset.mem_range.mpr hN))
        (Finset.single_le_sum (fun m hm ↦ (hpos m hm).le) (Finset.mem_range.mpr hN))
    have hprod_W : ∏ m : Fin N, (simplicialWeight X N m ω) ^ (i m) =
        (∏ m : Fin N, (X m.1 ω) ^ (i m)) * (1 / partialSum X N ω) ^ (N : ℝ) := by
      simp only [simplicialWeight_apply, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hi, one_div,
        Real.inv_rpow hS.le, Real.rpow_natCast, div_eq_mul_inv]
    have hinvS : (1 / partialSum X N ω) ^ (N : ℝ) = (Real.Gamma N)⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ ((N : ℝ) - 1) * Real.exp (-(partialSum X N ω * u)) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hN_pos hS, ← mul_assoc,
        mul_comm (Real.Gamma N)⁻¹, mul_assoc,
        inv_mul_cancel₀ (Real.Gamma_pos_of_pos hN_pos).ne', mul_one]
    rw [hprod_W, hinvS, mul_comm (∏ m : Fin N, (X m.1 ω) ^ (i m)), mul_assoc,
      ← MeasureTheory.integral_mul_const]
    refine congrArg ((Real.Gamma N)⁻¹ * ·) (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_)
    have hexp_sum : Real.exp (-(partialSum X N ω * u)) =
        ∏ m : Fin N, Real.exp (-u * X m.1 ω) := by
      rw [← Real.exp_sum, partialSum_apply, ← Fin.sum_univ_eq_sum_range]
      congr 1; simp [Finset.mul_sum, mul_comm]
    dsimp only [F]; rw [hexp_sum, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (u ^ ((N : ℝ) - 1) * ·) (Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _)
  have hF_meas : Measurable F :=
    (measurable_fst.pow_const _).mul <| Finset.measurable_prod Finset.univ fun m _ ↦
      ((hX.measurable m.1).comp measurable_snd |>.pow_const (i m)).mul
        (((measurable_fst.neg.mul ((hX.measurable m.1).comp measurable_snd))).exp)
  have h_inner_u : ∀ u > (0 : ℝ), ∫ ω, F (u, ω) ∂μ =
      (∏ m : Fin N, (ascPochhammer ℝ (i m)).eval r) *
        (u ^ ((N : ℝ) - 1) * (1 + u) ^ (-((N : ℝ) + r * N))) := fun u hu ↦ by
    dsimp only [F]; rw [integral_const_mul]
    have hind : iIndepFun (fun (m : Fin N) ω ↦ X m.1 ω) μ := hX.iIndep.precomp Fin.val_injective
    have hprod_int := hind.integral_fun_prod_comp (f := fun m x ↦ x ^ (i m) * Real.exp (-u * x))
      (fun m ↦ (hX.measurable m.1).aemeasurable)
      (fun m ↦ ((measurable_id.pow_const (i m)).mul
        (measurable_id.const_mul (-u)).exp).aestronglyMeasurable)
    have hfac : ∀ m : Fin N, ∫ ω, (X m.1 ω) ^ (i m) * Real.exp (-u * X m.1 ω) ∂μ =
        (ascPochhammer ℝ (i m)).eval r * (1 + u) ^ (-(r + (i m : ℝ))) := fun m ↦ by
      have hm_g : Measurable (fun x : ℝ ↦ x ^ (i m) * Real.exp (-u * x)) :=
        (continuous_pow (i m)).measurable.mul ((measurable_id.const_mul (-u)).exp)
      have hint_eq := integral_map (μ := μ) (φ := X m.1)
        (f := fun x : ℝ ↦ x ^ (i m) * Real.exp (-u * x))
        (hX.measurable m.1).aemeasurable hm_g.aestronglyMeasurable
      rw [← hint_eq, hX.map_eq_lawX m.1, hlaw]
      exact integral_pow_mul_exp_gammaMeasure hr hu (i m)
    rw [hprod_int]; simp_rw [hfac, Finset.prod_mul_distrib]
    have h1u : 0 < 1 + u := by linarith
    have hprod_rpow : (∏ m : Fin N, (1 + u) ^ (-(r + (i m : ℝ)))) =
        (1 + u) ^ (-((N : ℝ) + r * N)) := by
      have hp1 : (∏ m : Fin N, (1 + u) ^ (-(r + (i m : ℝ)))) =
          (1 + u) ^ (∑ m : Fin N, -(r + (i m : ℝ))) := by
        induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add h1u]
      rw [hp1]; congr 1
      have hiR : (∑ x : Fin N, (i x : ℝ)) = (N : ℝ) := by exact_mod_cast hi
      simp only [neg_add_rev, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hiR]; ring
    rw [hprod_rpow]; ring
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm.aemeasurable]
    have hae_u : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
        ∫⁻ ω, ‖F (u, ω)‖ₑ ∂μ = ENNReal.ofReal (∫ ω, F (u, ω) ∂μ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hnn_ω : ∀ᵐ ω ∂μ, 0 ≤ F (u, ω) :=
        (eventually_all.mpr fun m : Fin N ↦ hX.nonneg_ae_all m.1).mono fun ω hω ↦
          mul_nonneg (Real.rpow_nonneg hu.le _)
            (Finset.prod_nonneg fun m _ ↦ mul_nonneg (pow_nonneg (hω m) _) (Real.exp_pos _).le)
      have hint_u : Integrable (fun ω ↦ F (u, ω)) μ := by
        dsimp only [F]; refine Integrable.const_mul ?_ _
        refine Integrable.of_bound
          (Finset.measurable_prod Finset.univ fun m _ ↦
            ((hX.measurable m.1).pow_const (i m)).mul
              ((hX.measurable m.1).const_mul (-u)).exp).aestronglyMeasurable
          (∏ m : Fin N, (max 1 ((i m : ℝ) / u)) ^ (i m)) ?_
        filter_upwards [(eventually_all.mpr fun m : Fin N ↦ hX.nonneg_ae_all m.1)] with ω hω
        rw [Real.norm_of_nonneg
          (Finset.prod_nonneg fun m _ ↦ mul_nonneg (pow_nonneg (hω m) _) (Real.exp_pos _).le)]
        exact Finset.prod_le_prod₀
          (fun m _ ↦ mul_nonneg (pow_nonneg (hω m) _) (Real.exp_pos _).le)
          (fun m _ ↦ pow_mul_exp_neg_mul_le hu (hω m) (i m))
      rw [lintegral_congr_ae (hnn_ω.mono fun _ hω ↦ Real.eNorm_eq_ofReal hω),
        ← ofReal_integral_eq_lintegral_ofReal hint_u hnn_ω]
    rw [lintegral_congr_ae hae_u]
    have hbeta := (TauCeti.integrableOn_rpow_mul_one_add_rpow hN_pos hrN_pos).const_mul
      (∏ m : Fin N, (ascPochhammer ℝ (i m)).eval r)
    have hae_eq : (fun u : ℝ ↦ ENNReal.ofReal (∫ ω, F (u, ω) ∂μ)) =ᵐ[volume.restrict (Ioi 0)]
        fun u ↦ ‖(∏ m : Fin N, (ascPochhammer ℝ (i m)).eval r) *
          (u ^ ((N : ℝ) - 1) * (1 + u) ^ (-((N : ℝ) + r * N)))‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hpoch_nn : 0 ≤ ∏ m : Fin N, (ascPochhammer ℝ (i m)).eval r :=
        Finset.prod_nonneg fun m _ ↦ by
          rw [← Real.Gamma_add_nat_div_Gamma_eq r
            (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])]
          exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
            (Real.Gamma_pos_of_pos hr).le
      rw [h_inner_u u hu, Real.eNorm_eq_ofReal (mul_nonneg hpoch_nn
        (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg (by linarith) _)))]
    rw [lintegral_congr_ae hae_eq]; exact hbeta.2
  have hmom : ∫ ω, ∏ m : Fin N, (simplicialWeight X N m ω) ^ (i m) ∂μ =
      (∏ m : Fin N, (ascPochhammer ℝ (i m)).eval r) / (ascPochhammer ℝ N).eval (r * N) := by
    have hswap : (∫ ω, (∫ u in Ioi (0 : ℝ), F (u, ω)) ∂μ) =
        ∫ u in Ioi (0 : ℝ), ∫ ω, F (u, ω) ∂μ :=
      (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
    rw [integral_congr_ae hlap_S, integral_const_mul, hswap,
      setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ h_inner_u u hu), integral_const_mul,
      TauCeti.integral_rpow_mul_one_add_rpow hN_pos hrN_pos, ProbabilityTheory.beta]
    have hpochN : Real.Gamma (r * N + (N : ℝ)) / Real.Gamma (r * N) =
        (ascPochhammer ℝ N).eval (r * N) :=
      Real.Gamma_add_nat_div_Gamma_eq (r * N) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG1 : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hN_pos).ne'
    have hG2 : Real.Gamma (r * N) ≠ 0 := (Real.Gamma_pos_of_pos hrN_pos).ne'
    have hG3 : Real.Gamma ((N : ℝ) + r * N) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [add_comm (N : ℝ) (r * N), ← hpochN]; field_simp [hG1, hG2, hG3]
  rw [hmom]; ring

private lemma map_sum_negativeBinomial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {Y : Fin N → Ω → ℕ}
    (hmeas : ∀ m, Measurable (Y m)) (hind : iIndepFun Y μ)
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1)
    (hlaw : ∀ m, μ.map (Y m) = TauCeti.Probability.negativeBinomialMeasure r p)
    (s : Finset (Fin N)) :
    μ.map (fun ω ↦ ∑ m ∈ s, Y m ω) =
      TauCeti.Probability.negativeBinomialMeasure (r * s.card) p := by
  induction s using Finset.cons_induction with
  | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero,
        TauCeti.Probability.negativeBinomialMeasure_zero hp hp1.le]
      exact (Measure.map_const μ 0).trans (by simp)
  | cons a t hat ih =>
      have hind_at : IndepFun (Y a) (fun ω ↦ ∑ m ∈ t, Y m ω) μ := by
        have h := hind.indepFun_finset ({a} : Finset (Fin N)) t
          (Finset.disjoint_singleton_left.mpr hat) hmeas
        have hc := h.comp (measurable_pi_apply ⟨a, Finset.mem_singleton_self a⟩)
          (Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m)
        convert hc using 1
        · rfl
        · ext ω; exact (Finset.sum_attach t (fun m ↦ Y m ω)).symm
      have hprod_eq := (indepFun_iff_map_prod_eq_prod_map_map (hmeas a).aemeasurable
        (Finset.measurable_sum t fun m _ ↦ hmeas m).aemeasurable).mp hind_at
      have hconv : μ.map (fun ω ↦ Y a ω + ∑ m ∈ t, Y m ω) =
          (μ.map (Y a)) ∗ (μ.map (fun ω ↦ ∑ m ∈ t, Y m ω)) := by
        have hadd : Measurable (fun x : ℕ × ℕ ↦ x.1 + x.2) := measurable_fst.add measurable_snd
        rw [Measure.conv, ← hprod_eq,
          Measure.map_map hadd ((hmeas a).prodMk (Finset.measurable_sum t fun m _ ↦ hmeas m))]
        rfl
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      rw [hconv, hlaw a, ih,
        TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure hr.le
          (mul_nonneg hr.le (Nat.cast_nonneg _))]
      congr 1; ring

/-- Conditional negative binomial construction of the symmetric Dirichlet-multinomial offspring
law: if $Y_1, \dots, Y_N$ are i.i.d. $\mathrm{NegBin}(r, p)$ ($r > 0$, $p \in (0, 1)$), then
conditioning on $\sum_{m=1}^N Y_m = N$ yields the Dirichlet-multinomial singleton mass. -/
theorem cond_negativeBinomial_sum_eq_dirichletMultinomial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {Y : Fin N → Ω → ℕ}
    (hmeas : ∀ m, Measurable (Y m)) (hind : iIndepFun Y μ)
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1)
    (hlaw : ∀ m, μ.map (Y m) = TauCeti.Probability.negativeBinomialMeasure r p)
    {i : Fin N → ℕ} (hi : ∑ m : Fin N, i m = N) :
    (μ[|{ω | ∑ m : Fin N, Y m ω = N}]).real {ω | (fun m ↦ Y m ω) = i} =
      (N.factorial : ℝ) / (∏ m : Fin N, ((i m).factorial : ℝ)) *
        (∏ m : Fin N, (ascPochhammer ℝ (i m)).eval r) / (ascPochhammer ℝ N).eval (r * N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrN_pos : 0 < r * N := mul_pos hr hN_pos
  have hprob_nb : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1.le
  have hY_meas : Measurable (fun ω m ↦ Y m ω) := measurable_pi_iff.mpr hmeas
  have hS_meas : Measurable (fun ω ↦ ∑ m : Fin N, Y m ω) :=
    Finset.measurable_sum Finset.univ fun m _ ↦ hmeas m
  have hsub : ((fun ω m ↦ Y m ω) ⁻¹' {i}) ⊆ {ω | ∑ m : Fin N, Y m ω = N} := fun ω hω ↦ by
    rw [mem_preimage, mem_singleton_iff] at hω; rw [Set.mem_ofPred_eq]
    rw [Finset.sum_congr rfl fun m _ ↦ congrFun hω m, hi]
  change (μ[|{ω | ∑ m : Fin N, Y m ω = N}]).real ((fun ω m ↦ Y m ω) ⁻¹' {i}) = _
  rw [ProbabilityTheory.cond_real_of_subset (hY_meas (measurableSet_singleton i)) hsub]
  have hmap_pi : μ.map (fun ω m ↦ Y m ω) =
      Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.negativeBinomialMeasure r p) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun m ↦ (hmeas m).aemeasurable)).mp hind]
    congr 1; ext m : 1; exact hlaw m
  have hnum : μ.real {ω | (fun m ↦ Y m ω) = i} =
      (∏ m : Fin N, ((ascPochhammer ℝ (i m)).eval r / ((i m).factorial : ℝ))) *
        (p ^ (r * N) * (1 - p) ^ N) := by
    have hm1 : μ.real {ω | (fun m ↦ Y m ω) = i} = (μ.map (fun ω m ↦ Y m ω)).real {i} := by
      simp only [Measure.real_def, Measure.map_apply hY_meas (measurableSet_singleton i)]; rfl
    rw [hm1, hmap_pi, Measure.real_def,
      show ({i} : Set (Fin N → ℕ)) = Set.univ.pi (fun m ↦ {i m}) by ext x; simp [funext_iff],
      Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← Measure.real_def,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp hp1.le,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne']
    have hterm : ∀ m : Fin N,
        Real.Gamma ((i m : ℝ) + r) / ((i m).factorial * Real.Gamma r) * p ^ r * (1 - p) ^ i m =
          ((ascPochhammer ℝ (i m)).eval r / ((i m).factorial : ℝ)) *
            (p ^ r * (1 - p) ^ i m) := fun m ↦ by
      have hp_m : Real.Gamma (r + (i m : ℝ)) / Real.Gamma r = (ascPochhammer ℝ (i m)).eval r :=
        Real.Gamma_add_nat_div_Gamma_eq r fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [add_comm (i m : ℝ) r, ← div_div, div_right_comm, hp_m]; ring
    simp_rw [show Real.rpow p r = p ^ r from rfl, hterm, Finset.prod_mul_distrib]; congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast (p ^ r) N,
      ← Real.rpow_mul hp.le, Finset.prod_pow_eq_pow_sum, hi]
  have hden : μ.real {ω | ∑ m : Fin N, Y m ω = N} =
      ((ascPochhammer ℝ N).eval (r * N) / (N.factorial : ℝ)) * (p ^ (r * N) * (1 - p) ^ N) := by
    have hmap_sum := map_sum_negativeBinomial hmeas hind hr hp hp1 hlaw Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hmap_sum
    have hm2 : μ.real {ω | ∑ m : Fin N, Y m ω = N} =
        (μ.map (fun ω ↦ ∑ m : Fin N, Y m ω)).real {N} := by
      simp only [Measure.real_def, Measure.map_apply hS_meas (measurableSet_singleton N)]; rfl
    rw [hm2, hmap_sum,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hrN_pos.le hp hp1.le,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hrN_pos.ne',
      show Real.rpow p (r * N) = p ^ (r * N) from rfl]
    have hpN : Real.Gamma (r * N + (N : ℝ)) / Real.Gamma (r * N) =
        (ascPochhammer ℝ N).eval (r * N) :=
      Real.Gamma_add_nat_div_Gamma_eq (r * N) fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [add_comm (N : ℝ) (r * N), ← div_div, div_right_comm, hpN]; ring
  change μ.real {ω | (fun m ↦ Y m ω) = i} / μ.real {ω | ∑ m : Fin N, Y m ω = N} = _
  rw [hnum, hden]
  have hpos_p : p ^ (r * N) * (1 - p) ^ N ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hp _).ne' (pow_ne_zero N (sub_pos.mpr hp1).ne')
  have hpos_N : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hpos_poch : (ascPochhammer ℝ N).eval (r * N) ≠ 0 := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (r * N)
      (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])]
    exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
      (Real.Gamma_pos_of_pos hrN_pos).ne'
  rw [mul_div_mul_right _ _ hpos_p, Finset.prod_div_distrib]
  field_simp [hpos_N, hpos_poch]

/-! ### 4. Moments, Laplace transform, regular-tail condition, and $\ell^*$ -/

/-- Extended mean $\mu = \mathbb{E}[X_0] \in (0, \infty]$ valued in `ℝ≥0∞`. -/
noncomputable def ennrealMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂μ

lemma ennrealMean_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    ennrealMean μ X = ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂μ := by rfl

/-- Finite real mean $\mathbb{E}[X_0] = \int_\Omega X_0\,\mathrm{d}\mu$. -/
noncomputable def meanX {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, X 0 ω ∂μ

lemma meanX_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    meanX μ X = ∫ ω, X 0 ω ∂μ := by rfl

/-- Real second moment $\rho = \mathbb{E}[X_0^2] = \int_\Omega X_0^2\,\mathrm{d}\mu$. -/
noncomputable def secondMomentX {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, (X 0 ω) ^ 2 ∂μ

lemma secondMomentX_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    secondMomentX μ X = ∫ ω, (X 0 ω) ^ 2 ∂μ := by rfl

/-- Laplace transform $\psi(u) = \mathbb{E}[\mathrm{e}^{-u X_0}]$ of $X_0$. -/
noncomputable def laplaceX {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (u : ℝ) : ℝ :=
  ∫ ω, Real.exp (-u * X 0 ω) ∂μ

lemma laplaceX_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    laplaceX μ X = fun u : ℝ ↦ ∫ ω, Real.exp (-u * X 0 ω) ∂μ := by rfl

@[simp, grind =]
lemma laplaceX_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (u : ℝ) :
    laplaceX μ X u = ∫ ω, Real.exp (-u * X 0 ω) ∂μ := by rfl

lemma laplaceX_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) : laplaceX μ X 0 = 1 := by simp

section MomentsLaplace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The extended mean `ennrealMean μ X` is always strictly positive under `IsIIDPosSeq`. -/
theorem IsIIDPosSeq.ennrealMean_pos [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) :
    0 < ennrealMean μ X := by
  rw [ennrealMean_def, lintegral_pos_iff_support (hX.measurable 0).ennreal_ofReal]
  have hsupp : Function.support (fun ω ↦ ENNReal.ofReal (X 0 ω)) = {ω | 0 < X 0 ω} := by
    ext ω; simp [Function.mem_support, ENNReal.ofReal_eq_zero]
  rw [hsupp]
  have h1 : μ {ω | 0 < X 0 ω} = 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_congr (ae_eq_univ.mpr hX.pos_ae)
  simp [h1]

lemma IsIIDPosSeq.integral_eq_meanX (hX : IsIIDPosSeq μ X) (k : ℕ) :
    ∫ ω, X k ω ∂μ = meanX μ X := by rw [meanX_def]; exact (hX.ident k).integral_eq

/-- When `X 0` is integrable, `ennrealMean μ X = ENNReal.ofReal (meanX μ X)`. -/
theorem IsIIDPosSeq.ennrealMean_eq_ofReal_meanX (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) :
    ennrealMean μ X = ENNReal.ofReal (meanX μ X) := by
  rw [ennrealMean_def, meanX_def]
  exact (ofReal_integral_eq_lintegral_ofReal hint (hX.nonneg_ae_all 0)).symm

/-- When `X 0` is not integrable, `ennrealMean μ X = ⊤`. -/
theorem IsIIDPosSeq.ennrealMean_eq_top_of_not_integrable (hX : IsIIDPosSeq μ X)
    (hnot : ¬ Integrable (X 0) μ) : ennrealMean μ X = ⊤ := by
  rw [ennrealMean_def]
  by_contra hne; apply hnot
  refine ⟨(hX.measurable 0).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae
    ((hX.nonneg_ae_all 0).mono fun _ hω ↦ Real.eNorm_eq_ofReal hω)]
  exact lt_top_iff_ne_top.mpr hne

/-- When `X 0` is integrable, `0 < meanX μ X`. -/
theorem IsIIDPosSeq.meanX_pos [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) : 0 < meanX μ X :=
  ENNReal.ofReal_pos.mp (hX.ennrealMean_eq_ofReal_meanX hint ▸ hX.ennrealMean_pos)

lemma IsIIDPosSeq.integral_sq_eq_secondMomentX (hX : IsIIDPosSeq μ X) (k : ℕ) :
    ∫ ω, (X k ω) ^ 2 ∂μ = secondMomentX μ X := by
  rw [secondMomentX_def]; exact ((hX.ident k).comp (measurable_id.pow_const 2)).integral_eq

/-- Square-integrability of `X 0` on a finite measure space implies integrability of `X 0`. -/
theorem IsIIDPosSeq.integrable_of_integrable_sq [IsFiniteMeasure μ] (hX : IsIIDPosSeq μ X)
    (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) : Integrable (X 0) μ := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono' (hX.measurable 0).aestronglyMeasurable ?_
  filter_upwards [hX.nonneg_ae_all 0] with ω hω
  rw [Real.norm_of_nonneg hω]
  change X 0 ω ≤ 1 + (X 0 ω) ^ 2
  nlinarith [sq_nonneg (X 0 ω - 1)]

/-- When `(X 0)^2` is integrable, `0 < secondMomentX μ X`. -/
theorem IsIIDPosSeq.secondMomentX_pos [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ) : 0 < secondMomentX μ X := by
  have hint1 : Integrable (X 0) μ := hX.integrable_of_integrable_sq hsq
  have hm := hX.meanX_pos hint1
  let c := meanX μ X
  have hvar : 0 ≤ ∫ ω, (((X 0 ω) ^ 2 - (2 * c) * X 0 ω) + c ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by
      change 0 ≤ ((X 0 ω) ^ 2 - (2 * c) * X 0 ω) + c ^ 2
      nlinarith [sq_nonneg (X 0 ω - c)]
  rw [integral_add (f := fun ω ↦ (X 0 ω) ^ 2 - (2 * c) * X 0 ω) (g := fun _ ↦ c ^ 2)
      (hsq.sub (hint1.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub (f := fun ω ↦ (X 0 ω) ^ 2) (g := fun ω ↦ (2 * c) * X 0 ω)
      hsq (hint1.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    ← secondMomentX_def, ← meanX_def] at hvar
  dsimp only [c] at hvar
  nlinarith [sq_pos_of_pos hm]

lemma IsIIDPosSeq.laplaceX_eq_integral_lawX (hX : IsIIDPosSeq μ X) (u : ℝ) :
    laplaceX μ X u = ∫ x, Real.exp (-u * x) ∂lawX μ X := by
  rw [laplaceX_apply, lawX_def]
  exact (integral_map (hX.measurable 0).aemeasurable
    (measurable_id.const_mul (-u)).exp.aestronglyMeasurable).symm

lemma IsIIDPosSeq.integrable_exp_neg_mul [IsFiniteMeasure μ] (hX : IsIIDPosSeq μ X)
    {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : Integrable (fun ω ↦ Real.exp (-u * X k ω)) μ := by
  refine Integrable.of_bound ((hX.measurable k).const_mul (-u)).exp.aestronglyMeasurable 1 ?_
  filter_upwards [hX.nonneg_ae_all k] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- For `u ≥ 0`, `0 < laplaceX μ X u`. -/
theorem IsIIDPosSeq.laplaceX_pos [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {u : ℝ} (hu : 0 ≤ u) : 0 < laplaceX μ X u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · have := hX.isProbabilityMeasure_lawX
    rw [hX.laplaceX_eq_integral_lawX]
    simpa using integral_pow_mul_exp_neg_mul_pos hX.lawX_Iio_zero
      (by simp [hX.lawX_Ioi_zero]) hu_pos 0

/-- For `u ≥ 0`, `laplaceX μ X u ≤ 1`. -/
theorem IsIIDPosSeq.laplaceX_le_one [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {u : ℝ} (hu : 0 ≤ u) : laplaceX μ X u ≤ 1 := by
  rw [laplaceX_apply]
  refine (integral_mono_ae (hX.integrable_exp_neg_mul hu 0) (integrable_const 1) ?_).trans
    (by simp)
  filter_upwards [hX.nonneg_ae_all 0] with ω hω
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- `laplaceX μ X` is strictly decreasing on `[0, ∞)` because `X 0 > 0` almost surely. -/
theorem IsIIDPosSeq.strictAntiOn_laplaceX [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) :
    StrictAntiOn (laplaceX μ X) (Ici 0) := by
  intro u hu v hv huv
  rw [laplaceX_apply, laplaceX_apply]
  have hsub : 0 < ∫ ω, (Real.exp (-u * X 0 ω) - Real.exp (-v * X 0 ω)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hae : ∀ᵐ ω ∂μ, Real.exp (-u * X 0 ω) - Real.exp (-v * X 0 ω) ≠ 0 :=
        hX.pos_ae.mono fun ω hω ↦ (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))).ne'
      have h1 : μ (Function.support (fun ω ↦ Real.exp (-u * X 0 ω) - Real.exp (-v * X 0 ω))) = 1 :=
        measure_univ (μ := μ) ▸ measure_congr (ae_eq_univ.mpr hae)
      rw [h1]; exact zero_lt_one
    · exact hX.pos_ae.mono fun ω hω ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    · exact (hX.integrable_exp_neg_mul hu 0).sub (hX.integrable_exp_neg_mul hv 0)
  rw [integral_sub (hX.integrable_exp_neg_mul hu 0) (hX.integrable_exp_neg_mul hv 0)] at hsub
  linarith

/-- Laplace transform of a partial sum: $\mathbb{E}[\mathrm{e}^{-u S_m}] = \psi(u)^m$. -/
theorem IsIIDPosSeq.integral_exp_neg_mul_partialSum (hX : IsIIDPosSeq μ X) (u : ℝ) (m : ℕ) :
    ∫ ω, Real.exp (-u * partialSum X m ω) ∂μ = (laplaceX μ X u) ^ m := by
  have heq : (fun ω ↦ Real.exp (-u * partialSum X m ω)) =
      fun ω ↦ ∏ i : Fin m, Real.exp (-u * X i.1 ω) := by
    ext ω; rw [← Real.exp_sum, partialSum_apply, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [heq]
  have hind : iIndepFun (fun (i : Fin m) ω ↦ X i.1 ω) μ := hX.iIndep.precomp Fin.val_injective
  rw [hind.integral_fun_prod_comp (f := fun _ x ↦ Real.exp (-u * x))
    (fun i ↦ (hX.measurable i.1).aemeasurable)
    (fun _ ↦ (measurable_id.const_mul (-u)).exp.aestronglyMeasurable)]
  have hterm : ∀ i : Fin m, ∫ ω, Real.exp (-u * X i.1 ω) ∂μ = laplaceX μ X u := fun i ↦
    ((hX.ident i.1).comp (measurable_id.const_mul (-u)).exp).integral_eq
  rw [Fintype.prod_congr _ _ hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end MomentsLaplace

/-- Regular-variation tail condition: $\ell$ is Borel measurable, strictly
positive on $(0, \infty)$, and slowly varying at $+\infty$, with
$\mathbb{P}(X_0 > x) \sim x^{-\alpha} \ell(x)$ as $x \to +\infty$. -/
structure HasRegularTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (α : ℝ) (ℓ : ℝ → ℝ) : Prop where
  /-- Borel measurability of the slowly varying factor `ℓ`. -/
  measurable : Measurable ℓ
  /-- Strict positivity `0 < ℓ x` on `(0, ∞)`. -/
  pos : ∀ x > 0, 0 < ℓ x
  /-- Slow variation of `ℓ` at `+∞`. -/
  slowlyVarying : IsSlowlyVarying ℓ
  /-- Asymptotic tail equivalence `μ.real {ω | x < X 0 ω} ~[atTop] x ^ (-α) * ℓ x`. -/
  tail_equiv : (fun x : ℝ ↦ μ.real {ω | x < X 0 ω}) ~[atTop] (fun x : ℝ ↦ x ^ (-α) * ℓ x)

@[simp, grind =]
lemma hasRegularTail_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {α : ℝ} {ℓ : ℝ → ℝ} :
    HasRegularTail μ X α ℓ ↔
      Measurable ℓ ∧ (∀ x > 0, 0 < ℓ x) ∧ IsSlowlyVarying ℓ ∧
      ((fun x : ℝ ↦ μ.real {ω | x < X 0 ω}) ~[atTop] (fun x : ℝ ↦ x ^ (-α) * ℓ x)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

lemma hasRegularTail_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (α : ℝ) (ℓ : ℝ → ℝ) :
    HasRegularTail μ X α ℓ =
      (Measurable ℓ ∧ (∀ x > 0, 0 < ℓ x) ∧ IsSlowlyVarying ℓ ∧
        ((fun x : ℝ ↦ μ.real {ω | x < X 0 ω}) ~[atTop] (fun x : ℝ ↦ x ^ (-α) * ℓ x))) :=
  propext hasRegularTail_iff

lemma HasRegularTail.lawX_tail_equiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) :
    (fun x : ℝ ↦ (lawX μ X).real (Ioi x)) ~[atTop] (fun x : ℝ ↦ x ^ (-α) * ℓ x) :=
  ht.tail_equiv.congr_left (Eventually.of_forall fun x ↦ by
    simp only [lawX_def, Measure.real_def, Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
    rfl)

private lemma integrable_pow_of_hasRegularTail_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) {k : ℕ} (hk : 1 ≤ k) (hα : (k : ℝ) < α) :
    Integrable (fun ω ↦ (X 0 ω) ^ k) μ := by
  let ν := lawX μ X
  have hprob : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  change Integrable ((fun x : ℝ ↦ x ^ k) ∘ X 0) μ
  rw [← integrable_map_measure (continuous_pow k).aestronglyMeasurable
    (hX.measurable 0).aemeasurable, ← lawX_def]
  change Integrable (fun x : ℝ ↦ x ^ k) ν
  let δ := (α - k) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨T₁, hT₁, _, hpot⟩ := ht.slowlyVarying.exists_potter_bound ht.measurable one_lt_two hδ
  let T₀ := max 1 T₁
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left 1 T₁
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge1
  have hlim1 := (isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' (ht.pos x hx).ne')).mp (ht.lawX_tail_equiv hX)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlim1.eventually (Iio_mem_nhds one_lt_two))
  let M := max T₀ T₂
  have hM_ge1 : 1 ≤ M := hT₀_ge1.trans (le_max_left T₀ T₂)
  let g : ℝ → ℝ := fun t ↦ (k : ℝ) * t ^ (k - 1) * ν.real (Ioi t)
  have hg_meas : Measurable g :=
    ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
      (Antitone.measurable fun a b (hab : a ≤ b) ↦ measureReal_mono (Ioi_subset_Ioi hab)))
  have htail_int : IntegrableOn g (Ioi M) volume := by
    have hexp_lt : ((k - 1 : ℕ) : ℝ) - α + δ < -1 := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk]
      dsimp only [δ]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hexp_lt (zero_lt_one.trans_le hM_ge1)).const_mul
      ((k : ℝ) * (4 * ℓ T₀ * T₀ ^ (-δ)))).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htM
    have ht_T₀ : T₀ ≤ t := (le_max_left T₀ T₂).trans htM.le
    have ht_pos : 0 < t := hT₀_pos.trans_le ht_T₀
    have h1 : ν.real (Ioi t) ≤ 2 * (t ^ (-α) * ℓ t) :=
      ((div_lt_iff₀ (mul_pos (Real.rpow_pos_of_pos ht_pos _) (ht.pos t ht_pos))).mp
        (hT₂ t ((le_max_right T₀ T₂).trans htM.le))).le
    have h2 : ℓ t ≤ 2 * ℓ T₀ * (t / T₀) ^ δ := by
      have hp := hpot T₀ ((le_max_right 1 T₁).trans le_rfl) t ((le_max_right 1 T₁).trans ht_T₀)
      rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div hT₀_pos).mpr ht_T₀)
        (by linarith))] at hp
      linarith [(div_le_iff₀ (ht.pos T₀ hT₀_pos)).mp hp]
    dsimp only [g]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht_pos.le _))
      measureReal_nonneg)]
    calc (k : ℝ) * t ^ (k - 1) * ν.real (Ioi t)
        ≤ (k : ℝ) * t ^ (k - 1) * (2 * (t ^ (-α) * (2 * ℓ T₀ * (t / T₀) ^ δ))) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht_pos.le _)) zero_le_two))
            (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht_pos.le _))
      _ = ((k : ℝ) * (4 * ℓ T₀ * T₀ ^ (-δ))) * t ^ (((k - 1 : ℕ) : ℝ) - α + δ) := by
          rw [Real.div_rpow ht_pos.le hT₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hT₀_pos.le]
          have hpow : t ^ (k - 1) * (t ^ (-α) * t ^ δ) = t ^ (((k - 1 : ℕ) : ℝ) - α + δ) := by
            rw [← Real.rpow_natCast t (k - 1), ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            congr 1; ring
          rw [← hpow]; ring
  have h0M_int : IntegrableOn g (Ioc 0 M) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := (k : ℝ) * M ^ (k - 1))).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [g]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht.1.le _))
      measureReal_nonneg)]
    have hν1 : ν.real (Ioi t) ≤ 1 := (measureReal_mono (subset_univ _)).trans probReal_univ.le
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (Nat.cast_nonneg k)) hν1
      measureReal_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (ht.1.le.trans ht.2) _))
  have hIoi_int : IntegrableOn g (Ioi 0) volume :=
    (Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hM_ge1)).symm ▸ h0M_int.union htail_int
  refine ⟨(continuous_pow k).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hsup : (fun x : ℝ ↦ ⨆ n : ℕ, (Iic (n : ℝ)).indicator (fun y : ℝ ↦ ‖y ^ k‖ₑ) x) =
      fun x : ℝ ↦ ‖x ^ k‖ₑ := by
    ext x; obtain ⟨n, hn⟩ := exists_nat_ge x
    exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ x)
      (le_iSup_of_le n (by rw [Set.indicator_of_mem (mem_Iic.mpr hn)]))
  rw [← hsup, lintegral_iSup
    (fun n : ℕ ↦ (continuous_pow k).measurable.eNorm.indicator
      (measurableSet_Iic : MeasurableSet (Iic (n : ℝ))))
    (fun a b hab x ↦ by
      by_cases hx : x ≤ (a : ℝ)
      · rw [Set.indicator_of_mem (mem_Iic.mpr hx),
          Set.indicator_of_mem (mem_Iic.mpr (hx.trans (Nat.cast_le.mpr hab)))]
      · rw [Set.indicator_of_notMem (by simpa using hx)]; exact zero_le)]
  let B : ℝ := ∫ t in Ioi (0 : ℝ), g t
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup_le fun n ↦ ?_) ENNReal.ofReal_lt_top
  rw [lintegral_indicator measurableSet_Iic]
  have hae0 : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Iio 0 by ext a; simp]; exact hX.lawX_Iio_zero
  have hae_nn : ∀ᵐ x ∂ν.restrict (Iic (n : ℝ)), 0 ≤ x ^ k :=
    (ae_restrict_of_ae hae0).mono fun x hx ↦ pow_nonneg hx k
  rw [lintegral_congr_ae (hae_nn.mono fun _ hx ↦ Real.eNorm_eq_ofReal hx),
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (continuous_pow k).aestronglyMeasurable (n ^ k : ℝ) <| by
        filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae0]
          with x hxn hx0
        rw [Real.norm_of_nonneg (pow_nonneg hx0 k)]; exact pow_le_pow_left₀ hx0 hxn k) hae_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [setIntegral_Iic_pow_eq hX.lawX_Iio_zero (Nat.cast_nonneg n) hk,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have hle1 : ∫ t in Ioc (0 : ℝ) n, g t ≤ B :=
    setIntegral_mono_set hIoi_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht.le _)) measureReal_nonneg)
      (Eventually.of_forall fun _ ht ↦ ht.1)
  have hnn_rem : 0 ≤ (n : ℝ) ^ k * ν.real (Ioi (n : ℝ)) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) measureReal_nonneg
  dsimp only [g] at hle1; linarith

/-- If `HasRegularTail μ X α ℓ` holds with `1 < α`, then `X 0` is integrable and `0 < meanX μ X`. -/
theorem integrable_of_hasRegularTail_gt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) (hα : 1 < α) :
    Integrable (X 0) μ ∧ 0 < meanX μ X := by
  have hint : Integrable (X 0) μ := by
    simpa using integrable_pow_of_hasRegularTail_gt hX ht (le_rfl : 1 ≤ 1) (by simpa using hα)
  exact ⟨hint, hX.meanX_pos hint⟩

/-- If `HasRegularTail μ X α ℓ` holds with `2 < α`, then `(X 0)^2` is integrable and
`0 < secondMomentX μ X`. -/
theorem integrable_sq_of_hasRegularTail_gt_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X) {α : ℝ} {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X α ℓ) (hα : 2 < α) :
    Integrable (fun ω ↦ (X 0 ω) ^ 2) μ ∧ 0 < secondMomentX μ X := by
  have hint := integrable_pow_of_hasRegularTail_gt hX ht (by omega : 1 ≤ 2) (by exact_mod_cast hα)
  exact ⟨hint, hX.secondMomentX_pos hint⟩

/-- If `HasRegularTail μ X α ℓ` holds with `α < 1`, then `ennrealMean μ X = ⊤`. -/
theorem ennrealMean_eq_top_of_hasRegularTail_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : IsIIDPosSeq μ X)
    {α : ℝ} {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X α ℓ) (hα : α < 1) :
    ennrealMean μ X = ⊤ := by
  refine hX.ennrealMean_eq_top_of_not_integrable fun hint ↦ ?_
  have hmarkov : ∀ x > (0 : ℝ), x * μ.real {ω | x < X 0 ω} ≤ meanX μ X := fun x _ ↦ by
    calc x * μ.real {ω | x < X 0 ω} = ∫ _ in {ω | x < X 0 ω}, x ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | x < X 0 ω}, X 0 ω ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint.integrableOn
            (measurableSet_lt measurable_const (hX.measurable 0)) (fun _ hω ↦ hω.le)
      _ ≤ meanX μ X := by rw [meanX_def]; exact setIntegral_le_integral hint (hX.nonneg_ae_all 0)
  let δ := (1 - α) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨T₁, hT₁, _, hpot⟩ := ht.slowlyVarying.exists_potter_bound ht.measurable one_lt_two hδ
  have hlim1 := (isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' (ht.pos x hx).ne')).mp ht.tail_equiv
  have hgt_half := hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have htend : Tendsto (fun x : ℝ ↦ (ℓ T₁ / 4) * T₁ ^ δ * x ^ (1 - α - δ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop
      (mul_pos (div_pos (ht.pos T₁ hT₁) (by norm_num)) (Real.rpow_pos_of_pos hT₁ δ))
      (tendsto_rpow_atTop (by dsimp only [δ]; linarith))
  obtain ⟨x, ⟨hxT, hx_half⟩, hx_gt⟩ := (((eventually_ge_atTop T₁).and hgt_half).and
    (htend.eventually (eventually_gt_atTop (meanX μ X)))).exists
  have hx0 : 0 < x := hT₁.trans_le hxT
  have hp_low := hpot x hxT T₁ le_rfl
  have hinv_max : max ((T₁ / x) ^ δ) ((T₁ / x) ^ (-δ)) = (x / T₁) ^ δ := by
    have h1 : (T₁ / x) ^ (-δ) = (x / T₁) ^ δ := by
      rw [← inv_div x T₁, Real.inv_rpow (div_nonneg hx0.le hT₁.le),
        Real.rpow_neg (div_nonneg hx0.le hT₁.le), inv_inv]
    rw [h1]
    exact max_eq_right ((Real.rpow_le_one (div_nonneg hT₁.le hx0.le)
      ((div_le_one hx0).mpr hxT) hδ.le).trans (Real.one_le_rpow ((one_le_div hT₁).mpr hxT) hδ.le))
  rw [hinv_max] at hp_low
  have hℓ_low : (ℓ T₁ / 2) * (T₁ / x) ^ δ ≤ ℓ x := by
    have h1 := (div_le_iff₀ (ht.pos x hx0)).mp hp_low
    have hmul1 : (T₁ / x) * (x / T₁) = 1 := by field_simp [hx0.ne', hT₁.ne']
    have h2 : (T₁ / x) ^ δ * (x / T₁) ^ δ = 1 := by
      rw [← Real.mul_rpow (div_nonneg hT₁.le hx0.le) (div_nonneg hx0.le hT₁.le), hmul1,
        Real.one_rpow]
    have h3 := mul_le_mul_of_nonneg_left h1
      (div_nonneg (Real.rpow_nonneg (div_nonneg hT₁.le hx0.le) δ) zero_le_two)
    linarith [show ((T₁ / x) ^ δ / 2) * (2 * (x / T₁) ^ δ * ℓ x) = ℓ x by
      calc ((T₁ / x) ^ δ / 2) * (2 * (x / T₁) ^ δ * ℓ x)
          = ((T₁ / x) ^ δ * (x / T₁) ^ δ) * ℓ x := by ring
        _ = ℓ x := by rw [h2, one_mul]]
  have htail_low : (1 / 2) * (x ^ (-α) * ℓ x) < μ.real {ω | x < X 0 ω} :=
    (lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hx0 _) (ht.pos x hx0))).mp hx_half
  have hlow : (ℓ T₁ / 4) * T₁ ^ δ * x ^ (1 - α - δ) ≤ x * μ.real {ω | x < X 0 ω} := by
    calc (ℓ T₁ / 4) * T₁ ^ δ * x ^ (1 - α - δ)
        = x * ((1 / 2) * (x ^ (-α) * ((ℓ T₁ / 2) * (T₁ / x) ^ δ))) := by
          have hdiv_rpow : (T₁ / x) ^ δ = T₁ ^ δ * x ^ (-δ) := by
            rw [Real.div_rpow hT₁.le hx0.le, div_eq_mul_inv, ← Real.rpow_neg hx0.le]
          have hpow : x * (x ^ (-α) * x ^ (-δ)) = x ^ (1 - α - δ) := by
            nth_rw 1 [← Real.rpow_one x]
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
          rw [hdiv_rpow, ← hpow]; ring
      _ ≤ x * ((1 / 2) * (x ^ (-α) * ℓ x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hℓ_low (Real.rpow_nonneg hx0.le _)) (by norm_num)) hx0.le
      _ ≤ x * μ.real {ω | x < X 0 ω} := mul_le_mul_of_nonneg_left htail_low.le hx0.le
  linarith [hmarkov x hx0]

/-! #### Log-integral function $\ell^*(x)$ -/

/-- Log-integral function $\ell^*(x) = \int_1^x \frac{\ell(t)}{t}\,\mathrm{d}t$. -/
noncomputable def logIntegralStar (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..x, ℓ t / t

lemma logIntegralStar_def (ℓ : ℝ → ℝ) :
    logIntegralStar ℓ = fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, ℓ t / t := by rfl

@[simp, grind =]
lemma logIntegralStar_apply (ℓ : ℝ → ℝ) (x : ℝ) :
    logIntegralStar ℓ x = ∫ t in (1 : ℝ)..x, ℓ t / t := by rfl

lemma logIntegralStar_one (ℓ : ℝ → ℝ) : logIntegralStar ℓ 1 = 0 := by
  rw [logIntegralStar_apply, intervalIntegral.integral_same]

private lemma locallyIntegrableOn_div_id {ℓ : ℝ → ℝ} (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    LocallyIntegrableOn (fun t ↦ ℓ t / t) (Ici 1) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ici 1) :=
    continuousOn_id.inv₀ fun t (ht : 1 ≤ t) ↦ (zero_lt_one.trans_le ht).ne'
  simpa [div_eq_mul_inv, mul_comm] using hloc.continuousOn_mul hcont isClosed_Ici.isLocallyClosed

private lemma intervalIntegrable_ell_div {ℓ : ℝ → ℝ} (hloc : LocallyIntegrableOn ℓ (Ici 1) volume)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t ↦ ℓ t / t) volume a b := by
  have hint := (locallyIntegrableOn_div_id hloc).integrableOn_compact_subset
    (fun t (ht : t ∈ uIcc a b) ↦ (le_min ha hb).trans ht.1) isCompact_uIcc
  exact intervalIntegrable_iff.mpr (hint.mono_set uIoc_subset_uIcc)

/-- On `[1, ∞)`, `logIntegralStar ℓ` is monotone non-decreasing. -/
theorem monotoneOn_logIntegralStar {ℓ : ℝ → ℝ} (hpos : ∀ x > 0, 0 < ℓ x)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    MonotoneOn (logIntegralStar ℓ) (Ici 1) := by
  intro x hx y hy hxy
  rw [logIntegralStar_apply, logIntegralStar_apply]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ell_div hloc le_rfl hx) (intervalIntegrable_ell_div hloc hx hy)
  have hnn : 0 ≤ ∫ t in x..y, ℓ t / t :=
    intervalIntegral.integral_nonneg hxy fun t ht ↦
      div_nonneg (hpos t (zero_lt_one.trans_le (hx.trans ht.1))).le
        (zero_lt_one.trans_le (hx.trans ht.1)).le
  linarith

/-- For `x > 1`, `0 < logIntegralStar ℓ x`. -/
theorem logIntegralStar_pos {ℓ : ℝ → ℝ} (hpos : ∀ x > 0, 0 < ℓ x)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) {x : ℝ} (hx : 1 < x) :
    0 < logIntegralStar ℓ x := by
  rw [logIntegralStar_apply, intervalIntegral.integral_of_le hx.le,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioc (1 : ℝ) x ⊆ Function.support (fun t ↦ ℓ t / t) := fun t ht ↦
      (div_pos (hpos t (zero_lt_one.trans ht.1)) (zero_lt_one.trans ht.1)).ne'
    rw [inter_eq_right.mpr hsub, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (hpos t (zero_lt_one.trans ht.1)).le (zero_lt_one.trans ht.1).le
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
      (intervalIntegrable_ell_div hloc le_rfl hx.le)

/-- De Haan $\Pi$-variation of $\ell^*$: for every $c > 0$,
$\frac{\ell^*(c x) - \ell^*(x)}{\ell(x)} \to \log c$ as $x \to +\infty$. -/
theorem tendsto_logIntegralStar_sub_div {ℓ : ℝ → ℝ} (hmeas : Measurable ℓ)
    (hpos : ∀ x > 0, 0 < ℓ x) (hℓ : IsSlowlyVarying ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ (logIntegralStar ℓ (c * x) - logIntegralStar ℓ x) / ℓ x)
      atTop (𝓝 (Real.log c)) := by
  have ha : 0 < min (1 : ℝ) c := lt_min zero_lt_one hc
  have hunif := hℓ.tendstoUniformlyOn_div_mul_right hmeas (b := max 1 c) ha
  have heq : (fun x ↦ (logIntegralStar ℓ (c * x) - logIntegralStar ℓ x) / ℓ x) =ᶠ[atTop]
      fun x ↦ ∫ u in (1 : ℝ)..c, (ℓ (x * u) / ℓ x) / u := by
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1 / c))] with x hx
    have hx1 : 1 ≤ x := (le_max_left 1 (1 / c)).trans hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hcx1 : 1 ≤ c * x := by
      linarith [(div_le_iff₀ hc).mp ((le_max_right 1 (1 / c)).trans hx), mul_comm x c]
    have hsub : logIntegralStar ℓ (c * x) - logIntegralStar ℓ x = ∫ t in x..(c * x), ℓ t / t := by
      rw [logIntegralStar_apply, logIntegralStar_apply]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ell_div hloc le_rfl hx1) (intervalIntegrable_ell_div hloc hx1 hcx1)]
    have hcomp := intervalIntegral.integral_comp_mul_left (f := fun t ↦ ℓ t / t)
      (a := (1 : ℝ)) (b := c) hx0.ne'
    rw [mul_one, mul_comm x c, smul_eq_mul] at hcomp
    have h2 : ∫ t in x..(c * x), ℓ t / t = ∫ u in (1 : ℝ)..c, ℓ (x * u) / u := by
      have hmul := congrArg (x * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul,
        ← intervalIntegral.integral_const_mul] at hmul
      refine hmul.symm.trans (intervalIntegral.integral_congr fun u hu ↦ ?_)
      have hu_pos : 0 < u := ha.trans_le hu.1
      field_simp [hx0.ne', hu_pos.ne']
    rw [hsub, h2, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  have hlog : Real.log c = ∫ u in (1 : ℝ)..c, u⁻¹ := by
    rw [integral_inv_of_pos zero_lt_one hc, div_one]
  rw [tendsto_congr' heq, hlog]
  have huIoc : Tendsto (fun x ↦ ∫ u in uIoc (1 : ℝ) c, (ℓ (x * u) / ℓ x) / u)
      atTop (𝓝 (∫ u in uIoc (1 : ℝ) c, u⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 / min 1 c) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      exact (((hmeas.comp (measurable_const.mul measurable_id)).div_const (ℓ x)).div
        measurable_id).aestronglyMeasurable
    · rw [Metric.tendstoUniformlyOn_iff] at hunif
      filter_upwards [hunif 1 zero_lt_one, eventually_gt_atTop (0 : ℝ)] with x h1x hx0
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hu_Icc : u ∈ Icc (min 1 c) (max 1 c) := uIoc_subset_uIcc hu
      have hu_pos : 0 < u := ha.trans_le hu_Icc.1
      have hlt2 : ℓ (x * u) / ℓ x < 2 := by
        have hd := h1x u hu_Icc
        rw [Real.dist_eq] at hd
        linarith [abs_lt.mp hd]
      rw [Real.norm_of_nonneg (div_nonneg (div_nonneg (hpos _ (mul_pos hx0 hu_pos)).le
        (hpos x hx0).le) hu_pos.le)]
      exact div_le_div₀ zero_le_two hlt2.le ha hu_Icc.1
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hu_Icc : u ∈ Icc (min 1 c) (max 1 c) := uIoc_subset_uIcc hu
      simpa [one_div] using (hunif.tendsto_at hu_Icc).div_const u
  rcases le_or_gt 1 c with h1c | hc1
  · simp_rw [intervalIntegral.integral_of_le h1c]
    simpa only [uIoc_of_le h1c] using huIoc
  · simp_rw [intervalIntegral.integral_of_ge hc1.le]
    simpa only [uIoc_of_ge hc1.le] using huIoc.neg

/-- Karamata's log-integral properties for $\ell^*$: $\ell^*$ is slowly varying at $+\infty$ and
$\ell(x) / \ell^*(x) \to 0$ as $x \to +\infty$. -/
theorem isSlowlyVarying_logIntegralStar_and_tendsto_div_zero {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hpos : ∀ x > 0, 0 < ℓ x) (hℓ : IsSlowlyVarying ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    IsSlowlyVarying (logIntegralStar ℓ) ∧
      Tendsto (fun x ↦ ℓ x / logIntegralStar ℓ x) atTop (𝓝 0) := by
  rw [logIntegralStar_def]
  exact isSlowlyVarying_integral_one_div_and_tendsto_div_zero hmeas hℓ
    (fun t ht ↦ (hpos t (zero_lt_one.trans ht)).le) (x₀ := 2) (by norm_num)
    (by simpa only [logIntegralStar_apply] using logIntegralStar_pos hpos hloc one_lt_two)
    (locallyIntegrableOn_div_id hloc)

/-- $\ell^*$ is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_logIntegralStar {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hpos : ∀ x > 0, 0 < ℓ x) (hℓ : IsSlowlyVarying ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    IsSlowlyVarying (logIntegralStar ℓ) :=
  (isSlowlyVarying_logIntegralStar_and_tendsto_div_zero hmeas hpos hℓ hloc).1

/-- The ratio $\ell(x) / \ell^*(x)$ tends to $0$ as $x \to +\infty$. -/
theorem tendsto_div_logIntegralStar_zero {ℓ : ℝ → ℝ}
    (hmeas : Measurable ℓ) (hpos : ∀ x > 0, 0 < ℓ x) (hℓ : IsSlowlyVarying ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    Tendsto (fun x ↦ ℓ x / logIntegralStar ℓ x) atTop (𝓝 0) :=
  (isSlowlyVarying_logIntegralStar_and_tendsto_div_zero hmeas hpos hℓ hloc).2

end Papers.arxiv_2106_10939
