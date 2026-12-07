module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02796.PBAReduction
public import Papers.arxiv_2106_02796.VariableRate

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Dithered Quantization Equivalence, Direct NTC Rate, and Optimizer Existence

Formalizes the Zamir–Feder subtractive dithered quantization identities in Sections 2 and 4
(Figure 1 / `fig:blockdiag`, `opti.tex:35-44, 59-75`, `variable.tex:25-38, 58-78`) of Bhadane,
Wagner, and Acharya (`arXiv:2106.02796v2`), the direct multivariate Gaussian NTC rate for
equation (34) (`eq:RD_LAG_MMSE_FACTOR`) and Theorem 6 (`thm:variable_rate`), the Cramér–Rao lower
bound for `variableRateSL`, and existence of optimal eigenvector-aligned encoders.
-/

@[expose] public section

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal Real Topology InnerProductSpace Matrix

namespace Papers.arxiv_2106_02796

section ZamirFederDitherEquivalence

/-- Nearest-integer scalar quantizer $Q(u) = \lfloor u + 1/2 \rfloor$. -/
noncomputable def nearestIntQuantizer (u : ℝ) : ℤ := Int.floor (u + 1 / 2)

/-- Definitional unfolding of `nearestIntQuantizer`. -/
theorem nearestIntQuantizer_def (u : ℝ) : nearestIntQuantizer u = Int.floor (u + 1 / 2) := rfl

/-- Characterization of `nearestIntQuantizer u = k` by $[k - 1/2, k + 1/2)$. -/
theorem nearestIntQuantizer_eq_iff {u : ℝ} {k : ℤ} :
    nearestIntQuantizer u = k ↔ (k : ℝ) - 1 / 2 ≤ u ∧ u < (k : ℝ) + 1 / 2 := by
  rw [nearestIntQuantizer_def, Int.floor_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Half-open interval bound $-1/2 < Q(u) - u \le 1/2$. -/
theorem nearestIntQuantizer_sub_mem_Ioc (u : ℝ) :
    (nearestIntQuantizer u : ℝ) - u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
  rw [nearestIntQuantizer_def, Set.mem_Ioc]
  exact ⟨by linarith [Int.lt_floor_add_one (u + 1 / 2)], by linarith [Int.floor_le (u + 1 / 2)]⟩

/-- Worst-case quantization error bound $|Q(u) - u| \le 1/2$. -/
theorem abs_nearestIntQuantizer_sub_le (u : ℝ) : |(nearestIntQuantizer u : ℝ) - u| ≤ 1 / 2 := by
  have h := nearestIntQuantizer_sub_mem_Ioc u
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

private lemma measurable_nearestIntQuantizer : Measurable nearestIntQuantizer :=
  measurable_to_countable' fun k ↦ by
    have hpre : nearestIntQuantizer ⁻¹' {k} = Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
      ext u; simp [nearestIntQuantizer_eq_iff]
    exact hpre ▸ measurableSet_Ico

/-- Nearest-integer quantization error $e(u) = Q(u) - u$. -/
noncomputable def ditheredQuantError (u : ℝ) : ℝ := (nearestIntQuantizer u : ℝ) - u

/-- Definitional unfolding of `ditheredQuantError`. -/
theorem ditheredQuantError_def (u : ℝ) : ditheredQuantError u = (nearestIntQuantizer u : ℝ) - u :=
  rfl

private lemma measurable_ditheredQuantError : Measurable ditheredQuantError :=
  (measurable_from_top.comp measurable_nearestIntQuantizer).sub measurable_id

/-- The quantization error `ditheredQuantError` is periodic with period `1`. -/
theorem ditheredQuantError_periodic : Function.Periodic ditheredQuantError 1 := fun u ↦ by
  rw [ditheredQuantError_def, ditheredQuantError_def, nearestIntQuantizer_def,
    nearestIntQuantizer_def, show u + 1 + 1 / 2 = (u + 1 / 2) + 1 by ring, Int.floor_add_one]
  push_cast; ring

private lemma ditheredQuantError_eq_neg_of_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)) :
    ditheredQuantError u = -u := by
  have hq : nearestIntQuantizer u = 0 :=
    nearestIntQuantizer_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp [ditheredQuantError_def, hq]

/-- **Zamir–Feder quantization error law**: for $x \in \mathbb{R}$ and
$\epsilon \sim \mathrm{Unif}[-1/2, 1/2]$, $Q(x + \epsilon) - (x + \epsilon) \sim \mathrm{Unif}[-1/2,
1/2]$. -/
theorem map_ditheredQuantError_uniformDither (x : ℝ) :
    uniformDither.map (fun ε ↦ ditheredQuantError (x + ε)) = uniformDither := by
  have hm : Measurable (fun ε : ℝ ↦ ditheredQuantError (x + ε)) :=
    measurable_ditheredQuantError.comp (measurable_const_add x)
  ext s hs
  let g : ℝ → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hper : Function.Periodic (fun u ↦ g (ditheredQuantError u)) 1 :=
    fun u ↦ by simp [ditheredQuantError_periodic u]
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
      g (ditheredQuantError u) = g (-u) := by
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 1 / 2 := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    rw [ditheredQuantError_eq_neg_of_mem_Ico ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hu⟩]
  have hint_eq : ∫ y, g y ∂(uniformDither.map fun ε ↦ ditheredQuantError (x + ε)) =
      ∫ y, g y ∂uniformDither := by
    rw [integral_map hm.aemeasurable (measurable_const.indicator hs).aestronglyMeasurable,
      uniformDither_eq_restrict, ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤
        1 / 2), intervalIntegral.integral_comp_add_left (fun u ↦ g (ditheredQuantError u)) x,
      show x + 1 / 2 = (x + -1 / 2) + 1 by ring, hper.intervalIntegral_add_eq (x + -1 / 2) (-1 / 2),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_comp_neg, show -(1 / 2 : ℝ) = -1 / 2 by norm_num,
      show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hreal_lhs : ∫ y, g y ∂(uniformDither.map fun ε ↦ ditheredQuantError (x + ε)) =
      ((uniformDither.map fun ε ↦ ditheredQuantError (x + ε)) s).toReal := by
    simp [g, integral_indicator hs, Measure.real]
  have hreal_rhs : ∫ y, g y ∂uniformDither = (uniformDither s).toReal := by
    simp [g, integral_indicator hs, Measure.real]
  rw [hreal_lhs, hreal_rhs] at hint_eq
  have hfin : (uniformDither.map fun ε ↦ ditheredQuantError (x + ε)) s ≠ ∞ := by
    rw [Measure.map_apply hm hs]; exact measure_ne_top uniformDither _
  exact (ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top uniformDither s)).mp hint_eq

/-- **Zamir–Feder subtractive dither identity**:
$Q(x + \epsilon) - \epsilon$ and $x + \epsilon$ have the same law under `uniformDither`. -/
theorem map_nearestIntQuantizer_sub_uniformDither (x : ℝ) :
    uniformDither.map (fun ε ↦ (nearestIntQuantizer (x + ε) : ℝ) - ε) =
      uniformDither.map (fun ε ↦ x + ε) := by
  have hcomp : (fun ε : ℝ ↦ (nearestIntQuantizer (x + ε) : ℝ) - ε) =
      (fun u : ℝ ↦ x + u) ∘ (fun ε : ℝ ↦ ditheredQuantError (x + ε)) := by
    ext ε; simp [ditheredQuantError_def]; ring
  have hm : Measurable (fun ε : ℝ ↦ ditheredQuantError (x + ε)) :=
    measurable_ditheredQuantError.comp (measurable_const_add x)
  rw [hcomp, ← Measure.map_map (measurable_const_add x) hm, map_ditheredQuantError_uniformDither]

/-- Coordinatewise subtractive dither equivalence on $\mathrm{Unif}[-1/2, 1/2]^d$. -/
theorem map_nearestIntQuantizer_sub_pi_uniformDither {d : ℕ} (y : Fin d → ℝ) :
    (Measure.pi fun _ : Fin d ↦ uniformDither).map
        (fun ε j ↦ (nearestIntQuantizer (y j + ε j) : ℝ) - ε j) =
      (Measure.pi fun _ : Fin d ↦ uniformDither).map (fun ε j ↦ y j + ε j) := by
  have hm1 : ∀ j : Fin d, AEMeasurable (fun u : ℝ ↦ (nearestIntQuantizer (y j + u) : ℝ) - u)
      uniformDither := fun j ↦
    (((measurable_from_top.comp measurable_nearestIntQuantizer).comp
      (measurable_const_add (y j))).sub measurable_id).aemeasurable
  rw [Measure.pi_map_pi hm1, Measure.pi_map_pi fun j ↦ (measurable_const_add (y j)).aemeasurable]
  congr 1; funext j; exact map_nearestIntQuantizer_sub_uniformDither (y j)

private lemma measurable_quantVec {d : ℕ} (y : Fin d → ℝ) :
    Measurable (fun ε : Fin d → ℝ ↦ fun j ↦ (nearestIntQuantizer (y j + ε j) : ℝ) - ε j) :=
  measurable_pi_iff.mpr fun j ↦
    ((measurable_from_top.comp (measurable_nearestIntQuantizer.comp
      (measurable_const.add (measurable_pi_apply j)))).sub (measurable_pi_apply j))

private lemma measurable_addVec {d : ℕ} (y : Fin d → ℝ) :
    Measurable (fun ε : Fin d → ℝ ↦ fun j ↦ y j + ε j) :=
  measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)

/-- **Joint source–quantizer distribution equivalence**:
for any source measure $\mu_x$ on $\mathbb{R}^d$ and encoder matrix $W$,
$(x, Q(W^\top x + \epsilon) - \epsilon)$ and $(x, W^\top x + \epsilon)$ have the same joint
distribution under $\mu_x \otimes \mathrm{Unif}[-1/2, 1/2]^d$. -/
theorem dithered_quantized_joint_eq {d : ℕ} (μX : Measure (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) :
    (μX.prod (Measure.pi fun _ : Fin d ↦ uniformDither)).map
        (fun p ↦ (p.1, fun j ↦ (nearestIntQuantizer ((Wᵀ *ᵥ p.1) j + p.2 j) : ℝ) - p.2 j)) =
      (μX.prod (Measure.pi fun _ : Fin d ↦ uniformDither)).map
        (fun p ↦ (p.1, fun j ↦ (Wᵀ *ᵥ p.1) j + p.2 j)) := by
  have hlin : ∀ j : Fin d, Measurable (fun x : Fin d → ℝ ↦ (Wᵀ *ᵥ x) j) := fun j ↦ by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hmF : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (p.1, fun j ↦ (nearestIntQuantizer ((Wᵀ *ᵥ p.1) j + p.2 j) : ℝ) - p.2 j)) :=
    measurable_fst.prodMk <| measurable_pi_iff.mpr fun j ↦
      ((measurable_from_top.comp (measurable_nearestIntQuantizer.comp
        (((hlin j).comp measurable_fst).add ((measurable_pi_apply j).comp measurable_snd)))).sub
        ((measurable_pi_apply j).comp measurable_snd))
  have hmG : Measurable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (p.1, fun j ↦ (Wᵀ *ᵥ p.1) j + p.2 j)) :=
    measurable_fst.prodMk <| measurable_pi_iff.mpr fun j ↦
      ((hlin j).comp measurable_fst).add ((measurable_pi_apply j).comp measurable_snd)
  ext S hS
  rw [Measure.map_apply hmF hS, Measure.map_apply hmG hS,
    Measure.prod_apply (hmF hS), Measure.prod_apply (hmG hS)]
  refine lintegral_congr fun x ↦ ?_
  have hSx : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
  change (Measure.pi fun _ : Fin d ↦ uniformDither)
      ((fun ε j ↦ (nearestIntQuantizer ((Wᵀ *ᵥ x) j + ε j) : ℝ) - ε j) ⁻¹' (Prod.mk x ⁻¹' S)) =
    (Measure.pi fun _ : Fin d ↦ uniformDither)
      ((fun ε j ↦ (Wᵀ *ᵥ x) j + ε j) ⁻¹' (Prod.mk x ⁻¹' S))
  rw [← Measure.map_apply (measurable_quantVec (Wᵀ *ᵥ x)) hSx,
    ← Measure.map_apply (measurable_addVec (Wᵀ *ᵥ x)) hSx,
    map_nearestIntQuantizer_sub_pi_uniformDither (Wᵀ *ᵥ x)]

private lemma integral_sq_uniformDither : ∫ u, u ^ 2 ∂uniformDither = 1 / 12 := by
  have hvar := variance_id_uniformDither
  rw [variance_eq_integral memLp_id_two_uniformDither.aemeasurable] at hvar
  simpa [integral_id_uniformDither] using hvar

private lemma integral_eval_pi_uniformDither {d : ℕ} (j : Fin d) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ε : Fin d → ℝ, f (ε j) ∂(Measure.pi fun _ : Fin d ↦ uniformDither) =
      ∫ u, f u ∂uniformDither := by
  have hmap := (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ uniformDither) j).map_eq
  rw [← integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable, hmap]

/-- **Exact dithered-quantizer autoencoder MSE identity**: empirical expected squared
reconstruction error under subtractive dithered quantization equals
`linearAutoencoderMSE (empCovariance x) (1 / 12) W T`. -/
theorem dithered_autoencoder_mse_eq_linearAutoencoderMSE {n d : ℕ} (hn : 0 < n)
    (x : Fin n → Fin d → ℝ) (W T : Matrix (Fin d) (Fin d) ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ε, ∑ r : Fin d, (x i r -
        (T *ᵥ fun j ↦ (nearestIntQuantizer ((Wᵀ *ᵥ x i) j + ε j) : ℝ) - ε j) r) ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ uniformDither) =
      linearAutoencoderMSE (empCovariance x) (1 / 12 : ℝ) W T := by
  set ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ uniformDither
  have hterm_eq : ∀ i : Fin n,
      ∫ ε, ∑ r : Fin d, (x i r - (T *ᵥ fun j ↦ (nearestIntQuantizer
          ((Wᵀ *ᵥ x i) j + ε j) : ℝ) - ε j) r) ^ 2 ∂ν =
        ∫ ε, ∑ r : Fin d, (x i r - (T *ᵥ (Wᵀ *ᵥ x i + ε)) r) ^ 2 ∂ν := fun i ↦ by
    let Φ : (Fin d → ℝ) → ℝ := fun z ↦ ∑ r : Fin d, (x i r - (T *ᵥ z) r) ^ 2
    have hΦ_cont : Continuous Φ := continuous_finsetSum Finset.univ fun r _ ↦
      (continuous_const.sub <| by
        simp only [mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (continuous_apply j)).pow 2
    rw [← integral_map (measurable_quantVec (Wᵀ *ᵥ x i)).aemeasurable hΦ_cont.aestronglyMeasurable,
      map_nearestIntQuantizer_sub_pi_uniformDither (Wᵀ *ᵥ x i),
      integral_map (measurable_addVec (Wᵀ *ᵥ x i)).aemeasurable hΦ_cont.aestronglyMeasurable]; rfl
  simp_rw [hterm_eq]
  have hmemLp : ∀ j : Fin d, MemLp (fun ε : Fin d → ℝ ↦ ε j) 2 ν := fun j ↦
    memLp_id_two_uniformDither.comp_measurePreserving (MeasureTheory.measurePreserving_eval _ j)
  have hε_mean : ∀ j : Fin d, ∫ ε : Fin d → ℝ, ε j ∂ν = 0 := fun j ↦
    (integral_eval_pi_uniformDither j measurable_id).trans integral_id_uniformDither
  have hε_cov : ∀ j k : Fin d,
      ∫ ε : Fin d → ℝ, ε j * ε k ∂ν = if j = k then (1 / 12 : ℝ) else 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ← sq]
      exact (integral_eval_pi_uniformDither j (continuous_pow 2).measurable).trans
        integral_sq_uniformDither
    · simp only [hjk, ↓reduceIte]
      let f : Fin d → ℝ → ℝ := fun r u ↦ if r = j ∨ r = k then u else 1
      have hprod : ∀ ε : Fin d → ℝ, (∏ r : Fin d, f r (ε r)) = ε j * ε k := fun ε ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _
            (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)]
        have h1 : ∏ r ∈ (Finset.univ.erase j).erase k, f r (ε r) = 1 := Finset.prod_eq_one
          fun r hr ↦ by
            simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1]
        simp [f, h1]
      simp_rw [← hprod]; rw [integral_fintype_prod_eq_prod f]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [f] using integral_id_uniformDither)
  exact stochastic_mse_eq_linearAutoencoderMSE ν hn x W T (fun j ↦ (hmemLp j).integrable one_le_two)
    (fun j k ↦ (hmemLp j).integrable_mul (hmemLp k)) hε_mean hε_cov

/-- Conditional discrete probability mass $p_{s, u}(k) = \mathbb{P}(Q(\sqrt{s}\,Z + u) = k)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def ditherQuantProb (s u : ℝ) (k : ℤ) : ℝ :=
  (gaussianReal 0 s.toNNReal).real {z : ℝ | nearestIntQuantizer (z + u) = k}

/-- Definitional unfolding of `ditherQuantProb`. -/
theorem ditherQuantProb_def (s u : ℝ) (k : ℤ) :
    ditherQuantProb s u k =
      (gaussianReal 0 s.toNNReal).real {z : ℝ | nearestIntQuantizer (z + u) = k} := rfl

/-- For `0 < s`, `ditherQuantProb s u k = gaussianSmoothedPDF uniformDither s ((k : ℝ) - u)`. -/
theorem ditherQuantProb_eq_gaussianSmoothedPDF {s : ℝ} (hs : 0 < s) (u : ℝ) (k : ℤ) :
    ditherQuantProb s u k = gaussianSmoothedPDF uniformDither s ((k : ℝ) - u) := by
  have hs_ne : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  set y : ℝ := (k : ℝ) - u
  have hset : {z : ℝ | nearestIntQuantizer (z + u) = k} =
      (fun z : ℝ ↦ y - z) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    ext z; simp only [Set.mem_ofPred, nearestIntQuantizer_eq_iff, Set.mem_preimage, Set.mem_Ioc, y]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmeas_pre : MeasurableSet ((fun z : ℝ ↦ y - z) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :=
    (measurable_const.sub measurable_id) measurableSet_Ioc
  have hreal : (gaussianReal 0 s.toNNReal).real
      ((fun z : ℝ ↦ y - z) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2)) =
      ∫ z, ((fun z : ℝ ↦ y - z) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator
        (fun _ ↦ (1 : ℝ)) z ∂gaussianReal 0 s.toNNReal := by
    rw [integral_indicator hmeas_pre]; simp [Measure.real]
  rw [ditherQuantProb_def, hset, hreal, integral_gaussianReal_eq_integral_smul hs_ne]
  let F : ℝ → ℝ := (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator
    (fun w ↦ gaussianPDFReal 0 s.toNNReal (y - w))
  have hind : (fun z : ℝ ↦ gaussianPDFReal 0 s.toNNReal z •
      ((fun z : ℝ ↦ y - z) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) z) =
      fun z : ℝ ↦ F (y - z) := by
    ext z; dsimp only [F]
    by_cases hz : y - z ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    · have hz' : z ∈ (fun z : ℝ ↦ y - z) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2) := hz
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz, smul_eq_mul, mul_one, sub_sub_cancel]
    · have hz' : z ∉ (fun z : ℝ ↦ y - z) ⁻¹' Set.Ioc (-1 / 2 : ℝ) (1 / 2) := hz
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, smul_eq_mul, mul_zero]
  rw [hind, MeasureTheory.integral_sub_left_eq_self F volume y,
    integral_indicator measurableSet_Ioc, gaussianSmoothedPDF_def, uniformDither_eq_restrict]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  simp only [gaussianPDFReal_def]; congr 2; ring

private lemma map_sub_uniformDither_eq_restrict (k : ℤ) :
    uniformDither.map (fun u : ℝ ↦ (k : ℝ) - u) =
      volume.restrict (Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) := by
  have hm : Measurable (fun u : ℝ ↦ (k : ℝ) - u) := measurable_const.sub measurable_id
  have hmp := Measure.measurePreserving_sub_left volume (k : ℝ)
  ext s hs
  rw [Measure.map_apply hm hs, uniformDither_eq_restrict,
    Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : (fun u : ℝ ↦ (k : ℝ) - u) ⁻¹' s ∩ Set.Ioc (-1 / 2 : ℝ) (1 / 2) =
      (fun y : ℝ ↦ (k : ℝ) - y) ⁻¹' (s ∩ Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [hpre, hmp.measure_preimage (hs.inter measurableSet_Ico).nullMeasurableSet]

/-- **Zamir–Feder conditional discrete entropy identity**:
for $0 < s$, conditional Shannon entropy of $Q(\sqrt{s}\,Z + u)$ averaged over
$u \sim \mathrm{Unif}[-1/2, 1/2]$ equals $\rho_{sl}(s) = h(\sqrt{s}\,Z + \epsilon)$. -/
theorem conditional_shannonEntropy_dithered_gaussian_eq_variableRateSL {s : ℝ} (hs : 0 < s) :
    ∫ u, (-∑' k : ℤ, ditherQuantProb s u k * Real.log (ditherQuantProb s u k)) ∂uniformDither =
      variableRateSL s := by
  let f : ℝ → ℝ := fun y ↦
    gaussianSmoothedPDF uniformDither s y * Real.log (gaussianSmoothedPDF uniformDither s y)
  have hf_int : Integrable f volume :=
    integrable_gaussianSmoothedNegentropy uniformDither memLp_id_two_uniformDither hs
  let cell : ℤ → Set ℝ := fun k ↦ Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  have hcell_meas : ∀ k : ℤ, MeasurableSet (cell k) := fun _ ↦ measurableSet_Ico
  have hcell_disj : Pairwise (Disjoint on cell) := fun _ _ hkm ↦
    Set.disjoint_left.mpr fun _ hyk hym ↦
      hkm ((nearestIntQuantizer_eq_iff.mpr hyk).symm.trans (nearestIntQuantizer_eq_iff.mpr hym))
  have hcell_union : (⋃ k : ℤ, cell k) = Set.univ := Set.eq_univ_of_forall fun y ↦
    Set.mem_iUnion.mpr ⟨nearestIntQuantizer y, nearestIntQuantizer_eq_iff.mp rfl⟩
  have hm_sub : ∀ k : ℤ, Measurable (fun u : ℝ ↦ (k : ℝ) - u) :=
    fun _ ↦ measurable_const.sub measurable_id
  have hmi : ∀ k : ℤ, Integrable f (uniformDither.map fun u : ℝ ↦ (k : ℝ) - u) := fun k ↦ by
    rw [map_sub_uniformDither_eq_restrict k]; exact hf_int.integrableOn
  have hl_cell : ∀ k : ℤ, ∫⁻ u, ‖f ((k : ℝ) - u)‖ₑ ∂uniformDither = ∫⁻ y in cell k, ‖f y‖ₑ :=
    fun k ↦ by
      rw [← map_sub_uniformDither_eq_restrict k,
        lintegral_map' (hmi k).aestronglyMeasurable.eNorm (hm_sub k).aemeasurable]
  have hsum_norm : (∑' k : ℤ, ∫⁻ u, ‖f ((k : ℝ) - u)‖ₑ ∂uniformDither) ≠ ∞ := by
    simp_rw [hl_cell]
    rw [← lintegral_iUnion hcell_meas hcell_disj, hcell_union, Measure.restrict_univ]
    exact hf_int.2.ne
  have hint_cell : ∀ k : ℤ, ∫ u, f ((k : ℝ) - u) ∂uniformDither = ∫ y in cell k, f y := fun k ↦ by
    rw [← map_sub_uniformDither_eq_restrict k,
      integral_map (hm_sub k).aemeasurable (hmi k).aestronglyMeasurable]
  have htsum_int : ∫ u, (∑' k : ℤ, f ((k : ℝ) - u)) ∂uniformDither = ∫ y, f y := by
    rw [integral_tsum (fun k ↦ by
      exact ((integrable_map_measure (hmi k).aestronglyMeasurable
        (hm_sub k).aemeasurable).mp (hmi k)).aestronglyMeasurable) hsum_norm]
    simp_rw [hint_cell]
    have hhas := hasSum_integral_iUnion hcell_meas hcell_disj
      (by rw [hcell_union]; exact hf_int.integrableOn)
    rw [hcell_union, Measure.restrict_univ] at hhas; exact hhas.tsum_eq
  simp_rw [ditherQuantProb_eq_gaussianSmoothedPDF hs]
  change ∫ u, -(∑' k : ℤ, f ((k : ℝ) - u)) ∂uniformDither = variableRateSL s
  rw [integral_neg, htsum_int, variableRateSL_eq_neg_smoothedNegentropy hs,
    gaussianSmoothedNegentropy_def]

end ZamirFederDitherEquivalence

section DirectNTCRateAndCramerRao

/-- Direct factorized NTC differential-entropy rate $\sum_{i=1}^d h(w_i^\top x + \epsilon_i)$ for
$x \sim \mathcal{N}(0, K)$ and $\epsilon_i \sim \mathrm{Unif}[-1/2, 1/2]$. -/
noncomputable def ntcFactorizedRate {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, (InformationTheory.diffEntropy
    (((ProbabilityTheory.multivariateGaussian 0 K).map
      fun x ↦ ⟪WithLp.toLp 2 (fun r ↦ W r i), x⟫_ℝ) ∗ uniformDither)).toReal

/-- Definitional unfolding of `ntcFactorizedRate`. -/
theorem ntcFactorizedRate_def {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) :
    ntcFactorizedRate K W = ∑ i : Fin d, (InformationTheory.diffEntropy
      (((ProbabilityTheory.multivariateGaussian 0 K).map
        fun x ↦ ⟪WithLp.toLp 2 (fun r ↦ W r i), x⟫_ℝ) ∗ uniformDither)).toReal := rfl

/-- **Factorized NTC rate reduction**: for positive-semidefinite `K`,
`ntcFactorizedRate K W = variableRate (latentVariances K W)`. -/
theorem ntcFactorizedRate_eq_variableRate {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) :
    ntcFactorizedRate K W = variableRate (latentVariances K W) := by
  rw [ntcFactorizedRate_def, variableRate_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diffEntropy_map_inner_add_dither hK (WithLp.toLp 2 fun r ↦ W r i)]; congr 1
  change ⟪WithLp.toLp 2 fun r ↦ W r i, (Matrix.toLpLin 2 2 K) (WithLp.toLp 2 fun r ↦ W r i)⟫_ℝ =
    latentVariances K W i
  rw [latentVariances_eq_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

/-- **Eigenvector alignment directly on the multivariate Gaussian NTC Lagrangian**:
if $K \succ 0$ has distinct eigenvalues, any encoder $W$ minimizing
$\mathrm{MSE}(K, W) + \lambda \, \mathrm{ntcFactorizedRate}(K, W)$ ($\lambda > 0$) has all nonzero
columns aligned with eigenvectors of $K$. -/
theorem thm_variable_rate_ntc {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    (hdist : StrictAnti (sortedEigenvalues hK.isHermitian)) {lam : ℝ} (hlam : 0 < lam)
    {W : Matrix (Fin d) (Fin d) ℝ}
    (hmin : ∀ W' : Matrix (Fin d) (Fin d) ℝ,
      mmseObj K (1 / 12 : ℝ) W + lam * ntcFactorizedRate K W ≤
        mmseObj K (1 / 12 : ℝ) W' + lam * ntcFactorizedRate K W') :
    NonzeroColsAreEigenvectors K W :=
  thm_variable_rate_lagrangian hK hdist hlam fun W' ↦ by
    simpa only [ntcFactorizedRate_eq_variableRate hK.posSemidef] using hmin W'

private lemma variance_id_uniformDither_conv_gaussianReal {t : ℝ} (ht : 0 < t) :
    ProbabilityTheory.variance id (uniformDither ∗ gaussianReal 0 t.toNNReal) = 1 / 12 + t := by
  have hP_dens := InformationTheory.conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF
    (P := uniformDither) ht
  have h2 : MemLp id 2 (uniformDither ∗ gaussianReal 0 t.toNNReal) :=
    InformationTheory.memLp_id_two_conv_gaussianReal memLp_id_two_uniformDither t.toNNReal
  have hm_pdf : Measurable (gaussianSmoothedPDF uniformDither t) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF uniformDither ht y).continuousAt).measurable
  have hd_int : ∀ φ : ℝ → ℝ, ∫ y, φ y ∂(uniformDither ∗ gaussianReal 0 t.toNNReal) =
      ∫ y, (ENNReal.ofReal (gaussianSmoothedPDF uniformDither t y)).toReal • φ y := fun φ ↦ by
    rw [hP_dens, integral_withDensity_eq_integral_toReal_smul
      hm_pdf.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmean : ∫ y, y ∂(uniformDither ∗ gaussianReal 0 t.toNNReal) = 0 := by
    rw [hd_int]
    let hodd : ℝ → ℝ := fun y ↦ (ENNReal.ofReal (gaussianSmoothedPDF uniformDither t y)).toReal • y
    have heven : ∀ y : ℝ, gaussianSmoothedPDF uniformDither t (-y) =
        gaussianSmoothedPDF uniformDither t y := fun y ↦ by
      have hpt_pdf : ∀ x : ℝ, gaussianPDFReal x t.toNNReal (-y) =
          gaussianPDFReal (-x) t.toNNReal y := fun x ↦ by
        simp only [gaussianPDFReal_def]; congr 2; ring
      simp_rw [gaussianSmoothedPDF_def, uniformDither_eq_restrict, hpt_pdf]
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_comp_neg (f := fun w ↦ gaussianPDFReal w t.toNNReal y),
        show -(1 / 2 : ℝ) = -1 / 2 by norm_num, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
        intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    have hneg := MeasureTheory.integral_neg_eq_self hodd volume
    have hpt : ∀ y : ℝ, hodd (-y) = -hodd y := fun y ↦ by simp [hodd, heven y]
    simp_rw [hpt, integral_neg] at hneg; change ∫ y, hodd y = 0; linarith
  have hsq : ∫ y, y ^ 2 ∂(uniformDither ∗ gaussianReal 0 t.toNNReal) = 1 / 12 + t := by
    rw [hd_int (fun y ↦ y ^ 2), show (fun y : ℝ ↦ (ENNReal.ofReal
        (gaussianSmoothedPDF uniformDither t y)).toReal • y ^ 2) =
        fun y ↦ y ^ 2 * gaussianSmoothedPDF uniformDither t y from funext fun y ↦ by
      rw [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos uniformDither ht y).le, smul_eq_mul,
        mul_comm],
      integral_sq_mul_gaussianSmoothedPDF uniformDither memLp_id_two_uniformDither ht,
      integral_sq_uniformDither]
  rw [variance_eq_integral h2.aemeasurable]; simpa [hmean] using hsq

/-- **Cramér–Rao lower bound for `variableRateSL`**:
for all $s \ge 0$, $\frac{1}{2}\log(1 + 12 s) \le \rho_{sl}(s)$. -/
theorem half_log_one_add_twelve_mul_le_variableRateSL {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * Real.log (1 + 12 * s) ≤ variableRateSL s := by
  let g : ℝ → ℝ := fun t ↦ variableRateSL t - (1 / 2 : ℝ) * Real.log (1 + 12 * t)
  have hg_cont : ContinuousOn g (Set.Icc 0 s) :=
    (continuousOn_Ici_variableRateSL.mono Set.Icc_subset_Ici_self).sub <|
      continuousOn_const.mul <| ContinuousOn.log
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun _ ht ↦ by linarith [ht.1])
  have hg_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt g
      (2⁻¹ * (InformationTheory.locationFisherInfo
          (uniformDither ∗ gaussianReal 0 t.toNNReal)).toReal -
        (1 / 2 : ℝ) * (12 / (1 + 12 * t))) t := fun t ht0 ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + 12 * u) 12 t := by
      simpa using ((hasDerivAt_id t).const_mul (12 : ℝ)).const_add 1
    exact (hasDerivAt_variableRateSL ht0).sub
      ((hlin.log (by linarith : 0 < 1 + 12 * t).ne').const_mul (1 / 2 : ℝ))
  have hg_deriv : ∀ t ∈ interior (Set.Icc 0 s), 0 ≤ deriv g t := by
    rw [interior_Icc]; intro t ⟨ht0, _⟩; rw [(hg_hasDeriv t ht0).deriv]
    have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht0).ne'
    have hcr := (InformationTheory.hasLocationScore_gaussianSmoothedScore uniformDither ht_ne
      ).one_le_locationFisherInfo_mul_variance
      (InformationTheory.memLp_id_two_conv_gaussianReal memLp_id_two_uniformDither t.toNNReal)
    rw [variance_id_uniformDither_conv_gaussianReal ht0] at hcr
    have hJ_ge : 12 / (1 + 12 * t) ≤ (InformationTheory.locationFisherInfo
        (uniformDither ∗ gaussianReal 0 t.toNNReal)).toReal := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + 12 * t)]; linarith
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hg_cont
    (fun t ht ↦ by
      rw [interior_Icc] at ht; exact (hg_hasDeriv t ht.1).differentiableAt.differentiableWithinAt)
    hg_deriv
  have h0s : g 0 ≤ g s := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hg0 : g 0 = 0 := by simp [g, variableRateSL_zero]
  dsimp only [g] at h0s hg0; linarith

end DirectNTCRateAndCramerRao

section OptimalEncoderExistence

private lemma continuous_diagMmseObj {d : ℕ} {σSq : Fin d → ℝ} (hσSq : ∀ i, 0 < σSq i)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) : Continuous (diagMmseObj σSq noiseVar) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.div
    (continuous_const.add (((continuous_apply i).pow 2).mul continuous_const))
    fun s ↦ (add_pos_of_pos_of_nonneg hσ (mul_nonneg (sq_nonneg (s i)) (hσSq i).le)).ne'

private lemma continuous_diagRate {d : ℕ} {σSq : Fin d → ℝ} (hσSq : ∀ i, 0 < σSq i)
    {ρ_sl : ℝ → ℝ} (hcont : ContinuousOn ρ_sl (Set.Ici 0)) :
    Continuous (fun s : Fin d → ℝ ↦ ∑ i : Fin d, ρ_sl (s i ^ 2 * σSq i)) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    hcont.comp_continuous (((continuous_apply i).pow 2).mul continuous_const)
      fun _ ↦ mul_nonneg (sq_nonneg _) (hσSq i).le

private lemma scale_le_sqrt_exp_of_rate_le {d : ℕ} {σSq s : Fin d → ℝ}
    (hσSq : ∀ i, 0 < σSq i) (hs : ∀ i, 0 ≤ s i) {ρ_sl : ℝ → ℝ}
    (hnn : ∀ x, 0 ≤ x → 0 ≤ ρ_sl x) {c B : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, 0 ≤ x → (1 / 2 : ℝ) * Real.log (1 + c * x) ≤ ρ_sl x)
    (hrate : ∑ j : Fin d, ρ_sl (s j ^ 2 * σSq j) ≤ B) (i : Fin d) :
    s i ≤ Real.sqrt ((Real.exp (2 * B) - 1) / (c * σSq i)) := by
  have hxi : 0 ≤ s i ^ 2 * σSq i := mul_nonneg (sq_nonneg _) (hσSq i).le
  have hlog : (1 / 2 : ℝ) * Real.log (1 + c * (s i ^ 2 * σSq i)) ≤ B :=
    (hcoer _ hxi).trans ((Finset.single_le_sum
      (fun j _ ↦ hnn _ (mul_nonneg (sq_nonneg _) (hσSq j).le)) (Finset.mem_univ i)).trans hrate)
  have hexp : 1 + c * (s i ^ 2 * σSq i) ≤ Real.exp (2 * B) := by
    rw [← Real.log_le_iff_le_exp (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc.le hxi))]
    linarith
  have hsq : s i ^ 2 ≤ (Real.exp (2 * B) - 1) / (c * σSq i) := by
    rw [le_div_iff₀ (mul_pos hc (hσSq i))]; linarith
  exact (Real.sqrt_sq (hs i)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma exists_optimal_encoder_of_coercive_singleLetter {d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef) {noiseVar R : ℝ} (hσ : 0 < noiseVar)
    (hR : 0 ≤ R) {ρ_sl : ℝ → ℝ} (h0 : ρ_sl 0 = 0) (hnn : ∀ x, 0 ≤ x → 0 ≤ ρ_sl x)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ρ_sl) (hcont : ContinuousOn ρ_sl (Set.Ici 0))
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ x, 0 ≤ x → (1 / 2 : ℝ) * Real.log (1 + c * x) ≤ ρ_sl x) :
    let ρ : (Fin d → ℝ) → ℝ := fun v ↦ ∑ i : Fin d, ρ_sl (v i)
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsOptimalEncoder K noiseVar ρ R W ∧
      NonzeroColsAreEigenvectors K W ∧ (0 < d → 0 < R → W ≠ 0) := by
  let ρ : (Fin d → ℝ) → ℝ := fun v ↦ ∑ i : Fin d, ρ_sl (v i)
  set U := sortedEigenMatrix hK.isHermitian
  set σSq := sortedEigenvalues hK.isHermitian
  have hσSq_pos : ∀ i : Fin d, 0 < σSq i := sortedEigenvalues_pos hK
  let g : (Fin d → ℝ) → ℝ := fun s ↦ ρ (fun i ↦ s i ^ 2 * σSq i)
  let B : Fin d → ℝ := fun i ↦ Real.sqrt ((Real.exp (2 * R) - 1) / (c * σSq i))
  let S : Set (Fin d → ℝ) := (Set.pi Set.univ fun i ↦ Set.Icc 0 (B i)) ∩ {s | g s ≤ R}
  have hS_comp : IsCompact S := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_le (continuous_diagRate hσSq_pos hcont) continuous_const)
  have h0_mem : (0 : Fin d → ℝ) ∈ S :=
    ⟨fun _ _ ↦ ⟨le_rfl, Real.sqrt_nonneg _⟩, by simpa [g, ρ, h0] using hR⟩
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨0, h0_mem⟩ (continuous_diagMmseObj hσSq_pos hσ).continuousOn
  set Wstar := U * diagonal sStar
  obtain ⟨_, hlat_star, hmmse_star, heig_star⟩ := diagEncoder_properties hK.posSemidef hσ sStar
  have hfeas_star : IsRateFeasible K ρ R Wstar := by
    rw [isRateFeasible_def, hlat_star]; exact hsStar_mem.2
  have hschur : IsSchurConcaveOn (nonnegOrthant d) ρ := prop_single_letter_concaveOn hconc
  have hopt_star : IsOptimalEncoder K noiseVar ρ R Wstar := by
    refine ⟨hfeas_star, fun W' hW' ↦ ?_⟩
    obtain ⟨s', hs'_feas, hs'_mmse, _⟩ := exists_diag_encoder_le_mmseObj hK hσ hschur hW'
    obtain ⟨_, hlat_s', hmmse_s', _⟩ := diagEncoder_properties hK.posSemidef hσ s'
    let sAbs : Fin d → ℝ := fun i ↦ |s' i|
    have hg_abs : g sAbs ≤ R :=
      (by rw [hlat_s']; simp [g, sAbs, sq_abs, σSq] :
        g sAbs = ρ (latentVariances K (U * diagonal s'))).trans_le hs'_feas
    have hsAbs_mem : sAbs ∈ S :=
      ⟨fun i _ ↦ ⟨abs_nonneg _, scale_le_sqrt_exp_of_rate_le hσSq_pos (fun _ ↦ abs_nonneg _)
        hnn hc hcoer hg_abs i⟩, hg_abs⟩
    have hobj_abs : diagMmseObj σSq noiseVar sAbs = diagMmseObj σSq noiseVar s' := by
      simp [diagMmseObj_def, sAbs, sq_abs]
    exact hmmse_star.trans_le
      ((hsStar_min hsAbs_mem).trans ((hobj_abs.trans hmmse_s'.symm).trans_le hs'_mmse))
  refine ⟨Wstar, hopt_star, heig_star, fun hd hR_pos hW0 ↦ ?_⟩
  let i₀ : Fin d := ⟨0, hd⟩
  have hlim0 : Tendsto (fun t : ℝ ↦ ρ_sl (t ^ 2 * σSq i₀)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun t : ℝ ↦ t ^ 2 * σSq i₀) (𝓝[>] 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (hid.pow 2).mul_const (σSq i₀))
        (Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg t) (hσSq_pos i₀).le)
    have hcomp := (hcont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp harg; rwa [h0] at hcomp
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi (0 : ℝ) ∧ ρ_sl (t ^ 2 * σSq i₀) < R :=
    Filter.inter_mem self_mem_nhdsWithin (hlim0.eventually (gt_mem_nhds hR_pos))
  obtain ⟨t, ht_pos, ht_lt⟩ := hev.exists
  let s₁ : Fin d → ℝ := fun i ↦ if i = i₀ then t else 0
  obtain ⟨_, hlat₁, hmmse₁, _⟩ := diagEncoder_properties hK.posSemidef hσ s₁
  have hfeas₁ : IsRateFeasible K ρ R (U * diagonal s₁) := by
    rw [isRateFeasible_def, hlat₁]
    have hsum : (∑ i : Fin d, ρ_sl (s₁ i ^ 2 * σSq i)) = ρ_sl (t ^ 2 * σSq i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp [s₁]
      · intro j _ hji; simp [s₁, hji, h0]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    exact (hsum.trans_lt ht_lt).le
  have hle₁ := hopt_star.2 (U * diagonal s₁) hfeas₁
  obtain ⟨_, _, hmmse0, _⟩ := diagEncoder_properties hK.posSemidef hσ (0 : Fin d → ℝ)
  have h0_mat : sortedEigenMatrix hK.isHermitian * diagonal (0 : Fin d → ℝ) = 0 := by simp
  rw [h0_mat] at hmmse0; rw [hW0, hmmse0, hmmse₁, diagMmseObj_def, diagMmseObj_def] at hle₁
  refine not_lt.mpr hle₁ (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
  · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    exact div_le_div_of_nonneg_left (mul_nonneg hσ.le (hσSq_pos i).le) hσ
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hσSq_pos i).le))
  · simp only [s₁, ↓reduceIte, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, add_zero]
    exact div_lt_div_of_pos_left (mul_pos hσ (hσSq_pos i₀)) hσ
      (lt_add_of_pos_right noiseVar (mul_pos (pow_pos ht_pos 2) (hσSq_pos i₀)))

/-- **Existence of optimal PBA encoders**:
for `K.PosDef`, `0 < noiseVar`, `0 < γ`, and `0 ≤ R`, there exists an optimal encoder `W` for
`pbaRate γ` whose nonzero columns are eigenvectors of `K` (`W ≠ 0` when `0 < d` and `0 < R`). -/
theorem exists_isOptimalEncoder_pbaRate {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar γ R : ℝ} (hσ : 0 < noiseVar) (hγ : 0 < γ) (hR : 0 ≤ R) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsOptimalEncoder K noiseVar (pbaRate γ) R W ∧
      NonzeroColsAreEigenvectors K W ∧ (0 < d → 0 < R → W ≠ 0) :=
  exists_optimal_encoder_of_coercive_singleLetter hK hσ hR (pbaRateFn_zero γ)
    (fun _ hx ↦ pbaRateFn_nonneg hγ.le hx) (strictConcaveOn_pbaRateFn hγ).concaveOn
    (continuousOn_pbaRateFn hγ.le) hγ (fun _ _ ↦ by simp [pbaRateFn_def, add_comm])

/-- **Existence of optimal variable-rate NTC constrained encoders**:
for `K.PosDef` and `0 ≤ R`, there exists an optimal encoder `W` for `variableRate` (at dither
variance `1 / 12`) whose nonzero columns are eigenvectors of `K` (`W ≠ 0` when `0 < d` and
`0 < R`). -/
theorem exists_isOptimalEncoder_variableRate {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {R : ℝ} (hR : 0 ≤ R) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsOptimalEncoder K (1 / 12 : ℝ) variableRate R W ∧
      NonzeroColsAreEigenvectors K W ∧ (0 < d → 0 < R → W ≠ 0) :=
  exists_optimal_encoder_of_coercive_singleLetter hK (by norm_num) hR variableRateSL_zero
    (fun _ hx ↦ variableRateSL_nonneg hx) strictConcaveOn_Ici_variableRateSL.concaveOn
    continuousOn_Ici_variableRateSL (by norm_num)
    (fun _ hx ↦ half_log_one_add_twelve_mul_le_variableRateSL hx)

/-- **Existence of global minimizers for the factorized NTC Lagrangian**:
for `K.PosDef` and `0 < lam`, there exists an encoder `W` globally minimizing
`mmseObj K (1 / 12) W + lam * ntcFactorizedRate K W` whose nonzero columns are eigenvectors of
`K`. -/
theorem exists_ntcLagrangian_minimizer {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ,
      (∀ W' : Matrix (Fin d) (Fin d) ℝ,
        mmseObj K (1 / 12 : ℝ) W + lam * ntcFactorizedRate K W ≤
          mmseObj K (1 / 12 : ℝ) W' + lam * ntcFactorizedRate K W') ∧
        NonzeroColsAreEigenvectors K W := by
  set U := sortedEigenMatrix hK.isHermitian
  set σSq := sortedEigenvalues hK.isHermitian
  have hσ : (0 : ℝ) < 1 / 12 := by norm_num
  have hσSq_pos : ∀ i : Fin d, 0 < σSq i := sortedEigenvalues_pos hK
  let Ldiag : (Fin d → ℝ) → ℝ := fun s ↦
    diagMmseObj σSq (1 / 12 : ℝ) s + lam * variableRate (fun i ↦ s i ^ 2 * σSq i)
  have hL_cont : Continuous Ldiag := (continuous_diagMmseObj hσSq_pos hσ).add
    (continuous_const.mul (continuous_diagRate hσSq_pos continuousOn_Ici_variableRateSL))
  set M : ℝ := Ldiag 0
  let B : Fin d → ℝ := fun i ↦ Real.sqrt ((Real.exp (2 * (M / lam)) - 1) / (12 * σSq i))
  have hcoer : ∀ s : Fin d → ℝ, (∀ i, 0 ≤ s i) → Ldiag s ≤ M → ∀ i, s i ≤ B i := by
    intro s hs_nn hLs i
    have hmmse_nn : 0 ≤ diagMmseObj σSq (1 / 12 : ℝ) s := Finset.sum_nonneg fun j _ ↦
      div_nonneg (mul_nonneg hσ.le (hσSq_pos j).le)
        (add_pos_of_pos_of_nonneg hσ (mul_nonneg (sq_nonneg _) (hσSq_pos j).le)).le
    have hrate_le : ∑ j : Fin d, variableRateSL (s j ^ 2 * σSq j) ≤ M / lam := by
      rw [← variableRate_def, le_div_iff₀ hlam, mul_comm]; dsimp only [Ldiag] at hLs; linarith
    exact scale_le_sqrt_exp_of_rate_le hσSq_pos hs_nn (fun _ hx ↦ variableRateSL_nonneg hx)
      (by norm_num) (fun _ hx ↦ half_log_one_add_twelve_mul_le_variableRateSL hx) hrate_le i
  have h0_mem : (0 : Fin d → ℝ) ∈ Set.pi Set.univ fun i ↦ Set.Icc 0 (B i) :=
    fun _ _ ↦ ⟨le_rfl, Real.sqrt_nonneg _⟩
  obtain ⟨sStar, _, hsStar_min⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn ⟨0, h0_mem⟩ hL_cont.continuousOn
  have hsStar_global : ∀ s : Fin d → ℝ, Ldiag sStar ≤ Ldiag s := fun s ↦ by
    let sAbs : Fin d → ℝ := fun i ↦ |s i|
    have hLabs : Ldiag sAbs = Ldiag s := by
      simp [Ldiag, diagMmseObj_def, variableRate_def, sAbs, sq_abs]
    rw [← hLabs]
    by_cases hle : Ldiag sAbs ≤ M
    · exact hsStar_min (fun i _ ↦ ⟨abs_nonneg _, hcoer sAbs (fun _ ↦ abs_nonneg _) hle i⟩)
    · exact (hsStar_min h0_mem).trans (not_le.mp hle).le
  set Wstar := U * diagonal sStar
  obtain ⟨_, hlat_star, hmmse_star, heig_star⟩ := diagEncoder_properties hK.posSemidef hσ sStar
  refine ⟨Wstar, fun W' ↦ ?_, heig_star⟩
  simp only [ntcFactorizedRate_eq_variableRate hK.posSemidef]
  obtain ⟨s', hs'_feas, hs'_mmse, _⟩ := exists_diag_encoder_le_mmseObj hK hσ
    (isStrictlySchurConcaveOn_variableRate d).isSchurConcaveOn
    (le_rfl : IsRateFeasible K variableRate (variableRate (latentVariances K W')) W')
  obtain ⟨_, hlat_s', hmmse_s', _⟩ := diagEncoder_properties hK.posSemidef hσ s'
  rw [isRateFeasible_def, hlat_s'] at hs'_feas
  calc mmseObj K (1 / 12 : ℝ) Wstar + lam * variableRate (latentVariances K Wstar)
      = Ldiag sStar := by rw [hmmse_star, hlat_star]
    _ ≤ Ldiag s' := hsStar_global s'
    _ ≤ mmseObj K (1 / 12 : ℝ) W' + lam * variableRate (latentVariances K W') :=
        add_le_add (hmmse_s'.symm.trans_le hs'_mmse) (mul_le_mul_of_nonneg_left hs'_feas hlam.le)

end OptimalEncoderExistence

end Papers.arxiv_2106_02796
