module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01131.Estimator
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Fair Learning, Demographic Parity, Fair VIB, and ERMI Comparison

Formalizes the information-theoretic fair machine learning framework from Section 3 and Appendix I
of Guo et al., "Tight Mutual Information Estimation With Contrastive Fenchel-Legendre Optimization"
(`arXiv:2107.01131v3`), under standard Lean axioms:

1. **Demographic parity** (Dwork et al. 2012, lines 2253–2262): binary
   `binaryDemographicParity` and multi-group `demographicParity`, bounds `[0, 1]`, off-diagonal
   supremum equivalence `demographicParity_eq_iSup_ne`, and agreement on `Bool`.
2. **Mutual-information and `FLO` control of demographic parity** (lines 2267–2269): data
   processing `mutualInfoRV_comp_snd_le`, finite-partition KL identity
   `toReal_mutualInfoRV_eq_sum_klDiv`, Jensen–Shannon identification and sharp balanced-binary
   bound `binaryDemographicParity_sq_le_of_uniform` ($DP^2 \le 2 I$), multi-group Pinsker bounds
   `abs_cond_prob_sub_le_of_mutualInfoRV` and `demographicParity_le_of_mutualInfoRV`, zero-DP
   under zero MI / independence, and links to `fairInProcessingObj`, `fairInProcessingFLO`, and
   `floLowerBound`.
3. **Fair `VIB` / `ELBO`** (``, lines 2279–2286): `vibPointwiseELBO`,
   `vibObjective`, relation to `standardELBO`, KL-prior bottleneck bounds
   `mutualInfo_compProd_le_lintegral_klDiv` and `toReal_mutualInfo_compProd_le_integral_klDiv`,
   `vibObjective_le_sub_mutualInfo`, and downstream `demographicParity_le_of_vib_klDiv`.
4. **`ERMI` comparison (`FERMI`)** (line 2276): `ermi`, identification with $H_2$ and
   $\mathbb{E}_\rho[d\rho/d(\rho_1 \otimes \rho_2)]$, `renyiDiv_two_eq_log_ermi`,
   `mutualInfo_le_renyiDiv_two`, `exp_mutualInfo_le_ermi`, and `one_add_etvDist_sq_le_ermi`.
5. **Non-vacuity witnesses**: `fairLearning_independent_witness`,
   `fairLearning_biased_diagonal_witness`, `fairLearning_interior_biased_witness`, and
   `vib_bool_witness`.

## Main declarations

* Demographic parity: `Papers.arxiv_2107_01131.binaryDemographicParity`,
  `Papers.arxiv_2107_01131.binaryDemographicParity_nonneg`,
  `Papers.arxiv_2107_01131.binaryDemographicParity_le_one`,
  `Papers.arxiv_2107_01131.demographicParity`,
  `Papers.arxiv_2107_01131.demographicParity_eq_iSup_ne`,
  `Papers.arxiv_2107_01131.binaryDemographicParity_eq_demographicParity`.
* Mutual-information & `FLO` DP control: `Papers.arxiv_2107_01131.mutualInfoRV_comp_snd_le`,
  `Papers.arxiv_2107_01131.toReal_mutualInfoRV_eq_sum_klDiv`,
  `Papers.arxiv_2107_01131.jensenShannonDiv_cond_eq_mutualInfoRV`,
  `Papers.arxiv_2107_01131.binaryDemographicParity_sq_le_of_uniform`,
  `Papers.arxiv_2107_01131.demographicParity_le_of_mutualInfoRV`,
  `Papers.arxiv_2107_01131.demographicParity_eq_zero_of_mutualInfoRV_eq_zero`,
  `Papers.arxiv_2107_01131.fairInProcessingObj`,
  `Papers.arxiv_2107_01131.fairInProcessingFLO`,
  `Papers.arxiv_2107_01131.fairInProcessingFLO_le_fairInProcessingObj`,
  `Papers.arxiv_2107_01131.demographicParity_le_of_floLowerBound_gap`,
  `Papers.arxiv_2107_01131.binaryDemographicParity_sq_le_of_floLowerBound_gap`.
* Fair `VIB` / `ELBO` & `ERMI`: `Papers.arxiv_2107_01131.vibPointwiseELBO`,
  `Papers.arxiv_2107_01131.vibObjective`, `Papers.arxiv_2107_01131.standardELBO`,
  `Papers.arxiv_2107_01131.standardELBO_eq_vibPointwiseELBO_add`,
  `Papers.arxiv_2107_01131.vibObjective_le_sub_mutualInfo`,
  `Papers.arxiv_2107_01131.demographicParity_le_of_vib_klDiv`,
  `Papers.arxiv_2107_01131.ermi`, `Papers.arxiv_2107_01131.renyiDiv_two_eq_log_ermi`,
  `Papers.arxiv_2107_01131.mutualInfo_le_renyiDiv_two`,
  `Papers.arxiv_2107_01131.exp_mutualInfo_le_ermi`,
  `Papers.arxiv_2107_01131.ofReal_exp_toReal_mutualInfo_le_ermi`.
* Witnesses: `Papers.arxiv_2107_01131.fairLearning_independent_witness`,
  `Papers.arxiv_2107_01131.fairLearning_biased_diagonal_witness`,
  `Papers.arxiv_2107_01131.fairLearning_interior_biased_witness`,
  `Papers.arxiv_2107_01131.vib_bool_witness`.

## Source correspondence

`FLO-neurips-2022-camera-ready.tex` (`arXiv:2107.01131v3`):
Section 3 and Appendix I (lines 2246–2292, ``). In the display at line 2260,
the typographical omission of `= 1` inside $\mathbb{P}(\hat{Y} \mid S = s')$ is read per the
preceding binary definition as $|\mathbb{P}(\hat{Y} = y_1 \mid S = s) -
\mathbb{P}(\hat{Y} = y_1 \mid S = s')|$; in line 2282 (``), the paper itself
strikes through the covariate reconstruction term and restricts $q_\phi$ to $x$ at line 2285.

## Formalization notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_01131

section DemographicParity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Binary demographic parity disparity
$\mathrm{DP}(\hat{Y}, S) = |\mathbb{P}(\hat{Y} = \mathrm{true} \mid S = \mathrm{true}) -
\mathbb{P}(\hat{Y} = \mathrm{true} \mid S = \mathrm{false})|$. -/
noncomputable def binaryDemographicParity (P : Measure Ω) (YHat S : Ω → Bool) : ℝ :=
  |((P[|S ⁻¹' {true}]).real (YHat ⁻¹' {true})) - ((P[|S ⁻¹' {false}]).real (YHat ⁻¹' {true}))|

/-- Definitional unfolding of `binaryDemographicParity`. -/
theorem binaryDemographicParity_def (P : Measure Ω) (YHat S : Ω → Bool) :
    binaryDemographicParity P YHat S =
      |((P[|S ⁻¹' {true}]).real (YHat ⁻¹' {true})) -
        ((P[|S ⁻¹' {false}]).real (YHat ⁻¹' {true}))| := (rfl)

/-- Pointwise evaluation of `binaryDemographicParity`. -/
@[simp, grind =]
theorem binaryDemographicParity_apply (P : Measure Ω) (YHat S : Ω → Bool) :
    binaryDemographicParity P YHat S =
      |((P[|S ⁻¹' {true}]).real (YHat ⁻¹' {true})) -
        ((P[|S ⁻¹' {false}]).real (YHat ⁻¹' {true}))| := (rfl)

/-- `binaryDemographicParity` is always nonnegative. -/
theorem binaryDemographicParity_nonneg (P : Measure Ω) (YHat S : Ω → Bool) :
    0 ≤ binaryDemographicParity P YHat S := by
  rw [binaryDemographicParity_def]; exact abs_nonneg _

/-- For any measure `P`, `binaryDemographicParity P YHat S ≤ 1`. -/
theorem binaryDemographicParity_le_one (P : Measure Ω) (YHat S : Ω → Bool) :
    binaryDemographicParity P YHat S ≤ 1 := by
  rw [binaryDemographicParity_def]
  have h1 : 0 ≤ (P[|S ⁻¹' {true}]).real (YHat ⁻¹' {true}) := measureReal_nonneg
  have h2 : (P[|S ⁻¹' {true}]).real (YHat ⁻¹' {true}) ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ (P[|S ⁻¹' {false}]).real (YHat ⁻¹' {true}) := measureReal_nonneg
  have h4 : (P[|S ⁻¹' {false}]).real (YHat ⁻¹' {true}) ≤ 1 := measureReal_le_one
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Multi-group demographic parity disparity for target decision value `y₁`:
$\mathrm{DP}(\hat{Y}, S; y_1) = \sup_{s, s' \in \sigma}
|\mathbb{P}(\hat{Y} = y_1 \mid S = s) - \mathbb{P}(\hat{Y} = y_1 \mid S = s')|$. -/
noncomputable def demographicParity {γ σ : Type*} (P : Measure Ω) (YHat : Ω → γ) (S : Ω → σ)
    (y₁ : γ) : ℝ :=
  ⨆ (s : σ) (s' : σ),
    |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) - ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))|

/-- Definitional unfolding of `demographicParity`. -/
theorem demographicParity_def {γ σ : Type*} (P : Measure Ω) (YHat : Ω → γ) (S : Ω → σ)
    (y₁ : γ) :
    demographicParity P YHat S y₁ =
      ⨆ (s : σ) (s' : σ),
        |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) -
          ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))| := (rfl)

/-- Pointwise evaluation of `demographicParity`. -/
@[simp, grind =]
theorem demographicParity_apply {γ σ : Type*} (P : Measure Ω) (YHat : Ω → γ) (S : Ω → σ)
    (y₁ : γ) :
    demographicParity P YHat S y₁ =
      ⨆ (s : σ) (s' : σ),
        |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) -
          ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))| := (rfl)

private lemma abs_cond_prob_sub_le_one {γ σ : Type*} (P : Measure Ω)
    (YHat : Ω → γ) (S : Ω → σ) (y₁ : γ) (s s' : σ) :
    |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) - ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))| ≤ 1 := by
  have h1 : 0 ≤ (P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁}) := measureReal_nonneg
  have h2 : (P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁}) ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ (P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}) := measureReal_nonneg
  have h4 : (P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}) ≤ 1 := measureReal_le_one
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma bddAbove_cond_inner {γ σ : Type*} (P : Measure Ω)
    (YHat : Ω → γ) (S : Ω → σ) (y₁ : γ) (s : σ) :
    BddAbove (Set.range fun s' : σ ↦
      |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) - ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))|) :=
  ⟨1, fun _ ⟨s', hs'⟩ ↦ hs' ▸ abs_cond_prob_sub_le_one P YHat S y₁ s s'⟩

private lemma bddAbove_cond_outer {γ σ : Type*} (P : Measure Ω)
    (YHat : Ω → γ) (S : Ω → σ) (y₁ : γ) :
    BddAbove (Set.range fun s : σ ↦ ⨆ s' : σ,
      |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) - ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))|) := by
  refine ⟨1, fun _ ⟨s, hs⟩ ↦ hs ▸ ?_⟩
  rcases isEmpty_or_nonempty σ with _ | _
  · simp
  · exact ciSup_le fun s' ↦ abs_cond_prob_sub_le_one P YHat S y₁ s s'

/-- `demographicParity` is always nonnegative. -/
theorem demographicParity_nonneg {γ σ : Type*} (P : Measure Ω) (YHat : Ω → γ) (S : Ω → σ)
    (y₁ : γ) : 0 ≤ demographicParity P YHat S y₁ := by
  rw [demographicParity_def]
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- For any measure `P`, `demographicParity P YHat S y₁ ≤ 1`. -/
theorem demographicParity_le_one {γ σ : Type*} (P : Measure Ω) (YHat : Ω → γ)
    (S : Ω → σ) (y₁ : γ) : demographicParity P YHat S y₁ ≤ 1 := by
  rw [demographicParity_def]
  rcases isEmpty_or_nonempty σ with _ | _
  · simp
  · exact ciSup_le fun s ↦ ciSup_le fun s' ↦ abs_cond_prob_sub_le_one P YHat S y₁ s s'

/-- Each pairwise demographic group disparity is bounded above by `demographicParity`. -/
theorem abs_cond_prob_sub_le_demographicParity {γ σ : Type*} (P : Measure Ω)
    (YHat : Ω → γ) (S : Ω → σ) (y₁ : γ) (s s' : σ) :
    |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) - ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))| ≤
      demographicParity P YHat S y₁ := by
  rw [demographicParity_def]
  exact le_ciSup_of_le (bddAbove_cond_outer P YHat S y₁) s
    (le_ciSup (bddAbove_cond_inner P YHat S y₁ s) s')

/-- Equivalence between the all-pairs supremum `demographicParity` and the off-diagonal supremum
$\sup_{s \neq s'} |\mathbb{P}(\hat{Y} = y_1 \mid S = s) -
\mathbb{P}(\hat{Y} = y_1 \mid S = s')|$. -/
theorem demographicParity_eq_iSup_ne {γ σ : Type*} (P : Measure Ω)
    (YHat : Ω → γ) (S : Ω → σ) (y₁ : γ) :
    demographicParity P YHat S y₁ =
      ⨆ (s : σ) (s' : σ) (_ : s ≠ s'),
        |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) - ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))| := by
  rw [demographicParity_def]
  rcases isEmpty_or_nonempty σ with _ | _
  · simp
  have hle_ne (t t' : σ) : ⨆ (_ : t ≠ t'),
      |((P[|S ⁻¹' {t}]).real (YHat ⁻¹' {y₁})) - ((P[|S ⁻¹' {t'}]).real (YHat ⁻¹' {y₁}))| ≤ 1 := by
    by_cases h : t = t'
    · subst h; simp
    · have : Nonempty (t ≠ t') := ⟨h⟩
      exact ciSup_le fun _ ↦ abs_cond_prob_sub_le_one P YHat S y₁ t t'
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun s ↦ ciSup_le fun s' ↦ ?_
    by_cases hne : s = s'
    · subst hne; simp only [sub_self, abs_zero]
      exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
        Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · have hb1 : BddAbove (Set.range fun _ : s ≠ s' ↦
          |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})) -
            ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁}))|) :=
        ⟨1, fun _ ⟨_, hr⟩ ↦ hr ▸ abs_cond_prob_sub_le_one P YHat S y₁ s s'⟩
      have hb2 (t : σ) : BddAbove (Set.range fun t' : σ ↦ ⨆ (_ : t ≠ t'),
          |((P[|S ⁻¹' {t}]).real (YHat ⁻¹' {y₁})) -
            ((P[|S ⁻¹' {t'}]).real (YHat ⁻¹' {y₁}))|) := ⟨1, fun _ ⟨t', ht'⟩ ↦ ht' ▸ hle_ne t t'⟩
      have hb3 : BddAbove (Set.range fun t : σ ↦ ⨆ t' : σ, ⨆ (_ : t ≠ t'),
          |((P[|S ⁻¹' {t}]).real (YHat ⁻¹' {y₁})) -
            ((P[|S ⁻¹' {t'}]).real (YHat ⁻¹' {y₁}))|) :=
        ⟨1, fun _ ⟨t, ht⟩ ↦ ht ▸ ciSup_le fun t' ↦ hle_ne t t'⟩
      exact le_ciSup_of_le hb3 s (le_ciSup_of_le (hb2 s) s' (le_ciSup hb1 hne))
  · refine ciSup_le fun s ↦ ciSup_le fun s' ↦ ?_
    by_cases hne : s = s'
    · subst hne; simp [Real.iSup_nonneg]
    · have : Nonempty (s ≠ s') := ⟨hne⟩
      exact ciSup_le fun _ ↦ le_ciSup_of_le (bddAbove_cond_outer P YHat S y₁) s
        (le_ciSup (bddAbove_cond_inner P YHat S y₁ s) s')

/-- On `Bool`-valued sensitive attributes, `binaryDemographicParity` coincides with
`demographicParity` at target prediction `true`. -/
theorem binaryDemographicParity_eq_demographicParity (P : Measure Ω) (YHat S : Ω → Bool) :
    binaryDemographicParity P YHat S = demographicParity P YHat S true := by
  rw [binaryDemographicParity_def, demographicParity_def]
  have h1 : BddAbove (Set.range fun s : Bool ↦ ⨆ s' : Bool,
      |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {true})) -
        ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {true}))|) := Set.Finite.bddAbove (Set.finite_range _)
  have h2 (s : Bool) : BddAbove (Set.range fun s' : Bool ↦
      |((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {true})) -
        ((P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {true}))|) := Set.Finite.bddAbove (Set.finite_range _)
  refine le_antisymm (le_ciSup_of_le h1 true (le_ciSup (h2 true) false))
    (ciSup_le fun s ↦ ciSup_le fun s' ↦ ?_)
  cases s <;> cases s' <;> simp [abs_sub_comm]

end DemographicParity

section DemographicParityBounds

variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]

/-- **Data processing inequality** for sensitive-attribute mutual information through a measurable
predictor `pred : 𝒵 → γ` applied to representation `Z : Ω → 𝒵`:
$I_P(S; \mathrm{pred}(Z)) \le I_P(S; Z)$. -/
theorem mutualInfoRV_comp_snd_le {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → σ} {Z : Ω → 𝒵} {pred : 𝒵 → γ}
    (hS : AEMeasurable S P) (hZ : AEMeasurable Z P) (hpred : Measurable pred) :
    mutualInfoRV S (pred ∘ Z) P ≤ mutualInfoRV S Z P := by
  simpa only [Function.id_comp] using mutualInfoRV_comp_le hS hZ measurable_id hpred

private noncomputable def condPushKernel {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Countable σ] [MeasurableSingletonClass σ] (P : Measure Ω) (S : Ω → σ) (YHat : Ω → γ) :
    Kernel σ γ :=
  Kernel.ofFunOfCountable fun s ↦ (P[|S ⁻¹' {s}]).map YHat

private lemma isFiniteKernel_condPushKernel {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Countable σ] [MeasurableSingletonClass σ] (P : Measure Ω) (S : Ω → σ)
    (YHat : Ω → γ) (hY : Measurable YHat) : IsFiniteKernel (condPushKernel P S YHat) :=
  ⟨1, ENNReal.one_lt_top, fun s ↦ by
    change ((P[|S ⁻¹' {s}]).map YHat) Set.univ ≤ 1
    rw [Measure.map_apply hY MeasurableSet.univ]; exact prob_le_one⟩

private lemma map_prod_eq_compProd_condPushKernel {γ σ : Type*} [MeasurableSpace γ]
    [MeasurableSpace σ] [Finite σ] [MeasurableSingletonClass σ] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Ω → σ} {YHat : Ω → γ}
    (hS : Measurable S) (hY : Measurable YHat) :
    (P.map S) ⊗ₘ condPushKernel P S YHat = P.map fun ω ↦ (S ω, YHat ω) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : IsFiniteKernel (condPushKernel P S YHat) := isFiniteKernel_condPushKernel P S YHat hY
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply (hA.prod hB), Measure.map_apply (hS.prodMk hY) (hA.prod hB)]
  have hfn : (fun s : σ ↦ condPushKernel P S YHat s (Prod.mk s ⁻¹' (A ×ˢ B))) =
      fun s ↦ if s ∈ A then (P[|S ⁻¹' {s}]) (YHat ⁻¹' B) else 0 := by
    ext s; change ((P[|S ⁻¹' {s}]).map YHat) (Prod.mk s ⁻¹' (A ×ˢ B)) = _
    split_ifs with hs
    · rw [show Prod.mk s ⁻¹' (A ×ˢ B) = B by ext y; simp [hs], Measure.map_apply hY hB]
    · rw [show Prod.mk s ⁻¹' (A ×ˢ B) = ∅ by ext y; simp [hs], measure_empty]
  rw [hfn, lintegral_fintype]
  have hsum : ∑ s : σ, (if s ∈ A then (P[|S ⁻¹' {s}]) (YHat ⁻¹' B) else 0) * (P.map S) {s} =
      ∑ s ∈ Finset.univ.filter (· ∈ A), P (S ⁻¹' {s} ∩ YHat ⁻¹' B) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · rw [Measure.map_apply hS (measurableSet_singleton s),
        ProbabilityTheory.cond_mul_eq_inter (hS (measurableSet_singleton s))]
    · simp
  rw [hsum]
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ A) : Set σ)
      fun s ↦ S ⁻¹' {s} ∩ YHat ⁻¹' B := fun s₁ _ s₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (by rw [← mem_singleton_iff.mp h1.1, ← mem_singleton_iff.mp h2.1])
  have hunion : (⋃ s ∈ Finset.univ.filter (· ∈ A), (S ⁻¹' {s} ∩ YHat ⁻¹' B)) =
      (fun ω ↦ (S ω, YHat ω)) ⁻¹' (A ×ˢ B) := by ext ω; simp [eq_comm]
  rw [← measure_biUnion_finset hdisj (fun s _ ↦
    (hS (measurableSet_singleton s)).inter (hY hB)), hunion]

/-- **Finite-partition KL identity for mutual information**: for a finite discrete sensitive
attribute $S : \Omega \to \sigma$ and arbitrary measurable $Y : \Omega \to \gamma$,
$I_P(S; Y) = \sum_{s \in \sigma} P(S = s)\, D((P_{\cdot \mid S=s})_\# Y \Vert P_\# Y)$. -/
theorem mutualInfoRV_eq_sum_klDiv {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Fintype σ] [MeasurableSingletonClass σ] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → σ} {YHat : Ω → γ} (hS : Measurable S) (hY : Measurable YHat) :
    mutualInfoRV S YHat P =
      ∑ s : σ, P (S ⁻¹' {s}) * klDiv ((P[|S ⁻¹' {s}]).map YHat) (P.map YHat) := by
  let ρ : Measure (σ × γ) := P.map fun ω ↦ (S ω, YHat ω)
  have hfst : ρ.fst = P.map S := Measure.fst_map_prodMk hS hY
  have hsnd : ρ.snd = P.map YHat := Measure.snd_map_prodMk hS hY
  have : IsFiniteKernel (condPushKernel P S YHat) := isFiniteKernel_condPushKernel P S YHat hY
  have hkl : mutualInfoRV S YHat P =
      klDiv ((P.map S) ⊗ₘ condPushKernel P S YHat)
        ((P.map S) ⊗ₘ Kernel.const σ (P.map YHat)) := by
    rw [mutualInfoRV_def, mutualInfo_def, hfst, hsnd,
      ← map_prod_eq_compProd_condPushKernel P hS hY, Measure.compProd_const]
  rw [hkl, TauCeti.klDiv_compProd_right, lintegral_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Kernel.const_apply, Measure.map_apply hS (measurableSet_singleton s), mul_comm]
  rfl

private lemma klDiv_cond_map_ne_top {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → σ} {YHat : Ω → γ} (hS : Measurable S) (hY : Measurable YHat)
    {s : σ} (hs0 : P (S ⁻¹' {s}) ≠ 0) :
    klDiv ((P[|S ⁻¹' {s}]).map YHat) (P.map YHat) ≠ ⊤ := by
  let μ := (P[|S ⁻¹' {s}]).map YHat
  let ν := P.map YHat
  let c : ℝ≥0∞ := (P (S ⁻¹' {s}))⁻¹
  have hle : μ ≤ c • ν := Measure.le_iff.mpr fun B hB ↦ by
    rw [Measure.map_apply hY hB, _root_.smul_apply, smul_eq_mul, Measure.map_apply hY hB,
      ProbabilityTheory.cond_apply (hS (measurableSet_singleton s))]
    exact mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) (by positivity)
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun A _ hνA ↦
    nonpos_iff_eq_zero.mp ((hle A).trans (by rw [_root_.smul_apply, smul_eq_mul, hνA, mul_zero]))
  have hc_ne : c ≠ ⊤ := ENNReal.inv_ne_top.2 hs0
  have hc_ge : 1 ≤ c :=
    (show (1 : ℝ≥0∞) = 1⁻¹ from inv_one.symm) ▸ ENNReal.inv_le_inv.2 prob_le_one
  have hrn_le : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun A _ _ ↦
      (Measure.setLIntegral_rnDeriv_le A).trans ((hle A).trans (by
        simp [_root_.smul_apply, smul_eq_mul]))
  let M : ℝ := c.toReal
  have hM_ge : 1 ≤ M := by simpa [M] using ENNReal.toReal_mono hc_ne hc_ge
  have hbd : ∀ᵐ x ∂ν, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ≤
      ENNReal.ofReal (M * Real.log M + 1) := by
    filter_upwards [hrn_le] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    set u := (μ.rnDeriv ν x).toReal
    have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
    have huM : u ≤ M := ENNReal.toReal_mono hc_ne hx
    rw [klFun_apply]
    rcases le_or_gt u 1 with hu1 | hu1
    · have : u * Real.log u ≤ 0 := Real.mul_log_nonpos hu0 hu1
      have : 0 ≤ M * Real.log M := mul_nonneg (zero_le_one.trans hM_ge) (Real.log_nonneg hM_ge)
      linarith
    · have hmul : u * Real.log u ≤ M * Real.log M :=
        mul_le_mul huM (Real.log_le_log (zero_lt_one.trans hu1) huM)
          (Real.log_nonneg hu1.le) (zero_le_one.trans hM_ge)
      linarith
  rw [klDiv_eq_lintegral_klFun_of_ac hμν]
  have htop : ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν ≤
      ENNReal.ofReal (M * Real.log M + 1) :=
    (lintegral_mono_ae hbd).trans_eq (by simp)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop

/-- For any finite discrete sensitive attribute $S : \Omega \to \sigma$ and arbitrary measurable
$Y : \Omega \to \gamma$, the mutual information $I_P(S; Y)$ is finite. -/
theorem mutualInfoRV_ne_top_of_fintype {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Finite σ] [MeasurableSingletonClass σ] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → σ} {YHat : Ω → γ} (hS : Measurable S) (hY : Measurable YHat) :
    mutualInfoRV S YHat P ≠ ⊤ := by
  have : Fintype σ := Fintype.ofFinite σ
  rw [mutualInfoRV_eq_sum_klDiv P hS hY]
  refine ENNReal.sum_ne_top.mpr fun s _ ↦ ?_
  by_cases hs0 : P (S ⁻¹' {s}) = 0
  · simp [hs0]
  · exact ENNReal.mul_ne_top (measure_ne_top P _) (klDiv_cond_map_ne_top P hS hY hs0)

/-- Real-valued **finite-partition KL identity** for mutual information:
$(I_P(S; Y)).\mathrm{toReal} = \sum_{s \in \sigma} P(S = s)\,
(D((P_{\cdot \mid S=s})_\# Y \Vert P_\# Y)).\mathrm{toReal}$. -/
theorem toReal_mutualInfoRV_eq_sum_klDiv {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Fintype σ] [MeasurableSingletonClass σ] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → σ} {YHat : Ω → γ} (hS : Measurable S) (hY : Measurable YHat) :
    (mutualInfoRV S YHat P).toReal =
      ∑ s : σ, P.real (S ⁻¹' {s}) * (klDiv ((P[|S ⁻¹' {s}]).map YHat) (P.map YHat)).toReal := by
  rw [mutualInfoRV_eq_sum_klDiv P hS hY, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s _ ↦ by rw [ENNReal.toReal_mul, Measure.real_def]
  · intro s _
    by_cases hs0 : P (S ⁻¹' {s}) = 0
    · simp [hs0]
    · exact ENNReal.mul_ne_top (measure_ne_top P _) (klDiv_cond_map_ne_top P hS hY hs0)

private lemma two_mul_abs_measureReal_sub_le_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) : 2 * |μ.real A - ν.real A| ≤ tvDist μ ν := by
  have h1 : ∀ (ρ₁ ρ₂ : Measure α) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
      2 * ENNReal.ofReal (ρ₁.real A - ρ₂.real A) ≤ etvDist ρ₁ ρ₂ := fun ρ₁ ρ₂ _ _ ↦ by
    rw [etvDist_eq_iSup_sub_add_iSup_sub, two_mul]
    refine add_le_add ?_ ?_
    · rw [ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
      exact le_iSup₂ (f := fun B (_ : MeasurableSet B) ↦ ρ₁ B - ρ₂ B) A hA
    · have hc : ρ₁.real A - ρ₂.real A = ρ₂.real Aᶜ - ρ₁.real Aᶜ := by
        rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA]; ring
      rw [hc, ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
      exact le_iSup₂ (f := fun B (_ : MeasurableSet B) ↦ ρ₂ B - ρ₁ B) Aᶜ hA.compl
  rcases le_total (ν.real A) (μ.real A) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have htr := ENNReal.toReal_mono (etvDist_ne_top μ ν) (h1 μ ν)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (sub_nonneg.2 h)] at htr
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    have htr := ENNReal.toReal_mono (etvDist_ne_top ν μ) (h1 ν μ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (sub_nonneg.2 h),
      etvDist_comm] at htr

private lemma bool_false_preimage_eq_compl {α : Type*} (S : α → Bool) :
    S ⁻¹' {false} = (S ⁻¹' {true})ᶜ := by ext ω; cases S ω <;> simp

private lemma balanced_bool_ennreal_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Bool} (hS : Measurable S) (hbal : P.real (S ⁻¹' {true}) = 1 / 2) (b : Bool) :
    P (S ⁻¹' {b}) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hb : P.real (S ⁻¹' {b}) = 1 / 2 := by
    cases b
    · rw [bool_false_preimage_eq_compl,
        probReal_compl_eq_one_sub (hS (measurableSet_singleton true)), hbal]; norm_num
    · exact hbal
  rw [← ofReal_measureReal (measure_ne_top P _), hb, ← ENNReal.ofReal_coe_nnreal]; norm_num

/-- **Jensen–Shannon identification** for balanced binary sensitive attributes: if
$\mathbb{P}(S = \mathrm{true}) = 1/2$, then
$D_{\mathrm{JS}}((P_{\cdot \mid S=\mathrm{true}})_\# \hat{Y},\;
(P_{\cdot \mid S=\mathrm{false}})_\# \hat{Y}) = I_P(S; \hat{Y})$. -/
theorem jensenShannonDiv_cond_eq_mutualInfoRV {γ : Type*} [MeasurableSpace γ] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Ω → Bool} {YHat : Ω → γ} (hS : Measurable S)
    (hY : Measurable YHat) (hbal : P.real (S ⁻¹' {true}) = 1 / 2) :
    jensenShannonDiv ((P[|S ⁻¹' {true}]).map YHat) ((P[|S ⁻¹' {false}]).map YHat) =
      mutualInfoRV S YHat P := by
  let μ := (P[|S ⁻¹' {true}]).map YHat
  let ν := (P[|S ⁻¹' {false}]).map YHat
  have hmid : (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν = P.map YHat := by
    ext A hA
    have hm (b : Bool) (ρ : Measure γ) : ((2⁻¹ : ℝ≥0) • ρ) A = P (S ⁻¹' {b}) * ρ A := by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, balanced_bool_ennreal_eq P hS hbal b]
    rw [add_apply, hm true μ, hm false ν, Measure.map_apply hY hA,
      Measure.map_apply hY hA, Measure.map_apply hY hA, mul_comm (P _), mul_comm (P _),
      ProbabilityTheory.cond_mul_eq_inter (hS (measurableSet_singleton true)),
      ProbabilityTheory.cond_mul_eq_inter (hS (measurableSet_singleton false)),
      bool_false_preimage_eq_compl]
    have hdisj : Disjoint (S ⁻¹' {true} ∩ YHat ⁻¹' A) ((S ⁻¹' {true})ᶜ ∩ YHat ⁻¹' A) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1 h1.1
    have hunion : (S ⁻¹' {true} ∩ YHat ⁻¹' A) ∪ ((S ⁻¹' {true})ᶜ ∩ YHat ⁻¹' A) = YHat ⁻¹' A := by
      ext ω; by_cases h : ω ∈ S ⁻¹' {true} <;> simp [h]
    rw [← measure_union hdisj (((hS (measurableSet_singleton true)).compl).inter (hY hA)), hunion]
  rw [jensenShannonDiv_def, hmid, mutualInfoRV_eq_sum_klDiv P hS hY, Fintype.sum_bool,
    balanced_bool_ennreal_eq P hS hbal false, balanced_bool_ennreal_eq P hS hbal true, add_comm]

/-- **Sharp balanced-binary Pinsker–Jensen–Shannon bound** on demographic parity: when $S$ is
balanced ($\mathbb{P}(S = \mathrm{true}) = 1/2$) and $\hat{Y} = \mathrm{pred} \circ Z$,
$\mathrm{DP}(\mathrm{pred} \circ Z, S)^2 \le 2 \, I_P(S; Z)$. -/
theorem binaryDemographicParity_sq_le_of_uniform (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Bool} {Z : Ω → 𝒵} {pred : 𝒵 → Bool}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred)
    (hbal : P.real (S ⁻¹' {true}) = 1 / 2) :
    binaryDemographicParity P (pred ∘ Z) S ^ 2 ≤ 2 * (mutualInfoRV S Z P).toReal := by
  let YHat := pred ∘ Z
  have hY : Measurable YHat := hpred.comp hZ
  have ht0 : P (S ⁻¹' {true}) ≠ 0 := by rw [balanced_bool_ennreal_eq P hS hbal true]; simp
  have hf0 : P (S ⁻¹' {false}) ≠ 0 := by rw [balanced_bool_ennreal_eq P hS hbal false]; simp
  have : IsProbabilityMeasure (P[|S ⁻¹' {true}]) := cond_isProbabilityMeasure ht0
  have : IsProbabilityMeasure (P[|S ⁻¹' {false}]) := cond_isProbabilityMeasure hf0
  let μ := (P[|S ⁻¹' {true}]).map YHat
  let ν := (P[|S ⁻¹' {false}]).map YHat
  have hdp : binaryDemographicParity P YHat S = |μ.real {true} - ν.real {true}| := by
    rw [binaryDemographicParity_def, Measure.real_def, Measure.real_def,
      ← Measure.map_apply hY (measurableSet_singleton true),
      ← Measure.map_apply hY (measurableSet_singleton true)]
    rfl
  have htv : 2 * binaryDemographicParity P YHat S ≤ tvDist μ ν :=
    hdp ▸ two_mul_abs_measureReal_sub_le_tvDist μ ν (measurableSet_singleton true)
  have hsq_tv : 4 * binaryDemographicParity P YHat S ^ 2 ≤ tvDist μ ν ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg zero_le_two (binaryDemographicParity_nonneg _ _ _))
      htv 2
    linarith
  have hjs_le : tvDist μ ν ^ 2 ≤ 8 * (jensenShannonDiv μ ν).toReal := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top jensenShannonDiv_ne_top)
      (etvDist_sq_le_eight_mul_jensenShannonDiv (μ := μ) (ν := ν))
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htr
  have hdpi : (mutualInfoRV S YHat P).toReal ≤ (mutualInfoRV S Z P).toReal :=
    ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype P hS hZ)
      (mutualInfoRV_comp_snd_le P hS.aemeasurable hZ.aemeasurable hpred)
  rw [jensenShannonDiv_cond_eq_mutualInfoRV P hS hY hbal] at hjs_le
  linarith

private lemma two_mul_sq_cond_prob_sub_marg_le_klDiv {γ σ : Type*} [MeasurableSpace γ]
    [MeasurableSpace σ] [MeasurableSingletonClass σ] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → σ} {YHat : Ω → γ} (hS : Measurable S) (hY : Measurable YHat)
    {s : σ} (hs0 : P (S ⁻¹' {s}) ≠ 0) {y₁ : γ} (hy₁ : MeasurableSet ({y₁} : Set γ)) :
    2 * ((P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁}) - P.real (YHat ⁻¹' {y₁})) ^ 2 ≤
      (klDiv ((P[|S ⁻¹' {s}]).map YHat) (P.map YHat)).toReal := by
  have : IsProbabilityMeasure (P[|S ⁻¹' {s}]) := cond_isProbabilityMeasure hs0
  have htr := (ENNReal.ofReal_le_iff_le_toReal (klDiv_cond_map_ne_top P hS hY hs0)).1
    (TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := (P[|S ⁻¹' {s}]).map YHat) (ν := P.map YHat) hy₁)
  rwa [Measure.real_def, Measure.real_def, Measure.map_apply hY hy₁,
    Measure.map_apply hY hy₁] at htr

/-- **Multi-group squared disparity bound** via mutual information and Pinsker's inequality:
for finite demographic groups with minimum group mass `pmin > 0` on groups `s, s'`,
$(\mathbb{P}(\mathrm{pred}(Z) = y_1 \mid S = s) -
\mathbb{P}(\mathrm{pred}(Z) = y_1 \mid S = s'))^2 \le I_P(S; Z) / p_{\min}$. -/
theorem sq_cond_prob_sub_le_mutualInfoRV {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Finite σ] [MeasurableSingletonClass σ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → σ} {Z : Ω → 𝒵} {pred : 𝒵 → γ}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred)
    (y₁ : γ) {pmin : ℝ} (hpmin : 0 < pmin) {s s' : σ}
    (hps : pmin ≤ P.real (S ⁻¹' {s})) (hps' : pmin ≤ P.real (S ⁻¹' {s'})) :
    ((P[|S ⁻¹' {s}]).real ((pred ∘ Z) ⁻¹' {y₁}) -
      (P[|S ⁻¹' {s'}]).real ((pred ∘ Z) ⁻¹' {y₁})) ^ 2 ≤
      (mutualInfoRV S Z P).toReal / pmin := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  by_cases hss' : s = s'
  · subst hss'; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact div_nonneg ENNReal.toReal_nonneg hpmin.le
  · let YHat := pred ∘ Z
    have hY : Measurable YHat := hpred.comp hZ
    have hne0 : ∀ t : σ, pmin ≤ P.real (S ⁻¹' {t}) → P (S ⁻¹' {t}) ≠ 0 := fun t ht h0 ↦ by
      have hr0 : P.real (S ⁻¹' {t}) = 0 := by rw [Measure.real_def, h0]; simp
      linarith
    let a := (P[|S ⁻¹' {s}]).real (YHat ⁻¹' {y₁})
    let b := (P[|S ⁻¹' {s'}]).real (YHat ⁻¹' {y₁})
    let c := P.real (YHat ⁻¹' {y₁})
    have hsq : (a - b) ^ 2 ≤ 2 * (a - c) ^ 2 + 2 * (b - c) ^ 2 := by
      have : 0 ≤ ((a - c) + (b - c)) ^ 2 := sq_nonneg _; linarith
    have hpa := two_mul_sq_cond_prob_sub_marg_le_klDiv P hS hY (hne0 s hps)
      (measurableSet_singleton y₁)
    have hpb := two_mul_sq_cond_prob_sub_marg_le_klDiv P hS hY (hne0 s' hps')
      (measurableSet_singleton y₁)
    let D := fun t : σ ↦ (klDiv ((P[|S ⁻¹' {t}]).map YHat) (P.map YHat)).toReal
    have hpair_le : P.real (S ⁻¹' {s}) * D s + P.real (S ⁻¹' {s'}) * D s' ≤
        ∑ t : σ, P.real (S ⁻¹' {t}) * D t := by
      let F : Finset σ := {s, s'}
      have hle : ∑ t ∈ F, P.real (S ⁻¹' {t}) * D t ≤ ∑ t : σ, P.real (S ⁻¹' {t}) * D t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          fun t _ _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
      rwa [Finset.sum_pair hss'] at hle
    have hmi_eq : ∑ t : σ, P.real (S ⁻¹' {t}) * D t = (mutualInfoRV S YHat P).toReal :=
      (toReal_mutualInfoRV_eq_sum_klDiv P hS hY).symm
    have hdpi : (mutualInfoRV S YHat P).toReal ≤ (mutualInfoRV S Z P).toReal :=
      ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype P hS hZ)
        (mutualInfoRV_comp_snd_le P hS.aemeasurable hZ.aemeasurable hpred)
    have hpmin_mul : pmin * (D s + D s') ≤
        P.real (S ⁻¹' {s}) * D s + P.real (S ⁻¹' {s'}) * D s' := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hps ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_right hps' ENNReal.toReal_nonneg)
    have hDs_le : D s + D s' ≤ (mutualInfoRV S Z P).toReal / pmin :=
      (le_div_iff₀ hpmin).2 (by rw [mul_comm]; exact hpmin_mul.trans (hpair_le.trans
        (hmi_eq ▸ hdpi)))
    exact hsq.trans ((add_le_add hpa hpb).trans hDs_le)

/-- **Pairwise Pinsker–MI demographic parity bound**:
$|\mathbb{P}(\mathrm{pred}(Z) = y_1 \mid S = s) -
\mathbb{P}(\mathrm{pred}(Z) = y_1 \mid S = s')| \le \sqrt{I_P(S; Z) / p_{\min}}$
(which is also at most $\sqrt{2 I_P(S; Z) / p_{\min}}$). -/
theorem abs_cond_prob_sub_le_of_mutualInfoRV {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Finite σ] [MeasurableSingletonClass σ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → σ} {Z : Ω → 𝒵} {pred : 𝒵 → γ}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred)
    (y₁ : γ) {pmin : ℝ} (hpmin : 0 < pmin) {s s' : σ}
    (hps : pmin ≤ P.real (S ⁻¹' {s})) (hps' : pmin ≤ P.real (S ⁻¹' {s'})) :
    |((P[|S ⁻¹' {s}]).real ((pred ∘ Z) ⁻¹' {y₁})) -
      ((P[|S ⁻¹' {s'}]).real ((pred ∘ Z) ⁻¹' {y₁}))| ≤ √((mutualInfoRV S Z P).toReal / pmin) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_cond_prob_sub_le_mutualInfoRV P hS hZ hpred y₁ hpmin hps hps')

/-- **Multi-group Pinsker–MI demographic parity bound**: if every demographic group $s \in \sigma$
has probability at least $p_{\min} > 0$, then
$\mathrm{DP}(\mathrm{pred} \circ Z, S; y_1) \le \sqrt{I_P(S; Z) / p_{\min}}$. -/
theorem demographicParity_le_of_mutualInfoRV {γ σ : Type*} [MeasurableSpace γ] [MeasurableSpace σ]
    [Finite σ] [MeasurableSingletonClass σ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → σ} {Z : Ω → 𝒵} {pred : 𝒵 → γ}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred)
    (y₁ : γ) {pmin : ℝ} (hpmin : 0 < pmin) (hp : ∀ s : σ, pmin ≤ P.real (S ⁻¹' {s})) :
    demographicParity P (pred ∘ Z) S y₁ ≤ √((mutualInfoRV S Z P).toReal / pmin) := by
  rw [demographicParity_def]
  rcases isEmpty_or_nonempty σ with _ | _
  · rw [iSup_of_empty', Real.sSup_empty]
    exact Real.sqrt_nonneg _
  · exact ciSup_le fun s ↦ ciSup_le fun s' ↦
      abs_cond_prob_sub_le_of_mutualInfoRV P hS hZ hpred y₁ hpmin (hp s) (hp s')

/-- **Zero mutual information implies zero demographic parity**: if every group $s \in \sigma$ has
positive probability and $I_P(S; Z) = 0$ (equivalently $S \perp\!\!\!\perp_P Z$), then any
measurable downstream predictor $\mathrm{pred} \circ Z$ achieves exact demographic parity `0`. -/
theorem demographicParity_eq_zero_of_mutualInfoRV_eq_zero {γ σ : Type*} [MeasurableSpace γ]
    [MeasurableSpace σ] [MeasurableSingletonClass σ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → σ} {Z : Ω → 𝒵} {pred : 𝒵 → γ}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred) (y₁ : γ)
    (hpos : ∀ s : σ, 0 < P.real (S ⁻¹' {s})) (hmi : mutualInfoRV S Z P = 0) :
    demographicParity P (pred ∘ Z) S y₁ = 0 := by
  have hind : S ⟂ᵢ[P] Z :=
    (mutualInfoRV_eq_zero_iff_indepFun hS.aemeasurable hZ.aemeasurable).1 hmi
  have hind_pred : S ⟂ᵢ[P] (pred ∘ Z) := hind.comp measurable_id hpred
  have hcond (s : σ) :
      (P[|S ⁻¹' {s}]).real ((pred ∘ Z) ⁻¹' {y₁}) = P.real ((pred ∘ Z) ⁻¹' {y₁}) := by
    have hs0 : P (S ⁻¹' {s}) ≠ 0 := fun h0 ↦
      (hpos s).ne' (by rw [Measure.real_def, h0]; simp)
    have hmul : P (S ⁻¹' {s} ∩ (pred ∘ Z) ⁻¹' {y₁}) =
        P (S ⁻¹' {s}) * P ((pred ∘ Z) ⁻¹' {y₁}) :=
      hind_pred.measure_inter_preimage_eq_mul {s} {y₁}
        (measurableSet_singleton s) (measurableSet_singleton y₁)
    rw [Measure.real_def, ProbabilityTheory.cond_apply (hS (measurableSet_singleton s)), hmul,
      ← mul_assoc, ENNReal.inv_mul_cancel hs0 (measure_ne_top P _), one_mul, Measure.real_def]
  rw [demographicParity_def]
  refine le_antisymm ?_ (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  rcases isEmpty_or_nonempty σ with _ | _
  · simp
  · exact ciSup_le fun s ↦ ciSup_le fun s' ↦ by rw [hcond s, hcond s', sub_self, abs_zero]

/-- Independence corollary: if $S \perp\!\!\!\perp_P Z$ and all groups have positive probability,
then `demographicParity P (pred ∘ Z) S y₁ = 0`. -/
theorem demographicParity_eq_zero_of_indepFun {γ σ : Type*} [MeasurableSpace γ]
    [MeasurableSpace σ] [MeasurableSingletonClass σ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → σ} {Z : Ω → 𝒵} {pred : 𝒵 → γ}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred) (y₁ : γ)
    (hpos : ∀ s : σ, 0 < P.real (S ⁻¹' {s})) (hind : S ⟂ᵢ[P] Z) :
    demographicParity P (pred ∘ Z) S y₁ = 0 :=
  demographicParity_eq_zero_of_mutualInfoRV_eq_zero P hS hZ hpred y₁ hpos
    ((mutualInfoRV_eq_zero_iff_indepFun hS.aemeasurable hZ.aemeasurable).2 hind)

/-- Fair in-processing training objective
$\mathcal{L} = \mathbb{E}_P[\mathrm{loss}(\mathrm{pred}(\mathrm{enc}(X)), Y)] +
\lambda I_P(S; \mathrm{enc}(X))$. -/
noncomputable def fairInProcessingObj {γ σ 𝒳 τ : Type*} [MeasurableSpace σ] (P : Measure Ω)
    (loss : γ → τ → ℝ) (pred : 𝒵 → γ) (enc : 𝒳 → 𝒵)
    (X : Ω → 𝒳) (Y : Ω → τ) (S : Ω → σ) (lam : ℝ) : ℝ :=
  (∫ ω, loss (pred (enc (X ω))) (Y ω) ∂P) + lam * (mutualInfoRV S (enc ∘ X) P).toReal

/-- Definitional unfolding of `fairInProcessingObj`. -/
theorem fairInProcessingObj_def {γ σ 𝒳 τ : Type*} [MeasurableSpace σ] (P : Measure Ω)
    (loss : γ → τ → ℝ) (pred : 𝒵 → γ) (enc : 𝒳 → 𝒵)
    (X : Ω → 𝒳) (Y : Ω → τ) (S : Ω → σ) (lam : ℝ) :
    fairInProcessingObj P loss pred enc X Y S lam =
      (∫ ω, loss (pred (enc (X ω))) (Y ω) ∂P) + lam * (mutualInfoRV S (enc ∘ X) P).toReal :=
  (rfl)

/-- Pointwise evaluation of `fairInProcessingObj`. -/
@[simp, grind =]
theorem fairInProcessingObj_apply {γ σ 𝒳 τ : Type*} [MeasurableSpace σ] (P : Measure Ω)
    (loss : γ → τ → ℝ) (pred : 𝒵 → γ) (enc : 𝒳 → 𝒵)
    (X : Ω → 𝒳) (Y : Ω → τ) (S : Ω → σ) (lam : ℝ) :
    fairInProcessingObj P loss pred enc X Y S lam =
      (∫ ω, loss (pred (enc (X ω))) (Y ω) ∂P) + lam * (mutualInfoRV S (enc ∘ X) P).toReal :=
  (rfl)

/-- `FLO` surrogate for the fair in-processing objective, replacing $I_P(S; \mathrm{enc}(X))$
with `floLowerBound` on the joint law of $(S, \mathrm{enc}(X))$. -/
noncomputable def fairInProcessingFLO {γ σ 𝒳 τ : Type*} [MeasurableSpace σ] (P : Measure Ω)
    (loss : γ → τ → ℝ) (pred : 𝒵 → γ) (enc : 𝒳 → 𝒵)
    (X : Ω → 𝒳) (Y : Ω → τ) (S : Ω → σ) (lam : ℝ) (g u : σ → 𝒵 → ℝ) : ℝ :=
  (∫ ω, loss (pred (enc (X ω))) (Y ω) ∂P) +
    lam * floLowerBound (P.map fun ω ↦ (S ω, enc (X ω))) g u

/-- Definitional unfolding of `fairInProcessingFLO`. -/
theorem fairInProcessingFLO_def {γ σ 𝒳 τ : Type*} [MeasurableSpace σ] (P : Measure Ω)
    (loss : γ → τ → ℝ) (pred : 𝒵 → γ) (enc : 𝒳 → 𝒵)
    (X : Ω → 𝒳) (Y : Ω → τ) (S : Ω → σ) (lam : ℝ) (g u : σ → 𝒵 → ℝ) :
    fairInProcessingFLO P loss pred enc X Y S lam g u =
      (∫ ω, loss (pred (enc (X ω))) (Y ω) ∂P) +
        lam * floLowerBound (P.map fun ω ↦ (S ω, enc (X ω))) g u := (rfl)

/-- Pointwise evaluation of `fairInProcessingFLO`. -/
@[simp, grind =]
theorem fairInProcessingFLO_apply {γ σ 𝒳 τ : Type*} [MeasurableSpace σ] (P : Measure Ω)
    (loss : γ → τ → ℝ) (pred : 𝒵 → γ) (enc : 𝒳 → 𝒵)
    (X : Ω → 𝒳) (Y : Ω → τ) (S : Ω → σ) (lam : ℝ) (g u : σ → 𝒵 → ℝ) :
    fairInProcessingFLO P loss pred enc X Y S lam g u =
      (∫ ω, loss (pred (enc (X ω))) (Y ω) ∂P) +
        lam * floLowerBound (P.map fun ω ↦ (S ω, enc (X ω))) g u := (rfl)

/-- For $\lambda \ge 0$, the `FLO` fair in-processing surrogate lower-bounds
`fairInProcessingObj`. -/
theorem fairInProcessingFLO_le_fairInProcessingObj {γ σ 𝒳 τ : Type*} [MeasurableSpace σ]
    (P : Measure Ω) [IsProbabilityMeasure P] (loss : γ → τ → ℝ) (pred : 𝒵 → γ) (enc : 𝒳 → 𝒵)
    (X : Ω → 𝒳) (Y : Ω → τ) (S : Ω → σ) {lam : ℝ} (hlam : 0 ≤ lam) (g u : σ → 𝒵 → ℝ)
    (hg : Measurable (Function.uncurry g))
    (huInt : Integrable (fun z : σ × 𝒵 ↦ u z.1 z.2 +
      Real.exp (-u z.1 z.2) * contrastNormalizer (P.map fun ω ↦ (S ω, enc (X ω))).snd g z.1 z.2)
      (P.map fun ω ↦ (S ω, enc (X ω))))
    (hgInt : Integrable (fun z : σ × 𝒵 ↦ g z.1 z.2) (P.map fun ω ↦ (S ω, enc (X ω))))
    (hExpInt : ∀ s, Integrable (fun z' ↦ Real.exp (g s z'))
      (P.map fun ω ↦ (S ω, enc (X ω))).snd)
    (hLogInt : Integrable (fun s : σ ↦
      Real.log (∫ z', Real.exp (g s z') ∂(P.map fun ω ↦ (S ω, enc (X ω))).snd))
      (P.map fun ω ↦ (S ω, enc (X ω))).fst)
    (hfin : mutualInfoRV S (enc ∘ X) P ≠ ⊤) :
    fairInProcessingFLO P loss pred enc X Y S lam g u ≤
      fairInProcessingObj P loss pred enc X Y S lam := by
  let ρ := P.map fun ω ↦ (S ω, enc (X ω))
  have hle : floLowerBound ρ g u ≤ (mutualInfoRV S (enc ∘ X) P).toReal := by
    rw [mutualInfoRV_def] at hfin ⊢
    exact floLowerBound_le_toReal_mutualInfo ρ g u hg huInt hgInt hExpInt hLogInt hfin
  rw [fairInProcessingFLO_def, fairInProcessingObj_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hle hlam) _

/-- **Demographic parity control via `FLO` gap**: whenever critics $(g, u)$ approximate
$I_P(S; Z)$ from below within gap $\varepsilon$, any measurable predictor $\mathrm{pred} \circ Z$
satisfies $\mathrm{DP}(\mathrm{pred} \circ Z, S; y_1) \le
\sqrt{(\mathrm{floLowerBound}(\rho, g, u) + \varepsilon) / p_{\min}}$. -/
theorem demographicParity_le_of_floLowerBound_gap {γ σ : Type*} [MeasurableSpace γ]
    [MeasurableSpace σ] [Finite σ] [MeasurableSingletonClass σ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → σ} {Z : Ω → 𝒵} {pred : 𝒵 → γ}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred)
    (y₁ : γ) {pmin : ℝ} (hpmin : 0 < pmin) (hp : ∀ s : σ, pmin ≤ P.real (S ⁻¹' {s}))
    (g u : σ → 𝒵 → ℝ) {ε : ℝ}
    (hgap : (mutualInfoRV S Z P).toReal ≤ floLowerBound (P.map fun ω ↦ (S ω, Z ω)) g u + ε) :
    demographicParity P (pred ∘ Z) S y₁ ≤
      √((floLowerBound (P.map fun ω ↦ (S ω, Z ω)) g u + ε) / pmin) :=
  (demographicParity_le_of_mutualInfoRV P hS hZ hpred y₁ hpmin hp).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hgap hpmin.le))

/-- **Balanced binary demographic parity control via `FLO` gap**: for balanced binary $S$ and
critics $(g, u)$ within gap $\varepsilon$ of $I_P(S; Z)$,
$\mathrm{DP}(\mathrm{pred} \circ Z, S)^2 \le 2 (\mathrm{floLowerBound}(\rho, g, u) +
\varepsilon)$. -/
theorem binaryDemographicParity_sq_le_of_floLowerBound_gap (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Ω → Bool} {Z : Ω → 𝒵} {pred : 𝒵 → Bool}
    (hS : Measurable S) (hZ : Measurable Z) (hpred : Measurable pred)
    (hbal : P.real (S ⁻¹' {true}) = 1 / 2) (g u : Bool → 𝒵 → ℝ) {ε : ℝ}
    (hgap : (mutualInfoRV S Z P).toReal ≤ floLowerBound (P.map fun ω ↦ (S ω, Z ω)) g u + ε) :
    binaryDemographicParity P (pred ∘ Z) S ^ 2 ≤
      2 * (floLowerBound (P.map fun ω ↦ (S ω, Z ω)) g u + ε) :=
  (binaryDemographicParity_sq_le_of_uniform P hS hZ hpred hbal).trans (by linarith)

/-- Exact variational attainment of `mutualInfoRV S Z P` as the supremum of `FLO` over bounded
measurable critics. -/
theorem iSup_floLowerBound_eq_mutualInfoRV {σ : Type*} [MeasurableSpace σ]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → σ) (Z : Ω → 𝒵) :
    (⨆ (g : σ → 𝒵 → ℝ) (_ : Measurable (Function.uncurry g)) (_ : ∃ C, ∀ s z, |g s z| ≤ C)
       (u : σ → 𝒵 → ℝ) (_ : Measurable (Function.uncurry u)) (_ : ∃ D, ∀ s z, |u s z| ≤ D),
       ENNReal.ofReal (floLowerBound (P.map fun ω ↦ (S ω, Z ω)) g u)) = mutualInfoRV S Z P := by
  rw [mutualInfoRV_def]; exact iSup_floLowerBound_eq_mutualInfo _

end DemographicParityBounds

section FairVIB

variable {𝒳 𝒵 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Pointwise Fair Variational Information Bottleneck (`VIB`) / `ELBO` objective
$\mathbb{E}_{Z \sim q(z \mid x)}[\log p(y \mid Z)] -
\beta\, \mathrm{KL}(q(z \mid x) \Vert p(z))$. -/
noncomputable def vibPointwiseELBO (logDec : 𝒵 → 𝒴 → ℝ) (q : Kernel 𝒳 𝒵)
    (pZ : Measure 𝒵) (β : ℝ) (x : 𝒳) (y : 𝒴) : ℝ :=
  (∫ z, logDec z y ∂(q x)) - β * (klDiv (q x) pZ).toReal

/-- Definitional unfolding of `vibPointwiseELBO`. -/
theorem vibPointwiseELBO_def (logDec : 𝒵 → 𝒴 → ℝ) (q : Kernel 𝒳 𝒵)
    (pZ : Measure 𝒵) (β : ℝ) (x : 𝒳) (y : 𝒴) :
    vibPointwiseELBO logDec q pZ β x y =
      (∫ z, logDec z y ∂(q x)) - β * (klDiv (q x) pZ).toReal := (rfl)

/-- Pointwise evaluation of `vibPointwiseELBO`. -/
@[simp, grind =]
theorem vibPointwiseELBO_apply (logDec : 𝒵 → 𝒴 → ℝ) (q : Kernel 𝒳 𝒵)
    (pZ : Measure 𝒵) (β : ℝ) (x : 𝒳) (y : 𝒴) :
    vibPointwiseELBO logDec q pZ β x y =
      (∫ z, logDec z y ∂(q x)) - β * (klDiv (q x) pZ).toReal := (rfl)

/-- Population Fair `VIB` objective averaging `vibPointwiseELBO` over the joint data law
`ρXY : Measure (𝒳 × 𝒴)`. -/
noncomputable def vibObjective [MeasurableSpace 𝒴] (ρXY : Measure (𝒳 × 𝒴))
    (logDec : 𝒵 → 𝒴 → ℝ) (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (β : ℝ) : ℝ :=
  ∫ p : 𝒳 × 𝒴, vibPointwiseELBO logDec q pZ β p.1 p.2 ∂ρXY

/-- Definitional unfolding of `vibObjective` in terms of `vibPointwiseELBO`. -/
theorem vibObjective_def [MeasurableSpace 𝒴] (ρXY : Measure (𝒳 × 𝒴))
    (logDec : 𝒵 → 𝒴 → ℝ) (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (β : ℝ) :
    vibObjective ρXY logDec q pZ β =
      ∫ p : 𝒳 × 𝒴, vibPointwiseELBO logDec q pZ β p.1 p.2 ∂ρXY := (rfl)

/-- Evaluation of `vibObjective` expanding `vibPointwiseELBO`. -/
@[simp, grind =]
theorem vibObjective_apply [MeasurableSpace 𝒴] (ρXY : Measure (𝒳 × 𝒴))
    (logDec : 𝒵 → 𝒴 → ℝ) (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (β : ℝ) :
    vibObjective ρXY logDec q pZ β =
      ∫ p : 𝒳 × 𝒴, ((∫ z, logDec z p.2 ∂(q p.1)) - β * (klDiv (q p.1) pZ).toReal) ∂ρXY :=
  (rfl)

/-- Decomposition of `vibObjective` into expected decoder log-likelihood minus $\beta$ times the
marginalized prior-KL bottleneck. -/
theorem vibObjective_eq_sub [MeasurableSpace 𝒴] (ρXY : Measure (𝒳 × 𝒴))
    (logDec : 𝒵 → 𝒴 → ℝ) (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (β : ℝ)
    (hDec : Integrable (fun p : 𝒳 × 𝒴 ↦ ∫ z, logDec z p.2 ∂(q p.1)) ρXY)
    (hKL : Integrable (fun x : 𝒳 ↦ (klDiv (q x) pZ).toReal) ρXY.fst) :
    vibObjective ρXY logDec q pZ β =
      (∫ p : 𝒳 × 𝒴, (∫ z, logDec z p.2 ∂(q p.1)) ∂ρXY) -
        β * ∫ x : 𝒳, (klDiv (q x) pZ).toReal ∂ρXY.fst := by
  have hKL_prod : Integrable (fun p : 𝒳 × 𝒴 ↦ (klDiv (q p.1) pZ).toReal) ρXY :=
    (integrable_map_measure hKL.aestronglyMeasurable measurable_fst.aemeasurable).1 hKL
  rw [vibObjective_apply, integral_sub hDec (hKL_prod.const_mul β), integral_const_mul,
    ← integral_map measurable_fst.aemeasurable hKL.aestronglyMeasurable]
  rfl

/-- Standard joint `ELBO` retaining the covariate reconstruction term
$\mathbb{E}_{Z \sim q(z \mid x)}[\log p(x \mid Z)]$. -/
noncomputable def standardELBO (logLikY : 𝒵 → 𝒴 → ℝ) (logLikX : 𝒵 → 𝒳 → ℝ)
    (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (x : 𝒳) (y : 𝒴) : ℝ :=
  (∫ z, logLikY z y ∂(q x)) + (∫ z, logLikX z x ∂(q x)) - (klDiv (q x) pZ).toReal

/-- Definitional unfolding of `standardELBO`. -/
theorem standardELBO_def (logLikY : 𝒵 → 𝒴 → ℝ) (logLikX : 𝒵 → 𝒳 → ℝ)
    (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (x : 𝒳) (y : 𝒴) :
    standardELBO logLikY logLikX q pZ x y =
      (∫ z, logLikY z y ∂(q x)) + (∫ z, logLikX z x ∂(q x)) - (klDiv (q x) pZ).toReal := (rfl)

/-- Pointwise evaluation of `standardELBO`. -/
@[simp, grind =]
theorem standardELBO_apply (logLikY : 𝒵 → 𝒴 → ℝ) (logLikX : 𝒵 → 𝒳 → ℝ)
    (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (x : 𝒳) (y : 𝒴) :
    standardELBO logLikY logLikX q pZ x y =
      (∫ z, logLikY z y ∂(q x)) + (∫ z, logLikX z x ∂(q x)) - (klDiv (q x) pZ).toReal := (rfl)

/-- `standardELBO` decomposes into the $\beta = 1$ `VIB` objective plus the dropped covariate
reconstruction term. -/
theorem standardELBO_eq_vibPointwiseELBO_add (logLikY : 𝒵 → 𝒴 → ℝ) (logLikX : 𝒵 → 𝒳 → ℝ)
    (q : Kernel 𝒳 𝒵) (pZ : Measure 𝒵) (x : 𝒳) (y : 𝒴) :
    standardELBO logLikY logLikX q pZ x y =
      vibPointwiseELBO logLikY q pZ 1 x y + ∫ z, logLikX z x ∂(q x) := by
  rw [standardELBO_def, vibPointwiseELBO_def, one_mul]; ring

/-- **VIB KL-prior bottleneck bound (extended)**: for any covariate probability measure `ρX`,
Markov encoder kernel `q : Kernel 𝒳 𝒵`, and prior probability measure `pZ`,
$I(\rho_X \otimes_m q) \le \int^- D(q(x) \Vert p_Z) \, \mathrm{d}\rho_X(x)$. -/
theorem mutualInfo_compProd_le_lintegral_klDiv
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒵]
    (ρX : Measure 𝒳) [IsProbabilityMeasure ρX] (q : Kernel 𝒳 𝒵) [IsMarkovKernel q]
    (pZ : Measure 𝒵) [IsProbabilityMeasure pZ] :
    mutualInfo (ρX ⊗ₘ q) ≤ ∫⁻ x, klDiv (q x) pZ ∂ρX := by
  calc mutualInfo (ρX ⊗ₘ q)
      ≤ klDiv (ρX ⊗ₘ q) ((ρX ⊗ₘ q).fst.prod pZ) := mutualInfo_le_klDiv_fst_prod (ρX ⊗ₘ q) pZ
    _ = klDiv (ρX ⊗ₘ q) (ρX ⊗ₘ Kernel.const 𝒳 pZ) := by
        rw [Measure.fst_compProd, Measure.compProd_const]
    _ = ∫⁻ x, klDiv (q x) pZ ∂ρX := by
        rw [TauCeti.klDiv_compProd_right]; simp only [Kernel.const_apply]

/-- **VIB KL-prior bottleneck bound (real-valued)**: when $D(q(x) \Vert p_Z) < \infty$
$\rho_X$-a.e. and is integrable,
$(I(\rho_X \otimes_m q)).\mathrm{toReal} \le \int D(q(x) \Vert p_Z).\mathrm{toReal} \,
\mathrm{d}\rho_X(x)$. -/
theorem toReal_mutualInfo_compProd_le_integral_klDiv
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒵]
    (ρX : Measure 𝒳) [IsProbabilityMeasure ρX] (q : Kernel 𝒳 𝒵) [IsMarkovKernel q]
    (pZ : Measure 𝒵) [IsProbabilityMeasure pZ] (hAE : ∀ᵐ x ∂ρX, klDiv (q x) pZ ≠ ⊤)
    (hKL : Integrable (fun x : 𝒳 ↦ (klDiv (q x) pZ).toReal) ρX) :
    (mutualInfo (ρX ⊗ₘ q)).toReal ≤ ∫ x : 𝒳, (klDiv (q x) pZ).toReal ∂ρX := by
  have hofReal : (∫⁻ x, klDiv (q x) pZ ∂ρX) =
      ENNReal.ofReal (∫ x : 𝒳, (klDiv (q x) pZ).toReal ∂ρX) := by
    rw [ofReal_integral_eq_lintegral_ofReal hKL (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hAE.mono fun x hx ↦ (ENNReal.ofReal_toReal hx).symm)
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    ((mutualInfo_compProd_le_lintegral_klDiv ρX q pZ).trans_eq hofReal)

/-- **VIB bottleneck upper bound**: for $\beta \ge 0$, `vibObjective` is bounded above by the
expected decoder log-likelihood penalized by $\beta \, I(\rho_X \otimes_m q)$. -/
theorem vibObjective_le_sub_mutualInfo [MeasurableSpace 𝒴]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒵]
    (ρXY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ρXY] (logDec : 𝒵 → 𝒴 → ℝ)
    (q : Kernel 𝒳 𝒵) [IsMarkovKernel q] (pZ : Measure 𝒵) [IsProbabilityMeasure pZ]
    {β : ℝ} (hβ : 0 ≤ β)
    (hDec : Integrable (fun p : 𝒳 × 𝒴 ↦ ∫ z, logDec z p.2 ∂(q p.1)) ρXY)
    (hAE : ∀ᵐ x ∂ρXY.fst, klDiv (q x) pZ ≠ ⊤)
    (hKL : Integrable (fun x : 𝒳 ↦ (klDiv (q x) pZ).toReal) ρXY.fst) :
    vibObjective ρXY logDec q pZ β ≤
      (∫ p : 𝒳 × 𝒴, (∫ z, logDec z p.2 ∂(q p.1)) ∂ρXY) -
        β * (mutualInfo (ρXY.fst ⊗ₘ q)).toReal := by
  rw [vibObjective_eq_sub ρXY logDec q pZ β hDec hKL]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (toReal_mutualInfo_compProd_le_integral_klDiv ρXY.fst q pZ hAE hKL) hβ) _

/-- **Downstream sensitive-attribute bottleneck**: pushing $(X, Z) \sim \rho_X \otimes_m q$
through a sensitive attribute $S : \mathcal{X} \to \sigma$ and downstream predictor
$\hat{Y} : \mathcal{Z} \to \gamma$ yields
$I_{\rho_X \otimes_m q}(S \circ \mathrm{fst}; \hat{Y} \circ \mathrm{snd}) \le
\int^- D(q(x) \Vert p_Z) \, \mathrm{d}\rho_X(x)$. -/
theorem mutualInfoRV_compProd_le_lintegral_klDiv
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒵] {σ γ : Type*}
    [MeasurableSpace σ] [MeasurableSpace γ]
    (ρX : Measure 𝒳) [IsProbabilityMeasure ρX] (q : Kernel 𝒳 𝒵) [IsMarkovKernel q]
    (pZ : Measure 𝒵) [IsProbabilityMeasure pZ]
    {S : 𝒳 → σ} {YHat : 𝒵 → γ} (hS : Measurable S) (hY : Measurable YHat) :
    mutualInfoRV (S ∘ Prod.fst) (YHat ∘ Prod.snd) (ρX ⊗ₘ q) ≤ ∫⁻ x, klDiv (q x) pZ ∂ρX := by
  rw [mutualInfoRV_def]
  change mutualInfo ((ρX ⊗ₘ q).map (Prod.map S YHat)) ≤ _
  exact (mutualInfo_map_prodMap_le (ρX ⊗ₘ q) hS hY).trans
    (mutualInfo_compProd_le_lintegral_klDiv ρX q pZ)

/-- **VIB demographic parity control**: under $(X, Z) \sim \rho_X \otimes_m q$, the marginalized
prior-KL bottleneck $\int D(q(x) \Vert p_Z) \, \mathrm{d}\rho_X(x)$ directly bounds demographic
parity of any downstream predictor $\mathrm{pred}(Z)$ with respect to sensitive attribute $S(X)$.
-/
theorem demographicParity_le_of_vib_klDiv [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒵]
    {σ γ : Type*} [MeasurableSpace σ] [MeasurableSpace γ] [Finite σ]
    [MeasurableSingletonClass σ] [MeasurableSingletonClass γ]
    (ρX : Measure 𝒳) [IsProbabilityMeasure ρX] (q : Kernel 𝒳 𝒵) [IsMarkovKernel q]
    (pZ : Measure 𝒵) [IsProbabilityMeasure pZ] {S : 𝒳 → σ} {pred : 𝒵 → γ}
    (hS : Measurable S) (hpred : Measurable pred) (y₁ : γ) {pmin : ℝ} (hpmin : 0 < pmin)
    (hp : ∀ s : σ, pmin ≤ ρX.real (S ⁻¹' {s})) (hAE : ∀ᵐ x ∂ρX, klDiv (q x) pZ ≠ ⊤)
    (hKL : Integrable (fun x : 𝒳 ↦ (klDiv (q x) pZ).toReal) ρX) :
    demographicParity (ρX ⊗ₘ q) (pred ∘ Prod.snd) (S ∘ Prod.fst) y₁ ≤
      √((∫ x : 𝒳, (klDiv (q x) pZ).toReal ∂ρX) / pmin) := by
  have hp' (s : σ) : pmin ≤ (ρX ⊗ₘ q).real ((S ∘ Prod.fst) ⁻¹' {s}) := by
    rw [Measure.real_def, show (S ∘ Prod.fst) ⁻¹' {s} = Prod.fst ⁻¹' (S ⁻¹' {s}) from rfl,
      ← Measure.fst_apply (hS (measurableSet_singleton s)), Measure.fst_compProd]
    exact hp s
  have hofReal : (∫⁻ x, klDiv (q x) pZ ∂ρX) =
      ENNReal.ofReal (∫ x : 𝒳, (klDiv (q x) pZ).toReal ∂ρX) := by
    rw [ofReal_integral_eq_lintegral_ofReal hKL (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hAE.mono fun x hx ↦ (ENNReal.ofReal_toReal hx).symm)
  have hmi_le : (mutualInfoRV (S ∘ Prod.fst) Prod.snd (ρX ⊗ₘ q)).toReal ≤
      ∫ x : 𝒳, (klDiv (q x) pZ).toReal ∂ρX :=
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      ((mutualInfoRV_compProd_le_lintegral_klDiv ρX q pZ hS measurable_id).trans_eq hofReal)
  exact (demographicParity_le_of_mutualInfoRV (ρX ⊗ₘ q) (hS.comp measurable_fst) measurable_snd
    hpred y₁ hpmin hp').trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmi_le hpmin.le))

end FairVIB

section ERMIComparison

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Exponential Rényi Mutual Information** (`ERMI`):
$\mathrm{ERMI}(\rho) = 1 + \chi^2(\rho \Vert \rho_1 \otimes \rho_2) =
\mathbb{E}_\rho\bigl[\frac{d\rho}{d(\rho_1 \otimes \rho_2)}\bigr]$. -/
noncomputable def ermi (ρ : Measure (α × β)) : ℝ≥0∞ :=
  1 + chiSqDiv ρ (ρ.fst.prod ρ.snd)

/-- Definitional unfolding of `ermi`. -/
theorem ermi_def (ρ : Measure (α × β)) :
    ermi ρ = 1 + chiSqDiv ρ (ρ.fst.prod ρ.snd) := (rfl)

/-- Pointwise evaluation of `ermi`. -/
@[simp, grind =]
theorem ermi_apply (ρ : Measure (α × β)) :
    ermi ρ = 1 + chiSqDiv ρ (ρ.fst.prod ρ.snd) := (rfl)

/-- Identification of `ermi` with the order-$2$ Hellinger integral
$H_2(\rho \Vert \rho_1 \otimes \rho_2)$. -/
theorem ermi_eq_hellingerIntegral_two (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    ermi ρ = hellingerIntegral 2 ρ (ρ.fst.prod ρ.snd) := by
  rw [ermi_def, add_comm, hellingerIntegral_two_eq_chiSqDiv_add_one]

/-- When $\rho \ll \rho_1 \otimes \rho_2$, `ermi ρ` equals the $\rho$-expectation of the density
ratio $\frac{d\rho}{d(\rho_1 \otimes \rho_2)}$. -/
theorem ermi_eq_lintegral_rnDeriv (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hac : ρ ≪ ρ.fst.prod ρ.snd) :
    ermi ρ = ∫⁻ z, ρ.rnDeriv (ρ.fst.prod ρ.snd) z ∂ρ := by
  let ν := ρ.fst.prod ρ.snd
  rw [ermi_eq_hellingerIntegral_two, hellingerIntegral_of_one_lt_of_ac one_lt_two hac]
  calc ∫⁻ z, ρ.rnDeriv ν z ^ (2 : ℝ) ∂ν
      = ∫⁻ z, ρ.rnDeriv ν z * ρ.rnDeriv ν z ∂ν :=
        lintegral_congr fun z ↦ by rw [ENNReal.rpow_two, sq]
    _ = ∫⁻ z, ρ.rnDeriv ν z ∂(ν.withDensity (ρ.rnDeriv ν)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (ρ.measurable_rnDeriv ν)
          (ρ.measurable_rnDeriv ν)]
        exact lintegral_congr fun z ↦ mul_comm _ _
    _ = ∫⁻ z, ρ.rnDeriv ν z ∂ρ := by rw [Measure.withDensity_rnDeriv_eq ρ ν hac]

/-- For a probability measure $\rho$, `ermi ρ = 1` if and only if $\rho = \rho_1 \otimes \rho_2$.
-/
@[grind =]
theorem ermi_eq_one_iff (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    ermi ρ = 1 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [ermi_def]
  nth_rw 2 [← add_zero (1 : ℝ≥0∞)]
  rw [ENNReal.add_right_inj ENNReal.one_ne_top, chiSqDiv_eq_zero_iff]

/-- Exact logarithmic identity between order-$2$ Rényi divergence and `ERMI`:
$D_2(\rho \Vert \rho_1 \otimes \rho_2) = (\log \mathrm{ERMI}(\rho))^+$. -/
theorem renyiDiv_two_eq_log_ermi (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    renyiDiv 2 ρ (ρ.fst.prod ρ.snd) = (ENNReal.log (ermi ρ)).toENNReal := by
  rw [renyiDiv_two, ermi_def, add_comm]

/-- Order-$1$ vs. order-$2$ Rényi mutual information comparison:
$I(\rho) \le D_2(\rho \Vert \rho_1 \otimes \rho_2)$ unconditionally for any probability measure
$\rho$. -/
theorem mutualInfo_le_renyiDiv_two (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ renyiDiv 2 ρ (ρ.fst.prod ρ.snd) := by
  rw [renyiDiv_two_eq_log_ermi, ermi_def]
  by_cases hχ : chiSqDiv ρ (ρ.fst.prod ρ.snd) = ⊤
  · rw [hχ, add_top, ENNReal.log_top, EReal.toENNReal_top]; exact le_top
  · have hkl := klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ
    rw [← mutualInfo_def] at hkl
    have hlog : ENNReal.log (1 + chiSqDiv ρ (ρ.fst.prod ρ.snd)) =
        (Real.log (1 + (chiSqDiv ρ (ρ.fst.prod ρ.snd)).toReal) : EReal) := by
      rw [ENNReal.log_pos_real (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hχ⟩),
        ENNReal.toReal_add ENNReal.one_ne_top hχ, ENNReal.toReal_one]
    rw [hlog, EReal.real_coe_toENNReal]
    exact hkl

/-- **Exponential mutual information bound via `ERMI`**: for every probability measure $\rho$,
$\exp(I(\rho)) \le \mathrm{ERMI}(\rho)$ in $\mathbb{R}_{\ge 0}^\infty$ (including the
infinite-information singular case $\exp(\infty) = \infty \le \infty$). -/
theorem exp_mutualInfo_le_ermi (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    EReal.exp (mutualInfo ρ : EReal) ≤ ermi ρ := by
  have h1 : (mutualInfo ρ : EReal) ≤ (renyiDiv 2 ρ (ρ.fst.prod ρ.snd) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 (mutualInfo_le_renyiDiv_two ρ)
  have h2 := EReal.exp_monotone h1
  have hnonneg : 0 ≤ ENNReal.log (ermi ρ) := by
    rw [ENNReal.zero_le_log_iff, ermi_def]
    exact le_self_add
  rwa [renyiDiv_two_eq_log_ermi, EReal.coe_toENNReal hnonneg, ENNReal.exp_log] at h2

/-- **Real-valued exponential mutual information bound via `ERMI`**: when $I(\rho) < \infty$,
$\mathrm{ofReal}(\exp(I(\rho).\mathrm{toReal})) \le \mathrm{ERMI}(\rho)$. -/
theorem ofReal_exp_toReal_mutualInfo_le_ermi (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (hfin : mutualInfo ρ ≠ ⊤) :
    ENNReal.ofReal (Real.exp (mutualInfo ρ).toReal) ≤ ermi ρ := by
  have h1 : ((mutualInfo ρ).toReal : EReal) =
      ((ENNReal.ofReal (mutualInfo ρ).toReal : ℝ≥0∞) : EReal) := by
    symm
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  have hcoe : ((mutualInfo ρ).toReal : EReal) = (mutualInfo ρ : EReal) := by
    rw [h1, ENNReal.ofReal_toReal hfin]
  rw [← EReal.exp_coe, hcoe]
  exact exp_mutualInfo_le_ermi ρ

/-- Total-variation squared control by `ERMI - 1`:
$1 + \mathrm{etvDist}(\rho, \rho_1 \otimes \rho_2)^2 \le \mathrm{ERMI}(\rho)$. -/
theorem one_add_etvDist_sq_le_ermi (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    1 + etvDist ρ (ρ.fst.prod ρ.snd) ^ 2 ≤ ermi ρ := by
  rw [ermi_def]; exact add_le_add_right etvDist_sq_le_chiSqDiv 1

end ERMIComparison

section Witnesses

private lemma two_inv_ennreal : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos zero_lt_two, one_div]

private lemma coe_two_inv_ennreal : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_coe_nnreal]; norm_num

private lemma four_inv_ennreal : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num), one_div]

private lemma uniformBoolMeasure_real_singleton (b : Bool) :
    uniformBoolMeasure.real {b} = 1 / 2 := by
  rw [Measure.real_def, uniformBoolMeasure_singleton]; norm_num

private lemma bool_prod_singleton (μ ν : Measure Bool) (a b : Bool) :
    (μ.prod ν) {(a, b)} = μ {a} * ν {b} := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

private lemma uniformBoolProd_singleton (z : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {z} = ENNReal.ofReal (1 / 4) := by
  rw [bool_prod_singleton, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    two_inv_ennreal, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma bool_measure_fst_singleton (μ : Measure (Bool × Bool)) (b : Bool) :
    μ.fst {b} = μ {(b, false)} + μ {(b, true)} := by
  have hpre : (Prod.fst : Bool × Bool → Bool) ⁻¹' {b} = {(b, false), (b, true)} := by
    ext ⟨x, y⟩; cases x <;> cases y <;> cases b <;> simp
  rw [Measure.fst_apply (measurableSet_singleton b), hpre, Set.insert_eq,
    measure_union (by simp) (measurableSet_singleton _)]

private lemma bool_measure_snd_singleton (μ : Measure (Bool × Bool)) (b : Bool) :
    μ.snd {b} = μ {(false, b)} + μ {(true, b)} := by
  have hpre : (Prod.snd : Bool × Bool → Bool) ⁻¹' {b} = {(false, b), (true, b)} := by
    ext ⟨x, y⟩; cases x <;> cases y <;> cases b <;> simp
  rw [Measure.snd_apply (measurableSet_singleton b), hpre, Set.insert_eq,
    measure_union (by simp) (measurableSet_singleton _)]

/-- **Independent representation non-vacuity witness**: under the product law
`uniformBoolMeasure.prod uniformBoolMeasure` on `Bool × Bool`, sensitive attribute `S = Prod.fst`
and representation `Z = Prod.snd` are independent ($I = 0$), so every downstream predictor
`pred : Bool → γ` achieves exact zero demographic parity. -/
theorem fairLearning_independent_witness {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (pred : Bool → γ) (y₁ : γ) :
    let P := uniformBoolMeasure.prod uniformBoolMeasure
    (Prod.fst ⟂ᵢ[P] (Prod.snd : Bool × Bool → Bool)) ∧
      mutualInfoRV Prod.fst (Prod.snd : Bool × Bool → Bool) P = 0 ∧
      demographicParity P (pred ∘ Prod.snd) Prod.fst y₁ = 0 ∧
      binaryDemographicParity P (Prod.snd : Bool × Bool → Bool) Prod.fst = 0 := by
  intro P
  have hmi : mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P = 0 := by
    rw [mutualInfoRV_def, show P.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = P from Measure.map_id,
      mutualInfo_prod]
  have hind : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[P] Prod.snd :=
    (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      measurable_snd.aemeasurable).1 hmi
  have hpos : ∀ s : Bool, 0 < P.real (Prod.fst ⁻¹' {s}) := fun s ↦ by
    rw [Measure.real_def, ← Measure.fst_apply (measurableSet_singleton s), Measure.fst_prod,
      ← Measure.real_def, uniformBoolMeasure_real_singleton]
    norm_num
  have hdp := demographicParity_eq_zero_of_mutualInfoRV_eq_zero P measurable_fst measurable_snd
    (measurable_of_countable pred) y₁ hpos hmi
  have hdp_id := demographicParity_eq_zero_of_mutualInfoRV_eq_zero P measurable_fst measurable_snd
    measurable_id true hpos hmi
  have hbin : binaryDemographicParity P Prod.snd Prod.fst = 0 := by
    rw [binaryDemographicParity_eq_demographicParity]
    simpa [Function.comp_def] using hdp_id
  exact ⟨hind, hmi, hdp, hbin⟩

/-- **Biased diagonal non-vacuity witness** on `diagonalBoolMeasure`:
`binaryDemographicParity` equals `1`, $I = \log 2$, the Pinsker-MI bound $DP^2 < 2 I$ holds
strictly ($1 < 2 \log 2$), and `ermi = 2 = exp(I)`. -/
theorem fairLearning_biased_diagonal_witness :
    let P := diagonalBoolMeasure
    P.real (Prod.fst ⁻¹' {true}) = 1 / 2 ∧
      binaryDemographicParity P (Prod.snd : Bool × Bool → Bool) Prod.fst = 1 ∧
      (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P).toReal = Real.log 2 ∧
      binaryDemographicParity P (Prod.snd : Bool × Bool → Bool) Prod.fst ^ 2 <
        2 * (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P).toReal ∧
      ermi P = 2 ∧
      ENNReal.ofReal (Real.exp (mutualInfo P).toReal) = ermi P := by
  intro P
  have hP_fst (b : Bool) : P (Prod.fst ⁻¹' {b}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.fst_apply (measurableSet_singleton b), fst_diagonalBoolMeasure,
      uniformBoolMeasure_singleton]
  have hPfst_real : P.real (Prod.fst ⁻¹' {true}) = 1 / 2 := by
    rw [Measure.real_def, hP_fst true]; norm_num
  have hcond_t : (P[|Prod.fst ⁻¹' {true}]).real (Prod.snd ⁻¹' {true}) = 1 := by
    have hinter : (Prod.fst : Bool × Bool → Bool) ⁻¹' {true} ∩ Prod.snd ⁻¹' {true} =
        {(true, true)} := by ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [Measure.real_def,
      ProbabilityTheory.cond_apply (measurable_fst (measurableSet_singleton true)),
      hinter, hP_fst true, diagonalBoolMeasure_singleton]
    simp [_root_.inv_inv]
  have hcond_f : (P[|Prod.fst ⁻¹' {false}]).real (Prod.snd ⁻¹' {true}) = 0 := by
    have hinter : (Prod.fst : Bool × Bool → Bool) ⁻¹' {false} ∩ Prod.snd ⁻¹' {true} =
        {(false, true)} := by ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [Measure.real_def,
      ProbabilityTheory.cond_apply (measurable_fst (measurableSet_singleton false)),
      hinter, diagonalBoolMeasure_singleton]
    simp
  have hdp : binaryDemographicParity P Prod.snd Prod.fst = 1 := by
    rw [binaryDemographicParity_def, hcond_t, hcond_f]; norm_num
  have hmi : (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P).toReal = Real.log 2 := by
    rw [mutualInfoRV_def, show P.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = P from Measure.map_id,
      mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  have hstrict : binaryDemographicParity P Prod.snd Prod.fst ^ 2 <
      2 * (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P).toReal := by
    rw [hdp, hmi, one_pow]
    have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    simpa using hlog
  have hermi : ermi P = 2 := by
    rw [ermi_def, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure]
    have hne : ∀ z : Bool × Bool, (uniformBoolMeasure.prod uniformBoolMeasure) {z} ≠ 0 :=
      fun z ↦ by rw [uniformBoolProd_singleton]; norm_num
    rw [chiSqDiv_of_ac (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hne),
      lintegral_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hrn (z : Bool × Bool) :
        (P.rnDeriv (uniformBoolMeasure.prod uniformBoolMeasure) z).toReal =
          if z.1 = z.2 then 2 else 0 := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hne z) (measure_ne_top _ _),
        ENNReal.toReal_div, diagonalBoolMeasure_singleton, uniformBoolProd_singleton]
      cases z.1 <;> cases z.2 <;> norm_num
    simp_rw [hrn, uniformBoolProd_singleton]
    simp only [↓reduceIte, Bool.true_eq_false]
    norm_num [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  have hexp : ENNReal.ofReal (Real.exp (mutualInfo P).toReal) = ermi P := by
    rw [hermi, mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two),
      Real.exp_log zero_lt_two]; norm_num
  exact ⟨hPfst_real, hdp, hmi, hstrict, hermi, hexp⟩

/-- **Interior biased non-vacuity witness** on `Bool × Bool`: mixing `diagonalBoolMeasure` with
`uniformBoolMeasure.prod uniformBoolMeasure` yields interior disparity `DP = 1 / 2`, strict
Pinsker-MI inequality $DP^2 < 2 I$, and strict ERMI separation $\exp(I) < \mathrm{ERMI}$. -/
theorem fairLearning_interior_biased_witness :
    let P : Measure (Bool × Bool) :=
      (2⁻¹ : ℝ≥0) • diagonalBoolMeasure +
        (2⁻¹ : ℝ≥0) • (uniformBoolMeasure.prod uniformBoolMeasure)
    IsProbabilityMeasure P ∧
      binaryDemographicParity P (Prod.snd : Bool × Bool → Bool) Prod.fst = 1 / 2 ∧
      0 < binaryDemographicParity P (Prod.snd : Bool × Bool → Bool) Prod.fst ∧
      binaryDemographicParity P (Prod.snd : Bool × Bool → Bool) Prod.fst < 1 ∧
      binaryDemographicParity P (Prod.snd : Bool × Bool → Bool) Prod.fst ^ 2 <
        2 * (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P).toReal ∧
      ENNReal.ofReal (Real.exp (mutualInfo P).toReal) < ermi P := by
  intro P
  let Q := uniformBoolMeasure.prod uniformBoolMeasure
  have hQ_sing (z : Bool × Bool) : Q {z} = ENNReal.ofReal (1 / 4) := uniformBoolProd_singleton z
  have hPprob : IsProbabilityMeasure P := ⟨by
    simp only [P, _root_.add_apply, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
      measure_univ, mul_one]
    exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)⟩
  have hP_sing (z : Bool × Bool) :
      P {z} = ENNReal.ofReal (if z.1 = z.2 then 3 / 8 else 1 / 8) := by
    simp only [P, _root_.add_apply, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
      diagonalBoolMeasure_singleton, uniformBoolProd_singleton,
      coe_two_inv_ennreal, two_inv_ennreal]
    rcases z with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero]
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hP_real (z : Bool × Bool) : P.real {z} = if z.1 = z.2 then 3 / 8 else 1 / 8 := by
    rw [Measure.real_def, hP_sing, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hQ_real (z : Bool × Bool) : Q.real {z} = 1 / 4 := by
    rw [Measure.real_def, uniformBoolProd_singleton]; norm_num
  have hP_fst (b : Bool) : P (Prod.fst ⁻¹' {b}) = ENNReal.ofReal (1 / 2) := by
    rw [← Measure.fst_apply (measurableSet_singleton b), bool_measure_fst_singleton, hP_sing,
      hP_sing]
    cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  have hcond_t : (P[|Prod.fst ⁻¹' {true}]).real (Prod.snd ⁻¹' {true}) = 3 / 4 := by
    have hinter : (Prod.fst : Bool × Bool → Bool) ⁻¹' {true} ∩ Prod.snd ⁻¹' {true} =
        {(true, true)} := by ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [Measure.real_def,
      ProbabilityTheory.cond_apply (measurable_fst (measurableSet_singleton true)),
      hinter, hP_fst true, hP_sing]
    norm_num
  have hcond_f : (P[|Prod.fst ⁻¹' {false}]).real (Prod.snd ⁻¹' {true}) = 1 / 4 := by
    have hinter : (Prod.fst : Bool × Bool → Bool) ⁻¹' {false} ∩ Prod.snd ⁻¹' {true} =
        {(false, true)} := by ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [Measure.real_def,
      ProbabilityTheory.cond_apply (measurable_fst (measurableSet_singleton false)),
      hinter, hP_fst false, hP_sing]
    norm_num
  have hdp : binaryDemographicParity P Prod.snd Prod.fst = 1 / 2 := by
    rw [binaryDemographicParity_def, hcond_t, hcond_f]; norm_num
  have hfst_marg : P.fst = uniformBoolMeasure := Measure.ext_iff_singleton.mpr fun b ↦ by
    rw [Measure.fst_apply (measurableSet_singleton b), hP_fst b, uniformBoolMeasure_singleton,
      two_inv_ennreal]
  have hsnd_marg : P.snd = uniformBoolMeasure := Measure.ext_iff_singleton.mpr fun b ↦ by
    rw [bool_measure_snd_singleton, hP_sing, hP_sing, uniformBoolMeasure_singleton,
      two_inv_ennreal]
    cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  have hQne : ∀ z : Bool × Bool, Q {z} ≠ 0 := fun z ↦ by
    rw [uniformBoolProd_singleton]; norm_num
  have hmi_val : (mutualInfo P).toReal = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    have hsum : (∑ x : Bool × Bool, P.real {x} * Real.log (P.real {x} / Q.real {x})) +
        Q.real univ - P.real univ = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hP_real, hQ_real, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false]
      rw [show (Q.real univ : ℝ) = 1 by rw [probReal_univ],
        show (P.real univ : ℝ) = 1 by rw [@probReal_univ _ _ P hPprob],
        show (3 / 8 : ℝ) / (1 / 4) = 3 / 2 by norm_num,
        show (1 / 8 : ℝ) / (1 / 4) = 2⁻¹ by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_inv]
      ring
    have hpos_val : 0 ≤ (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
      have hlog := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 4 < 3 ^ 3 by norm_num)
      rw [Real.log_pow, Real.log_pow] at hlog
      norm_num at hlog; linarith
    rw [mutualInfo_def, hfst_marg, hsnd_marg]
    change (klDiv P Q).toReal = _
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQne, hsum, ENNReal.toReal_ofReal hpos_val]
  have hmiRV : (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P).toReal =
      (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    rw [mutualInfoRV_def, show P.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = P from Measure.map_id,
      hmi_val]
  have hstrict_dp : binaryDemographicParity P Prod.snd Prod.fst ^ 2 <
      2 * (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd P).toReal := by
    rw [hdp, hmiRV]
    have hexp1 : Real.exp 1 < 729 / 256 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog1 := Real.log_lt_log (Real.exp_pos 1) hexp1
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num),
      show (729 : ℝ) = 3 ^ 6 by norm_num, show (256 : ℝ) = 2 ^ 8 by norm_num,
      Real.log_pow, Real.log_pow] at hlog1
    norm_num at hlog1; linarith
  have hermi_val : ermi P = ENNReal.ofReal (5 / 4 : ℝ) := by
    rw [ermi_def, hfst_marg, hsnd_marg]
    change 1 + chiSqDiv P Q = _
    rw [chiSqDiv_of_ac (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQne),
      lintegral_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hrn (z : Bool × Bool) : (P.rnDeriv Q z).toReal = if z.1 = z.2 then 3 / 2 else 1 / 2 := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hQne z) (measure_ne_top _ _),
        ENNReal.toReal_div, hP_sing z, hQ_sing z]
      cases z.1 <;> cases z.2 <;> norm_num
    simp_rw [hrn, hQ_sing]
    simp only [↓reduceIte, Bool.true_eq_false]
    norm_num [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
    norm_num
  have hstrict_ermi : ENNReal.ofReal (Real.exp (mutualInfo P).toReal) < ermi P := by
    rw [hermi_val, hmi_val]
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
    have h27 : Real.log (27 : ℝ) < Real.log (625 / 16 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), show (625 : ℝ) = 5 ^ 4 by norm_num,
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Real.log_pow] at h27
    have h54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlog : (3 / 4 : ℝ) * Real.log 3 - Real.log 2 < Real.log (5 / 4) := by
      norm_num at h27; linarith
    exact (Real.exp_lt_exp.2 hlog).trans_eq (Real.exp_log (by norm_num))
  exact ⟨hPprob, hdp, by rw [hdp]; norm_num, by rw [hdp]; norm_num, hstrict_dp, hstrict_ermi⟩

/-- **Fair `VIB` non-vacuity witness** on `Bool × Bool`: with prior `pZ = uniformBoolMeasure` and
stochastic encoder `q = Kernel.boolKernel uniformBoolMeasure (Measure.dirac true)`, the true
encoder mutual information `(3 / 4) * log (4 / 3)` is strictly positive and strictly below the
average KL-prior bottleneck `(1 / 2) * log 2`. -/
theorem vib_bool_witness :
    let q : Kernel Bool Bool := Kernel.boolKernel uniformBoolMeasure (Measure.dirac true)
    let pZ := uniformBoolMeasure
    let ρ := uniformBoolMeasure ⊗ₘ q
    0 < (mutualInfo ρ).toReal ∧
      (mutualInfo ρ).toReal < ∫ x : Bool, (klDiv (q x) pZ).toReal ∂uniformBoolMeasure := by
  intro q pZ ρ
  have hq_f : klDiv (q false) pZ = 0 := by simp [q, pZ]
  have hq_t : klDiv (q true) pZ = ENNReal.ofReal (Real.log 2) := by
    change klDiv (q true) uniformBoolMeasure = _
    rw [show q true = Measure.dirac true from Kernel.boolKernel_true,
      uniformBoolMeasure_def, add_comm]
    exact klDiv_dirac_midpoint_of_ne (by decide)
  have hint_kl : ∫ x : Bool, (klDiv (q x) pZ).toReal ∂uniformBoolMeasure = 2⁻¹ * Real.log 2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
      uniformBoolMeasure_real_singleton false, uniformBoolMeasure_real_singleton true,
      hq_f, hq_t, ENNReal.toReal_zero, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    ring
  have hρ_sing (z : Bool × Bool) :
      ρ {z} = ENNReal.ofReal (if z = (true, true) then 1 / 2 else
        if z = (false, false) ∨ z = (false, true) then 1 / 4 else 0) := by
    rw [show ρ = uniformBoolMeasure ⊗ₘ q from rfl,
      Measure.compProd_apply (measurableSet_singleton z), lintegral_fintype, Fintype.sum_bool]
    have hpre (x : Bool) : Prod.mk x ⁻¹' {z} = if x = z.1 then {z.2} else ∅ := by
      ext y; rcases z with ⟨a, b⟩; cases x <;> cases a <;> cases y <;> cases b <;> simp
    simp_rw [hpre]
    rcases z with ⟨a, b⟩
    cases a <;> cases b
    · simp only [q, Kernel.boolKernel_false, uniformBoolMeasure_singleton, Bool.false_eq_true,
        Prod.mk.injEq, and_self, and_false, or_false, ↓reduceIte]
      rw [two_inv_ennreal, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · simp only [q, Kernel.boolKernel_false, uniformBoolMeasure_singleton, Bool.false_eq_true,
        Bool.true_eq_false, Prod.mk.injEq, and_false, false_and, or_true, ↓reduceIte,
        measure_empty, zero_mul]
      rw [two_inv_ennreal, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · simp [q, uniformBoolMeasure_singleton]
    · simp [q, uniformBoolMeasure_singleton]
  have hρ_real (z : Bool × Bool) :
      ρ.real {z} = if z = (true, true) then 1 / 2 else
        if z = (false, false) ∨ z = (false, true) then 1 / 4 else 0 := by
    rw [Measure.real_def, hρ_sing, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hfst : ρ.fst = uniformBoolMeasure := Measure.fst_compProd uniformBoolMeasure q
  have hsnd_sing (b : Bool) : ρ.snd {b} = ENNReal.ofReal (if b then 3 / 4 else 1 / 4) := by
    rw [bool_measure_snd_singleton, hρ_sing, hρ_sing]
    cases b
    · simp
    · simp only [Bool.false_eq_true, Prod.mk.injEq, and_true, or_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hprod_sing (z : Bool × Bool) :
      (ρ.fst.prod ρ.snd) {z} = ENNReal.ofReal (if z.2 then 3 / 8 else 1 / 8) := by
    rw [bool_prod_singleton, hfst, uniformBoolMeasure_singleton, two_inv_ennreal, hsnd_sing]
    cases z.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · simp only [↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
  have hprod_real (z : Bool × Bool) :
      (ρ.fst.prod ρ.snd).real {z} = if z.2 then 3 / 8 else 1 / 8 := by
    rw [Measure.real_def, hprod_sing, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hprod_ne (z : Bool × Bool) : (ρ.fst.prod ρ.snd) {z} ≠ 0 := by
    rw [hprod_sing]; cases z.2 <;> norm_num
  have hmi_eq : (mutualInfo ρ).toReal = (3 / 4 : ℝ) * Real.log (4 / 3) := by
    have hsum : (∑ x : Bool × Bool, ρ.real {x} * Real.log (ρ.real {x} / (ρ.fst.prod ρ.snd).real
        {x})) + (ρ.fst.prod ρ.snd).real univ - ρ.real univ = (3 / 4 : ℝ) * Real.log (4 / 3) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hρ_real, hprod_real, probReal_univ,
        Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq, and_self, and_false, false_and,
        or_true, or_false, ↓reduceIte]
      norm_num
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    rw [mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne, hsum,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
  rw [hmi_eq, hint_kl]
  refine ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  have hlt : Real.log ((4 / 3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt; linarith

end Witnesses

end Papers.arxiv_2107_01131
