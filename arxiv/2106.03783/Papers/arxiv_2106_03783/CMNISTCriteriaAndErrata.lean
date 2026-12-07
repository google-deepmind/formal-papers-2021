module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, Ryota Tomioka, Patrick
   Forré, "An Information-theoretic Approach to Distribution Shifts", arXiv:2106.03783 (v2),
   https://arxiv.org/abs/2106.03783. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2106_03783.CMNISTMarginalsAndTable1
public import Papers.arxiv_2106_03783.CMNISTSetup
public import Papers.arxiv_2106_03783.CriteriaAndPriorShift

import Papers.arxiv_2106_03783.ConditionalKLAndGraphicalModels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# CMNIST Erratum, Encoder Criteria, and Universal y-CMNIST Impossibility (`arXiv:2106.03783v2`)

Formalization of the Case-1 Table 1 numerical erratum for d-CMNIST $I_{t=1}(E; C)$, Section 4.2
criteria tradeoffs, digit-encoder evaluations, and universal sufficiency impossibility on y-CMNIST
from Federici, Tomioka, and Forré, *"An Information-theoretic Approach to Distribution Shifts"*
(`arXiv:2106.03783v2`), under standard Lean axioms.

## Main declarations

* `dcmnist_train_mutualInfoRV_E_C_bounds`, `dcmnist_table1_erratum_ne`: Case-1 erratum proof that
  $0.0063 < I_{t=1}(E; C) < 0.0064$ on d-CMNIST, refuting Table 1's printed value `0.000636`.
* `dcmnist_not_suffReg_and_indepReg`, `ycmnist_not_suffReg_and_indepReg`: universal impossibility
  of simultaneously vanishing sufficiency and independence penalties on d-CMNIST and y-CMNIST.
* `cmnistDigitEncoder`, `cmnistDigitEncoder_def`, `instIsMarkovKernelCmnistDigitEncoder`,
  `{cmnist,dcmnist}_digitEncoder_criteria`, `ycmnist_digitEncoder_sepReg`: deterministic digit
  encoder $(C, D) \mapsto D$ and its regularizer evaluations across all three datasets.
* `ycmnist_suffReg_pos`, `ycmnist_suffReg_ne_top`,
  `ycmnist_encMeasure_condMutualInfoRV_Y_E_pos`: universal strict positivity and finiteness of
  the sufficiency penalty on y-CMNIST for every measurable latent space and Markov encoder.

## Source correspondence

* Section 4.2 (`sections/neurips/experiments.tex:72-97`): `*_not_suffReg_and_indepReg`,
  `cmnistDigitEncoder`, `*_digitEncoder_*`, `ycmnist_suffReg_pos`,
  `ycmnist_encMeasure_condMutualInfoRV_Y_E_pos`.
* Table 1 (`sections/neurips/appendix.tex:456`, `tab:measures`):
  `dcmnist_train_mutualInfoRV_E_C_bounds`, `dcmnist_table1_erratum_ne`.

## Formalization Notes

* Case-1 erratum in Table 1 (`sections/neurips/appendix.tex:456`): d-CMNIST $I_{t=1}(E; C)$ is
  printed as `0.000636`, 10× smaller than the true value $\approx 0.00636222$. Proved in
  `dcmnist_train_mutualInfoRV_E_C_bounds` and `dcmnist_table1_erratum_ne`; documented under
  `## Formalization Notes` in `README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Case-1 Table 1 erratum for d-CMNIST -/

section Case1Erratum

private lemma log_one_sub_bounds {x : ℝ} (hx : |x| < 1) :
    -(∑ i ∈ Finset.range 5, x ^ (i + 1) / (i + 1)) - |x| ^ 6 / (1 - |x|) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤
        -(∑ i ∈ Finset.range 5, x ^ (i + 1) / (i + 1)) + |x| ^ 6 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 5; rw [abs_le] at h
  exact ⟨by linarith, by linarith⟩

/-- Case-1 Table 1 erratum: for d-CMNIST, $0.0063 < I_{t=1}(E; C) < 0.0064$ (the true value is
$\approx 0.00636222$). -/
theorem dcmnist_train_mutualInfoRV_E_C_bounds :
    (0.0063 : ℝ) < (mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT dcmnistMeasure)).toReal ∧
      (mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT dcmnistMeasure)).toReal < 0.0064 := by
  let μtr : Measure CMNISTSample := trainMeasure cmnistT dcmnistMeasure
  let eToBool : Fin 3 → Bool := fun e ↦ decide (e = 1)
  let boolToE : Bool → Fin 3 := fun b ↦ if b then 1 else 0
  let ρ : Measure (Fin 3 × Bool) := μtr.map (fun ω ↦ (cmnistE ω, cmnistC ω))
  let ρ' : Measure (Bool × Bool) := μtr.map (fun ω ↦ (eToBool (cmnistE ω), cmnistC ω))
  have hρ'_map : ρ' = ρ.map (Prod.map eToBool id) := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hρ_single (e : Fin 3) (c : Bool) : ρ {(e, c)} = ENNReal.ofReal ((coreNatProb
      (trainCoreNum dcmnistCoreNum) (fun κ ↦ decide (κ.2.2.2.1 = e ∧ κ.1 = c)) : ℝ) / 2400) := by
    rw [show ρ = μtr.map ((fun κ : CMNISTCore ↦ (κ.2.2.2.1, κ.1)) ∘ cmnistReduce) from rfl,
      core_map_eq dcmnist_train_singleton_core (fun κ ↦ (κ.2.2.2.1, κ.1)) (e, c)]
    simp only [Prod.ext_iff]
  have hρ'_single (b c : Bool) : ρ' {(b, c)} = ENNReal.ofReal ((coreNatProb
      (trainCoreNum dcmnistCoreNum) (fun κ ↦ decide (eToBool κ.2.2.2.1 = b ∧ κ.1 = c)) : ℝ) /
      2400) := by
    rw [show ρ' = μtr.map ((fun κ : CMNISTCore ↦ (eToBool κ.2.2.2.1, κ.1)) ∘ cmnistReduce)
        from rfl,
      core_map_eq dcmnist_train_singleton_core (fun κ ↦ (eToBool κ.2.2.2.1, κ.1)) (b, c)]
    simp only [Prod.ext_iff]
  have hcnt0 : ∀ c : Bool,
      coreNatProb (trainCoreNum dcmnistCoreNum) (fun κ ↦ decide (κ.2.2.2.1 = 0 ∧ κ.1 = c)) =
        coreNatProb (trainCoreNum dcmnistCoreNum)
          (fun κ ↦ decide (eToBool κ.2.2.2.1 = false ∧ κ.1 = c)) := by decide
  have hcnt1 : ∀ c : Bool,
      coreNatProb (trainCoreNum dcmnistCoreNum) (fun κ ↦ decide (κ.2.2.2.1 = 1 ∧ κ.1 = c)) =
        coreNatProb (trainCoreNum dcmnistCoreNum)
          (fun κ ↦ decide (eToBool κ.2.2.2.1 = true ∧ κ.1 = c)) := by decide
  have hcnt2 : ∀ c : Bool,
      coreNatProb (trainCoreNum dcmnistCoreNum) (fun κ ↦ decide (κ.2.2.2.1 = 2 ∧ κ.1 = c)) = 0 := by
    decide
  have hρ_map : ρ = ρ'.map (Prod.map boolToE id) := by
    rw [measure_eq_iff_singleton, Prod.forall]; intro e c
    rw [hρ_single, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have he : e = 0 ∨ e = 1 ∨ e = 2 := by fin_cases e <;> simp
    rcases he with rfl | rfl | rfl
    · rw [show Prod.map boolToE id ⁻¹' {((0 : Fin 3), c)} = {(false, c)} by
        ext ⟨b, c'⟩; cases b <;> simp [boolToE], hρ'_single, hcnt0 c]
    · rw [show Prod.map boolToE id ⁻¹' {((1 : Fin 3), c)} = {(true, c)} by
        ext ⟨b, c'⟩; cases b <;> simp [boolToE], hρ'_single, hcnt1 c]
    · rw [show Prod.map boolToE id ⁻¹' {((2 : Fin 3), c)} = ∅ by
        ext ⟨b, c'⟩; cases b <;> simp [boolToE], measure_empty, hcnt2 c]
      norm_num
  have hmi_eq : mutualInfoRV cmnistE cmnistC μtr = mutualInfo ρ' := by
    rw [mutualInfoRV_def]; change mutualInfo ρ = mutualInfo ρ'
    exact le_antisymm
      (hρ_map ▸ mutualInfo_map_prodMap_le ρ' Measurable.of_discrete measurable_id)
      (hρ'_map ▸ mutualInfo_map_prodMap_le ρ Measurable.of_discrete measurable_id)
  have hff_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (eToBool κ.2.2.2.1 = false ∧ κ.1 = false)) = 828 := by decide
  have hft_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (eToBool κ.2.2.2.1 = false ∧ κ.1 = true)) = 972 := by decide
  have htf_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (eToBool κ.2.2.2.1 = true ∧ κ.1 = false)) = 354 := by decide
  have htt_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (eToBool κ.2.2.2.1 = true ∧ κ.1 = true)) = 246 := by decide
  have hff : ρ'.real {(false, false)} = 69 / 200 := by
    rw [Measure.real, hρ'_single, hff_n, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hft : ρ'.real {(false, true)} = 81 / 200 := by
    rw [Measure.real, hρ'_single, hft_n, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have htf : ρ'.real {(true, false)} = 59 / 400 := by
    rw [Measure.real, hρ'_single, htf_n, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have htt : ρ'.real {(true, true)} = 41 / 400 := by
    rw [Measure.real, hρ'_single, htt_n, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hfst (b : Bool) : ρ'.fst {b} = ENNReal.ofReal ((coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (eToBool κ.2.2.2.1 = b)) : ℝ) / 2400) := by
    change (ρ'.map Prod.fst) {b} = _
    rw [show ρ'.map Prod.fst = μtr.map ((fun κ ↦ eToBool κ.2.2.2.1) ∘ cmnistReduce) by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl,
      core_map_eq dcmnist_train_singleton_core (fun κ ↦ eToBool κ.2.2.2.1) b]
  have hsnd (c : Bool) : ρ'.snd {c} = ENNReal.ofReal ((coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (κ.1 = c)) : ℝ) / 2400) := by
    change (ρ'.map Prod.snd) {c} = _
    rw [show ρ'.map Prod.snd = μtr.map ((fun κ : CMNISTCore ↦ κ.1) ∘ cmnistReduce) by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl,
      core_map_eq dcmnist_train_singleton_core (fun κ ↦ κ.1) c]
  have hf0_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (eToBool κ.2.2.2.1 = false)) = 1800 := by decide
  have hf1_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (eToBool κ.2.2.2.1 = true)) = 600 := by decide
  have hs0_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (κ.1 = false)) = 1182 := by decide
  have hs1_n : coreNatProb (trainCoreNum dcmnistCoreNum)
      (fun κ ↦ decide (κ.1 = true)) = 1218 := by decide
  have hf0 : ρ'.fst {false} = ENNReal.ofReal (3 / 4) := by
    rw [hfst, hf0_n]; norm_num
  have hf1 : ρ'.fst {true} = ENNReal.ofReal (1 / 4) := by
    rw [hfst, hf1_n]; norm_num
  have hs0 : ρ'.snd {false} = ENNReal.ofReal (197 / 400) := by
    rw [hsnd, hs0_n]; norm_num
  have hs1 : ρ'.snd {true} = ENNReal.ofReal (203 / 400) := by
    rw [hsnd, hs1_n]; norm_num
  have hfull : ∀ p : Bool × Bool, (ρ'.fst.prod ρ'.snd) {p} ≠ 0 := by
    rintro ⟨b, c⟩; rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    cases b <;> cases c <;> simp [hf0, hf1, hs0, hs1]
  have hp_real (b c : Bool) : (ρ'.fst.prod ρ'.snd).real {(b, c)} =
      (ρ'.fst {b}).toReal * (ρ'.snd {c}).toReal := by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
  let S : ℝ := (69 / 200) * Real.log (184 / 197) + (81 / 200) * Real.log (216 / 203) +
    (59 / 400) * Real.log (236 / 197) + (41 / 400) * Real.log (164 / 203)
  have hkl : mutualInfo ρ' = ENNReal.ofReal S := by
    rw [mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hfull,
      probReal_univ (μ := ρ'.fst.prod ρ'.snd), probReal_univ (μ := ρ'), add_sub_cancel_right]
    congr 1; rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hp_real, hff, hft, htf, htt, hf0, hf1, hs0, hs1,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 197 / 400),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 203 / 400)]
    norm_num [S]; ring
  obtain ⟨h1l, h1u⟩ := log_one_sub_bounds (x := 13 / 197) (by norm_num)
  obtain ⟨h2l, h2u⟩ := log_one_sub_bounds (x := -13 / 203) (by norm_num)
  obtain ⟨h3l, h3u⟩ := log_one_sub_bounds (x := -39 / 197) (by norm_num)
  obtain ⟨h4l, h4u⟩ := log_one_sub_bounds (x := 39 / 203) (by norm_num)
  norm_num [Finset.sum_range_succ] at h1l h1u h2l h2u h3l h3u h4l h4u
  have hS_lo : (0.0063 : ℝ) < S := by dsimp only [S]; linarith
  have hS_hi : S < (0.0064 : ℝ) := by dsimp only [S]; linarith
  rw [hmi_eq, hkl, ENNReal.toReal_ofReal (by linarith)]
  exact ⟨hS_lo, hS_hi⟩

/-- Refutation of Table 1's printed value `0.000636` for d-CMNIST $I_{t=1}(E; C)$. -/
theorem dcmnist_table1_erratum_ne :
    (mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT dcmnistMeasure)).toReal ≠ 0.000636 := by
  linarith [dcmnist_train_mutualInfoRV_E_C_bounds.1]

end Case1Erratum

/-! ### Criteria tradeoffs, digit encoder, and universal y-CMNIST impossibility -/

section CriteriaAndImpossibility

/-- Sufficiency and independence cannot both vanish on d-CMNIST for any standard Borel
encoder. -/
theorem dcmnist_not_suffReg_and_indepReg {ζ : Type*} [MeasurableSpace ζ]
    [StandardBorelSpace ζ] [Nonempty ζ] (qZX : Kernel (Bool × Fin 10) ζ) [IsMarkovKernel qZX] :
    ¬ (suffReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT dcmnistMeasure qZX = 0 ∧
      indepReg cmnistX measurable_cmnistX cmnistE cmnistT dcmnistMeasure qZX = 0) := by
  have hpos : 0 < mutualInfoRV cmnistE cmnistY (trainMeasure cmnistT dcmnistMeasure) := by
    rw [mutualInfoRV_comm measurable_cmnistE.aemeasurable measurable_cmnistY.aemeasurable]
    exact dcmnist_train_mutualInfoRV_Y_E.1
  exact not_suffReg_and_indepReg_of_pos cmnistX measurable_cmnistX
    measurable_cmnistY.aemeasurable measurable_cmnistE.aemeasurable cmnistT qZX hpos

/-- Sufficiency and independence cannot both vanish on y-CMNIST for any standard Borel
encoder. -/
theorem ycmnist_not_suffReg_and_indepReg {ζ : Type*} [MeasurableSpace ζ]
    [StandardBorelSpace ζ] [Nonempty ζ] (qZX : Kernel (Bool × Fin 10) ζ) [IsMarkovKernel qZX] :
    ¬ (suffReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT ycmnistMeasure qZX = 0 ∧
      indepReg cmnistX measurable_cmnistX cmnistE cmnistT ycmnistMeasure qZX = 0) := by
  have hpos : 0 < mutualInfoRV cmnistE cmnistY (trainMeasure cmnistT ycmnistMeasure) := by
    rw [mutualInfoRV_comm measurable_cmnistE.aemeasurable measurable_cmnistY.aemeasurable]
    exact ycmnist_train_mutualInfoRV_Y_E.1
  exact not_suffReg_and_indepReg_of_pos cmnistX measurable_cmnistX
    measurable_cmnistY.aemeasurable measurable_cmnistE.aemeasurable cmnistT qZX hpos

/-- Deterministic digit-only encoder $(C, D) \mapsto D$. -/
def cmnistDigitEncoder : Kernel (Bool × Fin 10) (Fin 10) :=
  Kernel.deterministic Prod.snd measurable_snd

/-- Unfolding of `cmnistDigitEncoder`. -/
theorem cmnistDigitEncoder_def :
    cmnistDigitEncoder = Kernel.deterministic Prod.snd measurable_snd := by rfl

/-- `cmnistDigitEncoder` is a Markov kernel. -/
instance instIsMarkovKernelCmnistDigitEncoder : IsMarkovKernel cmnistDigitEncoder := by
  rw [cmnistDigitEncoder_def]; infer_instance

private lemma encMeasure_cmnistDigitEncoder (P : Measure CMNISTSample) :
    encMeasure P cmnistX measurable_cmnistX cmnistDigitEncoder =
      P.map (fun ω ↦ (ω, cmnistD ω)) := by
  have hcomap : cmnistDigitEncoder.comap cmnistX measurable_cmnistX =
      Kernel.deterministic cmnistD measurable_cmnistD := by
    ext ω : 1
    rw [Kernel.comap_apply, cmnistDigitEncoder_def, Kernel.deterministic_apply,
      Kernel.deterministic_apply]
    rfl
  rw [encMeasure_def, hcomap, Measure.compProd_deterministic]

private lemma digitEncoder_indepReg (μ : Measure CMNISTSample) :
    indepReg cmnistX measurable_cmnistX cmnistE cmnistT μ cmnistDigitEncoder =
      mutualInfoRV cmnistE cmnistD (trainMeasure cmnistT μ) := by
  rw [indepReg_def, encMeasure_cmnistDigitEncoder, mutualInfoRV_def, mutualInfoRV_def,
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

private lemma digitEncoder_suffReg (μ : Measure CMNISTSample) :
    suffReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT μ cmnistDigitEncoder =
      condMutualInfoRV cmnistY cmnistE cmnistD (trainMeasure cmnistT μ) := by
  rw [suffReg_def]
  exact condMutualInfoRV_eq_of_map_eq (by
    rw [encMeasure_cmnistDigitEncoder, Measure.map_map (by fun_prop) (by fun_prop)]; rfl)

private lemma digitEncoder_sepReg (μ : Measure CMNISTSample) :
    sepReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT μ cmnistDigitEncoder =
      condMutualInfoRV cmnistE cmnistD cmnistY (trainMeasure cmnistT μ) := by
  rw [sepReg_def]
  exact condMutualInfoRV_eq_of_map_eq (by
    rw [encMeasure_cmnistDigitEncoder, Measure.map_map (by fun_prop) (by fun_prop)]; rfl)

/-- On CMNIST, the digit encoder simultaneously minimizes independence, sufficiency, and
separation. -/
theorem cmnist_digitEncoder_criteria :
    indepReg cmnistX measurable_cmnistX cmnistE cmnistT cmnistMeasure cmnistDigitEncoder = 0 ∧
      suffReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT cmnistMeasure
        cmnistDigitEncoder = 0 ∧
      sepReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT cmnistMeasure
        cmnistDigitEncoder = 0 := by
  rw [digitEncoder_indepReg, digitEncoder_suffReg, digitEncoder_sepReg]
  exact ⟨cmnist_train_mutualInfoRV_E_D, cmnist_train_condMutualInfoRV_Y_E_D,
    cmnist_train_condMutualInfoRV_E_D_Y⟩

/-- On d-CMNIST, the digit encoder achieves zero sufficiency penalty, while independence and
separation remain strictly positive and finite. -/
theorem dcmnist_digitEncoder_criteria :
    suffReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT dcmnistMeasure
        cmnistDigitEncoder = 0 ∧
      (0 < indepReg cmnistX measurable_cmnistX cmnistE cmnistT dcmnistMeasure cmnistDigitEncoder ∧
        indepReg cmnistX measurable_cmnistX cmnistE cmnistT dcmnistMeasure
          cmnistDigitEncoder ≠ ∞) ∧
      (0 < sepReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT dcmnistMeasure
          cmnistDigitEncoder ∧
        sepReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT dcmnistMeasure
          cmnistDigitEncoder ≠ ∞) := by
  rw [digitEncoder_suffReg, digitEncoder_indepReg, digitEncoder_sepReg]
  exact ⟨dcmnist_train_condMutualInfoRV_Y_E_D, dcmnist_train_mutualInfoRV_E_D,
    dcmnist_train_condMutualInfoRV_E_D_Y⟩

/-- On y-CMNIST, the digit encoder achieves zero separation penalty. -/
theorem ycmnist_digitEncoder_sepReg :
    sepReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT ycmnistMeasure
      cmnistDigitEncoder = 0 := by
  rw [digitEncoder_sepReg]; exact ycmnist_train_condMutualInfoRV_E_D_Y

private lemma ofReal_rat_mul_div_le {k m a b : ℕ} (hm : 0 < m) (h : k * a ≤ m * b) :
    ENNReal.ofReal ((k : ℝ) / m) * ENNReal.ofReal ((a : ℝ) / 12000) ≤
      ENNReal.ofReal ((b : ℝ) / 12000) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hR : (k : ℝ) * a ≤ (m : ℝ) * b := by exact_mod_cast h
  nlinarith

private lemma ofReal_div_le_nat_mul {m a b : ℕ} (h : a ≤ m * b) :
    ENNReal.ofReal ((a : ℝ) / 12000) ≤
      ENNReal.ofReal (m : ℝ) * ENNReal.ofReal ((b : ℝ) / 12000) := by
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hR : (a : ℝ) ≤ (m : ℝ) * b := by exact_mod_cast h
  rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hR (by norm_num)

private lemma ycmnist_condMutualInfoRV_Y_E_pos_of_core {P : Measure CMNISTSample}
    [IsProbabilityMeasure P] {nw : CMNISTCore → ℕ}
    (hP : ∀ ω, P {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (h0 : ∀ c low y (e : Bool), nw (c, low, y, (if e then (1 : Fin 3) else 0), false) = 0)
    (h1 : ∀ c low, 9 * nw (c, low, false, 1, true) ≤ 2 * nw (c, low, false, 0, true))
    (h2 : ∀ c low, 16 * nw (c, low, true, 0, true) ≤ 27 * nw (c, low, true, 1, true))
    (h3 : ∀ c low y,
      (∑ y' : Bool, ∑ e' : Fin 3, ∑ t' : Bool, nw (c, low, y', e', t')) ≤
        200 * nw (c, low, y, 1, true))
    {ζ : Type*} [MeasurableSpace ζ] (qZX : Kernel (Bool × Fin 10) ζ) [IsMarkovKernel qZX] :
    0 < condMutualInfoRV (cmnistY ∘ Prod.fst) (cmnistE ∘ Prod.fst) Prod.snd
      (encMeasure P cmnistX measurable_cmnistX qZX) := by
  rw [pos_iff_ne_zero]; intro hzero
  let Pe := encMeasure P cmnistX measurable_cmnistX qZX
  let μZ := Pe.map Prod.snd
  have : IsProbabilityMeasure μZ := inferInstanceAs (IsProbabilityMeasure (Pe.map Prod.snd))
  let eFin : Bool → Fin 3 := fun b ↦ if b then 1 else 0
  let κY := condDistrib (cmnistY ∘ Prod.fst) Prod.snd Pe
  let κE := condDistrib (cmnistE ∘ Prod.fst) Prod.snd Pe
  let fY (y : Bool) (z : ζ) : ℝ≥0∞ := κY z {y}
  let fE (e : Bool) (z : ζ) : ℝ≥0∞ := κE z {eFin e}
  have hmap := (condMutualInfoRV_eq_zero_iff_map_eq
    (measurable_cmnistY.comp measurable_fst).aemeasurable
    (measurable_cmnistE.comp measurable_fst).aemeasurable measurable_snd.aemeasurable).mp hzero
  let ev (y e : Bool) (A : Set ζ) : ℝ≥0∞ :=
    Pe ((fun p : CMNISTSample × ζ ↦ (p.2, (cmnistY p.1, cmnistE p.1))) ⁻¹' (A ×ˢ {(y, eFin e)}))
  have hev_int (y e : Bool) {A : Set ζ} (hA : MeasurableSet A) :
      ev y e A = ∫⁻ z in A, fY y z * fE e z ∂μZ := by
    have hme := congrArg (fun m : Measure (ζ × (Bool × Fin 3)) ↦ m (A ×ˢ {(y, eFin e)})) hmap
    rw [Measure.map_apply (by fun_prop) (hA.prod (measurableSet_singleton _)),
      Measure.compProd_apply (hA.prod (measurableSet_singleton _))] at hme
    dsimp only [ev, Pe]
    rw [show Pe ((fun p : CMNISTSample × ζ ↦ (p.2, cmnistY p.1, cmnistE p.1)) ⁻¹'
        (A ×ˢ {(y, eFin e)})) = _ from hme, ← lintegral_indicator hA]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ A
    · rw [show Prod.mk z ⁻¹' (A ×ˢ {(y, eFin e)}) = {(y, eFin e)} by ext p; simp [hz],
        Kernel.prod_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
        Set.indicator_of_mem hz]
    · rw [show Prod.mk z ⁻¹' (A ×ˢ {(y, eFin e)}) = ∅ by ext p; simp [hz],
        measure_empty, Set.indicator_of_notMem hz]
  have hev_sum (y e : Bool) {A : Set ζ} (hA : MeasurableSet A) :
      ev y e A = ∑ c : Bool, ∑ d : Fin 10, qZX (c, d) A *
        ENNReal.ofReal ((nw (c, decide (d.val < 5), y, eFin e, true) : ℝ) / 12000) := by
    dsimp only [ev, Pe]
    rw [encMeasure_def, Measure.compProd_apply ((hA.prod (measurableSet_singleton _)).preimage
        (by fun_prop)), lintegral_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single (y, eFin e, true)]
    · have hpre : Prod.mk (c, d, y, eFin e, true) ⁻¹'
          ((fun p : CMNISTSample × ζ ↦ (p.2, (cmnistY p.1, cmnistE p.1))) ⁻¹'
            (A ×ˢ {(y, eFin e)})) = A := by ext z; simp
      rw [Kernel.comap_apply, hpre, hP, cmnistReduce_mk]
      simp [cmnistX_mk]
    · rintro ⟨y', e', t'⟩ _ hr
      by_cases hye : y' = y ∧ e' = eFin e
      · have ht' : t' = false := by cases t' <;> simp_all
        rw [hP, cmnistReduce_mk, hye.1, hye.2, ht', h0]; simp
      · have hpre : Prod.mk (c, d, y', e', t') ⁻¹'
            ((fun p : CMNISTSample × ζ ↦ (p.2, (cmnistY p.1, cmnistE p.1))) ⁻¹'
              (A ×ˢ {(y, eFin e)})) = ∅ := by ext z; simp [hye]
        rw [Kernel.comap_apply, hpre, measure_empty, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hμZ_sum {A : Set ζ} (hA : MeasurableSet A) :
      μZ A = ∑ c : Bool, ∑ d : Fin 10, qZX (c, d) A * ENNReal.ofReal (((∑ y' : Bool,
        ∑ e' : Fin 3, ∑ t' : Bool, nw (c, decide (d.val < 5), y', e', t') : ℕ) : ℝ) / 12000) := by
    dsimp only [μZ, Pe]
    rw [Measure.map_apply measurable_snd hA, encMeasure_def,
      Measure.compProd_apply (hA.preimage measurable_snd), lintegral_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    have hpre (y' : Bool) (e' : Fin 3) (t' : Bool) :
        Prod.mk (c, d, y', e', t') ⁻¹' (Prod.snd ⁻¹' A) = A := rfl
    simp_rw [Kernel.comap_apply, hpre, cmnistX_mk, ← Finset.mul_sum, hP]
    congr 1; symm
    simp only [cmnistReduce_mk, Nat.cast_sum, Finset.sum_div]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  have hfY_meas (y : Bool) : Measurable (fY y) := κY.measurable_coe (measurableSet_singleton y)
  have hfE_meas (e : Bool) : Measurable (fE e) := κE.measurable_coe (measurableSet_singleton _)
  have hae_ratio {y₁ e₁ y₂ e₂ : Bool} {k m : ℕ} (hm : 0 < m)
      (hrat : ∀ c low, k * nw (c, low, y₁, eFin e₁, true) ≤ m * nw (c, low, y₂, eFin e₂, true)) :
      (fun z ↦ ENNReal.ofReal ((k : ℝ) / m) * (fY y₁ z * fE e₁ z)) ≤ᵐ[μZ]
        fun z ↦ fY y₂ z * fE e₂ z := by
    have hm_meas : Measurable fun z ↦ fY y₁ z * fE e₁ z := (hfY_meas y₁).mul (hfE_meas e₁)
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.mul hm_meas)
      fun A hA _ ↦ ?_
    rw [lintegral_const_mul _ hm_meas, ← hev_int y₁ e₁ hA, ← hev_int y₂ e₂ hA,
      hev_sum y₁ e₁ hA, hev_sum y₂ e₂ hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_right (ofReal_rat_mul_div_le hm (hrat c (decide (d.val < 5)))) _
  have hae_92 := hae_ratio (y₁ := false) (e₁ := true) (y₂ := false) (e₂ := false)
    (k := 9) (m := 2) (by norm_num) h1
  have hae_1627 := hae_ratio (y₁ := true) (e₁ := false) (y₂ := true) (e₂ := true)
    (k := 16) (m := 27) (by norm_num) h2
  have hae_lb (y : Bool) : (fun _ : ζ ↦ (1 : ℝ≥0∞)) ≤ᵐ[μZ]
      fun z ↦ ENNReal.ofReal 200 * (fY y z * fE true z) := by
    have hm : Measurable fun z ↦ fY y z * fE true z := (hfY_meas y).mul (hfE_meas true)
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun A hA _ ↦ ?_
    rw [setLIntegral_one A, lintegral_const_mul _ hm, ← hev_int y true hA, hμZ_sum hA,
      hev_sum y true hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_right
      (ofReal_div_le_nat_mul (by simpa [eFin] using h3 c (decide (d.val < 5)) y)) _
  obtain ⟨z, hz92, hz1627, hz0, hz1⟩ :=
    (hae_92.and (hae_1627.and ((hae_lb false).and (hae_lb true)))).exists
  dsimp only at hz92 hz1627 hz0 hz1
  have hy0_ne : fY false z ≠ 0 := fun h ↦ by simp [h] at hz0
  have hy1_ne : fY true z ≠ 0 := fun h ↦ by simp [h] at hz1
  have he1_ne : fE true z ≠ 0 := fun h ↦ by simp [h] at hz0
  have hle1 : ENNReal.ofReal (9 / 2) * fE true z ≤ fE false z := by
    rw [mul_left_comm] at hz92
    exact (ENNReal.mul_le_mul_iff_right hy0_ne (measure_ne_top (κY z) _)).mp hz92
  have hle2 : ENNReal.ofReal (16 / 27) * fE false z ≤ fE true z := by
    rw [mul_left_comm] at hz1627
    exact (ENNReal.mul_le_mul_iff_right hy1_ne (measure_ne_top (κY z) _)).mp hz1627
  have hchain : ENNReal.ofReal (8 / 3) * fE true z ≤ ENNReal.ofReal 1 * fE true z := by
    calc ENNReal.ofReal (8 / 3) * fE true z
        = ENNReal.ofReal (16 / 27) * (ENNReal.ofReal (9 / 2) * fE true z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (16 / 27) * fE false z := mul_le_mul_right hle1 _
      _ ≤ fE true z := hle2
      _ = ENNReal.ofReal 1 * fE true z := by simp
  have hbad := (ENNReal.mul_le_mul_iff_left he1_ne (measure_ne_top (κE z) _)).mp hchain
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hbad
  norm_num at hbad

/-- **Universal impossibility of sufficiency on y-CMNIST** (Section 4.2): for every measurable
latent space `ζ` and every Markov encoder `qZX`, the training sufficiency penalty
`I_{t=1}(Y; E | Z)` is strictly positive. -/
theorem ycmnist_suffReg_pos {ζ : Type*} [MeasurableSpace ζ] (qZX : Kernel (Bool × Fin 10) ζ)
    [IsMarkovKernel qZX] :
    0 < suffReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT ycmnistMeasure qZX := by
  rw [suffReg_def]
  exact ycmnist_condMutualInfoRV_Y_E_pos_of_core ycmnist_train_singleton_core
    (by decide) (by decide) (by decide) (by decide) qZX

/-- Finiteness of `suffReg` on y-CMNIST for every measurable latent space and Markov encoder. -/
theorem ycmnist_suffReg_ne_top {ζ : Type*} [MeasurableSpace ζ] (qZX : Kernel (Bool × Fin 10) ζ)
    [IsMarkovKernel qZX] :
    suffReg cmnistX measurable_cmnistX cmnistY cmnistE cmnistT ycmnistMeasure qZX ≠ ∞ := by
  rw [suffReg_def]; exact condMutualInfoRV_ne_top_of_finite_right _ _ _ _

/-- **Universal impossibility of sufficiency on full y-CMNIST**: for every measurable latent
space `ζ` and every Markov encoder `qZX`, `I(Y; E | Z) > 0` on `ycmnistMeasure`. -/
theorem ycmnist_encMeasure_condMutualInfoRV_Y_E_pos {ζ : Type*} [MeasurableSpace ζ]
    (qZX : Kernel (Bool × Fin 10) ζ) [IsMarkovKernel qZX] :
    0 < condMutualInfoRV (cmnistY ∘ Prod.fst) (cmnistE ∘ Prod.fst) Prod.snd
      (encMeasure ycmnistMeasure cmnistX measurable_cmnistX qZX) :=
  ycmnist_condMutualInfoRV_Y_E_pos_of_core ycmnistMeasure_singleton_core
    (by decide) (by decide) (by decide) (by decide) qZX

end CriteriaAndImpossibility

end Papers.arxiv_2106_03783
