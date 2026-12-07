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

public import Papers.arxiv_2106_03783.ConditionalKLAndGraphicalModels
public import Papers.arxiv_2106_03783.CriteriaAndPriorShift
public import Papers.arxiv_2106_03783.Defs
public import Papers.arxiv_2106_03783.FrameworkBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# General Loss Decomposition and Regularization Remarks (`arXiv:2106.03783v2`)

This module formalizes the Section 2.3 general loss decomposition and classifier minimization
identities (`generalLoss_eq_decomp`, `iInf_generalLoss_eq`) together with the Section 3.1, 3.2,
and 3.4 remarks and degeneracy witnesses of Federici, Tomioka, and Forré,
*"An Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`), using standard
Lean axioms.

## Main declarations

* `generalLoss_eq_decomp`, `iInf_generalLoss_eq`: Section 2.3 objective decomposition and
  classifier infimum attainment.
* `lossless_encoder_condMutualInfoRV_eq_zero`, `lossless_encoder_positive_testError`:
  Section 3.1 lossless deterministic encoder zero information loss and positive test error.
* `indepReg_zero_positive_testError_witness`: Section 3.2 witness showing zero independence
  regularization ($I_{t=1}(E; Z) = 0$) does not prevent positive latent and full test error.
* `sepReg_const_encoder_eq_zero`, `sepReg_only_const_witness`: Section 3.4 constant-encoder
  vanishing and degeneracy witness where $\mathcal{R}_{\mathrm{sep}}(q_{Z|X}) = 0$ forces
  `qZX` to be constant.

## Source correspondence

* Section 2.3 (`sections/neurips/framework.tex:117-120`): `generalLoss_eq_decomp`,
  `iInf_generalLoss_eq`.
* Sections 3.1, 3.2, 3.4 (`sections/neurips/criteria.tex:13, 25-26, 62`):
  `lossless_encoder_*`, `indepReg_zero_*`, `sepReg_*`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Section 2.3: General loss decomposition -/

section GeneralLoss

variable {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace ζ]

/-- **Section 2.3 objective decomposition**:
$\mathcal{L}(q_{Z|X}, q_{Y|Z}; \lambda) = I_{t=1}(X; Y \mid Z) +
\mathrm{KL}(p^{t=1}_{Y|Z} \Vert q_{Y|Z}) + \lambda \, \mathcal{R}(q_{Z|X})$. -/
theorem generalLoss_eq_decomp
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ] (lam : ℝ≥0) (reg : Kernel α ζ → ℝ≥0∞) :
    generalLoss X hX Y T P qZX qYZ lam reg =
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX qZX) +
        condKlDiv ((encMeasure (trainMeasure T P) X hX qZX).map Prod.snd)
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)) qYZ +
        (lam : ℝ≥0∞) * reg qZX := by
  rw [generalLoss_def, train_condMutualInfoRV_add_condKlDiv_eq_encLatentKlDiv X hX Y T P hY qZX qYZ]

/-- **Section 2.3 classifier minimization**: for fixed encoder `qZX`, minimizing `generalLoss`
over Markov latent classifiers `qYZ` yields $I_{t=1}(X; Y \mid Z) + \lambda\,\mathcal{R}(q_{Z|X})$,
attained at `condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)`. -/
theorem iInf_generalLoss_eq
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (T : Ω → Bool) (P : Measure Ω)
    (hY : AEMeasurable Y P) (qZX : Kernel α ζ) [IsMarkovKernel qZX]
    (lam : ℝ≥0) (reg : Kernel α ζ → ℝ≥0∞) :
    (⨅ (qYZ : Kernel ζ β) (_ : IsMarkovKernel qYZ), generalLoss X hX Y T P qZX qYZ lam reg) =
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX qZX) +
        (lam : ℝ≥0∞) * reg qZX ∧
      generalLoss X hX Y T P qZX
          (condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)) lam reg =
        condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
            (encMeasure (trainMeasure T P) X hX qZX) +
          (lam : ℝ≥0∞) * reg qZX := by
  let qOpt : Kernel ζ β :=
    condDistrib (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX)
  have hopt : generalLoss X hX Y T P qZX qOpt lam reg =
      condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX qZX) +
        (lam : ℝ≥0∞) * reg qZX := by
    rw [generalLoss_eq_decomp X hX Y T P hY qZX qOpt lam reg, condKlDiv_self, add_zero]
  refine ⟨le_antisymm ?_ ?_, hopt⟩
  · exact (iInf₂_le qOpt (inferInstance : IsMarkovKernel qOpt)).trans_eq hopt
  · refine le_iInf₂ fun qYZ _ ↦ ?_
    rw [generalLoss_eq_decomp X hX Y T P hY qZX qYZ lam reg]
    gcongr; exact le_self_add

end GeneralLoss

/-! ### Sections 3.1, 3.2, 3.4: Regularization remarks and witnesses -/

section CriteriaRemarks

/-- **Section 3.1 lossless encoder zero information loss**: any injective measurable deterministic
encoder $Z = g(X)$ between standard Borel spaces loses zero predictive information, i.e.,
$I(X; Y \mid Z) = 0$ under `encMeasure P X hX (Kernel.deterministic g hg)`. -/
theorem lossless_encoder_condMutualInfoRV_eq_zero {Ω α β ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace ζ] [StandardBorelSpace ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (g : α → ζ) (hg : Measurable g) (hg_inj : Function.Injective g) :
    condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd
      (encMeasure P X hX (Kernel.deterministic g hg)) = 0 := by
  by_cases hP0 : P = 0
  · subst hP0
    have hPe0 : encMeasure (0 : Measure Ω) X hX (Kernel.deterministic g hg) = 0 := by
      rw [encMeasure_def, Measure.compProd_zero_left]
    rw [condMutualInfoRV_congr_measure _ _ _ hPe0, condMutualInfoRV_zero_measure]
  · have hPpos : P Set.univ ≠ 0 := fun h0 ↦ hP0 (Measure.measure_univ_eq_zero.mp h0)
    let P1 : Measure Ω := (P Set.univ)⁻¹ • P
    have hP1 : IsProbabilityMeasure P1 := ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hPpos (measure_ne_top P _)]⟩
    let Pe := encMeasure P X hX (Kernel.deterministic g hg)
    let Pe1 := encMeasure P1 X hX (Kernel.deterministic g hg)
    have hPe_eq : Pe = P Set.univ • Pe1 := by
      dsimp only [Pe, Pe1, P1]
      rw [encMeasure_def, encMeasure_def, Measure.compProd_smul_left, smul_smul,
        ENNReal.mul_inv_cancel hPpos (measure_ne_top P _), one_smul]
    have hfin_smul : IsFiniteMeasure (P Set.univ • Pe1) :=
      ⟨by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (measure_lt_top P _) (measure_lt_top Pe1 _)⟩
    obtain ⟨gInv, hgInv, hgInv_comp⟩ :=
      (hg.measurableEmbedding hg_inj).exists_measurable_extend measurable_id (fun _ ↦ inferInstance)
    have hXae1 : (X ∘ Prod.fst : Ω × ζ → α) =ᵐ[Pe1] (gInv ∘ Prod.snd) := by
      filter_upwards [snd_ae_eq_encMeasure_deterministic P1 X hX g hg] with p hp
      change X p.1 = gInv p.2; rw [hp]; exact (congrFun hgInv_comp (X p.1)).symm
    have hY_Pe1 : AEMeasurable (Y ∘ Prod.fst) Pe1 :=
      (hY.mono_ac (Measure.smul_absolutelyContinuous)).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_fst_encMeasure P1 X hX _)
    have h0_gInv : condMutualInfoRV (Y ∘ Prod.fst) (gInv ∘ Prod.snd) Prod.snd Pe1 = 0 := by
      simpa [Function.comp_def] using condMutualInfoRV_eq_zero_of_indepFun_of_comp hY_Pe1
        measurable_snd.aemeasurable (aemeasurable_const (b := ())) (hgInv.comp measurable_fst)
        (indepFun_const_left () _)
    have h0_Pe1 : condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd Pe1 = 0 := by
      have hmap : Measure.map (fun p ↦ (p.2, ((Y ∘ Prod.fst) p, (X ∘ Prod.fst) p))) Pe1 =
          Measure.map (fun p ↦ (p.2, ((Y ∘ Prod.fst) p, (gInv ∘ Prod.snd) p))) Pe1 :=
        Measure.map_congr (hXae1.mono fun p hp ↦ by simp only [hp])
      rw [condMutualInfoRV_comm (hX.comp measurable_fst).aemeasurable hY_Pe1
          measurable_snd.aemeasurable, condMutualInfoRV_eq_of_map_eq hmap]
      exact h0_gInv
    change condMutualInfoRV (X ∘ Prod.fst) (Y ∘ Prod.fst) Prod.snd Pe = 0
    rw [condMutualInfoRV_congr_measure _ _ _ hPe_eq,
      condMutualInfoRV_smul (P Set.univ) Pe1 (hX.comp measurable_fst).aemeasurable hY_Pe1
        measurable_snd.aemeasurable,
      h0_Pe1, mul_zero]

/-- **Section 3.1 remark**: any lossless (injective) deterministic encoder
`qZX = Kernel.deterministic g hg` paired with an optimal latent training classifier `qYZ` yields
zero training error, strictly positive test error, and strictly positive latent test error
whenever selection induces concept shift $I(Y; T \mid X) > 0$. -/
theorem lossless_encoder_positive_testError {Ω α β ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace ζ] [StandardBorelSpace ζ]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} {T : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hT : Measurable T)
    (g : α → ζ) (hg : Measurable g) (hg_inj : Function.Injective g)
    (qYZ : Kernel ζ β) [IsMarkovKernel qYZ]
    (hcmi : 0 < condMutualInfoRV Y T X P)
    (hopt : condKlDiv
        ((encMeasure (trainMeasure T P) X hX (Kernel.deterministic g hg)).map Prod.snd)
        (condDistrib (Y ∘ Prod.fst) Prod.snd
          (encMeasure (trainMeasure T P) X hX (Kernel.deterministic g hg))) qYZ = 0) :
    trainError X Y T P (inducedModel (Kernel.deterministic g hg) qYZ) = 0 ∧
      0 < testError X Y T P (inducedModel (Kernel.deterministic g hg) qYZ) ∧
      0 < condKlDiv
        ((encMeasure (testMeasure T P) X hX (Kernel.deterministic g hg)).map Prod.snd)
        (condDistrib (Y ∘ Prod.fst) Prod.snd
          (encMeasure (testMeasure T P) X hX (Kernel.deterministic g hg))) qYZ := by
  have htr_loss := lossless_encoder_condMutualInfoRV_eq_zero X hX Y (trainMeasure T P)
    (hY.mono_ac (trainMeasure_ac T P)) g hg hg_inj
  have hte_loss := lossless_encoder_condMutualInfoRV_eq_zero X hX Y (testMeasure T P)
    (hY.mono_ac (testMeasure_ac T P)) g hg hg_inj
  have htrain : trainError X Y T P (inducedModel (Kernel.deterministic g hg) qYZ) = 0 := by
    rw [trainError_inducedModel_deterministic_eq_decomposition X hX Y T P hY g hg qYZ,
      htr_loss, hopt, add_zero]
  have htest := testError_pos_of_condMutualInfoRV_pos_of_trainError_eq_zero hX.aemeasurable hY hT
    (inducedModel (Kernel.deterministic g hg) qYZ) hcmi htrain
  have hlat_test : 0 < condKlDiv
      ((encMeasure (testMeasure T P) X hX (Kernel.deterministic g hg)).map Prod.snd)
      (condDistrib (Y ∘ Prod.fst) Prod.snd
        (encMeasure (testMeasure T P) X hX (Kernel.deterministic g hg))) qYZ := by
    rwa [testError_inducedModel_deterministic_eq_decomposition X hX Y T P hY g hg qYZ,
      hte_loss, zero_add] at htest
  exact ⟨htrain, htest, hlat_test⟩

/-- Base feature-target distribution shared across regularization and non-vacuity witnesses. -/
def indepWitnessBaseW (p : Bool × Bool) : ℝ :=
  (1 / 2 : ℝ) * (if p.1 = p.2 then 3 / 4 else 1 / 4)

/-- Unfolding of `indepWitnessBaseW`. -/
theorem indepWitnessBaseW_def (p : Bool × Bool) :
    indepWitnessBaseW p = (1 / 2 : ℝ) * (if p.1 = p.2 then 3 / 4 else 1 / 4) := by rfl

/-- `PMF` associated with `indepWitnessBaseW`. -/
def indepWitnessBasePMF : PMF (Bool × Bool) :=
  mkFintypePMF indepWitnessBaseW (fun p ↦ by dsimp [indepWitnessBaseW]; split_ifs <;> norm_num)
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, indepWitnessBaseW]; norm_num)

/-- Real evaluation of `indepWitnessBasePMF`. -/
theorem indepWitnessBasePMF_def (p : Bool × Bool) :
    (indepWitnessBasePMF p).toReal = indepWitnessBaseW p := by
  rw [indepWitnessBasePMF, mkFintypePMF_real]

private def indepWitnessPMF : PMF ((Bool × Bool) × Bool) :=
  prodPMF indepWitnessBasePMF (boolPMF (3 / 4) (by norm_num) (by norm_num))

private lemma indepWitnessPMF_real (ω : (Bool × Bool) × Bool) :
    (indepWitnessPMF ω).toReal =
      indepWitnessBaseW ω.1 * (if ω.2 = false then 3 / 4 else 1 / 4) := by
  rw [indepWitnessPMF, prodPMF_real_apply, indepWitnessBasePMF, mkFintypePMF_real, boolPMF_real]
  cases ω.2 <;> norm_num

/-- **Section 3.2 independence remark**: enforcing independence ($I_{t=1}(E; Z) = 0$) does
not guarantee low test error and can strictly increase latent concept shift
($0 = I(Y; T \mid X) < I_{P_e}(Y; T \mid Z)$), causing positive latent and full test error for
every latent classifier `qYZ`. -/
theorem indepReg_zero_positive_testError_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool × Bool) (hX : Measurable X) (Y E N T : Ω → Bool) (f : Bool × Bool → Bool)
      (qZX : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel qZX),
      Measurable Y ∧ Measurable E ∧ Measurable N ∧ Measurable f ∧
      T = (fun ω ↦ f (E ω, N ω)) ∧
      (N ⟂ᵢ[P] fun ω ↦ (X ω, (Y ω, E ω))) ∧
      0 < selectionMinWeight T P ∧
      indepReg X hX E T P qZX = 0 ∧
      condMutualInfoRV Y T X P = 0 ∧
      0 < condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd (encMeasure P X hX qZX) ∧
      (let Pe_tr := encMeasure (trainMeasure T P) X hX qZX
       let Pe_te := encMeasure (testMeasure T P) X hX qZX
       let qYZOpt := condDistrib (Y ∘ Prod.fst) Prod.snd Pe_tr
       condKlDiv (Pe_tr.map Prod.snd) (condDistrib (Y ∘ Prod.fst) Prod.snd Pe_tr) qYZOpt = 0 ∧
       0 < condKlDiv (Pe_te.map Prod.snd) (condDistrib (Y ∘ Prod.fst) Prod.snd Pe_te) qYZOpt) ∧
      ∀ (qYZ : Kernel Bool Bool) [IsMarkovKernel qYZ],
        0 < testError X Y T P (inducedModel qZX qYZ) := by
  let X : (Bool × Bool) × Bool → Bool × Bool := Prod.fst
  let E : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.1
  let Y : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2
  let N : (Bool × Bool) × Bool → Bool := Prod.snd
  let f : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let T : (Bool × Bool) × Bool → Bool := fun ω ↦ f (E ω, N ω)
  let g : Bool × Bool → Bool := fun x ↦ xor x.1 x.2
  let qZX : Kernel (Bool × Bool) Bool := Kernel.deterministic g Measurable.of_discrete
  have hm (b : Bool) : indepWitnessPMF.toMeasure (T ⁻¹' {b}) = (2⁻¹ : ℝ≥0∞) := by
    have hreal : indepWitnessPMF.toMeasure.real (T ⁻¹' {b}) = ((2⁻¹ : ℝ≥0) : ℝ) := by
      rw [pmf_real_pre₁]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, indepWitnessPMF_real, T, f, E, N,
        indepWitnessBaseW]
      cases b <;> norm_num
    simpa [ENNReal.coe_inv] using measure_eq_of_real_eq hreal
  have hsel_pos : 0 < selectionMinWeight T indepWitnessPMF.toMeasure := by
    rw [selectionMinWeight_def, hm false, hm true, min_self]; norm_num
  have : IsProbabilityMeasure (trainMeasure T indepWitnessPMF.toMeasure) :=
    isProbabilityMeasure_trainMeasure (by rw [hm true]; norm_num)
  have : IsProbabilityMeasure (testMeasure T indepWitnessPMF.toMeasure) :=
    isProbabilityMeasure_testMeasure (by rw [hm false]; norm_num)
  have hindep_reg : indepReg X measurable_fst E T indepWitnessPMF.toMeasure qZX = 0 := by
    rw [indepReg_def, mutualInfoRV_def]
    change mutualInfo ((encMeasure (trainMeasure T indepWitnessPMF.toMeasure) X measurable_fst
      (Kernel.deterministic g Measurable.of_discrete)).map (fun p ↦ (E p.1, p.2))) = 0
    rw [map_encMeasure_deterministic
        (trainMeasure T indepWitnessPMF.toMeasure) X measurable_fst g Measurable.of_discrete
        (fun ω z ↦ (E ω, z)) Measurable.of_discrete,
      ← mutualInfoRV_def, mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
    refine indepFun_of_real_eq Measurable.of_discrete Measurable.of_discrete fun e z ↦ ?_
    simp only [trainMeasure_def, cond_pmf_real_pre₁, cond_pmf_real_pre₂, Fintype.sum_prod_type,
      Fintype.sum_bool, indepWitnessPMF_real, T, f, g, X, E, N, indepWitnessBaseW]
    cases e <;> cases z <;> norm_num
  have hcmiX : condMutualInfoRV Y T X indepWitnessPMF.toMeasure = 0 := by
    rw [condMutualInfoRV_eq_zero_iff_fintype Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable measurable_fst.aemeasurable]
    intro y t x
    simp only [pmf_real_pre₁, pmf_real_pre₂, pmf_real_pre₃, Fintype.sum_prod_type,
      Fintype.sum_bool, indepWitnessPMF_real, Y, E, N, T, f, indepWitnessBaseW]
    rcases x with ⟨_ | _, _ | _⟩ <;> cases y <;> cases t <;> norm_num
  have hmapZ :
      (encMeasure indepWitnessPMF.toMeasure X measurable_fst qZX).map
        (fun p ↦ (Prod.snd p, ((Y ∘ Prod.fst) p, (T ∘ Prod.fst) p))) =
      indepWitnessPMF.toMeasure.map (fun ω ↦ (g (X ω), (Y ω, T ω))) :=
    map_encMeasure_deterministic indepWitnessPMF.toMeasure X measurable_fst g
      Measurable.of_discrete (fun ω z ↦ (z, (Y ω, T ω))) Measurable.of_discrete
  have hcmiZ_pos : 0 < condMutualInfoRV (Y ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd
      (encMeasure indepWitnessPMF.toMeasure X measurable_fst qZX) := by
    rw [condMutualInfoRV_eq_of_map_eq hmapZ]
    refine condMutualInfoRV_pos_of_fintype_witness Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable false false false ?_
    simp only [pmf_real_pre₁, pmf_real_pre₂, pmf_real_pre₃, Fintype.sum_prod_type,
      Fintype.sum_bool, indepWitnessPMF_real, g, X, Y, E, N, T, f, indepWitnessBaseW]
    norm_num
  let Pe_tr := encMeasure (trainMeasure T indepWitnessPMF.toMeasure) X measurable_fst qZX
  let Pe_te := encMeasure (testMeasure T indepWitnessPMF.toMeasure) X measurable_fst qZX
  let qYZOpt := condDistrib (Y ∘ Prod.fst) Prod.snd Pe_tr
  have hlat_tr : condKlDiv (Pe_tr.map Prod.snd)
      (condDistrib (Y ∘ Prod.fst) Prod.snd Pe_tr) qYZOpt = 0 := condKlDiv_self _ _
  have hlat_te : 0 < condKlDiv (Pe_te.map Prod.snd)
      (condDistrib (Y ∘ Prod.fst) Prod.snd Pe_te) qYZOpt := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hZ_te_pos : (Pe_te.map Prod.snd) {false} ≠ 0 := by
      intro h0'
      have hr : (Pe_te.map (fun p : ((Bool × Bool) × Bool) × Bool ↦ p.2)).real {false} = 0 := by
        rw [Measure.real, h0', ENNReal.toReal_zero]
      rw [map_encMeasure_det_singleton_real (testMeasure T indepWitnessPMF.toMeasure) X
          measurable_fst g Measurable.of_discrete (fun _ z ↦ z) measurable_snd false,
        testMeasure_def, cond_pmf_real_pre] at hr
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, indepWitnessPMF_real, T, f, g, X, E,
        N, indepWitnessBaseW] at hr
      norm_num at hr
    have hprod : Pe_te.map (fun p ↦ (p.2, (Y ∘ Prod.fst) p)) {(false, false)} *
          Pe_tr.map Prod.snd {false} =
        Pe_te.map Prod.snd {false} *
          Pe_tr.map (fun p ↦ (p.2, (Y ∘ Prod.fst) p)) {(false, false)} := by
      rw [compProd_condDistrib_singleton (μ := Pe_te) measurable_snd.aemeasurable
          (Measurable.of_discrete.comp measurable_fst).aemeasurable false false,
        compProd_condDistrib_singleton (μ := Pe_tr) measurable_snd.aemeasurable
          (Measurable.of_discrete.comp measurable_fst).aemeasurable false false,
        ← condDistrib_eq_of_condKlDiv_eq_zero h0 hZ_te_pos]
      ring
    have hreal := congrArg ENNReal.toReal hprod
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← Measure.real,
      ← Measure.real] at hreal
    change (Pe_te.map (fun p ↦ (p.2, Y p.1))).real {(false, false)} *
        (Pe_tr.map (fun p ↦ p.2)).real {false} =
      (Pe_te.map (fun p ↦ p.2)).real {false} *
        (Pe_tr.map (fun p ↦ (p.2, Y p.1))).real {(false, false)} at hreal
    rw [map_encMeasure_det_singleton_real _ X measurable_fst g Measurable.of_discrete
        (fun ω z ↦ (z, Y ω)) Measurable.of_discrete (false, false),
      map_encMeasure_det_singleton_real _ X measurable_fst g Measurable.of_discrete
        (fun _ z ↦ z) measurable_snd false,
      map_encMeasure_det_singleton_real _ X measurable_fst g Measurable.of_discrete
        (fun _ z ↦ z) measurable_snd false,
      map_encMeasure_det_singleton_real _ X measurable_fst g Measurable.of_discrete
        (fun ω z ↦ (z, Y ω)) Measurable.of_discrete (false, false),
      testMeasure_def, trainMeasure_def, cond_pmf_real_pre, cond_pmf_real_pre,
      cond_pmf_real_pre, cond_pmf_real_pre] at hreal
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, indepWitnessPMF_real, T, f, g, X, E, Y, N,
      indepWitnessBaseW] at hreal
    norm_num at hreal
  have htest_all : ∀ (qYZ : Kernel Bool Bool) [IsMarkovKernel qYZ],
      0 < testError X Y T indepWitnessPMF.toMeasure (inducedModel qZX qYZ) := by
    intro qYZ _
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [testError_def, condKlDivRV_def] at h0
    have hpos_te (x : Bool × Bool) : (testMeasure T indepWitnessPMF.toMeasure).map X {x} ≠ 0 := by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
      intro h0'
      have hr : (testMeasure T indepWitnessPMF.toMeasure).real {ω | X ω = x} = 0 := by
        rw [Measure.real, show {ω | X ω = x} = X ⁻¹' {x} from rfl, h0', ENNReal.toReal_zero]
      rw [testMeasure_def, cond_pmf_real_pre] at hr
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, indepWitnessPMF_real, T, f, X, E, N,
        indepWitnessBaseW] at hr
      rcases x with ⟨_ | _, _ | _⟩ <;> norm_num at hr
    have hcd_eq : condDistrib Y X (testMeasure T indepWitnessPMF.toMeasure) (false, false) {false} =
        condDistrib Y X (testMeasure T indepWitnessPMF.toMeasure) (true, true) {false} := by
      rw [condDistrib_eq_of_condKlDiv_eq_zero h0 (hpos_te (false, false)),
        condDistrib_eq_of_condKlDiv_eq_zero h0 (hpos_te (true, true)),
        inducedModel_deterministic, inducedModel_deterministic]
      rfl
    have hrel : (testMeasure T indepWitnessPMF.toMeasure).map X {(true, true)} *
          (testMeasure T indepWitnessPMF.toMeasure).map (fun ω ↦ (X ω, Y ω))
            {((false, false), false)} =
        (testMeasure T indepWitnessPMF.toMeasure).map X {(false, false)} *
          (testMeasure T indepWitnessPMF.toMeasure).map (fun ω ↦ (X ω, Y ω))
            {((true, true), false)} := by
      have hff := compProd_condDistrib_singleton (μ := testMeasure T indepWitnessPMF.toMeasure)
        measurable_fst.aemeasurable (Measurable.of_discrete (f := Y)).aemeasurable
        (false, false) false
      have htt := compProd_condDistrib_singleton (μ := testMeasure T indepWitnessPMF.toMeasure)
        measurable_fst.aemeasurable (Measurable.of_discrete (f := Y)).aemeasurable
        (true, true) false
      rw [hff, htt, hcd_eq]; ring
    have hreal := congrArg ENNReal.toReal hrel
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← Measure.real,
      ← Measure.real] at hreal
    change (Measure.map X (testMeasure T indepWitnessPMF.toMeasure)).real {(true, true)} *
        (Measure.map (fun ω ↦ (X ω, Y ω))
          (testMeasure T indepWitnessPMF.toMeasure)).real {((false, false), false)} =
      (Measure.map X (testMeasure T indepWitnessPMF.toMeasure)).real {(false, false)} *
        (Measure.map (fun ω ↦ (X ω, Y ω))
          (testMeasure T indepWitnessPMF.toMeasure)).real {((true, true), false)} at hreal
    simp only [Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)] at hreal
    rw [← Measure.real, ← Measure.real, ← Measure.real, ← Measure.real,
      show X ⁻¹' {(true, true)} = {ω | X ω = (true, true)} from rfl,
      show X ⁻¹' {(false, false)} = {ω | X ω = (false, false)} from rfl,
      show (fun ω ↦ (X ω, Y ω)) ⁻¹' {((false, false), false)} =
        {ω | (X ω, Y ω) = ((false, false), false)} from rfl,
      show (fun ω ↦ (X ω, Y ω)) ⁻¹' {((true, true), false)} =
        {ω | (X ω, Y ω) = ((true, true), false)} from rfl,
      testMeasure_def, cond_pmf_real_pre, cond_pmf_real_pre, cond_pmf_real_pre,
      cond_pmf_real_pre] at hreal
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, indepWitnessPMF_real, T, f, X, E, Y, N,
      indepWitnessBaseW] at hreal
    norm_num at hreal
  exact ⟨(Bool × Bool) × Bool, inferInstance, indepWitnessPMF.toMeasure, inferInstance, X,
    measurable_fst, Y, E, N, T, f, qZX, inferInstance, Measurable.of_discrete,
    Measurable.of_discrete, measurable_snd, Measurable.of_discrete, rfl,
    indepFun_snd_comp_fst indepWitnessBasePMF _ (fun q ↦ (q, (q.2, q.1)))
      Measurable.of_discrete,
    hsel_pos, hindep_reg, hcmiX, hcmiZ_pos, ⟨hlat_tr, hlat_te⟩, htest_all⟩

/-- **Section 3.4 constant-encoder remark**: any constant deterministic encoder
`qZX = Kernel.deterministic (fun _ ↦ c) measurable_const` achieves zero separation and zero
independence regularization ($\mathcal{R}_{\mathrm{sep}} = 0$ and $\mathcal{R}_{\mathrm{ind}} = 0$).
-/
theorem sepReg_const_encoder_eq_zero {Ω α β ε ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε]
    [MeasurableSpace ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → α) (hX : Measurable X) (Y : Ω → β) (E : Ω → ε) (T : Ω → Bool)
    (P : Measure Ω) [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hE : AEMeasurable E P) (c : ζ) :
    let qZX : Kernel α ζ := Kernel.deterministic (fun _ ↦ c) measurable_const
    sepReg X hX Y E T P qZX = 0 ∧ indepReg X hX E T P qZX = 0 := by
  intro qZX
  by_cases hT0 : P (T ⁻¹' {true}) = 0
  · have hPe := encMeasure_train_eq_zero hX qZX hT0
    refine ⟨?_, ?_⟩
    · rw [sepReg_def, condMutualInfoRV_congr_measure _ _ _ hPe, condMutualInfoRV_zero_measure]
    · rw [indepReg_def, mutualInfoRV_def, hPe, Measure.map_zero, mutualInfo_zero]
  · have : IsProbabilityMeasure (trainMeasure T P) := isProbabilityMeasure_trainMeasure hT0
    let Pe := encMeasure (trainMeasure T P) X hX qZX
    have hs : MeasurableSet (Set.univ ×ˢ ({c}ᶜ : Set ζ) : Set (Ω × ζ)) :=
      MeasurableSet.univ.prod (measurableSet_singleton c).compl
    have hZae : (Prod.snd : Ω × ζ → ζ) =ᵐ[Pe] fun _ ↦ c := by
      rw [Filter.EventuallyEq, ae_iff]
      change Pe {p : Ω × ζ | p.2 ≠ c} = 0
      rw [show {p : Ω × ζ | p.2 ≠ c} = Set.univ ×ˢ ({c}ᶜ : Set ζ) by ext ⟨ω, z⟩; simp,
        show Pe = encMeasure (trainMeasure T P) X hX qZX from rfl,
        encMeasure_def, Measure.compProd_apply hs]
      refine lintegral_eq_zero_iff' (Kernel.measurable_kernel_prodMk_left hs).aemeasurable
        |>.mpr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Kernel.comap_apply, Kernel.deterministic_apply,
        Measure.dirac_apply' _ (measurable_prodMk_left hs)]
      simp
    have hqmp := quasiMeasurePreserving_fst_encMeasure (trainMeasure T P) X hX qZX
    have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe :=
      (hY.mono_ac (trainMeasure_ac T P)).comp_quasiMeasurePreserving hqmp
    have hE_Pe : AEMeasurable (E ∘ Prod.fst) Pe :=
      (hE.mono_ac (trainMeasure_ac T P)).comp_quasiMeasurePreserving hqmp
    refine ⟨?_, ?_⟩
    · have hmap_sep : Pe.map (fun p : Ω × ζ ↦ ((Y ∘ Prod.fst) p, ((E ∘ Prod.fst) p, p.2))) =
          Pe.map (fun p : Ω × ζ ↦ ((Y ∘ Prod.fst) p, ((E ∘ Prod.fst) p, c))) :=
        Measure.map_congr (hZae.mono fun p hp ↦ by dsimp only; rw [hp])
      rw [sepReg_def, condMutualInfoRV_eq_of_map_eq hmap_sep]
      exact condMutualInfoRV_const_right c hE_Pe hY_Pe
    · have hmap_ind : Pe.map (fun p : Ω × ζ ↦ ((E ∘ Prod.fst) p, p.2)) =
          Pe.map (fun p : Ω × ζ ↦ ((E ∘ Prod.fst) p, c)) :=
        Measure.map_congr (hZae.mono fun p hp ↦ by dsimp only; rw [hp])
      rw [indepReg_def, mutualInfoRV_def, hmap_ind, ← mutualInfoRV_def,
        mutualInfoRV_eq_zero_iff_indepFun hE_Pe aemeasurable_const]
      exact indepFun_const_right (E ∘ Prod.fst) c

private def sepWitnessW (ω : Fin 3 × Bool × Bool) : ℝ :=
  match ω with
  | (0, false, false) => 1 / 4
  | (1, false, true) => 1 / 4
  | (0, true, false) => 1 / 16
  | (2, true, false) => 3 / 16
  | (2, true, true) => 1 / 4
  | _ => 0

private def sepWitnessPMF : PMF (Fin 3 × Bool × Bool) :=
  mkFintypePMF sepWitnessW
    (fun ⟨x, y, e⟩ ↦ by fin_cases x <;> cases y <;> cases e <;> norm_num [sepWitnessW])
    (by simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, sepWitnessW]
        norm_num)

private lemma sepWitness_compProd_singleton_bool {ζ : Type*} [MeasurableSpace ζ]
    (μ : Measure Bool) [SFinite μ] (κ₁ : Kernel Bool Bool) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel Bool ζ) [IsSFiniteKernel κ₂] (y e : Bool) {s : Set ζ} (hs : MeasurableSet s) :
    (μ ⊗ₘ (κ₁ ×ₖ κ₂)) ({y} ×ˢ ({e} ×ˢ s)) = μ {y} * (κ₁ y {e} * κ₂ y s) := by
  have hs' : MeasurableSet ({y} ×ˢ ({e} ×ˢ s) : Set (Bool × Bool × ζ)) :=
    MeasurableSet.of_discrete.prod (MeasurableSet.of_discrete.prod hs)
  rw [Measure.compProd_apply hs', lintegral_fintype]
  refine (Finset.sum_eq_single y (fun y' _ hy' ↦ ?_)
    (fun hy ↦ absurd (Finset.mem_univ y) hy)).trans ?_
  · rw [show Prod.mk y' ⁻¹' ({y} ×ˢ ({e} ×ˢ s)) = ∅ by ext p; simp [hy']]; simp
  · rw [show Prod.mk y ⁻¹' ({y} ×ˢ ({e} ×ˢ s)) = {e} ×ˢ s by ext p; simp,
      Kernel.prod_apply, Measure.prod_prod, mul_comm]

/-- **Section 3.4 separation degeneracy witness**: there exists a non-degenerate distribution
(with positive target-feature mutual information $I_{t=1}(Y; X) > 0$) on which **every**
measurable encoder `qZX : Kernel (Fin 3) ζ` satisfying $\mathcal{R}_{\mathrm{sep}}(q_{Z|X}) = 0$
is constant (`∀ x, qZX x = qZX 0`) and carries zero target information ($I(Y; Z) = 0$). -/
theorem sepReg_only_const_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 3) (hX : Measurable X) (Y E T : Ω → Bool),
      Measurable Y ∧ Measurable E ∧ Measurable T ∧
      0 < selectionMaxWeight T P ∧
      0 < mutualInfoRV Y X (trainMeasure T P) ∧
      ∀ {ζ : Type*} [MeasurableSpace ζ] [StandardBorelSpace ζ] [Nonempty ζ]
        (qZX : Kernel (Fin 3) ζ) [IsMarkovKernel qZX],
        sepReg X hX Y E T P qZX = 0 →
        (∀ x : Fin 3, qZX x = qZX 0) ∧
          mutualInfoRV (Y ∘ Prod.fst) Prod.snd (encMeasure (trainMeasure T P) X hX qZX) = 0 := by
  let X : Fin 3 × Bool × Bool → Fin 3 := Prod.fst
  let Y : Fin 3 × Bool × Bool → Bool := fun ω ↦ ω.2.1
  let E : Fin 3 × Bool × Bool → Bool := fun ω ↦ ω.2.2
  let T : Fin 3 × Bool × Bool → Bool := fun _ ↦ true
  have htr : trainMeasure T sepWitnessPMF.toMeasure = sepWitnessPMF.toMeasure := by
    rw [trainMeasure_def, show T ⁻¹' {true} = Set.univ by ext ω; simp [T],
      ProbabilityTheory.cond_univ]
  have hmiYX_pos : 0 < mutualInfoRV Y X (trainMeasure T sepWitnessPMF.toMeasure) := by
    rw [htr]
    refine mutualInfoRV_pos_of_fintype_witness Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable (measurableSet_singleton false)
      (measurableSet_singleton (0 : Fin 3)) ?_
    simp only [pmf_real_pre₁, pmf_real_pre₂, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, sepWitnessPMF, mkFintypePMF_real, X, Y, sepWitnessW]
    norm_num
  refine ⟨Fin 3 × Bool × Bool, inferInstance, sepWitnessPMF.toMeasure, inferInstance, X,
    Measurable.of_discrete, Y, E, T, Measurable.of_discrete, Measurable.of_discrete,
    measurable_const, selectionMaxWeight_pos measurable_const, hmiYX_pos, ?_⟩
  intro ζ _ _ _ qZX _ hsep
  let Pe := encMeasure sepWitnessPMF.toMeasure X Measurable.of_discrete qZX
  have hPe_eq : encMeasure (trainMeasure T sepWitnessPMF.toMeasure) X Measurable.of_discrete qZX =
      Pe := congrArg (fun m ↦ encMeasure m X Measurable.of_discrete qZX) htr
  rw [sepReg_def] at hsep
  rw [condMutualInfoRV_congr_measure _ _ _ hPe_eq] at hsep
  have hqmp := quasiMeasurePreserving_fst_encMeasure sepWitnessPMF.toMeasure X
    Measurable.of_discrete qZX
  have hE_Pe : AEMeasurable (E ∘ Prod.fst) Pe :=
    Measurable.of_discrete.aemeasurable.comp_quasiMeasurePreserving hqmp
  have hY_Pe : AEMeasurable (Y ∘ Prod.fst) Pe :=
    Measurable.of_discrete.aemeasurable.comp_quasiMeasurePreserving hqmp
  have hmap := (condMutualInfoRV_eq_zero_iff_map_eq hE_Pe measurable_snd.aemeasurable hY_Pe).mp hsep
  have hYE_mass (y e : Bool) : Pe.map (fun p ↦ (Y p.1, E p.1)) {(y, e)} = (4⁻¹ : ℝ≥0∞) := by
    have hfst : Pe.map (fun p ↦ (Y p.1, E p.1)) =
        sepWitnessPMF.toMeasure.map (fun ω ↦ (Y ω, E ω)) := by
      change Pe.map ((fun ω ↦ (Y ω, E ω)) ∘ Prod.fst) = _
      rw [← Measure.map_map Measurable.of_discrete measurable_fst]
      change Pe.fst.map _ = _; rw [fst_encMeasure]
    rw [hfst]
    have hreal : (sepWitnessPMF.toMeasure.map (fun ω ↦ (Y ω, E ω))).real {(y, e)} =
        ((4⁻¹ : ℝ≥0) : ℝ) := by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        ← Measure.real, show (fun ω ↦ (Y ω, E ω)) ⁻¹' {(y, e)} = Y ⁻¹' {y} ∩ E ⁻¹' {e} by
          ext ω; simp, pmf_real_pre₂]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, sepWitnessPMF,
        mkFintypePMF_real, Y, E, sepWitnessW]
      cases y <;> cases e <;> norm_num
    simpa [ENNReal.coe_inv] using measure_eq_of_real_eq hreal
  have hsum_eval (y e : Bool) {s : Set ζ} (hs : MeasurableSet s) :
      (∑ ω : Fin 3 × Bool × Bool,
        sepWitnessPMF.toMeasure {ω} * (if Y ω = y ∧ E ω = e then qZX (X ω) s else 0)) =
        (4⁻¹ : ℝ≥0∞) * condDistrib Prod.snd (Y ∘ Prod.fst) Pe y s := by
    have hs_prod : MeasurableSet ({y} ×ˢ ({e} ×ˢ s) : Set (Bool × Bool × ζ)) :=
      MeasurableSet.of_discrete.prod (MeasurableSet.of_discrete.prod hs)
    have hmap_YEZ : Measurable (fun p : (Fin 3 × Bool × Bool) × ζ ↦ (Y p.1, (E p.1, p.2))) :=
      ((Measurable.of_discrete (f := Y)).comp measurable_fst).prodMk
        (((Measurable.of_discrete (f := E)).comp measurable_fst).prodMk measurable_snd)
    have hlhs : Pe.map (fun p : (Fin 3 × Bool × Bool) × ζ ↦ (Y p.1, (E p.1, p.2)))
        ({y} ×ˢ ({e} ×ˢ s)) =
        ∫⁻ ω : Fin 3 × Bool × Bool, (if Y ω = y ∧ E ω = e then qZX (X ω) s else 0)
          ∂sepWitnessPMF.toMeasure := by
      rw [Measure.map_apply hmap_YEZ hs_prod,
        show Pe = encMeasure sepWitnessPMF.toMeasure X Measurable.of_discrete qZX from rfl,
        encMeasure_def, Measure.compProd_apply (hs_prod.preimage hmap_YEZ)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Kernel.comap_apply]
      by_cases hye : Y ω = y ∧ E ω = e
      · rw [show Prod.mk ω ⁻¹' ((fun p : (Fin 3 × Bool × Bool) × ζ ↦
            (Y p.1, (E p.1, p.2))) ⁻¹' ({y} ×ˢ ({e} ×ˢ s))) = s by ext z; simp [hye.1, hye.2]]
        simp [hye]
      · rw [show Prod.mk ω ⁻¹' ((fun p : (Fin 3 × Bool × Bool) × ζ ↦
            (Y p.1, (E p.1, p.2))) ⁻¹' ({y} ×ˢ ({e} ×ˢ s))) = ∅ by
            ext z
            simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false,
              not_and]
            intro h1 h2; exact absurd ⟨h1, h2⟩ hye]
        simp [hye]
    have hrhs : ((Pe.map (Y ∘ Prod.fst)) ⊗ₘ (condDistrib (E ∘ Prod.fst) (Y ∘ Prod.fst) Pe ×ₖ
        condDistrib Prod.snd (Y ∘ Prod.fst) Pe)) ({y} ×ˢ ({e} ×ˢ s)) =
        (4⁻¹ : ℝ≥0∞) * condDistrib Prod.snd (Y ∘ Prod.fst) Pe y s := by
      rw [sepWitness_compProd_singleton_bool _ _ _ y e hs, ← mul_assoc]
      change (Pe.map (Y ∘ Prod.fst) {y} *
          condDistrib (E ∘ Prod.fst) (Y ∘ Prod.fst) Pe y {e}) *
          condDistrib Prod.snd (Y ∘ Prod.fst) Pe y s = _
      rw [← compProd_condDistrib_singleton hY_Pe hE_Pe y e]
      have hmap_eq : Pe.map (fun p ↦ ((Y ∘ Prod.fst) p, (E ∘ Prod.fst) p)) {(y, e)} =
          Pe.map (fun p ↦ (Y p.1, E p.1)) {(y, e)} := rfl
      rw [hmap_eq, hYE_mass y e]
    have hsum_eq :
        (∑ ω : Fin 3 × Bool × Bool,
          sepWitnessPMF.toMeasure {ω} * (if Y ω = y ∧ E ω = e then qZX (X ω) s else 0)) =
        ∫⁻ ω : Fin 3 × Bool × Bool, (if Y ω = y ∧ E ω = e then qZX (X ω) s else 0)
          ∂sepWitnessPMF.toMeasure := by
      rw [lintegral_fintype]
      refine Finset.sum_congr rfl fun ω _ ↦ mul_comm _ _
    rw [hsum_eq, ← hlhs, ← hrhs]
    exact congrArg (fun m : Measure (Bool × Bool × ζ) ↦ m ({y} ×ˢ ({e} ×ˢ s))) hmap
  have hP_singleton (x : Fin 3) (y e : Bool) :
      sepWitnessPMF.toMeasure {(x, y, e)} = ENNReal.ofReal (sepWitnessW (x, y, e)) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), sepWitnessPMF,
      mkFintypePMF_apply]
  have hconst_meas : ∀ (x : Fin 3) {s : Set ζ}, MeasurableSet s → qZX x s = qZX 0 s := by
    intro x s hs
    have hf0 := hsum_eval false false hs
    have hf1 := hsum_eval false true hs
    have ht0 := hsum_eval true false hs
    have ht1 := hsum_eval true true hs
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, hP_singleton,
      X, Y, E, sepWitnessW] at hf0 hf1 ht0 ht1
    norm_num at hf0 hf1 ht0 ht1
    have h01_top : qZX 0 s ≠ ∞ ∧ qZX 1 s ≠ ∞ ∧ qZX 2 s ≠ ∞ :=
      ⟨measure_ne_top _ _, measure_ne_top _ _, measure_ne_top _ _⟩
    have h01 : qZX 0 s = qZX 1 s := by
      have hreal := congrArg ENNReal.toReal (hf0.trans hf1.symm)
      simp only [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' h01_top.1 h01_top.2.1).mp (by linarith)
    have h02 : qZX 0 s = qZX 2 s := by
      have hreal := congrArg ENNReal.toReal (ht0.trans ht1.symm)
      have h16_top : ENNReal.ofReal (1 / 16) * qZX 0 s ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top h01_top.1
      have h316_top : ENNReal.ofReal (3 / 16) * qZX 2 s ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top h01_top.2.2
      rw [ENNReal.toReal_add h16_top h316_top,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' h01_top.1 h01_top.2.2).mp (by linarith)
    fin_cases x
    · rfl
    · exact h01.symm
    · exact h02.symm
  have hconst : ∀ x : Fin 3, qZX x = qZX 0 := fun x ↦ Measure.ext fun s hs ↦ hconst_meas x hs
  refine ⟨hconst, ?_⟩
  have hcomap : qZX.comap X Measurable.of_discrete = Kernel.const _ (qZX 0) := by
    ext ω s hs; simp [Kernel.comap_apply, hconst]
  have hPe_prod : Pe = sepWitnessPMF.toMeasure.prod (qZX 0) := by
    dsimp only [Pe]; rw [encMeasure_def, hcomap, Measure.compProd_const]
  rw [mutualInfoRV_def, hPe_eq, ← mutualInfoRV_def,
    mutualInfoRV_eq_zero_iff_indepFun hY_Pe measurable_snd.aemeasurable, hPe_prod]
  exact indepFun_prod Measurable.of_discrete measurable_id

end CriteriaRemarks

end Papers.arxiv_2106_03783
