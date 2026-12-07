module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.LinearAlgebra
public import Papers.arxiv_2104_15027.QuadraticTeams
public import Papers.arxiv_2104_15027.QuadraticTeamsBounds
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Cell-Free Massive MIMO: Assumptions 1–2 and Imperfect-CSIT Stationarity

Formalizes Section IV of `arXiv:2104.15027v2` under standard Lean axioms: TDD local channel
estimation error (`ass:TDD`), Markov CSIT sharing (`ass:CSIT_sharing`), local MMSE stage `F_l` and
projection `P_l`, and imperfect-CSIT stationarity (`lem:stationarity_imperfect`).

## Main declarations

* `localEstError`, `HasLocalEstimationError`, `posSemidef_sigma_of_hasLocalEstimationError`,
  `HasMarkovCSITSharing`, `hasMarkovCSITSharing_of_measurable_Hhat`
* `localMMSEStage`, `localMMSEProj`, `norm_matVec_localMMSEStage_le`,
  `hasBlockGramL2_of_uniform_bound`, `condExpMatrix_gramBlock_diag_eq`,
  `condExp_gramBlock_offDiag_mul_eq`, `stationarity_imperfect_iff`
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### 0. Matrix Measurability and `matVec` Helpers -/

section Helpers

theorem matVec_sum_right {m n ι : Type*} [Fintype n] (A : Matrix m n ℂ)
    (s : Finset ι) (v : ι → EuclideanSpace ℂ n) :
    matVec A (∑ i ∈ s, v i) = ∑ i ∈ s, matVec A (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem matVec_sum_left {m n ι : Type*} [Fintype n] (s : Finset ι)
    (A : ι → Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    matVec (∑ i ∈ s, A i) v = ∑ i ∈ s, matVec (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem measurable_matrix_entry {Ω : Type*} {m : MeasurableSpace Ω} {a b : ℕ}
    {f : Ω → Matrix (Fin a) (Fin b) ℂ} (hf : Measurable[m] f) (i : Fin a) (j : Fin b) :
    Measurable[m] (fun ω ↦ f ω i j) := by
  let _ := m; exact Matrix.measurable_iff.mp hf i j

theorem measurable_matrix_add {Ω : Type*} {m : MeasurableSpace Ω} {a b : ℕ}
    {f g : Ω → Matrix (Fin a) (Fin b) ℂ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω + g ω) := by
  let _ := m
  exact Matrix.measurable_iff.mpr fun i j ↦
    (measurable_matrix_entry hf i j).add (measurable_matrix_entry hg i j)

theorem measurable_matrix_sub {Ω : Type*} {m : MeasurableSpace Ω} {a b : ℕ}
    {f g : Ω → Matrix (Fin a) (Fin b) ℂ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω - g ω) := by
  let _ := m
  exact Matrix.measurable_iff.mpr fun i j ↦
    (measurable_matrix_entry hf i j).sub (measurable_matrix_entry hg i j)

theorem measurable_matrix_conjTranspose {Ω : Type*} {m : MeasurableSpace Ω} {a b : ℕ}
    {f : Ω → Matrix (Fin a) (Fin b) ℂ} (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ (f ω)ᴴ) := by
  let _ := m
  exact Matrix.measurable_iff.mpr fun i j ↦
    Complex.continuous_conj.measurable.comp (measurable_matrix_entry hf j i)

theorem measurable_matrix_mul {Ω : Type*} {m : MeasurableSpace Ω} {a b c : ℕ}
    {f : Ω → Matrix (Fin a) (Fin b) ℂ} {g : Ω → Matrix (Fin b) (Fin c) ℂ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω * g ω) := by
  let _ := m
  exact Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (measurable_matrix_entry hf i k).mul (measurable_matrix_entry hg k j)

private lemma measurable_matrix_det {n : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A.det) := by
  rw [show (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A.det) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, A (σ i) i from by
    ext A; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦ measurable_matrix_entry measurable_id (σ i) i)

/-- Measurability of matrix inversion on `Matrix (Fin n) (Fin n) ℂ`. -/
theorem measurable_matrix_inv {n : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A⁻¹) := by
  have hadj : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A.adjugate) :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      rw [show (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A.adjugate i j) =
          fun A ↦ (A.updateRow j (Pi.single i 1)).det from by
        ext A; exact Matrix.adjugate_apply A i j]
      refine measurable_matrix_det.comp (Matrix.measurable_iff.mpr fun r c ↦ ?_)
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact measurable_const
      · simp only [Matrix.updateRow_ne hr]; exact measurable_matrix_entry measurable_id r c
  have hinv_det : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ ↦ Ring.inverse A.det) := by
    rw [show (fun A : Matrix (Fin n) (Fin n) ℂ ↦ Ring.inverse A.det) = fun A ↦ A.det⁻¹ from by
      ext A; exact congrFun Ring.inverse_eq_inv' A.det]
    exact measurable_inv.comp measurable_matrix_det
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rw [show (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A⁻¹ i j) =
      fun A ↦ Ring.inverse A.det * A.adjugate i j from by
    ext A; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]]
  exact hinv_det.mul (measurable_matrix_entry hadj i j)

theorem stronglyMeasurable_matVec {Ω : Type*} {m : MeasurableSpace Ω} {a b : ℕ}
    {A : Ω → Matrix (Fin a) (Fin b) ℂ} {v : Ω → EuclideanSpace ℂ (Fin b)}
    (hA : Measurable[m] A) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ matVec (A ω) (v ω)) := by
  let _ := m
  have hpi : Measurable (fun ω (i : Fin a) ↦ ∑ j : Fin b, A ω i j * v ω j) :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_matrix_entry hA i j).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp hv.measurable)
  have heq : (fun ω ↦ matVec (A ω) (v ω)) =
      (WithLp.toLp 2 (V := Fin a → ℂ)) ∘ (fun ω (i : Fin a) ↦ ∑ j : Fin b, A ω i j * v ω j) := by
    ext ω i; simp [matVec_apply]
  rw [heq]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin a ↦ ℂ)).measurable.comp hpi).stronglyMeasurable

theorem measurable_of_infoSubfield {Ω α : Type*} [MeasurableSpace α] (S_l : Ω → α) :
    Measurable[infoSubfield S_l] S_l := by
  rw [infoSubfield_def]; exact Measurable.of_comap_le le_rfl

private lemma dotProduct_matrixExpectation_mulVec {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {M : Ω → Matrix (Fin m) (Fin m) ℂ}
    (hint : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (x : Fin m → ℂ) :
    star x ⬝ᵥ (matrixExpectation μ M) *ᵥ x = ∫ ω, star x ⬝ᵥ (M ω) *ᵥ x ∂μ := by
  simp only [dotProduct, Matrix.mulVec, matrixExpectation_apply, Pi.star_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hint i j).mul_const (x j)).const_mul (star (x i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ ((hint i j).mul_const (x j)).const_mul (star (x i))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_mul_const]

private lemma integrable_dotProduct_mulVec {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {M : Ω → Matrix (Fin m) (Fin m) ℂ}
    (hint : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (x : Fin m → ℂ) :
    Integrable (fun ω ↦ star x ⬝ᵥ (M ω) *ᵥ x) μ := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hint i j).mul_const (x j)).const_mul (star (x i))

/-- If `mE` is independent of `m₂` and `m' ≤ m₂`, then `mE ⊔ m'` is conditionally independent
of `m₂` given `m'`. -/
private lemma condIndep_sup_of_indep {Ω : Type*} {m' mE m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm' : m' ≤ m₂) (hm₂ : m₂ ≤ mΩ) (hmE : mE ≤ mΩ) (hind : Indep mE m₂ μ) :
    CondIndep m' (mE ⊔ m') m₂ (hm'.trans hm₂) μ := by
  have hm'_le : m' ≤ mΩ := hm'.trans hm₂
  let p1 : Set (Set Ω) := {w | ∃ s t, MeasurableSet[mE] s ∧ MeasurableSet[m'] t ∧ w = s ∩ t}
  let p2 : Set (Set Ω) := {u | MeasurableSet[m₂] u}
  have hp1_pi : IsPiSystem p1 := by
    rintro _ ⟨s₁, t₁, hs₁, ht₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, rfl⟩ _
    exact ⟨s₁ ∩ s₂, t₁ ∩ t₂, hs₁.inter hs₂, ht₁.inter ht₂, by ext ω; simp; tauto⟩
  have hgen1 : mE ⊔ m' = MeasurableSpace.generateFrom p1 :=
    le_antisymm (sup_le
      (fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, MeasurableSet.univ, by simp⟩)
      (fun t ht ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, t, MeasurableSet.univ, ht, by simp⟩))
      (MeasurableSpace.generateFrom_le fun _ ⟨s, t, hs, ht, h⟩ ↦
        h ▸ ((le_sup_left : mE ≤ mE ⊔ m') s hs).inter ((le_sup_right : m' ≤ mE ⊔ m') t ht))
  have hcond_ind : ∀ {s w : Set Ω}, MeasurableSet[mE] s → MeasurableSet[m₂] w →
      μ[(s ∩ w).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
        (μ s).toReal • μ[w.indicator (fun _ ↦ (1 : ℝ)) | m'] := fun {s w} hs hw ↦ by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm'_le
      ((integrable_const (1 : ℝ)).indicator ((hmE s hs).inter (hm₂ w hw)))
      (fun v _ _ ↦ (integrable_condExp.smul _).integrableOn) (fun v hv _ ↦ ?_)
      (stronglyMeasurable_condExp.const_smul _).aestronglyMeasurable).symm
    rw [show ∫ ω in v, ((μ s).toReal • μ[w.indicator (fun _ ↦ (1 : ℝ)) | m']) ω ∂μ =
        (μ s).toReal * ∫ ω in v, μ[w.indicator (fun _ ↦ (1 : ℝ)) | m'] ω ∂μ from by
        simpa [Pi.smul_apply, smul_eq_mul] using integral_const_mul (μ s).toReal _,
      setIntegral_condExp hm'_le ((integrable_const (1 : ℝ)).indicator (hm₂ w hw)) hv,
      setIntegral_indicator (hm₂ w hw), setIntegral_indicator ((hmE s hs).inter (hm₂ w hw)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real_def, Measure.real_def,
      show v ∩ (s ∩ w) = s ∩ (v ∩ w) from by ext ω; simp; tauto,
      (Indep_iff mE m₂ μ).mp hind s (v ∩ w) hs ((hm' v hv).inter hw), ENNReal.toReal_mul]
  have hp2_pi : IsPiSystem p2 := fun _ h₁ _ h₂ _ ↦ h₁.inter h₂
  refine CondIndepSets.condIndep (sup_le hmE hm'_le) hm₂ hp1_pi hp2_pi hgen1
    (@MeasurableSpace.generateFrom_measurableSet Ω m₂).symm ?_
  rw [condIndepSets_iff m' hm'_le p1 p2
    (fun _ ⟨_, _, hs, ht, h⟩ ↦ h ▸ (hmE _ hs).inter (hm'_le _ ht)) (fun _ hu ↦ hm₂ _ hu) μ]
  rintro _ u ⟨s, t, hs, ht, rfl⟩ hu
  have hpull1 : μ[(t ∩ u).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
      t.indicator (fun _ ↦ (1 : ℝ)) * μ[u.indicator (fun _ ↦ (1 : ℝ)) | m'] := by
    have heq : (t ∩ u).indicator (fun _ ↦ (1 : ℝ)) =
        t.indicator (fun _ ↦ (1 : ℝ)) * u.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hωt : ω ∈ t <;> by_cases hωu : ω ∈ u <;> simp [hωt, hωu]
    rw [heq]
    exact condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator ht)
      (heq ▸ (integrable_const (1 : ℝ)).indicator ((hm'_le t ht).inter (hm₂ u hu)))
      ((integrable_const (1 : ℝ)).indicator (hm₂ u hu))
  have hpull2 : μ[t.indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ] t.indicator (fun _ ↦ (1 : ℝ)) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm'_le (stronglyMeasurable_const.indicator ht)
      ((integrable_const (1 : ℝ)).indicator (hm'_le t ht)))
  rw [Set.inter_assoc s t u]
  filter_upwards [hcond_ind hs ((hm' t ht).inter hu), hcond_ind hs (hm' t ht), hpull1, hpull2] with
    ω h1ω h2ω hp1ω hp2ω
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h1ω h2ω hp1ω hp2ω ⊢
  rw [h1ω, h2ω, hp1ω, hp2ω]; ring

end Helpers

/-! ### 1. Assumptions 1 & 2: Local Channel Estimation Error and Markov CSIT Sharing -/

section Assumptions

variable {Ω : Type*} {L N K : ℕ}

/-- Local channel estimation error `E_l := H_l - Ĥ_l` (`ms.tex:209`). -/
def localEstError (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    Matrix (Fin K) (Fin N) ℂ := H l ω - H_hat l ω

theorem localEstError_def (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    localEstError H H_hat l ω = H l ω - H_hat l ω := by rfl

@[simp]
theorem localEstError_apply (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω)
    (k : Fin K) (n : Fin N) : localEstError H H_hat l ω k n = H l ω k n - H_hat l ω k n := by rfl

theorem add_localEstError (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    H_hat l ω + localEstError H H_hat l ω = H l ω := by simp [localEstError_def]

variable [MeasurableSpace Ω]

/-- TDD local channel estimation assumption (Assumption 1, `ms.tex:208-210`). -/
def HasLocalEstimationError (μ : Measure Ω)
    (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ l, Measurable (H_hat l)) ∧ (∀ l, Measurable (H l)) ∧
    (∀ l, IndepFun (H_hat l) (localEstError H H_hat l) μ) ∧
    (∀ l, matrixExpectation μ (localEstError H H_hat l) = 0) ∧
    (∀ l k n, MemLp (fun ω ↦ localEstError H H_hat l ω k n) 2 μ) ∧
    (∀ l, matrixExpectation μ
      (fun ω ↦ (localEstError H H_hat l ω)ᴴ * localEstError H H_hat l ω) = Sigma l) ∧
    iIndepFun (fun l ω ↦ (H_hat l ω, localEstError H H_hat l ω)) μ

theorem hasLocalEstimationError_def (μ : Measure Ω)
    (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    HasLocalEstimationError μ H H_hat Sigma =
      ((∀ l, Measurable (H_hat l)) ∧ (∀ l, Measurable (H l)) ∧
        (∀ l, IndepFun (H_hat l) (localEstError H H_hat l) μ) ∧
        (∀ l, matrixExpectation μ (localEstError H H_hat l) = 0) ∧
        (∀ l k n, MemLp (fun ω ↦ localEstError H H_hat l ω k n) 2 μ) ∧
        (∀ l, matrixExpectation μ
          (fun ω ↦ (localEstError H H_hat l ω)ᴴ * localEstError H H_hat l ω) = Sigma l) ∧
        iIndepFun (fun l ω ↦ (H_hat l ω, localEstError H H_hat l ω)) μ) := by rfl

/-- Entrywise expectation of an integrable random PSD matrix is PSD. -/
theorem posSemidef_matrixExpectation {m : ℕ} {μ : Measure Ω} {M : Ω → Matrix (Fin m) (Fin m) ℂ}
    (hint : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (hpsd : ∀ᵐ ω ∂μ, (M ω).PosSemidef) :
    (matrixExpectation μ M).PosSemidef := by
  have hherm : (matrixExpectation μ M).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, matrixExpectation_apply]
    exact (by simpa [Complex.conjCLE_apply] using
      (Complex.conjCLE.integral_comp_comm (φ := fun ω ↦ M ω j i) (μ := μ)).symm :
        star (∫ ω, M ω j i ∂μ) = ∫ ω, star (M ω j i) ∂μ).trans
      (integral_congr_ae (hpsd.mono fun ω hω ↦ hω.isHermitian.apply i j))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hint_q := integrable_dotProduct_mulVec hint x
  rw [dotProduct_matrixExpectation_mulVec hint x, Complex.nonneg_iff,
    show (∫ ω, star x ⬝ᵥ (M ω) *ᵥ x ∂μ).re = ∫ ω, (star x ⬝ᵥ (M ω) *ᵥ x).re ∂μ from by
      simpa using (Complex.reCLM.integral_comp_comm hint_q).symm,
    show (∫ ω, star x ⬝ᵥ (M ω) *ᵥ x ∂μ).im = ∫ ω, (star x ⬝ᵥ (M ω) *ᵥ x).im ∂μ from by
      simpa using (Complex.imCLM.integral_comp_comm hint_q).symm]
  exact ⟨integral_nonneg_of_ae (hpsd.mono fun ω hω ↦
      (Complex.nonneg_iff.mp (hω.dotProduct_mulVec_nonneg x)).1),
    (integral_eq_zero_of_ae (hpsd.mono fun ω hω ↦
      (Complex.nonneg_iff.mp (hω.dotProduct_mulVec_nonneg x)).2.symm)).symm⟩

/-- Entrywise expectation of an integrable random `PosDef` matrix on a probability space is
`PosDef`. -/
theorem posDef_matrixExpectation {m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → Matrix (Fin m) (Fin m) ℂ}
    (hint : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (hpd : ∀ ω, (M ω).PosDef) :
    (matrixExpectation μ M).PosDef := by
  have hpsd := posSemidef_matrixExpectation hint (Eventually.of_forall fun ω ↦ (hpd ω).posSemidef)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hint_q := integrable_dotProduct_mulVec hint x
  rw [dotProduct_matrixExpectation_mulVec hint x, Complex.pos_iff,
    show (∫ ω, star x ⬝ᵥ (M ω) *ᵥ x ∂μ).re = ∫ ω, (star x ⬝ᵥ (M ω) *ᵥ x).re ∂μ from by
      simpa using (Complex.reCLM.integral_comp_comm hint_q).symm,
    show (∫ ω, star x ⬝ᵥ (M ω) *ᵥ x ∂μ).im = ∫ ω, (star x ⬝ᵥ (M ω) *ᵥ x).im ∂μ from by
      simpa using (Complex.imCLM.integral_comp_comm hint_q).symm]
  have hpos_pt : ∀ ω, 0 < (star x ⬝ᵥ (M ω) *ᵥ x).re := fun ω ↦
    (Complex.pos_iff.mp ((hpd ω).dotProduct_mulVec_pos hx)).1
  refine ⟨?_, (integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦
    (Complex.pos_iff.mp ((hpd ω).dotProduct_mulVec_pos hx)).2.symm)).symm⟩
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos_pt ω).le)
      (Complex.reCLM.integrable_comp hint_q),
    show Function.support (fun ω ↦ (star x ⬝ᵥ (M ω) *ᵥ x).re) = Set.univ from
      Set.eq_univ_iff_forall.mpr fun ω ↦ (hpos_pt ω).ne', measure_univ]
  exact zero_lt_one

/-- Each error covariance matrix `Σ_l = 𝔼[E_lᴴ E_l]` under Assumption 1 is positive
semidefinite. -/
theorem posSemidef_sigma_of_hasLocalEstimationError {μ : Measure Ω}
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hest : HasLocalEstimationError μ H H_hat Sigma) :
    ∀ l, (Sigma l).PosSemidef := by
  rw [hasLocalEstimationError_def] at hest; intro l; rw [← hest.2.2.2.2.2.1 l]
  refine posSemidef_matrixExpectation (fun i j ↦ ?_)
    (Eventually.of_forall fun ω ↦ Matrix.posSemidef_conjTranspose_mul_self _)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact integrable_finsetSum _ fun k _ ↦
    (hest.2.2.2.2.1 l k i).star.integrable_mul (hest.2.2.2.2.1 l k j)

/-- Markov CSIT sharing assumption (Assumption 2, `ms.tex:212-215`). -/
def HasMarkovCSITSharing [StandardBorelSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (S : ∀ l, Ω → α l)
    (hH_hat : ∀ l, Measurable (H_hat l)) (hS : ∀ l, Measurable (S l)) : Prop :=
  (∀ l, infoSubfield (H_hat l) ≤ infoSubfield (S l)) ∧
    (∀ l, CondIndepFun (infoSubfield (H_hat l)) (infoSubfield_le (hH_hat l)) (H l) (S l) μ) ∧
    (∀ l j, l ≠ j → CondIndepFun (infoSubfield (H_hat l)) (infoSubfield_le (hH_hat l))
      (H l) (fun ω ↦ (S l ω, S j ω)) μ) ∧
    (∀ l j, l ≠ j → CondIndepFun (infoSubfield (fun ω ↦ (S l ω, S j ω)))
      (infoSubfield_le ((hS l).prodMk (hS j))) (H l) (H j) μ)

theorem hasMarkovCSITSharing_def [StandardBorelSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (S : ∀ l, Ω → α l)
    (hH_hat : ∀ l, Measurable (H_hat l)) (hS : ∀ l, Measurable (S l)) :
    HasMarkovCSITSharing μ H H_hat S hH_hat hS =
      ((∀ l, infoSubfield (H_hat l) ≤ infoSubfield (S l)) ∧
        (∀ l, CondIndepFun (infoSubfield (H_hat l)) (infoSubfield_le (hH_hat l)) (H l) (S l) μ) ∧
        (∀ l j, l ≠ j → CondIndepFun (infoSubfield (H_hat l)) (infoSubfield_le (hH_hat l))
          (H l) (fun ω ↦ (S l ω, S j ω)) μ) ∧
        (∀ l j, l ≠ j → CondIndepFun (infoSubfield (fun ω ↦ (S l ω, S j ω)))
          (infoSubfield_le ((hS l).prodMk (hS j))) (H l) (H j) μ)) := by rfl

/-- Mutual independence of `{Ĥ_0, …, Ĥ_{L-1}, E_0, …, E_{L-1}}`. -/
private lemma iIndep_Hhat_localEstError {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hest : HasLocalEstimationError μ H H_hat Sigma) :
    iIndep (fun x : Fin L ⊕ Fin L ↦ match x with
      | Sum.inl l => infoSubfield (H_hat l)
      | Sum.inr l => infoSubfield (localEstError H H_hat l)) μ := by
  rw [hasLocalEstimationError_def] at hest
  have hpair := (iIndepFun_iff_iIndep _ _ _).mp hest.2.2.2.2.2.2
  rw [iIndep_iff]; intro S f hf
  let A : Fin L → Set Ω := fun l ↦ if Sum.inl l ∈ S then f (Sum.inl l) else Set.univ
  let B : Fin L → Set Ω := fun l ↦ if Sum.inr l ∈ S then f (Sum.inr l) else Set.univ
  have hAm : ∀ l, MeasurableSet[infoSubfield (H_hat l)] (A l) := fun l ↦ by
    dsimp only [A]; split_ifs with h
    · exact hf _ h
    · exact MeasurableSet.univ
  have hBm : ∀ l, MeasurableSet[infoSubfield (localEstError H H_hat l)] (B l) := fun l ↦ by
    dsimp only [B]; split_ifs with h
    · exact hf _ h
    · exact MeasurableSet.univ
  have hABm : ∀ l, MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ (H_hat l ω, localEstError H H_hat l ω)) inferInstance] (A l ∩ B l) := fun l ↦ by
    have hA' := hAm l; rw [infoSubfield_def] at hA'; rcases hA' with ⟨s, hs, hs_eq⟩
    have hB' := hBm l; rw [infoSubfield_def] at hB'; rcases hB' with ⟨t, ht, ht_eq⟩
    exact ⟨s ×ˢ t, hs.prod ht, by rw [← hs_eq, ← ht_eq]; ext ω; simp⟩
  have hinter : (⋂ x ∈ S, f x) = ⋂ l ∈ (Finset.univ : Finset (Fin L)), (A l ∩ B l) := by
    ext ω; simp only [Set.mem_iInter, Finset.mem_univ, Set.mem_inter_iff, true_implies, A, B]
    refine ⟨fun h l ↦ ⟨by split_ifs with hl <;> [exact h _ hl; trivial],
      by split_ifs with hl <;> [exact h _ hl; trivial]⟩, ?_⟩
    rintro h (l | l) hl
    · simpa [hl] using (h l).1
    · simpa [hl] using (h l).2
  have hprod_eq : (∏ x ∈ S, μ (f x)) = (∏ l : Fin L, μ (A l)) * (∏ l : Fin L, μ (B l)) := by
    let g : Fin L ⊕ Fin L → ℝ≥0∞ := fun x ↦ if x ∈ S then μ (f x) else 1
    rw [show (∏ x ∈ S, μ (f x)) = ∏ x : Fin L ⊕ Fin L, g x from by
      rw [← Finset.prod_filter (p := (· ∈ S)), show Finset.univ.filter (· ∈ S) = S from by
        ext x; simp], Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun l _ ↦ by dsimp only [g, A]; split_ifs <;> simp
    · exact Finset.prod_congr rfl fun l _ ↦ by dsimp only [g, B]; split_ifs <;> simp
  rw [hinter, (iIndep_iff _ _).mp hpair Finset.univ (f := fun l ↦ A l ∩ B l) (fun l _ ↦ hABm l),
    hprod_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hA' := hAm l; rw [infoSubfield_def] at hA'
  have hB' := hBm l; rw [infoSubfield_def] at hB'
  exact (Indep_iff _ _ μ).mp (hest.2.2.1 l) (A l) (B l) hA' hB'

/-- Deterministic CSIT sharing functions of `{Ĥ_j}` retaining `Ĥ_l` satisfy Assumption 2. -/
theorem hasMarkovCSITSharing_of_measurable_Hhat [StandardBorelSpace Ω]
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {S : ∀ l, Ω → α l}
    (hest : HasLocalEstimationError μ H H_hat Sigma) (hS : ∀ l, Measurable (S l))
    (hown : ∀ l, infoSubfield (H_hat l) ≤ infoSubfield (S l))
    (hfact : ∀ l, Measurable[⨆ j : Fin L, infoSubfield (H_hat j)] (S l)) :
    HasMarkovCSITSharing μ H H_hat S (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 hS := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1
  have hE : ∀ l, Measurable (localEstError H H_hat l) := fun l ↦
    measurable_matrix_sub (hH l) (hH_hat l)
  let fam : Fin L ⊕ Fin L → MeasurableSpace Ω := fun x ↦ match x with
    | Sum.inl l => infoSubfield (H_hat l) | Sum.inr l => infoSubfield (localEstError H H_hat l)
  have hm_le : ∀ x, fam x ≤ ‹MeasurableSpace Ω› := fun x ↦ match x with
    | Sum.inl l => infoSubfield_le (hH_hat l) | Sum.inr l => infoSubfield_le (hE l)
  have hind_all : iIndep fam μ := iIndep_Hhat_localEstError hest
  have hmHat_le : (⨆ j : Fin L, infoSubfield (H_hat j)) ≤ ‹MeasurableSpace Ω› :=
    iSup_le fun j ↦ infoSubfield_le (hH_hat j)
  have hmHat_eq : (⨆ x ∈ (Set.range Sum.inl : Set (Fin L ⊕ Fin L)), fam x) =
      ⨆ j : Fin L, infoSubfield (H_hat j) :=
    le_antisymm (iSup₂_le fun _ ⟨j, hj⟩ ↦ hj ▸ le_iSup (fun j ↦ infoSubfield (H_hat j)) j)
      (iSup_le fun j ↦ le_iSup₂_of_le (Sum.inl j) ⟨j, rfl⟩ le_rfl)
  have hH_le_sup : ∀ l, infoSubfield (H l) ≤
      infoSubfield (localEstError H H_hat l) ⊔ infoSubfield (H_hat l) := fun l ↦ by
    rw [show H l = fun ω ↦ H_hat l ω + localEstError H H_hat l ω from by
      ext ω k n; exact (congrFun (congrFun (add_localEstError H H_hat l ω) k) n).symm,
      infoSubfield_def]
    exact Measurable.comap_le (measurable_matrix_add
      ((measurable_of_infoSubfield (H_hat l)).mono le_sup_right le_rfl)
      ((measurable_of_infoSubfield (localEstError H H_hat l)).mono le_sup_left le_rfl))
  have hInd_E_mHat : ∀ l,
      Indep (infoSubfield (localEstError H H_hat l)) (⨆ j : Fin L, infoSubfield (H_hat j)) μ :=
    fun l ↦ by
      have h := indep_iSup_of_disjoint hm_le hind_all
        (show Disjoint ({Sum.inr l} : Set (Fin L ⊕ Fin L)) (Set.range Sum.inl) by
          simp [Set.disjoint_singleton_left])
      rw [hmHat_eq] at h; simpa [fam] using h
  rw [hasMarkovCSITSharing_def]
  refine ⟨hown, fun l ↦ ?_, fun l j _ ↦ ?_, fun l j hlj ↦ ?_⟩
  · rw [condIndepFun_iff_condIndep]; simp only [← infoSubfield_def]
    exact condIndep_of_condIndep_of_le_right (condIndep_of_condIndep_of_le_left
      (condIndep_sup_of_indep (le_iSup (fun j ↦ infoSubfield (H_hat j)) l) hmHat_le
        (infoSubfield_le (hE l)) (hInd_E_mHat l)) (hH_le_sup l))
      (by rw [infoSubfield_def]; exact (hfact l).comap_le)
  · rw [condIndepFun_iff_condIndep]; simp only [← infoSubfield_def]
    exact condIndep_of_condIndep_of_le_right (condIndep_of_condIndep_of_le_left
      (condIndep_sup_of_indep (le_iSup (fun i ↦ infoSubfield (H_hat i)) l) hmHat_le
        (infoSubfield_le (hE l)) (hInd_E_mHat l)) (hH_le_sup l))
      (by rw [infoSubfield_def]; exact ((hfact l).prodMk (hfact j)).comap_le)
  · rw [condIndepFun_iff_condIndep]; simp only [← infoSubfield_def]
    have hmS_le : infoSubfield (fun ω ↦ (S l ω, S j ω)) ≤ ⨆ i : Fin L, infoSubfield (H_hat i) := by
      rw [infoSubfield_def]; exact ((hfact l).prodMk (hfact j)).comap_le
    have hSl_le : infoSubfield (S l) ≤ infoSubfield (fun ω ↦ (S l ω, S j ω)) := by
      rw [infoSubfield_def]
      exact (measurable_fst.comp (measurable_of_infoSubfield (fun ω ↦ (S l ω, S j ω)))).comap_le
    have hind_l := indep_iSup_of_disjoint hm_le hind_all
      (show Disjoint ({Sum.inr l} : Set (Fin L ⊕ Fin L)) ({Sum.inr j} ∪ Set.range Sum.inl) by
        simp [Set.disjoint_singleton_left, hlj])
    have hrhs_eq : (⨆ x ∈ ({Sum.inr j} ∪ Set.range Sum.inl : Set (Fin L ⊕ Fin L)), fam x) =
        infoSubfield (localEstError H H_hat j) ⊔ (⨆ i : Fin L, infoSubfield (H_hat i)) := by
      refine le_antisymm (iSup₂_le fun x hx ↦ hx.elim (fun h ↦ h ▸ le_sup_left)
        fun ⟨i, hi⟩ ↦ hi ▸ (le_iSup (fun i ↦ infoSubfield (H_hat i)) i).trans le_sup_right)
        (sup_le (le_iSup₂_of_le (Sum.inr j) (Or.inl rfl) le_rfl)
          (iSup_le fun i ↦ le_iSup₂_of_le (Sum.inl i) (Or.inr ⟨i, rfl⟩) le_rfl))
    rw [hrhs_eq] at hind_l
    have hci := condIndep_sup_of_indep (hmS_le.trans le_sup_right)
      (sup_le (infoSubfield_le (hE j)) hmHat_le) (infoSubfield_le (hE l))
      (by simpa [fam] using hind_l)
    exact condIndep_of_condIndep_of_le_right
      (condIndep_of_condIndep_of_le_left hci
        ((hH_le_sup l).trans (sup_le_sup_left ((hown l).trans hSl_le) _)))
      ((hH_le_sup j).trans (sup_le_sup_left (le_iSup (fun i ↦ infoSubfield (H_hat i)) j) _))

end Assumptions

/-! ### 2. Local MMSE Stage, Uniform-Bound `HasBlockGramL2`, and Lemma 2 -/

section LocalMMSEPointwise

variable {Ω : Type*} {L N K : ℕ}

/-- Local MMSE precoding stage `F_l := (Ĥ_lᴴ Ĥ_l + Σ_l + P⁻¹ I)⁻¹ Ĥ_lᴴ` (`ms.tex:223`). -/
noncomputable def localMMSEStage (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    Matrix (Fin N) (Fin K) ℂ :=
  ((H_hat l ω)ᴴ * H_hat l ω + Sigma l +
    ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * (H_hat l ω)ᴴ

theorem localMMSEStage_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    localMMSEStage H_hat Sigma P l ω =
      ((H_hat l ω)ᴴ * H_hat l ω + Sigma l +
        ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * (H_hat l ω)ᴴ := by rfl

/-- Local MMSE projection-like matrix `P_l := Ĥ_l F_l` (`ms.tex:264, 322`). -/
noncomputable def localMMSEProj (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    Matrix (Fin K) (Fin K) ℂ :=
  H_hat l ω * localMMSEStage H_hat Sigma P l ω

theorem localMMSEProj_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    localMMSEProj H_hat Sigma P l ω = H_hat l ω * localMMSEStage H_hat Sigma P l ω := by rfl

/-- Uniform operator-norm bound `‖F_l(ω) u‖ ≤ (√P / 2) ‖u‖` for the local MMSE stage. -/
theorem norm_matVec_localMMSEStage_le (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) (u : EuclideanSpace ℂ (Fin K)) :
    ‖matVec (localMMSEStage H_hat Sigma P l ω) u‖ ≤ (Real.sqrt P / 2) * ‖u‖ := by
  have hsq := norm_matVec_mmseFilter_sq_le (H_hat l ω) (hSigma l) (inv_pos.mpr hP) u
  have hrhs : (4 * P⁻¹)⁻¹ * ‖u‖ ^ 2 = ((Real.sqrt P / 2) * ‖u‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hP.le]; field_simp; ring
  rw [localMMSEStage_def]
  exact le_of_sq_le_sq (hsq.trans_eq hrhs)
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_two) (norm_nonneg _))

theorem posSemidef_localMMSEProj (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    (localMMSEProj H_hat Sigma P l ω).PosSemidef := by
  rw [localMMSEProj_def, localMMSEStage_def, ← Matrix.mul_assoc]
  exact posSemidef_mmseProj (H_hat l ω) (hSigma l) (inv_pos.mpr hP)

theorem posDef_one_sub_localMMSEProj (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    ((1 : Matrix (Fin K) (Fin K) ℂ) - localMMSEProj H_hat Sigma P l ω).PosDef := by
  rw [localMMSEProj_def, localMMSEStage_def, ← Matrix.mul_assoc]
  exact posDef_one_sub_mmseProj (H_hat l ω) (hSigma l) (inv_pos.mpr hP)

theorem norm_localMMSEProj_apply_le_one (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) (i j : Fin K) :
    ‖localMMSEProj H_hat Sigma P l ω i j‖ ≤ 1 :=
  norm_apply_of_posSemidef_of_one_sub_posSemidef
    (posSemidef_localMMSEProj H_hat hSigma hP l ω)
    (posDef_one_sub_localMMSEProj H_hat hSigma hP l ω).posSemidef i j

theorem measurable_localMMSEStage_comap (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    Measurable[infoSubfield (H_hat l)] (localMMSEStage H_hat Sigma P l) := by
  have hbase := measurable_of_infoSubfield (H_hat l)
  have hadj := measurable_matrix_conjTranspose hbase
  exact measurable_matrix_mul (measurable_matrix_inv.comp
    (measurable_matrix_add (measurable_matrix_add (measurable_matrix_mul hadj hbase)
      measurable_const) measurable_const)) hadj

theorem measurable_localMMSEProj_comap (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    Measurable[infoSubfield (H_hat l)] (localMMSEProj H_hat Sigma P l) :=
  measurable_matrix_mul (measurable_of_infoSubfield (H_hat l))
    (measurable_localMMSEStage_comap H_hat Sigma P l)

end LocalMMSEPointwise

section LocalMMSEAndLemma2

variable {Ω : Type*} {L N K : ℕ}

/-- Any team precoder whose local components are essentially uniformly bounded automatically
satisfies `HasBlockGramL2` under `HasFiniteGramSecondMoment`. -/
theorem hasBlockGramL2_of_uniform_bound [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {S : ∀ l, Ω → α l} (hS : ∀ l, Measurable (S l))
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {P : ℝ}
    (hQ : HasFiniteGramSecondMoment μ H P)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    (hbd : ∀ l, ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖t l ω‖ ≤ B) :
    HasBlockGramL2 μ H t := by
  have hH := (hasFiniteGramSecondMoment_def μ H P ▸ hQ).1
  rw [hasBlockGramL2_def]; intro l
  have hrew : (fun ω ↦ matVec (H l ω)ᴴ (channelAction H t ω)) =
      fun ω ↦ ∑ j : Fin L, matVec ((H l ω)ᴴ * H j ω) (t j ω) := by
    ext ω n; simp only [channelAction_def, matVec_sum_right, WithLp.ofLp_sum, Finset.sum_apply,
      matVec_mul]
  rw [hrew]; refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
  obtain ⟨B, hBj⟩ := hbd j
  obtain ⟨B', _, hB'⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᵐ ω ∂μ, ‖t j ω‖ ≤ B' :=
    ⟨max B 0, le_max_right _ _, hBj.mono fun ω hω ↦ hω.trans (le_max_left _ _)⟩
  have hA_mem : ∀ n₁ n₂ : Fin N, MemLp (fun ω ↦ ((H l ω)ᴴ * H j ω) n₁ n₂) 2 μ := fun n₁ n₂ ↦ by
    by_cases hlj : l = j
    · subst hlj
      have hsub : (fun ω ↦ ((H l ω)ᴴ * H l ω) n₁ n₂) =
          fun ω ↦ gramBlock H P l l ω n₁ n₂ -
            (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ n₂ := by
        ext ω; simp [gramBlock_diag]
      rw [hsub]; exact (memLp_gramBlock_entry hQ l l n₁ n₂).sub (memLp_const _)
    · simpa [gramBlock_offDiag _ _ hlj] using memLp_gramBlock_entry hQ l j n₁ n₂
  have hsm : AEStronglyMeasurable (fun ω ↦ matVec ((H l ω)ᴴ * H j ω) (t j ω)) μ :=
    (stronglyMeasurable_matVec (measurable_matrix_mul (measurable_matrix_conjTranspose (hH l))
      (hH j)) ((tp_sm ht j).mono (infoSubfield_le (hS j)))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hsm]
  have hfrob_int : Integrable (fun ω ↦ frobeniusNormSq ((H l ω)ᴴ * H j ω) * B' ^ 2) μ := by
    simp only [frobeniusNormSq_def]
    exact (integrable_finsetSum Finset.univ fun n₁ _ ↦
      integrable_finsetSum Finset.univ fun n₂ _ ↦
        (hA_mem n₁ n₂).norm.integrable_sq).mul_const (B' ^ 2)
  refine hfrob_int.mono' (hsm.norm.pow 2) (hB'.mono fun ω hω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (norm_sq_matVec_le_frobenius _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) (frobeniusNormSq_nonneg _))

/-- Markov contraction: if `X ⟂ W | Y` and `Σ(Y) ≤ Σ(W)`, then `𝔼[φ(X) | W] =ᵐ 𝔼[φ(X) | Y]`. -/
private lemma condExp_comp_eq_of_condIndepFun [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β γ δ E : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → β} {Y : Ω → γ} {W : Ω → δ}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hYW : infoSubfield Y ≤ infoSubfield W)
    (hci : CondIndepFun (infoSubfield Y) (infoSubfield_le hY) X W μ)
    {φ : β → E} (hφ : StronglyMeasurable φ) (hint : Integrable (fun ω ↦ φ (X ω)) μ) :
    μ[fun ω ↦ φ (X ω) | infoSubfield W] =ᵐ[μ] μ[fun ω ↦ φ (X ω) | infoSubfield Y] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (infoSubfield_le hW) hint
    (fun A _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_condExp.mono hYW).aestronglyMeasurable).symm
  rw [infoSubfield_def] at hA; rcases hA with ⟨t, ht, rfl⟩
  have hXmap : Integrable φ (μ.map X) :=
    (integrable_map_measure hφ.aestronglyMeasurable hX.aemeasurable).mpr hint
  have hind_real : ∀ s : Set β, MeasurableSet s →
      ∫ ω in W ⁻¹' t, (μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y]) ω ∂μ =
        ∫ ω in W ⁻¹' t, (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := fun s hs ↦ by
    have hci_st := (condIndepFun_iff_condExp_inter_preimage_eq_mul hX hW).mp hci s t hs ht
    have hbd_ind : ∀ᵐ ω ∂μ, ‖μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y] ω‖ ≤ 1 := by
      have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y] := by
        simpa [condExp_zero] using condExp_mono (m := infoSubfield Y) (integrable_zero Ω ℝ μ)
          ((integrable_const (1 : ℝ)).indicator (hX hs))
          (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      have h1 : μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y] ≤ᵐ[μ] fun _ ↦ 1 := by
        have hle := condExp_mono (μ := μ) (m := infoSubfield Y)
          ((integrable_const (1 : ℝ)).indicator (hX hs)) (integrable_const (1 : ℝ))
          (Eventually.of_forall fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
        rwa [condExp_const (μ := μ) (infoSubfield_le hY) (1 : ℝ)] at hle
      filter_upwards [h0, h1] with ω h0ω h1ω; rw [Real.norm_of_nonneg h0ω]; exact h1ω
    have hpull := condExp_stronglyMeasurable_mul_of_bound (infoSubfield_le hY)
      (stronglyMeasurable_condExp (m := infoSubfield Y) (μ := μ)
        (f := (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))))
      ((integrable_const (1 : ℝ)).indicator (hW ht)) 1 hbd_ind
    calc ∫ ω in W ⁻¹' t, (μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y]) ω ∂μ
        = ∫ ω, ((μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y]) *
            (W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
          rw [← integral_indicator (hW ht)]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ W ⁻¹' t <;> simp [hω])
      _ = ∫ ω, μ[(μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y]) *
            (W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y] ω ∂μ :=
          (integral_condExp (infoSubfield_le hY)).symm
      _ = ∫ ω, ((μ[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y]) *
            μ[(W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y]) ω ∂μ :=
          integral_congr_ae hpull
      _ = ∫ ω, μ[(X ⁻¹' s ∩ W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | infoSubfield Y] ω ∂μ :=
          integral_congr_ae (hci_st.mono fun ω hω ↦ hω.symm)
      _ = ∫ ω, (X ⁻¹' s ∩ W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
          integral_condExp (infoSubfield_le hY)
      _ = ∫ ω in W ⁻¹' t, (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [← integral_indicator (hW ht)]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ W ⁻¹' t <;> by_cases hω' : ω ∈ X ⁻¹' s <;> simp [hω, hω'])
  let P : (β → E) → Prop := fun f ↦
    ∫ ω in W ⁻¹' t, μ[fun ω' ↦ f (X ω') | infoSubfield Y] ω ∂μ = ∫ ω in W ⁻¹' t, f (X ω) ∂μ
  have hL1_norm : ∀ f g : Lp E 1 (μ.map X), ∫ ω, ‖g (X ω) - f (X ω)‖ ∂μ = ‖g - f‖ := fun f g ↦ by
    have hm : AEStronglyMeasurable (fun x ↦ ‖g x - f x‖) (μ.map X) :=
      ((Lp.aestronglyMeasurable g).sub (Lp.aestronglyMeasurable f)).norm
    rw [← integral_map hX.aemeasurable hm, L1.norm_eq_integral_norm]
    exact integral_congr_ae ((Lp.coeFn_sub g f).symm.mono fun x hx ↦ by
      change ‖g x - f x‖ = ‖(g - f) x‖; rw [← hx]; rfl)
  refine Integrable.induction P ?_ ?_ ?_ ?_ hXmap
  · intro c s hs _
    have hrew : (fun ω' ↦ s.indicator (fun _ ↦ c) (X ω')) =
        fun ω' ↦ ((X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω') • c := by
      ext ω'; by_cases hω : X ω' ∈ s <;> simp [hω]
    have hclm := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp_condExp_comm
      (μ := μ) (m := infoSubfield Y) ((integrable_const (1 : ℝ)).indicator (hX hs))
    change ∫ ω in W ⁻¹' t, μ[fun ω' ↦ s.indicator (fun _ ↦ c) (X ω') | infoSubfield Y] ω ∂μ =
      ∫ ω in W ⁻¹' t, s.indicator (fun _ ↦ c) (X ω) ∂μ
    rw [hrew, setIntegral_congr_ae (hW ht) (hclm.symm.mono fun ω hω _ ↦ by
        simpa [Function.comp_def] using hω), integral_smul_const, integral_smul_const,
      hind_real s hs]
  · intro f g _ hf hg hPf hPg
    have hf' : Integrable (fun ω ↦ f (X ω)) μ := hf.comp_measurable hX
    have hg' : Integrable (fun ω ↦ g (X ω)) μ := hg.comp_measurable hX
    dsimp only [P] at hPf hPg ⊢
    change ∫ ω in W ⁻¹' t, μ[(fun ω' ↦ f (X ω')) + fun ω' ↦ g (X ω') | infoSubfield Y] ω ∂μ =
      ∫ ω in W ⁻¹' t, (f (X ω) + g (X ω)) ∂μ
    rw [setIntegral_congr_ae (hW ht)
        ((condExp_add hf' hg' (infoSubfield Y)).mono fun ω hω _ ↦ hω)]
    simp only [Pi.add_apply]
    rw [integral_add integrable_condExp.integrableOn integrable_condExp.integrableOn,
      integral_add hf'.integrableOn hg'.integrableOn, hPf, hPg]
  · refine isClosed_eq ?_ ?_ <;>
      refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun g hdist ↦ ?_⟩
    · rw [dist_eq_norm] at hdist ⊢
      have hf' : Integrable (fun ω ↦ f (X ω)) μ := (L1.integrable_coeFn f).comp_measurable hX
      have hg' : Integrable (fun ω ↦ g (X ω)) μ := (L1.integrable_coeFn g).comp_measurable hX
      calc ‖(∫ ω in W ⁻¹' t, μ[fun ω' ↦ g (X ω') | infoSubfield Y] ω ∂μ) -
            (∫ ω in W ⁻¹' t, μ[fun ω' ↦ f (X ω') | infoSubfield Y] ω ∂μ)‖
          = ‖∫ ω in W ⁻¹' t, μ[fun ω' ↦ g (X ω') - f (X ω') | infoSubfield Y] ω ∂μ‖ := by
            rw [← integral_sub integrable_condExp.integrableOn integrable_condExp.integrableOn]
            congr 1; exact setIntegral_congr_ae (hW ht)
              ((condExp_sub hg' hf' (infoSubfield Y)).symm.mono fun ω hω _ ↦ hω)
        _ ≤ ∫ ω, ‖μ[fun ω' ↦ g (X ω') - f (X ω') | infoSubfield Y] ω‖ ∂μ :=
            (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
              integrable_condExp.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
        _ ≤ ∫ ω, ‖g (X ω) - f (X ω)‖ ∂μ := integral_norm_condExp_le _
        _ < ε := (hL1_norm f g).trans_lt hdist
    · rw [dist_eq_norm] at hdist ⊢
      have hf' : Integrable (fun ω ↦ f (X ω)) μ := (L1.integrable_coeFn f).comp_measurable hX
      have hg' : Integrable (fun ω ↦ g (X ω)) μ := (L1.integrable_coeFn g).comp_measurable hX
      calc ‖(∫ ω in W ⁻¹' t, g (X ω) ∂μ) - (∫ ω in W ⁻¹' t, f (X ω) ∂μ)‖
          = ‖∫ ω in W ⁻¹' t, (g (X ω) - f (X ω)) ∂μ‖ := by
            rw [← integral_sub hg'.integrableOn hf'.integrableOn]
        _ ≤ ∫ ω, ‖g (X ω) - f (X ω)‖ ∂μ := (norm_integral_le_integral_norm _).trans
            (setIntegral_le_integral (hg'.sub hf').norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _))
        _ < ε := (hL1_norm f g).trans_lt hdist
  · intro f g hfg _ hPf
    have hcomp := ae_of_ae_map hX.aemeasurable hfg; dsimp only [P] at hPf ⊢
    rw [setIntegral_congr_ae (hW ht) ((condExp_congr_ae hcomp).symm.mono fun ω hω _ ↦ hω),
      ← setIntegral_congr_ae (hW ht) (hcomp.mono fun ω hω _ ↦ hω)]
    exact hPf

/-- Conditional independence factorization for scalar `L²` complex random variables. -/
private lemma condExp_mul_of_condIndepFun {m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm' : m' ≤ mΩ) {X Y : Ω → ℂ} (hX : Measurable X) (hY : Measurable Y)
    (hX_l2 : MemLp X 2 μ) (hY_l2 : MemLp Y 2 μ) (hci : CondIndepFun m' hm' X Y μ) :
    μ[fun ω ↦ X ω * Y ω | m'] =ᵐ[μ] fun ω ↦ μ[X | m'] ω * μ[Y | m'] ω := by
  have hmap_ae : ∀ᵐ ω ∂μ, ((condExpKernel μ m') ω).map (fun ω' ↦ (X ω', Y ω')) =
      (((condExpKernel μ m') ω).map X).prod (((condExpKernel μ m') ω).map Y) :=
    (ae_of_ae_trim hm' ((condIndepFun_iff_map_prod_eq_prod_map_map hX hY).mp hci)).mono
      fun ω hω ↦ by
        simpa only [Kernel.map_apply _ (hX.prodMk hY), Kernel.map_apply _ hX, Kernel.map_apply _ hY,
          Kernel.prod_apply] using hω
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm' (hX_l2.integrable_mul hY_l2),
    condExp_ae_eq_integral_condExpKernel hm' (hX_l2.integrable one_le_two),
    condExp_ae_eq_integral_condExpKernel hm' (hY_l2.integrable one_le_two), hmap_ae] with
    ω hXYω hXω hYω hmapω
  change μ[X * Y | m'] ω = μ[X | m'] ω * μ[Y | m'] ω
  have hmul : ∫ y, (X * Y) y ∂(condExpKernel μ m') ω =
      ∫ p : ℂ × ℂ, p.1 * p.2 ∂(((condExpKernel μ m') ω).map fun ω' ↦ (X ω', Y ω')) :=
    (integral_map (hX.prodMk hY).aemeasurable
      (continuous_fst.mul continuous_snd).aestronglyMeasurable).symm
  rw [hXYω, hXω, hYω, hmul, hmapω,
    integral_prod_mul (f := fun x : ℂ ↦ x) (g := fun y : ℂ ↦ y),
    integral_map (f := fun x : ℂ ↦ x) hX.aemeasurable continuous_id.aestronglyMeasurable,
    integral_map (f := fun y : ℂ ↦ y) hY.aemeasurable continuous_id.aestronglyMeasurable]

private lemma memLp_Hhat_entry [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (l : Fin L) (k : Fin K) (n : Fin N) :
    MemLp (fun ω ↦ H_hat l ω k n) 2 μ := by
  have hfp := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  rw [hasFiniteFadingPower_def] at hfp; rw [hasLocalEstimationError_def] at hest
  rw [show (fun ω ↦ H_hat l ω k n) = fun ω ↦ H l ω k n - localEstError H H_hat l ω k n from by
    ext ω; simp [localEstError_apply]]
  exact (hfp.2 l k n).sub (hest.2.2.2.2.1 l k n)

private lemma condExp_localEstError_eq_zero [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hest : HasLocalEstimationError μ H H_hat Sigma) (l : Fin L) (k : Fin K) (n : Fin N) :
    μ[fun ω ↦ localEstError H H_hat l ω k n | infoSubfield (H_hat l)] =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 l
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1 l
  have hind := condExp_indep_eq (infoSubfield_le (measurable_matrix_sub hH hH_hat))
    (infoSubfield_le hH_hat)
    (measurable_matrix_entry (measurable_of_infoSubfield (localEstError H H_hat l)) k
      n).stronglyMeasurable (by
      rw [infoSubfield_def, infoSubfield_def]
      exact (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.1 l |>.symm)
  have hzero : ∫ ω, localEstError H H_hat l ω k n ∂μ = 0 := by
    have h0 := congrFun
      (congrFun ((hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.1 l) k) n
    simpa only [matrixExpectation_apply, Matrix.zero_apply] using h0
  rwa [hzero] at hind

private lemma condExp_H_entry_eq_Hhat [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (l : Fin L) (k : Fin K) (n : Fin N) :
    μ[fun ω ↦ H l ω k n | infoSubfield (H_hat l)] =ᵐ[μ] fun ω ↦ H_hat l ω k n := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 l
  have hE_l2 := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.2.1 l k n
  have hHhat_l2 := memLp_Hhat_entry hest hQ hP l k n
  rw [show (fun ω ↦ H l ω k n) = (fun ω ↦ H_hat l ω k n) + fun ω ↦ localEstError H H_hat l ω k n
    from by ext ω; simp [localEstError_apply]]
  have h1 : μ[fun ω ↦ H_hat l ω k n | infoSubfield (H_hat l)] =ᵐ[μ] fun ω ↦ H_hat l ω k n :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (infoSubfield_le hH_hat)
      (measurable_matrix_entry (measurable_of_infoSubfield (H_hat l)) k n).stronglyMeasurable
      (hHhat_l2.integrable one_le_two))
  filter_upwards [condExp_add (hHhat_l2.integrable one_le_two) (hE_l2.integrable one_le_two)
      (infoSubfield (H_hat l)), h1, condExp_localEstError_eq_zero hest l k n] with ω ha h1ω h2ω
  simp only [Pi.add_apply] at ha; rw [ha, h1ω, h2ω, add_zero]

private lemma condExp_star_eq {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : Integrable f μ) (heq : μ[f | m] =ᵐ[μ] g) :
    μ[fun ω ↦ star (f ω) | m] =ᵐ[μ] fun ω ↦ star (g ω) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm hf (m := m), heq] with
    ω hcω hω
  change star (μ[f | m] ω) = μ[fun ω' ↦ star (f ω') | m] ω at hcω; rw [← hcω, hω]

/-- Lemma 2, diagonal block (`ms.tex:229-232`):
`𝔼[Q_{l, l} | S_l] =ᵐ Ĥ_lᴴ Ĥ_l + Σ_l + P⁻¹ I`. -/
theorem condExpMatrix_gramBlock_diag_eq [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {S : ∀ l, Ω → α l} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma) (hS : ∀ l, Measurable (S l))
    (hmarkov : HasMarkovCSITSharing μ H H_hat S
      (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 hS)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (l : Fin L) :
    condExpMatrix (infoSubfield (S l)) μ (gramBlock H P l l) =ᵐ[μ]
      fun ω ↦ (H_hat l ω)ᴴ * H_hat l ω + Sigma l +
        ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 l
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1 l
  have hE_ind : Indep (infoSubfield (localEstError H H_hat l)) (infoSubfield (H_hat l)) μ := by
    rw [infoSubfield_def, infoSubfield_def]
    exact (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.1 l |>.symm
  have hE_l2 := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.2.1 l
  have hE_cov := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.2.2.1 l
  have hown := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).1 l
  have hci := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).2.1 l
  have hHhat_l2 : ∀ k n, MemLp (fun ω ↦ H_hat l ω k n) 2 μ :=
    fun k n ↦ memLp_Hhat_entry hest hQ hP l k n
  have hint_prod : ∀ {A B : Ω → Matrix (Fin K) (Fin N) ℂ} (i j : Fin N),
      (∀ k n, MemLp (fun ω ↦ A ω k n) 2 μ) → (∀ k n, MemLp (fun ω ↦ B ω k n) 2 μ) →
      Integrable (fun ω ↦ ((A ω)ᴴ * B ω) i j) μ := fun i j hA hB ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact integrable_finsetSum _ fun k _ ↦ (hA k i).star.integrable_mul (hB k j)
  have hentry : ∀ i j : Fin N, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ gramBlock H P l l ω' i j | infoSubfield (S l)] ω =
        ((H_hat l ω)ᴴ * H_hat l ω + Sigma l +
          ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j := fun i j ↦ by
    have hstep1 : μ[fun ω ↦ gramBlock H P l l ω i j | infoSubfield (S l)] =ᵐ[μ]
        μ[fun ω ↦ gramBlock H P l l ω i j | infoSubfield (H_hat l)] := by
      have heq : (fun ω ↦ gramBlock H P l l ω i j) = fun ω ↦
          ((H l ω)ᴴ * H l ω + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j := by
        ext ω; simp [gramBlock_diag]
      rw [heq]
      exact condExp_comp_eq_of_condIndepFun hH hH_hat (hS l) hown hci
        (measurable_matrix_entry (measurable_matrix_add
          (measurable_matrix_mul (measurable_matrix_conjTranspose measurable_id) measurable_id)
          measurable_const) i j).stronglyMeasurable
        (heq ▸ (memLp_gramBlock_entry hQ l l i j).integrable one_le_two)
    have hdecomp : (fun ω ↦ gramBlock H P l l ω i j) =
        (((fun ω ↦ ((H_hat l ω)ᴴ * H_hat l ω) i j) +
          (fun ω ↦ ((H_hat l ω)ᴴ * localEstError H H_hat l ω) i j)) +
          (fun ω ↦ ((localEstError H H_hat l ω)ᴴ * H_hat l ω) i j)) +
          ((fun ω ↦ ((localEstError H H_hat l ω)ᴴ * localEstError H H_hat l ω) i j) +
          (fun _ ↦ (((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j)) := by
      ext ω; simp only [Pi.add_apply]; rw [gramBlock_diag, ← add_localEstError H H_hat l ω]
      simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]; ring
    have hint1 := hint_prod i j hHhat_l2 hHhat_l2
    have hint2 := hint_prod i j hHhat_l2 hE_l2
    have hint3 := hint_prod i j hE_l2 hHhat_l2
    have hint4 := hint_prod i j hE_l2 hE_l2
    have hc1 : μ[fun ω ↦ ((H_hat l ω)ᴴ * H_hat l ω) i j | infoSubfield (H_hat l)] =ᵐ[μ]
        fun ω ↦ ((H_hat l ω)ᴴ * H_hat l ω) i j :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (infoSubfield_le hH_hat)
        (measurable_matrix_entry (measurable_matrix_mul
          (measurable_matrix_conjTranspose (measurable_of_infoSubfield (H_hat l)))
          (measurable_of_infoSubfield (H_hat l))) i j).stronglyMeasurable hint1)
    have hc2 : μ[fun ω ↦ ((H_hat l ω)ᴴ * localEstError H H_hat l ω) i j |
        infoSubfield (H_hat l)] =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
      have hterm : ∀ k : Fin K, μ[fun ω ↦ star (H_hat l ω k i) * localEstError H H_hat l ω k j |
          infoSubfield (H_hat l)] =ᵐ[μ] fun _ ↦ (0 : ℂ) := fun k ↦ by
        have hsm : StronglyMeasurable[infoSubfield (H_hat l)] (fun ω ↦ star (H_hat l ω k i)) :=
          (Complex.continuous_conj.measurable.comp
            (measurable_matrix_entry (measurable_of_infoSubfield (H_hat l)) k i)).stronglyMeasurable
        have hpull := condExp_bilin_of_stronglyMeasurable_left (B := ContinuousLinearMap.mul ℝ ℂ)
          hsm ((hHhat_l2 k i).star.integrable_mul (hE_l2 k j)) ((hE_l2 k j).integrable one_le_two)
        filter_upwards [hpull, condExp_localEstError_eq_zero hest l k j] with ω hpω h0ω
        simp only [ContinuousLinearMap.mul_apply'] at hpω; rw [hpω, h0ω, mul_zero]
      filter_upwards [condExp_finsetSum (s := Finset.univ)
          (f := fun k ω ↦ star (H_hat l ω k i) * localEstError H H_hat l ω k j)
          (fun k _ ↦ (hHhat_l2 k i).star.integrable_mul (hE_l2 k j)) (infoSubfield (H_hat l)),
        ae_all_iff.mpr hterm] with ω hsω htω
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [show (fun ω' ↦ ∑ k, star (H_hat l ω' k i) * localEstError H H_hat l ω' k j) =
          ∑ k, fun ω' ↦ star (H_hat l ω' k i) * localEstError H H_hat l ω' k j from by
        ext ω'; simp [Finset.sum_apply], hsω, Finset.sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ htω k
    have hc3 : μ[fun ω ↦ ((localEstError H H_hat l ω)ᴴ * H_hat l ω) i j |
        infoSubfield (H_hat l)] =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
      have hterm : ∀ k : Fin K, μ[fun ω ↦ star (localEstError H H_hat l ω k i) * H_hat l ω k j |
          infoSubfield (H_hat l)] =ᵐ[μ] fun _ ↦ (0 : ℂ) := fun k ↦ by
        have hEs : MemLp (fun ω ↦ star (localEstError H H_hat l ω k i)) 2 μ := (hE_l2 k i).star
        have hpull := condExp_bilin_of_stronglyMeasurable_right (B := ContinuousLinearMap.mul ℝ ℂ)
          (measurable_matrix_entry (measurable_of_infoSubfield (H_hat l)) k j).stronglyMeasurable
          (hEs.integrable_mul (hHhat_l2 k j)) (hEs.integrable one_le_two)
        filter_upwards [hpull, condExp_star_eq ((hE_l2 k i).integrable one_le_two)
            (condExp_localEstError_eq_zero hest l k i)] with ω hpω hs0
        simp only [ContinuousLinearMap.mul_apply'] at hpω; rw [hpω, hs0, star_zero, zero_mul]
      filter_upwards [condExp_finsetSum (s := Finset.univ)
          (f := fun k ω ↦ star (localEstError H H_hat l ω k i) * H_hat l ω k j)
          (fun k _ ↦ (hE_l2 k i).star.integrable_mul (hHhat_l2 k j)) (infoSubfield (H_hat l)),
        ae_all_iff.mpr hterm] with ω hsω htω
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [show (fun ω' ↦ ∑ k, star (localEstError H H_hat l ω' k i) * H_hat l ω' k j) =
          ∑ k, fun ω' ↦ star (localEstError H H_hat l ω' k i) * H_hat l ω' k j from by
        ext ω'; simp [Finset.sum_apply], hsω, Finset.sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ htω k
    have hc4 : μ[fun ω ↦ ((localEstError H H_hat l ω)ᴴ * localEstError H H_hat l ω) i j |
        infoSubfield (H_hat l)] =ᵐ[μ] fun _ ↦ Sigma l i j := by
      have hind := condExp_indep_eq (infoSubfield_le (measurable_matrix_sub hH hH_hat))
        (infoSubfield_le hH_hat)
        (measurable_matrix_entry (measurable_matrix_mul
          (measurable_matrix_conjTranspose (measurable_of_infoSubfield (localEstError H H_hat l)))
          (measurable_of_infoSubfield (localEstError H H_hat l))) i j).stronglyMeasurable hE_ind
      rwa [show ∫ ω, ((localEstError H H_hat l ω)ᴴ * localEstError H H_hat l ω) i j ∂μ =
          Sigma l i j from by
        simpa only [matrixExpectation_apply] using congrFun (congrFun hE_cov i) j] at hind
    have hc5 := condExp_const (μ := μ) (infoSubfield_le hH_hat)
      ((((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j)
    rw [hdecomp] at hstep1 ⊢
    filter_upwards [hstep1,
      condExp_add ((hint1.add hint2).add hint3) (hint4.add (integrable_const _))
        (infoSubfield (H_hat l)),
      condExp_add (hint1.add hint2) hint3 (infoSubfield (H_hat l)),
      condExp_add hint1 hint2 (infoSubfield (H_hat l)),
      condExp_add hint4 (integrable_const _) (infoSubfield (H_hat l)),
      hc1, hc2, hc3, hc4] with ω hs ha1ω ha2ω ha3ω ha4ω hc1ω hc2ω hc3ω hc4ω
    simp only [Pi.add_apply] at ha1ω ha2ω ha3ω ha4ω
    rw [hs, ha1ω, ha2ω, ha3ω, ha4ω, hc1ω, hc2ω, hc3ω, hc4ω, hc5]
    simp only [Matrix.add_apply]; ring
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j] with ω hω
  ext i j; simpa [condExpMatrix_apply] using hω i j

/-- Lemma 2, off-diagonal block (`ms.tex:237-242`):
for `j ≠ l`, `𝔼[Q_{l, j} t_j | S_l] =ᵐ Ĥ_lᴴ 𝔼[Ĥ_j t_j | S_l]`. -/
theorem condExp_gramBlock_offDiag_mul_eq [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {S : ∀ l, Ω → α l} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma) (hS : ∀ l, Measurable (S l))
    (hmarkov : HasMarkovCSITSharing μ H H_hat S
      (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 hS)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t)
    {l j : Fin L} (hlj : l ≠ j) :
    μ[fun ω ↦ matVec (gramBlock H P l j ω) (t j ω) | infoSubfield (S l)] =ᵐ[μ]
      fun ω ↦ matVec (H_hat l ω)ᴴ
        (μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1
  have hfp := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  rw [hasFiniteFadingPower_def] at hfp
  have hHhat_l2 : ∀ i k n, MemLp (fun ω ↦ H_hat i ω k n) 2 μ :=
    fun i k n ↦ memLp_Hhat_entry hest hQ hP i k n
  have hown := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).1
  have hci_lj := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).2.2.1 l j hlj
  have hci_jl := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).2.2.1 j l hlj.symm
  have hci_HH := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).2.2.2 l j hlj
  have hmSl_le : infoSubfield (S l) ≤ infoSubfield (fun ω ↦ (S l ω, S j ω)) := by
    rw [infoSubfield_def]
    exact (measurable_fst.comp (measurable_of_infoSubfield (fun ω ↦ (S l ω, S j ω)))).comap_le
  have hmSj_le : infoSubfield (S j) ≤ infoSubfield (fun ω ↦ (S l ω, S j ω)) := by
    rw [infoSubfield_def]
    exact (measurable_snd.comp (measurable_of_infoSubfield (fun ω ↦ (S l ω, S j ω)))).comap_le
  have hmSlj_le := infoSubfield_le ((hS l).prodMk (hS j))
  have hind_Hhat : IndepFun (H_hat l) (H_hat j) μ :=
    ((hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.2.2.2.indepFun hlj).comp
      measurable_fst measurable_fst
  have hHhat_prod_l2 : ∀ k n₁ n₂,
      MemLp (fun ω ↦ star (H_hat l ω k n₁) * H_hat j ω k n₂) 2 μ := fun k n₁ n₂ ↦ by
    have hsm_p : AEStronglyMeasurable (fun ω ↦ star (H_hat l ω k n₁) * H_hat j ω k n₂) μ :=
      ((hHhat_l2 l k n₁).star.aestronglyMeasurable).mul (hHhat_l2 j k n₂).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm_p]
    have hind_n := hind_Hhat.comp
      ((continuous_norm.pow 2).measurable.comp
        (Complex.continuous_conj.measurable.comp (measurable_matrix_entry measurable_id k n₁)))
      ((continuous_norm.pow 2).measurable.comp (measurable_matrix_entry measurable_id k n₂))
    exact (hind_n.integrable_mul (hHhat_l2 l k n₁).star.norm.integrable_sq
      (hHhat_l2 j k n₂).norm.integrable_sq).congr (Eventually.of_forall fun ω ↦ by simp [mul_pow])
  have ht_coord_l2 : ∀ n₂, MemLp (fun ω ↦ t j ω n₂) 2 μ := fun n₂ ↦
    ((EuclideanSpace.proj n₂ : EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ).comp_memLp' (tp_mem ht j))
  have ht_coord_sm : ∀ n₂,
      StronglyMeasurable[infoSubfield (fun ω ↦ (S l ω, S j ω))] (fun ω ↦ t j ω n₂) := fun n₂ ↦
    ((EuclideanSpace.proj n₂).continuous.comp_stronglyMeasurable (tp_sm ht j)).mono hmSj_le
  have hint_Qlj := integrable_gramBlock_mul_precoder hS hQ ht l j
  have hint_Hhat_t : Integrable (fun ω ↦ matVec (H_hat j ω) (t j ω)) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ matVec (H_hat j ω) (t j ω)) μ :=
      (stronglyMeasurable_matVec (hH_hat j)
        ((tp_sm ht j).mono (infoSubfield_le (hS j)))).aestronglyMeasurable
    have hfrob_l2 : MemLp (fun ω ↦ Real.sqrt (frobeniusNormSq (H_hat j ω))) 2 μ := by
      have hsm_f : AEStronglyMeasurable (fun ω ↦ Real.sqrt (frobeniusNormSq (H_hat j ω))) μ := by
        simp only [frobeniusNormSq_def]
        exact (Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun n _ ↦
            (measurable_matrix_entry (hH_hat j) k n).norm.pow_const 2)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hsm_f]
      exact (integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
        (hHhat_l2 j k n).norm.integrable_sq).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (frobeniusNormSq_nonneg _), frobeniusNormSq_def])
    refine (hfrob_l2.integrable_mul (tp_mem ht j).norm).mono' hmeas
      (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_sq_le_sq (by
      simp only [Pi.mul_apply]; rw [mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg _)]
      exact norm_sq_matVec_le_frobenius _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hcoord : ∀ n₁ : Fin N, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω') | infoSubfield (S l)] ω n₁ =
        matVec (H_hat l ω)ᴴ
          (μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) n₁ := fun n₁ ↦ by
    have hprojL := ((EuclideanSpace.proj n₁).restrictScalars ℝ).comp_condExp_comm
      (m := infoSubfield (S l)) hint_Qlj
    have hprojR : ∀ k : Fin K,
        (fun ω ↦ μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω k) =ᵐ[μ]
          μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') k | infoSubfield (S l)] := fun k ↦
      ((EuclideanSpace.proj k).restrictScalars ℝ).comp_condExp_comm hint_Hhat_t
    have htower := (condExp_condExp_of_le (μ := μ)
      (f := fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω') n₁) hmSl_le hmSlj_le).symm
    have hmem_Q : ∀ n₂ : Fin N, MemLp (fun ω' ↦ ((H l ω')ᴴ * H j ω') n₁ n₂) 2 μ := fun n₂ ↦ by
      simpa [gramBlock_offDiag _ _ hlj] using memLp_gramBlock_entry hQ l j n₁ n₂
    have hinner : μ[fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω') n₁ |
        infoSubfield (fun ω ↦ (S l ω, S j ω))] =ᵐ[μ]
        fun ω ↦ ∑ k : Fin K, star (H_hat l ω k n₁) * matVec (H_hat j ω) (t j ω) k := by
      rw [show (fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω') n₁) =
          ∑ n₂ : Fin N, fun ω' ↦ ((H l ω')ᴴ * H j ω') n₁ n₂ * t j ω' n₂ from by
        ext ω'; simp only [matVec_apply, gramBlock_offDiag _ _ hlj, Finset.sum_apply]]
      have hterm_n₂ : ∀ n₂ : Fin N,
          μ[fun ω' ↦ ((H l ω')ᴴ * H j ω') n₁ n₂ * t j ω' n₂ |
            infoSubfield (fun ω ↦ (S l ω, S j ω))] =ᵐ[μ]
            fun ω ↦ ((H_hat l ω)ᴴ * H_hat j ω) n₁ n₂ * t j ω n₂ := fun n₂ ↦ by
        have hpull := condExp_bilin_of_stronglyMeasurable_right (B := ContinuousLinearMap.mul ℝ ℂ)
          (ht_coord_sm n₂) ((hmem_Q n₂).integrable_mul (ht_coord_l2 n₂))
          ((hmem_Q n₂).integrable one_le_two)
        have hterm_k : ∀ k : Fin K, μ[fun ω' ↦ star (H l ω' k n₁) * H j ω' k n₂ |
            infoSubfield (fun ω ↦ (S l ω, S j ω))] =ᵐ[μ]
            fun ω ↦ star (H_hat l ω k n₁) * H_hat j ω k n₂ := fun k ↦ by
          have hfac : μ[fun ω' ↦ star (H l ω' k n₁) * H j ω' k n₂ |
              infoSubfield (fun ω ↦ (S l ω, S j ω))] =ᵐ[μ]
              fun ω ↦ μ[fun ω' ↦ star (H l ω' k n₁) | infoSubfield (fun ω ↦ (S l ω, S j ω))] ω *
                μ[fun ω' ↦ H j ω' k n₂ | infoSubfield (fun ω ↦ (S l ω, S j ω))] ω :=
            condExp_mul_of_condIndepFun hmSlj_le
              (Complex.continuous_conj.measurable.comp (measurable_matrix_entry (hH l) k n₁))
              (measurable_matrix_entry (hH j) k n₂) (hfp.2 l k n₁).star (hfp.2 j k n₂)
              (hci_HH.comp
                (Complex.continuous_conj.measurable.comp
                  (measurable_matrix_entry measurable_id k n₁))
                (measurable_matrix_entry measurable_id k n₂))
          have hXl : μ[fun ω' ↦ star (H l ω' k n₁) | infoSubfield (fun ω ↦ (S l ω, S j ω))] =ᵐ[μ]
              fun ω ↦ star (H_hat l ω k n₁) :=
            (condExp_comp_eq_of_condIndepFun (hH l) (hH_hat l) ((hS l).prodMk (hS j))
              ((hown l).trans hmSl_le) hci_lj
              (Complex.continuous_conj.measurable.comp
                (measurable_matrix_entry measurable_id k n₁)).stronglyMeasurable
              ((hfp.2 l k n₁).star.integrable one_le_two)).trans
              (condExp_star_eq ((hfp.2 l k n₁).integrable one_le_two)
                (condExp_H_entry_eq_Hhat hest hQ hP l k n₁))
          have hYj : μ[fun ω' ↦ H j ω' k n₂ | infoSubfield (fun ω ↦ (S l ω, S j ω))] =ᵐ[μ]
              fun ω ↦ H_hat j ω k n₂ :=
            (condExp_comp_eq_of_condIndepFun (hH j) (hH_hat j) ((hS l).prodMk (hS j))
              ((hown j).trans hmSj_le) (hci_jl.comp measurable_id measurable_swap)
              (measurable_matrix_entry measurable_id k n₂).stronglyMeasurable
              ((hfp.2 j k n₂).integrable one_le_two)).trans
              (condExp_H_entry_eq_Hhat hest hQ hP j k n₂)
          filter_upwards [hfac, hXl, hYj] with ω hfω hlω hjω; rw [hfω, hlω, hjω]
        filter_upwards [hpull, condExp_finsetSum (s := Finset.univ)
            (f := fun k ω' ↦ star (H l ω' k n₁) * H j ω' k n₂)
            (fun k _ ↦ (hfp.2 l k n₁).star.integrable_mul (hfp.2 j k n₂))
            (infoSubfield (fun ω ↦ (S l ω, S j ω))), ae_all_iff.mpr hterm_k] with ω hpω hskω htkω
        simp only [ContinuousLinearMap.mul_apply'] at hpω; rw [hpω]
        have hmat : μ[fun ω' ↦ ((H l ω')ᴴ * H j ω') n₁ n₂ |
            infoSubfield (fun ω ↦ (S l ω, S j ω))] ω = ((H_hat l ω)ᴴ * H_hat j ω) n₁ n₂ := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [show (fun ω' ↦ ∑ k, star (H l ω' k n₁) * H j ω' k n₂) =
              ∑ k, fun ω' ↦ star (H l ω' k n₁) * H j ω' k n₂ from by
            ext ω'; simp [Finset.sum_apply], hskω, Finset.sum_apply]
          exact Finset.sum_congr rfl fun k _ ↦ htkω k
        rw [hmat]
      filter_upwards [condExp_finsetSum (s := Finset.univ)
          (f := fun n₂ ω' ↦ ((H l ω')ᴴ * H j ω') n₁ n₂ * t j ω' n₂)
          (fun n₂ _ ↦ (hmem_Q n₂).integrable_mul (ht_coord_l2 n₂))
          (infoSubfield (fun ω ↦ (S l ω, S j ω))), ae_all_iff.mpr hterm_n₂] with ω hscω htnω
      rw [hscω, Finset.sum_apply, Finset.sum_congr rfl fun n₂ _ ↦ htnω n₂]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matVec_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ by ring
    have houter : μ[fun ω' ↦ ∑ k : Fin K, star (H_hat l ω' k n₁) * matVec (H_hat j ω') (t j ω') k |
        infoSubfield (S l)] =ᵐ[μ] fun ω ↦ ∑ k : Fin K, star (H_hat l ω k n₁) *
          μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') k | infoSubfield (S l)] ω := by
      have hint_term : ∀ k : Fin K,
          Integrable (fun ω' ↦ star (H_hat l ω' k n₁) * matVec (H_hat j ω') (t j ω') k) μ :=
        fun k ↦ by
          simp only [matVec_apply, Finset.mul_sum]
          exact integrable_finsetSum _ fun n₂ _ ↦
            ((hHhat_prod_l2 k n₁ n₂).integrable_mul (ht_coord_l2 n₂)).congr
              (Eventually.of_forall fun ω' ↦ by simp only [Pi.mul_apply]; ring)
      have hpull_k : ∀ k : Fin K,
          μ[fun ω' ↦ star (H_hat l ω' k n₁) * matVec (H_hat j ω') (t j ω') k |
            infoSubfield (S l)] =ᵐ[μ] fun ω ↦ star (H_hat l ω k n₁) *
              μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') k | infoSubfield (S l)] ω := fun k ↦ by
        have hsm_k : StronglyMeasurable[infoSubfield (S l)] (fun ω ↦ star (H_hat l ω k n₁)) :=
          (Complex.continuous_conj.measurable.comp
            (measurable_matrix_entry (measurable_of_infoSubfield (H_hat l)) k
              n₁)).stronglyMeasurable.mono (hown l)
        simpa only [ContinuousLinearMap.mul_apply'] using
          condExp_bilin_of_stronglyMeasurable_left (B := ContinuousLinearMap.mul ℝ ℂ) hsm_k
            (hint_term k)
            ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin K) →L[ℂ] ℂ).integrable_comp hint_Hhat_t)
      filter_upwards [condExp_finsetSum (s := Finset.univ)
          (f := fun k ω' ↦ star (H_hat l ω' k n₁) * matVec (H_hat j ω') (t j ω') k)
          (fun k _ ↦ hint_term k) (infoSubfield (S l)), ae_all_iff.mpr hpull_k] with ω hsω hpω
      rw [show (fun ω' ↦ ∑ k, star (H_hat l ω' k n₁) * matVec (H_hat j ω') (t j ω') k) =
          ∑ k, fun ω' ↦ star (H_hat l ω' k n₁) * matVec (H_hat j ω') (t j ω') k from by
        ext ω'; simp [Finset.sum_apply], hsω, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hpω k
    filter_upwards [hprojL, htower, condExp_congr_ae hinner (m := infoSubfield (S l)), houter,
      ae_all_iff.mpr hprojR] with ω hLω htω hciω hoω hRω
    rw [show μ[fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω') | infoSubfield (S l)] ω n₁ =
      μ[fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω') n₁ | infoSubfield (S l)] ω from hLω,
      htω, hciω, hoω, matVec_apply]
    simp only [Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hRω k]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω; ext n₁; exact hω n₁

/-- Helper: `𝔼[g_{l, k} | S_l] =ᵐ Ĥ_lᴴ e_k` under Assumptions 1 and 2 (`ms.tex:245`). -/
theorem condExp_localChannelVec_eq [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {S : ∀ l, Ω → α l} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma) (hS : ∀ l, Measurable (S l))
    (hmarkov : HasMarkovCSITSharing μ H H_hat S
      (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 hS)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (l : Fin L) (k : Fin K) :
    μ[localChannelVec H l k | infoSubfield (S l)] =ᵐ[μ] localChannelVec H_hat l k := by
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1 l
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 l
  have hown := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).1 l
  have hci := (hasMarkovCSITSharing_def μ H H_hat S _ hS ▸ hmarkov).2.1 l
  have hfp := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  have hcoord : ∀ n : Fin N, ∀ᵐ ω ∂μ,
      μ[localChannelVec H l k | infoSubfield (S l)] ω n = localChannelVec H_hat l k ω n := by
    intro n
    have hproj : (fun ω ↦ μ[localChannelVec H l k | infoSubfield (S l)] ω n) =ᵐ[μ]
        μ[fun ω' ↦ star (H l ω' k n) | infoSubfield (S l)] := by
      simpa [Function.comp_def, localChannelVec_apply] using
        ((EuclideanSpace.proj n).restrictScalars ℝ).comp_condExp_comm
          (m := infoSubfield (S l)) ((memLp_localChannelVec hfp l k).integrable one_le_two)
    have h1 := (condExp_comp_eq_of_condIndepFun hH hH_hat (hS l) hown hci
      (Complex.continuous_conj.measurable.comp
        (measurable_matrix_entry measurable_id k n)).stronglyMeasurable
      (((hasFiniteFadingPower_def μ H ▸ hfp).2 l k n).star.integrable one_le_two)).trans
      (condExp_star_eq (((hasFiniteFadingPower_def μ H ▸ hfp).2 l k n).integrable one_le_two)
        (condExp_H_entry_eq_Hhat hest hQ hP l k n))
    filter_upwards [hproj, h1] with ω hpω h1ω; rw [hpω, localChannelVec_apply]; exact h1ω
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω; ext n; exact hω n

/-- Lemma 2 (`ms.tex:218-246`):
Under Assumptions 1 and 2 and `HasFiniteGramSecondMoment`, linear stationarity is equivalent to
`t_l(ω) = F_l(ω) (e_k - ∑_{j ≠ l} 𝔼[Ĥ_j t_j | S_l](ω))` almost surely for all `l`. -/
theorem stationarity_imperfect_iff [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {S : ∀ l, Ω → α l} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma) (hS : ∀ l, Measurable (S l))
    (hmarkov : HasMarkovCSITSharing μ H H_hat S
      (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1 hS)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) (hfin : HasFiniteMSE μ (unitWeights K) H P k t) :
    IsStationaryLinear μ S H P k t ↔
      ∀ l, t l =ᵐ[μ] fun ω ↦ matVec (localMMSEStage H_hat Sigma P l ω)
        (stdBasisVec K k - ∑ j ∈ Finset.univ.erase l,
          μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) := by
  have hSigma := posSemidef_sigma_of_hasLocalEstimationError hest
  rw [isStationaryLinear_def]; simp only [ht, hfin, true_and]
  refine forall_congr' fun l ↦ ?_
  have hoff_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.univ.erase l,
      μ[fun ω' ↦ matVec (gramBlock H P l j ω') (t j ω') | infoSubfield (S l)] ω =
        matVec (H_hat l ω)ᴴ
          (μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) :=
    ae_all_iff.mpr fun j ↦ by
      by_cases hj : j ∈ Finset.univ.erase l
      · exact (condExp_gramBlock_offDiag_mul_eq hest hS hmarkov hQ hP ht
          (Finset.ne_of_mem_erase hj).symm).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun _ h ↦ (hj h).elim
  let Ql : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦
    (H_hat l ω)ᴴ * H_hat l ω + Sigma l + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hQl_pd : ∀ ω, (Ql ω).PosDef := fun ω ↦ posDef_regGram (H_hat l ω) (hSigma l) (inv_pos.mpr hP)
  have hres_ae : ∀ᵐ ω ∂μ,
      stationarityResidual μ S H P k t l ω = 0 ↔
        t l ω = matVec (localMMSEStage H_hat Sigma P l ω)
          (stdBasisVec K k - ∑ j ∈ Finset.univ.erase l,
            μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) := by
    filter_upwards [condExpMatrix_gramBlock_diag_eq hest hS hmarkov hQ hP l, hoff_all,
      condExp_localChannelVec_eq hest hS hmarkov hQ hP l k] with ω hdω hoω hgω
    rw [stationarityResidual_def, hdω, hgω, localChannelVec_def,
      Finset.sum_congr rfl hoω, ← matVec_sum_right]
    change matVec (Ql ω) (t l ω) +
        matVec (H_hat l ω)ᴴ (∑ j ∈ Finset.univ.erase l,
            μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) -
        matVec (H_hat l ω)ᴴ (stdBasisVec K k) = 0 ↔ _
    rw [show matVec (Ql ω) (t l ω) +
        matVec (H_hat l ω)ᴴ (∑ j ∈ Finset.univ.erase l,
            μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) -
        matVec (H_hat l ω)ᴴ (stdBasisVec K k) =
        matVec (Ql ω) (t l ω) - matVec (H_hat l ω)ᴴ (stdBasisVec K k -
          ∑ j ∈ Finset.univ.erase l,
            μ[fun ω' ↦ matVec (H_hat j ω') (t j ω') | infoSubfield (S l)] ω) from by
      rw [matVec_sub]; abel, sub_eq_zero, localMMSEStage_def, matVec_mul]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hQl_pd ω).isUnit
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (matVec (Ql ω)⁻¹) h
      rwa [← matVec_mul, Matrix.nonsing_inv_mul _ hdet, matVec_one] at h'
    · rw [h, ← matVec_mul, Matrix.mul_nonsing_inv (Ql ω) hdet, matVec_one]
  exact ⟨fun h ↦ by filter_upwards [h, hres_ae] with ω hω hiff; exact hiff.mp hω,
    fun h ↦ by filter_upwards [h, hres_ae] with ω hω hiff; exact hiff.mpr hω⟩

end LocalMMSEAndLemma2

/-! ### 3. Unidirectional CSIT Information Structure (`eq:unidirectional_CSIT`) -/

section UnidirectionalCSIT

variable {Ω : Type*} {L N K : ℕ}

/-- Unidirectional CSIT sharing `S_l = (Ĥ_0, …, Ĥ_l)` along a serial fronthaul
(`ms.tex:308-310`, Eq. (20)). -/
def unidirectionalCSIT (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    Fin (l.1 + 1) → Matrix (Fin K) (Fin N) ℂ :=
  fun i ↦ H_hat ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt l.2)⟩ ω

theorem unidirectionalCSIT_def (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L) (ω : Ω) :
    unidirectionalCSIT H_hat l ω =
      fun i : Fin (l.1 + 1) ↦ H_hat ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt l.2)⟩ ω := by
  rfl

@[simp]
theorem unidirectionalCSIT_apply (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (l : Fin L)
    (ω : Ω) (i : Fin (l.1 + 1)) :
    unidirectionalCSIT H_hat l ω i =
      H_hat ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt l.2)⟩ ω := by
  rfl

theorem measurable_unidirectionalCSIT [MeasurableSpace Ω]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    (l : Fin L) : Measurable (unidirectionalCSIT H_hat l) :=
  Measurable.of_eval fun i ↦ hH_hat ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt l.2)⟩

theorem infoSubfield_le_unidirectionalCSIT (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {j l : Fin L} (hjl : j.1 ≤ l.1) :
    infoSubfield (H_hat j) ≤ infoSubfield (unidirectionalCSIT H_hat l) := by
  rw [infoSubfield_def]
  have heval : Measurable[infoSubfield (unidirectionalCSIT H_hat l)] (H_hat j) := by
    let idx : Fin (l.1 + 1) := ⟨j.1, Nat.lt_succ_of_le hjl⟩
    have heq : H_hat j = fun ω ↦ unidirectionalCSIT H_hat l ω idx := by
      ext ω k n; simp [idx]
    rw [heq]
    exact (measurable_pi_apply idx).comp (measurable_of_infoSubfield (unidirectionalCSIT H_hat l))
  exact heval.comap_le

theorem hasMarkovCSITSharing_unidirectionalCSIT [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hest : HasLocalEstimationError μ H H_hat Sigma) :
    HasMarkovCSITSharing μ H H_hat (unidirectionalCSIT H_hat)
      (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
      (measurable_unidirectionalCSIT (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1) :=
  hasMarkovCSITSharing_of_measurable_Hhat hest
    (measurable_unidirectionalCSIT (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1)
    (fun _ ↦ infoSubfield_le_unidirectionalCSIT H_hat le_rfl)
    (fun l ↦ @Measurable.of_eval _ _ _ (⨆ j : Fin L, infoSubfield (H_hat j)) _ _ fun i ↦
      (measurable_of_infoSubfield
        (H_hat ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt l.2)⟩)).mono
        (le_iSup (fun j ↦ infoSubfield (H_hat j))
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt l.2)⟩) le_rfl)

end UnidirectionalCSIT

end Papers.arxiv_2104_15027
