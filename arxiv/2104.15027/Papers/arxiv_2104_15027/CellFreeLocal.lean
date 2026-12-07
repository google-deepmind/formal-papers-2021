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
public import Papers.arxiv_2104_15027.CellFreeMIMO
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.LinearAlgebra
public import Papers.arxiv_2104_15027.QuadraticTeams
public import Papers.arxiv_2104_15027.QuadraticTeamsBounds
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Cell-Free Massive MIMO: Local TMMSE Precoding with No CSIT Sharing

Formalizes Section IV-A of `arXiv:2104.15027v2` under standard Lean axioms: optimal TMMSE
precoding with no CSIT sharing (`th:teamMMSE_local`), its NLoS diagonal specialization
(`eq:localMMSE`), and a genuine complex Gaussian joint non-vacuity witness.

## Main declarations

* `localPi`, `localCoeffMatrix`, `localTMMSEPrecoder`, `teamMMSE_local_isTeamOptimal`,
  `isDiag_localPi_of_row_sign_invariance`,
  `row_sign_invariance_of_independent_properComplexGaussian_rows`,
  `localTMMSE_eq_localMMSE_of_isDiag`, `cellFree_local_nonvacuous`
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### 3. Theorem 4: Optimal TMMSE Precoding with No CSIT Sharing and NLoS Diagonal Form -/

section LocalCSITTheorem4

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Expected local MMSE projection matrix `Π_l := 𝔼[Ĥ_l F_l] = 𝔼[P_l]` (`ms.tex:264`). -/
noncomputable def localPi (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    Matrix (Fin K) (Fin K) ℂ :=
  matrixExpectation μ (localMMSEProj H_hat Sigma P l)

theorem localPi_def (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    localPi μ H_hat Sigma P l = matrixExpectation μ (localMMSEProj H_hat Sigma P l) := by rfl

private lemma integrable_localMMSEProj_entry {μ : Measure Ω} [IsFiniteMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (i j : Fin K) :
    Integrable (fun ω ↦ localMMSEProj H_hat Sigma P l ω i j) μ :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_matrix_entry ((measurable_localMMSEProj_comap H_hat Sigma P l).mono
      (infoSubfield_le (hH_hat l)) le_rfl) i j).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_localMMSEProj_apply_le_one H_hat hSigma hP l ω i j)

theorem posSemidef_localPi {μ : Measure Ω} [IsFiniteMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) :
    (localPi μ H_hat Sigma P l).PosSemidef :=
  posSemidef_matrixExpectation (integrable_localMMSEProj_entry hH_hat hSigma hP l)
    (Eventually.of_forall fun ω ↦ posSemidef_localMMSEProj H_hat hSigma hP l ω)

theorem posDef_one_sub_localPi {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) :
    ((1 : Matrix (Fin K) (Fin K) ℂ) - localPi μ H_hat Sigma P l).PosDef := by
  have heq : (1 : Matrix (Fin K) (Fin K) ℂ) - localPi μ H_hat Sigma P l =
      matrixExpectation μ (fun ω ↦ 1 - localMMSEProj H_hat Sigma P l ω) := by
    ext i j; simp only [Matrix.sub_apply, localPi_def, matrixExpectation_apply]
    rw [integral_sub (integrable_const _) (integrable_localMMSEProj_entry hH_hat hSigma hP l i j),
      integral_const, probReal_univ, one_smul]
  rw [heq]
  exact posDef_matrixExpectation
    (fun i j ↦ (integrable_const _).sub (integrable_localMMSEProj_entry hH_hat hSigma hP l i j))
    (fun ω ↦ posDef_one_sub_localMMSEProj H_hat hSigma hP l ω)

/-- Optimal statistical precoding matrix `C_l` solving `C_l + ∑_{j ≠ l} Π_j C_j = I`. -/
noncomputable def localCoeffMatrix (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    Matrix (Fin K) (Fin K) ℂ :=
  localCoeffBlockSol (localPi μ H_hat Sigma P) l

theorem localCoeffMatrix_def (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    localCoeffMatrix μ H_hat Sigma P l = localCoeffBlockSol (localPi μ H_hat Sigma P) l := by rfl

/-- Optimal local-CSIT TMMSE precoder `t^\star_{l, k}(Ĥ_l) = F_l C_l e_k` (`ms.tex:260`). -/
noncomputable def localTMMSEPrecoder (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    EuclideanSpace ℂ (Fin N) :=
  matVec (localMMSEStage H_hat Sigma P l ω * localCoeffMatrix μ H_hat Sigma P l) (stdBasisVec K k)

theorem localTMMSEPrecoder_def (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    localTMMSEPrecoder μ H_hat Sigma P k l ω =
      matVec (localMMSEStage H_hat Sigma P l ω * localCoeffMatrix μ H_hat Sigma P l)
        (stdBasisVec K k) := by rfl

/-- Theorem 4 (`ms.tex:255-273`):
Under no CSIT sharing (`S_l = Ĥ_l`), `t^\star_{l, k}(Ĥ_l) = F_l C_l e_k` is the unique
TMMSE-optimal precoder and the matrices `C_l` uniquely solve `C_l + ∑_{j ≠ l} Π_j C_j = I`. -/
theorem teamMMSE_local_isTeamOptimal [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (k : Fin K) :
    let t_star := localTMMSEPrecoder μ H_hat Sigma P k
    IsTeamPrecoder μ H_hat t_star ∧
      HasBlockGramL2 μ H t_star ∧
      IsStationaryLinear μ H_hat H P k t_star ∧
      IsTeamOptimal μ H_hat (unitWeights K) H P k t_star ∧
      (∀ t, IsTeamOptimal μ H_hat (unitWeights K) H P k t → ∀ l, t l =ᵐ[μ] t_star l) ∧
      (∃! C : Fin L → Matrix (Fin K) (Fin K) ℂ,
        ∀ l, C l + ∑ j ∈ Finset.univ.erase l, localPi μ H_hat Sigma P j * C j = 1) := by
  intro t_star
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1
  have hSigma := posSemidef_sigma_of_hasLocalEstimationError hest
  have hPi0 := fun l ↦ posSemidef_localPi (μ := μ) hH_hat hSigma hP l
  have hPi1 := fun l ↦ posDef_one_sub_localPi (μ := μ) hH_hat hSigma hP l
  have hC_uniq := localCoeffBlock_existsUnique hPi0 hPi1
  have hC_eq := fun l ↦ localCoeffBlockSol_eq (localPi μ H_hat Sigma P) hPi0 hPi1 l
  have hmarkov := hasMarkovCSITSharing_of_measurable_Hhat hest hH_hat (fun _ ↦ le_rfl)
    (fun l ↦ (measurable_of_infoSubfield (H_hat l)).mono
      (le_iSup (fun j ↦ infoSubfield (H_hat j)) l) le_rfl)
  have hbd : ∀ l, ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖t_star l ω‖ ≤ B := fun l ↦
    ⟨(Real.sqrt P / 2) * ‖matVec (localCoeffMatrix μ H_hat Sigma P l) (stdBasisVec K k)‖,
      Eventually.of_forall fun ω ↦ by
        simpa only [t_star, localTMMSEPrecoder_def, matVec_mul] using
          norm_matVec_localMMSEStage_le H_hat hSigma hP l ω _⟩
  have htp : IsTeamPrecoder μ H_hat t_star := by
    rw [isTeamPrecoder_iff]; intro l; rw [isLocalPrecoder_iff]
    have hsm : StronglyMeasurable[infoSubfield (H_hat l)] (t_star l) :=
      stronglyMeasurable_matVec (measurable_matrix_mul
        (measurable_localMMSEStage_comap H_hat Sigma P l) measurable_const) stronglyMeasurable_const
    obtain ⟨B, hBl⟩ := hbd l
    exact ⟨hsm, MemLp.of_bound (hsm.mono (infoSubfield_le (hH_hat l))).aestronglyMeasurable B hBl⟩
  have hL2 := hasBlockGramL2_of_uniform_bound hH_hat hQ htp hbd
  have hfin := hasFiniteMSE_of_hasBlockGramL2 hH_hat hH hP k htp hL2
  have hstat : IsStationaryLinear μ H_hat H P k t_star := by
    rw [stationarity_imperfect_iff hest hH_hat hmarkov hQ hP k htp hfin]; intro l
    have hj_ce : ∀ j ∈ Finset.univ.erase l,
        μ[fun ω' ↦ matVec (H_hat j ω') (t_star j ω') | infoSubfield (H_hat l)] =ᵐ[μ]
          fun _ ↦ matVec (localPi μ H_hat Sigma P j * localCoeffMatrix μ H_hat Sigma P j)
            (stdBasisVec K k) := fun j hj ↦ by
      have hind_jl : Indep (infoSubfield (H_hat j)) (infoSubfield (H_hat l)) μ := by
        rw [infoSubfield_def, infoSubfield_def]
        exact ((hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.2.2.2.indepFun
          (Finset.ne_of_mem_erase hj)).comp measurable_fst measurable_fst
      have hrew : (fun ω' ↦ matVec (H_hat j ω') (t_star j ω')) =
          fun ω' ↦ matVec (localMMSEProj H_hat Sigma P j ω' *
            localCoeffMatrix μ H_hat Sigma P j) (stdBasisVec K k) := by
        ext ω' r; simp [t_star, localTMMSEPrecoder_def, localMMSEProj_def, matVec_mul,
          Matrix.mul_assoc]
      rw [hrew]
      have hsm_j : StronglyMeasurable[infoSubfield (H_hat j)]
          (fun ω' ↦ matVec (localMMSEProj H_hat Sigma P j ω' *
            localCoeffMatrix μ H_hat Sigma P j) (stdBasisVec K k)) :=
        stronglyMeasurable_matVec (measurable_matrix_mul
          (measurable_localMMSEProj_comap H_hat Sigma P j) measurable_const)
          stronglyMeasurable_const
      have hci := condExp_indep_eq (infoSubfield_le (hH_hat j)) (infoSubfield_le (hH_hat l))
        hsm_j hind_jl
      have hint_v : Integrable (fun ω' ↦ matVec (localMMSEProj H_hat Sigma P j ω' *
          localCoeffMatrix μ H_hat Sigma P j) (stdBasisVec K k)) μ := by
        let u := matVec (localCoeffMatrix μ H_hat Sigma P j) (stdBasisVec K k)
        refine (integrable_const ((K : ℝ) * ‖u‖)).mono'
          (hsm_j.mono (infoSubfield_le (hH_hat j))).aestronglyMeasurable
          (Eventually.of_forall fun ω' ↦ ?_)
        have hfrob : frobeniusNormSq (localMMSEProj H_hat Sigma P j ω') ≤ (K : ℝ) ^ 2 := by
          rw [frobeniusNormSq_def]
          calc ∑ r : Fin K, ∑ c : Fin K, ‖localMMSEProj H_hat Sigma P j ω' r c‖ ^ 2
              ≤ ∑ _r : Fin K, ∑ _c : Fin K, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun r _ ↦
                Finset.sum_le_sum fun c _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                  (norm_localMMSEProj_apply_le_one H_hat hSigma hP j ω' r c) 2
            _ = (K : ℝ) ^ 2 := by simp [sq]
        have hsq : ‖matVec (localMMSEProj H_hat Sigma P j ω') u‖ ^ 2 ≤ ((K : ℝ) * ‖u‖) ^ 2 :=
          (norm_sq_matVec_le_frobenius _ _).trans
            ((mul_le_mul_of_nonneg_right hfrob (sq_nonneg _)).trans_eq (by ring))
        simpa only [matVec_mul, u] using
          le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      have heval : (∫ ω', matVec (localMMSEProj H_hat Sigma P j ω' *
          localCoeffMatrix μ H_hat Sigma P j) (stdBasisVec K k) ∂μ) =
          matVec (localPi μ H_hat Sigma P j * localCoeffMatrix μ H_hat Sigma P j)
            (stdBasisVec K k) := by
        ext r
        have hpr := ((EuclideanSpace.proj r).integral_comp_comm hint_v).symm
        change (EuclideanSpace.proj r) (∫ ω', matVec (localMMSEProj H_hat Sigma P j ω' *
          localCoeffMatrix μ H_hat Sigma P j) (stdBasisVec K k) ∂μ) = _
        rw [hpr]; simp only [PiLp.proj_apply, matVec_apply, Matrix.mul_apply, localPi_def,
          matrixExpectation_apply, Finset.sum_mul]
        rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun m _ ↦
          ((integrable_localMMSEProj_entry hH_hat hSigma hP j r m).mul_const _).mul_const _]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_finsetSum _ fun m _ ↦
          ((integrable_localMMSEProj_entry hH_hat hSigma hP j r m).mul_const _).mul_const _]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_mul_const, integral_mul_const]
      filter_upwards [hci] with ω hω; rw [hω, heval]
    have hj_all : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.univ.erase l,
        μ[fun ω' ↦ matVec (H_hat j ω') (t_star j ω') | infoSubfield (H_hat l)] ω =
          matVec (localPi μ H_hat Sigma P j * localCoeffMatrix μ H_hat Sigma P j)
            (stdBasisVec K k) :=
      ae_all_iff.mpr fun j ↦ by
        by_cases hj : j ∈ Finset.univ.erase l
        · exact (hj_ce j hj).mono fun ω hω _ ↦ hω
        · exact Eventually.of_forall fun _ h ↦ (hj h).elim
    filter_upwards [hj_all] with ω hω
    rw [Finset.sum_congr rfl hω, ← matVec_sum_left,
      show stdBasisVec K k - matVec (∑ j ∈ Finset.univ.erase l,
            localPi μ H_hat Sigma P j * localCoeffMatrix μ H_hat Sigma P j) (stdBasisVec K k) =
          matVec (localCoeffMatrix μ H_hat Sigma P l) (stdBasisVec K k) from by
        conv_lhs => arg 1; rw [← matVec_one (stdBasisVec K k)]
        simp only [localCoeffMatrix_def]; rw [← matVec_sub_left, eq_sub_of_add_eq (hC_eq l)]]
    exact matVec_mul _ _ _
  have hopt := isTeamOptimal_of_isStationaryLinear hH_hat hQ hP hstat hL2
  exact ⟨htp, hL2, hstat, hopt,
    fun t ht l ↦ ae_eq_of_isTeamOptimal hH_hat hH hP ht hopt l, hC_uniq⟩

/-- Diagonal sign-flip matrix negating coordinate `r` and fixing all other coordinates. -/
def signFlipMatrix (K : ℕ) (r : Fin K) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun i ↦ if i = r then (-1 : ℂ) else 1

theorem signFlipMatrix_def (K : ℕ) (r : Fin K) :
    signFlipMatrix K r = Matrix.diagonal fun i ↦ if i = r then (-1 : ℂ) else 1 := by rfl

/-- NLoS symmetry: row sign-flip invariance of `Ĥ_l` forces `Π_l = 𝔼[Ĥ_l F_l]` to be diagonal. -/
theorem isDiag_localPi_of_row_sign_invariance {μ : Measure Ω}
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (_hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (_hP : 0 < P) (l : Fin L)
    (hinv : ∀ r : Fin K, μ.map (fun ω ↦ signFlipMatrix K r * H_hat l ω) = μ.map (H_hat l)) :
    localPi μ H_hat Sigma P l = Matrix.diagonal (fun k ↦ localPi μ H_hat Sigma P l k k) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    let D := signFlipMatrix K i
    have hD_herm : Dᴴ = D := by
      ext a b; by_cases h : a = b
      · subst h; simp only [D, signFlipMatrix_def, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [D, signFlipMatrix_def, h, Ne.symm h]
    have hD_sq : D * D = 1 := by
      rw [show D * D = Matrix.diagonal (fun a ↦ (if a = i then (-1 : ℂ) else 1) *
          (if a = i then (-1 : ℂ) else 1)) from by
        simp [D, signFlipMatrix_def, Matrix.diagonal_mul_diagonal]]
      ext a b; by_cases h : a = b
      · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
      · simp [h]
    let Φ : Matrix (Fin K) (Fin N) ℂ → ℂ := fun A ↦
      (A * (Aᴴ * A + Sigma l + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * Aᴴ) i j
    have hΦ_meas : Measurable Φ := measurable_matrix_entry (measurable_matrix_mul
      (measurable_matrix_mul measurable_id (measurable_matrix_inv.comp (measurable_matrix_add
        (measurable_matrix_add (measurable_matrix_mul
          (measurable_matrix_conjTranspose measurable_id) measurable_id) measurable_const)
        measurable_const)))
      (measurable_matrix_conjTranspose measurable_id)) i j
    have hΦ_neg : ∀ A, Φ (D * A) = -Φ A := fun A ↦ by
      have hgram : (D * A)ᴴ * (D * A) = Aᴴ * A := by
        rw [Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc, ← Matrix.mul_assoc D D A,
          hD_sq, Matrix.one_mul]
      dsimp only [Φ]; rw [hgram, Matrix.conjTranspose_mul, hD_herm,
        show (D * A) * (Aᴴ * A + Sigma l +
            ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * (Aᴴ * D) =
          D * (A * (Aᴴ * A + Sigma l +
            ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * Aᴴ) * D from by
          simp only [Matrix.mul_assoc], Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [D, signFlipMatrix_def, Ne.symm hij]
        · intro k _ hki; simp [D, signFlipMatrix_def, Ne.symm hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro k _ hkj; simp [D, signFlipMatrix_def, hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have heq_int : ∫ ω, Φ (H_hat l ω) ∂μ = -∫ ω, Φ (H_hat l ω) ∂μ := by
      calc ∫ ω, Φ (H_hat l ω) ∂μ
          = ∫ A, Φ A ∂(μ.map (H_hat l)) :=
            (integral_map (hH_hat l).aemeasurable hΦ_meas.aestronglyMeasurable).symm
        _ = ∫ A, Φ A ∂(μ.map (fun ω ↦ D * H_hat l ω)) := by rw [hinv i]
        _ = ∫ ω, Φ (D * H_hat l ω) ∂μ :=
            integral_map (measurable_matrix_mul measurable_const (hH_hat l)).aemeasurable
              hΦ_meas.aestronglyMeasurable
        _ = ∫ ω, -Φ (H_hat l ω) ∂μ := integral_congr_ae (Eventually.of_forall fun ω ↦ hΦ_neg _)
        _ = -∫ ω, Φ (H_hat l ω) ∂μ := integral_neg _
    rw [show localPi μ H_hat Sigma P l i j = ∫ ω, Φ (H_hat l ω) ∂μ from by
      simp only [localPi_def, matrixExpectation_apply, localMMSEProj_def, localMMSEStage_def,
        Φ, Matrix.mul_assoc]]
    exact (mul_eq_zero.mp (show (2 : ℂ) * ∫ ω, Φ (H_hat l ω) ∂μ = 0 by
      linear_combination heq_int)).resolve_left two_ne_zero

/-- Independent centered proper complex Gaussian rows satisfy row sign-flip invariance. -/
theorem row_sign_invariance_of_independent_properComplexGaussian_rows
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    (l : Fin L) (K_cov : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (hind : iIndepFun (fun k : Fin K ↦ fun ω (n : Fin N) ↦ H_hat l ω k n) μ)
    (hlaw : ∀ k : Fin K, μ.map (fun ω (n : Fin N) ↦ H_hat l ω k n) =
      properComplexGaussianMeasure 0 (K_cov k)) :
    ∀ r : Fin K, μ.map (fun ω ↦ signFlipMatrix K r * H_hat l ω) = μ.map (H_hat l) := by
  intro r
  have hrow_meas : ∀ k : Fin K, Measurable (fun ω (n : Fin N) ↦ H_hat l ω k n) := fun k ↦
    Measurable.of_eval fun n ↦ measurable_matrix_entry (hH_hat l) k n
  let toRows : Matrix (Fin K) (Fin N) ℂ ≃ᵐ (Fin K → Fin N → ℂ) :=
    { toFun := fun A k n ↦ A k n, invFun := fun f ↦ Matrix.of f
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun k ↦ Measurable.of_eval fun n ↦
        measurable_matrix_entry measurable_id k n
      measurable_invFun := Matrix.measurable_iff.mpr fun k n ↦
        (measurable_pi_apply n).comp (measurable_pi_apply k) }
  have hjoint_rows : μ.map (toRows ∘ H_hat l) =
      Measure.pi (fun k : Fin K ↦ properComplexGaussianMeasure 0 (K_cov k)) := by
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hrow_meas k).aemeasurable)).mp hind
    simp_rw [hlaw] at hpi; exact hpi
  let flipRow : ∀ k : Fin K, (Fin N → ℂ) → (Fin N → ℂ) :=
    fun k v ↦ (if k = r then (-1 : ℂ) else 1) • v
  have hflip_rows_meas : Measurable (fun f : Fin K → Fin N → ℂ ↦ fun k ↦ flipRow k (f k)) :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun n ↦
      measurable_const.mul ((measurable_pi_apply n).comp (measurable_pi_apply k))
  have hflip_eq : (fun ω ↦ signFlipMatrix K r * H_hat l ω) =
      (toRows.symm ∘ (fun f k ↦ flipRow k (f k))) ∘ (toRows ∘ H_hat l) := by
    ext ω k n; simp only [Function.comp_apply, signFlipMatrix_def, Matrix.diagonal_mul, flipRow]
    change (if k = r then (-1 : ℂ) else 1) * H_hat l ω k n =
      ((if k = r then (-1 : ℂ) else 1) • fun n' ↦ H_hat l ω k n') n
    simp
  have hpi_map : (Measure.pi fun k : Fin K ↦ properComplexGaussianMeasure 0 (K_cov k)).map
      (fun f k ↦ flipRow k (f k)) =
      Measure.pi fun k : Fin K ↦ (properComplexGaussianMeasure 0 (K_cov k)).map (flipRow k) :=
    Measure.pi_map_pi (μ := fun k : Fin K ↦ properComplexGaussianMeasure 0 (K_cov k))
      (f := flipRow) (fun k ↦ (Measurable.of_eval fun n ↦
        measurable_const.mul (measurable_pi_apply n)).aemeasurable)
  have hpi_eq : (Measure.pi fun k : Fin K ↦
      (properComplexGaussianMeasure 0 (K_cov k)).map (flipRow k)) =
      Measure.pi fun k : Fin K ↦ properComplexGaussianMeasure 0 (K_cov k) := by
    congr 1; ext k : 1; by_cases hkr : k = r
    · subst hkr
      simpa [flipRow] using properComplexGaussianMeasure_centered_rotation (K_cov k)
        (u := (-1 : ℂ)) (by simp)
    · simp [flipRow, hkr]
  rw [hflip_eq, ← Measure.map_map (toRows.symm.measurable.comp hflip_rows_meas)
      (toRows.measurable.comp (hH_hat l)), hjoint_rows,
    ← Measure.map_map toRows.symm.measurable hflip_rows_meas, hpi_map, hpi_eq,
    ← hjoint_rows, Measure.map_map toRows.symm.measurable (toRows.measurable.comp (hH_hat l))]
  congr 1

/-- NLoS specialization (`ms.tex:275-277`, Eq. (19)): when every `Π_l` is
diagonal, `t^\star_{l, k}(Ĥ_l) = c_{l, k} F_l e_k`. -/
theorem localTMMSE_eq_localMMSE_of_isDiag {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P)
    (hdiag : ∀ l, ∃ d : Fin K → ℂ, localPi μ H_hat Sigma P l = Matrix.diagonal d) :
    ∃ c : Fin L → Fin K → ℂ, ∀ k l ω,
      localTMMSEPrecoder μ H_hat Sigma P k l ω =
        c l k • matVec (localMMSEStage H_hat Sigma P l ω) (stdBasisVec K k) := by
  have hPi0 := fun l ↦ posSemidef_localPi (μ := μ) hH_hat hSigma hP l
  have hPi1 := fun l ↦ posDef_one_sub_localPi (μ := μ) hH_hat hSigma hP l
  obtain ⟨c, hc⟩ := localCoeffBlock_diagonal_of_diagonal hPi0 hPi1 hdiag
    (fun l ↦ localCoeffBlockSol_eq (localPi μ H_hat Sigma P) hPi0 hPi1 l)
  refine ⟨c, fun k l ω ↦ ?_⟩
  rw [localTMMSEPrecoder_def, localCoeffMatrix_def, hc l, matVec_mul,
    show matVec (Matrix.diagonal (c l)) (stdBasisVec K k) = c l k • stdBasisVec K k from by
      ext i; simp only [matVec_apply, Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul,
        stdBasisVec_apply]; by_cases hik : i = k <;> simp [hik], matVec_smul]

end LocalCSITTheorem4

/-! ### 4. Joint Non-Vacuity on a Genuine Complex Gaussian Channel -/

section NonVacuity

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  have hsm : AEStronglyMeasurable (fun ω ↦ f ω * g ω) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hsm]
  have hsq : ∀ {h : Ω → ℂ}, MemLp h 4 μ → MemLp (fun ω ↦ ‖h ω‖ ^ 2) 2 μ := fun {h} hh ↦ by
    have hsm2 : AEStronglyMeasurable (fun ω ↦ ‖h ω‖ ^ 2) μ := hh.aestronglyMeasurable.norm.pow 2
    rw [memLp_two_iff_integrable_sq_norm hsm2]
    simpa [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul] using
      hh.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  exact ((hsq hf).integrable_mul (hsq hg)).congr (Eventually.of_forall fun ω ↦ by simp [mul_pow])

/-- Joint non-vacuity of Assumptions 1 & 2, `HasFiniteGramSecondMoment`, and Theorem 4 on a
genuine `L = 2, K = 2, N = 1` proper complex Gaussian fading channel with independent non-zero
estimation error. -/
theorem cellFree_local_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (H H_hat : Fin 2 → Ω → Matrix (Fin 2) (Fin 1) ℂ)
      (hH_hat : ∀ l, Measurable (H_hat l))
      (Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (P : ℝ),
      0 < P ∧ HasLocalEstimationError μ H H_hat Sigma ∧
        HasMarkovCSITSharing μ H H_hat H_hat hH_hat hH_hat ∧
        HasFiniteGramSecondMoment μ H P ∧
        ∀ k, IsTeamOptimal μ H_hat (unitWeights 2) H P k
          (localTMMSEPrecoder μ H_hat Sigma P k) := by
  let ν : Measure (Fin 2 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let μ : Measure (Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)) := Measure.pi fun _ : Fin 2 ↦ ν.prod ν
  let H_hat : Fin 2 → (Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)) → Matrix (Fin 2) (Fin 1) ℂ :=
    fun l ω k _ ↦ (ω l).1 k
  let E : Fin 2 → (Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)) → Matrix (Fin 2) (Fin 1) ℂ :=
    fun l ω k _ ↦ (ω l).2 k
  let H : Fin 2 → (Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)) → Matrix (Fin 2) (Fin 1) ℂ :=
    fun l ω ↦ H_hat l ω + E l ω
  let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun l ↦ matrixExpectation μ (fun ω ↦ (E l ω)ᴴ * E l ω)
  have hE_eq : ∀ l, localEstError H H_hat l = E l := fun l ↦ by
    ext ω k n; simp [localEstError_apply, H]
  have hH_hat_meas : ∀ l, Measurable (H_hat l) := fun l ↦ Matrix.measurable_iff.mpr fun k _ ↦
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply l))
  have hE_meas : ∀ l, Measurable (E l) := fun l ↦ Matrix.measurable_iff.mpr fun k _ ↦
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply l))
  have hH_meas : ∀ l, Measurable (H l) := fun l ↦ measurable_matrix_add (hH_hat_meas l) (hE_meas l)
  have hmp_fst : ∀ l, MeasurePreserving (fun ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ (ω l).1) μ ν :=
    fun l ↦ measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin 2 ↦ ν.prod ν) l)
  have hmp_snd : ∀ l, MeasurePreserving (fun ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ (ω l).2) μ ν :=
    fun l ↦ measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin 2 ↦ ν.prod ν) l)
  have hest : HasLocalEstimationError μ H H_hat Sigma := by
    rw [hasLocalEstimationError_def]
    refine ⟨hH_hat_meas, hH_meas, fun l ↦ ?_, fun l ↦ ?_, fun l k _ ↦ ?_, fun l ↦ ?_, ?_⟩
    · rw [hE_eq l]
      have hind_p : IndepFun (fun ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ (ω l).1)
          (fun ω ↦ (ω l).2) μ := by
        change IndepFun (Prod.fst ∘ fun ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ω l)
          (Prod.snd ∘ fun ω ↦ ω l) μ
        rw [indepFun_iff_map_prod_eq_prod_map_map
          (measurable_fst.comp (measurable_pi_apply l)).aemeasurable
          (measurable_snd.comp (measurable_pi_apply l)).aemeasurable]
        rw [show (Prod.fst ∘ fun ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ω l) =
            fun ω ↦ (ω l).1 from rfl,
          show (Prod.snd ∘ fun ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ω l) =
            fun ω ↦ (ω l).2 from rfl]
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ ν.prod ν) l).map_eq.trans
          (by rw [(hmp_fst l).map_eq, (hmp_snd l).map_eq])
      exact hind_p.comp (Matrix.measurable_iff.mpr fun k _ ↦ measurable_pi_apply k)
        (Matrix.measurable_iff.mpr fun k _ ↦ measurable_pi_apply k)
    · rw [hE_eq l]; ext k _; rw [matrixExpectation_apply]; simp only [Matrix.zero_apply, E]
      have hm2 : Measurable (fun ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ (ω l).2) :=
        measurable_snd.comp (measurable_pi_apply l)
      have hev : ∫ ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ), (ω l).2 k ∂μ =
          ∫ z : Fin 2 → ℂ, z k ∂ν := by
        rw [← (hmp_snd l).map_eq, integral_map hm2.aemeasurable
          (measurable_pi_apply k).aestronglyMeasurable]
      have hint_id : ∀ i, Integrable (fun z : Fin 2 → ℂ ↦ z i) ν := fun i ↦
        (memLp_apply_properComplexGaussianMeasure 0 1 i 1 (by simp)).integrable le_rfl
      rw [hev, ← eval_integral hint_id k]
      exact congrFun (integral_id_properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) k
    · rw [hE_eq l]
      exact (memLp_apply_properComplexGaussianMeasure 0 1 k 2 (by simp)).comp_measurePreserving
        (hmp_snd l)
    · simp only [hE_eq l, Sigma]
    · have hpi : iIndepFun (fun l (ω : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)) ↦ ω l) μ :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      rw [show (fun l ω ↦ (H_hat l ω, localEstError H H_hat l ω)) =
          fun l ω ↦ (Matrix.of (fun k (_ : Fin 1) ↦ (ω l).1 k),
            Matrix.of (fun k (_ : Fin 1) ↦ (ω l).2 k)) from by ext l ω : 2; rw [hE_eq l]; rfl]
      exact hpi.comp _ fun _ ↦ (Matrix.measurable_iff.mpr fun k _ ↦
        (measurable_pi_apply k).comp measurable_fst).prodMk
        (Matrix.measurable_iff.mpr fun k _ ↦ (measurable_pi_apply k).comp measurable_snd)
  have hQ : HasFiniteGramSecondMoment μ H 1 := by
    rw [hasFiniteGramSecondMoment_def]; refine ⟨hH_meas, ?_⟩
    have hH_l4 : ∀ l k n, MemLp (fun ω ↦ H l ω k n) 4 μ := fun l k _ ↦
      ((memLp_apply_properComplexGaussianMeasure 0 1 k 4 (by simp)).comp_measurePreserving
        (hmp_fst l)).add
        ((memLp_apply_properComplexGaussianMeasure 0 1 k 4 (by simp)).comp_measurePreserving
          (hmp_snd l))
    have hM_meas := measurable_fullGramMatrix H hH_meas 1
    have hfrob_sm : AEStronglyMeasurable (fun ω ↦ frobeniusNormSq (fullGramMatrix H 1 ω)) μ := by
      simp only [frobeniusNormSq_def]
      exact (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
        (hM_meas.eval_matrix.norm).pow_const 2).aestronglyMeasurable
    rw [lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable hfrob_sm
      (Eventually.of_forall fun ω ↦ frobeniusNormSq_nonneg _)]
    simp only [frobeniusNormSq_def]
    refine integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_
    have hmem_pq : MemLp (fun ω ↦ fullGramMatrix H 1 ω p q) 2 μ := by
      have hprod : MemLp (fun ω ↦ ((H p.1 ω)ᴴ * H q.1 ω) p.2 q.2) 2 μ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact memLp_finsetSum _ fun k _ ↦
          memLp_two_mul_of_memLp_four (hH_l4 p.1 k p.2).star (hH_l4 q.1 k q.2)
      by_cases hpq : p.1 = q.1
      · rw [show (fun ω ↦ fullGramMatrix H 1 ω p q) = fun ω ↦ ((H p.1 ω)ᴴ * H q.1 ω) p.2 q.2 +
            (((1⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) p.2 q.2 from by
          ext ω; rw [fullGramMatrix_apply, hpq, gramBlock_diag]; simp]
        exact hprod.add (memLp_const _)
      · rw [show (fun ω ↦ fullGramMatrix H 1 ω p q) = fun ω ↦ ((H p.1 ω)ᴴ * H q.1 ω) p.2 q.2
          from by ext ω; rw [fullGramMatrix_apply, gramBlock_offDiag _ _ hpq]]
        exact hprod
    exact hmem_pq.norm.integrable_sq
  have : StandardBorelSpace (Fin 2 → ℂ) := inferInstance
  have : StandardBorelSpace ((Fin 2 → ℂ) × (Fin 2 → ℂ)) := StandardBorelSpace.prod
  have : StandardBorelSpace (Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
    StandardBorelSpace.pi_countable
  have hmarkov := hasMarkovCSITSharing_of_measurable_Hhat hest hH_hat_meas (fun _ ↦ le_rfl)
    (fun l ↦ (measurable_of_infoSubfield (H_hat l)).mono
      (le_iSup (fun j ↦ infoSubfield (H_hat j)) l) le_rfl)
  exact ⟨Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ), inferInstance, inferInstance, μ, inferInstance,
    H, H_hat, hH_hat_meas, Sigma, 1, zero_lt_one, hest, hmarkov, hQ,
    fun k ↦ (teamMMSE_local_isTeamOptimal hest hQ zero_lt_one k).2.2.2.1⟩

end NonVacuity

end Papers.arxiv_2104_15027
