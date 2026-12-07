module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaolin Ji, Shige Peng, Ying Peng, Xichuan
   Zhang, "A Novel Control Method for Solving High-Dimensional Hamiltonian Systems Through Deep
   Neural Networks", arXiv:2111.02636, https://arxiv.org/abs/2111.02636, DOI:
   https://doi.org/10.1137/24m1647084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02636.Examples
public import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
public import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 1: Global Well-Posedness, Sharpness, and Spectral Riccati Solution

Formalizes Section 4.1 (`\label{Ex2H}`, lines 824–958)
of `arXiv:2111.02636v2` under standard Lean axioms: global uniqueness for any symmetric PSD `Q`
(`isHamiltonianSolution_ex1_indist`), monotonicity-assumption sharpness, and the closed-form
spectral Riccati solution for `ex1BenchmarkMatrix n lam` ($n \ge 1$, $0 \le \lambda \le 1$).

## Source correspondence
* `2021-1120-Hsys.tex`: `\label{Ex2H}` (L828), `\label{Ex2Hsys}` (L833), `\label{Ex2Riccati}`
  (L852), and `\label{tab-ex1}` (L887–948).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2111_02636

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 0. Private Helpers -/
section Helpers

private lemma fst_le_ae_timeMeasure_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).tendsto_ae.eventually <| by
    rw [timeMeasure_def]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with _ h; exact h.2

private lemma inner_toLp_mulVec_nonneg_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : State n) : 0 ≤ ⟪x, WithLp.toLp 2 (Q *ᵥ x.ofLp)⟫_ℝ := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, dotProduct,
    star_trivial, mul_comm] using hQ.dotProduct_mulVec_nonneg x.ofLp

private lemma isLinearItoSDESolution_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (A : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) :
    IsLinearItoSDESolution ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      A 0 0 0 0 0 := fun i ↦ by
  rw [isMultiItoProcess_iff]
  have hbi0 (f : ℝ≥0 → Ω → ℝ) (hf : ∀ s ω, f s ω = 0) : BrownianIntegrable ℱ P f := by
    rw [show f = 0 from funext fun s ↦ funext (hf s)]
    exact (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  refine ⟨stronglyMeasurable_zero, MemLp.zero, stronglyMeasurable_zero,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ MemLp.zero, hbi0 _ (fun _ _ ↦ by simp),
    fun _ ↦ hbi0 _ (fun _ _ ↦ by simp), fun t ↦ ?_⟩
  filter_upwards [((hB.coord_isFilteredPreBrownianReal 0).itoIntegral_zero_indist
    (hc 0)).ae_eq_eval t] with ω h0
  simp only [Pi.zero_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero, integral_zero,
    Fin.sum_univ_one]
  rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 from rfl, h0]; simp

private lemma brownianIntegrable_det_ite {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℝ≥0) {f : ℝ≥0 → ℝ} (hf_meas : Measurable f)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ≥0) T)) :
    BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ if t ≤ T then f t else 0) := by
  have hpred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ if t ≤ T then f t else 0) :=
    ((Measurable.ite measurableSet_Iic hf_meas measurable_const).comp
      ℱ.measurable_fst_predictable).stronglyMeasurable
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨r₀, _, hr₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le) hf_cont.abs
  refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable |f r₀|
    (.of_forall fun ⟨t, _⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair]; split_ifs with ht
      exacts [hr₀ ⟨zero_le, ht⟩, by simpa only [norm_zero] using abs_nonneg (f r₀)])

private lemma setIntegral_Ioc_nnreal_eq_interval {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    show ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) by
      rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr fun _ (hr : _ ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le],
    NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map,
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t from by ext s; simp]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [Real.toNNReal_coe]

private lemma ex1H_sharpness_core {n : ℕ} (hn : 1 ≤ n) :
    ⟪hamOpA ex1H 0 (mkPhase (ex2OneVec n) 0 (0 : MatrixSpace n 1)) -
        hamOpA ex1H 0 (0 : PhaseSpace n 1),
      mkPhase (ex2OneVec n) 0 (0 : MatrixSpace n 1) - (0 : PhaseSpace n 1)⟫_ℝ = 0 ∧
    0 < ‖mkPhase (ex2OneVec n) 0 (0 : MatrixSpace n 1) - (0 : PhaseSpace n 1)‖ ^ 2 := by
  rw [← mkPhase_zero, hamOpA_ex1H, hamOpA_ex1H, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase,
    phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, ← mkPhase_sub, ← mkPhase_sub]
  simp only [neg_zero, sub_self, smul_zero, add_zero, sub_zero, norm_sq_mkPhase, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inner_mkPhase, inner_zero_left,
    inner_zero_right, true_and, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩

end Helpers

/-! ### 1. Global Uniqueness and Sharpness for Example 1 -/
section Example1Uniqueness

/-- Direct global uniqueness for Example 1: for any symmetric positive
semidefinite terminal matrix `Q`, any two solutions `(X₁, Y₁, Z₁)` and `(X₂, Y₂, Z₂)` coincide
(`X₁ ≡ᵐ[P] X₂`, `Y₁ ≡ᵐ[P] Y₂`, and `Z₁ = Z₂` a.e. on `(timeMeasure T).prod P`). -/
theorem isHamiltonianSolution_ex1_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Q.IsSymm) (hQ_psd : Q.PosSemidef)
    {X₁ X₂ Y₁ Y₂ : ℝ≥0 → Ω → State n} {Z₁ Z₂ : ℝ≥0 → Ω → MatrixSpace n 1}
    (h₁ : IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X₁ Y₁ Z₁)
    (h₂ : IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X₂ Y₂ Z₂) :
    X₁ ≡ᵐ[P] X₂ ∧ Y₁ ≡ᵐ[P] Y₂ ∧
      Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have := hB.isProbabilityMeasure
  let ΔX := X₁ - X₂; let ΔY := Y₁ - Y₂; let ΔZ := Z₁ - Z₂
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hT_ae := fst_le_ae_timeMeasure_prod (P := P) T
  have hDX := h₁.itoX.sub hc h₂.itoX; have hDY := h₁.itoY.sub hc h₂.itoY
  have hΔYT_eq : ΔY T =ᵐ[P] fun ω ↦ -WithLp.toLp 2 (Q *ᵥ (ΔX T ω).ofLp) := by
    filter_upwards [h₁.terminal_ae, h₂.terminal_ae] with ω hT₁ hT₂
    change Y₁ T ω - Y₂ T ω = -WithLp.toLp 2 (Q *ᵥ (X₁ T ω - X₂ T ω).ofLp)
    rw [hT₁, hT₂, phiGrad_ex1Phi_of_isSymm hQ_symm, phiGrad_ex1Phi_of_isSymm hQ_symm]
    ext i; simp [Matrix.mulVec_sub]; ring
  have hLHS_le : ∫ ω, ⟪ΔX T ω, ΔY T ω⟫_ℝ ∂P ≤ 0 := by
    have hneg : (fun ω ↦ ⟪ΔX T ω, ΔY T ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ -⟪ΔX T ω, WithLp.toLp 2 (Q *ᵥ (ΔX T ω).ofLp)⟫_ℝ :=
      hΔYT_eq.mono fun ω hω ↦ by dsimp only; rw [hω, inner_neg_right]
    rw [integral_congr_ae hneg, integral_neg]
    exact neg_nonpos.mpr (integral_nonneg fun ω ↦
      inner_toLp_mulVec_nonneg_of_posSemidef hQ_psd (ΔX T ω))
  have hibp := hDX.integral_inner_sub_eq hc (isCrossOrthogonalBrownian_of_indep hB hc) hDY T
  simp only [sub_self, Pi.zero_apply, inner_zero_left, integral_zero, sub_zero] at hibp
  have hibp' : ∫ ω, ⟪ΔX T ω, ΔY T ω⟫_ℝ ∂P =
      ∫ p, ((1 / 2 : ℝ) * ‖ΔY p.1 p.2‖ ^ 2 + 2 * ‖ΔZ p.1 p.2‖ ^ 2) ∂μ := by
    rw [hibp]; refine integral_congr_ae <| hT_ae.mono fun p hp ↦ ?_
    simp only [Pi.sub_apply, ite_eq_left hp, hamGradX_ex1H, hamGradY_ex1H, hamGradZ_ex1H]
    rw [show -Y₁ p.1 p.2 - -Y₂ p.1 p.2 = -ΔY p.1 p.2 from by simp only [ΔY, Pi.sub_apply]; abel,
      show (X₁ p.1 p.2 + (1 / 2 : ℝ) • Y₁ p.1 p.2) - (X₂ p.1 p.2 + (1 / 2 : ℝ) • Y₂ p.1 p.2) =
        ΔX p.1 p.2 + (1 / 2 : ℝ) • ΔY p.1 p.2 from by
          simp only [ΔX, ΔY, Pi.sub_apply, smul_sub]; abel]
    simp_rw [show ∀ j, matrixCol ((2 : ℝ) • Z₁ p.1 p.2) j -
        matrixCol ((2 : ℝ) • Z₂ p.1 p.2) j = (2 : ℝ) • matrixCol (ΔZ p.1 p.2) j from fun _ ↦ by
        simp only [ΔZ, Pi.sub_apply, matrixCol_smul, matrixCol_sub, smul_sub],
      show ∀ j, matrixCol (Z₁ p.1 p.2) j - matrixCol (Z₂ p.1 p.2) j = matrixCol (ΔZ p.1 p.2) j
        from fun _ ↦ by simp only [ΔZ, Pi.sub_apply, matrixCol_sub],
      inner_neg_right, inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, ← Finset.mul_sum, sum_norm_sq_matrixCol]
    rw [show X₁ p.1 p.2 - X₂ p.1 p.2 = ΔX p.1 p.2 from rfl,
      show Y₁ p.1 p.2 - Y₂ p.1 p.2 = ΔY p.1 p.2 from rfl,
      real_inner_self_eq_norm_sq, real_inner_comm (ΔY p.1 p.2) (ΔX p.1 p.2)]; ring
  have hRHS_int : Integrable (fun p : ℝ≥0 × Ω ↦
      (1 / 2 : ℝ) * ‖ΔY p.1 p.2‖ ^ 2 + 2 * ‖ΔZ p.1 p.2‖ ^ 2) μ := by
    have hY_lp := hDY.memLp_timeMeasure hc T
    have hZ_lp := (forall_brownianIntegrable_ofLp_iff (H := ΔZ).mp fun q : Fin n × Fin 1 ↦ by
      rw [show (fun t ω ↦ (ΔZ t ω).ofLp q) = (fun t ω ↦ (Z₁ t ω).ofLp (q.1, q.2)) -
        fun t ω ↦ (Z₂ t ω).ofLp (q.1, q.2) from by ext; simp [ΔZ]]
      exact (h₁.brownianIntegrable_Z q.1 q.2).sub (h₂.brownianIntegrable_Z q.1 q.2)).2 T
    exact (((memLp_two_iff_integrable_sq_norm hY_lp.aestronglyMeasurable).mp hY_lp).const_mul _).add
      (((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp).const_mul _)
  have hYZ_ae : ∀ᵐ p ∂μ, ΔY p.1 p.2 = 0 ∧ ΔZ p.1 p.2 = 0 := by
    have h0 := le_antisymm (hibp'.symm.trans_le hLHS_le) (integral_nonneg fun _ ↦ by positivity)
    refine ((integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hRHS_int).mp h0).mono
      fun p hp ↦ ?_
    dsimp only [Pi.zero_apply] at hp
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖ΔZ p.1 p.2‖])),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖ΔY p.1 p.2‖]))⟩
  have hΔY_ae : ∀ᵐ p ∂μ, ΔY p.1 p.2 = 0 := hYZ_ae.mono fun _ h ↦ h.1
  have hbi0_ite (i : Fin n) : BrownianIntegrable ℱ P
      (fun t ω ↦ (if t ≤ T then (0 : State n) else 0).ofLp i) := by
    rw [show (fun t ω ↦ (if t ≤ T then (0 : State n) else 0).ofLp i) = 0 from by ext; simp]
    exact (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hDX_lin : IsLinearItoSDESolution ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (fun t ↦ if t ≤ T then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) 0 0 0 0 ΔX := by
    rw [show (fun _ ↦ a) - (fun _ ↦ a) = (0 : Ω → State n) from by ext; simp,
      show (fun t ω ↦ if t ≤ T then hamGradY ex1H t (X₁ t ω) (Y₁ t ω) (Z₁ t ω) else 0) -
        (fun t ω ↦ if t ≤ T then hamGradY ex1H t (X₂ t ω) (Y₂ t ω) (Z₂ t ω) else 0) =
        fun t ω ↦ if t ≤ T then ΔX t ω + (1 / 2 : ℝ) • ΔY t ω else 0 from by
          ext t ω i; by_cases ht : t ≤ T <;> simp [ht, ΔX, ΔY, hamGradY_ex1H]; ring,
      show (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ ex1H t (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) j
          else 0) - (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ ex1H t (X₂ t ω) (Y₂ t ω)
          (Z₂ t ω)) j else 0) = fun j t ω ↦ if t ≤ T then matrixCol ((2 : ℝ) • ΔZ t ω) j
          else 0 from by
          ext j t ω i; by_cases ht : t ≤ T <;> simp [ht, ΔZ, hamGradZ_ex1H]; ring] at hDX
    rw [isLinearItoSDESolution_iff_isVectorMultiItoProcess,
      show (fun s ω ↦ WithLp.toLp 2 ((if s ≤ T then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) *ᵥ
          (ΔX s ω).ofLp) + (0 : ℝ≥0 → Ω → State n) s ω) = fun t ω ↦ if t ≤ T then ΔX t ω else 0
        from by ext t ω i; by_cases ht : t ≤ T <;> simp [ht],
      show (fun k s ω ↦ WithLp.toLp 2 ((0 : Fin 1 → ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) k s *ᵥ
          (ΔX s ω).ofLp) + (0 : Fin 1 → ℝ≥0 → Ω → State n) k s ω) = fun _ t ω ↦ if t ≤ T then
          (0 : State n) else 0 from by ext; simp]
    exact hDX.congr_ite_drift_diff hc (fun i ↦ by
        simpa only [apply_ite (fun v : State n ↦ v.ofLp i), Pi.zero_apply, WithLp.ofLp_zero] using
          (hDX.brownianIntegrable_coord hc i).ite_le_const T) (fun _ i ↦ hbi0_ite i)
      ((hT_ae.and hΔY_ae).mono fun p ⟨hp, h⟩ ↦ by simp [Function.uncurry, hp, h])
      (fun j ↦ (hT_ae.and hYZ_ae).mono fun p ⟨hp, _, hZ0⟩ ↦ by simp [Function.uncurry, hp, hZ0])
  have hΔX_indist : ΔX ≡ᵐ[P] 0 := hDX_lin.indist hc (fun _ i j ↦ ⟨1, fun _ ⟨_, _, hs⟩ ↦ hs ▸ by
      dsimp only; split_ifs <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩)
    (fun _ _ _ _ ↦ ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ by simp⟩)
    EventuallyEq.rfl (isLinearItoSDESolution_zero hB hc _)
  have hDY_zero : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      ΔY (ΔY 0) (fun t ω ↦ if t ≤ T then (0 : State n) else 0)
      (fun _ t ω ↦ if t ≤ T then (0 : State n) else 0) := by
    rw [show (fun t ω ↦ if t ≤ T then -hamGradX ex1H t (X₁ t ω) (Y₁ t ω) (Z₁ t ω) else 0) -
        (fun t ω ↦ if t ≤ T then -hamGradX ex1H t (X₂ t ω) (Y₂ t ω) (Z₂ t ω) else 0) =
        fun t ω ↦ if t ≤ T then -ΔY t ω else 0 from by
          ext t ω i; by_cases ht : t ≤ T <;> simp [ht, ΔY, hamGradX_ex1H]; ring,
      show (fun j t ω ↦ if t ≤ T then matrixCol (Z₁ t ω) j else 0) - (fun j t ω ↦ if t ≤ T then
          matrixCol (Z₂ t ω) j else 0) = fun j t ω ↦ if t ≤ T then matrixCol (ΔZ t ω) j else 0
        from by ext j t ω i; by_cases ht : t ≤ T <;> simp [ht, ΔZ]] at hDY
    exact hDY.congr_ite_drift_diff hc hbi0_ite (fun _ i ↦ hbi0_ite i)
      ((hT_ae.and hΔY_ae).mono fun p ⟨hp, h⟩ ↦ by simp [Function.uncurry, hp, h])
      (fun j ↦ (hT_ae.and hYZ_ae).mono fun p ⟨hp, _, hZ0⟩ ↦ by simp [Function.uncurry, hp, hZ0])
  have hΔY_const (t : ℝ≥0) : ΔY t =ᵐ[P] ΔY 0 := by
    refine (ae_all_iff.mpr fun i ↦ ?_).mono fun _ hω ↦ WithLp.ofLp_injective 2 (funext hω)
    filter_upwards [(hDY_zero i).ae_eq t,
      ((hB.coord_isFilteredPreBrownianReal 0).itoIntegral_zero_indist (hc 0)).ae_eq_eval t]
      with ω hω h0
    simp only [ite_self, WithLp.ofLp_zero, Pi.zero_apply, integral_zero, Fin.sum_univ_one,
      add_zero] at hω
    simpa only [Pi.zero_apply, add_zero] using hω.trans (congrArg ((ΔY 0 ω).ofLp i + ·) h0)
  have hΔYT_zero : ΔY T =ᵐ[P] 0 :=
    (hΔYT_eq.and (hΔX_indist.ae_eq_eval T)).mono fun ω ⟨hT, hXT⟩ ↦ by simp [hT, hXT]
  exact ⟨hΔX_indist.mono fun ω h t ↦ sub_eq_zero.mp (h t),
    (indist_iff_forall_ae_eq h₁.itoY.ae_continuous h₂.itoY.ae_continuous).mpr fun t ↦ by
      filter_upwards [hΔY_const t, hΔY_const T, hΔYT_zero] with ω ht0 hT0 hT
      exact sub_eq_zero.mp (ht0.trans (hT0.symm.trans hT)),
    hYZ_ae.mono fun _ h ↦ sub_eq_zero.mp h.2⟩

/-- Sharpness: `ex1H` violates positive monotonicity (`SatisfiesAssu1PosMonotone`) for $n \ge 1$. -/
theorem not_satisfiesAssu1PosMonotone_ex1H {n : ℕ} (hn : 1 ≤ n) (T : ℝ≥0)
    (Q : Matrix (Fin n) (Fin n) ℝ) (β₂ : ℝ) :
    ¬ SatisfiesAssu1PosMonotone T (ex1H (n := n)) (ex1Phi Q) β₂ := by
  rw [satisfiesAssu1PosMonotone_iff]; rintro ⟨_, hA, -⟩
  have := hA 0 zero_le (mkPhase (ex2OneVec n) 0 0) 0; nlinarith [ex1H_sharpness_core hn]

/-- Sharpness: `ex1H` violates negative monotonicity (`SatisfiesAssu1NegMonotone`) for $n \ge 1$. -/
theorem not_satisfiesAssu1NegMonotone_ex1H {n : ℕ} (hn : 1 ≤ n) (T : ℝ≥0)
    (Q : Matrix (Fin n) (Fin n) ℝ) (β₂ : ℝ) :
    ¬ SatisfiesAssu1NegMonotone T (ex1H (n := n)) (ex1Phi Q) β₂ := by
  rw [satisfiesAssu1NegMonotone_iff]; rintro ⟨_, hA, -⟩
  have := hA 0 zero_le (mkPhase (ex2OneVec n) 0 0) 0; nlinarith [ex1H_sharpness_core hn]

end Example1Uniqueness

/-! ### 2. Closed-Form Scalar Riccati and State Functions -/
section ScalarRiccati

/-- Closed-form scalar Riccati solution $k_\mu(t) = \frac{4\mu}{\mu + (4 - \mu)e^{2(t - T)}}$. -/
def riccatiScalar (T : ℝ≥0) (μ t : ℝ) : ℝ :=
  4 * μ / (μ + (4 - μ) * Real.exp (2 * (t - (T : ℝ))))
/-- Definitional unfolding of `riccatiScalar`. -/
theorem riccatiScalar_def (T : ℝ≥0) (μ : ℝ) :
    riccatiScalar T μ = fun t ↦ 4 * μ / (μ + (4 - μ) * Real.exp (2 * (t - (T : ℝ)))) := by rfl
/-- Positivity of the denominator of `riccatiScalar` for $\mu \ge 0$ and $t \le T$. -/
theorem riccatiScalar_denom_pos {T : ℝ≥0} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≤ (T : ℝ)) :
    0 < μ + (4 - μ) * Real.exp (2 * (t - (T : ℝ))) := by
  rw [show μ + (4 - μ) * Real.exp (2 * (t - (T : ℝ))) =
      μ * (1 - Real.exp (2 * (t - (T : ℝ)))) + 4 * Real.exp (2 * (t - (T : ℝ))) by ring]
  linarith [mul_nonneg hμ (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
    mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr ht)),
    Real.exp_pos (2 * (t - (T : ℝ)))]
/-- Terminal value `riccatiScalar T μ (T : ℝ) = μ`. -/
@[simp] theorem riccatiScalar_at_T (T : ℝ≥0) (μ : ℝ) : riccatiScalar T μ (T : ℝ) = μ := by
  simp only [riccatiScalar, sub_self, mul_zero, Real.exp_zero, mul_one]; ring
/-- Derivative of `riccatiScalar`: $\dot{k}_\mu(t) = \frac{1}{2}k_\mu(t)^2 - 2 k_\mu(t)$. -/
theorem hasDerivAt_riccatiScalar {T : ℝ≥0} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≤ (T : ℝ)) :
    HasDerivAt (riccatiScalar T μ)
      ((1 / 2 : ℝ) * riccatiScalar T μ t ^ 2 - 2 * riccatiScalar T μ t) t := by
  have hne := (riccatiScalar_denom_pos hμ ht).ne'
  refine ((hasDerivAt_const t (4 * μ)).div ((((((hasDerivAt_id t).sub_const
    (T : ℝ)).const_mul 2).exp).const_mul (4 - μ)).const_add μ) hne).congr_deriv ?_
  dsimp only [riccatiScalar]; simp only [id_eq]; field_simp; ring
/-- Closed-form scalar state trajectory solving $\dot{x}(t) = (1 - \frac{1}{2} k_\mu(t)) x(t)$. -/
def riccatiStateScalar (T : ℝ≥0) (μ t : ℝ) : ℝ :=
  (Real.exp (-t) * (μ + (4 - μ) * Real.exp (2 * (t - (T : ℝ))))) /
    (μ + (4 - μ) * Real.exp (-2 * (T : ℝ)))
/-- Definitional unfolding of `riccatiStateScalar`. -/
theorem riccatiStateScalar_def (T : ℝ≥0) (μ : ℝ) :
    riccatiStateScalar T μ = fun t ↦ (Real.exp (-t) * (μ + (4 - μ) *
      Real.exp (2 * (t - (T : ℝ))))) / (μ + (4 - μ) * Real.exp (-2 * (T : ℝ))) := by rfl
/-- Initial condition `riccatiStateScalar T μ 0 = 1` for $\mu \ge 0$. -/
theorem riccatiStateScalar_zero {T : ℝ≥0} {μ : ℝ} (hμ : 0 ≤ μ) :
    riccatiStateScalar T μ 0 = 1 := by
  have hden : μ + (4 - μ) * Real.exp (-2 * (T : ℝ)) ≠ 0 := by
    simpa using (riccatiScalar_denom_pos (T := T) hμ T.coe_nonneg).ne'
  simp only [riccatiStateScalar, neg_zero, Real.exp_zero, one_mul, zero_sub]
  rw [show 2 * -(T : ℝ) = -2 * (T : ℝ) by ring, div_self hden]
/-- Derivative of `riccatiStateScalar`: $\dot{x}(t) = (1 - \frac{1}{2} k_\mu(t)) x(t)$. -/
theorem hasDerivAt_riccatiStateScalar {T : ℝ≥0} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≤ (T : ℝ)) :
    HasDerivAt (riccatiStateScalar T μ)
      ((1 - (1 / 2 : ℝ) * riccatiScalar T μ t) * riccatiStateScalar T μ t) t := by
  have hne_t := (riccatiScalar_denom_pos hμ ht).ne'
  have hne_0 : μ + (4 - μ) * Real.exp (-2 * (T : ℝ)) ≠ 0 := by
    simpa [show (2 : ℝ) * (0 - (T : ℝ)) = -2 * (T : ℝ) by ring] using
      (riccatiScalar_denom_pos (T := T) hμ T.coe_nonneg).ne'
  refine (((hasDerivAt_neg t).exp.mul (((((hasDerivAt_id t).sub_const (T : ℝ)).const_mul
    2).exp.const_mul (4 - μ)).const_add μ)).div_const _).congr_deriv ?_
  dsimp only [riccatiScalar, riccatiStateScalar]; simp only [id_eq]; field_simp; ring
/-- Continuity of `riccatiStateScalar T μ` on `ℝ`. -/
theorem continuous_riccatiStateScalar (T : ℝ≥0) (μ : ℝ) : Continuous (riccatiStateScalar T μ) :=
  ((Real.continuous_exp.comp continuous_neg).mul (continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))))).div_const _

end ScalarRiccati

/-! ### 3. Rank-One All-Ones Projection and Spectral Decomposition of `Q(\lambda)` -/
section AllOnesProjection

/-- Rank-one orthogonal projection $P_n = \frac{1}{n} \mathbf{1} \mathbf{1}^\top$. -/
def ex1AllOnesProj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ 1
/-- Definitional unfolding of `ex1AllOnesProj`. -/
theorem ex1AllOnesProj_def (n : ℕ) :
    ex1AllOnesProj n = (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ 1 := by rfl
/-- Entrywise evaluation of `ex1AllOnesProj`. -/
@[simp] theorem ex1AllOnesProj_apply (n : ℕ) (i j : Fin n) :
    ex1AllOnesProj n i j = 1 / (n : ℝ) := by simp [ex1AllOnesProj]
/-- Symmetry of `ex1AllOnesProj`. -/
theorem isSymm_ex1AllOnesProj (n : ℕ) : (ex1AllOnesProj n).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp
/-- Idempotency $P_n^2 = P_n$ for $n \ge 1$. -/
theorem ex1AllOnesProj_mul_self {n : ℕ} (hn : 1 ≤ n) :
    ex1AllOnesProj n * ex1AllOnesProj n = ex1AllOnesProj n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j; simp only [Matrix.mul_apply, ex1AllOnesProj_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp
/-- Orthogonality $(I_n - P_n) P_n = 0$ for $n \ge 1$. -/
theorem one_sub_ex1AllOnesProj_mul {n : ℕ} (hn : 1 ≤ n) :
    (1 - ex1AllOnesProj n) * ex1AllOnesProj n = 0 := by
  rw [sub_mul, one_mul, ex1AllOnesProj_mul_self hn, sub_self]
/-- Orthogonality $P_n (I_n - P_n) = 0$ for $n \ge 1$. -/
theorem mul_one_sub_ex1AllOnesProj {n : ℕ} (hn : 1 ≤ n) :
    ex1AllOnesProj n * (1 - ex1AllOnesProj n) = 0 := by
  rw [mul_sub, mul_one, ex1AllOnesProj_mul_self hn, sub_self]
/-- Idempotency $(I_n - P_n)^2 = I_n - P_n$ for $n \ge 1$. -/
theorem one_sub_ex1AllOnesProj_mul_self {n : ℕ} (hn : 1 ≤ n) :
    (1 - ex1AllOnesProj n) * (1 - ex1AllOnesProj n) = 1 - ex1AllOnesProj n := by
  rw [sub_mul, one_mul, mul_one_sub_ex1AllOnesProj hn, sub_zero]
/-- Eigenvalue-$1$ action $P_n \mathbf{1} = \mathbf{1}$ for $n \ge 1$. -/
theorem ex1AllOnesProj_mulVec_oneVec {n : ℕ} (hn : 1 ≤ n) :
    ex1AllOnesProj n *ᵥ (ex2OneVec n).ofLp = (ex2OneVec n).ofLp := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i; simp only [Matrix.mulVec, dotProduct, ex1AllOnesProj_apply, ex2OneVec_ofLp, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
/-- Spectral decomposition of `ex1BenchmarkMatrix n lam` for $n \ge 1$. -/
theorem ex1BenchmarkMatrix_eq_spectral {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    ex1BenchmarkMatrix n lam =
      (1 - lam) • (1 - ex1AllOnesProj n) + (1 + ((n : ℝ) - 1) * lam) • ex1AllOnesProj n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j; simp only [ex1BenchmarkMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, ex1AllOnesProj_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> field_simp <;> ring

end AllOnesProjection

/-! ### 4. Spectral Riccati Benchmark Solution, Uniqueness, and Witness -/
section BenchmarkRiccati

/-- Closed-form matrix Riccati solution $K_t$ for `ex1BenchmarkMatrix n lam`. -/
def ex1RiccatiK (n : ℕ) (lam : ℝ) (T : ℝ≥0) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  riccatiScalar T (1 - lam) t • (1 - ex1AllOnesProj n) +
    riccatiScalar T (1 + ((n : ℝ) - 1) * lam) t • ex1AllOnesProj n
/-- Definitional unfolding of `ex1RiccatiK`. -/
theorem ex1RiccatiK_def (n : ℕ) (lam : ℝ) (T : ℝ≥0) :
    ex1RiccatiK n lam T = fun t ↦ riccatiScalar T (1 - lam) t • (1 - ex1AllOnesProj n) +
      riccatiScalar T (1 + ((n : ℝ) - 1) * lam) t • ex1AllOnesProj n := by rfl
/-- Terminal identity `ex1RiccatiK n lam T (T : ℝ) = ex1BenchmarkMatrix n lam` for $n \ge 1$. -/
theorem ex1RiccatiK_T {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) (T : ℝ≥0) :
    ex1RiccatiK n lam T (T : ℝ) = ex1BenchmarkMatrix n lam := by
  rw [ex1RiccatiK, riccatiScalar_at_T, riccatiScalar_at_T, ex1BenchmarkMatrix_eq_spectral hn]
/-- Symmetry of `ex1RiccatiK n lam T t`. -/
theorem ex1RiccatiK_isSymm (n : ℕ) (lam : ℝ) (T : ℝ≥0) (t : ℝ) :
    (ex1RiccatiK n lam T t).IsSymm :=
  ((Matrix.isSymm_one.sub (isSymm_ex1AllOnesProj n)).smul _).add
    ((isSymm_ex1AllOnesProj n).smul _)

private lemma ex1RiccatiK_mul_self {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) (T : ℝ≥0) (t : ℝ) :
    ex1RiccatiK n lam T t * ex1RiccatiK n lam T t =
      (riccatiScalar T (1 - lam) t ^ 2) • (1 - ex1AllOnesProj n) +
        (riccatiScalar T (1 + ((n : ℝ) - 1) * lam) t ^ 2) • ex1AllOnesProj n := by
  dsimp only [ex1RiccatiK]; simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_sub_ex1AllOnesProj_mul_self hn, one_sub_ex1AllOnesProj_mul hn,
    mul_one_sub_ex1AllOnesProj hn, ex1AllOnesProj_mul_self hn, smul_zero, zero_add, add_zero,
    smul_smul, sq]

/-- Entrywise derivative: `ex1RiccatiK` solves $\dot{K}_t = \frac{1}{2} K_t^2 - 2 K_t$ on
$(-\infty, T]$ for $n \ge 1$ and $0 \le \lambda \le 1$. -/
theorem hasDerivAt_ex1RiccatiK {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (T : ℝ≥0) {t : ℝ} (ht : t ≤ (T : ℝ)) (i j : Fin n) :
    HasDerivAt (fun s ↦ ex1RiccatiK n lam T s i j)
      (((1 / 2 : ℝ) • (ex1RiccatiK n lam T t * ex1RiccatiK n lam T t) -
        (2 : ℝ) • ex1RiccatiK n lam T t) i j) t := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  refine (((hasDerivAt_riccatiScalar (sub_nonneg.mpr h1) ht).mul_const
    ((1 - ex1AllOnesProj n) i j)).add ((hasDerivAt_riccatiScalar (by positivity) ht).mul_const
    (ex1AllOnesProj n i j))).congr_deriv ?_
  rw [ex1RiccatiK_mul_self hn]; dsimp only [ex1RiccatiK]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Closed-form deterministic state trajectory for `ex1BenchmarkMatrix n lam`, stopped at `T`. -/
def ex1StateX (n : ℕ) (lam : ℝ) (T : ℝ≥0) (a : State n) (t : ℝ≥0) : State n :=
  let Pa : State n := WithLp.toLp 2 (ex1AllOnesProj n *ᵥ a.ofLp)
  riccatiStateScalar T (1 - lam) (min (t : ℝ) (T : ℝ)) • (a - Pa) +
    riccatiStateScalar T (1 + ((n : ℝ) - 1) * lam) (min (t : ℝ) (T : ℝ)) • Pa
/-- Definitional unfolding of `ex1StateX`. -/
theorem ex1StateX_def (n : ℕ) (lam : ℝ) (T : ℝ≥0) (a : State n) :
    ex1StateX n lam T a = fun t : ℝ≥0 ↦
      let Pa : State n := WithLp.toLp 2 (ex1AllOnesProj n *ᵥ a.ofLp)
      riccatiStateScalar T (1 - lam) (min (t : ℝ) (T : ℝ)) • (a - Pa) +
        riccatiStateScalar T (1 + ((n : ℝ) - 1) * lam) (min (t : ℝ) (T : ℝ)) • Pa := by rfl
/-- Initial value `ex1StateX n lam T a 0 = a` for $n \ge 1$ and $0 \le \lambda \le 1$. -/
theorem ex1StateX_zero {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (T : ℝ≥0) (a : State n) : ex1StateX n lam T a 0 = a := by
  have hμ₂ : 0 ≤ 1 + ((n : ℝ) - 1) * lam := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith
  simp only [ex1StateX, NNReal.coe_zero, min_eq_left T.coe_nonneg,
    riccatiStateScalar_zero (sub_nonneg.mpr h1), riccatiStateScalar_zero hμ₂, one_smul,
    sub_add_cancel]

private lemma ex1RiccatiK_mulVec_spectral {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) (T : ℝ≥0)
    (a : State n) (r c₁ c₂ : ℝ) :
    let Pa : State n := WithLp.toLp 2 (ex1AllOnesProj n *ᵥ a.ofLp)
    WithLp.toLp 2 (ex1RiccatiK n lam T r *ᵥ (c₁ • (a - Pa) + c₂ • Pa).ofLp) =
      (riccatiScalar T (1 - lam) r * c₁) • (a - Pa) +
        (riccatiScalar T (1 + ((n : ℝ) - 1) * lam) r * c₂) • Pa := by
  intro Pa
  have hsub : (a - Pa).ofLp = (1 - ex1AllOnesProj n) *ᵥ a.ofLp := by
    ext i; simp [Pa, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hK1 : ex1RiccatiK n lam T r *ᵥ ((1 - ex1AllOnesProj n) *ᵥ a.ofLp) =
      riccatiScalar T (1 - lam) r • ((1 - ex1AllOnesProj n) *ᵥ a.ofLp) := by
    rw [ex1RiccatiK, Matrix.mulVec_mulVec, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      one_sub_ex1AllOnesProj_mul_self hn, mul_one_sub_ex1AllOnesProj hn, smul_zero, add_zero,
      Matrix.smul_mulVec]
  have hK2 : ex1RiccatiK n lam T r *ᵥ (ex1AllOnesProj n *ᵥ a.ofLp) =
      riccatiScalar T (1 + ((n : ℝ) - 1) * lam) r • (ex1AllOnesProj n *ᵥ a.ofLp) := by
    rw [ex1RiccatiK, Matrix.mulVec_mulVec, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      one_sub_ex1AllOnesProj_mul hn, ex1AllOnesProj_mul_self hn, smul_zero, zero_add,
      Matrix.smul_mulVec]
  have hPa : Pa.ofLp = ex1AllOnesProj n *ᵥ a.ofLp := rfl
  ext i; rw [WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hsub, hPa, hK1, hK2, ← hsub, ← hPa]
  simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma continuous_ex1StateX (n : ℕ) (lam : ℝ) (T : ℝ≥0) (a : State n) :
    Continuous (ex1StateX n lam T a) :=
  let ht := NNReal.continuous_coe.min (continuous_const : Continuous fun _ : ℝ≥0 ↦ (T : ℝ))
  (((continuous_riccatiStateScalar T (1 - lam)).comp ht).smul continuous_const).add
    (((continuous_riccatiStateScalar T (1 + ((n : ℝ) - 1) * lam)).comp ht).smul continuous_const)

private lemma continuousOn_ex1_drift_scalar {T : ℝ≥0} {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁)
    (hμ₂ : 0 ≤ μ₂) {s : ℝ} (hs : s ≤ (T : ℝ)) (c₁ c₂ : ℝ) :
    ContinuousOn (fun r : ℝ ↦
      ((1 - (1 / 2 : ℝ) * riccatiScalar T μ₁ r) * riccatiStateScalar T μ₁ r) * c₁ +
      ((1 - (1 / 2 : ℝ) * riccatiScalar T μ₂ r) * riccatiStateScalar T μ₂ r) * c₂)
      (Set.Icc 0 s) := by
  have hk (μ : ℝ) (hμ : 0 ≤ μ) : ContinuousOn (riccatiScalar T μ) (Set.Icc 0 s) :=
    fun r hr ↦ (hasDerivAt_riccatiScalar hμ (hr.2.trans hs)).continuousAt.continuousWithinAt
  exact (((continuousOn_const.sub (continuousOn_const.mul (hk μ₁ hμ₁))).mul
    (continuous_riccatiStateScalar T μ₁).continuousOn).mul continuousOn_const).add
    (((continuousOn_const.sub (continuousOn_const.mul (hk μ₂ hμ₂))).mul
      (continuous_riccatiStateScalar T μ₂).continuousOn).mul continuousOn_const)

/-- The trajectory `ex1StateX n lam T a` is a deterministic `IsVectorMultiItoProcess` solving
the forward Example 1 Riccati SDE for $n \ge 1$ and $0 \le \lambda \le 1$. -/
theorem isVectorMultiItoProcess_ex1StateX
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} (hn : 1 ≤ n) {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) (a : State n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (fun t _ ↦ ex1StateX n lam T a t) (fun _ ↦ a)
      (fun t _ ↦ if t ≤ T then ex1StateX n lam T a t -
        (1 / 2 : ℝ) • WithLp.toLp 2 (ex1RiccatiK n lam T (t : ℝ) *ᵥ (ex1StateX n lam T a t).ofLp)
        else 0) 0 := by
  have := hB.isProbabilityMeasure
  let μ₁ := 1 - lam; let μ₂ := 1 + ((n : ℝ) - 1) * lam
  have hμ₁ : 0 ≤ μ₁ := sub_nonneg.mpr h1
  have hμ₂ : 0 ≤ μ₂ := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith
  let Pa : State n := WithLp.toLp 2 (ex1AllOnesProj n *ᵥ a.ofLp)
  let x₁ := riccatiStateScalar T μ₁; let x₂ := riccatiStateScalar T μ₂
  let k₁ := riccatiScalar T μ₁; let k₂ := riccatiScalar T μ₂
  let g (s : ℝ≥0) : State n := ex1StateX n lam T a s -
    (1 / 2 : ℝ) • WithLp.toLp 2 (ex1RiccatiK n lam T (s : ℝ) *ᵥ (ex1StateX n lam T a s).ofLp)
  have hg_eq (s : ℝ≥0) (hs : s ≤ T) : g s = ((1 - (1 / 2 : ℝ) * k₁ (s : ℝ)) * x₁ (s : ℝ)) •
      (a - Pa) + ((1 - (1 / 2 : ℝ) * k₂ (s : ℝ)) * x₂ (s : ℝ)) • Pa := by
    dsimp only [g, ex1StateX]
    rw [min_eq_left (NNReal.coe_le_coe.mpr hs), ex1RiccatiK_mulVec_spectral hn]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hg_cont (i : Fin n) : ContinuousOn (fun s : ℝ≥0 ↦ (g s).ofLp i) (Set.Icc 0 T) :=
    ((continuousOn_ex1_drift_scalar hμ₁ hμ₂ le_rfl ((a - Pa).ofLp i) (Pa.ofLp i)).comp
      NNReal.continuous_coe.continuousOn fun s (hs : s ∈ Set.Icc (0 : ℝ≥0) T) ↦
      ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩).congr fun s hs ↦ by
        rw [hg_eq s hs.2]; simp [k₁, k₂, x₁, x₂]
  have hg_meas (i : Fin n) : Measurable (fun s : ℝ≥0 ↦ (g s).ofLp i) := by
    have hm_k (μ : ℝ) : Measurable (fun s : ℝ≥0 ↦ riccatiScalar T μ (s : ℝ)) :=
      measurable_const.div <| measurable_const.add <| measurable_const.mul <|
        Real.continuous_exp.measurable.comp <| measurable_const.mul <|
          NNReal.continuous_coe.measurable.sub measurable_const
    have hm_X (j' : Fin n) : Measurable (fun s : ℝ≥0 ↦ (ex1StateX n lam T a s).ofLp j') :=
      ((continuous_apply j').comp (PiLp.continuous_ofLp 2 _)).measurable.comp
        (continuous_ex1StateX n lam T a).measurable
    have hm_e (j' : Fin n) : Measurable (fun s : ℝ≥0 ↦ ex1RiccatiK n lam T (s : ℝ) i j') :=
      ((hm_k μ₁).mul measurable_const).add ((hm_k μ₂).mul measurable_const)
    exact (hm_X i).sub (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j' _ ↦ (hm_e j').mul (hm_X j')))
  intro i; rw [isMultiItoProcess_iff]
  have hcoord_cont : Continuous (fun t ↦ (ex1StateX n lam T a t).ofLp i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_ex1StateX n lam T a)
  have hbi_drift : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ (if t ≤ T then g t else 0).ofLp i) := by
    rw [show (fun t (_ : Ω) ↦ (if t ≤ T then g t else 0).ofLp i) =
      fun t (_ : Ω) ↦ if t ≤ T then (g t).ofLp i else 0 from by ext t ω; split_ifs <;> simp]
    exact brownianIntegrable_det_ite T (hg_meas i) (hg_cont i)
  have hzero_eq (k : Fin 1) : (fun s ω ↦ ((0 : Fin 1 → ℝ≥0 → Ω → State n) k s ω).ofLp i) = 0 :=
    by ext; simp
  refine ⟨stronglyMeasurable_const, memLp_const _,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hcoord_cont), .of_forall (fun _ ↦ hcoord_cont), fun _ ↦ memLp_const _, hbi_drift,
    fun k ↦ hzero_eq k ▸ (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero,
      MemLp.zero⟩, fun t ↦ ?_⟩
  have hle_eq : ∀ s ≤ T, (ex1StateX n lam T a s).ofLp i =
      a.ofLp i + ∫ u in Set.Ioc 0 s, (g u).ofLp i ∂nnvolume := fun s hs ↦ by
    have hs' : (s : ℝ) ≤ T := NNReal.coe_le_coe.mpr hs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.coe_nonneg
      (((continuous_riccatiStateScalar T μ₁).mul continuous_const).add
        ((continuous_riccatiStateScalar T μ₂).mul continuous_const)).continuousOn
      (fun r hr ↦ ((hasDerivAt_riccatiStateScalar hμ₁ (hr.2.le.trans hs')).mul_const _).add
        ((hasDerivAt_riccatiStateScalar hμ₂ (hr.2.le.trans hs')).mul_const _))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le s.coe_nonneg]
        exact continuousOn_ex1_drift_scalar hμ₁ hμ₂ hs' ((a - Pa).ofLp i) (Pa.ofLp i)))
    simp only [Pi.add_apply, Pi.mul_apply] at hftc
    have hint_eq : ∫ u in Set.Ioc 0 s, (g u).ofLp i ∂nnvolume = ∫ r in (0 : ℝ)..(s : ℝ),
        ((1 - (1 / 2 : ℝ) * k₁ r) * x₁ r * (a - Pa).ofLp i +
          (1 - (1 / 2 : ℝ) * k₂ r) * x₂ r * Pa.ofLp i) := by
      rw [setIntegral_Ioc_nnreal_eq_interval]; refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le s.coe_nonneg] at hr
      rw [hg_eq r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hs')),
        Real.coe_toNNReal r hr.1]; rfl
    rw [hint_eq, hftc]; dsimp only [ex1StateX]
    rw [min_eq_left hs', riccatiStateScalar_zero hμ₁, riccatiStateScalar_zero hμ₂]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hdet (t' : ℝ≥0) : (ex1StateX n lam T a t').ofLp i =
      a.ofLp i + ∫ u in Set.Ioc 0 t', (if u ≤ T then g u else 0).ofLp i ∂nnvolume := by
    by_cases htT : t' ≤ T
    · rw [hle_eq t' htT]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [hu.2.trans htT]
    · have hTt : T ≤ t' := le_of_not_ge htT
      rw [show (ex1StateX n lam T a t').ofLp i = (ex1StateX n lam T a T).ofLp i from by
          dsimp only [ex1StateX]; rw [min_eq_right (NNReal.coe_le_coe.mpr hTt), min_self],
        hle_eq T le_rfl]
      congr 1; rw [show (fun u ↦ (if u ≤ T then g u else 0).ofLp i) =
          (Set.Iic T).indicator (fun u ↦ (g u).ofLp i) from by
            ext u; by_cases hu : u ≤ T <;> simp [hu],
        setIntegral_indicator measurableSet_Iic, show Set.Ioc 0 t' ∩ Set.Iic T = Set.Ioc 0 T from
          by ext u; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hTt⟩, h.2⟩⟩]
  filter_upwards [((hB.coord_isFilteredPreBrownianReal 0).itoIntegral_zero_indist
    (hc 0)).ae_eq_eval t] with ω h0
  rw [Fin.sum_univ_one, hzero_eq 0, h0]; simp only [Pi.zero_apply, add_zero]; exact hdet t

/-- Complete existence, global uniqueness, and symmetric closed-form formula for the Example 1
benchmark with `ex1BenchmarkMatrix n lam` ($n \ge 1$, $0 \le \lambda \le 1$, any $T \ge 0$). -/
theorem exists_unique_ex1_benchmark
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} (hn : 1 ≤ n) {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) (a : State n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∃ (X Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n 1),
      IsHamiltonianSolution hB T a ex1H (ex1Phi (ex1BenchmarkMatrix n lam)) X Y Z ∧
      (∀ X' Y' Z',
        IsHamiltonianSolution hB T a ex1H (ex1Phi (ex1BenchmarkMatrix n lam)) X' Y' Z' →
        X' ≡ᵐ[P] X ∧ Y' ≡ᵐ[P] Y ∧
          Function.uncurry Z' =ᵐ[(timeMeasure T).prod P] Function.uncurry Z) ∧
      (∀ c : ℝ, a = c • ex2OneVec n → ∀ ω : Ω,
        Y 0 ω = -(riccatiScalar T (1 + ((n : ℝ) - 1) * lam) 0 * c) • ex2OneVec n) := by
  let X : ℝ≥0 → Ω → State n := fun t _ ↦ ex1StateX n lam T a t
  let Y : ℝ≥0 → Ω → State n :=
    fun t ω ↦ -WithLp.toLp 2 (ex1RiccatiK n lam T (min (t : ℝ) (T : ℝ)) *ᵥ (X t ω).ofLp)
  have hsol : IsHamiltonianSolution hB T a ex1H (ex1Phi (ex1BenchmarkMatrix n lam)) X Y 0 :=
    isHamiltonianSolution_ex1_of_riccati hB hc (isSymm_ex1BenchmarkMatrix n lam)
      (ex1RiccatiK_T hn lam T)
      (fun t ht i j ↦ hasDerivAt_ex1RiccatiK hn h0 h1 T ht.2 i j)
      (isVectorMultiItoProcess_ex1StateX hn hB hc T a h0 h1)
  refine ⟨X, Y, 0, hsol, fun X' Y' Z' h' ↦ isHamiltonianSolution_ex1_indist hB hc
    (isSymm_ex1BenchmarkMatrix n lam) (posSemidef_ex1BenchmarkMatrix h0 h1) h' hsol,
    fun c ha ω ↦ ?_⟩
  have hX0 : (X 0 ω).ofLp = (c • ex2OneVec n).ofLp := by
    change (ex1StateX n lam T a 0).ofLp = _; rw [ex1StateX_zero hn h0 h1 T a, ha]
  have hPa : ex1AllOnesProj n *ᵥ (c • ex2OneVec n).ofLp = (c • ex2OneVec n).ofLp := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, ex1AllOnesProj_mulVec_oneVec hn]
  dsimp only [Y, ex1RiccatiK]; rw [NNReal.coe_zero, min_eq_left T.coe_nonneg, hX0,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, hPa, sub_self, smul_zero, zero_add, WithLp.ofLp_smul, smul_smul]; ext i; simp

/-- Concrete non-vacuity witness on `piGluedWienerProcess (Fin 1)` ($n = 2$, $T = 1/10$,
$\lambda = 4/5$, $a = (1, 1)$). -/
theorem exists_nontrivial_ex1_benchmark_witness :
    Nontrivial (Fin 1 → ℕ → C(unitInterval, ℝ)) ∧
      ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 1 → ℕ → C(unitInterval, ℝ))))
        (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 1))
          (piGluedWienerMeasure (Fin 1)))
        (X Y : ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → State 2)
        (Z : ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → MatrixSpace 2 1),
        IsHamiltonianSolution hB (1 / 10) (ex2OneVec 2) ex1H
          (ex1Phi (ex1BenchmarkMatrix 2 (4 / 5))) X Y Z ∧
        (∀ X' Y' Z', IsHamiltonianSolution hB (1 / 10) (ex2OneVec 2) ex1H
            (ex1Phi (ex1BenchmarkMatrix 2 (4 / 5))) X' Y' Z' →
          X' ≡ᵐ[piGluedWienerMeasure (Fin 1)] X ∧ Y' ≡ᵐ[piGluedWienerMeasure (Fin 1)] Y ∧
          Function.uncurry Z' =ᵐ[(timeMeasure (1 / 10)).prod (piGluedWienerMeasure (Fin 1))]
            Function.uncurry Z) ∧
        (∀ ω, Y 0 ω = -(riccatiScalar (1 / 10) (9 / 5) 0) • ex2OneVec 2) := by
  have hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
  obtain ⟨X, Y, Z, hsol, huniq, hform⟩ := exists_unique_ex1_benchmark (by decide : 1 ≤ 2) hB
    (isIndepBrownian_piGluedWienerProcess (Fin 1)).ae_continuous (1 / 10) (ex2OneVec 2)
    (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) ≤ 1)
  refine ⟨inferInstance, _, hB, X, Y, Z, hsol, huniq, fun ω ↦ ?_⟩
  simpa only [Nat.cast_ofNat, mul_one, show (1 : ℝ) + (2 - 1) * (4 / 5) = 9 / 5 by norm_num]
    using hform 1 (by simp) ω

end BenchmarkRiccati
end Papers.arxiv_2111_02636
end
end
