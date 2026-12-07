module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias C. Caro, Elies Gil-Fuster,
   Johannes Jakob Meyer, Jens Eisert, Ryan Sweke, "Encoding-dependent generalization bounds for
   parametrized quantum circuits", arXiv:2106.03880 (v3), https://arxiv.org/abs/2106.03880, DOI:
   https://doi.org/10.22331/q-2021-11-17-582. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03880.CoveringBounds
public import Papers.arxiv_2106_03880.FrequencyCounting
public import Papers.arxiv_2106_03880.QuantumFourier
public import Papers.arxiv_2106_03880.RademacherBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Encoding-Dependent Generalization, Sample Complexity, and SRM Bounds for PQCs

Master PQC empirical Rademacher, PAC generalization, sample complexity, Hölder-loss,
measurability, encoding-strategy-dependent generalization bounds (Pauli, repeated Hamiltonian,
repeated $\kappa$-local, and arbitrary $\kappa$-local in both integer-spectrum and unconditional
general-spectrum settings), single/multi-dimensional SRM, and multi-qubit data-reuploading
non-vacuity (`draft.tex` Sections 2, 3, 5, 6, 7, lines 1260–1323).
-/

public section

namespace Papers.arxiv_2106_03880

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise Matrix MatrixGroups Matrix.Norms.L2Operator
  BoundedContinuousFunction InnerProductSpace ProbabilityTheory Topology

/-! ### 1. Loss Positivity, Accessible Spectrum Symmetry, and PQC Measurability -/

/-- Upper bound parameter $c$ of `IsBoundedLipschitzLoss ℓ c L` is nonnegative. -/
theorem IsBoundedLipschitzLoss.bound_nonneg {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) : 0 ≤ c := (hℓ.nonneg 0 0).trans (hℓ.le_bound 0 0)
/-- Lipschitz constant $L$ of `IsBoundedLipschitzLoss ℓ c L` is nonnegative. -/
theorem IsBoundedLipschitzLoss.lipschitz_nonneg {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) : 0 ≤ L := by
  have h := hℓ.abs_sub_le 0 1 0; have := abs_nonneg (ℓ 0 1 - ℓ 0 0); norm_num at h; linarith
/-- Accessible frequency spectrum $\Omega(\mathcal{D})$ of any PQC is symmetric. -/
theorem QuantumCircuitArchitecture.isSymmetricSpectrum_accessibleFreqs {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N : ℕ} (C : QuantumCircuitArchitecture Θ ι d N) :
    IsSymmetricSpectrum C.strategy.accessibleFreqs :=
  have := C.nonempty_index; C.strategy.isSymmetricSpectrum_accessibleFreqs
/-- `lexPosFreqs C.strategy.accessibleFreqs` is a valid positive half-spectrum for any PQC. -/
theorem QuantumCircuitArchitecture.isHalfSpectrum_lexPosFreqs_accessibleFreqs {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] {d N : ℕ} (C : QuantumCircuitArchitecture Θ ι d N) :
    IsHalfSpectrum C.strategy.accessibleFreqs (lexPosFreqs C.strategy.accessibleFreqs) :=
  C.isSymmetricSpectrum_accessibleFreqs.isHalfSpectrum_lexPosFreqs
/-- Every PQC has at least one accessible frequency ($0 \in \Omega$). -/
theorem QuantumCircuitArchitecture.one_le_card_accessibleFreqs {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N : ℕ} (C : QuantumCircuitArchitecture Θ ι d N) :
    1 ≤ C.strategy.accessibleFreqs.card := C.isSymmetricSpectrum_accessibleFreqs.card_pos
/-- Every PQC prediction $x \mapsto f_\theta(x)$ for Hermitian $M$ is continuous. -/
theorem QuantumCircuitArchitecture.continuous_pqcEval {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N : ℕ} (C : QuantumCircuitArchitecture Θ ι d N) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (θ : Θ) : Continuous (C.pqcEval M θ) := by
  obtain ⟨c, hc, _, hpqc⟩ := C.exists_gtp_pqcEval hM θ
  exact (show C.pqcEval M θ = (realGtpBoundedContinuous (lexPosFreqs C.strategy.accessibleFreqs)
      (2 * (c 0).re) (fun ω ↦ 2 * (c ω).re) (fun ω ↦ 2 * (c ω).im) : InputDomain d → ℝ) from
    funext fun x ↦ by
      rw [coe_realGtpBoundedContinuous]
      exact (hpqc x).trans (complexGtpReal_eq_realGtp C.isHalfSpectrum_lexPosFreqs_accessibleFreqs
        hc x.1)) ▸ (realGtpBoundedContinuous _ _ _ _).continuous
/-- Every PQC prediction $x \mapsto f_\theta(x)$ for Hermitian $M$ is measurable. -/
theorem QuantumCircuitArchitecture.measurable_pqcEval {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N : ℕ} (C : QuantumCircuitArchitecture Θ ι d N) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (θ : Θ) : Measurable (C.pqcEval M θ) := (C.continuous_pqcEval hM θ).measurable
/-- Every $f \in \mathcal{F}_{\Theta, \mathcal{D}, M}$ for Hermitian $M$ is measurable. -/
theorem QuantumCircuitArchitecture.measurable_of_mem_pqcFunctionClass {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N : ℕ} (C : QuantumCircuitArchitecture Θ ι d N) {Θset : Set Θ}
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {f : InputDomain d → ℝ}
    (hf : f ∈ C.pqcFunctionClass Θset M) : Measurable f :=
  let ⟨θ, _, h⟩ := C.mem_pqcFunctionClass_iff.mp hf; h ▸ C.measurable_pqcEval hM θ

/-! ### 2. PQC Empirical Rademacher Complexity Bounds -/

private lemma bdd_l2 {d m : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    (Bt : ℝ) (x : Fin m → InputDomain d) :
    ∃ K : ℝ, ∀ g ∈ l2BoundedGtpClass Ωpos Bt, ∀ i : Fin m, |g (x i)| ≤ K := by
  refine ⟨√(Ω.card : ℝ) * max Bt 0, fun g hg i ↦ ?_⟩
  obtain ⟨a₀, a, b, hnorm, hgEq⟩ := (l2BoundedGtpClass_def Ωpos Bt ▸ hg :)
  have hl1 : |g (x i)| ≤ gtpCoeffL1Norm Ωpos a₀ a b := by
    rw [hgEq (x i), show realGtp Ωpos a₀ a b (x i).1 =
      realGtpBoundedContinuous Ωpos a₀ a b (x i) by simp, ← Real.norm_eq_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ (x i)).trans (by
      simpa [show realGtpBoundedContinuous Ωpos 0 0 0 = 0 by ext; simp] using
        norm_sub_realGtpBoundedContinuous_le_l1 Ωpos a₀ 0 a 0 b 0)
  exact hl1.trans ((gtpCoeffL1Norm_le_sqrt_card_mul_l2 hHalf a₀ a b).trans
    (mul_le_mul_of_nonneg_left (hnorm.trans (le_max_left Bt 0)) (Real.sqrt_nonneg _)))

private lemma sqrt_card_log_add_mono {a b u : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) :
    √(a * (Real.log (12 * a) + u)) ≤ √(b * (Real.log (12 * b) + u)) :=
  Real.sqrt_le_sqrt (mul_le_mul hab (add_le_add (Real.log_le_log (by linarith) (by linarith))
    le_rfl) (add_nonneg (Real.log_nonneg (by linarith)) hu) (by linarith))

/-- Empirical Rademacher complexity bound for an integer-spectrum PQC class. -/
theorem empiricalRademacherComplexity_pqcFunctionClass_of_isIntegerSpectrum {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] {d N m : ℕ} (hm : 0 < m) (C : QuantumCircuitArchitecture Θ ι d N)
    (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (C.pqcFunctionClass Θset M) (sampleInputs S) ≤
      (2 * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * √(M_Ω * Real.log M_Ω)) :=
  have hHalf := C.isHalfSpectrum_lexPosFreqs_accessibleFreqs
  have h1 : (1 : ℝ) ≤ C.strategy.accessibleFreqs.card :=
    Nat.one_le_cast.mpr C.one_le_card_accessibleFreqs
  (empiricalRademacherComplexity_subset_le
    (C.pqcFunctionClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum Θset hM le_rfl hHalf hInt)
    (sampleInputs S) (bdd_l2 hHalf (2 * ‖M‖) (sampleInputs S))).trans
    ((empiricalRademacherComplexity_l2BoundedGtpClass_version2 hHalf hm (by positivity) S).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul hcard (Real.log_le_log (by linarith) hcard) (Real.log_nonneg h1)
          (by linarith))) (by positivity))) (by positivity)))

/-- Sharp log-free Euclidean empirical Rademacher bound for an integer-spectrum PQC class. -/
theorem empiricalRademacherComplexity_pqcFunctionClass_le_sqrt_of_isIntegerSpectrum {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] {d N m : ℕ} (hm : 0 < m) (C : QuantumCircuitArchitecture Θ ι d N)
    (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (C.pqcFunctionClass Θset M) (sampleInputs S) ≤
      2 * ‖M‖ * √(M_Ω / (2 * (m : ℝ))) :=
  have hHalf := C.isHalfSpectrum_lexPosFreqs_accessibleFreqs
  (empiricalRademacherComplexity_subset_le
    (C.pqcFunctionClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum Θset hM le_rfl hHalf hInt)
    (sampleInputs S) (bdd_l2 hHalf (2 * ‖M‖) (sampleInputs S))).trans
    ((empiricalRademacherComplexity_l2BoundedGtpClass_le_sqrt hHalf hm (by positivity) S).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right hcard (by positivity))) (by positivity)))

private lemma empL2_le_of_pt {α : Type*} {m : ℕ} (x : Fin m → α) {f g : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i : Fin m, |f (x i) - g (x i)| ≤ M) :
    ProbabilityTheory.empiricalL2Dist x f g ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rwa [ProbabilityTheory.empiricalL2Dist_of_isEmpty]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ProbabilityTheory.empiricalL2Dist_def, ProbabilityTheory.empiricalExpectation_def,
    Fintype.card_fin]
  exact Real.sqrt_le_iff.mpr ⟨hM, (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i) 2))
    (inv_nonneg.mpr hm_pos.le)).trans_eq (by simp [hm_pos.ne'])⟩

private lemma empRad_strengthened_holder {𝒵 : Type*} {d m : ℕ} (hm : 0 < m)
    {Ω : Finset (Fin d → ℝ)} (hSymm : IsSymmetricSpectrum Ω) {B : ℝ} (hB : 0 < B)
    (z : Fin m → 𝒵) (π : 𝒵 → InputDomain d) (φ : 𝒵 → ℝ → ℝ) {A α : ℝ} (hA : 0 < A)
    (hα : 0 < α) (hφ : ∀ w u₁ u₂, |φ w u₁ - φ w u₂| ≤ A * |u₁ - u₂| ^ α)
    (hbdd : ∃ C₀, ∀ f ∈ strengthenedGtpClass Ω B, ∀ i : Fin m, |φ (z i) (f (π (z i)))| ≤ C₀) :
    ProbabilityTheory.empiricalRademacherComplexity
        ((fun f w ↦ φ w (f (π w))) '' strengthenedGtpClass Ω B) z ≤
      (12 * A * B ^ α / √(m : ℝ)) *
        √((Ω.card : ℝ) * (Real.log (12 * (Ω.card : ℝ)) + 1 / α)) := by
  have hHalf := hSymm.isHalfSpectrum_lexPosFreqs
  have hcard : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr hSymm.card_pos
  have h1 : (1 : ℝ) ≤ Ω.card := Nat.one_le_cast.mpr hSymm.card_pos
  let g₀ : 𝒵 → ℝ := fun w ↦ -φ w 0; let 𝒢 := (fun f w ↦ φ w (f (π w))) '' strengthenedGtpClass Ω B
  let 𝒢' := (· + g₀) '' 𝒢; let γ₀ := A * B ^ α; let M_s := 12 * (Ω.card : ℝ) * B
  let Γ := A * M_s ^ α; let q := (Ω.card : ℝ) / α; let Bt := 2 * √(Ω.card : ℝ) * B
  have h0 : (0 : InputDomain d → ℝ) ∈ strengthenedGtpClass Ω B := mem_strengthenedGtpClass_iff.mpr
    ⟨fun _ ↦ by simpa using hB.le, 0, isConjSymmetricCoeff_iff.mpr fun _ _ ↦ by simp,
      fun _ _ ↦ by simpa using hB.le, fun _ ↦ by simp⟩
  have hγ₀ : 0 < γ₀ := by positivity
  have hM_s : 0 < M_s := by positivity
  have hΓ : 0 < Γ := by positivity
  have hγΓ : γ₀ ≤ Γ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le
    (by dsimp [M_s]; nlinarith) hα.le) hA.le
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hα.le
  have hcov : ∀ β ∈ Set.Ioo 0 γ₀, ((Metric.coveringNumber (Real.toNNReal β)
      (ProbabilityTheory.toEmpiricalL2 z '' 𝒢')).toNat : ℝ) ≤ (Γ / β) ^ q := fun β hβ ↦ by
    let r := (β / A) ^ (1 / α); have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hβ.1 hA) _
    have hprod : 3 * Bt * √(Ω.card : ℝ) = 6 * (Ω.card : ℝ) * B :=
      (by ring : 3 * (2 * √(Ω.card : ℝ) * B) * √(Ω.card : ℝ) =
        6 * (√(Ω.card : ℝ) * √(Ω.card : ℝ)) * B).trans (by rw [Real.mul_self_sqrt hcard.le])
    have hl2 := coveringNumber_l2BoundedGtpClass_le hHalf (by positivity : 0 < Bt) (half_pos hr)
      (by rw [hprod]; have hrM : r ≤ M_s := (Real.rpow_le_rpow (div_nonneg hβ.1.le hA.le)
            ((div_le_iff₀ hA).mpr (by rw [mul_comm]; exact hβ.2.le.trans hγΓ))
            (one_div_nonneg.mpr hα.le)).trans_eq
            (by rw [← Real.rpow_mul hM_s.le, mul_one_div_cancel hα.ne', Real.rpow_one]); linarith)
    have hsub : Metric.coveringNumber (Real.toNNReal r) (toBoundedContinuousSet
        (strengthenedGtpClass Ω B)) ≤ Metric.coveringNumber (Real.toNNReal (r / 2))
        (toBoundedContinuousSet (l2BoundedGtpClass (lexPosFreqs Ω) Bt)) :=
      (by ext; push_cast; rw [Real.coe_toNNReal r hr.le, Real.coe_toNNReal _ (half_pos hr).le] :
          Real.toNNReal r / 2 = Real.toNNReal (r / 2)) ▸
        Metric.coveringNumber_subset_le fun _ hg ↦ mem_toBoundedContinuousSet_iff.mpr
          (strengthenedGtpClass_subset_l2BoundedGtpClass hHalf hB.le
            (mem_toBoundedContinuousSet_iff.mp hg))
    have hmap : Metric.coveringNumber (Real.toNNReal β) (ProbabilityTheory.toEmpiricalL2 z '' 𝒢') ≤
        Metric.coveringNumber (Real.toNNReal r)
          (toBoundedContinuousSet (strengthenedGtpClass Ω B)) := by
      rw [show ProbabilityTheory.toEmpiricalL2 z '' 𝒢' = (fun g : InputDomain d →ᵇ ℝ ↦
          ProbabilityTheory.toEmpiricalL2 z (fun w ↦ φ w (g (π w)) + g₀ w)) ''
          toBoundedContinuousSet (strengthenedGtpClass Ω B) by
        ext v; simp only [Set.mem_image, mem_toBoundedContinuousSet_iff, 𝒢', 𝒢]; constructor
        · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
          obtain ⟨_, a₀, a, b, hfEq⟩ := (mem_supBoundedGtpClass_iff_realGtp hHalf).mp
            (strengthenedGtpClass_subset_supBoundedGtpClass Ω B hf)
          have hcoe : (realGtpBoundedContinuous (lexPosFreqs Ω) a₀ a b : InputDomain d → ℝ) = f :=
            funext fun x ↦ by simp [hfEq x]
          exact ⟨realGtpBoundedContinuous _ a₀ a b, hcoe.symm ▸ hf, by congr 1; ext w; simp [hcoe]⟩
        · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨_, ⟨_, hg, rfl⟩, rfl⟩, rfl⟩]
      simp only [Metric.coveringNumber, le_iInf_iff]; intro C hC_sub hC_cov
      refine (Metric.IsCover.coveringNumber_le_encard (Set.image_mono hC_sub) ?_).trans
        (Set.encard_image_le _ C)
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC_cov ⊢; rintro _ ⟨g₁, hg₁, rfl⟩
      obtain ⟨g₂, hg₂C, hg₁₂⟩ := Set.mem_iUnion₂.mp (hC_cov hg₁)
      refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_image_of_mem _ hg₂C, Metric.mem_closedBall.mpr ?_⟩
      rw [Real.coe_toNNReal β hβ.1.le, ProbabilityTheory.dist_toEmpiricalL2]
      rw [Metric.mem_closedBall, Real.coe_toNNReal r hr.le, dist_eq_norm] at hg₁₂
      refine empL2_le_of_pt z hβ.1.le fun i ↦ ?_
      calc |φ (z i) (g₁ (π (z i))) + g₀ (z i) - (φ (z i) (g₂ (π (z i))) + g₀ (z i))|
          = |φ (z i) (g₁ (π (z i))) - φ (z i) (g₂ (π (z i)))| := by rw [add_sub_add_right_eq_sub]
        _ ≤ A * |g₁ (π (z i)) - g₂ (π (z i))| ^ α := hφ _ _ _
        _ ≤ A * r ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (by
            simpa [Real.norm_eq_abs] using
              (BoundedContinuousFunction.norm_coe_le_norm (g₁ - g₂) (π (z i))).trans hg₁₂)
            hα.le) hA.le
        _ = β := by dsimp [r]; rw [← Real.rpow_mul (div_nonneg hβ.1.le hA.le),
            one_div_mul_cancel hα.ne', Real.rpow_one, mul_div_cancel₀ β hA.ne']
    refine ((Nat.cast_le.mpr (ENat.toNat_le_toNat (hmap.trans hsub) hl2.1.ne)).trans hl2.2).trans_eq
      ?_
    have hbase : 3 * Bt * √(Ω.card : ℝ) / (r / 2) = (Γ / β) ^ (1 / α) := by
      rw [hprod]; dsimp [r, Γ]
      rw [Real.div_rpow hΓ.le hβ.1.le, Real.mul_rpow hA.le (by positivity),
        ← Real.rpow_mul hM_s.le, mul_one_div_cancel hα.ne', Real.rpow_one,
        Real.div_rpow hβ.1.le hA.le]; have := hA.ne'; have := hβ.1.ne'; field_simp; ring
    rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hΓ.le hβ.1.le),
      one_div_mul_eq_div]
  have hfun : ∀ β ∈ Set.Ioc 0 γ₀, √(Real.log ((Γ / β) ^ q)) = √q * √(Real.log (Γ / β)) :=
    fun β hβ ↦ by rw [Real.log_rpow (div_pos hΓ hβ.1), Real.sqrt_mul hq]
  obtain ⟨hint₀, hval₀⟩ := integral_sqrt_log_div_le hγ₀ hγΓ
  have hne' : 𝒢'.Nonempty := ⟨_, ⟨_, ⟨0, h0, rfl⟩, rfl⟩⟩
  have hdud := empiricalRademacherComplexity_le_dudley_zero hm z hne' hγ₀
    (by rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; refine empL2_le_of_pt z hγ₀.le fun i ↦ ?_
        simp only [Pi.add_apply, Pi.zero_apply, sub_zero, g₀, ← sub_eq_add_neg]
        exact (hφ _ _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
          (by simpa using (mem_strengthenedGtpClass_iff.mp hf).1 (π (z i))) hα.le) hA.le))
    (fun a b ha hab _ ↦ Real.rpow_le_rpow (div_nonneg hΓ.le (ha.trans_le hab).le)
      (div_le_div_of_nonneg_left hΓ.le ha hab) hq)
    (fun β hβ ↦ Real.one_le_rpow ((one_le_div hβ.1).mpr (hβ.2.le.trans hγΓ)) hq) hcov
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ₀.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ₀.le).mp (hint₀.const_mul _)).congr_fun
        (fun β hβ ↦ (hfun β hβ).symm) measurableSet_Ioc))
  rw [show (∫ β in (0 : ℝ)..γ₀, √(Real.log ((Γ / β) ^ q))) =
      √q * ∫ β in (0 : ℝ)..γ₀, √(Real.log (Γ / β)) by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hγ₀.le,
      intervalIntegral.integral_of_le hγ₀.le]; exact setIntegral_congr_fun measurableSet_Ioc hfun]
    at hdud
  have hbdd_𝒢 : ∃ C₀, ∀ g ∈ 𝒢, ∀ i : Fin m, |g (z i)| ≤ C₀ := by
    obtain ⟨C₀, hC₀⟩ := hbdd; refine ⟨C₀, ?_⟩; rintro _ ⟨f, hf, rfl⟩ i; exact hC₀ f hf i
  change ProbabilityTheory.empiricalRademacherComplexity 𝒢 z ≤ _
  rw [← ProbabilityTheory.empiricalRademacherComplexity_translate hbdd_𝒢 g₀]
  refine (hdud.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval₀
    (Real.sqrt_nonneg _)) (by positivity))).trans_eq ?_
  have hratio : Γ / γ₀ = (12 * (Ω.card : ℝ)) ^ α := by
    dsimp [Γ, γ₀, M_s]
    rw [mul_div_mul_left _ _ hA.ne', ← Real.div_rpow hM_s.le hB.le, mul_div_cancel_right₀ _ hB.ne']
  rw [hratio, Real.log_rpow (by positivity)]; dsimp [q, γ₀]
  rw [mul_left_comm √((Ω.card : ℝ) / α), ← Real.sqrt_mul hq, (by have := hα.ne'; field_simp :
    (Ω.card : ℝ) / α * (α * Real.log (12 * (Ω.card : ℝ)) + 1) =
      (Ω.card : ℝ) * (Real.log (12 * (Ω.card : ℝ)) + 1 / α))]; ring

/-- Empirical Rademacher complexity bound for $\tilde{\mathcal{F}}_\Omega^B$ ($B > 0$). -/
theorem empiricalRademacherComplexity_strengthenedGtpClass_le_covering {d m : ℕ} (hm : 0 < m)
    {Ω : Finset (Fin d → ℝ)} (hSymm : IsSymmetricSpectrum Ω) {B : ℝ} (hB : 0 < B)
    (x : Fin m → InputDomain d) :
    ProbabilityTheory.empiricalRademacherComplexity (strengthenedGtpClass Ω B) x ≤
      (12 * B / √(m : ℝ)) * √((Ω.card : ℝ) * (Real.log (12 * (Ω.card : ℝ)) + 1)) := by
  simpa using empRad_strengthened_holder hm hSymm hB x id (fun _ u ↦ u) one_pos one_pos
    (fun _ u₁ u₂ ↦ by simp) ⟨B, fun _ hf i ↦ (mem_strengthenedGtpClass_iff.mp hf).1 (x i)⟩

/-- General-spectrum empirical Rademacher bound for PQCs with $\|M\|_\infty \le B$ ($B > 0$). -/
theorem empiricalRademacherComplexity_pqcFunctionClass_general_spectrum {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N m : ℕ} (hm : 0 < m) (C : QuantumCircuitArchitecture Θ ι d N)
    (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ} (hB : 0 < B) (hMB : ‖M‖ ≤ B)
    {M_Ω : ℝ} (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω)
    (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (C.pqcFunctionClass Θset M) (sampleInputs S) ≤
      (12 * B / √(m : ℝ)) * √(M_Ω * (Real.log (12 * M_Ω) + 1)) :=
  (empiricalRademacherComplexity_subset_le
    (C.pqcFunctionClass_subset_strengthenedGtpClass Θset hM hMB) (sampleInputs S)
    ⟨B, fun _ hg i ↦ (mem_strengthenedGtpClass_iff.mp hg).1 (sampleInputs S i)⟩).trans
    ((empiricalRademacherComplexity_strengthenedGtpClass_le_covering hm
      C.isSymmetricSpectrum_accessibleFreqs hB (sampleInputs S)).trans
      (mul_le_mul_of_nonneg_left (sqrt_card_log_add_mono
        (Nat.one_le_cast.mpr C.one_le_card_accessibleFreqs) hcard zero_le_one) (by positivity)))

/-! ### 3. Master PQC Generalization and Sample Complexity Bounds -/

private lemma pac_sample_complexity {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] (hm_pos : 0 < m) {ℓ : ℝ → ℝ → ℝ}
    {ℱ : Set (𝒳 → ℝ)} {δ ε c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgen : 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → 𝒳 × ℝ |
      ∀ f ∈ ℱ, generalizationGap P S ℓ f ≤
        K / √(m : ℝ) + 3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))})
    (hm : (2 * K ^ 2 + 9 * c ^ 2 * Real.log (2 / δ)) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S : Fin m → 𝒳 × ℝ | ∀ f ∈ ℱ, generalizationGap P S ℓ f ≤ ε} := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith [hδ.2]))
  let A₂ := 3 * c * √(Real.log (2 / δ) / 2)
  have hsq : (K + A₂) ^ 2 ≤ (ε * √(m : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm_real.le, mul_comm (ε ^ 2)]
    exact (by nlinarith [sq_nonneg (K - A₂)] : (K + A₂) ^ 2 ≤ 2 * K ^ 2 + 2 * A₂ ^ 2).trans
      ((by dsimp [A₂]; rw [mul_pow (3 * c), Real.sq_sqrt (div_nonneg hlog zero_le_two)]; ring :
        2 * K ^ 2 + 2 * A₂ ^ 2 = 2 * K ^ 2 + 9 * c ^ 2 * Real.log (2 / δ)).trans_le
        ((div_le_iff₀ (sq_pos_of_pos hε)).mp hm))
  have hsum : K / √(m : ℝ) + 3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ))) = (K + A₂) / √(m : ℝ) := by
    dsimp [A₂]; rw [show Real.log (2 / δ) / (2 * (m : ℝ)) = (Real.log (2 / δ) / 2) / (m : ℝ) by
      ring, Real.sqrt_div (div_nonneg hlog zero_le_two)]; ring
  exact hgen.trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦ (hS f hf).trans
    (hsum ▸ (div_le_iff₀ (Real.sqrt_pos.mpr hm_real)).mpr
      ((Real.sqrt_sq (add_nonneg hK (by dsimp [A₂]; positivity))).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))))))

/-- Master Rademacher generalization bound for an integer-spectrum PQC class (any Hermitian $M$). -/
theorem pqc_generalization_bound_rademacher_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P]
    (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs)
    {M_Ω : ℝ} (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * √(M_Ω * Real.log M_Ω)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hL := hℓ.lipschitz_nonneg; have hHalf := C.isHalfSpectrum_lexPosFreqs_accessibleFreqs
  have h1 : (1 : ℝ) ≤ C.strategy.accessibleFreqs.card :=
    Nat.one_le_cast.mpr C.one_le_card_accessibleFreqs
  have hgtp := rademacher_generalization_bound_lpBoundedGtpClass P hm hδ hℓ.bound_nonneg hL
    (by positivity : 0 ≤ 2 * ‖M‖) (p := 2) (by norm_num) hℓ hHalf
  rw [lpBoundedGtpClass_two, ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at hgtp
  refine hgtp.trans (MeasureTheory.measureReal_mono fun S hS f hf ↦ (hS f
    (C.pqcFunctionClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum Θset hM le_rfl hHalf hInt
      hf)).trans ?_)
  have hrew : √(C.strategy.accessibleFreqs.card : ℝ) *
      √(2 * Real.log C.strategy.accessibleFreqs.card) =
      √(2 : ℝ) * √((C.strategy.accessibleFreqs.card : ℝ) *
        Real.log C.strategy.accessibleFreqs.card) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  linarith [(by rw [mul_assoc (2 : ℝ) √(C.strategy.accessibleFreqs.card : ℝ), hrew]; ring :
      2 * L * ((2 * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(C.strategy.accessibleFreqs.card : ℝ) *
        √(2 * Real.log C.strategy.accessibleFreqs.card))) =
      (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) *
        √((C.strategy.accessibleFreqs.card : ℝ) *
          Real.log C.strategy.accessibleFreqs.card))).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul hcard (Real.log_le_log (by linarith) hcard) (Real.log_nonneg h1) (by linarith)))
      (by positivity))) (by positivity))]

/-- Sharp log-free Euclidean Rademacher generalization bound for an integer-spectrum PQC class. -/
theorem pqc_generalization_bound_rademacher_sqrt_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P]
    (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs)
    {M_Ω : ℝ} (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        4 * L * ‖M‖ * √(M_Ω / (2 * (m : ℝ))) + 3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hL := hℓ.lipschitz_nonneg; have hHalf := C.isHalfSpectrum_lexPosFreqs_accessibleFreqs
  refine (rademacher_generalization_bound_gtp_sqrt P hm hδ hℓ.bound_nonneg hL
    (by positivity : 0 ≤ 2 * ‖M‖) hℓ hHalf).trans (MeasureTheory.measureReal_mono fun S hS f hf ↦
      (hS f (C.pqcFunctionClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum Θset hM le_rfl hHalf
        hInt hf)).trans ?_)
  linarith [(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right hcard (by positivity : 0 ≤ 2 * (m : ℝ))))
    (by positivity : 0 ≤ 2 * ‖M‖)) (by positivity : 0 ≤ 2 * L)).trans_eq
    (by ring : 2 * L * (2 * ‖M‖ * √(M_Ω / (2 * (m : ℝ)))) = 4 * L * ‖M‖ * √(M_Ω / (2 * (m : ℝ))))]

/-- Sample complexity bound for an integer-spectrum PQC class from the Rademacher bound. -/
theorem pqc_sample_complexity_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm_pos : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs)
    {M_Ω : ℝ} (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω)
    (hm : (32 * L ^ 2 * ‖M‖ ^ 2 * (1 + 2 * √(2 : ℝ) * √(M_Ω * Real.log M_Ω)) ^ 2 +
        9 * c ^ 2 * Real.log (2 / δ)) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤ ε} :=
  have hL := hℓ.lipschitz_nonneg
  pac_sample_complexity P hm_pos hℓ.bound_nonneg
    (K := 4 * L * ‖M‖ * (1 + 2 * √(2 : ℝ) * √(M_Ω * Real.log M_Ω))) (by positivity) hε hδ
    ((pqc_generalization_bound_rademacher_of_isIntegerSpectrum P hm_pos hδ hℓ C Θset hM hInt
      hcard).trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦ (hS f hf).trans_eq (by ring)))
    (by convert hm using 2; ring)

/-- Sharp log-free Euclidean sample complexity bound for an integer-spectrum PQC class. -/
theorem pqc_sample_complexity_sqrt_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm_pos : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs)
    {M_Ω : ℝ} (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω)
    (hm : (16 * L ^ 2 * ‖M‖ ^ 2 * M_Ω + 9 * c ^ 2 * Real.log (2 / δ)) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤ ε} := by
  have hL := hℓ.lipschitz_nonneg; have hM_nn : 0 ≤ M_Ω := (Nat.cast_nonneg _).trans hcard
  refine pac_sample_complexity P hm_pos hℓ.bound_nonneg (K := 4 * L * ‖M‖ * √(M_Ω / 2))
    (by positivity) hε hδ ((pqc_generalization_bound_rademacher_sqrt_of_isIntegerSpectrum P hm_pos
      hδ hℓ C Θset hM hInt hcard).trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦
        (hS f hf).trans_eq (by rw [show M_Ω / (2 * (m : ℝ)) = (M_Ω / 2) / (m : ℝ) by ring,
          Real.sqrt_div (div_nonneg hM_nn zero_le_two)]; ring)))
    (by convert hm using 2; rw [mul_pow (4 * L * ‖M‖), Real.sq_sqrt (div_nonneg hM_nn zero_le_two)]
        ring)

/-- Covering-number generalization bound for an integer-spectrum PQC class
($\|M\|_\infty \le B$). -/
theorem pqc_generalization_bound_covering_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P]
    (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ} (hB : 0 < B) (hMB : ‖M‖ ≤ B)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * B / √(m : ℝ)) * √(M_Ω * (Real.log (12 * √M_Ω) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hL := hℓ.lipschitz_nonneg; have hHalf := C.isHalfSpectrum_lexPosFreqs_accessibleFreqs
  have h1 : (1 : ℝ) ≤ C.strategy.accessibleFreqs.card :=
    Nat.one_le_cast.mpr C.one_le_card_accessibleFreqs
  refine (covering_generalization_bound_gtp hm hHalf hB (by positivity : 0 < 2 * B)
    (supBoundedGtpClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum hHalf hInt hB.le) hℓ
    hδ.1 hδ.2.le P).trans (MeasureTheory.measureReal_mono fun S hS f hf ↦
      (hS f (C.pqcFunctionClass_subset_supBoundedGtpClass Θset hM hMB hf)).trans ?_)
  have hs1 : 1 ≤ √(C.strategy.accessibleFreqs.card : ℝ) := Real.one_le_sqrt.mpr h1
  rw [show 6 * (2 * B) * √(C.strategy.accessibleFreqs.card : ℝ) / B =
      12 * √(C.strategy.accessibleFreqs.card : ℝ) by have := hB.ne'; field_simp; ring]
  have hlog_nn : 0 ≤ Real.log (12 * √(C.strategy.accessibleFreqs.card : ℝ)) + 1 := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 12 * √C.strategy.accessibleFreqs.card)]
  have hlog_le : Real.log (12 * √(C.strategy.accessibleFreqs.card : ℝ)) ≤ Real.log (12 * √M_Ω) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard)
      (by norm_num))
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hcard
    (add_le_add hlog_le le_rfl) hlog_nn (by linarith)))
    (by positivity : 0 ≤ 24 * L * B / √(m : ℝ))]

/-- Specialization of `pqc_generalization_bound_covering_of_isIntegerSpectrum` at
$B = \|M\|_\infty$. -/
theorem pqc_generalization_bound_covering_opNorm_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P]
    (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hM_pos : 0 < ‖M‖)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * √(M_Ω * (Real.log (12 * √M_Ω) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} :=
  pqc_generalization_bound_covering_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hM_pos le_rfl hInt
    hcard

private lemma pac_strengthened_of_empRad_le {d m : ℕ} (hm : 0 < m)
    {Ω : Finset (Fin d → ℝ)} (hSymm : IsSymmetricSpectrum Ω) (B : ℝ) {ℓ : ℝ → ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hmeas_ℓ : Measurable (Function.uncurry ℓ)) (hcont_ℓ : ∀ y, Continuous (ℓ y))
    (hbdd_ℓ : ∀ y z, ℓ y z ∈ Set.Icc 0 c) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] {K : ℝ}
    (hK : ∀ S : Fin m → InputDomain d × ℝ,
      2 * ProbabilityTheory.empiricalRademacherComplexity
        (lossClass ℓ (strengthenedGtpClass Ω B)) S ≤ K) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ strengthenedGtpClass Ω B,
        generalizationGap P S ℓ f ≤ K + 3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  let Ωpos := lexPosFreqs Ω; have hHalf := hSymm.isHalfSpectrum_lexPosFreqs
  let Θp := ℝ × (↥Ωpos → ℝ) × (↥Ωpos → ℝ)
  let eval : Θp → InputDomain d → ℝ := fun θ x ↦ θ.1 / 2 + ∑ ω : ↥Ωpos,
    (θ.2.1 ω * Real.cos (freqDot ω.1 x.1) + θ.2.2 ω * Real.sin (freqDot ω.1 x.1))
  let Φ : Θp → (InputDomain d × ℝ) → ℝ := fun θ z ↦ ℓ z.2 (eval θ z.1)
  have himg : Φ '' {θ | eval θ ∈ strengthenedGtpClass Ω B} =
      lossClass ℓ (strengthenedGtpClass Ω B) := by
    ext g; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_lossClass_iff, Φ]
    refine ⟨by rintro ⟨θ, hθ, rfl⟩; exact ⟨eval θ, hθ, rfl⟩, fun ⟨f, hf, hfg⟩ ↦ ?_⟩
    obtain ⟨_, a₀, a, b, hfEq⟩ := (mem_supBoundedGtpClass_iff_realGtp hHalf).mp
      (strengthenedGtpClass_subset_supBoundedGtpClass Ω B hf)
    let θ : Θp := (a₀, (fun ω ↦ a ω.1, fun ω ↦ b ω.1))
    have hθEq : eval θ = f := funext fun x ↦ by
      rw [hfEq x, realGtp_apply]; dsimp only [eval, θ]; rw [← Finset.sum_coe_sort Ωpos]
    exact ⟨θ, hθEq.symm ▸ hf, by rw [hθEq, hfg]⟩
  have hsep : ProbabilityTheory.HasCountablePointwiseDense
      (lossClass ℓ (strengthenedGtpClass Ω B)) := by
    rw [← himg]; refine ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous _ Φ
      fun z ↦ (hcont_ℓ z.2).comp ((continuous_fst.div_const 2).add ?_)
    rw [show (fun θ : Θp ↦ ∑ ω : ↥Ωpos, (θ.2.1 ω * Real.cos (freqDot ω.1 z.1.1) +
        θ.2.2 ω * Real.sin (freqDot ω.1 z.1.1))) = ∑ ω : ↥Ωpos, fun θ : Θp ↦
        θ.2.1 ω * Real.cos (freqDot ω.1 z.1.1) + θ.2.2 ω * Real.sin (freqDot ω.1 z.1.1) from
      funext fun _ ↦ by simp]
    exact Finset.sum_induction _ (fun f : Θp → ℝ ↦ Continuous f) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      continuous_zero fun ω _ ↦
        (((continuous_apply ω).comp (continuous_fst.comp continuous_snd)).mul continuous_const).add
          (((continuous_apply ω).comp (continuous_snd.comp continuous_snd)).mul continuous_const)
  have hmeas : ∀ g ∈ lossClass ℓ (strengthenedGtpClass Ω B), Measurable g := fun _ hg ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg
    obtain ⟨_, a₀, a, b, hfEq⟩ := (mem_supBoundedGtpClass_iff_realGtp hHalf).mp
      (strengthenedGtpClass_subset_supBoundedGtpClass Ω B hf)
    have hcoe : (realGtpBoundedContinuous Ωpos a₀ a b : InputDomain d → ℝ) = f :=
      funext fun x ↦ by dsimp [Ωpos]; simp [hfEq x]
    exact hmeas_ℓ.comp (measurable_snd.prodMk
      ((hcoe ▸ (realGtpBoundedContinuous Ωpos a₀ a b).continuous).measurable.comp measurable_fst))
  have hpac := open ProbabilityTheory in
    measureReal_forall_integral_sub_empiricalExpectation_le_empiricalRademacher_ge
      P hm hsep hmeas hc
      (fun _ hg z ↦ let ⟨f, _, h⟩ := mem_lossClass_iff.mp hg; h ▸ hbdd_ℓ z.2 (f z.1)) hδ₀ hδ₁
  exact hpac.trans (MeasureTheory.measureReal_mono fun S hS f hf ↦ by
    rw [generalizationGap_def, trueRisk_apply, empiricalRisk_def]
    linarith [hS (fun z ↦ ℓ z.2 (f z.1)) (lossFunction_mem_lossClass ℓ hf), hK S])

/-- Covering-number generalization bound for $\tilde{\mathcal{F}}_\Omega^B$ ($B > 0$). -/
theorem covering_generalization_bound_strengthenedGtpClass {d m : ℕ} (hm : 0 < m)
    {Ω : Finset (Fin d → ℝ)} (hSymm : IsSymmetricSpectrum Ω) {B : ℝ} (hB : 0 < B)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ strengthenedGtpClass Ω B, generalizationGap P S ℓ f ≤
        (24 * L * B / √(m : ℝ)) * √((Ω.card : ℝ) * (Real.log (12 * (Ω.card : ℝ)) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hL := hℓ.lipschitz_nonneg
  refine pac_strengthened_of_empRad_le hm hSymm B hℓ.bound_nonneg hℓ.measurable (fun y ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun z₁ z₂ ↦ by
      rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq]
      exact hℓ.abs_sub_le y z₁ z₂).continuous)
    (fun y z ↦ ⟨hℓ.nonneg y z, hℓ.le_bound y z⟩) hδ₀ hδ₁ P fun S ↦ ?_
  have htal := empiricalRademacherComplexity_lossClass_le (ℱ := strengthenedGtpClass Ω B) S
    ⟨B, fun f hf i ↦ (mem_strengthenedGtpClass_iff.mp hf).1 (sampleInputs S i)⟩ hL ℓ hℓ.abs_sub_le
  exact (mul_le_mul_of_nonneg_left (htal.trans (mul_le_mul_of_nonneg_left
    (empiricalRademacherComplexity_strengthenedGtpClass_le_covering hm hSymm hB (sampleInputs S))
    hL)) zero_le_two).trans_eq (by ring)

/-- Conditional general-spectrum PQC bound assuming inclusion in $\tilde{\mathcal{F}}_\Omega^B$. -/
theorem pqc_generalization_bound_of_strengthenedInclusion {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ) {M : Matrix ι ι ℂ} {B : ℝ} (hB : 0 < B)
    (hInc : C.pqcFunctionClass Θset M ⊆ strengthenedGtpClass C.strategy.accessibleFreqs B)
    {M_Ω : ℝ} (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * B / √(m : ℝ)) * √(M_Ω * (Real.log (12 * M_Ω) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hL := hℓ.lipschitz_nonneg
  refine (covering_generalization_bound_strengthenedGtpClass hm
    C.isSymmetricSpectrum_accessibleFreqs hB hℓ hδ.1 hδ.2.le P).trans
    (MeasureTheory.measureReal_mono fun S hS f hf ↦ (hS f (hInc hf)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left (sqrt_card_log_add_mono
    (Nat.one_le_cast.mpr C.one_le_card_accessibleFreqs) hcard zero_le_one)
    (by positivity : 0 ≤ 24 * L * B / √(m : ℝ))]

/-- Unconditional general-spectrum PQC bound for any Hermitian $M$ ($\|M\|_\infty \le B$). -/
theorem pqc_generalization_bound_general_spectrum {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {B : ℝ} (hB : 0 < B) (hMB : ‖M‖ ≤ B) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * B / √(m : ℝ)) * √(M_Ω * (Real.log (12 * M_Ω) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} :=
  pqc_generalization_bound_of_strengthenedInclusion P hm hδ hℓ C Θset hB
    (C.pqcFunctionClass_subset_strengthenedGtpClass Θset hM hMB) hcard

/-- Unconditional general-spectrum PQC bound at $B = \|M\|_\infty$ ($\|M\|_\infty > 0$). -/
theorem pqc_generalization_bound_general_spectrum_opNorm {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hM_pos : 0 < ‖M‖) {M_Ω : ℝ} (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * √(M_Ω * (Real.log (12 * M_Ω) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} :=
  pqc_generalization_bound_general_spectrum P hm hδ hℓ C Θset hM hM_pos le_rfl hcard

/-- Unconditional sample complexity bound for general-spectrum PQCs ($\|M\|_\infty \le B$). -/
theorem pqc_sample_complexity_general_spectrum {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm_pos : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ} (hB : 0 < B) (hMB : ‖M‖ ≤ B) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω)
    (hm : (1152 * B ^ 2 * L ^ 2 * M_Ω * (Real.log (12 * M_Ω) + 1) +
        9 * c ^ 2 * Real.log (2 / δ)) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤ ε} := by
  have hL := hℓ.lipschitz_nonneg
  have h1 : (1 : ℝ) ≤ M_Ω := (Nat.one_le_cast.mpr C.one_le_card_accessibleFreqs).trans hcard
  refine pac_sample_complexity P hm_pos hℓ.bound_nonneg
    (K := 24 * L * B * √(M_Ω * (Real.log (12 * M_Ω) + 1))) (by positivity) hε hδ
    ((pqc_generalization_bound_general_spectrum P hm_pos hδ hℓ C Θset hM hB hMB hcard).trans
      (MeasureTheory.measureReal_mono fun _ hS f hf ↦ (hS f hf).trans_eq (by ring)))
    (by convert hm using 2; rw [mul_pow (24 * L * B), Real.sq_sqrt (mul_nonneg (by linarith)
      (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 12 * M_Ω)]))]; ring)

/-- High-probability generalization bound for $\tilde{\mathcal{F}}_\Omega^B$ under
$\alpha$-Hölder loss. -/
theorem holder_covering_generalization_bound_strengthenedGtpClass {d m : ℕ} (hm : 0 < m)
    {Ω : Finset (Fin d → ℝ)} (hSymm : IsSymmetricSpectrum Ω) {B : ℝ} (hB : 0 < B)
    {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hA : 0 < A) (hα : 0 < α) (hℓ : IsBoundedHolderLoss ℓ c A α)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (P : Measure (InputDomain d × ℝ))
    [IsProbabilityMeasure P] :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ strengthenedGtpClass Ω B, generalizationGap P S ℓ f ≤
        (24 * A * B ^ α / √(m : ℝ)) * √((Ω.card : ℝ) * (Real.log (12 * (Ω.card : ℝ)) + 1 / α)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hc : 0 ≤ c := (hℓ.nonneg 0 0).trans (hℓ.le_bound 0 0)
  refine pac_strengthened_of_empRad_le hm hSymm B hc hℓ.measurable
    (fun y ↦ continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨(ε / A) ^ (1 / α), Real.rpow_pos_of_pos (div_pos hε hA) _, fun z hz ↦
        (hℓ.abs_sub_le y z z₀).trans_lt ((mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _)
          (Real.dist_eq z z₀ ▸ hz) hα) hA).trans_eq (by rw [← Real.rpow_mul (div_nonneg hε.le
            hA.le), one_div_mul_cancel hα.ne', Real.rpow_one, mul_div_cancel₀ ε hA.ne']))⟩)
    (fun y z ↦ ⟨hℓ.nonneg y z, hℓ.le_bound y z⟩) hδ₀ hδ₁ P fun S ↦ ?_
  rw [lossClass_def]
  exact (mul_le_mul_of_nonneg_left (empRad_strengthened_holder hm hSymm hB S Prod.fst
    (fun p u ↦ ℓ p.2 u) hA hα (fun p u₁ u₂ ↦ hℓ.abs_sub_le p.2 u₁ u₂)
    ⟨c, fun f _ i ↦ abs_le.mpr ⟨by linarith [hℓ.nonneg (S i).2 (f (S i).1), hc],
      hℓ.le_bound (S i).2 (f (S i).1)⟩⟩) zero_le_two).trans_eq (by ring)

/-- Unconditional Hölder-loss generalization bound for general-spectrum PQCs. -/
theorem pqc_holder_generalization_bound_general_spectrum {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c A α : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hℓ : IsBoundedHolderLoss ℓ c A α) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ} (hB : 0 < B) (hMB : ‖M‖ ≤ B) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * A * B ^ α / √(m : ℝ)) * √(M_Ω * (Real.log (12 * M_Ω) + 1 / α)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hBα : 0 < B ^ α := Real.rpow_pos_of_pos hB α
  refine (holder_covering_generalization_bound_strengthenedGtpClass hm
    C.isSymmetricSpectrum_accessibleFreqs hB hA hα hℓ hδ.1 hδ.2.le P).trans
    (MeasureTheory.measureReal_mono fun S hS f hf ↦ (hS f
      (C.pqcFunctionClass_subset_strengthenedGtpClass Θset hM hMB hf)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left (sqrt_card_log_add_mono
    (Nat.one_le_cast.mpr C.one_le_card_accessibleFreqs) hcard (one_div_nonneg.mpr hα.le))
    (by positivity : 0 ≤ 24 * A * B ^ α / √(m : ℝ))]

/-! ### 4. Encoding-Dependent PQC Generalization Bounds (Pauli, Repeated, $\kappa$-Local) -/

/-- Unconditional general-spectrum PQC generalization bound for any Hermitian observable $M$
(covering both $\|M\|_\infty > 0$ and $M = 0$). -/
theorem pqc_generalization_bound_general_spectrum_of_isHermitian {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P]
    (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {M_Ω : ℝ}
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ M_Ω) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * √(M_Ω * (Real.log (12 * M_Ω) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  rcases eq_or_lt_of_le (norm_nonneg M) with hM0 | hMpos
  · have hrad := rademacher_generalization_bound_gtp_sqrt P hm hδ hℓ.bound_nonneg
      hℓ.lipschitz_nonneg le_rfl hℓ C.isHalfSpectrum_lexPosFreqs_accessibleFreqs
    refine hrad.trans (MeasureTheory.measureReal_mono fun S hS f hf ↦ ?_)
    obtain ⟨θ, _, rfl⟩ := C.mem_pqcFunctionClass_iff.mp hf
    have hf0 : C.pqcEval M θ ∈ l2BoundedGtpClass (lexPosFreqs C.strategy.accessibleFreqs) 0 := by
      refine mem_l2BoundedGtpClass_iff.mpr ⟨0, fun _ ↦ 0, fun _ ↦ 0, by simp, fun x ↦ ?_⟩
      simpa using abs_eq_zero.mp (le_antisymm
        ((C.abs_pqcEval_le_opNorm M θ x).trans hM0.symm.le) (abs_nonneg _))
    simpa [← hM0] using hS (C.pqcEval M θ) hf0
  · exact pqc_generalization_bound_general_spectrum_opNorm P hm hδ hℓ C Θset hM hMpos hcard

private lemma sqrt_pow_div_eq {A : ℝ} (hA : 0 ≤ A) (d m : ℕ) :
    √(A ^ d / (2 * (m : ℝ))) = A ^ ((d : ℝ) / 2) / √(2 * (m : ℝ)) := by
  rw [Real.sqrt_div (pow_nonneg hA d), ← Real.rpow_natCast A d, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hA, mul_one_div]

private lemma sqrt_pow_mul_log_pow {A : ℝ} (hA : 0 < A) (d : ℕ) :
    √(A ^ d * Real.log (A ^ d)) = A ^ ((d : ℝ) / 2) * √((d : ℝ) * Real.log A) := by
  rw [Real.sqrt_mul (pow_nonneg hA.le d), ← Real.rpow_natCast A d, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hA.le, mul_one_div, Real.rpow_natCast, Real.log_pow]

private lemma sqrt_pow_mul_log_twelve_add_one {A : ℝ} (hA : 0 < A) (d : ℕ) :
    √(A ^ d * (Real.log (12 * A ^ d) + 1)) =
      A ^ ((d : ℝ) / 2) * √(Real.log 12 + (d : ℝ) * Real.log A + 1) := by
  rw [Real.sqrt_mul (pow_nonneg hA.le d), ← Real.rpow_natCast A d, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hA.le, mul_one_div, Real.rpow_natCast,
    Real.log_mul (by norm_num) (pow_pos hA d).ne', Real.log_pow]

private lemma rademacher_pow_div_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d N m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs)
    {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx : 0 < x)
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ (c₀ * x) ^ d) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * c₀ ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) *
            √((d : ℝ) * Real.log (c₀ * x))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hbase := pqc_generalization_bound_rademacher_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt
    hcard
  have heq : √((c₀ * x) ^ d * Real.log ((c₀ * x) ^ d)) =
      c₀ ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) * √((d : ℝ) * Real.log (c₀ * x)) := by
    rw [sqrt_pow_mul_log_pow (mul_pos hc₀ hx) d, Real.mul_rpow hc₀.le hx.le]
  exact hbase.trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦
    (hS f hf).trans_eq (by rw [heq]; ring))

private lemma general_spectrum_pow_div {Θ ι : Type*} [Fintype ι] [DecidableEq ι] {d N m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ) {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx : 0 < x)
    (hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ (c₀ * x) ^ d) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * (c₀ ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) *
            √(Real.log 12 + (d : ℝ) * Real.log (c₀ * x) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hbase := pqc_generalization_bound_general_spectrum_of_isHermitian P hm hδ hℓ C Θset hM hcard
  have heq : √((c₀ * x) ^ d * (Real.log (12 * (c₀ * x) ^ d) + 1)) =
      c₀ ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) *
        √(Real.log 12 + (d : ℝ) * Real.log (c₀ * x) + 1) := by
    rw [sqrt_pow_mul_log_twelve_add_one (mul_pos hc₀ hx) d, Real.mul_rpow hc₀.le hx.le]
  exact hbase.trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦
    (hS f hf).trans_eq (by rw [heq]))

/-- Sharp log-free generalization bound for Pauli-tensor data-encoding PQCs (`IsPauli`), valid
for all gate counts $N \in \mathbb{N}$ and input dimensions $d > 0$. -/
theorem pqc_generalization_bound_pauli_sqrt {Θ : Type*} {n d N m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N)
    (Θset : Set Θ) {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hPauli : C.strategy.IsPauli) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(2 * (m : ℝ))) * (2 * (N : ℝ) / (d : ℝ) + 1) ^ ((d : ℝ) / 2) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hInt := C.strategy.isIntegerSpectrum_of_isPauli hPauli
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ (2 * (N : ℝ) / (d : ℝ) + 1) ^ d := by
    have h := C.strategy.card_accessibleFreqs_le_of_isPauli hd hPauli
    rwa [C.totalGateCount_strategy] at h
  refine (pqc_generalization_bound_rademacher_sqrt_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt
    hcard).trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦ (hS f hf).trans_eq ?_)
  rw [sqrt_pow_div_eq (by positivity) d m]; ring

/-- Explicit Pauli-encoding generalization bound scaling as $(N / d)^{d / 2}$ when $0 < d \le N$
(part (a) of the PQC encoding-dependent generalization corollary). -/
theorem pqc_generalization_bound_pauli {Θ : Type*} {n d N m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    (hdN : d ≤ N) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N)
    (Θset : Set Θ) {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hPauli : C.strategy.IsPauli) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * (3 : ℝ) ^ ((d : ℝ) / 2) *
            ((N : ℝ) / (d : ℝ)) ^ ((d : ℝ) / 2) * √((d : ℝ) * Real.log (3 * (N : ℝ) / (d : ℝ)))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hInt := C.strategy.isIntegerSpectrum_of_isPauli hPauli
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ (3 * ((N : ℝ) / (d : ℝ))) ^ d := by
    rw [mul_div_assoc']
    have h := C.strategy.card_accessibleFreqs_le_three_mul_div_pow_of_isPauli hd hPauli
      (C.totalGateCount_strategy.symm ▸ hdN)
    rwa [C.totalGateCount_strategy] at h
  have hx : 0 < (N : ℝ) / (d : ℝ) :=
    div_pos (Nat.cast_pos.mpr (hd.trans_le hdN)) (Nat.cast_pos.mpr hd)
  simpa [mul_div_assoc'] using
    rademacher_pow_div_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt (by norm_num) hx hcard

/-- Integer-spectrum generalization bound for repeated single-Hamiltonian encodings with at most
$2T + 1$ accessible differences per gate when $0 < d \le N$ (part (b) of the PQC corollary). -/
theorem pqc_generalization_bound_repeatedFreq_of_isIntegerSpectrum {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N T m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P]
    (hT : 0 < T) (hd : 0 < d) (hm : 0 < m) (hdN : d ≤ N) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) (hRep : C.strategy.IsRepeatedFreq T) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) *
            (1 + (T : ℝ) * (3 : ℝ) ^ T) ^ ((d : ℝ) / 2) *
            ((N : ℝ) ^ (2 * T - 1) / (d : ℝ)) ^ ((d : ℝ) / 2) *
            √((d : ℝ) * Real.log ((1 + (T : ℝ) * (3 : ℝ) ^ T) *
              (N : ℝ) ^ (2 * T - 1) / (d : ℝ)))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have := C.nonempty_index
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤
      ((1 + (T : ℝ) * (3 : ℝ) ^ T) * ((N : ℝ) ^ (2 * T - 1) / (d : ℝ))) ^ d := by
    rw [mul_div_assoc']
    have h := C.strategy.card_accessibleFreqs_le_mul_pow_div_of_isRepeatedFreq hT hd hRep
      (C.totalGateCount_strategy.symm ▸ hdN)
    rwa [C.totalGateCount_strategy] at h
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdN)
  have hx : 0 < (N : ℝ) ^ (2 * T - 1) / (d : ℝ) := div_pos (pow_pos hN _) (Nat.cast_pos.mpr hd)
  simpa [mul_div_assoc'] using
    rademacher_pow_div_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt (by positivity) hx hcard

/-- Unconditional general-spectrum (non-integer) generalization bound for repeated
single-Hamiltonian encodings with at most $2T + 1$ differences per gate when $0 < d \le N$. -/
theorem pqc_generalization_bound_repeatedFreq_general_spectrum {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d N T m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P]
    (hT : 0 < T) (hd : 0 < d) (hm : 0 < m) (hdN : d ≤ N) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ ι d N) (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hRep : C.strategy.IsRepeatedFreq T) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * ((1 + (T : ℝ) * (3 : ℝ) ^ T) ^ ((d : ℝ) / 2) *
            ((N : ℝ) ^ (2 * T - 1) / (d : ℝ)) ^ ((d : ℝ) / 2) *
            √(Real.log 12 + (d : ℝ) * Real.log ((1 + (T : ℝ) * (3 : ℝ) ^ T) *
              (N : ℝ) ^ (2 * T - 1) / (d : ℝ)) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have := C.nonempty_index
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤
      ((1 + (T : ℝ) * (3 : ℝ) ^ T) * ((N : ℝ) ^ (2 * T - 1) / (d : ℝ))) ^ d := by
    rw [mul_div_assoc']
    have h := C.strategy.card_accessibleFreqs_le_mul_pow_div_of_isRepeatedFreq hT hd hRep
      (C.totalGateCount_strategy.symm ▸ hdN)
    rwa [C.totalGateCount_strategy] at h
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdN)
  have hx : 0 < (N : ℝ) ^ (2 * T - 1) / (d : ℝ) := div_pos (pow_pos hN _) (Nat.cast_pos.mpr hd)
  simpa [mul_div_assoc'] using
    general_spectrum_pow_div P hm hδ hℓ C Θset hM (by positivity) hx hcard

/-- Integer-spectrum generalization bound for repeated single $\kappa$-local encodings scaling as
$(N^{2^{\kappa+1} - 1} / d)^{d / 2}$ when $0 < d \le N$ (part (c) of the PQC corollary). -/
theorem pqc_generalization_bound_repeatedKappaLocal_of_isIntegerSpectrum {Θ : Type*} {n d N κ m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    (hdN : d ≤ N) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N)
    (Θset : Set Θ) {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs)
    (hRep : C.strategy.IsRepeatedKappaLocal κ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) *
            (1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1)) ^ ((d : ℝ) / 2) *
            ((N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ)) ^ ((d : ℝ) / 2) *
            √((d : ℝ) * Real.log ((1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1)) *
              (N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ)))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤
      ((1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1)) * ((N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ))) ^ d := by
    rw [mul_div_assoc']
    have h := C.strategy.card_accessibleFreqs_le_mul_pow_div_of_isRepeatedKappaLocal hd hRep
      (C.totalGateCount_strategy.symm ▸ hdN)
    rwa [C.totalGateCount_strategy] at h
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdN)
  have hx : 0 < (N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ) :=
    div_pos (pow_pos hN _) (Nat.cast_pos.mpr hd)
  simpa [mul_div_assoc'] using
    rademacher_pow_div_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt (by positivity) hx hcard

/-- Unconditional general-spectrum (non-integer) generalization bound for repeated single
$\kappa$-local encodings scaling as $(N^{2^{\kappa+1} - 1} / d)^{d / 2}$ when $0 < d \le N$. -/
theorem pqc_generalization_bound_repeatedKappaLocal_general_spectrum {Θ : Type*} {n d N κ m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    (hdN : d ≤ N) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N)
    (Θset : Set Θ) {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hRep : C.strategy.IsRepeatedKappaLocal κ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * ((1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1)) ^ ((d : ℝ) / 2) *
            ((N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ)) ^ ((d : ℝ) / 2) *
            √(Real.log 12 + (d : ℝ) * Real.log ((1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1)) *
              (N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ)) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤
      ((1 + (3 : ℝ) ^ (2 ^ (κ + 1) - 1)) * ((N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ))) ^ d := by
    rw [mul_div_assoc']
    have h := C.strategy.card_accessibleFreqs_le_mul_pow_div_of_isRepeatedKappaLocal hd hRep
      (C.totalGateCount_strategy.symm ▸ hdN)
    rwa [C.totalGateCount_strategy] at h
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdN)
  have hx : 0 < (N : ℝ) ^ (2 ^ (κ + 1) - 1) / (d : ℝ) :=
    div_pos (pow_pos hN _) (Nat.cast_pos.mpr hd)
  simpa [mul_div_assoc'] using
    general_spectrum_pow_div P hm hδ hℓ C Θset hM (by positivity) hx hcard

/-- Sharpened integer-spectrum generalization bound for repeated single $\kappa$-local encodings
($0 < \kappa$, $0 < d \le N$) with exponent $2^\kappa - 1$. -/
theorem pqc_generalization_bound_repeatedKappaLocal_sharp_of_isIntegerSpectrum {Θ : Type*}
    {n d N κ m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hκ : 0 < κ)
    (hd : 0 < d) (hm : 0 < m) (hdN : d ≤ N) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N) (Θset : Set Θ)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs)
    (hRep : C.strategy.IsRepeatedKappaLocal κ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) *
            (1 + (3 : ℝ) ^ (2 ^ κ - 1)) ^ ((d : ℝ) / 2) *
            ((N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ)) ^ ((d : ℝ) / 2) *
            √((d : ℝ) * Real.log ((1 + (3 : ℝ) ^ (2 ^ κ - 1)) *
              (N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ)))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤
      ((1 + (3 : ℝ) ^ (2 ^ κ - 1)) * ((N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ))) ^ d := by
    rw [mul_div_assoc']
    have h := C.strategy.card_accessibleFreqs_le_sharp_mul_pow_div_of_isRepeatedKappaLocal
      hκ hd hRep (C.totalGateCount_strategy.symm ▸ hdN)
    rwa [C.totalGateCount_strategy] at h
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdN)
  have hx : 0 < (N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ) := div_pos (pow_pos hN _) (Nat.cast_pos.mpr hd)
  simpa [mul_div_assoc'] using
    rademacher_pow_div_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt (by positivity) hx hcard

/-- Sharpened unconditional general-spectrum generalization bound for repeated single
$\kappa$-local encodings ($0 < \kappa$, $0 < d \le N$) with exponent $2^\kappa - 1$. -/
theorem pqc_generalization_bound_repeatedKappaLocal_sharp_general_spectrum {Θ : Type*}
    {n d N κ m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hκ : 0 < κ)
    (hd : 0 < d) (hm : 0 < m) (hdN : d ≤ N) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N) (Θset : Set Θ)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hRep : C.strategy.IsRepeatedKappaLocal κ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * ((1 + (3 : ℝ) ^ (2 ^ κ - 1)) ^ ((d : ℝ) / 2) *
            ((N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ)) ^ ((d : ℝ) / 2) *
            √(Real.log 12 + (d : ℝ) * Real.log ((1 + (3 : ℝ) ^ (2 ^ κ - 1)) *
              (N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ)) + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤
      ((1 + (3 : ℝ) ^ (2 ^ κ - 1)) * ((N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ))) ^ d := by
    rw [mul_div_assoc']
    have h := C.strategy.card_accessibleFreqs_le_sharp_mul_pow_div_of_isRepeatedKappaLocal
      hκ hd hRep (C.totalGateCount_strategy.symm ▸ hdN)
    rwa [C.totalGateCount_strategy] at h
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdN)
  have hx : 0 < (N : ℝ) ^ (2 ^ κ - 1) / (d : ℝ) := div_pos (pow_pos hN _) (Nat.cast_pos.mpr hd)
  simpa [mul_div_assoc'] using
    general_spectrum_pow_div P hm hδ hℓ C Θset hM (by positivity) hx hcard

/-- Sharp log-free integer-spectrum generalization bound for arbitrary $\kappa$-local encodings,
scaling as $2^{\kappa N}$. -/
theorem pqc_generalization_bound_kappaLocal_sqrt_of_isIntegerSpectrum {Θ : Type*} {n d N κ m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N) (Θset : Set Θ)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) (hLoc : C.strategy.IsKappaLocal κ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(2 * (m : ℝ))) * (2 : ℝ) ^ (κ * N) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ (2 : ℝ) ^ (2 * κ * N) := by
    have h := C.strategy.card_accessibleFreqs_le_of_isKappaLocal hLoc
    rwa [C.totalGateCount_strategy] at h
  refine (pqc_generalization_bound_rademacher_sqrt_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt
    hcard).trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦ (hS f hf).trans_eq ?_)
  have hsq : ((2 : ℝ) ^ (κ * N)) ^ 2 = (2 : ℝ) ^ (2 * κ * N) := by
    rw [← pow_mul]; congr 1; ring
  rw [← hsq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring

/-- Integer-spectrum Rademacher generalization bound for arbitrary $\kappa$-local encodings
scaling as $2^{\kappa N}$ (part (d) of the PQC corollary). -/
theorem pqc_generalization_bound_kappaLocal_of_isIntegerSpectrum {Θ : Type*} {n d N κ m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N) (Θset : Set Θ)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) (hLoc : C.strategy.IsKappaLocal κ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (4 * L * ‖M‖ / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * (2 : ℝ) ^ (κ * N) *
            √(((2 * κ * N : ℕ) : ℝ) * Real.log 2)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ (2 : ℝ) ^ (2 * κ * N) := by
    have h := C.strategy.card_accessibleFreqs_le_of_isKappaLocal hLoc
    rwa [C.totalGateCount_strategy] at h
  have hsq : ((2 : ℝ) ^ (κ * N)) ^ 2 = (2 : ℝ) ^ (2 * κ * N) := by
    rw [← pow_mul]; congr 1; ring
  have heq : √((2 : ℝ) ^ (2 * κ * N) * Real.log ((2 : ℝ) ^ (2 * κ * N))) =
      (2 : ℝ) ^ (κ * N) * √(((2 * κ * N : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.sqrt_mul (by positivity), ← hsq, Real.sqrt_sq (by positivity), hsq, Real.log_pow]
  exact (pqc_generalization_bound_rademacher_of_isIntegerSpectrum P hm hδ hℓ C Θset hM hInt
    hcard).trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦
      (hS f hf).trans_eq (by rw [heq]; ring))

/-- Unconditional general-spectrum (non-integer) generalization bound for arbitrary $\kappa$-local
encodings scaling as $2^{\kappa N}$. -/
theorem pqc_generalization_bound_kappaLocal_general_spectrum {Θ : Type*} {n d N κ m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    (C : QuantumCircuitArchitecture Θ (Fin n → Bool) d N) (Θset : Set Θ)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian)
    (hLoc : C.strategy.IsKappaLocal κ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ C.pqcFunctionClass Θset M, generalizationGap P S ℓ f ≤
        (24 * L * ‖M‖ / √(m : ℝ)) * ((2 : ℝ) ^ (κ * N) *
            √(Real.log 12 + ((2 * κ * N : ℕ) : ℝ) * Real.log 2 + 1)) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hcard : (C.strategy.accessibleFreqs.card : ℝ) ≤ (2 : ℝ) ^ (2 * κ * N) := by
    have h := C.strategy.card_accessibleFreqs_le_of_isKappaLocal hLoc
    rwa [C.totalGateCount_strategy] at h
  have hsq : ((2 : ℝ) ^ (κ * N)) ^ 2 = (2 : ℝ) ^ (2 * κ * N) := by
    rw [← pow_mul]; congr 1; ring
  have heq : √((2 : ℝ) ^ (2 * κ * N) * (Real.log (12 * (2 : ℝ) ^ (2 * κ * N)) + 1)) =
      (2 : ℝ) ^ (κ * N) * √(Real.log 12 + ((2 * κ * N : ℕ) : ℝ) * Real.log 2 + 1) := by
    rw [Real.sqrt_mul (by positivity), ← hsq, Real.sqrt_sq (by positivity), hsq,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  exact (pqc_generalization_bound_general_spectrum_of_isHermitian P hm hδ hℓ C Θset hM
    hcard).trans (MeasureTheory.measureReal_mono fun _ hS f hf ↦ (hS f hf).trans_eq (by rw [heq]))

/-! ### 5. Structural Risk Minimization for Families of PQC Architectures -/

/-- Simultaneous SRM union bound for a finite nonempty family of PQC architectures. -/
theorem pqc_srm_forall_cand_trueRisk_le {κ Θ ι : Type*} [Fintype ι] [DecidableEq ι] {d m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {K : Finset κ} (hK : K.Nonempty) {N : κ → ℕ}
    (C : (k : κ) → QuantumCircuitArchitecture Θ ι d (N k)) (Θset : κ → Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (cand : κ → InputDomain d → ℝ)
    (hcand : ∀ k ∈ K, cand k ∈ (C k).pqcFunctionClass (Θset k) M) (g : κ → ℝ) {δ : ℝ}
    (hbound : ∀ k ∈ K, 1 - δ / (K.card : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ f ∈ (C k).pqcFunctionClass (Θset k) M, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g k}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ k ∈ K, trueRisk P ℓ (cand k) ≤ empiricalRisk S ℓ (cand k) + g k} :=
  srm_forall_cand_trueRisk_le P hℓ hK (fun k ↦ (C k).pqcFunctionClass (Θset k) M) cand hcand
    (fun k hk ↦ (C k).measurable_of_mem_pqcFunctionClass hM (hcand k hk)) g hbound

/-- SRM selector guarantee for a finite nonempty family of PQC architectures. -/
theorem pqc_srm_minimizer_trueRisk_le {κ Θ ι : Type*} [Fintype ι] [DecidableEq ι] {d m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {K : Finset κ} (hK : K.Nonempty) {N : κ → ℕ}
    (C : (k : κ) → QuantumCircuitArchitecture Θ ι d (N k)) (Θset : κ → Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (cand : κ → InputDomain d → ℝ)
    (hcand : ∀ k ∈ K, cand k ∈ (C k).pqcFunctionClass (Θset k) M) (g : κ → ℝ)
    {kOpt : (Fin m → InputDomain d × ℝ) → κ} (hkOpt_mem : ∀ S, kOpt S ∈ K)
    (hkOpt_min : ∀ S, ∀ k ∈ K,
      empiricalRisk S ℓ (cand (kOpt S)) + g (kOpt S) ≤ empiricalRisk S ℓ (cand k) + g k) {δ : ℝ}
    (hbound : ∀ k ∈ K, 1 - δ / (K.card : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ f ∈ (C k).pqcFunctionClass (Θset k) M, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g k}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S | trueRisk P ℓ (cand (kOpt S)) ≤
      K.inf' hK (fun k ↦ empiricalRisk S ℓ (cand k) + g k)} :=
  srm_minimizer_trueRisk_le P hℓ hK (fun k ↦ (C k).pqcFunctionClass (Θset k) M) cand hcand
    (fun k hk ↦ (C k).measurable_of_mem_pqcFunctionClass hM (hcand k hk)) g hkOpt_mem hkOpt_min
    hbound

/-- Multi-dimensional SRM over a product grid $K_1 \times K_2$ of PQC architectures. -/
theorem pqc_multiDim_srm_minimizer_trueRisk_le {κ₁ κ₂ Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d m : ℕ} (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {K₁ : Finset κ₁} {K₂ : Finset κ₂} (hK₁ : K₁.Nonempty)
    (hK₂ : K₂.Nonempty) {N : κ₁ × κ₂ → ℕ}
    (C : (p : κ₁ × κ₂) → QuantumCircuitArchitecture Θ ι d (N p)) (Θset : κ₁ × κ₂ → Set Θ)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (cand : κ₁ × κ₂ → InputDomain d → ℝ)
    (hcand : ∀ p ∈ K₁ ×ˢ K₂, cand p ∈ (C p).pqcFunctionClass (Θset p) M)
    (g₁ : κ₁ → ℝ) (g₂ : κ₂ → ℝ) {pOpt : (Fin m → InputDomain d × ℝ) → κ₁ × κ₂}
    (hpOpt_mem : ∀ S, pOpt S ∈ K₁ ×ˢ K₂) (hpOpt_min : ∀ S, ∀ p ∈ K₁ ×ˢ K₂,
      empiricalRisk S ℓ (cand (pOpt S)) + min (g₁ (pOpt S).1) (g₂ (pOpt S).2) ≤
        empiricalRisk S ℓ (cand p) + min (g₁ p.1) (g₂ p.2)) {δ : ℝ}
    (hbound₁ : ∀ p ∈ K₁ ×ˢ K₂, 1 - (δ / ((K₁ ×ˢ K₂).card : ℝ)) / 2 ≤
      (Measure.pi fun _ : Fin m ↦ P).real {S | ∀ f ∈ (C p).pqcFunctionClass (Θset p) M,
        trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g₁ p.1})
    (hbound₂ : ∀ p ∈ K₁ ×ˢ K₂, 1 - (δ / ((K₁ ×ˢ K₂).card : ℝ)) / 2 ≤
      (Measure.pi fun _ : Fin m ↦ P).real {S | ∀ f ∈ (C p).pqcFunctionClass (Θset p) M,
        trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g₂ p.2}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S | trueRisk P ℓ (cand (pOpt S)) ≤
      (K₁ ×ˢ K₂).inf' (hK₁.product hK₂)
        (fun p ↦ empiricalRisk S ℓ (cand p) + min (g₁ p.1) (g₂ p.2))} :=
  multiDim_srm_minimizer_trueRisk_le P hℓ hK₁ hK₂ (fun p ↦ (C p).pqcFunctionClass (Θset p) M)
    cand hcand (fun p hp ↦ (C p).measurable_of_mem_pqcFunctionClass hM (hcand p hp))
    g₁ g₂ hpOpt_mem hpOpt_min hbound₁ hbound₂

/-! ### 6. Concrete Multi-Qubit Data-Reuploading PQC Non-Vacuity -/

/-- Clipped absolute loss $\ell(y, z) = \min(1, \max(0, |y - z|))$ taking values in $[0, 1]$. -/
def clippedAbsLoss (y z : ℝ) : ℝ := min 1 (max 0 |y - z|)
/-- Unapplied definitional expansion of `clippedAbsLoss`. -/
theorem clippedAbsLoss_def : clippedAbsLoss = fun y z ↦ min 1 (max 0 |y - z|) := by rfl
/-- Evaluation of `clippedAbsLoss`. -/
@[simp] theorem clippedAbsLoss_apply (y z : ℝ) : clippedAbsLoss y z = min 1 (max 0 |y - z|) := by
  rfl

/-- `clippedAbsLoss` satisfies `IsBoundedLipschitzLoss clippedAbsLoss 1 1`. -/
theorem isBoundedLipschitzLoss_clippedAbsLoss : IsBoundedLipschitzLoss clippedAbsLoss 1 1 := by
  rw [isBoundedLipschitzLoss_iff]
  have hmax (u : ℝ) : max (0 : ℝ) |u| = |u| := max_eq_right (abs_nonneg u)
  refine ⟨(continuous_const.min (continuous_const.max
    (continuous_fst.sub continuous_snd).abs)).measurable, fun y z ↦ by
      simp [clippedAbsLoss_apply], fun y z₁ z₂ ↦ by
    simp only [clippedAbsLoss_apply, hmax, one_mul]
    have hmin (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [min_eq_right ha, min_eq_right hb]
    exact (hmin _ _).trans ((abs_abs_sub_abs_le (y - z₁) (y - z₂)).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm]))⟩

private lemma isPauliTensor_eigenvalueDiffs_subset {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hPauli : IsPauliTensorHamiltonian H) :
    eigenvalueDiffs hPauli.isHermitian ⊆ ({-2, 0, 2} : Finset ℝ) := by
  obtain ⟨x, z, hEq⟩ := isPauliTensorHamiltonian_iff.mp hPauli; have hH := hPauli.isHermitian
  have hsq : H * H = 1 := by
    rw [hEq, QuantumInformation.pauliNMat_mul, Finset.sum_eq_zero fun i _ ↦ show
      QuantumInformation.pauliMulPhase (x i) (z i) (x i) (z i) = 0 by cases x i <;> cases z i <;>
        decide]
    simp [QuantumInformation.pauliNMat_zero_false_false]
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hH.eigenvectorUnitary
  have hU₁ : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.diagonal fun k ↦ (hH.eigenvalues k : ℂ)
  have hD_sq : D * D = 1 := by
    have hspec : H = U * D * Uᴴ := hH.spectral_theorem
    have hUDU : U * (D * D) * Uᴴ = 1 :=
      (by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul] :
        U * (D * D) * Uᴴ = (U * D * Uᴴ) * (U * D * Uᴴ)).trans (by rw [← hspec, hsq])
    calc D * D = Uᴴ * (U * (D * D) * Uᴴ) * U := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := by rw [hUDU, Matrix.mul_one, hU₁]
  have hev (a : Fin n → Bool) : hH.eigenvalues a = 1 ∨ hH.eigenvalues a = -1 := by
    have he := congrFun (congrFun hD_sq a) a
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at he
    exact mul_self_eq_one_iff.mp (by exact_mod_cast he)
  intro δ hδ; obtain ⟨a, b, rfl⟩ := mem_eigenvalueDiffs_iff.mp hδ
  rcases hev a with ha | ha <;> rcases hev b with hb | hb <;> norm_num [ha, hb]

/-- Concrete 2-qubit Pauli-$Z_0$ observable $Z \otimes I$ on `Fin 2 → Bool`. -/
noncomputable def twoQubitObservable : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  QuantumInformation.pauliNMat 0 (fun _ ↦ false) (· == 0)
/-- Definitional expansion of `twoQubitObservable`. -/
theorem twoQubitObservable_def :
    twoQubitObservable = QuantumInformation.pauliNMat 0 (fun _ ↦ false) (· == 0) := by rfl

/-- Concrete 2-qubit, 2-coordinate, 4-gate data-reuploading `QuantumCircuitArchitecture`. -/
noncomputable def twoQubitReuploadingCircuit :
    QuantumCircuitArchitecture (Fin 5 → ℝ) (Fin 2 → Bool) 2 4 where
  encodingGates
    | ⟨0, _⟩ => ⟨0, QuantumInformation.pauliNMat 0 (fun _ ↦ false) (· == 0),
                  (isPauliTensorHamiltonian_iff.mpr ⟨_, _, rfl⟩).isHermitian⟩
    | ⟨1, _⟩ => ⟨1, QuantumInformation.pauliNMat 0 (fun _ ↦ false) (· == 1),
                  (isPauliTensorHamiltonian_iff.mpr ⟨_, _, rfl⟩).isHermitian⟩
    | ⟨2, _⟩ => ⟨0, QuantumInformation.pauliNMat 0 (· == 0) (fun _ ↦ false),
                  (isPauliTensorHamiltonian_iff.mpr ⟨_, _, rfl⟩).isHermitian⟩
    | ⟨_ + 3, _⟩ => ⟨1, QuantumInformation.pauliNMat 0 (· == 1) (fun _ ↦ false),
                      (isPauliTensorHamiltonian_iff.mpr ⟨_, _, rfl⟩).isHermitian⟩
  trainableUnitaries k θ :=
    let gEnt : EncodingGate (Fin 2 → Bool) 1 :=
      ⟨0, QuantumInformation.pauliNMat 0 (fun _ ↦ true) (fun _ ↦ false),
        (isPauliTensorHamiltonian_iff.mpr ⟨_, _, rfl⟩).isHermitian⟩
    ⟨gEnt.unitaryMat (fun _ ↦ θ k), gEnt.unitaryMat_mem_unitaryGroup (fun _ ↦ θ k)⟩ *
      QuantumInformation.pauliSiteX ⟨k.1 % 2, Nat.mod_lt _ zero_lt_two⟩
  initialState := EuclideanSpace.single (fun _ ↦ false) (1 : ℂ)
  isNormalized_initialState := by simp [PiLp.norm_single]

/-- Concrete two-point probability distribution on `InputDomain 2 × ℝ`. -/
noncomputable def twoQubitDataDist : Measure (InputDomain 2 × ℝ) :=
  let x₀ : InputDomain 2 := ⟨0, zero_mem_inputCube 2⟩
  let x₁ : InputDomain 2 := ⟨fun i ↦ if i = 0 then Real.pi / 2 else Real.pi,
    mem_inputCube_iff.mpr fun _ ↦ by
      split_ifs <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₀, (0 : ℝ)) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₁, (1 : ℝ))
/-- Definitional expansion of `twoQubitDataDist`. -/
theorem twoQubitDataDist_def : twoQubitDataDist =
    (let x₀ : InputDomain 2 := ⟨0, zero_mem_inputCube 2⟩
    let x₁ : InputDomain 2 := ⟨fun i ↦ if i = 0 then Real.pi / 2 else Real.pi,
      mem_inputCube_iff.mpr fun _ ↦ by
        split_ifs <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₀, (0 : ℝ)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₁, (1 : ℝ))) := by rfl

/-- `twoQubitDataDist` is a genuine probability measure on `InputDomain 2 × ℝ`. -/
instance instIsProbabilityMeasureTwoQubitDataDist : IsProbabilityMeasure twoQubitDataDist := ⟨by
  rw [twoQubitDataDist_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← two_mul]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- Intended-domain non-vacuity theorem instantiating integer-spectrum and general-spectrum PQC
generalization bounds on `twoQubitReuploadingCircuit`. -/
theorem twoQubitReuploadingCircuit_generalization_nonvacuous {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ r : Fin 4, IsPauliTensorHamiltonian (twoQubitReuploadingCircuit.encodingGates r).ham) ∧
      twoQubitObservable.IsHermitian ∧ 0 < ‖twoQubitObservable‖ ∧
      twoQubitReuploadingCircuit.trainableUnitaries 0 0 ≠ 1 ∧
      IsIntegerSpectrum twoQubitReuploadingCircuit.strategy.accessibleFreqs ∧
      (twoQubitReuploadingCircuit.strategy.accessibleFreqs.card : ℝ) ≤ 81 ∧
      IsBoundedLipschitzLoss clippedAbsLoss 1 1 ∧
      (1 - δ ≤ (Measure.pi fun _ : Fin m ↦ twoQubitDataDist).real {S |
        ∀ f ∈ twoQubitReuploadingCircuit.pqcFunctionClass Set.univ twoQubitObservable,
          generalizationGap twoQubitDataDist S clippedAbsLoss f ≤
            (4 * 1 * ‖twoQubitObservable‖ / √(m : ℝ)) *
              (1 + 2 * √(2 : ℝ) * √(81 * Real.log 81)) +
            3 * 1 * √(Real.log (2 / δ) / (2 * (m : ℝ)))}) ∧
      (1 - δ ≤ (Measure.pi fun _ : Fin m ↦ twoQubitDataDist).real {S |
        ∀ f ∈ twoQubitReuploadingCircuit.pqcFunctionClass Set.univ twoQubitObservable,
          generalizationGap twoQubitDataDist S clippedAbsLoss f ≤
            (24 * 1 * ‖twoQubitObservable‖ / √(m : ℝ)) * √(81 * (Real.log (12 * 81) + 1)) +
            3 * 1 * √(Real.log (2 / δ) / (2 * (m : ℝ)))}) := by
  classical
  have hPauli (r : Fin 4) :
      IsPauliTensorHamiltonian (twoQubitReuploadingCircuit.encodingGates r).ham := by
    fin_cases r <;> exact isPauliTensorHamiltonian_iff.mpr ⟨_, _, rfl⟩
  have hM : twoQubitObservable.IsHermitian :=
    (isPauliTensorHamiltonian_iff.mpr ⟨_, _, twoQubitObservable_def⟩).isHermitian
  have hM_pos : 0 < ‖twoQubitObservable‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := Matrix.mem_unitaryGroup_iff'.mp (twoQubitObservable_def ▸
      QuantumInformation.pauliNMat_mem_unitaryGroup 0 (fun _ ↦ false) (· == 0))
    rw [h0, Matrix.mul_zero] at h1
    exact zero_ne_one (congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false))
  have hTrain_ne : twoQubitReuploadingCircuit.trainableUnitaries 0 0 ≠ 1 := by
    have h0 : twoQubitReuploadingCircuit.trainableUnitaries 0 0 =
        QuantumInformation.pauliSiteX (n := 2) 0 := Subtype.ext (by
      change EncodingGate.unitaryMat _ _ *
        (QuantumInformation.pauliSiteX (n := 2) 0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) = _
      simp [EncodingGate.unitaryMat_apply, NormedSpace.exp_zero])
    rw [h0, QuantumInformation.pauliSiteX_def, ← QuantumInformation.pauliNUnitary_zero_false_false]
    intro hEq
    have htf : true = false := by
      simpa using congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp
        (@QuantumInformation.pauliNUnitary_injective 2
          (0, Function.update (fun _ ↦ false) 0 true, fun _ ↦ false)
          (0, fun _ ↦ false, fun _ ↦ false) hEq)).2).1 0
    cases htf
  have hInt : IsIntegerSpectrum twoQubitReuploadingCircuit.strategy.accessibleFreqs := by
    rw [twoQubitReuploadingCircuit.accessibleFreqs_strategy]
    refine Finset.sum_induction _ IsIntegerSpectrum (fun _ _ h₁ h₂ ↦
      isIntegerSpectrum_iff.mpr fun ω hω i ↦ by
        obtain ⟨ω₁, hω₁, ω₂, hω₂, rfl⟩ := Finset.mem_add.mp hω
        obtain ⟨k₁, hk₁⟩ := isIntegerSpectrum_iff.mp h₁ ω₁ hω₁ i
        obtain ⟨k₂, hk₂⟩ := isIntegerSpectrum_iff.mp h₂ ω₂ hω₂ i
        exact ⟨k₁ + k₂, by simp [hk₁, hk₂]⟩)
      (isIntegerSpectrum_iff.mpr fun ω hω _ ↦ ⟨0, by rw [Finset.mem_zero.mp hω]; simp⟩)
      fun r _ ↦ isIntegerSpectrum_iff.mpr fun ω hω i ↦ by
        obtain ⟨δ', hδ_mem, rfl⟩ := EncodingGate.mem_freqs_iff.mp hω
        have hsub := isPauliTensor_eigenvalueDiffs_subset (hPauli r) hδ_mem
        simp only [Pi.single_apply]; split_ifs
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with rfl | rfl | rfl
          exacts [⟨-2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩]
        · exact ⟨0, by norm_num⟩
  have hGate_card (r : Fin 4) : (twoQubitReuploadingCircuit.encodingGates r).freqs.card ≤ 3 := by
    let g := twoQubitReuploadingCircuit.encodingGates r
    rw [show g.freqs = (eigenvalueDiffs g.isHermitian).image
      (fun δ' ↦ (Pi.single g.coord δ' : Fin 2 → ℝ)) by ext ω; simp [EncodingGate.mem_freqs_iff]]
    exact Finset.card_image_le.trans ((Finset.card_le_card
      (isPauliTensor_eigenvalueDiffs_subset (hPauli r))).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)))
  have hCard : (twoQubitReuploadingCircuit.strategy.accessibleFreqs.card : ℝ) ≤ 81 := by
    suffices twoQubitReuploadingCircuit.strategy.accessibleFreqs.card ≤ 81 by exact_mod_cast this
    rw [twoQubitReuploadingCircuit.accessibleFreqs_strategy, Fin.sum_univ_four]
    exact Finset.card_add_le.trans ((Nat.mul_le_mul_right _ (Finset.card_add_le.trans
      (Nat.mul_le_mul_right _ Finset.card_add_le))).trans ((Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (hGate_card 0) (hGate_card 1)) (hGate_card 2)) (hGate_card 3)).trans
      (by norm_num)))
  exact ⟨hPauli, hM, hM_pos, hTrain_ne, hInt, hCard, isBoundedLipschitzLoss_clippedAbsLoss,
      pqc_generalization_bound_rademacher_of_isIntegerSpectrum twoQubitDataDist hm hδ
        isBoundedLipschitzLoss_clippedAbsLoss twoQubitReuploadingCircuit Set.univ hM hInt hCard,
      pqc_generalization_bound_general_spectrum_opNorm twoQubitDataDist hm hδ
        isBoundedLipschitzLoss_clippedAbsLoss twoQubitReuploadingCircuit Set.univ hM hM_pos hCard⟩

/-- Pauli-encoding non-vacuity theorem verifying `twoQubitReuploadingCircuit.strategy.IsPauli` and
instantiating `pqc_generalization_bound_pauli` on a genuine 2-qubit circuit ($d = 2 \le N = 4$). -/
theorem twoQubitReuploadingCircuit_corollary_nonvacuous {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    twoQubitReuploadingCircuit.strategy.IsPauli ∧
      (1 - δ ≤ (Measure.pi fun _ : Fin m ↦ twoQubitDataDist).real {S |
        ∀ f ∈ twoQubitReuploadingCircuit.pqcFunctionClass Set.univ twoQubitObservable,
          generalizationGap twoQubitDataDist S clippedAbsLoss f ≤
            (4 * 1 * ‖twoQubitObservable‖ / √(m : ℝ)) *
              (1 + 2 * √(2 : ℝ) * (3 : ℝ) ^ ((2 : ℝ) / 2) *
                ((4 : ℝ) / (2 : ℝ)) ^ ((2 : ℝ) / 2) *
                √((2 : ℝ) * Real.log (3 * (4 : ℝ) / (2 : ℝ)))) +
              3 * 1 * √(Real.log (2 / δ) / (2 * (m : ℝ)))}) := by
  have hPauli : twoQubitReuploadingCircuit.strategy.IsPauli :=
    EncodingStrategy.isPauli_iff.mpr fun i H hH ↦ by
      simp only [QuantumCircuitArchitecture.strategy_gates, List.mem_map, List.mem_filter] at hH
      obtain ⟨r, _, rfl⟩ := hH
      fin_cases r <;> exact isPauliTensorHamiltonian_iff.mpr ⟨_, _, rfl⟩
  have hM : twoQubitObservable.IsHermitian :=
    (isPauliTensorHamiltonian_iff.mpr ⟨_, _, twoQubitObservable_def⟩).isHermitian
  exact ⟨hPauli, pqc_generalization_bound_pauli twoQubitDataDist (by decide) hm (by decide) hδ
    isBoundedLipschitzLoss_clippedAbsLoss twoQubitReuploadingCircuit Set.univ hM hPauli⟩

end Papers.arxiv_2106_03880
