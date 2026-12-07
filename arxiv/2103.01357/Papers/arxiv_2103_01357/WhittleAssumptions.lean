module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Tang, Claudia Kirch, Jeong Eun Lee,
   Renate Meyer, "Posterior consistency for the spectral density of non-Gaussian stationary time
   series", arXiv:2103.01357, https://arxiv.org/abs/2103.01357. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01357.CorrectedWhittle

/-!
# Verification of General Consistency Assumptions for the Corrected Whittle Proxy

This module completes the Section 5 verification of Tang, Kirch, Lee, and Meyer
(`arXiv:2103.01357v3`) for the corrected Whittle likelihood proxy model on `ParamSpace m M`:

- `tendsto_neg_div_card_expect_logCorrectedWhittle`: pointwise convergence of the normalized
  negative expected log-proxy `-n⁻¹ E[ln Rₙ(φ)]` to `limitRateH φ₀ φ.1` via Szegő's
  log-determinant theorem and Gray's asymptotic equivalence.
- `assumptions21_correctedWhittle`: verification of `Assumptions21` (positivity, product
  measurability, and almost-sure prior integrability).
- `assumptions22_correctedWhittle`: verification of `Assumptions22` (integrability of
  `ln Rₙ(φ)`, measurability of `limitRateH`, expected log-proxy limit, and finite essential
  infimum).
- `assumptions23_correctedWhittle`: verification of `Assumptions23` (sample measurability of
  the supremum deviation via countable density and uniform convergence in probability via
  Yaskov's quadratic-form LLN and Davidson's Lipschitz tightness theorem).

## Source correspondence

- `JTSA_arxiv.tex` (`arXiv:2103.01357v3`):
  - Section 5 (`\label{section:5}`): verification of Assumptions `\label{ass:2.1}`,
    `\label{ass:2.2}` (`\label{eq:4.2}`), and `\label{ass:2.3}` (`\label{eq:4.3}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology unitInterval
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_01357

section ExpectedLimit

private lemma wienerSymbol_workingAutocovNat_ge {φ_par : C(I, ℝ)}
    (hpar : WorkingModelAssumptions φ_par) {β_par : ℝ}
    (hpar_low : ∀ x : I, β_par ≤ φ_par x) (θ : ℝ) :
    2 * Real.pi * β_par ≤ Matrix.wienerSymbol (workingAutocovNat φ_par) θ := by
  have hcos : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  let u : ℝ := Real.arccos (Real.cos θ) / Real.pi
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
  have hcos_eq : Real.cos (Real.pi * u) = Real.cos θ := by
    have hpi_u : Real.pi * u = Real.arccos (Real.cos θ) := mul_div_cancel₀ _ Real.pi_pos.ne'
    rw [hpi_u, Real.cos_arccos hcos.1 hcos.2]
  have hws : Matrix.wienerSymbol (workingAutocovNat φ_par) θ =
      Matrix.wienerSymbol (workingAutocovNat φ_par) (Real.pi * u) := by
    simp only [Matrix.wienerSymbol_def]
    congr 2
    refine tsum_congr fun k ↦ ?_
    congr 1
    obtain ⟨z, hz | hz⟩ := Real.cos_eq_cos_iff.mp hcos_eq.symm
    · have harg : ((k + 1 : ℕ) : ℝ) * (Real.pi * u) =
          ((k + 1 : ℕ) : ℝ) * θ + (((k + 1 : ℕ) : ℤ) * z : ℤ) * (2 * Real.pi) := by
        rw [hz]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    · have harg : ((k + 1 : ℕ) : ℝ) * (Real.pi * u) =
          -(((k + 1 : ℕ) : ℝ) * θ) + (((k + 1 : ℕ) : ℤ) * z : ℤ) * (2 * Real.pi) := by
        rw [hz]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [hws, hpar.wienerSymbol_workingAutocovNat ⟨u, hu⟩]
  exact mul_le_mul_of_nonneg_left (hpar_low ⟨u, hu⟩) (by positivity)

/-- Pointwise convergence `-n⁻¹ E[ln Rₙ(φ)] → h(φ)` via Szegő's log-determinant theorem and
Gray's asymptotic equivalence (`Section 5`, `(4.2)`). -/
theorem tendsto_neg_div_card_expect_logCorrectedWhittle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (hX : TimeSeriesAssumptions X P φ₀) (hpar : WorkingModelAssumptions φ_par)
    {m M : ℝ} (hm : 0 < m) (φ : ParamSpace m M) :
    Tendsto (fun n : ℕ ↦
      -(n : ℝ)⁻¹ * ∫ ω, Real.log (correctedWhittleProxy φ_par X n φ ω) ∂P)
      atTop (𝓝 (limitRateH φ₀ φ.1)) := by
  obtain ⟨β₀, hβ₀, hφ₀_low⟩ := hX.pos_lower
  obtain ⟨β_par, hβ_par, hpar_low⟩ := hpar.pos_lower
  have hφ_pos : ∀ x : I, 0 < φ.1 x := paramSpace_pos hm φ
  have hpar_pos : ∀ x : I, 0 < φ_par x := fun x ↦ hβ_par.trans_le (hpar_low x)
  have hexp_eq : ∀ n : ℕ, 1 ≤ n →
      -(n : ℝ)⁻¹ * ∫ ω, Real.log (correctedWhittleProxy φ_par X n φ ω) ∂P =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * (Real.log (workingCovMat φ_par n).det / (n : ℝ)) -
          (1 / 2 : ℝ) * (Real.log ((correctionMat φ_par φ.1 n) ^ 2).det / (n : ℝ)) +
          (1 / 2 : ℝ) * ((correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
            correctionMat φ_par φ.1 n * autocovMat X P n).trace / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_pw : ∀ ω : Ω, Real.log (correctedWhittleProxy φ_par X n φ ω) =
        -(n : ℝ) * Real.log (2 * Real.pi) / 2 +
          (1 / 2 : ℝ) * Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det -
          (1 / 2 : ℝ) * realQuadForm
            (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n)
            (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) := fun ω ↦ by
      rw [correctedWhittleProxy_apply]
      exact logCorrectedWhittle_eq hpar hφ_pos n (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω)
    let Qmat : Matrix (Fin n) (Fin n) ℝ :=
      correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n
    have hX_memLp : ∀ k : ℤ, MemLp (X k) 2 P := fun k ↦
      (ProbabilityTheory.identDistrib_of_isTwoSidedStationary hX.stationary k).symm.memLp_snd
        hX.memLp_sq
    have hquad_int : Integrable (fun ω ↦ realQuadForm Qmat
        (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω)) P :=
      ProbabilityTheory.integrable_realQuadForm_of_memLp Qmat fun i ↦ hX_memLp _
    have hquad_exp : (∫ ω, realQuadForm Qmat (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) ∂P) =
        (Qmat * autocovMat X P n).trace := by
      simp_rw [ProbabilityTheory.realQuadForm_apply, mul_assoc]
      rw [integral_finsetSum Finset.univ
        (f := fun i ω ↦ ∑ j : Fin n, Qmat i j * (X ((i.1 + 1 : ℕ) : ℤ) ω * X ((j.1 + 1 : ℕ) : ℤ) ω))
        fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
          ((hX_memLp _).integrable_mul (hX_memLp _)).const_mul (Qmat i j)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, autocovMat_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ
        (f := fun j ω ↦ Qmat i j * (X ((i.1 + 1 : ℕ) : ℤ) ω * X ((j.1 + 1 : ℕ) : ℤ) ω))
        fun j _ ↦ ((hX_memLp _).integrable_mul (hX_memLp _)).const_mul (Qmat i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hid : IdentDistrib (fun ω ↦ X ((i.1 + 1 : ℕ) : ℤ) ω * X ((j.1 + 1 : ℕ) : ℤ) ω)
          (fun ω ↦ X 0 ω * X ((j.1 : ℤ) - (i.1 : ℤ)) ω) P P := by
        let f : (ℤ → ℝ) → ℝ := fun path ↦ path 0 * path ((j.1 : ℤ) - (i.1 : ℤ))
        have hf : Measurable f :=
          (measurable_pi_apply 0).mul (measurable_pi_apply ((j.1 : ℤ) - (i.1 : ℤ)))
        have hid0 : IdentDistrib (fun ω ↦ f (fun s ↦ X (s + ((i.1 + 1 : ℕ) : ℤ)) ω))
            (fun ω ↦ f (fun s ↦ X s ω)) P P := by
          refine ⟨(hf.comp (Measurable.of_eval fun s ↦
            hX.stationary.1 (s + ((i.1 + 1 : ℕ) : ℤ)))).aemeasurable,
            (hf.comp hX.stationary.measurable_path).aemeasurable, ?_⟩
          have hc1 : (fun ω ↦ f (fun s ↦ X (s + ((i.1 + 1 : ℕ) : ℤ)) ω)) =
              f ∘ (fun ω s ↦ X (s + ((i.1 + 1 : ℕ) : ℤ)) ω) := rfl
          have hc2 : (fun ω ↦ f (fun s ↦ X s ω)) = f ∘ (fun ω s ↦ X s ω) := rfl
          rw [hc1, hc2, ← Measure.map_map hf (Measurable.of_eval fun s ↦
            hX.stationary.1 (s + ((i.1 + 1 : ℕ) : ℤ))),
            ← Measure.map_map hf hX.stationary.measurable_path,
            hX.stationary.2 ((i.1 + 1 : ℕ) : ℤ)]
        have heq_f : (fun ω ↦ f (fun s ↦ X (s + ((i.1 + 1 : ℕ) : ℤ)) ω)) =
            fun ω ↦ X ((i.1 + 1 : ℕ) : ℤ) ω * X ((j.1 + 1 : ℕ) : ℤ) ω := by
          funext ω
          simp only [f, zero_add]
          congr 2; push_cast; ring
        rwa [heq_f] at hid0
      rw [hid.integral_eq]
      rcases le_or_gt (i.1 : ℤ) (j.1 : ℤ) with hle | hlt
      · have hnat : (((j.1 : ℤ) - (i.1 : ℤ)).natAbs : ℤ) = (j.1 : ℤ) - (i.1 : ℤ) :=
          Int.natAbs_of_nonneg (sub_nonneg.mpr hle)
        rw [hnat, autocovSeq_def]
      · have hnat : (((j.1 : ℤ) - (i.1 : ℤ)).natAbs : ℤ) = -((j.1 : ℤ) - (i.1 : ℤ)) :=
          Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr hlt.le)
        rw [hnat, autocovSeq_neg hX.stationary, autocovSeq_def]
    simp_rw [hlog_pw]
    rw [integral_sub (integrable_const _) (hquad_int.const_mul (1 / 2 : ℝ)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hquad_exp]
    have hGamma_pos : 0 < (workingCovMat φ_par n).det := (hpar.posDef_workingCovMat n).det_pos
    have hC_pos : 0 < (correctionMat φ_par φ.1 n).det :=
      (posDef_correctionMat φ_par φ.1 n hpar_pos hφ_pos).det_pos
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_pow,
      Real.log_mul (inv_ne_zero hGamma_pos.ne') (pow_ne_zero 2 hC_pos.ne'),
      Real.log_inv]
    dsimp only [Qmat]
    field_simp [hn_pos.ne']
    ring
  have hlim_Gamma : Tendsto (fun n : ℕ ↦ Real.log (workingCovMat φ_par n).det / (n : ℝ))
      atTop (𝓝 (Real.log (2 * Real.pi) + ∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x)))) := by
    have hsz := Matrix.tendsto_div_card_log_det_symmToeplitz hpar.summable_workingAutocovNat
      (by positivity : 0 < 2 * Real.pi * β_par) fun θ _ ↦
        wienerSymbol_workingAutocovNat_ge hpar hpar_low θ
    have h_int : (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        Real.log (Matrix.wienerSymbol (workingAutocovNat φ_par) θ) =
        Real.log (2 * Real.pi) + ∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x)) := by
      have hcont_g : Continuous fun θ : ℝ ↦
          Real.log (Matrix.wienerSymbol (workingAutocovNat φ_par) θ) :=
        (Matrix.continuous_wienerSymbol hpar.summable_workingAutocovNat).log fun θ ↦
          ((by positivity : 0 < 2 * Real.pi * β_par).trans_le
            (wienerSymbol_workingAutocovNat_ge hpar hpar_low θ)).ne'
      rw [Matrix.integral_even_Icc_pi_eq_integral_Icc_one hcont_g (fun θ ↦ by simp)]
      have hcongr : ∫ x in (0 : ℝ)..1,
          Real.log (Matrix.wienerSymbol (workingAutocovNat φ_par) (Real.pi * x)) =
          ∫ x in (0 : ℝ)..1, (Real.log (2 * Real.pi) + Real.log (φ_par (projUnit x))) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [hpar.wienerSymbol_workingAutocovNat ⟨x, hx⟩, projUnit_coe ⟨x, hx⟩,
          Real.log_mul (by positivity) (hpar_pos ⟨x, hx⟩).ne']
      have hlog_par_cont : Continuous fun x : ℝ ↦ Real.log (φ_par (projUnit x)) :=
        (φ_par.continuous.comp continuous_projUnit).log fun x ↦ (hpar_pos _).ne'
      rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
        (hlog_par_cont.intervalIntegrable 0 1)]
      simp
    rwa [h_int] at hsz
  have hlim_C : Tendsto (fun n : ℕ ↦ Real.log ((correctionMat φ_par φ.1 n) ^ 2).det / (n : ℝ))
      atTop (𝓝 ((∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x))) -
        (∫ x in (0 : ℝ)..1, Real.log (φ.1 (projUnit x))))) := by
    have hcsq : ∀ n : ℕ, (correctionMat φ_par φ.1 n) ^ 2 =
        Matrix.circulantOfGrid n (fun x ↦ φ_par (projUnit x) / φ.1 (projUnit x)) := fun n ↦
      correctionMat_sq φ_par φ.1 n (fun t ↦ (hpar_pos t).le) (fun t ↦ (hφ_pos t).le)
    simp_rw [hcsq]
    have hcont_q : Continuous fun x : ℝ ↦ φ_par (projUnit x) / φ.1 (projUnit x) :=
      (φ_par.continuous.comp continuous_projUnit).div
        (φ.1.continuous.comp continuous_projUnit) fun x ↦ (hφ_pos _).ne'
    have hsz := Matrix.tendsto_div_card_log_det_circulantOfGrid hcont_q.continuousOn
      fun x _ ↦ div_pos (hpar_pos _) (hφ_pos _)
    have hcongr : ∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x) / φ.1 (projUnit x)) =
        (∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x))) -
          (∫ x in (0 : ℝ)..1, Real.log (φ.1 (projUnit x))) := by
      have hlog_par : Continuous fun x : ℝ ↦ Real.log (φ_par (projUnit x)) :=
        (φ_par.continuous.comp continuous_projUnit).log fun x ↦ (hpar_pos _).ne'
      have hlog_φ : Continuous fun x : ℝ ↦ Real.log (φ.1 (projUnit x)) :=
        (φ.1.continuous.comp continuous_projUnit).log fun x ↦ (hφ_pos _).ne'
      have hfun : (fun x : ℝ ↦ Real.log (φ_par (projUnit x) / φ.1 (projUnit x))) =
          fun x : ℝ ↦ Real.log (φ_par (projUnit x)) - Real.log (φ.1 (projUnit x)) := by
        funext x; exact Real.log_div (hpar_pos _).ne' (hφ_pos _).ne'
      rw [hfun, intervalIntegral.integral_sub (hlog_par.intervalIntegrable 0 1)
        (hlog_φ.intervalIntegrable 0 1)]
    rwa [hcongr] at hsz
  have hlim_tr : Tendsto (fun n : ℕ ↦
      ((correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
        correctionMat φ_par φ.1 n * autocovMat X P n).trace / (n : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, φ₀ (projUnit x) / φ.1 (projUnit x))) := by
    let ξC : ℝ → ℝ := fun x ↦ Real.sqrt (φ_par (projUnit x) / φ.1 (projUnit x))
    let ξPinv : ℝ → ℝ := fun x ↦ (Matrix.wienerSymbol (workingAutocovNat φ_par) (Real.pi * x))⁻¹
    let ξ0 : ℝ → ℝ := fun x ↦ Matrix.wienerSymbol (autocovNat X P) (Real.pi * x)
    have hC_ae : Matrix.IsAsympEquiv (fun n ↦ correctionMat φ_par φ.1 n)
        (fun n ↦ Matrix.circulantOfGrid n ξC) := by
      refine Matrix.IsAsympEquiv.refl _ ⟨Real.sqrt (‖φ_par‖ / m), fun n ↦ ?_⟩
      refine Matrix.l2OpNorm_circulantOfGrid_le n ξC fun x _ ↦ ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      exact div_le_div₀ (norm_nonneg _)
        ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm φ_par _)) hm (φ.2.2 _)
    have hPinv_ae := Matrix.isAsympEquiv_symmToeplitz_inv_circulantOfGrid_inv
      hpar.summable_workingAutocovNat (by positivity : 0 < 2 * Real.pi * β_par) fun θ _ ↦
        wienerSymbol_workingAutocovNat_ge hpar hpar_low θ
    have h0_ae := Matrix.isAsympEquiv_symmToeplitz_circulantOfGrid hX.summable_autocovNat
    have hprod_ae := ((hC_ae.mul hPinv_ae).mul hC_ae).mul h0_ae
    have hcirc_id : ∀ n : ℕ,
        Matrix.circulantOfGrid n ξC * Matrix.circulantOfGrid n ξPinv *
          Matrix.circulantOfGrid n ξC * Matrix.circulantOfGrid n ξ0 =
        Matrix.circulantOfGrid n (fun x ↦ φ₀ (projUnit x) / φ.1 (projUnit x)) := by
      intro n
      rw [← Matrix.circulantOfGrid_mul, ← Matrix.circulantOfGrid_mul,
        ← Matrix.circulantOfGrid_mul, Matrix.circulantOfGrid_def, Matrix.circulantOfGrid_def,
        Matrix.freqGridDiag_def, Matrix.freqGridDiag_def]
      congr 2
      refine Matrix.diagonal_eq_diagonal_iff.mpr fun i ↦ ?_
      simp only [Pi.mul_apply, ξC, ξPinv, ξ0]
      have hx_mem : Matrix.freqGridNode n i ∈ Icc (0 : ℝ) 1 :=
        Matrix.freqGridNode_mem_Icc n i
      rw [hpar.wienerSymbol_workingAutocovNat ⟨Matrix.freqGridNode n i, hx_mem⟩,
        hX.wienerSymbol_autocovNat ⟨Matrix.freqGridNode n i, hx_mem⟩,
        projUnit_coe ⟨Matrix.freqGridNode n i, hx_mem⟩]
      have hpar_ne : φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ ≠ 0 := (hpar_pos _).ne'
      have hφ_ne : φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩ ≠ 0 := (hφ_pos _).ne'
      have hsq : Real.sqrt (φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
            φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩) *
          Real.sqrt (φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
            φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩) =
          φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
            φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩ :=
        Real.mul_self_sqrt (div_nonneg (hpar_pos _).le (hφ_pos _).le)
      calc Real.sqrt (φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
                φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩) *
              (2 * Real.pi * φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩)⁻¹ *
              Real.sqrt (φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
                φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩) *
              (2 * Real.pi * φ₀ ⟨Matrix.freqGridNode n i, hx_mem⟩)
          = (Real.sqrt (φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
                φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩) *
              Real.sqrt (φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
                φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩)) *
              (2 * Real.pi * φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩)⁻¹ *
              (2 * Real.pi * φ₀ ⟨Matrix.freqGridNode n i, hx_mem⟩) := by ring
        _ = (φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩ /
                φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩) *
              (2 * Real.pi * φ_par ⟨Matrix.freqGridNode n i, hx_mem⟩)⁻¹ *
              (2 * Real.pi * φ₀ ⟨Matrix.freqGridNode n i, hx_mem⟩) := by
            rw [hsq]
        _ = φ₀ ⟨Matrix.freqGridNode n i, hx_mem⟩ /
              φ.1 ⟨Matrix.freqGridNode n i, hx_mem⟩ := by
            field_simp [hpar_ne, hφ_ne]
    have hcont_r : Continuous fun x : ℝ ↦ φ₀ (projUnit x) / φ.1 (projUnit x) :=
      (φ₀.continuous.comp continuous_projUnit).div
        (φ.1.continuous.comp continuous_projUnit) fun x ↦ (hφ_pos _).ne'
    have hinv_circ : ∀ n : ℕ,
        (Matrix.circulantOfGrid n
          (fun x ↦ Matrix.wienerSymbol (workingAutocovNat φ_par) (Real.pi * x)))⁻¹ =
        Matrix.circulantOfGrid n ξPinv := by
      intro n
      refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.circulantOfGrid_mul]
      have hdiag : Matrix.freqGridDiag n
          ((fun x ↦ Matrix.wienerSymbol (workingAutocovNat φ_par) (Real.pi * x)) * ξPinv) =
          Matrix.freqGridDiag n (fun _ ↦ 1) := by
        rw [Matrix.freqGridDiag_def, Matrix.freqGridDiag_def]
        congr 1; funext i
        simp only [Pi.mul_apply, ξPinv]
        have hx := Matrix.freqGridNode_mem_Icc n i
        rw [hpar.wienerSymbol_workingAutocovNat ⟨Matrix.freqGridNode n i, hx⟩]
        exact mul_inv_cancel₀ (mul_pos (by positivity) (hpar_pos _)).ne'
      rw [Matrix.circulantOfGrid_def, hdiag, Matrix.freqGridDiag_one, Matrix.mul_one,
        Matrix.realDFT_transpose_mul_self]
    have htr_circ := Matrix.tendsto_div_card_trace_circulantOfGrid hcont_r.continuousOn
    refine Matrix.tendsto_div_card_trace_eq_of_isAsympEquiv hprod_ae ?_
    simp_rw [hinv_circ]
    convert htr_circ using 3
    congr 1
    exact hcirc_id _
  have hcomb : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * (Real.log (workingCovMat φ_par n).det / (n : ℝ)) -
        (1 / 2 : ℝ) * (Real.log ((correctionMat φ_par φ.1 n) ^ 2).det / (n : ℝ)) +
        (1 / 2 : ℝ) * ((correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
          correctionMat φ_par φ.1 n * autocovMat X P n).trace / (n : ℝ)))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * (Real.log (2 * Real.pi) +
          ∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x))) -
        (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x))) -
          (∫ x in (0 : ℝ)..1, Real.log (φ.1 (projUnit x)))) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, φ₀ (projUnit x) / φ.1 (projUnit x)))) :=
    (((tendsto_const_nhds.add (hlim_Gamma.const_mul _)).sub (hlim_C.const_mul _)).add
      (hlim_tr.const_mul _))
  have hlim_eq : (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * (Real.log (2 * Real.pi) +
        ∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x))) -
      (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..1, Real.log (φ_par (projUnit x))) -
        (∫ x in (0 : ℝ)..1, Real.log (φ.1 (projUnit x)))) +
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, φ₀ (projUnit x) / φ.1 (projUnit x)) =
      limitRateH φ₀ φ.1 := by
    have hlog0 : Continuous fun x : ℝ ↦ Real.log (φ₀ (projUnit x)) :=
      (φ₀.continuous.comp continuous_projUnit).log fun x ↦ (hβ₀.trans_le (hφ₀_low _)).ne'
    have hlogφ : Continuous fun x : ℝ ↦ Real.log (φ.1 (projUnit x)) :=
      (φ.1.continuous.comp continuous_projUnit).log fun x ↦ (hφ_pos _).ne'
    have hq : Continuous fun x : ℝ ↦ φ₀ (projUnit x) / φ.1 (projUnit x) :=
      (φ₀.continuous.comp continuous_projUnit).div
        (φ.1.continuous.comp continuous_projUnit) fun x ↦ (hφ_pos _).ne'
    have hlogq : Continuous fun x : ℝ ↦ Real.log (φ₀ (projUnit x) / φ.1 (projUnit x)) :=
      hq.log fun x ↦ (div_pos (hβ₀.trans_le (hφ₀_low _)) (hφ_pos _)).ne'
    have hlog_div_int : ∫ x in (0 : ℝ)..1, Real.log (φ₀ (projUnit x) / φ.1 (projUnit x)) =
        (∫ x in (0 : ℝ)..1, Real.log (φ₀ (projUnit x))) -
          (∫ x in (0 : ℝ)..1, Real.log (φ.1 (projUnit x))) := by
      have hfun : (fun x : ℝ ↦ Real.log (φ₀ (projUnit x) / φ.1 (projUnit x))) =
          fun x : ℝ ↦ Real.log (φ₀ (projUnit x)) - Real.log (φ.1 (projUnit x)) := by
        funext x; exact Real.log_div (hβ₀.trans_le (hφ₀_low _)).ne' (hφ_pos _).ne'
      rw [hfun, intervalIntegral.integral_sub (hlog0.intervalIntegrable 0 1)
        (hlogφ.intervalIntegrable 0 1)]
    rw [limitRateH_def, intervalIntegral.integral_sub (hq.intervalIntegrable 0 1)
      (hlogq.intervalIntegrable 0 1), hlog_div_int]
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hexp_eq n hn).symm

end ExpectedLimit

section AssumptionsVerification

private lemma continuous_sum_univ {ι α M : Type*} [Fintype ι] [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {f : ι → α → M} (hf : ∀ i, Continuous (f i)) :
    Continuous fun a ↦ ∑ i : ι, f i a := by
  classical
  have h : ∀ s : Finset ι, Continuous fun a ↦ ∑ i ∈ s, f i a := fun s ↦
    Finset.induction_on s continuous_const fun i s hi ih ↦ by
      have hadd : Continuous fun a ↦ f i a + ∑ j ∈ s, f j a := (hf i).add ih
      simpa only [Finset.sum_insert hi] using hadd
  exact h Finset.univ

/-- Verification of `Assumptions21` for the corrected Whittle proxy model (`Section 5`). -/
theorem assumptions21_correctedWhittle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (_hX : TimeSeriesAssumptions X P φ₀) (hpar : WorkingModelAssumptions φ_par)
    {m M : ℝ} (hm : 0 < m)
    {pi0 : Measure (ParamSpace m M)} [IsProbabilityMeasure pi0] :
    Assumptions21 P (fun k ω ↦ X (k : ℤ) ω) pi0 (correctedWhittleProxy φ_par X) := by
  let _ : CompactSpace (ParamSpace m M) := proposition_3_1 m M
  obtain ⟨β_par, hβ_par, hpar_low⟩ := hpar.pos_lower
  have hpar_pos : ∀ x : I, 0 < φ_par x := fun x ↦ hβ_par.trans_le (hpar_low x)
  have hpos_val : ∀ n : ℕ, ∀ φ : ParamSpace m M, ∀ ω : Ω,
      0 < correctedWhittleProxy φ_par X n φ ω := by
    intro n φ ω
    have hGamma_pos : 0 < (workingCovMat φ_par n).det := (hpar.posDef_workingCovMat n).det_pos
    have hC_pos : 0 < (correctionMat φ_par φ.1 n).det :=
      (posDef_correctionMat φ_par φ.1 n hpar_pos (paramSpace_pos hm φ)).det_pos
    have hdet_pos : 0 < ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_pow]
      exact mul_pos (inv_pos.mpr hGamma_pos) (pow_pos hC_pos 2)
    rw [correctedWhittleProxy_apply, correctedWhittleDensity_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr hdet_pos))
      (Real.exp_pos _)
  have hmat_cont : ∀ n : ℕ, Continuous fun φ : ParamSpace m M ↦ correctionMat φ_par φ.1 n := by
    intro n
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [correctionMat_def, freqDiagMat_def, Matrix.freqGridDiag_def, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero]
    refine continuous_sum_univ fun k ↦
      (continuous_sum_univ fun l ↦ ?_).mul continuous_const
    split_ifs with hlk
    · refine continuous_const.mul (Continuous.sqrt ?_)
      refine continuous_const.div ?_ fun φ ↦ (paramSpace_pos hm φ _).ne'
      exact (continuous_eval_const _).comp continuous_subtype_val
    · exact continuous_const
  have hcont_φ : ∀ n : ℕ, ∀ y : Fin n → ℝ,
      Continuous fun φ : ParamSpace m M ↦ correctedWhittleDensity φ_par φ.1 n y := by
    intro n y
    have hdet_cont : Continuous fun φ : ParamSpace m M ↦
        Real.sqrt ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det :=
      ((continuous_const.mul ((hmat_cont n).pow 2)).matrix_det).sqrt
    have hexp_cont : Continuous fun φ : ParamSpace m M ↦
        Real.exp (-(1 / 2 : ℝ) *
          realQuadForm (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
            correctionMat φ_par φ.1 n) y) := by
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      simp only [ProbabilityTheory.realQuadForm_apply]
      refine continuous_sum_univ fun i ↦
        continuous_sum_univ fun j ↦ ?_
      have hij : Continuous fun φ : ParamSpace m M ↦
          (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
            correctionMat φ_par φ.1 n) i j :=
        (continuous_apply j).comp ((continuous_apply i).comp
          (((hmat_cont n).mul continuous_const).mul (hmat_cont n)))
      exact (hij.mul continuous_const).mul continuous_const
    exact (continuous_const.mul hdet_cont).mul hexp_cont
  have hjoint_cont : ∀ n : ℕ,
      Continuous fun p : ParamSpace m M × (Fin n → ℝ) ↦
        correctedWhittleDensity φ_par p.1.1 n p.2 := by
    intro n
    simp_rw [correctedWhittleDensity_def]
    have hmat_p : Continuous fun p : ParamSpace m M × (Fin n → ℝ) ↦
        correctionMat φ_par p.1.1 n :=
      (hmat_cont n).comp continuous_fst
    have hdet_p : Continuous fun p : ParamSpace m M × (Fin n → ℝ) ↦
        Real.sqrt ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par p.1.1 n) ^ 2).det :=
      ((continuous_const.mul (hmat_p.pow 2)).matrix_det).sqrt
    have hqf_p : Continuous fun p : ParamSpace m M × (Fin n → ℝ) ↦
        realQuadForm (correctionMat φ_par p.1.1 n * (workingCovMat φ_par n)⁻¹ *
          correctionMat φ_par p.1.1 n) p.2 := by
      simp only [ProbabilityTheory.realQuadForm_apply]
      refine continuous_sum_univ fun i ↦
        continuous_sum_univ fun j ↦ ?_
      have hij : Continuous fun p : ParamSpace m M × (Fin n → ℝ) ↦
          (correctionMat φ_par p.1.1 n * (workingCovMat φ_par n)⁻¹ *
            correctionMat φ_par p.1.1 n) i j :=
        (continuous_apply j).comp ((continuous_apply i).comp
          ((hmat_p.mul continuous_const).mul hmat_p))
      exact (hij.mul ((continuous_apply i).comp continuous_snd)).mul
        ((continuous_apply j).comp continuous_snd)
    exact (continuous_const.mul hdet_p).mul (Real.continuous_exp.comp (continuous_const.mul hqf_p))
  refine ⟨fun n _ ↦ hpos_val n, fun n _ ↦ ?_, fun n _ ↦ Eventually.of_forall fun ω ↦ ?_⟩
  · exact measurable_proxyModel (fun k ω' ↦ X (k : ℤ) ω') n (hjoint_cont n).measurable
  · have hint : Integrable (fun φ : ParamSpace m M ↦ correctedWhittleProxy φ_par X n φ ω) pi0 :=
      (hcont_φ n _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨hint, ?_⟩
    refine (integral_pos_iff_support_of_nonneg (fun φ ↦ (hpos_val n φ ω).le) hint).mpr ?_
    have hsupp : Function.support (fun φ : ParamSpace m M ↦
          correctedWhittleProxy φ_par X n φ ω) = Set.univ := by
      ext φ
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hpos_val n φ ω).ne'
    rw [hsupp]
    simp

/-- Verification of `Assumptions22` for the corrected Whittle proxy model (`Section 5`). -/
theorem assumptions22_correctedWhittle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (hX : TimeSeriesAssumptions X P φ₀) (hpar : WorkingModelAssumptions φ_par)
    {m M : ℝ} (hm : 0 < m)
    (hφ₀_low : ∀ x : I, m ≤ φ₀ x) (hφ₀_up : ∀ x : I, φ₀ x ≤ M)
    {pi0 : Measure (ParamSpace m M)} [IsProbabilityMeasure pi0] :
    Assumptions22 P pi0 (correctedWhittleProxy φ_par X)
      (fun φ : ParamSpace m M ↦ limitRateH φ₀ φ.1) := by
  have hX_memLp : ∀ k : ℤ, MemLp (X k) 2 P := fun k ↦
    (ProbabilityTheory.identDistrib_of_isTwoSidedStationary hX.stationary k).symm.memLp_snd
      hX.memLp_sq
  have hh_cont : Continuous fun φ : ParamSpace m M ↦ limitRateH φ₀ φ.1 := by
    let C₀ : ℝ := ((M / m + 1) * M) / ((m / M) * m ^ 2)
    have hC₀ : 0 ≤ C₀ := by
      have hM : 0 < M := hm.trans_le ((hφ₀_low 0).trans (hφ₀_up 0))
      dsimp only [C₀]; positivity
    exact (LipschitzWith.of_dist_le_mul (K := ⟨C₀, hC₀⟩) fun ξ ψ ↦ by
      rw [Real.dist_eq]
      exact abs_limitRateH_sub_le hm hφ₀_low hφ₀_up ξ ψ).continuous
  refine ⟨fun n _ φ ↦ ?_, hh_cont.measurable, fun φ ↦ ?_, ?_⟩
  · have hlog_pw : (fun ω : Ω ↦ Real.log (correctedWhittleProxy φ_par X n φ ω)) =
        fun ω : Ω ↦ -(n : ℝ) * Real.log (2 * Real.pi) / 2 +
          (1 / 2 : ℝ) * Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det -
          (1 / 2 : ℝ) * realQuadForm
            (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n)
            (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) := by
      funext ω
      rw [correctedWhittleProxy_apply]
      exact logCorrectedWhittle_eq hpar (paramSpace_pos hm φ) n
        (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω)
    rw [hlog_pw]
    exact (integrable_const _).sub
      ((ProbabilityTheory.integrable_realQuadForm_of_memLp _ fun _ ↦ hX_memLp _).const_mul _)
  · simpa [one_div] using tendsto_neg_div_card_expect_logCorrectedWhittle hX hpar hm φ
  · let B : ℝ := Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t))| +
      (1 / 2 : ℝ) * (M / m + Real.log (M / m))
    have hlt_top : essInfOn pi0 Set.univ (fun φ : ParamSpace m M ↦ limitRateH φ₀ φ.1) < ⊤ :=
      essInfOn_lt_top_of_measure_pos (by simp) _
    have hge_bot : ((-B : ℝ) : EReal) ≤
        essInfOn pi0 Set.univ (fun φ : ParamSpace m M ↦ limitRateH φ₀ φ.1) := by
      rw [essInfOn_def, essInf_eq_sSup]
      refine le_sSup ?_
      have hemp : {φ : ParamSpace m M |
          (limitRateH φ₀ φ.1 : EReal) < -((B : ℝ) : EReal)} = ∅ := by
        ext φ
        simp only [Set.mem_ofPred_eq, ← EReal.coe_neg, EReal.coe_lt_coe_iff,
          Set.mem_empty_iff_false, iff_false, not_lt]
        exact (abs_le.mp (abs_limitRateH_le hm hφ₀_low hφ₀_up φ)).1
      simp [hemp]
    have hne_bot : essInfOn pi0 Set.univ (fun φ : ParamSpace m M ↦ limitRateH φ₀ φ.1) ≠ ⊥ := by
      intro hbot
      rw [hbot] at hge_bot
      exact not_le_of_gt (EReal.bot_lt_coe (-B)) hge_bot
    exact ⟨(essInfOn pi0 Set.univ (fun φ : ParamSpace m M ↦ limitRateH φ₀ φ.1)).toReal,
      (EReal.coe_toReal hlt_top.ne hne_bot).symm⟩

private lemma abs_log_sub_le_of_ge {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ (1 / m) * |u - v| := by
  have hderiv : ∀ w ∈ Set.Ici m, HasDerivAt Real.log w⁻¹ w := fun w hw ↦
    Real.hasDerivAt_log (hm.trans_le hw).ne'
  have hbound : ∀ w ∈ Set.Ici m, ‖w⁻¹‖ ≤ 1 / m := fun w hw ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hm.trans_le hw)), one_div]
    exact inv_anti₀ hm hw
  rw [abs_sub_comm u v, abs_sub_comm (Real.log u) (Real.log v)]
  simpa only [Real.norm_eq_abs] using
    (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ (hderiv w hw).hasDerivWithinAt) hbound hu hv

private lemma abs_sqrt_div_sub_le {a m u v : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (hu : m ≤ u) (hv : m ≤ v) :
    |Real.sqrt (a / u) - Real.sqrt (a / v)| ≤
      (Real.sqrt a / (2 * m * Real.sqrt m)) * |u - v| := by
  have hu_pos : 0 < u := hm.trans_le hu
  have hv_pos : 0 < v := hm.trans_le hv
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hdiff_id : Real.sqrt (a / u) - Real.sqrt (a / v) =
      Real.sqrt a * (v - u) / (Real.sqrt u * Real.sqrt v * (Real.sqrt v + Real.sqrt u)) := by
    rw [Real.sqrt_div ha, Real.sqrt_div ha]
    have hsu_ne : Real.sqrt u ≠ 0 := hsu_pos.ne'
    have hsv_ne : Real.sqrt v ≠ 0 := hsv_pos.ne'
    have hsum_ne : Real.sqrt v + Real.sqrt u ≠ 0 := (add_pos hsv_pos hsu_pos).ne'
    have huv_sq : Real.sqrt v ^ 2 - Real.sqrt u ^ 2 = v - u := by
      rw [Real.sq_sqrt hv_pos.le, Real.sq_sqrt hu_pos.le]
    calc Real.sqrt a / Real.sqrt u - Real.sqrt a / Real.sqrt v
        = Real.sqrt a * (Real.sqrt v - Real.sqrt u) / (Real.sqrt u * Real.sqrt v) := by
          field_simp [hsu_ne, hsv_ne]
      _ = Real.sqrt a * (Real.sqrt v ^ 2 - Real.sqrt u ^ 2) /
            (Real.sqrt u * Real.sqrt v * (Real.sqrt v + Real.sqrt u)) := by
          field_simp [hsu_ne, hsv_ne, hsum_ne]; ring
      _ = Real.sqrt a * (v - u) /
            (Real.sqrt u * Real.sqrt v * (Real.sqrt v + Real.sqrt u)) := by
          rw [huv_sq]
  rw [hdiff_id, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg a), abs_sub_comm,
    abs_of_pos (mul_pos (mul_pos hsu_pos hsv_pos) (add_pos hsv_pos hsu_pos))]
  have hden_ge : 2 * m * Real.sqrt m ≤ Real.sqrt u * Real.sqrt v * (Real.sqrt v + Real.sqrt u) := by
    have h1 : Real.sqrt m ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
    have h2 : Real.sqrt m ≤ Real.sqrt v := Real.sqrt_le_sqrt hv
    have h3 : 2 * Real.sqrt m ≤ Real.sqrt v + Real.sqrt u := by linarith
    have h12 : m ≤ Real.sqrt u * Real.sqrt v := by
      calc m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
        _ ≤ Real.sqrt u * Real.sqrt v := mul_le_mul h1 h2 hsm_pos.le hsu_pos.le
    calc 2 * m * Real.sqrt m = m * (2 * Real.sqrt m) := by ring
      _ ≤ (Real.sqrt u * Real.sqrt v) * (Real.sqrt v + Real.sqrt u) :=
          mul_le_mul h12 h3 (by positivity) (mul_nonneg hsu_pos.le hsv_pos.le)
  calc Real.sqrt a * |u - v| / (Real.sqrt u * Real.sqrt v * (Real.sqrt v + Real.sqrt u))
      ≤ (Real.sqrt a * |u - v|) / (2 * m * Real.sqrt m) :=
        div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg a) (abs_nonneg _))
          (by positivity) hden_ge
    _ = (Real.sqrt a / (2 * m * Real.sqrt m)) * |u - v| := by ring

private lemma lipschitz_dev_correctedWhittle {Ω : Type*} {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (hpar : WorkingModelAssumptions φ_par) {m M : ℝ} (hm : 0 < m)
    (hφ₀_low : ∀ x : I, m ≤ φ₀ x) (hφ₀_up : ∀ x : I, φ₀ x ≤ M)
    (n : ℕ) (φ ψ : ParamSpace m M) (ω : Ω) :
    ‖((1 / (n : ℝ)) * Real.log (correctedWhittleProxy φ_par X n φ ω) + limitRateH φ₀ φ.1) -
      ((1 / (n : ℝ)) * Real.log (correctedWhittleProxy φ_par X n ψ ω) + limitRateH φ₀ ψ.1)‖ ≤
      (if n = 0 then ((M / m + 1) * M) / ((m / M) * m ^ 2) else
        (1 / 2 : ℝ) * (1 / m) +
          (1 / 2 : ℝ) * (‖φ_par‖ / ((2 * Real.pi * hpar.pos_lower.choose) * m ^ 2)) *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, X ((k.1 + 1 : ℕ) : ℤ) ω ^ 2) +
          ((M / m + 1) * M) / ((m / M) * m ^ 2)) * dist φ ψ := by
  have hβ_par : 0 < hpar.pos_lower.choose := hpar.pos_lower.choose_spec.1
  have hpar_low : ∀ x : I, hpar.pos_lower.choose ≤ φ_par x := hpar.pos_lower.choose_spec.2
  have hpar_pos : ∀ x : I, 0 < φ_par x := fun x ↦ hβ_par.trans_le (hpar_low x)
  let β_par : ℝ := hpar.pos_lower.choose
  let C_h : ℝ := ((M / m + 1) * M) / ((m / M) * m ^ 2)
  let C_q : ℝ := ‖φ_par‖ / ((2 * Real.pi * β_par) * m ^ 2)
  let Xnat : ℕ → Ω → ℝ := fun k ω ↦ X (k : ℤ) ω
  rw [Real.norm_eq_abs]
  rcases eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, Nat.cast_zero, div_zero, zero_mul, zero_add]
    exact abs_limitRateH_sub_le hm hφ₀_low hφ₀_up φ ψ
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [hn.ne', ↓reduceIte]
    let Q₁ : Matrix (Fin n) (Fin n) ℝ :=
      correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n
    let Q₂ : Matrix (Fin n) (Fin n) ℝ :=
      correctionMat φ_par ψ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par ψ.1 n
    let D₁ : ℝ := Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det
    let D₂ : ℝ := Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par ψ.1 n) ^ 2).det
    have hdev_diff :
        ((1 / (n : ℝ)) * Real.log (correctedWhittleProxy φ_par X n φ ω) + limitRateH φ₀ φ.1) -
          ((1 / (n : ℝ)) * Real.log (correctedWhittleProxy φ_par X n ψ ω) + limitRateH φ₀ ψ.1) =
        (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * (D₁ - D₂)) -
          (1 / 2 : ℝ) * ((n : ℝ)⁻¹ *
            (ProbabilityTheory.realQuadForm Q₁ (samplePrefix Xnat n ω) -
              ProbabilityTheory.realQuadForm Q₂ (samplePrefix Xnat n ω))) +
          (limitRateH φ₀ φ.1 - limitRateH φ₀ ψ.1) := by
      rw [correctedWhittleProxy_apply, correctedWhittleProxy_apply,
        logCorrectedWhittle_eq hpar (paramSpace_pos hm φ) n,
        logCorrectedWhittle_eq hpar (paramSpace_pos hm ψ) n, one_div]
      have hsp : (fun k : Fin n ↦ X ((k.1 + 1 : ℕ) : ℤ) ω) = samplePrefix Xnat n ω := rfl
      rw [hsp]
      dsimp only [D₁, D₂, Q₁, Q₂]
      ring
    have hpart_det : |(n : ℝ)⁻¹ * (D₁ - D₂)| ≤ (1 / m) * dist φ ψ := by
      have hGamma_pos : 0 < (workingCovMat φ_par n).det := (hpar.posDef_workingCovMat n).det_pos
      have hdet_C : ∀ η : ParamSpace m M,
          Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par η.1 n) ^ 2).det =
            -Real.log (workingCovMat φ_par n).det +
              ∑ i : Fin n, (Real.log (φ_par (projUnit (Matrix.freqGridNode n i))) -
                Real.log (η.1 (projUnit (Matrix.freqGridNode n i)))) := by
        intro η
        have hcsq := correctionMat_sq φ_par η.1 n (fun t ↦ (hpar_pos t).le)
          (fun t ↦ (paramSpace_pos hm η t).le)
        rw [Matrix.det_mul, hcsq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          Matrix.det_circulantOfGrid,
          Real.log_mul (inv_ne_zero hGamma_pos.ne')
            (Finset.prod_ne_zero_iff.mpr fun i _ ↦
              (div_pos (hpar_pos _) (paramSpace_pos hm η _)).ne'),
          Real.log_inv,
          Real.log_prod fun i _ ↦
            (div_pos (hpar_pos _) (paramSpace_pos hm η _)).ne']
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Real.log_div (hpar_pos _).ne' (paramSpace_pos hm η _).ne'
      dsimp only [D₁, D₂]
      rw [hdet_C φ, hdet_C ψ, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hsum_sub : (-Real.log (workingCovMat φ_par n).det +
          ∑ i : Fin n, (Real.log (φ_par (projUnit (Matrix.freqGridNode n i))) -
            Real.log (φ.1 (projUnit (Matrix.freqGridNode n i))))) -
          (-Real.log (workingCovMat φ_par n).det +
            ∑ i : Fin n, (Real.log (φ_par (projUnit (Matrix.freqGridNode n i))) -
              Real.log (ψ.1 (projUnit (Matrix.freqGridNode n i))))) =
          ∑ i : Fin n, (Real.log (ψ.1 (projUnit (Matrix.freqGridNode n i))) -
            Real.log (φ.1 (projUnit (Matrix.freqGridNode n i)))) := by
        have hcancel : ∀ a b c : ℝ, (-a + b) - (-a + c) = b - c := fun a b c ↦ by ring
        rw [hcancel, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [congrArg abs hsum_sub]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, (Real.log (ψ.1 (projUnit (Matrix.freqGridNode n i))) -
              Real.log (φ.1 (projUnit (Matrix.freqGridNode n i))))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |Real.log (ψ.1 (projUnit (Matrix.freqGridNode n i))) -
              Real.log (φ.1 (projUnit (Matrix.freqGridNode n i)))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ((1 / m) * dist φ ψ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr hn_pos.le)
            refine (abs_log_sub_le_of_ge hm (ψ.2.2 _) (φ.2.2 _)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_sub_comm]
            exact (Real.dist_eq _ _).symm.trans_le
              ((ContinuousMap.dist_apply_le_dist (f := φ.1) (g := ψ.1)
                (projUnit (Matrix.freqGridNode n i))).trans_eq (Subtype.dist_eq φ ψ).symm)
        _ = (1 / m) * dist φ ψ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hpart_quad : |(n : ℝ)⁻¹ *
        (ProbabilityTheory.realQuadForm Q₁ (samplePrefix Xnat n ω) -
          ProbabilityTheory.realQuadForm Q₂ (samplePrefix Xnat n ω))| ≤
        C_q * ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2) * dist φ ψ := by
      let C₁ := correctionMat φ_par φ.1 n
      let C₂ := correctionMat φ_par ψ.1 n
      let Ginv := (workingCovMat φ_par n)⁻¹
      have hC_diff : ‖C₁ - C₂‖ ≤ (Real.sqrt ‖φ_par‖ / (2 * m * Real.sqrt m)) * dist φ ψ := by
        have hsub_circ : C₁ - C₂ = Matrix.circulantOfGrid n
            (fun x ↦ Real.sqrt (φ_par (projUnit x) / φ.1 (projUnit x)) -
              Real.sqrt (φ_par (projUnit x) / ψ.1 (projUnit x))) :=
          (Matrix.circulantOfGrid_sub n _ _).symm
        rw [hsub_circ]
        refine Matrix.l2OpNorm_circulantOfGrid_le n _ fun x _ ↦ ?_
        refine (abs_sqrt_div_sub_le (hpar_pos _).le hm (φ.2.2 _) (ψ.2.2 _)).trans ?_
        have hpar_le : Real.sqrt (φ_par (projUnit x)) ≤ Real.sqrt ‖φ_par‖ :=
          Real.sqrt_le_sqrt ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm φ_par _))
        have hdist_x : |φ.1 (projUnit x) - ψ.1 (projUnit x)| ≤ dist φ ψ :=
          (Real.dist_eq _ _).symm.trans_le
            ((ContinuousMap.dist_apply_le_dist (f := φ.1) (g := ψ.1) (projUnit x)).trans_eq
              (Subtype.dist_eq φ ψ).symm)
        exact mul_le_mul (div_le_div_of_nonneg_right hpar_le (by positivity))
          hdist_x (abs_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      have hC_norm : ∀ η : ParamSpace m M,
          ‖correctionMat φ_par η.1 n‖ ≤ Real.sqrt ‖φ_par‖ / Real.sqrt m := by
        intro η
        refine Matrix.l2OpNorm_circulantOfGrid_le n _ fun x _ ↦ ?_
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (hpar_pos _).le]
        exact div_le_div₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm φ_par _)))
          (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt (η.2.2 _))
      have hG_norm : ‖Ginv‖ ≤ (2 * Real.pi * β_par)⁻¹ := by
        refine (Matrix.l2OpNorm_symmToeplitz_inv_le n hpar.summable_workingAutocovNat
          (by positivity : 0 < 2 * Real.pi * β_par) fun θ _ ↦ ?_).trans_eq (one_div _)
        exact wienerSymbol_workingAutocovNat_ge hpar hpar_low θ
      have hmat_diff : ‖Q₁ - Q₂‖ ≤ C_q * dist φ ψ := by
        change ‖C₁ * Ginv * C₁ - C₂ * Ginv * C₂‖ ≤ C_q * dist φ ψ
        have hsplit_m : C₁ * Ginv * C₁ - C₂ * Ginv * C₂ =
            (C₁ - C₂) * Ginv * C₁ + C₂ * Ginv * (C₁ - C₂) := by noncomm_ring
        have hterm1 : ‖(C₁ - C₂) * Ginv * C₁‖ ≤ (C_q / 2) * dist φ ψ := by
          calc ‖(C₁ - C₂) * Ginv * C₁‖
              ≤ ‖(C₁ - C₂) * Ginv‖ * ‖C₁‖ := norm_mul_le _ _
            _ ≤ (‖C₁ - C₂‖ * ‖Ginv‖) * ‖C₁‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ ((Real.sqrt ‖φ_par‖ / (2 * m * Real.sqrt m)) * dist φ ψ *
                  (2 * Real.pi * β_par)⁻¹) * (Real.sqrt ‖φ_par‖ / Real.sqrt m) :=
                mul_le_mul (mul_le_mul hC_diff hG_norm (norm_nonneg _) (by positivity))
                  (hC_norm φ) (norm_nonneg _) (by positivity)
            _ = ((Real.sqrt ‖φ_par‖ * Real.sqrt ‖φ_par‖) /
                  (2 * (2 * Real.pi * β_par) * m * (Real.sqrt m * Real.sqrt m))) * dist φ ψ := by
                ring
            _ = (C_q / 2) * dist φ ψ := by
                rw [Real.mul_self_sqrt (norm_nonneg _), Real.mul_self_sqrt hm.le]
                dsimp only [C_q]; ring
        have hterm2 : ‖C₂ * Ginv * (C₁ - C₂)‖ ≤ (C_q / 2) * dist φ ψ := by
          calc ‖C₂ * Ginv * (C₁ - C₂)‖
              ≤ ‖C₂ * Ginv‖ * ‖C₁ - C₂‖ := norm_mul_le _ _
            _ ≤ (‖C₂‖ * ‖Ginv‖) * ‖C₁ - C₂‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ ((Real.sqrt ‖φ_par‖ / Real.sqrt m) * (2 * Real.pi * β_par)⁻¹) *
                  ((Real.sqrt ‖φ_par‖ / (2 * m * Real.sqrt m)) * dist φ ψ) :=
                mul_le_mul (mul_le_mul (hC_norm ψ) hG_norm (norm_nonneg _) (by positivity))
                  hC_diff (norm_nonneg _) (by positivity)
            _ = ((Real.sqrt ‖φ_par‖ * Real.sqrt ‖φ_par‖) /
                  (2 * (2 * Real.pi * β_par) * m * (Real.sqrt m * Real.sqrt m))) * dist φ ψ := by
                ring
            _ = (C_q / 2) * dist φ ψ := by
                rw [Real.mul_self_sqrt (norm_nonneg _), Real.mul_self_sqrt hm.le]
                dsimp only [C_q]; ring
        rw [hsplit_m]
        calc ‖(C₁ - C₂) * Ginv * C₁ + C₂ * Ginv * (C₁ - C₂)‖
            ≤ ‖(C₁ - C₂) * Ginv * C₁‖ + ‖C₂ * Ginv * (C₁ - C₂)‖ := norm_add_le _ _
          _ ≤ (C_q / 2) * dist φ ψ + (C_q / 2) * dist φ ψ := add_le_add hterm1 hterm2
          _ = C_q * dist φ ψ := by ring
      have hqf_sub : ProbabilityTheory.realQuadForm Q₁ (samplePrefix Xnat n ω) -
          ProbabilityTheory.realQuadForm Q₂ (samplePrefix Xnat n ω) =
          ProbabilityTheory.realQuadForm (Q₁ - Q₂) (samplePrefix Xnat n ω) := by
        simp only [ProbabilityTheory.realQuadForm_apply, Matrix.sub_apply, sub_mul,
          Finset.sum_sub_distrib]
      rw [hqf_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |ProbabilityTheory.realQuadForm (Q₁ - Q₂) (samplePrefix Xnat n ω)|
          ≤ (n : ℝ)⁻¹ * (‖Q₁ - Q₂‖ * ∑ k : Fin n, samplePrefix Xnat n ω k ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
            have h0 := ProbabilityTheory.abs_bilinearForm_le
              (Q₁ - Q₂) (samplePrefix Xnat n ω) (samplePrefix Xnat n ω)
            rw [← ProbabilityTheory.realQuadForm_apply, mul_assoc] at h0
            refine h0.trans_eq ?_
            congr 1
            exact Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ (n : ℝ)⁻¹ * ((C_q * dist φ ψ) * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmat_diff
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (inv_nonneg.mpr hn_pos.le)
        _ = C_q * ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2) * dist φ ψ := by ring
    have hpart_h : |limitRateH φ₀ φ.1 - limitRateH φ₀ ψ.1| ≤ C_h * dist φ ψ :=
      abs_limitRateH_sub_le hm hφ₀_low hφ₀_up φ ψ
    rw [hdev_diff]
    let T₁ : ℝ := (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * (D₁ - D₂))
    let T₂ : ℝ := (1 / 2 : ℝ) * ((n : ℝ)⁻¹ *
      (ProbabilityTheory.realQuadForm Q₁ (samplePrefix Xnat n ω) -
        ProbabilityTheory.realQuadForm Q₂ (samplePrefix Xnat n ω)))
    let T₃ : ℝ := limitRateH φ₀ φ.1 - limitRateH φ₀ ψ.1
    change |T₁ - T₂ + T₃| ≤ _
    calc |T₁ - T₂ + T₃|
        ≤ |T₁ - T₂| + |T₃| := abs_add_le _ _
      _ ≤ |T₁| + |T₂| + |T₃| := add_le_add_left (abs_sub _ _) _
      _ ≤ (1 / 2 : ℝ) * ((1 / m) * dist φ ψ) +
          (1 / 2 : ℝ) * (C_q * ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2) * dist φ ψ) +
          C_h * dist φ ψ := by
          have habs1 : |T₁| ≤ (1 / 2 : ℝ) * ((1 / m) * dist φ ψ) := by
            dsimp only [T₁]
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul_of_nonneg_left hpart_det (by positivity)
          have habs2 : |T₂| ≤
              (1 / 2 : ℝ) * (C_q * ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2) * dist φ ψ) := by
            dsimp only [T₂]
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul_of_nonneg_left hpart_quad (by positivity)
          exact add_le_add (add_le_add habs1 habs2) hpart_h
      _ = ((1 / 2 : ℝ) * (1 / m) +
            (1 / 2 : ℝ) * C_q * ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2) + C_h) *
            dist φ ψ := by ring

/-- Verification of `Assumptions23` for the corrected Whittle proxy model (`Section 5`). -/
theorem assumptions23_correctedWhittle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (hX : TimeSeriesAssumptions X P φ₀) (hpar : WorkingModelAssumptions φ_par)
    {m M : ℝ} (hm : 0 < m)
    (hφ₀_low : ∀ x : I, m ≤ φ₀ x) (hφ₀_up : ∀ x : I, φ₀ x ≤ M) :
    Assumptions23 P (fun k ω ↦ X (k : ℤ) ω) (correctedWhittleProxy φ_par X)
      (fun φ : ParamSpace m M ↦ limitRateH φ₀ φ.1) := by
  let _ : CompactSpace (ParamSpace m M) := proposition_3_1 m M
  let β_par : ℝ := hpar.pos_lower.choose
  have hβ_par : 0 < β_par := hpar.pos_lower.choose_spec.1
  have hpar_low : ∀ x : I, β_par ≤ φ_par x := hpar.pos_lower.choose_spec.2
  have hpar_pos : ∀ x : I, 0 < φ_par x := fun x ↦ hβ_par.trans_le (hpar_low x)
  have hX_memLp : ∀ k : ℤ, MemLp (X k) 2 P := fun k ↦
    (ProbabilityTheory.identDistrib_of_isTwoSidedStationary hX.stationary k).symm.memLp_snd
      hX.memLp_sq
  let Xnat : ℕ → Ω → ℝ := fun k ω ↦ X (k : ℤ) ω
  let R : ℕ → ParamSpace m M → Ω → ℝ := correctedWhittleProxy φ_par X
  let h : ParamSpace m M → ℝ := fun φ ↦ limitRateH φ₀ φ.1
  let dev : ℕ → ParamSpace m M → Ω → ℝ := fun n φ ω ↦ (1 / (n : ℝ)) * Real.log (R n φ ω) + h φ
  have hdev_cont_φ : ∀ n : ℕ, ∀ ω : Ω, Continuous fun φ : ParamSpace m M ↦ dev n φ ω := by
    intro n ω
    have hmat_cont : Continuous fun φ : ParamSpace m M ↦ correctionMat φ_par φ.1 n := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [correctionMat_def, freqDiagMat_def, Matrix.freqGridDiag_def, Matrix.mul_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero]
      refine continuous_sum_univ fun k ↦
        (continuous_sum_univ fun l ↦ ?_).mul continuous_const
      split_ifs with hlk
      · refine continuous_const.mul (Continuous.sqrt ?_)
        refine continuous_const.div ?_ fun φ ↦ (paramSpace_pos hm φ _).ne'
        exact (continuous_eval_const _).comp continuous_subtype_val
      · exact continuous_const
    have hdet_pos : ∀ φ : ParamSpace m M,
        0 < ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det := by
      intro φ
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_pow]
      exact mul_pos (inv_pos.mpr (hpar.posDef_workingCovMat n).det_pos)
        (pow_pos (posDef_correctionMat φ_par φ.1 n hpar_pos (paramSpace_pos hm φ)).det_pos 2)
    have hlogR_cont : Continuous fun φ : ParamSpace m M ↦ Real.log (R n φ ω) := by
      have heq : (fun φ : ParamSpace m M ↦ Real.log (R n φ ω)) = fun φ : ParamSpace m M ↦
          -(n : ℝ) * Real.log (2 * Real.pi) / 2 +
            (1 / 2 : ℝ) *
              Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det -
            (1 / 2 : ℝ) * realQuadForm
              (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n)
              (samplePrefix Xnat n ω) := by
        funext φ
        exact logCorrectedWhittle_eq hpar (paramSpace_pos hm φ) n (samplePrefix Xnat n ω)
      rw [heq]
      refine (continuous_const.add (continuous_const.mul
        (((continuous_const.mul (hmat_cont.pow 2)).matrix_det).log
          fun φ ↦ (hdet_pos φ).ne'))).sub (continuous_const.mul ?_)
      simp only [ProbabilityTheory.realQuadForm_apply]
      refine continuous_sum_univ fun i ↦
        continuous_sum_univ fun j ↦ ?_
      have hij : Continuous fun φ : ParamSpace m M ↦
          (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
            correctionMat φ_par φ.1 n) i j :=
        (continuous_apply j).comp ((continuous_apply i).comp
          ((hmat_cont.mul continuous_const).mul hmat_cont))
      exact (hij.mul continuous_const).mul continuous_const
    let C₀ : ℝ := ((M / m + 1) * M) / ((m / M) * m ^ 2)
    have hC₀ : 0 ≤ C₀ := by
      have hM : 0 < M := hm.trans_le ((hφ₀_low 0).trans (hφ₀_up 0))
      dsimp only [C₀]; positivity
    have hh_cont : Continuous h :=
      (LipschitzWith.of_dist_le_mul (K := ⟨C₀, hC₀⟩) fun ξ ψ ↦ by
        rw [Real.dist_eq]
        exact abs_limitRateH_sub_le hm hφ₀_low hφ₀_up ξ ψ).continuous
    exact (continuous_const.mul hlogR_cont).add hh_cont
  have hdev_meas_ω : ∀ n : ℕ, ∀ φ : ParamSpace m M,
      Measurable[sigmaSample Xnat n] (fun ω ↦ dev n φ ω) := by
    intro n φ
    have heq : (fun ω ↦ dev n φ ω) = fun ω ↦
        (1 / (n : ℝ)) * (-(n : ℝ) * Real.log (2 * Real.pi) / 2 +
          (1 / 2 : ℝ) * Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det -
          (1 / 2 : ℝ) * realQuadForm
            (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n)
            (samplePrefix Xnat n ω)) + h φ := by
      funext ω
      dsimp only [dev, R]
      rw [correctedWhittleProxy_apply]
      congr 2
      exact logCorrectedWhittle_eq hpar (paramSpace_pos hm φ) n (samplePrefix Xnat n ω)
    rw [heq]
    have hqf_meas : Measurable[sigmaSample Xnat n] (fun ω ↦ realQuadForm
        (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n)
        (samplePrefix Xnat n ω)) := by
      simp only [ProbabilityTheory.realQuadForm_apply]
      refine Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_const.mul ((measurable_pi_apply i).comp (measurable_samplePrefix Xnat n))).mul
            ((measurable_pi_apply j).comp (measurable_samplePrefix Xnat n))
    exact (measurable_const.mul ((measurable_const.sub (measurable_const.mul hqf_meas)))).add
      measurable_const
  refine ⟨fun n _ ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (ParamSpace m M)
    have hsup_eq : ∀ ω : Ω,
        (⨆ φ : ParamSpace m M, ((|dev n φ ω| : ℝ) : EReal)) =
          ⨆ φ : D, ((|dev n φ.1 ω| : ℝ) : EReal) := by
      intro ω
      have hcont_er : Continuous fun φ : ParamSpace m M ↦ ((|dev n φ ω| : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (continuous_abs.comp (hdev_cont_φ n ω))
      refine le_antisymm (iSup_le fun φ ↦ ?_)
        (iSup_le fun φ ↦ le_iSup (f := fun ψ : ParamSpace m M ↦ ((|dev n ψ ω| : ℝ) : EReal)) φ.1)
      refine le_of_forall_lt fun c hc ↦ ?_
      have hopen : IsOpen {ψ : ParamSpace m M | c < ((|dev n ψ ω| : ℝ) : EReal)} :=
        isOpen_lt continuous_const hcont_er
      obtain ⟨ψ, hψ_mem, hψD⟩ := hD_dense.inter_open_nonempty _ hopen ⟨φ, hc⟩
      exact hψ_mem.trans_le
        (le_iSup (f := fun η : D ↦ ((|dev n η.1 ω| : ℝ) : EReal)) ⟨ψ, hψD⟩)
    have hrew : (fun ω : Ω ↦ ⨆ φ : ParamSpace m M, ((|dev n φ ω| : ℝ) : EReal)) =
        fun ω : Ω ↦ ⨆ φ : D, ((|dev n φ.1 ω| : ℝ) : EReal) := funext hsup_eq
    have : Countable D := hD_count.to_subtype
    rw [hrew]
    exact Measurable.iSup fun φ : D ↦
      measurable_coe_real_ereal.comp (continuous_norm.measurable.comp (hdev_meas_ω n φ.1))
  · have h_pt : ∀ φ : ParamSpace m M,
        TendstoInMeasure P (fun n ω ↦ dev n φ ω) atTop (0 : Ω → ℝ) := by
      intro φ
      let K_Q : ℝ := (‖φ_par‖ / m) * (2 * Real.pi * β_par)⁻¹ + 1
      have hK_Q_pos : 0 < K_Q := by dsimp only [K_Q]; positivity
      let A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ := fun n ↦
        K_Q⁻¹ • (correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n)
      have hA_norm : ∀ n : ℕ, ‖A n‖ ≤ 1 := by
        intro n
        have hC_norm : ‖correctionMat φ_par φ.1 n‖ ≤ Real.sqrt (‖φ_par‖ / m) := by
          refine Matrix.l2OpNorm_circulantOfGrid_le n _ fun x _ ↦ ?_
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (div_le_div₀ (norm_nonneg _)
            ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm φ_par _)) hm (φ.2.2 _))
        have hG_norm : ‖(workingCovMat φ_par n)⁻¹‖ ≤ (2 * Real.pi * β_par)⁻¹ := by
          refine (Matrix.l2OpNorm_symmToeplitz_inv_le n hpar.summable_workingAutocovNat
            (by positivity : 0 < 2 * Real.pi * β_par) fun θ _ ↦ ?_).trans_eq (one_div _)
          exact wienerSymbol_workingAutocovNat_ge hpar hpar_low θ
        have hprod_norm : ‖correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
            correctionMat φ_par φ.1 n‖ ≤ K_Q := by
          calc ‖correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ *
                  correctionMat φ_par φ.1 n‖
              ≤ ‖correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹‖ *
                  ‖correctionMat φ_par φ.1 n‖ := norm_mul_le _ _
            _ ≤ (‖correctionMat φ_par φ.1 n‖ * ‖(workingCovMat φ_par n)⁻¹‖) *
                  ‖correctionMat φ_par φ.1 n‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ (Real.sqrt (‖φ_par‖ / m) * (2 * Real.pi * β_par)⁻¹) *
                  Real.sqrt (‖φ_par‖ / m) :=
                mul_le_mul (mul_le_mul hC_norm hG_norm (norm_nonneg _) (Real.sqrt_nonneg _))
                  hC_norm (norm_nonneg _) (by positivity)
            _ = (Real.sqrt (‖φ_par‖ / m) * Real.sqrt (‖φ_par‖ / m)) *
                  (2 * Real.pi * β_par)⁻¹ := by ring
            _ = (‖φ_par‖ / m) * (2 * Real.pi * β_par)⁻¹ := by
                rw [Real.mul_self_sqrt (div_nonneg (norm_nonneg _) hm.le)]
            _ ≤ K_Q := by dsimp only [K_Q]; linarith
        dsimp only [A]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_Q_pos)]
        exact (mul_le_mul_of_nonneg_left hprod_norm (inv_nonneg.mpr hK_Q_pos.le)).trans_eq
          (inv_mul_cancel₀ hK_Q_pos.ne')
      have hyaskov := ProbabilityTheory.tendstoInMeasure_quadraticForm_sub_expectation
        hX.stationary hX.memLp_sq hX.regular.1 hX.regular.2 A hA_norm
      have hexp_lim := tendsto_neg_div_card_expect_logCorrectedWhittle hX hpar hm φ
      rw [tendstoInMeasure_iff_norm] at hyaskov ⊢
      intro δ hδ
      simp_rw [ENNReal.tendsto_nhds_zero] at hyaskov ⊢
      intro η hη
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hexp_lim (δ / 2) (by positivity)
      have hN₂_ev := hyaskov (δ / (K_Q + 1)) (by positivity) η hη
      filter_upwards [eventually_ge_atTop (max N₁ 1), hN₂_ev] with n hn hn₂
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hnN₁ : N₁ ≤ n := le_of_max_le_left hn
      have hdet_bound : |-(n : ℝ)⁻¹ * ∫ ω', Real.log (R n φ ω') ∂P - h φ| < δ / 2 := by
        simpa only [Real.dist_eq] using hN₁ n hnN₁
      have hid_shift : IdentDistrib
          (fun ω' ↦ ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X (i.1 : ℤ) ω'))
          (fun ω' ↦ ProbabilityTheory.realQuadForm (A n)
            (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω')) P P := by
        let g : (ℤ → ℝ) → ℝ := fun path ↦
          ProbabilityTheory.realQuadForm (A n) fun i : Fin n ↦ path (i.1 : ℤ)
        have hg : Measurable g := by
          simp only [g, ProbabilityTheory.realQuadForm_apply]
          exact Finset.measurable_sum Finset.univ fun i _ ↦
            Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_const.mul (measurable_pi_apply _)).mul (measurable_pi_apply _)
        have hid0 : IdentDistrib (fun ω' ↦ g (fun s ↦ X (s + 1) ω'))
            (fun ω' ↦ g (fun s ↦ X s ω')) P P := by
          refine ⟨(hg.comp (Measurable.of_eval fun s ↦ hX.stationary.1 (s + 1))).aemeasurable,
            (hg.comp hX.stationary.measurable_path).aemeasurable, ?_⟩
          have hc1 : (fun ω' ↦ g (fun s ↦ X (s + 1) ω')) = g ∘ (fun ω' s ↦ X (s + 1) ω') := rfl
          have hc2 : (fun ω' ↦ g (fun s ↦ X s ω')) = g ∘ (fun ω' s ↦ X s ω') := rfl
          rw [hc1, hc2,
            ← Measure.map_map hg (Measurable.of_eval fun s ↦ hX.stationary.1 (s + 1)),
            ← Measure.map_map hg hX.stationary.measurable_path, hX.stationary.2 1]
        have heq_g : (fun ω' ↦ g (fun s ↦ X (s + 1) ω')) =
            fun ω' ↦ ProbabilityTheory.realQuadForm (A n)
              (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') := by
          funext ω'
          simp only [g, ProbabilityTheory.realQuadForm_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2
        rw [heq_g] at hid0
        exact hid0.symm
      have hsub_meas : {ω : Ω | δ ≤ ‖dev n φ ω - (0 : Ω → ℝ) ω‖} ⊆
          {ω : Ω | δ / (K_Q + 1) ≤ ‖(n : ℝ)⁻¹ *
            (ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) -
              ∫ ω', ProbabilityTheory.realQuadForm (A n)
                (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') ∂P) -
            (0 : Ω → ℝ) ω‖} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
        let Qmat : Matrix (Fin n) (Fin n) ℝ :=
          correctionMat φ_par φ.1 n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ.1 n
        have hlog_eq : ∀ ω' : Ω, Real.log (R n φ ω') =
            -(n : ℝ) * Real.log (2 * Real.pi) / 2 +
              (1 / 2 : ℝ) *
                Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ.1 n) ^ 2).det -
              (1 / 2 : ℝ) * ProbabilityTheory.realQuadForm Qmat
                (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') := fun ω' ↦ by
          dsimp only [R]
          rw [correctedWhittleProxy_apply]
          exact logCorrectedWhittle_eq hpar (paramSpace_pos hm φ) n
            (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω')
        have hquad_int : Integrable (fun ω' ↦ ProbabilityTheory.realQuadForm Qmat
            (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω')) P :=
          ProbabilityTheory.integrable_realQuadForm_of_memLp Qmat fun _ ↦ hX_memLp _
        have hdev_split : dev n φ ω =
            ((1 / (n : ℝ)) * Real.log (R n φ ω) - (1 / (n : ℝ)) * ∫ ω', Real.log (R n φ ω') ∂P) -
              (-(n : ℝ)⁻¹ * ∫ ω', Real.log (R n φ ω') ∂P - h φ) := by
          dsimp only [dev]; rw [one_div]; ring
        have hcentered_eq : (1 / (n : ℝ)) * Real.log (R n φ ω) -
            (1 / (n : ℝ)) * ∫ ω', Real.log (R n φ ω') ∂P =
            -(K_Q / 2) * ((n : ℝ)⁻¹ *
              (ProbabilityTheory.realQuadForm (A n)
                (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) -
                ∫ ω', ProbabilityTheory.realQuadForm (A n)
                  (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') ∂P)) := by
          simp_rw [hlog_eq]
          rw [integral_sub (integrable_const _) (hquad_int.const_mul (1 / 2 : ℝ)),
            integral_const, probReal_univ, one_smul, integral_const_mul]
          have hA_scale : ∀ x : Fin n → ℝ,
              ProbabilityTheory.realQuadForm (A n) x =
                K_Q⁻¹ * ProbabilityTheory.realQuadForm Qmat x := by
            intro x
            simp only [A, ProbabilityTheory.realQuadForm_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [hA_scale]
          rw [integral_const_mul, one_div]
          field_simp [hK_Q_pos.ne']
          ring
        have htri : |dev n φ ω| ≤
            |(1 / (n : ℝ)) * Real.log (R n φ ω) - (1 / (n : ℝ)) * ∫ ω', Real.log (R n φ ω') ∂P| +
            |-(n : ℝ)⁻¹ * ∫ ω', Real.log (R n φ ω') ∂P - h φ| := by
          rw [hdev_split]; exact abs_sub _ _
        have h1_gt : δ / 2 < |(1 / (n : ℝ)) * Real.log (R n φ ω) -
            (1 / (n : ℝ)) * ∫ ω', Real.log (R n φ ω') ∂P| := by linarith
        rw [hcentered_eq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < K_Q / 2)] at h1_gt
        have h2 : δ ≤ (K_Q + 1) * |(n : ℝ)⁻¹ *
            (ProbabilityTheory.realQuadForm (A n)
              (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) -
              ∫ ω', ProbabilityTheory.realQuadForm (A n)
                (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') ∂P)| := by
          nlinarith [abs_nonneg ((n : ℝ)⁻¹ *
            (ProbabilityTheory.realQuadForm (A n)
              (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) -
              ∫ ω', ProbabilityTheory.realQuadForm (A n)
                (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') ∂P))]
        exact (div_le_iff₀' (by positivity)).mpr h2
      have hmeas_eq : P {ω : Ω | δ / (K_Q + 1) ≤ ‖(n : ℝ)⁻¹ *
            (ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) -
              ∫ ω', ProbabilityTheory.realQuadForm (A n)
                (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') ∂P) -
            (0 : Ω → ℝ) ω‖} =
          P {ω : Ω | δ / (K_Q + 1) ≤ ‖(n : ℝ)⁻¹ *
            (ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X (i.1 : ℤ) ω) -
              ∫ ω', ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X (i.1 : ℤ) ω') ∂P) -
            (0 : Ω → ℝ) ω‖} := by
        have hnorm_id : IdentDistrib
            (fun ω : Ω ↦ ‖(n : ℝ)⁻¹ *
              (ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X (i.1 : ℤ) ω) -
                ∫ ω', ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X (i.1 : ℤ) ω') ∂P) -
              (0 : Ω → ℝ) ω‖)
            (fun ω : Ω ↦ ‖(n : ℝ)⁻¹ *
              (ProbabilityTheory.realQuadForm (A n) (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω) -
                ∫ ω', ProbabilityTheory.realQuadForm (A n)
                  (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') ∂P) -
              (0 : Ω → ℝ) ω‖) P P := by
          simpa only [Pi.zero_apply, sub_zero, hid_shift.integral_eq] using
            ((hid_shift.sub_const (∫ ω', ProbabilityTheory.realQuadForm (A n)
              (fun i : Fin n ↦ X ((i.1 + 1 : ℕ) : ℤ) ω') ∂P)).const_mul (n : ℝ)⁻¹).norm
        exact (hnorm_id.measure_mem_eq measurableSet_Ici).symm
      exact (measure_mono hsub_meas).trans (hmeas_eq.trans_le hn₂)
    let C_h : ℝ := ((M / m + 1) * M) / ((m / M) * m ^ 2)
    let C_q : ℝ := ‖φ_par‖ / ((2 * Real.pi * β_par) * m ^ 2)
    have hM_pos : 0 < M := hm.trans_le ((hφ₀_low 0).trans (hφ₀_up 0))
    have hCh_nn : 0 ≤ C_h := by dsimp only [C_h]; positivity
    have hCq_nn : 0 ≤ C_q := by dsimp only [C_q]; positivity
    let L_mod : ℕ → Ω → ℝ := fun n ω ↦
      if n = 0 then C_h else
        (1 / 2 : ℝ) * (1 / m) +
          (1 / 2 : ℝ) * C_q * ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2) + C_h
    have hL_nonneg : ∀ n ω, 0 ≤ L_mod n ω := by
      intro n ω
      dsimp only [L_mod]
      split_ifs with hn0
      · exact hCh_nn
      · have hsum : 0 ≤ ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        positivity
    have hL_tight : ProbabilityTheory.IsTightFamily P atTop L_mod := by
      rw [ProbabilityTheory.isTightFamily_iff_ennreal]
      intro η hη
      by_cases hη_top : η = ⊤
      · refine ⟨0, le_rfl, Eventually.of_forall fun n ↦ hη_top ▸ le_top⟩
      · have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
        let σ₂ : ℝ := ∫ ω, X 0 ω ^ 2 ∂P
        have hσ₂_nn : 0 ≤ σ₂ := integral_nonneg fun _ ↦ sq_nonneg _
        let E_bd : ℝ := (1 / 2 : ℝ) * (1 / m) + (1 / 2 : ℝ) * C_q * σ₂ + C_h + 1
        have hE_bd_pos : 0 < E_bd := by dsimp only [E_bd]; positivity
        refine ⟨E_bd / η.toReal + 1, by positivity, Eventually.of_forall fun n ↦ ?_⟩
        let K_b : ℝ := E_bd / η.toReal + 1
        have hK_b_pos : 0 < K_b := by dsimp only [K_b]; positivity
        have hquad_term_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * C_q *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2)) P :=
          ((integrable_finsetSum Finset.univ fun k _ ↦
            (hX_memLp _).integrable_sq).const_mul ((n : ℝ)⁻¹)).const_mul ((1 / 2 : ℝ) * C_q)
        have hleft_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * (1 / m) +
            (1 / 2 : ℝ) * C_q * ((n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2)) P :=
          (integrable_const ((1 / 2 : ℝ) * (1 / m))).add hquad_term_int
        have hL_int : Integrable (L_mod n) P := by
          dsimp only [L_mod]
          split_ifs with hn0
          · exact integrable_const _
          · exact hleft_int.add (integrable_const C_h)
        have hL_exp : ∫ ω, L_mod n ω ∂P ≤ E_bd := by
          dsimp only [L_mod]
          split_ifs with hn0
          · rw [integral_const, probReal_univ, one_smul]
            have h1 : 0 ≤ (1 / 2 : ℝ) * (1 / m) := by positivity
            have h2 : 0 ≤ (1 / 2 : ℝ) * C_q * σ₂ := by positivity
            dsimp only [E_bd]; linarith
          · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
            have hsum_eq : (∫ ω, (n : ℝ)⁻¹ * ∑ k : Fin n, Xnat (k.1 + 1) ω ^ 2 ∂P) = σ₂ := by
              rw [integral_const_mul,
                integral_finsetSum Finset.univ fun k _ ↦ (hX_memLp _).integrable_sq]
              have hterm : ∀ k : Fin n, ∫ ω, Xnat (k.1 + 1) ω ^ 2 ∂P = σ₂ := fun k ↦ by
                have hid := ProbabilityTheory.identDistrib_of_isTwoSidedStationary
                  hX.stationary ((k.1 + 1 : ℕ) : ℤ)
                simpa [Xnat, σ₂] using hid.sq.integral_eq
              have hsum_card : (∑ k : Fin n, ∫ ω, Xnat (k.1 + 1) ω ^ 2 ∂P) = (n : ℝ) * σ₂ := by
                rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_fin,
                  nsmul_eq_mul]
              rw [hsum_card]
              field_simp [hn_pos.ne']
            rw [integral_add hleft_int (integrable_const C_h),
              integral_add (integrable_const _) hquad_term_int,
              integral_const, integral_const, integral_const_mul, probReal_univ, one_smul,
              one_smul, hsum_eq]
            dsimp only [E_bd]; linarith
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hL_nonneg n)) hL_int K_b
        have habs_eq : {ω | K_b < |L_mod n ω|} ⊆ {ω | K_b ≤ L_mod n ω} := fun ω hω ↦ by
          rw [Set.mem_ofPred_eq, abs_of_nonneg (hL_nonneg n ω)] at hω
          exact hω.le
        have hp_ne : P {ω | K_b ≤ L_mod n ω} ≠ ⊤ := measure_ne_top P _
        have htoReal_le : (P {ω | K_b ≤ L_mod n ω}).toReal ≤ η.toReal := by
          have h1 : K_b * (P {ω | K_b ≤ L_mod n ω}).toReal ≤ E_bd := hmarkov.trans hL_exp
          have h2 : K_b * (P {ω | K_b ≤ L_mod n ω}).toReal < K_b * η.toReal := by
            have hKη : K_b * η.toReal = E_bd + η.toReal := by
              dsimp only [K_b]; field_simp [hη_pos.ne']
            linarith
          exact ((mul_lt_mul_iff_right₀ hK_b_pos).mp h2).le
        refine (measure_mono habs_eq).trans ?_
        rw [← ENNReal.ofReal_toReal hp_ne, ← ENNReal.ofReal_toReal hη_top]
        exact ENNReal.ofReal_le_ofReal htoReal_le
    have hL_lip : ∀ n : ℕ, ∀ φ ψ : ParamSpace m M, ∀ ω : Ω,
        ‖dev n φ ω - dev n ψ ω‖ ≤ L_mod n ω * dist φ ψ :=
      fun n φ ψ ω ↦ lipschitz_dev_correctedWhittle hpar hm hφ₀_low hφ₀_up n φ ψ ω
    have hunif :=
      ProbabilityTheory.tendstoInMeasure_iSup_of_lipschitz_tight dev h_pt hL_tight hL_lip
    rw [tendstoInMeasure_iff_norm] at hunif
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hunif ε hε)
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ measure_mono ?_)
    intro ω hlt
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hlt ⊢
    have hsup_nn : 0 ≤ ⨆ φ : ParamSpace m M, |dev n φ ω| :=
      Real.iSup_nonneg fun _ ↦ abs_nonneg _
    rw [abs_of_nonneg hsup_nn]
    obtain ⟨φ, hφ_gt⟩ := lt_iSup_iff.mp hlt
    have hbdd : BddAbove (Set.range fun ψ : ParamSpace m M ↦ |dev n ψ ω|) := by
      rcases isEmpty_or_nonempty (ParamSpace m M) with hemp | _
      · exact ⟨0, by rintro _ ⟨ψ, _⟩; exact False.elim (hemp.false ψ)⟩
      · obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image
          (continuous_abs.comp (hdev_cont_φ n ω)).continuousOn
        exact ⟨C, by rintro _ ⟨ψ, rfl⟩; exact hC ⟨ψ, Set.mem_univ ψ, rfl⟩⟩
    exact (EReal.coe_lt_coe_iff.mp hφ_gt).le.trans (le_ciSup hbdd φ)

end AssumptionsVerification

end Papers.arxiv_2103_01357
