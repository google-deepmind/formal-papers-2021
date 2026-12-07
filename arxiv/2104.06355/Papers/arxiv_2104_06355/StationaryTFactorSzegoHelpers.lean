module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import Papers.arxiv_2104_06355.ToeplitzInvApprox
public import Papers.arxiv_2104_06355.ToeplitzSzegoBridge

import PaperLib.Analysis.Matrix.LogDet

/-!
# Bounded Szegő and Trace Helpers for `StationaryTFactorSzego`

Helper lemmas (bounded `tFactor` Szegő limit and Parseval trace bounds for
`Matrix.realToeplitzSymbol`) supporting `Papers/arxiv_2104_06355/StationaryTFactorSzego.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

private lemma neg_pi_le_pi_sfh : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma integrableOn_log_Icc_of_bounds {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g ω ∈ Set.Icc a b) :
    IntegrableOn (fun ω ↦ Real.log (g ω)) (Set.Icc (-Real.pi) Real.pi) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (g ω))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    AEMeasurable.aestronglyMeasurable (Real.measurable_log.comp_aemeasurable hg.aemeasurable)
  refine Integrable.of_bound hmeas (max |Real.log a| |Real.log b|) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
  have hmem := hbnd ω hω
  have hlow : Real.log a ≤ Real.log (g ω) := Real.log_le_log ha hmem.1
  have hupp : Real.log (g ω) ≤ Real.log b :=
    Real.log_le_log (ha.trans_le hmem.1) hmem.2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|],
    by linarith [le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|]⟩

theorem tendsto_log_tFactor_realToeplitzSymbol_div_n_of_bounds {fS fK : ℝ → ℝ}
    {mS MS mK MK : ℝ} (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω)
    (hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc mK MK) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (tFactor (Matrix.realToeplitzSymbol n fS) (Matrix.realToeplitzSymbol n fK)))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * stationaryFFactor fS fK)) := by
  have hS_pd (n : ℕ) : (Matrix.realToeplitzSymbol n fS).PosDef :=
    posDef_realToeplitzSymbol_of_bounds hmS hfS hbndS
  let B : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦
    (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
  have hB_herm (n : ℕ) : (B n).IsHermitian :=
    isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS hbndS
  have hB_eig (n : ℕ) (i : Fin n) :
      (hB_herm n).eigenvalues i ∈ Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS hbndS hfK hbndK i
  have hB_pd (n : ℕ) : (B n).PosDef :=
    (hB_herm n).posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB_eig n i).1]
  let f1S : ℝ → ℝ := fun ω ↦ 1 + fS ω
  have hf1S_int : IntegrableOn f1S (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hfS
  have heven1S : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f1S (-ω) = f1S ω := fun ω hω ↦ by
    simp only [f1S, hevenS ω hω]
  have hbnd1S : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f1S ω ∈ Set.Icc (1 + mS) (1 + MS) :=
    fun ω hω ↦ ⟨by linarith [(hbndS ω hω).1], by linarith [(hbndS ω hω).2]⟩
  have hS1_pd (n : ℕ) : (1 + Matrix.realToeplitzSymbol n fS).PosDef :=
    posDef_one_add_of_posSemidef (hS_pd n).posSemidef
  have hlim_S := tendsto_log_det_realToeplitzSymbol_div_n hmS hmSK hfS hevenS hbndS
  have hlim_1S := tendsto_log_det_realToeplitzSymbol_div_n
    (by linarith : 0 < 1 + mS) (by linarith : 1 + mS ≤ 1 + MS) hf1S_int heven1S hbnd1S
  let gB : ℝ → ℝ := fun ω ↦ (fS ω)⁻¹ + 2 + fK ω
  have hgB_int : IntegrableOn gB (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    have hinv : IntegrableOn (fun ω ↦ (fS ω)⁻¹) (Set.Icc (-Real.pi) Real.pi) volume := by
      refine Integrable.of_bound
        hfS.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable mS⁻¹ ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hmS.trans_le (hbndS ω hω).1))]
      exact inv_anti₀ hmS (hbndS ω hω).1
    exact (hinv.add (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne))).add hfK
  have hgB_bnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, gB ω ∈ Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK) := by
    intro ω hω
    have hS0 : 0 < fS ω := hmS.trans_le (hbndS ω hω).1
    have hSinv : (fS ω)⁻¹ ≤ mS⁻¹ := inv_anti₀ hmS (hbndS ω hω).1
    have hSinv_pos : 0 < (fS ω)⁻¹ := inv_pos.mpr hS0
    have hK0 : 0 ≤ fK ω := hmK.trans (hbndK ω hω).1
    exact ⟨by linarith, by linarith [(hbndK ω hω).2]⟩
  have hm_le_B : (2 : ℝ) ≤ mS⁻¹ + 2 + MK := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    have h := hgB_bnd 0 h0
    exact h.1.trans h.2
  have hlogB_cont : ContinuousOn Real.log (Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK)) := fun x hx ↦
    (Real.continuousAt_log (by linarith [hx.1] : x ≠ 0)).continuousWithinAt
  have hdistB := hasSymbolEigenvalueDist_inv_add_two_add_realToeplitzSymbol
    hmS hmSK hfS hevenS hbndS hfK hevenK
  have hdistB' : Matrix.HasSymbolEigenvalueDist atTop id
      (fun n ↦ (B n).map Complex.ofReal) (MeasureTheory.symmPiBox 1)
      (fun θ ↦ (gB (θ 0) : ℂ)) := by
    convert hdistB using 2
    simp only [gB]; push_cast; rfl
  have hlim_B_raw := tendsto_avg_hermitian_comp_of_hasSymbolEigenvalueDist
    hB_herm hgB_int hdistB' hm_le_B (Eventually.of_forall hB_eig) hgB_bnd hlogB_cont
  have hlim_B : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (B n).det) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω))) := by
    refine hlim_B_raw.congr fun n ↦ ?_
    have hdet : (B n).det = ∏ i : Fin n, (hB_herm n).eigenvalues i := by
      simpa using (hB_herm n).det_eq_prod_eigenvalues
    rw [hdet, Real.log_prod fun i _ ↦
      (by linarith [(hB_eig n i).1] : (hB_herm n).eigenvalues i ≠ 0)]
  have hlogS_int : IntegrableOn (fun ω ↦ Real.log (fS ω)) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_log_Icc_of_bounds hmS hfS hbndS
  have hlogB_int : IntegrableOn (fun ω ↦ Real.log (gB ω)) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_log_Icc_of_bounds (by norm_num) hgB_int hgB_bnd
  have hlog1S_int :
      IntegrableOn (fun ω ↦ Real.log (f1S ω)) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_log_Icc_of_bounds (by linarith) hf1S_int hbnd1S
  have hcomb_lim := (hlim_S.add hlim_B).sub (hlim_1S.const_mul 2)
  have hseq_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n fS).det +
        (n : ℝ)⁻¹ * Real.log (B n).det -
        2 * ((n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f1S).det)) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (tFactor (Matrix.realToeplitzSymbol n fS) (Matrix.realToeplitzSymbol n fK)) := by
    funext n
    rw [tFactor_eq_mul_det_inv_add_two_add (hS_pd n), ← realToeplitzSymbol_one_add n hfS]
    change _ = (n : ℝ)⁻¹ * Real.log ((Matrix.realToeplitzSymbol n fS).det * (B n).det /
      (1 + Matrix.realToeplitzSymbol n fS).det ^ 2)
    have hSdet : (Matrix.realToeplitzSymbol n fS).det ≠ 0 := (hS_pd n).det_pos.ne'
    have hBdet : (B n).det ≠ 0 := (hB_pd n).det_pos.ne'
    have h1Sdet : (1 + Matrix.realToeplitzSymbol n fS).det ≠ 0 := (hS1_pd n).det_pos.ne'
    have h1S_sq : (1 + Matrix.realToeplitzSymbol n fS).det ^ 2 ≠ 0 := pow_ne_zero 2 h1Sdet
    rw [Real.log_div (mul_ne_zero hSdet hBdet) h1S_sq,
      Real.log_mul hSdet hBdet, Real.log_pow]
    change (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n fS).det +
        (n : ℝ)⁻¹ * Real.log (B n).det -
        2 * ((n : ℝ)⁻¹ * Real.log (1 + Matrix.realToeplitzSymbol n fS).det) = _
    ring
  have hcomb_lim' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (tFactor (Matrix.realToeplitzSymbol n fS) (Matrix.realToeplitzSymbol n fK)))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
        (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) -
        2 * ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))))) :=
    hcomb_lim.congr (congrFun hseq_eq)
  have hrhs_eq :
      (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
        (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) -
        2 * ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))) =
      (2 * Real.pi)⁻¹ * stationaryFFactor fS fK := by
    have hlin1 :
        (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
          (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) -
          2 * ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))) =
        (2 * Real.pi)⁻¹ * (((∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
            (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω))) -
          2 * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))) := by ring
    have hsum_int :
        (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
          (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, (Real.log (fS ω) + Real.log (gB ω)) :=
      (integral_add hlogS_int hlogB_int).symm
    have hmul_int :
        2 * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω)) =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, (2 * Real.log (f1S ω)) :=
      (integral_const_mul 2 _).symm
    have hsub_int :
        (∫ ω in Set.Icc (-Real.pi) Real.pi, (Real.log (fS ω) + Real.log (gB ω))) -
          (∫ ω in Set.Icc (-Real.pi) Real.pi, (2 * Real.log (f1S ω))) =
        ∫ ω in Set.Icc (-Real.pi) Real.pi,
          ((Real.log (fS ω) + Real.log (gB ω)) - 2 * Real.log (f1S ω)) :=
      (integral_sub (hlogS_int.add hlogB_int) (hlog1S_int.const_mul 2)).symm
    rw [hlin1, hsum_int, hmul_int, hsub_int, stationaryFFactor_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun ω hω ↦ ?_
    have hS0 : 0 < fS ω := hmS.trans_le (hbndS ω hω).1
    have hB0 : 0 < gB ω := by linarith [(hgB_bnd ω hω).1]
    have h1S0 : 0 < f1S ω := by linarith
    have hid : 1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 = fS ω * gB ω / (f1S ω) ^ 2 := by
      dsimp only [gB, f1S]; field_simp [hS0.ne', h1S0.ne']; ring
    rw [hid, Real.log_div (mul_ne_zero hS0.ne' hB0.ne') (pow_ne_zero 2 h1S0.ne'),
      Real.log_mul hS0.ne' hB0.ne', Real.log_pow]
    push_cast; ring
  rwa [hrhs_eq] at hcomb_lim'

private lemma trace_mul_realToeplitzSymbol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Icc (-Real.pi) Real.pi) volume) :
    (M * Matrix.realToeplitzSymbol n h).trace =
      (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi, h ω *
        ((fun i : Fin n ↦ Real.cos ((i : ℝ) * ω)) ⬝ᵥ
            (M *ᵥ (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω))) +
          (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)) ⬝ᵥ
            (M *ᵥ (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)))) := by
  have hh_int := intervalIntegrable_of_integrableOn_Icc hh
  have hint_term (i j : Fin n) : IntervalIntegrable
      (fun ω ↦ M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)))
      volume (-Real.pi) Real.pi :=
    (hh_int.mul_continuousOn (by fun_prop)).const_mul (M i j)
  have hint_inner (i : Fin n) : IntervalIntegrable
      (fun ω ↦ ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)))
      volume (-Real.pi) Real.pi := by
    have hsum : (fun ω ↦ ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω))) =
        ∑ j : Fin n, fun ω ↦ M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
      ext ω; simp
    rw [hsum]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_term i j
  calc (M * Matrix.realToeplitzSymbol n h).trace
      = ∑ i : Fin n, ∑ j : Fin n, M i j * Matrix.realToeplitzSymbol n h j i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
            M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.realToeplitzSymbol_apply, intervalIntegral.integral_const_mul]
        ring
    _ = (2 * Real.pi)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          ∫ ω in -Real.pi..Real.pi, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        simp_rw [← Finset.mul_sum]
    _ = (2 * Real.pi)⁻¹ * ∑ i : Fin n, ∫ ω in -Real.pi..Real.pi,
          ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (intervalIntegral.integral_finsetSum fun j _ ↦ hint_term i j).symm
    _ = (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
          ∑ i : Fin n, ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        congr 1
        exact (intervalIntegral.integral_finsetSum fun i _ ↦ hint_inner i).symm
    _ = _ := by
        congr 1
        refine intervalIntegral.integral_congr fun ω _ ↦ ?_
        have hdot :
            (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω)) ⬝ᵥ
                (M *ᵥ (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω))) +
              (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)) ⬝ᵥ
                (M *ᵥ (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω))) =
              ∑ i : Fin n, ∑ j : Fin n, M i j * Real.cos (((j : ℝ) - (i : ℝ)) * ω) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ((j : ℝ) - (i : ℝ)) * ω = (j : ℝ) * ω - (i : ℝ) * ω by ring, Real.cos_sub]
          ring
        rw [hdot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_dotProduct_mulVec_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C ^ 2 * (x ⬝ᵥ x)) (x : Fin n → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ C * (x ⬝ᵥ x) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs : (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (M *ᵥ x)
  have hsq : (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (C * (x ⬝ᵥ x)) ^ 2 := by
    calc (x ⬝ᵥ (M *ᵥ x)) ^ 2
        ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := hcs
      _ ≤ (x ⬝ᵥ x) * (C ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hM x) hxx
      _ = (C * (x ⬝ᵥ x)) ^ 2 := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg hC hxx))

theorem abs_trace_mul_realToeplitzSymbol_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C ^ 2 * (x ⬝ᵥ x))
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Icc (-Real.pi) Real.pi) volume) :
    |(M * Matrix.realToeplitzSymbol n h).trace| ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * C * ∫ ω in Set.Icc (-Real.pi) Real.pi, |h ω|) := by
  rw [trace_mul_realToeplitzSymbol M hh, abs_mul,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  let Q : ℝ → ℝ := fun ω ↦
    (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω)) ⬝ᵥ
        (M *ᵥ (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω))) +
      (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)) ⬝ᵥ
        (M *ᵥ (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)))
  have hQ_cont : Continuous Q := by
    dsimp only [Q, dotProduct, Matrix.mulVec]; fun_prop
  have hQ_bound (ω : ℝ) : |Q ω| ≤ C * (n : ℝ) := by
    let vc : Fin n → ℝ := fun i ↦ Real.cos ((i : ℝ) * ω)
    let vs : Fin n → ℝ := fun i ↦ Real.sin ((i : ℝ) * ω)
    have hdot_sum : vc ⬝ᵥ vc + vs ⬝ᵥ vs = (n : ℝ) := by
      simp only [dotProduct, vc, vs, ← Finset.sum_add_distrib]
      have hterm (i : Fin n) :
          Real.cos ((i : ℝ) * ω) * Real.cos ((i : ℝ) * ω) +
            Real.sin ((i : ℝ) * ω) * Real.sin ((i : ℝ) * ω) = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq ((i : ℝ) * ω)
      simp [hterm]
    calc |Q ω|
        ≤ |vc ⬝ᵥ (M *ᵥ vc)| + |vs ⬝ᵥ (M *ᵥ vs)| := abs_add_le _ _
      _ ≤ C * (vc ⬝ᵥ vc) + C * (vs ⬝ᵥ vs) :=
          add_le_add (abs_dotProduct_mulVec_le hC hM vc) (abs_dotProduct_mulVec_le hC hM vs)
      _ = C * (vc ⬝ᵥ vc + vs ⬝ᵥ vs) := by ring
      _ = C * (n : ℝ) := by rw [hdot_sum]
  have h_abs_int : IntervalIntegrable (fun ω ↦ |h ω|) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_of_integrableOn_Icc hh).abs
  have h_prod_int : IntervalIntegrable (fun ω ↦ |h ω * Q ω|) volume (-Real.pi) Real.pi :=
    ((intervalIntegrable_of_integrableOn_Icc hh).mul_continuousOn hQ_cont.continuousOn).abs
  have h_rhs_int : IntervalIntegrable (fun ω ↦ |h ω| * (C * (n : ℝ))) volume (-Real.pi) Real.pi :=
    h_abs_int.mul_const (C * (n : ℝ))
  have h_abs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun ω ↦ h ω * Q ω) neg_pi_le_pi_sfh
  have h_mono := intervalIntegral.integral_mono_on neg_pi_le_pi_sfh h_prod_int h_rhs_int
    fun ω _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hQ_bound ω) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const] at h_mono
  have h_icc : ∫ ω in -Real.pi..Real.pi, |h ω| = ∫ ω in Set.Icc (-Real.pi) Real.pi, |h ω| := by
    rw [intervalIntegral.integral_of_le neg_pi_le_pi_sfh,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [h_icc] at h_mono
  have hstep := mul_le_mul_of_nonneg_left (h_abs.trans h_mono) (inv_pos.mpr Real.two_pi_pos).le
  exact hstep.trans_eq (by ring)

theorem log_det_realToeplitzSymbol_sub_le_aux {n : ℕ}
    {f₁ f₂ : ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₁ ω ∈ Set.Icc m M)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₂ ω ∈ Set.Icc m M) :
    |(n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₁).det -
        (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₂).det| ≤
      (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A₁ := Matrix.realToeplitzSymbol n f₁
  let A₂ := Matrix.realToeplitzSymbol n f₂
  have hA₁ := posDef_realToeplitzSymbol_of_bounds hm hf₁ hbnd₁ (n := n)
  have hA₂ := posDef_realToeplitzSymbol_of_bounds hm hf₂ hbnd₂ (n := n)
  have hsub12 : A₁ - A₂ = Matrix.realToeplitzSymbol n (f₁ - f₂) :=
    (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hf₁)
      (intervalIntegrable_of_integrableOn_Icc hf₂)).symm
  have hsub21 : A₂ - A₁ = Matrix.realToeplitzSymbol n (f₂ - f₁) :=
    (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hf₂)
      (intervalIntegrable_of_integrableOn_Icc hf₁)).symm
  have htr12 := abs_trace_mul_realToeplitzSymbol_le (inv_nonneg.mpr hm.le)
    (inv_mulVec_dot_le_of_eigenvalues_ge hA₂ hm fun i ↦
      (eigenvalues_realToeplitzSymbol_mem_Icc hf₂ hbnd₂ i).1)
    (hf₁.sub hf₂)
  have htr21 := abs_trace_mul_realToeplitzSymbol_le (inv_nonneg.mpr hm.le)
    (inv_mulVec_dot_le_of_eigenvalues_ge hA₁ hm fun i ↦
      (eigenvalues_realToeplitzSymbol_mem_Icc hf₁ hbnd₁ i).1)
    (hf₂.sub hf₁)
  have hlog12 : Real.log A₁.det - Real.log A₂.det ≤ (A₂⁻¹ * (A₁ - A₂)).trace := by
    linarith [Matrix.log_det_le_add_trace_mul_sub hA₂ hA₁]
  have hlog21 : Real.log A₂.det - Real.log A₁.det ≤ (A₁⁻¹ * (A₂ - A₁)).trace := by
    linarith [Matrix.log_det_le_add_trace_mul_sub hA₁ hA₂]
  have habs_int_sym :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₂ - f₁) ω| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm (f₂ ω) (f₁ ω)
  have hdiff_abs : |Real.log A₁.det - Real.log A₂.det| ≤
      (n : ℝ) * ((2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
    have hcoeff : (2 * Real.pi)⁻¹ * m⁻¹ = (2 * Real.pi * m)⁻¹ := by ring
    change |(A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace| ≤ _ at htr21
    change |(A₂⁻¹ * Matrix.realToeplitzSymbol n (f₁ - f₂)).trace| ≤ _ at htr12
    rw [abs_le]; constructor
    · have h1 : Real.log A₂.det - Real.log A₁.det ≤
          (n : ℝ) * ((2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) :=
        calc Real.log A₂.det - Real.log A₁.det
            ≤ (A₁⁻¹ * (A₂ - A₁)).trace := hlog21
          _ = (A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace := by rw [hsub21]
          _ ≤ |(A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace| := le_abs_self _
          _ ≤ (n : ℝ) * ((2 * Real.pi)⁻¹ * m⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₂ - f₁) ω|) := htr21
          _ = (n : ℝ) * ((2 * Real.pi * m)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
              rw [habs_int_sym, hcoeff]
      linarith
    · have h2 : Real.log A₁.det - Real.log A₂.det ≤
          (n : ℝ) * ((2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) :=
        calc Real.log A₁.det - Real.log A₂.det
            ≤ (A₂⁻¹ * (A₁ - A₂)).trace := hlog12
          _ = (A₂⁻¹ * Matrix.realToeplitzSymbol n (f₁ - f₂)).trace := by rw [hsub12]
          _ ≤ |(A₂⁻¹ * Matrix.realToeplitzSymbol n (f₁ - f₂)).trace| := le_abs_self _
          _ ≤ (n : ℝ) * ((2 * Real.pi)⁻¹ * m⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₁ - f₂) ω|) := htr12
          _ = (n : ℝ) * ((2 * Real.pi * m)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
              dsimp only [Pi.sub_apply]; rw [hcoeff]
      linarith
  have hscaled : (n : ℝ)⁻¹ * |Real.log A₁.det - Real.log A₂.det| ≤
      (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
    calc (n : ℝ)⁻¹ * |Real.log A₁.det - Real.log A₂.det|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi * m)⁻¹ *
            ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|)) :=
          mul_le_mul_of_nonneg_left hdiff_abs (inv_nonneg.mpr hn_pos.le)
      _ = (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  exact hscaled

end Papers.arxiv_2104_06355

end
