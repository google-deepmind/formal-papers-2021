module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.MajorizationLogIntegral
public import Papers.arxiv_2109_13831.TProduct
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Rpow

import PaperLib.Analysis.Convex.Majorization
import PaperLib.Analysis.Matrix.LogMajorization
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2109_13831.MajorizationIntegral
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Strong Log-Majorization with Integral Average (Section 3.3, Lemma 6 & Theorem 8)

Formalizes the second half of Section 3.3 of *T-product Tensor Expander Chernoff Bound*
(`arXiv:2109.13831v1`): Lemma 6
(`integrable_schattenNorm_one_rpow_neg_of_unitarilyInvariantSeminorm`,
`tendsto_rpow_inv_mul_log_integral_nuclear_inv_rpow`,
`tendsto_rpow_inv_mul_log_integral_tSchattenOne_inv_rpow`) and Theorem 8
(`logMajorization_integral_tfae`, `tLogMajorization_integral_tfae`,
`logMajorization_integral_posDef_tfae`, `tLogMajorization_integral_tpd_tfae`).

## Main declarations

- `Papers.arxiv_2109_13831.integrable_schattenNorm_one_rpow_neg_of_unitarilyInvariantSeminorm`,
  `tendsto_rpow_inv_mul_log_integral_nuclear_inv_rpow`,
  `tendsto_rpow_inv_mul_log_integral_tSchattenOne_inv_rpow`,
  `logMajorization_integral_imp_geom`, `logMajorization_integral_imp_arith`,
  `logMajorization_integral_tfae`, `tLogMajorization_integral_tfae`,
  `logMajorization_integral_posDef_imp_geom`, `logMajorization_integral_posDef_imp_arith`,
  `logMajorization_integral_posDef_tfae`, `tLogMajorization_integral_tpd_tfae`.

## Source correspondence & errata

- `TProd_Major_Expander_v2.tex` (`arXiv:2109.13831v1`, Sec. 3.3): Lemma 6 (`\label{lma:15}`,
  Eq. 1254–1256) and Theorem 8 (`\label{thm:int log average thm 10}`, Eq. 1050–1062).
  Negative-power integrability uses `schattenNorm 1` (implied by any nonzero unitarily invariant
  seminorm).
-/

public section
noncomputable section
open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder MatrixOrder NNReal Real
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

private abbrev UIS (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] :=
  TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι)
private abbrev kfN (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (k : ℕ) :=
  TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι) k
private abbrev nucN (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι)

private lemma eig_pos {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i : Fin (Fintype.card ι)) :
    0 < hA.isHermitian.eigenvalues₀ i := by
  rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq i]; exact hA.eigenvalues_pos _

/-! ### 1. Determinant-Trace Logarithmic Integral Limit (Lemma 6) -/

private lemma aem_s1_rpow {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) (s : ℝ) :
    AEMeasurable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ s)) ν := by
  simp_rw [s1_rpow_eq (hD _) s]; exact aem_sum univ fun j _ ↦ aem_rpow_eig hD hm j s

/-- Integrability of `τ ↦ N ((D τ) ^ (-q)).toEuclideanLin` for any nonzero unitarily invariant
seminorm `N` implies integrability in the nuclear norm `Matrix.schattenNorm 1 ((D τ) ^ (-q))`. -/
theorem integrable_schattenNorm_one_rpow_neg_of_unitarilyInvariantSeminorm {Ω 𝕜 ι : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef)
    (hD_meas : AEMeasurable D ν)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    (hN_nz : ∃ A : Matrix ι ι 𝕜, N A.toEuclideanLin ≠ 0) {q : ℝ}
    (hN_int : Integrable (fun τ ↦ N ((D τ) ^ (-q)).toEuclideanLin) ν) :
    Integrable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-q))) ν := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Matrix.schattenNorm_one]
  · obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
    have hgnz : ∃ j₀ : Fin (Fintype.card ι), gN (Pi.single j₀ 1) ≠ 0 := by
      by_contra h0; push Not at h0; obtain ⟨A, hA⟩ := hN_nz; rw [hNgN A] at hA
      exact hA (g_eq_zero gN h0 _)
    obtain ⟨j₀, hj₀⟩ := hgnz
    let c₀ : ℝ := gN (Pi.single (0 : Fin (Fintype.card ι)) 1)
    have hc₀ : 0 < c₀ := g_single_pos gN hgN hj₀ 0
    refine (hN_int.const_mul ((Fintype.card ι : ℝ) / c₀)).mono'
      (aem_s1_rpow hD hD_meas (-q)).aestronglyMeasurable (ae_of_all ν fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (Matrix.schattenNorm_nonneg 1 _), s1_rpow_eq (hD τ) (-q),
      show (Fintype.card ι : ℝ) / c₀ * N ((D τ) ^ (-q)).toEuclideanLin =
        ∑ _j : Fin (Fintype.card ι), N ((D τ) ^ (-q)).toEuclideanLin / c₀ by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
    refine sum_le_sum fun j _ ↦ (le_div_iff₀ hc₀).mpr ?_
    have h1 := g_coord_le gN hgN (fun k ↦ ((hD τ).isHermitian.eigenvalues₀ k) ^ (-q)) j
    rw [abs_of_pos (Real.rpow_pos_of_pos (eig_pos (hD τ) j) _), g_single_eq gN hgN 0 j] at h1
    refine h1.trans_eq ?_; rw [CFC.rpow_eq_cfc_real (hD τ).posSemidef.nonneg]
    exact (unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN (hD τ).isHermitian fun t ht ↦
      (Real.rpow_pos_of_pos (spec_pos (hD τ) ht) (-q)).le).symm

private lemma s1_rpow_ge {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {B q : ℝ} (hAB : ‖A‖ ≤ B) (hq : 0 < q) :
    (Fintype.card ι : ℝ) * (max B 1) ^ (-q) ≤ Matrix.schattenNorm 1 (A ^ (-q)) := by
  rw [s1_rpow_eq hA (-q), show (Fintype.card ι : ℝ) * (max B 1) ^ (-q) =
    ∑ _j : Fin (Fintype.card ι), (max B 1) ^ (-q)
    by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]]
  exact sum_le_sum fun j _ ↦
    Real.rpow_le_rpow_of_nonpos (eig_pos hA j) (eig_le hA.isHermitian hAB j 1) (by linarith)

/-- Determinant-trace logarithmic integral limit for positive definite matrices over `RCLike 𝕜`:
as `q → 0⁺`, `q⁻¹ * log ((card ι)⁻¹ ∫ ‖(D τ) ^ (-q)‖₁ dν)` converges to
`-(card ι)⁻¹ ∫ log Re det(D τ) dν`. -/
theorem tendsto_rpow_inv_mul_log_integral_nuclear_inv_rpow {Ω 𝕜 ι : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef)
    (hD_meas : AEMeasurable D ν) {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hD_inv_int : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-q))) ν) :
    Tendsto (fun q : ℝ ↦
        q⁻¹ * Real.log ((Fintype.card ι : ℝ)⁻¹ * ∫ τ, Matrix.schattenNorm 1 ((D τ) ^ (-q)) ∂ν))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (-(Fintype.card ι : ℝ)⁻¹ * ∫ τ, Real.log (RCLike.re (D τ).det) ∂ν)) := by
  let r : ℕ := Fintype.card ι; have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr Fintype.card_pos
  have hlci : ∀ j : Fin r, Integrable (fun τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ j)) ν :=
    integrable_coord_of_integrable_pi (int_log_eig_inv hD hD_meas hD_bdd (hD_inv_int 1 one_pos))
  let L : ℝ := -(r : ℝ)⁻¹ * ∫ τ, Real.log (RCLike.re (D τ).det) ∂ν
  let I : ℝ → ℝ := fun q ↦ (r : ℝ)⁻¹ * ∫ τ, Matrix.schattenNorm 1 ((D τ) ^ (-q)) ∂ν
  have hIp : ∀ {q : ℝ}, 0 < q → 0 < I q := fun {q} hq ↦ by
    have hBp : 0 < max B 1 := by positivity
    refine mul_pos (inv_pos.mpr hrp) <| (mul_pos hrp (Real.rpow_pos_of_pos hBp (-q))).trans_le ?_
    have hm := integral_mono (integrable_const ((r : ℝ) * (max B 1) ^ (-q)))
      (hD_inv_int q hq) fun τ ↦ s1_rpow_ge (hD τ) (hD_bdd τ) hq
    rwa [integral_const, probReal_univ, one_smul] at hm
  have hci : ∀ {q : ℝ}, 0 < q → ∀ j : Fin r,
      Integrable (fun τ ↦ ((hD τ).isHermitian.eigenvalues₀ j) ^ (-q)) ν := fun {q} hq j ↦
    (hD_inv_int q hq).mono' (aem_rpow_eig hD hD_meas j (-q)).aestronglyMeasurable
      (ae_of_all ν fun τ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (eig_pos (hD τ) j) _).le,
          s1_rpow_eq (hD τ) (-q)]
        exact single_le_sum (fun k _ ↦ (Real.rpow_pos_of_pos (eig_pos (hD τ) k) _).le) (mem_univ j))
  have hri : ∀ τ j (q : ℝ), (((hD τ).isHermitian.eigenvalues₀ j)⁻¹ ^ q - 1) / q =
      (((hD τ).isHermitian.eigenvalues₀ j) ^ (-q) - 1) / q := fun τ j q ↦ by
    rw [Real.inv_rpow (eig_pos (hD τ) j).le, Real.rpow_neg (eig_pos (hD τ) j).le]
  have hlj : ∀ j : Fin r,
      Tendsto (fun q : ℝ ↦ ∫ τ, (((hD τ).isHermitian.eigenvalues₀ j)⁻¹ ^ q - 1) / q ∂ν)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (-∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν)) := fun j ↦ by
    rw [show (𝓝 (-∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν)) =
        (𝓝 (∫ τ, Real.log (((hD τ).isHermitian.eigenvalues₀ j)⁻¹) ∂ν))
      by simp_rw [Real.log_inv, integral_neg]]
    refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦
        |Real.log ((hD τ).isHermitian.eigenvalues₀ j)| +
          Matrix.schattenNorm 1 ((D τ) ^ (-1 : ℝ)) + 1)
      (eventually_nhdsWithin_of_forall fun q _ ↦ by
        simp_rw [fun τ ↦ hri τ j q]
        exact (((aem_rpow_eig hD hD_meas j (-q)).sub_const 1).div_const q).aestronglyMeasurable)
      (Filter.Eventually.mono (Ioc_mem_nhdsGT one_pos) fun q hq ↦ ae_of_all ν fun τ ↦ by
        have hpos := eig_pos (hD τ) j
        have hbd := (rpow_slope_props (inv_pos.mpr hpos)).1 q hq; rw [Real.log_inv] at hbd
        have hi1 : ((hD τ).isHermitian.eigenvalues₀ j)⁻¹ ≤
            Matrix.schattenNorm 1 ((D τ) ^ (-1 : ℝ)) := by
          rw [s1_rpow_eq (hD τ) (-1), ← Real.rpow_neg_one]
          exact single_le_sum
            (fun k _ ↦ (Real.rpow_pos_of_pos (eig_pos (hD τ) k) (-1)).le) (mem_univ j)
        rw [Real.norm_eq_abs]; have hsn := Matrix.schattenNorm_nonneg 1 ((D τ) ^ (-1 : ℝ))
        exact abs_le.mpr
          ⟨by linarith [hbd.1, le_abs_self (Real.log ((hD τ).isHermitian.eigenvalues₀ j))],
           by linarith [hbd.2, abs_nonneg (Real.log ((hD τ).isHermitian.eigenvalues₀ j))]⟩)
      (((hlci j).abs.add (hD_inv_int 1 one_pos)).add (integrable_const 1))
      (ae_of_all ν fun τ ↦ (rpow_slope_props (inv_pos.mpr (eig_pos (hD τ) j))).2)
  have hLeq : L =
      (r : ℝ)⁻¹ * ∑ j : Fin r, (-∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν) := by
    dsimp only [L]; rw [show (∫ τ, Real.log (RCLike.re (D τ).det) ∂ν) =
      ∑ j : Fin r, ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν from by
        simp_rw [log_re_det_eq (hD _)]; exact integral_finsetSum univ fun j _ ↦ hlci j,
      sum_neg_distrib]; ring
  have hsl : Tendsto (fun q : ℝ ↦ (I q - 1) / q) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) :=
    (hLeq ▸ tendsto_const_nhds.mul (tendsto_finsetSum univ fun j _ ↦ hlj j)).congr'
      (eventually_nhdsWithin_of_forall fun q (hq : 0 < q) ↦ by
        have hsi : (∫ τ, Matrix.schattenNorm 1 ((D τ) ^ (-q)) ∂ν) =
            ∑ j : Fin r, ∫ τ, ((hD τ).isHermitian.eigenvalues₀ j) ^ (-q) ∂ν := by
          simp_rw [s1_rpow_eq (hD _) (-q)]; exact integral_finsetSum univ fun j _ ↦ hci hq j
        have hqi : ∀ j : Fin r, ∫ τ, (((hD τ).isHermitian.eigenvalues₀ j)⁻¹ ^ q - 1) / q ∂ν =
            ((∫ τ, ((hD τ).isHermitian.eigenvalues₀ j) ^ (-q) ∂ν) - 1) / q := fun j ↦ by
          simp_rw [hri _ j q, integral_div, integral_sub (hci hq j) (integrable_const 1),
            integral_const, probReal_univ, one_smul]
        simp_rw [hqi, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        dsimp only [I]; rw [hsi]; field_simp [hrp.ne', hq.ne'])
  have hIl : Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have h0 := (continuousWithinAt_id.tendsto.mul hsl).add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [id_eq, zero_mul, zero_add] at h0
    exact h0.congr' (eventually_nhdsWithin_of_forall fun q (hq : 0 < q) ↦ by
      field_simp [hq.ne']; ring)
  have hlo := hsl.div hIl one_ne_zero; rw [div_one] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hsl
    (eventually_nhdsWithin_of_forall fun q (hq : 0 < q) ↦ ?_)
    (eventually_nhdsWithin_of_forall fun q (hq : 0 < q) ↦ ?_)
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr (hIp hq)); rw [Real.log_inv] at hi
    have hm := mul_le_mul_of_nonneg_left (show (I q - 1) / I q ≤ Real.log (I q) by
      rw [show (I q - 1) / I q = 1 - (I q)⁻¹ by field_simp [(hIp hq).ne']]; linarith)
      (inv_pos.mpr hq).le
    exact le_of_eq_of_le (by change ((I q - 1) / q) / I q = q⁻¹ * ((I q - 1) / I q); ring) hm
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hIp hq))
      (inv_pos.mpr hq).le).trans_eq (by change q⁻¹ * (I q - 1) = (I q - 1) / q; ring)

/-- Determinant-trace logarithmic integral limit on real TPD T-product tensors (`Tensor3 m m p ℝ`).
-/
theorem tendsto_rpow_inv_mul_log_integral_tSchattenOne_inv_rpow {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m p : ℕ} [NeZero m] [NeZero p]
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTPD (D τ)) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B)
    (hD_inv_int : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 (tRpow (D τ) (-q))) ν) :
    Tendsto (fun q : ℝ ↦
        q⁻¹ * Real.log (((p * m : ℕ) : ℝ)⁻¹ * ∫ τ, tSchattenNorm 1 (tRpow (D τ) (-q)) ∂ν))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (-(((p * m : ℕ) : ℝ)⁻¹) * ∫ τ, Real.log (tDet (D τ)) ∂ν)) := by
  have htS : ∀ q (T : Tensor3 m m p ℝ),
      tSchattenNorm 1 (tRpow T (-q)) = Matrix.schattenNorm 1 ((bcirc T) ^ (-q)) := fun q T ↦ by
    change Matrix.schattenNorm 1 (bcirc (tRpow T (-q))) = Matrix.schattenNorm 1 ((bcirc T) ^ (-q))
    rw [bcirc_tRpow]
  have hres := tendsto_rpow_inv_mul_log_integral_nuclear_inv_rpow
    (fun τ ↦ (isTPD_iff_bcirc_posDef (D τ)).mp (hD τ))
    (measurable_bcirc_real.comp_aemeasurable hD_meas) hD_bdd
    (fun q hq ↦ by simpa only [htS] using hD_inv_int q hq)
  have hcard : Fintype.card (Fin p × Fin m) = p * m := by simp
  simpa only [hcard, ← htS, tDet_def, RCLike.re_to_real] using hres

/-! ### 2. Strong Log-Majorization with Integral Average -/

private lemma nuc_one_nz {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (N : UIS 𝕜 ι)
    {gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)} (hgN : gN.IsSymmetricGauge)
    (hNgN : ∀ M : Matrix ι ι 𝕜,
      N M.toEuclideanLin = gN fun i : Fin (Fintype.card ι) ↦ M.toEuclideanLin.singularValues i)
    {j₀ : Fin (Fintype.card ι)} (hj₀ : gN (Pi.single j₀ 1) ≠ 0) :
    N (1 : Matrix ι ι 𝕜).toEuclideanLin ≠ 0 := by
  rw [hNgN 1, show (fun i : Fin (Fintype.card ι) ↦
      (1 : Matrix ι ι 𝕜).toEuclideanLin.singularValues i) =
    fun _ ↦ 1 from funext fun i ↦ by
      rw [Matrix.singularValues_toEuclideanLin_of_posSemidef Matrix.PosSemidef.one i]
      have hz : ∀ k, (Matrix.isHermitian_zero (n := ι) (α := 𝕜)).eigenvalues₀ k = 0 := fun k ↦ by
        simpa using abs_eigenvalues₀_le_norm (Matrix.isHermitian_zero (n := ι) (α := 𝕜)) k
      simpa [show ((0 : Matrix ι ι 𝕜) + (1 : 𝕜) • (1 : Matrix ι ι 𝕜)) = 1 by simp, hz i] using
        congrFun (eigenvalues₀_add_smul_one (Matrix.isHermitian_zero (n := ι) (α := 𝕜)) 1
          (by simp [Matrix.isHermitian_one])) i]
  have h := g_coord_le gN hgN (fun _ : Fin (Fintype.card ι) ↦ (1 : ℝ)) j₀
  simp only [abs_one, one_mul] at h
  exact (lt_of_lt_of_le (lt_of_le_of_ne (apply_nonneg gN _) hj₀.symm) h).ne'

/-- Forward geometric-mean implication `(1) ⟹ (2)` of strong log-majorization with integral
average over `RCLike 𝕜` (without monotonicity on `f`). -/
theorem logMajorization_integral_imp_geom {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hD_inv_int : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-q))) ν)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
        (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) ∧
      ∏ i, hC.isHermitian.eigenvalues₀ i =
        ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))))
    (hf_int : (∀ A : Matrix ι ι 𝕜, N A.toEuclideanLin = 0) ∨
      Integrable (fun τ ↦ Real.log (N (cfc f (D τ)).toEuclideanLin)) ν) :
    N (cfc f C).toEuclideanLin ≤
      Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [show cfc f C = 0 from Subsingleton.elim _ _, map_zero, (Real.exp_pos _).le]
  obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
  by_cases hgnz : ∃ j₀ : Fin (Fintype.card ι), gN (Pi.single j₀ 1) ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hgnz
    have hliN := hf_int.resolve_left fun h0 ↦ nuc_one_nz N hgN hNgN hj₀ (h0 1)
    let ϕ : ℝ → ℝ := fun x ↦ Real.log (f (Real.exp x))
    have hϕc : Continuous ϕ := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
    let X : Ω → Fin (Fintype.card ι) → ℝ := fun τ i ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ i)
    have hXm := aem_log_eig (fun τ ↦ (hD τ).isHermitian) hD_meas
    have hXi := int_log_eig_inv hD hD_meas hD_bdd (hD_inv_int 1 one_pos)
    have hXc := integrable_coord_of_integrable_pi hXi
    have hψ : ∀ x > 0, f x = Real.exp (ϕ (Real.log x)) := fun x hx ↦ by
      dsimp only [ϕ]; rw [Real.exp_log hx, Real.exp_log (hf_pos x hx)]
    have hDe : ∀ τ, N (cfc f (D τ)).toEuclideanLin = gN (fun j ↦ Real.exp (ϕ (X τ j))) :=
      fun τ ↦ cfc_g_ψ N hgN hNgN (hD τ) (fun x ↦ Real.exp (ϕ x)) (fun x hx ↦ (hf_pos x hx).le) hψ
    have hϕi : ∀ j, Integrable (fun τ ↦ Real.log (f ((hD τ).isHermitian.eigenvalues₀ j))) ν :=
      fun j ↦ by
        let c₀ : ℝ := |ϕ 1 - ϕ 0| + |ϕ 0 - ϕ (-1)|
        refine (((integrable_const (ϕ 0)).sub ((hXc j).abs.const_mul c₀)).abs.add
          (hliN.sub (integrable_const (Real.log (gN (Pi.single j 1))))).abs).mono'
          ((hϕc.measurable.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable hXm)).congr
            (ae_of_all ν fun τ ↦ by dsimp [ϕ, X]; rw [Real.exp_log (eig_pos (hD τ) j)])
            ).aestronglyMeasurable (ae_of_all ν fun τ ↦ ?_)
        have hu : Real.log (f ((hD τ).isHermitian.eigenvalues₀ j)) ≤
            Real.log (N (cfc f (D τ)).toEuclideanLin) - Real.log (gN (Pi.single j 1)) := by
          have hcp := g_single_pos gN hgN hj₀ j
          have h1 := g_coord_le gN hgN (fun k ↦ Real.exp (ϕ (X τ k))) j
          rw [abs_of_pos (Real.exp_pos _), ← hDe τ] at h1
          have hlg := Real.log_le_log (mul_pos (Real.exp_pos _) hcp) h1
          rw [Real.log_mul (Real.exp_pos _).ne' hcp.ne', Real.log_exp] at hlg
          dsimp [ϕ, X] at hlg; rw [Real.exp_log (eig_pos (hD τ) j)] at hlg; linarith
        have hl : ϕ 0 - c₀ * |X τ j| ≤ Real.log (f ((hD τ).isHermitian.eigenvalues₀ j)) := by
          have hcv : ϕ 0 - c₀ * |X τ j| ≤ ϕ (X τ j) := by
            rcases lt_trichotomy (X τ j) 0 with hx | hx | hx
            · have hp : 0 < 1 - X τ j := by linarith
              have hc := hf_conv.2 (Set.mem_univ 1) (Set.mem_univ (X τ j))
                (div_nonneg (neg_nonneg.mpr hx.le) hp.le) (div_nonneg zero_le_one hp.le)
                (by field_simp; ring)
              rw [show (-X τ j / (1 - X τ j)) • (1 : ℝ) + (1 / (1 - X τ j)) • X τ j = 0 by
                simp only [smul_eq_mul]; field_simp; ring] at hc
              have hm := mul_le_mul_of_nonneg_left hc hp.le; simp only [smul_eq_mul] at hm
              rw [show (1 - X τ j) * ((-X τ j / (1 - X τ j)) * ϕ 1 +
                (1 / (1 - X τ j)) * ϕ (X τ j)) = -X τ j * ϕ 1 + ϕ (X τ j) by field_simp] at hm
              have h2 : -c₀ * (-X τ j) ≤ (ϕ 1 - ϕ 0) * X τ j := by
                nlinarith [le_abs_self (ϕ 1 - ϕ 0), neg_abs_le (ϕ 1 - ϕ 0),
                  abs_nonneg (ϕ 0 - ϕ (-1))]
              rw [abs_of_neg hx]; linarith
            · simp [hx]
            · have hp : 0 < X τ j + 1 := by linarith
              have hc := hf_conv.2 (Set.mem_univ (-1)) (Set.mem_univ (X τ j))
                (div_nonneg hx.le hp.le) (div_nonneg zero_le_one hp.le) (by field_simp)
              rw [show (X τ j / (X τ j + 1)) • (-1 : ℝ) + (1 / (X τ j + 1)) • X τ j = 0 by
                simp only [smul_eq_mul]; field_simp; ring] at hc
              have hm := mul_le_mul_of_nonneg_left hc hp.le; simp only [smul_eq_mul] at hm
              rw [show (X τ j + 1) * ((X τ j / (X τ j + 1)) * ϕ (-1) +
                (1 / (X τ j + 1)) * ϕ (X τ j)) = X τ j * ϕ (-1) + ϕ (X τ j) by field_simp] at hm
              have h2 : -c₀ * X τ j ≤ (ϕ 0 - ϕ (-1)) * X τ j := by
                nlinarith [le_abs_self (ϕ 0 - ϕ (-1)), neg_abs_le (ϕ 0 - ϕ (-1)),
                  abs_nonneg (ϕ 1 - ϕ 0)]
              rw [abs_of_pos hx]; linarith
          dsimp only [ϕ, X] at hcv ⊢; rwa [Real.exp_log (eig_pos (hD τ) j)] at hcv
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply, Pi.sub_apply]
        let a₁ : ℝ := ϕ 0 - c₀ * |X τ j|
        let a₂ : ℝ := Real.log (N (cfc f (D τ)).toEuclideanLin) - Real.log (gN (Pi.single j 1))
        exact abs_le.mpr
          ⟨by linarith [neg_abs_le a₁, abs_nonneg a₂], by linarith [le_abs_self a₂, abs_nonneg a₁]⟩
    refine logMaj_geom_core hC hD hXi N hgN hNgN hf_pos hf_conv hϕi (Or.inr hliN)
      ((maj_log_avg hC hD hXc hmaj).weaklySubmajorizedBy_comp_convexOn hf_conv
        fun _ ↦ Set.mem_univ _)
  · push Not at hgnz
    rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN hC.isHermitian
      fun t ht ↦ (hf_pos _ (spec_pos hC ht)).le, g_eq_zero gN hgnz]; exact (Real.exp_pos _).le

/-- Forward arithmetic-mean implication `(1) ⟹ (3)` of strong log-majorization with integral
average over `RCLike 𝕜` (without monotonicity on `g`). -/
theorem logMajorization_integral_imp_arith {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hD_inv_int : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-q))) ν)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
        (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) ∧
      ∏ i, hC.isHermitian.eigenvalues₀ i =
        ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)))
    (hg_int : Integrable (fun τ ↦ N (cfc g (D τ)).toEuclideanLin) ν) :
    N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [show cfc g C = 0 from Subsingleton.elim _ _,
      fun τ ↦ show cfc g (D τ) = 0 from Subsingleton.elim _ _, map_zero]
  obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
  by_cases hgnz : ∃ j₀ : Fin (Fintype.card ι), gN (Pi.single j₀ 1) ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hgnz
    let G : ℝ → ℝ := fun x ↦ g (Real.exp x)
    have hGc : Continuous G := continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
    have hXi := int_log_eig_inv hD hD_meas hD_bdd (hD_inv_int 1 one_pos)
    have hψ : ∀ x > 0, g x = G (Real.log x) := fun x hx ↦ by dsimp only [G]; rw [Real.exp_log hx]
    have hDe : ∀ τ, N (cfc g (D τ)).toEuclideanLin =
        gN (fun j ↦ G (Real.log ((hD τ).isHermitian.eigenvalues₀ j))) :=
      fun τ ↦ cfc_g_ψ N hgN hNgN (hD τ) G hg_nn hψ
    have hGi : ∀ j, Integrable (fun τ ↦ g ((hD τ).isHermitian.eigenvalues₀ j)) ν := fun j ↦
      (hg_int.const_mul (gN (Pi.single j 1))⁻¹).mono'
        ((hGc.measurable.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable
          (aem_log_eig (fun τ ↦ (hD τ).isHermitian) hD_meas))).congr (ae_of_all ν fun τ ↦ by
            dsimp [G]; rw [Real.exp_log (eig_pos (hD τ) j)])).aestronglyMeasurable
        (ae_of_all ν fun τ ↦ by
          have hnn := hg_nn _ (eig_pos (hD τ) j)
          rw [Real.norm_of_nonneg hnn]
          have h1 := g_coord_le gN hgN (fun k ↦ G (Real.log ((hD τ).isHermitian.eigenvalues₀ k))) j
          dsimp only [G] at h1; rw [Real.exp_log (eig_pos (hD τ) j), abs_of_nonneg hnn, ← hDe τ]
            at h1
          exact (le_inv_mul_iff₀ (g_single_pos gN hgN hj₀ j)).mpr (by linarith))
    refine logMaj_arith_core hC hD hXi N hgN hNgN hg_nn hg_conv hGi hg_int
      ((maj_log_avg hC hD (integrable_coord_of_integrable_pi hXi)
        hmaj).weaklySubmajorizedBy_comp_convexOn hg_conv fun _ ↦ Set.mem_univ _)
  · push Not at hgnz
    rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN hC.isHermitian
      fun t ht ↦ hg_nn _ (spec_pos hC ht), g_eq_zero gN hgnz]
    exact integral_nonneg fun τ ↦ by
      rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN (hD τ).isHermitian
        fun t ht ↦ hg_nn _ (spec_pos (hD τ) ht)]
      exact apply_nonneg gN _

section StrongLogReverse
variable {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [RCLike 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

private lemma det_rev_core {C : Matrix ι ι 𝕜} (hC : C.PosDef) {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) {B : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-q))) ν)
    (hle : ∀ q > (0 : ℝ),
      Matrix.schattenNorm 1 (C ^ (-q)) ≤ ∫ τ, Matrix.schattenNorm 1 ((D τ) ^ (-q)) ∂ν) :
    ∫ τ, Real.log (RCLike.re (D τ).det) ∂ν ≤ Real.log (RCLike.re C.det) := by
  let r : ℕ := Fintype.card ι; have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr Fintype.card_pos
  have hL : Tendsto (fun q : ℝ ↦ q⁻¹ * Real.log ((r : ℝ)⁻¹ * Matrix.schattenNorm 1 (C ^ (-q))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-(r : ℝ)⁻¹ * Real.log (RCLike.re C.det))) := by
    simpa [integral_const] using tendsto_rpow_inv_mul_log_integral_nuclear_inv_rpow
      (ν := Measure.dirac ()) (D := fun _ : Unit ↦ C) (fun _ ↦ hC) aemeasurable_const
      (B := ‖C‖) (fun _ ↦ le_rfl) (fun _ _ ↦ integrable_const _)
  have hR := tendsto_rpow_inv_mul_log_integral_nuclear_inv_rpow hD hm hbdd hinv
  have hq : ∀ q ∈ Set.Ioi (0 : ℝ),
      q⁻¹ * Real.log ((r : ℝ)⁻¹ * Matrix.schattenNorm 1 (C ^ (-q))) ≤
        q⁻¹ * Real.log ((r : ℝ)⁻¹ * ∫ τ, Matrix.schattenNorm 1 ((D τ) ^ (-q)) ∂ν) :=
    fun q (hq : 0 < q) ↦ by
      have hCp : 0 < Matrix.schattenNorm 1 (C ^ (-q)) := by
        rw [s1_rpow_eq hC (-q)]
        exact sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (eig_pos hC j) _) univ_nonempty
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos (inv_pos.mpr hrp) hCp)
        (mul_le_mul_of_nonneg_left (hle q hq) (inv_pos.mpr hrp).le)) (inv_pos.mpr hq).le
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim := mul_le_mul_of_nonneg_left
    (le_of_tendsto_of_tendsto hL hR (eventually_nhdsWithin_of_forall hq)) hrp.le
  nlinarith [mul_inv_cancel₀ hrp.ne']

private lemma rpow_neg_props {q : ℝ} :
    let fq : ℝ → ℝ := fun x ↦ if 0 < x then x ^ (-q) else 0
    ContinuousOn fq (Set.Ioi 0) ∧ (∀ x > 0, 0 < fq x) ∧
      ConvexOn ℝ Set.univ (fun x ↦ Real.log (fq (Real.exp x))) ∧
      ConvexOn ℝ Set.univ (fun x ↦ fq (Real.exp x)) := by
  refine ⟨((continuousOn_id' (Set.Ioi 0)).rpow_const (p := -q) fun x hx ↦
      Or.inl (Set.mem_Ioi.mp hx).ne').congr fun x (hx : 0 < x) ↦ by simp [hx],
    fun x hx ↦ by simp [hx, Real.rpow_pos_of_pos hx (-q)], ?_, ?_⟩
  · rw [show (fun x : ℝ ↦ Real.log (if 0 < Real.exp x then Real.exp x ^ (-q) else 0)) =
        fun x ↦ -q * x from funext fun x ↦ by
      simp [Real.exp_pos x, Real.log_rpow (Real.exp_pos x), Real.log_exp, mul_comm]]
    exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  · rw [show (fun x : ℝ ↦ if 0 < Real.exp x then Real.exp x ^ (-q) else 0) =
        fun x ↦ Real.exp (-q * x) from funext fun x ↦ by
      simp [Real.exp_pos x, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm]]
    exact convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (-q))

omit [IsProbabilityMeasure ν] [Nonempty ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private lemma finish_strongLogMaj {C : Matrix ι ι 𝕜} (hC : C.PosDef) {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef)
    (hX : ∀ j, Integrable (fun τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ j)) ν)
    (hwm : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
      (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)))
    (hdet : ∫ τ, Real.log (RCLike.re (D τ).det) ∂ν ≤ Real.log (RCLike.re C.det)) :
    ∏ i, hC.isHermitian.eigenvalues₀ i =
      ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν) := by
  refine le_antisymm ?_ ?_
  · have hf : ∀ w : Fin (Fintype.card ι) → ℝ, (∏ i : Fin (Fintype.card ι), w i) =
        ∏ j : Fin (Fintype.card ι) with j.val < Fintype.card ι, w j :=
      fun _ ↦ prod_congr (by ext j; simp) fun _ _ ↦ rfl
    rw [hf, hf]; exact hwm.prod_le (Fintype.card ι)
  · have hlD : (∫ τ, Real.log (RCLike.re (D τ).det) ∂ν) =
        ∑ i : Fin (Fintype.card ι), ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν := by
      simp_rw [log_re_det_eq (hD _)]; exact integral_finsetSum univ fun i _ ↦ hX i
    rw [log_re_det_eq hC, hlD] at hdet; have hex := Real.exp_le_exp.mpr hdet
    rw [Real.exp_sum, ← Real.log_prod (fun i _ ↦ (eig_pos hC i).ne'),
      Real.exp_log (prod_pos fun i _ ↦ eig_pos hC i)] at hex; exact hex

end StrongLogReverse

/-- Three-way equivalence of strong log-majorization against the logarithmic integral average over
`RCLike 𝕜` for positive definite matrices satisfying the negative-power integrability condition
(without monotonicity on `f` or `g`). -/
theorem logMajorization_integral_tfae {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hD_inv_int : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-q))) ν) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
          (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) ∧
        ∏ i, hC.isHermitian.eigenvalues₀ i =
          ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → (∀ x > 0, 0 < f x) →
         ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         ((∀ A : Matrix ι ι 𝕜, N A.toEuclideanLin = 0) ∨
           Integrable (fun τ ↦ Real.log (N (cfc f (D τ)).toEuclideanLin)) ν) →
         N (cfc f C).toEuclideanLin ≤
           Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ioi 0) → (∀ x > 0, 0 ≤ g x) →
         ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         Integrable (fun τ ↦ N (cfc g (D τ)).toEuclideanLin) ν →
         N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν] := by
  tfae_have 1 → 2 := fun hmaj N f _ hfp hfc hfi ↦
    logMajorization_integral_imp_geom hC hD hD_meas hD_bdd hD_inv_int hmaj N hfp hfc hfi
  tfae_have 1 → 3 := fun hmaj N g _ hgn hgc hgi ↦
    logMajorization_integral_imp_arith hC hD hD_meas hD_bdd hD_inv_int hmaj N hgn hgc hgi
  tfae_have 3 → 1 := fun h3 ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨logMaj_empty Fintype.card_eq_zero _ _, by simp⟩
    have hX := integrable_coord_of_integrable_pi
      (int_log_eig_inv hD hD_meas hD_bdd (hD_inv_int 1 one_pos))
    have hwm := logMaj_of_pref hC hD hX fun k ↦
      pass_shift_lim hC hD hD_meas hD_bdd hX k fun δ hδ ↦ by
        obtain ⟨hgc, _, hgn, hgv⟩ := log_shift_props hδ
        have hls := kf_log_int (fun τ ↦ (hD τ).posSemidef) hD_meas hD_bdd hδ
        have hDi : Integrable (fun τ ↦
            kfN 𝕜 ι k (cfc (fun x ↦ Real.log (max x 0 + δ) - Real.log δ) (D τ)).toEuclideanLin)
            ν := by
          simp_rw [kf_log_eval (hD _).posSemidef hδ k]
          exact integrable_finsetSum _ fun j _ ↦ (hls j).sub (integrable_const _)
        have hCl :
            (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j)) ≤
              ∑ j : Fin (Fintype.card ι) with j.val < k,
                Real.log (hC.isHermitian.eigenvalues₀ j + δ) :=
          sum_le_sum fun j _ ↦ Real.log_le_log (eig_pos hC j) (by linarith)
        exact hCl.trans <| kf_log_prefix hC.posSemidef (fun τ ↦ (hD τ).posSemidef) hD_meas hD_bdd
          hδ k <| h3 (kfN 𝕜 ι k) _ (hgc.mono Set.Ioi_subset_Ici_self) (fun x hx ↦ hgn x hx.le)
            hgv hDi
    have hdet := det_rev_core hC hD hD_meas hD_bdd hD_inv_int fun q hq ↦ by
      obtain ⟨hgqc, hgqp, _, hgqv⟩ := rpow_neg_props (q := q)
      have hs := h3 (nucN 𝕜 ι) _ hgqc (fun x hx ↦ (hgqp x hx).le) hgqv
        (by simpa only [nuc_cfc_rpow (hD _) (-q)] using hD_inv_int q hq)
      simpa only [nuc_cfc_rpow hC (-q), nuc_cfc_rpow (hD _) (-q)] using hs
    exact ⟨hwm, finish_strongLogMaj hC hD hX hwm hdet⟩
  tfae_have 2 → 1 := fun h2 ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨logMaj_empty Fintype.card_eq_zero _ _, by simp⟩
    have hX := integrable_coord_of_integrable_pi
      (int_log_eig_inv hD hD_meas hD_bdd (hD_inv_int 1 one_pos))
    have hwm := logMaj_of_pref hC hD hX fun k ↦
      pass_shift_lim hC hD hD_meas hD_bdd hX k fun δ hδ ↦ rpow_shift_pref_geom hC hD hD_meas
        hD_bdd hδ (fun N f hfc _ hfp hfv hfi ↦ h2 N f hfc hfp hfv hfi) k
    have hdet : ∫ τ, Real.log (RCLike.re (D τ).det) ∂ν ≤ Real.log (RCLike.re C.det) := by
      refine det_rev_core hC hD hD_meas hD_bdd hD_inv_int fun q hq ↦ ?_
      obtain ⟨hfqc, hfqp, hfqv, _⟩ := rpow_neg_props (q := q)
      let Y : Ω → ℝ := fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-q))
      let Llo : ℝ := Real.log ((Fintype.card ι : ℝ) * (max B 1) ^ (-q))
      have hBp : 0 < max B 1 := by positivity
      have hYp : ∀ τ, 0 < Y τ := fun τ ↦ lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
        (Real.rpow_pos_of_pos hBp (-q))) (s1_rpow_ge (hD τ) (hD_bdd τ) hq)
      have hlYi : Integrable (fun τ ↦ Real.log (Y τ)) ν :=
        ((hD_inv_int q hq).add (integrable_const (|Llo| + 1))).mono'
          (Real.measurable_log.comp_aemeasurable
            (aem_s1_rpow hD hD_meas (-q))).aestronglyMeasurable
          (ae_of_all ν fun τ ↦ by
            rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
            have hlo : Llo ≤ Real.log (Y τ) := Real.log_le_log
              (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Real.rpow_pos_of_pos hBp (-q)))
              (s1_rpow_ge (hD τ) (hD_bdd τ) hq)
            have hhi := Real.log_le_sub_one_of_pos (hYp τ)
            have hsn := Matrix.schattenNorm_nonneg 1 ((D τ) ^ (-q))
            exact abs_le.mpr ⟨by linarith [neg_abs_le Llo], by linarith [abs_nonneg Llo]⟩)
      have heqn : ∀ τ, nucN 𝕜 ι
          (cfc (fun x : ℝ ↦ if 0 < x then x ^ (-q) else 0) (D τ)).toEuclideanLin = Y τ :=
        fun τ ↦ nuc_cfc_rpow (hD τ) (-q)
      have hsp := h2 (nucN 𝕜 ι) _ hfqc hfqp hfqv (Or.inr (by simp_rw [heqn]; exact hlYi))
      rw [nuc_cfc_rpow hC (-q)] at hsp; simp_rw [heqn] at hsp
      have hIp : 0 < ∫ τ, Y τ ∂ν := by
        refine (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))
          (Real.rpow_pos_of_pos hBp (-q))).trans_le ?_
        have hm := integral_mono (integrable_const ((Fintype.card ι : ℝ) * (max B 1) ^ (-q)))
          (hD_inv_int q hq) fun τ ↦ s1_rpow_ge (hD τ) (hD_bdd τ) hq
        rwa [integral_const, probReal_univ, one_smul] at hm
      have hjens : ∫ τ, Real.log (Y τ) ∂ν ≤ Real.log (∫ τ, Y τ ∂ν) := by
        let I0 := ∫ τ, Y τ ∂ν
        have hm := integral_mono (hlYi.sub (integrable_const (Real.log I0)))
          (((hD_inv_int q hq).div_const I0).sub (integrable_const 1)) fun τ ↦ by
            change Real.log (Y τ) - Real.log I0 ≤ Y τ / I0 - 1
            rw [← Real.log_div (hYp τ).ne' hIp.ne']
            exact Real.log_le_sub_one_of_pos (div_pos (hYp τ) hIp)
        change (∫ τ, (Real.log (Y τ) - Real.log I0) ∂ν) ≤ ∫ τ, (Y τ / I0 - 1) ∂ν at hm
        rw [integral_sub hlYi (integrable_const _), integral_sub ((hD_inv_int q hq).div_const I0)
          (integrable_const (1 : ℝ)), integral_div] at hm
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hm
        have hdiv : (∫ a : Ω, Y a ∂ν) / I0 = 1 := div_self hIp.ne'
        dsimp only [I0] at hm; linarith
      have hc := hsp.trans (Real.exp_le_exp.mpr hjens); rwa [Real.exp_log hIp] at hc
    exact ⟨hwm, finish_strongLogMaj hC hD hX hwm hdet⟩
  tfae_finish

/-- Three-way equivalence of strong log-majorization against the logarithmic integral average on
real T-positive definite tensors (`Tensor3 m m p ℝ`). -/
theorem tLogMajorization_integral_tfae {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTPD C)
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTPD (D τ)) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B)
    (hD_inv_int : ∀ q : ℝ, 0 < q → Integrable (fun τ ↦ tSchattenNorm 1 (tRpow (D τ) (-q))) ν) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy (tEigenvalues hC.1)
          (fun i ↦ Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν)) ∧
        ∏ i, tEigenvalues hC.1 i =
          ∏ i, Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → (∀ x > 0, 0 < f x) →
         ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         ((∀ A : Tensor3 m m p ℝ, tUnitarilyInvariantNorm N A = 0) ∨
           Integrable (fun τ ↦ Real.log (tUnitarilyInvariantNorm N (tCfc f (D τ)))) ν) →
         tUnitarilyInvariantNorm N (tCfc f C) ≤
           Real.exp (∫ τ, Real.log (tUnitarilyInvariantNorm N (tCfc f (D τ))) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ioi 0) → (∀ x > 0, 0 ≤ g x) →
         ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         Integrable (fun τ ↦ tUnitarilyInvariantNorm N (tCfc g (D τ))) ν →
         tUnitarilyInvariantNorm N (tCfc g C) ≤
           ∫ τ, tUnitarilyInvariantNorm N (tCfc g (D τ)) ∂ν] := by
  have hres := logMajorization_integral_tfae ((isTPD_iff_bcirc_posDef C).mp hC)
    (fun τ ↦ (isTPD_iff_bcirc_posDef (D τ)).mp (hD τ))
    (measurable_bcirc_real.comp_aemeasurable hD_meas) hD_bdd fun q hq ↦ by
      have h := hD_inv_int q hq
      change Integrable (fun τ ↦ Matrix.schattenNorm 1 (bcirc (tRpow (D τ) (-q)))) ν at h
      simpa only [bcirc_tRpow] using h
  have hN_iff : ∀ (N : UIS ℝ (Fin p × Fin m)),
      (∀ A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ, N A.toEuclideanLin = 0) ↔
      (∀ A : Tensor3 m m p ℝ, tUnitarilyInvariantNorm N A = 0) := fun N ↦ by
    obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
    refine ⟨fun h A ↦ h (bcirc A), fun h M ↦ ?_⟩
    by_cases hgnz : ∃ j₀ : Fin (Fintype.card (Fin p × Fin m)), gN (Pi.single j₀ 1) ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hgnz
      have h1 := h (tOne m p ℝ); change N (bcirc (tOne m p ℝ)).toEuclideanLin = 0 at h1
      rw [bcirc_tOne] at h1; exact absurd h1 (nuc_one_nz N hgN hNgN hj₀)
    · push Not at hgnz; rw [hNgN M]; exact g_eq_zero gN hgnz _
  simp_rw [← bcirc_tCfc, hN_iff] at hres; exact hres

/-- Ready-to-call geometric-mean implication `(1) ⟹ (2)` of strong log-majorization with integral
average for uniformly positive definite matrices over `RCLike 𝕜` (automatically discharging
integrability on `[ε, B]`). -/
theorem logMajorization_integral_posDef_imp_geom {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i)
    (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
        (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) ∧
      ∏ i, hC.isHermitian.eigenvalues₀ i =
        ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x)))) :
    N (cfc f C).toEuclideanLin ≤ Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν) :=
  bdd_imp_geom hC hD hD_meas hε hD_lo hD_bdd N hf_pos hf_conv
    ((maj_log_avg hC hD (integrable_coord_of_integrable_pi
      (int_log_eig_bdd hD hD_meas hε hD_lo hD_bdd)) hmaj).weaklySubmajorizedBy_comp_convexOn
      hf_conv fun _ ↦ Set.mem_univ _)

/-- Ready-to-call arithmetic-mean implication `(1) ⟹ (3)` of strong log-majorization with integral
average for uniformly positive definite matrices over `RCLike 𝕜` (automatically discharging
integrability on `[ε, B]`). -/
theorem logMajorization_integral_posDef_imp_arith {Ω 𝕜 ι : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i)
    (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
        (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) ∧
      ∏ i, hC.isHermitian.eigenvalues₀ i =
        ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x))) :
    N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν :=
  bdd_imp_arith hC hD hD_meas hε hD_lo hD_bdd N hg_nn hg_conv
    ((maj_log_avg hC hD (integrable_coord_of_integrable_pi
      (int_log_eig_bdd hD hD_meas hε hD_lo hD_bdd)) hmaj).weaklySubmajorizedBy_comp_convexOn
      hg_conv fun _ ↦ Set.mem_univ _)

/-- Three-way equivalence of strong log-majorization against the logarithmic integral average for
uniformly positive definite matrices over `RCLike 𝕜` (without monotonicity or integrability side
conditions on `f` or `g`). -/
theorem logMajorization_integral_posDef_tfae {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i)
    (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
          (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) ∧
        ∏ i, hC.isHermitian.eigenvalues₀ i =
          ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → (∀ x > 0, 0 < f x) →
         ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         N (cfc f C).toEuclideanLin ≤
           Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ioi 0) → (∀ x > 0, 0 ≤ g x) →
         ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν] := by
  have htfae := logMajorization_integral_tfae hC hD hD_meas hD_bdd fun q _ ↦
    int_bdd (aem_s1_rpow hD hD_meas (-q)) (lo := 0)
      (hi := (Fintype.card ι : ℝ) * ε ^ (-q)) (fun _ ↦ Matrix.schattenNorm_nonneg 1 _) fun τ ↦ by
        rw [s1_rpow_eq (hD τ) (-q), show (Fintype.card ι : ℝ) * ε ^ (-q) =
          ∑ _j : Fin (Fintype.card ι), ε ^ (-q)
          by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]]
        exact sum_le_sum fun j _ ↦ Real.rpow_le_rpow_of_nonpos hε (hD_lo τ j) (by linarith)
  tfae_have 1 → 2 := fun hmaj N f _ hfp hfc ↦
    logMajorization_integral_posDef_imp_geom hC hD hD_meas hε hD_lo hD_bdd hmaj N hfp hfc
  tfae_have 1 → 3 := fun hmaj N g _ hgn hgc ↦
    logMajorization_integral_posDef_imp_arith hC hD hD_meas hε hD_lo hD_bdd hmaj N hgn hgc
  tfae_have 2 → 1 := fun h2 ↦ (htfae.out 2 1).mp fun N f hfc hfp hfv _ ↦ h2 N f hfc hfp hfv
  tfae_have 3 → 1 := fun h3 ↦ (htfae.out 3 1).mp fun N g hgc hgn hgv _ ↦ h3 N g hgc hgn hgv
  tfae_finish

/-- Three-way equivalence of strong log-majorization against the logarithmic integral average for
uniformly T-positive definite real T-product tensors (`Tensor3 m m p ℝ`). -/
theorem tLogMajorization_integral_tpd_tfae {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTPD C)
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTPD (D τ)) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ tEigenvalues (hD τ).1 i)
    (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy (tEigenvalues hC.1)
          (fun i ↦ Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν)) ∧
        ∏ i, tEigenvalues hC.1 i =
          ∏ i, Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → (∀ x > 0, 0 < f x) →
         ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         tUnitarilyInvariantNorm N (tCfc f C) ≤
           Real.exp (∫ τ, Real.log (tUnitarilyInvariantNorm N (tCfc f (D τ))) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ioi 0) → (∀ x > 0, 0 ≤ g x) →
         ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         tUnitarilyInvariantNorm N (tCfc g C) ≤
           ∫ τ, tUnitarilyInvariantNorm N (tCfc g (D τ)) ∂ν] := by
  have hres := logMajorization_integral_posDef_tfae ((isTPD_iff_bcirc_posDef C).mp hC)
    (fun τ ↦ (isTPD_iff_bcirc_posDef (D τ)).mp (hD τ))
    (measurable_bcirc_real.comp_aemeasurable hD_meas) hε hD_lo hD_bdd
  simp_rw [← bcirc_tCfc] at hres; exact hres


end Papers.arxiv_2109_13831
end
