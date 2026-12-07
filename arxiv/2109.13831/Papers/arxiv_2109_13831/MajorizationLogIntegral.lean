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

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.LogMajorization
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.MajorizationIntegral
public import Papers.arxiv_2109_13831.TProduct
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Rpow

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Log-Majorization with Integral Average (Section 3.3, Theorem 7)

Formalizes the weak log-majorization equivalence (Theorem 7) from Section 3.3 of
*T-product Tensor Expander Chernoff Bound* (`arXiv:2109.13831v1`):
`weakLogMajorization_integral_tfae`, `tWeakLogMajorization_integral_tfae`,
`weakLogMajorization_posSemidef_integral_tfae`, `tWeakLogMajorization_tpsd_integral_tfae`,
`not_weakLogMajorization_imp_nonmonotone`, `weakLogMajorization_posSemidef_integral_iff`,
and `tWeakLogMajorization_tpsd_integral_iff`, plus shared log-majorization and integrability
(`aem_sum`, `int_bdd`) infrastructure used by `Papers.arxiv_2109_13831.MajorizationLogStrong`.

## Main declarations

- `Papers.arxiv_2109_13831.eigenvalues₀_add_smul_one`, `gauge_exp_convex_combination_le`,
  `convexOn_log_gauge_exp`, `gauge_exp_integral_le_exp_integral_log_gauge_of_integrable`,
  `isLogMajorizedBy_and_prod_eq_iff_majorizedBy_log`, `not_weakLogMajorization_imp_nonmonotone`,
  `weakLogMajorization_integral_imp_geom`, `weakLogMajorization_integral_imp_arith`,
  `weakLogMajorization_integral_tfae`, `tWeakLogMajorization_integral_tfae`,
  `weakLogMajorization_posSemidef_integral_tfae`, `tWeakLogMajorization_tpsd_integral_tfae`,
  `weakLogMajorization_posSemidef_integral_iff`, `tWeakLogMajorization_tpsd_integral_iff`.

## Source correspondence & errata

- `TProd_Major_Expander_v2.tex` (`arXiv:2109.13831v1`, Sec. 3.3): Theorem 7 (`\label{thm:weak int
  average thm 7}`, Eq. 842–854; lacks `MonotoneOn`, disproved on `Tensor3 1 1 1 ℝ` in
  `not_weakLogMajorization_imp_nonmonotone`). Lemma 6 and Theorem 8 live in
  `Papers.arxiv_2109_13831.MajorizationLogStrong`.
-/

public section
noncomputable section
open Finset Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder MatrixOrder NNReal Real Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

private abbrev kfN (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (k : ℕ) :=
  TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι) k

/-- Sorted eigenvalues of `A + (δ : 𝕜) • 1` equal `hA.eigenvalues₀ i + δ`. -/
theorem eigenvalues₀_add_smul_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (δ : ℝ)
    (hAd : (A + (δ : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian := hA.add
      (Matrix.isHermitian_one.smul (by rw [isSelfAdjoint_iff]; exact RCLike.conj_ofReal δ))) :
    hAd.eigenvalues₀ = fun i ↦ hA.eigenvalues₀ i + δ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  refine funext (congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAd) finrank_euclideanSpace b
    (fun _ _ h ↦ add_le_add (hA.eigenvalues₀_antitone h) le_rfl) fun k ↦ ?_))
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    show (1 : Matrix ι ι 𝕜).toEuclideanLin (b k) = b k by simp [Matrix.toEuclideanLin],
    show A.toEuclideanLin (b k) = (hA.eigenvalues₀ k : 𝕜) • b k from
      hT.apply_eigenvectorBasis finrank_euclideanSpace k, ← add_smul]; push_cast; rfl

private lemma add_inv_tendsto (a : ℝ) (c : ℕ) :
    Tendsto (fun n : ℕ ↦ a + (n + (c : ℝ))⁻¹) atTop (𝓝 a) := by
  simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := a)).add
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma tendsto_add_inv_nhdsWithin (a : ℝ) (ha : 0 ≤ a) (c : ℕ) :
    Tendsto (fun m : ℕ ↦ a + (m + (c : ℝ))⁻¹) atTop (nhdsWithin a (Ici 0)) :=
  tendsto_nhdsWithin_iff.mpr ⟨add_inv_tendsto a c,
    Eventually.of_forall fun _ ↦ add_nonneg ha (inv_nonneg.mpr (by positivity))⟩

section Helpers
variable {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

lemma aem_sum {κ : Type*} (s : Finset κ) {f : κ → Ω → ℝ}
    (hf : ∀ i ∈ s, AEMeasurable (f i) ν) : AEMeasurable (fun τ ↦ ∑ i ∈ s, f i τ) ν :=
  Finset.aemeasurable_fun_sum s hf

private lemma abs_le_max_abs {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) : |x| ≤ max |lo| |hi| :=
  abs_le.mpr ⟨by linarith [neg_abs_le lo, le_max_left |lo| |hi|],
    by linarith [le_abs_self hi, le_max_right |lo| |hi|]⟩

private lemma int_pi {r : ℕ} {Z : Ω → Fin r → ℝ} (hZ : ∀ j, Integrable (fun τ ↦ Z τ j) ν) :
    Integrable Z ν :=
  (integrable_finsetSum univ fun j _ ↦ (hZ j).norm).mono'
    (aemeasurable_pi_iff.mpr fun j ↦ (hZ j).aemeasurable).aestronglyMeasurable
    (ae_of_all ν fun τ ↦ (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
      fun j ↦ single_le_sum (fun k _ ↦ norm_nonneg (Z τ k)) (mem_univ j))

lemma int_bdd [IsFiniteMeasure ν] {f : Ω → ℝ} (hm : AEMeasurable f ν) {lo hi : ℝ}
    (hlo : ∀ τ, lo ≤ f τ) (hhi : ∀ τ, f τ ≤ hi) : Integrable f ν :=
  Integrable.of_bound hm.aestronglyMeasurable (max |lo| |hi|)
    (ae_of_all ν fun τ ↦ by rw [Real.norm_eq_abs]; exact abs_le_max_abs (hlo τ) (hhi τ))

lemma logMaj_empty {r : ℕ} (hr : r = 0) (a b : Fin r → ℝ) : TauCeti.IsLogMajorizedBy a b := by
  subst hr; exact TauCeti.isLogMajorizedBy_iff.mpr ⟨fun i _ _ ↦ Fin.elim0 i,
    fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

private lemma eig_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i : Fin (Fintype.card ι)) :
    0 < hA.isHermitian.eigenvalues₀ i := by
  rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq i]; exact hA.eigenvalues_pos _

lemma eig_le {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {B : ℝ} (hAB : ‖A‖ ≤ B)
    (i : Fin (Fintype.card ι)) (c : ℝ) : hA.eigenvalues₀ i ≤ max B c :=
  (((le_abs_self _).trans (abs_eigenvalues₀_le_norm hA i)).trans hAB).trans (le_max_left B c)

lemma spec_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) {t : ℝ} (ht : t ∈ spectrum ℝ A) : 0 < t := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨q, rfl⟩ := ht
  exact hA.eigenvalues_pos q

private lemma spec_nn {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    0 ≤ t := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨q, rfl⟩ := ht
  exact hA.eigenvalues_nonneg q

lemma log_re_det_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    Real.log (RCLike.re A.det) =
      ∑ i : Fin (Fintype.card ι), Real.log (hA.isHermitian.eigenvalues₀ i) := by
  rw [show RCLike.re A.det = ∏ i : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ i by
      rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
      exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _
        fun i ↦ (hA.isHermitian.eigenvalues_apply_equivOfCardEq i).symm).symm,
    Real.log_prod fun i _ ↦ (eig_pos hA i).ne']

lemma s1_rpow_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) (s : ℝ) :
    Matrix.schattenNorm 1 (A ^ s) =
      ∑ i : Fin (Fintype.card ι), (hA.isHermitian.eigenvalues₀ i) ^ s := by
  rw [Matrix.schattenNorm_one, ← TauCeti.sum_decSort (fun i ↦ (hA.isHermitian.eigenvalues₀ i) ^ s)]
  refine sum_congr rfl fun i _ ↦ ?_
  have hnn : ∀ t ∈ spectrum ℝ A, 0 ≤ t ^ s :=
    fun t ht ↦ (Real.rpow_pos_of_pos (spec_pos hA ht) s).le
  rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg,
    Matrix.singularValues_toEuclideanLin_of_posSemidef (Matrix.posSemidef_cfc_of_nonneg hnn) i,
    eigenvalues₀_cfc_eq_decSort hA.isHermitian hnn]

lemma nuc_cfc_rpow {A : Matrix ι ι 𝕜} (hA : A.PosDef) (s : ℝ) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι)
        (cfc (fun x : ℝ ↦ if 0 < x then x ^ s else 0) A).toEuclideanLin =
      Matrix.schattenNorm 1 (A ^ s) := by
  rw [cfc_congr (g := fun t : ℝ ↦ t ^ s) fun t ht ↦ by simp [spec_pos hA ht],
    nuclear_cfc_eq_sum hA.isHermitian fun t ht ↦ (Real.rpow_pos_of_pos (spec_pos hA ht) s).le,
    s1_rpow_eq hA s]

lemma aem_log_eig [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).IsHermitian) (hm : AEMeasurable D ν) :
    AEMeasurable (fun τ i ↦ Real.log ((hD τ).eigenvalues₀ i)) ν :=
  (measurable_pi_iff.mpr fun i ↦ Real.measurable_log.comp (measurable_pi_apply i)).comp_aemeasurable
    (aemeasurable_eigenvalues₀_comp hD hm)

lemma aem_rpow_eig [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) (j : Fin (Fintype.card ι)) (s : ℝ) :
    AEMeasurable (fun τ ↦ ((hD τ).isHermitian.eigenvalues₀ j) ^ s) ν := by
  simp_rw [Real.rpow_def_of_pos (eig_pos (hD _) j)]
  exact Real.measurable_exp.comp_aemeasurable (((@measurable_pi_apply (Fin (Fintype.card ι))
    (fun _ ↦ ℝ) _ j).mul_const s).comp_aemeasurable (aem_log_eig (fun τ ↦ (hD τ).isHermitian) hm))

lemma int_log_eig_bdd [IsFiniteMeasure ν] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) {ε B : ℝ}
    (hε : 0 < ε) (hlo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i) (hbdd : ∀ τ, ‖D τ‖ ≤ B) :
    Integrable (fun τ i ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ i)) ν :=
  int_pi fun i ↦ int_bdd ((measurable_pi_apply i).comp_aemeasurable
    (aem_log_eig (fun τ ↦ (hD τ).isHermitian) hm)) (fun τ ↦ Real.log_le_log hε (hlo τ i))
    fun τ ↦ Real.log_le_log (eig_pos (hD τ) i) (eig_le (hD τ).isHermitian (hbdd τ) i 1)

lemma int_log_eig_inv [IsFiniteMeasure ν] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) {B : ℝ}
    (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (hinv1 : Integrable (fun τ ↦ Matrix.schattenNorm 1 ((D τ) ^ (-1 : ℝ))) ν) :
    Integrable (fun τ i ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ i)) ν := by
  refine int_pi fun i ↦ (hinv1.add (integrable_const (|Real.log (max B 1)| + 1))).mono'
    ((measurable_pi_apply i).comp_aemeasurable
      (aem_log_eig (fun τ ↦ (hD τ).isHermitian) hm)).aestronglyMeasurable (ae_of_all ν fun τ ↦ ?_)
  have hp := eig_pos (hD τ) i
  have hhi := Real.log_le_log hp (eig_le (hD τ).isHermitian (hbdd τ) i 1)
  have hil : ((hD τ).isHermitian.eigenvalues₀ i)⁻¹ ≤ Matrix.schattenNorm 1 ((D τ) ^ (-1 : ℝ)) := by
    rw [s1_rpow_eq (hD τ) (-1), ← Real.rpow_neg_one]
    exact single_le_sum (fun k _ ↦ (Real.rpow_pos_of_pos (eig_pos (hD τ) k) (-1)).le) (mem_univ i)
  have hnl : -Real.log ((hD τ).isHermitian.eigenvalues₀ i) ≤
      Matrix.schattenNorm 1 ((D τ) ^ (-1 : ℝ)) - 1 := by
    rw [← Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hp)]
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have hsn := Matrix.schattenNorm_nonneg 1 ((D τ) ^ (-1 : ℝ))
  exact abs_le.mpr ⟨by linarith [abs_nonneg (Real.log (max B 1))],
    by linarith [le_abs_self (Real.log (max B 1))]⟩

private lemma anti_int_log {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef)
    (hX : ∀ i, Integrable (fun τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ i)) ν) :
    Antitone (fun i ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν) := fun i j hij ↦
  integral_mono (hX j) (hX i) fun τ ↦
    Real.log_le_log (eig_pos (hD τ) j) ((hD τ).isHermitian.eigenvalues₀_antitone hij)

lemma g_single_eq {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ)) (hg : g.IsSymmetricGauge) (j₀ j : Fin r) :
    g (Pi.single j 1) = g (Pi.single j₀ 1) := by
  rw [← show (Pi.single j₀ (1 : ℝ)) ∘ (Equiv.swap j₀ j) = Pi.single j 1 by
      ext k; by_cases hkj : k = j <;> by_cases hkj0 : k = j₀ <;>
        simp_all [Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne,
          Pi.single_eq_of_ne],
    hg.map_comp_perm (Equiv.swap j₀ j)]

lemma g_single_pos {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ)) (hg : g.IsSymmetricGauge)
    {j₀ : Fin r} (hj₀ : g (Pi.single j₀ 1) ≠ 0) (j : Fin r) : 0 < g (Pi.single j 1) := by
  rw [g_single_eq g hg j₀ j]; exact lt_of_le_of_ne (apply_nonneg g _) hj₀.symm

lemma g_eq_zero {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ))
    (hgnz : ∀ j : Fin r, g (Pi.single j 1) = 0) (u : Fin r → ℝ) : g u = 0 := by
  have hle : ∀ s : Finset (Fin r), g (∑ j ∈ s, u j • Pi.single j (1 : ℝ)) ≤ 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [map_zero]
    | @insert j s hj ih => rw [sum_insert hj]; exact (map_add_le_add g _ _).trans (by
        rw [map_smul_eq_mul, hgnz j, mul_zero, zero_add]; exact ih)
  exact le_antisymm (by rw [show u = ∑ j : Fin r, u j • Pi.single j (1 : ℝ) by
    ext k; simp [Finset.sum_apply, Pi.single_apply]]; exact hle univ) (apply_nonneg g _)

lemma g_coord_le {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ)) (hg : g.IsSymmetricGauge)
    (u : Fin r → ℝ) (j : Fin r) : |u j| * g (Pi.single j 1) ≤ g u := by
  have h := hg.apply_le_of_abs_le (x := (u j) • Pi.single j (1 : ℝ)) (y := u) fun k ↦ by
    by_cases hk : k = j <;> simp [hk, Pi.single_eq_of_ne]
  rwa [map_smul_eq_mul, Real.norm_eq_abs] at h

private lemma g_exp_pos {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ)) (hg : g.IsSymmetricGauge)
    {j₀ : Fin r} (hj₀ : g (Pi.single j₀ 1) ≠ 0) (u : Fin r → ℝ) :
    0 < g (fun j ↦ Real.exp (u j)) := by
  have h := g_coord_le g hg (fun j ↦ Real.exp (u j)) j₀; rw [abs_of_pos (Real.exp_pos _)] at h
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (lt_of_le_of_ne (apply_nonneg g _) hj₀.symm)) h

end Helpers

/-- Multiplicative log-convexity of `u ↦ g (fun j ↦ Real.exp (u j))` for any symmetric gauge
`g : Seminorm ℝ (Fin r → ℝ)` and `t ∈ (0, 1)`. -/
theorem gauge_exp_convex_combination_le {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ))
    (hg : g.IsSymmetricGauge) (u v : Fin r → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    g (fun j ↦ Real.exp ((1 - t) * u j + t * v j)) ≤
      (g (fun j ↦ Real.exp (u j))) ^ (1 - t) * (g (fun j ↦ Real.exp (v j))) ^ t := by
  let p : Fin 2 → ℝ := ![(1 - t)⁻¹, t⁻¹]
  let x : Fin 2 → Fin r → ℝ := ![fun j ↦ Real.exp ((1 - t) * u j), fun j ↦ Real.exp (t * v j)]
  have hle := gauge_prod_rpow_le g hg p (fun i ↦ by
    fin_cases i <;> [exact inv_pos.mpr (sub_pos.mpr ht1); exact inv_pos.mpr ht0])
    (by simp [Fin.sum_univ_two, p]) x (fun i _ ↦ by fin_cases i <;> exact (Real.exp_pos _).le)
  have hxy : (fun j ↦ ∏ i : Fin 2, x i j) = fun j ↦ Real.exp ((1 - t) * u j + t * v j) :=
    funext fun j ↦ by simp [Fin.prod_univ_two, x, Real.exp_add]
  have hx0 : (fun j ↦ x 0 j ^ p 0) = fun j ↦ Real.exp (u j) := funext fun j ↦ by
    simp only [x, p, Matrix.cons_val_zero]
    rw [← Real.exp_mul, mul_right_comm, mul_inv_cancel₀ (sub_pos.mpr ht1).ne', one_mul]
  have hx1 : (fun j ↦ x 1 j ^ p 1) = fun j ↦ Real.exp (v j) := funext fun j ↦ by
    change (Real.exp (t * v j)) ^ t⁻¹ = Real.exp (v j)
    rw [← Real.exp_mul, mul_right_comm, mul_inv_cancel₀ ht0.ne', one_mul]
  rw [hxy, Fin.prod_univ_two, hx0, hx1] at hle; simpa [p] using hle

/-- Convexity of `u ↦ Real.log (g (fun j ↦ Real.exp (u j)))` on `Fin r → ℝ` when `g` is nonzero
on some standard basis vector. -/
theorem convexOn_log_gauge_exp {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ)) (hg : g.IsSymmetricGauge)
    (hgnz : ∃ j₀ : Fin r, g (Pi.single j₀ 1) ≠ 0) :
    ConvexOn ℝ Set.univ (fun u : Fin r → ℝ ↦ Real.log (g (fun j ↦ Real.exp (u j)))) := by
  obtain ⟨j₀, hj₀⟩ := hgnz; have hp := g_exp_pos g hg hj₀
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | _; · rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [show a = 1 by linarith]; simp
  have h := Real.log_le_log (hp _) (gauge_exp_convex_combination_le g hg u v hb_pos (by linarith))
  rw [Real.log_mul (Real.rpow_pos_of_pos (hp u) _).ne' (Real.rpow_pos_of_pos (hp v) _).ne',
    Real.log_rpow (hp u), Real.log_rpow (hp v), show 1 - b = a by linarith] at h
  simpa [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using h

/-- General Jensen inequality for `u ↦ Real.log (g (exp ∘ u))` under `Integrable` hypotheses on `X`
and `τ ↦ Real.log (g (exp ∘ X τ))` (or when `g` vanishes on basis vectors). -/
theorem gauge_exp_integral_le_exp_integral_log_gauge_of_integrable {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {r : ℕ}
    (g : Seminorm ℝ (Fin r → ℝ)) (hg : g.IsSymmetricGauge) {X : Ω → Fin r → ℝ}
    (hX_int : Integrable X ν)
    (hlog_int : (∀ j : Fin r, g (Pi.single j 1) = 0) ∨
      Integrable (fun τ ↦ Real.log (g (fun j ↦ Real.exp (X τ j)))) ν) :
    g (fun j ↦ Real.exp (∫ τ, X τ j ∂ν)) ≤
      Real.exp (∫ τ, Real.log (g (fun j ↦ Real.exp (X τ j))) ∂ν) := by
  by_cases hgnz : ∃ j₀ : Fin r, g (Pi.single j₀ 1) ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hgnz; have hp := g_exp_pos g hg hj₀
    have hc : Continuous (fun u : Fin r → ℝ ↦ Real.log (g (fun j ↦ Real.exp (u j)))) :=
      Continuous.log ((seminorm_fin_continuous g).comp
        (continuous_pi fun j ↦ Real.continuous_exp.comp (continuous_apply j))) fun u ↦ (hp u).ne'
    have hj := (convexOn_log_gauge_exp g hg ⟨j₀, hj₀⟩).map_integral_le hc.continuousOn
      isClosed_univ (ae_of_all ν fun _ ↦ Set.mem_univ _) hX_int
      (hlog_int.resolve_left fun h0 ↦ hj₀ (h0 j₀))
    rw [show (∫ τ, X τ ∂ν) = fun j ↦ ∫ τ, X τ j ∂ν from funext fun j ↦ by
      simpa only [ContinuousLinearMap.proj_apply] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).integral_comp_comm
          hX_int).symm] at hj
    have hex := Real.exp_le_exp.mpr hj; rwa [Real.exp_log (hp _)] at hex
  · push Not at hgnz; rw [g_eq_zero g hgnz]; exact (Real.exp_pos _).le

private lemma logMaj_iff_ws_log {r : ℕ} {x y : Fin r → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hxp : ∀ i, 0 < x i) (hyp : ∀ i, 0 < y i) :
    TauCeti.IsLogMajorizedBy x y ↔ TauCeti.WeaklySubmajorizedBy (Real.log ∘ x) (Real.log ∘ y) := by
  rw [TauCeti.isLogMajorizedBy_iff, TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone (x := Real.log ∘ x) fun _ _ hij ↦
      Real.log_le_log (hxp _) (hx hij),
    TauCeti.decSort_eq_self_of_antitone (x := Real.log ∘ y) fun _ _ hij ↦
      Real.log_le_log (hyp _) (hy hij)]
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨hx, hy, fun i ↦ (hxp i).le, fun i ↦ (hyp i).le, fun k ↦ ?_⟩⟩
  · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; dsimp only [Function.comp_apply]
    rw [← Real.log_prod (fun j _ ↦ (hxp j).ne'), ← Real.log_prod (fun j _ ↦ (hyp j).ne')]
    exact Real.log_le_log (prod_pos fun j _ ↦ hxp j) (h.2.2.2.2 k)
  · have hk := h k; rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at hk
    dsimp only [Function.comp_apply] at hk; rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_sum] at hk
    exact le_of_eq_of_le (prod_congr rfl fun j _ ↦ (Real.exp_log (hxp j)).symm)
      (hk.trans_eq (prod_congr rfl fun j _ ↦ Real.exp_log (hyp j)))

/-- On positive antitone tuples, strong log-majorization (`TauCeti.IsLogMajorizedBy` together with
equal full products) is equivalent to additive majorization of coordinatewise logarithms. -/
theorem isLogMajorizedBy_and_prod_eq_iff_majorizedBy_log {r : ℕ} {x y : Fin r → ℝ}
    (hx_anti : Antitone x) (hy_anti : Antitone y) (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) :
    (TauCeti.IsLogMajorizedBy x y ∧ ∏ i, x i = ∏ i, y i) ↔
      TauCeti.MajorizedBy (Real.log ∘ x) (Real.log ∘ y) := by
  rw [logMaj_iff_ws_log hx_anti hy_anti hx_pos hy_pos,
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine and_congr_right fun _ ↦ ?_; dsimp only [Function.comp_apply]
  rw [← Real.log_prod (fun j _ ↦ (hx_pos j).ne'), ← Real.log_prod (fun j _ ↦ (hy_pos j).ne')]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩; have hex := congrArg Real.exp h
  rwa [Real.exp_log (prod_pos fun j _ ↦ hx_pos j),
    Real.exp_log (prod_pos fun j _ ↦ hy_pos j)] at hex

lemma rpow_slope_props {a : ℝ} (ha : 0 < a) :
    (∀ p ∈ Set.Ioc (0 : ℝ) 1, Real.log a ≤ (a ^ p - 1) / p ∧ (a ^ p - 1) / p ≤ a - 1) ∧
      Tendsto (fun p : ℝ ↦ (a ^ p - 1) / p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.log a)) := by
  refine ⟨fun p ⟨hp0, hp1⟩ ↦ ⟨(le_div_iff₀ hp0).mpr (by
      have h := Real.add_one_le_exp (p * Real.log a)
      rw [add_comm, mul_comm p, ← Real.rpow_def_of_pos ha] at h; linarith),
    (div_le_iff₀ hp0).mpr (by
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log a))
        (sub_nonneg.mpr hp1) hp0.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log ha] at hc
      rw [mul_comm p (Real.log a), ← Real.rpow_def_of_pos ha] at hc; linarith)⟩, ?_⟩
  have hd : HasDerivAt (fun p : ℝ ↦ Real.exp (p * Real.log a)) (Real.log a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log a)).exp
  refine hd.tendsto_slope_zero_right.congr' (eventually_nhdsWithin_of_forall fun p _ ↦ ?_)
  simp only [smul_eq_mul, zero_add, zero_mul, Real.exp_zero, Real.rpow_def_of_pos ha,
    mul_comm (Real.log a) p, div_eq_inv_mul]

private lemma convex_log_exp_add {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (Real.exp t + δ)) := by
  let g₁ : Seminorm ℝ (Fin 2 → ℝ) := (normSeminorm ℝ (PiLp 1 fun _ : Fin 2 ↦ ℝ)).comp
    (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  have h1 : g₁ (Pi.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    change ‖WithLp.toLp 1 (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)‖ ≠ 0
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp
  let A : ℝ →ᵃ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun t ↦ ![t, Real.log δ], linear := LinearMap.pi ![LinearMap.id, 0]
      map_vadd' := fun p v ↦ by ext i; fin_cases i <;> simp [vadd_eq_add, add_comm] }
  refine ((convexOn_log_gauge_exp g₁ (Seminorm.isSymmetricGauge_piLp 1) ⟨0, h1⟩).comp_affineMap
    A).congr fun t _ ↦ ?_
  change Real.log ‖WithLp.toLp 1 (fun j : Fin 2 ↦ Real.exp (![t, Real.log δ] j))‖ =
    Real.log (Real.exp t + δ)
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  simp [abs_of_pos (Real.exp_pos _), Real.exp_log hδ, abs_of_pos hδ]

/-! ### 1. Weak Log-Majorization with Integral Average -/

/-- Without non-decreasing (`MonotoneOn`) assumptions on `f` and `g` on `(0, ∞)`, weak
log-majorization against the logarithmic integral average does not imply either the geometric-mean
or the arithmetic-mean unitarily invariant norm bound, even on `1 × 1 × 1` TPD tensors. -/
theorem not_weakLogMajorization_imp_nonmonotone :
    ∃ (ν : Measure Unit) (_ : IsProbabilityMeasure ν)
      (C : Tensor3 1 1 1 ℝ) (hC : IsTPD C)
      (D : Unit → Tensor3 1 1 1 ℝ) (hD : ∀ τ, IsTPD (D τ))
      (N : TauCeti.UnitarilyInvariantSeminorm ℝ
        (EuclideanSpace ℝ (Fin 1 × Fin 1)) (EuclideanSpace ℝ (Fin 1 × Fin 1)))
      (f : ℝ → ℝ),
      AEMeasurable D ν ∧ (∀ τ i, (1 : ℝ) ≤ tEigenvalues (hD τ).1 i) ∧
      (∀ τ, tOpNorm (D τ) ≤ 2) ∧
      TauCeti.IsLogMajorizedBy (tEigenvalues hC.1)
        (fun i ↦ Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν)) ∧
      ContinuousOn f (Set.Ioi 0) ∧ (∀ x > 0, 0 < f x) ∧
      ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) ∧
      ConvexOn ℝ Set.univ (fun x ↦ f (Real.exp x)) ∧
      ¬ (tUnitarilyInvariantNorm N (tCfc f C) ≤
          Real.exp (∫ τ, Real.log (tUnitarilyInvariantNorm N (tCfc f (D τ))) ∂ν)) ∧
      ¬ (tUnitarilyInvariantNorm N (tCfc f C) ≤
          ∫ τ, tUnitarilyInvariantNorm N (tCfc f (D τ)) ∂ν) := by
  let ν := Measure.dirac (); let C : Tensor3 1 1 1 ℝ := tOne 1 1 ℝ
  let D : Unit → Tensor3 1 1 1 ℝ := fun _ ↦ (2 : ℝ) • tOne 1 1 ℝ
  let N := TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
    (EuclideanSpace ℝ (Fin 1 × Fin 1)) (EuclideanSpace ℝ (Fin 1 × Fin 1))
  let f : ℝ → ℝ := fun x ↦ x⁻¹
  have hCb : bcirc C = 1 := by simp [C, bcirc_tOne]
  have hDb : ∀ τ, bcirc (D τ) = (2 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) :=
    fun _ ↦ by simp [D, bcirc_smul, bcirc_tOne]
  have hCp : (bcirc C).PosDef := hCb ▸ Matrix.PosDef.one
  have hDp : ∀ τ, (bcirc (D τ)).PosDef := fun τ ↦ hDb τ ▸ Matrix.PosDef.one.smul two_pos
  have hC : IsTPD C := (isTPD_iff_bcirc_posDef C).mpr hCp
  have hD : ∀ τ, IsTPD (D τ) := fun τ ↦ (isTPD_iff_bcirc_posDef (D τ)).mpr (hDp τ)
  have h1x1 : ∀ (M : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) (hM : M.IsHermitian) i,
      hM.eigenvalues₀ i = M.det := fun M hM i ↦ by
    have hd : M.det = ∏ j : Fin (Fintype.card (Fin 1 × Fin 1)), hM.eigenvalues₀ j := by
      rw [hM.det_eq_prod_eigenvalues]
      exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _
        fun j ↦ (hM.eigenvalues_apply_equivOfCardEq j).symm).symm
    have : Subsingleton (Fin (Fintype.card (Fin 1 × Fin 1))) :=
      Fin.subsingleton_iff_le_one.mpr (by simp)
    rw [Finset.prod_eq_single i (fun j _ hj ↦ absurd (Subsingleton.elim j i) hj)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hd; exact hd.symm
  have hCe : ∀ i, tEigenvalues hC.1 i = 1 := fun i ↦ by
    change hCp.isHermitian.eigenvalues₀ i = 1; rw [h1x1 _ hCp.isHermitian i, hCb, Matrix.det_one]
  have hDe : ∀ τ i, tEigenvalues (hD τ).1 i = 2 := fun τ i ↦ by
    change (hDp τ).isHermitian.eigenvalues₀ i = 2
    rw [h1x1 _ (hDp τ).isHermitian i, hDb τ, Matrix.det_smul]; norm_num
  have hNC : tUnitarilyInvariantNorm N (tCfc f C) = 1 := by
    change N (bcirc (tCfc f C)).toEuclideanLin = 1
    rw [bcirc_tCfc, nuclear_cfc_eq_sum hCp.isHermitian
      fun _ ht ↦ (inv_pos.mpr (spec_pos hCp ht)).le]
    simp [show ∀ i, hCp.isHermitian.eigenvalues₀ i = 1 from hCe]
  have hND : ∀ τ, tUnitarilyInvariantNorm N (tCfc f (D τ)) = (2 : ℝ)⁻¹ := fun τ ↦ by
    change N (bcirc (tCfc f (D τ))).toEuclideanLin = (2 : ℝ)⁻¹
    rw [bcirc_tCfc, nuclear_cfc_eq_sum (hDp τ).isHermitian
      fun _ ht ↦ (inv_pos.mpr (spec_pos (hDp τ) ht)).le]
    have hDe' : ∀ i, (hDp τ).isHermitian.eigenvalues₀ i = 2 := hDe τ
    simp [hDe']
  refine ⟨ν, inferInstance, C, hC, D, hD, N, f, aemeasurable_const,
    fun τ i ↦ by rw [hDe τ i]; norm_num, fun τ ↦ by
      change ‖bcirc (D τ)‖ ≤ 2; rw [hDb τ, norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_of_le_one_right zero_le_two Matrix.l2_opNorm_one_le, ?_,
    continuousOn_inv₀.mono fun _ (hx : 0 < _) ↦ hx.ne', fun _ hx ↦ inv_pos.mpr hx, ?_, ?_, ?_, ?_⟩
  · rw [show (fun i ↦ Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν)) = fun _ ↦ 2 from
      funext fun i ↦ by simp_rw [ν, integral_dirac, hDe () i, Real.exp_log two_pos]]
    exact TauCeti.isLogMajorizedBy_iff.mpr ⟨fun _ _ _ ↦ by simp [hCe],
      fun _ _ _ ↦ le_rfl, fun i ↦ by rw [hCe i]; norm_num, fun _ ↦ zero_le_two,
      fun _ ↦ prod_le_prod₀ (fun j _ ↦ by rw [hCe j]; norm_num)
        fun j _ ↦ by rw [hCe j]; norm_num⟩
  · rw [show (fun x : ℝ ↦ Real.log (f (Real.exp x))) = fun x ↦ -x by
      ext x; simp [f, Real.log_inv, Real.log_exp]]; exact (concaveOn_id convex_univ).neg
  · rw [show (fun x : ℝ ↦ f (Real.exp x)) = fun x ↦ Real.exp (-x) by ext x; simp [f, Real.exp_neg]]
    exact convexOn_exp.comp_linearMap (-LinearMap.id)
  · simp [hNC, hND, ν, Real.exp_neg, Real.exp_log two_pos]; norm_num
  · simp [hNC, hND, ν]; norm_num

section MajorizationCores
variable {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma g_le_ws {r : ℕ} (g : Seminorm ℝ (Fin r → ℝ)) (hg : g.IsSymmetricGauge)
    {u v : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (hwm : TauCeti.WeaklySubmajorizedBy u v) : g u ≤ g v := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort u; obtain ⟨τp, hτp⟩ := TauCeti.exists_perm_decSort v
  calc g u = g (TauCeti.decSort u) := by rw [hσ, hg.map_comp_perm]
    _ ≤ g (TauCeti.decSort v) := hg.apply_le_of_prefixSum_le (TauCeti.decSort_antitone u)
        (fun i ↦ by rw [hσ]; exact hu _) (fun k ↦ by
          simpa only [TauCeti.decSort_decSort] using TauCeti.weaklySubmajorizedBy_def.mp hwm k)
    _ = g v := by rw [hτp, hg.map_comp_perm]

lemma cfc_g_ψ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)} (hgN : gN.IsSymmetricGauge) (hNgN : ∀ M : Matrix
      ι ι 𝕜, N M.toEuclideanLin = gN fun i : Fin (Fintype.card ι) ↦
        M.toEuclideanLin.singularValues i) {A : Matrix ι ι 𝕜} (hA : A.PosDef) {f : ℝ → ℝ}
    (ψ : ℝ → ℝ) (hf_nn : ∀ x > 0, 0 ≤ f x) (hψ : ∀ x > 0, f x = ψ (Real.log x)) :
    N (cfc f A).toEuclideanLin = gN (fun j ↦ ψ (Real.log (hA.isHermitian.eigenvalues₀ j))) := by
  rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN hA.isHermitian
    fun _ ht ↦ hf_nn _ (spec_pos hA ht)]
  exact congrArg gN (funext fun j ↦ hψ _ (eig_pos hA j))

omit [IsProbabilityMeasure ν] in
lemma maj_log_avg {C : Matrix ι ι 𝕜} (hC : C.PosDef) {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef)
    (hX : ∀ i, Integrable (fun τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ i)) ν)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
        (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) ∧
      ∏ i, hC.isHermitian.eigenvalues₀ i =
        ∏ i, Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) :
    TauCeti.MajorizedBy (Real.log ∘ hC.isHermitian.eigenvalues₀)
      (fun i ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν) := by
  simpa only [Function.comp_def, Real.log_exp] using
    (isLogMajorizedBy_and_prod_eq_iff_majorizedBy_log hC.isHermitian.eigenvalues₀_antitone
      (fun _ _ hij ↦ Real.exp_le_exp.mpr (anti_int_log hD hX hij)) (eig_pos hC)
      (fun _ ↦ Real.exp_pos _)).mp hmaj

lemma logMaj_geom_core {C : Matrix ι ι 𝕜} (hC : C.PosDef) {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef)
    (hXi : Integrable (fun τ i ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ i)) ν)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)} (hgN : gN.IsSymmetricGauge)
    (hNgN : ∀ M : Matrix ι ι 𝕜,
      N M.toEuclideanLin = gN fun i : Fin (Fintype.card ι) ↦ M.toEuclideanLin.singularValues i)
    {f : ℝ → ℝ} (hfp : ∀ x > 0, 0 < f x)
    (hfc : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))))
    (hϕi : ∀ j, Integrable (fun τ ↦ Real.log (f ((hD τ).isHermitian.eigenvalues₀ j))) ν)
    (hlgi : (∀ j : Fin (Fintype.card ι), gN (Pi.single j 1) = 0) ∨
      Integrable (fun τ ↦ Real.log (N (cfc f (D τ)).toEuclideanLin)) ν)
    (hwm : let ϕ : ℝ → ℝ := fun x ↦ Real.log (f (Real.exp x))
      TauCeti.WeaklySubmajorizedBy (ϕ ∘ (Real.log ∘ hC.isHermitian.eigenvalues₀))
        (ϕ ∘ fun j ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν)) :
    N (cfc f C).toEuclideanLin ≤ Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν) := by
  let ϕ : ℝ → ℝ := fun x ↦ Real.log (f (Real.exp x))
  have hψ : ∀ x > 0, f x = Real.exp (ϕ (Real.log x)) := fun x hx ↦ by
    dsimp only [ϕ]; rw [Real.exp_log hx, Real.exp_log (hfp x hx)]
  have hDe : ∀ τ, N (cfc f (D τ)).toEuclideanLin =
      gN (fun j ↦ Real.exp (ϕ (Real.log ((hD τ).isHermitian.eigenvalues₀ j)))) :=
    fun τ ↦ cfc_g_ψ N hgN hNgN (hD τ) (fun x ↦ Real.exp (ϕ x)) (fun x hx ↦ (hfp x hx).le) hψ
  have hϕi' : ∀ j, Integrable (fun τ ↦ ϕ (Real.log ((hD τ).isHermitian.eigenvalues₀ j))) ν :=
    fun j ↦ by simpa [ϕ, Real.exp_log (eig_pos (hD _) j)] using hϕi j
  have h1 := g_le_ws gN hgN (fun _ ↦ (Real.exp_pos _).le)
    (hwm.comp_convexOn_mono convexOn_exp (fun _ _ _ _ h ↦ Real.exp_le_exp.mpr h)
      (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _))
  have h2 : gN (fun j ↦ Real.exp (ϕ (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν))) ≤
      gN (fun j ↦ Real.exp (∫ τ, ϕ (Real.log ((hD τ).isHermitian.eigenvalues₀ j)) ∂ν)) :=
    hgN.apply_le_of_abs_le fun j ↦ by
      rw [Pi.abs_apply, Pi.abs_apply, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hfc.map_integral_le (continuousOn_univ.mp
          (hfc.continuousOn isOpen_univ)).continuousOn isClosed_univ
        (ae_of_all ν fun _ ↦ Set.mem_univ _) (integrable_coord_of_integrable_pi hXi j) (hϕi' j))
  rw [cfc_g_ψ N hgN hNgN hC (fun x ↦ Real.exp (ϕ x)) (fun x hx ↦ (hfp x hx).le) hψ]; simp_rw [hDe]
  exact h1.trans (h2.trans (gauge_exp_integral_le_exp_integral_log_gauge_of_integrable gN hgN
    (int_pi hϕi') (hlgi.imp_right fun h ↦ h.congr (ae_of_all ν fun τ ↦ congrArg Real.log (hDe τ)))))

lemma logMaj_arith_core {C : Matrix ι ι 𝕜} (hC : C.PosDef) {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef)
    (hXi : Integrable (fun τ i ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ i)) ν)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)} (hgN : gN.IsSymmetricGauge)
    (hNgN : ∀ M : Matrix ι ι 𝕜,
      N M.toEuclideanLin = gN fun i : Fin (Fintype.card ι) ↦ M.toEuclideanLin.singularValues i)
    {g : ℝ → ℝ} (hgn : ∀ x > 0, 0 ≤ g x) (hgc : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)))
    (hGi : ∀ j, Integrable (fun τ ↦ g ((hD τ).isHermitian.eigenvalues₀ j)) ν)
    (hgi : Integrable (fun τ ↦ N (cfc g (D τ)).toEuclideanLin) ν)
    (hwm : let G : ℝ → ℝ := fun x ↦ g (Real.exp x)
      TauCeti.WeaklySubmajorizedBy (G ∘ (Real.log ∘ hC.isHermitian.eigenvalues₀))
        (G ∘ fun j ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν)) :
    N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν := by
  let G : ℝ → ℝ := fun x ↦ g (Real.exp x)
  have hGnn : ∀ x, 0 ≤ G x := fun x ↦ hgn _ (Real.exp_pos x)
  have hψ : ∀ x > 0, g x = G (Real.log x) := fun x hx ↦ by dsimp only [G]; rw [Real.exp_log hx]
  have hDe : ∀ τ, N (cfc g (D τ)).toEuclideanLin =
      gN (fun j ↦ G (Real.log ((hD τ).isHermitian.eigenvalues₀ j))) :=
    fun τ ↦ cfc_g_ψ N hgN hNgN (hD τ) G hgn hψ
  let Z : Ω → Fin (Fintype.card ι) → ℝ :=
    fun τ j ↦ G (Real.log ((hD τ).isHermitian.eigenvalues₀ j))
  have hZ : Integrable Z ν :=
    int_pi fun j ↦ by simpa [Z, G, Real.exp_log (eig_pos (hD _) j)] using hGi j
  have h2 : gN (fun j ↦ G (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν)) ≤
      gN (fun j ↦ ∫ τ, Z τ j ∂ν) := hgN.apply_le_of_abs_le fun j ↦ by
    change |G _| ≤ |∫ τ, Z τ j ∂ν|
    rw [abs_of_nonneg (hGnn _), abs_of_nonneg (integral_nonneg fun _ ↦ hGnn _)]
    exact hgc.map_integral_le (continuousOn_univ.mp (hgc.continuousOn isOpen_univ)).continuousOn
      isClosed_univ (ae_of_all ν fun _ ↦ Set.mem_univ _)
      (integrable_coord_of_integrable_pi hXi j) (integrable_coord_of_integrable_pi hZ j)
  have h3 : gN (fun j ↦ ∫ τ, Z τ j ∂ν) ≤ ∫ τ, gN (Z τ) ∂ν := by
    rw [show (fun j ↦ ∫ τ, Z τ j ∂ν) = ∫ τ, Z τ ∂ν from funext fun j ↦ by
      simpa only [ContinuousLinearMap.proj_apply] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card ι) ↦ ℝ)
          j).integral_comp_comm hZ]
    exact gN.convexOn.map_integral_le (seminorm_fin_continuous gN).continuousOn
      isClosed_univ (ae_of_all ν fun _ ↦ Set.mem_univ _) hZ (hgi.congr (ae_of_all ν hDe))
  rw [cfc_g_ψ N hgN hNgN hC G hgn hψ]; simp_rw [hDe]
  exact (g_le_ws gN hgN (fun _ ↦ hGnn _) hwm).trans (h2.trans h3)

private lemma bdd_int_of_comp [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) {ε B : ℝ} (hε : 0 < ε)
    (hlo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i) (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)) (hgN : gN.IsSymmetricGauge)
    {ψ : ℝ → ℝ} (hc : Continuous ψ) :
    (∀ j, Integrable (fun τ ↦ ψ (Real.log ((hD τ).isHermitian.eigenvalues₀ j))) ν) ∧
    ((∀ j : Fin (Fintype.card ι), gN (Pi.single j 1) = 0) ∨
      Integrable (fun τ ↦ Real.log (gN fun k ↦
        Real.exp (ψ (Real.log ((hD τ).isHermitian.eigenvalues₀ k))))) ν) ∧
    Integrable (fun τ ↦ gN fun k ↦ |ψ (Real.log ((hD τ).isHermitian.eigenvalues₀ k))|) ν := by
  let X : Ω → Fin (Fintype.card ι) → ℝ := fun τ j ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ j)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := Real.log ε)
    (b := Real.log (max B (ε + 1)))).bddAbove_image (continuous_norm.comp hc).continuousOn
  let M : ℝ := max M₀ 0
  have hbd : ∀ τ j, |ψ (X τ j)| ≤ M := fun τ j ↦ (hM₀ ⟨X τ j, ⟨Real.log_le_log hε (hlo τ j),
    Real.log_le_log (eig_pos (hD τ) j) (eig_le (hD τ).isHermitian (hbdd τ) j (ε + 1))⟩,
    rfl⟩).trans (le_max_left M₀ 0)
  have hψm : ∀ j, AEMeasurable (fun τ ↦ ψ (X τ j)) ν := fun j ↦
    hc.measurable.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable
      (aem_log_eig (fun τ ↦ (hD τ).isHermitian) hm))
  refine ⟨fun j ↦ int_bdd (hψm j) (fun τ ↦ (abs_le.mp (hbd τ j)).1)
      (fun τ ↦ (abs_le.mp (hbd τ j)).2), ?_,
    int_bdd ((seminorm_fin_continuous gN).measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun k ↦ continuous_abs.measurable.comp_aemeasurable (hψm k)))
      (fun _ ↦ apply_nonneg gN _) fun τ ↦ hgN.apply_le_of_abs_le fun k ↦ by
        rw [Pi.abs_apply, Pi.abs_apply, abs_abs, abs_of_nonneg (le_max_right M₀ 0)]; exact hbd τ k⟩
  by_cases hex : ∃ j, gN (Pi.single j 1) ≠ 0
  · obtain ⟨j, hj⟩ := hex; right; have hp := lt_of_le_of_ne (apply_nonneg gN _) (Ne.symm hj)
    refine int_bdd (Real.measurable_log.comp_aemeasurable
      ((seminorm_fin_continuous gN).measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr fun k ↦
        Real.measurable_exp.comp_aemeasurable (hψm k))))
      (lo := Real.log (Real.exp (-M) * gN (Pi.single j 1)))
      (hi := Real.log (gN (fun _ ↦ Real.exp M))) (fun τ ↦ ?_) (fun τ ↦ ?_)
    · have h1 := g_coord_le gN hgN (fun k ↦ Real.exp (ψ (X τ k))) j
      rw [abs_of_pos (Real.exp_pos _)] at h1
      exact Real.log_le_log (mul_pos (Real.exp_pos _) hp)
        ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hbd τ j)).1) hp.le).trans h1)
    · refine Real.log_le_log (g_exp_pos gN hgN hj _) (hgN.apply_le_of_abs_le fun k ↦ ?_)
      rw [Pi.abs_apply, Pi.abs_apply, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hbd τ k)).2
  · push Not at hex; exact Or.inl hex

lemma bdd_imp_geom [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) {ε B : ℝ}
    (hε : 0 < ε) (hlo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i) (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {f : ℝ → ℝ} (hfp : ∀ x > 0, 0 < f x)
    (hfc : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))))
    (hwm : let ϕ : ℝ → ℝ := fun x ↦ Real.log (f (Real.exp x))
      TauCeti.WeaklySubmajorizedBy (ϕ ∘ (Real.log ∘ hC.isHermitian.eigenvalues₀))
        (ϕ ∘ fun j ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν)) :
    N (cfc f C).toEuclideanLin ≤ Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [show cfc f C = 0 from Subsingleton.elim _ _, map_zero, (Real.exp_pos _).le]
  obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
  obtain ⟨hϕi, hlgi, _⟩ := bdd_int_of_comp hD hm hε hlo hbdd gN hgN
    (continuousOn_univ.mp (hfc.continuousOn isOpen_univ))
  refine logMaj_geom_core hC hD (int_log_eig_bdd hD hm hε hlo hbdd) N hgN hNgN hfp hfc
    (fun j ↦ (hϕi j).congr (ae_of_all ν fun τ ↦ by
      dsimp only; rw [Real.exp_log (eig_pos (hD τ) j)]))
    (hlgi.imp_right fun h ↦ h.congr (ae_of_all ν fun τ ↦ congrArg Real.log
      (cfc_g_ψ N hgN hNgN (hD τ) (fun x ↦ Real.exp (Real.log (f (Real.exp x)))) (fun x hx ↦
        (hfp x hx).le) fun x hx ↦ by rw [Real.exp_log hx, Real.exp_log (hfp x hx)]).symm)) hwm

lemma bdd_imp_arith [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν) {ε B : ℝ}
    (hε : 0 < ε) (hlo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i) (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {g : ℝ → ℝ} (hgn : ∀ x > 0, 0 ≤ g x) (hgc : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)))
    (hwm : let G : ℝ → ℝ := fun x ↦ g (Real.exp x)
      TauCeti.WeaklySubmajorizedBy (G ∘ (Real.log ∘ hC.isHermitian.eigenvalues₀))
        (G ∘ fun j ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν)) :
    N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [show cfc g C = 0 from Subsingleton.elim _ _,
      fun τ ↦ show cfc g (D τ) = 0 from Subsingleton.elim _ _, map_zero]
  obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
  obtain ⟨hGi, _, hgai⟩ := bdd_int_of_comp hD hm hε hlo hbdd gN hgN
    (continuousOn_univ.mp (hgc.continuousOn isOpen_univ))
  exact logMaj_arith_core hC hD (int_log_eig_bdd hD hm hε hlo hbdd) N hgN hNgN hgn hgc
    (fun j ↦ (hGi j).congr (ae_of_all ν fun τ ↦ by
      dsimp only; rw [Real.exp_log (eig_pos (hD τ) j)]))
    (hgai.congr (ae_of_all ν fun τ ↦ (congrArg gN (funext fun k ↦ by
      rw [Real.exp_log (eig_pos (hD τ) k), abs_of_nonneg (hgn _ (eig_pos (hD τ) k))])).trans
      (cfc_g_ψ N hgN hNgN (hD τ) (fun x ↦ g (Real.exp x)) hgn
        fun x hx ↦ by rw [Real.exp_log hx]).symm)) hwm

end MajorizationCores

/-- Forward geometric-mean implication `(1) ⟹ (2)` of weak log-majorization with integral average
for uniformly positive definite matrices over `RCLike 𝕜`. -/
theorem weakLogMajorization_integral_imp_geom {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i)
    (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
      (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x)))) :
    N (cfc f C).toEuclideanLin ≤ Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν) :=
  bdd_imp_geom hC hD hD_meas hε hD_lo hD_bdd N hf_pos hf_conv
    (TauCeti.WeaklySubmajorizedBy.comp_convexOn_mono (by
      simpa only [Function.comp_def, Real.log_exp] using
        (logMaj_iff_ws_log hC.isHermitian.eigenvalues₀_antitone
          (fun _ _ hij ↦ Real.exp_le_exp.mpr (anti_int_log hD
            (integrable_coord_of_integrable_pi (int_log_eig_bdd hD hD_meas hε hD_lo hD_bdd)) hij))
          (eig_pos hC) (fun _ ↦ Real.exp_pos _)).mp hmaj) hf_conv
      (fun _ _ _ _ hxy ↦ Real.log_le_log (hf_pos _ (Real.exp_pos _))
        (hf_mono (Real.exp_pos _) (Real.exp_pos _) (Real.exp_le_exp.mpr hxy)))
      (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _))

/-- Forward arithmetic-mean implication `(1) ⟹ (3)` of weak log-majorization with integral average
for uniformly positive definite matrices over `RCLike 𝕜`. -/
theorem weakLogMajorization_integral_imp_arith {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i)
    (hD_bdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
      (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x))) :
    N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν :=
  bdd_imp_arith hC hD hD_meas hε hD_lo hD_bdd N hg_nn hg_conv
    (TauCeti.WeaklySubmajorizedBy.comp_convexOn_mono (by
      simpa only [Function.comp_def, Real.log_exp] using
        (logMaj_iff_ws_log hC.isHermitian.eigenvalues₀_antitone
          (fun _ _ hij ↦ Real.exp_le_exp.mpr (anti_int_log hD
            (integrable_coord_of_integrable_pi (int_log_eig_bdd hD hD_meas hε hD_lo hD_bdd)) hij))
          (eig_pos hC) (fun _ ↦ Real.exp_pos _)).mp hmaj) hg_conv
      (fun _ _ _ _ hxy ↦ hg_mono (Real.exp_pos _) (Real.exp_pos _) (Real.exp_le_exp.mpr hxy))
      (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _))

private lemma pd_shift {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (A + (δ : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef := by
  let := Fintype.ofFinite ι
  have h1 : (δ • (1 : Matrix ι ι 𝕜)).PosDef := Matrix.PosDef.one.smul hδ
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h1; exact Matrix.PosDef.posSemidef_add hA h1

private lemma gauge_add_inv_tendsto {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ))
    {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Ici 0)) :
    Tendsto (fun n : ℕ ↦ gN (fun i ↦ f (hA.isHermitian.eigenvalues₀ i + (n + 2 : ℝ)⁻¹)))
      atTop (𝓝 (gN (fun i ↦ f (hA.isHermitian.eigenvalues₀ i)))) :=
  ((seminorm_fin_continuous gN).tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦
    (hfc _ (hA.eigenvalues₀_nonneg i)).tendsto.comp
      (by simpa only [Nat.cast_ofNat] using
        tendsto_add_inv_nhdsWithin _ (hA.eigenvalues₀_nonneg i) 2))

section WeakLogReverseAndPSD
variable {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

omit [IsProbabilityMeasure ν] in
lemma logMaj_of_pref {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef)
    (hX : ∀ j, Integrable (fun τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ j)) ν)
    (hpref : ∀ k : ℕ,
      (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j)) ≤
        ∑ j : Fin (Fintype.card ι) with j.val < k,
          ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν) :
    TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
      (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)) := by
  let μ : Fin (Fintype.card ι) → ℝ := fun i ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν
  have hμ := anti_int_log hD hX
  refine (logMaj_iff_ws_log hC.isHermitian.eigenvalues₀_antitone
    (fun _ _ hij ↦ Real.exp_le_exp.mpr (hμ hij)) (eig_pos hC) (fun i ↦ Real.exp_pos (μ i))).mpr ?_
  rw [show (Real.log ∘ fun i ↦ Real.exp (μ i)) = μ from funext fun _ ↦ Real.log_exp _,
    TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone (x := Real.log ∘ hC.isHermitian.eigenvalues₀)
      (fun _ _ hij ↦ Real.log_le_log (eig_pos hC _) (hC.isHermitian.eigenvalues₀_antitone hij)),
    TauCeti.decSort_eq_self_of_antitone hμ]
  intro k; rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; exact hpref k

private lemma rpow_shift_pref_core {r : ℕ} (S : Finset (Fin r)) (h0S : S.Nonempty)
    {a : Fin r → ℝ} (ha : ∀ j, 0 < a j) {b : Ω → Fin r → ℝ} (hbm : AEMeasurable b ν)
    {δ M : ℝ} (hδ : 0 < δ) (hblo : ∀ τ j, δ ≤ b τ j) (hbhi : ∀ τ j, b τ j ≤ M)
    (hp_le : ∀ p ∈ Set.Ioc (0 : ℝ) 1,
      ∑ j ∈ S, a j ^ p ≤ Real.exp (∫ τ, Real.log (∑ j ∈ S, b τ j ^ p) ∂ν)) :
    ∑ j ∈ S, Real.log (a j) ≤ ∑ j ∈ S, ∫ τ, Real.log (b τ j) ∂ν := by
  have hsc : (0 : ℝ) < S.card := Nat.cast_pos.mpr h0S.card_pos
  have hp_in : ∀ p ∈ Set.Ioc (0 : ℝ) 1,
      ∑ j ∈ S, Real.log (a j) ≤ ∑ j ∈ S, ∫ τ, (b τ j ^ p - 1) / p ∂ν := fun p ⟨hp0, hp1⟩ ↦ by
    have hrm : ∀ j, AEMeasurable (fun τ ↦ b τ j ^ p) ν := fun j ↦
      (Real.continuous_rpow_const hp0.le).measurable.comp_aemeasurable
        ((measurable_pi_apply j).comp_aemeasurable hbm)
    have hsp : ∀ τ, 0 < ∑ j ∈ S, b τ j ^ p :=
      fun τ ↦ sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (hδ.trans_le (hblo τ j)) p) h0S
    have hlDi : Integrable (fun τ ↦ Real.log (∑ j ∈ S, b τ j ^ p)) ν :=
      int_bdd (Real.measurable_log.comp_aemeasurable (aem_sum S fun j _ ↦ hrm j))
        (lo := Real.log (S.card * δ ^ p)) (hi := Real.log (S.card * M ^ p))
        (fun τ ↦ Real.log_le_log (mul_pos hsc (Real.rpow_pos_of_pos hδ p))
          (le_of_eq_of_le (by rw [sum_const, nsmul_eq_mul])
            (sum_le_sum fun j _ ↦ Real.rpow_le_rpow hδ.le (hblo τ j) hp0.le)))
        (fun τ ↦ Real.log_le_log (hsp τ) ((sum_le_sum fun j _ ↦ Real.rpow_le_rpow
          (hδ.trans_le (hblo τ j)).le (hbhi τ j) hp0.le).trans_eq (by rw [sum_const,
            nsmul_eq_mul])))
    have hsCp : 0 < ∑ j ∈ S, a j ^ p := sum_pos (fun j _ ↦ Real.rpow_pos_of_pos (ha j) p) h0S
    have hlsp := Real.log_le_log hsCp (hp_le p ⟨hp0, hp1⟩); rw [Real.log_exp] at hlsp
    have hjC : p * ∑ j ∈ S, Real.log (a j) ≤
        S.card * (Real.log (∑ j ∈ S, a j ^ p) - Real.log S.card) := by
      have havp : 0 < (S.card : ℝ)⁻¹ * ∑ j ∈ S, a j ^ p := mul_pos (inv_pos.mpr hsc) hsCp
      have hsl := sum_le_sum fun j (_ : j ∈ S) ↦
        Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (ha j) p) havp)
      simp_rw [fun j ↦ Real.log_div (Real.rpow_pos_of_pos (ha j) p).ne' havp.ne',
        sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div] at hsl
      rw [show (∑ j ∈ S, Real.log (a j ^ p)) = p * ∑ j ∈ S, Real.log (a j) by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ Real.log_rpow (ha j) p,
        Real.log_mul (inv_pos.mpr hsc).ne' hsCp.ne', Real.log_inv,
        show (∑ j ∈ S, a j ^ p) / ((S.card : ℝ)⁻¹ * ∑ j ∈ S, a j ^ p) = S.card by
          field_simp [hsc.ne', hsCp.ne'], mul_one, sub_self] at hsl; linarith
    have hri : ∀ j ∈ S, Integrable (fun τ ↦ (b τ j ^ p - 1) / p) ν := fun j _ ↦
      int_bdd (((hrm j).sub_const 1).div_const p) (lo := -1 / p) (hi := (M ^ p - 1) / p)
        (fun τ ↦ div_le_div_of_nonneg_right
          (by linarith [Real.rpow_pos_of_pos (hδ.trans_le (hblo τ j)) p]) hp0.le)
        (fun τ ↦ div_le_div_of_nonneg_right
          (by linarith [Real.rpow_le_rpow (hδ.trans_le (hblo τ j)).le (hbhi τ j) hp0.le]) hp0.le)
    have hmn := integral_mono ((hlDi.sub (integrable_const (Real.log S.card))).const_mul
        (S.card : ℝ)) (integrable_finsetSum S fun j hj ↦ (hri j hj).const_mul p) fun τ ↦ by
      have hml := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hsc) (hsp τ))) hsc.le
      rw [Real.log_mul (inv_pos.mpr hsc).ne' (hsp τ).ne', Real.log_inv,
        show (S.card : ℝ) * ((S.card : ℝ)⁻¹ * (∑ j ∈ S, b τ j ^ p) - 1) =
          ∑ j ∈ S, p * ((b τ j ^ p - 1) / p) by
          simp_rw [mul_div_cancel₀ _ hp0.ne', sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
          field_simp [hsc.ne']] at hml
      change (S.card : ℝ) * (Real.log (∑ j ∈ S, b τ j ^ p) - Real.log S.card) ≤ _; linarith
    change (∫ τ, (S.card : ℝ) * (Real.log (∑ j ∈ S, b τ j ^ p) - Real.log S.card) ∂ν) ≤ _ at hmn
    rw [integral_const_mul, integral_sub hlDi (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_finsetSum S fun j hj ↦ (hri j hj).const_mul p,
      show ∑ j ∈ S, ∫ τ, p * ((b τ j ^ p - 1) / p) ∂ν =
          p * ∑ j ∈ S, ∫ τ, (b τ j ^ p - 1) / p ∂ν by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ integral_const_mul _ _] at hmn
    exact le_of_mul_le_mul_left
      (hjC.trans ((mul_le_mul_of_nonneg_left (by linarith) hsc.le).trans hmn)) hp0
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_finsetSum S fun j _ ↦
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max |Real.log δ| (|M| + 1))
        (eventually_nhdsWithin_of_forall fun p hp ↦
          ((((Real.continuous_rpow_const (Set.mem_Ioi.mp hp).le).measurable.comp_aemeasurable
            ((measurable_pi_apply j).comp_aemeasurable hbm)).sub_const 1).div_const
              p).aestronglyMeasurable)
        (Filter.Eventually.mono (Ioc_mem_nhdsGT one_pos) fun p hp ↦ ae_of_all ν fun τ ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Function.comp_apply]
          have hbd := (rpow_slope_props (hδ.trans_le (hblo τ j))).1 p hp
          exact (abs_le_max_abs ((Real.log_le_log hδ (hblo τ j)).trans hbd.1)
            (hbd.2.trans (sub_le_sub_right (hbhi τ j) 1))).trans (max_le (le_max_left _ _)
              (le_trans ((abs_sub _ _).trans (by rw [abs_one])) (le_max_right _ _))))
        (integrable_const _) (ae_of_all ν fun τ ↦ (rpow_slope_props (hδ.trans_le (hblo τ j))).2))
    (have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
     Filter.Eventually.mono (Ioc_mem_nhdsGT one_pos) fun p hp ↦ hp_in p hp)

private lemma rpow_shift_pref_of_psd [Nonempty ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef)
    (hm : AEMeasurable D ν) {B δ : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B) (hδ : 0 < δ) (k : ℕ) (hkp : 0 < k)
    (hstep : ∀ p ∈ Set.Ioc (0 : ℝ) 1, let fp : ℝ → ℝ := fun x ↦ (max x 0 + δ) ^ p
      ContinuousOn fp (Set.Ici 0) → Monotone fp → (∀ x, 0 < fp x) →
      ConvexOn ℝ Set.univ (fun x ↦ Real.log (fp (Real.exp x))) →
      AEMeasurable (fun τ ↦ kfN 𝕜 ι k (cfc fp (D τ)).toEuclideanLin) ν →
      (∀ τ, (univ.filter fun j : Fin (Fintype.card ι) ↦ j.val < k).card * δ ^ p ≤
          kfN 𝕜 ι k (cfc fp (D τ)).toEuclideanLin ∧ kfN 𝕜 ι k (cfc fp (D τ)).toEuclideanLin ≤
          (univ.filter fun j : Fin (Fintype.card ι) ↦ j.val < k).card * (max B 0 + δ) ^ p) →
      kfN 𝕜 ι k (cfc fp C).toEuclideanLin ≤
        Real.exp (∫ τ, Real.log (kfN 𝕜 ι k (cfc fp (D τ)).toEuclideanLin) ∂ν)) :
    (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j + δ)) ≤
      ∑ j : Fin (Fintype.card ι) with j.val < k,
        ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) ∂ν := by
  set S : Finset (Fin (Fintype.card ι)) := univ.filter fun j ↦ j.val < k
  let b : Ω → Fin (Fintype.card ι) → ℝ := fun τ j ↦ (hD τ).isHermitian.eigenvalues₀ j + δ
  have hbm : AEMeasurable b ν := (continuous_pi fun j ↦ (continuous_apply j).add
    continuous_const).measurable.comp_aemeasurable
    (aemeasurable_eigenvalues₀_comp (fun τ ↦ (hD τ).isHermitian) hm)
  have hblo : ∀ τ j, δ ≤ b τ j := fun τ j ↦ le_add_of_nonneg_left ((hD τ).eigenvalues₀_nonneg j)
  have hbhi : ∀ τ j, b τ j ≤ max B 0 + δ :=
    fun τ j ↦ add_le_add (eig_le (hD τ).isHermitian (hbdd τ) j 0) le_rfl
  refine rpow_shift_pref_core S ⟨⟨0, Fintype.card_pos⟩, by simp [S, hkp]⟩
    (fun j ↦ add_pos_of_nonneg_of_pos (hC.eigenvalues₀_nonneg j) hδ) hbm hδ hblo hbhi fun p hp ↦ ?_
  let fp : ℝ → ℝ := fun x ↦ (max x 0 + δ) ^ p
  have hfp_p : ∀ x, 0 < fp x :=
    fun x ↦ Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (le_max_right x 0) hδ) p
  have hfp_m : Monotone fp := fun _ _ hxy ↦ Real.rpow_le_rpow
    (add_pos_of_nonneg_of_pos (le_max_right _ 0) hδ).le
    (add_le_add (max_le_max hxy le_rfl) le_rfl) hp.1.le
  have hCv : kfN 𝕜 ι k (cfc fp C).toEuclideanLin =
      ∑ j ∈ S, (hC.isHermitian.eigenvalues₀ j + δ) ^ p := by
    rw [kyFan_cfc_eq_sum_filter hC.isHermitian k (fun t _ ↦ (hfp_p t).le) hfp_m]
    exact sum_congr rfl fun j _ ↦ by simp [fp, max_eq_left (hC.eigenvalues₀_nonneg j)]
  have hDv : ∀ τ, kfN 𝕜 ι k (cfc fp (D τ)).toEuclideanLin = ∑ j ∈ S, b τ j ^ p := fun τ ↦ by
    rw [kyFan_cfc_eq_sum_filter (hD τ).isHermitian k (fun t _ ↦ (hfp_p t).le) hfp_m]
    exact sum_congr rfl fun j _ ↦ by simp [fp, b, max_eq_left ((hD τ).eigenvalues₀_nonneg j)]
  have hs := hstep p hp (((continuous_id.max continuous_const).add
      continuous_const).continuousOn.rpow_const fun _ _ ↦ Or.inr hp.1.le) hfp_m hfp_p
    (by rw [show (fun x : ℝ ↦ Real.log (fp (Real.exp x))) = fun x ↦ p * Real.log (Real.exp x + δ)
          from funext fun x ↦ by simp [fp, max_eq_left (Real.exp_pos x).le, Real.log_rpow
            (add_pos (Real.exp_pos x) hδ)]]; exact (convex_log_exp_add hδ).smul hp.1.le)
    ((aem_sum S (f := fun j τ ↦ b τ j ^ p) fun j _ ↦
      (Real.continuous_rpow_const hp.1.le).measurable.comp_aemeasurable
        ((measurable_pi_apply j).comp_aemeasurable hbm)).congr (ae_of_all ν fun τ ↦ (hDv τ).symm))
    fun τ ↦ by
      rw [hDv τ]
      exact ⟨by simpa [sum_const, nsmul_eq_mul] using
          sum_le_sum (fun j _ ↦ Real.rpow_le_rpow hδ.le (hblo τ j) hp.1.le),
        by simpa [sum_const, nsmul_eq_mul] using
          sum_le_sum (fun j _ ↦ Real.rpow_le_rpow (hδ.trans_le (hblo τ j)).le
            (hbhi τ j) hp.1.le)⟩
  rw [hCv] at hs; exact hs.trans_eq (congrArg Real.exp (integral_congr_ae
    (ae_of_all ν fun τ ↦ congrArg Real.log (hDv τ))))

lemma rpow_shift_pref_geom [Nonempty ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {C : Matrix ι ι 𝕜} (hC : C.PosDef) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef)
    (hm : AEMeasurable D ν) {B δ : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B) (hδ : 0 < δ)
    (h2 : ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
        (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → Monotone f → (∀ x > 0, 0 < f x) →
        ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
        ((∀ A : Matrix ι ι 𝕜, N A.toEuclideanLin = 0) ∨
          Integrable (fun τ ↦ Real.log (N (cfc f (D τ)).toEuclideanLin)) ν) →
        N (cfc f C).toEuclideanLin ≤ Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν))
    (k : ℕ) :
    (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j)) ≤
      ∑ j : Fin (Fintype.card ι) with j.val < k,
        ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) ∂ν := by
  rcases Nat.eq_zero_or_pos k with rfl | hkp; · simp
  have hS : (0 : ℝ) < (univ.filter fun j : Fin (Fintype.card ι) ↦ j.val < k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨⟨0, Fintype.card_pos⟩, by simp [hkp]⟩)
  exact (sum_le_sum fun j _ ↦ Real.log_le_log (eig_pos hC j) (by linarith)).trans <|
    rpow_shift_pref_of_psd hC.posSemidef (fun τ ↦ (hD τ).posSemidef) hm hbdd hδ k hkp
      fun p ⟨hp0, _⟩ hc hm' hp' hcv haem hbd ↦ h2 (kfN 𝕜 ι k) _ (hc.mono Set.Ioi_subset_Ici_self)
        hm' (fun x _ ↦ hp' x) hcv (Or.inr <| int_bdd (Real.measurable_log.comp_aemeasurable haem)
          (fun τ ↦ Real.log_le_log (mul_pos hS (Real.rpow_pos_of_pos hδ p)) (hbd τ).1)
          (fun τ ↦ Real.log_le_log (lt_of_lt_of_le (mul_pos hS (Real.rpow_pos_of_pos hδ p))
            (hbd τ).1) (hbd τ).2))

lemma kf_log_int [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosSemidef) (hm : AEMeasurable D ν) {B δ : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (hδ : 0 < δ) (j : Fin (Fintype.card ι)) :
    Integrable (fun τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ)) ν :=
  int_bdd ((Real.measurable_log.comp (measurable_id.add_const δ)).comp_aemeasurable
    ((measurable_pi_apply j).comp_aemeasurable
      (aemeasurable_eigenvalues₀_comp (fun τ ↦ (hD τ).isHermitian) hm)))
    (lo := Real.log δ) (hi := Real.log (max B 0 + δ))
    (fun τ ↦ Real.log_le_log hδ (by linarith [(hD τ).eigenvalues₀_nonneg j]))
    (fun τ ↦ Real.log_le_log (add_pos_of_nonneg_of_pos ((hD τ).eigenvalues₀_nonneg j) hδ)
      (by linarith [eig_le (hD τ).isHermitian (hbdd τ) j 0]))

lemma log_shift_props {δ : ℝ} (hδ : 0 < δ) :
    let g : ℝ → ℝ := fun x ↦ Real.log (max x 0 + δ) - Real.log δ
    ContinuousOn g (Set.Ici 0) ∧ Monotone g ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
      ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) := by
  refine ⟨((Real.continuousOn_log.comp (((continuous_id.max continuous_const).add
      continuous_const).continuousOn) fun x _ ↦
      (add_pos_of_nonneg_of_pos (le_max_right x 0) hδ).ne').sub continuousOn_const),
    fun _ _ hxy ↦ sub_le_sub_right (Real.log_le_log (add_pos_of_nonneg_of_pos (le_max_right _ 0) hδ)
      (add_le_add (max_le_max hxy le_rfl) le_rfl)) _,
    fun x hx ↦ sub_nonneg.mpr (Real.log_le_log hδ (by rw [max_eq_left hx]; linarith)), ?_⟩
  rw [show (fun x : ℝ ↦ Real.log (max (Real.exp x) 0 + δ) - Real.log δ) =
      fun x ↦ Real.log (Real.exp x + δ) - Real.log δ
    by ext x; simp [max_eq_left (Real.exp_pos x).le]]
  exact (convex_log_exp_add hδ).sub (concaveOn_const _ convex_univ)

lemma kf_log_eval {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι) k
        (cfc (fun x : ℝ ↦ Real.log (max x 0 + δ) - Real.log δ) A).toEuclideanLin =
      ∑ j : Fin (Fintype.card ι) with j.val < k,
        (Real.log (hA.isHermitian.eigenvalues₀ j + δ) - Real.log δ) := by
  obtain ⟨_, hm, hnn, _⟩ := log_shift_props hδ
  rw [kyFan_cfc_eq_sum_filter hA.isHermitian k (fun t ht ↦ hnn t (spec_nn hA ht)) hm]
  exact sum_congr rfl fun j _ ↦ by simp [max_eq_left (hA.eigenvalues₀_nonneg j)]

lemma kf_log_prefix [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜}
    (hC : C.PosSemidef) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef)
    (hm : AEMeasurable D ν) {B δ : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B) (hδ : 0 < δ) (k : ℕ)
    (hsp : let g : ℝ → ℝ := fun x ↦ Real.log (max x 0 + δ) - Real.log δ
      TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι) k
          (cfc g C).toEuclideanLin ≤ ∫ τ, TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜
            (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι) k (cfc g (D τ)).toEuclideanLin ∂ν) :
    (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j + δ)) ≤
      ∑ j : Fin (Fintype.card ι) with j.val < k,
        ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) ∂ν := by
  have hli := kf_log_int hD hm hbdd hδ
  have hDi : (∫ τ, kfN 𝕜 ι k (cfc (fun x : ℝ ↦ Real.log (max x 0 + δ) - Real.log δ)
        (D τ)).toEuclideanLin ∂ν) = ∑ j : Fin (Fintype.card ι) with j.val < k,
        ((∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) ∂ν) - Real.log δ) := by
    simp_rw [kf_log_eval (hD _) hδ k]
    rw [integral_finsetSum (f := fun j τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) -
      Real.log δ) _ fun j _ ↦ (hli j).sub (integrable_const _)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [integral_sub (hli j) (integrable_const _), integral_const, probReal_univ, one_smul]
  dsimp only at hsp; rw [kf_log_eval hC hδ k, hDi, sum_sub_distrib, sum_sub_distrib] at hsp
  linarith

lemma pass_shift_lim [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜}
    (hC : C.PosDef) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hm : AEMeasurable D ν)
    {B : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (hX : ∀ j, Integrable (fun τ ↦ Real.log ((hD τ).isHermitian.eigenvalues₀ j)) ν) (k : ℕ)
    (hbd : ∀ δ > (0 : ℝ),
      (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j)) ≤
        ∑ j : Fin (Fintype.card ι) with j.val < k,
          ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) ∂ν) :
    (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j)) ≤
      ∑ j : Fin (Fintype.card ι) with j.val < k,
        ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j) ∂ν := by
  have hem := aemeasurable_eigenvalues₀_comp (fun τ ↦ (hD τ).isHermitian) hm
  refine le_of_tendsto_of_tendsto (b := (atTop : Filter ℕ)) tendsto_const_nhds
    (tendsto_finsetSum (f := fun j (n : ℕ) ↦ ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j +
      (n + 1 : ℝ)⁻¹) ∂ν) _ fun j _ ↦ ?_)
    (Eventually.of_forall fun n : ℕ ↦ hbd _ (inv_pos.mpr (Nat.cast_add_one_pos n)))
  refine tendsto_integral_of_dominated_convergence (F := fun n τ ↦
      Real.log ((hD τ).isHermitian.eigenvalues₀ j + (n + 1 : ℝ)⁻¹))
    (fun τ ↦ |Real.log ((hD τ).isHermitian.eigenvalues₀ j)| + (|Real.log (max B 0 + 1)| + 1))
    (fun n ↦ ((Real.measurable_log.comp (measurable_id.add_const (n + 1 : ℝ)⁻¹)).comp_aemeasurable
      ((measurable_pi_apply j).comp_aemeasurable hem)).aestronglyMeasurable)
    ((hX j).abs.add (integrable_const _)) (fun n ↦ ae_of_all ν fun τ ↦ by
      rw [Real.norm_eq_abs]; have hp := eig_pos (hD τ) j
      have hlo := Real.log_le_log hp (le_add_of_nonneg_right (inv_nonneg.mpr
        (Nat.cast_add_one_pos n).le))
      have hhi := Real.log_le_log (add_pos hp (inv_pos.mpr (Nat.cast_add_one_pos n)))
        (add_le_add (eig_le (hD τ).isHermitian (hbdd τ) j 0)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le (Real.log ((hD τ).isHermitian.eigenvalues₀ j)),
            abs_nonneg (Real.log (max B 0 + 1))],
         by linarith [abs_nonneg (Real.log ((hD τ).isHermitian.eigenvalues₀ j)),
            le_abs_self (Real.log (max B 0 + 1))]⟩)
    (ae_of_all ν fun τ ↦ (Real.continuousAt_log (eig_pos (hD τ) j).ne').tendsto.comp
      (by simpa using add_inv_tendsto ((hD τ).isHermitian.eigenvalues₀ j) 1))

private lemma yδ_props [MeasurableSpace 𝕜] [BorelSpace 𝕜] {D : Ω → Matrix ι ι 𝕜}
    (hD : ∀ τ, (D τ).PosSemidef) (hm : AEMeasurable D ν) {B : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B) :
    let yδ : ℝ → Fin (Fintype.card ι) → ℝ := fun δ i ↦
      Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i + δ) ∂ν)
    (∀ i, BddBelow (Set.range fun δ : Set.Ioi (0 : ℝ) ↦ yδ δ.1 i)) ∧
    (∀ a b, a ≤ b → ∀ δ > 0, yδ δ b ≤ yδ δ a) ∧
    (∀ j : Fin (Fintype.card ι), Tendsto (fun n : ℕ ↦ yδ ((n + 1 : ℝ)⁻¹) j)
      atTop (𝓝 (⨅ δ : Set.Ioi (0 : ℝ), yδ δ.1 j))) := by
  intro yδ; have hli := fun {δ : ℝ} (hδ : 0 < δ) ↦ kf_log_int hD hm hbdd hδ
  have hym : ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → ∀ i, yδ δ₁ i ≤ yδ δ₂ i :=
    fun {δ₁ δ₂} hδ₁ h12 i ↦ Real.exp_le_exp.mpr <| integral_mono (hli hδ₁ i)
      (hli (hδ₁.trans_le h12) i) fun τ ↦ Real.log_le_log
        (add_pos_of_nonneg_of_pos ((hD τ).eigenvalues₀_nonneg i) hδ₁) (by linarith)
  have hyb : ∀ i, BddBelow (Set.range fun δ : Set.Ioi (0 : ℝ) ↦ yδ δ.1 i) :=
    fun i ↦ ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ (Real.exp_pos _).le⟩
  have hybN : ∀ i, BddBelow (Set.range fun n : ℕ ↦ yδ ((n + 1 : ℝ)⁻¹) i) :=
    fun i ↦ ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ (Real.exp_pos _).le⟩
  refine ⟨hyb, fun a b hab δ hδ ↦ Real.exp_le_exp.mpr <| integral_mono (hli hδ b) (hli hδ a)
    fun τ ↦ Real.log_le_log (add_pos_of_nonneg_of_pos ((hD τ).eigenvalues₀_nonneg b) hδ)
      (add_le_add ((hD τ).isHermitian.eigenvalues₀_antitone hab) le_rfl), fun j ↦ ?_⟩
  rw [show (⨅ δ : Set.Ioi (0 : ℝ), yδ δ.1 j) = ⨅ n : ℕ, yδ ((n + 1 : ℝ)⁻¹) j from le_antisymm
    (le_ciInf fun n ↦ ciInf_le (hyb j) ⟨_, inv_pos.mpr (Nat.cast_add_one_pos n)⟩)
    (le_ciInf fun ⟨_, hδ⟩ ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hδ; (ciInf_le (hybN j) n).trans
      (hym (inv_pos.mpr (Nat.cast_add_one_pos n)) (by simpa using hn.le) j))]
  exact tendsto_atTop_ciInf (fun a b hab ↦ hym (inv_pos.mpr (Nat.cast_add_one_pos b))
    (inv_anti₀ (Nat.cast_add_one_pos a) (by exact_mod_cast Nat.add_le_add_right hab 1)) j) (hybN j)

private lemma posSemidef_shift_logMaj [Nonempty ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef)
    (hm : AEMeasurable D ν) {B : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
      (fun i ↦ ⨅ δ : Set.Ioi (0 : ℝ),
        Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i + δ.1) ∂ν)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, TauCeti.IsLogMajorizedBy
      (pd_shift hC (inv_pos.mpr (by positivity : (0 : ℝ) < m + 2))).isHermitian.eigenvalues₀
      (fun i ↦ Real.exp (∫ τ, Real.log ((pd_shift (hD τ) hδ).isHermitian.eigenvalues₀ i) ∂ν)) := by
  let yδ : ℝ → Fin (Fintype.card ι) → ℝ := fun δ' i ↦
    Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i + δ') ∂ν)
  have hli := fun {δ' : ℝ} (hδ' : 0 < δ') ↦ kf_log_int hD hm hbdd hδ'
  obtain ⟨hyb, hy_anti, _⟩ := yδ_props hD hm hbdd
  have hgap : ∀ j, ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ / 2) ∂ν <
      ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) ∂ν := fun j ↦ by
    let Ub := max B 0 + δ / 2; let gap := Real.log (1 + (δ / 2) / Ub)
    have hUp : 0 < Ub := add_pos_of_nonneg_of_pos (le_max_right B 0) (half_pos hδ)
    have hint := integral_mono ((hli (half_pos hδ) j).add (integrable_const gap)) (hli hδ j)
      fun τ ↦ by
        have hp1 := add_pos_of_nonneg_of_pos ((hD τ).eigenvalues₀_nonneg j) (half_pos hδ)
        have h1p : 0 < 1 + (δ / 2) / Ub := by positivity
        rw [Pi.add_apply,
          ← Real.log_mul hp1.ne' h1p.ne']; refine Real.log_le_log (mul_pos hp1 h1p) ?_
        have h1 : ((hD τ).isHermitian.eigenvalues₀ j + δ / 2) / Ub ≤ 1 := div_le_one_of_le₀
          (add_le_add (eig_le (hD τ).isHermitian (hbdd τ) j 0) le_rfl) hUp.le
        nlinarith [mul_le_mul_of_nonneg_left h1 (half_pos hδ).le,
          show ((hD τ).isHermitian.eigenvalues₀ j + δ / 2) * (1 + (δ / 2) / Ub) =
            (hD τ).isHermitian.eigenvalues₀ j + δ / 2 +
              (δ / 2) * (((hD τ).isHermitian.eigenvalues₀ j + δ / 2) / Ub) by ring]
    rw [Pi.add_def, integral_add (hli (half_pos hδ) j) (integrable_const gap), integral_const,
      probReal_univ, one_smul] at hint
    linarith [Real.log_pos (by linarith [div_pos (half_pos hδ) hUp] : 1 < 1 + (δ / 2) / Ub)]
  have hcp : ∀ k ∈ Finset.Icc 1 (Fintype.card ι), ∀ᶠ ε' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∏ j : Fin (Fintype.card ι) with j.val < k, (hC.isHermitian.eigenvalues₀ j + ε')) ≤
        ∏ j : Fin (Fintype.card ι) with j.val < k, yδ δ j := fun k hk ↦ by
    have ht : Tendsto (fun ε' : ℝ ↦ ∏ j : Fin (Fintype.card ι) with j.val < k,
        (hC.isHermitian.eigenvalues₀ j + ε')) (𝓝 0)
        (𝓝 (∏ j : Fin (Fintype.card ι) with j.val < k, hC.isHermitian.eigenvalues₀ j)) := by
      simpa only [add_zero, id_eq] using tendsto_finsetProd _ fun j _ ↦
        (tendsto_const_nhds (x := hC.isHermitian.eigenvalues₀ j)).add
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    refine Eventually.mono ((tendsto_order.mp (ht.mono_left nhdsWithin_le_nhds)).2 _ ?_)
      fun _ h ↦ h.le
    refine ((hmaj.prod_le k).trans <| prod_le_prod₀ (fun _ _ ↦ le_ciInf fun _ ↦ (Real.exp_pos _).le)
      fun j _ ↦ ciInf_le (hyb j) ⟨δ / 2, half_pos hδ⟩).trans_lt ?_
    rw [← Real.exp_sum, ← Real.exp_sum]; exact Real.exp_lt_exp.mpr (sum_lt_sum (fun j _ ↦
      (hgap j).le) ⟨⟨0, Fintype.card_pos⟩, by simp [Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1],
      hgap _⟩)
  have hsl : Tendsto (fun m : ℕ ↦ (m + 2 : ℝ)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)⟩
  refine Eventually.mono (hsl.eventually ((eventually_all_finset
    (Finset.Icc 1 (Fintype.card ι))).mpr hcp)) fun m hpr ↦ ?_
  have hCε := pd_shift hC (inv_pos.mpr (by positivity : (0 : ℝ) < m + 2))
  simp_rw [show ∀ τ, (pd_shift (hD τ) hδ).isHermitian.eigenvalues₀ =
    fun i ↦ (hD τ).isHermitian.eigenvalues₀ i + δ from
      fun τ ↦ eigenvalues₀_add_smul_one (hD τ).isHermitian δ]
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨hCε.isHermitian.eigenvalues₀_antitone,
    fun a b hab ↦ hy_anti a b hab δ hδ, fun i ↦ (eig_pos hCε i).le, fun _ ↦ (Real.exp_pos _).le,
    fun k ↦ ?_⟩
  rw [eigenvalues₀_add_smul_one hC.isHermitian ((m + 2 : ℝ)⁻¹)]
  rcases Nat.eq_zero_or_pos k with rfl | hkp; · simp
  rcases le_or_gt k (Fintype.card ι) with hkr | hrk; · exact hpr k (Finset.mem_Icc.mpr ⟨hkp, hkr⟩)
  have hf : ∀ w : Fin (Fintype.card ι) → ℝ, (∏ j : Fin (Fintype.card ι) with j.val < k, w j) =
      ∏ j : Fin (Fintype.card ι) with j.val < Fintype.card ι, w j :=
    fun _ ↦ prod_congr (by ext j; simp [lt_trans j.isLt hrk]) fun _ _ ↦ rfl
  rw [hf, hf]; exact hpr _ (Finset.mem_Icc.mpr ⟨Fintype.card_pos, le_rfl⟩)

private lemma posSemidef_logMaj_of_shift_pref [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef)
    (hm : AEMeasurable D ν) {B : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (hpref : ∀ k : ℕ, k > 0 → ∀ δ > (0 : ℝ),
      (∑ j : Fin (Fintype.card ι) with j.val < k, Real.log (hC.isHermitian.eigenvalues₀ j + δ)) ≤
        ∑ j : Fin (Fintype.card ι) with j.val < k,
          ∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ j + δ) ∂ν) :
    TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
      (fun i ↦ ⨅ δ : Set.Ioi (0 : ℝ),
        Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i + δ.1) ∂ν)) := by
  rcases isEmpty_or_nonempty ι with hι | hι; · exact logMaj_empty Fintype.card_eq_zero _ _
  obtain ⟨hyb, hy_anti, hy_lim⟩ := yδ_props hD hm hbdd
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨hC.isHermitian.eigenvalues₀_antitone,
    fun a b hab ↦ le_ciInf fun δ ↦ (ciInf_le (hyb b) δ).trans (hy_anti a b hab δ.1 δ.2),
    hC.eigenvalues₀_nonneg, fun _ ↦ le_ciInf fun _ ↦ (Real.exp_pos _).le, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkp; · simp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_finsetProd _ fun j _ ↦ hy_lim j)
    (Eventually.of_forall fun n ↦ ?_)
  have hδ0 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos n)
  have hs := hpref k hkp _ hδ0; rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_sum] at hs
  refine (prod_le_prod₀ (fun j _ ↦ hC.eigenvalues₀_nonneg j) fun j _ ↦ ?_).trans hs
  rw [Real.exp_log (add_pos_of_nonneg_of_pos (hC.eigenvalues₀_nonneg j) hδ0)]
  exact le_add_of_nonneg_right hδ0.le

private lemma exp_int_log_tendsto_le {c : ℝ} {u : ℕ → Ω → ℝ} {v : Ω → ℝ} {lo hi : ℝ}
    (hlo_p : 0 < lo) (hm : ∀ n, AEMeasurable (u n) ν) (hlo : ∀ n τ, lo ≤ u n τ)
    (hhi : ∀ n τ, u n τ ≤ hi) (hlim : ∀ τ, Tendsto (fun n ↦ u n τ) atTop (𝓝 (v τ)))
    (hbd : ∀ n, c ≤ Real.exp (∫ τ, Real.log (u n τ) ∂ν)) : c ≤ Real.exp (∫ τ, Real.log (v τ) ∂ν) :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (Real.continuous_exp.tendsto _ |>.comp <|
    tendsto_integral_of_dominated_convergence (fun _ ↦ max |Real.log lo| |Real.log hi|)
      (fun n ↦ (Real.measurable_log.comp_aemeasurable (hm n)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all ν fun τ ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs (Real.log_le_log hlo_p (hlo n τ))
          (Real.log_le_log (hlo_p.trans_le (hlo n τ)) (hhi n τ)))
      (ae_of_all ν fun τ ↦ (Real.continuousAt_log (lt_of_lt_of_le hlo_p
        (le_of_tendsto_of_tendsto tendsto_const_nhds (hlim τ)
          (Eventually.of_forall fun n ↦ hlo n τ))).ne').tendsto.comp (hlim τ)))
    (Eventually.of_forall hbd)

private lemma psd_shift_norm_le [Nonempty ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef)
    (hm : AEMeasurable D ν) {B : ℝ} (hbdd : ∀ τ, ‖D τ‖ ≤ B)
    (hmaj : TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
      (fun i ↦ ⨅ δ : Set.Ioi (0 : ℝ),
        Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i + δ.1) ∂ν)))
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
    {gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)} (hgN : gN.IsSymmetricGauge)
    (hNgN : ∀ M : Matrix ι ι 𝕜,
      N M.toEuclideanLin = gN fun i : Fin (Fintype.card ι) ↦ M.toEuclideanLin.singularValues i)
    {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Ici 0)) (hfn : ∀ x ≥ 0, 0 ≤ f x) {δ : ℝ} (hδ : 0 < δ)
    (F : (Ω → ℝ) → ℝ) (himp : ∀ (Cε : Matrix ι ι 𝕜) (hCε : Cε.PosDef) (Dδ : Ω → Matrix ι ι 𝕜)
      (hDδ : ∀ τ, (Dδ τ).PosDef), AEMeasurable Dδ ν →
      (∀ τ i, δ ≤ (hDδ τ).isHermitian.eigenvalues₀ i) → (∀ τ, ‖Dδ τ‖ ≤ max B 0 + δ) →
      TauCeti.IsLogMajorizedBy hCε.isHermitian.eigenvalues₀
        (fun i ↦ Real.exp (∫ τ, Real.log ((hDδ τ).isHermitian.eigenvalues₀ i) ∂ν)) →
      N (cfc f Cε).toEuclideanLin ≤ F (fun τ ↦ N (cfc f (Dδ τ)).toEuclideanLin)) :
    N (cfc f C).toEuclideanLin ≤
      F (fun τ ↦ gN (fun i ↦ f ((hD τ).isHermitian.eigenvalues₀ i + δ))) := by
  rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN hC.isHermitian
    fun t ht ↦ hfn _ (spec_nn hC ht)]
  have hDδ := fun τ ↦ pd_shift (hD τ) hδ
  refine le_of_tendsto_of_tendsto (gauge_add_inv_tendsto hC gN hfc) tendsto_const_nhds
    (Eventually.mono (posSemidef_shift_logMaj hC hD hm hbdd hmaj hδ) fun m hm_m ↦ ?_)
  have hCε := pd_shift hC (inv_pos.mpr (by positivity : (0 : ℝ) < m + 2))
  have hres := himp _ hCε _ hDδ (hm.add_const _)
    (fun τ i ↦ by rw [eigenvalues₀_add_smul_one (hD τ).isHermitian δ]; linarith
                    [(hD τ).eigenvalues₀_nonneg i])
    (fun τ ↦ (norm_add_le _ _).trans (add_le_add ((hbdd τ).trans (le_max_left B 0))
      (by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hδ]
          exact mul_le_of_le_one_right hδ.le Matrix.l2_opNorm_one_le))) hm_m
  rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN hCε.isHermitian
      fun _ ht ↦ hfn _ (spec_pos hCε ht).le, eigenvalues₀_add_smul_one hC.isHermitian] at hres
  simp_rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN (hDδ _).isHermitian
      fun _ ht ↦ hfn _ (spec_pos (hDδ _) ht).le,
    eigenvalues₀_add_smul_one (hD _).isHermitian] at hres; exact hres

omit [IsProbabilityMeasure ν] in
private lemma aem_le_gauge_shift [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef) (hm : AEMeasurable D ν) {B : ℝ}
    (hbdd : ∀ τ, ‖D τ‖ ≤ B) (gN : Seminorm ℝ (Fin (Fintype.card ι) → ℝ)) (hgN : gN.IsSymmetricGauge)
    {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Ici 0)) (hfm : MonotoneOn f (Set.Ici 0))
    (hfn : ∀ x ≥ 0, 0 ≤ f x) (n : ℕ) :
    AEMeasurable (fun τ ↦ gN (fun i ↦ f ((hD τ).isHermitian.eigenvalues₀ i + (n + 2 : ℝ)⁻¹))) ν ∧
      ∀ τ, gN (fun i ↦ f ((hD τ).isHermitian.eigenvalues₀ i + (n + 2 : ℝ)⁻¹)) ≤
        gN (fun _ ↦ f (max B 0 + 1)) := by
  have hfec := hfc.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0
  refine ⟨?_, fun τ ↦ hgN.apply_le_of_abs_le fun i ↦ ?_⟩
  · rw [show (fun τ ↦ gN (fun i ↦ f ((hD τ).isHermitian.eigenvalues₀ i + (n + 2 : ℝ)⁻¹))) =
      fun τ ↦ gN (fun i ↦ f (max ((hD τ).isHermitian.eigenvalues₀ i + (n + 2 : ℝ)⁻¹) 0)) from
        funext fun τ ↦ congrArg gN (funext fun i ↦ congrArg f
          (max_eq_left (add_nonneg ((hD τ).eigenvalues₀_nonneg i) (by positivity))).symm)]
    exact (seminorm_fin_continuous gN).measurable.comp_aemeasurable <| aemeasurable_pi_iff.mpr
      fun i ↦ hfec.measurable.comp_aemeasurable (((measurable_pi_apply i).comp_aemeasurable
        (aemeasurable_eigenvalues₀_comp (fun τ ↦ (hD τ).isHermitian) hm)).add_const _)
  · have hp1 := add_nonneg ((hD τ).eigenvalues₀_nonneg i) (by positivity : (0 : ℝ) ≤ (n + 2 : ℝ)⁻¹)
    have hp2 : (0 : ℝ) ≤ max B 0 + 1 := add_nonneg (le_max_right B 0) zero_le_one
    change |f _| ≤ |f _|; rw [abs_of_nonneg (hfn _ hp1), abs_of_nonneg (hfn _ hp2)]
    exact hfm hp1 hp2 (by linarith [eig_le (hD τ).isHermitian (hbdd τ) i 0,
      inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 2)])

end WeakLogReverseAndPSD

private lemma pos_or_zero_of_convexOn_log_exp {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Ici 0))
    (hfm : MonotoneOn f (Set.Ici 0)) (hfn : ∀ x ≥ 0, 0 ≤ f x)
    (hfv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x)))) :
    (∀ x ≥ 0, f x = 0) ∨ (∀ x > 0, 0 < f x) := by
  by_cases hzero : ∀ x > 0, f x = 0
  · exact Or.inl fun x hx ↦ hx.eq_or_lt.elim (fun h ↦ h ▸ le_antisymm
      ((hfm le_rfl zero_le_one zero_le_one).trans_eq (hzero 1 one_pos)) (hfn 0 le_rfl)) (hzero x)
  · right; by_contra hnot; push Not at hzero hnot
    obtain ⟨x₁, hx₁_pos, hx₁_ne⟩ := hzero; obtain ⟨x₀, hx₀_pos, hx₀_le⟩ := hnot
    have hx₁_p : 0 < f x₁ := lt_of_le_of_ne (hfn x₁ hx₁_pos.le) (Ne.symm hx₁_ne)
    have hx₀_eq : f x₀ = 0 := le_antisymm hx₀_le (hfn x₀ hx₀_pos.le)
    have hx₀_lt : x₀ < x₁ := by by_contra hle; exact (hx₁_p.trans_le
      (hfm hx₁_pos.le hx₀_pos.le (not_lt.mp hle))).ne hx₀_eq.symm
    let a := sSup (Set.Icc x₀ x₁ ∩ f ⁻¹' {0})
    have haS : a ∈ Set.Icc x₀ x₁ ∩ f ⁻¹' {0} :=
      ((hfc.mono fun _ (hx : _ ∈ Set.Icc x₀ x₁) ↦ hx₀_pos.le.trans hx.1)
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
        ⟨x₀, ⟨le_rfl, hx₀_lt.le⟩, hx₀_eq⟩ ⟨x₁, fun _ hx ↦ hx.1.2⟩
    have ha_pos : 0 < a := hx₀_pos.trans_le haS.1.1
    have hne_a : (nhdsWithin a (Set.Ioi a)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨y, hy_lt1, hy_a, hy_x₁⟩ := Filter.nonempty_of_mem (Filter.inter_mem
      (nhdsWithin_mono a (fun _ (hx : _ ∈ Set.Ioi a) ↦ ha_pos.le.trans hx.le)
        ((hfc a ha_pos.le).tendsto (Iio_mem_nhds (haS.2.symm ▸ zero_lt_one))))
      (Ioo_mem_nhdsGT (lt_of_le_of_ne haS.1.2 fun h ↦ hx₁_p.ne (h ▸ haS.2.symm))))
    have hfy_pos : 0 < f y := lt_of_le_of_ne (hfn y (ha_pos.trans hy_a).le) fun h ↦
      hy_a.not_ge (le_csSup ⟨x₁, fun _ hx ↦ hx.1.2⟩ ⟨⟨haS.1.1.trans hy_a.le, hy_x₁.le⟩, h.symm⟩)
    let u := Real.log (x₀ / 2); let m := Real.log a; let v := Real.log y
    have huv : u < v := (Real.log_lt_log (half_pos hx₀_pos) (by linarith [haS.1.1])).trans
      (Real.log_lt_log ha_pos hy_a)
    have hβ : 0 < (m - u) / (v - u) := div_pos (sub_pos.mpr
      (Real.log_lt_log (half_pos hx₀_pos) (by linarith [haS.1.1]))) (sub_pos.mpr huv)
    have hcv := hfv.2 (Set.mem_univ u) (Set.mem_univ v) (div_nonneg (sub_nonneg.mpr
      (Real.log_lt_log ha_pos hy_a).le) (sub_pos.mpr huv).le) hβ.le
      (by field_simp [(sub_pos.mpr huv).ne']; ring)
    dsimp only at hcv; rw [show ((v - m) / (v - u)) • u + ((m - u) / (v - u)) • v = m from by
        simp only [smul_eq_mul]; field_simp [(sub_pos.mpr huv).ne']; ring,
      Real.exp_log ha_pos, haS.2, Real.exp_log (half_pos hx₀_pos),
      le_antisymm ((hfm (half_pos hx₀_pos).le hx₀_pos.le (by linarith)).trans_eq hx₀_eq)
        (hfn _ (half_pos hx₀_pos).le), Real.exp_log (ha_pos.trans hy_a),
      Real.log_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hcv
    exact (mul_neg_of_pos_of_neg hβ (Real.log_neg hfy_pos hy_lt1)).not_ge hcv

/-- Three-way equivalence of weak log-majorization against the logarithmic integral average for
uniformly positive definite matrices over `RCLike 𝕜`. -/
theorem weakLogMajorization_integral_tfae {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosDef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosDef) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ (hD τ).isHermitian.eigenvalues₀ i)
    (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
          (fun i ↦ Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i) ∂ν)),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → MonotoneOn f (Set.Ioi 0) →
         (∀ x > 0, 0 < f x) → ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         N (cfc f C).toEuclideanLin ≤
           Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ioi 0) → MonotoneOn g (Set.Ioi 0) →
         (∀ x > 0, 0 ≤ g x) → ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν] := by
  tfae_have 1 → 2 := fun hmaj N f _ hfm hfp hfc ↦
    weakLogMajorization_integral_imp_geom hC hD hD_meas hε hD_lo hD_bdd hmaj N hfm hfp hfc
  tfae_have 1 → 3 := fun hmaj N g _ hgm hgn hgc ↦
    weakLogMajorization_integral_imp_arith hC hD hD_meas hε hD_lo hD_bdd hmaj N hgm hgn hgc
  tfae_have 3 → 1 := fun h3 ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι; · exact logMaj_empty Fintype.card_eq_zero _ _
    have hX := integrable_coord_of_integrable_pi (int_log_eig_bdd hD hD_meas hε hD_lo hD_bdd)
    refine logMaj_of_pref hC hD hX fun k ↦ pass_shift_lim hC hD hD_meas hD_bdd hX k fun δ hδ ↦ ?_
    obtain ⟨hgc, hgm, hgn, hgv⟩ := log_shift_props hδ
    exact (sum_le_sum fun j _ ↦ Real.log_le_log (eig_pos hC j) (by linarith)).trans <|
      kf_log_prefix hC.posSemidef (fun τ ↦ (hD τ).posSemidef) hD_meas hD_bdd hδ k <|
        h3 (kfN 𝕜 ι k) _ (hgc.mono Set.Ioi_subset_Ici_self) (hgm.monotoneOn _)
          (fun x hx ↦ hgn x hx.le) hgv
  tfae_have 2 → 1 := fun h2 ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι; · exact logMaj_empty Fintype.card_eq_zero _ _
    have hX := integrable_coord_of_integrable_pi (int_log_eig_bdd hD hD_meas hε hD_lo hD_bdd)
    refine logMaj_of_pref hC hD hX fun k ↦ pass_shift_lim hC hD hD_meas hD_bdd hX k fun δ hδ ↦
      rpow_shift_pref_geom hC hD hD_meas hD_bdd hδ
        (fun N f hfc hfm hfp hfv _ ↦ h2 N f hfc (hfm.monotoneOn _) hfp hfv) k
  tfae_finish

/-- Three-way equivalence of weak log-majorization against the logarithmic integral average for
real uniformly T-positive definite T-product tensors (`Tensor3 m m p ℝ`). -/
theorem tWeakLogMajorization_integral_tfae {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTPD C)
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTPD (D τ)) (hD_meas : AEMeasurable D ν)
    {ε B : ℝ} (hε : 0 < ε) (hD_lo : ∀ τ i, ε ≤ tEigenvalues (hD τ).1 i)
    (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy (tEigenvalues hC.1)
          (fun i ↦ Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν)),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ioi 0) → MonotoneOn f (Set.Ioi 0) →
         (∀ x > 0, 0 < f x) → ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         tUnitarilyInvariantNorm N (tCfc f C) ≤
           Real.exp (∫ τ, Real.log (tUnitarilyInvariantNorm N (tCfc f (D τ))) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ioi 0) → MonotoneOn g (Set.Ioi 0) →
         (∀ x > 0, 0 ≤ g x) → ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         tUnitarilyInvariantNorm N (tCfc g C) ≤
           ∫ τ, tUnitarilyInvariantNorm N (tCfc g (D τ)) ∂ν] := by
  have hres := weakLogMajorization_integral_tfae ((isTPD_iff_bcirc_posDef C).mp hC)
    (fun τ ↦ (isTPD_iff_bcirc_posDef (D τ)).mp (hD τ))
    (measurable_bcirc_real.comp_aemeasurable hD_meas) hε hD_lo hD_bdd
  simp_rw [← bcirc_tCfc] at hres; exact hres

/-- Regularized `PosSemidef` TFAE for weak log-majorization with integral average over `𝕜`. -/
theorem weakLogMajorization_posSemidef_integral_tfae {Ω 𝕜 ι : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
          (fun i ↦ ⨅ δ : Set.Ioi (0 : ℝ),
            Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i + δ.1) ∂ν)),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ici 0) → MonotoneOn f (Set.Ici 0) →
         (∀ x ≥ 0, 0 ≤ f x) → ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         N (cfc f C).toEuclideanLin ≤
           ⨅ δ : Set.Ioi (0 : ℝ),
             Real.exp (∫ τ, Real.log (N (cfc f (D τ)).toEuclideanLin + δ.1) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ici 0) → MonotoneOn g (Set.Ici 0) →
         (∀ x ≥ 0, 0 ≤ g x) → ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν] := by
  tfae_have 1 → 2 := fun hmaj N f hfc hfm hfn hfv ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [show cfc f C = 0 from Subsingleton.elim _ _, map_zero,
        le_ciInf fun _ ↦ (Real.exp_pos _).le]
    rcases pos_or_zero_of_convexOn_log_exp hfc hfm hfn hfv with hzero | hfp
    · rw [cfc_congr (g := (0 : ℝ → ℝ)) fun t ht ↦ hzero t (spec_nn hC ht), cfc_zero, map_zero,
        map_zero]; exact le_ciInf fun _ ↦ (Real.exp_pos _).le
    obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
    by_cases hgnz : ∀ j : Fin (Fintype.card ι), gN (Pi.single j 1) = 0
    · rw [unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN hC.isHermitian
        fun t ht ↦ hfn _ (spec_nn hC ht), g_eq_zero gN hgnz]
      exact le_ciInf fun _ ↦ (Real.exp_pos _).le
    push Not at hgnz; obtain ⟨j₀, hj₀⟩ := hgnz
    have hc0 : 0 < gN (Pi.single j₀ 1) := lt_of_le_of_ne (apply_nonneg gN _) hj₀.symm
    have hD_ah := fun n ↦ aem_le_gauge_shift hD hD_meas hD_bdd gN hgN hfc hfm hfn n
    refine le_ciInf fun ⟨δ₀, hδ₀⟩ ↦ ?_
    simp_rw [fun τ ↦ unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN (hD τ).isHermitian
      fun t ht ↦ hfn _ (spec_nn (hD τ) ht)]
    refine exp_int_log_tendsto_le hδ₀ (fun n ↦ (hD_ah n).1.add_const δ₀)
      (fun _ _ ↦ le_add_of_nonneg_left (apply_nonneg gN _)) (fun n τ ↦ add_le_add ((hD_ah n).2 τ)
        le_rfl) (fun τ ↦ (gauge_add_inv_tendsto (hD τ) gN hfc).add_const δ₀) fun n ↦ ?_
    let δ : ℝ := (n + 2 : ℝ)⁻¹; have hδ : 0 < δ := inv_pos.mpr (by positivity)
    have hg_lo : ∀ τ, f δ * gN (Pi.single j₀ 1) ≤
        gN (fun i ↦ f ((hD τ).isHermitian.eigenvalues₀ i + δ)) := fun τ ↦ by
      have h1 := g_coord_le gN hgN (fun i ↦ f ((hD τ).isHermitian.eigenvalues₀ i + δ)) j₀
      rw [abs_of_nonneg (hfn _ (add_nonneg ((hD τ).eigenvalues₀_nonneg j₀) hδ.le))] at h1
      exact (mul_le_mul_of_nonneg_right (hfm hδ.le (add_nonneg ((hD τ).eigenvalues₀_nonneg j₀)
        hδ.le) (le_add_of_nonneg_left ((hD τ).eigenvalues₀_nonneg j₀))) hc0.le).trans h1
    refine (psd_shift_norm_le hC hD hD_meas hD_bdd hmaj N hgN hNgN hfc hfn hδ
      (fun u ↦ Real.exp (∫ τ, Real.log (u τ) ∂ν))
      fun _ hCε _ hDδ hDm hlo' hhi' hm_m ↦ weakLogMajorization_integral_imp_geom hCε hDδ hDm hδ
        hlo' hhi' hm_m N (hfm.mono Set.Ioi_subset_Ici_self) hfp hfv).trans
      (Real.exp_le_exp.mpr <| integral_mono (int_bdd (Real.measurable_log.comp_aemeasurable
          (hD_ah n).1) (lo := Real.log (f δ * gN (Pi.single j₀ 1)))
          (hi := Real.log (gN fun _ ↦ f (max B 0 + 1))) (fun τ ↦ Real.log_le_log
            (mul_pos (hfp δ hδ) hc0) (hg_lo τ)) (fun τ ↦ Real.log_le_log
            (lt_of_lt_of_le (mul_pos (hfp δ hδ) hc0) (hg_lo τ)) ((hD_ah n).2 τ)))
        (int_bdd (Real.measurable_log.comp_aemeasurable ((hD_ah n).1.add_const δ₀))
          (lo := Real.log δ₀) (hi := Real.log (gN (fun _ ↦ f (max B 0 + 1)) + δ₀))
          (fun τ ↦ Real.log_le_log hδ₀ (le_add_of_nonneg_left (apply_nonneg gN _)))
          (fun τ ↦ Real.log_le_log (add_pos_of_nonneg_of_pos (apply_nonneg gN _) hδ₀)
            (add_le_add ((hD_ah n).2 τ) le_rfl)))
        fun τ ↦ Real.log_le_log (lt_of_lt_of_le (mul_pos (hfp δ hδ) hc0) (hg_lo τ))
          (le_add_of_nonneg_right hδ₀.le))
  tfae_have 1 → 3 := fun hmaj N g hgc hgm hgn hgv ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [show cfc g C = 0 from Subsingleton.elim _ _,
        fun τ ↦ show cfc g (D τ) = 0 from Subsingleton.elim _ _, map_zero]
    obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
    have hD_ah := fun n ↦ aem_le_gauge_shift hD hD_meas hD_bdd gN hgN hgc hgm hgn n
    simp_rw [fun τ ↦ unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN (hD τ).isHermitian
      fun t ht ↦ hgn _ (spec_nn (hD τ) ht)]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_integral_of_dominated_convergence (fun _ ↦ gN (fun _ ↦ g (max B 0 + 1)))
        (fun n ↦ (hD_ah n).1.aestronglyMeasurable) (integrable_const _) (fun n ↦ ae_of_all ν
          fun τ ↦ by rw [Real.norm_of_nonneg (apply_nonneg gN _)]; exact (hD_ah n).2 τ)
        (ae_of_all ν fun τ ↦ gauge_add_inv_tendsto (hD τ) gN hgc)) (Eventually.of_forall fun n ↦ ?_)
    have hδ0 : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    exact psd_shift_norm_le hC hD hD_meas hD_bdd hmaj N hgN hNgN hgc hgn hδ0
      (fun u ↦ ∫ τ, u τ ∂ν) fun _ hCε _ hDδ hDm hlo' hhi' hm_m ↦
      weakLogMajorization_integral_imp_arith hCε hDδ hDm hδ0 hlo' hhi' hm_m N
        (hgm.mono Set.Ioi_subset_Ici_self) (fun x hx ↦ hgn x hx.le) hgv
  tfae_have 3 → 1 :=
    fun h3 ↦ posSemidef_logMaj_of_shift_pref hC hD hD_meas hD_bdd fun k _ δ hδ0 ↦ by
    obtain ⟨hgc, hgm, hgn, hgv⟩ := log_shift_props hδ0
    exact kf_log_prefix hC hD hD_meas hD_bdd hδ0 k (h3 (kfN 𝕜 ι k) _ hgc (hgm.monotoneOn _) hgn hgv)
  tfae_have 2 → 1 :=
    fun h2 ↦ posSemidef_logMaj_of_shift_pref hC hD hD_meas hD_bdd fun k hkp δ hδ0 ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι; · simp
    set S := univ.filter fun j : Fin (Fintype.card ι) ↦ j.val < k
    have hS : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨⟨0, Fintype.card_pos⟩, by
      simp [S, hkp]⟩)
    refine rpow_shift_pref_of_psd hC hD hD_meas hD_bdd hδ0 k hkp
      fun p ⟨hp0, _⟩ hc hm' hp' hcv haem hbd ↦ exp_int_log_tendsto_le
        (mul_pos hS (Real.rpow_pos_of_pos hδ0 p)) (fun _ ↦ haem.add_const _)
        (fun m τ ↦ by linarith [(hbd τ).1, inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ m + 1)])
        (hi := S.card * (max B 0 + δ) ^ p + 1)
        (fun m τ ↦ by linarith [(hbd τ).2,
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ m + 1)])
        (fun τ ↦ by simpa only [Nat.cast_one] using add_inv_tendsto _ 1)
        fun m ↦ (h2 (kfN 𝕜 ι k) _ hc (hm'.monotoneOn _) (fun x _ ↦ (hp' x).le) hcv).trans
          (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ (Real.exp_pos _).le⟩
            (⟨(m + 1 : ℝ)⁻¹, inv_pos.mpr (Nat.cast_add_one_pos m)⟩ : Set.Ioi (0 : ℝ)))
  tfae_finish

/-- Regularized `IsTPSD` TFAE for weak log-majorization with integral average on `Tensor3`. -/
theorem tWeakLogMajorization_tpsd_integral_tfae {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTPSD C)
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTPSD (D τ)) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B) :
    List.TFAE
      [TauCeti.IsLogMajorizedBy (tEigenvalues hC.1)
          (fun i ↦ ⨅ δ : Set.Ioi (0 : ℝ),
            Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i + δ.1) ∂ν)),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (f : ℝ → ℝ), ContinuousOn f (Set.Ici 0) → MonotoneOn f (Set.Ici 0) →
         (∀ x ≥ 0, 0 ≤ f x) → ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) →
         tUnitarilyInvariantNorm N (tCfc f C) ≤
           ⨅ δ : Set.Ioi (0 : ℝ),
             Real.exp (∫ τ, Real.log (tUnitarilyInvariantNorm N (tCfc f (D τ)) + δ.1) ∂ν),
       ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
           (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
         (g : ℝ → ℝ), ContinuousOn g (Set.Ici 0) → MonotoneOn g (Set.Ici 0) →
         (∀ x ≥ 0, 0 ≤ g x) → ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
         tUnitarilyInvariantNorm N (tCfc g C) ≤
           ∫ τ, tUnitarilyInvariantNorm N (tCfc g (D τ)) ∂ν] := by
  have hres := weakLogMajorization_posSemidef_integral_tfae
    ((isTPSD_iff_bcirc_posSemidef C).mp hC)
    (fun τ ↦ (isTPSD_iff_bcirc_posSemidef (D τ)).mp (hD τ))
    (measurable_bcirc_real.comp_aemeasurable hD_meas) hD_bdd
  simp_rw [← bcirc_tCfc] at hres; exact hres

/-- Regularized `PosSemidef` equivalence for weak log-majorization with integral average. -/
theorem weakLogMajorization_posSemidef_integral_iff {Ω 𝕜 ι : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    {D : Ω → Matrix ι ι 𝕜} (hD : ∀ τ, (D τ).PosSemidef) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, ‖D τ‖ ≤ B) :
    TauCeti.IsLogMajorizedBy hC.isHermitian.eigenvalues₀
        (fun i ↦ ⨅ δ : Set.Ioi (0 : ℝ),
          Real.exp (∫ τ, Real.log ((hD τ).isHermitian.eigenvalues₀ i + δ.1) ∂ν)) ↔
      ∀ (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι))
        (g : ℝ → ℝ), ContinuousOn g (Set.Ici 0) → MonotoneOn g (Set.Ici 0) →
        (∀ x ≥ 0, 0 ≤ g x) → ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
        N (cfc g C).toEuclideanLin ≤ ∫ τ, N (cfc g (D τ)).toEuclideanLin ∂ν :=
  (weakLogMajorization_posSemidef_integral_tfae hC hD hD_meas hD_bdd).out 1 3

/-- Regularized TPSD equivalence for weak log-majorization with integral average on `Tensor3`. -/
theorem tWeakLogMajorization_tpsd_integral_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {m p : ℕ} [NeZero p] {C : Tensor3 m m p ℝ} (hC : IsTPSD C)
    {D : Ω → Tensor3 m m p ℝ} (hD : ∀ τ, IsTPSD (D τ)) (hD_meas : AEMeasurable D ν)
    {B : ℝ} (hD_bdd : ∀ τ, tOpNorm (D τ) ≤ B) :
    TauCeti.IsLogMajorizedBy (tEigenvalues hC.1)
        (fun i ↦ ⨅ δ : Set.Ioi (0 : ℝ),
          Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i + δ.1) ∂ν)) ↔
      ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ
          (EuclideanSpace ℝ (Fin p × Fin m)) (EuclideanSpace ℝ (Fin p × Fin m)))
        (g : ℝ → ℝ), ContinuousOn g (Set.Ici 0) → MonotoneOn g (Set.Ici 0) →
        (∀ x ≥ 0, 0 ≤ g x) → ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)) →
        tUnitarilyInvariantNorm N (tCfc g C) ≤
          ∫ τ, tUnitarilyInvariantNorm N (tCfc g (D τ)) ∂ν :=
  (tWeakLogMajorization_tpsd_integral_tfae hC hD hD_meas hD_bdd).out 1 3

end Papers.arxiv_2109_13831
end
