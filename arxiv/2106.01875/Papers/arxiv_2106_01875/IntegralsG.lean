module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01875.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Cliques in GIRGs: Geometric Asymptotic Integral & Convergence (`arxiv-2106.01875`)

Formalizes the geometric asymptotic clique integral $J^{\mathrm{G}}$, its truncated integral
$J^{\mathrm{G}}(\varepsilon)$ and remainder $R^{\mathrm{G}}(\varepsilon)$, the Euclidean star
marginal integral bounds, Lemma 5(ii) (`lemma:integralconvergence`(ii)) establishing
$J^{\mathrm{G}} < \infty$ in the geometric regime $k < 2 / (3 - \tau)$ with sharpness at
$k \ge 2 / (3 - \tau)$, and divergence of the literal printed $w_1 w_j$ formula for all $k \ge 3$
for `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*, R. Michielan,
C. Stegehuis).

## Main declarations

* **Carriers and definitions**: `GirgGPosSpace`, `girgGExtendPos`, `girgGMeasure`, `girgGIntegrand`,
  `girgJGLintegral`, `girgJG`, `girgGTruncSet`, `girgJGTrunc`, `girgJGRem`.
* **Euclidean star bounds and Lemma 5(ii)**: `integrable_euclidean_girgConnProb`,
  `euclidean_integral_girgConnProb_bounds`, `lemma_integralconvergence_g`,
  `integrable_girgGIntegrand`, `girgJG_pos`, `girgJG_eq_add_trunc_rem`, `girgJGTrunc_antitone`,
  `tendsto_girgJGTrunc`, `tendsto_girgJGRem`, `girgJGLintegral_eq_top_of_ge`.
* **Printed-formula divergence**: `girgGTypoIntegrand`, `girgJGTypoLintegral`,
  `girgJGTypoLintegral_eq_top`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`): ``, Section 4.4, and
``(ii) (``, Parts 1–3).

## Formalization Notes

In `arXiv:2106.01875v3`, Eq. `\eqref{eq:JG}` (line 237) and Lemma 5(ii) (line 547) print $w_1 w_j$
in the connection-probability numerator across all pairs $i < j$, whereas Section 4.4
(lines 765–781) and Lemma 5(ii) Part 1 (line 609) use the pairwise product $w_i w_j$ with $z_1 = 0$.
`girgJGTypoLintegral_eq_top` proves the literal $w_1 w_j$ integral diverges for all $k \ge 3$ and
$\tau < 3$, while `lemma_integralconvergence_g` proves convergence of `girgJGLintegral` for
$k < 2 / (3 - \tau)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Geometric Integral Carriers & Definitions -/

/-- Relative position space $(\mathbb{R}^d)^{k - 1}$ for vertices $i > 0$ in $J^{\mathrm{G}}$. -/
abbrev GirgGPosSpace (d k : ℕ) : Type := {i : Fin k // 0 < i.1} → (Fin d → ℝ)

/-- Definitional unfolding of `GirgGPosSpace`. -/
theorem girgGPosSpace_def (d k : ℕ) :
    GirgGPosSpace d k = ({i : Fin k // 0 < i.1} → (Fin d → ℝ)) := by rfl

/-- Extension of `z : GirgGPosSpace d k` to all `i : Fin k` by setting $z_0 = 0$. -/
def girgGExtendPos {d k : ℕ} (z : GirgGPosSpace d k) (i : Fin k) : Fin d → ℝ :=
  if hi : 0 < i.1 then z ⟨i, hi⟩ else 0

/-- Definitional unfolding of `girgGExtendPos`. -/
theorem girgGExtendPos_def {d k : ℕ} (z : GirgGPosSpace d k) (i : Fin k) :
    girgGExtendPos z i = if hi : 0 < i.1 then z ⟨i, hi⟩ else 0 := by rfl

/-- At vertex $0$, `girgGExtendPos` evaluates to $0 \in \mathbb{R}^d$. -/
@[simp]
theorem girgGExtendPos_zero {d k : ℕ} (z : GirgGPosSpace d k) (hk : 0 < k) :
    girgGExtendPos z ⟨0, hk⟩ = 0 := by simp [girgGExtendPos_def]

/-- At positive vertex indices $i > 0$, `girgGExtendPos` agrees with `z ⟨i, hi⟩`. -/
@[simp]
theorem girgGExtendPos_pos {d k : ℕ} (z : GirgGPosSpace d k) {i : Fin k} (hi : 0 < i.1) :
    girgGExtendPos z i = z ⟨i, hi⟩ := by simp [girgGExtendPos_def, hi]

/-- Product measure $(w_0, \infty)^k \times (\mathbb{R}^d)^{k - 1}$ underlying $J^{\mathrm{G}}$. -/
def girgGMeasure (d : ℕ) (w₀ : ℝ) (k : ℕ) : Measure ((Fin k → ℝ) × GirgGPosSpace d k) :=
  (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)).prod
    (Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ)))

/-- Definitional unfolding of `girgGMeasure`. -/
theorem girgGMeasure_def (d : ℕ) (w₀ : ℝ) (k : ℕ) :
    girgGMeasure d w₀ k = (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)).prod
      (Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))) := by rfl

/-- Repaired pairwise integrand of the geometric clique integral $J^{\mathrm{G}}$. -/
def girgGIntegrand (d : ℕ) (τ γ : ℝ) (k : ℕ) (wz : (Fin k → ℝ) × GirgGPosSpace d k) : ℝ :=
  (∏ i : Fin k, (wz.1 i) ^ (-τ)) * ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ 1 (wz.1 p.1) (wz.1 p.2) ‖girgGExtendPos wz.2 p.1 - girgGExtendPos wz.2 p.2‖

/-- Definitional unfolding of `girgGIntegrand`. -/
theorem girgGIntegrand_def (d : ℕ) (τ γ : ℝ) (k : ℕ) (wz : (Fin k → ℝ) × GirgGPosSpace d k) :
    girgGIntegrand d τ γ k wz = (∏ i : Fin k, (wz.1 i) ^ (-τ)) * ∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ 1 (wz.1 p.1) (wz.1 p.2)
        ‖girgGExtendPos wz.2 p.1 - girgGExtendPos wz.2 p.2‖ := by rfl

/-- `girgGIntegrand` is nonnegative whenever all weight coordinates are nonnegative. -/
theorem girgGIntegrand_nonneg (d : ℕ) (τ γ : ℝ) {k : ℕ}
    {wz : (Fin k → ℝ) × GirgGPosSpace d k} (hw : ∀ i : Fin k, 0 ≤ wz.1 i) :
    0 ≤ girgGIntegrand d τ γ k wz :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw i) (-τ))
    (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)

private lemma measurable_girgGExtendPos {d k : ℕ} (i : Fin k) :
    Measurable (fun z : GirgGPosSpace d k ↦ girgGExtendPos z i) := by
  by_cases hi : 0 < i.1
  · simp_rw [girgGExtendPos_pos _ hi]
    exact measurable_pi_apply (⟨i, hi⟩ : {j : Fin k // 0 < j.1})
  · simp_rw [show ∀ z : GirgGPosSpace d k, girgGExtendPos z i = 0 from
      fun z ↦ by simp [girgGExtendPos_def, hi]]
    exact measurable_const

private lemma measurable_norm_girgGExtendPos_sub {d k : ℕ} (i j : Fin k) :
    Measurable (fun z : GirgGPosSpace d k ↦ ‖girgGExtendPos z i - girgGExtendPos z j‖) := by
  simp_rw [← dist_eq_norm]
  exact continuous_dist.measurable.comp
    ((measurable_girgGExtendPos i).prodMk (measurable_girgGExtendPos j))

private lemma measurable_girgPairIntegrand (d : ℕ) (τ γ : ℝ) {k : ℕ}
    (fstIdx : Fin k × Fin k → Fin k) :
    Measurable (fun wz : (Fin k → ℝ) × GirgGPosSpace d k ↦ (∏ i : Fin k, (wz.1 i) ^ (-τ)) *
      ∏ p ∈ girgOffDiagPairs k, girgConnProb d γ 1 (wz.1 (fstIdx p)) (wz.1 p.2)
        ‖girgGExtendPos wz.2 p.1 - girgGExtendPos wz.2 p.2‖) := by
  refine (Finset.measurable_prod _ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).pow_const (-τ)).mul
      (Finset.measurable_prod _ fun p _ ↦ ?_)
  have hw1 : Measurable (fun wz : (Fin k → ℝ) × GirgGPosSpace d k ↦ wz.1 (fstIdx p)) :=
    (measurable_pi_apply (fstIdx p)).comp measurable_fst
  have hw2 : Measurable (fun wz : (Fin k → ℝ) × GirgGPosSpace d k ↦ wz.1 p.2) :=
    (measurable_pi_apply p.2).comp measurable_fst
  have hnorm : Measurable (fun wz : (Fin k → ℝ) × GirgGPosSpace d k ↦
      ‖girgGExtendPos wz.2 p.1 - girgGExtendPos wz.2 p.2‖) :=
    (measurable_norm_girgGExtendPos_sub p.1 p.2).comp measurable_snd
  exact (measurable_girgConnProb d γ 1).comp (hw1.prodMk (hw2.prodMk hnorm))

/-- `girgGIntegrand` is jointly measurable on `(Fin k → ℝ) × GirgGPosSpace d k`. -/
@[fun_prop]
theorem measurable_girgGIntegrand (d : ℕ) (τ γ : ℝ) (k : ℕ) :
    Measurable (girgGIntegrand d τ γ k) :=
  measurable_girgPairIntegrand d τ γ Prod.fst

/-- Extended nonnegative Lebesgue integral version of $J^{\mathrm{G}}$. -/
def girgJGLintegral (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ wz, ENNReal.ofReal (girgGIntegrand d τ γ k wz) ∂girgGMeasure d w₀ k

/-- Definitional unfolding of `girgJGLintegral`. -/
theorem girgJGLintegral_def (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) :
    girgJGLintegral d w₀ τ γ k =
      ∫⁻ wz, ENNReal.ofReal (girgGIntegrand d τ γ k wz) ∂girgGMeasure d w₀ k := by rfl

/-- Real-valued Bochner integral $J^{\mathrm{G}}$. -/
def girgJG (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) : ℝ :=
  ∫ wz, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k

/-- Definitional unfolding of `girgJG`. -/
theorem girgJG_def (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) :
    girgJG d w₀ τ γ k = ∫ wz, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k := by rfl

/-- Truncated position domain $\{ (w, z) : \forall i > 0, \forall h, |z_i^{(h)}| \in [\varepsilon,
1/\varepsilon] \}$ corresponding to $W^{\mathrm{G}}(\varepsilon)$. -/
def girgGTruncSet (d k : ℕ) (ε : ℝ) : Set ((Fin k → ℝ) × GirgGPosSpace d k) :=
  {wz | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |wz.2 i h| ∈ Set.Icc ε (1 / ε)}

/-- Definitional unfolding of `girgGTruncSet`. -/
theorem girgGTruncSet_def (d k : ℕ) (ε : ℝ) :
    girgGTruncSet d k ε =
      {wz | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |wz.2 i h| ∈ Set.Icc ε (1 / ε)} := by rfl

@[simp, grind =]
theorem mem_girgGTruncSet {d k : ℕ} {ε : ℝ} {wz : (Fin k → ℝ) × GirgGPosSpace d k} :
    wz ∈ girgGTruncSet d k ε ↔
      ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), |wz.2 i h| ∈ Set.Icc ε (1 / ε) := by rfl

/-- `girgGTruncSet` is measurable in `(Fin k → ℝ) × GirgGPosSpace d k`. -/
theorem measurableSet_girgGTruncSet (d k : ℕ) (ε : ℝ) :
    MeasurableSet (girgGTruncSet d k ε) := by
  have hEq : girgGTruncSet d k ε = ⋂ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
      (fun wz : (Fin k → ℝ) × GirgGPosSpace d k ↦ |wz.2 i h|) ⁻¹' Set.Icc ε (1 / ε) := by
    ext wz; simp [girgGTruncSet_def]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun h ↦ measurableSet_Icc.preimage
    (continuous_abs.measurable.comp
      ((measurable_pi_apply h).comp ((measurable_pi_apply i).comp measurable_snd)))

/-- Truncated geometric integral $J^{\mathrm{G}}(\varepsilon)$ over `girgGTruncSet d k ε`. -/
def girgJGTrunc (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  ∫ wz in girgGTruncSet d k ε, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k

/-- Definitional unfolding of `girgJGTrunc`. -/
theorem girgJGTrunc_def (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) (ε : ℝ) :
    girgJGTrunc d w₀ τ γ k ε =
      ∫ wz in girgGTruncSet d k ε, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k := by rfl

/-- Remainder geometric integral $R^{\mathrm{G}}(\varepsilon)$ over `(girgGTruncSet d k ε)ᶜ`. -/
def girgJGRem (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  ∫ wz in (girgGTruncSet d k ε)ᶜ, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k

/-- Definitional unfolding of `girgJGRem`. -/
theorem girgJGRem_def (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) (ε : ℝ) :
    girgJGRem d w₀ τ γ k ε =
      ∫ wz in (girgGTruncSet d k ε)ᶜ, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k := by rfl

/-! ### 2. Euclidean Star Integral Bound & Lemma 5(ii) -/

private lemma rpow_inv_natCast_pow {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (u ^ (1 / (d : ℝ))) ^ d = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

private lemma integrable_max_abs_rpow {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) :
    Integrable (fun ξ : ℝ ↦ (max |ξ| r) ^ (-γ)) volume ∧
      (∫ ξ : ℝ, (max |ξ| r) ^ (-γ)) = 2 * (γ / (γ - 1)) * r ^ (1 - γ) := by
  let g : ℝ → ℝ := fun x ↦ (max x r) ^ (-γ)
  have h1_eq : Set.EqOn g (fun _ ↦ r ^ (-γ)) (Set.Ioc 0 r) :=
    fun x hx ↦ by simp [g, max_eq_right hx.2]
  have h2_eq : Set.EqOn g (fun x ↦ x ^ (-γ)) (Set.Ioi r) :=
    fun x hx ↦ by simp [g, max_eq_left hx.le]
  have h1_int : IntegrableOn g (Set.Ioc 0 r) volume :=
    (integrableOn_const (hs := by simp [Real.volume_Ioc])).congr_fun h1_eq.symm measurableSet_Ioc
  have h2_int : IntegrableOn g (Set.Ioi r) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr).congr_fun h2_eq.symm measurableSet_Ioi
  have hval : (∫ ξ : ℝ, g |ξ|) = 2 * (γ / (γ - 1)) * r ^ (1 - γ) := by
    rw [integral_comp_abs, ← Set.Ioc_union_Ioi_eq_Ioi hr.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1_int h2_int,
      setIntegral_congr_fun measurableSet_Ioc h1_eq, setIntegral_const, Real.volume_real_Ioc,
      sub_zero, max_eq_left hr.le, smul_eq_mul,
      setIntegral_congr_fun measurableSet_Ioi h2_eq, integral_Ioi_rpow_of_lt (by linarith) hr]
    have hmul : r * r ^ (-γ) = r ^ (1 - γ) := by
      calc r * r ^ (-γ) = r ^ (1 : ℝ) * r ^ (-γ) := by rw [Real.rpow_one]
        _ = r ^ (1 - γ) := by rw [← Real.rpow_add hr]; ring_nf
    rw [hmul, show -γ + 1 = 1 - γ by ring]
    field_simp [show γ - 1 ≠ 0 by linarith, show 1 - γ ≠ 0 by linarith]; ring
  exact ⟨not_not.mp fun hni ↦ (by positivity : 0 < 2 * (γ / (γ - 1)) * r ^ (1 - γ)).ne'
    (hval ▸ integral_undef hni), hval⟩

private lemma euclidean_girgConnProb_aux {d : ℕ} (hd : 0 < d) {γ u : ℝ} (hγ : 1 < γ)
    (hu : 0 ≤ u) :
    Integrable (fun z : Fin d → ℝ ↦ girgConnProb d γ 1 u 1 ‖z‖) volume ∧
      2 ^ d * u ≤ (∫ z : Fin d → ℝ, girgConnProb d γ 1 u 1 ‖z‖) ∧
      (∫ z : Fin d → ℝ, girgConnProb d γ 1 u 1 ‖z‖) ≤ 2 ^ d * (1 + (γ / (γ - 1)) ^ d) * u := by
  let F : (Fin d → ℝ) → ℝ := fun z ↦ girgConnProb d γ 1 u 1 ‖z‖
  have hF_meas : Measurable F := (measurable_girgConnProb d γ 1).comp
    (measurable_const.prodMk (measurable_const.prodMk continuous_norm.measurable))
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hzero : (volume : Measure (Fin d → ℝ)) {(0 : Fin d → ℝ)} = 0 := by
      refine measure_mono_null (t := Set.univ.pi fun _ : Fin d ↦ {(0 : ℝ)})
        (by rintro z rfl; simp) ?_
      rw [volume_pi, Measure.pi_pi]; simp [zero_pow hd.ne']
    have hae : F =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun z hz ↦ ?_) hzero
      by_contra hne
      exact hz (by simp [F, girgConnProb_def, Set.mem_singleton_iff.not.mp hne,
        Real.zero_rpow (by linarith : γ ≠ 0)])
    have hval : ∫ z : Fin d → ℝ, girgConnProb d γ 1 0 1 ‖z‖ = 0 := by
      simpa [F] using integral_congr_ae hae
    exact ⟨(integrable_zero _ _ _).congr hae.symm, by simp [hval], by simp [hval]⟩
  · set r : ℝ := u ^ (1 / (d : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hu_pos _
    have hr_pow : r ^ d = u := rpow_inv_natCast_pow hd hu_pos.le
    let C : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-r) r
    have hC_meas : MeasurableSet C := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hmem_C : ∀ z : Fin d → ℝ, z ∈ C ↔ ‖z‖ ≤ r := fun z ↦ by
      rw [pi_norm_le_iff_of_nonneg hr_pos.le]
      simp only [C, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, Real.norm_eq_abs, abs_le]
    have hvol_C : (volume : Measure (Fin d → ℝ)) C = ENNReal.ofReal (2 ^ d * u) := by
      rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, hr_pow]
    have hreal_C : (volume : Measure (Fin d → ℝ)).real C = 2 ^ d * u := by
      rw [measureReal_def, hvol_C, ENNReal.toReal_ofReal (by positivity)]
    have hF_on_C : ∀ z ∈ C, F z = 1 := fun z hz ↦ by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
      · dsimp only [F]; rw [← h0, girgConnProb_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · dsimp only [F]; rw [girgConnProb_of_pos hu_pos.le zero_le_one zero_lt_one hpos, mul_one,
          one_mul]
        exact min_eq_right (Real.one_le_rpow
          ((one_le_div (pow_pos hpos d)).mpr (hr_pow ▸ pow_le_pow_left₀ hpos.le
            ((hmem_C z).mp hz) d)) (by linarith))
    let φ : ℝ → ℝ := fun ξ ↦ (max |ξ| r) ^ (-γ)
    obtain ⟨hφ_int, hφ_val⟩ := integrable_max_abs_rpow hγ hr_pos
    let G : (Fin d → ℝ) → ℝ := fun z ↦ u ^ γ * ∏ h : Fin d, φ (z h)
    have hG_nn : ∀ z, 0 ≤ G z := fun _ ↦ mul_nonneg (Real.rpow_nonneg hu_pos.le γ)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (hr_pos.le.trans (le_max_right _ _)) _)
    have hG_int : Integrable G volume := by
      have hp := Integrable.fintype_prod (f := fun (_ : Fin d) ↦ φ)
        (μ := fun _ ↦ (volume : Measure ℝ)) fun _ ↦ hφ_int
      rw [← volume_pi] at hp; exact hp.const_mul (u ^ γ)
    have hG_val : ∫ z, G z = 2 ^ d * (γ / (γ - 1)) ^ d * u := by
      rw [show (∫ z, G z) = u ^ γ * ∫ z : Fin d → ℝ, ∏ h : Fin d, φ (z h) from
        integral_const_mul _ _, integral_fintype_prod_volume_eq_pow φ, Fintype.card_fin, hφ_val]
      have hrd : (r ^ (1 - γ)) ^ d = u ^ (1 - γ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_comm (1 - γ),
          Real.rpow_mul hr_pos.le, Real.rpow_natCast, hr_pow]
      calc u ^ γ * (2 * (γ / (γ - 1)) * r ^ (1 - γ)) ^ d
          = 2 ^ d * (γ / (γ - 1)) ^ d * (u ^ γ * (r ^ (1 - γ)) ^ d) := by
            rw [mul_pow, mul_pow]; ring
        _ = 2 ^ d * (γ / (γ - 1)) ^ d * u := by
            rw [hrd, ← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
    have hF_compl : ∀ z ∈ Cᶜ, F z ≤ G z := fun z hz ↦ by
      have hgt : r < ‖z‖ := not_le.mp (hz ∘ (hmem_C z).mpr)
      have hpos : 0 < ‖z‖ := hr_pos.trans hgt
      have hmax_pos : ∀ h : Fin d, 0 < max |z h| r := fun _ ↦ hr_pos.trans_le (le_max_right _ _)
      have hprod_pos : 0 < ∏ h : Fin d, max |z h| r := Finset.prod_pos fun h _ ↦ hmax_pos h
      have hprod_le : ∏ h : Fin d, max |z h| r ≤ ‖z‖ ^ d :=
        (Finset.prod_le_prod₀ (fun h _ ↦ (hmax_pos h).le) fun h _ ↦
          max_le (Real.norm_eq_abs (z h) ▸ norm_le_pi_norm z h) hgt.le).trans_eq (by simp)
      dsimp only [F]; rw [girgConnProb_of_pos hu_pos.le zero_le_one zero_lt_one hpos, mul_one,
        one_mul]
      refine (min_le_left _ _).trans ?_
      calc (u / ‖z‖ ^ d) ^ γ ≤ (u / ∏ h : Fin d, max |z h| r) ^ γ :=
            Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_left hu_pos.le hprod_pos hprod_le) (by linarith)
        _ = G z := by
            rw [Real.div_rpow hu_pos.le hprod_pos.le, div_eq_mul_inv, ← Real.rpow_neg hprod_pos.le,
              ← Real.finsetProd_rpow _ _ (fun h _ ↦ (hmax_pos h).le)]
    have hC_int : Integrable (C.indicator (1 : (Fin d → ℝ) → ℝ)) volume :=
      (integrable_indicator_iff hC_meas).mpr
        (integrableOn_const (hs := hvol_C ▸ ENNReal.ofReal_ne_top))
    have hF_int : Integrable F volume :=
      (hC_int.add hG_int).mono' hF_meas.aestronglyMeasurable <| ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (girgConnProb_nonneg ..)]
        change F z ≤ C.indicator (1 : (Fin d → ℝ) → ℝ) z + G z
        by_cases hz : z ∈ C
        · rw [Set.indicator_of_mem hz, Pi.one_apply, hF_on_C z hz]; linarith [hG_nn z]
        · rw [Set.indicator_of_notMem hz, zero_add]; exact hF_compl z hz
    refine ⟨hF_int, ?_, ?_⟩
    · rw [← hreal_C, ← integral_indicator_one hC_meas]
      refine integral_mono hC_int hF_int fun z ↦ ?_
      change C.indicator (1 : (Fin d → ℝ) → ℝ) z ≤ F z
      by_cases hz : z ∈ C
      · rw [Set.indicator_of_mem hz, Pi.one_apply, hF_on_C z hz]
      · rw [Set.indicator_of_notMem hz]; exact girgConnProb_nonneg ..
    · rw [← integral_add_compl hC_meas hF_int]
      have h1 : ∫ z in C, F z = 2 ^ d * u := by
        rw [setIntegral_congr_fun hC_meas hF_on_C, setIntegral_const, hreal_C, smul_eq_mul, mul_one]
      have h2 : ∫ z in Cᶜ, F z ≤ 2 ^ d * (γ / (γ - 1)) ^ d * u :=
        (setIntegral_mono_on hF_int.integrableOn hG_int.integrableOn hC_meas.compl
          hF_compl).trans ((setIntegral_le_integral hG_int (ae_of_all _ hG_nn)).trans hG_val.le)
      linarith

/-- Integrability of `z ↦ girgConnProb d γ 1 u 1 ‖z‖` on $\mathbb{R}^d$ for $d > 0$, $\gamma > 1$,
and $u \ge 0$. -/
theorem integrable_euclidean_girgConnProb {d : ℕ} (hd : 0 < d) {γ u : ℝ} (hγ : 1 < γ)
    (hu : 0 ≤ u) : Integrable (fun z : Fin d → ℝ ↦ girgConnProb d γ 1 u 1 ‖z‖) volume :=
  (euclidean_girgConnProb_aux hd hγ hu).1

/-- Two-sided Euclidean star marginal integral bounds from Lemma 5(ii) Part 2:
$2^d u \le \int_{\mathbb{R}^d} (1 \wedge (u / \|z\|^d)^\gamma)\,dz \le
2^d (1 + (\gamma / (\gamma - 1))^d) u$. -/
theorem euclidean_integral_girgConnProb_bounds {d : ℕ} (hd : 0 < d) {γ u : ℝ} (hγ : 1 < γ)
    (hu : 0 ≤ u) :
    2 ^ d * u ≤ (∫ z : Fin d → ℝ, girgConnProb d γ 1 u 1 ‖z‖) ∧
      (∫ z : Fin d → ℝ, girgConnProb d γ 1 u 1 ‖z‖) ≤ 2 ^ d * (1 + (γ / (γ - 1)) ^ d) * u :=
  (euclidean_girgConnProb_aux hd hγ hu).2

private def neEmbedding {k : ℕ} (i₀ : Fin k) : {j : Fin k // j ≠ i₀} ↪ Fin k :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma erase_eq_map_neEmbedding {k : ℕ} (i₀ : Fin k) :
    Finset.univ.erase i₀ = Finset.univ.map (neEmbedding i₀) := by
  ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
    neEmbedding, Function.Embedding.coeFn_mk]
  exact ⟨fun h ↦ ⟨⟨j, h⟩, rfl⟩, fun ⟨idx, h⟩ ↦ h ▸ idx.2⟩

private lemma card_subtype_ne_fin {k : ℕ} (i₀ : Fin k) :
    Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma card_posFin_eq (k : ℕ) : Fintype.card {i : Fin k // 0 < i.1} = k - 1 := by
  cases k with
  | zero =>
    have : IsEmpty {i : Fin 0 // 0 < i.1} := ⟨fun i ↦ i.1.elim0⟩
    exact Fintype.card_eq_zero
  | succ m => simp [Fin.pos_iff_ne_zero, card_subtype_ne_fin (0 : Fin (m + 1))]

private lemma pi_eval_null {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ j, SigmaFinite (μ j)] (i : ι) {s : Set α} (hs : μ i s = 0) :
    (Measure.pi μ) {x : ι → α | x i ∈ s} = 0 := by
  classical
  have hEq : {x : ι → α | x i ∈ s} = Set.univ.pi fun j ↦ if j = i then s else Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h j ↦ by split_ifs with hj <;> [exact hj ▸ h; trivial], fun h ↦ by simpa using h i⟩
  rw [hEq, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hs])

private lemma ae_forall_gt_pi_Ioi (w₀ : ℝ) (k : ℕ) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)), ∀ i : Fin k, w₀ < w i := by
  rw [eventually_all]; intro i; rw [ae_iff]
  simp only [not_lt]
  refine pi_eval_null (s := Set.Iic w₀) _ i ?_
  have hinter : Set.Iic w₀ ∩ Set.Ioi w₀ = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt_of_ge hx.1 hx.2
  rw [Measure.restrict_apply measurableSet_Iic, hinter, measure_empty]

private lemma ae_forall_gt_girgGMeasure (d : ℕ) (w₀ : ℝ) (k : ℕ) :
    ∀ᵐ wz ∂girgGMeasure d w₀ k, ∀ i : Fin k, w₀ < wz.1 i := by
  rw [eventually_all]; intro i; rw [ae_iff, girgGMeasure_def]
  have hprod : {wz : (Fin k → ℝ) × GirgGPosSpace d k | ¬ w₀ < wz.1 i} =
      {w : Fin k → ℝ | ¬ w₀ < w i} ×ˢ Set.univ := by ext wz; simp
  rw [hprod, Measure.prod_prod, ae_iff.mp (eventually_all.mp (ae_forall_gt_pi_Ioi w₀ k) i),
    zero_mul]

private lemma lintegral_splitAt {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] (i₀ : ι) (F : α × ({j : ι // j ≠ i₀} → α) → ℝ≥0∞) :
    ∫⁻ x : ι → α, F (x i₀, fun j : {j : ι // j ≠ i₀} ↦ x j.1) ∂(Measure.pi fun _ : ι ↦ ν) =
      ∫⁻ p : α × ({j : ι // j ≠ i₀} → α), F p
        ∂(ν.prod (Measure.pi fun _ : {j : ι // j ≠ i₀} ↦ ν)) := by
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) (· = i₀)
  let e := e1.trans ((MeasurableEquiv.piUnique (fun _ : {j : ι // j = i₀} ↦ α)).prodCongr
    (MeasurableEquiv.refl ({j : ι // ¬ j = i₀} → α)))
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : ι ↦ ν)
      ((Measure.pi fun _ : {j : ι // j = i₀} ↦ ν).prod
        (Measure.pi fun _ : {j : ι // ¬ j = i₀} ↦ ν)) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ ν) (· = i₀)
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι ↦ ν)
      (ν.prod (Measure.pi fun _ : {j : ι // j ≠ i₀} ↦ ν)) :=
    ((measurePreserving_piUnique (fun _ : {j : ι // j = i₀} ↦ ν)).prod
      (MeasurePreserving.id (Measure.pi fun _ : {j : ι // ¬ j = i₀} ↦ ν))).comp hmp1
  exact hmp.lintegral_comp_emb e.measurableEmbedding F

private lemma lintegral_splitAt_indicator_prod {w₀ : ℝ} {k : ℕ} (i₀ : Fin k)
    (a : ℝ → ℝ≥0∞) (ha : Measurable a) (g : ℝ → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    ∫⁻ w : Fin k → ℝ,
        (Set.Ioi w₀).indicator (fun t ↦ a t * ∏ j : {j : Fin k // j ≠ i₀}, g t (w j.1)) (w i₀)
        ∂(Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)) =
      ∫⁻ t in Set.Ioi w₀, a t * (∫⁻ x in Set.Ioi w₀, g t x) ^ (k - 1) := by
  let J := {j : Fin k // j ≠ i₀}
  let ν : Measure ℝ := volume.restrict (Set.Ioi w₀)
  let H : ℝ × (J → ℝ) → ℝ≥0∞ := fun p ↦
    (Set.Ioi w₀).indicator (fun t ↦ a t * ∏ j : J, g t (p.2 j)) p.1
  change (∫⁻ w : Fin k → ℝ, H (w i₀, fun j : J ↦ w j.1) ∂(Measure.pi fun _ : Fin k ↦ ν)) = _
  rw [lintegral_splitAt ν i₀ H]
  have hH : Measurable H := ((ha.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦
    hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))).indicator
      (measurableSet_Ioi.preimage measurable_fst)
  rw [lintegral_prod _ hH.aemeasurable]
  have hinner : ∀ t : ℝ, (∫⁻ u : J → ℝ, H (t, u) ∂(Measure.pi fun _ : J ↦ ν)) =
      (Set.Ioi w₀).indicator (fun t ↦ a t * (∫⁻ x, g t x ∂ν) ^ (k - 1)) t := fun t ↦ by
    by_cases ht : w₀ < t
    · have hm1 : Measurable (g t) := hg.comp (measurable_const.prodMk measurable_id)
      have hm_prod : Measurable (fun u : J → ℝ ↦ ∏ j : J, g t (u j)) :=
        Finset.measurable_prod _ fun j _ ↦ hm1.comp (measurable_pi_apply j)
      have hHu : ∀ u : J → ℝ, H (t, u) = a t * ∏ j : J, g t (u j) :=
        fun _ ↦ Set.indicator_of_mem (Set.mem_Ioi.mpr ht) _
      simp_rw [hHu, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      rw [lintegral_const_mul _ hm_prod,
        TauCeti.lintegral_fintype_prod_eq_prod (f := fun (_ : J) x ↦ g t x) _ fun _ ↦ hm1]
      simp only [Finset.prod_const, Finset.card_univ]
      rw [show Fintype.card J = k - 1 from card_subtype_ne_fin i₀]
    · have ht_not : t ∉ Set.Ioi w₀ := ht
      have hHu : ∀ u : J → ℝ, H (t, u) = 0 := fun _ ↦ Set.indicator_of_notMem ht_not _
      simp_rw [hHu]; rw [lintegral_zero, Set.indicator_of_notMem ht_not]
  rw [lintegral_congr hinner, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_self]

private lemma star_prod_le_girgOffDiagPairs {d k : ℕ} (γ : ℝ) (w : Fin k → ℝ)
    (z : GirgGPosSpace d k) (i₀ : Fin k) :
    ∏ p ∈ girgOffDiagPairs k, ENNReal.ofReal
        (girgConnProb d γ 1 (w p.1) (w p.2) ‖girgGExtendPos z p.1 - girgGExtendPos z p.2‖) ≤
      ∏ j ∈ Finset.univ.erase i₀, ENNReal.ofReal
        (girgConnProb d γ 1 (w i₀) (w j) ‖girgGExtendPos z j - girgGExtendPos z i₀‖) := by
  let f : Fin k × Fin k → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (girgConnProb d γ 1 (w p.1) (w p.2) ‖girgGExtendPos z p.1 - girgGExtendPos z p.2‖)
  let pair : Fin k → Fin k × Fin k := fun j ↦ if i₀ < j then (i₀, j) else (j, i₀)
  have hsub : (Finset.univ.erase i₀).image pair ⊆ girgOffDiagPairs k := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_girgOffDiagPairs]; dsimp only [pair]; split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) (Finset.ne_of_mem_erase hj)
  have hinj : Set.InjOn pair (Finset.univ.erase i₀) := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
    dsimp only [pair] at hEq; split_ifs at hEq with h1 h2 h2
    · exact (Prod.mk.inj hEq).2
    · exact (Finset.ne_of_mem_erase hj₂ (Prod.mk.inj hEq).1.symm).elim
    · exact (Finset.ne_of_mem_erase hj₁ (Prod.mk.inj hEq).1).elim
    · exact (Prod.mk.inj hEq).1
  rw [← Finset.prod_sdiff hsub]
  calc (∏ p ∈ girgOffDiagPairs k \ (Finset.univ.erase i₀).image pair, f p) *
        (∏ p ∈ (Finset.univ.erase i₀).image pair, f p)
      ≤ 1 * ∏ p ∈ (Finset.univ.erase i₀).image pair, f p :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one fun _ _ ↦
          ENNReal.ofReal_le_one.mpr (girgConnProb_le_one ..)) zero_le
    _ = ∏ j ∈ Finset.univ.erase i₀, f (pair j) := by rw [one_mul, Finset.prod_image hinj]
    _ = _ := Finset.prod_congr rfl fun j _ ↦ by
        dsimp only [f, pair]; split_ifs <;> [rw [norm_sub_rev]; rw [girgConnProb_symm]]

private def posNeEmbedding {k : ℕ} (i₀' : {i : Fin k // 0 < i.1}) :
    {idx : {i : Fin k // 0 < i.1} // idx ≠ i₀'} ↪ Fin k :=
  ⟨fun idx ↦ idx.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩

private def posEmbedding (k : ℕ) : {i : Fin k // 0 < i.1} ↪ Fin k :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma lintegral_girgGPosSpace_star {d k : ℕ} (i₀ : Fin k) (g : Fin k → ℝ → ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) :
    ∫⁻ z : GirgGPosSpace d k,
        (∏ j ∈ Finset.univ.erase i₀, g j ‖girgGExtendPos z j - girgGExtendPos z i₀‖)
        ∂(Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))) =
      ∏ j ∈ Finset.univ.erase i₀, ∫⁻ v : Fin d → ℝ, g j ‖v‖ ∂volume := by
  by_cases hi₀ : 0 < i₀.1
  · let i₀' : {i : Fin k // 0 < i.1} := ⟨i₀, hi₀⟩
    let z₀ : Fin k := ⟨0, hi₀.trans i₀.2⟩
    have hz₀_mem : z₀ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨fun h ↦ hi₀.ne (congrArg Fin.val h), Finset.mem_univ z₀⟩
    let J := {idx : {i : Fin k // 0 < i.1} // idx ≠ i₀'}
    have herase_eq : (Finset.univ.erase i₀).erase z₀ = Finset.univ.map (posNeEmbedding i₀') := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
        posNeEmbedding]
      refine ⟨fun ⟨hjz, hji⟩ ↦ ⟨⟨⟨j, Nat.pos_of_ne_zero fun h0 ↦ hjz (Fin.ext h0)⟩,
          fun hEq ↦ hji (congrArg Subtype.val hEq)⟩, rfl⟩, ?_⟩
      rintro ⟨idx, rfl⟩
      exact ⟨fun h0 ↦ idx.1.2.ne' (congrArg Fin.val h0), fun hi ↦ idx.2 (Subtype.ext hi)⟩
    have hprod_z : ∀ z : GirgGPosSpace d k,
        (∏ j ∈ Finset.univ.erase i₀, g j ‖girgGExtendPos z j - girgGExtendPos z i₀‖) =
          g z₀ ‖z i₀'‖ * ∏ idx : J, g idx.1.1 ‖z idx.1 - z i₀'‖ := fun z ↦ by
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hz₀_mem, herase_eq, Finset.prod_map]
      congr 1
      · change g z₀ ‖girgGExtendPos z ⟨0, hi₀.trans i₀.2⟩ - girgGExtendPos z i₀‖ = g z₀ ‖z i₀'‖
        rw [girgGExtendPos_zero, girgGExtendPos_pos z hi₀, zero_sub, norm_neg]
      · refine Finset.prod_congr rfl fun idx _ ↦ ?_
        change g idx.1.1 ‖girgGExtendPos z idx.1.1 - girgGExtendPos z i₀‖ = _
        rw [girgGExtendPos_pos z idx.1.2, girgGExtendPos_pos z hi₀]
    simp_rw [hprod_z]
    rw [lintegral_splitAt (volume : Measure (Fin d → ℝ)) i₀'
      (fun p : (Fin d → ℝ) × (J → (Fin d → ℝ)) ↦
        g z₀ ‖p.1‖ * ∏ idx : J, g idx.1.1 ‖p.2 idx - p.1‖)]
    have hmeas_F : Measurable (fun p : (Fin d → ℝ) × (J → (Fin d → ℝ)) ↦
        g z₀ ‖p.1‖ * ∏ idx : J, g idx.1.1 ‖p.2 idx - p.1‖) :=
      ((hg z₀).comp (continuous_norm.measurable.comp measurable_fst)).mul
        (Finset.measurable_prod _ fun idx _ ↦ (hg idx.1.1).comp
          (continuous_norm.measurable.comp (show Measurable fun p : (Fin d → ℝ) × (J → (Fin d → ℝ))
            ↦ p.2 idx - p.1 from ((measurable_pi_apply idx).comp measurable_snd).sub
              measurable_fst)))
    rw [lintegral_prod _ hmeas_F.aemeasurable]
    have hinner : ∀ v₀ : Fin d → ℝ,
        (∫⁻ u : J → (Fin d → ℝ), g z₀ ‖v₀‖ * ∏ idx : J, g idx.1.1 ‖u idx - v₀‖
          ∂(Measure.pi fun _ : J ↦ (volume : Measure (Fin d → ℝ)))) =
        g z₀ ‖v₀‖ * ∏ idx : J, ∫⁻ v : Fin d → ℝ, g idx.1.1 ‖v‖ ∂volume := fun v₀ ↦ by
      have hm_prod : Measurable (fun u : J → (Fin d → ℝ) ↦ ∏ idx : J, g idx.1.1 ‖u idx - v₀‖) :=
        Finset.measurable_prod _ fun idx _ ↦ (hg idx.1.1).comp (continuous_norm.measurable.comp
          (show Measurable fun u : J → (Fin d → ℝ) ↦ u idx - v₀ from
            (measurable_pi_apply idx).sub measurable_const))
      rw [lintegral_const_mul _ hm_prod,
        TauCeti.lintegral_fintype_prod_eq_prod
          (f := fun (idx : J) (y : Fin d → ℝ) ↦ g idx.1.1 ‖y - v₀‖) _ fun idx ↦ (hg idx.1.1).comp
            (continuous_norm.measurable.comp
              (show Measurable fun y : Fin d → ℝ ↦ y - v₀ from measurable_id.sub measurable_const))]
      congr 1; exact Finset.prod_congr rfl fun idx _ ↦
        lintegral_sub_right_eq_self (fun v : Fin d → ℝ ↦ g idx.1.1 ‖v‖) v₀
    dsimp only
    rw [lintegral_congr hinner,
      lintegral_mul_const _ (show Measurable fun a : Fin d → ℝ ↦ g z₀ ‖a‖ from
        (hg z₀).comp continuous_norm.measurable),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hz₀_mem, herase_eq, Finset.prod_map]
    rfl
  · have hi₀_zero : i₀.1 = 0 := Nat.eq_zero_of_not_pos hi₀
    have herase_eq : Finset.univ.erase i₀ = Finset.univ.map (posEmbedding k) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
        posEmbedding, Function.Embedding.coeFn_mk]
      refine ⟨fun hne ↦ ⟨⟨j, Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext (h0.trans hi₀_zero.symm))⟩,
          rfl⟩, ?_⟩
      rintro ⟨idx, rfl⟩ hji; exact idx.2.ne' (hji ▸ hi₀_zero)
    have hprod_z : ∀ z : GirgGPosSpace d k,
        (∏ j ∈ Finset.univ.erase i₀, g j ‖girgGExtendPos z j - girgGExtendPos z i₀‖) =
          ∏ idx : {i : Fin k // 0 < i.1}, g idx.1 ‖z idx‖ := fun z ↦ by
      rw [herase_eq, Finset.prod_map]; refine Finset.prod_congr rfl fun idx _ ↦ ?_
      change g idx.1 ‖girgGExtendPos z idx.1 - girgGExtendPos z i₀‖ = _
      rw [girgGExtendPos_pos z idx.2, show girgGExtendPos z i₀ = 0 by simp [girgGExtendPos_def,
        hi₀], sub_zero]
    simp_rw [hprod_z]
    rw [TauCeti.lintegral_fintype_prod_eq_prod
      (f := fun (idx : {i : Fin k // 0 < i.1}) (y : Fin d → ℝ) ↦ g idx.1 ‖y‖) _
      (fun idx ↦ (hg idx.1).comp continuous_norm.measurable), herase_eq, Finset.prod_map]
    rfl

private lemma girgConnProb_one_mul_eq {d : ℕ} (γ : ℝ) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (r : ℝ) : girgConnProb d γ 1 w₁ w₂ r = girgConnProb d γ 1 (w₁ * w₂) 1 r := by
  simp [girgConnProb_def, max_eq_left hw₁, max_eq_left hw₂, max_eq_left (mul_nonneg hw₁ hw₂)]

/-- **Lemma 5(ii)** (`lemma:integralconvergence`(ii)): in the geometric regime
$k < 2 / (3 - \tau)$ with $d \ge 1$, $w_0 > 0$, $\tau \in (2, 3)$, $\gamma > 1$, and $k \ge 1$,
the geometric clique integral $J^{\mathrm{G}}$ is finite (`girgJGLintegral d w₀ τ γ k < ⊤`). -/
theorem lemma_integralconvergence_g {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    girgJGLintegral d w₀ τ γ k < ⊤ := by
  let μw : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)
  let μz : Measure (GirgGPosSpace d k) :=
    Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))
  let IZ : (Fin k → ℝ) → ℝ≥0∞ := fun w ↦
    ∫⁻ z, ENNReal.ofReal (girgGIntegrand d τ γ k (w, z)) ∂μz
  have hIZ_meas : Measurable IZ :=
    (measurable_girgGIntegrand d τ γ k).ennreal_ofReal.lintegral_prod_right'
  rw [girgJGLintegral_def, girgGMeasure_def,
    lintegral_prod _ (measurable_girgGIntegrand d τ γ k).ennreal_ofReal.aemeasurable]
  let S : Fin k → Set (Fin k → ℝ) := fun i₀ ↦ {w | w₀ < w i₀ ∧ ∀ j : Fin k, w i₀ ≤ w j}
  have hS_meas : ∀ i₀, MeasurableSet (S i₀) := fun i₀ ↦ by
    have hEq : S i₀ = ((fun w : Fin k → ℝ ↦ w i₀) ⁻¹' Set.Ioi w₀) ∩
        ⋂ j : Fin k, {w : Fin k → ℝ | w i₀ ≤ w j} := by ext w; simp [S]
    rw [hEq]; exact (measurableSet_Ioi.preimage (measurable_pi_apply i₀)).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply i₀)
        (measurable_pi_apply j))
  have hae_cover : IZ ≤ᵐ[μw] fun w ↦ ∑ i₀ : Fin k, (S i₀).indicator IZ w := by
    filter_upwards [ae_forall_gt_pi_Ioi w₀ k] with w hw
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ w ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩
    have hmem : w ∈ S i₀ := ⟨hw i₀, fun j ↦ hi₀_min j (Finset.mem_univ j)⟩
    exact (Set.indicator_of_mem hmem IZ).symm.trans_le
      (Finset.single_le_sum (f := fun j : Fin k ↦ (S j).indicator IZ w)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
  refine lt_of_le_of_lt (lintegral_mono_ae hae_cover) ?_
  rw [lintegral_finsetSum _ fun i₀ _ ↦ hIZ_meas.indicator (hS_meas i₀)]
  refine ENNReal.sum_lt_top.mpr fun i₀ _ ↦ ?_
  set C_d : ℝ := 2 ^ d * (1 + (γ / (γ - 1)) ^ d)
  have hCd_pos : 0 < C_d := by positivity
  let J := {j : Fin k // j ≠ i₀}
  have hIZ_le : ∀ w ∈ S i₀, IZ w ≤
      ENNReal.ofReal (C_d ^ (k - 1) * (w i₀) ^ (-τ + ((k - 1 : ℕ) : ℝ))) *
        ∏ j : J, ENNReal.ofReal ((w j.1) ^ (1 - τ)) := by
    intro w ⟨hw_i₀, hw_min⟩
    have hw_pos : ∀ j : Fin k, 0 < w j := fun j ↦ (hw₀.trans hw_i₀).trans_le (hw_min j)
    have hpoint : ∀ z : GirgGPosSpace d k, ENNReal.ofReal (girgGIntegrand d τ γ k (w, z)) ≤
        ENNReal.ofReal (∏ i : Fin k, (w i) ^ (-τ)) * ∏ j ∈ Finset.univ.erase i₀,
          ENNReal.ofReal (girgConnProb d γ 1 (w i₀) (w j)
            ‖girgGExtendPos z j - girgGExtendPos z i₀‖) := fun z ↦ by
      rw [girgGIntegrand_def]; dsimp only
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw_pos i).le (-τ)),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ girgConnProb_nonneg ..]
      exact mul_le_mul_of_nonneg_left (star_prod_le_girgOffDiagPairs γ w z i₀) zero_le
    have hmeas_star : Measurable (fun z : GirgGPosSpace d k ↦ ∏ j ∈ Finset.univ.erase i₀,
        ENNReal.ofReal (girgConnProb d γ 1 (w i₀) (w j)
          ‖girgGExtendPos z j - girgGExtendPos z i₀‖)) :=
      Finset.measurable_prod _ fun j _ ↦ ((measurable_girgConnProb d γ 1).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_norm_girgGExtendPos_sub j i₀)))).ennreal_ofReal
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_const_mul _ hmeas_star,
      lintegral_girgGPosSpace_star i₀
        (fun j r ↦ ENNReal.ofReal (girgConnProb d γ 1 (w i₀) (w j) r)) fun j ↦
          ((measurable_girgConnProb d γ 1).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal]
    have hfactor : ∀ j ∈ Finset.univ.erase i₀,
        (∫⁻ v : Fin d → ℝ, ENNReal.ofReal (girgConnProb d γ 1 (w i₀) (w j) ‖v‖) ∂volume) ≤
          ENNReal.ofReal (C_d * (w i₀ * w j)) := fun j _ ↦ by
      have hu : 0 ≤ w i₀ * w j := mul_nonneg (hw_pos i₀).le (hw_pos j).le
      simp_rw [girgConnProb_one_mul_eq γ (hw_pos i₀).le (hw_pos j).le]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_euclidean_girgConnProb hd hγ hu)
        (ae_of_all _ fun _ ↦ girgConnProb_nonneg ..)]
      exact ENNReal.ofReal_le_ofReal (euclidean_integral_girgConnProb_bounds hd hγ hu).2
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod hfactor) zero_le).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ (w i) ^ (-τ)) (Finset.mem_univ i₀),
      erase_eq_map_neEmbedding i₀, Finset.prod_map, Finset.prod_map]
    simp only [neEmbedding, Function.Embedding.coeFn_mk]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        mul_nonneg hCd_pos.le (mul_nonneg (hw_pos i₀).le (hw_pos j.1).le),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hw_pos i₀).le _)
        (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hw_pos j.1).le _)),
      ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (hw_pos j.1).le _,
      ← ENNReal.ofReal_mul
        (mul_nonneg (pow_nonneg hCd_pos.le _) (Real.rpow_nonneg (hw_pos i₀).le _))]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have hprod_rw : (∏ j : J, (w j.1) ^ (-τ)) * (∏ j : J, C_d * (w i₀ * w j.1)) =
        (∏ _ : J, C_d * w i₀) * ∏ j : J, (w j.1) ^ (1 - τ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : (w j.1) ^ (-τ) * w j.1 = (w j.1) ^ (1 - τ) := by
        calc (w j.1) ^ (-τ) * w j.1 = (w j.1) ^ (-τ) * (w j.1) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (w j.1) ^ (1 - τ) := by rw [← Real.rpow_add (hw_pos j.1)]; ring_nf
      calc (w j.1) ^ (-τ) * (C_d * (w i₀ * w j.1))
          = (C_d * w i₀) * ((w j.1) ^ (-τ) * w j.1) := by ring
        _ = (C_d * w i₀) * (w j.1) ^ (1 - τ) := by rw [hj]
    rw [mul_assoc ((w i₀) ^ (-τ)), hprod_rw, Finset.prod_const, Finset.card_univ,
      show Fintype.card J = k - 1 from card_subtype_ne_fin i₀,
      mul_pow, ← Real.rpow_natCast (w i₀) (k - 1), ← mul_assoc]
    congr 1; rw [mul_comm ((w i₀) ^ (-τ)), mul_assoc, ← Real.rpow_add (hw_pos i₀), add_comm]
  let a : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (C_d ^ (k - 1) * t ^ (-τ + ((k - 1 : ℕ) : ℝ)))
  let g : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ (Set.Ici t).indicator (fun x ↦ ENNReal.ofReal (x ^ (1 - τ))) x
  have hle_ind : ∀ w : Fin k → ℝ,
      (S i₀).indicator IZ w ≤
        (Set.Ioi w₀).indicator (fun t ↦ a t * ∏ j : J, g t (w j.1)) (w i₀) := fun w ↦ by
    by_cases hw : w ∈ S i₀
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (Set.mem_Ioi.mpr hw.1),
        Finset.prod_congr rfl fun j _ ↦ Set.indicator_of_mem (Set.mem_Ici.mpr (hw.2 j.1)) _]
      exact hIZ_le w hw
    · rw [Set.indicator_of_notMem hw]; exact zero_le
  have hg_meas : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p ↦ ENNReal.ofReal (p.2 ^ (1 - τ))) := by
      ext ⟨t, x⟩; by_cases h : t ≤ x <;> simp [Function.uncurry, g, h]
    rw [heq]; exact ((measurable_snd.pow_const _).ennreal_ofReal).indicator
      (measurableSet_le measurable_fst measurable_snd)
  refine lt_of_le_of_lt (lintegral_mono hle_ind) ?_
  rw [lintegral_splitAt_indicator_prod i₀ a
    ((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal) g hg_meas]
  have hcongr : ∀ t ∈ Set.Ioi w₀, a t * (∫⁻ x in Set.Ioi w₀, g t x) ^ (k - 1) =
      ENNReal.ofReal (C_d ^ (k - 1) * (1 / (τ - 2)) ^ (k - 1)) *
        ENNReal.ofReal (t ^ ((k : ℝ) * (3 - τ) - 3)) := fun t ht ↦ by
    have ht_pos : 0 < t := hw₀.trans ht
    have h1D : (∫⁻ x in Set.Ioi w₀, g t x) = ENNReal.ofReal ((1 / (τ - 2)) * t ^ (2 - τ)) := by
      dsimp only [g]
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_eq_left.mpr fun x (hx : x ∈ Set.Ici t) ↦ ht.trans_le hx,
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) ht_pos]
      congr 1; rw [show 1 - τ + 1 = 2 - τ by ring]
      field_simp [show τ - 2 ≠ 0 by linarith, show 2 - τ ≠ 0 by linarith]; ring
    dsimp only [a]; rw [h1D, ← ENNReal.ofReal_pow (mul_nonneg (by positivity)
        (Real.rpow_nonneg ht_pos.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hCd_pos.le _) (Real.rpow_nonneg ht_pos.le _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow (1 / (τ - 2)) (t ^ (2 - τ)) (k - 1),
      ← Real.rpow_natCast (t ^ (2 - τ)) (k - 1), ← Real.rpow_mul ht_pos.le]
    have hexp : (-τ + ((k - 1 : ℕ) : ℝ)) + (2 - τ) * ((k - 1 : ℕ) : ℝ) =
        (k : ℝ) * (3 - τ) - 3 := by rw [Nat.cast_sub hk₁, Nat.cast_one]; ring
    calc C_d ^ (k - 1) * t ^ (-τ + ((k - 1 : ℕ) : ℝ)) *
          ((1 / (τ - 2)) ^ (k - 1) * t ^ ((2 - τ) * ((k - 1 : ℕ) : ℝ)))
        = C_d ^ (k - 1) * (1 / (τ - 2)) ^ (k - 1) *
            (t ^ (-τ + ((k - 1 : ℕ) : ℝ)) * t ^ ((2 - τ) * ((k - 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add ht_pos, hexp]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul _ (show Measurable fun t : ℝ ↦
      ENNReal.ofReal (t ^ ((k : ℝ) * (3 - τ) - 3)) from
        (measurable_id.pow_const _).ennreal_ofReal),
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt
      (by linarith [(lt_div_iff₀ (by linarith)).mp hk]) hw₀]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- In the geometric regime $k < 2 / (3 - \tau)$, `girgGIntegrand d τ γ k` is integrable with
respect to `girgGMeasure d w₀ k`. -/
theorem integrable_girgGIntegrand {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    Integrable (girgGIntegrand d τ γ k) (girgGMeasure d w₀ k) := by
  refine ⟨(measurable_girgGIntegrand d τ γ k).aestronglyMeasurable, ?_⟩
  have hae_eq : (fun wz ↦ ‖girgGIntegrand d τ γ k wz‖ₑ) =ᵐ[girgGMeasure d w₀ k]
      fun wz ↦ ENNReal.ofReal (girgGIntegrand d τ γ k wz) := by
    filter_upwards [ae_forall_gt_girgGMeasure d w₀ k] with wz hwz
    exact Real.eNorm_eq_ofReal (girgGIntegrand_nonneg d τ γ fun i ↦ (hw₀.trans (hwz i)).le)
  rw [HasFiniteIntegral, lintegral_congr_ae hae_eq, ← girgJGLintegral_def]
  exact lemma_integralconvergence_g hd hw₀ hτ₂ hτ₃ hγ hk₁ hk

private lemma girgPosBox_measure {d k : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ)))
        (Set.univ.pi fun _ : {i : Fin k // 0 < i.1} ↦
          Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (u ^ (1 / (d : ℝ)))) =
      ENNReal.ofReal (u ^ (k - 1)) := by
  rw [Measure.pi_pi]
  have hinner : (volume : Measure (Fin d → ℝ))
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (u ^ (1 / (d : ℝ)))) = ENNReal.ofReal u := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hu _), rpow_inv_natCast_pow hd hu]
  simp only [hinner, Finset.prod_const, Finset.card_univ, card_posFin_eq, ← ENNReal.ofReal_pow hu]

private lemma girgConnProb_eq_one_on_posBox {d k : ℕ} (hd : 0 < d) {γ u w₁ w₂ : ℝ}
    (hγ : 0 ≤ γ) (hu : 0 < u) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (huw : u ≤ w₁ * w₂)
    {z : GirgGPosSpace d k}
    (hz : z ∈ Set.univ.pi fun _ : {i : Fin k // 0 < i.1} ↦
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (u ^ (1 / (d : ℝ))))
    (i₁ i₂ : Fin k) :
    girgConnProb d γ 1 w₁ w₂ ‖girgGExtendPos z i₁ - girgGExtendPos z i₂‖ = 1 := by
  set r : ℝ := u ^ (1 / (d : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hu.le _
  have hext : ∀ i : Fin k, ∀ h : Fin d, girgGExtendPos z i h ∈ Set.Icc (0 : ℝ) r := fun i h ↦ by
    by_cases hi : 0 < i.1
    · rw [girgGExtendPos_pos z hi]; exact hz ⟨i, hi⟩ trivial h trivial
    · simp [girgGExtendPos_def, hi, hr_nn]
  have hnorm_le : ‖girgGExtendPos z i₁ - girgGExtendPos z i₂‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr_nn]; intro h; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hext i₁ h).1, (hext i₂ h).2], by linarith [(hext i₁ h).2, (hext i₂ h).1]⟩
  rcases eq_or_lt_of_le (norm_nonneg (girgGExtendPos z i₁ - girgGExtendPos z i₂)) with h0 | hpos
  · simp [← h0, girgConnProb_def]
  · rw [girgConnProb_of_pos hw₁ hw₂ zero_lt_one hpos, one_mul]
    have hpow_le : ‖girgGExtendPos z i₁ - girgGExtendPos z i₂‖ ^ d ≤ w₁ * w₂ :=
      (rpow_inv_natCast_pow hd hu.le ▸ pow_le_pow_left₀ hpos.le hnorm_le d).trans huw
    exact min_eq_right (Real.one_le_rpow ((one_le_div (pow_pos hpos d)).mpr hpow_le) hγ)

private lemma lintegral_posBox_le {d k : ℕ} (hd : 0 < d) {τ u : ℝ} (hu : 0 ≤ u) {w : Fin k → ℝ}
    (hw : ∀ i : Fin k, 0 ≤ w i) {F : GirgGPosSpace d k → ℝ}
    (hon : ∀ z ∈ (Set.univ.pi fun _ : {i : Fin k // 0 < i.1} ↦
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (u ^ (1 / (d : ℝ)))),
      F z = ∏ i : Fin k, (w i) ^ (-τ)) :
    ENNReal.ofReal ((∏ i : Fin k, (w i) ^ (-τ)) * u ^ (k - 1)) ≤
      ∫⁻ z, ENNReal.ofReal (F z)
        ∂(Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ))) := by
  let Bz : Set (GirgGPosSpace d k) := Set.univ.pi fun _ ↦
    Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (u ^ (1 / (d : ℝ)))
  have hBz : MeasurableSet Bz :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hw i) _),
    ← girgPosBox_measure hd hu, ← setLIntegral_const,
    ← setLIntegral_congr_fun (f := fun z ↦ ENNReal.ofReal (F z)) hBz fun z hz ↦
      by dsimp only; rw [hon z hz]]
  exact setLIntegral_le_lintegral Bz _

/-- In the geometric regime $k < 2 / (3 - \tau)$, the asymptotic integral $J^{\mathrm{G}}$ is
strictly positive. -/
theorem girgJG_pos {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk : (k : ℝ) < 2 / (3 - τ)) :
    0 < girgJG d w₀ τ γ k := by
  have hint := integrable_girgGIntegrand hd hw₀ hτ₂ hτ₃ hγ hk₁ hk
  let Bw : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Ioc w₀ (2 * w₀)
  let Bz : Set (GirgGPosSpace d k) := Set.univ.pi fun _ : {i : Fin k // 0 < i.1} ↦
    Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) ((w₀ ^ 2) ^ (1 / (d : ℝ)))
  let B : Set ((Fin k → ℝ) × GirgGPosSpace d k) := Bw ×ˢ Bz
  have hB_meas : MeasurableSet B := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).prod
    (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hB_vol : girgGMeasure d w₀ k B = ENNReal.ofReal (w₀ ^ k * (w₀ ^ 2) ^ (k - 1)) := by
    have h1 : (volume.restrict (Set.Ioi w₀)) (Set.Ioc w₀ (2 * w₀)) = ENNReal.ofReal w₀ := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc]; ring_nf
    rw [girgGMeasure_def, Measure.prod_prod, Measure.pi_pi]
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow hw₀.le]
    rw [girgPosBox_measure hd (sq_nonneg w₀), ← ENNReal.ofReal_mul (pow_nonneg hw₀.le k)]
  have hB_pos : 0 < (girgGMeasure d w₀ k).real B := by
    rw [measureReal_def, hB_vol, ENNReal.toReal_ofReal (by positivity)]; positivity
  set c : ℝ := ((2 * w₀) ^ (-τ)) ^ k
  have hc_le : ∀ wz ∈ B, c ≤ girgGIntegrand d τ γ k wz := by
    rintro ⟨w, z⟩ ⟨hw, hz⟩
    have hconn : (∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ 1 (w p.1) (w p.2) ‖girgGExtendPos z p.1 - girgGExtendPos z p.2‖) = 1 :=
      Finset.prod_eq_one fun p _ ↦ girgConnProb_eq_one_on_posBox hd (by linarith)
        (sq_pos_of_pos hw₀) (hw₀.trans (hw p.1 trivial).1).le (hw₀.trans (hw p.2 trivial).1).le
        (by nlinarith [(hw p.1 trivial).1, (hw p.2 trivial).1]) hz p.1 p.2
    rw [girgGIntegrand_def]; dsimp only; rw [hconn, mul_one, show c = ∏ _ : Fin k, (2 * w₀) ^ (-τ)
      by simp [c]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦
      Real.rpow_le_rpow_of_nonpos (hw₀.trans (hw i trivial).1) (hw i trivial).2 (by linarith)
  have hae_nn : 0 ≤ᵐ[girgGMeasure d w₀ k] girgGIntegrand d τ γ k := by
    filter_upwards [ae_forall_gt_girgGMeasure d w₀ k] with wz hwz
    exact girgGIntegrand_nonneg d τ γ fun i ↦ (hw₀.trans (hwz i)).le
  calc 0 < (girgGMeasure d w₀ k).real B * c :=
        mul_pos hB_pos (pow_pos (Real.rpow_pos_of_pos (by positivity) _) k)
    _ = ∫ _ in B, c ∂girgGMeasure d w₀ k := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ wz in B, girgGIntegrand d τ γ k wz ∂girgGMeasure d w₀ k :=
        setIntegral_mono_on (integrableOn_const (hs := hB_vol ▸ ENNReal.ofReal_ne_top))
          hint.integrableOn hB_meas hc_le
    _ ≤ girgJG d w₀ τ γ k := setIntegral_le_integral hint hae_nn

/-- Decomposition $J^{\mathrm{G}} = J^{\mathrm{G}}(\varepsilon) + R^{\mathrm{G}}(\varepsilon)$ in
the geometric regime $k < 2 / (3 - \tau)$. -/
theorem girgJG_eq_add_trunc_rem {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) (ε : ℝ) :
    girgJG d w₀ τ γ k = girgJGTrunc d w₀ τ γ k ε + girgJGRem d w₀ τ γ k ε :=
  (integral_add_compl (measurableSet_girgGTruncSet d k ε)
    (integrable_girgGIntegrand hd hw₀ hτ₂ hτ₃ hγ hk₁ hk)).symm

/-- Monotonicity of $J^{\mathrm{G}}(\varepsilon)$ as $\varepsilon \downarrow 0$: for
$0 < \varepsilon_1 \le \varepsilon_2$ and $w_0 \ge 0$, `girgJGTrunc` is antitone in $\varepsilon$.
-/
theorem girgJGTrunc_antitone {d : ℕ} {w₀ τ γ : ℝ} (hw₀ : 0 ≤ w₀) {k : ℕ}
    (hint : Integrable (girgGIntegrand d τ γ k) (girgGMeasure d w₀ k))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    girgJGTrunc d w₀ τ γ k ε₂ ≤ girgJGTrunc d w₀ τ γ k ε₁ := by
  have hsub : girgGTruncSet d k ε₂ ⊆ girgGTruncSet d k ε₁ := fun wz hwz i h ↦
    ⟨hε.trans (hwz i h).1, (hwz i h).2.trans (one_div_le_one_div_of_le hε₁ hε)⟩
  refine setIntegral_mono_set hint.integrableOn (ae_restrict_of_ae ?_) hsub.eventuallySubset
  filter_upwards [ae_forall_gt_girgGMeasure d w₀ k] with wz hwz
  exact girgGIntegrand_nonneg d τ γ fun i ↦ hw₀.trans (hwz i).le

private lemma ae_forall_posCoord_ne_zero (d : ℕ) (w₀ : ℝ) (k : ℕ) :
    ∀ᵐ wz ∂girgGMeasure d w₀ k, ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d), wz.2 i h ≠ 0 := by
  rw [eventually_all]; intro i; rw [eventually_all]; intro h; rw [ae_iff, girgGMeasure_def]
  have hprod : {wz : (Fin k → ℝ) × GirgGPosSpace d k | ¬ wz.2 i h ≠ 0} =
      Set.univ ×ˢ {z : GirgGPosSpace d k | z i h = 0} := by ext wz; simp
  have hv0 : (volume : Measure (Fin d → ℝ)) {v : Fin d → ℝ | v h = 0} = 0 := by
    rw [volume_pi]
    exact pi_eval_null (s := {(0 : ℝ)}) (fun _ ↦ volume) h Real.volume_singleton
  have hz0 : (Measure.pi fun _ : {i : Fin k // 0 < i.1} ↦ (volume : Measure (Fin d → ℝ)))
      {z : GirgGPosSpace d k | z i h = 0} = 0 :=
    pi_eval_null (s := {v : Fin d → ℝ | v h = 0}) _ i hv0
  rw [hprod, Measure.prod_prod, hz0, mul_zero]

/-- As $\varepsilon \to 0^+$, the truncated integral $J^{\mathrm{G}}(\varepsilon)$ converges to
$J^{\mathrm{G}}$. -/
theorem tendsto_girgJGTrunc {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    Filter.Tendsto (girgJGTrunc d w₀ τ γ k) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (girgJG d w₀ τ γ k)) := by
  have hint := integrable_girgGIntegrand hd hw₀ hτ₂ hτ₃ hγ hk₁ hk
  change Filter.Tendsto (fun ε ↦ girgJGTrunc d w₀ τ γ k ε) _ _
  simp_rw [girgJGTrunc_def, ← integral_indicator (measurableSet_girgGTruncSet d k _), girgJG_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun wz ↦ ‖girgGIntegrand d τ γ k wz‖)
    (Eventually.of_forall fun ε ↦ hint.aestronglyMeasurable.indicator
      (measurableSet_girgGTruncSet d k ε))
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
    hint.norm ?_
  filter_upwards [ae_forall_posCoord_ne_zero d w₀ k] with wz hwz
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), wz ∈ girgGTruncSet d k ε := by
    simp_rw [mem_girgGTruncSet]; rw [eventually_all]; intro i; rw [eventually_all]; intro h
    have hc : 0 < |wz.2 i h| := abs_pos.mpr (hwz i h)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hc (one_div_pos.mpr hc))] with ε hε
    exact ⟨(hε.2.trans_le (min_le_left _ _)).le, (le_div_iff₀ hε.1).mpr
      (by linarith [(lt_div_iff₀ hc).mp (hε.2.trans_le (min_le_right _ _)),
        mul_comm |wz.2 i h| ε])⟩
  filter_upwards [hev] with ε hε using (Set.indicator_of_mem hε _).symm

/-- As $\varepsilon \to 0^+$, the remainder integral $R^{\mathrm{G}}(\varepsilon)$ converges to
$0$. -/
theorem tendsto_girgJGRem {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    Filter.Tendsto (girgJGRem d w₀ τ γ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hEq : girgJGRem d w₀ τ γ k = fun ε ↦ girgJG d w₀ τ γ k - girgJGTrunc d w₀ τ γ k ε := by
    ext ε; linarith [girgJG_eq_add_trunc_rem hd hw₀ hτ₂ hτ₃ hγ hk₁ hk ε]
  simpa [hEq] using
    (tendsto_const_nhds (x := girgJG d w₀ τ γ k)).sub (tendsto_girgJGTrunc hd hw₀ hτ₂ hτ₃ hγ hk₁ hk)

private lemma lintegral_Ioi_rpow_eq_top_of_ge {w₀ s : ℝ} (hw₀ : 0 < w₀) (hs : -1 ≤ s) :
    ∫⁻ t in Set.Ioi w₀, ENNReal.ofReal (t ^ s) = ⊤ := by
  by_contra hne
  have hae : (fun t : ℝ ↦ ‖t ^ s‖ₑ) =ᵐ[volume.restrict (Set.Ioi w₀)]
      fun t ↦ ENNReal.ofReal (t ^ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.eNorm_eq_ofReal (Real.rpow_nonneg (hw₀.trans ht).le s)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hs
    ⟨(measurable_id.pow_const s).aestronglyMeasurable,
      by rw [HasFiniteIntegral, lintegral_congr_ae hae]; exact lt_top_iff_ne_top.mpr hne⟩

private lemma rpow_neg_tau_ge_on_Ioc (τ : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioc t (2 * t)) :
    min 1 (2 ^ (-τ)) * t ^ (-τ) ≤ x ^ (-τ) := by
  have hfactor : min 1 (2 ^ (-τ)) ≤ (x / t) ^ (-τ) := by
    rcases le_total 0 (-τ) with hnn | hnp
    · exact (min_le_left _ _).trans (Real.one_le_rpow ((one_le_div ht).mpr hx.1.le) hnn)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (div_pos (ht.trans hx.1) ht) ((div_le_iff₀ ht).mpr hx.2) hnp)
  calc min 1 (2 ^ (-τ)) * t ^ (-τ)
      ≤ (x / t) ^ (-τ) * t ^ (-τ) := mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg ht.le _)
    _ = ((x / t) * t) ^ (-τ) := (Real.mul_rpow (div_nonneg (ht.trans hx.1).le ht.le) ht.le).symm
    _ = x ^ (-τ) := by rw [div_mul_cancel₀ _ ht.ne']

private lemma lintegral_pi_Ioc_eq_top {w₀ c s : ℝ} (hw₀ : 0 < w₀) (hc : 0 < c) (hs : -1 ≤ s)
    {k : ℕ} (i₀ : Fin k) {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_ge : ∀ t, w₀ < t → w₀ ≤ b t)
    {IZ : (Fin k → ℝ) → ℝ≥0∞}
    (hlow : ∀ w : Fin k → ℝ, w₀ < w i₀ →
      (∀ j : {j : Fin k // j ≠ i₀}, w j.1 ∈ Set.Ioc (b (w i₀)) (2 * b (w i₀))) →
      ENNReal.ofReal (c * (b (w i₀)) ^ (-((k - 1 : ℕ) : ℝ)) * (w i₀) ^ s) ≤ IZ w) :
    ∫⁻ w, IZ w ∂(Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi w₀)) = ⊤ := by
  let J := {j : Fin k // j ≠ i₀}
  let a : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (c * (b t) ^ (-((k - 1 : ℕ) : ℝ)) * t ^ s)
  let g : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ (Set.Ioc (b t) (2 * b t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
  have hle : ∀ w : Fin k → ℝ,
      (Set.Ioi w₀).indicator (fun t ↦ a t * ∏ j : J, g t (w j.1)) (w i₀) ≤ IZ w := fun w ↦ by
    by_cases hw1 : w₀ < w i₀
    · by_cases hw2 : ∀ j : J, w j.1 ∈ Set.Ioc (b (w i₀)) (2 * b (w i₀))
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hw1),
          Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hw2 j) _, mul_one]
        exact hlow w hw1 hw2
      · push Not at hw2; obtain ⟨j₀, hj₀⟩ := hw2
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hw1),
          Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _), mul_zero]
        exact zero_le
    · rw [Set.indicator_of_notMem hw1]; exact zero_le
  have hg_meas : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g =
        {p : ℝ × ℝ | b p.1 < p.2 ∧ p.2 ≤ 2 * b p.1}.indicator (fun _ ↦ 1) := by
      ext ⟨t, x⟩; by_cases h : b t < x ∧ x ≤ 2 * b t <;> simp [Function.uncurry, g, Set.mem_Ioc, h]
    rw [heq]; exact measurable_const.indicator ((measurableSet_lt (hb_meas.comp measurable_fst)
      measurable_snd).inter (measurableSet_le measurable_snd
        (measurable_const.mul (hb_meas.comp measurable_fst))))
  refine top_unique <| le_trans ?_ (lintegral_mono hle)
  rw [lintegral_splitAt_indicator_prod i₀ a
    (((measurable_const.mul (hb_meas.pow_const _)).mul
      (measurable_id.pow_const s)).ennreal_ofReal) g hg_meas]
  have hcongr : ∀ t ∈ Set.Ioi w₀, a t * (∫⁻ x in Set.Ioi w₀, g t x) ^ (k - 1) =
      ENNReal.ofReal c * ENNReal.ofReal (t ^ s) := fun t ht ↦ by
    have hbt_ge : w₀ ≤ b t := hb_ge t ht
    have hbt_pos : 0 < b t := hw₀.trans_le hbt_ge
    have h1D : (∫⁻ x in Set.Ioi w₀, g t x) = ENNReal.ofReal (b t) := by
      dsimp only [g]
      rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr fun x (hx : x ∈ Set.Ioc (b t) (2 * b t)) ↦ hbt_ge.trans_lt hx.1,
        Real.volume_Ioc]
      ring_nf
    dsimp only [a]; rw [h1D, ← ENNReal.ofReal_pow hbt_pos.le, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hbt_pos.le _))
        (Real.rpow_nonneg (hw₀.trans ht).le s)), ← Real.rpow_natCast (b t) (k - 1)]
    have hcancel : c * (b t) ^ (-((k - 1 : ℕ) : ℝ)) * t ^ s * (b t) ^ ((k - 1 : ℕ) : ℝ) =
        c * t ^ s := by
      calc c * (b t) ^ (-((k - 1 : ℕ) : ℝ)) * t ^ s * (b t) ^ ((k - 1 : ℕ) : ℝ)
          = c * ((b t) ^ (-((k - 1 : ℕ) : ℝ)) * (b t) ^ ((k - 1 : ℕ) : ℝ)) * t ^ s := by ring
        _ = c * t ^ s := by rw [← Real.rpow_add hbt_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hcancel, ENNReal.ofReal_mul hc.le]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul _ (show Measurable fun a : ℝ ↦ ENNReal.ofReal (a ^ s) from
      (measurable_id.pow_const s).ennreal_ofReal),
    lintegral_Ioi_rpow_eq_top_of_ge hw₀ hs, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

/-- Sharpness of Lemma 5(ii): whenever $d > 0$, $w_0 > 0$, $\tau < 3$, $\gamma \ge 0$, and
$k \ge 2 / (3 - \tau)$, the geometric clique integral diverges (`girgJGLintegral = ⊤`). -/
theorem girgJGLintegral_eq_top_of_ge {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₃ : τ < 3) (hγ : 0 ≤ γ) {k : ℕ} (hk : 2 / (3 - τ) ≤ (k : ℝ)) :
    girgJGLintegral d w₀ τ γ k = ⊤ := by
  have h3τ : 0 < 3 - τ := by linarith
  have hk_pos : 0 < k := Nat.cast_pos.mp ((div_pos zero_lt_two h3τ).trans_le hk)
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let J := {j : Fin k // j ≠ i₀}
  set c_τ : ℝ := min 1 (2 ^ (-τ))
  have hc_pos : 0 < c_τ ^ (k - 1) :=
    pow_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)) (k - 1)
  have hs : -1 ≤ (k : ℝ) * (3 - τ) - 3 := by linarith [(div_le_iff₀ h3τ).mp hk]
  rw [girgJGLintegral_def, girgGMeasure_def,
    lintegral_prod _ (measurable_girgGIntegrand d τ γ k).ennreal_ofReal.aemeasurable]
  refine lintegral_pi_Ioc_eq_top hw₀ hc_pos hs i₀ measurable_id (fun _ ht ↦ ht.le) ?_
  intro w hw_i₀ hw_J
  have ht_pos : 0 < w i₀ := hw₀.trans hw_i₀
  have hw_ge : ∀ j : Fin k, w i₀ ≤ w j := fun j ↦
    if hj : j = i₀ then hj ▸ le_rfl else (hw_J ⟨j, hj⟩).1.le
  have hprod_ge : c_τ ^ (k - 1) * (w i₀) ^ (-((k - 1 : ℕ) : ℝ)) *
      (w i₀) ^ ((k : ℝ) * (3 - τ) - 3) ≤
      (∏ i : Fin k, (w i) ^ (-τ)) * ((w i₀) ^ 2) ^ (k - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ (w i) ^ (-τ)) (Finset.mem_univ i₀),
      erase_eq_map_neEmbedding i₀, Finset.prod_map]
    have hJ_ge : ∏ _ : J, c_τ * (w i₀) ^ (-τ) ≤ ∏ j : J, (w (neEmbedding i₀ j)) ^ (-τ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
        rpow_neg_tau_ge_on_Ioc τ ht_pos (hw_J j)
    rw [Finset.prod_const, Finset.card_univ, card_subtype_ne_fin i₀, mul_pow] at hJ_ge
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ_ge (Real.rpow_nonneg ht_pos.le _)) (by positivity))
    rw [← Real.rpow_natCast ((w i₀) ^ (-τ)) (k - 1), ← Real.rpow_mul ht_pos.le,
      ← pow_mul (w i₀) 2 (k - 1), ← Real.rpow_natCast (w i₀) (2 * (k - 1)),
      Nat.cast_mul, Nat.cast_two]
    have hexp : -((k - 1 : ℕ) : ℝ) + ((k : ℝ) * (3 - τ) - 3) =
        -τ + (-τ * ((k - 1 : ℕ) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
    calc c_τ ^ (k - 1) * (w i₀) ^ (-((k - 1 : ℕ) : ℝ)) * (w i₀) ^ ((k : ℝ) * (3 - τ) - 3)
        = c_τ ^ (k - 1) * ((w i₀) ^ (-((k - 1 : ℕ) : ℝ)) *
            (w i₀) ^ ((k : ℝ) * (3 - τ) - 3)) := by ring
      _ = c_τ ^ (k - 1) * (w i₀) ^ (-τ + (-τ * ((k - 1 : ℕ) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_add ht_pos, hexp]
      _ = (w i₀) ^ (-τ) * (c_τ ^ (k - 1) * (w i₀) ^ (-τ * ((k - 1 : ℕ) : ℝ))) *
            (w i₀) ^ (2 * ((k - 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_add ht_pos, Real.rpow_add ht_pos]; ring
  refine (ENNReal.ofReal_le_ofReal hprod_ge).trans
    (lintegral_posBox_le hd (sq_nonneg (w i₀)) (fun i ↦ ht_pos.le.trans (hw_ge i)) fun z hz ↦ ?_)
  have hconn : (∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ 1 (w p.1) (w p.2) ‖girgGExtendPos z p.1 - girgGExtendPos z p.2‖) = 1 :=
    Finset.prod_eq_one fun p _ ↦ girgConnProb_eq_one_on_posBox hd hγ (sq_pos_of_pos ht_pos)
      (ht_pos.le.trans (hw_ge p.1)) (ht_pos.le.trans (hw_ge p.2))
      (by nlinarith [hw_ge p.1, hw_ge p.2]) hz p.1 p.2
  rw [girgGIntegrand_def]; dsimp only; rw [hconn, mul_one]

/-! ### 3. Discrepancy 3: Printed-Typo Divergence -/

/-- Literal printed integrand of Eq. `\eqref{eq:JG}` with numerator $w_1 w_j$ instead of $w_i w_j$.
-/
def girgGTypoIntegrand (d : ℕ) (τ γ : ℝ) (k : ℕ) (wz : (Fin k → ℝ) × GirgGPosSpace d k) : ℝ :=
  if hk : 0 < k then (∏ i : Fin k, (wz.1 i) ^ (-τ)) * ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ 1 (wz.1 ⟨0, hk⟩) (wz.1 p.2)
      ‖girgGExtendPos wz.2 p.1 - girgGExtendPos wz.2 p.2‖
  else 0

/-- Definitional unfolding of `girgGTypoIntegrand`. -/
theorem girgGTypoIntegrand_def (d : ℕ) (τ γ : ℝ) (k : ℕ)
    (wz : (Fin k → ℝ) × GirgGPosSpace d k) :
    girgGTypoIntegrand d τ γ k wz = if hk : 0 < k then (∏ i : Fin k, (wz.1 i) ^ (-τ)) *
      ∏ p ∈ girgOffDiagPairs k, girgConnProb d γ 1 (wz.1 ⟨0, hk⟩) (wz.1 p.2)
        ‖girgGExtendPos wz.2 p.1 - girgGExtendPos wz.2 p.2‖ else 0 := by rfl

/-- Extended nonnegative Lebesgue integral of the literal printed $w_1 w_j$ formula. -/
def girgJGTypoLintegral (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ wz, ENNReal.ofReal (girgGTypoIntegrand d τ γ k wz) ∂girgGMeasure d w₀ k

/-- Definitional unfolding of `girgJGTypoLintegral`. -/
theorem girgJGTypoLintegral_def (d : ℕ) (w₀ τ γ : ℝ) (k : ℕ) :
    girgJGTypoLintegral d w₀ τ γ k =
      ∫⁻ wz, ENNReal.ofReal (girgGTypoIntegrand d τ γ k wz) ∂girgGMeasure d w₀ k := by rfl

/-- For every $d > 0$, $w_0 > 0$, $\tau < 3$, $\gamma > 0$, and $k \ge 3$, the literal $w_1 w_j$
printed formula in Eq. `\eqref{eq:JG}` diverges to $\infty$. -/
theorem girgJGTypoLintegral_eq_top {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₃ : τ < 3) (hγ : 0 < γ) {k : ℕ} (hk₃ : 3 ≤ k) :
    girgJGTypoLintegral d w₀ τ γ k = ⊤ := by
  have hk_pos : 0 < k := by omega
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let J := {j : Fin k // j ≠ i₀}
  have hmeas_typo : Measurable (girgGTypoIntegrand d τ γ k) := by
    have hEq : girgGTypoIntegrand d τ γ k = fun wz ↦ (∏ i : Fin k, (wz.1 i) ^ (-τ)) *
        ∏ p ∈ girgOffDiagPairs k, girgConnProb d γ 1 (wz.1 i₀) (wz.1 p.2)
          ‖girgGExtendPos wz.2 p.1 - girgGExtendPos wz.2 p.2‖ := by
      ext wz; simp [girgGTypoIntegrand_def, hk_pos, i₀]
    exact hEq ▸ measurable_girgPairIntegrand d τ γ fun _ ↦ i₀
  set c_τ : ℝ := min 1 (2 ^ (-τ))
  set c : ℝ := (c_τ * w₀ ^ (-τ) * w₀ ^ 2) ^ (k - 1)
  have hc_pos : 0 < c := pow_pos (mul_pos (mul_pos
    (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
    (Real.rpow_pos_of_pos hw₀ _)) (sq_pos_of_pos hw₀)) (k - 1)
  have hs : -1 ≤ ((k - 1 : ℕ) : ℝ) - τ := by
    have hk2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
    linarith
  rw [girgJGTypoLintegral_def, girgGMeasure_def,
    lintegral_prod _ hmeas_typo.ennreal_ofReal.aemeasurable]
  refine lintegral_pi_Ioc_eq_top hw₀ hc_pos hs i₀ measurable_const (fun _ _ ↦ le_rfl) ?_
  intro w hw_i₀ hw_J
  have ht_pos : 0 < w i₀ := hw₀.trans hw_i₀
  have hprod_ge : c * w₀ ^ (-((k - 1 : ℕ) : ℝ)) * (w i₀) ^ (((k - 1 : ℕ) : ℝ) - τ) ≤
      (∏ i : Fin k, (w i) ^ (-τ)) * (w i₀ * w₀) ^ (k - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ (w i) ^ (-τ)) (Finset.mem_univ i₀),
      erase_eq_map_neEmbedding i₀, Finset.prod_map]
    have hJ_ge : ∏ _ : J, c_τ * w₀ ^ (-τ) ≤ ∏ j : J, (w (neEmbedding i₀ j)) ^ (-τ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
        rpow_neg_tau_ge_on_Ioc τ hw₀ (hw_J j)
    rw [Finset.prod_const, Finset.card_univ, card_subtype_ne_fin i₀] at hJ_ge
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ_ge (Real.rpow_nonneg ht_pos.le _)) (by positivity))
    have hw0_cancel : (w₀ ^ 2) ^ (k - 1) * w₀ ^ (-((k - 1 : ℕ) : ℝ)) = w₀ ^ (k - 1) := by
      rw [pow_right_comm w₀ 2 (k - 1), sq (w₀ ^ (k - 1)), ← Real.rpow_natCast w₀ (k - 1),
        mul_assoc, ← Real.rpow_add hw₀, add_neg_cancel, Real.rpow_zero, mul_one]
    calc c * w₀ ^ (-((k - 1 : ℕ) : ℝ)) * (w i₀) ^ (((k - 1 : ℕ) : ℝ) - τ)
        = (c_τ * w₀ ^ (-τ)) ^ (k - 1) * ((w₀ ^ 2) ^ (k - 1) * w₀ ^ (-((k - 1 : ℕ) : ℝ))) *
            ((w i₀) ^ (-τ) * (w i₀) ^ ((k - 1 : ℕ) : ℝ)) := by
          dsimp only [c]; rw [mul_pow, ← Real.rpow_add ht_pos]; ring_nf
      _ = (w i₀) ^ (-τ) * (c_τ * w₀ ^ (-τ)) ^ (k - 1) * (w i₀ * w₀) ^ (k - 1) := by
          rw [hw0_cancel, Real.rpow_natCast (w i₀) (k - 1), mul_pow]; ring
  have hw_nn : ∀ i : Fin k, 0 ≤ w i := fun i ↦
    if hi : i = i₀ then hi ▸ ht_pos.le else (hw₀.trans (hw_J ⟨i, hi⟩).1).le
  refine (ENNReal.ofReal_le_ofReal hprod_ge).trans
    (lintegral_posBox_le hd (mul_nonneg ht_pos.le hw₀.le) hw_nn fun z hz ↦ ?_)
  have hconn : (∏ p ∈ girgOffDiagPairs k,
      girgConnProb d γ 1 (w i₀) (w p.2) ‖girgGExtendPos z p.1 - girgGExtendPos z p.2‖) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      have hp_ne : p.2 ≠ i₀ := fun hEq ↦ (mem_girgOffDiagPairs.mp hp).not_ge
        (by simp [hEq, i₀, Fin.le_iff_val_le_val])
      have hwp2 : w₀ < w p.2 := (hw_J ⟨p.2, hp_ne⟩).1
      exact girgConnProb_eq_one_on_posBox hd hγ.le (mul_pos ht_pos hw₀) ht_pos.le
        (hw₀.trans hwp2).le (mul_le_mul_of_nonneg_left hwp2.le ht_pos.le) hz p.1 p.2
  simp only [girgGTypoIntegrand_def, hk_pos, ↓reduceDIte]
  change (∏ i : Fin k, (w i) ^ (-τ)) * (∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ 1 (w i₀) (w p.2) ‖girgGExtendPos z p.1 - girgGExtendPos z p.2‖) = _
  rw [hconn, mul_one]

end Papers.arxiv_2106_01875

end

end
