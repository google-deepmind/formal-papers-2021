module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "Non-commutative graphs based on finite-infinite system couplings: quantum error correction
   for a qubit coupled to a coherent field", arXiv:2104.11937 (v1),
   https://arxiv.org/abs/2104.11937, DOI: https://doi.org/10.1103/PhysRevA.103.042407. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Gazeau–Klauder Coherent States and Resolution of the Identity

Constructs Gazeau–Klauder coherent states on a complex Hilbert space `H` for a positive integrable
weight `ρ` on `(0, R)`, a Hilbert basis `b : HilbertBasis ℕ ℂ H`, and a strictly increasing real
spectrum `h : ℕ → ℝ` (Gazeau and Klauder, *J. Phys. A* 32, 1999, 123–132), using standard Lean
axioms.. Errata: None.
-/

public section
noncomputable section
open Filter MeasureTheory TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace Interval Topology lp
namespace InnerProductSpace
universe u v

/-! ### Power Moments and Root Limit -/

section Moments
/-- The `k`-th power moment `∫ x in Set.Ioo 0 R, ρ x * x ^ k` on `(0, R)`. -/
def gazeauKlauderMoment (ρ : ℝ → ℝ) (R : ℝ) (k : ℕ) : ℝ := ∫ x in Set.Ioo 0 R, ρ x * x ^ k
/-- Definitional formula for `gazeauKlauderMoment`. -/
theorem gazeauKlauderMoment_def (ρ : ℝ → ℝ) (R : ℝ) (k : ℕ) :
    gazeauKlauderMoment ρ R k = ∫ x in Set.Ioo 0 R, ρ x * x ^ k := (rfl)
/-- Every power moment integrand `x ↦ ρ x * x ^ k` is integrable on `(0, R)`. -/
theorem integrableOn_gazeauKlauderMoment {ρ : ℝ → ℝ} {R : ℝ}
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (k : ℕ) :
    IntegrableOn (fun x ↦ ρ x * x ^ k) (Set.Ioo 0 R) volume :=
  (hρ_int.norm.const_mul (R ^ k)).mono'
    (hρ_int.aestronglyMeasurable.mul (continuous_pow k).aestronglyMeasurable) <|
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le k), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le k) (abs_nonneg _)
private lemma setIntegral_Ioo_pos_of_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntegrableOn f (Set.Ioo a b) volume) (hf_pos : ∀ x ∈ Set.Ioo a b, 0 < f x) :
    0 < ∫ x in Set.Ioo a b, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hf_pos x hx).le) hf_int,
    show Function.support f ∩ Set.Ioo a b = Set.Ioo a b from
      Set.inter_eq_right.mpr fun x hx ↦ (hf_pos x hx).ne', Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
/-- Every Gazeau–Klauder moment is strictly positive when `0 < R` and `ρ > 0` on `(0, R)`. -/
theorem gazeauKlauderMoment_pos {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ x ∈ Set.Ioo 0 R, 0 < ρ x)
    (k : ℕ) : 0 < gazeauKlauderMoment ρ R k :=
  setIntegral_Ioo_pos_of_pos hR (integrableOn_gazeauKlauderMoment hρ_int k)
    fun x hx ↦ mul_pos (hρ_pos x hx) (pow_pos hx.1 k)
/-- Upper bound `c_k ≤ M * R^k` where `M = ∫ x in Set.Ioo 0 R, ρ x`. -/
theorem gazeauKlauderMoment_le {ρ : ℝ → ℝ} {R : ℝ} (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ x ∈ Set.Ioo 0 R, 0 < ρ x) (k : ℕ) :
    gazeauKlauderMoment ρ R k ≤ (∫ x in Set.Ioo 0 R, ρ x) * R ^ k := by
  rw [gazeauKlauderMoment_def, ← integral_mul_const]
  exact setIntegral_mono_on (integrableOn_gazeauKlauderMoment hρ_int k) (hρ_int.mul_const _)
    measurableSet_Ioo fun x hx ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le k) (hρ_pos x hx).le
/-- Upper bound in terms of the zero-th moment `c_k ≤ c_0 * R^k`. -/
theorem gazeauKlauderMoment_le_zero_mul_pow {ρ : ℝ → ℝ} {R : ℝ}
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ x ∈ Set.Ioo 0 R, 0 < ρ x)
    (k : ℕ) : gazeauKlauderMoment ρ R k ≤ gazeauKlauderMoment ρ R 0 * R ^ k := by
  simpa [gazeauKlauderMoment_def] using gazeauKlauderMoment_le hρ_int hρ_pos k
private lemma integral_Ioo_sub_pos {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ x ∈ Set.Ioo 0 R, 0 < ρ x) :
    0 < ∫ x in Set.Ioo r R, ρ x :=
  have hsub := Set.Ioo_subset_Ioo_left (b := R) hr0
  setIntegral_Ioo_pos_of_pos hrR (hρ_int.mono_set hsub) fun x hx ↦ hρ_pos x (hsub hx)
private lemma mid_bounds {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    r < (r + R) / 2 ∧ (r + R) / 2 < R ∧ 0 < (r + R) / 2 := ⟨by linarith, by linarith, by linarith⟩
/-- Lower bound `r^k * M_r ≤ c_k` for `0 ≤ r`, where `M_r = ∫ x in Set.Ioo r R, ρ x`. -/
theorem le_gazeauKlauderMoment {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ x ∈ Set.Ioo 0 R, 0 < ρ x)
    (k : ℕ) : r ^ k * (∫ x in Set.Ioo r R, ρ x) ≤ gazeauKlauderMoment ρ R k := by
  have hsub := Set.Ioo_subset_Ioo_left (b := R) hr0
  rw [gazeauKlauderMoment_def, mul_comm, ← integral_mul_const]
  exact (setIntegral_mono_on ((hρ_int.mono_set hsub).mul_const _)
    ((integrableOn_gazeauKlauderMoment hρ_int k).mono_set hsub) measurableSet_Ioo fun x hx ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hx.1.le k) (hρ_pos x (hsub hx)).le).trans
    (setIntegral_mono_set (integrableOn_gazeauKlauderMoment hρ_int k)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        mul_nonneg (hρ_pos x hx).le (pow_nonneg hx.1.le k))
      (Eventually.of_forall fun _ hx ↦ hsub hx))

/-- The `k`-th root limit of the moments equals `R`: `c_k ^ (1 / k) → R` as `k → ∞`. -/
theorem tendsto_gazeauKlauderMoment_root {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ x ∈ Set.Ioo 0 R, 0 < ρ x) :
    Tendsto (fun k : ℕ ↦ (gazeauKlauderMoment ρ R k) ^ (1 / (k : ℝ))) atTop (𝓝 R) := by
  have hM0 := setIntegral_Ioo_pos_of_pos hR hρ_int hρ_pos
  have hrpow {c : ℝ} (hc : 0 < c) : Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, one_div] using ((continuousAt_const (y := c)).rpow
      continuousAt_id (Or.inl hc.ne')).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r, hr0, hrR, hr_eps⟩ : ∃ r, 0 < r ∧ r < R ∧ R - ε < r := ⟨max (R / 2) (R - ε / 2),
    lt_max_of_lt_left (half_pos hR), max_lt (half_lt_self hR) (sub_lt_self R (half_pos hε)),
    by linarith [le_max_right (R / 2) (R - ε / 2)]⟩
  have hMr := integral_Ioo_sub_pos hr0.le hrR hρ_int hρ_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <| (by simpa using (hrpow hM0).mul_const R :
    Tendsto (fun k : ℕ ↦ (∫ x in Set.Ioo 0 R, ρ x) ^ (1 / (k : ℝ)) * R) atTop (𝓝 R)).eventually
    (gt_mem_nhds (lt_add_of_pos_right R hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <| (by simpa using tendsto_const_nhds.mul (hrpow hMr) :
    Tendsto (fun k : ℕ ↦ r * (∫ x in Set.Ioo r R, ρ x) ^ (1 / (k : ℝ))) atTop (𝓝 r)).eventually
    (lt_mem_nhds hr_eps)
  refine ⟨max 1 (max N₁ N₂), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hk)
  have hpow {a : ℝ} (ha : 0 ≤ a) : (a ^ k) ^ (1 / (k : ℝ)) = a := by
    rw [← Real.rpow_natCast a k, ← Real.rpow_mul ha, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  have hck_up := (Real.rpow_le_rpow (gazeauKlauderMoment_pos hR hρ_int hρ_pos k).le
    (gazeauKlauderMoment_le hρ_int hρ_pos k) (z := 1 / (k : ℝ)) (by positivity)).trans_eq
    (by rw [Real.mul_rpow hM0.le (pow_nonneg hR.le k), hpow hR.le])
  have hck_lo := (by rw [Real.mul_rpow (pow_nonneg hr0.le k) hMr.le, hpow hr0.le] :
    r * (∫ x in Set.Ioo r R, ρ x) ^ (1 / (k : ℝ)) = (r ^ k * ∫ x in Set.Ioo r R, ρ x) ^
      (1 / (k : ℝ))).trans_le (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr0.le k) hMr.le)
        (le_gazeauKlauderMoment hr0.le hρ_int hρ_pos k) (by positivity))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hN₁ k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)),
    hN₂ k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))]
end Moments

/-! ### Normalization Series and Radial Weight -/

section Normalization
/-- Squared normalization series `N(x)^2 = ∑' k, x^k / c_k`. -/
def gazeauKlauderNormSq (ρ : ℝ → ℝ) (R x : ℝ) : ℝ := ∑' k : ℕ, x ^ k / gazeauKlauderMoment ρ R k
/-- Definitional formula for `gazeauKlauderNormSq`. -/
theorem gazeauKlauderNormSq_def (ρ : ℝ → ℝ) (R x : ℝ) :
    gazeauKlauderNormSq ρ R x = ∑' k : ℕ, x ^ k / gazeauKlauderMoment ρ R k := (rfl)
/-- Normalization factor `N(x) = √(N(x)^2)`. -/
def gazeauKlauderNorm (ρ : ℝ → ℝ) (R x : ℝ) : ℝ := Real.sqrt (gazeauKlauderNormSq ρ R x)
/-- Definitional formula for `gazeauKlauderNorm`. -/
theorem gazeauKlauderNorm_def (ρ : ℝ → ℝ) (R x : ℝ) :
    gazeauKlauderNorm ρ R x = Real.sqrt (gazeauKlauderNormSq ρ R x) := (rfl)
/-- Radial measure density `τ(x) = N(x)^2 * ρ(x)`. -/
def gazeauKlauderTau (ρ : ℝ → ℝ) (R x : ℝ) : ℝ := gazeauKlauderNormSq ρ R x * ρ x
/-- Definitional formula for `gazeauKlauderTau`. -/
theorem gazeauKlauderTau_def (ρ : ℝ → ℝ) (R x : ℝ) :
    gazeauKlauderTau ρ R x = gazeauKlauderNormSq ρ R x * ρ x := (rfl)
private lemma gazeauKlauderNormSq_term_le {ρ : ℝ → ℝ} {R r r' x : ℝ} (hr0 : 0 ≤ r)
    (hrr' : r < r') (hr'R : r' < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Icc 0 r) (k : ℕ) :
    x ^ k / gazeauKlauderMoment ρ R k ≤ (∫ t in Set.Ioo r' R, ρ t)⁻¹ * (r / r') ^ k := by
  have hden : 0 < r' ^ k * ∫ t in Set.Ioo r' R, ρ t := mul_pos (pow_pos (hr0.trans_lt hrr') k)
    (integral_Ioo_sub_pos (hr0.trans_lt hrr').le hr'R hρ_int hρ_pos)
  exact ((div_le_div_of_nonneg_left (pow_nonneg hx.1 k) hden
    (le_gazeauKlauderMoment (hr0.trans_lt hrr').le hρ_int hρ_pos k)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 k) hden.le)).trans_eq
    (by rw [div_pow]; ring)
private lemma summable_normSq_majorant (ρ : ℝ → ℝ) (R : ℝ) {r r' : ℝ} (hr0 : 0 ≤ r)
    (hrr' : r < r') : Summable fun k : ℕ ↦ (∫ t in Set.Ioo r' R, ρ t)⁻¹ * (r / r') ^ k :=
  (summable_geometric_of_lt_one (div_nonneg hr0 (hr0.trans_lt hrr').le)
    ((div_lt_one (hr0.trans_lt hrr')).mpr hrr')).mul_left _
/-- Summability of the normalization series for `x ∈ [0, R)`. -/
theorem summable_gazeauKlauderNormSq {ρ : ℝ → ℝ} {R x : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (hx : x ∈ Set.Ico 0 R) : Summable fun k : ℕ ↦ x ^ k / gazeauKlauderMoment ρ R k :=
  have ⟨hxr', hr'R, _⟩ := mid_bounds hx.1 hx.2
  Summable.of_nonneg_of_le (fun k ↦ div_nonneg (pow_nonneg hx.1 k)
      (gazeauKlauderMoment_pos hR hρ_int hρ_pos k).le)
    (gazeauKlauderNormSq_term_le hx.1 hxr' hr'R hρ_int hρ_pos ⟨hx.1, le_rfl⟩)
    (summable_normSq_majorant ρ R hx.1 hxr')
/-- Lower bound `c_0⁻¹ ≤ N(x)^2` for `x ∈ [0, R)`. -/
theorem gazeauKlauderNormSq_inv_moment_zero_le {ρ : ℝ → ℝ} {R x : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (hx : x ∈ Set.Ico 0 R) : (gazeauKlauderMoment ρ R 0)⁻¹ ≤ gazeauKlauderNormSq ρ R x := by
  simpa [gazeauKlauderNormSq_def] using (summable_gazeauKlauderNormSq hR hρ_int hρ_pos hx).le_tsum 0
    fun k _ ↦ div_nonneg (pow_nonneg hx.1 k) (gazeauKlauderMoment_pos hR hρ_int hρ_pos k).le
/-- Strict positivity of `N(x)^2` on `[0, R)`. -/
theorem gazeauKlauderNormSq_pos {ρ : ℝ → ℝ} {R x : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (hx : x ∈ Set.Ico 0 R) : 0 < gazeauKlauderNormSq ρ R x :=
  (inv_pos.mpr (gazeauKlauderMoment_pos hR hρ_int hρ_pos 0)).trans_le
    (gazeauKlauderNormSq_inv_moment_zero_le hR hρ_int hρ_pos hx)
/-- Strict positivity of `N(x)` on `[0, R)`. -/
theorem gazeauKlauderNorm_pos {ρ : ℝ → ℝ} {R x : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (hx : x ∈ Set.Ico 0 R) : 0 < gazeauKlauderNorm ρ R x :=
  Real.sqrt_pos.mpr (gazeauKlauderNormSq_pos hR hρ_int hρ_pos hx)
/-- Identity `N(x)^2 = gazeauKlauderNormSq ρ R x` on `[0, R)`. -/
theorem gazeauKlauderNorm_sq {ρ : ℝ → ℝ} {R x : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (hx : x ∈ Set.Ico 0 R) : gazeauKlauderNorm ρ R x ^ 2 = gazeauKlauderNormSq ρ R x :=
  gazeauKlauderNorm_def ρ R x ▸ Real.sq_sqrt (gazeauKlauderNormSq_pos hR hρ_int hρ_pos hx).le
/-- Continuity of `N(x)^2` on `[0, R)`. -/
theorem continuousOn_gazeauKlauderNormSq {ρ : ℝ → ℝ} {R : ℝ}
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    ContinuousOn (gazeauKlauderNormSq ρ R) (Set.Ico 0 R) := continuousOn_of_locally_continuousOn
  fun x hx ↦
    have ⟨hxr, hrR, _⟩ := mid_bounds hx.1 hx.2
    have ⟨hrr', hr'R, _⟩ := mid_bounds (hx.1.trans hxr.le) hrR
    have hcont : ContinuousOn (gazeauKlauderNormSq ρ R) (Set.Icc 0 ((x + R) / 2)) :=
      continuousOn_tsum (s := Set.Icc 0 ((x + R) / 2)) (fun k ↦ ((continuous_pow k).div_const
        _).continuousOn) (summable_normSq_majorant ρ R (hx.1.trans hxr.le) hrr') fun k y hy ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hy.1 k)
            (gazeauKlauderMoment_pos (hx.1.trans_lt hx.2) hρ_int hρ_pos k).le)]
          exact gazeauKlauderNormSq_term_le (hx.1.trans hxr.le) hrr' hr'R hρ_int hρ_pos hy k
    ⟨Set.Iio ((x + R) / 2), isOpen_Iio, hxr, hcont.mono fun _ hy ↦ ⟨hy.1.1, hy.2.le⟩⟩
/-- Continuity of `N(x)` on `[0, R)`. -/
theorem continuousOn_gazeauKlauderNorm {ρ : ℝ → ℝ} {R : ℝ}
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    ContinuousOn (gazeauKlauderNorm ρ R) (Set.Ico 0 R) :=
  (continuousOn_gazeauKlauderNormSq hρ_int hρ_pos).sqrt.congr fun x _ ↦ gazeauKlauderNorm_def ρ R x
private lemma gazeauKlauderNormSq_le_Icc {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc 0 r, gazeauKlauderNormSq ρ R x ≤ C :=
  have ⟨hrr', hr'R, hr'0⟩ := mid_bounds hr0 hrR
  ⟨_, tsum_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr
    (integral_Ioo_sub_pos hr'0.le hr'R hρ_int hρ_pos).le) (pow_nonneg (by positivity) _),
    fun x hx ↦ gazeauKlauderNormSq_def ρ R x ▸ (summable_gazeauKlauderNormSq (hr0.trans_lt hrR)
      hρ_int hρ_pos ⟨hx.1, hx.2.trans_lt hrR⟩).tsum_le_tsum
      (fun k ↦ gazeauKlauderNormSq_term_le hr0 hrr' hr'R hρ_int hρ_pos hx k)
      (summable_normSq_majorant ρ R hr0 hrr')⟩
/-- Integrability of the radial density `τ(x) = N(x)^2 * ρ(x)` on `(0, r)` for `r < R`. -/
theorem integrableOn_gazeauKlauderTau {ρ : ℝ → ℝ} {R r : ℝ} (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    IntegrableOn (gazeauKlauderTau ρ R) (Set.Ioo 0 r) volume := by
  by_cases hr0 : r ≤ 0; · rw [Set.Ioo_eq_empty (not_lt.mpr hr0)]; exact integrableOn_empty
  have hr0' : 0 < r := lt_of_not_ge hr0
  obtain ⟨C, _, hC⟩ := gazeauKlauderNormSq_le_Icc hr0'.le hrR hρ_int hρ_pos
  have hsub : Set.Ioo 0 r ⊆ Set.Ioo 0 R := Set.Ioo_subset_Ioo_right hrR.le
  refine ((hρ_int.mono_set hsub).const_mul C).mono' ((((continuousOn_gazeauKlauderNormSq hρ_int
    hρ_pos).mono (Set.Ioo_subset_Ico_self.trans (Set.Ico_subset_Ico_right hrR.le))
    ).aestronglyMeasurable measurableSet_Ioo).mul (hρ_int.mono_set hsub).aestronglyMeasurable) <|
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
  have hNnn := (gazeauKlauderNormSq_pos (hr0'.trans hrR) hρ_int hρ_pos ⟨hx.1.le, hx.2.trans hrR⟩).le
  rw [gazeauKlauderTau_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hNnn,
    abs_of_nonneg (hρ_pos x (hsub hx)).le]
  exact mul_le_mul_of_nonneg_right (hC x ⟨hx.1.le, hx.2.le⟩) (hρ_pos x (hsub hx)).le
end Normalization

/-! ### Coherent State Vectors and Projections -/

section Vectors
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `k`-th orthogonal summand of the Gazeau–Klauder coherent state `|x, y⟩`. -/
def gazeauKlauderVecTerm (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R x y : ℝ)
    (k : ℕ) : H :=
  ((((gazeauKlauderNorm ρ R x)⁻¹ * Real.sqrt (x ^ k / gazeauKlauderMoment ρ R k) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (h k : ℂ) * (y : ℂ))) • b k
/-- Definitional formula for `gazeauKlauderVecTerm`. -/
theorem gazeauKlauderVecTerm_def (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y : ℝ) (k : ℕ) : gazeauKlauderVecTerm b h ρ R x y k =
      ((((gazeauKlauderNorm ρ R x)⁻¹ * Real.sqrt (x ^ k / gazeauKlauderMoment ρ R k) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (h k : ℂ) * (y : ℂ))) • b k := (rfl)
/-- The Gazeau–Klauder coherent state vector `|x, y⟩` in `H`. -/
def gazeauKlauderVec (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R x y : ℝ) : H :=
  ∑' k : ℕ, gazeauKlauderVecTerm b h ρ R x y k
/-- Definitional formula for `gazeauKlauderVec`. -/
theorem gazeauKlauderVec_def (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R x y : ℝ) :
    gazeauKlauderVec b h ρ R x y = ∑' k : ℕ, gazeauKlauderVecTerm b h ρ R x y k := (rfl)

private lemma norm_exp_neg_I_mul (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) = ((-(a * b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_gazeauKlauderVecTerm_sq {b : HilbertBasis ℕ ℂ H} {h : ℕ → ℝ} {ρ : ℝ → ℝ}
    {R x y : ℝ} (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) (k : ℕ) :
    ‖gazeauKlauderVecTerm b h ρ R x y k‖ ^ 2 =
      (gazeauKlauderNormSq ρ R x)⁻¹ * (x ^ k / gazeauKlauderMoment ρ R k) := by
  rw [gazeauKlauderVecTerm_def, norm_smul, b.orthonormal.1 k, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr
      (gazeauKlauderNorm_pos hR hρ_int hρ_pos hx).le) (Real.sqrt_nonneg _)),
    norm_exp_neg_I_mul, mul_one, mul_pow, inv_pow, gazeauKlauderNorm_sq hR hρ_int hρ_pos hx,
    Real.sq_sqrt (div_nonneg (pow_nonneg hx.1 k) (gazeauKlauderMoment_pos hR hρ_int hρ_pos k).le)]

variable [CompleteSpace H]

/-- Summability of the orthogonal series defining `gazeauKlauderVec` for `x ∈ [0, R)`. -/
theorem summable_gazeauKlauderVecTerm (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (y : ℝ) (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) :
    Summable (gazeauKlauderVecTerm b h ρ R x y) := by
  let c : ℕ → ℂ := fun k ↦ (((gazeauKlauderNorm ρ R x)⁻¹ *
    Real.sqrt (x ^ k / gazeauKlauderMoment ρ R k) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (h k : ℂ) * (y : ℂ))
  refine (b.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable c).mpr <|
    ((summable_gazeauKlauderNormSq hR hρ_int hρ_pos hx).mul_left
      (gazeauKlauderNormSq ρ R x)⁻¹).congr fun k ↦ ?_
  simpa [gazeauKlauderVecTerm_def, norm_smul, b.orthonormal.1 k, mul_one, c] using
    (norm_gazeauKlauderVecTerm_sq (b := b) (h := h) (y := y) hR hρ_int hρ_pos hx k).symm

/-- Inner product of `b k` with the Gazeau–Klauder coherent state `|x, y⟩`. -/
theorem inner_basis_gazeauKlauderVec (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (y : ℝ) (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) (k : ℕ) :
    ⟪b k, gazeauKlauderVec b h ρ R x y⟫_ℂ =
      (((gazeauKlauderNorm ρ R x)⁻¹ * Real.sqrt (x ^ k / gazeauKlauderMoment ρ R k) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (h k : ℂ) * (y : ℂ)) := by
  have hinner := (innerSL ℂ (b k)).hasSum
    (summable_gazeauKlauderVecTerm b h y hR hρ_int hρ_pos hx).hasSum
  rw [innerSL_apply_apply] at hinner; rw [gazeauKlauderVec_def]
  refine hinner.tsum_eq.symm.trans ((tsum_eq_single k fun j hjk ↦ ?_).trans ?_)
  · simp [gazeauKlauderVecTerm_def, b.orthonormal.inner_eq_zero hjk.symm]
  · simp [gazeauKlauderVecTerm_def, b.orthonormal.1 k]

/-- Every Gazeau–Klauder coherent state `|x, y⟩` (`x ∈ [0, R)`) is a unit vector. -/
@[simp]
theorem norm_gazeauKlauderVec (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (y : ℝ) (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) :
    ‖gazeauKlauderVec b h ρ R x y‖ = 1 := by
  have hsq : ‖gazeauKlauderVec b h ρ R x y‖ ^ 2 = 1 := by
    rw [← b.tsum_norm_sq_inner]
    have hcongr : (fun k ↦ ‖⟪b k, gazeauKlauderVec b h ρ R x y⟫_ℂ‖ ^ 2) =
        fun k ↦ (gazeauKlauderNormSq ρ R x)⁻¹ * (x ^ k / gazeauKlauderMoment ρ R k) := by
      ext k; rw [inner_basis_gazeauKlauderVec b h y hR hρ_int hρ_pos hx k]
      simpa [gazeauKlauderVecTerm_def, norm_smul, b.orthonormal.1 k, mul_one] using
        norm_gazeauKlauderVecTerm_sq (b := b) (h := h) (y := y) hR hρ_int hρ_pos hx k
    rw [hcongr, tsum_mul_left, ← gazeauKlauderNormSq_def,
      inv_mul_cancel₀ (gazeauKlauderNormSq_pos hR hρ_int hρ_pos hx).ne']
  have hnn : 0 ≤ ‖gazeauKlauderVec b h ρ R x y‖ := norm_nonneg _
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

private lemma continuousOn_gazeauKlauderVec_Icc {b : HilbertBasis ℕ ℂ H} {h : ℕ → ℝ}
    {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gazeauKlauderVec b h ρ R p.1 p.2) (Set.Icc 0 r ×ˢ Set.univ) := by
  have hR : 0 < R := hr0.trans_lt hrR; obtain ⟨hrr', hr'R, hr'0⟩ := mid_bounds hr0 hrR
  have hMr' := integral_Ioo_sub_pos hr'0.le hr'R hρ_int hρ_pos
  let q := Real.sqrt (r / ((r + R) / 2))
  let C0 := Real.sqrt (gazeauKlauderMoment ρ R 0) *
    Real.sqrt (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹
  have hu : Summable (fun k : ℕ ↦ C0 * q ^ k) := (summable_geometric_of_lt_one (Real.sqrt_nonneg _)
    (by rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hr'0]; exact hrr')).mul_left C0
  have hterm : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦ gazeauKlauderVecTerm b h ρ R p.1 p.2 k)
      (Set.Icc 0 r ×ˢ Set.univ) := fun k ↦ by
    have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Set.Icc 0 r ×ˢ Set.univ) := continuousOn_fst
    have hN : ContinuousOn (fun p : ℝ × ℝ ↦ (gazeauKlauderNorm ρ R p.1)⁻¹)
        (Set.Icc 0 r ×ˢ Set.univ) :=
      ((continuousOn_gazeauKlauderNorm hρ_int hρ_pos).comp hfst
        fun p hp ↦ ⟨(Set.mem_prod.mp hp).1.1, (Set.mem_prod.mp hp).1.2.trans_lt hrR⟩).inv₀
        fun p hp ↦ (gazeauKlauderNorm_pos hR hρ_int hρ_pos
          ⟨(Set.mem_prod.mp hp).1.1, (Set.mem_prod.mp hp).1.2.trans_lt hrR⟩).ne'
    exact (((Complex.continuous_ofReal.comp_continuousOn (hN.mul (by fun_prop))).mul
      (by fun_prop)).smul continuousOn_const).congr fun p _ ↦ rfl
  refine (continuousOn_tsum hterm hu fun k (p : ℝ × ℝ) hp ↦ ?_).congr fun p _ ↦ rfl
  have hx : p.1 ∈ Set.Ico 0 R := ⟨hp.1.1, hp.1.2.trans_lt hrR⟩
  rw [gazeauKlauderVecTerm_def, norm_smul, b.orthonormal.1 k, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr
      (gazeauKlauderNorm_pos hR hρ_int hρ_pos hx).le) (Real.sqrt_nonneg _)),
    norm_exp_neg_I_mul, mul_one]
  have hNinv : (gazeauKlauderNorm ρ R p.1)⁻¹ ≤ Real.sqrt (gazeauKlauderMoment ρ R 0) := by
    have hs := Real.sqrt_le_sqrt (gazeauKlauderNormSq_inv_moment_zero_le hR hρ_int hρ_pos hx)
    rw [Real.sqrt_inv, ← gazeauKlauderNorm_def] at hs
    exact inv_le_of_inv_le₀ (Real.sqrt_pos.mpr (gazeauKlauderMoment_pos hR hρ_int hρ_pos 0))
      (by simpa [inv_inv] using hs)
  have hrad : Real.sqrt (p.1 ^ k / gazeauKlauderMoment ρ R k) ≤
      Real.sqrt (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹ * q ^ k := by
    refine (Real.sqrt_le_sqrt
      (gazeauKlauderNormSq_term_le hr0 hrr' hr'R hρ_int hρ_pos hp.1 k)).trans_eq ?_
    rw [Real.sqrt_mul (inv_nonneg.mpr hMr'.le),
      ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) k), pow_right_comm,
      Real.sq_sqrt (div_nonneg hr0 hr'0.le)]
  exact (mul_le_mul hNinv hrad (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Continuity of `|x, y⟩` on `[0, R) × ℝ`. -/
theorem continuousOn_gazeauKlauderVec (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R : ℝ} (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gazeauKlauderVec b h ρ R p.1 p.2) (Set.Ico 0 R ×ˢ Set.univ) :=
  continuousOn_of_locally_continuousOn fun p hp ↦
    have ⟨hpr, hrR, _⟩ := mid_bounds hp.1.1 hp.1.2
    ⟨Set.Iio ((p.1 + R) / 2) ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ, ⟨hpr, trivial⟩,
      (continuousOn_gazeauKlauderVec_Icc (hp.1.1.trans hpr.le) hrR hρ_int hρ_pos).mono
        fun _ hq ↦ ⟨⟨hq.1.1.1, hq.2.1.le⟩, trivial⟩⟩
end Vectors

/-! ### Rank-One Coherent State Projections -/

section Projections
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-one projection `P_{x, y} = |x, y⟩⟨x, y|` onto the Gazeau–Klauder state. -/
def gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R x y : ℝ) : H →L[ℂ] H :=
  rankOne ℂ (gazeauKlauderVec b h ρ R x y) (gazeauKlauderVec b h ρ R x y)
/-- Definitional formula for `gazeauKlauderProj`. -/
theorem gazeauKlauderProj_def (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R x y : ℝ) :
    gazeauKlauderProj b h ρ R x y =
      rankOne ℂ (gazeauKlauderVec b h ρ R x y) (gazeauKlauderVec b h ρ R x y) := (rfl)
/-- Evaluation of `gazeauKlauderProj` on a vector `v`. -/
@[simp]
theorem gazeauKlauderProj_apply (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y : ℝ) (v : H) : gazeauKlauderProj b h ρ R x y v =
      ⟪gazeauKlauderVec b h ρ R x y, v⟫_ℂ • gazeauKlauderVec b h ρ R x y := (rfl)

/-- Matrix element identity `⟪ξ, P_{x, y} η⟫_ℂ = ⟪ξ, |x, y⟩⟫_ℂ * ⟪|x, y⟩, η⟫_ℂ`. -/
theorem inner_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y : ℝ) (ξ η : H) : ⟪ξ, gazeauKlauderProj b h ρ R x y η⟫_ℂ =
      ⟪ξ, gazeauKlauderVec b h ρ R x y⟫_ℂ * ⟪gazeauKlauderVec b h ρ R x y, η⟫_ℂ := by
  rw [gazeauKlauderProj_apply, inner_smul_right, mul_comm]

variable [CompleteSpace H]

/-- Every `gazeauKlauderProj` is self-adjoint. -/
theorem isSelfAdjoint_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y : ℝ) : IsSelfAdjoint (gazeauKlauderProj b h ρ R x y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', gazeauKlauderProj_def, adjoint_rankOne]

/-- Every `gazeauKlauderProj` (`x ∈ [0, R)`) is idempotent. -/
theorem isIdempotentElem_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (y : ℝ) (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) :
    IsIdempotentElem (gazeauKlauderProj b h ρ R x y) :=
  gazeauKlauderProj_def b h ρ R x y ▸
    isIdempotentElem_rankOne_self (norm_gazeauKlauderVec b h y hR hρ_int hρ_pos hx)

/-- Every `gazeauKlauderProj` (`x ∈ [0, R)`) is an orthogonal (star) projection. -/
theorem isStarProjection_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (y : ℝ) (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) :
    IsStarProjection (gazeauKlauderProj b h ρ R x y) :=
  gazeauKlauderProj_def b h ρ R x y ▸
    isStarProjection_rankOne_self (norm_gazeauKlauderVec b h y hR hρ_int hρ_pos hx)

/-- Exact operator norm `‖P_{x, y}‖ = 1` for `x ∈ [0, R)`. -/
theorem norm_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (y : ℝ) (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) :
    ‖gazeauKlauderProj b h ρ R x y‖ = 1 := by
  rw [gazeauKlauderProj_def, norm_rankOne, norm_gazeauKlauderVec b h y hR hρ_int hρ_pos hx, mul_one]

/-- Norm contraction bound `‖P_{x, y}‖ ≤ 1` for `x ∈ [0, R)`. -/
theorem norm_gazeauKlauderProj_le_one (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (y : ℝ) (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) :
    ‖gazeauKlauderProj b h ρ R x y‖ ≤ 1 := (norm_gazeauKlauderProj b h y hR hρ_int hρ_pos hx).le

/-- Continuity of `(x, y) ↦ P_{x, y}` on `[0, R) × ℝ`. -/
theorem continuousOn_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R : ℝ} (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gazeauKlauderProj b h ρ R p.1 p.2) (Set.Ico 0 R ×ˢ Set.univ) := by
  have hvec := continuousOn_gazeauKlauderVec b h hρ_int hρ_pos
  have hsm : Continuous fun q : H × H ↦
      (ContinuousLinearMap.smulRightL ℂ H H) (innerSL ℂ q.2) q.1 :=
    ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp continuous_snd)).clm_apply continuous_fst
  have hrank : Continuous fun q : H × H ↦ rankOne ℂ q.1 q.2 :=
    hsm.congr fun q ↦ ContinuousLinearMap.ext fun v ↦ rfl
  exact (hrank.comp_continuousOn (hvec.prodMk hvec)).congr
    fun p _ ↦ gazeauKlauderProj_def b h ρ R p.1 p.2
end Projections

/-! ### Diagonal Unitary Group and Temporal Stability -/

section DiagUnitary
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Diagonal unitary evolution `U(t)` satisfying `U(t) (b k) = exp (-I * h k * t) • b k`. -/
def diagUnitary (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) : H →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L lp.diagonalCLM ⟨fun k ↦
    Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)), memℓp_infty_iff.mpr ⟨1,
      Set.forall_mem_range.mpr fun k ↦ (norm_exp_neg_I_mul (h k) t).le⟩⟩ ∘L
    b.repr.toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `diagUnitary`. -/
theorem diagUnitary_def (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) :
    diagUnitary b h t = b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L lp.diagonalCLM
      ⟨fun k ↦ Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)), memℓp_infty_iff.mpr ⟨1,
        Set.forall_mem_range.mpr fun k ↦ by
          rw [show -Complex.I * (h k : ℂ) * (t : ℂ) = ((-(h k * t) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]⟩⟩ ∘L
      b.repr.toLinearIsometry.toContinuousLinearMap := (rfl)

/-- Spectral-basis coordinate action of `diagUnitary`. -/
@[simp]
theorem repr_diagUnitary (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) (v : H) (k : ℕ) :
    b.repr (diagUnitary b h t v) k =
      Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) * b.repr v k := by
  rw [diagUnitary_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, b.repr.symm.coe_toLinearIsometry,
    b.repr.apply_symm_apply, lp.diagonalCLM_apply]; rfl

/-- Action of `diagUnitary` on the basis vector `b k`. -/
@[simp]
theorem diagUnitary_apply_basis (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    diagUnitary b h t (b k) = Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) • b k := by
  apply b.repr.injective; ext j; rw [repr_diagUnitary, map_smul, b.repr_self]
  by_cases hkj : j = k <;> simp [lp.single_apply, hkj]

/-- Identity law `U(0) = 1`. -/
@[simp]
theorem diagUnitary_zero (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) : diagUnitary b h 0 = 1 := by
  ext v; apply b.repr.injective; ext k; simp [repr_diagUnitary]

/-- One-parameter group composition law `U(s + t) = U(s) ∘L U(t)`. -/
theorem diagUnitary_add (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (s t : ℝ) :
    diagUnitary b h (s + t) = diagUnitary b h s ∘L diagUnitary b h t := by
  ext v; apply b.repr.injective; ext k
  simp only [ContinuousLinearMap.comp_apply, repr_diagUnitary]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Temporal stability on coherent vectors: `U(t) |x, y⟩ = |x, y + t⟩`. -/
theorem diagUnitary_apply_gazeauKlauderVec (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y t : ℝ) :
    diagUnitary b h t (gazeauKlauderVec b h ρ R x y) = gazeauKlauderVec b h ρ R x (y + t) := by
  have hterm (k : ℕ) : diagUnitary b h t (gazeauKlauderVecTerm b h ρ R x y k) =
      gazeauKlauderVecTerm b h ρ R x (y + t) k := by
    rw [gazeauKlauderVecTerm_def, gazeauKlauderVecTerm_def, map_smul, diagUnitary_apply_basis,
      smul_smul, mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
  rw [gazeauKlauderVec_def, gazeauKlauderVec_def]
  by_cases hs : Summable (gazeauKlauderVecTerm b h ρ R x y)
  · rw [ContinuousLinearMap.map_tsum _ hs]; exact tsum_congr hterm
  · have hs' : ¬ Summable (gazeauKlauderVecTerm b h ρ R x (y + t)) := fun hsu ↦ hs <| by
      have hback : (fun k ↦ diagUnitary b h (-t) (gazeauKlauderVecTerm b h ρ R x (y + t) k)) =
          gazeauKlauderVecTerm b h ρ R x y := funext fun k ↦ by
        rw [← hterm k, ← ContinuousLinearMap.comp_apply, ← diagUnitary_add, neg_add_cancel,
          diagUnitary_zero, one_apply_eq_self]
      exact hback ▸ ((diagUnitary b h (-t)).hasSum hsu.hasSum).summable
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

/-- Any bounded operator matching `exp (-I * h k * t)` on `b k` equals `diagUnitary b h t`. -/
theorem eq_diagUnitary_of_apply_basis (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) {U : H →L[ℂ] H}
    (hU : ∀ k : ℕ, U (b k) = Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) • b k) :
    U = diagUnitary b h t := by
  ext x; exact ((by simpa [map_smul, hU] using (b.hasSum_repr x).mapL U) : HasSum _ (U x)).unique
    (by simpa [map_smul, diagUnitary_apply_basis] using (b.hasSum_repr x).mapL (diagUnitary b h t))

/-- General temporal stability on coherent vectors for `U` matching on `b k`. -/
theorem apply_gazeauKlauderVec_of_apply_basis (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y t : ℝ) {U : H →L[ℂ] H}
    (hU : ∀ k : ℕ, U (b k) = Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) • b k) :
    U (gazeauKlauderVec b h ρ R x y) = gazeauKlauderVec b h ρ R x (y + t) := by
  rw [eq_diagUnitary_of_apply_basis b h t hU, diagUnitary_apply_gazeauKlauderVec]

/-- Strong continuity `t ↦ diagUnitary b h t v` for every `v : H`. -/
theorem continuous_diagUnitary_apply (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (v : H) :
    Continuous fun t : ℝ ↦ diagUnitary b h t v := by
  rw [continuous_iff_continuousAt]; intro t₀
  have hb : Summable fun k : ℕ ↦ ‖b.repr v k‖ ^ 2 := by
    simpa [b.repr_apply_apply] using b.summable_norm_sq_inner v
  have hlim : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, ‖Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) -
      Complex.exp (-Complex.I * (h k : ℂ) * (t₀ : ℂ))‖ ^ 2 * ‖b.repr v k‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence (hb.mul_left 4) (fun k ↦ by
      simpa [sub_self] using ((by fun_prop : Continuous fun t : ℝ ↦
        ‖Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * (h k : ℂ) * (t₀ : ℂ))‖ ^ 2 * ‖b.repr v k‖ ^ 2).continuousAt
          (x := t₀)).tendsto) (Eventually.of_forall fun t k ↦ ?_)
    have h2 : ‖Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * (h k : ℂ) * (t₀ : ℂ))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_exp_neg_I_mul, norm_exp_neg_I_mul]; norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)) (by positivity)
  have hsq : (fun t : ℝ ↦ ‖diagUnitary b h t v - diagUnitary b h t₀ v‖ ^ 2) = fun t : ℝ ↦
      ∑' k : ℕ, ‖Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * (h k : ℂ) * (t₀ : ℂ))‖ ^ 2 * ‖b.repr v k‖ ^ 2 := by
    ext t; rw [← b.tsum_norm_sq_inner]; congr 1; ext k
    rw [← b.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_diagUnitary,
      repr_diagUnitary, ← sub_mul, norm_mul, mul_pow]
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp (hsq ▸ hlim)
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hnorm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

variable [CompleteSpace H]

/-- Adjoint law `(U t)† = U (-t)`. -/
@[simp] theorem diagUnitary_adjoint (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) :
    (diagUnitary b h t).adjoint = diagUnitary b h (-t) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [repr_diagUnitary, repr_diagUnitary, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, show - -Complex.I * (h k : ℂ) * ((-t : ℝ) : ℂ) =
      -Complex.I * (h k : ℂ) * (t : ℂ) by push_cast; ring]; ring

/-- Every `diagUnitary b h t` is unitary in `H →L[ℂ] H`. -/
theorem diagUnitary_mem_unitary (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) :
    diagUnitary b h t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]; change (diagUnitary b h t).adjoint ∘L diagUnitary b h t = 1 ∧
    diagUnitary b h t ∘L (diagUnitary b h t).adjoint = 1
  rw [diagUnitary_adjoint, ← diagUnitary_add, ← diagUnitary_add, neg_add_cancel, add_neg_cancel,
    diagUnitary_zero]; exact ⟨rfl, rfl⟩

/-- Every `diagUnitary b h t` acts isometrically on `H`. -/
@[simp] theorem norm_diagUnitary_apply (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (t : ℝ) (v : H) :
    ‖diagUnitary b h t v‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  have hi : ⟪diagUnitary b h t v, diagUnitary b h t v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      diagUnitary_adjoint, ← diagUnitary_add, neg_add_cancel, diagUnitary_zero, one_apply_eq_self]
  simpa only [norm_sq_eq_re_inner (𝕜 := ℂ)] using congrArg RCLike.re hi

/-- Temporal stability on coherent projections: `U(t) P_{x, y} U(t)^* = P_{x, y + t}`. -/
theorem diagUnitary_conj_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y t : ℝ) : diagUnitary b h t ∘L gazeauKlauderProj b h ρ R x y ∘L
      (diagUnitary b h t).adjoint = gazeauKlauderProj b h ρ R x (y + t) := by
  rw [gazeauKlauderProj_def, gazeauKlauderProj_def, rankOne_comp,
    ContinuousLinearMap.adjoint_adjoint, comp_rankOne, diagUnitary_apply_gazeauKlauderVec]

/-- General temporal stability on projections for `U` matching on `b k`. -/
theorem conj_gazeauKlauderProj_of_apply_basis (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R x y t : ℝ) {U : H →L[ℂ] H}
    (hU : ∀ k : ℕ, U (b k) = Complex.exp (-Complex.I * (h k : ℂ) * (t : ℂ)) • b k) :
    U ∘L gazeauKlauderProj b h ρ R x y ∘L U.adjoint = gazeauKlauderProj b h ρ R x (y + t) := by
  rw [eq_diagUnitary_of_apply_basis b h t hU, diagUnitary_conj_gazeauKlauderProj]
end DiagUnitary

/-! ### Resolution of the Identity and Operator Closures -/

section Resolution
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weak-operator-topology (WOT) closure of a `ℂ`-submodule `V : Submodule ℂ (H →L[ℂ] H)`. -/
def wotClosureSubmodule (V : Submodule ℂ (H →L[ℂ] H)) : Submodule ℂ (H →L[ℂ] H) where
  carrier := ContinuousLinearMapWOT.ofCLM ⁻¹'
    closure (ContinuousLinearMapWOT.ofCLM '' (V : Set (H →L[ℂ] H)))
  zero_mem' := subset_closure ⟨0, zero_mem V, ContinuousLinearMapWOT.ofCLM_zero⟩
  add_mem' {A B} hA hB := by
    rw [Set.mem_preimage, ContinuousLinearMapWOT.ofCLM_add]
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_add
      ⟨(_, _), by rw [closure_prod_eq]; exact ⟨hA, hB⟩, rfl⟩)
    rintro _ ⟨⟨_, _⟩, ⟨⟨X, hX, rfl⟩, ⟨Y, hY, rfl⟩⟩, rfl⟩
    exact ⟨X + Y, add_mem hX hY, ContinuousLinearMapWOT.ofCLM_add⟩
  smul_mem' c {A} hA := by
    rw [Set.mem_preimage, ContinuousLinearMapWOT.ofCLM_smul]
    refine closure_mono ?_
      (image_closure_subset_closure_image (continuous_const_smul c) ⟨_, hA, rfl⟩)
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨c • X, V.smul_mem c hX, ContinuousLinearMapWOT.ofCLM_smul⟩

/-- Membership in `wotClosureSubmodule V` in terms of `ContinuousLinearMapWOT`. -/
@[simp, grind =]
theorem mem_wotClosureSubmodule_iff {V : Submodule ℂ (H →L[ℂ] H)} {A : H →L[ℂ] H} :
    A ∈ wotClosureSubmodule V ↔ ContinuousLinearMapWOT.ofCLM A ∈
      closure (ContinuousLinearMapWOT.ofCLM '' (V : Set (H →L[ℂ] H))) := Iff.rfl
/-- Any submodule is contained in its WOT closure. -/
theorem le_wotClosureSubmodule (V : Submodule ℂ (H →L[ℂ] H)) :
    V ≤ wotClosureSubmodule V := fun A hA ↦ subset_closure ⟨A, hA, rfl⟩
/-- The norm closure of `V` is contained in the WOT closure of `V`. -/
theorem topologicalClosure_le_wotClosureSubmodule (V : Submodule ℂ (H →L[ℂ] H)) :
    V.topologicalClosure ≤ wotClosureSubmodule V := fun A hA ↦
  image_closure_subset_closure_image ContinuousLinearMapWOT.continuous_ofCLM ⟨A, hA, rfl⟩

/-- Linear span of all Gazeau–Klauder coherent state projections `P_{x, y}` for `x ∈ [0, R)`. -/
def gazeauKlauderSpan (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R : ℝ) :
    Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ {T : H →L[ℂ] H | ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gazeauKlauderProj b h ρ R x y}
/-- Definitional formula for `gazeauKlauderSpan`. -/
theorem gazeauKlauderSpan_def (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R : ℝ) :
    gazeauKlauderSpan b h ρ R = Submodule.span ℂ
      {T : H →L[ℂ] H | ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gazeauKlauderProj b h ρ R x y} := (rfl)
/-- Every projection `P_{x, y}` with `x ∈ [0, R)` lies in `gazeauKlauderSpan`. -/
theorem gazeauKlauderProj_mem_span (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) {R x : ℝ}
    (y : ℝ) (hx : x ∈ Set.Ico 0 R) : gazeauKlauderProj b h ρ R x y ∈ gazeauKlauderSpan b h ρ R :=
  Submodule.subset_span ⟨x, hx, y, rfl⟩

/-- Cesàro-Bochner integral average `(2 L)⁻¹ • ∫ x in 0..r, τ(x) • ∫ y in -L..L, P_{x, y}`. -/
def gazeauKlauderAvgOp (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R r L : ℝ) : H →L[ℂ] H :=
  ((2 * L)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..r,
    gazeauKlauderTau ρ R x • ∫ y in (-L)..L, gazeauKlauderProj b h ρ R x y
/-- Definitional formula for `gazeauKlauderAvgOp`. -/
theorem gazeauKlauderAvgOp_def (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ) (R r L : ℝ) :
    gazeauKlauderAvgOp b h ρ R r L = ((2 * L)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..r,
      gazeauKlauderTau ρ R x • ∫ y in (-L)..L, gazeauKlauderProj b h ρ R x y := (rfl)

private def gazeauKlauderDiagEntry (ρ : ℝ → ℝ) (R r : ℝ) (k : ℕ) : ℝ :=
  min 1 (max 0 ((∫ x in Set.Ioo 0 r, ρ x * x ^ k) / gazeauKlauderMoment ρ R k))
private lemma memℓp_gazeauKlauderDiagEntry (ρ : ℝ → ℝ) (R r : ℝ) :
    Memℓp (fun k ↦ (gazeauKlauderDiagEntry ρ R r k : ℂ)) ∞ :=
  memℓp_infty_iff.mpr ⟨1, Set.forall_mem_range.mpr fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _⟩
private def gazeauKlauderDiagSeq (ρ : ℝ → ℝ) (R r : ℝ) : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun k ↦ (gazeauKlauderDiagEntry ρ R r k : ℂ), memℓp_gazeauKlauderDiagEntry ρ R r⟩

/-- Truncated diagonal operator `∑_k ((∫_{0}^r ρ(x) x^k dx) / c_k) |b_k⟩⟨b_k|`. -/
def gazeauKlauderDiagOp (b : HilbertBasis ℕ ℂ H) (ρ : ℝ → ℝ) (R r : ℝ) : H →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    lp.diagonalCLM (gazeauKlauderDiagSeq ρ R r) ∘L b.repr.toLinearIsometry.toContinuousLinearMap
private lemma repr_gazeauKlauderDiagOp (b : HilbertBasis ℕ ℂ H) (ρ : ℝ → ℝ) (R r : ℝ)
    (v : H) (k : ℕ) :
    b.repr (gazeauKlauderDiagOp b ρ R r v) k = gazeauKlauderDiagSeq ρ R r k * b.repr v k := by
  rw [gazeauKlauderDiagOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, b.repr.symm.coe_toLinearIsometry,
    b.repr.apply_symm_apply, lp.diagonalCLM_apply]; rfl
/-- Definitional formula for `gazeauKlauderDiagOp`. -/
theorem gazeauKlauderDiagOp_def (b : HilbertBasis ℕ ℂ H) (ρ : ℝ → ℝ) (R r : ℝ) :
    gazeauKlauderDiagOp b ρ R r = b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      lp.diagonalCLM ⟨fun k ↦ ((min 1 (max 0 ((∫ x in Set.Ioo 0 r, ρ x * x ^ k) /
          gazeauKlauderMoment ρ R k)) : ℝ) : ℂ), memℓp_infty_iff.mpr ⟨1,
        Set.forall_mem_range.mpr fun k ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
          exact min_le_left _ _⟩⟩ ∘L b.repr.toLinearIsometry.toContinuousLinearMap := (rfl)

/-- Operator norm contraction bound `‖gazeauKlauderDiagOp b ρ R r‖ ≤ 1`. -/
theorem norm_gazeauKlauderDiagOp_le_one (b : HilbertBasis ℕ ℂ H) (ρ : ℝ → ℝ) (R r : ℝ) :
    ‖gazeauKlauderDiagOp b ρ R r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, gazeauKlauderDiagOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, b.repr.symm.coe_toLinearIsometry,
    b.repr.symm.norm_map]
  have hdn : ‖lp.diagonalCLM (p := 2) (gazeauKlauderDiagSeq ρ R r)‖ ≤ 1 := by
    rw [lp.norm_diagonalCLM]; refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    dsimp [gazeauKlauderDiagSeq, gazeauKlauderDiagEntry]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul hdn (by simp [b.repr.norm_map]) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma gazeauKlauderDiagEntry_eq {ρ : ℝ → ℝ} {R r : ℝ} (hR : 0 < R) (hrR : r ≤ R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (k : ℕ) : gazeauKlauderDiagEntry ρ R r k =
      (∫ x in Set.Ioo 0 r, ρ x * x ^ k) / gazeauKlauderMoment ρ R k :=
  have hck := gazeauKlauderMoment_pos hR hρ_int hρ_pos k
  have hsub : Set.Ioo 0 r ⊆ Set.Ioo 0 R := Set.Ioo_subset_Ioo_right hrR
  have hnn : 0 ≤ ∫ x in Set.Ioo 0 r, ρ x * x ^ k :=
    setIntegral_nonneg measurableSet_Ioo
      fun x hx ↦ mul_nonneg (hρ_pos x (hsub hx)).le (pow_nonneg hx.1.le k)
  have hle : ∫ x in Set.Ioo 0 r, ρ x * x ^ k ≤ gazeauKlauderMoment ρ R k :=
    setIntegral_mono_set (integrableOn_gazeauKlauderMoment hρ_int k) ((ae_restrict_mem
      measurableSet_Ioo).mono fun x hx ↦ mul_nonneg (hρ_pos x hx).le (pow_nonneg hx.1.le k))
      (Eventually.of_forall fun _ hx ↦ hsub hx)
  by rw [gazeauKlauderDiagEntry, max_eq_right (div_nonneg hnn hck.le),
       min_eq_right ((div_le_one hck).mpr hle)]

/-- Spectral-basis evaluation of `gazeauKlauderDiagOp` when `0 < R` and `r ≤ R`. -/
theorem gazeauKlauderDiagOp_apply_basis (b : HilbertBasis ℕ ℂ H) {ρ : ℝ → ℝ} {R r : ℝ}
    (hR : 0 < R) (hrR : r ≤ R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (k : ℕ) :
    gazeauKlauderDiagOp b ρ R r (b k) =
      (((∫ x in Set.Ioo 0 r, ρ x * x ^ k) / gazeauKlauderMoment ρ R k : ℝ) : ℂ) • b k := by
  apply b.repr.injective; ext j
  rw [repr_gazeauKlauderDiagOp, b.repr_self, map_smul, b.repr_self,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  dsimp [gazeauKlauderDiagSeq]; by_cases hjk : j = k
  · subst hjk; simp [gazeauKlauderDiagEntry_eq hR hrR hρ_int hρ_pos]
  · simp [hjk]

private def finProj (b : HilbertBasis ℕ ℂ H) (N : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range N, rankOne ℂ (b k) (b k)

private lemma inner_basis_finProj (b : HilbertBasis ℕ ℂ H) (N j : ℕ) (v : H) :
    ⟪b j, finProj b N v⟫_ℂ = if j < N then ⟪b j, v⟫_ℂ else 0 := by
  simp only [finProj, sum_apply, rankOne_apply, inner_sum, inner_smul_right]
  by_cases hj : j < N
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    exact (Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [b.orthonormal.inner_eq_zero hkj.symm, mul_zero])
      fun h ↦ (h (Finset.mem_range.mpr hj)).elim).trans (by simp [b.orthonormal.1 j])
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [b.orthonormal.inner_eq_zero (fun (h : j = k) ↦ hj (h ▸ Finset.mem_range.mp hk)), mul_zero]

private lemma norm_finProj_le_one (b : HilbertBasis ℕ ℂ H) (N : ℕ) : ‖finProj b N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by simp)).mp ?_
  rw [one_mul, ← b.tsum_norm_sq_inner, ← b.tsum_norm_sq_inner]
  refine (b.summable_norm_sq_inner _).tsum_le_tsum (fun j ↦ ?_) (b.summable_norm_sq_inner _)
  rw [inner_basis_finProj]; split_ifs <;> simp

private lemma norm_sq_one_sub_finProj (b : HilbertBasis ℕ ℂ H) (N : ℕ) (v : H) :
    ‖(1 - finProj b N) v‖ ^ 2 = ∑' k : ℕ, ‖⟪b (k + N), v⟫_ℂ‖ ^ 2 := by
  rw [← b.tsum_norm_sq_inner]
  have hcongr : (fun j : ℕ ↦ ‖⟪b j, (1 - finProj b N) v⟫_ℂ‖ ^ 2) =
      fun j : ℕ ↦ if j < N then 0 else ‖⟪b j, v⟫_ℂ‖ ^ 2 := by
    ext j; rw [sub_apply, one_apply_eq_self, inner_sub_right, inner_basis_finProj]
    split_ifs <;> simp
  have hsum : Summable fun j : ℕ ↦ if j < N then 0 else ‖⟪b j, v⟫_ℂ‖ ^ 2 :=
    (b.summable_norm_sq_inner v).of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      fun j ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  rw [hcongr, ← hsum.sum_add_tsum_nat_add N, Finset.sum_eq_zero (fun j hj ↦
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hj)).elim), zero_add]
  exact tsum_congr fun k ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)

private lemma norm_diagOp_sub_finProj_le (b : HilbertBasis ℕ ℂ H) {ρ : ℝ → ℝ} {R r : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (N : ℕ) :
    ‖gazeauKlauderDiagOp b ρ R r - finProj b N ∘L gazeauKlauderDiagOp b ρ R r ∘L finProj b N‖ ≤
      (∫ x in Set.Ioo 0 r, ρ x) * (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹ *
        (r / ((r + R) / 2)) ^ N := by
  have hR : 0 < R := hr0.trans_lt hrR; obtain ⟨hrr', hr'R, hr'0⟩ := mid_bounds hr0 hrR
  have hMr' := integral_Ioo_sub_pos hr'0.le hr'R hρ_int hρ_pos
  have hM0r : 0 ≤ ∫ x in Set.Ioo 0 r, ρ x := setIntegral_nonneg measurableSet_Ioo
    fun x hx ↦ (hρ_pos x ⟨hx.1, lt_trans hx.2 hrR⟩).le
  set B := (∫ x in Set.Ioo 0 r, ρ x) * (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹ *
    (r / ((r + R) / 2)) ^ N
  have hB0 : 0 ≤ B := by positivity
  have hd_le (j : ℕ) (hj : N ≤ j) : ‖gazeauKlauderDiagSeq ρ R r j‖ ≤ B := by
    have hsub : Set.Ioo 0 r ⊆ Set.Ioo 0 R := Set.Ioo_subset_Ioo_right hrR.le
    have hnum : ∫ x in Set.Ioo 0 r, ρ x * x ^ j ≤ (∫ x in Set.Ioo 0 r, ρ x) * r ^ j := by
      rw [← integral_mul_const]
      exact setIntegral_mono_on ((integrableOn_gazeauKlauderMoment hρ_int j).mono_set hsub)
        ((hρ_int.mono_set hsub).mul_const _) measurableSet_Ioo fun x hx ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le j) (hρ_pos x (hsub hx)).le
    change ‖((gazeauKlauderDiagEntry ρ R r j : ℝ) : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_eq_abs, gazeauKlauderDiagEntry_eq hR hrR.le hρ_int hρ_pos j,
      abs_of_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Ioo fun x hx ↦
        mul_nonneg (hρ_pos x (hsub hx)).le (pow_nonneg hx.1.le j))
        (gazeauKlauderMoment_pos hR hρ_int hρ_pos j).le)]
    refine ((div_le_div_of_nonneg_right hnum (gazeauKlauderMoment_pos hR hρ_int hρ_pos j).le).trans
      (mul_div_assoc _ _ _).le).trans ?_
    dsimp only [B]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((gazeauKlauderNormSq_term_le hr0 hrr' hr'R hρ_int hρ_pos
      ⟨hr0, le_rfl⟩ j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
        (div_nonneg hr0 hr'0.le) ((div_le_one hr'0).mpr hrr'.le) hj)
        (inv_nonneg.mpr hMr'.le))) hM0r
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).mp ?_
  rw [mul_pow, ← b.tsum_norm_sq_inner, ← b.tsum_norm_sq_inner, ← tsum_mul_left]
  refine (b.summable_norm_sq_inner _).tsum_le_tsum (fun j ↦ ?_)
    ((b.summable_norm_sq_inner v).mul_left (B ^ 2))
  have hinner (w : H) : ⟪b j, gazeauKlauderDiagOp b ρ R r w⟫_ℂ =
      gazeauKlauderDiagSeq ρ R r j * ⟪b j, w⟫_ℂ := by
    rw [← b.repr_apply_apply, repr_gazeauKlauderDiagOp, b.repr_apply_apply]
  rw [sub_apply, inner_sub_right, hinner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, inner_basis_finProj]
  by_cases hj : j < N
  · simp only [hj, ↓reduceIte, hinner, inner_basis_finProj, sub_self, norm_zero,
      zero_pow two_ne_zero]; positivity
  · simp only [hj, ↓reduceIte, sub_zero, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hd_le j (not_lt.mp hj)) 2) (sq_nonneg _)

variable [CompleteSpace H]

private lemma wot_star_ofCLM (A : H →L[ℂ] H) :
    ContinuousLinearMapWOT.ofCLM (star A) = star (ContinuousLinearMapWOT.ofCLM A) :=
  ContinuousLinearMapWOT.ext_inner fun _ _ ↦ by simp [ContinuousLinearMapWOT.star_apply]
/-- The ultraweak closure of `V` is contained in the WOT closure of `V`. -/
theorem ultraweakClosureSubmodule_le_wotClosureSubmodule (V : Submodule ℂ (H →L[ℂ] H)) :
    QuantumInfo.ultraweakClosureSubmodule V ≤ wotClosureSubmodule V := fun _ hA ↦
  closure_mono (by rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨B, hB, rfl⟩)
    (image_closure_subset_closure_image ContinuousLinearMapUltraweak.continuous_toWOT
      ⟨_, QuantumInfo.mem_ultraweakClosureSubmodule_iff.mp hA, rfl⟩)
/-- WOT closure preserves operator systems (`1 ∈ V` and `star`-closure). -/
theorem isOperatorSystem_wotClosureSubmodule {V : Submodule ℂ (H →L[ℂ] H)}
    (hV : PaperLib.Submodule.IsOperatorSystem V) :
    PaperLib.Submodule.IsOperatorSystem (wotClosureSubmodule V) := by
  refine ⟨le_wotClosureSubmodule V hV.one_mem, fun A hA ↦ ?_⟩
  rw [mem_wotClosureSubmodule_iff] at hA ⊢; rw [wot_star_ofCLM]
  refine (closure_minimal (fun _ h ↦ ?_) (isClosed_closure.preimage continuous_star)) hA
  rcases h with ⟨B, hB, rfl⟩; change star (ContinuousLinearMapWOT.ofCLM B) ∈ closure _
  rw [← wot_star_ofCLM]; exact subset_closure ⟨star B, hV.star_mem hB, rfl⟩
private lemma continuous_proj_y (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ} {R x : ℝ}
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (hx : x ∈ Set.Ico 0 R) : Continuous fun y : ℝ ↦ gazeauKlauderProj b h ρ R x y :=
  continuousOn_univ.mp (((continuousOn_gazeauKlauderProj b h hρ_int hρ_pos).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hx, trivial⟩).congr
    fun _ _ ↦ rfl)
private lemma continuousOn_avgY_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ)
    {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (L : ℝ) :
    ContinuousOn (fun x ↦ ∫ y in (-L)..L, gazeauKlauderProj b h ρ R x y) (Set.Icc 0 r) :=
  fun x₀ hx₀ ↦ intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ (1 : ℝ))
    (eventually_nhdsWithin_of_forall fun x hx ↦
      (continuous_proj_y b h hρ_int hρ_pos ⟨hx.1, hx.2.trans_lt hrR⟩).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with x hx; filter_upwards with y _
        exact norm_gazeauKlauderProj_le_one b h y (hr0.trans_lt hrR) hρ_int hρ_pos
          ⟨hx.1, hx.2.trans_lt hrR⟩) (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun y _ ↦
      have hx : ContinuousOn (fun x : ℝ ↦ (x, y)) (Set.Icc 0 r) :=
        (continuous_id.prodMk continuous_const).continuousOn
      ((continuousOn_gazeauKlauderProj b h hρ_int hρ_pos).comp hx
        fun x hx' ↦ ⟨⟨hx'.1, hx'.2.trans_lt hrR⟩, trivial⟩) x₀ hx₀)
private lemma intervalIntegrable_avgX_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ)
    {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (L : ℝ) : IntervalIntegrable (fun x ↦ gazeauKlauderTau ρ R x •
      ∫ y in (-L)..L, gazeauKlauderProj b h ρ R x y) volume 0 r := by
  obtain ⟨hrr', hr'R, _⟩ := mid_bounds hr0 hrR
  have hτ_int : IntegrableOn (gazeauKlauderTau ρ R) (Set.Ioc 0 r) volume :=
    (integrableOn_gazeauKlauderTau hr'R hρ_int hρ_pos).mono_set (Set.Ioc_subset_Ioo_right hrr')
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0]
  refine (hτ_int.norm.const_mul (1 * |L - (-L)|)).mono' (hτ_int.aestronglyMeasurable.smul
    (((continuousOn_avgY_gazeauKlauderProj b h hr0 hrR hρ_int hρ_pos L).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm (1 * |L - (-L)|)]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const fun y _ ↦
    norm_gazeauKlauderProj_le_one b h y (hr0.trans_lt hrR) hρ_int hρ_pos
      ⟨hx.1.le, hx.2.trans_lt hrR⟩) (abs_nonneg _)
private def innerApplyRCLM (u v : H) : (H →L[ℂ] H) →L[ℝ] ℂ :=
  let f : (H →L[ℂ] H) →ₗ[ℝ] ℂ :=
    { toFun := fun T ↦ ⟪u, T v⟫_ℂ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul] }
  f.mkContinuous (‖u‖ * ‖v‖) fun T ↦
    (norm_inner_le_norm u (T v)).trans <|
      (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg u)).trans_eq (by ring)
/-- Matrix element formula for `gazeauKlauderAvgOp`. -/
theorem inner_gazeauKlauderAvgOp (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (L : ℝ) (u v : H) :
    ⟪u, gazeauKlauderAvgOp b h ρ R r L v⟫_ℂ = ((2 * L)⁻¹ : ℂ) * ∫ x in (0 : ℝ)..r,
      (gazeauKlauderTau ρ R x : ℂ) * ∫ y in (-L)..L, ⟪u, gazeauKlauderProj b h ρ R x y v⟫_ℂ := by
  have h1 : ⟪u, gazeauKlauderAvgOp b h ρ R r L v⟫_ℂ = ((2 * L)⁻¹ : ℂ) * ∫ x in (0 : ℝ)..r,
      ⟪u, (gazeauKlauderTau ρ R x • ∫ y in (-L)..L, gazeauKlauderProj b h ρ R x y) v⟫_ℂ := by
    change innerApplyRCLM u v _ = ((2 * L)⁻¹ : ℂ) * ∫ x in (0 : ℝ)..r, innerApplyRCLM u v _
    rw [gazeauKlauderAvgOp_def, map_smul, ← (innerApplyRCLM u v).intervalIntegral_comp_comm
      (intervalIntegrable_avgX_gazeauKlauderProj b h hr0 hrR hρ_int hρ_pos L)]
    simp [Complex.real_smul]
  refine h1.trans (congrArg _ (intervalIntegral.integral_congr fun x hx ↦ ?_))
  rw [Set.uIcc_of_le hr0] at hx
  rw [smul_apply, ← Complex.coe_smul (gazeauKlauderTau ρ R x), inner_smul_right]
  exact congrArg _ ((innerApplyRCLM u v).intervalIntegral_comp_comm
    ((continuous_proj_y b h hρ_int hρ_pos ⟨hx.1, hx.2.trans_lt hrR⟩).intervalIntegrable
      (-L) L)).symm

/-- For `0 ≤ r < R` and `L : ℝ`, `gazeauKlauderAvgOp b h ρ R r L` lies in the norm closure of
`gazeauKlauderSpan b h ρ R`. -/
theorem gazeauKlauderAvgOp_mem_topologicalClosure (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ)
    {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (L : ℝ) : gazeauKlauderAvgOp b h ρ R r L ∈ (gazeauKlauderSpan b h ρ R).topologicalClosure := by
  change gazeauKlauderAvgOp b h ρ R r L ∈
    ((gazeauKlauderSpan b h ρ R).restrictScalars ℝ).topologicalClosure
  rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]; intro f hf
  rw [gazeauKlauderAvgOp_def, map_smul, ← f.intervalIntegral_comp_comm
    (intervalIntegrable_avgX_gazeauKlauderProj b h hr0 hrR hρ_int hρ_pos L)]
  have hzero : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      f (gazeauKlauderTau ρ R x • ∫ y in (-L)..L, gazeauKlauderProj b h ρ R x y) = 0 :=
    fun x hx ↦ by
      rw [Set.uIcc_of_le hr0] at hx
      have hx' : x ∈ Set.Ico 0 R := ⟨hx.1, hx.2.trans_lt hrR⟩
      rw [map_smul, ← f.intervalIntegral_comp_comm
        ((continuous_proj_y b h hρ_int hρ_pos hx').intervalIntegrable (-L) L),
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y _ ↦
          hf _ (gazeauKlauderProj_mem_span b h ρ y hx'), intervalIntegral.integral_zero, smul_zero]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, smul_zero]

private lemma norm_one_sub_finProj_vec_mul_tau_le (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ)
    {ρ : ℝ → ℝ} {R r C : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (hC0 : 0 ≤ C) (hC : ∀ x ∈ Set.Icc 0 r, gazeauKlauderNormSq ρ R x ≤ C)
    (N : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc 0 r) (y : ℝ) :
    |gazeauKlauderTau ρ R x| * ‖(1 - finProj b N) (gazeauKlauderVec b h ρ R x y)‖ ≤
      ρ x * Real.sqrt C * Real.sqrt (∑' k : ℕ,
        (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹ * (r / ((r + R) / 2)) ^ (k + N)) := by
  have hR : 0 < R := hr0.trans_lt hrR; have hx' : x ∈ Set.Ico 0 R := ⟨hx.1.le, hx.2.trans_lt hrR⟩
  obtain ⟨hrr', hr'R, hr'0⟩ := mid_bounds hr0 hrR
  have hMr' := integral_Ioo_sub_pos hr'0.le hr'R hρ_int hρ_pos
  have hNpos := gazeauKlauderNormSq_pos hR hρ_int hρ_pos hx'
  have hρx := hρ_pos x ⟨hx.1, hx.2.trans_lt hrR⟩
  have hτnn : 0 ≤ gazeauKlauderTau ρ R x := gazeauKlauderTau_def ρ R x ▸ mul_nonneg hNpos.le hρx.le
  have hvec_sq : ‖(1 - finProj b N) (gazeauKlauderVec b h ρ R x y)‖ ^ 2 =
      (gazeauKlauderNormSq ρ R x)⁻¹ * ∑' k : ℕ, x ^ (k + N) / gazeauKlauderMoment ρ R (k + N) := by
    rw [norm_sq_one_sub_finProj, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [inner_basis_gazeauKlauderVec b h y hR hρ_int hρ_pos hx' (k + N)]
    simpa [gazeauKlauderVecTerm_def, norm_smul, b.orthonormal.1 (k + N), mul_one] using
      norm_gazeauKlauderVecTerm_sq (b := b) (h := h) (y := y) hR hρ_int hρ_pos hx' (k + N)
  rw [abs_of_nonneg hτnn]
  refine (sq_le_sq₀ (mul_nonneg hτnn (norm_nonneg _)) (by positivity)).mp ?_
  simp only [mul_pow, hvec_sq, gazeauKlauderTau_def, Real.sq_sqrt hC0, Real.sq_sqrt (tsum_nonneg
    fun _ ↦ mul_nonneg (inv_nonneg.mpr hMr'.le) (pow_nonneg (div_nonneg hr0 hr'0.le) _))]
  rw [mul_assoc (ρ x ^ 2) C, show (gazeauKlauderNormSq ρ R x ^ 2 * ρ x ^ 2) *
      ((gazeauKlauderNormSq ρ R x)⁻¹ * ∑' k : ℕ, x ^ (k + N) / gazeauKlauderMoment ρ R (k + N)) =
      ρ x ^ 2 * (gazeauKlauderNormSq ρ R x *
        ∑' k : ℕ, x ^ (k + N) / gazeauKlauderMoment ρ R (k + N)) by field_simp [hNpos.ne'] ]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hC x ⟨hx'.1, hx.2⟩)
    (((summable_gazeauKlauderNormSq hR hρ_int hρ_pos hx').comp_injective (add_left_injective N)
      ).tsum_le_tsum (fun k ↦ gazeauKlauderNormSq_term_le hr0 hrr' hr'R hρ_int hρ_pos
        ⟨hx'.1, hx.2⟩ (k + N))
      ((summable_normSq_majorant ρ R hr0 hrr').comp_injective (add_left_injective N)))
    (tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg hx'.1 _)
      (gazeauKlauderMoment_pos hR hρ_int hρ_pos _).le) hC0) (sq_nonneg _)

private lemma norm_tail_avgOp_le (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) {L : ℝ} (hL : 0 < L) (S T : H →L[ℂ] H) {B : ℝ}
    (hST : ∀ x ∈ Set.Ioc 0 r, ∀ y : ℝ,
      |gazeauKlauderTau ρ R x| * ‖S ∘L gazeauKlauderProj b h ρ R x y ∘L T‖ ≤ ρ x * B) :
    ‖S ∘L gazeauKlauderAvgOp b h ρ R r L ∘L T‖ ≤ (∫ x in Set.Ioo 0 r, ρ x) * B := by
  let compOp : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) := ((ContinuousLinearMap.compL ℂ H H H S).comp
    ((ContinuousLinearMap.compL ℂ H H H).flip T)).restrictScalars ℝ
  have hcomp : S ∘L gazeauKlauderAvgOp b h ρ R r L ∘L T = ((2 * L)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..r,
      gazeauKlauderTau ρ R x • ∫ y in (-L)..L, S ∘L gazeauKlauderProj b h ρ R x y ∘L T := by
    change compOp (gazeauKlauderAvgOp b h ρ R r L) = _
    rw [gazeauKlauderAvgOp_def, map_smul, ← compOp.intervalIntegral_comp_comm
      (intervalIntegrable_avgX_gazeauKlauderProj b h hr0 hrR hρ_int hρ_pos L)]
    refine congrArg _ (intervalIntegral.integral_congr fun x hx ↦ ?_)
    rw [Set.uIcc_of_le hr0] at hx
    change compOp (gazeauKlauderTau ρ R x • ∫ y in (-L)..L, gazeauKlauderProj b h ρ R x y) = _
    rw [map_smul, ← compOp.intervalIntegral_comp_comm ((continuous_proj_y b h hρ_int hρ_pos
      ⟨hx.1, hx.2.trans_lt hrR⟩).intervalIntegrable (-L) L)]; rfl
  rw [hcomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hr0 (f := fun x ↦
    gazeauKlauderTau ρ R x • ∫ y in (-L)..L, S ∘L gazeauKlauderProj b h ρ R x y ∘L T)
    (g := fun x ↦ ρ x * B * (2 * L)) (Eventually.of_forall fun x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have hle : ‖∫ y in (-L)..L, S ∘L gazeauKlauderProj b h ρ R x y ∘L T‖ ≤
          ∫ y in (-L)..L, ‖S ∘L gazeauKlauderProj b h ρ R x y ∘L T‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg (gazeauKlauderTau ρ R x))
      rw [← intervalIntegral.integral_const_mul] at hmul
      exact hmul.trans ((intervalIntegral.integral_mono (by linarith : -L ≤ L)
        (((compOp.continuous.comp (continuous_proj_y b h hρ_int hρ_pos
          ⟨hx.1.le, hx.2.trans_lt hrR⟩)).norm.const_mul _).intervalIntegrable (-L) L)
        (intervalIntegrable_const (μ := volume)) fun y ↦ hST x hx y).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0).mpr
      (((hρ_int.mono_set (Set.Ioc_subset_Ioo_right hrR)).mul_const B).mul_const (2 * L)))
  refine (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_of_le hr0, integral_Ioc_eq_integral_Ioo]; field_simp [hL.ne']

private lemma inner_basis_gazeauKlauderAvgOp (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (L : ℝ) (j k : ℕ) :
    ⟪b j, gazeauKlauderAvgOp b h ρ R r L (b k)⟫_ℂ = ((2 * L)⁻¹ : ℂ) *
      ((∫ x in (0 : ℝ)..r, ((ρ x * Real.sqrt (x ^ j / gazeauKlauderMoment ρ R j) *
        Real.sqrt (x ^ k / gazeauKlauderMoment ρ R k) : ℝ) : ℂ)) *
        ∫ y in (-L)..L, Complex.exp (Complex.I * ((h k - h j : ℝ) : ℂ) * (y : ℂ))) := by
  have hR : 0 < R := hr0.trans_lt hrR
  rw [inner_gazeauKlauderAvgOp b h hr0 hrR hρ_int hρ_pos L]; congr 1
  refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
    (intervalIntegral.integral_mul_const _ _)
  rw [Set.uIcc_of_le hr0] at hx; have hx' : x ∈ Set.Ico 0 R := ⟨hx.1, hx.2.trans_lt hrR⟩
  have hy_eq (y : ℝ) : ⟪b j, gazeauKlauderProj b h ρ R x y (b k)⟫_ℂ =
      (((gazeauKlauderNormSq ρ R x)⁻¹ * Real.sqrt (x ^ j / gazeauKlauderMoment ρ R j) *
        Real.sqrt (x ^ k / gazeauKlauderMoment ρ R k) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((h k - h j : ℝ) : ℂ) * (y : ℂ)) := by
    rw [inner_gazeauKlauderProj, ← inner_conj_symm (gazeauKlauderVec b h ρ R x y) (b k),
      inner_basis_gazeauKlauderVec b h y hR hρ_int hρ_pos hx' j,
      inner_basis_gazeauKlauderVec b h y hR hρ_int hρ_pos hx' k, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
    refine congrArg₂ (· * ·) (congrArg (↑· : ℝ → ℂ) ?_) (congrArg Complex.exp (by push_cast; ring))
    rw [mul_mul_mul_comm, ← mul_inv, ← pow_two,
      gazeauKlauderNorm_sq hR hρ_int hρ_pos hx', mul_assoc]
  simp_rw [hy_eq, intervalIntegral.integral_const_mul]
  rw [gazeauKlauderTau_def, Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 2; field_simp [(gazeauKlauderNormSq_pos hR hρ_int hρ_pos hx').ne']

private lemma tendsto_inner_basis_avgOp_sub_diagOp (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ}
    (hh : StrictMono h) {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (j k : ℕ) : Tendsto (fun L : ℝ ↦ ⟪b j, (gazeauKlauderAvgOp b h ρ R r L -
      gazeauKlauderDiagOp b ρ R r) (b k)⟫_ℂ) atTop (𝓝 0) := by
  have hR : 0 < R := hr0.trans_lt hrR
  by_cases hjk : j = k
  · subst hjk; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [eq_comm, sub_apply, inner_sub_right,
      inner_basis_gazeauKlauderAvgOp b h hr0 hrR hρ_int hρ_pos L j j,
      gazeauKlauderDiagOp_apply_basis b hR hrR.le hρ_int hρ_pos j, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 j), mul_one]
    have hI : ∫ y in (-L)..L, Complex.exp (Complex.I * ((h j - h j : ℝ) : ℂ) * (y : ℂ)) =
        ((2 * L : ℝ) : ℂ) := by simp [Complex.real_smul]; ring
    have hcon : ∀ x ∈ Set.uIcc (0 : ℝ) r, ((ρ x * Real.sqrt (x ^ j / gazeauKlauderMoment ρ R j) *
          Real.sqrt (x ^ j / gazeauKlauderMoment ρ R j) : ℝ) : ℂ) =
        ((ρ x * x ^ j / gazeauKlauderMoment ρ R j : ℝ) : ℂ) := fun x hx ↦ by
      rw [Set.uIcc_of_le hr0] at hx; rw [mul_assoc, Real.mul_self_sqrt (div_nonneg
        (pow_nonneg hx.1 j) (gazeauKlauderMoment_pos hR hρ_int hρ_pos j).le), mul_div_assoc]
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hreal : (∫ x in (0 : ℝ)..r, ((ρ x * x ^ j / gazeauKlauderMoment ρ R j : ℝ) : ℂ)) =
        ((∫ x in Set.Ioo 0 r, ρ x * x ^ j / gazeauKlauderMoment ρ R j : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply, intervalIntegral.integral_of_le hr0,
        integral_Ioc_eq_integral_Ioo] using Complex.ofRealCLM.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr0).mpr
            (((integrableOn_gazeauKlauderMoment hρ_int j).mono_set
              (Set.Ioo_subset_Ioo_right hrR.le)).div_const _))
    rw [hI, intervalIntegral.integral_congr hcon, show ((2 * L)⁻¹ : ℂ) * ((∫ x in (0 : ℝ)..r,
        ((ρ x * x ^ j / gazeauKlauderMoment ρ R j : ℝ) : ℂ)) * ((2 * L : ℝ) : ℂ)) =
        ∫ x in (0 : ℝ)..r, ((ρ x * x ^ j / gazeauKlauderMoment ρ R j : ℝ) : ℂ) by
      push_cast; field_simp [mul_ne_zero two_ne_zero hL0, hL0], hreal, integral_div,
      Complex.ofReal_div, sub_self]
  · let c := Complex.I * ((h k - h j : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hh.injective.ne (Ne.symm hjk))))
    let K := ‖∫ x in (0 : ℝ)..r, ((ρ x * Real.sqrt (x ^ j / gazeauKlauderMoment ρ R j) *
      Real.sqrt (x ^ k / gazeauKlauderMoment ρ R k) : ℝ) : ℂ)‖
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa [mul_assoc] using
      ((tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)).mul_const
        (K * (2 / |h k - h j|))))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [sub_apply, inner_sub_right, gazeauKlauderDiagOp_apply_basis b hR hrR.le hρ_int hρ_pos,
      inner_smul_right, b.orthonormal.inner_eq_zero hjk, mul_zero, sub_zero,
      inner_basis_gazeauKlauderAvgOp b h hr0 hrR hρ_int hρ_pos L]
    have hexp : ‖∫ y in (-L)..L, Complex.exp (c * (y : ℂ))‖ ≤ 2 / |h k - h j| := by
      rw [integral_exp_mul_complex hc, norm_div]
      have hn (y : ℝ) : ‖Complex.exp (c * (y : ℂ))‖ = 1 := by
        rw [show c * (y : ℂ) = (((h k - h j) * y : ℝ) : ℂ) * Complex.I by
          dsimp [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [show ‖c‖ = |h k - h j| by
        dsimp [c]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] ]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [hn L, hn (-L)]; norm_num))
        (abs_nonneg _)
    have hinv : ‖((2 * L)⁻¹ : ℂ)‖ = (2 * L)⁻¹ := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, hinv, mul_comm (2 : ℝ) L, mul_inv, mul_assoc L⁻¹]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) (by positivity)) (by positivity)

/-- Operator-norm convergence of Cesàro-Bochner averages `gazeauKlauderAvgOp` to
`gazeauKlauderDiagOp` as `L → ∞` when `StrictMono h`. -/
theorem tendsto_gazeauKlauderAvgOp_norm (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ} (hh : StrictMono h)
    {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    Tendsto (fun L : ℝ ↦ gazeauKlauderAvgOp b h ρ R r L)
      atTop (𝓝 (gazeauKlauderDiagOp b ρ R r)) := by
  have hR : 0 < R := hr0.trans_lt hrR; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C, hC0, hC⟩ := gazeauKlauderNormSq_le_Icc hr0 hrR hρ_int hρ_pos
  obtain ⟨hrr', _, hr'0⟩ := mid_bounds hr0 hrR
  let M0 := ∫ x in Set.Ioo 0 r, ρ x
  let maj : ℕ → ℝ := fun k ↦ (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹ * (r / ((r + R) / 2)) ^ k
  have hmaj_sum : Summable maj := summable_normSq_majorant ρ R hr0 hrr'
  have ht0 : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, maj (k + N)) atTop (𝓝 0) := by
    simp_rw [fun N ↦ (show ∑' k : ℕ, maj (k + N) = (∑' k : ℕ, maj k) - ∑ k ∈ Finset.range N,
      maj k by linarith [hmaj_sum.sum_add_tsum_nat_add N])]
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, maj k)).sub hmaj_sum.hasSum.tendsto_sum_nat
  have ht1 : Tendsto (fun N : ℕ ↦
      M0 * Real.sqrt C * Real.sqrt (∑' k : ℕ, maj (k + N))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M0 * Real.sqrt C)).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp ht0)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (ht1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6)))
  have ht2 : Tendsto (fun N : ℕ ↦ M0 * (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹ *
      (r / ((r + R) / 2)) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M0 * (∫ t in Set.Ioo ((r + R) / 2) R, ρ t)⁻¹)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hr'0.le)
        ((div_lt_one hr'0).mpr hrr'))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (ht2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6)))
  let N := max N₁ N₂
  have hmid_tend : Tendsto (fun L : ℝ ↦ finProj b N ∘L
      (gazeauKlauderAvgOp b h ρ R r L - gazeauKlauderDiagOp b ρ R r) ∘L finProj b N)
      atTop (𝓝 0) := by
    have hexpand (L : ℝ) : finProj b N ∘L
        (gazeauKlauderAvgOp b h ρ R r L - gazeauKlauderDiagOp b ρ R r) ∘L finProj b N =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ⟪b j, (gazeauKlauderAvgOp b h ρ R r L - gazeauKlauderDiagOp b ρ R r) (b k)⟫_ℂ •
            rankOne ℂ (b j) (b k) := by
      ext v; simp only [finProj, ContinuousLinearMap.comp_apply, sum_apply, rankOne_apply, map_sum,
        map_smul, smul_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        by rw [mul_comm ⟪b k, v⟫_ℂ]
    simp_rw [hexpand]
    convert tendsto_finsetSum (Finset.range N) fun j _ ↦ tendsto_finsetSum (Finset.range N)
      fun k _ ↦ ((tendsto_inner_basis_avgOp_sub_diagOp b hh hr0 hrR hρ_int hρ_pos j
        k).smul_const (rankOne ℂ (b j) (b k))); simp
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp hmid_tend (ε / 2) (by positivity)
  refine ⟨max 1 L₀, fun L hL ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hL)
  let A := gazeauKlauderAvgOp b h ρ R r L; let D := gazeauKlauderDiagOp b ρ R r
  let P := finProj b N; let Q := 1 - P
  have hQA : ‖Q ∘L A ∘L 1‖ < ε / 6 := (norm_tail_avgOp_le b h hr0 hrR hρ_int hρ_pos hLpos Q 1
    fun x hx y ↦ by
      rw [gazeauKlauderProj_def, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
        comp_rankOne, norm_rankOne, norm_gazeauKlauderVec b h y hR hρ_int hρ_pos
          ⟨hx.1.le, hx.2.trans_lt hrR⟩, mul_one]
      simpa [mul_assoc, Q, maj] using
        norm_one_sub_finProj_vec_mul_tau_le b h hr0 hrR hρ_int hρ_pos hC0 hC N hx y).trans_lt
    (by simpa [mul_assoc] using hN₁ N (le_max_left _ _))
  have hPAQ : ‖P ∘L A ∘L Q‖ < ε / 6 := (norm_tail_avgOp_le b h hr0 hrR hρ_int hρ_pos hLpos P Q
    fun x hx y ↦ by
      have hQadj : Q.adjoint = Q := by
        dsimp [Q, P, finProj]
        rw [ContinuousLinearMap.one_def, map_sub, ContinuousLinearMap.adjoint_id, map_sum]
        simp only [adjoint_rankOne]
      rw [gazeauKlauderProj_def, rankOne_comp, hQadj, comp_rankOne, norm_rankOne]
      have hPn : ‖P (gazeauKlauderVec b h ρ R x y)‖ ≤ 1 := (P.le_opNorm _).trans (by
        rw [norm_gazeauKlauderVec b h y hR hρ_int hρ_pos ⟨hx.1.le, hx.2.trans_lt hrR⟩, mul_one]
        exact norm_finProj_le_one b N)
      refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hPn)
        (abs_nonneg _)).trans ?_
      simpa [mul_assoc, Q, maj] using
        norm_one_sub_finProj_vec_mul_tau_le b h hr0 hrR hρ_int hρ_pos hC0 hC N hx y).trans_lt
    (by simpa [mul_assoc] using hN₁ N (le_max_left _ _))
  have hPD : ‖P ∘L D ∘L P - D‖ < ε / 6 := norm_sub_rev (P ∘L D ∘L P) D ▸
    (norm_diagOp_sub_finProj_le b hr0 hrR hρ_int hρ_pos N).trans_lt (hN₂ N (le_max_right _ _))
  have hmid : ‖P ∘L (A - D) ∘L P‖ < ε / 2 := by
    simpa [dist_zero_right] using hL₀ L (le_trans (le_max_right _ _) hL)
  rw [dist_eq_norm, show A - D = (Q ∘L A ∘L 1 + P ∘L A ∘L Q) +
      (P ∘L (A - D) ∘L P) + (P ∘L D ∘L P - D) by
    ext v; simp only [Q, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, add_apply,
      sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]; abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) hPD).trans_le (by linarith))
/-- Truncated diagonal operator `gazeauKlauderDiagOp` (`0 ≤ r < R`) lies in norm closure. -/
theorem gazeauKlauderDiagOp_mem_topologicalClosure (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ}
    (hh : StrictMono h) {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    gazeauKlauderDiagOp b ρ R r ∈ (gazeauKlauderSpan b h ρ R).topologicalClosure :=
  (gazeauKlauderSpan b h ρ R).isClosed_topologicalClosure.mem_of_tendsto
    (tendsto_gazeauKlauderAvgOp_norm b hh hr0 hrR hρ_int hρ_pos)
    (Eventually.of_forall fun L ↦
      gazeauKlauderAvgOp_mem_topologicalClosure b h hr0 hrR hρ_int hρ_pos L)
/-- WOT convergence `gazeauKlauderDiagOp b ρ R r → 1` as `r ↗ R`. -/
theorem tendsto_gazeauKlauderDiagOp_wot (b : HilbertBasis ℕ ℂ H) {ρ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    Tendsto (fun r : ℝ ↦ ContinuousLinearMapWOT.ofCLM (gazeauKlauderDiagOp b ρ R r))
      (𝓝[<] R) (𝓝 1) := by
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]; intro v u
  change Tendsto (fun r : ℝ ↦ ⟪u, gazeauKlauderDiagOp b ρ R r v⟫_ℂ) (𝓝[<] R) (𝓝 ⟪u, v⟫_ℂ)
  have heq (r : ℝ) : ⟪u, gazeauKlauderDiagOp b ρ R r v⟫_ℂ =
      ∑' k : ℕ, (gazeauKlauderDiagEntry ρ R r k : ℂ) * (⟪u, b k⟫_ℂ * ⟪b k, v⟫_ℂ) := by
    rw [← b.repr.inner_map_map, lp.inner_eq_tsum]; congr 1; ext k
    rw [repr_gazeauKlauderDiagOp, b.repr_apply_apply, b.repr_apply_apply,
      RCLike.inner_apply, inner_conj_symm]; dsimp [gazeauKlauderDiagSeq]; ring
  have hsum_bd : Summable fun k : ℕ ↦ ‖⟪u, b k⟫_ℂ * ⟪b k, v⟫_ℂ‖ :=
    ((b.summable_norm_sq_inner u).add (b.summable_norm_sq_inner v)).div_const 2
      |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul, ← inner_conj_symm (𝕜 := ℂ) (b k) u, Complex.norm_conj]
      nlinarith [sq_nonneg (‖⟪u, b k⟫_ℂ‖ - ‖⟪b k, v⟫_ℂ‖)]
  simp_rw [heq]; rw [(b.tsum_inner_mul_inner u v).symm]
  refine tendsto_tsum_of_dominated_convergence hsum_bd (fun k ↦ ?_)
    (Eventually.of_forall fun r k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
  have ht_int : Tendsto (fun r : ℝ ↦ ∫ x in Set.Ioo 0 r, ρ x * x ^ k) (𝓝[<] R)
      (𝓝 (gazeauKlauderMoment ρ R k)) := by
    have hint : IntervalIntegrable (fun x ↦ ρ x * x ^ k) volume (min 0 0) (max 0 R) := by
      rw [min_self, max_eq_right hR.le]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
        (integrableOn_gazeauKlauderMoment hρ_int k)
    have hc := intervalIntegral.continuousWithinAt_primitive (μ := volume)
      (f := fun x ↦ ρ x * x ^ k) (a := (0 : ℝ)) (b₁ := 0) (b₂ := R) (b₀ := R)
      (measure_singleton R) hint
    refine Tendsto.congr' ?_ ((hc.tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT hR) Set.Ioo_subset_Icc_self))).trans_eq
        (by rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo,
          gazeauKlauderMoment_def]))
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
  have ht_d : Tendsto (fun r : ℝ ↦ (gazeauKlauderDiagEntry ρ R r k : ℂ)) (𝓝[<] R) (𝓝 1) := by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa [div_self (gazeauKlauderMoment_pos hR hρ_int hρ_pos k).ne'] using
        ht_int.div_const (gazeauKlauderMoment ρ R k)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    rw [gazeauKlauderDiagEntry_eq hR hr.2.le hρ_int hρ_pos k]; rfl
  simpa using ht_d.mul_const (⟪u, b k⟫_ℂ * ⟪b k, v⟫_ℂ)
/-- Ultraweak convergence `gazeauKlauderDiagOp b ρ R r → 1` as `r ↗ R`. -/
theorem tendsto_gazeauKlauderDiagOp_ultraweak (b : HilbertBasis ℕ ℂ H) {ρ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    Tendsto (fun r : ℝ ↦ ContinuousLinearMapUltraweak.ofCLM (gazeauKlauderDiagOp b ρ R r))
      (𝓝[<] R) (𝓝 1) :=
  (ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le
    (f := fun r ↦ ContinuousLinearMapUltraweak.ofCLM (gazeauKlauderDiagOp b ρ R r))
    (A := (1 : ContinuousLinearMapUltraweak ℂ H H)) (C := 1)
    (Eventually.of_forall fun r ↦ norm_gazeauKlauderDiagOp_le_one b ρ R r)).mpr
    (by simpa using tendsto_gazeauKlauderDiagOp_wot b hR hρ_int hρ_pos)
/-- Resolution of the identity: `1` lies in the ultraweak closure of `gazeauKlauderSpan`. -/
theorem one_mem_ultraweakClosure_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ}
    (hh : StrictMono h) {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    (1 : H →L[ℂ] H) ∈ QuantumInfo.ultraweakClosureSubmodule (gazeauKlauderSpan b h ρ R) := by
  rw [QuantumInfo.mem_ultraweakClosureSubmodule_iff]
  refine isClosed_closure.mem_of_tendsto (tendsto_gazeauKlauderDiagOp_ultraweak b hR hρ_int hρ_pos)
    ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact QuantumInfo.topologicalClosure_le_ultraweakClosureSubmodule _
    (gazeauKlauderDiagOp_mem_topologicalClosure b hh hr.1.le hr.2 hρ_int hρ_pos)
/-- Resolution of the identity: `1` lies in the WOT closure of `gazeauKlauderSpan`. -/
theorem one_mem_wotClosure_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ}
    (hh : StrictMono h) {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    (1 : H →L[ℂ] H) ∈ wotClosureSubmodule (gazeauKlauderSpan b h ρ R) :=
  ultraweakClosureSubmodule_le_wotClosureSubmodule _
    (one_mem_ultraweakClosure_gazeauKlauderProj b hh hR hρ_int hρ_pos)
private lemma star_mem_gazeauKlauderSpan (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) (ρ : ℝ → ℝ)
    (R : ℝ) {B : H →L[ℂ] H} (hB : B ∈ gazeauKlauderSpan b h ρ R) :
    star B ∈ gazeauKlauderSpan b h ρ R := by
  induction hB using Submodule.span_induction with
  | mem _ hT => obtain ⟨x, hx, y, rfl⟩ := hT
                rw [(isSelfAdjoint_gazeauKlauderProj b h ρ R x y).star_eq]
                exact gazeauKlauderProj_mem_span b h ρ y hx
  | zero => simp
  | add _ _ _ _ hX hY => rw [star_add]; exact add_mem hX hY
  | smul c _ _ hX => rw [star_smul]; exact Submodule.smul_mem _ (star c) hX
/-- The ultraweak closure of `gazeauKlauderSpan` is an operator system. -/
theorem isOperatorSystem_ultraweakClosure_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ}
    (hh : StrictMono h) {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    PaperLib.Submodule.IsOperatorSystem
      (QuantumInfo.ultraweakClosureSubmodule (gazeauKlauderSpan b h ρ R)) := by
  refine ⟨one_mem_ultraweakClosure_gazeauKlauderProj b hh hR hρ_int hρ_pos, fun A hA ↦ ?_⟩
  rw [QuantumInfo.mem_ultraweakClosureSubmodule_iff] at hA ⊢
  change star (ContinuousLinearMapUltraweak.ofCLM A) ∈ closure _
  refine (closure_minimal (fun _ h ↦ ?_) (isClosed_closure.preimage continuous_star)) hA
  rcases h with ⟨B, hB, rfl⟩
  exact subset_closure ⟨star B, star_mem_gazeauKlauderSpan b h ρ R hB, rfl⟩
/-- The WOT closure of `gazeauKlauderSpan` is an operator system. -/
theorem isOperatorSystem_wotClosure_gazeauKlauderProj (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ}
    (hh : StrictMono h) {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    PaperLib.Submodule.IsOperatorSystem
      (wotClosureSubmodule (gazeauKlauderSpan b h ρ R)) := by
  refine ⟨one_mem_wotClosure_gazeauKlauderProj b hh hR hρ_int hρ_pos, fun A hA ↦ ?_⟩
  rw [mem_wotClosureSubmodule_iff] at hA ⊢; rw [wot_star_ofCLM]
  refine (closure_minimal (fun _ h ↦ ?_) (isClosed_closure.preimage continuous_star)) hA
  rcases h with ⟨B, hB, rfl⟩; change star (ContinuousLinearMapWOT.ofCLM B) ∈ closure _
  rw [← wot_star_ofCLM]; exact subset_closure ⟨star B, star_mem_gazeauKlauderSpan b h ρ R hB, rfl⟩
/-- Weak Cesàro convergence of matrix elements of `gazeauKlauderAvgOp` to `gazeauKlauderDiagOp`. -/
theorem tendsto_gazeauKlauderAvgOp_inner (b : HilbertBasis ℕ ℂ H) {h : ℕ → ℝ} (hh : StrictMono h)
    {ρ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (u v : H) : Tendsto (fun L : ℝ ↦ ((2 * L)⁻¹ : ℂ) * ∫ x in (0 : ℝ)..r,
      (gazeauKlauderTau ρ R x : ℂ) * ∫ y in (-L)..L, ⟪u, gazeauKlauderProj b h ρ R x y v⟫_ℂ)
      atTop (𝓝 ⟪u, gazeauKlauderDiagOp b ρ R r v⟫_ℂ) :=
  ((innerApplyRCLM u v).continuous.continuousAt.tendsto.comp
    (tendsto_gazeauKlauderAvgOp_norm b hh hr0 hrR hρ_int hρ_pos)).congr
    fun L ↦ inner_gazeauKlauderAvgOp b h hr0 hrR hρ_int hρ_pos L u v
/-- Weak matrix-element resolution `⟪u, gazeauKlauderDiagOp b ρ R r v⟫_ℂ → ⟪u, v⟫_ℂ` as `r ↗ R`. -/
theorem tendsto_gazeauKlauderDiagOp_inner (b : HilbertBasis ℕ ℂ H) {ρ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (u v : H) :
    Tendsto (fun r : ℝ ↦ ⟪u, gazeauKlauderDiagOp b ρ R r v⟫_ℂ) (𝓝[<] R) (𝓝 ⟪u, v⟫_ℂ) :=
  (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
    (tendsto_gazeauKlauderDiagOp_wot b hR hρ_int hρ_pos)) v u
end Resolution

/-! ### Isometry Pushforward to Closed Subspaces -/

section IsometryPushforward
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugation by a linear isometry `ι : K →ₗᵢ[ℂ] H`, sending `T ↦ ι ∘L T ∘L ι†`. -/
def isometryConjCLM (ι : K →ₗᵢ[ℂ] H) : (K →L[ℂ] K) →L[ℂ] (H →L[ℂ] H) :=
  ι.cornerEmbedding.toContinuousLinearMap
/-- Definitional formula for `isometryConjCLM`. -/
theorem isometryConjCLM_def (ι : K →ₗᵢ[ℂ] H) :
    isometryConjCLM ι = ι.cornerEmbedding.toContinuousLinearMap := (rfl)
/-- Action of `isometryConjCLM`: `isometryConjCLM ι T = ι ∘L T ∘L ι†`. -/
@[simp] theorem isometryConjCLM_apply (ι : K →ₗᵢ[ℂ] H) (T : K →L[ℂ] K) :
    isometryConjCLM ι T = ι.toContinuousLinearMap ∘L T ∘L ι.toContinuousLinearMap.adjoint := by
  rw [isometryConjCLM_def, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.cornerEmbedding_apply, ContinuousLinearMap.compression_def,
    ContinuousLinearMap.adjoint_adjoint]
/-- Pushforward of rank-one operators under `isometryConjCLM`. -/
theorem isometryConjCLM_rankOne (ι : K →ₗᵢ[ℂ] H) (x y : K) :
    isometryConjCLM ι (rankOne ℂ x y) = rankOne ℂ (ι x) (ι y) := by
  rw [isometryConjCLM_apply, rankOne_comp, ContinuousLinearMap.adjoint_adjoint, comp_rankOne]; rfl
/-- The range of `ι : K →ₗᵢ[ℂ] H` from a complete space admits an orthogonal projection. -/
theorem hasOrthogonalProjection_range_linearIsometry (ι : K →ₗᵢ[ℂ] H) :
    (LinearMap.range ι.toLinearMap).HasOrthogonalProjection :=
  have _ : CompleteSpace (LinearMap.range ι.toLinearMap) :=
    ι.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _
/-- Pushing forward `1 : K →L[ℂ] K` yields the orthogonal projection onto `range ι`. -/
theorem isometryConjCLM_one_eq_starProjection (ι : K →ₗᵢ[ℂ] H) :
    isometryConjCLM ι 1 = (have _ := hasOrthogonalProjection_range_linearIsometry ι;
      (LinearMap.range ι.toLinearMap).starProjection) := by
  have _ := hasOrthogonalProjection_range_linearIsometry ι; ext x
  rw [isometryConjCLM_def, LinearIsometry.coe_toContinuousLinearMap, ι.cornerEmbedding_one]
  refine (Submodule.eq_starProjection_of_mem_orthogonal (K := LinearMap.range ι.toLinearMap)
    (u := x) (v := ι (ι.toContinuousLinearMap.adjoint x)) ⟨_, rfl⟩ ?_).symm
  rw [Submodule.mem_orthogonal]; rintro _ ⟨y, rfl⟩
  change ⟪ι.toContinuousLinearMap y,
    x - ι.toContinuousLinearMap (ι.toContinuousLinearMap.adjoint x)⟫_ℂ = 0
  rw [inner_sub_right, LinearIsometry.coe_toContinuousLinearMap, ι.inner_map_map,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, sub_self]

/-- Ultraweak continuity of `isometryConjCLM`. -/
theorem tendsto_isometryConj_ultraweak (ι : K →ₗᵢ[ℂ] H) {α : Type*} {l : Filter α}
    {f : α → ContinuousLinearMapUltraweak ℂ K K} {A : ContinuousLinearMapUltraweak ℂ K K}
    (hf : Tendsto f l (𝓝 A)) :
    Tendsto (fun a ↦ ContinuousLinearMapUltraweak.ofCLM (isometryConjCLM ι (f a).toCLM))
      l (𝓝 (ContinuousLinearMapUltraweak.ofCLM (isometryConjCLM ι A.toCLM))) := by
  rw [ContinuousLinearMapUltraweak.tendsto_iff_forall_tsum_inner_apply_tendsto] at hf ⊢; intro ξ η
  have hnorm : ‖ι.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ (by simp)
  have adjNorm (x : H) : ‖ι.toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ :=
    (ι.toContinuousLinearMap.adjoint.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) hnorm)
  let ξ' : ℓ²(ℕ, K) := ⟨fun n ↦ ι.toContinuousLinearMap.adjoint (ξ n),
    (lp.memℓp ξ).mono' fun n ↦ adjNorm (ξ n)⟩
  let η' : ℓ²(ℕ, K) := ⟨fun n ↦ ι.toContinuousLinearMap.adjoint (η n),
    (lp.memℓp η).mono' fun n ↦ adjNorm (η n)⟩
  have heq (T : K →L[ℂ] K) (n : ℕ) :
      ⟪η n, isometryConjCLM ι T (ξ n)⟫_ℂ = ⟪η' n, T (ξ' n)⟫_ℂ := by
    rw [isometryConjCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left]
  simp only [heq]; exact hf ξ' η'
/-- WOT continuity of `isometryConjCLM`. -/
theorem tendsto_isometryConj_wot (ι : K →ₗᵢ[ℂ] H) {α : Type*} {l : Filter α}
    {f : α → K →WOT[ℂ] K} {A : K →WOT[ℂ] K} (hf : Tendsto f l (𝓝 A)) :
    Tendsto (fun a ↦ ContinuousLinearMapWOT.ofCLM (isometryConjCLM ι (f a).toCLM))
      l (𝓝 (ContinuousLinearMapWOT.ofCLM (isometryConjCLM ι A.toCLM))) := by
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto] at hf ⊢; intro x y
  have heq (T : K →WOT[ℂ] K) : ⟪y, ContinuousLinearMapWOT.ofCLM (isometryConjCLM ι T.toCLM) x⟫_ℂ =
      ⟪ι.toContinuousLinearMap.adjoint y, T (ι.toContinuousLinearMap.adjoint x)⟫_ℂ := by
    rw [ContinuousLinearMapWOT.ofCLM_apply, isometryConjCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]; rfl
  simp only [heq]; exact hf (ι.toContinuousLinearMap.adjoint x) (ι.toContinuousLinearMap.adjoint y)
/-- Pushing forward ultraweak closure membership along `isometryConjCLM`. -/
theorem isometryConj_mem_ultraweakClosure_of_mem (ι : K →ₗᵢ[ℂ] H)
    {V : Submodule ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K}
    (hT : T ∈ QuantumInfo.ultraweakClosureSubmodule V) : isometryConjCLM ι T ∈
      QuantumInfo.ultraweakClosureSubmodule (V.map (isometryConjCLM ι).toLinearMap) := by
  rw [QuantumInfo.mem_ultraweakClosureSubmodule_iff] at hT ⊢
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_iff_continuousAt.mpr
    fun _ ↦ tendsto_isometryConj_ultraweak ι continuousAt_id) ⟨_, hT, rfl⟩)
  rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨isometryConjCLM ι B, Submodule.mem_map_of_mem hB, rfl⟩
/-- Pushing forward WOT closure membership along `isometryConjCLM`. -/
theorem isometryConj_mem_wotClosure_of_mem (ι : K →ₗᵢ[ℂ] H)
    {V : Submodule ℂ (K →L[ℂ] K)} {T : K →L[ℂ] K} (hT : T ∈ wotClosureSubmodule V) :
    isometryConjCLM ι T ∈ wotClosureSubmodule (V.map (isometryConjCLM ι).toLinearMap) := by
  rw [mem_wotClosureSubmodule_iff] at hT ⊢
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_iff_continuousAt.mpr
    fun _ ↦ tendsto_isometryConj_wot ι continuousAt_id) ⟨_, hT, rfl⟩)
  rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨isometryConjCLM ι B, Submodule.mem_map_of_mem hB, rfl⟩
/-- Orthogonal projection `P_{range ι}` lies in ultraweak closure of pushed-forward `V`. -/
theorem starProjection_mem_ultraweakClosure_of_isometry (ι : K →ₗᵢ[ℂ] H)
    {V : Submodule ℂ (K →L[ℂ] K)} (h1 : (1 : K →L[ℂ] K) ∈ QuantumInfo.ultraweakClosureSubmodule V) :
    (have _ := hasOrthogonalProjection_range_linearIsometry ι;
      (LinearMap.range ι.toLinearMap).starProjection) ∈
      QuantumInfo.ultraweakClosureSubmodule (V.map (isometryConjCLM ι).toLinearMap) :=
  isometryConjCLM_one_eq_starProjection ι ▸ isometryConj_mem_ultraweakClosure_of_mem ι h1
/-- Orthogonal projection `P_{range ι}` lies in WOT closure of pushed-forward `V`. -/
theorem starProjection_mem_wotClosure_of_isometry (ι : K →ₗᵢ[ℂ] H)
    {V : Submodule ℂ (K →L[ℂ] K)} (h1 : (1 : K →L[ℂ] K) ∈ wotClosureSubmodule V) :
    (have _ := hasOrthogonalProjection_range_linearIsometry ι;
      (LinearMap.range ι.toLinearMap).starProjection) ∈
      wotClosureSubmodule (V.map (isometryConjCLM ι).toLinearMap) :=
  isometryConjCLM_one_eq_starProjection ι ▸ isometryConj_mem_wotClosure_of_mem ι h1
/-- Orthogonal projection onto `range ι` lies in ultraweak closure of conjugated GK span. -/
theorem starProjection_mem_ultraweakClosure_gazeauKlauderProj_of_isometry (ι : K →ₗᵢ[ℂ] H)
    (b : HilbertBasis ℕ ℂ K) {h : ℕ → ℝ} (hh : StrictMono h) {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    (have _ := hasOrthogonalProjection_range_linearIsometry ι;
      (LinearMap.range ι.toLinearMap).starProjection) ∈ QuantumInfo.ultraweakClosureSubmodule
        ((gazeauKlauderSpan b h ρ R).map (isometryConjCLM ι).toLinearMap) :=
  starProjection_mem_ultraweakClosure_of_isometry ι
    (one_mem_ultraweakClosure_gazeauKlauderProj b hh hR hρ_int hρ_pos)
/-- Orthogonal projection onto `range ι` lies in WOT closure of conjugated GK span. -/
theorem starProjection_mem_wotClosure_gazeauKlauderProj_of_isometry (ι : K →ₗᵢ[ℂ] H)
    (b : HilbertBasis ℕ ℂ K) {h : ℕ → ℝ} (hh : StrictMono h) {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) :
    (have _ := hasOrthogonalProjection_range_linearIsometry ι;
      (LinearMap.range ι.toLinearMap).starProjection) ∈
      wotClosureSubmodule ((gazeauKlauderSpan b h ρ R).map (isometryConjCLM ι).toLinearMap) :=
  starProjection_mem_wotClosure_of_isometry ι
    (one_mem_wotClosure_gazeauKlauderProj b hh hR hρ_int hρ_pos)
end IsometryPushforward

/-! ### Concrete Witness on `ℓ²(ℕ, ℂ)` -/

section Witness
/-- Concrete Gazeau–Klauder witness on `lp (fun _ : ℕ ↦ ℂ) 2` (`R = 1`, `ρ = 1`, `h k = k`). -/
theorem witness_l2_gazeauKlauder :
    let H := lp (fun _ : ℕ ↦ ℂ) 2; let b : HilbertBasis ℕ ℂ H := default
    let ρ : ℝ → ℝ := fun _ ↦ 1; let h : ℕ → ℝ := fun k ↦ (k : ℝ)
    (∀ k : ℕ, gazeauKlauderMoment ρ 1 k = ((k : ℝ) + 1)⁻¹) ∧
      ‖gazeauKlauderVec b h ρ 1 (1 / 2) 0‖ = 1 ∧
      (1 : H →L[ℂ] H) ∈ QuantumInfo.ultraweakClosureSubmodule (gazeauKlauderSpan b h ρ 1) ∧
      diagUnitary b h 1 (gazeauKlauderVec b h ρ 1 (1 / 2) 0) =
        gazeauKlauderVec b h ρ 1 (1 / 2) 1 := by
  intro H b ρ h
  have hρ_int : IntegrableOn ρ (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hρ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ t := fun _ _ ↦ one_pos
  exact ⟨fun k ↦ by
    rw [gazeauKlauderMoment_def]; simp only [ρ, one_mul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]; simp,
    norm_gazeauKlauderVec b h 0 one_pos hρ_int hρ_pos ⟨by norm_num, by norm_num⟩,
    one_mem_ultraweakClosure_gazeauKlauderProj b Nat.strictMono_cast one_pos hρ_int hρ_pos,
    by simpa using diagUnitary_apply_gazeauKlauderVec b h ρ 1 (1 / 2) 0 1⟩
end Witness

end InnerProductSpace
