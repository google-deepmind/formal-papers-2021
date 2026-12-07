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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Cliques in GIRGs: Non-Geometric Integrals & Convergence (`arxiv-2106.01875`)

This module formalizes the non-geometric asymptotic clique integral $J^{\mathrm{NG}}$, its
truncation $J^{\mathrm{NG}}(\varepsilon)$ and remainder $R^{\mathrm{NG}}(\varepsilon)$, the torus
marginal star bound, and the convergence and threshold sharpness of $J^{\mathrm{NG}}$ in the
non-geometric regime $k > 2 / (3 - \tau)$ (Lemma 5(i)) under standard Lean axioms for
`arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*, R. Michielan,
C. Stegehuis).

## Main declarations

* **Non-geometric integral carriers and truncations**: `girgNGMeasure`, `girgNGMeasure_def`,
  `girgNGIntegrand`, `girgNGIntegrand_def`, `girgNGIntegrand_nonneg`, `measurable_girgNGIntegrand`,
  `girgJNGLintegral`, `girgJNGLintegral_def`, `girgJNG`, `girgJNG_def`, `girgNGTruncSet`,
  `girgNGTruncSet_def`, `mem_girgNGTruncSet`, `measurableSet_girgNGTruncSet`, `girgJNGTrunc`,
  `girgJNGTrunc_def`, `girgJNGRem`, `girgJNGRem_def`.
* **Torus marginal star bound and convergence of $J^{\mathrm{NG}}$**:
  `torus_integral_girgConnProb_bounds`, `lemma_integralconvergence_ng`,
  `integrable_girgNGIntegrand`, `girgJNG_pos`, `girgJNG_eq_add_trunc_rem`,
  `girgJNGTrunc_antitone`, `tendsto_girgJNGTrunc`, `tendsto_girgJNGRem`,
  `girgJNGLintegral_eq_top_of_le`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``, Section 4.1 (`J^{\mathrm{NG}}(\varepsilon)`, `R^{\mathrm{NG}}(\varepsilon)`):
  `girgNGMeasure`, `girgNGIntegrand`, `girgJNGLintegral`, `girgJNG`, `girgNGTruncSet`,
  `girgJNGTrunc`, `girgJNGRem`.
- ``(i) (``):
  `torus_integral_girgConnProb_bounds`, `lemma_integralconvergence_ng`,
  `integrable_girgNGIntegrand`, `girgJNG_pos`, `girgJNGLintegral_eq_top_of_le`.
- Section 4.1 (``): `girgJNG_eq_add_trunc_rem`, `girgJNGTrunc_antitone`,
  `tendsto_girgJNGTrunc`, `tendsto_girgJNGRem`.

## Formalization Notes

None for the integral definitions and Lemma 5(i) convergence criteria in this module (the Pareto
normalizing prefactor discrepancy in ``(i) is formalized in
`RescaledLimitsNG.lean` and `ErrataTotal.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Non-Geometric Integral Carriers and Truncations -/

/-- Product measure $\bigotimes_{i=1}^k \mathrm{Leb}|_{(0, \infty)} \otimes
\bigotimes_{i=1}^k \mathrm{Haar}(\mathbb{T}^d)$ underlying $J^{\mathrm{NG}}$. -/
def girgNGMeasure (d k : ℕ) : Measure ((Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))) :=
  (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi (0 : ℝ))).prod
    (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))

/-- Definitional unfolding of `girgNGMeasure`. -/
theorem girgNGMeasure_def (d k : ℕ) :
    girgNGMeasure d k =
      (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi (0 : ℝ))).prod
        (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) := by rfl

/-- Non-geometric clique integrand $(y_1 \cdots y_k)^{-\tau} \prod_{i < j}
\min((y_i y_j / \|x_i - x_j\|^d)^\gamma, 1)$. -/
def girgNGIntegrand (d : ℕ) (τ γ : ℝ) (k : ℕ)
    (yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))) : ℝ :=
  (∏ i : Fin k, (yx.1 i) ^ (-τ)) *
    ∏ p ∈ girgOffDiagPairs k, girgConnProb d γ 1 (yx.1 p.1) (yx.1 p.2) ‖yx.2 p.1 - yx.2 p.2‖

/-- Definitional unfolding of `girgNGIntegrand`. -/
theorem girgNGIntegrand_def (d : ℕ) (τ γ : ℝ) (k : ℕ)
    (yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))) :
    girgNGIntegrand d τ γ k yx = (∏ i : Fin k, (yx.1 i) ^ (-τ)) *
      ∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ 1 (yx.1 p.1) (yx.1 p.2) ‖yx.2 p.1 - yx.2 p.2‖ := by rfl

/-- When all weight coordinates `yx.1 i` are nonnegative, `girgNGIntegrand` is nonnegative. -/
theorem girgNGIntegrand_nonneg (d : ℕ) (τ γ : ℝ) {k : ℕ}
    {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))} (hy : ∀ i : Fin k, 0 ≤ yx.1 i) :
    0 ≤ girgNGIntegrand d τ γ k yx := by
  rw [girgNGIntegrand_def]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) (-τ))
    (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)

/-- `girgNGIntegrand` is jointly measurable. -/
@[fun_prop]
theorem measurable_girgNGIntegrand (d : ℕ) (τ γ : ℝ) (k : ℕ) :
    Measurable (girgNGIntegrand d τ γ k) := by
  have hEq : girgNGIntegrand d τ γ k = fun yx ↦ (∏ i : Fin k, (yx.1 i) ^ (-τ)) *
      ∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ 1 (yx.1 p.1) (yx.1 p.2) ‖yx.2 p.1 - yx.2 p.2‖ :=
    funext (girgNGIntegrand_def d τ γ k)
  rw [hEq]
  exact (Finset.measurable_prod _ fun i _ ↦
    (((measurable_pi_apply i).comp measurable_fst).pow_const (-τ))).mul
    (measurable_girgTupleProd γ 1)

/-- Extended nonnegative Lebesgue integral form of $J^{\mathrm{NG}}$. -/
def girgJNGLintegral (d : ℕ) (τ γ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ yx, ENNReal.ofReal (girgNGIntegrand d τ γ k yx) ∂girgNGMeasure d k

/-- Definitional unfolding of `girgJNGLintegral`. -/
theorem girgJNGLintegral_def (d : ℕ) (τ γ : ℝ) (k : ℕ) :
    girgJNGLintegral d τ γ k =
      ∫⁻ yx, ENNReal.ofReal (girgNGIntegrand d τ γ k yx) ∂girgNGMeasure d k := by rfl

/-- Real-valued Bochner integral $J^{\mathrm{NG}}$. -/
def girgJNG (d : ℕ) (τ γ : ℝ) (k : ℕ) : ℝ :=
  ∫ yx, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k

/-- Definitional unfolding of `girgJNG`. -/
theorem girgJNG_def (d : ℕ) (τ γ : ℝ) (k : ℕ) :
    girgJNG d τ γ k = ∫ yx, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k := by rfl

/-- Compact weight truncation set $\{ (y, x) \mid \forall i, y_i \in [\varepsilon, 1 / \varepsilon]
\}$ for $J^{\mathrm{NG}}(\varepsilon)$. -/
def girgNGTruncSet (d k : ℕ) (ε : ℝ) : Set ((Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))) :=
  {yx | ∀ i : Fin k, yx.1 i ∈ Set.Icc ε (1 / ε)}

/-- Definitional unfolding of `girgNGTruncSet`. -/
theorem girgNGTruncSet_def (d k : ℕ) (ε : ℝ) :
    girgNGTruncSet d k ε = {yx | ∀ i : Fin k, yx.1 i ∈ Set.Icc ε (1 / ε)} := by rfl

@[simp, grind =]
theorem mem_girgNGTruncSet {d k : ℕ} {ε : ℝ}
    {yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))} :
    yx ∈ girgNGTruncSet d k ε ↔ ∀ i : Fin k, yx.1 i ∈ Set.Icc ε (1 / ε) := by rfl

/-- `girgNGTruncSet` is measurable. -/
theorem measurableSet_girgNGTruncSet (d k : ℕ) (ε : ℝ) :
    MeasurableSet (girgNGTruncSet d k ε) := by
  have hEq : girgNGTruncSet d k ε = ⋂ i : Fin k,
      (fun yx : (Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d)) ↦ yx.1 i) ⁻¹'
        Set.Icc ε (1 / ε) := by
    ext yx; simp [girgNGTruncSet_def]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage ((measurable_pi_apply i).comp measurable_fst)

/-- Truncated non-geometric clique integral $J^{\mathrm{NG}}(\varepsilon)$. -/
def girgJNGTrunc (d : ℕ) (τ γ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  ∫ yx in girgNGTruncSet d k ε, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k

/-- Definitional unfolding of `girgJNGTrunc`. -/
theorem girgJNGTrunc_def (d : ℕ) (τ γ : ℝ) (k : ℕ) (ε : ℝ) :
    girgJNGTrunc d τ γ k ε =
      ∫ yx in girgNGTruncSet d k ε, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k := by rfl

/-- Remainder non-geometric clique integral $R^{\mathrm{NG}}(\varepsilon)$ outside
`girgNGTruncSet d k ε`. -/
def girgJNGRem (d : ℕ) (τ γ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  ∫ yx in (girgNGTruncSet d k ε)ᶜ, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k

/-- Definitional unfolding of `girgJNGRem`. -/
theorem girgJNGRem_def (d : ℕ) (τ γ : ℝ) (k : ℕ) (ε : ℝ) :
    girgJNGRem d τ γ k ε =
      ∫ yx in (girgNGTruncSet d k ε)ᶜ, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k := by rfl

/-- `girgNGMeasure d k` is $\sigma$-finite. -/
instance instSigmaFiniteGirgNGMeasure (d k : ℕ) : SigmaFinite (girgNGMeasure d k) := by
  rw [girgNGMeasure_def]; infer_instance

private lemma ae_pos_pi_Ioi (k : ℕ) :
    ∀ᵐ y : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ i : Fin k, 0 < y i := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  have hsub : {y : Fin k → ℝ | ¬ 0 < y i} ⊆
      Set.univ.pi (Function.update (fun _ : Fin k ↦ Set.univ) i (Set.Ioi (0 : ℝ))ᶜ) := by
    intro y hy j
    by_cases hj : j = i
    · subst hj; simpa [Function.update_self] using hy
    · simp [Function.update_of_ne hj]
  refine measure_mono_null hsub ?_
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self, Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self,
    measure_empty]

private lemma ae_pos_girgNGMeasure (d k : ℕ) :
    ∀ᵐ yx ∂girgNGMeasure d k, ∀ i : Fin k, 0 < yx.1 i := by
  rw [girgNGMeasure_def]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_pos_pi_Ioi k)

private lemma ae_nonneg_girgNGIntegrand (d : ℕ) (τ γ : ℝ) (k : ℕ) :
    0 ≤ᵐ[girgNGMeasure d k] girgNGIntegrand d τ γ k :=
  (ae_pos_girgNGMeasure d k).mono fun _ hy ↦
    girgNGIntegrand_nonneg d τ γ (fun i ↦ (hy i).le)

/-! ### 2. Torus Marginal Star Bound and Convergence of $J^{\mathrm{NG}}$ -/

private lemma girgConnProb_eq_one_of_pow_le {d : ℕ} {γ w₁ w₂ r : ℝ} (hγ : 0 ≤ γ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hr : 0 ≤ r) (hle : r ^ d ≤ w₁ * w₂) :
    girgConnProb d γ 1 w₁ w₂ r = 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [girgConnProb_def]
  · rw [girgConnProb_of_pos hw₁ hw₂ zero_lt_one hr_pos, one_mul]
    exact min_eq_right (Real.one_le_rpow ((one_le_div (pow_pos hr_pos d)).mpr hle) hγ)

private lemma unitAddTorus_volume_real_norm_le_ge {d : ℕ} (hd : 0 < d) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1 / 2) :
    r ^ d ≤ (volume : Measure (UnitAddTorus (Fin d))).real
      {z : UnitAddTorus (Fin d) | ‖z‖ ≤ r} := by
  let B : Set (UnitAddTorus (Fin d)) :=
    Set.univ.pi fun _ : Fin d ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 r
  have hB_vol : (volume : Measure (UnitAddTorus (Fin d))).real B = r ^ d := by
    rw [unitAddTorus_volume_real_box (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      (fun _ ↦ ⟨hr₀, hr₁.trans (by norm_num)⟩) (fun _ ↦ hr₀)]
    simp [sub_zero]
  have hsub : B ⊆ {z : UnitAddTorus (Fin d) | ‖z‖ ≤ r} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq, show ‖z‖ = ‖z - 0‖ by simp, unitAddTorus_norm_sub_eq_sup' hd z 0]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    obtain ⟨t, ht, htz⟩ := hz j trivial
    change ‖z j - ((0 : ℝ) : UnitAddCircle)‖ ≤ r
    rw [← htz, unitAddCircle_norm_sub_eq_min ⟨ht.1, ht.2.trans (hr₁.trans (by norm_num))⟩
      ⟨le_rfl, zero_le_one⟩, sub_zero, abs_of_nonneg ht.1,
      min_eq_left (by linarith [ht.2] : t ≤ 1 - t)]
    exact ht.2
  rw [← hB_vol]
  exact measureReal_mono hsub

private lemma rpow_inv_natCast_pow {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    (x ^ (1 / (d : ℝ))) ^ d = x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hd_ne, Real.rpow_one]

private lemma pow_rpow_inv_natCast {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    (x ^ d) ^ (1 / (d : ℝ)) = x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hd_ne, Real.rpow_one]

/-- Torus marginal star bound: for $d > 0$, $\gamma > 1$, and $u \ge 0$, the Haar integral of
`girgConnProb d γ 1 u 1 ‖z‖` over `UnitAddTorus (Fin d)` is comparable to $\min(1, u)$ up to
explicit positive constants depending only on $(d, \gamma)$. -/
theorem torus_integral_girgConnProb_bounds {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 1 < γ)
    {u : ℝ} (hu : 0 ≤ u) :
    (2⁻¹ : ℝ) ^ d * min 1 u ≤
        ∫ z : UnitAddTorus (Fin d), girgConnProb d γ 1 u 1 ‖z‖ ∧
      (∫ z : UnitAddTorus (Fin d), girgConnProb d γ 1 u 1 ‖z‖) ≤
        (2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 u := by
  set f : UnitAddTorus (Fin d) → ℝ := fun z ↦ girgConnProb d γ 1 u 1 ‖z‖
  have hf_meas : Measurable f := (measurable_girgConnProb d γ 1).comp
    (measurable_const.prodMk (measurable_const.prodMk continuous_norm.measurable))
  have hf_int : Integrable f volume := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (girgConnProb_nonneg ..)]; exact girgConnProb_le_one ..)
  constructor
  · rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp only [min_eq_right zero_le_one, mul_zero]
      exact integral_nonneg fun _ ↦ girgConnProb_nonneg ..
    · set v := min 1 u
      have hv₀ : 0 < v := lt_min zero_lt_one hu_pos
      have hv₁ : v ≤ 1 := min_le_left 1 u
      set r := v ^ (1 / (d : ℝ)) / 2
      have hr₀ : 0 ≤ r := by positivity
      have hr₁ : r ≤ 1 / 2 := by
        have hpow1 : v ^ (1 / (d : ℝ)) ≤ 1 := Real.rpow_le_one hv₀.le hv₁ (by positivity)
        dsimp only [r]; linarith
      let S : Set (UnitAddTorus (Fin d)) := {z | ‖z‖ ≤ r}
      have hS_meas : MeasurableSet S :=
        isClosed_le continuous_norm continuous_const |>.measurableSet
      have hf_on_S : ∀ z ∈ S, 1 ≤ f z := fun z hz ↦ by
        have hpow_pos : 0 ≤ v ^ (1 / (d : ℝ)) := Real.rpow_nonneg hv₀.le _
        have hpow : ‖z‖ ^ d ≤ u * 1 := by
          calc ‖z‖ ^ d ≤ r ^ d := pow_le_pow_left₀ (norm_nonneg z) hz d
            _ ≤ (v ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ hr₀ (by dsimp only [r]; linarith) d
            _ = v := rpow_inv_natCast_pow hv₀.le hd
            _ ≤ u * 1 := by simp [v]
        exact (girgConnProb_eq_one_of_pow_le (by linarith) hu zero_le_one (norm_nonneg z) hpow).ge
      calc (2⁻¹ : ℝ) ^ d * v = r ^ d := by
            dsimp [r]; rw [div_eq_mul_inv, mul_pow, rpow_inv_natCast_pow hv₀.le hd, mul_comm]
        _ ≤ (volume : Measure (UnitAddTorus (Fin d))).real S :=
            unitAddTorus_volume_real_norm_le_ge hd hr₀ hr₁
        _ = ∫ _ in S, (1 : ℝ) := by simp
        _ ≤ ∫ z in S, f z :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hf_int.integrableOn
              hS_meas hf_on_S
        _ ≤ ∫ z, f z :=
            setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ girgConnProb_nonneg ..)
  · rcases le_or_gt 1 u with hu1 | hu1
    · rw [min_eq_left hu1, mul_one]
      have h1 : ∫ z, f z ≤ ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) :=
        integral_mono hf_int (integrable_const 1) fun _ ↦ girgConnProb_le_one ..
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
        calc (1 : ℝ) = 1 ^ d := (one_pow d).symm
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ zero_le_one (by norm_num) d
      have h3 : 1 ≤ γ / (γ - 1) := (one_le_div (by linarith)).mpr (by linarith)
      calc ∫ z, f z ≤ 1 := by simpa using h1
        _ ≤ (2 : ℝ) ^ d * (γ / (γ - 1)) := one_le_mul_of_one_le_of_one_le h2 h3
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [min_eq_right zero_le_one, mul_zero]
        have hnull : (volume : Measure (UnitAddTorus (Fin d))) {z | z ≠ 0}ᶜ = 0 := by
          have hsub : ({z : UnitAddTorus (Fin d) | z ≠ 0}ᶜ : Set (UnitAddTorus (Fin d))) ⊆
              {z | ‖z‖ ≤ 0} := by intro z hz; simp_all
          refine measure_mono_null hsub ((measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp ?_)
          exact le_antisymm ((unitAddTorus_volume_real_norm_le hd le_rfl).trans
            (by simp [zero_pow hd.ne'])) measureReal_nonneg
        have hae : f =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_iff.mpr hnull] with z hz
          dsimp [f]
          rw [girgConnProb_of_pos le_rfl zero_le_one zero_lt_one (norm_pos_iff.mpr hz)]
          simp [Real.zero_rpow (by linarith : γ ≠ 0)]
        rw [integral_congr_ae hae]; simp
      · rw [min_eq_right hu1.le]
        rw [hf_int.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun _ ↦ girgConnProb_nonneg ..)
          (ae_of_all _ fun _ ↦ girgConnProb_le_one ..)]
        let g₁ : ℝ → ℝ := fun t ↦ (volume : Measure (UnitAddTorus (Fin d))).real {z | t ≤ f z}
        let g₂ : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ d * u * t ^ (-(1 / γ))
        have hg₁_anti : Antitone g₁ := fun t₁ t₂ ht ↦
          measureReal_mono fun z (hz : t₂ ≤ f z) ↦ ht.trans hz
        have hg₁_int : IntegrableOn g₁ (Set.Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg₁_anti.intervalIntegrable
        have hexp : -1 < -(1 / γ) := by
          have hlt : 1 / γ < 1 := (div_lt_one (by linarith)).mpr hγ
          linarith
        have hg₂_i : IntervalIntegrable g₂ volume 0 1 :=
          (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul ((2 : ℝ) ^ d * u)
        have hg₂_int : IntegrableOn g₂ (Set.Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg₂_i
        have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g₁ t ≤ g₂ t := fun t ht ↦ by
          have ht₀ : 0 < t := ht.1
          set r := (u * t ^ (-(1 / γ))) ^ (1 / (d : ℝ))
          have hr₀ : 0 ≤ r := by positivity
          have hsub : {z : UnitAddTorus (Fin d) | t ≤ f z} ⊆ {z | ‖z‖ ≤ r} := fun z hz ↦ by
            rw [Set.mem_ofPred_eq] at hz ⊢
            by_cases hzn : ‖z‖ = 0
            · rw [hzn]; exact hr₀
            · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hzn)
              change t ≤ girgConnProb d γ 1 u 1 ‖z‖ at hz
              rw [girgConnProb_of_pos hu zero_le_one zero_lt_one hzpos, mul_one,
                one_mul] at hz
              have hle1 : t ≤ (u / ‖z‖ ^ d) ^ γ := hz.trans (min_le_left _ _)
              have hle2 : t ^ (1 / γ) ≤ u / ‖z‖ ^ d := by
                calc t ^ (1 / γ) ≤ ((u / ‖z‖ ^ d) ^ γ) ^ (1 / γ) :=
                      Real.rpow_le_rpow ht₀.le hle1 (by positivity)
                  _ = u / ‖z‖ ^ d := by
                      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith),
                        Real.rpow_one]
              have hzd_pos : 0 < ‖z‖ ^ d := pow_pos hzpos d
              have ht_pos : 0 < t ^ (1 / γ) := Real.rpow_pos_of_pos ht₀ _
              have hle3 : ‖z‖ ^ d ≤ u * t ^ (-(1 / γ)) := by
                rw [Real.rpow_neg ht₀.le, ← div_eq_mul_inv, le_div_iff₀ ht_pos, mul_comm]
                exact (le_div_iff₀ hzd_pos).mp hle2
              calc ‖z‖ = (‖z‖ ^ d) ^ (1 / (d : ℝ)) := (pow_rpow_inv_natCast hzpos.le hd).symm
                _ ≤ r := Real.rpow_le_rpow hzd_pos.le hle3 (by positivity)
          calc g₁ t ≤ (volume : Measure (UnitAddTorus (Fin d))).real {z | ‖z‖ ≤ r} :=
                measureReal_mono hsub
            _ ≤ (min 1 (2 * r)) ^ d := unitAddTorus_volume_real_norm_le hd hr₀
            _ ≤ (2 * r) ^ d := pow_le_pow_left₀ (le_min zero_le_one (by positivity))
                (min_le_right _ _) d
            _ = g₂ t := by
                dsimp [g₂, r]
                rw [mul_pow, rpow_inv_natCast_pow (by positivity) hd, mul_assoc]
        calc ∫ t in Set.Ioc 0 1, g₁ t ≤ ∫ t in Set.Ioc 0 1, g₂ t :=
              setIntegral_mono_on hg₁_int hg₂_int measurableSet_Ioc hle
          _ = ∫ t in (0 : ℝ)..1, g₂ t := (intervalIntegral.integral_of_le zero_le_one).symm
          _ = (2 : ℝ) ^ d * u * ∫ t in (0 : ℝ)..1, t ^ (-(1 / γ)) := by
              dsimp [g₂]; exact intervalIntegral.integral_const_mul _ _
          _ = (2 : ℝ) ^ d * u *
              ((1 ^ (-(1 / γ) + 1) - 0 ^ (-(1 / γ) + 1)) / (-(1 / γ) + 1)) := by
              rw [integral_rpow (Or.inl hexp)]
          _ = (2 : ℝ) ^ d * (γ / (γ - 1)) * u := by
              rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
              have hγ_ne : γ ≠ 0 := by linarith
              have hγ1_ne : γ - 1 ≠ 0 := by linarith
              calc (2 : ℝ) ^ d * u * (1 / (-(1 / γ) + 1))
                  = (2 : ℝ) ^ d * (γ / (γ - 1)) * u := by
                    have hden : -(1 / γ) + 1 = (γ - 1) / γ := by field_simp [hγ_ne]; ring
                    rw [hden, one_div_div]; ring

private lemma girgConnProb_mul_one (d : ℕ) (γ : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (r : ℝ) :
    girgConnProb d γ 1 y₁ y₂ r = girgConnProb d γ 1 (y₁ * y₂) 1 r := by
  simp [girgConnProb_def, max_eq_left hy₁, max_eq_left hy₂, max_eq_left (mul_nonneg hy₁ hy₂)]

private lemma lintegral_torus_girgConnProb_sub_le {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 1 < γ)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (x₀ : UnitAddTorus (Fin d)) :
    (∫⁻ z : UnitAddTorus (Fin d),
        ENNReal.ofReal (girgConnProb d γ 1 y₁ y₂ ‖x₀ - z‖)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 (y₁ * y₂)) := by
  have hrew : (fun z : UnitAddTorus (Fin d) ↦
        ENNReal.ofReal (girgConnProb d γ 1 y₁ y₂ ‖x₀ - z‖)) =
      fun z ↦ ENNReal.ofReal (girgConnProb d γ 1 (y₁ * y₂) 1 ‖z - x₀‖) := by
    ext z; rw [girgConnProb_mul_one d γ hy₁ hy₂, norm_sub_rev]
  rw [hrew, lintegral_sub_right_eq_self
    (fun z : UnitAddTorus (Fin d) ↦ ENNReal.ofReal (girgConnProb d γ 1 (y₁ * y₂) 1 ‖z‖)) x₀]
  have hf_meas : Measurable (fun z : UnitAddTorus (Fin d) ↦
      girgConnProb d γ 1 (y₁ * y₂) 1 ‖z‖) :=
    (measurable_girgConnProb d γ 1).comp
      (measurable_const.prodMk (measurable_const.prodMk continuous_norm.measurable))
  have hf_int : Integrable (fun z : UnitAddTorus (Fin d) ↦
      girgConnProb d γ 1 (y₁ * y₂) 1 ‖z‖) volume :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (girgConnProb_nonneg ..)]; exact girgConnProb_le_one ..)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ girgConnProb_nonneg ..)]
  exact ENNReal.ofReal_le_ofReal
    (torus_integral_girgConnProb_bounds hd hγ (mul_nonneg hy₁ hy₂)).2

private lemma girgTupleProd_ennreal_le_star (d : ℕ) (γ : ℝ) {k : ℕ} (i₀ : Fin k)
    (y : Fin k → ℝ) (x : Fin k → UnitAddTorus (Fin d)) :
    ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖) ≤
      ∏ j : {j : Fin k // j ≠ i₀},
        ENNReal.ofReal (girgConnProb d γ 1 (y i₀) (y j.1) ‖x i₀ - x j.1‖) := by
  let e : {j : Fin k // j ≠ i₀} ↪ Fin k × Fin k :=
    { toFun := fun j ↦ if i₀ < j.1 then (i₀, j.1) else (j.1, i₀)
      inj' := fun j₁ j₂ hEq ↦ Subtype.ext <| by
        dsimp only at hEq
        split_ifs at hEq with h1 h2 h2
        · exact (Prod.mk.inj hEq).2
        · exact (j₂.2 (Prod.mk.inj hEq).1.symm).elim
        · exact (j₁.2 (Prod.mk.inj hEq).1).elim
        · exact (Prod.mk.inj hEq).1 }
  have hsub : Finset.univ.map e ⊆ girgOffDiagPairs k := fun p hp ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
    rw [mem_girgOffDiagPairs]
    change (if i₀ < j.1 then (i₀, j.1) else (j.1, i₀)).1 <
      (if i₀ < j.1 then (i₀, j.1) else (j.1, i₀)).2
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) j.2
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ girgConnProb_nonneg ..]
  calc (∏ p ∈ girgOffDiagPairs k,
          ENNReal.ofReal (girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖))
      ≤ ∏ p ∈ Finset.univ.map e,
          ENNReal.ofReal (girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖) :=
        Finset.prod_le_prod_of_subset_of_le_one hsub fun p _ _ ↦ by
          simpa using ENNReal.ofReal_le_ofReal (girgConnProb_le_one ..)
    _ = ∏ j : {j : Fin k // j ≠ i₀},
          ENNReal.ofReal (girgConnProb d γ 1 (y i₀) (y j.1) ‖x i₀ - x j.1‖) := by
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [e, Function.Embedding.coeFn_mk]
        by_cases hlt : i₀ < j.1
        · simp [hlt]
        · simp [hlt, girgConnProb_symm, norm_sub_rev]

private lemma measurable_torus_star_prod (d : ℕ) (γ : ℝ) {k : ℕ} (i₀ : Fin k) (y : Fin k → ℝ) :
    Measurable (fun p : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) ↦
      ∏ j : {j : Fin k // j ≠ i₀},
        ENNReal.ofReal (girgConnProb d γ 1 (y i₀) (y j.1) ‖p.1 - p.2 j‖)) := by
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  simp_rw [← dist_eq_norm]
  have hfst : Measurable
      (fun p : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) ↦ p.1) :=
    measurable_fst
  have hsnd : Measurable
      (fun p : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) ↦ p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact ((measurable_girgConnProb d γ 1).comp (measurable_const.prodMk (measurable_const.prodMk
    (continuous_dist.measurable.comp (hfst.prodMk hsnd))))).ennreal_ofReal

private lemma lintegral_torus_girgTupleProd_le {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 1 < γ)
    {k : ℕ} (i₀ : Fin k) {y : Fin k → ℝ} (hy : ∀ i, 0 ≤ y i) :
    (∫⁻ x : Fin k → UnitAddTorus (Fin d), ENNReal.ofReal
        (∏ p ∈ girgOffDiagPairs k, girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖)
        ∂Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) ≤
      ∏ j : {j : Fin k // j ≠ i₀},
        ENNReal.ofReal ((2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 (y i₀ * y j.1)) := by
  let μT : Measure (UnitAddTorus (Fin d)) := volume
  have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ μT) i₀
  let F : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) → ℝ≥0∞ :=
    fun p ↦ ∏ j : {j : Fin k // j ≠ i₀},
      ENNReal.ofReal (girgConnProb d γ 1 (y i₀) (y j.1) ‖p.1 - p.2 j‖)
  have hF_meas : Measurable F := measurable_torus_star_prod d γ i₀ y
  have hdom : ∀ x : Fin k → UnitAddTorus (Fin d),
      ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
        girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖) ≤
      F (Equiv.piSplitAt i₀ (fun _ ↦ UnitAddTorus (Fin d)) x) :=
    girgTupleProd_ennreal_le_star d γ i₀ y
  calc _ ≤ ∫⁻ x, F (Equiv.piSplitAt i₀ (fun _ ↦ UnitAddTorus (Fin d)) x)
          ∂Measure.pi fun _ : Fin k ↦ μT := lintegral_mono hdom
    _ = ∫⁻ p, F p ∂μT.prod (Measure.pi fun _ : {j : Fin k // j ≠ i₀} ↦ μT) :=
          hmp.lintegral_comp hF_meas
    _ = ∫⁻ x₀ : UnitAddTorus (Fin d),
          (∫⁻ x', F (x₀, x') ∂Measure.pi fun _ : {j : Fin k // j ≠ i₀} ↦ μT) ∂μT :=
          lintegral_prod F hF_meas.aemeasurable
    _ ≤ ∫⁻ _ : UnitAddTorus (Fin d),
          (∏ j : {j : Fin k // j ≠ i₀},
            ENNReal.ofReal ((2 : ℝ) ^ d * (γ / (γ - 1)) * min 1 (y i₀ * y j.1))) ∂μT := by
          refine lintegral_mono fun x₀ ↦ ?_
          have h1d : ∀ j : {j : Fin k // j ≠ i₀}, Measurable (fun z : UnitAddTorus (Fin d) ↦
              ENNReal.ofReal (girgConnProb d γ 1 (y i₀) (y j.1) ‖x₀ - z‖)) := fun j ↦ by
            simp_rw [← dist_eq_norm]
            exact ((measurable_girgConnProb d γ 1).comp (measurable_const.prodMk
              (measurable_const.prodMk (continuous_dist.measurable.comp
                (measurable_const.prodMk measurable_id))))).ennreal_ofReal
          rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ μT) h1d]
          exact Finset.prod_le_prod fun j _ ↦
            lintegral_torus_girgConnProb_sub_le hd hγ (hy i₀) (hy j.1) x₀
    _ = _ := by simp [μT]

private lemma card_ne_fin {k : ℕ} (i₀ : Fin k) :
    Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
  rw [Fintype.card_subtype_compl (fun j : Fin k ↦ j = i₀)]
  simp [Fintype.card_unique]

/-- Lemma 5(i): in the non-geometric regime $k > 2 / (3 - \tau)$ with $d > 0$, $\tau \in (2, 3)$,
and $\gamma > 1$, the non-geometric clique integral $J^{\mathrm{NG}}$ is finite. -/
theorem lemma_integralconvergence_ng {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    girgJNGLintegral d τ γ k < ⊤ := by
  have hk_gt2 : (2 : ℝ) < (k : ℝ) := by
    have hmul : 2 < (k : ℝ) * (3 - τ) := (div_lt_iff₀ (by linarith)).mp hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hk₁ : 1 ≤ k := by
    have hk_nat : 2 < k := by exact_mod_cast hk_gt2
    omega
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μY : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ ν
  let μX : Measure (Fin k → UnitAddTorus (Fin d)) :=
    Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))
  set C_hi : ℝ := (2 : ℝ) ^ d * (γ / (γ - 1))
  have hC_pos : 0 < C_hi := mul_pos (by positivity) (div_pos (by linarith) (by linarith))
  rw [girgJNGLintegral_def, girgNGMeasure_def, lintegral_prod _
    (measurable_girgNGIntegrand d τ γ k).ennreal_ofReal.aemeasurable]
  let H : (Fin k → ℝ) → ℝ≥0∞ := fun y ↦
    ∫⁻ x, ENNReal.ofReal (girgNGIntegrand d τ γ k (y, x)) ∂μX
  have hH_meas : Measurable H :=
    (measurable_girgNGIntegrand d τ γ k).ennreal_ofReal.lintegral_prod_right'
  let A : Fin k → Set (Fin k → ℝ) := fun i₀ ↦ {y | 0 < y i₀ ∧ ∀ j : Fin k, y i₀ ≤ y j}
  have hcover : ∀ᵐ y ∂μY, H y ≤ ∑ i₀ : Fin k, (A i₀).indicator H y := by
    filter_upwards [ae_pos_pi_Ioi k] with y hy
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ y hne
    have hyA : y ∈ A i₀ := ⟨hy i₀, fun j ↦ hmin j (Finset.mem_univ j)⟩
    calc H y = (A i₀).indicator H y := (Set.indicator_of_mem hyA H).symm
      _ ≤ ∑ i : Fin k, (A i).indicator H y :=
          Finset.single_le_sum (f := fun i ↦ (A i).indicator H y) (fun _ _ ↦ zero_le)
            (Finset.mem_univ i₀)
  have hA_meas : ∀ i₀ : Fin k, MeasurableSet (A i₀) := fun i₀ ↦ by
    have hEq : A i₀ = (fun y : Fin k → ℝ ↦ y i₀) ⁻¹' Set.Ioi 0 ∩
        ⋂ j : Fin k, {y : Fin k → ℝ | y i₀ ≤ y j} := by
      ext y; simp [A]
    rw [hEq]
    exact (measurableSet_Ioi.preimage (measurable_pi_apply i₀)).inter
      (MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_apply i₀) (continuous_apply j) |>.measurableSet)
  refine (lintegral_mono_ae hcover).trans_lt ?_
  rw [lintegral_finsetSum Finset.univ fun i₀ _ ↦ hH_meas.indicator (hA_meas i₀)]
  refine ENNReal.sum_lt_top.mpr fun i₀ _ ↦ ?_
  have hmpY := TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ ν) i₀
  let G : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) → ℝ≥0∞ := fun q ↦
    (Set.Ioi (0 : ℝ)).indicator (fun y₀ ↦ ENNReal.ofReal (y₀ ^ (-τ))) q.1 *
      ∏ j : {j : Fin k // j ≠ i₀},
        (Set.Ici q.1).indicator (fun t ↦ ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (q.1 * t))))
          (q.2 j)
  have hG_meas : Measurable G := by
    refine (((measurable_id.pow_const (-τ)).ennreal_ofReal.indicator measurableSet_Ioi).comp
      measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦ ?_)
    have hc1 : Continuous (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦ q.1) := continuous_fst
    have hc2 : Continuous (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦ q.2 j) :=
      (continuous_apply j).comp continuous_snd
    have hset : MeasurableSet {q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) | q.1 ≤ q.2 j} :=
      (isClosed_le hc1 hc2).measurableSet
    have htj : Measurable (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦ q.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have hval : Measurable (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦
        ENNReal.ofReal ((q.2 j) ^ (-τ) * (C_hi * min 1 (q.1 * q.2 j)))) :=
      ((htj.pow_const (-τ)).mul
        (measurable_const.mul (measurable_const.min (measurable_fst.mul htj)))).ennreal_ofReal
    have hite : (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦
          (Set.Ici q.1).indicator
            (fun t ↦ ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (q.1 * t)))) (q.2 j)) =
        fun q ↦ if q.1 ≤ q.2 j then
          ENNReal.ofReal ((q.2 j) ^ (-τ) * (C_hi * min 1 (q.1 * q.2 j))) else 0 := by
      ext q; simp [Set.indicator_apply]
    rw [hite]; exact Measurable.ite hset hval measurable_const
  have hdomY : ∀ y : Fin k → ℝ, (A i₀).indicator H y ≤
      G (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) y) := fun y ↦ by
    by_cases hyA : y ∈ A i₀
    · rw [Set.indicator_of_mem hyA]
      have hy_nn : ∀ j : Fin k, 0 ≤ y j := fun j ↦ (hyA.1.trans_le (hyA.2 j)).le
      have hH_split : H y = (∏ i : Fin k, ENNReal.ofReal ((y i) ^ (-τ))) *
          ∫⁻ x, ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
            girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖) ∂μX := by
        dsimp only [H]
        have hrew : (fun x : Fin k → UnitAddTorus (Fin d) ↦
              ENNReal.ofReal (girgNGIntegrand d τ γ k (y, x))) =
            fun x ↦ (∏ i : Fin k, ENNReal.ofReal ((y i) ^ (-τ))) *
              ENNReal.ofReal (∏ p ∈ girgOffDiagPairs k,
                girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖) := by
          ext x
          rw [girgNGIntegrand_def, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
            Real.rpow_nonneg (hy_nn i) _), ENNReal.ofReal_prod_of_nonneg
            (fun i _ ↦ Real.rpow_nonneg (hy_nn i) _)]
        simp_rw [hrew]
        exact lintegral_const_mul _ (((measurable_girgTupleProd γ 1).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal)
      rw [hH_split]
      refine (mul_le_mul_right (lintegral_torus_girgTupleProd_le hd hγ i₀ hy_nn) _).trans_eq ?_
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i : Fin k ↦ ENNReal.ofReal ((y i) ^ (-τ))) i₀,
        mul_assoc, ← Finset.prod_mul_distrib]
      change ENNReal.ofReal ((y i₀) ^ (-τ)) *
          (∏ j : {j : Fin k // j ≠ i₀}, ENNReal.ofReal ((y j.1) ^ (-τ)) *
            ENNReal.ofReal (C_hi * min 1 (y i₀ * y j.1))) =
        (Set.Ioi (0 : ℝ)).indicator (fun y₀ ↦ ENNReal.ofReal (y₀ ^ (-τ))) (y i₀) *
          ∏ j : {j : Fin k // j ≠ i₀},
            (Set.Ici (y i₀)).indicator
              (fun t ↦ ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y i₀ * t)))) (y j.1)
      rw [Set.indicator_of_mem hyA.1]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (hyA.2 j.1),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hy_nn j.1) _)]
    · rw [Set.indicator_of_notMem hyA]; exact zero_le
  refine (lintegral_mono hdomY).trans_lt ?_
  rw [hmpY.lintegral_comp hG_meas, lintegral_prod G hG_meas.aemeasurable]
  let inner : ℝ → ℝ≥0∞ := fun y₀ ↦
    ∫⁻ t, (Set.Ici y₀).indicator (fun t ↦ ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y₀ * t)))) t ∂ν
  have hprod_eq : ∀ y₀ : ℝ,
      (∫⁻ y', G (y₀, y') ∂Measure.pi fun _ : {j : Fin k // j ≠ i₀} ↦ ν) =
        (Set.Ioi (0 : ℝ)).indicator (fun t₀ ↦ ENNReal.ofReal (t₀ ^ (-τ))) y₀ *
          inner y₀ ^ (k - 1) := fun y₀ ↦ by
    let f1d : ℝ → ℝ≥0∞ := (Set.Ici y₀).indicator
      (fun t ↦ ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y₀ * t))))
    have hf1d_meas : Measurable f1d :=
      (((measurable_id.pow_const (-τ)).mul (measurable_const.mul
        (measurable_const.min (measurable_const.mul measurable_id)))).ennreal_ofReal).indicator
        measurableSet_Ici
    have hm_prod : Measurable (fun y' : {j : Fin k // j ≠ i₀} → ℝ ↦
        ∏ j : {j : Fin k // j ≠ i₀}, f1d (y' j)) :=
      Finset.measurable_prod _ fun j _ ↦ hf1d_meas.comp (measurable_pi_apply j)
    change (∫⁻ y' : {j : Fin k // j ≠ i₀} → ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun y₀ ↦ ENNReal.ofReal (y₀ ^ (-τ))) y₀ *
          ∏ j : {j : Fin k // j ≠ i₀}, f1d (y' j) ∂Measure.pi fun _ ↦ ν) = _
    rw [lintegral_const_mul _ hm_prod,
      TauCeti.lintegral_fintype_prod_eq_prod (f := fun _ ↦ f1d) (fun _ ↦ ν) (fun _ ↦ hf1d_meas)]
    simp [inner, f1d, card_ne_fin i₀]
  simp_rw [hprod_eq]
  have hinner_Ioi : ∀ {y₀ : ℝ}, 0 < y₀ → inner y₀ =
      ∫⁻ t in Set.Ioi y₀, ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y₀ * t))) ∂volume := by
    intro y₀ hy₀
    dsimp only [inner, ν]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hy₀)]
    have hunion : Set.Ici y₀ = {y₀} ∪ Set.Ioi y₀ := by
      ext t
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi,
        le_iff_eq_or_lt, eq_comm]
    rw [hunion]
    exact le_antisymm
      ((lintegral_union_le _ _ _).trans (by
        rw [setLIntegral_measure_zero _ _ (measure_singleton y₀), zero_add]))
      (lintegral_mono_set Set.subset_union_right)
  have hsplit_dom : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ ({1} ∪ Set.Ioi 1) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · intro ht; rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · exact Or.inl ⟨ht, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hgt)
    · rintro (⟨ht, _⟩ | rfl | ht); exacts [ht, zero_lt_one, zero_lt_one.trans ht]
  have hpart : (volume.restrict (Set.Ioi (0 : ℝ))) =
      volume.restrict (Set.Ioo 0 1 ∪ ({1} ∪ Set.Ioi 1)) := by
    rw [hsplit_dom]
  dsimp only [ν]
  rw [hpart]
  refine ((lintegral_union_le _ _ _).trans
    (add_le_add le_rfl (lintegral_union_le _ _ _))).trans_lt ?_
  rw [setLIntegral_measure_zero _ _ (measure_singleton 1), zero_add]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hle1 : ∀ y₀ ∈ Set.Ioo (0 : ℝ) 1,
        (Set.Ioi (0 : ℝ)).indicator (fun t₀ ↦ ENNReal.ofReal (t₀ ^ (-τ))) y₀ *
          inner y₀ ^ (k - 1) ≤
        ENNReal.ofReal ((C_hi / (τ - 2)) ^ (k - 1) * y₀ ^ ((k : ℝ) * (3 - τ) - 3)) := by
      intro y₀ hy₀
      have hy₀_pos : 0 < y₀ := hy₀.1
      rw [Set.indicator_of_mem hy₀_pos, hinner_Ioi hy₀_pos]
      have hsub1 : ∫⁻ t in Set.Ioi y₀,
            ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y₀ * t))) ∂volume ≤
          ENNReal.ofReal (C_hi / (τ - 2) * y₀ ^ (3 - τ)) := by
        have hint : IntegrableOn (fun t : ℝ ↦ (C_hi * y₀) * t ^ (1 - τ)) (Set.Ioi y₀) volume :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) hy₀_pos).const_mul _
        refine (setLIntegral_mono' measurableSet_Ioi
          (g := fun t : ℝ ↦ ENNReal.ofReal ((C_hi * y₀) * t ^ (1 - τ)))
          fun t (ht : y₀ < t) ↦ ?_).trans ?_
        · have ht_pos : 0 < t := hy₀_pos.trans ht
          refine ENNReal.ofReal_le_ofReal ?_
          calc t ^ (-τ) * (C_hi * min 1 (y₀ * t))
              ≤ t ^ (-τ) * (C_hi * (y₀ * t)) := by
                gcongr; exact min_le_right 1 (y₀ * t)
            _ = (C_hi * y₀) * (t ^ (-τ) * t) := by ring
            _ = (C_hi * y₀) * t ^ (1 - τ) := by
                rw [← Real.rpow_add_one ht_pos.ne']; ring_nf
        · have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi y₀)] fun t : ℝ ↦ (C_hi * y₀) * t ^ (1 - τ) :=
            (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : y₀ < t) ↦
              mul_nonneg (by positivity) (Real.rpow_nonneg (hy₀_pos.trans ht).le _)
          rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith) hy₀_pos]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hpow_eq : y₀ * y₀ ^ (1 - τ + 1) = y₀ ^ (3 - τ) := by
            rw [mul_comm, ← Real.rpow_add_one hy₀_pos.ne']; ring_nf
          have hden1 : 1 - τ + 1 ≠ 0 := by linarith
          have hden2 : τ - 2 ≠ 0 := by linarith
          calc C_hi * y₀ * (-y₀ ^ (1 - τ + 1) / (1 - τ + 1))
              = C_hi / (τ - 2) * (y₀ * y₀ ^ (1 - τ + 1)) := by field_simp [hden1, hden2]; ring
            _ = C_hi / (τ - 2) * y₀ ^ (3 - τ) := by rw [hpow_eq]
      calc ENNReal.ofReal (y₀ ^ (-τ)) *
              (∫⁻ t in Set.Ioi y₀, ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y₀ * t)))) ^ (k - 1)
          ≤ ENNReal.ofReal (y₀ ^ (-τ)) *
              (ENNReal.ofReal (C_hi / (τ - 2) * y₀ ^ (3 - τ))) ^ (k - 1) :=
            mul_le_mul_right (pow_le_pow_left' hsub1 (k - 1)) _
        _ = ENNReal.ofReal ((C_hi / (τ - 2)) ^ (k - 1) * y₀ ^ ((k : ℝ) * (3 - τ) - 3)) := by
            have hdiv_nn : 0 ≤ C_hi / (τ - 2) := div_nonneg hC_pos.le (by linarith)
            rw [← ENNReal.ofReal_pow (mul_nonneg hdiv_nn (Real.rpow_nonneg hy₀_pos.le _)),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hy₀_pos.le _), mul_pow,
              ← Real.rpow_natCast (y₀ ^ (3 - τ)), ← Real.rpow_mul hy₀_pos.le,
              Nat.cast_sub hk₁, Nat.cast_one]
            congr 1
            calc y₀ ^ (-τ) * ((C_hi / (τ - 2)) ^ (k - 1) * y₀ ^ ((3 - τ) * ((k : ℝ) - 1)))
                = (C_hi / (τ - 2)) ^ (k - 1) *
                    (y₀ ^ (-τ) * y₀ ^ ((3 - τ) * ((k : ℝ) - 1))) := by ring
              _ = (C_hi / (τ - 2)) ^ (k - 1) * y₀ ^ ((k : ℝ) * (3 - τ) - 3) := by
                  rw [← Real.rpow_add hy₀_pos]; ring_nf
    have hexp1 : -1 < (k : ℝ) * (3 - τ) - 3 := by
      have hmul : 2 < (k : ℝ) * (3 - τ) := (div_lt_iff₀ (by linarith)).mp hk
      linarith
    have hint1 : IntegrableOn
        (fun y₀ : ℝ ↦ (C_hi / (τ - 2)) ^ (k - 1) * y₀ ^ ((k : ℝ) * (3 - τ) - 3))
        (Set.Ioo 0 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp1).const_mul _
    refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun y₀ : ℝ ↦ ENNReal.ofReal ((C_hi / (τ - 2)) ^ (k - 1) *
        y₀ ^ ((k : ℝ) * (3 - τ) - 3))) hle1).trans_lt ?_
    refine (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint1.2
  · have hle2 : ∀ y₀ ∈ Set.Ioi (1 : ℝ),
        (Set.Ioi (0 : ℝ)).indicator (fun t₀ ↦ ENNReal.ofReal (t₀ ^ (-τ))) y₀ *
          inner y₀ ^ (k - 1) ≤
        ENNReal.ofReal ((C_hi / (τ - 1)) ^ (k - 1) * y₀ ^ (-1 - (k : ℝ) * (τ - 1))) := by
      intro y₀ hy₀
      have hy₀_pos : 0 < y₀ := zero_lt_one.trans hy₀
      rw [Set.indicator_of_mem hy₀_pos, hinner_Ioi hy₀_pos]
      have hsub2 : ∫⁻ t in Set.Ioi y₀,
            ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y₀ * t))) ∂volume ≤
          ENNReal.ofReal (C_hi / (τ - 1) * y₀ ^ (1 - τ)) := by
        have hint : IntegrableOn (fun t : ℝ ↦ C_hi * t ^ (-τ)) (Set.Ioi y₀) volume :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) hy₀_pos).const_mul _
        refine (setLIntegral_mono' measurableSet_Ioi
          (g := fun t : ℝ ↦ ENNReal.ofReal (C_hi * t ^ (-τ)))
          fun t (ht : y₀ < t) ↦ ?_).trans ?_
        · have ht_pos : 0 < t := hy₀_pos.trans ht
          refine ENNReal.ofReal_le_ofReal ?_
          calc t ^ (-τ) * (C_hi * min 1 (y₀ * t))
              ≤ t ^ (-τ) * (C_hi * 1) := by gcongr; exact min_le_left 1 (y₀ * t)
            _ = C_hi * t ^ (-τ) := by ring
        · have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi y₀)] fun t : ℝ ↦ C_hi * t ^ (-τ) :=
            (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : y₀ < t) ↦
              mul_nonneg hC_pos.le (Real.rpow_nonneg (hy₀_pos.trans ht).le _)
          rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith) hy₀_pos]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hden1 : 1 - τ ≠ 0 := by linarith
          have hden2 : τ - 1 ≠ 0 := by linarith
          have hexp_eq : -τ + 1 = 1 - τ := by ring
          rw [hexp_eq]; field_simp [hden1, hden2]; ring
      calc ENNReal.ofReal (y₀ ^ (-τ)) *
              (∫⁻ t in Set.Ioi y₀, ENNReal.ofReal (t ^ (-τ) * (C_hi * min 1 (y₀ * t)))) ^ (k - 1)
          ≤ ENNReal.ofReal (y₀ ^ (-τ)) *
              (ENNReal.ofReal (C_hi / (τ - 1) * y₀ ^ (1 - τ))) ^ (k - 1) :=
            mul_le_mul_right (pow_le_pow_left' hsub2 (k - 1)) _
        _ = ENNReal.ofReal ((C_hi / (τ - 1)) ^ (k - 1) * y₀ ^ (-1 - (k : ℝ) * (τ - 1))) := by
            have hdiv_nn : 0 ≤ C_hi / (τ - 1) := div_nonneg hC_pos.le (by linarith)
            rw [← ENNReal.ofReal_pow (mul_nonneg hdiv_nn (Real.rpow_nonneg hy₀_pos.le _)),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hy₀_pos.le _), mul_pow,
              ← Real.rpow_natCast (y₀ ^ (1 - τ)), ← Real.rpow_mul hy₀_pos.le,
              Nat.cast_sub hk₁, Nat.cast_one]
            congr 1
            calc y₀ ^ (-τ) * ((C_hi / (τ - 1)) ^ (k - 1) * y₀ ^ ((1 - τ) * ((k : ℝ) - 1)))
                = (C_hi / (τ - 1)) ^ (k - 1) *
                    (y₀ ^ (-τ) * y₀ ^ ((1 - τ) * ((k : ℝ) - 1))) := by ring
              _ = (C_hi / (τ - 1)) ^ (k - 1) * y₀ ^ (-1 - (k : ℝ) * (τ - 1)) := by
                  rw [← Real.rpow_add hy₀_pos]; ring_nf
    have hexp2 : -1 - (k : ℝ) * (τ - 1) < -1 := by nlinarith
    have hint2 : IntegrableOn
        (fun y₀ : ℝ ↦ (C_hi / (τ - 1)) ^ (k - 1) * y₀ ^ (-1 - (k : ℝ) * (τ - 1)))
        (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp2 zero_lt_one).const_mul _
    refine (setLIntegral_mono' measurableSet_Ioi
      (g := fun y₀ : ℝ ↦ ENNReal.ofReal ((C_hi / (τ - 1)) ^ (k - 1) *
        y₀ ^ (-1 - (k : ℝ) * (τ - 1)))) hle2).trans_lt ?_
    refine (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint2.2

/-- In the non-geometric regime $k > 2 / (3 - \tau)$, `girgNGIntegrand` is integrable under
`girgNGMeasure`. -/
theorem integrable_girgNGIntegrand {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    Integrable (girgNGIntegrand d τ γ k) (girgNGMeasure d k) := by
  refine ⟨(measurable_girgNGIntegrand d τ γ k).aestronglyMeasurable, ?_⟩
  have hae : (fun yx ↦ ‖girgNGIntegrand d τ γ k yx‖ₑ) =ᵐ[girgNGMeasure d k]
      fun yx ↦ ENNReal.ofReal (girgNGIntegrand d τ γ k yx) :=
    (ae_nonneg_girgNGIntegrand d τ γ k).mono fun _ h ↦ Real.eNorm_eq_ofReal h
  rw [hasFiniteIntegral_def, lintegral_congr_ae hae, ← girgJNGLintegral_def]
  exact lemma_integralconvergence_ng hd hτ₂ hτ₃ hγ hk

/-- In the non-geometric regime $k > 2 / (3 - \tau)$, the asymptotic integral $J^{\mathrm{NG}}$ is
strictly positive. -/
theorem girgJNG_pos {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ)
    {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    0 < girgJNG d τ γ k := by
  have hint := integrable_girgNGIntegrand hd hτ₂ hτ₃ hγ hk
  let B : Set ((Fin k → ℝ) × (Fin k → UnitAddTorus (Fin d))) :=
    (Set.univ.pi fun _ : Fin k ↦ Set.Icc (1 : ℝ) 2) ×ˢ Set.univ
  have hB_meas : MeasurableSet B :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod MeasurableSet.univ
  have hB_vol : (girgNGMeasure d k) B = 1 := by
    rw [girgNGMeasure_def, Measure.prod_prod, Measure.pi_pi]
    have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Icc 1 2) = 1 := by
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (fun (x : ℝ) (hx : x ∈ Set.Icc 1 2) ↦ zero_lt_one.trans_le hx.1),
        Real.volume_Icc]
      norm_num
    simp [h1]
  have hB_fin : (girgNGMeasure d k) B ≠ ⊤ := by rw [hB_vol]; simp
  have hlo : ∀ yx ∈ B, (2 ^ (-τ)) ^ k ≤ girgNGIntegrand d τ γ k yx := fun yx hyx ↦ by
    rw [girgNGIntegrand_def]
    have hconn : ∀ p ∈ girgOffDiagPairs k,
        girgConnProb d γ 1 (yx.1 p.1) (yx.1 p.2) ‖yx.2 p.1 - yx.2 p.2‖ = 1 := fun p _ ↦ by
      have hp1 : 1 ≤ yx.1 p.1 := (hyx.1 p.1 trivial).1
      have hp2 : 1 ≤ yx.1 p.2 := (hyx.1 p.2 trivial).1
      have hr1 : ‖yx.2 p.1 - yx.2 p.2‖ ≤ 1 :=
        (unitAddTorus_norm_sub_le_half hd _ _).trans (by norm_num)
      have hpow : ‖yx.2 p.1 - yx.2 p.2‖ ^ d ≤ yx.1 p.1 * yx.1 p.2 := by
        calc ‖yx.2 p.1 - yx.2 p.2‖ ^ d ≤ 1 ^ d := pow_le_pow_left₀ (norm_nonneg _) hr1 d
          _ = 1 := one_pow d
          _ ≤ yx.1 p.1 * yx.1 p.2 := one_le_mul_of_one_le_of_one_le hp1 hp2
      exact girgConnProb_eq_one_of_pow_le (by linarith) (zero_le_one.trans hp1)
        (zero_le_one.trans hp2) (norm_nonneg _) hpow
    rw [Finset.prod_eq_one hconn, mul_one]
    have hpow_prod : (2 ^ (-τ) : ℝ) ^ k = ∏ _ : Fin k, (2 ^ (-τ) : ℝ) := by simp
    rw [hpow_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hyx.1 i trivial).1)
        (hyx.1 i trivial).2 (by linarith)
  have hc_pos : 0 < (2 ^ (-τ) : ℝ) ^ k := by positivity
  rw [girgJNG_def]
  calc 0 < (2 ^ (-τ) : ℝ) ^ k := hc_pos
    _ = ∫ _ in B, (2 ^ (-τ) : ℝ) ^ k ∂girgNGMeasure d k := by
          rw [setIntegral_const, measureReal_def, hB_vol, ENNReal.toReal_one, one_smul]
    _ ≤ ∫ yx in B, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k :=
          setIntegral_mono_on (integrableOn_const (hs := hB_fin)) hint.integrableOn hB_meas hlo
    _ ≤ ∫ yx, girgNGIntegrand d τ γ k yx ∂girgNGMeasure d k :=
          setIntegral_le_integral hint (ae_nonneg_girgNGIntegrand d τ γ k)

/-- Decomposition $J^{\mathrm{NG}} = J^{\mathrm{NG}}(\varepsilon) + R^{\mathrm{NG}}(\varepsilon)$.
-/
theorem girgJNG_eq_add_trunc_rem {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) (ε : ℝ) :
    girgJNG d τ γ k = girgJNGTrunc d τ γ k ε + girgJNGRem d τ γ k ε := by
  rw [girgJNG_def, girgJNGTrunc_def, girgJNGRem_def]
  exact (integral_add_compl (measurableSet_girgNGTruncSet d k ε)
    (integrable_girgNGIntegrand hd hτ₂ hτ₃ hγ hk)).symm

/-- Monotonicity of $J^{\mathrm{NG}}(\varepsilon)$: smaller $\varepsilon > 0$ enlarges
$[\varepsilon, 1 / \varepsilon]^k$ and increases $J^{\mathrm{NG}}(\varepsilon)$. -/
theorem girgJNGTrunc_antitone {d : ℕ} {τ γ : ℝ} {k : ℕ}
    (hint : Integrable (girgNGIntegrand d τ γ k) (girgNGMeasure d k)) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    girgJNGTrunc d τ γ k ε₂ ≤ girgJNGTrunc d τ γ k ε₁ := by
  rw [girgJNGTrunc_def, girgJNGTrunc_def]
  have hsub : girgNGTruncSet d k ε₂ ⊆ girgNGTruncSet d k ε₁ := fun yx hyx i ↦
    ⟨hε.trans (hyx i).1, (hyx i).2.trans (one_div_le_one_div_of_le hε₁ hε)⟩
  exact setIntegral_mono_set hint.integrableOn
    (ae_restrict_of_ae (ae_nonneg_girgNGIntegrand d τ γ k)) hsub.eventuallySubset

/-- As $\varepsilon \to 0^+$, $J^{\mathrm{NG}}(\varepsilon) \to J^{\mathrm{NG}}$. -/
theorem tendsto_girgJNGTrunc {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    Filter.Tendsto (girgJNGTrunc d τ γ k) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (girgJNG d τ γ k)) := by
  have hint := integrable_girgNGIntegrand hd hτ₂ hτ₃ hγ hk
  have hrew : girgJNGTrunc d τ γ k = fun ε ↦
      ∫ yx, (girgNGTruncSet d k ε).indicator (girgNGIntegrand d τ γ k) yx ∂girgNGMeasure d k := by
    ext ε; rw [girgJNGTrunc_def, integral_indicator (measurableSet_girgNGTruncSet d k ε)]
  rw [hrew, girgJNG_def]
  refine tendsto_integral_filter_of_dominated_convergence (girgNGIntegrand d τ γ k)
    (Filter.Eventually.of_forall fun ε ↦
      ((measurable_girgNGIntegrand d τ γ k).indicator
        (measurableSet_girgNGTruncSet d k ε)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ε ↦
      (ae_nonneg_girgNGIntegrand d τ γ k).mono fun yx hnn ↦ by
        by_cases hmem : yx ∈ girgNGTruncSet d k ε
        · simp [hmem, Real.norm_of_nonneg hnn]
        · simpa [hmem] using hnn)
    hint ?_
  filter_upwards [ae_pos_girgNGMeasure d k] with yx hyx
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), yx ∈ girgNGTruncSet d k ε := by
    rw [show (fun ε ↦ yx ∈ girgNGTruncSet d k ε) =
        fun ε ↦ ∀ i : Fin k, yx.1 i ∈ Set.Icc ε (1 / ε) from rfl, Filter.eventually_all]
    intro i
    have hhi : 0 < min (yx.1 i) (1 / yx.1 i) := lt_min (hyx i) (one_div_pos.mpr (hyx i))
    filter_upwards [Ioo_mem_nhdsGT hhi] with ε hε
    exact ⟨(hε.2.trans_le (min_le_left _ _)).le,
      (le_div_iff₀ hε.1).mpr ((mul_comm ε (yx.1 i)) ▸
        (le_div_iff₀ (hyx i)).mp (hε.2.le.trans (min_le_right _ _)))⟩
  exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ (Set.indicator_of_mem hε _).symm)

/-- As $\varepsilon \to 0^+$, $R^{\mathrm{NG}}(\varepsilon) \to 0$. -/
theorem tendsto_girgJNGRem {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ) (hτ₃ : τ < 3)
    (hγ : 1 < γ) {k : ℕ} (hk : (k : ℝ) > 2 / (3 - τ)) :
    Filter.Tendsto (girgJNGRem d τ γ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hrew : girgJNGRem d τ γ k = fun ε ↦ girgJNG d τ γ k - girgJNGTrunc d τ γ k ε := by
    ext ε; linarith [girgJNG_eq_add_trunc_rem hd hτ₂ hτ₃ hγ hk ε]
  rw [hrew]
  have hsub := (tendsto_const_nhds (x := girgJNG d τ γ k)).sub
    (tendsto_girgJNGTrunc hd hτ₂ hτ₃ hγ hk)
  rwa [sub_self] at hsub

/-- Threshold sharpness for Lemma 5(i): when $1 \le k$ and $k \le 2 / (3 - \tau)$ with $d > 0$,
$\tau \in (2, 3)$, and $\gamma > 1$, the non-geometric integral $J^{\mathrm{NG}}$ diverges to
$\infty$. -/
theorem girgJNGLintegral_eq_top_of_le {d : ℕ} (hd : 0 < d) {τ γ : ℝ} (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) (hk : (k : ℝ) ≤ 2 / (3 - τ)) :
    girgJNGLintegral d τ γ k = ⊤ := by
  let i₀ : Fin k := ⟨0, hk₁⟩
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μY : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ ν
  let μX : Measure (Fin k → UnitAddTorus (Fin d)) :=
    Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))
  let μT : Measure (UnitAddTorus (Fin d)) := volume
  have hmpX := TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ μT) i₀
  have hmpY := TauCeti.measurePreserving_piSplitAt (fun _ : Fin k ↦ ν) i₀
  rw [girgJNGLintegral_def, girgNGMeasure_def, lintegral_prod _
    (measurable_girgNGIntegrand d τ γ k).ennreal_ofReal.aemeasurable]
  let rad : ℝ → ℝ := fun y₀ ↦ (y₀ ^ 2) ^ (1 / (d : ℝ)) / 2
  have hX_lb : ∀ y : Fin k → ℝ, y i₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∀ j : {j : Fin k // j ≠ i₀}, y j.1 ∈ Set.Ioc (y i₀) (2 * y i₀)) →
      ENNReal.ofReal (((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ) *
        ((2⁻¹ : ℝ) ^ d * (y i₀) ^ 2) ^ (k - 1)) ≤
        ∫⁻ x, ENNReal.ofReal (girgNGIntegrand d τ γ k (y, x)) ∂μX := by
    intro y hy₀ hyj
    have hy₀_pos : 0 < y i₀ := hy₀.1
    have hy_nn : ∀ a : Fin k, 0 ≤ y a := fun a ↦ by
      by_cases ha : a = i₀
      · subst ha; exact hy₀_pos.le
      · exact (hy₀_pos.trans (hyj ⟨a, ha⟩).1).le
    have hrad₀ : 0 ≤ rad (y i₀) := by dsimp [rad]; positivity
    have hrad₁ : rad (y i₀) ≤ 1 / 2 := by
      have hsq1 : (y i₀) ^ 2 ≤ 1 := by nlinarith [hy₀.1, hy₀.2]
      have hrp1 : ((y i₀) ^ 2) ^ (1 / (d : ℝ)) ≤ 1 :=
        Real.rpow_le_one (sq_nonneg _) hsq1 (by positivity)
      dsimp [rad]; linarith
    let BX : UnitAddTorus (Fin d) → Set ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) :=
      fun x₀ ↦ Set.univ.pi fun _ ↦ {z : UnitAddTorus (Fin d) | ‖z - x₀‖ ≤ rad (y i₀)}
    let FX : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) → ℝ≥0∞ :=
      fun p ↦ (BX p.1).indicator (fun _ ↦ ENNReal.ofReal
        (((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ))) p.2
    have hFX_meas : Measurable FX := by
      have hset : MeasurableSet
          {p : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) |
            p.2 ∈ BX p.1} := by
        have hEq : {p : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) |
            p.2 ∈ BX p.1} = ⋂ j : {j : Fin k // j ≠ i₀},
              {p | ‖p.2 j - p.1‖ ≤ rad (y i₀)} := by ext p; simp [BX]
        rw [hEq]
        refine MeasurableSet.iInter fun j ↦ ?_
        have hc : Continuous
            (fun p : UnitAddTorus (Fin d) × ({j : Fin k // j ≠ i₀} → UnitAddTorus (Fin d)) ↦
              ‖p.2 j - p.1‖) :=
          continuous_norm.comp (((continuous_apply j).comp continuous_snd).sub continuous_fst)
        exact (isClosed_le hc continuous_const).measurableSet
      have hite : FX = Set.indicator {p | p.2 ∈ BX p.1} (fun _ ↦ ENNReal.ofReal
          (((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ))) := by
        ext p; by_cases hp : p.2 ∈ BX p.1 <;> simp [FX, hp]
      rw [hite]; exact measurable_const.indicator hset
    have hptX : ∀ x : Fin k → UnitAddTorus (Fin d),
        FX (Equiv.piSplitAt i₀ (fun _ ↦ UnitAddTorus (Fin d)) x) ≤
          ENNReal.ofReal (girgNGIntegrand d τ γ k (y, x)) := fun x ↦ by
      change (BX (x i₀)).indicator (fun _ ↦ ENNReal.ofReal
        (((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ)))
        (fun j : {j : Fin k // j ≠ i₀} ↦ x j.1) ≤ _
      by_cases hxB : (fun j : {j : Fin k // j ≠ i₀} ↦ x j.1) ∈ BX (x i₀)
      · rw [Set.indicator_of_mem hxB]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [girgNGIntegrand_def]
        have hnorm_a : ∀ a : Fin k, ‖x a - x i₀‖ ≤ rad (y i₀) := fun a ↦ by
          by_cases ha : a = i₀
          · subst ha; simp [hrad₀]
          · exact hxB ⟨a, ha⟩ trivial
        have hconn : ∀ p ∈ girgOffDiagPairs k,
            girgConnProb d γ 1 (y p.1) (y p.2) ‖x p.1 - x p.2‖ = 1 := fun p _ ↦ by
          have htri : ‖x p.1 - x p.2‖ ≤ ((y i₀) ^ 2) ^ (1 / (d : ℝ)) := by
            calc ‖x p.1 - x p.2‖ = ‖(x p.1 - x i₀) - (x p.2 - x i₀)‖ := by abel_nf
              _ ≤ ‖x p.1 - x i₀‖ + ‖x p.2 - x i₀‖ := norm_sub_le _ _
              _ ≤ rad (y i₀) + rad (y i₀) := add_le_add (hnorm_a p.1) (hnorm_a p.2)
              _ = ((y i₀) ^ 2) ^ (1 / (d : ℝ)) := by dsimp [rad]; ring
          have hy_ge : ∀ a : Fin k, y i₀ ≤ y a := fun a ↦ by
            by_cases ha : a = i₀
            · subst ha; exact le_rfl
            · exact (hyj ⟨a, ha⟩).1.le
          have hpow : ‖x p.1 - x p.2‖ ^ d ≤ y p.1 * y p.2 := by
            calc ‖x p.1 - x p.2‖ ^ d ≤ (((y i₀) ^ 2) ^ (1 / (d : ℝ))) ^ d :=
                  pow_le_pow_left₀ (norm_nonneg _) htri d
              _ = (y i₀) ^ 2 := rpow_inv_natCast_pow (sq_nonneg _) hd
              _ = y i₀ * y i₀ := sq (y i₀)
              _ ≤ y p.1 * y p.2 := mul_le_mul (hy_ge p.1) (hy_ge p.2) hy₀_pos.le (hy_nn p.1)
          exact girgConnProb_eq_one_of_pow_le (by linarith) (hy_nn p.1) (hy_nn p.2)
            (norm_nonneg _) hpow
        rw [Finset.prod_eq_one hconn, mul_one,
          Fintype.prod_eq_mul_prod_subtype_ne (fun a : Fin k ↦ (y a) ^ (-τ)) i₀, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy₀_pos.le _)
        have hpow_ne : ((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) =
            ∏ _ : {j : Fin k // j ≠ i₀}, ((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) := by
          simp [card_ne_fin i₀]
        rw [hpow_ne]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
        have hle_j : (2 * y i₀) ^ (-τ) ≤ (y j.1) ^ (-τ) :=
          Real.rpow_le_rpow_of_nonpos (hy₀_pos.trans (hyj j).1) (hyj j).2 (by linarith)
        rwa [Real.mul_rpow zero_le_two hy₀_pos.le] at hle_j
      · rw [Set.indicator_of_notMem hxB]; exact zero_le
    have hball_lb : ∀ x₀ : UnitAddTorus (Fin d),
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ d * (y i₀) ^ 2) ≤
          μT {z : UnitAddTorus (Fin d) | ‖z - x₀‖ ≤ rad (y i₀)} := fun x₀ ↦ by
      have hshift : μT {z : UnitAddTorus (Fin d) | ‖z - x₀‖ ≤ rad (y i₀)} =
          μT {z : UnitAddTorus (Fin d) | ‖z‖ ≤ rad (y i₀)} := by
        have hmp_sub := measurePreserving_sub_right μT x₀
        rw [← hmp_sub.measure_preimage
          (isClosed_le continuous_norm continuous_const).measurableSet.nullMeasurableSet]
        rfl
      rw [hshift]
      have hreal := unitAddTorus_volume_real_norm_le_ge hd hrad₀ hrad₁
      have hrad_pow : (rad (y i₀)) ^ d = (2⁻¹ : ℝ) ^ d * (y i₀) ^ 2 := by
        dsimp [rad]
        rw [div_eq_mul_inv, mul_pow, rpow_inv_natCast_pow (sq_nonneg _) hd, mul_comm]
      rw [hrad_pow, measureReal_def] at hreal
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    have hcoeff_nn : 0 ≤ ((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ) := by
      positivity
    calc _ = ENNReal.ofReal (((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ)) *
              (ENNReal.ofReal ((2⁻¹ : ℝ) ^ d * (y i₀) ^ 2)) ^ (k - 1) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hcoeff_nn]
      _ ≤ ∫⁻ x₀ : UnitAddTorus (Fin d),
            (∫⁻ x', FX (x₀, x') ∂Measure.pi fun _ : {j : Fin k // j ≠ i₀} ↦ μT) ∂μT := by
            have hconst : ∫⁻ _ : UnitAddTorus (Fin d),
                ENNReal.ofReal (((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ)) *
                  (ENNReal.ofReal ((2⁻¹ : ℝ) ^ d * (y i₀) ^ 2)) ^ (k - 1) ∂μT =
                ENNReal.ofReal (((2 ^ (-τ) : ℝ) * (y i₀) ^ (-τ)) ^ (k - 1) * (y i₀) ^ (-τ)) *
                  (ENNReal.ofReal ((2⁻¹ : ℝ) ^ d * (y i₀) ^ 2)) ^ (k - 1) := by simp [μT]
            rw [← hconst]
            refine lintegral_mono fun x₀ ↦ ?_
            have hBX_meas : MeasurableSet (BX x₀) := MeasurableSet.univ_pi fun _ ↦
              isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
                continuous_const |>.measurableSet
            dsimp only [FX]
            rw [lintegral_indicator hBX_meas, setLIntegral_const, Measure.pi_pi]
            simp only [Finset.prod_const, Finset.card_univ, card_ne_fin i₀]
            exact mul_le_mul_right (pow_le_pow_left' (hball_lb x₀) (k - 1)) _
      _ = ∫⁻ p, FX p ∂μT.prod (Measure.pi fun _ : {j : Fin k // j ≠ i₀} ↦ μT) :=
            (lintegral_prod FX hFX_meas.aemeasurable).symm
      _ = ∫⁻ x, FX (Equiv.piSplitAt i₀ (fun _ ↦ UnitAddTorus (Fin d)) x) ∂μX :=
            (hmpX.lintegral_comp hFX_meas).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (girgNGIntegrand d τ γ k (y, x)) ∂μX := lintegral_mono hptX
  set c_pos : ℝ := ((2 ^ (-τ) : ℝ) * (2⁻¹ : ℝ) ^ d) ^ (k - 1)
  have hc_pos : 0 < c_pos := by dsimp [c_pos]; positivity
  let GY : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) → ℝ≥0∞ := fun q ↦
    (Set.Ioo (0 : ℝ) (1 / 2)).indicator
      (fun y₀ ↦ ENNReal.ofReal (c_pos * y₀ ^ ((k : ℝ) * (3 - τ) - 3 - (k - 1 : ℕ)))) q.1 *
      ∏ j : {j : Fin k // j ≠ i₀}, (Set.Ioc q.1 (2 * q.1)).indicator 1 (q.2 j)
  have hGY_meas : Measurable GY := by
    refine (((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal.indicator
      measurableSet_Ioo).comp measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦ ?_)
    have hset : MeasurableSet
        {q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) | q.1 < q.2 j ∧ q.2 j ≤ 2 * q.1} := by
      have hEq : {q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) | q.1 < q.2 j ∧ q.2 j ≤ 2 * q.1} =
          {q | q.1 < q.2 j} ∩ {q | q.2 j ≤ 2 * q.1} := rfl
      rw [hEq]
      have hc1 : Continuous (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦ q.1) := continuous_fst
      have hc2 : Continuous (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦ q.2 j) :=
        (continuous_apply j).comp continuous_snd
      exact (isOpen_lt hc1 hc2).measurableSet.inter
        (isClosed_le hc2 (continuous_const.mul hc1)).measurableSet
    have hite : (fun q : ℝ × ({j : Fin k // j ≠ i₀} → ℝ) ↦
          (Set.Ioc q.1 (2 * q.1)).indicator (1 : ℝ → ℝ≥0∞) (q.2 j)) =
        Set.indicator {q | q.1 < q.2 j ∧ q.2 j ≤ 2 * q.1} 1 := by
      ext q; simp [Set.indicator_apply, Set.mem_Ioc]
    rw [hite]; exact measurable_const.indicator hset
  have hptY : ∀ y : Fin k → ℝ, GY (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) y) ≤
      ∫⁻ x, ENNReal.ofReal (girgNGIntegrand d τ γ k (y, x)) ∂μX := fun y ↦ by
    change (Set.Ioo (0 : ℝ) (1 / 2)).indicator
        (fun y₀ ↦ ENNReal.ofReal (c_pos * y₀ ^ ((k : ℝ) * (3 - τ) - 3 - (k - 1 : ℕ)))) (y i₀) *
        (∏ j : {j : Fin k // j ≠ i₀}, (Set.Ioc (y i₀) (2 * y i₀)).indicator 1 (y j.1)) ≤ _
    by_cases hy₀ : y i₀ ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · by_cases hyj : ∀ j : {j : Fin k // j ≠ i₀}, y j.1 ∈ Set.Ioc (y i₀) (2 * y i₀)
      · rw [Set.indicator_of_mem hy₀,
          Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hyj j) 1, mul_one]
        refine (le_of_eq ?_).trans (hX_lb y hy₀ hyj)
        congr 1
        have hp : y i₀ > 0 := hy₀.1
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((y i₀) ^ (-τ)),
          ← Real.rpow_mul hp.le, ← Real.rpow_natCast ((y i₀) ^ 2),
          ← Real.rpow_natCast (y i₀) 2, ← Real.rpow_mul hp.le]
        calc c_pos * (y i₀) ^ ((k : ℝ) * (3 - τ) - 3 - (k - 1 : ℕ))
            = ((2 ^ (-τ) : ℝ) ^ (k - 1) * ((2⁻¹ : ℝ) ^ d) ^ (k - 1)) *
                ((y i₀) ^ (-τ * (k - 1 : ℕ)) * (y i₀) ^ (-τ) *
                  (y i₀) ^ ((2 : ℝ) * (k - 1 : ℕ))) := by
              dsimp [c_pos]; rw [mul_pow, ← Real.rpow_add hp, ← Real.rpow_add hp]
              congr 2; rw [Nat.cast_sub hk₁, Nat.cast_one]; ring
          _ = ((2 ^ (-τ) : ℝ) ^ (k - 1) * (y i₀) ^ (-τ * (k - 1 : ℕ))) * (y i₀) ^ (-τ) *
                (((2⁻¹ : ℝ) ^ d) ^ (k - 1) * (y i₀) ^ ((2 : ℝ) * (k - 1 : ℕ))) := by ring
      · push Not at hyj; obtain ⟨j₀, hj₀⟩ := hyj
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ 1), mul_zero]
        exact zero_le
    · rw [Set.indicator_of_notMem hy₀, zero_mul]; exact zero_le
  have hdiv : ∫⁻ y₀ in Set.Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal (y₀ ^ ((k : ℝ) * (3 - τ) - 3)) ∂volume = ⊤ := by
    by_contra hne_top
    have hexp_le : (k : ℝ) * (3 - τ) - 3 ≤ -1 := by
      have hmul : (k : ℝ) * (3 - τ) ≤ 2 := (le_div_iff₀ (by linarith)).mp hk
      linarith
    have hnot_int : ¬ IntegrableOn (fun y₀ : ℝ ↦ y₀ ^ ((k : ℝ) * (3 - τ) - 3))
        (Set.Ioo 0 (1 / 2)) volume := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)]
      linarith
    refine hnot_int ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hae : (fun y₀ : ℝ ↦ ‖y₀ ^ ((k : ℝ) * (3 - τ) - 3)‖ₑ) =ᵐ[
          volume.restrict (Set.Ioo 0 (1 / 2))]
        fun y₀ ↦ ENNReal.ofReal (y₀ ^ ((k : ℝ) * (3 - τ) - 3)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun y₀ hy₀ ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hy₀.1.le _)
    rw [lintegral_congr_ae hae]
    exact lt_top_iff_ne_top.mpr hne_top
  refine eq_top_iff.mpr ?_
  calc ⊤ = ENNReal.ofReal c_pos *
            ∫⁻ y₀ in Set.Ioo (0 : ℝ) (1 / 2),
              ENNReal.ofReal (y₀ ^ ((k : ℝ) * (3 - τ) - 3)) ∂volume := by
          rw [hdiv, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    _ = ∫⁻ y₀ in Set.Ioo (0 : ℝ) (1 / 2),
          ENNReal.ofReal (c_pos * y₀ ^ ((k : ℝ) * (3 - τ) - 3)) ∂volume := by
          have hm : Measurable (fun y₀ : ℝ ↦ ENNReal.ofReal (y₀ ^ ((k : ℝ) * (3 - τ) - 3))) :=
            (measurable_id.pow_const _).ennreal_ofReal
          rw [← lintegral_const_mul _ hm]
          refine setLIntegral_congr_fun measurableSet_Ioo fun y₀ _ ↦ ?_
          rw [ENNReal.ofReal_mul hc_pos.le]
    _ = ∫⁻ p, GY p ∂ν.prod (Measure.pi fun _ : {j : Fin k // j ≠ i₀} ↦ ν) := by
          rw [lintegral_prod GY hGY_meas.aemeasurable]
          have hinnerY : ∀ y₀ : ℝ,
              (∫⁻ y', GY (y₀, y') ∂Measure.pi fun _ : {j : Fin k // j ≠ i₀} ↦ ν) =
                (Set.Ioo (0 : ℝ) (1 / 2)).indicator
                  (fun t₀ ↦ ENNReal.ofReal (c_pos * t₀ ^ ((k : ℝ) * (3 - τ) - 3))) y₀ := by
            intro y₀; dsimp only [GY]
            have hm_1d : ∀ _ : {j : Fin k // j ≠ i₀},
                Measurable ((Set.Ioc y₀ (2 * y₀)).indicator (1 : ℝ → ℝ≥0∞)) :=
              fun _ ↦ measurable_const.indicator measurableSet_Ioc
            have hm_prod : Measurable (fun y' : {j : Fin k // j ≠ i₀} → ℝ ↦
                ∏ j : {j : Fin k // j ≠ i₀},
                  (Set.Ioc y₀ (2 * y₀)).indicator (1 : ℝ → ℝ≥0∞) (y' j)) :=
              Finset.measurable_prod _ fun j _ ↦ (hm_1d j).comp (measurable_pi_apply j)
            rw [lintegral_const_mul _ hm_prod,
              TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ ν) hm_1d]
            by_cases hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) (1 / 2)
            · rw [Set.indicator_of_mem hy₀, Set.indicator_of_mem hy₀]
              have hv : ∫⁻ t, (Set.Ioc y₀ (2 * y₀)).indicator (1 : ℝ → ℝ≥0∞) t ∂ν =
                  ENNReal.ofReal y₀ := by
                dsimp only [ν]
                rw [lintegral_indicator measurableSet_Ioc,
                  show ∫⁻ _ in Set.Ioc y₀ (2 * y₀), (1 : ℝ → ℝ≥0∞) _ ∂volume.restrict (Set.Ioi 0) =
                    (volume.restrict (Set.Ioi 0)) (Set.Ioc y₀ (2 * y₀)) from setLIntegral_one _,
                  Measure.restrict_apply measurableSet_Ioc,
                  Set.inter_eq_left.mpr
                    (fun t (ht : t ∈ Set.Ioc y₀ (2 * y₀)) ↦ hy₀.1.trans ht.1), Real.volume_Ioc]
                ring_nf
              simp only [hv, Finset.prod_const, Finset.card_univ, card_ne_fin i₀]
              have hnn_lhs : 0 ≤ c_pos * y₀ ^ ((k : ℝ) * (3 - τ) - 3 - (k - 1 : ℕ)) :=
                mul_nonneg hc_pos.le (Real.rpow_nonneg hy₀.1.le _)
              rw [← ENNReal.ofReal_pow hy₀.1.le, ← ENNReal.ofReal_mul hnn_lhs, mul_assoc,
                ← Real.rpow_natCast, ← Real.rpow_add hy₀.1]
              ring_nf
            · rw [Set.indicator_of_notMem hy₀, Set.indicator_of_notMem hy₀, zero_mul]
          simp_rw [hinnerY]
          dsimp only [ν]
          rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr (fun (t : ℝ) (h : t ∈ Set.Ioo 0 (1 / 2)) ↦ h.1)]
    _ = ∫⁻ y, GY (Equiv.piSplitAt i₀ (fun _ ↦ ℝ) y) ∂μY :=
          (hmpY.lintegral_comp hGY_meas).symm
    _ ≤ ∫⁻ y, (∫⁻ x, ENNReal.ofReal (girgNGIntegrand d τ γ k (y, x)) ∂μX) ∂μY :=
          lintegral_mono hptY

end Papers.arxiv_2106_01875

end

end
