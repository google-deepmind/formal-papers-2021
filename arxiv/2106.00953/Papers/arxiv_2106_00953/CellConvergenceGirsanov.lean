module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellProblems
public import Papers.arxiv_2106_00953.UniformDoeblin

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Uniform-in-`N` `C^0` Stability, Parametric Differentiation, and Path Gronwall

Develops the first block of uniform-in-$N$ stability and derivative machinery needed for Theorem 4.6
(`thm:disc-to-cont`) in Section 4.3 (`sec:ConvergenceDiscreteProblem`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Uniform-in-`N` `C^0` bound (`supNorm_discreteCell2D_le`)**: combines
   `multiStepKernel2D_mixing_uniform` with `ρ / N / (1 - exp (-ρ / N)) ≤ 1 / ρ + 1`.
2. **Parametric differentiation & deterministic path Gronwall**: uniform torus derivative bounds
   (`exists_norm_iteratedFDeriv_liftFun2_le`), general dominated `iteratedFDeriv` differentiation
   under finite-measure integrals (`iteratedFDeriv_integral_of_bound`), uniform step-drift
   derivative bounds (`exists_norm_iteratedFDeriv_driftStep2D_le`), and uniform-in-`N`
   path-derivative Gronwall bounds (`norm_iteratedFDeriv_schemePath2DFrom_le`).

## Main declarations

* `Papers.«arxiv-2106.00953».supNorm_discreteCell2D_le`
* `Papers.«arxiv-2106.00953».STVec`, `Papers.«arxiv-2106.00953».liftFun2`,
  `Papers.«arxiv-2106.00953».exists_norm_iteratedFDeriv_liftFun2_le`,
  `Papers.«arxiv-2106.00953».iteratedFDeriv_integral_of_bound`,
  `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_clm_add_const_le`,
  `Papers.«arxiv-2106.00953».driftStep2D`,
  `Papers.«arxiv-2106.00953».exists_norm_iteratedFDeriv_driftStep2D_le`,
  `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_schemePath2DFrom_le`

## Source correspondence & formalization notes

* Supporting uniform-in-$N$ analytic machinery for Section 4.3 (`thm:disc-to-cont`) of
  `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).
* Formalization notes: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Uniform-in-`N` `C^0` Bound for `discreteCell2D` -/

section UniformC0

private theorem div_one_sub_exp_neg_le {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 0 < N) :
    (1 / (N : ℝ)) / (1 - Real.exp (-(ρ / (N : ℝ)))) ≤ 1 / ρ + 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set u : ℝ := ρ / (N : ℝ)
  have hu_pos : 0 < u := div_pos hρ hNpos
  have hexp_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1sub_pos : 0 < 1 - Real.exp (-u) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hu_pos
  have hmul : u ≤ (1 + u) * (1 - Real.exp (-u)) := by
    have h1 : (1 + u) * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u), one_mul]
      exact hexp_ge
    nlinarith
  have hratio : u / (1 - Real.exp (-u)) ≤ 1 + u := (div_le_iff₀ h1sub_pos).mpr hmul
  have hu_le : u ≤ ρ := div_le_self hρ.le (by exact_mod_cast hN)
  calc (1 / (N : ℝ)) / (1 - Real.exp (-u))
      = (1 / ρ) * (u / (1 - Real.exp (-u))) := by
          simp only [u]
          field_simp [hρ.ne', hNpos.ne', h1sub_pos.ne']
    _ ≤ (1 / ρ) * (1 + u) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ (1 / ρ) * (1 + ρ) := by gcongr
    _ = 1 / ρ + 1 := by field_simp [hρ.ne']

/-- **Uniform-in-`N` $C^0$ stability of `discreteCell2D`**: there exists `C > 0` depending only on
`v` and `σ` such that `supNorm (discreteCell2D v σ N g) ≤ C * M` whenever `∀ p, |g p| ≤ M` and
`g` is measurable with spatial zero mean. -/
theorem supNorm_discreteCell2D_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N → ∀ {g : SpaceTimeTorus 2 → ℝ} {M : ℝ}, 0 ≤ M →
      Measurable g → (∀ p, |g p| ≤ M) → IsMeanZeroSpace 2 g →
      supNorm (discreteCell2D v σ N g) ≤ C * M := by
  obtain ⟨M0, hM0_nn, hM0_b⟩ := (v.smooth 0).exists_abs_le
  obtain ⟨M1, hM1_nn, hM1_b⟩ := (v.smooth 1).exists_abs_le
  let M₀ : Fin 2 → ℝ := ![M0, M1]
  have hM₀_nn : ∀ c, 0 ≤ M₀ c := fun c ↦ by fin_cases c <;> [exact hM0_nn; exact hM1_nn]
  have hM₀_b : ∀ c p, |v.val c p| ≤ M₀ c := fun c p ↦ by
    fin_cases c <;> [exact hM0_b p; exact hM1_b p]
  obtain ⟨hρ_pos, hCm_pos, hmix⟩ := multiStepKernel2D_mixing_uniform v hσ hM₀_nn hM₀_b
  set δ : ℝ := (2 * π * σ ^ 2)⁻¹ *
    Real.exp (-(1 + (M₀ 0 + M₀ 1) * (1 + 2 * |σ|) + (M₀ 0 ^ 2 + M₀ 1 ^ 2) / 2) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ))
  set Cm : ℝ := 2 / (1 - δ)
  refine ⟨Cm * (1 / ρ + 1), mul_pos hCm_pos (by positivity),
    fun {N} hN {g} {M} hM hgm hgb hgmean ↦ ?_⟩
  refine supNorm_le (mul_nonneg (mul_nonneg hCm_pos.le (by positivity)) hM) fun p ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrhoN : 0 < ρ / (N : ℝ) := div_pos hρ_pos hNpos
  have hlt1 : ‖Real.exp (-(ρ / (N : ℝ)))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hrhoN
  have hgeom : Summable fun i : ℕ ↦ Cm * M * Real.exp (-(ρ / (N : ℝ)) * i) := by
    simpa only [← Real.exp_nat_mul, mul_comm _ (-(ρ / (N : ℝ)))] using
      (summable_geometric_of_norm_lt_one hlt1).mul_left (Cm * M)
  have hterm_le : ∀ i : ℕ, |∫ y : UnitAddTorus (Fin 2),
      g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
        ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)| ≤
      Cm * M * Real.exp (-(ρ / (N : ℝ)) * i) := fun i ↦ by
    set τi : UnitAddCircle := p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle)
    have hms : Measurable fun y : UnitAddTorus (Fin 2) ↦ g (τi, y) :=
      hgm.comp (measurable_const.prodMk measurable_id)
    exact hmix hN hM hms (fun y ↦ hgb (τi, y)) (isMeanZeroSpace_iff.mp hgmean τi) p.1 i p.2
  have habs : Summable fun i : ℕ ↦ ‖∫ y : UnitAddTorus (Fin 2),
      g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
        ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)‖ := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    simpa only [Real.norm_eq_abs] using hterm_le i
  have hsum_geom : ∑' i : ℕ, Cm * M * Real.exp (-(ρ / (N : ℝ)) * i) =
      (Cm * M) / (1 - Real.exp (-(ρ / (N : ℝ)))) := by
    have heq : (fun i : ℕ ↦ Cm * M * Real.exp (-(ρ / (N : ℝ)) * i)) =
        fun i : ℕ ↦ (Cm * M) * (Real.exp (-(ρ / (N : ℝ)))) ^ i := funext fun i ↦ by
      rw [← Real.exp_nat_mul, mul_comm (i : ℝ) (-(ρ / (N : ℝ)))]
    rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one hlt1, ← div_eq_mul_inv]
  rw [discreteCell2D_apply, abs_mul, abs_of_nonneg (by positivity)]
  have hnorm_le : |∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
      g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
        ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)| ≤
      (Cm * M) / (1 - Real.exp (-(ρ / (N : ℝ)))) := by
    calc |∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
          g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)|
        ≤ ∑' i : ℕ, ‖∫ y : UnitAddTorus (Fin 2),
            g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
              ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs
      _ ≤ ∑' i : ℕ, Cm * M * Real.exp (-(ρ / (N : ℝ)) * i) :=
          habs.tsum_le_tsum (fun i ↦ by simpa only [Real.norm_eq_abs] using hterm_le i) hgeom
      _ = (Cm * M) / (1 - Real.exp (-(ρ / (N : ℝ)))) := hsum_geom
  calc (1 / (N : ℝ)) * |∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)|
      ≤ (1 / (N : ℝ)) * ((Cm * M) / (1 - Real.exp (-(ρ / (N : ℝ))))) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = Cm * M * ((1 / (N : ℝ)) / (1 - Real.exp (-(ρ / (N : ℝ))))) := by ring
    _ ≤ Cm * M * (1 / ρ + 1) :=
        mul_le_mul_of_nonneg_left (div_one_sub_exp_neg_le hρ_pos hN) (mul_nonneg hCm_pos.le hM)
    _ = Cm * (1 / ρ + 1) * M := by ring

end UniformC0

/-! ### 2. Parametric Differentiation and Deterministic Path Gronwall -/

section ParametricAndPathGronwall

/-- Euclidean lift vector type `ℝ × (Fin 2 → ℝ)` for `SpaceTimeTorus 2`. -/
abbrev STVec : Type := ℝ × (Fin 2 → ℝ)

/-- Euclidean lift of a function `f : SpaceTimeTorus 2 → ℝ` to `STVec`. -/
def liftFun2 (f : SpaceTimeTorus 2 → ℝ) (q : STVec) : ℝ :=
  f (spaceTimeLift q.1 q.2)

@[simp] theorem liftFun2_apply (f : SpaceTimeTorus 2 → ℝ) (q : STVec) :
    liftFun2 f q = f (spaceTimeLift q.1 q.2) := by
  rfl

theorem contDiff_liftFun2 {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f) :
    ContDiff ℝ ∞ (liftFun2 f) :=
  isSmoothSpaceTime_iff.mp hf

private lemma periodic_liftFun2 (f : SpaceTimeTorus 2 → ℝ) (q : STVec)
    (m₀ m₁ m₂ : ℤ) :
    liftFun2 f (q.1 + m₀, ![q.2 0 + m₁, q.2 1 + m₂]) = liftFun2 f q := by
  simp only [liftFun2, spaceTimeLift_apply]
  congr 1
  refine Prod.ext ?_ ?_
  · rw [QuotientAddGroup.mk_add]
    have h0 : ((m₀ : ℝ) : UnitAddCircle) = 0 := by
      have hz : ((m₀ • (1 : ℝ) : ℝ) : UnitAddCircle) = 0 := by simp
      simpa only [zsmul_eq_mul, mul_one] using hz
    rw [h0, add_zero]
  · ext i
    fin_cases i
    · change ((q.2 0 + (m₁ : ℝ) : ℝ) : UnitAddCircle) = (q.2 0 : UnitAddCircle)
      rw [QuotientAddGroup.mk_add]
      have h1 : ((m₁ : ℝ) : UnitAddCircle) = 0 := by
        have hz : ((m₁ • (1 : ℝ) : ℝ) : UnitAddCircle) = 0 := by simp
        simpa only [zsmul_eq_mul, mul_one] using hz
      rw [h1, add_zero]
    · change ((q.2 1 + (m₂ : ℝ) : ℝ) : UnitAddCircle) = (q.2 1 : UnitAddCircle)
      rw [QuotientAddGroup.mk_add]
      have h2 : ((m₂ : ℝ) : UnitAddCircle) = 0 := by
        have hz : ((m₂ • (1 : ℝ) : ℝ) : UnitAddCircle) = 0 := by simp
        simpa only [zsmul_eq_mul, mul_one] using hz
      rw [h2, add_zero]

private lemma periodic_shift_stvec (q : STVec) :
    ∃ q₀ ∈ (Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
      ∃ m₀ m₁ m₂ : ℤ,
        q = (q₀.1 + m₀, ![q₀.2 0 + m₁, q₀.2 1 + m₂]) := by
  let a₀ : ℝ := q.1 - ⌊q.1⌋
  let a₁ : ℝ := q.2 0 - ⌊q.2 0⌋
  let a₂ : ℝ := q.2 1 - ⌊q.2 1⌋
  refine ⟨(a₀, ![a₁, a₂]), ⟨⟨Int.fract_nonneg q.1, (Int.fract_lt_one q.1).le⟩,
    fun i _ ↦ ?_⟩, ⌊q.1⌋, ⌊q.2 0⌋, ⌊q.2 1⌋, ?_⟩
  · fin_cases i
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · refine Prod.ext (by simp [a₀]) ?_
    ext i
    fin_cases i <;> simp [a₁, a₂]

/-- Any smooth space-time function `f : SpaceTimeTorus 2 → ℝ` has uniformly bounded `m`-th
iterated derivative on all of `ℝ × (Fin 2 → ℝ)` by periodicity on `[0, 1]³`. -/
theorem exists_norm_iteratedFDeriv_liftFun2_le {f : SpaceTimeTorus 2 → ℝ}
    (hf : IsSmoothSpaceTime 2 f) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : STVec, ‖iteratedFDeriv ℝ m (liftFun2 f) q‖ ≤ B := by
  let K : Set STVec :=
    (Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one,
    fun _ _ ↦ left_mem_Icc.mpr zero_le_one⟩⟩
  have hcont : Continuous (fun q : STVec ↦ ‖iteratedFDeriv ℝ m (liftFun2 f) q‖) :=
    ((contDiff_liftFun2 hf).continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨qmax, _, hmax⟩ := hK.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨max ‖iteratedFDeriv ℝ m (liftFun2 f) qmax‖ 0, le_max_right _ _, fun q ↦ ?_⟩
  obtain ⟨q₀, hq₀K, m₀, m₁, m₂, hq⟩ := periodic_shift_stvec q
  let s : STVec := ((m₀ : ℝ), ![((m₁ : ℝ)), (m₂ : ℝ)])
  have hcomp : (fun z : STVec ↦ liftFun2 f (z + s)) = liftFun2 f := funext fun z ↦ by
    have heq : z + s = (z.1 + m₀, ![z.2 0 + m₁, z.2 1 + m₂]) := by
      refine Prod.ext rfl ?_
      ext i; fin_cases i <;> simp [s]
    rw [heq, periodic_liftFun2]
  have hshift : iteratedFDeriv ℝ m (liftFun2 f) (q₀ + s) = iteratedFDeriv ℝ m (liftFun2 f) q₀ := by
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := liftFun2 f) m s q₀
    rw [← h1, hcomp]
  have hqs : q = q₀ + s := by
    rw [hq]
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [s]
  rw [hqs, hshift]
  exact (hmax hq₀K).trans (le_max_left _ _)

/-- Commutes `iteratedFDeriv ℝ m` through a dominated parameter-dependent integral over an open
ball `Metric.ball x₀ r` (`r > 0`) on a smooth family of integrands. -/
theorem iteratedFDeriv_integral_of_bound {Ω E G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → Ω → G} {x₀ : E} {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hF : ∀ a, ContDiff ℝ ∞ fun z ↦ F z a)
    (hmeas : ∀ j ≤ m, ∀ x ∈ Metric.ball x₀ r,
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ j (fun z ↦ F z a) x) P)
    {L : ℕ → Ω → ℝ} (hL_int : ∀ j ≤ m, Integrable (L j) P)
    (hbd : ∀ j ≤ m, ∀ x ∈ Metric.ball x₀ r, ∀ a,
      ‖iteratedFDeriv ℝ j (fun z ↦ F z a) x‖ ≤ L j a) :
    iteratedFDeriv ℝ m (fun x ↦ ∫ a, F x a ∂P) x₀ =
      ∫ a, iteratedFDeriv ℝ m (fun z ↦ F z a) x₀ ∂P := by
  let s : Set E := Metric.ball x₀ r
  have hs : IsOpen s := Metric.isOpen_ball
  let p : E → FormalMultilinearSeries ℝ E G := fun x j ↦
    ∫ a, iteratedFDeriv ℝ j (fun z ↦ F z a) x ∂P
  have hF_meas0 : ∀ x ∈ s, AEStronglyMeasurable (fun a ↦ F x a) P := fun x hx ↦ by
    have hmap : (fun a ↦ F x a) = (continuousMultilinearCurryFin0 ℝ E G).toContinuousLinearEquiv ∘
        fun a ↦ iteratedFDeriv ℝ 0 (fun z ↦ F z a) x := funext fun a ↦ by simp
    rw [hmap]
    exact (continuousMultilinearCurryFin0 ℝ E G).continuous.comp_aestronglyMeasurable
      (hmeas 0 (Nat.zero_le m) x hx)
  have hcont_p : ∀ j ≤ m, ContinuousOn (fun x ↦ p x j) s := fun j hj ↦
    continuousOn_of_dominated (μ := P) (bound := L j)
      (fun x hx ↦ hmeas j hj x hx)
      (fun x hx ↦ Eventually.of_forall fun a ↦ hbd j hj x hx a) (hL_int j hj)
      (Eventually.of_forall fun a ↦ ((hF a).continuous_iteratedFDeriv (by simp)).continuousOn)
  have hseries : HasFTaylorSeriesUpToOn (m : ℕ∞ω) (fun x ↦ ∫ a, F x a ∂P) p s := by
    refine ⟨fun x hx ↦ ?_, fun k hk x hx ↦ ?_, fun k hk ↦ hcont_p k (by exact_mod_cast hk)⟩
    · let C := (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv
      have hcomm := C.integral_comp_comm (𝕜 := ℝ) (μ := P) (fun a ↦ F x a)
      dsimp only [p]
      have heq : (fun a ↦ iteratedFDeriv ℝ 0 (fun z ↦ F z a) x) = fun a ↦ C (F x a) :=
        funext fun a ↦ by ext v; simp [C]
      rw [heq, hcomm]
      simp [C]
    · have hk_lt : k < m := by exact_mod_cast hk
      have hk0 : k ≤ m := hk_lt.le
      have hk1 : k + 1 ≤ m := hk_lt
      let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G)
      have hcurry : ∀ (M : E [×k + 1]→L[ℝ] G),
          C.toContinuousLinearEquiv M = C M := fun _ ↦ rfl
      have hF_int : Integrable (fun a ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) x) P :=
        Integrable.mono' (hL_int k hk0) (hmeas k hk0 x hx)
          (Eventually.of_forall fun a ↦ hbd k hk0 x hx a)
      have hF'_meas : AEStronglyMeasurable
          (fun a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) x) P := by
        have heq : (fun a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) x) =
            fun a ↦ C.toContinuousLinearEquiv (iteratedFDeriv ℝ (k + 1) (fun z ↦ F z a) x) :=
          funext fun a ↦ by
            rw [hcurry, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, C.apply_symm_apply]
        rw [heq]
        exact C.toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable
          (hmeas (k + 1) hk1 x hx)
      have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := P)
        (F := fun y a ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) y)
        (F' := fun y a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) y)
        (bound := L (k + 1)) (hs.mem_nhds hx)
        (Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ hmeas k hk0 y hy)
        hF_int hF'_meas
        (Eventually.of_forall fun a y hy ↦ by
          rw [norm_fderiv_iteratedFDeriv]
          exact hbd (k + 1) hk1 y hy a)
        (hL_int (k + 1) hk1)
        (Eventually.of_forall fun a y _ ↦
          ((hF a).differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y).hasFDerivAt)
      have heq_int : (fun a ↦ fderiv ℝ (fun w ↦ iteratedFDeriv ℝ k (fun z ↦ F z a) w) x) =
          fun a ↦ C.toContinuousLinearEquiv (iteratedFDeriv ℝ (k + 1) (fun z ↦ F z a) x) :=
        funext fun a ↦ by
          rw [hcurry, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, C.apply_symm_apply]
      rw [heq_int] at hD
      have hcomm := C.toContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := P)
        (fun a ↦ iteratedFDeriv ℝ (k + 1) (fun z ↦ F z a) x)
      rw [hcomm, hcurry] at hD
      exact hD.hasFDerivWithinAt
  have hx₀ : x₀ ∈ s := Metric.mem_ball_self hr
  have heq1 := hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) le_rfl
    hs.uniqueDiffOn hx₀
  have hsm := hseries.contDiffOn
  have heq2 := iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
    (((hsm x₀ hx₀).contDiffAt (hs.mem_nhds hx₀)).of_le le_rfl) hx₀
  rw [heq2] at heq1
  exact heq1.symm

theorem norm_iteratedFDeriv_clm_add_const_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (c : F)
    {k : ℕ} (hk : 1 ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ k (fun z ↦ L z + c) x‖ ≤ ‖L‖ := by
  by_cases hk1 : k = 1
  · subst hk1
    have hd : HasFDerivAt (fun z ↦ L z + c) L x := L.hasFDerivAt.add_const c
    rw [norm_iteratedFDeriv_one, hd.fderiv]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
    have hk2 : k = j + 2 := by omega
    subst hk2
    have hf1 : fderiv ℝ (fun z ↦ L z + c) = fun _ ↦ L := funext fun z ↦
      (L.hasFDerivAt.add_const c).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hf1, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg L

private lemma norm_iteratedFDeriv_prodMk_le {E F₁ F₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {f : E → F₁} {g : E → F₂} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (fun z ↦ (f z, g z)) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  let f₁ : E → F₁ × F₂ := fun z ↦ ContinuousLinearMap.inl ℝ F₁ F₂ (f z)
  let g₁ : E → F₁ × F₂ := fun z ↦ ContinuousLinearMap.inr ℝ F₁ F₂ (g z)
  have heq : (fun z ↦ (f z, g z)) = f₁ + g₁ :=
    funext fun z ↦ Prod.ext (by simp [f₁, g₁]) (by simp [f₁, g₁])
  have h1 : ContDiff ℝ ∞ f₁ := (ContinuousLinearMap.inl ℝ F₁ F₂).contDiff.comp hf
  have h2 : ContDiff ℝ ∞ g₁ := (ContinuousLinearMap.inr ℝ F₁ F₂).contDiff.comp hg
  conv_lhs => rw [heq]
  rw [iteratedFDeriv_add_apply (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp))]
  have hinl : ‖ContinuousLinearMap.inl ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
  have hinr : ‖ContinuousLinearMap.inr ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖iteratedFDeriv ℝ m ((ContinuousLinearMap.inl ℝ F₁ F₂) ∘ f) x‖ ≤ _
    rw [(ContinuousLinearMap.inl ℝ F₁ F₂).iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    exact ((ContinuousLinearMap.inl ℝ F₁ F₂).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hinl)
  · change ‖iteratedFDeriv ℝ m ((ContinuousLinearMap.inr ℝ F₁ F₂) ∘ g) x‖ ≤ _
    rw [(ContinuousLinearMap.inr ℝ F₁ F₂).iteratedFDeriv_comp_left hg.contDiffAt (by simp)]
    exact ((ContinuousLinearMap.inr ℝ F₁ F₂).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hinr)

private lemma norm_iteratedFDeriv_fin2_pi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Fin 2 → ℝ} (hg : ∀ i : Fin 2, ContDiff ℝ ∞ fun q ↦ g q i) (m : ℕ) (q : E) :
    ‖iteratedFDeriv ℝ m g q‖ ≤
      ‖iteratedFDeriv ℝ m (fun z ↦ g z 0) q‖ + ‖iteratedFDeriv ℝ m (fun z ↦ g z 1) q‖ := by
  let g₀ : E → Fin 2 → ℝ := fun z ↦ (g z 0) • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)
  let g₁ : E → Fin 2 → ℝ := fun z ↦ (g z 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)
  have heq : g = g₀ + g₁ := by
    ext z i; fin_cases i <;> simp [g₀, g₁]
  have h0 : ContDiff ℝ ∞ g₀ := (hg 0).smul contDiff_const
  have h1 : ContDiff ℝ ∞ g₁ := (hg 1).smul contDiff_const
  conv_lhs => rw [heq]
  rw [iteratedFDeriv_add_apply (h0.contDiffAt.of_le (by simp)) (h1.contDiffAt.of_le (by simp))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · dsimp only [g₀]
    have hm : ‖iteratedFDeriv ℝ m (fun z ↦ (g z 0) • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)) q‖ ≤
        ‖iteratedFDeriv ℝ m (fun z ↦ g z 0) q‖ * ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)‖ := by
      refine (norm_iteratedFDeriv_smul_le (hg 0) (contDiff_const : ContDiff ℝ ∞
        (fun _ : E ↦ (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ))) q (by simp)).trans ?_
      have hzero : ∀ i ∈ Finset.range (m + 1), i ≠ m →
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g z 0) q‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun _ : E ↦ (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)) q‖ = 0 := by
        intro i hi hne
        have hpos : 0 < m - i := by rw [Finset.mem_range] at hi; omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, iteratedFDeriv_succ_const]; simp
      rw [Finset.sum_eq_single m (fun i hi hne ↦ hzero i hi hne) (by simp),
        Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, norm_iteratedFDeriv_zero]
    have hnorm : ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; fin_cases j <;> simp
    exact hm.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)
  · have hm : ‖iteratedFDeriv ℝ m (fun z ↦ (g z 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) q‖ ≤
        ‖iteratedFDeriv ℝ m (fun z ↦ g z 1) q‖ * ‖(Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)‖ := by
      refine (norm_iteratedFDeriv_smul_le (hg 1) (contDiff_const : ContDiff ℝ ∞
        (fun _ : E ↦ (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))) q (by simp)).trans ?_
      have hzero : ∀ i ∈ Finset.range (m + 1), i ≠ m →
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g z 1) q‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun _ : E ↦ (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) q‖ = 0 := by
        intro i hi hne
        have hpos : 0 < m - i := by rw [Finset.mem_range] at hi; omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, iteratedFDeriv_succ_const]; simp
      rw [Finset.sum_eq_single m (fun i hi hne ↦ hzero i hi hne) (by simp),
        Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, norm_iteratedFDeriv_zero]
    have hnorm : ‖(Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; fin_cases j <;> simp
    exact hm.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)

/-- Discrete-step drift `driftStep2D v dt τ x = (liftStepDet2D v dt τ x - x) / dt`. -/
def driftStep2D (v : VelocityField 2) (dt τ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v.val 0 (spaceTimeLift (τ + dt / 2) x),
    v.val 1 (spaceTimeLift (τ + dt / 2)
      ![x 0 + dt * v.val 0 (spaceTimeLift (τ + dt / 2) x), x 1])]

theorem liftStepDet2D_eq_add_drift (v : VelocityField 2) (dt τ : ℝ) (x : Fin 2 → ℝ) :
    liftStepDet2D v dt τ x = x + dt • driftStep2D v dt τ x := by
  ext i; fin_cases i <;> simp [liftStepDet2D_zero v, liftStepDet2D_one v, driftStep2D]

theorem contDiff_driftStep2D (v : VelocityField 2) (dt : ℝ) :
    ContDiff ℝ ∞ fun q : STVec ↦ driftStep2D v dt q.1 q.2 := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ ∞ fun q : STVec ↦ liftFun2 (v.val 0) (q.1 + dt / 2, q.2)
    exact (contDiff_liftFun2 (v.smooth 0)).comp
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  · change ContDiff ℝ ∞ fun q : STVec ↦ liftFun2 (v.val 1)
      (q.1 + dt / 2, ![q.2 0 + dt * liftFun2 (v.val 0) (q.1 + dt / 2, q.2), q.2 1])
    refine (contDiff_liftFun2 (v.smooth 1)).comp ((contDiff_fst.add contDiff_const).prodMk ?_)
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · change ContDiff ℝ ∞ fun q : STVec ↦ q.2 0 + dt * liftFun2 (v.val 0) (q.1 + dt / 2, q.2)
      exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).add
        (contDiff_const.mul ((contDiff_liftFun2 (v.smooth 0)).comp
          ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)))
    · change ContDiff ℝ ∞ fun q : STVec ↦ q.2 1
      exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd

/-- Every `m`-th iterated derivative of `driftStep2D v dt` is uniformly bounded for
`0 ≤ dt ≤ 1`. -/
theorem exists_norm_iteratedFDeriv_driftStep2D_le (v : VelocityField 2) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ dt ∈ Set.Icc (0 : ℝ) 1, ∀ q : STVec,
      ‖iteratedFDeriv ℝ m (fun z : STVec ↦ driftStep2D v dt z.1 z.2) q‖ ≤ B := by
  choose B0 hB0_nn hB0_le using fun k ↦ exists_norm_iteratedFDeriv_liftFun2_le (v.smooth 0) k
  choose B1 hB1_nn hB1_le using fun k ↦ exists_norm_iteratedFDeriv_liftFun2_le (v.smooth 1) k
  let B0max : ℝ := ∑ k ∈ Finset.range (m + 1), B0 k
  let B1max : ℝ := ∑ k ∈ Finset.range (m + 1), B1 k
  have hB0max_nn : 0 ≤ B0max := Finset.sum_nonneg fun k _ ↦ hB0_nn k
  have hB1max_nn : 0 ≤ B1max := Finset.sum_nonneg fun k _ ↦ hB1_nn k
  have hB0_all : ∀ k ≤ m, ∀ q : STVec, ‖iteratedFDeriv ℝ k (liftFun2 (v.val 0)) q‖ ≤ B0max :=
    fun k hk q ↦ (hB0_le k q).trans (Finset.single_le_sum (fun j _ ↦ hB0_nn j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hB1_all : ∀ k ≤ m, ∀ q : STVec, ‖iteratedFDeriv ℝ k (liftFun2 (v.val 1)) q‖ ≤ B1max :=
    fun k hk q ↦ (hB1_le k q).trans (Finset.single_le_sum (fun j _ ↦ hB1_nn j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  let A₀ : ℝ := 1 + B0max
  let Btot : ℝ := B0max + (Fintype.card (OrderedFinpartition m) : ℝ) * (max 1 A₀) ^ m * B1max
  refine ⟨Btot, by positivity, fun dt hdt q ↦ ?_⟩
  have hcd0 : ContDiff ℝ ∞ fun z : STVec ↦ driftStep2D v dt z.1 z.2 0 :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_driftStep2D v dt)
  have hcd1 : ContDiff ℝ ∞ fun z : STVec ↦ driftStep2D v dt z.1 z.2 1 :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_driftStep2D v dt)
  refine (norm_iteratedFDeriv_fin2_pi_le (fun i ↦ by fin_cases i <;> assumption) m q).trans ?_
  have hn0 : ‖iteratedFDeriv ℝ m (fun z : STVec ↦ driftStep2D v dt z.1 z.2 0) q‖ ≤ B0max := by
    have heq : (fun z : STVec ↦ driftStep2D v dt z.1 z.2 0) =
        fun z ↦ liftFun2 (v.val 0) (z + (dt / 2, 0)) := funext fun z ↦ by
      simp [driftStep2D, liftFun2]
    rw [heq, iteratedFDeriv_comp_add_right]
    exact hB0_all m le_rfl _
  let e0 : STVec := (0, Pi.single 0 (1 : ℝ))
  let L0 : ℝ →L[ℝ] STVec := ContinuousLinearMap.toSpanSingleton ℝ e0
  have he0_norm : ‖e0‖ ≤ 1 := by
    rw [Prod.norm_def]
    refine max_le (by simp [e0]) ?_
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; fin_cases j <;> simp [e0]
  have hL0_norm : ‖L0‖ ≤ 1 := (ContinuousLinearMap.norm_toSpanSingleton e0).trans_le he0_norm
  let φ : STVec → STVec := fun z ↦
    (z + (dt / 2, 0)) + L0 (dt * liftFun2 (v.val 0) (z + (dt / 2, 0)))
  have hφ_eq : ∀ z : STVec, φ z =
      (z.1 + dt / 2, ![z.2 0 + dt * liftFun2 (v.val 0) (z + (dt / 2, 0)), z.2 1]) := fun z ↦ by
    refine Prod.ext (by simp [φ, L0, e0]) ?_
    ext j; fin_cases j <;> simp [φ, L0, e0]
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_id.add contDiff_const).add (L0.contDiff.comp (contDiff_const.mul
      ((contDiff_liftFun2 (v.smooth 0)).comp (contDiff_id.add contDiff_const))))
  have hφ_der : ∀ k, 1 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k φ q‖ ≤ A₀ := fun k hk hkm ↦ by
    have hlin : ContDiff ℝ ∞ (fun z : STVec ↦ (ContinuousLinearMap.id ℝ STVec) z + (dt / 2, 0)) :=
      contDiff_id.add contDiff_const
    have hnl : ContDiff ℝ ∞ (fun z : STVec ↦
        L0 (dt * liftFun2 (v.val 0) (z + (dt / 2, 0)))) :=
      L0.contDiff.comp (contDiff_const.mul
        ((contDiff_liftFun2 (v.smooth 0)).comp (contDiff_id.add contDiff_const)))
    have hadd : φ = (fun z ↦ (ContinuousLinearMap.id ℝ STVec) z + (dt / 2, 0)) +
        fun z ↦ L0 (dt * liftFun2 (v.val 0) (z + (dt / 2, 0))) := rfl
    rw [hadd, iteratedFDeriv_add_apply (hlin.contDiffAt.of_le (by simp))
      (hnl.contDiffAt.of_le (by simp))]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_iteratedFDeriv_clm_add_const_le _ _ hk q).trans ContinuousLinearMap.norm_id_le
    · have hinner : ContDiff ℝ ∞ fun z : STVec ↦ dt * liftFun2 (v.val 0) (z + (dt / 2, 0)) :=
        contDiff_const.mul ((contDiff_liftFun2 (v.smooth 0)).comp (contDiff_id.add contDiff_const))
      change ‖iteratedFDeriv ℝ k (L0 ∘ fun z : STVec ↦
        dt * liftFun2 (v.val 0) (z + (dt / 2, 0))) q‖ ≤ B0max
      rw [L0.iteratedFDeriv_comp_left hinner.contDiffAt (by simp)]
      refine ((L0.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hL0_norm)).trans ?_
      have heq_s : (fun z : STVec ↦ dt * liftFun2 (v.val 0) (z + (dt / 2, 0))) =
          dt • fun z : STVec ↦ liftFun2 (v.val 0) (z + (dt / 2, 0)) := rfl
      have hshift_cd : ContDiff ℝ ∞ fun z : STVec ↦ liftFun2 (v.val 0) (z + (dt / 2, 0)) :=
        (contDiff_liftFun2 (v.smooth 0)).comp (contDiff_id.add contDiff_const)
      rw [heq_s, iteratedFDeriv_const_smul_apply (hshift_cd.contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt.1, iteratedFDeriv_comp_add_right]
      exact (mul_le_of_le_one_left (norm_nonneg _) hdt.2).trans (hB0_all k hkm _)
  have hn1 : ‖iteratedFDeriv ℝ m (fun z : STVec ↦ driftStep2D v dt z.1 z.2 1) q‖ ≤
      (Fintype.card (OrderedFinpartition m) : ℝ) * (max 1 A₀) ^ m * B1max := by
    have heq1 : (fun z : STVec ↦ driftStep2D v dt z.1 z.2 1) = liftFun2 (v.val 1) ∘ φ :=
      funext fun z ↦ by
        simp [Function.comp_apply, driftStep2D, liftFun2, hφ_eq z]
    rw [heq1]
    have hcomp := ContDiffAt.norm_iteratedFDeriv_comp_le_sum
      ((contDiff_liftFun2 (v.smooth 1)).contDiffAt.of_le (by simp))
      (hφ_cd.contDiffAt.of_le (by simp)) hφ_der
    refine hcomp.trans ?_
    have hsum_le : ∑ c : OrderedFinpartition m,
        ‖iteratedFDeriv ℝ c.length (liftFun2 (v.val 1)) (φ q)‖ ≤
        (Fintype.card (OrderedFinpartition m) : ℝ) * B1max := by
      have hterm : ∀ c : OrderedFinpartition m,
          ‖iteratedFDeriv ℝ c.length (liftFun2 (v.val 1)) (φ q)‖ ≤ B1max := fun c ↦
        hB1_all c.length c.length_le _
      simpa using Finset.sum_le_card_nsmul Finset.univ _ B1max fun c _ ↦ hterm c
    calc (max 1 A₀) ^ m * ∑ c : OrderedFinpartition m,
          ‖iteratedFDeriv ℝ c.length (liftFun2 (v.val 1)) (φ q)‖
        ≤ (max 1 A₀) ^ m * ((Fintype.card (OrderedFinpartition m) : ℝ) * B1max) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (zero_le_one.trans (le_max_left 1 A₀)) m)
      _ = (Fintype.card (OrderedFinpartition m) : ℝ) * (max 1 A₀) ^ m * B1max := by ring
  exact add_le_add hn0 hn1

private lemma contDiff_schemePath2DFrom (v : VelocityField 2) (σ dt : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (k : ℕ) : ContDiff ℝ ∞ fun q : STVec ↦ schemePath2DFrom v σ dt q.1 ξ q.2 k := by
  induction k with
  | zero =>
    simp_rw [schemePath2DFrom_zero]
    exact contDiff_snd
  | succ k ih =>
    have heq : (fun q : STVec ↦ schemePath2DFrom v σ dt q.1 ξ q.2 (k + 1)) =
        fun q ↦ schemePath2DFrom v σ dt q.1 ξ q.2 k +
          dt • driftStep2D v dt (q.1 + (k : ℝ) * dt) (schemePath2DFrom v σ dt q.1 ξ q.2 k) +
          (σ * Real.sqrt dt) • ξ k := funext fun q ↦ by
      rw [schemePath2DFrom_succ, liftStep2D_def, liftStepDet2D_eq_add_drift]
      ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
    rw [heq]
    have hdrift : ContDiff ℝ ∞ fun q : STVec ↦
        driftStep2D v dt (q.1 + (k : ℝ) * dt) (schemePath2DFrom v σ dt q.1 ξ q.2 k) :=
      (contDiff_driftStep2D v dt).comp ((contDiff_fst.add contDiff_const).prodMk ih)
    have hsmul : ContDiff ℝ ∞ fun q : STVec ↦
        dt • driftStep2D v dt (q.1 + (k : ℝ) * dt) (schemePath2DFrom v σ dt q.1 ξ q.2 k) :=
      (contDiff_const : ContDiff ℝ ∞ fun _ : STVec ↦ dt).smul hdrift
    exact (ih.add hsmul).add contDiff_const

private lemma discrete_gronwall_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {N : ℕ} (hN : 0 < N)
    {y : ℕ → ℝ} (hy_nn : ∀ k ≤ N, 0 ≤ y k)
    (hstep : ∀ k < N, y (k + 1) ≤ (1 + a / (N : ℝ)) * y k + b / (N : ℝ)) :
    ∀ k ≤ N, y k ≤ Real.exp (a + 1) * (y 0 + b) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set a' : ℝ := a + 1
  have ha' : 1 ≤ a' := by linarith
  have ha'_pos : 0 < a' := by linarith
  have hrec : ∀ k ≤ N, y k + b / a' ≤ (1 + a' / (N : ℝ)) ^ k * (y 0 + b / a') := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < N := hk
      have ihk := ih hk'.le
      have h1 : y (k + 1) ≤ (1 + a' / (N : ℝ)) * y k + b / (N : ℝ) := by
        have hinc : 1 + a / (N : ℝ) ≤ 1 + a' / (N : ℝ) := by gcongr; linarith
        refine (hstep k hk').trans ?_
        have hk_nn := hy_nn k hk'.le
        gcongr
      have hba_eq : (1 + a' / (N : ℝ)) * (b / a') = b / a' + b / (N : ℝ) := by
        field_simp [ha'_pos.ne', hNpos.ne']
      calc y (k + 1) + b / a'
          ≤ (1 + a' / (N : ℝ)) * y k + (b / a' + b / (N : ℝ)) := by linarith
        _ = (1 + a' / (N : ℝ)) * (y k + b / a') := by rw [mul_add, hba_eq]
        _ ≤ (1 + a' / (N : ℝ)) * ((1 + a' / (N : ℝ)) ^ k * (y 0 + b / a')) :=
            mul_le_mul_of_nonneg_left ihk (by positivity)
        _ = (1 + a' / (N : ℝ)) ^ (k + 1) * (y 0 + b / a') := by rw [pow_succ']; ring
  intro k hk
  have h1 : 1 + a' / (N : ℝ) ≤ Real.exp (a' / (N : ℝ)) := by
    linarith [Real.add_one_le_exp (a' / (N : ℝ))]
  have hpow : (1 + a' / (N : ℝ)) ^ k ≤ Real.exp a' := by
    calc (1 + a' / (N : ℝ)) ^ k
        ≤ (Real.exp (a' / (N : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp ((k : ℝ) * (a' / (N : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp a' := by
          refine Real.exp_le_exp.mpr ?_
          have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
          calc (k : ℝ) * (a' / (N : ℝ)) ≤ (N : ℝ) * (a' / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
            _ = a' := by field_simp [hNpos.ne']
  have hba_le : b / a' ≤ b := div_le_self hb ha'
  have hyk : y k ≤ y k + b / a' := le_add_of_nonneg_right (by positivity)
  calc y k ≤ (1 + a' / (N : ℝ)) ^ k * (y 0 + b / a') := hyk.trans (hrec k hk)
    _ ≤ Real.exp a' * (y 0 + b) := by
        have h0 : 0 ≤ y 0 + b / a' := add_nonneg (hy_nn 0 (Nat.zero_le N)) (by positivity)
        gcongr

private lemma norm_iteratedFDeriv_drift_comp_le (v : VelocityField 2)
    {m : ℕ} (hm : 1 ≤ m) {dt : ℝ}
    {B₁ Bmax Mprev : ℝ} (hB₁_nn : 0 ≤ B₁) (hBmax_nn : 0 ≤ Bmax) (hMprev : 1 ≤ Mprev)
    (hB₁ : ∀ z : STVec, ‖iteratedFDeriv ℝ 1 (fun w : STVec ↦ driftStep2D v dt w.1 w.2) z‖ ≤ B₁)
    (hBmax : ∀ j ≤ m, ∀ z : STVec,
      ‖iteratedFDeriv ℝ j (fun w : STVec ↦ driftStep2D v dt w.1 w.2) z‖ ≤ Bmax)
    (hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1)
    {X : STVec → Fin 2 → ℝ} (hX : ContDiff ℝ ∞ X)
    (q : STVec) (tshift : ℝ)
    (hXprev : ∀ j, 1 ≤ j → j < m → ‖iteratedFDeriv ℝ j X q‖ + 1 ≤ Mprev) :
    ‖iteratedFDeriv ℝ m
      ((fun w : STVec ↦ driftStep2D v dt w.1 w.2) ∘ fun z ↦ (z.1 + tshift, X z)) q‖ ≤
      (Fintype.card (OrderedFinpartition m) : ℝ) * B₁ * ‖iteratedFDeriv ℝ m X q‖ +
        (Fintype.card (OrderedFinpartition m) : ℝ) * (B₁ + Mprev ^ m * Bmax) := by
  let Φ : STVec → STVec := fun z ↦ (z.1 + tshift, X z)
  let b_fun : STVec → Fin 2 → ℝ := fun w ↦ driftStep2D v dt w.1 w.2
  have hΦ_cd : ContDiff ℝ ∞ Φ := (contDiff_fst.add contDiff_const).prodMk hX
  have hb_cd : ContDiff ℝ ∞ b_fun := contDiff_driftStep2D v dt
  have hcomp_eq := iteratedFDeriv_comp (𝕜 := ℝ) (hb_cd.contDiffAt (x := Φ q))
    (hΦ_cd.contDiffAt.of_le (by simp)) (by simp : (m : ℕ∞ω) ≤ ∞)
  have hfst_eq : (fun z : STVec ↦ z.1 + tshift) =
      fun z ↦ ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) z + tshift := rfl
  change ‖iteratedFDeriv ℝ m (b_fun ∘ Φ) q‖ ≤ _
  rw [hcomp_eq]
  have htri : ‖∑ c : OrderedFinpartition m,
      (c.compAlongOrderedFinpartitionL ℝ STVec STVec (Fin 2 → ℝ))
        (iteratedFDeriv ℝ c.length b_fun (Φ q))
        (fun i ↦ iteratedFDeriv ℝ (c.partSize i) Φ q)‖ ≤
      ∑ c : OrderedFinpartition m,
        ‖iteratedFDeriv ℝ c.length b_fun (Φ q)‖ *
          ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
      c.norm_compAlongOrderedFinpartition_le _ _)
  refine htri.trans ?_
  have hterm : ∀ c : OrderedFinpartition m,
      ‖iteratedFDeriv ℝ c.length b_fun (Φ q)‖ *
        ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖ ≤
      B₁ * ‖iteratedFDeriv ℝ m X q‖ + (B₁ + Mprev ^ m * Bmax) := fun c ↦ by
    by_cases hc1 : c.length = 1
    · have hsum : ∑ i : Fin c.length, c.partSize i = m := by
        simpa using c.sum_sigma_eq_sum (fun _ ↦ (1 : ℕ))
      have hfin : (Finset.univ : Finset (Fin c.length)) = {⟨0, by omega⟩} := by
        ext x; simp [Fin.ext_iff]; omega
      have hpart0 : c.partSize ⟨0, by omega⟩ = m := by
        rw [hfin, Finset.sum_singleton] at hsum; exact hsum
      have hprod_eq : (∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖) =
          ‖iteratedFDeriv ℝ m Φ q‖ := by
        rw [hfin, Finset.prod_singleton, hpart0]
      have hΦm : ‖iteratedFDeriv ℝ m Φ q‖ ≤ ‖iteratedFDeriv ℝ m X q‖ + 1 := by
        have hpm := norm_iteratedFDeriv_prodMk_le
          (contDiff_fst.add contDiff_const : ContDiff ℝ ∞ fun z : STVec ↦ z.1 + tshift)
          hX m q
        refine hpm.trans ?_
        rw [add_comm (‖iteratedFDeriv ℝ m X q‖) 1, hfst_eq]
        exact add_le_add ((norm_iteratedFDeriv_clm_add_const_le
          (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)) tshift hm q).trans hfst_norm) le_rfl
      have hb1 : ‖iteratedFDeriv ℝ c.length b_fun (Φ q)‖ ≤ B₁ := by
        rw [hc1]; exact hB₁ (Φ q)
      rw [hprod_eq]
      calc ‖iteratedFDeriv ℝ c.length b_fun (Φ q)‖ * ‖iteratedFDeriv ℝ m Φ q‖
          ≤ B₁ * (‖iteratedFDeriv ℝ m X q‖ + 1) :=
            mul_le_mul hb1 hΦm (norm_nonneg _) hB₁_nn
        _ = B₁ * ‖iteratedFDeriv ℝ m X q‖ + B₁ := by ring
        _ ≤ B₁ * ‖iteratedFDeriv ℝ m X q‖ + (B₁ + Mprev ^ m * Bmax) :=
            add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
    · have hc_pos : 0 < c.length := by
        obtain ⟨i, _⟩ := c.cover ⟨0, hm⟩
        exact Nat.zero_lt_of_lt i.isLt
      have hc2 : 2 ≤ c.length := by omega
      have hpart_lt : ∀ i : Fin c.length, c.partSize i < m := fun i ↦ by
        let i' : Fin c.length := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, hc_pos⟩
        have hine : i ≠ i' := fun h ↦ by
          dsimp only [i'] at h
          split_ifs at h with h0
          · have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          · have hv := congrArg Fin.val h
            dsimp only at hv
            exact h0 hv
        have hdisj : Disjoint (Finset.image (c.emb i) Finset.univ)
            (Finset.image (c.emb i') Finset.univ) := by
          rw [Finset.disjoint_iff_ne]
          rintro a ha b hb rfl
          rw [Finset.mem_image] at ha hb
          rcases ha with ⟨x, _, rfl⟩
          rcases hb with ⟨y, _, hy⟩
          exact Set.disjoint_left.mp (c.disjoint (Set.mem_univ i)
            (Set.mem_univ i') hine) ⟨x, rfl⟩ ⟨y, hy⟩
        have hcard_union : (Finset.image (c.emb i) Finset.univ ∪
            Finset.image (c.emb i') Finset.univ).card ≤ m := by
          simpa using Finset.card_le_univ
            (Finset.image (c.emb i) Finset.univ ∪ Finset.image (c.emb i') Finset.univ)
        have hc1_eq : (Finset.image (c.emb i) Finset.univ).card = c.partSize i := by
          rw [Finset.card_image_of_injective _ (c.emb_strictMono i).injective, Finset.card_fin]
        have hc2_pos : 1 ≤ (Finset.image (c.emb i') Finset.univ).card := by
          rw [Finset.card_image_of_injective _ (c.emb_strictMono i').injective, Finset.card_fin]
          exact c.partSize_pos i'
        rw [Finset.card_union_of_disjoint hdisj, hc1_eq] at hcard_union
        omega
      have hΦi : ∀ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖ ≤ Mprev := fun i ↦ by
        have hpi1 : 1 ≤ c.partSize i := c.partSize_pos i
        have hpim : c.partSize i < m := hpart_lt i
        have hpm := norm_iteratedFDeriv_prodMk_le
          (contDiff_fst.add contDiff_const : ContDiff ℝ ∞ fun z : STVec ↦ z.1 + tshift)
          hX (c.partSize i) q
        have hf1 : ‖iteratedFDeriv ℝ (c.partSize i) (fun z : STVec ↦ z.1 + tshift) q‖ ≤ 1 := by
          rw [hfst_eq]
          exact (norm_iteratedFDeriv_clm_add_const_le
            (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)) tshift hpi1 q).trans hfst_norm
        have hfx := hXprev (c.partSize i) hpi1 hpim
        linarith
      have hprod_fin : ∀ s : Finset (Fin c.length),
          ∏ i ∈ s, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖ ≤ Mprev ^ s.card := fun s ↦
        Finset.induction_on s (by simp) fun a s has ih ↦ by
          rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
          exact mul_le_mul (hΦi a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (zero_le_one.trans hMprev)
      have hprod : ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖ ≤ Mprev ^ m := by
        calc ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖
            ≤ Mprev ^ (Finset.univ : Finset (Fin c.length)).card := hprod_fin Finset.univ
          _ = Mprev ^ c.length := by rw [Finset.card_fin]
          _ ≤ Mprev ^ m := pow_le_pow_right₀ hMprev c.length_le
      have hb_c : ‖iteratedFDeriv ℝ c.length b_fun (Φ q)‖ ≤ Bmax :=
        hBmax c.length c.length_le (Φ q)
      calc ‖iteratedFDeriv ℝ c.length b_fun (Φ q)‖ *
            ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖
          ≤ Bmax * Mprev ^ m :=
            mul_le_mul hb_c hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hBmax_nn
        _ ≤ B₁ * ‖iteratedFDeriv ℝ m X q‖ + (B₁ + Mprev ^ m * Bmax) := by
            have h0 : 0 ≤ B₁ * ‖iteratedFDeriv ℝ m X q‖ + B₁ := by positivity
            linarith
  calc ∑ c : OrderedFinpartition m,
        ‖iteratedFDeriv ℝ c.length b_fun (Φ q)‖ *
          ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) Φ q‖
      ≤ ∑ _c : OrderedFinpartition m, (B₁ * ‖iteratedFDeriv ℝ m X q‖ + (B₁ + Mprev ^ m * Bmax)) :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (Fintype.card (OrderedFinpartition m) : ℝ) * B₁ * ‖iteratedFDeriv ℝ m X q‖ +
          (Fintype.card (OrderedFinpartition m) : ℝ) * (B₁ + Mprev ^ m * Bmax) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Deterministic path-derivative Gronwall bound**: for every `m ≥ 1`, there exists `K ≥ 0`
depending only on `v` and `m` such that all `m`-th $(\tau, x)$-derivatives of
`schemePath2DFrom v σ (1/N) q.1 ξ q.2 k` for `k ≤ N` are uniformly bounded by `K`, independently
of `σ`, `N`, `ξ`, `k ≤ N`, and `q`. -/
theorem norm_iteratedFDeriv_schemePath2DFrom_le (v : VelocityField 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (σ : ℝ) {N : ℕ}, 0 < N → ∀ (ξ : ℕ → Fin 2 → ℝ) (k : ℕ), k ≤ N →
      ∀ q : STVec,
        ‖iteratedFDeriv ℝ m (fun z : STVec ↦ schemePath2DFrom v σ (1 / (N : ℝ)) z.1 ξ z.2 k) q‖ ≤
          K := by
  obtain ⟨B₁, hB₁_nn, hB₁_le⟩ := exists_norm_iteratedFDeriv_driftStep2D_le v 1
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    choose B_drift hB_nn hB_le using fun j ↦ exists_norm_iteratedFDeriv_driftStep2D_le v j
    let Bmax : ℝ := ∑ j ∈ Finset.range (m + 1), B_drift j
    have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun j _ ↦ hB_nn j
    have hBmax_le : ∀ j ≤ m, ∀ dt ∈ Set.Icc (0 : ℝ) 1, ∀ z : STVec,
        ‖iteratedFDeriv ℝ j (fun w : STVec ↦ driftStep2D v dt w.1 w.2) z‖ ≤ Bmax :=
      fun j hj dt hdt z ↦ (hB_le j dt hdt z).trans (Finset.single_le_sum (fun r _ ↦ hB_nn r)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    let Kprev : ℕ → ℝ := fun j ↦
      if h : 1 ≤ j ∧ j < m then (ih j h.2 h.1).choose else 0
    have hKprev_nn : ∀ j, 0 ≤ Kprev j := fun j ↦ by
      dsimp only [Kprev]; split_ifs with h
      · exact (ih j h.2 h.1).choose_spec.1
      · exact le_rfl
    have hKprev_le : ∀ j, 1 ≤ j → j < m → ∀ (σ : ℝ) {N : ℕ}, 0 < N →
        ∀ (ξ : ℕ → Fin 2 → ℝ) (k : ℕ), k ≤ N → ∀ q : STVec,
        ‖iteratedFDeriv ℝ j
          (fun z : STVec ↦ schemePath2DFrom v σ (1 / (N : ℝ)) z.1 ξ z.2 k) q‖ ≤ Kprev j :=
      fun j hj1 hjm σ {N} hN ξ k hk q ↦ by
        simp only [Kprev, hj1, hjm, and_self, ↓reduceDIte]
        exact (ih j hjm hj1).choose_spec.2 σ hN ξ k hk q
    let Mprev : ℝ := 1 + ∑ j ∈ Finset.range m, Kprev j
    have hMprev_ge : 1 ≤ Mprev := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hKprev_nn j)
    let cardM : ℝ := (Fintype.card (OrderedFinpartition m) : ℝ)
    let A : ℝ := cardM * B₁
    let R : ℝ := cardM * (B₁ + Mprev ^ m * Bmax)
    have hA_nn : 0 ≤ A := by positivity
    have hR_nn : 0 ≤ R := by positivity
    refine ⟨Real.exp (A + 1) * (1 + R), by positivity, fun σ {N} hN ξ k hk q ↦ ?_⟩
    set dt : ℝ := 1 / (N : ℝ)
    have hdt_mem : dt ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp only [dt]; rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hN)⟩
    let y : ℕ → ℝ := fun j ↦
      ‖iteratedFDeriv ℝ m (fun z : STVec ↦ schemePath2DFrom v σ dt z.1 ξ z.2 j) q‖
    have hy_nn : ∀ j ≤ N, 0 ≤ y j := fun _ _ ↦ norm_nonneg _
    have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using norm_snd_le z
    have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using norm_fst_le z
    have hsnd_eq : (fun z : STVec ↦ z.2) =
        fun z ↦ ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ) z + 0 := funext fun z ↦ by simp
    have hy0 : y 0 ≤ 1 := by
      dsimp only [y]; simp_rw [schemePath2DFrom_zero]
      rw [hsnd_eq]
      exact (norm_iteratedFDeriv_clm_add_const_le
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)) 0 hm q).trans hsnd_norm
    have hstep : ∀ j < N, y (j + 1) ≤ (1 + A / (N : ℝ)) * y j + R / (N : ℝ) := fun j hj ↦ by
      let Xj : STVec → Fin 2 → ℝ := fun z ↦ schemePath2DFrom v σ dt z.1 ξ z.2 j
      let Φj : STVec → STVec := fun z ↦ (z.1 + (j : ℝ) * dt, Xj z)
      have hXj_cd : ContDiff ℝ ∞ Xj := contDiff_schemePath2DFrom v σ dt ξ j
      have hΦj_cd : ContDiff ℝ ∞ Φj := (contDiff_fst.add contDiff_const).prodMk hXj_cd
      let b_fun : STVec → Fin 2 → ℝ := fun w ↦ driftStep2D v dt w.1 w.2
      have hb_cd : ContDiff ℝ ∞ b_fun := contDiff_driftStep2D v dt
      let S_fun : STVec → Fin 2 → ℝ := fun z ↦ dt • (b_fun ∘ Φj) z
      let c_const : STVec → Fin 2 → ℝ := fun _ ↦ (σ * Real.sqrt dt) • ξ j
      have hc_cd : ContDiff ℝ ∞ c_const := contDiff_const
      have hS_cd : ContDiff ℝ ∞ S_fun :=
        (contDiff_const : ContDiff ℝ ∞ fun _ : STVec ↦ dt).smul (hb_cd.comp hΦj_cd)
      have hnext_eq : (fun z : STVec ↦ schemePath2DFrom v σ dt z.1 ξ z.2 (j + 1)) =
          (Xj + S_fun) + c_const := funext fun z ↦ by
        rw [schemePath2DFrom_succ, liftStep2D_def, liftStepDet2D_eq_add_drift]
        ext i; simp [Xj, Φj, b_fun, S_fun, c_const, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_assoc]
      have hder_next : y (j + 1) ≤ y j + dt * ‖iteratedFDeriv ℝ m (b_fun ∘ Φj) q‖ := by
        dsimp only [y]
        change ‖iteratedFDeriv ℝ m (fun z : STVec ↦ schemePath2DFrom v σ dt z.1 ξ z.2 (j + 1)) q‖ ≤
          ‖iteratedFDeriv ℝ m Xj q‖ + dt * ‖iteratedFDeriv ℝ m (b_fun ∘ Φj) q‖
        rw [hnext_eq, iteratedFDeriv_add_apply (f := Xj + S_fun) (g := c_const)
          ((hXj_cd.add hS_cd).contDiffAt.of_le (by simp)) (hc_cd.contDiffAt.of_le (by simp))]
        have hc0 : iteratedFDeriv ℝ m c_const q = 0 := by
          simp [c_const, iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
        rw [hc0, add_zero, iteratedFDeriv_add_apply (f := Xj) (g := S_fun)
          (hXj_cd.contDiffAt.of_le (by simp)) (hS_cd.contDiffAt.of_le (by simp))]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        have heq_S : S_fun = dt • (b_fun ∘ Φj) := rfl
        rw [heq_S, iteratedFDeriv_const_smul_apply ((hb_cd.comp hΦj_cd).contDiffAt.of_le (by simp)),
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt_mem.1]
      have hsum_parts : ‖iteratedFDeriv ℝ m (b_fun ∘ Φj) q‖ ≤ A * y j + R := by
        simpa only [A, R, cardM, y, b_fun, Φj, Xj] using
          norm_iteratedFDeriv_drift_comp_le v hm hB₁_nn hBmax_nn hMprev_ge
            (fun z ↦ hB₁_le dt hdt_mem z) (fun r hr z ↦ hBmax_le r hr dt hdt_mem z)
            hfst_norm hXj_cd q ((j : ℝ) * dt) fun r hr1 hrm ↦ by
          have hfx := hKprev_le r hr1 hrm σ hN ξ j hj.le q
          have hksum : Kprev r ≤ ∑ s ∈ Finset.range m, Kprev s :=
            Finset.single_le_sum (fun s _ ↦ hKprev_nn s) (Finset.mem_range.mpr hrm)
          dsimp only [Mprev]; linarith
      calc y (j + 1) ≤ y j + dt * (A * y j + R) :=
            hder_next.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_parts hdt_mem.1))
        _ = (1 + A / (N : ℝ)) * y j + R / (N : ℝ) := by simp only [dt]; ring
    exact (discrete_gronwall_bound hA_nn hR_nn hN hy_nn hstep k hk).trans
      (by gcongr)

end ParametricAndPathGronwall

end Papers.arxiv_2106_00953
