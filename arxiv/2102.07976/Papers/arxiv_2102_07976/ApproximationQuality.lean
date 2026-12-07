module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Pan Mu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A General Descent Aggregation Framework for Gradient-based
   Bi-level Optimization", arXiv:2102.07976 (v3), https://arxiv.org/abs/2102.07976. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07976.ConvergenceRecipe
public import Papers.arxiv_2102_07976.LowerLevelComplexity
public import Papers.arxiv_2102_07976.Stationarity

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bi-level Descent Aggregation: Approximation Quality and End-to-End Convergence

Verification that the Bi-level Descent Aggregation (BDA) inner iteration satisfies both the
lower-level (`LLObjConvergence`) and upper-level (`ULObjConvergence`) objective convergence
properties under compact `Y` (Theorem 5) and under `Y = ℝ^m` with uniform level-boundedness of
`f(x, y)` in `y` (Theorem 6), together with end-to-end global and local convergence corollaries
combining Theorems 5 and 6 with the general convergence recipe (Theorems 1 and 2), and concrete
intended-domain `2D × 2D` joint non-vacuity theorems in both the non-Lower-Level-Singleton
(Section 5) and coupled strongly convex `C^2` stationarity (Section 6) regimes.

## Main declarations

- `Papers.arxiv_2102_07976.thm_convergence_uniform_ll_rate`,
  `Papers.arxiv_2102_07976.thm_convergence`
- `Papers.arxiv_2102_07976.thm6`
- `Papers.arxiv_2102_07976.bda_compact_global_convergence`,
  `Papers.arxiv_2102_07976.bda_compact_local_convergence`,
  `Papers.arxiv_2102_07976.bda_levelBounded_global_convergence`,
  `Papers.arxiv_2102_07976.bda_levelBounded_local_convergence`
- `Papers.arxiv_2102_07976.bda_non_lls_joint_nonvacuity`,
  `Papers.arxiv_2102_07976.bda_stationarity_joint_nonvacuity`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`), Section 5.3:
  - Theorem 5 (``, lines 932–946): `thm_convergence` and
    `thm_convergence_uniform_ll_rate`.
  - Theorem 6 (``, lines 951–994): `thm6`.
  - Section 5 introduction & Remark 2 (lines 440–446, 997–999): end-to-end BDA global and local
    convergence corollaries (`bda_compact_global_convergence`, `bda_compact_local_convergence`,
    `bda_levelBounded_global_convergence`, `bda_levelBounded_local_convergence`).

## Formalization Notes

None in Section 5.3; the local convergence corollaries inherit `Tendsto εSeq atTop (𝓝 0)` from
`thm_local` (`README.md#formalization-notes`). All results in this module depend only on
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped ContDiff InnerProductSpace

/-! ### Asymptotic rate decay and harmonic weight helpers -/

/-- Decay of the BDA lower-level complexity rate `√((1 + log K) / K^{1/4}) → 0` as `K → ∞`
(`bda_final.tex`, Section 5.3, line 945). -/
private lemma tendsto_sqrt_one_add_log_div_rpow_atTop :
    Tendsto (fun K : ℕ ↦ Real.sqrt ((1 + Real.log (K : ℝ)) / (K : ℝ) ^ ((1 : ℝ) / 4)))
      atTop (𝓝 0) := by
  have hr : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop hr).inv_tendsto_atTop.congr fun x ↦ (one_div _).symm
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ ↦ (1 + Real.log x) / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun x ↦ (add_div 1 (Real.log x) (x ^ ((1 : ℝ) / 4))).symm
  have hnat : Tendsto (fun K : ℕ ↦ (1 + Real.log (K : ℝ)) / (K : ℝ) ^ ((1 : ℝ) / 4))
      atTop (𝓝 0) :=
    hsum.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto
      (fun K : ℕ ↦ Real.sqrt ((1 + Real.log (K : ℝ)) / (K : ℝ) ^ ((1 : ℝ) / 4)))
      atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hnat
  rwa [Real.sqrt_zero] at hsqrt

private lemma harmonic_mem_Ioc {α : ℕ → ℝ} (hα : ∀ k, α k = 1 / ((k : ℝ) + 1)) (k : ℕ) :
    α k ∈ Set.Ioc 0 1 := by
  rw [hα k, Set.mem_Ioc]
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma harmonic_tendsto_zero {α : ℕ → ℝ} (hα : ∀ k, α k = 1 / ((k : ℝ) + 1)) :
    Tendsto α atTop (𝓝 0) := by
  rw [funext hα]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma harmonic_not_summable {α : ℕ → ℝ} (hα : ∀ k, α k = 1 / ((k : ℝ) + 1)) :
    ¬ Summable α := by
  intro hs
  have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
    refine hs.congr fun k ↦ ?_
    rw [hα k, Nat.cast_add, Nat.cast_one, one_div]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

private lemma harmonic_antitone {α : ℕ → ℝ} (hα : ∀ k, α k = 1 / ((k : ℝ) + 1)) :
    Antitone α := by
  intro i j hij
  rw [hα i, hα j]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

/-! ### Theorem 5: Approximation quality of BDA on compact `Y` -/

/-- Uniform non-asymptotic lower-level suboptimality rate over `x ∈ X` for BDA on compact `Y`
(`bda_final.tex`, Proof of Theorem 5, lines 939–944): there exists an `x`-independent constant
`C > 0` such that `f(x, y_K(x)) - f*(x) ≤ C √((1 + log K) / K^{1/4})` for all `K ≥ 2` and
`x ∈ X`. -/
theorem thm_convergence_uniform_ll_rate {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ s_u s_l μ β_min c_β : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hX : IsCompact X) (hY : IsCompact Y) (hYconv : Convex ℝ Y) (hy₀ : y₀ ∈ Y)
    (hSol : ∀ x ∈ X, (simpleBilevelSolSet Y F f x).Nonempty)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k = 1 / ((k : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    ∃ C > 0, ∀ K ≥ 2, ∀ x ∈ X,
      f x (ySeq K x) - lowerOptVal f x ≤
        C * Real.sqrt ((1 + Real.log (K : ℝ)) / (K : ℝ) ^ ((1 : ℝ) / 4)) := by
  intro ySeq
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨1, one_pos, fun _ _ _ hx ↦ False.elim hx⟩
  obtain ⟨x₀, hx₀⟩ := hXne
  set XY := X ×ˢ Y
  have hXY_comp : IsCompact XY := hX.prod hY
  have hXY_ne : XY.Nonempty := ⟨(x₀, y₀), hx₀, hy₀⟩
  have hXY_sub : XY ⊆ X ×ˢ Set.univ := Set.prod_mono Subset.rfl (subset_univ Y)
  obtain ⟨pφ, _, hpφ⟩ := hXY_comp.exists_isMaxOn hXY_ne (hA1.continuousOn_F.mono hXY_sub)
  set M_φ : ℝ := Function.uncurry F pφ
  have hF_le : ∀ x ∈ X, ∀ y ∈ Y, F x y ≤ M_φ :=
    fun x hx y hy ↦ isMaxOn_iff.mp hpφ (x, y) ⟨hx, hy⟩
  have hgradF_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖gradient (F p.1) p.2‖) XY :=
    continuous_norm.comp_continuousOn (hA1.continuousOn_gradF.mono hXY_sub)
  obtain ⟨pGF, _, hpGF⟩ := hXY_comp.exists_isMaxOn hXY_ne hgradF_cont
  set M_F : ℝ := ‖gradient (F pGF.1) pGF.2‖
  have hMF : ∀ x ∈ X, ∀ y ∈ Y, ‖gradient (F x) y‖ ≤ M_F :=
    fun x hx y hy ↦ isMaxOn_iff.mp hpGF (x, y) ⟨hx, hy⟩
  have hgradf_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖gradient (f p.1) p.2‖) XY :=
    continuous_norm.comp_continuousOn (hA1.continuousOn_gradf.mono hXY_sub)
  obtain ⟨pGf, _, hpGf⟩ := hXY_comp.exists_isMaxOn hXY_ne hgradf_cont
  set M_f : ℝ := ‖gradient (f pGf.1) pGf.2‖
  have hMf : ∀ x ∈ X, ∀ y ∈ Y, ‖gradient (f x) y‖ ≤ M_f :=
    fun x hx y hy ↦ isMaxOn_iff.mp hpGf (x, y) ⟨hx, hy⟩
  set D : ℝ := Metric.diam Y
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hLf0 : 0 ≤ L_f := (hA1.smooth_f hx₀).nonneg
  set C₂_max := bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f M_φ
  set C₃_max := bdaC3 μ s_u s_l L_f M₀ D M_φ
  set C₀ := (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂_max + C₃_max)
  refine ⟨max C₀ 1, lt_of_lt_of_le one_pos (le_max_right C₀ 1), fun K hK x hx ↦ ?_⟩
  obtain ⟨yBar, hyBar⟩ := hSol x hx
  have hφ_le : optimisticVal Y F f x ≤ M_φ := by
    rw [← eq_optimisticVal_of_mem_simpleBilevelSolSet hyBar]
    exact hF_le x hx yBar (simpleBilevelSolSet_subset_Y hyBar)
  have hcomp := (simple_bilevel_complexity_diam hY hYconv hy₀ (hA1.convex_F hx)
    (hA1.smooth_F hx) (hA1.lower_bound_F hx) (hA1.convex_f hx) (hA1.smooth_f hx)
    (hMF x hx) (hMf x hx) hα hβ_min hβ_mem hβ_diff hs_u hs_uL hs_l hs_lL hμ (hSol x hx) hK).2.1
  have hC2_le : bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f (optimisticVal Y F f x) ≤
      C₂_max :=
    bdaC2_mono_phi hs_u hs_uL hs_lL hLf0 hβ_min hD0 hφ_le
  have hC3_le : bdaC3 μ s_u s_l L_f M₀ D (optimisticVal Y F f x) ≤ C₃_max :=
    bdaC3_mono_phi hμ hs_u hs_lL hφ_le
  have hcoef_le :
      (D / (β_min ^ 2 * s_l)) *
        Real.sqrt (2 * bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f (optimisticVal Y F f x) +
          bdaC3 μ s_u s_l L_f M₀ D (optimisticVal Y F f x)) ≤ max C₀ 1 := by
    refine le_trans ?_ (le_max_left C₀ 1)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
  exact hcomp.trans (mul_le_mul_of_nonneg_right hcoef_le (Real.sqrt_nonneg _))

/-- **Theorem 5** (``, `bda_final.tex`, lines 932–946): under
`Assumption1`, compact `X`, compact convex `Y` with `y₀ ∈ Y`, nonemptiness of `\hat{S}(x)` on
`X`, step sizes `s_l ∈ (0, 1 / L_f)` and `s_u ∈ (0, 1 / L_F)`, aggregation weight `μ ∈ (0, 1)`,
harmonic upper-level weights `α_k = 1 / (k + 1)`, and lower-level weights `β_k ∈ [β_min, 1]`
(`β_min > 0`) satisfying `|β_k - β_{k-1}| ≤ c_β / (k + 1)^2`, the BDA inner sequence satisfies
both the lower-level and upper-level objective convergence properties. -/
theorem thm_convergence {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ s_u s_l μ β_min c_β : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hX : IsCompact X) (hY : IsCompact Y) (hYconv : Convex ℝ Y) (hy₀ : y₀ ∈ Y)
    (hSol : ∀ x ∈ X, (simpleBilevelSolSet Y F f x).Nonempty)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k = 1 / ((k : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    LLObjConvergence X f ySeq ∧ ULObjConvergence X Y F f ySeq := by
  intro ySeq
  constructor
  · rw [llObjConvergence_iff]
    obtain ⟨R_Y, hRY⟩ := hY.isBounded.exists_norm_le
    refine ⟨⟨R_Y, fun K x _ ↦ hRY _ (bdaIter_mem hY.isClosed hYconv F f μ s_u s_l α β hy₀ K x)⟩,
      fun ε hε ↦ ?_⟩
    obtain ⟨C, hC_pos, hrate⟩ := thm_convergence_uniform_ll_rate hA1 hX hY hYconv hy₀ hSol
      hs_l hs_lL hs_u hs_uL hμ hα hβ_min hβ_mem hβ_diff
    have hlim : Tendsto
        (fun K : ℕ ↦ C * Real.sqrt ((1 + Real.log (K : ℝ)) / (K : ℝ) ^ ((1 : ℝ) / 4)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_sqrt_one_add_log_div_rpow_atTop.const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max N 2, fun K hK x hx ↦ ?_⟩
    have hK2 : 2 ≤ K := (le_max_right N 2).trans hK.le
    have hKN : N ≤ K := (le_max_left N 2).trans hK.le
    exact (hrate K hK2 x hx).trans (hN K hKN).le
  · rw [ulObjConvergence_iff]
    intro x hx
    have hobj := simple_bilevel_convergence_obj hY hYconv hy₀ (hA1.convex_F hx)
      (hA1.smooth_F hx) (hA1.lower_bound_F hx) (hA1.convex_f hx) (hA1.smooth_f hx)
      (harmonic_mem_Ioc hα) (harmonic_tendsto_zero hα) (harmonic_not_summable hα)
      hβ_min hβ_mem hs_u hs_uL hs_l hs_lL hμ (hSol x hx)
    exact hobj.congr fun K ↦ (approxVal_apply F ySeq K x).symm

/-! ### Theorem 6: Unconstrained `Y = ℝ^m` convergence under uniform level-boundedness -/

/-- Nonnegative linear combination of smooth functions has Lipschitz gradient, so a forward step
of size `s` with `s * L ≤ 1` monotonically decreases the combined objective (`bda_final.tex`,
Proof of Theorem 6, lines 957–968, citing Beck Lemma 10.4). -/
private lemma linComb_step_le_self {m : ℕ}
    {F_x f_x : EuclideanSpace ℝ (Fin m) → ℝ} {L_F L_f a b s : ℝ}
    (hFsmooth : TauCeti.HasLipschitzGrad L_F F_x (gradient F_x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f f_x (gradient f_x))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hs : 0 < s) (hsL : s * max L_F L_f < 1)
    (y : EuclideanSpace ℝ (Fin m)) :
    let yNext := y - ((a * s) • gradient F_x y + (b * s) • gradient f_x y)
    a * F_x yNext + b * f_x yNext ≤ a * F_x y + b * f_x y := by
  intro yNext
  set ϕ : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ a * F_x z + b * f_x z
  set g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ a • gradient F_x z + b • gradient f_x z
  set L_ϕ : ℝ := a * L_F + b * L_f
  have hLF0 : 0 ≤ L_F := hFsmooth.nonneg
  have hLf0 : 0 ≤ L_f := hfsmooth.nonneg
  have hmax0 : 0 ≤ max L_F L_f := hLF0.trans (le_max_left L_F L_f)
  have hL_le_max : L_ϕ ≤ max L_F L_f := by
    calc a * L_F + b * L_f
        ≤ a * max L_F L_f + b * max L_F L_f :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max L_F L_f := by ring
      _ ≤ 1 * max L_F L_f := mul_le_mul_of_nonneg_right hab hmax0
      _ = max L_F L_f := one_mul _
  have hsL_ϕ : s * L_ϕ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hL_le_max hs.le).trans hsL.le
  have hϕ_smooth : TauCeti.HasLipschitzGrad L_ϕ ϕ g := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hdF := (hFsmooth.hasFDerivAt z).const_smul a
      have hdf := (hfsmooth.hasFDerivAt z).const_smul b
      convert hdF.add hdf using 1
      ext v
      simp [g]
    · have hsub : g z₁ - g z₂ =
          a • (gradient F_x z₁ - gradient F_x z₂) +
            b • (gradient f_x z₁ - gradient f_x z₂) := by
        simp only [g, smul_sub]
        abel
      rw [hsub]
      calc ‖a • (gradient F_x z₁ - gradient F_x z₂) +
              b • (gradient f_x z₁ - gradient f_x z₂)‖
          ≤ ‖a • (gradient F_x z₁ - gradient F_x z₂)‖ +
              ‖b • (gradient f_x z₁ - gradient f_x z₂)‖ := norm_add_le _ _
        _ = a * ‖gradient F_x z₁ - gradient F_x z₂‖ +
              b * ‖gradient f_x z₁ - gradient f_x z₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (L_F * ‖z₁ - z₂‖) + b * (L_f * ‖z₁ - z₂‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (hFsmooth.lipschitz z₁ z₂) ha)
              (mul_le_mul_of_nonneg_left (hfsmooth.lipschitz z₁ z₂) hb)
        _ = L_ϕ * ‖z₁ - z₂‖ := by dsimp [L_ϕ]; ring
  have hstep : yNext - y = (-s) • g y := by
    ext i
    simp only [yNext, g, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdesc := hϕ_smooth.apply_le_add_inner_add_div_norm_sq y yNext
  rw [hstep, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hdesc
  have hnonpos : (-s) * ‖g y‖ ^ 2 + L_ϕ / 2 * (s ^ 2 * ‖g y‖ ^ 2) ≤ 0 := by
    have hrew : (-s) * ‖g y‖ ^ 2 + L_ϕ / 2 * (s ^ 2 * ‖g y‖ ^ 2) =
        -(s * (1 - (s * L_ϕ) / 2) * ‖g y‖ ^ 2) := by ring
    rw [hrew]
    have hnn : 0 ≤ s * (1 - (s * L_ϕ) / 2) * ‖g y‖ ^ 2 :=
      mul_nonneg (mul_nonneg hs.le (by linarith)) (sq_nonneg _)
    linarith
  dsimp only [ϕ] at hdesc
  linarith

/-- **Theorem 6** (``, `bda_final.tex`, lines 951–994): when `f(x, y)` is uniformly
level-bounded in `y` across `x ∈ X` and `β` is nonincreasing (`Antitone β`) with equal step sizes
`s_l = s_u = s ∈ (0, 1 / max(L_F, L_f))`, the compactness assumption on `Y` in Theorem 5 can be
dropped (`Y = ℝ^m = Set.univ`), and the unconstrained BDA iteration satisfies both the
lower-level and upper-level objective convergence properties. -/
theorem thm6 {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ s μ β_min c_β : ℝ} {α β : ℕ → ℝ}
    (y₀ : EuclideanSpace ℝ (Fin m))
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hSol : ∀ x ∈ X, (simpleBilevelSolSet Set.univ F f x).Nonempty)
    (hs : 0 < s) (hsL : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k = 1 / ((k : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hβ_anti : Antitone β)
    (hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    LLObjConvergence X f ySeq ∧ ULObjConvergence X Set.univ F f ySeq := by
  intro ySeq
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨llObjConvergence_iff.mpr ⟨⟨0, fun _ _ hx ↦ False.elim hx⟩,
        fun _ _ ↦ ⟨0, fun _ _ _ hx ↦ False.elim hx⟩⟩,
      ulObjConvergence_iff.mpr fun _ hx ↦ False.elim hx⟩
  obtain ⟨m₀, hm₀⟩ := hlb.exists_lower_bound hX hA1.continuousOn_f
  have hs_F : s * L_F < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left L_F L_f) hs.le).trans_lt hsL
  have hs_f : s * L_f < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right L_F L_f) hs.le).trans_lt hsL
  have hα_anti : Antitone α := harmonic_antitone hα
  have hμ_pos : 0 < μ := hμ.1
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  -- Step 1: Monotone Lyapunov bound β_min (1 - μ) (f(x, y_k(x)) - m₀) ≤ E₀(x) (`lines 970–982`).
  let E₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ α 0 * μ * (F x y₀ - M₀) + β 0 * (1 - μ) * (f x y₀ - m₀)
  have hLyap : ∀ x ∈ X, ∀ k : ℕ,
      β_min * (1 - μ) * (f x (ySeq k x) - m₀) ≤ E₀ x := by
    intro x hx
    let E : ℕ → ℝ := fun k ↦
      α k * μ * (F x (ySeq k x) - M₀) + β k * (1 - μ) * (f x (ySeq k x) - m₀)
    have hE_step : ∀ k : ℕ, E (k + 1) ≤ E k := by
      intro k
      have hαk := harmonic_mem_Ioc hα k
      have hβk := hβ_mem k
      have ha : 0 ≤ α k * μ := mul_nonneg hαk.1.le hμ_pos.le
      have hb : 0 ≤ β k * (1 - μ) := mul_nonneg (hβ_min.le.trans hβk.1) h1μ_pos.le
      have hab : α k * μ + β k * (1 - μ) ≤ 1 := by
        have h1 : α k * μ ≤ 1 * μ := mul_le_mul_of_nonneg_right hαk.2 hμ_pos.le
        have h2 : β k * (1 - μ) ≤ 1 * (1 - μ) := mul_le_mul_of_nonneg_right hβk.2 h1μ_pos.le
        linarith
      have hsucc : ySeq (k + 1) x =
          ySeq k x - (((α k * μ) * s) • gradient (F x) (ySeq k x) +
            ((β k * (1 - μ)) * s) • gradient (f x) (ySeq k x)) := by
        rw [show ySeq (k + 1) x = _ from bdaIter_univ_succ F f μ s s α β y₀ k x]
        congr 1
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hϕ_le : (α k * μ) * F x (ySeq (k + 1) x) + (β k * (1 - μ)) * f x (ySeq (k + 1) x) ≤
          (α k * μ) * F x (ySeq k x) + (β k * (1 - μ)) * f x (ySeq k x) := by
        rw [hsucc]
        exact linComb_step_le_self (hA1.smooth_F hx) (hA1.smooth_f hx) ha hb hab hs hsL (ySeq k x)
      have hF_nn : 0 ≤ F x (ySeq (k + 1) x) - M₀ :=
        sub_nonneg.mpr (hA1.lower_bound_F hx (ySeq (k + 1) x))
      have hf_nn : 0 ≤ f x (ySeq (k + 1) x) - m₀ :=
        sub_nonneg.mpr (hm₀ x hx (ySeq (k + 1) x))
      have hα_dec : α (k + 1) * μ * (F x (ySeq (k + 1) x) - M₀) ≤
          α k * μ * (F x (ySeq (k + 1) x) - M₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hα_anti (Nat.le_succ k)) hμ_pos.le) hF_nn
      have hβ_dec : β (k + 1) * (1 - μ) * (f x (ySeq (k + 1) x) - m₀) ≤
          β k * (1 - μ) * (f x (ySeq (k + 1) x) - m₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hβ_anti (Nat.le_succ k)) h1μ_pos.le) hf_nn
      dsimp only [E]
      linarith
    have hE_anti : Antitone E := antitone_nat_of_succ_le hE_step
    intro k
    have hEk_le_E0 : E k ≤ E₀ x := by
      have h0 := hE_anti (Nat.zero_le k)
      have hy0_eq : ySeq 0 x = y₀ := bdaIter_zero Set.univ F f μ s s α β y₀ x
      dsimp only [E, E₀] at h0 ⊢
      rwa [hy0_eq] at h0
    have hF_nn : 0 ≤ α k * μ * (F x (ySeq k x) - M₀) :=
      mul_nonneg (mul_nonneg (harmonic_mem_Ioc hα k).1.le hμ_pos.le)
        (sub_nonneg.mpr (hA1.lower_bound_F hx (ySeq k x)))
    have hβ_low : β_min * (1 - μ) * (f x (ySeq k x) - m₀) ≤
        β k * (1 - μ) * (f x (ySeq k x) - m₀) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hβ_mem k).1 h1μ_pos.le)
        (sub_nonneg.mpr (hm₀ x hx (ySeq k x)))
    dsimp only [E] at hEk_le_E0
    linarith
  -- Step 2: Uniform iterate norm bound `‖y_k(x)‖ ≤ R₁` and solution norm bound `‖y‖ ≤ R₂`.
  have hFy0_cont : ContinuousOn (fun x ↦ F x y₀) X :=
    hA1.continuousOn_F.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, trivial⟩
  have hfy0_cont : ContinuousOn (fun x ↦ f x y₀) X :=
    hA1.continuousOn_f.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, trivial⟩
  have hE0_cont : ContinuousOn E₀ X :=
    (continuousOn_const.mul (hFy0_cont.sub continuousOn_const)).add
      (continuousOn_const.mul (hfy0_cont.sub continuousOn_const))
  obtain ⟨xE, _, hxE⟩ := hX.exists_isMaxOn hXne hE0_cont
  set M_E : ℝ := E₀ xE
  have hf_iter_bdd : ∀ k : ℕ, ∀ x ∈ X,
      f x (ySeq k x) ≤ m₀ + M_E / (β_min * (1 - μ)) := by
    intro k x hx
    have hden : 0 < β_min * (1 - μ) := mul_pos hβ_min h1μ_pos
    have h1 : β_min * (1 - μ) * (f x (ySeq k x) - m₀) ≤ M_E :=
      (hLyap x hx k).trans (isMaxOn_iff.mp hxE x hx)
    have h2 : f x (ySeq k x) - m₀ ≤ M_E / (β_min * (1 - μ)) := by
      rw [le_div_iff₀ hden]
      linarith
    linarith
  obtain ⟨R₁, _, hR₁⟩ := hlb.exists_norm_le (m₀ + M_E / (β_min * (1 - μ)))
  have hySeq_norm : ∀ k : ℕ, ∀ x ∈ X, ‖ySeq k x‖ ≤ R₁ :=
    fun k x hx ↦ hR₁ x hx (ySeq k x) (hf_iter_bdd k x hx)
  obtain ⟨xS, _, hxS⟩ := hX.exists_isMaxOn hXne hfy0_cont
  obtain ⟨R₂, _, hR₂⟩ := hlb.exists_norm_le (f xS y₀)
  have hsol_norm : ∀ x ∈ X, ∀ y ∈ lowerSolSet f x, ‖y‖ ≤ R₂ := by
    intro x hx y hy
    have hle : f x y ≤ f xS y₀ :=
      (mem_lowerSolSet_iff.mp hy y₀).trans (isMaxOn_iff.mp hxS x hx)
    exact hR₂ x hx y hle
  -- Step 3: Compact ball `C` containing `y₀`, all iterates `y_k(x)` (including unprojected steps
  -- `\hat{y}_{k+1}(x) = y_{k+1}(x)`), and all lower-level minimizers `S(x)`.
  set R : ℝ := max ‖y₀‖ (max R₁ R₂)
  set C : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R
  have hC_comp : IsCompact C := isCompact_closedBall 0 R
  have hC_conv : Convex ℝ C := convex_closedBall 0 R
  have hy₀_C : y₀ ∈ C := mem_closedBall_zero_iff.mpr (le_max_left _ _)
  have hinter_eq : ∀ x ∈ X, C ∩ lowerSolSet f x = Set.univ ∩ lowerSolSet f x := by
    intro x hx
    ext y
    simp only [mem_inter_iff, mem_univ, true_and, and_iff_right_iff_imp]
    intro hy
    exact mem_closedBall_zero_iff.mpr
      ((hsol_norm x hx y hy).trans ((le_max_right R₁ R₂).trans (le_max_right ‖y₀‖ _)))
  have hSol_C : ∀ x ∈ X, (simpleBilevelSolSet C F f x).Nonempty := by
    intro x hx
    rw [simpleBilevelSolSet_def, hinter_eq x hx, ← simpleBilevelSolSet_def]
    exact hSol x hx
  have hopt_eq : ∀ x ∈ X, optimisticVal C F f x = optimisticVal Set.univ F f x := by
    intro x hx
    rw [optimisticVal_def, hinter_eq x hx, ← optimisticVal_def]
  have hiter_eq : ∀ k : ℕ, ∀ x ∈ X, bdaIter C F f μ s s α β y₀ k x = ySeq k x := by
    intro k x hx
    induction k with
    | zero =>
      dsimp only [ySeq]
      rw [bdaIter_zero, bdaIter_zero]
    | succ k ih =>
      rw [bdaIter_succ, ih, bdaStep_def]
      have hnext : ySeq k x - ((μ * α k * s) • gradient (F x) (ySeq k x) +
          ((1 - μ) * β k * s) • gradient (f x) (ySeq k x)) = ySeq (k + 1) x :=
        (bdaIter_univ_succ F f μ s s α β y₀ k x).symm
      rw [hnext]
      have hmemC : ySeq (k + 1) x ∈ C := mem_closedBall_zero_iff.mpr
        ((hySeq_norm (k + 1) x hx).trans ((le_max_left R₁ R₂).trans (le_max_right ‖y₀‖ _)))
      exact Optimization.metricProj_eq_self hmemC
  -- Step 4: Conclude from Theorem 5 (`thm_convergence`) applied to `C`.
  obtain ⟨hLL_C, hUL_C⟩ := thm_convergence hA1 hX hC_comp hC_conv hy₀_C hSol_C
    hs hs_f hs hs_F hμ hα hβ_min hβ_mem hβ_diff
  constructor
  · obtain ⟨⟨R_C, hRC⟩, heps_C⟩ := llObjConvergence_iff.mp hLL_C
    refine llObjConvergence_iff.mpr ⟨⟨R_C, fun K x hx ↦ ?_⟩, fun ε hε ↦ ?_⟩
    · rw [← hiter_eq K x hx]
      exact hRC K x hx
    · obtain ⟨k₀, hk₀⟩ := heps_C ε hε
      refine ⟨k₀, fun K hK x hx ↦ ?_⟩
      rw [← hiter_eq K x hx]
      exact hk₀ K hK x hx
  · rw [ulObjConvergence_iff]
    intro x hx
    rw [← hopt_eq x hx]
    exact (ulObjConvergence_iff.mp hUL_C x hx).congr fun K ↦ by
      simp only [approxVal_apply, hiter_eq K x hx]

/-! ### End-to-end BDA outer global and local convergence corollaries -/

private lemma bddBelow_f_of_simpleBilevelSolSet_nonempty {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hSol : (simpleBilevelSolSet Y F f x).Nonempty) :
    BddBelow (Set.range (f x)) := by
  obtain ⟨yBar, hyBar⟩ := hSol
  exact bddBelow_range_of_lowerSolSet_nonempty
    ⟨yBar, simpleBilevelSolSet_subset_lowerSolSet hyBar⟩

/-- End-to-end global minimizer and optimal-value convergence of BDA on compact `Y`, combining
Theorem 5 (`thm_convergence`) with Theorem 1 (`thm_general`). -/
theorem bda_compact_global_convergence {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ s_u s_l μ β_min c_β : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hX : IsCompact X) (hXne : X.Nonempty)
    (hY : IsCompact Y) (hYconv : Convex ℝ Y) (hy₀ : y₀ ∈ Y)
    (hSol : ∀ x ∈ X, (simpleBilevelSolSet Y F f x).Nonempty)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k = 1 / ((k : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2)
    (hxSeq : ∀ K, xSeq K ∈ X)
    (heps_min : ∀ K, ∀ x ∈ X,
      approxVal F (bdaIter Y F f μ s_u s_l α β y₀) K (xSeq K) ≤
        approxVal F (bdaIter Y F f μ s_u s_l α β y₀) K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0)) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    (∀ xBar, MapClusterPt xBar atTop xSeq →
      xBar ∈ X ∧ IsMinOn (optimisticVal Y F f) X xBar) ∧
    Tendsto (fun K ↦ sInf (approxVal F ySeq K '' X))
      atTop (𝓝 (sInf (optimisticVal Y F f '' X))) := by
  obtain ⟨hLL, hUL⟩ := thm_convergence hA1 hX hY hYconv hy₀ hSol
    hs_l hs_lL hs_u hs_uL hμ hα hβ_min hβ_mem hβ_diff
  exact thm_general hA1 hX hXne hY.isClosed
    (fun x hx ↦ bddBelow_f_of_simpleBilevelSolSet_nonempty (hSol x hx))
    (fun K x _ ↦ bdaIter_mem hY.isClosed hYconv F f μ s_u s_l α β hy₀ K x)
    hUL hLL hxSeq heps_min heps

/-- End-to-end uniform-radius local minimizer convergence of BDA on compact `Y`, combining
Theorem 5 (`thm_convergence`) with Theorem 2 (`thm_local` and `thm_local_exists_radius`). -/
theorem bda_compact_local_convergence {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ s_u s_l μ β_min c_β δ : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hX : IsCompact X) (hY : IsCompact Y) (hYconv : Convex ℝ Y) (hy₀ : y₀ ∈ Y)
    (hSol : ∀ x ∈ X, (simpleBilevelSolSet Y F f x).Nonempty)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k = 1 / ((k : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2)
    (hxSeq : ∀ K, xSeq K ∈ X) (hδ : 0 < δ)
    (heps_min : ∀ K, ∀ x ∈ Metric.ball (xSeq K) δ ∩ X,
      approxVal F (bdaIter Y F f μ s_u s_l α β y₀) K (xSeq K) ≤
        approxVal F (bdaIter Y F f μ s_u s_l α β y₀) K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0))
    (hclus : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧
      (∀ x ∈ Metric.ball xBar (δ / 2) ∩ X,
        optimisticVal Y F f xBar ≤ optimisticVal Y F f x) ∧
      IsLocalMinOn (optimisticVal Y F f) X xBar := by
  obtain ⟨hLL, hUL⟩ := thm_convergence hA1 hX hY hYconv hy₀ hSol
    hs_l hs_lL hs_u hs_uL hμ hα hβ_min hβ_mem hβ_diff
  have hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)) :=
    fun x hx ↦ bddBelow_f_of_simpleBilevelSolSet_nonempty (hSol x hx)
  have hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y := fun x hx y _ ↦ hA1.lower_bound_F hx y
  have hyY : ∀ K, ∀ x ∈ X, bdaIter Y F f μ s_u s_l α β y₀ K x ∈ Y :=
    fun K x _ ↦ bdaIter_mem hY.isClosed hYconv F f μ s_u s_l α β hy₀ K x
  obtain ⟨hxBar, hball⟩ := thm_local hX.isClosed hY.isClosed hA1.continuousOn_F hA1.continuousOn_f
    hbdd_f hbdd_F hyY hUL hLL hxSeq hδ heps_min heps hclus
  have hloc := (thm_local_exists_radius hX.isClosed hY.isClosed hA1.continuousOn_F
    hA1.continuousOn_f hbdd_f hbdd_F hyY hUL hLL hxSeq hδ heps_min heps hclus).2.2
  exact ⟨hxBar, hball, hloc⟩

/-- End-to-end global minimizer and optimal-value convergence of unconstrained BDA (`Y = ℝ^m`)
under uniform level-boundedness of `f`, combining Theorem 6 (`thm6`) with Theorem 1
(`thm_general`). -/
theorem bda_levelBounded_global_convergence {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ s μ β_min c_β : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X) (hXne : X.Nonempty)
    (hSol : ∀ x ∈ X, (simpleBilevelSolSet Set.univ F f x).Nonempty)
    (hs : 0 < s) (hsL : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k = 1 / ((k : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hβ_anti : Antitone β)
    (hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2)
    (hxSeq : ∀ K, xSeq K ∈ X)
    (heps_min : ∀ K, ∀ x ∈ X,
      approxVal F (bdaIter Set.univ F f μ s s α β y₀) K (xSeq K) ≤
        approxVal F (bdaIter Set.univ F f μ s s α β y₀) K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0)) :
    let ySeq := bdaIter Set.univ F f μ s s α β y₀
    (∀ xBar, MapClusterPt xBar atTop xSeq →
      xBar ∈ X ∧ IsMinOn (optimisticVal Set.univ F f) X xBar) ∧
    Tendsto (fun K ↦ sInf (approxVal F ySeq K '' X))
      atTop (𝓝 (sInf (optimisticVal Set.univ F f '' X))) := by
  obtain ⟨hLL, hUL⟩ := thm6 y₀ hA1 hlb hX hSol hs hsL hμ hα hβ_min hβ_mem hβ_anti hβ_diff
  exact thm_general hA1 hX hXne isClosed_univ
    (fun x hx ↦ bddBelow_f_of_simpleBilevelSolSet_nonempty (hSol x hx))
    (fun _ _ _ ↦ Set.mem_univ _) hUL hLL hxSeq heps_min heps

/-- End-to-end uniform-radius local minimizer convergence of unconstrained BDA (`Y = ℝ^m`) under
uniform level-boundedness of `f`, combining Theorem 6 (`thm6`) with Theorem 2 (`thm_local` and
`thm_local_exists_radius`). -/
theorem bda_levelBounded_local_convergence {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L_F L_f M₀ s μ β_min c_β δ : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hlb : IsUniformlyLevelBounded X f)
    (hX : IsCompact X)
    (hSol : ∀ x ∈ X, (simpleBilevelSolSet Set.univ F f x).Nonempty)
    (hs : 0 < s) (hsL : s * max L_F L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1)
    (hα : ∀ k, α k = 1 / ((k : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ k, β k ∈ Set.Icc β_min 1)
    (hβ_anti : Antitone β)
    (hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2)
    (hxSeq : ∀ K, xSeq K ∈ X) (hδ : 0 < δ)
    (heps_min : ∀ K, ∀ x ∈ Metric.ball (xSeq K) δ ∩ X,
      approxVal F (bdaIter Set.univ F f μ s s α β y₀) K (xSeq K) ≤
        approxVal F (bdaIter Set.univ F f μ s s α β y₀) K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0))
    (hclus : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧
      (∀ x ∈ Metric.ball xBar (δ / 2) ∩ X,
        optimisticVal Set.univ F f xBar ≤ optimisticVal Set.univ F f x) ∧
      IsLocalMinOn (optimisticVal Set.univ F f) X xBar := by
  obtain ⟨hLL, hUL⟩ := thm6 y₀ hA1 hlb hX hSol hs hsL hμ hα hβ_min hβ_mem hβ_anti hβ_diff
  have hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)) :=
    fun x hx ↦ bddBelow_f_of_simpleBilevelSolSet_nonempty (hSol x hx)
  have hbdd_F : ∀ x ∈ X, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))), M₀ ≤ F x y :=
    fun x hx y _ ↦ hA1.lower_bound_F hx y
  have hyY : ∀ K, ∀ x ∈ X,
      bdaIter Set.univ F f μ s s α β y₀ K x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) :=
    fun _ _ _ ↦ Set.mem_univ _
  obtain ⟨hxBar, hball⟩ := thm_local hX.isClosed isClosed_univ hA1.continuousOn_F
    hA1.continuousOn_f hbdd_f hbdd_F hyY hUL hLL hxSeq hδ heps_min heps hclus
  have hloc := (thm_local_exists_radius hX.isClosed isClosed_univ hA1.continuousOn_F
    hA1.continuousOn_f hbdd_f hbdd_F hyY hUL hLL hxSeq hδ heps_min heps hclus).2.2
  exact ⟨hxBar, hball, hloc⟩

/-! ### Intended-domain `2D × 2D` non-LLS joint non-vacuity of Theorems 5 and 6 -/

/-- One-sided quadratic penalty `(max u 0)^2` satisfies the exact convex-smoothness sandwich
`0 ≤ (max v 0)^2 - (max u 0)^2 - 2 (max u 0)(v - u) ≤ (v - u)^2`. -/
private lemma sq_max_zero_sandwich (u v : ℝ) :
    0 ≤ max v 0 ^ 2 - max u 0 ^ 2 - 2 * max u 0 * (v - u) ∧
      max v 0 ^ 2 - max u 0 ^ 2 - 2 * max u 0 * (v - u) ≤ (v - u) ^ 2 := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
    exact ⟨by ring_nf; rfl, by nlinarith⟩
  · rw [max_eq_right hu, max_eq_left hv]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [max_eq_left hu, max_eq_right hv]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [max_eq_left hu, max_eq_left hv]
    have hid : v ^ 2 - u ^ 2 - 2 * u * (v - u) = (v - u) ^ 2 := by ring
    rw [hid]
    exact ⟨sq_nonneg _, le_rfl⟩

/-- Deadzone penalty `θ(t) := (max (t - 1) 0)^2 + (max (-t - 1) 0)^2` and its derivative
`θ'(t) := 2 (max (t - 1) 0 - max (-t - 1) 0)`. -/
private def deadzonePenalty (t : ℝ) : ℝ :=
  max (t - 1) 0 ^ 2 + max (-t - 1) 0 ^ 2

private def deadzoneDeriv (t : ℝ) : ℝ :=
  2 * (max (t - 1) 0 - max (-t - 1) 0)

private lemma deadzonePenalty_nonneg (t : ℝ) : 0 ≤ deadzonePenalty t := by
  dsimp [deadzonePenalty]
  positivity

private lemma deadzonePenalty_eq_zero_iff (t : ℝ) :
    deadzonePenalty t = 0 ↔ t ∈ Set.Icc (-1) 1 := by
  dsimp [deadzonePenalty]
  rw [Set.mem_Icc]
  constructor
  · intro h
    have h1 : max (t - 1) 0 ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (max (-t - 1) 0)]) (sq_nonneg _)
    have h2 : max (-t - 1) 0 ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (max (t - 1) 0)]) (sq_nonneg _)
    have hm1 : max (t - 1) 0 ≤ 0 := (sq_eq_zero_iff.mp h1).le
    have hm2 : max (-t - 1) 0 ≤ 0 := (sq_eq_zero_iff.mp h2).le
    exact ⟨by linarith [le_max_left (-t - 1) 0], by linarith [le_max_left (t - 1) 0]⟩
  · rintro ⟨hlow, hhigh⟩
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num

private lemma abs_le_of_deadzonePenalty_le {t B : ℝ} (ht : deadzonePenalty t ≤ B) :
    |t| ≤ 1 + Real.sqrt B := by
  dsimp [deadzonePenalty] at ht
  have h1 : max (t - 1) 0 ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (le_max_right (t - 1) 0)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (max (-t - 1) 0)])
  have h2 : max (-t - 1) 0 ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (le_max_right (-t - 1) 0)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (max (t - 1) 0)])
  rw [abs_le]
  exact ⟨by linarith [le_max_left (-t - 1) 0, Real.sqrt_nonneg B],
    by linarith [le_max_left (t - 1) 0, Real.sqrt_nonneg B]⟩

private lemma deadzone_sandwich (t s : ℝ) :
    0 ≤ deadzonePenalty s - deadzonePenalty t - deadzoneDeriv t * (s - t) ∧
      deadzonePenalty s - deadzonePenalty t - deadzoneDeriv t * (s - t) ≤ 2 * (s - t) ^ 2 := by
  obtain ⟨hl1, hu1⟩ := sq_max_zero_sandwich (t - 1) (s - 1)
  obtain ⟨hl2, hu2⟩ := sq_max_zero_sandwich (-t - 1) (-s - 1)
  dsimp [deadzonePenalty, deadzoneDeriv]
  exact ⟨by linarith, by linarith⟩

private lemma deadzoneDeriv_lipschitz (t₁ t₂ : ℝ) :
    |deadzoneDeriv t₁ - deadzoneDeriv t₂| ≤ 2 * |t₁ - t₂| := by
  have hpiece : ∀ t : ℝ,
      (t ≤ -1 → deadzoneDeriv t = 2 * (t + 1)) ∧
      (-1 ≤ t ∧ t ≤ 1 → deadzoneDeriv t = 0) ∧
      (1 ≤ t → deadzoneDeriv t = 2 * (t - 1)) := by
    intro t
    dsimp [deadzoneDeriv]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have habs := abs_nonneg (t₁ - t₂)
  have hpos_le := le_abs_self (t₁ - t₂)
  have hneg_le := neg_le_abs (t₁ - t₂)
  rw [abs_le]
  rcases le_total t₁ (-1) with h1 | h1
  · rw [(hpiece t₁).1 h1]
    rcases le_total t₂ (-1) with h2 | h2
    · rw [(hpiece t₂).1 h2]; exact ⟨by linarith, by linarith⟩
    · rcases le_total t₂ 1 with h2' | h2'
      · rw [(hpiece t₂).2.1 ⟨h2, h2'⟩]; exact ⟨by linarith, by linarith⟩
      · rw [(hpiece t₂).2.2 h2']; exact ⟨by linarith, by linarith⟩
  · rcases le_total t₁ 1 with h1' | h1'
    · rw [(hpiece t₁).2.1 ⟨h1, h1'⟩]
      rcases le_total t₂ (-1) with h2 | h2
      · rw [(hpiece t₂).1 h2]; exact ⟨by linarith, by linarith⟩
      · rcases le_total t₂ 1 with h2' | h2'
        · rw [(hpiece t₂).2.1 ⟨h2, h2'⟩]; exact ⟨by linarith, by linarith⟩
        · rw [(hpiece t₂).2.2 h2']; exact ⟨by linarith, by linarith⟩
    · rw [(hpiece t₁).2.2 h1']
      rcases le_total t₂ (-1) with h2 | h2
      · rw [(hpiece t₂).1 h2]; exact ⟨by linarith, by linarith⟩
      · rcases le_total t₂ 1 with h2' | h2'
        · rw [(hpiece t₂).2.1 ⟨h2, h2'⟩]; exact ⟨by linarith, by linarith⟩
        · rw [(hpiece t₂).2.2 h2']; exact ⟨by linarith, by linarith⟩

/-- From the global convex-smoothness quadratic sandwich
`0 ≤ ψ v - ψ u - ⟪g u, v - u⟫ ≤ C ‖v - u‖^2`, deduce both `ConvexOn ℝ Set.univ ψ` and
`HasFDerivAt ψ (innerSL ℝ (g u)) u`. -/
private lemma convexOn_and_hasFDerivAt_of_sandwich {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ψ : H → ℝ} {g : H → H} {C : ℝ} (hC : 0 ≤ C)
    (hsand : ∀ u v : H,
      0 ≤ ψ v - ψ u - ⟪g u, v - u⟫_ℝ ∧ ψ v - ψ u - ⟪g u, v - u⟫_ℝ ≤ C * ‖v - u‖ ^ 2) :
    ConvexOn ℝ Set.univ ψ ∧ ∀ u : H, HasFDerivAt ψ (innerSL ℝ (g u)) u := by
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, fun u ↦ ?_⟩
  · set w := a • u + b • v
    have h1 := mul_nonneg ha (hsand w u).1
    have h2 := mul_nonneg hb (hsand w v).1
    have hcomb : a • (u - w) + b • (v - w) = 0 := by
      calc a • (u - w) + b • (v - w)
          = (a • u + b • v) - (a + b) • w := by rw [smul_sub, smul_sub, add_smul]; abel
        _ = 0 := by rw [hab, one_smul]; exact sub_self w
    have hinn : a * ⟪g w, u - w⟫_ℝ + b * ⟪g w, v - w⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
        inner_zero_right]
    have hexp1 : a * (ψ u - ψ w - ⟪g w, u - w⟫_ℝ) = a * ψ u - a * ψ w - a * ⟪g w, u - w⟫_ℝ := by
      ring
    have hexp2 : b * (ψ v - ψ w - ⟪g w, v - w⟫_ℝ) = b * ψ v - b * ψ w - b * ⟪g w, v - w⟫_ℝ := by
      ring
    have hsum_w : (a + b) * ψ w = ψ w := by rw [hab, one_mul]
    simp only [smul_eq_mul]
    linarith
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hC1_pos : 0 < C + 1 := by linarith
    have hδ : 0 < c / (C + 1) := div_pos hc hC1_pos
    filter_upwards [Metric.ball_mem_nhds (0 : H) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    obtain ⟨hlow, hhigh⟩ := hsand u (u + h)
    rw [add_sub_cancel_left] at hlow hhigh
    change ‖ψ (u + h) - ψ u - ⟪g u, h⟫_ℝ‖ ≤ c * ‖h‖
    rw [Real.norm_eq_abs, abs_of_nonneg hlow]
    have hCh : C * ‖h‖ ≤ c := by
      have h1 : (C + 1) * ‖h‖ ≤ c := ((lt_div_iff₀' hC1_pos).mp hh).le
      nlinarith [norm_nonneg h]
    calc ψ (u + h) - ψ u - ⟪g u, h⟫_ℝ
        ≤ C * ‖h‖ ^ 2 := hhigh
      _ = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

/-- Concrete `2D × 2D` (`EuclideanSpace ℝ (Fin 2)`) non-Lower-Level-Singleton (non-LLS) bi-level
optimization instance on which **all** hypotheses of both Theorem 5 (`thm_convergence`) and
Theorem 6 (`thm6`) hold simultaneously while `lowerSolSet f x` has multiple (in fact uncountably
many) global minimizers for every `x ∈ X`, hence both the constrained and unconstrained BDA
trajectories satisfy `LLObjConvergence` and `ULObjConvergence`. -/
theorem bda_non_lls_joint_nonvacuity :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
    let θ : ℝ → ℝ := fun t ↦ max (t - 1) 0 ^ 2 + max (-t - 1) 0 ^ 2
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ 1 / 2 * ‖x‖ ^ 2 + 1 / 2 * ‖y‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ θ (y 0 - x 0) + θ (y 1 - x 1)
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let β : ℕ → ℝ := fun k ↦ 1 / 2 + 1 / (2 * ((k : ℝ) + 1))
    let y₀ : EuclideanSpace ℝ (Fin 2) := 0
    Assumption1 X F f 1 2 0 ∧
    IsUniformlyLevelBounded X f ∧
    IsCompact X ∧ X.Nonempty ∧ IsCompact Y ∧ Convex ℝ Y ∧ y₀ ∈ Y ∧
    (∀ x ∈ X, (simpleBilevelSolSet Y F f x).Nonempty) ∧
    (∀ x ∈ X, (simpleBilevelSolSet Set.univ F f x).Nonempty) ∧
    (∀ x ∈ X, ¬ (lowerSolSet f x).Subsingleton) ∧
    Antitone β ∧ (∀ k, β k ∈ Set.Icc (1 / 2) 1) ∧
    (∀ k ≥ 1, |β k - β (k - 1)| ≤ 1 / ((k : ℝ) + 1) ^ 2) ∧
    (LLObjConvergence X f (bdaIter Y F f (1 / 2) (1 / 4) (1 / 4) α β y₀) ∧
      ULObjConvergence X Y F f (bdaIter Y F f (1 / 2) (1 / 4) (1 / 4) α β y₀)) ∧
    (LLObjConvergence X f (bdaIter Set.univ F f (1 / 2) (1 / 4) (1 / 4) α β y₀) ∧
      ULObjConvergence X Set.univ F f (bdaIter Set.univ F f (1 / 2) (1 / 4) (1 / 4) α β y₀)) := by
  intro X Y θ F f α β y₀
  have hf_eq : ∀ x y, f x y = deadzonePenalty (y 0 - x 0) + deadzonePenalty (y 1 - x 1) :=
    fun _ _ ↦ rfl
  have hgrad_F : ∀ x y : EuclideanSpace ℝ (Fin 2), gradient (F x) y = y := by
    intro x y
    have hrew : F x = fun z ↦ 1 / 2 * ‖x‖ ^ 2 + ‖z‖ ^ 2 / 2 := by ext z; dsimp [F]; ring
    rw [hrew]
    have hfd := (hasFDerivAt_const (1 / 2 * ‖x‖ ^ 2) y).add
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt y)
    have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        1 / 2 * ‖x‖ ^ 2 + ‖z‖ ^ 2 / 2) y y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp
    exact hgrad.gradient
  let g_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ WithLp.toLp 2 fun i : Fin 2 ↦ deadzoneDeriv (y i - x i)
  have hnorm_sq_fin2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hf_sand : ∀ x u v : EuclideanSpace ℝ (Fin 2),
      0 ≤ f x v - f x u - ⟪g_f x u, v - u⟫_ℝ ∧
        f x v - f x u - ⟪g_f x u, v - u⟫_ℝ ≤ 2 * ‖v - u‖ ^ 2 := by
    intro x u v
    obtain ⟨hl0, hu0⟩ := deadzone_sandwich (u 0 - x 0) (v 0 - x 0)
    obtain ⟨hl1, hu1⟩ := deadzone_sandwich (u 1 - x 1) (v 1 - x 1)
    have hinn : ⟪g_f x u, v - u⟫_ℝ =
        deadzoneDeriv (u 0 - x 0) * (v 0 - u 0) +
          deadzoneDeriv (u 1 - x 1) * (v 1 - u 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [g_f, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      ring
    have hsub0 : (v 0 - x 0) - (u 0 - x 0) = v 0 - u 0 := by ring
    have hsub1 : (v 1 - x 1) - (u 1 - x 1) = v 1 - u 1 := by ring
    rw [hsub0] at hl0 hu0
    rw [hsub1] at hl1 hu1
    have hns := hnorm_sq_fin2 (v - u)
    simp only [PiLp.sub_apply] at hns
    rw [hinn, hns, hf_eq x v, hf_eq x u]
    exact ⟨by linarith, by linarith⟩
  have hgrad_f : ∀ x y : EuclideanSpace ℝ (Fin 2), gradient (f x) y = g_f x y := by
    intro x y
    have hfd := (convexOn_and_hasFDerivAt_of_sandwich (by norm_num) (hf_sand x)).2 y
    have hgrad : HasGradientAt (f x) (g_f x y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp
    exact hgrad.gradient
  have hA1 : Assumption1 X F f 1 2 0 := by
    rw [assumption1_iff]
    have hcont_pen : Continuous θ := by
      dsimp only [θ]
      fun_prop
    have hcont_der : Continuous deadzoneDeriv := by
      change Continuous (fun t : ℝ ↦ 2 * (max (t - 1) 0 - max (-t - 1) 0))
      fun_prop
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)).add
        (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))).continuousOn
    · have hfn : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          gradient (F p.1) p.2) = Prod.snd := by ext p i; simp [hgrad_F]
      rw [hfn]
      exact continuous_snd.continuousOn
    · have hcoord : ∀ i : Fin 2, Continuous
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i - p.1 i) :=
        fun i ↦ ((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
          ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
      have hcont_f : Continuous (Function.uncurry f) :=
        (hcont_pen.comp (hcoord 0)).add (hcont_pen.comp (hcoord 1))
      exact hcont_f.continuousOn
    · have hfn : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          gradient (f p.1) p.2) = fun p ↦ g_f p.1 p.2 := by ext p i; simp [hgrad_f]
      rw [hfn]
      have hcoord : ∀ i : Fin 2, Continuous
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            deadzoneDeriv (p.2 i - p.1 i)) :=
        fun i ↦ hcont_der.comp (((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
          ((PiLp.continuous_apply 2 _ i).comp continuous_fst))
      exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi hcoord)).continuousOn
    · intro x _
      rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨zero_le_one, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
      · rw [hgrad_F x y]
        have hrew : F x = fun z ↦ 1 / 2 * ‖x‖ ^ 2 + ‖z‖ ^ 2 / 2 := by ext z; dsimp [F]; ring
        rw [hrew]
        convert (hasFDerivAt_const (1 / 2 * ‖x‖ ^ 2) y).add
          ((TauCeti.hasLipschitzGrad_half_norm_sq
            (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt y) using 1
        ext v
        simp
      · simp [hgrad_F]
    · intro x _
      have hF_sand : ∀ u v : EuclideanSpace ℝ (Fin 2),
          0 ≤ F x v - F x u - ⟪u, v - u⟫_ℝ ∧
            F x v - F x u - ⟪u, v - u⟫_ℝ ≤ 1 * ‖v - u‖ ^ 2 := by
        intro u v
        have hns : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
          have hv : v = u + (v - u) := by abel
          calc ‖v‖ ^ 2 = ‖u + (v - u)‖ ^ 2 := by rw [← hv]
            _ = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := norm_add_sq_real u (v - u)
        dsimp only [F]
        exact ⟨by linarith [sq_nonneg ‖v - u‖], by linarith [sq_nonneg ‖v - u‖]⟩
      exact (convexOn_and_hasFDerivAt_of_sandwich zero_le_one hF_sand).1
    · intro x _ y
      dsimp only [F]
      positivity
    · intro x _
      rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨by norm_num, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
      · rw [hgrad_f x y]
        exact (convexOn_and_hasFDerivAt_of_sandwich (by norm_num) (hf_sand x)).2 y
      · rw [hgrad_f x y₁, hgrad_f x y₂]
        have hl0 := deadzoneDeriv_lipschitz (y₁ 0 - x 0) (y₂ 0 - x 0)
        have hl1 := deadzoneDeriv_lipschitz (y₁ 1 - x 1) (y₂ 1 - x 1)
        rw [show (y₁ 0 - x 0) - (y₂ 0 - x 0) = y₁ 0 - y₂ 0 by ring] at hl0
        rw [show (y₁ 1 - x 1) - (y₂ 1 - x 1) = y₁ 1 - y₂ 1 by ring] at hl1
        have hsq0 := pow_le_pow_left₀ (abs_nonneg _) hl0 2
        have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hl1 2
        rw [sq_abs, mul_pow, sq_abs] at hsq0 hsq1
        have hg_sq := hnorm_sq_fin2 (g_f x y₁ - g_f x y₂)
        have hy_sq := hnorm_sq_fin2 (y₁ - y₂)
        simp only [g_f, PiLp.sub_apply] at hg_sq hy_sq
        have htot : ‖g_f x y₁ - g_f x y₂‖ ^ 2 ≤ (2 * ‖y₁ - y₂‖) ^ 2 := by
          rw [hg_sq, mul_pow, hy_sq]
          linarith
        exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using htot)
    · intro x _
      exact (convexOn_and_hasFDerivAt_of_sandwich (by norm_num) (hf_sand x)).1
  have hlb : IsUniformlyLevelBounded X f := by
    rw [isUniformlyLevelBounded_iff]
    intro lv
    set B := max lv 0
    refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 2 * (2 + Real.sqrt B)) |>.subset ?_
    rintro y ⟨x, hxX, hfxy⟩
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxX
    have hx0 : |x 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx_norm
    have hx1 : |x 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans hx_norm
    have hfB : deadzonePenalty (y 0 - x 0) + deadzonePenalty (y 1 - x 1) ≤ B := by
      rw [← hf_eq x y]
      exact hfxy.trans (le_max_left lv 0)
    have hd0 : deadzonePenalty (y 0 - x 0) ≤ B := by
      linarith [deadzonePenalty_nonneg (y 1 - x 1)]
    have hd1 : deadzonePenalty (y 1 - x 1) ≤ B := by
      linarith [deadzonePenalty_nonneg (y 0 - x 0)]
    have hy0 : |y 0| ≤ 2 + Real.sqrt B := by
      have := abs_le_of_deadzonePenalty_le hd0
      have htri := abs_add_le (x 0) (y 0 - x 0)
      rw [add_sub_cancel] at htri
      linarith
    have hy1 : |y 1| ≤ 2 + Real.sqrt B := by
      have := abs_le_of_deadzonePenalty_le hd1
      have htri := abs_add_le (x 1) (y 1 - x 1)
      rw [add_sub_cancel] at htri
      linarith
    have hsq0 := pow_le_pow_left₀ (abs_nonneg _) hy0 2
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hy1 2
    rw [sq_abs] at hsq0 hsq1
    have hysq : ‖y‖ ^ 2 ≤ (2 * (2 + Real.sqrt B)) ^ 2 := by
      rw [hnorm_sq_fin2 y]
      nlinarith [Real.sqrt_nonneg B]
    rw [mem_closedBall_zero_iff]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hysq)
  have hsol_char : ∀ x y : EuclideanSpace ℝ (Fin 2),
      y ∈ lowerSolSet f x ↔ y 0 - x 0 ∈ Set.Icc (-1) 1 ∧ y 1 - x 1 ∈ Set.Icc (-1) 1 := by
    intro x y
    rw [mem_lowerSolSet_iff]
    have hfx_zero : f x x = 0 := by
      rw [hf_eq x x, sub_self, sub_self,
        (deadzonePenalty_eq_zero_iff 0).mpr ⟨by norm_num, by norm_num⟩, add_zero]
    have hfx_nn : ∀ y', 0 ≤ f x y' := fun y' ↦ by
      rw [hf_eq x y']
      exact add_nonneg (deadzonePenalty_nonneg _) (deadzonePenalty_nonneg _)
    constructor
    · intro hy
      have h0 : deadzonePenalty (y 0 - x 0) + deadzonePenalty (y 1 - x 1) = 0 := by
        rw [← hf_eq x y]
        exact le_antisymm ((hy x).trans_eq hfx_zero) (hfx_nn y)
      have hp0 : deadzonePenalty (y 0 - x 0) = 0 :=
        le_antisymm (by linarith [deadzonePenalty_nonneg (y 1 - x 1)]) (deadzonePenalty_nonneg _)
      have hp1 : deadzonePenalty (y 1 - x 1) = 0 :=
        le_antisymm (by linarith [deadzonePenalty_nonneg (y 0 - x 0)]) (deadzonePenalty_nonneg _)
      exact ⟨(deadzonePenalty_eq_zero_iff _).mp hp0, (deadzonePenalty_eq_zero_iff _).mp hp1⟩
    · rintro ⟨h0, h1⟩ y'
      have hy0 : f x y = 0 := by
        rw [hf_eq x y, (deadzonePenalty_eq_zero_iff _).mpr h0,
          (deadzonePenalty_eq_zero_iff _).mpr h1, add_zero]
      rw [hy0]
      exact hfx_nn y'
  have h0_sol : ∀ x ∈ X, (0 : EuclideanSpace ℝ (Fin 2)) ∈ lowerSolSet f x := by
    intro x hxX
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxX
    have hx0 : |x 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx_norm
    have hx1 : |x 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans hx_norm
    rw [hsol_char]
    simp only [PiLp.zero_apply, zero_sub, Set.mem_Icc]
    exact ⟨⟨by linarith [(abs_le.mp hx0).2], by linarith [(abs_le.mp hx0).1]⟩,
      ⟨by linarith [(abs_le.mp hx1).2], by linarith [(abs_le.mp hx1).1]⟩⟩
  have hSol_Y : ∀ x ∈ X, (simpleBilevelSolSet Y F f x).Nonempty := by
    intro x hx
    refine ⟨0, mem_simpleBilevelSolSet_iff.mpr ⟨?_, h0_sol x hx, fun y' _ _ ↦ ?_⟩⟩
    · exact Metric.mem_closedBall_self (by norm_num)
    · dsimp only [F]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      linarith [sq_nonneg ‖y'‖]
  have hSol_univ : ∀ x ∈ X, (simpleBilevelSolSet Set.univ F f x).Nonempty := by
    intro x hx
    refine ⟨0, mem_simpleBilevelSolSet_iff.mpr ⟨Set.mem_univ _, h0_sol x hx, fun y' _ _ ↦ ?_⟩⟩
    dsimp only [F]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    linarith [sq_nonneg ‖y'‖]
  have hnon_lls : ∀ x ∈ X, ¬ (lowerSolSet f x).Subsingleton := by
    intro x _ hsub
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hx_mem : x ∈ lowerSolSet f x := by
      rw [hsol_char]
      simp
    have hxe_mem : x + e₀ ∈ lowerSolSet f x := by
      rw [hsol_char]
      simp [e₀]
    have heq := hsub hx_mem hxe_mem
    have h01 : (x : EuclideanSpace ℝ (Fin 2)) 0 = (x + e₀) 0 := congr_arg (fun z ↦ z 0) heq
    simp [e₀] at h01
  have hβ_anti : Antitone β := by
    intro i j hij
    dsimp only [β]
    have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hdiv : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 / (2 * ((i : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hβ_mem : ∀ k, β k ∈ Set.Icc (1 / 2) 1 := by
    intro k
    dsimp only [β]
    rw [Set.mem_Icc]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpos : (0 : ℝ) ≤ 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have hle : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hβ_diff : ∀ k ≥ 1, |β k - β (k - 1)| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k hk
    have hk_sub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiff_eq : β k - β (k - 1) = -(1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) := by
      dsimp only [β]
      rw [hk_sub]
      field_simp [hk_pos.ne']
      ring
    rw [hdiff_eq, abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hX_comp : IsCompact X := isCompact_closedBall 0 1
  have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hY_comp : IsCompact Y := isCompact_closedBall 0 4
  have hY_conv : Convex ℝ Y := convex_closedBall 0 4
  have hy₀_Y : y₀ ∈ Y := Metric.mem_closedBall_self (by norm_num)
  have hconv_Y := thm_convergence (s_l := 1 / 4) (s_u := 1 / 4) (μ := 1 / 2) (β_min := 1 / 2)
    (c_β := 1) (α := α) hA1 hX_comp hY_comp hY_conv hy₀_Y hSol_Y
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    (fun _ ↦ rfl) (by norm_num) hβ_mem hβ_diff
  have hconv_univ := thm6 (s := 1 / 4) (μ := 1 / 2) (β_min := 1 / 2) (c_β := 1) (α := α)
    y₀ hA1 hlb hX_comp hSol_univ
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    (fun _ ↦ rfl) (by norm_num) hβ_mem hβ_anti hβ_diff
  exact ⟨hA1, hlb, hX_comp, hX_ne, hY_comp, hY_conv, hy₀_Y, hSol_Y, hSol_univ, hnon_lls,
    hβ_anti, hβ_mem, hβ_diff, hconv_Y, hconv_univ⟩

/-- Concrete coupled two-dimensional bi-level optimization problem on `EuclideanSpace ℝ (Fin 2)`
(`F(x, y) = 1/2 ‖x‖^2 + 1/2 ‖y‖^2`, `f(x, y) = 1/2 ‖y - x‖^2`, `X = closedBall 0 1`,
`U = Set.univ`) with nontrivial best-response mapping `y*(x) = x` (`fderiv ℝ (lowerSolPt f) x = id`)
simultaneously satisfying all hypotheses and conclusions of `prop1`, `prop1_within`,
`thm_stationary`, and `thm_stationary_within`. -/
theorem bda_stationarity_joint_nonvacuity :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let X : Set E2 := Metric.closedBall 0 1
    let F : E2 → E2 → ℝ := fun x y ↦ ‖x‖ ^ 2 / 2 + ‖y‖ ^ 2 / 2
    let f : E2 → E2 → ℝ := fun x y ↦ ‖y - x‖ ^ 2 / 2
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let β : ℕ → ℝ := fun k ↦ 1 / 2 + 1 / (2 * ((k : ℝ) + 1))
    let ySeq := bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2) α β 0
    Assumption1 X F f 1 1 0 ∧ Assumption2 X F f 1 ∧
    UniqueDiffOn ℝ X ∧ IsUniformlyLevelBounded X f ∧ IsCompact X ∧ X.Nonempty ∧
    (∀ x : E2, StrongConvexOn Set.univ 1 (f x)) ∧
    (∀ x : E2, lowerSolPt f x = x) ∧
    (∀ x : E2, fderiv ℝ (lowerSolPt f) x = ContinuousLinearMap.id ℝ E2) ∧
    Tendsto (fun k ↦ sSup ((fun x ↦
      ‖gradient (approxVal F ySeq k) x - gradient (optimisticVal Set.univ F f) x‖) '' X))
      atTop (𝓝 0) ∧
    Tendsto (fun k ↦ sSup ((fun x ↦
      ‖gradientWithin (approxVal F ySeq k) X x -
        gradientWithin (optimisticVal Set.univ F f) X x‖) '' X))
      atTop (𝓝 0) ∧
    0 = gradient (optimisticVal Set.univ F f) 0 ∧
    0 = gradientWithin (optimisticVal Set.univ F f) X 0 := by
  intro E2 X F f α β ySeq
  have hX_comp : IsCompact X := isCompact_closedBall 0 1
  have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h0_int : (0 : E2) ∈ interior X :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  have hX_udiff : UniqueDiffOn ℝ X := uniqueDiffOn_convex (convex_closedBall 0 1) ⟨0, h0_int⟩
  have hF_c2 : ContDiff ℝ 2 (Function.uncurry F) :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst |>.div_const 2).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd |>.div_const 2)
  have hf_c2 : ContDiff ℝ 2 (Function.uncurry f) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_fst) |>.div_const 2
  have hsc_all : ∀ x : E2, StrongConvexOn Set.univ 1 (f x) := by
    intro x; rw [strongConvexOn_iff_convex]
    have heq : (fun y : E2 ↦ f x y - 1 / 2 * ‖y‖ ^ 2) = fun y ↦ ‖x‖ ^ 2 / 2 + ⟪-x, y⟫_ℝ := by
      ext y; dsimp [f]; rw [norm_sub_sq_real, inner_neg_left, real_inner_comm]; ring
    rw [heq]
    exact (convexOn_const _ convex_univ).add ((innerSL ℝ (-x)).toLinearMap.convexOn convex_univ)
  have hA2 : Assumption2 X F f 1 :=
    assumption2_iff.mpr ⟨zero_lt_one, hF_c2, hf_c2, fun x _ ↦ hsc_all x⟩
  have hF_sm : ∀ x : E2, TauCeti.HasLipschitzGrad 1 (F x) id := fun x ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun y ↦ ?_, fun u v ↦ by simp⟩
    have hc := (hasFDerivAt_const (‖x‖ ^ 2 / 2) y).add
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E2)).hasFDerivAt y)
    exact (hc.congr_fderiv (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hF_grad : ∀ x y : E2, gradient (F x) y = y := fun x y ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      (((hF_sm x).hasFDerivAt y).congr_fderiv (by ext v; simp))).gradient
  have hf_sm : ∀ x : E2, TauCeti.HasLipschitzGrad 1 (f x) (fun y ↦ y - x) := fun x ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun y ↦ ?_, fun u v ↦ by simp [sub_sub_sub_cancel_right]⟩
    have hc := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E2)).hasFDerivAt (y - x)).comp y
      ((hasFDerivAt_id y).sub (hasFDerivAt_const x y))
    exact (hc.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hf_grad : ∀ x y : E2, gradient (f x) y = y - x := fun x y ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      (((hf_sm x).hasFDerivAt y).congr_fderiv (by ext v; simp))).gradient
  have hA1 : Assumption1 X F f 1 1 0 := by
    rw [assumption1_iff]
    refine ⟨hF_c2.continuous.continuousOn,
      (contDiff_one_partialGrad_right hF_c2).continuous.continuousOn,
      hf_c2.continuous.continuousOn,
      (contDiff_one_partialGrad_right hf_c2).continuous.continuousOn,
      fun x _ ↦ by rw [funext (hF_grad x)]; exact hF_sm x,
      fun x _ ↦ (convexOn_const _ convex_univ).add
        (((hsc_all 0).convexOn fun r ↦ by dsimp; positivity).congr fun y _ ↦ by simp [f]),
      fun x _ y ↦ by dsimp [F]; positivity,
      fun x _ ↦ by rw [funext (hf_grad x)]; exact hf_sm x,
      fun x _ ↦ (hsc_all x).convexOn fun r ↦ by dsimp; positivity⟩
  have hlb : IsUniformlyLevelBounded X f := by
    rw [isUniformlyLevelBounded_iff]; intro lv; rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 + Real.sqrt (max (2 * lv) 0), ?_⟩
    rintro y ⟨x, hx, hxy⟩
    have hx1 : ‖x‖ ≤ 1 := by simpa [X] using hx
    have hyx : ‖y - x‖ ≤ Real.sqrt (max (2 * lv) 0) :=
      Real.le_sqrt_of_sq_le ((by dsimp [f] at hxy; linarith : ‖y - x‖ ^ 2 ≤ 2 * lv).trans
        (le_max_left _ _))
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
    linarith
  have hyStar_eq : ∀ x : E2, lowerSolPt f x = x := fun x ↦
    ((eq_lowerSolPt_iff_gradient_eq_zero zero_lt_one (hsc_all x)
      (fun y ↦ ((hf_sm x).hasFDerivAt y).differentiableAt)).mpr (by simp [hf_grad])).symm
  have hyStar_fderiv : ∀ x : E2, fderiv ℝ (lowerSolPt f) x = ContinuousLinearMap.id ℝ E2 :=
    fun x ↦ by rw [funext hyStar_eq]; exact (hasFDerivAt_id x).fderiv
  have hα_mem : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by dsimp [α]; positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
  have hα_anti : Antitone α := fun i j hij ↦
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hα_lim : Tendsto α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hβ_mem : ∀ k, β k ∈ Set.Icc (1 / 2 : ℝ) 1 := fun k ↦ by
    dsimp [β]
    have hpos : (0 : ℝ) ≤ 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have hle : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by linarith, by linarith⟩
  have hβ_anti : Antitone β := fun i j hij ↦ by
    dsimp [β]
    have hle := one_div_le_one_div_of_le (a := 2 * ((i : ℝ) + 1)) (b := 2 * ((j : ℝ) + 1))
      (by positivity) (by linarith [show (i : ℝ) ≤ j by exact_mod_cast hij])
    linarith
  have hp1 := (prop1 (s := 1 / 2) (μ := 1 / 2) hA1 hA2 isOpen_univ (subset_univ X)
    (fun x _ ↦ hsc_all x) hlb hX_comp (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    hα_mem hα_anti hα_lim (by norm_num) hβ_mem hβ_anti 0).2 hX_ne
  have hp1w := (prop1_within (s := 1 / 2) (μ := 1 / 2) hA1 hA2 hX_udiff hlb hX_comp
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hα_mem hα_anti hα_lim
    (by norm_num) hβ_mem hβ_anti 0).2 hX_ne
  have hySeq0 : ∀ k, ySeq k 0 = 0 := by
    intro k; induction k with
    | zero => exact bdaIter_zero Set.univ F f _ _ _ _ _ 0 0
    | succ k ih =>
      change bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2) α β 0 (k + 1) 0 = 0
      rw [bdaIter_univ_succ]
      have hk0 : bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2) α β 0 k 0 = 0 := ih
      rw [hk0, hF_grad 0 0, hf_grad 0 0]; simp
  have hgrad0 : ∀ k, gradient (approxVal F ySeq k) 0 = 0 := fun k ↦ by
    have hg := gradient_approxVal_bdaIter_univ hF_c2 hf_c2 (1 / 2) (1 / 2) α β 0 k 0
    have hx0 : gradient (fun x ↦ F x 0) 0 = 0 := by
      have hc := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E2)).hasFDerivAt 0).add
        (hasFDerivAt_const (‖(0 : E2)‖ ^ 2 / 2) (0 : E2))
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        ((hc.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl))).gradient
    have hk0 : bdaIter Set.univ F f (1 / 2) (1 / 2) (1 / 2) α β 0 k 0 = 0 := hySeq0 k
    rw [hg, hk0, hx0, hF_grad 0 0, map_zero, add_zero]
  have hgradw0 : ∀ k, gradientWithin (approxVal F ySeq k) X 0 = 0 := fun k ↦ by
    have happ_diff := (hasGradientAt_approxVal_bdaIter_univ hF_c2 hf_c2
      (1 / 2) (1 / 2) α β 0 k 0).differentiableAt
    have heq : gradientWithin (approxVal F ySeq k) X 0 = gradient (approxVal F ySeq k) 0 := by
      apply (InnerProductSpace.toDual ℝ E2).injective
      rw [toDual_gradientWithin, toDual_gradient,
        happ_diff.hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hX_udiff 0 (interior_subset h0_int)),
        happ_diff.hasFDerivAt.fderiv]
    rw [heq, hgrad0 k]
  have hcl0 : MapClusterPt (0 : E2) atTop (fun _ : ℕ ↦ (0 : E2)) :=
    tendsto_const_nhds.mapClusterPt
  have hst := (thm_stationary (s := 1 / 2) (μ := 1 / 2) hA1 hA2 isOpen_univ (subset_univ X)
    (fun x _ ↦ hsc_all x) hlb hX_comp (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    hα_mem hα_anti hα_lim (by norm_num) hβ_mem hβ_anti 0 (fun _ ↦ interior_subset h0_int)
    (fun k ↦ (hgrad0 k).symm) tendsto_const_nhds hcl0).2
  have hstw := (thm_stationary_within (s := 1 / 2) (μ := 1 / 2) hA1 hA2 hX_udiff hlb hX_comp
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hα_mem hα_anti hα_lim
    (by norm_num) hβ_mem hβ_anti 0 (fun _ ↦ interior_subset h0_int)
    (fun k ↦ (hgradw0 k).symm) tendsto_const_nhds hcl0).2.1
  exact ⟨hA1, hA2, hX_udiff, hlb, hX_comp, hX_ne, hsc_all, hyStar_eq, hyStar_fderiv,
    hp1, hp1w, hst, hstw⟩

end Papers.arxiv_2102_07976
