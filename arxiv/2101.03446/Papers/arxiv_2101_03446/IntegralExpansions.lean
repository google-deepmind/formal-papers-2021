module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.ShiftedODEMoments

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Integral Expansions and Calculus Helpers

Reusable iterated-integral linearity/polynomial helpers (`integral_sub_one_smul` and higher-order
variants) together with the Section 3 / Appendix C–D integral expansions:

* `arcV_sub_uldV_integral_expansion` (`thm:v_integral_expansion`, repaired `-γ²`, `-γ u` signs).
* `grad_arcX_sub_uldX_integral_expansion` (`thm:fx_integral_expansion`, repaired `∇²f(\wx_s)`).
* `grad_curve_third_order_expansion`, `grad_uldX_expansion`, `grad_arcX_expansion`
  (`thm:fx_expansion`).
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2101_03446

section CalculusHelpers

private lemma hasDerivAt_sub_pow_shift (s : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ (x - s) ^ n) ((n : ℝ) * (r - s) ^ (n - 1)) r := by
  simpa using HasDerivAt.fun_pow (HasDerivAt.sub_const s (hasDerivAt_id r)) n

lemma integral_sub_const_one (a b : ℝ) :
    ∫ r in a..b, (r - a) = (1 / 2 : ℝ) * (b - a) ^ 2 := by
  have hd : ∀ r ∈ uIcc a b,
      HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (x - a) ^ 2) (r - a) r := fun r _ ↦ by
    convert HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_sub_pow_shift a 2 r) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable a b)]
  ring

lemma integral_sub_const_two (a b : ℝ) :
    ∫ r in a..b, (r - a) ^ 2 = (1 / 3 : ℝ) * (b - a) ^ 3 := by
  have hd : ∀ r ∈ uIcc a b,
      HasDerivAt (fun x ↦ (1 / 3 : ℝ) * (x - a) ^ 3) ((r - a) ^ 2) r := fun r _ ↦ by
    convert HasDerivAt.const_mul (1 / 3 : ℝ) (hasDerivAt_sub_pow_shift a 3 r) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b)]
  ring

lemma integral_sub_const_three (a b : ℝ) :
    ∫ r in a..b, (r - a) ^ 3 = (1 / 4 : ℝ) * (b - a) ^ 4 := by
  have hd : ∀ r ∈ uIcc a b,
      HasDerivAt (fun x ↦ (1 / 4 : ℝ) * (x - a) ^ 4) ((r - a) ^ 3) r := fun r _ ↦ by
    convert HasDerivAt.const_mul (1 / 4 : ℝ) (hasDerivAt_sub_pow_shift a 4 r) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 3).intervalIntegrable a b)]
  ring

lemma integral_sub_one_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : ℝ) (c : E) :
    ∫ r in a..b, (r - a) • c = ((1 / 2 : ℝ) * (b - a) ^ 2) • c := by
  rw [intervalIntegral.integral_smul_const, integral_sub_const_one]

lemma integral_sub_two_half_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : ℝ) (c : E) :
    ∫ r in a..b, ((1 / 2 : ℝ) * (r - a) ^ 2) • c = ((1 / 6 : ℝ) * (b - a) ^ 3) • c := by
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_sub_const_two]
  congr 1; ring

lemma integral_sub_three_sixth_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : ℝ) (c : E) :
    ∫ r in a..b, ((1 / 6 : ℝ) * (r - a) ^ 3) • c = ((1 / 24 : ℝ) * (b - a) ^ 4) • c := by
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_sub_const_three]
  congr 1; ring

lemma continuous_iterated_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) (s : ℝ) :
    Continuous fun r ↦ ∫ x in s..r, g x :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).continuousAt

lemma continuous_iterated_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) (s : ℝ) :
    Continuous fun r₁ ↦ ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, g r₃ :=
  continuous_iterated_one (continuous_iterated_one hg s) s

lemma continuous_iterated_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) (s : ℝ) :
    Continuous fun r₁ ↦ ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, g r₄ :=
  continuous_iterated_one (continuous_iterated_two hg s) s

lemma iterated2_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (c : E) :
    ∫ r₁ in a..b, ∫ _r₂ in a..r₁, c = ((1 / 2 : ℝ) * (b - a) ^ 2) • c := by
  have h1 : ∀ r₁, (∫ _r₂ in a..r₁, c) = (r₁ - a) • c :=
    fun _ ↦ intervalIntegral.integral_const c
  simp_rw [h1]
  exact integral_sub_one_smul a b c

lemma iterated3_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (c : E) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ _r₃ in a..r₂, c = ((1 / 6 : ℝ) * (b - a) ^ 3) • c := by
  simp_rw [iterated2_const]
  exact integral_sub_two_half_smul a b c

lemma iterated4_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (c : E) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ _r₄ in a..r₃, c =
      ((1 / 24 : ℝ) * (b - a) ^ 4) • c := by
  simp_rw [iterated3_const]
  exact integral_sub_three_sixth_smul a b c

lemma iterated2_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g₁ g₂ : ℝ → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, (g₁ r₂ + g₂ r₂) =
      (∫ r₁ in a..b, ∫ r₂ in a..r₁, g₁ r₂) + ∫ r₁ in a..b, ∫ r₂ in a..r₁, g₂ r₂ := by
  have h_in : ∀ r₁, ∫ r₂ in a..r₁, (g₁ r₂ + g₂ r₂) =
      (∫ r₂ in a..r₁, g₁ r₂) + ∫ r₂ in a..r₁, g₂ r₂ := fun r₁ ↦
    intervalIntegral.integral_add (hg₁.intervalIntegrable a r₁) (hg₂.intervalIntegrable a r₁)
  simp_rw [h_in]
  exact intervalIntegral.integral_add
    ((continuous_iterated_one hg₁ a).intervalIntegrable a b)
    ((continuous_iterated_one hg₂ a).intervalIntegrable a b)

lemma iterated2_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g₁ g₂ : ℝ → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, (g₁ r₂ - g₂ r₂) =
      (∫ r₁ in a..b, ∫ r₂ in a..r₁, g₁ r₂) - ∫ r₁ in a..b, ∫ r₂ in a..r₁, g₂ r₂ := by
  have h_in : ∀ r₁, ∫ r₂ in a..r₁, (g₁ r₂ - g₂ r₂) =
      (∫ r₂ in a..r₁, g₁ r₂) - ∫ r₂ in a..r₁, g₂ r₂ := fun r₁ ↦
    intervalIntegral.integral_sub (hg₁.intervalIntegrable a r₁) (hg₂.intervalIntegrable a r₁)
  simp_rw [h_in]
  exact intervalIntegral.integral_sub
    ((continuous_iterated_one hg₁ a).intervalIntegrable a b)
    ((continuous_iterated_one hg₂ a).intervalIntegrable a b)

lemma iterated2_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : ℝ → E) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, c • g r₂ =
      c • ∫ r₁ in a..b, ∫ r₂ in a..r₁, g r₂ := by
  simp_rw [intervalIntegral.integral_smul]

lemma iterated3_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g₁ g₂ : ℝ → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, (g₁ r₃ + g₂ r₃) =
      (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₁ r₃) +
        ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₂ r₃ := by
  have h_in : ∀ r₁, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, (g₁ r₃ + g₂ r₃) =
      (∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₁ r₃) +
        ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₂ r₃ := fun r₁ ↦ iterated2_add hg₁ hg₂ a r₁
  simp_rw [h_in]
  exact intervalIntegral.integral_add
    ((continuous_iterated_two hg₁ a).intervalIntegrable a b)
    ((continuous_iterated_two hg₂ a).intervalIntegrable a b)

lemma iterated3_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g₁ g₂ : ℝ → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, (g₁ r₃ - g₂ r₃) =
      (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₁ r₃) -
        ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₂ r₃ := by
  have h_in : ∀ r₁, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, (g₁ r₃ - g₂ r₃) =
      (∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₁ r₃) -
        ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g₂ r₃ := fun r₁ ↦ iterated2_sub hg₁ hg₂ a r₁
  simp_rw [h_in]
  exact intervalIntegral.integral_sub
    ((continuous_iterated_two hg₁ a).intervalIntegrable a b)
    ((continuous_iterated_two hg₂ a).intervalIntegrable a b)

lemma iterated3_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : ℝ → E) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, c • g r₃ =
      c • ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, g r₃ := by
  simp_rw [intervalIntegral.integral_smul]

lemma iterated4_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g₁ g₂ : ℝ → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, (g₁ r₄ + g₂ r₄) =
      (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₁ r₄) +
        ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₂ r₄ := by
  have h_in : ∀ r₁, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, (g₁ r₄ + g₂ r₄) =
      (∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₁ r₄) +
        ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₂ r₄ := fun r₁ ↦
    iterated3_add hg₁ hg₂ a r₁
  simp_rw [h_in]
  exact intervalIntegral.integral_add
    ((continuous_iterated_three hg₁ a).intervalIntegrable a b)
    ((continuous_iterated_three hg₂ a).intervalIntegrable a b)

lemma iterated4_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g₁ g₂ : ℝ → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, (g₁ r₄ - g₂ r₄) =
      (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₁ r₄) -
        ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₂ r₄ := by
  have h_in : ∀ r₁, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, (g₁ r₄ - g₂ r₄) =
      (∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₁ r₄) -
        ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g₂ r₄ := fun r₁ ↦
    iterated3_sub hg₁ hg₂ a r₁
  simp_rw [h_in]
  exact intervalIntegral.integral_sub
    ((continuous_iterated_three hg₁ a).intervalIntegrable a b)
    ((continuous_iterated_three hg₂ a).intervalIntegrable a b)

lemma iterated4_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : ℝ → E) (a b : ℝ) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, c • g r₄ =
      c • ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, g r₄ := by
  simp_rw [intervalIntegral.integral_smul]

lemma clm_integral_iterated2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) (s t : ℝ) :
    L (∫ r₁ in s..t, ∫ r₂ in s..r₁, g r₂) =
      ∫ r₁ in s..t, ∫ r₂ in s..r₁, L (g r₂) := by
  rw [← L.intervalIntegral_comp_comm ((continuous_iterated_one hg s).intervalIntegrable s t)]
  exact intervalIntegral.integral_congr fun r₁ _ ↦
    (L.intervalIntegral_comp_comm (hg.intervalIntegrable s r₁)).symm

lemma clm_integral_iterated3 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) (s t : ℝ) :
    L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, g r₃) =
      ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, L (g r₃) := by
  rw [← L.intervalIntegral_comp_comm ((continuous_iterated_two hg s).intervalIntegrable s t)]
  exact intervalIntegral.integral_congr fun r₁ _ ↦ clm_integral_iterated2 L hg s r₁

lemma clm_integral_iterated4 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) (s t : ℝ) :
    L (∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, g r₄) =
      ∫ r₁ in s..t, ∫ r₂ in s..r₁, ∫ r₃ in s..r₂, ∫ r₄ in s..r₃, L (g r₄) := by
  rw [← L.intervalIntegral_comp_comm ((continuous_iterated_three hg s).intervalIntegrable s t)]
  exact intervalIntegral.integral_congr fun r₁ _ ↦ clm_integral_iterated3 L hg s r₁

lemma hasDerivAt_grad_curve {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {y y' : ℝ → Euc d} (hy : ∀ r, HasDerivAt y (y' r) r) (r : ℝ) :
    HasDerivAt (fun t ↦ gradient f (y t)) (hessianOperator f (y r) (y' r)) r :=
  (hf.hasFDerivAt_hessian (y r)).comp_hasDerivAt r (hy r)

lemma grad_curve_sub_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) {y y' : ℝ → Euc d}
    (hy : ∀ r, HasDerivAt y (y' r) r) (hy' : Continuous y') (a b : ℝ) :
    gradient f (y b) - gradient f (y a) =
      ∫ r in a..b, hessianOperator f (y r) (y' r) := by
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun r ↦ (hy r).continuousAt
  have hcont : Continuous fun r ↦ hessianOperator f (y r) (y' r) :=
    (hf.continuous_hessianOperator.comp hy_cont).clm_apply hy'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_grad_curve hf hy r) (hcont.intervalIntegrable a b)).symm

lemma contDiff_hessianOperator_of_three {d : ℕ} {f : Euc d → ℝ}
    (hf3 : ContDiff ℝ 3 f) : ContDiff ℝ 1 (hessianOperator f) :=
  (hf3.gradient_right (m := 2) (by norm_num)).fderiv_right (by norm_num)

lemma hasFDerivAt_thirdDeriv_of_three {d : ℕ} {f : Euc d → ℝ}
    (hf3 : ContDiff ℝ 3 f) (x : Euc d) :
    HasFDerivAt (hessianOperator f) (thirdDerivMap f x) x :=
  ((contDiff_hessianOperator_of_three hf3).differentiable (by norm_num) x).hasFDerivAt

lemma continuous_thirdDerivMap_of_three {d : ℕ} {f : Euc d → ℝ}
    (hf3 : ContDiff ℝ 3 f) : Continuous (thirdDerivMap f) :=
  ((contDiff_hessianOperator_of_three hf3).continuous_fderiv (by norm_num)).congr fun _ ↦ rfl

lemma hasDerivAt_hessian_curve {d : ℕ} {f : Euc d → ℝ} (hf3 : ContDiff ℝ 3 f)
    {y y' : ℝ → Euc d} (hy : ∀ r, HasDerivAt y (y' r) r) (r : ℝ) :
    HasDerivAt (fun t ↦ hessianOperator f (y t)) (thirdDerivMap f (y r) (y' r)) r :=
  (hasFDerivAt_thirdDeriv_of_three hf3 (y r)).comp_hasDerivAt r (hy r)

lemma hessian_curve_sub_eq_integral {d : ℕ} {f : Euc d → ℝ} (hf3 : ContDiff ℝ 3 f)
    {y y' : ℝ → Euc d} (hy : ∀ r, HasDerivAt y (y' r) r) (hy' : Continuous y') (a b : ℝ) :
    hessianOperator f (y b) - hessianOperator f (y a) =
      ∫ r in a..b, thirdDerivMap f (y r) (y' r) := by
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun r ↦ (hy r).continuousAt
  have hcont : Continuous fun r ↦ thirdDerivMap f (y r) (y' r) :=
    ((continuous_thirdDerivMap_of_three hf3).comp hy_cont).clm_apply hy'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_hessian_curve hf3 hy r) (hcont.intervalIntegrable a b)).symm

end CalculusHelpers

section BridgeIntegralHelpers

private lemma linear_ramp_single_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : ℝ) {h : ℝ} (hne : h ≠ 0) (c : E) :
    ∫ r in a..b, ((r - a) / h) • c = ((b - a) ^ 2 / (2 * h)) • c := by
  have hpt : (fun r ↦ ((r - a) / h) • c) = fun r ↦ (h⁻¹ * (r - a)) • c := by
    funext r; rw [div_eq_inv_mul]
  rw [hpt, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_sub_const_one]
  congr 1; field_simp [hne]

private lemma bridge_single_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hW : Continuous W) :
    ∫ r in a..b, (brownianBridgePiecewise W a b r - brownianBridgePiecewise W a b a) =
      (b - a) • brownianH W a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsub : (fun r ↦ brownianBridgePiecewise W a b r - brownianBridgePiecewise W a b a) =
      fun r ↦ (W r - W a) - ((r - a) / (b - a)) • (W b - W a) := by
    funext r
    simp only [brownianBridgePiecewise_def, sub_self, zero_div, zero_smul, add_zero, sub_zero]
    abel
  have hc1 : Continuous fun r ↦ W r - W a := hW.sub continuous_const
  have hc2 : Continuous fun r ↦ ((r - a) / (b - a)) • (W b - W a) :=
    ((continuous_id.sub continuous_const).div_const (b - a)).smul continuous_const
  rw [hsub, intervalIntegral.integral_sub (hc1.intervalIntegrable a b)
      (hc2.intervalIntegrable a b),
    linear_ramp_single_integral a b hne (W b - W a)]
  have hM : ∫ r in a..b, (W r - W a) = brownianM W a b := rfl
  rw [hM, brownianM_eq hab hW.continuousOn]
  have hcof : (b - a) ^ 2 / (2 * (b - a)) = (1 / 2 : ℝ) * (b - a) := by
    field_simp [hne]
  rw [hcof]
  abel

private lemma bridge_double_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hW : Continuous W) :
    ∫ r₁ in a..b, ∫ r₂ in a..r₁,
        (brownianBridgePiecewise W a b r₂ - brownianBridgePiecewise W a b a) =
      ((1 / 2 : ℝ) * (b - a) ^ 2) • brownianH W a b + (b - a) ^ 2 • brownianK W a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsub : (fun r ↦ brownianBridgePiecewise W a b r - brownianBridgePiecewise W a b a) =
      fun r ↦ (W r - W a) - ((r - a) / (b - a)) • (W b - W a) := by
    funext r
    simp only [brownianBridgePiecewise_def, sub_self, zero_div, zero_smul, add_zero, sub_zero]
    abel
  have hc1 : Continuous fun r ↦ W r - W a := hW.sub continuous_const
  have hc2 : Continuous fun r ↦ ((r - a) / (b - a)) • (W b - W a) :=
    ((continuous_id.sub continuous_const).div_const (b - a)).smul continuous_const
  rw [hsub, iterated2_sub hc1 hc2 a b]
  have hlin2 : ∫ r₁ in a..b, ∫ r₂ in a..r₁, ((r₂ - a) / (b - a)) • (W b - W a) =
      ((1 / 6 : ℝ) * (b - a) ^ 2) • (W b - W a) := by
    simp_rw [linear_ramp_single_integral a _ hne (W b - W a)]
    have hpt : (fun r₁ ↦ ((r₁ - a) ^ 2 / (2 * (b - a))) • (W b - W a)) =
        fun r₁ ↦ ((2 * (b - a))⁻¹ * (r₁ - a) ^ 2) • (W b - W a) := by
      funext r₁; rw [div_eq_inv_mul]
    rw [hpt, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_sub_const_two]
    congr 1; field_simp [hne]; norm_num
  rw [hlin2, iteratedIntegral_brownian_eq hab hW.continuousOn]
  abel

end BridgeIntegralHelpers

section IntegralExpansions

/-- **Theorem (`thm:v_integral_expansion`, Appendix C, repaired signs on triple integrals)**:
On `[t_n, t_{n+1}]`,
`∫_{t_n}^{t_{n+1}} (\wv_t - v_t) dt + σ h_n (H_n + 6 K_n) =`
`-γ² ∫∫∫ (v_r - \wv_r) + u ∫∫ (∇f(x_s) - ∇f(\wx_s)) + (1/6) γ² σ h_n³ (H_n + 6 K_n)`
`- γ u ∫∫∫ (∇f(x_r) - ∇f(\wx_r))`.
(In `.tex` L1297–1298, the `-γ²` and `-γ u` coefficients were misprinted with `+` signs.) -/
theorem arcV_sub_uldV_integral_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) :
    (∫ r in (t n)..(t (n + 1)), (arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r)) +
        (sigmaVal γ u * stepSize t n) •
          (brownianH W (t n) (t (n + 1)) + (6 : ℝ) • brownianK W (t n) (t (n + 1))) =
      (-γ ^ 2) • (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
          (uldV γ u f W z₀ r₃ - arcV hf γ u t W z₀ n r₃)) +
        u • (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
          (gradient f (uldX γ u f W z₀ r₂) - gradient f (arcX hf γ u t W z₀ n r₂))) +
        ((1 / 6 : ℝ) * γ ^ 2 * sigmaVal γ u * stepSize t n ^ 3) •
          (brownianH W (t n) (t (n + 1)) + (6 : ℝ) • brownianK W (t n) (t (n + 1))) -
        (γ * u) • (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁, ∫ r₃ in (t n)..r₂,
          (gradient f (uldX γ u f W z₀ r₃) - gradient f (arcX hf γ u t W z₀ n r₃))) := by
  let a := t n
  let b := t (n + 1)
  let h := stepSize t n
  let σ := sigmaVal γ u
  let H_n := brownianH W a b
  let K_n := brownianK W a b
  let B : ℝ → Euc d := fun r ↦ brownianBridgePiecewise W a b r - brownianBridgePiecewise W a b a
  let Iv : ℝ → Euc d := fun r ↦ ∫ s in a..r, (uldV γ u f W z₀ s - arcV hf γ u t W z₀ n s)
  let Ig : ℝ → Euc d := fun r ↦
    ∫ s in a..r, (gradient f (uldX γ u f W z₀ s) - gradient f (arcX hf γ u t W z₀ n s))
  have hab : a ≤ b := ht.le_succ n
  have hne : h ≠ 0 := (ht.stepSize_pos n).ne'
  have hv_c : Continuous (uldV γ u f W z₀) := continuous_uldV hf γ u hW z₀
  have hwv_c : Continuous (arcV hf γ u t W z₀ n) := continuous_arcV hf γ u t W z₀ n
  have hdv_c : Continuous fun r ↦ uldV γ u f W z₀ r - arcV hf γ u t W z₀ n r := hv_c.sub hwv_c
  have hdg_c : Continuous fun r ↦
      gradient f (uldX γ u f W z₀ r) - gradient f (arcX hf γ u t W z₀ n r) :=
    (hf.lipschitzWith_gradient.continuous.comp (continuous_uldX hf γ u hW z₀)).sub
      (hf.lipschitzWith_gradient.continuous.comp (continuous_arcX hf γ u t W z₀ n))
  have hIv_c : Continuous Iv := continuous_iterated_one hdv_c a
  have hIg_c : Continuous Ig := continuous_iterated_one hdg_c a
  have hB_c : Continuous B := by
    have hpt : B = fun r ↦ (W r - W a) - ((r - a) / h) • (W b - W a) := by
      ext r
      simp only [B, brownianBridgePiecewise_def, h, stepSize_def, a, b, sub_self, zero_div,
        zero_smul, add_zero, sub_zero]
      abel
    rw [hpt]
    exact (hW.sub continuous_const).sub
      (((continuous_id.sub continuous_const).div_const h).smul continuous_const)
  have hH_c : Continuous fun r ↦ (γ * σ * (r - a)) • (H_n + (6 : ℝ) • K_n) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)
  have hK_c : Continuous fun r ↦ ((12 : ℝ) * σ * ((r - a) / h)) • K_n :=
    (((continuous_id.sub continuous_const).div_const h).const_smul (12 * σ)).smul
      continuous_const
  have hB1 : ∫ r in a..b, B r = h • H_n := bridge_single_integral hab hW
  have hB2 : ∫ r₁ in a..b, ∫ r₂ in a..r₁, B r₂ =
      ((1 / 2 : ℝ) * h ^ 2) • H_n + h ^ 2 • K_n := bridge_double_integral hab hW
  have hH1 : ∫ r in a..b, (γ * σ * (r - a)) • (H_n + (6 : ℝ) • K_n) =
      ((1 / 2 : ℝ) * γ * σ * h ^ 2) • (H_n + (6 : ℝ) • K_n) := by
    have hpt : (fun r ↦ (γ * σ * (r - a)) • (H_n + (6 : ℝ) • K_n)) =
        fun r ↦ (γ * σ) • ((r - a) • (H_n + (6 : ℝ) • K_n)) := by
      funext r; rw [smul_smul]
    rw [hpt, intervalIntegral.integral_smul, integral_sub_one_smul, smul_smul]
    congr 1; rw [show b - a = h by rfl]; ring
  have hK1 : ∫ r in a..b, ((12 : ℝ) * σ * ((r - a) / h)) • K_n = ((6 : ℝ) * σ * h) • K_n := by
    have hpt : (fun r ↦ ((12 : ℝ) * σ * ((r - a) / h)) • K_n) =
        fun r ↦ (12 * σ) • (((r - a) / h) • K_n) := by
      funext r; rw [smul_smul]
    rw [hpt, intervalIntegral.integral_smul, linear_ramp_single_integral a b hne K_n, smul_smul]
    congr 1; rw [show b - a = h by rfl]; field_simp [hne]; ring
  have hK2 : ∫ r₁ in a..b, ∫ r₂ in a..r₁, ((12 : ℝ) * σ * ((r₂ - a) / h)) • K_n =
      ((2 : ℝ) * σ * h ^ 2) • K_n := by
    have hpt : (fun r₂ ↦ ((12 : ℝ) * σ * ((r₂ - a) / h)) • K_n) =
        fun r₂ ↦ (12 * σ) • (((r₂ - a) / h) • K_n) := by funext r₂; rw [smul_smul]
    rw [hpt, iterated2_smul]
    have hin : ∀ r₁, ∫ r₂ in a..r₁, ((r₂ - a) / h) • K_n = ((r₁ - a) ^ 2 / (2 * h)) • K_n :=
      fun r₁ ↦ linear_ramp_single_integral a r₁ hne K_n
    simp_rw [hin]
    have hpt2 : (fun r₁ ↦ ((r₁ - a) ^ 2 / (2 * h)) • K_n) =
        fun r₁ ↦ (1 / h) • (((1 / 2 : ℝ) * (r₁ - a) ^ 2) • K_n) := by
      funext r₁; rw [smul_smul]; congr 1; ring
    rw [hpt2, intervalIntegral.integral_smul, integral_sub_two_half_smul, smul_smul, smul_smul]
    congr 1
    change 12 * σ * (1 / h) * ((1 / 6 : ℝ) * (b - a) ^ 3) = (2 : ℝ) * σ * h ^ 2
    rw [show b - a = h by rfl]; field_simp [hne]; ring
  have hH2 : ∫ r₁ in a..b, ∫ r₂ in a..r₁, (γ * σ * (r₂ - a)) • (H_n + (6 : ℝ) • K_n) =
      ((1 / 6 : ℝ) * γ * σ * h ^ 3) • (H_n + (6 : ℝ) • K_n) := by
    have hpt : (fun r₂ ↦ (γ * σ * (r₂ - a)) • (H_n + (6 : ℝ) • K_n)) =
        fun r₂ ↦ (γ * σ) • ((r₂ - a) • (H_n + (6 : ℝ) • K_n)) := by funext r₂; rw [smul_smul]
    rw [hpt, iterated2_smul]
    simp_rw [integral_sub_one_smul]
    rw [integral_sub_two_half_smul, smul_smul]
    congr 1; rw [show b - a = h by rfl]; ring
  have h_step1 : ∫ r in a..b, (arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r) =
      γ • (∫ r in a..b, Iv r) + u • (∫ r in a..b, Ig r) -
        (σ * h) • (H_n + (6 : ℝ) • K_n) -
        ((1 / 2 : ℝ) * γ * σ * h ^ 2) • (H_n + (6 : ℝ) • K_n) := by
    have hcongr : ∀ r ∈ uIcc a b, arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r =
        γ • Iv r + u • Ig r - σ • B r -
          (γ * σ * (r - a)) • (H_n + (6 : ℝ) • K_n) -
          ((12 : ℝ) * σ * ((r - a) / h)) • K_n := by
      intro r hr
      rw [uIcc_of_le hab] at hr
      exact arcV_sub_uldV_eq_integral hf γ u ht hW z₀ n hr
    rw [intervalIntegral.integral_congr hcongr]
    have hi_v : IntervalIntegrable (fun r ↦ γ • Iv r) volume a b :=
      (hIv_c.const_smul γ).intervalIntegrable a b
    have hi_g : IntervalIntegrable (fun r ↦ u • Ig r) volume a b :=
      (hIg_c.const_smul u).intervalIntegrable a b
    have hi_B : IntervalIntegrable (fun r ↦ σ • B r) volume a b :=
      (hB_c.const_smul σ).intervalIntegrable a b
    have hi_H : IntervalIntegrable (fun r ↦ (γ * σ * (r - a)) • (H_n + (6 : ℝ) • K_n)) volume a b :=
      hH_c.intervalIntegrable a b
    have hi_K : IntervalIntegrable (fun r ↦ ((12 : ℝ) * σ * ((r - a) / h)) • K_n) volume a b :=
      hK_c.intervalIntegrable a b
    rw [intervalIntegral.integral_sub (((hi_v.add hi_g).sub hi_B).sub hi_H) hi_K,
      intervalIntegral.integral_sub ((hi_v.add hi_g).sub hi_B) hi_H,
      intervalIntegral.integral_sub (hi_v.add hi_g) hi_B,
      intervalIntegral.integral_add hi_v hi_g,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, hB1, hH1, hK1, smul_smul, smul_add]
    module
  have h_sub_ident : ∀ r₁ ∈ Icc a b,
      (uldV γ u f W z₀ r₁ - arcV hf γ u t W z₀ n r₁) - σ • B r₁ -
          ((12 : ℝ) * σ * ((r₁ - a) / h)) • K_n =
        -γ • Iv r₁ - u • Ig r₁ + (γ * σ * (r₁ - a)) • (H_n + (6 : ℝ) • K_n) := by
    intro r₁ hr₁
    have hexp := arcV_sub_uldV_eq_integral hf γ u ht hW z₀ n hr₁
    dsimp only [Iv, Ig, B, a, b, h, σ, H_n, K_n]
    have hneg : uldV γ u f W z₀ r₁ - arcV hf γ u t W z₀ n r₁ =
        -(arcV hf γ u t W z₀ n r₁ - uldV γ u f W z₀ r₁) := by abel
    rw [hneg, hexp]
    module
  have h_dbl : ∫ r₁ in a..b, ∫ r₂ in a..r₁,
        (-γ • Iv r₂ - u • Ig r₂ + (γ * σ * (r₂ - a)) • (H_n + (6 : ℝ) • K_n)) =
      (∫ r₁ in a..b, ∫ r₂ in a..r₁,
        ((uldV γ u f W z₀ r₂ - arcV hf γ u t W z₀ n r₂) - σ • B r₂ -
          ((12 : ℝ) * σ * ((r₂ - a) / h)) • K_n)) := by
    refine intervalIntegral.integral_congr fun r₁ hr₁ ↦ ?_
    rw [uIcc_of_le hab] at hr₁
    refine intervalIntegral.integral_congr fun r₂ hr₂ ↦ ?_
    rw [uIcc_of_le hr₁.1] at hr₂
    exact (h_sub_ident r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩).symm
  have h_lhs_dbl : ∫ r₁ in a..b, ∫ r₂ in a..r₁,
        (-γ • Iv r₂ - u • Ig r₂ + (γ * σ * (r₂ - a)) • (H_n + (6 : ℝ) • K_n)) =
      -γ • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Iv r₂) - u • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Ig r₂) +
        ((1 / 6 : ℝ) * γ * σ * h ^ 3) • (H_n + (6 : ℝ) • K_n) := by
    have hg1 : Continuous fun r₂ ↦ -γ • Iv r₂ - u • Ig r₂ :=
      (hIv_c.const_smul (-γ)).sub (hIg_c.const_smul u)
    have h1 := iterated2_add hg1 hH_c a b
    have h2 := iterated2_sub (g₁ := fun r₂ ↦ -γ • Iv r₂) (g₂ := fun r₂ ↦ u • Ig r₂)
      (hIv_c.const_smul (-γ)) (hIg_c.const_smul u) a b
    rw [h1, h2, iterated2_smul (-γ), iterated2_smul u, hH2]
  have h_rhs_dbl : ∫ r₁ in a..b, ∫ r₂ in a..r₁,
        ((uldV γ u f W z₀ r₂ - arcV hf γ u t W z₀ n r₂) - σ • B r₂ -
          ((12 : ℝ) * σ * ((r₂ - a) / h)) • K_n) =
      (∫ r₁ in a..b, Iv r₁) - σ • (((1 / 2 : ℝ) * h ^ 2) • H_n + h ^ 2 • K_n) -
        ((2 : ℝ) * σ * h ^ 2) • K_n := by
    have hdvB : Continuous fun r₂ ↦
        (uldV γ u f W z₀ r₂ - arcV hf γ u t W z₀ n r₂) - σ • B r₂ :=
      hdv_c.sub (hB_c.const_smul σ)
    have h1 := iterated2_sub hdvB hK_c a b
    have h2 := iterated2_sub
      (g₁ := fun r₂ ↦ uldV γ u f W z₀ r₂ - arcV hf γ u t W z₀ n r₂)
      (g₂ := fun r₂ ↦ σ • B r₂) hdv_c (hB_c.const_smul σ) a b
    rw [h1, h2, iterated2_smul σ B a b, hB2, hK2]
  have h_match : γ • (∫ r₁ in a..b, Iv r₁) -
      ((1 / 2 : ℝ) * γ * σ * h ^ 2) • (H_n + (6 : ℝ) • K_n) =
      (-γ ^ 2) • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Iv r₂) -
        (γ * u) • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Ig r₂) +
        ((1 / 6 : ℝ) * γ ^ 2 * σ * h ^ 3) • (H_n + (6 : ℝ) • K_n) := by
    have heq := h_lhs_dbl.symm.trans (h_dbl.trans h_rhs_dbl)
    have hIv_eq : ∫ r₁ in a..b, Iv r₁ =
        -γ • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Iv r₂) -
          u • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Ig r₂) +
          ((1 / 6 : ℝ) * γ * σ * h ^ 3) • (H_n + (6 : ℝ) • K_n) +
          σ • (((1 / 2 : ℝ) * h ^ 2) • H_n + h ^ 2 • K_n) +
          ((2 : ℝ) * σ * h ^ 2) • K_n := by
      calc (∫ r₁ in a..b, Iv r₁)
          = ((∫ r₁ in a..b, Iv r₁) - σ • (((1 / 2 : ℝ) * h ^ 2) • H_n + h ^ 2 • K_n) -
              ((2 : ℝ) * σ * h ^ 2) • K_n) +
              σ • (((1 / 2 : ℝ) * h ^ 2) • H_n + h ^ 2 • K_n) +
              ((2 : ℝ) * σ * h ^ 2) • K_n := by abel
        _ = _ := by rw [← heq]
    rw [hIv_eq]
    simp only [smul_add, smul_sub, smul_smul]
    have h1 : γ * -γ = -γ ^ 2 := by ring
    have h2 : γ * ((1 / 6 : ℝ) * γ * σ * h ^ 3) = (1 / 6 : ℝ) * γ ^ 2 * σ * h ^ 3 := by ring
    have h6 : γ * ((1 / 6 : ℝ) * γ * σ * h ^ 3 * 6) =
        (1 / 6 : ℝ) * γ ^ 2 * σ * h ^ 3 * 6 := by ring
    have h3 : γ * (σ * ((1 / 2 : ℝ) * h ^ 2)) = (1 / 2 : ℝ) * γ * σ * h ^ 2 := by ring
    have h4 : γ * (σ * h ^ 2) + γ * (2 * σ * h ^ 2) =
        (1 / 2 : ℝ) * γ * σ * h ^ 2 * 6 := by ring
    have h2c : γ * ((2 : ℝ) * σ * h ^ 2) = γ * (2 * σ * h ^ 2) := rfl
    rw [h1, h2, h6, h3, h2c]
    module
  calc
    (∫ r in a..b, (arcV hf γ u t W z₀ n r - uldV γ u f W z₀ r)) +
        (σ * h) • (H_n + (6 : ℝ) • K_n)
        = (γ • (∫ r in a..b, Iv r) - ((1 / 2 : ℝ) * γ * σ * h ^ 2) • (H_n + (6 : ℝ) • K_n)) +
            u • (∫ r in a..b, Ig r) := by
          rw [h_step1]; abel
    _ = (-γ ^ 2) • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Iv r₂) + u • (∫ r in a..b, Ig r) +
          ((1 / 6 : ℝ) * γ ^ 2 * σ * h ^ 3) • (H_n + (6 : ℝ) • K_n) -
          (γ * u) • (∫ r₁ in a..b, ∫ r₂ in a..r₁, Ig r₂) := by
        rw [h_match]; abel

/-- **Theorem (`thm:fx_integral_expansion`, Appendix C, repaired `∇²f(\wx_s)` from `L1354`)**:
On `[t_n, t_{n+1}]`,
`∫_{t_n}^{t_{n+1}} (∇f(\wx_t) - ∇f(x_t)) dt =`
`∫∫ (∇²f(\wx_s) - ∇²f(x_s)) \wv_s + ∫∫ (∇²f(x_s) - ∇²f(x_{t_n})) (\wv_s - v_s)`
`+ ∫∫ ∇²f(x_{t_n}) (\wv_s - v_s + σ \widetilde{B}_{t_n, s})`
`+ ∫∫ σ (∇²f(\wx_s) - ∇²f(x_{t_n})) (H_n + 6 K_n)`.
(In `.tex` L1332, `∇²f(x_s)` was misprinted for `∇²f(\wx_s)` proved in L1354.) -/
theorem grad_arcX_sub_uldX_integral_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) :
    (∫ r in (t n)..(t (n + 1)),
        (gradient f (arcX hf.toHasC1ULDBounds γ u t W z₀ n r) - gradient f (uldX γ u f W z₀ r))) =
      (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
          (hessianOperator f (arcX hf.toHasC1ULDBounds γ u t W z₀ n r₂) -
            hessianOperator f (uldX γ u f W z₀ r₂))
            (arcV hf.toHasC1ULDBounds γ u t W z₀ n r₂)) +
        (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
          (hessianOperator f (uldX γ u f W z₀ r₂) -
            hessianOperator f (uldX γ u f W z₀ (t n)))
            (arcV hf.toHasC1ULDBounds γ u t W z₀ n r₂ - uldV γ u f W z₀ r₂)) +
        (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
          hessianOperator f (uldX γ u f W z₀ (t n))
            (arcV hf.toHasC1ULDBounds γ u t W z₀ n r₂ - uldV γ u f W z₀ r₂ +
              sigmaVal γ u • (shiftedBrownianBridge W (t n) (t (n + 1)) r₂ -
                shiftedBrownianBridge W (t n) (t (n + 1)) (t n)))) +
        (∫ r₁ in (t n)..(t (n + 1)), ∫ r₂ in (t n)..r₁,
          (hessianOperator f (arcX hf.toHasC1ULDBounds γ u t W z₀ n r₂) -
            hessianOperator f (uldX γ u f W z₀ (t n)))
            (sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
              (6 : ℝ) • brownianK W (t n) (t (n + 1))))) := by
  let a := t n
  let b := t (n + 1)
  let σ := sigmaVal γ u
  let shift := σ • (brownianH W a b + (6 : ℝ) • brownianK W a b)
  let x := uldX γ u f W z₀
  let v := uldV γ u f W z₀
  let wx := arcX hf.toHasC1ULDBounds γ u t W z₀ n
  let wv := arcV hf.toHasC1ULDBounds γ u t W z₀ n
  let Btilde : ℝ → Euc d := fun r ↦
    shiftedBrownianBridge W a b r - shiftedBrownianBridge W a b a
  have hf1 := hf.toHasC1ULDBounds
  have hab : a ≤ b := ht.le_succ n
  have hx_c : Continuous x := continuous_uldX hf1 γ u hW z₀
  have hv_c : Continuous v := continuous_uldV hf1 γ u hW z₀
  have hwx_c : Continuous wx := continuous_arcX hf1 γ u t W z₀ n
  have hwv_c : Continuous wv := continuous_arcV hf1 γ u t W z₀ n
  have hBtilde_c : Continuous Btilde := by
    have hpt : Btilde = fun r ↦
        (W r - W a) - ((r - a) / (b - a)) • (W b - W a) +
          ((12 : ℝ) * ((r - a) / (b - a))) • brownianK W a b := by
      funext r
      simp only [Btilde, shiftedBrownianBridge_def, brownianBridgePiecewise_def, sub_self,
        zero_div, mul_zero, zero_smul, add_zero, sub_zero]
      abel
    rw [hpt]
    have hc_lin : Continuous fun r ↦ ((r - a) / (b - a)) :=
      (continuous_id.sub continuous_const).div_const (b - a)
    exact ((hW.sub continuous_const).sub (hc_lin.smul continuous_const)).add
      ((hc_lin.const_smul (12 : ℝ)).smul continuous_const)
  have hftc_x : ∀ r, gradient f (x r) =
      gradient f (x a) + ∫ s in a..r, hessianOperator f (x s) (v s) := fun r ↦
    eq_add_of_sub_eq' (grad_curve_sub_eq_integral hf (hasDerivAt_uldX hf1 γ u hW z₀) hv_c a r)
  have hftc_wx : ∀ r, gradient f (wx r) =
      gradient f (x a) + ∫ s in a..r, hessianOperator f (wx s) (wv s + shift) := fun r ↦ by
    have hsub := grad_curve_sub_eq_integral hf
      (hasDerivAt_arcX hf1 γ u t W z₀ n) (hwv_c.add continuous_const) a r
    rw [arcX_start hf1 γ u t W z₀ n] at hsub
    exact eq_add_of_sub_eq' hsub
  have hdiff_grad : ∀ r, gradient f (wx r) - gradient f (x r) =
      ∫ s in a..r,
        (hessianOperator f (wx s) (wv s + shift) - hessianOperator f (x s) (v s)) := fun r ↦ by
    rw [hftc_wx r, hftc_x r]
    have hi1 : IntervalIntegrable (fun s ↦ hessianOperator f (wx s) (wv s + shift)) volume a r :=
      ((hf.continuous_hessianOperator.comp hwx_c).clm_apply
        (hwv_c.add continuous_const)).intervalIntegrable a r
    have hi2 : IntervalIntegrable (fun s ↦ hessianOperator f (x s) (v s)) volume a r :=
      ((hf.continuous_hessianOperator.comp hx_c).clm_apply hv_c).intervalIntegrable a r
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
  have hc1 : Continuous fun s ↦ (hessianOperator f (wx s) - hessianOperator f (x s)) (wv s) :=
    ((hf.continuous_hessianOperator.comp hwx_c).sub
      (hf.continuous_hessianOperator.comp hx_c)).clm_apply hwv_c
  have hc2 : Continuous fun s ↦
      (hessianOperator f (x s) - hessianOperator f (x a)) (wv s - v s) :=
    ((hf.continuous_hessianOperator.comp hx_c).sub continuous_const).clm_apply (hwv_c.sub hv_c)
  have hc3 : Continuous fun s ↦ hessianOperator f (x a) (wv s - v s) :=
    continuous_const.clm_apply (hwv_c.sub hv_c)
  have hc4 : Continuous fun s ↦
      (hessianOperator f (wx s) - hessianOperator f (x a)) shift :=
    ((hf.continuous_hessianOperator.comp hwx_c).sub continuous_const).clm_apply continuous_const
  have hc5 : Continuous fun _s : ℝ ↦ hessianOperator f (x a) shift := continuous_const
  have hsplit : (fun s ↦
        hessianOperator f (wx s) (wv s + shift) - hessianOperator f (x s) (v s)) =
      fun s ↦ (hessianOperator f (wx s) - hessianOperator f (x s)) (wv s) +
        (hessianOperator f (x s) - hessianOperator f (x a)) (wv s - v s) +
        hessianOperator f (x a) (wv s - v s) +
        (hessianOperator f (wx s) - hessianOperator f (x a)) shift +
        hessianOperator f (x a) shift := by
    funext s
    simp only [sub_apply, map_add, map_sub]
    abel
  have h_bridge : ∫ r₁ in a..b, ∫ _s in a..r₁, hessianOperator f (x a) shift =
      ∫ r₁ in a..b, ∫ s in a..r₁, hessianOperator f (x a) (σ • Btilde s) := by
    have hL : ∫ r₁ in a..b, ∫ _s in a..r₁, hessianOperator f (x a) shift =
        ((1 / 2 : ℝ) * (b - a) ^ 2) • hessianOperator f (x a) shift :=
      iterated2_const a b _
    have hR : ∫ r₁ in a..b, ∫ s in a..r₁, hessianOperator f (x a) (σ • Btilde s) =
        ((1 / 2 : ℝ) * (b - a) ^ 2) • hessianOperator f (x a) shift := by
      have hcomm := clm_integral_iterated2 (hessianOperator f (x a))
        (g := fun s ↦ σ • Btilde s) (hBtilde_c.const_smul σ) a b
      have hsm := iterated2_smul σ Btilde a b
      rw [← hcomm, hsm, ← iteratedIntegral_shiftedBrownianBridge_eq hab hW.continuousOn,
        map_smul, map_smul, smul_comm σ ((1 / 2 : ℝ) * (b - a) ^ 2)]
      dsimp only [shift]
      rw [map_smul]
    rw [hL, hR]
  have hc3' : Continuous fun s ↦ hessianOperator f (x a) (σ • Btilde s) :=
    continuous_const.clm_apply (hBtilde_c.const_smul σ)
  have hcombine : (∫ r₁ in a..b, ∫ r₂ in a..r₁, hessianOperator f (x a) (wv r₂ - v r₂)) +
      (∫ r₁ in a..b, ∫ r₂ in a..r₁, hessianOperator f (x a) (σ • Btilde r₂)) =
      ∫ r₁ in a..b, ∫ r₂ in a..r₁, hessianOperator f (x a) (wv r₂ - v r₂ + σ • Btilde r₂) := by
    rw [← iterated2_add hc3 hc3' a b]
    exact intervalIntegral.integral_congr fun r₁ _ ↦
      intervalIntegral.integral_congr fun r₂ _ ↦ (map_add _ _ _).symm
  have hdiff_grad' : ∀ r,
      gradient f (arcX hf.toHasC1ULDBounds γ u t W z₀ n r) - gradient f (uldX γ u f W z₀ r) =
      ∫ s in a..r,
        (hessianOperator f (wx s) (wv s + shift) - hessianOperator f (x s) (v s)) :=
    hdiff_grad
  have ha4 := iterated2_add (((hc1.add hc2).add hc3).add hc4) hc5 a b
  have ha3 := iterated2_add ((hc1.add hc2).add hc3) hc4 a b
  have ha2 := iterated2_add (hc1.add hc2) hc3 a b
  have ha1 := iterated2_add hc1 hc2 a b
  simp only [Pi.add_apply] at ha4 ha3 ha2 ha1
  simp_rw [hdiff_grad']
  rw [hsplit, ha4, ha3, ha2, ha1, h_bridge]
  dsimp only [a, b, σ, shift, x, v, wx, wv, Btilde] at hcombine ⊢
  rw [← hcombine]
  abel

/-- Pathwise third-order gradient Taylor expansion (`thm:fx_expansion`) for any `C^1` curve
`y : ℝ → Euc d` with `HasDerivAt y y' r` and continuous `y'`. -/
theorem grad_curve_third_order_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) {y y' : ℝ → Euc d}
    (hy : ∀ r, HasDerivAt y (y' r) r) (hy' : Continuous y') (a b : ℝ) :
    gradient f (y b) =
      gradient f (y a) + hessianOperator f (y a) (y b - y a) +
        (∫ s in a..b, thirdDerivMap f (y a) (y s - y a) (y' s)) +
        ∫ s in a..b, ∫ r in a..s,
          (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) (y' s) := by
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun r ↦ (hy r).continuousAt
  have hgrad := grad_curve_sub_eq_integral hf hy hy' a b
  have hy_sub : ∀ s, y s - y a = ∫ r in a..s, y' r := fun s ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hy r)
      (hy'.intervalIntegrable a s)).symm
  have h2_sub : ∀ s, hessianOperator f (y s) - hessianOperator f (y a) =
      ∫ r in a..s, thirdDerivMap f (y r) (y' r) := fun s ↦
    hessian_curve_sub_eq_integral hf3 hy hy' a s
  have h1 : ∫ s in a..b, hessianOperator f (y s) (y' s) =
      hessianOperator f (y a) (y b - y a) +
        ∫ s in a..b, (hessianOperator f (y s) - hessianOperator f (y a)) (y' s) := by
    have hc_a : Continuous fun s ↦ hessianOperator f (y a) (y' s) :=
      continuous_const.clm_apply hy'
    have hc_diff : Continuous fun s ↦ (hessianOperator f (y s) - hessianOperator f (y a)) (y' s) :=
      ((hf.continuous_hessianOperator.comp hy_cont).sub continuous_const).clm_apply hy'
    have hpt : (fun s ↦ hessianOperator f (y s) (y' s)) = fun s ↦
        hessianOperator f (y a) (y' s) +
          (hessianOperator f (y s) - hessianOperator f (y a)) (y' s) := by
      funext s; simp
    rw [hpt, intervalIntegral.integral_add (hc_a.intervalIntegrable a b)
      (hc_diff.intervalIntegrable a b),
      (hessianOperator f (y a)).intervalIntegral_comp_comm (hy'.intervalIntegrable a b), ← hy_sub b]
  have h3_c : Continuous (thirdDerivMap f) := continuous_thirdDerivMap_of_three hf3
  have h2 : ∀ s, (hessianOperator f (y s) - hessianOperator f (y a)) (y' s) =
      thirdDerivMap f (y a) (y s - y a) (y' s) +
        ∫ r in a..s, (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) (y' s) := fun s ↦ by
    rw [h2_sub s]
    have hc_a3 : Continuous fun r ↦ thirdDerivMap f (y a) (y' r) :=
      continuous_const.clm_apply hy'
    have hc_d3 : Continuous fun r ↦ (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) :=
      ((h3_c.comp hy_cont).sub continuous_const).clm_apply hy'
    rw [show (fun r ↦ thirdDerivMap f (y r) (y' r)) = fun r ↦
        thirdDerivMap f (y a) (y' r) + (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) by
      funext r; simp]
    rw [intervalIntegral.integral_add (hc_a3.intervalIntegrable a s)
      (hc_d3.intervalIntegrable a s), add_apply]
    congr 1
    · rw [(thirdDerivMap f (y a)).intervalIntegral_comp_comm (hy'.intervalIntegrable a s),
        ← hy_sub s]
    · let ev : (Euc d →L[ℝ] Euc d) →L[ℝ] Euc d := ContinuousLinearMap.apply ℝ (Euc d) (y' s)
      exact (ev.intervalIntegral_comp_comm (hc_d3.intervalIntegrable a s)).symm
  have hc_term1 : Continuous fun s ↦ thirdDerivMap f (y a) (y s - y a) (y' s) :=
    (continuous_const.clm_apply (hy_cont.sub continuous_const)).clm_apply hy'
  have hc_term2 : Continuous fun s ↦
      ∫ r in a..s, (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) (y' s) := by
    have hpt : (fun s ↦
          ∫ r in a..s, (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) (y' s)) =
        fun s ↦
          (∫ r in a..s, (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r)) (y' s) := by
      funext s
      let ev : (Euc d →L[ℝ] Euc d) →L[ℝ] Euc d := ContinuousLinearMap.apply ℝ (Euc d) (y' s)
      have hc_d3 : Continuous fun r ↦ (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) :=
        ((h3_c.comp hy_cont).sub continuous_const).clm_apply hy'
      exact ev.intervalIntegral_comp_comm (hc_d3.intervalIntegrable (μ := volume) a s)
    rw [hpt]
    have hc_int := continuous_iterated_one
      (((h3_c.comp hy_cont).sub
        (continuous_const : Continuous fun _ : ℝ ↦ thirdDerivMap f (y a))).clm_apply hy') a
    exact hc_int.clm_apply hy'
  have hmain := eq_add_of_sub_eq' hgrad
  rw [h1] at hmain
  have h2int : ∫ s in a..b, (hessianOperator f (y s) - hessianOperator f (y a)) (y' s) =
      (∫ s in a..b, thirdDerivMap f (y a) (y s - y a) (y' s)) +
        ∫ s in a..b, ∫ r in a..s,
          (thirdDerivMap f (y r) - thirdDerivMap f (y a)) (y' r) (y' s) := by
    simp_rw [h2]
    exact intervalIntegral.integral_add (hc_term1.intervalIntegrable a b)
      (hc_term2.intervalIntegrable a b)
  rw [h2int] at hmain
  rw [hmain]
  abel

/-- **Theorem (`thm:fx_expansion`, part 1 — true trajectory `x_r`)**:
Third-order Taylor expansion of `∇f(x_r)` around `x_{t_n}`. -/
theorem grad_uldX_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) (γ u : ℝ)
    {t : ℕ → ℝ} {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) :
    gradient f (uldX γ u f W z₀ r) =
      gradient f (uldX γ u f W z₀ (t n)) +
        hessianOperator f (uldX γ u f W z₀ (t n)) (uldX γ u f W z₀ r - uldX γ u f W z₀ (t n)) +
        (∫ s in (t n)..r,
          thirdDerivMap f (uldX γ u f W z₀ (t n))
            (uldX γ u f W z₀ s - uldX γ u f W z₀ (t n)) (uldV γ u f W z₀ s)) +
        ∫ s in (t n)..r, ∫ q in (t n)..s,
          (thirdDerivMap f (uldX γ u f W z₀ q) - thirdDerivMap f (uldX γ u f W z₀ (t n)))
            (uldV γ u f W z₀ q) (uldV γ u f W z₀ s) :=
  grad_curve_third_order_expansion hf hf3
    (hasDerivAt_uldX hf.toHasC1ULDBounds γ u hW z₀)
    (continuous_uldV hf.toHasC1ULDBounds γ u hW z₀) (t n) r

/-- **Theorem (`thm:fx_expansion`, part 2 — shifted ODE trajectory `\wx_r`)**:
Third-order Taylor expansion of `∇f(\wx_r)` around `x_{t_n}`. -/
theorem grad_arcX_expansion {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) (hf3 : ContDiff ℝ 3 f) (γ u : ℝ)
    (t : ℕ → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (n : ℕ) (r : ℝ) :
    gradient f (arcX hf.toHasC1ULDBounds γ u t W z₀ n r) =
      gradient f (uldX γ u f W z₀ (t n)) +
        hessianOperator f (uldX γ u f W z₀ (t n))
          (arcX hf.toHasC1ULDBounds γ u t W z₀ n r - uldX γ u f W z₀ (t n)) +
        (∫ s in (t n)..r,
          thirdDerivMap f (uldX γ u f W z₀ (t n))
            (arcX hf.toHasC1ULDBounds γ u t W z₀ n s - uldX γ u f W z₀ (t n))
            (arcV hf.toHasC1ULDBounds γ u t W z₀ n s +
              sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
                (6 : ℝ) • brownianK W (t n) (t (n + 1))))) +
        ∫ s in (t n)..r, ∫ q in (t n)..s,
          (thirdDerivMap f (arcX hf.toHasC1ULDBounds γ u t W z₀ n q) -
            thirdDerivMap f (uldX γ u f W z₀ (t n)))
            (arcV hf.toHasC1ULDBounds γ u t W z₀ n q +
              sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
                (6 : ℝ) • brownianK W (t n) (t (n + 1))))
            (arcV hf.toHasC1ULDBounds γ u t W z₀ n s +
              sigmaVal γ u • (brownianH W (t n) (t (n + 1)) +
                (6 : ℝ) • brownianK W (t n) (t (n + 1)))) := by
  have h := grad_curve_third_order_expansion hf hf3
    (hasDerivAt_arcX hf.toHasC1ULDBounds γ u t W z₀ n)
    ((continuous_arcV hf.toHasC1ULDBounds γ u t W z₀ n).add continuous_const) (t n) r
  simpa only [arcX_start] using h

end IntegralExpansions

end Papers.arxiv_2101_03446
