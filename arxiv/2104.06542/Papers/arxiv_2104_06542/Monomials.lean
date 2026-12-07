module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.CameronStorvick

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generalized Analytic Feynman Integral of PWZ Monomials

This module formalizes Section 5 (`main.tex`, lines 988--1240) of Jae Gil Choi, *Cameron--Storvick
theorem associated with Gaussian paths on function space* (`arXiv:2104.06542v2`), together with a
non-degenerate domain instantiation verifying joint satisfiability of all standing hypotheses:

* PWZ monomial functionals `pwzMonomial`, `L^p(gbmpMeasure)` integrability (`memLp_pwzMonomial`),
  and existence and scaling evaluation (`hasAnalyticScaledFeynmanIntegral_pwzMonomial`,
  `hasAnalyticScaledFeynmanIntegral_prod_pwzIntegral_gaussianPath`).
* Example 5.1 (`\label{example01}`, `\eqref{eq:ex102}`, `\eqref{eq:ex103}`, `\eqref{eq:ex104}`):
  first variation (`example01_firstVariation_ae`, `example01_firstVariation_hadamard_ae`) and
  generalized analytic Feynman integral of linear (`example01_linear_feynman`) and quadratic
  (`example01_quadratic_feynman`) PWZ monomials via Corollary 4.4
  (`cameronStorvick_corr_of_one_three`).
* Example 5.2 (`\eqref{eq:ex105}`, `\eqref{eq:ex106}`): general `m ≥ 3` first variation
  (`example02_firstVariation_ae`) and recurrence relation (`example02_recurrence`,
  `example02_recurrence_gaussianPath`) via `cameronStorvick_corr_of_one_three`.
* Remark 5.3 (`main.tex` lines 1178--1239): closed-form evaluations `remark53_m3`, `remark53_m4`,
  `remark53_m5` and their `\mathcal{Z}_{k_j}` Gaussian-path variants.
* Concrete non-degenerate `GBMPParams` instance `nonemptyQuadraticGBMP` (`T = 1`, `a(t) = t^2`,
  `b(t) = t + t^2`) and classical Wiener specializations (`wienerUnitParams`), all proved under
  standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 5 (lines 988--1240).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GBMPParams

variable (P : GBMPParams)

/-! ### 1. Hadamard symmetry and PWZ monomial scaling infrastructure -/

/-- Symmetry of the Cameron--Martin inner product under Hadamard multiplication by
`k ∈ C^*_{a,b}[0, T]`: `(θ, w ⊙ k)_{C'_{a,b}} = (θ ⊙ k, w)_{C'_{a,b}}`. -/
theorem cameronMartinInner_hadamardProd_right (θ w : P.CameronMartinSpace)
    (k : P.CameronMartinStar) :
    P.cameronMartinInner θ (P.hadamardProd w k) =
      P.cameronMartinInner (P.hadamardProd θ k) w := by
  rw [cameronMartinInner_def, cameronMartinInner_def]
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  refine integral_congr_ae ?_
  filter_upwards [hb_ac.ae_eq (P.derivOp_hadamardProd_ae_eq w k),
    hb_ac.ae_eq (P.derivOp_hadamardProd_ae_eq θ k)] with t hwk hθk
  rw [hwk, hθk]; ring

/-- Finite product `∏ j : Fin m, ((w j, x)^~ : ℂ)` of PWZ stochastic integrals on
`C_{a,b}[0, T]`. -/
noncomputable def pwzMonomial (m : ℕ) (w : Fin m → P.CameronMartinSpace)
    (x : PathSpace P) : ℂ :=
  ∏ j : Fin m, (P.pwzIntegral (w j) x : ℂ)

theorem pwzMonomial_def (m : ℕ) (w : Fin m → P.CameronMartinSpace) :
    P.pwzMonomial m w = fun x ↦ ∏ j : Fin m, (P.pwzIntegral (w j) x : ℂ) := by rfl

@[simp, grind =]
theorem pwzMonomial_apply (m : ℕ) (w : Fin m → P.CameronMartinSpace) (x : PathSpace P) :
    P.pwzMonomial m w x = ∏ j : Fin m, (P.pwzIntegral (w j) x : ℂ) := by rfl

theorem pwzMonomial_zero (w : Fin 0 → P.CameronMartinSpace) (x : PathSpace P) :
    P.pwzMonomial 0 w x = 1 := by simp [pwzMonomial_apply]

theorem pwzMonomial_smul (m : ℕ) (w : Fin m → P.CameronMartinSpace) (r : ℝ)
    (x : PathSpace P) :
    P.pwzMonomial m w (r • x) = (r : ℂ) ^ m * P.pwzMonomial m w x := by
  simp only [pwzMonomial_apply, P.pwzIntegral_smul_path, Complex.ofReal_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma memLp_ofReal_pwzIntegral (w : P.CameronMartinSpace) (p : ℝ≥0) :
    MemLp (fun x ↦ (P.pwzIntegral w x : ℂ)) p P.gbmpMeasure :=
  Complex.ofRealCLM.comp_memLp' (P.memLp_pwzIntegral_gbmpMeasure w p)

private lemma memLp_finset_prod_pwzIntegral {ι : Type*} (s : Finset ι)
    (w : ι → P.CameronMartinSpace) (p : ℝ≥0) :
    MemLp (fun x ↦ ∏ j ∈ s, (P.pwzIntegral (w j) x : ℂ)) p P.gbmpMeasure := by
  by_cases hs : s = ∅
  · subst hs; simpa using memLp_const (1 : ℂ)
  · have hcard : 0 < s.card := Finset.nonempty_iff_ne_empty.mpr hs |>.card_pos
    by_cases hp : p = 0
    · subst hp
      have h1 : MemLp (fun x ↦ ∏ j ∈ s, (P.pwzIntegral (w j) x : ℂ)) (1 : ℝ≥0) P.gbmpMeasure := by
        have hp_prod := MemLp.fun_prod (μ := P.gbmpMeasure) (s := s)
          (f := fun j x ↦ (P.pwzIntegral (w j) x : ℂ)) (p := fun _ ↦ ((s.card : ℝ≥0) : ℝ≥0∞))
          (fun j _ ↦ P.memLp_ofReal_pwzIntegral (w j) s.card)
        have hexp : (∑ _ ∈ s, (((s.card : ℝ≥0) : ℝ≥0∞)⁻¹))⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.coe_natCast,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top _),
            inv_one, ENNReal.coe_one]
        simpa only [hexp] using hp_prod
      exact h1.mono_exponent (by simp)
    · have hp_prod := MemLp.fun_prod (μ := P.gbmpMeasure) (s := s)
        (f := fun j x ↦ (P.pwzIntegral (w j) x : ℂ))
        (p := fun _ ↦ (((s.card : ℝ≥0) * p : ℝ≥0) : ℝ≥0∞))
        (fun j _ ↦ P.memLp_ofReal_pwzIntegral (w j) ((s.card : ℝ≥0) * p))
      have hexp : (∑ _ ∈ s, (((s.card : ℝ≥0) * p : ℝ≥0) : ℝ≥0∞)⁻¹)⁻¹ = (p : ℝ≥0∞) := by
        have hmul : (((s.card : ℝ≥0) * p : ℝ≥0) : ℝ≥0∞)⁻¹ =
            (s.card : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.coe_mul, ENNReal.coe_natCast]
          exact ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hcard.ne'))
            (Or.inl (ENNReal.natCast_ne_top _))
        rw [Finset.sum_const, nsmul_eq_mul, hmul, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top _),
          one_mul, inv_inv]
      simpa only [hexp] using hp_prod

/-- Every PWZ monomial `pwzMonomial m w` belongs to `L^p(gbmpMeasure)` for every `p : ℝ≥0`. -/
theorem memLp_pwzMonomial (m : ℕ) (w : Fin m → P.CameronMartinSpace) (p : ℝ≥0) :
    MemLp (P.pwzMonomial m w) p P.gbmpMeasure := by
  simpa only [pwzMonomial_def] using P.memLp_finset_prod_pwzIntegral Finset.univ w p

/-- Every PWZ monomial `pwzMonomial m w` is `gbmpMeasure`-integrable. -/
theorem integrable_pwzMonomial (m : ℕ) (w : Fin m → P.CameronMartinSpace) :
    Integrable (P.pwzMonomial m w) P.gbmpMeasure :=
  (P.memLp_pwzMonomial m w 1).integrable le_rfl

theorem integrable_pwzMonomial_smul (m : ℕ) (w : Fin m → P.CameronMartinSpace) (r : ℝ) :
    Integrable (fun x ↦ P.pwzMonomial m w (r • x)) P.gbmpMeasure := by
  simp_rw [P.pwzMonomial_smul]
  exact (P.integrable_pwzMonomial m w).const_mul _

private lemma hasAnalyticScaledFeynmanIntegral_pwzProd {ι : Type*} (s : Finset ι)
    (w : ι → P.CameronMartinSpace) {q : ℝ} (hq : q ≠ 0) :
    P.HasAnalyticScaledFeynmanIntegral
        (fun x ↦ ∏ j ∈ s, (P.pwzIntegral (w j) x : ℂ)) q
        ((-Complex.I * (q : ℂ)) ^ (-(s.card : ℂ) / 2) *
          ∫ x, (∏ j ∈ s, (P.pwzIntegral (w j) x : ℂ)) ∂P.gbmpMeasure) := by
  let G : PathSpace P → ℂ := fun x ↦ ∏ j ∈ s, (P.pwzIntegral (w j) x : ℂ)
  let c : ℂ := ∫ x, G x ∂P.gbmpMeasure
  have hG_smul (r : ℝ) (x : PathSpace P) : G (r • x) = (r : ℂ) ^ s.card * G x := by
    simp only [G, P.pwzIntegral_smul_path, Complex.ofReal_mul, Finset.prod_mul_distrib,
      Finset.prod_const]
  have hInt : ∀ r : ℝ, 0 < r → Integrable (fun x ↦ G (r • x)) P.gbmpMeasure := fun r _ ↦ by
    simp_rw [hG_smul]
    exact ((P.memLp_finset_prod_pwzIntegral s w 1).integrable le_rfl).const_mul _
  refine (P.hasAnalyticScaledFeynmanIntegral_iff_exists_analyticOnNhd G q _).mpr ⟨hInt,
    fun z ↦ z ^ (-(s.card : ℂ) / 2) * c,
    (analyticOnNhd_cpow_halfPlane _).mul analyticOnNhd_const, fun r hr ↦ ?_,
    (tendsto_cpow_neg_I_mul hq _).mul tendsto_const_nhds⟩
  simp_rw [hG_smul, integral_const_mul]
  congr 1
  have hpow : (r ^ (-(1 / 2 : ℝ))) ^ s.card = r ^ (-(s.card : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1; ring
  rw [← Complex.ofReal_pow, hpow, Complex.ofReal_cpow hr.le]
  congr 1; push_cast; ring

/-- Existence and exact scaling evaluation of the generalized analytic Feynman integral of any PWZ
monomial: for `q ≠ 0`,
`E_x^{anf_q}[∏_{j=1}^m (w_j, x)^~] = (-i q)^{-m / 2} E_x[∏_{j=1}^m (w_j, x)^~]`. -/
theorem hasAnalyticScaledFeynmanIntegral_pwzMonomial (m : ℕ) (w : Fin m → P.CameronMartinSpace)
    {q : ℝ} (hq : q ≠ 0) :
    P.HasAnalyticScaledFeynmanIntegral (P.pwzMonomial m w) q
      ((-Complex.I * (q : ℂ)) ^ (-(m : ℂ) / 2) * ∫ x, P.pwzMonomial m w x ∂P.gbmpMeasure) := by
  simpa only [pwzMonomial_def, Finset.card_fin] using
    P.hasAnalyticScaledFeynmanIntegral_pwzProd Finset.univ w hq

/-- Generalized analytic `\mathcal{Z}_k`-Feynman integral of a PWZ monomial. -/
theorem hasAnalyticFeynmanIntegral_pwzMonomial (m : ℕ) (w : Fin m → P.CameronMartinSpace)
    (k : P.CameronMartinStar) {q : ℝ} (hq : q ≠ 0) :
    P.HasAnalyticFeynmanIntegral k (P.pwzMonomial m w) q
      ((-Complex.I * (q : ℂ)) ^ (-(m : ℂ) / 2) *
        ∫ x, P.pwzMonomial m (fun j ↦ P.hadamardProd (w j) k) x ∂P.gbmpMeasure) := by
  rw [hasAnalyticFeynmanIntegral_iff]
  refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r _ ↦ ?_)
    (P.hasAnalyticScaledFeynmanIntegral_pwzMonomial m (fun j ↦ P.hadamardProd (w j) k) hq)
  filter_upwards [ae_all_iff.mpr fun j : Fin m ↦
    P.pwzIntegral_gaussianPath_ae (w j) k] with x hx
  simp only [pwzMonomial_apply, P.gaussianPath_smul_path, P.pwzIntegral_smul_path]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hx j]

/-- Gaussian-path PWZ monomial evaluation (`\eqref{eq:exam2020}`, `main.tex` line 997):
`E_x^{anf_q}[∏_{j=1}^m (θ, \mathcal{Z}_{k_j}(x, ·))^~]` agrees with
`E_x^{anf_q}[∏_{j=1}^m (θ ⊙ k_j, x)^~]`. -/
theorem hasAnalyticScaledFeynmanIntegral_prod_pwzIntegral_gaussianPath (m : ℕ)
    (k : Fin m → P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ} (hq : q ≠ 0) :
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin m, (P.pwzIntegral θ (P.gaussianPath (k j).toCameronMartinStar x) : ℂ))
      q ((-Complex.I * (q : ℂ)) ^ (-(m : ℂ) / 2) *
        ∫ x, P.pwzMonomial m (fun j ↦ P.hadamardProd θ (k j).toCameronMartinStar) x
          ∂P.gbmpMeasure) := by
  refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r _ ↦ ?_)
    (P.hasAnalyticScaledFeynmanIntegral_pwzMonomial m
      (fun j ↦ P.hadamardProd θ (k j).toCameronMartinStar) hq)
  filter_upwards [ae_all_iff.mpr fun j : Fin m ↦
    P.pwzIntegral_gaussianPath_ae θ (k j).toCameronMartinStar] with x hx
  simp only [pwzMonomial_apply, P.gaussianPath_smul_path, P.pwzIntegral_smul_path]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hx j]

/-! ### 2. Private variation and differentiability helpers for PWZ monomials -/

private lemma hasDerivAt_pwzIntegral_add_smul (w u : P.CameronMartinSpace) (x : PathSpace P) :
    HasDerivAt (fun α : ℝ ↦ (P.pwzIntegral w (x + α • u.toPath) : ℂ))
      (let := Classical.propDecidable (P.HasPWZIntegral w x)
      if P.HasPWZIntegral w x then (P.cameronMartinInner w u : ℂ) else 0) 0 := by
  classical
  by_cases hx : P.HasPWZIntegral w x
  · simp only [hx, ↓reduceIte]
    have heq : (fun α : ℝ ↦ (P.pwzIntegral w (x + α • u.toPath) : ℂ)) =
        fun α : ℝ ↦ (P.pwzIntegral w x : ℂ) + (α : ℂ) * (P.cameronMartinInner w u : ℂ) := by
      ext α
      rw [← CameronMartinSpace.toPath_smul, P.pwzIntegral_add_toPath_of_hasPWZIntegral hx,
        P.cameronMartinInner_comm, P.cameronMartinInner_smul_left, P.cameronMartinInner_comm]
      push_cast; ring
    rw [heq]
    have hid := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (P.cameronMartinInner w u : ℂ)
    simpa using hid.const_add (P.pwzIntegral w x : ℂ)
  · simp only [hx, ↓reduceIte]
    have heq : (fun α : ℝ ↦ (P.pwzIntegral w (x + α • u.toPath) : ℂ)) = fun _ ↦ (0 : ℂ) := by
      ext α
      rw [← CameronMartinSpace.toPath_smul, P.pwzIntegral_add_toPath_of_not_hasPWZIntegral hx,
        Complex.ofReal_zero]
    rw [heq]
    exact hasDerivAt_const 0 (0 : ℂ)

private lemma prod_erase_eq_prod_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [CommMonoid α] (l : ι) (g : ι → α) :
    ∏ j ∈ Finset.univ.erase l, g j = ∏ j : ι, if j = l then 1 else g j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = l then (1 : α) else g j)
    (Finset.mem_univ l), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦
    (ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim).symm

private lemma hasDerivAt_finsetProd_pwzIntegral {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → P.CameronMartinSpace) (u : P.CameronMartinSpace) (x : PathSpace P) :
    HasDerivAt (fun α : ℝ ↦ ∏ j ∈ s, (P.pwzIntegral (w j) (x + α • u.toPath) : ℂ))
      (∑ l ∈ s, (∏ j ∈ s.erase l, (P.pwzIntegral (w j) x : ℂ)) *
        (let := Classical.propDecidable (P.HasPWZIntegral (w l) x)
        if P.HasPWZIntegral (w l) x then (P.cameronMartinInner (w l) u : ℂ) else 0)) 0 := by
  have hd := HasDerivAt.fun_finsetProd (u := s)
    (f := fun j (α : ℝ) ↦ (P.pwzIntegral (w j) (x + α • u.toPath) : ℂ))
    (fun j _ ↦ P.hasDerivAt_pwzIntegral_add_smul (w j) u x)
  simpa only [zero_smul, add_zero, smul_eq_mul] using hd

private lemma differentiableAt_finsetProd_pwzIntegral {ι : Type*} (s : Finset ι)
    (w : ι → P.CameronMartinSpace) (u : P.CameronMartinSpace) (x : PathSpace P) :
    DifferentiableAt ℝ
      (fun α : ℝ ↦ ∏ j ∈ s, (P.pwzIntegral (w j) (x + α • u.toPath) : ℂ)) 0 := by
  classical
  exact (P.hasDerivAt_finsetProd_pwzIntegral s w u x).differentiableAt

private lemma directionalFirstVariation_finsetProd_ae {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → P.CameronMartinSpace) (u : P.CameronMartinSpace) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.directionalFirstVariation
          (fun y ↦ ∏ j ∈ s, (P.pwzIntegral (w j) y : ℂ)) (ρ • x) (ρ • u.toPath) =
        (ρ : ℂ) * ∑ l ∈ s, (∏ j ∈ s.erase l, (P.pwzIntegral (w j) (ρ • x) : ℂ)) *
          (P.cameronMartinInner (w l) u : ℂ) := by
  have hae : ∀ᵐ x ∂P.gbmpMeasure, ∀ j ∈ s, P.HasPWZIntegral (w j) x :=
    (eventually_all_finset s).mpr fun j _ ↦ P.ae_hasPWZIntegral_gbmpMeasure (w j)
  filter_upwards [hae] with x hx
  rw [directionalFirstVariation_def]
  have hd := (P.hasDerivAt_finsetProd_pwzIntegral s w (ρ • u) (ρ • x)).deriv
  simp_rw [CameronMartinSpace.toPath_smul] at hd
  rw [hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_has : P.HasPWZIntegral (w l) (ρ • x) :=
    (P.hasPWZIntegral_smul_path_iff (w l) hρ.ne' x).mpr (hx l hl)
  simp only [hl_has, ↓reduceIte]
  rw [P.cameronMartinInner_comm (w l), P.cameronMartinInner_smul_left,
    P.cameronMartinInner_comm u (w l), Complex.ofReal_mul]
  ring

private lemma integrable_directionalFirstVariation_finsetProd {ι : Type*}
    (s : Finset ι) (w : ι → P.CameronMartinSpace) (u : P.CameronMartinSpace) {ρ : ℝ}
    (hρ : 0 < ρ) :
    Integrable (fun x ↦ P.directionalFirstVariation
      (fun y ↦ ∏ j ∈ s, (P.pwzIntegral (w j) y : ℂ)) (ρ • x) (ρ • u.toPath))
      P.gbmpMeasure := by
  classical
  have hint_sum : Integrable (fun x ↦ (ρ : ℂ) * ∑ l ∈ s,
      (∏ j ∈ s.erase l, (P.pwzIntegral (w j) (ρ • x) : ℂ)) *
        (P.cameronMartinInner (w l) u : ℂ)) P.gbmpMeasure := by
    refine (integrable_finsetSum s fun l _ ↦ ?_).const_mul _
    have hp : Integrable (fun x ↦ ∏ j ∈ s.erase l, (P.pwzIntegral (w j) (ρ • x) : ℂ))
        P.gbmpMeasure := by
      simp_rw [P.pwzIntegral_smul_path, Complex.ofReal_mul, Finset.prod_mul_distrib,
        Finset.prod_const]
      exact ((P.memLp_finset_prod_pwzIntegral (s.erase l) w 1).integrable le_rfl).const_mul _
    exact hp.mul_const _
  exact hint_sum.congr
    ((P.directionalFirstVariation_finsetProd_ae s w u hρ).mono fun _ hx ↦ hx.symm)

/-! ### 3. Example 5.1: Linear and quadratic PWZ monomials (`main.tex` lines 1020--1077) -/

/-- Everywhere differentiability along `\mathcal{Z}_{k_2}(w, ·)` for `F(x) = (θ, x)^~`
(Example 5.1, `main.tex` lines 1020--1035). -/
theorem example01_differentiableAt (k₁ k₂ : P.SuppStar) (θ w : P.CameronMartinSpace)
    (x : PathSpace P) :
    DifferentiableAt ℝ (fun α : ℝ ↦ (P.pwzIntegral θ
      (P.gaussianPath k₁.toCameronMartinStar x +
        α • P.gaussianPath k₂.toCameronMartinStar w.toPath) : ℂ)) 0 := by
  rw [P.gaussianPath_toPath]
  exact (P.hasDerivAt_pwzIntegral_add_smul θ (P.hadamardProd w k₂.toCameronMartinStar)
    (P.gaussianPath k₁.toCameronMartinStar x)).differentiableAt

/-- First variation identity `\eqref{eq:ex101}` in Example 5.1 (`main.tex` lines 1028--1034):
`δ F(\mathcal{Z}_{k_1}(x, ·) | \mathcal{Z}_{k_2}(w, ·)) = (θ ⊙ k_2, w)_{C'_{a,b}}` a.e. -/
theorem example01_firstVariation_ae (k₁ k₂ : P.SuppStar) (θ w : P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.firstVariation (fun y ↦ (P.pwzIntegral θ y : ℂ))
          k₁.toCameronMartinStar k₂.toCameronMartinStar x w.toPath =
        (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar) w : ℂ) := by
  filter_upwards [P.ae_hasPWZIntegral_gaussianPath θ k₁.toCameronMartinStar] with x hx
  rw [firstVariation_def, directionalFirstVariation_def, P.gaussianPath_toPath]
  have hd := (P.hasDerivAt_pwzIntegral_add_smul θ (P.hadamardProd w k₂.toCameronMartinStar)
    (P.gaussianPath k₁.toCameronMartinStar x)).deriv
  simp only [hx, ↓reduceIte, P.cameronMartinInner_hadamardProd_right] at hd
  exact hd

/-- Specialization `\eqref{eq:ex102}` (`main.tex` lines 1039--1042) at `w = θ ⊙ k_1`:
`δ F(\mathcal{Z}_{k_1}(x, ·) | \mathcal{Z}_{k_2}(θ ⊙ k_1, ·)) = (θ ⊙ k_2, θ ⊙ k_1)_{C'_{a,b}}`. -/
theorem example01_firstVariation_hadamard_ae (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.firstVariation (fun y ↦ (P.pwzIntegral θ y : ℂ))
          k₁.toCameronMartinStar k₂.toCameronMartinStar x
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath =
        (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
          (P.hadamardProd θ k₁.toCameronMartinStar) : ℂ) :=
  P.example01_firstVariation_ae k₁ k₂ θ (P.hadamardProd θ k₁.toCameronMartinStar)

private lemma example01_firstVariation_smul_ae (k₁ k₂ : P.SuppStar) (θ w : P.CameronMartinSpace)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.firstVariation (fun y ↦ (P.pwzIntegral θ y : ℂ))
          k₁.toCameronMartinStar k₂.toCameronMartinStar (ρ • x) ((ρ • w).toPath) =
        (ρ : ℂ) * (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar) w : ℂ) := by
  filter_upwards [P.ae_hasPWZIntegral_gaussianPath θ k₁.toCameronMartinStar] with x hx
  rw [firstVariation_def, directionalFirstVariation_def, P.gaussianPath_smul_path,
    P.gaussianPath_toPath, P.hadamardProd_smul_left]
  have hx_sm : P.HasPWZIntegral θ (ρ • P.gaussianPath k₁.toCameronMartinStar x) :=
    (P.hasPWZIntegral_smul_path_iff θ hρ.ne' _).mpr hx
  have hd := (P.hasDerivAt_pwzIntegral_add_smul θ
    (ρ • P.hadamardProd w k₂.toCameronMartinStar)
    (ρ • P.gaussianPath k₁.toCameronMartinStar x)).deriv
  simp only [hx_sm, ↓reduceIte] at hd
  rw [P.cameronMartinInner_comm θ, P.cameronMartinInner_smul_left,
    P.cameronMartinInner_comm _ θ, P.cameronMartinInner_hadamardProd_right,
    Complex.ofReal_mul] at hd
  exact hd

/-- Linear generalized analytic Feynman integral `\eqref{eq:ex103}` (`main.tex` lines 1046--1053)
for `(θ ⊙ k_1, x)^~`. -/
theorem example01_linear_feynman_hadamard (w : P.CameronMartinSpace) {q : ℝ} (hq : q ≠ 0) :
    P.HasAnalyticScaledFeynmanIntegral (fun x ↦ (P.pwzIntegral w x : ℂ)) q
      ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
        (P.cameronMartinInner w (CameronMartinSpace.driftElem P) : ℂ)) := by
  have hm := P.hasAnalyticScaledFeynmanIntegral_pwzMonomial 1 (fun _ ↦ w) hq
  have hfn : P.pwzMonomial 1 (fun _ ↦ w) = fun x ↦ (P.pwzIntegral w x : ℂ) := by
    ext x; simp [pwzMonomial_apply]
  have hint : ∫ x, (P.pwzIntegral w x : ℂ) ∂P.gbmpMeasure =
      (P.cameronMartinInner w (CameronMartinSpace.driftElem P) : ℂ) := by
    rw [integral_complex_ofReal, P.integral_pwzIntegral_gbmpMeasure]
  rw [hfn, Nat.cast_one, hint] at hm
  exact hm

/-- Linear generalized analytic `\mathcal{Z}_{k_1}`-Feynman integral `\eqref{eq:ex103}`
(`main.tex` lines 1046--1053):
`E_x^{anf_q}[(θ, \mathcal{Z}_{k_1}(x, ·))^~] = (-i q)^{-1/2} (θ ⊙ k_1, a)_{C'_{a,b}}`. -/
theorem example01_linear_feynman (k₁ : P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    P.HasAnalyticFeynmanIntegral k₁.toCameronMartinStar (fun x ↦ (P.pwzIntegral θ x : ℂ)) q
      ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
        (P.cameronMartinInner (P.hadamardProd θ k₁.toCameronMartinStar)
          (CameronMartinSpace.driftElem P) : ℂ)) := by
  rw [hasAnalyticFeynmanIntegral_iff]
  refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r _ ↦ ?_)
    (P.example01_linear_feynman_hadamard (P.hadamardProd θ k₁.toCameronMartinStar) hq)
  filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₁.toCameronMartinStar] with x hx
  simp only [P.gaussianPath_smul_path, P.pwzIntegral_smul_path, hx]

private lemma neg_I_mul_cpow_neg_half_sq {q : ℝ} (hq : q ≠ 0) :
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) =
      Complex.I / (q : ℂ) := by
  have hz : -Complex.I * (q : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hq)
  rw [← Complex.cpow_add _ _ hz, show -(1 : ℂ) / 2 + -(1 : ℂ) / 2 = -1 by ring,
    Complex.cpow_neg_one]
  exact inv_eq_of_mul_eq_one_right <| by
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    calc (-Complex.I * (q : ℂ)) * (Complex.I / (q : ℂ))
        = (-Complex.I * Complex.I) * ((q : ℂ) / (q : ℂ)) := by ring
      _ = 1 := by simp [hq']

/-- Quadratic generalized analytic Feynman integral `\eqref{eq:ex104}` in Gaussian paths
(`main.tex` lines 1059--1075), proved via Corollary 4.4 (`cameronStorvick_corr_of_one_three`). -/
theorem example01_quadratic_feynman_gaussianPath (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {q : ℝ} (hq : q ≠ 0) :
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) *
        (P.pwzIntegral θ (P.gaussianPath k₁.toCameronMartinStar x) : ℂ)) q
      ((Complex.I / (q : ℂ)) *
          (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
            (P.hadamardProd θ k₁.toCameronMartinStar) : ℂ) +
        (Complex.I / (q : ℂ)) *
          (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
            (CameronMartinSpace.driftElem P) : ℂ) *
          (P.cameronMartinInner (P.hadamardProd θ k₁.toCameronMartinStar)
            (CameronMartinSpace.driftElem P) : ℂ)) := by
  let F : PathSpace P → ℂ := fun x ↦ (P.pwzIntegral θ x : ℂ)
  let w₁ := P.hadamardProd θ k₁.toCameronMartinStar
  let w₂ := P.hadamardProd θ k₂.toCameronMartinStar
  have hF_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure :=
    fun ρ _ ↦ by
      have hae : (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) =ᵐ[P.gbmpMeasure]
          fun x ↦ (ρ : ℂ) * (P.pwzIntegral w₁ x : ℂ) := by
        filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₁.toCameronMartinStar] with x hx
        simp only [F, P.pwzIntegral_smul_path, hx, w₁, Complex.ofReal_mul]
      exact ((P.memLp_ofReal_pwzIntegral w₁ 1).integrable le_rfl |>.const_mul _).congr hae.symm
  have hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x +
        α • P.gaussianPath k₂.toCameronMartinStar w₁.toPath)) 0 :=
    fun x ↦ P.example01_differentiableAt k₁ k₂ θ w₁ x
  have hvar_int : ∀ ρ : ℝ, 0 < ρ → Integrable (fun x ↦ P.firstVariation F
      k₁.toCameronMartinStar k₂.toCameronMartinStar (ρ • x) ((ρ • w₁).toPath)) P.gbmpMeasure :=
    fun ρ hρ ↦ (integrable_const ((ρ : ℂ) * (P.cameronMartinInner w₂ w₁ : ℂ))).congr
      ((P.example01_firstVariation_smul_ae k₁ k₂ θ w₁ hρ).mono fun _ hx ↦ hx.symm)
  have h1_has : P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x w₁.toPath)
      q (P.cameronMartinInner w₂ w₁ : ℂ) := by
    refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r hr ↦ ?_)
      (P.hasAnalyticScaledFeynmanIntegral_const _ q)
    filter_upwards [P.ae_hasPWZIntegral_gaussianPath θ k₁.toCameronMartinStar] with x hx
    rw [firstVariation_def, directionalFirstVariation_def, P.gaussianPath_smul_path,
      P.gaussianPath_toPath]
    have hx_sm : P.HasPWZIntegral θ (r • P.gaussianPath k₁.toCameronMartinStar x) :=
      (P.hasPWZIntegral_smul_path_iff θ hr.ne' _).mpr hx
    have hd := (P.hasDerivAt_pwzIntegral_add_smul θ (P.hadamardProd w₁ k₂.toCameronMartinStar)
      (r • P.gaussianPath k₁.toCameronMartinStar x)).deriv
    simp only [hx_sm, ↓reduceIte, P.cameronMartinInner_hadamardProd_right] at hd
    exact hd.symm
  have h3_has := P.example01_linear_feynman k₁ θ hq
  obtain ⟨hex, heq⟩ := P.cameronStorvick_corr_of_one_three k₁ k₂ θ F hF_int hdiff hvar_int hq
    ((P.existsAnalyticScaledFeynmanIntegral_iff _ _).mpr ⟨_, h1_has⟩)
    ((P.existsAnalyticFeynmanIntegral_iff _ _ _).mpr
      ((P.existsAnalyticScaledFeynmanIntegral_iff _ _).mpr
        ⟨_, (P.hasAnalyticFeynmanIntegral_iff _ _ _ _).mp h3_has⟩))
  rw [P.analyticScaledFeynmanIntegral_eq_of_has h1_has,
    P.analyticFeynmanIntegral_eq_of_has h3_has] at heq
  have hval : (Complex.I / (q : ℂ)) * (P.cameronMartinInner w₂ w₁ : ℂ) +
      (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
        (P.cameronMartinInner w₂ (CameronMartinSpace.driftElem P) : ℂ) *
        ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
          (P.cameronMartinInner w₁ (CameronMartinSpace.driftElem P) : ℂ)) =
      (Complex.I / (q : ℂ)) * (P.cameronMartinInner w₂ w₁ : ℂ) +
        (Complex.I / (q : ℂ)) *
          (P.cameronMartinInner w₂ (CameronMartinSpace.driftElem P) : ℂ) *
          (P.cameronMartinInner w₁ (CameronMartinSpace.driftElem P) : ℂ) := by
    have hsq := neg_I_mul_cpow_neg_half_sq hq
    calc (Complex.I / (q : ℂ)) * (P.cameronMartinInner w₂ w₁ : ℂ) +
          (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
            (P.cameronMartinInner w₂ (CameronMartinSpace.driftElem P) : ℂ) *
            ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
              (P.cameronMartinInner w₁ (CameronMartinSpace.driftElem P) : ℂ))
        = (Complex.I / (q : ℂ)) * (P.cameronMartinInner w₂ w₁ : ℂ) +
            ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
              (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2)) *
              (P.cameronMartinInner w₂ (CameronMartinSpace.driftElem P) : ℂ) *
              (P.cameronMartinInner w₁ (CameronMartinSpace.driftElem P) : ℂ) := by ring
      _ = _ := by rw [hsq]
  rw [← hval, ← heq]
  exact P.hasAnalyticScaledFeynmanIntegral_of_exists hex

/-- Quadratic generalized analytic Feynman integral `\eqref{eq:ex104}` (`main.tex` lines
1059--1075): `E_x^{anf_q}[(θ ⊙ k_2, x)^~ (θ ⊙ k_1, x)^~]` equals
`(i/q)(θ ⊙ k_2, θ ⊙ k_1)_{C'_{a,b}} + (i/q)(θ ⊙ k_2, a)_{C'_{a,b}}(θ ⊙ k_1, a)_{C'_{a,b}}`. -/
theorem example01_quadratic_feynman (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ (P.pwzIntegral (P.hadamardProd θ k₂.toCameronMartinStar) x : ℂ) *
        (P.pwzIntegral (P.hadamardProd θ k₁.toCameronMartinStar) x : ℂ)) q
      ((Complex.I / (q : ℂ)) *
          (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
            (P.hadamardProd θ k₁.toCameronMartinStar) : ℂ) +
        (Complex.I / (q : ℂ)) *
          (P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
            (CameronMartinSpace.driftElem P) : ℂ) *
          (P.cameronMartinInner (P.hadamardProd θ k₁.toCameronMartinStar)
            (CameronMartinSpace.driftElem P) : ℂ)) := by
  refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r _ ↦ ?_)
    (P.example01_quadratic_feynman_gaussianPath k₁ k₂ θ hq)
  filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₂.toCameronMartinStar,
    P.pwzIntegral_gaussianPath_ae θ k₁.toCameronMartinStar] with x hx₂ hx₁
  simp only [P.gaussianPath_smul_path, P.pwzIntegral_smul_path, hx₂, hx₁]

/-! ### 4. Example 5.2: General `m ≥ 3` recurrence relation (`main.tex` lines 1094--1168) -/

private lemma prod_fin_split_last {m : ℕ} (hm : 1 ≤ m) (g : Fin m → ℂ) :
    ∏ j : Fin m, g j = (∏ j : Fin (m - 1), g ⟨j.1, by omega⟩) * g ⟨m - 1, by omega⟩ := by
  have hm_eq : m = (m - 1) + 1 := by omega
  let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
  rw [← Equiv.prod_comp e g, Fin.prod_univ_castSucc]
  congr 1

/-- Everywhere differentiability along `\mathcal{Z}_{k_m}(w, ·)` in Example 5.2 (`main.tex`
lines 1094--1121). -/
theorem example02_differentiableAt {m : ℕ} (hm : 3 ≤ m) (k : Fin m → P.SuppStar)
    (θ w : P.CameronMartinSpace) (x : PathSpace P) :
    DifferentiableAt ℝ (fun α : ℝ ↦ ∏ j : Fin (m - 1),
      (P.pwzIntegral (P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar)
        (P.gaussianPath (CameronMartinStar.varStar P) x +
          α • P.gaussianPath (k ⟨m - 1, by omega⟩).toCameronMartinStar w.toPath) : ℂ)) 0 := by
  rw [P.gaussianPath_varStar, P.gaussianPath_toPath]
  exact P.differentiableAt_finsetProd_pwzIntegral Finset.univ
    (fun j : Fin (m - 1) ↦ P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar)
    (P.hadamardProd w (k ⟨m - 1, by omega⟩).toCameronMartinStar) x

/-- First variation identity `\eqref{eq:ex105}` in Example 5.2 (`main.tex` lines 1125--1136):
`δ F(\mathcal{Z}_b(x, ·) | \mathcal{Z}_{k_m}(θ, ·))` for
`F(x) = ∏_{j=1}^{m-1} (θ ⊙ k_j, x)^~`. -/
theorem example02_firstVariation_ae {m : ℕ} (hm : 3 ≤ m) (k : Fin m → P.SuppStar)
    (θ : P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.firstVariation (fun y ↦ ∏ j : Fin (m - 1),
          (P.pwzIntegral (P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar) y : ℂ))
          (CameronMartinStar.varStar P) (k ⟨m - 1, by omega⟩).toCameronMartinStar x θ.toPath =
        ∑ l : Fin (m - 1),
          (∏ j : Fin (m - 1), if j = l then 1
            else (P.pwzIntegral
              (P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar) x : ℂ)) *
            (P.cameronMartinInner
              (P.hadamardProd θ (k ⟨l.1, by omega⟩).toCameronMartinStar)
              (P.hadamardProd θ (k ⟨m - 1, by omega⟩).toCameronMartinStar) : ℂ) := by
  let w : Fin (m - 1) → P.CameronMartinSpace :=
    fun j ↦ P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar
  let u : P.CameronMartinSpace := P.hadamardProd θ (k ⟨m - 1, by omega⟩).toCameronMartinStar
  have hae := P.directionalFirstVariation_finsetProd_ae Finset.univ w u one_pos
  filter_upwards [hae] with x hx
  rw [firstVariation_def, P.gaussianPath_varStar, P.gaussianPath_toPath]
  have hx' : P.directionalFirstVariation (fun y ↦ ∏ j : Fin (m - 1), (P.pwzIntegral (w j) y : ℂ))
      x u.toPath = ∑ l : Fin (m - 1),
        (∏ j ∈ Finset.univ.erase l, (P.pwzIntegral (w j) x : ℂ)) *
          (P.cameronMartinInner (w l) u : ℂ) := by
    simpa only [one_smul, Complex.ofReal_one, one_mul] using hx
  rw [hx']
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [prod_erase_eq_prod_ite]

/-- Recurrence relation `\eqref{eq:ex106}` in Example 5.2 (`main.tex` lines 1146--1167) for
`E_x^{anf_q}[∏_{j=1}^m (θ ⊙ k_j, x)^~]`. -/
theorem example02_recurrence {m : ℕ} (hm : 3 ≤ m) (k : Fin m → P.SuppStar)
    (θ : P.CameronMartinSpace) {q : ℝ} (hq : q ≠ 0) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin m,
      (P.pwzIntegral (P.hadamardProd θ (k j).toCameronMartinStar) x : ℂ)) q ∧
    P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin m,
        (P.pwzIntegral (P.hadamardProd θ (k j).toCameronMartinStar) x : ℂ)) q =
      (Complex.I / (q : ℂ)) * ∑ l : Fin (m - 1),
        (P.cameronMartinInner
            (P.hadamardProd θ (k ⟨l.1, by omega⟩).toCameronMartinStar)
            (P.hadamardProd θ (k ⟨m - 1, by omega⟩).toCameronMartinStar) : ℂ) *
          P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin (m - 1),
            if j = l then 1
            else (P.pwzIntegral
              (P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar) x : ℂ)) q +
        (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
          (P.cameronMartinInner
            (P.hadamardProd θ (k ⟨m - 1, by omega⟩).toCameronMartinStar)
            (CameronMartinSpace.driftElem P) : ℂ) *
          P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin (m - 1),
            (P.pwzIntegral (P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar) x : ℂ))
            q := by
  let k₁ : P.SuppStar := SuppStar.varSupp P
  let k₂ : P.SuppStar := k ⟨m - 1, by omega⟩
  let w : Fin (m - 1) → P.CameronMartinSpace :=
    fun j ↦ P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar
  let u : P.CameronMartinSpace := P.hadamardProd θ k₂.toCameronMartinStar
  let F : PathSpace P → ℂ := fun x ↦ ∏ j : Fin (m - 1), (P.pwzIntegral (w j) x : ℂ)
  have hF_int : ∀ ρ : ℝ, 0 < ρ →
      Integrable (fun x ↦ F (ρ • P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure :=
    fun ρ _ ↦ by
      simp only [k₁, SuppStar.toStar_varSupp, P.gaussianPath_varStar]
      exact P.integrable_pwzMonomial_smul (m - 1) w ρ
  have hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x +
        α • P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0 := fun x ↦ by
    simp only [k₁, SuppStar.toStar_varSupp, P.hadamardProd_varStar]
    exact P.example02_differentiableAt hm k θ θ x
  have hvar_int : ∀ ρ : ℝ, 0 < ρ → Integrable (fun x ↦ P.firstVariation F
      k₁.toCameronMartinStar k₂.toCameronMartinStar (ρ • x)
      ((ρ • P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure := fun ρ hρ ↦ by
    simp only [k₁, SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
      P.hadamardProd_varStar, CameronMartinSpace.toPath_smul, P.gaussianPath_smul_path,
      P.gaussianPath_toPath]
    exact P.integrable_directionalFirstVariation_finsetProd Finset.univ w u hρ
  have hterm_has (l : Fin (m - 1)) :
      P.ExistsAnalyticScaledFeynmanIntegral
        (fun x ↦ ∏ j : Fin (m - 1), if j = l then 1 else (P.pwzIntegral (w j) x : ℂ)) q := by
    have hfun : (fun x ↦ ∏ j : Fin (m - 1), if j = l then 1 else (P.pwzIntegral (w j) x : ℂ)) =
        fun x ↦ ∏ j ∈ Finset.univ.erase l, (P.pwzIntegral (w j) x : ℂ) :=
      funext fun x ↦ (prod_erase_eq_prod_ite l fun j ↦ (P.pwzIntegral (w j) x : ℂ)).symm
    rw [hfun]
    exact (P.existsAnalyticScaledFeynmanIntegral_iff _ _).mpr
      ⟨_, P.hasAnalyticScaledFeynmanIntegral_pwzProd (Finset.univ.erase l) w hq⟩
  let G_l (l : Fin (m - 1)) (x : PathSpace P) : ℂ :=
    (P.cameronMartinInner (w l) u : ℂ) *
      ∏ j : Fin (m - 1), if j = l then 1 else (P.pwzIntegral (w j) x : ℂ)
  let val_l (l : Fin (m - 1)) : ℂ :=
    (P.cameronMartinInner (w l) u : ℂ) * P.analyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin (m - 1), if j = l then 1 else (P.pwzIntegral (w j) x : ℂ)) q
  have hsum_has : P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∑ l : Fin (m - 1), G_l l x) q (∑ l : Fin (m - 1), val_l l) :=
    P.hasAnalyticScaledFeynmanIntegral_finset_sum Finset.univ G_l val_l fun l _ ↦
      P.hasAnalyticScaledFeynmanIntegral_const_mul _
        (P.hasAnalyticScaledFeynmanIntegral_of_exists (hterm_has l))
  have h1_ae : ∀ r : ℝ, 0 < r → (fun x ↦ ∑ l : Fin (m - 1), G_l l (r • x)) =ᵐ[P.gbmpMeasure]
      fun x ↦ P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar (r • x)
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath := fun r hr ↦ by
    have hae := P.directionalFirstVariation_finsetProd_ae Finset.univ w u hr
    filter_upwards [hae] with x hx
    simp only [k₁, SuppStar.toStar_varSupp, firstVariation_def, P.gaussianPath_varStar,
      P.hadamardProd_varStar, P.gaussianPath_toPath]
    have hvar_eq : P.directionalFirstVariation F (r • x) u.toPath =
        (r : ℂ)⁻¹ * P.directionalFirstVariation F (r • x) (r • u.toPath) := by
      have hd1 := P.differentiableAt_finsetProd_pwzIntegral Finset.univ w u (r • x)
      have heq := P.directionalFirstVariation_smul_eq (F := F) hd1 r
      rw [heq, Complex.real_smul, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
    rw [hvar_eq, hx, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [G_l]; rw [prod_erase_eq_prod_ite, mul_comm]
  have h1_has : P.HasAnalyticScaledFeynmanIntegral (fun x ↦ P.firstVariation F
      k₁.toCameronMartinStar k₂.toCameronMartinStar x
      (P.hadamardProd θ k₁.toCameronMartinStar).toPath) q (∑ l : Fin (m - 1), val_l l) :=
    P.hasAnalyticScaledFeynmanIntegral_congr_ae h1_ae hsum_has
  have h3_has : P.ExistsAnalyticFeynmanIntegral k₁.toCameronMartinStar F q := by
    rw [show k₁.toCameronMartinStar = CameronMartinStar.varStar P from SuppStar.toStar_varSupp,
      P.existsAnalyticFeynmanIntegral_varStar]
    exact (P.existsAnalyticScaledFeynmanIntegral_iff _ _).mpr
      ⟨_, P.hasAnalyticScaledFeynmanIntegral_pwzMonomial (m - 1) w hq⟩
  obtain ⟨hex2, heq2⟩ := P.cameronStorvick_corr_of_one_three k₁ k₂ θ F hF_int hdiff hvar_int hq
    ((P.existsAnalyticScaledFeynmanIntegral_iff _ _).mpr ⟨_, h1_has⟩) h3_has
  let G₂ : PathSpace P → ℂ := fun x ↦ (P.pwzIntegral θ
    (P.gaussianPath k₂.toCameronMartinStar x) : ℂ) * F (P.gaussianPath k₁.toCameronMartinStar x)
  have hae2 : ∀ r : ℝ, 0 < r → (fun x ↦ G₂ (r • x)) =ᵐ[P.gbmpMeasure]
      fun x ↦ ∏ j : Fin m, (P.pwzIntegral (P.hadamardProd θ (k j).toCameronMartinStar)
        (r • x) : ℂ) := fun r _ ↦ by
    filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₂.toCameronMartinStar] with x hx
    dsimp only [G₂, F]
    rw [prod_fin_split_last (by omega) (fun j ↦ (P.pwzIntegral
      (P.hadamardProd θ (k j).toCameronMartinStar) (r • x) : ℂ))]
    simp only [k₁, SuppStar.toStar_varSupp, P.gaussianPath_varStar, P.gaussianPath_smul_path,
      P.pwzIntegral_smul_path, Complex.ofReal_mul, hx, w]
    rw [mul_comm]
  have hex_prod : P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin m,
      (P.pwzIntegral (P.hadamardProd θ (k j).toCameronMartinStar) x : ℂ)) q :=
    (P.existsAnalyticScaledFeynmanIntegral_congr_ae hae2).mp hex2
  refine ⟨hex_prod, ?_⟩
  rw [← P.analyticScaledFeynmanIntegral_congr_ae hae2]
  rw [heq2, P.analyticScaledFeynmanIntegral_eq_of_has h1_has,
    show k₁.toCameronMartinStar = CameronMartinStar.varStar P from SuppStar.toStar_varSupp,
    P.analyticFeynmanIntegral_varStar]

/-- Gaussian-path form of `\eqref{eq:ex106}` for
`E_x^{anf_q}[∏_{j=1}^m (θ, \mathcal{Z}_{k_j}(x, ·))^~]`. -/
theorem example02_recurrence_gaussianPath {m : ℕ} (hm : 3 ≤ m) (k : Fin m → P.SuppStar)
    (θ : P.CameronMartinSpace) {q : ℝ} (hq : q ≠ 0) :
    P.ExistsAnalyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin m,
      (P.pwzIntegral θ (P.gaussianPath (k j).toCameronMartinStar x) : ℂ)) q ∧
    P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin m,
        (P.pwzIntegral θ (P.gaussianPath (k j).toCameronMartinStar x) : ℂ)) q =
      (Complex.I / (q : ℂ)) * ∑ l : Fin (m - 1),
        (P.cameronMartinInner
            (P.hadamardProd θ (k ⟨l.1, by omega⟩).toCameronMartinStar)
            (P.hadamardProd θ (k ⟨m - 1, by omega⟩).toCameronMartinStar) : ℂ) *
          P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin (m - 1),
            if j = l then 1
            else (P.pwzIntegral
              (P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar) x : ℂ)) q +
        (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) *
          (P.cameronMartinInner
            (P.hadamardProd θ (k ⟨m - 1, by omega⟩).toCameronMartinStar)
            (CameronMartinSpace.driftElem P) : ℂ) *
          P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin (m - 1),
            (P.pwzIntegral (P.hadamardProd θ (k ⟨j.1, by omega⟩).toCameronMartinStar) x : ℂ))
            q := by
  have hrec := P.example02_recurrence hm k θ hq
  have hae : ∀ r : ℝ, 0 < r → (fun x ↦ ∏ j : Fin m,
      (P.pwzIntegral θ (P.gaussianPath (k j).toCameronMartinStar (r • x)) : ℂ)) =ᵐ[P.gbmpMeasure]
      fun x ↦ ∏ j : Fin m, (P.pwzIntegral
        (P.hadamardProd θ (k j).toCameronMartinStar) (r • x) : ℂ) := fun r _ ↦ by
    filter_upwards [ae_all_iff.mpr fun j : Fin m ↦
      P.pwzIntegral_gaussianPath_ae θ (k j).toCameronMartinStar] with x hx
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [P.gaussianPath_smul_path, P.pwzIntegral_smul_path, hx j]
  exact ⟨(P.existsAnalyticScaledFeynmanIntegral_congr_ae hae).mpr hrec.1,
    (P.analyticScaledFeynmanIntegral_congr_ae hae).trans hrec.2⟩

/-! ### 5. Remark 5.3: Explicit closed-form evaluations for `m = 3, 4, 5` (`main.tex` lines
1178--1239) -/

private lemma I_div_eq_cpow_neg_one {q : ℝ} (hq : q ≠ 0) :
    Complex.I / (q : ℂ) = (-Complex.I * (q : ℂ)) ^ (-1 : ℂ) := by
  rw [Complex.cpow_neg_one]
  exact (inv_eq_of_mul_eq_one_right <| by
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    calc (-Complex.I * (q : ℂ)) * (Complex.I / (q : ℂ))
        = (-Complex.I * Complex.I) * ((q : ℂ) / (q : ℂ)) := by ring
      _ = 1 := by simp [hq']).symm

private lemma cpow_neg_half_mul_I_div {q : ℝ} (hq : q ≠ 0) :
    (Complex.I / (q : ℂ)) * (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) =
      (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) := by
  have hz : -Complex.I * (q : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hq)
  rw [I_div_eq_cpow_neg_one hq, ← Complex.cpow_add _ _ hz]
  congr 1; ring

private lemma cpow_neg_half_mul_neg_three_halves {q : ℝ} (hq : q ≠ 0) :
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) =
      (-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) := by
  have hz : -Complex.I * (q : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hq)
  rw [← Complex.cpow_add _ _ hz]; congr 1; ring

private lemma I_div_mul_I_div {q : ℝ} (hq : q ≠ 0) :
    (Complex.I / (q : ℂ)) * (Complex.I / (q : ℂ)) =
      (-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) := by
  have hz : -Complex.I * (q : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hq)
  rw [I_div_eq_cpow_neg_one hq, ← Complex.cpow_add _ _ hz]
  congr 1; ring

private lemma I_div_mul_cpow_neg_three_halves {q : ℝ} (hq : q ≠ 0) :
    (Complex.I / (q : ℂ)) * (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) =
      (-Complex.I * (q : ℂ)) ^ (-(5 : ℂ) / 2) := by
  have hz : -Complex.I * (q : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hq)
  rw [I_div_eq_cpow_neg_one hq, ← Complex.cpow_add _ _ hz]
  congr 1; ring

private lemma cpow_neg_half_mul_neg_four_halves {q : ℝ} (hq : q ≠ 0) :
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * (-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) =
      (-Complex.I * (q : ℂ)) ^ (-(5 : ℂ) / 2) := by
  have hz : -Complex.I * (q : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hq)
  rw [← Complex.cpow_add _ _ hz]; congr 1; ring

/-- Remark 5.3 (`main.tex` lines 1178--1197), closed-form evaluation for `m = 3`. -/
theorem remark53_m3 (k : Fin 3 → P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    let u := fun j : Fin 3 ↦ P.hadamardProd θ (k j).toCameronMartinStar
    let σ := fun i j : Fin 3 ↦ (P.cameronMartinInner (u i) (u j) : ℂ)
    let c := fun i : Fin 3 ↦ (P.cameronMartinInner (u i) (CameronMartinSpace.driftElem P) : ℂ)
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral (u j) x : ℂ)) q
      ((-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2)) := by
  intro u σ c
  obtain ⟨hex, heq⟩ := P.example02_recurrence (m := 3) (by omega) k θ hq
  have hl0 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 2,
      if j = 0 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 1 := by
    have hfun : (fun x ↦ ∏ j : Fin 2, if j = 0 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) = fun x ↦ (P.pwzIntegral (u 1) x : ℂ) := by
      ext x; simp [Fin.prod_univ_two]
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.example01_linear_feynman_hadamard _ hq)]
  have hl1 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 2,
      if j = 1 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 0 := by
    have hfun : (fun x ↦ ∏ j : Fin 2, if j = 1 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) = fun x ↦ (P.pwzIntegral (u 0) x : ℂ) := by
      ext x; simp [Fin.prod_univ_two]
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.example01_linear_feynman_hadamard _ hq)]
  have h2 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 2,
      (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (Complex.I / (q : ℂ)) * σ 1 0 + (Complex.I / (q : ℂ)) * c 1 * c 0 := by
    have hfun : (fun x ↦ ∏ j : Fin 2, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ (P.pwzIntegral (u 1) x : ℂ) * (P.pwzIntegral (u 0) x : ℂ) := by
      ext x; simp [Fin.prod_univ_two]; ring
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has
      (P.example01_quadratic_feynman (k 0) (k 1) θ hq)]
  change P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral (u j) x : ℂ)) q =
    (Complex.I / (q : ℂ)) * ∑ l : Fin 2,
      σ ⟨l.1, by omega⟩ 2 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 2,
        if j = l then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 2 * P.analyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 2, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q at heq
  simp only [Fin.sum_univ_two] at heq
  change P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral (u j) x : ℂ)) q =
    (Complex.I / (q : ℂ)) * (σ 0 2 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 2,
      if j = 0 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
      σ 1 2 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 2,
      if j = 1 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q) +
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 2 * P.analyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 2, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q at heq
  rw [hl0, hl1, h2] at heq
  have hσ10 : σ 1 0 = σ 0 1 := by
    simp only [σ, P.cameronMartinInner_comm (u 1) (u 0)]
  have hval : (Complex.I / (q : ℂ)) *
      (σ 0 2 * ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 1) +
        σ 1 2 * ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 0)) +
      (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 2 *
        ((Complex.I / (q : ℂ)) * σ 1 0 + (Complex.I / (q : ℂ)) * c 1 * c 0) =
      (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2) := by
    rw [hσ10]
    have hpow := cpow_neg_half_mul_I_div hq
    calc _ = ((Complex.I / (q : ℂ)) * (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2)) *
              (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2) := by ring
      _ = _ := by rw [hpow]
  rw [← hval, ← heq]
  exact P.hasAnalyticScaledFeynmanIntegral_of_exists hex

/-- Remark 5.3 (`main.tex` lines 1185--1196), Gaussian-path evaluation for `m = 3`. -/
theorem remark53_m3_gaussianPath (k : Fin 3 → P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    let u := fun j : Fin 3 ↦ P.hadamardProd θ (k j).toCameronMartinStar
    let σ := fun i j : Fin 3 ↦ (P.cameronMartinInner (u i) (u j) : ℂ)
    let c := fun i : Fin 3 ↦ (P.cameronMartinInner (u i) (CameronMartinSpace.driftElem P) : ℂ)
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral θ (P.gaussianPath (k j).toCameronMartinStar x) : ℂ))
      q ((-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2)) := by
  refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r _ ↦ ?_) (P.remark53_m3 k θ hq)
  filter_upwards [ae_all_iff.mpr fun j : Fin 3 ↦
    P.pwzIntegral_gaussianPath_ae θ (k j).toCameronMartinStar] with x hx
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [P.gaussianPath_smul_path, P.pwzIntegral_smul_path, hx j]

/-- Remark 5.3 (`main.tex` lines 1198--1224), closed-form evaluation for `m = 4`. -/
theorem remark53_m4 (k : Fin 4 → P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    let u := fun j : Fin 4 ↦ P.hadamardProd θ (k j).toCameronMartinStar
    let σ := fun i j : Fin 4 ↦ (P.cameronMartinInner (u i) (u j) : ℂ)
    let c := fun i : Fin 4 ↦ (P.cameronMartinInner (u i) (CameronMartinSpace.driftElem P) : ℂ)
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 4, (P.pwzIntegral (u j) x : ℂ)) q
      ((-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) *
        (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
          σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
          σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
          c 0 * c 1 * c 2 * c 3)) := by
  intro u σ c
  obtain ⟨hex, heq⟩ := P.example02_recurrence (m := 4) (by omega) k θ hq
  have hl0 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
      if j = 0 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (Complex.I / (q : ℂ)) * σ 2 1 + (Complex.I / (q : ℂ)) * c 2 * c 1 := by
    have hfun : (fun x ↦ ∏ j : Fin 3, if j = 0 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ (P.pwzIntegral (u 2) x : ℂ) * (P.pwzIntegral (u 1) x : ℂ) := by
      ext x; simp [Fin.prod_univ_three]; ring
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has
      (P.example01_quadratic_feynman (k 1) (k 2) θ hq)]
  have hl1 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
      if j = 1 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (Complex.I / (q : ℂ)) * σ 2 0 + (Complex.I / (q : ℂ)) * c 2 * c 0 := by
    have hfun : (fun x ↦ ∏ j : Fin 3, if j = 1 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ (P.pwzIntegral (u 2) x : ℂ) * (P.pwzIntegral (u 0) x : ℂ) := by
      ext x; simp [Fin.prod_univ_three]; ring
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has
      (P.example01_quadratic_feynman (k 0) (k 2) θ hq)]
  have hl2 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
      if j = 2 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (Complex.I / (q : ℂ)) * σ 1 0 + (Complex.I / (q : ℂ)) * c 1 * c 0 := by
    have hfun : (fun x ↦ ∏ j : Fin 3, if j = 2 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ (P.pwzIntegral (u 1) x : ℂ) * (P.pwzIntegral (u 0) x : ℂ) := by
      ext x; simp [Fin.prod_univ_three]; ring
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has
      (P.example01_quadratic_feynman (k 0) (k 1) θ hq)]
  have h3 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
      (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2) := by
    have hfun : (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ ∏ j : Fin 3, (P.pwzIntegral (P.hadamardProd θ
          (![k 0, k 1, k 2] j).toCameronMartinStar) x : ℂ) := by
      ext x; refine Finset.prod_congr rfl fun j _ ↦ ?_; fin_cases j <;> rfl
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.remark53_m3 ![k 0, k 1, k 2] θ hq)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; rfl
  change P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4, (P.pwzIntegral (u j) x : ℂ)) q =
    (Complex.I / (q : ℂ)) * ∑ l : Fin 3,
      σ ⟨l.1, by omega⟩ 3 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
        if j = l then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 3 * P.analyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q at heq
  simp only [Fin.sum_univ_three] at heq
  change P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4, (P.pwzIntegral (u j) x : ℂ)) q =
    (Complex.I / (q : ℂ)) * (σ 0 3 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
      if j = 0 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
      σ 1 3 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
      if j = 1 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
      σ 2 3 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
      if j = 2 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q) +
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 3 * P.analyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q at heq
  rw [hl0, hl1, hl2, h3] at heq
  have hσ10 : σ 1 0 = σ 0 1 := by simp only [σ, P.cameronMartinInner_comm (u 1) (u 0)]
  have hσ20 : σ 2 0 = σ 0 2 := by simp only [σ, P.cameronMartinInner_comm (u 2) (u 0)]
  have hσ21 : σ 2 1 = σ 1 2 := by simp only [σ, P.cameronMartinInner_comm (u 2) (u 1)]
  have hval : (Complex.I / (q : ℂ)) *
      (σ 0 3 * ((Complex.I / (q : ℂ)) * σ 2 1 + (Complex.I / (q : ℂ)) * c 2 * c 1) +
        σ 1 3 * ((Complex.I / (q : ℂ)) * σ 2 0 + (Complex.I / (q : ℂ)) * c 2 * c 0) +
        σ 2 3 * ((Complex.I / (q : ℂ)) * σ 1 0 + (Complex.I / (q : ℂ)) * c 1 * c 0)) +
      (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 3 *
        ((-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
          (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2)) =
      (-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) *
        (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
          σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
          σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
          c 0 * c 1 * c 2 * c 3) := by
    rw [hσ10, hσ20, hσ21]
    have hA := I_div_mul_I_div hq
    have hB := cpow_neg_half_mul_neg_three_halves hq
    calc _ = ((Complex.I / (q : ℂ)) * (Complex.I / (q : ℂ))) *
            (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
              σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1) +
          ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2)) *
            (σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
              c 0 * c 1 * c 2 * c 3) := by ring
      _ = _ := by rw [hA, hB]; ring
  rw [← hval, ← heq]
  exact P.hasAnalyticScaledFeynmanIntegral_of_exists hex

/-- Remark 5.3 (`main.tex` lines 1203--1215), Gaussian-path evaluation for `m = 4`. -/
theorem remark53_m4_gaussianPath (k : Fin 4 → P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    let u := fun j : Fin 4 ↦ P.hadamardProd θ (k j).toCameronMartinStar
    let σ := fun i j : Fin 4 ↦ (P.cameronMartinInner (u i) (u j) : ℂ)
    let c := fun i : Fin 4 ↦ (P.cameronMartinInner (u i) (CameronMartinSpace.driftElem P) : ℂ)
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 4, (P.pwzIntegral θ (P.gaussianPath (k j).toCameronMartinStar x) : ℂ))
      q ((-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) *
        (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
          σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
          σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
          c 0 * c 1 * c 2 * c 3)) := by
  refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r _ ↦ ?_) (P.remark53_m4 k θ hq)
  filter_upwards [ae_all_iff.mpr fun j : Fin 4 ↦
    P.pwzIntegral_gaussianPath_ae θ (k j).toCameronMartinStar] with x hx
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [P.gaussianPath_smul_path, P.pwzIntegral_smul_path, hx j]

/-- Remark 5.3 (`main.tex` lines 1225--1238), closed-form evaluation for `m = 5`. -/
theorem remark53_m5 (k : Fin 5 → P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    let u := fun j : Fin 5 ↦ P.hadamardProd θ (k j).toCameronMartinStar
    let σ := fun i j : Fin 5 ↦ (P.cameronMartinInner (u i) (u j) : ℂ)
    let c := fun i : Fin 5 ↦ (P.cameronMartinInner (u i) (CameronMartinSpace.driftElem P) : ℂ)
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 5, (P.pwzIntegral (u j) x : ℂ)) q
      ((-Complex.I * (q : ℂ)) ^ (-(5 : ℂ) / 2) *
        (σ 0 4 * (σ 1 2 * c 3 + σ 1 3 * c 2 + σ 2 3 * c 1 + c 1 * c 2 * c 3) +
          σ 1 4 * (σ 0 2 * c 3 + σ 0 3 * c 2 + σ 2 3 * c 0 + c 0 * c 2 * c 3) +
          σ 2 4 * (σ 0 1 * c 3 + σ 0 3 * c 1 + σ 1 3 * c 0 + c 0 * c 1 * c 3) +
          σ 3 4 * (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2) +
          c 4 * (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
            σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
            σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
            c 0 * c 1 * c 2 * c 3))) := by
  intro u σ c
  obtain ⟨hex, heq⟩ := P.example02_recurrence (m := 5) (by omega) k θ hq
  let k4 : Fin 4 → P.SuppStar := ![k 0, k 1, k 2, k 3]
  have hk4 (j : Fin 4) : k4 j = k ⟨j.1, by omega⟩ := by fin_cases j <;> rfl
  have hl0 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 0 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 1 2 * c 3 + σ 1 3 * c 2 + σ 2 3 * c 1 + c 1 * c 2 * c 3) := by
    have hfun : (fun x ↦ ∏ j : Fin 4, if j = 0 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ ∏ j : Fin 3, (P.pwzIntegral
          (P.hadamardProd θ (![k 1, k 2, k 3] j).toCameronMartinStar) x : ℂ) := by
      ext x; simp [Fin.prod_univ_four, Fin.prod_univ_three, u]
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.remark53_m3 ![k 1, k 2, k 3] θ hq)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; rfl
  have hl1 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 1 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 0 2 * c 3 + σ 0 3 * c 2 + σ 2 3 * c 0 + c 0 * c 2 * c 3) := by
    have hfun : (fun x ↦ ∏ j : Fin 4, if j = 1 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ ∏ j : Fin 3, (P.pwzIntegral
          (P.hadamardProd θ (![k 0, k 2, k 3] j).toCameronMartinStar) x : ℂ) := by
      ext x; simp [Fin.prod_univ_four, Fin.prod_univ_three, u]
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.remark53_m3 ![k 0, k 2, k 3] θ hq)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; rfl
  have hl2 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 2 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 0 1 * c 3 + σ 0 3 * c 1 + σ 1 3 * c 0 + c 0 * c 1 * c 3) := by
    have hfun : (fun x ↦ ∏ j : Fin 4, if j = 2 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ ∏ j : Fin 3, (P.pwzIntegral
          (P.hadamardProd θ (![k 0, k 1, k 3] j).toCameronMartinStar) x : ℂ) := by
      ext x; simp [Fin.prod_univ_four, Fin.prod_univ_three, u]
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.remark53_m3 ![k 0, k 1, k 3] θ hq)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; rfl
  have hl3 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 3 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
        (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2) := by
    have hfun : (fun x ↦ ∏ j : Fin 4, if j = 3 then (1 : ℂ) else
        (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ ∏ j : Fin 3, (P.pwzIntegral
          (P.hadamardProd θ (![k 0, k 1, k 2] j).toCameronMartinStar) x : ℂ) := by
      ext x; simp [Fin.prod_univ_four, Fin.prod_univ_three, u]
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.remark53_m3 ![k 0, k 1, k 2] θ hq)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; rfl
  have h4 : P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q =
      (-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) *
        (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
          σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
          σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
          c 0 * c 1 * c 2 * c 3) := by
    have hfun : (fun x ↦ ∏ j : Fin 4, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) =
        fun x ↦ ∏ j : Fin 4, (P.pwzIntegral
          (P.hadamardProd θ (k4 j).toCameronMartinStar) x : ℂ) := by
      ext x; refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [hk4 j]
    rw [hfun, P.analyticScaledFeynmanIntegral_eq_of_has (P.remark53_m4 k4 θ hq)]
    simp only [k4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]; rfl
  change P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 5, (P.pwzIntegral (u j) x : ℂ)) q =
    (Complex.I / (q : ℂ)) * ∑ l : Fin 4,
      σ ⟨l.1, by omega⟩ 4 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
        if j = l then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 4 * P.analyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 4, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q at heq
  simp only [Fin.sum_univ_four] at heq
  change P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 5, (P.pwzIntegral (u j) x : ℂ)) q =
    (Complex.I / (q : ℂ)) * (σ 0 4 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 0 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
      σ 1 4 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 1 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
      σ 2 4 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 2 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q +
      σ 3 4 * P.analyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
      if j = 3 then 1 else (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q) +
    (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 4 * P.analyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 4, (P.pwzIntegral (u ⟨j.1, by omega⟩) x : ℂ)) q at heq
  rw [hl0, hl1, hl2, hl3, h4] at heq
  have hval : (Complex.I / (q : ℂ)) *
      (σ 0 4 * ((-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
          (σ 1 2 * c 3 + σ 1 3 * c 2 + σ 2 3 * c 1 + c 1 * c 2 * c 3)) +
        σ 1 4 * ((-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
          (σ 0 2 * c 3 + σ 0 3 * c 2 + σ 2 3 * c 0 + c 0 * c 2 * c 3)) +
        σ 2 4 * ((-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
          (σ 0 1 * c 3 + σ 0 3 * c 1 + σ 1 3 * c 0 + c 0 * c 1 * c 3)) +
        σ 3 4 * ((-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2) *
          (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2))) +
      (-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * c 4 *
        ((-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) *
          (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
            σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
            σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
            c 0 * c 1 * c 2 * c 3)) =
      (-Complex.I * (q : ℂ)) ^ (-(5 : ℂ) / 2) *
        (σ 0 4 * (σ 1 2 * c 3 + σ 1 3 * c 2 + σ 2 3 * c 1 + c 1 * c 2 * c 3) +
          σ 1 4 * (σ 0 2 * c 3 + σ 0 3 * c 2 + σ 2 3 * c 0 + c 0 * c 2 * c 3) +
          σ 2 4 * (σ 0 1 * c 3 + σ 0 3 * c 1 + σ 1 3 * c 0 + c 0 * c 1 * c 3) +
          σ 3 4 * (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2) +
          c 4 * (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
            σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
            σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
            c 0 * c 1 * c 2 * c 3)) := by
    have hA := I_div_mul_cpow_neg_three_halves hq
    have hB := cpow_neg_half_mul_neg_four_halves hq
    calc _ = ((Complex.I / (q : ℂ)) * (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2)) *
            (σ 0 4 * (σ 1 2 * c 3 + σ 1 3 * c 2 + σ 2 3 * c 1 + c 1 * c 2 * c 3) +
              σ 1 4 * (σ 0 2 * c 3 + σ 0 3 * c 2 + σ 2 3 * c 0 + c 0 * c 2 * c 3) +
              σ 2 4 * (σ 0 1 * c 3 + σ 0 3 * c 1 + σ 1 3 * c 0 + c 0 * c 1 * c 3) +
              σ 3 4 * (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2)) +
          ((-Complex.I * (q : ℂ)) ^ (-(1 : ℂ) / 2) * (-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2)) *
            (c 4 * (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
              σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
              σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
              c 0 * c 1 * c 2 * c 3)) := by ring
      _ = _ := by rw [hA, hB]; ring
  rw [← hval, ← heq]
  exact P.hasAnalyticScaledFeynmanIntegral_of_exists hex

/-- Remark 5.3 (`main.tex` line 1228), Gaussian-path evaluation for `m = 5`. -/
theorem remark53_m5_gaussianPath (k : Fin 5 → P.SuppStar) (θ : P.CameronMartinSpace) {q : ℝ}
    (hq : q ≠ 0) :
    let u := fun j : Fin 5 ↦ P.hadamardProd θ (k j).toCameronMartinStar
    let σ := fun i j : Fin 5 ↦ (P.cameronMartinInner (u i) (u j) : ℂ)
    let c := fun i : Fin 5 ↦ (P.cameronMartinInner (u i) (CameronMartinSpace.driftElem P) : ℂ)
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 5, (P.pwzIntegral θ (P.gaussianPath (k j).toCameronMartinStar x) : ℂ))
      q ((-Complex.I * (q : ℂ)) ^ (-(5 : ℂ) / 2) *
        (σ 0 4 * (σ 1 2 * c 3 + σ 1 3 * c 2 + σ 2 3 * c 1 + c 1 * c 2 * c 3) +
          σ 1 4 * (σ 0 2 * c 3 + σ 0 3 * c 2 + σ 2 3 * c 0 + c 0 * c 2 * c 3) +
          σ 2 4 * (σ 0 1 * c 3 + σ 0 3 * c 1 + σ 1 3 * c 0 + c 0 * c 1 * c 3) +
          σ 3 4 * (σ 0 1 * c 2 + σ 0 2 * c 1 + σ 1 2 * c 0 + c 0 * c 1 * c 2) +
          c 4 * (σ 0 3 * σ 1 2 + σ 1 3 * σ 0 2 + σ 2 3 * σ 0 1 +
            σ 0 3 * c 1 * c 2 + σ 1 3 * c 0 * c 2 + σ 2 3 * c 0 * c 1 +
            σ 0 1 * c 2 * c 3 + σ 0 2 * c 1 * c 3 + σ 1 2 * c 0 * c 3 +
            c 0 * c 1 * c 2 * c 3))) := by
  refine P.hasAnalyticScaledFeynmanIntegral_congr_ae (fun r _ ↦ ?_) (P.remark53_m5 k θ hq)
  filter_upwards [ae_all_iff.mpr fun j : Fin 5 ↦
    P.pwzIntegral_gaussianPath_ae θ (k j).toCameronMartinStar] with x hx
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [P.gaussianPath_smul_path, P.pwzIntegral_smul_path, hx j]

end GBMPParams

/-! ### 6. Non-degenerate domain instantiations and classical Wiener specialization -/

private lemma quadratic_deriv : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
  ext t
  exact (by simpa using (hasDerivAt_id t).fun_pow 2 :
    HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).deriv

/-- Non-degenerate generalized Brownian motion space `(T = 1, a(t) = t^2, b(t) = t + t^2)` on
`[0, 1]`, with strictly positive variance derivative `b'(t) = 1 + 2t` and nonvanishing drift
`a'(t) = 2t`. -/
noncomputable def nonemptyQuadraticGBMP : GBMPParams where
  T := 1
  hT := one_pos
  a := fun t ↦ t ^ 2
  b := fun t ↦ t + t ^ 2
  ha_ac := (contDiffOn_id.pow 2).absolutelyContinuousOnInterval
  ha_zero := by norm_num
  ha_L2 := by
    rw [quadratic_deriv]
    have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hc : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id
    refine memLp_of_bounded (a := 0) (b := 2) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [mem_Icc]
      change 0 ≤ 2 * t ∧ 2 * t ≤ 2
      constructor <;> linarith [ht.1, ht.2]) hc.aestronglyMeasurable 2
  ha_var := by
    rw [quadratic_deriv]
    exact (((continuous_const.mul continuous_id).pow 2).mul
      (continuous_const.mul continuous_id).abs).continuousOn.integrableOn_Icc
  hb_c1 := contDiffOn_id.add (contDiffOn_id.pow 2)
  hb_zero := by norm_num
  hb_deriv_pos t ht := by
    have hd : HasDerivAt (fun s : ℝ ↦ s + s ^ 2) (1 + 2 * t) t := by
      simpa using (hasDerivAt_id t).fun_add ((hasDerivAt_id t).fun_pow 2)
    rw [(hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc one_pos t ht)]
    linarith [ht.1]

@[simp, grind =]
theorem nonemptyQuadraticGBMP_T : nonemptyQuadraticGBMP.T = 1 := by rfl

@[simp, grind =]
theorem nonemptyQuadraticGBMP_a_apply (t : ℝ) : nonemptyQuadraticGBMP.a t = t ^ 2 := by rfl

@[simp, grind =]
theorem nonemptyQuadraticGBMP_b_apply (t : ℝ) : nonemptyQuadraticGBMP.b t = t + t ^ 2 := by rfl

theorem nonemptyQuadraticGBMP_deriv_a (t : ℝ) :
    deriv nonemptyQuadraticGBMP.a t = 2 * t := by
  change deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t
  rw [quadratic_deriv]

theorem nonemptyQuadraticGBMP_bDeriv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nonemptyQuadraticGBMP.bDeriv t = 1 + 2 * t := by
  rw [GBMPParams.bDeriv_apply]
  change derivWithin (fun s : ℝ ↦ s + s ^ 2) (Icc 0 1) t = 1 + 2 * t
  have hd : HasDerivAt (fun s : ℝ ↦ s + s ^ 2) (1 + 2 * t) t := by
    simpa using (hasDerivAt_id t).fun_add ((hasDerivAt_id t).fun_pow 2)
  exact (hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc one_pos t ht)

/-- Non-constant element `k₂ ∈ \mathrm{Supp}_{C^*_{a,b}}[0, 1]` on `nonemptyQuadraticGBMP` with
kernel `Dk₂(t) = 1 + t`. -/
noncomputable def nonemptyQuadraticK₂ : nonemptyQuadraticGBMP.SuppStar where
  toCameronMartinStar := GBMPParams.CameronMartinStar.ofKernel (fun t ↦ 1 + t) (by
    refine (GBMPParams.isPiecewiseContBVOn_iff (P := nonemptyQuadraticGBMP)).mpr ⟨?_, ⟨∅, ?_⟩⟩
    · rw [nonemptyQuadraticGBMP_T]
      have hmono : MonotoneOn (fun t : ℝ ↦ 1 + t) (Icc 0 1) :=
        fun _ _ _ _ hxy ↦ by linarith
      exact hmono.boundedVariationOn (C := 2) fun t ht ↦ by
        rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    · rw [nonemptyQuadraticGBMP_T]
      exact (continuousOn_const.add continuousOn_id))
  dk_ae_ne_zero := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [nonemptyQuadraticGBMP_T] at ht
    rw [GBMPParams.CameronMartinStar.dk_ofKernel]
    linarith [ht.1]

@[simp, grind =]
theorem nonemptyQuadraticK₂_dk (t : ℝ) : nonemptyQuadraticK₂.dk t = 1 + t := by
  change (GBMPParams.CameronMartinStar.ofKernel (fun s : ℝ ↦ 1 + s) _).dk t = 1 + t
  rw [GBMPParams.CameronMartinStar.dk_ofKernel]

private lemma integral_Icc_zero_one_eq {f F : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (f t) t) (hf : ContinuousOn f (Icc 0 1)) :
    ∫ t in Icc (0 : ℝ) 1, f t = F 1 - F 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [← uIcc_of_le zero_le_one] at hf
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd t (by simpa [uIcc_of_le zero_le_one] using ht)) hf.intervalIntegrable

/-- Exact Cameron--Martin inner products on `nonemptyQuadraticGBMP`:
`(varElem ⊙ k₂, a) = 5 / 3`, `(varElem, a) = 1`, `(varElem, varElem ⊙ k₂) = 19 / 6`, and
`‖varElem‖² = 2`. -/
theorem nonemptyQuadraticGBMP_driftInner_eq :
    let P := nonemptyQuadraticGBMP
    let θ := GBMPParams.CameronMartinSpace.varElem P
    let k₂ := nonemptyQuadraticK₂
    P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
        (GBMPParams.CameronMartinSpace.driftElem P) = 5 / 3 ∧
      P.cameronMartinInner θ (GBMPParams.CameronMartinSpace.driftElem P) = 1 ∧
      P.cameronMartinInner θ (P.hadamardProd θ k₂.toCameronMartinStar) = 19 / 6 ∧
      P.cameronMartinNormSq θ = 2 := by
  intro P θ k₂
  have h1 : P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
      (GBMPParams.CameronMartinSpace.driftElem P) = 5 / 3 := by
    rw [P.driftInner_hadamardProd]
    have hae : ∀ᵐ t ∂volume, t ∈ Icc 0 P.T →
        θ.derivOp t * k₂.toCameronMartinStar.dk t * deriv P.a t = (1 + t) * (2 * t) := by
      refine (ae_restrict_iff' measurableSet_Icc).mp ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [GBMPParams.CameronMartinSpace.derivOp_varElem_eq_one ht, one_mul,
        nonemptyQuadraticGBMP_deriv_a]
      change nonemptyQuadraticK₂.dk t * (2 * t) = (1 + t) * (2 * t)
      rw [nonemptyQuadraticK₂_dk]
    rw [setIntegral_congr_ae measurableSet_Icc hae, nonemptyQuadraticGBMP_T]
    have hint := integral_Icc_zero_one_eq (f := fun t : ℝ ↦ (1 + t) * (2 * t))
      (F := fun t : ℝ ↦ t ^ 2 + (2 / 3 : ℝ) * t ^ 3)
      (fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 + (2 / 3 : ℝ) * s ^ 3) _ t :=
          ((hasDerivAt_id t).fun_pow 2).fun_add
            (((hasDerivAt_id t).fun_pow 3).const_mul (2 / 3 : ℝ))
        exact hd.congr_deriv (by simp only [id_eq]; norm_num; ring))
      ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.mul continuousOn_id))
    rw [hint]; norm_num
  have h2 : P.cameronMartinInner θ (GBMPParams.CameronMartinSpace.driftElem P) = 1 := by
    rw [P.cameronMartinInner_driftElem]
    have hae : ∀ᵐ t ∂volume, t ∈ Icc 0 P.T → θ.derivOp t * deriv P.a t = 2 * t := by
      refine (ae_restrict_iff' measurableSet_Icc).mp ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [GBMPParams.CameronMartinSpace.derivOp_varElem_eq_one ht, one_mul,
        nonemptyQuadraticGBMP_deriv_a]
    rw [setIntegral_congr_ae measurableSet_Icc hae, nonemptyQuadraticGBMP_T]
    have hint := integral_Icc_zero_one_eq (f := fun t : ℝ ↦ 2 * t) (F := fun t : ℝ ↦ t ^ 2)
      (fun t _ ↦ by simpa using (hasDerivAt_id t).fun_pow 2)
      (continuousOn_const.mul continuousOn_id)
    rw [hint]; norm_num
  have h3 : P.cameronMartinInner θ (P.hadamardProd θ k₂.toCameronMartinStar) = 19 / 6 := by
    rw [GBMPParams.cameronMartinInner_def, P.integral_bMeasure]
    have hae_had := (ae_restrict_iff' measurableSet_Icc).mp
      (P.derivOp_hadamardProd_ae_eq θ k₂.toCameronMartinStar)
    refine (setIntegral_congr_ae (g := fun t : ℝ ↦ (1 + 2 * t) * (1 + t))
      measurableSet_Icc ?_).trans ?_
    · filter_upwards [hae_had] with t ht ht_icc
      have ht_one : t ∈ Icc (0 : ℝ) 1 := by rwa [← nonemptyQuadraticGBMP_T]
      rw [ht ht_icc, smul_eq_mul, GBMPParams.CameronMartinSpace.derivOp_varElem_eq_one ht_icc,
        one_mul, one_mul, nonemptyQuadraticGBMP_bDeriv ht_one]
      change (1 + 2 * t) * nonemptyQuadraticK₂.dk t = (1 + 2 * t) * (1 + t)
      rw [nonemptyQuadraticK₂_dk]
    · rw [nonemptyQuadraticGBMP_T]
      have hint := integral_Icc_zero_one_eq (f := fun t : ℝ ↦ (1 + 2 * t) * (1 + t))
        (F := fun t : ℝ ↦ t + (3 / 2 : ℝ) * t ^ 2 + (2 / 3 : ℝ) * t ^ 3)
        (fun t _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ s + (3 / 2 : ℝ) * s ^ 2 + (2 / 3 : ℝ) * s ^ 3) _ t :=
            ((hasDerivAt_id t).fun_add
              (((hasDerivAt_id t).fun_pow 2).const_mul (3 / 2 : ℝ))).fun_add
              (((hasDerivAt_id t).fun_pow 3).const_mul (2 / 3 : ℝ))
          exact hd.congr_deriv (by simp only [id_eq]; norm_num; ring))
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
          (continuousOn_const.add continuousOn_id))
      rw [hint]; norm_num
  have h4 : P.cameronMartinNormSq θ = 2 := by
    rw [GBMPParams.cameronMartinNormSq_def, GBMPParams.cameronMartinInner_def, P.integral_bMeasure]
    have hae : ∀ᵐ t ∂volume, t ∈ Icc 0 P.T →
        P.bDeriv t • (θ.derivOp t * θ.derivOp t) = 1 + 2 * t := by
      refine (ae_restrict_iff' measurableSet_Icc).mp ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht_one : t ∈ Icc (0 : ℝ) 1 := by rwa [← nonemptyQuadraticGBMP_T]
      rw [GBMPParams.CameronMartinSpace.derivOp_varElem_eq_one ht, smul_eq_mul,
        nonemptyQuadraticGBMP_bDeriv ht_one, mul_one, mul_one]
    rw [setIntegral_congr_ae measurableSet_Icc hae, nonemptyQuadraticGBMP_T]
    have hint := integral_Icc_zero_one_eq (f := fun t : ℝ ↦ 1 + 2 * t)
      (F := fun t : ℝ ↦ t + t ^ 2)
      (fun t _ ↦ by simpa using (hasDerivAt_id t).fun_add ((hasDerivAt_id t).fun_pow 2))
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    rw [hint]; norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- Joint satisfaction of the repaired Theorem 4.3 `(1) & (2) ⇒ (3)` non-orthogonality hypothesis
`(θ ⊙ k₂, a)_{C'_{a,b}} ≠ 0` on `nonemptyQuadraticGBMP`. -/
theorem nonemptyQuadraticGBMP_driftInner_ne_zero :
    nonemptyQuadraticGBMP.cameronMartinInner
      (nonemptyQuadraticGBMP.hadamardProd
        (GBMPParams.CameronMartinSpace.varElem nonemptyQuadraticGBMP)
        nonemptyQuadraticK₂.toCameronMartinStar)
      (GBMPParams.CameronMartinSpace.driftElem nonemptyQuadraticGBMP) ≠ 0 := by
  rw [nonemptyQuadraticGBMP_driftInner_eq.1]
  norm_num

/-- Non-degenerate concrete evaluation of Example 5.1 (`example01_quadratic_feynman`) on
`nonemptyQuadraticGBMP`: `E_x^{anf_q}[(θ ⊙ k₂, x)^~ (θ ⊙ k₁, x)^~] = (29 / 6) * (i / q)`. -/
theorem nonemptyQuadraticGBMP_example01_quadratic {q : ℝ} (hq : q ≠ 0) :
    let P := nonemptyQuadraticGBMP
    let θ := GBMPParams.CameronMartinSpace.varElem P
    let k₁ := GBMPParams.SuppStar.varSupp P
    let k₂ := nonemptyQuadraticK₂
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ (P.pwzIntegral (P.hadamardProd θ k₂.toCameronMartinStar) x : ℂ) *
        (P.pwzIntegral (P.hadamardProd θ k₁.toCameronMartinStar) x : ℂ)) q
      ((29 / 6 : ℂ) * (Complex.I / (q : ℂ))) := by
  intro P θ k₁ k₂
  have hq_thm := P.example01_quadratic_feynman k₁ k₂ θ hq
  obtain ⟨h1, h2, h3, _⟩ := nonemptyQuadraticGBMP_driftInner_eq
  have h1' : P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
      (P.hadamardProd θ k₁.toCameronMartinStar) = 19 / 6 := by
    simpa [k₁, GBMPParams.SuppStar.toStar_varSupp, P.hadamardProd_varStar,
      P.cameronMartinInner_comm] using h3
  have h2' : P.cameronMartinInner (P.hadamardProd θ k₁.toCameronMartinStar)
      (GBMPParams.CameronMartinSpace.driftElem P) = 1 := by
    simpa [k₁, GBMPParams.SuppStar.toStar_varSupp, P.hadamardProd_varStar] using h2
  rw [h1', h1, h2'] at hq_thm
  convert hq_thm using 1
  push_cast; ring

/-- Non-degenerate concrete evaluation of Remark 5.3 (`m = 3`) on `nonemptyQuadraticGBMP` for
`k = ![varSupp, varSupp, nonemptyQuadraticK₂]`, yielding
`(34 / 3) * (-i q)^{-3 / 2}`. -/
theorem nonemptyQuadraticGBMP_remark53_m3 {q : ℝ} (hq : q ≠ 0) :
    let P := nonemptyQuadraticGBMP
    let θ := GBMPParams.CameronMartinSpace.varElem P
    let k : Fin 3 → P.SuppStar :=
      ![GBMPParams.SuppStar.varSupp P, GBMPParams.SuppStar.varSupp P, nonemptyQuadraticK₂]
    P.HasAnalyticScaledFeynmanIntegral
      (fun x ↦ ∏ j : Fin 3, (P.pwzIntegral
        (P.hadamardProd θ (k j).toCameronMartinStar) x : ℂ)) q
      ((34 / 3 : ℂ) * (-Complex.I * (q : ℂ)) ^ (-(3 : ℂ) / 2)) := by
  intro P θ k
  have hm3 := P.remark53_m3 k θ hq
  obtain ⟨h1, h2, h3, h4⟩ := nonemptyQuadraticGBMP_driftInner_eq
  have hs01 : P.cameronMartinInner (P.hadamardProd θ (k 0).toCameronMartinStar)
      (P.hadamardProd θ (k 1).toCameronMartinStar) = 2 := by
    simpa [k, GBMPParams.SuppStar.toStar_varSupp, P.hadamardProd_varStar,
      GBMPParams.cameronMartinInner_self] using h4
  have hs02 : P.cameronMartinInner (P.hadamardProd θ (k 0).toCameronMartinStar)
      (P.hadamardProd θ (k 2).toCameronMartinStar) = 19 / 6 := by
    simpa [k, GBMPParams.SuppStar.toStar_varSupp, P.hadamardProd_varStar] using h3
  have hs12 : P.cameronMartinInner (P.hadamardProd θ (k 1).toCameronMartinStar)
      (P.hadamardProd θ (k 2).toCameronMartinStar) = 19 / 6 := by
    simpa [k, GBMPParams.SuppStar.toStar_varSupp, P.hadamardProd_varStar] using h3
  have hc0 : P.cameronMartinInner (P.hadamardProd θ (k 0).toCameronMartinStar)
      (GBMPParams.CameronMartinSpace.driftElem P) = 1 := by
    simpa [k, GBMPParams.SuppStar.toStar_varSupp, P.hadamardProd_varStar] using h2
  have hc1 : P.cameronMartinInner (P.hadamardProd θ (k 1).toCameronMartinStar)
      (GBMPParams.CameronMartinSpace.driftElem P) = 1 := by
    simpa [k, GBMPParams.SuppStar.toStar_varSupp, P.hadamardProd_varStar] using h2
  have hc2 : P.cameronMartinInner (P.hadamardProd θ (k 2).toCameronMartinStar)
      (GBMPParams.CameronMartinSpace.driftElem P) = 5 / 3 := by
    simpa [k] using h1
  convert hm3 using 1
  simp only [hs01, hs02, hs12, hc0, hc1, hc2]
  push_cast; ring

/-- Classical Wiener space (`wienerUnitParams`, `a = 0`, `b(t) = t` on `[0, 1]`) specialization
of Example 5.1 (`example01_linear_feynman`, `example01_quadratic_feynman`): drift terms vanish. -/
theorem wienerUnitParams_example01 (k₁ k₂ : wienerUnitParams.SuppStar)
    (θ : wienerUnitParams.CameronMartinSpace) {q : ℝ} (hq : q ≠ 0) :
    wienerUnitParams.HasAnalyticFeynmanIntegral k₁.toCameronMartinStar
        (fun x ↦ (wienerUnitParams.pwzIntegral θ x : ℂ)) q 0 ∧
      wienerUnitParams.HasAnalyticScaledFeynmanIntegral
        (fun x ↦ (wienerUnitParams.pwzIntegral
            (wienerUnitParams.hadamardProd θ k₂.toCameronMartinStar) x : ℂ) *
          (wienerUnitParams.pwzIntegral
            (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar) x : ℂ)) q
        ((Complex.I / (q : ℂ)) * (wienerUnitParams.cameronMartinInner
          (wienerUnitParams.hadamardProd θ k₂.toCameronMartinStar)
          (wienerUnitParams.hadamardProd θ k₁.toCameronMartinStar) : ℂ)) := by
  have hlin := wienerUnitParams.example01_linear_feynman k₁ θ hq
  have hquad := wienerUnitParams.example01_quadratic_feynman k₁ k₂ θ hq
  simp only [wienerUnitParams_driftInner_eq_zero, Complex.ofReal_zero, mul_zero,
    add_zero] at hlin hquad
  exact ⟨hlin, hquad⟩

/-- Classical Wiener space (`wienerUnitParams`) specialization of Remark 5.3 (`m = 3` and `m = 4`):
all odd centered moments vanish and the 4th moment reduces to the 3-term Isserlis pairing sum. -/
theorem wienerUnitParams_remark53 (θ : wienerUnitParams.CameronMartinSpace) {q : ℝ} (hq : q ≠ 0)
    (k₃ : Fin 3 → wienerUnitParams.SuppStar) (k₄ : Fin 4 → wienerUnitParams.SuppStar) :
    wienerUnitParams.HasAnalyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 3,
        (wienerUnitParams.pwzIntegral
          (wienerUnitParams.hadamardProd θ (k₃ j).toCameronMartinStar) x : ℂ)) q 0 ∧
      wienerUnitParams.HasAnalyticScaledFeynmanIntegral (fun x ↦ ∏ j : Fin 4,
          (wienerUnitParams.pwzIntegral
            (wienerUnitParams.hadamardProd θ (k₄ j).toCameronMartinStar) x : ℂ)) q
        ((-Complex.I * (q : ℂ)) ^ (-(4 : ℂ) / 2) *
          ((wienerUnitParams.cameronMartinInner
              (wienerUnitParams.hadamardProd θ (k₄ 0).toCameronMartinStar)
              (wienerUnitParams.hadamardProd θ (k₄ 3).toCameronMartinStar) : ℂ) *
            (wienerUnitParams.cameronMartinInner
              (wienerUnitParams.hadamardProd θ (k₄ 1).toCameronMartinStar)
              (wienerUnitParams.hadamardProd θ (k₄ 2).toCameronMartinStar) : ℂ) +
            (wienerUnitParams.cameronMartinInner
              (wienerUnitParams.hadamardProd θ (k₄ 1).toCameronMartinStar)
              (wienerUnitParams.hadamardProd θ (k₄ 3).toCameronMartinStar) : ℂ) *
            (wienerUnitParams.cameronMartinInner
              (wienerUnitParams.hadamardProd θ (k₄ 0).toCameronMartinStar)
              (wienerUnitParams.hadamardProd θ (k₄ 2).toCameronMartinStar) : ℂ) +
            (wienerUnitParams.cameronMartinInner
              (wienerUnitParams.hadamardProd θ (k₄ 2).toCameronMartinStar)
              (wienerUnitParams.hadamardProd θ (k₄ 3).toCameronMartinStar) : ℂ) *
            (wienerUnitParams.cameronMartinInner
              (wienerUnitParams.hadamardProd θ (k₄ 0).toCameronMartinStar)
              (wienerUnitParams.hadamardProd θ (k₄ 1).toCameronMartinStar) : ℂ))) := by
  have hm3 := wienerUnitParams.remark53_m3 k₃ θ hq
  have hm4 := wienerUnitParams.remark53_m4 k₄ θ hq
  simp only [wienerUnitParams_driftInner_eq_zero, Complex.ofReal_zero, mul_zero,
    add_zero] at hm3 hm4
  exact ⟨hm3, hm4⟩

end Papers.arxiv_2104_06542
