/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09911.AntiKinkEssentialKer

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral Analysis of the Anti-Kink/Kink Linearized Operator `L_λ`

Formalization of Subsections 3.2.2–3.2.3 (Propositions `\ref{antimain}`, `\ref{anti5main}`,
Remark `\ref{antifora}`, and Erratum #3 on Proposition `\ref{antimain4}`) from
Angulo Pava & Plaza (`arXiv:2104.09911`), building on `AntiKinkEssentialKer`:

1. **Kernel (`Proposition \ref{antimain}`)**: `antiKinkSchrodinger_ker_eq_bot` for
   `λ ≠ -(π/2)(c₁ + c₂ - c₀)` and `antiKinkSchrodinger_ker_finrank_eq_two` at the threshold
   `λ = -(π/2)(c₁ + c₂ - c₀)`.
2. **Jacobi nonnegativity & negative witness (`Proposition \ref{anti5main}`)**: nonnegativity of
   `T̃_λ` for `λ ≥ -(π/2)(c₁ + c₂ - c₀)`, negative witness in `D(L_λ) ∩ C₁` for `c₀ = c₁ = c₂ > 0`
   and `λ < 0`, Morse index `1`, and isolated spectral gap on `[-(π/2) c₀, 0)`.
3. **Erratum #3 (`Proposition \ref{antimain4}`)**: for `c₀ = c₁ = c₂ > 0` and `λ ≥ 0`,
   `L_λ ≥ 0`, `0 ∉ σ((L_λ)_ℂ)`, a positive spectral lower bound `r₀ > 0`, and `n(L_λ) = 0 ≠ 1`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineOpens halfLineEval)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2SecondDeriv halfLineH2SecondDerivL
  halfLineH2ToH1L halfLineH2Val halfLineH2ValueL eq_zero_of_ae_secondDeriv_eq_mul_halfLine
  integral_halfLine_sturm_green)

/-! ### 1. Kernel of `L_λ` (`Proposition \ref{antimain}`) -/

/-- The shifted derivative `ψ = φ_j'` solves `-c² ψ'' + cos(kinkComponent c a) ψ = 0` a.e. -/
theorem antiKinkDerivH2_ode_ae {c : ℝ} (hc : 0 < c) (a : ℝ) :
    halfLineH2SecondDeriv (antiKinkDerivH2 hc a) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (Real.cos (kinkComponent c a x) / c ^ 2) *
        halfLineH2Val (antiKinkDerivH2 hc a) x := by
  have hsm : halfLineH2SecondDeriv (-kinkComponentDerivH2 hc a) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ -halfLineH2SecondDeriv (kinkComponentDerivH2 hc a) x := by
    have hL : (halfLineH2SecondDerivL (-kinkComponentDerivH2 hc a) : HalfLineL2) =
        -halfLineH2SecondDerivL (kinkComponentDerivH2 hc a) := map_neg _ _
    filter_upwards [ae_hl.mp (Lp.ext_iff.mp hL),
      ae_hl.mp (Lp.coeFn_neg (halfLineH2SecondDerivL (kinkComponentDerivH2 hc a)))] with x hx hn
    exact hx.trans hn
  filter_upwards [hsm, halfLineH2SecondDeriv_kinkComponentDerivH2_ae hc a,
    ae_restrict_mem measurableSet_Ioi] with x h1 h2 hx
  rw [antiKinkDerivH2_def, h1, h2, TauCeti.Wkp.halfLineH2Val_neg,
    halfLineH2Val_kinkComponentDerivH2 hc a (mem_Ioi.mp hx).le]
  ring

/-- Boundary value and derivative identities for `ψ_j = antiKinkDerivH2 (hc j) (a_j(λ))`. -/
theorem antiKinkDerivH2_boundary (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) (j : Fin 3) :
    let ψ := antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j)
    let y := antiKinkShiftY c hc lam
    0 < halfLineH2Val ψ 0 ∧
      c j * halfLineH2Val ψ 0 = 4 * y / (1 + y ^ 2) ∧
      c j ^ 2 * halfLineH2Deriv ψ 0 = 4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := by
  dsimp only
  have hval0 : halfLineH2Val (antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j)) 0 =
      antiKinkDeriv (c j) (antiKinkShiftA c hc lam j) 0 :=
    halfLineH2Val_antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j) le_rfl
  refine ⟨hval0 ▸ antiKinkDeriv_pos (hc j) _ 0, hval0 ▸ (tricrystalAntiKinkProfile_bc hc lam).1 j,
    ?_⟩
  have hE : Real.exp (-(0 - antiKinkShiftA c hc lam j) / c j) =
      (antiKinkShiftY c hc lam)⁻¹ := by
    rw [zero_sub, neg_neg, antiKinkShiftA_def, neg_mul, neg_div,
      mul_div_cancel_left₀ _ (hc j).ne', Real.exp_neg, Real.exp_log (antiKinkShiftY_pos hc lam)]
  rw [halfLineH2Deriv_antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j) le_rfl,
    kinkComponentSecondDeriv_eq, hE]
  have hy := (antiKinkShiftY_pos hc lam).ne'
  have hden : 1 + (antiKinkShiftY c hc lam) ^ 2 ≠ 0 := by positivity
  have hden' : 1 + ((antiKinkShiftY c hc lam)⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [(hc j).ne', hy, hden, hden']; ring

/-- Any `H²(Y)` solution of `(-c_j² ∂² + cos(φ_j)) u_j = 0` is a componentwise scalar multiple
of `φ_j'`. -/
theorem antiKink_ode_ker_eq {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ} {u : TricrystalH2}
    (hode : potentialCLM (antiKinkPotential c hc lam)
      (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
      (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u = 0) :
    ∃ α : Fin 3 → ℝ, ∀ j : Fin 3,
      u j = α j • antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j) := by
  let ψ : Fin 3 → HalfLineH2 := fun j ↦ antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j)
  have hu_ode : ∀ j : Fin 3, halfLineH2SecondDeriv (u j) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) / c j ^ 2) *
        halfLineH2Val (u j) x := fun j ↦ by
    have hcomp := congrArg (fun f : TricrystalL2 ↦ f j) hode
    rw [PiLp.add_apply, PiLp.zero_apply, tricrystalSecondDerivCLM_apply] at hcomp
    have hval := TauCeti.Wkp.halfLineH2ValueL_apply (u j) ▸
      W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j))
    filter_upwards [ae_hl.mp (Lp.ext_iff.mp hcomp),
      ae_hl.mp (Lp.coeFn_add (potentialCLM (antiKinkPotential c hc lam) _ _
        (tricrystalH2ToL2CLM u) j) ((-(c j ^ 2)) • halfLineH2SecondDerivL (u j))),
      ae_hl.mp (Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL (u j))),
      ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ))),
      potentialCLM_apply_ae (antiKinkPotential c hc lam) _ _ (tricrystalH2ToL2CLM u) j,
      hval] with x hx0 hadd hsm hz hpot hv
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply, hpot,
      tricrystalH2ToL2CLM_apply, hv, ← TauCeti.Wkp.halfLineH2Val_def,
      antiKinkPotential_eq_cos_kinkComponent] at hx0
    change Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) *
      halfLineH2Val (u j) x + -c j ^ 2 * halfLineH2SecondDeriv (u j) x = 0 at hx0
    have hc0 := (hc j).ne'; field_simp [hc0]; linarith
  refine ⟨fun j ↦ halfLineH2Val (u j) 0 / halfLineH2Val (ψ j) 0, fun j ↦ ?_⟩
  let α := halfLineH2Val (u j) 0 / halfLineH2Val (ψ j) 0
  let w : HalfLineH2 := u j - α • ψ j
  have hψ0 : 0 < halfLineH2Val (ψ j) 0 := (antiKinkDerivH2_boundary c hc lam j).1
  have hw0 : halfLineH2Val w 0 = 0 := by
    dsimp only [w, α]; rw [TauCeti.Wkp.halfLineH2Val_sub, TauCeti.Wkp.halfLineH2Val_smul,
      div_mul_cancel₀ _ hψ0.ne', sub_self]
  have hw_ode : halfLineH2SecondDeriv w =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) / c j ^ 2) *
        halfLineH2Val w x := by
    have hsub : halfLineH2SecondDeriv w =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ halfLineH2SecondDeriv (u j) x - α * halfLineH2SecondDeriv (ψ j) x := by
      have hL : (halfLineH2SecondDerivL (u j - α • ψ j) : HalfLineL2) =
          halfLineH2SecondDerivL (u j) - α • halfLineH2SecondDerivL (ψ j) := by
        rw [map_sub, map_smul]
      filter_upwards [ae_hl.mp (Lp.ext_iff.mp hL),
        ae_hl.mp (Lp.coeFn_sub (halfLineH2SecondDerivL (u j)) (α • halfLineH2SecondDerivL (ψ j))),
        ae_hl.mp (Lp.coeFn_smul α (halfLineH2SecondDerivL (ψ j)))] with x hx hs1 hs2
      exact hx.trans (by rw [hs1, Pi.sub_apply, hs2, Pi.smul_apply, smul_eq_mul]; rfl)
    filter_upwards [hsub, hu_ode j, antiKinkDerivH2_ode_ae (hc j) (antiKinkShiftA c hc lam j)]
      with x hwx hu_x hψ_x
    rw [hwx, hu_x, hψ_x, TauCeti.Wkp.halfLineH2Val_sub, TauCeti.Wkp.halfLineH2Val_smul]; ring
  have hgreen := integral_halfLine_sturm_green w (ψ j)
  have hzero : ∫ x in Ioi (0 : ℝ), (-halfLineH2SecondDeriv w x * halfLineH2Val (ψ j) x +
      halfLineH2Val w x * halfLineH2SecondDeriv (ψ j) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hw_ode, antiKinkDerivH2_ode_ae (hc j) (antiKinkShiftA c hc lam j)]
      with x hw1 hψ1
    simp only [Pi.zero_apply]; rw [hw1, hψ1]; ring
  rw [hzero, hw0, zero_mul, sub_zero] at hgreen
  have hwd0 : halfLineH2Deriv w 0 = 0 := (mul_eq_zero.mp hgreen.symm).resolve_right hψ0.ne'
  have hloc : ∀ R : ℝ, 0 < R →
      IntegrableOn (fun x ↦ Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) /
        c j ^ 2) (Ioo 0 R) volume := fun R _ ↦ by
    have hc_cont : ContinuousOn
        (fun x ↦ Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) / c j ^ 2)
        (Icc 0 R) :=
      ((Real.continuous_cos.comp (continuous_kinkComponent _ _)).div_const _).continuousOn
    exact (hc_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact sub_eq_zero.mp (eq_zero_of_ae_secondDeriv_eq_mul_halfLine hloc hw_ode hw0 hwd0)

/-- Positivity of the δ'-boundary kernel determinant `(∑ c_j)(1 + y²) - λ(1 - y²)` for all
`λ ∈ ℝ`. -/
theorem antiKink_ker_det_pos (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    let y := antiKinkShiftY c hc lam
    0 < (c 0 + c 1 + c 2) * (1 + y ^ 2) - lam * (1 - y ^ 2) := by
  dsimp only
  set y := antiKinkShiftY c hc lam
  have hy : 0 < y := antiKinkShiftY_pos hc lam
  have hlam : lam = ((1 + y ^ 2) / y) *
      ((c 0 + c 1 + c 2) * Real.arctan y - ((c 1 + c 2) * Real.pi / 2)) :=
    (antiKinkShiftFun_antiKinkShiftY hc lam).symm
  have hid : (c 0 + c 1 + c 2) * (1 + y ^ 2) - lam * (1 - y ^ 2) =
      y * (1 + y ^ 2) *
        ((c 0 + c 1 + c 2) * (1 / y + ((y ^ 2 - 1) / y ^ 2) * (Real.arctan y - Real.pi / 2)) +
          ((c 0 + c 1 + c 2) * Real.pi / 2 - (c 1 + c 2) * Real.pi / 2) *
            ((y ^ 2 - 1) / y ^ 2)) := by
    rw [hlam]; field_simp [hy.ne']; ring
  rw [hid]; exact mul_pos (mul_pos hy (by positivity)) (antiKinkShiftFun_deriv_pos hc hy)

private lemma antiKinkSchrodinger_real_ker_eq_bot (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hne : lam ≠ -(Real.pi / 2) * (c 1 + c 2 - c 0))
    {x : (antiKinkSchrodingerOp c hc lam).domain}
    (hx : antiKinkSchrodingerOp c hc lam x = 0) : (x : TricrystalL2) = 0 := by
  have hx_mem : (x : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam := by
    rw [← antiKinkSchrodingerOp_domain c hc lam]; exact x.2
  obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_mem
  have hxm : tricrystalH2ToL2CLM u ∈ (antiKinkSchrodingerOp c hc lam).domain := hu_eq.symm ▸ x.2
  have hode : potentialCLM (antiKinkPotential c hc lam)
        (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
        (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u = 0 := by
    rw [← antiKinkSchrodingerOp_apply hxm,
      show (⟨tricrystalH2ToL2CLM u, hxm⟩ : (antiKinkSchrodingerOp c hc lam).domain) = x from
        Subtype.ext hu_eq]
    exact hx
  obtain ⟨α, hα⟩ := antiKink_ode_ker_eq hc hode
  set y := antiKinkShiftY c hc lam
  have hy : 0 < y := antiKinkShiftY_pos hc lam
  have hy_ne1 : y ≠ 1 := fun hy1 ↦ hne <| by
    have h1 := (antiKinkShiftY_eq_iff hc one_pos).mp hy1
    rw [antiKinkShiftFun_one] at h1
    exact h1.symm
  have h1my2 : 1 - y ^ 2 ≠ 0 := fun h0 ↦ hy_ne1 <| by nlinarith [sq_nonneg (y - 1)]
  have hderiv_j : ∀ j : Fin 3,
      c j * halfLineH2Deriv (u j) 0 = (α j / c j) * (4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) :=
    fun j ↦ by
      rw [hα j, TauCeti.Wkp.halfLineH2Deriv_smul]
      have hb := (antiKinkDerivH2_boundary c hc lam j).2.2
      have hcj := (hc j).ne'
      calc c j * (α j * halfLineH2Deriv (antiKinkDerivH2 (hc j) _) 0)
          = (α j / c j) * (c j ^ 2 * halfLineH2Deriv (antiKinkDerivH2 (hc j) _) 0) := by
              field_simp [hcj]
        _ = (α j / c j) * (4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) := by rw [hb]
  have hden_ne : 4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero hy.ne') h1my2) (by positivity)
  have hratio : ∀ j : Fin 3, α j = (α 0 / c 0) * c j := fun j ↦ by
    have hdj : c j * halfLineH2Deriv (u j) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
      fin_cases j; exacts [rfl, hu.1.symm, (hu.1.trans hu.2.1).symm]
    rw [hderiv_j j, hderiv_j 0] at hdj
    have heq := mul_right_cancel₀ hden_ne hdj
    field_simp [(hc j).ne'] at heq ⊢; linarith
  have hkirch := hu.2.2
  have hval_j : ∀ j : Fin 3,
      c j * halfLineH2Val (u j) 0 = (α 0 / c 0) * c j * (4 * y / (1 + y ^ 2)) := fun j ↦ by
    rw [hα j, TauCeti.Wkp.halfLineH2Val_smul, hratio j, mul_left_comm,
      (antiKinkDerivH2_boundary c hc lam j).2.1]
  simp_rw [hval_j, hderiv_j 0] at hkirch
  have hprod : (α 0 / c 0) * (4 * y / (1 + y ^ 2) ^ 2) *
      ((c 0 + c 1 + c 2) * (1 + y ^ 2) - lam * (1 - y ^ 2)) = 0 := by
    rw [Fin.sum_univ_three] at hkirch
    have hden : (1 + y ^ 2) ^ 2 ≠ 0 := by positivity
    calc (α 0 / c 0) * (4 * y / (1 + y ^ 2) ^ 2) *
          ((c 0 + c 1 + c 2) * (1 + y ^ 2) - lam * (1 - y ^ 2))
        = (α 0 / c 0 * c 0 * (4 * y / (1 + y ^ 2)) +
            α 0 / c 0 * c 1 * (4 * y / (1 + y ^ 2)) +
            α 0 / c 0 * c 2 * (4 * y / (1 + y ^ 2))) -
          lam * (α 0 / c 0 * (4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) := by
            field_simp [hden]
      _ = 0 := sub_eq_zero.mpr hkirch
  have hfac1 : 4 * y / (1 + y ^ 2) ^ 2 ≠ 0 := by positivity
  have hα0 : α 0 / c 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (antiKink_ker_det_pos c hc lam).ne')).resolve_right hfac1
  have hu0 : u = 0 := by
    ext j : 1; rw [PiLp.zero_apply, hα j, hratio j, hα0, zero_mul, zero_smul]
  rw [← hu_eq, hu0, map_zero]

/-- **Proposition `\ref{antimain}` (trivial kernel)**: for `λ ≠ -(π/2)(c₁ + c₂ - c₀)`,
`ker((L_λ)_ℂ) = ⊥`. -/
theorem antiKinkSchrodinger_ker_eq_bot (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hne : lam ≠ -(Real.pi / 2) * (c 1 + c 2 - c 0)) :
    LinearMap.ker ((antiKinkSchrodingerOp c hc lam).complexifyL2.smulSub 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero] at hx
  have hx_mem := ((antiKinkSchrodingerOp c hc lam).mem_complexifyL2_domain _).mp x.2
  have hre := antiKinkSchrodinger_real_ker_eq_bot c hc hne
    (x := ⟨(x : TricrystalL2C).ofLp.re, hx_mem.1⟩)
    (by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) hx
      simpa only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_zero, Complexification.zero_re]
        using h)
  have him := antiKinkSchrodinger_real_ker_eq_bot c hc hne
    (x := ⟨(x : TricrystalL2C).ofLp.im, hx_mem.2⟩)
    (by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) hx
      simpa only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_zero, Complexification.zero_im]
        using h)
  exact Subtype.ext (WithLp.ofLp_injective 2 (Complexification.ext hre him))

theorem antiKinkSchrodinger_notMem_pointSpectrum_zero (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    {lam : ℝ} (hne : lam ≠ -(Real.pi / 2) * (c 1 + c 2 - c 0)) :
    (0 : ℂ) ∉ (antiKinkSchrodingerOp c hc lam).complexifyL2.pointSpectrum := by
  rintro ⟨x, hx0, hLx⟩
  have hx_ker : x ∈ LinearMap.ker ((antiKinkSchrodingerOp c hc lam).complexifyL2.smulSub 0) := by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hLx, zero_smul, sub_self]
  rw [antiKinkSchrodinger_ker_eq_bot c hc hne] at hx_ker
  exact hx0 (congrArg Subtype.val hx_ker)

/-- **Proposition `\ref{antimain}` (kernel dimension `2` at threshold)**: at
`λ = -(π/2)(c₁ + c₂ - c₀)`, `dim ker((L_λ)_ℂ) = 2`. -/
theorem antiKinkSchrodinger_ker_finrank_eq_two (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) :
    Module.finrank ℂ (LinearMap.ker ((antiKinkSchrodingerOp c hc
      (-(Real.pi / 2) * (c 1 + c 2 - c 0))).complexifyL2.smulSub 0)) = 2 := by
  set lam := -(Real.pi / 2) * (c 1 + c 2 - c 0)
  set L := antiKinkSchrodingerOp c hc lam
  set ψ : Fin 3 → HalfLineH2 := fun j ↦ antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j)
  have hy1 : antiKinkShiftY c hc lam = 1 :=
    (antiKinkShiftY_eq_iff hc one_pos).mpr (antiKinkShiftFun_one c)
  have hψ0_pos : ∀ j, 0 < halfLineH2Val (ψ j) 0 := fun j ↦ (antiKinkDerivH2_boundary c hc lam j).1
  have hψd0 : ∀ j, halfLineH2Deriv (ψ j) 0 = 0 := fun j ↦ by
    have hb := (antiKinkDerivH2_boundary c hc lam j).2.2
    rw [hy1, one_pow, sub_self, mul_zero, zero_div, mul_eq_zero] at hb
    exact hb.resolve_left (pow_ne_zero 2 (hc j).ne')
  have hψval0 : ∀ j, c j * halfLineH2Val (ψ j) 0 = 2 := fun j ↦ by
    have hb := (antiKinkDerivH2_boundary c hc lam j).2.1
    rw [hy1] at hb; norm_num at hb; exact hb
  have hbasis_vec : ∀ α : Fin 3 → ℝ, α 0 + α 1 + α 2 = 0 →
      let wH2 : TricrystalH2 := WithLp.toLp 2 fun j ↦ α j • ψ j
      tricrystalH2ToL2CLM wH2 ∈ L.domain ∧
        ∀ hx : tricrystalH2ToL2CLM wH2 ∈ L.domain, L ⟨tricrystalH2ToL2CLM wH2, hx⟩ = 0 := by
    intro α hsum wH2
    have hdom : tricrystalH2ToL2CLM wH2 ∈ L.domain := by
      rw [antiKinkSchrodingerOp_domain, mem_tricrystalDeltaPrimeDom_iff]
      refine ⟨wH2, ?_, rfl⟩
      have hd : ∀ j : Fin 3, c j * halfLineH2Deriv (wH2 j) 0 = 0 := fun j ↦ by
        change c j * halfLineH2Deriv (α j • ψ j) 0 = 0
        rw [TauCeti.Wkp.halfLineH2Deriv_smul, hψd0 j, mul_zero, mul_zero]
      refine ⟨(hd 0).trans (hd 1).symm, (hd 1).trans (hd 2).symm, ?_⟩
      rw [hd 0, mul_zero, Fin.sum_univ_three]
      have hv : ∀ j : Fin 3, c j * halfLineH2Val (wH2 j) 0 = 2 * α j := fun j ↦ by
        change c j * halfLineH2Val (α j • ψ j) 0 = 2 * α j
        rw [TauCeti.Wkp.halfLineH2Val_smul, mul_left_comm, hψval0 j]; ring
      rw [hv 0, hv 1, hv 2]; linarith
    refine ⟨hdom, fun hx ↦ ?_⟩
    rw [antiKinkSchrodingerOp_apply hx]
    ext j : 1; apply Lp.ext; rw [PiLp.zero_apply]
    have hsmL : (halfLineH2SecondDerivL (α j • ψ j) : HalfLineL2) =
        α j • halfLineH2SecondDerivL (ψ j) := map_smul _ _ _
    have hval := TauCeti.Wkp.halfLineH2ValueL_apply (wH2 j) ▸
      W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (wH2 j))
    rw [PiLp.add_apply, tricrystalSecondDerivCLM_apply]
    filter_upwards [ae_hl.mp (Lp.coeFn_add (potentialCLM (antiKinkPotential c hc lam) _ _
        (tricrystalH2ToL2CLM wH2) j) _),
      ae_hl.mp (Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL (wH2 j))),
      ae_hl.mp (Lp.ext_iff.mp hsmL), ae_hl.mp (Lp.coeFn_smul (α j) (halfLineH2SecondDerivL (ψ j))),
      potentialCLM_apply_ae (antiKinkPotential c hc lam) _ _ (tricrystalH2ToL2CLM wH2) j, hval,
      antiKinkDerivH2_ode_ae (hc j) (antiKinkShiftA c hc lam j),
      ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ)))] with
        x ha hs hsd hs2 hp hv hode hz
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hp, tricrystalH2ToL2CLM_apply, hv,
      ← TauCeti.Wkp.halfLineH2Val_def, hz, Pi.zero_apply, antiKinkPotential_eq_cos_kinkComponent]
    change _ + -(c j ^ 2) * (halfLineH2SecondDeriv (α j • ψ j) x) = 0
    have hsd' : halfLineH2SecondDeriv (α j • ψ j) x = α j * halfLineH2SecondDeriv (ψ j) x :=
      hsd.trans hs2
    have hval' : halfLineH2Val (wH2 j) x = α j * halfLineH2Val (ψ j) x :=
      TauCeti.Wkp.halfLineH2Val_smul (α j) (ψ j) x
    rw [hsd', hval', hode]; field_simp [(hc j).ne']; ring
  let mkReal : ∀ (α : Fin 3 → ℝ), α 0 + α 1 + α 2 = 0 → L.domain := fun α hsum ↦
    ⟨tricrystalH2ToL2CLM (WithLp.toLp 2 fun j ↦ α j • ψ j), (hbasis_vec α hsum).1⟩
  let mkKer : ∀ (α : Fin 3 → ℝ), α 0 + α 1 + α 2 = 0 →
      LinearMap.ker (L.complexifyL2.smulSub 0) := fun α hsum ↦
    ⟨⟨WithLp.toLp 2 (Complexification.ofReal (mkReal α hsum : TricrystalL2)),
        ofReal_mem_complexifyL2_domain (mkReal α hsum).2⟩, by
      rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero,
        LinearPMap.complexifyL2_ofReal, (hbasis_vec α hsum).2 _, Complexification.ofReal_zero]
      rfl⟩
  let v₁ := mkKer ![-1, 1, 0] (by norm_num)
  let v₂ := mkKer ![-1, 0, 1] (by norm_num)
  have hψ_ne0 : ∀ j, halfLineH2ValueL (ψ j) ≠ 0 := fun j h0 ↦ by
    have hval := congrArg (fun u : HalfLineH2 ↦ halfLineH2Val u 0)
      (injective_halfLineH2ValueL (h0.trans (map_zero _).symm))
    rw [TauCeti.Wkp.halfLineH2Val_zero] at hval; linarith [hψ0_pos j]
  have hv_li : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have ha' : (((a 0 • v₁ + a 1 • v₂ : LinearMap.ker (L.complexifyL2.smulSub 0)) :
        L.complexifyL2.domain) : TricrystalL2C) = 0 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_zero] using
        congrArg (fun z : LinearMap.ker (L.complexifyL2.smulSub 0) ↦ (z.1 : TricrystalL2C)) ha
    have hre1 : (a 0).re • halfLineH2ValueL (ψ 1) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.re 1) ha'
    have him1 : (a 0).im • halfLineH2ValueL (ψ 1) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.im 1) ha'
    have hre2 : (a 1).re • halfLineH2ValueL (ψ 2) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.re 2) ha'
    have him2 : (a 1).im • halfLineH2ValueL (ψ 2) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.im 2) ha'
    fin_cases i
    · exact Complex.ext ((smul_eq_zero.mp hre1).resolve_right (hψ_ne0 1))
        ((smul_eq_zero.mp him1).resolve_right (hψ_ne0 1))
    · exact Complex.ext ((smul_eq_zero.mp hre2).resolve_right (hψ_ne0 2))
        ((smul_eq_zero.mp him2).resolve_right (hψ_ne0 2))
  have hspan : Submodule.span ℂ (Set.range ![v₁, v₂]) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro x
    have hx := LinearMap.mem_ker.mp x.2
    rw [LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero] at hx
    have hreal_span : ∀ (y : TricrystalL2) (hy : y ∈ L.domain), L ⟨y, hy⟩ = 0 →
        ∃ b₁ b₂ : ℝ, y = (b₁ • (mkReal ![-1, 1, 0] (by norm_num) : TricrystalL2)) +
          b₂ • (mkReal ![-1, 0, 1] (by norm_num) : TricrystalL2) := fun y hy hLy ↦ by
      have hy_dp : y ∈ tricrystalDeltaPrimeDom c lam := by
        rw [← antiKinkSchrodingerOp_domain c hc lam]; exact hy
      obtain ⟨u, hu, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam y).mp hy_dp
      have hode : potentialCLM (antiKinkPotential c hc lam)
            (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
            (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u = 0 := by
        rw [← antiKinkSchrodingerOp_apply hy]; exact hLy
      obtain ⟨α, hα⟩ := antiKink_ode_ker_eq hc hode
      have hkirch := hu.2.2
      have hderiv0 : halfLineH2Deriv (u 0) 0 = 0 := by
        rw [hα 0, TauCeti.Wkp.halfLineH2Deriv_smul, hψd0 0, mul_zero]
      have hval_j : ∀ j : Fin 3, c j * halfLineH2Val (u j) 0 = 2 * α j := fun j ↦ by
        rw [hα j, TauCeti.Wkp.halfLineH2Val_smul, mul_left_comm, hψval0 j]; ring
      rw [Fin.sum_univ_three, hval_j 0, hval_j 1, hval_j 2, hderiv0, mul_zero, mul_zero] at hkirch
      refine ⟨α 1, α 2, ?_⟩
      have hu_eq : u = α 1 • (WithLp.toLp 2 fun j ↦ (![-1, 1, 0] : Fin 3 → ℝ) j • ψ j) +
          α 2 • (WithLp.toLp 2 fun j ↦ (![-1, 0, 1] : Fin 3 → ℝ) j • ψ j) := by
        ext j : 1; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hα j]
        have hα0 : α 0 = -(α 1 + α 2) := by linarith
        fin_cases j
        · change α 0 • ψ 0 = α 1 • (-1 : ℝ) • ψ 0 + α 2 • (-1 : ℝ) • ψ 0
          rw [hα0]; module
        · change α 1 • ψ 1 = α 1 • (1 : ℝ) • ψ 1 + α 2 • (0 : ℝ) • ψ 1
          module
        · change α 2 • ψ 2 = α 1 • (0 : ℝ) • ψ 2 + α 2 • (1 : ℝ) • ψ 2
          module
      rw [hu_eq, map_add, map_smul, map_smul]
    have hxD : (x.1 : TricrystalL2C) ∈ L.complexifyL2.domain := (x : L.complexifyL2.domain).2
    have hx_mem := (L.mem_complexifyL2_domain _).mp hxD
    have hre_app : L ⟨(x.1 : TricrystalL2C).ofLp.re, hx_mem.1⟩ = 0 := by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) hx
      simpa only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_zero, Complexification.zero_re]
        using h
    have him_app : L ⟨(x.1 : TricrystalL2C).ofLp.im, hx_mem.2⟩ = 0 := by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) hx
      simpa only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_zero, Complexification.zero_im]
        using h
    obtain ⟨br1, br2, hre_eq⟩ := hreal_span (x.1 : TricrystalL2C).ofLp.re hx_mem.1 hre_app
    obtain ⟨bi1, bi2, him_eq⟩ := hreal_span (x.1 : TricrystalL2C).ofLp.im hx_mem.2 him_app
    have hx_comb : x = (⟨br1, bi1⟩ : ℂ) • v₁ + (⟨br2, bi2⟩ : ℂ) • v₂ := by
      apply Subtype.ext; apply Subtype.ext; apply WithLp.ofLp_injective 2
      apply Complexification.ext
      · simpa [v₁, v₂, mkKer] using hre_eq
      · simpa [v₁, v₂, mkKer] using him_eq
    rw [hx_comb]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [← finrank_top ℂ (LinearMap.ker (L.complexifyL2.smulSub 0)), ← hspan,
    finrank_span_eq_card hv_li, Fintype.card_fin]

/-! ### 2. Jacobi Nonnegativity of `T̃_λ` & `L_λ`, Negative Witness, and Erratum #3 -/

private lemma antiKink_quadratic_jacobi_ge (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (u : TricrystalH2) :
    ∑ j : Fin 3, ((c j * halfLineH2Deriv (u j) 0) * (c j * halfLineH2Val (u j) 0) +
        c j ^ 2 *
          (kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) 0 /
            antiKinkDeriv (c j) (antiKinkShiftA c hc lam j) 0) *
          (halfLineH2Val (u j) 0) ^ 2) ≤
      ⟪tricrystalH2ToL2CLM u,
        potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
          (antiKinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
          tricrystalSecondDerivCLM c u⟫_ℝ := by
  rw [inner_add_right, real_inner_comm (tricrystalSecondDerivCLM c u) (tricrystalH2ToL2CLM u),
    tricrystalSecondDeriv_inner_eq, tricrystalL2_inner_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpot : ⟪tricrystalH2ToL2CLM u j,
        potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
          (antiKinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) j⟫_ℝ =
      ∫ x in Ioi (0 : ℝ), Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) *
        (halfLineH2Val (u j) x) ^ 2 := by
    rw [L2.inner_def, setInt_hl]
    refine integral_congr_ae ?_
    have hv := TauCeti.Wkp.halfLineH2ValueL_apply (u j) ▸
      W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j))
    filter_upwards [potentialCLM_apply_ae (antiKinkPotential c hc lam)
        (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
        (tricrystalH2ToL2CLM u) j, hv] with x hx hvx
    rw [RCLike.inner_apply, conj_trivial, hx, tricrystalH2ToL2CLM_apply, hvx,
      ← TauCeti.Wkp.halfLineH2Val_def, antiKinkPotential_eq_cos_kinkComponent]
    ring
  rw [hpot]
  linarith [halfLine_jacobi_identity (hc j) (antiKinkShiftA c hc lam j) (u j)]

private lemma kinkComponentSecondDeriv_antiKinkShiftA_zero_nonneg (c : Fin 3 → ℝ)
    (hc : ∀ j, 0 < c j) {lam : ℝ} (hlam : -(Real.pi / 2) * (c 1 + c 2 - c 0) ≤ lam)
    (j : Fin 3) :
    0 ≤ kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) 0 := by
  have hy1 : 1 ≤ antiKinkShiftY c hc lam := by
    have h1 := (antiKinkShiftY_eq_iff hc one_pos).mpr (antiKinkShiftFun_one c)
    rw [← h1]
    exact (strictMono_antiKinkShiftY hc).monotone hlam
  have hb := (antiKinkDerivH2_boundary c hc lam j).2.2
  rw [halfLineH2Deriv_antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j) le_rfl] at hb
  have hy_pos := antiKinkShiftY_pos hc lam
  have h1my2 : 1 - (antiKinkShiftY c hc lam) ^ 2 ≤ 0 := by nlinarith
  have hrhs : 4 * antiKinkShiftY c hc lam * (1 - (antiKinkShiftY c hc lam) ^ 2) /
      (1 + (antiKinkShiftY c hc lam) ^ 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hneg : -(c j ^ 2 * kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) 0) ≤ 0 := by
    linarith
  exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos (hc j))

theorem antiKinkSymSchrodingerOp_hasLowerBound_zero (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    {lam : ℝ} (hlam : -(Real.pi / 2) * (c 1 + c 2 - c 0) ≤ lam) :
    (antiKinkSymSchrodingerOp c hc lam).HasLowerBound 0 := fun x ↦ by
  rw [RCLike.re_to_real, zero_mul]
  have hx_sym : (x : TricrystalL2) ∈ tricrystalSymDom c := by
    rw [← antiKinkSymSchrodingerOp_domain c hc lam]; exact x.2
  obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalSymDom_iff c _).mp hx_sym
  have hxm : tricrystalH2ToL2CLM u ∈ (antiKinkSymSchrodingerOp c hc lam).domain := hu_eq.symm ▸ x.2
  have hx_eq : (x : TricrystalL2) = tricrystalH2ToL2CLM u := hu_eq.symm
  have hAx : antiKinkSymSchrodingerOp c hc lam x =
      potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u := by
    rw [show x = ⟨tricrystalH2ToL2CLM u, hxm⟩ from Subtype.ext hu_eq.symm,
      antiKinkSymSchrodingerOp_apply hxm]
  rw [hx_eq, hAx]
  refine le_trans ?_ (antiKink_quadratic_jacobi_ge c hc lam u)
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [hu.1 j, zero_mul, zero_add]
  have hq : 0 ≤ kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) 0 /
      antiKinkDeriv (c j) (antiKinkShiftA c hc lam j) 0 :=
    div_nonneg (kinkComponentSecondDeriv_antiKinkShiftA_zero_nonneg c hc hlam j)
      (antiKinkDeriv_pos (hc j) _ 0).le
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hq) (sq_nonneg _)

/-- **Erratum #3 (nonnegativity for `λ ≥ 0`)**: when `c₀ = c₁ = c₂ > 0` and `λ ≥ 0`,
`L_λ` is nonnegative on all of `D(L_λ)`. -/
theorem antiKinkSchrodingerOp_isNonnegative (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : 0 ≤ lam) :
    (antiKinkSchrodingerOp c hc lam).IsNonnegative := fun x ↦ by
  rw [RCLike.re_to_real]
  have hthresh : -(Real.pi / 2) * (c 1 + c 2 - c 0) ≤ lam := by
    have h0 : -(Real.pi / 2) * (c 1 + c 2 - c 0) < 0 := by
      rw [← hc₀₁, ← hc₁₂, ← hc₀₁]; nlinarith [hc 0, Real.pi_pos]
    exact h0.le.trans hlam
  have hx_dp : (x : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam := by
    rw [← antiKinkSchrodingerOp_domain c hc lam]; exact x.2
  obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_dp
  have hxm : tricrystalH2ToL2CLM u ∈ (antiKinkSchrodingerOp c hc lam).domain := hu_eq.symm ▸ x.2
  have hAx : antiKinkSchrodingerOp c hc lam x =
      potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u := by
    rw [show x = ⟨tricrystalH2ToL2CLM u, hxm⟩ from Subtype.ext hu_eq.symm,
      antiKinkSchrodingerOp_apply hxm]
  rw [show (x : TricrystalL2) = tricrystalH2ToL2CLM u from hu_eq.symm, hAx]
  refine le_trans ?_ (antiKink_quadratic_jacobi_ge c hc lam u)
  rw [Finset.sum_add_distrib]
  have hbd_nn :
      0 ≤ ∑ j : Fin 3, (c j * halfLineH2Deriv (u j) 0) * (c j * halfLineH2Val (u j) 0) := by
    have hd : ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = c 0 * halfLineH2Deriv (u 0) 0 :=
      fun j ↦ by fin_cases j; exacts [rfl, hu.1.symm, (hu.1.trans hu.2.1).symm]
    simp_rw [hd, ← Finset.mul_sum, hu.2.2]
    nlinarith [sq_nonneg (c 0 * halfLineH2Deriv (u 0) 0)]
  have hjac_nn : 0 ≤ ∑ j : Fin 3, c j ^ 2 *
      (kinkComponentSecondDeriv (c j) (antiKinkShiftA c hc lam j) 0 /
        antiKinkDeriv (c j) (antiKinkShiftA c hc lam j) 0) *
      (halfLineH2Val (u j) 0) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_nonneg (kinkComponentSecondDeriv_antiKinkShiftA_zero_nonneg c hc hthresh j)
        (antiKinkDeriv_pos (hc j) _ 0).le)) (sq_nonneg _)
  linarith

/-- Explicit negative quadratic-form witness in `D(L_λ) ∩ C₁` for `c₀ = c₁ = c₂ > 0` and all
`λ < 0`, reused for both `Proposition \ref{anti5main}` and `Proposition \ref{Appanti}`. -/
theorem antiKink_neg_witness_symmetric (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : lam < 0) :
    ∃ w : (antiKinkSchrodingerOp c hc lam).domain,
      (w : TricrystalL2) ∈ symmetricL2Subspace ∧
        ⟪(w : TricrystalL2), antiKinkSchrodingerOp c hc lam w⟫_ℝ < 0 := by
  have hc_eq : ∀ j : Fin 3, c j = c 0 := fun j ↦ by
    fin_cases j; exacts [rfl, hc₀₁.symm, (hc₀₁.trans hc₁₂).symm]
  let c₀ := c 0
  let a₀ := antiKinkShiftA c hc lam 0
  have ha_eq : ∀ j : Fin 3, antiKinkShiftA c hc lam j = a₀ := fun j ↦ by
    simp only [a₀, antiKinkShiftA_def, hc_eq j]
  let ψ₀ : HalfLineH2 := antiKinkDerivH2 (hc 0) a₀
  let D : ℝ := 3 * halfLineH2Val ψ₀ 0 - lam * halfLineH2Deriv ψ₀ 0
  have hD_pos : 0 < D := by
    have hb := (antiKinkDerivH2_boundary c hc lam 0).2
    let y := antiKinkShiftY c hc lam
    have hy_pos : 0 < y := antiKinkShiftY_pos hc lam
    have hmul : c₀ ^ 2 * D = (4 * y / (1 + y ^ 2) ^ 2) *
        ((c 0 + c 1 + c 2) * (1 + y ^ 2) - lam * (1 - y ^ 2)) := by
      have hc012 : c 0 + c 1 + c 2 = 3 * c₀ := by dsimp only [c₀]; linarith [hc₀₁, hc₁₂]
      have hb1 : c₀ * halfLineH2Val ψ₀ 0 = 4 * y / (1 + y ^ 2) := hb.1
      have hb2 : c₀ ^ 2 * halfLineH2Deriv ψ₀ 0 = 4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := hb.2
      have hden : 1 + y ^ 2 ≠ 0 := by positivity
      dsimp only [D, y]
      calc c₀ ^ 2 * (3 * halfLineH2Val ψ₀ 0 - lam * halfLineH2Deriv ψ₀ 0)
          = 3 * c₀ * (c₀ * halfLineH2Val ψ₀ 0) - lam * (c₀ ^ 2 * halfLineH2Deriv ψ₀ 0) := by
              ring
        _ = (c 0 + c 1 + c 2) * (4 * y / (1 + y ^ 2)) -
              lam * (4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) := by rw [hc012, hb1, hb2]
        _ = (4 * y / (1 + y ^ 2) ^ 2) *
              ((c 0 + c 1 + c 2) * (1 + y ^ 2) - lam * (1 - y ^ 2)) := by
              field_simp [hden]
    have hdet := antiKink_ker_det_pos c hc lam
    have hpos_lhs : 0 < c₀ ^ 2 * D := by
      rw [hmul]; exact mul_pos (div_pos (mul_pos four_pos hy_pos) (by positivity)) hdet
    exact pos_of_mul_pos_right hpos_lhs (sq_nonneg c₀)
  let k : ℝ := max (2 / c₀) (-6 / lam)
  have hk_pos : 0 < k := lt_of_lt_of_le (div_pos two_pos (hc 0)) (le_max_left _ _)
  have hden_lt : 3 + lam * k < 0 := by
    have hk_lam : -6 / lam ≤ k := le_max_right _ _
    have hmul : lam * k ≤ lam * (-6 / lam) := mul_le_mul_of_nonpos_left hk_lam hlam.le
    rw [mul_div_cancel₀ _ hlam.ne] at hmul; linarith
  have hck_ge : 4 ≤ c₀ ^ 2 * k ^ 2 := by
    have hk_c : 2 / c₀ ≤ k := le_max_left _ _
    have hmul : 2 ≤ c₀ * k := ((div_le_iff₀ (hc 0)).mp hk_c).trans_eq (mul_comm _ _)
    nlinarith [sq_nonneg (c₀ * k - 2)]
  let α : ℝ := -D / (3 + lam * k)
  have hα_pos : 0 < α := div_pos_of_neg_of_neg (neg_neg_of_pos hD_pos) hden_lt
  let he_mem : MemLp (fun x : ℝ ↦ Real.exp (-k * x)) 2 (volume.restrict (Ioi 0)) :=
    memLp_two_Ioi_of_le_const_mul_exp (C := 1) (a := k) (by fun_prop) hk_pos zero_le_one
      fun x ↦ by rw [one_mul, abs_of_pos (Real.exp_pos _)]
  let e_k : HalfLineH2 := mkHalfLineH2 (f := fun x ↦ Real.exp (-k * x))
    (f' := fun x ↦ -k * Real.exp (-k * x)) (f'' := fun x ↦ k ^ 2 * Real.exp (-k * x))
    (by fun_prop) (by fun_prop) (by fun_prop)
    he_mem (he_mem.const_mul (-k)) (he_mem.const_mul (k ^ 2))
    (fun x ↦ by convert ((hasDerivAt_id' x).const_mul (-k)).exp using 1; ring)
    (fun x ↦ by convert (((hasDerivAt_id' x).const_mul (-k)).exp).const_mul (-k) using 1; ring)
  have he_val : ∀ {x : ℝ}, 0 ≤ x → halfLineH2Val e_k x = Real.exp (-k * x) := fun hx ↦ by
    dsimp only [e_k]; exact halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ hx
  have he_deriv0 : halfLineH2Deriv e_k 0 = -k := by
    have hd : halfLineH2Deriv e_k 0 = -k * Real.exp (-k * 0) := by
      dsimp only [e_k]; exact halfLineH2Deriv_mkHalfLineH2 _ _ _ _ _ _ _ _ (le_refl (0 : ℝ))
    rw [hd, mul_zero, Real.exp_zero, mul_one]
  let u₁ : HalfLineH2 := ψ₀ + α • e_k
  let u : TricrystalH2 := WithLp.toLp 2 fun _ ↦ u₁
  have hu_dom : tricrystalH2ToL2CLM u ∈ (antiKinkSchrodingerOp c hc lam).domain := by
    rw [antiKinkSchrodingerOp_domain, mem_tricrystalDeltaPrimeDom_iff]
    refine ⟨u, ⟨?_, ?_, ?_⟩, rfl⟩
    · change c 0 * halfLineH2Deriv u₁ 0 = c 1 * halfLineH2Deriv u₁ 0; rw [hc₀₁]
    · change c 1 * halfLineH2Deriv u₁ 0 = c 2 * halfLineH2Deriv u₁ 0; rw [hc₁₂]
    · have hsum3 : ∑ j : Fin 3, c j * halfLineH2Val (u j) 0 = 3 * (c₀ * halfLineH2Val u₁ 0) := by
        have hcomp : ∀ j : Fin 3, c j * halfLineH2Val (u j) 0 = c₀ * halfLineH2Val u₁ 0 :=
          fun j ↦ by rw [hc_eq j]
        rw [Fin.sum_univ_three, hcomp 0, hcomp 1, hcomp 2]; ring
      rw [hsum3]
      change 3 * (c₀ * halfLineH2Val u₁ 0) = lam * (c₀ * halfLineH2Deriv u₁ 0)
      have hv0 : halfLineH2Val u₁ 0 = halfLineH2Val ψ₀ 0 + α := by
        dsimp only [u₁]
        rw [TauCeti.Wkp.halfLineH2Val_add, TauCeti.Wkp.halfLineH2Val_smul, he_val le_rfl, mul_zero,
          Real.exp_zero, mul_one]
      have hd0 : halfLineH2Deriv u₁ 0 = halfLineH2Deriv ψ₀ 0 - α * k := by
        dsimp only [u₁]
        rw [TauCeti.Wkp.halfLineH2Deriv_add, TauCeti.Wkp.halfLineH2Deriv_smul, he_deriv0]; ring
      rw [hv0, hd0]
      have hα_eq : (3 + lam * k) * α = -D := mul_div_cancel₀ _ hden_lt.ne
      dsimp only [D] at hα_eq
      linear_combination c₀ * hα_eq
  have hu_sym : tricrystalH2ToL2CLM u ∈ symmetricL2Subspace :=
    (mem_symmetricL2Subspace_iff _).mpr
      ⟨by simp [u, tricrystalH2ToL2CLM_apply], by simp [u, tricrystalH2ToL2CLM_apply]⟩
  refine ⟨⟨tricrystalH2ToL2CLM u, hu_dom⟩, hu_sym, ?_⟩
  rw [antiKinkSchrodingerOp_apply hu_dom, tricrystalL2_inner_eq]
  have hterm : ∀ j : Fin 3,
      ⟪tricrystalH2ToL2CLM u j,
        (potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
          (antiKinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
          tricrystalSecondDerivCLM c u) j⟫_ℝ ≤ -(3 * α ^ 2) / (2 * k) := fun j ↦ by
    rw [L2.inner_def, setInt_hl]
    have hlhs_int : IntegrableOn
        (fun x ↦ ⟪(tricrystalH2ToL2CLM u j : ℝ → ℝ) x,
          ((potentialCLM (antiKinkPotential c hc lam)
            (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
            (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u) j : ℝ → ℝ) x⟫_ℝ)
        (Ioi 0) volume := by
      rw [IntegrableOn, ← TauCeti.W1p.coe_halfLineOpens]
      exact (Lp.memLp _).integrable_mul (Lp.memLp _)
    have hrhs_int : IntegrableOn (fun x ↦ -(3 * α ^ 2) * Real.exp (-(2 * k) * x)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    have hmono : ∫ x in Ioi (0 : ℝ),
          ⟪(tricrystalH2ToL2CLM u j : ℝ → ℝ) x,
            ((potentialCLM (antiKinkPotential c hc lam)
              (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
              (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u) j : ℝ → ℝ) x⟫_ℝ ≤
        ∫ x in Ioi (0 : ℝ), -(3 * α ^ 2) * Real.exp (-(2 * k) * x) := by
      refine integral_mono_ae hlhs_int hrhs_int ?_
      have hval_u := TauCeti.Wkp.halfLineH2ValueL_apply u₁ ▸
        W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L u₁)
      have haddL : (halfLineH2SecondDerivL u₁ : HalfLineL2) =
          halfLineH2SecondDerivL ψ₀ + α • halfLineH2SecondDerivL e_k := by
        dsimp only [u₁]; rw [map_add, map_smul]
      have he2 : halfLineH2SecondDeriv e_k =ᵐ[volume.restrict (Ioi 0)]
          fun x ↦ k ^ 2 * Real.exp (-k * x) := by
        dsimp only [e_k]; exact halfLineH2SecondDeriv_mkHalfLineH2_ae _ _ _ _ _ _ _ _
      filter_upwards [ae_hl.mp (Lp.coeFn_add
          (potentialCLM (antiKinkPotential c hc lam)
            (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
            (tricrystalH2ToL2CLM u) j)
          (tricrystalSecondDerivCLM c u j)),
        potentialCLM_apply_ae (antiKinkPotential c hc lam)
          (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
          (tricrystalH2ToL2CLM u) j,
        ae_hl.mp (Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL u₁)),
        ae_hl.mp (Lp.ext_iff.mp haddL),
        ae_hl.mp (Lp.coeFn_add (halfLineH2SecondDerivL ψ₀) (α • halfLineH2SecondDerivL e_k)),
        ae_hl.mp (Lp.coeFn_smul α (halfLineH2SecondDerivL e_k)),
        hval_u, he2, antiKinkDerivH2_ode_ae (hc 0) a₀,
        ae_restrict_mem measurableSet_Ioi] with x h1 h2 h3 h4 h5 h6 hv he_x hode hx
      have hxj : (tricrystalH2ToL2CLM u j : ℝ → ℝ) x =
          halfLineH2Val ψ₀ x + α * Real.exp (-k * x) := by
        rw [tricrystalH2ToL2CLM_apply]
        change (halfLineH2ValueL u₁ : ℝ → ℝ) x = _
        rw [hv, ← TauCeti.Wkp.halfLineH2Val_def]
        dsimp only [u₁]
        rw [TauCeti.Wkp.halfLineH2Val_add, TauCeti.Wkp.halfLineH2Val_smul, he_val hx.le]
      have hLu : ((potentialCLM (antiKinkPotential c hc lam)
            (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
            (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u) j : ℝ → ℝ) x =
          α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) * Real.exp (-k * x) := by
        rw [PiLp.add_apply, h1, Pi.add_apply, h2, hxj, antiKinkPotential_eq_cos_kinkComponent,
          hc_eq j, ha_eq j, tricrystalSecondDerivCLM_apply]
        change _ + ((-(c j ^ 2)) • halfLineH2SecondDerivL u₁ : HalfLineL2) x = _
        rw [h3, Pi.smul_apply, smul_eq_mul, h4, h5, Pi.add_apply, h6, Pi.smul_apply, smul_eq_mul]
        change _ + -(c j ^ 2) * (halfLineH2SecondDeriv ψ₀ x + α * halfLineH2SecondDeriv e_k x) = _
        dsimp only [ψ₀, c₀]
        rw [he_x, hc_eq j, hode]
        field_simp [(hc 0).ne']; ring
      rw [RCLike.inner_apply, conj_trivial, hxj, hLu]
      have hψ_pos : 0 < halfLineH2Val ψ₀ x := by
        dsimp only [ψ₀]; rw [halfLineH2Val_antiKinkDerivH2 (hc 0) a₀ hx.le]
        exact antiKinkDeriv_pos (hc 0) a₀ x
      have hcos_le : Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2 ≤ -3 := by
        linarith [Real.abs_cos_le_one (kinkComponent c₀ a₀ x),
          (abs_le.mp (Real.abs_cos_le_one (kinkComponent c₀ a₀ x))).2]
      have hprod_le : (halfLineH2Val ψ₀ x + α * Real.exp (-k * x)) *
            (α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) * Real.exp (-k * x)) ≤
          (α * Real.exp (-k * x)) * (α * (-3) * Real.exp (-k * x)) := by
        have hneg1 : α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) *
            Real.exp (-k * x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα_pos.le (by linarith))
            (Real.exp_pos _).le
        have hle1 : α * Real.exp (-k * x) ≤ halfLineH2Val ψ₀ x + α * Real.exp (-k * x) := by
          linarith
        have hs1 : (halfLineH2Val ψ₀ x + α * Real.exp (-k * x)) *
              (α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) * Real.exp (-k * x)) ≤
            (α * Real.exp (-k * x)) *
              (α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) * Real.exp (-k * x)) :=
          mul_le_mul_of_nonpos_right hle1 hneg1
        have hs2 : (α * Real.exp (-k * x)) *
              (α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) * Real.exp (-k * x)) ≤
            (α * Real.exp (-k * x)) * (α * (-3) * Real.exp (-k * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcos_le hα_pos.le) (Real.exp_pos _).le)
            (mul_nonneg hα_pos.le (Real.exp_pos _).le)
        exact hs1.trans hs2
      have hexp2 : Real.exp (-k * x) * Real.exp (-k * x) = Real.exp (-(2 * k) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) * Real.exp (-k * x)) *
            (halfLineH2Val ψ₀ x + α * Real.exp (-k * x))
          = (halfLineH2Val ψ₀ x + α * Real.exp (-k * x)) *
              (α * (Real.cos (kinkComponent c₀ a₀ x) - c₀ ^ 2 * k ^ 2) * Real.exp (-k * x)) :=
              mul_comm _ _
        _ ≤ (α * Real.exp (-k * x)) * (α * (-3) * Real.exp (-k * x)) := hprod_le
        _ = -(3 * α ^ 2) * (Real.exp (-k * x) * Real.exp (-k * x)) := by ring
        _ = -(3 * α ^ 2) * Real.exp (-(2 * k) * x) := by rw [hexp2]
    have hint_exp : ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * k) * x) = (2 * k)⁻¹ := by
      have hd : ∀ x ∈ Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ ↦ -((2 * k)⁻¹) * Real.exp (-(2 * k) * t))
            (Real.exp (-(2 * k) * x)) x := fun x _ ↦
        (((hasDerivAt_id' x).const_mul (-(2 * k))).exp.const_mul (-((2 * k)⁻¹))).congr_deriv
          (by field_simp [hk_pos.ne'])
      have ht : Tendsto (fun t : ℝ ↦ -((2 * k)⁻¹) * Real.exp (-(2 * k) * t)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -(2 * k) * t) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))).congr
            fun t ↦ (neg_mul (2 * k) t).symm
        simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (-((2 * k)⁻¹))
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd
        (integrableOn_exp_mul_Ioi (by linarith) 0) ht
    rw [MeasureTheory.integral_const_mul, hint_exp] at hmono
    exact hmono.trans_eq (by ring)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm j
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hneg : (3 : ℝ) * (-(3 * α ^ 2) / (2 * k)) < 0 :=
    mul_neg_of_pos_of_neg three_pos
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity))
  linarith

/-- **Proposition `\ref{anti5main}`**: for `c₀ = c₁ = c₂ > 0` and `λ ∈ [-(π/2) c₀, 0)`, `L_λ` has
Morse index `1` and a unique negative eigenvalue `λ₀ < 0`. -/
theorem antiKinkSchrodinger_morseIndex_one_of_mem_Ico (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ}
    (hge : -(Real.pi / 2) * c 0 ≤ lam) (hlt : lam < 0) :
    HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2
      (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) 1 ∧
      ∃ lam₀ : ℝ, lam₀ < 0 ∧
        (lam₀ : ℂ) ∈ (antiKinkSchrodingerOp c hc lam).complexifyL2.spectrum ∧
        ∀ r : ℝ, r < 0 → (r : ℂ) ∈ (antiKinkSchrodingerOp c hc lam).complexifyL2.spectrum →
          r = lam₀ := by
  have hthresh_eq : -(Real.pi / 2) * (c 1 + c 2 - c 0) = -(Real.pi / 2) * c 0 := by
    rw [← hc₀₁, ← hc₁₂, ← hc₀₁]; ring
  have hthresh : -(Real.pi / 2) * (c 1 + c 2 - c 0) ≤ lam := hthresh_eq ▸ hge
  obtain ⟨w, _, hw_neg⟩ := antiKink_neg_witness_symmetric c hc hc₀₁ hc₁₂ hlt
  exact hasMorseIndex_one_of_neg_witness
    (dense_antiKinkSymSchrodingerOp_complexifyL2 c hc lam)
    (isFormalAdjoint_antiKinkSymSchrodingerOp c hc lam)
    (antiKinkSymSchrodingerOp_hasLowerBound_zero c hc hthresh)
    (deficiencyIndexPlus_antiKinkSymSchrodingerOp_le_one c hc lam)
    (antiKinkSymSchrodingerOp_le c hc lam)
    (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) ⟨w, hw_neg⟩

/-- On the open interval `( -(π/2) c₀, 0 )` (`c₀ = c₁ = c₂ > 0`), `0 ∉ σ((L_λ)_ℂ)` as well, so
`L_λ` satisfies the isolated spectral gap condition `σ((L_λ)_ℂ) ⊆ {λ₀} ∪ [r₀, ∞)`. -/
theorem antiKinkSchrodinger_morseIndex_one_and_gap_of_mem_Ioo (c : Fin 3 → ℝ)
    (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ}
    (hgt : -(Real.pi / 2) * c 0 < lam) (hlt : lam < 0) :
    HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2
      (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) 1 ∧
      ∃ (lam₀ r₀ : ℝ), lam₀ < 0 ∧ 0 < r₀ ∧
        (lam₀ : ℂ) ∈ (antiKinkSchrodingerOp c hc lam).complexifyL2.spectrum ∧
        (antiKinkSchrodingerOp c hc lam).complexifyL2.spectrum ⊆
          {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by
  obtain ⟨hmorse, lam₀, hlam₀, hmem, huniq⟩ :=
    antiKinkSchrodinger_morseIndex_one_of_mem_Ico c hc hc₀₁ hc₁₂ hgt.le hlt
  have hnd0 : (0 : ℂ) ∉ (antiKinkSchrodingerOp c hc lam).complexifyL2.nonDiscreteSpectrum := by
    rw [nonDiscreteSpectrum_antiKinkSchrodingerOp]
    rintro ⟨r, hr, h0⟩
    linarith [mem_Ici.mp hr, Complex.ofReal_injective h0]
  have hne : lam ≠ -(Real.pi / 2) * (c 1 + c 2 - c 0) := by
    have hthresh_eq : -(Real.pi / 2) * (c 1 + c 2 - c 0) = -(Real.pi / 2) * c 0 := by
      rw [← hc₀₁, ← hc₁₂, ← hc₀₁]; ring
    linarith
  have hpt0 := antiKinkSchrodinger_notMem_pointSpectrum_zero c hc hne
  obtain ⟨r₀, hr₀, hgap⟩ := spectral_gap_of_morseIndex_one
    (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) huniq hnd0 hpt0
  exact ⟨hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hgap⟩

/-- **Erratum #3 (`Proposition \ref{antimain4}`)**: for `c₀ = c₁ = c₂ > 0` and `λ ≥ 0`, `L_λ` is
nonnegative (`L_λ ≥ 0`), `0 ∈ ρ((L_λ)_ℂ)`, `L_λ` admits a strictly positive lower bound `r₀ > 0`,
and its Morse index is `0` (hence not `1` as claimed in `Proposition \ref{antimain4}`). -/
theorem antiKinkSchrodinger_erratum_nonneg_of_nonneg (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : 0 ≤ lam) :
    (antiKinkSchrodingerOp c hc lam).IsNonnegative ∧
      (0 : ℂ) ∈ (antiKinkSchrodingerOp c hc lam).complexifyL2.resolventSet ∧
      (∃ r₀ > 0, (antiKinkSchrodingerOp c hc lam).HasLowerBound r₀) ∧
      HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) 0 ∧
      ¬ HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) 1 := by
  have hnn := antiKinkSchrodingerOp_isNonnegative c hc hc₀₁ hc₁₂ hlam
  have hSA := isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam
  have hne : lam ≠ -(Real.pi / 2) * (c 1 + c 2 - c 0) := by
    have hthresh : -(Real.pi / 2) * (c 1 + c 2 - c 0) < 0 := by
      rw [← hc₀₁, ← hc₁₂, ← hc₀₁]; nlinarith [hc 0, Real.pi_pos]
    linarith
  have hnd0 : (0 : ℂ) ∉ (antiKinkSchrodingerOp c hc lam).complexifyL2.nonDiscreteSpectrum := by
    rw [nonDiscreteSpectrum_antiKinkSchrodingerOp]
    rintro ⟨r, hr, h0⟩
    linarith [mem_Ici.mp hr, Complex.ofReal_injective h0]
  have hz0 : (0 : ℂ) ∈ (antiKinkSchrodingerOp c hc lam).complexifyL2.resolventSet := by
    by_contra h0
    rw [← LinearPMap.mem_spectrum_iff] at h0
    exact antiKinkSchrodinger_notMem_pointSpectrum_zero c hc hne
      ((antiKinkSchrodingerOp c hc lam).complexifyL2.discreteSpectrum_subset_pointSpectrum
        (((antiKinkSchrodingerOp c hc lam).complexifyL2.discreteSpectrum_union_nonDiscreteSpectrum
          ▸ h0).resolve_right hnd0))
  have hm0 := hasMorseIndex_zero_of_isNonnegative hSA hnn
  have hm_ne1 : ¬ HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2 hSA 1 := fun hm1 ↦ by
    have h0' := (hasMorseIndex_iff_finiteDimensional_finrank _ hSA 0).mp hm0
    have h1' := (hasMorseIndex_iff_finiteDimensional_finrank _ hSA 1).mp hm1
    exact absurd (h0'.2.symm.trans h1'.2) (by decide)
  exact ⟨hnn, hz0, exists_pos_lowerBound_of_isNonnegative_of_zero_mem_resolventSet hSA hnn hz0,
    hm0, hm_ne1⟩

/-- **Disproof of `Proposition \ref{antimain4}` (`arXiv:2104.09911v1`)**: under all standing and
local hypotheses (`c₀ = c₁ = c₂ > 0`, `λ ≥ 0`), `L_λ` does not have Morse index `1` (its Morse
index is `0`). -/
theorem proposition_antimain4_disproof :
    ¬ (∀ (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j), c 0 = c 1 → c 1 = c 2 →
      ∀ lam : ℝ, 0 ≤ lam →
        HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2
          (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) 1) := by
  intro hfalse
  have herr := antiKinkSchrodinger_erratum_nonneg_of_nonneg (fun _ ↦ 1) (fun _ ↦ one_pos)
    rfl rfl (le_refl (0 : ℝ))
  exact herr.2.2.2.2 (hfalse (fun _ ↦ 1) (fun _ ↦ one_pos) rfl rfl 0 (le_refl (0 : ℝ)))

/-- Unconditional non-degenerate witness for `Proposition \ref{anti5main}` and Erratum #3
(`Proposition \ref{antimain4}`) at `c = (1, 1, 1)`: the standing equal-velocity hypotheses hold,
`L_{-1}` has Morse index `1` (`-1 ∈ [-(π/2) c₀, 0)`), and for every `λ ≥ 0`, `L_λ` is nonnegative,
`0 ∈ ρ((L_λ)_ℂ)`, and `L_λ` has Morse index `0` (not `1`). -/
theorem proposition_antimain4_nonempty_witness :
    let c : Fin 3 → ℝ := fun _ ↦ 1
    ∃ hc : ∀ j, 0 < c j,
      (∀ j, 0 < c j ∧ c 0 = c 1 ∧ c 1 = c 2) ∧
      HasMorseIndex (antiKinkSchrodingerOp c hc (-1)).complexifyL2
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc (-1)) 1 ∧
      ∀ lam : ℝ, 0 ≤ lam →
        (antiKinkSchrodingerOp c hc lam).IsNonnegative ∧
        (0 : ℂ) ∈ (antiKinkSchrodingerOp c hc lam).complexifyL2.resolventSet ∧
        HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2
          (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) 0 ∧
        ¬ HasMorseIndex (antiKinkSchrodingerOp c hc lam).complexifyL2
          (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) 1 := by
  intro c
  have hc : ∀ j, 0 < c j := fun _ ↦ one_pos
  have hge : -(Real.pi / 2) * c 0 ≤ (-1 : ℝ) := by
    have : c 0 = 1 := rfl
    rw [this]
    linarith [Real.two_le_pi]
  refine ⟨hc, fun j ↦ ⟨hc j, rfl, rfl⟩,
    (antiKinkSchrodinger_morseIndex_one_of_mem_Ico c hc rfl rfl hge (by norm_num)).1,
    fun lam hlam ↦ ?_⟩
  have herr := antiKinkSchrodinger_erratum_nonneg_of_nonneg c hc rfl rfl hlam
  exact ⟨herr.1, herr.2.1, herr.2.2.2.1, herr.2.2.2.2⟩

end Papers.arxiv_2104_09911

end
