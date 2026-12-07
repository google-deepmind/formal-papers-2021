module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A novel second-order
   nonstandard finite difference method for solving one-dimensional autonomous dynamical
   systems", arXiv:2105.15196, https://arxiv.org/abs/2105.15196, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106654. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15196.Systems

import Mathlib.Analysis.Calculus.Taylor

/-!
# General Multi-Dimensional Second-Order NSFD Method and Benchmark Systems

This module formalizes the general $d$-dimensional nonstandard finite difference (NSFD) method and
the Lotka–Volterra and SIRS benchmark decompositions in the second half of Subsection 4.5
("An extension of the NSFD method for systems of ODEs", lines 738–773 of
`TuanHM_ver2.tex`, `arXiv:2105.15196v3`) of Manh Tuan Hoang,
*A novel second-order nonstandard finite difference method for solving one-dimensional autonomous
dynamical systems*.

## Main declarations

* **General `d`-dimensional NSFD method**:
  `Papers.«arxiv-2105.15196».IsSystemPosMulNegDecomp`,
  `Papers.«arxiv-2105.15196».systemNSFDStep`,
  `Papers.«arxiv-2105.15196».systemNSFDStep_eq_add_div`,
  `Papers.«arxiv-2105.15196».isSystemPositivityPreserving_systemNSFDStep`,
  `Papers.«arxiv-2105.15196».fixedPt_systemNSFDStep_eq_zero_set`,
  `Papers.«arxiv-2105.15196».isSystemOrderAccurateOn_two_systemNSFDStep`,
  `Papers.«arxiv-2105.15196».systemNSFDStep_secondOrder_positive_witness`.
* **Lotka–Volterra and SIRS benchmarks**:
  `Papers.«arxiv-2105.15196».lotkaVolterraRHS`,
  `Papers.«arxiv-2105.15196».lotkaVolterraPos`,
  `Papers.«arxiv-2105.15196».lotkaVolterraNeg`,
  `Papers.«arxiv-2105.15196».isSystemPosMulNegDecomp_lotkaVolterra`,
  `Papers.«arxiv-2105.15196».isSystemPositivityPreserving_lotkaVolterra`,
  `Papers.«arxiv-2105.15196».sirsRHS`,
  `Papers.«arxiv-2105.15196».sum_sirsRHS_eq_zero`,
  `Papers.«arxiv-2105.15196».sirsPos`,
  `Papers.«arxiv-2105.15196».sirsNeg`,
  `Papers.«arxiv-2105.15196».isSystemPosMulNegDecomp_sirs`,
  `Papers.«arxiv-2105.15196».isSystemPositivityPreserving_sirs`.

## Source correspondence

* `TuanHM_ver2.tex`, Subsection 4.5 (lines 738–773):
  - General $d$-dimensional system `\eqref{eq:34}`, multiplicative-negative representation
    `\eqref{eq:35}`, and nonstandard scheme `\eqref{eq:36}` (lines 738–756):
    `Papers.«arxiv-2105.15196».IsSystemPosMulNegDecomp`,
    `Papers.«arxiv-2105.15196».systemNSFDStep`,
    `Papers.«arxiv-2105.15196».systemNSFDStep_eq_add_div`,
    `Papers.«arxiv-2105.15196».isSystemPositivityPreserving_systemNSFDStep`,
    `Papers.«arxiv-2105.15196».fixedPt_systemNSFDStep_eq_zero_set`,
    `Papers.«arxiv-2105.15196».isSystemOrderAccurateOn_two_systemNSFDStep`,
    `Papers.«arxiv-2105.15196».systemNSFDStep_secondOrder_positive_witness`.
  - Classical Lotka–Volterra decomposition `\eqref{eq:38}` (lines 758–764) and classical SIRS
    epidemic model Equation `(40)` (lines 765–772):
    `Papers.«arxiv-2105.15196».lotkaVolterraRHS`,
    `Papers.«arxiv-2105.15196».lotkaVolterraPos`,
    `Papers.«arxiv-2105.15196».lotkaVolterraNeg`,
    `Papers.«arxiv-2105.15196».isSystemPosMulNegDecomp_lotkaVolterra`,
    `Papers.«arxiv-2105.15196».isSystemPositivityPreserving_lotkaVolterra`,
    `Papers.«arxiv-2105.15196».sirsRHS`,
    `Papers.«arxiv-2105.15196».sum_sirsRHS_eq_zero`,
    `Papers.«arxiv-2105.15196».sirsPos`,
    `Papers.«arxiv-2105.15196».sirsNeg`,
    `Papers.«arxiv-2105.15196».isSystemPosMulNegDecomp_sirs`,
    `Papers.«arxiv-2105.15196».isSystemPositivityPreserving_sirs`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, line 750), `\eqref{eq:36}` omits coordinate subscripts
  on $y^n$ and $f^-(y^n)$ in $\alpha_i y^n f_i^-(y^n) + \beta_i y_i^{n+1} f^-(y^n)$; formalized with
  coordinatewise $y_i$ and $f_i^-(y)$ in `Papers.«arxiv-2105.15196».systemNSFDStep`.
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter Function Set Topology
open scoped ContDiff

section GeneralSystemNSFD

private lemma tendsto_nhdsGT_zero_of_contDiffOn_Ici {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    (hψ0 : ψ 0 = 0) : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (by simpa [hψ0] using (hψ.continuousOn 0 le_rfl).tendsto :
    Tendsto ψ (𝓝[Ici (0 : ℝ)] 0) (𝓝 0)).mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)

private lemma eventually_one_add_mul_ne_zero_Ici {ψ : ℝ → ℝ} (b : ℝ)
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 1 + b * ψ h ≠ 0 := by
  have hc : Tendsto (fun h ↦ 1 + b * ψ h) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_nhdsGT_zero_of_contDiffOn_Ici hψ hψ0).const_mul b)
  filter_upwards [hc.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with h hh
  linarith

private lemma ratio_denom_taylor_isBigO_Ici {ψ : ℝ → ℝ} (b : ℝ)
    (hψ : ContDiffOn ℝ 3 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hψ1 : derivWithin ψ (Ici 0) 0 = 1) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ ψ h / (1 + b * ψ h) -
        (h + (iteratedDerivWithin 2 ψ (Ici 0) 0 - 2 * b) / 2 * h ^ 2))
      (fun h ↦ h ^ 3) := by
  let d₂ : ℝ := iteratedDerivWithin 2 ψ (Ici 0) 0
  have hd1_eq : EqOn (derivWithin ψ (Icc 0 1)) (derivWithin ψ (Ici 0)) (Icc 0 1) := fun s hs ↦
    ((hψ.differentiableOn (by norm_num) s hs.1).hasDerivWithinAt.mono
      Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  have hd1_icc : iteratedDerivWithin 1 ψ (Icc 0 1) 0 = 1 := by
    rw [iteratedDerivWithin_one, hd1_eq ⟨le_rfl, zero_le_one⟩, hψ1]
  have hd2_icc : iteratedDerivWithin 2 ψ (Icc 0 1) 0 = d₂ := by
    have hd_diff : DifferentiableWithinAt ℝ (derivWithin ψ (Ici 0)) (Ici 0) 0 :=
      (((hψ.of_le (by norm_num)).derivWithin (uniqueDiffOn_Ici 0)
        (m := 1) le_rfl).differentiableOn one_ne_zero) 0 le_rfl
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1_eq (hd1_eq ⟨le_rfl, zero_le_one⟩),
      (hd_diff.hasDerivWithinAt.mono Icc_subset_Ici_self).derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
    dsimp [d₂]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 2)
    (hψ.mono Icc_subset_Ici_self)
  have hr : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ ψ h - (h + d₂ / 2 * h ^ 2))
      (fun h ↦ h ^ 3) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨max C 0, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    have hrem := hC h ⟨hh.1.le, hh.2⟩
    have htaylor : taylorWithinEval ψ 2 (Icc 0 1) 0 h = h + d₂ / 2 * h ^ 2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, hψ0, hd1_icc, hd2_icc,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, sub_zero, smul_eq_mul]; ring
    rw [htaylor, sub_zero] at hrem; rw [Real.norm_of_nonneg (pow_nonneg hh.1.le 3)]
    exact hrem.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh.1.le 3))
  have hcont0 : Tendsto (fun h ↦ 1 + b * ψ h) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_nhdsGT_zero_of_contDiffOn_Ici (hψ.of_le (by norm_num)) hψ0).const_mul b)
  let q₁ : ℝ → ℝ := fun h ↦ 1 - b * (h + (d₂ - 2 * b) / 2 * h ^ 2)
  let q₂ : ℝ → ℝ := fun h ↦ b * (d₂ - b + d₂ * (d₂ - 2 * b) / 4 * h)
  have hq₁ : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ q₁ h / (1 + b * ψ h))
      (fun _ ↦ (1 : ℝ)) :=
    ((((by fun_prop : Continuous q₁).tendsto 0).mono_left nhdsWithin_le_nhds).div hcont0
      one_ne_zero).isBigO_one ℝ
  have hq₂ : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ q₂ h / (1 + b * ψ h))
      (fun _ ↦ (1 : ℝ)) :=
    ((((by fun_prop : Continuous q₂).tendsto 0).mono_left nhdsWithin_le_nhds).div hcont0
      one_ne_zero).isBigO_one ℝ
  refine ((hq₁.mul hr).sub (hq₂.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) _))).congr' ?_
    (Eventually.of_forall fun h ↦ one_mul (h ^ 3))
  filter_upwards [eventually_one_add_mul_ne_zero_Ici b (hψ.of_le (by norm_num)) hψ0] with h hden
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div (q₂ h), ← sub_div, div_sub' hden]
  congr 1; dsimp [q₁, q₂, d₂]; ring

/-- A `d`-dimensional vector field `F : (Fin d → ℝ) → (Fin d → ℝ)` admits a **multiplicative-
negative decomposition** `F y i = FPos y i + y i * FNeg y i` on `nonnegOrthant d` if each
coordinate of `FPos, FNeg` is `C¹` on `nonnegOrthant d`, `0 ≤ FPos y i`, and `FNeg y i ≤ 0` for
all `y ∈ nonnegOrthant d` and `i : Fin d`. -/
def IsSystemPosMulNegDecomp {d : ℕ} (F FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  (∀ i, ContDiffOn ℝ 1 (fun y ↦ FPos y i) (nonnegOrthant d)) ∧
  (∀ i, ContDiffOn ℝ 1 (fun y ↦ FNeg y i) (nonnegOrthant d)) ∧
  (∀ y ∈ nonnegOrthant d, ∀ i, 0 ≤ FPos y i) ∧
  (∀ y ∈ nonnegOrthant d, ∀ i, FNeg y i ≤ 0) ∧
  ∀ y ∈ nonnegOrthant d, ∀ i, F y i = FPos y i + y i * FNeg y i

theorem isSystemPosMulNegDecomp_def {d : ℕ} (F FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ)) :
    IsSystemPosMulNegDecomp F FPos FNeg =
      ((∀ i, ContDiffOn ℝ 1 (fun y ↦ FPos y i) (nonnegOrthant d)) ∧
       (∀ i, ContDiffOn ℝ 1 (fun y ↦ FNeg y i) (nonnegOrthant d)) ∧
       (∀ y ∈ nonnegOrthant d, ∀ i, 0 ≤ FPos y i) ∧ (∀ y ∈ nonnegOrthant d, ∀ i, FNeg y i ≤ 0) ∧
       ∀ y ∈ nonnegOrthant d, ∀ i, F y i = FPos y i + y i * FNeg y i) := rfl

@[simp, grind =] theorem isSystemPosMulNegDecomp_iff {d : ℕ}
    {F FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ)} :
    IsSystemPosMulNegDecomp F FPos FNeg ↔
      (∀ i, ContDiffOn ℝ 1 (fun y ↦ FPos y i) (nonnegOrthant d)) ∧
      (∀ i, ContDiffOn ℝ 1 (fun y ↦ FNeg y i) (nonnegOrthant d)) ∧
      (∀ y ∈ nonnegOrthant d, ∀ i, 0 ≤ FPos y i) ∧ (∀ y ∈ nonnegOrthant d, ∀ i, FNeg y i ≤ 0) ∧
      ∀ y ∈ nonnegOrthant d, ∀ i, F y i = FPos y i + y i * FNeg y i := Iff.rfl

/-- Explicit one-step map of the general `d`-dimensional NSFD scheme:
`yᵢ^{n+1} = (yᵢ + φᵢ(y, h) FPosᵢ(y) + φᵢ(y, h) αᵢ yᵢ FNegᵢ(y)) / (1 - φᵢ(y, h) βᵢ FNegᵢ(y))`. -/
noncomputable def systemNSFDStep {d : ℕ} (FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : Fin d → (Fin d → ℝ) → ℝ → ℝ) (α β : Fin d → ℝ) (h : ℝ)
    (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  (y i + φ i y h * FPos y i + φ i y h * α i * y i * FNeg y i) /
    (1 - φ i y h * β i * FNeg y i)

theorem systemNSFDStep_def {d : ℕ} (FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : Fin d → (Fin d → ℝ) → ℝ → ℝ) (α β : Fin d → ℝ) (h : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    systemNSFDStep FPos FNeg φ α β h y i =
      (y i + φ i y h * FPos y i + φ i y h * α i * y i * FNeg y i) /
        (1 - φ i y h * β i * FNeg y i) := rfl

@[simp, grind =] theorem systemNSFDStep_apply {d : ℕ} (FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : Fin d → (Fin d → ℝ) → ℝ → ℝ) (α β : Fin d → ℝ) (h : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    systemNSFDStep FPos FNeg φ α β h y i =
      (y i + φ i y h * FPos y i + φ i y h * α i * y i * FNeg y i) /
        (1 - φ i y h * β i * FNeg y i) := rfl

/-- Residual form of `systemNSFDStep` at coordinate `i` when `α i + β i = 1`,
`F y i = FPos y i + y i * FNeg y i`, and `1 - φ i y h * β i * FNeg y i ≠ 0`. -/
theorem systemNSFDStep_eq_add_div {d : ℕ} {F FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ)}
    {φ : Fin d → (Fin d → ℝ) → ℝ → ℝ} {α β : Fin d → ℝ} {h : ℝ} {y : Fin d → ℝ} {i : Fin d}
    (hsum : α i + β i = 1) (hF : F y i = FPos y i + y i * FNeg y i)
    (hden : 1 - φ i y h * β i * FNeg y i ≠ 0) :
    systemNSFDStep FPos FNeg φ α β h y i =
      y i + φ i y h * F y i / (1 - φ i y h * β i * FNeg y i) := by
  rw [systemNSFDStep_apply,
    show (y i + φ i y h * FPos y i + φ i y h * α i * y i * FNeg y i) /
        (1 - φ i y h * β i * FNeg y i) =
        (y i * (1 - φ i y h * β i * FNeg y i) + φ i y h * F y i) /
          (1 - φ i y h * β i * FNeg y i) by
      congr 1; rw [hF]; linear_combination (φ i y h * y i * FNeg y i) * hsum,
    add_div, mul_div_cancel_right₀ _ hden]

/-- **Unconditional orthant positivity of `systemNSFDStep`**: under `IsSystemPosMulNegDecomp`,
`α i ≤ 0`, `0 ≤ β i`, and `0 ≤ φ i y h` on `nonnegOrthant d × (0, ∞)`, `systemNSFDStep` preserves
`nonnegOrthant d` for all `h > 0`. -/
theorem isSystemPositivityPreserving_systemNSFDStep {d : ℕ}
    {F FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ)} {φ : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    {α β : Fin d → ℝ} (hdec : IsSystemPosMulNegDecomp F FPos FNeg)
    (hα : ∀ i, α i ≤ 0) (hβ : ∀ i, 0 ≤ β i)
    (hφ : ∀ i, ∀ y ∈ nonnegOrthant d, ∀ h > 0, 0 ≤ φ i y h) :
    IsSystemPositivityPreserving (systemNSFDStep FPos FNeg φ α β) := by
  rw [isSystemPositivityPreserving_iff_mapsTo]
  intro h hh y hy
  rw [mem_nonnegOrthant_iff]; intro i
  have hp := hφ i y hy h hh; have hfp := hdec.2.2.1 y hy i
  have hfn := hdec.2.2.2.1 y hy i; have hyi := mem_nonnegOrthant_iff.mp hy i
  rw [systemNSFDStep_apply]
  refine div_nonneg ?_ ?_
  · have h1 : 0 ≤ φ i y h * FPos y i := mul_nonneg hp hfp
    have h2 : 0 ≤ φ i y h * α i * y i * FNeg y i := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp (hα i)) hyi) hfn
    linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (hβ i)) hfn]

/-- **Fixed-point equivalence on `nonnegOrthant d`**: when `α i + β i = 1`, `0 ≤ β i`, and
`0 < φ i y h` on `nonnegOrthant d`, the fixed points of `systemNSFDStep ... h` in `nonnegOrthant d`
coincide with `{y ∈ nonnegOrthant d | F y = 0}`. -/
theorem fixedPt_systemNSFDStep_eq_zero_set {d : ℕ}
    {F FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ)} {φ : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    {α β : Fin d → ℝ} {h : ℝ} (hdec : IsSystemPosMulNegDecomp F FPos FNeg)
    (hsum : ∀ i, α i + β i = 1) (hβ : ∀ i, 0 ≤ β i)
    (hφ : ∀ i, ∀ y ∈ nonnegOrthant d, 0 < φ i y h) :
    {y ∈ nonnegOrthant d | IsFixedPt (systemNSFDStep FPos FNeg φ α β h) y} =
      {y ∈ nonnegOrthant d | F y = 0} := by
  have hden : ∀ y ∈ nonnegOrthant d, ∀ i, 0 < 1 - φ i y h * β i * FNeg y i := fun y hy i ↦ by
    have hnp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hφ i y hy).le (hβ i))
      (hdec.2.2.2.1 y hy i)
    linarith
  ext y; simp only [mem_sep_iff, IsFixedPt, funext_iff, Pi.zero_apply]
  refine ⟨fun ⟨hy, hfix⟩ ↦ ⟨hy, fun i ↦ ?_⟩, fun ⟨hy, hzero⟩ ↦ ⟨hy, fun i ↦ ?_⟩⟩
  · have hden_pos := hden y hy i
    have hres := systemNSFDStep_eq_add_div (hsum i) (hdec.2.2.2.2 y hy i) hden_pos.ne'
    have hfrac : φ i y h * F y i / (1 - φ i y h * β i * FNeg y i) = 0 := by linarith [hfix i]
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hfrac).resolve_right hden_pos.ne')).resolve_left
      (hφ i y hy).ne'
  · rw [systemNSFDStep_eq_add_div (hsum i) (hdec.2.2.2.2 y hy i) (hden y hy i).ne', hzero i]; simp

/-- **`d`-dimensional second-order accuracy criterion**: on `S ⊆ nonnegOrthant d`,
`systemNSFDStep` is accurate of order `2` if `F` is `C²` on `nonnegOrthant d`, `α i + β i = 1`,
`F y i = FPos y i + y i * FNeg y i`, each `h ↦ φ i y h` is `C³` on `[0, ∞)` with `φ i y 0 = 0`,
`derivWithin (φ i y) (Ici 0) 0 = 1`, and at every `y ∈ S` and `i : Fin d`,
`F y i * (∂²φᵢ/∂h²(y, 0) + 2 βᵢ FNegᵢ(y)) = (fderivWithin ℝ F (nonnegOrthant d) y (F y)) i`. -/
theorem isSystemOrderAccurateOn_two_systemNSFDStep {d : ℕ}
    {F FPos FNeg : (Fin d → ℝ) → (Fin d → ℝ)} {φ : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    {α β : Fin d → ℝ} {S : Set (Fin d → ℝ)}
    (hS : S ⊆ nonnegOrthant d) (hF : ContDiffOn ℝ 2 F (nonnegOrthant d))
    (hsum : ∀ i, α i + β i = 1)
    (hdecomp : ∀ y ∈ S, ∀ i, F y i = FPos y i + y i * FNeg y i)
    (hφ : ∀ i, ∀ y ∈ S, ContDiffOn ℝ 3 (φ i y) (Ici 0))
    (hφ0 : ∀ i, ∀ y ∈ S, φ i y 0 = 0)
    (hφ1 : ∀ i, ∀ y ∈ S, derivWithin (φ i y) (Ici 0) 0 = 1)
    (hord : ∀ y ∈ S, ∀ i,
      F y i * (iteratedDerivWithin 2 (φ i y) (Ici 0) 0 + 2 * β i * FNeg y i) =
        fderivWithin ℝ F (nonnegOrthant d) y (F y) i) :
    IsSystemOrderAccurateOn 2 F (systemNSFDStep FPos FNeg φ α β) S := fun T hT y hy t ht ↦ by
  have htay := systemTaylor_two_isBigO_of_isLocalForwardODESol hT hF (hy.mono_domain hS) ht
  have hyt : y t ∈ S := hy.mem_domain (Ico_subset_Icc_self ht)
  have hstep : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ systemNSFDStep FPos FNeg φ α β h (y t) -
        (y t + h • F (y t) + (h ^ 2 / 2) • fderivWithin ℝ F (nonnegOrthant d) (y t) (F (y t))))
      (fun h ↦ h ^ 3) := by
    rw [Asymptotics.isBigO_pi]; intro i
    have hden := eventually_one_add_mul_ne_zero_Ici (-β i * FNeg (y t) i)
      ((hφ i (y t) hyt).of_le (by norm_num)) (hφ0 i (y t) hyt)
    have hrat := (ratio_denom_taylor_isBigO_Ici (-β i * FNeg (y t) i)
      (hφ i (y t) hyt) (hφ0 i (y t) hyt) (hφ1 i (y t) hyt)).const_mul_left (F (y t) i)
    refine hrat.congr' ?_ EventuallyEq.rfl
    filter_upwards [hden] with h hd
    have hden_eq : 1 + -β i * FNeg (y t) i * φ i (y t) h = 1 - φ i (y t) h * β i * FNeg (y t) i :=
      by ring
    have hd' : 1 - φ i (y t) h * β i * FNeg (y t) i ≠ 0 := hden_eq ▸ hd
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [systemNSFDStep_eq_add_div (hsum i) (hdecomp (y t) hyt i) hd', ← hord (y t) hyt i, hden_eq]
    ring
  refine (htay.sub hstep).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl; abel_nf

/-- **Nontrivial positive second-order multi-dimensional NSFD witness**: on `Fin 2 → ℝ` with
`F y 0 = 2 * y 0 - y 0 = y 0` and `F y 1 = 3 * y 1 - y 1 = 2 * y 1` (`α = 0`, `β = 1`),
`φ 0 _ h = planarExpSecondOrderDenom (-3) h` and `φ 1 _ h = planarExpSecondOrderDenom (-4) h`
yield strictly positive denominators, a `C¹` multiplicative-negative decomposition,
unconditional orthant positivity preservation, exact fixed-point set equality on `nonnegOrthant 2`,
and second-order accuracy on `nonnegOrthant 2`. -/
theorem systemNSFDStep_secondOrder_positive_witness :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i ↦ (if i = 0 then 1 else 2) * y i
    let FPos : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i ↦ (if i = 0 then 2 else 3) * y i
    let FNeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ -1
    let φ : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ :=
      fun i _ h ↦ planarExpSecondOrderDenom (if i = 0 then -3 else -4) h
    (∀ i, ∀ y ∈ nonnegOrthant 2, ∀ h > 0, 0 < φ i y h) ∧
    IsSystemPosMulNegDecomp F FPos FNeg ∧
    IsSystemPositivityPreserving (systemNSFDStep FPos FNeg φ 0 1) ∧
    (∀ h > 0,
      {y ∈ nonnegOrthant 2 | IsFixedPt (systemNSFDStep FPos FNeg φ 0 1 h) y} =
        {y ∈ nonnegOrthant 2 | F y = 0}) ∧
    IsSystemOrderAccurateOn 2 F (systemNSFDStep FPos FNeg φ 0 1) (nonnegOrthant 2) := by
  intro F FPos FNeg φ
  have hproj : ∀ j : Fin 2, ContDiffOn ℝ 1 (fun y : Fin 2 → ℝ ↦ y j) (nonnegOrthant 2) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff.contDiffOn
  have hφ_pos : ∀ i, ∀ y ∈ nonnegOrthant 2, ∀ h > 0, 0 < φ i y h :=
    fun _ _ _ _ hh ↦ planarExpSecondOrderDenom_pos hh
  have hdecomp : IsSystemPosMulNegDecomp F FPos FNeg := by
    refine ⟨fun i ↦ contDiffOn_const.mul (hproj i), fun _ ↦ contDiffOn_const,
      fun y hy i ↦ ?_, fun _ _ _ ↦ by norm_num, fun y _ i ↦ ?_⟩
    · fin_cases i <;> exact mul_nonneg (by norm_num) (mem_nonnegOrthant_iff.mp hy _)
    · fin_cases i <;> dsimp [F, FPos, FNeg] <;> ring
  refine ⟨hφ_pos, hdecomp,
    isSystemPositivityPreserving_systemNSFDStep hdecomp (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      (fun i y hy h hh ↦ (hφ_pos i y hy h hh).le),
    fun h hh ↦ fixedPt_systemNSFDStep_eq_zero_set hdecomp (fun _ ↦ by simp)
      (fun _ ↦ zero_le_one) (fun i y hy ↦ hφ_pos i y hy h hh), ?_⟩
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      (if i = 0 then (1 : ℝ) else 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hF_eq : F = ⇑L := by
    ext y i
    by_cases hi : i = 0 <;> simp [F, L, hi]
  have hF_smooth : ContDiffOn ℝ 2 F (nonnegOrthant 2) := by
    rw [hF_eq]
    exact L.contDiff.contDiffOn
  refine isSystemOrderAccurateOn_two_systemNSFDStep Subset.rfl hF_smooth (fun _ ↦ by simp)
    hdecomp.2.2.2.2
    (fun i _ _ ↦ (contDiff_planarExpSecondOrderDenom _).contDiffOn)
    (fun i _ _ ↦ planarExpSecondOrderDenom_apply_zero _)
    (fun i _ _ ↦ derivWithin_planarExpSecondOrderDenom_zero _)
    (fun y hy i ↦ ?_)
  have hF_deriv : HasFDerivAt F L y := by
    rw [hF_eq]
    exact L.hasFDerivAt
  rw [hF_deriv.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_nonnegOrthant 2 y hy)]
  dsimp only [φ]
  rw [iteratedDerivWithin_two_planarExpSecondOrderDenom_zero]
  fin_cases i <;> simp [F, FNeg, L] <;> ring

/-- Right-hand side of the classical Lotka–Volterra predator-prey system on `Fin 2 → ℝ`. -/
def lotkaVolterraRHS (a b c e : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  match i with | 0 => a * y 0 - b * y 0 * y 1 | 1 => -c * y 1 + e * y 0 * y 1
theorem lotkaVolterraRHS_def (a b c e : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) :
    lotkaVolterraRHS a b c e y i =
      match i with | 0 => a * y 0 - b * y 0 * y 1 | 1 => -c * y 1 + e * y 0 * y 1 := rfl
@[simp, grind =] theorem lotkaVolterraRHS_zero (a b c e : ℝ) (y : Fin 2 → ℝ) :
    lotkaVolterraRHS a b c e y 0 = a * y 0 - b * y 0 * y 1 := rfl
@[simp, grind =] theorem lotkaVolterraRHS_one (a b c e : ℝ) (y : Fin 2 → ℝ) :
    lotkaVolterraRHS a b c e y 1 = -c * y 1 + e * y 0 * y 1 := rfl

/-- Nonnegative additive part of the classical Lotka–Volterra multiplicative-negative
decomposition. -/
def lotkaVolterraPos (a e : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  match i with | 0 => a * y 0 | 1 => e * y 0 * y 1
theorem lotkaVolterraPos_def (a e : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) :
    lotkaVolterraPos a e y i = match i with | 0 => a * y 0 | 1 => e * y 0 * y 1 := rfl
@[simp, grind =] theorem lotkaVolterraPos_zero (a e : ℝ) (y : Fin 2 → ℝ) :
    lotkaVolterraPos a e y 0 = a * y 0 := rfl
@[simp, grind =] theorem lotkaVolterraPos_one (a e : ℝ) (y : Fin 2 → ℝ) :
    lotkaVolterraPos a e y 1 = e * y 0 * y 1 := rfl

/-- Nonpositive multiplicative factor of the classical Lotka–Volterra decomposition. -/
def lotkaVolterraNeg (b c : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  match i with | 0 => -(b * y 1) | 1 => -c
theorem lotkaVolterraNeg_def (b c : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) :
    lotkaVolterraNeg b c y i = match i with | 0 => -(b * y 1) | 1 => -c := rfl
@[simp, grind =] theorem lotkaVolterraNeg_zero (b c : ℝ) (y : Fin 2 → ℝ) :
    lotkaVolterraNeg b c y 0 = -(b * y 1) := rfl
@[simp, grind =] theorem lotkaVolterraNeg_one (b c : ℝ) (y : Fin 2 → ℝ) :
    lotkaVolterraNeg b c y 1 = -c := rfl

/-- The classical Lotka–Volterra predator-prey system (`a, b, c, e > 0`) admits a `C¹`
multiplicative-negative decomposition on `nonnegOrthant 2`. -/
theorem isSystemPosMulNegDecomp_lotkaVolterra {a b c e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    IsSystemPosMulNegDecomp (lotkaVolterraRHS a b c e)
      (lotkaVolterraPos a e) (lotkaVolterraNeg b c) := by
  have hproj : ∀ j : Fin 2, ContDiffOn ℝ 1 (fun y : Fin 2 → ℝ ↦ y j) (nonnegOrthant 2) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff.contDiffOn
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun y hy i ↦ ?_, fun y hy i ↦ ?_, fun y _ i ↦ ?_⟩
  · fin_cases i <;> [exact contDiffOn_const.mul (hproj 0);
      exact (contDiffOn_const.mul (hproj 0)).mul (hproj 1)]
  · fin_cases i <;> [exact (contDiffOn_const.mul (hproj 1)).neg; exact contDiffOn_const]
  · fin_cases i <;> [exact mul_nonneg ha.le (mem_nonnegOrthant_iff.mp hy 0);
      exact mul_nonneg (mul_nonneg he.le (mem_nonnegOrthant_iff.mp hy 0))
        (mem_nonnegOrthant_iff.mp hy 1)]
  · fin_cases i <;> [exact neg_nonpos.mpr (mul_nonneg hb.le (mem_nonnegOrthant_iff.mp hy 1));
      exact neg_nonpos.mpr hc.le]
  · fin_cases i <;> simp [lotkaVolterraRHS_def, lotkaVolterraPos_def, lotkaVolterraNeg_def] <;> ring

/-- Unconditional orthant positivity of `systemNSFDStep` for the classical Lotka–Volterra
predator-prey system. -/
theorem isSystemPositivityPreserving_lotkaVolterra {a b c e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    {φ : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ} {α β : Fin 2 → ℝ}
    (hα : ∀ i, α i ≤ 0) (hβ : ∀ i, 0 ≤ β i)
    (hφ : ∀ i, ∀ y ∈ nonnegOrthant 2, ∀ h > 0, 0 ≤ φ i y h) :
    IsSystemPositivityPreserving
      (systemNSFDStep (lotkaVolterraPos a e) (lotkaVolterraNeg b c) φ α β) :=
  isSystemPositivityPreserving_systemNSFDStep
    (isSystemPosMulNegDecomp_lotkaVolterra ha hb hc he) hα hβ hφ

/-- Right-hand side of the classical 3-compartment SIRS epidemic model on `Fin 3 → ℝ`
(`y 0 = S`, `y 1 = I`, `y 2 = R`). -/
noncomputable def sirsRHS (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => -(βRate / N) * y 0 * y 1 + μ * y 2 | 1 => (βRate / N) * y 0 * y 1 - γ * y 1
  | 2 => γ * y 1 - μ * y 2
theorem sirsRHS_def (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    sirsRHS βRate μ γ N y i = match i with
      | 0 => -(βRate / N) * y 0 * y 1 + μ * y 2 | 1 => (βRate / N) * y 0 * y 1 - γ * y 1
      | 2 => γ * y 1 - μ * y 2 := rfl
@[simp, grind =] theorem sirsRHS_zero (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsRHS βRate μ γ N y 0 = -(βRate / N) * y 0 * y 1 + μ * y 2 := rfl
@[simp, grind =] theorem sirsRHS_one (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsRHS βRate μ γ N y 1 = (βRate / N) * y 0 * y 1 - γ * y 1 := rfl
@[simp, grind =] theorem sirsRHS_two (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsRHS βRate μ γ N y 2 = γ * y 1 - μ * y 2 := rfl

/-- Exact population conservation identity `S' + I' + R' = 0` for the SIRS vector field. -/
theorem sum_sirsRHS_eq_zero (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    ∑ i : Fin 3, sirsRHS βRate μ γ N y i = 0 := by
  rw [Fin.sum_univ_three]; simp only [sirsRHS_zero, sirsRHS_one, sirsRHS_two]; ring

/-- Nonnegative additive part of the SIRS multiplicative-negative decomposition. -/
noncomputable def sirsPos (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  match i with | 0 => μ * y 2 | 1 => (βRate / N) * y 0 * y 1 | 2 => γ * y 1
theorem sirsPos_def (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    sirsPos βRate μ γ N y i = match i with
      | 0 => μ * y 2 | 1 => (βRate / N) * y 0 * y 1 | 2 => γ * y 1 := rfl
@[simp, grind =] theorem sirsPos_zero (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsPos βRate μ γ N y 0 = μ * y 2 := rfl
@[simp, grind =] theorem sirsPos_one (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsPos βRate μ γ N y 1 = (βRate / N) * y 0 * y 1 := rfl
@[simp, grind =] theorem sirsPos_two (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsPos βRate μ γ N y 2 = γ * y 1 := rfl

/-- Nonpositive multiplicative factor of the SIRS decomposition. -/
noncomputable def sirsNeg (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  match i with | 0 => -(βRate / N) * y 1 | 1 => -γ | 2 => -μ
theorem sirsNeg_def (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    sirsNeg βRate μ γ N y i = match i with
      | 0 => -(βRate / N) * y 1 | 1 => -γ | 2 => -μ := rfl
@[simp, grind =] theorem sirsNeg_zero (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsNeg βRate μ γ N y 0 = -(βRate / N) * y 1 := rfl
@[simp, grind =] theorem sirsNeg_one (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsNeg βRate μ γ N y 1 = -γ := rfl
@[simp, grind =] theorem sirsNeg_two (βRate μ γ N : ℝ) (y : Fin 3 → ℝ) :
    sirsNeg βRate μ γ N y 2 = -μ := rfl

/-- The classical SIRS epidemic model (`βRate, μ, γ, N > 0`) admits a `C¹`
multiplicative-negative decomposition on `nonnegOrthant 3`. -/
theorem isSystemPosMulNegDecomp_sirs {βRate μ γ N : ℝ}
    (hβ : 0 < βRate) (hμ : 0 < μ) (hγ : 0 < γ) (hN : 0 < N) :
    IsSystemPosMulNegDecomp (sirsRHS βRate μ γ N)
      (sirsPos βRate μ γ N) (sirsNeg βRate μ γ N) := by
  have hproj : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun y : Fin 3 → ℝ ↦ y j) (nonnegOrthant 3) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffOn
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun y hy i ↦ ?_, fun y hy i ↦ ?_, fun y _ i ↦ ?_⟩
  · fin_cases i <;> [exact contDiffOn_const.mul (hproj 2);
      exact (contDiffOn_const.mul (hproj 0)).mul (hproj 1); exact contDiffOn_const.mul (hproj 1)]
  · fin_cases i <;> [exact contDiffOn_const.mul (hproj 1); exact contDiffOn_const;
      exact contDiffOn_const]
  · fin_cases i <;> [exact mul_nonneg hμ.le (mem_nonnegOrthant_iff.mp hy 2);
      exact mul_nonneg (mul_nonneg (div_nonneg hβ.le hN.le) (mem_nonnegOrthant_iff.mp hy 0))
        (mem_nonnegOrthant_iff.mp hy 1);
      exact mul_nonneg hγ.le (mem_nonnegOrthant_iff.mp hy 1)]
  · fin_cases i <;> [exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hβ.le hN.le))
      (mem_nonnegOrthant_iff.mp hy 1); exact neg_nonpos.mpr hγ.le; exact neg_nonpos.mpr hμ.le]
  · fin_cases i <;> simp [sirsRHS_def, sirsPos_def, sirsNeg_def] <;> ring

/-- Unconditional orthant positivity of `systemNSFDStep` for the classical SIRS epidemic model. -/
theorem isSystemPositivityPreserving_sirs {βRate μ γ N : ℝ}
    (hβ : 0 < βRate) (hμ : 0 < μ) (hγ : 0 < γ) (hN : 0 < N)
    {φ : Fin 3 → (Fin 3 → ℝ) → ℝ → ℝ} {α β : Fin 3 → ℝ}
    (hα : ∀ i, α i ≤ 0) (hβw : ∀ i, 0 ≤ β i)
    (hφ : ∀ i, ∀ y ∈ nonnegOrthant 3, ∀ h > 0, 0 ≤ φ i y h) :
    IsSystemPositivityPreserving
      (systemNSFDStep (sirsPos βRate μ γ N) (sirsNeg βRate μ γ N) φ α β) :=
  isSystemPositivityPreserving_systemNSFDStep (isSystemPosMulNegDecomp_sirs hβ hμ hγ hN) hα hβw hφ

end GeneralSystemNSFD

end Papers.arxiv_2105_15196
