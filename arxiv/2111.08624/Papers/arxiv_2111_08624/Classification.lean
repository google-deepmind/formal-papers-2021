module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Integrable time-dependent central potentials", arXiv:2111.08624 (v2),
   https://arxiv.org/abs/2111.08624, DOI: https://doi.org/10.1016/j.physleta.2021.127825.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08624.LewisLeach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classification of Integrable Time-Dependent Central Potentials (Theorem 1)

Formalization of Subsections 2.1 (`sec.fx1`), 2.2 (`sec.fx2`), and Theorem 1 (`theorem`) of
`arXiv:2111.08624v2`:

1. **Case a ($g_1 = 0$, LFIs, `eq.fx5.1`–`eq.fx7`)**: definition of `lfiScalarK`,
   `lfiEffectivePotential`, `lfiCentralPotential`, and `lfiFirstIntegral`; sufficiency
   (`isOneDQfiPdeSol_lfi`, `lfiFirstIntegral_const_along_polarCentralSol`); complete
   classification of 1D LFI PDE solutions (`lfi_classification_of_isOneDQfiPdeSol`); and strict
   novelty beyond Leach's Case III (`lfiCentralPotential_not_leachCaseIII`).
2. **Case b ($g_1 > 0$, QFIs, `eq.fx8`–`eq.fx10`)**: similarity variable `qfiSimilarityVar`
   and explicit integral argument `qfiIntegralArg`; definition of `qfiScalarK`, `qfiPotentialFromK`,
   `qfiEffectivePotential`, `qfiCentralPotential`, and `qfiFirstIntegral`; sufficiency
   (`isOneDQfiPdeSol_qfi`, `qfiFirstIntegral_const_along_polarCentralSol`); characteristic-fiber
   and unconditional local flowbox classification (`qfi_classification_of_isOneDQfiPdeSol`,
   `qfi_fiber_preconnected_univ`, `qfi_fiber_preconnected_Ioi`,
   `qfi_local_classification_of_isOneDQfiPdeSol`).

## Main declarations

* Case a (LFIs): `lfiScalarK`, `lfiEffectivePotential`, `lfiCentralPotential`, `lfiFirstIntegral`,
  `isOneDQfiPdeSol_lfi`, `lfiFirstIntegral_const_along_polarCentralSol`,
  `lfi_classification_of_isOneDQfiPdeSol`, `lfiCentralPotential_not_leachCaseIII`.
* Case b (QFIs): `qfiSimilarityVar`, `qfiIntegralArg`, `hasDerivAt_qfiIntegralArg`, `qfiScalarK`,
  `qfiPotentialFromK`, `qfiEffectivePotential`, `qfiCentralPotential`, `qfiFirstIntegral`,
  `isOneDQfiPdeSol_qfi`, `qfiFirstIntegral_const_along_polarCentralSol`,
  `qfi_fiber_preconnected_univ`, `qfi_fiber_preconnected_Ioi`,
  `qfi_classification_of_isOneDQfiPdeSol`, `qfi_local_classification_of_isOneDQfiPdeSol`.

## Source correspondence

* `sec.fx1`, `eq.fx5.1`–`eq.fx7`: Case a definitions, PDE equivalence, conservation, novelty.
* `sec.fx2`, `eq.fx8`–`eq.fx10`: Case b definitions, characteristic classification, conservation.

## Formalization Notes

None in the sections formalized here. Over `ℝ`, Case b requires `0 < g1 t` so that fractional
powers $g_1^{-1/2}$ and $g_1^{-3/2}$ are real-valued (replacing `I` by `-I` maps $g_1 < 0$ to
$g_1 > 0$).
-/

@[expose] public section

noncomputable section

open Filter Finset Topology

namespace Papers.arxiv_2111_08624

/-! ### 1. Case a: $g_1(t) = 0$ (Linear First Integrals, `eq.fx5.1`–`eq.fx7`) -/

section CaseA

/-- Scalar part $K(t, r) = -\dot{g}_2(t) r + g(t)$ of the 1D LFI. -/
def lfiScalarK (g2 g : ℝ → ℝ) (t r : ℝ) : ℝ := -deriv g2 t * r + g t
theorem lfiScalarK_def (g2 g : ℝ → ℝ) (t r : ℝ) :
    lfiScalarK g2 g t r = -deriv g2 t * r + g t := rfl

/-- Effective 1D potential:
$U(t, r) = -\frac{\ddot{g}_2(t)}{2 g_2(t)} r^2 + \frac{\dot{g}(t)}{g_2(t)} r$. -/
def lfiEffectivePotential (g2 g : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(deriv^[2] g2 t / (2 * g2 t)) * r ^ 2 + (deriv g t / g2 t) * r
theorem lfiEffectivePotential_def (g2 g : ℝ → ℝ) (t r : ℝ) :
    lfiEffectivePotential g2 g t r =
      -(deriv^[2] g2 t / (2 * g2 t)) * r ^ 2 + (deriv g t / g2 t) * r := rfl

/-- Case a integrable central potential:
$V(t, r) = -\frac{\ddot{g}_2(t)}{2 g_2(t)} r^2 + \frac{\dot{g}(t)}{g_2(t)} r
  - \frac{L_3^2}{2 r^2}$. -/
def lfiCentralPotential (g2 g : ℝ → ℝ) (L3 t r : ℝ) : ℝ :=
  -(deriv^[2] g2 t / (2 * g2 t)) * r ^ 2 + (deriv g t / g2 t) * r - L3 ^ 2 / (2 * r ^ 2)
theorem lfiCentralPotential_def (g2 g : ℝ → ℝ) (L3 t r : ℝ) :
    lfiCentralPotential g2 g L3 t r =
      -(deriv^[2] g2 t / (2 * g2 t)) * r ^ 2 + (deriv g t / g2 t) * r -
        L3 ^ 2 / (2 * r ^ 2) := rfl

@[simp, grind =] theorem lfiCentralPotential_eq_centralPotentialOfEffective
    (g2 g : ℝ → ℝ) (L3 t r : ℝ) :
    lfiCentralPotential g2 g L3 t r =
      centralPotentialOfEffective (lfiEffectivePotential g2 g) L3 t r := by
  rw [lfiCentralPotential_def, centralPotentialOfEffective_def, lfiEffectivePotential_def]

@[simp, grind =] theorem effectiveCentralPotential_lfiCentralPotential
    (g2 g : ℝ → ℝ) (L3 t r : ℝ) :
    effectiveCentralPotential (lfiCentralPotential g2 g L3) L3 t r =
      lfiEffectivePotential g2 g t r := by
  rw [effectiveCentralPotential_def, lfiCentralPotential_def, lfiEffectivePotential_def]; ring

/-- Associated linear first integral: $I = g_2(t) v - \dot{g}_2(t) r + g(t)$. -/
def lfiFirstIntegral (g2 g : ℝ → ℝ) (t r v : ℝ) : ℝ := g2 t * v - deriv g2 t * r + g t
theorem lfiFirstIntegral_def (g2 g : ℝ → ℝ) (t r v : ℝ) :
    lfiFirstIntegral g2 g t r v = g2 t * v - deriv g2 t * r + g t := rfl

/-- Agreement of `lfiFirstIntegral` with `oneDQfi` at `g1 = 0`. -/
theorem lfiFirstIntegral_eq_oneDQfi (g2 g : ℝ → ℝ) (t r v : ℝ) :
    lfiFirstIntegral g2 g t r v = oneDQfi (fun _ ↦ 0) g2 (lfiScalarK g2 g) t r v := by
  rw [lfiFirstIntegral_def, oneDQfi_def, lfiScalarK_def, deriv_const]; ring

/-- Radial derivative of `lfiEffectivePotential`. -/
theorem deriv_lfiEffectivePotential {g2 g : ℝ → ℝ} {t r : ℝ} (hg2 : g2 t ≠ 0) :
    deriv (lfiEffectivePotential g2 g t) r = -(deriv^[2] g2 t / g2 t) * r + deriv g t / g2 t := by
  have h1 : HasDerivAt (fun ρ : ℝ ↦ -(deriv^[2] g2 t / (2 * g2 t)) * ρ ^ 2)
      (-(deriv^[2] g2 t / g2 t) * r) r := by
    refine (((hasDerivAt_id' r).fun_pow 2).const_mul
      (-(deriv^[2] g2 t / (2 * g2 t)))).congr_deriv ?_
    field_simp [hg2]; ring
  have h2 := (hasDerivAt_id' r).const_mul (deriv g t / g2 t)
  exact ((h1.fun_add h2).congr_deriv (by ring)).deriv

/-- Radial differentiability of `lfiCentralPotential` (`r ≠ 0`). -/
theorem differentiableAt_lfiCentralPotential (g2 g : ℝ → ℝ) (L3 t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (lfiCentralPotential g2 g L3 t) r := by
  have h1 : DifferentiableAt ℝ (lfiEffectivePotential g2 g t) r :=
    ((((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _).fun_add
      ((differentiableAt_id (𝕜 := ℝ)).const_mul _))
  have h2 : DifferentiableAt ℝ (fun ρ : ℝ ↦ L3 ^ 2 / (2 * ρ ^ 2)) r :=
    (differentiableAt_const _).fun_div (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))
  exact h1.fun_sub h2

/-- Case a sufficiency: `(lfiScalarK, lfiEffectivePotential)` solves the 1D LFI PDEs. -/
theorem isOneDQfiPdeSol_lfi {g2 g : ℝ → ℝ} {t r : ℝ} (hg2_ne : g2 t ≠ 0)
    (hg2' : DifferentiableAt ℝ (deriv g2) t) (hg : DifferentiableAt ℝ g t) :
    IsOneDQfiPdeSol (fun _ ↦ 0) g2 (lfiScalarK g2 g) (lfiEffectivePotential g2 g) t r := by
  rw [isOneDQfiPdeSol_iff]
  have h0d : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hKr : deriv (lfiScalarK g2 g t) r = -deriv g2 t :=
    ((((hasDerivAt_id' r).const_mul (-deriv g2 t)).add_const (g t)).congr_deriv (by ring)).deriv
  have hKt : deriv (fun τ ↦ lfiScalarK g2 g τ r) t = -deriv^[2] g2 t * r + deriv g t := by
    have hd : HasDerivAt (fun τ ↦ -deriv g2 τ * r + g τ) (-deriv^[2] g2 t * r + deriv g t) t :=
      ((hg2'.hasDerivAt.fun_neg).mul_const r).fun_add hg.hasDerivAt
    exact hd.deriv
  refine ⟨?_, ?_⟩
  · simp only [hKr, zero_mul, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, h0d]
    ring
  · rw [hKt, deriv_lfiEffectivePotential hg2_ne, deriv_const]; field_simp [hg2_ne]; ring

/-- Case a conservation: along any polar central solution of
`lfiCentralPotential g2 g L3`, `lfiFirstIntegral g2 g` is constant on open connected `s`. -/
theorem lfiFirstIntegral_const_along_polarCentralSol {g2 g r θ : ℝ → ℝ} {L3 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (lfiCentralPotential g2 g L3) L3 r θ s)
    (hg2_ne : ∀ t ∈ s, g2 t ≠ 0) (hg2 : ∀ t ∈ s, DifferentiableAt ℝ g2 t)
    (hg2' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g2) t) (hg : ∀ t ∈ s, DifferentiableAt ℝ g t)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    lfiFirstIntegral g2 g t₀ (r t₀) (deriv r t₀) =
      lfiFirstIntegral g2 g t₁ (r t₁) (deriv r t₁) := by
  have hK0d : ∀ t ∈ s, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ lfiScalarK g2 g p.1 p.2) (t, r t) :=
    fun t ht ↦ (((hg2' t ht).comp (t, r t) (differentiableAt_fst (𝕜 := ℝ))).fun_neg.fun_mul
      (differentiableAt_snd (𝕜 := ℝ))).fun_add
      ((hg t ht).comp (t, r t) (differentiableAt_fst (𝕜 := ℝ)))
  have h0d : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hV_diff : ∀ t ∈ s, DifferentiableAt ℝ (lfiCentralPotential g2 g L3 t) (r t) := fun t ht ↦
    differentiableAt_lfiCentralPotential g2 g L3 t ((isPolarCentralSol_iff.mp hsol) t ht).1.ne'
  have hconst := oneDQfi_const_along_polarCentralSol hs_open hs_conn hsol hV_diff
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ by rw [h0d]; exact differentiableAt_const _)
    hg2 hK0d (fun t ht ↦ by
      have heq : effectiveCentralPotential (lfiCentralPotential g2 g L3) L3 =
          lfiEffectivePotential g2 g := funext fun τ ↦ funext fun ρ ↦
        effectiveCentralPotential_lfiCentralPotential g2 g L3 τ ρ
      rw [heq]; exact isOneDQfiPdeSol_lfi (hg2_ne t ht) (hg2' t ht) (hg t ht)) ht₀ ht₁
  simpa only [lfiFirstIntegral_eq_oneDQfi] using hconst

/-- Case a necessity: every solution `(K0, U)` of
`IsOneDQfiPdeSol 0 g2` on an open rectangle `st × sr` (`sr` preconnected and nonempty, `g2 ≠ 0`)
has `K0 = lfiScalarK g2 g` and `U = lfiEffectivePotential g2 g + h(t)` for functions `g, h`. -/
theorem lfi_classification_of_isOneDQfiPdeSol {g2 : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ}
    {st sr : Set ℝ} (hst : IsOpen st) (hsr_open : IsOpen sr) (hsr_conn : IsPreconnected sr)
    (hsr_ne : sr.Nonempty) (hg2_ne : ∀ t ∈ st, g2 t ≠ 0)
    (hg2' : ∀ t ∈ st, DifferentiableAt ℝ (deriv g2) t)
    (hK0t : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun τ ↦ K0 τ r) t)
    (hK0r : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (K0 t) r)
    (hUr : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (U t) r)
    (hpde : ∀ t ∈ st, ∀ r ∈ sr, IsOneDQfiPdeSol (fun _ ↦ 0) g2 K0 U t r) :
    ∃ g h : ℝ → ℝ, ∀ t ∈ st, ∀ r ∈ sr,
      K0 t r = lfiScalarK g2 g t r ∧ U t r = lfiEffectivePotential g2 g t r + h t := by
  obtain ⟨r₀, hr₀⟩ := hsr_ne
  let g : ℝ → ℝ := fun t ↦ K0 t r₀ + deriv g2 t * r₀
  let h : ℝ → ℝ := fun t ↦ U t r₀ - lfiEffectivePotential g2 g t r₀
  have h0d : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
  have hK0_eq : ∀ t ∈ st, ∀ r ∈ sr, K0 t r = lfiScalarK g2 g t r := fun t ht r hr ↦ by
    have hdz : ∀ ρ ∈ sr, deriv (fun x ↦ K0 t x + deriv g2 t * x) ρ = 0 := fun ρ hρ ↦ by
      have h1 := (isOneDQfiPdeSol_iff.mp (hpde t ht ρ hρ)).1
      simp only [zero_mul, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id_eq, h0d] at h1
      have hd : HasDerivAt (fun x ↦ K0 t x + deriv g2 t * x) (deriv (K0 t) ρ + deriv g2 t) ρ :=
        ((hK0r t ht ρ hρ).hasDerivAt.fun_add
          ((hasDerivAt_id' ρ).const_mul (deriv g2 t))).congr_deriv (by ring)
      rw [hd.deriv]; linarith
    have hc := hsr_open.is_const_of_deriv_eq_zero hsr_conn
      (fun ρ hρ ↦ ((hK0r t ht ρ hρ).fun_add
        ((differentiableAt_id (𝕜 := ℝ)).const_mul (deriv g2 t))).differentiableWithinAt)
      hdz hr hr₀
    rw [lfiScalarK_def]; dsimp only [g]; linarith
  have hgd : ∀ t ∈ st, DifferentiableAt ℝ g t := fun t ht ↦
    (hK0t t ht r₀ hr₀).fun_add ((hg2' t ht).mul_const r₀)
  refine ⟨g, h, fun t ht r hr ↦ ⟨hK0_eq t ht r hr, ?_⟩⟩
  have hdzU : ∀ ρ ∈ sr, deriv (fun x ↦ U t x - lfiEffectivePotential g2 g t x) ρ = 0 :=
    fun ρ hρ ↦ by
      have h2 := (isOneDQfiPdeSol_iff.mp (hpde t ht ρ hρ)).2
      simp only [deriv_const, zero_mul, sub_zero] at h2
      have hKt_eq : deriv (fun τ ↦ K0 τ ρ) t = -deriv^[2] g2 t * ρ + deriv g t := by
        have hev : (fun τ ↦ K0 τ ρ) =ᶠ[𝓝 t] fun τ ↦ -deriv g2 τ * ρ + g τ :=
          Filter.eventually_of_mem (hst.mem_nhds ht) fun τ hτ ↦ hK0_eq τ hτ ρ hρ
        rw [hev.deriv_eq]
        exact (((hg2' t ht).hasDerivAt.fun_neg).mul_const ρ |>.fun_add (hgd t ht).hasDerivAt).deriv
      have hU_der : deriv (U t) ρ = deriv (lfiEffectivePotential g2 g t) ρ := by
        rw [deriv_lfiEffectivePotential (hg2_ne t ht)]
        have hmul : g2 t * deriv (U t) ρ = -deriv^[2] g2 t * ρ + deriv g t := by linarith
        have hne := hg2_ne t ht; field_simp [hne]; linarith
      have hdL : DifferentiableAt ℝ (lfiEffectivePotential g2 g t) ρ :=
        ((((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _).fun_add
          ((differentiableAt_id (𝕜 := ℝ)).const_mul _))
      rw [((hUr t ht ρ hρ).hasDerivAt.fun_sub hdL.hasDerivAt).deriv, hU_der, sub_self]
  have hcU := hsr_open.is_const_of_deriv_eq_zero hsr_conn
    (fun ρ hρ ↦ ((hUr t ht ρ hρ).fun_sub
      ((((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _).fun_add
        ((differentiableAt_id (𝕜 := ℝ)).const_mul _))).differentiableWithinAt)
    hdzU hr hr₀
  dsimp only [h]; rw [lfiEffectivePotential_def, lfiEffectivePotential_def]; linarith

/-- **Strict novelty beyond Leach 1985**: the Case a potential
$V(t, r) = t r - L_3^2 / (2 r^2)$ (obtained from `g2 = 1`, `g(t) = t^2 / 2`) cannot be written
as `leachCaseIIIPotential phi F t r` on `(0, ∞) × (0, ∞)` for any twice-differentiable
nonvanishing `phi` and any function `F`. -/
theorem lfiCentralPotential_not_leachCaseIII (L3 : ℝ) :
    ¬ ∃ phi F : ℝ → ℝ,
      (∀ t ∈ Set.Ioi (0 : ℝ), phi t ≠ 0 ∧ DifferentiableAt ℝ phi t ∧
        DifferentiableAt ℝ (deriv phi) t) ∧
      ∀ t ∈ Set.Ioi (0 : ℝ), ∀ r ∈ Set.Ioi (0 : ℝ),
        lfiCentralPotential (fun _ ↦ 1) (fun τ ↦ (1 / 2 : ℝ) * τ ^ 2) L3 t r =
          leachCaseIIIPotential phi F t r := by
  rintro ⟨phi, F, hphi, heq⟩
  have hV_simp : ∀ t r : ℝ,
      lfiCentralPotential (fun _ ↦ 1) (fun τ ↦ (1 / 2 : ℝ) * τ ^ 2) L3 t r =
        t * r - L3 ^ 2 / (2 * r ^ 2) := fun t r ↦ by
    rw [lfiCentralPotential_def]
    have h1d : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
    have hgd : deriv (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2) t = t :=
      ((((hasDerivAt_id' t).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1d,
      deriv_const, hgd]; ring
  have hcont : ContinuousOn phi (Set.Ioi 0) :=
    fun t ht ↦ (hphi t ht).2.1.continuousAt.continuousWithinAt
  have hsign : (∀ t ∈ Set.Ioi (0 : ℝ), 0 < phi t) ∨ (∀ t ∈ Set.Ioi (0 : ℝ), phi t < 0) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨t1, ht1, hle1⟩, ⟨t2, ht2, hge2⟩⟩ := hboth
    have hlt1 : phi t1 < 0 := lt_of_le_of_ne hle1 (hphi t1 ht1).1
    have hgt2 : 0 < phi t2 := lt_of_le_of_ne hge2 (hphi t2 ht2).1.symm
    have h0mem : (0 : ℝ) ∈ phi '' Set.Ioi 0 :=
      (isPreconnected_Ioi.image phi hcont).Icc_subset ⟨t1, ht1, rfl⟩ ⟨t2, ht2, rfl⟩
        ⟨hlt1.le, hgt2.le⟩
    obtain ⟨t0, ht0, h0⟩ := h0mem; exact (hphi t0 ht0).1 h0
  suffices hpos : ∀ ψ G : ℝ → ℝ,
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < ψ t ∧ DifferentiableAt ℝ ψ t ∧
        DifferentiableAt ℝ (deriv ψ) t) →
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ r ∈ Set.Ioi (0 : ℝ),
        t * r - L3 ^ 2 / (2 * r ^ 2) = leachCaseIIIPotential ψ G t r) → False by
    rcases hsign with h1 | h2
    · exact hpos phi F (fun t ht ↦ ⟨h1 t ht, (hphi t ht).2⟩) fun t ht r hr ↦ by
        rw [← hV_simp t r]; exact heq t ht r hr
    · refine hpos (fun t ↦ -phi t) (fun u ↦ F (-u)) (fun t ht ↦ ?_) fun t ht r hr ↦ ?_
      · refine ⟨neg_pos.mpr (h2 t ht), (hphi t ht).2.1.fun_neg, ?_⟩
        have hd : deriv (fun τ ↦ -phi τ) = fun τ ↦ -deriv phi τ := funext fun τ ↦ deriv.fun_neg
        rw [hd]; exact (hphi t ht).2.2.fun_neg
      · rw [← hV_simp t r, heq t ht r hr, leachCaseIIIPotential_def, leachCaseIIIPotential_def]
        have hd1 : deriv (fun τ ↦ -phi τ) = fun τ ↦ -deriv phi τ := funext fun τ ↦ deriv.fun_neg
        have hd2 : deriv^[2] (fun τ ↦ -phi τ) t = -deriv^[2] phi t := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd1,
            deriv.fun_neg]
        rw [hd2, zpow_neg, zpow_two, zpow_neg, zpow_two, div_neg, neg_neg]
        have hp := (hphi t ht).1; field_simp [hp]
  intro ψ G hψ hEq
  have hpoly : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ u ∈ Set.Ioi (0 : ℝ),
      G u + L3 ^ 2 / (2 * u ^ 2) =
        (1 / 2 : ℝ) * (ψ t) ^ 3 * deriv^[2] ψ t * u ^ 2 + t * (ψ t) ^ 3 * u := fun t ht u hu ↦ by
    have hψp := (hψ t ht).1
    have hE := hEq t ht (ψ t * u) (mul_pos hψp hu)
    rw [leachCaseIIIPotential_def, zpow_neg, zpow_two, mul_div_cancel_left₀ u hψp.ne'] at hE
    have hu_ne : u ≠ 0 := hu.ne'; have hp_ne : ψ t ≠ 0 := hψp.ne'
    field_simp [hp_ne, hu_ne] at hE ⊢; linarith
  have hconst : ∀ t ∈ Set.Ioi (0 : ℝ),
      (1 / 2 : ℝ) * (ψ t) ^ 3 * deriv^[2] ψ t = (1 / 2 : ℝ) * (ψ 1) ^ 3 * deriv^[2] ψ 1 ∧
      t * (ψ t) ^ 3 = (ψ 1) ^ 3 := fun t ht ↦ by
    have e1 := (hpoly t ht 1 zero_lt_one).symm.trans (hpoly 1 zero_lt_one 1 zero_lt_one)
    have e2 := (hpoly t ht 2 two_pos).symm.trans (hpoly 1 zero_lt_one 2 two_pos)
    exact ⟨by linarith, by linarith⟩
  let C : ℝ := (ψ 1) ^ 3
  have hC : 0 < C := pow_pos (hψ 1 zero_lt_one).1 3
  have hψ_eq : ∀ t ∈ Set.Ioi (0 : ℝ), ψ t = C ^ (1 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ)) := fun t ht ↦ by
    have h3 : (ψ t) ^ 3 = C * t⁻¹ := by
      have hc := (hconst t ht).2; field_simp [ht.ne']; linarith
    have hpos_r : 0 < C ^ (1 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ)) :=
      mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos ht _)
    have hpow : (C ^ (1 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ))) ^ 3 = (ψ t) ^ 3 := by
      rw [h3, mul_pow, ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC.le,
        ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le]
      norm_num; rw [Real.rpow_neg_one]; exact Or.inl rfl
    exact (pow_left_inj₀ (hψ t ht).1.le hpos_r.le (by norm_num : (3 : ℕ) ≠ 0)).mp hpow.symm
  have hd1 : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv ψ t = -(1 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * t ^ (-(4 / 3 : ℝ)) := fun t ht ↦ by
    have hev : ψ =ᶠ[𝓝 t] fun τ ↦ C ^ (1 / 3 : ℝ) * τ ^ (-(1 / 3 : ℝ)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hψ_eq
    rw [hev.deriv_eq]
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (C ^ (1 / 3 : ℝ))).congr_deriv
      ?_).deriv
    norm_num; ring
  have hd2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv^[2] ψ t = (4 / 9 : ℝ) * C ^ (1 / 3 : ℝ) * t ^ (-(7 / 3 : ℝ)) := fun t ht ↦ by
    have hev : deriv ψ =ᶠ[𝓝 t] fun τ ↦ -(1 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * τ ^ (-(4 / 3 : ℝ)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hd1
    change deriv (deriv ψ) t = _; rw [hev.deriv_eq]
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul
      (-(1 / 3 : ℝ) * C ^ (1 / 3 : ℝ))).congr_deriv ?_).deriv
    norm_num; ring
  have hA := (hconst 2 two_pos).1
  rw [hd2 2 two_pos, hd2 1 zero_lt_one] at hA
  have hψ2 : (ψ 2) ^ 3 = C / 2 := by linarith [(hconst 2 two_pos).2]
  rw [hψ2, Real.one_rpow] at hA
  have hlt : (2 : ℝ) ^ (-(7 / 3 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hC4 : 0 < C * C ^ (1 / 3 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hC _)
  have hA' : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(7 / 3 : ℝ)) = 1 := by
    have hmul : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(7 / 3 : ℝ)) - 1) * ((2 / 9 : ℝ) * (C * C ^ (1 / 3 : ℝ)))
        = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · linarith
  linarith

end CaseA

/-! ### 2. Case b: $g_1(t) > 0$ (Quadratic First Integrals, `eq.fx8`–`eq.fx10`) -/

section CaseB

/-- Similarity variable $u(t, r) = g_1(t)^{-1/2} r + h(t)$ where
$\dot{h}(t) = \frac{1}{2} g_1(t)^{-3/2} g_2(t)$. -/
def qfiSimilarityVar (g1 h : ℝ → ℝ) (t r : ℝ) : ℝ := (Real.sqrt (g1 t))⁻¹ * r + h t
theorem qfiSimilarityVar_def (g1 h : ℝ → ℝ) (t r : ℝ) :
    qfiSimilarityVar g1 h t r = (Real.sqrt (g1 t))⁻¹ * r + h t := rfl

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

/-- Real-power identity $(g_1(t))^{-3/2} = (g_1(t) \sqrt{g_1(t)})^{-1}$ for `0 < g1 t`. -/
theorem rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Expresses `qfiSimilarityVar` using real powers $g_1(t)^{-1/2} r + h(t)$ (`0 < g1 t`). -/
theorem qfiSimilarityVar_eq_rpow {g1 h : ℝ → ℝ} {t r : ℝ} (hg1 : 0 < g1 t) :
    qfiSimilarityVar g1 h t r = (g1 t) ^ (-(1 / 2 : ℝ)) * r + h t := by
  rw [qfiSimilarityVar_def, rpow_neg_half_eq_inv_sqrt hg1]

/-- Explicit antiderivative $\frac{1}{2} \int_{t_0}^{t} g_1(\tau)^{-3/2} g_2(\tau)\, d\tau$
for Case b. -/
def qfiIntegralArg (g1 g2 : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ τ in t₀..t, (g1 τ) ^ (-(3 / 2 : ℝ)) * g2 τ
theorem qfiIntegralArg_def (g1 g2 : ℝ → ℝ) (t₀ t : ℝ) :
    qfiIntegralArg g1 g2 t₀ t =
      (1 / 2 : ℝ) * ∫ τ in t₀..t, (g1 τ) ^ (-(3 / 2 : ℝ)) * g2 τ := rfl

/-- Fundamental theorem of calculus for `qfiIntegralArg` on an open interval `s` where `g1 > 0`
and `g1, g2` are continuous. -/
theorem hasDerivAt_qfiIntegralArg {g1 g2 : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsPreconnected s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hg1_pos : ∀ τ ∈ s, 0 < g1 τ) (hg1_cont : ContinuousOn g1 s) (hg2_cont : ContinuousOn g2 s) :
    HasDerivAt (qfiIntegralArg g1 g2 t₀) ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t := by
  have hcont : ContinuousOn (fun τ ↦ (g1 τ) ^ (-(3 / 2 : ℝ)) * g2 τ) s :=
    (hg1_cont.rpow_const fun τ hτ ↦ Or.inl (hg1_pos τ hτ).ne').mul hg2_cont
  have huIcc : Set.uIcc t₀ t ⊆ s := by
    rcases le_total t₀ t with hle | hle
    · rw [Set.uIcc_of_le hle]; exact hs_conn.Icc_subset ht₀ ht
    · rw [Set.uIcc_of_ge hle]; exact hs_conn.Icc_subset ht ht₀
  have hint : IntervalIntegrable (fun τ ↦ (g1 τ) ^ (-(3 / 2 : ℝ)) * g2 τ)
      MeasureTheory.volume t₀ t :=
    (hcont.mono huIcc).intervalIntegrable
  have hcontAt : ContinuousAt (fun τ ↦ (g1 τ) ^ (-(3 / 2 : ℝ)) * g2 τ) t :=
    hcont.continuousAt (hs_open.mem_nhds ht)
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter hs_open t ht) hcontAt
  exact ((hd.const_mul (1 / 2 : ℝ)).congr_deriv (by ring))

/-- Scalar part of the Case b QFI:
$K(t, r) = F(u) + \frac{1}{4 g_1(t)} (\dot{g}_1(t) r - g_2(t))^2$. -/
def qfiScalarK (g1 g2 h F : ℝ → ℝ) (t r : ℝ) : ℝ :=
  F (qfiSimilarityVar g1 h t r) + (1 / (4 * g1 t)) * (deriv g1 t * r - g2 t) ^ 2
theorem qfiScalarK_def (g1 g2 h F : ℝ → ℝ) (t r : ℝ) :
    qfiScalarK g1 g2 h F t r =
      F (qfiSimilarityVar g1 h t r) + (1 / (4 * g1 t)) * (deriv g1 t * r - g2 t) ^ 2 := rfl

/-- Intermediate potential expression:
$U = \frac{K}{2 g_1} - \frac{\ddot{g}_1}{4 g_1} r^2 + \frac{\dot{g}_2}{2 g_1} r + g(t)$. -/
def qfiPotentialFromK (g1 g2 g : ℝ → ℝ) (K0 : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  K0 t r / (2 * g1 t) - deriv^[2] g1 t / (4 * g1 t) * r ^ 2 + deriv g2 t / (2 * g1 t) * r + g t
theorem qfiPotentialFromK_def (g1 g2 g : ℝ → ℝ) (K0 : ℝ → ℝ → ℝ) (t r : ℝ) :
    qfiPotentialFromK g1 g2 g K0 t r =
      K0 t r / (2 * g1 t) - deriv^[2] g1 t / (4 * g1 t) * r ^ 2 +
        deriv g2 t / (2 * g1 t) * r + g t := rfl

/-- Case b effective 1D potential. -/
def qfiEffectivePotential (g1 g2 h F : ℝ → ℝ) (t r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (4 * g1 t)) * r ^ 2 +
    (1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))) * r +
    (1 / (2 * g1 t)) * F (qfiSimilarityVar g1 h t r)
theorem qfiEffectivePotential_def (g1 g2 h F : ℝ → ℝ) (t r : ℝ) :
    qfiEffectivePotential g1 g2 h F t r =
      ((1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (4 * g1 t)) * r ^ 2 +
        (1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))) * r +
        (1 / (2 * g1 t)) * F (qfiSimilarityVar g1 h t r) := rfl

/-- Choosing $g(t) = -g_2(t)^2 / (8 g_1(t)^2)$ in `qfiPotentialFromK` with
`K0 = qfiScalarK` removes the pure time-dependent offset and yields `qfiEffectivePotential`. -/
theorem qfiPotentialFromK_eq_qfiEffectivePotential {g1 g2 h F : ℝ → ℝ} {t r : ℝ} (hg1 : g1 t ≠ 0) :
    qfiPotentialFromK g1 g2 (fun τ ↦ -(g2 τ) ^ 2 / (8 * (g1 τ) ^ 2)) (qfiScalarK g1 g2 h F) t r =
      qfiEffectivePotential g1 g2 h F t r := by
  rw [qfiPotentialFromK_def, qfiScalarK_def, qfiEffectivePotential_def]; field_simp [hg1]; ring

/-- Case b integrable central potential. -/
def qfiCentralPotential (g1 g2 h F : ℝ → ℝ) (L3 t r : ℝ) : ℝ :=
  qfiEffectivePotential g1 g2 h F t r - L3 ^ 2 / (2 * r ^ 2)
theorem qfiCentralPotential_def (g1 g2 h F : ℝ → ℝ) (L3 t r : ℝ) :
    qfiCentralPotential g1 g2 h F L3 t r =
      qfiEffectivePotential g1 g2 h F t r - L3 ^ 2 / (2 * r ^ 2) := rfl

@[simp, grind =] theorem qfiCentralPotential_eq_centralPotentialOfEffective
    (g1 g2 h F : ℝ → ℝ) (L3 t r : ℝ) :
    qfiCentralPotential g1 g2 h F L3 t r =
      centralPotentialOfEffective (qfiEffectivePotential g1 g2 h F) L3 t r := rfl

@[simp, grind =] theorem effectiveCentralPotential_qfiCentralPotential
    (g1 g2 h F : ℝ → ℝ) (L3 t r : ℝ) :
    effectiveCentralPotential (qfiCentralPotential g1 g2 h F L3) L3 t r =
      qfiEffectivePotential g1 g2 h F t r := by
  rw [effectiveCentralPotential_def, qfiCentralPotential_def]; ring

/-- Associated quadratic first integral. -/
def qfiFirstIntegral (g1 g2 h F : ℝ → ℝ) (t r v : ℝ) : ℝ :=
  g1 t * v ^ 2 + (g2 t - deriv g1 t * r) * v + F (qfiSimilarityVar g1 h t r) +
    (1 / (4 * g1 t)) * (deriv g1 t * r - g2 t) ^ 2
theorem qfiFirstIntegral_def (g1 g2 h F : ℝ → ℝ) (t r v : ℝ) :
    qfiFirstIntegral g1 g2 h F t r v =
      g1 t * v ^ 2 + (g2 t - deriv g1 t * r) * v + F (qfiSimilarityVar g1 h t r) +
        (1 / (4 * g1 t)) * (deriv g1 t * r - g2 t) ^ 2 := rfl

/-- Agreement of `qfiFirstIntegral` with `oneDQfi`. -/
theorem qfiFirstIntegral_eq_oneDQfi (g1 g2 h F : ℝ → ℝ) (t r v : ℝ) :
    qfiFirstIntegral g1 g2 h F t r v = oneDQfi g1 g2 (qfiScalarK g1 g2 h F) t r v := by
  rw [qfiFirstIntegral_def, oneDQfi_def, qfiScalarK_def]; ring

/-- Derivative of `τ ↦ (Real.sqrt (g1 τ))⁻¹` when `0 < g1 t`. -/
theorem hasDerivAt_inv_sqrt_comp {g1 : ℝ → ℝ} {t : ℝ} (hg1_pos : 0 < g1 t)
    (hg1 : DifferentiableAt ℝ g1 t) :
    HasDerivAt (fun τ ↦ (Real.sqrt (g1 τ))⁻¹)
      (-deriv g1 t / (2 * g1 t * Real.sqrt (g1 t))) t := by
  have hs : HasDerivAt (fun τ ↦ Real.sqrt (g1 τ)) (deriv g1 t / (2 * Real.sqrt (g1 t))) t := by
    refine (hg1.hasDerivAt.sqrt hg1_pos.ne').congr_deriv ?_; ring
  have hsq : Real.sqrt (g1 t) ^ 2 = g1 t := Real.sq_sqrt hg1_pos.le
  have hne : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr hg1_pos).ne'
  refine (hs.inv hne).congr_deriv ?_; rw [hsq]; field_simp [hg1_pos.ne', hne]

private lemma hasDerivAt_qfiSimilarityVar_time {g1 g2 h : ℝ → ℝ} {t r : ℝ} (hg1_pos : 0 < g1 t)
    (hg1 : DifferentiableAt ℝ g1 t)
    (hh : HasDerivAt h ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t) :
    HasDerivAt (fun τ ↦ qfiSimilarityVar g1 h τ r)
      ((g2 t - deriv g1 t * r) / (2 * g1 t * Real.sqrt (g1 t))) t := by
  have hne : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr hg1_pos).ne'
  have hh' : HasDerivAt h (g2 t / (2 * g1 t * Real.sqrt (g1 t))) t := by
    refine hh.congr_deriv ?_; rw [rpow_neg_three_halves_eq hg1_pos]; field_simp [hg1_pos.ne', hne]
  refine (((hasDerivAt_inv_sqrt_comp hg1_pos hg1).mul_const r).fun_add hh').congr_deriv ?_
  field_simp [hg1_pos.ne', hne]; ring

private lemma hasDerivAt_qfiSimilarityVar_space (g1 h : ℝ → ℝ) (t r : ℝ) :
    HasDerivAt (qfiSimilarityVar g1 h t) (Real.sqrt (g1 t))⁻¹ r :=
  (((hasDerivAt_id' r).const_mul (Real.sqrt (g1 t))⁻¹).add_const (h t)).congr_deriv (by ring)

/-- Radial derivative of `qfiEffectivePotential`. -/
theorem deriv_qfiEffectivePotential {g1 g2 h F : ℝ → ℝ} {t r : ℝ} (hg1_pos : 0 < g1 t)
    (hF : DifferentiableAt ℝ F (qfiSimilarityVar g1 h t r)) :
    deriv (qfiEffectivePotential g1 g2 h F t) r =
      ((1 / 4 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (2 * g1 t)) * r +
        (1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))) +
        (1 / (2 * g1 t * Real.sqrt (g1 t))) * deriv F (qfiSimilarityVar g1 h t r) := by
  have hne : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr hg1_pos).ne'
  have h1 := ((hasDerivAt_id' r).fun_pow 2).const_mul
    ((1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (4 * g1 t))
  have h2 := (hasDerivAt_id' r).const_mul
    ((1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))))
  have h3 := (hF.hasDerivAt.comp r (hasDerivAt_qfiSimilarityVar_space g1 h t r)).const_mul
    (1 / (2 * g1 t))
  refine (((h1.fun_add h2).fun_add h3).congr_deriv ?_).deriv
  field_simp [hg1_pos.ne', hne]; ring

/-- Radial differentiability of `qfiCentralPotential` (`r ≠ 0`). -/
theorem differentiableAt_qfiCentralPotential {g1 g2 h F : ℝ → ℝ} {L3 t r : ℝ} (hr : r ≠ 0)
    (hF : DifferentiableAt ℝ F (qfiSimilarityVar g1 h t r)) :
    DifferentiableAt ℝ (qfiCentralPotential g1 g2 h F L3 t) r := by
  have hU : DifferentiableAt ℝ (qfiEffectivePotential g1 g2 h F t) r :=
    ((((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _).fun_add
      ((differentiableAt_id (𝕜 := ℝ)).const_mul _)).fun_add
      ((hF.comp r (hasDerivAt_qfiSimilarityVar_space g1 h t r).differentiableAt).const_mul _)
  have hc : DifferentiableAt ℝ (fun ρ : ℝ ↦ L3 ^ 2 / (2 * ρ ^ 2)) r :=
    (differentiableAt_const _).fun_div (((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))
  exact hU.fun_sub hc

/-- Case b sufficiency: `(qfiScalarK, qfiEffectivePotential)` satisfies
`IsOneDQfiPdeSol` whenever `0 < g1 t`. -/
theorem isOneDQfiPdeSol_qfi {g1 g2 h F : ℝ → ℝ} {t r : ℝ} (hg1_pos : 0 < g1 t)
    (hg1 : DifferentiableAt ℝ g1 t) (hg1' : DifferentiableAt ℝ (deriv g1) t)
    (hg2 : DifferentiableAt ℝ g2 t)
    (hh : HasDerivAt h ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t)
    (hF : DifferentiableAt ℝ F (qfiSimilarityVar g1 h t r)) :
    IsOneDQfiPdeSol g1 g2 (qfiScalarK g1 g2 h F) (qfiEffectivePotential g1 g2 h F) t r := by
  have hne : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr hg1_pos).ne'
  rw [isOneDQfiPdeSol_iff, deriv_qfiEffectivePotential hg1_pos hF]
  have hKr : deriv (qfiScalarK g1 g2 h F t) r =
      deriv F (qfiSimilarityVar g1 h t r) * (Real.sqrt (g1 t))⁻¹ +
        (deriv g1 t / (2 * g1 t)) * (deriv g1 t * r - g2 t) := by
    have h1 := hF.hasDerivAt.comp r (hasDerivAt_qfiSimilarityVar_space g1 h t r)
    have h2 := ((((hasDerivAt_id' r).const_mul (deriv g1 t)).sub_const (g2 t)).fun_pow 2).const_mul
      (1 / (4 * g1 t))
    refine ((h1.fun_add h2).congr_deriv ?_).deriv; field_simp [hg1_pos.ne', hne]; ring
  have hKt : deriv (fun τ ↦ qfiScalarK g1 g2 h F τ r) t =
      deriv F (qfiSimilarityVar g1 h t r) *
          ((g2 t - deriv g1 t * r) / (2 * g1 t * Real.sqrt (g1 t))) -
        deriv g1 t / (4 * (g1 t) ^ 2) * (deriv g1 t * r - g2 t) ^ 2 +
        (deriv g1 t * r - g2 t) * (deriv^[2] g1 t * r - deriv g2 t) / (2 * g1 t) := by
    have h1 := hF.hasDerivAt.comp t (hasDerivAt_qfiSimilarityVar_time hg1_pos hg1 hh)
    have hinv : HasDerivAt (fun τ ↦ (1 / (4 * g1 τ))) (-deriv g1 t / (4 * (g1 t) ^ 2)) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).fun_div (hg1.hasDerivAt.const_mul 4)
        (mul_ne_zero (by norm_num) hg1_pos.ne')
      refine hd.congr_deriv ?_; field_simp [hg1_pos.ne']; ring
    have hsq : HasDerivAt (fun τ ↦ (deriv g1 τ * r - g2 τ) ^ 2)
        (2 * (deriv g1 t * r - g2 t) * (deriv^[2] g1 t * r - deriv g2 t)) t := by
      refine ((((hg1'.hasDerivAt.mul_const r).fun_sub hg2.hasDerivAt).fun_pow 2).congr_deriv ?_)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; ring
    refine ((h1.fun_add (hinv.fun_mul hsq)).congr_deriv ?_).deriv
    field_simp [hg1_pos.ne', hne]; ring
  refine ⟨?_, ?_⟩
  · rw [hKr]; field_simp [hg1_pos.ne', hne]; ring
  · rw [hKt]; field_simp [hg1_pos.ne', hne]; ring

/-- Case b conservation: along any polar central solution of
`qfiCentralPotential g1 g2 h F L3`, `qfiFirstIntegral g1 g2 h F` is constant on open connected
`s`. -/
theorem qfiFirstIntegral_const_along_polarCentralSol {g1 g2 h F r θ : ℝ → ℝ} {L3 : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsPolarCentralSol (qfiCentralPotential g1 g2 h F L3) L3 r θ s)
    (hg1_pos : ∀ t ∈ s, 0 < g1 t) (hg1 : ∀ t ∈ s, DifferentiableAt ℝ g1 t)
    (hg1' : ∀ t ∈ s, DifferentiableAt ℝ (deriv g1) t) (hg2 : ∀ t ∈ s, DifferentiableAt ℝ g2 t)
    (hh : ∀ t ∈ s, HasDerivAt h ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t)
    (hF : ∀ t ∈ s, DifferentiableAt ℝ F (qfiSimilarityVar g1 h t (r t)))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    qfiFirstIntegral g1 g2 h F t₀ (r t₀) (deriv r t₀) =
      qfiFirstIntegral g1 g2 h F t₁ (r t₁) (deriv r t₁) := by
  have hK0d : ∀ t ∈ s,
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ qfiScalarK g1 g2 h F p.1 p.2) (t, r t) := fun t ht ↦ by
    have hinv_s : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (Real.sqrt (g1 p.1))⁻¹) (t, r t) := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv_sqrt_comp (hg1_pos t ht) (hg1 t ht)).differentiableAt.comp (t, r t)
          (differentiableAt_fst (𝕜 := ℝ))
    have hu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ qfiSimilarityVar g1 h p.1 p.2) (t, r t) :=
      (hinv_s.fun_mul (differentiableAt_snd (𝕜 := ℝ))).fun_add
        ((hh t ht).differentiableAt.comp (t, r t) (differentiableAt_fst (𝕜 := ℝ)))
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F (qfiSimilarityVar g1 h p.1 p.2)) (t, r t) := by
      simpa only [Function.comp_def] using (hF t ht).comp (t, r t) hu
    have hg1p : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g1 p.1) (t, r t) := by
      simpa only [Function.comp_def] using (hg1 t ht).comp (t, r t) (differentiableAt_fst (𝕜 := ℝ))
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (1 / (4 * g1 p.1))) (t, r t) := by
      simpa only [one_div] using
        (hg1p.const_mul (4 : ℝ)).fun_inv (mul_ne_zero (by norm_num) (hg1_pos t ht).ne')
    have hdg1p : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv g1 p.1) (t, r t) := by
      simpa only [Function.comp_def] using (hg1' t ht).comp (t, r t) (differentiableAt_fst (𝕜 := ℝ))
    have hg2p : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g2 p.1) (t, r t) := by
      simpa only [Function.comp_def] using (hg2 t ht).comp (t, r t) (differentiableAt_fst (𝕜 := ℝ))
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (deriv g1 p.1 * p.2 - g2 p.1) ^ 2) (t, r t) :=
      ((hdg1p.fun_mul (differentiableAt_snd (𝕜 := ℝ))).fun_sub hg2p).fun_pow 2
    exact h1.fun_add (h2.fun_mul h3)
  have hconst := oneDQfi_const_along_polarCentralSol hs_open hs_conn hsol
    (fun t ht ↦ differentiableAt_qfiCentralPotential
      ((isPolarCentralSol_iff.mp hsol) t ht).1.ne' (hF t ht))
    hg1 hg1' hg2 hK0d (fun t ht ↦ by
      have heq : effectiveCentralPotential (qfiCentralPotential g1 g2 h F L3) L3 =
          qfiEffectivePotential g1 g2 h F := funext fun τ ↦ funext fun ρ ↦
        effectiveCentralPotential_qfiCentralPotential g1 g2 h F L3 τ ρ
      rw [heq]; exact isOneDQfiPdeSol_qfi (hg1_pos t ht) (hg1 t ht) (hg1' t ht) (hg2 t ht)
        (hh t ht) (hF t ht)) ht₀ ht₁
  simpa only [qfiFirstIntegral_eq_oneDQfi] using hconst

/-- Characteristic fibers are unconditionally preconnected on `sr = Set.univ` whenever `st` is
preconnected. -/
theorem qfi_fiber_preconnected_univ {g1 h : ℝ → ℝ} {st : Set ℝ} (hst_conn : IsPreconnected st)
    (u : ℝ) : IsPreconnected {τ ∈ st | Real.sqrt (g1 τ) * (u - h τ) ∈ (Set.univ : Set ℝ)} := by
  have heq : {τ ∈ st | Real.sqrt (g1 τ) * (u - h τ) ∈ (Set.univ : Set ℝ)} = st := by
    ext τ; simp
  rwa [heq]

/-- On the positive radial half-line `sr = Set.Ioi 0`, every characteristic fiber
`{τ ∈ st | √(g1 τ) * (u - h τ) > 0}` is preconnected whenever `st` is preconnected, `g1 > 0` on
`st`, and `h` is either monotone or antitone on `st` (in particular, whenever `g2 ≥ 0` on `st` or
`g2 ≤ 0` on `st`). -/
theorem qfi_fiber_preconnected_Ioi {g1 h : ℝ → ℝ} {st : Set ℝ} (hst_conn : IsPreconnected st)
    (hg1_pos : ∀ τ ∈ st, 0 < g1 τ) (hh_mono : MonotoneOn h st ∨ AntitoneOn h st) (u : ℝ) :
    IsPreconnected {τ ∈ st | Real.sqrt (g1 τ) * (u - h τ) ∈ Set.Ioi (0 : ℝ)} := by
  rw [isPreconnected_iff_ordConnected, Set.ordConnected_iff]
  intro x hx y hy hxy z hz
  have hmem_st : z ∈ st :=
    (Set.ordConnected_iff.mp (isPreconnected_iff_ordConnected.mp hst_conn)) x hx.1 y hy.1 hxy hz
  have hux : h x < u := by
    have hpos : 0 < Real.sqrt (g1 x) * (u - h x) := hx.2
    linarith [ (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (hg1_pos x hx.1))).mp hpos ]
  have huy : h y < u := by
    have hpos : 0 < Real.sqrt (g1 y) * (u - h y) := hy.2
    linarith [ (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (hg1_pos y hy.1))).mp hpos ]
  have huz : h z < u := by
    rcases hh_mono with hm | ha
    · exact lt_of_le_of_lt (hm hmem_st hy.1 hz.2) huy
    · exact lt_of_le_of_lt (ha hx.1 hmem_st hz.1) hux
  exact ⟨hmem_st, mul_pos (Real.sqrt_pos.mpr (hg1_pos z hmem_st)) (sub_pos.mpr huz)⟩

/-- Case b necessity via characteristics: any solution `(K0, U)` of `IsOneDQfiPdeSol g1 g2` on an
open rectangle `st × sr` (`sr` preconnected and nonempty, `0 < g1` on `st`, with preconnected
characteristic fibers in `st`) has `K0 = qfiScalarK g1 g2 h F` and
`U = qfiEffectivePotential g1 g2 h F + g̃(t)` for a single-variable function `F` and time-only
gauge `g̃`. -/
theorem qfi_classification_of_isOneDQfiPdeSol {g1 g2 h : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ}
    {st sr : Set ℝ} (hst_open : IsOpen st) (hsr_open : IsOpen sr) (hsr_conn : IsPreconnected sr)
    (hsr_ne : sr.Nonempty)
    (hg1_pos : ∀ t ∈ st, 0 < g1 t) (hg1 : ∀ t ∈ st, DifferentiableAt ℝ g1 t)
    (hg1' : ∀ t ∈ st, DifferentiableAt ℝ (deriv g1) t) (hg2 : ∀ t ∈ st, DifferentiableAt ℝ g2 t)
    (hh : ∀ t ∈ st, HasDerivAt h ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t)
    (hK0 : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (t, r))
    (hUr : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (U t) r)
    (hfiber : ∀ u : ℝ, IsPreconnected {τ ∈ st | Real.sqrt (g1 τ) * (u - h τ) ∈ sr})
    (hpde : ∀ t ∈ st, ∀ r ∈ sr, IsOneDQfiPdeSol g1 g2 K0 U t r) :
    ∃ F gtilde : ℝ → ℝ, ∀ t ∈ st, ∀ r ∈ sr,
      K0 t r = qfiScalarK g1 g2 h F t r ∧
        U t r = qfiEffectivePotential g1 g2 h F t r + gtilde t := by
  classical
  obtain ⟨r₀, hr₀⟩ := hsr_ne
  let W : ℝ → ℝ → ℝ := fun τ ρ ↦ K0 τ ρ - (1 / (4 * g1 τ)) * (deriv g1 τ * ρ - g2 τ) ^ 2
  let S : ℝ → Set ℝ := fun u ↦ {τ ∈ st | Real.sqrt (g1 τ) * (u - h τ) ∈ sr}
  let F : ℝ → ℝ := fun u ↦
    if hne : (S u).Nonempty then W hne.some (Real.sqrt (g1 hne.some) * (u - h hne.some)) else 0
  let gtilde : ℝ → ℝ := fun t ↦ U t r₀ - qfiEffectivePotential g1 g2 h F t r₀
  have hK0_eq : ∀ t ∈ st, ∀ r ∈ sr, K0 t r = qfiScalarK g1 g2 h F t r := fun t ht r hr ↦ by
    let u := qfiSimilarityVar g1 h t r
    let γ : ℝ → ℝ := fun τ ↦ Real.sqrt (g1 τ) * (u - h τ)
    have hγt : γ t = r := by
      have hne : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr (hg1_pos t ht)).ne'
      simp only [γ, u, qfiSimilarityVar_def]; field_simp [hne]; ring
    have ht_mem : t ∈ S u := ⟨ht, by dsimp only [γ] at hγt; rw [hγt]; exact hr⟩
    have hSne : (S u).Nonempty := ⟨t, ht_mem⟩
    have hγ_deriv : ∀ τ ∈ st,
        HasDerivAt γ ((deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) τ := fun τ hτ ↦ by
      have hp := hg1_pos τ hτ; have hne : Real.sqrt (g1 τ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hs : HasDerivAt (fun σ ↦ Real.sqrt (g1 σ)) (deriv g1 τ / (2 * Real.sqrt (g1 τ))) τ :=
        ((hg1 τ hτ).hasDerivAt.sqrt hp.ne').congr_deriv (by ring)
      have hh' : HasDerivAt (fun σ ↦ u - h σ) (-(g2 τ / (2 * g1 τ * Real.sqrt (g1 τ)))) τ := by
        refine ((hh τ hτ).const_sub u).congr_deriv ?_
        rw [rpow_neg_three_halves_eq hp]; field_simp [hp.ne', hne]
      refine (hs.fun_mul hh').congr_deriv ?_
      have hsq : Real.sqrt (g1 τ) * Real.sqrt (g1 τ) = g1 τ := Real.mul_self_sqrt hp.le
      dsimp only [γ]; field_simp [hp.ne', hne]
      linear_combination -deriv g1 τ * (u - h τ) * hsq
    have hS_open : IsOpen (S u) := by
      have hγ_cont : ContinuousOn γ st := fun τ hτ ↦
        (hγ_deriv τ hτ).differentiableAt.continuousAt.continuousWithinAt
      have heq : S u = st ∩ γ ⁻¹' sr := by ext τ; rfl
      rw [heq]
      exact hγ_cont.isOpen_inter_preimage hst_open hsr_open
    have hW_deriv : ∀ τ ∈ S u, HasDerivAt (fun σ ↦ W σ (γ σ)) 0 τ := fun τ hτ ↦ by
      have hτ_st : τ ∈ st := hτ.1
      have hγmem : γ τ ∈ sr := hτ.2
      have hp := hg1_pos τ hτ_st
      have hK0_d := hK0 τ hτ_st (γ τ) hγmem
      have hK0_1 : HasDerivAt (fun σ ↦ K0 σ (γ σ))
          (deriv (fun σ ↦ K0 σ (γ τ)) τ + deriv (K0 τ) (γ τ) * ((deriv g1 τ * γ τ - g2 τ) /
            (2 * g1 τ))) τ := by
        have hcomp :=
          hK0_d.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hγ_deriv τ hτ_st))
        have h1 : deriv (fun σ ↦ K0 σ (γ τ)) τ =
            fderiv ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (τ, γ τ) (1, 0) := by
          simpa only [Function.comp_def, id_eq] using (hK0_d.hasFDerivAt.comp_hasDerivAt τ
            ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (γ τ)))).deriv
        have h2 : deriv (K0 τ) (γ τ) =
            fderiv ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (τ, γ τ) (0, 1) := by
          simpa only [Function.comp_def, id_eq] using (hK0_d.hasFDerivAt.comp_hasDerivAt (γ τ)
            ((hasDerivAt_const (γ τ) τ).prodMk (hasDerivAt_id (γ τ)))).deriv
        refine hcomp.congr_deriv ?_
        have hdec : ((1 : ℝ), (deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) =
            (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
            ((deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, ← h1, ← h2]
        ring
      have hinv : HasDerivAt (fun σ ↦ 1 / (4 * g1 σ)) (-deriv g1 τ / (4 * (g1 τ) ^ 2)) τ := by
        refine ((hasDerivAt_const τ (1 : ℝ)).fun_div ((hg1 τ hτ_st).hasDerivAt.const_mul 4)
          (mul_ne_zero (by norm_num) hp.ne')).congr_deriv ?_; field_simp [hp.ne']; ring
      have hsq : HasDerivAt (fun σ ↦ (deriv g1 σ * γ σ - g2 σ) ^ 2)
          (2 * (deriv g1 τ * γ τ - g2 τ) * (deriv^[2] g1 τ * γ τ +
            deriv g1 τ * ((deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) - deriv g2 τ)) τ := by
        refine (((((hg1' τ hτ_st).hasDerivAt.fun_mul (hγ_deriv τ hτ_st)).fun_sub
          (hg2 τ hτ_st).hasDerivAt).fun_pow 2).congr_deriv ?_)
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; ring
      refine (hK0_1.fun_sub (hinv.fun_mul hsq)).congr_deriv ?_
      obtain ⟨hp1, hp2⟩ := isOneDQfiPdeSol_iff.mp (hpde τ hτ_st (γ τ) hγmem)
      rw [hp1, hp2]; field_simp [hp.ne']; ring
    have hconst := hS_open.is_const_of_deriv_eq_zero (hfiber u)
      (fun τ hτ ↦ (hW_deriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hW_deriv τ hτ).deriv) ht_mem hSne.some_mem
    rw [hγt] at hconst
    have hFu : F u = W hSne.some (γ hSne.some) := dite_eq_left hSne
    rw [qfiScalarK_def, show qfiSimilarityVar g1 h t r = u from rfl, hFu]
    dsimp only [W] at hconst ⊢; linarith
  refine ⟨F, gtilde, fun t ht r hr ↦ ⟨hK0_eq t ht r hr, ?_⟩⟩
  have hFr_diff_all : ∀ ρ ∈ sr,
      DifferentiableAt ℝ (fun x ↦ F (qfiSimilarityVar g1 h t x)) ρ := fun ρ hρ ↦ by
    have hKr_diff : DifferentiableAt ℝ (K0 t) ρ :=
      (hK0 t ht ρ hρ).comp ρ ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))
    have hFr_eq : (fun x ↦ F (qfiSimilarityVar g1 h t x)) =ᶠ[𝓝 ρ]
        fun x ↦ K0 t x - (1 / (4 * g1 t)) * (deriv g1 t * x - g2 t) ^ 2 :=
      Filter.eventually_of_mem (hsr_open.mem_nhds hρ) fun x hx ↦ by
        dsimp only; rw [hK0_eq t ht x hx, qfiScalarK_def]; ring
    exact (hKr_diff.fun_sub
      (((((differentiableAt_id (𝕜 := ℝ)).const_mul (deriv g1 t)).sub_const (g2 t)).fun_pow
        2).const_mul _)).congr_of_eventuallyEq hFr_eq
  have hUq_d_all : ∀ ρ ∈ sr, DifferentiableAt ℝ (qfiEffectivePotential g1 g2 h F t) ρ :=
    fun ρ hρ ↦ ((((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _).fun_add
      ((differentiableAt_id (𝕜 := ℝ)).const_mul _)).fun_add ((hFr_diff_all ρ hρ).const_mul _)
  have hdz : ∀ ρ ∈ sr, deriv (fun x ↦ U t x - qfiEffectivePotential g1 g2 h F t x) ρ = 0 :=
    fun ρ hρ ↦ by
      have hp := hg1_pos t ht
      have hKr_diff : DifferentiableAt ℝ (K0 t) ρ :=
        (hK0 t ht ρ hρ).comp ρ ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))
      have hFr_eq : (fun x ↦ F (qfiSimilarityVar g1 h t x)) =ᶠ[𝓝 ρ]
          fun x ↦ K0 t x - (1 / (4 * g1 t)) * (deriv g1 t * x - g2 t) ^ 2 :=
        Filter.eventually_of_mem (hsr_open.mem_nhds hρ) fun x hx ↦ by
          dsimp only; rw [hK0_eq t ht x hx, qfiScalarK_def]; ring
      have hFr_deriv : deriv (fun x ↦ F (qfiSimilarityVar g1 h t x)) ρ =
          deriv (K0 t) ρ - deriv g1 t / (2 * g1 t) * (deriv g1 t * ρ - g2 t) := by
        rw [hFr_eq.deriv_eq]
        have hq : HasDerivAt (fun x ↦ (1 / (4 * g1 t)) * (deriv g1 t * x - g2 t) ^ 2)
            (deriv g1 t / (2 * g1 t) * (deriv g1 t * ρ - g2 t)) ρ := by
          refine (((((hasDerivAt_id' ρ).const_mul (deriv g1 t)).sub_const (g2 t)).fun_pow
            2).const_mul (1 / (4 * g1 t))).congr_deriv ?_; field_simp [hp.ne']; ring
        exact (hKr_diff.hasDerivAt.fun_sub hq).deriv
      have hUq_deriv : deriv (qfiEffectivePotential g1 g2 h F t) ρ = deriv (U t) ρ := by
        have h1 := ((hasDerivAt_id' ρ).fun_pow 2).const_mul
          ((1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (4 * g1 t))
        have h2 := (hasDerivAt_id' ρ).const_mul
          ((1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))))
        have h3 := (hFr_diff_all ρ hρ).hasDerivAt.const_mul (1 / (2 * g1 t))
        have hd_eq : deriv (qfiEffectivePotential g1 g2 h F t) ρ =
            ((1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (4 * g1 t)) *
              (2 * ρ ^ (2 - 1) * 1) +
            (1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))) * 1 +
            (1 / (2 * g1 t)) * deriv (fun x ↦ F (qfiSimilarityVar g1 h t x)) ρ :=
          ((h1.fun_add h2).fun_add h3).deriv
        rw [hd_eq, hFr_deriv, (isOneDQfiPdeSol_iff.mp (hpde t ht ρ hρ)).1]
        field_simp [hp.ne']; ring
      rw [((hUr t ht ρ hρ).hasDerivAt.fun_sub (hUq_d_all ρ hρ).hasDerivAt).deriv,
        hUq_deriv, sub_self]
  have hc := hsr_open.is_const_of_deriv_eq_zero hsr_conn
    (fun ρ hρ ↦ ((hUr t ht ρ hρ).fun_sub (hUq_d_all ρ hρ)).differentiableWithinAt) hdz hr hr₀
  dsimp only [gtilde]; linarith

/-- Unconditional local Case b classification via a characteristic flowbox: around any point
`(t₀, r₀) ∈ st × sr` (`0 < g1`, arbitrary sign-changing `g2`), there is an open preconnected
sub-rectangle `st' × sr' ⊆ st × sr` containing `(t₀, r₀)` on which `(K0, U)` equals
`(qfiScalarK g1 g2 h F, qfiEffectivePotential g1 g2 h F + g̃(t))` with zero domain-invariance or
monotonicity side conditions. -/
theorem qfi_local_classification_of_isOneDQfiPdeSol {g1 g2 h : ℝ → ℝ} {K0 U : ℝ → ℝ → ℝ}
    {st sr : Set ℝ} (hst_open : IsOpen st) (hsr_open : IsOpen sr)
    {t₀ r₀ : ℝ} (ht₀ : t₀ ∈ st) (hr₀ : r₀ ∈ sr)
    (hg1_pos : ∀ t ∈ st, 0 < g1 t) (hg1 : ∀ t ∈ st, DifferentiableAt ℝ g1 t)
    (hg1' : ∀ t ∈ st, DifferentiableAt ℝ (deriv g1) t) (hg2 : ∀ t ∈ st, DifferentiableAt ℝ g2 t)
    (hh : ∀ t ∈ st, HasDerivAt h ((1 / 2 : ℝ) * (g1 t) ^ (-(3 / 2 : ℝ)) * g2 t) t)
    (hK0 : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (t, r))
    (hUr : ∀ t ∈ st, ∀ r ∈ sr, DifferentiableAt ℝ (U t) r)
    (hpde : ∀ t ∈ st, ∀ r ∈ sr, IsOneDQfiPdeSol g1 g2 K0 U t r) :
    ∃ (st' sr' : Set ℝ) (F gtilde : ℝ → ℝ),
      IsOpen st' ∧ IsPreconnected st' ∧ t₀ ∈ st' ∧ st' ⊆ st ∧
      IsOpen sr' ∧ IsPreconnected sr' ∧ r₀ ∈ sr' ∧ sr' ⊆ sr ∧
      ∀ t ∈ st', ∀ r ∈ sr',
        K0 t r = qfiScalarK g1 g2 h F t r ∧
          U t r = qfiEffectivePotential g1 g2 h F t r + gtilde t := by
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    Real.sqrt (g1 q.2) * (qfiSimilarityVar g1 h q.1.1 q.1.2 - h q.2)
  have hΦ_val : Φ ((t₀, r₀), t₀) = r₀ := by
    have hne : Real.sqrt (g1 t₀) ≠ 0 := (Real.sqrt_pos.mpr (hg1_pos t₀ ht₀)).ne'
    simp only [Φ, qfiSimilarityVar_def]; field_simp [hne]; ring
  have hΦ_cont : ContinuousAt Φ ((t₀, r₀), t₀) := by
    have hp0 := hg1_pos t₀ ht₀
    have hg1_c1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ g1 q.1.1) ((t₀, r₀), t₀) :=
      (hg1 t₀ ht₀).continuousAt.comp (continuous_fst.comp continuous_fst).continuousAt
    have hg1_c2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ g1 q.2) ((t₀, r₀), t₀) :=
      (hg1 t₀ ht₀).continuousAt.comp continuous_snd.continuousAt
    have hh_c1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1) ((t₀, r₀), t₀) :=
      (hh t₀ ht₀).continuousAt.comp (continuous_fst.comp continuous_fst).continuousAt
    have hh_c2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ h q.2) ((t₀, r₀), t₀) :=
      (hh t₀ ht₀).continuousAt.comp continuous_snd.continuousAt
    have hsq1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ (Real.sqrt (g1 q.1.1))⁻¹) ((t₀, r₀), t₀) :=
      (Real.continuous_sqrt.continuousAt.comp hg1_c1).inv₀ (Real.sqrt_pos.mpr hp0).ne'
    have hu_c : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ qfiSimilarityVar g1 h q.1.1 q.1.2)
        ((t₀, r₀), t₀) :=
      (hsq1.mul (continuous_snd.comp continuous_fst).continuousAt).add hh_c1
    exact (Real.continuous_sqrt.continuousAt.comp hg1_c2).mul (hu_c.sub hh_c2)
  obtain ⟨ε₁, hε₁, hball_st⟩ := Metric.isOpen_iff.mp hst_open t₀ ht₀
  obtain ⟨ε₂, hε₂, hball_sr⟩ := Metric.isOpen_iff.mp hsr_open r₀ hr₀
  have hmem_nhds : Φ ⁻¹' sr ∈ 𝓝 ((t₀, r₀), t₀) :=
    hΦ_cont.preimage_mem_nhds (hsr_open.mem_nhds (hΦ_val.symm ▸ hr₀))
  obtain ⟨ε₃, hε₃, hball_Φ⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let δ : ℝ := min ε₁ (min ε₂ ε₃)
  have hδ : 0 < δ := lt_min hε₁ (lt_min hε₂ hε₃)
  let st' : Set ℝ := Set.Ioo (t₀ - δ) (t₀ + δ)
  let sr' : Set ℝ := Set.Ioo (r₀ - δ) (r₀ + δ)
  have ht₀' : t₀ ∈ st' := ⟨by linarith, by linarith⟩
  have hr₀' : r₀ ∈ sr' := ⟨by linarith, by linarith⟩
  have hst'_sub : st' ⊆ st := fun t ht ↦ hball_st (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, min_le_left ε₁ (min ε₂ ε₃)],
      by linarith [ht.2, min_le_left ε₁ (min ε₂ ε₃)]⟩)
  have hsr'_sub : sr' ⊆ sr := fun r hr ↦ hball_sr (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ ≤ ε₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hflow : ∀ t ∈ st', ∀ r ∈ sr', ∀ τ ∈ st', Φ ((t, r), τ) ∈ sr := fun t ht r hr τ hτ ↦ by
    apply hball_Φ
    have hle : δ ≤ ε₃ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hdt : dist t t₀ < ε₃ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdr : dist r r₀ < ε₃ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hdτ : dist τ t₀ < ε₃ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt hdt hdr) hdτ
  -- Extend K0 on st' × sr via flow from (t₀, r₀) or classify directly on st' × sr' via st' × sr
  -- Notice K0, U satisfy hpde on all of st' × sr!
  let W : ℝ → ℝ → ℝ := fun τ ρ ↦ K0 τ ρ - (1 / (4 * g1 τ)) * (deriv g1 τ * ρ - g2 τ) ^ 2
  let F : ℝ → ℝ := fun u ↦ W t₀ (Real.sqrt (g1 t₀) * (u - h t₀))
  let gtilde : ℝ → ℝ := fun t ↦ U t r₀ - qfiEffectivePotential g1 g2 h F t r₀
  have hK0_eq : ∀ t ∈ st', ∀ r ∈ sr', K0 t r = qfiScalarK g1 g2 h F t r := fun t ht r hr ↦ by
    let u := qfiSimilarityVar g1 h t r
    let γ : ℝ → ℝ := fun τ ↦ Real.sqrt (g1 τ) * (u - h τ)
    have hγt : γ t = r := by
      have hne : Real.sqrt (g1 t) ≠ 0 := (Real.sqrt_pos.mpr (hg1_pos t (hst'_sub ht))).ne'
      simp only [γ, u, qfiSimilarityVar_def]; field_simp [hne]; ring
    have hγ_deriv : ∀ τ ∈ st',
        HasDerivAt γ ((deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) τ := fun τ hτ ↦ by
      have hp := hg1_pos τ (hst'_sub hτ)
      have hne : Real.sqrt (g1 τ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hs : HasDerivAt (fun σ ↦ Real.sqrt (g1 σ)) (deriv g1 τ / (2 * Real.sqrt (g1 τ))) τ :=
        ((hg1 τ (hst'_sub hτ)).hasDerivAt.sqrt hp.ne').congr_deriv (by ring)
      have hh' : HasDerivAt (fun σ ↦ u - h σ) (-(g2 τ / (2 * g1 τ * Real.sqrt (g1 τ)))) τ := by
        refine ((hh τ (hst'_sub hτ)).const_sub u).congr_deriv ?_
        rw [rpow_neg_three_halves_eq hp]; field_simp [hp.ne', hne]
      refine (hs.fun_mul hh').congr_deriv ?_
      have hsq : Real.sqrt (g1 τ) * Real.sqrt (g1 τ) = g1 τ := Real.mul_self_sqrt hp.le
      dsimp only [γ]; field_simp [hp.ne', hne]
      linear_combination -deriv g1 τ * (u - h τ) * hsq
    have hW_deriv : ∀ τ ∈ st', HasDerivAt (fun σ ↦ W σ (γ σ)) 0 τ := fun τ hτ ↦ by
      have hτ_st := hst'_sub hτ
      have hγmem : γ τ ∈ sr := hflow t ht r hr τ hτ
      have hp := hg1_pos τ hτ_st
      have hK0_d := hK0 τ hτ_st (γ τ) hγmem
      have hK0_1 : HasDerivAt (fun σ ↦ K0 σ (γ σ))
          (deriv (fun σ ↦ K0 σ (γ τ)) τ + deriv (K0 τ) (γ τ) * ((deriv g1 τ * γ τ - g2 τ) /
            (2 * g1 τ))) τ := by
        have hcomp :=
          hK0_d.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hγ_deriv τ hτ))
        have h1 : deriv (fun σ ↦ K0 σ (γ τ)) τ =
            fderiv ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (τ, γ τ) (1, 0) := by
          simpa only [Function.comp_def, id_eq] using (hK0_d.hasFDerivAt.comp_hasDerivAt τ
            ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (γ τ)))).deriv
        have h2 : deriv (K0 τ) (γ τ) =
            fderiv ℝ (fun p : ℝ × ℝ ↦ K0 p.1 p.2) (τ, γ τ) (0, 1) := by
          simpa only [Function.comp_def, id_eq] using (hK0_d.hasFDerivAt.comp_hasDerivAt (γ τ)
            ((hasDerivAt_const (γ τ) τ).prodMk (hasDerivAt_id (γ τ)))).deriv
        refine hcomp.congr_deriv ?_
        have hdec : ((1 : ℝ), (deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) =
            (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
            ((deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, ← h1, ← h2]
        ring
      have hinv : HasDerivAt (fun σ ↦ 1 / (4 * g1 σ)) (-deriv g1 τ / (4 * (g1 τ) ^ 2)) τ := by
        refine ((hasDerivAt_const τ (1 : ℝ)).fun_div ((hg1 τ hτ_st).hasDerivAt.const_mul 4)
          (mul_ne_zero (by norm_num) hp.ne')).congr_deriv ?_; field_simp [hp.ne']; ring
      have hsq : HasDerivAt (fun σ ↦ (deriv g1 σ * γ σ - g2 σ) ^ 2)
          (2 * (deriv g1 τ * γ τ - g2 τ) * (deriv^[2] g1 τ * γ τ +
            deriv g1 τ * ((deriv g1 τ * γ τ - g2 τ) / (2 * g1 τ)) - deriv g2 τ)) τ := by
        refine (((((hg1' τ hτ_st).hasDerivAt.fun_mul (hγ_deriv τ hτ)).fun_sub
          (hg2 τ hτ_st).hasDerivAt).fun_pow 2).congr_deriv ?_)
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; ring
      refine (hK0_1.fun_sub (hinv.fun_mul hsq)).congr_deriv ?_
      obtain ⟨hp1, hp2⟩ := isOneDQfiPdeSol_iff.mp (hpde τ hτ_st (γ τ) hγmem)
      rw [hp1, hp2]; field_simp [hp.ne']; ring
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦ (hW_deriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hW_deriv τ hτ).deriv) ht ht₀'
    rw [hγt] at hconst
    rw [qfiScalarK_def]; dsimp only [W, F, γ, u] at hconst ⊢; linarith
  refine ⟨st', sr', F, gtilde, isOpen_Ioo, isPreconnected_Ioo, ht₀', hst'_sub,
    isOpen_Ioo, isPreconnected_Ioo, hr₀', hsr'_sub, fun t ht r hr ↦ ⟨hK0_eq t ht r hr, ?_⟩⟩
  have ht_st := hst'_sub ht
  have hFr_diff_all : ∀ ρ ∈ sr',
      DifferentiableAt ℝ (fun x ↦ F (qfiSimilarityVar g1 h t x)) ρ := fun ρ hρ ↦ by
    have hKr_diff : DifferentiableAt ℝ (K0 t) ρ :=
      (hK0 t ht_st ρ (hsr'_sub hρ)).comp ρ
        ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))
    have hFr_eq : (fun x ↦ F (qfiSimilarityVar g1 h t x)) =ᶠ[𝓝 ρ]
        fun x ↦ K0 t x - (1 / (4 * g1 t)) * (deriv g1 t * x - g2 t) ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun x hx ↦ by
        dsimp only; rw [hK0_eq t ht x hx, qfiScalarK_def]; ring
    exact (hKr_diff.fun_sub
      (((((differentiableAt_id (𝕜 := ℝ)).const_mul (deriv g1 t)).sub_const (g2 t)).fun_pow
        2).const_mul _)).congr_of_eventuallyEq hFr_eq
  have hUq_d_all : ∀ ρ ∈ sr', DifferentiableAt ℝ (qfiEffectivePotential g1 g2 h F t) ρ :=
    fun ρ hρ ↦ ((((differentiableAt_id (𝕜 := ℝ)).fun_pow 2).const_mul _).fun_add
      ((differentiableAt_id (𝕜 := ℝ)).const_mul _)).fun_add ((hFr_diff_all ρ hρ).const_mul _)
  have hdz : ∀ ρ ∈ sr', deriv (fun x ↦ U t x - qfiEffectivePotential g1 g2 h F t x) ρ = 0 :=
    fun ρ hρ ↦ by
      have hp := hg1_pos t ht_st
      have hKr_diff : DifferentiableAt ℝ (K0 t) ρ :=
        (hK0 t ht_st ρ (hsr'_sub hρ)).comp ρ
          ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))
      have hFr_eq : (fun x ↦ F (qfiSimilarityVar g1 h t x)) =ᶠ[𝓝 ρ]
          fun x ↦ K0 t x - (1 / (4 * g1 t)) * (deriv g1 t * x - g2 t) ^ 2 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun x hx ↦ by
          dsimp only; rw [hK0_eq t ht x hx, qfiScalarK_def]; ring
      have hFr_deriv : deriv (fun x ↦ F (qfiSimilarityVar g1 h t x)) ρ =
          deriv (K0 t) ρ - deriv g1 t / (2 * g1 t) * (deriv g1 t * ρ - g2 t) := by
        rw [hFr_eq.deriv_eq]
        have hq : HasDerivAt (fun x ↦ (1 / (4 * g1 t)) * (deriv g1 t * x - g2 t) ^ 2)
            (deriv g1 t / (2 * g1 t) * (deriv g1 t * ρ - g2 t)) ρ := by
          refine (((((hasDerivAt_id' ρ).const_mul (deriv g1 t)).sub_const (g2 t)).fun_pow
            2).const_mul (1 / (4 * g1 t))).congr_deriv ?_; field_simp [hp.ne']; ring
        exact (hKr_diff.hasDerivAt.fun_sub hq).deriv
      have hUq_deriv : deriv (qfiEffectivePotential g1 g2 h F t) ρ = deriv (U t) ρ := by
        have h1 := ((hasDerivAt_id' ρ).fun_pow 2).const_mul
          ((1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (4 * g1 t))
        have h2 := (hasDerivAt_id' ρ).const_mul
          ((1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))))
        have h3 := (hFr_diff_all ρ hρ).hasDerivAt.const_mul (1 / (2 * g1 t))
        have hd_eq : deriv (qfiEffectivePotential g1 g2 h F t) ρ =
            ((1 / 8 : ℝ) * (deriv g1 t / g1 t) ^ 2 - deriv^[2] g1 t / (4 * g1 t)) *
              (2 * ρ ^ (2 - 1) * 1) +
            (1 / (2 * g1 t)) * (deriv g2 t - g2 t * (deriv g1 t / (2 * g1 t))) * 1 +
            (1 / (2 * g1 t)) * deriv (fun x ↦ F (qfiSimilarityVar g1 h t x)) ρ :=
          ((h1.fun_add h2).fun_add h3).deriv
        rw [hd_eq, hFr_deriv, (isOneDQfiPdeSol_iff.mp (hpde t ht_st ρ (hsr'_sub hρ))).1]
        field_simp [hp.ne']; ring
      rw [((hUr t ht_st ρ (hsr'_sub hρ)).hasDerivAt.fun_sub (hUq_d_all ρ hρ).hasDerivAt).deriv,
        hUq_deriv, sub_self]
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun ρ hρ ↦ ((hUr t ht_st ρ (hsr'_sub hρ)).fun_sub
      (hUq_d_all ρ hρ)).differentiableWithinAt) hdz hr hr₀'
  dsimp only [gtilde]; linarith

end CaseB

end Papers.arxiv_2111_08624
