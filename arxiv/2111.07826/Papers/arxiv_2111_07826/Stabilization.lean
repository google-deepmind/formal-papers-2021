module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria I. Delova, Olga S. Rozanova,
   "The Interplay of Regularizing Factors in the Model of Upper Hybrid Oscillations of Cold
   Plasma", arXiv:2111.07826 (v3), https://arxiv.org/abs/2111.07826, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07826.PeriodicAndBlowup
public import Papers.arxiv_2111_07826.Spectrum
public import Papers.arxiv_2111_07826.Thresholds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Upper Hybrid Plasma Oscillations: Stabilization and Spectral Dichotomy

Formalization of Theorem 4 part 2 (``, lines 458–460 and 468–490), Corollary 1
(lines 492–517), and Section 3 pulse monotonicity/symmetry (`Hybrid2.tex` lines 426, 442) in
`Hybrid2.tex` (`arXiv:2111.07826v3`) under standard Lean axioms:

1. **Casus irreducibilis identity `\eqref{Il3}`**: for `uhK B₀ ν < 0`, any complex cube root
   `z = a + i b` of `uhCardanoA B₀ ν ± i uhCardanoB B₀ ν` satisfies `b ≠ 0`, `a² + b² = -36 K₂`,
   the exact imaginary-part identity `\eqref{Il3}`, `Im λ₃ = 0`, and `uhCubicEval B₀ ν (Re λ₃) = 0`.
2. **Uniform Eulerian stabilization (`0 < ν`)**: bounded initial data `(V₁₀, V₂₀, E₀)` yields
   uniform exponential decay `‖(V₁, V₂, E)(θ, ρ)‖ ≤ K exp (-α θ) C` (`K, α > 0` depending only on
   `B₀, ν`), hence pointwise convergence to `(0, 0, 0)` as `θ → +∞`.
3. **Oscillation vs. eventual monotonicity (`uhK > 0` iff oscillatory) & Corollary 1 bridge**:
   when `uhK ≤ 0`, every component of `uhCharState`, `uhQ`, and global `C¹` solutions along
   characteristics is eventually monotone; when `0 < uhK`, oscillatory characteristic trajectories
   (and global `C^∞` PDE solutions for `0 ≤ ν`) exist; connected directly to the Corollary 1
   thresholds `uhNuMinus`, `uhNuPlus`, `uhB0Crit`, and `uhNuCritZero`, plus Section 3
   `k`-monotonicity and `B₀ ↦ -B₀` symmetry.

## Main declarations

* `uhCardanoA`, `uhCardanoB`, `uhCardanoA_sq_add_uhCardanoB_sq`,
  `im_complexCardano_eq_Il3_and_zero`.
* `exists_exp_decay_isUpperHybridSol_of_bdd`, `not_tendsto_zero_uhEulerE_arctan_counterexample`.
* `IsEventuallyMonotone`, `OscillatesAtTop`, `OscillatesAtTop.not_isEventuallyMonotone`,
  `isEventuallyMonotone_uhCharState_of_uhK_nonpos`, `isEventuallyMonotone_uhQ_of_uhK_nonpos`,
  `exists_oscillatesAtTop_of_uhK_pos`, `exists_oscillatesAtTop_isUpperHybridSol_of_uhK_pos`,
  `uhK_pos_iff_exists_oscillatesAtTop`, `uhK_one_two_monotonic_counterexample`,
  `uhK_literal_formula_counterexample`, `uhCharState_neg_B0`, `uhQ_neg_B0_zero_q2`,
  `exists_uhQ_eq_zero_of_le`, `isEventuallyMonotone_eval_uhCharMap_of_uhK_nonpos`,
  `corollary_one_thresholds_dichotomy`.

## Source correspondence

* `Hybrid2.tex` (`arXiv:2111.07826v3`):
  * Theorem 4 part 2 (``, ll. 458–460, 468–490) and `\eqref{Il3}` (ll. 480–489).
  * Corollary 1 PDE-level threshold classification (ll. 492–517) and Section 3 Fig. 1/2
    monotonicity/symmetry (ll. 426, 442, 514).

## Formalization Notes

1. **Unbounded Eulerian non-stabilization (`Hybrid2.tex` ll. 458–460, 469–470)**: at `(B₀, ν) =
   (0, 3)` (`0 < ν`, `uhK 0 3 = -5/4 < 0`), the `C^∞` unbounded data `V₁₀ = V₂₀ = 0`,
   `E₀(ρ) = ρ - arctan ρ` generates a global `C¹` solution on `[0, ∞) × ℝ` with
   `uhEulerE 0 3 0 0 E₀ θ 2 → 2 - π / 2 > 0` as `θ → +∞`
   (`not_tendsto_zero_uhEulerE_arctan_counterexample`).
2. **Monotonic decay despite `0 < uhK` (`Hybrid2.tex` ll. 458–460, 472)**: at `(B₀, ν) = (1, 2)`,
   `uhK 1 2 = 11 > 0` yet `Re λ₃ < λ₂ < 0`, so non-eigenvector initial data `(0, 0, 1)` and a
   global `C^∞` standard-pulse solution decay eventually monotonically to `0`
   (`uhK_one_two_monotonic_counterexample`).
3. **Printed constant term in `\eqref{K}` (`Hybrid2.tex` l. 368)**: at `(0, 2)`, `1 - 3/4 ν²` gives
   `-2 < 0` despite `uhCubicPoly 0 2 = (λ + 2)(λ + 1)²` having double root `-1`
   (`uhK_literal_formula_counterexample`).
-/

public section

namespace Papers.arxiv_2111_07826

open Filter Function Matrix Polynomial Real Set Topology
open scoped ContDiff

private lemma hasDerivAt_exp_mul (c θ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (c * Real.exp (c * θ)) θ :=
  (((hasDerivAt_id θ).const_mul c).exp).congr_deriv (by simp only [id_eq]; ring)

private lemma isUpperHybridSol_of_deriv_le_quarter {B₀ ν : ℝ} (hν : 0 ≤ ν)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} (hV₁ : ContDiff ℝ ⊤ V₁₀) (hV₂ : ContDiff ℝ ⊤ V₂₀)
    (hE : ContDiff ℝ ⊤ E₀) (hbdd : ∃ C : ℝ, ∀ ρ, |V₁₀ ρ| ≤ C ∧ |V₂₀ ρ| ≤ C ∧ |E₀ ρ| ≤ C)
    (hderiv : ∀ ρ₀, |deriv V₁₀ ρ₀| ≤ 1 / 4 ∧ |deriv V₂₀ ρ₀| ≤ 1 / 4 ∧ |deriv E₀ ρ₀| ≤ 1 / 4) :
    IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀
      (uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀) (uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀) (uhEulerE B₀ ν V₁₀ V₂₀ E₀) := by
  refine isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_bdd (n := ⊤) le_top hV₁ hV₂ hE hbdd ?_
  intro θ hθ ρ₀
  set q₁₀ := deriv V₁₀ ρ₀; set q₂₀ := deriv V₂₀ ρ₀; set s₀ := deriv E₀ ρ₀
  have hen := uhEnergy_le_of_nu_nonneg (B₀ := B₀) hν ordConnected_univ (mem_univ 0) (mem_univ θ)
    hθ.le
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν q₁₀ q₂₀ s₀ τ).1.hasDerivWithinAt)
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν q₁₀ q₂₀ s₀ τ).2.1.hasDerivWithinAt)
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν q₁₀ q₂₀ s₀ τ).2.2.hasDerivWithinAt)
  simp only [uhCharState_zero, uhEnergy_def] at hen
  obtain ⟨hd1, hd2, hd3⟩ := hderiv ρ₀
  have hsq_le : ∀ x : ℝ, |x| ≤ 1 / 4 → x ^ 2 ≤ 1 / 16 := fun x hx ↦ by
    rw [← sq_abs x]; exact (sq_le_sq' (by linarith [abs_nonneg x]) hx).trans (by norm_num)
  have hp3_sq : (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2 ^ 2 ≤ 3 / 16 := by
    have h1 := hsq_le q₁₀ hd1; have h2 := hsq_le q₂₀ hd2; have h3 := hsq_le s₀ hd3
    nlinarith [sq_nonneg (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).1,
      sq_nonneg (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.1]
  have hp3_bd : |(uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2| < 1 / 2 := by
    have hlt : (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    rw [← sq_abs] at hlt
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp hlt
  rw [uhQ_eq_one_add_charState_sub]
  exact ne_of_gt (by linarith [(abs_lt.mp hp3_bd).1, (abs_le.mp hd3).2])

/-! ### 1. Casus Irreducibilis Identity -/

section CasusIrreducibilis

/-- Real part `A(B₀, ν) = 8 ν³ + 36 (2 B₀² - 1) ν` of the Cardano radicand. -/
noncomputable def uhCardanoA (B₀ ν : ℝ) : ℝ :=
  8 * ν ^ 3 + 36 * (2 * B₀ ^ 2 - 1) * ν

/-- Definitional expansion of `uhCardanoA`. -/
theorem uhCardanoA_def (B₀ ν : ℝ) :
    uhCardanoA B₀ ν = 8 * ν ^ 3 + 36 * (2 * B₀ ^ 2 - 1) * ν := by rfl

/-- Imaginary coefficient `B(B₀, ν) = 24 √(-3 K(B₀, ν))` in the casus irreducibilis radicand. -/
noncomputable def uhCardanoB (B₀ ν : ℝ) : ℝ :=
  24 * Real.sqrt (-3 * uhK B₀ ν)

/-- Definitional expansion of `uhCardanoB`. -/
theorem uhCardanoB_def (B₀ ν : ℝ) :
    uhCardanoB B₀ ν = 24 * Real.sqrt (-3 * uhK B₀ ν) := by rfl

/-- Norm-squared identity `A² + B² = (-36 K₂)³` and strict positivity `0 < B`, `K₂ < 0`
whenever `uhK B₀ ν < 0`. -/
theorem uhCardanoA_sq_add_uhCardanoB_sq {B₀ ν : ℝ} (hK : uhK B₀ ν < 0) :
    0 < uhCardanoB B₀ ν ∧
      uhCardanoA B₀ ν ^ 2 + uhCardanoB B₀ ν ^ 2 = (-36 * uhK₂ B₀ ν) ^ 3 ∧
      uhK₂ B₀ ν < 0 := by
  have hB : 0 < uhCardanoB B₀ ν := by
    rw [uhCardanoB_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hid : uhCardanoA B₀ ν ^ 2 + uhCardanoB B₀ ν ^ 2 = (-36 * uhK₂ B₀ ν) ^ 3 := by
    rw [uhCardanoA_def, uhCardanoB_def, mul_pow, Real.sq_sqrt (by linarith), uhK_def, uhK₂_def]
    ring
  have hcube : 0 < (-36 * uhK₂ B₀ ν) ^ 3 := by nlinarith [sq_nonneg (uhCardanoA B₀ ν)]
  have hK₂ : uhK₂ B₀ ν < 0 := by
    by_contra hle; push Not at hle
    exact absurd (Odd.pow_nonpos (by decide : Odd 3) (by linarith : -36 * uhK₂ B₀ ν ≤ 0))
      (not_le_of_gt hcube)
  exact ⟨hB, hid, hK₂⟩

/-- In the casus irreducibilis (`uhK B₀ ν < 0`), any complex cube root `z = a + i b` of
`uhCardanoA B₀ ν ± i uhCardanoB B₀ ν` yields `b ≠ 0`, `36 K₂ + a² + b² = 0`, the exact
imaginary-part identity, `lam₃.im = 0`, and a real root `lam₃.re` of `uhCubicEval B₀ ν`. -/
theorem im_complexCardano_eq_Il3_and_zero {B₀ ν a b : ℝ} (hK : uhK B₀ ν < 0)
    (hz : (⟨a, b⟩ : ℂ) ^ 3 = ⟨uhCardanoA B₀ ν, uhCardanoB B₀ ν⟩ ∨
      (⟨a, b⟩ : ℂ) ^ 3 = ⟨uhCardanoA B₀ ν, -uhCardanoB B₀ ν⟩) :
    let z : ℂ := ⟨a, b⟩
    let lam₃ : ℂ := -z / 12 + 3 * (uhK₂ B₀ ν : ℂ) / z - 2 * (ν : ℂ) / 3 +
      Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (z / 6 + 6 * (uhK₂ B₀ ν : ℂ) / z)
    b ≠ 0 ∧ 0 < a ^ 2 + b ^ 2 ∧ 36 * uhK₂ B₀ ν + a ^ 2 + b ^ 2 = 0 ∧
      lam₃.im = (Real.sqrt 3 * a - b) / (12 * (a ^ 2 + b ^ 2)) *
        (36 * uhK₂ B₀ ν + a ^ 2 + b ^ 2) ∧
      lam₃.im = 0 ∧ uhCubicEval B₀ ν lam₃.re = 0 := by
  dsimp only
  set z : ℂ := ⟨a, b⟩; set A := uhCardanoA B₀ ν; set B := uhCardanoB B₀ ν; set K₂ := uhK₂ B₀ ν
  set lam₃ : ℂ := -z / 12 + 3 * (K₂ : ℂ) / z - 2 * (ν : ℂ) / 3 +
    Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (z / 6 + 6 * (K₂ : ℂ) / z)
  obtain ⟨hB_pos, hAB, _⟩ := uhCardanoA_sq_add_uhCardanoB_sq hK
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have him0 : (z ^ 3).im = 0 := by
      rw [show z = (a : ℂ) from Complex.ext rfl hb0]; norm_cast
    rcases hz with h | h <;> rw [h] at him0 <;> linarith
  have hr2_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb_ne]
  have hnsq_z : Complex.normSq z = a ^ 2 + b ^ 2 := by simp [z, Complex.normSq_apply]; ring
  have hnsq_z3 : Complex.normSq (z ^ 3) = A ^ 2 + B ^ 2 := by
    rcases hz with h | h <;> rw [h, Complex.normSq_apply] <;> simp <;> ring
  have hr2_eq : a ^ 2 + b ^ 2 = -36 * K₂ :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective
      (by rw [← hnsq_z, ← map_pow Complex.normSq z 3, hnsq_z3, hAB])
  have hsum0 : 36 * K₂ + a ^ 2 + b ^ 2 = 0 := by linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ hb_ne (by simpa [z] using congrArg Complex.im h0)
  have hz_inv : z⁻¹ = ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2)⟩ :=
    inv_eq_of_mul_eq_one_right (Complex.ext
      (by simp only [z, Complex.mul_re, Complex.one_re]; field_simp; ring)
      (by simp only [z, Complex.mul_im, Complex.one_im]; field_simp; ring))
  have him_eq : lam₃.im =
      (Real.sqrt 3 * a - b) / (12 * (a ^ 2 + b ^ 2)) * (36 * K₂ + a ^ 2 + b ^ 2) := by
    dsimp only [lam₃]
    rw [show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_cast, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_cast]
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, hz_inv, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.neg_im, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, z]
    field_simp; ring
  have him0 : lam₃.im = 0 := by rw [him_eq, hsum0, mul_zero]
  set w₁ : ℂ := ⟨-1 / 12, Real.sqrt 3 / 12⟩ * z
  set w₂ : ℂ := ⟨3, 3 * Real.sqrt 3⟩ * (K₂ : ℂ) / z
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hshift : lam₃ + ((2 * ν / 3 : ℝ) : ℂ) = w₁ + w₂ := by
    have hs : lam₃ + ((2 * ν / 3 : ℝ) : ℂ) =
        ⟨-1 / 12, Real.sqrt 3 / 12⟩ * z + ⟨3, 3 * Real.sqrt 3⟩ * (K₂ : ℂ) * z⁻¹ := by
      dsimp only [lam₃]
      rw [show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_cast, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_cast]
      apply Complex.ext <;> simp [div_eq_mul_inv] <;> ring
    simpa only [w₁, w₂, div_eq_mul_inv] using hs
  have hw12 : w₁ * w₂ = -(K₂ : ℂ) := by
    have hc : (⟨-1 / 12, Real.sqrt 3 / 12⟩ : ℂ) * ⟨3, 3 * Real.sqrt 3⟩ = -1 := by
      apply Complex.ext <;> simp <;> nlinarith [hsq3]
    calc w₁ * w₂ = (⟨-1 / 12, Real.sqrt 3 / 12⟩ * ⟨3, 3 * Real.sqrt 3⟩) *
          (K₂ : ℂ) * (z / z) := by dsimp only [w₁, w₂]; ring
      _ = -(K₂ : ℂ) := by rw [hc, div_self hz_ne]; ring
  have hcb3 : ∀ x y : ℝ,
      (⟨x, y⟩ : ℂ) ^ 3 = ⟨x ^ 3 - 3 * x * y ^ 2, 3 * x ^ 2 * y - y ^ 3⟩ := fun x y ↦ by
    rw [pow_three]; apply Complex.ext <;> simp <;> ring
  have hc1 : (⟨-1 / 12, Real.sqrt 3 / 12⟩ : ℂ) ^ 3 = ((1 / 216 : ℝ) : ℂ) := by
    rw [hcb3]
    have hysq : (Real.sqrt 3 / 12) ^ 2 = 1 / 48 := by rw [div_pow, hsq3]; norm_num
    have hycb : (Real.sqrt 3 / 12) ^ 3 = 1 / 48 * (Real.sqrt 3 / 12) := by
      rw [pow_succ, hysq]
    apply Complex.ext <;> simp [hysq, hycb] <;> ring
  have hc2 : (⟨3, 3 * Real.sqrt 3⟩ : ℂ) ^ 3 = ((-216 : ℝ) : ℂ) := by
    rw [hcb3]
    have hysq : (3 * Real.sqrt 3) ^ 2 = 27 := by rw [mul_pow, hsq3]; norm_num
    have hycb : (3 * Real.sqrt 3) ^ 3 = 27 * (3 * Real.sqrt 3) := by rw [pow_succ, hysq]
    apply Complex.ext <;> simp [hysq, hycb] <;> ring
  have hsum_cubes : z ^ 3 + ((A ^ 2 + B ^ 2 : ℝ) : ℂ) / z ^ 3 = ((2 * A : ℝ) : ℂ) := by
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz_ne
    rcases hz with h | h
    · have hc : ((A ^ 2 + B ^ 2 : ℝ) : ℂ) = ⟨A, -B⟩ * z ^ 3 := by
        rw [h]; apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
      rw [div_eq_of_eq_mul hz3 hc, h]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
    · have hc : ((A ^ 2 + B ^ 2 : ℝ) : ℂ) = ⟨A, B⟩ * z ^ 3 := by
        rw [h]; apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
      rw [div_eq_of_eq_mul hz3 hc, h]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hw3_sum : w₁ ^ 3 + w₂ ^ 3 = -(uhDepQ B₀ ν : ℂ) := by
    have hK2_cube : -216 * (K₂ : ℂ) ^ 3 = ((A ^ 2 + B ^ 2 : ℝ) : ℂ) / 216 := by
      exact_mod_cast (by rw [hAB]; ring : -216 * K₂ ^ 3 = (A ^ 2 + B ^ 2) / 216)
    have hA_eq : -(uhDepQ B₀ ν) = 2 * A / 216 := by
      dsimp only [A]; rw [uhDepQ_def, uhCardanoA_def]; ring
    calc w₁ ^ 3 + w₂ ^ 3
        = ⟨-1 / 12, Real.sqrt 3 / 12⟩ ^ 3 * z ^ 3 +
            ⟨3, 3 * Real.sqrt 3⟩ ^ 3 * (K₂ : ℂ) ^ 3 / z ^ 3 := by dsimp only [w₁, w₂]; ring
      _ = (z ^ 3 + ((A ^ 2 + B ^ 2 : ℝ) : ℂ) / z ^ 3) / 216 := by
            rw [hc1, hc2, show ((1 / 216 : ℝ) : ℂ) = 1 / 216 by norm_num,
              show ((-216 : ℝ) : ℂ) = -216 by norm_num,
              show (-216 : ℂ) * (K₂ : ℂ) ^ 3 / z ^ 3 = (-216 * (K₂ : ℂ) ^ 3) / z ^ 3 by ring,
              hK2_cube]
            ring
      _ = -(uhDepQ B₀ ν : ℂ) := by rw [hsum_cubes]; exact_mod_cast hA_eq.symm
  have haeval0 : aeval lam₃ (uhCubicPoly B₀ ν) = 0 := by
    have hp : (uhDepP B₀ ν : ℂ) = 3 * (K₂ : ℂ) := by exact_mod_cast uhDepP_eq_three_mul_uhK₂ B₀ ν
    have hdep : (w₁ + w₂) ^ 3 + (uhDepP B₀ ν : ℂ) * (w₁ + w₂) + (uhDepQ B₀ ν : ℂ) = 0 :=
      calc (w₁ + w₂) ^ 3 + (uhDepP B₀ ν : ℂ) * (w₁ + w₂) + (uhDepQ B₀ ν : ℂ)
          = (w₁ ^ 3 + w₂ ^ 3) + (3 * (w₁ * w₂) + (uhDepP B₀ ν : ℂ)) * (w₁ + w₂) +
              (uhDepQ B₀ ν : ℂ) := by ring
        _ = 0 := by rw [hw3_sum, hw12, hp]; ring
    rw [aeval_uhCubicPoly, eq_sub_of_add_eq hshift]
    rw [uhDepP_def, uhDepQ_def] at hdep
    simp only [Complex.coe_algebraMap]; push_cast at hdep ⊢; linear_combination hdep
  exact ⟨hb_ne, hr2_pos, hsum0, him_eq, him0, uhCubicEval_eq_zero_of_aeval_ofReal
    (by rwa [show (lam₃.re : ℂ) = lam₃ from Complex.ext rfl him0.symm])⟩

end CasusIrreducibilis

/-! ### 2. Uniform Eulerian Stabilization and Unbounded Counterexample -/

section EulerianStabilization

/-- Uniform exponential decay and pointwise stabilization to `(0, 0, 0)` for every global
`C¹` upper hybrid solution with `0 < ν` and uniformly bounded initial data. -/
theorem exists_exp_decay_isUpperHybridSol_of_bdd {B₀ ν : ℝ} (hν : 0 < ν) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ} {C : ℝ},
        IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E →
        (∀ ρ₀, |V₁₀ ρ₀| ≤ C ∧ |V₂₀ ρ₀| ≤ C ∧ |E₀ ρ₀| ≤ C) →
        (∀ θ ≥ 0, ∀ ρ, ‖(V₁ θ ρ, V₂ θ ρ, E θ ρ)‖ ≤ K * Real.exp (-α * θ) * C) ∧
        (∀ ρ, Tendsto (fun θ ↦ (V₁ θ ρ, V₂ θ ρ, E θ ρ)) atTop (𝓝 (0, 0, 0))) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := exists_exp_decay_uhCharState hν
  refine ⟨K, α, hK, hα, fun {V₁₀ V₂₀ E₀ V₁ V₂ E C} hsol hbdd ↦ ?_⟩
  have hbound : ∀ θ ≥ 0, ∀ ρ,
      ‖(V₁ θ ρ, V₂ θ ρ, E θ ρ)‖ ≤ K * Real.exp (-α * θ) * C := fun θ hθ ρ ↦ by
    have hsol' := (isUpperHybridSol_iff B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E).1 hsol
    obtain ⟨ρ₀, hρ₀⟩ := hsol'.surjective_uhCharMap (convex_Ici 0).ordConnected
      (mem_Ici.mpr le_rfl) hθ ρ
    have heval := hsol'.eval_uhCharMap (convex_Ici 0).ordConnected (mem_Ici.mpr le_rfl) hθ ρ₀
    rw [hρ₀] at heval; rw [heval]
    obtain ⟨h1, h2, h3⟩ := hbdd ρ₀
    have hnorm : ‖(V₁₀ ρ₀, V₂₀ ρ₀, E₀ ρ₀)‖ ≤ C := by
      simp only [Prod.norm_def, Real.norm_eq_abs]; exact max_le h1 (max_le h2 h3)
    exact (hdecay (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ hθ).trans
      (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK.le (Real.exp_pos _).le))
  refine ⟨hbound, fun ρ ↦ squeeze_zero_norm'
    (eventually_ge_atTop 0 |>.mono fun θ hθ ↦ hbound θ hθ ρ) ?_⟩
  have hlin : Tendsto (fun θ ↦ -α * θ) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
  simpa using ((tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)).mul_const C)

/-- Erratum counterexample: at `(B₀, ν) = (0, 3)` (`0 < ν`, `uhK 0 3 = -5/4 < 0`), the
unbounded `C^∞` initial datum `E₀(ρ) = ρ - arctan ρ`, `V₁₀ = V₂₀ = 0` produces a global `C¹`
upper hybrid solution whose Eulerian electric field at `ρ = 2` stays strictly above
`2 - π / 2 > 0` for all `θ ≥ 0` and converges to `2 - π / 2` instead of `0`. -/
theorem not_tendsto_zero_uhEulerE_arctan_counterexample :
    let E₀ : ℝ → ℝ := fun ρ ↦ ρ - Real.arctan ρ
    uhK 0 3 < 0 ∧ ContDiff ℝ ⊤ E₀ ∧
      IsUpperHybridSol 0 3 0 0 E₀
        (uhEulerV₁ 0 3 0 0 E₀) (uhEulerV₂ 0 3 0 0 E₀) (uhEulerE 0 3 0 0 E₀) ∧
      (∀ θ ≥ 0, 2 - Real.pi / 2 < uhEulerE 0 3 0 0 E₀ θ 2) ∧
      Tendsto (fun θ ↦ uhEulerE 0 3 0 0 E₀ θ 2) atTop (𝓝 (2 - Real.pi / 2)) ∧
      ¬ Tendsto (fun θ ↦ uhEulerE 0 3 0 0 E₀ θ 2) atTop (𝓝 0) := by
  dsimp only
  set E₀ : ℝ → ℝ := fun ρ ↦ ρ - Real.arctan ρ
  have hK : uhK 0 3 < 0 := by rw [uhK_zero_left]; norm_num
  have hcdE₀ : ContDiff ℝ ⊤ E₀ := contDiff_id.sub Real.contDiff_arctan
  set r₁ : ℝ := (-3 + Real.sqrt 5) / 2; set r₂ : ℝ := (-3 - Real.sqrt 5) / 2
  set c : ℝ → ℝ := fun θ ↦ ((-r₂) * Real.exp (r₁ * θ) - (-r₁) * Real.exp (r₂ * θ)) / Real.sqrt 5
  set c' : ℝ → ℝ := fun θ ↦ (Real.exp (r₂ * θ) - Real.exp (r₁ * θ)) / Real.sqrt 5
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hr1_neg : r₁ < 0 := by
    have hlt : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [r₁]; linarith
  have hr2_lt : r₂ < r₁ := by dsimp only [r₁, r₂]; linarith
  have hr12 : r₁ * r₂ = 1 := by dsimp only [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hsq5
  have hc0 : c 0 = 1 := by
    dsimp only [c, r₁, r₂]; simp only [mul_zero, Real.exp_zero, mul_one]; field_simp; ring
  have hc_d : ∀ θ, HasDerivAt c (c' θ) θ := fun θ ↦ by
    refine (((((hasDerivAt_exp_mul r₁ θ).const_mul (-r₂)).fun_sub
      ((hasDerivAt_exp_mul r₂ θ).const_mul (-r₁))).div_const (Real.sqrt 5))).congr_deriv ?_
    dsimp only [c']
    linear_combination ((Real.exp (r₂ * θ) - Real.exp (r₁ * θ)) / Real.sqrt 5) * hr12
  have hc'_d : ∀ θ, HasDerivAt c' (-c θ - 0 * 0 - 3 * c' θ) θ := fun θ ↦ by
    refine (((hasDerivAt_exp_mul r₂ θ).fun_sub (hasDerivAt_exp_mul r₁ θ)).div_const
      (Real.sqrt 5)).congr_deriv ?_
    dsimp only [c, c']
    have hrsum : r₁ + r₂ = -3 := by dsimp only [r₁, r₂]; ring
    field_simp [h5pos.ne']; linear_combination (Real.exp (r₁ * θ) - Real.exp (r₂ * θ)) * hrsum
  have hchar1 : ∀ θ, uhCharState 0 3 0 0 1 θ = (c' θ, 0, c θ) := fun θ ↦
    (eq_uhCharState_of_hasDerivWithinAt ordConnected_univ (mem_univ 0) (by simp [c']) rfl hc0
      (fun τ _ ↦ (hc'_d τ).hasDerivWithinAt)
      (fun τ _ ↦ by simpa using hasDerivWithinAt_const τ univ (0 : ℝ))
      (fun τ _ ↦ (hc_d τ).hasDerivWithinAt) (mem_univ θ)).symm
  have hc_pos : ∀ θ ≥ 0, 0 < c θ := fun θ hθ ↦ by
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr2_lt.le hθ)
    exact div_pos (by nlinarith [Real.exp_pos (r₁ * θ), Real.exp_pos (r₂ * θ)]) h5pos
  have hc_le_one : ∀ θ ≥ 0, c θ ≤ 1 := fun θ hθ ↦ by
    have hanti : AntitoneOn c (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun τ _ ↦ (hc_d τ).continuousAt.continuousWithinAt)
        (fun τ _ ↦ (hc_d τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ by
          rw [(hc_d τ).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hr2_lt.le (interior_subset hτ : (0 : ℝ) ≤ τ)))) h5pos.le
    simpa [hc0] using hanti (mem_Ici.mpr le_rfl) hθ hθ
  have hQ_pos : ∀ θ > 0, ∀ ρ₀, uhQ 0 3 0 0 (deriv E₀ ρ₀) θ ≠ 0 := fun θ hθ ρ₀ ↦ by
    have hd : deriv E₀ ρ₀ = 1 - 1 / (1 + ρ₀ ^ 2) := by
      simpa only [E₀, id_eq] using ((hasDerivAt_id ρ₀).fun_sub (Real.hasDerivAt_arctan ρ₀)).deriv
    have hs0 : deriv E₀ ρ₀ < 1 := by
      rw [hd]; linarith [div_pos (one_pos (α := ℝ)) (by positivity : 0 < 1 + ρ₀ ^ 2)]
    have hs0_nn : 0 ≤ deriv E₀ ρ₀ := by
      rw [hd]
      have h1le : 1 / (1 + ρ₀ ^ 2) ≤ 1 :=
        (div_le_one (by positivity : 0 < 1 + ρ₀ ^ 2)).mpr (by linarith [sq_nonneg ρ₀])
      linarith
    have hsm := uhCharState_smul 0 3 (deriv E₀ ρ₀) 0 0 1 θ
    simp only [mul_zero, mul_one] at hsm
    rw [uhQ_eq_one_add_charState_sub, hsm, hchar1 θ]
    have hc1 := hc_le_one θ hθ.le; have hcp := hc_pos θ hθ.le
    exact ne_of_gt (by dsimp only; nlinarith)
  have hcharMap_eq : ∀ θ ρ₀,
      uhCharMap 0 3 0 0 E₀ θ ρ₀ = c θ * ρ₀ + (1 - c θ) * Real.arctan ρ₀ := fun θ ρ₀ ↦ by
    have hsm := uhCharState_smul 0 3 (E₀ ρ₀) 0 0 1 θ; simp only [mul_zero, mul_one] at hsm
    rw [uhCharMap_def]; simp only [Pi.zero_apply, hsm, hchar1 θ]; dsimp only [E₀]; ring
  have harc_bd : ∀ θ ≥ 0, ∀ x, |(1 - c θ) * Real.arctan x| ≤ Real.pi / 2 := fun θ hθ x ↦ by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hc_le_one θ hθ))]
    have ha : |Real.arctan x| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
    have h1 : (1 - c θ) * |Real.arctan x| ≤ (1 - c θ) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (hc_le_one θ hθ))
    have h2 : (1 - c θ) * (Real.pi / 2) ≤ 1 * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hc_pos θ hθ]) (by positivity [Real.pi_pos])
    linarith
  have hsurj : ∀ θ ≥ 0, Function.Surjective (uhCharMap 0 3 0 0 E₀ θ) := fun θ hθ y ↦ by
    have hcp := hc_pos θ hθ
    let M : ℝ := (|y| + 4) / c θ
    have hcont : Continuous (uhCharMap 0 3 0 0 E₀ θ) := by rw [funext (hcharMap_eq θ)]; fun_prop
    have hy1 : uhCharMap 0 3 0 0 E₀ θ (-M) ≤ y := by
      rw [hcharMap_eq, show c θ * (-M) = -(|y| + 4) by dsimp only [M]; field_simp [hcp.ne']]
      linarith [(abs_le.mp (harc_bd θ hθ (-M))).2, neg_le_abs y, Real.pi_lt_four]
    have hy2 : y ≤ uhCharMap 0 3 0 0 E₀ θ M := by
      rw [hcharMap_eq, show c θ * M = |y| + 4 by dsimp only [M]; field_simp [hcp.ne']]
      linarith [(abs_le.mp (harc_bd θ hθ M)).1, le_abs_self y, Real.pi_lt_four]
    have hM0 : 0 ≤ M := div_nonneg (by positivity) hcp.le
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hy1, hy2⟩
    exact ⟨x, hx⟩
  have hsol : IsUpperHybridSol 0 3 0 0 E₀
      (uhEulerV₁ 0 3 0 0 E₀) (uhEulerV₂ 0 3 0 0 E₀) (uhEulerE 0 3 0 0 E₀) :=
    isUpperHybridSol_uhEuler_of_uhQ_ne_zero_of_surj (n := ⊤) le_top contDiff_const contDiff_const
      hcdE₀ (fun θ hθ ρ₀ ↦ by simpa only [Pi.zero_def, deriv_const'] using hQ_pos θ hθ ρ₀) hsurj
  have heval_eq : ∀ θ ≥ 0,
      uhEulerE 0 3 0 0 E₀ θ 2 = 2 - Real.arctan (uhCharInv 0 3 0 0 E₀ θ 2) := fun θ hθ ↦ by
    set ρ₀ := uhCharInv 0 3 0 0 E₀ θ 2
    have hmap := uhCharMap_uhCharInv (hsurj θ hθ) 2
    rw [hcharMap_eq] at hmap
    have hsm := uhCharState_smul 0 3 (E₀ ρ₀) 0 0 1 θ; simp only [mul_zero, mul_one] at hsm
    rw [uhEulerE_def]
    change (uhCharState 0 3 0 0 (E₀ ρ₀) θ).2.2 = 2 - Real.arctan ρ₀
    rw [hsm, hchar1 θ]
    dsimp only [E₀] at hmap ⊢; linarith
  have hgt : ∀ θ ≥ 0, 2 - Real.pi / 2 < uhEulerE 0 3 0 0 E₀ θ 2 := fun θ hθ ↦ by
    rw [heval_eq θ hθ]; linarith [Real.arctan_lt_pi_div_two (uhCharInv 0 3 0 0 E₀ θ 2)]
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    have he1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr1_neg tendsto_id)
    have he2 := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (hr2_lt.trans hr1_neg) tendsto_id)
    have hc_eq : c = fun θ ↦ (-(r₂ * Real.exp (r₁ * θ)) + r₁ * Real.exp (r₂ * θ)) / Real.sqrt 5 :=
      funext fun θ ↦ by dsimp only [c]; ring
    rw [hc_eq]
    simpa using (((tendsto_const_nhds (x := r₂).mul he1).neg.add
      (tendsto_const_nhds (x := r₁).mul he2)).div_const (Real.sqrt 5))
  have hinv_top : Tendsto (fun θ ↦ uhCharInv 0 3 0 0 E₀ θ 2) atTop atTop := by
    have hinv_ge : ∀ᶠ θ in atTop, (2 - Real.pi / 2) / c θ ≤ uhCharInv 0 3 0 0 E₀ θ 2 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
      have hmap : c θ * uhCharInv 0 3 0 0 E₀ θ 2 +
          (1 - c θ) * Real.arctan (uhCharInv 0 3 0 0 E₀ θ 2) = 2 := by
        rw [← hcharMap_eq]; exact uhCharMap_uhCharInv (hsurj θ hθ) 2
      have hbd := (abs_le.mp (harc_bd θ hθ (uhCharInv 0 3 0 0 E₀ θ 2))).2
      exact (div_le_iff₀' (hc_pos θ hθ)).mpr (by linarith)
    have hc_nhdsGT : Tendsto c atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc_tend
        (eventually_ge_atTop (0 : ℝ) |>.mono fun θ hθ ↦ hc_pos θ hθ)
    exact tendsto_atTop_mono' atTop hinv_ge (Filter.Tendsto.pos_mul_atTop
      (by linarith [Real.pi_lt_four]) tendsto_const_nhds (tendsto_inv_nhdsGT_zero.comp hc_nhdsGT))
  have htend_lim : Tendsto (fun θ ↦ uhEulerE 0 3 0 0 E₀ θ 2) atTop (𝓝 (2 - Real.pi / 2)) :=
    (tendsto_const_nhds.sub
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hinv_top)).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun θ hθ ↦ (heval_eq θ hθ).symm)
  exact ⟨hK, hcdE₀, hsol, hgt, htend_lim, fun h0 ↦ by
    have := tendsto_nhds_unique htend_lim h0; linarith [Real.pi_lt_four]⟩

end EulerianStabilization

/-! ### 3. Eventual Monotonicity, Oscillation, and Spectral Dichotomy -/

section MonotonicityAndOscillation

/-- A real-valued trajectory `f : ℝ → ℝ` is eventually monotone if it is monotone or antitone
on `[T, ∞)` for some `T : ℝ`. -/
def IsEventuallyMonotone (f : ℝ → ℝ) : Prop :=
  ∃ T : ℝ, MonotoneOn f (Ici T) ∨ AntitoneOn f (Ici T)

/-- Definitional expansion of `IsEventuallyMonotone`. -/
theorem isEventuallyMonotone_def (f : ℝ → ℝ) :
    IsEventuallyMonotone f = ∃ T : ℝ, MonotoneOn f (Ici T) ∨ AntitoneOn f (Ici T) := by rfl

/-- Characterization of `IsEventuallyMonotone`. -/
@[simp, grind =]
theorem isEventuallyMonotone_iff (f : ℝ → ℝ) :
    IsEventuallyMonotone f ↔ ∃ T : ℝ, MonotoneOn f (Ici T) ∨ AntitoneOn f (Ici T) := Iff.rfl

/-- A real-valued trajectory `f : ℝ → ℝ` oscillates at `+∞` if it takes both strictly negative
and strictly positive values at arbitrarily large times. -/
def OscillatesAtTop (f : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, ∃ θ₁ ≥ T, ∃ θ₂ ≥ T, f θ₁ < 0 ∧ 0 < f θ₂

/-- Definitional expansion of `OscillatesAtTop`. -/
theorem oscillatesAtTop_def (f : ℝ → ℝ) :
    OscillatesAtTop f = ∀ T : ℝ, ∃ θ₁ ≥ T, ∃ θ₂ ≥ T, f θ₁ < 0 ∧ 0 < f θ₂ := by rfl

/-- Characterization of `OscillatesAtTop`. -/
@[simp, grind =]
theorem oscillatesAtTop_iff (f : ℝ → ℝ) :
    OscillatesAtTop f ↔ ∀ T : ℝ, ∃ θ₁ ≥ T, ∃ θ₂ ≥ T, f θ₁ < 0 ∧ 0 < f θ₂ := Iff.rfl

/-- Any function oscillating at `+∞` fails to be eventually monotone. -/
theorem OscillatesAtTop.not_isEventuallyMonotone {f : ℝ → ℝ} (h : OscillatesAtTop f) :
    ¬ IsEventuallyMonotone f := by
  rintro ⟨T, hmono | hanti⟩
  · obtain ⟨_, _, θ₂, hθ₂, _, hf2⟩ := h T
    obtain ⟨θ₃, hθ₃, _, _, hf3, _⟩ := h θ₂
    exact absurd (hmono hθ₂ (hθ₂.trans hθ₃) hθ₃) (by linarith)
  · obtain ⟨θ₁, hθ₁, _, _, hf1, _⟩ := h T
    obtain ⟨_, _, θ₂, hθ₂, _, hf2⟩ := h θ₁
    exact absurd (hanti hθ₁ (hθ₁.trans hθ₂) hθ₂) (by linarith)

private lemma eventually_sign_of_deriv_sub_mul_pos {g g' : ℝ → ℝ} {r T₀ : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hpos : ∀ t ≥ T₀, 0 < g' t - r * g t) :
    ∃ T₁ ≥ T₀, (∀ t ≥ T₁, 0 < g t) ∨ (∀ t ≥ T₁, g t < 0) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * g t
  have hh_d : ∀ t, HasDerivAt h (Real.exp (-r * t) * (g' t - r * g t)) t := fun t ↦
    ((hasDerivAt_exp_mul (-r) t).mul (hg t)).congr_deriv (by ring)
  have hstrict : StrictMonoOn h (Ici T₀) :=
    strictMonoOn_of_deriv_pos (convex_Ici T₀) (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [(hh_d t).deriv]
        exact mul_pos (Real.exp_pos _) (hpos t (interior_subset ht))
  by_cases hneg : ∀ t ≥ T₀, h t < 0
  · refine ⟨T₀, le_rfl, Or.inr fun t ht ↦ ?_⟩
    rw [show g t = Real.exp (r * t) * h t by dsimp only [h]; rw [← mul_assoc, ← Real.exp_add]; simp]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hneg t ht)
  · push Not at hneg
    obtain ⟨T', hT'0, hT'nn⟩ := hneg
    refine ⟨T' + 1, by linarith, Or.inl fun t ht ↦ ?_⟩
    have hlt := hstrict (mem_Ici.mpr hT'0) (mem_Ici.mpr (by linarith)) (by linarith)
    rw [show g t = Real.exp (r * t) * h t by dsimp only [h]; rw [← mul_assoc, ← Real.exp_add]; simp]
    exact mul_pos (Real.exp_pos _) (lt_of_le_of_lt hT'nn hlt)

private lemma eventually_sign_of_deriv_sub_mul {g g' : ℝ → ℝ} {r T₀ : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hsign : (∀ t ≥ T₀, g' t - r * g t = 0) ∨
      (∀ t ≥ T₀, 0 < g' t - r * g t) ∨ (∀ t ≥ T₀, g' t - r * g t < 0)) :
    ∃ T₁ ≥ T₀, (∀ t ≥ T₁, g t = 0) ∨ (∀ t ≥ T₁, 0 < g t) ∨ (∀ t ≥ T₁, g t < 0) := by
  rcases hsign with heq0 | hpos | hneg
  · let h : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * g t
    have hh_d : ∀ t, HasDerivAt h (Real.exp (-r * t) * (g' t - r * g t)) t := fun t ↦
      ((hasDerivAt_exp_mul (-r) t).mul (hg t)).congr_deriv (by ring)
    have hmono : MonotoneOn h (Ici T₀) := monotoneOn_of_deriv_nonneg (convex_Ici T₀)
      (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh_d t).deriv, heq0 t (interior_subset ht), mul_zero]
    have hanti : AntitoneOn h (Ici T₀) := antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh_d t).deriv, heq0 t (interior_subset ht), mul_zero]
    have hgt : ∀ t ≥ T₀, g t = Real.exp (r * t) * h T₀ := fun t ht ↦ by
      rw [← le_antisymm (hanti (mem_Ici.mpr le_rfl) ht ht) (hmono (mem_Ici.mpr le_rfl) ht ht)]
      dsimp only [h]; rw [← mul_assoc, ← Real.exp_add]; simp
    rcases lt_trichotomy (h T₀) 0 with hlt | hz | hgt0
    · exact ⟨T₀, le_rfl, Or.inr (Or.inr fun t ht ↦
        by rw [hgt t ht]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) hlt)⟩
    · exact ⟨T₀, le_rfl, Or.inl fun t ht ↦ by rw [hgt t ht, hz, mul_zero]⟩
    · exact ⟨T₀, le_rfl, Or.inr (Or.inl fun t ht ↦
        by rw [hgt t ht]; exact mul_pos (Real.exp_pos _) hgt0)⟩
  · obtain ⟨T₁, hT₁, h1 | h2⟩ := eventually_sign_of_deriv_sub_mul_pos hg hpos
    · exact ⟨T₁, hT₁, Or.inr (Or.inl h1)⟩
    · exact ⟨T₁, hT₁, Or.inr (Or.inr h2)⟩
  · obtain ⟨T₁, hT₁, h1 | h2⟩ := eventually_sign_of_deriv_sub_mul_pos (r := r)
        (g := fun t ↦ -g t) (g' := fun t ↦ -g' t) (fun t ↦ (hg t).neg)
        (fun t ht ↦ by linarith [hneg t ht])
    · exact ⟨T₁, hT₁, Or.inr (Or.inr fun t ht ↦ by linarith [h1 t ht])⟩
    · exact ⟨T₁, hT₁, Or.inr (Or.inl fun t ht ↦ by linarith [h2 t ht])⟩

private lemma uhCharState_cubic_ode (B₀ ν v₁₀ v₂₀ e₀ : ℝ) :
    let v₁ : ℝ → ℝ := fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1
    let v₂ : ℝ → ℝ := fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1
    let e : ℝ → ℝ := fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2
    let e₂ : ℝ → ℝ := fun θ ↦ -e θ - B₀ * v₂ θ - ν * v₁ θ
    let e₃ : ℝ → ℝ := fun θ ↦ -2 * ν * e₂ θ - (1 + B₀ ^ 2 + ν ^ 2) * v₁ θ - ν * e θ
    let e₄ : ℝ → ℝ := fun θ ↦ -2 * ν * e₃ θ - (1 + B₀ ^ 2 + ν ^ 2) * e₂ θ - ν * v₁ θ
    let w₁ : ℝ → ℝ := fun θ ↦ B₀ * v₁ θ - ν * v₂ θ
    let w₂ : ℝ → ℝ := fun θ ↦ B₀ * e₂ θ - ν * w₁ θ
    let w₃ : ℝ → ℝ := fun θ ↦ B₀ * e₃ θ - ν * w₂ θ
    ((∀ θ, HasDerivAt e (v₁ θ) θ) ∧ (∀ θ, HasDerivAt v₁ (e₂ θ) θ) ∧
      (∀ θ, HasDerivAt e₂ (e₃ θ) θ) ∧ (∀ θ, HasDerivAt e₃ (e₄ θ) θ) ∧
      (∀ θ, e₃ θ + 2 * ν * e₂ θ + (1 + B₀ ^ 2 + ν ^ 2) * v₁ θ + ν * e θ = 0) ∧
      (∀ θ, e₄ θ + 2 * ν * e₃ θ + (1 + B₀ ^ 2 + ν ^ 2) * e₂ θ + ν * v₁ θ = 0)) ∧
    ((∀ θ, HasDerivAt v₂ (w₁ θ) θ) ∧ (∀ θ, HasDerivAt w₁ (w₂ θ) θ) ∧
      (∀ θ, HasDerivAt w₂ (w₃ θ) θ) ∧
      (∀ θ, w₃ θ + 2 * ν * w₂ θ + (1 + B₀ ^ 2 + ν ^ 2) * w₁ θ + ν * v₂ θ = 0)) := by
  dsimp only
  set v₁ : ℝ → ℝ := fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1
  set v₂ : ℝ → ℝ := fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1
  set e : ℝ → ℝ := fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2
  set e₂ : ℝ → ℝ := fun θ ↦ -e θ - B₀ * v₂ θ - ν * v₁ θ
  set e₃ : ℝ → ℝ := fun θ ↦ -2 * ν * e₂ θ - (1 + B₀ ^ 2 + ν ^ 2) * v₁ θ - ν * e θ
  set e₄ : ℝ → ℝ := fun θ ↦ -2 * ν * e₃ θ - (1 + B₀ ^ 2 + ν ^ 2) * e₂ θ - ν * v₁ θ
  set w₁ : ℝ → ℝ := fun θ ↦ B₀ * v₁ θ - ν * v₂ θ
  set w₂ : ℝ → ℝ := fun θ ↦ B₀ * e₂ θ - ν * w₁ θ
  set w₃ : ℝ → ℝ := fun θ ↦ B₀ * e₃ θ - ν * w₂ θ
  have hv₁_d : ∀ θ, HasDerivAt v₁ (e₂ θ) θ := fun θ ↦ (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1
  have hv₂_d : ∀ θ, HasDerivAt v₂ (w₁ θ) θ := fun θ ↦ (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1
  have he_d : ∀ θ, HasDerivAt e (v₁ θ) θ := fun θ ↦ (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2
  have he2_d : ∀ θ, HasDerivAt e₂ (e₃ θ) θ := fun θ ↦
    (((he_d θ).neg.sub ((hv₂_d θ).const_mul B₀)).sub ((hv₁_d θ).const_mul ν)).congr_deriv
      (by dsimp only [e₃, e₂, w₁]; ring)
  have he3_d : ∀ θ, HasDerivAt e₃ (e₄ θ) θ := fun θ ↦
    (((he2_d θ).const_mul (-2 * ν)).sub
      ((hv₁_d θ).const_mul (1 + B₀ ^ 2 + ν ^ 2))).sub ((he_d θ).const_mul ν)
  have hw1_d : ∀ θ, HasDerivAt w₁ (w₂ θ) θ := fun θ ↦
    ((hv₁_d θ).const_mul B₀).sub ((hv₂_d θ).const_mul ν)
  have hw2_d : ∀ θ, HasDerivAt w₂ (w₃ θ) θ := fun θ ↦
    ((he2_d θ).const_mul B₀).sub ((hw1_d θ).const_mul ν)
  refine ⟨⟨he_d, hv₁_d, he2_d, he3_d, fun θ ↦ by ring,
    fun θ ↦ by ring⟩,
    ⟨hv₂_d, hw1_d, hw2_d, fun θ ↦ by ring⟩⟩

private lemma uhCharState_deriv_eq (B₀ ν v₁₀ v₂₀ e₀ θ : ℝ) :
    let v₁' := -(e₀) - B₀ * v₂₀ - ν * v₁₀
    let v₂' := B₀ * v₁₀ - ν * v₂₀
    let e' := v₁₀
    (-(uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2 - B₀ * (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1 -
      ν * (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1) = (uhCharState B₀ ν v₁' v₂' e' θ).1 ∧
    (B₀ * (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1 -
      ν * (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1) = (uhCharState B₀ ν v₁' v₂' e' θ).2.1 ∧
    (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1 = (uhCharState B₀ ν v₁' v₂' e' θ).2.2 := by
  dsimp only
  set a₁ : ℝ → ℝ := fun τ ↦ -(uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.2 -
    B₀ * (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1 - ν * (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1
  set a₂ : ℝ → ℝ := fun τ ↦ B₀ * (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1 -
    ν * (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1
  set a₃ : ℝ → ℝ := fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1
  have hd₁ : ∀ τ, HasDerivWithinAt a₁ (-a₃ τ - B₀ * a₂ τ - ν * a₁ τ) univ τ := fun τ ↦ by
    have h := hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ τ
    exact ((h.2.2.neg.sub (h.2.1.const_mul B₀)).sub (h.1.const_mul ν)).hasDerivWithinAt
  have hd₂ : ∀ τ, HasDerivWithinAt a₂ (B₀ * a₁ τ - ν * a₂ τ) univ τ := fun τ ↦ by
    have h := hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ τ
    exact (((h.1.const_mul B₀).sub (h.2.1.const_mul ν)).hasDerivWithinAt)
  have heq := eq_uhCharState_of_hasDerivWithinAt (B₀ := B₀) (ν := ν)
    (v₁₀ := -e₀ - B₀ * v₂₀ - ν * v₁₀) (v₂₀ := B₀ * v₁₀ - ν * v₂₀) (e₀ := v₁₀)
    ordConnected_univ (mem_univ 0) (by simp [a₁]) (by simp [a₂]) (by simp [a₃])
    (fun τ _ ↦ hd₁ τ) (fun τ _ ↦ hd₂ τ)
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1.hasDerivWithinAt) (mem_univ θ)
  exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq, congrArg (fun p ↦ p.2.2) heq⟩

private lemma uhCubicPoly_vieta_of_uhK_nonpos {B₀ ν : ℝ} (hK : uhK B₀ ν ≤ 0) :
    let r₁ := uhRealRoot B₀ ν
    let r₂ := (uhComplexPlus B₀ ν).re
    let r₃ := (uhComplexMinus B₀ ν).re
    r₁ + r₂ + r₃ = -(2 * ν) ∧
      r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 1 + B₀ ^ 2 + ν ^ 2 ∧ r₁ * r₂ * r₃ = -ν := by
  dsimp only
  set r₁ := uhRealRoot B₀ ν; set r₂ := (uhComplexPlus B₀ ν).re; set r₃ := (uhComplexMinus B₀ ν).re
  have him := (uhK_nonpos_iff_forall_im_eq_zero B₀ ν).mp hK
  have h2 : (r₂ : ℂ) = uhComplexPlus B₀ ν :=
    Complex.ext rfl (him _ (aeval_uhCubicPoly_uhComplexPlus B₀ ν)).symm
  have h3 : (r₃ : ℂ) = uhComplexMinus B₀ ν :=
    Complex.ext rfl (him _ (aeval_uhCubicPoly_uhComplexMinus B₀ ν)).symm
  have hmap : Polynomial.map (algebraMap ℝ ℂ) (uhCubicPoly B₀ ν) =
      Polynomial.map (algebraMap ℝ ℂ) ((X - C r₁) * (X - C r₂) * (X - C r₃)) := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap, h2, h3]
    exact uhCubicPoly_map_eq B₀ ν
  have hpoly : uhCubicPoly B₀ ν =
      X ^ 3 + C (-(r₁ + r₂ + r₃)) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X +
        C (-(r₁ * r₂ * r₃)) := by
    rw [Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hmap]
    simp only [map_add, map_mul, map_neg]; ring
  have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hpoly
  have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hpoly
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hpoly
  simp only [uhCubicPoly_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma isEventuallyMonotone_of_cubic_ode {B₀ ν : ℝ} (hK : uhK B₀ ν ≤ 0)
    {f f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hd0 : ∀ θ, HasDerivAt f (f₁ θ) θ) (hd1 : ∀ θ, HasDerivAt f₁ (f₂ θ) θ)
    (hd2 : ∀ θ, HasDerivAt f₂ (f₃ θ) θ) (hd3 : ∀ θ, HasDerivAt f₃ (f₄ θ) θ)
    (hode : ∀ θ, f₄ θ + 2 * ν * f₃ θ + (1 + B₀ ^ 2 + ν ^ 2) * f₂ θ + ν * f₁ θ = 0) :
    IsEventuallyMonotone f := by
  obtain ⟨hv1, hv2, hv3⟩ := uhCubicPoly_vieta_of_uhK_nonpos hK
  set r₁ := uhRealRoot B₀ ν; set r₂ := (uhComplexPlus B₀ ν).re; set r₃ := (uhComplexMinus B₀ ν).re
  set h₂ : ℝ → ℝ := fun θ ↦ f₂ θ - r₃ * f₁ θ
  set h₁ : ℝ → ℝ := fun θ ↦ f₃ θ - (r₂ + r₃) * f₂ θ + (r₂ * r₃) * f₁ θ
  have hh2_d : ∀ θ, HasDerivAt h₂ (f₃ θ - r₃ * f₂ θ) θ := fun θ ↦
    (hd2 θ).sub ((hd1 θ).const_mul r₃)
  have hh1_d : ∀ θ, HasDerivAt h₁ (f₄ θ - (r₂ + r₃) * f₃ θ + (r₂ * r₃) * f₂ θ) θ := fun θ ↦
    ((hd3 θ).sub ((hd2 θ).const_mul (r₂ + r₃))).add ((hd1 θ).const_mul (r₂ * r₃))
  have h1_zero : ∀ θ ≥ (0 : ℝ),
      (f₄ θ - (r₂ + r₃) * f₃ θ + (r₂ * r₃) * f₂ θ) - r₁ * h₁ θ = 0 := fun θ _ ↦ by
    have ha : 2 * ν = -(r₁ + r₂ + r₃) := by linarith [hv1]
    have hb : 1 + B₀ ^ 2 + ν ^ 2 = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := hv2.symm
    have hc : ν = -(r₁ * r₂ * r₃) := by linarith [hv3]
    have hode' := hode θ; rw [ha, hb, hc] at hode'
    dsimp only [h₁]; linear_combination hode'
  obtain ⟨T₁, _, hsign1⟩ := eventually_sign_of_deriv_sub_mul hh1_d (Or.inl h1_zero)
  have hsign1' : (∀ θ ≥ T₁, (f₃ θ - r₃ * f₂ θ) - r₂ * h₂ θ = 0) ∨
      (∀ θ ≥ T₁, 0 < (f₃ θ - r₃ * f₂ θ) - r₂ * h₂ θ) ∨
      (∀ θ ≥ T₁, (f₃ θ - r₃ * f₂ θ) - r₂ * h₂ θ < 0) := by
    have heq : ∀ θ, (f₃ θ - r₃ * f₂ θ) - r₂ * h₂ θ = h₁ θ := fun θ ↦ by dsimp only [h₂, h₁]; ring
    simpa only [heq] using hsign1
  obtain ⟨T₂, _, hsign2⟩ := eventually_sign_of_deriv_sub_mul hh2_d hsign1'
  obtain ⟨T₃, _, hsign3⟩ := eventually_sign_of_deriv_sub_mul hd1 hsign2
  refine ⟨T₃, ?_⟩
  rcases hsign3 with hz | hpos | hneg
  · exact Or.inl (monotoneOn_of_deriv_nonneg (convex_Ici T₃)
      (fun θ _ ↦ (hd0 θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hd0 θ).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ by rw [(hd0 θ).deriv, hz θ (interior_subset hθ)])
  · exact Or.inl (monotoneOn_of_deriv_nonneg (convex_Ici T₃)
      (fun θ _ ↦ (hd0 θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hd0 θ).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ by rw [(hd0 θ).deriv]; exact (hpos θ (interior_subset hθ)).le)
  · exact Or.inr (antitoneOn_of_deriv_nonpos (convex_Ici T₃)
      (fun θ _ ↦ (hd0 θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hd0 θ).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ by rw [(hd0 θ).deriv]; exact (hneg θ (interior_subset hθ)).le)

/-- When `uhK B₀ ν ≤ 0`, all three components of every characteristic trajectory
`uhCharState B₀ ν v₁₀ v₂₀ e₀` are eventually monotone as `θ → +∞`. -/
theorem isEventuallyMonotone_uhCharState_of_uhK_nonpos {B₀ ν : ℝ} (hK : uhK B₀ ν ≤ 0)
    (v₁₀ v₂₀ e₀ : ℝ) :
    IsEventuallyMonotone (fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1) ∧
      IsEventuallyMonotone (fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1) ∧
      IsEventuallyMonotone (fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2) := by
  let v₁' := -e₀ - B₀ * v₂₀ - ν * v₁₀; let v₂' := B₀ * v₁₀ - ν * v₂₀; let e' := v₁₀
  obtain ⟨⟨he0, hv1, he2, he3, hode_e, hode_v1⟩, ⟨hw0, hw1, hw2, hode_v2⟩⟩ :=
    uhCharState_cubic_ode B₀ ν v₁' v₂' e'
  have hc1 : ∀ θ, HasDerivAt (fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1)
      ((uhCharState B₀ ν v₁' v₂' e' θ).1) θ := fun θ ↦ by
    rw [← (uhCharState_deriv_eq B₀ ν v₁₀ v₂₀ e₀ θ).1]
    exact (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1
  have hc2 : ∀ θ, HasDerivAt (fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1)
      ((uhCharState B₀ ν v₁' v₂' e' θ).2.1) θ := fun θ ↦ by
    rw [← (uhCharState_deriv_eq B₀ ν v₁₀ v₂₀ e₀ θ).2.1]
    exact (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1
  have hc3 : ∀ θ, HasDerivAt (fun τ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.2)
      ((uhCharState B₀ ν v₁' v₂' e' θ).2.2) θ := fun θ ↦ by
    rw [← (uhCharState_deriv_eq B₀ ν v₁₀ v₂₀ e₀ θ).2.2]
    exact (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2
  exact ⟨isEventuallyMonotone_of_cubic_ode hK hc1 hv1 he2 he3 hode_v1,
    isEventuallyMonotone_of_cubic_ode hK hc2 hw0 hw1 hw2 hode_v2,
    isEventuallyMonotone_of_cubic_ode hK hc3 he0 hv1 he2 hode_e⟩

/-- When `uhK B₀ ν ≤ 0`, the Radon Jacobian factor `uhQ B₀ ν q₁₀ q₂₀ s₀` is eventually monotone
as `θ → +∞`. -/
theorem isEventuallyMonotone_uhQ_of_uhK_nonpos {B₀ ν : ℝ} (hK : uhK B₀ ν ≤ 0)
    (q₁₀ q₂₀ s₀ : ℝ) : IsEventuallyMonotone (uhQ B₀ ν q₁₀ q₂₀ s₀) := by
  obtain ⟨_, _, T, hmono | hanti⟩ := isEventuallyMonotone_uhCharState_of_uhK_nonpos hK q₁₀ q₂₀ s₀
  · exact ⟨T, Or.inl fun a ha b hb hab ↦ by
      rw [uhQ_eq_one_add_charState_sub, uhQ_eq_one_add_charState_sub]; linarith [hmono ha hb hab]⟩
  · exact ⟨T, Or.inr fun a ha b hb hab ↦ by
      rw [uhQ_eq_one_add_charState_sub, uhQ_eq_one_add_charState_sub]; linarith [hanti ha hb hab]⟩

private lemma oscillatesAtTop_exp_sin {ε α β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    OscillatesAtTop (fun θ ↦ ε * Real.exp (α * θ) * Real.sin (β * θ)) := fun T ↦ by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (T * β / (2 * Real.pi)))
  have hTβ : T * β < 2 * (n : ℝ) * Real.pi := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp ((le_max_right _ _).trans_lt hn)
    linarith
  let θ₂ : ℝ := (2 * (n : ℝ) * Real.pi + Real.pi / 2) / β
  let θ₁ : ℝ := (2 * (n : ℝ) * Real.pi + 3 * Real.pi / 2) / β
  have hsin2 : Real.sin (β * θ₂) = 1 := by
    rw [show β * θ₂ = Real.pi / 2 + n * (2 * Real.pi) by dsimp only [θ₂]; field_simp [hβ.ne']; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin1 : Real.sin (β * θ₁) = -1 := by
    rw [show β * θ₁ = (Real.pi / 2 + Real.pi) + n * (2 * Real.pi) by
        dsimp only [θ₁]; field_simp [hβ.ne']; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨θ₁, (le_div_iff₀ hβ).mpr (by linarith [Real.pi_pos]),
    θ₂, (le_div_iff₀ hβ).mpr (by linarith [Real.pi_pos]), ?_, ?_⟩
  · dsimp only; rw [hsin1]; nlinarith [Real.exp_pos (α * θ₁)]
  · dsimp only; rw [hsin2]; nlinarith [Real.exp_pos (α * θ₂)]

private lemma exists_oscillatory_charState_of_uhK_pos {B₀ ν : ℝ} (hK : 0 < uhK B₀ ν) :
    let α := (uhComplexPlus B₀ ν).re
    let β := (uhComplexPlus B₀ ν).im
    ∃ v₁₀ v₂₀ : ℝ, 0 < β ∧
      ∀ θ, (uhCharState B₀ ν v₁₀ v₂₀ 0 θ).2.2 = Real.exp (α * θ) * Real.sin (β * θ) := by
  dsimp only
  set lam := uhComplexPlus B₀ ν; set α := lam.re; set β := lam.im
  have hβ : 0 < β := im_uhComplexPlus_pos_of_uhK_pos hK
  have hroot : aeval lam (uhCubicPoly B₀ ν) = 0 := aeval_uhCubicPoly_uhComplexPlus B₀ ν
  have hlnu : lam + (ν : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
    exact hβ.ne' him
  set w₀ : ℂ := lam; set w₁ : ℂ := (B₀ : ℂ) * lam / (lam + (ν : ℂ)); set w₂ : ℂ := 1
  have hdiv : ((B₀ : ℂ) * lam / (lam + (ν : ℂ))) * (lam + (ν : ℂ)) = (B₀ : ℂ) * lam :=
    div_mul_cancel₀ _ hlnu
  have hw0 : (-(ν : ℂ)) * w₀ - (B₀ : ℂ) * w₁ - w₂ = lam * w₀ := by
    rw [aeval_uhCubicPoly] at hroot; simp only [Complex.coe_algebraMap] at hroot
    push_cast at hroot
    apply mul_right_cancel₀ hlnu
    dsimp only [w₀, w₁, w₂]
    rw [sub_mul, sub_mul, mul_assoc (B₀ : ℂ), hdiv]
    linear_combination -hroot
  have hw1 : (B₀ : ℂ) * w₀ - (ν : ℂ) * w₁ = lam * w₁ := by
    apply mul_right_cancel₀ hlnu
    dsimp only [w₀, w₁]
    rw [sub_mul, mul_assoc (ν : ℂ), mul_assoc lam, hdiv]
    ring
  set z₀ : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * lam) * w₀
  set z₁ : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * lam) * w₁
  set z₂ : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * lam) * w₂
  have hz_d : ∀ (c : ℂ) (θ : ℝ),
      HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * lam) * c)
        (lam * (Complex.exp ((θ : ℂ) * lam) * c)) θ := fun c θ ↦ by
    have hmul : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * lam) lam θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const lam)
    exact ((hmul.cexp).mul_const c).congr_deriv (by ring)
  have hv₁_d : ∀ θ, HasDerivWithinAt (fun τ ↦ (z₀ τ).im)
      (-(z₂ θ).im - B₀ * (z₁ θ).im - ν * (z₀ θ).im) univ θ := fun θ ↦ by
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hz_d w₀ θ)).hasDerivWithinAt (s := univ)
    refine h.congr_deriv ?_
    have heq : lam * z₀ θ = -(ν : ℂ) * z₀ θ - (B₀ : ℂ) * z₁ θ - z₂ θ := by
      dsimp only [z₀, z₁, z₂]; linear_combination Complex.exp ((θ : ℂ) * lam) * hw0.symm
    change (lam * z₀ θ).im = _; rw [heq]
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
  have hv₂_d : ∀ θ, HasDerivWithinAt (fun τ ↦ (z₁ τ).im)
      (B₀ * (z₀ θ).im - ν * (z₁ θ).im) univ θ := fun θ ↦ by
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hz_d w₁ θ)).hasDerivWithinAt (s := univ)
    refine h.congr_deriv ?_
    have heq : lam * z₁ θ = (B₀ : ℂ) * z₀ θ - (ν : ℂ) * z₁ θ := by
      dsimp only [z₀, z₁]; linear_combination Complex.exp ((θ : ℂ) * lam) * hw1.symm
    change (lam * z₁ θ).im = _; rw [heq]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have he_d : ∀ θ, HasDerivWithinAt (fun τ ↦ (z₂ τ).im) ((z₀ θ).im) univ θ := fun θ ↦ by
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hz_d w₂ θ)).hasDerivWithinAt (s := univ)
    refine h.congr_deriv ?_
    have heq : lam * z₂ θ = z₀ θ := by dsimp only [z₀, z₂, w₀, w₂]; ring
    change (lam * z₂ θ).im = _; rw [heq]
  refine ⟨w₀.im, w₁.im, hβ, fun θ ↦ ?_⟩
  have hst := eq_uhCharState_of_hasDerivWithinAt (B₀ := B₀) (ν := ν)
    (v₁₀ := w₀.im) (v₂₀ := w₁.im) (e₀ := 0) ordConnected_univ (mem_univ 0)
    (by simp [z₀]) (by simp [z₁]) (by simp [z₂, w₂])
    (fun τ _ ↦ hv₁_d τ) (fun τ _ ↦ hv₂_d τ) (fun τ _ ↦ he_d τ) (mem_univ θ)
  rw [← congrArg (fun p ↦ p.2.2) hst]; dsimp only [z₂, w₂]
  rw [mul_one, Complex.exp_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [mul_comm θ α, mul_comm θ β]

/-- When `0 < uhK B₀ ν`, there exist initial data `(v₁₀, v₂₀, e₀)` whose characteristic electric
field oscillates infinitely often as `θ → +∞`. -/
theorem exists_oscillatesAtTop_of_uhK_pos {B₀ ν : ℝ} (hK : 0 < uhK B₀ ν) :
    ∃ v₁₀ v₂₀ e₀ : ℝ, OscillatesAtTop (fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2) := by
  obtain ⟨v₁₀, v₂₀, hβ, heq⟩ := exists_oscillatory_charState_of_uhK_pos hK
  exact ⟨v₁₀, v₂₀, 0, by simpa only [heq, one_mul] using oscillatesAtTop_exp_sin one_pos hβ⟩

/-- When `0 ≤ ν` and `0 < uhK B₀ ν`, there exist bounded `C^∞` initial data and a global `C¹`
upper hybrid solution whose electric field oscillates at `+∞` along the `ρ₀ = 0` characteristic.
-/
theorem exists_oscillatesAtTop_isUpperHybridSol_of_uhK_pos {B₀ ν : ℝ} (hν : 0 ≤ ν)
    (hK : 0 < uhK B₀ ν) :
    ∃ V₁₀ V₂₀ E₀ : ℝ → ℝ, ∃ V₁ V₂ E : ℝ → ℝ → ℝ,
      ContDiff ℝ ⊤ V₁₀ ∧ ContDiff ℝ ⊤ V₂₀ ∧ ContDiff ℝ ⊤ E₀ ∧
      IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E ∧
      OscillatesAtTop (fun θ ↦ E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ 0)) := by
  obtain ⟨v₁₀, v₂₀, hβ, heq⟩ := exists_oscillatory_charState_of_uhK_pos hK
  let ε : ℝ := 1 / (4 * (2 * (|v₁₀| + |v₂₀|) + 1))
  have hε : 0 < ε := by positivity
  let bump : ℝ → ℝ := fun ρ ↦ Real.exp (-ρ ^ 2)
  let V₁₀ : ℝ → ℝ := fun ρ ↦ ε * v₁₀ * bump ρ
  let V₂₀ : ℝ → ℝ := fun ρ ↦ ε * v₂₀ * bump ρ
  let E₀ : ℝ → ℝ := 0
  have hcd_bump : ContDiff ℝ ⊤ bump := ((contDiff_id.pow 2).neg).exp
  have hcdV₁₀ : ContDiff ℝ ⊤ V₁₀ := contDiff_const.mul hcd_bump
  have hcdV₂₀ : ContDiff ℝ ⊤ V₂₀ := contDiff_const.mul hcd_bump
  have hcdE₀ : ContDiff ℝ ⊤ E₀ := contDiff_const
  have hbump_le : ∀ ρ : ℝ, bump ρ ≤ 1 := fun ρ ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ρ))
  have hderiv_bump : ∀ ρ : ℝ, |deriv bump ρ| ≤ 2 := fun ρ ↦ by
    have hd : HasDerivAt bump (-2 * ρ * Real.exp (-ρ ^ 2)) ρ := by
      have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * ρ) ρ :=
        ((hasDerivAt_pow 2 ρ).fun_neg).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      exact (hsq.exp).congr_deriv (by ring)
    rw [hd.deriv, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (Real.exp_pos _)]
    have hρ : |ρ| ≤ ρ ^ 2 + 1 := by
      rcases le_total 0 ρ with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (ρ - 1 / 2)]
      · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (ρ + 1 / 2)]
    have hexp : Real.exp (-ρ ^ 2) * (ρ ^ 2 + 1) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact Real.add_one_le_exp (ρ ^ 2)
    nlinarith [Real.exp_pos (-ρ ^ 2)]
  have hderiv_le : ∀ v : ℝ, |v| ≤ |v₁₀| + |v₂₀| →
      ∀ ρ, |deriv (fun x ↦ ε * v * bump x) ρ| ≤ 1 / 4 := fun v hv ρ ↦ by
    have hd : deriv (fun x ↦ ε * v * bump x) ρ = ε * v * deriv bump ρ :=
      (((hcd_bump.differentiable (by simp) ρ).hasDerivAt.const_mul (ε * v)).deriv)
    rw [hd, abs_mul, abs_mul, abs_of_pos hε]
    have h1 : ε * |v| * |deriv bump ρ| ≤ ε * |v| * 2 :=
      mul_le_mul_of_nonneg_left (hderiv_bump ρ) (by positivity)
    have h2 : ε * |v| * 2 ≤ 1 / 4 := by
      have hden : 0 < 4 * (2 * (|v₁₀| + |v₂₀|) + 1) := by positivity
      dsimp only [ε]; rw [show 1 / (4 * (2 * (|v₁₀| + |v₂₀|) + 1)) * |v| * 2 =
        (2 * |v|) / (4 * (2 * (|v₁₀| + |v₂₀|) + 1)) by ring, div_le_iff₀ hden]
      linarith
    exact h1.trans h2
  have hsol := isUpperHybridSol_of_deriv_le_quarter (B₀ := B₀) hν hcdV₁₀ hcdV₂₀ hcdE₀
    ⟨ε * (|v₁₀| + |v₂₀|), fun ρ ↦ ⟨by
      calc |V₁₀ ρ| = ε * |v₁₀| * bump ρ := by
            dsimp only [V₁₀]; rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (Real.exp_pos _)]
        _ ≤ ε * |v₁₀| * 1 := mul_le_mul_of_nonneg_left (hbump_le ρ) (by positivity)
        _ ≤ ε * (|v₁₀| + |v₂₀|) := by nlinarith [abs_nonneg v₂₀], by
      calc |V₂₀ ρ| = ε * |v₂₀| * bump ρ := by
            dsimp only [V₂₀]; rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (Real.exp_pos _)]
        _ ≤ ε * |v₂₀| * 1 := mul_le_mul_of_nonneg_left (hbump_le ρ) (by positivity)
        _ ≤ ε * (|v₁₀| + |v₂₀|) := by nlinarith [abs_nonneg v₁₀], by
      simp only [E₀, Pi.zero_apply, abs_zero]; positivity⟩⟩
    fun ρ₀ ↦ ⟨hderiv_le v₁₀ (by linarith [abs_nonneg v₂₀]) ρ₀,
      hderiv_le v₂₀ (by linarith [abs_nonneg v₁₀]) ρ₀, by simp [E₀]⟩
  refine ⟨V₁₀, V₂₀, E₀, uhEulerV₁ B₀ ν V₁₀ V₂₀ E₀, uhEulerV₂ B₀ ν V₁₀ V₂₀ E₀,
    uhEulerE B₀ ν V₁₀ V₂₀ E₀, hcdV₁₀, hcdV₂₀, hcdE₀, hsol, fun T ↦ ?_⟩
  obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hs1, hs2⟩ :=
    oscillatesAtTop_exp_sin hε hβ (α := (uhComplexPlus B₀ ν).re) (max T 0)
  have hsol' := (isUpperHybridSol_iff B₀ ν V₁₀ V₂₀ E₀ _ _ _).1 hsol
  have heval : ∀ θ ≥ 0, uhEulerE B₀ ν V₁₀ V₂₀ E₀ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ 0) =
      ε * Real.exp ((uhComplexPlus B₀ ν).re * θ) *
        Real.sin ((uhComplexPlus B₀ ν).im * θ) := fun θ hθ ↦ by
    have hev := congrArg (fun p ↦ p.2.2)
      (hsol'.eval_uhCharMap (convex_Ici 0).ordConnected (mem_Ici.mpr le_rfl) hθ 0)
    have hsm := congrArg (fun p ↦ p.2.2) (uhCharState_smul B₀ ν ε v₁₀ v₂₀ 0 θ)
    simp only [mul_zero] at hsm
    dsimp only at hev; rw [hev, show V₁₀ 0 = ε * v₁₀ by simp [V₁₀, bump],
      show V₂₀ 0 = ε * v₂₀ by simp [V₂₀, bump], show E₀ 0 = 0 from rfl, hsm, heq θ]; ring
  refine ⟨θ₁, (le_max_left T 0).trans hθ₁, θ₂, (le_max_left T 0).trans hθ₂, ?_, ?_⟩
  · dsimp only; rwa [heval θ₁ ((le_max_right T 0).trans hθ₁)]
  · dsimp only; rwa [heval θ₂ ((le_max_right T 0).trans hθ₂)]

/-- Exact spectral dichotomy: `0 < uhK B₀ ν` if and only if some characteristic trajectory
`uhCharState B₀ ν v₁₀ v₂₀ e₀` has an electric field that oscillates at `+∞`. -/
theorem uhK_pos_iff_exists_oscillatesAtTop (B₀ ν : ℝ) :
    0 < uhK B₀ ν ↔
      ∃ v₁₀ v₂₀ e₀ : ℝ, OscillatesAtTop (fun θ ↦ (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2) := by
  refine ⟨exists_oscillatesAtTop_of_uhK_pos, ?_⟩
  rintro ⟨v₁₀, v₂₀, e₀, hosc⟩
  by_contra hle; push Not at hle
  exact hosc.not_isEventuallyMonotone
    (isEventuallyMonotone_uhCharState_of_uhK_nonpos hle v₁₀ v₂₀ e₀).2.2

private lemma isEventuallyMonotone_one_two_of_cubic_ode {r α β : ℝ}
    (hr_neg : r < 0) (har : α < r) (hβ : 0 < β)
    (hfac : r + 2 * α = -4 ∧ 2 * α * r + (α ^ 2 + β ^ 2) = 6 ∧ r * (α ^ 2 + β ^ 2) = -2)
    {f f₁ f₂ f₃ : ℝ → ℝ}
    (hd0 : ∀ θ, HasDerivAt f (f₁ θ) θ) (hd1 : ∀ θ, HasDerivAt f₁ (f₂ θ) θ)
    (hd2 : ∀ θ, HasDerivAt f₂ (f₃ θ) θ)
    (hode : ∀ θ, f₃ θ + 4 * f₂ θ + 6 * f₁ θ + 2 * f θ = 0)
    (hg0 : f₂ 0 - 2 * α * f₁ 0 + (α ^ 2 + β ^ 2) * f 0 ≠ 0) :
    IsEventuallyMonotone f := by
  set g : ℝ → ℝ := fun θ ↦ f₂ θ - 2 * α * f₁ θ + (α ^ 2 + β ^ 2) * f θ
  have hg_d : ∀ θ, HasDerivAt g (r * g θ) θ := fun θ ↦ by
    refine (((hd2 θ).fun_sub ((hd1 θ).const_mul (2 * α))).fun_add
      ((hd0 θ).const_mul (α ^ 2 + β ^ 2))).congr_deriv ?_
    obtain ⟨h1, h2, h3⟩ := hfac
    dsimp only [g]
    linear_combination hode θ - f₂ θ * h1 + f₁ θ * h2 - f θ * h3
  have hgr_d : ∀ θ, HasDerivAt (fun τ ↦ Real.exp (-r * τ) * g τ) 0 θ := fun θ ↦
    ((hasDerivAt_exp_mul (-r) θ).mul (hg_d θ)).congr_deriv (by ring)
  have hg_eq : ∀ θ, g θ = g 0 * Real.exp (r * θ) := fun θ ↦ by
    have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hgr_d τ).differentiableAt)
      (fun τ ↦ (hgr_d τ).deriv) θ 0
    simp only [mul_zero, Real.exp_zero, one_mul] at hc
    calc g θ = Real.exp (r * θ) * (Real.exp (-r * θ) * g θ) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ = g 0 * Real.exp (r * θ) := by rw [hc]; ring
  set cr : ℝ := g 0 / ((r - α) ^ 2 + β ^ 2)
  have hden_pos : 0 < (r - α) ^ 2 + β ^ 2 := by positivity
  have hcr_ne : cr ≠ 0 := div_ne_zero hg0 hden_pos.ne'
  set h : ℝ → ℝ := fun θ ↦ f θ - cr * Real.exp (r * θ)
  set h' : ℝ → ℝ := fun θ ↦ f₁ θ - cr * r * Real.exp (r * θ)
  set h'' : ℝ → ℝ := fun θ ↦ f₂ θ - cr * r ^ 2 * Real.exp (r * θ)
  have hh_d : ∀ θ, HasDerivAt h (h' θ) θ := fun θ ↦
    ((hd0 θ).fun_sub ((hasDerivAt_exp_mul r θ).const_mul cr)).congr_deriv (by dsimp only [h']; ring)
  have hh'_d : ∀ θ, HasDerivAt h' (h'' θ) θ := fun θ ↦
    ((hd1 θ).fun_sub ((hasDerivAt_exp_mul r θ).const_mul (cr * r))).congr_deriv
      (by dsimp only [h'']; ring)
  have hh_ode : ∀ θ, h'' θ - 2 * α * h' θ + (α ^ 2 + β ^ 2) * h θ = 0 := fun θ ↦ by
    have hcr_eq : cr * ((r - α) ^ 2 + β ^ 2) = g 0 := div_mul_cancel₀ _ hden_pos.ne'
    calc h'' θ - 2 * α * h' θ + (α ^ 2 + β ^ 2) * h θ
        = g θ - cr * ((r - α) ^ 2 + β ^ 2) * Real.exp (r * θ) := by dsimp only [h'', h', h, g]; ring
      _ = 0 := by rw [hg_eq θ, hcr_eq]; ring
  set u : ℝ → ℝ := fun θ ↦ Real.exp (-α * θ) * h θ
  set u₁ : ℝ → ℝ := fun θ ↦ Real.exp (-α * θ) * (h' θ - α * h θ)
  have hu_d : ∀ θ, HasDerivAt u (u₁ θ) θ := fun θ ↦
    ((hasDerivAt_exp_mul (-α) θ).mul (hh_d θ)).congr_deriv (by dsimp only [u₁]; ring)
  have hu1_d : ∀ θ, HasDerivAt u₁ (-β ^ 2 * u θ) θ := fun θ ↦
    ((hasDerivAt_exp_mul (-α) θ).mul ((hh'_d θ).fun_sub ((hh_d θ).const_mul α))).congr_deriv
      (by dsimp only [u]; linear_combination Real.exp (-α * θ) * hh_ode θ)
  set E : ℝ → ℝ := fun θ ↦ u₁ θ ^ 2 + β ^ 2 * u θ ^ 2
  have hE_d : ∀ τ, HasDerivAt E 0 τ := fun τ ↦
    (((hu1_d τ).pow 2).fun_add (((hu_d τ).pow 2).const_mul (β ^ 2))).congr_deriv (by ring)
  have hE_const : ∀ θ, E θ = E 0 := fun θ ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hE_d τ).differentiableAt) (fun τ ↦ (hE_d τ).deriv) θ 0
  have hE0_nn : 0 ≤ E 0 := by dsimp only [E]; positivity
  set M : ℝ := Real.sqrt ((2 + 2 * α ^ 2 / β ^ 2) * E 0)
  have hosc_bd : ∀ θ, |h' θ| ≤ Real.exp (α * θ) * M := fun θ ↦ by
    have hE := hE_const θ
    have hu1_sq : u₁ θ ^ 2 ≤ E 0 := by dsimp only [E] at hE; nlinarith [sq_nonneg (β * u θ)]
    have hu_sq : u θ ^ 2 ≤ E 0 / β ^ 2 := by
      have h1 : β ^ 2 * u θ ^ 2 ≤ E 0 := by dsimp only [E] at hE; nlinarith [sq_nonneg (u₁ θ)]
      exact (le_div_iff₀ (sq_pos_of_pos hβ)).mpr (by linarith)
    have hsum_sq : (u₁ θ + α * u θ) ^ 2 ≤ M ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have htri : (u₁ θ + α * u θ) ^ 2 ≤ 2 * u₁ θ ^ 2 + 2 * α ^ 2 * u θ ^ 2 := by
        nlinarith [sq_nonneg (u₁ θ - α * u θ)]
      have h2 := mul_le_mul_of_nonneg_left hu_sq (by positivity : 0 ≤ 2 * α ^ 2)
      linarith [show 2 * u₁ θ ^ 2 + 2 * α ^ 2 * (E 0 / β ^ 2) =
        2 * u₁ θ ^ 2 + 2 * α ^ 2 / β ^ 2 * E 0 by ring]
    have habs : |u₁ θ + α * u θ| ≤ M := by
      rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs]; exact hsum_sq
    have hh'_eq : h' θ = Real.exp (α * θ) * (u₁ θ + α * u θ) := by
      have hexp : Real.exp (α * θ) * Real.exp (-α * θ) = 1 := by rw [← Real.exp_add]; simp
      calc h' θ = (Real.exp (α * θ) * Real.exp (-α * θ)) * h' θ := by rw [hexp, one_mul]
        _ = Real.exp (α * θ) * (u₁ θ + α * u θ) := by dsimp only [u₁, u]; ring
    rw [hh'_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
  have htend_rem : Tendsto (fun θ ↦ Real.exp ((α - r) * θ) * M) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr har) tendsto_id)).mul_const M
  have hcr_r_ne : cr * r ≠ 0 := mul_ne_zero hcr_ne hr_neg.ne
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend_rem.eventually (Iio_mem_nhds (abs_pos.mpr hcr_r_ne)))
  refine ⟨T, ?_⟩
  have hf1_split : ∀ θ, f₁ θ = Real.exp (r * θ) * (cr * r + Real.exp (-r * θ) * h' θ) := fun θ ↦ by
    have hexp : Real.exp (r * θ) * Real.exp (-r * θ) = 1 := by rw [← Real.exp_add]; simp
    have heq : f₁ θ = cr * r * Real.exp (r * θ) + h' θ := by dsimp only [h']; ring
    calc f₁ θ = cr * r * Real.exp (r * θ) + (Real.exp (r * θ) * Real.exp (-r * θ)) * h' θ := by
          rw [hexp, one_mul, heq]
      _ = Real.exp (r * θ) * (cr * r + Real.exp (-r * θ) * h' θ) := by ring
  have hrem_bd : ∀ θ ≥ T, |Real.exp (-r * θ) * h' θ| < |cr * r| := fun θ hθ ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hosc_bd θ) (Real.exp_pos (-r * θ)).le
    rw [← mul_assoc, ← Real.exp_add, show -r * θ + α * θ = (α - r) * θ by ring] at h1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact h1.trans_lt (hT θ hθ)
  rcases lt_or_gt_of_ne hcr_r_ne with hneg | hpos
  · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun θ _ ↦ (hd0 θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hd0 θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_)
    rw [(hd0 θ).deriv, hf1_split θ]
    have h1 := (abs_lt.mp (hrem_bd θ (interior_subset hθ))).2
    rw [abs_of_neg hneg] at h1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun θ _ ↦ (hd0 θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hd0 θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_)
    rw [(hd0 θ).deriv, hf1_split θ]
    have h1 := (abs_lt.mp (hrem_bd θ (interior_subset hθ))).1
    rw [abs_of_pos hpos] at h1
    exact mul_nonneg (Real.exp_pos _).le (by linarith)

/-- Erratum counterexample at `(B₀, ν) = (1, 2)`: although `uhK 1 2 = 11 > 0` (so complex
eigenvalues exist), `Re (uhComplexPlus 1 2) < uhRealRoot 1 2 < 0`, so every component of the
non-eigenvector characteristic trajectory `uhCharState 1 2 0 0 1` is eventually monotone, and a
global `C^∞` standard-pulse solution decays monotonically to `0` along `ρ₀ = 1`. -/
theorem uhK_one_two_monotonic_counterexample :
    uhK 1 2 = 11 ∧ 0 < uhK 1 2 ∧
      -1 < uhRealRoot 1 2 ∧ uhRealRoot 1 2 < 0 ∧
      (uhComplexPlus 1 2).re < uhRealRoot 1 2 ∧
      (¬ ∃ μ : ℝ, uhM₂₂ 1 2 *ᵥ ![0, 0, 1] = μ • ![0, 0, 1]) ∧
      IsEventuallyMonotone (fun θ ↦ (uhCharState 1 2 0 0 1 θ).1) ∧
      IsEventuallyMonotone (fun θ ↦ (uhCharState 1 2 0 0 1 θ).2.1) ∧
      IsEventuallyMonotone (fun θ ↦ (uhCharState 1 2 0 0 1 θ).2.2) ∧
      let E₀ := uhStandardPulse (1 / 8) 1
      let e₁ := fun θ ↦ uhEulerE 1 2 0 0 E₀ θ (uhCharMap 1 2 0 0 E₀ θ 1)
      ContDiff ℝ ⊤ E₀ ∧
        IsUpperHybridSol 1 2 0 0 E₀
          (uhEulerV₁ 1 2 0 0 E₀) (uhEulerV₂ 1 2 0 0 E₀) (uhEulerE 1 2 0 0 E₀) ∧
        e₁ 0 ≠ 0 ∧ Tendsto e₁ atTop (𝓝 0) ∧ IsEventuallyMonotone e₁ := by
  have hK11 : uhK 1 2 = 11 := by rw [uhK_def]; norm_num
  have hKpos : 0 < uhK 1 2 := by linarith
  set r := uhRealRoot 1 2
  have huniq : ∀ x : ℝ, uhCubicEval 1 2 x = 0 → x = r := fun x hx ↦ by
    have ha : aeval (x : ℂ) (uhCubicPoly 1 2) = 0 := by
      rw [aeval_uhCubicPoly]
      simp only [Complex.coe_algebraMap]
      have hx' : ((uhCubicEval 1 2 x : ℝ) : ℂ) = 0 := by exact_mod_cast hx
      rw [uhCubicEval_def] at hx'; push_cast at hx' ⊢; exact hx'
    have hfac := congrArg (Polynomial.eval (x : ℂ)) (uhCubicPoly_map_eq 1 2)
    rw [Polynomial.eval_map_algebraMap] at hfac
    change aeval (x : ℂ) (uhCubicPoly 1 2) = _ at hfac
    rw [ha] at hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      at hfac
    rcases mul_eq_zero.mp hfac.symm with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Complex.ofReal_injective (sub_eq_zero.mp h1)
      · have him := congrArg Complex.im (sub_eq_zero.mp h2)
        simp only [Complex.ofReal_im] at him
        exact absurd him (im_uhComplexPlus_pos_of_uhK_pos hKpos).ne
    · have him := congrArg Complex.im (sub_eq_zero.mp h3)
      rw [uhComplexMinus_eq_star_of_uhK_nonneg hKpos.le] at him
      simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at him
      exact absurd (neg_eq_zero.mp him.symm) (im_uhComplexPlus_pos_of_uhK_pos hKpos).ne'
  have hev_m1 : uhCubicEval 1 2 (-1) = -1 := by rw [uhCubicEval_def]; norm_num
  have hev_0 : uhCubicEval 1 2 0 = 2 := by rw [uhCubicEval_def]; norm_num
  have hr_mem : r ∈ Icc (-1 : ℝ) 0 := by
    have hcont : Continuous (uhCubicEval 1 2) := by
      rw [show uhCubicEval 1 2 =
        fun x ↦ x ^ 3 + 2 * 2 * x ^ 2 + (1 + 1 ^ 2 + 2 ^ 2) * x + 2 from
        funext (uhCubicEval_def 1 2)]
      fun_prop
    obtain ⟨x, hxmem, hx0⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (uhCubicEval 1 2 (-1)) (uhCubicEval 1 2 0) by
        rw [hev_m1, hev_0]; exact ⟨by norm_num, by norm_num⟩)
    rwa [← huniq x hx0]
  have hr_gt : -1 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by
    have hr0 := uhCubicEval_uhRealRoot 1 2; change uhCubicEval 1 2 r = 0 at hr0
    rw [← h, hev_m1] at hr0; norm_num at hr0
  have hr_lt : r < 0 := lt_of_le_of_ne hr_mem.2 fun h ↦ by
    have hr0 := uhCubicEval_uhRealRoot 1 2; change uhCubicEval 1 2 r = 0 at hr0
    rw [h, hev_0] at hr0; norm_num at hr0
  set b := 2 * (2 : ℝ) + r; set c := 1 + (1 : ℝ) ^ 2 + 2 ^ 2 + r * b
  have hbc : b ^ 2 < 4 * c := by
    obtain ⟨hid, _⟩ := uhK_quad_disc_identity 1 2
    have hmul : 0 < (4 * c - b ^ 2) * (3 * (r + 2 * 2 / 3) ^ 2 + uhDepP 1 2) ^ 2 := by
      change 0 < (4 * (1 + 1 ^ 2 + 2 ^ 2 + uhRealRoot 1 2 * (2 * 2 + uhRealRoot 1 2)) -
        (2 * 2 + uhRealRoot 1 2) ^ 2) *
        (3 * (uhRealRoot 1 2 + 2 * 2 / 3) ^ 2 + uhDepP 1 2) ^ 2
      linarith [hKpos, hid]
    exact sub_pos.mp (pos_of_mul_pos_left hmul (sq_nonneg _))
  set α := (uhComplexPlus 1 2).re; set β := (uhComplexPlus 1 2).im
  have hcp := uhComplexPlus_of_lt hbc
  have hα_eq : α = -(4 + r) / 2 := by dsimp only [α]; rw [hcp]; dsimp; ring
  have hβ_pos : 0 < β := im_uhComplexPlus_pos_of_uhK_pos hKpos
  have hα_lt : α < r := by rw [hα_eq]; linarith
  have hαβ_eq : α ^ 2 + β ^ 2 = c := by
    dsimp only [α, β]; rw [hcp]
    have hsq : Real.sqrt (4 * c - b ^ 2) ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
    dsimp; linear_combination (1 / 4 : ℝ) * hsq
  have hrc : r * c = -2 := by
    have hr0 := uhCubicEval_uhRealRoot 1 2; rw [uhCubicEval_def] at hr0
    dsimp only [c, b]; linear_combination hr0
  have hc_gt : 2 < c := by
    have hdiff : 0 < c - 2 := by
      have heq : c - 2 = (-2 * (1 + r)) / r := by
        rw [eq_div_iff hr_lt.ne]; linarith [hrc]
      rw [heq]; exact div_pos_of_neg_of_neg (by linarith) hr_lt
    linarith
  have hfac : r + 2 * α = -4 ∧ 2 * α * r + (α ^ 2 + β ^ 2) = 6 ∧ r * (α ^ 2 + β ^ 2) = -2 :=
    ⟨by linarith [hα_eq], by rw [hαβ_eq, hα_eq]; dsimp only [c, b]; ring, by rw [hαβ_eq, hrc]⟩
  have hnot_ev : ¬ ∃ μ : ℝ, uhM₂₂ 1 2 *ᵥ ![0, 0, 1] = μ • ![0, 0, 1] := by
    rintro ⟨μ, hμ⟩; have h0 := congrFun hμ 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, uhM₂₂_apply] at h0
  obtain ⟨⟨he0, hv1, he2, he3, hode_e, hode_v1⟩, ⟨hw0, hw1, hw2, hode_v2⟩⟩ :=
    uhCharState_cubic_ode 1 2 0 0 1
  have hnorm4 : (2 * (2 : ℝ)) = 4 := by norm_num
  have hnorm6 : (1 + (1 : ℝ) ^ 2 + 2 ^ 2) = 6 := by norm_num
  have hmono_v1 := isEventuallyMonotone_one_two_of_cubic_ode hr_lt hα_lt hβ_pos hfac
    hv1 he2 he3 (fun θ ↦ by simpa only [hnorm4, hnorm6] using hode_v1 θ)
    (by simp [uhCharState_zero]; linarith [hα_eq])
  have hmono_v2 := isEventuallyMonotone_one_two_of_cubic_ode hr_lt hα_lt hβ_pos hfac
    hw0 hw1 hw2 (fun θ ↦ by simpa only [hnorm4, hnorm6] using hode_v2 θ)
    (by simp [uhCharState_zero])
  have hmono_e := isEventuallyMonotone_one_two_of_cubic_ode hr_lt hα_lt hβ_pos hfac
    he0 hv1 he2 (fun θ ↦ by simpa only [hnorm4, hnorm6] using hode_e θ)
    (by rw [hαβ_eq]; simp [uhCharState_zero]; linarith)
  set E₀ := uhStandardPulse (1 / 8) 1
  have hcdE₀ : ContDiff ℝ ⊤ E₀ := contDiff_uhStandardPulse (1 / 8) 1
  have hderivE₀ : ∀ ρ₀, |deriv E₀ ρ₀| ≤ 1 / 4 := fun ρ₀ ↦ by
    have hE_eq : E₀ = fun ρ ↦ (1 / 8 : ℝ) * ρ * Real.exp (-(2 * ρ ^ 2)) := by
      ext ρ; dsimp only [E₀]; rw [uhStandardPulse_def]; simp only [one_pow, div_one]
    have hd : HasDerivAt E₀ ((1 / 8 : ℝ) * (1 - 4 * ρ₀ ^ 2) * Real.exp (-(2 * ρ₀ ^ 2))) ρ₀ := by
      rw [hE_eq]
      have hsq : HasDerivAt (fun x : ℝ ↦ -(2 * x ^ 2)) (-4 * ρ₀) ρ₀ :=
        (((hasDerivAt_pow 2 ρ₀).const_mul 2).fun_neg).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      exact (((hasDerivAt_id ρ₀).const_mul (1 / 8 : ℝ)).mul hsq.exp).congr_deriv
        (by simp only [id_eq, mul_one]; ring)
    rw [hd.deriv, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      abs_of_pos (Real.exp_pos _)]
    have h1 : |1 - 4 * ρ₀ ^ 2| ≤ 2 * (2 * ρ₀ ^ 2 + 1) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ρ₀]
    have h2 : (2 * ρ₀ ^ 2 + 1) * Real.exp (-(2 * ρ₀ ^ 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact Real.add_one_le_exp (2 * ρ₀ ^ 2)
    nlinarith [Real.exp_pos (-(2 * ρ₀ ^ 2))]
  have hsol := isUpperHybridSol_of_deriv_le_quarter (B₀ := 1) (ν := 2) (by norm_num)
    (V₁₀ := 0) (V₂₀ := 0) contDiff_const contDiff_const hcdE₀
    ⟨|(1 / 8 : ℝ)| * |(1 : ℝ)| / Real.sqrt 2, fun ρ ↦
      ⟨by rw [Pi.zero_apply, abs_zero]; positivity,
        by rw [Pi.zero_apply, abs_zero]; positivity,
        abs_uhStandardPulse_le (1 / 8) one_ne_zero ρ⟩⟩
    fun ρ₀ ↦ ⟨by simp only [Pi.zero_def, deriv_const', abs_zero]; norm_num,
      by simp only [Pi.zero_def, deriv_const', abs_zero]; norm_num, hderivE₀ ρ₀⟩
  set e₁ : ℝ → ℝ := fun θ ↦ uhEulerE 1 2 0 0 E₀ θ (uhCharMap 1 2 0 0 E₀ θ 1)
  have hsol' := (isUpperHybridSol_iff 1 2 0 0 E₀ _ _ _).1 hsol
  have he1_eq : ∀ θ ≥ 0, e₁ θ = E₀ 1 * (uhCharState 1 2 0 0 1 θ).2.2 := fun θ hθ ↦ by
    have hev := congrArg (fun p ↦ p.2.2)
      (hsol'.eval_uhCharMap (convex_Ici 0).ordConnected (mem_Ici.mpr le_rfl) hθ 1)
    have hsm := congrArg (fun p ↦ p.2.2) (uhCharState_smul 1 2 (E₀ 1) 0 0 1 θ)
    simp only [mul_zero, mul_one] at hsm
    dsimp only at hev; change e₁ θ = (uhCharState 1 2 0 (0 : ℝ) (E₀ 1) θ).2.2 at hev
    rw [hev, hsm]
  have hE1_pos : 0 < E₀ 1 := by dsimp only [E₀]; rw [uhStandardPulse_def]; positivity
  have he1_0 : e₁ 0 ≠ 0 := by
    rw [he1_eq 0 le_rfl, uhCharState_zero]
    simpa only [mul_one] using hE1_pos.ne'
  have he1_tend : Tendsto e₁ atTop (𝓝 0) := by
    have h0 : Tendsto (fun θ ↦ E₀ 1 * (uhCharState 1 2 0 0 1 θ).2.2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp
          (tendsto_uhCharState_atTop_zero (B₀ := 1) (ν := 2) zero_lt_two 0 0 1))
    exact h0.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun θ hθ ↦ (he1_eq θ hθ).symm)
  have he1_mono : IsEventuallyMonotone e₁ := by
    obtain ⟨T, hmo | han⟩ := hmono_e
    · exact ⟨max T 0, Or.inl fun a ha b hb hab ↦ by
        rw [he1_eq a ((le_max_right T 0).trans ha), he1_eq b ((le_max_right T 0).trans hb)]
        exact mul_le_mul_of_nonneg_left
          (hmo ((le_max_left T 0).trans ha) ((le_max_left T 0).trans hb) hab) hE1_pos.le⟩
    · exact ⟨max T 0, Or.inr fun a ha b hb hab ↦ by
        rw [he1_eq a ((le_max_right T 0).trans ha), he1_eq b ((le_max_right T 0).trans hb)]
        exact mul_le_mul_of_nonneg_left
          (han ((le_max_left T 0).trans ha) ((le_max_left T 0).trans hb) hab) hE1_pos.le⟩
  exact ⟨hK11, hKpos, hr_gt, hr_lt, hα_lt, hnot_ev, hmono_v1, hmono_v2, hmono_e,
    hcdE₀, hsol, he1_0, he1_tend, he1_mono⟩

/-- Erratum witness for `\eqref{K}` (`Hybrid2.tex` l. 368): at `(B₀, ν) = (0, 2)`, the printed
constant term `1 - 3/4 ν²` evaluates to `-2 < 0` despite `uhCubicPoly 0 2 = (λ + 2)(λ + 1)²`
having a repeated root `-1` (discriminant `0`, `uhK 0 2 = 0`) and failing to admit three distinct
real roots. -/
theorem uhK_literal_formula_counterexample :
    let K_lit := fun B₀ ν : ℝ ↦
      B₀ ^ 6 + (2 * ν ^ 2 + 3) * B₀ ^ 4 + (ν ^ 4 - 5 * ν ^ 2 + 3) * B₀ ^ 2 + (1 - 3 / 4 * ν ^ 2)
    K_lit 0 2 = -2 ∧ K_lit 0 2 < 0 ∧ uhK 0 2 = 0 ∧
      ¬ ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
        uhCubicEval 0 2 r₁ = 0 ∧ uhCubicEval 0 2 r₂ = 0 ∧ uhCubicEval 0 2 r₃ = 0 := by
  dsimp only
  have hK0 : uhK 0 2 = 0 := by rw [uhK_zero_left]; norm_num
  refine ⟨by norm_num, by norm_num, hK0, ?_⟩
  rintro ⟨r₁, r₂, r₃, h12, h23, hr1, hr2, hr3⟩
  have hfac : ∀ x : ℝ, uhCubicEval 0 2 x = (x + 2) * (x + 1) ^ 2 := fun x ↦ by
    rw [uhCubicEval_def]; ring
  rw [hfac, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)] at hr1 hr2 hr3
  rcases hr1 with h | h <;> rcases hr2 with h' | h' <;> rcases hr3 with h'' | h'' <;> linarith

/-- Reflection symmetry of `uhCharState` under magnetic-field sign reversal `B₀ ↦ -B₀`:
`(v₁, -v₂, e)` solves `\eqref{charV}` at `-B₀` whenever `(v₁, v₂, e)` solves it at `B₀`. -/
theorem uhCharState_neg_B0 (B₀ ν v₁₀ v₂₀ e₀ θ : ℝ) :
    uhCharState (-B₀) ν v₁₀ (-v₂₀) e₀ θ =
      ((uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).1,
        -(uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.1,
        (uhCharState B₀ ν v₁₀ v₂₀ e₀ θ).2.2) := by
  refine (eq_uhCharState_of_hasDerivWithinAt (B₀ := -B₀) (ν := ν)
    (v₁₀ := v₁₀) (v₂₀ := -v₂₀) (e₀ := e₀) ordConnected_univ (mem_univ 0)
    (by simp) (by simp) (by simp)
    (fun τ _ ↦ ((hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1.hasDerivWithinAt).congr_deriv
      (by ring))
    (fun τ _ ↦ ((hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1.fun_neg.hasDerivWithinAt).congr_deriv
      (by ring))
    (fun τ _ ↦ (hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.2.hasDerivWithinAt)
    (mem_univ θ)).symm

/-- Even symmetry `uhQ (-B₀) ν q₁₀ 0 s₀ θ = uhQ B₀ ν q₁₀ 0 s₀ θ` (Section 3 Fig. 1 and
Section 4 Fig. 2 `B₀`-symmetry). -/
theorem uhQ_neg_B0_zero_q2 (B₀ ν q₁₀ s₀ θ : ℝ) :
    uhQ (-B₀) ν q₁₀ 0 s₀ θ = uhQ B₀ ν q₁₀ 0 s₀ θ := by
  have h := uhCharState_neg_B0 B₀ ν q₁₀ 0 s₀ θ
  rw [neg_zero] at h
  rw [uhQ_eq_one_add_charState_sub, uhQ_eq_one_add_charState_sub, h]

/-- Monotonicity of the standard-pulse finite-time blow-up domain in the amplitude `k` (Section 3,
Fig. 1, l. 426): if `0 < k₁ ≤ k₂` and `uhQ B₀ ν 0 0 k₁` vanishes (or becomes nonpositive) at
`θ > 0`, then `uhQ B₀ ν 0 0 k₂` vanishes at some `τ ∈ (0, θ]`. -/
theorem exists_uhQ_eq_zero_of_le {B₀ ν k₁ k₂ θ : ℝ} (hk1 : 0 < k₁) (hk12 : k₁ ≤ k₂)
    (hθ : 0 < θ) (hQ₁ : uhQ B₀ ν 0 0 k₁ θ ≤ 0) :
    ∃ τ ∈ Ioc 0 θ, uhQ B₀ ν 0 0 k₂ τ = 0 := by
  have hsm : ∀ k τ : ℝ, uhQ B₀ ν 0 0 k τ =
      1 - k * (1 - (uhCharState B₀ ν 0 0 1 τ).2.2) := fun k τ ↦ by
    have hs := congrArg (fun p ↦ p.2.2) (uhCharState_smul B₀ ν k 0 0 1 τ)
    simp only [mul_zero, mul_one] at hs
    rw [uhQ_eq_one_add_charState_sub, hs]; ring
  set g := 1 - (uhCharState B₀ ν 0 0 1 θ).2.2
  have hk1g : 1 ≤ k₁ * g := by rw [hsm] at hQ₁; linarith
  have hg_pos : 0 < g := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hk1.le hle]
  have hQ₂ : uhQ B₀ ν 0 0 k₂ θ ≤ 0 := by
    rw [hsm]
    linarith [mul_le_mul_of_nonneg_right hk12 hg_pos.le]
  have hcont : Continuous (uhQ B₀ ν 0 0 k₂) := by
    have heq : uhQ B₀ ν 0 0 k₂ =
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ uhQ B₀ ν p.1.1 p.1.2.1 p.1.2.2 p.2) ∘
          fun τ ↦ ((0, 0, k₂), τ) := by rfl
    rw [heq]; exact (contDiff_uhQ B₀ ν).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨τ, hτmem, hτ0⟩ := intermediate_value_Icc' hθ.le hcont.continuousOn
    ⟨hQ₂, by rw [uhQ_zero]; norm_num⟩
  refine ⟨τ, ⟨lt_of_le_of_ne hτmem.1 ?_, hτmem.2⟩, hτ0⟩
  intro h0; rw [← h0, uhQ_zero] at hτ0; norm_num at hτ0

/-- Whenever `uhK B₀ ν ≤ 0`, every component of a global `C¹` upper hybrid solution is eventually
monotone along every characteristic `θ ↦ uhCharMap ... θ ρ₀` (and converges to `(0, 0, 0)` when
`0 < ν`). -/
theorem isEventuallyMonotone_eval_uhCharMap_of_uhK_nonpos {B₀ ν : ℝ} (hK : uhK B₀ ν ≤ 0)
    {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ}
    (hsol : IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E) (ρ₀ : ℝ) :
    let ρL := uhCharMap B₀ ν V₁₀ V₂₀ E₀
    IsEventuallyMonotone (fun θ ↦ V₁ θ (ρL θ ρ₀)) ∧
      IsEventuallyMonotone (fun θ ↦ V₂ θ (ρL θ ρ₀)) ∧
      IsEventuallyMonotone (fun θ ↦ E θ (ρL θ ρ₀)) := by
  dsimp only
  have hsol' := (isUpperHybridSol_iff B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E).1 hsol
  have hev : ∀ θ ≥ 0,
      (V₁ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀),
       V₂ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀),
       E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)) =
      uhCharState B₀ ν (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀) θ := fun θ hθ ↦
    hsol'.eval_uhCharMap (convex_Ici 0).ordConnected (mem_Ici.mpr le_rfl) hθ ρ₀
  obtain ⟨⟨T₁, h₁⟩, ⟨T₂, h₂⟩, ⟨T₃, h₃⟩⟩ :=
    isEventuallyMonotone_uhCharState_of_uhK_nonpos hK (V₁₀ ρ₀) (V₂₀ ρ₀) (E₀ ρ₀)
  refine ⟨⟨max T₁ 0, ?_⟩, ⟨max T₂ 0, ?_⟩, ⟨max T₃ 0, ?_⟩⟩
  · rcases h₁ with hm | ha
    · exact Or.inl fun a ha' b hb' hab ↦ by
        have e1 := congrArg Prod.fst (hev a ((le_max_right T₁ 0).trans ha'))
        have e2 := congrArg Prod.fst (hev b ((le_max_right T₁ 0).trans hb'))
        dsimp only at e1 e2 ⊢; rw [e1, e2]
        exact hm ((le_max_left T₁ 0).trans ha') ((le_max_left T₁ 0).trans hb') hab
    · exact Or.inr fun a ha' b hb' hab ↦ by
        have e1 := congrArg Prod.fst (hev a ((le_max_right T₁ 0).trans ha'))
        have e2 := congrArg Prod.fst (hev b ((le_max_right T₁ 0).trans hb'))
        dsimp only at e1 e2 ⊢; rw [e1, e2]
        exact ha ((le_max_left T₁ 0).trans ha') ((le_max_left T₁ 0).trans hb') hab
  · rcases h₂ with hm | ha
    · exact Or.inl fun a ha' b hb' hab ↦ by
        have e1 := congrArg (fun p ↦ p.2.1) (hev a ((le_max_right T₂ 0).trans ha'))
        have e2 := congrArg (fun p ↦ p.2.1) (hev b ((le_max_right T₂ 0).trans hb'))
        dsimp only at e1 e2 ⊢; rw [e1, e2]
        exact hm ((le_max_left T₂ 0).trans ha') ((le_max_left T₂ 0).trans hb') hab
    · exact Or.inr fun a ha' b hb' hab ↦ by
        have e1 := congrArg (fun p ↦ p.2.1) (hev a ((le_max_right T₂ 0).trans ha'))
        have e2 := congrArg (fun p ↦ p.2.1) (hev b ((le_max_right T₂ 0).trans hb'))
        dsimp only at e1 e2 ⊢; rw [e1, e2]
        exact ha ((le_max_left T₂ 0).trans ha') ((le_max_left T₂ 0).trans hb') hab
  · rcases h₃ with hm | ha
    · exact Or.inl fun a ha' b hb' hab ↦ by
        have e1 := congrArg (fun p ↦ p.2.2) (hev a ((le_max_right T₃ 0).trans ha'))
        have e2 := congrArg (fun p ↦ p.2.2) (hev b ((le_max_right T₃ 0).trans hb'))
        dsimp only at e1 e2 ⊢; rw [e1, e2]
        exact hm ((le_max_left T₃ 0).trans ha') ((le_max_left T₃ 0).trans hb') hab
    · exact Or.inr fun a ha' b hb' hab ↦ by
        have e1 := congrArg (fun p ↦ p.2.2) (hev a ((le_max_right T₃ 0).trans ha'))
        have e2 := congrArg (fun p ↦ p.2.2) (hev b ((le_max_right T₃ 0).trans hb'))
        dsimp only at e1 e2 ⊢; rw [e1, e2]
        exact ha ((le_max_left T₃ 0).trans ha') ((le_max_left T₃ 0).trans hb') hab

/-- Corollary 1 (`Hybrid2.tex` ll. 492–517) PDE-level threshold classification:
(1) for `0 < |B₀| < uhB0Crit` and `0 ≤ ν`, every global `C¹` solution stabilizes eventually
monotonically along every characteristic whenever `ν ∈ [uhNuMinus B₀, uhNuPlus B₀]`, whereas an
oscillatory global `C^∞`-initial-data solution exists whenever `ν < uhNuMinus B₀` or
`uhNuPlus B₀ < ν`; (2) at `|B₀| = uhB0Crit`, monotonic characteristic decay holds at
`ν = uhNuCritZero` and oscillatory global solutions exist for all `0 ≤ ν ≠ uhNuCritZero`;
(3) above `uhB0Crit < |B₀|`, oscillatory global solutions exist for all `0 ≤ ν`. -/
theorem corollary_one_thresholds_dichotomy :
    (∀ {B₀ ν : ℝ}, B₀ ≠ 0 → |B₀| < uhB0Crit → 0 ≤ ν →
      ν ∈ Icc (uhNuMinus B₀) (uhNuPlus B₀) →
      ∀ {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ},
        IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E → ∀ ρ₀ : ℝ,
          IsEventuallyMonotone (fun θ ↦ V₁ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)) ∧
          IsEventuallyMonotone (fun θ ↦ V₂ θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀)) ∧
          IsEventuallyMonotone (fun θ ↦ E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ ρ₀))) ∧
    (∀ {B₀ ν : ℝ}, B₀ ≠ 0 → |B₀| < uhB0Crit → 0 ≤ ν →
      (ν < uhNuMinus B₀ ∨ uhNuPlus B₀ < ν) →
      ∃ V₁₀ V₂₀ E₀ : ℝ → ℝ, ∃ V₁ V₂ E : ℝ → ℝ → ℝ,
        ContDiff ℝ ⊤ V₁₀ ∧ ContDiff ℝ ⊤ V₂₀ ∧ ContDiff ℝ ⊤ E₀ ∧
        IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E ∧
        OscillatesAtTop (fun θ ↦ E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ 0))) ∧
    (∀ {B₀ : ℝ}, |B₀| = uhB0Crit →
      (∀ {V₁₀ V₂₀ E₀ : ℝ → ℝ} {V₁ V₂ E : ℝ → ℝ → ℝ},
        IsUpperHybridSol B₀ uhNuCritZero V₁₀ V₂₀ E₀ V₁ V₂ E → ∀ ρ₀ : ℝ,
          IsEventuallyMonotone (fun θ ↦ V₁ θ (uhCharMap B₀ uhNuCritZero V₁₀ V₂₀ E₀ θ ρ₀)) ∧
          IsEventuallyMonotone (fun θ ↦ V₂ θ (uhCharMap B₀ uhNuCritZero V₁₀ V₂₀ E₀ θ ρ₀)) ∧
          IsEventuallyMonotone (fun θ ↦ E θ (uhCharMap B₀ uhNuCritZero V₁₀ V₂₀ E₀ θ ρ₀))) ∧
      (∀ {ν : ℝ}, 0 ≤ ν → ν ≠ uhNuCritZero →
        ∃ V₁₀ V₂₀ E₀ : ℝ → ℝ, ∃ V₁ V₂ E : ℝ → ℝ → ℝ,
          ContDiff ℝ ⊤ V₁₀ ∧ ContDiff ℝ ⊤ V₂₀ ∧ ContDiff ℝ ⊤ E₀ ∧
          IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E ∧
          OscillatesAtTop (fun θ ↦ E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ 0)))) ∧
    (∀ {B₀ ν : ℝ}, uhB0Crit < |B₀| → 0 ≤ ν →
      ∃ V₁₀ V₂₀ E₀ : ℝ → ℝ, ∃ V₁ V₂ E : ℝ → ℝ → ℝ,
        ContDiff ℝ ⊤ V₁₀ ∧ ContDiff ℝ ⊤ V₂₀ ∧ ContDiff ℝ ⊤ E₀ ∧
        IsUpperHybridSol B₀ ν V₁₀ V₂₀ E₀ V₁ V₂ E ∧
        OscillatesAtTop (fun θ ↦ E θ (uhCharMap B₀ ν V₁₀ V₂₀ E₀ θ 0))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B₀ ν h0 hlt hν hmem V₁₀ V₂₀ E₀ V₁ V₂ E hsol ρ₀
    exact isEventuallyMonotone_eval_uhCharMap_of_uhK_nonpos
      ((uhK_nonpos_iff_mem_Icc_thresholds h0 hlt hν).mpr hmem) hsol ρ₀
  · intro B₀ ν h0 hlt hν hout
    exact exists_oscillatesAtTop_isUpperHybridSol_of_uhK_pos hν
      ((uhK_pos_iff_outside_thresholds h0 hlt hν).mpr hout)
  · intro B₀ heq
    obtain ⟨_, _, hK0, hiff⟩ := uhThresholds_at_uhB0Crit heq
    refine ⟨fun hsol ρ₀ ↦ isEventuallyMonotone_eval_uhCharMap_of_uhK_nonpos hK0.le hsol ρ₀,
      fun {ν} hν hne ↦ ?_⟩
    have hKpos : 0 < uhK B₀ ν := lt_of_not_ge fun hle ↦ hne ((hiff ν hν).mp hle)
    exact exists_oscillatesAtTop_isUpperHybridSol_of_uhK_pos hν hKpos
  · intro B₀ ν hgt hν
    exact exists_oscillatesAtTop_isUpperHybridSol_of_uhK_pos hν
      (uhK_pos_of_uhB0Crit_lt_abs hgt ν)

end MonotonicityAndOscillation

end Papers.arxiv_2111_07826
