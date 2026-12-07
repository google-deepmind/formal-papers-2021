module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, Georgios Piliouras,
   "Follow-the-Regularized-Leader Routes to Chaos in Routing Games", arXiv:2102.07974 (v2),
   https://arxiv.org/abs/2102.07974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_07974.ModelAndDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Entropic Regularizers

This module formalizes Appendix A and Section 3 (Table 1) of *Follow-the-Regularized-Leader Routes
to Chaos in Routing Games* (Bielawski, Chotibut, Falniowski, Kosiorowski, Misiurewicz, and
Piliouras, arXiv:2102.07974v2), under standard Lean axioms: generalized entropic regularizers,
their coordinate homeomorphisms $\Psi(x) = -r'(x)$, verification of membership (and non-membership)
in the steep symmetric convex regularizer class $\mathbf{SSC}$, and negativity of $\Psi'''$ for
Shannon, log-barrier, and Havrda–Charvát–Tsallis ($q \in (0, 1)$) regularizers.

## Main declarations

* `Papers.arxiv_2102_07974.shannonEntropy`, `Papers.arxiv_2102_07974.shannonReg`,
  `Papers.arxiv_2102_07974.psiOf_shannonReg`,
  `Papers.arxiv_2102_07974.iteratedDeriv_three_psiOf_shannonReg_neg`,
  `Papers.arxiv_2102_07974.isSSCRegularizer_shannonReg`: Shannon entropy, negative Shannon
  regularizer, link map $\Psi(x) = \log \frac{1 - x}{x}$, negativity of $\Psi'''$ on $(0, 1)$, and
  membership in $\mathbf{SSC}$.
* `Papers.arxiv_2102_07974.arimotoEntropy`, `Papers.arxiv_2102_07974.arimotoReg`,
  `Papers.arxiv_2102_07974.isSSCRegularizer_arimotoReg_iff_of_concave`,
  `Papers.arxiv_2102_07974.isSSCRegularizer_arimotoReg_iff`,
  `Papers.arxiv_2102_07974.arimoto_sqrt_one_sub_counterexample`,
  `Papers.arxiv_2102_07974.arimoto_zero_counterexample`: Arimoto entropies
  $H_\eta(x, y) = \eta(x) + \eta(y)$, their derivatives along the simplex, the sharp unconditional
  characterization of $R = -H_\eta \in \mathbf{SSC}$ for concave $\eta \in \mathcal{C}^2((0, 1))$,
  and counterexamples illustrating both failure modes when $\eta''(x) + \eta''(1 - x) = 0$ or
  $\lim_{x \to 1^-} \eta'(x) = -\infty$.
* `Papers.arxiv_2102_07974.logBarrierReg`, `Papers.arxiv_2102_07974.psiOf_logBarrierReg`,
  `Papers.arxiv_2102_07974.iteratedDeriv_three_psiOf_logBarrierReg_neg`,
  `Papers.arxiv_2102_07974.isSSCRegularizer_logBarrierReg`: log-barrier regularizer
  $r(x) = -\log x - \log(1 - x)$, link map $\Psi(x) = \frac{1}{x} - \frac{1}{1 - x}$, negativity of
  $\Psi'''$, and membership in $\mathbf{SSC}$.
* `Papers.arxiv_2102_07974.hctEntropy`, `Papers.arxiv_2102_07974.hctReg`,
  `Papers.arxiv_2102_07974.psiOf_hctReg`,
  `Papers.arxiv_2102_07974.iteratedDeriv_three_psiOf_hctReg_neg`,
  `Papers.arxiv_2102_07974.isSSCRegularizer_hctReg`,
  `Papers.arxiv_2102_07974.not_isSSCRegularizer_hctReg_of_one_lt`,
  `Papers.arxiv_2102_07974.euclideanReg`,
  `Papers.arxiv_2102_07974.not_isSSCRegularizer_euclideanReg`: Havrda–Charvát–Tsallis entropies
  of degree $q$, membership in $\mathbf{SSC}$ for $q \in (0, 1]$, failure of $\mathbf{SSC}$ for
  $q > 1$, and the Euclidean norm non-example ($q = 2$).
* `Papers.arxiv_2102_07974.renyiEntropy`, `Papers.arxiv_2102_07974.renyiReg`,
  `Papers.arxiv_2102_07974.psiOf_renyiReg`,
  `Papers.arxiv_2102_07974.isSSCRegularizer_renyiReg`: Rényi entropies of order $q$, link map
  $\Psi(x) = \frac{q}{1 - q} \frac{x^{q - 1} - (1 - x)^{q - 1}}{x^q + (1 - x)^q}$, and membership
  in $\mathbf{SSC}$ for $q \in (0, 1]$.

## Source correspondence

* Section 3, Table 1 (`\label{tab:table1}`), and Section 6.1 remark on $\Psi''' < 0$:
  `psiOf_shannonReg`, `psiOf_hctReg`, `psiOf_renyiReg`, `psiOf_logBarrierReg`,
  `iteratedDeriv_three_psiOf_shannonReg_neg`, `iteratedDeriv_three_psiOf_hctReg_neg`,
  `iteratedDeriv_three_psiOf_logBarrierReg_neg`.
* Appendix A (`\label{sec: entropies}`), Example A.1 (`\label{SE}`):
  `shannonEntropy`, `shannonReg`, `auxReg_shannonReg`, `deriv_auxReg_shannonReg`,
  `isSSCRegularizer_shannonReg`.
* Appendix A, Example A.2 (`\label{arimoto}`), equation (13) (`\label{eta0}`):
  `arimotoEntropy`, `arimotoReg`, `auxReg_arimotoReg`, `deriv_auxReg_arimotoReg`,
  `iteratedDeriv_two_auxReg_arimotoReg`, `isSSCRegularizer_arimotoReg_iff_of_concave`,
  `isSSCRegularizer_arimotoReg_iff`, `arimoto_sqrt_one_sub_counterexample`,
  `arimoto_zero_counterexample`, `logBarrierReg`, `auxReg_logBarrierReg`,
  `isSSCRegularizer_logBarrierReg`.
* Appendix A, Example A.3 (`\label{HCTent}`), equation (14) (`\label{Hq}`):
  `hctEntropy`, `hctReg`, `auxReg_hctReg`, `deriv_auxReg_hctReg`, `isSSCRegularizer_hctReg`,
  `not_isSSCRegularizer_hctReg_of_one_lt`, `euclideanReg`, `auxReg_euclideanReg`,
  `tendsto_deriv_auxReg_euclideanReg_zero`, `not_isSSCRegularizer_euclideanReg`.
* Appendix A, Example A.4:
  `renyiEntropy`, `renyiReg`, `auxReg_renyiReg`, `deriv_auxReg_renyiReg`,
  `isSSCRegularizer_renyiReg`.

## Formalization notes

See `README.md#formalization-notes` regarding the strict symmetric concavity and right-endpoint
slope conditions in Example A.2 (`\label{arimoto}`).
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Filter Topology

/-! ### Private Calculus and Limit Helpers -/

private theorem one_sub_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 - x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem eventually_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ y in nhds x, y ∈ Set.Ioo (0 : ℝ) 1 :=
  isOpen_Ioo.mem_nhds hx

private theorem mem_nhdsWithin_zero_Ioo :
    Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
  Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds zero_lt_one))

private theorem deriv_on_Ioo_eq {f g : ℝ → ℝ} {f' x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (heq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, f y = g y) (hg : HasDerivAt g f' x) :
    deriv f x = f' := by
  have h : g =ᶠ[nhds x] f := by
    filter_upwards [eventually_mem_Ioo hx] with y hy using (heq y hy).symm
  exact (h.hasDerivAt_iff.mp hg).deriv

private theorem tendsto_one_sub_nhdsGT_zero :
    Filter.Tendsto (fun x : ℝ => 1 - x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
    have h0 : Filter.Tendsto (fun x : ℝ => 1 - x) (nhds 0) (nhds (1 - 0)) := hcont.tendsto 0
    rw [sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    change 1 - x < 1
    linarith

private theorem hasDerivAt_one_sub (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
  have h : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x := by
  have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  rw [one_mul, id_eq, mul_inv_cancel₀ hx] at h
  exact h

private theorem hasDerivAt_inv_pow (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / y ^ n) (-(n : ℝ) / x ^ (n + 1)) x := by
  have h : HasDerivAt (fun y : ℝ => (y ^ n)⁻¹) (-(↑n * x ^ (n - 1)) / (x ^ n) ^ 2) x :=
    (hasDerivAt_pow n x).inv (pow_ne_zero n hx)
  have hfn : (fun y : ℝ => (y ^ n)⁻¹) = fun y : ℝ => 1 / y ^ n := by
    ext y; exact (one_div (y ^ n)).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    field_simp [hx]
    ring

private theorem hasDerivAt_one_sub_inv_pow (n : ℕ) {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / (1 - y) ^ n) ((n : ℝ) / (1 - x) ^ (n + 1)) x := by
  have h := (hasDerivAt_inv_pow n hx).comp x (hasDerivAt_one_sub x)
  change HasDerivAt (fun y : ℝ => 1 / (1 - y) ^ n) (-(n : ℝ) / (1 - x) ^ (n + 1) * -1) x at h
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y ^ n) (-c * (n : ℝ) / x ^ (n + 1)) x := by
  have h := (hasDerivAt_inv_pow n hx).const_mul c
  have hfn : (fun y : ℝ => c * (1 / y ^ n)) = fun y : ℝ => c / y ^ n := by ext y; ring
  rw [hfn] at h
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_const_div_one_sub_pow (c : ℝ) (n : ℕ) {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / (1 - y) ^ n) (c * (n : ℝ) / (1 - x) ^ (n + 1)) x := by
  have h := (hasDerivAt_one_sub_inv_pow n hx).const_mul c
  have hfn : (fun y : ℝ => c * (1 / (1 - y) ^ n)) = fun y : ℝ => c / (1 - y) ^ n := by
    ext y; ring
  rw [hfn] at h
  exact h.congr_deriv (by ring)

private theorem iteratedDeriv_two_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem iteratedDeriv_three_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 3 f x = deriv (iteratedDeriv 2 f) x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]

/-! ### Shannon Entropy and Regularizer -/

/-- Two-strategy Shannon entropy $H_S(x, y) = -x \log x - y \log y$. -/
noncomputable def shannonEntropy (p : ℝ × ℝ) : ℝ :=
  -p.1 * Real.log p.1 - p.2 * Real.log p.2

theorem shannonEntropy_def (p : ℝ × ℝ) :
    shannonEntropy p = -p.1 * Real.log p.1 - p.2 * Real.log p.2 := rfl

@[simp, grind =]
theorem shannonEntropy_apply (p : ℝ × ℝ) :
    shannonEntropy p = -p.1 * Real.log p.1 - p.2 * Real.log p.2 := rfl

/-- Negative Shannon entropy regularizer $R(x, y) = -H_S(x, y)$. -/
noncomputable def shannonReg (p : ℝ × ℝ) : ℝ :=
  -shannonEntropy p

theorem shannonReg_def (p : ℝ × ℝ) : shannonReg p = -shannonEntropy p := rfl

@[simp, grind =]
theorem shannonReg_apply (p : ℝ × ℝ) : shannonReg p = -shannonEntropy p := rfl

/-- One-dimensional restriction of the Shannon regularizer:
$r(x) = x \log x + (1 - x) \log(1 - x)$. -/
theorem auxReg_shannonReg (x : ℝ) :
    auxReg shannonReg x = x * Real.log x + (1 - x) * Real.log (1 - x) := by
  simp only [auxReg_apply, shannonReg_apply, shannonEntropy_apply]
  ring

/-- Derivative of `auxReg shannonReg` at $x \in (0, 1)$ in difference form:
$r'(x) = \log x - \log(1 - x)$. -/
theorem hasDerivAt_auxReg_shannonReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxReg shannonReg) (Real.log x - Real.log (1 - x)) x := by
  have h1 := hasDerivAt_mul_log hx.1.ne'
  have h2 := (hasDerivAt_mul_log (sub_pos.mpr hx.2).ne').comp x (hasDerivAt_one_sub x)
  have h12 : HasDerivAt (fun y : ℝ => y * Real.log y + (1 - y) * Real.log (1 - y))
      (Real.log x - Real.log (1 - x)) x :=
    (h1.add h2).congr_deriv (by ring)
  exact h12.congr_of_eventuallyEq (Filter.Eventually.of_forall auxReg_shannonReg)

/-- Derivative of `auxReg shannonReg` on $(0, 1)$ in difference form:
$r'(x) = \log x - \log(1 - x)$. -/
theorem deriv_auxReg_shannonReg_eq_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg shannonReg) x = Real.log x - Real.log (1 - x) :=
  (hasDerivAt_auxReg_shannonReg hx).deriv

/-- Derivative of `auxReg shannonReg` on $(0, 1)$: $r'(x) = \log \frac{x}{1 - x}$. -/
theorem deriv_auxReg_shannonReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg shannonReg) x = Real.log (x / (1 - x)) := by
  rw [deriv_auxReg_shannonReg_eq_sub hx, Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne']

/-- Link map $\Psi(x) = -r'(x)$ for the Shannon regularizer on $(0, 1)$ in difference form:
$\Psi(x) = \log(1 - x) - \log x$. -/
theorem psiOf_shannonReg_eq_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf shannonReg x = Real.log (1 - x) - Real.log x := by
  rw [psiOf_apply, deriv_auxReg_shannonReg_eq_sub hx, neg_sub]

/-- Link map $\Psi(x) = -r'(x)$ for the Shannon regularizer on $(0, 1)$:
$\Psi(x) = \log \frac{1 - x}{x}$. -/
theorem psiOf_shannonReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf shannonReg x = Real.log ((1 - x) / x) := by
  rw [psiOf_shannonReg_eq_sub hx, Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne']

/-- Second derivative of `auxReg shannonReg` on $(0, 1)$:
$r''(x) = \frac{1}{x} + \frac{1}{1 - x}$. -/
theorem iteratedDeriv_two_auxReg_shannonReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (auxReg shannonReg) x = 1 / x + 1 / (1 - x) := by
  rw [iteratedDeriv_two_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_auxReg_shannonReg_eq_sub hy) ?_
  have h1 := Real.hasDerivAt_log hx.1.ne'
  have h2 := (Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x (hasDerivAt_one_sub x)
  exact (h1.sub h2).congr_deriv (by ring)

/-- Strict positivity of the second derivative $r''(x) > 0$ on $(0, 1)$ for the Shannon
regularizer. -/
theorem iteratedDeriv_two_auxReg_shannonReg_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv 2 (auxReg shannonReg) x := by
  rw [iteratedDeriv_two_auxReg_shannonReg hx]
  have hx0 : 0 < x := hx.1
  have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2
  positivity

/-- First derivative of $\Psi$ for the Shannon regularizer on $(0, 1)$:
$\Psi'(x) = -\frac{1}{x} - \frac{1}{1 - x}$. -/
theorem deriv_psiOf_shannonReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (psiOf shannonReg) x = -1 / x - 1 / (1 - x) := by
  rw [IsSSCRegularizer.deriv_psiOf, iteratedDeriv_two_auxReg_shannonReg hx]
  ring

/-- Second derivative of $\Psi$ for the Shannon regularizer on $(0, 1)$:
$\Psi''(x) = \frac{1}{x^2} - \frac{1}{(1 - x)^2}$. -/
theorem iteratedDeriv_two_psiOf_shannonReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (psiOf shannonReg) x = 1 / x ^ 2 - 1 / (1 - x) ^ 2 := by
  rw [iteratedDeriv_two_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_psiOf_shannonReg hy) ?_
  have h1 := hasDerivAt_const_div_pow (-1) 1 hx.1.ne'
  have h2 := hasDerivAt_const_div_one_sub_pow 1 1 (sub_pos.mpr hx.2).ne'
  simp only [pow_one, Nat.cast_one] at h1 h2
  exact (h1.sub h2).congr_deriv (by ring)

/-- Third derivative of $\Psi$ for the Shannon regularizer on $(0, 1)$:
$\Psi'''(x) = -\frac{2}{x^3} - \frac{2}{(1 - x)^3}$. -/
theorem iteratedDeriv_three_psiOf_shannonReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 3 (psiOf shannonReg) x = -2 / x ^ 3 - 2 / (1 - x) ^ 3 := by
  rw [iteratedDeriv_three_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => iteratedDeriv_two_psiOf_shannonReg hy) ?_
  have h1 := hasDerivAt_const_div_pow 1 2 hx.1.ne'
  have h2 := hasDerivAt_const_div_one_sub_pow 1 2 (sub_pos.mpr hx.2).ne'
  exact (h1.sub h2).congr_deriv (by push_cast; ring)

/-- Strict negativity of the third derivative $\Psi'''(x) < 0$ on $(0, 1)$ for the Shannon
regularizer. -/
theorem iteratedDeriv_three_psiOf_shannonReg_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 3 (psiOf shannonReg) x < 0 := by
  rw [iteratedDeriv_three_psiOf_shannonReg hx]
  have hx0 : 0 < x := hx.1
  have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2
  have h1 : -2 / x ^ 3 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have h2 : 0 < 2 / (1 - x) ^ 3 := by positivity
  linarith

/-- The negative Shannon entropy regularizer belongs to $\mathbf{SSC}$. -/
theorem isSSCRegularizer_shannonReg : IsSSCRegularizer shannonReg := by
  refine ⟨?_, ?_, fun _ hx => iteratedDeriv_two_auxReg_shannonReg_pos hx, ?_⟩
  · have h_eq : shannonReg = fun p : ℝ × ℝ => p.1 * Real.log p.1 + p.2 * Real.log p.2 := by
      ext p; simp only [shannonReg_apply, shannonEntropy_apply]; ring
    rw [h_eq]
    have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.1 * Real.log p.1)
        (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
      contDiffOn_fst.mul (contDiffOn_fst.log fun p hp => hp.1.1.ne')
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.2 * Real.log p.2)
        (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
      contDiffOn_snd.mul (contDiffOn_snd.log fun p hp => hp.2.1.ne')
    exact h1.add h2
  · intro x _ y _
    simp only [shannonReg_apply, shannonEntropy_apply]; ring
  · have h_log1 : Filter.Tendsto (fun x : ℝ => Real.log (1 - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 - 0))) :=
      ((continuous_const.sub continuous_id).continuousAt.log
        (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
    have h_sub : Filter.Tendsto (fun x : ℝ => Real.log x - Real.log (1 - x))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      Real.tendsto_log_nhdsGT_zero.atBot_add h_log1.neg
    refine h_sub.congr' ?_
    filter_upwards [mem_nhdsWithin_zero_Ioo] with x hx
    exact (deriv_auxReg_shannonReg_eq_sub hx).symm

/-! ### Arimoto Entropies and Log-Barrier Regularizer -/

/-- Two-strategy Arimoto entropy $H_\eta(x, y) = \eta(x) + \eta(y)$ generated by a scalar function
$\eta : \mathbb{R} \to \mathbb{R}$. -/
def arimotoEntropy (η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  η p.1 + η p.2

theorem arimotoEntropy_def (η : ℝ → ℝ) (p : ℝ × ℝ) :
    arimotoEntropy η p = η p.1 + η p.2 := rfl

@[simp, grind =]
theorem arimotoEntropy_apply (η : ℝ → ℝ) (p : ℝ × ℝ) :
    arimotoEntropy η p = η p.1 + η p.2 := rfl

/-- Negative Arimoto entropy regularizer $R(x, y) = -H_\eta(x, y) = -\eta(x) - \eta(y)$. -/
def arimotoReg (η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -arimotoEntropy η p

theorem arimotoReg_def (η : ℝ → ℝ) (p : ℝ × ℝ) :
    arimotoReg η p = -arimotoEntropy η p := rfl

@[simp, grind =]
theorem arimotoReg_apply (η : ℝ → ℝ) (p : ℝ × ℝ) :
    arimotoReg η p = -arimotoEntropy η p := rfl

/-- Symmetry of the Arimoto regularizer: $R(y, x) = R(x, y)$. -/
theorem arimotoReg_symm (η : ℝ → ℝ) (x y : ℝ) :
    arimotoReg η (y, x) = arimotoReg η (x, y) := by
  simp only [arimotoReg_apply, arimotoEntropy_apply]; ring

/-- One-dimensional restriction of an Arimoto regularizer: $r(x) = -\eta(x) - \eta(1 - x)$. -/
theorem auxReg_arimotoReg (η : ℝ → ℝ) (x : ℝ) :
    auxReg (arimotoReg η) x = -η x - η (1 - x) := by
  simp only [auxReg_apply, arimotoReg_apply, arimotoEntropy_apply]; ring

/-- If $\eta \in \mathcal{C}^2((0, 1))$, then `arimotoReg η` is $\mathcal{C}^2$ on $(0, 1)^2$. -/
theorem contDiffOn_arimotoReg {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Set.Ioo 0 1)) :
    ContDiffOn ℝ 2 (arimotoReg η) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => η p.1) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    hη.comp contDiffOn_fst fun p hp => hp.1
  have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => η p.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    hη.comp contDiffOn_snd fun p hp => hp.2
  exact (h1.add h2).neg

private theorem contDiffAt_of_contDiffOn_Ioo {η : ℝ → ℝ} {n : WithTop ℕ∞}
    (hη : ContDiffOn ℝ n η (Set.Ioo 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ n η x :=
  hη.contDiffAt (isOpen_Ioo.mem_nhds hx)

/-- First derivative of `auxReg (arimotoReg η)` on $(0, 1)$:
$r'(x) = -\eta'(x) + \eta'(1 - x)$. -/
theorem deriv_auxReg_arimotoReg {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg (arimotoReg η)) x = -deriv η x + deriv η (1 - x) := by
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo hx
  have hd1 := ((contDiffAt_of_contDiffOn_Ioo hη hx).differentiableAt (by norm_num)).hasDerivAt
  have hd2 := (((contDiffAt_of_contDiffOn_Ioo hη h1x).differentiableAt
    (by norm_num)).hasDerivAt).comp x (hasDerivAt_one_sub x)
  have hd : HasDerivAt (fun y : ℝ => -η y - η (1 - y)) (-deriv η x + deriv η (1 - x)) x :=
    (hd1.neg.sub hd2).congr_deriv (by ring)
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (auxReg_arimotoReg η))).deriv

/-- Second derivative of `auxReg (arimotoReg η)` on $(0, 1)$:
$r''(x) = -\eta''(x) - \eta''(1 - x)$. -/
theorem iteratedDeriv_two_auxReg_arimotoReg {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (auxReg (arimotoReg η)) x =
      -iteratedDeriv 2 η x - iteratedDeriv 2 η (1 - x) := by
  rw [iteratedDeriv_two_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_auxReg_arimotoReg hη hy) ?_
  have hd_at : ∀ {z : ℝ}, z ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (deriv η) (iteratedDeriv 2 η z) z := by
    intro z hz
    have hc : ContDiffAt ℝ 1 (deriv η) z :=
      (contDiffAt_of_contDiffOn_Ioo hη hz).derivWithin (m := 1) (by norm_num)
    have hd := (hc.differentiableAt one_ne_zero).hasDerivAt
    rwa [← iteratedDeriv_two_eq] at hd
  exact ((hd_at hx).neg.add ((hd_at (one_sub_mem_Ioo hx)).comp x
    (hasDerivAt_one_sub x))).congr_deriv (by ring)

/-- Strict concavity $\eta'' < 0$ on $(0, 1)$ together with $\lim_{x \to 0^+} \eta'(x) = +\infty$
implies that the Arimoto regularizer $R = -H_\eta$ belongs to $\mathbf{SSC}$. -/
theorem isSSCRegularizer_arimotoReg_of_tendsto_atTop {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Set.Ioo 0 1))
    (hconc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 η x < 0)
    (htop : Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) :
    IsSSCRegularizer (arimotoReg η) := by
  have hd_diff : ∀ {z : ℝ}, z ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (deriv η) z := fun hz =>
    ((contDiffAt_of_contDiffOn_Ioo hη hz).derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_anti : StrictAntiOn (deriv η) (Set.Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun _ hz => (hd_diff hz).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ioo] at hz
    rw [← iteratedDeriv_two_eq]
    exact hconc z hz
  refine ⟨contDiffOn_arimotoReg hη, fun x _ y _ => arimotoReg_symm η x y, ?_, ?_⟩
  · intro x hx
    rw [iteratedDeriv_two_auxReg_arimotoReg hη hx]
    linarith [hconc x hx, hconc (1 - x) (one_sub_mem_Ioo hx)]
  · have h_upper : Filter.Tendsto (fun x : ℝ => -deriv η x + deriv η (1 / 2))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp htop).atBot_add tendsto_const_nhds
    refine tendsto_atBot_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ h_upper
    have hIoo_half : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (by norm_num)))
    filter_upwards [hIoo_half] with x hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    rw [deriv_auxReg_arimotoReg hη hx_Ioo]
    have hle : deriv η (1 - x) ≤ deriv η (1 / 2) :=
      (h_anti ⟨by norm_num, by norm_num⟩ (one_sub_mem_Ioo hx_Ioo) (by linarith [hx.2])).le
    linarith

/-- **Sharp characterization of $\mathbf{SSC}$ membership for concave Arimoto regularizers
(repaired Example A.2)**: for $\eta \in \mathcal{C}^2((0, 1))$ that is concave ($\eta''(x) \le 0$ on
$(0, 1)$), the Arimoto regularizer $R = -H_\eta$ belongs to $\mathbf{SSC}$ if and only if
1. $\eta''(x) + \eta''(1 - x) < 0$ for all $x \in (0, 1)$, and
2. at least one boundary slope diverges: $\lim_{x \to 0^+} \eta'(x) = +\infty$ or
   $\lim_{x \to 1^-} \eta'(x) = -\infty$. -/
theorem isSSCRegularizer_arimotoReg_iff_of_concave {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Set.Ioo 0 1))
    (hconc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 η x ≤ 0) :
    IsSSCRegularizer (arimotoReg η) ↔
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 η x + iteratedDeriv 2 η (1 - x) < 0) ∧
      (Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∨
        Filter.Tendsto (deriv η) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot) := by
  have hd_diff : ∀ {z : ℝ}, z ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (deriv η) z := fun hz =>
    ((contDiffAt_of_contDiffOn_Ioo hη hz).derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_anti : AntitoneOn (deriv η) (Set.Ioo 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
      (fun _ hz => (hd_diff hz).continuousAt.continuousWithinAt)
      (fun _ hz => (hd_diff (interior_subset hz)).differentiableWithinAt) fun z hz => ?_
    rw [interior_Ioo] at hz
    rw [← iteratedDeriv_two_eq]
    exact hconc z hz
  have hIoo_half : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (by norm_num)))
  constructor
  · intro hR
    refine ⟨fun x hx => ?_, ?_⟩
    · have hpos := hR.iteratedDeriv_two_auxReg_pos hx
      rw [iteratedDeriv_two_auxReg_arimotoReg hη hx] at hpos
      linarith
    · by_cases htop : Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
      · exact Or.inl htop
      · right
        have hbdd : ∃ M : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), deriv η x ≤ M := by
          by_contra! hunb
          apply htop
          rw [Filter.tendsto_atTop]
          intro b
          obtain ⟨x₀, hx₀, hx₀_gt⟩ := hunb b
          have hmem : Set.Ioo (0 : ℝ) x₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
            Filter.inter_mem self_mem_nhdsWithin
              (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hx₀.1))
          filter_upwards [hmem] with x hx
          have hge : deriv η x₀ ≤ deriv η x :=
            h_anti ⟨hx.1, hx.2.trans (hx₀.2.trans (by norm_num))⟩
              ⟨hx₀.1, hx₀.2.trans (by norm_num)⟩ hx.2.le
          linarith
        obtain ⟨M, hM⟩ := hbdd
        have h_one_sub : Filter.Tendsto (fun y : ℝ => 1 - y)
            (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hcont : Continuous (fun y : ℝ => 1 - y) := continuous_const.sub continuous_id
            have h1 : Filter.Tendsto (fun y : ℝ => 1 - y) (nhds 1) (nhds (1 - 1)) :=
              hcont.tendsto 1
            rw [sub_self] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1)
            change 0 < 1 - y; linarith
        have h_upper : Filter.Tendsto (fun y : ℝ => deriv (auxReg (arimotoReg η)) (1 - y) + M)
            (nhdsWithin 1 (Set.Iio 1)) Filter.atBot :=
          (hR.tendsto_deriv_auxReg_zero.comp h_one_sub).atBot_add tendsto_const_nhds
        refine tendsto_atBot_mono' (nhdsWithin 1 (Set.Iio 1)) ?_ h_upper
        have hIoo_right : Set.Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
          Filter.inter_mem
            (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num)))
            self_mem_nhdsWithin
        filter_upwards [hIoo_right] with y hy
        have h1y_half : 1 - y ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have h1y_Ioo : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1y_half.1, by linarith [h1y_half.2]⟩
        have hd_eq := deriv_auxReg_arimotoReg hη h1y_Ioo
        rw [sub_sub_cancel] at hd_eq
        have hleM := hM (1 - y) h1y_half
        linarith
  · rintro ⟨hstrict, hlim⟩
    refine ⟨contDiffOn_arimotoReg hη, fun x _ y _ => arimotoReg_symm η x y, ?_, ?_⟩
    · intro x hx
      rw [iteratedDeriv_two_auxReg_arimotoReg hη hx]
      linarith [hstrict x hx]
    · rcases hlim with htop | hbot
      · have h_upper : Filter.Tendsto (fun x : ℝ => -deriv η x + deriv η (1 / 2))
            (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp htop).atBot_add tendsto_const_nhds
        refine tendsto_atBot_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ h_upper
        filter_upwards [hIoo_half] with x hx
        have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
        rw [deriv_auxReg_arimotoReg hη hx_Ioo]
        have hle : deriv η (1 - x) ≤ deriv η (1 / 2) :=
          h_anti ⟨by norm_num, by norm_num⟩ (one_sub_mem_Ioo hx_Ioo) (by linarith [hx.2])
        linarith
      · have h_upper : Filter.Tendsto (fun x : ℝ => -deriv η (1 / 2) + deriv η (1 - x))
            (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
          tendsto_const_nhds.add_atBot (hbot.comp tendsto_one_sub_nhdsGT_zero)
        refine tendsto_atBot_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ h_upper
        filter_upwards [hIoo_half] with x hx
        have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
        rw [deriv_auxReg_arimotoReg hη hx_Ioo]
        have hge : deriv η (1 / 2) ≤ deriv η x :=
          h_anti hx_Ioo ⟨by norm_num, by norm_num⟩ hx.2.le
        linarith

/-- Steepness characterization of $\mathbf{SSC}$ membership for Arimoto regularizers:
for $\eta \in \mathcal{C}^2((0, 1))$ with $\eta'' < 0$ on $(0, 1)$ and finite right-endpoint slope
limit $\lim_{x \to 1^-} \eta'(x)$, $R = -H_\eta \in \mathbf{SSC}$ if and only if
$\lim_{x \to 0^+} \eta'(x) = +\infty$. -/
theorem isSSCRegularizer_arimotoReg_iff {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Set.Ioo 0 1))
    (hconc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 η x < 0)
    (h1 : ∃ L : ℝ, Filter.Tendsto (deriv η) (nhdsWithin 1 (Set.Iio 1)) (nhds L)) :
    IsSSCRegularizer (arimotoReg η) ↔
      Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine ⟨fun hR => ?_, isSSCRegularizer_arimotoReg_of_tendsto_atTop hη hconc⟩
  rcases h1 with ⟨L, hL⟩
  have h_sum : Filter.Tendsto
      (fun x : ℝ => -deriv (auxReg (arimotoReg η)) x + deriv η (1 - x))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    (Filter.tendsto_neg_atBot_atTop.comp hR.tendsto_deriv_auxReg_zero).atTop_add
      (hL.comp tendsto_one_sub_nhdsGT_zero)
  refine h_sum.congr' ?_
  filter_upwards [mem_nhdsWithin_zero_Ioo] with x hx
  rw [deriv_auxReg_arimotoReg hη hx]; ring

/-- **Counterexample to the right-endpoint finiteness claim in Example A.2**: for
$\eta(x) = \sqrt{1 - x} \in \mathcal{C}^2((0, 1))$, we have $\eta''(x) < 0$ on $(0, 1)$ and
`IsSSCRegularizer (arimotoReg η)`, yet $\lim_{x \to 1^-} \eta'(x) = -\infty$ and
$\lim_{x \to 0^+} \eta'(x) = -1/2 \neq +\infty$. -/
theorem arimoto_sqrt_one_sub_counterexample :
    let η : ℝ → ℝ := fun x => Real.sqrt (1 - x)
    ContDiffOn ℝ 2 η (Set.Ioo 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 η x < 0) ∧
    IsSSCRegularizer (arimotoReg η) ∧
    Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 2)) ∧
    ¬ Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto (deriv η) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
  dsimp only
  let η : ℝ → ℝ := fun x => Real.sqrt (1 - x)
  have hη_eq : Set.EqOn η (fun x : ℝ => (1 - x) ^ ((1 : ℝ) / 2)) (Set.Ioo 0 1) := fun x _ =>
    Real.sqrt_eq_rpow (1 - x)
  have hC2 : ContDiffOn ℝ 2 η (Set.Ioo 0 1) := by
    have hpow : ContDiffOn ℝ 2 (fun x : ℝ => (1 - x) ^ ((1 : ℝ) / 2)) (Set.Ioo 0 1) :=
      (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun x hx => (sub_pos.mpr hx.2).ne'
    exact hpow.congr hη_eq
  have hd1 : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      deriv η x = -(1 / 2 : ℝ) * (1 - x) ^ (-(1 : ℝ) / 2) := by
    intro x hx
    have hpos : 0 < 1 - x := sub_pos.mpr hx.2
    have h1 : HasDerivAt (fun y : ℝ => (1 - y) ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * (1 - x) ^ ((1 : ℝ) / 2 - 1) * (-1)) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x (hasDerivAt_one_sub x))
    have heq : (fun y : ℝ => (1 - y) ^ ((1 : ℝ) / 2)) =ᶠ[nhds x] η := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (hη_eq hy).symm
    rw [(heq.hasDerivAt_iff.mp h1).deriv]
    norm_num
  have hd2 : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      iteratedDeriv 2 η x = -(1 / 4 : ℝ) * (1 - x) ^ (-(3 : ℝ) / 2) := by
    intro x hx
    rw [iteratedDeriv_two_eq]
    have hpos : 0 < 1 - x := sub_pos.mpr hx.2
    have h1 : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * (1 - y) ^ (-(1 : ℝ) / 2))
        (-(1 / 2 : ℝ) * ((-(1 : ℝ) / 2) * (1 - x) ^ (-(1 : ℝ) / 2 - 1) * (-1))) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x (hasDerivAt_one_sub x)).const_mul _
    refine deriv_on_Ioo_eq hx (fun _ hy => hd1 hy) ?_
    convert h1 using 1; norm_num; ring
  have hconc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 η x < 0 := by
    intro x hx
    rw [hd2 hx]
    have hpos : 0 < (1 - x) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _
    linarith
  have hlim0 : Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 2)) := by
    have hcont : ContinuousAt (fun x : ℝ => -(1 / 2 : ℝ) * (1 - x) ^ (-(1 : ℝ) / 2)) 0 :=
      continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))
    have h0 : Filter.Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * (1 - x) ^ (-(1 : ℝ) / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 2)) := by
      have h : Filter.Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * (1 - x) ^ (-(1 : ℝ) / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2 : ℝ) * (1 - 0) ^ (-(1 : ℝ) / 2))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hval : -(1 / 2 : ℝ) * (1 - 0) ^ (-(1 : ℝ) / 2) = -1 / 2 := by norm_num
      rwa [hval] at h
    refine h0.congr' ?_
    filter_upwards [mem_nhdsWithin_zero_Ioo] with x hx using (hd1 hx).symm
  have hnot_top : ¬ Filter.Tendsto (deriv η) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    intro htop
    have h1 := hlim0.eventually (Iio_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))
    have h2 := htop.eventually (Filter.eventually_ge_atTop (0 : ℝ))
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    linarith
  have hlim1 : Filter.Tendsto (deriv η) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
    have h_one_sub : Filter.Tendsto (fun y : ℝ => 1 - y)
        (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun y : ℝ => 1 - y) := continuous_const.sub continuous_id
        have h1 : Filter.Tendsto (fun y : ℝ => 1 - y) (nhds 1) (nhds (1 - 1)) := hcont.tendsto 1
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1)
        change 0 < 1 - y; linarith
    have hpow_top : Filter.Tendsto (fun t : ℝ => t ^ (-(1 : ℝ) / 2))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have hhalf : Filter.Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : Filter.Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 2)) (nhds 0)
              (nhds ((0 : ℝ) ^ ((1 : ℝ) / 2))) :=
            (Real.continuous_rpow_const (by norm_num)).tendsto 0
          rw [Real.zero_rpow (by norm_num)] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact Real.rpow_pos_of_pos ht _
      have hinv := tendsto_inv_nhdsGT_zero.comp hhalf
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change (t ^ ((1 : ℝ) / 2))⁻¹ = t ^ (-(1 : ℝ) / 2)
      rw [← Real.rpow_neg ht.le, neg_div]
    have hmul : Filter.Tendsto (fun y : ℝ => -(1 / 2 : ℝ) * (1 - y) ^ (-(1 : ℝ) / 2))
        (nhdsWithin 1 (Set.Iio 1)) Filter.atBot :=
      (Filter.tendsto_const_mul_atBot_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0)).mpr
        (hpow_top.comp h_one_sub)
    refine hmul.congr' ?_
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds zero_lt_one))
        self_mem_nhdsWithin
    filter_upwards [hIoo] with x hx using (hd1 hx).symm
  have hSSC : IsSSCRegularizer (arimotoReg η) :=
    (isSSCRegularizer_arimotoReg_iff_of_concave hC2 (fun x hx => (hconc x hx).le)).mpr
      ⟨fun x hx => add_neg (hconc x hx) (hconc (1 - x) (one_sub_mem_Ioo hx)), Or.inr hlim1⟩
  exact ⟨hC2, hconc, hSSC, hlim0, hnot_top, hlim1⟩

/-- **Counterexample to the weak-concavity claim in Example A.2**: the concave function
$\eta(x) = 0$ (and more generally any $\eta \in \mathcal{C}^2((0, 1))$ with $\eta'' \le 0$ and
$\eta''(1/2) = 0$, such as the piecewise counterexample with $\lim_{x \to 0^+} \eta'(x) = +\infty$
in `README.md#formalization-notes`) satisfies $r''(1/2) = 0$, so `arimotoReg η` fails
`IsSSCRegularizer`. -/
theorem arimoto_zero_counterexample :
    let η : ℝ → ℝ := fun _ => 0
    ContDiffOn ℝ 2 η (Set.Ioo 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 η x ≤ 0) ∧
    iteratedDeriv 2 (auxReg (arimotoReg η)) (1 / 2) = 0 ∧
    ¬ IsSSCRegularizer (arimotoReg η) := by
  dsimp only
  have hC2 : ContDiffOn ℝ 2 (fun _ : ℝ => (0 : ℝ)) (Set.Ioo 0 1) := contDiffOn_const
  have h2 : ∀ x : ℝ, iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) x = 0 := fun x => by
    rw [iteratedDeriv_two_eq]; simp
  refine ⟨hC2, fun x _ => (h2 x).le, ?_, ?_⟩
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [iteratedDeriv_two_auxReg_arimotoReg hC2 hhalf, h2, h2]; ring
  · intro hSSC
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hpos := hSSC.iteratedDeriv_two_auxReg_pos hhalf
    rw [iteratedDeriv_two_auxReg_arimotoReg hC2 hhalf, h2, h2] at hpos
    linarith

/-- Log-barrier regularizer $R(x, y) = -\log x - \log y$, obtained as the Arimoto regularizer for
$\eta(x) = \log x$. -/
noncomputable def logBarrierReg (p : ℝ × ℝ) : ℝ :=
  arimotoReg Real.log p

theorem logBarrierReg_def (p : ℝ × ℝ) :
    logBarrierReg p = arimotoReg Real.log p := rfl

@[simp, grind =]
theorem logBarrierReg_apply (p : ℝ × ℝ) :
    logBarrierReg p = -Real.log p.1 - Real.log p.2 := by
  simp only [logBarrierReg_def, arimotoReg_apply, arimotoEntropy_apply]; ring

/-- One-dimensional restriction of the log-barrier regularizer:
$r(x) = -\log x - \log(1 - x)$. -/
theorem auxReg_logBarrierReg (x : ℝ) :
    auxReg logBarrierReg x = -Real.log x - Real.log (1 - x) := by
  simp [auxReg_apply]

private theorem contDiffOn_log_Ioo {n : WithTop ℕ∞} :
    ContDiffOn ℝ n Real.log (Set.Ioo 0 1) :=
  Real.contDiffOn_log.mono fun _ hx => hx.1.ne'

/-- Derivative of `auxReg logBarrierReg` on $(0, 1)$:
$r'(x) = -\frac{1}{x} + \frac{1}{1 - x}$. -/
theorem deriv_auxReg_logBarrierReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg logBarrierReg) x = -1 / x + 1 / (1 - x) := by
  change deriv (auxReg (arimotoReg Real.log)) x = -1 / x + 1 / (1 - x)
  rw [deriv_auxReg_arimotoReg contDiffOn_log_Ioo hx, Real.deriv_log, Real.deriv_log]
  ring

/-- Link map $\Psi(x) = -r'(x)$ for the log-barrier regularizer on $(0, 1)$:
$\Psi(x) = \frac{1}{x} - \frac{1}{1 - x}$. -/
theorem psiOf_logBarrierReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf logBarrierReg x = 1 / x - 1 / (1 - x) := by
  rw [psiOf_apply, deriv_auxReg_logBarrierReg hx]; ring

/-- Second derivative of `auxReg logBarrierReg` on $(0, 1)$:
$r''(x) = \frac{1}{x^2} + \frac{1}{(1 - x)^2}$. -/
theorem iteratedDeriv_two_auxReg_logBarrierReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (auxReg logBarrierReg) x = 1 / x ^ 2 + 1 / (1 - x) ^ 2 := by
  rw [iteratedDeriv_two_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_auxReg_logBarrierReg hy) ?_
  have h1 := hasDerivAt_const_div_pow (-1) 1 hx.1.ne'
  have h2 := hasDerivAt_const_div_one_sub_pow 1 1 (sub_pos.mpr hx.2).ne'
  simp only [pow_one, Nat.cast_one] at h1 h2
  exact (h1.add h2).congr_deriv (by ring)

/-- First derivative of $\Psi$ for the log-barrier regularizer on $(0, 1)$:
$\Psi'(x) = -\frac{1}{x^2} - \frac{1}{(1 - x)^2}$. -/
theorem deriv_psiOf_logBarrierReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (psiOf logBarrierReg) x = -1 / x ^ 2 - 1 / (1 - x) ^ 2 := by
  rw [IsSSCRegularizer.deriv_psiOf, iteratedDeriv_two_auxReg_logBarrierReg hx]; ring

/-- Second derivative of $\Psi$ for the log-barrier regularizer on $(0, 1)$:
$\Psi''(x) = \frac{2}{x^3} - \frac{2}{(1 - x)^3}$. -/
theorem iteratedDeriv_two_psiOf_logBarrierReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (psiOf logBarrierReg) x = 2 / x ^ 3 - 2 / (1 - x) ^ 3 := by
  rw [iteratedDeriv_two_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_psiOf_logBarrierReg hy) ?_
  have h1 := hasDerivAt_const_div_pow (-1) 2 hx.1.ne'
  have h2 := hasDerivAt_const_div_one_sub_pow 1 2 (sub_pos.mpr hx.2).ne'
  exact (h1.sub h2).congr_deriv (by push_cast; ring)

/-- Third derivative of $\Psi$ for the log-barrier regularizer on $(0, 1)$:
$\Psi'''(x) = -\frac{6}{x^4} - \frac{6}{(1 - x)^4}$. -/
theorem iteratedDeriv_three_psiOf_logBarrierReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 3 (psiOf logBarrierReg) x = -6 / x ^ 4 - 6 / (1 - x) ^ 4 := by
  rw [iteratedDeriv_three_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => iteratedDeriv_two_psiOf_logBarrierReg hy) ?_
  have h1 := hasDerivAt_const_div_pow 2 3 hx.1.ne'
  have h2 := hasDerivAt_const_div_one_sub_pow 2 3 (sub_pos.mpr hx.2).ne'
  exact (h1.sub h2).congr_deriv (by push_cast; ring)

/-- Strict negativity of the third derivative $\Psi'''(x) < 0$ on $(0, 1)$ for the log-barrier
regularizer. -/
theorem iteratedDeriv_three_psiOf_logBarrierReg_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 3 (psiOf logBarrierReg) x < 0 := by
  rw [iteratedDeriv_three_psiOf_logBarrierReg hx]
  have hx0 : 0 < x := hx.1
  have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2
  have h1 : -6 / x ^ 4 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have h2 : 0 < 6 / (1 - x) ^ 4 := by positivity
  linarith

/-- The log-barrier regularizer belongs to $\mathbf{SSC}$. -/
theorem isSSCRegularizer_logBarrierReg : IsSSCRegularizer logBarrierReg := by
  refine isSSCRegularizer_arimotoReg_of_tendsto_atTop contDiffOn_log_Ioo ?_ ?_
  · intro x hx
    rw [iteratedDeriv_two_eq, Real.deriv_log', deriv_inv]
    have hx0 : 0 < x := hx.1
    exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))
  · rw [Real.deriv_log']
    exact tendsto_inv_nhdsGT_zero

/-! ### Havrda–Charvát–Tsallis (HCT) Entropies and Euclidean Non-Example -/

/-- Two-strategy Havrda–Charvát–Tsallis entropy of degree $q$:
$H_q(x, y) = \frac{1}{1 - q}(x^q + y^q - 1)$ for $q \neq 1$, and $H_1(x, y) = H_S(x, y)$. -/
noncomputable def hctEntropy (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  if q = 1 then shannonEntropy p else (1 / (1 - q)) * (p.1 ^ q + p.2 ^ q - 1)

theorem hctEntropy_def (q : ℝ) (p : ℝ × ℝ) :
    hctEntropy q p =
      if q = 1 then shannonEntropy p else (1 / (1 - q)) * (p.1 ^ q + p.2 ^ q - 1) := rfl

theorem hctEntropy_of_ne_one {q : ℝ} (hq : q ≠ 1) (p : ℝ × ℝ) :
    hctEntropy q p = (1 / (1 - q)) * (p.1 ^ q + p.2 ^ q - 1) := by
  simp [hctEntropy_def, hq]

@[simp, grind =]
theorem hctEntropy_one (p : ℝ × ℝ) :
    hctEntropy 1 p = shannonEntropy p := by
  simp [hctEntropy_def]

/-- Negative Havrda–Charvát–Tsallis entropy regularizer $R_q(x, y) = -H_q(x, y)$. -/
noncomputable def hctReg (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  -hctEntropy q p

theorem hctReg_def (q : ℝ) (p : ℝ × ℝ) : hctReg q p = -hctEntropy q p := rfl

@[simp, grind =]
theorem hctReg_apply (q : ℝ) (p : ℝ × ℝ) : hctReg q p = -hctEntropy q p := rfl

theorem hctReg_of_ne_one {q : ℝ} (hq : q ≠ 1) (p : ℝ × ℝ) :
    hctReg q p = (1 / (q - 1)) * (p.1 ^ q + p.2 ^ q - 1) := by
  rw [hctReg_def, hctEntropy_of_ne_one hq, ← neg_sub q 1, div_neg]; ring

theorem hctReg_one (p : ℝ × ℝ) : hctReg 1 p = shannonReg p := by simp

/-- One-dimensional restriction of the Havrda–Charvát–Tsallis regularizer for $q \neq 1$:
$r(x) = \frac{1}{q - 1}(x^q + (1 - x)^q - 1)$. -/
theorem auxReg_hctReg {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    auxReg (hctReg q) x = (1 / (q - 1)) * (x ^ q + (1 - x) ^ q - 1) := by
  rw [auxReg_apply, hctReg_of_ne_one hq]

/-- Equivalent form of the one-dimensional Havrda–Charvát–Tsallis regularizer for $q \neq 1$:
$r(x) = \frac{1}{1 - q}(1 - x^q - (1 - x)^q)$. -/
theorem auxReg_hctReg_eq_one_sub {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    auxReg (hctReg q) x = (1 / (1 - q)) * (1 - x ^ q - (1 - x) ^ q) := by
  rw [auxReg_apply, hctReg_def, hctEntropy_of_ne_one hq]; ring

private theorem hasDerivAt_rpow_of_ne {x : ℝ} (hx : x ≠ 0) (p p' : ℝ) (hp : p - 1 = p') :
    HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ p') x := by
  rw [← hp]
  exact Real.hasDerivAt_rpow_const (Or.inl hx)

private theorem hasDerivAt_one_sub_rpow {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (p p' : ℝ)
    (hp : p - 1 = p') :
    HasDerivAt (fun y : ℝ => (1 - y) ^ p) (-p * (1 - x) ^ p') x := by
  rw [← hp]
  exact ((hasDerivAt_one_sub x).rpow_const
    (Or.inl (sub_pos.mpr hx.2).ne')).congr_deriv (by ring)

private theorem hasDerivAt_rpow_add_one_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (p p' : ℝ)
    (hp : p - 1 = p') :
    HasDerivAt (fun y : ℝ => y ^ p + (1 - y) ^ p) (p * (x ^ p' - (1 - x) ^ p')) x :=
  ((hasDerivAt_rpow_of_ne hx.1.ne' p p' hp).add
    (hasDerivAt_one_sub_rpow hx p p' hp)).congr_deriv (by ring)

private theorem hasDerivAt_rpow_sub_one_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (p p' : ℝ)
    (hp : p - 1 = p') :
    HasDerivAt (fun y : ℝ => y ^ p - (1 - y) ^ p) (p * (x ^ p' + (1 - x) ^ p')) x :=
  ((hasDerivAt_rpow_of_ne hx.1.ne' p p' hp).sub
    (hasDerivAt_one_sub_rpow hx p p' hp)).congr_deriv (by ring)

private theorem tendsto_rpow_sub_one_sub_nhdsGT_zero {q : ℝ} (hq1 : q < 1) :
    Filter.Tendsto (fun x : ℝ => x ^ (q - 1) - (1 - x) ^ (q - 1))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h1 := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hq1)
  have h2 : Filter.Tendsto (fun x : ℝ => (1 - x) ^ (q - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 0) ^ (q - 1))) :=
    (((continuous_const.sub continuous_id).continuousAt.rpow_const
      (Or.inl (by norm_num))).tendsto).mono_left nhdsWithin_le_nhds
  exact h1.atTop_add h2.neg

/-- Derivative of `auxReg (hctReg q)` for $q \neq 1$ and $x \in (0, 1)$:
$r'(x) = \frac{q}{q - 1}(x^{q - 1} - (1 - x)^{q - 1})$. -/
theorem hasDerivAt_auxReg_hctReg {q : ℝ} (hq : q ≠ 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxReg (hctReg q))
      ((q / (q - 1)) * (x ^ (q - 1) - (1 - x) ^ (q - 1))) x := by
  have h12 : HasDerivAt (fun y : ℝ => (1 / (q - 1)) * (y ^ q + (1 - y) ^ q - 1))
      ((q / (q - 1)) * (x ^ (q - 1) - (1 - x) ^ (q - 1))) x :=
    (((hasDerivAt_rpow_add_one_sub hx q (q - 1) rfl).sub_const 1).const_mul
      (1 / (q - 1))).congr_deriv (by ring)
  exact h12.congr_of_eventuallyEq (Filter.Eventually.of_forall (auxReg_hctReg hq))

/-- Explicit formula for `deriv (auxReg (hctReg q)) x` for $q \neq 1$ and $x \in (0, 1)$. -/
theorem deriv_auxReg_hctReg {q : ℝ} (hq : q ≠ 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg (hctReg q)) x = (q / (q - 1)) * (x ^ (q - 1) - (1 - x) ^ (q - 1)) :=
  (hasDerivAt_auxReg_hctReg hq hx).deriv

/-- Link map $\Psi(x) = -r'(x)$ for the Havrda–Charvát–Tsallis regularizer for $q \neq 1$ and
$x \in (0, 1)$: $\Psi(x) = \frac{q}{1 - q}(x^{q - 1} - (1 - x)^{q - 1})$. -/
theorem psiOf_hctReg {q : ℝ} (hq : q ≠ 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf (hctReg q) x = (q / (1 - q)) * (x ^ (q - 1) - (1 - x) ^ (q - 1)) := by
  rw [psiOf_apply, deriv_auxReg_hctReg hq hx, ← neg_sub q 1, div_neg]; ring

/-- Second derivative of `auxReg (hctReg q)` for $q \neq 1$ and $x \in (0, 1)$:
$r''(x) = q (x^{q - 2} + (1 - x)^{q - 2})$. -/
theorem iteratedDeriv_two_auxReg_hctReg {q : ℝ} (hq : q ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (auxReg (hctReg q)) x = q * (x ^ (q - 2) + (1 - x) ^ (q - 2)) := by
  rw [iteratedDeriv_two_eq]
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_auxReg_hctReg hq hy) ?_
  exact ((hasDerivAt_rpow_sub_one_sub hx (q - 1) (q - 2) (by ring)).const_mul
    (q / (q - 1))).congr_deriv (by field_simp [hqm1])

/-- First derivative of $\Psi$ for the Havrda–Charvát–Tsallis regularizer for $q \neq 1$ and
$x \in (0, 1)$: $\Psi'(x) = -q(x^{q - 2} + (1 - x)^{q - 2})$. -/
theorem deriv_psiOf_hctReg {q : ℝ} (hq : q ≠ 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (psiOf (hctReg q)) x = -q * (x ^ (q - 2) + (1 - x) ^ (q - 2)) := by
  rw [IsSSCRegularizer.deriv_psiOf, iteratedDeriv_two_auxReg_hctReg hq hx]; ring

/-- Second derivative of $\Psi$ for the Havrda–Charvát–Tsallis regularizer for $q \neq 1$ and
$x \in (0, 1)$: $\Psi''(x) = -q(q - 2)(x^{q - 3} - (1 - x)^{q - 3})$. -/
theorem iteratedDeriv_two_psiOf_hctReg {q : ℝ} (hq : q ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (psiOf (hctReg q)) x =
      -q * (q - 2) * (x ^ (q - 3) - (1 - x) ^ (q - 3)) := by
  rw [iteratedDeriv_two_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_psiOf_hctReg hq hy) ?_
  exact ((hasDerivAt_rpow_add_one_sub hx (q - 2) (q - 3) (by ring)).const_mul (-q)).congr_deriv
    (by ring)

/-- Third derivative of $\Psi$ for the Havrda–Charvát–Tsallis regularizer for $q \neq 1$ and
$x \in (0, 1)$: $\Psi'''(x) = -q(q - 2)(q - 3)(x^{q - 4} + (1 - x)^{q - 4})$. -/
theorem iteratedDeriv_three_psiOf_hctReg {q : ℝ} (hq : q ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 3 (psiOf (hctReg q)) x =
      -q * (q - 2) * (q - 3) * (x ^ (q - 4) + (1 - x) ^ (q - 4)) := by
  rw [iteratedDeriv_three_eq]
  refine deriv_on_Ioo_eq hx (fun _ hy => iteratedDeriv_two_psiOf_hctReg hq hy) ?_
  exact ((hasDerivAt_rpow_sub_one_sub hx (q - 3) (q - 4) (by ring)).const_mul
    (-q * (q - 2))).congr_deriv (by ring)

/-- For $q \in (0, 1)$ and $x \in (0, 1)$, the Havrda–Charvát–Tsallis link map satisfies
$\Psi'''(x) < 0$. -/
theorem iteratedDeriv_three_psiOf_hctReg_neg {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 3 (psiOf (hctReg q)) x < 0 := by
  rw [iteratedDeriv_three_psiOf_hctReg hq.2.ne hx]
  have h23 : 0 < (q - 2) * (q - 3) :=
    mul_pos_of_neg_of_neg (by linarith [hq.2]) (by linarith [hq.2])
  have hcoef : -q * (q - 2) * (q - 3) < 0 := by linarith [mul_pos hq.1 h23]
  have hsum : 0 < x ^ (q - 4) + (1 - x) ^ (q - 4) :=
    add_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  exact mul_neg_of_neg_of_pos hcoef hsum

/-- For all $q \in (0, 1]$, the Havrda–Charvát–Tsallis regularizer belongs to $\mathbf{SSC}$. -/
theorem isSSCRegularizer_hctReg {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    IsSSCRegularizer (hctReg q) := by
  rcases eq_or_lt_of_le hq.2 with rfl | hq1
  · rw [show hctReg 1 = shannonReg from funext hctReg_one]
    exact isSSCRegularizer_shannonReg
  · have hne : q ≠ 1 := hq1.ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show hctReg q = fun p : ℝ × ℝ => (1 / (q - 1)) * (p.1 ^ q + p.2 ^ q - 1) from
        funext (hctReg_of_ne_one hne)]
      have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.1 ^ q) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
        contDiffOn_fst.rpow_const_of_ne fun p hp => hp.1.1.ne'
      have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.2 ^ q) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
        contDiffOn_snd.rpow_const_of_ne fun p hp => hp.2.1.ne'
      exact contDiffOn_const.mul ((h1.add h2).sub contDiffOn_const)
    · intro x _ y _; simp only [hctReg_of_ne_one hne]; ring
    · intro x hx
      rw [iteratedDeriv_two_auxReg_hctReg hne hx]
      have hq0 : 0 < q := hq.1
      have hx1 : 0 < x ^ (q - 2) := Real.rpow_pos_of_pos hx.1 _
      have hx2 : 0 < (1 - x) ^ (q - 2) := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _
      positivity
    · have hcoef : q / (q - 1) < 0 := div_neg_of_pos_of_neg hq.1 (sub_neg.mpr hq1)
      have h_mul := (Filter.tendsto_const_mul_atBot_of_neg hcoef).mpr
        (tendsto_rpow_sub_one_sub_nhdsGT_zero hq1)
      refine h_mul.congr' ?_
      filter_upwards [mem_nhdsWithin_zero_Ioo] with x hx using (deriv_auxReg_hctReg hne hx).symm

/-- For $q > 1$, the derivative of `auxReg (hctReg q)` has the finite boundary limit
$\lim_{x \to 0^+} r'(x) = \frac{-q}{q - 1}$. -/
theorem tendsto_deriv_auxReg_hctReg_zero_of_one_lt {q : ℝ} (hq : 1 < q) :
    Filter.Tendsto (deriv (auxReg (hctReg q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-q / (q - 1))) := by
  have hne : q ≠ 1 := hq.ne'
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hcont : ContinuousAt
      (fun x : ℝ => (q / (q - 1)) * (x ^ (q - 1) - (1 - x) ^ (q - 1))) 0 :=
    continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inr hqm1.le)).sub
      ((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))))
  have h_lim : Filter.Tendsto
      (fun x : ℝ => (q / (q - 1)) * (x ^ (q - 1) - (1 - x) ^ (q - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-q / (q - 1))) := by
    have h0 : Filter.Tendsto
        (fun x : ℝ => (q / (q - 1)) * (x ^ (q - 1) - (1 - x) ^ (q - 1)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((q / (q - 1)) * ((0 : ℝ) ^ (q - 1) - (1 - 0) ^ (q - 1)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : (q / (q - 1)) * ((0 : ℝ) ^ (q - 1) - (1 - 0) ^ (q - 1)) = -q / (q - 1) := by
      rw [Real.zero_rpow hqm1.ne', sub_zero, Real.one_rpow]; ring
    rwa [hval] at h0
  refine h_lim.congr' ?_
  filter_upwards [mem_nhdsWithin_zero_Ioo] with x hx using (deriv_auxReg_hctReg hne hx).symm

/-- For $q > 1$, the Havrda–Charvát–Tsallis regularizer does not belong to $\mathbf{SSC}$ because
its derivative has a finite limit at $0^+$. -/
theorem not_isSSCRegularizer_hctReg_of_one_lt {q : ℝ} (hq : 1 < q) :
    ¬IsSSCRegularizer (hctReg q) := fun hR =>
  not_tendsto_atBot_of_tendsto_nhds (tendsto_deriv_auxReg_hctReg_zero_of_one_lt hq)
    hR.tendsto_deriv_auxReg_zero

/-- Squared Euclidean norm regularizer $R(x, y) = -H_2(x, y) = x^2 + y^2 - 1$, obtained from the
Havrda–Charvát–Tsallis family at $q = 2$. -/
noncomputable def euclideanReg (p : ℝ × ℝ) : ℝ :=
  hctReg 2 p

theorem euclideanReg_def (p : ℝ × ℝ) : euclideanReg p = hctReg 2 p := rfl

@[simp, grind =]
theorem euclideanReg_apply (p : ℝ × ℝ) :
    euclideanReg p = p.1 ^ 2 + p.2 ^ 2 - 1 := by
  rw [euclideanReg_def, hctReg_of_ne_one (by norm_num)]
  simp only [Real.rpow_two]; ring

/-- One-dimensional restriction of the Euclidean regularizer:
$r(x) = x^2 + (1 - x)^2 - 1$. -/
theorem auxReg_euclideanReg (x : ℝ) :
    auxReg euclideanReg x = x ^ 2 + (1 - x) ^ 2 - 1 := by
  simp [auxReg_apply]

/-- Derivative of `auxReg euclideanReg` on $(0, 1)$: $r'(x) = 4x - 2$. -/
theorem deriv_auxReg_euclideanReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg euclideanReg) x = 4 * x - 2 := by
  rw [show euclideanReg = hctReg 2 from rfl, deriv_auxReg_hctReg (by norm_num) hx]
  norm_num; ring

/-- Boundary limit $\lim_{x \to 0^+} r'(x) = -2$ for the Euclidean regularizer. -/
theorem tendsto_deriv_auxReg_euclideanReg_zero :
    Filter.Tendsto (deriv (auxReg euclideanReg)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2)) := by
  have h := tendsto_deriv_auxReg_hctReg_zero_of_one_lt (q := 2) (by norm_num)
  norm_num at h; exact h

/-- The Euclidean regularizer ($q = 2$) does not belong to $\mathbf{SSC}$. -/
theorem not_isSSCRegularizer_euclideanReg : ¬IsSSCRegularizer euclideanReg :=
  not_isSSCRegularizer_hctReg_of_one_lt (by norm_num)

/-! ### Rényi Entropies -/

/-- Two-strategy Rényi entropy of order $q$:
$H_q^R(x, y) = \frac{1}{1 - q} \log(x^q + y^q)$ for $q \neq 1$, and $H_1^R(x, y) = H_S(x, y)$. -/
noncomputable def renyiEntropy (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  if q = 1 then shannonEntropy p else (1 / (1 - q)) * Real.log (p.1 ^ q + p.2 ^ q)

theorem renyiEntropy_def (q : ℝ) (p : ℝ × ℝ) :
    renyiEntropy q p =
      if q = 1 then shannonEntropy p else (1 / (1 - q)) * Real.log (p.1 ^ q + p.2 ^ q) := rfl

theorem renyiEntropy_of_ne_one {q : ℝ} (hq : q ≠ 1) (p : ℝ × ℝ) :
    renyiEntropy q p = (1 / (1 - q)) * Real.log (p.1 ^ q + p.2 ^ q) := by
  simp [renyiEntropy_def, hq]

@[simp, grind =]
theorem renyiEntropy_one (p : ℝ × ℝ) :
    renyiEntropy 1 p = shannonEntropy p := by
  simp [renyiEntropy_def]

/-- Negative Rényi entropy regularizer $R_q^R(x, y) = -H_q^R(x, y)$. -/
noncomputable def renyiReg (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  -renyiEntropy q p

theorem renyiReg_def (q : ℝ) (p : ℝ × ℝ) : renyiReg q p = -renyiEntropy q p := rfl

@[simp, grind =]
theorem renyiReg_apply (q : ℝ) (p : ℝ × ℝ) : renyiReg q p = -renyiEntropy q p := rfl

theorem renyiReg_of_ne_one {q : ℝ} (hq : q ≠ 1) (p : ℝ × ℝ) :
    renyiReg q p = (1 / (q - 1)) * Real.log (p.1 ^ q + p.2 ^ q) := by
  rw [renyiReg_def, renyiEntropy_of_ne_one hq, ← neg_sub q 1, div_neg]; ring

theorem renyiReg_one (p : ℝ × ℝ) : renyiReg 1 p = shannonReg p := by simp

/-- One-dimensional restriction of the Rényi regularizer for $q \neq 1$:
$r(x) = \frac{1}{q - 1} \log(x^q + (1 - x)^q)$. -/
theorem auxReg_renyiReg {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    auxReg (renyiReg q) x = (1 / (q - 1)) * Real.log (x ^ q + (1 - x) ^ q) := by
  rw [auxReg_apply, renyiReg_of_ne_one hq]

/-- Derivative of `auxReg (renyiReg q)` for $q \neq 1$ and $x \in (0, 1)$:
$r'(x) = \frac{q}{q - 1} \cdot \frac{x^{q - 1} - (1 - x)^{q - 1}}{x^q + (1 - x)^q}$. -/
theorem hasDerivAt_auxReg_renyiReg {q : ℝ} (hq : q ≠ 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxReg (renyiReg q))
      ((q / (q - 1)) * ((x ^ (q - 1) - (1 - x) ^ (q - 1)) / (x ^ q + (1 - x) ^ q))) x := by
  have hsum_pos : 0 < x ^ q + (1 - x) ^ q :=
    add_pos (Real.rpow_pos_of_pos hx.1 q) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) q)
  have hlog : HasDerivAt (fun y : ℝ => (1 / (q - 1)) * Real.log (y ^ q + (1 - y) ^ q))
      ((q / (q - 1)) * ((x ^ (q - 1) - (1 - x) ^ (q - 1)) / (x ^ q + (1 - x) ^ q))) x :=
    (((hasDerivAt_rpow_add_one_sub hx q (q - 1) rfl).log hsum_pos.ne').const_mul
      (1 / (q - 1))).congr_deriv (by ring)
  exact hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall (auxReg_renyiReg hq))

/-- Explicit formula for `deriv (auxReg (renyiReg q)) x` for $q \neq 1$ and $x \in (0, 1)$. -/
theorem deriv_auxReg_renyiReg {q : ℝ} (hq : q ≠ 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxReg (renyiReg q)) x =
      (q / (q - 1)) * ((x ^ (q - 1) - (1 - x) ^ (q - 1)) / (x ^ q + (1 - x) ^ q)) :=
  (hasDerivAt_auxReg_renyiReg hq hx).deriv

/-- Link map $\Psi(x) = -r'(x)$ for the Rényi regularizer for $q \neq 1$ and $x \in (0, 1)$:
$\Psi(x) = \frac{q}{1 - q} \cdot \frac{x^{q - 1} - (1 - x)^{q - 1}}{x^q + (1 - x)^q}$. -/
theorem psiOf_renyiReg {q : ℝ} (hq : q ≠ 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf (renyiReg q) x =
      (q / (1 - q)) * ((x ^ (q - 1) - (1 - x) ^ (q - 1)) / (x ^ q + (1 - x) ^ q)) := by
  rw [psiOf_apply, deriv_auxReg_renyiReg hq hx, ← neg_sub q 1, div_neg]; ring

/-- Second derivative of `auxReg (renyiReg q)` for $q \neq 1$ and $x \in (0, 1)$. -/
theorem iteratedDeriv_two_auxReg_renyiReg {q : ℝ} (hq : q ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (auxReg (renyiReg q)) x =
      (q * (x ^ (q - 2) + (1 - x) ^ (q - 2)) * (x ^ q + (1 - x) ^ q) +
        (q ^ 2 / (1 - q)) * (x ^ (q - 1) - (1 - x) ^ (q - 1)) ^ 2) /
      (x ^ q + (1 - x) ^ q) ^ 2 := by
  rw [iteratedDeriv_two_eq]
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h1m_q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hsum_ne : x ^ q + (1 - x) ^ q ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hx.1 q) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) q)).ne'
  refine deriv_on_Ioo_eq hx (fun _ hy => deriv_auxReg_renyiReg hq hy) ?_
  have hu := hasDerivAt_rpow_sub_one_sub hx (q - 1) (q - 2) (by ring)
  have hv := hasDerivAt_rpow_add_one_sub hx q (q - 1) rfl
  exact ((hu.div hv hsum_ne).const_mul (q / (q - 1))).congr_deriv (by
    field_simp [hqm1, h1m_q, hsum_ne]; ring)

/-- Strict positivity of the second derivative $r''(x) > 0$ on $(0, 1)$ for the Rényi regularizer
with $q \in (0, 1)$. -/
theorem iteratedDeriv_two_auxReg_renyiReg_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv 2 (auxReg (renyiReg q)) x := by
  rw [iteratedDeriv_two_auxReg_renyiReg hq.2.ne hx]
  have hq0 : 0 < q := hq.1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq.2
  have ha1 : 0 < x ^ (q - 2) := Real.rpow_pos_of_pos hx.1 _
  have ha2 : 0 < (1 - x) ^ (q - 2) := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _
  have hb1 : 0 < x ^ q := Real.rpow_pos_of_pos hx.1 q
  have hb2 : 0 < (1 - x) ^ q := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) q
  positivity

/-- For all $q \in (0, 1]$, the Rényi regularizer belongs to $\mathbf{SSC}$. -/
theorem isSSCRegularizer_renyiReg {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    IsSSCRegularizer (renyiReg q) := by
  rcases eq_or_lt_of_le hq.2 with rfl | hq1
  · rw [show renyiReg 1 = shannonReg from funext renyiReg_one]
    exact isSSCRegularizer_shannonReg
  · have hne : q ≠ 1 := hq1.ne
    refine ⟨?_, ?_, fun _ hx => iteratedDeriv_two_auxReg_renyiReg_pos ⟨hq.1, hq1⟩ hx, ?_⟩
    · rw [show renyiReg q = fun p : ℝ × ℝ => (1 / (q - 1)) * Real.log (p.1 ^ q + p.2 ^ q) from
        funext (renyiReg_of_ne_one hne)]
      have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.1 ^ q) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
        contDiffOn_fst.rpow_const_of_ne fun p hp => hp.1.1.ne'
      have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.2 ^ q) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
        contDiffOn_snd.rpow_const_of_ne fun p hp => hp.2.1.ne'
      exact contDiffOn_const.mul ((h1.add h2).log fun p hp =>
        (add_pos (Real.rpow_pos_of_pos hp.1.1 q) (Real.rpow_pos_of_pos hp.2.1 q)).ne')
    · intro x _ y _; simp only [renyiReg_of_ne_one hne, add_comm]
    · have h_den : Filter.Tendsto (fun x : ℝ => (x ^ q + (1 - x) ^ q)⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hcont1 : ContinuousAt (fun x : ℝ => x ^ q) 0 :=
          continuousAt_id.rpow_const (Or.inr hq.1.le)
        have hcont2 : ContinuousAt (fun x : ℝ => (1 - x) ^ q) 0 :=
          (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))
        have hsum0 : (0 : ℝ) ^ q + (1 - 0) ^ q = 1 := by
          rw [Real.zero_rpow hq.1.ne', sub_zero, Real.one_rpow, zero_add]
        have hcont_sum : ContinuousAt (fun x : ℝ => x ^ q + (1 - x) ^ q) 0 := hcont1.add hcont2
        have hcont_inv : ContinuousAt (fun x : ℝ => (x ^ q + (1 - x) ^ q)⁻¹) 0 :=
          hcont_sum.inv₀ (by rw [hsum0]; exact one_ne_zero)
        have ht : Filter.Tendsto (fun x : ℝ => (x ^ q + (1 - x) ^ q)⁻¹)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (((0 : ℝ) ^ q + (1 - 0) ^ q)⁻¹)) :=
          hcont_inv.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hsum0, inv_one] at ht
      have h_quot : Filter.Tendsto
          (fun x : ℝ => (x ^ (q - 1) - (1 - x) ^ (q - 1)) / (x ^ q + (1 - x) ^ q))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        simp_rw [div_eq_mul_inv]
        exact (tendsto_rpow_sub_one_sub_nhdsGT_zero hq1).atTop_mul_pos zero_lt_one h_den
      have hcoef : q / (q - 1) < 0 := div_neg_of_pos_of_neg hq.1 (sub_neg.mpr hq1)
      have h_mul := (Filter.tendsto_const_mul_atBot_of_neg hcoef).mpr h_quot
      refine h_mul.congr' ?_
      filter_upwards [mem_nhdsWithin_zero_Ioo] with x hx using (deriv_auxReg_renyiReg hne hx).symm

end Papers.arxiv_2102_07974
