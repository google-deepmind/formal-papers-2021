module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Adi Shraibman, "Larger
   Corner-Free Sets from Better NOF Exactly-$N$ Protocols", arXiv:2102.00421,
   https://arxiv.org/abs/2102.00421. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00421.CarryCalculus
public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carry Entropy, Binary Entropy Integral, and Typical Carry Concentration

This module formalizes the entropy and typicality estimates of Section 2 of Linial and Shraibman
("Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols", `arXiv:2102.00421v2`) under
standard Lean axioms:

1. **Base-2 binary entropy and $\lambda = (\log_2 e)/2$**: `binEntropy2`, `linialShraibmanLambda`,
   modulus of continuity `abs_binEntropy2_sub_le_five_mul_sqrt`, FTC evaluation
   `integral_binEntropy2_zero_one`, non-asymptotic Riemann-sum error
   `abs_riemannSum_fin_binEntropy2_sub_le`, limit `tendsto_riemannSum_binEntropy2`, and numerical
   bounds `linialShraibmanLambda_bounds` and `linialShraibman_constant_bounds`.
2. **Subset tail cardinalities and uniform-subset Shannon entropy**: non-asymptotic bounds on
   $\{A \subseteq [s] : |A| \ge t\}$ and $\{A \subseteq [s] : |A| \le t\}$, two-sided slice bound
   `card_powerset_filter_Icc_le_real`, uniform-PMF entropy bounds, and the $t = 0$ counterexample.
3. **Conditional Shannon entropy of carry vectors**: `condEntropyRVReal_carryBool_coord_eq` and
   `condEntropyRVReal_carryBoolVec_le` ($H_2(C \mid Y) \le (\lambda + 5/\sqrt{q})\,d$).
4. **Explicit typical carry family and concentration on $[N]^2$**: `typicalCarryFinset`, bit
   budget `carryCodeBits`, cardinality bound `card_typicalCarryFinset_le_two_pow`, round-trip
   codec, asymptotic rate `carryCodeBits_eventually_le`, and Chebyshev pair concentration
   `sq_le_ten_mul_card_typical_pairs` on $[1, N]^2$ whenever $q^{d - 2} \le N$.
-/

public section

namespace Papers.arxiv_2102_00421

open MeasureTheory InformationTheory Filter

/-! ### Base-2 Binary Entropy, Integral $\lambda = (\log_2 e)/2$, and Riemann Sums -/

section BinaryEntropyIntegral

/-- Base-2 binary entropy function $h_2(u) = h(u) / \ln 2$. -/
noncomputable def binEntropy2 (u : ℝ) : ℝ := Real.binEntropy u / Real.log 2

/-- Definitional equality for `binEntropy2`. -/
lemma binEntropy2_def (u : ℝ) : binEntropy2 u = Real.binEntropy u / Real.log 2 := by rfl

/-- `binEntropy2 0 = 0`. -/
@[simp, grind =] lemma binEntropy2_zero : binEntropy2 0 = 0 := by simp [binEntropy2_def]

/-- `binEntropy2 1 = 0`. -/
@[simp, grind =] lemma binEntropy2_one : binEntropy2 1 = 0 := by simp [binEntropy2_def]

/-- `binEntropy2 2⁻¹ = 1`. -/
@[simp, grind =] lemma binEntropy2_two_inv : binEntropy2 2⁻¹ = 1 := by
  rw [binEntropy2_def, Real.binEntropy_two_inv, div_self (ne_of_gt (Real.log_pos one_lt_two))]

/-- Symmetry $h_2(1 - u) = h_2(u)$. -/
lemma binEntropy2_one_sub (u : ℝ) : binEntropy2 (1 - u) = binEntropy2 u := by
  rw [binEntropy2_def, binEntropy2_def, Real.binEntropy_one_sub]

/-- Nonnegativity of `binEntropy2` on `[0, 1]`. -/
lemma binEntropy2_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ binEntropy2 u :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (le_of_lt (Real.log_pos one_lt_two))

/-- Universal upper bound `binEntropy2 u ≤ 1`. -/
lemma binEntropy2_le_one (u : ℝ) : binEntropy2 u ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

/-- Continuity of `binEntropy2` on `ℝ`. -/
lemma binEntropy2_continuous : Continuous binEntropy2 :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-- `binEntropy2` is monotone on `[0, 1/2]`. -/
lemma binEntropy2_monoOn : MonotoneOn binEntropy2 (Set.Icc 0 2⁻¹) := fun _ ha _ hb hab ↦
  div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn ha hb hab)
    (le_of_lt (Real.log_pos one_lt_two))

/-- `binEntropy2` is antitone on `[1/2, 1]`. -/
lemma binEntropy2_antiOn : AntitoneOn binEntropy2 (Set.Icc 2⁻¹ 1) := fun _ ha _ hb hab ↦
  div_le_div_of_nonneg_right (Real.binEntropy_strictAntiOn.antitoneOn ha hb hab)
    (le_of_lt (Real.log_pos one_lt_two))

private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have hs : 0 < a + b := add_pos ha' hb'
  have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hs.le) (Set.mem_Ici.mpr le_rfl)
    (div_nonneg ha'.le hs.le) (div_nonneg hb'.le hs.le) (by field_simp)
  have h2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hs.le) (Set.mem_Ici.mpr le_rfl)
    (div_nonneg hb'.le hs.le) (div_nonneg ha'.le hs.le) (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.negMulLog_zero] at h1 h2
  rw [show a / (a + b) * (a + b) = a by field_simp] at h1
  rw [show b / (a + b) * (a + b) = b by field_simp] at h2
  linarith [show a / (a + b) * Real.negMulLog (a + b) + b / (a + b) * Real.negMulLog (a + b) =
    Real.negMulLog (a + b) by field_simp]

private lemma negMulLog_sub_le_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.negMulLog a - Real.negMulLog b ≤ b - a := by
  let g : ℝ → ℝ := Real.negMulLog + id
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (-Real.log t) t := fun t ht ↦ by
    convert (Real.hasDerivAt_negMulLog (ne_of_gt (lt_of_le_of_lt ha ht.1))).add
      (hasDerivAt_id t) using 1
    ring
  have hmono : MonotoneOn g (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (Real.continuous_negMulLog.add continuous_id).continuousOn
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hderiv t ht).deriv]
        linarith [Real.log_nonpos (lt_of_le_of_lt ha ht.1).le (ht.2.le.trans hb)])
  have hgab := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [g, Pi.add_apply, id_eq] at hgab; linarith

private lemma negMulLog_le_two_mul_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.negMulLog t ≤ 2 * Real.sqrt t := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
  have hlog : Real.log (1 / Real.sqrt t) ≤ 1 / Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
  rw [one_div, Real.log_inv, Real.log_sqrt ht'.le] at hlog
  have hmul := mul_le_mul_of_nonneg_left
    (show -Real.log t ≤ 2 * (Real.sqrt t)⁻¹ by linarith) ht'.le
  have hrhs : t * (2 * (Real.sqrt t)⁻¹) = 2 * Real.sqrt t := by
    have := Real.mul_self_sqrt ht'.le; field_simp [ne_of_gt hsq_pos]; linarith
  rw [Real.negMulLog, neg_mul]; linarith

/-- Explicit modulus of continuity for `binEntropy` on `[0, 1]`:
$|h(a) - h(b)| \le \mathrm{negMulLog}(|a - b|) + |a - b|$. -/
theorem abs_binEntropy_sub_le {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    |Real.binEntropy a - Real.binEntropy b| ≤ Real.negMulLog |a - b| + |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.binEntropy a), abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [show |a - b| = b - a by rw [abs_sub_comm, abs_of_nonneg hba]]
  have h1 := negMulLog_add_le ha.1 hba; rw [add_sub_cancel] at h1
  have h2 := negMulLog_sub_le_sub ha.1 hab hb.2
  have h3 := negMulLog_add_le (sub_nonneg.mpr hb.2) hba
  rw [show 1 - b + (b - a) = 1 - a by ring] at h3
  have h4 := negMulLog_sub_le_sub (sub_nonneg.mpr hb.2) (by linarith : 1 - b ≤ 1 - a)
    (by linarith [ha.1])
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub a,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub b, abs_le]
  constructor <;> linarith

/-- Explicit Hölder-type modulus of continuity for `binEntropy2` on `[0, 1]`:
for all $a, b \in [0, 1]$ and $\delta \ge 0$ with $|a - b| \le \delta$,
$|h_2(a) - h_2(b)| \le 5\sqrt{\delta}$. -/
theorem abs_binEntropy2_sub_le_five_mul_sqrt {a b δ : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : |a - b| ≤ δ) :
    |binEntropy2 a - binEntropy2 b| ≤ 5 * Real.sqrt δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd0 : 0 ≤ |a - b| := abs_nonneg _
  have hd1 : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hsqrt_ge : |a - b| ≤ Real.sqrt |a - b| := by
    have hsq := Real.sqrt_le_sqrt (show |a - b| ^ 2 ≤ |a - b| by nlinarith)
    rwa [Real.sqrt_sq hd0] at hsq
  rw [binEntropy2_def, binEntropy2_def, ← sub_div, abs_div, abs_of_pos hlog2, div_le_iff₀ hlog2]
  have h3 : 3 * Real.sqrt δ ≤ 5 * Real.sqrt δ * Real.log 2 := by
    nlinarith [Real.sqrt_nonneg δ, Real.log_two_gt_d9]
  linarith [abs_binEntropy_sub_le ha hb, negMulLog_le_two_mul_sqrt hd0, Real.sqrt_le_sqrt hab]

/-- The Linial–Shraibman carry-entropy constant $\lambda = \frac{\log_2 e}{2}$. -/
noncomputable def linialShraibmanLambda : ℝ := Real.logb 2 (Real.exp 1) / 2

/-- Definitional equality for `linialShraibmanLambda`. -/
lemma linialShraibmanLambda_def : linialShraibmanLambda = Real.logb 2 (Real.exp 1) / 2 := by rfl

/-- Equivalent reciprocal-log expression $\lambda = \frac{1}{2 \ln 2}$. -/
theorem linialShraibmanLambda_eq_inv : linialShraibmanLambda = 1 / (2 * Real.log 2) := by
  rw [linialShraibmanLambda_def, Real.logb, Real.log_exp]; ring

/-- Positivity of `linialShraibmanLambda`. -/
theorem linialShraibmanLambda_pos : 0 < linialShraibmanLambda := by
  rw [linialShraibmanLambda_eq_inv]; have := Real.log_pos one_lt_two; positivity

/-- Exact integral $\int_0^1 (-u \ln u)\,du = \frac{1}{4}$. -/
theorem integral_negMulLog_zero_one : ∫ u in (0 : ℝ)..1, Real.negMulLog u = 1 / 4 := by
  let F : ℝ → ℝ := fun u ↦ u ^ 2 / 4 + u / 2 * Real.negMulLog u
  have hcont : ContinuousOn F (Set.Icc 0 1) := (((continuous_pow 2).div_const 4).add
    ((continuous_id.div_const 2).mul Real.continuous_negMulLog)).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Real.negMulLog u) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (u / 2) u := by
      convert (hasDerivAt_pow 2 u).div_const 4 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t / 2 * Real.negMulLog t)
        (1 / 2 * Real.negMulLog u + u / 2 * (-Real.log u - 1)) u :=
      ((hasDerivAt_id u).div_const 2).mul (Real.hasDerivAt_negMulLog (ne_of_gt hu.1))
    convert h1.add h2 using 1; rw [Real.negMulLog]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (Real.continuous_negMulLog.intervalIntegrable 0 1)]; simp [F]

/-- Exact integral $\int_0^1 h(u)\,du = \frac{1}{2}$ for natural-log binary entropy. -/
theorem integral_binEntropy_zero_one : ∫ u in (0 : ℝ)..1, Real.binEntropy u = 1 / 2 := by
  have hint2 : IntervalIntegrable (fun u ↦ Real.negMulLog (1 - u)) volume 0 1 :=
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub',
    intervalIntegral.integral_add (Real.continuous_negMulLog.intervalIntegrable 0 1) hint2,
    intervalIntegral.integral_comp_sub_left (f := Real.negMulLog) (a := 0) (b := 1) 1]
  simp [integral_negMulLog_zero_one]; norm_num

/-- Exact evaluation $\int_0^1 h_2(u)\,du = \lambda = \frac{\log_2 e}{2}$. -/
theorem integral_binEntropy2_zero_one :
    ∫ u in (0 : ℝ)..1, binEntropy2 u = linialShraibmanLambda := by
  rw [show binEntropy2 = fun u ↦ Real.binEntropy u / Real.log 2 from funext binEntropy2_def,
    intervalIntegral.integral_div, integral_binEntropy_zero_one, linialShraibmanLambda_eq_inv]; ring

/-- Non-asymptotic two-sided Riemann-sum error bound for `binEntropy2` on `Fin r`:
$\left|\frac{1}{r} \sum_{j=0}^{r-1} h_2\left(\frac{j+1}{r}\right) - \lambda\right|
\le \frac{5}{\sqrt{r}}$. -/
theorem abs_riemannSum_fin_binEntropy2_sub_le {r : ℕ} (hr : 0 < r) :
    |(1 / (r : ℝ)) * (∑ j : Fin r, binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / r)) -
        linialShraibmanLambda| ≤ 5 / Real.sqrt (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) / r
  have hsplit : linialShraibmanLambda =
      ∑ j ∈ Finset.range r, ∫ u in f j..f (j + 1), binEntropy2 u := by
    rw [← integral_binEntropy2_zero_one]
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := f) (n := r)
      (f := binEntropy2) (μ := volume) fun _ _ ↦ binEntropy2_continuous.intervalIntegrable _ _
    simpa [f, div_self hr_ne] using h.symm
  have hlen : ∀ j : ℕ, f (j + 1) - f j = 1 / (r : ℝ) := fun j ↦ by
    dsimp only [f]; push_cast; field_simp [hr_ne]; ring
  have hsum_eq : (1 / (r : ℝ)) * (∑ j : Fin r, binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / r)) =
      ∑ j ∈ Finset.range r, ∫ _u in f j..f (j + 1), binEntropy2 (f (j + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ binEntropy2 (((j + 1 : ℕ) : ℝ) / r)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen j]
  rw [hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range r, ((∫ _u in f j..f (j + 1), binEntropy2 (f (j + 1))) -
          ∫ u in f j..f (j + 1), binEntropy2 u)|
      ≤ ∑ j ∈ Finset.range r, |(∫ _u in f j..f (j + 1), binEntropy2 (f (j + 1))) -
          ∫ u in f j..f (j + 1), binEntropy2 u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) * (5 * Real.sqrt (1 / (r : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hab : f j ≤ f (j + 1) := by linarith [hlen j, one_div_pos.mpr hr_pos]
        rw [← intervalIntegral.integral_sub intervalIntegrable_const
          (binEntropy2_continuous.intervalIntegrable _ _)]
        refine le_trans (intervalIntegral.abs_integral_le_integral_abs hab) ?_
        rw [show (1 / (r : ℝ)) * (5 * Real.sqrt (1 / (r : ℝ))) =
          ∫ _u in f j..f (j + 1), 5 * Real.sqrt (1 / (r : ℝ)) by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen j]]
        refine intervalIntegral.integral_mono_on hab
          ((continuous_const.sub binEntropy2_continuous).abs.intervalIntegrable _ _)
          intervalIntegrable_const fun u hu ↦ ?_
        have hfb1 : f (j + 1) ≤ 1 := by
          dsimp only [f]; rw [div_le_one hr_pos]
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hfa0 : 0 ≤ f j := div_nonneg (Nat.cast_nonneg _) hr_pos.le
        exact abs_binEntropy2_sub_le_five_mul_sqrt ⟨hfa0.trans hab, hfb1⟩
          ⟨hfa0.trans hu.1, hu.2.trans hfb1⟩
          (by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1, hlen j])
    _ = 5 / Real.sqrt (r : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_div zero_le_one,
          Real.sqrt_one]; field_simp [hr_ne]

/-- The left and right uniform Riemann sums of `binEntropy2` coincide because
$h_2(0) = h_2(1) = 0$. -/
theorem riemannSum_left_eq_right {r : ℕ} (hr : 0 < r) :
    (∑ j : Fin r, binEntropy2 ((j.1 : ℝ) / r)) =
      ∑ j : Fin r, binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / r) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ binEntropy2 ((j : ℝ) / r)),
    Fin.sum_univ_eq_sum_range (fun j ↦ binEntropy2 (((j + 1 : ℕ) : ℝ) / r))]
  have h1 := Finset.sum_range_succ (fun j ↦ binEntropy2 ((j : ℝ) / r)) r
  have h2 := Finset.sum_range_succ' (fun j ↦ binEntropy2 ((j : ℝ) / r)) r
  have hzero : binEntropy2 ((0 : ℕ) / (r : ℝ)) = 0 := by simp
  have hone : binEntropy2 ((r : ℝ) / (r : ℝ)) = 0 := by
    rw [div_self (Nat.cast_ne_zero.mpr (by omega))]; exact binEntropy2_one
  linarith

private lemma sum_Icc_one_binEntropy2_eq_fin (r : ℕ) :
    (∑ j ∈ Finset.Icc 1 r, binEntropy2 ((j : ℝ) / r)) =
      ∑ j : Fin r, binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / r) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ binEntropy2 (((j + 1 : ℕ) : ℝ) / r))]
  exact (Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ hab ↦ by omega)
    (fun b hb ↦ by
      simp only [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)).symm

/-- Non-asymptotic upper bound on the `Finset.Icc 1 r` Riemann sum:
$\frac{1}{r} \sum_{j=1}^r h_2(j/r) \le \lambda + \frac{5}{\sqrt{r}}$. -/
theorem riemannSum_binEntropy2_le {r : ℕ} (hr : 0 < r) :
    (1 / (r : ℝ)) * (∑ j ∈ Finset.Icc 1 r, binEntropy2 ((j : ℝ) / r)) ≤
      linialShraibmanLambda + 5 / Real.sqrt (r : ℝ) := by
  rw [sum_Icc_one_binEntropy2_eq_fin]
  linarith [(abs_le.mp (abs_riemannSum_fin_binEntropy2_sub_le hr)).2]

/-- Limit of the Riemann sums $\frac{1}{r} \sum_{j=1}^r h_2(j/r) \to \lambda$ as $r \to \infty$. -/
theorem tendsto_riemannSum_binEntropy2 :
    Tendsto (fun r : ℕ ↦ (1 / (r : ℝ)) * ∑ j ∈ Finset.Icc 1 r, binEntropy2 ((j : ℝ) / r))
      atTop (nhds linialShraibmanLambda) := by
  have hsq : Tendsto (fun r : ℕ ↦ Real.sqrt (r : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
      fun r ↦ (Real.sqrt_eq_rpow (r : ℝ)).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := (5 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsq))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  simp only [Real.norm_eq_abs, abs_abs, sum_Icc_one_binEntropy2_eq_fin]
  exact abs_riemannSum_fin_binEntropy2_sub_le (Nat.succ_le_iff.mp hr)

/-- Numerical interval $0.721 < \lambda < 0.722$ matching Section 2. -/
theorem linialShraibmanLambda_bounds :
    (721 : ℝ) / 1000 < linialShraibmanLambda ∧ linialShraibmanLambda < (722 : ℝ) / 1000 := by
  rw [linialShraibmanLambda_eq_inv]
  have hgt := Real.log_two_gt_d9; have hlt := Real.log_two_lt_d9
  have hpos : 0 < 2 * Real.log 2 := by linarith
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hpos]; linarith,
    by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith⟩

/-- Algebraic identity $2\sqrt{2\lambda} = 2\sqrt{\log_2 e}$. -/
theorem two_mul_sqrt_two_mul_lambda :
    2 * Real.sqrt (2 * linialShraibmanLambda) = 2 * Real.sqrt (Real.logb 2 (Real.exp 1)) := by
  rw [linialShraibmanLambda_def]; ring_nf

/-- Strict improvement over Alon–Shraibman: $2\sqrt{\log_2 e} < 2\sqrt{2}$. -/
theorem two_mul_sqrt_logb_exp_lt_two_mul_sqrt_two :
    2 * Real.sqrt (Real.logb 2 (Real.exp 1)) < 2 * Real.sqrt 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : Real.logb 2 (Real.exp 1) < 2 := by
    rw [Real.logb, Real.log_exp, div_lt_iff₀ hlog2]; linarith [Real.log_two_gt_d9]
  linarith [Real.sqrt_lt_sqrt (by rw [Real.logb, Real.log_exp]; positivity) hlt]

/-- Numerical bounds $2.4022 < 2\sqrt{\log_2 e} < 2.4023$ matching the main theorem statement. -/
theorem linialShraibman_constant_bounds :
    (24022 : ℝ) / 10000 < 2 * Real.sqrt (Real.logb 2 (Real.exp 1)) ∧
      2 * Real.sqrt (Real.logb 2 (Real.exp 1)) < (24023 : ℝ) / 10000 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgt := Real.log_two_gt_d9; have hlt := Real.log_two_lt_d9
  rw [show Real.logb 2 (Real.exp 1) = 1 / Real.log 2 by rw [Real.logb, Real.log_exp]]
  constructor
  · have h1 := Real.sqrt_lt_sqrt (by positivity)
      (show ((12011 : ℝ) / 10000) ^ 2 < 1 / Real.log 2 by rw [lt_div_iff₀ hlog2]; nlinarith)
    rw [Real.sqrt_sq (by norm_num)] at h1; linarith
  · have h1 := Real.sqrt_lt_sqrt (by positivity)
      (show 1 / Real.log 2 < ((24023 : ℝ) / 20000) ^ 2 by rw [div_lt_iff₀ hlog2]; nlinarith)
    rw [Real.sqrt_sq (by norm_num)] at h1; linarith

end BinaryEntropyIntegral

/-! ### Subset Tail Cardinalities and Uniform-Subset Shannon Entropy -/

section SubsetTailEntropy

/-- Number of $k$-element subsets of `Fin s` equals `s.choose k`. -/
theorem card_filter_card_eq (s k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin s))).filter fun A ↦ A.card = k).card = s.choose k := by
  rw [show ((Finset.univ : Finset (Finset (Fin s))).filter fun A ↦ A.card = k) =
    (Finset.univ : Finset (Fin s)).powersetCard k by ext A; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_powerset_filter_pred_le_real {α : Type*} (B : Finset α) (P : ℕ → Prop)
    [DecidablePred P] (M : ℝ) (hM : ∀ k, P k → k ≤ B.card → (B.card.choose k : ℝ) ≤ M)
    (hM0 : 0 ≤ M) :
    ((B.powerset.filter fun A ↦ P A.card).card : ℝ) ≤ ((B.card : ℝ) + 1) * M := by
  classical
  have hpart : (B.powerset.filter fun A ↦ P A.card) ⊆
      (Finset.range (B.card + 1)).biUnion fun k ↦
        if P k then B.powersetCard k else ∅ := fun A hA ↦ by
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card hA.1)),
      by simp only [hA.2, ↓reduceIte, Finset.mem_powersetCard]; exact ⟨hA.1, trivial⟩⟩
  have hnat : (B.powerset.filter fun A ↦ P A.card).card ≤
      ∑ k ∈ Finset.range (B.card + 1), if P k then B.card.choose k else 0 :=
    (Finset.card_le_card hpart).trans (Finset.card_biUnion_le.trans (le_of_eq
      (Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [Finset.card_powersetCard])))
  calc ((B.powerset.filter fun A ↦ P A.card).card : ℝ)
      ≤ ∑ k ∈ Finset.range (B.card + 1), (if P k then (B.card.choose k : ℝ) else 0) := by
          simpa [apply_ite] using (Nat.cast_le (α := ℝ)).mpr hnat
    _ ≤ ∑ _k ∈ Finset.range (B.card + 1), M := Finset.sum_le_sum fun k hk ↦ by
          split_ifs with hP
          · exact hM k hP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          · exact hM0
    _ = ((B.card : ℝ) + 1) * M := by simp

/-- General two-sided cardinality slice bound on `B.powerset`: if every $\binom{|B|}{k} \le M$
for $k \in [t_{\mathrm{lo}}, t_{\mathrm{hi}}] \cap [0, |B|]$, then the number of subsets of `B`
with cardinality in $[t_{\mathrm{lo}}, t_{\mathrm{hi}}]$ is at most $(|B| + 1) M$. -/
theorem card_powerset_filter_Icc_le_real {α : Type*} (B : Finset α) (t_lo t_hi : ℕ) (M : ℝ)
    (hM : ∀ k, t_lo ≤ k → k ≤ t_hi → k ≤ B.card → (B.card.choose k : ℝ) ≤ M) (hM0 : 0 ≤ M) :
    ((B.powerset.filter fun A ↦ t_lo ≤ A.card ∧ A.card ≤ t_hi).card : ℝ) ≤
      ((B.card : ℝ) + 1) * M :=
  card_powerset_filter_pred_le_real B (fun k ↦ t_lo ≤ k ∧ k ≤ t_hi) M
    (fun k h hk ↦ hM k h.1 h.2 hk) hM0

private lemma choose_le_choose_of_half_le {s t k : ℕ} (hhalf : s ≤ 2 * t) (htk : t ≤ k) :
    s.choose k ≤ s.choose t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htk; clear htk
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : s.choose (t + m + 1) * (t + m + 1) ≤ s.choose (t + m) * (t + m + 1) := by
      rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega)
    exact (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)).trans ih

/-- Upper-tail subset count bound: when $s \le 2t$, the number of subsets of `Fin s` of
cardinality $\ge t$ is at most $(s + 1)\binom{s}{t}$. -/
theorem card_filter_card_ge_le {s t : ℕ} (hhalf : s ≤ 2 * t) :
    ((Finset.univ : Finset (Finset (Fin s))).filter fun A ↦ t ≤ A.card).card ≤
      (s + 1) * s.choose t := by
  rw [show ((Finset.univ : Finset (Finset (Fin s))).filter fun A ↦ t ≤ A.card) =
      (Finset.univ : Finset (Fin s)).powerset.filter fun A ↦ t ≤ A.card ∧ A.card ≤ s by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_powerset, Finset.subset_univ,
      true_and]; exact (and_iff_left (by simpa using A.card_le_univ)).symm]
  have hreal := card_powerset_filter_Icc_le_real (Finset.univ : Finset (Fin s)) t s
    (s.choose t : ℝ) (fun k htk _ _ ↦ by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast choose_le_choose_of_half_le hhalf htk) (Nat.cast_nonneg _)
  simp only [Finset.card_univ, Fintype.card_fin] at hreal; exact_mod_cast hreal

/-- Lower-tail subset count bound: when $2t \le s$, the number of subsets of `Fin s` of
cardinality $\le t$ is at most $(s + 1)\binom{s}{t}$. -/
theorem card_filter_card_le_le {s t : ℕ} (hhalf : 2 * t ≤ s) :
    ((Finset.univ : Finset (Finset (Fin s))).filter fun A ↦ A.card ≤ t).card ≤
      (s + 1) * s.choose t := by
  rw [show ((Finset.univ : Finset (Finset (Fin s))).filter fun A ↦ A.card ≤ t) =
      (Finset.univ : Finset (Fin s)).powerset.filter fun A ↦ 0 ≤ A.card ∧ A.card ≤ t by
    ext A; simp]
  have hreal := card_powerset_filter_Icc_le_real (Finset.univ : Finset (Fin s)) 0 t
    (s.choose t : ℝ) (fun k _ hkt hk ↦ by
      simp only [Finset.card_univ, Fintype.card_fin] at hk ⊢
      rw [← Nat.choose_symm hk, ← Nat.choose_symm (by omega : t ≤ s)]
      exact_mod_cast choose_le_choose_of_half_le (s := s) (t := s - t) (k := s - k)
        (by omega) (by omega)) (Nat.cast_nonneg _)
  simp only [Finset.card_univ, Fintype.card_fin] at hreal; exact_mod_cast hreal

/-- Base-2 Shannon entropy of a uniform distribution on a nonempty `Finset` equals
`logb 2 F.card`. -/
theorem pmfShannonEntropyReal_uniform_finset {α : Type*} (F : Finset α) [Nonempty ↥F] :
    pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 = Real.logb 2 (F.card : ℝ) := by
  rw [(pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ↥F)).mpr rfl, Fintype.card_coe,
    Real.logb]

private lemma pmfShannonEntropyReal_uniform_subset_bounds_of_card {s t : ℕ} (hs : 0 < s)
    (ht : t ≤ s) (F : Finset (Finset (Fin s))) [Nonempty ↥F]
    (hlo : s.choose t ≤ F.card) (hhi : F.card ≤ (s + 1) * s.choose t) :
    (s : ℝ) * binEntropy2 ((t : ℝ) / s) - Real.logb 2 ((s : ℝ) + 1) ≤
        pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 ∧
      pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 ≤
        (s : ℝ) * binEntropy2 ((t : ℝ) / s) + Real.logb 2 ((s : ℝ) + 1) := by
  rw [pmfShannonEntropyReal_uniform_finset F]
  have hchoose_pos : (0 : ℝ) < (s.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := hchoose_pos.trans_le (by exact_mod_cast hlo)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  constructor
  · have h1 := Real.logb_le_logb_of_le one_lt_two hchoose_pos
      (by exact_mod_cast hlo : (s.choose t : ℝ) ≤ F.card)
    rw [binEntropy2_def]; linarith [Real.mul_binEntropy_sub_logb_le_logb_two_choose hs ht]
  · have h2 := Real.logb_le_logb_of_le one_lt_two hF_pos
      (by exact_mod_cast hhi : (F.card : ℝ) ≤ ((s : ℝ) + 1) * (s.choose t : ℝ))
    rw [Real.logb_mul (ne_of_gt hs1_pos) (ne_of_gt hchoose_pos)] at h2
    rw [binEntropy2_def]; linarith [Real.logb_two_choose_le_mul_binEntropy hs ht]

/-- Two-sided base-2 Shannon entropy bounds for uniformly sampled subsets of `Fin s` of
cardinality $\ge t$ when $0 < s$, $t \le s$, and $s \le 2t$. -/
theorem pmfShannonEntropyReal_uniform_subset_ge_bounds {s t : ℕ} (hs : 0 < s) (ht : t ≤ s)
    (hhalf : s ≤ 2 * t) :
    let F : Finset (Finset (Fin s)) := Finset.univ.filter fun A ↦ t ≤ A.card
    have : Nonempty ↥F := ⟨⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using ht⟩⟩⟩
    (s : ℝ) * binEntropy2 ((t : ℝ) / s) - Real.logb 2 ((s : ℝ) + 1) ≤
        pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 ∧
      pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 ≤
        (s : ℝ) * binEntropy2 ((t : ℝ) / s) + Real.logb 2 ((s : ℝ) + 1) := by
  intro F hne
  refine pmfShannonEntropyReal_uniform_subset_bounds_of_card hs ht F ?_
    (card_filter_card_ge_le hhalf)
  rw [← card_filter_card_eq s t]; exact Finset.card_le_card fun A hA ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hA).2; omega⟩

/-- Two-sided base-2 Shannon entropy bounds for uniformly sampled subsets of `Fin s` of
cardinality $\le t$ when $0 < s$ and $2t \le s$. -/
theorem pmfShannonEntropyReal_uniform_subset_le_bounds {s t : ℕ} (hs : 0 < s)
    (hhalf : 2 * t ≤ s) :
    let F : Finset (Finset (Fin s)) := Finset.univ.filter fun A ↦ A.card ≤ t
    have : Nonempty ↥F := ⟨⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
    (s : ℝ) * binEntropy2 ((t : ℝ) / s) - Real.logb 2 ((s : ℝ) + 1) ≤
        pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 ∧
      pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 ≤
        (s : ℝ) * binEntropy2 ((t : ℝ) / s) + Real.logb 2 ((s : ℝ) + 1) := by
  intro F hne
  refine pmfShannonEntropyReal_uniform_subset_bounds_of_card hs (by omega) F ?_
    (card_filter_card_le_le hhalf)
  rw [← card_filter_card_eq s t]; exact Finset.card_le_card fun A hA ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hA).2; omega⟩

/-- Boundary counterexample to the unrestricted `s ≥ t ≥ 0` uniform-subset entropy claim:
at $t = 0$, every subset of `Fin s` has cardinality $\ge 0$, so the uniform base-2 entropy is $s$,
whereas $s \cdot h_2(0 / s) = 0$. -/
theorem exists_uniform_subset_ge_zero_entropy_counterexample {s : ℕ} (hs : 0 < s) :
    let F : Finset (Finset (Fin s)) := Finset.univ.filter fun A ↦ 0 ≤ A.card
    have : Nonempty ↥F := ⟨⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩⟩
    pmfShannonEntropyReal (PMF.uniformFintype ↥F) / Real.log 2 = (s : ℝ) ∧
      (s : ℝ) * binEntropy2 ((0 : ℝ) / s) = 0 ∧ (0 : ℝ) < (s : ℝ) := by
  intro F hne; rw [pmfShannonEntropyReal_uniform_finset F]
  have hcard : F.card = 2 ^ s := by
    rw [show F = Finset.univ by ext A; simp [F], Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  refine ⟨?_, by simp, Nat.cast_pos.mpr hs⟩
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

end SubsetTailEntropy

/-! ### Conditional Shannon Entropy of Base-$q$ Carry Vectors -/

section ConditionalCarryEntropy

private lemma condEntropyRVReal_pi_fin_le {Ω Y : Type*} [MeasurableSpace Ω]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ {d : ℕ} (U : Ω → Fin d → Bool) (V : Ω → Y),
      (∀ i : Fin d, AEMeasurable (fun ω ↦ U ω i) P) → AEMeasurable V P →
      condEntropyRVReal U V P ≤ ∑ i : Fin d, condEntropyRVReal (fun ω ↦ U ω i) V P
  | 0, U, V, _, hV => by
    rw [show U = fun _ ↦ Fin.elim0 by funext ω i; exact Fin.elim0 i,
      condEntropyRVReal_const_left Fin.elim0 hV, Finset.univ_eq_empty, Finset.sum_empty]
  | d + 1, U, V, hU, hV => by
    let e : (Fin (d + 1) → Bool) ≃ᵐ Bool × (Fin d → Bool) :=
      ⟨(Fin.snocEquiv (fun _ : Fin (d + 1) ↦ Bool)).symm,
        Measurable.of_discrete, Measurable.of_discrete⟩
    have htail : AEMeasurable (fun ω (j : Fin d) ↦ U ω j.castSucc) P :=
      AEMeasurable.of_eval fun j ↦ hU j.castSucc
    have heq := condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hV
    rw [show e ∘ U = fun ω ↦ (U ω (Fin.last d), fun j : Fin d ↦ U ω j.castSucc) by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]] at heq
    rw [← heq, condEntropyRVReal_prod_left (hU (Fin.last d)) htail hV, Fin.sum_univ_castSucc]
    linarith [condEntropyRVReal_prod_right_le (hU (Fin.last d)) htail hV,
      condEntropyRVReal_pi_fin_le (fun ω j ↦ U ω j.castSucc) V (fun j ↦ hU j.castSucc) hV]

private lemma uniformFintype_toMeasure_real {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : Finset α) :
    (PMF.uniformFintype α).toMeasure.real (S : Set α) = (S.card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Measure.real, PMF.toMeasure_apply_finset]
  simp only [PMF.uniformFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private lemma card_fin_mod_eq {q d k : ℕ} (hq : 0 < q) (hk : k ≤ d) (v : Fin (q ^ k)) :
    ((Finset.univ : Finset (Fin (q ^ d))).filter fun x ↦ x.1 % q ^ k = v.1).card =
      q ^ (d - k) := by
  have hqd : q ^ d = q ^ (d - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hqk_pos : 0 < q ^ k := pow_pos hq k
  simpa using Finset.card_bij
    (s := (Finset.univ : Finset (Fin (q ^ d))).filter fun x ↦ x.1 % q ^ k = v.1)
    (t := (Finset.univ : Finset (Fin (q ^ (d - k)))))
    (i := fun x _ ↦ ⟨x.1 / q ^ k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hqd]; exact x.2)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x hx y hy hEq ↦ by
      have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
      have hdiv : x.1 / q ^ k = y.1 / q ^ k := congrArg Fin.val hEq
      have h1 := Nat.div_add_mod x.1 (q ^ k); have h2 := Nat.div_add_mod y.1 (q ^ k)
      rw [hdiv] at h1; exact Fin.ext (by omega))
    (fun a _ ↦ ⟨⟨a.1 * q ^ k + v.1, by
        have := Nat.mul_le_mul_right (q ^ k) a.2; have := v.2; rw [hqd]; nlinarith⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
         rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.2],
      Fin.ext (by change (a.1 * q ^ k + v.1) / q ^ k = a.1
                  rw [mul_comm, Nat.mul_add_div hqk_pos, Nat.div_eq_of_lt v.2, add_zero])⟩)

private lemma card_fin_carryBool_true {q d k : ℕ} (hq : 0 < q) (hk : k ≤ d) (y : ℕ) :
    ((Finset.univ : Finset (Fin (q ^ d))).filter fun x ↦ carryBool q x.1 y k = true).card =
      (y % q ^ k) * q ^ (d - k) := by
  have hqk_pos : 0 < q ^ k := pow_pos hq k
  have hqd : q ^ d = q ^ (d - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hy_lt : y % q ^ k < q ^ k := Nat.mod_lt y hqk_pos
  have hbij := Finset.card_bij
    (s := (Finset.univ : Finset (Fin (q ^ d))).filter fun x ↦ carryBool q x.1 y k = true)
    (t := (Finset.univ : Finset (Fin (q ^ (d - k)) × Fin (y % q ^ k))))
    (i := fun x hx ↦
      (⟨x.1 / q ^ k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hqd]; exact x.2)⟩,
       ⟨x.1 % q ^ k + y % q ^ k - q ^ k, by
        have := Nat.mod_lt x.1 hqk_pos
        have := (carryBool_eq_true_iff q x.1 y k).mp (Finset.mem_filter.mp hx).2; omega⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x hx y' hy' hEq ↦ by
      have := (carryBool_eq_true_iff q x.1 y k).mp (Finset.mem_filter.mp hx).2
      have := (carryBool_eq_true_iff q y'.1 y k).mp (Finset.mem_filter.mp hy').2
      have h1 : x.1 / q ^ k = y'.1 / q ^ k := congrArg (fun p ↦ p.1.1) hEq
      have h2 : x.1 % q ^ k + y % q ^ k - q ^ k = y'.1 % q ^ k + y % q ^ k - q ^ k :=
        congrArg (fun p ↦ p.2.1) hEq
      have hdx := Nat.div_add_mod x.1 (q ^ k); have hdy := Nat.div_add_mod y'.1 (q ^ k)
      rw [h1, show x.1 % q ^ k = y'.1 % q ^ k by omega] at hdx; exact Fin.ext (by omega))
    (fun p _ ↦ by
      let r : ℕ := q ^ k - y % q ^ k + p.2.1; have hr_lt : r < q ^ k := by omega
      refine ⟨⟨p.1.1 * q ^ k + r, by
          have := Nat.mul_le_mul_right (q ^ k) p.1.2; rw [hqd]; nlinarith⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and, carryBool_eq_true_iff]
           rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]; omega,
        Prod.ext (Fin.ext (by change (p.1.1 * q ^ k + r) / q ^ k = p.1.1
                              rw [mul_comm, Nat.mul_add_div hqk_pos, Nat.div_eq_of_lt hr_lt,
                                add_zero]))
          (Fin.ext (by simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]; omega))⟩)
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma weighted_bernoulli_cond_eq {w p : ℝ} (hw : 0 < w) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (w * p) * Real.log (w / (w * p)) + (w * (1 - p)) * Real.log (w / (w * (1 - p))) =
      w * Real.binEntropy p := by
  have h1 : (w * p) * Real.log (w / (w * p)) = w * Real.negMulLog p := by
    rcases hp0.eq_or_lt with rfl | _
    · simp
    · rw [← div_div, div_self (ne_of_gt hw), one_div, Real.log_inv, Real.negMulLog]; ring
  have h2 : (w * (1 - p)) * Real.log (w / (w * (1 - p))) = w * Real.negMulLog (1 - p) := by
    rcases (sub_nonneg.mpr hp1).eq_or_lt with h0 | _
    · rw [← h0]; simp
    · rw [← div_div, div_self (ne_of_gt hw), one_div, Real.log_inv, Real.negMulLog]; ring
  rw [h1, h2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; ring

/-- Exact coordinatewise conditional Shannon entropy of the `i`-th base-$q$ carry bit given $Y$
under the uniform distribution on `Fin (q ^ d) × Fin (q ^ d)`: it equals the left Riemann sum of
$h_2$ with step size $q^{-(i+1)}$. -/
theorem condEntropyRVReal_carryBool_coord_eq {q d : ℕ} (hq : 0 < q) (i : Fin d) :
    have : Nonempty (Fin (q ^ d) × Fin (q ^ d)) := ⟨⟨⟨0, pow_pos hq d⟩, ⟨0, pow_pos hq d⟩⟩⟩
    let P : Measure (Fin (q ^ d) × Fin (q ^ d)) :=
      (PMF.uniformFintype (Fin (q ^ d) × Fin (q ^ d))).toMeasure
    condEntropyRVReal (fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ carryBoolVec q d ω.1.1 ω.2.1 i)
        (fun ω ↦ ω.2) P / Real.log 2 =
      (1 / ((q ^ (i.1 + 1) : ℕ) : ℝ)) *
        ∑ v : Fin (q ^ (i.1 + 1)), binEntropy2 ((v.1 : ℝ) / ((q ^ (i.1 + 1) : ℕ) : ℝ)) := by
  intro hne P; let k := i.1 + 1; have hk_le : k ≤ d := i.2
  have hqd_pos : (0 : ℝ) < (q ^ d : ℕ) := Nat.cast_pos.mpr (pow_pos hq d)
  have hqk_pos : (0 : ℝ) < (q ^ k : ℕ) := Nat.cast_pos.mpr (pow_pos hq k)
  have hqdk_pos : (0 : ℝ) < (q ^ (d - k) : ℕ) := Nat.cast_pos.mpr (pow_pos hq (d - k))
  have hqd_eq : ((q ^ d : ℕ) : ℝ) = ((q ^ (d - k) : ℕ) : ℝ) * ((q ^ k : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hk_le] : q ^ d = q ^ (d - k) * q ^ k)
  let U : Fin (q ^ d) × Fin (q ^ d) → Bool := fun ω ↦ carryBoolVec q d ω.1.1 ω.2.1 i
  let V : Fin (q ^ d) × Fin (q ^ d) → Fin (q ^ d) := fun ω ↦ ω.2
  let ρ := P.map fun ω ↦ (U ω, V ω)
  have hcond : condEntropyRVReal U V P = ∑ y : Fin (q ^ d), (1 / ((q ^ d : ℕ) : ℝ)) *
      Real.binEntropy (((y.1 % q ^ k : ℕ) : ℝ) / ((q ^ k : ℕ) : ℝ)) := by
    rw [condEntropyRVReal_def, condEntropyReal_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsnd : ρ.snd.real {y} = 1 / ((q ^ d : ℕ) : ℝ) := by
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
        Measure.map_apply Measurable.of_discrete (measurableSet_preimage measurable_snd
          (measurableSet_singleton y)),
        show (fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ (U ω, V ω)) ⁻¹' (Prod.snd ⁻¹' {y}) =
          ((Finset.univ.filter fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ ω.2 = y : Finset _) : Set _)
          by ext ω; simp [V], ← Measure.real, uniformFintype_toMeasure_real]
      have hcard : (Finset.univ.filter fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ ω.2 = y).card = q ^ d :=
        (Finset.card_bij (fun ω _ ↦ ω.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ ha _ hb h ↦ Prod.ext h ((Finset.mem_filter.mp ha).2.trans
            (Finset.mem_filter.mp hb).2.symm))
          (fun x _ ↦ ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans (by simp)
      rw [hcard, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; field_simp [ne_of_gt hqd_pos]
    have htrue : ρ.real {(true, y)} =
        (1 / ((q ^ d : ℕ) : ℝ)) * (((y.1 % q ^ k : ℕ) : ℝ) / ((q ^ k : ℕ) : ℝ)) := by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        show (fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ (U ω, V ω)) ⁻¹' {(true, y)} =
          ((Finset.univ.filter fun ω : Fin (q ^ d) × Fin (q ^ d) ↦
            carryBool q ω.1.1 y.1 k = true ∧ ω.2 = y : Finset _) : Set _) by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Finset.mem_coe,
            Finset.mem_filter, Finset.mem_univ, true_and, U, V, carryBoolVec_apply]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [← h2], h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rwa [h2], h2⟩⟩,
        ← Measure.real, uniformFintype_toMeasure_real]
      have hcard : (Finset.univ.filter fun ω : Fin (q ^ d) × Fin (q ^ d) ↦
            carryBool q ω.1.1 y.1 k = true ∧ ω.2 = y).card = (y.1 % q ^ k) * q ^ (d - k) := by
        rw [← card_fin_carryBool_true hq hk_le y.1]
        exact Finset.card_bij (fun ω _ ↦ ω.1)
          (fun _ hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.1⟩)
          (fun _ ha _ hb h ↦ Prod.ext h ((Finset.mem_filter.mp ha).2.2.trans
            (Finset.mem_filter.mp hb).2.2.symm))
          (fun x hx ↦ ⟨(x, y), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩)
      rw [hcard, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, hqd_eq]
      field_simp [ne_of_gt hqd_pos, ne_of_gt hqk_pos, ne_of_gt hqdk_pos]
    have hfalse : ρ.real {(false, y)} =
        (1 / ((q ^ d : ℕ) : ℝ)) * (1 - ((y.1 % q ^ k : ℕ) : ℝ) / ((q ^ k : ℕ) : ℝ)) := by
      have hadd : ρ.real {(false, y)} + ρ.real {(true, y)} = ρ.snd.real {y} := by
        rw [← measureReal_union (by simp) (measurableSet_singleton _),
          show ({(false, y)} : Set (Bool × Fin (q ^ d))) ∪ {(true, y)} = Prod.snd ⁻¹' {y} by
            ext ⟨b, z⟩; cases b <;> simp]
        simp [Measure.real, Measure.snd_apply (measurableSet_singleton y)]
      linarith
    rw [Fintype.sum_bool, htrue, hfalse, hsnd]
    exact weighted_bernoulli_cond_eq (one_div_pos.mpr hqd_pos) (by positivity)
      (by rw [div_le_one hqk_pos]; exact_mod_cast le_of_lt (Nat.mod_lt y.1 (pow_pos hq k)))
  rw [hcond, Finset.sum_div]
  have hgroup : (∑ y : Fin (q ^ d), (1 / ((q ^ d : ℕ) : ℝ)) *
        Real.binEntropy (((y.1 % q ^ k : ℕ) : ℝ) / ((q ^ k : ℕ) : ℝ)) / Real.log 2) =
      ∑ v : Fin (q ^ k), ∑ _y ∈ Finset.univ.filter (fun y : Fin (q ^ d) ↦ y.1 % q ^ k = v.1),
        (1 / ((q ^ d : ℕ) : ℝ)) * binEntropy2 ((v.1 : ℝ) / ((q ^ k : ℕ) : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (q ^ k))))
      (g := fun y : Fin (q ^ d) ↦ (⟨y.1 % q ^ k, Nat.mod_lt _ (pow_pos hq k)⟩ : Fin (q ^ k)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show Finset.univ.filter (fun y : Fin (q ^ d) ↦
        (⟨y.1 % q ^ k, Nat.mod_lt _ (pow_pos hq k)⟩ : Fin (q ^ k)) = v) =
        Finset.univ.filter (fun y : Fin (q ^ d) ↦ y.1 % q ^ k = v.1) by ext y; simp [Fin.ext_iff]]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [(Finset.mem_filter.mp hy).2, binEntropy2_def, mul_div_assoc]
  rw [hgroup, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_const, card_fin_mod_eq hq hk_le v, nsmul_eq_mul, hqd_eq]
  dsimp only [k]; field_simp [ne_of_gt hqk_pos, ne_of_gt hqdk_pos]

/-- Conditional Shannon entropy upper bound for base-$q$ carry vectors:
$H_2(C(X, Y) \mid Y) \le \left(\lambda + \frac{5}{\sqrt{q}}\right) d$ under the uniform
distribution on `Fin (q ^ d) × Fin (q ^ d)`. -/
theorem condEntropyRVReal_carryBoolVec_le {q d : ℕ} (hq : 0 < q) :
    have : Nonempty (Fin (q ^ d) × Fin (q ^ d)) := ⟨⟨⟨0, pow_pos hq d⟩, ⟨0, pow_pos hq d⟩⟩⟩
    let P : Measure (Fin (q ^ d) × Fin (q ^ d)) :=
      (PMF.uniformFintype (Fin (q ^ d) × Fin (q ^ d))).toMeasure
    condEntropyRVReal (fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ carryBoolVec q d ω.1.1 ω.2.1)
        (fun ω ↦ ω.2) P / Real.log 2 ≤
      (linialShraibmanLambda + 5 / Real.sqrt (q : ℝ)) * (d : ℝ) := by
  intro hne P
  have hsub := condEntropyRVReal_pi_fin_le (P := P)
    (U := fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ carryBoolVec q d ω.1.1 ω.2.1) (V := fun ω ↦ ω.2)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) Measurable.of_discrete.aemeasurable
  calc condEntropyRVReal (fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ carryBoolVec q d ω.1.1 ω.2.1)
          (fun ω ↦ ω.2) P / Real.log 2
      ≤ (∑ i : Fin d, condEntropyRVReal
          (fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ carryBoolVec q d ω.1.1 ω.2.1 i)
          (fun ω ↦ ω.2) P) / Real.log 2 :=
        div_le_div_of_nonneg_right hsub (le_of_lt (Real.log_pos one_lt_two))
    _ = ∑ i : Fin d, condEntropyRVReal
          (fun ω : Fin (q ^ d) × Fin (q ^ d) ↦ carryBoolVec q d ω.1.1 ω.2.1 i)
          (fun ω ↦ ω.2) P / Real.log 2 := Finset.sum_div ..
    _ ≤ ∑ _i : Fin d, (linialShraibmanLambda + 5 / Real.sqrt (q : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hqk_pos : 0 < q ^ (i.1 + 1) := pow_pos hq (i.1 + 1)
        rw [condEntropyRVReal_carryBool_coord_eq hq i, riemannSum_left_eq_right hqk_pos]
        have hq_le : Real.sqrt (q : ℝ) ≤ Real.sqrt ((q ^ (i.1 + 1) : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero i.1) q)
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5)
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)) hq_le
        linarith [(abs_le.mp (abs_riemannSum_fin_binEntropy2_sub_le hqk_pos)).2]
    _ = (linialShraibmanLambda + 5 / Real.sqrt (q : ℝ)) * (d : ℝ) := by simp; ring

end ConditionalCarryEntropy

/-! ### Explicit Typical Carry Family, Bit Budget, and Pair Concentration -/

section TypicalCarryConcentration

/-- Integer Chebyshev deviation tolerance for bucket sizes of $y$. -/
def digitBalancedTol (d r : ℕ) : ℕ := 2 * Nat.sqrt (r * (d - 2)) + 2

/-- Definitional equality for `digitBalancedTol`. -/
lemma digitBalancedTol_def (d r : ℕ) :
    digitBalancedTol d r = 2 * Nat.sqrt (r * (d - 2)) + 2 := by rfl

/-- Integer Chebyshev deviation tolerance for bucket carry counts of $(x, y)$. -/
def carryCountTol (d r : ℕ) : ℕ := 4 * Nat.sqrt (r * (d - 2)) + 4

/-- Definitional equality for `carryCountTol`. -/
lemma carryCountTol_def (d r : ℕ) : carryCountTol d r = 4 * Nat.sqrt (r * (d - 2)) + 4 := by rfl

/-- Digit-balance predicate on $y$: every bucket $S_{j+1}(y)$ among the $d - 2$ low-order digits
exceeds its expected size by at most `digitBalancedTol d r`. -/
def IsDigitBalanced (q d r y : ℕ) : Prop :=
  ∀ j : Fin r, q * (digitBucket q d r y j).card ≤
    (d - 2) * (bucketDigits q r j).card + q * digitBalancedTol d r

/-- Characterization of `IsDigitBalanced`. -/
@[simp, grind =] lemma isDigitBalanced_iff (q d r y : ℕ) :
    IsDigitBalanced q d r y ↔ ∀ j : Fin r, q * (digitBucket q d r y j).card ≤
      (d - 2) * (bucketDigits q r j).card + q * digitBalancedTol d r := Iff.rfl

/-- Decidability of `IsDigitBalanced`. -/
instance instDecidableIsDigitBalanced (q d r y : ℕ) : Decidable (IsDigitBalanced q d r y) :=
  decidable_of_iff _ (isDigitBalanced_iff q d r y).symm

/-- Explicit finite set of typical carry vectors `c : Fin d → Bool` given `y`.
Returns `∅` whenever `y` is not digit-balanced, giving an unconditional cardinality bound. -/
def typicalCarryFinset (q d r y : ℕ) : Finset (Fin d → Bool) :=
  if IsDigitBalanced q d r y then
    Finset.univ.filter fun c : Fin d → Bool ↦ ∀ j : Fin r,
      let B := digitBucket q d r y j
      let k := (B.filter fun i ↦ c ⟨i.1, by omega⟩ = true).card
      q * k ≤ B.card * (upperCarryDigits q r j).card + q * carryCountTol d r ∧
        B.card * (lowerCarryDigits q r j).card ≤ q * k + q * carryCountTol d r
  else ∅

/-- Membership characterization for `typicalCarryFinset`. -/
@[simp, grind =] theorem mem_typicalCarryFinset_iff (q d r y : ℕ) (c : Fin d → Bool) :
    c ∈ typicalCarryFinset q d r y ↔ IsDigitBalanced q d r y ∧ ∀ j : Fin r,
      let B := digitBucket q d r y j
      let k := (B.filter fun i ↦ c ⟨i.1, by omega⟩ = true).card
      q * k ≤ B.card * (upperCarryDigits q r j).card + q * carryCountTol d r ∧
        B.card * (lowerCarryDigits q r j).card ≤ q * k + q * carryCountTol d r := by
  change c ∈ (if IsDigitBalanced q d r y then _ else ∅) ↔ _
  split_ifs with hbal <;>
    simp only [hbal, true_and, false_and, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty]

/-- Explicit real-valued bit budget bounding $\log_2 |\mathrm{typicalCarryFinset}(q, d, r, y)|$. -/
noncomputable def carryCodeBitsReal (q d r : ℕ) : ℝ :=
  linialShraibmanLambda * (d : ℝ) + (2 : ℝ) + (r : ℝ) * Real.logb 2 ((d : ℝ) + 1) +
    5 * (d : ℝ) / Real.sqrt (r : ℝ) + (r : ℝ) * (d : ℝ) / (q : ℝ) +
    (r : ℝ) * (digitBalancedTol d r : ℝ) +
    5 * (d : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
    5 * (r : ℝ) * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ))

/-- Definitional equality for `carryCodeBitsReal`. -/
lemma carryCodeBitsReal_def (q d r : ℕ) : carryCodeBitsReal q d r =
    linialShraibmanLambda * (d : ℝ) + (2 : ℝ) + (r : ℝ) * Real.logb 2 ((d : ℝ) + 1) +
      5 * (d : ℝ) / Real.sqrt (r : ℝ) + (r : ℝ) * (d : ℝ) / (q : ℝ) +
      (r : ℝ) * (digitBalancedTol d r : ℝ) +
      5 * (d : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
      5 * (r : ℝ) * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ)) := by rfl

/-- Integer bit length sufficient to index every element of `typicalCarryFinset q d r y`. -/
noncomputable def carryCodeBits (q d r : ℕ) : ℕ := Nat.ceil (carryCodeBitsReal q d r)

/-- Definitional equality for `carryCodeBits`. -/
lemma carryCodeBits_def (q d r : ℕ) :
    carryCodeBits q d r = Nat.ceil (carryCodeBitsReal q d r) := by rfl

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private def bucketSlice (q d r y : ℕ) (j : Fin r) : Finset (Finset (Fin (d - 2))) :=
  let B := digitBucket q d r y j
  B.powerset.filter fun A ↦
    q * A.card ≤ B.card * (upperCarryDigits q r j).card + q * carryCountTol d r ∧
      B.card * (lowerCarryDigits q r j).card ≤ q * A.card + q * carryCountTol d r

private lemma bucket_slice_card_le {q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r) (y : ℕ)
    (hbal : IsDigitBalanced q d r y) (j : Fin r) :
    let B := digitBucket q d r y j
    let E := ((d : ℝ) / (r : ℝ)) * binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) +
      (d : ℝ) / (q : ℝ) + (digitBalancedTol d r : ℝ) +
      5 * (B.card : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
      5 * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ))
    ((bucketSlice q d r y j).card : ℝ) ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ E := by
  intro B E
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hB_le_d : (B.card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast le_trans (by simpa using B.card_le_univ : B.card ≤ d - 2) (Nat.sub_le d 2)
  have hjr0 : 0 ≤ ((j.1 + 1 : ℕ) : ℝ) / (r : ℝ) := by positivity
  have hjr1 : ((j.1 + 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast j.2
  have hbin0 : 0 ≤ binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) := binEntropy2_nonneg hjr0 hjr1
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos
  · have hle1 : ((bucketSlice q d r y j).card : ℝ) ≤ 1 := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (by rw [Finset.card_powerset, hB0]; simp)
    nlinarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hE0]
  · have hBposR : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBpos
    have hB_bal : (B.card : ℝ) ≤ (d : ℝ) / (r : ℝ) + (d : ℝ) / (q : ℝ) +
        (digitBalancedTol d r : ℝ) := by
      have h1 : (q : ℝ) * (B.card : ℝ) ≤ ((d - 2 : ℕ) : ℝ) * ((bucketDigits q r j).card : ℝ) +
          (q : ℝ) * (digitBalancedTol d r : ℝ) := by exact_mod_cast hbal j
      have h2 := mul_le_mul_of_nonneg_left (card_bucketDigits_le_real hq hr j)
        (Nat.cast_nonneg (d - 2))
      have h3 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le d 2 : ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ))
        (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ) + 1 / (q : ℝ))
      have h4 : (B.card : ℝ) ≤ ((d - 2 : ℕ) : ℝ) * (((bucketDigits q r j).card : ℝ) / (q : ℝ)) +
          (digitBalancedTol d r : ℝ) := by
        rw [← mul_le_mul_iff_right₀ hq_pos]; field_simp [ne_of_gt hq_pos]; linarith
      linarith [show (d : ℝ) * (1 / (r : ℝ) + 1 / (q : ℝ)) =
        (d : ℝ) / (r : ℝ) + (d : ℝ) / (q : ℝ) by ring]
    have hM : ∀ k, (q * k ≤ B.card * (upperCarryDigits q r j).card + q * carryCountTol d r ∧
        B.card * (lowerCarryDigits q r j).card ≤ q * k + q * carryCountTol d r) →
        k ≤ B.card → (B.card.choose k : ℝ) ≤ (2 : ℝ) ^ E := by
      intro k ⟨hhi, hlo⟩ hk_le
      have hqB : (0 : ℝ) < (q : ℝ) * (B.card : ℝ) := mul_pos hq_pos hBposR
      have hhiR : (k : ℝ) / (B.card : ℝ) ≤ (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) + 1 / (q : ℝ) +
          (carryCountTol d r : ℝ) / (B.card : ℝ) := by
        have h1 : (q : ℝ) * (k : ℝ) ≤ (B.card : ℝ) * ((upperCarryDigits q r j).card : ℝ) +
            (q : ℝ) * (carryCountTol d r : ℝ) := by exact_mod_cast hhi
        have h2 : (k : ℝ) / (B.card : ℝ) ≤ ((upperCarryDigits q r j).card : ℝ) / (q : ℝ) +
            (carryCountTol d r : ℝ) / (B.card : ℝ) := by
          rw [← mul_le_mul_iff_right₀ hqB]; field_simp [ne_of_gt hq_pos, ne_of_gt hBposR]; linarith
        linarith [card_upperCarryDigits_le_real hq hr j]
      have hloR : (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) -
          (1 / (r : ℝ) + 1 / (q : ℝ) + (carryCountTol d r : ℝ) / (B.card : ℝ)) ≤
          (k : ℝ) / (B.card : ℝ) := by
        have h1 : (B.card : ℝ) * ((lowerCarryDigits q r j).card : ℝ) ≤
            (q : ℝ) * (k : ℝ) + (q : ℝ) * (carryCountTol d r : ℝ) := by exact_mod_cast hlo
        have h2 : ((lowerCarryDigits q r j).card : ℝ) / (q : ℝ) ≤
            (k : ℝ) / (B.card : ℝ) + (carryCountTol d r : ℝ) / (B.card : ℝ) := by
          rw [← mul_le_mul_iff_right₀ hqB]; field_simp [ne_of_gt hq_pos, ne_of_gt hBposR]; linarith
        have hstep : (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) - 1 / (r : ℝ) = (j.1 : ℝ) / (r : ℝ) := by
          push_cast; ring
        linarith [card_lowerCarryDigits_ge_real hq hr j]
      have habs : |(k : ℝ) / (B.card : ℝ) - ((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)| ≤
          1 / (r : ℝ) + 1 / (q : ℝ) + (carryCountTol d r : ℝ) / (B.card : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith [one_div_pos.mpr hr_pos]⟩
      have hmod := abs_binEntropy2_sub_le_five_mul_sqrt
        ⟨by positivity, by rw [div_le_one hBposR]; exact_mod_cast hk_le⟩ ⟨hjr0, hjr1⟩ habs
      have hsq_sp : (B.card : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ) +
            (carryCountTol d r : ℝ) / (B.card : ℝ)) ≤
          (B.card : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
            Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ)) := by
        have hadd := sqrt_add_le_add_sqrt (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ) + 1 / (q : ℝ))
          (by positivity : (0 : ℝ) ≤ (carryCountTol d r : ℝ) / (B.card : ℝ))
        have hprod : (B.card : ℝ) * Real.sqrt ((carryCountTol d r : ℝ) / (B.card : ℝ)) =
            Real.sqrt ((carryCountTol d r : ℝ) * (B.card : ℝ)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (B.card : ℝ) * _), mul_pow,
            Real.sq_sqrt (by positivity)]; congr 1; field_simp [ne_of_gt hBposR]
        have hmono := Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hB_le_d (Nat.cast_nonneg (carryCountTol d r)))
        nlinarith
      have hprod1 : (B.card : ℝ) * binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) ≤
          ((d : ℝ) / (r : ℝ)) * binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) +
            (d : ℝ) / (q : ℝ) + (digitBalancedTol d r : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hB_bal hbin0,
          binEntropy2_le_one (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)),
          div_nonneg (le_of_lt hd_pos) (le_of_lt hq_pos),
          (Nat.cast_nonneg (digitBalancedTol d r) : (0 : ℝ) ≤ _)]
      have hexp_le : (B.card : ℝ) * binEntropy2 ((k : ℝ) / (B.card : ℝ)) ≤ E := by
        have hmul := mul_le_mul_of_nonneg_left (show binEntropy2 ((k : ℝ) / (B.card : ℝ)) ≤
          binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) + 5 * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ) +
            (carryCountTol d r : ℝ) / (B.card : ℝ)) by linarith [(abs_le.mp hmod).2])
          (le_of_lt hBposR)
        dsimp only [E]; linarith
      have hch := Real.choose_le_exp_mul_binEntropy hBpos hk_le
      rw [show Real.exp ((B.card : ℝ) * Real.binEntropy ((k : ℝ) / (B.card : ℝ))) =
        (2 : ℝ) ^ ((B.card : ℝ) * binEntropy2 ((k : ℝ) / (B.card : ℝ))) by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binEntropy2_def]
          congr 1; field_simp [ne_of_gt (Real.log_pos one_lt_two)]] at hch
      exact le_trans hch (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
    exact le_trans (card_powerset_filter_pred_le_real B
      (fun k ↦ q * k ≤ B.card * (upperCarryDigits q r j).card + q * carryCountTol d r ∧
        B.card * (lowerCarryDigits q r j).card ≤ q * k + q * carryCountTol d r)
      ((2 : ℝ) ^ E) hM (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Unconditional cardinality bound: for every `y : ℕ` (`0 < q`, `3 ≤ d`, `0 < r`),
`(typicalCarryFinset q d r y).card ≤ 2 ^ carryCodeBits q d r`. -/
theorem card_typicalCarryFinset_le_two_pow {q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r)
    (y : ℕ) : (typicalCarryFinset q d r y).card ≤ 2 ^ carryCodeBits q d r := by
  by_cases hbal : IsDigitBalanced q d r y
  · have hcard_prod : (typicalCarryFinset q d r y).card ≤
        4 * ∏ j : Fin r, (bucketSlice q d r y j).card := by
      rw [show 4 * ∏ j : Fin r, (bucketSlice q d r y j).card =
        (Finset.univ ×ˢ Fintype.piFinset (bucketSlice q d r y) :
          Finset ((Bool × Bool) × (∀ j : Fin r, Finset (Fin (d - 2))))).card by
          simp [Fintype.card_piFinset]]
      refine Finset.card_le_card_of_injOn
        (fun c ↦ ((c ⟨d - 2, by omega⟩, c ⟨d - 1, by omega⟩),
          fun j ↦ (digitBucket q d r y j).filter fun i ↦ c ⟨i.1, by omega⟩ = true))
        (fun c hc ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            ((mem_typicalCarryFinset_iff q d r y c).mp hc).2 j⟩⟩)
        (fun c₁ _ c₂ _ hEq ↦ by
          have htop := congrArg Prod.fst hEq; have hlow := congrArg Prod.snd hEq
          dsimp only at htop hlow; funext i
          by_cases hi : i.1 < d - 2
          · let i' : Fin (d - 2) := ⟨i.1, hi⟩
            let j : Fin r := ⟨r * baseQDigit q y i'.1 / q, Nat.div_lt_of_lt_mul
              (by rw [mul_comm q r]; exact Nat.mul_lt_mul_of_pos_left (baseQDigit_lt hq y i'.1) hr)⟩
            have hiB : i' ∈ digitBucket q d r y j := by
              rw [digitBucket_def, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, Nat.div_mul_le_self _ _, ?_⟩
              dsimp only [j]; rw [mul_comm (_ + 1) q]; exact Nat.lt_mul_div_succ _ hq
            have h1 : i' ∈ (digitBucket q d r y j).filter (fun k ↦ c₁ ⟨k.1, by omega⟩ = true) ↔
                i' ∈ (digitBucket q d r y j).filter (fun k ↦ c₂ ⟨k.1, by omega⟩ = true) := by
              rw [congrFun hlow j]
            simp only [Finset.mem_filter, hiB, true_and, i'] at h1
            cases hc1 : c₁ i <;> cases hc2 : c₂ i <;> simp_all
          · by_cases hi2 : i.1 = d - 2
            · rw [show i = ⟨d - 2, by omega⟩ from Fin.ext hi2]; exact congrArg Prod.fst htop
            · have hi1 : i.1 = d - 1 := by omega
              rw [show i = ⟨d - 1, by omega⟩ from Fin.ext hi1]; exact congrArg Prod.snd htop)
    let E (j : Fin r) : ℝ := ((d : ℝ) / (r : ℝ)) * binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) +
      (d : ℝ) / (q : ℝ) + (digitBalancedTol d r : ℝ) +
      5 * ((digitBucket q d r y j).card : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
      5 * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ))
    have hsumE : ∑ j : Fin r, E j ≤ linialShraibmanLambda * (d : ℝ) +
        5 * (d : ℝ) / Real.sqrt (r : ℝ) + (r : ℝ) * (d : ℝ) / (q : ℝ) +
        (r : ℝ) * (digitBalancedTol d r : ℝ) +
        5 * (d : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
        5 * (r : ℝ) * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ)) := by
      have hsum_h : ∑ j : Fin r, ((d : ℝ) / (r : ℝ)) *
          binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ)) ≤
          linialShraibmanLambda * (d : ℝ) + 5 * (d : ℝ) / Real.sqrt (r : ℝ) := by
        rw [show (∑ j : Fin r, ((d : ℝ) / (r : ℝ)) * binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ))) =
          (d : ℝ) * ((1 / (r : ℝ)) * ∑ j : Fin r, binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ))) by
          rw [← Finset.mul_sum]; ring]
        have := mul_le_mul_of_nonneg_left
          (abs_le.mp (abs_riemannSum_fin_binEntropy2_sub_le hr)).2 (Nat.cast_nonneg d)
        linarith [show (d : ℝ) * (linialShraibmanLambda + 5 / Real.sqrt (r : ℝ)) =
          linialShraibmanLambda * (d : ℝ) + 5 * (d : ℝ) / Real.sqrt (r : ℝ) by ring]
      have hsum_B : ∑ j : Fin r, ((digitBucket q d r y j).card : ℝ) ≤ (d : ℝ) := by
        rw [show ∑ j : Fin r, ((digitBucket q d r y j).card : ℝ) = ((d - 2 : ℕ) : ℝ) by
          exact_mod_cast sum_card_digitBucket (d := d) hq hr y]
        exact_mod_cast Nat.sub_le d 2
      have hexpE : ∑ j : Fin r, E j =
          (∑ j : Fin r, ((d : ℝ) / (r : ℝ)) * binEntropy2 (((j.1 + 1 : ℕ) : ℝ) / (r : ℝ))) +
          (r : ℝ) * (d : ℝ) / (q : ℝ) + (r : ℝ) * (digitBalancedTol d r : ℝ) +
          5 * (∑ j : Fin r, ((digitBucket q d r y j).card : ℝ)) *
            Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) +
          5 * (r : ℝ) * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ)) := by
        simp only [E, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hexpE]
      linarith [mul_le_mul_of_nonneg_right hsum_B (Real.sqrt_nonneg (1 / (r : ℝ) + 1 / (q : ℝ)))]
    have hprod_le : ∏ j : Fin r, ((bucketSlice q d r y j).card : ℝ) ≤
        ((d : ℝ) + 1) ^ r * (2 : ℝ) ^ (∑ j : Fin r, E j) :=
      calc ∏ j : Fin r, ((bucketSlice q d r y j).card : ℝ)
          ≤ ∏ j : Fin r, (((d : ℝ) + 1) * (2 : ℝ) ^ (E j)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
                (fun j _ ↦ bucket_slice_card_le hq hd hr y hbal j)
        _ = ((d : ℝ) + 1) ^ r * (2 : ℝ) ^ (∑ j : Fin r, E j) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpow_d1 : ((d : ℝ) + 1) ^ r = (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 ((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have hprodR : ((typicalCarryFinset q d r y).card : ℝ) ≤ (2 : ℝ) ^ (carryCodeBitsReal q d r) :=
      calc ((typicalCarryFinset q d r y).card : ℝ)
          ≤ 4 * ∏ j : Fin r, ((bucketSlice q d r y j).card : ℝ) := by exact_mod_cast hcard_prod
        _ ≤ 4 * (((d : ℝ) + 1) ^ r * (2 : ℝ) ^ (∑ j : Fin r, E j)) :=
              mul_le_mul_of_nonneg_left hprod_le (by norm_num)
        _ = (2 : ℝ) ^ ((2 : ℝ) + (r : ℝ) * Real.logb 2 ((d : ℝ) + 1) + ∑ j : Fin r, E j) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, hpow_d1,
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), add_assoc]
        _ ≤ (2 : ℝ) ^ (carryCodeBitsReal q d r) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by rw [carryCodeBitsReal_def]; linarith)
    have hpow_le : (2 : ℝ) ^ (carryCodeBitsReal q d r) ≤ ((2 ^ carryCodeBits q d r : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, carryCodeBits_def]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    exact_mod_cast le_trans hprodR hpow_le
  · rw [show typicalCarryFinset q d r y = ∅ by
      ext c; simp only [mem_typicalCarryFinset_iff, hbal, false_and, Finset.notMem_empty]]; simp

/-- Encodes a typical carry vector `c ∈ typicalCarryFinset q d r y` into `carryCodeBits q d r`
bits using the canonical enumeration of `typicalCarryFinset q d r y`. -/
noncomputable def encodeTypicalCarry (q d r y : ℕ) (c : Fin d → Bool) :
    Fin (carryCodeBits q d r) → Bool :=
  if hc : c ∈ typicalCarryFinset q d r y then
    encodeNatBits (carryCodeBits q d r) ((typicalCarryFinset q d r y).equivFin ⟨c, hc⟩).1
  else fun _ ↦ false

/-- Decodes a `carryCodeBits q d r`-bit string back to a carry vector in
`typicalCarryFinset q d r y`. -/
noncomputable def decodeTypicalCarry (q d r y : ℕ) (τ : Fin (carryCodeBits q d r) → Bool) :
    Fin d → Bool :=
  let idx := decodeNatBits (carryCodeBits q d r) τ
  if h : idx < (typicalCarryFinset q d r y).card then
    ((typicalCarryFinset q d r y).equivFin.symm ⟨idx, h⟩).1
  else fun _ ↦ false

/-- Exact round-trip recovery of any typical carry vector `c ∈ typicalCarryFinset q d r y`. -/
theorem decodeTypicalCarry_encodeTypicalCarry {q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r)
    (y : ℕ) {c : Fin d → Bool} (hc : c ∈ typicalCarryFinset q d r y) :
    decodeTypicalCarry q d r y (encodeTypicalCarry q d r y c) = c := by
  have hlt : ((typicalCarryFinset q d r y).equivFin ⟨c, hc⟩).1 < 2 ^ carryCodeBits q d r :=
    lt_of_lt_of_le ((typicalCarryFinset q d r y).equivFin ⟨c, hc⟩).2
      (card_typicalCarryFinset_le_two_pow hq hd hr y)
  change (let idx := decodeNatBits (carryCodeBits q d r) (if hc' : _ then _ else _)
    if h : idx < (typicalCarryFinset q d r y).card then
      ((typicalCarryFinset q d r y).equivFin.symm ⟨idx, h⟩).1 else fun _ ↦ false) = c
  simp only [hc, ↓reduceDIte, decodeNatBits_encodeNatBits hlt, Fin.is_lt, Fin.eta,
    Equiv.symm_apply_apply]

private lemma logb_two_add_one_le_four_sqrt {d : ℕ} (hd : 256 ≤ d) :
    Real.logb 2 ((d : ℝ) + 1) ≤ 4 * Real.sqrt (d : ℝ) := by
  have hd256 : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : Real.log ((d : ℝ) + 1) ≤ 2 * Real.sqrt ((d : ℝ) + 1) := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (d : ℝ) + 1))
    rw [Real.log_sqrt (by linarith)] at this; linarith
  have h2 : Real.sqrt ((d : ℝ) + 1) ≤ (11 : ℝ) / 10 * Real.sqrt (d : ℝ) := by
    have hsq := Real.sqrt_le_sqrt (show (d : ℝ) + 1 ≤ ((11 : ℝ) / 10) ^ 2 * (d : ℝ) by nlinarith)
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsq
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith [mul_le_mul_of_nonneg_right (show (11 : ℝ) / 5 ≤ 4 * Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Real.sqrt_nonneg (d : ℝ))]

private lemma carryCodeBitsReal_error_le {d q r : ℕ} (hd : 256 ≤ d) (hq : d ≤ q) (hr2 : 2 ≤ r)
    (hr8 : r ^ 8 ≤ d) :
    carryCodeBitsReal q d r + 1 ≤ (linialShraibmanLambda + 45 / Real.sqrt (r : ℝ)) * (d : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsr_pos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hsd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsd2 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
  have hsr2 : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
  have hsr_le_r : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    simpa [Real.sqrt_sq hr_pos.le] using Real.sqrt_le_sqrt (show (r : ℝ) ≤ (r : ℝ) ^ 2 by nlinarith)
  have hsd_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    simpa [Real.sqrt_sq hd_pos.le] using Real.sqrt_le_sqrt (show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith)
  have hr4_le_sd : (r : ℝ) ^ 4 ≤ Real.sqrt (d : ℝ) := by
    have h8 : ((r : ℝ) ^ 4) ^ 2 ≤ (d : ℝ) := by
      rw [show ((r : ℝ) ^ 4) ^ 2 = (r : ℝ) ^ 8 by ring]; exact_mod_cast hr8
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)] using Real.sqrt_le_sqrt h8
  have hr_le_r2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hr2_le_r4 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
    rw [show (r : ℝ) ^ 4 = (r : ℝ) ^ 2 * (r : ℝ) ^ 2 by ring]
    exact le_mul_of_one_le_right (sq_nonneg _) (hr1.trans hr_le_r2)
  have hr_le_d : (r : ℝ) ≤ (d : ℝ) := hr_le_r2.trans (hr2_le_r4.trans (hr4_le_sd.trans hsd_le_d))
  have hrsr_le_r2 : (r : ℝ) * Real.sqrt (r : ℝ) ≤ (r : ℝ) ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hsr_le_r hr_pos.le
  have h3_le : (3 : ℝ) ≤ (3 / Real.sqrt (r : ℝ)) * (d : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsr_pos]
    exact mul_le_mul_of_nonneg_left (hsr_le_r.trans hr_le_d) (by norm_num)
  have hlog_le : (r : ℝ) * Real.logb 2 ((d : ℝ) + 1) ≤ (4 / Real.sqrt (r : ℝ)) * (d : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsr_pos]
    calc (r : ℝ) * Real.logb 2 ((d : ℝ) + 1) * Real.sqrt (r : ℝ)
        = (r : ℝ) * Real.sqrt (r : ℝ) * Real.logb 2 ((d : ℝ) + 1) := by ring
      _ ≤ (r : ℝ) ^ 2 * (4 * Real.sqrt (d : ℝ)) :=
          mul_le_mul hrsr_le_r2 (logb_two_add_one_le_four_sqrt hd)
            (Real.logb_nonneg one_lt_two (by linarith)) (sq_nonneg _)
      _ ≤ Real.sqrt (d : ℝ) * (4 * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (hr2_le_r4.trans hr4_le_sd) (by positivity)
      _ = 4 * (d : ℝ) := by rw [show Real.sqrt (d : ℝ) * (4 * Real.sqrt (d : ℝ)) =
          4 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) by ring, hsd2]
  have hrq_le : (r : ℝ) * (d : ℝ) / (q : ℝ) ≤ (1 / Real.sqrt (r : ℝ)) * (d : ℝ) := by
    have h1 : (r : ℝ) * (d : ℝ) / (q : ℝ) ≤ (r : ℝ) := by
      rw [div_le_iff₀ hq_pos]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) hr_pos.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hsr_pos, one_mul]
    exact (mul_le_mul_of_nonneg_right h1 hsr_pos.le).trans
      (hrsr_le_r2.trans (hr2_le_r4.trans (hr4_le_sd.trans hsd_le_d)))
  have hsq_rd : (Nat.sqrt (r * (d - 2)) : ℝ) ≤ Real.sqrt ((r : ℝ) * (d : ℝ)) := by
    have h1 : (Nat.sqrt (r * (d - 2)) : ℝ) ^ 2 ≤ (r : ℝ) * (d : ℝ) := by
      exact_mod_cast le_trans (by simpa [sq] using Nat.sqrt_le (r * (d - 2)))
        (Nat.mul_le_mul_left r (Nat.sub_le d 2))
    simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using Real.sqrt_le_sqrt h1
  have hrd_ge1 : (1 : ℝ) ≤ Real.sqrt ((r : ℝ) * (d : ℝ)) := by
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hr1 hd1)
  have htolY_le : (r : ℝ) * (digitBalancedTol d r : ℝ) ≤ (4 / Real.sqrt (r : ℝ)) * (d : ℝ) := by
    have ht : (digitBalancedTol d r : ℝ) ≤ 4 * (Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [digitBalancedTol_def, ← Real.sqrt_mul hr_pos.le]; push_cast; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hsr_pos]
    calc (r : ℝ) * (digitBalancedTol d r : ℝ) * Real.sqrt (r : ℝ)
        ≤ (r : ℝ) * Real.sqrt (r : ℝ) * (4 * (Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ))) := by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 4 * ((r : ℝ) ^ 2 * Real.sqrt (d : ℝ)) := by
          rw [show (r : ℝ) * Real.sqrt (r : ℝ) * (4 * (Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ))) =
            4 * ((r : ℝ) * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * Real.sqrt (d : ℝ)) by ring,
            hsr2]; ring
      _ ≤ 4 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hr2_le_r4.trans hr4_le_sd) hsd_pos.le) (by norm_num)
      _ = 4 * (d : ℝ) := by rw [hsd2]
  have hsq_rq_le : 5 * (d : ℝ) * Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) ≤
      (10 / Real.sqrt (r : ℝ)) * (d : ℝ) := by
    have hsum : 1 / (r : ℝ) + 1 / (q : ℝ) ≤ 4 / (r : ℝ) := by
      have := div_le_div_of_nonneg_left zero_le_one hr_pos
        (hr_le_d.trans (by exact_mod_cast hq : (d : ℝ) ≤ (q : ℝ)))
      linarith [one_div_pos.mpr hr_pos, show 4 / (r : ℝ) = 4 * (1 / (r : ℝ)) by ring]
    have hsq : Real.sqrt (1 / (r : ℝ) + 1 / (q : ℝ)) ≤ 2 / Real.sqrt (r : ℝ) := by
      refine le_trans (Real.sqrt_le_sqrt hsum) ?_
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 5 * (d : ℝ)),
      show 5 * (d : ℝ) * (2 / Real.sqrt (r : ℝ)) = (10 / Real.sqrt (r : ℝ)) * (d : ℝ) by ring]
  have htolC_le : 5 * (r : ℝ) * Real.sqrt ((carryCountTol d r : ℝ) * (d : ℝ)) ≤
      (18 / Real.sqrt (r : ℝ)) * (d : ℝ) := by
    have ht : (carryCountTol d r : ℝ) ≤ 8 * (Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [carryCountTol_def, ← Real.sqrt_mul hr_pos.le]; push_cast; linarith
    have hr3sr : (r : ℝ) ^ 3 * Real.sqrt (r : ℝ) ≤ Real.sqrt (d : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hsr_le_r (pow_nonneg hr_pos.le 3)
      rw [show (r : ℝ) ^ 3 * (r : ℝ) = (r : ℝ) ^ 4 by ring] at h; exact h.trans hr4_le_sd
    have hsq_in : (r : ℝ) ^ 2 * ((carryCountTol d r : ℝ) * (d : ℝ)) ≤
        9 / (r : ℝ) * (d : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
      calc (r : ℝ) ^ 2 * ((carryCountTol d r : ℝ) * (d : ℝ)) * (r : ℝ)
          ≤ (r : ℝ) ^ 3 * (d : ℝ) * (8 * (Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ))) := by
            rw [show (r : ℝ) ^ 2 * ((carryCountTol d r : ℝ) * (d : ℝ)) * (r : ℝ) =
              (r : ℝ) ^ 3 * (d : ℝ) * (carryCountTol d r : ℝ) by ring]
            exact mul_le_mul_of_nonneg_left ht (by positivity)
        _ ≤ 8 * (d : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
            rw [show (r : ℝ) ^ 3 * (d : ℝ) * (8 * (Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ))) =
              8 * (d : ℝ) * (((r : ℝ) ^ 3 * Real.sqrt (r : ℝ)) * Real.sqrt (d : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hr3sr hsd_pos.le) (by positivity)
        _ ≤ 9 * (d : ℝ) ^ 2 := by rw [hsd2]; nlinarith [sq_nonneg (d : ℝ)]
    have hsq := Real.sqrt_le_sqrt hsq_in
    rw [Real.sqrt_mul (sq_nonneg (r : ℝ)), Real.sqrt_sq hr_pos.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 9 / (r : ℝ)), Real.sqrt_div (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq hd_pos.le] at hsq
    have hd_sr : 0 ≤ (d : ℝ) / Real.sqrt (r : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5),
      show 5 * (3 / Real.sqrt (r : ℝ) * (d : ℝ)) = 15 * ((d : ℝ) / Real.sqrt (r : ℝ)) by ring,
      show (18 / Real.sqrt (r : ℝ)) * (d : ℝ) = 18 * ((d : ℝ) / Real.sqrt (r : ℝ)) by ring]
  rw [carryCodeBitsReal_def]
  linarith [h3_le, hlog_le, hrq_le, htolY_le, hsq_rq_le, htolC_le,
    show 5 * (d : ℝ) / Real.sqrt (r : ℝ) = (5 / Real.sqrt (r : ℝ)) * (d : ℝ) by ring,
    show (linialShraibmanLambda + 45 / Real.sqrt (r : ℝ)) * (d : ℝ) =
      linialShraibmanLambda * (d : ℝ) + (3 / Real.sqrt (r : ℝ)) * (d : ℝ) +
        (4 / Real.sqrt (r : ℝ)) * (d : ℝ) + (5 / Real.sqrt (r : ℝ)) * (d : ℝ) +
        (1 / Real.sqrt (r : ℝ)) * (d : ℝ) + (4 / Real.sqrt (r : ℝ)) * (d : ℝ) +
        (10 / Real.sqrt (r : ℝ)) * (d : ℝ) + (18 / Real.sqrt (r : ℝ)) * (d : ℝ) by ring]

/-- Asymptotic carry code rate: for every $\varepsilon > 0$, for all sufficiently large $d$ and
all $q \ge d$, `carryCodeBits q d (Nat.sqrt (Nat.sqrt (Nat.sqrt d))) ≤ (λ + ε) d`. -/
theorem carryCodeBits_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 256 ≤ D ∧ ∀ d q : ℕ, D ≤ d → d ≤ q →
      let r := Nat.sqrt (Nat.sqrt (Nat.sqrt d))
      2 ≤ r ∧ (carryCodeBits q d r : ℝ) ≤ (linialShraibmanLambda + ε) * (d : ℝ) := by
  let R : ℕ := Nat.ceil ((45 / ε) ^ 2) + 2
  refine ⟨max 256 (R ^ 8), le_max_left _ _, fun d q hd hq ↦ ?_⟩
  have hd256 : 256 ≤ d := le_trans (le_max_left _ _) hd
  have hR8 : R ^ 8 ≤ d := le_trans (le_max_right _ _) hd
  let r := Nat.sqrt (Nat.sqrt (Nat.sqrt d))
  have hr8 : r ^ 8 ≤ d :=
    calc r ^ 8 = ((r ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.sqrt (Nat.sqrt d)) ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (by simpa [sq] using Nat.sqrt_le _) 2) 2
      _ ≤ (Nat.sqrt d) ^ 2 := Nat.pow_le_pow_left (by simpa [sq] using Nat.sqrt_le _) 2
      _ ≤ d := by simpa [sq] using Nat.sqrt_le d
  have hR_le_r : R ≤ r := by
    have h1 : R ^ 4 ≤ Nat.sqrt d :=
      Nat.le_sqrt.mpr (by rw [show R ^ 4 * R ^ 4 = R ^ 8 by ring]; exact hR8)
    have h2 : R ^ 2 ≤ Nat.sqrt (Nat.sqrt d) :=
      Nat.le_sqrt.mpr (by rw [show R ^ 2 * R ^ 2 = R ^ 4 by ring]; exact h1)
    exact Nat.le_sqrt.mpr (by rw [show R * R = R ^ 2 by ring]; exact h2)
  have hr2 : 2 ≤ r := le_trans (by omega : 2 ≤ R) hR_le_r
  refine ⟨hr2, ?_⟩
  have hceil : (carryCodeBits q d r : ℝ) ≤ carryCodeBitsReal q d r + 1 := by
    rw [carryCodeBits_def]; refine le_of_lt (Nat.ceil_lt_add_one ?_)
    rw [carryCodeBitsReal_def]; have := linialShraibmanLambda_pos
    have := Real.logb_nonneg one_lt_two
      (by exact_mod_cast (by omega : 1 ≤ d + 1) : (1 : ℝ) ≤ (d : ℝ) + 1)
    positivity
  have h45 : 45 / Real.sqrt (r : ℝ) ≤ ε := by
    have hR_ge : (45 / ε) ^ 2 ≤ (R : ℝ) := by
      have := Nat.le_ceil ((45 / ε) ^ 2); change _ ≤ ((Nat.ceil ((45 / ε) ^ 2) + 2 : ℕ) : ℝ)
      push_cast; linarith
    have hsq := Real.sqrt_le_sqrt (le_trans hR_ge (by exact_mod_cast hR_le_r : (R : ℝ) ≤ (r : ℝ)))
    rw [Real.sqrt_sq (by positivity)] at hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
    linarith [(div_le_iff₀ hε).mp hsq]
  linarith [carryCodeBitsReal_error_le hd256 hq hr2 hr8,
    mul_le_mul_of_nonneg_right h45 (Nat.cast_nonneg d)]

private lemma carryBoolVec_mem_typicalCarryFinset_mod {q d r : ℕ} (hd : 3 ≤ d) (x y : ℕ) :
    carryBoolVec q d (x % q ^ (d - 2)) (y % q ^ (d - 2)) ∈
        typicalCarryFinset q d r (y % q ^ (d - 2)) ↔
      carryBoolVec q d x y ∈ typicalCarryFinset q d r y := by
  have hbuck : ∀ j : Fin r, digitBucket q d r (y % q ^ (d - 2)) j = digitBucket q d r y j :=
    fun j ↦ by ext i; simp only [digitBucket_def, Finset.mem_filter, baseQDigit_mod_pow i.2]
  have hbal : IsDigitBalanced q d r (y % q ^ (d - 2)) ↔ IsDigitBalanced q d r y := by
    simp only [isDigitBalanced_iff, hbuck]
  have hcarry : ∀ i : Fin (d - 2),
      carryBoolVec q d (x % q ^ (d - 2)) (y % q ^ (d - 2)) ⟨i.1, by omega⟩ =
        carryBoolVec q d x y ⟨i.1, by omega⟩ := fun i ↦ by
    simp only [carryBoolVec_apply, carryBool_mod_pow (by omega : i.1 + 1 ≤ d - 2)]
  simp only [mem_typicalCarryFinset_iff, hbal, hbuck, hcarry]

private lemma card_typical_pairs_fin_pow {q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r) :
    let K := q ^ (d - 2)
    21 * K ^ 2 ≤ 32 * ((Finset.univ : Finset (Fin K × Fin K)).filter fun p ↦
      carryBoolVec q d p.1.1 p.2.1 ∈ typicalCarryFinset q d r p.2.1).card := by
  intro K; let m := d - 2; have hm : 0 < m := by omega
  let badY := (Finset.univ : Finset (Fin K)).filter fun y ↦ ¬ IsDigitBalanced q d r y.1
  have hbadY : 4 * badY.card ≤ K := by
    let badYj (j : Fin r) := (Finset.univ : Finset (Fin K)).filter fun y ↦
      m * (bucketDigits q r j).card + q * digitBalancedTol d r < q * (digitBucket q d r y.1 j).card
    have hsub : badY ⊆ Finset.univ.biUnion badYj := fun y hy ↦ by
      have hnot := (Finset.mem_filter.mp hy).2; rw [isDigitBalanced_iff] at hnot; push Not at hnot
      rcases hnot with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hfj : ∀ j : Fin r, 4 * r * (badYj j).card ≤ K := fun j ↦ by
      have hch : (badYj j).card * (digitBalancedTol d r) ^ 2 ≤ m * K := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          chebyshev_fin_pow hq (Finset.univ : Finset (Fin m)) (bucketDigits q r j)
            (digitBalancedTol d r) (badYj j) fun y hy ↦ by
              rw [show (Finset.univ.filter fun i : Fin m ↦
                finPowEquivPi hq m y i ∈ bucketDigits q r j) = digitBucket q d r y.1 j by
                ext i; simp [bucketDigits_def, digitBucket_def], Finset.card_univ, Fintype.card_fin]
              have hltZ : (m : ℤ) * ((bucketDigits q r j).card : ℤ) +
                  (q : ℤ) * (digitBalancedTol d r : ℤ) <
                  (q : ℤ) * ((digitBucket q d r y.1 j).card : ℤ) := by
                exact_mod_cast (Finset.mem_filter.mp hy).2
              exact le_trans (by linarith) (le_abs_self _)
      have htol : 4 * r * m ≤ (digitBalancedTol d r) ^ 2 := by
        rw [digitBalancedTol_def]; have := Nat.lt_succ_sqrt (r * m); nlinarith
      exact Nat.le_of_mul_le_mul_left
        (by linarith [le_trans (Nat.mul_le_mul_left _ htol) hch] :
          m * (4 * r * (badYj j).card) ≤ m * K) hm
    have hsum : 4 * r * badY.card ≤ r * K :=
      calc 4 * r * badY.card ≤ 4 * r * (Finset.univ.biUnion badYj).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ ∑ j : Fin r, 4 * r * (badYj j).card := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin r, K := Finset.sum_le_sum fun j _ ↦ hfj j
        _ = r * K := by simp
    exact Nat.le_of_mul_le_mul_left (by linarith : r * (4 * badY.card) ≤ r * K) hr
  let goodY := (Finset.univ : Finset (Fin K)).filter fun y ↦ IsDigitBalanced q d r y.1
  have hgoodY : 3 * K ≤ 4 * goodY.card := by
    have : goodY.card + badY.card = K := by
      simpa [goodY, badY] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin K))) (p := fun y ↦ IsDigitBalanced q d r y.1)
    omega
  have hgoodX : ∀ y ∈ goodY, 7 * K ≤ 8 * ((Finset.univ : Finset (Fin K)).filter fun x ↦
        carryBoolVec q d x.1 y.1 ∈ typicalCarryFinset q d r y.1).card := fun y hy ↦ by
    have hbal : IsDigitBalanced q d r y.1 := (Finset.mem_filter.mp hy).2
    let badX := (Finset.univ : Finset (Fin K)).filter fun x ↦
      carryBoolVec q d x.1 y.1 ∉ typicalCarryFinset q d r y.1
    let Uj (j : Fin r) := (Finset.univ : Finset (Fin K)).filter fun x ↦
      (digitBucket q d r y.1 j).card * (upperCarryDigits q r j).card + q * carryCountTol d r <
        q * ((digitBucket q d r y.1 j).filter fun i ↦
          finPowEquivPi hq m x i ∈ upperCarryDigits q r j).card
    let Lj (j : Fin r) := (Finset.univ : Finset (Fin K)).filter fun x ↦
      q * ((digitBucket q d r y.1 j).filter fun i ↦
        finPowEquivPi hq m x i ∈ lowerCarryDigits q r j).card +
        q * carryCountTol d r < (digitBucket q d r y.1 j).card * (lowerCarryDigits q r j).card
    have hsubX : badX ⊆ Finset.univ.biUnion fun j : Fin r ↦ Uj j ∪ Lj j := fun x hx ↦ by
      have hnot' : ¬ ∀ j : Fin r,
          let B := digitBucket q d r y.1 j
          let k := (B.filter fun i ↦ carryBoolVec q d x.1 y.1 ⟨i.1, by omega⟩ = true).card
          q * k ≤ B.card * (upperCarryDigits q r j).card + q * carryCountTol d r ∧
            B.card * (lowerCarryDigits q r j).card ≤ q * k + q * carryCountTol d r :=
        fun h ↦ (Finset.mem_filter.mp hx).2 ((mem_typicalCarryFinset_iff ..).mpr ⟨hbal, h⟩)
      push Not at hnot'; rcases hnot' with ⟨j, hj⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union.mpr ?_⟩
      rcases not_and_or.mp hj with hhi | hlo
      · left
        have hk_le : ((digitBucket q d r y.1 j).filter fun i ↦
            carryBoolVec q d x.1 y.1 ⟨i.1, by omega⟩ = true).card ≤
            ((digitBucket q d r y.1 j).filter fun i ↦
              finPowEquivPi hq m x i ∈ upperCarryDigits q r j).card :=
          Finset.card_le_card fun i hi ↦ by
            rcases Finset.mem_filter.mp hi with ⟨hiB, hiC⟩; rw [carryBoolVec_apply] at hiC
            exact Finset.mem_filter.mpr ⟨hiB, (show finPowEquivPi hq m x i =
              ⟨baseQDigit q x.1 i.1, baseQDigit_lt hq x.1 i.1⟩ from
                Fin.ext (finPowEquivPi_apply_val hq m x i)).symm ▸
              carryBool_eq_true_imp_mem_upperCarryDigits hq j hiB hiC⟩
        have := Nat.mul_le_mul_left q hk_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · right
        have hk_ge : ((digitBucket q d r y.1 j).filter fun i ↦
            finPowEquivPi hq m x i ∈ lowerCarryDigits q r j).card ≤
            ((digitBucket q d r y.1 j).filter fun i ↦
              carryBoolVec q d x.1 y.1 ⟨i.1, by omega⟩ = true).card :=
          Finset.card_le_card fun i hi ↦ by
            rcases Finset.mem_filter.mp hi with ⟨hiB, hiL⟩
            have hiL' : (⟨baseQDigit q x.1 i.1, baseQDigit_lt hq x.1 i.1⟩ : Fin q) ∈
                lowerCarryDigits q r j := (show finPowEquivPi hq m x i =
              ⟨baseQDigit q x.1 i.1, baseQDigit_lt hq x.1 i.1⟩ from
                Fin.ext (finPowEquivPi_apply_val hq m x i)) ▸ hiL
            exact Finset.mem_filter.mpr ⟨hiB, by
              rw [carryBoolVec_apply]
              exact mem_lowerCarryDigits_imp_carryBool_eq_true hq hr j hiB hiL'⟩
        have := Nat.mul_le_mul_left q hk_ge
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hUj : ∀ j : Fin r,
        (Uj j).card * (carryCountTol d r) ^ 2 ≤ (digitBucket q d r y.1 j).card * K :=
      fun j ↦ chebyshev_fin_pow hq (digitBucket q d r y.1 j) (upperCarryDigits q r j)
        (carryCountTol d r) (Uj j) fun x hx ↦ by
        have hltZ : ((digitBucket q d r y.1 j).card : ℤ) * ((upperCarryDigits q r j).card : ℤ) +
            (q : ℤ) * (carryCountTol d r : ℤ) < (q : ℤ) * (((digitBucket q d r y.1 j).filter fun i ↦
              finPowEquivPi hq m x i ∈ upperCarryDigits q r j).card : ℤ) := by
          exact_mod_cast (Finset.mem_filter.mp hx).2
        exact le_trans (by linarith) (le_abs_self _)
    have hLj : ∀ j : Fin r,
        (Lj j).card * (carryCountTol d r) ^ 2 ≤ (digitBucket q d r y.1 j).card * K :=
      fun j ↦ chebyshev_fin_pow hq (digitBucket q d r y.1 j) (lowerCarryDigits q r j)
        (carryCountTol d r) (Lj j) fun x hx ↦ by
        have hltZ : (q : ℤ) * (((digitBucket q d r y.1 j).filter fun i ↦
              finPowEquivPi hq m x i ∈ lowerCarryDigits q r j).card : ℤ) +
            (q : ℤ) * (carryCountTol d r : ℤ) <
            ((digitBucket q d r y.1 j).card : ℤ) * ((lowerCarryDigits q r j).card : ℤ) := by
          exact_mod_cast (Finset.mem_filter.mp hx).2
        exact le_trans (by linarith) (neg_le_abs _)
    have hbadX_mul : badX.card * (carryCountTol d r) ^ 2 ≤ 2 * m * K :=
      calc badX.card * (carryCountTol d r) ^ 2
          ≤ (∑ j : Fin r, ((Uj j).card + (Lj j).card)) * (carryCountTol d r) ^ 2 :=
            Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hsubX)
              (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _)))
        _ = ∑ j : Fin r,
              ((Uj j).card * (carryCountTol d r) ^ 2 + (Lj j).card * (carryCountTol d r) ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j : Fin r,
              ((digitBucket q d r y.1 j).card * K + (digitBucket q d r y.1 j).card * K) :=
            Finset.sum_le_sum fun j _ ↦ Nat.add_le_add (hUj j) (hLj j)
        _ = 2 * m * K := by
            simp_rw [← two_mul, ← Finset.mul_sum, ← Finset.sum_mul,
              sum_card_digitBucket hq hr y.1]; ring
    have htolC : 16 * m ≤ (carryCountTol d r) ^ 2 := by
      rw [carryCountTol_def]
      have := Nat.lt_succ_sqrt (r * m); have := Nat.le_mul_of_pos_left m hr; nlinarith
    have hbadX : 8 * badX.card ≤ K := Nat.le_of_mul_le_mul_left
      (by linarith [le_trans (Nat.mul_le_mul_left _ htolC) hbadX_mul] :
        (2 * m) * (8 * badX.card) ≤ (2 * m) * K) (by omega)
    have : ((Finset.univ : Finset (Fin K)).filter fun x ↦
        carryBoolVec q d x.1 y.1 ∈ typicalCarryFinset q d r y.1).card + badX.card = K := by
      simpa [badX] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin K)))
        (p := fun x ↦ carryBoolVec q d x.1 y.1 ∈ typicalCarryFinset q d r y.1)
    omega
  have hsum_pairs : ∑ y ∈ goodY, ((Finset.univ : Finset (Fin K)).filter fun x ↦
        carryBoolVec q d x.1 y.1 ∈ typicalCarryFinset q d r y.1).card ≤
      ((Finset.univ : Finset (Fin K × Fin K)).filter fun p ↦
        carryBoolVec q d p.1.1 p.2.1 ∈ typicalCarryFinset q d r p.2.1).card := by
    simp only [Finset.card_filter]
    refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) ?_
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type fun p : Fin K × Fin K ↦
      if carryBoolVec q d p.1.1 p.2.1 ∈ typicalCarryFinset q d r p.2.1 then 1 else 0).symm.le
  refine le_trans ?_ (Nat.mul_le_mul_left 32 hsum_pairs)
  calc 21 * K ^ 2 = 7 * (3 * K) * K := by ring
    _ ≤ 7 * (4 * goodY.card) * K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgoodY)
    _ = 4 * ∑ _y ∈ goodY, 7 * K := by simp; ring
    _ ≤ 4 * ∑ y ∈ goodY, 8 * ((Finset.univ : Finset (Fin K)).filter fun x ↦
          carryBoolVec q d x.1 y.1 ∈ typicalCarryFinset q d r y.1).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum hgoodX)
    _ = 32 * ∑ y ∈ goodY, ((Finset.univ : Finset (Fin K)).filter fun x ↦
          carryBoolVec q d x.1 y.1 ∈ typicalCarryFinset q d r y.1).card := by
        rw [← Finset.mul_sum]; ring

/-- Typical carry pair concentration on $[1, N]^2$: whenever $0 < q$, $3 \le d$, $0 < r$, and
$q^{d - 2} \le N$, at least a $1/10$ fraction of pairs $(x, y) \in [1, N]^2$ satisfy
`carryBoolVec q d x y ∈ typicalCarryFinset q d r y`. -/
theorem sq_le_ten_mul_card_typical_pairs {N q d r : ℕ} (hq : 0 < q) (hd : 3 ≤ d) (hr : 0 < r)
    (hN : q ^ (d - 2) ≤ N) :
    N ^ 2 ≤ 10 * ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
      carryBoolVec q d p.1 p.2 ∈ typicalCarryFinset q d r p.2).card := by
  let K := q ^ (d - 2); have hK : 0 < K := pow_pos hq (d - 2)
  let M := N / K; have hM : 1 ≤ M := Nat.div_pos hN hK
  let goodK := (Finset.univ : Finset (Fin K × Fin K)).filter fun p ↦
    carryBoolVec q d p.1.1 p.2.1 ∈ typicalCarryFinset q d r p.2.1
  let goodN := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
    carryBoolVec q d p.1 p.2 ∈ typicalCarryFinset q d r p.2
  let lift (a : Fin M) (u : Fin K) : ℕ := if u.1 = 0 then (a.1 + 1) * K else a.1 * K + u.1
  have hlift_mod : ∀ a u, lift a u % K = u.1 := fun a u ↦ by
    dsimp only [lift]; split_ifs with h0
    · rw [Nat.mul_mod_left, h0]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.2]
  have hlift_mem : ∀ a u, lift a u ∈ Finset.Icc 1 N := fun a u ↦ by
    have hMK : M * K ≤ N := Nat.div_mul_le_self N K
    have haK : (a.1 + 1) * K ≤ M * K := Nat.mul_le_mul_right K a.2
    simp only [Finset.mem_Icc, lift]; split_ifs with h0
    · exact ⟨le_trans hK (Nat.le_mul_of_pos_left K (Nat.succ_pos _)), le_trans haK hMK⟩
    · have hu : 1 ≤ u.1 := Nat.pos_of_ne_zero h0
      have hlt : a.1 * K + u.1 < (a.1 + 1) * K := by rw [add_mul, one_mul]; omega
      exact ⟨by omega, le_trans (le_of_lt hlt) (le_trans haK hMK)⟩
  have hlift_inj : ∀ a₁ u₁ a₂ u₂, lift a₁ u₁ = lift a₂ u₂ → a₁ = a₂ ∧ u₁ = u₂ := by
    intro a₁ u₁ a₂ u₂ hEq
    have hu : u₁ = u₂ := Fin.ext (by rw [← hlift_mod a₁ u₁, ← hlift_mod a₂ u₂, hEq])
    subst hu; refine ⟨Fin.ext ?_, rfl⟩; dsimp only [lift] at hEq; split_ifs at hEq with h0
    · have := Nat.eq_of_mul_eq_mul_right hK hEq; omega
    · exact Nat.eq_of_mul_eq_mul_right hK (by omega : a₁.1 * K = a₂.1 * K)
  have hcard_lift : M ^ 2 * goodK.card ≤ goodN.card := by
    rw [show M ^ 2 * goodK.card = ((Finset.univ : Finset (Fin M × Fin M)) ×ˢ goodK).card by
      simp [sq]]
    refine Finset.card_le_card_of_injOn (fun t ↦ (lift t.1.1 t.2.1, lift t.1.2 t.2.2))
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlift_mem _ _, hlift_mem _ _⟩, by
        rw [← carryBoolVec_mem_typicalCarryFinset_mod hd, hlift_mod, hlift_mod]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp ht).2).2⟩)
      (fun _ _ _ _ hEq ↦ by
        have h1 := hlift_inj _ _ _ _ (Prod.mk.inj hEq).1
        have h2 := hlift_inj _ _ _ _ (Prod.mk.inj hEq).2
        exact Prod.ext (Prod.ext h1.1 h2.1) (Prod.ext h1.2 h2.2))
  have hN_le : N ≤ 2 * (M * K) := by
    have := Nat.div_add_mod N K; have := Nat.mod_lt N hK
    have : K ≤ M * K := Nat.le_mul_of_pos_left K hM; dsimp only [M] at this ⊢; nlinarith
  exact Nat.le_of_mul_le_mul_left (calc 21 * N ^ 2
      ≤ 21 * (2 * (M * K)) ^ 2 := Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hN_le 2)
    _ = 4 * M ^ 2 * (21 * K ^ 2) := by ring
    _ ≤ 4 * M ^ 2 * (32 * goodK.card) := Nat.mul_le_mul_left _ (card_typical_pairs_fin_pow hq hd hr)
    _ = 128 * (M ^ 2 * goodK.card) := by ring
    _ ≤ 128 * goodN.card := Nat.mul_le_mul_left 128 hcard_lift
    _ ≤ 21 * (10 * goodN.card) := by omega) (by decide)

end TypicalCarryConcentration

end Papers.arxiv_2102_00421
