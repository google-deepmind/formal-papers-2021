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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2102_07974.CesaroAndStability
public import Papers.arxiv_2102_07974.IntervalAnalysis
public import Papers.arxiv_2102_07974.ModelAndDynamics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coexistence of Attracting Nash Equilibrium and Chaos

This module formalizes Section 6.2 (Proposition 6.4 and Corollary 6.5) of
*Follow-the-Regularized-Leader Routes to Chaos in Routing Games* (Bielawski, Chotibut, Falniowski,
Kosiorowski, Misiurewicz, and Piliouras, arXiv:2102.07974v2), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07974.coexistenceReg`,
  `Papers.arxiv_2102_07974.auxReg_coexistenceReg`,
  `Papers.arxiv_2102_07974.psiOf_coexistenceReg`,
  `Papers.arxiv_2102_07974.deriv_psiOf_coexistenceReg`,
  `Papers.arxiv_2102_07974.isSSCRegularizer_coexistenceReg`: the perturbed
  Shannon-plus-log-barrier regularizer in $\mathbf{SSC}$.
* `Papers.arxiv_2102_07974.abs_deriv_forelMap_coexistenceReg_lt_one`,
  `Papers.arxiv_2102_07974.exists_open_Ioo_subset_basin_coexistenceReg`,
  `Papers.arxiv_2102_07974.coexistence_attracting_nash_and_chaos`: Proposition 6.4 showing that
  at $a = 3.25$ and $b = 0.61$, the Nash equilibrium $b$ is linearly attracting with a
  positive-measure basin while $f_{a,b}$ has a period-$6$ orbit, topological entropy
  $\ge (\log 2)/6 > 0$, and Li–Yorke chaos on $(0, 1)$ and $[0, 1]$.
* `Papers.arxiv_2102_07974.exists_forel_coexistence_positive_measure_chaos_even_periods`:
  Corollary 6.5 combining unique socially optimal Nash equilibrium, global Cesàro convergence on
  $(0, 1)$, positive-measure local trajectory convergence, Li–Yorke chaos, positive topological
  entropy, and all even minimal periods $2m$.

## Source correspondence

* Section 6.2 (`\label{sec:coexistsence}`), Proposition 6.4, Corollary 6.5:
  `coexistenceReg`, `auxReg_coexistenceReg`, `psiOf_coexistenceReg`, `deriv_psiOf_coexistenceReg`,
  `isSSCRegularizer_coexistenceReg`, `coexistence_attracting_nash_and_chaos`,
  `exists_forel_coexistence_positive_measure_chaos_even_periods`.

## Formalization notes

See `README.md#formalization-notes` regarding (1) the wording "symmetric linear congestion
games" in Corollary 6.5 (for symmetric $b = 1/2$, no periodic point has minimal period $> 2$ and
Li–Yorke chaos is impossible, proved in `LargeDemandAndSymmetric.lean`, whereas coexistence holds
for asymmetric $b = 0.61 \in (0, 1)$) and (2) the sign convention of the perturbation term in the
captions of Figures 1–3 versus Section 6.2.
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Set Function Filter Topology MeasureTheory

/-! ### Section 6.2: Coexistence of Attracting Nash Equilibrium and Chaos -/

/-- The perturbed Shannon-plus-log-barrier regularizer
$R(x, y) = x \log x + y \log y + 0.4167(\log(x + 0.1) + \log(y + 0.1))$ inducing the FoReL
homeomorphism $\Psi(x) = \log(1 - x) - \log x + 0.4167\left(\frac{1}{1.1 - x} -
\frac{1}{x + 0.1}\right)$ that exhibits coexistence of a locally attracting Nash equilibrium and
chaos. -/
noncomputable def coexistenceReg (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.log p.1 + p.2 * Real.log p.2 +
    (4167 / 10000 : ℝ) * (Real.log (p.1 + 1 / 10) + Real.log (p.2 + 1 / 10))

theorem coexistenceReg_def (p : ℝ × ℝ) :
    coexistenceReg p =
      p.1 * Real.log p.1 + p.2 * Real.log p.2 +
        (4167 / 10000 : ℝ) * (Real.log (p.1 + 1 / 10) + Real.log (p.2 + 1 / 10)) :=
  rfl

@[simp, grind =]
theorem coexistenceReg_apply (p : ℝ × ℝ) :
    coexistenceReg p =
      p.1 * Real.log p.1 + p.2 * Real.log p.2 +
        (4167 / 10000 : ℝ) * (Real.log (p.1 + 1 / 10) + Real.log (p.2 + 1 / 10)) :=
  rfl

/-- One-dimensional restriction of `coexistenceReg` on $(0, 1)$:
$r(x) = (1 - x) \log(1 - x) + x \log x + 0.4167 \log(-x^2 + x + 0.11)$. -/
theorem auxReg_coexistenceReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxReg coexistenceReg x =
      (1 - x) * Real.log (1 - x) + x * Real.log x +
        (4167 / 10000 : ℝ) * Real.log (-x ^ 2 + x + 11 / 100) := by
  simp only [auxReg_apply, coexistenceReg_apply]
  have hx1 : 0 < x + 1 / 10 := by linarith [hx.1]
  have hx2 : 0 < 1 - x + 1 / 10 := by linarith [hx.2]
  rw [← Real.log_mul hx1.ne' hx2.ne']
  have hpoly : (x + 1 / 10) * (1 - x + 1 / 10) = -x ^ 2 + x + 11 / 100 := by ring
  rw [hpoly]
  ring

/-- Derivative of `auxReg coexistenceReg` at any point $x \in (0, 1)$. -/
theorem hasDerivAt_auxReg_coexistenceReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxReg coexistenceReg)
      (-(Real.log (1 - x) - Real.log x +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hx10 : x + 1 / 10 ≠ 0 := by linarith [hx.1]
  have hx11 : 1 - x + 1 / 10 ≠ 0 := by linarith [hx.2]
  have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hadd10 : HasDerivAt (fun y : ℝ ↦ y + 1 / 10) 1 x :=
    (hasDerivAt_id x).add_const (1 / 10 : ℝ)
  have hsub11 : HasDerivAt (fun y : ℝ ↦ 1 - y + 1 / 10) (-1) x :=
    hsub1.add_const (1 / 10 : ℝ)
  have hterm1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
  have hterm2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
      ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
    hsub1.mul (hsub1.log hx1)
  have hterm3 : HasDerivAt (fun y : ℝ ↦ Real.log (y + 1 / 10))
      (1 / (x + 1 / 10)) x :=
    hadd10.log hx10
  have hterm4 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y + 1 / 10))
      (-1 / (1 - x + 1 / 10)) x :=
    hsub11.log hx11
  have hcomb : HasDerivAt (auxReg coexistenceReg)
      ((1 * Real.log x + x * x⁻¹) +
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) +
        (4167 / 10000 : ℝ) *
          (1 / (x + 1 / 10) + -1 / (1 - x + 1 / 10))) x :=
    (hterm1.add hterm2).add ((hterm3.add hterm4).const_mul (4167 / 10000 : ℝ))
  convert hcomb using 1
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have hx1x1 : (1 - x) * (-1 / (1 - x)) = -1 := mul_div_cancel₀ (-1 : ℝ) hx1
  have h11 : 1 - x + 1 / 10 = 11 / 10 - x := by ring
  rw [hxx, hx1x1, h11]
  ring

/-- Explicit formula for $\Psi(x) = -r'(x)$ associated with `coexistenceReg` on $(0, 1)$:
$\Psi(x) = \log(1 - x) - \log x + 0.4167\left(\frac{1}{1.1 - x} - \frac{1}{x + 0.1}\right)$. -/
theorem psiOf_coexistenceReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf coexistenceReg x =
      Real.log (1 - x) - Real.log x +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)) := by
  rw [psiOf_apply, (hasDerivAt_auxReg_coexistenceReg hx).deriv, neg_neg]

/-- Derivative of `psiOf coexistenceReg` at any point $x \in (0, 1)$. -/
theorem hasDerivAt_psiOf_coexistenceReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (psiOf coexistenceReg)
      (-1 / (1 - x) - 1 / x +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2)) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hx10 : x + 1 / 10 ≠ 0 := by linarith [hx.1]
  have hx11 : 11 / 10 - x ≠ 0 := by linarith [hx.2]
  have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hsub11 : HasDerivAt (fun y : ℝ ↦ 11 / 10 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (11 / 10 : ℝ)
  have hadd10 : HasDerivAt (fun y : ℝ ↦ y + 1 / 10) 1 x :=
    (hasDerivAt_id x).add_const (1 / 10 : ℝ)
  have hlog1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log hx1).comp x hsub1
  have hlog2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hinv11 : HasDerivAt (fun y : ℝ ↦ (11 / 10 - y)⁻¹) (-(-1) / (11 / 10 - x) ^ 2) x :=
    hsub11.inv hx11
  have hinv10 : HasDerivAt (fun y : ℝ ↦ (y + 1 / 10)⁻¹) (-1 / (x + 1 / 10) ^ 2) x :=
    hadd10.inv hx10
  have hformula : HasDerivAt
      (fun y : ℝ ↦ Real.log (1 - y) - Real.log y +
        (4167 / 10000 : ℝ) * ((11 / 10 - y)⁻¹ - (y + 1 / 10)⁻¹))
      (((1 - x)⁻¹ * (-1) - x⁻¹) +
        (4167 / 10000 : ℝ) *
          (-(-1) / (11 / 10 - x) ^ 2 - -1 / (x + 1 / 10) ^ 2)) x :=
    (hlog1.sub hlog2).add ((hinv11.sub hinv10).const_mul (4167 / 10000 : ℝ))
  have heq :
      (fun y : ℝ ↦ Real.log (1 - y) - Real.log y +
        (4167 / 10000 : ℝ) * ((11 / 10 - y)⁻¹ - (y + 1 / 10)⁻¹)) =ᶠ[nhds x]
      psiOf coexistenceReg := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp only [psiOf_coexistenceReg hy, one_div]
  convert heq.hasDerivAt_iff.mp hformula using 1
  ring

/-- Explicit formula for $\Psi'(x)$ associated with `coexistenceReg` on $(0, 1)$:
$\Psi'(x) = -\frac{1}{1 - x} - \frac{1}{x} +
0.4167\left(\frac{1}{(1.1 - x)^2} + \frac{1}{(x + 0.1)^2}\right)$. -/
theorem deriv_psiOf_coexistenceReg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (psiOf coexistenceReg) x =
      -1 / (1 - x) - 1 / x +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2) :=
  (hasDerivAt_psiOf_coexistenceReg hx).deriv

/-- The perturbed Shannon-plus-log-barrier regularizer `coexistenceReg` belongs to the class
$\mathbf{SSC}$ of steep symmetric convex regularizers. -/
theorem isSSCRegularizer_coexistenceReg : IsSSCRegularizer coexistenceReg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp1 : p.1 ≠ 0 := hp.1.1.ne'
    have hp2 : p.2 ≠ 0 := hp.2.1.ne'
    have hp1_10 : p.1 + 1 / 10 ≠ 0 := by linarith [hp.1.1]
    have hp2_10 : p.2 + 1 / 10 ≠ 0 := by linarith [hp.2.1]
    have hcd : ContDiffAt ℝ 2 coexistenceReg p := by
      unfold coexistenceReg
      refine ((contDiffAt_fst.mul (contDiffAt_fst.log hp1)).add
        (contDiffAt_snd.mul (contDiffAt_snd.log hp2))).add
        (contDiffAt_const.mul
          (((contDiffAt_fst.add contDiffAt_const).log hp1_10).add
            ((contDiffAt_snd.add contDiffAt_const).log hp2_10)))
    exact hcd.contDiffWithinAt
  · intro x _ y _
    simp only [coexistenceReg_apply]
    ring
  · intro x hx
    have hneg_eq : iteratedDeriv 2 (auxReg coexistenceReg) x = -deriv (psiOf coexistenceReg) x := by
      rw [IsSSCRegularizer.deriv_psiOf, neg_neg]
    rw [hneg_eq, deriv_psiOf_coexistenceReg hx]
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hx11 : 0 < 11 / 10 - x := by linarith [hx.2]
    have hx10 : 0 < x + 1 / 10 := by linarith [hx.1]
    have hnum_pos :
        0 < (11 / 10 - x) ^ 2 * (x + 1 / 10) ^ 2 -
          (4167 / 10000 : ℝ) * (x * (1 - x)) * ((x + 1 / 10) ^ 2 + (11 / 10 - x) ^ 2) := by
      have hsq :
          (11 / 10 - x) ^ 2 * (x + 1 / 10) ^ 2 -
            (4167 / 10000 : ℝ) * (x * (1 - x)) * ((x + 1 / 10) ^ 2 + (11 / 10 - x) ^ 2) =
          ((1833400 * (x * (1 - x)) - 144187) ^ 2 + 1394249031) /
            (1833400 * 1000000) := by
        ring
      rw [hsq]
      positivity
    have hden_pos : 0 < x * (1 - x) * (11 / 10 - x) ^ 2 * (x + 1 / 10) ^ 2 := by positivity
    have hquot :
        -(-1 / (1 - x) - 1 / x +
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2)) =
        ((11 / 10 - x) ^ 2 * (x + 1 / 10) ^ 2 -
          (4167 / 10000 : ℝ) * (x * (1 - x)) * ((x + 1 / 10) ^ 2 + (11 / 10 - x) ^ 2)) /
          (x * (1 - x) * (11 / 10 - x) ^ 2 * (x + 1 / 10) ^ 2) := by
      set a₁ : ℝ := 1 - x
      set a₂ : ℝ := 11 / 10 - x
      set a₃ : ℝ := x + 1 / 10
      have ha₁ : a₁ ≠ 0 := hx1.ne'
      have hx0' : x ≠ 0 := hx0.ne'
      have ha₂ : a₂ ≠ 0 := hx11.ne'
      have ha₃ : a₃ ≠ 0 := hx10.ne'
      rw [eq_div_iff hden_pos.ne']
      calc
        -(-1 / a₁ - 1 / x + (4167 / 10000 : ℝ) * (1 / a₂ ^ 2 + 1 / a₃ ^ 2)) *
            (x * a₁ * a₂ ^ 2 * a₃ ^ 2)
          = (x + a₁) * a₂ ^ 2 * a₃ ^ 2 -
              (4167 / 10000 : ℝ) * (x * a₁) * (a₃ ^ 2 + a₂ ^ 2) := by
            field_simp [ha₁, hx0', ha₂, ha₃]; ring
        _ = a₂ ^ 2 * a₃ ^ 2 - (4167 / 10000 : ℝ) * (x * a₁) * (a₃ ^ 2 + a₂ ^ 2) := by
            rw [show x + a₁ = 1 by dsimp [a₁]; ring, one_mul]
    rw [hquot]
    exact div_pos hnum_pos hden_pos
  · have hlim_log : Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      Real.tendsto_log_nhdsGT_zero
    have hcont_rest : ContinuousAt (fun x : ℝ ↦ -Real.log (1 - x) -
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10))) 0 :=
      (((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg).sub
        (continuousAt_const.mul
          ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)).sub
            (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num))))
    have heq : (fun x : ℝ ↦ Real.log x + (-Real.log (1 - x) -
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        deriv (auxReg coexistenceReg) := by
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds zero_lt_one))
      filter_upwards [hIoo] with x hx
      rw [(hasDerivAt_auxReg_coexistenceReg hx).deriv]
      ring
    exact (hlim_log.atBot_add (hcont_rest.tendsto.mono_left nhdsWithin_le_nhds)).congr' heq

/-- At $a = 3.25$ and $b = 0.61$, the Nash equilibrium $b = 61 / 100$ is a linearly attracting
fixed point of $f_{a,b} = \mathrm{forelMap}\;\mathrm{coexistenceReg}\;(325 / 100)\;(61 / 100)$:
$|f'_{a,b}(b)| < 1$. -/
theorem abs_deriv_forelMap_coexistenceReg_lt_one :
    |deriv (forelMap coexistenceReg (325 / 100) (61 / 100)) (61 / 100)| < 1 := by
  have hb : (61 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [isSSCRegularizer_coexistenceReg.abs_deriv_forelMap_self_lt_one_iff hb,
    deriv_psiOf_coexistenceReg hb]
  constructor <;> norm_num

/-- If a map $f : \mathbb{R} \to \mathbb{R}$ fixes $p \in (0, 1)$ and is differentiable at $p$
with $|f'(p)| < 1$, then there exists an open subinterval $U = (p - \eta, p + \eta) \subseteq
(0, 1)$ containing $p$ with positive Lebesgue measure $\mathrm{volume}(U) > 0$ such that every
trajectory starting in $U$ converges to $p$. -/
private lemma exists_open_Ioo_basin_of_abs_deriv_lt_one {f : ℝ → ℝ} {p d : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hfp : f p = p)
    (hdf : HasDerivAt f d p) (hd : |d| < 1) :
    ∃ u v : ℝ, 0 < u ∧ u < p ∧ p < v ∧ v < 1 ∧
      0 < MeasureTheory.volume (Set.Ioo u v) ∧
      ∀ x ∈ Set.Ioo u v, Filter.Tendsto (fun n : ℕ ↦ f^[n] x) Filter.atTop (nhds p) := by
  let r : ℝ := (1 + |d|) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg d]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hε : 0 < (1 - |d|) / 2 := by linarith
  have hlim : Filter.Tendsto (slope f p) (nhdsWithin p {p}ᶜ) (nhds d) :=
    hasDerivAt_iff_tendsto_slope.mp hdf
  have hev : ∀ᶠ x : ℝ in nhdsWithin p {p}ᶜ, |slope f p x - d| < (1 - |d|) / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hlim ((1 - |d|) / 2) hε] with x hx
    simpa [Real.dist_eq] using hx
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := hev
  let η : ℝ := min δ (min (p / 2) ((1 - p) / 2))
  have hη_pos : 0 < η :=
    lt_min hδ_pos (lt_min (half_pos hp.1) (half_pos (sub_pos.mpr hp.2)))
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_p : η ≤ p / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_1p : η ≤ (1 - p) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcontract : ∀ x : ℝ, |x - p| < η → |f x - p| ≤ r * |x - p| := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp; simp [hfp]
    · have hdist : dist x p < δ := by rw [Real.dist_eq]; exact hx.trans_le hη_le_δ
      have hslope := hball hdist hxp
      rw [slope_def_field, hfp] at hslope
      have htri : |(f x - p) / (x - p)| ≤ |d| + |(f x - p) / (x - p) - d| := by
        simpa using abs_add_le d ((f x - p) / (x - p) - d)
      have hquot_le : |(f x - p) / (x - p)| ≤ r := by dsimp [r]; linarith
      have hxp_pos : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hxp)
      rw [abs_div] at hquot_le
      exact (div_le_iff₀ hxp_pos).mp hquot_le
  have hiter_bound : ∀ x : ℝ, |x - p| < η → ∀ n : ℕ,
      |f^[n] x - p| < η ∧ |f^[n] x - p| ≤ r ^ n * |x - p| := by
    intro x hx n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep := hcontract (f^[n] x) ih.1
      have hle : |f (f^[n] x) - p| ≤ r ^ (n + 1) * |x - p| := by
        calc
          |f (f^[n] x) - p| ≤ r * |f^[n] x - p| := hstep
          _ ≤ r * (r ^ n * |x - p|) := mul_le_mul_of_nonneg_left ih.2 hr_pos.le
          _ = r ^ (n + 1) * |x - p| := by rw [pow_succ', mul_assoc]
      have hpow_le : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
      have hlt_η : |f (f^[n] x) - p| < η := by
        calc
          |f (f^[n] x) - p| ≤ r ^ (n + 1) * |x - p| := hle
          _ ≤ 1 * |x - p| := mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
          _ < η := by linarith
      exact ⟨hlt_η, hle⟩
  refine ⟨p - η, p + η, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  · intro x hx
    have hx_abs : |x - p| < η := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ r ^ n * |x - p|) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const |x - p|
    have hsub0 : Filter.Tendsto (fun n : ℕ ↦ f^[n] x - p) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact (hiter_bound x hx_abs n).2) hlim0
    simpa using hsub0.add (tendsto_const_nhds (x := p))

/-- At $a = 3.25$ and $b = 0.61$, there exists a non-empty open subinterval
$U = (u, v) \subseteq (0, 1)$ containing $b = 0.61$ with positive Lebesgue measure such that for
every initial point $x \in U$, the FoReL trajectory $f_{a,b}^n(x)$ converges to the Nash
equilibrium $b$. -/
theorem exists_open_Ioo_subset_basin_coexistenceReg :
    ∃ u v : ℝ, 0 < u ∧ u < 61 / 100 ∧ 61 / 100 < v ∧ v < 1 ∧
      0 < MeasureTheory.volume (Set.Ioo u v) ∧
      ∀ x ∈ Set.Ioo u v,
        Filter.Tendsto
          (fun n : ℕ ↦ (forelMap coexistenceReg (325 / 100) (61 / 100))^[n] x)
          Filter.atTop (nhds (61 / 100)) := by
  have hb : (61 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfb : forelMap coexistenceReg (325 / 100) (61 / 100) (61 / 100) = 61 / 100 :=
    isSSCRegularizer_coexistenceReg.forelMap_self (325 / 100) hb
  have hdf :=
    (isSSCRegularizer_coexistenceReg.hasDerivAt_forelMap (325 / 100) (61 / 100)
      hb).differentiableAt.hasDerivAt
  exact exists_open_Ioo_basin_of_abs_deriv_lt_one hb hfb hdf
    abs_deriv_forelMap_coexistenceReg_lt_one

/-! #### Explicit rational bounds on $\Psi$ and $\xi$ via Taylor series for $\log\frac{1+u}{1-u}$ -/

@[reducible] private noncomputable def logRatioLower (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)

@[reducible] private noncomputable def logRatioUpper (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - u ^ 2)))

private lemma hasDerivAt_log_one_add_sub_log_one_sub {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - Real.log (1 - s))
      (1 / (1 + t) - -1 / (1 - t)) t := by
  have h1 : 1 + t ≠ 0 := by linarith [ht.1]
  have h2 : 1 - t ≠ 0 := by linarith [ht.2]
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  exact (hd1.log h1).sub (hd2.log h2)

private lemma hasDerivAt_logRatioLower (t : ℝ) :
    HasDerivAt logRatioLower (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1; push_cast; ring
  have h5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t := by
    convert (hasDerivAt_pow 5 t).div_const (5 : ℝ) using 1; push_cast; ring
  have h7 : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 7) (t ^ 6) t := by
    convert (hasDerivAt_pow 7 t).div_const (7 : ℝ) using 1; push_cast; ring
  exact (((h1.add h3).add h5).add h7).const_mul 2

private lemma logRatioLower_le_log_and_log_le_logRatioUpper {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    logRatioLower u ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ logRatioUpper u := by
  have hu_pos1 : 0 < 1 + u := by linarith
  have hu_pos2 : 0 < 1 - u := by linarith
  have hu_sq : 0 < 1 - u ^ 2 := by
    have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [this]; positivity
  rw [Real.log_div hu_pos1.ne' hu_pos2.ne']
  let φ₁ : ℝ → ℝ := fun s ↦ (Real.log (1 + s) - Real.log (1 - s)) - logRatioLower s
  have hφ₁_deriv : ∀ t ∈ Set.Icc 0 u,
      HasDerivAt φ₁ (2 * t ^ 8 / ((1 + t) * (1 - t))) t := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hu1⟩
    convert (hasDerivAt_log_one_add_sub_log_one_sub ht_Ioo).sub (hasDerivAt_logRatioLower t) using 1
    have h1t : 1 + t ≠ 0 := by linarith [ht_Ioo.1]
    have h2t : 1 - t ≠ 0 := by linarith [ht_Ioo.2]
    field_simp [h1t, h2t]; ring
  have hφ₁_mono : MonotoneOn φ₁ (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hφ₁_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ₁_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht_cc : t ∈ Set.Icc 0 u := interior_subset ht
    rw [(hφ₁_deriv t ht_cc).deriv]
    have : 0 < 1 + t := by linarith [ht_cc.1]
    have : 0 < 1 - t := by linarith [ht_cc.2, hu1]
    positivity
  have hφ₁_0 : φ₁ 0 = 0 := by dsimp [φ₁, logRatioLower]; simp
  have hlow : logRatioLower u ≤ Real.log (1 + u) - Real.log (1 - u) := by
    have hle := hφ₁_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [hφ₁_0] at hle; dsimp [φ₁] at hle; linarith
  let Q : ℝ → ℝ := fun s ↦ logRatioLower s + 2 * (s ^ 9 / 9 / (1 - u ^ 2))
  let φ₂ : ℝ → ℝ := fun s ↦ Q s - (Real.log (1 + s) - Real.log (1 - s))
  have hQ_deriv : ∀ t : ℝ,
      HasDerivAt Q (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) + 2 * (t ^ 8 / (1 - u ^ 2))) t := by
    intro t
    have h9 : HasDerivAt (fun s : ℝ ↦ 2 * (s ^ 9 / 9 / (1 - u ^ 2)))
        (2 * (t ^ 8 / (1 - u ^ 2))) t := by
      convert (((hasDerivAt_pow 9 t).div_const (9 : ℝ)).div_const (1 - u ^ 2)).const_mul 2 using 1
      push_cast; ring
    exact (hasDerivAt_logRatioLower t).add h9
  have hφ₂_deriv : ∀ t ∈ Set.Icc 0 u,
      HasDerivAt φ₂ (2 * t ^ 8 * (u - t) * (u + t) / ((1 - u ^ 2) * (1 + t) * (1 - t))) t := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hu1⟩
    convert (hQ_deriv t).sub (hasDerivAt_log_one_add_sub_log_one_sub ht_Ioo) using 1
    have h1t : 1 + t ≠ 0 := by linarith [ht_Ioo.1]
    have h2t : 1 - t ≠ 0 := by linarith [ht_Ioo.2]
    have hu_sq_ne : 1 - u ^ 2 ≠ 0 := hu_sq.ne'
    field_simp [h1t, h2t, hu_sq_ne]; ring
  have hφ₂_mono : MonotoneOn φ₂ (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hφ₂_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ₂_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht_cc : t ∈ Set.Icc 0 u := interior_subset ht
    rw [(hφ₂_deriv t ht_cc).deriv]
    have : 0 < 1 + t := by linarith [ht_cc.1]
    have : 0 < 1 - t := by linarith [ht_cc.2, hu1]
    have : 0 ≤ u - t := sub_nonneg.mpr ht_cc.2
    have : 0 ≤ u + t := by linarith [ht_cc.1, hu0]
    positivity
  have hφ₂_0 : φ₂ 0 = 0 := by dsimp [φ₂, Q, logRatioLower]; simp
  have hhigh : Real.log (1 + u) - Real.log (1 - u) ≤ logRatioUpper u := by
    have hle := hφ₂_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [hφ₂_0] at hle
    have hQu : Q u = logRatioUpper u := by
      dsimp [Q, logRatioLower, logRatioUpper]; rw [div_div]
      ring
    dsimp [φ₂] at hle; linarith
  exact ⟨hlow, hhigh⟩

@[reducible] private noncomputable def log32Low : ℝ := logRatioLower (1 / 5)
@[reducible] private noncomputable def log32High : ℝ := logRatioUpper (1 / 5)
@[reducible] private noncomputable def log43Low : ℝ := logRatioLower (1 / 7)
@[reducible] private noncomputable def log43High : ℝ := logRatioUpper (1 / 7)

private lemma log_three_halves_bounds :
    log32Low ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ log32High := by
  have h := logRatioLower_le_log_and_log_le_logRatioUpper (u := 1 / 5) (by norm_num) (by norm_num)
  have heq : ((1 + 1 / 5 : ℝ) / (1 - 1 / 5)) = 3 / 2 := by norm_num
  rwa [heq] at h

private lemma log_four_thirds_bounds :
    log43Low ≤ Real.log (4 / 3) ∧ Real.log (4 / 3) ≤ log43High := by
  have h := logRatioLower_le_log_and_log_le_logRatioUpper (u := 1 / 7) (by norm_num) (by norm_num)
  have heq : ((1 + 1 / 7 : ℝ) / (1 - 1 / 7)) = 4 / 3 := by norm_num
  rwa [heq] at h

private lemma log_ratio_decomp_bounds {r u : ℝ} (j k : ℕ)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h : r = (3 / 2 : ℝ) ^ j * (4 / 3 : ℝ) ^ k * ((1 + u) / (1 - u))) :
    (j : ℝ) * log32Low + (k : ℝ) * log43Low + logRatioLower u ≤ Real.log r ∧
      Real.log r ≤ (j : ℝ) * log32High + (k : ℝ) * log43High + logRatioUpper u := by
  have h1 : (0 : ℝ) < (3 / 2 : ℝ) ^ j := by positivity
  have h2 : (0 : ℝ) < (4 / 3 : ℝ) ^ k := by positivity
  have h3 : (0 : ℝ) < (1 + u) / (1 - u) := by
    have : 0 < 1 + u := by linarith
    have : 0 < 1 - u := by linarith
    positivity
  rw [h, Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_pow, Real.log_pow]
  have hb32 := log_three_halves_bounds
  have hb43 := log_four_thirds_bounds
  have hbu := logRatioLower_le_log_and_log_le_logRatioUpper hu0 hu1
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by nlinarith, by nlinarith⟩

private lemma psiOf_coexistenceReg_bounds_of_ge {x u : ℝ} (j k : ℕ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h : (1 - x) / x = (3 / 2 : ℝ) ^ j * (4 / 3 : ℝ) ^ k * ((1 + u) / (1 - u))) :
    (j : ℝ) * log32Low + (k : ℝ) * log43Low + logRatioLower u +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)) ≤
      psiOf coexistenceReg x ∧
    psiOf coexistenceReg x ≤
      (j : ℝ) * log32High + (k : ℝ) * log43High + logRatioUpper u +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)) := by
  have hlog : Real.log (1 - x) - Real.log x = Real.log ((1 - x) / x) :=
    (Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne').symm
  have hb := log_ratio_decomp_bounds j k hu0 hu1 h
  rw [psiOf_coexistenceReg hx, hlog]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma psiOf_coexistenceReg_bounds_of_le {x u : ℝ} (j k : ℕ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (h : x / (1 - x) = (3 / 2 : ℝ) ^ j * (4 / 3 : ℝ) ^ k * ((1 + u) / (1 - u))) :
    -((j : ℝ) * log32High + (k : ℝ) * log43High + logRatioUpper u) +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)) ≤
      psiOf coexistenceReg x ∧
    psiOf coexistenceReg x ≤
      -((j : ℝ) * log32Low + (k : ℝ) * log43Low + logRatioLower u) +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)) := by
  have hlog : Real.log (1 - x) - Real.log x = -Real.log (x / (1 - x)) := by
    rw [Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne']; ring
  have hb := log_ratio_decomp_bounds j k hu0 hu1 h
  rw [psiOf_coexistenceReg hx, hlog]
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-! #### Monotonicity of $\xi(x) = \Psi(x) + 3.25(x - 0.61)$ and the 6-step interval chain -/

private noncomputable def coexistenceXi (x : ℝ) : ℝ :=
  psiOf coexistenceReg x + (325 / 100 : ℝ) * (x - 61 / 100)

private noncomputable def coexistenceCubic (z : ℝ) : ℝ :=
  (325 / 100 : ℝ) * z ^ 3 - (13191 / 10000) * z ^ 2 + (377874 / 1000000) * z - 50706 / 1000000

private lemma monotone_coexistenceCubic : Monotone coexistenceCubic := by
  intro z₁ z₂ hz
  have hdiff :
      coexistenceCubic z₂ - coexistenceCubic z₁ =
        (z₂ - z₁) *
          ((325 / 100 : ℝ) * (z₂ - 4397 / 32500 + (z₁ - 4397 / 32500) / 2) ^ 2 +
            (975 / 400 : ℝ) * (z₁ - 4397 / 32500) ^ 2 +
            842506899 / 4225000000) := by
    unfold coexistenceCubic; ring
  have hnonneg : 0 ≤ coexistenceCubic z₂ - coexistenceCubic z₁ := by
    rw [hdiff]
    have h1 : 0 ≤ z₂ - z₁ := sub_nonneg.mpr hz
    positivity
  linarith

private lemma hasDerivAt_coexistenceXi {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt coexistenceXi
      (-coexistenceCubic ((x - 1 / 2) ^ 2) /
        (x * (1 - x) * (11 / 10 - x) ^ 2 * (x + 1 / 10) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (325 / 100 : ℝ) * (y - 61 / 100)) (325 / 100) x := by
    simpa using ((hasDerivAt_id x).sub_const (61 / 100 : ℝ)).const_mul (325 / 100 : ℝ)
  have hd : HasDerivAt coexistenceXi
      (-1 / (1 - x) - 1 / x +
        (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2) + 325 / 100) x :=
    (hasDerivAt_psiOf_coexistenceReg hx).add hlin
  convert hd using 1
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hx11 : 11 / 10 - x ≠ 0 := by linarith [hx.2]
  have hx10 : x + 1 / 10 ≠ 0 := by linarith [hx.1]
  have hden : x * (1 - x) * (11 / 10 - x) ^ 2 * (x + 1 / 10) ^ 2 ≠ 0 := by positivity
  set a₁ : ℝ := 1 - x
  set a₂ : ℝ := 11 / 10 - x
  set a₃ : ℝ := x + 1 / 10
  have ha₁ : a₁ ≠ 0 := hx1
  have ha₂ : a₂ ≠ 0 := hx11
  have ha₃ : a₃ ≠ 0 := hx10
  rw [div_eq_iff hden]
  calc
    -coexistenceCubic ((x - 1 / 2) ^ 2)
      = -(x + a₁) * a₂ ^ 2 * a₃ ^ 2 +
          (4167 / 10000 : ℝ) * (x * a₁) * (a₃ ^ 2 + a₂ ^ 2) +
          (325 / 100 : ℝ) * (x * a₁ * a₂ ^ 2 * a₃ ^ 2) := by
        dsimp [coexistenceCubic, a₁, a₂, a₃]; ring
    _ = (-1 / a₁ - 1 / x + (4167 / 10000 : ℝ) * (1 / a₂ ^ 2 + 1 / a₃ ^ 2) + 325 / 100) *
          (x * a₁ * a₂ ^ 2 * a₃ ^ 2) := by
        field_simp [hx0, ha₁, ha₂, ha₃]; ring

private lemma strictMonoOn_coexistenceXi :
    StrictMonoOn coexistenceXi (Set.Icc (62 / 1000) (9557 / 10000)) := by
  have hsub : Set.Icc (62 / 1000 : ℝ) (9557 / 10000) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_coexistenceXi (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  have hx_cc : x ∈ Set.Icc (62 / 1000 : ℝ) (9557 / 10000) := interior_subset hx
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := hsub hx_cc
  rw [(hasDerivAt_coexistenceXi hx_oo).deriv]
  have hsq_le : (x - 1 / 2) ^ 2 ≤ (4557 / 10000 : ℝ) ^ 2 := by
    have : -(4557 / 10000 : ℝ) ≤ x - 1 / 2 := by linarith [hx_cc.1]
    have : x - 1 / 2 ≤ 4557 / 10000 := by linarith [hx_cc.2]
    nlinarith
  have hcub_le := monotone_coexistenceCubic hsq_le
  have hcub_neg : coexistenceCubic ((4557 / 10000 : ℝ) ^ 2) < 0 := by
    unfold coexistenceCubic; norm_num
  have hnum_pos : 0 < -coexistenceCubic ((x - 1 / 2) ^ 2) := by linarith
  have : 0 < x := hx_oo.1
  have : 0 < 1 - x := sub_pos.mpr hx_oo.2
  have : 0 < 11 / 10 - x := by linarith [hx_oo.2]
  have : 0 < x + 1 / 10 := by linarith [hx_oo.1]
  exact div_pos hnum_pos (by positivity)

private lemma strictAntiOn_coexistenceXi :
    StrictAntiOn coexistenceXi (Set.Icc (9558 / 10000) (991 / 1000)) := by
  have hsub : Set.Icc (9558 / 10000 : ℝ) (991 / 1000) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_coexistenceXi (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  have hx_cc : x ∈ Set.Icc (9558 / 10000 : ℝ) (991 / 1000) := interior_subset hx
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := hsub hx_cc
  rw [(hasDerivAt_coexistenceXi hx_oo).deriv]
  have hsq_ge : (4558 / 10000 : ℝ) ^ 2 ≤ (x - 1 / 2) ^ 2 := by
    have : (4558 / 10000 : ℝ) ≤ x - 1 / 2 := by linarith [hx_cc.1]
    nlinarith
  have hcub_ge := monotone_coexistenceCubic hsq_ge
  have hcub_pos : 0 < coexistenceCubic ((4558 / 10000 : ℝ) ^ 2) := by
    unfold coexistenceCubic; norm_num
  have hnum_neg : -coexistenceCubic ((x - 1 / 2) ^ 2) < 0 := by linarith
  have : 0 < x := hx_oo.1
  have : 0 < 1 - x := sub_pos.mpr hx_oo.2
  have : 0 < 11 / 10 - x := by linarith [hx_oo.2]
  have : 0 < x + 1 / 10 := by linarith [hx_oo.1]
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

private lemma forelMap_coexistenceReg_mem_Icc_iff {x z w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    forelMap coexistenceReg (325 / 100) (61 / 100) x ∈ Set.Icc z w ↔
      psiOf coexistenceReg w ≤ coexistenceXi x ∧ coexistenceXi x ≤ psiOf coexistenceReg z := by
  have hfx : forelMap coexistenceReg (325 / 100) (61 / 100) x ∈ Set.Ioo (0 : ℝ) 1 :=
    isSSCRegularizer_coexistenceReg.forelMap_mem_Ioo (325 / 100) (61 / 100) hx
  have hanti := isSSCRegularizer_coexistenceReg.strictAntiOn_psiOf
  rw [Set.mem_Icc, ← hanti.le_iff_ge hfx hz, ← hanti.le_iff_ge hw hfx,
    isSSCRegularizer_coexistenceReg.psiOf_forelMap (325 / 100) (61 / 100) hx, and_comm]
  rfl

private lemma mapsTo_forelMap_coexistenceReg_of_mono {u v z w : ℝ}
    (hsub : Set.Icc u v ⊆ Set.Icc (62 / 1000) (9557 / 10000))
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : psiOf coexistenceReg w ≤ coexistenceXi u)
    (hhigh : coexistenceXi v ≤ psiOf coexistenceReg z) :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100)) (Set.Icc u v) (Set.Icc z w) := by
  intro x hx
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [(hsub hx).1], by linarith [(hsub hx).2]⟩
  have h1 := strictMonoOn_coexistenceXi.monotoneOn
    (hsub ⟨le_rfl, hx.1.trans hx.2⟩) (hsub hx) hx.1
  have h2 := strictMonoOn_coexistenceXi.monotoneOn
    (hsub hx) (hsub ⟨hx.1.trans hx.2, le_rfl⟩) hx.2
  rw [forelMap_coexistenceReg_mem_Icc_iff hx_oo hz hw]
  exact ⟨hlow.trans h1, h2.trans hhigh⟩

private lemma mapsTo_forelMap_coexistenceReg_of_anti {u v z w : ℝ}
    (hsub : Set.Icc u v ⊆ Set.Icc (9558 / 10000) (991 / 1000))
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : psiOf coexistenceReg w ≤ coexistenceXi v)
    (hhigh : coexistenceXi u ≤ psiOf coexistenceReg z) :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100)) (Set.Icc u v) (Set.Icc z w) := by
  intro x hx
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [(hsub hx).1], by linarith [(hsub hx).2]⟩
  have h1 := strictAntiOn_coexistenceXi.antitoneOn
    (hsub hx) (hsub ⟨hx.1.trans hx.2, le_rfl⟩) hx.2
  have h2 := strictAntiOn_coexistenceXi.antitoneOn
    (hsub ⟨le_rfl, hx.1.trans hx.2⟩) (hsub hx) hx.1
  rw [forelMap_coexistenceReg_mem_Icc_iff hx_oo hz hw]
  exact ⟨hlow.trans h1, h2.trans hhigh⟩

/-- Step 1 of the period-6 orbit trapping chain:
$f_{3.25, 0.61}([0.9559, 0.956]) \subseteq [0.062, 0.063]$. -/
theorem mapsTo_forelMap_coexistenceReg_step1 :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100))
      (Set.Icc (9559 / 10000) (956 / 1000)) (Set.Icc (62 / 1000) (63 / 1000)) := by
  refine mapsTo_forelMap_coexistenceReg_of_anti
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · have hw := (psiOf_coexistenceReg_bounds_of_ge (x := 63 / 1000) (u := 173 / 3575) 5 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hv := (psiOf_coexistenceReg_bounds_of_le (x := 956 / 1000) (u := 65 / 1847) 6 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hw hv ⊢
    linarith
  · have hu := (psiOf_coexistenceReg_bounds_of_le (x := 9559 / 10000) (u := 2515 / 73957) 6 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hz := (psiOf_coexistenceReg_bounds_of_ge (x := 62 / 1000) (u := 101 / 1775) 5 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hu hz ⊢
    linarith

/-- Step 2 of the period-6 orbit trapping chain:
$f_{3.25, 0.61}([0.062, 0.063]) \subseteq [0.99, 0.991]$. -/
theorem mapsTo_forelMap_coexistenceReg_step2 :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100))
      (Set.Icc (62 / 1000) (63 / 1000)) (Set.Icc (99 / 100) (991 / 1000)) := by
  refine mapsTo_forelMap_coexistenceReg_of_mono
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · have hw := (psiOf_coexistenceReg_bounds_of_le (x := 991 / 1000) (u := 4375 / 122473) 10 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hu := (psiOf_coexistenceReg_bounds_of_ge (x := 62 / 1000) (u := 101 / 1775) 5 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hw hu ⊢
    linarith
  · have hv := (psiOf_coexistenceReg_bounds_of_ge (x := 63 / 1000) (u := 173 / 3575) 5 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hz := (psiOf_coexistenceReg_bounds_of_le (x := 99 / 100) (u := 7 / 169) 9 3
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hv hz ⊢
    linarith

/-- Step 3 of the period-6 orbit trapping chain:
$f_{3.25, 0.61}([0.99, 0.991]) \subseteq [0.47, 0.52]$. -/
theorem mapsTo_forelMap_coexistenceReg_step3 :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100))
      (Set.Icc (99 / 100) (991 / 1000)) (Set.Icc (47 / 100) (52 / 100)) := by
  refine mapsTo_forelMap_coexistenceReg_of_anti
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · have hw := (psiOf_coexistenceReg_bounds_of_le (x := 52 / 100) (u := 1 / 25) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hv := (psiOf_coexistenceReg_bounds_of_le (x := 991 / 1000) (u := 4375 / 122473) 10 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hw hv ⊢
    linarith
  · have hu := (psiOf_coexistenceReg_bounds_of_le (x := 99 / 100) (u := 7 / 169) 9 3
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hz := (psiOf_coexistenceReg_bounds_of_ge (x := 47 / 100) (u := 3 / 50) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hu hz ⊢
    linarith

/-- Step 4 of the period-6 orbit trapping chain:
$f_{3.25, 0.61}([0.47, 0.52]) \subseteq [0.69, 0.76]$. -/
theorem mapsTo_forelMap_coexistenceReg_step4 :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100))
      (Set.Icc (47 / 100) (52 / 100)) (Set.Icc (69 / 100) (76 / 100)) := by
  refine mapsTo_forelMap_coexistenceReg_of_mono
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · have hw := (psiOf_coexistenceReg_bounds_of_le (x := 76 / 100) (u := 1 / 37) 2 1
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hu := (psiOf_coexistenceReg_bounds_of_ge (x := 47 / 100) (u := 3 / 50) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hw hu ⊢
    linarith
  · have hv := (psiOf_coexistenceReg_bounds_of_le (x := 52 / 100) (u := 1 / 25) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hz := (psiOf_coexistenceReg_bounds_of_le (x := 69 / 100) (u := 7 / 131) 1 1
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hv hz ⊢
    linarith

/-- Step 5 of the period-6 orbit trapping chain:
$f_{3.25, 0.61}([0.69, 0.76]) \subseteq [0.45, 0.54]$. -/
theorem mapsTo_forelMap_coexistenceReg_step5 :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100))
      (Set.Icc (69 / 100) (76 / 100)) (Set.Icc (45 / 100) (54 / 100)) := by
  refine mapsTo_forelMap_coexistenceReg_of_mono
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · have hw := (psiOf_coexistenceReg_bounds_of_le (x := 54 / 100) (u := 2 / 25) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hu := (psiOf_coexistenceReg_bounds_of_le (x := 69 / 100) (u := 7 / 131) 1 1
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hw hu ⊢
    linarith
  · have hv := (psiOf_coexistenceReg_bounds_of_le (x := 76 / 100) (u := 1 / 37) 2 1
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hz := (psiOf_coexistenceReg_bounds_of_ge (x := 45 / 100) (u := 1 / 10) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hv hz ⊢
    linarith

/-- Step 6 of the period-6 orbit trapping chain:
$f_{3.25, 0.61}([0.45, 0.54]) \subseteq [0.65, 0.8]$. -/
theorem mapsTo_forelMap_coexistenceReg_step6 :
    Set.MapsTo (forelMap coexistenceReg (325 / 100) (61 / 100))
      (Set.Icc (45 / 100) (54 / 100)) (Set.Icc (65 / 100) (8 / 10)) := by
  refine mapsTo_forelMap_coexistenceReg_of_mono
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
  · have hw := (psiOf_coexistenceReg_bounds_of_le (x := 8 / 10) (u := 0) 2 2
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hu := (psiOf_coexistenceReg_bounds_of_ge (x := 45 / 100) (u := 1 / 10) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hw hu ⊢
    linarith
  · have hv := (psiOf_coexistenceReg_bounds_of_le (x := 54 / 100) (u := 2 / 25) 0 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).2
    have hz := (psiOf_coexistenceReg_bounds_of_le (x := 65 / 100) (u := 5 / 47) 1 0
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper] at hv hz ⊢
    linarith

/-- For every $x \in [0.9559, 0.956]$, the second iterate $f_{3.25, 0.61}^2$ satisfies
$f_{3.25, 0.61}^2(x) \in [0.99, 0.991]$, $f_{3.25, 0.61}^4(x) \in [0.69, 0.76]$,
$f_{3.25, 0.61}^6(x) \in [0.65, 0.8]$, and hence
$(f_{3.25, 0.61}^2)^3(x) < x < f_{3.25, 0.61}^2(x)$. -/
theorem sq_iterate_three_lt_forelMap_coexistenceReg {x : ℝ}
    (hx : x ∈ Set.Icc (9559 / 10000 : ℝ) (956 / 1000)) :
    (forelMap coexistenceReg (325 / 100) (61 / 100))^[2] x ∈ Set.Icc (99 / 100) (991 / 1000) ∧
    ((forelMap coexistenceReg (325 / 100) (61 / 100))^[2])^[2] x ∈ Set.Icc (69 / 100) (76 / 100) ∧
    ((forelMap coexistenceReg (325 / 100) (61 / 100))^[2])^[3] x ∈ Set.Icc (65 / 100) (8 / 10) ∧
    ((forelMap coexistenceReg (325 / 100) (61 / 100))^[2])^[3] x < x ∧
    x < (forelMap coexistenceReg (325 / 100) (61 / 100))^[2] x := by
  have hx1 := mapsTo_forelMap_coexistenceReg_step1 hx
  have hx2 : (forelMap coexistenceReg (325 / 100) (61 / 100))^[2] x ∈
      Set.Icc (99 / 100) (991 / 1000) :=
    mapsTo_forelMap_coexistenceReg_step2 hx1
  have hx3 := mapsTo_forelMap_coexistenceReg_step3 hx2
  have hx4 : ((forelMap coexistenceReg (325 / 100) (61 / 100))^[2])^[2] x ∈
      Set.Icc (69 / 100) (76 / 100) :=
    mapsTo_forelMap_coexistenceReg_step4 hx3
  have hx5 := mapsTo_forelMap_coexistenceReg_step5 hx4
  have hx6 : ((forelMap coexistenceReg (325 / 100) (61 / 100))^[2])^[3] x ∈
      Set.Icc (65 / 100) (8 / 10) :=
    mapsTo_forelMap_coexistenceReg_step6 hx5
  exact ⟨hx2, hx4, hx6, by linarith [hx6.2, hx.1], by linarith [hx.2, hx2.1]⟩

/-- For every $z \in [0.69, 0.991]$, $f_{3.25, 0.61}(z) < 0.54$ (and in particular
$f_{3.25, 0.61}(z) \notin [0.69, 0.991]$). -/
theorem forelMap_coexistenceReg_lt_of_mem_Icc {z : ℝ}
    (hz : z ∈ Set.Icc (69 / 100 : ℝ) (991 / 1000)) :
    forelMap coexistenceReg (325 / 100) (61 / 100) z < 54 / 100 := by
  have hz_oo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h54_oo : (54 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfz_oo : forelMap coexistenceReg (325 / 100) (61 / 100) z ∈ Set.Ioo (0 : ℝ) 1 :=
    isSSCRegularizer_coexistenceReg.forelMap_mem_Ioo (325 / 100) (61 / 100) hz_oo
  rw [← isSSCRegularizer_coexistenceReg.strictAntiOn_psiOf.lt_iff_gt h54_oo hfz_oo,
    isSSCRegularizer_coexistenceReg.psiOf_forelMap (325 / 100) (61 / 100) hz_oo]
  change psiOf coexistenceReg (54 / 100) < coexistenceXi z
  have h54 := (psiOf_coexistenceReg_bounds_of_le (x := 54 / 100) (u := 2 / 25) 0 0
    h54_oo (by norm_num) (by norm_num) (by norm_num)).2
  by_cases h1 : z ≤ 9557 / 10000
  · have hmono : coexistenceXi (69 / 100) ≤ coexistenceXi z :=
      strictMonoOn_coexistenceXi.monotoneOn
        ⟨by norm_num, by norm_num⟩ ⟨by linarith [hz.1], h1⟩ hz.1
    have h69 := (psiOf_coexistenceReg_bounds_of_le (x := 69 / 100) (u := 7 / 131) 1 1
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
    unfold coexistenceXi at hmono ⊢
    norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper]
      at h54 h69 hmono ⊢
    linarith
  · by_cases h2 : 9558 / 10000 ≤ z
    · have hanti : coexistenceXi (991 / 1000) ≤ coexistenceXi z :=
        strictAntiOn_coexistenceXi.antitoneOn
          ⟨h2, hz.2⟩ ⟨by norm_num, by norm_num⟩ hz.2
      have h991 := (psiOf_coexistenceReg_bounds_of_le (x := 991 / 1000) (u := 4375 / 122473) 10 2
        ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
      unfold coexistenceXi at hanti ⊢
      norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper]
        at h54 h991 hanti ⊢
      linarith
    · push Not at h1 h2
      have hlog1 : Real.log (1 - 9559 / 10000) ≤ Real.log (1 - z) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog2 : Real.log z ≤ Real.log (9559 / 10000) :=
        Real.log_le_log (by linarith) (by linarith)
      have h9559 := (psiOf_coexistenceReg_bounds_of_le (x := 9559 / 10000) (u := 2515 / 73957) 6 2
        ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)).1
      rw [psiOf_coexistenceReg ⟨by norm_num, by norm_num⟩] at h9559
      have hinv1 : (1 : ℝ) / (11 / 10 - 9557 / 10000) ≤ 1 / (11 / 10 - z) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have hinv2 : (1 : ℝ) / (z + 1 / 10) ≤ 1 / (9557 / 10000 + 1 / 10) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      unfold coexistenceXi
      rw [psiOf_coexistenceReg hz_oo]
      norm_num [log32Low, log32High, log43Low, log43High, logRatioLower, logRatioUpper]
        at h54 h9559 hlog1 hinv1 hinv2 ⊢
      linarith

/-- For the regularizer `coexistenceReg` in $\mathbf{SSC}$, there exist parameters $a > 0$ and
$b \in (0, 1)$ (specifically $a = 3.25$ and $b = 0.61$) such that the Nash equilibrium $b$ is a
linearly attracting fixed point of $f_{a,b}$ ($|f'_{a,b}(b)| < 1$), yet $f_{a,b}$ has a periodic
point of minimal period $6$, positive topological entropy $h_{\mathrm{top}}(f_{a,b}) \ge
\frac{\log 2}{6} > 0$, and is Li–Yorke chaotic on $(0, 1)$ (and on $[0, 1]$). -/
theorem coexistence_attracting_nash_and_chaos :
    let a : ℝ := 325 / 100
    let b : ℝ := 61 / 100
    let f : ℝ → ℝ := forelMap coexistenceReg a b
    0 < a ∧ b ∈ Set.Ioo (0 : ℝ) 1 ∧
      f b = b ∧
      |deriv f b| < 1 ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, Function.minimalPeriod f x = 6) ∧
      (((Real.log 2 / 6 : ℝ) : EReal) ≤ Dynamics.coverEntropy f (Set.Icc 0 1)) ∧
      (0 : EReal) < Dynamics.coverEntropy f (Set.Icc 0 1) ∧
      Dynamics.IsLiYorkeChaoticOn f (Set.Ioo 0 1) ∧
      Dynamics.IsLiYorkeChaoticOn f (Set.Icc 0 1) := by
  dsimp only
  have ha : (0 : ℝ) < 325 / 100 := by norm_num
  have hb : (61 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfb : forelMap coexistenceReg (325 / 100) (61 / 100) (61 / 100) = 61 / 100 :=
    isSSCRegularizer_coexistenceReg.forelMap_self (325 / 100) hb
  have hx₀ : (9559 / 10000 : ℝ) ∈ Set.Icc (9559 / 10000 : ℝ) (956 / 1000) :=
    ⟨le_rfl, by norm_num⟩
  have hchain := sq_iterate_three_lt_forelMap_coexistenceReg hx₀
  have hsub_Ioo : Set.Icc (69 / 100 : ℝ) (991 / 1000) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf_cont : Continuous (forelMap coexistenceReg (325 / 100) (61 / 100)) :=
    isSSCRegularizer_coexistenceReg.continuous_forelMap (325 / 100) (61 / 100)
  have hdisj : ∀ z ∈ Set.Icc (69 / 100 : ℝ) (991 / 1000),
      forelMap coexistenceReg (325 / 100) (61 / 100) z ∉ Set.Icc (69 / 100 : ℝ) (991 / 1000) :=
    fun z hz hfz ↦ by linarith [forelMap_coexistenceReg_lt_of_mem_Icc hz, hfz.1]
  obtain ⟨p₆, hp₆_mem, hp₆_mp, hp₆_mp2⟩ :=
    exists_even_minimalPeriod_of_sq_iterate_three_lt
      (hf_cont.iterate 2).continuousOn
      (⟨by norm_num, by norm_num⟩ : (9559 / 10000 : ℝ) ∈ Set.Icc (69 / 100) (991 / 1000))
      ⟨by linarith [hchain.1.1], by linarith [hchain.1.2]⟩
      ⟨by linarith [hchain.2.1.1], by linarith [hchain.2.1.2]⟩
      hchain.2.2.2.1 hchain.2.2.2.2 hdisj (m := 3) (by omega)
  have hchaotic :=
    chaos_and_even_periods_of_sq_iterate_three_lt
      hf_cont.continuousOn
      (isSSCRegularizer_coexistenceReg.mapsTo_forelMap_Icc (325 / 100) (61 / 100))
      (⟨by norm_num, by norm_num⟩ : (9559 / 10000 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      hchain.2.2.2.1 hchain.2.2.2.2
  have hly_Ioo :
      Dynamics.IsLiYorkeChaoticOn
        (forelMap coexistenceReg (325 / 100) (61 / 100)) (Set.Ioo 0 1) := by
    obtain ⟨δ, hδ, hmaps_δ, habs_δ⟩ :=
      isSSCRegularizer_coexistenceReg.exists_absorbing_invariant_Icc ha hb
    obtain ⟨N, hN⟩ := habs_δ p₆ (hsub_Ioo hp₆_mem)
    have hper6 : Function.IsPeriodicPt (forelMap coexistenceReg (325 / 100) (61 / 100)) 6 p₆ :=
      (show Function.minimalPeriod
        (forelMap coexistenceReg (325 / 100) (61 / 100)) p₆ = 6 by omega) ▸
        Function.isPeriodicPt_minimalPeriod (forelMap coexistenceReg (325 / 100) (61 / 100)) p₆
    have hp₆_δ : p₆ ∈ Set.Icc δ (1 - δ) :=
      (hper6.mul_const N).eq ▸ hN (6 * N) (by omega)
    obtain ⟨a₀, b₀, hh, hsub_ab⟩ :=
      Dynamics.exists_horseshoe_iterate_three_of_minimalPeriod_three_of_mapsTo
        (hf_cont.iterate 2).continuousOn (hmaps_δ.iterate 2) hp₆_δ hp₆_mp2
    have hh6 :
        Dynamics.IsIntervalHorseshoe
          ((forelMap coexistenceReg (325 / 100) (61 / 100))^[6]) a₀ b₀ := by
      have heq6 :
          ((forelMap coexistenceReg (325 / 100) (61 / 100))^[2])^[3] =
            (forelMap coexistenceReg (325 / 100) (61 / 100))^[6] :=
        (Function.iterate_mul (forelMap coexistenceReg (325 / 100) (61 / 100)) 2 3).symm
      rwa [heq6] at hh
    have hδ_Ioo : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨lt_of_lt_of_le hδ.1 hx.1, lt_of_le_of_lt hx.2 (by linarith [hδ.1])⟩
    exact hh6.isLiYorkeChaoticOn_fin_two_of_iterate (m := 6) (by omega)
      (hsub_ab.trans hδ_Ioo)
  exact ⟨ha, hb, hfb, abs_deriv_forelMap_coexistenceReg_lt_one,
    ⟨p₆, hsub_Ioo hp₆_mem, by omega⟩,
    hchaotic.2.2.1, hchaotic.2.2.2.1, hly_Ioo, hchaotic.2.2.2.2⟩

/-- **Coexistence of unique socially optimal Nash equilibrium, global Cesàro convergence,
positive-measure day-to-day convergence, Li–Yorke chaos, and all even minimal periods (Corollary
6.5)**: for `coexistenceReg` in $\mathbf{SSC}$ with $a = 3.25$ and $b = 0.61$, the linear
two-strategy routing game with cost slopes $\alpha = 1 - b$, $\beta = b$ and FoReL dynamics
$f_{a,b}$ satisfies:
1. $b$ is the unique Nash equilibrium ($c_1(x) = c_2(1 - x) \iff x = b$ for all $N \neq 0$) and
   strictly minimizes social cost ($\mathrm{stageCost}(1 - b, b, N, b, b) <
   \mathrm{stageCost}(1 - b, b, N, x, x)$ for all $N > 0$ and $x \neq b$);
2. Every interior trajectory $x \in (0, 1)$ converges in Cesàro time-average to $b$;
3. There exists an open set $U \subseteq (0, 1)$ of positive Lebesgue measure
   ($\mathrm{volume}(U) > 0$) containing $b$ on which day-to-day play $f_{a,b}^n(x)$ converges to
   $b$;
4. $f_{a,b}$ is Li–Yorke chaotic on $(0, 1)$, has positive topological entropy
   $h_{\mathrm{top}}(f_{a,b}) > 0$, and possesses a periodic orbit in $(0, 1)$ of minimal period
   $2m$ for every $m \ge 1$. -/
theorem exists_forel_coexistence_positive_measure_chaos_even_periods :
    ∃ (R : ℝ × ℝ → ℝ) (a b : ℝ) (U : Set ℝ),
      IsSSCRegularizer R ∧
      0 < a ∧ b ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ N : ℝ, N ≠ 0 → ∀ x : ℝ, cost1 (1 - b) N x = cost2 b N x ↔ x = b) ∧
      (∀ N : ℝ, 0 < N → ∀ x : ℝ, x ≠ b →
        stageCost (1 - b) b N b b < stageCost (1 - b) b N x x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun n : ℕ ↦ cesaroAverage (forelMap R a b) n x)
          Filter.atTop (nhds b)) ∧
      IsOpen U ∧ b ∈ U ∧ U ⊆ Set.Ioo (0 : ℝ) 1 ∧
      0 < MeasureTheory.volume U ∧
      (∀ x ∈ U, Filter.Tendsto (fun n : ℕ ↦ (forelMap R a b)^[n] x) Filter.atTop (nhds b)) ∧
      Dynamics.IsLiYorkeChaoticOn (forelMap R a b) (Set.Ioo 0 1) ∧
      (0 : EReal) < Dynamics.coverEntropy (forelMap R a b) (Set.Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m →
        ∃ x ∈ Set.Ioo (0 : ℝ) 1, Function.minimalPeriod (forelMap R a b) x = 2 * m) := by
  obtain ⟨u, v, hu0, hult, hvgt, hv1, hvol, hbasin⟩ :=
    exists_open_Ioo_subset_basin_coexistenceReg
  have hcoex := coexistence_attracting_nash_and_chaos
  have hx₀ : (9559 / 10000 : ℝ) ∈ Set.Icc (9559 / 10000 : ℝ) (956 / 1000) :=
    ⟨le_rfl, by norm_num⟩
  have hchain := sq_iterate_three_lt_forelMap_coexistenceReg hx₀
  have hf_cont : Continuous (forelMap coexistenceReg (325 / 100) (61 / 100)) :=
    isSSCRegularizer_coexistenceReg.continuous_forelMap (325 / 100) (61 / 100)
  have hdisj : ∀ z ∈ Set.Icc (69 / 100 : ℝ) (991 / 1000),
      forelMap coexistenceReg (325 / 100) (61 / 100) z ∉ Set.Icc (69 / 100 : ℝ) (991 / 1000) :=
    fun z hz hfz ↦ by linarith [forelMap_coexistenceReg_lt_of_mem_Icc hz, hfz.1]
  have ha : (0 : ℝ) < 325 / 100 := by norm_num
  have hb : (61 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨coexistenceReg, 325 / 100, 61 / 100, Set.Ioo u v,
    isSSCRegularizer_coexistenceReg, ha, hb,
    fun N hN x ↦ cost1_eq_cost2_iff hN (by ring),
    fun N hN x hx ↦ stageCost_nash_lt_of_ne hN hx,
    fun x hx ↦ isSSCRegularizer_coexistenceReg.tendsto_cesaroAverage_forelMap ha hb hx,
    isOpen_Ioo, ⟨hult, hvgt⟩, fun x hx ↦ ⟨lt_trans hu0 hx.1, lt_trans hx.2 hv1⟩,
    hvol, hbasin, hcoex.2.2.2.2.2.2.2.1, hcoex.2.2.2.2.2.2.1, fun m hm ↦ ?_⟩
  obtain ⟨x, hx_mem, hmp, _⟩ :=
    exists_even_minimalPeriod_of_sq_iterate_three_lt
      (hf_cont.iterate 2).continuousOn
      (⟨by norm_num, by norm_num⟩ : (9559 / 10000 : ℝ) ∈ Set.Icc (69 / 100) (991 / 1000))
      ⟨by linarith [hchain.1.1], by linarith [hchain.1.2]⟩
      ⟨by linarith [hchain.2.1.1], by linarith [hchain.2.1.2]⟩
      hchain.2.2.2.1 hchain.2.2.2.2 hdisj hm
  exact ⟨x, ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩, hmp⟩

/-- The regularizer with the negated perturbation sign from the captions of Figures 1–3:
$\tilde{R}(x, y) = x \log x + y \log y - 0.4167(\log(x + 0.1) + \log(y + 0.1))$. -/
noncomputable def coexistenceRegCaptionSign (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.log p.1 + p.2 * Real.log p.2 -
    (4167 / 10000 : ℝ) * (Real.log (p.1 + 1 / 10) + Real.log (p.2 + 1 / 10))

/-- Under the negated perturbation sign $-0.4167$ written in the captions of Figures 1–3, the
resulting regularizer $\tilde{R}$ belongs to $\mathbf{SSC}$ and satisfies $\tilde{\Psi}'''(x) < 0$
on $(0, 1)$, so at $a = 3.25$ and $b = 0.61$ every trajectory starting in $(0, 1)$ converges
globally to $b = 0.61$ by Theorem 6.2 (precluding chaotic coexistence). -/
theorem coexistenceRegCaptionSign_global_convergence :
    IsSSCRegularizer coexistenceRegCaptionSign ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf coexistenceRegCaptionSign) x < 0) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto
        (fun n : ℕ ↦ (forelMap coexistenceRegCaptionSign (325 / 100) (61 / 100))^[n] x)
        Filter.atTop (nhds (61 / 100))) := by
  have hd_aux : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (auxReg coexistenceRegCaptionSign)
        (-(Real.log (1 - x) - Real.log x -
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)))) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hx10 : x + 1 / 10 ≠ 0 := by linarith [hx.1]
    have hx11 : 1 - x + 1 / 10 ≠ 0 := by linarith [hx.2]
    have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hadd10 : HasDerivAt (fun y : ℝ ↦ y + 1 / 10) 1 x :=
      (hasDerivAt_id x).add_const (1 / 10 : ℝ)
    have hsub11 : HasDerivAt (fun y : ℝ ↦ 1 - y + 1 / 10) (-1) x :=
      hsub1.add_const (1 / 10 : ℝ)
    have hterm1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hterm2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
      hsub1.mul (hsub1.log hx1)
    have hterm3 : HasDerivAt (fun y : ℝ ↦ Real.log (y + 1 / 10))
        (1 / (x + 1 / 10)) x := hadd10.log hx10
    have hterm4 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y + 1 / 10))
        (-1 / (1 - x + 1 / 10)) x := hsub11.log hx11
    have hcomb : HasDerivAt (auxReg coexistenceRegCaptionSign)
        ((1 * Real.log x + x * x⁻¹) +
          ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) -
          (4167 / 10000 : ℝ) *
            (1 / (x + 1 / 10) + -1 / (1 - x + 1 / 10))) x :=
      (hterm1.add hterm2).sub ((hterm3.add hterm4).const_mul (4167 / 10000 : ℝ))
    convert hcomb using 1
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    have hx1x1 : (1 - x) * (-1 / (1 - x)) = -1 := mul_div_cancel₀ (-1 : ℝ) hx1
    have h11 : 1 - x + 1 / 10 = 11 / 10 - x := by ring
    rw [hxx, hx1x1, h11]; ring
  have hpsi : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      psiOf coexistenceRegCaptionSign x =
        Real.log (1 - x) - Real.log x -
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)) := fun hx ↦ by
    rw [psiOf_apply, (hd_aux hx).deriv, neg_neg]
  have hd_psi : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (psiOf coexistenceRegCaptionSign)
        (-1 / (1 - x) - 1 / x -
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hx10 : x + 1 / 10 ≠ 0 := by linarith [hx.1]
    have hx11 : 11 / 10 - x ≠ 0 := by linarith [hx.2]
    have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hsub11 : HasDerivAt (fun y : ℝ ↦ 11 / 10 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (11 / 10 : ℝ)
    have hadd10 : HasDerivAt (fun y : ℝ ↦ y + 1 / 10) 1 x :=
      (hasDerivAt_id x).add_const (1 / 10 : ℝ)
    have hformula : HasDerivAt
        (fun y : ℝ ↦ Real.log (1 - y) - Real.log y -
          (4167 / 10000 : ℝ) * ((11 / 10 - y)⁻¹ - (y + 1 / 10)⁻¹))
        (((1 - x)⁻¹ * (-1) - x⁻¹) -
          (4167 / 10000 : ℝ) *
            (-(-1) / (11 / 10 - x) ^ 2 - -1 / (x + 1 / 10) ^ 2)) x :=
      (((Real.hasDerivAt_log hx1).comp x hsub1).sub (Real.hasDerivAt_log hx0)).sub
        (((hsub11.inv hx11).sub (hadd10.inv hx10)).const_mul (4167 / 10000 : ℝ))
    have heq : (fun y : ℝ ↦ Real.log (1 - y) - Real.log y -
          (4167 / 10000 : ℝ) * ((11 / 10 - y)⁻¹ - (y + 1 / 10)⁻¹)) =ᶠ[nhds x]
        psiOf coexistenceRegCaptionSign := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp only [hpsi hy, one_div]
    convert heq.hasDerivAt_iff.mp hformula using 1; ring
  have hd2_psi : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (deriv (psiOf coexistenceRegCaptionSign))
        (-1 / (1 - x) ^ 2 + 1 / x ^ 2 -
          (4167 / 10000 : ℝ) * (2 / (11 / 10 - x) ^ 3 - 2 / (x + 1 / 10) ^ 3)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hx10 : x + 1 / 10 ≠ 0 := by linarith [hx.1]
    have hx11 : 11 / 10 - x ≠ 0 := by linarith [hx.2]
    have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hsub11 : HasDerivAt (fun y : ℝ ↦ 11 / 10 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (11 / 10 : ℝ)
    have hadd10 : HasDerivAt (fun y : ℝ ↦ y + 1 / 10) 1 x :=
      (hasDerivAt_id x).add_const (1 / 10 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) (-(-1) / (1 - x) ^ 2) x := hsub1.inv hx1
    have h2 : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-1 / x ^ 2) x := (hasDerivAt_id x).inv hx0
    have h3 : HasDerivAt (fun y : ℝ ↦ ((11 / 10 - y) ^ 2)⁻¹)
        (-(2 * (11 / 10 - x) ^ 1 * (-1)) / ((11 / 10 - x) ^ 2) ^ 2) x :=
      (hsub11.pow 2).inv (pow_ne_zero 2 hx11)
    have h4 : HasDerivAt (fun y : ℝ ↦ ((y + 1 / 10) ^ 2)⁻¹)
        (-(2 * (x + 1 / 10) ^ 1 * 1) / ((x + 1 / 10) ^ 2) ^ 2) x :=
      (hadd10.pow 2).inv (pow_ne_zero 2 hx10)
    have hformula := (h1.neg.sub h2).sub ((h3.add h4).const_mul (4167 / 10000 : ℝ))
    have heq : (fun y : ℝ ↦ -(1 - y)⁻¹ - y⁻¹ -
          (4167 / 10000 : ℝ) * (((11 / 10 - y) ^ 2)⁻¹ + ((y + 1 / 10) ^ 2)⁻¹)) =ᶠ[nhds x]
        deriv (psiOf coexistenceRegCaptionSign) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [(hd_psi hy).deriv]; ring_nf
    convert heq.hasDerivAt_iff.mp hformula using 1
    field_simp [hx0, hx1, hx10, hx11]; ring
  have hd3_psi : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      iteratedDeriv 3 (psiOf coexistenceRegCaptionSign) x =
        -2 / (1 - x) ^ 3 - 2 / x ^ 3 -
          (4167 / 10000 : ℝ) * (6 / (11 / 10 - x) ^ 4 + 6 / (x + 1 / 10) ^ 4) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hx10 : x + 1 / 10 ≠ 0 := by linarith [hx.1]
    have hx11 : 11 / 10 - x ≠ 0 := by linarith [hx.2]
    have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hsub11 : HasDerivAt (fun y : ℝ ↦ 11 / 10 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (11 / 10 : ℝ)
    have hadd10 : HasDerivAt (fun y : ℝ ↦ y + 1 / 10) 1 x :=
      (hasDerivAt_id x).add_const (1 / 10 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ ((1 - y) ^ 2)⁻¹)
        (-(2 * (1 - x) ^ 1 * (-1)) / ((1 - x) ^ 2) ^ 2) x :=
      (hsub1.pow 2).inv (pow_ne_zero 2 hx1)
    have h2 : HasDerivAt (fun y : ℝ ↦ (y ^ 2)⁻¹)
        (-(2 * x ^ 1 * 1) / (x ^ 2) ^ 2) x :=
      ((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hx0)
    have h3 : HasDerivAt (fun y : ℝ ↦ ((11 / 10 - y) ^ 3)⁻¹)
        (-(3 * (11 / 10 - x) ^ 2 * (-1)) / ((11 / 10 - x) ^ 3) ^ 2) x :=
      (hsub11.pow 3).inv (pow_ne_zero 3 hx11)
    have h4 : HasDerivAt (fun y : ℝ ↦ ((y + 1 / 10) ^ 3)⁻¹)
        (-(3 * (x + 1 / 10) ^ 2 * 1) / ((x + 1 / 10) ^ 3) ^ 2) x :=
      (hadd10.pow 3).inv (pow_ne_zero 3 hx10)
    have hformula := (h1.neg.add h2).sub
      (((h3.const_mul 2).sub (h4.const_mul 2)).const_mul (4167 / 10000 : ℝ))
    have heq : (fun y : ℝ ↦ -((1 - y) ^ 2)⁻¹ + (y ^ 2)⁻¹ -
          (4167 / 10000 : ℝ) * (2 * ((11 / 10 - y) ^ 3)⁻¹ - 2 * ((y + 1 / 10) ^ 3)⁻¹)) =ᶠ[nhds x]
        deriv (deriv (psiOf coexistenceRegCaptionSign)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [(hd2_psi hy).deriv]; ring_nf
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one]
    rw [(heq.hasDerivAt_iff.mp hformula).deriv]
    field_simp [hx0, hx1, hx10, hx11]; ring
  have hSSC : IsSSCRegularizer coexistenceRegCaptionSign := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      have hp1 : p.1 ≠ 0 := hp.1.1.ne'
      have hp2 : p.2 ≠ 0 := hp.2.1.ne'
      have hp1_10 : p.1 + 1 / 10 ≠ 0 := by linarith [hp.1.1]
      have hp2_10 : p.2 + 1 / 10 ≠ 0 := by linarith [hp.2.1]
      have hcd : ContDiffAt ℝ 2 coexistenceRegCaptionSign p := by
        unfold coexistenceRegCaptionSign
        refine ((contDiffAt_fst.mul (contDiffAt_fst.log hp1)).add
          (contDiffAt_snd.mul (contDiffAt_snd.log hp2))).sub
          (contDiffAt_const.mul
            (((contDiffAt_fst.add contDiffAt_const).log hp1_10).add
              ((contDiffAt_snd.add contDiffAt_const).log hp2_10)))
      exact hcd.contDiffWithinAt
    · intro x _ y _; simp only [coexistenceRegCaptionSign]; ring
    · intro x hx
      have hneg_eq : iteratedDeriv 2 (auxReg coexistenceRegCaptionSign) x =
          -deriv (psiOf coexistenceRegCaptionSign) x := by
        rw [IsSSCRegularizer.deriv_psiOf, neg_neg]
      rw [hneg_eq, (hd_psi hx).deriv]
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
      have hx11 : 0 < 11 / 10 - x := by linarith [hx.2]
      have hx10 : 0 < x + 1 / 10 := by linarith [hx.1]
      have hpos : 0 < 1 / (1 - x) + 1 / x +
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2) := by positivity
      have heq : -(-1 / (1 - x) - 1 / x -
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2)) =
          1 / (1 - x) + 1 / x +
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) ^ 2 + 1 / (x + 1 / 10) ^ 2) := by ring
      linarith
    · have hlim_log : Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
        Real.tendsto_log_nhdsGT_zero
      have hcont_rest : ContinuousAt (fun x : ℝ ↦ -Real.log (1 - x) +
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10))) 0 :=
        (((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg).add
          (continuousAt_const.mul
            ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)).sub
              (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num))))
      have heq : (fun x : ℝ ↦ Real.log x + (-Real.log (1 - x) +
          (4167 / 10000 : ℝ) * (1 / (11 / 10 - x) - 1 / (x + 1 / 10)))) =ᶠ[
            nhdsWithin 0 (Set.Ioi 0)]
          deriv (auxReg coexistenceRegCaptionSign) := by
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds zero_lt_one))
        filter_upwards [hIoo] with x hx
        rw [(hd_aux hx).deriv]; ring
      exact (hlim_log.atBot_add (hcont_rest.tendsto.mono_left nhdsWithin_le_nhds)).congr' heq
  have hneg3 :
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 (psiOf coexistenceRegCaptionSign) x < 0 := by
    intro x hx
    rw [hd3_psi hx]
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hx11 : 0 < 11 / 10 - x := by linarith [hx.2]
    have hx10 : 0 < x + 1 / 10 := by linarith [hx.1]
    have hpos : 0 < 2 / (1 - x) ^ 3 + 2 / x ^ 3 +
        (4167 / 10000 : ℝ) * (6 / (11 / 10 - x) ^ 4 + 6 / (x + 1 / 10) ^ 4) := by positivity
    have heq : -2 / (1 - x) ^ 3 - 2 / x ^ 3 -
        (4167 / 10000 : ℝ) * (6 / (11 / 10 - x) ^ 4 + 6 / (x + 1 / 10) ^ 4) =
        -(2 / (1 - x) ^ 3 + 2 / x ^ 3 +
        (4167 / 10000 : ℝ) * (6 / (11 / 10 - x) ^ 4 + 6 / (x + 1 / 10) ^ 4)) := by ring
    linarith
  have hb : (61 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha_lt : (325 / 100 : ℝ) ∈
      Set.Ioo 0 (-2 * deriv (psiOf coexistenceRegCaptionSign) (61 / 100)) := by
    rw [(hd_psi hb).deriv]
    constructor <;> norm_num
  exact ⟨hSSC, hneg3, fun x hx ↦
    hSSC.tendsto_iterate_forelMap_of_iteratedDeriv_three_psiOf_neg hb hneg3 ha_lt hx⟩

end Papers.arxiv_2102_07974
