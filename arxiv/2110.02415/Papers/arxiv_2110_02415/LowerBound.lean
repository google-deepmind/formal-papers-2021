module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Marinov, "Exponentially sized
   pointsets with angles less than 61 degrees", arXiv:2110.02415 (v2),
   https://arxiv.org/abs/2110.02415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02415.Defs
public import Papers.arxiv_2110_02415.HypergraphConstruction
public import Papers.arxiv_2110_02415.HypercubeEmbedding
public import Papers.arxiv_2110_02415.UpperBound

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential Lower Bounds and Two-Sided Asymptotic Synthesis

Combines the greedy $k$-uniform hypergraph existence theorem (`HypergraphConstruction`), the
binary-entropy asymptotic estimates (`HypergraphConstruction`), the characteristic-vector
hypercube embedding (`HypercubeEmbedding`), and angle monotonicity (`Defs`) to establish the
exponential lower bounds of `arXiv:2110.02415v2`, together with joint two-sided bounds with
`UpperBound`.

## Main declarations

* `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_gt_zero_delta`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_gt_linear`,
  `Papers.arxiv_2110_02415.eventually_maxAngleCard_gt_linear`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_gt_linear_of_Ico`:
  repaired linear-in-$c$ exponential lower bounds $f_{\pi/3+c}(d) > (1 + (0.0094 - \delta)c)^d$
  (and $> (1 + 0.0094 c)^d$) where the entropy condition holds, covering the entire unbroken
  interval $c \in [0.056, 1)$ unconditionally via monotonicity from $c_0 = 47 / 100$.
* `Papers.arxiv_2110_02415.log_five_div_five_sub_four_twentyfifths_gt`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_gt_quadratic`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_gt_quadratic_const`,
  `Papers.arxiv_2110_02415.eventually_maxAngleCard_gt_quadratic_const`:
  universal quadratic exponential lower bounds
  $f_{\pi/3+c}(d) > (1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta)c^2)^d$ and
  $f_{\pi/3+c}(d) > (1 + 0.1618 c^2)^d$ across **all** $c \in (0, 1)$.
* `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_sandwich_small_c`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_sixty_one_deg_sandwich`,
  `Papers.arxiv_2110_02415.exists_linear_regime_witness`:
  joint two-sided exponential bounds on $(0, 0.02)$ (including $61^\circ$) and concrete
  intended-domain witnesses.

## Source correspondence

* `main.tex` (`arXiv:2110.02415v2`):
  - `\label{theorem:exp-bounds}` (lines 195–202, proved at line 337 by combining
    `\label{proposition:uniformhypergraph-construction}`, and
    `\label{proposition:from-hypergraph-to-hypercube}`, extended across $(47/100, \pi/6]$ via
    angle monotonicity):
    `eventually_strictMaxAngleCard_gt_linear`,
    `eventually_strictMaxAngleCard_gt_linear_of_Ico`,
    `eventually_strictMaxAngleCard_gt_quadratic`,
    `eventually_strictMaxAngleCard_gt_quadratic_const` (paired with the counterexample
    `not_eventually_strictMaxAngleCard_gt_unbounded_delta` in `HypercubeEmbedding`).

## Formalization Notes

See `README.md#formalization-notes` (Items 2 and 4): the linear rate $H(c/5, c) \ge
\log(1 + (\log 5 - \frac{8}{5})c)$ holds on $[c^*, 1)$ ($c^* \approx 0.05575$) while
$H(c/5, c) = (\frac{\log 5}{5} - \frac{4}{25})c^2 + O(c^3)$ as $c \to 0^+$, and unbounded
$\delta > 0$ fails on even dimensions by the Danzer–Grünbaum bound
(`not_eventually_strictMaxAngleCard_gt_unbounded_delta`). Using angle monotonicity from
$c_0 = 47 / 100$, both the linear-regime repair on $[0.056, 1)$ and the quadratic repair across
all $c \in (0, 1)$ hold unconditionally without excluding $(47/100, \pi/6]$.
-/

public section

namespace Papers.arxiv_2110_02415

open Filter Set
open scoped Finset

private lemma pow_le_pow_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) (d : ℕ) :
    x ^ d ≤ y ^ d := by
  calc
    x ^ d ≤ |x ^ d| := le_abs_self (x ^ d)
    _ = |x| ^ d := abs_pow x d
    _ ≤ y ^ d := pow_le_pow_left₀ (abs_nonneg x) hxy d

private lemma pow_lt_pow_of_lt_of_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {d : ℕ}
    (hd : 1 ≤ d) : a ^ d < b ^ d :=
  pow_lt_pow_left₀ hab ha (Nat.ne_of_gt hd)

private lemma log_five_div_five_sub_four_twentyfifths_lt :
    Real.log 5 / 5 - 4 / 25 < (0.1619 : ℝ) := by
  have h := log_five_lt
  linarith

/-- Numerical lower bound $\frac{\log 5}{5} - \frac{4}{25} > 0.1618$ for the quadratic Maclaurin
coefficient of $H(c/5, c)$. -/
theorem log_five_div_five_sub_four_twentyfifths_gt :
    (0.1618 : ℝ) < Real.log 5 / 5 - 4 / 25 := by
  have h := log_five_gt
  linarith

private lemma eventually_strictMaxAngleCard_gt_of_hcube {c δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hcube : Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) ∨ Real.pi / 6 < c)
    (hlow_exp : -(1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2) <
      1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2)
    (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop,
      (1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2) ^ d <
        (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc.1
  have habs : |1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2| <
      1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2 :=
    abs_lt.mpr ⟨hlow_exp, by nlinarith [hc2_pos, hδ]⟩
  have hcoeff_pos : 0 < Real.log 5 / 5 - 4 / 25 := by
    linarith [log_five_div_five_sub_four_twentyfifths_gt]
  set M : ℝ := 1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2
  set B : ℝ := |1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2|
  set δ' : ℝ := (M - B) / (2 * c ^ 2)
  have hδ'_pos : 0 < δ' := div_pos (sub_pos.mpr habs) (by positivity)
  have hbase_eq : 1 + (Real.log 5 / 5 - 4 / 25 - δ') * c ^ 2 = (B + M) / 2 := by
    have hc_ne : c ≠ 0 := hc.1.ne'
    dsimp [δ', M]
    field_simp [hc_ne]
    ring
  have hB_nonneg : 0 ≤ B := abs_nonneg _
  have hM_pos : 0 < M := by positivity
  have hlow' : -M < 1 + (Real.log 5 / 5 - 4 / 25 - δ') * c ^ 2 := by
    rw [hbase_eq]
    linarith
  have hB_lt_mid : B < 1 + (Real.log 5 / 5 - 4 / 25 - δ') * c ^ 2 := by
    rw [hbase_eq]
    linarith
  filter_upwards [eventually_exists_hypergraphBound_ge_quadratic hc hδ'_pos hlow',
    eventually_ge_atTop 1] with d hd hd1
  rcases hd with ⟨k, hk1, _, hk_bound⟩
  rcases exists_uniformHypergraph_inter_lt d hc hk1 with ⟨G, hG_inter, hG_card⟩
  have hcard_le : #G.edges ≤ strictMaxAngleCard (Real.pi / 3 + c) d :=
    card_edges_le_strictMaxAngleCard_of_uniformHypergraph hk1 hc hcube G
      (fun F₁ hF₁ F₂ hF₂ hne ↦ hG_inter F₁ hF₁ F₂ hF₂ hne)
  have hpow_le : (1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2) ^ d ≤ B ^ d :=
    pow_le_pow_of_abs_le (le_refl B) d
  have hpow_lt : B ^ d < (1 + (Real.log 5 / 5 - 4 / 25 - δ') * c ^ 2) ^ d :=
    pow_lt_pow_of_lt_of_pos hB_nonneg hB_lt_mid hd1
  have hcard_real : (#G.edges : ℝ) ≤ (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast hcard_le
  linarith

private lemma eventually_strictMaxAngleCard_bridge_gt :
    ∀ᶠ d : ℕ in atTop,
      (1.045 : ℝ) ^ d < (strictMaxAngleCard (Real.pi / 3 + 47 / 100) d : ℝ) := by
  set c₀ : ℝ := 47 / 100
  have hc₀ : c₀ ∈ Ioo (0 : ℝ) 1 := by norm_num [c₀]
  have hcube₀ :
      Real.cos (Real.pi / 3 + c₀) ≤ (1 - 2 * c₀) / (2 * (1 - c₀)) ∨ Real.pi / 6 < c₀ :=
    Or.inl (cos_pi_div_three_add_le_hypercube_ratio (by norm_num [c₀]))
  have hbase_lt : Real.log (1.046 : ℝ) < entropyRate (c₀ / 5) c₀ := by
    have h3 : Real.log (1.046 : ℝ) ≤ 0.046 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1.046)]
    have h1 := entropyRate_div_five_ge_cubic (c := c₀) (by norm_num [c₀])
    have h2 : (0.049 : ℝ) ≤ (Real.log 5 / 5 - 4 / 25) * c₀ ^ 2 +
        (16 / 125 : ℝ) * c₀ ^ 3 := by
      have hg := log_five_div_five_sub_four_twentyfifths_gt
      dsimp [c₀]
      nlinarith
    linarith
  set Δ : ℝ := (entropyRate (c₀ / 5) c₀ - Real.log (1.046 : ℝ)) / 2
  have hΔ_pos : 0 < Δ := half_pos (sub_pos.mpr hbase_lt)
  filter_upwards [(linearGeApprox_iff.mp (linearGeApprox_log_hypergraphBound hc₀)) Δ hΔ_pos,
    eventually_ge_atTop 15] with d hd hd15
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : 1 ≤ ⌊(c₀ / 5) * (d : ℝ)⌋₊ := by
    refine Nat.le_floor_iff (by positivity) |>.mpr ?_
    have : (15 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd15
    dsimp [c₀]
    norm_num
    linarith
  have hk_le : ⌊(c₀ / 5) * (d : ℝ)⌋₊ ≤ d := by
    have hfloor : (⌊(c₀ / 5) * (d : ℝ)⌋₊ : ℝ) ≤ (c₀ / 5) * (d : ℝ) :=
      Nat.floor_le (by positivity)
    have hle_r : (⌊(c₀ / 5) * (d : ℝ)⌋₊ : ℝ) ≤ (d : ℝ) := by nlinarith [hc₀.2]
    exact Nat.cast_le.mp hle_r
  have hA_pos : 0 < hypergraphBound d ⌊(c₀ / 5) * (d : ℝ)⌋₊ c₀ :=
    hypergraphBound_pos hc₀.2 hk_ge1 hk_le
  have hlog_ge : (d : ℝ) * Real.log (1.046 : ℝ) ≤
      Real.log (hypergraphBound d ⌊(c₀ / 5) * (d : ℝ)⌋₊ c₀) := by
    dsimp [Δ] at hd
    nlinarith [hd_pos]
  rw [← Real.log_pow] at hlog_ge
  have hk_bound : (1.046 : ℝ) ^ d ≤ hypergraphBound d ⌊(c₀ / 5) * (d : ℝ)⌋₊ c₀ :=
    (Real.log_le_log_iff (pow_pos (by norm_num) d) hA_pos).mp hlog_ge
  rcases exists_uniformHypergraph_inter_lt d hc₀ hk_ge1 with ⟨G, hG_inter, hG_card⟩
  have hcard_le : #G.edges ≤ strictMaxAngleCard (Real.pi / 3 + c₀) d :=
    card_edges_le_strictMaxAngleCard_of_uniformHypergraph hk_ge1 hc₀ hcube₀ G
      (fun F₁ hF₁ F₂ hF₂ hne ↦ hG_inter F₁ hF₁ F₂ hF₂ hne)
  have hpow_lt : (1.045 : ℝ) ^ d < (1.046 : ℝ) ^ d :=
    pow_lt_pow_of_lt_of_pos (by positivity) (by norm_num) (by omega)
  have hcard_real : (#G.edges : ℝ) ≤ (strictMaxAngleCard (Real.pi / 3 + c₀) d : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- In the parameter regime where the $a = c / 5$ entropy bound exceeds
$\log(1 + (\log 5 - 8/5)c)$, one has $f_{\pi/3 + c}(d) > (1 + 0.0094 c)^d$ for all
sufficiently large $d$. -/
theorem eventually_strictMaxAngleCard_gt_zero_delta {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hH : Real.log (1 + (Real.log 5 - 8 / 5) * c) ≤ entropyRate (c / 5) c) :
    ∀ᶠ d : ℕ in atTop,
      (1 + 0.0094 * c) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  by_cases hcube :
      Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) ∨ Real.pi / 6 < c
  · have hgap : (0 : ℝ) < (Real.log 5 - 8 / 5 - 0.0094) / 2 := by
      have h := log_five_sub_eight_fifths_gt
      linarith
    set δ₀ : ℝ := (Real.log 5 - 8 / 5 - 0.0094) / 2
    have hc_pos : 0 < c := hc.1
    have hbase_lt : 1 + 0.0094 * c < 1 + (Real.log 5 - 8 / 5 - δ₀) * c := by
      have hcoeff : (0.0094 : ℝ) < Real.log 5 - 8 / 5 - δ₀ := by
        have h := log_five_sub_eight_fifths_gt
        dsimp [δ₀]
        linarith
      nlinarith
    have hlow : -(1 + (Real.log 5 - 8 / 5) * c) < 1 + (Real.log 5 - 8 / 5 - δ₀) * c := by
      nlinarith [hc.1]
    filter_upwards [eventually_exists_hypergraphBound_ge_linear hc hH hgap hlow,
      eventually_ge_atTop 1] with d hd hd1
    rcases hd with ⟨k, hk1, _, hk_bound⟩
    rcases exists_uniformHypergraph_inter_lt d hc hk1 with ⟨G, hG_inter, hG_card⟩
    have hcard_le : #G.edges ≤ strictMaxAngleCard (Real.pi / 3 + c) d :=
      card_edges_le_strictMaxAngleCard_of_uniformHypergraph hk1 hc hcube G
        (fun F₁ hF₁ F₂ hF₂ hne ↦ hG_inter F₁ hF₁ F₂ hF₂ hne)
    have hpow_lt :
        (1 + 0.0094 * c) ^ d < (1 + (Real.log 5 - 8 / 5 - δ₀) * c) ^ d :=
      pow_lt_pow_of_lt_of_pos (by positivity) hbase_lt hd1
    have hcard_real : (#G.edges : ℝ) ≤ (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  · push Not at hcube
    have hc_ge : (47 / 100 : ℝ) ≤ c := by
      by_contra hlt
      exact absurd (cos_pi_div_three_add_le_hypercube_ratio ⟨hc.1, le_of_not_ge hlt⟩)
        hcube.1.not_ge
    have hlt_pi : Real.pi / 3 + c < Real.pi := by linarith [hc.2, Real.two_le_pi]
    have hbase_le : 1 + 0.0094 * c ≤ (1.045 : ℝ) := by linarith [hc.2]
    filter_upwards [eventually_strictMaxAngleCard_bridge_gt] with d hd
    have hpow_le : (1 + 0.0094 * c) ^ d ≤ (1.045 : ℝ) ^ d :=
      pow_le_pow_left₀ (by linarith [hc.1]) hbase_le d
    have hmono :
        (strictMaxAngleCard (Real.pi / 3 + 47 / 100) d : ℝ) ≤
          (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
      exact_mod_cast strictMaxAngleCard_mono_angle (by linarith) hlt_pi d
    linarith

/-- Repaired linear-in-$c$ lower bound: for any $c \in (0, 1)$ satisfying
$\log(1 + (\log 5 - 8/5)c) \le H(c/5, c)$ and any $\delta > 0$ with
$-(1 + 0.0094 c) \le 1 + (0.0094 - \delta)c$, one has
$f_{\pi/3 + c}(d) > (1 + (0.0094 - \delta)c)^d$ for all sufficiently large $d$. -/
theorem eventually_strictMaxAngleCard_gt_linear {c δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hH : Real.log (1 + (Real.log 5 - 8 / 5) * c) ≤ entropyRate (c / 5) c)
    (hδ : 0 < δ) (hlow : -(1 + 0.0094 * c) ≤ 1 + (0.0094 - δ) * c) :
    ∀ᶠ d : ℕ in atTop,
      (1 + (0.0094 - δ) * c) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  have habs : |1 + (0.0094 - δ) * c| ≤ 1 + 0.0094 * c :=
    abs_le.mpr ⟨hlow, by nlinarith [hc.1, hδ]⟩
  filter_upwards [eventually_strictMaxAngleCard_gt_zero_delta hc hH] with d hd
  have hle : (1 + (0.0094 - δ) * c) ^ d ≤ (1 + 0.0094 * c) ^ d :=
    pow_le_pow_of_abs_le habs d
  linarith

/-- Non-strict angle counterpart of `eventually_strictMaxAngleCard_gt_linear` for
$g_{\pi/3 + c}(d)$. -/
theorem eventually_maxAngleCard_gt_linear {c δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hH : Real.log (1 + (Real.log 5 - 8 / 5) * c) ≤ entropyRate (c / 5) c)
    (hδ : 0 < δ) (hlow : -(1 + 0.0094 * c) ≤ 1 + (0.0094 - δ) * c) :
    ∀ᶠ d : ℕ in atTop,
      (1 + (0.0094 - δ) * c) ^ d < (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  have hlt_pi : Real.pi / 3 + c < Real.pi := by
    linarith [hc.2, Real.two_le_pi]
  filter_upwards [eventually_strictMaxAngleCard_gt_linear hc hH hδ hlow] with d hd
  have hfg :
      (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
        (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast strictMaxAngleCard_le_maxAngleCard hlt_pi d
  linarith

/-- Explicit unbroken-interval form of `eventually_strictMaxAngleCard_gt_linear`: holds for every
$c \in [0.056, 1)$ and every $\delta > 0$ with $-(1 + 0.0094 c) \le 1 + (0.0094 - \delta)c$. -/
theorem eventually_strictMaxAngleCard_gt_linear_of_Ico {c δ : ℝ}
    (hc : c ∈ Ico (56 / 1000 : ℝ) 1)
    (hδ : 0 < δ) (hlow : -(1 + 0.0094 * c) ≤ 1 + (0.0094 - δ) * c) :
    ∀ᶠ d : ℕ in atTop,
      (1 + (0.0094 - δ) * c) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  have hc_ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
  exact eventually_strictMaxAngleCard_gt_linear hc_ioo
    (log_one_add_linear_le_entropyRate_of_ge hc) hδ hlow

/-- Universal small-$c$ quadratic lower bound for $f_{\pi/3 + c}(d)$: for every $c \in (0, 1)$
and every $\delta > 0$ with
$-(1 + (\frac{\log 5}{5} - \frac{4}{25})c^2) <
1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta)c^2$, one has
$f_{\pi/3 + c}(d) > (1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta)c^2)^d$ for all sufficiently
large $d$. -/
theorem eventually_strictMaxAngleCard_gt_quadratic {c δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ)
    (hlow : -(1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2) <
      1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2) :
    ∀ᶠ d : ℕ in atTop,
      (1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2) ^ d <
        (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  by_cases hcube :
      Real.cos (Real.pi / 3 + c) ≤ (1 - 2 * c) / (2 * (1 - c)) ∨ Real.pi / 6 < c
  · exact eventually_strictMaxAngleCard_gt_of_hcube hc hcube hlow hδ
  · push Not at hcube
    have hc_ge : (47 / 100 : ℝ) ≤ c := by
      by_contra hlt
      exact absurd (cos_pi_div_three_add_le_hypercube_ratio ⟨hc.1, le_of_not_ge hlt⟩)
        hcube.1.not_ge
    have hc_le_pi6 : c ≤ Real.pi / 6 := hcube.2
    have hc_le_half : c ≤ 0.525 := by
      have hpi : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d4]
      linarith
    have hlt_pi : Real.pi / 3 + c < Real.pi := by linarith [hc.2, Real.two_le_pi]
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc.1
    have hcoeff_lt : Real.log 5 / 5 - 4 / 25 < (0.1619 : ℝ) :=
      log_five_div_five_sub_four_twentyfifths_lt
    have hM_lt : 1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2 < 1.045 := by
      have hc2_le : c ^ 2 ≤ (0.525 : ℝ) ^ 2 := by nlinarith [hc.1]
      nlinarith
    have hbase_abs : |1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2| < (1.045 : ℝ) := by
      have habs : |1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2| <
          1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2 :=
        abs_lt.mpr ⟨hlow, by nlinarith [hc2_pos, hδ]⟩
      linarith
    filter_upwards [eventually_strictMaxAngleCard_bridge_gt] with d hd
    have hpow_le : (1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2) ^ d ≤ (1.045 : ℝ) ^ d :=
      pow_le_pow_of_abs_le hbase_abs.le d
    have hmono :
        (strictMaxAngleCard (Real.pi / 3 + 47 / 100) d : ℝ) ≤
          (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
      exact_mod_cast strictMaxAngleCard_mono_angle (by linarith) hlt_pi d
    linarith

/-- Explicit numerical quadratic lower bound $f_{\pi/3 + c}(d) > (1 + 0.1618 c^2)^d$ for every
$c \in (0, 1)$ and all sufficiently large $d$. -/
theorem eventually_strictMaxAngleCard_gt_quadratic_const {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ d : ℕ in atTop,
      (1 + 0.1618 * c ^ 2) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  set δ : ℝ := Real.log 5 / 5 - 4 / 25 - 0.1618
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith [log_five_div_five_sub_four_twentyfifths_gt]
  have heq : 1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2 = 1 + 0.1618 * c ^ 2 := by
    dsimp [δ]
    ring
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc.1
  have hlow :
      -(1 + (Real.log 5 / 5 - 4 / 25) * c ^ 2) <
        1 + (Real.log 5 / 5 - 4 / 25 - δ) * c ^ 2 := by
    rw [heq]
    nlinarith [log_five_div_five_sub_four_twentyfifths_gt]
  simpa [heq] using eventually_strictMaxAngleCard_gt_quadratic hc hδ_pos hlow

/-- Non-strict angle counterpart of `eventually_strictMaxAngleCard_gt_quadratic_const` for
$g_{\pi/3 + c}(d)$ across all $c \in (0, 1)$. -/
theorem eventually_maxAngleCard_gt_quadratic_const {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ d : ℕ in atTop,
      (1 + 0.1618 * c ^ 2) ^ d < (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  have hlt_pi : Real.pi / 3 + c < Real.pi := by linarith [hc.2, Real.two_le_pi]
  filter_upwards [eventually_strictMaxAngleCard_gt_quadratic_const hc] with d hd
  have hfg :
      (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
        (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast strictMaxAngleCard_le_maxAngleCard hlt_pi d
  linarith

/-- Joint two-sided exponential bounds for every $c \in (0, 0.02)$: for all sufficiently large
$d$, $(1 + 0.1618 c^2)^d < f_{\pi/3 + c}(d) < (1 + 3.75 c)^d$. -/
theorem eventually_strictMaxAngleCard_sandwich_small_c {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 0.02) :
    ∀ᶠ d : ℕ in atTop,
      (1 + 0.1618 * c ^ 2) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ∧
        (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) < (1 + 3.75 * c) ^ d := by
  have hc_ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, by linarith [hc.2]⟩
  exact (eventually_strictMaxAngleCard_gt_quadratic_const hc_ioo).and
    (eventually_strictMaxAngleCard_lt_upper hc)

/-- Specialization of the two-sided exponential bounds to $61^\circ = \frac{61\pi}{180} =
\frac{\pi}{3} + \frac{\pi}{180}$. -/
theorem eventually_strictMaxAngleCard_sixty_one_deg_sandwich :
    ∀ᶠ d : ℕ in atTop,
      (1 + 0.1618 * (Real.pi / 180) ^ 2) ^ d <
          (strictMaxAngleCard (61 * Real.pi / 180) d : ℝ) ∧
        (strictMaxAngleCard (61 * Real.pi / 180) d : ℝ) < (1 + Real.pi / 48) ^ d := by
  have heq : 61 * Real.pi / 180 = Real.pi / 3 + Real.pi / 180 := by ring
  have heq2 : (3.75 : ℝ) * (Real.pi / 180) = Real.pi / 48 := by ring
  filter_upwards [eventually_strictMaxAngleCard_sandwich_small_c pi_div_180_mem_Ioo_upper]
    with d hd
  rw [heq]
  exact ⟨hd.1, by simpa [heq2] using hd.2⟩

/-- Concrete non-vacuity witness for the linear-regime hypotheses of
`eventually_strictMaxAngleCard_gt_linear` at $c = 1/10$ and $\delta = 1/1000$. -/
theorem exists_linear_regime_witness :
    let c : ℝ := 1 / 10
    let δ : ℝ := 1 / 1000
    c ∈ Ioo (0 : ℝ) 1 ∧
      Real.log (1 + (Real.log 5 - 8 / 5) * c) ≤ entropyRate (c / 5) c ∧
      0 < δ ∧ -(1 + 0.0094 * c) ≤ 1 + (0.0094 - δ) * c ∧
      ∀ᶠ d : ℕ in atTop,
        (1 + (0.0094 - δ) * c) ^ d < (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) := by
  dsimp only
  have hc_ioo : (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hH : Real.log (1 + (Real.log 5 - 8 / 5) * (1 / 10 : ℝ)) ≤
      entropyRate ((1 / 10 : ℝ) / 5) (1 / 10 : ℝ) :=
    log_one_add_linear_le_entropyRate_of_ge (by norm_num)
  have hδ : (0 : ℝ) < 1 / 1000 := by norm_num
  have hlow : -(1 + 0.0094 * (1 / 10 : ℝ)) ≤ 1 + (0.0094 - (1 / 1000 : ℝ)) * (1 / 10 : ℝ) := by
    norm_num
  exact ⟨hc_ioo, hH, hδ, hlow, eventually_strictMaxAngleCard_gt_linear hc_ioo hH hδ hlow⟩

end Papers.arxiv_2110_02415
