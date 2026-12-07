module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2111_06386.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic

/-!
# Overlay Code Construction and Existence for Keyless AWGN Authentication

Formalizes the information-theoretic lemmas for binary mutual information, the Stirling–Robbins
hypergeometric tail bound (`lem:tec_codevid19`), the recursive lexicographical order-preserving
overlay code construction (`cc:overlay`), the concrete `n = 9`, `K = {0, 1/2}`, `|M| = 12`
example (`app:ex`), and the finite-blocklength (`thm:codevid19`) and asymptotic
(`cor:wedontwantthemtogetofftheshipbecausethatmaydoubleournumbers`) overlay code existence
theorems from Graves, Beemer, Kliewer, Kosut, and Yu,
*"Keyless Authentication for AWGN Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.binaryMutualInfo_eq_entropy`,
  `Papers.arxiv_2111_06386.binaryMutualInfo_mono_left`: entropy decomposition and left
  monotonicity of $\mathbb{I}_2(a \| b)$.
- `Papers.arxiv_2111_06386.hypergeometric_neg_log_bound`: hypergeometric tail exponent bound
  (`lem:tec_codevid19`) via Robbins's factorial bounds.
- `Papers.arxiv_2111_06386.overlayCodeConstruction`,
  `Papers.arxiv_2111_06386.overlayCodeConstruction_range_subset`,
  `Papers.arxiv_2111_06386.overlayCodeConstruction_level_count`: recursive order-preserving
  overlay code construction (`cc:overlay`) and its deterministic properties.
- `Papers.arxiv_2111_06386.exampleOverlayCode`,
  `Papers.arxiv_2111_06386.exampleOverlayCode_isOverlayCode`: concrete `n = 9`, `K = {0, 1/2}`
  overlay code witness (`app:ex`).
- `Papers.arxiv_2111_06386.exists_overlayCode`: finite-blocklength existence of
  `(r, K, γ)`-overlay codes (`thm:codevid19`).
- `Papers.arxiv_2111_06386.exists_overlayCode_eventually`: asymptotic existence of
  `(r, K, γ)`-overlay codes (`cor:wedontwantthemtogetofftheshipbecausethatmaydoubleournumbers`).

## Source correspondence

In `main.tex`:
- Section `sec:notation` (line 299) & Appendix `app:codevid19` (line 1625):
  `binaryMutualInfo_eq_entropy`, `binaryMutualInfo_mono_left`.
- Section `sec:results` (`thm:codevid19`,
  `cor:wedontwantthemtogetofftheshipbecausethatmaydoubleournumbers`) and Appendix `app:codevid19`
  (`cc:overlay`, `app:ex`, `lem:tec_codevid19`): `overlayCodeConstruction`, `exampleOverlayCode`,
  `exampleOverlayCode_isOverlayCode`, `hypergeometric_neg_log_bound`, `exists_overlayCode`,
  `exists_overlayCode_eventually`.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace Papers.arxiv_2111_06386

/-! ### Binary entropy, KL divergence, and mutual information properties -/

private lemma binaryKLDiv_eq_neg_binEntropy_sub {x b : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    InformationTheory.binaryKLDiv x b =
      -Real.binEntropy x - x * Real.log b - (1 - x) * Real.log (1 - b) := by
  rw [InformationTheory.binaryKLDiv_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.log_div hx0.ne' hb0.ne', Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hb1).ne']
  simp only [Real.negMulLog_def]
  ring

/-- Entropy expansion $\mathbb{I}_2(a \| b) = \mathbb{H}_2(b) - b \mathbb{H}_2(a) -
(1 - b) \mathbb{H}_2(b \frac{1-a}{1-b})$ (`main.tex:299`). -/
theorem binaryMutualInfo_eq_entropy {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hab : b * (1 - a) < 1 - b) :
    binaryMutualInfo a b =
      Real.binEntropy b - b * Real.binEntropy a -
        (1 - b) * Real.binEntropy (b * (1 - a) / (1 - b)) := by
  have hb1' : 0 < 1 - b := sub_pos.mpr hb1
  have hp0 : 0 < b * (1 - a) / (1 - b) := div_pos (mul_pos hb0 (sub_pos.mpr ha1)) hb1'
  have hp1 : b * (1 - a) / (1 - b) < 1 := (div_lt_one hb1').mpr hab
  rw [binaryMutualInfo_def, binaryKLDiv_eq_neg_binEntropy_sub ha0 ha1 hb0 hb1,
    binaryKLDiv_eq_neg_binEntropy_sub hp0 hp1 hb0 hb1]
  have hcancel : (1 - b) * (b * (1 - a) / (1 - b)) = b * (1 - a) := mul_div_cancel₀ _ hb1'.ne'
  calc
    b * (-Real.binEntropy a - a * Real.log b - (1 - a) * Real.log (1 - b)) +
        (1 - b) * (-Real.binEntropy (b * (1 - a) / (1 - b)) -
          b * (1 - a) / (1 - b) * Real.log b -
          (1 - b * (1 - a) / (1 - b)) * Real.log (1 - b))
        = (-b * Real.log b - (1 - b) * Real.log (1 - b)) - b * Real.binEntropy a -
            (1 - b) * Real.binEntropy (b * (1 - a) / (1 - b)) -
            ((1 - b) * (b * (1 - a) / (1 - b)) - b * (1 - a)) *
              (Real.log b - Real.log (1 - b)) := by ring
    _ = Real.binEntropy b - b * Real.binEntropy a -
          (1 - b) * Real.binEntropy (b * (1 - a) / (1 - b)) := by
        rw [hcancel, sub_self, zero_mul, sub_zero,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub b]
        simp only [Real.negMulLog_def]; ring

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  simpa [sub_eq_add_neg, add_comm] using (hasDerivAt_id x).neg.const_add (1 : ℝ)

private lemma hasDerivAt_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt Real.binEntropy (Real.log ((1 - x) / x)) x := by
  have h1 : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x := by
    rw [← Real.deriv_binEntropy]
    exact (Real.differentiableAt_binEntropy hx0.ne' hx1.ne).hasDerivAt
  rwa [← Real.log_div (sub_pos.mpr hx1).ne' hx0.ne'] at h1

private lemma hasDerivAt_binaryMutualInfo_left {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : b * (1 - a) < 1 - b) :
    HasDerivAt (fun x ↦ binaryMutualInfo x b)
      (b * (Real.log ((1 - b * (1 - a) / (1 - b)) / (b * (1 - a) / (1 - b))) -
        Real.log ((1 - a) / a))) a := by
  have hb1' : 0 < 1 - b := sub_pos.mpr hb1
  have hp0 : 0 < b * (1 - a) / (1 - b) := div_pos (mul_pos hb0 (sub_pos.mpr ha1)) hb1'
  have hp1 : b * (1 - a) / (1 - b) < 1 := (div_lt_one hb1').mpr hab
  have hp_deriv : HasDerivAt (fun x : ℝ ↦ b * (1 - x) / (1 - b)) (-b / (1 - b)) a :=
    (((hasDerivAt_one_sub a).const_mul b).div_const (1 - b)).congr_deriv (by ring)
  have hg_deriv : HasDerivAt
      (fun x ↦ Real.binEntropy b - b * Real.binEntropy x -
        (1 - b) * Real.binEntropy (b * (1 - x) / (1 - b)))
      (b * (Real.log ((1 - b * (1 - a) / (1 - b)) / (b * (1 - a) / (1 - b))) -
        Real.log ((1 - a) / a))) a := by
    refine (((hasDerivAt_const a (Real.binEntropy b)).sub
      ((hasDerivAt_binEntropy ha0 ha1).const_mul b)).sub
      (((hasDerivAt_binEntropy hp0 hp1).comp a hp_deriv).const_mul (1 - b))).congr_deriv ?_
    have hcancel : (1 - b) * (-b / (1 - b)) = -b := mul_div_cancel₀ _ hb1'.ne'
    calc
      0 - b * Real.log ((1 - a) / a) -
          (1 - b) * (Real.log ((1 - b * (1 - a) / (1 - b)) / (b * (1 - a) / (1 - b))) *
            (-b / (1 - b)))
          = -b * Real.log ((1 - a) / a) - ((1 - b) * (-b / (1 - b))) *
              Real.log ((1 - b * (1 - a) / (1 - b)) / (b * (1 - a) / (1 - b))) := by ring
      _ = b * (Real.log ((1 - b * (1 - a) / (1 - b)) / (b * (1 - a) / (1 - b))) -
            Real.log ((1 - a) / a)) := by rw [hcancel]; ring
  have hev_ab : ∀ᶠ x in 𝓝 a, b * (1 - x) < 1 - b :=
    (by fun_prop : Continuous fun x : ℝ ↦ b * (1 - x)).continuousAt.eventually_lt
      continuousAt_const hab
  refine hg_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ha0 ha1, hev_ab] with x hx hxab
  exact binaryMutualInfo_eq_entropy hx.1 hx.2 hb0 hb1 hxab

/-- Left monotonicity of $\mathbb{I}_2(a \| b)$ for $0 < b \le a_1 \le a_2 < 1$
(`main.tex:1625`). -/
theorem binaryMutualInfo_mono_left {a₁ a₂ b : ℝ}
    (hb : 0 < b) (hba₁ : b ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ < 1) :
    binaryMutualInfo a₁ b ≤ binaryMutualInfo a₂ b := by
  have hb1 : b < 1 := lt_of_le_of_lt (hba₁.trans ha₁₂) ha₂
  have hb1' : 0 < 1 - b := sub_pos.mpr hb1
  have hab_of_ge : ∀ x : ℝ, b ≤ x → x < 1 → b * (1 - x) < 1 - b := by
    intro x _ hx1
    have h1 : b * (1 - x) < 1 * (1 - x) := mul_lt_mul_of_pos_right hb1 (sub_pos.mpr hx1)
    linarith
  have hcont : ContinuousOn (fun x ↦ binaryMutualInfo x b) (Ico b 1) := fun x hx ↦
    (hasDerivAt_binaryMutualInfo_left (lt_of_lt_of_le hb hx.1) hx.2 hb hb1
      (hab_of_ge x hx.1 hx.2)).continuousAt.continuousWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Ico b 1), 0 ≤ deriv (fun t ↦ binaryMutualInfo t b) x := by
    intro x hx; rw [interior_Ico] at hx
    have hx0 : 0 < x := lt_trans hb hx.1
    rw [(hasDerivAt_binaryMutualInfo_left hx0 hx.2 hb hb1 (hab_of_ge x hx.1.le hx.2)).deriv]
    have hp0 : 0 < b * (1 - x) / (1 - b) := div_pos (mul_pos hb (sub_pos.mpr hx.2)) hb1'
    have hpx : b * (1 - x) / (1 - b) ≤ x := by rw [div_le_iff₀ hb1']; nlinarith [hx.1]
    have hratio : (1 - x) / x ≤ (1 - b * (1 - x) / (1 - b)) / (b * (1 - x) / (1 - b)) := by
      rw [div_le_div_iff₀ hx0 hp0]; nlinarith [hx.2]
    exact mul_nonneg hb.le
      (sub_nonneg.mpr (Real.log_le_log (div_pos (sub_pos.mpr hx.2) hx0) hratio))
  exact monotoneOn_of_deriv_nonneg (convex_Ico b 1) hcont
    (fun x hx ↦ by
      rw [interior_Ico] at hx
      exact (hasDerivAt_binaryMutualInfo_left (lt_trans hb hx.1) hx.2 hb hb1
        (hab_of_ge x hx.1.le hx.2)).differentiableAt.differentiableWithinAt)
    hderiv_nonneg ⟨hba₁, lt_of_le_of_lt ha₁₂ ha₂⟩ ⟨hba₁.trans ha₁₂, ha₂⟩ ha₁₂

/-! ### Stirling–Robbins hypergeometric tail bound (`lem:tec_codevid19`) -/

private lemma stirling_log_gt {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + Real.log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ) + 1) <
      Real.log (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_lt_log (by positivity) (Real.stirling_robbins_lt_factorial hn)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (pow_ne_zero _ (by positivity)),
    Real.log_sqrt (by positivity), Real.log_pow,
    Real.log_div hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
  linarith

private lemma stirling_log_lt {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) <
      (n : ℝ) * Real.log n - n + Real.log (2 * Real.pi * n) / 2 + 1 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_lt_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Real.factorial_lt_stirling_robbins hn)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (pow_ne_zero _ (by positivity)),
    Real.log_sqrt (by positivity), Real.log_pow,
    Real.log_div hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
  linarith

private lemma real_choose_eq_factorial_div {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  rw [Nat.choose_eq_factorial_div_factorial hk,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hk)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero k)
        (Nat.factorial_ne_zero (n - k))))]
  push_cast; rfl

private lemma inv_twelve_le {x : ℝ} (hx : 1 ≤ x) : 1 / (12 * x) ≤ 1 / 12 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

private lemma poly_bound_interior {a b c d : ℝ}
    (hb_nn : 0 ≤ b) (hab_nn : 0 ≤ a - b) (hb_lt : b < a) (_hab_lt : a - b < a)
    (hc_ge : 1 ≤ c) (hbc_ge : 1 ≤ b - c) (hd_ge : 1 ≤ d) :
    b ^ 2 * (a - b) ^ 2 ≤ 2 * Real.pi * a ^ 5 * c * (b - c) ^ 2 * d := by
  have ha_ge : 1 ≤ a := by linarith
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hab2 : (a - b) ^ 2 ≤ a ^ 2 := by nlinarith
  have h1 : b ^ 2 * (a - b) ^ 2 ≤ a ^ 4 := by nlinarith [sq_nonneg b, sq_nonneg a]
  have h2 : a ^ 4 ≤ 2 * a ^ 5 := by nlinarith [sq_nonneg (a ^ 2)]
  have hbc2 : 1 ≤ (b - c) ^ 2 := by nlinarith
  have h3a : 1 ≤ c * (b - c) ^ 2 := by nlinarith
  have h3 : 1 ≤ c * (b - c) ^ 2 * d := by nlinarith
  have hpi2 : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  calc
    b ^ 2 * (a - b) ^ 2 ≤ a ^ 4 := h1
    _ ≤ 2 * a ^ 5 := h2
    _ ≤ 2 * Real.pi * a ^ 5 := mul_le_mul_of_nonneg_right hpi2 (by positivity)
    _ = 2 * Real.pi * a ^ 5 * 1 := by ring
    _ ≤ 2 * Real.pi * a ^ 5 * (c * (b - c) ^ 2 * d) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * Real.pi * a ^ 5 * c * (b - c) ^ 2 * d := by ring

private lemma poly_bound_boundary {a b c : ℝ}
    (ha3 : 3 ≤ a) (hb_nn : 0 ≤ b) (hb_lt : b < a) (hc_ge : 1 ≤ c) :
    2 * Real.pi * b ^ 2 ≤ a ^ 5 * c := by
  have hpi8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
  have h1 : 2 * Real.pi * b ^ 2 ≤ 8 * a ^ 2 := by nlinarith
  have ha2 : 9 ≤ a ^ 2 := by nlinarith
  have ha3' : 27 ≤ a ^ 3 := by nlinarith
  have h2 : 8 * a ^ 2 ≤ a ^ 5 := by nlinarith [sq_nonneg a]
  nlinarith [pow_pos (by linarith : 0 < a) 5]

private lemma hypergeometric_neg_log_bound_interior {a b c : ℕ}
    (hc1 : 1 ≤ c) (hcb : c < b) (hba : b < a) (hd1 : 1 ≤ (a - b) - (b - c)) :
    (a : ℝ) * binaryMutualInfo ((c : ℝ) / b) ((b : ℝ) / a) - 1 / 3 - 2 * Real.log (a : ℝ) ≤
      -Real.log (((b.choose c : ℝ) * ((a - b).choose (b - c) : ℝ)) / (a.choose b : ℝ)) := by
  set d : ℕ := (a - b) - (b - c)
  have hbc1 : 1 ≤ b - c := by omega
  have hb1 : 1 ≤ b := by omega
  have hab1 : 1 ≤ a - b := by omega
  have ha1 : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc1
  have hbc_pos : (0 : ℝ) < (b - c : ℕ) := by exact_mod_cast hbc1
  have hab_pos : (0 : ℝ) < (a - b : ℕ) := by exact_mod_cast hab1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hcast_bc : ((b - c : ℕ) : ℝ) = (b : ℝ) - c := Nat.cast_sub hcb.le
  have hcast_ab : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := Nat.cast_sub hba.le
  have hcast_d : (d : ℝ) = (a : ℝ) - 2 * b + c := by
    have h1 : (d : ℝ) + ((b - c : ℕ) : ℝ) = ((a - b : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : b - c ≤ a - b)
    linarith
  have hratio : ((b.choose c : ℝ) * ((a - b).choose (b - c) : ℝ)) / (a.choose b : ℝ) =
      ((b.factorial : ℝ) ^ 2 * ((a - b).factorial : ℝ) ^ 2) /
        ((a.factorial : ℝ) * (c.factorial : ℝ) * ((b - c).factorial : ℝ) ^ 2 *
          (d.factorial : ℝ)) := by
    rw [real_choose_eq_factorial_div hcb.le,
      real_choose_eq_factorial_div (by omega : b - c ≤ a - b),
      real_choose_eq_factorial_div hba.le]
    dsimp only [d]
    have hne : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 :=
      fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hne a, hne b, hne c, hne (b - c), hne (a - b), hne ((a - b) - (b - c))]
  have hneglog :
      -Real.log (((b.choose c : ℝ) * ((a - b).choose (b - c) : ℝ)) / (a.choose b : ℝ)) =
        Real.log (a.factorial : ℝ) + Real.log (c.factorial : ℝ) +
          2 * Real.log ((b - c).factorial : ℝ) + Real.log (d.factorial : ℝ) -
          2 * Real.log (b.factorial : ℝ) - 2 * Real.log ((a - b).factorial : ℝ) := by
    rw [hratio, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hmi : (a : ℝ) * binaryMutualInfo ((c : ℝ) / b) ((b : ℝ) / a) =
      (a : ℝ) * Real.log a + (c : ℝ) * Real.log c +
        2 * ((b - c : ℕ) : ℝ) * Real.log ((b - c : ℕ) : ℝ) + (d : ℝ) * Real.log d -
        2 * (b : ℝ) * Real.log b - 2 * ((a - b : ℕ) : ℝ) * Real.log ((a - b : ℕ) : ℝ) := by
    rw [binaryMutualInfo_def, InformationTheory.binaryKLDiv_def,
      InformationTheory.binaryKLDiv_def]
    have h1mc : 1 - (c : ℝ) / b = ((b - c : ℕ) : ℝ) / b := by rw [hcast_bc]; field_simp [hb_pos.ne']
    have h1mb : 1 - (b : ℝ) / a = ((a - b : ℕ) : ℝ) / a := by rw [hcast_ab]; field_simp [ha_pos.ne']
    have hp : (b : ℝ) / a * (1 - (c : ℝ) / b) / (1 - (b : ℝ) / a) =
        ((b - c : ℕ) : ℝ) / ((a - b : ℕ) : ℝ) := by
      rw [h1mc, h1mb]; field_simp [ha_pos.ne', hb_pos.ne', hab_pos.ne']
    have h1mp : 1 - ((b - c : ℕ) : ℝ) / ((a - b : ℕ) : ℝ) = (d : ℝ) / ((a - b : ℕ) : ℝ) := by
      rw [one_sub_div hab_pos.ne']; congr 1; linarith [hcast_bc, hcast_ab, hcast_d]
    rw [hp, h1mp, h1mc, h1mb,
      Real.log_div (div_pos hc_pos hb_pos).ne' (div_pos hb_pos ha_pos).ne',
      Real.log_div (div_pos hbc_pos hb_pos).ne' (div_pos hab_pos ha_pos).ne',
      Real.log_div (div_pos hbc_pos hab_pos).ne' (div_pos hb_pos ha_pos).ne',
      Real.log_div (div_pos hd_pos hab_pos).ne' (div_pos hab_pos ha_pos).ne',
      Real.log_div hc_pos.ne' hb_pos.ne', Real.log_div hb_pos.ne' ha_pos.ne',
      Real.log_div hbc_pos.ne' hb_pos.ne', Real.log_div hab_pos.ne' ha_pos.ne',
      Real.log_div hbc_pos.ne' hab_pos.ne', Real.log_div hd_pos.ne' hab_pos.ne']
    field_simp [ha_pos.ne', hb_pos.ne', hab_pos.ne']
    have hlin_bc : ((b - c : ℕ) : ℝ) - ((b : ℝ) - c) = 0 := by linarith [hcast_bc]
    have hlin_ab : ((a - b : ℕ) : ℝ) - ((a : ℝ) - b) = 0 := by linarith [hcast_ab]
    have hlin_d : (d : ℝ) - ((a : ℝ) - 2 * b + c) = 0 := by linarith [hcast_d]
    linear_combination
      (-2 * Real.log b + 2 * Real.log a - 2 * Real.log ((a - b : ℕ) : ℝ)) * hlin_bc +
      (2 * Real.log ((a - b : ℕ) : ℝ)) * hlin_ab +
      (Real.log a - 2 * Real.log ((a - b : ℕ) : ℝ)) * hlin_d
  have hzeta :
      1 / (12 * (a : ℝ) + 1) + 1 / (12 * (c : ℝ) + 1) +
        2 / (12 * ((b - c : ℕ) : ℝ) + 1) + 1 / (12 * (d : ℝ) + 1) -
        2 / (12 * (b : ℝ)) - 2 / (12 * ((a - b : ℕ) : ℝ)) > -1 / 3 := by
    have h1 := inv_twelve_le (by exact_mod_cast hb1 : (1 : ℝ) ≤ b)
    have h2 := inv_twelve_le (by exact_mod_cast hab1 : (1 : ℝ) ≤ (a - b : ℕ))
    have h3 : 2 / (12 * (b : ℝ)) = 2 * (1 / (12 * (b : ℝ))) := by ring
    have h4 : 2 / (12 * ((a - b : ℕ) : ℝ)) = 2 * (1 / (12 * ((a - b : ℕ) : ℝ))) := by ring
    linarith [(by positivity : 0 < 1 / (12 * (a : ℝ) + 1)),
      (by positivity : 0 < 1 / (12 * (c : ℝ) + 1)),
      (by positivity : 0 < 2 / (12 * ((b - c : ℕ) : ℝ) + 1)),
      (by positivity : 0 < 1 / (12 * (d : ℝ) + 1))]
  have hpi_term :
      Real.log (2 * Real.pi * a) / 2 + Real.log (2 * Real.pi * c) / 2 +
        2 * (Real.log (2 * Real.pi * ((b - c : ℕ) : ℝ)) / 2) +
        Real.log (2 * Real.pi * d) / 2 -
        2 * (Real.log (2 * Real.pi * b) / 2) -
        2 * (Real.log (2 * Real.pi * ((a - b : ℕ) : ℝ)) / 2) ≥ -2 * Real.log (a : ℝ) := by
    have hbaR : (b : ℝ) < a := by exact_mod_cast hba
    have hpoly := poly_bound_interior hb_pos.le (sub_nonneg.mpr hbaR.le) hbaR (by linarith)
      (by exact_mod_cast hc1 : (1 : ℝ) ≤ c)
      (by rw [← hcast_bc]; exact_mod_cast hbc1 : (1 : ℝ) ≤ (b : ℝ) - c)
      (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)
    rw [← hcast_ab, ← hcast_bc] at hpoly
    have hlog_poly := Real.log_le_log (by positivity) hpoly
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity : (2 : ℝ) ≠ 0) Real.pi_ne_zero,
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_poly
    rw [Real.log_mul (by positivity) ha_pos.ne', Real.log_mul (by positivity) hc_pos.ne',
      Real.log_mul (by positivity) hbc_pos.ne', Real.log_mul (by positivity) hd_pos.ne',
      Real.log_mul (by positivity) hb_pos.ne', Real.log_mul (by positivity) hab_pos.ne',
      Real.log_mul (by positivity : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
    ring_nf at hlog_poly ⊢; linarith
  have hsa := stirling_log_gt ha1; have hsc := stirling_log_gt hc1
  have hsbc := stirling_log_gt hbc1; have hsd := stirling_log_gt hd1
  have hsb := stirling_log_lt hb1; have hsab := stirling_log_lt hab1
  have hlin : -(a : ℝ) - c - 2 * ((b - c : ℕ) : ℝ) - d +
      2 * (b : ℝ) + 2 * ((a - b : ℕ) : ℝ) = 0 := by linarith [hcast_bc, hcast_ab, hcast_d]
  ring_nf at hneglog hmi hpi_term hzeta hsa hsc hsbc hsd hsb hsab ⊢; linarith

private lemma hypergeometric_neg_log_bound_boundary {a b c : ℕ}
    (hc1 : 1 ≤ c) (hcb : c < b) (hba : b < a) (heq : a - b = b - c) :
    (a : ℝ) * binaryMutualInfo ((c : ℝ) / b) ((b : ℝ) / a) - 1 / 3 - 2 * Real.log (a : ℝ) ≤
      -Real.log (((b.choose c : ℝ) * ((a - b).choose (b - c) : ℝ)) / (a.choose b : ℝ)) := by
  have hb1 : 1 ≤ b := by omega
  have ha1 : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc1
  have hcast_eq : (a : ℝ) - b = (b : ℝ) - c := by
    have h1 : ((a - b : ℕ) : ℝ) = ((b - c : ℕ) : ℝ) := by exact_mod_cast heq
    rwa [Nat.cast_sub hba.le, Nat.cast_sub hcb.le] at h1
  have hratio : ((b.choose c : ℝ) * ((a - b).choose (b - c) : ℝ)) / (a.choose b : ℝ) =
      ((b.factorial : ℝ) ^ 2) / ((a.factorial : ℝ) * (c.factorial : ℝ)) := by
    rw [heq, Nat.choose_self, Nat.cast_one, mul_one,
      real_choose_eq_factorial_div hcb.le, real_choose_eq_factorial_div hba.le, heq]
    have hne : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 :=
      fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hne a, hne b, hne c, hne (b - c)]
  have hneglog :
      -Real.log (((b.choose c : ℝ) * ((a - b).choose (b - c) : ℝ)) / (a.choose b : ℝ)) =
        Real.log (a.factorial : ℝ) + Real.log (c.factorial : ℝ) -
          2 * Real.log (b.factorial : ℝ) := by
    rw [hratio, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hmi : (a : ℝ) * binaryMutualInfo ((c : ℝ) / b) ((b : ℝ) / a) =
      (a : ℝ) * Real.log a + (c : ℝ) * Real.log c - 2 * (b : ℝ) * Real.log b := by
    rw [binaryMutualInfo_def, InformationTheory.binaryKLDiv_def,
      InformationTheory.binaryKLDiv_def]
    have h1mc : 1 - (c : ℝ) / b = ((b : ℝ) - c) / b := by field_simp [hb_pos.ne']
    have h1mb : 1 - (b : ℝ) / a = ((b : ℝ) - c) / a := by rw [← hcast_eq]; field_simp [ha_pos.ne']
    have hbc_pos : (0 : ℝ) < (b : ℝ) - c := sub_pos.mpr (by exact_mod_cast hcb)
    have hp : (b : ℝ) / a * (1 - (c : ℝ) / b) / (1 - (b : ℝ) / a) = 1 := by
      rw [h1mc, h1mb]; field_simp [ha_pos.ne', hb_pos.ne', hbc_pos.ne']
    rw [hp, h1mc, h1mb, sub_self, zero_div, zero_mul, add_zero,
      one_mul, one_div, Real.log_inv,
      Real.log_div (div_pos hc_pos hb_pos).ne' (div_pos hb_pos ha_pos).ne',
      Real.log_div (div_pos hbc_pos hb_pos).ne' (div_pos hbc_pos ha_pos).ne',
      Real.log_div hc_pos.ne' hb_pos.ne', Real.log_div hb_pos.ne' ha_pos.ne',
      Real.log_div hbc_pos.ne' hb_pos.ne', Real.log_div hbc_pos.ne' ha_pos.ne']
    field_simp [ha_pos.ne', hb_pos.ne']
    linear_combination -Real.log a * hcast_eq
  have hzeta :
      1 / (12 * (a : ℝ) + 1) + 1 / (12 * (c : ℝ) + 1) - 2 / (12 * (b : ℝ)) > -1 / 3 := by
    have h1 := inv_twelve_le (by exact_mod_cast hb1 : (1 : ℝ) ≤ b)
    have h2 : 2 / (12 * (b : ℝ)) = 2 * (1 / (12 * (b : ℝ))) := by ring
    linarith [(by positivity : 0 < 1 / (12 * (a : ℝ) + 1)),
      (by positivity : 0 < 1 / (12 * (c : ℝ) + 1))]
  have hpi_term :
      Real.log (2 * Real.pi * a) / 2 + Real.log (2 * Real.pi * c) / 2 -
        2 * (Real.log (2 * Real.pi * b) / 2) ≥ -2 * Real.log (a : ℝ) := by
    have hpoly := poly_bound_boundary (by exact_mod_cast (show 3 ≤ a by omega) : (3 : ℝ) ≤ a)
      hb_pos.le (by exact_mod_cast hba : (b : ℝ) < a) (by exact_mod_cast hc1 : (1 : ℝ) ≤ c)
    have hlog_poly := Real.log_le_log (by positivity) hpoly
    rw [Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (by positivity),
      Real.log_mul (by positivity : (2 : ℝ) ≠ 0) Real.pi_ne_zero,
      Real.log_mul (by positivity : (a : ℝ) ^ 5 ≠ 0) hc_pos.ne',
      Real.log_pow, Real.log_pow] at hlog_poly
    rw [Real.log_mul (by positivity) ha_pos.ne', Real.log_mul (by positivity) hc_pos.ne',
      Real.log_mul (by positivity) hb_pos.ne',
      Real.log_mul (by positivity : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
    ring_nf at hlog_poly ⊢
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2),
      Real.log_pos (by linarith [Real.two_le_pi] : (1 : ℝ) < Real.pi)]
  have hsa := stirling_log_gt ha1; have hsc := stirling_log_gt hc1; have hsb := stirling_log_lt hb1
  have hlin : -(a : ℝ) - c + 2 * (b : ℝ) = 0 := by linarith [hcast_eq]
  ring_nf at hneglog hmi hpi_term hzeta hsa hsc hsb ⊢; linarith

/-- Hypergeometric tail exponent bound (`lem:tec_codevid19`, `main.tex:1424-1438`) proved via
Robbins's factorial inequalities (`Real.stirling_robbins_lt_factorial` and
`Real.factorial_lt_stirling_robbins`). -/
theorem hypergeometric_neg_log_bound {a b c : ℕ}
    (hc1 : 1 ≤ c) (hbc_lo : b - (a - b) ≤ c) (hcb : c < b) (hba : b < a) :
    (a : ℝ) * binaryMutualInfo ((c : ℝ) / b) ((b : ℝ) / a) - 1 / 3 - 2 * Real.log (a : ℝ) ≤
      -Real.log (((b.choose c : ℝ) * ((a - b).choose (b - c) : ℝ)) / (a.choose b : ℝ)) := by
  by_cases heq : a - b = b - c
  · exact hypergeometric_neg_log_bound_boundary hc1 hcb hba heq
  · exact hypergeometric_neg_log_bound_interior hc1 hcb hba (by omega)

private lemma choose_neg_log_bound {a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a) :
    (a : ℝ) * Real.binEntropy ((b : ℝ) / a) - 1 / 3 - 2 * Real.log (a : ℝ) ≤
      -Real.log (1 / (a.choose b : ℝ)) := by
  have ha1 : 1 ≤ a := by omega
  have hab1 : 1 ≤ a - b := by omega
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hab_pos : (0 : ℝ) < (a - b : ℕ) := by exact_mod_cast hab1
  have hcast_ab : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := Nat.cast_sub hba.le
  rw [Real.log_div (one_ne_zero : (1 : ℝ) ≠ 0)
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hba.le).ne'),
    Real.log_one, zero_sub, neg_neg, real_choose_eq_factorial_div hba.le,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have hent : (a : ℝ) * Real.binEntropy ((b : ℝ) / a) =
      (a : ℝ) * Real.log a - (b : ℝ) * Real.log b -
        ((a - b : ℕ) : ℝ) * Real.log ((a - b : ℕ) : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h1mb : 1 - (b : ℝ) / a = ((a - b : ℕ) : ℝ) / a := by rw [hcast_ab]; field_simp [ha_pos.ne']
    rw [h1mb, Real.log_div hb_pos.ne' ha_pos.ne', Real.log_div hab_pos.ne' ha_pos.ne']
    field_simp [ha_pos.ne']; ring_nf; linear_combination Real.log a * hcast_ab
  have hpi : Real.log (2 * Real.pi * a) / 2 - Real.log (2 * Real.pi * b) / 2 -
      Real.log (2 * Real.pi * ((a - b : ℕ) : ℝ)) / 2 ≥ -2 * Real.log (a : ℝ) := by
    have hb_lt : (b : ℝ) < a := by exact_mod_cast hba
    have hab_lt : ((a - b : ℕ) : ℝ) < a := by linarith [hcast_ab]
    have hpoly : 2 * Real.pi * (b : ℝ) * ((a - b : ℕ) : ℝ) ≤ (a : ℝ) ^ 5 := by
      have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      have hpi8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
      have hprod : (b : ℝ) * ((a - b : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
      have h1 : 2 * Real.pi * ((b : ℝ) * ((a - b : ℕ) : ℝ)) ≤ 8 * (a : ℝ) ^ 2 :=
        mul_le_mul hpi8 hprod (by positivity) (by norm_num)
      have ha3 : (8 : ℝ) ≤ (a : ℝ) ^ 3 := by nlinarith [sq_nonneg (a : ℝ)]
      have h2 : 8 * (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 5 := by
        calc
          8 * (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 * (a : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right ha3 (sq_nonneg (a : ℝ))
          _ = (a : ℝ) ^ 5 := by ring
      linarith
    have hlog_poly := Real.log_le_log (by positivity) hpoly
    rw [Real.log_mul (by positivity : 2 * Real.pi * (b : ℝ) ≠ 0) hab_pos.ne',
      Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hb_pos.ne',
      Real.log_mul (by positivity : (2 : ℝ) ≠ 0) Real.pi_ne_zero,
      Real.log_pow] at hlog_poly
    rw [Real.log_mul (by positivity) ha_pos.ne', Real.log_mul (by positivity) hb_pos.ne',
      Real.log_mul (by positivity) hab_pos.ne',
      Real.log_mul (by positivity : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
    ring_nf at hlog_poly ⊢; linarith
  have hsa := stirling_log_gt ha1; have hsb := stirling_log_lt hb1
  have hsab := stirling_log_lt hab1
  have hlin : -(a : ℝ) + (b : ℝ) + ((a - b : ℕ) : ℝ) = 0 := by linarith [hcast_ab]
  have hzeta : 1 / (12 * (a : ℝ) + 1) - 1 / (12 * (b : ℝ)) -
      1 / (12 * ((a - b : ℕ) : ℝ)) > -1 / 3 := by
    have h1 := inv_twelve_le (by exact_mod_cast hb1 : (1 : ℝ) ≤ b)
    have h2 := inv_twelve_le (by exact_mod_cast hab1 : (1 : ℝ) ≤ (a - b : ℕ))
    linarith [(by positivity : 0 < 1 / (12 * (a : ℝ) + 1))]
  ring_nf at hent hpi hzeta hsa hsb hsab ⊢; linarith

/-! ### Recursive lexicographical overlay code construction (`cc:overlay`) -/

private lemma one_notMem_of_subset_Ico {K : Finset ℝ} (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1) :
    (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hK 1 h1).2

private lemma card_overlayExtendedLevels {K : Finset ℝ} (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1) :
    (overlayExtendedLevels K).card = K.card + 1 := by
  rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem (one_notMem_of_subset_Ico hK)]

private lemma blockSize_mul_le {K : Finset ℝ} (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (K.card + 1) * overlayBlockSize K n ≤ n := by
  rw [overlayBlockSize_def, card_overlayExtendedLevels hK]; exact Nat.mul_div_le n (K.card + 1)

/-- Remaining coordinate length `n_t = n - t * ℓ` at level index `t` (`cc:overlay`). -/
def overlayLevelLength (K : Finset ℝ) (n t : ℕ) : ℕ := n - t * overlayBlockSize K n

/-- Embed a subset `A ⊆ Finset.range m` into `I : Finset (Fin n)` (`I.card = m`) via the unique
order-preserving bijection `Finset.orderEmbOfFin`. -/
def overlayEmbedSubset {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m)
    (A : Finset ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin m ↦ j.1 ∈ A).image (I.orderEmbOfFin hI)

private lemma overlayEmbedSubset_subset {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m)
    (A : Finset ℕ) : overlayEmbedSubset I hI A ⊆ I := by
  intro i hi; dsimp only [overlayEmbedSubset] at hi
  rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact Finset.orderEmbOfFin_mem I hI j

private lemma overlayEmbedSubset_card {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m)
    {A : Finset ℕ} (hA : A ⊆ Finset.range m) : (overlayEmbedSubset I hI A).card = A.card := by
  rw [overlayEmbedSubset, Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]
  refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h)
    (fun x hx ↦
      ⟨⟨x, Finset.mem_range.mp (hA hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)

private lemma overlayEmbedSubset_inter {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m)
    (A B : Finset ℕ) :
    overlayEmbedSubset I hI (A ∩ B) = overlayEmbedSubset I hI A ∩ overlayEmbedSubset I hI B := by
  ext i
  simp only [overlayEmbedSubset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_inter]
  constructor
  · rintro ⟨j, ⟨hjA, hjB⟩, rfl⟩; exact ⟨⟨j, hjA, rfl⟩, ⟨j, hjB, rfl⟩⟩
  · rintro ⟨⟨j, hjA, rfl⟩, ⟨j', hjB, hj'⟩⟩
    cases (I.orderEmbOfFin hI).injective hj'; exact ⟨j, ⟨hjA, hjB⟩, rfl⟩

/-- Recursive state `(I_t, hI_t)` of remaining coordinates after assigning levels `< t`
(`cc:overlay`). -/
def overlayStepState (K : Finset ℝ) (n : ℕ) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) :
    ∀ t : ℕ, t ≤ K.card → {I : Finset (Fin n) // I.card = overlayLevelLength K n t}
  | 0, _ => ⟨Finset.univ, by simp [overlayLevelLength]⟩
  | t + 1, ht =>
    let st := overlayStepState K n S hS m t (Nat.le_of_succ_le ht)
    let tf : Fin K.card := ⟨t, Nat.lt_of_succ_le ht⟩
    let chosen := overlayEmbedSubset st.1 st.2 (S tf (m tf))
    ⟨st.1 \ chosen, by
      have hmem := Finset.mem_powersetCard.mp (hS tf (m tf))
      rw [Finset.card_sdiff_of_subset (overlayEmbedSubset_subset st.1 st.2 _), st.2,
        (overlayEmbedSubset_card st.1 st.2 hmem.1).trans hmem.2,
        overlayLevelLength, overlayLevelLength, Nat.succ_mul]
      omega⟩

/-- Coordinate subset assigned to level `t` for message tuple `m` (`cc:overlay`). -/
def overlayChosenCoords (K : Finset ℝ) (n : ℕ) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) (t : Fin K.card) : Finset (Fin n) :=
  let st := overlayStepState K n S hS m t.1 t.2.le
  overlayEmbedSubset st.1 st.2 (S t (m t))

private lemma overlayChosenCoords_subset_stepState (K : Finset ℝ) (n : ℕ) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) (t : Fin K.card) :
    overlayChosenCoords K n S hS m t ⊆ (overlayStepState K n S hS m t.1 t.2.le).1 :=
  overlayEmbedSubset_subset _ _ _

private lemma overlayStepState_subset_of_le (K : Finset ℝ) (n : ℕ) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ K.card) :
    (overlayStepState K n S hS m t ht).1 ⊆ (overlayStepState K n S hS m s (hst.trans ht)).1 := by
  induction t with
  | zero => have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst; subst hs0; exact Finset.Subset.rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact Finset.Subset.rfl
    · exact Finset.sdiff_subset.trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le ht))

private lemma overlayChosenCoords_disjoint (K : Finset ℝ) (n : ℕ) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) {s t : Fin K.card} (hst : s ≠ t) :
    Disjoint (overlayChosenCoords K n S hS m s) (overlayChosenCoords K n S hS m t) := by
  suffices hlt : ∀ {a b : Fin K.card}, a < b →
      Disjoint (overlayChosenCoords K n S hS m a) (overlayChosenCoords K n S hS m b) by
    rcases lt_trichotomy s t with h | rfl | h
    · exact hlt h
    · exact (hst rfl).elim
    · exact (hlt h).symm
  intro a b hab
  have hab' : a.1 + 1 ≤ b.1 := Nat.succ_le_of_lt hab
  rw [Finset.disjoint_left]
  intro i hia hib
  exact (Finset.mem_sdiff.mp (overlayStepState_subset_of_le K n S hS m hab' b.2.le
    (overlayChosenCoords_subset_stepState K n S hS m b hib))).2 hia

private lemma overlayStepState_eq_of_prefix (K : Finset ℝ) (n : ℕ) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    {m m' : ∀ t : Fin K.card, M t} {t : ℕ} (ht : t ≤ K.card)
    (hpref : ∀ s : Fin K.card, s.1 < t → m s = m' s) :
    overlayStepState K n S hS m t ht = overlayStepState K n S hS m' t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hset : (overlayStepState K n S hS m t (Nat.le_of_succ_le ht)).1 =
        (overlayStepState K n S hS m' t (Nat.le_of_succ_le ht)).1 :=
      congrArg Subtype.val (ih (Nat.le_of_succ_le ht) fun s hs ↦ hpref s (Nat.lt_succ_of_lt hs))
    have hmt : m ⟨t, Nat.lt_of_succ_le ht⟩ = m' ⟨t, Nat.lt_of_succ_le ht⟩ :=
      hpref ⟨t, Nat.lt_of_succ_le ht⟩ (Nat.lt_succ_self t)
    apply Subtype.ext; dsimp only [overlayStepState]; simp only [hset, hmt]

private lemma overlayChosenCoords_inter_card_of_prefix (K : Finset ℝ) (n : ℕ)
    {M : Fin K.card → Type*} (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    {m m' : ∀ t : Fin K.card, M t} (t : Fin K.card)
    (hpref : ∀ s : Fin K.card, s.1 < t.1 → m s = m' s) :
    (overlayChosenCoords K n S hS m t ∩ overlayChosenCoords K n S hS m' t).card =
      (S t (m t) ∩ S t (m' t)).card := by
  have hst := overlayStepState_eq_of_prefix K n S hS t.2.le hpref
  have hch_eq : overlayChosenCoords K n S hS m' t =
      overlayEmbedSubset (overlayStepState K n S hS m t.1 t.2.le).1
        (overlayStepState K n S hS m t.1 t.2.le).2 (S t (m' t)) := by
    simp only [overlayChosenCoords, hst]
  rw [overlayChosenCoords, hch_eq, ← overlayEmbedSubset_inter]
  exact overlayEmbedSubset_card _ _
    (Finset.inter_subset_left.trans (Finset.mem_powersetCard.mp (hS t (m t))).1)

private lemma overlayChosenCoords_eq_of_prefix (K : Finset ℝ) (n : ℕ)
    {M : Fin K.card → Type*} (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    {m m' : ∀ t : Fin K.card, M t} (t : Fin K.card)
    (hpref : ∀ s : Fin K.card, s.1 ≤ t.1 → m s = m' s) :
    overlayChosenCoords K n S hS m t = overlayChosenCoords K n S hS m' t := by
  have hst := overlayStepState_eq_of_prefix K n S hS t.2.le fun s hs ↦ hpref s (Nat.le_of_lt hs)
  have hmt : m t = m' t := hpref t le_rfl
  simp only [overlayChosenCoords, hst, hmt]

/-- Overlay code constructed via recursive lexicographical order-preserving coordinate
assignments (`cc:overlay`, `main.tex:1320-1364`). -/
def overlayCodeConstruction (K : Finset ℝ) (n : ℕ) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) (i : Fin n) : ℝ :=
  let hits := Finset.univ.filter fun t : Fin K.card ↦ i ∈ overlayChosenCoords K n S hS m t
  if h : hits.Nonempty then (K.orderEmbOfFin rfl) (hits.min' h) else 1

private lemma overlayCodeConstruction_eq_iff (K : Finset ℝ) (n : ℕ)
    (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) (i : Fin n) (t : Fin K.card) :
    overlayCodeConstruction K n S hS m i = (K.orderEmbOfFin rfl) t ↔
      i ∈ overlayChosenCoords K n S hS m t := by
  unfold overlayCodeConstruction; dsimp only
  split_ifs with h
  · have ht₀ := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    simp only [(K.orderEmbOfFin rfl).injective.eq_iff]
    refine ⟨fun heq ↦ heq ▸ ht₀, fun hi ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (overlayChosenCoords_disjoint K n S hS m hne) ht₀ hi
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact ⟨fun h1 ↦ (one_notMem_of_subset_Ico hK (h1 ▸ Finset.orderEmbOfFin_mem K rfl t)).elim,
      fun hi ↦ (h (Finset.mem_univ t) hi).elim⟩

/-- Every coordinate of `overlayCodeConstruction` lies in `K ∪ {1}`. -/
theorem overlayCodeConstruction_range_subset (K : Finset ℝ) (n : ℕ)
    {M : Fin K.card → Type*} (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) (i : Fin n) :
    overlayCodeConstruction K n S hS m i ∈ overlayExtendedLevels K := by
  rw [overlayExtendedLevels_def]; unfold overlayCodeConstruction; dsimp only
  split_ifs with h
  · exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem K rfl _)
  · exact Finset.mem_insert_self 1 K

/-- Each level `k ∈ K` appears exactly `overlayBlockSize K n` times in every codeword of
`overlayCodeConstruction`. -/
theorem overlayCodeConstruction_level_count (K : Finset ℝ) (n : ℕ)
    (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    (m : ∀ t : Fin K.card, M t) (k : ℝ) (hk : k ∈ K) :
    (Finset.univ.filter fun i : Fin n ↦ overlayCodeConstruction K n S hS m i = k).card =
      overlayBlockSize K n := by
  let t : Fin K.card := (K.orderIsoOfFin rfl).symm ⟨k, hk⟩
  have hkt : (K.orderEmbOfFin rfl) t = k :=
    congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ overlayCodeConstruction K n S hS m i = k) =
        overlayChosenCoords K n S hS m t := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hkt]
    exact overlayCodeConstruction_eq_iff K n hK S hS m i t
  rw [hfilt, overlayChosenCoords]
  have hmem := Finset.mem_powersetCard.mp (hS t (m t))
  exact (overlayEmbedSubset_card _ _ hmem.1).trans hmem.2

private theorem overlayCodeConstruction_pairwise_overlap (K : Finset ℝ) (n : ℕ)
    (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1) {M : Fin K.card → Type*}
    (S : ∀ t : Fin K.card, M t → Finset ℕ)
    (hS : ∀ t (mt : M t), S t mt ∈ (Finset.range (overlayLevelLength K n t)).powersetCard
      (overlayBlockSize K n))
    {γ : ℝ}
    (hpair : ∀ (t : Fin K.card) (a b : M t), a ≠ b →
      ((S t a ∩ S t b).card : ℝ) ≤ γ * (overlayBlockSize K n : ℝ))
    (m m' : ∀ t : Fin K.card, M t) (hmm' : m ≠ m') :
    ∃ k ∈ K,
      ((Finset.univ.filter fun i : Fin n ↦
        overlayCodeConstruction K n S hS m i = k ∧
        overlayCodeConstruction K n S hS m' i = k).card : ℝ) ≤
        γ * (overlayBlockSize K n : ℝ) ∧
      ∀ j ∈ K, j < k →
        (Finset.univ.filter fun i : Fin n ↦
          overlayCodeConstruction K n S hS m i = k ∧
          overlayCodeConstruction K n S hS m' i = j).card = 0 := by
  classical
  let diffs := Finset.univ.filter fun s : Fin K.card ↦ m s ≠ m' s
  have hdiffs_ne : diffs.Nonempty := by
    rcases Function.ne_iff.mp hmm' with ⟨s, hs⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let t : Fin K.card := diffs.min' hdiffs_ne
  have ht_spec : m t ≠ m' t := (Finset.mem_filter.mp (Finset.min'_mem diffs hdiffs_ne)).2
  have hpref : ∀ s : Fin K.card, s.1 < t.1 → m s = m' s := by
    intro s hs; by_contra hne
    exact not_lt_of_ge (Finset.min'_le diffs s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)) hs
  refine ⟨(K.orderEmbOfFin rfl) t, Finset.orderEmbOfFin_mem K rfl t, ?_, ?_⟩
  · have hfilt :
        (Finset.univ.filter fun i : Fin n ↦
          overlayCodeConstruction K n S hS m i = (K.orderEmbOfFin rfl) t ∧
          overlayCodeConstruction K n S hS m' i = (K.orderEmbOfFin rfl) t) =
          overlayChosenCoords K n S hS m t ∩ overlayChosenCoords K n S hS m' t := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        overlayCodeConstruction_eq_iff K n hK S hS]
    rw [hfilt, overlayChosenCoords_inter_card_of_prefix K n S hS t hpref]
    exact hpair t (m t) (m' t) ht_spec
  · intro j hj hjk
    let s : Fin K.card := (K.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hjs : (K.orderEmbOfFin rfl) s = j :=
      congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    have hst_lt : s < t := by rw [← (K.orderEmbOfFin rfl).lt_iff_lt, hjs]; exact hjk
    have hch_eq : overlayChosenCoords K n S hS m' s = overlayChosenCoords K n S hS m s :=
      (overlayChosenCoords_eq_of_prefix K n S hS s
        fun u hu ↦ hpref u (lt_of_le_of_lt hu hst_lt)).symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨him, him'⟩
    rw [overlayCodeConstruction_eq_iff K n hK S hS] at him
    rw [← hjs, overlayCodeConstruction_eq_iff K n hK S hS, hch_eq] at him'
    exact Finset.disjoint_left.mp (overlayChosenCoords_disjoint K n S hS m hst_lt.ne) him' him

/-! ### Concrete `n = 9`, `K = {0, 1/2}`, `|M| = 12` overlay code (`app:ex`) -/

private def exampleSubsets0 : Fin 4 → Finset ℕ
  | 0 => {1, 6, 7} | 1 => {0, 1, 5} | 2 => {1, 5, 8} | 3 => {0, 4, 8}

private def exampleSubsetsHalf : Fin 3 → Finset ℕ
  | 0 => {1, 3, 4} | 1 => {2, 3, 5} | 2 => {0, 2, 4}

private lemma card_exampleLevels : ({(0 : ℝ), 1 / 2} : Finset ℝ).card = 2 := by
  rw [Finset.card_pair (by norm_num)]

private def exampleMessageType : Fin ({(0 : ℝ), 1 / 2} : Finset ℝ).card → Type
  | ⟨0, _⟩ => Fin 4 | ⟨1, _⟩ => Fin 3 | ⟨_ + 2, h⟩ => absurd h (by rw [card_exampleLevels]; omega)

private def exampleSubsets :
    ∀ t : Fin ({(0 : ℝ), 1 / 2} : Finset ℝ).card, exampleMessageType t → Finset ℕ
  | ⟨0, _⟩, a => exampleSubsets0 a
  | ⟨1, _⟩, b => exampleSubsetsHalf b
  | ⟨_ + 2, h⟩, _ => absurd h (by rw [card_exampleLevels]; omega)

private lemma example_hK : ∀ k ∈ ({(0 : ℝ), 1 / 2} : Finset ℝ), k ∈ Set.Ico (0 : ℝ) 1 := by
  intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl <;> constructor <;> norm_num

private lemma example_blockSize : overlayBlockSize {(0 : ℝ), 1 / 2} 9 = 3 := by
  rw [overlayBlockSize_def, card_overlayExtendedLevels example_hK, card_exampleLevels]

private lemma example_hS :
    ∀ (t : Fin ({(0 : ℝ), 1 / 2} : Finset ℝ).card) (mt : exampleMessageType t),
      exampleSubsets t mt ∈
        (Finset.range (overlayLevelLength {(0 : ℝ), 1 / 2} 9 t.1)).powersetCard
          (overlayBlockSize {(0 : ℝ), 1 / 2} 9) := by
  intro ⟨t, ht⟩ mt; rw [overlayLevelLength, example_blockSize]
  rcases t with _ | _ | t
  · dsimp only [exampleMessageType] at mt
    change exampleSubsets0 mt ∈ (Finset.range 9).powersetCard 3; fin_cases mt <;> decide
  · dsimp only [exampleMessageType] at mt
    change exampleSubsetsHalf mt ∈ (Finset.range 6).powersetCard 3; fin_cases mt <;> decide
  · rw [card_exampleLevels] at ht; omega

/-- Concrete `n = 9`, `K = {0, 1/2}`, `|M| = 12` overlay code from Appendix B.1 (`app:ex`,
`main.tex:1371-1420`). -/
def exampleOverlayCode (m : Fin 4 × Fin 3) (i : Fin 9) : ℝ :=
  overlayCodeConstruction {(0 : ℝ), 1 / 2} 9 exampleSubsets example_hS
    (fun t ↦ match t with
      | ⟨0, _⟩ => m.1 | ⟨1, _⟩ => m.2
      | ⟨_ + 2, h⟩ => absurd h (by rw [card_exampleLevels]; omega)) i

/-- Verification that `exampleOverlayCode` is a `(log 12 / 9, {0, 1/2}, 2/3)`-overlay code
(`app:ex`). -/
theorem exampleOverlayCode_isOverlayCode :
    IsOverlayCode (Real.log 12 / 9) {(0 : ℝ), 1 / 2} (2 / 3) exampleOverlayCode where
  subset_Ico := example_hK
  pos_rate := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  half_lt_gamma := by norm_num
  gamma_lt_one := by norm_num
  range_subset m i :=
    overlayCodeConstruction_range_subset {(0 : ℝ), 1 / 2} 9 exampleSubsets example_hS _ i
  rate_ge := by
    have hcard : Fintype.card (Fin 4 × Fin 3) = 12 := by decide
    rw [hcard]; norm_num
  level_count m k hk :=
    overlayCodeConstruction_level_count {(0 : ℝ), 1 / 2} 9 example_hK exampleSubsets
      example_hS _ k hk
  pairwise_overlap m m' hmm' := by
    let lift : Fin 4 × Fin 3 → ∀ t : Fin ({(0 : ℝ), 1 / 2} : Finset ℝ).card, exampleMessageType t :=
      fun p t ↦ match t with
        | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
        | ⟨_ + 2, h⟩ => absurd h (by rw [card_exampleLevels]; omega)
    have hlift_ne : lift m ≠ lift m' := by
      intro heq; apply hmm'
      exact Prod.ext (congrFun heq ⟨0, by rw [card_exampleLevels]; omega⟩)
        (congrFun heq ⟨1, by rw [card_exampleLevels]; omega⟩)
    refine overlayCodeConstruction_pairwise_overlap {(0 : ℝ), 1 / 2} 9 example_hK exampleSubsets
      example_hS (fun ⟨t, ht⟩ a b hab ↦ ?_) (lift m) (lift m') hlift_ne
    rw [example_blockSize]
    have hle2 : (exampleSubsets ⟨t, ht⟩ a ∩ exampleSubsets ⟨t, ht⟩ b).card ≤ 2 := by
      rcases t with _ | _ | t
      · dsimp only [exampleMessageType] at a b
        change (exampleSubsets0 a ∩ exampleSubsets0 b).card ≤ 2
        have hab' : a ≠ b := hab
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab' | decide
      · dsimp only [exampleMessageType] at a b
        change (exampleSubsetsHalf a ∩ exampleSubsetsHalf b).card ≤ 2
        have hab' : a ≠ b := hab
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab' | decide
      · rw [card_exampleLevels] at ht; omega
    have hcast : ((exampleSubsets ⟨t, ht⟩ a ∩ exampleSubsets ⟨t, ht⟩ b).card : ℝ) ≤ 2 := by
      exact_mod_cast hle2
    linarith

/-! ### Finite-blocklength existence of overlay codes (`thm:codevid19`) -/

private lemma card_filter_lt_orderEmbOfFin (K : Finset ℝ) (t : Fin K.card) :
    (K.filter (· < (K.orderEmbOfFin rfl) t)).card = t.1 := by
  have heq : K.filter (· < (K.orderEmbOfFin rfl) t) =
      (Finset.univ.filter (· < t)).image (K.orderEmbOfFin rfl) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxK, hxt⟩
      let s : Fin K.card := (K.orderIsoOfFin rfl).symm ⟨x, hxK⟩
      have hxs : (K.orderEmbOfFin rfl) s = x :=
        congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxK⟩)
      refine ⟨s, ?_, hxs⟩
      rw [← (K.orderEmbOfFin rfl).lt_iff_lt, hxs]; exact hxt
    · rintro ⟨s, hst, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem K rfl s, (K.orderEmbOfFin rfl).lt_iff_lt.mpr hst⟩
  rw [heq, Finset.card_image_of_injective _ (K.orderEmbOfFin rfl).injective]
  have hfilt_eq : Finset.univ.filter (· < t) = Finset.Iio t := by ext s; simp
  rw [hfilt_eq, Fin.card_Iio]

private lemma sum_over_levels_eq (K : Finset ℝ) (n : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ K, g (n - overlayBlockSize K n * (K.filter (· < k)).card)) =
      ∑ t : Fin K.card, g (overlayLevelLength K n t.1) := by
  symm
  refine Finset.sum_bij (s := Finset.univ) (t := K)
    (fun t _ ↦ (K.orderEmbOfFin rfl) t) (fun t _ ↦ Finset.orderEmbOfFin_mem K rfl t)
    (fun t₁ _ t₂ _ h ↦ (K.orderEmbOfFin rfl).injective h)
    (fun k hk ↦ ⟨(K.orderIsoOfFin rfl).symm ⟨k, hk⟩, Finset.mem_univ _,
      congrArg Subtype.val ((K.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)⟩)
    fun t _ ↦ ?_
  dsimp only [overlayLevelLength]; rw [card_filter_lt_orderEmbOfFin K t, Nat.mul_comm]

private lemma hypergeometric_fiber_card_le {n_t ℓ i : ℕ} {B : Finset ℕ}
    (hB_sub : B ⊆ Finset.range n_t) (hB_card : B.card = ℓ) (_hi : i ≤ ℓ) :
    (((Finset.range n_t).powersetCard ℓ).filter fun A ↦ (A ∩ B).card = i).card ≤
      ℓ.choose i * (n_t - ℓ).choose (ℓ - i) := by
  let dom := B.powersetCard i ×ˢ (Finset.range n_t \ B).powersetCard (ℓ - i)
  have hsub : (((Finset.range n_t).powersetCard ℓ).filter fun A ↦ (A ∩ B).card = i) ⊆
      dom.image fun p ↦ p.1 ∪ p.2 := by
    intro A hA; rw [Finset.mem_filter, Finset.mem_powersetCard] at hA; rw [Finset.mem_image]
    refine ⟨(A ∩ B, A \ B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_powersetCard]; exact ⟨Finset.inter_subset_right, hA.2⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hA.1.1 (Finset.Subset.rfl), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_comm B A, hA.1.2, hA.2]
    · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  calc
    _ ≤ (dom.image fun p ↦ p.1 ∪ p.2).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = ℓ.choose i * (n_t - ℓ).choose (ℓ - i) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset hB_sub, Finset.card_range, hB_card]

private lemma bad_ball_card_le {n_t ℓ : ℕ} {γ : ℝ}
    (hℓ1 : 1 ≤ ℓ) (hn_ge : 2 * ℓ ≤ n_t) (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1)
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.range n_t) (hB_card : B.card = ℓ) :
    ((((Finset.range n_t).powersetCard ℓ).filter fun A ↦
      γ * (ℓ : ℝ) < ((A ∩ B).card : ℝ)).card : ℝ) ≤
      (((Finset.range n_t).powersetCard ℓ).card : ℝ) *
        Real.exp (-(n_t : ℝ) *
          (binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 1 / (3 * (n_t : ℝ)) -
            2 / (n_t : ℝ) * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ)))) := by
  have hn1 : 1 ≤ n_t := by omega
  have hn_pos : (0 : ℝ) < n_t := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hℓ_lt_n : ℓ < n_t := by omega
  have hchoose_pos : (0 : ℝ) < (n_t.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓ_lt_n.le)
  let E_n : ℝ := binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 1 / (3 * (n_t : ℝ)) -
    2 / (n_t : ℝ) * Real.log (n_t : ℝ)
  let E : ℝ := binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 1 / (3 * (n_t : ℝ)) -
    2 / (n_t : ℝ) * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ))
  have hcover :
      (((Finset.range n_t).powersetCard ℓ).filter fun A ↦ γ * (ℓ : ℝ) < ((A ∩ B).card : ℝ)) ⊆
        (Finset.Icc 1 ℓ).biUnion fun i ↦
          ((Finset.range n_t).powersetCard ℓ).filter fun A ↦
            γ * (ℓ : ℝ) < (i : ℝ) ∧ (A ∩ B).card = i := by
    intro A hA; rw [Finset.mem_filter, Finset.mem_powersetCard] at hA; rw [Finset.mem_biUnion]
    have hle_ℓ : (A ∩ B).card ≤ ℓ :=
      (Finset.card_le_card Finset.inter_subset_right).trans hB_card.le
    have hpos_i : 1 ≤ (A ∩ B).card := by
      by_contra h0
      have h0' : ((A ∩ B).card : ℝ) = 0 := by exact_mod_cast (show (A ∩ B).card = 0 by omega)
      nlinarith [hA.2]
    exact ⟨(A ∩ B).card, Finset.mem_Icc.mpr ⟨hpos_i, hle_ℓ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hA.1, hA.2, rfl⟩⟩
  have hterm_bound : ∀ i ∈ Finset.Icc 1 ℓ,
      ((((Finset.range n_t).powersetCard ℓ).filter fun A ↦
        γ * (ℓ : ℝ) < (i : ℝ) ∧ (A ∩ B).card = i).card : ℝ) ≤
        (n_t.choose ℓ : ℝ) * Real.exp (-(n_t : ℝ) * E_n) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    by_cases hγi : γ * (ℓ : ℝ) < (i : ℝ)
    · have hfilt_eq : (((Finset.range n_t).powersetCard ℓ).filter fun A ↦
          γ * (ℓ : ℝ) < (i : ℝ) ∧ (A ∩ B).card = i) =
          (((Finset.range n_t).powersetCard ℓ).filter fun A ↦ (A ∩ B).card = i) := by
        ext A; simp [hγi]
      rw [hfilt_eq]
      have hfib : ((((Finset.range n_t).powersetCard ℓ).filter fun A ↦
          (A ∩ B).card = i).card : ℝ) ≤ (ℓ.choose i : ℝ) * ((n_t - ℓ).choose (ℓ - i) : ℝ) := by
        exact_mod_cast hypergeometric_fiber_card_le hB_sub hB_card hi.2
      rw [← div_le_iff₀' hchoose_pos]
      have hexp_bound : ((ℓ.choose i : ℝ) * ((n_t - ℓ).choose (ℓ - i) : ℝ)) / (n_t.choose ℓ : ℝ) ≤
          Real.exp (-(n_t : ℝ) * E_n) := by
        have hpos_lhs :
            0 < ((ℓ.choose i : ℝ) * ((n_t - ℓ).choose (ℓ - i) : ℝ)) / (n_t.choose ℓ : ℝ) :=
          div_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi.2))
            (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) hchoose_pos
        rw [← Real.log_le_iff_le_exp hpos_lhs, neg_mul, le_neg]
        have halg : (n_t : ℝ) * E_n =
            (n_t : ℝ) * binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 1 / 3 - 2 * Real.log (n_t : ℝ) := by
          dsimp only [E_n]; field_simp [hn_pos.ne']
        rw [halg]
        rcases eq_or_lt_of_le hi.2 with hil | hilt
        · rw [hil]
          simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
          have hmi_le : binaryMutualInfo γ ((ℓ : ℝ) / n_t) ≤ Real.binEntropy ((ℓ : ℝ) / n_t) := by
            have hℓn1 : (ℓ : ℝ) / n_t < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hℓ_lt_n)
            have h2ℓn : 2 * (ℓ : ℝ) ≤ n_t := by exact_mod_cast hn_ge
            have hdiv : (ℓ : ℝ) / n_t ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
            have hab : (ℓ : ℝ) / n_t * (1 - γ) < 1 - (ℓ : ℝ) / n_t := by nlinarith
            rw [binaryMutualInfo_eq_entropy (by linarith) hγ2 (div_pos hℓ_pos hn_pos) hℓn1 hab]
            have hp1 : (ℓ : ℝ) / n_t * (1 - γ) / (1 - (ℓ : ℝ) / n_t) ≤ 1 :=
              (div_le_one (sub_pos.mpr hℓn1)).mpr hab.le
            have hH1 := Real.binEntropy_nonneg (by linarith : (0 : ℝ) ≤ γ) hγ2.le
            have hH2 := Real.binEntropy_nonneg (by positivity) hp1
            nlinarith [div_pos hℓ_pos hn_pos, sub_pos.mpr hℓn1]
          have hch := choose_neg_log_bound hℓ1 hℓ_lt_n; nlinarith
        · have hmono : binaryMutualInfo γ ((ℓ : ℝ) / n_t) ≤
              binaryMutualInfo ((i : ℝ) / ℓ) ((ℓ : ℝ) / n_t) := by
            have h2ℓn : 2 * (ℓ : ℝ) ≤ n_t := by exact_mod_cast hn_ge
            have hdiv : (ℓ : ℝ) / n_t ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
            exact binaryMutualInfo_mono_left (div_pos hℓ_pos hn_pos) (hdiv.trans hγ1.le)
              ((le_div_iff₀ hℓ_pos).mpr hγi.le)
              ((div_lt_one hℓ_pos).mpr (by exact_mod_cast hilt))
          have hhyp := hypergeometric_neg_log_bound hi.1 (by omega : ℓ - (n_t - ℓ) ≤ i) hilt hℓ_lt_n
          nlinarith
      exact (div_le_div_of_nonneg_right hfib hchoose_pos.le).trans hexp_bound
    · have hemp : (((Finset.range n_t).powersetCard ℓ).filter fun A ↦
          γ * (ℓ : ℝ) < (i : ℝ) ∧ (A ∩ B).card = i) = ∅ := by ext A; simp [hγi]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hsum_le :
      ((((Finset.range n_t).powersetCard ℓ).filter fun A ↦
        γ * (ℓ : ℝ) < ((A ∩ B).card : ℝ)).card : ℝ) ≤
        (ℓ : ℝ) * ((n_t.choose ℓ : ℝ) * Real.exp (-(n_t : ℝ) * E_n)) := by
    have hcast_le :
        ((((Finset.range n_t).powersetCard ℓ).filter fun A ↦
          γ * (ℓ : ℝ) < ((A ∩ B).card : ℝ)).card : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 ℓ, ((((Finset.range n_t).powersetCard ℓ).filter fun A ↦
            γ * (ℓ : ℝ) < (i : ℝ) ∧ (A ∩ B).card = i).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    refine hcast_le.trans ((Finset.sum_le_sum hterm_bound).trans_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hℓ_exp : (ℓ : ℝ) * Real.exp (-(n_t : ℝ) * E_n) = Real.exp (-(n_t : ℝ) * E) := by
    have hlog_sq : 2 * Real.log (Real.sqrt (ℓ : ℝ)) = Real.log (ℓ : ℝ) := by
      rw [← Real.sq_sqrt hℓ_pos.le, Real.log_pow]; norm_num
    have hexp_eq : -(n_t : ℝ) * E = Real.log (ℓ : ℝ) + -(n_t : ℝ) * E_n := by
      dsimp only [E, E_n]; rw [Real.log_mul hn_pos.ne' (Real.sqrt_pos.mpr hℓ_pos).ne', ← hlog_sq]
      field_simp [hn_pos.ne']; ring
    rw [hexp_eq, Real.exp_add, Real.exp_log hℓ_pos]
  rw [Finset.card_powersetCard, Finset.card_range]
  calc
    _ ≤ (n_t.choose ℓ : ℝ) * ((ℓ : ℝ) * Real.exp (-(n_t : ℝ) * E_n)) := by linarith
    _ = (n_t.choose ℓ : ℝ) * Real.exp (-(n_t : ℝ) * E) := by rw [hℓ_exp]

private lemma exists_low_overlap_family {n_t ℓ m_t : ℕ} {γ : ℝ}
    (hℓ1 : 1 ≤ ℓ) (hn_ge : 2 * ℓ ≤ n_t) (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1)
    (hm_le : (m_t : ℝ) ≤ Real.exp ((n_t : ℝ) *
      (binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 1 / (3 * (n_t : ℝ)) -
        2 / (n_t : ℝ) * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ))))) :
    ∃ S : Fin m_t → Finset ℕ,
      (∀ a : Fin m_t, S a ∈ (Finset.range n_t).powersetCard ℓ) ∧
      (∀ a b : Fin m_t, a ≠ b → ((S a ∩ S b).card : ℝ) ≤ γ * (ℓ : ℝ)) := by
  let Ω := (Finset.range n_t).powersetCard ℓ
  have hΩ_card : Ω.card = n_t.choose ℓ := by rw [Finset.card_powersetCard, Finset.card_range]
  have hΩ_pos : 0 < Ω.card := by rw [hΩ_card]; exact Nat.choose_pos (by omega)
  let badBall : Finset ℕ → Finset (Finset ℕ) := fun B ↦
    Ω.filter fun A ↦ γ * (ℓ : ℝ) < ((A ∩ B).card : ℝ)
  have hstep : ∀ k ≤ m_t, ∃ f : Fin k → Finset ℕ,
      (∀ a : Fin k, f a ∈ Ω) ∧
      (∀ a b : Fin k, a ≠ b → ((f a ∩ f b).card : ℝ) ≤ γ * (ℓ : ℝ)) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨f, hfΩ, hfpair⟩
      let badUnion := (Finset.univ : Finset (Fin k)).biUnion fun a ↦ badBall (f a)
      have hlt_card : badUnion.card < Ω.card := by
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · simp [badUnion, hΩ_pos]
        · set E : ℝ := binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 1 / (3 * (n_t : ℝ)) -
            2 / (n_t : ℝ) * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ))
          have hbad_le : ∀ a : Fin k,
              ((badBall (f a)).card : ℝ) ≤ (Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E) := by
            intro a; have ha_mem := Finset.mem_powersetCard.mp (hfΩ a)
            exact bad_ball_card_le hℓ1 hn_ge hγ1 hγ2 ha_mem.1 ha_mem.2
          have hunion_le :
              (badUnion.card : ℝ) ≤ (k : ℝ) * ((Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E)) := by
            have hcast : (badUnion.card : ℝ) ≤ ∑ a : Fin k, ((badBall (f a)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
                (t := fun a ↦ badBall (f a))
            calc
              _ ≤ ∑ a : Fin k, ((badBall (f a)).card : ℝ) := hcast
              _ ≤ ∑ _a : Fin k, ((Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E)) :=
                  Finset.sum_le_sum fun a _ ↦ hbad_le a
              _ = (k : ℝ) * ((Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E)) := by simp
          have hk_lt_m : (k : ℝ) < (m_t : ℝ) := by exact_mod_cast hk
          have hΩR_pos : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ_pos
          have hexp_pos : 0 < (Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E) := by positivity
          have hprod_lt : (badUnion.card : ℝ) < Ω.card := by
            calc
              _ ≤ (k : ℝ) * ((Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E)) := hunion_le
              _ < (m_t : ℝ) * ((Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E)) :=
                  mul_lt_mul_of_pos_right hk_lt_m hexp_pos
              _ ≤ Real.exp ((n_t : ℝ) * E) * ((Ω.card : ℝ) * Real.exp (-(n_t : ℝ) * E)) :=
                  mul_le_mul_of_nonneg_right hm_le hexp_pos.le
              _ = (Ω.card : ℝ) * Real.exp ((n_t : ℝ) * E + -(n_t : ℝ) * E) := by
                  rw [Real.exp_add]; ring
              _ = Ω.card := by ring_nf; simp
          exact_mod_cast hprod_lt
      have hbad_sub : badUnion ⊆ Ω := Finset.biUnion_subset.mpr fun a _ ↦ Finset.filter_subset _ _
      have hdiff_ne : (Ω \ badUnion).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hbad_sub]; omega
      have hB_mem := Finset.mem_sdiff.mp hdiff_ne.choose_spec
      refine ⟨Fin.snoc f hdiff_ne.choose, Fin.lastCases (by simpa using hB_mem.1)
        (fun j ↦ by simpa using hfΩ j), ?_⟩
      have hno : ∀ j : Fin k, ((hdiff_ne.choose ∩ f j).card : ℝ) ≤ γ * (ℓ : ℝ) := fun j ↦ by
        by_contra hgt; push Not at hgt
        exact hB_mem.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_filter.mpr ⟨hB_mem.1, hgt⟩⟩)
      intro a; refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases (fun hab ↦ (hab rfl).elim) (fun j _ ↦ by simpa using hno j)
      · intro i; refine Fin.lastCases (fun _ ↦ by simpa [Finset.inter_comm] using hno i)
          (fun j hab ↦ by simpa using hfpair i j fun hij ↦ hab (congrArg Fin.castSucc hij))
  exact hstep m_t le_rfl

private lemma floor_exp_log_ge {x : ℝ} :
    max 0 (x - 1) ≤ Real.log ((Nat.floor (Real.exp (max 0 x)) : ℕ) : ℝ) := by
  by_cases hx1 : x ≤ 1
  · rw [max_eq_left (by linarith : x - 1 ≤ 0)]
    exact Real.log_nonneg (by exact_mod_cast (Nat.le_floor (by simp [le_max_left 0 x]) : 1 ≤ _))
  · push Not at hx1; have hx0 : 0 ≤ x := by linarith
    rw [max_eq_right hx0, max_eq_right (by linarith : 0 ≤ x - 1)]
    have hexp_ge : Real.exp (x - 1) ≤ Real.exp x - 1 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpos : 0 < Real.exp (x - 1) := Real.exp_pos _
      calc
        Real.exp (x - 1) ≤ Real.exp (x - 1) * (Real.exp 1 - 1) := by nlinarith
        _ = Real.exp (x - 1 + 1) - Real.exp (x - 1) := by rw [Real.exp_add]; ring
        _ = Real.exp x - Real.exp (x - 1) := by ring_nf
        _ ≤ Real.exp x - 1 := by linarith [Real.one_le_exp (by linarith : 0 ≤ x - 1)]
    have hlog := Real.log_le_log (Real.exp_pos _)
      (lt_of_le_of_lt hexp_ge (Nat.sub_one_lt_floor (Real.exp x))).le
    rwa [Real.log_exp] at hlog

/-- Existence of `(r, K, γ)`-overlay codes (`thm:codevid19`, `main.tex:638-642`). -/
theorem exists_overlayCode {r : ℝ} {K : Finset ℝ} {γ : ℝ} {n : ℕ}
    (hr : 0 < r) (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1)
    (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1)
    (h_rate : r ≤ (∑ k ∈ K,
      let n_k := n - overlayBlockSize K n * (K.filter (· < k)).card
      (n_k : ℝ) * max 0 (binaryMutualInfo γ ((overlayBlockSize K n : ℝ) / n_k) -
        4 / (3 * (n_k : ℝ)) -
        2 / (n_k : ℝ) * Real.log ((n_k : ℝ) * Real.sqrt (overlayBlockSize K n)))) / (n : ℝ)) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (f : M → Fin n → ℝ),
      IsOverlayCode r K γ f := by
  let ℓ := overlayBlockSize K n
  let termA : ℕ → ℝ := fun m ↦
    (m : ℝ) * max 0 (binaryMutualInfo γ ((ℓ : ℝ) / m) - 4 / (3 * (m : ℝ)) -
      2 / (m : ℝ) * Real.log ((m : ℝ) * Real.sqrt (ℓ : ℝ)))
  have hn_pos_nat : 1 ≤ n := by
    by_contra hn0; have hn0' : n = 0 := by omega
    subst hn0'; simp at h_rate; linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hℓ_pos_nat : 1 ≤ ℓ := by
    by_contra hℓ0; have hℓ0' : ℓ = 0 := by omega
    have hsum0 : (∑ k ∈ K, termA (n - ℓ * (K.filter (· < k)).card)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp only [termA]; rw [hℓ0']
      have h0 : binaryMutualInfo γ 0 = 0 := by
        rw [binaryMutualInfo_def, zero_mul, zero_add, sub_zero, zero_mul, zero_div,
          InformationTheory.binaryKLDiv_self, mul_zero]
      have hlog0 : Real.log ((n : ℝ) * Real.sqrt 0) = 0 := by simp
      simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, zero_div, h0, hlog0, mul_zero,
        sub_zero, zero_sub]
      rw [max_eq_left (neg_nonpos.mpr (by positivity)), mul_zero]
    change r ≤ (∑ k ∈ K, termA (n - ℓ * (K.filter (· < k)).card)) / (n : ℝ) at h_rate
    rw [hsum0, zero_div] at h_rate; linarith
  let termB : Fin K.card → ℝ := fun t ↦
    let n_t := overlayLevelLength K n t.1
    binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 1 / (3 * (n_t : ℝ)) -
      2 / (n_t : ℝ) * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ))
  let m_size : Fin K.card → ℕ := fun t ↦
    Nat.floor (Real.exp (max 0 ((overlayLevelLength K n t.1 : ℝ) * termB t)))
  have hn_ge_2ℓ : ∀ t : Fin K.card, 2 * ℓ ≤ overlayLevelLength K n t.1 := by
    intro t; have hmul := blockSize_mul_le hK n; dsimp only [overlayLevelLength, ℓ]
    have h1 : (t.1 + 1) * overlayBlockSize K n ≤ K.card * overlayBlockSize K n :=
      Nat.mul_le_mul_right _ t.2
    rw [Nat.add_mul, Nat.one_mul] at hmul h1; omega
  have hfam : ∀ t : Fin K.card, ∃ S_t : Fin (m_size t) → Finset ℕ,
      (∀ a : Fin (m_size t), S_t a ∈ (Finset.range (overlayLevelLength K n t.1)).powersetCard ℓ) ∧
      (∀ a b : Fin (m_size t), a ≠ b → ((S_t a ∩ S_t b).card : ℝ) ≤ γ * (ℓ : ℝ)) := by
    intro t
    by_cases hm1 : m_size t ≤ 1
    · have hnonempty : ((Finset.range (overlayLevelLength K n t.1)).powersetCard ℓ).Nonempty :=
        Finset.powersetCard_nonempty.mpr (by rw [Finset.card_range]; linarith [hn_ge_2ℓ t])
      refine ⟨fun _ ↦ hnonempty.choose, fun _ ↦ hnonempty.choose_spec, fun a b hab ↦ ?_⟩
      exfalso; apply hab; ext; omega
    · push Not at hm1
      have hterm_pos : 0 < (overlayLevelLength K n t.1 : ℝ) * termB t := by
        by_contra hle; push Not at hle
        have hfl1 : m_size t ≤ 1 := by
          dsimp only [m_size]; rw [max_eq_left hle, Real.exp_zero, Nat.floor_one]
        omega
      have hm_le : (m_size t : ℝ) ≤ Real.exp ((overlayLevelLength K n t.1 : ℝ) * termB t) := by
        have h1 : (m_size t : ℝ) ≤
            Real.exp (max 0 ((overlayLevelLength K n t.1 : ℝ) * termB t)) :=
          Nat.floor_le (Real.exp_nonneg _)
        rwa [max_eq_right hterm_pos.le] at h1
      exact exists_low_overlap_family hℓ_pos_nat (hn_ge_2ℓ t) hγ1 hγ2 hm_le
  choose S hS_mem hS_pair using hfam
  let M := ∀ t : Fin K.card, Fin (m_size t)
  refine ⟨M, inferInstance, inferInstance, overlayCodeConstruction K n S hS_mem,
    { subset_Ico := hK, pos_rate := hr, half_lt_gamma := hγ1, gamma_lt_one := hγ2,
      range_subset := overlayCodeConstruction_range_subset K n S hS_mem, rate_ge := ?_,
      level_count := overlayCodeConstruction_level_count K n hK S hS_mem,
      pairwise_overlap := overlayCodeConstruction_pairwise_overlap K n hK S hS_mem hS_pair }⟩
  rw [le_div_iff₀ hn_pos]
  have hm_pos : ∀ t : Fin K.card, 0 < m_size t := fun t ↦ Nat.floor_pos.mpr (by simp)
  have hcard_M : (Fintype.card M : ℝ) = ∏ t : Fin K.card, (m_size t : ℝ) := by
    dsimp only [M]; rw [Fintype.card_pi]; simp only [Fintype.card_fin]; push_cast; rfl
  rw [hcard_M, Real.log_prod fun t _ ↦ Nat.cast_ne_zero.mpr (hm_pos t).ne']
  change r ≤
    (∑ k ∈ K, termA (n - overlayBlockSize K n * (K.filter (· < k)).card)) / (n : ℝ) at h_rate
  rw [le_div_iff₀ hn_pos, sum_over_levels_eq] at h_rate
  refine h_rate.trans (Finset.sum_le_sum fun t _ ↦ ?_)
  have hnt_pos : (0 : ℝ) < overlayLevelLength K n t.1 := by
    have h2 : 2 ≤ overlayLevelLength K n t.1 := by linarith [hn_ge_2ℓ t]
    exact_mod_cast (show 1 ≤ overlayLevelLength K n t.1 by omega)
  have hmul_max : termA (overlayLevelLength K n t.1) =
      max 0 ((overlayLevelLength K n t.1 : ℝ) * termB t - 1) := by
    dsimp only [termA, termB]; rw [mul_max_of_nonneg _ _ hnt_pos.le, mul_zero]
    congr 1; field_simp [hnt_pos.ne']; ring
  rw [hmul_max]; exact floor_exp_log_ge

/-! ### Asymptotic existence of overlay codes
(`cor:wedontwantthemtogetofftheshipbecausethatmaydoubleournumbers`) -/

private lemma log_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    have h1 : Real.log (Real.sqrt (n : ℝ) ^ 2) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_pow]; norm_num
    rw [← h1, Real.sq_sqrt hn_pos.le]
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos); linarith

private lemma prod_sub_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.range m, (m + 1 - j) = (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have hstep : ∀ x ∈ Finset.range m, m + 1 + 1 - (x + 1) = m + 1 - x := fun x _ ↦ by omega
    rw [Finset.prod_congr rfl hstep, ih, Nat.sub_zero]
    have hfac : (m + 1 + 1).factorial = (m + 1) * m.factorial * (m + 1 + 1) := by
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    exact hfac.symm

/-- Asymptotic existence of `(r, K, γ)`-overlay codes for sufficiently large block length `n`
(`cor:wedontwantthemtogetofftheshipbecausethatmaydoubleournumbers`, `main.tex:644-649`). -/
theorem exists_overlayCode_eventually {γ : ℝ} {K : Finset ℝ} {r : ℝ}
    (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1)
    (hK : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1)
    (hr0 : 0 < r)
    (hr : r < γ * Real.log ((overlayExtendedLevels K).card : ℝ) - γ - Real.binEntropy γ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (f : M → Fin n → ℝ),
      IsOverlayCode r K γ f := by
  set L : ℕ := K.card
  set Ltilde : ℕ := (overlayExtendedLevels K).card
  have hLtilde_eq : Ltilde = L + 1 := card_overlayExtendedLevels hK
  have hL1 : 1 ≤ L := by
    by_contra hL0; have hL0' : L = 0 := by omega
    have hLt1 : (Ltilde : ℝ) = 1 := by exact_mod_cast (show Ltilde = 1 by omega)
    rw [hLt1, Real.log_one, mul_zero, zero_sub] at hr
    have hH := Real.binEntropy_nonneg (by linarith : (0 : ℝ) ≤ γ) hγ2.le; linarith
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLt_ge2 : 2 ≤ Ltilde := by omega
  have hLt_pos : (0 : ℝ) < Ltilde := by exact_mod_cast (show 1 ≤ Ltilde by omega)
  set C : ℝ := γ * Real.log (Ltilde : ℝ) - γ - Real.binEntropy γ
  have hgap : 0 < C - r := sub_pos.mpr hr
  let B0 : ℕ := Nat.ceil (2 * ((Ltilde : ℝ) * C + 4 / 3 * (L : ℝ)) / (C - r)) + 1
  let B1 : ℕ := Nat.ceil (16 * (L : ℝ) / (C - r)) + 1
  refine ⟨max (2 * Ltilde) (max B0 (B1 ^ 2)), fun n hn ↦ ?_⟩
  have hn_2Lt : 2 * Ltilde ≤ n := (le_max_left _ _).trans hn
  have hn_B0 : B0 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_B1sq : B1 ^ 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 1 ≤ n by omega)
  let ℓ : ℕ := overlayBlockSize K n
  let termA : ℕ → ℝ := fun m ↦ (m : ℝ) * max 0 (binaryMutualInfo γ ((ℓ : ℝ) / m) -
    4 / (3 * (m : ℝ)) - 2 / (m : ℝ) * Real.log ((m : ℝ) * Real.sqrt (ℓ : ℝ)))
  have hℓ2 : 2 ≤ ℓ := by
    dsimp only [ℓ]; rw [overlayBlockSize_def]; exact (Nat.le_div_iff_mul_le (by omega)).mpr hn_2Lt
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓ_le_n : ℓ ≤ n := by
    dsimp only [ℓ]; rw [overlayBlockSize_def]; exact Nat.div_le_self n Ltilde
  have hstirling_fac :
      (Ltilde : ℝ) * (Real.log (Ltilde : ℝ) - 1) ≤ Real.log (Ltilde.factorial : ℝ) := by
    have hst := Real.stirling_robbins_lt_factorial (show 1 ≤ Ltilde by omega)
    have h2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (Ltilde : ℝ)) := by
      rw [Real.one_le_sqrt]; have hLt2 : (2 : ℝ) ≤ Ltilde := by exact_mod_cast hLt_ge2
      nlinarith [Real.two_le_pi]
    have hexp1 : (1 : ℝ) ≤ Real.exp (1 / (12 * (Ltilde : ℝ) + 1)) := Real.one_le_exp (by positivity)
    have hpow_pos : 0 < ((Ltilde : ℝ) / Real.exp 1) ^ Ltilde := by positivity
    have hmul_le : ((Ltilde : ℝ) / Real.exp 1) ^ Ltilde ≤ (Ltilde.factorial : ℝ) := by
      have h1 : ((Ltilde : ℝ) / Real.exp 1) ^ Ltilde ≤
          Real.sqrt (2 * Real.pi * (Ltilde : ℝ)) * ((Ltilde : ℝ) / Real.exp 1) ^ Ltilde := by
        simpa using mul_le_mul_of_nonneg_right h2pi hpow_pos.le
      nlinarith [mul_pos (by positivity : 0 < Real.sqrt (2 * Real.pi * (Ltilde : ℝ))) hpow_pos]
    have hlog := Real.log_le_log hpow_pos hmul_le
    rwa [Real.log_pow, Real.log_div hLt_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  have hlog_fac_sum :
      ∑ t : Fin K.card, Real.log ((Ltilde - t.1 : ℕ) : ℝ) = Real.log (Ltilde.factorial : ℝ) := by
    have hprod : (∏ t : Fin K.card, ((Ltilde - t.1 : ℕ) : ℝ)) = (Ltilde.factorial : ℝ) := by
      norm_cast; rw [Fin.prod_univ_eq_prod_range (fun j ↦ Ltilde - j), hLtilde_eq]
      exact prod_sub_eq_factorial L
    rw [← Real.log_prod fun t _ ↦ Nat.cast_ne_zero.mpr (by omega : Ltilde - t.1 ≠ 0), hprod]
  have hmul_le : Ltilde * ℓ ≤ n := by
    dsimp only [ℓ]; rw [overlayBlockSize_def, mul_comm]; exact Nat.div_mul_le_self n Ltilde
  have hterm_lb : ∀ t : Fin K.card,
      (ℓ : ℝ) * (γ * Real.log ((Ltilde - t.1 : ℕ) : ℝ) - Real.binEntropy γ) ≤
        (overlayLevelLength K n t.1 : ℝ) *
          binaryMutualInfo γ ((ℓ : ℝ) / overlayLevelLength K n t.1) := by
    intro t; set n_t := overlayLevelLength K n t.1
    have hnt_def : n_t = n - t.1 * ℓ := rfl
    have hnt_ge : (Ltilde - t.1) * ℓ ≤ n_t := by
      have hsub_mul : (Ltilde - t.1) * ℓ = Ltilde * ℓ - t.1 * ℓ := Nat.sub_mul Ltilde t.1 ℓ; omega
    have hLt_sub1 : 1 ≤ Ltilde - t.1 := by omega
    have hnt_ge_2ℓ : 2 * ℓ ≤ n_t :=
      (Nat.mul_le_mul_right ℓ (by omega : 2 ≤ Ltilde - t.1)).trans hnt_ge
    have hnt_pos : (0 : ℝ) < n_t := by exact_mod_cast (show 1 ≤ n_t by omega)
    have hℓn1 : (ℓ : ℝ) / n_t < 1 :=
      (div_lt_one hnt_pos).mpr (by exact_mod_cast (show ℓ < n_t by omega))
    have hℓn1' : 0 < 1 - (ℓ : ℝ) / n_t := sub_pos.mpr hℓn1
    have hp0 : 0 ≤ (ℓ : ℝ) / n_t * (1 - γ) / (1 - (ℓ : ℝ) / n_t) := by positivity
    have hp1 : (ℓ : ℝ) / n_t * (1 - γ) / (1 - (ℓ : ℝ) / n_t) ≤ 1 := by
      rw [div_le_one hℓn1']; have h2ℓn : 2 * (ℓ : ℝ) ≤ n_t := by exact_mod_cast hnt_ge_2ℓ
      have hdiv : (ℓ : ℝ) / n_t ≤ 1 / 2 := by rw [div_le_div_iff₀ hnt_pos (by norm_num)]; linarith
      nlinarith
    have hmi_ge_kl : (ℓ : ℝ) * InformationTheory.binaryKLDiv γ ((ℓ : ℝ) / n_t) ≤
        (n_t : ℝ) * binaryMutualInfo γ ((ℓ : ℝ) / n_t) := by
      rw [binaryMutualInfo_def, mul_add]
      have hcancel :
          (n_t : ℝ) * ((ℓ : ℝ) / n_t * InformationTheory.binaryKLDiv γ ((ℓ : ℝ) / n_t)) =
            (ℓ : ℝ) * InformationTheory.binaryKLDiv γ ((ℓ : ℝ) / n_t) := by
        field_simp [hnt_pos.ne']
      rw [hcancel]
      have hpos2 : 0 ≤ (n_t : ℝ) * ((1 - (ℓ : ℝ) / n_t) *
          InformationTheory.binaryKLDiv ((ℓ : ℝ) / n_t * (1 - γ) / (1 - (ℓ : ℝ) / n_t))
            ((ℓ : ℝ) / n_t)) :=
        mul_nonneg hnt_pos.le (mul_nonneg hℓn1'.le
          (InformationTheory.binaryKLDiv_nonneg ⟨hp0, hp1⟩ ⟨div_pos hℓ_pos hnt_pos, hℓn1⟩))
      linarith
    have hnt_sub_pos : (0 : ℝ) < (n_t : ℝ) - ℓ := by
      linarith [show (ℓ : ℝ) < n_t by exact_mod_cast (show ℓ < n_t by omega)]
    have hkl_exp : InformationTheory.binaryKLDiv γ ((ℓ : ℝ) / n_t) =
        -Real.binEntropy γ + γ * Real.log ((n_t : ℝ) / ℓ) +
          (1 - γ) * Real.log ((n_t : ℝ) / ((n_t : ℝ) - ℓ)) := by
      rw [binaryKLDiv_eq_neg_binEntropy_sub (by linarith) hγ2 (div_pos hℓ_pos hnt_pos) hℓn1,
        one_sub_div hnt_pos.ne', Real.log_div hℓ_pos.ne' hnt_pos.ne',
        Real.log_div hnt_sub_pos.ne' hnt_pos.ne', Real.log_div hnt_pos.ne' hℓ_pos.ne',
        Real.log_div hnt_pos.ne' hnt_sub_pos.ne']; ring
    have hlog1 : Real.log ((Ltilde - t.1 : ℕ) : ℝ) ≤ Real.log ((n_t : ℝ) / ℓ) := by
      refine Real.log_le_log (by exact_mod_cast hLt_sub1) ?_
      rw [le_div_iff₀ hℓ_pos]; exact_mod_cast hnt_ge
    have hlog2 : 0 ≤ Real.log ((n_t : ℝ) / ((n_t : ℝ) - ℓ)) :=
      Real.log_nonneg ((one_le_div hnt_sub_pos).mpr (by linarith))
    have hkl_lb : γ * Real.log ((Ltilde - t.1 : ℕ) : ℝ) - Real.binEntropy γ ≤
        InformationTheory.binaryKLDiv γ ((ℓ : ℝ) / n_t) := by rw [hkl_exp]; nlinarith
    exact (mul_le_mul_of_nonneg_left hkl_lb hℓ_pos.le).trans hmi_ge_kl
  have hsum_lb :
      (n : ℝ) * C - ((Ltilde : ℝ) * C + 4 / 3 * (L : ℝ) + 4 * (L : ℝ) * Real.log (n : ℝ)) ≤
        ∑ k ∈ K, termA (n - ℓ * (K.filter (· < k)).card) := by
    rw [sum_over_levels_eq]
    have hterm_each : ∀ t : Fin K.card,
        (ℓ : ℝ) * (γ * Real.log ((Ltilde - t.1 : ℕ) : ℝ) - Real.binEntropy γ) -
          (4 / 3 + 4 * Real.log (n : ℝ)) ≤ termA (overlayLevelLength K n t.1) := by
      intro t; set n_t := overlayLevelLength K n t.1
      have hnt_def : n_t = n - t.1 * ℓ := rfl
      have hnt_le_n : n_t ≤ n := Nat.sub_le n _
      have hnt_ge_2ℓ : 2 * ℓ ≤ n_t := by
        have h1 : (t.1 + 1) * ℓ ≤ L * ℓ := Nat.mul_le_mul_right ℓ t.2
        have hmul2 : L * ℓ + ℓ ≤ n := by
          have h2 : (L + 1) * ℓ = L * ℓ + ℓ := by rw [Nat.add_mul, Nat.one_mul]
          rw [← h2, ← hLtilde_eq]; exact hmul_le
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hnt_pos : (0 : ℝ) < n_t := by exact_mod_cast (show 1 ≤ n_t by omega)
      have hlog_sq : Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
        have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ (n : ℝ) :=
          ((Real.sqrt_le_left hℓ_pos.le).mpr
            (by nlinarith [show (1 : ℝ) ≤ ℓ by exact_mod_cast (show 1 ≤ ℓ by omega)])).trans
            (by exact_mod_cast hℓ_le_n)
        have hnt_leR : (n_t : ℝ) ≤ n := by exact_mod_cast hnt_le_n
        have h := Real.log_le_log (by positivity : 0 < (n_t : ℝ) * Real.sqrt (ℓ : ℝ))
          (by nlinarith : (n_t : ℝ) * Real.sqrt (ℓ : ℝ) ≤ (n : ℝ) ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hdrop_max :
          (n_t : ℝ) * binaryMutualInfo γ ((ℓ : ℝ) / n_t) - (4 / 3 + 4 * Real.log (n : ℝ)) ≤
            termA n_t := by
        dsimp only [termA]
        have h1 : (n_t : ℝ) * binaryMutualInfo γ ((ℓ : ℝ) / n_t) -
            (4 / 3 + 2 * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ))) =
            (n_t : ℝ) * (binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 4 / (3 * (n_t : ℝ)) -
              2 / (n_t : ℝ) * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ))) := by
          field_simp [hnt_pos.ne']; ring
        linarith [mul_le_mul_of_nonneg_left (le_max_right 0
          (binaryMutualInfo γ ((ℓ : ℝ) / n_t) - 4 / (3 * (n_t : ℝ)) -
            2 / (n_t : ℝ) * Real.log ((n_t : ℝ) * Real.sqrt (ℓ : ℝ)))) hnt_pos.le]
      linarith [hterm_lb t]
    have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ hterm_each t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hlog_fac_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_step
    have hH_nn : 0 ≤ Real.binEntropy γ := Real.binEntropy_nonneg (by linarith) hγ2.le
    have hC_pos : 0 < C := lt_trans hr0 hr
    have hℓLt_gt : (n : ℝ) - Ltilde < (ℓ : ℝ) * Ltilde := by
      have hnat : n < (ℓ + 1) * Ltilde := by
        have hmod := Nat.div_add_mod n Ltilde
        have hlt := Nat.mod_lt n (by omega : 0 < Ltilde)
        have hℓ_eq : n / Ltilde = ℓ := by dsimp only [ℓ]; rw [overlayBlockSize_def]
        nlinarith
      have hR : (n : ℝ) < ((ℓ : ℝ) + 1) * Ltilde := by exact_mod_cast hnat
      linarith
    have hmain :
        (n : ℝ) * C - (Ltilde : ℝ) * C ≤
          (ℓ : ℝ) * (γ * Real.log (Ltilde.factorial : ℝ) - (L : ℝ) * Real.binEntropy γ) := by
      have h1 : (n : ℝ) * C - (Ltilde : ℝ) * C ≤ ((ℓ : ℝ) * Ltilde) * C := by
        have := mul_le_mul_of_nonneg_right hℓLt_gt.le hC_pos.le; linarith
      have hL_le : (L : ℝ) ≤ Ltilde := by exact_mod_cast (show L ≤ Ltilde by omega)
      have h3 : (ℓ : ℝ) * (γ * ((Ltilde : ℝ) * (Real.log (Ltilde : ℝ) - 1)) -
          (Ltilde : ℝ) * Real.binEntropy γ) ≤
          (ℓ : ℝ) * (γ * Real.log (Ltilde.factorial : ℝ) - (L : ℝ) * Real.binEntropy γ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hℓ_pos.le
      linarith [show ((ℓ : ℝ) * Ltilde) * C =
        (ℓ : ℝ) * (γ * ((Ltilde : ℝ) * (Real.log (Ltilde : ℝ) - 1)) -
          (Ltilde : ℝ) * Real.binEntropy γ) by dsimp only [C]; ring]
    linarith
  have h_rate_n : r ≤ (∑ k ∈ K,
      let n_k := n - overlayBlockSize K n * (K.filter (· < k)).card
      (n_k : ℝ) * max 0 (binaryMutualInfo γ ((overlayBlockSize K n : ℝ) / n_k) -
        4 / (3 * (n_k : ℝ)) -
        2 / (n_k : ℝ) * Real.log ((n_k : ℝ) * Real.sqrt (overlayBlockSize K n)))) / (n : ℝ) := by
    change r ≤ (∑ k ∈ K, termA (n - ℓ * (K.filter (· < k)).card)) / (n : ℝ)
    rw [le_div_iff₀ hn_pos]
    have hB0_pos : (0 : ℝ) < B0 := by exact_mod_cast (show 1 ≤ B0 by omega)
    have hB1_pos : (0 : ℝ) < B1 := by exact_mod_cast (show 1 ≤ B1 by omega)
    have herr1 : (Ltilde : ℝ) * C + 4 / 3 * (L : ℝ) ≤ (n : ℝ) * ((C - r) / 2) := by
      have hB0_cast : (Nat.ceil (2 * ((Ltilde : ℝ) * C + 4 / 3 * (L : ℝ)) / (C - r)) : ℝ) + 1 =
          (B0 : ℝ) := by dsimp only [B0]; push_cast; rfl
      have hB0_le : (B0 : ℝ) ≤ n := by exact_mod_cast hn_B0
      have hgt : 2 * ((Ltilde : ℝ) * C + 4 / 3 * (L : ℝ)) / (C - r) < (n : ℝ) := by
        linarith [Nat.le_ceil (2 * ((Ltilde : ℝ) * C + 4 / 3 * (L : ℝ)) / (C - r))]
      rw [div_lt_iff₀ hgap] at hgt; linarith
    have herr2 : 4 * (L : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * ((C - r) / 2) := by
      have hsqrt_ge : (B1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt hB1_pos.le hn_pos.le]; exact_mod_cast hn_B1sq
      have hB1_cast : (Nat.ceil (16 * (L : ℝ) / (C - r)) : ℝ) + 1 = (B1 : ℝ) := by
        dsimp only [B1]; push_cast; rfl
      have hgt : 16 * (L : ℝ) / (C - r) < Real.sqrt (n : ℝ) := by
        linarith [Nat.le_ceil (16 * (L : ℝ) / (C - r))]
      rw [div_lt_iff₀ hgap] at hgt
      have hlog := log_le_two_sqrt (show 1 ≤ n by omega)
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith [Real.sqrt_pos.mpr hn_pos]
    linarith
  exact exists_overlayCode hr0 hK hγ1 hγ2 h_rate_n

end Papers.arxiv_2111_06386

end
