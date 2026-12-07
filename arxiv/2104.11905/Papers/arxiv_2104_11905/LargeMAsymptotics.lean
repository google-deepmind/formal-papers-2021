module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Garbaczewski, Vladimir A.
   Stephanovich, "Superharmonic double-well systems with zero-energy ground states: Relevance
   for diffusive relaxation scenarios", arXiv:2104.11905 (v3), https://arxiv.org/abs/2104.11905,
   DOI: https://doi.org/10.5506/APhysPolB.53.3-A2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11905.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Papers.arxiv_2104_11905.SmoluchowskiTransform
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-`m` Asymptotics of Monomial Confining Potentials and Superharmonic Double-Wells

Formalization of Section II (Eqs. (5)–(15), Figs. 1–5) of Piotr Garbaczewski and Vladimir A.
Stephanovich, *Superharmonic double-well systems with zero-energy ground states: Relevance for
diffusive relaxation scenarios* (`arXiv:2104.11905v3`), under standard Lean axioms:

- **Monomial potentials, partition function, and boundary gradients** (Eqs. (5)–(8), Figs. 1–2):
  pointwise limits of `U_{2n}` and `𝒱_{2n}`, dominated convergence `Z_{2n} → 2`, limiting
  `ρ_*` and `ρ_*^{1/2}`, boundary gradients for `κ ∈ {1, m, m²}`, and the `κ = m²` disproof/repair.
- **Minima `|x_min|`, well depth, `|x_min|⁻²`, and boundary layer** (Eqs. (9)–(15), Figs. 3–5):
  exact formulas, strict ordering, `m^{1/m} → 1`, sharp `o(m⁻²)` expansions of `|x_min|` and
  `|x_min|⁻²`, leading `Δ`/`δ`, universal `-m² / 4` well depth, boundary/inner-edge asymptotics
  for `κ = m²`, and formal disproofs and sharp repairs of Eqs. (8), (11), (14), and (15).
-/

public section

namespace Papers.arxiv_2104_11905

open Asymptotics Filter MeasureTheory Real Set Topology

/-! ### Private analytic helpers -/

private theorem tendsto_rexp {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n ↦ Real.exp (u n)) atTop (𝓝 (Real.exp L)) :=
  (Real.continuous_exp.tendsto L).comp h

private theorem tendsto_rlog {u : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0) (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n ↦ Real.log (u n)) atTop (𝓝 (Real.log L)) :=
  (Real.continuousAt_log hL).tendsto.comp h

private theorem tendsto_div_fn {f g : ℕ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n ↦ f n / g n) atTop (𝓝 (a / b)) :=
  hf.div hg hb

private theorem isEquivalent_of_tendsto_div {f g : ℕ → ℝ}
    (hg : ∀ᶠ m in atTop, g m ≠ 0) (h : Tendsto (fun m ↦ f m / g m) atTop (𝓝 1)) :
    f ~[atTop] g :=
  (Asymptotics.isEquivalent_iff_tendsto_one hg).mpr h

private theorem tendsto_div_of_isEquivalent {f g : ℕ → ℝ}
    (hg : ∀ᶠ m in atTop, g m ≠ 0) (h : f ~[atTop] g) :
    Tendsto (fun m ↦ f m / g m) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one hg).mp h

private theorem tendsto_atTop_mul_pos {u v : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop (𝓝 L)) (hL : 0 < L) :
    Tendsto (fun n ↦ u n * v n) atTop atTop := by
  rw [tendsto_atTop] at hu ⊢
  intro b
  filter_upwards [hu (max 0 (2 * b / L)), hv.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))]
    with n hnu hnv
  have h1 : 2 * b / L ≤ u n := (le_max_right _ _).trans hnu
  have h2 : 0 ≤ u n := (le_max_left _ _).trans hnu
  have h3 : (2 * b / L) * (L / 2) = b := by field_simp [hL.ne']
  nlinarith

private theorem tendsto_atTop_mul_atTop_nat {u v : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    Tendsto (fun n ↦ u n * v n) atTop atTop := by
  rw [tendsto_atTop] at hu hv ⊢
  intro b
  filter_upwards [hu (max 1 b), hv 1] with n hnu hnv
  nlinarith [(le_max_right (1 : ℝ) b).trans hnu, (le_max_left (1 : ℝ) b).trans hnu]

private theorem two_pow_sub_one_ge (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

private theorem tendsto_nat_pow_mul_const_pow_zero (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n) atTop (𝓝 0) := by
  rcases hr0.eq_or_lt with rfl | hrpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega : n ≠ 0), mul_zero]
  · set c : ℝ := -Real.log r
    have hc : 0 < c := neg_pos.mpr (Real.log_neg hrpos hr1)
    have h3 : Tendsto (fun n : ℕ ↦ (1 / c ^ p) * ((c * (n : ℝ)) ^ p * Real.exp (-(c * (n : ℝ)))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)).const_mul (1 / c ^ p)
    refine h3.congr fun n ↦ ?_
    have hexp : Real.exp (-(c * (n : ℝ))) = r ^ n := by
      rw [show -(c * (n : ℝ)) = Real.log r * (n : ℝ) by simp [c],
        ← Real.rpow_def_of_pos hrpos, Real.rpow_natCast]
    rw [hexp, mul_pow]
    have hcp : c ^ p ≠ 0 := by positivity
    field_simp [hcp]

private theorem tendsto_nat_pow_div_self_atTop {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ r ^ (2 * n) / (2 * (n : ℝ))) atTop atTop := by
  set δ : ℝ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity : 0 < δ ^ 2 / 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbern : 1 + (n : ℝ) * δ ≤ r ^ n := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) n
    rwa [show 1 + δ = r by simp [δ]] at h
  have hsq : ((n : ℝ) * δ) ^ 2 ≤ r ^ (2 * n) := by
    have h2 := pow_le_pow_left₀ (by positivity) (by linarith : (n : ℝ) * δ ≤ r ^ n) 2
    rwa [← pow_mul, mul_comm n 2] at h2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  calc (δ ^ 2 / 2) * (n : ℝ) * (2 * (n : ℝ)) = ((n : ℝ) * δ) ^ 2 := by ring
    _ ≤ r ^ (2 * n) := hsq

private theorem tendsto_log_pow_div_nat_zero (k : ℕ) :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) ^ k / (m : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  simp only [one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_div_nat_zero :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_log_pow_div_nat_zero 1

private theorem tendsto_log_one_sub_two_div_nat :
    Tendsto (fun m : ℕ ↦ Real.log (1 - 2 / (m : ℝ))) atTop (𝓝 0) := by
  have h2m : Tendsto (fun m : ℕ ↦ 1 - 2 / (m : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [Real.log_one] using tendsto_rlog one_ne_zero h2m

private theorem log_one_sub_bounds {u : ℝ} (hu1 : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have h1u : 0 < 1 - u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h1u]⟩
  have hmul : 1 ≤ (1 + u + 2 * u ^ 2) * (1 - u) := by
    have : (1 + u + 2 * u ^ 2) * (1 - u) - 1 = u ^ 2 * (1 - 2 * u) := by ring
    nlinarith [sq_nonneg u]
  have hinv : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := (inv_le_iff_one_le_mul₀ h1u).mpr hmul
  have hexp : 1 + u + 2 * u ^ 2 ≤ Real.exp (u + 2 * u ^ 2) := by
    linarith [Real.add_one_le_exp (u + 2 * u ^ 2)]
  have hle : Real.exp (-u - 2 * u ^ 2) ≤ 1 - u := by
    rw [show -u - 2 * u ^ 2 = -(u + 2 * u ^ 2) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) h1u).mpr (hinv.trans hexp)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle

private theorem log_one_sub_two_div_abs {m : ℕ} (hm : 4 ≤ m) :
    |Real.log (1 - 2 / (m : ℝ))| ≤ 4 / (m : ℝ) ∧
    |Real.log (1 - 2 / (m : ℝ)) + 2 / (m : ℝ)| ≤ 8 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hu1 : 2 / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos two_pos]
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlb := log_one_sub_bounds hu1
  have h4 : (4 : ℝ) / (m : ℝ) = 2 * (2 / (m : ℝ)) := by ring
  have h8 : (8 : ℝ) / (m : ℝ) ^ 2 = 2 * (2 / (m : ℝ)) ^ 2 := by ring
  have hsq : 2 * (2 / (m : ℝ)) ^ 2 ≤ 2 / (m : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity]
  exact ⟨by rw [abs_le, h4]; constructor <;> linarith,
    by rw [abs_le, h8]; constructor <;> linarith⟩

private theorem exp_quadratic_err_bound {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ |t| ^ 3 := by
  have h := Real.exp_bound ht (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have hcoef : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ) ≤ 1 := by
    norm_num [Nat.factorial]
  exact h.trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])

private theorem tendsto_sq_mul_exp_minLocation_sub (α c : ℝ) :
    Tendsto
      (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        (Real.exp ((α / (m : ℝ)) * (c * Real.log (m : ℝ) + Real.log (1 - 2 / (m : ℝ)))) -
          (1 + α * c * Real.log (m : ℝ) / (m : ℝ) - 2 * α / (m : ℝ) ^ 2 +
            (α * c * Real.log (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 0) := by
  set t : ℕ → ℝ := fun m ↦ (α / (m : ℝ)) * (c * Real.log (m : ℝ) + Real.log (1 - 2 / (m : ℝ)))
  set A : ℕ → ℝ := fun m ↦ α * c * Real.log (m : ℝ) / (m : ℝ)
  set B : ℕ → ℝ := fun m ↦ (α / (m : ℝ)) * Real.log (1 - 2 / (m : ℝ))
  set ε : ℕ → ℝ := fun m ↦ (α / (m : ℝ)) * (Real.log (1 - 2 / (m : ℝ)) + 2 / (m : ℝ))
  have hA0 : Tendsto A atTop (𝓝 0) := by
    simpa only [A, mul_div_assoc, mul_zero] using tendsto_log_div_nat_zero.const_mul (α * c)
  have hB0 : Tendsto B atTop (𝓝 0) := by
    simpa only [B, mul_zero] using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).mul
        tendsto_log_one_sub_two_div_nat
  have ht0 : Tendsto t atTop (𝓝 0) := by
    rw [show t = fun m : ℕ ↦ A m + B m by funext m; simp only [t, A, B]; ring]
    simpa only [add_zero] using hA0.add hB0
  have hB_bound : ∀ᶠ m : ℕ in atTop, |B m| ≤ 4 * |α| / (m : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 4] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    calc |B m| = |α| / (m : ℝ) * |Real.log (1 - 2 / (m : ℝ))| := by
          simp only [B, abs_mul, abs_div, abs_of_pos hm_pos]
      _ ≤ |α| / (m : ℝ) * (4 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (log_one_sub_two_div_abs hm).1 (by positivity)
      _ = 4 * |α| / (m : ℝ) ^ 2 := by ring
  have hε_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * ε m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun m : ℕ ↦ 8 * |α| / (m : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 4] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))]
    calc (m : ℝ) ^ 2 * |ε m|
        = (m : ℝ) ^ 2 * (|α| / (m : ℝ) * |Real.log (1 - 2 / (m : ℝ)) + 2 / (m : ℝ)|) := by
          simp only [ε, abs_mul, abs_div, abs_of_pos hm_pos]
      _ ≤ (m : ℝ) ^ 2 * (|α| / (m : ℝ) * (8 / (m : ℝ) ^ 2)) := by
          gcongr; exact (log_one_sub_two_div_abs hm).2
      _ = 8 * |α| / (m : ℝ) := by field_simp [hm_pos.ne']
  have hAB1 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (A m * B m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using tendsto_log_div_nat_zero.const_mul (4 * |α| ^ 2 * |c|))
    filter_upwards [eventually_ge_atTop 4, hB_bound] with m hm hBm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))]
    calc (m : ℝ) ^ 2 * (|A m| * |B m|)
        ≤ (m : ℝ) ^ 2 * (|A m| * (4 * |α| / (m : ℝ) ^ 2)) := by gcongr
      _ = 4 * |α| * |A m| := by field_simp [hm_pos.ne']
      _ = 4 * |α| ^ 2 * |c| * (Real.log (m : ℝ) / (m : ℝ)) := by
        simp only [A, abs_div, abs_mul, abs_of_pos hm_pos, abs_of_nonneg hlog_nn]; ring
  have hAB2 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (B m ^ 2 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun m : ℕ ↦ 8 * |α| ^ 2 / (m : ℝ) ^ 2)
      atTop (𝓝 0) from tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 4, hB_bound] with m hm hBm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ)), abs_div, abs_pow,
      show |(2 : ℝ)| = 2 by norm_num]
    calc (m : ℝ) ^ 2 * (|B m| ^ 2 / 2)
        ≤ (m : ℝ) ^ 2 * ((4 * |α| / (m : ℝ) ^ 2) ^ 2 / 2) := by gcongr
      _ = 8 * |α| ^ 2 / (m : ℝ) ^ 2 := by field_simp [hm_pos.ne']; ring
  have hrem_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (Real.exp (t m) - (1 + t m + t m ^ 2 / 2)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [mul_zero] using
        (tendsto_log_pow_div_nat_zero 3).const_mul ((|α| * |c| + 4 * |α|) ^ 3))
    filter_upwards [eventually_ge_atTop 4, hB_bound,
      ht0.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with m hm hBm htm
    have htm' : |t m| ≤ 1 := by simpa [Real.dist_eq] using htm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog1 : 1 ≤ Real.log (m : ℝ) := by
      have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      simpa only [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have htm_bound : |t m| ≤ (|α| * |c| + 4 * |α|) * (Real.log (m : ℝ) / (m : ℝ)) := by
      rw [show t m = A m + B m by simp only [t, A, B]; ring]
      have hA_abs : |A m| = |α| * |c| * (Real.log (m : ℝ) / (m : ℝ)) := by
        simp only [A, abs_div, abs_mul, abs_of_pos hm_pos,
          abs_of_nonneg (by linarith : 0 ≤ Real.log (m : ℝ))]; ring
      have hB_le : |B m| ≤ 4 * |α| * (Real.log (m : ℝ) / (m : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have h1 : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]; nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * |α|)
        linarith [show 4 * |α| * (1 / (m : ℝ) ^ 2) = 4 * |α| / (m : ℝ) ^ 2 by ring]
      linarith [abs_add_le (A m) (B m)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))]
    calc (m : ℝ) ^ 2 * |Real.exp (t m) - (1 + t m + t m ^ 2 / 2)|
        ≤ (m : ℝ) ^ 2 * |t m| ^ 3 :=
          mul_le_mul_of_nonneg_left (exp_quadratic_err_bound htm') (sq_nonneg _)
      _ ≤ (m : ℝ) ^ 2 * ((|α| * |c| + 4 * |α|) * (Real.log (m : ℝ) / (m : ℝ))) ^ 3 := by gcongr
      _ = (|α| * |c| + 4 * |α|) ^ 3 * (Real.log (m : ℝ) ^ 3 / (m : ℝ)) := by
          field_simp [hm_pos.ne']
  have hsum : Tendsto
      (fun m : ℕ ↦ (m : ℝ) ^ 2 * (Real.exp (t m) - (1 + t m + t m ^ 2 / 2)) +
        (m : ℝ) ^ 2 * ε m + (m : ℝ) ^ 2 * (A m * B m) + (m : ℝ) ^ 2 * (B m ^ 2 / 2))
      atTop (𝓝 0) := by
    simpa only [add_zero] using ((hrem_lim.add hε_lim).add hAB1).add hAB2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  simp only [t, A, B, ε]; field_simp [hm_ne]; ring

private theorem not_tendsto_atBot_of_tendsto_nhds {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto u atTop (𝓝 L)) : ¬ Tendsto u atTop atBot := fun hbot ↦ by
  rcases ((h.eventually (Ioi_mem_nhds (by linarith : L - 1 < L))).and
    (hbot.eventually (Iio_mem_atBot (L - 1)))).exists with ⟨_, hn1, hn2⟩
  linarith

private theorem not_tendsto_atTop_of_tendsto_nhds {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto u atTop (𝓝 L)) : ¬ Tendsto u atTop atTop := fun htop ↦ by
  rcases ((h.eventually (Iio_mem_nhds (by linarith : L < L + 1))).and
    (htop.eventually (Ioi_mem_atTop (L + 1)))).exists with ⟨_, hn1, hn2⟩
  linarith

private theorem tendsto_exp_minLocation_one (c : ℝ) :
    Tendsto (fun m : ℕ ↦
        Real.exp ((1 / (m : ℝ)) * (c * Real.log (m : ℝ) + Real.log (1 - 2 / (m : ℝ)))))
      atTop (𝓝 1) := by
  have hadd : Tendsto (fun m : ℕ ↦ c * (Real.log (m : ℝ) / (m : ℝ)) +
      (1 / (m : ℝ)) * Real.log (1 - 2 / (m : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (tendsto_log_div_nat_zero.const_mul c).add
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).mul tendsto_log_one_sub_two_div_nat)
  simpa only [Real.exp_zero] using tendsto_rexp (hadd.congr fun _ ↦ by ring)

/-! ### Part 1: Pointwise limits of `U_m(x) = (κ_m / m) x^m` -/

/-- Exact boundary values of `U_{2n}(±1)` for `κ ∈ {1, m, m²}` and `n ≥ 1`:
`1 / (2 n)`, `1`, and `2 n`. -/
theorem monomialPotential_abs_one_cases {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : |x| = 1) :
    monomialPotential (2 * n) 1 x = 1 / (2 * (n : ℝ)) ∧
    monomialPotential (2 * n) (2 * (n : ℝ)) x = 1 ∧
    monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2) x = 2 * (n : ℝ) := by
  have hne : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hxpow : x ^ (2 * n) = 1 := by rw [← (even_two_mul n).pow_abs, hx, one_pow]
  simp only [monomialPotential_apply, hxpow, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨trivial, div_self hne, by rw [sq, mul_div_cancel_right₀ _ hne]⟩

/-- Pointwise limits of `U_{2n}(±1)` for `κ ∈ {1, m, m²}`: `0`, `1`, and `+∞`. -/
theorem tendsto_monomialPotential_abs_one_cases {x : ℝ} (hx : |x| = 1) :
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) 1 x) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) (2 * (n : ℝ)) x) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2) x) atTop atTop := by
  refine ⟨((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)).congr' ?_,
    tendsto_const_nhds.congr' ?_,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos).congr' ?_⟩ <;>
  · filter_upwards [eventually_ge_atTop 1] with n hn
    first
    | exact (monomialPotential_abs_one_cases hn hx).1.symm
    | exact (monomialPotential_abs_one_cases hn hx).2.1.symm
    | exact (monomialPotential_abs_one_cases hn hx).2.2.symm

/-- For any nonnegative polynomially bounded `κ` and any interior point `|x| < 1`, the monomial
potential converges pointwise to `0` along even `m = 2 n`. -/
theorem tendsto_monomialPotential_of_abs_lt_one {κ : ℕ → ℝ}
    (hκ0 : ∀ n, 1 ≤ n → 0 ≤ κ (2 * n))
    (hκ_hi : ∃ C, ∀ n, 1 ≤ n → κ (2 * n) ≤ C * ((2 * (n : ℝ)) ^ 2))
    {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) (κ (2 * n)) x) atTop (𝓝 0) := by
  rcases hκ_hi with ⟨C, hC⟩
  have hr0 : 0 ≤ |x| ^ 2 := sq_nonneg |x|
  have hr1 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  refine squeeze_zero' ?_ ?_ (by
    simpa only [mul_zero] using (tendsto_nat_pow_mul_const_pow_zero 1 hr0 hr1).const_mul (2 * C))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [monomialPotential_apply, ← (even_two_mul n).pow_abs]
    have := hκ0 n hn; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [monomialPotential_apply, ← (even_two_mul n).pow_abs, Nat.cast_mul, Nat.cast_ofNat, pow_mul]
    have hle : κ (2 * n) / (2 * (n : ℝ)) ≤ 2 * C * (n : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]; linarith [hC n hn]
    calc κ (2 * n) / (2 * (n : ℝ)) * (|x| ^ 2) ^ n
        ≤ (2 * C * (n : ℝ)) * (|x| ^ 2) ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 n)
      _ = 2 * C * ((n : ℝ) ^ 1 * (|x| ^ 2) ^ n) := by ring

private theorem kappa_benchmark_bounds :
    ((∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ 1) ∧ ∃ C, ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ C * ((2 * (n : ℝ)) ^ 2)) ∧
    ((∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n → ((2 * n : ℕ) : ℝ) ≤ C * ((2 * (n : ℝ)) ^ 2)) ∧
    ((∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n → ((2 * n : ℕ) : ℝ) ^ 2 ≤ C * ((2 * (n : ℝ)) ^ 2)) :=
  ⟨⟨fun _ _ ↦ le_rfl, 1, fun n hn ↦ by have : (1 : ℝ) ≤ n := (by exact_mod_cast hn); nlinarith⟩,
    ⟨fun _ hn ↦ by exact_mod_cast (by omega : 1 ≤ 2 * _), 1, fun n hn ↦ by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have : (1 : ℝ) ≤ n := (by exact_mod_cast hn); nlinarith⟩,
    ⟨fun n hn ↦ by
      have : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := (by exact_mod_cast (by omega : 1 ≤ 2 * n)); nlinarith,
      1, fun _ _ ↦ by simp [Nat.cast_mul]⟩⟩

/-- Interior limit `U_{2n}(x) → 0` for `|x| < 1` and `κ ∈ {1, m, m²}`. -/
theorem tendsto_monomialPotential_kappa_cases_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) 1 x) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) (2 * (n : ℝ)) x) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2) x) atTop (𝓝 0) :=
  ⟨tendsto_monomialPotential_of_abs_lt_one (κ := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      kappa_benchmark_bounds.1.2 hx,
    (tendsto_monomialPotential_of_abs_lt_one (κ := fun m ↦ (m : ℝ)) (fun _ _ ↦ by positivity)
      kappa_benchmark_bounds.2.1.2 hx).congr fun _ ↦ by simp [Nat.cast_mul],
    (tendsto_monomialPotential_of_abs_lt_one (κ := fun m ↦ (m : ℝ) ^ 2) (fun _ _ ↦ by positivity)
      kappa_benchmark_bounds.2.2.2 hx).congr fun _ ↦ by simp [Nat.cast_mul]⟩

/-- For any `κ` with `1 ≤ κ (2 n)` and any exterior point `|x| > 1`, the monomial potential
diverges pointwise to `+∞` along even `m = 2 n`. -/
theorem tendsto_monomialPotential_of_one_lt_abs {κ : ℕ → ℝ}
    (hκ : ∀ n, 1 ≤ n → 1 ≤ κ (2 * n)) {x : ℝ} (hx : 1 < |x|) :
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) (κ (2 * n)) x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_nat_pow_div_self_atTop hx)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [monomialPotential_apply, Nat.cast_mul, Nat.cast_ofNat]
  have h1 := hκ n hn
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  calc |x| ^ (2 * n) / (2 * (n : ℝ))
      = (1 / (2 * (n : ℝ))) * |x| ^ (2 * n) := by ring
    _ ≤ (κ (2 * n) / (2 * (n : ℝ))) * |x| ^ (2 * n) := by gcongr
    _ = (κ (2 * n) / (2 * (n : ℝ))) * x ^ (2 * n) := by rw [(even_two_mul n).pow_abs]

/-- Exterior divergence `U_{2n}(x) → +∞` for `|x| > 1` and `κ ∈ {1, m, m²}`. -/
theorem tendsto_monomialPotential_kappa_cases_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) 1 x) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) (2 * (n : ℝ)) x) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2) x) atTop atTop :=
  ⟨tendsto_monomialPotential_of_one_lt_abs (κ := fun _ ↦ 1) kappa_benchmark_bounds.1.1 hx,
    (tendsto_monomialPotential_of_one_lt_abs (κ := fun m ↦ (m : ℝ))
      kappa_benchmark_bounds.2.1.1 hx).congr fun _ ↦ by simp [Nat.cast_mul],
    (tendsto_monomialPotential_of_one_lt_abs (κ := fun m ↦ (m : ℝ) ^ 2)
      kappa_benchmark_bounds.2.2.1 hx).congr fun _ ↦ by simp [Nat.cast_mul]⟩

/-! ### Part 2: Partition function limit `Z_m → 2` and limiting densities -/

/-- Dominated convergence of the monomial partition function: for any `κ` with `1 ≤ κ (2 n)` and
a quadratic upper bound `κ (2 n) ≤ C (2 n)²`, the partition function `Z_{2n}` converges to `2`. -/
theorem tendsto_partitionFunction_monomial {κ : ℕ → ℝ}
    (hκ_lo : ∀ n, 1 ≤ n → 1 ≤ κ (2 * n))
    (hκ_hi : ∃ C, ∀ n, 1 ≤ n → κ (2 * n) ≤ C * ((2 * (n : ℝ)) ^ 2)) :
    Tendsto (fun n : ℕ ↦ partitionFunction 1 (monomialPotential (2 * n) (κ (2 * n))))
      atTop (𝓝 2) := by
  set F : ℕ → ℝ → ℝ := fun n x ↦ boltzmannWeight 1 (monomialPotential (2 * n) (κ (2 * n))) x
  set bound : ℝ → ℝ := fun x ↦ Real.exp (2 - |x|)
  set lim : ℝ → ℝ := Set.indicator (Ioo (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hbound_int : Integrable bound := by
    have hexp_abs : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      refine ⟨(integrableOn_exp_mul_Iic one_pos 0).congr_fun
          (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0).congr_fun
          (fun x hx ↦ by rw [abs_of_pos hx]; ring_nf) measurableSet_Ioi⟩
    exact (hexp_abs.const_mul (Real.exp 2)).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [bound, ← Real.exp_add]; ring_nf)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F (n + 1)) volume := fun n ↦
    (show Continuous (F (n + 1)) by
      simp only [F, boltzmannWeight_def, monomialPotential_def]; fun_prop).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖F (n + 1) x‖ ≤ bound x := fun n ↦
    Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (boltzmannWeight_pos _ _ _).le]
      simp only [bound, boltzmannWeight_apply, monomialPotential_apply, div_one]
      apply Real.exp_le_exp.mpr
      have hm1 : 1 ≤ 2 * (n + 1) := by omega
      have hκ1 : 1 ≤ κ (2 * (n + 1)) := hκ_lo (n + 1) (by omega)
      rw [← (even_two_mul (n + 1)).pow_abs]
      by_cases hx : |x| ≤ 2
      · have : 0 ≤ κ (2 * (n + 1)) / ((2 * (n + 1) : ℕ) : ℝ) * |x| ^ (2 * (n + 1)) := by
          positivity
        linarith
      · push Not at hx
        have h2pow : ((2 * (n + 1) : ℕ) : ℝ) ≤ |x| ^ (2 * (n + 1) - 1) :=
          (two_pow_sub_one_ge _ hm1).trans (pow_le_pow_left₀ zero_le_two hx.le _)
        have hmul : ((2 * (n + 1) : ℕ) : ℝ) * |x| ≤ |x| ^ (2 * (n + 1)) := by
          conv_rhs => rw [show 2 * (n + 1) = (2 * (n + 1) - 1) + 1 by omega, pow_succ]
          exact mul_le_mul_of_nonneg_right h2pow (abs_nonneg x)
        have hdiv : |x| ≤ |x| ^ (2 * (n + 1)) / ((2 * (n + 1) : ℕ) : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        have hU : |x| ≤ κ (2 * (n + 1)) / ((2 * (n + 1) : ℕ) : ℝ) * |x| ^ (2 * (n + 1)) := by
          calc |x| ≤ |x| ^ (2 * (n + 1)) / ((2 * (n + 1) : ℕ) : ℝ) := hdiv
            _ = (1 / ((2 * (n + 1) : ℕ) : ℝ)) * |x| ^ (2 * (n + 1)) := by rw [one_div_mul_eq_div]
            _ ≤ (κ (2 * (n + 1)) / ((2 * (n + 1) : ℕ) : ℝ)) * |x| ^ (2 * (n + 1)) := by gcongr
        linarith
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F (n + 1) x) atTop (𝓝 (lim x)) := by
    have hae : ∀ᵐ x ∂volume, x ∉ ({(-1 : ℝ), (1 : ℝ)} : Set ℝ) := by
      rw [ae_iff, show {a : ℝ | ¬a ∉ ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)} = {(-1 : ℝ), (1 : ℝ)} by
        ext a; exact not_not]
      exact (Set.toFinite _).measure_zero volume
    filter_upwards [hae] with x hx
    have hne : |x| ≠ 1 := fun habs ↦ by
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> simp at hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hlt
      simp only [lim, Set.indicator_of_mem hmem]
      have hU := (tendsto_monomialPotential_of_abs_lt_one (fun n hn ↦ by linarith [hκ_lo n hn])
        hκ_hi hlt).comp (tendsto_add_atTop_nat 1)
      have hexp : Tendsto (fun n ↦ Real.exp (-monomialPotential (2 * (n + 1))
          (κ (2 * (n + 1))) x)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, neg_zero, Real.exp_zero] using tendsto_rexp hU.neg
      exact hexp.congr fun _ ↦ by simp only [F, boltzmannWeight_apply, div_one]
    · have hnot : x ∉ Ioo (-1 : ℝ) 1 := fun hmem ↦ not_lt_of_gt hgt (abs_lt.mpr hmem)
      simp only [lim, Set.indicator_of_notMem hnot]
      have hU := (tendsto_monomialPotential_of_one_lt_abs hκ_lo hgt).comp
        (tendsto_add_atTop_nat 1)
      exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hU)).congr fun _ ↦ by
        simp only [Function.comp_def, F, boltzmannWeight_apply, div_one]
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    hF_bound hF_lim
  have hlim_val : ∫ x : ℝ, lim x = 2 := by
    simp only [lim]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioo]
    norm_num
  rw [hlim_val] at hdct
  exact (tendsto_add_atTop_iff_nat 1).mp (hdct.congr fun _ ↦ (partitionFunction_def _ _).symm)

/-- Partition function limits `Z_{2n} → 2` for `κ ∈ {1, m, m²}`. -/
theorem tendsto_partitionFunction_kappa_cases :
    Tendsto (fun n : ℕ ↦ partitionFunction 1 (monomialPotential (2 * n) 1)) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ ↦ partitionFunction 1 (monomialPotential (2 * n) (2 * (n : ℝ))))
      atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ ↦ partitionFunction 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2)))
      atTop (𝓝 2) :=
  ⟨tendsto_partitionFunction_monomial (κ := fun _ ↦ 1) kappa_benchmark_bounds.1.1
      kappa_benchmark_bounds.1.2,
    (tendsto_partitionFunction_monomial (κ := fun m ↦ (m : ℝ)) kappa_benchmark_bounds.2.1.1
      kappa_benchmark_bounds.2.1.2).congr fun _ ↦ by simp [Nat.cast_mul],
    (tendsto_partitionFunction_monomial (κ := fun m ↦ (m : ℝ) ^ 2) kappa_benchmark_bounds.2.2.1
      kappa_benchmark_bounds.2.2.2).congr fun _ ↦ by simp [Nat.cast_mul]⟩

private theorem tendsto_groundStateWavefn_of_pdf {U : ℕ → ℝ → ℝ} {x L : ℝ}
    (h : Tendsto (fun n ↦ boltzmannPdf 1 (U n) x) atTop (𝓝 L)) :
    Tendsto (fun n ↦ groundStateWavefn 1 (U n) x) atTop (𝓝 (Real.sqrt L)) :=
  ((Real.continuous_sqrt.tendsto L).comp h).congr fun _ ↦ (groundStateWavefn_apply _ _ _).symm

/-- Interior pointwise limits for `|x| < 1`: `ρ_*(x) → 1 / 2` and `ρ_*^{1/2}(x) → 1 / √2`. -/
theorem tendsto_boltzmannPdf_and_groundStateWavefn_of_abs_lt_one {κ : ℕ → ℝ}
    (hκ_lo : ∀ n, 1 ≤ n → 1 ≤ κ (2 * n))
    (hκ_hi : ∃ C, ∀ n, 1 ≤ n → κ (2 * n) ≤ C * ((2 * (n : ℝ)) ^ 2))
    {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n : ℕ ↦ boltzmannPdf 1 (monomialPotential (2 * n) (κ (2 * n))) x)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ groundStateWavefn 1 (monomialPotential (2 * n) (κ (2 * n))) x)
      atTop (𝓝 (1 / Real.sqrt 2)) := by
  have hU := tendsto_monomialPotential_of_abs_lt_one (fun n hn ↦ by linarith [hκ_lo n hn]) hκ_hi hx
  have hW : Tendsto (fun n : ℕ ↦ boltzmannWeight 1 (monomialPotential (2 * n) (κ (2 * n))) x)
      atTop (𝓝 1) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-monomialPotential (2 * n) (κ (2 * n)) x))
        atTop (𝓝 1) := by simpa only [neg_zero, Real.exp_zero] using tendsto_rexp hU.neg
    exact hexp.congr fun _ ↦ by simp only [boltzmannWeight_apply, div_one]
  have hρ := (tendsto_div_fn hW (tendsto_partitionFunction_monomial hκ_lo hκ_hi) two_ne_zero).congr
    fun _ ↦ (boltzmannPdf_apply _ _ _).symm
  have hsq : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact ⟨hρ, by rw [← hsq]; exact tendsto_groundStateWavefn_of_pdf hρ⟩

/-- Exterior pointwise limits for `|x| > 1`: `ρ_*(x) → 0` and `ρ_*^{1/2}(x) → 0`. -/
theorem tendsto_boltzmannPdf_and_groundStateWavefn_of_one_lt_abs {κ : ℕ → ℝ}
    (hκ_lo : ∀ n, 1 ≤ n → 1 ≤ κ (2 * n))
    (hκ_hi : ∃ C, ∀ n, 1 ≤ n → κ (2 * n) ≤ C * ((2 * (n : ℝ)) ^ 2))
    {x : ℝ} (hx : 1 < |x|) :
    Tendsto (fun n : ℕ ↦ boltzmannPdf 1 (monomialPotential (2 * n) (κ (2 * n))) x)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ groundStateWavefn 1 (monomialPotential (2 * n) (κ (2 * n))) x)
      atTop (𝓝 0) := by
  have hW : Tendsto (fun n : ℕ ↦ boltzmannWeight 1 (monomialPotential (2 * n) (κ (2 * n))) x)
      atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_monomialPotential_of_one_lt_abs hκ_lo hx))).congr
      fun _ ↦ by simp only [Function.comp_def, boltzmannWeight_apply, div_one]
  have hρ : Tendsto (fun n : ℕ ↦ boltzmannPdf 1 (monomialPotential (2 * n) (κ (2 * n))) x)
      atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_div_fn hW (tendsto_partitionFunction_monomial hκ_lo hκ_hi) two_ne_zero).congr
        fun _ ↦ (boltzmannPdf_apply _ _ _).symm
  exact ⟨hρ, by rw [← Real.sqrt_zero]; exact tendsto_groundStateWavefn_of_pdf hρ⟩

/-- Boundary limits of the stationary density `ρ_*(±1)` for `κ ∈ {1, m, m²}`:
`1 / 2`, `1 / (2 e)`, and `0`. -/
theorem tendsto_boltzmannPdf_abs_one_cases {x : ℝ} (hx : |x| = 1) :
    Tendsto (fun n : ℕ ↦ boltzmannPdf 1 (monomialPotential (2 * n) 1) x) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ boltzmannPdf 1 (monomialPotential (2 * n) (2 * (n : ℝ))) x)
      atTop (𝓝 (1 / (2 * Real.exp 1))) ∧
    Tendsto (fun n : ℕ ↦ boltzmannPdf 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2)) x)
      atTop (𝓝 0) := by
  have hU := tendsto_monomialPotential_abs_one_cases hx
  have hZ := tendsto_partitionFunction_kappa_cases
  refine ⟨?_, ?_, ?_⟩
  · have hW : Tendsto (fun n : ℕ ↦ boltzmannWeight 1 (monomialPotential (2 * n) 1) x)
        atTop (𝓝 1) := by
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-monomialPotential (2 * n) 1 x)) atTop (𝓝 1) := by
        simpa only [neg_zero, Real.exp_zero] using tendsto_rexp hU.1.neg
      exact hexp.congr fun _ ↦ by simp only [boltzmannWeight_apply, div_one]
    exact (tendsto_div_fn hW hZ.1 two_ne_zero).congr fun _ ↦ (boltzmannPdf_apply _ _ _).symm
  · have hW : Tendsto (fun n : ℕ ↦ boltzmannWeight 1 (monomialPotential (2 * n) (2 * (n : ℝ))) x)
        atTop (𝓝 (Real.exp (-1))) :=
      (tendsto_rexp hU.2.1.neg).congr fun _ ↦ by simp only [boltzmannWeight_apply, div_one]
    rw [show (1 : ℝ) / (2 * Real.exp 1) = Real.exp (-1) / 2 by rw [Real.exp_neg]; field_simp]
    exact (tendsto_div_fn hW hZ.2.1 two_ne_zero).congr fun _ ↦ (boltzmannPdf_apply _ _ _).symm
  · have hW : Tendsto
        (fun n : ℕ ↦ boltzmannWeight 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2)) x)
        atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hU.2.2)).congr fun _ ↦ by
        simp only [Function.comp_def, boltzmannWeight_apply, div_one]
    simpa only [zero_div] using
      (tendsto_div_fn hW hZ.2.2 two_ne_zero).congr fun _ ↦ (boltzmannPdf_apply _ _ _).symm

/-- Boundary limits of the ground-state wavefunction `ρ_*^{1/2}(±1)` for `κ ∈ {1, m, m²}`:
`1 / √2`, `1 / √(2 e)`, and `0`. -/
theorem tendsto_groundStateWavefn_abs_one_cases {x : ℝ} (hx : |x| = 1) :
    Tendsto (fun n : ℕ ↦ groundStateWavefn 1 (monomialPotential (2 * n) 1) x)
      atTop (𝓝 (1 / Real.sqrt 2)) ∧
    Tendsto (fun n : ℕ ↦ groundStateWavefn 1 (monomialPotential (2 * n) (2 * (n : ℝ))) x)
      atTop (𝓝 (1 / Real.sqrt (2 * Real.exp 1))) ∧
    Tendsto (fun n : ℕ ↦ groundStateWavefn 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2)) x)
      atTop (𝓝 0) := by
  have hρ := tendsto_boltzmannPdf_abs_one_cases hx
  have h1 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : Real.sqrt (1 / (2 * Real.exp 1)) = 1 / Real.sqrt (2 * Real.exp 1) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact ⟨by rw [← h1]; exact tendsto_groundStateWavefn_of_pdf hρ.1,
    by rw [← h2]; exact tendsto_groundStateWavefn_of_pdf hρ.2.1,
    by rw [← Real.sqrt_zero]; exact tendsto_groundStateWavefn_of_pdf hρ.2.2⟩

/-! ### Part 3: Gradient `∇ ρ_*^{1/2}` at `x = ±1` and Erratum 1 -/

/-- Exact gradient of the ground-state wavefunction for a monomial confining potential:
`(ρ_*^{1/2})'(x) = -(1/2) (κ x^{m-1}) ρ_*^{1/2}(x)` for `m ≥ 1`. -/
theorem deriv_groundStateWavefn_monomial {m : ℕ} (hm : 1 ≤ m) (κ x : ℝ) :
    deriv (groundStateWavefn 1 (monomialPotential m κ)) x =
      -(1 / 2) * (κ * x ^ (m - 1)) * groundStateWavefn 1 (monomialPotential m κ) x := by
  have hU : HasDerivAt (monomialPotential m κ) (κ * x ^ (m - 1)) x := by
    rw [monomialPotential_def]
    have h1 := (hasDerivAt_pow m x).const_mul (κ / (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    convert h1 using 1; field_simp [hm_ne]
  rw [deriv_groundStateWavefn hU.differentiableAt, hU.deriv]; ring

/-- Boundary gradient limits for `κ = 1`: `(ρ_*^{1/2})'(+1) → -1 / (2 √2)` and
`(ρ_*^{1/2})'(-1) → 1 / (2 √2)`. -/
theorem tendsto_deriv_groundStateWavefn_kappa_one_pm_one :
    Tendsto (fun n : ℕ ↦ deriv (groundStateWavefn 1 (monomialPotential (2 * n) 1)) 1)
      atTop (𝓝 (-1 / (2 * Real.sqrt 2))) ∧
    Tendsto (fun n : ℕ ↦ deriv (groundStateWavefn 1 (monomialPotential (2 * n) 1)) (-1))
      atTop (𝓝 (1 / (2 * Real.sqrt 2))) := by
  constructor
  · have hmul : Tendsto (fun n : ℕ ↦
        -(1 / 2 : ℝ) * groundStateWavefn 1 (monomialPotential (2 * n) 1) 1)
        atTop (𝓝 (-1 / (2 * Real.sqrt 2))) := by
      convert (tendsto_groundStateWavefn_abs_one_cases (x := (1 : ℝ)) (by norm_num)).1.const_mul
        (-(1 / 2 : ℝ)) using 2; ring
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [deriv_groundStateWavefn_monomial (by omega : 1 ≤ 2 * n), one_pow]; ring
  · have hmul : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) * groundStateWavefn 1 (monomialPotential (2 * n) 1) (-1))
        atTop (𝓝 (1 / (2 * Real.sqrt 2))) := by
      convert (tendsto_groundStateWavefn_abs_one_cases (x := (-1 : ℝ)) (by norm_num)).1.const_mul
        (1 / 2 : ℝ) using 2; ring
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    rw [deriv_groundStateWavefn_monomial (by omega : 1 ≤ 2 * n), hodd.neg_one_pow]; ring

/-- Boundary gradient divergence for `κ = m`: `(ρ_*^{1/2})'(+1) → -∞` and
`(ρ_*^{1/2})'(-1) → +∞`. -/
theorem tendsto_deriv_groundStateWavefn_kappa_m_pm_one :
    Tendsto (fun n : ℕ ↦
        deriv (groundStateWavefn 1 (monomialPotential (2 * n) (2 * (n : ℝ)))) 1)
      atTop atBot ∧
    Tendsto (fun n : ℕ ↦
        deriv (groundStateWavefn 1 (monomialPotential (2 * n) (2 * (n : ℝ)))) (-1))
      atTop atTop := by
  constructor
  · have hpos := tendsto_atTop_mul_pos tendsto_natCast_atTop_atTop
      (tendsto_groundStateWavefn_abs_one_cases (x := (1 : ℝ)) (by norm_num)).2.1 (by positivity)
    refine (tendsto_neg_atTop_atBot.comp hpos).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_def]
    rw [deriv_groundStateWavefn_monomial (by omega : 1 ≤ 2 * n), one_pow]; ring
  · have hmul := tendsto_atTop_mul_pos tendsto_natCast_atTop_atTop
      (tendsto_groundStateWavefn_abs_one_cases (x := (-1 : ℝ)) (by norm_num)).2.1 (by positivity)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    rw [deriv_groundStateWavefn_monomial (by omega : 1 ≤ 2 * n), hodd.neg_one_pow]; ring

/-- Sharp boundary gradient limit for `κ = m²`: the exponential decay of `ρ_*^{1/2}(±1)` dominates
the polynomial factor `m²`, so `(ρ_*^{1/2})'(±1) → 0` at both endpoints `x = 1` and `x = -1`. -/
theorem tendsto_deriv_groundStateWavefn_kappa_sq_pm_one :
    Tendsto (fun n : ℕ ↦
        deriv (groundStateWavefn 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2))) 1)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
        deriv (groundStateWavefn 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2))) (-1))
      atTop (𝓝 0) := by
  have hcore : Tendsto (fun n : ℕ ↦
      2 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ))) /
        Real.sqrt (partitionFunction 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2))))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
    simpa only [Function.comp_def, zero_div] using tendsto_div_fn hnum
      ((Real.continuous_sqrt.tendsto 2).comp tendsto_partitionFunction_kappa_cases.2.2)
      (Real.sqrt_ne_zero'.mpr two_pos)
  have hwave : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |x| = 1 →
      groundStateWavefn 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2)) x =
        Real.exp (-(n : ℝ)) /
          Real.sqrt (partitionFunction 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2))) := by
    intro n hn x hx
    rw [groundStateWavefn_apply, boltzmannPdf_apply, boltzmannWeight_apply, div_one,
      (monomialPotential_abs_one_cases hn hx).2.2, Real.sqrt_div (Real.exp_pos _).le]
    congr 1; rw [← Real.sqrt_sq (Real.exp_pos (-(n : ℝ))).le, sq, ← Real.exp_add]; congr 2; ring
  have hneg : Tendsto (fun n : ℕ ↦
      -(2 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ))) /
        Real.sqrt (partitionFunction 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2)))))
      atTop (𝓝 0) := by
    simpa only [neg_zero] using hcore.neg
  refine ⟨hneg.congr' ?_, hcore.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [deriv_groundStateWavefn_monomial (by omega : 1 ≤ 2 * n), one_pow,
      hwave n hn 1 (by norm_num)]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    rw [deriv_groundStateWavefn_monomial (by omega : 1 ≤ 2 * n), hwave n hn (-1) (by norm_num),
      hodd.neg_one_pow]; ring

/-- Disproof of the literal `∓∞` boundary gradient claim for `κ = m²`: the gradient converges
to `0` at both `x = 1` and `x = -1`, so it diverges to neither `-∞` at `+1` nor `+∞` at `-1`. -/
theorem eq8_literal_kappa_sq_false :
    ¬ Tendsto (fun n : ℕ ↦
        deriv (groundStateWavefn 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2))) 1)
      atTop atBot ∧
    ¬ Tendsto (fun n : ℕ ↦
        deriv (groundStateWavefn 1 (monomialPotential (2 * n) ((2 * (n : ℝ)) ^ 2))) (-1))
      atTop atTop :=
  ⟨not_tendsto_atBot_of_tendsto_nhds tendsto_deriv_groundStateWavefn_kappa_sq_pm_one.1,
    not_tendsto_atTop_of_tendsto_nhds tendsto_deriv_groundStateWavefn_kappa_sq_pm_one.2⟩

/-! ### Part 4: Pointwise limits of `𝒱_m(x)` for `κ = m²` -/

/-- For `κ = m²` and any interior point `|x| < 1`, the induced superharmonic double-well potential
converges pointwise to `0` along even `m = 2 n`. -/
theorem tendsto_superharmonicPotential_kappa_sq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n : ℕ ↦ superharmonicPotential (2 * n) ((2 * (n : ℝ)) ^ 2) x) atTop (𝓝 0) := by
  by_cases hx0 : x = 0
  · subst hx0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (superharmonicPotential_zero (by omega : 3 ≤ 2 * n) _).symm
  · have hxa : 0 < |x| := abs_pos.mpr hx0
    have hr1 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
    have h41 : |x| ^ 4 < 1 := by
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    have hcomb : Tendsto (fun n : ℕ ↦
        (4 / |x| ^ 2) * ((n : ℝ) ^ 4 * (|x| ^ 4) ^ n) -
          (4 / |x| ^ 2) * ((n : ℝ) ^ 3 * (|x| ^ 2) ^ n) +
          (2 / |x| ^ 2) * ((n : ℝ) ^ 2 * (|x| ^ 2) ^ n)) atTop (𝓝 0) := by
      have h4 := (tendsto_nat_pow_mul_const_pow_zero 4 (pow_nonneg hxa.le 4) h41).const_mul
        (4 / |x| ^ 2)
      have h3 := (tendsto_nat_pow_mul_const_pow_zero 3 (sq_nonneg |x|) hr1).const_mul
        (4 / |x| ^ 2)
      have h2 := (tendsto_nat_pow_mul_const_pow_zero 2 (sq_nonneg |x|) hr1).const_mul
        (2 / |x| ^ 2)
      simpa only [mul_zero, sub_zero, add_zero] using (h4.sub h3).add h2
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have he1 : Even (2 * (2 * n) - 2) := ⟨2 * n - 1, by omega⟩
    have he2 : Even (2 * n - 2) := ⟨n - 1, by omega⟩
    rw [superharmonicPotential_eq_poly (by omega : 2 ≤ 2 * n), ← he1.pow_abs, ← he2.pow_abs]
    have hp1 : |x| ^ (2 * (2 * n) - 2) = (|x| ^ 4) ^ n / |x| ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hxa.ne'), ← pow_add, ← pow_mul]; congr 1; omega
    have hp2 : |x| ^ (2 * n - 2) = (|x| ^ 2) ^ n / |x| ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hxa.ne'), ← pow_add, ← pow_mul]; congr 1; omega
    rw [hp1, hp2, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hxa.ne']; ring

/-- For `κ = m²` and any `|x| ≥ 1`, the induced superharmonic double-well potential diverges
pointwise to `+∞` along even `m = 2 n`. -/
theorem tendsto_superharmonicPotential_kappa_sq_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    Tendsto (fun n : ℕ ↦ superharmonicPotential (2 * n) ((2 * (n : ℝ)) ^ 2) x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop two_pos)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have he1 : Even (2 * n - 2) := ⟨n - 1, by omega⟩
  rw [superharmonicPotential_apply, ← he1.pow_abs, ← (even_two_mul n).pow_abs, Nat.cast_mul,
    Nat.cast_ofNat, show (2 * (n : ℝ)) ^ 2 / 2 = 2 * (n : ℝ) ^ 2 by ring]
  have hp1 : (1 : ℝ) ≤ |x| ^ (2 * n - 2) := one_le_pow₀ hx
  have hp2 : (1 : ℝ) ≤ |x| ^ (2 * n) := one_le_pow₀ hx
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbr : 1 ≤ 2 * (n : ℝ) ^ 2 * |x| ^ (2 * n) - (2 * (n : ℝ) - 1) := by
    nlinarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2) hp2]
  have h1 : 2 * (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 * |x| ^ (2 * n - 2) :=
    le_mul_of_one_le_right (by positivity) hp1
  exact h1.trans (le_mul_of_one_le_right (by positivity) hbr)

/-! ### Part 5: Location of minima `|x_min|` -/

/-- Algebraic equivalence between the polynomial-coefficient formula
`((b / (2 a)) · (m - 2) / (m - 1))^{1 / m}` and `minLocation m κ`, where `a = κ² / 4` and
`b = κ (m - 1) / 2`. -/
theorem minLocation_eq_ab_formula {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : κ ≠ 0) :
    let a := κ ^ 2 / 4
    let b := κ * ((m : ℝ) - 1) / 2
    ((b / (2 * a)) * (((m : ℝ) - 2) / ((m : ℝ) - 1))) ^ ((1 : ℝ) / (m : ℝ)) =
      minLocation m κ := by
  intro a b; rw [minLocation_def]; congr 1
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  simp only [a, b]; field_simp [hκ, hm1]; ring

/-- Ordering of `|x_min|` relative to `1` for `m ≥ 4`: strictly outside `[-1, 1]` for `κ = 1`,
and strictly inside `(-1, 1)` for `κ = m` and `κ = m²`. -/
theorem minLocation_order_cases {m : ℕ} (hm : 4 ≤ m) :
    1 < minLocation m 1 ∧ minLocation m (m : ℝ) < 1 ∧ minLocation m ((m : ℝ) ^ 2) < 1 := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnum : (0 : ℝ) ≤ (m : ℝ) - 2 := by linarith
  simp only [minLocation_def, div_one]
  exact ⟨Real.one_lt_rpow (by linarith) (by positivity),
    Real.rpow_lt_one (by positivity) (by rw [div_lt_one (by linarith)]; linarith) (by positivity),
    Real.rpow_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; nlinarith)
      (by positivity)⟩

/-- For all `m ≥ 2`, `m^{1 / m} > 1`, and `m^{1 / m} → 1` as `m → ∞`. -/
theorem one_lt_rpow_inv_self_and_tendsto :
    (∀ m : ℕ, 2 ≤ m → 1 < (m : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((1 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact Real.one_lt_rpow (by linarith) (by positivity)
  · have hexp : Tendsto (fun m : ℕ ↦ Real.exp (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      simpa only [Real.exp_zero] using tendsto_rexp tendsto_log_div_nat_zero
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [Real.rpow_def_of_pos hm_pos, mul_one_div]

/-! ### Part 6: Large-`m` asymptotics of `|x_min|`, `Δ`, `δ`, and Erratum 2 -/

/-- Exact exponential representation of the minimum location:
`|x_min| = exp ((1 / m) (log (m / κ) + log (1 - 2 / m)))` for `m ≥ 3` and `κ > 0`. -/
theorem minLocation_eq_exp {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    minLocation m κ =
      Real.exp ((1 / (m : ℝ)) * (Real.log ((m : ℝ) / κ) + Real.log (1 - 2 / (m : ℝ)))) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h12 : 0 < 1 - 2 / (m : ℝ) := by rw [sub_pos, div_lt_one hm_pos]; linarith
  have hfac : ((m : ℝ) - 2) / κ = ((m : ℝ) / κ) * (1 - 2 / (m : ℝ)) := by
    field_simp [hm_pos.ne', hκ.ne']
  rw [minLocation_def, Real.rpow_def_of_pos (div_pos (by linarith) hκ), hfac,
    Real.log_mul (div_pos hm_pos hκ).ne' h12.ne', mul_comm]

/-- Convergence `|x_min| → 1` as `m → ∞` for `κ ∈ {1, m, m²}`. -/
theorem tendsto_minLocation_kappa_cases :
    Tendsto (fun m : ℕ ↦ minLocation m 1) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ ↦ minLocation m (m : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ ↦ minLocation m ((m : ℝ) ^ 2)) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (tendsto_exp_minLocation_one 1).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    rw [minLocation_eq_exp hm one_pos, div_one, one_mul]
  · refine (tendsto_exp_minLocation_one 0).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [minLocation_eq_exp hm hm_pos, div_self hm_pos.ne', Real.log_one, zero_mul]
  · refine (tendsto_exp_minLocation_one (-1)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [minLocation_eq_exp hm (sq_pos_of_pos hm_pos),
      show (m : ℝ) / (m : ℝ) ^ 2 = ((m : ℝ))⁻¹ by field_simp [hm_pos.ne'], Real.log_inv]
    congr 1; ring

/-- Sharp `o(m⁻²)` asymptotic expansions of `|x_min|` for `κ ∈ {1, m, m²}`. -/
theorem tendsto_minLocation_expansion_cases :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        (minLocation m 1 - (1 + Real.log ((m : ℝ) / 1) / (m : ℝ) - 2 / (m : ℝ) ^ 2 +
          (Real.log ((m : ℝ) / 1)) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        (minLocation m (m : ℝ) - (1 + Real.log ((m : ℝ) / (m : ℝ)) / (m : ℝ) - 2 / (m : ℝ) ^ 2 +
          (Real.log ((m : ℝ) / (m : ℝ))) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        (minLocation m ((m : ℝ) ^ 2) -
          (1 + Real.log ((m : ℝ) / (m : ℝ) ^ 2) / (m : ℝ) - 2 / (m : ℝ) ^ 2 +
            (Real.log ((m : ℝ) / (m : ℝ) ^ 2)) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (tendsto_sq_mul_exp_minLocation_sub 1 1).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    rw [minLocation_eq_exp hm one_pos, div_one]; ring_nf
  · refine (tendsto_sq_mul_exp_minLocation_sub 1 0).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [minLocation_eq_exp hm hm_pos, div_self hm_pos.ne', Real.log_one]; ring_nf
  · refine (tendsto_sq_mul_exp_minLocation_sub 1 (-1)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [minLocation_eq_exp hm (sq_pos_of_pos hm_pos),
      show (m : ℝ) / (m : ℝ) ^ 2 = ((m : ℝ))⁻¹ by field_simp [hm_pos.ne'], Real.log_inv]
    ring_nf

private theorem signedDeviation_log_isEquivalent {κ : ℕ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hexp : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 *
        (minLocation m (κ m) -
          (1 + s * Real.log (m : ℝ) / (m : ℝ) - 2 / (m : ℝ) ^ 2 +
            (Real.log (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 0)) :
    (fun m : ℕ ↦ signedDeviation m (κ m)) ~[atTop]
      (fun m : ℕ ↦ -(s * Real.log (m : ℝ) / (m : ℝ))) := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine isEquivalent_of_tendsto_div ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hs_ne hlog_pos.ne') hm_pos.ne')
  · have hinv_mlog : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) * Real.log (m : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mul_atTop_nat tendsto_natCast_atTop_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have htot : Tendsto (fun m : ℕ ↦
        1 + (1 / s) * (1 / ((m : ℝ) * Real.log (m : ℝ))) *
            ((m : ℝ) ^ 2 * (minLocation m (κ m) -
              (1 + s * Real.log (m : ℝ) / (m : ℝ) - 2 / (m : ℝ) ^ 2 +
                (Real.log (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2)))) -
          (2 / s) * (1 / ((m : ℝ) * Real.log (m : ℝ))) +
          (1 / (2 * s)) * (Real.log (m : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero, sub_zero] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add ((hinv_mlog.const_mul (1 / s)).mul hexp)).sub
          (hinv_mlog.const_mul (2 / s))).add (tendsto_log_div_nat_zero.const_mul (1 / (2 * s)))
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    rw [signedDeviation_def]; field_simp [hm_pos.ne', hlog_pos.ne', hs_ne]; ring

/-- Leading asymptotics for `κ = 1`: `δ(m) ~ -log m / m` and `Δ(m) ~ log m / m`. -/
theorem signedDeviation_and_boundaryDistance_kappa_one :
    ((fun m : ℕ ↦ signedDeviation m 1) ~[atTop] (fun m : ℕ ↦ -(Real.log (m : ℝ) / (m : ℝ)))) ∧
    ((fun m : ℕ ↦ boundaryDistance m 1) ~[atTop] (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ))) := by
  have hδ : (fun m : ℕ ↦ signedDeviation m 1) ~[atTop]
      (fun m : ℕ ↦ -(Real.log (m : ℝ) / (m : ℝ))) :=
    (signedDeviation_log_isEquivalent (κ := fun _ ↦ 1) (s := 1) (Or.inl rfl)
      (tendsto_minLocation_expansion_cases.1.congr fun _ ↦ by
        simp only [div_one, one_mul])).congr_right
      (Filter.Eventually.of_forall fun _ ↦ by simp only [one_mul])
  refine ⟨hδ, (hδ.neg.congr_right (Filter.Eventually.of_forall fun _ ↦ neg_neg _)).congr_left ?_⟩
  filter_upwards [eventually_ge_atTop 4] with m hm
  rw [boundaryDistance_def, signedDeviation_def, abs_of_neg]
  linarith [(minLocation_order_cases hm).1]

/-- Sharp leading asymptotics for `κ = m`: `δ(m) ~ 2 / m²` and `Δ(m) ~ 2 / m²`. -/
theorem signedDeviation_and_boundaryDistance_kappa_m :
    ((fun m : ℕ ↦ signedDeviation m (m : ℝ)) ~[atTop] (fun m : ℕ ↦ 2 / (m : ℝ) ^ 2)) ∧
    ((fun m : ℕ ↦ boundaryDistance m (m : ℝ)) ~[atTop] (fun m : ℕ ↦ 2 / (m : ℝ) ^ 2)) := by
  have hδ : (fun m : ℕ ↦ signedDeviation m (m : ℝ)) ~[atTop] (fun m : ℕ ↦ 2 / (m : ℝ) ^ 2) := by
    refine isEquivalent_of_tendsto_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      positivity
    · have hscaled : Tendsto (fun m : ℕ ↦
          1 - (1 / 2 : ℝ) * ((m : ℝ) ^ 2 *
            (minLocation m (m : ℝ) -
              (1 + Real.log ((m : ℝ) / (m : ℝ)) / (m : ℝ) - 2 / (m : ℝ) ^ 2 +
                (Real.log ((m : ℝ) / (m : ℝ))) ^ 2 / (2 * (m : ℝ) ^ 2))))) atTop (𝓝 1) := by
        simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_minLocation_expansion_cases.2.1.const_mul (1 / 2 : ℝ))
      refine hscaled.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [signedDeviation_def, div_self hm_pos.ne', Real.log_one]
      field_simp [hm_pos.ne']; ring
  refine ⟨hδ, hδ.congr_left ?_⟩
  filter_upwards [eventually_ge_atTop 4] with m hm
  rw [boundaryDistance_def, signedDeviation_def, abs_of_pos]
  linarith [(minLocation_order_cases hm).2.1]

/-- Disproof of the literal `1 / m²` leading asymptotic for `δ(m)` and `Δ(m)` at `κ = m`: the true
coefficient is `2`, not `1`. -/
theorem eq11_kappa_m_literal_one_over_m_sq_false :
    ¬ ((fun m : ℕ ↦ signedDeviation m (m : ℝ)) ~[atTop] (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2)) ∧
    ¬ ((fun m : ℕ ↦ boundaryDistance m (m : ℝ)) ~[atTop] (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2)) := by
  have hnot : ¬ ((fun m : ℕ ↦ (2 : ℝ) / (m : ℝ) ^ 2) ~[atTop] (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2)) := by
    intro heq
    have h1 := tendsto_div_of_isEquivalent (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      positivity) heq
    have h2 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) / (m : ℝ) ^ 2) / (1 / (m : ℝ) ^ 2)) atTop (𝓝 2) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    have := tendsto_nhds_unique h1 h2; norm_num at this
  exact ⟨fun h ↦ hnot (signedDeviation_and_boundaryDistance_kappa_m.1.symm.trans h),
    fun h ↦ hnot (signedDeviation_and_boundaryDistance_kappa_m.2.symm.trans h)⟩

/-- Leading asymptotics for `κ = m²`: `δ(m) ~ log m / m` and `Δ(m) ~ log m / m`. -/
theorem signedDeviation_and_boundaryDistance_kappa_sq :
    ((fun m : ℕ ↦ signedDeviation m ((m : ℝ) ^ 2)) ~[atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ))) ∧
    ((fun m : ℕ ↦ boundaryDistance m ((m : ℝ) ^ 2)) ~[atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ))) := by
  have hδ : (fun m : ℕ ↦ signedDeviation m ((m : ℝ) ^ 2)) ~[atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) :=
    (signedDeviation_log_isEquivalent (κ := fun m ↦ (m : ℝ) ^ 2) (s := -1) (Or.inr rfl)
      (by
        refine tendsto_minLocation_expansion_cases.2.2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        rw [show (m : ℝ) / (m : ℝ) ^ 2 = ((m : ℝ))⁻¹ by field_simp [hm_pos.ne'], Real.log_inv]
        ring)).congr_right (Filter.Eventually.of_forall fun _ ↦ by ring)
  refine ⟨hδ, hδ.congr_left ?_⟩
  filter_upwards [eventually_ge_atTop 4] with m hm
  rw [boundaryDistance_def, signedDeviation_def, abs_of_pos]
  linarith [(minLocation_order_cases hm).2.2]

/-! ### Part 7: Well depth, `|x_min|⁻²` expansion, variability near `±1`, and Errata 3–4 -/

private theorem minLocation_pow_eq {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    minLocation m κ ^ m = ((m : ℝ) - 2) / κ := by
  rw [minLocation_def]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos (by linarith) hκ).le,
    one_div_mul_cancel hm_ne, Real.rpow_one]

/-- Exact well-depth identities for `m ≥ 3` and `κ > 0`:
`𝒱(|x_min|) = -(m κ / 4) |x_min|^{m - 2} = -(m (m - 2) / 4) / |x_min|²`. -/
theorem superharmonicPotential_minLocation_eq {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    superharmonicPotential m κ (minLocation m κ) =
      -((m : ℝ) * κ / 4) * minLocation m κ ^ (m - 2) ∧
    superharmonicPotential m κ (minLocation m κ) =
      -((m : ℝ) * ((m : ℝ) - 2) / 4) / (minLocation m κ) ^ 2 := by
  have h1 : superharmonicPotential m κ (minLocation m κ) =
      -((m : ℝ) * κ / 4) * minLocation m κ ^ (m - 2) := by
    rw [superharmonicPotential_apply, minLocation_pow_eq hm hκ]; field_simp [hκ.ne']; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hpos : 0 < minLocation m κ := by
    rw [minLocation_def]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact Real.rpow_pos_of_pos (div_pos (by linarith) hκ) _
  have hmul : minLocation m κ ^ (m - 2) * minLocation m κ ^ 2 = ((m : ℝ) - 2) / κ := by
    rw [← pow_add, show m - 2 + 2 = m by omega, minLocation_pow_eq hm hκ]
  rw [eq_div_iff (pow_ne_zero 2 hpos.ne')]
  calc -((m : ℝ) * κ / 4) * minLocation m κ ^ (m - 2) * minLocation m κ ^ 2
      = -((m : ℝ) * κ / 4) * (minLocation m κ ^ (m - 2) * minLocation m κ ^ 2) := by ring
    _ = -((m : ℝ) * κ / 4) * (((m : ℝ) - 2) / κ) := by rw [hmul]
    _ = -((m : ℝ) * ((m : ℝ) - 2) / 4) := by field_simp [hκ.ne']

private theorem well_depth_isEquivalent_of_tendsto_one {κ : ℕ → ℝ}
    (hκ : ∀ᶠ m : ℕ in atTop, 0 < κ m)
    (hlim : Tendsto (fun m : ℕ ↦ minLocation m (κ m)) atTop (𝓝 1)) :
    (fun m : ℕ ↦ superharmonicPotential m (κ m) (minLocation m (κ m))) ~[atTop]
      (fun m : ℕ ↦ -((m : ℝ) ^ 2 / 4)) := by
  refine isEquivalent_of_tendsto_div ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact neg_ne_zero.mpr (by positivity)
  · have h12 : Tendsto (fun m : ℕ ↦ 1 - 2 / (m : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hrat : Tendsto (fun m : ℕ ↦ (1 - 2 / (m : ℝ)) / (minLocation m (κ m)) ^ 2)
        atTop (𝓝 1) := by
      simpa only [one_pow, div_one] using tendsto_div_fn h12 (hlim.pow 2) (by norm_num)
    refine hrat.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hκ] with m hm hκm
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [(superharmonicPotential_minLocation_eq hm hκm).2]
    field_simp [hm_ne]

/-- Universal well-depth asymptotic `𝒱(|x_min|) ~ -m² / 4` across `κ ∈ {1, m, m²}`. -/
theorem superharmonicPotential_minLocation_isEquivalent_cases :
    ((fun m : ℕ ↦ superharmonicPotential m 1 (minLocation m 1)) ~[atTop]
      (fun m : ℕ ↦ -((m : ℝ) ^ 2 / 4))) ∧
    ((fun m : ℕ ↦ superharmonicPotential m (m : ℝ) (minLocation m (m : ℝ))) ~[atTop]
      (fun m : ℕ ↦ -((m : ℝ) ^ 2 / 4))) ∧
    ((fun m : ℕ ↦ superharmonicPotential m ((m : ℝ) ^ 2) (minLocation m ((m : ℝ) ^ 2))) ~[atTop]
      (fun m : ℕ ↦ -((m : ℝ) ^ 2 / 4))) :=
  ⟨well_depth_isEquivalent_of_tendsto_one (Filter.Eventually.of_forall fun _ ↦ one_pos)
      tendsto_minLocation_kappa_cases.1,
    well_depth_isEquivalent_of_tendsto_one
      (by filter_upwards [eventually_ge_atTop 1] with m hm; exact_mod_cast hm)
      tendsto_minLocation_kappa_cases.2.1,
    well_depth_isEquivalent_of_tendsto_one
      (by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        positivity)
      tendsto_minLocation_kappa_cases.2.2⟩

/-- Exact exponential form of `|x_min|⁻²`:
`|x_min|⁻² = exp ((-2 / m) (log (m / κ) + log (1 - 2 / m)))` for `m ≥ 3` and `κ > 0`. -/
theorem minLocation_sq_inv_eq_exp {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    ((minLocation m κ) ^ 2)⁻¹ =
      Real.exp ((-2 / (m : ℝ)) * (Real.log ((m : ℝ) / κ) + Real.log (1 - 2 / (m : ℝ)))) := by
  rw [minLocation_eq_exp hm hκ, sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring

/-- Sharp repaired `o(m⁻²)` expansions of `|x_min|⁻²` for `κ ∈ {1, m, m²}` (with coefficient `2`,
not `2 / 2`, on `log²(m / κ) / m²`). -/
theorem tendsto_minLocation_sq_inv_expansion_cases :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * ((minLocation m 1) ^ 2)⁻¹ -
        (m : ℝ) ^ 2 * (1 - 2 * Real.log ((m : ℝ) / 1) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
          2 * (Real.log ((m : ℝ) / 1)) ^ 2 / (m : ℝ) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * ((minLocation m (m : ℝ)) ^ 2)⁻¹ -
        (m : ℝ) ^ 2 * (1 - 2 * Real.log ((m : ℝ) / (m : ℝ)) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
          2 * (Real.log ((m : ℝ) / (m : ℝ))) ^ 2 / (m : ℝ) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * ((minLocation m ((m : ℝ) ^ 2)) ^ 2)⁻¹ -
        (m : ℝ) ^ 2 * (1 - 2 * Real.log ((m : ℝ) / (m : ℝ) ^ 2) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
          2 * (Real.log ((m : ℝ) / (m : ℝ) ^ 2)) ^ 2 / (m : ℝ) ^ 2)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (tendsto_sq_mul_exp_minLocation_sub (-2) 1).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    rw [minLocation_sq_inv_eq_exp hm one_pos, div_one]; ring_nf
  · refine (tendsto_sq_mul_exp_minLocation_sub (-2) 0).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [minLocation_sq_inv_eq_exp hm hm_pos, div_self hm_pos.ne', Real.log_one]; ring_nf
  · refine (tendsto_sq_mul_exp_minLocation_sub (-2) (-1)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [minLocation_sq_inv_eq_exp hm (sq_pos_of_pos hm_pos),
      show (m : ℝ) / (m : ℝ) ^ 2 = ((m : ℝ))⁻¹ by field_simp [hm_pos.ne'], Real.log_inv]
    ring_nf

private theorem eq14_literal_err_of_expansion {κ : ℕ → ℝ}
    (hlog_sq : ∀ᶠ m : ℕ in atTop, (Real.log ((m : ℝ) / κ m)) ^ 2 = (Real.log (m : ℝ)) ^ 2)
    (hexp : Tendsto (fun m : ℕ ↦
        (m : ℝ) ^ 2 * ((minLocation m (κ m)) ^ 2)⁻¹ -
          (m : ℝ) ^ 2 * (1 - 2 * Real.log ((m : ℝ) / κ m) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
            2 * (Real.log ((m : ℝ) / κ m)) ^ 2 / (m : ℝ) ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦
        ((m : ℝ) ^ 2 / (Real.log (m : ℝ)) ^ 2) *
          (((minLocation m (κ m)) ^ 2)⁻¹ -
            (1 - 2 * Real.log ((m : ℝ) / κ m) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
              2 * (Real.log ((m : ℝ) / κ m)) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 1) := by
  have hlog2 : Tendsto (fun m : ℕ ↦ 1 / (Real.log (m : ℝ)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hprod : Tendsto (fun m : ℕ ↦
      (1 / (Real.log (m : ℝ)) ^ 2) *
        ((m : ℝ) ^ 2 * ((minLocation m (κ m)) ^ 2)⁻¹ -
          (m : ℝ) ^ 2 * (1 - 2 * Real.log ((m : ℝ) / κ m) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
            2 * (Real.log ((m : ℝ) / κ m)) ^ 2 / (m : ℝ) ^ 2)) + 1) atTop (𝓝 1) := by
    simpa only [mul_zero, zero_add] using (hlog2.mul hexp).add (tendsto_const_nhds (x := (1 : ℝ)))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hlog_sq] with m hm hls
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  field_simp [hm_pos.ne', hlog_pos.ne']; rw [hls]; ring

/-- Disproof of the literal `+ 2 log²(m/κ) / (2 m²)` term in the `|x_min|⁻²` expansion for
`κ = 1` and `κ = m²`: the error normalized by `(log m / m)²` converges to `1`, not `0`. -/
theorem eq14_literal_last_term_err_cases :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2 / (Real.log (m : ℝ)) ^ 2) *
        (((minLocation m 1) ^ 2)⁻¹ -
          (1 - 2 * Real.log ((m : ℝ) / 1) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
            2 * (Real.log ((m : ℝ) / 1)) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2 / (Real.log (m : ℝ)) ^ 2) *
        (((minLocation m ((m : ℝ) ^ 2)) ^ 2)⁻¹ -
          (1 - 2 * Real.log ((m : ℝ) / (m : ℝ) ^ 2) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
            2 * (Real.log ((m : ℝ) / (m : ℝ) ^ 2)) ^ 2 / (2 * (m : ℝ) ^ 2)))) atTop (𝓝 1) :=
  ⟨eq14_literal_err_of_expansion (Filter.Eventually.of_forall fun _ ↦ by rw [div_one])
      tendsto_minLocation_sq_inv_expansion_cases.1,
    eq14_literal_err_of_expansion
      (by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        rw [show (m : ℝ) / (m : ℝ) ^ 2 = ((m : ℝ))⁻¹ by field_simp [hm_ne], Real.log_inv, neg_sq])
      tendsto_minLocation_sq_inv_expansion_cases.2.2⟩

/-- Sharp `m⁻²` limit `m² (|x_min|⁻² - 1) → 4` for `κ = m`, refuting the literal `1 + 2 / m²`
asymptotic. -/
theorem eq14_kappa_m_sharp_and_literal_false :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (((minLocation m (m : ℝ)) ^ 2)⁻¹ - 1)) atTop (𝓝 4) ∧
    ¬ ((fun m : ℕ ↦ ((minLocation m (m : ℝ)) ^ 2)⁻¹ - 1) ~[atTop]
        (fun m : ℕ ↦ 2 / (m : ℝ) ^ 2)) := by
  have h4 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (((minLocation m (m : ℝ)) ^ 2)⁻¹ - 1))
      atTop (𝓝 4) := by
    have h : Tendsto (fun m : ℕ ↦
        ((m : ℝ) ^ 2 * ((minLocation m (m : ℝ)) ^ 2)⁻¹ -
          (m : ℝ) ^ 2 * (1 - 2 * Real.log ((m : ℝ) / (m : ℝ)) / (m : ℝ) + 4 / (m : ℝ) ^ 2 +
            2 * (Real.log ((m : ℝ) / (m : ℝ))) ^ 2 / (m : ℝ) ^ 2)) + 4) atTop (𝓝 4) := by
      simpa only [zero_add] using
        tendsto_minLocation_sq_inv_expansion_cases.2.1.add (tendsto_const_nhds (x := (4 : ℝ)))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_self hm_pos.ne', Real.log_one]; field_simp [hm_pos.ne']; ring
  refine ⟨h4, fun heq ↦ ?_⟩
  have h1 := tendsto_div_of_isEquivalent (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity) heq
  have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * (((minLocation m (m : ℝ)) ^ 2)⁻¹ - 1))
      atTop (𝓝 2) := by
    have hmul : Tendsto (fun m : ℕ ↦ 2 * ((((minLocation m (m : ℝ)) ^ 2)⁻¹ - 1) /
        (2 / (m : ℝ) ^ 2))) atTop (𝓝 2) := by simpa only [mul_one] using h1.const_mul (2 : ℝ)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
  have := tendsto_nhds_unique h4 h2; norm_num at this

/-- Exact boundary value `𝒱_m(1) = (m² / 2) (m² / 2 - (m - 1))` and leading asymptotic
`𝒱_m(1) ~ m⁴ / 4` for `κ = m²`. -/
theorem superharmonicPotential_kappa_sq_at_one_and_isEquivalent :
    (∀ m : ℕ, superharmonicPotential m ((m : ℝ) ^ 2) 1 =
      ((m : ℝ) ^ 2 / 2) * ((m : ℝ) ^ 2 / 2 - ((m : ℝ) - 1))) ∧
    ((fun m : ℕ ↦ superharmonicPotential m ((m : ℝ) ^ 2) 1) ~[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ 4 / 4)) := by
  have hexact : ∀ m : ℕ, superharmonicPotential m ((m : ℝ) ^ 2) 1 =
      ((m : ℝ) ^ 2 / 2) * ((m : ℝ) ^ 2 / 2 - ((m : ℝ) - 1)) := fun _ ↦ by
    simp only [superharmonicPotential_apply, one_pow, mul_one]
  refine ⟨hexact, isEquivalent_of_tendsto_div ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  · have h1 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have htot : Tendsto (fun m : ℕ ↦ 1 - 2 / (m : ℝ) + 2 / (m : ℝ) ^ 2) atTop (𝓝 1) := by
      simpa only [sub_zero, add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [hexact]; field_simp [hm_ne]; ring

/-- Leading asymptotic of the superharmonic potential at the inner edge `x_min - Δ = 1 - 2 Δ`
for `κ = m²`: `𝒱_m(1 - 2 Δ) ~ -m / 2`. -/
theorem superharmonicPotential_kappa_sq_at_inner_edge_isEquivalent :
    (fun m : ℕ ↦ superharmonicPotential m ((m : ℝ) ^ 2)
        (1 - 2 * boundaryDistance m ((m : ℝ) ^ 2))) ~[atTop]
      (fun m : ℕ ↦ -((m : ℝ) / 2)) := by
  set Δ : ℕ → ℝ := fun m ↦ boundaryDistance m ((m : ℝ) ^ 2)
  set y : ℕ → ℝ := fun m ↦ 1 - 2 * Δ m
  have hΔ0 : Tendsto Δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - minLocation m ((m : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_minLocation_kappa_cases.2.2
    simpa only [Δ, boundaryDistance_def, abs_zero] using h1.abs
  have hy1 : Tendsto y atTop (𝓝 1) := by
    simpa only [y, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hΔ0.const_mul 2)
  have hmΔ_sub_log : Tendsto (fun m : ℕ ↦ (m : ℝ) * Δ m - Real.log (m : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦
        -(1 / (m : ℝ)) * ((m : ℝ) ^ 2 *
          (minLocation m ((m : ℝ) ^ 2) -
            (1 + Real.log ((m : ℝ) / (m : ℝ) ^ 2) / (m : ℝ) - 2 / (m : ℝ) ^ 2 +
              (Real.log ((m : ℝ) / (m : ℝ) ^ 2)) ^ 2 / (2 * (m : ℝ) ^ 2)))) +
          2 / (m : ℝ) - (1 / 2 : ℝ) * (Real.log (m : ℝ) ^ 2 / (m : ℝ))) atTop (𝓝 0) := by
      have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have h2m := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [neg_zero, zero_mul, mul_zero, add_zero, sub_zero] using
        ((hinv.neg.mul tendsto_minLocation_expansion_cases.2.2).add h2m).sub
          ((tendsto_log_pow_div_nat_zero 2).const_mul (1 / 2 : ℝ))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hΔ_eq : Δ m = 1 - minLocation m ((m : ℝ) ^ 2) := by
      rw [show Δ m = boundaryDistance m ((m : ℝ) ^ 2) from rfl, boundaryDistance_def, abs_of_pos]
      linarith [(minLocation_order_cases hm).2.2]
    rw [hΔ_eq, show (m : ℝ) / (m : ℝ) ^ 2 = ((m : ℝ))⁻¹ by field_simp [hm_pos.ne'], Real.log_inv]
    field_simp [hm_pos.ne']; ring
  have hm_sq_y_pow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * y m ^ m) atTop (𝓝 1) := by
    have hmΔ_sq : Tendsto (fun m : ℕ ↦ (m : ℝ) * Δ m ^ 2) atTop (𝓝 0) := by
      have hrat := tendsto_div_of_isEquivalent (by
        filter_upwards [eventually_ge_atTop 2] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m))) hm_pos).ne')
        signedDeviation_and_boundaryDistance_kappa_sq.2
      have hprod : Tendsto (fun m : ℕ ↦
          (Δ m / (Real.log (m : ℝ) / (m : ℝ))) ^ 2 * (Real.log (m : ℝ) ^ 2 / (m : ℝ)))
          atTop (𝓝 0) := by
        simpa only [one_pow, mul_zero] using (hrat.pow 2).mul (tendsto_log_pow_div_nat_zero 2)
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      field_simp [hm_pos.ne', hlog_pos.ne']
    have hlog_err : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log (y m) + 2 * (m : ℝ) * Δ m)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hmΔ_sq.const_mul 8)
      filter_upwards [eventually_ge_atTop 4,
        (hΔ0.const_mul 2).eventually (Iic_mem_nhds (by norm_num : 2 * (0 : ℝ) < 1 / 2))]
        with m hm h2Δ
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlb := log_one_sub_bounds h2Δ
      rw [Real.norm_eq_abs, show (m : ℝ) * Real.log (y m) + 2 * (m : ℝ) * Δ m =
        (m : ℝ) * (Real.log (y m) + 2 * Δ m) by ring, abs_mul, abs_of_pos hm_pos]
      have habs : |Real.log (y m) + 2 * Δ m| ≤ 8 * Δ m ^ 2 := by
        rw [abs_le]; simp only [y]; constructor <;> nlinarith
      nlinarith
    have hsub : Tendsto (fun m : ℕ ↦
        ((m : ℝ) * Real.log (y m) + 2 * (m : ℝ) * Δ m) - 2 * ((m : ℝ) * Δ m - Real.log (m : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hlog_err.sub (hmΔ_sub_log.const_mul 2)
    have hexp : Tendsto (fun m : ℕ ↦ Real.exp ((m : ℝ) * Real.log (y m) + 2 * Real.log (m : ℝ)))
        atTop (𝓝 1) := by
      simpa only [Real.exp_zero] using tendsto_rexp (hsub.congr fun _ ↦ by ring)
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hy1.eventually (Ioi_mem_nhds zero_lt_one)] with m hm hym
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [Real.exp_add, show (m : ℝ) * Real.log (y m) = Real.log (y m) * (m : ℝ) by ring,
      ← Real.rpow_def_of_pos hym, Real.rpow_natCast,
      show 2 * Real.log (m : ℝ) = Real.log (m : ℝ) * ((2 : ℕ) : ℝ) by simp [mul_comm],
      ← Real.rpow_def_of_pos hm_pos, Real.rpow_natCast, mul_comm]
  refine isEquivalent_of_tendsto_div ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact neg_ne_zero.mpr (by positivity)
  · have hfac : Tendsto (fun m : ℕ ↦
        (1 / y m ^ 2) * ((m : ℝ) ^ 2 * y m ^ m) *
          (1 - 1 / (m : ℝ) - ((m : ℝ) ^ 2 * y m ^ m) / (2 * (m : ℝ)))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / y m ^ 2) atTop (𝓝 1) := by
        simpa only [one_pow, div_one] using
          tendsto_div_fn (tendsto_const_nhds (x := (1 : ℝ))) (hy1.pow 2) (by norm_num)
      have h1m := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have h3 := hm_sq_y_pow.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)
      simpa only [mul_one, sub_zero] using
        (h1.mul hm_sq_y_pow).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub h1m).sub h3)
    refine hfac.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hy1.eventually (Ioi_mem_nhds zero_lt_one)] with m hm hym
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [superharmonicPotential_apply]
    have hy_sub : y m ^ (m - 2) = y m ^ m / y m ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 hym.ne') (by rw [← pow_add, show m - 2 + 2 = m by omega])
    change (1 / y m ^ 2) * ((m : ℝ) ^ 2 * y m ^ m) *
        (1 - 1 / (m : ℝ) - ((m : ℝ) ^ 2 * y m ^ m) / (2 * (m : ℝ))) =
      ((m : ℝ) ^ 2 / 2 * y m ^ (m - 2) * ((m : ℝ) ^ 2 / 2 * y m ^ m - ((m : ℝ) - 1))) /
        -((m : ℝ) / 2)
    rw [hy_sub]; field_simp [hm_ne, hym.ne']; ring

/-- Relative to the well depth `𝒱_m(|x_min|) ~ -m² / 4`, the inner-edge value `𝒱_m(1 - 2 Δ)` is
asymptotically negligible: `𝒱_m(1 - 2 Δ) / 𝒱_m(|x_min|) → 0` for `κ = m²`. -/
theorem tendsto_superharmonicPotential_kappa_sq_inner_edge_div_well_depth :
    Tendsto (fun m : ℕ ↦
        superharmonicPotential m ((m : ℝ) ^ 2) (1 - 2 * boundaryDistance m ((m : ℝ) ^ 2)) /
          superharmonicPotential m ((m : ℝ) ^ 2) (minLocation m ((m : ℝ) ^ 2))) atTop (𝓝 0) := by
  have hnum := tendsto_div_of_isEquivalent (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact neg_ne_zero.mpr (by positivity))
    superharmonicPotential_kappa_sq_at_inner_edge_isEquivalent
  have hden := tendsto_div_of_isEquivalent (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact neg_ne_zero.mpr (by positivity))
    superharmonicPotential_minLocation_isEquivalent_cases.2.2
  have htot : Tendsto (fun m : ℕ ↦
      (superharmonicPotential m ((m : ℝ) ^ 2) (1 - 2 * boundaryDistance m ((m : ℝ) ^ 2)) /
        -((m : ℝ) / 2)) /
      (superharmonicPotential m ((m : ℝ) ^ 2) (minLocation m ((m : ℝ) ^ 2)) /
        -((m : ℝ) ^ 2 / 4)) * (2 / (m : ℝ))) atTop (𝓝 0) := by
    simpa only [div_one, mul_zero] using (tendsto_div_fn hnum hden one_ne_zero).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hV_ne : superharmonicPotential m ((m : ℝ) ^ 2) (minLocation m ((m : ℝ) ^ 2)) ≠ 0 :=
    (superharmonicPotential_minLocation_neg hm (sq_pos_of_pos hm_pos)).ne
  field_simp [hm_pos.ne', hV_ne]; ring

/-- True boundary-layer width `2 Δ ~ 2 log m / m` for `κ = m²`, refuting the literal `2 / m²`
claim. -/
theorem eq15_two_delta_kappa_sq_sharp_and_literal_false :
    ((fun m : ℕ ↦ 2 * boundaryDistance m ((m : ℝ) ^ 2)) ~[atTop]
      (fun m : ℕ ↦ 2 * Real.log (m : ℝ) / (m : ℝ))) ∧
    ¬ ((fun m : ℕ ↦ 2 * boundaryDistance m ((m : ℝ) ^ 2)) ~[atTop]
        (fun m : ℕ ↦ 2 / (m : ℝ) ^ 2)) := by
  have hsharp : (fun m : ℕ ↦ 2 * boundaryDistance m ((m : ℝ) ^ 2)) ~[atTop]
      (fun m : ℕ ↦ 2 * Real.log (m : ℝ) / (m : ℝ)) :=
    ((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ))).mul
      signedDeviation_and_boundaryDistance_kappa_sq.2).congr_right
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  refine ⟨hsharp, fun heq ↦ ?_⟩
  have h1 := tendsto_div_of_isEquivalent (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity) (hsharp.symm.trans heq)
  have hinf : Tendsto (fun m : ℕ ↦ (2 * Real.log (m : ℝ) / (m : ℝ)) / (2 / (m : ℝ) ^ 2))
      atTop atTop := by
    refine (tendsto_atTop_mul_atTop_nat tendsto_natCast_atTop_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_def]; field_simp [hm_ne]
  exact not_tendsto_atTop_of_tendsto_nhds h1 hinf

end Papers.arxiv_2104_11905
