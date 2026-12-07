module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11131.StaticBallODE
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Center Theory for Static Self-Gravitating Elastic Balls

Lipschitz quotient bounds and singular-center ($r = 0$) contraction existence and local uniqueness
for the static self-gravitating elastic ball ODE `(1.3a)` of `arXiv:2104.11131v2`.

## Main declarations

- `qFn`, `hFn`: normalized ODE coefficients $\widehat{b}/\widehat{a}$ and
  $C_{\mathrm{grav}} \eta \delta / \widehat{a}$.
- `lipschitzWith_mul_of_bdd`, `lipschitzWith_inv_of_bdd`, `bHat_abs_le_of_lip_diag`,
  `subset_quotient_lipschitz`: Lipschitz bounds on compact boxes.
- `local_staticBall_exists`: Banach contraction existence of a strictly decreasing local solution
  on $[0, r_0]$ with $\delta(0) = \delta_c$.
- `local_staticBall_unique`: local uniqueness near $r = 0$ for any two regular solutions with the
  same central density ratio $\delta_c$.
-/

public section

namespace Papers.arxiv_2104_11131

open Real Set Filter MeasureTheory
open scoped BoundedContinuousFunction NNReal Topology

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampIcc a b x = x := by
  rw [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) := by
  unfold clampIcc; fun_prop

private lemma lipschitzWith_max_const (a : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ max a x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]; exact abs_nonneg _

private lemma lipschitzWith_min_const (b : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ min b x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
  · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hxb, min_eq_right hyb]

private lemma lipschitzWith_clampIcc (a b : ℝ) : LipschitzWith 1 (clampIcc a b) := by
  have h := (lipschitzWith_max_const a).comp (lipschitzWith_min_const b)
  rw [mul_one] at h; exact h

private lemma integral_sq_zero (r : ℝ) : ∫ s in (0 : ℝ)..r, s ^ 2 = r ^ 3 / 3 := by
  rw [integral_pow]; norm_num

private lemma integral_pow_four_unit : ∫ t in (0 : ℝ)..1, t ^ 4 = (1 : ℝ) / 5 := by
  rw [integral_pow]; norm_num

private lemma integral_id_unit : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
  simpa only [pow_one] using (by rw [integral_pow]; norm_num : ∫ t in (0 : ℝ)..1, t ^ 1 = 1 / 2)

private lemma abs_integral_id_mul_unit_le {f : ℝ → ℝ} {B : ℝ} (hfc : Continuous f)
    (hfB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ B) :
    |∫ t in (0 : ℝ)..1, t * f t| ≤ B / 2 := by
  have hint : |∫ t in (0 : ℝ)..1, t * f t| ≤ ∫ t in (0 : ℝ)..1, t * B :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one
        ((continuous_id.mul hfc).abs.intervalIntegrable 0 1)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left (hfB t ht) ht.1)
  rw [intervalIntegral.integral_mul_const, integral_id_unit] at hint; linarith

private lemma abs_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by
  have hsp : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hsp]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]


/-! ### 3. Lipschitz Helpers and Center Theory (Local Existence & Uniqueness near $r = 0$) -/

/-- Normalized shear coefficient $\widehat{b}/\widehat{a}$ in `(1.3a)`. -/
noncomputable def qFn (aHat bHat : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  bHat p.1 p.2 / aHat p.1 p.2

theorem qFn_def (aHat bHat : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    qFn aHat bHat p = bHat p.1 p.2 / aHat p.1 p.2 := by rfl

/-- Normalized gravity coefficient $C_{\mathrm{grav}}\eta\delta/\widehat{a}$ in `(1.3a)`. -/
noncomputable def hFn (aHat : ℝ → ℝ → ℝ) (Cgrav : ℝ) (p : ℝ × ℝ) : ℝ :=
  Cgrav * p.2 * p.1 / aHat p.1 p.2

theorem hFn_def (aHat : ℝ → ℝ → ℝ) (Cgrav : ℝ) (p : ℝ × ℝ) :
    hFn aHat Cgrav p = Cgrav * p.2 * p.1 / aHat p.1 p.2 := by rfl

private lemma lipschitzOnWith_mul_of_bdd {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} {Lf Lg Mf Mg : ℝ≥0}
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith (Lf * Mg + Mf * Lg) (fun x ↦ f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy; rw [Real.dist_eq]
  have h1 := hf.dist_le_mul x hx y hy; have h2 := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 h2
  calc |f x * g x - f y * g y|
      ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := abs_mul_sub_mul_le _ _ _ _
    _ ≤ Mf * (Lg * dist x y) + (Lf * dist x y) * Mg := by
        gcongr
        · exact hMf x hx
        · exact hMg y hy
    _ = ↑(Lf * Mg + Mf * Lg) * dist x y := by push_cast; ring

private lemma lipschitzOnWith_inv_of_bdd {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f : α → ℝ} {Lf c : ℝ≥0} (hc : 0 < c) (hf : LipschitzOnWith Lf f s)
    (hlo : ∀ x ∈ s, (c : ℝ) ≤ |f x|) :
    LipschitzOnWith (Lf / c ^ 2) (fun x ↦ (f x)⁻¹) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy; rw [Real.dist_eq]
  have hfx : f x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (NNReal.coe_pos.mpr hc) (hlo x hx))
  have hfy : f y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (NNReal.coe_pos.mpr hc) (hlo y hy))
  have hsub : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) := by field_simp [hfx, hfy]
  rw [hsub, abs_div, abs_mul, abs_sub_comm]
  have h1 := hf.dist_le_mul x hx y hy; rw [Real.dist_eq] at h1
  have hden : (c : ℝ) ^ 2 ≤ |f x| * |f y| := by
    rw [sq]; exact mul_le_mul (hlo x hx) (hlo y hy) (NNReal.coe_nonneg c) (abs_nonneg _)
  calc |f x - f y| / (|f x| * |f y|)
      ≤ |f x - f y| / (c : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos (NNReal.coe_pos.mpr hc)) hden
    _ ≤ (Lf * dist x y) / (c : ℝ) ^ 2 := by gcongr
    _ = ↑(Lf / c ^ 2) * dist x y := by push_cast; ring

/-- Product of two bounded Lipschitz functions is Lipschitz. -/
theorem lipschitzWith_mul_of_bdd {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {Lf Lg Mf Mg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg) :
    LipschitzWith (Lf * Mg + Mf * Lg) (fun x ↦ f x * g x) :=
  lipschitzOnWith_univ.mp (lipschitzOnWith_mul_of_bdd hf.lipschitzOnWith hg.lipschitzOnWith
    (fun x _ ↦ hMf x) (fun x _ ↦ hMg x))

/-- Reciprocal of a uniformly bounded-away-from-zero Lipschitz function is Lipschitz. -/
theorem lipschitzWith_inv_of_bdd {α : Type*} [PseudoMetricSpace α]
    {f : α → ℝ} {Lf c : ℝ≥0} (hc : 0 < c) (hf : LipschitzWith Lf f)
    (hlo : ∀ x, (c : ℝ) ≤ |f x|) :
    LipschitzWith (Lf / c ^ 2) (fun x ↦ (f x)⁻¹) :=
  lipschitzOnWith_univ.mp (lipschitzOnWith_inv_of_bdd hc hf.lipschitzOnWith (fun x _ ↦ hlo x))

/-- Diagonal vanishing bound $|\widehat{b}(\delta,\eta)| \le L_b |\eta - \delta|$. -/
theorem bHat_abs_le_of_lip_diag {bHat : ℝ → ℝ → ℝ} {a b : ℝ} {Lb : ℝ≥0}
    (hb_diag : ∀ d ∈ Set.Icc a b, bHat d d = 0)
    (hb_lip : LipschitzOnWith Lb (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    {d e : ℝ} (hd : d ∈ Set.Icc a b) (he : e ∈ Set.Icc a b) :
    |bHat d e| ≤ Lb * |e - d| := by
  have h := hb_lip.dist_le_mul (d, e) ⟨hd, he⟩ (d, d) ⟨hd, hd⟩
  simpa [Function.uncurry, hb_diag d hd, Prod.dist_eq, Real.dist_eq] using h

/-- Uniform Lipschitz bounds for `qFn` and `hFn` on any subset `s ⊆ [a, b]^2` where `aHat ≥ c_a`. -/
theorem subset_quotient_lipschitz
    {aHat bHat : ℝ → ℝ → ℝ} {Cgrav a b c_a : ℝ} {La Lb : ℝ≥0} {s : Set (ℝ × ℝ)}
    (ha : 0 < a) (hab : a ≤ b) (hc_a : 0 < c_a)
    (hsub : s ⊆ Set.Icc a b ×ˢ Set.Icc a b)
    (hb_diag : ∀ d ∈ Set.Icc a b, bHat d d = 0)
    (ha_lip : LipschitzOnWith La (Function.uncurry aHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (hb_lip : LipschitzOnWith Lb (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (ha_lo : ∀ p ∈ s, c_a ≤ aHat p.1 p.2) :
    ∃ Lq Lh : ℝ≥0,
      LipschitzOnWith Lq (qFn aHat bHat) s ∧ LipschitzOnWith Lh (hFn aHat Cgrav) s := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have ha_inv : LipschitzOnWith (La / ⟨c_a, hc_a.le⟩ ^ 2) (fun p : ℝ × ℝ ↦ (aHat p.1 p.2)⁻¹) s :=
    lipschitzOnWith_inv_of_bdd (c := ⟨c_a, hc_a.le⟩) (by exact_mod_cast hc_a) (ha_lip.mono hsub)
      (fun p hp ↦ by rw [abs_of_pos (lt_of_lt_of_le hc_a (ha_lo p hp))]; exact ha_lo p hp)
  have hmul_q := lipschitzOnWith_mul_of_bdd (hb_lip.mono hsub) ha_inv
    (Mf := Lb * ⟨b - a, sub_nonneg.mpr hab⟩) (Mg := ⟨c_a⁻¹, inv_nonneg.mpr hc_a.le⟩)
    (fun p hp ↦ by
      have h1 := bHat_abs_le_of_lip_diag hb_diag hb_lip (hsub hp).1 (hsub hp).2
      have h2 : |p.2 - p.1| ≤ b - a := by
        rw [abs_le]
        constructor <;> linarith [(hsub hp).1.1, (hsub hp).1.2, (hsub hp).2.1, (hsub hp).2.2]
      change |bHat p.1 p.2| ≤ (Lb : ℝ) * (b - a)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg Lb)))
    (fun p hp ↦ by
      change |(aHat p.1 p.2)⁻¹| ≤ c_a⁻¹
      rw [abs_inv, abs_of_pos (lt_of_lt_of_le hc_a (ha_lo p hp))]
      exact inv_anti₀ hc_a (ha_lo p hp))
  have hq_eq : qFn aHat bHat = fun x ↦ Function.uncurry bHat x * (aHat x.1 x.2)⁻¹ := by
    ext p; simp [qFn, Function.uncurry, div_eq_mul_inv]
  have hLq := hq_eq ▸ hmul_q
  have hprod : LipschitzOnWith (1 * ⟨b, hb_pos.le⟩ + ⟨b, hb_pos.le⟩ * 1)
      (fun p : ℝ × ℝ ↦ p.2 * p.1) s :=
    lipschitzOnWith_mul_of_bdd LipschitzWith.prod_snd.lipschitzOnWith
      LipschitzWith.prod_fst.lipschitzOnWith
      (fun p hp ↦ by
        change |p.2| ≤ b
        rw [abs_of_pos (lt_of_lt_of_le ha (hsub hp).2.1)]; exact (hsub hp).2.2)
      (fun p hp ↦ by
        change |p.1| ≤ b
        rw [abs_of_pos (lt_of_lt_of_le ha (hsub hp).1.1)]; exact (hsub hp).1.2)
  have hdiv := lipschitzOnWith_mul_of_bdd hprod ha_inv
    (Mf := ⟨b ^ 2, sq_nonneg b⟩) (Mg := ⟨c_a⁻¹, inv_nonneg.mpr hc_a.le⟩)
    (fun p hp ↦ by
      change |p.2 * p.1| ≤ b ^ 2
      have h1 : 0 < p.1 := lt_of_lt_of_le ha (hsub hp).1.1
      have h2 : 0 < p.2 := lt_of_lt_of_le ha (hsub hp).2.1
      rw [abs_of_pos (mul_pos h2 h1), sq]
      exact mul_le_mul (hsub hp).2.2 (hsub hp).1.2 h1.le hb_pos.le)
    (fun p hp ↦ by
      change |(aHat p.1 p.2)⁻¹| ≤ c_a⁻¹
      rw [abs_inv, abs_of_pos (lt_of_lt_of_le hc_a (ha_lo p hp))]
      exact inv_anti₀ hc_a (ha_lo p hp))
  have hcm := (LipschitzWith.of_dist_le_mul (K := ‖Cgrav‖₊)
    (f := fun x : ℝ ↦ Cgrav * x) fun x y ↦ by
      simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_lipschitzOnWith hdiv
  have hh_eq : hFn aHat Cgrav = (fun x ↦ Cgrav * x) ∘ fun x ↦ x.2 * x.1 * (aHat x.1 x.2)⁻¹ := by
    ext p; simp [hFn]; ring
  have hLh := hh_eq ▸ hcm
  exact ⟨_, _, hLq, hLh⟩

private def vExt {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) (s : ℝ) : ℝ :=
  v ⟨clampIcc 0 r₀ s, clampIcc_mem hr₀ s⟩

private lemma continuous_vExt {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) :
    Continuous (vExt hr₀ v) :=
  v.continuous.comp ((continuous_clampIcc 0 r₀).subtype_mk (clampIcc_mem hr₀))

private lemma abs_vExt_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) (s : ℝ) :
    |vExt hr₀ v s| ≤ ‖v‖ := by
  simpa [vExt, Real.norm_eq_abs] using v.norm_coe_le_norm ⟨clampIcc 0 r₀ s, clampIcc_mem hr₀ s⟩

private lemma abs_vExt_sub_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v₁ v₂ : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) (s : ℝ) :
    |vExt hr₀ v₁ s - vExt hr₀ v₂ s| ≤ dist v₁ v₂ := by
  simpa [vExt, Real.dist_eq] using
    v₁.dist_coe_le_dist (g := v₂) ⟨clampIcc 0 r₀ s, clampIcc_mem hr₀ s⟩

private lemma vExt_of_mem {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 r₀) : vExt hr₀ v s = v ⟨s, hs⟩ := by
  simp only [vExt]; congr 1; exact Subtype.ext (clampIcc_of_mem hs)

private noncomputable def wExt {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) (s : ℝ) :
    ℝ :=
  3 * ∫ t in (0 : ℝ)..1, t ^ 4 * vExt hr₀ v (s * t)

private lemma continuous_wExt {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) :
    Continuous (wExt hr₀ v) := by
  unfold wExt
  refine continuous_const.mul ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_snd.pow 4).mul
      ((continuous_vExt hr₀ v).comp (continuous_fst.mul continuous_snd))) 0 1

private lemma abs_wExt_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) (s : ℝ) :
    |wExt hr₀ v s| ≤ (3 / 5) * ‖v‖ := by
  rw [wExt, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hc : Continuous fun t : ℝ ↦ t ^ 4 * vExt hr₀ v (s * t) :=
    (continuous_pow 4).mul ((continuous_vExt hr₀ v).comp (continuous_const.mul continuous_id))
  have hint : |∫ t in (0 : ℝ)..1, t ^ 4 * vExt hr₀ v (s * t)| ≤ ∫ t in (0 : ℝ)..1, t ^ 4 * ‖v‖ :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hc.abs.intervalIntegrable 0 1)
        (((continuous_pow 4).mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 4)]
          exact mul_le_mul_of_nonneg_left (abs_vExt_le hr₀ v (s * t)) (pow_nonneg ht.1 4))
  rw [intervalIntegral.integral_mul_const, integral_pow_four_unit] at hint; linarith

private lemma abs_wExt_sub_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v₁ v₂ : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) (s : ℝ) :
    |wExt hr₀ v₁ s - wExt hr₀ v₂ s| ≤ (3 / 5) * dist v₁ v₂ := by
  have hc1 : Continuous fun t : ℝ ↦ t ^ 4 * vExt hr₀ v₁ (s * t) :=
    (continuous_pow 4).mul ((continuous_vExt hr₀ v₁).comp (continuous_const.mul continuous_id))
  have hc2 : Continuous fun t : ℝ ↦ t ^ 4 * vExt hr₀ v₂ (s * t) :=
    (continuous_pow 4).mul ((continuous_vExt hr₀ v₂).comp (continuous_const.mul continuous_id))
  have hc3 : Continuous fun t : ℝ ↦ t ^ 4 * (vExt hr₀ v₁ (s * t) - vExt hr₀ v₂ (s * t)) :=
    (continuous_pow 4).mul (((continuous_vExt hr₀ v₁).comp (continuous_const.mul continuous_id)).sub
      ((continuous_vExt hr₀ v₂).comp (continuous_const.mul continuous_id)))
  have hsub : wExt hr₀ v₁ s - wExt hr₀ v₂ s =
      3 * ∫ t in (0 : ℝ)..1, t ^ 4 * (vExt hr₀ v₁ (s * t) - vExt hr₀ v₂ (s * t)) := by
    rw [wExt, wExt, ← mul_sub,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hint : |∫ t in (0 : ℝ)..1, t ^ 4 * (vExt hr₀ v₁ (s * t) - vExt hr₀ v₂ (s * t))| ≤
      ∫ t in (0 : ℝ)..1, t ^ 4 * dist v₁ v₂ :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hc3.abs.intervalIntegrable 0 1)
        (((continuous_pow 4).mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 4)]
          exact mul_le_mul_of_nonneg_left (abs_vExt_sub_le hr₀ v₁ v₂ (s * t)) (pow_nonneg ht.1 4))
  rw [intervalIntegral.integral_mul_const, integral_pow_four_unit] at hint; linarith

private lemma meanDensityRatio_deltaProfile {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (δc : ℝ)
    (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 r₀) :
    meanDensityRatio (fun u ↦ δc + u ^ 2 * vExt hr₀ v u) s = δc + s ^ 2 * wExt hr₀ v s := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    rw [meanDensityRatio_of_ne_zero _ hs0, wExt]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ δc * u ^ 2) volume 0 s :=
      (continuous_const.mul (continuous_pow 2) : Continuous fun u : ℝ ↦ δc * u ^ 2)
        |>.intervalIntegrable 0 s
    have h2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 4 * vExt hr₀ v u) volume 0 s :=
      ((continuous_pow 4).mul (continuous_vExt hr₀ v)).intervalIntegrable 0 s
    have hsplit : (∫ u in (0 : ℝ)..s, (δc + u ^ 2 * vExt hr₀ v u) * u ^ 2) =
        (∫ u in (0 : ℝ)..s, δc * u ^ 2) + ∫ u in (0 : ℝ)..s, u ^ 4 * vExt hr₀ v u := by
      rw [← intervalIntegral.integral_add h1 h2]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have hchg : (∫ u in (0 : ℝ)..s, u ^ 4 * vExt hr₀ v u) =
        s ^ 5 * ∫ t in (0 : ℝ)..1, t ^ 4 * vExt hr₀ v (s * t) := by
      have hsmul := intervalIntegral.smul_integral_comp_mul_left
        (f := fun u ↦ u ^ 4 * vExt hr₀ v u) (a := (0 : ℝ)) (b := (1 : ℝ)) s
      simp only [mul_zero, mul_one, smul_eq_mul] at hsmul; rw [← hsmul]
      have hfac : (∫ t in (0 : ℝ)..1, (s * t) ^ 4 * vExt hr₀ v (s * t)) =
          s ^ 4 * ∫ t in (0 : ℝ)..1, t ^ 4 * vExt hr₀ v (s * t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hfac]; ring
    rw [hsplit, intervalIntegral.integral_const_mul, integral_sq_zero, hchg]; field_simp [hspos.ne']

private noncomputable def centerGop (aHat bHat : ℝ → ℝ → ℝ) (Cgrav δc εc : ℝ)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) (s : ℝ) : ℝ :=
  let u := clampIcc 0 r₀ s
  let p : ℝ × ℝ :=
    (clampIcc (δc - εc) (δc + εc) (δc + u ^ 2 * vExt hr₀ v u),
     clampIcc (δc - εc) (δc + εc) (δc + u ^ 2 * wExt hr₀ v u))
  qFn aHat bHat p * (wExt hr₀ v u - vExt hr₀ v u) - hFn aHat Cgrav p

private lemma continuous_centerGop (Cgrav : ℝ) {aHat bHat : ℝ → ℝ → ℝ} {δc εc c_a : ℝ}
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hεc : 0 < εc) (hc_a : 0 < c_a)
    (ha_cont : ContinuousOn (Function.uncurry aHat)
      (Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc)))
    (hb_cont : ContinuousOn (Function.uncurry bHat)
      (Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc)))
    (ha_lo : ∀ p ∈ Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc), c_a ≤ aHat p.1 p.2)
    (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) :
    Continuous (centerGop aHat bHat Cgrav δc εc hr₀ v) := by
  have hεle : δc - εc ≤ δc + εc := by linarith
  let u : ℝ → ℝ := clampIcc 0 r₀
  let p : ℝ → ℝ × ℝ := fun s ↦
    (clampIcc (δc - εc) (δc + εc) (δc + (u s) ^ 2 * vExt hr₀ v (u s)),
     clampIcc (δc - εc) (δc + εc) (δc + (u s) ^ 2 * wExt hr₀ v (u s)))
  have hu : Continuous u := continuous_clampIcc 0 r₀
  have hp : Continuous p :=
    ((continuous_clampIcc _ _).comp (continuous_const.add
      ((hu.pow 2).mul ((continuous_vExt hr₀ v).comp hu)))).prodMk
    ((continuous_clampIcc _ _).comp (continuous_const.add
      ((hu.pow 2).mul ((continuous_wExt hr₀ v).comp hu))))
  have hpm : ∀ s, p s ∈ Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc) :=
    fun s ↦ ⟨clampIcc_mem hεle _, clampIcc_mem hεle _⟩
  have ha_c : Continuous fun s ↦ aHat (p s).1 (p s).2 := ha_cont.comp_continuous hp hpm
  have hb_c : Continuous fun s ↦ bHat (p s).1 (p s).2 := hb_cont.comp_continuous hp hpm
  have ha_ne : ∀ s, aHat (p s).1 (p s).2 ≠ 0 :=
    fun s ↦ (lt_of_lt_of_le hc_a (ha_lo (p s) (hpm s))).ne'
  change Continuous fun s ↦
    (bHat (p s).1 (p s).2 / aHat (p s).1 (p s).2) * (wExt hr₀ v (u s) - vExt hr₀ v (u s)) -
      Cgrav * (p s).2 * (p s).1 / aHat (p s).1 (p s).2
  exact ((hb_c.div ha_c ha_ne).mul (((continuous_wExt hr₀ v).comp hu).sub
    ((continuous_vExt hr₀ v).comp hu))).sub
      (((continuous_const.mul (continuous_snd.comp hp)).mul (continuous_fst.comp hp)).div
        ha_c ha_ne)

private lemma centerGop_unclamped {aHat bHat : ℝ → ℝ → ℝ} {Cgrav δc εc M : ℝ}
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hε_r : r₀ ^ 2 * M ≤ εc)
    {v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ} (hv : ‖v‖ ≤ M) {s : ℝ} (hs : s ∈ Set.Icc 0 r₀) :
    centerGop aHat bHat Cgrav δc εc hr₀ v s =
      qFn aHat bHat (δc + s ^ 2 * vExt hr₀ v s, δc + s ^ 2 * wExt hr₀ v s) *
        (wExt hr₀ v s - vExt hr₀ v s) -
      hFn aHat Cgrav (δc + s ^ 2 * vExt hr₀ v s, δc + s ^ 2 * wExt hr₀ v s) := by
  have hs2 : s ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [hs.1, hr₀]) hs.2
  have hmem : ∀ z : ℝ, |z| ≤ M → δc + s ^ 2 * z ∈ Set.Icc (δc - εc) (δc + εc) := fun z hz ↦ by
    have h1 : |s ^ 2 * z| ≤ εc := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact (mul_le_mul hs2 hz (abs_nonneg _) (sq_nonneg r₀)).trans hε_r
    rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
  have hd := hmem _ ((abs_vExt_le hr₀ v s).trans hv)
  have he := hmem _ (by linarith [abs_wExt_le hr₀ v s, norm_nonneg v])
  simp only [centerGop, clampIcc_of_mem hs, clampIcc_of_mem hd, clampIcc_of_mem he]

private lemma centerGop_contract_step
    {aHat bHat : ℝ → ℝ → ℝ} {Cgrav δc a b εc c_a M r₀ : ℝ} {Lb Lq Lh : ℝ≥0}
    (hr₀ : 0 < r₀) (hc_a : 0 < c_a) (hε_lo : a ≤ δc - εc) (hε_hi : δc + εc ≤ b)
    (hε_r : r₀ ^ 2 * M ≤ εc)
    (hKlip : (4 * (Lb : ℝ) * M / c_a + 2 * M * (Lq : ℝ) + (Lh : ℝ)) * r₀ ^ 2 ≤ 1)
    (hb_diag : ∀ d ∈ Set.Icc a b, bHat d d = 0)
    (hb_lip : LipschitzOnWith Lb (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (ha_lo : ∀ p ∈ Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc), c_a ≤ aHat p.1 p.2)
    (hLq : LipschitzOnWith Lq (qFn aHat bHat)
      (Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc)))
    (hLh : LipschitzOnWith Lh (hFn aHat Cgrav)
      (Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc)))
    {v₁ v₂ : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ} (hv1 : ‖v₁‖ ≤ M) (hv2 : ‖v₂‖ ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc 0 r₀) :
    |centerGop aHat bHat Cgrav δc εc hr₀.le v₁ u -
      centerGop aHat bHat Cgrav δc εc hr₀.le v₂ u| ≤ dist v₁ v₂ := by
  rw [centerGop_unclamped hr₀.le hε_r hv1 hu, centerGop_unclamped hr₀.le hε_r hv2 hu]
  set D := dist v₁ v₂; have hD : 0 ≤ D := dist_nonneg
  have hu2 : u ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [hu.1, hr₀]) hu.2
  let p₁ : ℝ × ℝ := (δc + u ^ 2 * vExt hr₀.le v₁ u, δc + u ^ 2 * wExt hr₀.le v₁ u)
  let p₂ : ℝ × ℝ := (δc + u ^ 2 * vExt hr₀.le v₂ u, δc + u ^ 2 * wExt hr₀.le v₂ u)
  let w₁ := wExt hr₀.le v₁ u - vExt hr₀.le v₁ u
  let w₂ := wExt hr₀.le v₂ u - vExt hr₀.le v₂ u
  have hmem : ∀ (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ), ‖v‖ ≤ M →
      (δc + u ^ 2 * vExt hr₀.le v u, δc + u ^ 2 * wExt hr₀.le v u) ∈
        Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc) := fun v hv ↦ by
    have h1 : |u ^ 2 * vExt hr₀.le v u| ≤ εc := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact (mul_le_mul hu2 ((abs_vExt_le hr₀.le v u).trans hv)
        (abs_nonneg _) (sq_nonneg r₀)).trans hε_r
    have h2 : |u ^ 2 * wExt hr₀.le v u| ≤ εc := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact (mul_le_mul hu2 (by linarith [abs_wExt_le hr₀.le v u, norm_nonneg v]) (abs_nonneg _)
        (sq_nonneg r₀)).trans hε_r
    rw [abs_le] at h1 h2; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hp1 := hmem v₁ hv1; have hp2 := hmem v₂ hv2
  have hsub : Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc) ⊆
      Set.Icc a b ×ˢ Set.Icc a b :=
    Set.prod_mono (Set.Icc_subset_Icc hε_lo hε_hi) (Set.Icc_subset_Icc hε_lo hε_hi)
  have hdp : dist p₁ p₂ ≤ r₀ ^ 2 * D := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · have hs : p₁.1 - p₂.1 = u ^ 2 * (vExt hr₀.le v₁ u - vExt hr₀.le v₂ u) := by
        simp [p₁, p₂]; ring
      rw [hs, abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact mul_le_mul hu2 (abs_vExt_sub_le hr₀.le v₁ v₂ u) (abs_nonneg _) (sq_nonneg r₀)
    · have hs : p₁.2 - p₂.2 = u ^ 2 * (wExt hr₀.le v₁ u - wExt hr₀.le v₂ u) := by
        simp [p₁, p₂]; ring
      rw [hs, abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact mul_le_mul hu2 (by linarith [abs_wExt_sub_le hr₀.le v₁ v₂ u])
        (abs_nonneg _) (sq_nonneg r₀)
  have hQd : |qFn aHat bHat p₁ - qFn aHat bHat p₂| ≤ (Lq : ℝ) * (r₀ ^ 2 * D) := by
    have h := hLq.dist_le_mul p₁ hp1 p₂ hp2; rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdp (NNReal.coe_nonneg Lq))
  have hHd : |hFn aHat Cgrav p₁ - hFn aHat Cgrav p₂| ≤ (Lh : ℝ) * (r₀ ^ 2 * D) := by
    have h := hLh.dist_le_mul p₁ hp1 p₂ hp2; rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdp (NNReal.coe_nonneg Lh))
  have hw1 : |w₁| ≤ 2 * M := by
    have := abs_sub (wExt hr₀.le v₁ u) (vExt hr₀.le v₁ u)
    linarith [abs_wExt_le hr₀.le v₁ u, abs_vExt_le hr₀.le v₁ u, norm_nonneg v₁]
  have hw2 : |w₂| ≤ 2 * M := by
    have := abs_sub (wExt hr₀.le v₂ u) (vExt hr₀.le v₂ u)
    linarith [abs_wExt_le hr₀.le v₂ u, abs_vExt_le hr₀.le v₂ u, norm_nonneg v₂]
  have hwd : |w₁ - w₂| ≤ 2 * D := by
    have hs : w₁ - w₂ = (wExt hr₀.le v₁ u - wExt hr₀.le v₂ u) -
        (vExt hr₀.le v₁ u - vExt hr₀.le v₂ u) := by simp [w₁, w₂]; ring
    rw [hs]
    have := abs_sub (wExt hr₀.le v₁ u - wExt hr₀.le v₂ u) (vExt hr₀.le v₁ u - vExt hr₀.le v₂ u)
    linarith [abs_wExt_sub_le hr₀.le v₁ v₂ u, abs_vExt_sub_le hr₀.le v₁ v₂ u]
  have hM0 : 0 ≤ M := (norm_nonneg v₁).trans hv1
  have hD0 : 0 ≤ D := dist_nonneg
  have hQ1 : |qFn aHat bHat p₁| ≤ (Lb : ℝ) * (2 * M * r₀ ^ 2) / c_a := by
    rw [qFn, abs_div, abs_of_pos (lt_of_lt_of_le hc_a (ha_lo p₁ hp1))]
    have hb1 := bHat_abs_le_of_lip_diag hb_diag hb_lip (hsub hp1).1 (hsub hp1).2
    have hed : |p₁.2 - p₁.1| ≤ 2 * M * r₀ ^ 2 := by
      have hs : p₁.2 - p₁.1 = u ^ 2 * w₁ := by simp [p₁, w₁]; ring
      rw [hs, abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact (mul_le_mul hu2 hw1 (abs_nonneg _) (sq_nonneg r₀)).trans_eq (by ring)
    exact div_le_div₀ (by positivity)
      (hb1.trans (mul_le_mul_of_nonneg_left hed (NNReal.coe_nonneg Lb)))
      hc_a (ha_lo p₁ hp1)
  have ht1 : |qFn aHat bHat p₁ * w₁ - qFn aHat bHat p₂ * w₂| ≤
      (4 * (Lb : ℝ) * M / c_a + 2 * M * (Lq : ℝ)) * (r₀ ^ 2 * D) :=
    (abs_mul_sub_mul_le _ _ _ _).trans (by
      calc |qFn aHat bHat p₁| * |w₁ - w₂| + |qFn aHat bHat p₁ - qFn aHat bHat p₂| * |w₂|
          ≤ ((Lb : ℝ) * (2 * M * r₀ ^ 2) / c_a) * (2 * D) +
            ((Lq : ℝ) * (r₀ ^ 2 * D)) * (2 * M) :=
              add_le_add
                (mul_le_mul hQ1 hwd (abs_nonneg _) (by positivity))
                (mul_le_mul hQd hw2 (abs_nonneg _) (by positivity))
        _ = (4 * (Lb : ℝ) * M / c_a + 2 * M * (Lq : ℝ)) * (r₀ ^ 2 * D) := by ring)
  have hre : (qFn aHat bHat p₁ * w₁ - hFn aHat Cgrav p₁) -
      (qFn aHat bHat p₂ * w₂ - hFn aHat Cgrav p₂) =
      (qFn aHat bHat p₁ * w₁ - qFn aHat bHat p₂ * w₂) -
        (hFn aHat Cgrav p₁ - hFn aHat Cgrav p₂) := by
    ring
  change |(qFn aHat bHat p₁ * w₁ - hFn aHat Cgrav p₁) -
      (qFn aHat bHat p₂ * w₂ - hFn aHat Cgrav p₂)| ≤ D
  rw [hre]
  have hsum : |(qFn aHat bHat p₁ * w₁ - qFn aHat bHat p₂ * w₂) -
      (hFn aHat Cgrav p₁ - hFn aHat Cgrav p₂)| ≤
      (4 * (Lb : ℝ) * M / c_a + 2 * M * (Lq : ℝ) + (Lh : ℝ)) * r₀ ^ 2 * D :=
    (abs_sub _ _).trans (by linarith [ht1, hHd])
  exact hsum.trans (by nlinarith)

/-- Local existence near $r = 0$ via Banach fixed point on weighted profiles
$\delta(r) = \delta_c + r^2 v(r)$. -/
theorem local_staticBall_exists
    {aHat bHat : ℝ → ℝ → ℝ} {Cgrav δc a b εc c_a M_a : ℝ} {La Lb : ℝ≥0}
    (hCgrav : 0 < Cgrav) (ha : 0 < a) (hεc : 0 < εc) (hc_a : 0 < c_a) (hM_a : c_a ≤ M_a)
    (hε_lo : a ≤ δc - εc) (hε_lo1 : 1 < δc - εc) (hε_hi : δc + εc ≤ b)
    (hb_diag : ∀ d ∈ Set.Icc a b, bHat d d = 0)
    (ha_lip : LipschitzOnWith La (Function.uncurry aHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (hb_lip : LipschitzOnWith Lb (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (ha_box : ∀ p ∈ Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc),
      c_a ≤ aHat p.1 p.2 ∧ aHat p.1 p.2 ≤ M_a) :
    ∃ r₀ > 0, ∃ δ : ℝ → ℝ,
      δ 0 = δc ∧ ContinuousOn δ (Set.Icc 0 r₀) ∧ StrictAntiOn δ (Set.Icc 0 r₀) ∧
      (∀ r ∈ Set.Icc 0 r₀, δ r ∈ Set.Icc (δc - εc) δc ∧
        meanDensityRatio δ r ∈ Set.Icc (δc - εc) δc) ∧
      (∀ r ∈ Set.Ioo 0 r₀, HasDerivAt δ
        (qFn aHat bHat (δ r, meanDensityRatio δ r) * (meanDensityRatio δ r - δ r) / r -
          hFn aHat Cgrav (δ r, meanDensityRatio δ r) * r) r) ∧
      HasDerivWithinAt δ
        (qFn aHat bHat (δ r₀, meanDensityRatio δ r₀) * (meanDensityRatio δ r₀ - δ r₀) / r₀ -
          hFn aHat Cgrav (δ r₀, meanDensityRatio δ r₀) * r₀) (Set.Iic r₀) r₀ ∧
      HasDerivWithinAt δ 0 (Set.Ici 0) 0 ∧
      ContinuousWithinAt (fun r ↦ if r = 0 then 0 else
        qFn aHat bHat (δ r, meanDensityRatio δ r) * (meanDensityRatio δ r - δ r) / r -
          hFn aHat Cgrav (δ r, meanDensityRatio δ r) * r) (Set.Icc 0 r₀) 0 := by
  set box := Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc)
  have hsub : box ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
    Set.prod_mono (Set.Icc_subset_Icc hε_lo hε_hi) (Set.Icc_subset_Icc hε_lo hε_hi)
  have hab : a ≤ b := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨Lq, Lh, hLq, hLh⟩ := subset_quotient_lipschitz ha hab hc_a hsub hb_diag ha_lip
    hb_lip (fun p hp ↦ (ha_box p hp).1)
  set M := Cgrav * b ^ 2 / c_a + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ Cgrav * b ^ 2 / c_a := by positivity
    linarith
  have hM_a_pos : 0 < M_a := lt_of_lt_of_le hc_a hM_a
  set Klip : ℝ := 4 * (Lb : ℝ) * M / c_a + 2 * M * (Lq : ℝ) + (Lh : ℝ) + 1
  set Kself : ℝ := 4 * (Lb : ℝ) * M ^ 2 / c_a + 1
  set c_glo : ℝ := Cgrav / M_a / 2
  have hKlip : 0 < Klip := by
    have : 0 ≤ 4 * (Lb : ℝ) * M / c_a + 2 * M * (Lq : ℝ) + (Lh : ℝ) := by positivity
    linarith
  have hKself : 0 < Kself := by
    have : 0 ≤ 4 * (Lb : ℝ) * M ^ 2 / c_a := by positivity
    linarith
  have hc_glo : 0 < c_glo := by positivity
  set s_min : ℝ := min (min (εc / M) (1 / Kself)) (min (1 / Klip) (c_glo / Kself))
  have hs_min : 0 < s_min := lt_min (lt_min (div_pos hεc hM_pos) (div_pos one_pos hKself))
    (lt_min (div_pos one_pos hKlip) (div_pos hc_glo hKself))
  set r₀ : ℝ := Real.sqrt s_min
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr hs_min
  have hr2 : r₀ ^ 2 = s_min := Real.sq_sqrt hs_min.le
  have hε_r : r₀ ^ 2 * M ≤ εc :=
    (le_div_iff₀ hM_pos).mp (hr2.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hself_r : 4 * (Lb : ℝ) * M ^ 2 / c_a * r₀ ^ 2 ≤ 1 := by
    have := (le_div_iff₀ hKself).mp (hr2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    nlinarith [sq_nonneg r₀]
  have hneg_r : 4 * (Lb : ℝ) * M ^ 2 / c_a * r₀ ^ 2 ≤ c_glo := by
    have := (le_div_iff₀ hKself).mp (hr2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [sq_nonneg r₀]
  have hlip_r : (4 * (Lb : ℝ) * M / c_a + 2 * M * (Lq : ℝ) + (Lh : ℝ)) * r₀ ^ 2 ≤ 1 := by
    have := (le_div_iff₀ hKlip).mp (hr2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [sq_nonneg r₀]
  let P : (Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) → Set.Icc (0 : ℝ) r₀ →ᵇ ℝ := fun v ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ ∫ t in (0 : ℝ)..1, t * centerGop aHat bHat Cgrav δc εc hr₀.le v (x.1 * t), by
        have hG := continuous_centerGop Cgrav hr₀.le hεc hc_a (ha_lip.continuousOn.mono hsub)
          (hb_lip.continuousOn.mono hsub) (fun p hp ↦ (ha_box p hp).1) v
        have hker : Continuous (Function.uncurry fun (x t : ℝ) ↦
            t * centerGop aHat bHat Cgrav δc εc hr₀.le v (x * t)) :=
          continuous_snd.mul (hG.comp (continuous_fst.mul continuous_snd))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hker 0 1).comp
          continuous_subtype_val⟩
  have hmem_box : ∀ (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ), ‖v‖ ≤ M → ∀ u ∈ Set.Icc 0 r₀,
      (δc + u ^ 2 * vExt hr₀.le v u, δc + u ^ 2 * wExt hr₀.le v u) ∈ box := fun v hv u hu ↦ by
    have hu2 : u ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [hu.1, hr₀]) hu.2
    have h1 : |u ^ 2 * vExt hr₀.le v u| ≤ εc := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact (mul_le_mul hu2 ((abs_vExt_le hr₀.le v u).trans hv)
        (abs_nonneg _) (sq_nonneg r₀)).trans hε_r
    have h2 : |u ^ 2 * wExt hr₀.le v u| ≤ εc := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact (mul_le_mul hu2 (by linarith [abs_wExt_le hr₀.le v u, norm_nonneg v]) (abs_nonneg _)
        (sq_nonneg r₀)).trans hε_r
    rw [abs_le] at h1 h2; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hQ_bd : ∀ (v : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ), ‖v‖ ≤ M → ∀ u ∈ Set.Icc 0 r₀,
      |qFn aHat bHat (δc + u ^ 2 * vExt hr₀.le v u, δc + u ^ 2 * wExt hr₀.le v u) *
        (wExt hr₀.le v u - vExt hr₀.le v u)| ≤ 4 * (Lb : ℝ) * M ^ 2 / c_a * r₀ ^ 2 := by
    intro v hv u hu
    have hde := hmem_box v hv u hu
    have hu2 : u ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [hu.1, hr₀]) hu.2
    have hwv : |wExt hr₀.le v u - vExt hr₀.le v u| ≤ 2 * M := by
      have := abs_sub (wExt hr₀.le v u) (vExt hr₀.le v u)
      linarith [abs_wExt_le hr₀.le v u, abs_vExt_le hr₀.le v u, norm_nonneg v]
    have hb1 := bHat_abs_le_of_lip_diag hb_diag hb_lip (hsub hde).1 (hsub hde).2
    have hed : |(δc + u ^ 2 * wExt hr₀.le v u) - (δc + u ^ 2 * vExt hr₀.le v u)| ≤
        2 * M * r₀ ^ 2 := by
      have hs : (δc + u ^ 2 * wExt hr₀.le v u) - (δc + u ^ 2 * vExt hr₀.le v u) =
          u ^ 2 * (wExt hr₀.le v u - vExt hr₀.le v u) := by ring
      rw [hs, abs_mul, abs_of_nonneg (sq_nonneg u)]
      exact (mul_le_mul hu2 hwv (abs_nonneg _) (sq_nonneg r₀)).trans_eq (by ring)
    rw [qFn, abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le hc_a (ha_box _ hde).1)]
    have hb2 : |bHat _ _| ≤ (Lb : ℝ) * (2 * M * r₀ ^ 2) :=
      hb1.trans (mul_le_mul_of_nonneg_left hed (NNReal.coe_nonneg Lb))
    calc |bHat _ _| / aHat _ _ * |wExt hr₀.le v u - vExt hr₀.le v u|
        ≤ ((Lb : ℝ) * (2 * M * r₀ ^ 2) / c_a) * (2 * M) := by gcongr; exact (ha_box _ hde).1
      _ = 4 * (Lb : ℝ) * M ^ 2 / c_a * r₀ ^ 2 := by ring
  have hmaps : Set.MapsTo P (Metric.closedBall 0 M) (Metric.closedBall 0 M) := by
    intro v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rw [BoundedContinuousFunction.norm_le hM_pos.le]; intro x
    have hGc := continuous_centerGop Cgrav hr₀.le hεc hc_a (ha_lip.continuousOn.mono hsub)
      (hb_lip.continuousOn.mono hsub) (fun p hp ↦ (ha_box p hp).1) v
    have hle := abs_integral_id_mul_unit_le
      (f := fun t : ℝ ↦ centerGop aHat bHat Cgrav δc εc hr₀.le v (x.1 * t)) (B := M)
      (hGc.comp (continuous_const.mul continuous_id)) fun t ht ↦ by
      have hu : x.1 * t ∈ Set.Icc 0 r₀ :=
        ⟨mul_nonneg x.2.1 ht.1, by nlinarith [x.2.1, x.2.2, ht.1, ht.2]⟩
      rw [centerGop_unclamped hr₀.le hε_r hv hu]
      have hde := hmem_box v hv (x.1 * t) hu
      have ht1 := (hQ_bd v hv (x.1 * t) hu).trans hself_r
      have hd_pos : 0 < δc + (x.1 * t) ^ 2 * vExt hr₀.le v (x.1 * t) :=
        lt_of_lt_of_le ha (hsub hde).1.1
      have he_pos : 0 < δc + (x.1 * t) ^ 2 * wExt hr₀.le v (x.1 * t) :=
        lt_of_lt_of_le ha (hsub hde).2.1
      have ha_pos : 0 < aHat _ _ := lt_of_lt_of_le hc_a (ha_box _ hde).1
      have ht2 : |hFn aHat Cgrav (δc + (x.1 * t) ^ 2 * vExt hr₀.le v (x.1 * t),
          δc + (x.1 * t) ^ 2 * wExt hr₀.le v (x.1 * t))| ≤ Cgrav * b ^ 2 / c_a := by
        rw [hFn, abs_of_pos (div_pos (mul_pos (mul_pos hCgrav he_pos) hd_pos) ha_pos)]
        have hmul : (δc + (x.1 * t) ^ 2 * wExt hr₀.le v (x.1 * t)) *
            (δc + (x.1 * t) ^ 2 * vExt hr₀.le v (x.1 * t)) ≤ b ^ 2 := by
          rw [sq b]; exact mul_le_mul (hsub hde).2.2 (hsub hde).1.2 hd_pos.le hb_pos.le
        exact div_le_div₀ (by positivity) (by nlinarith) hc_a (ha_box _ hde).1
      exact (abs_sub _ _).trans (by linarith)
    change |∫ t in (0 : ℝ)..1, t * centerGop aHat bHat Cgrav δc εc hr₀.le v (x.1 * t)| ≤ M
    linarith
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict P _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcast]; change dist (P v₁.1) (P v₂.1) ≤ 1 / 2 * dist v₁.1 v₂.1
    rw [BoundedContinuousFunction.dist_le (by positivity)]; intro x
    have hv1 : ‖v₁.1‖ ≤ M := by have h := Metric.mem_closedBall.mp v₁.2; rwa [dist_zero_right] at h
    have hv2 : ‖v₂.1‖ ≤ M := by have h := Metric.mem_closedBall.mp v₂.2; rwa [dist_zero_right] at h
    have hG1 := continuous_centerGop Cgrav hr₀.le hεc hc_a (ha_lip.continuousOn.mono hsub)
      (hb_lip.continuousOn.mono hsub) (fun p hp ↦ (ha_box p hp).1) v₁.1
    have hG2 := continuous_centerGop Cgrav hr₀.le hεc hc_a (ha_lip.continuousOn.mono hsub)
      (hb_lip.continuousOn.mono hsub) (fun p hp ↦ (ha_box p hp).1) v₂.1
    have hdiff_c : Continuous fun t : ℝ ↦
        centerGop aHat bHat Cgrav δc εc hr₀.le v₁.1 (x.1 * t) -
        centerGop aHat bHat Cgrav δc εc hr₀.le v₂.1 (x.1 * t) :=
      (hG1.comp (continuous_const.mul continuous_id)).sub
        (hG2.comp (continuous_const.mul continuous_id))
    have hf1 : Continuous fun t : ℝ ↦ t * centerGop aHat bHat Cgrav δc εc hr₀.le v₁.1 (x.1 * t) :=
      continuous_id.mul (hG1.comp (continuous_const.mul continuous_id))
    have hf2 : Continuous fun t : ℝ ↦ t * centerGop aHat bHat Cgrav δc εc hr₀.le v₂.1 (x.1 * t) :=
      continuous_id.mul (hG2.comp (continuous_const.mul continuous_id))
    change |(∫ t in (0 : ℝ)..1, t * centerGop aHat bHat Cgrav δc εc hr₀.le v₁.1 (x.1 * t)) -
      ∫ t in (0 : ℝ)..1, t * centerGop aHat bHat Cgrav δc εc hr₀.le v₂.1 (x.1 * t)| ≤
      1 / 2 * dist v₁.1 v₂.1
    rw [← intervalIntegral.integral_sub (hf1.intervalIntegrable 0 1) (hf2.intervalIntegrable 0 1)]
    have hcongr : (∫ t in (0 : ℝ)..1, (t * centerGop aHat bHat Cgrav δc εc hr₀.le v₁.1 (x.1 * t) -
        t * centerGop aHat bHat Cgrav δc εc hr₀.le v₂.1 (x.1 * t))) =
        ∫ t in (0 : ℝ)..1, t * (centerGop aHat bHat Cgrav δc εc hr₀.le v₁.1 (x.1 * t) -
          centerGop aHat bHat Cgrav δc εc hr₀.le v₂.1 (x.1 * t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr]
    have hle := abs_integral_id_mul_unit_le hdiff_c fun t ht ↦
      centerGop_contract_step hr₀ hc_a hε_lo hε_hi hε_r hlip_r hb_diag hb_lip
        (fun p hp ↦ (ha_box p hp).1) hLq hLh hv1 hv2
        ⟨mul_nonneg x.2.1 ht.1, by nlinarith [x.2.1, x.2.2, ht.1, ht.2]⟩
    linarith
  have h0mem : (0 : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ) ∈ Metric.closedBall 0 M := by
    simp [Metric.mem_closedBall, hM_pos.le]
  obtain ⟨v, hv_mem, hv_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps h0mem (edist_ne_top _ _)
  have hv_norm : ‖v‖ ≤ M := by have h := Metric.mem_closedBall.mp hv_mem; rwa [dist_zero_right] at h
  let δ : ℝ → ℝ := fun s ↦ δc + s ^ 2 * vExt hr₀.le v s
  have hδ_cont : Continuous δ :=
    continuous_const.add ((continuous_pow 2).mul (continuous_vExt hr₀.le v))
  have hG_cont := continuous_centerGop Cgrav hr₀.le hεc hc_a (ha_lip.continuousOn.mono hsub)
    (hb_lip.continuousOn.mono hsub) (fun p hp ↦ (ha_box p hp).1) v
  have hδ_eq_int : ∀ s ∈ Set.Icc 0 r₀,
      δ s = δc + ∫ u in (0 : ℝ)..s, u * centerGop aHat bHat Cgrav δc εc hr₀.le v u := by
    intro s hs
    have hpt := congrArg (fun f : Set.Icc (0 : ℝ) r₀ →ᵇ ℝ ↦ f ⟨s, hs⟩) hv_fix
    change (∫ t in (0 : ℝ)..1, t * centerGop aHat bHat Cgrav δc εc hr₀.le v (s * t)) =
      v ⟨s, hs⟩ at hpt
    have hsmul := intervalIntegral.smul_integral_comp_mul_left
      (f := fun u ↦ u * centerGop aHat bHat Cgrav δc εc hr₀.le v u) (a := (0 : ℝ)) (b := (1 : ℝ)) s
    simp only [mul_zero, mul_one, smul_eq_mul] at hsmul
    have hfac : (∫ t in (0 : ℝ)..1, s * t * centerGop aHat bHat Cgrav δc εc hr₀.le v (s * t)) =
        s * ∫ t in (0 : ℝ)..1, t * centerGop aHat bHat Cgrav δc εc hr₀.le v (s * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    simp only [δ, vExt_of_mem hr₀.le v hs, ← hpt, ← hsmul, hfac]; ring
  have hF_deriv : ∀ r : ℝ, HasDerivAt
      (fun x ↦ δc + ∫ u in (0 : ℝ)..x, u * centerGop aHat bHat Cgrav δc εc hr₀.le v u)
      (r * centerGop aHat bHat Cgrav δc εc hr₀.le v r) r := fun r ↦ by
    have huc : Continuous fun u : ℝ ↦ u * centerGop aHat bHat Cgrav δc εc hr₀.le v u :=
      continuous_id.mul hG_cont
    exact (intervalIntegral.integral_hasDerivAt_right (huc.intervalIntegrable 0 r)
      (huc.stronglyMeasurableAtFilter _ _) huc.continuousAt).const_add δc
  have hG_neg : ∀ u ∈ Set.Icc 0 r₀, centerGop aHat bHat Cgrav δc εc hr₀.le v u ≤ -c_glo := by
    intro u hu; rw [centerGop_unclamped hr₀.le hε_r hv_norm hu]
    have hde := hmem_box v hv_norm u hu
    have h1 := (le_abs_self _).trans ((hQ_bd v hv_norm u hu).trans hneg_r)
    have hd1 : 1 ≤ δc + u ^ 2 * vExt hr₀.le v u := by linarith [hde.1.1, hε_lo1]
    have he1 : 1 ≤ δc + u ^ 2 * wExt hr₀.le v u := by linarith [hde.2.1, hε_lo1]
    have ha_pos : 0 < aHat _ _ := lt_of_lt_of_le hc_a (ha_box _ hde).1
    have hgrav : Cgrav / M_a ≤
        hFn aHat Cgrav (δc + u ^ 2 * vExt hr₀.le v u, δc + u ^ 2 * wExt hr₀.le v u) := by
      rw [hFn]; dsimp only
      have hprod1 : 1 ≤ (δc + u ^ 2 * wExt hr₀.le v u) * (δc + u ^ 2 * vExt hr₀.le v u) :=
        one_le_mul_of_one_le_of_one_le he1 hd1
      have hnum : Cgrav ≤ Cgrav * (δc + u ^ 2 * wExt hr₀.le v u) *
          (δc + u ^ 2 * vExt hr₀.le v u) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hCgrav.le hprod1
      exact div_le_div₀ (hCgrav.le.trans hnum) hnum ha_pos (ha_box _ hde).2
    have hcglo_eq : Cgrav / M_a = 2 * c_glo := by simp only [c_glo]; ring
    linarith only [h1, hgrav, hcglo_eq]
  have hderiv_Ioc : ∀ r ∈ Set.Ioc 0 r₀,
      r * centerGop aHat bHat Cgrav δc εc hr₀.le v r =
        qFn aHat bHat (δ r, meanDensityRatio δ r) * (meanDensityRatio δ r - δ r) / r -
        hFn aHat Cgrav (δ r, meanDensityRatio δ r) * r := by
    intro r hr; have hrIcc : r ∈ Set.Icc 0 r₀ := ⟨hr.1.le, hr.2⟩
    rw [centerGop_unclamped hr₀.le hε_r hv_norm hrIcc,
      meanDensityRatio_deltaProfile hr₀.le δc v hrIcc]
    have hdiff : (δc + r ^ 2 * wExt hr₀.le v r) - (δc + r ^ 2 * vExt hr₀.le v r) =
        r ^ 2 * (wExt hr₀.le v r - vExt hr₀.le v r) := by ring
    change r * (qFn aHat bHat (δ r, δc + r ^ 2 * wExt hr₀.le v r) *
        (wExt hr₀.le v r - vExt hr₀.le v r) -
      hFn aHat Cgrav (δ r, δc + r ^ 2 * wExt hr₀.le v r)) = _
    rw [show δc + r ^ 2 * wExt hr₀.le v r - δ r =
        r ^ 2 * (wExt hr₀.le v r - vExt hr₀.le v r) from hdiff]
    field_simp [hr.1.ne']
  have hanti : StrictAntiOn δ (Set.Icc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r₀) hδ_cont.continuousOn fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hd := (hF_deriv r).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) fun s hs ↦ hδ_eq_int s hs)
    rw [hd.deriv]; nlinarith [hG_neg r ⟨hr.1.le, hr.2.le⟩, hr.1]
  refine ⟨r₀, hr₀, δ, by simp [δ], hδ_cont.continuousOn, hanti, fun r hr ↦ ?_,
    fun r hr ↦ ?_, ?_, ?_, ?_⟩
  · have hbox := hmem_box v hv_norm r hr
    have hle_δc : δ r ≤ δc := by simpa [δ] using hanti.antitoneOn ⟨le_rfl, hr₀.le⟩ hr hr.1
    have hη_le : meanDensityRatio δ r ≤ δc := by
      by_cases hr0 : r = 0
      · subst hr0; simp [δ]
      · have hlt := (delta_lt_meanDensityRatio_lt_zero
          (lt_of_le_of_ne hr.1 (Ne.symm hr0))
          (hδ_cont.continuousOn.mono (Set.Icc_subset_Icc_right hr.2))
          (hanti.mono (Set.Icc_subset_Icc_right hr.2))).2
        simp only [δ, zero_pow two_ne_zero, zero_mul, add_zero] at hlt
        exact hlt.le
    rw [meanDensityRatio_deltaProfile hr₀.le δc v hr] at hη_le ⊢
    exact ⟨⟨hbox.1.1, hle_δc⟩, ⟨hbox.2.1, hη_le⟩⟩
  · have hd := (hF_deriv r).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) fun s hs ↦ hδ_eq_int s hs)
    rwa [hderiv_Ioc r ⟨hr.1, hr.2.le⟩] at hd
  · have hd : HasDerivWithinAt δ
        (r₀ * centerGop aHat bHat Cgrav δc εc hr₀.le v r₀) (Set.Iic r₀) r₀ := by
      refine (hF_deriv r₀).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hδ_eq_int r₀ ⟨hr₀.le, le_rfl⟩)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀),
        self_mem_nhdsWithin] with s hs0 hsr
      exact hδ_eq_int s ⟨hs0.le, hsr⟩
    rwa [hderiv_Ioc r₀ ⟨hr₀, le_rfl⟩] at hd
  · have hd0 : HasDerivWithinAt δ
        (0 * centerGop aHat bHat Cgrav δc εc hr₀.le v 0) (Set.Ici 0) 0 := by
      refine (hF_deriv 0).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (hδ_eq_int 0 ⟨le_rfl, hr₀.le⟩)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hr₀),
        self_mem_nhdsWithin] with s hs0 hsge
      exact hδ_eq_int s ⟨hsge, hs0.le⟩
    simpa only [zero_mul] using hd0
  · have hc0 : ContinuousWithinAt
        (fun r ↦ r * centerGop aHat bHat Cgrav δc εc hr₀.le v r) (Set.Icc 0 r₀) 0 :=
      (continuous_id.mul hG_cont).continuousWithinAt
    refine hc0.congr (fun s hs ↦ ?_) (by simp)
    by_cases hs0 : s = 0
    · subst hs0; simp
    · simp [hs0, (hderiv_Ioc s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩).symm]

private lemma abs_le_half_mul_sq_of_deriv_le {f : ℝ → ℝ} {r₁ C : ℝ} (hr₁ : 0 < r₁)
    (hf0 : f 0 = 0) (hfc : ContinuousOn f (Set.Icc 0 r₁))
    (hfd : ∀ r ∈ Set.Ioo 0 r₁, DifferentiableAt ℝ f r)
    (hfb : ∀ r ∈ Set.Ioo 0 r₁, |deriv f r| ≤ C * r) :
    ∀ r ∈ Set.Icc 0 r₁, |f r| ≤ C / 2 * r ^ 2 := by
  have hmono : ∀ g : ℝ → ℝ, g 0 = 0 → ContinuousOn g (Set.Icc 0 r₁) →
      (∀ r ∈ Set.Ioo 0 r₁, DifferentiableAt ℝ g r) →
      (∀ r ∈ Set.Ioo 0 r₁, deriv g r ≤ C * r) →
      ∀ r ∈ Set.Icc 0 r₁, g r ≤ C / 2 * r ^ 2 := fun g hg0 hgc hgd hgb r hr ↦ by
    have ha : AntitoneOn (fun s ↦ g s - C / 2 * s ^ 2) (Set.Icc 0 r₁) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 r₁)
        (hgc.sub (continuousOn_const.mul (continuous_pow 2).continuousOn))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hgd s hs).sub
            ((differentiableAt_pow 2).const_mul (C / 2))).differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsq : HasDerivAt (fun x : ℝ ↦ C / 2 * x ^ 2) (C * s) s := by
            convert (hasDerivAt_pow 2 s).const_mul (C / 2) using 1; ring
          have hsub : HasDerivAt (fun x : ℝ ↦ g x - C / 2 * x ^ 2) (deriv g s - C * s) s :=
            (hgd s hs).hasDerivAt.sub hsq
          rw [hsub.deriv]; linarith [hgb s hs])
    have hr' := ha ⟨le_rfl, hr₁.le⟩ hr hr.1; simp only [hg0] at hr'; linarith
  intro r hr; rw [abs_le]
  refine ⟨?_, hmono f hf0 hfc hfd (fun s hs ↦ (abs_le.mp (hfb s hs)).2) r hr⟩
  have hneg := hmono (fun s ↦ -f s) (by simp [hf0]) hfc.neg (fun s hs ↦ (hfd s hs).neg)
    (fun s hs ↦ by
      have hd : HasDerivAt (fun x ↦ -f x) (-deriv f s) s := (hfd s hs).hasDerivAt.neg
      rw [hd.deriv]; linarith [(abs_le.mp (hfb s hs)).1]) r hr
  linarith

/-- Center asymptotics $|\eta(r) - \delta(r)| \le \frac{C_g}{4} r^2$ near $r = 0$. -/
private lemma center_eta_sub_delta_bound
    {aHat bHat : ℝ → ℝ → ℝ} {Cgrav Cg r₁ : ℝ} {δ : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδc : ContinuousOn δ (Set.Icc 0 r₁))
    (hδd : ∀ r ∈ Set.Ioo 0 r₁, DifferentiableAt ℝ δ r)
    (hba : ∀ r ∈ Set.Ioo 0 r₁, |qFn aHat bHat (δ r, meanDensityRatio δ r)| ≤ 1 / 2)
    (hg_bd : ∀ r ∈ Set.Ioo 0 r₁, |hFn aHat Cgrav (δ r, meanDensityRatio δ r)| ≤ Cg)
    (hode : ∀ r ∈ Set.Ioo 0 r₁, deriv δ r =
      qFn aHat bHat (δ r, meanDensityRatio δ r) * (meanDensityRatio δ r - δ r) / r -
      hFn aHat Cgrav (δ r, meanDensityRatio δ r) * r) :
    ∀ r ∈ Set.Icc 0 r₁, |meanDensityRatio δ r - δ r| ≤ Cg / 4 * r ^ 2 := by
  let η := meanDensityRatio δ
  let F : ℝ → ℝ := fun r ↦ r ^ 2 * (η r - δ r)
  have hFc : ContinuousOn F (Set.Icc 0 r₁) :=
    (continuous_pow 2).continuousOn.mul ((continuousOn_meanDensityRatio hr₁ hδc).sub hδc)
  have hFd : ∀ r ∈ Set.Ioo 0 r₁, HasDerivAt F
      (-r * (η r - δ r) * (1 + qFn aHat bHat (δ r, η r)) +
        hFn aHat Cgrav (δ r, η r) * r ^ 3) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h2 := (hasDerivAt_meanDensityRatio hr₁ hδc hr).sub (hδd r hr).hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    change 2 * r * (η r - δ r) + r ^ 2 * (-3 / r * (η r - δ r) - deriv δ r) = _
    rw [hode r hr]; dsimp only [η]; field_simp [hr.1.ne']; ring
  have hF_bd : ∀ r ∈ Set.Icc 0 r₁, |F r| ≤ Cg / 4 * r ^ 4 := fun r hr ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      let ψ : ℝ → ℝ := fun s ↦ Real.sqrt (F s ^ 2 + ε ^ 2) - Cg / 4 * s ^ 4
      have hψc : ContinuousOn ψ (Set.Icc 0 r₁) :=
        (Real.continuous_sqrt.comp_continuousOn ((hFc.pow 2).add continuousOn_const)).sub
          (continuousOn_const.mul (continuous_pow 4).continuousOn)
      have hψd : ∀ s ∈ Set.Ioo 0 r₁, HasDerivAt ψ
          (F s * (-s * (η s - δ s) * (1 + qFn aHat bHat (δ s, η s)) +
            hFn aHat Cgrav (δ s, η s) * s ^ 3) / Real.sqrt (F s ^ 2 + ε ^ 2) - Cg * s ^ 3) s := by
        intro s hs
        have hpos : 0 < F s ^ 2 + ε ^ 2 := by positivity
        have hsq : HasDerivAt (fun x ↦ F x ^ 2 + ε ^ 2) (2 * F s *
            (-s * (η s - δ s) * (1 + qFn aHat bHat (δ s, η s)) +
              hFn aHat Cgrav (δ s, η s) * s ^ 3)) s :=
          (((hFd s hs).pow 2).add_const (ε ^ 2)).congr_deriv (by ring)
        have hp4 : HasDerivAt (fun x : ℝ ↦ Cg / 4 * x ^ 4) (Cg * s ^ 3) s := by
          convert (hasDerivAt_pow 4 s).const_mul (Cg / 4) using 1; ring
        refine (((Real.hasDerivAt_sqrt hpos.ne').comp s hsq).sub hp4).congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
      have hanti : AntitoneOn ψ (Set.Icc 0 r₁) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 r₁) hψc
          (fun s hs ↦ by
            rw [interior_Icc] at hs; exact (hψd s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs; rw [(hψd s hs).deriv]
            have hrt_pos : 0 < Real.sqrt (F s ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
            have hba_ge : 0 ≤ 1 + qFn aHat bHat (δ s, η s) := by linarith [(abs_le.mp (hba s hs)).1]
            have hF_le : |F s| ≤ Real.sqrt (F s ^ 2 + ε ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
            have ht1 : F s * (-s * (η s - δ s) * (1 + qFn aHat bHat (δ s, η s))) ≤ 0 := by
              have heq : F s * (-s * (η s - δ s) * (1 + qFn aHat bHat (δ s, η s))) =
                  -(s ^ 3 * (η s - δ s) ^ 2 * (1 + qFn aHat bHat (δ s, η s))) := by
                simp only [F]; ring
              rw [heq]; exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (pow_nonneg hs.1.le 3)
                (sq_nonneg _)) hba_ge)
            have ht2 : F s * (hFn aHat Cgrav (δ s, η s) * s ^ 3) ≤
                Cg * s ^ 3 * Real.sqrt (F s ^ 2 + ε ^ 2) := by
              have habs : |F s * (hFn aHat Cgrav (δ s, η s) * s ^ 3)| ≤
                  Real.sqrt (F s ^ 2 + ε ^ 2) * (Cg * s ^ 3) := by
                rw [abs_mul (F s), abs_mul (hFn aHat Cgrav _), abs_of_nonneg (pow_nonneg hs.1.le 3)]
                exact mul_le_mul hF_le
                  (mul_le_mul_of_nonneg_right (hg_bd s hs) (pow_nonneg hs.1.le 3))
                  (mul_nonneg (abs_nonneg _) (pow_nonneg hs.1.le 3)) hrt_pos.le
              linarith [(le_abs_self _).trans habs]
            have hdiv := (div_le_iff₀ hrt_pos).mpr (by linarith : F s * (-s * (η s - δ s) *
              (1 + qFn aHat bHat (δ s, η s)) + hFn aHat Cgrav (δ s, η s) * s ^ 3) ≤
              Cg * s ^ 3 * Real.sqrt (F s ^ 2 + ε ^ 2))
            linarith)
      have hψr := hanti ⟨le_rfl, hr₁.le⟩ hr hr.1
      have hψ0 : ψ 0 = ε := by
        simp only [ψ, F, zero_pow two_ne_zero, zero_mul, zero_add, zero_pow (by decide : 4 ≠ 0),
          mul_zero, sub_zero, Real.sqrt_sq hε.le]
      have hF_le : |F r| ≤ Real.sqrt (F r ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      simp only [ψ] at hψr; linarith
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have h1 := hF_bd r hr; simp only [F, abs_mul, abs_of_nonneg (sq_nonneg r)] at h1
    rw [show Cg / 4 * r ^ 4 = r ^ 2 * (Cg / 4 * r ^ 2) by ring] at h1
    exact le_of_mul_le_mul_left h1 (sq_pos_of_pos (lt_of_le_of_ne hr.1 (Ne.symm hr0)))

/-- Local uniqueness near $r = 0$ for any two solutions of `(1.3a)` with
$\delta_1(0) = \delta_2(0) = \delta_c$. -/
theorem local_staticBall_unique
    {aHat bHat : ℝ → ℝ → ℝ} {Cgrav δc a b εc c_a R : ℝ} {La Lb : ℝ≥0} {δ₁ δ₂ : ℝ → ℝ}
    (hCgrav : 0 < Cgrav) (ha : 0 < a) (hεc : 0 < εc) (hc_a : 0 < c_a) (hR : 0 < R)
    (hε_lo : a ≤ δc - εc) (hε_hi : δc + εc ≤ b)
    (hb_diag : ∀ d ∈ Set.Icc a b, bHat d d = 0)
    (ha_lip : LipschitzOnWith La (Function.uncurry aHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (hb_lip : LipschitzOnWith Lb (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (ha_lo : ∀ p ∈ Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc), c_a ≤ aHat p.1 p.2)
    (hδ1_0 : δ₁ 0 = δc) (hδ2_0 : δ₂ 0 = δc)
    (hδ1_c : ContinuousOn δ₁ (Set.Icc 0 R)) (hδ2_c : ContinuousOn δ₂ (Set.Icc 0 R))
    (hδ1_d : ∀ r ∈ Set.Ioo 0 R, DifferentiableAt ℝ δ₁ r)
    (hδ2_d : ∀ r ∈ Set.Ioo 0 R, DifferentiableAt ℝ δ₂ r)
    (hode1 : ∀ r ∈ Set.Ioo 0 R, deriv δ₁ r =
      qFn aHat bHat (δ₁ r, meanDensityRatio δ₁ r) * (meanDensityRatio δ₁ r - δ₁ r) / r -
      hFn aHat Cgrav (δ₁ r, meanDensityRatio δ₁ r) * r)
    (hode2 : ∀ r ∈ Set.Ioo 0 R, deriv δ₂ r =
      qFn aHat bHat (δ₂ r, meanDensityRatio δ₂ r) * (meanDensityRatio δ₂ r - δ₂ r) / r -
      hFn aHat Cgrav (δ₂ r, meanDensityRatio δ₂ r) * r) :
    ∃ r₁ > 0, r₁ < R ∧ Set.EqOn δ₁ δ₂ (Set.Icc 0 r₁) := by
  set box := Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc)
  have hsub : box ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
    Set.prod_mono (Set.Icc_subset_Icc hε_lo hε_hi) (Set.Icc_subset_Icc hε_lo hε_hi)
  have hab : a ≤ b := by linarith
  obtain ⟨Lq, Lh, hLq, hLh⟩ :=
    subset_quotient_lipschitz ha hab hc_a hsub hb_diag ha_lip hb_lip ha_lo
  set Cg : ℝ := Cgrav * b ^ 2 / c_a; have hCg : 0 ≤ Cg := by positivity
  set M : ℝ := Cg + 1; have hM : 0 < M := by linarith
  set ε_sm : ℝ := min εc (c_a / (4 * ((Lb : ℝ) + 1)))
  have hε_sm : 0 < ε_sm := lt_min hεc (div_pos hc_a (by positivity))
  have hnear : ∀ (δ : ℝ → ℝ), δ 0 = δc → ContinuousOn δ (Set.Icc 0 R) →
      ∃ ρ > 0, ∀ r ∈ Set.Icc 0 R, r ≤ ρ →
        |δ r - δc| ≤ ε_sm ∧ |meanDensityRatio δ r - δc| ≤ ε_sm := fun δ h0 hc ↦ by
    obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hc 0 ⟨le_rfl, hR.le⟩) ε_sm hε_sm
    obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((continuousOn_meanDensityRatio hR hc) 0 ⟨le_rfl, hR.le⟩) ε_sm hε_sm
    refine ⟨min ρ₁ ρ₂ / 2, half_pos (lt_min hρ₁ hρ₂), fun r hr hle ↦ ?_⟩
    have hrd1 : dist r 0 < ρ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [min_le_left ρ₁ ρ₂]
    have hrd2 : dist r 0 < ρ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [min_le_right ρ₁ ρ₂]
    have hb1 := (h1 hr hrd1).le; rw [Real.dist_eq, h0] at hb1
    have hb2 := (h2 hr hrd2).le; rw [Real.dist_eq, meanDensityRatio_zero, h0] at hb2
    exact ⟨hb1, hb2⟩
  obtain ⟨ρ₁, hρ₁, hnear1⟩ := hnear δ₁ hδ1_0 hδ1_c
  obtain ⟨ρ₂, hρ₂, hnear2⟩ := hnear δ₂ hδ2_0 hδ2_c
  set Cu : ℝ := 2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M + (Lh : ℝ) + (Lb : ℝ) * M ^ 2 / c_a + 1
  have hCu : 0 < Cu := by
    have : 0 ≤ 2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M + (Lh : ℝ) +
        (Lb : ℝ) * M ^ 2 / c_a := by positivity
    linarith
  set r₁ : ℝ := min (min (R / 2) (min ρ₁ ρ₂)) (Real.sqrt (1 / Cu))
  have hr₁ : 0 < r₁ :=
    lt_min (lt_min (half_pos hR) (lt_min hρ₁ hρ₂)) (Real.sqrt_pos.mpr (div_pos one_pos hCu))
  have hr₁_lt : r₁ < R :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hR)
  have hr₁_sq : Cu * r₁ ^ 2 ≤ 1 := by
    have h2 : r₁ ^ 2 ≤ 1 / Cu := by
      calc r₁ ^ 2 ≤ (Real.sqrt (1 / Cu)) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / Cu)]) (min_le_right _ _)
        _ = 1 / Cu := Real.sq_sqrt (div_nonneg zero_le_one hCu.le)
    exact (le_div_iff₀' hCu).mp (by linarith)
  have hbox_both : ∀ (δ : ℝ → ℝ) (ρ : ℝ),
      (∀ r ∈ Set.Icc 0 R, r ≤ ρ → |δ r - δc| ≤ ε_sm ∧ |meanDensityRatio δ r - δc| ≤ ε_sm) →
      r₁ ≤ ρ → ∀ r ∈ Set.Icc 0 r₁, (δ r, meanDensityRatio δ r) ∈ box ∧
        |qFn aHat bHat (δ r, meanDensityRatio δ r)| ≤ 1 / 2 := fun δ ρ hn hρle r hr ↦ by
    have hsm := hn r ⟨hr.1, hr.2.trans hr₁_lt.le⟩ (hr.2.trans hρle)
    have hmem : (δ r, meanDensityRatio δ r) ∈ box := by
      have h1 := abs_le.mp (hsm.1.trans (min_le_left _ _))
      have h2 := abs_le.mp (hsm.2.trans (min_le_left _ _))
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hb_bd := bHat_abs_le_of_lip_diag hb_diag hb_lip (hsub hmem).1 (hsub hmem).2
    have hed : |meanDensityRatio δ r - δ r| ≤ 2 * (c_a / (4 * ((Lb : ℝ) + 1))) := by
      rw [show meanDensityRatio δ r - δ r = (meanDensityRatio δ r - δc) - (δ r - δc) by ring]
      exact (abs_sub _ _).trans
        (by linarith [hsm.1, hsm.2, min_le_right εc (c_a / (4 * ((Lb : ℝ) + 1)))])
    refine ⟨hmem, ?_⟩
    rw [qFn, abs_div, abs_of_pos (lt_of_lt_of_le hc_a (ha_lo _ hmem))]
    have hnum : |bHat (δ r) (meanDensityRatio δ r)| ≤ c_a / 2 := by
      have hfrac : (Lb : ℝ) / ((Lb : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h1 : (Lb : ℝ) * (2 * (c_a / (4 * ((Lb : ℝ) + 1)))) ≤ c_a / 2 := by
        rw [show (Lb : ℝ) * (2 * (c_a / (4 * ((Lb : ℝ) + 1)))) =
          ((Lb : ℝ) / ((Lb : ℝ) + 1)) * (c_a / 2) by
            field_simp [show (Lb : ℝ) + 1 ≠ 0 by positivity]; ring]
        nlinarith
      exact (hb_bd.trans (mul_le_mul_of_nonneg_left hed (NNReal.coe_nonneg Lb))).trans h1
    exact (div_le_div₀ (by linarith) hnum hc_a (ha_lo _ hmem)).trans
      (by field_simp [hc_a.ne']; linarith)
  have hbox1 := hbox_both δ₁ ρ₁ hnear1
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hbox2 := hbox_both δ₂ ρ₂ hnear2
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hquad_one : ∀ (δ : ℝ → ℝ), δ 0 = δc → ContinuousOn δ (Set.Icc 0 r₁) →
      (∀ r ∈ Set.Ioo 0 r₁, DifferentiableAt ℝ δ r) →
      (∀ r ∈ Set.Icc 0 r₁, (δ r, meanDensityRatio δ r) ∈ box ∧
        |qFn aHat bHat (δ r, meanDensityRatio δ r)| ≤ 1 / 2) →
      (∀ r ∈ Set.Ioo 0 r₁, deriv δ r =
        qFn aHat bHat (δ r, meanDensityRatio δ r) * (meanDensityRatio δ r - δ r) / r -
        hFn aHat Cgrav (δ r, meanDensityRatio δ r) * r) →
      (∀ r ∈ Set.Icc 0 r₁, |meanDensityRatio δ r - δ r| ≤ M * r ^ 2) ∧
      (∀ r ∈ Set.Icc 0 r₁, |δ r - δc| ≤ M / 2 * r ^ 2) := fun δ h0 hc hd hbx hode ↦ by
    have hg_bd : ∀ r ∈ Set.Ioo 0 r₁,
        |hFn aHat Cgrav (δ r, meanDensityRatio δ r)| ≤ Cg := fun r hr ↦ by
      have hmem := (hbx r ⟨hr.1.le, hr.2.le⟩).1
      have hd_pos : 0 < δ r := lt_of_lt_of_le ha (hsub hmem).1.1
      have he_pos : 0 < meanDensityRatio δ r := lt_of_lt_of_le ha (hsub hmem).2.1
      rw [hFn, abs_of_pos (div_pos (mul_pos (mul_pos hCgrav he_pos) hd_pos)
        (lt_of_lt_of_le hc_a (ha_lo _ hmem)))]
      have hmul : meanDensityRatio δ r * δ r ≤ b ^ 2 := by
        rw [sq]
        exact mul_le_mul (hsub hmem).2.2 (hsub hmem).1.2 hd_pos.le (lt_of_lt_of_le ha hab).le
      exact div_le_div₀ (by positivity) (by nlinarith) hc_a (ha_lo _ hmem)
    have hη_M : ∀ r ∈ Set.Icc 0 r₁, |meanDensityRatio δ r - δ r| ≤ M * r ^ 2 := fun r hr ↦
      (center_eta_sub_delta_bound hr₁ hc hd (fun s hs ↦ (hbx s ⟨hs.1.le, hs.2.le⟩).2)
        hg_bd hode r hr).trans (by nlinarith [sq_nonneg r])
    refine ⟨hη_M, abs_le_half_mul_sq_of_deriv_le hr₁ (by simp [h0]) (hc.sub continuousOn_const)
      (fun r hr ↦ (hd r hr).sub_const δc) fun r hr ↦ ?_⟩
    rw [deriv_sub_const, hode r hr]
    have hmem := (hbx r ⟨hr.1.le, hr.2.le⟩).1
    have hb1 := bHat_abs_le_of_lip_diag hb_diag hb_lip (hsub hmem).1 (hsub hmem).2
    have hηr := hη_M r ⟨hr.1.le, hr.2.le⟩
    have hr2_le : r ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by linarith [hr.1, hr₁]) hr.2.le
    have hq1 : |qFn aHat bHat (δ r, meanDensityRatio δ r)| ≤ (Lb : ℝ) * (M * r ^ 2) / c_a := by
      rw [qFn, abs_div, abs_of_pos (lt_of_lt_of_le hc_a (ha_lo _ hmem))]
      exact div_le_div₀ (by positivity)
        (hb1.trans (mul_le_mul_of_nonneg_left hηr (NNReal.coe_nonneg Lb))) hc_a (ha_lo _ hmem)
    have ht1 : |qFn aHat bHat (δ r, meanDensityRatio δ r) *
        (meanDensityRatio δ r - δ r) / r| ≤ r := by
      rw [abs_div, abs_mul, abs_of_pos hr.1]
      have h2 := mul_le_mul hq1 hηr (abs_nonneg _) (by positivity)
      have h3 : ((Lb : ℝ) * (M * r ^ 2) / c_a) * (M * r ^ 2) / r =
          ((Lb : ℝ) * M ^ 2 / c_a * r ^ 2) * r := by field_simp [hr.1.ne']
      have hle1 : (Lb : ℝ) * M ^ 2 / c_a * r₁ ^ 2 ≤ 1 := by
        have h1 : (Lb : ℝ) * M ^ 2 / c_a ≤ Cu := by
          have : 0 ≤ 2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M + (Lh : ℝ) + 1 := by positivity
          linarith
        calc (Lb : ℝ) * M ^ 2 / c_a * r₁ ^ 2
            ≤ Cu * r₁ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r₁)
          _ ≤ 1 := hr₁_sq
      have h4 := (div_le_div_of_nonneg_right h2 hr.1.le).trans_eq h3
      have h5 : (Lb : ℝ) * M ^ 2 / c_a * r ^ 2 * r ≤ (Lb : ℝ) * M ^ 2 / c_a * r₁ ^ 2 * r := by
        gcongr; exact hr.1.le
      nlinarith [hr.1]
    have ht2 : |hFn aHat Cgrav (δ r, meanDensityRatio δ r) * r| ≤ Cg * r := by
      rw [abs_mul, abs_of_pos hr.1]; exact mul_le_mul_of_nonneg_right (hg_bd r hr) hr.1.le
    exact (abs_sub _ _).trans (by linarith)
  have hq1 := hquad_one δ₁ hδ1_0 (hδ1_c.mono (Set.Icc_subset_Icc_right hr₁_lt.le))
    (fun r hr ↦ hδ1_d r ⟨hr.1, hr.2.trans hr₁_lt⟩) hbox1
    (fun r hr ↦ hode1 r ⟨hr.1, hr.2.trans hr₁_lt⟩)
  have hq2 := hquad_one δ₂ hδ2_0 (hδ2_c.mono (Set.Icc_subset_Icc_right hr₁_lt.le))
    (fun r hr ↦ hδ2_d r ⟨hr.1, hr.2.trans hr₁_lt⟩) hbox2
    (fun r hr ↦ hode2 r ⟨hr.1, hr.2.trans hr₁_lt⟩)
  have hstep : ∀ D : ℝ, 0 ≤ D → (∀ r ∈ Set.Icc 0 r₁, |δ₁ r - δ₂ r| ≤ D * r ^ 2) →
      ∀ r ∈ Set.Icc 0 r₁, |δ₁ r - δ₂ r| ≤ D / 2 * r ^ 2 := fun D hD hD_bd ↦
    abs_le_half_mul_sq_of_deriv_le hr₁ (by simp [hδ1_0, hδ2_0])
      ((hδ1_c.mono (Set.Icc_subset_Icc_right hr₁_lt.le)).sub
        (hδ2_c.mono (Set.Icc_subset_Icc_right hr₁_lt.le)))
      (fun r hr ↦ (hδ1_d r ⟨hr.1, hr.2.trans hr₁_lt⟩).sub (hδ2_d r ⟨hr.1, hr.2.trans hr₁_lt⟩))
      fun r hr ↦ by
        have hrIcc : r ∈ Set.Icc 0 r₁ := ⟨hr.1.le, hr.2.le⟩
        have hrR : r ∈ Set.Ioo 0 R := ⟨hr.1, hr.2.trans hr₁_lt⟩
        rw [deriv_fun_sub (hδ1_d r hrR) (hδ2_d r hrR), hode1 r hrR, hode2 r hrR]
        have hη_diff : |meanDensityRatio δ₁ r - meanDensityRatio δ₂ r| ≤ D * r ^ 2 := by
          rw [meanDensityRatio_of_ne_zero δ₁ hr.1.ne', meanDensityRatio_of_ne_zero δ₂ hr.1.ne',
            ← mul_sub, abs_mul, abs_of_pos (div_pos (by norm_num) (pow_pos hr.1 3))]
          have hc1 : ContinuousOn (fun u : ℝ ↦ δ₁ u * u ^ 2) (Set.Icc 0 r) :=
            (hδ1_c.mono (Set.Icc_subset_Icc_right (hr.2.le.trans hr₁_lt.le))).mul
              (continuous_pow 2).continuousOn
          have hc2 : ContinuousOn (fun u : ℝ ↦ δ₂ u * u ^ 2) (Set.Icc 0 r) :=
            (hδ2_c.mono (Set.Icc_subset_Icc_right (hr.2.le.trans hr₁_lt.le))).mul
              (continuous_pow 2).continuousOn
          rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hr.1.le)
            (hc2.intervalIntegrable_of_Icc hr.1.le)]
          have hint : |∫ u in (0 : ℝ)..r, (δ₁ u * u ^ 2 - δ₂ u * u ^ 2)| ≤
              ∫ u in (0 : ℝ)..r, D * u ^ 4 :=
            (intervalIntegral.abs_integral_le_integral_abs hr.1.le).trans
              (intervalIntegral.integral_mono_on hr.1.le
                ((hc1.sub hc2).abs.intervalIntegrable_of_Icc hr.1.le)
                ((continuous_const.mul (continuous_pow 4) : Continuous fun u : ℝ ↦ D * u ^ 4)
                  |>.intervalIntegrable 0 r) fun u hu ↦ by
                  rw [show δ₁ u * u ^ 2 - δ₂ u * u ^ 2 = (δ₁ u - δ₂ u) * u ^ 2 by ring,
                    abs_mul, abs_of_nonneg (sq_nonneg u)]
                  calc |δ₁ u - δ₂ u| * u ^ 2 ≤ (D * u ^ 2) * u ^ 2 :=
                        mul_le_mul_of_nonneg_right
                          (hD_bd u ⟨hu.1, hu.2.trans hr.2.le⟩) (sq_nonneg u)
                    _ = D * u ^ 4 := by ring)
          have hpow4 : ∫ u in (0 : ℝ)..r, D * u ^ 4 = D * (r ^ 5 / 5) := by
            rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
          rw [hpow4] at hint
          have hcalc : 3 / r ^ 3 * (D * (r ^ 5 / 5)) = 3 / 5 * D * r ^ 2 := by
            field_simp [hr.1.ne']
          have h3 := mul_le_mul_of_nonneg_left hint
            (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg hr.1.le 3))
          rw [hcalc] at h3
          have hDr2 : 0 ≤ D * r ^ 2 := mul_nonneg hD (sq_nonneg r)
          linarith
        let p₁ : ℝ × ℝ := (δ₁ r, meanDensityRatio δ₁ r)
        let p₂ : ℝ × ℝ := (δ₂ r, meanDensityRatio δ₂ r)
        have hp1 := (hbox1 r hrIcc).1; have hp2 := (hbox2 r hrIcc).1
        have hdp : dist p₁ p₂ ≤ D * r ^ 2 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le (hD_bd r hrIcc) hη_diff
        have hQd : |qFn aHat bHat p₁ - qFn aHat bHat p₂| ≤ (Lq : ℝ) * (D * r ^ 2) := by
          have h := hLq.dist_le_mul p₁ hp1 p₂ hp2; rw [Real.dist_eq] at h
          exact h.trans (mul_le_mul_of_nonneg_left hdp (NNReal.coe_nonneg Lq))
        have hHd : |hFn aHat Cgrav p₁ - hFn aHat Cgrav p₂| ≤ (Lh : ℝ) * (D * r ^ 2) := by
          have h := hLh.dist_le_mul p₁ hp1 p₂ hp2; rw [Real.dist_eq] at h
          exact h.trans (mul_le_mul_of_nonneg_left hdp (NNReal.coe_nonneg Lh))
        have hQ1 : |qFn aHat bHat p₁| ≤ (Lb : ℝ) * M / c_a * r ^ 2 := by
          rw [qFn, abs_div, abs_of_pos (lt_of_lt_of_le hc_a (ha_lo p₁ hp1))]
          have hb1 := bHat_abs_le_of_lip_diag hb_diag hb_lip (hsub hp1).1 (hsub hp1).2
          calc |bHat p₁.1 p₁.2| / aHat p₁.1 p₁.2
              ≤ ((Lb : ℝ) * (M * r ^ 2)) / c_a := div_le_div₀ (by positivity)
                (hb1.trans (mul_le_mul_of_nonneg_left (hq1.1 r hrIcc) (NNReal.coe_nonneg Lb)))
                hc_a (ha_lo p₁ hp1)
            _ = (Lb : ℝ) * M / c_a * r ^ 2 := by ring
        have hd12 : |(p₁.2 - p₁.1) - (p₂.2 - p₂.1)| ≤ 2 * (D * r ^ 2) := by
          rw [show (p₁.2 - p₁.1) - (p₂.2 - p₂.1) = (p₁.2 - p₂.2) - (p₁.1 - p₂.1) by ring]
          exact (abs_sub _ _).trans (by linarith [hD_bd r hrIcc, hη_diff])
        have ht1 : |qFn aHat bHat p₁ * (p₁.2 - p₁.1) / r - qFn aHat bHat p₂ * (p₂.2 - p₂.1) / r| ≤
            (2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M) * r ^ 2 * (D * r) := by
          rw [← sub_div, abs_div, abs_of_pos hr.1]
          refine (div_le_iff₀ hr.1).mpr ((abs_mul_sub_mul_le _ _ _ _).trans ?_)
          calc |qFn aHat bHat p₁| * |(p₁.2 - p₁.1) - (p₂.2 - p₂.1)| +
                |qFn aHat bHat p₁ - qFn aHat bHat p₂| * |p₂.2 - p₂.1|
              ≤ ((Lb : ℝ) * M / c_a * r ^ 2) * (2 * (D * r ^ 2)) +
                ((Lq : ℝ) * (D * r ^ 2)) * (M * r ^ 2) := by gcongr; exact hq2.1 r hrIcc
            _ = ((2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M) * r ^ 2 * (D * r)) * r := by ring
        have ht2 : |hFn aHat Cgrav p₁ * r - hFn aHat Cgrav p₂ * r| ≤
            (Lh : ℝ) * r ^ 2 * (D * r) := by
          rw [← sub_mul, abs_mul, abs_of_pos hr.1]
          calc |hFn aHat Cgrav p₁ - hFn aHat Cgrav p₂| * r ≤ ((Lh : ℝ) * (D * r ^ 2)) * r :=
                mul_le_mul_of_nonneg_right hHd hr.1.le
            _ = (Lh : ℝ) * r ^ 2 * (D * r) := by ring
        have hr2_le : r ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by linarith [hr.1, hr₁]) hr.2.le
        have hcoeff : (2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M + (Lh : ℝ)) * r ^ 2 ≤ 1 := by
          have h1 : 2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M + (Lh : ℝ) ≤ Cu := by
            have : 0 ≤ (Lb : ℝ) * M ^ 2 / c_a + 1 := by positivity
            linarith
          calc (2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M + (Lh : ℝ)) * r ^ 2
              ≤ Cu * r ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
            _ ≤ Cu * r₁ ^ 2 := mul_le_mul_of_nonneg_left hr2_le hCu.le
            _ ≤ 1 := hr₁_sq
        have hre : (qFn aHat bHat p₁ * (p₁.2 - p₁.1) / r - hFn aHat Cgrav p₁ * r) -
            (qFn aHat bHat p₂ * (p₂.2 - p₂.1) / r - hFn aHat Cgrav p₂ * r) =
            (qFn aHat bHat p₁ * (p₁.2 - p₁.1) / r - qFn aHat bHat p₂ * (p₂.2 - p₂.1) / r) -
            (hFn aHat Cgrav p₁ * r - hFn aHat Cgrav p₂ * r) := by ring
        rw [hre]
        calc |(qFn aHat bHat p₁ * (p₁.2 - p₁.1) / r - qFn aHat bHat p₂ * (p₂.2 - p₂.1) / r) -
              (hFn aHat Cgrav p₁ * r - hFn aHat Cgrav p₂ * r)|
            ≤ (2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M) * r ^ 2 * (D * r) +
              (Lh : ℝ) * r ^ 2 * (D * r) := (abs_sub _ _).trans (add_le_add ht1 ht2)
          _ = ((2 * (Lb : ℝ) * M / c_a + (Lq : ℝ) * M + (Lh : ℝ)) * r ^ 2) * (D * r) := by ring
          _ ≤ 1 * (D * r) := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hD hr.1.le)
          _ = D * r := one_mul _
  have hiter : ∀ n : ℕ, ∀ r ∈ Set.Icc 0 r₁, |δ₁ r - δ₂ r| ≤ M * (1 / 2 : ℝ) ^ n * r ^ 2 := by
    intro n; induction n with
    | zero =>
      intro r hr; simp only [pow_zero, mul_one]
      rw [show δ₁ r - δ₂ r = (δ₁ r - δc) - (δ₂ r - δc) by ring]
      exact (abs_sub _ _).trans (by linarith [hq1.2 r hr, hq2.2 r hr])
    | succ k ih =>
      intro r hr; exact (hstep (M * (1 / 2 : ℝ) ^ k) (by positivity) ih r hr).trans_eq (by ring)
  refine ⟨r₁, hr₁, hr₁_lt, fun r hr ↦ ?_⟩
  have hle0 : |δ₁ r - δ₂ r| ≤ 0 := by
    have htend : Tendsto (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n * r ^ 2) atTop (𝓝 0) := by
      have h12 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h12.const_mul M).mul_const (r ^ 2)
    exact ge_of_tendsto' htend (fun n ↦ hiter n r hr)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

end Papers.arxiv_2104_11131
