module

public import Papers.arxiv_2112_12806.PathSpace

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for the Literal Path Space and Exact Characterization of `RepPathSpace`

Formal counterexamples demonstrating that the literal trajectory space
$\Omega_{\mathfrak{s}}^T = C_b^1((-\infty, T]; \mathbb{R}^d) \cap C_{\mathfrak{s}}((-\infty, T];
\mathbb{R}^d) \cap \{\dot\gamma|_{[0, T]} \in C_{2\mathfrak{s}}([0, T]; \mathbb{R}^d)\}$ equipped
with the norm $\lVert \gamma \rVert_{L^\infty(-\infty, T)} +
\lVert \dot\gamma \rVert_{L^\infty(0, T)}$ from `arXiv:2112.12806` is neither complete nor
separable, together with an exact characterization showing that `RepPathSpace s T d` imposes
only the mathematically necessary global $2\mathfrak{s}$-Lipschitz velocity condition on
$(-\infty, T]$ (with no asymptotic decay or limit assumption as $t \to -\infty$) and is therefore
complete but genuinely non-separable.

## Main declarations

* `InLiteralOmega`: literal membership predicate (15) from `arXiv:2112.12806`.
* `RepPathSpace.inLiteralOmega`: every represented path in `RepPathSpace s T d`
  satisfies `InLiteralOmega s T`.
* `exists_repPathSpace_iff_inLiteralOmega_and_vel_lip`: exact equivalence characterizing
  `RepPathSpace s T d` as `InLiteralOmega s T` plus global $2\mathfrak{s}$-Lipschitz velocity on
  $(-\infty, T]$, with zero asymptotic decay at $-\infty$.
* `literal_omega_not_complete`: explicit smooth sequence in `InLiteralOmega s T`
  that is uniformly Cauchy in the literal norm whose uniform limit has a corner at $t = -1 < T$.
* `literal_omega_not_separable`: uncountable family in `InLiteralOmega s T`
  indexed by `ℕ → Bool` pairwise separated by $\mathfrak{s}/\pi > 0$ in $L^\infty(-\infty, T)$.
* `repPathSpace_not_separable`: `RepPathSpace s T d` is itself genuinely non-separable for
  $s > 0, d > 0$ (retaining bounded persistent oscillations as $t \to -\infty$).

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2: equation (15) (`InLiteralOmega`) and equation (16) (literal norm).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2112_12806

section LiteralErrata

/-- Literal path space `\Omega_s^T` from (15) in `arXiv:2112.12806`:
bounded `C^1` trajectories on `(-∞, T]` that are globally `s`-Lipschitz on `(-∞, T]` with
`2s`-Lipschitz derivative on `[0, T]`. -/
@[expose] def InLiteralOmega (s T : ℝ) {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ B : ℝ, ∀ t ≤ T, ‖γ t‖ ≤ B) ∧
    (∀ t₁ ≤ T, ∀ t₂ ≤ T, ‖γ t₁ - γ t₂‖ ≤ s * |t₁ - t₂|) ∧
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn v (Iic T) ∧
      (∀ t ≤ T, HasDerivWithinAt γ (v t) (Iic T) t) ∧
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂|

/-- Every represented path in `RepPathSpace s T d` satisfies the literal membership predicate
`InLiteralOmega s T`. -/
lemma RepPathSpace.inLiteralOmega {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    InLiteralOmega s T γ.pos :=
  ⟨⟨‖γ.posMap‖, fun t ht ↦ by
      rw [RepPathSpace.pos_def, clampIic_of_le ht]
      exact γ.posMap.norm_coe_le_norm ⟨t, ht⟩⟩,
    fun t₁ ht₁ t₂ ht₂ ↦ γ.norm_pos_sub_le ht₁ ht₂,
    γ.vel, γ.continuousOn_vel, fun _ ht ↦ γ.hasDerivWithinAt_pos ht,
    fun _ ht₁ _ ht₂ ↦ γ.norm_vel_sub_le ht₁.2 ht₂.2⟩

/-- Exact characterization of `RepPathSpace s T d`: a trajectory on `(-∞, T]` is represented by
an element of `RepPathSpace s T d` if and only if it satisfies `InLiteralOmega s T` and its
velocity is globally `2s`-Lipschitz on `(-∞, T]`. In particular, no limit or decay as
`t → -∞` is assumed. -/
theorem exists_repPathSpace_iff_inLiteralOmega_and_vel_lip {s T : ℝ} {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} :
    (∃ ξ : RepPathSpace s T d, ∀ t ≤ T, ξ.pos t = γ t) ↔
      InLiteralOmega s T γ ∧
      ∃ v : ℝ → EuclideanSpace ℝ (Fin d),
        ContinuousOn v (Iic T) ∧
        (∀ t ≤ T, HasDerivWithinAt γ (v t) (Iic T) t) ∧
        ∀ t₁ ≤ T, ∀ t₂ ≤ T, ‖v t₁ - v t₂‖ ≤ 2 * s * |t₁ - t₂| := by
  constructor
  · rintro ⟨ξ, hξ⟩
    have hγ_om : InLiteralOmega s T γ := by
      have hξ_om := ξ.inLiteralOmega
      refine ⟨?_, ?_, ξ.vel, ξ.continuousOn_vel, ?_, ?_⟩
      · obtain ⟨B, hB⟩ := hξ_om.1
        exact ⟨B, fun t ht ↦ by rw [← hξ t ht]; exact hB t ht⟩
      · intro t₁ ht₁ t₂ ht₂
        rw [← hξ t₁ ht₁, ← hξ t₂ ht₂]
        exact hξ_om.2.1 t₁ ht₁ t₂ ht₂
      · intro t ht
        exact (ξ.hasDerivWithinAt_pos ht).congr (fun u hu ↦ (hξ u hu).symm) (hξ t ht).symm
      · intro t₁ ht₁ t₂ ht₂
        exact ξ.norm_vel_sub_le ht₁.2 ht₂.2
    refine ⟨hγ_om, ξ.vel, ξ.continuousOn_vel, fun t ht ↦ ?_,
      fun t₁ ht₁ t₂ ht₂ ↦ ξ.norm_vel_sub_le ht₁ ht₂⟩
    exact (ξ.hasDerivWithinAt_pos ht).congr (fun u hu ↦ (hξ u hu).symm) (hξ t ht).symm
  · rintro ⟨⟨⟨B, hB⟩, hγ_lip, _⟩, v, hv_cont, hv_der, hv_lip⟩
    have hv_bd : ∀ t ≤ T, ‖v t‖ ≤ s := fun t ht ↦ by
      have htend : Tendsto (fun k : ℕ ↦
          slope γ t (t - ((k : ℝ) + 1)⁻¹)) atTop (𝓝 (v t)) := by
        refine (hasDerivWithinAt_iff_tendsto_slope.mp (hv_der t ht)).comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
        · simpa using (tendsto_const_nhds (x := t)).sub
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        · have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          exact ⟨show t - ((k : ℝ) + 1)⁻¹ ≤ T by linarith,
            show t - ((k : ℝ) + 1)⁻¹ ≠ t by linarith⟩
      refine le_of_tendsto htend.norm (Eventually.of_forall fun k ↦ ?_)
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
        show (t - ((k : ℝ) + 1)⁻¹) - t = -((k : ℝ) + 1)⁻¹ by ring, abs_neg, abs_of_pos hk]
      have hlip := hγ_lip (t - ((k : ℝ) + 1)⁻¹) (by linarith) t ht
      rw [show (t - ((k : ℝ) + 1)⁻¹) - t = -((k : ℝ) + 1)⁻¹ by ring, abs_neg, abs_of_pos hk] at hlip
      have hmul := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hk.le)
      refine hmul.trans_eq ?_
      field_simp [hk.ne']
    have hγ_cont : ContinuousOn γ (Iic T) :=
      fun t ht ↦ (hv_der t ht).continuousWithinAt
    let xM : BoundedPath T d :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Iic T ↦ γ t)
        (continuousOn_iff_continuous_domRestrict.mp hγ_cont)
        (max B 0) fun t ↦ (hB t t.2).trans (le_max_left B 0)
    let vM : BoundedPath T d :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Iic T ↦ v t)
        (continuousOn_iff_continuous_domRestrict.mp hv_cont)
        s fun t ↦ hv_bd t t.2
    refine ⟨RepPathSpace.mk xM vM ((isRepPath_iff s T (xM, vM)).mpr ⟨fun t ↦ hv_bd t t.2,
        fun t₁ t₂ ↦ hv_lip t₁ t₁.2 t₂ t₂.2, fun t₁ t₂ ↦ ?_⟩), fun t ht ↦ ?_⟩
    · have hftc : ∀ a b : ℝ, a ≤ b → b ≤ T → γ b - γ a = ∫ u in a..b, v u := fun a b hab hbT ↦ by
        have hint : IntervalIntegrable v volume a b := by
          refine (hv_cont.mono ?_).intervalIntegrable
          rw [uIcc_of_le hab]
          exact fun u hu ↦ hu.2.trans hbT
        have hcont_ab : ContinuousOn γ (Icc a b) :=
          hγ_cont.mono fun u hu ↦ hu.2.trans hbT
        have hder_oo : ∀ u ∈ Ioo a b, HasDerivAt γ (v u) u := fun u hu ↦
          (hv_der u (hu.2.le.trans hbT)).hasDerivAt (Iic_mem_nhds (hu.2.trans_le hbT))
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_ab hder_oo hint).symm
      have heq_int : ∫ u in (t₁ : ℝ)..(t₂ : ℝ), vM (clampIic T u) =
          ∫ u in (t₁ : ℝ)..(t₂ : ℝ), v u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have huT : u ≤ T := by
          rcases mem_uIcc.mp hu with ⟨_, h⟩ | ⟨_, h⟩
          · exact h.trans t₂.2
          · exact h.trans t₁.2
        change v (clampIic T u) = v u
        rw [clampIic_of_le huT]
      change γ t₂ - γ t₁ = ∫ u in (t₁ : ℝ)..(t₂ : ℝ), vM (clampIic T u)
      rw [heq_int]
      rcases le_total (t₁ : ℝ) (t₂ : ℝ) with h12 | h21
      · exact hftc t₁ t₂ h12 t₂.2
      · rw [intervalIntegral.integral_symm, ← hftc t₂ t₁ h21 t₁.2, neg_sub]
    · rw [RepPathSpace.pos_def, clampIic_of_le ht]
      rfl

private lemma sqrt_sq_add_sq_sub_abs_le (u ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ √(u ^ 2 + ε ^ 2) - |u| ∧ √(u ^ 2 + ε ^ 2) - |u| ≤ ε := by
  constructor
  · rw [sub_nonneg, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  · rw [sub_le_iff_le_add]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg hε (abs_nonneg u), by
      nlinarith [sq_abs u, abs_nonneg u, hε]⟩

private lemma sqrt_sq_add_sq_sub_le_abs (a b ε : ℝ) :
    |√(a ^ 2 + ε ^ 2) - √(b ^ 2 + ε ^ 2)| ≤ |a - b| := by
  have hsq : |√(a ^ 2 + ε ^ 2) - √(b ^ 2 + ε ^ 2)| *
      (√(a ^ 2 + ε ^ 2) + √(b ^ 2 + ε ^ 2)) = |a + b| * |a - b| := by
    have ha : 0 ≤ √(a ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
    have hb : 0 ≤ √(b ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
    rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul,
      show (√(a ^ 2 + ε ^ 2) - √(b ^ 2 + ε ^ 2)) * (√(a ^ 2 + ε ^ 2) + √(b ^ 2 + ε ^ 2)) =
        √(a ^ 2 + ε ^ 2) ^ 2 - √(b ^ 2 + ε ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← abs_mul]
    congr 1; ring
  by_cases h0 : √(a ^ 2 + ε ^ 2) + √(b ^ 2 + ε ^ 2) = 0
  · have ha0 : √(a ^ 2 + ε ^ 2) = 0 :=
      le_antisymm (by linarith [Real.sqrt_nonneg (b ^ 2 + ε ^ 2)]) (Real.sqrt_nonneg _)
    have hb0 : √(b ^ 2 + ε ^ 2) = 0 :=
      le_antisymm (by linarith [Real.sqrt_nonneg (a ^ 2 + ε ^ 2)]) (Real.sqrt_nonneg _)
    rw [ha0, hb0, sub_zero, abs_zero]
    exact abs_nonneg _
  · have hpos : 0 < √(a ^ 2 + ε ^ 2) + √(b ^ 2 + ε ^ 2) :=
      lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm h0)
    have hsum : |a + b| ≤ √(a ^ 2 + ε ^ 2) + √(b ^ 2 + ε ^ 2) := by
      have hsq_le (x : ℝ) : |x| ≤ √(x ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      exact (abs_add_le a b).trans (add_le_add (hsq_le a) (hsq_le b))
    refine le_of_mul_le_mul_right (hsq.le.trans ?_) hpos
    rw [mul_comm |a - b|]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private lemma hasDerivAt_regAbs (a ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun x ↦ √((x + a) ^ 2 + ε ^ 2))
      ((t + a) / √((t + a) ^ 2 + ε ^ 2)) t := by
  have hpos : 0 < (t + a) ^ 2 + ε ^ 2 := by positivity
  have hinner : HasDerivAt (fun x ↦ (x + a) ^ 2 + ε ^ 2) (2 * (t + a)) t := by
    have h1 : HasDerivAt (fun x ↦ x + a) 1 t := (hasDerivAt_id t).add_const a
    simpa using (h1.pow 2).add_const (ε ^ 2)
  convert (hinner.sqrt hpos.ne') using 1
  ring

private lemma hasDerivAt_regUnit {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (fun x ↦ x / √(x ^ 2 + ε ^ 2))
      (ε ^ 2 / (√(u ^ 2 + ε ^ 2) * (u ^ 2 + ε ^ 2))) u := by
  have hpos : 0 < u ^ 2 + ε ^ 2 := by positivity
  have hsq : √(u ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_den : HasDerivAt (fun x ↦ √(x ^ 2 + ε ^ 2)) (u / √(u ^ 2 + ε ^ 2)) u := by
    simpa using hasDerivAt_regAbs 0 ε hε u
  refine ((hasDerivAt_id u).div hd_den hsq).congr_deriv ?_
  have hsq2 : √(u ^ 2 + ε ^ 2) ^ 2 = u ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
  calc
    (1 * √(u ^ 2 + ε ^ 2) - u * (u / √(u ^ 2 + ε ^ 2))) / √(u ^ 2 + ε ^ 2) ^ 2
        = ((√(u ^ 2 + ε ^ 2) ^ 2 - u ^ 2) / √(u ^ 2 + ε ^ 2)) / (u ^ 2 + ε ^ 2) := by
          rw [hsq2]; field_simp [hsq]; rw [hsq2]
    _ = ε ^ 2 / (√(u ^ 2 + ε ^ 2) * (u ^ 2 + ε ^ 2)) := by
          rw [hsq2, div_div, show u ^ 2 + ε ^ 2 - u ^ 2 = ε ^ 2 by ring]

/-- **Erratum witness (completeness of `\eqref{def:OmegasT}` under `\eqref{def:norm}`)**:
for any `T ≥ 0`, `s > 0`, and `d > 0`, there is a sequence in `InLiteralOmega s T` that is
uniformly Cauchy in `‖γ‖_{L^∞(-∞, T)} + ‖γ'‖_{L^∞(0, T)}` whose uniform limit has a corner at
`t = -1 < T` and therefore fails to lie in `InLiteralOmega s T`. -/
theorem literal_omega_not_complete {T s : ℝ} {d : ℕ}
    (hT : 0 ≤ T) (hs : 0 < s) (hd : 0 < d) :
    ∃ γ : ℕ → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ n, InLiteralOmega s T (γ n)) ∧
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        (∀ t ≤ T, ‖γ m t - γ n t‖ ≤ ε) ∧
        (∀ t ∈ Icc 0 T, ‖deriv (γ m) t - deriv (γ n) t‖ ≤ ε)) ∧
      ¬ ∃ lim : ℝ → EuclideanSpace ℝ (Fin d),
        InLiteralOmega s T lim ∧
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ≤ T, ‖γ n t - lim t‖ ≤ ε := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let εs : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let g : ℕ → ℝ → ℝ := fun n t ↦
    (s / 2) * (√((t + 2) ^ 2 + εs n ^ 2) - √((t + 1) ^ 2 + εs n ^ 2) - 1)
  let g' : ℕ → ℝ → ℝ := fun n t ↦
    (s / 2) * ((t + 2) / √((t + 2) ^ 2 + εs n ^ 2) - (t + 1) / √((t + 1) ^ 2 + εs n ^ 2))
  let γ : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun n t ↦ (g n t) • e₀
  have hε_pos : ∀ n, 0 < εs n := fun n ↦ inv_pos.mpr (by positivity)
  have hder : ∀ n t, HasDerivAt (γ n) ((g' n t) • e₀) t := fun n t ↦ by
    have hd2 := hasDerivAt_regAbs 2 (εs n) (hε_pos n) t
    have hd1 := hasDerivAt_regAbs 1 (εs n) (hε_pos n) t
    exact (((hd2.sub hd1).sub_const 1).const_mul (s / 2)).smul_const e₀
  have hcont_g' : ∀ n, Continuous (g' n) := fun n ↦ by
    refine Continuous.const_mul (Continuous.sub ?_ ?_) (s / 2)
    · exact (continuous_id.add continuous_const).div
        (Real.continuous_sqrt.comp (((continuous_id.add continuous_const).pow 2).add
          continuous_const)) fun t ↦ (Real.sqrt_pos.mpr (by positivity :
            0 < (t + 2) ^ 2 + εs n ^ 2)).ne'
    · exact (continuous_id.add continuous_const).div
        (Real.continuous_sqrt.comp (((continuous_id.add continuous_const).pow 2).add
          continuous_const)) fun t ↦ (Real.sqrt_pos.mpr (by positivity :
            0 < (t + 1) ^ 2 + εs n ^ 2)).ne'
  refine ⟨γ, fun n ↦ ?_, fun δ hδ ↦ ?_, fun ⟨lim, hlim_om, hlim_unif⟩ ↦ ?_⟩
  · refine ⟨⟨s, fun t _ ↦ ?_⟩, fun t₁ _ t₂ _ ↦ ?_,
        fun t ↦ (g' n t) • e₀, (hcont_g' n).continuousOn.smul continuousOn_const,
        fun t _ ↦ (hder n t).hasDerivWithinAt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    · rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hs)]
      have hsub := sqrt_sq_add_sq_sub_le_abs (t + 2) (t + 1) (εs n)
      rw [show (t + 2) - (t + 1) = 1 by ring, abs_one] at hsub
      have htri : |√((t + 2) ^ 2 + εs n ^ 2) - √((t + 1) ^ 2 + εs n ^ 2) - 1| ≤
          |√((t + 2) ^ 2 + εs n ^ 2) - √((t + 1) ^ 2 + εs n ^ 2)| + |(1 : ℝ)| :=
        abs_sub _ _
      have h1_abs : |(1 : ℝ)| = 1 := abs_one
      exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hsub h1_abs.le))
        (half_pos hs).le).trans_eq (by ring)
    · refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hder n t).hasDerivWithinAt) (fun t _ ↦ ?_) (mem_univ t₂) (mem_univ t₁)
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hs)]
      have hle1 (a : ℝ) : |a / √(a ^ 2 + εs n ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have htri : |(t + 2) / √((t + 2) ^ 2 + εs n ^ 2) -
          (t + 1) / √((t + 1) ^ 2 + εs n ^ 2)| ≤
          |(t + 2) / √((t + 2) ^ 2 + εs n ^ 2)| +
          |(t + 1) / √((t + 1) ^ 2 + εs n ^ 2)| :=
        abs_sub _ _
      exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add (hle1 (t + 2)) (hle1 (t + 1))))
        (half_pos hs).le).trans_eq (by ring)
    · have hphi : ∀ x₁ ∈ Icc 0 T, ∀ x₂ ∈ Icc 0 T,
          |(x₁ + 2) / √((x₁ + 2) ^ 2 + εs n ^ 2) - (x₂ + 2) / √((x₂ + 2) ^ 2 + εs n ^ 2)| ≤
            |x₁ - x₂| ∧
          |(x₁ + 1) / √((x₁ + 1) ^ 2 + εs n ^ 2) - (x₂ + 1) / √((x₂ + 1) ^ 2 + εs n ^ 2)| ≤
            |x₁ - x₂| := by
        intro x₁ hx₁ x₂ hx₂
        have hlip_u : ∀ u₁ ∈ Ici (1 : ℝ), ∀ u₂ ∈ Ici (1 : ℝ),
            |u₁ / √(u₁ ^ 2 + εs n ^ 2) - u₂ / √(u₂ ^ 2 + εs n ^ 2)| ≤ |u₁ - u₂| := by
          intro u₁ hu₁ u₂ hu₂
          have hbd := (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (C := (1 : ℝ))
            (fun u _ ↦ (hasDerivAt_regUnit (hε_pos n) u).hasDerivWithinAt) (fun u hu ↦ by
              have hu1 : 1 ≤ u := hu
              have hpos : 0 < u ^ 2 + εs n ^ 2 := by positivity
              have hge1 : 1 ≤ u ^ 2 + εs n ^ 2 := by nlinarith [sq_nonneg (εs n)]
              have hsq1 : 1 ≤ √(u ^ 2 + εs n ^ 2) :=
                by simpa using Real.sqrt_le_sqrt hge1
              rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
                (mul_nonneg (Real.sqrt_nonneg _) hpos.le))]
              refine div_le_one_of_le₀ ?_ (mul_nonneg (Real.sqrt_nonneg _) hpos.le)
              calc
                εs n ^ 2 ≤ u ^ 2 + εs n ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                _ = 1 * (u ^ 2 + εs n ^ 2) := (one_mul _).symm
                _ ≤ √(u ^ 2 + εs n ^ 2) * (u ^ 2 + εs n ^ 2) :=
                    mul_le_mul_of_nonneg_right hsq1 hpos.le)
            hu₂ hu₁
          simpa only [Real.norm_eq_abs, one_mul, Real.dist_eq] using hbd
        refine ⟨?_, ?_⟩
        · simpa [show x₁ + 2 - (x₂ + 2) = x₁ - x₂ by ring] using
            hlip_u (x₁ + 2) (show (1 : ℝ) ≤ x₁ + 2 by linarith [hx₁.1])
              (x₂ + 2) (show (1 : ℝ) ≤ x₂ + 2 by linarith [hx₂.1])
        · simpa [show x₁ + 1 - (x₂ + 1) = x₁ - x₂ by ring] using
            hlip_u (x₁ + 1) (show (1 : ℝ) ≤ x₁ + 1 by linarith [hx₁.1])
              (x₂ + 1) (show (1 : ℝ) ≤ x₂ + 1 by linarith [hx₂.1])
      obtain ⟨h2, h1⟩ := hphi t₁ ht₁ t₂ ht₂
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs,
        show g' n t₁ - g' n t₂ = (s / 2) *
          (((t₁ + 2) / √((t₁ + 2) ^ 2 + εs n ^ 2) - (t₂ + 2) / √((t₂ + 2) ^ 2 + εs n ^ 2)) -
           ((t₁ + 1) / √((t₁ + 1) ^ 2 + εs n ^ 2) - (t₂ + 1) / √((t₂ + 1) ^ 2 + εs n ^ 2)))
          by simp only [g']; ring,
        abs_mul, abs_of_pos (half_pos hs)]
      have htri : |((t₁ + 2) / √((t₁ + 2) ^ 2 + εs n ^ 2) -
          (t₂ + 2) / √((t₂ + 2) ^ 2 + εs n ^ 2)) -
          ((t₁ + 1) / √((t₁ + 1) ^ 2 + εs n ^ 2) -
          (t₂ + 1) / √((t₂ + 1) ^ 2 + εs n ^ 2))| ≤ |t₁ - t₂| + |t₁ - t₂| :=
        (abs_sub _ _).trans (add_le_add h2 h1)
      refine (mul_le_mul_of_nonneg_left htri (half_pos hs).le).trans ?_
      linarith [mul_nonneg hs.le (abs_nonneg (t₁ - t₂))]
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * s / δ)
    have hε_bd : ∀ k ≥ N, s * εs k ≤ δ / 2 := fun k hk ↦ by
      have hk1 : 2 * s / δ < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hmul : s < (δ / 2) * ((k : ℝ) + 1) := by
        have := (div_lt_iff₀ hδ).mp hk1
        linarith
      simpa [εs, div_eq_mul_inv] using (mul_inv_le_iff₀ hkpos).mpr hmul.le
    let g₀ : ℝ → ℝ := fun t ↦ (s / 2) * (|t + 2| - |t + 1| - 1)
    have hpos_approx : ∀ k t, |g k t - g₀ t| ≤ s * εs k := fun k t ↦ by
      have h2 := sqrt_sq_add_sq_sub_abs_le (t + 2) (εs k) (hε_pos k).le
      have h1 := sqrt_sq_add_sq_sub_abs_le (t + 1) (εs k) (hε_pos k).le
      rw [show g k t - g₀ t = (s / 2) *
          ((√((t + 2) ^ 2 + εs k ^ 2) - |t + 2|) - (√((t + 1) ^ 2 + εs k ^ 2) - |t + 1|))
          by simp only [g, g₀]; ring, abs_mul, abs_of_pos (half_pos hs)]
      have hdiff : |(√((t + 2) ^ 2 + εs k ^ 2) - |t + 2|) -
          (√((t + 1) ^ 2 + εs k ^ 2) - |t + 1|)| ≤ 2 * εs k := by
        have hab := (abs_sub (√((t + 2) ^ 2 + εs k ^ 2) - |t + 2|)
          (√((t + 1) ^ 2 + εs k ^ 2) - |t + 1|)).trans (add_le_add
            (le_of_eq (abs_of_nonneg h2.1)) (le_of_eq (abs_of_nonneg h1.1)))
        linarith [h2.2, h1.2]
      linarith [mul_le_mul_of_nonneg_left hdiff (half_pos hs).le]
    have hder_approx : ∀ k, ∀ t ∈ Icc 0 T, |g' k t| ≤ s * εs k := fun k t ht ↦ by
      have hunit (u : ℝ) (hu : 1 ≤ u) : |1 - u / √(u ^ 2 + εs k ^ 2)| ≤ εs k := by
        have hpos : 0 < u ^ 2 + εs k ^ 2 := by positivity
        have hsqrt_ge : u ≤ √(u ^ 2 + εs k ^ 2) :=
          (Real.sqrt_sq (by positivity : 0 ≤ u)).symm.le.trans
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (εs k))))
        have hdiv : u / √(u ^ 2 + εs k ^ 2) ≤ 1 :=
          div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.mpr hdiv),
          one_sub_div (Real.sqrt_pos.mpr hpos).ne']
        refine (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans
          (div_le_self (hε_pos k).le (hu.trans hsqrt_ge))
        simpa [abs_of_nonneg (by positivity : 0 ≤ u)] using
          (sqrt_sq_add_sq_sub_abs_le u (εs k) (hε_pos k).le).2
      rw [show g' k t = (s / 2) *
          ((1 - (t + 1) / √((t + 1) ^ 2 + εs k ^ 2)) -
           (1 - (t + 2) / √((t + 2) ^ 2 + εs k ^ 2))) by simp only [g']; ring,
        abs_mul, abs_of_pos (half_pos hs)]
      have h1 := hunit (t + 1) (by linarith [ht.1])
      have h2 := hunit (t + 2) (by linarith [ht.1])
      have htri : |(1 - (t + 1) / √((t + 1) ^ 2 + εs k ^ 2)) -
          (1 - (t + 2) / √((t + 2) ^ 2 + εs k ^ 2))| ≤ εs k + εs k :=
        (abs_sub _ _).trans (add_le_add h1 h2)
      linarith [mul_le_mul_of_nonneg_left htri (half_pos hs).le]
    refine ⟨N, fun m hm n hn ↦ ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩⟩
    · rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
      calc
        |g m t - g n t| ≤ |g m t - g₀ t| + |g₀ t - g n t| := abs_sub_le _ _ _
        _ ≤ s * εs m + s * εs n := by
            rw [abs_sub_comm (g₀ t)]
            exact add_le_add (hpos_approx m t) (hpos_approx n t)
        _ ≤ δ / 2 + δ / 2 := add_le_add (hε_bd m hm) (hε_bd n hn)
        _ = δ := add_halves δ
    · rw [(hder m t).deriv, (hder n t).deriv, ← sub_smul, norm_smul, he₀, mul_one,
        Real.norm_eq_abs]
      calc
        |g' m t - g' n t| ≤ |g' m t| + |g' n t| := abs_sub _ _
        _ ≤ s * εs m + s * εs n := add_le_add (hder_approx m t ht) (hder_approx n t ht)
        _ ≤ δ / 2 + δ / 2 := add_le_add (hε_bd m hm) (hε_bd n hn)
        _ = δ := add_halves δ
  · let g₀ : ℝ → ℝ := fun t ↦ (s / 2) * (|t + 2| - |t + 1| - 1)
    have hlim_eq : ∀ t ≤ T, lim t = (g₀ t) • e₀ := fun t ht ↦ by
      have htend_γ : Tendsto (fun n ↦ γ n t) atTop (𝓝 (lim t)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := hlim_unif (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm]
        exact (hN n hn t ht).trans_lt (half_lt_self hε)
      have htend_g₀ : Tendsto (fun n ↦ γ n t) atTop (𝓝 ((g₀ t) • e₀)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (s / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm, ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
        have h2 := sqrt_sq_add_sq_sub_abs_le (t + 2) (εs n) (hε_pos n).le
        have h1 := sqrt_sq_add_sq_sub_abs_le (t + 1) (εs n) (hε_pos n).le
        have hlt : s * εs n < ε := by
          have hn1 : s / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hm := (div_lt_iff₀ hε).mp hn1
          simpa [εs, div_eq_mul_inv] using (mul_inv_lt_iff₀ hn_pos).mpr (by linarith)
        refine lt_of_le_of_lt ?_ hlt
        rw [show g n t - g₀ t = (s / 2) *
            ((√((t + 2) ^ 2 + εs n ^ 2) - |t + 2|) - (√((t + 1) ^ 2 + εs n ^ 2) - |t + 1|))
            by simp only [g, g₀]; ring, abs_mul, abs_of_pos (half_pos hs)]
        have htri : |(√((t + 2) ^ 2 + εs n ^ 2) - |t + 2|) -
            (√((t + 1) ^ 2 + εs n ^ 2) - |t + 1|)| ≤ 2 * εs n := by
          have hab := (abs_sub (√((t + 2) ^ 2 + εs n ^ 2) - |t + 2|)
            (√((t + 1) ^ 2 + εs n ^ 2) - |t + 1|)).trans (add_le_add
              (le_of_eq (abs_of_nonneg h2.1)) (le_of_eq (abs_of_nonneg h1.1)))
          linarith [h2.2, h1.2]
        linarith [mul_le_mul_of_nonneg_left htri (half_pos hs).le]
      exact tendsto_nhds_unique htend_γ htend_g₀
    obtain ⟨v, _, hv_der, _⟩ := hlim_om.2.2
    have hder_m1 : HasDerivAt lim (v (-1)) (-1) :=
      (hv_der (-1) (by linarith)).hasDerivAt (Iic_mem_nhds (by linarith))
    let coord : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) ⟨0, hd⟩
    have hder_c : HasDerivAt (fun t ↦ coord (lim t)) (coord (v (-1))) (-1) :=
      coord.hasFDerivAt.comp_hasDerivAt (-1) hder_m1
    have hcoord_e₀ : coord e₀ = 1 := by simp [coord, e₀]
    have hL : Tendsto (fun k : ℕ ↦
        ((-1 - ((k : ℝ) + 2)⁻¹) - (-1))⁻¹ * (coord (lim (-1 - ((k : ℝ) + 2)⁻¹)) - coord (lim (-1))))
        atTop (𝓝 (coord (v (-1)))) := by
      refine hder_c.tendsto_slope.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      · have hk : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith
    have hR : Tendsto (fun k : ℕ ↦
        ((-1 + ((k : ℝ) + 2)⁻¹) - (-1))⁻¹ * (coord (lim (-1 + ((k : ℝ) + 2)⁻¹)) - coord (lim (-1))))
        atTop (𝓝 (coord (v (-1)))) := by
      refine hder_c.tendsto_slope.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      · have hk : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith
    have hL_val : ∀ k : ℕ, ((-1 - ((k : ℝ) + 2)⁻¹) - (-1))⁻¹ *
        (coord (lim (-1 - ((k : ℝ) + 2)⁻¹)) - coord (lim (-1))) = s := fun k ↦ by
      have hk0 : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      have hk1 : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have ht1 : -1 - ((k : ℝ) + 2)⁻¹ ≤ T := by linarith
      rw [hlim_eq _ ht1, hlim_eq (-1) (by linarith)]
      simp only [map_smul, hcoord_e₀, smul_eq_mul, mul_one, g₀]
      rw [abs_of_nonneg (by linarith : 0 ≤ (-1 - ((k : ℝ) + 2)⁻¹) + 2),
        abs_of_nonpos (by linarith : (-1 - ((k : ℝ) + 2)⁻¹) + 1 ≤ 0),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -1 + 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -1 + 1)]
      field_simp [hk0.ne']
      ring
    have hR_val : ∀ k : ℕ, ((-1 + ((k : ℝ) + 2)⁻¹) - (-1))⁻¹ *
        (coord (lim (-1 + ((k : ℝ) + 2)⁻¹)) - coord (lim (-1))) = 0 := fun k ↦ by
      have hk0 : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      have hk1 : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have ht1 : -1 + ((k : ℝ) + 2)⁻¹ ≤ T := by linarith
      rw [hlim_eq _ ht1, hlim_eq (-1) (by linarith)]
      simp only [map_smul, hcoord_e₀, smul_eq_mul, mul_one, g₀]
      rw [abs_of_nonneg (by linarith : 0 ≤ (-1 + ((k : ℝ) + 2)⁻¹) + 2),
        abs_of_nonneg (by linarith : 0 ≤ (-1 + ((k : ℝ) + 2)⁻¹) + 1),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -1 + 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ -1 + 1)]
      ring_nf
    have hs_eq : coord (v (-1)) = s :=
      tendsto_nhds_unique hL (tendsto_const_nhds.congr fun k ↦ (hL_val k).symm)
    have h0_eq : coord (v (-1)) = 0 :=
      tendsto_nhds_unique hR (tendsto_const_nhds.congr fun k ↦ (hR_val k).symm)
    linarith

private noncomputable def literalOmegaBump (s : ℝ) {d : ℕ} (hd : 0 < d) (a : ℕ → Bool)
    (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  (if t < -1 ∧ a (Nat.floor (-1 - t)) then s / (2 * Real.pi) * (1 - Real.cos (2 * Real.pi * t))
    else 0) • e₀

private lemma literalOmegaBump_mem {T s : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (a : ℕ → Bool) : InLiteralOmega s T (literalOmegaBump s hd a) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let φ : ℝ → ℝ := fun t ↦
    if t < -1 ∧ a (Nat.floor (-1 - t)) then s / (2 * Real.pi) * (1 - Real.cos (2 * Real.pi * t))
    else 0
  let φ' : ℝ → ℝ := fun t ↦
    if t < -1 ∧ a (Nat.floor (-1 - t)) then s * Real.sin (2 * Real.pi * t) else 0
  have hfn_eq : literalOmegaBump s hd a = fun t ↦ (φ t) • e₀ := rfl
  have h_one_sub_cos : ∀ x : ℝ, 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := fun x ↦ by
    linarith [Real.sin_sq_eq_half_sub x]
  have hbd_φ : ∀ t, 0 ≤ φ t ∧ φ t ≤ s / Real.pi := fun t ↦ by
    dsimp [φ]
    split_ifs
    · have h1 : 0 ≤ 1 - Real.cos (2 * Real.pi * t) := sub_nonneg.mpr (Real.cos_le_one _)
      have h2 : 1 - Real.cos (2 * Real.pi * t) ≤ 2 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
      refine ⟨mul_nonneg (div_nonneg hs.le (by positivity)) h1, ?_⟩
      calc
        s / (2 * Real.pi) * (1 - Real.cos (2 * Real.pi * t))
            ≤ s / (2 * Real.pi) * 2 :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hs.le (by positivity))
        _ = s / Real.pi := by field_simp [Real.pi_ne_zero]
    · exact ⟨le_rfl, div_nonneg hs.le Real.pi_pos.le⟩
  have hint_est : ∀ (m : ℤ) (t : ℝ),
      |φ t| ≤ s * Real.pi * |t - m| ^ 2 ∧ |φ' t| ≤ 2 * s * Real.pi * |t - m| := fun m t ↦ by
    have hsin_pi : |Real.sin (Real.pi * t)| ≤ Real.pi * |t - m| := by
      rw [show Real.pi * t = Real.pi * (t - m) + m * Real.pi by ring, Real.sin_add_int_mul_pi,
        abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      exact (@Real.abs_sin_le_abs _).trans_eq (by rw [abs_mul, abs_of_pos Real.pi_pos])
    have hsin_2pi : |Real.sin (2 * Real.pi * t)| ≤ 2 * Real.pi * |t - m| := by
      rw [show 2 * Real.pi * t = 2 * Real.pi * (t - m) + m * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
      exact (@Real.abs_sin_le_abs _).trans_eq
        (by rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)])
    constructor
    · dsimp [φ]
      split_ifs
      · have hrew : s / (2 * Real.pi) * (1 - Real.cos (2 * Real.pi * t)) =
            (s / Real.pi) * Real.sin (Real.pi * t) ^ 2 := by
          rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, h_one_sub_cos (Real.pi * t)]
          field_simp [Real.pi_ne_zero]
        rw [hrew, abs_mul, abs_of_nonneg (div_nonneg hs.le Real.pi_pos.le), abs_pow]
        calc
          (s / Real.pi) * |Real.sin (Real.pi * t)| ^ 2
              ≤ (s / Real.pi) * (Real.pi * |t - m|) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsin_pi 2)
                  (div_nonneg hs.le Real.pi_pos.le)
          _ = s * Real.pi * |t - m| ^ 2 := by field_simp [Real.pi_ne_zero]
      · rw [abs_zero]; positivity
    · dsimp [φ']
      split_ifs
      · rw [abs_mul, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left hsin_2pi hs.le).trans_eq (by ring)
      · rw [abs_zero]; positivity
  have hder_cont : ∀ t, HasDerivAt φ (φ' t) t ∧ ContinuousAt φ' t := fun t ↦ by
    by_cases hm : ∃ m : ℤ, t = (m : ℝ)
    · obtain ⟨m, rfl⟩ := hm
      have hcos1 : Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
        simpa [mul_comm] using Real.cos_int_mul_two_pi m
      have hsin0 : Real.sin (2 * Real.pi * (m : ℝ)) = 0 := by
        simpa [mul_comm] using (Real.sin_periodic.int_mul m 0).trans Real.sin_zero
      have hφm : φ m = 0 := by dsimp [φ]; split_ifs <;> simp [hcos1]
      have hφ'm : φ' m = 0 := by dsimp [φ']; split_ifs <;> simp [hsin0]
      constructor
      · rw [hφ'm, hasDerivAt_iff_tendsto]
        have hdom : Tendsto (fun y : ℝ ↦ s * Real.pi * |y - m|) (𝓝 (m : ℝ)) (𝓝 0) := by
          have hcont_d : Continuous (fun y : ℝ ↦ s * Real.pi * |y - m|) := by fun_prop
          simpa using hcont_d.tendsto (m : ℝ)
        refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_) hdom
        rw [hφm, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases eq_or_ne (y - m) 0 with hy0 | hy0
        · simp [hy0]
        · have hdiv : |y - m|⁻¹ * |φ y| ≤ s * Real.pi * |y - m| := by
            have h1 := (hint_est m y).1
            rw [sq, ← mul_assoc] at h1
            exact (inv_mul_le_iff₀ (abs_pos.mpr hy0)).mpr (by linarith [h1])
          exact hdiv
      · rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε / (2 * s * Real.pi + 1), div_pos hε (by positivity), fun {y} hy ↦ ?_⟩
        rw [hφ'm, Real.dist_eq, sub_zero]
        refine (hint_est m y).2.trans_lt ?_
        rw [Real.dist_eq] at hy
        calc
          2 * s * Real.pi * |y - m|
              < 2 * s * Real.pi * (ε / (2 * s * Real.pi + 1)) :=
                mul_lt_mul_of_pos_left hy (by positivity)
          _ ≤ (2 * s * Real.pi + 1) * (ε / (2 * s * Real.pi + 1)) := by gcongr; linarith
          _ = ε := mul_div_cancel₀ ε (by positivity)
    · push Not at hm
      rcases lt_or_gt_of_ne (hm (-1)) with hlt | hgt
      · have hm1 : t < -1 := by simpa using hlt
        let n := Nat.floor (-1 - t)
        have hn_le : (n : ℝ) ≤ -1 - t := Nat.floor_le (by linarith)
        have hn_lt : (n : ℝ) < -1 - t := lt_of_le_of_ne hn_le fun heq ↦
          hm (-1 - (n : ℤ)) (by push_cast; linarith)
        have hn_succ : -1 - t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmem : Ioo (-(n : ℝ) - 2) (-(n : ℝ) - 1) ∈ 𝓝 t :=
          Ioo_mem_nhds (by linarith) (by linarith)
        have hev_φ : φ =ᶠ[𝓝 t] fun y ↦ if a n then
            s / (2 * Real.pi) * (1 - Real.cos (2 * Real.pi * y)) else 0 :=
          Eventually.mono hmem fun y hy ↦ by
            have hy1 : y < -1 := by linarith [hy.2]
            have hfl : Nat.floor (-1 - y) = n :=
              (Nat.floor_eq_iff (by linarith [hy.2])).mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
            simp [φ, hy1, hfl]
        have hev_φ' : φ' =ᶠ[𝓝 t] fun y ↦ if a n then s * Real.sin (2 * Real.pi * y) else 0 :=
          Eventually.mono hmem fun y hy ↦ by
            have hy1 : y < -1 := by linarith [hy.2]
            have hfl : Nat.floor (-1 - y) = n :=
              (Nat.floor_eq_iff (by linarith [hy.2])).mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
            simp [φ', hy1, hfl]
        have hself_φ' : φ' t = if a n then s * Real.sin (2 * Real.pi * t) else 0 := by
          simp [φ', hm1, n]
        rw [hself_φ']
        refine ⟨HasDerivAt.congr_of_eventuallyEq ?_ hev_φ, ?_⟩
        · cases ha : a n
          · simpa [ha] using hasDerivAt_const t (0 : ℝ)
          · simp only [↓reduceIte]
            have hd_cos : HasDerivAt (fun y ↦ Real.cos (2 * Real.pi * y))
                (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) t := by
              have hsc : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) t := by
                simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
              exact ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hsc).congr_deriv (by ring)
            exact (((hasDerivAt_const t (1 : ℝ)).sub hd_cos).const_mul
              (s / (2 * Real.pi))).congr_deriv (by field_simp [Real.pi_ne_zero]; ring)
        · refine ContinuousAt.congr_of_eventuallyEq ?_ hev_φ'
          cases a n <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact continuousAt_const
          · exact Continuous.continuousAt (by fun_prop)
      · have hm1 : -1 < t := by simpa using hgt
        have hmem : Ioi (-1 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hm1
        have hev_φ : φ =ᶠ[𝓝 t] 0 := Eventually.mono hmem fun y hy ↦ by
          dsimp [φ]; rw [ite_eq_right fun h ↦ by linarith [hy, h.1]]
        have hev_φ' : φ' =ᶠ[𝓝 t] 0 := Eventually.mono hmem fun y hy ↦ by
          dsimp [φ']; rw [ite_eq_right fun h ↦ by linarith [hy, h.1]]
        have hself_φ' : φ' t = 0 := by dsimp [φ']; rw [ite_eq_right fun h ↦ by linarith [hm1, h.1]]
        rw [hself_φ']
        exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_φ,
          continuousAt_const.congr_of_eventuallyEq hev_φ'⟩
  have hder : ∀ t, HasDerivAt (literalOmegaBump s hd a) ((φ' t) • e₀) t :=
    fun t ↦ (hder_cont t).1.smul_const e₀
  have hcont : Continuous φ' := continuous_iff_continuousAt.mpr fun t ↦ (hder_cont t).2
  refine ⟨⟨s / Real.pi, fun t _ ↦ ?_⟩, fun t₁ _ t₂ _ ↦ ?_,
      fun t ↦ (φ' t) • e₀, hcont.continuousOn.smul continuousOn_const,
      fun t _ ↦ (hder t).hasDerivWithinAt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · rw [hfn_eq, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (hbd_φ t).1]
    exact (hbd_φ t).2
  · refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hder t).hasDerivWithinAt) (fun t _ ↦ ?_) (mem_univ t₂) (mem_univ t₁)
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
    dsimp [φ']
    split_ifs
    · rw [abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_right hs.le (Real.abs_sin_le_one _)
    · simpa using hs.le
  · have hφ0 : ∀ t ∈ Icc 0 T, φ' t = 0 := fun t ht ↦ by
      dsimp [φ']
      rw [ite_eq_right fun h ↦ by linarith [ht.1, h.1]]
    dsimp only
    rw [hφ0 t₁ ht₁, hφ0 t₂ ht₂, zero_smul, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hs.le) (abs_nonneg _)

/-- **Erratum witness (separability of `\eqref{def:OmegasT}` under `\eqref{def:norm}`)**:
for any `T ≥ 0`, `s > 0`, and `d > 0`, `InLiteralOmega s T` contains an uncountable family
indexed by `ℕ → Bool` whose distinct elements are pairwise separated by `s / π > 0` in
`L^∞(-∞, T)`, and consequently no countable sequence can approximate `InLiteralOmega s T` within
`s / (2 * π)` in `L^∞(-∞, T)`. -/
theorem literal_omega_not_separable {T s : ℝ} {d : ℕ}
    (hT : 0 ≤ T) (hs : 0 < s) (hd : 0 < d) :
    (∃ Γ : (ℕ → Bool) → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ a, InLiteralOmega s T (Γ a)) ∧
      ∀ a b, a ≠ b → ∃ t ≤ T, s / Real.pi ≤ ‖Γ a t - Γ b t‖) ∧
    ¬ ∃ f : ℕ → ℝ → EuclideanSpace ℝ (Fin d),
      ∀ γ, InLiteralOmega s T γ → ∃ k, ∀ t ≤ T, ‖γ t - f k t‖ < s / (2 * Real.pi) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hval : ∀ (a : ℕ → Bool) (n : ℕ),
      literalOmegaBump s hd a (-(n : ℝ) - 3 / 2) =
        (if a n then s / Real.pi else 0) • e₀ := fun a n ↦ by
    have htlt : -(n : ℝ) - 3 / 2 < -1 := by linarith
    have hfl : Nat.floor (-1 - (-(n : ℝ) - 3 / 2)) = n := by
      have h1 : -1 - (-(n : ℝ) - 3 / 2) = (n : ℝ) + 1 / 2 := by ring
      rw [h1, Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    have hcos : Real.cos (2 * Real.pi * (-(n : ℝ) - 3 / 2)) = -1 := by
      have harg : 2 * Real.pi * (-(n : ℝ) - 3 / 2) = ((-((n : ℤ) + 1) : ℤ) : ℝ) * (2 * Real.pi) -
          Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi_sub_pi]
    simp only [literalOmegaBump, htlt, hfl, true_and, hcos]
    split_ifs
    · congr 1; field_simp [Real.pi_ne_zero]; ring
    · rfl
  refine ⟨⟨literalOmegaBump s hd, fun a ↦ literalOmegaBump_mem hs hd a, fun a b hab ↦ ?_⟩,
      fun ⟨f, hf⟩ ↦ ?_⟩
  · have hne : ∃ n, a n ≠ b n := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨n, hn⟩ := hne
    refine ⟨-(n : ℝ) - 3 / 2, by linarith, ?_⟩
    rw [hval a n, hval b n, ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    cases ha : a n <;> cases hb : b n <;> simp_all [abs_of_pos (div_pos hs Real.pi_pos)]
  · classical
    let a : ℕ → Bool := fun k ↦ decide (‖f k (-(k : ℝ) - 3 / 2)‖ < s / (2 * Real.pi))
    obtain ⟨k, hk⟩ := hf (literalOmegaBump s hd a) (literalOmegaBump_mem hs hd a)
    have hlt := hk (-(k : ℝ) - 3 / 2) (by linarith)
    rw [hval a k] at hlt
    by_cases hc : ‖f k (-(k : ℝ) - 3 / 2)‖ < s / (2 * Real.pi)
    · have ha : a k = true := decide_eq_true hc
      rw [ha, ite_eq_left rfl] at hlt
      have hnorm : ‖(s / Real.pi) • e₀‖ = s / Real.pi := by
        rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (div_pos hs Real.pi_pos)]
      have htri := norm_sub_norm_le ((s / Real.pi) • e₀) (f k (-(k : ℝ) - 3 / 2))
      rw [hnorm] at htri
      linarith [show s / Real.pi = 2 * (s / (2 * Real.pi)) by ring]
    · have ha : a k = false := decide_eq_false hc
      rw [ha, ite_eq_right Bool.false_ne_true, zero_smul, zero_sub, norm_neg] at hlt
      exact hc hlt

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (C := 1)
    (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t)
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using h

/-- `RepPathSpace s T d` is genuinely non-separable whenever `s > 0` and `d > 0`: unlike a
compactified path space forcing velocity decay as `t → -∞`, `RepPathSpace s T d` retains an
uncountable `s`-separated family of bounded `C^1` paths with `2s`-Lipschitz velocity on
`(-∞, T]`. -/
theorem repPathSpace_not_separable {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    ¬ TopologicalSpace.SeparableSpace (RepPathSpace s T d) := by
  intro hsep
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h2pi : 0 < 2 * Real.pi := by positivity
  let φ : (ℕ → Bool) → ℝ → ℝ := fun a t ↦
    if t < T ∧ a (Nat.floor ((T - t) / (2 * Real.pi))) then
      (s / 2) * (1 - Real.cos (t - T))
    else 0
  let φ' : (ℕ → Bool) → ℝ → ℝ := fun a t ↦
    if t < T ∧ a (Nat.floor ((T - t) / (2 * Real.pi))) then
      (s / 2) * Real.sin (t - T)
    else 0
  have hφ_mem : ∀ a : ℕ → Bool, ∃ ξ : RepPathSpace s T d, ∀ t ≤ T, ξ.pos t = (φ a t) • e₀ := by
    intro a
    have hφ'_lip : ∀ t₁ t₂ : ℝ, |φ' a t₁ - φ' a t₂| ≤ (s / 2) * |t₁ - t₂| := by
      have hle : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → |φ' a t₁ - φ' a t₂| ≤ (s / 2) * (t₂ - t₁) := by
        intro t₁ t₂ h12
        by_cases ht₂ : T ≤ t₂
        · have h2 : φ' a t₂ = 0 := by
            dsimp [φ']; rw [ite_eq_right fun h ↦ by linarith [h.1]]
          rw [h2, sub_zero]
          by_cases ht₁ : T ≤ t₁
          · have h1 : φ' a t₁ = 0 := by
              dsimp [φ']; rw [ite_eq_right fun h ↦ by linarith [h.1]]
            rw [h1, abs_zero]; exact mul_nonneg (half_pos hs).le (sub_nonneg.mpr h12)
          · push Not at ht₁
            dsimp [φ']
            split_ifs
            · rw [abs_mul, abs_of_pos (half_pos hs)]
              have hsin : |Real.sin (t₁ - T)| ≤ T - t₁ := by
                have h1 : |t₁ - T| = T - t₁ := by
                  rw [abs_of_nonpos (by linarith), neg_sub]
                exact (Real.abs_sin_le_abs (x := t₁ - T)).trans_eq h1
              exact mul_le_mul_of_nonneg_left (hsin.trans (by linarith)) (half_pos hs).le
            · rw [abs_zero]; exact mul_nonneg (half_pos hs).le (sub_nonneg.mpr h12)
        · push Not at ht₂
          have ht₁ : t₁ < T := h12.trans_lt ht₂
          set n₁ := Nat.floor ((T - t₁) / (2 * Real.pi))
          set n₂ := Nat.floor ((T - t₂) / (2 * Real.pi))
          have hn21 : n₂ ≤ n₁ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) h2pi.le)
          rcases eq_or_lt_of_le hn21 with heq | hlt
          · simp only [φ', ht₁, ht₂, true_and]
            change |(if a n₁ = true then s / 2 * Real.sin (t₁ - T) else 0) -
              (if a n₂ = true then s / 2 * Real.sin (t₂ - T) else 0)| ≤ s / 2 * (t₂ - t₁)
            rw [heq]
            split_ifs
            · rw [← mul_sub, abs_mul, abs_of_pos (half_pos hs)]
              have hsin := abs_sin_sub_sin_le (t₁ - T) (t₂ - T)
              rw [show (t₁ - T) - (t₂ - T) = -(t₂ - t₁) by ring, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr h12)] at hsin
              exact mul_le_mul_of_nonneg_left hsin (half_pos hs).le
            · rw [sub_self, abs_zero]
              exact mul_nonneg (half_pos hs).le (sub_nonneg.mpr h12)
          · let m : ℕ := n₂ + 1
            let b : ℝ := T - 2 * Real.pi * (m : ℝ)
            have hm_le : (m : ℝ) ≤ (T - t₁) / (2 * Real.pi) :=
              (show (m : ℝ) ≤ (n₁ : ℝ) by exact_mod_cast hlt).trans
                (Nat.floor_le (div_nonneg (by linarith) h2pi.le))
            have hlt_m : (T - t₂) / (2 * Real.pi) < (m : ℝ) := by
              simpa [m] using Nat.lt_floor_add_one ((T - t₂) / (2 * Real.pi))
            have h1b : t₁ ≤ b := by
              have := (le_div_iff₀ h2pi).mp hm_le
              dsimp [b]; linarith
            have hb2 : b ≤ t₂ := by
              have := (div_lt_iff₀ h2pi).mp hlt_m
              dsimp [b]; linarith
            have hbd_b : ∀ u : ℝ, |φ' a u| ≤ (s / 2) * |u - b| := fun u ↦ by
              dsimp [φ']
              split_ifs
              · rw [abs_mul, abs_of_pos (half_pos hs)]
                have hsin : |Real.sin (u - T)| ≤ |u - b| := by
                  have harg : u - T = (u - b) + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
                    dsimp [b]; push_cast; ring
                  rw [harg, Real.sin_add_int_mul_two_pi (u - b) (-(m : ℤ))]
                  exact Real.abs_sin_le_abs
                exact mul_le_mul_of_nonneg_left hsin (half_pos hs).le
              · rw [abs_zero]; positivity
            have h1 := hbd_b t₁
            have h2 := hbd_b t₂
            rw [abs_of_nonpos (sub_nonpos.mpr h1b), neg_sub] at h1
            rw [abs_of_nonneg (sub_nonneg.mpr hb2)] at h2
            calc
              |φ' a t₁ - φ' a t₂| ≤ |φ' a t₁| + |φ' a t₂| := abs_sub _ _
              _ ≤ (s / 2) * (b - t₁) + (s / 2) * (t₂ - b) := add_le_add h1 h2
              _ = (s / 2) * (t₂ - t₁) := by ring
      intro t₁ t₂
      rcases le_total t₁ t₂ with h12 | h21
      · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
        exact hle t₁ t₂ h12
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
        exact hle t₂ t₁ h21
    have hcont_φ' : Continuous (φ' a) :=
      (LipschitzWith.of_dist_le_mul (K := (s / 2).toNNReal) fun t₁ t₂ ↦ by
        rw [Real.coe_toNNReal _ (half_pos hs).le, Real.dist_eq, Real.dist_eq]
        exact hφ'_lip t₁ t₂).continuous
    have hder_φ : ∀ t : ℝ, HasDerivAt (φ a) (φ' a t) t := fun t ↦ by
      by_cases hm : ∃ m : ℤ, t = T + (m : ℝ) * (2 * Real.pi)
      · obtain ⟨m, rfl⟩ := hm
        have hcos1 : Real.cos ((T + (m : ℝ) * (2 * Real.pi)) - T) = 1 := by
          rw [show T + (m : ℝ) * (2 * Real.pi) - T = (m : ℝ) * (2 * Real.pi) by ring]
          exact Real.cos_int_mul_two_pi m
        have hsin0 : Real.sin ((T + (m : ℝ) * (2 * Real.pi)) - T) = 0 := by
          rw [show T + (m : ℝ) * (2 * Real.pi) - T = (m : ℝ) * (2 * Real.pi) by ring]
          simpa using (Real.sin_periodic.int_mul m 0).trans Real.sin_zero
        have hφ0 : φ a (T + (m : ℝ) * (2 * Real.pi)) = 0 := by
          dsimp [φ]; split_ifs
          · rw [hcos1]; ring
          · rfl
        have hφ'0 : φ' a (T + (m : ℝ) * (2 * Real.pi)) = 0 := by
          dsimp [φ']; split_ifs
          · rw [hsin0]; ring
          · rfl
        rw [hφ'0, hasDerivAt_iff_tendsto]
        have hdom : Tendsto (fun y : ℝ ↦ (s / 4) * |y - (T + (m : ℝ) * (2 * Real.pi))|)
            (𝓝 (T + (m : ℝ) * (2 * Real.pi))) (𝓝 0) := by
          have hc : Continuous (fun y : ℝ ↦ (s / 4) * |y - (T + (m : ℝ) * (2 * Real.pi))|) := by
            fun_prop
          simpa using hc.tendsto (T + (m : ℝ) * (2 * Real.pi))
        refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_) hdom
        rw [hφ0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases eq_or_ne (y - (T + (m : ℝ) * (2 * Real.pi))) 0 with hy0 | hy0
        · simp [hy0]
        · have hquad : |φ a y| ≤ (s / 4) * |y - (T + (m : ℝ) * (2 * Real.pi))| ^ 2 := by
            dsimp [φ]
            split_ifs
            · have h1sc : 1 - Real.cos (y - T) = 2 * Real.sin ((y - T) / 2) ^ 2 := by
                have := Real.sin_sq_eq_half_sub ((y - T) / 2)
                rw [show 2 * ((y - T) / 2) = y - T by ring] at this
                linarith
              have hsin_le : |Real.sin ((y - T) / 2)| ≤
                  |y - (T + (m : ℝ) * (2 * Real.pi))| / 2 := by
                have harg : (y - T) / 2 =
                    (y - (T + (m : ℝ) * (2 * Real.pi))) / 2 + (m : ℝ) * Real.pi := by ring
                rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
                  one_zpow, one_mul]
                exact Real.abs_sin_le_abs.trans_eq
                  (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
              rw [h1sc, abs_mul, abs_of_pos (half_pos hs), abs_mul, abs_of_pos zero_lt_two,
                abs_pow]
              have hsq : |Real.sin ((y - T) / 2)| ^ 2 ≤
                  (|y - (T + (m : ℝ) * (2 * Real.pi))| / 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
              nlinarith [hs]
            · rw [abs_zero]; positivity
          rw [sq, ← mul_assoc] at hquad
          exact (inv_mul_le_iff₀ (abs_pos.mpr hy0)).mpr (by linarith [hquad])
      · push Not at hm
        have htT : t ≠ T := by simpa using hm 0
        rcases lt_or_gt_of_ne htT with hlt | hgt
        · let n := Nat.floor ((T - t) / (2 * Real.pi))
          have hn_le : (n : ℝ) ≤ (T - t) / (2 * Real.pi) :=
            Nat.floor_le (div_nonneg (by linarith) h2pi.le)
          have hn_lt : (n : ℝ) < (T - t) / (2 * Real.pi) := lt_of_le_of_ne hn_le fun heq ↦ by
            have := (eq_div_iff h2pi.ne').mp heq
            exact hm (-(n : ℤ)) (by push_cast; linarith)
          have hn_succ : (T - t) / (2 * Real.pi) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
          have hmem : Ioo (T - 2 * Real.pi * ((n : ℝ) + 1)) (T - 2 * Real.pi * (n : ℝ)) ∈ 𝓝 t :=
            Ioo_mem_nhds
              (by have := (div_lt_iff₀ h2pi).mp hn_succ; linarith)
              (by have := (lt_div_iff₀ h2pi).mp hn_lt; linarith)
          have hev_φ : φ a =ᶠ[𝓝 t] fun y ↦
              if a n then (s / 2) * (1 - Real.cos (y - T)) else 0 :=
            Eventually.mono hmem fun y hy ↦ by
              have hyT : y < T := by
                have : (0 : ℝ) ≤ 2 * Real.pi * (n : ℝ) := by positivity
                linarith [hy.2]
              have hfl : Nat.floor ((T - y) / (2 * Real.pi)) = n :=
                (Nat.floor_eq_iff (div_nonneg (by linarith) h2pi.le)).mpr
                  ⟨(le_div_iff₀ h2pi).mpr (by linarith [hy.2]),
                   (div_lt_iff₀ h2pi).mpr (by linarith [hy.1])⟩
              simp [φ, hyT, hfl]
          have hself : φ' a t = if a n then (s / 2) * Real.sin (t - T) else 0 := by
            simp [φ', hlt, n]
          rw [hself]
          refine HasDerivAt.congr_of_eventuallyEq ?_ hev_φ
          cases ha : a n
          · simpa [ha] using hasDerivAt_const t (0 : ℝ)
          · simp only [↓reduceIte]
            have hd_cos : HasDerivAt (fun y ↦ Real.cos (y - T)) (-Real.sin (t - T)) t :=
              (((hasDerivAt_id t).sub_const T).cos).congr_deriv (by simp [id])
            exact (((hasDerivAt_const t (1 : ℝ)).sub hd_cos).const_mul (s / 2)).congr_deriv
              (by ring)
        · have hmem : Ioi T ∈ 𝓝 t := Ioi_mem_nhds hgt
          have hev_φ : φ a =ᶠ[𝓝 t] 0 := Eventually.mono hmem fun y hy ↦ by
            dsimp [φ]; rw [ite_eq_right fun h ↦ by linarith [hy, h.1]]
          have hself : φ' a t = 0 := by
            dsimp [φ']; rw [ite_eq_right fun h ↦ by linarith [hgt, h.1]]
          rw [hself]
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_φ
    have hder : ∀ t : ℝ, HasDerivAt (fun u ↦ (φ a u) • e₀) ((φ' a t) • e₀) t :=
      fun t ↦ (hder_φ t).smul_const e₀
    have hv_bd : ∀ t : ℝ, ‖(φ' a t) • e₀‖ ≤ s := fun t ↦ by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
      dsimp [φ']
      split_ifs
      · rw [abs_mul, abs_of_pos (half_pos hs)]
        have := mul_le_of_le_one_right (half_pos hs).le (Real.abs_sin_le_one (t - T))
        linarith
      · rw [abs_zero]; exact hs.le
    have hv_lip : ∀ t₁ ≤ T, ∀ t₂ ≤ T, ‖(φ' a t₁) • e₀ - (φ' a t₂) • e₀‖ ≤ 2 * s * |t₁ - t₂| :=
      fun t₁ _ t₂ _ ↦ by
        rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
        exact (hφ'_lip t₁ t₂).trans (by nlinarith [hs, abs_nonneg (t₁ - t₂)])
    refine (exists_repPathSpace_iff_inLiteralOmega_and_vel_lip (s := s) (T := T)).mpr ⟨?_, ?_⟩
    · refine ⟨⟨s, fun t _ ↦ ?_⟩, fun t₁ _ t₂ _ ↦ ?_,
          fun t ↦ (φ' a t) • e₀, hcont_φ'.continuousOn.smul continuousOn_const,
          fun t _ ↦ (hder t).hasDerivWithinAt, fun t₁ ht₁ t₂ ht₂ ↦ hv_lip t₁ ht₁.2 t₂ ht₂.2⟩
      · rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
        dsimp [φ]
        split_ifs
        · rw [abs_mul, abs_of_pos (half_pos hs), abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
          nlinarith [Real.neg_one_le_cos (t - T), hs]
        · rw [abs_zero]; exact hs.le
      · exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ ↦ (hder t).hasDerivWithinAt) (fun t _ ↦ hv_bd t) (mem_univ t₂) (mem_univ t₁)
    · exact ⟨fun t ↦ (φ' a t) • e₀, hcont_φ'.continuousOn.smul continuousOn_const,
        fun t _ ↦ (hder t).hasDerivWithinAt, hv_lip⟩
  have : Nonempty (RepPathSpace s T d) := ⟨RepPathSpace.const hs.le 0⟩
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq (RepPathSpace s T d)
  let tpt : ℕ → ℝ := fun k ↦ T - (2 * (k : ℝ) + 1) * Real.pi
  let a : ℕ → Bool := fun k ↦ decide (‖(f k).pos (tpt k)‖ < s / 2)
  obtain ⟨γ, hγ⟩ := hφ_mem a
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hf γ (s / 2) (half_pos hs)
  have htpt_le : tpt k ≤ T := by dsimp [tpt]; nlinarith [Real.pi_pos]
  have htpt_lt : tpt k < T := by dsimp [tpt]; nlinarith [Real.pi_pos]
  have hfl : Nat.floor ((T - tpt k) / (2 * Real.pi)) = k := by
    have hq : (T - tpt k) / (2 * Real.pi) = (k : ℝ) + 1 / 2 := by
      dsimp [tpt]; field_simp [Real.pi_ne_zero]; ring
    rw [hq, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hcos : Real.cos (tpt k - T) = -1 := by
    have harg : tpt k - T = (((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - Real.pi := by
      dsimp [tpt]; push_cast; ring
    rw [harg, Real.cos_int_mul_two_pi_sub_pi (-(k : ℤ))]
  have hγ_val : γ.pos (tpt k) = (if a k then s else 0) • e₀ := by
    rw [hγ (tpt k) htpt_le]
    simp only [φ, htpt_lt, hfl, true_and, hcos]
    split_ifs
    · congr 1; ring
    · rfl
  have hdist : ‖γ.pos (tpt k) - (f k).pos (tpt k)‖ < s / 2 :=
    (RepPathSpace.norm_pos_sub_le_dist γ (f k) (tpt k)).trans_lt
      ((le_add_of_nonneg_right dist_nonneg).trans_lt (by rwa [← RepPathSpace.dist_eq]))
  rw [hγ_val] at hdist
  by_cases hc : ‖(f k).pos (tpt k)‖ < s / 2
  · have ha : a k = true := decide_eq_true hc
    rw [ha, ite_eq_left rfl] at hdist
    have hnorm : ‖s • e₀‖ = s := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    have htri := norm_sub_norm_le (s • e₀) ((f k).pos (tpt k))
    rw [hnorm] at htri
    linarith
  · have ha : a k = false := decide_eq_false hc
    rw [ha, ite_eq_right Bool.false_ne_true, zero_smul, zero_sub, norm_neg] at hdist
    exact hc hdist

end LiteralErrata

end Papers.arxiv_2112_12806
