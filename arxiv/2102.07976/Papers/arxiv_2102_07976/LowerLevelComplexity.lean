module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Pan Mu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A General Descent Aggregation Framework for Gradient-based
   Bi-level Optimization", arXiv:2102.07976 (v3), https://arxiv.org/abs/2102.07976. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_07976.UpperLevelConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bi-level Descent Aggregation: Lower-Level Complexity Bounds

Uniform non-asymptotic lower-level suboptimality and step-residual bounds for the Bi-level Descent
Aggregation (BDA) inner iteration under harmonic upper-level weights `α_k = 1 / (k + 1)` and
slowly varying lower-level weights `|β_k - β_{k-1}| ≤ c_β / (k + 1)^2`: explicit complexity
constants `bdaC0`..`bdaC3`, quasi-monotonicity of consecutive iterate steps (`lem_monotone`), and
the `O(√((1 + log k) / k^{1/4}))` lower-level objective complexity bound
(`simple_bilevel_complexity` and `simple_bilevel_complexity_diam`).

## Main declarations

- `Papers.arxiv_2102_07976.bdaC0`, `Papers.arxiv_2102_07976.bdaC1`,
  `Papers.arxiv_2102_07976.bdaC2`, `Papers.arxiv_2102_07976.bdaC3`
- `Papers.arxiv_2102_07976.lem_monotone`
- `Papers.arxiv_2102_07976.simple_bilevel_complexity`,
  `Papers.arxiv_2102_07976.simple_bilevel_complexity_diam`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`), Section 5.2:
  - Explicit constants `C_0, C_1, C_2, C_3` (line 806): `bdaC0`, `bdaC1`, `bdaC2`, `bdaC3`.
  - Lemma 4 (``, lines 753–793): `lem_monotone`.
  - Theorem 4 (``, lines 797–926): `simple_bilevel_complexity`
    and `simple_bilevel_complexity_diam`.

## Formalization Notes

None. Both `f(x, y_k(x)) - f*(x)` (proved at lines 920–923 and applied in Section 5.3, line 942)
and `f(x, z_{k+1}^l(x)) - f*(x)` (displayed at line 803) satisfy the same explicit complexity
bound because the forward gradient step `z_{k+1}^l(x)` decreases `f(x, ·)`.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Explicit lower-level complexity constants -/

/-- Auxiliary dimensionless constant `C_0 := max(2 + c_β^2 / β_min^2, 3)`. -/
noncomputable def bdaC0 (β_min c_β : ℝ) : ℝ :=
  max (2 + c_β ^ 2 / β_min ^ 2) 3

theorem bdaC0_def (β_min c_β : ℝ) :
    bdaC0 β_min c_β = max (2 + c_β ^ 2 / β_min ^ 2) 3 := by rfl

/-- Lower bound `3 ≤ bdaC0 β_min c_β`. -/
theorem bdaC0_ge_three (β_min c_β : ℝ) : 3 ≤ bdaC0 β_min c_β := by
  rw [bdaC0_def]; exact le_max_right _ _

/-- Complexity constant `C_1` governing consecutive iterate differences
`‖y_n(x) - y_{n-1}(x)‖^2 ≤ C_1 (1 + log n) / n`. -/
noncomputable def bdaC1 (μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx : ℝ) : ℝ :=
  (bdaC0 β_min c_β * (D ^ 2 + 2 * s_u * (φx - M₀)) +
    2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) /
    min (min (1 - s_l * L_f) (1 - s_u * L_F)) 1

theorem bdaC1_def (μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx : ℝ) :
    bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx =
      (bdaC0 β_min c_β * (D ^ 2 + 2 * s_u * (φx - M₀)) +
        2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) /
        min (min (1 - s_l * L_f) (1 - s_u * L_F)) 1 := by rfl

/-- Complexity constant `C_2 := (s_l^2 L_f^2 D + 4 D L_f / β_min) √C_1`. -/
noncomputable def bdaC2 (μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx : ℝ) : ℝ :=
  (s_l ^ 2 * L_f ^ 2 * D + 4 * D * L_f / β_min) *
    Real.sqrt (bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx)

theorem bdaC2_def (μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx : ℝ) :
    bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx =
      (s_l ^ 2 * L_f ^ 2 * D + 4 * D * L_f / β_min) *
        Real.sqrt (bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx) := by rfl

/-- Complexity constant `C_3 := (D^2 + 2 s_u (φ(x) - M₀)) / ((1 - μ)(1 - s_l L_f))`. -/
noncomputable def bdaC3 (μ s_u s_l L_f M₀ D φx : ℝ) : ℝ :=
  (D ^ 2 + 2 * s_u * (φx - M₀)) / ((1 - μ) * (1 - s_l * L_f))

theorem bdaC3_def (μ s_u s_l L_f M₀ D φx : ℝ) :
    bdaC3 μ s_u s_l L_f M₀ D φx =
      (D ^ 2 + 2 * s_u * (φx - M₀)) / ((1 - μ) * (1 - s_l * L_f)) := by rfl

/-- Nonnegativity of `bdaC1` under valid step-size and bound parameters. -/
theorem bdaC1_nonneg {μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1)
    (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hc_β : 0 ≤ c_β) (hD : 0 ≤ D) (hMF : 0 ≤ M_F) (hMf : 0 ≤ M_f) (hφ : M₀ ≤ φx) :
    0 ≤ bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx := by
  rw [bdaC1_def]
  have hμ_pos : 0 < μ := hμ.1
  have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2.le
  have hφ0 : 0 ≤ φx - M₀ := sub_nonneg.mpr hφ
  have hc0 : 0 ≤ bdaC0 β_min c_β := le_trans (by norm_num) (bdaC0_ge_three β_min c_β)
  have hden : 0 < min (min (1 - s_l * L_f) (1 - s_u * L_F)) 1 :=
    lt_min (lt_min (sub_pos.mpr hs_lL) (sub_pos.mpr hs_uL)) one_pos
  exact div_nonneg (by positivity) hden.le

/-- Monotonicity of `bdaC1` in the optimistic value argument `φx`. -/
theorem bdaC1_mono_phi {μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φ₁ φ₂ : ℝ}
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1) (hs_lL : s_l * L_f < 1) (hφ : φ₁ ≤ φ₂) :
    bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φ₁ ≤
      bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φ₂ := by
  rw [bdaC1_def, bdaC1_def]
  have hc0 : 0 ≤ bdaC0 β_min c_β := le_trans (by norm_num) (bdaC0_ge_three β_min c_β)
  have hden : 0 < min (min (1 - s_l * L_f) (1 - s_u * L_F)) 1 :=
    lt_min (lt_min (sub_pos.mpr hs_lL) (sub_pos.mpr hs_uL)) one_pos
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hmul : bdaC0 β_min c_β * (2 * s_u * (φ₁ - M₀)) ≤
      bdaC0 β_min c_β * (2 * s_u * (φ₂ - M₀)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hφ M₀) (by positivity)) hc0
  linarith

/-- Monotonicity of `bdaC2` in the optimistic value argument `φx`. -/
theorem bdaC2_mono_phi {μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φ₁ φ₂ : ℝ}
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1) (hs_lL : s_l * L_f < 1)
    (hL_f : 0 ≤ L_f) (hβ_min : 0 < β_min) (hD : 0 ≤ D) (hφ : φ₁ ≤ φ₂) :
    bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φ₁ ≤
      bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φ₂ := by
  rw [bdaC2_def, bdaC2_def]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (bdaC1_mono_phi hs_u hs_uL hs_lL hφ)) (by positivity)

/-- Monotonicity of `bdaC3` in the optimistic value argument `φx`. -/
theorem bdaC3_mono_phi {μ s_u s_l L_f M₀ D φ₁ φ₂ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hs_u : 0 < s_u) (hs_lL : s_l * L_f < 1) (hφ : φ₁ ≤ φ₂) :
    bdaC3 μ s_u s_l L_f M₀ D φ₁ ≤ bdaC3 μ s_u s_l L_f M₀ D φ₂ := by
  rw [bdaC3_def, bdaC3_def]
  have hden : 0 < (1 - μ) * (1 - s_l * L_f) := mul_pos (sub_pos.mpr hμ.2) (sub_pos.mpr hs_lL)
  refine div_le_div_of_nonneg_right ?_ hden.le
  have : 2 * s_u * (φ₁ - M₀) ≤ 2 * s_u * (φ₂ - M₀) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hφ M₀) (by positivity)
  linarith

/-! ### Quasi-monotonicity of consecutive BDA iterate differences -/

private lemma nonneg_of_beta_diff {β : ℕ → ℝ} {c_β : ℝ}
    (hβ_diff : ∀ j ≥ 1, |β j - β (j - 1)| ≤ c_β / ((j : ℝ) + 1) ^ 2) : 0 ≤ c_β := by
  have hb1 : 0 ≤ c_β / (((1 : ℕ) : ℝ) + 1) ^ 2 := (abs_nonneg _).trans (hβ_diff 1 le_rfl)
  have hmul := mul_nonneg hb1 (by positivity : 0 ≤ (((1 : ℕ) : ℝ) + 1) ^ 2)
  rwa [div_mul_cancel₀ _ (by positivity)] at hmul

/-- Squared-norm bound for the difference of two forward gradient steps with varying step weights
`γ_curr` and `γ_prev` on a convex `L`-smooth function. -/
private lemma forward_step_diff_sq_le {m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {L s γ_curr γ_prev : ℝ}
    (hconv : ConvexOn ℝ Set.univ ψ) (hsmooth : TauCeti.HasLipschitzGrad L ψ (gradient ψ))
    (hs : 0 ≤ s) (hγ_curr : 0 ≤ γ_curr) (hγ_prev : 0 < γ_prev) (hsγL : (s * γ_curr) * L ≤ 2)
    (y_curr y_prev : EuclideanSpace ℝ (Fin m)) :
    let z_curr := y_curr - (s * γ_curr) • gradient ψ y_curr
    let z_prev := y_prev - (s * γ_prev) • gradient ψ y_prev
    ‖z_curr - z_prev‖ ^ 2 ≤
      ‖y_curr - y_prev‖ ^ 2 +
        2 * s * |γ_curr - γ_prev| * ‖y_curr - y_prev‖ * ‖gradient ψ y_prev‖ +
        ((γ_curr - γ_prev) ^ 2 / γ_prev ^ 2) * ‖y_prev - z_prev‖ ^ 2 := by
  intro z_curr z_prev
  set u := (y_curr - (s * γ_curr) • gradient ψ y_curr) -
    (y_prev - (s * γ_curr) • gradient ψ y_prev)
  have hu_le : ‖u‖ ≤ ‖y_curr - y_prev‖ :=
    norm_sub_smul_grad_le hconv hsmooth (mul_nonneg hs hγ_curr) hsγL y_curr y_prev
  have hz_decomp : z_curr - z_prev = u - (s * (γ_curr - γ_prev)) • gradient ψ y_prev := by
    ext i
    simp only [z_curr, z_prev, u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hnorm_z : ‖z_curr - z_prev‖ ≤
      ‖y_curr - y_prev‖ + s * |γ_curr - γ_prev| * ‖gradient ψ y_prev‖ := by
    rw [hz_decomp]
    calc ‖u - (s * (γ_curr - γ_prev)) • gradient ψ y_prev‖
        ≤ ‖u‖ + ‖(s * (γ_curr - γ_prev)) • gradient ψ y_prev‖ := norm_sub_le _ _
      _ = ‖u‖ + s * |γ_curr - γ_prev| * ‖gradient ψ y_prev‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, mul_assoc]
      _ ≤ ‖y_curr - y_prev‖ + s * |γ_curr - γ_prev| * ‖gradient ψ y_prev‖ :=
          add_le_add hu_le le_rfl
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_z 2
  have hprev_norm : ‖y_prev - z_prev‖ = (s * γ_prev) * ‖gradient ψ y_prev‖ := by
    have hsub : y_prev - z_prev = (s * γ_prev) • gradient ψ y_prev := by simp [z_prev]
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hs hγ_prev.le)]
  have hlast_eq : (s * |γ_curr - γ_prev| * ‖gradient ψ y_prev‖) ^ 2 =
      ((γ_curr - γ_prev) ^ 2 / γ_prev ^ 2) * ‖y_prev - z_prev‖ ^ 2 := by
    rw [hprev_norm, mul_pow, mul_pow, sq_abs]
    field_simp [hγ_prev.ne']
  have hexpand : (‖y_curr - y_prev‖ + s * |γ_curr - γ_prev| * ‖gradient ψ y_prev‖) ^ 2 =
      ‖y_curr - y_prev‖ ^ 2 +
        2 * s * |γ_curr - γ_prev| * ‖y_curr - y_prev‖ * ‖gradient ψ y_prev‖ +
        (s * |γ_curr - γ_prev| * ‖gradient ψ y_prev‖) ^ 2 := by ring
  linarith

/-- Quasi-monotonicity inequality for consecutive squared step norms `‖y_{k+1}(x) - y_k(x)‖^2`
of the inner BDA sequence (`1 ≤ k`) under `α_j = 1 / (j + 1)` and
`|β_j - β_{j-1}| ≤ c_β / (j + 1)^2`. -/
theorem lem_monotone {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f β_min c_β D M_F M_f : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y) {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x)))
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hD : ∀ y y', y ∈ Y → y' ∈ Y → ‖y - y'‖ ≤ D)
    (hMF : ∀ y ∈ Y, ‖gradient (F x) y‖ ≤ M_F) (hMf : ∀ y ∈ Y, ‖gradient (f x) y‖ ≤ M_f)
    (hα : ∀ j, α j = 1 / ((j : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ j, β j ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ j ≥ 1, |β j - β (j - 1)| ≤ c_β / ((j : ℝ) + 1) ^ 2)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1) (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    let zU := bdaZUpper F s_u α ySeq
    let zL := bdaZLower f s_l β ySeq
    ‖ySeq (k + 1) x - ySeq k x‖ ^ 2 ≤
      ‖ySeq k x - ySeq (k - 1) x‖ ^ 2 +
        (μ / ((k : ℝ) + 1) ^ 2) * ‖ySeq (k - 1) x - zU k x‖ ^ 2 +
        (2 * (1 - μ) * s_l * c_β * D * M_f) / ((k : ℝ) + 1) ^ 2 +
        (2 * μ * s_u * D * M_F) / ((k : ℝ) * ((k : ℝ) + 1)) +
        ((1 - μ) * c_β ^ 2 / (β_min ^ 2 * ((k : ℝ) + 1) ^ 4)) *
          ‖ySeq (k - 1) x - zL k x‖ ^ 2 := by
  intro ySeq zU zL
  have hk_add : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hμ0 : 0 ≤ μ := hμ.1.le
  have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2.le
  have hy_k : ySeq k x ∈ Y := bdaIter_mem hYcl hYconv F f μ s_u s_l α β hy₀ k x
  have hy_prev : ySeq (k - 1) x ∈ Y := bdaIter_mem hYcl hYconv F f μ s_u s_l α β hy₀ (k - 1) x
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD y₀ y₀ hy₀ hy₀)
  have hc_β0 : 0 ≤ c_β := nonneg_of_beta_diff hβ_diff
  have hproj_step :
      ‖ySeq (k + 1) x - ySeq k x‖ ^ 2 ≤
        (1 - μ) * ‖zL (k + 1) x - zL k x‖ ^ 2 + μ * ‖zU (k + 1) x - zU k x‖ ^ 2 := by
    have hs1 := bdaIter_succ_eq_metricProj_comb Y F f μ s_u s_l α β y₀ k x
    have hs0 := bdaIter_succ_eq_metricProj_comb Y F f μ s_u s_l α β y₀ (k - 1) x
    dsimp only at hs1 hs0
    rw [hk_add] at hs0
    have hlip := (Optimization.lipschitzWith_one_metricProj Y).dist_le_mul
      ((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) ((1 - μ) • zL k x + μ • zU k x)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hs1, ← hs0] at hlip
    have hcomb_diff :
        ((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) -
          ((1 - μ) • zL k x + μ • zU k x) =
        (1 - μ) • (zL (k + 1) x - zL k x) + μ • (zU (k + 1) x - zU k x) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hcomb_diff] at hlip
    exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans
      (norm_convex_comb_sq_le hμ0 hμ.2.le _ _)
  have hα_k : α k = 1 / ((k : ℝ) + 1) := hα k
  have hα_prev : α (k - 1) = 1 / (k : ℝ) := by
    rw [hα (k - 1)]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_add
    rw [hcast]
  have hα_curr_pos : 0 ≤ α k := by rw [hα_k]; positivity
  have hα_prev_pos : 0 < α (k - 1) := by rw [hα_prev]; positivity
  have hα_curr_le1 : α k ≤ 1 := by rw [hα_k]; exact div_le_one_of_le₀ (by linarith) hk1_pos.le
  have hsαL : (s_u * α k) * L_F ≤ 2 := by
    have : (s_u * α k) * L_F ≤ s_u * L_F := by
      calc (s_u * α k) * L_F = α k * (s_u * L_F) := by ring
        _ ≤ 1 * (s_u * L_F) :=
            mul_le_mul_of_nonneg_right hα_curr_le1 (mul_nonneg hs_u.le hFsmooth.nonneg)
        _ = s_u * L_F := one_mul _
    linarith
  have hzU_raw := forward_step_diff_sq_le hFconv hFsmooth hs_u.le hα_curr_pos hα_prev_pos hsαL
    (ySeq k x) (ySeq (k - 1) x)
  dsimp only at hzU_raw
  have hzU_k1 : ySeq k x - (s_u * α k) • gradient (F x) (ySeq k x) = zU (k + 1) x :=
    (bdaZUpper_succ F s_u α ySeq k x).symm
  have hzU_k0 :
      ySeq (k - 1) x - (s_u * α (k - 1)) • gradient (F x) (ySeq (k - 1) x) = zU k x := by
    have := (bdaZUpper_succ F s_u α ySeq (k - 1) x).symm; rwa [hk_add] at this
  rw [hzU_k1, hzU_k0] at hzU_raw
  have hα_diff_abs : |α k - α (k - 1)| = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [hα_k, hα_prev]
    have hsub : 1 / ((k : ℝ) + 1) - 1 / (k : ℝ) = -(1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
      field_simp [hk_pos.ne', hk1_pos.ne']; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
  have hα_ratio : (α k - α (k - 1)) ^ 2 / α (k - 1) ^ 2 = 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [← sq_abs, hα_diff_abs, hα_prev]; field_simp [hk_pos.ne', hk1_pos.ne']
  have hzU_bound :
      ‖zU (k + 1) x - zU k x‖ ^ 2 ≤
        ‖ySeq k x - ySeq (k - 1) x‖ ^ 2 +
          (2 * s_u * D * M_F) / ((k : ℝ) * ((k : ℝ) + 1)) +
          (1 / ((k : ℝ) + 1) ^ 2) * ‖ySeq (k - 1) x - zU k x‖ ^ 2 := by
    rw [hα_diff_abs, hα_ratio] at hzU_raw
    have hprod_le :
        ‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (F x) (ySeq (k - 1) x)‖ ≤ D * M_F :=
      mul_le_mul (hD _ _ hy_k hy_prev) (hMF _ hy_prev) (norm_nonneg _) hD0
    have hmid_le :
        2 * s_u * (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
          ‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (F x) (ySeq (k - 1) x)‖ ≤
        (2 * s_u * D * M_F) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have hrew1 : 2 * s_u * (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
          ‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (F x) (ySeq (k - 1) x)‖ =
          (2 * s_u / ((k : ℝ) * ((k : ℝ) + 1))) *
            (‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (F x) (ySeq (k - 1) x)‖) := by ring
      have hrew2 : (2 * s_u * D * M_F) / ((k : ℝ) * ((k : ℝ) + 1)) =
          (2 * s_u / ((k : ℝ) * ((k : ℝ) + 1))) * (D * M_F) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    linarith
  have hβ_curr_pos : 0 < β k := lt_of_lt_of_le hβ_min (hβ_mem k).1
  have hβ_prev_pos : 0 < β (k - 1) := lt_of_lt_of_le hβ_min (hβ_mem (k - 1)).1
  have hsβL : (s_l * β k) * L_f ≤ 2 := by
    have : (s_l * β k) * L_f ≤ s_l * L_f := by
      calc (s_l * β k) * L_f = β k * (s_l * L_f) := by ring
        _ ≤ 1 * (s_l * L_f) :=
            mul_le_mul_of_nonneg_right (hβ_mem k).2 (mul_nonneg hs_l.le hfsmooth.nonneg)
        _ = s_l * L_f := one_mul _
    linarith
  have hzL_raw := forward_step_diff_sq_le hfconv hfsmooth hs_l.le hβ_curr_pos.le hβ_prev_pos hsβL
    (ySeq k x) (ySeq (k - 1) x)
  dsimp only at hzL_raw
  have hzL_k1 : ySeq k x - (s_l * β k) • gradient (f x) (ySeq k x) = zL (k + 1) x :=
    (bdaZLower_succ f s_l β ySeq k x).symm
  have hzL_k0 :
      ySeq (k - 1) x - (s_l * β (k - 1)) • gradient (f x) (ySeq (k - 1) x) = zL k x := by
    have := (bdaZLower_succ f s_l β ySeq (k - 1) x).symm; rwa [hk_add] at this
  rw [hzL_k1, hzL_k0] at hzL_raw
  have hβ_dk : |β k - β (k - 1)| ≤ c_β / ((k : ℝ) + 1) ^ 2 := hβ_diff k hk
  have hβ_ratio : (β k - β (k - 1)) ^ 2 / β (k - 1) ^ 2 ≤
      c_β ^ 2 / (β_min ^ 2 * ((k : ℝ) + 1) ^ 4) := by
    rw [← sq_abs]
    have hnum := pow_le_pow_left₀ (abs_nonneg _) hβ_dk 2
    have hden := pow_le_pow_left₀ hβ_min.le (hβ_mem (k - 1)).1 2
    calc |β k - β (k - 1)| ^ 2 / β (k - 1) ^ 2
        ≤ (c_β / ((k : ℝ) + 1) ^ 2) ^ 2 / β_min ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = c_β ^ 2 / (β_min ^ 2 * ((k : ℝ) + 1) ^ 4) := by field_simp [hβ_min.ne', hk1_pos.ne']
  have hzL_bound :
      ‖zL (k + 1) x - zL k x‖ ^ 2 ≤
        ‖ySeq k x - ySeq (k - 1) x‖ ^ 2 +
          (2 * s_l * c_β * D * M_f) / ((k : ℝ) + 1) ^ 2 +
          (c_β ^ 2 / (β_min ^ 2 * ((k : ℝ) + 1) ^ 4)) * ‖ySeq (k - 1) x - zL k x‖ ^ 2 := by
    have hprod_le :
        |β k - β (k - 1)| * (‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (f x) (ySeq (k - 1) x)‖) ≤
          (c_β / ((k : ℝ) + 1) ^ 2) * (D * M_f) :=
      mul_le_mul hβ_dk
        (mul_le_mul (hD _ _ hy_k hy_prev) (hMf _ hy_prev) (norm_nonneg _) hD0)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    have hmid_le :
        2 * s_l * |β k - β (k - 1)| *
          ‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (f x) (ySeq (k - 1) x)‖ ≤
        (2 * s_l * c_β * D * M_f) / ((k : ℝ) + 1) ^ 2 := by
      have hrew1 : 2 * s_l * |β k - β (k - 1)| *
          ‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (f x) (ySeq (k - 1) x)‖ =
          (2 * s_l) * (|β k - β (k - 1)| *
            (‖ySeq k x - ySeq (k - 1) x‖ * ‖gradient (f x) (ySeq (k - 1) x)‖)) := by ring
      have hrew2 : (2 * s_l * c_β * D * M_f) / ((k : ℝ) + 1) ^ 2 =
          (2 * s_l) * ((c_β / ((k : ℝ) + 1) ^ 2) * (D * M_f)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hsq_le := mul_le_mul_of_nonneg_right hβ_ratio (sq_nonneg ‖ySeq (k - 1) x - zL k x‖)
    linarith
  have hcomb_L := mul_le_mul_of_nonneg_left hzL_bound h1μ
  have hcomb_U := mul_le_mul_of_nonneg_left hzU_bound hμ0
  have halg :
      (1 - μ) * (‖ySeq k x - ySeq (k - 1) x‖ ^ 2 +
        (2 * s_l * c_β * D * M_f) / ((k : ℝ) + 1) ^ 2 +
        (c_β ^ 2 / (β_min ^ 2 * ((k : ℝ) + 1) ^ 4)) * ‖ySeq (k - 1) x - zL k x‖ ^ 2) +
      μ * (‖ySeq k x - ySeq (k - 1) x‖ ^ 2 +
        (2 * s_u * D * M_F) / ((k : ℝ) * ((k : ℝ) + 1)) +
        (1 / ((k : ℝ) + 1) ^ 2) * ‖ySeq (k - 1) x - zU k x‖ ^ 2) =
      ‖ySeq k x - ySeq (k - 1) x‖ ^ 2 +
        (μ / ((k : ℝ) + 1) ^ 2) * ‖ySeq (k - 1) x - zU k x‖ ^ 2 +
        (2 * (1 - μ) * s_l * c_β * D * M_f) / ((k : ℝ) + 1) ^ 2 +
        (2 * μ * s_u * D * M_F) / ((k : ℝ) * ((k : ℝ) + 1)) +
        ((1 - μ) * c_β ^ 2 / (β_min ^ 2 * ((k : ℝ) + 1) ^ 4)) *
          ‖ySeq (k - 1) x - zL k x‖ ^ 2 := by ring
  linarith

/-! ### Harmonic-logarithmic and quartic-window auxiliary inequalities -/

private lemma one_div_add_one_le_log_sub {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hexp := Real.add_one_le_exp (-(1 / (x + 1)))
  have hrew : -(1 / (x + 1)) + 1 = x / (x + 1) := by field_simp [hx1.ne']; ring
  rw [hrew] at hexp
  have hlog := Real.log_le_log (div_pos hx hx1) hexp
  rw [Real.log_exp, Real.log_div hx.ne' hx1.ne'] at hlog
  linarith

private lemma sum_Ico_one_div_add_one_le_log {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, (1 / ((j : ℝ) + 1))) ≤ Real.log (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
    rw [Nat.add_succ, Finset.sum_Ico_succ_top hm1]
    have hstep := one_div_add_one_le_log_sub (by positivity : (0 : ℝ) < ((1 + m : ℕ) : ℝ))
    have hcast : (((1 + m + 1 : ℕ) : ℝ)) = ((1 + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]; linarith [ih hm1]

private lemma sum_range_one_div_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) ≤ 1 + Real.log (n : ℝ) := by
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (Nat.zero_le 1) hn]
  have h0 : (∑ k ∈ Finset.Ico (0 : ℕ) 1, (1 / ((k : ℝ) + 1))) = 1 := by simp
  rw [h0]
  linarith [sum_Ico_one_div_add_one_le_log hn]

private lemma sum_Ico_ten_le_log_sub_log9 (d : ℕ) :
    (∑ q ∈ Finset.Ico 10 (9 + d + 1), (1 / ((q : ℝ) + 1))) ≤
      Real.log ((9 + d : ℕ) : ℝ) - Real.log 9 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : 10 ≤ 9 + d + 1 := by omega
    rw [show 9 + (d + 1) + 1 = (9 + d + 1) + 1 by omega, Finset.sum_Ico_succ_top hle]
    set q := 9 + d + 1
    have hq_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < q - 1)
    have hstep := one_div_add_one_le_log_sub hq_pos
    have hq_cast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
      exact_mod_cast (show q - 1 + 1 = q by omega)
    rw [hq_cast] at hstep
    have hmono : 1 / ((q : ℝ) + 1) ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hprev_eq : ((9 + d : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by congr 1
    have hcurr_eq : ((9 + (d + 1) : ℕ) : ℝ) = (q : ℝ) := by congr 1
    rw [hprev_eq] at ih
    rw [hcurr_eq]
    linarith

private lemma sum_range_succ_one_div_add_one_le {k : ℕ} (hk : 9 ≤ k) :
    (∑ q ∈ Finset.range (k + 1), (1 / ((q : ℝ) + 1))) ≤ 1 + Real.log (k : ℝ) := by
  have hk10 : 10 ≤ k + 1 := by omega
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive (fun q : ℕ ↦ 1 / ((q : ℝ) + 1)) (Nat.zero_le 10) hk10]
  have h10 : (∑ q ∈ Finset.Ico (0 : ℕ) 10, (1 / ((q : ℝ) + 1))) ≤ 3 := by
    rw [← Finset.range_eq_Ico]
    norm_num [Finset.sum_range_succ]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have htail := sum_Ico_ten_le_log_sub_log9 d
  have hlog9 : 2 ≤ Real.log 9 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ ≤ 3 * 3 := mul_le_mul hexp1.le hexp1.le (Real.exp_pos 1).le (by norm_num)
      _ = 9 := by norm_num
  linarith

private lemma one_add_log_div_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 + Real.log b) / b ≤ (1 + Real.log a) / a := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  rw [div_le_div_iff₀ hb_pos ha_pos]
  have hlog_div : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog_div
  have hmul := mul_le_mul_of_nonneg_right hlog_div ha_pos.le
  have hcancel : (b / a - 1) * a = b - a := by field_simp [ha_pos.ne']
  rw [hcancel, sub_mul] at hmul
  have hloga_nonneg : 0 ≤ Real.log a := Real.log_nonneg ha
  have hloga_le : Real.log a * a ≤ Real.log a * b :=
    mul_le_mul_of_nonneg_left hab hloga_nonneg
  have hexp1 : (1 + Real.log b) * a = a + Real.log b * a := by ring
  have hexp2 : (1 + Real.log a) * b = b + Real.log a * b := by ring
  linarith

private lemma rpow_quarter_le_one_add_log_of_le_256 {k : ℕ} (hk2 : 2 ≤ k) (hk256 : k ≤ 256) :
    (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 + Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hpow4 : (k : ℝ) ≤ (1 + Real.log (k : ℝ)) ^ 4 := by
    by_cases hk3 : k = 2
    · subst hk3
      have hlog4 : 1 ≤ Real.log 4 := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith
      have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow, Nat.cast_ofNat]
      have hlog2 : (3 : ℝ) / 2 ≤ 1 + Real.log 2 := by linarith
      calc ((2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
        _ ≤ (1 + Real.log ((2 : ℕ) : ℝ)) ^ 4 := by
            push_cast; exact pow_le_pow_left₀ (by norm_num) hlog2 4
    · by_cases hk16 : k ≤ 16
      · have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
        have hlogk : 1 ≤ Real.log (k : ℝ) := by rw [Real.le_log_iff_exp_le hk_pos]; linarith
        have hk_le16 : (k : ℝ) ≤ 16 := by exact_mod_cast hk16
        calc (k : ℝ) ≤ 16 := hk_le16
          _ = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (1 + Real.log (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      · by_cases hk81 : k ≤ 81
        · have hk_ge17 : (17 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 17 ≤ k)
          have hlogk : 2 ≤ Real.log (k : ℝ) := by
            rw [Real.le_log_iff_exp_le hk_pos]
            have hexp2 : Real.exp 2 ≤ 9 := by
              calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
                _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
                _ ≤ 3 * 3 := mul_le_mul hexp1.le hexp1.le hexp0 (by norm_num)
                _ = 9 := by norm_num
            linarith
          have hk_le81 : (k : ℝ) ≤ 81 := by exact_mod_cast hk81
          calc (k : ℝ) ≤ 81 := hk_le81
            _ = (3 : ℝ) ^ 4 := by norm_num
            _ ≤ (1 + Real.log (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        · have hk_ge82 : (82 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 82 ≤ k)
          have hlogk : 3 ≤ Real.log (k : ℝ) := by
            rw [Real.le_log_iff_exp_le hk_pos]
            have hexp3 : Real.exp 3 ≤ 27 := by
              calc Real.exp 3 = Real.exp (1 + 1 + 1) := by norm_num
                _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [Real.exp_add, Real.exp_add]
                _ ≤ 3 * 3 * 3 := mul_le_mul
                    (mul_le_mul hexp1.le hexp1.le hexp0 (by norm_num))
                    hexp1.le hexp0 (by norm_num)
                _ = 27 := by norm_num
            linarith
          have hk_le256 : (k : ℝ) ≤ 256 := by exact_mod_cast hk256
          calc (k : ℝ) ≤ 256 := hk_le256
            _ = (4 : ℝ) ^ 4 := by norm_num
            _ ≤ (1 + Real.log (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hrpow4 : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (k : ℝ) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hk_pos.le]; norm_num
  have h1log_nonneg : 0 ≤ 1 + Real.log (k : ℝ) := by
    have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  by_contra hlt; push Not at hlt
  have hlt4 := pow_lt_pow_left₀ hlt h1log_nonneg (by norm_num : 4 ≠ 0)
  linarith

private lemma window_ratio_le_two_thirds {k : ℕ} (hk : 257 ≤ k) :
    let m := ⌈(k : ℝ) ^ ((1 : ℝ) / 4)⌉₊
    let n₀ := k + 1 - m
    5 ≤ m ∧ m ≤ k - 1 ∧
      ((m : ℝ) * ((m : ℝ) - 1)) / (2 * Real.sqrt (n₀ : ℝ)) ≤ 2 / 3 := by
  intro m n₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_ge5 : 5 ≤ m := by
    have h4_lt : (4 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4) := by
      by_contra hle; push Not at hle
      have hp4 := pow_le_pow_left₀ (Real.rpow_nonneg hk_pos.le _) hle 4
      have hrpow4 : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (k : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hk_pos.le]; norm_num
      rw [hrpow4] at hp4
      have hk_257 : (257 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      norm_num at hp4; linarith
    have h4_lt_m : 4 < m := Nat.lt_ceil.mpr (by exact_mod_cast h4_lt)
    omega
  have hm_le_k1 : m ≤ k - 1 := by
    refine Nat.ceil_le.mpr ?_
    by_contra hlt; push Not at hlt
    have hp4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    have hrpow4 : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (k : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hk_pos.le]; norm_num
    rw [hrpow4] at hp4
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have hc : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (show k - 1 + 1 = k by omega)
      linarith
    rw [hk_cast] at hp4
    set t : ℝ := (k : ℝ) - 257
    have ht : 0 ≤ t := by
      have hk_r : (257 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hid : ((t + 257) - 1) ^ 4 - (t + 257) =
        t ^ 4 + 1024 * t ^ 3 + 393216 * t ^ 2 + 67108863 * t + 4294967039 := by ring
    have hk_t : (k : ℝ) = t + 257 := by dsimp [t]; ring
    rw [hk_t] at hp4
    have : 0 ≤ t ^ 4 + 1024 * t ^ 3 + 393216 * t ^ 2 + 67108863 * t + 4294967039 := by positivity
    linarith
  have hm1_lt_k : (m - 1) ^ 4 + 1 ≤ k := by
    have hlt_rpow : ((m - 1 : ℕ) : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.lt_ceil.mp (by dsimp only [m]; omega)
    have hp4 := pow_lt_pow_left₀ hlt_rpow (by positivity) (by norm_num : 4 ≠ 0)
    have hrpow4 : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (k : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hk_pos.le]; norm_num
    rw [hrpow4] at hp4
    have hnat : (m - 1) ^ 4 < k := by exact_mod_cast hp4
    omega
  have hn0_ge : ((m : ℝ) - 1) ^ 4 + 2 - (m : ℝ) ≤ (n₀ : ℝ) := by
    have hn0_nat : (m - 1) ^ 4 + 2 ≤ n₀ + m := by
      have : n₀ + m = k + 1 := Nat.sub_add_cancel (by omega : m ≤ k + 1); omega
    have hcast : (((m - 1 : ℕ) : ℝ)) ^ 4 + 2 ≤ (n₀ : ℝ) + (m : ℝ) := by exact_mod_cast hn0_nat
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have hc : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
      linarith
    rw [hm1_cast] at hcast; linarith
  have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (by omega : 0 < n₀)
  have hpoly : 9 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 ≤ 16 * (n₀ : ℝ) := by
    set t : ℝ := (m : ℝ) - 5
    have ht : 0 ≤ t := by
      have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge5
      linarith
    have hid : 16 * (((t + 5) - 1) ^ 4 + 2 - (t + 5)) - 9 * (t + 5) ^ 2 * ((t + 5) - 1) ^ 2 =
        7 * t ^ 4 + 94 * t ^ 3 + 447 * t ^ 2 + 840 * t + 448 := by ring
    have hm_t : (m : ℝ) = t + 5 := by dsimp [t]; ring
    have hpos : 0 ≤ 7 * t ^ 4 + 94 * t ^ 3 + 447 * t ^ 2 + 840 * t + 448 := by positivity
    rw [hm_t] at hn0_ge ⊢; linarith
  have hsqrt_ineq : 3 * ((m : ℝ) * ((m : ℝ) - 1)) ≤ 4 * Real.sqrt (n₀ : ℝ) := by
    have hsq : (3 * ((m : ℝ) * ((m : ℝ) - 1))) ^ 2 ≤ (4 * Real.sqrt (n₀ : ℝ)) ^ 2 := by
      have hlhs : (3 * ((m : ℝ) * ((m : ℝ) - 1))) ^ 2 =
          9 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 := by ring
      have hrhs : (4 * Real.sqrt (n₀ : ℝ)) ^ 2 = 16 * (n₀ : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn0_pos.le]; ring
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  refine ⟨hm_ge5, hm_le_k1, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma sum_Ico_sub_eq_choose (m a : ℕ) :
    (∑ q ∈ Finset.Ico a (a + m), (((a + m - 1) - q : ℕ) : ℝ)) =
      (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < a + (m + 1))]
    have hbot : ((a + (m + 1) - 1) - a : ℕ) = m := by omega
    have hcongr : (∑ q ∈ Finset.Ico (a + 1) (a + (m + 1)), (((a + (m + 1) - 1) - q : ℕ) : ℝ)) =
        ∑ q ∈ Finset.Ico (a + 1) ((a + 1) + m), ((((a + 1) + m - 1) - q : ℕ) : ℝ) := by
      rw [show a + (m + 1) = (a + 1) + m by omega]
    rw [hbot, hcongr, ih (a + 1)]; push_cast; ring

/-! ### Step-difference complexity (`O((1 + log n) / n)`) and Theorem 4 -/

/-- Telescoping sum bound for the three BDA squared residuals over `Finset.range N`. -/
private lemma bda_sum_residuals_le {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min D : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y) {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x))) (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hD : ∀ y y', y ∈ Y → y' ∈ Y → ‖y - y'‖ ≤ D)
    (hα : ∀ j, α j = 1 / ((j : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ j, β j ∈ Set.Icc β_min 1)
    (hs_u : 0 < s_u) (hs_l : 0 < s_l) (hμ : μ ∈ Set.Ioo 0 1)
    {yBar : EuclideanSpace ℝ (Fin m)} (hyBar : yBar ∈ simpleBilevelSolSet Y F f x) (N : ℕ) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    let zU := bdaZUpper F s_u α ySeq
    let zL := bdaZLower f s_l β ySeq
    (1 - μ) * (1 - s_l * L_f) * (∑ k ∈ Finset.range N, ‖ySeq k x - zL (k + 1) x‖ ^ 2) +
      μ * (1 - s_u * L_F) * (∑ k ∈ Finset.range N, ‖ySeq k x - zU (k + 1) x‖ ^ 2) +
      (∑ k ∈ Finset.range N,
        ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2) ≤
    D ^ 2 + 2 * s_u * (optimisticVal Y F f x - M₀) *
      (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) := by
  intro ySeq zU zL
  obtain ⟨hyBarY, hyBarS, _⟩ := mem_simpleBilevelSolSet_iff.mp hyBar
  have hF_yBar : F x yBar = optimisticVal Y F f x :=
    eq_optimisticVal_of_mem_simpleBilevelSolSet hyBar
  have hφ_ge : 0 ≤ optimisticVal Y F f x - M₀ := by
    rw [← hF_yBar]; exact sub_nonneg.mpr (hFbdd yBar)
  have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2.le
  have hμ0 : 0 ≤ μ := hμ.1.le
  have hstep : ∀ k : ℕ,
      ‖yBar - ySeq (k + 1) x‖ ^ 2 +
        (1 - μ) * (1 - s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        μ * (1 - s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
        ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 ≤
      ‖yBar - ySeq k x‖ ^ 2 +
        2 * s_u * (optimisticVal Y F f x - M₀) * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hα_Ioc : α k ∈ Set.Ioc 0 1 := by
      rw [hα k]; exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hβ_Ioc : β k ∈ Set.Ioc 0 1 := ⟨lt_of_lt_of_le hβ_min (hβ_mem k).1, (hβ_mem k).2⟩
    have hlem1 := simple_bilevel_lem hYcl hYconv y₀ hFconv hFsmooth hfconv hfsmooth
      hα_Ioc hβ_Ioc hs_u hs_l hμ hyBarY
    dsimp only at hlem1
    have hmul := mul_le_mul_of_nonneg_left hlem1 (by positivity : 0 ≤ 2 * s_l)
    have hf_ge : 0 ≤ 2 * s_l * ((1 - μ) * β k * (f x (zL (k + 1) x) - f x yBar)) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg h1μ hβ_Ioc.1.le)
        (sub_nonneg.mpr (mem_lowerSolSet_iff.mp hyBarS (zL (k + 1) x))))
    have hα_coef : 1 - s_u * L_F ≤ 1 - α k * s_u * L_F := by
      have : α k * s_u * L_F ≤ s_u * L_F := by
        calc α k * s_u * L_F = α k * (s_u * L_F) := by ring
          _ ≤ 1 * (s_u * L_F) :=
              mul_le_mul_of_nonneg_right hα_Ioc.2 (mul_nonneg hs_u.le hFsmooth.nonneg)
          _ = s_u * L_F := one_mul _
      linarith
    have hβ_coef : 1 - s_l * L_f ≤ 1 - β k * s_l * L_f := by
      have : β k * s_l * L_f ≤ s_l * L_f := by
        calc β k * s_l * L_f = β k * (s_l * L_f) := by ring
          _ ≤ 1 * (s_l * L_f) :=
              mul_le_mul_of_nonneg_right hβ_Ioc.2 (mul_nonneg hs_l.le hfsmooth.nonneg)
          _ = s_l * L_f := one_mul _
      linarith
    have hU_le : μ * (1 - s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 ≤
        2 * s_l * ((μ / (2 * s_l)) * (1 - α k * s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2) := by
      have hc : 2 * s_l * ((μ / (2 * s_l)) * (1 - α k * s_u * L_F) *
          ‖ySeq k x - zU (k + 1) x‖ ^ 2) =
          μ * (1 - α k * s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 := by field_simp [hs_l.ne']
      rw [hc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_coef hμ0) (sq_nonneg _)
    have hL_le : (1 - μ) * (1 - s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤
        2 * s_l * (((1 - μ) / (2 * s_l)) * (1 - β k * s_l * L_f) *
          ‖ySeq k x - zL (k + 1) x‖ ^ 2) := by
      have hc : 2 * s_l * (((1 - μ) / (2 * s_l)) * (1 - β k * s_l * L_f) *
          ‖ySeq k x - zL (k + 1) x‖ ^ 2) =
          (1 - μ) * (1 - β k * s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 := by
        field_simp [hs_l.ne']
      rw [hc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_coef h1μ) (sq_nonneg _)
    have hF_le : 2 * s_l * ((μ * s_u * α k / s_l) * (F x yBar - F x (zU (k + 1) x))) ≤
        2 * s_u * (optimisticVal Y F f x - M₀) * (1 / ((k : ℝ) + 1)) := by
      have hc : 2 * s_l * ((μ * s_u * α k / s_l) * (F x yBar - F x (zU (k + 1) x))) =
          2 * s_u * α k * (μ * (optimisticVal Y F f x - F x (zU (k + 1) x))) := by
        rw [hF_yBar]; field_simp [hs_l.ne']
      rw [hc, hα k]
      have h1 : optimisticVal Y F f x - F x (zU (k + 1) x) ≤ optimisticVal Y F f x - M₀ :=
        sub_le_sub_left (hFbdd _) _
      have h2 : μ * (optimisticVal Y F f x - F x (zU (k + 1) x)) ≤
          optimisticVal Y F f x - M₀ := by
        have hle1 := mul_le_mul_of_nonneg_right hμ.2.le hφ_ge
        have hle2 := mul_le_mul_of_nonneg_left h1 hμ0
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ 2 * s_u * (1 / ((k : ℝ) + 1)))
      linarith
    have hsimp_mul :
        2 * s_l * ((1 - μ) * β k * f x (zL (k + 1) x) +
          (μ * s_u * α k / s_l) * F x (zU (k + 1) x) +
          (μ / (2 * s_l)) * (1 - α k * s_u * L_F) * ‖ySeq k x - zU (k + 1) x‖ ^ 2 +
          (1 / (2 * s_l)) * ‖yBar - ySeq (k + 1) x‖ ^ 2 +
          (1 / (2 * s_l)) *
            ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 +
          ((1 - μ) / (2 * s_l)) * (1 - β k * s_l * L_f) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 -
          (1 / (2 * s_l)) * ‖yBar - ySeq k x‖ ^ 2) -
        2 * s_l * ((1 - μ) * β k * f x yBar + (μ * s_u * α k / s_l) * F x yBar) =
        2 * s_l * ((1 - μ) * β k * (f x (zL (k + 1) x) - f x yBar)) -
          2 * s_l * ((μ * s_u * α k / s_l) * (F x yBar - F x (zU (k + 1) x))) +
          2 * s_l * ((μ / (2 * s_l)) * (1 - α k * s_u * L_F) *
            ‖ySeq k x - zU (k + 1) x‖ ^ 2) +
          2 * s_l * (((1 - μ) / (2 * s_l)) * (1 - β k * s_l * L_f) *
            ‖ySeq k x - zL (k + 1) x‖ ^ 2) +
          ‖yBar - ySeq (k + 1) x‖ ^ 2 +
          ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2 -
          ‖yBar - ySeq k x‖ ^ 2 := by field_simp [hs_l.ne']; ring
    linarith
  have htele :
      ‖yBar - ySeq N x‖ ^ 2 +
        (1 - μ) * (1 - s_l * L_f) * (∑ k ∈ Finset.range N, ‖ySeq k x - zL (k + 1) x‖ ^ 2) +
        μ * (1 - s_u * L_F) * (∑ k ∈ Finset.range N, ‖ySeq k x - zU (k + 1) x‖ ^ 2) +
        (∑ k ∈ Finset.range N,
          ‖((1 - μ) • zL (k + 1) x + μ • zU (k + 1) x) - ySeq (k + 1) x‖ ^ 2) ≤
      ‖yBar - y₀‖ ^ 2 + 2 * s_u * (optimisticVal Y F f x - M₀) *
        (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) := by
    induction N with
    | zero => dsimp [ySeq]; simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      linarith [hstep N]
  have hd0 : ‖yBar - y₀‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hD yBar y₀ hyBarY hy₀) 2
  linarith [sq_nonneg ‖yBar - ySeq N x‖]

/-- Consecutive iterate step complexity `‖y_N(x) - y_{N-1}(x)‖^2 ≤ C_1 (1 + log N) / N` for all
`1 ≤ N`. -/
private lemma bda_iter_step_sq_le_bdaC1 {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y) {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x))) (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hD : ∀ y y', y ∈ Y → y' ∈ Y → ‖y - y'‖ ≤ D)
    (hMF : ∀ y ∈ Y, ‖gradient (F x) y‖ ≤ M_F) (hMf : ∀ y ∈ Y, ‖gradient (f x) y‖ ≤ M_f)
    (hα : ∀ j, α j = 1 / ((j : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ j, β j ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ j ≥ 1, |β j - β (j - 1)| ≤ c_β / ((j : ℝ) + 1) ^ 2)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1) (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1) (hSol : (simpleBilevelSolSet Y F f x).Nonempty)
    {N : ℕ} (hN : 1 ≤ N) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    ‖ySeq N x - ySeq (N - 1) x‖ ^ 2 ≤
      bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f (optimisticVal Y F f x) *
        (1 + Real.log (N : ℝ)) / (N : ℝ) := by
  intro ySeq
  set zU := bdaZUpper F s_u α ySeq
  set zL := bdaZLower f s_l β ySeq
  set φx := optimisticVal Y F f x
  obtain ⟨yBar, hyBar⟩ := hSol
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD y₀ y₀ hy₀ hy₀)
  have hMF0 : 0 ≤ M_F := (norm_nonneg _).trans (hMF y₀ hy₀)
  have hMf0 : 0 ≤ M_f := (norm_nonneg _).trans (hMf y₀ hy₀)
  have hc_β0 : 0 ≤ c_β := nonneg_of_beta_diff hβ_diff
  have hμ0 : 0 ≤ μ := hμ.1.le
  have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2.le
  let d : ℕ → ℝ := fun k ↦ ‖ySeq (k + 1) x - ySeq k x‖ ^ 2
  have htele_q : ∀ q : ℕ,
      (((1 + q : ℕ) : ℝ)) * d q - (∑ k ∈ Finset.range (1 + q), d k) ≤
        μ * (∑ k ∈ Finset.range q, ‖ySeq k x - zU (k + 1) x‖ ^ 2) +
          ((1 - μ) * c_β ^ 2 / β_min ^ 2) *
            (∑ k ∈ Finset.range q, ‖ySeq k x - zL (k + 1) x‖ ^ 2) +
          (2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) *
            (∑ j ∈ Finset.Ico 1 (1 + q), (1 / ((j : ℝ) + 1))) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      set j := 1 + q
      have hj_ge1 : 1 ≤ j := Nat.le_add_right 1 q
      have hmon :
          ‖ySeq (j + 1) x - ySeq j x‖ ^ 2 ≤
            ‖ySeq j x - ySeq (j - 1) x‖ ^ 2 +
              (μ / ((j : ℝ) + 1) ^ 2) * ‖ySeq (j - 1) x - zU j x‖ ^ 2 +
              (2 * (1 - μ) * s_l * c_β * D * M_f) / ((j : ℝ) + 1) ^ 2 +
              (2 * μ * s_u * D * M_F) / ((j : ℝ) * ((j : ℝ) + 1)) +
              ((1 - μ) * c_β ^ 2 / (β_min ^ 2 * ((j : ℝ) + 1) ^ 4)) *
                ‖ySeq (j - 1) x - zL j x‖ ^ 2 :=
        lem_monotone hYcl hYconv hy₀ hFconv hFsmooth hfconv hfsmooth
          hD hMF hMf hα hβ_min hβ_mem hβ_diff hs_u hs_uL hs_l hs_lL hμ hj_ge1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hmul_j := mul_le_mul_of_nonneg_left hmon hj_pos.le
      have hU_j : (j : ℝ) * ((μ / ((j : ℝ) + 1) ^ 2) * ‖ySeq (j - 1) x - zU j x‖ ^ 2) ≤
          μ * ‖ySeq (j - 1) x - zU j x‖ ^ 2 := by
        have hrat : (j : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        calc (j : ℝ) * ((μ / ((j : ℝ) + 1) ^ 2) * ‖ySeq (j - 1) x - zU j x‖ ^ 2)
            = ((j : ℝ) / ((j : ℝ) + 1) ^ 2) * (μ * ‖ySeq (j - 1) x - zU j x‖ ^ 2) := by ring
          _ ≤ 1 * (μ * ‖ySeq (j - 1) x - zU j x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = μ * ‖ySeq (j - 1) x - zU j x‖ ^ 2 := one_mul _
      have hL_j :
          (j : ℝ) * (((1 - μ) * c_β ^ 2 / (β_min ^ 2 * ((j : ℝ) + 1) ^ 4)) *
            ‖ySeq (j - 1) x - zL j x‖ ^ 2) ≤
          ((1 - μ) * c_β ^ 2 / β_min ^ 2) * ‖ySeq (j - 1) x - zL j x‖ ^ 2 := by
        have hrat : (j : ℝ) / ((j : ℝ) + 1) ^ 4 ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
            _ ≤ ((j : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        calc (j : ℝ) * (((1 - μ) * c_β ^ 2 / (β_min ^ 2 * ((j : ℝ) + 1) ^ 4)) *
              ‖ySeq (j - 1) x - zL j x‖ ^ 2)
            = ((j : ℝ) / ((j : ℝ) + 1) ^ 4) *
                (((1 - μ) * c_β ^ 2 / β_min ^ 2) * ‖ySeq (j - 1) x - zL j x‖ ^ 2) := by
              field_simp [hβ_min.ne', hj1_pos.ne']
          _ ≤ 1 * (((1 - μ) * c_β ^ 2 / β_min ^ 2) * ‖ySeq (j - 1) x - zL j x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = ((1 - μ) * c_β ^ 2 / β_min ^ 2) * ‖ySeq (j - 1) x - zL j x‖ ^ 2 := one_mul _
      have hMF_j :
          (j : ℝ) * ((2 * μ * s_u * D * M_F) / ((j : ℝ) * ((j : ℝ) + 1))) =
            (2 * μ * s_u * D * M_F) * (1 / ((j : ℝ) + 1)) := by
        field_simp [hj_pos.ne', hj1_pos.ne']
      have hMf_j :
          (j : ℝ) * ((2 * (1 - μ) * s_l * c_β * D * M_f) / ((j : ℝ) + 1) ^ 2) ≤
            (2 * (1 - μ) * s_l * c_β * D * M_f) * (1 / ((j : ℝ) + 1)) := by
        have hrat : (j : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 1 / ((j : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) hj1_pos]; nlinarith
        calc (j : ℝ) * ((2 * (1 - μ) * s_l * c_β * D * M_f) / ((j : ℝ) + 1) ^ 2)
            = (2 * (1 - μ) * s_l * c_β * D * M_f) * ((j : ℝ) / ((j : ℝ) + 1) ^ 2) := by ring
          _ ≤ (2 * (1 - μ) * s_l * c_β * D * M_f) * (1 / ((j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
      have h_idx : j - 1 = q := by omega
      have h_q1 : q + 1 = j := by omega
      have h_top : 1 + (q + 1) = j + 1 := by omega
      have hstep_dj : (j : ℝ) * (d (q + 1) - d q) ≤
          μ * ‖ySeq q x - zU (q + 1) x‖ ^ 2 +
            ((1 - μ) * c_β ^ 2 / β_min ^ 2) * ‖ySeq q x - zL (q + 1) x‖ ^ 2 +
            (2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) *
              (1 / ((j : ℝ) + 1)) := by
        have hstep_raw : (j : ℝ) * (‖ySeq (j + 1) x - ySeq j x‖ ^ 2 -
            ‖ySeq j x - ySeq (j - 1) x‖ ^ 2) ≤
            μ * ‖ySeq (j - 1) x - zU j x‖ ^ 2 +
              ((1 - μ) * c_β ^ 2 / β_min ^ 2) * ‖ySeq (j - 1) x - zL j x‖ ^ 2 +
              (2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) *
                (1 / ((j : ℝ) + 1)) := by linarith
        have hd1 : ‖ySeq (j + 1) x - ySeq j x‖ ^ 2 = d (q + 1) := by dsimp [d]; rw [h_q1]
        have hd0 : ‖ySeq j x - ySeq (j - 1) x‖ ^ 2 = d q := by dsimp [d]; rw [h_q1, h_idx]
        have hzU_eq : ‖ySeq (j - 1) x - zU j x‖ ^ 2 = ‖ySeq q x - zU (q + 1) x‖ ^ 2 := by
          rw [h_idx, h_q1]
        have hzL_eq : ‖ySeq (j - 1) x - zL j x‖ ^ 2 = ‖ySeq q x - zL (q + 1) x‖ ^ 2 := by
          rw [h_idx, h_q1]
        rw [hd1, hd0, hzU_eq, hzL_eq] at hstep_raw
        exact hstep_raw
      rw [h_top, Finset.sum_range_succ _ j, Finset.sum_range_succ _ q,
        Finset.sum_range_succ _ q, Finset.sum_Ico_succ_top hj_ge1]
      have hlhs_alg :
          (((j + 1 : ℕ) : ℝ)) * d (q + 1) - ((∑ k ∈ Finset.range j, d k) + d j) =
            ((j : ℝ) * d q - (∑ k ∈ Finset.range j, d k)) + (j : ℝ) * (d (q + 1) - d q) := by
        rw [← h_q1]; push_cast; ring
      rw [hlhs_alg]
      dsimp only [j] at ih hstep_dj ⊢
      linarith
  have htele_d :
      (N : ℝ) * d (N - 1) - (∑ k ∈ Finset.range N, d k) ≤
        μ * (∑ k ∈ Finset.range N, ‖ySeq k x - zU (k + 1) x‖ ^ 2) +
          ((1 - μ) * c_β ^ 2 / β_min ^ 2) *
            (∑ k ∈ Finset.range N, ‖ySeq k x - zL (k + 1) x‖ ^ 2) +
          (2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) *
            (1 + Real.log (N : ℝ)) := by
    have hq := htele_q (N - 1)
    rw [show 1 + (N - 1) = N by omega] at hq
    have hsub_U := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : N - 1 ≤ N))
      (fun k _ _ ↦ sq_nonneg ‖ySeq k x - zU (k + 1) x‖)
    have hsub_L := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : N - 1 ≤ N))
      (fun k _ _ ↦ sq_nonneg ‖ySeq k x - zL (k + 1) x‖)
    have hlog_le : (∑ j ∈ Finset.Ico 1 N, (1 / ((j : ℝ) + 1))) ≤ 1 + Real.log (N : ℝ) := by
      linarith [sum_Ico_one_div_add_one_le_log hN]
    have h1 := mul_le_mul_of_nonneg_left hsub_U hμ0
    have h2 := mul_le_mul_of_nonneg_left hsub_L
      (by positivity : 0 ≤ (1 - μ) * c_β ^ 2 / β_min ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hlog_le
      (by positivity : 0 ≤ 2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f)
    linarith
  let comb : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ (1 - μ) • zL (k + 1) x + μ • zU (k + 1) x
  have hd_bound : ∀ k : ℕ, d k ≤
      2 * (1 - μ) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 +
        2 * μ * ‖ySeq k x - zU (k + 1) x‖ ^ 2 + 2 * ‖comb k - ySeq (k + 1) x‖ ^ 2 := by
    intro k
    dsimp only [d]; rw [norm_sub_rev (ySeq (k + 1) x) (ySeq k x)]
    set u := (1 - μ) • (ySeq k x - zL (k + 1) x) + μ • (ySeq k x - zU (k + 1) x)
    set v := comb k - ySeq (k + 1) x
    have hdecomp : ySeq k x - ySeq (k + 1) x = u + v := by
      ext i; simp only [u, v, comb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    have hpar : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]
    have hu_le :=
      norm_convex_comb_sq_le hμ0 hμ.2.le (ySeq k x - zL (k + 1) x) (ySeq k x - zU (k + 1) x)
    linarith
  have hsum_d : (∑ k ∈ Finset.range N, d k) ≤
      2 * (1 - μ) * (∑ k ∈ Finset.range N, ‖ySeq k x - zL (k + 1) x‖ ^ 2) +
        2 * μ * (∑ k ∈ Finset.range N, ‖ySeq k x - zU (k + 1) x‖ ^ 2) +
        2 * (∑ k ∈ Finset.range N, ‖comb k - ySeq (k + 1) x‖ ^ 2) := by
    have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hd_bound k
    simpa only [Finset.sum_add_distrib, Finset.mul_sum] using hs
  set SL := ∑ k ∈ Finset.range N, ‖ySeq k x - zL (k + 1) x‖ ^ 2
  set SU := ∑ k ∈ Finset.range N, ‖ySeq k x - zU (k + 1) x‖ ^ 2
  set SC := ∑ k ∈ Finset.range N, ‖comb k - ySeq (k + 1) x‖ ^ 2
  have hSL0 : 0 ≤ SL := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSU0 : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSC0 : 0 ≤ SC := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set γ := min (min (1 - s_l * L_f) (1 - s_u * L_F)) 1
  have hγ_pos : 0 < γ := lt_min (lt_min (sub_pos.mpr hs_lL) (sub_pos.mpr hs_uL)) one_pos
  have hγ_le_l : γ ≤ 1 - s_l * L_f := (min_le_left _ _).trans (min_le_left _ _)
  have hγ_le_u : γ ≤ 1 - s_u * L_F := (min_le_left _ _).trans (min_le_right _ _)
  have hγ_le_1 : γ ≤ 1 := min_le_right _ _
  have h1log_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN); linarith
  have hres :
      (1 - μ) * (1 - s_l * L_f) * SL + μ * (1 - s_u * L_F) * SU + SC ≤
        D ^ 2 + 2 * s_u * (φx - M₀) * (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) :=
    bda_sum_residuals_le hYcl hYconv hy₀ hFconv hFsmooth hFbdd hfconv hfsmooth
      hD hα hβ_min hβ_mem hs_u hs_l hμ hyBar N
  have hφ_ge : 0 ≤ φx - M₀ := by
    have hF_yBar := eq_optimisticVal_of_mem_simpleBilevelSolSet hyBar
    dsimp [φx]; rw [← hF_yBar]; exact sub_nonneg.mpr (hFbdd yBar)
  have hres_log :
      (1 - μ) * (1 - s_l * L_f) * SL + μ * (1 - s_u * L_F) * SU + SC ≤
        (D ^ 2 + 2 * s_u * (φx - M₀)) * (1 + Real.log (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (sum_range_one_div_add_one_le hN)
      (by positivity : 0 ≤ 2 * s_u * (φx - M₀))
    have h2 : D ^ 2 ≤ D ^ 2 * (1 + Real.log (N : ℝ)) :=
      le_mul_of_one_le_right (sq_nonneg D) h1log_ge1
    linarith
  have hNd_le :
      (N : ℝ) * d (N - 1) ≤
        ((2 + c_β ^ 2 / β_min ^ 2) * (1 - μ)) * SL + (3 * μ) * SU + 2 * SC +
          (2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) *
            (1 + Real.log (N : ℝ)) := by
    have hmL : 2 * (1 - μ) * SL + ((1 - μ) * c_β ^ 2 / β_min ^ 2) * SL =
        ((2 + c_β ^ 2 / β_min ^ 2) * (1 - μ)) * SL := by ring
    have hmU : 2 * μ * SU + μ * SU = (3 * μ) * SU := by ring
    linarith
  have hγ_Nd :
      γ * ((N : ℝ) * d (N - 1)) ≤
        (bdaC0 β_min c_β * (D ^ 2 + 2 * s_u * (φx - M₀)) +
          2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) *
          (1 + Real.log (N : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hNd_le hγ_pos.le
    have hc0_l : 2 + c_β ^ 2 / β_min ^ 2 ≤ bdaC0 β_min c_β := by
      rw [bdaC0_def]; exact le_max_left _ _
    have hc0_3 : 3 ≤ bdaC0 β_min c_β := bdaC0_ge_three β_min c_β
    have hc0_pos : 0 ≤ bdaC0 β_min c_β := by linarith
    have htL : γ * (((2 + c_β ^ 2 / β_min ^ 2) * (1 - μ)) * SL) ≤
        bdaC0 β_min c_β * ((1 - μ) * (1 - s_l * L_f) * SL) := by
      have h1 := mul_le_mul hγ_le_l hc0_l (by positivity) (sub_nonneg.mpr hs_lL.le)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg h1μ hSL0)
      linarith
    have htU : γ * ((3 * μ) * SU) ≤ bdaC0 β_min c_β * (μ * (1 - s_u * L_F) * SU) := by
      have h1 := mul_le_mul hγ_le_u hc0_3 (by norm_num) (sub_nonneg.mpr hs_uL.le)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hμ0 hSU0)
      linarith
    have htC : γ * (2 * SC) ≤ bdaC0 β_min c_β * SC := by
      have h1 : γ * 2 ≤ bdaC0 β_min c_β := by linarith
      have hrew : γ * (2 * SC) = (γ * 2) * SC := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right h1 hSC0
    have htConst := mul_le_of_le_one_left
      (by positivity : 0 ≤ (2 * μ * s_u * D * M_F + 2 * (1 - μ) * s_l * c_β * D * M_f) *
        (1 + Real.log (N : ℝ))) hγ_le_1
    have hres_c0 := mul_le_mul_of_nonneg_left hres_log hc0_pos
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd_N : d (N - 1) = ‖ySeq N x - ySeq (N - 1) x‖ ^ 2 := by
    dsimp [d]; rw [Nat.sub_add_cancel hN]
  rw [← hd_N, bdaC1_def, div_mul_eq_mul_div, div_div, le_div_iff₀ (mul_pos hγ_pos hN_pos)]
  linarith

/-- Explicit lower-level step-residual and objective suboptimality bounds for the inner BDA
sequence (`2 ≤ k`) under `α_j = 1 / (j + 1)` and `|β_j - β_{j-1}| ≤ c_β / (j + 1)^2`. -/
theorem simple_bilevel_complexity {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y) {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x))) (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hD : ∀ y y', y ∈ Y → y' ∈ Y → ‖y - y'‖ ≤ D)
    (hMF : ∀ y ∈ Y, ‖gradient (F x) y‖ ≤ M_F) (hMf : ∀ y ∈ Y, ‖gradient (f x) y‖ ≤ M_f)
    (hα : ∀ j, α j = 1 / ((j : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ j, β j ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ j ≥ 1, |β j - β (j - 1)| ≤ c_β / ((j : ℝ) + 1) ^ 2)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1) (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1) (hSol : (simpleBilevelSolSet Y F f x).Nonempty)
    {k : ℕ} (hk : 2 ≤ k) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    let zL := bdaZLower f s_l β ySeq
    let φx := optimisticVal Y F f x
    let C₂ := bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx
    let C₃ := bdaC3 μ s_u s_l L_f M₀ D φx
    ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤
      ((2 * C₂ + C₃) / β_min ^ 2) * ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) ∧
    f x (ySeq k x) - lowerOptVal f x ≤
      (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂ + C₃) *
        Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) ∧
    f x (zL (k + 1) x) - lowerOptVal f x ≤
      (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂ + C₃) *
        Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) := by
  intro ySeq zL φx C₂ C₃
  have ⟨yBar, hyBar⟩ := hSol
  obtain ⟨hyBarY, hyBarS, _⟩ := mem_simpleBilevelSolSet_iff.mp hyBar
  have hgrad_yBar : gradient (f x) yBar = 0 :=
    (mem_lowerSolSet_iff_gradient_eq_zero hfconv
      (hfsmooth.hasFDerivAt yBar).differentiableAt).mp hyBarS
  have hf_yBar : f x yBar = lowerOptVal f x := eq_lowerOptVal_of_mem_lowerSolSet hyBarS
  have hF_yBar : F x yBar = φx := eq_optimisticVal_of_mem_simpleBilevelSolSet hyBar
  have hφ_ge : M₀ ≤ φx := by rw [← hF_yBar]; exact hFbdd yBar
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD y₀ y₀ hy₀ hy₀)
  have hMF0 : 0 ≤ M_F := (norm_nonneg _).trans (hMF y₀ hy₀)
  have hMf0 : 0 ≤ M_f := (norm_nonneg _).trans (hMf y₀ hy₀)
  have hc_β0 : 0 ≤ c_β := nonneg_of_beta_diff hβ_diff
  have hLf0 : 0 ≤ L_f := hfsmooth.nonneg
  have hβ_min_le1 : β_min ≤ 1 := (hβ_mem 0).1.trans (hβ_mem 0).2
  set C₁ := bdaC1 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx
  have hC₁_nonneg : 0 ≤ C₁ := bdaC1_nonneg hμ hs_u hs_uL hs_l hs_lL hc_β0 hD0 hMF0 hMf0 hφ_ge
  have hC₂_nonneg : 0 ≤ C₂ := by dsimp only [C₂]; rw [bdaC2_def]; positivity
  have hC₃_ge_D2 : D ^ 2 ≤ C₃ := by
    dsimp only [C₃]; rw [bdaC3_def]
    have hden_pos : 0 < (1 - μ) * (1 - s_l * L_f) :=
      mul_pos (sub_pos.mpr hμ.2) (sub_pos.mpr hs_lL)
    have hden_le1 : (1 - μ) * (1 - s_l * L_f) ≤ 1 := by
      have h1 : 1 - μ ≤ 1 := by linarith [hμ.1]
      have h2 : 1 - s_l * L_f ≤ 1 := by nlinarith [hs_l.le, hLf0]
      nlinarith [sub_pos.mpr hμ.2, sub_pos.mpr hs_lL]
    rw [le_div_iff₀ hden_pos]
    have hφ0 : 0 ≤ 2 * s_u * (φx - M₀) := mul_nonneg (by positivity) (sub_nonneg.mpr hφ_ge)
    linarith [mul_le_mul_of_nonneg_left hden_le1 (sq_nonneg D)]
  have hC₃_nonneg : 0 ≤ C₃ := (sq_nonneg D).trans hC₃_ge_D2
  have hgrad_f_le : ∀ j : ℕ, ‖gradient (f x) (ySeq j x)‖ ≤ L_f * D := by
    intro j
    have hyj : ySeq j x ∈ Y := bdaIter_mem hYcl hYconv F f μ s_u s_l α β hy₀ j x
    calc ‖gradient (f x) (ySeq j x)‖
        = ‖gradient (f x) (ySeq j x) - gradient (f x) yBar‖ := by rw [hgrad_yBar, sub_zero]
      _ ≤ L_f * ‖ySeq j x - yBar‖ := hfsmooth.lipschitz _ _
      _ ≤ L_f * D := mul_le_mul_of_nonneg_left (hD _ _ hyj hyBarY) hLf0
  have hres_eq : ∀ j : ℕ, ‖ySeq j x - zL (j + 1) x‖ =
      (s_l * β j) * ‖gradient (f x) (ySeq j x)‖ := by
    intro j
    have hβj_pos : 0 ≤ s_l * β j :=
      mul_nonneg hs_l.le (lt_of_lt_of_le hβ_min (hβ_mem j).1).le
    dsimp only [zL]
    rw [bdaZLower_succ, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hβj_pos]
  have hbound1 :
      ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤
        ((2 * C₂ + C₃) / β_min ^ 2) *
          ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) := by
    by_cases hk256 : k ≤ 256
    · have hres_le_D : ‖ySeq k x - zL (k + 1) x‖ ≤ D := by
        have hβk_pos : 0 ≤ s_l * β k :=
          mul_nonneg hs_l.le (lt_of_lt_of_le hβ_min (hβ_mem k).1).le
        rw [hres_eq k]
        have hslβ_le1 : s_l * β k * L_f ≤ 1 := by
          calc s_l * β k * L_f = β k * (s_l * L_f) := by ring
            _ ≤ 1 * (s_l * L_f) :=
                mul_le_mul_of_nonneg_right (hβ_mem k).2 (mul_nonneg hs_l.le hLf0)
            _ ≤ 1 := by linarith
        calc (s_l * β k) * ‖gradient (f x) (ySeq k x)‖
            ≤ (s_l * β k) * (L_f * D) := mul_le_mul_of_nonneg_left (hgrad_f_le k) hβk_pos
          _ = (s_l * β k * L_f) * D := by ring
          _ ≤ 1 * D := mul_le_mul_of_nonneg_right hslβ_le1 hD0
          _ = D := one_mul D
      have hsq_D : ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤ (2 * C₂ + C₃) / β_min ^ 2 := by
        have hd2 := pow_le_pow_left₀ (norm_nonneg _) hres_le_D 2
        have hβ2_le1 : β_min ^ 2 ≤ 1 := by nlinarith
        have hnum_le_div : 2 * C₂ + C₃ ≤ (2 * C₂ + C₃) / β_min ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          linarith [mul_le_mul_of_nonneg_left hβ2_le1 (by linarith : 0 ≤ 2 * C₂ + C₃)]
        linarith
      have hrat_ge1 : 1 ≤ (1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        rw [one_le_div (Real.rpow_pos_of_pos hk_pos _)]
        exact rpow_quarter_le_one_add_log_of_le_256 hk hk256
      calc ‖ySeq k x - zL (k + 1) x‖ ^ 2
          ≤ ((2 * C₂ + C₃) / β_min ^ 2) * 1 := by rw [mul_one]; exact hsq_D
        _ ≤ ((2 * C₂ + C₃) / β_min ^ 2) *
              ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hrat_ge1 (by positivity)
    · have hk257 : 257 ≤ k := by omega
      set m_w := ⌈(k : ℝ) ^ ((1 : ℝ) / 4)⌉₊
      set n₀ := k + 1 - m_w
      have hwin := window_ratio_le_two_thirds hk257
      have hm_ge5 : 5 ≤ m_w := hwin.1
      have hm_le_k1 : m_w ≤ k - 1 := hwin.2.1
      have hwin_ratio : ((m_w : ℝ) * ((m_w : ℝ) - 1)) / (2 * Real.sqrt (n₀ : ℝ)) ≤ 2 / 3 :=
        hwin.2.2
      let v : ℕ → ℝ := fun j ↦ s_l * ‖gradient (f x) (ySeq j x)‖
      have hv_nonneg : ∀ j, 0 ≤ v j := fun _ ↦ by dsimp [v]; positivity
      have hv_eq : ∀ j, ‖ySeq j x - zL (j + 1) x‖ = β j * v j := by
        intro j; rw [hres_eq j]; dsimp [v]; ring
      have hv_step : ∀ j ≥ 1,
          v j ^ 2 - v (j - 1) ^ 2 ≤
            3 * s_l ^ 2 * L_f ^ 2 * D * ‖ySeq j x - ySeq (j - 1) x‖ := by
        intro j _
        have hyj : ySeq j x ∈ Y := bdaIter_mem hYcl hYconv F f μ s_u s_l α β hy₀ j x
        have hyj1 : ySeq (j - 1) x ∈ Y := bdaIter_mem hYcl hYconv F f μ s_u s_l α β hy₀ (j - 1) x
        set δg := ‖gradient (f x) (ySeq j x) - gradient (f x) (ySeq (j - 1) x)‖
        have hδg : δg ≤ L_f * ‖ySeq j x - ySeq (j - 1) x‖ := hfsmooth.lipschitz _ _
        have htri_g : ‖gradient (f x) (ySeq j x)‖ ≤ ‖gradient (f x) (ySeq (j - 1) x)‖ + δg := by
          simpa only [add_sub_cancel] using
            norm_add_le (gradient (f x) (ySeq (j - 1) x))
              (gradient (f x) (ySeq j x) - gradient (f x) (ySeq (j - 1) x))
        have hv_le : v j ≤ v (j - 1) + s_l * δg := by
          dsimp [v]; linarith [mul_le_mul_of_nonneg_left htri_g hs_l.le]
        have hv_sq := pow_le_pow_left₀ (hv_nonneg j) hv_le 2
        have hv_prev_le : v (j - 1) ≤ s_l * L_f * D := by
          dsimp [v]; linarith [mul_le_mul_of_nonneg_left (hgrad_f_le (j - 1)) hs_l.le]
        have hδy_D : ‖ySeq j x - ySeq (j - 1) x‖ ≤ D := hD _ _ hyj hyj1
        have h1 : 2 * v (j - 1) * (s_l * δg) ≤
            2 * (s_l * L_f * D) * (s_l * (L_f * ‖ySeq j x - ySeq (j - 1) x‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_prev_le (by norm_num))
            (mul_le_mul_of_nonneg_left hδg hs_l.le) (by positivity) (by positivity)
        have h2 : (s_l * δg) ^ 2 ≤ s_l ^ 2 * L_f ^ 2 * D * ‖ySeq j x - ySeq (j - 1) x‖ := by
          have ha := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hδg hs_l.le) 2
          have hb := mul_le_mul_of_nonneg_left hδy_D
            (by positivity : 0 ≤ s_l ^ 2 * L_f ^ 2 * ‖ySeq j x - ySeq (j - 1) x‖)
          linarith
        linarith
      have hv_raw : ∀ q r : ℕ, 1 ≤ q →
          v (q + r) ^ 2 ≤ v q ^ 2 +
            (3 * s_l ^ 2 * L_f ^ 2 * D) *
              (∑ j ∈ Finset.Ico (q + 1) (q + r + 1), ‖ySeq j x - ySeq (j - 1) x‖) := by
        intro q r _
        induction r with
        | zero => simp
        | succ r ih =>
          have hle_qr : q + 1 ≤ q + r + 1 := by omega
          rw [show q + (r + 1) + 1 = (q + r + 1) + 1 by omega, Finset.sum_Ico_succ_top hle_qr]
          have hst := hv_step (q + r + 1) (by omega)
          have htop_eq : q + (r + 1) = q + r + 1 := by omega
          rw [htop_eq]
          rw [show q + r + 1 - 1 = q + r by omega] at hst ⊢
          linarith
      have hv_tele : ∀ q : ℕ, 1 ≤ q → q ≤ k →
          β_min ^ 2 * ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤
            ‖ySeq q x - zL (q + 1) x‖ ^ 2 +
              (3 * s_l ^ 2 * L_f ^ 2 * D) *
                (∑ j ∈ Finset.Ico (q + 1) (k + 1), ‖ySeq j x - ySeq (j - 1) x‖) := by
        intro q hq1 hqk
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hqk
        have hraw := hv_raw q r hq1
        rw [← hr] at hraw
        have hvk_ge : ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤ v k ^ 2 := by
          rw [hv_eq k]
          have hle : β k * v k ≤ 1 * v k := mul_le_mul_of_nonneg_right (hβ_mem k).2 (hv_nonneg k)
          rw [one_mul] at hle
          exact pow_le_pow_left₀ (by rw [← hv_eq k]; exact norm_nonneg _) hle 2
        have hvq_le : β_min ^ 2 * v q ^ 2 ≤ ‖ySeq q x - zL (q + 1) x‖ ^ 2 := by
          rw [hv_eq q, ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hβ_min.le (hv_nonneg q))
            (mul_le_mul_of_nonneg_right (hβ_mem q).1 (hv_nonneg q)) 2
        have hβ2_le1 : β_min ^ 2 ≤ 1 := by nlinarith
        have hmul_raw := mul_le_mul_of_nonneg_left (hvk_ge.trans hraw) (sq_nonneg β_min)
        have hsum_nonneg : 0 ≤ (3 * s_l ^ 2 * L_f ^ 2 * D) *
            (∑ j ∈ Finset.Ico (q + 1) (k + 1), ‖ySeq j x - ySeq (j - 1) x‖) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        linarith [mul_le_of_le_one_left hsum_nonneg hβ2_le1]
      set B := Real.sqrt C₁ * Real.sqrt ((1 + Real.log (n₀ : ℝ)) / (n₀ : ℝ))
      have hstep_le_B : ∀ j : ℕ, n₀ ≤ j → ‖ySeq j x - ySeq (j - 1) x‖ ≤ B := by
        intro j hj
        have hj1 : 1 ≤ j := by omega
        have hstep_j : ‖ySeq j x - ySeq (j - 1) x‖ ^ 2 ≤
            C₁ * (1 + Real.log (j : ℝ)) / (j : ℝ) :=
          bda_iter_step_sq_le_bdaC1 hYcl hYconv hy₀ hFconv hFsmooth hFbdd
            hfconv hfsmooth hD hMF hMf hα hβ_min hβ_mem hβ_diff hs_u hs_uL hs_l hs_lL
            hμ ⟨yBar, hyBar⟩ hj1
        have hn0_ge1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₀)
        have hn0_le_j : (n₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hanti := one_add_log_div_antitone hn0_ge1 hn0_le_j
        have hj_le : ‖ySeq j x - ySeq (j - 1) x‖ ^ 2 ≤
            C₁ * ((1 + Real.log (n₀ : ℝ)) / (n₀ : ℝ)) := by
          rw [mul_div_assoc] at hstep_j
          exact hstep_j.trans (mul_le_mul_of_nonneg_left hanti hC₁_nonneg)
        have hsq_rt := Real.sqrt_le_sqrt hj_le
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC₁_nonneg] at hsq_rt
      have hn0_add_m : n₀ + m_w = k + 1 := Nat.sub_add_cancel (by omega : m_w ≤ k + 1)
      have hdouble_sum :
          (∑ q ∈ Finset.Ico n₀ (k + 1),
            ∑ j ∈ Finset.Ico (q + 1) (k + 1), ‖ySeq j x - ySeq (j - 1) x‖) ≤
            ((m_w : ℝ) * ((m_w : ℝ) - 1) / 2) * B := by
        have hinner : ∀ q ∈ Finset.Ico n₀ (k + 1),
            (∑ j ∈ Finset.Ico (q + 1) (k + 1), ‖ySeq j x - ySeq (j - 1) x‖) ≤
              (((k - q : ℕ) : ℝ)) * B := by
          intro q hq
          have hq_mem := Finset.mem_Ico.mp hq
          have hle := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico (q + 1) (k + 1)) ↦
            hstep_le_B j (by have := (Finset.mem_Ico.mp hj).1; omega)
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show k + 1 - (q + 1) = k - q by omega]
            at hle
          exact hle
        have houter := Finset.sum_le_sum hinner
        rw [← Finset.sum_mul] at houter
        have hsum_eq : (∑ q ∈ Finset.Ico n₀ (k + 1), (((k - q : ℕ) : ℝ))) =
            (m_w : ℝ) * ((m_w : ℝ) - 1) / 2 := by
          have hk_eq : k = n₀ + m_w - 1 := by omega
          rw [← hn0_add_m]
          conv_lhs => arg 2; ext q; rw [hk_eq]
          exact sum_Ico_sub_eq_choose m_w n₀
        rwa [hsum_eq] at houter
      have hsum_window := Finset.sum_le_sum fun q (hq : q ∈ Finset.Ico n₀ (k + 1)) ↦
        hv_tele q (by have := (Finset.mem_Ico.mp hq).1; omega)
          (by have := (Finset.mem_Ico.mp hq).2; omega)
      rw [Finset.sum_const, Nat.card_Ico, show k + 1 - n₀ = m_w by omega,
        nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_window
      have hfirst_sum :
          (∑ q ∈ Finset.Ico n₀ (k + 1), ‖ySeq q x - zL (q + 1) x‖ ^ 2) ≤
            C₃ * (1 + Real.log (k : ℝ)) := by
        have hsub : (∑ q ∈ Finset.Ico n₀ (k + 1), ‖ySeq q x - zL (q + 1) x‖ ^ 2) ≤
            ∑ q ∈ Finset.range (k + 1), ‖ySeq q x - zL (q + 1) x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun q hq ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hq).2)
            (fun _ _ _ ↦ sq_nonneg _)
        have hres_k1 := bda_sum_residuals_le hYcl hYconv hy₀ hFconv hFsmooth hFbdd
          hfconv hfsmooth hD hα hβ_min hβ_mem hs_u hs_l hμ hyBar (k + 1)
        dsimp only at hres_k1
        have hharm_k1 := sum_range_succ_one_div_add_one_le (by omega : 9 ≤ k)
        have h1log_ge1 : 1 ≤ 1 + Real.log (k : ℝ) := by
          have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
          linarith
        have hD_log : D ^ 2 ≤ D ^ 2 * (1 + Real.log (k : ℝ)) :=
          le_mul_of_one_le_right (sq_nonneg D) h1log_ge1
        have hφ_log := mul_le_mul_of_nonneg_left hharm_k1
          (mul_nonneg (by positivity : 0 ≤ 2 * s_u) (sub_nonneg.mpr hφ_ge))
        have hnonneg_U : 0 ≤ μ * (1 - s_u * L_F) *
            (∑ q ∈ Finset.range (k + 1), ‖ySeq q x - bdaZUpper F s_u α ySeq (q + 1) x‖ ^ 2) +
            (∑ q ∈ Finset.range (k + 1),
              ‖((1 - μ) • zL (q + 1) x + μ • bdaZUpper F s_u α ySeq (q + 1) x) -
                ySeq (q + 1) x‖ ^ 2) :=
          add_nonneg (mul_nonneg (mul_nonneg hμ.1.le (sub_nonneg.mpr hs_uL.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hden_pos : 0 < (1 - μ) * (1 - s_l * L_f) :=
          mul_pos (sub_pos.mpr hμ.2) (sub_pos.mpr hs_lL)
        have hsub_mul := mul_le_mul_of_nonneg_left hsub hden_pos.le
        dsimp only [C₃]; rw [bdaC3_def, div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
      have hsecond_sum :
          (3 * s_l ^ 2 * L_f ^ 2 * D) *
            (∑ q ∈ Finset.Ico n₀ (k + 1),
              ∑ j ∈ Finset.Ico (q + 1) (k + 1), ‖ySeq j x - ySeq (j - 1) x‖) ≤
          2 * C₂ * (1 + Real.log (k : ℝ)) := by
        have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (by omega : 0 < n₀)
        have h1log_n0_ge1 : 1 ≤ 1 + Real.log (n₀ : ℝ) := by
          have : 0 ≤ Real.log (n₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₀))
          linarith
        have hB_eq : B = Real.sqrt C₁ * Real.sqrt (1 + Real.log (n₀ : ℝ)) /
            Real.sqrt (n₀ : ℝ) := by
          dsimp [B]; rw [Real.sqrt_div (by linarith), mul_div_assoc]
        have hsqrt_le_log : Real.sqrt (1 + Real.log (n₀ : ℝ)) ≤ 1 + Real.log (k : ℝ) := by
          have h1 : Real.sqrt (1 + Real.log (n₀ : ℝ)) ≤ 1 + Real.log (n₀ : ℝ) := by
            have hsq : (Real.sqrt (1 + Real.log (n₀ : ℝ))) ^ 2 ≤ (1 + Real.log (n₀ : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by linarith)]; nlinarith
            exact nonneg_le_nonneg_of_sq_le_sq (by linarith) (by simpa [sq] using hsq)
          have hn0_le_k : (n₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n₀ ≤ k)
          have h2 : Real.log (n₀ : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hn0_pos hn0_le_k
          linarith
        have hmB : ((m_w : ℝ) * ((m_w : ℝ) - 1) / 2) * B ≤
            (2 / 3) * Real.sqrt C₁ * (1 + Real.log (k : ℝ)) := by
          rw [hB_eq]
          have hrew : ((m_w : ℝ) * ((m_w : ℝ) - 1) / 2) *
              (Real.sqrt C₁ * Real.sqrt (1 + Real.log (n₀ : ℝ)) / Real.sqrt (n₀ : ℝ)) =
              (((m_w : ℝ) * ((m_w : ℝ) - 1)) / (2 * Real.sqrt (n₀ : ℝ))) *
                Real.sqrt C₁ * Real.sqrt (1 + Real.log (n₀ : ℝ)) := by
            field_simp [(Real.sqrt_pos.mpr hn0_pos).ne']
          rw [hrew]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hwin_ratio (Real.sqrt_nonneg C₁))
            hsqrt_le_log (Real.sqrt_nonneg _) (by positivity)
        have hstep1 := mul_le_mul_of_nonneg_left (hdouble_sum.trans hmB)
          (by positivity : 0 ≤ 3 * s_l ^ 2 * L_f ^ 2 * D)
        have hc2_ge : s_l ^ 2 * L_f ^ 2 * D * Real.sqrt C₁ ≤ C₂ := by
          dsimp only [C₂, C₁]; rw [bdaC2_def]
          have : 0 ≤ (4 * D * L_f / β_min) * Real.sqrt C₁ := by positivity
          linarith
        have hlogk0 : 0 ≤ 1 + Real.log (k : ℝ) :=
          (Real.sqrt_nonneg (1 + Real.log (n₀ : ℝ))).trans hsqrt_le_log
        have hstep2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc2_ge (by norm_num : (0 : ℝ) ≤ 2)) hlogk0
        linarith
      have hm_comb :
          (m_w : ℝ) * (β_min ^ 2 * ‖ySeq k x - zL (k + 1) x‖ ^ 2) ≤
            (2 * C₂ + C₃) * (1 + Real.log (k : ℝ)) := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hrpow_pos : 0 < (k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hk_pos _
      have hrpow_le_m : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ (m_w : ℝ) := Nat.le_ceil _
      have hrpow_comb :
          ((k : ℝ) ^ ((1 : ℝ) / 4) * β_min ^ 2) * ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤
            (2 * C₂ + C₃) * (1 + Real.log (k : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_right hrpow_le_m
          (mul_nonneg (sq_nonneg β_min) (sq_nonneg ‖ySeq k x - zL (k + 1) x‖))]
      have hdiv := (le_div_iff₀ (mul_pos hrpow_pos (sq_pos_of_pos hβ_min))).mpr
        (by linarith : ‖ySeq k x - zL (k + 1) x‖ ^ 2 *
          ((k : ℝ) ^ ((1 : ℝ) / 4) * β_min ^ 2) ≤ (2 * C₂ + C₃) * (1 + Real.log (k : ℝ)))
      have halg : ((2 * C₂ + C₃) * (1 + Real.log (k : ℝ))) /
          ((k : ℝ) ^ ((1 : ℝ) / 4) * β_min ^ 2) =
          ((2 * C₂ + C₃) / β_min ^ 2) *
            ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) := by
        field_simp [hrpow_pos.ne', hβ_min.ne']
      rwa [halg] at hdiv
  have hbound2 :
      f x (ySeq k x) - lowerOptVal f x ≤
        (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂ + C₃) *
          Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hyk : ySeq k x ∈ Y := bdaIter_mem hYcl hYconv F f μ s_u s_l α β hy₀ k x
    have hconv_yk := ConvexOn.add_inner_le_of_hasFDerivAt hfconv
      (hfsmooth.hasFDerivAt (ySeq k x)) yBar
    have h_flip : ⟪gradient (f x) (ySeq k x), yBar - ySeq k x⟫_ℝ =
        -⟪gradient (f x) (ySeq k x), ySeq k x - yBar⟫_ℝ := by
      rw [← neg_sub (ySeq k x) yBar, inner_neg_right]
    rw [h_flip, hf_yBar] at hconv_yk
    have hcs : ⟪gradient (f x) (ySeq k x), ySeq k x - yBar⟫_ℝ ≤
        ‖gradient (f x) (ySeq k x)‖ * D :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hD _ _ hyk hyBarY) (norm_nonneg _))
    have hβk_ge : β_min ≤ β k := (hβ_mem k).1
    have hgrad_res : ‖gradient (f x) (ySeq k x)‖ ≤
        ‖ySeq k x - zL (k + 1) x‖ / (s_l * β_min) := by
      rw [le_div_iff₀ (mul_pos hs_l hβ_min), hres_eq k, mul_comm _ (s_l * β_min)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβk_ge hs_l.le) (norm_nonneg _)
    have hsqrt1 := Real.sqrt_le_sqrt hbound1
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_sq hβ_min.le] at hsqrt1
    calc f x (ySeq k x) - lowerOptVal f x
        ≤ ‖gradient (f x) (ySeq k x)‖ * D := by linarith
      _ ≤ (‖ySeq k x - zL (k + 1) x‖ / (s_l * β_min)) * D :=
          mul_le_mul_of_nonneg_right hgrad_res hD0
      _ = (D / (s_l * β_min)) * ‖ySeq k x - zL (k + 1) x‖ := by ring
      _ ≤ (D / (s_l * β_min)) *
            ((Real.sqrt (2 * C₂ + C₃) / β_min) *
              Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hsqrt1 (by positivity)
      _ = (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂ + C₃) *
            Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) := by
          field_simp [hs_l.ne', hβ_min.ne']
  have hbound3 :
      f x (zL (k + 1) x) - lowerOptVal f x ≤
        (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂ + C₃) *
          Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hdesc := hfsmooth.apply_le_add_inner_add_div_norm_sq (ySeq k x) (zL (k + 1) x)
    set γ := s_l * β k
    have hγ_pos : 0 < γ := mul_pos hs_l (lt_of_lt_of_le hβ_min (hβ_mem k).1)
    have hsub : zL (k + 1) x - ySeq k x = (-γ) • gradient (f x) (ySeq k x) := by
      dsimp only [zL, γ]; rw [bdaZLower_succ, sub_sub_cancel_left, ← neg_smul]
    rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hdesc
    have hγL : γ * L_f ≤ 2 := by
      have : γ * L_f ≤ s_l * L_f := by
        calc γ * L_f = β k * (s_l * L_f) := by dsimp [γ]; ring
          _ ≤ 1 * (s_l * L_f) :=
              mul_le_mul_of_nonneg_right (hβ_mem k).2 (mul_nonneg hs_l.le hLf0)
          _ = s_l * L_f := one_mul _
      linarith
    have hnonpos : (-γ) * ‖gradient (f x) (ySeq k x)‖ ^ 2 +
        L_f / 2 * (γ ^ 2 * ‖gradient (f x) (ySeq k x)‖ ^ 2) ≤ 0 := by
      have hrew : (-γ) * ‖gradient (f x) (ySeq k x)‖ ^ 2 +
          L_f / 2 * (γ ^ 2 * ‖gradient (f x) (ySeq k x)‖ ^ 2) =
          -(γ * (1 - (γ * L_f) / 2) * ‖gradient (f x) (ySeq k x)‖ ^ 2) := by ring
      rw [hrew]
      have : 0 ≤ γ * (1 - (γ * L_f) / 2) * ‖gradient (f x) (ySeq k x)‖ ^ 2 :=
        mul_nonneg (mul_nonneg hγ_pos.le (by linarith)) (sq_nonneg _)
      linarith
    linarith
  exact ⟨hbound1, hbound2, hbound3⟩

/-- Specialization of `simple_bilevel_complexity` to a compact convex set `Y` with diameter
`D := Metric.diam Y`. -/
theorem simple_bilevel_complexity_diam {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsCompact Y) (hYconv : Convex ℝ Y)
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {μ s_u s_l L_F L_f M₀ β_min c_β M_F M_f : ℝ} {α β : ℕ → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ Y) {x : EuclideanSpace ℝ (Fin n)}
    (hFconv : ConvexOn ℝ Set.univ (F x))
    (hFsmooth : TauCeti.HasLipschitzGrad L_F (F x) (gradient (F x))) (hFbdd : ∀ y, M₀ ≤ F x y)
    (hfconv : ConvexOn ℝ Set.univ (f x))
    (hfsmooth : TauCeti.HasLipschitzGrad L_f (f x) (gradient (f x)))
    (hMF : ∀ y ∈ Y, ‖gradient (F x) y‖ ≤ M_F) (hMf : ∀ y ∈ Y, ‖gradient (f x) y‖ ≤ M_f)
    (hα : ∀ j, α j = 1 / ((j : ℝ) + 1))
    (hβ_min : 0 < β_min) (hβ_mem : ∀ j, β j ∈ Set.Icc β_min 1)
    (hβ_diff : ∀ j ≥ 1, |β j - β (j - 1)| ≤ c_β / ((j : ℝ) + 1) ^ 2)
    (hs_u : 0 < s_u) (hs_uL : s_u * L_F < 1) (hs_l : 0 < s_l) (hs_lL : s_l * L_f < 1)
    (hμ : μ ∈ Set.Ioo 0 1) (hSol : (simpleBilevelSolSet Y F f x).Nonempty)
    {k : ℕ} (hk : 2 ≤ k) :
    let ySeq := bdaIter Y F f μ s_u s_l α β y₀
    let zL := bdaZLower f s_l β ySeq
    let D := Metric.diam Y
    let φx := optimisticVal Y F f x
    let C₂ := bdaC2 μ s_u s_l L_F L_f M₀ β_min c_β D M_F M_f φx
    let C₃ := bdaC3 μ s_u s_l L_f M₀ D φx
    ‖ySeq k x - zL (k + 1) x‖ ^ 2 ≤
      ((2 * C₂ + C₃) / β_min ^ 2) * ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) ∧
    f x (ySeq k x) - lowerOptVal f x ≤
      (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂ + C₃) *
        Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) ∧
    f x (zL (k + 1) x) - lowerOptVal f x ≤
      (D / (β_min ^ 2 * s_l)) * Real.sqrt (2 * C₂ + C₃) *
        Real.sqrt ((1 + Real.log (k : ℝ)) / (k : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hD : ∀ y y', y ∈ Y → y' ∈ Y → ‖y - y'‖ ≤ Metric.diam Y := by
    intro y y' hy hy'; rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hY.isBounded hy hy'
  exact simple_bilevel_complexity hY.isClosed hYconv hy₀ hFconv hFsmooth hFbdd
    hfconv hfsmooth hD hMF hMf hα hβ_min hβ_mem hβ_diff hs_u hs_uL hs_l hs_lL hμ hSol hk

end Papers.arxiv_2102_07976
