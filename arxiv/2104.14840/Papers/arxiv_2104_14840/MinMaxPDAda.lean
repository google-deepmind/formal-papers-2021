module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.MinMaxSteps

import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Primal–Dual Stochastic Momentum and Adaptive Min-Max Convergence

Formalizes Section 5 (Theorem 4 and condition-number complexity scaling) and Appendices F & G
(proofs of Theorem 4 for strongly concave and concave dual-side PL objectives), re-exporting the
one-step recursions from `Papers.«arxiv-2104.14840».MinMaxSteps`, of Guo–Xu–Yin–Jin–Yang
(`arXiv:2104.14840v7`), over `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin d')`, together
with source discrepancy counterexamples and concrete intended-domain witnesses.

## Main declarations

* `Papers.«arxiv-2104.14840».pdada_stronglyConcave_convergence`,
  `Papers.«arxiv-2104.14840».pdada_dualSidePL_convergence`,
  `Papers.«arxiv-2104.14840».pdada_stronglyConcave_complexity_scaling`.
* `Papers.«arxiv-2104.14840».exists_lem03_1_large_eta_y_counterexample`,
  `Papers.«arxiv-2104.14840».exists_thm4_missing_delta_y0_counterexample`,
  `Papers.«arxiv-2104.14840».exists_pdada_stronglyConcave_witness`,
  `Papers.«arxiv-2104.14840».exists_pdada_dualSidePL_witness`.

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`):

* Section 5, Theorem 4 (`\label{thm:PDAda}`), Discussion (`lines 712–714`), & Appendices F–G:
  `pdada_stronglyConcave_convergence`, `pdada_dualSidePL_convergence`,
  `pdada_stronglyConcave_complexity_scaling` (building on `Papers.«arxiv-2104.14840».MinMaxSteps`).

## Formalization notes

* Section 5, Lemma 5 (`\label{lem:03_1}`, `line 743`) writes `η_y ≤ λ` instead of `η_y ≤ λ / L_f^2`
  (corrected in Appendix F, Lemma 8 `\label{lem:03}`, `line 1119`); counterexample in
  `exists_lem03_1_large_eta_y_counterexample`.
* Section 5, Theorem 4 (`\label{thm:PDAda}`, `line 692`) and Appendix F (`line 1229`) omit `ε^2`
  in the denominator of the `E[Δ_{x,0}]` branch and `E[δ_{y,0}]` in the numerator of the third
  branch of the `T` lower bound; counterexample in `exists_thm4_missing_delta_y0_counterexample`.
* Section 5 prose (`line 672`) writes `Δ_{x,t}` with `∇_x f(x_t, y_t)`, whereas Appendix F
  (`line 1190`) and the convergence proof use `Δ_{x,t} = ‖v_{t+1} - ∇_x f(x_t, y*(x_t))‖^2`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2104_14840


/-! ### Primal–Dual Convergence Theorems and Complexity Scaling -/

section ConvergenceTheorems

private lemma pdada_combine_alg {sg sΔ sδ sv u₁ u₂ u₃ u₄ u₅ q₁ q₂ q₃ q₄ a b l2 E : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a / b ≤ 1) (hsv : 0 ≤ sv) (hsδ : 0 ≤ sδ) (hl2 : 0 ≤ l2)
    (hu2 : 0 ≤ u₂) (hu3 : 0 ≤ u₃) (hu4 : 0 ≤ u₄) (hu5 : 0 ≤ u₅)
    (hq3 : 0 ≤ q₃) (hq4 : 0 ≤ q₄) (hE : 0 ≤ E)
    (h1 : u₁ ≤ (1 / 5) * E) (h2 : u₂ ≤ (1 / 5) * E) (h3 : u₃ ≤ (1 / 5) * E)
    (h4 : u₄ ≤ (1 / 5) * E) (h5 : u₅ ≤ (1 / 5) * E)
    (hc1 : (b / a) * (20 * l2 * q₃) ≤ 5 / 72) (hc2 : (b / a) * q₄ ≤ 1 / 16)
    (hsg : sg ≤ u₁ + (b / a) * sΔ - (1 / 2) * sv)
    (hsΔ : sΔ ≤ (a / b) * u₂ + (a / b) * u₃ + (a / b) * u₄ + (a / b) * u₅ +
      (20 * l2 * q₃ + q₄) * sv)
    (hsδ_le : sδ ≤ q₁ + q₂ + q₃ * sv)
    (heq1 : 20 * l2 * q₁ = (a / b) * u₄) (heq2 : 20 * l2 * q₂ = (a / b) * u₅)
    (hsv_le : sv ≤ 2 * sΔ + 2 * sg) :
    sg ≤ E ∧ sΔ + l2 * sδ ≤ 5 * E := by
  have hba : (b / a) * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
  have hab_ba : (a / b) * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
  have hsg_le : sg ≤ E := by
    have hm := mul_le_mul_of_nonneg_left hsΔ (div_nonneg hb.le ha.le)
    have hrew : (b / a) * ((a / b) * u₂ + (a / b) * u₃ + (a / b) * u₄ + (a / b) * u₅ +
        (20 * l2 * q₃ + q₄) * sv) =
        u₂ + u₃ + u₄ + u₅ + ((b / a) * (20 * l2 * q₃) + (b / a) * q₄) * sv := by
      calc (b / a) * ((a / b) * u₂ + (a / b) * u₃ + (a / b) * u₄ + (a / b) * u₅ +
            (20 * l2 * q₃ + q₄) * sv)
          = ((b / a) * (a / b)) * (u₂ + u₃ + u₄ + u₅) +
              ((b / a) * (20 * l2 * q₃) + (b / a) * q₄) * sv := by ring
        _ = u₂ + u₃ + u₄ + u₅ + ((b / a) * (20 * l2 * q₃) + (b / a) * q₄) * sv := by
            rw [hba, one_mul]
    have hv_np : ((b / a) * (20 * l2 * q₃) + (b / a) * q₄ - 1 / 2) * sv ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsv
    linarith
  refine ⟨hsg_le, ?_⟩
  have hctot : 21 * l2 * q₃ + q₄ ≤ 1 / 3 := by
    have h1' : 21 * l2 * q₃ = (a / b) * ((21 / 20) * ((b / a) * (20 * l2 * q₃))) := by
      calc 21 * l2 * q₃ = ((a / b) * (b / a)) * (21 * l2 * q₃) := by rw [hab_ba, one_mul]
        _ = (a / b) * ((21 / 20) * ((b / a) * (20 * l2 * q₃))) := by ring
    have h2' : q₄ = (a / b) * ((b / a) * q₄) := by rw [← mul_assoc, hab_ba, one_mul]
    have hm1 : (a / b) * ((21 / 20) * ((b / a) * (20 * l2 * q₃))) ≤
        1 * ((21 / 20) * ((b / a) * (20 * l2 * q₃))) :=
      mul_le_mul_of_nonneg_right hab (by positivity)
    have hm2 : (a / b) * ((b / a) * q₄) ≤ 1 * ((b / a) * q₄) :=
      mul_le_mul_of_nonneg_right hab (by positivity)
    linarith
  have hsum1 : sΔ + l2 * sδ ≤ (a / b) * u₂ + (a / b) * u₃ + (21 / 20) * ((a / b) * u₄) +
      (21 / 20) * ((a / b) * u₅) + (1 / 3) * sv := by
    have hm := mul_le_mul_of_nonneg_left hsδ_le hl2
    have hvt := mul_le_mul_of_nonneg_right hctot hsv
    linarith
  have ha2 : (a / b) * u₂ ≤ u₂ := mul_le_of_le_one_left hu2 hab
  have ha3 : (a / b) * u₃ ≤ u₃ := mul_le_of_le_one_left hu3 hab
  have ha4 : (a / b) * u₄ ≤ u₄ := mul_le_of_le_one_left hu4 hab
  have ha5 : (a / b) * u₅ ≤ u₅ := mul_le_of_le_one_left hu5 hab
  have hl2s : 0 ≤ l2 * sδ := mul_nonneg hl2 hsδ
  linarith

private lemma pdada_combine_bounds {c_l c_u σ ε lam L_f L_F γ η_y η_x m Δ_F : ℝ} {T : ℕ}
    {G Δ_x δ_y V : ℕ → ℝ}
    (hc_l : 0 < c_l) (hlu : c_l ≤ c_u) (hσ : 0 < σ) (hε : 0 < ε)
    (hlam : 0 < lam) (hL_f : 0 < L_f) (hL_F : 0 < L_F) (hm : 0 < m)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ c_l * ε ^ 2 / (40 * c_u * σ ^ 2))
    (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ c_l * lam * ε ^ 2 / (400 * m * c_u * L_f ^ 2 * σ ^ 2))
    (hηx_pos : 0 < η_x)
    (hηx_le : η_x ≤ Real.sqrt (c_l / c_u ^ 3) *
      min (η_y * lam / (48 * m * L_f * (L_f / lam))) (γ / (8 * L_F)))
    (hT_1 : 10 * Δ_F / (η_x * c_l * ε ^ 2) ≤ (T : ℝ) + 1)
    (hT_2 : 10 * c_u * Δ_x 0 / (γ * c_l * ε ^ 2) ≤ (T : ℝ) + 1)
    (hT_3 : 200 * m * c_u * L_f ^ 2 * δ_y 0 / (c_l * η_y * lam * ε ^ 2) ≤ (T : ℝ) + 1)
    (hΔx_nn : ∀ t, 0 ≤ Δ_x t) (hδy_nn : ∀ t, 0 ≤ δ_y t) (hV_nn : ∀ t, 0 ≤ V t)
    (hdesc : ∑ t ∈ Finset.range (T + 1), G t ≤
      2 * Δ_F / (η_x * c_l) + (c_u / c_l) * (∑ t ∈ Finset.range (T + 1), Δ_x t) -
        (1 / 2) * ∑ t ∈ Finset.range (T + 1), V t)
    (hprimal : ∑ t ∈ Finset.range (T + 1), Δ_x t ≤
      2 * Δ_x 0 / γ + 8 * γ * σ ^ 2 * ((T : ℝ) + 1) +
        20 * L_f ^ 2 * (∑ t ∈ Finset.range (T + 1), δ_y (t + 1)) +
        (4 * L_F ^ 2 * η_x ^ 2 * c_u ^ 2 / γ ^ 2) * ∑ t ∈ Finset.range (T + 1), V t)
    (hdual : ∑ t ∈ Finset.range (T + 1), δ_y t ≤
      2 * m * δ_y 0 / (η_y * lam) + 4 * m * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
        (8 * m ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
          ∑ t ∈ Finset.range (T + 1), V t)
    (hdual_succ : ∑ t ∈ Finset.range (T + 1), δ_y (t + 1) ≤
      2 * m * δ_y 0 / (η_y * lam) + 4 * m * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
        (8 * m ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
          ∑ t ∈ Finset.range (T + 1), V t)
    (hV_le : ∀ t, V t ≤ 2 * Δ_x t + 2 * G t) :
    ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1), G t) ≤ ε ^ 2 ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1), (Δ_x t + L_f ^ 2 * δ_y t)) ≤ 5 * ε ^ 2 := by
  have hc_u : 0 < c_u := hc_l.trans_le hlu
  set N : ℝ := (T : ℝ) + 1; have hN : 0 < N := by positivity
  set κ : ℝ := L_f / lam; have hκ : 0 < κ := div_pos hL_f hlam
  set SG := ∑ t ∈ Finset.range (T + 1), G t; set SΔ := ∑ t ∈ Finset.range (T + 1), Δ_x t
  set Sδ := ∑ t ∈ Finset.range (T + 1), δ_y t; set SV := ∑ t ∈ Finset.range (T + 1), V t
  have hSV_nn : 0 ≤ SV := Finset.sum_nonneg fun t _ ↦ hV_nn t
  have hSδ_nn : 0 ≤ Sδ := Finset.sum_nonneg fun t _ ↦ hδy_nn t
  have hηx_sq1 : η_x ^ 2 ≤ (c_l / c_u ^ 3) * (η_y * lam / (48 * m * L_f * κ)) ^ 2 := by
    have hb := hηx_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _))
    simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_l / c_u ^ 3)] using
      pow_le_pow_left₀ hηx_pos.le hb 2
  have hηx_sq2 : η_x ^ 2 ≤ (c_l / c_u ^ 3) * (γ / (8 * L_F)) ^ 2 := by
    have hb := hηx_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _))
    simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_l / c_u ^ 3)] using
      pow_le_pow_left₀ hηx_pos.le hb 2
  set D₀ : ℝ := 2 * m * δ_y 0 / (η_y * lam)
  set D₁ : ℝ := 4 * m * η_y * σ ^ 2 * N / lam
  set C_δ : ℝ := 8 * m ^ 2 * κ ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)
  set C_Δ : ℝ := 4 * L_F ^ 2 * η_x ^ 2 * c_u ^ 2 / γ ^ 2
  have hC1 : (c_u / c_l) * (20 * L_f ^ 2 * C_δ) ≤ 5 / 72 := by
    have hm_le := mul_le_mul_of_nonneg_left hηx_sq1
      (by positivity : 0 ≤ (c_u / c_l) * (20 * L_f ^ 2 *
        (8 * m ^ 2 * κ ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2))))
    have hl : (c_u / c_l) * (20 * L_f ^ 2 * (8 * m ^ 2 * κ ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2))) *
        η_x ^ 2 = (c_u / c_l) * (20 * L_f ^ 2 * C_δ) := by dsimp only [C_δ]; ring
    have hr : (c_u / c_l) * (20 * L_f ^ 2 * (8 * m ^ 2 * κ ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2))) *
        (c_l / c_u ^ 3 * (η_y * lam / (48 * m * L_f * κ)) ^ 2) = 5 / 72 := by
      field_simp [hc_l.ne', hc_u.ne', hηy_pos.ne', hlam.ne', hm.ne', hL_f.ne', hκ.ne']; ring
    linarith
  have hC2 : (c_u / c_l) * C_Δ ≤ 1 / 16 := by
    have hm_le := mul_le_mul_of_nonneg_left hηx_sq2
      (by positivity : 0 ≤ (c_u / c_l) * (4 * L_F ^ 2 * c_u ^ 2 / γ ^ 2))
    have hl : (c_u / c_l) * (4 * L_F ^ 2 * c_u ^ 2 / γ ^ 2) * η_x ^ 2 = (c_u / c_l) * C_Δ := by
      dsimp only [C_Δ]; ring
    have hr : (c_u / c_l) * (4 * L_F ^ 2 * c_u ^ 2 / γ ^ 2) *
        (c_l / c_u ^ 3 * (γ / (8 * L_F)) ^ 2) =
        1 / 16 := by field_simp [hc_l.ne', hc_u.ne', hγ_pos.ne', hL_F.ne']; ring
    linarith
  set t₁ : ℝ := 2 * Δ_F / (η_x * c_l)
  set t₂ : ℝ := (c_u / c_l) * (2 * Δ_x 0 / γ)
  set t₃ : ℝ := (c_u / c_l) * (8 * γ * σ ^ 2 * N)
  set t₄ : ℝ := (c_u / c_l) * (20 * L_f ^ 2 * D₀)
  set t₅ : ℝ := (c_u / c_l) * (20 * L_f ^ 2 * D₁)
  have ht1 : t₁ ≤ (1 / 5) * (ε ^ 2 * N) := by
    have h := mul_le_mul_of_nonneg_left hT_1 (by positivity : 0 ≤ (1 / 5) * ε ^ 2)
    have hs : (1 / 5) * ε ^ 2 * (10 * Δ_F / (η_x * c_l * ε ^ 2)) = t₁ := by
      dsimp only [t₁]; field_simp [hε.ne', hηx_pos.ne', hc_l.ne']; ring
    linarith
  have ht2 : t₂ ≤ (1 / 5) * (ε ^ 2 * N) := by
    have h := mul_le_mul_of_nonneg_left hT_2 (by positivity : 0 ≤ (1 / 5) * ε ^ 2)
    have hs : (1 / 5) * ε ^ 2 * (10 * c_u * Δ_x 0 / (γ * c_l * ε ^ 2)) = t₂ := by
      dsimp only [t₂]; field_simp [hε.ne', hγ_pos.ne', hc_l.ne']; ring
    linarith
  have ht3 : t₃ ≤ (1 / 5) * (ε ^ 2 * N) := by
    have h := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ (c_u / c_l) * (8 * σ ^ 2 * N))
    have hl : (c_u / c_l) * (8 * σ ^ 2 * N) * γ = t₃ := by dsimp only [t₃]; ring
    have hr : (c_u / c_l) * (8 * σ ^ 2 * N) * (c_l * ε ^ 2 / (40 * c_u * σ ^ 2)) =
        (1 / 5) * (ε ^ 2 * N) := by field_simp [hc_l.ne', hc_u.ne', hσ.ne']; ring
    linarith
  have ht4 : t₄ ≤ (1 / 5) * (ε ^ 2 * N) := by
    have h := mul_le_mul_of_nonneg_left hT_3 (by positivity : 0 ≤ (1 / 5) * ε ^ 2)
    have hs : (1 / 5) * ε ^ 2 * (200 * m * c_u * L_f ^ 2 * δ_y 0 / (c_l * η_y * lam * ε ^ 2)) =
        t₄ := by dsimp only [t₄, D₀]; field_simp [hε.ne', hc_l.ne', hηy_pos.ne', hlam.ne']; ring
    linarith
  have ht5 : t₅ ≤ (1 / 5) * (ε ^ 2 * N) := by
    have h := mul_le_mul_of_nonneg_left hηy_le
      (by positivity : 0 ≤ (c_u / c_l) * (20 * L_f ^ 2 * (4 * m * σ ^ 2 * N / lam)))
    have hl : (c_u / c_l) * (20 * L_f ^ 2 * (4 * m * σ ^ 2 * N / lam)) * η_y = t₅ := by
      dsimp only [t₅, D₁]; ring
    have hr : (c_u / c_l) * (20 * L_f ^ 2 * (4 * m * σ ^ 2 * N / lam)) *
        (c_l * lam * ε ^ 2 / (400 * m * c_u * L_f ^ 2 * σ ^ 2)) = (1 / 5) * (ε ^ 2 * N) := by
      field_simp [hc_l.ne', hc_u.ne', hlam.ne', hm.ne', hL_f.ne', hσ.ne']; ring
    linarith
  have hSΔ_le : SΔ ≤ (c_l / c_u) * t₂ + (c_l / c_u) * t₃ + (c_l / c_u) * t₄ + (c_l / c_u) * t₅ +
      (20 * L_f ^ 2 * C_δ + C_Δ) * SV := by
    have h0 : SΔ ≤ 2 * Δ_x 0 / γ + 8 * γ * σ ^ 2 * N +
        20 * L_f ^ 2 * D₀ + 20 * L_f ^ 2 * D₁ + (20 * L_f ^ 2 * C_δ + C_Δ) * SV := by
      nlinarith [mul_le_mul_of_nonneg_left hdual_succ (by positivity : 0 ≤ 20 * L_f ^ 2)]
    have h2 : 2 * Δ_x 0 / γ = (c_l / c_u) * t₂ := by
      dsimp only [t₂]; field_simp [hc_l.ne', hc_u.ne']
    have h3 : 8 * γ * σ ^ 2 * N = (c_l / c_u) * t₃ := by
      dsimp only [t₃]; field_simp [hc_l.ne', hc_u.ne']
    have h4 : 20 * L_f ^ 2 * D₀ = (c_l / c_u) * t₄ := by
      dsimp only [t₄]; field_simp [hc_l.ne', hc_u.ne']
    have h5 : 20 * L_f ^ 2 * D₁ = (c_l / c_u) * t₅ := by
      dsimp only [t₅]; field_simp [hc_l.ne', hc_u.ne']
    linarith
  have hSV_le : SV ≤ 2 * SΔ + 2 * SG := by
    calc SV ≤ ∑ t ∈ Finset.range (T + 1), (2 * Δ_x t + 2 * G t) :=
          Finset.sum_le_sum fun t _ ↦ hV_le t
      _ = 2 * SΔ + 2 * SG := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hres := pdada_combine_alg (sg := SG) (sΔ := SΔ) (sδ := Sδ) (sv := SV)
    (u₁ := t₁) (u₂ := t₂) (u₃ := t₃) (u₄ := t₄) (u₅ := t₅)
    (q₁ := D₀) (q₂ := D₁) (q₃ := C_δ) (q₄ := C_Δ) (a := c_l) (b := c_u) (l2 := L_f ^ 2)
    (E := ε ^ 2 * N) hc_l hc_u ((div_le_one hc_u).mpr hlu) hSV_nn hSδ_nn (sq_nonneg L_f)
    (by dsimp only [t₂]; have := hΔx_nn 0; positivity) (by dsimp only [t₃]; positivity)
    (by dsimp only [t₄, D₀]; have := hδy_nn 0; positivity) (by dsimp only [t₅, D₁]; positivity)
    (by dsimp only [C_δ]; positivity) (by dsimp only [C_Δ]; positivity) (by positivity)
    ht1 ht2 ht3 ht4 ht5 hC1 hC2 hdesc hSΔ_le hdual
    (by dsimp only [t₄]; field_simp [hc_l.ne', hc_u.ne'])
    (by dsimp only [t₅]; field_simp [hc_l.ne', hc_u.ne']) hSV_le
  have hsum_eq : ∑ t ∈ Finset.range (T + 1), (Δ_x t + L_f ^ 2 * δ_y t) = SΔ + L_f ^ 2 * Sδ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact ⟨by rw [inv_mul_le_iff₀ hN]; exact hres.1.trans_eq (mul_comm _ _),
    by rw [hsum_eq, inv_mul_le_iff₀ hN]; exact hres.2.trans_eq (by ring)⟩

private lemma pdada_desc_sum_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {L_F c_l c_u γ η_x η_y F_min Δ_F : ℝ} (T : ℕ)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {s Ox x v : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Oy yStar : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hF_eq : ∀ x', F x' = sSup (f x' '' Y))
    (hbdd : ∀ x', BddAbove (f x' '' Y)) (hF_min : ∀ x', F_min ≤ F x')
    (hΔF : ∫ ω, F (x₀ ω) ∂P - F_min ≤ Δ_F)
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hx_L2 : ∀ t, MemLp (x t) 2 P) (hv_L2 : ∀ t, MemLp (v t) 2 P)
    (hx_eq : ∀ t ω, x t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).1)
    (hv_eq : ∀ t ω, v t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.1)
    (hyStar_mem : ∀ t ω, yStar t ω ∈ Y) (hyStar_max : ∀ t ω, IsMaxOn (f (x t ω)) Y (yStar t ω))
    (hgrad_eq : ∀ t ω, gradF (x t ω) = gx (x t ω) (yStar t ω))
    (hηx_pos : 0 < η_x) (hηL : η_x * L_F ≤ c_l / (2 * c_u ^ 2)) :
    ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤
      2 * Δ_F / (η_x * c_l) +
        (c_u / c_l) * (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P) -
        (1 / 2) * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by
  have hstep_G : ∀ t, ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤
      (2 / (η_x * c_l)) * (∫ ω, F (x t ω) ∂P - ∫ ω, F (x (t + 1) ω) ∂P) +
        (c_u / c_l) * ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P -
        (1 / 2) * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := fun t ↦ by
    have hd := integral_pdada_smooth_descent_le (Y := Y) (x_next := x (t + 1))
      hF hF_eq hbdd hs_bd.1 hs_bd.2.1 hηx_pos.le hηL (hx_L2 t) (hv_L2 (t + 1))
      ((hs_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω i ↦ hs_bd.2.2 t ω i)
      (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [hx_eq (t + 1) ω, hx_eq t ω, hv_eq (t + 1) ω]; rfl)
      (hyStar_mem t) (hyStar_max t) (fun ω ↦ hdx (x t ω) (yStar t ω))
    have hsymm : ∫ ω, ‖gx (x t ω) (yStar t ω) - v (t + 1) ω‖ ^ 2 ∂P =
        ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [← hgrad_eq t ω, norm_sub_rev])
    rw [hsymm] at hd
    have hm := mul_le_mul_of_nonneg_left (show (η_x * c_l / 2) * ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤
        (∫ ω, F (x t ω) ∂P - ∫ ω, F (x (t + 1) ω) ∂P) +
          (η_x * c_u / 2) * ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P -
          (η_x * c_l / 4) * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P by linarith)
      (div_nonneg zero_le_two (mul_pos hηx_pos hs_bd.1).le)
    have hl : 2 / (η_x * c_l) * (η_x * c_l / 2 * ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) =
        ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P := by field_simp [hηx_pos.ne', hs_bd.1.ne']
    have hr : 2 / (η_x * c_l) * ((∫ ω, F (x t ω) ∂P - ∫ ω, F (x (t + 1) ω) ∂P) +
        η_x * c_u / 2 * ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P -
        η_x * c_l / 4 * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P) =
        (2 / (η_x * c_l)) * (∫ ω, F (x t ω) ∂P - ∫ ω, F (x (t + 1) ω) ∂P) +
          (c_u / c_l) * ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P -
          (1 / 2) * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by field_simp [hηx_pos.ne', hs_bd.1.ne']; ring
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range (T + 1)) fun t _ ↦ hstep_G t
  have htel : ∑ t ∈ Finset.range (T + 1),
      (2 / (η_x * c_l)) * (∫ ω, F (x t ω) ∂P - ∫ ω, F (x (t + 1) ω) ∂P) =
      (2 / (η_x * c_l)) * (∫ ω, F (x 0 ω) ∂P - ∫ ω, F (x (T + 1) ω) ∂P) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦ ∫ ω, F (x t ω) ∂P) (T + 1)]
  have hsplit : ∑ t ∈ Finset.range (T + 1),
      ((2 / (η_x * c_l)) * (∫ ω, F (x t ω) ∂P - ∫ ω, F (x (t + 1) ω) ∂P) +
        (c_u / c_l) * ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P -
        (1 / 2) * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P) =
      (2 / (η_x * c_l)) * (∫ ω, F (x 0 ω) ∂P - ∫ ω, F (x (T + 1) ω) ∂P) +
        (c_u / c_l) * (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P) -
        (1 / 2) * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, htel, ← Finset.mul_sum, ← Finset.mul_sum]
  have hF0 : ∫ ω, F (x 0 ω) ∂P = ∫ ω, F (x₀ ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hx_eq 0 ω]; rfl)
  have hFlow : F_min ≤ ∫ ω, F (x (T + 1) ω) ∂P := by
    have hm := integral_mono (integrable_const F_min)
      (integrable_comp_of_hasLipschitzGrad hF (hx_L2 (T + 1))) (fun ω ↦ hF_min (x (T + 1) ω))
    rwa [integral_const, probReal_univ, one_smul] at hm
  have hm := mul_le_mul_of_nonneg_left (show ∫ ω, F (x 0 ω) ∂P - ∫ ω, F (x (T + 1) ω) ∂P ≤ Δ_F
    by linarith) (div_nonneg zero_le_two (mul_pos hηx_pos hs_bd.1).le)
  linarith [show 2 / (η_x * c_l) * Δ_F = 2 * Δ_F / (η_x * c_l) by ring]

private lemma pdada_primal_sum_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {L_F L_f c_l c_u σ γ η_x η_y : ℝ} (T : ℕ)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {s Ox x v : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Oy y yStar : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hL_f : 0 < L_f)
    (hlip_gx_x : ∀ x₁ x₂ y', ‖gx x₁ y' - gx x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gx_y : ∀ x' y₁ y₂, ‖gx x' y₁ - gx x' y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hmeas : ∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
      StronglyMeasurable[ℱ t] (y t))
    (hL2 : ∀ t, MemLp (x t) 2 P ∧ MemLp (v t) 2 P ∧ MemLp (y t) 2 P)
    (hx_eq : ∀ t ω, x t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).1)
    (hv_eq : ∀ t ω, v t ω = (pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t).2.1)
    (horacle : IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ)
    (hyStar_L2 : ∀ t, MemLp (yStar t) 2 P)
    (hgrad_eq : ∀ t ω, gradF (x t ω) = gx (x t ω) (yStar t ω))
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) :
    ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖v 1 ω - gradF (x 0 ω)‖ ^ 2 ∂P) / γ + 8 * γ * σ ^ 2 * ((T : ℝ) + 1) +
        20 * L_f ^ 2 * (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖y (t + 1) ω - yStar (t + 1) ω‖ ^ 2 ∂P) +
        (4 * L_F ^ 2 * η_x ^ 2 * c_u ^ 2 / γ ^ 2) *
          ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by
  have hdx_step : ∀ t, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂P ≤
      η_x ^ 2 * c_u ^ 2 * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := fun t ↦ by
    have hm := integral_mono (((hL2 (t + 1)).1.sub (hL2 t).1).integrable_norm_pow (by norm_num))
      (((hL2 (t + 1)).2.1.integrable_norm_pow (by norm_num)).const_mul (η_x ^ 2 * c_u ^ 2))
      fun ω ↦ by
        change ‖x (t + 1) ω - x t ω‖ ^ 2 ≤ η_x ^ 2 * c_u ^ 2 * ‖v (t + 1) ω‖ ^ 2
        rw [hx_eq (t + 1) ω, hx_eq t ω, hv_eq (t + 1) ω]
        exact norm_pdadaSeq_x_succ_sub_sq_le _ _ _ _ _ _ _ _ _ (hs_bd.isAdaptiveScalingBound ω) t
    rwa [integral_const_mul] at hm
  have hstep_Δ : ∀ t ≤ T, ∫ ω, ‖v (t + 2) ω - gradF (x (t + 1) ω)‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P +
        (4 * γ ^ 2 * σ ^ 2 + 10 * γ * L_f ^ 2 * ∫ ω, ‖y (t + 1) ω - yStar (t + 1) ω‖ ^ 2 ∂P +
          (2 * L_F ^ 2 / γ) * (η_x ^ 2 * c_u ^ 2 * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P)) := fun t _ ↦ by
    have hp := integral_pdada_primal_var_step_le (v_next := v (t + 2))
      hγ_pos hγ_le1 hF.nonneg hF.lipschitz hL_f.le hlip_gx_x hlip_gx_y
      ((hmeas t).1.mono (ℱ.mono (Nat.le_succ t))) (hmeas (t + 1)).1 (hmeas (t + 1)).2.1
      (hmeas (t + 1)).2.2 (hL2 t).1 (hL2 (t + 1)).1 (hL2 (t + 1)).2.1 (hL2 (t + 1)).2.2
      (hyStar_L2 (t + 1)) (horacle.2 (t + 1)).1 (horacle.2 (t + 1)).2.2.1
      (horacle.integral_sq_sub_x_le (t + 1)) (hgrad_eq (t + 1))
      (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [hv_eq (t + 2) ω, hv_eq (t + 1) ω, pdadaSeq_succ_v]; module)
    have hmul := mul_le_mul_of_nonneg_left (hdx_step t) (show 0 ≤ 2 * L_F ^ 2 / γ by positivity)
    linarith
  have hsum := sum_le_of_one_step_geom_decay
    (a := fun t ↦ ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P) (half_pos hγ_pos)
    (integral_nonneg fun _ ↦ sq_nonneg _) hstep_Δ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.mul_sum] at hsum
  refine hsum.trans_eq ?_; field_simp [hγ_pos.ne']; ring

private lemma pdada_convergence_core {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {L_F L_f lam c_l c_u σ ε γ η_y η_x mm F_min Δ_F : ℝ} {T : ℕ}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {s Ox x v : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Oy y yStar : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hL_F : 0 < L_F)
    (hF_eq : ∀ x', F x' = sSup (f x' '' Y)) (hbdd : ∀ x', BddAbove (f x' '' Y))
    (hF_min : ∀ x', F_min ≤ F x') (hΔF : ∫ ω, F (x₀ ω) ∂P - F_min ≤ Δ_F)
    (hlam : 0 < lam) (hL_f : 0 < L_f) (hσ : 0 < σ) (hε : 0 < ε) (hmm : 0 < mm)
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hlip_gx_x : ∀ x₁ x₂ y', ‖gx x₁ y' - gx x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gx_y : ∀ x' y₁ y₂, ‖gx x' y₁ - gx x' y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀)
    (hOx_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Ox t))
    (hOy_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Oy t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hy₀_L2 : MemLp y₀ 2 P)
    (hseq : ∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t)
    (horacle : IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ)
    (hyStar_mem : ∀ t ω, yStar t ω ∈ Y) (hyStar_max : ∀ t ω, IsMaxOn (f (x t ω)) Y (yStar t ω))
    (hyStar_L2 : ∀ t, MemLp (yStar t) 2 P)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ min (c_l * ε ^ 2 / (40 * c_u * σ ^ 2)) 1)
    (hηy_pos : 0 < η_y) (hηy_le : η_y ≤ c_l * lam * ε ^ 2 / (400 * mm * c_u * L_f ^ 2 * σ ^ 2))
    (hηx_pos : 0 < η_x)
    (hηx_le : η_x ≤ min (Real.sqrt (c_l / c_u ^ 3) *
      min (η_y * lam / (48 * mm * L_f * (L_f / lam))) (γ / (8 * L_F)))
      (c_l / (2 * L_F * c_u ^ 2)))
    (hT : max (10 * Δ_F / (η_x * c_l * ε ^ 2))
      (max (10 * c_u * (∫ ω, ‖v 1 ω - gradF (x 0 ω)‖ ^ 2 ∂P) / (γ * c_l * ε ^ 2))
        (200 * mm * c_u * L_f ^ 2 * (∫ ω, ‖y 0 ω - yStar 0 ω‖ ^ 2 ∂P) /
          (c_l * η_y * lam * ε ^ 2))) ≤ (T : ℝ) + 1)
    (hdual : (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖y t ω - yStar t ω‖ ^ 2 ∂P ≤
        2 * mm * (∫ ω, ‖y 0 ω - yStar 0 ω‖ ^ 2 ∂P) / (η_y * lam) +
          4 * mm * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
          (8 * mm ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
            ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P) ∧
      (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖y (t + 1) ω - yStar (t + 1) ω‖ ^ 2 ∂P ≤
        2 * mm * (∫ ω, ‖y 0 ω - yStar 0 ω‖ ^ 2 ∂P) / (η_y * lam) +
          4 * mm * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
          (8 * mm ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
            ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P)) :
    ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) ≤ ε ^ 2 ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
        ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
          L_f ^ 2 * ‖y t ω - yStar t ω‖ ^ 2) ∂P) ≤ 5 * ε ^ 2 ∧
      IsEpsStationary
        (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T)))
        gradF (fun p : Ω × Fin (T + 1) ↦ x p.2 p.1) ε := by
  obtain ⟨hx_eq, hv_eq, _, hmeas, hL2⟩ := pdadaSeq_meas_and_memLp hx₀_meas hv₀_meas hy₀_meas
    hs_meas hOx_meas hOy_meas hx₀_L2 hv₀_L2 hy₀_L2 hs_bd (fun k ↦ (horacle.2 k).1)
    (fun k ↦ (horacle.2 k).2.1) hseq
  have hgrad_eq : ∀ t ω, gradF (x t ω) = gx (x t ω) (yStar t ω) := fun t ω ↦
    grad_eq_gradX_of_isMaxOn (hF.hasFDerivAt (x t ω)) hF_eq hbdd
      (hyStar_mem t ω) (hyStar_max t ω) (hdx (x t ω) (yStar t ω))
  have hηL : η_x * L_F ≤ c_l / (2 * c_u ^ 2) := by
    have hm := mul_le_mul_of_nonneg_right (hηx_le.trans (min_le_right _ _)) hL_F.le
    refine hm.trans_eq ?_; field_simp [hL_F.ne', (hs_bd.1.trans_le hs_bd.2.1).ne']
  have hdesc_sum := pdada_desc_sum_le T hF hF_eq hbdd hF_min hΔF hdx hs_bd hs_meas
    (fun t ↦ (hL2 t).1) (fun t ↦ (hL2 t).2.1) hx_eq hv_eq hyStar_mem hyStar_max hgrad_eq hηx_pos hηL
  have hprimal_sum := pdada_primal_sum_le T hF hL_f hlip_gx_x hlip_gx_y hs_bd hmeas hL2 hx_eq hv_eq
    horacle hyStar_L2 hgrad_eq hγ_pos (hγ_le.trans (min_le_right _ _))
  have hV_le : ∀ t, ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P + 2 * ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P := fun t ↦ by
    have hgg := memLp_grad_of_hasLipschitzGrad hF (hL2 t).1
    have hy := integral_sq_add_young_le one_pos ((hL2 (t + 1)).2.1.sub hgg) hgg
    simp only [Pi.sub_apply, sub_add_cancel, inv_one] at hy
    linarith only [hy]
  have hcomb := pdada_combine_bounds (T := T)
    (G := fun t ↦ ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P)
    (Δ_x := fun t ↦ ∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P)
    (δ_y := fun t ↦ ∫ ω, ‖y t ω - yStar t ω‖ ^ 2 ∂P)
    (V := fun t ↦ ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P)
    hs_bd.1 hs_bd.2.1 hσ hε hlam hL_f hL_F hmm
    hγ_pos (hγ_le.trans (min_le_left _ _)) hηy_pos hηy_le hηx_pos (hηx_le.trans (min_le_left _ _))
    ((le_max_left _ _).trans hT) (((le_max_left _ _).trans (le_max_right _ _)).trans hT)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hT)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hdesc_sum hprimal_sum hdual.1 hdual.2 hV_le
  have hrew : (∑ t ∈ Finset.range (T + 1), ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
      L_f ^ 2 * ‖y t ω - yStar t ω‖ ^ 2) ∂P) =
      ∑ t ∈ Finset.range (T + 1),
        ((∫ ω, ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P) +
          L_f ^ 2 * ∫ ω, ‖y t ω - yStar t ω‖ ^ 2 ∂P) :=
    Finset.sum_congr rfl fun t _ ↦ by
      have h1 : Integrable (fun ω ↦ ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2) P :=
        ((hL2 (t + 1)).2.1.sub
          (memLp_grad_of_hasLipschitzGrad hF (hL2 t).1)).integrable_norm_pow (by norm_num)
      have h2 : Integrable (fun ω ↦ L_f ^ 2 * ‖y t ω - yStar t ω‖ ^ 2) P :=
        (((hL2 t).2.2.sub (hyStar_L2 t)).integrable_norm_pow (by norm_num)).const_mul (L_f ^ 2)
      rw [integral_add h1 h2, integral_const_mul]
  exact ⟨hcomb.1, by rw [hrew]; exact hcomb.2,
    isEpsStationary_uniform_of_avg_sq_le hε.le
      (fun t _ ↦ memLp_grad_of_hasLipschitzGrad hF (hL2 t).1) hcomb.1⟩

/-- **Primal–Dual Adaptive convergence (strongly concave case):** proves the average squared
envelope gradient norm bound `≤ ε ^ 2`, combined primal-dual tracking error bound `≤ 5 * ε ^ 2`,
and uniform randomized-iterate `ε`-stationarity on any nonempty closed convex `Y`. -/
theorem pdada_stronglyConcave_convergence {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {Y : Set (EuclideanSpace ℝ (Fin d'))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {L_F L_f lam c_l c_u σ ε γ η_y η_x F_min Δ_F : ℝ} {T : ℕ}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {s Ox x v : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Oy y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hL_F : 0 < L_F)
    (hF_eq : ∀ x', F x' = sSup (f x' '' Y)) (hF_min : ∀ x', F_min ≤ F x')
    (hΔF : ∫ ω, F (x₀ ω) ∂P - F_min ≤ Δ_F)
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    (hlam : 0 < lam) (hL_f : 0 < L_f) (hσ : 0 < σ) (hε : 0 < ε)
    (hconc : ∀ x', StrongConcaveOn Y lam (f x'))
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip_gx_x : ∀ x₁ x₂ y', ‖gx x₁ y' - gx x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gx_y : ∀ x' y₁ y₂, ‖gx x' y₁ - gx x' y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hlip_gy_x : ∀ x₁ x₂ y', ‖gy x₁ y' - gy x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x' y₁ y₂, ‖gy x' y₁ - gy x' y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀)
    (hOx_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Ox t))
    (hOy_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Oy t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hy₀_L2 : MemLp y₀ 2 P)
    (hy₀_mem : ∀ ω, y₀ ω ∈ Y)
    (hseq : ∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq Y (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t)
    (horacle : IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ min (c_l * ε ^ 2 / (40 * c_u * σ ^ 2)) 1)
    (hηy_pos : 0 < η_y)
    (hηy_le : η_y ≤ min (c_l * lam * ε ^ 2 / (400 * c_u * L_f ^ 2 * σ ^ 2)) (lam / L_f ^ 2))
    (hηx_pos : 0 < η_x)
    (hηx_le : η_x ≤ min (Real.sqrt (c_l / c_u ^ 3) *
      min (η_y * lam / (48 * L_f * (L_f / lam))) (γ / (8 * L_F))) (c_l / (2 * L_F * c_u ^ 2)))
    (hT : max (10 * Δ_F / (η_x * c_l * ε ^ 2))
      (max (10 * c_u * (∫ ω, ‖v 1 ω - gradF (x 0 ω)‖ ^ 2 ∂P) / (γ * c_l * ε ^ 2))
        (200 * c_u * L_f ^ 2 * (∫ ω, ‖y 0 ω - argmaxMap f Y (x 0 ω)‖ ^ 2 ∂P) /
          (c_l * η_y * lam * ε ^ 2))) ≤ (T : ℝ) + 1) :
    ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) ≤ ε ^ 2 ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
        ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
          L_f ^ 2 * ‖y t ω - argmaxMap f Y (x t ω)‖ ^ 2) ∂P) ≤ 5 * ε ^ 2 ∧
      IsEpsStationary
        (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T)))
        gradF (fun p : Ω × Fin (T + 1) ↦ x p.2 p.1) ε := by
  obtain ⟨hx_eq, hv_eq, hy_eq, hmeas, hL2⟩ := pdadaSeq_meas_and_memLp hx₀_meas hv₀_meas hy₀_meas
    hs_meas hOx_meas hOy_meas hx₀_L2 hv₀_L2 hy₀_L2 hs_bd (fun k ↦ (horacle.2 k).1)
    (fun k ↦ (horacle.2 k).2.1) hseq
  have hy_mem : ∀ t ω, y t ω ∈ Y := fun t ω ↦
    hy_eq t ω ▸ pdadaSeq_y_mem hYne hYcl hYconv (hy₀_mem ω) _ _ _ _ _ _ t
  have hcont_f : ∀ x', ContinuousOn (f x') Y := fun x' ↦
    (continuous_iff_continuousAt.2 fun y' ↦ (hdy x' y').continuousAt).continuousOn
  have hdual :
      (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖y t ω - argmaxMap f Y (x t ω)‖ ^ 2 ∂P ≤
        2 * 1 * (∫ ω, ‖y 0 ω - argmaxMap f Y (x 0 ω)‖ ^ 2 ∂P) / (η_y * lam) +
          4 * 1 * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
          (8 * 1 ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
            ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P) ∧
      (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖y (t + 1) ω - argmaxMap f Y (x (t + 1) ω)‖ ^ 2 ∂P ≤
        2 * 1 * (∫ ω, ‖y 0 ω - argmaxMap f Y (x 0 ω)‖ ^ 2 ∂P) / (η_y * lam) +
          4 * 1 * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
          (8 * 1 ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
            ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P) := by
    by_cases hsub : Y.Subsingleton
    · have h0 : ∀ t, ∫ ω, ‖y t ω - argmaxMap f Y (x t ω)‖ ^ 2 ∂P = 0 := fun t ↦ by
        have hp : ∀ ω, ‖y t ω - argmaxMap f Y (x t ω)‖ ^ 2 = 0 := fun ω ↦ by
          rw [hsub (hy_mem t ω)
              (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont_f (x t ω)).1.1,
            sub_self, norm_zero, zero_pow two_ne_zero]
        simp only [hp, integral_zero]
      simp only [h0, Finset.sum_const_zero]
      have hSV_nn : 0 ≤ ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hc_u : 0 ≤ c_u := hs_bd.1.le.trans hs_bd.2.1
      exact ⟨by positivity, by positivity⟩
    · have hlam_le := lam_le_Lf_of_strongConcave_nontrivial hsub hconc hdy hlip_gy_y
      have hα_le1 : η_y * lam / 2 ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right (hηy_le.trans (min_le_right _ _)) hlam.le
        have hdiv : lam / L_f ^ 2 * lam = (lam / L_f) ^ 2 := by ring
        nlinarith [(div_le_one hL_f).mpr hlam_le, div_nonneg hlam.le hL_f.le]
      have hstep : ∀ t ≤ T, ∫ ω, ‖y (t + 1) ω - argmaxMap f Y (x (t + 1) ω)‖ ^ 2 ∂P ≤
          (1 - η_y * lam / 2) * ∫ ω, ‖y t ω - argmaxMap f Y (x t ω)‖ ^ 2 ∂P +
            (2 * η_y ^ 2 * σ ^ 2 + (4 * (L_f / lam) ^ 2 / (η_y * lam)) *
              (η_x ^ 2 * c_u ^ 2 * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P)) := fun t _ ↦ by
        have hd := integral_pdada_dual_sc_step_le (y_next := y (t + 1)) hYne hYcl hYconv hlam
          hL_f.le hηy_pos (hηy_le.trans (min_le_right _ _)) hconc hdy hlip_gy_x hlip_gy_y
          (hmeas t).1 (hmeas t).2.2 (hL2 t).1 (hL2 (t + 1)).1 (hL2 t).2.2 (horacle.2 t).2.1
          (hy_mem t) (horacle.2 t).2.2.2.1 (horacle.integral_sq_sub_y_le t)
          (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [hy_eq (t + 1) ω, hy_eq t ω, pdadaSeq_succ_y])
        have hdx : ∫ ω, ‖x t ω - x (t + 1) ω‖ ^ 2 ∂P ≤
            η_x ^ 2 * c_u ^ 2 * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by
          have hm := integral_mono
            (((hL2 t).1.sub (hL2 (t + 1)).1).integrable_norm_pow (by norm_num))
            (((hL2 (t + 1)).2.1.integrable_norm_pow (by norm_num)).const_mul (η_x ^ 2 * c_u ^ 2))
            fun ω ↦ by
              change ‖x t ω - x (t + 1) ω‖ ^ 2 ≤ η_x ^ 2 * c_u ^ 2 * ‖v (t + 1) ω‖ ^ 2
              rw [norm_sub_rev, hx_eq (t + 1) ω, hx_eq t ω, hv_eq (t + 1) ω]
              exact norm_pdadaSeq_x_succ_sub_sq_le _ _ _ _ _ _ _ _ _
                (hs_bd.isAdaptiveScalingBound ω) t
          rwa [integral_const_mul] at hm
        have hmul := mul_le_mul_of_nonneg_left hdx
          (show 0 ≤ 4 * (L_f / lam) ^ 2 / (η_y * lam) by positivity)
        linarith
      have h1 := sum_le_of_one_step_geom_decay
        (a := fun t ↦ ∫ ω, ‖y t ω - argmaxMap f Y (x t ω)‖ ^ 2 ∂P)
        (half_pos (mul_pos hηy_pos hlam)) (integral_nonneg fun _ ↦ sq_nonneg _) hstep
      have h2 := sum_succ_le_of_one_step_geom_decay
        (a := fun t ↦ ∫ ω, ‖y t ω - argmaxMap f Y (x t ω)‖ ^ 2 ∂P)
        (half_pos (mul_pos hηy_pos hlam)) hα_le1
        (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _) hstep
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, ← Finset.mul_sum] at h1 h2
      have hrew : (∫ ω, ‖y 0 ω - argmaxMap f Y (x 0 ω)‖ ^ 2 ∂P) / (η_y * lam / 2) +
          1 / (η_y * lam / 2) * (((T : ℝ) + 1) * (2 * η_y ^ 2 * σ ^ 2) +
            4 * (L_f / lam) ^ 2 / (η_y * lam) * (η_x ^ 2 * c_u ^ 2 *
              ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P)) =
          2 * 1 * (∫ ω, ‖y 0 ω - argmaxMap f Y (x 0 ω)‖ ^ 2 ∂P) / (η_y * lam) +
            4 * 1 * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
            8 * 1 ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2) *
              ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by
        field_simp [hηy_pos.ne', hlam.ne']; ring
      exact ⟨h1.trans_eq hrew, h2.trans_eq hrew⟩
  exact pdada_convergence_core (yStar := fun t ω ↦ argmaxMap f Y (x t ω)) (mm := 1) hF hL_F hF_eq
    (fun x' ↦ Optimization.bddAbove_image_of_strongConcaveOn (hcont_f x') (hconc x') hlam)
    hF_min hΔF hlam hL_f hσ hε one_pos hdx hlip_gx_x hlip_gx_y hs_bd hs_meas hx₀_meas hv₀_meas
    hy₀_meas hOx_meas hOy_meas hx₀_L2 hv₀_L2 hy₀_L2 hseq horacle
    (fun t ω ↦ (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont_f (x t ω)).1.1)
    (fun t ω ↦ (argmaxMap_stronglyConcave hYne hYcl hlam hconc hcont_f (x t ω)).1.2)
    (fun t ↦ memLp_argmaxMap_stronglyConcave hYne hYcl hlam hL_f.le hconc hdy hlip_gy_x (hL2 t).1)
    hγ_pos hγ_le hηy_pos (by simpa only [mul_one] using hηy_le.trans (min_le_left _ _))
    hηx_pos (by simpa only [mul_one] using hηx_le) (by simpa only [mul_one] using hT) hdual

/-- **Primal–Dual Adaptive convergence (concave dual-side PL case):** on `Y = Set.univ`, proves
the average squared envelope gradient norm bound `≤ ε ^ 2`, combined primal-dual projected
tracking error bound `≤ 5 * ε ^ 2`, and uniform randomized-iterate `ε`-stationarity. -/
theorem pdada_dualSidePL_convergence {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → ℝ}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {L_F L_f lam c_l c_u σ ε γ η_y η_x F_min Δ_F : ℝ} {T : ℕ}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {s Ox x v : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Oy y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hL_F : 0 < L_F)
    (hF_eq : ∀ x', F x' = sSup (Set.range (f x'))) (hF_min : ∀ x', F_min ≤ F x')
    (hΔF : ∫ ω, F (x₀ ω) ∂P - F_min ≤ Δ_F) (hL_f : 0 < L_f) (hσ : 0 < σ) (hε : 0 < ε)
    (hconc : ∀ x', ConcaveOn ℝ Set.univ (f x'))
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip_gx_x : ∀ x₁ x₂ y', ‖gx x₁ y' - gx x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gx_y : ∀ x' y₁ y₂, ‖gx x' y₁ - gx x' y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hlip_gy_x : ∀ x₁ x₂ y', ‖gy x₁ y' - gy x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖)
    (hlip_gy_y : ∀ x' y₁ y₂, ‖gy x' y₁ - gy x' y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hpl : ∀ x', TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x')))
      (fun y' ↦ -f x' y') (fun y' ↦ -gy x' y'))
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀)
    (hOx_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Ox t))
    (hOy_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Oy t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hy₀_L2 : MemLp y₀ 2 P)
    (hseq : ∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq Set.univ (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
      (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t)
    (horacle : IsFilteredMinMaxOracle P ℱ gx gy x Ox y Oy σ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ min (c_l * ε ^ 2 / (40 * c_u * σ ^ 2)) 1)
    (hηy_pos : 0 < η_y)
    (hηy_le : η_y ≤ min (c_l * lam * ε ^ 2 / (800 * c_u * L_f ^ 2 * σ ^ 2))
      (lam / (2 * L_f ^ 2)))
    (hηx_pos : 0 < η_x)
    (hηx_le : η_x ≤ min (Real.sqrt (c_l / c_u ^ 3) *
      min (η_y * lam / (96 * L_f * (L_f / lam))) (γ / (8 * L_F))) (c_l / (2 * L_F * c_u ^ 2)))
    (hT : max (10 * Δ_F / (η_x * c_l * ε ^ 2))
      (max (10 * c_u * (∫ ω, ‖v 1 ω - gradF (x 0 ω)‖ ^ 2 ∂P) / (γ * c_l * ε ^ 2))
        (400 * c_u * L_f ^ 2 * (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂P) /
          (c_l * η_y * lam * ε ^ 2))) ≤ (T : ℝ) + 1) :
    ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) ≤ ε ^ 2 ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
        ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
          L_f ^ 2 * ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2) ∂P) ≤ 5 * ε ^ 2 ∧
      IsEpsStationary
        (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T)))
        gradF (fun p : Ω × Fin (T + 1) ↦ x p.2 p.1) ε := by
  have hlam : 0 < lam := (hpl 0).pos
  obtain ⟨hx_eq, hv_eq, hy_eq, hmeas, hL2⟩ := pdadaSeq_meas_and_memLp hx₀_meas hv₀_meas hy₀_meas
    hs_meas hOx_meas hOy_meas hx₀_L2 hv₀_L2 hy₀_L2 hs_bd (fun k ↦ (horacle.2 k).1)
    (fun k ↦ (horacle.2 k).2.1) hseq
  have hdual :
      (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2 ∂P ≤
        2 * 2 * (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂P) / (η_y * lam) +
          4 * 2 * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
          (8 * 2 ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
            ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P) ∧
      (∑ t ∈ Finset.range (T + 1), ∫ ω, ‖y (t + 1) ω - yProj f (x (t + 1) ω) (y (t + 1) ω)‖ ^ 2 ∂P ≤
        2 * 2 * (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂P) / (η_y * lam) +
          4 * 2 * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
          (8 * 2 ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2)) *
            ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P) := by
    by_cases hall : ∀ x' y', IsMaxOn (f x') Set.univ y'
    · have h0 : ∀ t, ∫ ω, ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2 ∂P = 0 := fun t ↦ by
        have hp : ∀ ω, ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2 = 0 := fun ω ↦ by
          rw [yProj_def, Optimization.metricProj_eq_self (Set.mem_ofPred.2 (hall _ _)),
            sub_self, norm_zero, zero_pow two_ne_zero]
        simp only [hp, integral_zero]
      simp only [h0, Finset.sum_const_zero]
      have hSV_nn : 0 ≤ ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hc_u : 0 ≤ c_u := hs_bd.1.le.trans hs_bd.2.1
      exact ⟨by positivity, by positivity⟩
    · have hlam_le := lam_le_Lf_of_dualPL_not_const hL_f.le hconc hdy hlip_gy_y hpl hall
      have hα_le1 : η_y * lam / 4 ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right (hηy_le.trans (min_le_right _ _)) hlam.le
        have hdiv : lam / (2 * L_f ^ 2) * lam = (lam / L_f) ^ 2 / 2 := by ring
        nlinarith [(div_le_one hL_f).mpr hlam_le, div_nonneg hlam.le hL_f.le]
      have hstep : ∀ t ≤ T, ∫ ω, ‖y (t + 1) ω - yProj f (x (t + 1) ω) (y (t + 1) ω)‖ ^ 2 ∂P ≤
          (1 - η_y * lam / 4) * ∫ ω, ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2 ∂P +
            (2 * η_y ^ 2 * σ ^ 2 + (8 * (L_f / lam) ^ 2 / (η_y * lam)) *
              (η_x ^ 2 * c_u ^ 2 * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P)) := fun t _ ↦ by
        have hd := integral_pdada_dual_pl_step_le (y_next := y (t + 1)) hL_f.le hηy_pos
          (hηy_le.trans (min_le_right _ _)) hconc hdy hlip_gy_x hlip_gy_y hpl
          (hmeas t).1 (hmeas t).2.2 (hL2 t).1 (hL2 (t + 1)).1 (hL2 t).2.2 (horacle.2 t).2.1
          (horacle.2 t).2.2.2.1 (horacle.integral_sq_sub_y_le t)
          (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [hy_eq (t + 1) ω, hy_eq t ω, pdadaSeq_succ_y,
              Optimization.metricProj_eq_self (mem_univ _)])
        have hdx : ∫ ω, ‖x t ω - x (t + 1) ω‖ ^ 2 ∂P ≤
            η_x ^ 2 * c_u ^ 2 * ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by
          have hm := integral_mono
            (((hL2 t).1.sub (hL2 (t + 1)).1).integrable_norm_pow (by norm_num))
            (((hL2 (t + 1)).2.1.integrable_norm_pow (by norm_num)).const_mul (η_x ^ 2 * c_u ^ 2))
            fun ω ↦ by
              change ‖x t ω - x (t + 1) ω‖ ^ 2 ≤ η_x ^ 2 * c_u ^ 2 * ‖v (t + 1) ω‖ ^ 2
              rw [norm_sub_rev, hx_eq (t + 1) ω, hx_eq t ω, hv_eq (t + 1) ω]
              exact norm_pdadaSeq_x_succ_sub_sq_le _ _ _ _ _ _ _ _ _
                (hs_bd.isAdaptiveScalingBound ω) t
          rwa [integral_const_mul] at hm
        have hmul := mul_le_mul_of_nonneg_left hdx
          (show 0 ≤ 8 * (L_f / lam) ^ 2 / (η_y * lam) by positivity)
        linarith
      have h1 := sum_le_of_one_step_geom_decay
        (a := fun t ↦ ∫ ω, ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2 ∂P)
        (div_pos (mul_pos hηy_pos hlam) (by norm_num))
        (integral_nonneg fun _ ↦ sq_nonneg _) hstep
      have h2 := sum_succ_le_of_one_step_geom_decay
        (a := fun t ↦ ∫ ω, ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2 ∂P)
        (div_pos (mul_pos hηy_pos hlam) (by norm_num)) hα_le1
        (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _) hstep
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, ← Finset.mul_sum] at h1 h2
      have hrew : (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂P) / (η_y * lam / 4) +
          1 / (η_y * lam / 4) * (((T : ℝ) + 1) * (2 * η_y ^ 2 * σ ^ 2) +
            8 * (L_f / lam) ^ 2 / (η_y * lam) * (η_x ^ 2 * c_u ^ 2 *
              ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P)) =
          2 * 2 * (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂P) / (η_y * lam) +
            4 * 2 * η_y * σ ^ 2 * ((T : ℝ) + 1) / lam +
            8 * 2 ^ 2 * (L_f / lam) ^ 2 * η_x ^ 2 * c_u ^ 2 / (η_y ^ 2 * lam ^ 2) *
              ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖v (t + 1) ω‖ ^ 2 ∂P := by
        field_simp [hηy_pos.ne', hlam.ne']; ring
      exact ⟨h1.trans_eq hrew, h2.trans_eq hrew⟩
  have hbdd : ∀ x', BddAbove (f x' '' Set.univ) := fun x' ↦ by
    rw [Set.image_univ]
    obtain ⟨z, hz⟩ := nonempty_isMaxOn_of_isPolyakLojasiewicz_neg (hdy x') (hpl x')
    exact ⟨f x' z, by rintro _ ⟨w, rfl⟩; exact hz (mem_univ w)⟩
  exact pdada_convergence_core (Y := Set.univ)
    (yStar := fun t ω ↦ yProj f (x t ω) (y t ω)) (mm := 2)
    hF hL_F (fun x' ↦ by rw [Set.image_univ]; exact hF_eq x') hbdd hF_min hΔF hlam hL_f hσ hε
    two_pos hdx hlip_gx_x hlip_gx_y hs_bd hs_meas hx₀_meas hv₀_meas hy₀_meas hOx_meas hOy_meas
    hx₀_L2 hv₀_L2 hy₀_L2 hseq horacle (fun _ _ ↦ mem_univ _)
    (fun t ω ↦ isMaxOn_yProj (hconc (x t ω)) (hdy (x t ω)) (hpl (x t ω)) (y t ω))
    (fun t ↦ memLp_yProj hL_f.le hconc hdy hlip_gy_x hpl (hL2 t).1 (hL2 t).2.2)
    hγ_pos hγ_le hηy_pos
    (by
      have h1 := hηy_le.trans (min_le_left _ _)
      rwa [show (800 : ℝ) * c_u * L_f ^ 2 * σ ^ 2 = 400 * 2 * c_u * L_f ^ 2 * σ ^ 2 by ring] at h1)
    hηx_pos
    (by rwa [show (96 : ℝ) * L_f * (L_f / lam) = 48 * 2 * L_f * (L_f / lam) by ring] at hηx_le)
    (by rwa [show (400 : ℝ) * c_u * L_f ^ 2 * (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂P) =
      200 * 2 * c_u * L_f ^ 2 * (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂P) by ring] at hT)
    hdual

/-- **Explicit `O(κ ^ 3 / ε ^ 4)` sample complexity scaling:** for `κ = L_f / lam ≥ 1`, envelope
smoothness `L_F ≤ 2 * L_f * κ`, and `ε ^ 2 ≤ 40 * σ ^ 2`, choosing `γ = Θ(ε ^ 2)`,
`η_y = Θ(ε ^ 2 / κ)`, and `η_x = Θ(ε ^ 2 / κ ^ 3)` satisfies all step-size bounds of
`pdada_stronglyConcave_convergence` with `(T : ℝ) + 1 ≤ C * κ ^ 3 / ε ^ 4 + 1`. -/
theorem pdada_stronglyConcave_complexity_scaling
    {c_l c_u σ lam L_f L_F Δ_F Δ_x0 δ_y0 ε : ℝ}
    (hc_l : 0 < c_l) (hlu : c_l ≤ c_u) (hσ : 0 < σ) (hlam : 0 < lam) (hlam_le : lam ≤ L_f)
    (hL_F : 0 < L_F) (hL_F_le : L_F ≤ 2 * L_f * (L_f / lam))
    (hΔF : 0 ≤ Δ_F) (hΔx0 : 0 ≤ Δ_x0) (hδy0 : 0 ≤ δ_y0) (hε : 0 < ε)
    (hε_small : ε ^ 2 ≤ 40 * σ ^ 2) :
    let κ := L_f / lam
    let γ := c_l * ε ^ 2 / (40 * c_u * σ ^ 2)
    let η_y := c_l * lam * ε ^ 2 / (400 * c_u * L_f ^ 2 * σ ^ 2)
    let η_x := Real.sqrt (c_l / c_u ^ 3) * (η_y * lam / (48 * L_f * κ))
    let C := max (192000 * c_u * L_f * σ ^ 2 * Δ_F / (c_l ^ 2 * Real.sqrt (c_l / c_u ^ 3)))
      (max (400 * c_u ^ 2 * σ ^ 2 * Δ_x0 / c_l ^ 2)
        (80000 * c_u ^ 2 * L_f ^ 2 * σ ^ 2 * δ_y0 / c_l ^ 2))
    0 < γ ∧ γ ≤ min (c_l * ε ^ 2 / (40 * c_u * σ ^ 2)) 1 ∧
      0 < η_y ∧ η_y ≤ min (c_l * lam * ε ^ 2 / (400 * c_u * L_f ^ 2 * σ ^ 2)) (lam / L_f ^ 2) ∧
      0 < η_x ∧ η_x ≤ min (Real.sqrt (c_l / c_u ^ 3) *
        min (η_y * lam / (48 * L_f * κ)) (γ / (8 * L_F))) (c_l / (2 * L_F * c_u ^ 2)) ∧
      ∃ T : ℕ, max (10 * Δ_F / (η_x * c_l * ε ^ 2))
        (max (10 * c_u * Δ_x0 / (γ * c_l * ε ^ 2))
          (200 * c_u * L_f ^ 2 * δ_y0 / (c_l * η_y * lam * ε ^ 2))) ≤ (T : ℝ) + 1 ∧
        (T : ℝ) + 1 ≤ C * κ ^ 3 / ε ^ 4 + 1 := by
  intro κ γ η_y η_x C
  have hc_u : 0 < c_u := hc_l.trans_le hlu; have hL_f : 0 < L_f := hlam.trans_le hlam_le
  have hκ1 : 1 ≤ κ := (one_le_div hlam).mpr hlam_le; have hκ : 0 < κ := zero_lt_one.trans_le hκ1
  have hκ_le3 : κ ≤ κ ^ 3 := by nlinarith [sq_nonneg κ]
  have h1_le3 : 1 ≤ κ ^ 3 := hκ1.trans hκ_le3
  have hκ2_le3 : κ ^ 2 ≤ κ ^ 3 := by nlinarith [sq_nonneg κ]
  set r : ℝ := Real.sqrt (c_l / c_u ^ 3); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrat : c_l / c_u ≤ 1 := (div_le_one hc_u).mpr hlu
  have hγ_rat : γ ≤ c_l / c_u := by
    rw [show γ = (c_l / c_u) * (ε ^ 2 / (40 * σ ^ 2)) by dsimp only [γ]; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hε_small)
  have hηy_lam : η_y ≤ lam / L_f ^ 2 := by
    rw [show η_y = (lam / L_f ^ 2) * ((c_l / c_u) * (ε ^ 2 / (400 * σ ^ 2))) by
      dsimp only [η_y]; ring]
    have h2 : ε ^ 2 / (400 * σ ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [sq_nonneg σ])
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (by positivity) h2).trans hrat)
  have hbranch : η_y * lam / (48 * L_f * κ) ≤ γ / (8 * L_F) := by
    have hLF' : L_F ≤ 2 * L_f * κ := hL_F_le
    have hden : 320 * L_F ≤ 19200 * L_f * κ ^ 3 := by nlinarith
    rw [show η_y * lam / (48 * L_f * κ) = c_l * ε ^ 2 / (c_u * σ ^ 2 * (19200 * L_f * κ ^ 3)) by
        dsimp only [η_y, κ]; field_simp [hc_u.ne', hL_f.ne', hσ.ne', hlam.ne']; ring,
      show γ / (8 * L_F) = c_l * ε ^ 2 / (c_u * σ ^ 2 * (320 * L_F)) by
        dsimp only [γ]; field_simp [hc_u.ne', hσ.ne', hL_F.ne']; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hden (by positivity))
  have hηx_sm : η_x ≤ c_l / (2 * L_F * c_u ^ 2) := by
    have h1 : η_x ≤ r * ((c_l / c_u) / (8 * L_F)) :=
      (mul_le_mul_of_nonneg_left hbranch hr.le).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hγ_rat (by positivity)) hr.le)
    have hsq : (r * (c_l / c_u)) ^ 2 ≤ (c_l / c_u ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [show c_l / c_u ^ 3 * (c_l / c_u) ^ 2 = (c_l / c_u) * (c_l / c_u ^ 2) ^ 2 by
        field_simp [hc_u.ne']]
      exact mul_le_of_le_one_left (by positivity) hrat
    have hr_le : r * (c_l / c_u) ≤ c_l / c_u ^ 2 := by
      nlinarith [mul_nonneg hr.le (div_nonneg hc_l.le hc_u.le), div_nonneg hc_l.le (sq_nonneg c_u)]
    have h2 : r * ((c_l / c_u) / (8 * L_F)) ≤ c_l / (8 * L_F * c_u ^ 2) := by
      rw [← mul_div_assoc, show c_l / (8 * L_F * c_u ^ 2) = (c_l / c_u ^ 2) / (8 * L_F) by ring]
      exact div_le_div_of_nonneg_right hr_le (by positivity)
    have h3 : c_l / (8 * L_F * c_u ^ 2) ≤ c_l / (2 * L_F * c_u ^ 2) :=
      div_le_div_of_nonneg_left hc_l.le (by positivity) (by nlinarith [sq_nonneg c_u])
    linarith
  refine ⟨by positivity, le_min le_rfl (hγ_rat.trans hrat), by positivity, le_min le_rfl hηy_lam,
    by positivity, le_min (mul_le_mul_of_nonneg_left (le_min le_rfl hbranch) hr.le) hηx_sm, ?_⟩
  set B1 := 10 * Δ_F / (η_x * c_l * ε ^ 2); set B2 := 10 * c_u * Δ_x0 / (γ * c_l * ε ^ 2)
  set B3 := 200 * c_u * L_f ^ 2 * δ_y0 / (c_l * η_y * lam * ε ^ 2)
  set B := max B1 (max B2 B3)
  have hB1 : B1 ≤ C * κ ^ 3 / ε ^ 4 := by
    rw [show B1 = (192000 * c_u * L_f * σ ^ 2 * Δ_F / (c_l ^ 2 * r)) * κ ^ 3 / ε ^ 4 by
      dsimp only [B1, η_x, η_y, κ]
      field_simp [hr.ne', hc_l.ne', hc_u.ne', hL_f.ne', hlam.ne', hσ.ne', hε.ne']; ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  have hB2 : B2 ≤ C * κ ^ 3 / ε ^ 4 := by
    rw [show B2 = (400 * c_u ^ 2 * σ ^ 2 * Δ_x0 / c_l ^ 2) * 1 / ε ^ 4 by
      dsimp only [B2, γ]; field_simp [hc_l.ne', hc_u.ne', hσ.ne', hε.ne']; ring]
    have hC2 : 400 * c_u ^ 2 * σ ^ 2 * Δ_x0 / c_l ^ 2 ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hnn : 0 ≤ 400 * c_u ^ 2 * σ ^ 2 * Δ_x0 / c_l ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hB3 : B3 ≤ C * κ ^ 3 / ε ^ 4 := by
    rw [show B3 = (80000 * c_u ^ 2 * L_f ^ 2 * σ ^ 2 * δ_y0 / c_l ^ 2) * κ ^ 2 / ε ^ 4 by
      dsimp only [B3, η_y, κ]
      field_simp [hc_l.ne', hc_u.ne', hL_f.ne', hlam.ne', hσ.ne', hε.ne']; ring]
    have hC3 : 80000 * c_u ^ 2 * L_f ^ 2 * σ ^ 2 * δ_y0 / c_l ^ 2 ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hnn : 0 ≤ 80000 * c_u ^ 2 * L_f ^ 2 * σ ^ 2 * δ_y0 / c_l ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hB_le : B ≤ C * κ ^ 3 / ε ^ 4 := max_le hB1 (max_le hB2 hB3)
  have hB_nn : 0 ≤ B := le_trans (by dsimp only [B1]; positivity) (le_max_left _ _)
  exact ⟨Nat.floor B, (Nat.lt_floor_add_one B).le, by linarith [Nat.floor_le hB_nn]⟩

end ConvergenceTheorems

/-! ### Errata Counterexamples and Concrete 2D Intended-Domain Witnesses -/

section CounterexamplesAndWitnesses

private def topFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private def detPdadaSeq {d d' : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d')))
    (gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d))
    (gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d'))
    (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin d'))
    (β η_x η_y : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')
  | 0 => (x₀, v₀, y₀)
  | t + 1 =>
    let p := detPdadaSeq Y gx gy x₀ v₀ y₀ β η_x η_y s t
    let vNext := β • p.2.1 + (1 - β) • gx p.1 p.2.2
    (p.1 - η_x • hadamard (s t) vNext, vNext,
      Optimization.metricProj Y (p.2.2 + η_y • gy p.1 p.2.2))

private lemma detPdadaSeq_eq_pdadaSeq {d d' : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d')))
    (gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d))
    (gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d'))
    (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin d'))
    (β η_x η_y : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let det := detPdadaSeq Y gx gy x₀ v₀ y₀ β η_x η_y s
    det t = pdadaSeq Y x₀ v₀ y₀ β η_x η_y s
      (fun k ↦ gx (det k).1 (det k).2.2) (fun k ↦ gy (det k).1 (det k).2.2) t := by
  induction t with | zero => rfl | succ t ih => simp only [detPdadaSeq, pdadaSeq_succ, ih]

private lemma isFilteredMinMaxOracle_dirac_exact {d d' : ℕ}
    {gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {x : ℕ → Unit → EuclideanSpace ℝ (Fin d)} {y : ℕ → Unit → EuclideanSpace ℝ (Fin d')}
    {σ : ℝ} (hσ : 0 ≤ σ) :
    IsFilteredMinMaxOracle (Measure.dirac ()) topFiltration gx gy x
      (fun t ω ↦ gx (x t ω) (y t ω)) y (fun t ω ↦ gy (x t ω) (y t ω)) σ := by
  refine ⟨hσ, fun t ↦ ?_⟩
  have hcx_eq : (fun ω : Unit ↦ gx (x t ω) (y t ω)) = fun _ ↦ gx (x t ()) (y t ()) :=
    funext fun () ↦ rfl
  have hcy_eq : (fun ω : Unit ↦ gy (x t ω) (y t ω)) = fun _ ↦ gy (x t ()) (y t ()) :=
    funext fun () ↦ rfl
  have hcx : (Measure.dirac ())[fun ω ↦ gx (x t ω) (y t ω) | topFiltration t] =
      fun ω ↦ gx (x t ω) (y t ω) := by
    rw [hcx_eq]
    exact condExp_of_stronglyMeasurable (topFiltration.le t)
      stronglyMeasurable_const (integrable_const _)
  have hcy : (Measure.dirac ())[fun ω ↦ gy (x t ω) (y t ω) | topFiltration t] =
      fun ω ↦ gy (x t ω) (y t ω) := by
    rw [hcy_eq]
    exact condExp_of_stronglyMeasurable (topFiltration.le t)
      stronglyMeasurable_const (integrable_const _)
  have h0 : (Measure.dirac ())[fun _ : Unit ↦ (0 : ℝ) | topFiltration t] = fun _ ↦ (0 : ℝ) :=
    condExp_of_stronglyMeasurable (topFiltration.le t)
      stronglyMeasurable_const (integrable_const _)
  refine ⟨by dsimp only; rw [hcx_eq]; exact memLp_const _,
    by dsimp only; rw [hcy_eq]; exact memLp_const _,
    Filter.EventuallyEq.of_eq hcx, Filter.EventuallyEq.of_eq hcy, ?_, ?_⟩
  · simp only [sub_self, norm_zero, zero_pow two_ne_zero, h0]
    exact Eventually.of_forall fun _ ↦ sq_nonneg σ
  · simp only [sub_self, norm_zero, zero_pow two_ne_zero, h0]
    exact Eventually.of_forall fun _ ↦ sq_nonneg σ

private lemma coupled_quad_props {d : ℕ} :
    (∀ x : EuclideanSpace ℝ (Fin d),
      StrongConcaveOn Set.univ (1 : ℝ) (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y⟫ - ‖y‖ ^ 2 / 2)) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, y⟫ - ‖y‖ ^ 2 / 2) (innerSL ℝ y) x) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪x, z⟫ - ‖z‖ ^ 2 / 2)
        (innerSL ℝ (x - y)) y) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      argmaxMap (fun z y : EuclideanSpace ℝ (Fin d) ↦ ⟪z, y⟫ - ‖y‖ ^ 2 / 2) Set.univ x = x ∧
      sSup ((fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y⟫ - ‖y‖ ^ 2 / 2) '' Set.univ) =
        ‖x‖ ^ 2 / 2) := by
  have hsc : ∀ x : EuclideanSpace ℝ (Fin d),
      StrongConcaveOn Set.univ (1 : ℝ) (fun y ↦ ⟪x, y⟫ - ‖y‖ ^ 2 / 2) := fun x ↦ by
    rw [strongConcaveOn_iff_convex]
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y⟫ - ‖y‖ ^ 2 / 2 + 1 / 2 * ‖y‖ ^ 2) =
      fun y ↦ ⟪x, y⟫ from funext fun y ↦ by ring]
    exact ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right, le_rfl]⟩
  have hdx : ∀ x y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun z ↦ ⟪z, y⟫ - ‖y‖ ^ 2 / 2) (innerSL ℝ y) x := fun x y ↦ by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪y, z⟫) (innerSL ℝ y) x :=
      (innerSL ℝ y).hasFDerivAt
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪y, z⟫) = fun z ↦ ⟪z, y⟫ from
      funext fun z ↦ real_inner_comm z y] at hlin
    exact hlin.sub_const _
  have hdy : ∀ x y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun z ↦ ⟪x, z⟫ - ‖z‖ ^ 2 / 2) (innerSL ℝ (x - y)) y := fun x y ↦
    (((innerSL ℝ x).hasFDerivAt).sub
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt y)).congr_fderiv (by ext w; simp)
  refine ⟨hsc, hdx, hdy, fun x ↦ ?_⟩
  have hmax : IsMaxOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪x, y⟫ - ‖y‖ ^ 2 / 2) Set.univ x := by
    intro y _
    have hexp : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 := by
      simpa only [real_inner_comm y x] using norm_sub_sq_real y x
    change ⟪x, y⟫ - ‖y‖ ^ 2 / 2 ≤ ⟪x, x⟫ - ‖x‖ ^ 2 / 2
    rw [real_inner_self_eq_norm_sq]; linarith [sq_nonneg ‖y - x‖]
  have hcont : ∀ z : EuclideanSpace ℝ (Fin d),
      ContinuousOn (fun y ↦ ⟪z, y⟫ - ‖y‖ ^ 2 / 2) Set.univ := fun z ↦
    (continuous_iff_continuousAt.2 fun y ↦ (hdy z y).continuousAt).continuousOn
  exact ⟨((argmaxMap_stronglyConcave Set.univ_nonempty isClosed_univ one_pos hsc hcont x).2 x
    (Set.mem_univ x) hmax).symm, by
    rw [Optimization.sSup_image_eq_of_isMaxOn (Set.mem_univ x) hmax, real_inner_self_eq_norm_sq]
    ring⟩

/-- **Erratum counterexample for the dual step-size condition `η_y ≤ lam`:** on
`EuclideanSpace ℝ (Fin 1)` with `f x y = -‖y‖ ^ 2` (`lam = L_f = 2`, `κ = 1`, `σ = 0`), setting
`η_y = 2 ≤ lam` violates the dual tracking contraction inequality (`9 > -1`). -/
theorem exists_lem03_1_large_eta_y_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (lam L_f η_y σ : ℝ) (x_curr x_next y_curr y_next Oy_curr : Unit → EuclideanSpace ℝ (Fin 1)),
      0 < lam ∧ 0 < L_f ∧ 0 ≤ σ ∧ 0 < η_y ∧ η_y ≤ lam ∧
      (∀ x, StrongConcaveOn Set.univ lam (f x)) ∧
      (∀ x y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y) ∧
      (∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L_f * ‖x₁ - x₂‖) ∧
      (∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ L_f * ‖y₁ - y₂‖) ∧
      (∀ ω, y_next ω = Optimization.metricProj Set.univ (y_curr ω + η_y • Oy_curr ω)) ∧
      (∀ ω, Oy_curr ω = gy (x_curr ω) (y_curr ω)) ∧
      ¬ (∫ ω, ‖y_next ω - argmaxMap f Set.univ (x_next ω)‖ ^ 2 ∂(Measure.dirac ()) ≤
        (1 - η_y * lam / 2) * ∫ ω, ‖y_curr ω - argmaxMap f Set.univ (x_curr ω)‖ ^ 2 ∂
            (Measure.dirac ()) + 2 * η_y ^ 2 * σ ^ 2 +
          (4 * (L_f / lam) ^ 2 / (η_y * lam)) *
            ∫ ω, ‖x_curr ω - x_next ω‖ ^ 2 ∂(Measure.dirac ())) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ -(‖y‖ ^ 2)
  let gy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ y ↦ (-2 : ℝ) • y
  let y₀ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have hsc : ∀ x : EuclideanSpace ℝ (Fin 1), StrongConcaveOn Set.univ (2 : ℝ) (f x) := fun _ ↦ by
    rw [strongConcaveOn_iff_convex,
      show (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(‖y‖ ^ 2) + 2 / 2 * ‖y‖ ^ 2) = fun _ ↦ 0 from
        funext fun y ↦ by ring]
    exact concaveOn_const 0 convex_univ
  refine ⟨f, gy, 2, 2, 2, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ y₀,
    fun _ ↦ y₀ + (2 : ℝ) • gy 0 y₀, fun _ ↦ gy 0 y₀,
    by norm_num, by norm_num, le_rfl, by norm_num, le_rfl, hsc, ?_, ?_, ?_, ?_, fun _ ↦ rfl, ?_⟩
  · intro _ y
    have hd := (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt y
    refine ((hd.const_smul (-2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [f, Pi.smul_apply, smul_eq_mul]; ring)).congr_fderiv (by ext w; simp [gy])
  · intro x₁ x₂ y; simp [gy]
  · intro _ y₁ y₂
    rw [show gy 0 y₁ - gy 0 y₂ = (-2 : ℝ) • (y₁ - y₂) by simp only [gy]; module,
      norm_smul, Real.norm_eq_abs]; norm_num
  · intro _; rw [Optimization.metricProj_eq_self (Set.mem_univ _)]
  · have hmax : IsMaxOn (f 0) Set.univ 0 := fun y _ ↦ by
      change -(‖y‖ ^ 2) ≤ -(‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2)
      simp only [norm_zero, zero_pow two_ne_zero, neg_zero, neg_nonpos]; exact sq_nonneg _
    have harg0 : argmaxMap f Set.univ (0 : EuclideanSpace ℝ (Fin 1)) = 0 :=
      ((argmaxMap_stronglyConcave Set.univ_nonempty isClosed_univ (by norm_num) hsc
        (fun _ ↦ by fun_prop) 0).2 0 (Set.mem_univ 0) hmax).symm
    have hyn : y₀ + (2 : ℝ) • gy 0 y₀ = (-3 : ℝ) • y₀ := by simp only [gy]; module
    have hy₀_sq : ‖y₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [y₀]
    rw [integral_dirac, integral_dirac, integral_dirac, harg0, hyn, sub_zero, sub_zero, sub_self,
      norm_zero, zero_pow two_ne_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hy₀_sq]
    norm_num

/-- **Erratum counterexample for omitting `E[δ_{y,0}]` from the iteration lower bound:** on
`EuclideanSpace ℝ (Fin 1)` with `f x y = ⟪x, y⟫ - ‖y‖ ^ 2 / 2` (`Δ_F = 0`, `Δ_{x,0} = 0`), a large
initial dual error `y₀` satisfies all hypotheses with the un-repaired `T` bound lacking `E[δ_{y,0}]`
yet violates both convergence bounds simultaneously. -/
theorem exists_thm4_missing_delta_y0_counterexample :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gx gy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L_F L_f lam c_l c_u σ ε γ η_y η_x F_min Δ_F : ℝ) (T : ℕ)
      (x₀ v₀ y₀ : Unit → EuclideanSpace ℝ (Fin 1))
      (s Ox Oy x v y : ℕ → Unit → EuclideanSpace ℝ (Fin 1)),
      TauCeti.HasLipschitzGrad L_F F gradF ∧ 0 < L_F ∧
      (∀ x', F x' = sSup (f x' '' Set.univ)) ∧ (∀ x', F_min ≤ F x') ∧
      (∫ ω, F (x₀ ω) ∂(Measure.dirac ()) - F_min ≤ Δ_F) ∧
      0 < lam ∧ 0 < L_f ∧ 0 < σ ∧ 0 < ε ∧ (∀ x', StrongConcaveOn Set.univ lam (f x')) ∧
      (∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x') ∧
      (∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y') ∧
      (∀ x₁ x₂ y', ‖gx x₁ y' - gx x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖) ∧
      (∀ x' y₁ y₂, ‖gx x' y₁ - gx x' y₂‖ ≤ L_f * ‖y₁ - y₂‖) ∧
      (∀ x₁ x₂ y', ‖gy x₁ y' - gy x₂ y'‖ ≤ L_f * ‖x₁ - x₂‖) ∧
      (∀ x' y₁ y₂, ‖gy x' y₁ - gy x' y₂‖ ≤ L_f * ‖y₁ - y₂‖) ∧
      IsStochasticAdaptiveBound s c_l c_u ∧
      (∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq Set.univ (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t) ∧
      IsFilteredMinMaxOracle (Measure.dirac ()) ℱ gx gy x Ox y Oy σ ∧
      0 < γ ∧ γ ≤ min (c_l * ε ^ 2 / (40 * c_u * σ ^ 2)) 1 ∧
      0 < η_y ∧ η_y ≤ min (c_l * lam * ε ^ 2 / (400 * c_u * L_f ^ 2 * σ ^ 2)) (lam / L_f ^ 2) ∧
      0 < η_x ∧ η_x ≤ min (Real.sqrt (c_l / c_u ^ 3) *
        min (η_y * lam / (48 * L_f * (L_f / lam))) (γ / (8 * L_F))) (c_l / (2 * L_F * c_u ^ 2)) ∧
      max (10 * Δ_F / (η_x * c_l * ε ^ 2))
        (max (10 * c_u * (∫ ω, ‖v 1 ω - gradF (x 0 ω)‖ ^ 2 ∂(Measure.dirac ())) / (γ * c_l * ε ^ 2))
          (200 * c_u * L_f ^ 2 / (c_l * η_y * lam * ε ^ 2))) ≤ (T : ℝ) + 1 ∧
      ¬ (((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
          ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂(Measure.dirac ())) ≤ ε ^ 2) ∧
      ¬ (((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
          ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
            L_f ^ 2 * ‖y t ω - argmaxMap f Set.univ (x t ω)‖ ^ 2) ∂(Measure.dirac ())) ≤
          5 * ε ^ 2) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z w ↦ ⟪z, w⟫ - ‖w‖ ^ 2 / 2
  let gx : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ w ↦ w
  let gy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z w ↦ z - w
  let γ : ℝ := 1 / 40; let η_y : ℝ := 1 / 1600; let η_x : ℝ := 1 / 307200; let T : ℕ := 1280000
  let R : ℝ := 10 ^ 12; let y₀v : EuclideanSpace ℝ (Fin 1) := !₂[R]
  let v₀v : EuclideanSpace ℝ (Fin 1) := (-(γ / (1 - γ))) • y₀v
  let det := detPdadaSeq Set.univ gx gy 0 v₀v y₀v (1 - γ) η_x η_y (shbScaling (d := 1))
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ (det t).1
  let v : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ (det t).2.1
  let y : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ (det t).2.2
  let Ox : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ gx (x t ω) (y t ω)
  let Oy : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ gy (x t ω) (y t ω)
  have hdet_eq : ∀ t ω, (x t ω, v t ω, y t ω) =
      pdadaSeq Set.univ (0 : EuclideanSpace ℝ (Fin 1)) v₀v y₀v (1 - γ) η_x η_y
        (shbScaling (d := 1)) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t := fun t _ ↦
    detPdadaSeq_eq_pdadaSeq Set.univ gx gy 0 v₀v y₀v (1 - γ) η_x η_y (shbScaling (d := 1)) t
  have hhad1 : ∀ t (w : EuclideanSpace ℝ (Fin 1)), hadamard (shbScaling (d := 1) t) w = w :=
    fun _ w ↦ by ext i; simp
  have hv1 : v 1 () = 0 := by
    change (1 - γ) • v₀v + (1 - (1 - γ)) • y₀v = 0
    simp only [v₀v, smul_smul, ← add_smul]
    rw [show (1 - γ) * -(γ / (1 - γ)) + (1 - (1 - γ)) = 0 by dsimp only [γ]; norm_num, zero_smul]
  have hx1 : x 1 () = 0 := by
    change (0 : EuclideanSpace ℝ (Fin 1)) - η_x • hadamard (shbScaling (d := 1) 0) (v 1 ()) = 0
    rw [hv1, hadamard_zero_right, smul_zero, sub_zero]
  have hy1 : y 1 () = (1 - η_y) • y₀v := by
    change Optimization.metricProj Set.univ (y₀v + η_y • ((0 : EuclideanSpace ℝ (Fin 1)) - y₀v)) =
      (1 - η_y) • y₀v
    rw [Optimization.metricProj_eq_self (Set.mem_univ _)]; module
  have hv2 : v 2 () = (γ * (1 - η_y)) • y₀v := by
    change (1 - γ) • v 1 () + (1 - (1 - γ)) • y 1 () = (γ * (1 - η_y)) • y₀v
    rw [hv1, hy1, smul_zero, zero_add, sub_sub_cancel, smul_smul]
  have hx2 : x 2 () = (-(η_x * γ * (1 - η_y))) • y₀v := by
    change x 1 () - η_x • hadamard (shbScaling (d := 1) 1) (v 2 ()) = _
    rw [hx1, hhad1, hv2, zero_sub, smul_smul, neg_smul, mul_assoc]
  have hy₀_sq : ‖y₀v‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [y₀v]
  obtain ⟨hsc, hdx, hdy, hsup⟩ := coupled_quad_props (d := 1)
  refine ⟨topFiltration, F, gradF, f, gx, gy, 1, 2, 1, 1, 1, 1, 1, γ, η_y, η_x, 0, 0, T,
    fun _ ↦ 0, fun _ ↦ v₀v, fun _ ↦ y₀v, fun t _ ↦ shbScaling (d := 1) t, Ox, Oy, x, v, y,
    TauCeti.hasLipschitzGrad_half_norm_sq, one_pos, fun x' ↦ (hsup x').2.symm,
    fun x' ↦ by dsimp only [F]; positivity, by simp [F], one_pos, by norm_num, one_pos, one_pos,
    hsc, hdx, hdy, fun _ _ _ ↦ by simp [gx],
    fun _ y₁ y₂ ↦ by simp only [gx]; linarith [norm_nonneg (y₁ - y₂)],
    fun x₁ x₂ y' ↦ by
      rw [show gy x₁ y' - gy x₂ y' = x₁ - x₂ by simp only [gy]; abel]
      linarith [norm_nonneg (x₁ - x₂)],
    fun x' y₁ y₂ ↦ by
      rw [show gy x' y₁ - gy x' y₂ = -(y₁ - y₂) by simp only [gy]; abel, norm_neg]
      linarith [norm_nonneg (y₁ - y₂)],
    ⟨one_pos, le_rfl, fun _ _ _ ↦ by simp⟩, hdet_eq, isFilteredMinMaxOracle_dirac_exact zero_le_one,
    by dsimp only [γ]; norm_num, by dsimp only [γ]; norm_num,
    by dsimp only [η_y]; norm_num, by dsimp only [η_y]; norm_num,
    by dsimp only [η_x]; norm_num, by dsimp only [η_x, η_y, γ]; norm_num, ?_, ?_, ?_⟩
  · rw [integral_dirac, hv1]; have hx0 : x 0 () = 0 := rfl
    rw [hx0]; simp only [gradF, id_eq, sub_zero, norm_zero, zero_pow two_ne_zero]
    dsimp only [T, η_y, γ, η_x]; norm_num
  · intro hle
    have hs := Finset.single_le_sum (f := fun t ↦ ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂(Measure.dirac ()))
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr (show 2 < T + 1 by dsimp only [T]; omega))
    have hv : ∫ ω, ‖gradF (x 2 ω)‖ ^ 2 ∂(Measure.dirac ()) = (η_x * γ * (1 - η_y)) ^ 2 * R ^ 2 := by
      rw [integral_dirac]; dsimp only [gradF, id_eq]
      rw [hx2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hy₀_sq, neg_sq]
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)] at hle
    dsimp only [T, η_x, γ, η_y, R] at hs hv hle; norm_num at hs hv hle; linarith
  · intro hle
    have hs := Finset.single_le_sum
      (f := fun t ↦ ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
        (2 : ℝ) ^ 2 * ‖y t ω - argmaxMap f Set.univ (x t ω)‖ ^ 2) ∂(Measure.dirac ()))
      (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      (Finset.mem_range.mpr (show 0 < T + 1 by dsimp only [T]; omega))
    have hv : ∫ ω, (‖v 1 ω - gradF (x 0 ω)‖ ^ 2 +
        (2 : ℝ) ^ 2 * ‖y 0 ω - argmaxMap f Set.univ (x 0 ω)‖ ^ 2) ∂(Measure.dirac ()) =
        4 * R ^ 2 := by
      rw [integral_dirac, hv1]; have hx0 : x 0 () = 0 := rfl; have hy0 : y 0 () = y₀v := rfl
      rw [hx0, hy0, (hsup 0).1]; simp only [gradF, id_eq, sub_zero, norm_zero, zero_pow two_ne_zero,
        zero_add, hy₀_sq]; ring
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)] at hle
    dsimp only [T, R] at hs hv hle; norm_num at hs hv hle; linarith

/-- **Non-vacuity intended-domain witness for strongly concave PDAda convergence:** on
`EuclideanSpace ℝ (Fin 2)` with coupled objective `f x y = ⟪x, y⟫ - ‖y‖ ^ 2 / 2` and anisotropic
adaptive scaling `c_l = 1 / 2 < c_u = 1`, all hypotheses and conclusions of
`pdada_stronglyConcave_convergence` hold. -/
theorem exists_pdada_stronglyConcave_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gx gy : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L_F L_f lam c_l c_u σ ε γ η_y η_x : ℝ) (T : ℕ)
      (x₀ v₀ y₀ : Unit → EuclideanSpace ℝ (Fin 2))
      (s Ox Oy x v y : ℕ → Unit → EuclideanSpace ℝ (Fin 2)),
      c_l < c_u ∧ x₀ () ≠ 0 ∧ y₀ () ≠ argmaxMap f Set.univ (x₀ ()) ∧
      TauCeti.HasLipschitzGrad L_F F gradF ∧ (∀ x', StrongConcaveOn Set.univ lam (f x')) ∧
      IsStochasticAdaptiveBound s c_l c_u ∧
      IsFilteredMinMaxOracle (Measure.dirac ()) ℱ gx gy x Ox y Oy σ ∧
      (∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq Set.univ (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t) ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
          ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂(Measure.dirac ())) ≤ ε ^ 2 ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
          ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
            L_f ^ 2 * ‖y t ω - argmaxMap f Set.univ (x t ω)‖ ^ 2) ∂(Measure.dirac ())) ≤
          5 * ε ^ 2 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun z w ↦ ⟪z, w⟫ - ‖w‖ ^ 2 / 2
  let gx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ w ↦ w
  let gy : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z w ↦ z - w
  let s₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1]
  let x₀v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  let v₀v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let y₀v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let γ : ℝ := 1 / 80; let η_y : ℝ := 1 / 3200; let η_x : ℝ := 1 / 2000000
  let det := detPdadaSeq Set.univ gx gy x₀v v₀v y₀v (1 - γ) η_x η_y (fun _ ↦ s₀)
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ (det t).1
  let v : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ (det t).2.1
  let y : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ (det t).2.2
  let Ox : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ gx (x t ω) (y t ω)
  let Oy : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ gy (x t ω) (y t ω)
  have hdet_eq : ∀ t ω, (x t ω, v t ω, y t ω) =
      pdadaSeq Set.univ x₀v v₀v y₀v (1 - γ) η_x η_y (fun _ ↦ s₀)
        (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t := fun t _ ↦
    detPdadaSeq_eq_pdadaSeq Set.univ gx gy x₀v v₀v y₀v (1 - γ) η_x η_y (fun _ ↦ s₀) t
  set B : ℝ := max (10 * 1 / (η_x * (1 / 2) * (1 : ℝ) ^ 2))
    (max (10 * 1 * (∫ ω, ‖v 1 ω - gradF (x 0 ω)‖ ^ 2 ∂(Measure.dirac ())) /
        (γ * (1 / 2) * (1 : ℝ) ^ 2))
      (200 * 1 * (2 : ℝ) ^ 2 *
        (∫ ω, ‖y 0 ω - argmaxMap f Set.univ (x 0 ω)‖ ^ 2 ∂(Measure.dirac ())) /
        ((1 / 2) * η_y * 1 * (1 : ℝ) ^ 2)))
  let T : ℕ := Nat.floor B
  have hs_bd : IsStochasticAdaptiveBound (fun _ (_ : Unit) ↦ s₀) (1 / 2) 1 :=
    ⟨by norm_num, by norm_num, fun _ _ i ↦ by fin_cases i <;> simp [s₀] <;> norm_num⟩
  have hηx_le : η_x ≤ min (Real.sqrt ((1 / 2 : ℝ) / (1 : ℝ) ^ 3) *
      min (η_y * 1 / (48 * 2 * (2 / 1))) (γ / (8 * 1))) ((1 / 2) / (2 * 1 * (1 : ℝ) ^ 2)) := by
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) / (1 : ℝ) ^ 3) := by
      have h1 := Real.sqrt_le_sqrt (show ((1 / 2 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) / (1 : ℝ) ^ 3 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    refine le_min ?_ (by dsimp only [η_x]; norm_num)
    rw [show min (η_y * 1 / (48 * 2 * (2 / 1))) (γ / (8 * 1)) = 1 / 614400 by
      dsimp only [η_y, γ]; norm_num]
    have hm := mul_le_mul_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 1 / 614400)
    dsimp only [η_x]; linarith
  obtain ⟨hsc, hdx, hdy, hsup⟩ := coupled_quad_props (d := 2)
  have hconv := pdada_stronglyConcave_convergence (ℱ := topFiltration) (Y := Set.univ)
    (F := F) (gradF := gradF) (f := f) (gx := gx) (gy := gy)
    (L_F := 1) (L_f := 2) (lam := 1) (c_l := 1 / 2) (c_u := 1) (σ := 1) (ε := 1)
    (γ := γ) (η_y := η_y) (η_x := η_x) (F_min := 0) (Δ_F := 1) (T := T)
    (x₀ := fun _ ↦ x₀v) (v₀ := fun _ ↦ v₀v) (y₀ := fun _ ↦ y₀v)
    (s := fun _ _ ↦ s₀) (Ox := Ox) (Oy := Oy) (x := x) (v := v) (y := y)
    TauCeti.hasLipschitzGrad_half_norm_sq one_pos (fun x' ↦ (hsup x').2.symm)
    (fun x' ↦ by dsimp only [F]; positivity)
    (by
      rw [integral_dirac]; dsimp only [F]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀v])
    Set.univ_nonempty isClosed_univ convex_univ one_pos (by norm_num) one_pos one_pos
    hsc hdx hdy (fun _ _ _ ↦ by simp [gx])
    (fun _ y₁ y₂ ↦ by simp only [gx]; linarith [norm_nonneg (y₁ - y₂)])
    (fun x₁ x₂ y' ↦ by
      rw [show gy x₁ y' - gy x₂ y' = x₁ - x₂ by simp only [gy]; abel]
      linarith [norm_nonneg (x₁ - x₂)])
    (fun x' y₁ y₂ ↦ by
      rw [show gy x' y₁ - gy x' y₂ = -(y₁ - y₂) by simp only [gy]; abel, norm_neg]
      linarith [norm_nonneg (y₁ - y₂)])
    hs_bd (fun _ ↦ stronglyMeasurable_const) stronglyMeasurable_const stronglyMeasurable_const
    stronglyMeasurable_const
    (fun t ↦ by
      rw [show Ox t = fun _ ↦ Ox t () from funext fun () ↦ rfl]; exact stronglyMeasurable_const)
    (fun t ↦ by
      rw [show Oy t = fun _ ↦ Oy t () from funext fun () ↦ rfl]; exact stronglyMeasurable_const)
    (memLp_const _) (memLp_const _) (memLp_const _) (fun _ ↦ Set.mem_univ _) hdet_eq
    (isFilteredMinMaxOracle_dirac_exact zero_le_one)
    (by dsimp only [γ]; norm_num) (by dsimp only [γ]; norm_num)
    (by dsimp only [η_y]; norm_num) (by dsimp only [η_y]; norm_num)
    (by dsimp only [η_x]; norm_num) hηx_le (Nat.lt_floor_add_one B).le
  refine ⟨topFiltration, F, gradF, f, gx, gy, 1, 2, 1, 1 / 2, 1, 1, 1, γ, η_y, η_x, T,
    fun _ ↦ x₀v, fun _ ↦ v₀v, fun _ ↦ y₀v, fun _ _ ↦ s₀, Ox, Oy, x, v, y,
    by norm_num, ?_, ?_, TauCeti.hasLipschitzGrad_half_norm_sq, hsc, hs_bd,
    isFilteredMinMaxOracle_dirac_exact zero_le_one, hdet_eq, hconv.1, hconv.2.1⟩
  · intro h; have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h; simp [x₀v] at h0
  · rw [(hsup x₀v).1]; intro h; have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [x₀v, y₀v] at h0

/-- **Non-vacuity intended-domain witness for concave dual-side PL PDAda convergence:** on
`EuclideanSpace ℝ (Fin 2)` with `f x y = ‖x‖ ^ 2 / 2 - (⟪u, y⟫ - ⟪u, x⟫) ^ 2 / 2` (`u = !₂[1, 1]`),
every fiber `f x` is concave and dual-side `2`-PL with a non-singleton maximizer line, and all
hypotheses and conclusions of `pdada_dualSidePL_convergence` hold with `c_l = 1 / 2 < c_u = 1`. -/
theorem exists_pdada_dualSidePL_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gx gy : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L_F L_f lam c_l c_u σ ε γ η_y η_x : ℝ) (T : ℕ)
      (x₀ v₀ y₀ : Unit → EuclideanSpace ℝ (Fin 2))
      (s Ox Oy x v y : ℕ → Unit → EuclideanSpace ℝ (Fin 2)),
      c_l < c_u ∧
      (∀ x', ∃ y₁ y₂, y₁ ≠ y₂ ∧ IsMaxOn (f x') Set.univ y₁ ∧ IsMaxOn (f x') Set.univ y₂) ∧
      TauCeti.HasLipschitzGrad L_F F gradF ∧ (∀ x', ConcaveOn ℝ Set.univ (f x')) ∧
      (∀ x', TauCeti.IsPolyakLojasiewicz lam (-sSup (Set.range (f x')))
        (fun y' ↦ -f x' y') (fun y' ↦ -gy x' y')) ∧
      IsStochasticAdaptiveBound s c_l c_u ∧
      IsFilteredMinMaxOracle (Measure.dirac ()) ℱ gx gy x Ox y Oy σ ∧
      (∀ t ω, (x t ω, v t ω, y t ω) = pdadaSeq Set.univ (x₀ ω) (v₀ ω) (y₀ ω) (1 - γ) η_x η_y
        (fun k ↦ s k ω) (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t) ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
          ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂(Measure.dirac ())) ≤ ε ^ 2 ∧
      ((T : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (T + 1),
          ∫ ω, (‖v (t + 1) ω - gradF (x t ω)‖ ^ 2 +
            L_f ^ 2 * ‖y t ω - yProj f (x t ω) (y t ω)‖ ^ 2) ∂(Measure.dirac ())) ≤
          5 * ε ^ 2 := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have hu_sq : ‖u‖ ^ 2 = 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
  have hu_norm : ‖u‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg u), hu_sq]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z w ↦ ‖z‖ ^ 2 / 2 - (⟪u, w⟫ - ⟪u, z⟫) ^ 2 / 2
  let gx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z w ↦ z + (⟪u, w⟫ - ⟪u, z⟫) • u
  let gy : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z w ↦ -(⟪u, w⟫ - ⟪u, z⟫) • u
  have hconc : ∀ x', ConcaveOn ℝ Set.univ (f x') := fun x' ↦
    ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      have hlin : ⟪u, a • y₁ + b • y₂⟫ - ⟪u, x'⟫ =
          a * (⟪u, y₁⟫ - ⟪u, x'⟫) + b * (⟪u, y₂⟫ - ⟪u, x'⟫) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        linear_combination ⟪u, x'⟫ * hab
      change a * (‖x'‖ ^ 2 / 2 - (⟪u, y₁⟫ - ⟪u, x'⟫) ^ 2 / 2) +
          b * (‖x'‖ ^ 2 / 2 - (⟪u, y₂⟫ - ⟪u, x'⟫) ^ 2 / 2) ≤
        ‖x'‖ ^ 2 / 2 - (⟪u, a • y₁ + b • y₂⟫ - ⟪u, x'⟫) ^ 2 / 2
      rw [hlin]
      have ha1 : a = 1 - b := by linarith
      have hdiff : (‖x'‖ ^ 2 / 2 - (a * (⟪u, y₁⟫ - ⟪u, x'⟫) + b * (⟪u, y₂⟫ - ⟪u, x'⟫)) ^ 2 / 2) -
          (a * (‖x'‖ ^ 2 / 2 - (⟪u, y₁⟫ - ⟪u, x'⟫) ^ 2 / 2) +
            b * (‖x'‖ ^ 2 / 2 - (⟪u, y₂⟫ - ⟪u, x'⟫) ^ 2 / 2)) =
          (a * b / 2) * ((⟪u, y₁⟫ - ⟪u, x'⟫) - (⟪u, y₂⟫ - ⟪u, x'⟫)) ^ 2 := by rw [ha1]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg ((⟪u, y₁⟫ - ⟪u, x'⟫) - (⟪u, y₂⟫ - ⟪u, x'⟫))]⟩
  have hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x' := fun x' y' ↦ by
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, y'⟫ - ⟪u, z⟫)
        (-(innerSL ℝ u)) x' :=
      (innerSL ℝ u).hasFDerivAt.const_sub ⟪u, y'⟫
    have h3 : HasFDerivAt (fun z ↦ (⟪u, y'⟫ - ⟪u, z⟫) ^ 2)
        ((⟪u, y'⟫ - ⟪u, x'⟫) • (-(innerSL ℝ u)) + (⟪u, y'⟫ - ⟪u, x'⟫) • (-(innerSL ℝ u))) x' := by
      simpa only [sq] using h2.fun_mul h2
    have h4 : HasFDerivAt (fun z ↦ (⟪u, y'⟫ - ⟪u, z⟫) ^ 2 / 2)
        ((2⁻¹ : ℝ) • ((⟪u, y'⟫ - ⟪u, x'⟫) • (-(innerSL ℝ u)) +
          (⟪u, y'⟫ - ⟪u, x'⟫) • (-(innerSL ℝ u)))) x' :=
      (h3.const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    refine ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x').sub h4).congr_fderiv ?_
    ext w
    simp only [sub_apply, smul_apply, add_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, id_eq,
      gx, inner_add_left, real_inner_smul_left]; ring
  have hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y' := fun x' y' ↦ by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, w⟫ - ⟪u, x'⟫) (innerSL ℝ u) y' :=
      (innerSL ℝ u).hasFDerivAt.sub_const ⟪u, x'⟫
    have h2 : HasFDerivAt (fun w ↦ (⟪u, w⟫ - ⟪u, x'⟫) ^ 2)
        ((⟪u, y'⟫ - ⟪u, x'⟫) • innerSL ℝ u + (⟪u, y'⟫ - ⟪u, x'⟫) • innerSL ℝ u) y' := by
      simpa only [sq] using h1.fun_mul h1
    have h3 : HasFDerivAt (fun w ↦ (⟪u, w⟫ - ⟪u, x'⟫) ^ 2 / 2)
        ((2⁻¹ : ℝ) • ((⟪u, y'⟫ - ⟪u, x'⟫) • innerSL ℝ u + (⟪u, y'⟫ - ⟪u, x'⟫) • innerSL ℝ u)) y' :=
      (h2.const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    refine (h3.const_sub (‖x'‖ ^ 2 / 2)).congr_fderiv ?_
    ext w; simp only [neg_apply, smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, gy,
      real_inner_smul_left]; ring
  have hsmul_u : ∀ v : EuclideanSpace ℝ (Fin 2), ‖⟪u, v⟫ • u‖ ≤ 2 * ‖v‖ := fun v ↦ by
    rw [norm_smul, Real.norm_eq_abs, hu_norm]
    have hcs : |⟪u, v⟫| ≤ Real.sqrt 2 * ‖v‖ := by
      simpa only [hu_norm] using abs_real_inner_le_norm u v
    calc |⟪u, v⟫| * Real.sqrt 2 ≤ (Real.sqrt 2 * ‖v‖) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg 2)
      _ = (Real.sqrt 2) ^ 2 * ‖v‖ := by ring
      _ = 2 * ‖v‖ := by rw [Real.sq_sqrt zero_le_two]
  have hsup : ∀ x', sSup (Set.range (f x')) = F x' := fun x' ↦
    IsGreatest.csSup_eq ⟨⟨x', by simp [f, F]⟩, by
      rintro _ ⟨w, rfl⟩; dsimp only [f, F]; linarith [sq_nonneg (⟪u, w⟫ - ⟪u, x'⟫)]⟩
  have hpl : ∀ x', TauCeti.IsPolyakLojasiewicz 2 (-sSup (Set.range (f x')))
      (fun y' ↦ -f x' y') (fun y' ↦ -gy x' y') := fun x' ↦ by
    rw [hsup x']
    refine ⟨by norm_num, fun y' ↦
      ⟨by dsimp only [f, F]; linarith [sq_nonneg (⟪u, y'⟫ - ⟪u, x'⟫)], ?_⟩⟩
    dsimp only [f, F, gy]
    rw [neg_smul, neg_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_sq]; linarith
  have hnonuniq : ∀ x',
      ∃ y₁ y₂, y₁ ≠ y₂ ∧ IsMaxOn (f x') Set.univ y₁ ∧ IsMaxOn (f x') Set.univ y₂ := by
    intro x'; let d₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
    have hd₀ : ⟪u, d₀⟫ = 0 := by
      simp only [u, d₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; norm_num
    refine ⟨x', x' + d₀, fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [d₀] at h0,
      fun w _ ↦ by change f x' w ≤ f x' x'; dsimp only [f]; linarith [sq_nonneg (⟪u, w⟫ - ⟪u, x'⟫)],
      fun w _ ↦ by
        change f x' w ≤ f x' (x' + d₀); dsimp only [f]; rw [inner_add_right, hd₀, add_zero]
        linarith [sq_nonneg (⟪u, w⟫ - ⟪u, x'⟫)]⟩
  let s₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1]
  let x₀v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let v₀v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let y₀v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 2]
  let γ : ℝ := 1 / 80; let η_y : ℝ := 1 / 14400; let η_x : ℝ := 1 / 10000000
  let det := detPdadaSeq Set.univ gx gy x₀v v₀v y₀v (1 - γ) η_x η_y (fun _ ↦ s₀)
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ (det t).1
  let v : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ (det t).2.1
  let y : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ (det t).2.2
  let Ox : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ gx (x t ω) (y t ω)
  let Oy : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ gy (x t ω) (y t ω)
  have hdet_eq : ∀ t ω, (x t ω, v t ω, y t ω) =
      pdadaSeq Set.univ x₀v v₀v y₀v (1 - γ) η_x η_y (fun _ ↦ s₀)
        (fun k ↦ Ox k ω) (fun k ↦ Oy k ω) t := fun t _ ↦
    detPdadaSeq_eq_pdadaSeq Set.univ gx gy x₀v v₀v y₀v (1 - γ) η_x η_y (fun _ ↦ s₀) t
  set B : ℝ := max (10 * 1 / (η_x * (1 / 2) * (1 : ℝ) ^ 2))
    (max (10 * 1 * (∫ ω, ‖v 1 ω - gradF (x 0 ω)‖ ^ 2 ∂(Measure.dirac ())) /
        (γ * (1 / 2) * (1 : ℝ) ^ 2))
      (400 * 1 * (3 : ℝ) ^ 2 *
        (∫ ω, ‖y 0 ω - yProj f (x 0 ω) (y 0 ω)‖ ^ 2 ∂(Measure.dirac ())) /
        ((1 / 2) * η_y * 2 * (1 : ℝ) ^ 2)))
  let T : ℕ := Nat.floor B
  have hs_bd : IsStochasticAdaptiveBound (fun _ (_ : Unit) ↦ s₀) (1 / 2) 1 :=
    ⟨by norm_num, by norm_num, fun _ _ i ↦ by fin_cases i <;> simp [s₀] <;> norm_num⟩
  have hηx_le : η_x ≤ min (Real.sqrt ((1 / 2 : ℝ) / (1 : ℝ) ^ 3) *
      min (η_y * 2 / (96 * 3 * (3 / 2))) (γ / (8 * 1))) ((1 / 2) / (2 * 1 * (1 : ℝ) ^ 2)) := by
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) / (1 : ℝ) ^ 3) := by
      have h1 := Real.sqrt_le_sqrt (show ((1 / 2 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) / (1 : ℝ) ^ 3 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    refine le_min ?_ (by dsimp only [η_x]; norm_num)
    rw [show min (η_y * 2 / (96 * 3 * (3 / 2))) (γ / (8 * 1)) = 1 / 3110400 by
      dsimp only [η_y, γ]; norm_num]
    have hm := mul_le_mul_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 1 / 3110400)
    dsimp only [η_x]; linarith
  have hconv := pdada_dualSidePL_convergence (ℱ := topFiltration)
    (F := F) (gradF := gradF) (f := f) (gx := gx) (gy := gy)
    (L_F := 1) (L_f := 3) (lam := 2) (c_l := 1 / 2) (c_u := 1) (σ := 1) (ε := 1)
    (γ := γ) (η_y := η_y) (η_x := η_x) (F_min := 0) (Δ_F := 1) (T := T)
    (x₀ := fun _ ↦ x₀v) (v₀ := fun _ ↦ v₀v) (y₀ := fun _ ↦ y₀v)
    (s := fun _ _ ↦ s₀) (Ox := Ox) (Oy := Oy) (x := x) (v := v) (y := y)
    TauCeti.hasLipschitzGrad_half_norm_sq one_pos (fun x' ↦ (hsup x').symm)
    (fun x' ↦ by dsimp only [F]; positivity)
    (by
      rw [integral_dirac]; dsimp only [F]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀v])
    (by norm_num) one_pos one_pos hconc hdx hdy
    (fun x₁ x₂ y' ↦ by
      rw [show gx x₁ y' - gx x₂ y' = (x₁ - x₂) - ⟪u, x₁ - x₂⟫ • u by
        simp only [gx, inner_sub_right]; module]
      linarith [norm_sub_le (x₁ - x₂) (⟪u, x₁ - x₂⟫ • u), hsmul_u (x₁ - x₂)])
    (fun x' y₁ y₂ ↦ by
      rw [show gx x' y₁ - gx x' y₂ = ⟪u, y₁ - y₂⟫ • u by simp only [gx, inner_sub_right]; module]
      linarith [hsmul_u (y₁ - y₂), norm_nonneg (y₁ - y₂)])
    (fun x₁ x₂ y' ↦ by
      rw [show gy x₁ y' - gy x₂ y' = ⟪u, x₁ - x₂⟫ • u by simp only [gy, inner_sub_right]; module]
      linarith [hsmul_u (x₁ - x₂), norm_nonneg (x₁ - x₂)])
    (fun x' y₁ y₂ ↦ by
      rw [show gy x' y₁ - gy x' y₂ = -(⟪u, y₁ - y₂⟫ • u) by simp only [gy, inner_sub_right]; module,
        norm_neg]
      linarith [hsmul_u (y₁ - y₂), norm_nonneg (y₁ - y₂)])
    hpl hs_bd (fun _ ↦ stronglyMeasurable_const) stronglyMeasurable_const stronglyMeasurable_const
    stronglyMeasurable_const
    (fun t ↦ by
      rw [show Ox t = fun _ ↦ Ox t () from funext fun () ↦ rfl]; exact stronglyMeasurable_const)
    (fun t ↦ by
      rw [show Oy t = fun _ ↦ Oy t () from funext fun () ↦ rfl]; exact stronglyMeasurable_const)
    (memLp_const _) (memLp_const _) (memLp_const _) hdet_eq
    (isFilteredMinMaxOracle_dirac_exact zero_le_one)
    (by dsimp only [γ]; norm_num) (by dsimp only [γ]; norm_num)
    (by dsimp only [η_y]; norm_num) (by dsimp only [η_y]; norm_num)
    (by dsimp only [η_x]; norm_num) hηx_le (Nat.lt_floor_add_one B).le
  exact ⟨topFiltration, F, gradF, f, gx, gy, 1, 3, 2, 1 / 2, 1, 1, 1, γ, η_y, η_x, T,
    fun _ ↦ x₀v, fun _ ↦ v₀v, fun _ ↦ y₀v, fun _ _ ↦ s₀, Ox, Oy, x, v, y,
    by norm_num, hnonuniq, TauCeti.hasLipschitzGrad_half_norm_sq, hconc, hpl, hs_bd,
    isFilteredMinMaxOracle_dirac_exact zero_le_one, hdet_eq, hconv.1, hconv.2.1⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2104_14840

end
