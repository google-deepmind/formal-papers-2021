module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Arango, "Oscillation time and damping
   coefficients in a nonlinear pendulum", arXiv:2101.09400, https://arxiv.org/abs/2101.09400.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09400.HeavyLiftingAsymptotics

/-!
# Source Discrepancy Counterexamples on the Softening Duffing Oscillator (`arXiv:2101.09400v2`)

This module provides self-contained Lean 4 counterexamples on the genuine softening Duffing
restoring force `duffingRestoringForce 1` (`f(x) = -x ^ 2`, `a = 1`) demonstrating the exact
leading-coefficient discrepancies in two asymptotic claims of `arXiv:2101.09400v2`:

1. `erratum_halfOscillationTime_duffing_counterexample`: refutes the `a * π / 8` quadratic
   coefficient in Lemma 2.2 (`\label{lemm: half-tau}`, `main.tex` lines 159, 190, 199); the true
   limit of `(τ̂(x₀, 0) - π) / x₀ ^ 2` as `x₀ → 0⁺` is `3 * a * π / 8`
   (`tendsto_halfOscillationTime_conservative_sub_div_sq`).
2. `erratum_variationalV_duffing_counterexample`: refutes the `7 * a * π ^ 2 / 16` cubic
   coefficient in `eq:X` and Lemma 3.1 (`\label{lemm: heavy-lifting}`, `main.tex` lines 266,
   283–285, 303); the true limit of `V(τ̂(x₀, 0), x₀, 0) / x₀ ^ 3` as `x₀ → 0⁺` is
   `3 * a * π ^ 2 / 8` (`variationalV_halfOscillationTime_asymptotic`), preserving positivity.
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Real Filter
open scoped Topology

/-- Counterexample to the `a * π / 8` leading coefficient in Lemma 2.2 (`\label{lemm: half-tau}`,
`main.tex` lines 159, 190, 199) on the softening Duffing oscillator `f(x) = -x ^ 2` (`a = 1`).
By `tendsto_halfOscillationTime_conservative_sub_div_sq`, the true limit is `3 * π / 8 ≠ π / 8`. -/
theorem erratum_halfOscillationTime_duffing_counterexample :
    HasSofteningRestoringForce (duffingRestoringForce 1) 1 ∧
    ¬ Filter.Tendsto
      (fun x₀ ↦ (halfOscillationTime (duffingRestoringForce 1) x₀ 0 - Real.pi) / x₀ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 * Real.pi / 8)) := by
  have hf : HasSofteningRestoringForce (duffingRestoringForce 1) 1 :=
    hasSofteningRestoringForce_duffing zero_lt_one
  refine ⟨hf, fun hfalse ↦ ?_⟩
  have htrue := tendsto_halfOscillationTime_conservative_sub_div_sq hf
  have heq := tendsto_nhds_unique htrue hfalse
  linarith [Real.pi_pos]

/-- Counterexample to the `7 * a * π ^ 2 / 16` leading coefficient in `eq:X` and Lemma 3.1
(`\label{lemm: heavy-lifting}`, `main.tex` lines 266, 283–285, 303) on the softening Duffing
oscillator `f(x) = -x ^ 2` (`a = 1`). By `variationalV_halfOscillationTime_asymptotic`, the true
cubic limit is `3 * π ^ 2 / 8 ≠ 7 * π ^ 2 / 16`. -/
theorem erratum_variationalV_duffing_counterexample :
    HasSofteningRestoringForce (duffingRestoringForce 1) 1 ∧
    ¬ Filter.Tendsto
      (fun x₀ ↦
        variationalV (duffingRestoringForce 1) x₀ 0
          (halfOscillationTime (duffingRestoringForce 1) x₀ 0) / x₀ ^ 3)
      (nhdsWithin 0 (Ioi 0)) (nhds (7 * 1 * Real.pi ^ 2 / 16)) := by
  have hf : HasSofteningRestoringForce (duffingRestoringForce 1) 1 :=
    hasSofteningRestoringForce_duffing zero_lt_one
  refine ⟨hf, fun hfalse ↦ ?_⟩
  obtain ⟨δ, hδ, C, _, hbound⟩ := variationalV_halfOscillationTime_asymptotic hf
  have hC_nn : 0 ≤ C := by
    have h0 := hbound δ hδ le_rfl
    have habs := abs_nonneg (variationalV (duffingRestoringForce 1) δ 0
      (halfOscillationTime (duffingRestoringForce 1) δ 0) -
      3 * 1 * Real.pi ^ 2 / 8 * δ ^ 3)
    have hpos : 0 < δ ^ 4 := by positivity
    nlinarith
  have hlim0 : Filter.Tendsto (fun x₀ : ℝ ↦ C * x₀) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun x₀ : ℝ ↦ C * x₀) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htrue : Filter.Tendsto
      (fun x₀ ↦
        variationalV (duffingRestoringForce 1) x₀ 0
          (halfOscillationTime (duffingRestoringForce 1) x₀ 0) / x₀ ^ 3)
      (nhdsWithin 0 (Ioi 0)) (nhds (3 * 1 * Real.pi ^ 2 / 8)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (α := ℝ) (E := ℝ) ?_ hlim0
    filter_upwards [Ioo_mem_nhdsGT hδ] with x₀ hx₀
    rw [Real.norm_eq_abs]
    have hx₀_cube : 0 < x₀ ^ 3 := pow_pos hx₀.1 3
    have h1 := hbound x₀ hx₀.1 hx₀.2.le
    have heq :
        variationalV (duffingRestoringForce 1) x₀ 0
            (halfOscillationTime (duffingRestoringForce 1) x₀ 0) / x₀ ^ 3 -
          3 * 1 * Real.pi ^ 2 / 8 =
        (variationalV (duffingRestoringForce 1) x₀ 0
            (halfOscillationTime (duffingRestoringForce 1) x₀ 0) -
          3 * 1 * Real.pi ^ 2 / 8 * x₀ ^ 3) / x₀ ^ 3 := by
      field_simp [hx₀.1.ne']
    rw [heq, abs_div, abs_of_pos hx₀_cube, div_le_iff₀ hx₀_cube]
    calc |variationalV (duffingRestoringForce 1) x₀ 0
            (halfOscillationTime (duffingRestoringForce 1) x₀ 0) -
          3 * 1 * Real.pi ^ 2 / 8 * x₀ ^ 3|
      _ ≤ C * x₀ ^ 4 := h1
      _ = C * x₀ * x₀ ^ 3 := by ring
  have heq := tendsto_nhds_unique htrue hfalse
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

end

end Papers.arxiv_2101_09400
