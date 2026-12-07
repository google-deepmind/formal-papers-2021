module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2107_03481.Defs
public import Papers.arxiv_2107_03481.Discretization
public import Papers.arxiv_2107_03481.Existence
public import Papers.arxiv_2107_03481.Gradient
public import Papers.arxiv_2107_03481.PeriodicShift

import all Papers.arxiv_2107_03481.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrepancy Witnesses and Intended-Domain Non-Vacuity

Genuine infinite-dimensional Hilbert and periodic Sobolev witnesses establishing the necessity of
the repairs recorded for Black–Schulze–Unger (`arXiv:2107.03481v2`), together with a joint
intended-domain non-vacuity theorem verifying simultaneous satisfiability of all problem
assumptions and existence conclusions under standard Lean axioms.

## Main declarations

- `erratum1Embed`, `erratum1_reflexive`, `erratum1_injective`, `erratum1_denseRange`,
  `erratum1_compact`: compact, injective, dense-range diagonal embedding `Y = ℓ²(ℕ, ℝ) ↪ X =
  ℓ²(ℕ, ℝ)` with diagonal weights `(n + 1)⁻¹`.
- `erratum1Op`, `erratum1_transformationAssumption`, `erratum1_transformedModesInL2`,
  `erratum1_not_locallyOpNormBounded`: disjoint-bump rank-one transformation family satisfying
  Assumptions 1 and 2 on `ι(Y)` while violating `LocallyOpNormBounded` on `X`.
- `erratum1Data`, `erratum1_no_constrained_minimizer`, `erratum1_no_penalized_minimizer`:
  target data `z(t) = 2 e₀` for which neither the constrained problem on `𝒜₁` nor the
  unconstrained penalized problem with `λ = 10` admits a minimizer.
- `erratum2_spatialApproxPath_eq_innerProdPath`,
  `erratum2_spatialApproxPathPaper_ne_innerProdPath`: periodic-shift witness on `H¹_per(0, 2π)`
  showing that omitting `α_j` in `spatialApproxPathPaper` produces `-π` instead of the exact path
  inner product `-2π`.
- `intended_domain_nonvacuity`: joint non-vacuity on `H¹_per(0, 2π) ↪ L²(0, 2π)` with periodic
  shifts and nonzero flow data `z(t, x) = t^(-1/3) cos(x)`.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Section 3
  (`thm:existenceMinimizingSolution` L256–260, `cor:existenceRegularizedMinimization` L363–366)
  and Section 4 (spatially discretized path inner product `ξ̂_i` at L681).

## Formalization notes

- Provides compiling infinite-dimensional Hilbert (`ℓ²(ℕ, ℝ)`) counterexamples showing that
  Theorem 3.1 and Corollary 1 fail without `LocallyOpNormBounded`, and a periodic-shift
  witness on `H¹_per(0, 2π)` showing that omitting `α_j` in `spatialApproxPathPaper` (`BlaSU21c.tex`
  L681) yields `-π` rather than `-2π`.
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

section Erratum1

private noncomputable abbrev l2Single (k : ℕ) (c : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 k c

private lemma erratum1Diag_antitone : Antitone (fun n : ℕ ↦ (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0)) := by
  intro m n hmn
  have hm : (0 : ℝ≥0) < (m : ℝ≥0) + 1 := by positivity
  have hle : (m : ℝ≥0) + 1 ≤ (n : ℝ≥0) + 1 := by
    gcongr
  exact inv_anti₀ hm hle

/-- Compact diagonal embedding `ι : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)` multiplying coordinate `n` by
`(n + 1)⁻¹`. -/
noncomputable def erratum1Embed :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (lp.ofAntitone ℝ erratum1Diag_antitone)

private lemma erratum1Embed_eq_diagonalCLM :
    erratum1Embed = lp.diagonalCLM (lp.ofAntitone ℝ erratum1Diag_antitone) :=
  rfl

/-- Coordinatewise evaluation of `erratum1Embed`. -/
@[simp]
theorem erratum1Embed_apply (φ : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    erratum1Embed φ n = ((n : ℝ) + 1)⁻¹ * φ n := by
  rw [erratum1Embed_eq_diagonalCLM, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  push_cast
  rfl

/-- Action of `erratum1Embed` on a coordinate basis vector `lp.single 2 n a`. -/
@[simp]
theorem erratum1Embed_single (n : ℕ) (a : ℝ) :
    erratum1Embed (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a) =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (((n : ℝ) + 1)⁻¹ * a) := by
  rw [erratum1Embed_eq_diagonalCLM, lp.diagonalCLM_single, lp.ofAntitone_apply]
  push_cast
  rfl

/-- Reflexivity of the mode space `ℓ²(ℕ, ℝ)`. -/
theorem erratum1_reflexive :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) (by simp : (2 : ℝ≥0∞) ≠ ∞)

/-- Injectivity of `erratum1Embed`. -/
theorem erratum1_injective : Function.Injective erratum1Embed := by
  intro φ ψ h
  ext n
  have hn := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x n) h
  simp only [erratum1Embed_apply] at hn
  have hpos : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ hpos hn

/-- Dense range of `erratum1Embed` in `ℓ²(ℕ, ℝ)`. -/
theorem erratum1_denseRange : DenseRange erratum1Embed := by
  intro x
  let d1 : lp (fun _ : ℕ ↦ ℝ) ∞ := 1
  have htend :
      Tendsto (fun s : Finset ℕ ↦ lp.diagonalTruncation (p := 2) d1 s x) atTop (𝓝 x) := by
    simpa [d1, lp.diagonalCLM_one] using
      lp.tendsto_diagonalTruncation_apply (by simp : (2 : ℝ≥0∞) ≠ ∞) d1 x
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, l2Single i (((i : ℝ) + 1) * x i), ?_⟩
  rw [map_sum, lp.diagonalTruncation_apply_eq_sum_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (i : ℝ) + 1 ≠ 0 := by positivity
  ext n
  simp [l2Single, d1, lp.single_apply, Pi.single_apply, inv_mul_cancel_left₀ hne]

/-- Compactness of `erratum1Embed : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)`. -/
theorem erratum1_compact : IsCompactOperator erratum1Embed := by
  rw [erratum1Embed_eq_diagonalCLM]
  refine lp.isCompactOperator_diagonalCLM (p := 2) (lp.ofAntitone ℝ erratum1Diag_antitone) ?_
  rw [Nat.cofinite_eq_atTop]
  have heq : (fun n : ℕ ↦ ‖lp.ofAntitone ℝ erratum1Diag_antitone n‖) =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    ext n
    rw [lp.norm_ofAntitone_apply]
    push_cast
    rfl
  rw [heq]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def erratum1Mid (k : ℕ) : ℝ :=
  3 / (2 : ℝ) ^ (k + 2)

private noncomputable def erratum1Tent (k : ℕ) (q : ℝ) : ℝ :=
  max 0 (1 - (2 : ℝ) ^ (k + 2) * |q - erratum1Mid k|)

private noncomputable def erratum1Theta (k : ℕ) (q : ℝ) : ℝ :=
  ((k : ℝ) / ((k : ℝ) + 1)) * erratum1Tent k q

private lemma erratum1Tent_nonneg (k : ℕ) (q : ℝ) : 0 ≤ erratum1Tent k q :=
  le_max_left 0 _

private lemma erratum1Tent_le_one (k : ℕ) (q : ℝ) : erratum1Tent k q ≤ 1 := by
  refine max_le zero_le_one ?_
  have hpos : 0 ≤ (2 : ℝ) ^ (k + 2) * |q - erratum1Mid k| :=
    mul_nonneg (by positivity) (abs_nonneg _)
  linarith

private lemma erratum1Tent_mid (k : ℕ) : erratum1Tent k (erratum1Mid k) = 1 := by
  simp [erratum1Tent]

private lemma erratum1Mid_mem_Icc (k : ℕ) : erratum1Mid k ∈ Icc (-1 : ℝ) 1 := by
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 k)
  have hnonneg : 0 ≤ erratum1Mid k := by
    rw [erratum1Mid]
    positivity
  have hle : erratum1Mid k ≤ 1 := by
    rw [erratum1Mid, div_le_one (by positivity)]
    linarith
  exact ⟨by linarith, hle⟩

private lemma erratum1Mid_norm_le_one (k : ℕ) : |erratum1Mid k| ≤ 1 := by
  rcases erratum1Mid_mem_Icc k with ⟨h1, h2⟩
  exact abs_le.mpr ⟨h1, h2⟩

private lemma erratum1Tent_support {k : ℕ} {q : ℝ} (h : erratum1Tent k q ≠ 0) :
    1 < (2 : ℝ) ^ (k + 1) * q ∧ (2 : ℝ) ^ k * q < 1 := by
  have hsub : 0 < 1 - (2 : ℝ) ^ (k + 2) * |q - erratum1Mid k| := by
    by_contra hle
    push Not at hle
    exact h (max_eq_left hle)
  have habs_eq : (2 : ℝ) ^ (k + 2) * |q - erratum1Mid k| = |(2 : ℝ) ^ (k + 2) * q - 3| := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    calc (2 : ℝ) ^ (k + 2) * |q - erratum1Mid k|
        = |(2 : ℝ) ^ (k + 2)| * |q - erratum1Mid k| := by rw [abs_of_pos hp]
      _ = |(2 : ℝ) ^ (k + 2) * (q - erratum1Mid k)| := (abs_mul _ _).symm
      _ = |(2 : ℝ) ^ (k + 2) * q - 3| := by
          congr 1
          rw [erratum1Mid]
          field_simp [hp.ne']
  have habs_lt : |(2 : ℝ) ^ (k + 2) * q - 3| < 1 := by linarith
  rcases abs_lt.mp habs_lt with ⟨hl, hr⟩
  have hp1 : (2 : ℝ) ^ (k + 2) * q = 2 * ((2 : ℝ) ^ (k + 1) * q) := by ring
  have hp2 : (2 : ℝ) ^ (k + 2) * q = 4 * ((2 : ℝ) ^ k * q) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma erratum1Tent_unique {k₁ k₂ : ℕ} {q : ℝ}
    (h1 : erratum1Tent k₁ q ≠ 0) (h2 : erratum1Tent k₂ q ≠ 0) :
    k₁ = k₂ := by
  have hlt_false : ∀ {a b : ℕ}, a < b → erratum1Tent a q ≠ 0 → erratum1Tent b q ≠ 0 → False := by
    intro a b hab ha hb
    rcases erratum1Tent_support ha with ⟨ha_low, _⟩
    rcases erratum1Tent_support hb with ⟨_, hb_high⟩
    have hq_pos : 0 < q := by
      by_contra hq
      push Not at hq
      have hnonpos : (2 : ℝ) ^ (a + 1) * q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hq
      linarith
    have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hab)
    have hmul : (2 : ℝ) ^ (a + 1) * q ≤ (2 : ℝ) ^ b * q :=
      mul_le_mul_of_nonneg_right hpow hq_pos.le
    linarith
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (hlt_false hlt h1 h2)
  · rfl
  · exact False.elim (hlt_false hgt h2 h1)

private lemma continuous_erratum1Theta (k : ℕ) : Continuous (erratum1Theta k) := by
  refine continuous_const.mul (continuous_const.max ?_)
  exact continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs)

private lemma erratum1Theta_nonneg (k : ℕ) (q : ℝ) : 0 ≤ erratum1Theta k q :=
  mul_nonneg (by positivity) (erratum1Tent_nonneg k q)

private lemma erratum1Theta_le_ratio (k : ℕ) (q : ℝ) :
    erratum1Theta k q ≤ (k : ℝ) / ((k : ℝ) + 1) := by
  calc erratum1Theta k q
      ≤ ((k : ℝ) / ((k : ℝ) + 1)) * 1 :=
        mul_le_mul_of_nonneg_left (erratum1Tent_le_one k q) (by positivity)
    _ = (k : ℝ) / ((k : ℝ) + 1) := mul_one _

private lemma erratum1Theta_le_one (k : ℕ) (q : ℝ) : erratum1Theta k q ≤ 1 := by
  refine (erratum1Theta_le_ratio k q).trans ?_
  rw [div_le_one (by positivity)]
  linarith

/-- Rank-one disjoint-bump transformation family on `ℓ²(ℕ, ℝ)` satisfying
`TransformationAssumption` and `TransformedModesInL2` on `erratum1Embed(Y)` while having unbounded
operator norms on `[0, 1]`. -/
noncomputable def erratum1Op :
    Fin 1 → ℝ → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
  fun _ q ↦ ∑' k : ℕ,
    (ContinuousLinearMap.toSpanSingleton ℝ
      (l2Single 0 ((k : ℝ) * erratum1Tent k q))).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)

private lemma erratum1Op_apply_eq_single (i : Fin 1) (q : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    erratum1Op i q x = l2Single 0 (∑' k : ℕ, (k : ℝ) * erratum1Tent k q * x k) := by
  let L : ℕ → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := fun k ↦
    (ContinuousLinearMap.toSpanSingleton ℝ
      (l2Single 0 ((k : ℝ) * erratum1Tent k q))).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
  have hL_zero : ∀ k : ℕ, erratum1Tent k q = 0 → L k = 0 := by
    intro k hk
    ext y n
    simp [L, l2Single, hk]
  by_cases hex : ∃ k₀ : ℕ, erratum1Tent k₀ q ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hex
    have hL_single : ∑' k : ℕ, L k = L k₀ :=
      tsum_eq_single k₀ fun k hk ↦
        hL_zero k (by_contra fun hne ↦ hk (erratum1Tent_unique hne hk₀))
    have hS_single :
        (∑' k : ℕ, (k : ℝ) * erratum1Tent k q * x k) =
          (k₀ : ℝ) * erratum1Tent k₀ q * x k₀ :=
      tsum_eq_single k₀ fun k hk ↦ by
        have hz : erratum1Tent k q = 0 := by_contra fun hne ↦ hk (erratum1Tent_unique hne hk₀)
        simp [hz]
    change (∑' k : ℕ, L k) x = _
    rw [hL_single, hS_single]
    ext n
    simp [L, l2Single, lp.evalCLM_apply, lp.single_apply, Pi.single_apply, mul_comm]
  · push Not at hex
    have hL_all : ∑' k : ℕ, L k = 0 := by
      rw [tsum_eq_single 0 fun k _ ↦ hL_zero k (hex k)]
      exact hL_zero 0 (hex 0)
    have hS_all : (∑' k : ℕ, (k : ℝ) * erratum1Tent k q * x k) = 0 := by
      simp [hex]
    change (∑' k : ℕ, L k) x = _
    rw [hL_all, hS_all]
    simp [l2Single]

private lemma erratum1Op_embed_eq_single (i : Fin 1) (q : ℝ) (φ : lp (fun _ : ℕ ↦ ℝ) 2) :
    erratum1Op i q (erratum1Embed φ) =
      l2Single 0 (∑' k : ℕ, erratum1Theta k q * φ k) := by
  rw [erratum1Op_apply_eq_single]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [erratum1Embed_apply, erratum1Theta]
  ring

private lemma tendsto_lp_coord_zero (φ : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun k : ℕ ↦ |φ k|) atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℕ ↦ ‖φ k‖ ^ 2) := by
    simpa using (lp.memℓp φ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsq_zero : Tendsto (fun k : ℕ ↦ (φ k) ^ 2) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs, sq_abs] using hsum.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt

private lemma norm_l2Single (k : ℕ) (c : ℝ) :
    ‖l2Single k c‖ = |c| := by
  have hsq : ‖l2Single k c‖ ^ 2 = c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, l2Single, lp.inner_single_left, lp.single_apply_self,
      RCLike.inner_apply, conj_trivial, sq]
  calc ‖l2Single k c‖
      = Real.sqrt (‖l2Single k c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (c ^ 2) := by rw [hsq]
    _ = |c| := Real.sqrt_sq_eq_abs c

private lemma abs_coord_le_norm_lp (φ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    |φ k| ≤ ‖φ‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) φ k

/-- `erratum1Op` satisfies `TransformationAssumption` with respect to `erratum1Embed`. -/
theorem erratum1_transformationAssumption :
    TransformationAssumption erratum1Embed erratum1Op := by
  refine ⟨?_, ?_⟩
  · intro i q φ
    rw [erratum1Op_embed_eq_single]
    refine ⟨l2Single 0 (∑' k : ℕ, erratum1Theta k q * φ k), ?_⟩
    simp [l2Single]
  · intro i φ
    let g : ℝ → ℝ := fun q ↦ ∑' k : ℕ, erratum1Theta k q * φ k
    let S : ℕ → ℝ → ℝ := fun N q ↦ ∑ k ∈ Finset.range N, erratum1Theta k q * φ k
    have hS_cont : ∀ N : ℕ, Continuous (S N) := by
      intro N
      induction N with
      | zero =>
        simpa [S] using continuous_const
      | succ n ih =>
        have heq : S (n + 1) = fun q ↦ S n q + erratum1Theta n q * φ n := by
          ext q
          simp [S, Finset.sum_range_succ]
        rw [heq]
        exact ih.add ((continuous_erratum1Theta n).mul continuous_const)
    have hunif : TendstoUniformly S g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_lp_coord_zero φ) ε hε
      refine eventually_atTop.mpr ⟨N₀, fun N hN q ↦ ?_⟩
      by_cases hex : ∃ k₀ : ℕ, erratum1Tent k₀ q ≠ 0
      · obtain ⟨k₀, hk₀⟩ := hex
        have hg_eq : g q = erratum1Theta k₀ q * φ k₀ :=
          tsum_eq_single k₀ fun k hk ↦ by
            have hz : erratum1Tent k q = 0 :=
              by_contra fun hne ↦ hk (erratum1Tent_unique hne hk₀)
            simp [erratum1Theta, hz]
        by_cases hkN : k₀ < N
        · have hS_eq : S N q = erratum1Theta k₀ q * φ k₀ :=
            Finset.sum_eq_single k₀
              (fun k _ hk ↦ by
                have hz : erratum1Tent k q = 0 :=
                  by_contra fun hne ↦ hk (erratum1Tent_unique hne hk₀)
                simp [erratum1Theta, hz])
              (fun hnot ↦ absurd (Finset.mem_range.mpr hkN) hnot)
          simp [hg_eq, hS_eq, hε]
        · have hS_eq : S N q = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hne_k : k ≠ k₀ := fun h ↦ hkN (h ▸ Finset.mem_range.mp hk)
              have hz : erratum1Tent k q = 0 :=
                by_contra fun hne ↦ hne_k (erratum1Tent_unique hne hk₀)
              simp [erratum1Theta, hz]
          rw [hg_eq, hS_eq, Real.dist_eq, sub_zero, abs_mul,
            abs_of_nonneg (erratum1Theta_nonneg k₀ q)]
          have hk₀_ge : N₀ ≤ k₀ := hN.trans (Nat.le_of_not_lt hkN)
          have hφ_lt : |φ k₀| < ε := by
            simpa [Real.dist_eq] using hN₀ k₀ hk₀_ge
          calc erratum1Theta k₀ q * |φ k₀|
              ≤ 1 * |φ k₀| :=
                mul_le_mul_of_nonneg_right (erratum1Theta_le_one k₀ q) (abs_nonneg _)
            _ = |φ k₀| := one_mul _
            _ < ε := hφ_lt
      · push Not at hex
        have hg_eq : g q = 0 := by simp [g, erratum1Theta, hex]
        have hS_eq : S N q = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [erratum1Theta, hex k]
        simp [hg_eq, hS_eq, hε]
    have hg_cont : Continuous g := hunif.continuous (Eventually.of_forall hS_cont).frequently
    have heq : (fun q : ℝ ↦ erratum1Op i q (erratum1Embed φ)) =
        fun q : ℝ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0 (g q) := by
      ext q
      rw [erratum1Op_embed_eq_single]
      rfl
    rw [heq]
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous.comp hg_cont

private lemma norm_erratum1Op_embed_le (i : Fin 1) (q : ℝ) (φ : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖erratum1Op i q (erratum1Embed φ)‖ ≤ ‖φ‖ := by
  rw [erratum1Op_embed_eq_single, norm_l2Single]
  by_cases hex : ∃ k₀ : ℕ, erratum1Tent k₀ q ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hex
    have hsum : (∑' k : ℕ, erratum1Theta k q * φ k) = erratum1Theta k₀ q * φ k₀ :=
      tsum_eq_single k₀ fun k hk ↦ by
        have hz : erratum1Tent k q = 0 :=
          by_contra fun hne ↦ hk (erratum1Tent_unique hne hk₀)
        simp [erratum1Theta, hz]
    rw [hsum, abs_mul, abs_of_nonneg (erratum1Theta_nonneg k₀ q)]
    calc erratum1Theta k₀ q * |φ k₀|
        ≤ 1 * ‖φ‖ := mul_le_mul (erratum1Theta_le_one k₀ q) (abs_coord_le_norm_lp φ k₀)
            (abs_nonneg _) zero_le_one
      _ = ‖φ‖ := one_mul _
  · push Not at hex
    have hsum : (∑' k : ℕ, erratum1Theta k q * φ k) = 0 := by simp [erratum1Theta, hex]
    rw [hsum, abs_zero]
    exact norm_nonneg φ

/-- `erratum1Op` satisfies `TransformedModesInL2` on `(0, 1)` with respect to `erratum1Embed`. -/
theorem erratum1_transformedModesInL2 :
    TransformedModesInL2 zero_lt_one erratum1Embed erratum1Op := by
  refine ⟨fun i a p φ ↦ ?_⟩
  have hcont : Continuous (fun t ↦ erratum1Op i (pathRep zero_lt_one p t) (erratum1Embed φ)) :=
    (erratum1_transformationAssumption.continuous_apply i φ).comp
      (continuous_pathRep zero_lt_one p)
  have hm : AEStronglyMeasurable
      (fun t ↦ a t • erratum1Op i (pathRep zero_lt_one p t) (erratum1Embed φ))
      (volume.restrict (Ioo 0 1)) :=
    (Lp.aestronglyMeasurable a).smul hcont.aestronglyMeasurable
  refine (Lp.memLp a).of_le_mul (c := ‖φ‖) hm (Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_erratum1Op_embed_le i (pathRep zero_lt_one p t) φ)
    (norm_nonneg (a t))

/-- `erratum1Op` violates `LocallyOpNormBounded` on `[-1, 1]`. -/
theorem erratum1_not_locallyOpNormBounded : ¬ LocallyOpNormBounded erratum1Op := by
  intro hBdd
  obtain ⟨M, hM⟩ := hBdd 0 1
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 1)
  have hM_lt : M < (k : ℝ) := (le_max_left M 1).trans_lt hk
  have hq_mem : erratum1Mid k ∈ Icc (-1 : ℝ) 1 := erratum1Mid_mem_Icc k
  have htent : erratum1Tent k (erratum1Mid k) = 1 := erratum1Tent_mid k
  have hval : erratum1Op 0 (erratum1Mid k) (l2Single k 1) = l2Single 0 (k : ℝ) := by
    rw [erratum1Op_apply_eq_single]
    congr 1
    rw [tsum_eq_single k]
    · simp [l2Single, htent]
    · intro m hmk
      simp [l2Single, Pi.single_eq_of_ne hmk]
  have hnorm_val : ‖erratum1Op 0 (erratum1Mid k) (l2Single k 1)‖ = (k : ℝ) := by
    rw [hval, norm_l2Single, abs_of_nonneg (Nat.cast_nonneg k)]
  have hnorm_le : ‖erratum1Op 0 (erratum1Mid k) (l2Single k 1)‖ ≤ M := by
    calc ‖erratum1Op 0 (erratum1Mid k) (l2Single k 1)‖
        ≤ ‖erratum1Op 0 (erratum1Mid k)‖ * ‖l2Single k 1‖ :=
          (erratum1Op 0 (erratum1Mid k)).le_opNorm _
      _ = ‖erratum1Op 0 (erratum1Mid k)‖ := by rw [norm_l2Single, abs_one, mul_one]
      _ ≤ M := hM (erratum1Mid k) hq_mem
  linarith

/-- Constant target flow data `z(t) = 2 e₀` in `L²(0, 1; ℓ²(ℕ, ℝ))` for the unbounded-norm
existence counterexample. -/
noncomputable def erratum1Data : DataSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
  Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 2)

/-- Unfolded definition of `erratum1Data`. -/
theorem erratum1Data_def :
    erratum1Data =
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 2) := by
  rfl

private lemma volume_Ioo_zero_one_toReal :
    (volume.restrict (Ioo (0 : ℝ) 1)).real univ = 1 := by
  rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private lemma norm_lp_const_Ioo_zero_one {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) v‖ = ‖v‖ := by
  have hsq : ‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ t, ‖(Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) v : ℝ → E) t‖ ^ 2
          ∂volume.restrict (Ioo (0 : ℝ) 1) =
        ∫ _, ‖v‖ ^ 2 ∂volume.restrict (Ioo (0 : ℝ) 1) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) v] with t ht
      exact congrArg (fun x : E ↦ ‖x‖ ^ 2) ht
    rw [hcongr, integral_const, volume_Ioo_zero_one_toReal, one_smul]
  calc ‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) v‖
      = Real.sqrt (‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) v‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖v‖ ^ 2) := by rw [hsq]
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg _)

private lemma embedData_erratum1Data_ae :
    (embedData erratum1Embed 1 erratum1Data : ℝ → lp (fun _ : ℕ ↦ ℝ) 2)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ l2Single 0 2 := by
  filter_upwards [embedData_apply_ae erratum1Embed 1 erratum1Data,
    Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (l2Single 0 2)] with t ht1 ht2
  rw [ht1, erratum1Data_def]
  change erratum1Embed ((Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (l2Single 0 2) :
    ℝ → lp (fun _ : ℕ ↦ ℝ) 2) t) = l2Single 0 2
  rw [ht2]
  simp [l2Single]

private lemma norm_embedData_erratum1Data :
    ‖embedData erratum1Embed 1 erratum1Data‖ = 2 := by
  have heq : embedData erratum1Embed 1 erratum1Data =
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (l2Single 0 2) := by
    refine Lp.ext ?_
    exact embedData_erratum1Data_ae.trans
      (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (l2Single 0 2)).symm
  rw [heq, norm_lp_const_Ioo_zero_one, norm_l2Single]
  norm_num

private lemma exists_strict_bound_of_norm_le_one {φ : lp (fun _ : ℕ ↦ ℝ) 2} (hφ : ‖φ‖ ≤ 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ q : ℝ, ‖erratum1Op 0 q (erratum1Embed φ)‖ ≤ ρ := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_lp_coord_zero φ) (1 / 2) (by positivity)
  let ρ : ℝ := max (1 / 2 : ℝ) ((K : ℝ) / ((K : ℝ) + 1))
  have hρ_nonneg : 0 ≤ ρ := le_trans (by positivity) (le_max_left _ _)
  have hρ_lt : ρ < 1 := by
    refine max_lt (by norm_num) ?_
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨ρ, hρ_nonneg, hρ_lt, fun q ↦ ?_⟩
  rw [erratum1Op_embed_eq_single, norm_l2Single]
  by_cases hex : ∃ k₀ : ℕ, erratum1Tent k₀ q ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hex
    have htsum : (∑' k : ℕ, erratum1Theta k q * φ k) = erratum1Theta k₀ q * φ k₀ :=
      tsum_eq_single k₀ fun k hk ↦ by
        have hz : erratum1Tent k q = 0 :=
          by_contra fun hne ↦ hk (erratum1Tent_unique hne hk₀)
        simp [erratum1Theta, hz]
    rw [htsum, abs_mul, abs_of_nonneg (erratum1Theta_nonneg k₀ q)]
    by_cases hkK : K ≤ k₀
    · have hφ_lt : |φ k₀| < 1 / 2 := by simpa [Real.dist_eq] using hK k₀ hkK
      calc erratum1Theta k₀ q * |φ k₀|
          ≤ 1 * (1 / 2) := mul_le_mul (erratum1Theta_le_one k₀ q) hφ_lt.le (abs_nonneg _)
              zero_le_one
        _ = 1 / 2 := one_mul _
        _ ≤ ρ := le_max_left _ _
    · have hk_le : (k₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_le hkK)
      have hratio : (k₀ : ℝ) / ((k₀ : ℝ) + 1) ≤ (K : ℝ) / ((K : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc erratum1Theta k₀ q * |φ k₀|
          ≤ ((k₀ : ℝ) / ((k₀ : ℝ) + 1)) * 1 :=
            mul_le_mul (erratum1Theta_le_ratio k₀ q) ((abs_coord_le_norm_lp φ k₀).trans hφ)
              (abs_nonneg _) (by positivity)
        _ ≤ (K : ℝ) / ((K : ℝ) + 1) := by linarith
        _ ≤ ρ := le_max_right _ _
  · push Not at hex
    have htsum : (∑' k : ℕ, erratum1Theta k q * φ k) = 0 := by simp [erratum1Theta, hex]
    rw [htsum, abs_zero]
    exact hρ_nonneg

private lemma norm_betaMap_erratum1_le
    (w : CombinedSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 1) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ q : ℝ, ‖erratum1Op 0 q (erratum1Embed (w.2.2 0))‖ ≤ B) :
    ‖betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2 w‖ ≤
      B * ‖coeffComp w.1 0‖ := by
  let β := betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2 w
  have hsq : ‖β‖ ^ 2 ≤ (B * ‖coeffComp w.1 0‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq,
      ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp β).integrable_norm_pow'
      ((Lp.memLp (coeffComp w.1 0)).integrable_norm_pow'.const_mul (B ^ 2)) ?_
    filter_upwards [betaMap_apply_ae zero_lt_one erratum1Embed erratum1Op
      erratum1_transformedModesInL2 w] with t ht
    rw [ht, Fin.sum_univ_one, norm_smul, mul_pow]
    have hq := hbound (pathRep zero_lt_one (w.2.1 0) t)
    have hq_sq : ‖erratum1Op 0 (pathRep zero_lt_one (w.2.1 0) t) (erratum1Embed (w.2.2 0))‖ ^ 2 ≤
        B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    calc ‖coeffComp w.1 0 t‖ ^ 2 *
          ‖erratum1Op 0 (pathRep zero_lt_one (w.2.1 0) t) (erratum1Embed (w.2.2 0))‖ ^ 2
        ≤ ‖coeffComp w.1 0 t‖ ^ 2 * B ^ 2 :=
          mul_le_mul_of_nonneg_left hq_sq (sq_nonneg _)
      _ = B ^ 2 * ‖coeffComp w.1 0 t‖ ^ 2 := mul_comm _ _
  exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg _))

private lemma erratum1_cost_gt_half_of_le_one
    {w : CombinedSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 1}
    (hα : ‖coeffComp w.1 0‖ ≤ 1) (hφ : ‖w.2.2 0‖ ≤ 1) :
    (1 / 2 : ℝ) <
      costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data) w := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_strict_bound_of_norm_le_one hφ
  let zX := embedData erratum1Embed 1 erratum1Data
  let β := betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2 w
  have hβ : ‖β‖ ≤ ρ := by
    calc ‖β‖ ≤ ρ * ‖coeffComp w.1 0‖ := norm_betaMap_erratum1_le w hρ0 hρ
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hα hρ0
      _ = ρ := mul_one _
  have htri : ‖zX‖ ≤ ‖zX - β‖ + ‖β‖ := by
    calc ‖zX‖ = ‖zX - β + β‖ := by rw [sub_add_cancel]
      _ ≤ ‖zX - β‖ + ‖β‖ := norm_add_le _ _
  have hzX : ‖zX‖ = 2 := norm_embedData_erratum1Data
  have hdiff_gt : 1 < ‖zX - β‖ := by linarith
  have hsq_gt : 1 < ‖zX - β‖ ^ 2 := by nlinarith
  rw [costFunctional_def]
  change (1 / 2 : ℝ) < (1 / 2 : ℝ) * ‖zX - β‖ ^ 2
  linarith

private lemma isFiniteMeasure_Ioo_opens_zero_one :
    IsFiniteMeasure
      (volume.restrict
        (((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ))) := by
  change IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1))
  infer_instance

private noncomputable def w1pConstZeroOne (c : ℝ) : PathScalarSpace 1 :=
  let : IsFiniteMeasure
      (volume.restrict
        (((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ))) :=
    isFiniteMeasure_Ioo_opens_zero_one
  TauCeti.W1p.const c

private lemma norm_w1pConstZeroOne (c : ℝ) :
    ‖w1pConstZeroOne c‖ = |c| := by
  let : IsFiniteMeasure
      (volume.restrict
        (((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ))) :=
    isFiniteMeasure_Ioo_opens_zero_one
  have hsq : ‖w1pConstZeroOne c‖ ^ 2 = c ^ 2 := by
    rw [w1pConstZeroOne, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.value_const, TauCeti.W1p.gradient_const, norm_zero]
    change ‖Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) c‖ ^ 2 + 0 ^ 2 = c ^ 2
    rw [norm_lp_const_Ioo_zero_one, Real.norm_eq_abs, sq_abs]
    ring
  calc ‖w1pConstZeroOne c‖
      = Real.sqrt (‖w1pConstZeroOne c‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (c ^ 2) := by rw [hsq]
    _ = |c| := Real.sqrt_sq_eq_abs c

private lemma pathRep_w1pConstZeroOne (c t : ℝ) :
    pathRep zero_lt_one (w1pConstZeroOne c) t = c := by
  let : IsFiniteMeasure
      (volume.restrict
        (((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ))) :=
    isFiniteMeasure_Ioo_opens_zero_one
  rw [pathRep_def, w1pConstZeroOne, TauCeti.W1p.intervalRepresentativeL_const]
  rfl

private noncomputable def erratum1MinSeq (k : ℕ) :
    CombinedSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 :=
  (coeffOfComps (fun _ ↦ Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)),
    ((WithLp.equiv 2 (Fin 1 → PathScalarSpace 1)).symm
        (fun _ ↦ w1pConstZeroOne (erratum1Mid (k + 1))),
      (WithLp.equiv 2 (Fin 1 → lp (fun _ : ℕ ↦ ℝ) 2)).symm
        (fun _ ↦ l2Single (k + 1) 1)))

private lemma erratum1MinSeq_mem_admissibleSet (k : ℕ) :
    erratum1MinSeq k ∈ admissibleSet (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1 := by
  rw [mem_admissibleSet_iff]
  intro i
  fin_cases i
  refine ⟨?_, ?_, ?_⟩
  · change ‖l2Single (k + 1) 1‖ ≤ 1
    rw [norm_l2Single, abs_one]
  · simp only [erratum1MinSeq, coeffComp_coeffOfComps]
    rw [norm_lp_const_Ioo_zero_one]
    norm_num
  · change ‖w1pConstZeroOne (erratum1Mid (k + 1))‖ ≤ 1
    rw [norm_w1pConstZeroOne]
    exact erratum1Mid_norm_le_one (k + 1)

private lemma erratum1MinSeq_cost_eq (k : ℕ) :
    costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
      (embedData erratum1Embed 1 erratum1Data) (erratum1MinSeq k) =
      (1 / 2 : ℝ) * (2 - ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
  let r_k : ℝ := ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)
  have hop :
      erratum1Op 0 (erratum1Mid (k + 1)) (erratum1Embed (l2Single (k + 1) 1)) =
        l2Single 0 r_k := by
    rw [erratum1Op_embed_eq_single]
    congr 1
    rw [tsum_eq_single (k + 1)]
    · simp [l2Single, erratum1Theta, erratum1Tent_mid, r_k]
    · intro m hm
      simp [l2Single, Pi.single_eq_of_ne hm]
  have hβ_ae :
      (betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
          (erratum1MinSeq k) : ℝ → lp (fun _ : ℕ ↦ ℝ) 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ ↦ l2Single 0 r_k := by
    have hcoeff_ae :
        (coeffComp (erratum1MinSeq k).1 0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun _ ↦ (1 : ℝ) := by
      simp only [erratum1MinSeq, coeffComp_coeffOfComps]
      exact Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
    filter_upwards [betaMap_apply_ae zero_lt_one erratum1Embed erratum1Op
      erratum1_transformedModesInL2 (erratum1MinSeq k), hcoeff_ae] with t ht hc
    rw [ht, Fin.sum_univ_one, hc, one_smul]
    change erratum1Op 0
      (pathRep zero_lt_one (w1pConstZeroOne (erratum1Mid (k + 1))) t)
      (erratum1Embed (l2Single (k + 1) 1)) = l2Single 0 r_k
    rw [pathRep_w1pConstZeroOne, hop]
  have hdiff_eq :
      embedData erratum1Embed 1 erratum1Data -
        betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
          (erratum1MinSeq k) =
        Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (l2Single 0 (2 - r_k)) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (embedData erratum1Embed 1 erratum1Data)
        (betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
          (erratum1MinSeq k)),
      embedData_erratum1Data_ae, hβ_ae,
      Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (l2Single 0 (2 - r_k))]
      with t hsub hz hβ hconst
    rw [hsub, Pi.sub_apply, hz, hβ]
    change l2Single 0 2 - l2Single 0 r_k =
      (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (l2Single 0 (2 - r_k)) :
        ℝ → lp (fun _ : ℕ ↦ ℝ) 2) t
    rw [hconst]
    ext n
    simp [l2Single, lp.single_apply, Pi.single_apply]
  rw [costFunctional_def, hdiff_eq, norm_lp_const_Ioo_zero_one, norm_l2Single, sq_abs]

private lemma tendsto_erratum1MinSeq_cost :
    Tendsto (fun k : ℕ ↦
        costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
          (embedData erratum1Embed 1 erratum1Data) (erratum1MinSeq k))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have heq : (fun k : ℕ ↦
        costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
          (embedData erratum1Embed 1 erratum1Data) (erratum1MinSeq k)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 + ((k : ℝ) + 2)⁻¹) ^ 2 := by
    ext k
    rw [erratum1MinSeq_cost_eq]
    congr 2
    have hpos : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
    ring
  rw [heq]
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbase : Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  simpa using (hbase.pow 2).const_mul (1 / 2 : ℝ)

/-- Without `LocallyOpNormBounded`, the constrained optimization problem on `𝒜₁` need not admit a
minimizer even when `X` is a Hilbert space, `Y` is reflexive and compactly embedded with dense
range, and `TransformationAssumption` and `TransformedModesInL2` hold. -/
theorem erratum1_no_constrained_minimizer :
    ¬ ∃ w_star ∈ admissibleSet (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1,
      IsMinOn
        (costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
          (embedData erratum1Embed 1 erratum1Data))
        (admissibleSet (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1) w_star := by
  rintro ⟨w_star, hw_mem, hw_min⟩
  rcases (mem_admissibleSet_iff.mp hw_mem) 0 with ⟨hφ, hα, _⟩
  have hgt := erratum1_cost_gt_half_of_le_one hα hφ
  have hle_seq : ∀ k : ℕ,
      costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data) w_star ≤
      costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data) (erratum1MinSeq k) :=
    fun k ↦ isMinOn_iff.mp hw_min (erratum1MinSeq k) (erratum1MinSeq_mem_admissibleSet k)
  have hle_half :
      costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data) w_star ≤ 1 / 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_erratum1MinSeq_cost
      (Eventually.of_forall hle_seq)
  linarith

/-- Without `LocallyOpNormBounded`, the unconstrained penalized optimization problem with
`canonicalPenalty` and `λ = 10 > 0` need not admit a global minimizer over `𝒵`. -/
theorem erratum1_no_penalized_minimizer :
    ¬ ∃ w_star : CombinedSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 1,
      IsMinOn (fun w ↦
          penalizedCost zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
            (embedData erratum1Embed 1 erratum1Data)
            (canonicalPenalty (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1) w 10)
        Set.univ w_star := by
  rintro ⟨w_star, hw_min⟩
  have hΛ := canonicalPenalty_satisfies_assumption (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1
  have hgt : (1 / 2 : ℝ) <
      penalizedCost zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data)
        (canonicalPenalty (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1) w_star 10 := by
    let s : ℝ := max ‖coeffComp w_star.1 0‖ ‖w_star.2.2 0‖
    have hs_α : ‖coeffComp w_star.1 0‖ ≤ s := le_max_left _ _
    have hs_φ : ‖w_star.2.2 0‖ ≤ s := le_max_right _ _
    have hpen_ge_sub : s - 1 ≤ canonicalPenalty (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1 w_star := by
      rw [canonicalPenalty_def, Fin.sum_univ_one]
      refine (sub_le_sub_right ?_ 1).trans (le_max_right 0 _)
      exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    by_cases hs1 : s ≤ 1
    · have hJ := erratum1_cost_gt_half_of_le_one (hs_α.trans hs1) (hs_φ.trans hs1)
      have hpen0 : 0 ≤ canonicalPenalty (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1 w_star := hΛ.nonneg w_star
      rw [penalizedCost_def]
      linarith
    · push Not at hs1
      let δ : ℝ := s - 1
      have hδ_pos : 0 < δ := sub_pos.mpr hs1
      have hs_eq : s = 1 + δ := by ring
      by_cases hδ_big : (1 / 10 : ℝ) ≤ δ
      · have hJ0 := costFunctional_nonneg zero_lt_one erratum1Embed erratum1Op
          erratum1_transformedModesInL2 (embedData erratum1Embed 1 erratum1Data) w_star
        rw [penalizedCost_def]
        linarith
      · push Not at hδ_big
        have hβ_le :
            ‖betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2 w_star‖ ≤
              (1 + δ) ^ 2 := by
          have h1 := norm_betaMap_erratum1_le w_star (norm_nonneg (w_star.2.2 0))
            (fun q ↦ norm_erratum1Op_embed_le 0 q (w_star.2.2 0))
          have h2 : ‖w_star.2.2 0‖ * ‖coeffComp w_star.1 0‖ ≤ s * s :=
            mul_le_mul hs_φ hs_α (norm_nonneg _) (le_trans (norm_nonneg _) hs_φ)
          calc ‖betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2 w_star‖
              ≤ ‖w_star.2.2 0‖ * ‖coeffComp w_star.1 0‖ := h1
            _ ≤ s * s := h2
            _ = (1 + δ) ^ 2 := by rw [hs_eq, sq]
        let zX := embedData erratum1Embed 1 erratum1Data
        let β := betaMap zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2 w_star
        have htri : ‖zX‖ ≤ ‖zX - β‖ + ‖β‖ := by
          calc ‖zX‖ = ‖zX - β + β‖ := by rw [sub_add_cancel]
            _ ≤ ‖zX - β‖ + ‖β‖ := norm_add_le _ _
        have hzX : ‖zX‖ = 2 := norm_embedData_erratum1Data
        have h2_pos : 0 ≤ 2 - (1 + δ) ^ 2 := by nlinarith
        have hdiff_ge : 2 - (1 + δ) ^ 2 ≤ ‖zX - β‖ := by linarith
        have hsq_ge : (2 - (1 + δ) ^ 2) ^ 2 ≤ ‖zX - β‖ ^ 2 :=
          pow_le_pow_left₀ h2_pos hdiff_ge 2
        have hJ_ge : (1 / 2 : ℝ) * (2 - (1 + δ) ^ 2) ^ 2 ≤
            costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
              zX w_star := by
          rw [costFunctional_def]
          exact mul_le_mul_of_nonneg_left hsq_ge (by positivity)
        have hpoly_eq :
            (1 / 2 : ℝ) * (2 - (1 + δ) ^ 2) ^ 2 + 10 * δ - 1 / 2 =
              8 * δ + δ ^ 2 + 2 * δ ^ 3 + (1 / 2 : ℝ) * δ ^ 4 := by
          ring
        have hpoly_pos : 0 < 8 * δ + δ ^ 2 + 2 * δ ^ 3 + (1 / 2 : ℝ) * δ ^ 4 := by positivity
        rw [penalizedCost_def]
        linarith
  have hle_seq : ∀ k : ℕ,
      penalizedCost zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data)
        (canonicalPenalty (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1) w_star 10 ≤
      costFunctional zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data) (erratum1MinSeq k) := by
    intro k
    have hpen_zero :
        canonicalPenalty (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1 (erratum1MinSeq k) = 0 :=
      (hΛ.eq_zero_iff (erratum1MinSeq k)).mpr (erratum1MinSeq_mem_admissibleSet k)
    have hmin := isMinOn_iff.mp hw_min (erratum1MinSeq k) (mem_univ _)
    simpa [penalizedCost_def, hpen_zero] using hmin
  have hle_half :
      penalizedCost zero_lt_one erratum1Embed erratum1Op erratum1_transformedModesInL2
        (embedData erratum1Embed 1 erratum1Data)
        (canonicalPenalty (lp (fun _ : ℕ ↦ ℝ) 2) 1 1 1) w_star 10 ≤ 1 / 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_erratum1MinSeq_cost
      (Eventually.of_forall hle_seq)
  linarith

end Erratum1

section Erratum2

private lemma erratum2_innerProdPath_eval (c₀ c₁ : ℝ) :
    innerProdPath (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
      (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2)
      0 ![c₀, c₁] 0 ![sinMode, cosMode] 0 = -c₀ * c₁ * Real.pi := by
  let ι := h1PerEmbed (2 * Real.pi) Real.two_pi_pos
  let T_op := periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2
  have hder : pathDerivOp T_op ι 0 sinMode 0 = -ι cosMode := by
    rw [pathDerivOp_periodicShiftOp, periodicShiftL_zero, gradient_sinMode_eq_h1PerEmbed_cosMode]
  rw [innerProdPath_def]
  change ⟪(∑ j : Fin 2, (![c₀, c₁] : Fin 2 → ℝ) j • T_op j 0 (ι (![sinMode, cosMode] j))) - 0,
      (![c₀, c₁] : Fin 2 → ℝ) 0 • pathDerivOp T_op ι 0 sinMode 0⟫_ℝ = -c₀ * c₁ * Real.pi
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, hder,
    T_op, periodicShiftOp_apply, periodicShiftL_zero]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, inner_neg_right, inner_neg_right, inner_h1PerEmbed_sinMode_cosMode,
    real_inner_self_eq_norm_sq, norm_sq_h1PerEmbed_cosMode]
  ring

private lemma erratum2_modes_in_span :
    ∀ j : Fin 2,
      (![sinMode, cosMode] : Fin 2 → H1Per (2 * Real.pi) Real.two_pi_pos) j =
        ∑ k : Fin 2, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) j k •
          (![sinMode, cosMode] : Fin 2 → H1Per (2 * Real.pi) Real.two_pi_pos) k := by
  intro j
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- On `H¹_per(0, 2π)` with basis `![sinMode, cosMode]`, modes `φ = ![sinMode, cosMode]`, and
coefficients `a = ![1, 2]`, the repaired formula `spatialApproxPath` equals the exact path inner
product `innerProdPath = -2π`. -/
theorem erratum2_spatialApproxPath_eq_innerProdPath :
    spatialApproxPath (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
        (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2)
        ![sinMode, cosMode] 0 ![1, 2] 0 ![![1, 0], ![0, 1]] 0 = -2 * Real.pi ∧
      innerProdPath (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
        (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2)
        0 ![1, 2] 0 ![sinMode, cosMode] 0 = -2 * Real.pi := by
  have hD := (periodicShift_satisfies_assumptions (2 * Real.pi) Real.two_pi_pos 2
    zero_lt_one).2.2.2
  have hz : (0 : Lp ℝ 2 (volume.restrict (Ioo 0 (2 * Real.pi)))) =
      ∑ k : Fin 2, (0 : Fin 2 → ℝ) k •
        h1PerEmbed (2 * Real.pi) Real.two_pi_pos (![sinMode, cosMode] k) := by
    simp
  have hinner : innerProdPath (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
      (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2)
      0 ![1, 2] 0 ![sinMode, cosMode] 0 = -2 * Real.pi := by
    simpa using erratum2_innerProdPath_eval 1 2
  have hspatial := spatialApproxPath_eq_innerProdPath (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
    (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) ![sinMode, cosMode] 0 ![1, 2] 0
    ![![1, 0], ![0, 1]] hD hz erratum2_modes_in_span 0
  exact ⟨hspatial.trans hinner, hinner⟩

/-- Omitting `α_j` in `spatialApproxPathPaper` produces `-π` instead of the exact path inner
product `-2π` even when the data and modes lie in `span(ψ₁, ψ₂)`. -/
theorem erratum2_spatialApproxPathPaper_ne_innerProdPath :
    spatialApproxPathPaper (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
        (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2)
        ![sinMode, cosMode] 0 ![1, 2] 0 ![![1, 0], ![0, 1]] 0 = -Real.pi ∧
      spatialApproxPathPaper (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
        (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2)
        ![sinMode, cosMode] 0 ![1, 2] 0 ![![1, 0], ![0, 1]] 0 ≠
      innerProdPath (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
        (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2)
        0 ![1, 2] 0 ![sinMode, cosMode] 0 := by
  let ι := h1PerEmbed (2 * Real.pi) Real.two_pi_pos
  let T_op := periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2
  have hD := (periodicShift_satisfies_assumptions (2 * Real.pi) Real.two_pi_pos 2
    zero_lt_one).2.2.2
  have hz : (0 : Lp ℝ 2 (volume.restrict (Ioo 0 (2 * Real.pi)))) =
      ∑ k : Fin 2, (0 : Fin 2 → ℝ) k • ι (![sinMode, cosMode] k) := by
    simp
  have hpaper_eq_ones :
      spatialApproxPathPaper ι T_op ![sinMode, cosMode] 0 ![1, 2] 0 ![![1, 0], ![0, 1]] 0 =
        spatialApproxPath ι T_op ![sinMode, cosMode] 0 ![1, 1] 0 ![![1, 0], ![0, 1]] 0 := by
    rw [spatialApproxPathPaper_def, spatialApproxPath_def]
    simp [Fin.sum_univ_two]
  have hspatial_ones := spatialApproxPath_eq_innerProdPath ι T_op ![sinMode, cosMode] 0 ![1, 1] 0
    ![![1, 0], ![0, 1]] hD hz erratum2_modes_in_span 0
  have hinner_ones : innerProdPath ι T_op 0 ![1, 1] 0 ![sinMode, cosMode] 0 = -Real.pi := by
    simpa using erratum2_innerProdPath_eval 1 1
  have hpaper_val :
      spatialApproxPathPaper ι T_op ![sinMode, cosMode] 0 ![1, 2] 0 ![![1, 0], ![0, 1]] 0 =
        -Real.pi :=
    hpaper_eq_ones.trans (hspatial_ones.trans hinner_ones)
  refine ⟨hpaper_val, ?_⟩
  rw [hpaper_val, erratum2_spatialApproxPath_eq_innerProdPath.2]
  linarith [Real.pi_pos]

end Erratum2

section NonVacuity

private lemma cosMode_ne_zero : cosMode ≠ 0 := by
  intro h
  have hsq := norm_sq_h1PerEmbed_cosMode
  rw [h, map_zero, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [Real.pi_pos]

private lemma sinMode_ne_zero : sinMode ≠ 0 := by
  intro h
  have hgrad := gradient_sinMode_eq_h1PerEmbed_cosMode
  have hzero : (sinMode : PathScalarSpace (2 * Real.pi)) = 0 := by simp [h]
  rw [hzero, ← TauCeti.W1p.gradientL_apply, map_zero] at hgrad
  have hcos : cosMode = 0 :=
    injective_h1PerEmbed (2 * Real.pi) Real.two_pi_pos
      (hgrad.symm.trans (map_zero (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)).symm)
  exact cosMode_ne_zero hcos

private lemma embedData_z_ex_ne_zero :
    embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one) ≠ 0 := by
  intro hz0
  let ι := h1PerEmbed (2 * Real.pi) Real.two_pi_pos
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      t ∈ Ioo (0 : ℝ) 1 ∧ t ^ (-(1 / 3 : ℝ)) • ι cosMode = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      embedData_apply_ae ι 1 (z_ex zero_lt_one), z_ex_apply_ae zero_lt_one,
      Lp.coeFn_zero (Lp ℝ 2 (volume.restrict (Ioo 0 (2 * Real.pi)))) 2
        (volume.restrict (Ioo (0 : ℝ) 1))] with t htIoo hemb hz hzero
    refine ⟨htIoo, ?_⟩
    have hval : (embedData ι 1 (z_ex zero_lt_one) : ℝ → _) t = 0 := by
      rw [hz0]
      exact hzero
    rw [hemb, hz, z_fn_def, map_smul] at hval
    exact hval
  have hneBot : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := by
    rw [ae_neBot]
    intro hbot
    have hm : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 0 := by simp [hbot]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
    norm_num at hm
  obtain ⟨t, htIoo, hsmul⟩ := hae.exists
  have ht_pos : (0 : ℝ) < t ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos htIoo.1 _
  rcases smul_eq_zero.mp hsmul with hscalar | hvec
  · exact ht_pos.ne' hscalar
  · exact cosMode_ne_zero
      (injective_h1PerEmbed (2 * Real.pi) Real.two_pi_pos (hvec.trans (map_zero ι).symm))

/-- The periodic Sobolev space `H¹_per(0, L)` is densely embedded in `L²(0, L)`. -/
theorem denseRange_h1PerEmbed (L : ℝ) (hL : 0 < L) :
    DenseRange (h1PerEmbed L hL) := by
  refine (TauCeti.W1p0.denseRange_valueL_two
    (mu := volume) (Omega := ⟨Set.Ioo 0 L, isOpen_Ioo⟩)).mono ?_
  rintro _ ⟨u, rfl⟩
  have htr : TauCeti.W1p.intervalTraceL (p := 2) hL (u : PathScalarSpace L) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hL u.2
  have hmem : (u : PathScalarSpace L) ∈ H1Per L hL := by
    rw [mem_h1Per_iff, htr]
    rfl
  refine ⟨⟨(u : PathScalarSpace L), hmem⟩, ?_⟩
  rw [h1PerEmbed_apply]
  exact (TauCeti.W1p0.valueL_apply u).symm

/-- Joint non-vacuity on the intended periodic flow domain `Y = H¹_per(0, 2π)` compactly and
densely embedded in `X = L²(0, 2π)` with `r = 2`, `T = 1`, `C = 1`, periodic shift family
`periodicShiftOp`, and nonzero flow data `z_ex(t, x) = t^(-1/3) cos(x)`: all space, operator,
derivative, and penalty assumptions hold simultaneously, both constrained and penalized minimizers
exist, and `costFunctional` admits partial Fréchet derivatives at every point `w ∈ 𝒵`. -/
theorem intended_domain_nonvacuity :
    sinMode ≠ 0 ∧
    cosMode ≠ 0 ∧
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (H1Per (2 * Real.pi) Real.two_pi_pos)) ∧
    Function.Injective (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) ∧
    DenseRange (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) ∧
    IsCompactOperator (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) ∧
    TransformationAssumption (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
      (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) ∧
    UniformlyOpNormBounded (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) ∧
    LocallyOpNormBounded (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) ∧
    TransformationDerivAssumption zero_lt_one (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
      (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) ∧
    embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one) ≠ 0 ∧
    PenaltyFunctionalAssumption (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1 1
      (canonicalPenalty (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1 1) ∧
    ∃ hL2 : TransformedModesInL2 zero_lt_one (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
        (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2),
      (∃ w_star ∈ admissibleSet (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1 1,
        IsMinOn
          (costFunctional zero_lt_one (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
            (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hL2
            (embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one)))
          (admissibleSet (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1 1) w_star) ∧
      (∀ {lam : ℝ}, 0 < lam →
        ∃ w_pen : CombinedSpace (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1,
          IsMinOn (fun w ↦
              penalizedCost zero_lt_one (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
                (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hL2
                (embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one))
                (canonicalPenalty (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1 1) w lam)
            Set.univ w_pen) ∧
      (∀ w : CombinedSpace (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1,
        ∃ (fα : CoeffSpace 2 1 →L[ℝ] ℝ)
          (fp : PathSpace 2 1 →L[ℝ] ℝ)
          (fφ : ModeSpace (H1Per (2 * Real.pi) Real.two_pi_pos) 2 →L[ℝ] ℝ),
          HasFDerivAt
            (fun α ↦ costFunctional zero_lt_one (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
              (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hL2
              (embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one))
              (α, w.2.1, w.2.2)) fα w.1 ∧
          HasFDerivAt
            (fun p ↦ costFunctional zero_lt_one (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
              (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hL2
              (embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one))
              (w.1, p, w.2.2)) fp w.2.1 ∧
          HasFDerivAt
            (fun φ ↦ costFunctional zero_lt_one (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
              (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hL2
              (embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one))
              (w.1, w.2.1, φ)) fφ w.2.2) := by
  rcases periodicShift_satisfies_assumptions (2 * Real.pi) Real.two_pi_pos 2 zero_lt_one with
    ⟨hA, hUnif, hL2, hD⟩
  have hRef := h1Per_surjective_inclusionInDoubleDual (2 * Real.pi) Real.two_pi_pos
  have hDense := denseRange_h1PerEmbed (2 * Real.pi) Real.two_pi_pos
  have hComp := isCompactOperator_h1PerEmbed (2 * Real.pi) Real.two_pi_pos
  have hBdd := hUnif.locallyOpNormBounded
  have hPen := canonicalPenalty_satisfies_assumption (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1 1
  refine ⟨sinMode_ne_zero, cosMode_ne_zero, hRef,
    injective_h1PerEmbed (2 * Real.pi) Real.two_pi_pos, hDense, hComp, hA, hUnif, hBdd, hD,
    embedData_z_ex_ne_zero, hPen, hL2, ?_, ?_, ?_⟩
  · exact exists_minimizer_admissibleSet hRef zero_lt_one
      (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) hComp (z_ex zero_lt_one)
      (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hA hL2 hBdd zero_lt_one
  · intro lam hlam
    exact exists_minimizer_penalizedCost hRef zero_lt_one
      (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) hComp (z_ex zero_lt_one)
      (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hA hL2 hBdd
      (canonicalPenalty (H1Per (2 * Real.pi) Real.two_pi_pos) 2 1 1) hPen hlam
  · intro w
    have hLinf := memLp_top_transformedMode zero_lt_one hA w
    have hOpL2 := memLp_mul_opNorm_of_uniformlyOpNormBounded zero_lt_one hA hDense hUnif w
    obtain ⟨h1, h2, h3⟩ := hasFDerivAt_costFunctional_partials zero_lt_one
      (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
      (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 2) hL2 hD
      (embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 1 (z_ex zero_lt_one)) w hLinf hOpL2
    exact ⟨_, _, _, h1, h2, h3⟩

end NonVacuity

end Papers.arxiv_2107_03481
