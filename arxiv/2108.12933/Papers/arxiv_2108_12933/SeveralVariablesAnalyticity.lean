module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12933.HahnValuation
public import Papers.arxiv_2108_12933.SeveralVariablesExamples

/-!
# Analyticity of Multivariate $\mathrm{WLUD}^\infty$ Functions

This module formalizes the multivariate Taylor series convergence and analyticity theorem from
Section 3 of Khodr Shamseddine, *"On the analyticity of $\mathrm{WLUD}^\infty$ functions of one
variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete non-Archimedean
valued field"* (`arXiv:2108.12933v2`), proved under standard Lean axioms, together with a
concrete non-polynomial two-variable witness on the canonical real-closed Hahn field
`Lex (HahnSeries ℚ ℝ)`:

1. **Ultrametric convergence of multivariate Taylor series**: Over a complete non-Archimedean
   ordered field `𝒩` with Archimedean skeleton group, if the supremum over `l : Fin j → Fin n` of
   `-λ(∂^l f(x₀)) / j` has `limsup` strictly below `λ(|v|)`, then
   `λ((1 / j!) [(v · ∇)^j f](x₀)) → ⊤` as `j → ∞` and the directional Taylor series converges
   unconditionally in `𝒩` (`Nonarchimedean.exists_hasSum_dirIterDeriv_of_limsup_lt`).
2. **Analyticity of multivariate $\mathrm{WLUD}^\infty$ functions**: If `f : (Fin n → 𝒩) → 𝒩`
   satisfies `IsWLUDMvOrderWithRadiusAt k f A x₀ 1 (δ k)` for every `k : ℕ` together with the
   iterated-partial-derivative and radius valuation growth bounds
   `limsup_{j → ∞} (⨆ l : Fin j → Fin n, -λ(∂^l f(x₀)) / j) < ⊤` and `limsup_{k → ∞} λ(δ_k) < ⊤`,
   then there exists an open neighborhood `U ⊆ A` of `x₀` on which `f` is infinitely often
   multivariate-differentiable and for every `η ∈ U`, the multivariate Taylor series of `f`
   centered at `x₀` converges to `f(η)` (`Nonarchimedean.analytic_of_isWLUDMvInftyAt`).
3. **Intended-domain non-polynomial multivariate witness on `Lex (HahnSeries ℚ ℝ)`**: Simultaneous
   verification of all hypotheses and the analyticity conclusion for the rational benchmark
   `F₀(x) = (1 - x 0 - x 1)⁻¹` on `A₀ = {x : Fin 2 → 𝒩₀ | maxNorm x < 1 / 6}` with explicit
   `ε = 1` radii `δ₀(k) = 1 / 3 ^ (k + 2)` and non-vanishing iterated partial derivatives
   `∂^l F₀(0) = j! ≠ 0` (`Nonarchimedean.rationalBenchmark_analytic_witness_lex_hahnSeries`).

## Main declarations

* `Nonarchimedean.exists_hasSum_dirIterDeriv_of_limsup_lt`: ultrametric valuation-growth
  convergence of the multivariate directional Taylor series in `𝒩`.
* `Nonarchimedean.analytic_of_isWLUDMvInftyAt`: analyticity and Taylor expansion around `x₀` of
  multivariate $\mathrm{WLUD}^\infty$ functions under partial-derivative and radius valuation
  growth bounds (for all dimensions `n : ℕ`, including `n = 0`).
* `Nonarchimedean.rationalBenchmark_analytic_witness_lex_hahnSeries`: concrete non-polynomial
  two-variable witness `F₀(x) = (1 - x 0 - x 1)⁻¹` on `Lex (HahnSeries ℚ ℝ)`.

## Source correspondence

* Section 3, proof of `` (lines 453–492 of `arXiv:2108.12933v2`):
  `Nonarchimedean.exists_hasSum_dirIterDeriv_of_limsup_lt`.
* Section 3, `` (lines 407–512 of `arXiv:2108.12933v2`):
  `Nonarchimedean.analytic_of_isWLUDMvInftyAt`,
  `Nonarchimedean.rationalBenchmark_analytic_witness_lex_hahnSeries`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2108_12933

open scoped _root_.Papers.arxiv_2108_12933.FiniteArchimedeanClass Nonarchimedean
open scoped _root_.Papers.arxiv_2108_12933.HahnSeries

namespace Nonarchimedean

/-! ### 1. Valuation Helpers for Multivariate Taylor Terms -/

private lemma exists_real_pair_between {a b : EReal} (h : a < b) :
    ∃ r₁ r₂ : ℝ, a < (r₁ : EReal) ∧ r₁ < r₂ ∧ (r₂ : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl ⊥ h).elim
    | coe y =>
      exact ⟨y - 2, y - 1, EReal.bot_lt_coe _, by linarith,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top =>
      exact ⟨0, 1, EReal.bot_lt_coe _, zero_lt_one, EReal.coe_lt_top _⟩
  | coe x =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot h).elim
    | coe y =>
      have hxy : x < y := EReal.coe_lt_coe_iff.mp h
      exact ⟨(2 * x + y) / 3, (x + 2 * y) / 3,
        EReal.coe_lt_coe_iff.mpr (by linarith), by linarith,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top =>
      exact ⟨x + 1, x + 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        by linarith, EReal.coe_lt_top _⟩
  | top => exact (not_top_lt h).elim

section TaylorPolyHelpers

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]

private lemma mvTaylorPoly_eq_sum_range {n : ℕ} (k : ℕ) (f : (Fin n → 𝒩) → 𝒩)
    (ξ η : Fin n → 𝒩) :
    mvTaylorPoly k f ξ η =
      ∑ j ∈ Finset.range (k + 1), (1 / (j.factorial : 𝒩)) * dirIterDeriv j f ξ (η - ξ) := by
  rw [mvTaylorPoly_def]
  have h0 : f ξ = (1 / ((0 : ℕ).factorial : 𝒩)) * dirIterDeriv 0 f ξ (η - ξ) := by
    rw [dirIterDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  rw [h0, ← Nat.Ico_zero_eq_range, ← Finset.Ico_add_one_right_eq_Icc 1 k]
  exact (Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k)
    (f := fun j ↦ (1 / (j.factorial : 𝒩)) * dirIterDeriv j f ξ (η - ξ))).symm

end TaylorPolyHelpers

section ValuationHelpers

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)]

private lemma coe_neg_mul_le_hahnVal_of_div_lt {x : 𝒩} {j : ℕ} {r : ℝ}
    (hj : 1 ≤ j) (hlt : -hahnVal x / (j : EReal) < (r : EReal)) :
    ((-(j : ℝ) * r : ℝ) : EReal) ≤ hahnVal x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨v, hv⟩ := exists_real_eq_hahnVal_of_ne_zero hx
    rw [← hv] at hlt ⊢
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hdiv : (-(v : EReal)) / (j : EReal) = ((-v / (j : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div]
    rw [hdiv, EReal.coe_lt_coe_iff, div_lt_iff₀ hj_pos] at hlt
    rw [EReal.coe_le_coe_iff]
    linarith

private lemma hahnVal_one_div_factorial_mul (j : ℕ) (x : 𝒩) :
    hahnVal ((1 / (j.factorial : 𝒩)) * x) = hahnVal x := by
  rw [hahnVal_mul, hahnVal_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
    hahnVal_one, hahnVal_factorial, sub_zero, zero_add]

private lemma hahnVal_finset_prod_ge {ι : Type*} (s : Finset ι) (g : ι → 𝒩) {v : ℝ}
    (hg : ∀ m ∈ s, (v : EReal) ≤ hahnVal (g m)) :
    (((s.card : ℝ) * v : ℝ) : EReal) ≤ hahnVal (∏ m ∈ s, g m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat,
      show (((t.card + 1 : ℕ) : ℝ) * v) = v + (t.card : ℝ) * v by push_cast; ring,
      EReal.coe_add, hahnVal_mul]
    exact add_le_add (hg a (Finset.mem_insert_self a t))
      (ih fun m hm ↦ hg m (Finset.mem_insert_of_mem hm))

private lemma hahnVal_maxNorm_le_apply {n : ℕ} (v : Fin n → 𝒩) (i : Fin n) :
    hahnVal (maxNorm v) ≤ hahnVal (v i) := by
  refine hahnVal_le_of_abs_ge ?_
  rw [abs_of_nonneg (maxNorm_nonneg v)]
  exact abs_apply_le_maxNorm v i

end ValuationHelpers

/-! ### 2. Analyticity of Multivariate $\mathrm{WLUD}^\infty$ Functions -/

section MultivariateAnalyticity

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [UniformSpace 𝒩] [OrderTopology 𝒩] [IsUniformAddGroup 𝒩] [CompleteSpace 𝒩]

/-- Ultrametric root-test convergence for multivariate directional Taylor series in `𝒩`: if
`limsup_{j → ∞} (⨆ l : Fin j → Fin n, -hahnVal (iterPartialDeriv l f x₀) / j) <
hahnVal (maxNorm v)`, then `hahnVal ((1 / j!) * dirIterDeriv j f x₀ v) → ⊤` as `j → ∞` and the
series `∑_{j=0}^∞ (1 / j!) * dirIterDeriv j f x₀ v` converges unconditionally in `𝒩`. -/
theorem exists_hasSum_dirIterDeriv_of_limsup_lt {n : ℕ} {f : (Fin n → 𝒩) → 𝒩}
    {x₀ v : Fin n → 𝒩}
    (h : Filter.limsup
      (fun j : ℕ ↦ ⨆ l : Fin j → Fin n,
        -hahnVal (iterPartialDeriv l f x₀) / (j : EReal)) Filter.atTop <
      hahnVal (maxNorm v)) :
    Tendsto (fun j : ℕ ↦ hahnVal ((1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ v))
      atTop (𝓝 ⊤) ∧
      ∃ S : 𝒩, HasSum (fun j : ℕ ↦ (1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ v) S := by
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂⟩ := exists_real_pair_between h
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hr₁)
  have hv_coord : ∀ i : Fin n, (r₂ : EReal) ≤ hahnVal (v i) :=
    fun i ↦ hr₂.le.trans (hahnVal_maxNorm_le_apply v i)
  have htop : Tendsto (fun j : ℕ ↦ hahnVal ((1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ v))
      atTop (𝓝 ⊤) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro B
    obtain ⟨N₁, hN₁⟩ := Archimedean.arch (B + 1) (sub_pos.mpr hr₁₂)
    filter_upwards [eventually_ge_atTop (max M (N₁ + 1))] with j hj
    have hjN₁ : N₁ + 1 ≤ j := le_of_max_le_right hj
    have hj1 : 1 ≤ j := (Nat.succ_pos N₁).trans_le hjN₁
    have hjM : M ≤ j := le_of_max_le_left hj
    have hdir_ge : Real.toEReal ((j : ℝ) * (r₂ - r₁)) ≤ hahnVal (dirIterDeriv j f x₀ v) := by
      rw [dirIterDeriv_def]
      refine hahnVal_finset_sum_ge _ _ fun l _ ↦ ?_
      have hl_lt : -hahnVal (iterPartialDeriv l f x₀) / (j : EReal) < (r₁ : EReal) :=
        (le_iSup (fun l' : Fin j → Fin n ↦
          -hahnVal (iterPartialDeriv l' f x₀) / (j : EReal)) l).trans_lt (hM j hjM)
      have hderiv_ge : Real.toEReal (-(j : ℝ) * r₁) ≤ hahnVal (iterPartialDeriv l f x₀) :=
        coe_neg_mul_le_hahnVal_of_div_lt hj1 hl_lt
      have hprod_ge : Real.toEReal ((j : ℝ) * r₂) ≤ hahnVal (∏ m : Fin j, v (l m)) := by
        have hcard := hahnVal_finset_prod_ge (Finset.univ : Finset (Fin j))
          (fun m ↦ v (l m)) fun m _ ↦ hv_coord (l m)
        simpa only [Finset.card_univ, Fintype.card_fin] using hcard
      rw [hahnVal_mul, show (j : ℝ) * (r₂ - r₁) = -(j : ℝ) * r₁ + (j : ℝ) * r₂ by ring,
        EReal.coe_add]
      exact add_le_add hderiv_ge hprod_ge
    rw [hahnVal_one_div_factorial_mul]
    have hB_lt : Real.toEReal B < Real.toEReal ((j : ℝ) * (r₂ - r₁)) := by
      rw [EReal.coe_lt_coe_iff]
      have hN₁' : B + 1 ≤ (N₁ : ℝ) * (r₂ - r₁) := by simpa [nsmul_eq_mul] using hN₁
      have hle : (N₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_succ_le hjN₁
      calc B < B + 1 := lt_add_one B
        _ ≤ (N₁ : ℝ) * (r₂ - r₁) := hN₁'
        _ ≤ (j : ℝ) * (r₂ - r₁) := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hr₁₂).le
    exact hB_lt.trans_le hdir_ge
  obtain ⟨S, hS, -⟩ := exists_hasSum_of_tendsto_hahnVal_top htop
  exact ⟨htop, S, hS⟩

/-- Analyticity of multivariate $\mathrm{WLUD}^\infty$ functions: if `f : (Fin n → 𝒩) → 𝒩`
satisfies `IsWLUDMvOrderWithRadiusAt k f A x₀ 1 (δ k)` for every `k : ℕ` together with the
valuation growth bounds
`limsup_{j → ∞} (⨆ l : Fin j → Fin n, -hahnVal (iterPartialDeriv l f x₀) / j) < ⊤` and
`limsup_{k → ∞} hahnVal (δ k) < ⊤`, then there exists an open neighborhood `U ⊆ A` of `x₀` on
which `f` is infinitely often multivariate-differentiable and for every `η ∈ U`, the multivariate
Taylor series of `f` centered at `x₀` converges unconditionally and via partial sums to `f η`. -/
theorem analytic_of_isWLUDMvInftyAt {n : ℕ} {A : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    {f : (Fin n → 𝒩) → 𝒩} {δ : ℕ → 𝒩}
    (hδ : ∀ k : ℕ, IsWLUDMvOrderWithRadiusAt k f A x₀ 1 (δ k))
    (hf_limsup : Filter.limsup
      (fun j : ℕ ↦ ⨆ l : Fin j → Fin n,
        -hahnVal (iterPartialDeriv l f x₀) / (j : EReal)) Filter.atTop < ⊤)
    (hδ_limsup : Filter.limsup (fun k : ℕ ↦ hahnVal (δ k)) Filter.atTop < ⊤) :
    ∃ U : Set (Fin n → 𝒩), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ A ∧ HasMvIterDiffInftyOn f U ∧
      ∀ η ∈ U,
        HasSum (fun m : ℕ ↦
          (1 / ((m + 1).factorial : 𝒩)) * dirIterDeriv (m + 1) f x₀ (η - x₀))
          (f η - f x₀) ∧
        Tendsto (fun k : ℕ ↦
          ∑ j ∈ Finset.Icc 1 k, (1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ (η - x₀))
          atTop (𝓝 (f η - f x₀)) ∧
        HasSum (fun j : ℕ ↦ (1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ (η - x₀)) (f η) ∧
        Tendsto (fun k : ℕ ↦ mvTaylorPoly k f x₀ η) atTop (𝓝 (f η)) := by
  let lam₀ : EReal :=
    Filter.limsup
      (fun j : ℕ ↦ ⨆ l : Fin j → Fin n, -hahnVal (iterPartialDeriv l f x₀) / (j : EReal))
      Filter.atTop
  obtain ⟨t, -, ht_gt, -, -⟩ := exists_real_pair_between hδ_limsup
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ht_gt)
  have hB_lt_top : max (max lam₀ (t : EReal)) 0 < ⊤ :=
    max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hf_limsup, EReal.coe_lt_top t⟩, EReal.coe_lt_top 0⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_val⟩ := exists_pos_hahnVal_gt (𝒩 := 𝒩) hB_lt_top
  have hlam₀_lt : lam₀ < hahnVal δ₀ :=
    ((le_max_left lam₀ (t : EReal)).trans (le_max_left _ 0)).trans_lt hδ₀_val
  have ht_lt : (t : EReal) < hahnVal δ₀ :=
    ((le_max_right lam₀ (t : EReal)).trans (le_max_left _ 0)).trans_lt hδ₀_val
  have h0_lt : (0 : EReal) < hahnVal δ₀ := (le_max_right _ 0).trans_lt hδ₀_val
  let U : Set (Fin n → 𝒩) := maxBall x₀ δ₀
  have hδ₀_lt_δk : ∀ k ≥ N, δ₀ < δ k := by
    intro k hk
    obtain ⟨-, -, hδk_pos, -⟩ := (isWLUDMvOrderWithRadiusAt_def k f A x₀ 1 (δ k)).mp (hδ k)
    have habs := abs_lt_abs_of_hahnVal_lt ((hN k hk).trans ht_lt)
    rwa [abs_of_pos hδ₀_pos, abs_of_pos hδk_pos] at habs
  have hU_sub_ball : ∀ k ≥ N, U ⊆ maxBall x₀ (δ k) :=
    fun k hk ↦ maxBall_subset_maxBall (hδ₀_lt_δk k hk).le
  have hU_sub_A : U ⊆ A := by
    obtain ⟨-, -, -, hballN, -⟩ := (isWLUDMvOrderWithRadiusAt_def N f A x₀ 1 (δ N)).mp (hδ N)
    exact (hU_sub_ball N le_rfl).trans hballN
  have hdiff_infty : HasMvIterDiffInftyOn f U := by
    refine (hasMvIterDiffInftyOn_def f U).mpr fun k ↦ ?_
    let K : ℕ := max k N
    obtain ⟨-, -, -, -, hdiffK, -⟩ := (isWLUDMvOrderWithRadiusAt_def K f A x₀ 1 (δ K)).mp (hδ K)
    exact (hdiffK.mono_set (hU_sub_ball K (le_max_right k N))).mono_order (le_max_left k N)
  refine ⟨U, isOpen_maxBall x₀ δ₀, self_mem_maxBall x₀ hδ₀_pos, hU_sub_A, hdiff_infty,
    fun η hη ↦ ?_⟩
  have hnorm_lt : maxNorm (η - x₀) < δ₀ := mem_maxBall_iff.mp hη
  have hnorm_val : hahnVal δ₀ ≤ hahnVal (maxNorm (η - x₀)) := by
    refine hahnVal_le_of_abs_ge ?_
    rw [abs_of_nonneg (maxNorm_nonneg (η - x₀)), abs_of_pos hδ₀_pos]
    exact hnorm_lt.le
  obtain ⟨-, S, hS_hasSum⟩ :=
    exists_hasSum_dirIterDeriv_of_limsup_lt (hlam₀_lt.trans_le hnorm_val)
  have hS_tendsto : Tendsto (fun k : ℕ ↦ mvTaylorPoly k f x₀ η) atTop (𝓝 S) := by
    simp_rw [mvTaylorPoly_eq_sum_range]
    exact hasSum_iff_tendsto_range_succ.mp hS_hasSum
  have hpow_zero : Tendsto (fun k : ℕ ↦ maxNorm (η - x₀) ^ k) atTop (𝓝 (0 : 𝒩)) :=
    tendsto_pow_zero_of_hahnVal_pos (h0_lt.trans_le hnorm_val)
  have hrem_zero : Tendsto (fun k : ℕ ↦ f η - mvTaylorPoly k f x₀ η) atTop (𝓝 (0 : 𝒩)) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_zero
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    obtain ⟨-, -, hδk_pos, -, -, hboundk⟩ :=
      (isWLUDMvOrderWithRadiusAt_def k f A x₀ 1 (δ k)).mp (hδ k)
    simpa only [Function.comp_apply, one_mul] using
      hboundk x₀ (self_mem_maxBall x₀ hδk_pos) η (hU_sub_ball k hk hη)
  have htaylor_tendsto : Tendsto (fun k : ℕ ↦ mvTaylorPoly k f x₀ η) atTop (𝓝 (f η)) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := f η)).sub hrem_zero
  have hS_eq : S = f η := tendsto_nhds_unique hS_tendsto htaylor_tendsto
  have hhasSum_full :
      HasSum (fun j : ℕ ↦ (1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ (η - x₀)) (f η) :=
    hS_eq ▸ hS_hasSum
  have hhasSum_shift :
      HasSum (fun m : ℕ ↦
        (1 / ((m + 1).factorial : 𝒩)) * dirIterDeriv (m + 1) f x₀ (η - x₀))
        (f η - f x₀) := by
    let a : ℕ → 𝒩 := fun j ↦ (1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ (η - x₀)
    have ha0 : ∑ i ∈ Finset.range 1, a i = f x₀ := by
      simp only [Finset.sum_range_one, a, Nat.factorial_zero, Nat.cast_one, div_one,
        dirIterDeriv_zero, one_mul]
    have hfull' : HasSum a ((f η - f x₀) + ∑ i ∈ Finset.range 1, a i) := by
      rw [ha0, sub_add_cancel]
      exact hhasSum_full
    exact (hasSum_nat_add_iff 1).mpr hfull'
  have htendsto_icc :
      Tendsto (fun k : ℕ ↦
        ∑ j ∈ Finset.Icc 1 k, (1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ (η - x₀))
        atTop (𝓝 (f η - f x₀)) := by
    have hsub := htaylor_tendsto.sub_const (f x₀)
    have hfun : (fun k : ℕ ↦ mvTaylorPoly k f x₀ η - f x₀) =
        fun k : ℕ ↦
          ∑ j ∈ Finset.Icc 1 k, (1 / (j.factorial : 𝒩)) * dirIterDeriv j f x₀ (η - x₀) := by
      ext k
      rw [mvTaylorPoly_def, add_sub_cancel_left]
    rwa [hfun] at hsub
  exact ⟨hhasSum_shift, htendsto_icc, hhasSum_full, htaylor_tendsto⟩

end MultivariateAnalyticity

/-! ### 3. Concrete Non-Polynomial Multivariate Witness on `Lex (HahnSeries ℚ ℝ)` -/

/-- Concrete intended-domain non-vacuity witness on the canonical real-closed Hahn field
`𝒩₀ = Lex (HahnSeries ℚ ℝ)`: the non-polynomial two-variable rational function
`F₀(x) = (1 - x 0 - x 1)⁻¹` on `A₀ = {x : Fin 2 → 𝒩₀ | maxNorm x < 1 / 6}` is `WLUD^∞` on `A₀`,
has non-vanishing iterated partial derivatives `∂^l F₀(0) = j! ≠ 0` of every order, satisfies
`IsWLUDMvOrderWithRadiusAt k F₀ A₀ 0 1 (1 / 3 ^ (k + 2))` for all `k : ℕ` with vanishing
partial-derivative and radius valuation growth `limsup`s, and admits a convergent multivariate
Taylor series on an open neighborhood `U ⊆ A₀` of `0`. -/
theorem rationalBenchmark_analytic_witness_lex_hahnSeries :
    let 𝒩₀ := Lex (HahnSeries ℚ ℝ)
    let A₀ : Set (Fin 2 → 𝒩₀) := rationalBenchmarkDomain
    let F₀ : (Fin 2 → 𝒩₀) → 𝒩₀ := rationalBenchmarkFun
    let δ₀ : ℕ → 𝒩₀ := fun k ↦ 1 / ((3 ^ (k + 2) : ℕ) : 𝒩₀)
    (IsOpen A₀ ∧ (0 : Fin 2 → 𝒩₀) ∈ A₀ ∧ IsWLUDMvInftyOn F₀ A₀) ∧
      (∀ (j : ℕ) (l : Fin j → Fin 2),
        iterPartialDeriv l F₀ 0 = (j.factorial : 𝒩₀) ∧ iterPartialDeriv l F₀ 0 ≠ 0) ∧
      (∀ k : ℕ, IsWLUDMvOrderWithRadiusAt k F₀ A₀ 0 1 (δ₀ k)) ∧
      (Filter.limsup
          (fun j : ℕ ↦ ⨆ l : Fin j → Fin 2,
            -hahnVal (iterPartialDeriv l F₀ 0) / (j : EReal)) Filter.atTop = 0 ∧
        Filter.limsup
          (fun j : ℕ ↦ ⨆ l : Fin j → Fin 2,
            -hahnVal (iterPartialDeriv l F₀ 0) / (j : EReal)) Filter.atTop < ⊤) ∧
      (Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop = 0 ∧
        Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop < ⊤) ∧
      (∃ U : Set (Fin 2 → 𝒩₀), IsOpen U ∧ (0 : Fin 2 → 𝒩₀) ∈ U ∧ U ⊆ A₀ ∧
        HasMvIterDiffInftyOn F₀ U ∧
        ∀ η ∈ U,
          HasSum (fun m : ℕ ↦
            (1 / ((m + 1).factorial : 𝒩₀)) * dirIterDeriv (m + 1) F₀ 0 (η - 0))
            (F₀ η - F₀ 0) ∧
          Tendsto (fun k : ℕ ↦ mvTaylorPoly k F₀ 0 η) atTop (𝓝 (F₀ η))) := by
  intro 𝒩₀ A₀ F₀ δ₀
  have hwlud : IsWLUDMvInftyOn F₀ A₀ := rationalBenchmark_isWLUDMvInftyOn
  have hrad : ∀ k : ℕ, IsWLUDMvOrderWithRadiusAt k F₀ A₀ 0 1 (δ₀ k) :=
    rationalBenchmark_isWLUDMvOrderWithRadiusAt
  obtain ⟨hA₀_open, h0_mem, -⟩ :=
    (isWLUDMvOrderWithRadiusAt_def 0 F₀ A₀ 0 1 (δ₀ 0)).mp (hrad 0)
  have hderiv : ∀ (j : ℕ) (l : Fin j → Fin 2),
      iterPartialDeriv l F₀ 0 = (j.factorial : 𝒩₀) ∧ iterPartialDeriv l F₀ 0 ≠ 0 := by
    intro j l
    have heq : iterPartialDeriv l F₀ 0 = (j.factorial : 𝒩₀) := by
      have h := rationalBenchmark_iterPartialDeriv l h0_mem
      simpa only [Pi.zero_apply, sub_zero, inv_one, one_pow, mul_one] using h
    exact ⟨heq, heq ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)⟩
  have hf_lim_eq :
      Filter.limsup
        (fun j : ℕ ↦ ⨆ l : Fin j → Fin 2,
          -hahnVal (iterPartialDeriv l F₀ 0) / (j : EReal)) Filter.atTop = 0 := by
    have hconst :
        (fun j : ℕ ↦ ⨆ l : Fin j → Fin 2,
          -hahnVal (iterPartialDeriv l F₀ 0) / (j : EReal)) = fun _ ↦ (0 : EReal) := by
      ext j
      have hterm : (fun l : Fin j → Fin 2 ↦
          -hahnVal (iterPartialDeriv l F₀ 0) / (j : EReal)) = fun _ ↦ (0 : EReal) := by
        ext l
        rw [(hderiv j l).1, hahnVal_factorial, neg_zero, EReal.zero_div]
      rw [hterm, iSup_const]
    rw [hconst, Filter.limsup_const]
  have hf_lim_lt :
      Filter.limsup
        (fun j : ℕ ↦ ⨆ l : Fin j → Fin 2,
          -hahnVal (iterPartialDeriv l F₀ 0) / (j : EReal)) Filter.atTop < ⊤ :=
    hf_lim_eq ▸ EReal.coe_lt_top 0
  have hδ_lim_eq : Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop = 0 := by
    have hconst : (fun k : ℕ ↦ hahnVal (δ₀ k)) = fun _ ↦ (0 : EReal) := by
      ext k
      have hpow_ne : 3 ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) (by decide)
      dsimp [δ₀]
      rw [hahnVal_div (Nat.cast_ne_zero.mpr hpow_ne), hahnVal_one,
        hahnVal_natCast_of_ne_zero hpow_ne, sub_zero]
    rw [hconst, Filter.limsup_const]
  have hδ_lim_lt : Filter.limsup (fun k : ℕ ↦ hahnVal (δ₀ k)) Filter.atTop < ⊤ :=
    hδ_lim_eq ▸ EReal.coe_lt_top 0
  obtain ⟨U, hU_open, h0U, hUA₀, hdiff, hanalytic⟩ :=
    analytic_of_isWLUDMvInftyAt hrad hf_lim_lt hδ_lim_lt
  exact ⟨⟨hA₀_open, h0_mem, hwlud⟩, hderiv, hrad, ⟨hf_lim_eq, hf_lim_lt⟩,
    ⟨hδ_lim_eq, hδ_lim_lt⟩,
    ⟨U, hU_open, h0U, hUA₀, hdiff,
      fun η hη ↦ ⟨(hanalytic η hη).1, (hanalytic η hη).2.2.2⟩⟩⟩

end Nonarchimedean

end Papers.arxiv_2108_12933
