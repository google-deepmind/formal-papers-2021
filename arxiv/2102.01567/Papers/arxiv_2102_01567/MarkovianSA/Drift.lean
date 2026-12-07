module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2102_01567.MarkovianSA.Defs
public import Papers.arxiv_2102_01567.MoreauEnvelope
public import TauCeti.Probability.MarkovChain.Filtered.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Module.FiniteDimension
/-!
# Markovian SA: Finite-Window Drift and Lyapunov Recursion
## Main declarations
* `normC_saIterate_sub_le_two_mul`, `normC_saIterate_sub_le_four_mul`, `saError_T4_le`,
  `normC_saIterate_sub_init_le`, `normC_saIterate_sub_le_max_add_div`, `saError_T31_le`,
  `sq_normC_saIterate_sub_le_saConstC1`, `saError_T32_le`, `integral_saError_T33_le`,
  `integral_inner_gradient_moreauEnvelope_noise_eq_zero`, `integral_saError_T3_le`,
  `integral_moreauEnvelope_saIterate_succ_le`, `sa_unrolled_bound_from_index`,
  `sa_main_bound_admissible`, `sa_main_bound_literal`.
## Source correspondence
* `arXiv:2102.01567v4`: `le:difference` (818, 1014–1085), `co:difference` (826), `𝔼[T_2]=0` (805),
  `le:T31T32T33` (837), `le:T3` (850), `le:T4` (859), `le:recursion` (864), `thm:main` (757–767).
## Formalization notes
* In `thm:main` (757–767), `t_k = 0` gives empty `α_{k-t_k,k-1} = 0`; `sa_main_bound_admissible`
  clamps to `max t_k 1` from `max K 1`, and `sa_main_bound_literal` recovers the literal bound on
  `[Nontrivial Y]` for `0 < α k` and `α 0 < 1 / 2`.
-/
@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology
private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι
private lemma tri_sub {ι : Type*} (n : Seminorm ℝ (Euc ι)) (a b : Euc ι) : n a ≤ n (a - b) + n b :=
  by simpa [sub_add_cancel] using map_add_le_add n (a - b) b
private lemma effB_nn {B₁ B₂ : ℝ} (h₁ : 0 < B₁) (h₂ : 0 ≤ B₂) : 0 ≤ effBound B₁ B₂ :=
  by rw [effBound_def]; linarith
private lemma normS_le_div {ι : Type*} {normC normS : Seminorm ℝ (Euc ι)} {ℓ r : ℝ} (hℓ : 0 < ℓ)
  (hℓ_le : ∀ z, ℓ * normS z ≤ normC z) {v : Euc ι} (hv : normC v ≤ r) : normS v ≤ r / ℓ :=
  ((le_div_iff₀' hℓ).mpr (hℓ_le v)).trans (div_le_div_of_nonneg_right hv hℓ.le)
section FiniteWindowDrift
variable {ι Y Ω : Type*} {normC normS : Seminorm ℝ (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → Y
  → EuclideanSpace ℝ ι} {A₁ B₁ A₂ B₂ θ L ℓ_cs u_cs : ℝ} {α : ℕ → ℝ} {Y_seq : ℕ → Ω → Y} {w : ℕ → Ω →
  EuclideanSpace ℝ ι} {x₀ xStar : EuclideanSpace ℝ ι}
private lemma upd_le (hF : IsUniformlyLipschitzBounded normC F A₁ B₁) (hw : ∀ k ω, normC (w k ω) ≤
  A₂ * normC (saIterate F α Y_seq w x₀ k ω) + B₂) (k : ℕ) (ω : Ω) : normC (F (saIterate F α Y_seq w
  x₀ k ω) (Y_seq k ω) - saIterate F α Y_seq w x₀ k ω + w k ω) ≤ effLip A₁ A₂ * normC (saIterate F α
  Y_seq w x₀ k ω) + effBound B₁ B₂ := by
  set xk := saIterate F α Y_seq w x₀ k ω; rw [effLip_def, effBound_def]; linarith [map_add_le_add
    normC (F xk (Y_seq k ω) - xk) (w k ω), map_sub_le_add normC (F xk (Y_seq k ω)) xk, hF.norm_le xk
    (Y_seq k ω), hw k ω]
private lemma step_le (hF : IsUniformlyLipschitzBounded normC F A₁ B₁) (hw : ∀ k ω, normC (w k ω) ≤
  A₂ * normC (saIterate F α Y_seq w x₀ k ω) + B₂) (hα : ∀ j, 0 ≤ α j) (k : ℕ) (ω : Ω) : normC
  (saIterate F α Y_seq w x₀ (k + 1) ω - saIterate F α Y_seq w x₀ k ω) ≤ α k * (effLip A₁ A₂ * normC
  (saIterate F α Y_seq w x₀ k ω) + effBound B₁ B₂) := by
  rw [saIterate_succ, add_sub_cancel_left, map_smul_eq_mul, Real.norm_of_nonneg (hα k)]; exact
    mul_le_mul_of_nonneg_left (upd_le hF hw k ω) (hα k)
private lemma sum_mul_effB {A₁ B₁ A₂ B₂ : ℝ} (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤
  B₂) {S : ℝ} (hsum : S ≤ 1 / (4 * effLip A₁ A₂)) : 4 * S * effBound B₁ B₂ ≤ effBound B₁ B₂ / effLip
  A₁ A₂ := by
  have hA : 0 < effLip A₁ A₂ := zero_lt_one.trans (one_lt_effLip hA₁ hA₂); have hB := effB_nn hB₁
    hB₂; rw [le_div_iff₀ hA]; nlinarith [(le_div_iff₀
    (by positivity : (0 : ℝ) < 4 * effLip A₁ A₂)).mp hsum]
section WindowBounds
variable (hF : IsUniformlyLipschitzBounded normC F A₁ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (hw : ∀ k ω,
  normC (w k ω) ≤ A₂ * normC (saIterate F α Y_seq w x₀ k ω) + B₂) (hα : ∀ j, 0 ≤ α j)
include hF hA₂ hB₂ hw hα
private lemma win_le {k₁ k₂ : ℕ} (hsum : ∑ j ∈ Ico k₁ k₂, α j ≤ 1 / (4 * effLip A₁ A₂)) {k : ℕ} (hk₁
  : k₁ ≤ k) (hk₂ : k ≤ k₂) (ω : Ω) : normC (saIterate F α Y_seq w x₀ k ω) ≤ (1 + 2 * effLip A₁ A₂ *
  ∑ j ∈ Ico k₁ k, α j) * normC (saIterate F α Y_seq w x₀ k₁ ω) + 2 * effBound B₁ B₂ * ∑ j ∈ Ico k₁
  k, α j := by
  let A := effLip A₁ A₂; let B := effBound B₁ B₂; let x := fun m ↦ saIterate F α Y_seq w x₀ m ω;
    have hA : 0 < A := zero_lt_one.trans (one_lt_effLip hF.1 hA₂); have hB := effB_nn hF.2.1 hB₂;
    have hX₀ := add_nonneg (apply_nonneg normC (x k₁)) (div_nonneg hB hA.le)
  suffices h : ∀ m, k₁ ≤ m → m ≤ k₂ → normC (x m) + B / A ≤ (1 + 2 * A * ∑ j ∈ Ico k₁ m, α j) *
    (normC (x k₁) + B / A) by
    have : (1 + 2 * A * ∑ j ∈ Ico k₁ k, α j) * (normC (x k₁) + B / A) - B / A = (1 + 2 * A * ∑ j ∈
      Ico k₁ k, α j) * normC (x k₁) + 2 * B * ∑ j ∈ Ico k₁ k, α j := (by field_simp [hA.ne']; ring);
      linarith [h k hk₁ hk₂]
  intro m hm₁ hm₂; induction m, hm₁ using Nat.le_induction with
  | base => simp
  | succ j hj₁ ih =>
    have hj_lt := Nat.lt_of_succ_le hm₂; have hrec : normC (x (j + 1)) + B / A ≤ (1 + A * α j) *
      (normC (x j) + B / A) := (by
      have htri := map_add_le_add normC (x j) (x (j + 1) - x j); rw [add_sub_cancel] at htri; rw
        [show (1 + A * α j) * (normC (x j) + B / A) = normC (x j) + α j * (A * normC (x j) + B) + B
        / A by field_simp [hA.ne']; ring]; linarith [step_le hF hw hα j ω]); have h2AS : 2 * A * ∑ i
      ∈ Ico k₁ j, α i ≤ 1 := (by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp ((sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico_right hj_lt.le) fun i _ _ ↦ hα i).trans hsum)]); have hprod : (1 + A * α j)
        * (1 + 2 * A * ∑ i ∈ Ico k₁ j, α i) ≤ 1 + 2 * A * ∑ i ∈ Ico k₁ (j + 1), α i :=
        (by rw [sum_Ico_succ_top hj₁]; nlinarith [mul_nonneg hA.le (hα j)]); have h1a : 0 ≤ 1 + A *
        α j := (by linarith [mul_nonneg hA.le (hα j)]); exact hrec.trans ((mul_le_mul_of_nonneg_left
        (ih hj_lt.le) h1a).trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hprod
        hX₀)))
/-- First finite-window drift bound on `Icc k₁ k₂` (`2 * ∑ α * (A * normC x_{k₁} + B)`). -/
theorem normC_saIterate_sub_le_two_mul {k₁ k₂ : ℕ} (_hk₁₂ : k₁ ≤ k₂) (hsum : ∑ j ∈ Ico k₁ k₂, α j ≤
  1 / (4 * effLip A₁ A₂)) {k : ℕ} (hk : k ∈ Set.Icc k₁ k₂) (ω : Ω) : normC (saIterate F α Y_seq w x₀
  k ω - saIterate F α Y_seq w x₀ k₁ ω) ≤ 2 * (∑ j ∈ Ico k₁ k₂, α j) * (effLip A₁ A₂ * normC
  (saIterate F α Y_seq w x₀ k₁ ω) + effBound B₁ B₂) := by
  rcases hk with ⟨hk₁, hk₂⟩; let A := effLip A₁ A₂; let B := effBound B₁ B₂; let x := fun m ↦
    saIterate F α Y_seq w x₀ m ω; have hA : 0 < A := zero_lt_one.trans (one_lt_effLip hF.1 hA₂);
    have hB := effB_nn hF.2.1 hB₂; have hM₀ := add_nonneg (mul_nonneg hA.le (apply_nonneg normC (x
    k₁))) hB
  suffices h : ∀ m, k₁ ≤ m → m ≤ k₂ → normC (x m - x k₁) ≤ 2 * (∑ j ∈ Ico k₁ m, α j) * (A * normC (x
    k₁) + B) from (h k hk₁ hk₂).trans (by gcongr; exact fun j _ _ ↦ hα j)
  intro m hm₁ hm₂; induction m, hm₁ using Nat.le_induction with
  | base => simp
  | succ j hj₁ ih =>
    have hj_lt := Nat.lt_of_succ_le hm₂; have hxj := win_le hF hA₂ hB₂ hw hα hsum hj₁ hj_lt.le ω;
      have h2AS : 2 * A * ∑ i ∈ Ico k₁ j, α i ≤ 1 := (by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp ((sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico_right hj_lt.le) fun i _ _ ↦ hα i).trans hsum)]); have hAj : A * normC (x j)
        + B ≤ 2 * (A * normC (x k₁) + B) :=
        (by nlinarith [mul_le_mul_of_nonneg_left hxj hA.le, apply_nonneg normC (x k₁)]); have hinc
        := (step_le hF hw hα j ω).trans (mul_le_mul_of_nonneg_left hAj (hα j)); have htri :=
        map_add_le_add normC (x j - x k₁) (x (j + 1) - x j); rw [sub_add_sub_cancel'] at htri; rw
        [sum_Ico_succ_top hj₁]; nlinarith [ih hj_lt.le]
/-- Second finite-window drift bound on `Icc k₁ k₂` (`4 * ∑ α * (A * normC x_{k₂} + B)`). -/
theorem normC_saIterate_sub_le_four_mul {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hsum : ∑ j ∈ Ico k₁ k₂, α j ≤
  1 / (4 * effLip A₁ A₂)) {k : ℕ} (hk : k ∈ Set.Icc k₁ k₂) (ω : Ω) : normC (saIterate F α Y_seq w x₀
  k ω - saIterate F α Y_seq w x₀ k₁ ω) ≤ 4 * (∑ j ∈ Ico k₁ k₂, α j) * (effLip A₁ A₂ * normC
  (saIterate F α Y_seq w x₀ k₂ ω) + effBound B₁ B₂) := by
  let A := effLip A₁ A₂; let B := effBound B₁ B₂; let S := ∑ j ∈ Ico k₁ k₂, α j; let x := fun m ↦
    saIterate F α Y_seq w x₀ m ω; have hA := zero_lt_one.trans (one_lt_effLip hF.1 hA₂); have hB :=
    effB_nn hF.2.1 hB₂; have hS := sum_nonneg (s := Ico k₁ k₂) fun j _ ↦ hα j; have h4AS : 4 * A * S
    ≤ 1 := (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp hsum]); have hk₁ :=
    map_add_le_add normC (x k₁ - x k₂) (x k₂); rw [sub_add_cancel, map_sub_rev] at hk₁; have hd2 :=
    normC_saIterate_sub_le_two_mul hF hA₂ hB₂ hw hα hk₁₂ hsum ⟨hk₁₂, le_rfl⟩ ω; have hdk :=
    normC_saIterate_sub_le_two_mul hF hA₂ hB₂ hw hα hk₁₂ hsum hk ω; have hstep1 : A * normC (x k₁) +
    B ≤ 2 * (A * normC (x k₂) + B) := (by
    have h1 := mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 2 * S * A by positivity); have h2 :=
      mul_le_mul_of_nonneg_right h4AS (apply_nonneg normC (x k₂ - x k₁)); have hbd : normC (x k₂ - x
      k₁) ≤ 4 * S * (A * normC (x k₂) + B) :=
      (by change normC (x k₂ - x k₁) ≤ 2 * S * (A * normC (x k₁) + B) at hd2; linarith); linarith
      [mul_le_mul_of_nonneg_left hk₁ hA.le, mul_le_mul_of_nonneg_left hbd hA.le,
      mul_le_mul_of_nonneg_right h4AS (add_nonneg (mul_nonneg hA.le (apply_nonneg normC (x k₂)))
      hB)]); exact hdk.trans ((mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq (by ring))
/-- Sharp initial-window drift bound (`k₁ = 0`) on `[0, k₂]`. -/
theorem normC_saIterate_sub_init_le {k₂ : ℕ} (hsum : ∑ j ∈ Ico 0 k₂, α j ≤ 1 / (4 * effLip A₁ A₂))
  {k : ℕ} (hk : k ≤ k₂) (ω : Ω) : normC (saIterate F α Y_seq w x₀ k ω - x₀) ≤ (1 / 2 : ℝ) * normC x₀
  + 2 * (∑ j ∈ Ico 0 k₂, α j) * effBound B₁ B₂ := by
  have h := normC_saIterate_sub_le_two_mul hF hA₂ hB₂ hw hα (Nat.zero_le k₂) hsum ⟨Nat.zero_le k,
    hk⟩ ω; rw [saIterate_zero] at h; have hA := zero_lt_one.trans (one_lt_effLip hF.1 hA₂);
    nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * effLip A₁ A₂)).mp hsum, apply_nonneg
    normC x₀]
/-- Endpoint-maximum finite-window drift corollary on `Icc k₁ k₂`. -/
theorem normC_saIterate_sub_le_max_add_div {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hsum : ∑ j ∈ Ico k₁ k₂, α j
  ≤ 1 / (4 * effLip A₁ A₂)) {k : ℕ} (hk : k ∈ Set.Icc k₁ k₂) (ω : Ω) : normC (saIterate F α Y_seq w
  x₀ k ω - saIterate F α Y_seq w x₀ k₁ ω) ≤ max (normC (saIterate F α Y_seq w x₀ k₁ ω)) (normC
  (saIterate F α Y_seq w x₀ k₂ ω)) + effBound B₁ B₂ / effLip A₁ A₂ := by
  have h := normC_saIterate_sub_le_two_mul hF hA₂ hB₂ hw hα hk₁₂ hsum hk ω; have hA :=
    zero_lt_one.trans (one_lt_effLip hF.1 hA₂); have hB := effB_nn hF.2.1 hB₂; have h4 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * effLip A₁ A₂)).mp hsum; have hSB := sum_mul_effB
    hF.1 hF.2.1 hA₂ hB₂ hsum; nlinarith [le_max_left (normC (saIterate F α Y_seq w x₀ k₁ ω)) (normC
    (saIterate F α Y_seq w x₀ k₂ ω)), apply_nonneg normC (saIterate F α Y_seq w x₀ k₁ ω), sum_nonneg
    fun j (_ : j ∈ Ico k₁ k₂) ↦ hα j]
private lemma sub_le_right_div {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hsum : ∑ j ∈ Ico k₁ k₂, α j ≤ 1 / (4 *
  effLip A₁ A₂)) {k : ℕ} (hk : k ∈ Set.Icc k₁ k₂) (ω : Ω) : normC (saIterate F α Y_seq w x₀ k ω -
  saIterate F α Y_seq w x₀ k₁ ω) ≤ normC (saIterate F α Y_seq w x₀ k₂ ω) + effBound B₁ B₂ / effLip
  A₁ A₂ := by
  have h := normC_saIterate_sub_le_four_mul hF hA₂ hB₂ hw hα hk₁₂ hsum hk ω; have hA :=
    zero_lt_one.trans (one_lt_effLip hF.1 hA₂); have h4 := (le_div_iff₀
    (by positivity : (0 : ℝ) < 4 * effLip A₁ A₂)).mp hsum; nlinarith [sum_mul_effB hF.1 hF.2.1 hA₂
    hB₂ hsum, apply_nonneg normC (saIterate F α Y_seq w x₀ k₂ ω)]
/-- Deterministic sample-path squared error bound `≤ saConstC1` on `[0, k₂]`. -/
theorem sq_normC_saIterate_sub_le_saConstC1 (xStar : EuclideanSpace ℝ ι) {k₂ : ℕ} (hsum : ∑ j ∈ Ico
  0 k₂, α j ≤ 1 / (4 * effLip A₁ A₂)) {k : ℕ} (hk : k ≤ k₂) (ω : Ω) : (normC (saIterate F α Y_seq w
  x₀ k ω - xStar)) ^ 2 ≤ saConstC1 normC x₀ xStar (effLip A₁ A₂) (effBound B₁ B₂) := by
  have hinit := normC_saIterate_sub_init_le hF hA₂ hB₂ hw hα hsum hk ω; have hB := effB_nn hF.2.1
    hB₂; have hSB := sum_mul_effB hF.1 hF.2.1 hA₂ hB₂ hsum; have hS : 0 ≤ ∑ j ∈ Ico 0 k₂, α j :=
    sum_nonneg fun j _ ↦ hα j; have htri := map_add_le_add normC (x₀ - xStar) (saIterate F α Y_seq w
    x₀ k ω - x₀); rw [show (x₀ - xStar) + (saIterate F α Y_seq w x₀ k ω - x₀) = saIterate F α Y_seq
    w x₀ k ω - xStar by
    abel] at htri; rw [saConstC1_def]; exact pow_le_pow_left₀ (apply_nonneg _ _) (htri.trans
      (by nlinarith [apply_nonneg normC x₀])) 2
end WindowBounds
private lemma normC_sq_le_moreau (hθ : 0 < θ) (hu : 0 < u_cs) (hu_le : ∀ z, normC z ≤ u_cs * normS
  z) (z : Euc ι) : (normC z) ^ 2 ≤ 2 * (1 + θ * u_cs ^ 2) * moreauEnvelope normC normS θ z := by
  have h := pow_le_pow_left₀ (apply_nonneg normC z) (normC_le_mul_moreauSeminorm normC normS hθ hu
    hu_le z) 2; rw [mul_pow, Real.sq_sqrt (by positivity)] at h; rw [moreauEnvelope_eq_half_sq normC
    normS hθ z]; linarith
private lemma quad_moreau {c A B : ℝ} (hc : 0 ≤ c) (hθ : 0 < θ) (hu : 0 < u_cs) (hu_le : ∀ z, normC
  z ≤ u_cs * normS z) (x xStar : Euc ι) : c * (A * normC (x - xStar) + (A * normC xStar + B)) ^ 2 ≤
  (4 * c * A ^ 2 * (1 + θ * u_cs ^ 2)) * moreauEnvelope normC normS θ (x - xStar) + (2 * c) *
  saConstC2 normC xStar A B := by
  have hq : (A * normC (x - xStar) + (A * normC xStar + B)) ^ 2 ≤ 4 * A ^ 2 * (1 + θ * u_cs ^ 2) *
    moreauEnvelope normC normS θ (x - xStar) + 2 * saConstC2 normC xStar A B := (by
    rw [saConstC2_def]; nlinarith [normC_sq_le_moreau hθ hu hu_le (x - xStar), sq_nonneg (A * normC
      (x - xStar) - (A * normC xStar + B)), sq_nonneg A]); exact (mul_le_mul_of_nonneg_left hq
    hc).trans_eq (by ring)
/-- Pointwise quadratic discretization and noise error bound `T_4` at step `k`. -/
theorem saError_T4_le (hθ : 0 < θ) (hL : 0 < L) (hℓ : 0 < ℓ_cs) (hu : 0 < u_cs) (hℓ_le : ∀ z, ℓ_cs *
  normS z ≤ normC z) (hu_le : ∀ z, normC z ≤ u_cs * normS z) (hF : IsUniformlyLipschitzBounded normC
  F A₁ B₁) (hA₂ : 0 ≤ A₂) (_hB₂ : 0 ≤ B₂) (hw : ∀ j ω, normC (w j ω) ≤ A₂ * normC (saIterate F α
  Y_seq w x₀ j ω) + B₂) (k : ℕ) (ω : Ω) : (L * (α k) ^ 2 / (2 * θ)) * (normS (F (saIterate F α Y_seq
  w x₀ k ω) (Y_seq k ω) - saIterate F α Y_seq w x₀ k ω + w k ω)) ^ 2 ≤ (2 * L * (effLip A₁ A₂) ^ 2 *
  (1 + θ * u_cs ^ 2) * (α k) ^ 2 / (θ * ℓ_cs ^ 2)) * moreauEnvelope normC normS θ (saIterate F α
  Y_seq w x₀ k ω - xStar) + (L * (α k) ^ 2 / (θ * ℓ_cs ^ 2)) * saConstC2 normC xStar (effLip A₁ A₂)
  (effBound B₁ B₂) := by
  let A := effLip A₁ A₂; have hA := zero_lt_one.trans (one_lt_effLip hF.1 hA₂); set xk := saIterate
    F α Y_seq w x₀ k ω; set Q := A * normC (xk - xStar) + (A * normC xStar + effBound B₁ B₂); have
    htri := tri_sub normC xk xStar; have h1 : normS (F xk (Y_seq k ω) - xk + w k ω) ≤ Q / ℓ_cs :=
    normS_le_div hℓ hℓ_le ((upd_le hF hw k ω).trans
    (by dsimp [Q]; linarith [mul_le_mul_of_nonneg_left htri hA.le])); have hs := (pow_le_pow_left₀
    (apply_nonneg _ _) h1 2).trans_eq (div_pow Q ℓ_cs 2); exact ((mul_le_mul_of_nonneg_left hs
    (by positivity)).trans_eq (by ring : _ = (L * (α k) ^ 2 / (2 * θ * ℓ_cs ^ 2)) * Q ^ 2)).trans
    ((quad_moreau (by positivity) hθ hu hu_le xk xStar).trans_eq (by ring))
end FiniteWindowDrift
private lemma cont_grad_moreau {ι : Type*} [Fintype ι] {normC normS : Seminorm ℝ (Euc ι)} {θ L : ℝ}
  (hθ : 0 < θ) (hL : 0 < L) (hC : ∀ z, normC z = 0 → z = 0) (hS : ∀ z, normS z = 0 → z = 0) (hg :
  IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) : Continuous (gradient
  (moreauEnvelope normC normS θ)) := by
  obtain ⟨_, u, _, hu, hlu⟩ := exists_pos_norm_bounds hS; refine (LipschitzWith.of_dist_le_mul (K :=
    ⟨u * (L / θ) * u, by positivity⟩) fun x y ↦ ?_).continuous; change ‖gradient (moreauEnvelope
    normC normS θ) x - gradient (moreauEnvelope normC normS θ) y‖ ≤ u * (L / θ) * u * ‖x - y‖; set d
    := gradient (moreauEnvelope normC normS θ) x - gradient (moreauEnvelope normC normS θ) y
  by_cases hd : d = 0; · rw [hd, norm_zero]; positivity
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd; have hp : ‖d‖ ^ 2 ≤ dualSeminorm normS hS d * (u * ‖d‖)
    := (by
    rw [← real_inner_self_eq_norm_sq]; exact (inner_le_dualSeminorm_mul normS hS d d).trans
      (mul_le_mul_of_nonneg_left (hlu d).2 (dualSeminorm_nonneg _ _ _))); have hbh :=
    dualSeminorm_gradient_sub_le normS hS (div_pos hL hθ) (isSmoothWrtNorm_moreauEnvelope normC
    normS hθ hL hC hg) x y; exact (show ‖d‖ ≤ u * dualSeminorm normS hS d by nlinarith).trans
    ((mul_le_mul_of_nonneg_left (hbh.trans (mul_le_mul_of_nonneg_left (hlu (x - y)).2 (div_pos hL
    hθ).le)) hu.le).trans_eq (by ring))
section PointwiseT31T32
variable {ι Y Ω : Type*} [Fintype ι] {normC normS : Seminorm ℝ (EuclideanSpace ℝ ι)} {F :
  EuclideanSpace ℝ ι → Y → EuclideanSpace ℝ ι} {μ_stat : Y → ℝ} {A₁ B₁ A₂ B₂ β θ L ℓ_cs u_cs : ℝ} {α
  : ℕ → ℝ} {Y_seq : ℕ → Ω → Y} {w : ℕ → Ω → EuclideanSpace ℝ ι} {x₀ xStar : EuclideanSpace ℝ ι} (hC
  : ∀ z, normC z = 0 → z = 0) (hS : ∀ z, normS z = 0 → z = 0) (hθ : 0 < θ) (hL : 0 < L) (hℓ : 0 <
  ℓ_cs)
include hC hS hθ hL hℓ
private lemma dual_grad_lag_le (hℓ_le : ∀ z, ℓ_cs * normS z ≤ normC z) (hg : IsSmoothWrtNorm normS L
  (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) (hF : IsUniformlyLipschitzBounded normC F A₁ B₁) (hA₂ : 0 ≤
  A₂) (hB₂ : 0 ≤ B₂) (hw : ∀ j ω, normC (w j ω) ≤ A₂ * normC (saIterate F α Y_seq w x₀ j ω) + B₂)
  (hα : ∀ j, 0 ≤ α j) {t k : ℕ} (hwin : windowStepSum α t k ≤ 1 / (4 * effLip A₁ A₂)) (ω : Ω) :
  dualSeminorm normS hS (gradient (moreauEnvelope normC normS θ) (saIterate F α Y_seq w x₀ (k - t) ω
  - xStar)) ≤ (2 * L / (θ * ℓ_cs * effLip A₁ A₂)) * (effLip A₁ A₂ * normC (saIterate F α Y_seq w x₀
  k ω - xStar) + (effLip A₁ A₂ * normC xStar + effBound B₁ B₂)) := by
  let A := effLip A₁ A₂; let B := effBound B₁ B₂; let x := fun j ↦ saIterate F α Y_seq w x₀ j ω;
    have hA := zero_lt_one.trans (one_lt_effLip hF.1 hA₂); have hB := effB_nn hF.2.1 hB₂; have hg1
    := dualSeminorm_gradient_moreauEnvelope_le normC normS hθ hL hC hS hg (x (k - t) - xStar); have
    hd := sub_le_right_div hF hA₂ hB₂ hw hα (Nat.sub_le k t)
    (by simpa [windowStepSum_def] using hwin) ⟨Nat.sub_le k t, le_rfl⟩ ω; have htri :=
    map_add_le_add normC (x (k - t) - x k) (x k - xStar); rw [sub_add_sub_cancel, map_sub_rev normC
    (x (k - t)) (x k)] at htri; have hxk := tri_sub normC (x k) xStar; have h1 :=
    mul_le_mul_of_nonneg_left (htri.trans (add_le_add hd le_rfl)) hA.le; rw [mul_add, mul_add,
    mul_div_cancel₀ _ hA.ne'] at h1; have hxt : A * normC (x (k - t) - xStar) ≤ 2 * (A * normC (x k
    - xStar) + (A * normC xStar + B)) := (by
    change A * normC (x (k - t) - xStar) ≤ A * normC (x k) + B + A * normC (x k - xStar) at h1;
      linarith [mul_le_mul_of_nonneg_left hxk hA.le, mul_nonneg hA.le (apply_nonneg normC xStar)]);
    exact hg1.trans ((mul_le_mul_of_nonneg_left (normS_le_div hℓ hℓ_le ((le_div_iff₀' hA).mpr hxt))
    (div_pos hL hθ).le).trans_eq (by dsimp [A, B, x]; field_simp [hθ.ne', hℓ.ne', hA.ne']))
section T31T32Public
variable [Fintype Y] (hu : 0 < u_cs) (hℓ_le : ∀ z, ℓ_cs * normS z ≤ normC z) (hu_le : ∀ z, normC z ≤
  u_cs * normS z) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) (hF :
  IsUniformlyLipschitzBounded normC F A₁ B₁)
include hu hℓ_le hu_le hg hF
/-- Pointwise bound on the gradient-shift Markovian error `T_{31}` at step `k` with lag `t ≤ k`. -/
theorem saError_T31_le (hbarF : IsExpectedContraction normC (expectedOp F μ_stat) β) (hA₂ : 0 ≤ A₂)
  (hB₂ : 0 ≤ B₂) (hw : ∀ j ω, normC (w j ω) ≤ A₂ * normC (saIterate F α Y_seq w x₀ j ω) + B₂) (hα :
  ∀ j, 0 ≤ α j) {t k : ℕ} (_htk : t ≤ k) (hwin : windowStepSum α t k ≤ 1 / (4 * effLip A₁ A₂)) (ω :
  Ω) : ⟪gradient (moreauEnvelope normC normS θ) (saIterate F α Y_seq w x₀ k ω - saFixedPoint normC
  (expectedOp F μ_stat)) - gradient (moreauEnvelope normC normS θ) (saIterate F α Y_seq w x₀ (k - t)
  ω - saFixedPoint normC (expectedOp F μ_stat)), F (saIterate F α Y_seq w x₀ k ω) (Y_seq k ω) -
  expectedOp F μ_stat (saIterate F α Y_seq w x₀ k ω)⟫_ℝ ≤ (16 * L * (effLip A₁ A₂) ^ 2 * (1 + θ *
  u_cs ^ 2) * windowStepSum α t k / (θ * ℓ_cs ^ 2)) * moreauEnvelope normC normS θ (saIterate F α
  Y_seq w x₀ k ω - saFixedPoint normC (expectedOp F μ_stat)) + (8 * L * windowStepSum α t k / (θ *
  ℓ_cs ^ 2)) * saConstC2 normC (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound
  B₁ B₂) := by
  let A := effLip A₁ A₂; let B := effBound B₁ B₂; let W := windowStepSum α t k; have hW : 0 ≤ W :=
    sum_nonneg fun j _ ↦ hα j; have hA := zero_lt_one.trans (one_lt_effLip hF.1 hA₂); have hB :=
    effB_nn hF.2.1 hB₂; set xk := saIterate F α Y_seq w x₀ k ω; set xm := saIterate F α Y_seq w x₀
    (k - t) ω; set xS := saFixedPoint normC (expectedOp F μ_stat); set Q := A * normC (xk - xS) + (A
    * normC xS + B); have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hA.le (apply_nonneg _ _)) (add_nonneg
    (mul_nonneg hA.le (apply_nonneg _ _)) hB); have htri := tri_sub normC xk xS; have h2 :=
    dualSeminorm_gradient_sub_le normS hS (div_pos hL hθ) (isSmoothWrtNorm_moreauEnvelope normC
    normS hθ hL hC hg) (xk - xS) (xm - xS); rw [sub_sub_sub_cancel_right] at h2; have hd :=
    normC_saIterate_sub_le_four_mul hF hA₂ hB₂ hw hα (Nat.sub_le k t)
    (by simpa [windowStepSum_def] using hwin) ⟨Nat.sub_le k t, le_rfl⟩ ω; have hdiff : normC (xk -
    xm) ≤ 4 * W * Q := (hd.trans_eq (by rw [← windowStepSum_def])).trans
    (by gcongr; dsimp [Q]; linarith [mul_le_mul_of_nonneg_left htri hA.le]); have hFd : normC (F xk
    (Y_seq k ω) - expectedOp F μ_stat xk) ≤ Q := (by
    have hb1 := map_add_le_add normC (expectedOp F μ_stat xk - expectedOp F μ_stat xS) (expectedOp F
      μ_stat xS); rw [sub_add_cancel] at hb1; have hb2 := congrArg normC (hbarF.apply_saFixedPoint
      hC); dsimp only [Q, A, B] at *; rw [effLip_def, effBound_def] at *; nlinarith [map_sub_le_add
      normC (F xk (Y_seq k ω)) (expectedOp F μ_stat xk), hF.norm_le xk (Y_seq k ω), hbarF.2.2 xk xS,
      htri, hbarF.2.1, hb1, hb2, hF.1, hA₂, hB₂, apply_nonneg normC (xk - xS), apply_nonneg normC
      xS]); have hgl := h2.trans ((mul_le_mul_of_nonneg_left (normS_le_div hℓ hℓ_le hdiff) (div_pos
    hL hθ).le).trans_eq (by ring : _ = (L / (θ * ℓ_cs)) * (4 * W * Q))); exact
    ((inner_le_dualSeminorm_mul normS hS _ _).trans ((mul_le_mul hgl (normS_le_div hℓ hℓ_le hFd)
    (apply_nonneg _ _) (by positivity)).trans_eq
    (by field_simp [hθ.ne', hℓ.ne'] : _ = (4 * L * W / (θ * ℓ_cs ^ 2)) * Q ^ 2))).trans
    ((quad_moreau (by positivity) hθ hu hu_le xk xS).trans_eq (by ring))
/-- Pointwise bound on the operator-shift Markovian error `T_{32}` at step `k` with lag `t ≤ k`. -/
theorem saError_T32_le (hμ_stat : IsProbDist μ_stat) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (hw : ∀ j ω,
  normC (w j ω) ≤ A₂ * normC (saIterate F α Y_seq w x₀ j ω) + B₂) (hα : ∀ j, 0 ≤ α j) {t k : ℕ}
  (_htk : t ≤ k) (hwin : windowStepSum α t k ≤ 1 / (4 * effLip A₁ A₂)) (ω : Ω) : ⟪gradient
  (moreauEnvelope normC normS θ) (saIterate F α Y_seq w x₀ (k - t) ω - xStar), F (saIterate F α
  Y_seq w x₀ k ω) (Y_seq k ω) - F (saIterate F α Y_seq w x₀ (k - t) ω) (Y_seq k ω) + expectedOp F
  μ_stat (saIterate F α Y_seq w x₀ (k - t) ω) - expectedOp F μ_stat (saIterate F α Y_seq w x₀ k
  ω)⟫_ℝ ≤ (64 * L * (effLip A₁ A₂) ^ 2 * (1 + θ * u_cs ^ 2) * windowStepSum α t k / (θ * ℓ_cs ^ 2))
  * moreauEnvelope normC normS θ (saIterate F α Y_seq w x₀ k ω - xStar) + (32 * L * windowStepSum α
  t k / (θ * ℓ_cs ^ 2)) * saConstC2 normC xStar (effLip A₁ A₂) (effBound B₁ B₂) := by
  let A := effLip A₁ A₂; let B := effBound B₁ B₂; let W := windowStepSum α t k; have hW : 0 ≤ W :=
    sum_nonneg fun j _ ↦ hα j; have hA := zero_lt_one.trans (one_lt_effLip hF.1 hA₂); have hB :=
    effB_nn hF.2.1 hB₂; set xk := saIterate F α Y_seq w x₀ k ω; set xm := saIterate F α Y_seq w x₀
    (k - t) ω; set Q := A * normC (xk - xStar) + (A * normC xStar + B); have hQ : 0 ≤ Q :=
    add_nonneg (mul_nonneg hA.le (apply_nonneg _ _)) (add_nonneg (mul_nonneg hA.le (apply_nonneg _
    _)) hB); have htri := tri_sub normC xk xStar; have hgrad := dual_grad_lag_le (xStar := xStar) hC
    hS hθ hL hℓ hℓ_le hg hF hA₂ hB₂ hw hα hwin ω; let Δ := F xk (Y_seq k ω) - F xm (Y_seq k ω) +
    expectedOp F μ_stat xm - expectedOp F μ_stat xk
  have hΔ : normS Δ ≤ (8 * A * W * Q) / ℓ_cs := by
    refine normS_le_div hℓ hℓ_le ?_; have hlip : normC Δ ≤ 2 * A * normC (xk - xm) := (by
      rw [show Δ = (F xk (Y_seq k ω) - F xm (Y_seq k ω)) + (expectedOp F μ_stat xm - expectedOp F
        μ_stat xk) by
        dsimp [Δ]; abel]; have h3 := hF.norm_expectedOp_sub_le hμ_stat xm xk; rw [map_sub_rev normC
          xm xk] at h3; have hA₁ : A₁ ≤ A := (by dsimp [A]; rw [effLip_def]; linarith); nlinarith
          [map_add_le_add normC (F xk (Y_seq k ω) - F xm (Y_seq k ω)) (expectedOp F μ_stat xm -
          expectedOp F μ_stat xk), hF.2.2.1 xk xm (Y_seq k ω), h3, apply_nonneg normC (xk - xm)]);
      have hd0 := normC_saIterate_sub_le_four_mul hF hA₂ hB₂ hw hα (Nat.sub_le k t)
      (by simpa [windowStepSum_def] using hwin) ⟨Nat.sub_le k t, le_rfl⟩ ω
    rw [← windowStepSum_def α t k] at hd0; have hxkQ : effLip A₁ A₂ * normC xk + effBound B₁ B₂ ≤ Q
      := by dsimp [Q, A, B]; linarith [mul_le_mul_of_nonneg_left htri hA.le]
    exact hlip.trans ((mul_le_mul_of_nonneg_left (hd0.trans (mul_le_mul_of_nonneg_left hxkQ
      (by positivity))) (by positivity)).trans_eq (by ring))
  exact ((inner_le_dualSeminorm_mul normS hS _ Δ).trans ((mul_le_mul hgrad hΔ (apply_nonneg _ _)
    (by positivity)).trans_eq (by
    dsimp only [W, A, B, Q] at *; field_simp [hθ.ne', hℓ.ne', hA.ne']; ring : _ = (16 * L * W / (θ *
      ℓ_cs ^ 2)) * Q ^ 2))).trans ((quad_moreau (by positivity) hθ hu hu_le xk xStar).trans_eq
    (by ring))
end T31T32Public
end PointwiseT31T32
private lemma affine_rec_unroll {u r b : ℕ → ℝ} {c : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hr : ∀ j ∈ Ico K₀
  k, 0 ≤ r j) (hstep : ∀ j ∈ Ico K₀ k, u (j + 1) ≤ r j * u j + c * b j) : u k ≤ u K₀ * (∏ j ∈ Ico K₀
  k, r j) + c * ∑ i ∈ Ico K₀ k, b i * ∏ j ∈ Ico (i + 1) k, r j := by
  suffices h : ∀ m, K₀ ≤ m → m ≤ k → u m ≤ u K₀ * (∏ j ∈ Ico K₀ m, r j) + c * ∑ i ∈ Ico K₀ m, b i *
    ∏ j ∈ Ico (i + 1) m, r j from h k hk le_rfl
  intro m hm₀ hmk; induction m, hm₀ using Nat.le_induction with
  | base => simp
  | succ j hj₀ ih =>
    have hj : j ∈ Ico K₀ k := mem_Ico.mpr ⟨hj₀, Nat.lt_of_succ_le hmk⟩; refine ((hstep j hj).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_le hmk).le) (hr j hj))
      le_rfl)).trans_eq ?_; rw [prod_Ico_succ_top hj₀, sum_Ico_succ_top hj₀, Ico_self, prod_empty,
      mul_one, mul_add, mul_left_comm (r j) c, mul_sum, show ∑ i ∈ Ico K₀ j, r j * (b i * ∏ m₁ ∈ Ico
      (i + 1) j, r m₁) = ∑ i ∈ Ico K₀ j, b i * ∏ m₁ ∈ Ico (i + 1) (j + 1), r m₁ from sum_congr rfl
      fun i hi ↦ by rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_Ico.mp hi).2)]; ring]; ring
private lemma one_sub_mul_nn {α : ℕ → ℝ} {A ψ₂ : ℝ} {t j : ℕ} (hA1 : 1 < A) (hα : ∀ m, 0 ≤ α m)
  (hanti : Antitone α) (ht1 : 1 ≤ t) (htj : t ≤ j) (hwin : windowStepSum α t j ≤ 1 / (4 * A)) (hψ2 :
  ψ₂ ≤ 2) : 0 ≤ 1 - ψ₂ * α j := by
  have hα4 : α j ≤ 1 / 4 := ((le_windowStepSum_of_antitone hα hanti ht1 htj).trans hwin).trans
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)); nlinarith [hα j]
private lemma inner_sum_smul {ι Y : Type*} [Fintype ι] [Fintype Y] (g : Euc ι) (v : Y → Euc ι) (c :
  Y → ℝ) : ∑ y : Y, ⟪g, v y⟫_ℝ * c y = ⟪g, ∑ y : Y, c y • v y⟫_ℝ := by
  rw [inner_sum]; exact sum_congr rfl fun y _ ↦ by rw [inner_smul_right, mul_comm]
section FilteredMarkovianDrift
variable {ι Y Ω : Type*} [Fintype ι] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
  [MeasurableSpace Ω] {μ : Measure Ω} {normC normS : Seminorm ℝ (EuclideanSpace ℝ ι)} {F :
  EuclideanSpace ℝ ι → Y → EuclideanSpace ℝ ι} {P : Matrix Y Y ℝ} {μ_stat : Y → ℝ} {C σ A₁ B₁ A₂ B₂
  β θ L ℓ_cs u_cs φ₁ φ₂ φ₃ : ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {α : ℕ → ℝ} {Y_seq : ℕ → Ω →
  Y} {w : ℕ → Ω → EuclideanSpace ℝ ι} {x₀ xStar : EuclideanSpace ℝ ι}
private lemma int_sum {α E : Type*} [NormedAddCommGroup E] (s : Finset α) {f : α → Ω → E} (hf : ∀ a
  ∈ s, Integrable (f a) μ) : Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  let _ := Classical.decEq α; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a (mem_insert_self a s)).add (ih
      fun b hb ↦ hf b (mem_insert_of_mem hb))
private lemma integral_sum_eq {α : Type*} (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable
  (f a) μ) : ∫ ω, (∑ a ∈ s, f a ω) ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  let _ := Classical.decEq α; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [integral_add (hf a (mem_insert_self a
      s)) (int_sum s fun b hb ↦ hf b (mem_insert_of_mem hb)), ih fun b hb ↦ hf b (mem_insert_of_mem
      hb)]
private lemma integral_le_affine [IsProbabilityMeasure μ] {f g : Ω → ℝ} {a b : ℝ} (hf : Integrable f
  μ) (hg : Integrable g μ) (hle : ∀ ω, f ω ≤ a * g ω + b) : ∫ ω, f ω ∂μ ≤ a * (∫ ω, g ω ∂μ) + b :=
  by
  refine (integral_mono_ae hf ((hg.const_mul a).add (integrable_const b)) (Eventually.of_forall
    hle)).trans_eq ?_; change ∫ ω, (a * g ω + b) ∂μ = _; rw [integral_add (hg.const_mul a)
    (integrable_const b), integral_const_mul, integral_const, probReal_univ, one_smul]
private lemma int_bdd_discrete [Finite Y] [IsFiniteMeasure μ] {Z : Ω → Y} (hZ : Measurable Z) (f : Y
  → ℝ) : Integrable (fun ω ↦ f (Z ω)) μ := by
  let _ := Fintype.ofFinite Y; exact Integrable.of_bound ((Measurable.of_discrete.comp
    hZ).aestronglyMeasurable) (∑ y : Y, |f y|) (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs
    _).trans_le (single_le_sum (fun y _ ↦ abs_nonneg (f y)) (mem_univ (Z ω))))
section IntHelpers
variable [Finite Y] (hC : ∀ z, normC z = 0 → z = 0) (hF : IsUniformlyLipschitzBounded normC F A₁ B₁)
  (hY : ∀ j, Measurable[ℱ j] (Y_seq j)) (hw : IsAffineBoundedMartingaleDiff normC ℱ μ (saIterate F α
  Y_seq w x₀) w A₂ B₂)
include hC hF hY hw
private lemma memLp_comp_sa {E : Type*} [NormedAddCommGroup E] {g : Euc ι → E} (hg : Continuous g)
  (k : ℕ) : MemLp (fun ω ↦ g (saIterate F α Y_seq w x₀ k ω)) ⊤ μ := by
  obtain ⟨R, hR⟩ := hF.exists_norm_saIterate_le hC α Y_seq hw.2.1 hw.2.2.1 hw.2.2.2 k; obtain ⟨Cg,
    hCg⟩ := (isCompact_closedBall (0 : Euc ι) (max R 0)).exists_bound_of_continuousOn
    hg.continuousOn; exact memLp_top_of_bound (hg.comp_stronglyMeasurable
    ((hF.stronglyMeasurable_saIterate hC α hY hw.1.stronglyMeasurable_succ x₀ k).mono (ℱ.le
    k))).aestronglyMeasurable Cg (Eventually.of_forall fun ω ↦ hCg _ (mem_closedBall_zero_iff.mpr
    ((hR ω).trans (le_max_left R 0))))
private lemma int_comp_sa [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] {g : Euc ι → E} (hg
  : Continuous g) (k : ℕ) : Integrable (fun ω ↦ g (saIterate F α Y_seq w x₀ k ω)) μ :=
  (memLp_comp_sa hC hF hY hw hg k).integrable le_top
private lemma int_moreau_sa [IsFiniteMeasure μ] (hθ : 0 < θ) (xStar : Euc ι) (k : ℕ) : Integrable
  (fun ω ↦ moreauEnvelope normC normS θ (saIterate F α Y_seq w x₀ k ω - xStar)) μ := int_comp_sa hC
  hF hY hw ((show Continuous (moreauEnvelope normC normS θ) by
  rw [funext (moreauEnvelope_eq_half_sq normC normS hθ)]; exact continuous_const.mul
    ((Seminorm.continuous_of_finiteDimensional (moreauSeminorm normC normS θ hθ)).pow 2)).comp
  (continuous_id.sub continuous_const)) k
private lemma int_normC_sq_sa [IsFiniteMeasure μ] (xStar : Euc ι) (k : ℕ) : Integrable (fun ω ↦
  (normC (saIterate F α Y_seq w x₀ k ω - xStar)) ^ 2) μ := int_comp_sa hC hF hY hw
  (((Seminorm.continuous_of_finiteDimensional normC).comp (continuous_id.sub continuous_const)).pow
  2) k
private lemma int_eval_sa [IsFiniteMeasure μ] (j m : ℕ) : Integrable (fun ω ↦ F (saIterate F α Y_seq
  w x₀ j ω) (Y_seq m ω)) μ := by
  let _ := Fintype.ofFinite Y; let _ := Classical.decEq Y
  rw [show (fun ω ↦ F (saIterate F α Y_seq w x₀ j ω) (Y_seq m ω)) = fun ω ↦ ∑ y ∈ univ, (({y} : Set
    Y).indicator (fun _ ↦ (1 : ℝ)) (Y_seq m ω)) • F (saIterate F α Y_seq w x₀ j ω) y by
    ext ω; simp [Set.indicator_apply]]; refine int_sum univ fun y _ ↦ ?_; have hind : Measurable
      (fun ω ↦ ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) (Y_seq m ω)) := (measurable_const.indicator
      (measurableSet_singleton y)).comp ((hY m).mono (ℱ.le m) le_rfl); exact (int_comp_sa hC hF hY
      hw (hF.continuous_apply hC y) j).bdd_smul 1 hind.aestronglyMeasurable (Eventually.of_forall
      fun ω ↦ by by_cases hy : Y_seq m ω = y <;> simp [hy])
private lemma int_inner_grad_sa (hS : ∀ z, normS z = 0 → z = 0) (hθ : 0 < θ) (hL
  : 0 < L) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) (j : ℕ) {Z : Ω → Euc
  ι} (hZ : Integrable Z μ) : Integrable (fun ω ↦ ⟪gradient (moreauEnvelope normC normS θ) (saIterate
  F α Y_seq w x₀ j ω - xStar), Z ω⟫_ℝ) μ := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin
  1 (memLp_comp_sa hC hF hY hw ((cont_grad_moreau hθ hL hC hS hg).comp (continuous_id.sub
  continuous_const)) j) (memLp_one_iff_integrable.mpr hZ))
end IntHelpers
private lemma int_expOp_sa [Fintype Y] [IsFiniteMeasure μ] (hC : ∀ z, normC z = 0 → z = 0) (hF :
  IsUniformlyLipschitzBounded normC F A₁ B₁) (hY : ∀ j, Measurable[ℱ j] (Y_seq j)) (hw :
  IsAffineBoundedMartingaleDiff normC ℱ μ (saIterate F α Y_seq w x₀) w A₂ B₂) (j : ℕ) : Integrable
  (fun ω ↦ expectedOp F μ_stat (saIterate F α Y_seq w x₀ j ω)) μ := by
  simp_rw [expectedOp_apply]; exact int_sum univ fun y _ ↦ (int_comp_sa hC hF hY hw
    (hF.continuous_apply hC y) j).smul (μ_stat y)
/-- Zero expected inner product of Moreau-envelope gradient with martingale noise (`𝔼[T_2] = 0`). -/
theorem integral_inner_gradient_moreauEnvelope_noise_eq_zero [Finite Y] [IsProbabilityMeasure μ] (hC
  : ∀ z, normC z = 0 → z = 0) (hS : ∀ z, normS z = 0 → z = 0) (hθ : 0 < θ) (hL : 0 < L) (hg :
  IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) (hF : IsUniformlyLipschitzBounded
  normC F A₁ B₁) (hY : ∀ j, Measurable[ℱ j] (Y_seq j)) (hw : IsAffineBoundedMartingaleDiff normC ℱ μ
  (saIterate F α Y_seq w x₀) w A₂ B₂) (k : ℕ) : ∫ ω, α k * ⟪gradient (moreauEnvelope normC normS θ)
  (saIterate F α Y_seq w x₀ k ω - xStar), w k ω⟫_ℝ ∂μ = 0 := by
  have hgc : Continuous fun z ↦ gradient (moreauEnvelope normC normS θ) (z - xStar) :=
    (cont_grad_moreau hθ hL hC hS hg).comp (continuous_id.sub continuous_const); have hg_m :=
    hgc.comp_stronglyMeasurable (hF.stronglyMeasurable_saIterate hC α hY
    hw.1.stronglyMeasurable_succ x₀ k); have hg_2 := (memLp_comp_sa hC hF hY hw hgc k).mono_exponent
    (le_top : (2 : ℝ≥0∞) ≤ ⊤); obtain ⟨l, _, hl, _, hlu⟩ := exists_pos_norm_bounds hC; obtain ⟨Mx,
    _, hMx⟩ := hF.exists_seminorm_saIterate_le α Y_seq hw.2.1 hw.2.2.1 hw.2.2.2 k; have hw_2 :=
    (memLp_top_of_bound (μ := μ) (hw.1.integrable k).aestronglyMeasurable (l⁻¹ * (A₂ * Mx + B₂))
    (Eventually.of_forall fun ω ↦ (le_inv_mul_iff₀ hl).mpr ((hlu (w k ω)).1.trans ((hw.2.2.2 k
    ω).trans (by nlinarith [hMx ω, hw.2.1]))))).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤); rw
    [integral_const_mul, hw.1.integral_inner_left_eq_zero hg_m hg_2 hw_2, mul_zero]
section MarkovianExpectation
variable [Fintype Y] [DecidableEq Y] [IsProbabilityMeasure μ] (hC : ∀ z, normC z = 0 → z = 0) (hS :
  ∀ z, normS z = 0 → z = 0) (hθ : 0 < θ) (hL : 0 < L) (hℓ : 0 < ℓ_cs) (hu : 0 < u_cs) (hℓ_le : ∀ z,
  ℓ_cs * normS z ≤ normC z) (hu_le : ∀ z, normC z ≤ u_cs * normS z) (hg : IsSmoothWrtNorm normS L
  (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) (hF : IsUniformlyLipschitzBounded normC F A₁ B₁) (hMC :
  HasGeometricTVMixing P μ_stat C σ) (hChain : TauCeti.Probability.IsMarkovChain ℱ Y_seq
  (Matrix.rowStochastic.toKernel hMC.1.toRowStochastic) μ) (hw : IsAffineBoundedMartingaleDiff normC
  ℱ μ (saIterate F α Y_seq w x₀) w A₂ B₂)
include hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hw
/-- Expected Markovian mixing error bound on `𝔼[T_{33}]` for lag `t ≤ k` with TV distance `≤ δ`. -/
theorem integral_saError_T33_le {δ : ℝ} (hα : ∀ j, 0 ≤ α j) {t k : ℕ} (htk : t ≤ k) (hδ0 : 0 ≤ δ)
  (htv : P.maxTvDist μ_stat t ≤ δ) (hwin : windowStepSum α t k ≤ 1 / (4 * effLip A₁ A₂)) : ∫ ω,
  ⟪gradient (moreauEnvelope normC normS θ) (saIterate F α Y_seq w x₀ (k - t) ω - xStar), F
  (saIterate F α Y_seq w x₀ (k - t) ω) (Y_seq k ω) - expectedOp F μ_stat (saIterate F α Y_seq w x₀
  (k - t) ω)⟫_ℝ ∂μ ≤ (32 * L * (effLip A₁ A₂) ^ 2 * (1 + θ * u_cs ^ 2) * δ / (θ * ℓ_cs ^ 2)) * (∫ ω,
  moreauEnvelope normC normS θ (saIterate F α Y_seq w x₀ k ω - xStar) ∂μ) + (16 * L * δ / (θ * ℓ_cs
  ^ 2)) * saConstC2 normC xStar (effLip A₁ A₂) (effBound B₁ B₂) := by
  let x := saIterate F α Y_seq w x₀; let m := k - t; have hmk : m + t = k := Nat.sub_add_cancel htk;
    let gm (ω : Ω) := gradient (moreauEnvelope normC normS θ) (x m ω - xStar); let φ (y : Y) (ω : Ω)
    := ⟪gm ω, F (x m ω) y⟫_ℝ; let indY (y : Y) : Ω → ℝ := (Y_seq (m + t) ⁻¹' {y}).indicator (fun _ ↦
    (1 : ℝ)); let ψ (y : Y) (ω : Ω) := indY y ω - μ_stat y; let pt (y : Y) (ω : Ω) := (P ^ t) (Y_seq
    m ω) y - μ_stat y; have hxm := hF.stronglyMeasurable_saIterate hC α hChain.adapted
    hw.1.stronglyMeasurable_succ x₀ m; have hgc : Continuous fun z ↦ gradient (moreauEnvelope normC
    normS θ) (z - xStar) := (cont_grad_moreau hθ hL hC hS hg).comp (continuous_id.sub
    continuous_const); have hφm (y : Y) : StronglyMeasurable[ℱ m] (φ y) :=
    (hgc.comp_stronglyMeasurable hxm).inner ((hF.continuous_apply hC y).comp_stronglyMeasurable
    hxm); have hφt (y : Y) : MemLp (φ y) ⊤ μ := memLp_comp_sa hC hF hChain.adapted hw
    (Continuous.inner (𝕜 := ℝ) hgc (hF.continuous_apply hC y)) m; have hIi (y : Y) : Integrable
    (indY y) μ := int_bdd_discrete ((hChain.adapted (m + t)).mono (ℱ.le _) le_rfl) (fun z ↦ ({y} :
    Set Y).indicator (fun _ ↦ (1 : ℝ)) z); have hψi (y : Y) : Integrable (ψ y) μ := (hIi y).sub
    (integrable_const (μ_stat y)); have hPi (y : Y) : Integrable (pt y) μ := int_bdd_discrete
    ((hChain.adapted m).mono (ℱ.le m) le_rfl) (fun z ↦ (P ^ t) z y - μ_stat y); have hmi {f : Ω → ℝ}
    (hf : Integrable f μ) (y : Y) : Integrable (fun ω ↦ φ y ω * f ω) μ :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (hφt y)
    (memLp_one_iff_integrable.mpr hf)); have hdec (ω : Ω) : ⟪gm ω, F (x m ω) (Y_seq k ω) -
    expectedOp F μ_stat (x m ω)⟫_ℝ = ∑ y : Y, φ y ω * ψ y ω := (by
    have hFk : F (x m ω) (Y_seq k ω) = ∑ y : Y, indY y ω • F (x m ω) y := (by
      rw [← hmk]; simp_rw [show ∀ y, indY y ω = if Y_seq (m + t) ω = y then 1 else 0 from fun y ↦
        by dsimp [indY]; by_cases hy : Y_seq (m + t) ω = y <;> simp [hy]]; simp); rw [hFk,
      expectedOp_apply, ← sum_sub_distrib]; simp_rw [← sub_smul]; exact (inner_sum_smul _ _
      _).symm); have hteq (y : Y) : ∫ ω, φ y ω * ψ y ω ∂μ = ∫ ω, φ y ω * pt y ω ∂μ := (by
    have hce : μ[ψ y | ℱ m] =ᵐ[μ] pt y := (by
      change μ[indY y - (fun _ ↦ μ_stat y) | ℱ m] =ᵐ[μ] _; filter_upwards [condExp_sub (hIi y)
        (integrable_const (μ_stat y)) (ℱ m), hChain.condExp_indicator_add m t
        (measurableSet_singleton y)] with ω hsub hmc; rw [Pi.sub_apply] at hsub; rw [hsub, hmc,
        condExp_const (ℱ.le m) (μ_stat y), ← Matrix.rowStochastic.toKernel_pow, Measure.real,
        Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow, ENNReal.coe_toReal,
        hMC.1.coe_toRowStochastic_pow_apply]); have hpull : μ[fun ω ↦ φ y ω * ψ y ω | ℱ m] =ᵐ[μ] fun
      ω ↦ φ y ω * pt y ω := (by
      change μ[φ y * ψ y | ℱ m] =ᵐ[μ] _; filter_upwards [condExp_mul_of_stronglyMeasurable_left (hφm
        y) (hmi (hψi y) y) (hψi y), hce] with ω hm hc; rw [Pi.mul_apply] at hm; rw [hm, hc]); rw [←
      integral_condExp (ℱ.le m), integral_congr_ae hpull])
  rw [show ∫ ω, ⟪gm ω, F (x m ω) (Y_seq k ω) - expectedOp F μ_stat (x m ω)⟫_ℝ ∂μ = ∫ ω, ⟪gm ω, ∑ y :
    Y, pt y ω • F (x m ω) y⟫_ℝ ∂μ by
    simp_rw [hdec]; rw [integral_sum_eq univ fun y _ ↦ hmi (hψi y) y]; simp_rw [hteq]; rw [←
      integral_sum_eq univ fun y _ ↦ hmi (hPi y) y]; exact integral_congr_ae (Eventually.of_forall
      fun ω ↦ inner_sum_smul (gm ω) (F (x m ω)) _)]
  let A := effLip A₁ A₂; let B := effBound B₁ B₂; have hA1 := one_lt_effLip hF.1 hw.2.1; have hA :=
    zero_lt_one.trans hA1; have hB := effB_nn hF.2.1 hw.2.2.1; have hLi : Integrable (fun ω ↦ ⟪gm ω,
    ∑ y : Y, pt y ω • F (x m ω) y⟫_ℝ) μ := (by
    rw [funext fun ω ↦ (inner_sum_smul (gm ω) (F (x m ω)) _).symm]; exact int_sum univ fun y _ ↦ hmi
      (hPi y) y); refine integral_le_affine hLi (int_moreau_sa (normS := normS) hC hF hChain.adapted
    hw hθ xStar k) fun ω ↦ ?_; set xk := x k ω; set xm := x m ω; set Q := A * normC (xk - xStar) +
    (A * normC xStar + B); have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hA.le (apply_nonneg _ _))
    (add_nonneg (mul_nonneg hA.le (apply_nonneg _ _)) hB); have hdkm := sub_le_right_div hF hw.2.1
    hw.2.2.1 hw.2.2.2 hα (Nat.sub_le k t) (by simpa [windowStepSum_def] using hwin) ⟨Nat.sub_le k t,
    le_rfl⟩ ω; have htri := tri_sub normC xk xStar; have hgrad := dual_grad_lag_le (xStar := xStar)
    hC hS hθ hL hℓ hℓ_le hg hF hw.2.1 hw.2.2.1 hw.2.2.2 hα hwin ω; let Δm := ∑ y : Y, pt y ω • F xm
    y; have hΔm : normS Δm ≤ (4 * δ * Q) / ℓ_cs := (by
    refine normS_le_div hℓ hℓ_le ?_; have h1 : normC Δm ≤ (∑ y : Y, |pt y ω|) * (A₁ * normC xm + B₁)
      := (map_sum_le_sum normC univ _).trans ((sum_le_sum fun y _ ↦
      by rw [map_smul_eq_mul, Real.norm_eq_abs]; gcongr; exact hF.norm_le xm y).trans_eq (sum_mul _
      _ _).symm); have htvr : ∑ y : Y, |pt y ω| ≤ 2 * δ := (by
      have := (tvDistVec_pow_row_le_maxTvDist P μ_stat t (Y_seq m ω)).trans htv; rw
        [tvDistVec_apply] at this; linarith); have hxmb : A₁ * normC xm + B₁ ≤ 2 * Q := (by
      have hxm_le := tri_sub normC xm xk; rw [map_sub_rev normC xm xk] at hxm_le; have hA₁ : A₁ ≤ A
        := (by dsimp [A]; rw [effLip_def]; linarith [hw.2.1]); have hB₁ : B₁ ≤ B :=
        (by dsimp [B]; rw [effBound_def]; linarith [hw.2.2.1]); have hA₁B : A₁ * (B / A) ≤ B :=
        (by rw [mul_div_assoc', div_le_iff₀ hA]; nlinarith); dsimp [Q]; nlinarith [hF.1, hF.2.1,
        hdkm, apply_nonneg normC (xk - xStar), apply_nonneg normC xStar]); exact h1.trans
      ((mul_le_mul htvr hxmb (add_nonneg (mul_nonneg hF.1.le (apply_nonneg _ _)) hF.2.1.le)
      (by positivity)).trans_eq (by ring))); have hprod : ⟪gm ω, Δm⟫_ℝ ≤ (8 * L * δ / (θ * ℓ_cs ^
      2)) * Q ^ 2 := ((inner_le_dualSeminorm_mul normS hS _ Δm).trans ((mul_le_mul hgrad hΔm
      (apply_nonneg _ _) (by positivity)).trans_eq (by
      dsimp [A, B, Q]; field_simp [hθ.ne', hℓ.ne', hA.ne']; ring : _ = (8 * L * δ / (θ * ℓ_cs ^ 2 *
        A)) * Q ^ 2))).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (le_mul_of_one_le_right (by positivity) hA1.le)) (sq_nonneg Q)); exact
      hprod.trans ((quad_moreau (by positivity) hθ hu hu_le xk xStar).trans_eq (by ring))
section ContractionAndUnroll
variable (hbarF : IsExpectedContraction normC (expectedOp F μ_stat) β)
include hbarF
/-- Combined expected Markovian noise bound `𝔼[T_3]` for `1 ≤ t ≤ k` and `Antitone α`. -/
theorem integral_saError_T3_le (hα : ∀ j, 0 ≤ α j) (hanti : Antitone α) {t k : ℕ} (ht1 : 1 ≤ t) (htk
  : t ≤ k) (htv : P.maxTvDist μ_stat t ≤ α k) (hwin : windowStepSum α t k ≤ 1 / (4 * effLip A₁ A₂))
  : ∫ ω, α k * ⟪gradient (moreauEnvelope normC normS θ) (saIterate F α Y_seq w x₀ k ω - saFixedPoint
  normC (expectedOp F μ_stat)), F (saIterate F α Y_seq w x₀ k ω) (Y_seq k ω) - expectedOp F μ_stat
  (saIterate F α Y_seq w x₀ k ω)⟫_ℝ ∂μ ≤ (112 * L * (effLip A₁ A₂) ^ 2 * (1 + θ * u_cs ^ 2) * α k *
  windowStepSum α t k / (θ * ℓ_cs ^ 2)) * (∫ ω, moreauEnvelope normC normS θ (saIterate F α Y_seq w
  x₀ k ω - saFixedPoint normC (expectedOp F μ_stat)) ∂μ) + (56 * L * α k * windowStepSum α t k / (θ
  * ℓ_cs ^ 2)) * saConstC2 normC (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound
  B₁ B₂) := by
  let x := saIterate F α Y_seq w x₀; let xS := saFixedPoint normC (expectedOp F μ_stat); let M :=
    moreauEnvelope normC normS θ; let A := effLip A₁ A₂; let B := effBound B₁ B₂; let gM (j : ℕ) (ω
    : Ω) := gradient M (x j ω - xS); let dF (j : ℕ) (ω : Ω) := F (x j ω) (Y_seq k ω) - expectedOp F
    μ_stat (x j ω); have hMi := int_moreau_sa (normS := normS) hC hF hChain.adapted hw hθ xS k; have
    hFk := int_eval_sa hC hF hChain.adapted hw k k; have hFmt := int_eval_sa hC hF hChain.adapted hw
    (k - t) k; have hexpk := int_expOp_sa (μ_stat := μ_stat) hC hF hChain.adapted hw k; have hexpmt
    := int_expOp_sa (μ_stat := μ_stat) hC hF hChain.adapted hw (k - t); have hIn {j : ℕ} {Z : Ω →
    Euc ι} (hZ : Integrable Z μ) := int_inner_grad_sa (xStar := xS) hC hF hChain.adapted hw hS hθ hL
    hg j hZ; let T31 (ω : Ω) := ⟪gM k ω - gM (k - t) ω, dF k ω⟫_ℝ; let T32 (ω : Ω) := ⟪gM (k - t) ω,
    F (x k ω) (Y_seq k ω) - F (x (k - t) ω) (Y_seq k ω) + expectedOp F μ_stat (x (k - t) ω) -
    expectedOp F μ_stat (x k ω)⟫_ℝ; let T33 (ω : Ω) := ⟪gM (k - t) ω, dF (k - t) ω⟫_ℝ; have hT31i :
    Integrable T31 μ := (by
    rw [show T31 = fun ω ↦ ⟪gM k ω, dF k ω⟫_ℝ - ⟪gM (k - t) ω, dF k ω⟫_ℝ by
      ext ω; dsimp [T31]; rw [inner_sub_left]]; exact (hIn (hFk.sub hexpk)).sub (hIn (hFk.sub
        hexpk))); have hT32i : Integrable T32 μ := hIn (((hFk.sub hFmt).add hexpmt).sub hexpk); have
    hT33i : Integrable T33 μ := hIn (hFmt.sub hexpmt); rw [integral_const_mul, show (fun ω ↦ ⟪gM k
    ω, dF k ω⟫_ℝ) = (T31 + T32) + T33 by
    ext ω; simp only [Pi.add_apply, T31, T32, T33, dF, inner_sub_left, inner_add_right,
      inner_sub_right]; ring]; change α k * ∫ ω, ((T31 + T32) ω + T33 ω) ∂μ ≤ _; rw [integral_add
      (hT31i.add hT32i) hT33i]; change α k * ((∫ ω, (T31 ω + T32 ω) ∂μ) + ∫ ω, T33 ω ∂μ) ≤ _; rw
      [integral_add hT31i hT32i]; have h1 := integral_le_affine hT31i hMi (saError_T31_le hC hS hθ
      hL hℓ hu hℓ_le hu_le hg hF hbarF hw.2.1 hw.2.2.1 hw.2.2.2 hα htk hwin); have h2 :=
      integral_le_affine hT32i hMi (saError_T32_le hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC.2.1
      hw.2.1 hw.2.2.1 hw.2.2.2 hα htk hwin); have h3 := integral_saError_T33_le (xStar := xS) hC hS
      hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hw hα htk (hα k) htv hwin; set W := windowStepSum α t
      k; set IM := ∫ ω, M (x k ω - xS) ∂μ; set c2 := saConstC2 normC xS A B; let K₁ := L * A ^ 2 *
      (1 + θ * u_cs ^ 2) / (θ * ℓ_cs ^ 2); let K₂ := L / (θ * ℓ_cs ^ 2); have hIM : 0 ≤ IM :=
      integral_nonneg fun _ ↦ moreauEnvelope_nonneg normC normS hθ.le _; have hc2 : 0 ≤ c2 :=
      (by dsimp [c2]; rw [saConstC2_def]; positivity); have hαW := le_windowStepSum_of_antitone hα
      hanti ht1 htk; have hm1 : 32 * K₁ * α k * IM ≤ 32 * K₁ * W * IM := (by gcongr); have hm2 : 16
      * K₂ * α k * c2 ≤ 16 * K₂ * W * c2 := (by gcongr); refine (mul_le_mul_of_nonneg_left (show (∫
      ω, T31 ω ∂μ + ∫ ω, T32 ω ∂μ) + ∫ ω, T33 ω ∂μ ≤ (112 * K₁ * W) * IM + (56 * K₂ * W) * c2 from
      ?_) (hα k)).trans_eq (by dsimp [K₁, K₂]; ring); have h1' : ∫ ω, T31 ω ∂μ ≤ 16 * K₁ * W * IM +
      8 * K₂ * W * c2 := h1.trans_eq (by dsimp [K₁, K₂, W, c2, A, B]; ring); have h2' : ∫ ω, T32 ω
      ∂μ ≤ 64 * K₁ * W * IM + 32 * K₂ * W * c2 := h2.trans_eq
      (by dsimp [K₁, K₂, W, c2, A, B]; ring); have h3' : ∫ ω, T33 ω ∂μ ≤ 32 * K₁ * α k * IM + 16 *
      K₂ * α k * c2 := h3.trans_eq (by dsimp [K₁, K₂, c2, A, B]; ring); linarith
/-- One-step expected Moreau-envelope contraction inequality for `1 ≤ t ≤ k`. -/
theorem integral_moreauEnvelope_saIterate_succ_le (hα : ∀ j, 0 ≤ α j) (hanti : Antitone α) {t k : ℕ}
  (ht1 : 1 ≤ t) (htk : t ≤ k) (htv : P.maxTvDist μ_stat t ≤ α k) (hwin : windowStepSum α t k ≤ 1 /
  (4 * effLip A₁ A₂)) : ∫ ω, moreauEnvelope normC normS θ (saIterate F α Y_seq w x₀ (k + 1) ω -
  saFixedPoint normC (expectedOp F μ_stat)) ∂μ ≤ (1 - 2 * moreauPhi2 β θ ℓ_cs u_cs * α k +
  moreauPhi3 L θ ℓ_cs u_cs * (effLip A₁ A₂) ^ 2 * α k * windowStepSum α t k) * (∫ ω, moreauEnvelope
  normC normS θ (saIterate F α Y_seq w x₀ k ω - saFixedPoint normC (expectedOp F μ_stat)) ∂μ) +
  (moreauPhi3 L θ ℓ_cs u_cs * saConstC2 normC (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁
  A₂) (effBound B₁ B₂) * α k * windowStepSum α t k) / (2 * (1 + θ * u_cs ^ 2)) := by
  let x := saIterate F α Y_seq w x₀; let xS := saFixedPoint normC (expectedOp F μ_stat); let M :=
    moreauEnvelope normC normS θ; let A := effLip A₁ A₂; let B := effBound B₁ B₂; let φ₂₀ :=
    moreauPhi2 β θ ℓ_cs u_cs; have hMsm := isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hC hg;
    have hMk := int_moreau_sa (normS := normS) hC hF hChain.adapted hw hθ xS k; have hMk1 :=
    int_moreau_sa (normS := normS) hC hF hChain.adapted hw hθ xS (k + 1); let cDet := 1 - 2 * φ₂₀ *
    α k + 2 * L * A ^ 2 * (1 + θ * u_cs ^ 2) * (α k) ^ 2 / (θ * ℓ_cs ^ 2); let cAdd := (L * (α k) ^
    2 / (θ * ℓ_cs ^ 2)) * saConstC2 normC xS A B; let T2 (ω : Ω) := α k * ⟪gradient M (x k ω - xS),
    w k ω⟫_ℝ; let T3 (ω : Ω) := α k * ⟪gradient M (x k ω - xS), F (x k ω) (Y_seq k ω) - expectedOp F
    μ_stat (x k ω)⟫_ℝ; have hT2i : Integrable T2 μ := (int_inner_grad_sa (xStar := xS) hC hF
    hChain.adapted hw hS hθ hL hg k (hw.1.integrable k)).const_mul (α k); have hT3i : Integrable T3
    μ := (int_inner_grad_sa (xStar := xS) hC hF hChain.adapted hw hS hθ hL hg k ((int_eval_sa hC hF
    hChain.adapted hw k k).sub (int_expOp_sa (μ_stat := μ_stat) hC hF hChain.adapted hw
    k))).const_mul (α k); have hpt (ω : Ω) : M (x (k + 1) ω - xS) - T2 ω - T3 ω ≤ cDet * M (x k ω -
    xS) + cAdd := (by
    have hsm := hMsm.2.2 (x k ω - xS) (x (k + 1) ω - xS); dsimp only [x] at hsm; rw
      [sub_sub_sub_cancel_right, saIterate_succ, add_sub_cancel_left, inner_smul_right,
      map_smul_eq_mul, Real.norm_of_nonneg (hα k), mul_pow, ← saIterate_succ] at hsm; have hin : α k
      * ⟪gradient M (x k ω - xS), F (x k ω) (Y_seq k ω) - x k ω + w k ω⟫_ℝ = α k * ⟪gradient M (x k
      ω - xS), expectedOp F μ_stat (x k ω) - x k ω⟫_ℝ + T2 ω + T3 ω :=
      (by dsimp only [T2, T3]; simp only [inner_add_right, inner_sub_right]; ring); have hT1 :=
      mul_inner_gradient_moreauEnvelope_le normC normS hθ hL hℓ hu (hα k) hC hℓ_le hu_le hg
      (hbarF.apply_saFixedPoint hC) hbarF.2.2 (x k ω); rw [sqrt_div_sqrt_eq_sqrt_moreauPhi1 hθ.le, ←
      moreauPhi2_def] at hT1; have hT4 := saError_T4_le (xStar := xS) hθ hL hℓ hu hℓ_le hu_le hF
      hw.2.1 hw.2.2.1 hw.2.2.2 k ω; dsimp only [cDet, cAdd, φ₂₀, xS, x, M, A, B] at hin hsm hT4 ⊢;
      set v := F (saIterate F α Y_seq w x₀ k ω) (Y_seq k ω) - saIterate F α Y_seq w x₀ k ω + w k ω;
      linarith [hin, hsm, hT1, hT4, show ((L / θ) / 2) * ((α k) ^ 2 * (normS v) ^ 2) = (L * (α k) ^
      2 / (2 * θ)) * (normS v) ^ 2 by ring]); have hsle := integral_le_affine ((hMk1.sub hT2i).sub
    hT3i) hMk hpt; change ∫ ω, (((fun ω' ↦ M (x (k + 1) ω' - xS)) - T2) ω - T3 ω) ∂μ ≤ _ at hsle; rw
    [integral_sub (hMk1.sub hT2i) hT3i] at hsle; change (∫ ω, (M (x (k + 1) ω - xS) - T2 ω) ∂μ) - ∫
    ω, T3 ω ∂μ ≤ _ at hsle; rw [integral_sub hMk1 hT2i,
    integral_inner_gradient_moreauEnvelope_noise_eq_zero hC hS hθ hL hg hF hChain.adapted hw k,
    sub_zero] at hsle; have hT3b := integral_saError_T3_le hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC
    hChain hw hbarF hα hanti ht1 htk htv hwin; set W := windowStepSum α t k; set IM := ∫ ω, M (x k ω
    - xS) ∂μ; set c2 := saConstC2 normC xS A B; have hIM : 0 ≤ IM := integral_nonneg fun _ ↦
    moreauEnvelope_nonneg normC normS hθ.le _; have hc2 : 0 ≤ c2 :=
    (by dsimp [c2]; rw [saConstC2_def]; positivity); have hsq : (α k) ^ 2 ≤ α k * W := (by
    rw [sq]; exact mul_le_mul_of_nonneg_left (le_windowStepSum_of_antitone hα hanti ht1 htk) (hα
      k)); let K₁ := 2 * L * A ^ 2 * (1 + θ * u_cs ^ 2) / (θ * ℓ_cs ^ 2); have hcD : cDet ≤ 1 - 2 *
    φ₂₀ * α k + K₁ * (α k * W) := (by dsimp [cDet, K₁]; rw [div_mul_eq_mul_div]; gcongr); have hcA :
    cAdd ≤ (L * (α k * W) / (θ * ℓ_cs ^ 2)) * c2 := (by dsimp [cAdd]; gcongr); have hcomb : (1 - 2 *
    φ₂₀ * α k + K₁ * (α k * W)) * IM + (L * (α k * W) / (θ * ℓ_cs ^ 2)) * c2 + ((112 * L * A ^ 2 *
    (1 + θ * u_cs ^ 2) * α k * W / (θ * ℓ_cs ^ 2)) * IM + (56 * L * α k * W / (θ * ℓ_cs ^ 2)) * c2)
    = (1 - 2 * φ₂₀ * α k + moreauPhi3 L θ ℓ_cs u_cs * A ^ 2 * α k * W) * IM + (moreauPhi3 L θ ℓ_cs
    u_cs * c2 * α k * W) / (2 * (1 + θ * u_cs ^ 2)) := (by
    dsimp [K₁]; rw [moreauPhi3_def]; have hu1 : 1 + θ * u_cs ^ 2 ≠ 0 := (by positivity); field_simp
      [hθ.ne', hℓ.ne', hu1]; ring); linarith [mul_le_mul_of_nonneg_right hcD hIM]
/-- Unrolled finite-sample mean-square error bound from `K₀` under general lag sequence `t`. -/
theorem sa_unrolled_bound_from_index {ψ₂ : ℝ} {t : ℕ → ℕ} (hα : ∀ j, 0 ≤ α j) (hanti : Antitone α)
  (hφ₁ : moreauPhi1 θ ℓ_cs u_cs ≤ φ₁) (_hψ₂ : 0 < ψ₂) (hφ₃ : moreauPhi3 L θ ℓ_cs u_cs ≤ φ₃) {K₀ : ℕ}
  (ht1 : ∀ j, K₀ ≤ j → 1 ≤ t j) (ht_le : ∀ j, K₀ ≤ j → t j ≤ j) (htv : ∀ j, K₀ ≤ j → P.maxTvDist
  μ_stat (t j) ≤ α j) (hwin : ∀ j, K₀ ≤ j → windowStepSum α (t j) j ≤ 1 / (4 * effLip A₁ A₂))
  (hdrift : ∀ j, K₀ ≤ j → ψ₂ + φ₃ * (effLip A₁ A₂) ^ 2 * windowStepSum α (t j) j ≤ 2 * moreauPhi2 β
  θ ℓ_cs u_cs) {k : ℕ} (hk : K₀ ≤ k) : ∫ ω, (normC (saIterate F α Y_seq w x₀ k ω - saFixedPoint
  normC (expectedOp F μ_stat))) ^ 2 ∂μ ≤ φ₁ * (∫ ω, (normC (saIterate F α Y_seq w x₀ K₀ ω -
  saFixedPoint normC (expectedOp F μ_stat))) ^ 2 ∂μ) * (∏ j ∈ Ico K₀ k, (1 - ψ₂ * α j)) + φ₃ *
  saConstC2 normC (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁ B₂) * ∑ i ∈
  Ico K₀ k, α i * windowStepSum α (t i) i * ∏ j ∈ Ico (i + 1) k, (1 - ψ₂ * α j) := by
  let x := saIterate F α Y_seq w x₀; let xS := saFixedPoint normC (expectedOp F μ_stat); let M :=
    moreauEnvelope normC normS θ; let A := effLip A₁ A₂; let B := effBound B₁ B₂; let φ₃₀ :=
    moreauPhi3 L θ ℓ_cs u_cs; let c₂ := saConstC2 normC xS A B; let u₂ := 2 * (1 + θ * u_cs ^ 2);
    have hA1 := one_lt_effLip hF.1 hw.2.1; have hφ3p : 0 < φ₃ := (show 0 < φ₃₀
    by dsimp [φ₃₀]; rw [moreauPhi3_def]; positivity).trans_le hφ₃; have hc2n : 0 ≤ c₂ :=
    (by dsimp [c₂]; rw [saConstC2_def]; positivity); have hφ21 : moreauPhi2 β θ ℓ_cs u_cs ≤ 1 := (by
    rw [moreauPhi2_def]; linarith [mul_nonneg hbarF.1.le (Real.sqrt_nonneg (moreauPhi1 θ ℓ_cs
      u_cs))]); have h1nn : ∀ j ∈ Ico K₀ k, 0 ≤ 1 - ψ₂ * α j := fun j hj ↦ one_sub_mul_nn hA1 hα
    hanti (ht1 j (mem_Ico.mp hj).1) (ht_le j (mem_Ico.mp hj).1) (hwin j (mem_Ico.mp hj).1) (by
    have hW : 0 ≤ windowStepSum α (t j) j := sum_nonneg fun m _ ↦ hα m; linarith [hdrift j
      (mem_Ico.mp hj).1, show 0 ≤ φ₃ * A ^ 2 * windowStepSum α (t j) j by positivity]); let u (j :
    ℕ) := u₂ * ∫ ω, M (x j ω - xS) ∂μ; have hrec := affine_rec_unroll (u := u) (r := fun j ↦ 1 - ψ₂
    * α j) (b := fun j ↦ α j * windowStepSum α (t j) j) (c := φ₃ * c₂) hk h1nn fun j hj ↦ (by
    have hj0 := (mem_Ico.mp hj).1; let W := windowStepSum α (t j) j; have hW : 0 ≤ W := sum_nonneg
      fun m _ ↦ hα m; have hstep := integral_moreauEnvelope_saIterate_succ_le hC hS hθ hL hℓ hu
      hℓ_le hu_le hg hF hMC hChain hw hbarF hα hanti (ht1 j hj0) (ht_le j hj0) (htv j hj0) (hwin j
      hj0); have hrate : 1 - 2 * moreauPhi2 β θ ℓ_cs u_cs * α j + φ₃₀ * A ^ 2 * α j * W ≤ 1 - ψ₂ * α
      j := (by
      have hm3 : φ₃₀ * A ^ 2 * α j * W ≤ φ₃ * A ^ 2 * α j * W := (by gcongr; exact hα j); linarith
        [mul_le_mul_of_nonneg_right (hdrift j hj0) (hα j)]); have hms := mul_le_mul_of_nonneg_left
      hstep (show 0 ≤ u₂ by positivity); have hdiv : u₂ * ((φ₃₀ * c₂ * α j * W) / u₂) = φ₃₀ * c₂ *
      (α j * W) := (by have hne : u₂ ≠ 0 := (by dsimp [u₂]; positivity); field_simp [hne]); have hcl
      : φ₃₀ * c₂ * (α j * W) ≤ φ₃ * c₂ * (α j * W) := (by gcongr; exact mul_nonneg (hα j) hW); dsimp
      only [u]; nlinarith [mul_le_mul_of_nonneg_right hrate (show 0 ≤ u j by
      dsimp [u]; exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ moreauEnvelope_nonneg
        normC normS hθ.le _))]); have hMi (j : ℕ) := int_moreau_sa (normS := normS) hC hF
    hChain.adapted hw hθ xS j; have hni (j : ℕ) := int_normC_sq_sa hC hF hChain.adapted hw xS j;
    have hlo : ∫ ω, (normC (x k ω - xS)) ^ 2 ∂μ ≤ u k := (by
    dsimp [u, u₂]; rw [← integral_const_mul]; exact integral_mono_ae (hni k) ((hMi k).const_mul _)
      (Eventually.of_forall fun _ ↦ normC_sq_le_moreau hθ hu hu_le _)); have hhi : u K₀ ≤ φ₁ * (∫ ω,
    (normC (x K₀ ω - xS)) ^ 2 ∂μ) := (by
    have h2 : 2 * (1 + θ * ℓ_cs ^ 2) * (∫ ω, M (x K₀ ω - xS) ∂μ) ≤ ∫ ω, (normC (x K₀ ω - xS)) ^ 2 ∂μ
      := (by
      rw [← integral_const_mul]; exact integral_mono_ae ((hMi K₀).const_mul _) (hni K₀)
        (Eventually.of_forall fun ω ↦ by
        have h := pow_le_pow_left₀ (by positivity) (mul_moreauSeminorm_le_normC normC normS hθ hℓ
          hℓ_le (x K₀ ω - xS)) 2; rw [mul_pow, Real.sq_sqrt (by positivity)] at h; dsimp [M]; rw
          [moreauEnvelope_eq_half_sq normC normS hθ]; linarith)); have h1ℓ : 0 < 1 + θ * ℓ_cs ^ 2 :=
      (by positivity); dsimp [u, u₂]; rw [show 2 * (1 + θ * u_cs ^ 2) = moreauPhi1 θ ℓ_cs u_cs * (2
      * (1 + θ * ℓ_cs ^ 2)) by
      rw [moreauPhi1_def]; field_simp [h1ℓ.ne'], mul_assoc]; exact (mul_le_mul_of_nonneg_left h2
        (by rw [moreauPhi1_def]; positivity)).trans (mul_le_mul_of_nonneg_right hφ₁ (integral_nonneg
        fun _ ↦ sq_nonneg _))); exact hlo.trans (hrec.trans (add_le_add (mul_le_mul_of_nonneg_right
        hhi (prod_nonneg fun j hj ↦ h1nn j hj)) le_rfl))
/-- Finite-sample Markovian SA bound under `IsAdmissibleStepSeq` with clamped lag `max t_i 1`. -/
theorem sa_main_bound_admissible (hφ₁ : moreauPhi1 θ ℓ_cs u_cs ≤ φ₁) (hφ₂_pos : 0 < φ₂) (hφ₂ : φ₂ ≤
  moreauPhi2 β θ ℓ_cs u_cs) (hφ₃ : moreauPhi3 L θ ℓ_cs u_cs ≤ φ₃) (hα_pos : ∀ j, 0 < α j) (hadm :
  IsAdmissibleStepSeq P μ_stat φ₂ φ₃ (effLip A₁ A₂) α) (hmix : ∀ j, max (saBurnIn P μ_stat α) 1 ≤ j
  → P.mixingTime μ_stat (α j) ≤ j) : (∀ k ≤ max (saBurnIn P μ_stat α) 1, ∀ ω, (normC (saIterate F α
  Y_seq w x₀ k ω - saFixedPoint normC (expectedOp F μ_stat))) ^ 2 ≤ saConstC1 normC x₀ (saFixedPoint
  normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁ B₂)) ∧ ∀ k, max (saBurnIn P μ_stat α) 1 ≤
  k → ∫ ω, (normC (saIterate F α Y_seq w x₀ k ω - saFixedPoint normC (expectedOp F μ_stat))) ^ 2 ∂μ
  ≤ φ₁ * saConstC1 normC x₀ (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁
  B₂) * (∏ j ∈ Ico (max (saBurnIn P μ_stat α) 1) k, (1 - φ₂ * α j)) + φ₃ * saConstC2 normC
  (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁ B₂) * ∑ i ∈ Ico (max
  (saBurnIn P μ_stat α) 1) k, α i * windowStepSum α (max (P.mixingTime μ_stat (α i)) 1) i * ∏ j ∈
  Ico (i + 1) k, (1 - φ₂ * α j) := by
  let x := saIterate F α Y_seq w x₀; let xS := saFixedPoint normC (expectedOp F μ_stat); let A :=
    effLip A₁ A₂; let c₁ := saConstC1 normC x₀ xS A (effBound B₁ B₂); have hA1 := one_lt_effLip hF.1
    hw.2.1; have hA := zero_lt_one.trans hA1; have hφ3p : 0 < φ₃ := (show 0 < moreauPhi3 L θ ℓ_cs
    u_cs by rw [moreauPhi3_def]; positivity).trans_le hφ₃; let K₁ := max (saBurnIn P μ_stat α) 1
  have hpre : ∀ k ≤ K₁, ∀ ω, (normC (x k ω - xS)) ^ 2 ≤ c₁ := fun k hk ω ↦ by
    have htK₁ : max (P.mixingTime μ_stat (α K₁)) 1 = K₁ := le_antisymm (max_le (hmix K₁ le_rfl)
      (le_max_right _ _)) <| by
      by_cases hK : 1 ≤ saBurnIn P μ_stat α
      · rw [show K₁ = saBurnIn P μ_stat α from max_eq_left hK]; have := lt_mixingTime_of_lt_saBurnIn
          (P := P) (μ_stat := μ_stat) (α := α) (k := saBurnIn P μ_stat α - 1) (by omega); have :=
          hMC.mixingTime_antitone_on (hα_pos (saBurnIn P μ_stat α)) (hadm.2.1 (Nat.sub_le _ 1));
          omega
      · have : K₁ = 1 := max_eq_right (by omega); omega
    have hwK₁ := (hadm.2.2 K₁ (hmix K₁ le_rfl)).trans (min_le_right _ _); rw [htK₁,
      windowStepSum_def, Nat.sub_self] at hwK₁; exact sq_normC_saIterate_sub_le_saConstC1 hF hw.2.1
      hw.2.2.1 hw.2.2.2 hadm.1 _ hwK₁ hk ω
  refine ⟨hpre, fun k hk ↦ ?_⟩; have hu0 := sa_unrolled_bound_from_index hC hS hθ hL hℓ hu hℓ_le
    hu_le hg hF hMC hChain hw hbarF hadm.1 hadm.2.1 hφ₁ hφ₂_pos hφ₃ (t := fun j ↦ max (P.mixingTime
    μ_stat (α j)) 1) (K₀ := K₁) (fun _ _ ↦ le_max_right _ _) (fun j hj ↦ max_le (hmix j hj)
    (le_trans (le_max_right _ _) hj)) (fun j _ ↦ (P.maxTvDist_antitone hMC.1 hMC.2.2.1 (le_max_left
    _ _)).trans (hMC.maxTvDist_mixingTime_le (hα_pos j))) (fun j hj ↦ (hadm.2.2 j (hmix j hj)).trans
    (min_le_right _ _)) (fun j hj ↦ by
    linarith [(le_div_iff₀' (mul_pos hφ3p (sq_pos_of_pos hA))).mp ((hadm.2.2 j (hmix j hj)).trans
      (min_le_left _ _))]) hk; have hIK₁ : ∫ ω, (normC (x K₁ ω - xS)) ^ 2 ∂μ ≤ c₁ :=
    (integral_mono_ae (int_normC_sq_sa hC hF hChain.adapted hw xS K₁) (integrable_const _)
    (Eventually.of_forall (hpre K₁ le_rfl))).trans_eq (by simp [c₁, xS]); have hφ1n : 0 ≤ φ₁ :=
    (show 0 ≤ moreauPhi1 θ ℓ_cs u_cs by rw [moreauPhi1_def]; positivity).trans hφ₁; have hφ22 : φ₂ ≤
    2 := hφ₂.trans (by
    rw [moreauPhi2_def]; linarith [mul_nonneg hbarF.1.le (Real.sqrt_nonneg (moreauPhi1 θ ℓ_cs
      u_cs))]); have hpnn := prod_nonneg fun j (hj : j ∈ Ico K₁ k) ↦ one_sub_mul_nn hA1 hadm.1
    hadm.2.1 (le_max_right (P.mixingTime μ_stat (α j)) 1) (max_le (hmix j (mem_Ico.mp hj).1)
    (le_trans (le_max_right _ _) (mem_Ico.mp hj).1)) ((hadm.2.2 j (hmix j (mem_Ico.mp hj).1)).trans
    (min_le_right _ _)) hφ22; exact hu0.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hIK₁ hφ1n) hpnn) le_rfl)
/-- Literal unclamped finite-sample Markovian SA bound on `[Nontrivial Y]` for `α 0 < 1 / 2`. -/
theorem sa_main_bound_literal [Nontrivial Y] (hφ₁ : moreauPhi1 θ ℓ_cs u_cs ≤ φ₁) (hφ₂_pos : 0 < φ₂)
  (hφ₂ : φ₂ ≤ moreauPhi2 β θ ℓ_cs u_cs) (hφ₃ : moreauPhi3 L θ ℓ_cs u_cs ≤ φ₃) (hα_pos : ∀ j, 0 < α
  j) (hα0 : α 0 < 1 / 2) (hlit : IsLiteralStepSeq P μ_stat φ₂ φ₃ (effLip A₁ A₂) α) (hmix : ∀ j,
  saBurnIn P μ_stat α ≤ j → P.mixingTime μ_stat (α j) ≤ j) : (∀ k < saBurnIn P μ_stat α, ∀ ω, (normC
  (saIterate F α Y_seq w x₀ k ω - saFixedPoint normC (expectedOp F μ_stat))) ^ 2 ≤ saConstC1 normC
  x₀ (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁ B₂)) ∧ ∀ k, saBurnIn P
  μ_stat α ≤ k → ∫ ω, (normC (saIterate F α Y_seq w x₀ k ω - saFixedPoint normC (expectedOp F
  μ_stat))) ^ 2 ∂μ ≤ φ₁ * saConstC1 normC x₀ (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁
  A₂) (effBound B₁ B₂) * (∏ j ∈ Ico (saBurnIn P μ_stat α) k, (1 - φ₂ * α j)) + φ₃ * saConstC2 normC
  (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁ B₂) * ∑ i ∈ Ico (saBurnIn P
  μ_stat α) k, α i * windowStepSum α (P.mixingTime μ_stat (α i)) i * ∏ j ∈ Ico (i + 1) k, (1 - φ₂ *
  α j) := by
  have hadm := (hMC.isAdmissibleStepSeq_iff_isLiteralStepSeq φ₂ φ₃ (effLip A₁ A₂) hα_pos hα0).mpr
    hlit; have ht1 : ∀ j, 1 ≤ P.mixingTime μ_stat (α j) := fun j ↦ hMC.one_le_mixingTime (hα_pos j)
    ((hlit.2.1 (Nat.zero_le j)).trans_lt hα0); have hK1 : 1 ≤ saBurnIn P μ_stat α := (by
    by_contra! hlt; exact (ht1 0).not_gt (Nat.lt_one_iff.mpr (Nat.eq_zero_of_le_zero (hmix 0
      (by omega))))); have hm := sa_main_bound_admissible hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC
      hChain hw hbarF hφ₁ hφ₂_pos hφ₂ hφ₃ hα_pos hadm (fun j hj ↦ hmix j (by omega)); refine ⟨fun k
      hk ω ↦ hm.1 k (by omega) ω, fun k hk ↦ ?_⟩; have h2 := hm.2 k (by omega); rw [max_eq_left hK1]
      at h2; rwa [sum_congr rfl fun i _ ↦ by rw [max_eq_left (ht1 i)]] at h2
end ContractionAndUnroll
end MarkovianExpectation
end FilteredMarkovianDrift
end Papers.arxiv_2102_01567
end
