module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Andrea Aveni, Sayan
   Mukherjee, "Concerning three classes of non-Diophantine arithmetics", arXiv:2102.04197 (v3),
   https://arxiv.org/abs/2102.04197, DOI: https://doi.org/10.2140/involve.2022.15.763. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.ProjIcc
public import Papers.arxiv_2102_04197.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Class `A_{-M,M}` of Non-Diophantine Prearithmetics

Formalization of the bounded symmetric prearithmetics `A_{-M,M} = ([-M, M], ⊞, ⊠, ≤)` for
`M ≥ 1` from Caprio, Aveni, and Mukherjee (`arXiv:2102.04197v3`,
`Template.tex`).

## Main declarations

- `Papers.arxiv_2102_04197.IsClassABoxMCarrier`: axiomatic characterization of subsets
  `A ⊆ [-M, M]` closed under negation and clamped `+`/`*`, with `isClassABoxMCarrier_def`,
  `isClassABoxMCarrier_iff`, and `Papers.arxiv_2102_04197.Icc_isClassABoxMCarrier`.
- `Papers.arxiv_2102_04197.rationalNegOneOneIcc`,
  `Papers.arxiv_2102_04197.rationalNegOneOneIcc_isClassABoxMCarrier`,
  `Papers.arxiv_2102_04197.rationalNegOneOneIcc_ne_Icc`,
  `Papers.arxiv_2102_04197.not_forall_isClassABoxMCarrier_eq_Icc`: disproof of the unguarded
  claim that binary clamped operations force `A = [-M, M]`.
- `Papers.arxiv_2102_04197.boxSeriesPartialSum`,
  `Papers.arxiv_2102_04197.eq_Icc_of_isClassABoxMCarrier_of_seriesClosed`: repaired theorem
  showing that adding closure under limits of `⊞`-series forces `A = [-M, M]` for all `M ≥ 1`.
- `Papers.arxiv_2102_04197.projABoxM`, `Papers.arxiv_2102_04197.zeroABoxM`,
  `Papers.arxiv_2102_04197.oneABoxM`, `Papers.arxiv_2102_04197.topABoxM`,
  `Papers.arxiv_2102_04197.botABoxM`, `Papers.arxiv_2102_04197.negABoxM`,
  `Papers.arxiv_2102_04197.boxAdd`, `Papers.arxiv_2102_04197.boxMul`,
  `Papers.arxiv_2102_04197.prearithmeticABoxM`: concrete carrier `[-M, M]`, operations, and
  prearithmetic structure.
- `Papers.arxiv_2102_04197.boxAdd_comm`, `Papers.arxiv_2102_04197.boxAdd_zero`,
  `Papers.arxiv_2102_04197.zero_boxAdd`, `Papers.arxiv_2102_04197.boxAdd_neg_self`,
  `Papers.arxiv_2102_04197.boxMul_comm`, `Papers.arxiv_2102_04197.boxMul_one`,
  `Papers.arxiv_2102_04197.one_boxMul`, `Papers.arxiv_2102_04197.boxMul_zero`,
  `Papers.arxiv_2102_04197.zero_boxMul`, `Papers.arxiv_2102_04197.boxMul_neg`,
  `Papers.arxiv_2102_04197.neg_boxMul`, `Papers.arxiv_2102_04197.complete_linear_order_abox`:
  algebraic and complete linear order properties.
- `Papers.arxiv_2102_04197.not_boxAdd_assoc`,
  `Papers.arxiv_2102_04197.boxAdd_neg_two_counterexample`,
  `Papers.arxiv_2102_04197.not_exists_semiring_abox`: failure of addition associativity for all
  `M ≥ 1` and absence of any compatible `Semiring` structure.
- `Papers.arxiv_2102_04197.boxAdd_top_one`, `Papers.arxiv_2102_04197.boxAdd_top_of_nonneg`,
  `Papers.arxiv_2102_04197.weaklyProjective_abox`, `Papers.arxiv_2102_04197.weakProjAdd_abox`,
  `Papers.arxiv_2102_04197.weakProjMul_abox`: heap-paradox resolution and weak projectivity with
  respect to `realPrearithmetic`.
- `Papers.arxiv_2102_04197.tendsto_projABoxM_iff`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_partialSum_iff`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_partialSum_Icc_iff`: characterization of
  convergence of weak projections in `EReal` terms.
- `Papers.arxiv_2102_04197.projERealABoxM`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_of_tendsto_ereal`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_ereal`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_nhds`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_atTop`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_atBot`,
  `Papers.arxiv_2102_04197.exists_tendsto_projABoxM_abs_sum`: convergence of weak projections of
  series with extended-real limits and absolute convergence of projected series.
- `Papers.arxiv_2102_04197.exists_series_projABoxM_tail_ne`,
  `Papers.arxiv_2102_04197.exists_series_projABoxM_split_ne`: failure of tail splitting for weak
  projections of convergent real series.
- Intended-domain non-vacuity witnesses:
  `Papers.arxiv_2102_04197.not_exists_tendsto_projABoxM_osc`,
  `Papers.arxiv_2102_04197.osc_fails_prop1_cases`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_ones`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_neg_ones`,
  `Papers.arxiv_2102_04197.exists_tendsto_projABoxM_alt_series`.

## Source correspondence

`Template.tex` (`arXiv:2102.04197v3`):

- Section 1, Table 1 col. 2 (ll. 168, 177–188): `Papers.arxiv_2102_04197.prearithmeticABoxM`,
  `Papers.arxiv_2102_04197.weaklyProjective_abox`,
  `Papers.arxiv_2102_04197.not_exists_semiring_abox`,
  `Papers.arxiv_2102_04197.exists_tendsto_projABoxM_abs_sum`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_ereal`.
- Section 3 (ll. 535–569): `Papers.arxiv_2102_04197.IsClassABoxMCarrier`,
  `Papers.arxiv_2102_04197.Icc_isClassABoxMCarrier`.
- Section 3 (ll. 570–581):
  `Papers.arxiv_2102_04197.not_forall_isClassABoxMCarrier_eq_Icc`,
  `Papers.arxiv_2102_04197.eq_Icc_of_isClassABoxMCarrier_of_seriesClosed`,
  `Papers.arxiv_2102_04197.not_boxAdd_assoc`,
  `Papers.arxiv_2102_04197.boxAdd_neg_two_counterexample`,
  `Papers.arxiv_2102_04197.not_exists_semiring_abox`,
  `Papers.arxiv_2102_04197.boxAdd_top_one`,
  `Papers.arxiv_2102_04197.weaklyProjective_abox`,
  `Papers.arxiv_2102_04197.weakProjAdd_abox`,
  `Papers.arxiv_2102_04197.weakProjMul_abox`.
- Section 3, `` (ll. 582–596): `Papers.arxiv_2102_04197.tendsto_projABoxM_iff`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_partialSum_iff`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_partialSum_Icc_iff`.
- Section 3, Corollary (ll. 598–600):
  `Papers.arxiv_2102_04197.exists_tendsto_projABoxM_abs_sum`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_ereal`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_nhds`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_atTop`,
  `Papers.arxiv_2102_04197.tendsto_projABoxM_sum_of_tendsto_atBot`.
- Section 3 (ll. 640–642): `Papers.arxiv_2102_04197.exists_series_projABoxM_tail_ne`,
  `Papers.arxiv_2102_04197.exists_series_projABoxM_split_ne`.

## Formalization notes

- At `Template.tex` l. 570 (`arXiv:2102.04197v3`), the text derives `A_{-M,M} = [-M, M]` from the
  axiomatic conditions `(i)-(iii)` by analogy with the positive-interval argument. Because
  `(i)-(iii)` only impose closure under binary clamped operations, `[-1, 1] ∩ ℚ` satisfies
  `IsClassABoxMCarrier 1` while being a proper subset of `[-1, 1]`
  (`rationalNegOneOneIcc_isClassABoxMCarrier`, `rationalNegOneOneIcc_ne_Icc`,
  `not_forall_isClassABoxMCarrier_eq_Icc`); adding closure under limits of `⊞`-series recovers
  `A = [-M, M]` (`eq_Icc_of_isClassABoxMCarrier_of_seriesClosed`). In the referenced greedy
  expansion at l. 243, the printed exponent `x^j` corresponds to `x^{j+1}`.
- At l. 570, the verification of `(-2 ⊞ M) ⊞ 1` prints the intermediate expression
  `-1 ⊞ M = M - 1`; for `M ≥ 2`, the intermediate evaluation is `(M - 2) ⊞ 1 = M - 1`, and the
  inequality `-2 ⊞ (M ⊞ 1) = M - 2 ≠ M - 1 = (-2 ⊞ M) ⊞ 1` still holds
  (`boxAdd_neg_two_counterexample`).
- At l. 583, `y_n := \sum_{n \leq k} x_n` is formalized as the finite partial sum
  `\sum_{n=1}^k x_n`.
- At ll. 585–587, `liminf`/`limsup` are interpreted in `EReal` so that sequences diverging to
  `±∞` satisfy `liminf = +∞ ≥ M` and `limsup = -∞ ≤ -M`.
-/

public section

namespace Papers.arxiv_2102_04197

open Filter Topology
open scoped Topology

/-! ### Axiomatic Carrier Characterization and Series Closure -/

/-- Axiomatic characterization of a carrier `A ⊆ [-M, M]` closed under negation, clamped addition,
and clamped multiplication. -/
@[expose] def IsClassABoxMCarrier (M : ℝ) (A : Set ℝ) : Prop :=
  A ⊆ Set.Icc (-M) M ∧
  -M ∈ A ∧ M ∈ A ∧ (0 : ℝ) ∈ A ∧ (1 : ℝ) ∈ A ∧
  (∃ x ∈ A, x ∈ Set.Ioo (0 : ℝ) 1) ∧
  (∀ b ∈ A, -b ∈ A) ∧
  (∀ a ∈ A, ∀ b ∈ A, max (-M) (min M (a + b)) ∈ A) ∧
  (∀ a ∈ A, ∀ b ∈ A, max (-M) (min M (a * b)) ∈ A)

/-- Definitional unfolding of `IsClassABoxMCarrier`. -/
theorem isClassABoxMCarrier_def (M : ℝ) (A : Set ℝ) :
    IsClassABoxMCarrier M A =
      (A ⊆ Set.Icc (-M) M ∧ -M ∈ A ∧ M ∈ A ∧ (0 : ℝ) ∈ A ∧ (1 : ℝ) ∈ A ∧
        (∃ x ∈ A, x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ b ∈ A, -b ∈ A) ∧
        (∀ a ∈ A, ∀ b ∈ A, max (-M) (min M (a + b)) ∈ A) ∧
        (∀ a ∈ A, ∀ b ∈ A, max (-M) (min M (a * b)) ∈ A)) := rfl

/-- Equivalence characterization of `IsClassABoxMCarrier`. -/
@[simp, grind =]
theorem isClassABoxMCarrier_iff (M : ℝ) (A : Set ℝ) :
    IsClassABoxMCarrier M A ↔
      A ⊆ Set.Icc (-M) M ∧ -M ∈ A ∧ M ∈ A ∧ (0 : ℝ) ∈ A ∧ (1 : ℝ) ∈ A ∧
      (∃ x ∈ A, x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ b ∈ A, -b ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, max (-M) (min M (a + b)) ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, max (-M) (min M (a * b)) ∈ A) := Iff.rfl

/-- Any carrier satisfying `IsClassABoxMCarrier M A` forces `1 ≤ M`. -/
theorem IsClassABoxMCarrier.one_le {M : ℝ} {A : Set ℝ} (hA : IsClassABoxMCarrier M A) : 1 ≤ M :=
  (hA.1 hA.2.2.2.2.1).2

/-- The full interval `Set.Icc (-M) M` satisfies `IsClassABoxMCarrier M` whenever `1 ≤ M`. -/
theorem Icc_isClassABoxMCarrier {M : ℝ} (hM : 1 ≤ M) :
    IsClassABoxMCarrier M (Set.Icc (-M) M) := by
  refine ⟨Set.Subset.rfl, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, hM⟩,
    ⟨1 / 2, ⟨by linarith, by linarith⟩, by norm_num⟩, ?_, ?_, ?_⟩
  · intro b hb; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  · intro a _ b _; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro a _ b _; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The rational elements of `[-1, 1]`. -/
@[expose] def rationalNegOneOneIcc : Set ℝ := Set.Icc (-1 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)

/-- Definitional unfolding of `rationalNegOneOneIcc`. -/
theorem rationalNegOneOneIcc_def :
    rationalNegOneOneIcc = Set.Icc (-1 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ) := rfl

/-- Membership characterization for `rationalNegOneOneIcc`. -/
@[simp, grind =]
theorem mem_rationalNegOneOneIcc_iff (x : ℝ) :
    x ∈ rationalNegOneOneIcc ↔ x ∈ Set.Icc (-1 : ℝ) 1 ∧ x ∈ Set.range ((↑) : ℚ → ℝ) := Iff.rfl

private lemma clamp_mem_rationalNegOneOneIcc {r : ℝ} (hr : r ∈ Set.range ((↑) : ℚ → ℝ)) :
    max (-1 : ℝ) (min 1 r) ∈ rationalNegOneOneIcc := by
  refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
  rcases le_total (-1 : ℝ) (min 1 r) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total 1 r with h2 | h2
    · exact ⟨1, by rw [min_eq_left h2]; norm_num⟩
    · rwa [min_eq_right h2]
  · exact ⟨-1, by rw [max_eq_left h1]; norm_num⟩

/-- `rationalNegOneOneIcc` satisfies every axiom of `IsClassABoxMCarrier 1`. -/
theorem rationalNegOneOneIcc_isClassABoxMCarrier :
    IsClassABoxMCarrier 1 rationalNegOneOneIcc := by
  refine ⟨Set.inter_subset_left,
    ⟨⟨le_rfl, by norm_num⟩, ⟨-1, by norm_num⟩⟩, ⟨⟨by norm_num, le_rfl⟩, ⟨1, by norm_num⟩⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨0, by norm_num⟩⟩, ⟨⟨by norm_num, le_rfl⟩, ⟨1, by norm_num⟩⟩,
    ⟨1 / 2, ⟨⟨by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num⟩⟩, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro b ⟨hb, ⟨q, rfl⟩⟩
    exact ⟨⟨by linarith [hb.2], by linarith [hb.1]⟩, ⟨-q, by push_cast; rfl⟩⟩
  · rintro a ⟨_, ⟨qa, rfl⟩⟩ b ⟨_, ⟨qb, rfl⟩⟩
    exact clamp_mem_rationalNegOneOneIcc ⟨qa + qb, by push_cast; rfl⟩
  · rintro a ⟨_, ⟨qa, rfl⟩⟩ b ⟨_, ⟨qb, rfl⟩⟩
    exact clamp_mem_rationalNegOneOneIcc ⟨qa * qb, by push_cast; rfl⟩

/-- `rationalNegOneOneIcc` is a proper subset of `Set.Icc (-1 : ℝ) 1`. -/
theorem rationalNegOneOneIcc_ne_Icc :
    rationalNegOneOneIcc ≠ Set.Icc (-1 : ℝ) 1 := by
  intro heq
  have hsq : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hmem : Real.sqrt 2 / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [← heq, mem_rationalNegOneOneIcc_iff] at hmem
  rcases hmem.2 with ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨2 * q, ?_⟩
  push_cast
  linarith

/-- Negation of the bare axiomatic claim
`∀ M ≥ 1, IsClassABoxMCarrier M A → A = Set.Icc (-M) M`. -/
theorem not_forall_isClassABoxMCarrier_eq_Icc :
    ¬ ∀ M : ℝ, 1 ≤ M → ∀ A : Set ℝ, IsClassABoxMCarrier M A → A = Set.Icc (-M) M := by
  intro hall
  exact rationalNegOneOneIcc_ne_Icc
    (hall 1 le_rfl rationalNegOneOneIcc rationalNegOneOneIcc_isClassABoxMCarrier)

/-- Left-associated partial `⊞`-sum of the first `n` terms of `s : ℕ → ℝ` in `[-M, M]`. -/
@[expose] def boxSeriesPartialSum (M : ℝ) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (-M) (min M (boxSeriesPartialSum M s n + s n))

@[simp, grind =]
theorem boxSeriesPartialSum_zero (M : ℝ) (s : ℕ → ℝ) :
    boxSeriesPartialSum M s 0 = 0 :=
  rfl

@[simp, grind =]
theorem boxSeriesPartialSum_succ (M : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    boxSeriesPartialSum M s (n + 1) = max (-M) (min M (boxSeriesPartialSum M s n + s n)) :=
  rfl

/-- Every partial `⊞`-sum of a sequence with values in `A` remains in `A`. -/
theorem boxSeriesPartialSum_mem {M : ℝ} {A : Set ℝ} (hA : IsClassABoxMCarrier M A)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ A) : ∀ n, boxSeriesPartialSum M s n ∈ A
  | 0 => hA.2.2.2.1
  | n + 1 => hA.2.2.2.2.2.2.2.1 _ (boxSeriesPartialSum_mem hA hs n) _ (hs n)

private lemma boxSeriesPartialSum_eq_sum_of_mem {M : ℝ} {s : ℕ → ℝ}
    (hmem : ∀ n, ∑ i ∈ Finset.range n, s i ∈ Set.Icc (-M) M) :
    ∀ n, boxSeriesPartialSum M s n = ∑ i ∈ Finset.range n, s i
  | 0 => by simp
  | n + 1 => by
    rw [boxSeriesPartialSum_succ, boxSeriesPartialSum_eq_sum_of_mem hmem n,
      ← Finset.sum_range_succ]
    have h := hmem (n + 1)
    rw [min_eq_right h.2, max_eq_right h.1]

private lemma pow_succ_mem_of_isClassABoxMCarrier {M : ℝ} {A : Set ℝ}
    (hA : IsClassABoxMCarrier M A) {x : ℝ} (hxA : x ∈ A) (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ n : ℕ, x ^ (n + 1) ∈ A
  | 0 => by simpa using hxA
  | n + 1 => by
    have ih := pow_succ_mem_of_isClassABoxMCarrier hA hxA hx0 hx1 n
    have hM := hA.one_le
    have hpow_pos : 0 < x ^ (n + 1) := pow_pos hx0 _
    have hpow_le : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0.le hx1.le
    have hprod_le : x ^ (n + 1) * x ≤ 1 := by
      calc x ^ (n + 1) * x ≤ 1 * 1 := mul_le_mul hpow_le hx1.le hx0.le zero_le_one
        _ = 1 := mul_one 1
    have hprod_mem : x ^ (n + 1) * x ∈ Set.Icc (-M) M :=
      ⟨by linarith [mul_nonneg hpow_pos.le hx0.le], by linarith⟩
    have hcl := hA.2.2.2.2.2.2.2.2 _ ih _ hxA
    rwa [min_eq_right hprod_mem.2, max_eq_right hprod_mem.1, ← pow_succ] at hcl

private lemma nsmul_mem_of_isClassABoxMCarrier {M : ℝ} {A : Set ℝ}
    (hA : IsClassABoxMCarrier M A) {y : ℝ} (hyA : y ∈ A) (hy0 : 0 ≤ y) :
    ∀ k : ℕ, (k : ℝ) * y ≤ M → (k : ℝ) * y ∈ A
  | 0, _ => by simpa using hA.2.2.2.1
  | k + 1, hk => by
    have hM := hA.one_le
    have hk1 : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    have ih := nsmul_mem_of_isClassABoxMCarrier hA hyA hy0 k
      ((mul_le_mul_of_nonneg_right hk1 hy0).trans hk)
    have hsum_eq : (k : ℝ) * y + y = ((k + 1 : ℕ) : ℝ) * y := by push_cast; ring
    have hsum_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) hy0
    have hcl := hA.2.2.2.2.2.2.2.1 _ ih _ hyA
    rwa [hsum_eq, min_eq_right hk, max_eq_right (by linarith)] at hcl

private noncomputable def greedyRem (x z : ℝ) : ℕ → ℝ
  | 0 => z
  | k + 1 =>
    let rk := greedyRem x z k
    rk - ((Nat.ceil (rk / x ^ (k + 1)) - 1 : ℕ) : ℝ) * x ^ (k + 1)

private lemma greedyRem_bounds {x z : ℝ} (hx0 : 0 < x) (hz0 : 0 < z) :
    ∀ n : ℕ, 0 < greedyRem x z n ∧ greedyRem x z n ≤ z ∧ (n = 0 ∨ greedyRem x z n ≤ x ^ n)
  | 0 => ⟨hz0, le_rfl, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨hrn_pos, hrn_le_z, _⟩ := greedyRem_bounds hx0 hz0 n
    have hxp : 0 < x ^ (n + 1) := pow_pos hx0 _
    set c : ℕ := Nat.ceil (greedyRem x z n / x ^ (n + 1))
    have hc_pos : 0 < c := Nat.ceil_pos.mpr (div_pos hrn_pos hxp)
    have hlt_ceil : ((c - 1 : ℕ) : ℝ) < greedyRem x z n / x ^ (n + 1) :=
      Nat.lt_ceil.mp (Nat.sub_lt hc_pos Nat.one_pos)
    have hle_ceil : greedyRem x z n / x ^ (n + 1) ≤ (c : ℝ) := Nat.le_ceil _
    have hc_eq : (c : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by
      have := Nat.sub_add_cancel hc_pos
      exact_mod_cast this.symm
    have hr_succ : greedyRem x z (n + 1) =
        greedyRem x z n - ((c - 1 : ℕ) : ℝ) * x ^ (n + 1) := rfl
    have hmul_lt : ((c - 1 : ℕ) : ℝ) * x ^ (n + 1) < greedyRem x z n :=
      (lt_div_iff₀ hxp).mp hlt_ceil
    have hnonneg : 0 ≤ ((c - 1 : ℕ) : ℝ) * x ^ (n + 1) :=
      mul_nonneg (Nat.cast_nonneg _) hxp.le
    have h1 : greedyRem x z n ≤ (c : ℝ) * x ^ (n + 1) := (div_le_iff₀ hxp).mp hle_ceil
    rw [hc_eq, add_mul, one_mul] at h1
    exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩

/-- If `A` satisfies `IsClassABoxMCarrier M A` and is closed under limits of `⊞`-series of terms
in `A`, then `A = Set.Icc (-M) M`. -/
theorem eq_Icc_of_isClassABoxMCarrier_of_seriesClosed {M : ℝ} {A : Set ℝ}
    (hA : IsClassABoxMCarrier M A)
    (hclosed : ∀ (s : ℕ → ℝ) (l : ℝ), (∀ n, s n ∈ A) →
      Filter.Tendsto (boxSeriesPartialSum M s) Filter.atTop (𝓝 l) → l ∈ A) :
    A = Set.Icc (-M) M := by
  refine Set.Subset.antisymm hA.1 ?_
  have hM : 1 ≤ M := hA.one_le
  have hpos_mem : ∀ z, 0 < z → z ≤ M → z ∈ A := by
    intro z hz0 hzM
    obtain ⟨x, hxA, hx0, hx1⟩ := hA.2.2.2.2.2.1
    let s : ℕ → ℝ := fun k ↦
      ((Nat.ceil (greedyRem x z k / x ^ (k + 1)) - 1 : ℕ) : ℝ) * x ^ (k + 1)
    have hr_bounds := greedyRem_bounds hx0 hz0
    have hs_diff : ∀ k, s k = greedyRem x z k - greedyRem x z (k + 1) := fun k ↦ by
      have hrk : greedyRem x z (k + 1) = greedyRem x z k - s k := rfl
      linarith
    have hs_mem : ∀ k, s k ∈ A := by
      intro k
      have hs_le : s k ≤ M := by
        rw [hs_diff k]
        linarith [(hr_bounds (k + 1)).1, (hr_bounds k).2.1]
      exact nsmul_mem_of_isClassABoxMCarrier hA
        (pow_succ_mem_of_isClassABoxMCarrier hA hxA hx0 hx1 k) (pow_pos hx0 _).le _ hs_le
    have hsum_eq : ∀ n, ∑ i ∈ Finset.range n, s i = z - greedyRem x z n := by
      intro n
      simpa [hs_diff, greedyRem] using Finset.sum_range_sub' (greedyRem x z) n
    have hpartial_eq : ∀ n, boxSeriesPartialSum M s n = z - greedyRem x z n := fun n ↦ by
      rw [boxSeriesPartialSum_eq_sum_of_mem (s := s) (M := M) (fun k ↦ by
        rw [hsum_eq k]
        exact ⟨by linarith [(hr_bounds k).2.1], by linarith [(hr_bounds k).1]⟩)]
      exact hsum_eq n
    have hr_succ_tendsto : Tendsto (fun n ↦ greedyRem x z (n + 1)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ x ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1).comp (tendsto_add_atTop_nat 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
        (Eventually.of_forall fun n ↦ (hr_bounds (n + 1)).1.le)
        (Eventually.of_forall fun n ↦ ?_)
      rcases (hr_bounds (n + 1)).2.2 with h0 | hle
      · exact absurd h0 (Nat.succ_ne_zero n)
      · exact hle
    have hr_tendsto : Tendsto (greedyRem x z) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hr_succ_tendsto
    have hp_tendsto : Tendsto (boxSeriesPartialSum M s) atTop (𝓝 z) := by
      have hsub : Tendsto (fun n ↦ z - greedyRem x z n) atTop (𝓝 (z - 0)) :=
        tendsto_const_nhds.sub hr_tendsto
      rw [sub_zero] at hsub
      exact hsub.congr (fun n ↦ (hpartial_eq n).symm)
    exact hclosed s z hs_mem hp_tendsto
  intro z hz
  rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
  · simpa using hA.2.2.2.2.2.2.1 (-z) (hpos_mem (-z) (neg_pos.mpr hzneg) (by linarith [hz.1]))
  · exact hA.2.2.2.1
  · exact hpos_mem z hzpos hz.2

/-! ### Concrete Prearithmetic `A_{-M,M}`, Algebraic Properties, and Non-Associativity -/

/-- Weak coprojector clamping `ℝ` onto `Set.Icc (-M) M` for `M ≥ 1`. -/
@[expose] noncomputable def projABoxM (M : ℝ) (hM : 1 ≤ M) : ℝ → Set.Icc (-M) M :=
  Set.projIcc (-M) M (by linarith)

/-- Definitional unfolding of `projABoxM`. -/
theorem projABoxM_def (M : ℝ) (hM : 1 ≤ M) :
    projABoxM M hM = Set.projIcc (-M) M (by linarith) := rfl

/-- Real value of `projABoxM M hM x`. -/
@[simp, norm_cast, grind =]
theorem coe_projABoxM (M : ℝ) (hM : 1 ≤ M) (x : ℝ) :
    ((projABoxM M hM x : Set.Icc (-M) M) : ℝ) = max (-M) (min M x) := rfl

/-- `projABoxM M hM` is continuous. -/
@[continuity, fun_prop]
theorem continuous_projABoxM (M : ℝ) (hM : 1 ≤ M) : Continuous (projABoxM M hM) :=
  continuous_projIcc

/-- `projABoxM M hM` is monotone. -/
theorem monotone_projABoxM (M : ℝ) (hM : 1 ≤ M) : Monotone (projABoxM M hM) :=
  Set.monotone_projIcc (by linarith)

/-- Additive neutral and multiplicative absorbing element `0` in `Set.Icc (-M) M`. -/
@[expose] def zeroABoxM (M : ℝ) (hM : 1 ≤ M) : Set.Icc (-M) M := ⟨0, by linarith, by linarith⟩

/-- Multiplicative neutral element `1` in `Set.Icc (-M) M`. -/
@[expose] def oneABoxM (M : ℝ) (hM : 1 ≤ M) : Set.Icc (-M) M := ⟨1, by linarith, hM⟩

/-- Maximal element `M` in `Set.Icc (-M) M`. -/
@[expose] def topABoxM (M : ℝ) (hM : 1 ≤ M) : Set.Icc (-M) M := ⟨M, by linarith, le_rfl⟩

/-- Minimal element `-M` in `Set.Icc (-M) M`. -/
@[expose] def botABoxM (M : ℝ) (hM : 1 ≤ M) : Set.Icc (-M) M := ⟨-M, le_rfl, by linarith⟩

/-- Additive negation on `Set.Icc (-M) M`. -/
@[expose] def negABoxM (M : ℝ) (a : Set.Icc (-M) M) : Set.Icc (-M) M :=
  ⟨-(a : ℝ), by linarith [a.2.2], by linarith [a.2.1]⟩

/-- Definitional unfolding of `zeroABoxM`. -/
theorem zeroABoxM_def (M : ℝ) (hM : 1 ≤ M) : zeroABoxM M hM = ⟨0, by linarith, by linarith⟩ := rfl
/-- Definitional unfolding of `oneABoxM`. -/
theorem oneABoxM_def (M : ℝ) (hM : 1 ≤ M) : oneABoxM M hM = ⟨1, by linarith, hM⟩ := rfl
/-- Definitional unfolding of `topABoxM`. -/
theorem topABoxM_def (M : ℝ) (hM : 1 ≤ M) : topABoxM M hM = ⟨M, by linarith, le_rfl⟩ := rfl
/-- Definitional unfolding of `botABoxM`. -/
theorem botABoxM_def (M : ℝ) (hM : 1 ≤ M) : botABoxM M hM = ⟨-M, le_rfl, by linarith⟩ := rfl
/-- Definitional unfolding of `negABoxM`. -/
theorem negABoxM_def (M : ℝ) (a : Set.Icc (-M) M) :
    negABoxM M a = ⟨-(a : ℝ), by linarith [a.2.2], by linarith [a.2.1]⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_zeroABoxM (M : ℝ) (hM : 1 ≤ M) : ((zeroABoxM M hM : Set.Icc (-M) M) : ℝ) = 0 := rfl
@[simp, norm_cast, grind =]
theorem coe_oneABoxM (M : ℝ) (hM : 1 ≤ M) : ((oneABoxM M hM : Set.Icc (-M) M) : ℝ) = 1 := rfl
@[simp, norm_cast, grind =]
theorem coe_topABoxM (M : ℝ) (hM : 1 ≤ M) : ((topABoxM M hM : Set.Icc (-M) M) : ℝ) = M := rfl
@[simp, norm_cast, grind =]
theorem coe_botABoxM (M : ℝ) (hM : 1 ≤ M) : ((botABoxM M hM : Set.Icc (-M) M) : ℝ) = -M := rfl
@[simp, norm_cast, grind =]
theorem coe_negABoxM (M : ℝ) (a : Set.Icc (-M) M) :
    ((negABoxM M a : Set.Icc (-M) M) : ℝ) = -(a : ℝ) := rfl

/-- Projection of any `x ≤ -M` is `botABoxM M hM`. -/
theorem projABoxM_of_le {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : x ≤ -M) :
    projABoxM M hM x = botABoxM M hM := Set.projIcc_of_le_left (by linarith) hx

/-- Projection of any `M ≤ x` is `topABoxM M hM`. -/
theorem projABoxM_of_ge {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : M ≤ x) :
    projABoxM M hM x = topABoxM M hM := Set.projIcc_of_right_le (by linarith) hx

/-- Projection of any `x ∈ Set.Icc (-M) M` is `⟨x, hx⟩`. -/
theorem projABoxM_of_mem {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-M) M) :
    projABoxM M hM x = ⟨x, hx⟩ := Set.projIcc_of_mem (by linarith) hx

@[simp]
theorem projABoxM_val {M : ℝ} (hM : 1 ≤ M) (x : Set.Icc (-M) M) :
    projABoxM M hM (x : ℝ) = x := Set.projIcc_val (by linarith) x

/-- Clamped addition `⊞` on `Set.Icc (-M) M`. -/
@[expose] noncomputable def boxAdd (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (-M) M) : Set.Icc (-M) M :=
  projABoxM M hM ((a : ℝ) + b)

/-- Clamped multiplication `⊠` on `Set.Icc (-M) M`. -/
@[expose] noncomputable def boxMul (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (-M) M) : Set.Icc (-M) M :=
  projABoxM M hM ((a : ℝ) * b)

/-- Definitional unfolding of `boxAdd`. -/
theorem boxAdd_def (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    boxAdd M hM a b = projABoxM M hM ((a : ℝ) + b) := rfl
/-- Definitional unfolding of `boxMul`. -/
theorem boxMul_def (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    boxMul M hM a b = projABoxM M hM ((a : ℝ) * b) := rfl

/-- The concrete prearithmetic `A_{-M,M} = ([-M, M], ⊞, ⊠, ≤)` for `M ≥ 1`. -/
@[expose] noncomputable def prearithmeticABoxM (M : ℝ) (hM : 1 ≤ M) :
    Prearithmetic (Set.Icc (-M) M) where
  add := boxAdd M hM
  mul := boxMul M hM
  order := (iccCompleteLinearOrder (by linarith : -M ≤ M)).toPartialOrder

/-- Definitional unfolding of `prearithmeticABoxM`. -/
theorem prearithmeticABoxM_def (M : ℝ) (hM : 1 ≤ M) :
    prearithmeticABoxM M hM =
      ⟨boxAdd M hM, boxMul M hM, (iccCompleteLinearOrder (by linarith : -M ≤ M)).toPartialOrder⟩ :=
  rfl

@[simp, grind =]
theorem prearithmeticABoxM_add (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    (prearithmeticABoxM M hM).add a b = boxAdd M hM a b := rfl
@[simp, grind =]
theorem prearithmeticABoxM_mul (M : ℝ) (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    (prearithmeticABoxM M hM).mul a b = boxMul M hM a b := rfl
/-- Order in `prearithmeticABoxM M hM` is `(iccCompleteLinearOrder ...).toPartialOrder`. -/
@[simp, grind =]
theorem prearithmeticABoxM_order (M : ℝ) (hM : 1 ≤ M) :
    (prearithmeticABoxM M hM).order =
      (iccCompleteLinearOrder (by linarith : -M ≤ M)).toPartialOrder := rfl

/-- Commutativity of `boxAdd`. -/
theorem boxAdd_comm {M : ℝ} (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    boxAdd M hM a b = boxAdd M hM b a := by ext; simp [boxAdd, add_comm]

/-- Right identity law for `boxAdd`. -/
@[simp] theorem boxAdd_zero {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxAdd M hM a (zeroABoxM M hM) = a := by simp [boxAdd]

/-- Left identity law for `boxAdd`. -/
@[simp] theorem zero_boxAdd {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxAdd M hM (zeroABoxM M hM) a = a := by simp [boxAdd]

/-- Right additive inverse law for `boxAdd` and `negABoxM`. -/
@[simp] theorem boxAdd_neg_self {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxAdd M hM a (negABoxM M a) = zeroABoxM M hM := by
  ext; simp [boxAdd, add_neg_cancel, show (-M : ℝ) ≤ 0 by linarith, show (0 : ℝ) ≤ M by linarith]

/-- Left additive inverse law for `boxAdd` and `negABoxM`. -/
@[simp] theorem neg_self_boxAdd {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxAdd M hM (negABoxM M a) a = zeroABoxM M hM := by rw [boxAdd_comm, boxAdd_neg_self]

/-- Commutativity of `boxMul`. -/
theorem boxMul_comm {M : ℝ} (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    boxMul M hM a b = boxMul M hM b a := by ext; simp [boxMul, mul_comm]

/-- Right multiplicative identity law for `boxMul`. -/
@[simp] theorem boxMul_one {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxMul M hM a (oneABoxM M hM) = a := by simp [boxMul]

/-- Left multiplicative identity law for `boxMul`. -/
@[simp] theorem one_boxMul {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxMul M hM (oneABoxM M hM) a = a := by simp [boxMul]

/-- Right multiplicative absorption law for `boxMul`. -/
@[simp] theorem boxMul_zero {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxMul M hM a (zeroABoxM M hM) = zeroABoxM M hM := by
  ext; simp [boxMul, show (-M : ℝ) ≤ 0 by linarith, show (0 : ℝ) ≤ M by linarith]

/-- Left multiplicative absorption law for `boxMul`. -/
@[simp] theorem zero_boxMul {M : ℝ} (hM : 1 ≤ M) (a : Set.Icc (-M) M) :
    boxMul M hM (zeroABoxM M hM) a = zeroABoxM M hM := by rw [boxMul_comm, boxMul_zero]

private lemma projABoxM_neg {M : ℝ} (hM : 1 ≤ M) (x : ℝ) :
    projABoxM M hM (-x) = negABoxM M (projABoxM M hM x) := by
  ext; simp only [coe_projABoxM, coe_negABoxM]
  rcases le_total x (-M) with hx1 | hx1
  · rw [min_eq_right (hx1.trans (by linarith)), max_eq_left hx1,
      min_eq_left (by linarith : M ≤ -x), max_eq_right (by linarith : -M ≤ M)]; ring
  · rcases le_total x M with hx2 | hx2
    · rw [min_eq_right hx2, max_eq_right hx1,
        min_eq_right (by linarith : -x ≤ M), max_eq_right (by linarith : -M ≤ -x)]
    · rw [min_eq_left hx2, max_eq_right (by linarith : -M ≤ M),
        min_eq_right (by linarith : -x ≤ M), max_eq_left (by linarith : -x ≤ -M)]

/-- Negation pulls out of the right factor of `boxMul`. -/
theorem boxMul_neg {M : ℝ} (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    boxMul M hM a (negABoxM M b) = negABoxM M (boxMul M hM a b) := by
  rw [boxMul_def, coe_negABoxM, mul_neg, projABoxM_neg, ← boxMul_def]

/-- Negation pulls out of the left factor of `boxMul`. -/
theorem neg_boxMul {M : ℝ} (hM : 1 ≤ M) (a b : Set.Icc (-M) M) :
    boxMul M hM (negABoxM M a) b = negABoxM M (boxMul M hM a b) := by
  rw [boxMul_comm, boxMul_neg, boxMul_comm]

/-- The partial order of `prearithmeticABoxM M hM` extends to a `CompleteLinearOrder` on
`Set.Icc (-M) M` whose top and bottom elements are `topABoxM M hM` and `botABoxM M hM`. -/
theorem complete_linear_order_abox {M : ℝ} (hM : 1 ≤ M) :
    ∃ L : CompleteLinearOrder (Set.Icc (-M) M),
      L.toPartialOrder = (prearithmeticABoxM M hM).order ∧
      @Top.top _ L.toTop = topABoxM M hM ∧
      @Bot.bot _ L.toBot = botABoxM M hM := by
  let L := iccCompleteLinearOrder (by linarith : -M ≤ M)
  have hlin : L.toLinearOrder = Subtype.instLinearOrder _ :=
    iccCompleteLinearOrder_toLinearOrder (by linarith : -M ≤ M)
  have hle : ∀ x y : Set.Icc (-M) M, L.le x y ↔ (x : ℝ) ≤ y := by
    intro x y; change L.toLinearOrder.le x y ↔ (x : ℝ) ≤ y; rw [hlin]; rfl
  refine ⟨L, rfl, ?_, ?_⟩
  · exact @le_antisymm _ L.toPartialOrder _ _
      ((hle _ _).mpr (@Top.top _ L.toTop).2.2) (@le_top _ L.toLE L.toOrderTop (topABoxM M hM))
  · exact @le_antisymm _ L.toPartialOrder _ _
      (@bot_le _ L.toLE L.toOrderBot (botABoxM M hM)) ((hle _ _).mpr (@Bot.bot _ L.toBot).2.1)

/-- Clamped addition `boxAdd M hM` is non-associative for every `M ≥ 1` (using `-1, M, 1`). -/
theorem not_boxAdd_assoc {M : ℝ} (hM : 1 ≤ M) :
    ¬ ∀ a b c : Set.Icc (-M) M,
      boxAdd M hM (boxAdd M hM a b) c = boxAdd M hM a (boxAdd M hM b c) := by
  intro hassoc
  have hval := congrArg Subtype.val
    (hassoc ⟨-1, by linarith, by linarith⟩ (topABoxM M hM) (oneABoxM M hM))
  simp only [boxAdd, coe_projABoxM, coe_topABoxM, coe_oneABoxM] at hval
  change max (-M) (min M (max (-M) (min M (-1 + M)) + 1)) =
    max (-M) (min M (-1 + max (-M) (min M (M + 1)))) at hval
  rw [min_eq_right (by linarith : -1 + M ≤ M), max_eq_right (by linarith : -M ≤ -1 + M),
    min_eq_right (by linarith : (-1 + M) + 1 ≤ M),
    max_eq_right (by linarith : -M ≤ (-1 + M) + 1),
    min_eq_left (by linarith : M ≤ M + 1), max_eq_right (by linarith : -M ≤ M),
    min_eq_right (by linarith : -1 + M ≤ M), max_eq_right (by linarith : -M ≤ -1 + M)] at hval
  linarith

/-- Explicit non-associativity counterexample `-2 ⊞ (M ⊞ 1) ≠ (-2 ⊞ M) ⊞ 1` for `M ≥ 2`. -/
theorem boxAdd_neg_two_counterexample {M : ℝ} (hM : 2 ≤ M) :
    boxAdd M (by linarith)
        (boxAdd M (by linarith) ⟨-2, by linarith, by linarith⟩ (topABoxM M (by linarith)))
        (oneABoxM M (by linarith)) ≠
      boxAdd M (by linarith) ⟨-2, by linarith, by linarith⟩
        (boxAdd M (by linarith) (topABoxM M (by linarith)) (oneABoxM M (by linarith))) := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [boxAdd, coe_projABoxM, coe_topABoxM, coe_oneABoxM] at hval
  change max (-M) (min M (max (-M) (min M (-2 + M)) + 1)) =
    max (-M) (min M (-2 + max (-M) (min M (M + 1)))) at hval
  rw [min_eq_right (by linarith : -2 + M ≤ M), max_eq_right (by linarith : -M ≤ -2 + M),
    min_eq_right (by linarith : (-2 + M) + 1 ≤ M),
    max_eq_right (by linarith : -M ≤ (-2 + M) + 1),
    min_eq_left (by linarith : M ≤ M + 1), max_eq_right (by linarith : -M ≤ M),
    min_eq_right (by linarith : -2 + M ≤ M), max_eq_right (by linarith : -M ≤ -2 + M)] at hval
  linarith

/-- No `Semiring` structure on `Set.Icc (-M) M` can have `add = boxAdd M hM` and
`mul = boxMul M hM`, for any `M ≥ 1`. -/
theorem not_exists_semiring_abox {M : ℝ} (hM : 1 ≤ M) :
    ¬ ∃ S : Semiring (Set.Icc (-M) M), S.add = boxAdd M hM ∧ S.mul = boxMul M hM := by
  rintro ⟨S, hadd, _⟩
  apply not_boxAdd_assoc hM
  intro a b c
  have hassoc := @S.add_assoc a b c
  change S.add (S.add a b) c = S.add a (S.add b c) at hassoc
  rwa [hadd] at hassoc

/-- Heap-paradox resolution at the top element: `M ⊞ 1 = M`. -/
theorem boxAdd_top_one {M : ℝ} (hM : 1 ≤ M) :
    boxAdd M hM (topABoxM M hM) (oneABoxM M hM) = topABoxM M hM := by
  ext; simp [boxAdd, max_eq_right (by linarith : -M ≤ M)]

/-- Heap-paradox resolution for any nonnegative summand: `M ⊞ a = M` whenever `0 ≤ (a : ℝ)`. -/
theorem boxAdd_top_of_nonneg {M : ℝ} (hM : 1 ≤ M) {a : Set.Icc (-M) M} (ha : 0 ≤ (a : ℝ)) :
    boxAdd M hM (topABoxM M hM) a = topABoxM M hM := by
  ext
  simp [boxAdd, min_eq_left (by linarith : M ≤ M + (a : ℝ)), max_eq_right (by linarith : -M ≤ M)]

/-- `prearithmeticABoxM M hM` is weakly projective with respect to `realPrearithmetic` along
projector `Subtype.val` and coprojector `projABoxM M hM`. -/
theorem weaklyProjective_abox {M : ℝ} (hM : 1 ≤ M) :
    WeaklyProjective (prearithmeticABoxM M hM) realPrearithmetic Subtype.val (projABoxM M hM) := by
  rw [weaklyProjective_iff]
  intro a b
  rw [prearithmeticABoxM_add, prearithmeticABoxM_mul, realPrearithmetic_add, realPrearithmetic_mul]
  exact ⟨rfl, rfl⟩

/-- Weak projection of real addition along `projABoxM M hM`. -/
theorem weakProjAdd_abox (M : ℝ) (hM : 1 ≤ M) (a b : ℝ) :
    weakProjAdd realPrearithmetic (projABoxM M hM) a b = projABoxM M hM (a + b) := by
  rw [weakProjAdd_apply, realPrearithmetic_add]

/-- Weak projection of real multiplication along `projABoxM M hM`. -/
theorem weakProjMul_abox (M : ℝ) (hM : 1 ≤ M) (a b : ℝ) :
    weakProjMul realPrearithmetic (projABoxM M hM) a b = projABoxM M hM (a * b) := by
  rw [weakProjMul_apply, realPrearithmetic_mul]

/-! ### Convergence Characterization for Weak Projections -/

private lemma tendsto_projABoxM_top_of_le_liminf {M : ℝ} (hM : 1 ≤ M) {y : ℕ → ℝ}
    (hy : (M : EReal) ≤ liminf (fun n ↦ (y n : EReal)) atTop) :
    Tendsto (fun n ↦ projABoxM M hM (y n)) atTop (𝓝 (topABoxM M hM)) := by
  rw [tendsto_subtype_rng]
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : (b : EReal) < liminf (fun n ↦ (y n : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe hb) hy
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    have hyn : b < y n := EReal.coe_lt_coe_iff.mp hn
    simp only [coe_projABoxM, coe_topABoxM] at hb ⊢
    exact lt_of_lt_of_le (lt_min hb hyn) (le_max_right _ _)
  · filter_upwards with n
    simp only [coe_projABoxM, coe_topABoxM] at hb ⊢
    exact (max_le (by linarith) (min_le_left _ _)).trans_lt hb

private lemma tendsto_projABoxM_bot_of_limsup_le {M : ℝ} (hM : 1 ≤ M) {y : ℕ → ℝ}
    (hy : limsup (fun n ↦ (y n : EReal)) atTop ≤ ((-M : ℝ) : EReal)) :
    Tendsto (fun n ↦ projABoxM M hM (y n)) atTop (𝓝 (botABoxM M hM)) := by
  rw [tendsto_subtype_rng]
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards with n
    simp only [coe_projABoxM, coe_botABoxM] at hb ⊢
    exact hb.trans_le (le_max_left _ _)
  · have hlt : limsup (fun n ↦ (y n : EReal)) atTop < (b : EReal) :=
      lt_of_le_of_lt hy (EReal.coe_lt_coe hb)
    filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
    have hyn : y n < b := EReal.coe_lt_coe_iff.mp hn
    simp only [coe_projABoxM, coe_botABoxM] at hb ⊢
    exact max_lt hb ((min_le_right _ _).trans_lt hyn)

private lemma le_liminf_of_tendsto_projABoxM_top {M : ℝ} (hM : 1 ≤ M) {y : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ projABoxM M hM (y n)) atTop (𝓝 (topABoxM M hM))) :
    (M : EReal) ≤ liminf (fun n ↦ (y n : EReal)) atTop := by
  rw [tendsto_subtype_rng, coe_topABoxM] at hlim
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  cases b using EReal.rec with
  | bot => exact bot_le (α := EReal)
  | top => exact False.elim (not_lt_of_ge le_top hb)
  | coe r =>
    have hrM : r < M := EReal.coe_lt_coe_iff.mp hb
    let r' : ℝ := max r (-M)
    have hr'M : r' < M := max_lt hrM (by linarith)
    have hev : ∀ᶠ n in atTop, r' < ((projABoxM M hM (y n) : Set.Icc (-M) M) : ℝ) :=
      (tendsto_order.1 hlim).1 r' hr'M
    have hev' : ∀ᶠ n in atTop, (r : EReal) ≤ (y n : EReal) := by
      filter_upwards [hev] with n hn
      rw [coe_projABoxM] at hn
      have hneg : -M ≤ r' := le_max_right _ _
      have hmin_gt : r' < min M (y n) := by
        rcases lt_or_ge (min M (y n)) (-M) with hlt | hle
        · rw [max_eq_left hlt.le] at hn; linarith
        · rwa [max_eq_right hle] at hn
      exact EReal.coe_le_coe ((le_max_left _ _).trans (hmin_gt.le.trans (min_le_right _ _)))
    exact le_liminf_of_le (hf := by isBoundedDefault) hev'

private lemma limsup_le_of_tendsto_projABoxM_bot {M : ℝ} (hM : 1 ≤ M) {y : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ projABoxM M hM (y n)) atTop (𝓝 (botABoxM M hM))) :
    limsup (fun n ↦ (y n : EReal)) atTop ≤ ((-M : ℝ) : EReal) := by
  rw [tendsto_subtype_rng, coe_botABoxM] at hlim
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  cases b using EReal.rec with
  | top => exact le_top (α := EReal)
  | bot => exact False.elim (not_lt_of_ge bot_le hb)
  | coe r =>
    have hMr : -M < r := EReal.coe_lt_coe_iff.mp hb
    let r' : ℝ := min r M
    have hMr' : -M < r' := lt_min hMr (by linarith)
    have hev : ∀ᶠ n in atTop, ((projABoxM M hM (y n) : Set.Icc (-M) M) : ℝ) < r' :=
      (tendsto_order.1 hlim).2 r' hMr'
    have hev' : ∀ᶠ n in atTop, (y n : EReal) ≤ (r : EReal) := by
      filter_upwards [hev] with n hn
      rw [coe_projABoxM] at hn
      have hr'M : r' ≤ M := min_le_right _ _
      have hmin_lt : min M (y n) < r' := (le_max_right _ _).trans_lt hn
      have hyn_lt : y n < r' := by
        rcases lt_or_ge (y n) M with hlt | hle
        · rwa [min_eq_right hlt.le] at hmin_lt
        · rw [min_eq_left hle] at hmin_lt; linarith
      exact EReal.coe_le_coe (hyn_lt.le.trans (min_le_left _ _))
    exact limsup_le_of_le (hf := by isBoundedDefault) hev'

/-- Convergence of the weak projection `(fun n ↦ projABoxM M hM (y n))` in `Set.Icc (-M) M`
holds if and only if either `M ≤ liminf (y · : EReal)`, `y` converges to some `c ∈ (-M, M)`,
or `limsup (y · : EReal) ≤ -M`. -/
theorem tendsto_projABoxM_iff {M : ℝ} (hM : 1 ≤ M) (y : ℕ → ℝ) :
    (∃ l : Set.Icc (-M) M,
      Filter.Tendsto (fun n ↦ projABoxM M hM (y n)) Filter.atTop (𝓝 l)) ↔
      ((M : EReal) ≤ Filter.liminf (fun n ↦ (y n : EReal)) Filter.atTop) ∨
        (∃ c ∈ Set.Ioo (-M) M, Filter.Tendsto y Filter.atTop (𝓝 c)) ∨
        (Filter.limsup (fun n ↦ (y n : EReal)) Filter.atTop ≤ ((-M : ℝ) : EReal)) := by
  constructor
  · rintro ⟨l, hl⟩
    rcases lt_or_eq_of_le l.2.1 with hbot | hbot_eq
    · rcases lt_or_eq_of_le l.2.2 with htop | htop_eq
      · refine Or.inr (Or.inl ⟨(l : ℝ), ⟨hbot, htop⟩, ?_⟩)
        rw [tendsto_subtype_rng] at hl
        have hmem : ∀ᶠ n in atTop,
            ((projABoxM M hM (y n) : Set.Icc (-M) M) : ℝ) ∈ Set.Ioo (-M) M :=
          hl.eventually (isOpen_Ioo.mem_nhds ⟨hbot, htop⟩)
        refine hl.congr' (hmem.mono fun n hn ↦ ?_)
        rw [coe_projABoxM] at hn ⊢
        have hmax : max (-M) (min M (y n)) = min M (y n) := by
          rcases lt_or_ge (min M (y n)) (-M) with hlt | hle
          · exfalso
            have h1 := hn.1
            rw [max_eq_left hlt.le] at h1
            exact lt_irrefl _ h1
          · exact max_eq_right hle
        rw [hmax] at hn
        have hy_lt : y n < M := by
          rcases lt_or_ge (y n) M with hlt | hle
          · exact hlt
          · exfalso
            have h2 := hn.2
            rw [min_eq_left hle] at h2
            exact lt_irrefl _ h2
        rw [hmax, min_eq_right hy_lt.le]
      · have hl_eq : l = topABoxM M hM := Subtype.ext htop_eq
        refine Or.inl (le_liminf_of_tendsto_projABoxM_top hM ?_)
        rwa [← hl_eq]
    · have hl_eq : l = botABoxM M hM := Subtype.ext hbot_eq.symm
      refine Or.inr (Or.inr (limsup_le_of_tendsto_projABoxM_bot hM ?_))
      rwa [← hl_eq]
  · rintro (hinf | ⟨c, _, hlim⟩ | hsup)
    · exact ⟨topABoxM M hM, tendsto_projABoxM_top_of_le_liminf hM hinf⟩
    · exact ⟨projABoxM M hM c, (continuous_projABoxM M hM).continuousAt.tendsto.comp hlim⟩
    · exact ⟨botABoxM M hM, tendsto_projABoxM_bot_of_limsup_le hM hsup⟩

/-- Characterization of convergence for weak projections of `0`-indexed partial sums
`∑ n ∈ Finset.range k, x n`. -/
theorem tendsto_projABoxM_partialSum_iff {M : ℝ} (hM : 1 ≤ M) (x : ℕ → ℝ) :
    (∃ l : Set.Icc (-M) M,
      Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, x n)) Filter.atTop (𝓝 l)) ↔
      ((M : EReal) ≤
        Filter.liminf (fun k ↦ ((∑ n ∈ Finset.range k, x n : ℝ) : EReal)) Filter.atTop) ∨
        (∃ c ∈ Set.Ioo (-M) M,
          Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.range k, x n) Filter.atTop (𝓝 c)) ∨
        (Filter.limsup (fun k ↦ ((∑ n ∈ Finset.range k, x n : ℝ) : EReal)) Filter.atTop ≤
          ((-M : ℝ) : EReal)) :=
  tendsto_projABoxM_iff hM (fun k ↦ ∑ n ∈ Finset.range k, x n)

/-- Characterization of convergence for weak projections of `1`-indexed partial sums
`∑ n ∈ Finset.Icc 1 k, x n`. -/
theorem tendsto_projABoxM_partialSum_Icc_iff {M : ℝ} (hM : 1 ≤ M) (x : ℕ → ℝ) :
    (∃ l : Set.Icc (-M) M,
      Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.Icc 1 k, x n)) Filter.atTop (𝓝 l)) ↔
      ((M : EReal) ≤
        Filter.liminf (fun k ↦ ((∑ n ∈ Finset.Icc 1 k, x n : ℝ) : EReal)) Filter.atTop) ∨
        (∃ c ∈ Set.Ioo (-M) M,
          Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 k, x n) Filter.atTop (𝓝 c)) ∨
        (Filter.limsup (fun k ↦ ((∑ n ∈ Finset.Icc 1 k, x n : ℝ) : EReal)) Filter.atTop ≤
          ((-M : ℝ) : EReal)) :=
  tendsto_projABoxM_iff hM (fun k ↦ ∑ n ∈ Finset.Icc 1 k, x n)

/-! ### Extended-Real Limits, Series Convergence, and Absolute Convergence -/

/-- Continuous extension of `projABoxM M hM` to `EReal`, sending `⊤` to `topABoxM M hM` and
`⊥` to `botABoxM M hM`. -/
@[expose] noncomputable def projERealABoxM (M : ℝ) (hM : 1 ≤ M) : EReal → Set.Icc (-M) M :=
  EReal.rec (botABoxM M hM) (projABoxM M hM) (topABoxM M hM)

/-- Definitional unfolding of `projERealABoxM`. -/
theorem projERealABoxM_def (M : ℝ) (hM : 1 ≤ M) :
    projERealABoxM M hM = EReal.rec (botABoxM M hM) (projABoxM M hM) (topABoxM M hM) :=
  rfl

@[simp, grind =]
theorem projERealABoxM_coe (M : ℝ) (hM : 1 ≤ M) (x : ℝ) :
    projERealABoxM M hM (x : EReal) = projABoxM M hM x := rfl

@[simp, grind =]
theorem projERealABoxM_top (M : ℝ) (hM : 1 ≤ M) :
    projERealABoxM M hM ⊤ = topABoxM M hM := rfl

@[simp, grind =]
theorem projERealABoxM_bot (M : ℝ) (hM : 1 ≤ M) :
    projERealABoxM M hM ⊥ = botABoxM M hM := rfl

/-- Continuity of `projERealABoxM M hM` on `EReal`. -/
@[continuity, fun_prop]
theorem continuous_projERealABoxM (M : ℝ) (hM : 1 ≤ M) : Continuous (projERealABoxM M hM) := by
  refine continuous_iff_continuousAt.mpr fun L ↦ ?_
  cases L using EReal.rec with
  | bot =>
    rw [ContinuousAt, projERealABoxM_bot, tendsto_subtype_rng, coe_botABoxM]
    refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      cases x using EReal.rec with
      | bot => simpa using hb
      | top => simp only [projERealABoxM_top, coe_topABoxM]; linarith
      | coe r =>
        simp only [projERealABoxM_coe, coe_projABoxM]
        exact hb.trans_le (le_max_left _ _)
    · filter_upwards [eventually_lt_nhds (EReal.bot_lt_coe b)] with x hx
      cases x using EReal.rec with
      | bot => simpa using hb
      | top => exact False.elim (not_lt_of_ge le_top hx)
      | coe r =>
        simp only [projERealABoxM_coe, coe_projABoxM]
        exact max_lt hb ((min_le_right _ _).trans_lt (EReal.coe_lt_coe_iff.mp hx))
  | top =>
    rw [ContinuousAt, projERealABoxM_top, tendsto_subtype_rng, coe_topABoxM]
    refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [eventually_gt_nhds (EReal.coe_lt_top b)] with x hx
      cases x using EReal.rec with
      | bot => exact False.elim (not_lt_of_ge bot_le hx)
      | top => simpa using hb
      | coe r =>
        simp only [projERealABoxM_coe, coe_projABoxM]
        exact lt_of_lt_of_le (lt_min hb (EReal.coe_lt_coe_iff.mp hx)) (le_max_right _ _)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      cases x using EReal.rec with
      | bot => simp only [projERealABoxM_bot, coe_botABoxM]; linarith
      | top => simpa using hb
      | coe r =>
        simp only [projERealABoxM_coe, coe_projABoxM]
        exact (max_le (by linarith) (min_le_left _ _)).trans_lt hb
  | coe c =>
    rw [ContinuousAt, projERealABoxM_coe, EReal.nhds_coe, tendsto_map'_iff]
    exact ((continuous_projABoxM M hM).continuousAt (x := c)).tendsto.congr fun _ ↦ rfl

/-- If `(y n : EReal)` converges in `EReal` to `L`, then `projABoxM M hM (y n)` converges to
`projERealABoxM M hM L`. -/
theorem tendsto_projABoxM_of_tendsto_ereal {M : ℝ} (hM : 1 ≤ M) {y : ℕ → ℝ} {L : EReal}
    (hy : Filter.Tendsto (fun n ↦ (y n : EReal)) Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun n ↦ projABoxM M hM (y n)) Filter.atTop (𝓝 (projERealABoxM M hM L)) :=
  ((continuous_projERealABoxM M hM).continuousAt.tendsto.comp hy).congr fun _ ↦ rfl

/-- If the partial sums `∑ n ∈ Finset.range k, a n` converge in `EReal` to `L`, then their
weak projections converge to `projERealABoxM M hM L`. -/
theorem tendsto_projABoxM_sum_of_tendsto_ereal {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ} {L : EReal}
    (ha : Filter.Tendsto (fun k ↦ ((∑ n ∈ Finset.range k, a n : ℝ) : EReal))
      Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, a n))
      Filter.atTop (𝓝 (projERealABoxM M hM L)) :=
  tendsto_projABoxM_of_tendsto_ereal hM ha

/-- `1`-indexed version of `tendsto_projABoxM_sum_of_tendsto_ereal`. -/
theorem tendsto_projABoxM_sum_Icc_of_tendsto_ereal {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ} {L : EReal}
    (ha : Filter.Tendsto (fun k ↦ ((∑ n ∈ Finset.Icc 1 k, a n : ℝ) : EReal))
      Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.Icc 1 k, a n))
      Filter.atTop (𝓝 (projERealABoxM M hM L)) :=
  tendsto_projABoxM_of_tendsto_ereal hM ha

/-- If a real series converges to `c : ℝ`, its weak projection converges to `projABoxM M hM c`. -/
theorem tendsto_projABoxM_sum_of_tendsto_nhds {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ} {c : ℝ}
    (ha : Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.range k, a n) Filter.atTop (𝓝 c)) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, a n))
      Filter.atTop (𝓝 (projABoxM M hM c)) :=
  (continuous_projABoxM M hM).continuousAt.tendsto.comp ha

/-- `1`-indexed version of `tendsto_projABoxM_sum_of_tendsto_nhds`. -/
theorem tendsto_projABoxM_sum_Icc_of_tendsto_nhds {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ} {c : ℝ}
    (ha : Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n) Filter.atTop (𝓝 c)) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.Icc 1 k, a n))
      Filter.atTop (𝓝 (projABoxM M hM c)) :=
  (continuous_projABoxM M hM).continuousAt.tendsto.comp ha

/-- If a real series diverges to `+∞`, its weak projection converges to `topABoxM M hM`. -/
theorem tendsto_projABoxM_sum_of_tendsto_atTop {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ}
    (ha : Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.range k, a n) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, a n))
      Filter.atTop (𝓝 (topABoxM M hM)) := by
  simpa using tendsto_projABoxM_sum_of_tendsto_ereal hM (EReal.tendsto_coe_nhds_top_iff.mpr ha)

/-- `1`-indexed version of `tendsto_projABoxM_sum_of_tendsto_atTop`. -/
theorem tendsto_projABoxM_sum_Icc_of_tendsto_atTop {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ}
    (ha : Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.Icc 1 k, a n))
      Filter.atTop (𝓝 (topABoxM M hM)) := by
  simpa using tendsto_projABoxM_sum_Icc_of_tendsto_ereal hM
    (EReal.tendsto_coe_nhds_top_iff.mpr ha)

/-- If a real series diverges to `-∞`, its weak projection converges to `botABoxM M hM`. -/
theorem tendsto_projABoxM_sum_of_tendsto_atBot {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ}
    (ha : Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.range k, a n) Filter.atTop Filter.atBot) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, a n))
      Filter.atTop (𝓝 (botABoxM M hM)) := by
  simpa using tendsto_projABoxM_sum_of_tendsto_ereal hM (EReal.tendsto_coe_nhds_bot_iff.mpr ha)

/-- `1`-indexed version of `tendsto_projABoxM_sum_of_tendsto_atBot`. -/
theorem tendsto_projABoxM_sum_Icc_of_tendsto_atBot {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ}
    (ha : Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 k, a n) Filter.atTop Filter.atBot) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.Icc 1 k, a n))
      Filter.atTop (𝓝 (botABoxM M hM)) := by
  simpa using tendsto_projABoxM_sum_Icc_of_tendsto_ereal hM
    (EReal.tendsto_coe_nhds_bot_iff.mpr ha)

/-- Exact limit of the weak projection of `∑ n, |a n|` when `Summable (fun n ↦ |a n|)`. -/
theorem tendsto_projABoxM_abs_sum_of_summable {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, |a n|))
      Filter.atTop (𝓝 (projABoxM M hM (∑' n, |a n|))) :=
  tendsto_projABoxM_sum_of_tendsto_nhds hM ha.tendsto_sum_tsum_nat

/-- Exact limit of the weak projection of `∑ n, |a n|` when `¬ Summable (fun n ↦ |a n|)`. -/
theorem tendsto_projABoxM_abs_sum_of_not_summable {M : ℝ} (hM : 1 ≤ M) {a : ℕ → ℝ}
    (ha : ¬ Summable (fun n ↦ |a n|)) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, |a n|))
      Filter.atTop (𝓝 (topABoxM M hM)) := by
  apply tendsto_projABoxM_sum_of_tendsto_atTop hM
  have hmono : Monotone (fun k ↦ ∑ n ∈ Finset.range k, |a n|) := fun _ _ hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun _ _ _ ↦ abs_nonneg _)
  have hunbdd : ¬ BddAbove (Set.range (fun k ↦ ∑ n ∈ Finset.range k, |a n|)) := by
    rintro ⟨C, hC⟩
    exact ha (summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (fun k ↦ hC ⟨k, rfl⟩))
  refine tendsto_atTop.mpr fun b ↦ ?_
  have hex : ∃ k, b < ∑ n ∈ Finset.range k, |a n| := by
    by_contra! hle
    exact hunbdd ⟨b, Set.forall_mem_range.mpr hle⟩
  obtain ⟨k₀, hk₀⟩ := hex
  exact eventually_atTop.mpr ⟨k₀, fun k hk ↦ hk₀.le.trans (hmono hk)⟩

/-- For every sequence `a : ℕ → ℝ` and `M ≥ 1`, the weak projection of the partial sums of
`|a n|` converges in `Set.Icc (-M) M`. -/
theorem exists_tendsto_projABoxM_abs_sum :
    ∀ {M : ℝ} (hM : 1 ≤ M) (a : ℕ → ℝ),
      ∃ l : Set.Icc (-M) M,
        Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, |a n|))
          Filter.atTop (𝓝 l) := by
  intro M hM a
  by_cases ha : Summable (fun n ↦ |a n|)
  · exact ⟨projABoxM M hM (∑' n, |a n|), tendsto_projABoxM_abs_sum_of_summable hM ha⟩
  · exact ⟨topABoxM M hM, tendsto_projABoxM_abs_sum_of_not_summable hM ha⟩

/-- `1`-indexed version of `exists_tendsto_projABoxM_abs_sum`. -/
theorem exists_tendsto_projABoxM_abs_sum_Icc {M : ℝ} (hM : 1 ≤ M) (a : ℕ → ℝ) :
    ∃ l : Set.Icc (-M) M,
      Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.Icc 1 k, |a n|))
        Filter.atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := exists_tendsto_projABoxM_abs_sum hM (fun n ↦ a (n + 1))
  refine ⟨l, hl.congr fun k ↦ ?_⟩
  congr 1
  have hmap : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hn1, hnk⟩ ↦ ⟨n - 1, by omega, by omega⟩,
      fun ⟨m, hm, hm_eq⟩ ↦ by subst hm_eq; omega⟩
  rw [hmap, Finset.sum_map]
  rfl

/-! ### Failure of Tail Splitting -/

private lemma projABoxM_top_ne_boxAdd_neg_one {M : ℝ} (hM : 1 ≤ M) :
    projABoxM M hM M ≠ boxAdd M hM (projABoxM M hM (-1)) (projABoxM M hM (M + 1)) := by
  intro heq
  have hval := congrArg Subtype.val heq
  simp only [boxAdd, coe_projABoxM] at hval
  rw [min_eq_right le_rfl, max_eq_right (by linarith : -M ≤ M),
    min_eq_right (by linarith : (-1 : ℝ) ≤ M), max_eq_right (by linarith : -M ≤ (-1 : ℝ)),
    min_eq_left (by linarith : M ≤ M + 1), max_eq_right (by linarith : -M ≤ M),
    min_eq_right (by linarith : (-1 : ℝ) + M ≤ M),
    max_eq_right (by linarith : -M ≤ (-1 : ℝ) + M)] at hval
  linarith

/-- Because `⊞` is non-associative, the weak projection of a convergent real series need not
equal the `⊞`-sum of the weak projections of its head and tail. -/
theorem exists_series_projABoxM_tail_ne :
    ∀ {M : ℝ} (hM : 1 ≤ M),
      ∃ a : ℕ → ℝ, Summable a ∧
        projABoxM M hM (∑' n, a n) ≠
          boxAdd M hM (projABoxM M hM (a 0)) (projABoxM M hM (∑' n, a (n + 1))) := by
  intro M hM
  let a : ℕ → ℝ
    | 0 => -1
    | 1 => M + 1
    | _ + 2 => 0
  have ha_hasSum : HasSum a M := by
    have h : HasSum a (∑ b ∈ ({0, 1} : Finset ℕ), a b) :=
      hasSum_sum_of_ne_finset_zero (by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        rcases b with _ | _ | n
        · exact False.elim (hb.1 rfl)
        · exact False.elim (hb.2 rfl)
        · rfl)
    simpa [a] using h
  have htail_hasSum : HasSum (fun n ↦ a (n + 1)) (M + 1) := by
    have h : HasSum (fun n ↦ a (n + 1)) (∑ n ∈ ({0} : Finset ℕ), a (n + 1)) :=
      hasSum_sum_of_ne_finset_zero (by
        intro n hn
        simp only [Finset.mem_singleton] at hn
        rcases n with _ | n
        · exact False.elim (hn rfl)
        · rfl)
    simpa [a] using h
  refine ⟨a, ha_hasSum.summable, ?_⟩
  rw [ha_hasSum.tsum_eq, htail_hasSum.tsum_eq]
  exact projABoxM_top_ne_boxAdd_neg_one hM

/-- `1`-indexed tail-splitting counterexample at arbitrary cutoff `k ≥ 1`. -/
theorem exists_series_projABoxM_split_ne {M : ℝ} (hM : 1 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ∃ a : ℕ → ℝ, Summable (fun n ↦ a (n + 1)) ∧
      projABoxM M hM (∑' n : ℕ, a (n + 1)) ≠
        boxAdd M hM (projABoxM M hM (∑ n ∈ Finset.Icc 1 k, a n))
          (projABoxM M hM (∑' n : ℕ, a (n + k + 1))) := by
  let a : ℕ → ℝ := fun n ↦ if n = 1 then -1 else if n = k + 1 then M + 1 else 0
  have ha_hasSum : HasSum (fun n ↦ a (n + 1)) M := by
    have h : HasSum (fun n ↦ a (n + 1)) (∑ n ∈ ({0, k} : Finset ℕ), a (n + 1)) :=
      hasSum_sum_of_ne_finset_zero (by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        dsimp only [a]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have hk0 : (0 : ℕ) ≠ k := by omega
    have hsum : ∑ n ∈ ({0, k} : Finset ℕ), a (n + 1) = M := by
      rw [Finset.sum_pair hk0]
      dsimp only [a]
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
      ring
    rwa [hsum] at h
  have hhead_sum : ∑ n ∈ Finset.Icc 1 k, a n = -1 := by
    rw [Finset.sum_eq_single 1]
    · simp [a]
    · intro n hn hn1
      have := (Finset.mem_Icc.mp hn).2
      dsimp only [a]
      rw [ite_eq_right hn1, ite_eq_right (by omega)]
    · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))
  have htail_hasSum : HasSum (fun n ↦ a (n + k + 1)) (M + 1) := by
    have h : HasSum (fun n ↦ a (n + k + 1)) (∑ n ∈ ({0} : Finset ℕ), a (n + k + 1)) :=
      hasSum_sum_of_ne_finset_zero (by
        intro n hn
        simp only [Finset.mem_singleton] at hn
        dsimp only [a]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have h0 : ∑ n ∈ ({0} : Finset ℕ), a (n + k + 1) = M + 1 := by
      simp only [Finset.sum_singleton]
      dsimp only [a]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rwa [h0] at h
  refine ⟨a, ha_hasSum.summable, ?_⟩
  rw [ha_hasSum.tsum_eq, hhead_sum, htail_hasSum.tsum_eq]
  exact projABoxM_top_ne_boxAdd_neg_one hM

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- The oscillating sequence `y n = M + (-1) ^ n` fails to have a convergent weak projection
in `Set.Icc (-M) M`. -/
theorem not_exists_tendsto_projABoxM_osc {M : ℝ} (hM : 1 ≤ M) :
    ¬ ∃ l : Set.Icc (-M) M,
      Filter.Tendsto (fun n ↦ projABoxM M hM (M + (-1 : ℝ) ^ n)) Filter.atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  rw [tendsto_subtype_rng] at hl
  have heven : Tendsto (fun k ↦ ((projABoxM M hM (M + (-1 : ℝ) ^ (2 * k)) :
      Set.Icc (-M) M) : ℝ)) atTop (𝓝 (l : ℝ)) :=
    hl.comp (tendsto_atTop_mono (fun k ↦ show k ≤ 2 * k by omega) tendsto_id)
  have hodd : Tendsto (fun k ↦ ((projABoxM M hM (M + (-1 : ℝ) ^ (2 * k + 1)) :
      Set.Icc (-M) M) : ℝ)) atTop (𝓝 (l : ℝ)) :=
    hl.comp (tendsto_atTop_mono (fun k ↦ show k ≤ 2 * k + 1 by omega) tendsto_id)
  have heven_eq : ∀ k, ((projABoxM M hM (M + (-1 : ℝ) ^ (2 * k)) : Set.Icc (-M) M) : ℝ) = M := by
    intro k
    rw [coe_projABoxM, Even.neg_one_pow (even_two_mul k),
      min_eq_left (by linarith : M ≤ M + 1), max_eq_right (by linarith)]
  have hodd_eq :
      ∀ k, ((projABoxM M hM (M + (-1 : ℝ) ^ (2 * k + 1)) : Set.Icc (-M) M) : ℝ) = M - 1 := by
    intro k
    rw [coe_projABoxM, Odd.neg_one_pow (odd_two_mul_add_one k),
      min_eq_right (by linarith : M + -1 ≤ M), max_eq_right (by linarith : -M ≤ M + -1)]
    ring
  simp_rw [heven_eq] at heven
  simp_rw [hodd_eq] at hodd
  have hM1 : (l : ℝ) = M := tendsto_nhds_unique heven tendsto_const_nhds
  have hM2 : (l : ℝ) = M - 1 := tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

/-- The oscillating sequence `y n = M + (-1) ^ n` explicitly violates all three branches of the
extended-real convergence characterization. -/
theorem osc_fails_prop1_cases {M : ℝ} (hM : 1 ≤ M) :
    ¬ ((M : EReal) ≤
        Filter.liminf (fun n ↦ ((M + (-1 : ℝ) ^ n : ℝ) : EReal)) Filter.atTop) ∧
      ¬ (∃ c ∈ Set.Ioo (-M) M,
        Filter.Tendsto (fun n ↦ M + (-1 : ℝ) ^ n) Filter.atTop (𝓝 c)) ∧
      ¬ (Filter.limsup (fun n ↦ ((M + (-1 : ℝ) ^ n : ℝ) : EReal)) Filter.atTop ≤
        ((-M : ℝ) : EReal)) := by
  have hnot := (tendsto_projABoxM_iff hM (fun n ↦ M + (-1 : ℝ) ^ n)).not.mp
    (not_exists_tendsto_projABoxM_osc hM)
  rw [not_or, not_or] at hnot
  exact hnot

/-- The constant-`1` series diverges to `+∞`, so its weak projection converges to
`topABoxM M hM`. -/
theorem tendsto_projABoxM_sum_ones {M : ℝ} (hM : 1 ≤ M) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ _ ∈ Finset.range k, (1 : ℝ)))
      Filter.atTop (𝓝 (topABoxM M hM)) := by
  apply tendsto_projABoxM_sum_of_tendsto_atTop hM
  simpa using tendsto_natCast_atTop_atTop

/-- The constant-`-1` series diverges to `-∞`, so its weak projection converges to
`botABoxM M hM`. -/
theorem tendsto_projABoxM_sum_neg_ones {M : ℝ} (hM : 1 ≤ M) :
    Filter.Tendsto (fun k ↦ projABoxM M hM (∑ _ ∈ Finset.range k, (-1 : ℝ)))
      Filter.atTop (𝓝 (botABoxM M hM)) := by
  apply tendsto_projABoxM_sum_of_tendsto_atBot hM
  simpa using tendsto_natCast_atTop_atTop (R := ℝ)

/-- The alternating series `∑ n, (-1) ^ n / (n + 2)` converges to a limit `l ∈ (-M, M)`,
so its weak projection converges to `⟨l, ...⟩` inside the interior `Set.Ioo (-M) M`. -/
theorem exists_tendsto_projABoxM_alt_series {M : ℝ} (hM : 1 ≤ M) :
    ∃ l : Set.Icc (-M) M, (l : ℝ) ∈ Set.Ioo (-M) M ∧
      Filter.Tendsto (fun k ↦ projABoxM M hM (∑ n ∈ Finset.range k, (-1 : ℝ) ^ n / ((n : ℝ) + 2)))
        Filter.atTop (𝓝 l) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hf_anti : Antitone f := fun m n hmn ↦ by dsimp [f]; gcongr
  have hf_zero : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨c, hc⟩ := hf_anti.tendsto_alternating_series_of_tendsto_zero hf_zero
  have hc_eq : Tendsto (fun k ↦ ∑ n ∈ Finset.range k, (-1 : ℝ) ^ n / ((n : ℝ) + 2))
      atTop (𝓝 c) :=
    hc.congr fun k ↦ Finset.sum_congr rfl fun i _ ↦ by simp [f, div_eq_mul_inv]
  have hsum2 : ∑ i ∈ Finset.range (2 * 1), (-1 : ℝ) ^ i * f i = 1 / 2 - 1 / 3 := by
    rw [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [f]
  have hlow : (1 / 6 : ℝ) ≤ c := by linarith [hf_anti.alternating_series_le_tendsto hc 1, hsum2]
  have hhigh : c ≤ (1 / 2 : ℝ) := by
    simpa [f] using hf_anti.tendsto_le_alternating_series hc 0
  have hc_mem : c ∈ Set.Ioo (-M) M := ⟨by linarith, by linarith⟩
  refine ⟨⟨c, hc_mem.1.le, hc_mem.2.le⟩, hc_mem, ?_⟩
  simpa [projABoxM_of_mem hM ⟨hc_mem.1.le, hc_mem.2.le⟩] using
    tendsto_projABoxM_sum_of_tendsto_nhds hM hc_eq

end Papers.arxiv_2102_04197

end
