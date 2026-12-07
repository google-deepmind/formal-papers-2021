module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.Defs
public import Papers.arxiv_2112_14197.Equivalence
public import Papers.arxiv_2112_14197.Interlacing
public import Papers.arxiv_2112_14197.Boosting
public import Papers.arxiv_2112_14197.TablesAndExamples
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Iterated Boosting Chain and Applications

Iterated fixed-count boosting chain (Section 3.3), Example 3.7, Theorem 1.3, and the telescoping
deduction of Theorem 1.2 from the
ternary bound (`arXiv:2112.14197v3`), under standard Lean axioms.

## Main declarations

- `Mprefix`, `nprefix`, `Mprefix_sub_div_isBigO_sqrt_nprefix`, `last_sub_div_isBigO_sqrt_nprefix`:
  initial-alphabet count vectors and `O(√n_j)` deviation transfer via `eq_3_3_count_shift_repaired`.
- `iterated_fixedCount_boost`, `iterated_uniform_boost`, `iterated_uniform_boost_of_lt`,
  `iterated_uniform_boost_simpler`, `iterated_uniform_boost_simpler_of_lt`:
  iterated fixed-count and uniform boosting theorems (`k₀ ≤ k`).
- `example_375_ternary`, `example_375_decenary`, `example_375_decenary_simpler`: Example 3.7.
- `theorem_main2`, `theorem_main2_isLittleO`: Theorem 1.3.
- `piProd_two_eq`, `theorem_main1_of_ternary`: telescoping identity and Theorem 1.2 deduction.

## Source correspondence & errata

`main.tex` (`arXiv:2112.14197v3`): Section 3.3 (`\label{apple}`,
Eqs. `(3.3)`–`(3.4)`), Example 3.7, Theorem 1.3, Theorem 1.2. Errata: none beyond
`TablesAndExamples.lean` (`eq_3_3_count_shift_repaired`).
-/

public section

namespace Papers.arxiv_2112_14197

open Finset Filter MeasureTheory
open scoped Asymptotics Topology

/-! ### 1. Prefix Count Vectors and Deviation Transfer -/

section PrefixCounts

/-- Prefix count vector extracting the first `j` letter counts from `M n : Fin k → ℕ`. -/
def Mprefix {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjk : j ≤ k) (n : ℕ) : Fin j → ℕ :=
  fun c ↦ M n ⟨c.val, lt_of_lt_of_le c.isLt hjk⟩

@[simp]
lemma Mprefix_apply {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjk : j ≤ k) (n : ℕ) (c : Fin j) :
    Mprefix M j hjk n c = M n ⟨c.val, lt_of_lt_of_le c.isLt hjk⟩ := by simp only [Mprefix]

lemma Mprefix_def {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjk : j ≤ k) (n : ℕ) :
    Mprefix M j hjk n = fun c ↦ M n ⟨c.val, lt_of_lt_of_le c.isLt hjk⟩ := by
  ext c; exact Mprefix_apply M j hjk n c

/-- Total word length `n_j = ∑ c : Fin j, M n c` of the `j`-letter prefix counts. -/
def nprefix {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjk : j ≤ k) (n : ℕ) : ℕ :=
  ∑ c : Fin j, Mprefix M j hjk n c

@[simp]
lemma nprefix_apply {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjk : j ≤ k) (n : ℕ) :
    nprefix M j hjk n = ∑ c : Fin j, M n ⟨c.val, lt_of_lt_of_le c.isLt hjk⟩ := by
  simp only [nprefix, Mprefix_apply]

lemma nprefix_def {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjk : j ≤ k) :
    nprefix M j hjk = fun n ↦ ∑ c : Fin j, M n ⟨c.val, lt_of_lt_of_le c.isLt hjk⟩ := by
  ext n; exact nprefix_apply M j hjk n

lemma sum_Mprefix {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjk : j ≤ k) (n : ℕ) :
    ∑ c : Fin j, Mprefix M j hjk n c = nprefix M j hjk n := by simp only [nprefix]

lemma nprefix_succ_eq {k : ℕ} (M : ℕ → Fin k → ℕ) (j : ℕ) (hjp1 : j + 1 ≤ k) (n : ℕ) :
    nprefix M (j + 1) hjp1 n = nprefix M j (Nat.le_of_succ_le hjp1) n + M n ⟨j, hjp1⟩ := by
  simp only [nprefix_apply, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

lemma nprefix_self {k : ℕ} (M : ℕ → Fin k → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c = n)
    (n : ℕ) : nprefix M k le_rfl n = n := by simp only [nprefix_apply, Fin.eta]; exact hsum n

lemma Mprefix_self {k : ℕ} (M : ℕ → Fin k → ℕ) (n : ℕ) : Mprefix M k le_rfl n = M n := by
  ext c; simp only [Mprefix_apply, Fin.eta]

private lemma uniform_bigO_bound {ι : Type*} [Finite ι] (f : ι → ℕ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hdev : ∀ c : ι, f c =O[atTop] g) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ c : ι, |f c n| ≤ C * g n := by
  have := Fintype.ofFinite ι
  choose C hC using fun c ↦ (hdev c).bound
  choose N hN using fun c ↦ eventually_atTop.mp (hC c)
  refine ⟨1 + ∑ c : ι, max (C c) 0, by positivity, Finset.univ.sup N, fun n hn c ↦ ?_⟩
  have hbd := hN c n ((Finset.le_sup (Finset.mem_univ c)).trans hn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg n)] at hbd
  have hle : C c ≤ 1 + ∑ d : ι, max (C d) 0 := by
    linarith [le_max_left (C c) 0,
      Finset.single_le_sum (fun d _ ↦ le_max_right (C d) 0) (Finset.mem_univ c)]
  exact hbd.trans (mul_le_mul_of_nonneg_right hle (hg n))

/-- Asymptotic estimate `nprefix M j hjk n = j * (n / k) + O(√n)`. -/
theorem nprefix_sub_mul_div_isBigO {k j : ℕ} (hjk : j ≤ k) (M : ℕ → Fin k → ℕ)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    (fun n ↦ (nprefix M j hjk n : ℝ) - (j : ℝ) * ((n : ℝ) / k)) =O[atTop]
      (fun n ↦ Real.sqrt n) := by
  obtain ⟨C, _, N₀, hN₀⟩ := uniform_bigO_bound (fun c n ↦ (M n c : ℝ) - (n : ℝ) / k)
    (fun n ↦ Real.sqrt n) (fun _ ↦ Real.sqrt_nonneg _) hdev
  refine Asymptotics.isBigO_iff.mpr ⟨(j : ℝ) * C, eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
  have hdiff : (nprefix M j hjk n : ℝ) - (j : ℝ) * ((n : ℝ) / k) =
      ∑ c : Fin j, ((M n ⟨c.val, lt_of_lt_of_le c.isLt hjk⟩ : ℝ) - (n : ℝ) / k) := by
    simp only [nprefix_apply, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n), hdiff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ hN₀ n hn _).trans_eq (by simp [mul_assoc]))

/-- Ratio convergence `(nprefix M j hjk n : ℝ) / n → j / k`. -/
theorem nprefix_div_tendsto {k j : ℕ} (_hk : 1 ≤ k) (hjk : j ≤ k) (M : ℕ → Fin k → ℕ)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    Tendsto (fun n ↦ (nprefix M j hjk n : ℝ) / (n : ℝ)) atTop (𝓝 ((j : ℝ) / k)) := by
  obtain ⟨C, _, N₀, hN₀⟩ := uniform_bigO_bound
    (fun (_ : Unit) n ↦ (nprefix M j hjk n : ℝ) - (j : ℝ) * ((n : ℝ) / k))
    (fun n ↦ Real.sqrt n) (fun _ ↦ Real.sqrt_nonneg _)
    fun _ ↦ nprefix_sub_mul_div_isBigO hjk M hdev
  have hsqrt_inv : Tendsto (fun n : ℕ ↦ C * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, Pi.inv_def] using ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul C
  have hdiff0 : Tendsto (fun n : ℕ ↦ (nprefix M j hjk n : ℝ) / n - (j : ℝ) / k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsqrt_inv
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
    rw [Real.norm_eq_abs, show (nprefix M j hjk n : ℝ) / n - (j : ℝ) / k =
      ((nprefix M j hjk n : ℝ) - (j : ℝ) * ((n : ℝ) / k)) / n by field_simp [hn_pos.ne'],
      abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have hsq : (Real.sqrt n)⁻¹ * n = Real.sqrt n :=
      (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hn_pos).ne').mpr
        (Real.mul_self_sqrt hn_pos.le).symm
    simpa only [mul_assoc, hsq] using hN₀ n ((le_max_left _ _).trans hn) ()
  simpa using hdiff0.const_add ((j : ℝ) / k)

private lemma nprefix_ge_half_eventually {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (M : ℕ → Fin k → ℕ)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    ∀ᶠ n : ℕ in atTop, ((j : ℝ) / (2 * k)) * (n : ℝ) ≤ (nprefix M j hjk n : ℝ) := by
  have hlt : (j : ℝ) / (2 * k) < (j : ℝ) / k := by
    have hpos : (0 : ℝ) < (j : ℝ) / k := by positivity
    linarith [show (j : ℝ) / (2 * k) = ((j : ℝ) / k) / 2 by ring]
  filter_upwards [eventually_ge_atTop 1,
    (nprefix_div_tendsto hk hjk M hdev).eventually (Ioi_mem_nhds hlt)] with n hn1 hn
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn1)).mp hn.le

/-- Prefix word length `nprefix M j hjk n` tends to `∞` with `n`. -/
theorem tendsto_nprefix_atTop {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (M : ℕ → Fin k → ℕ)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    Tendsto (nprefix M j hjk) atTop atTop :=
  tendsto_natCast_atTop_iff.mp <| Filter.tendsto_atTop_mono' atTop
    (nprefix_ge_half_eventually hk hj hjk M hdev)
    ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).const_mul_atTop
      (by positivity))

private lemma sqrt_isBigO_sqrt_nprefix {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (M : ℕ → Fin k → ℕ)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    (fun n : ℕ ↦ Real.sqrt n) =O[atTop] (fun n ↦ Real.sqrt (nprefix M j hjk n : ℝ)) := by
  have hj_ne : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt (2 * (k : ℝ) / j), ?_⟩
  filter_upwards [nprefix_ge_half_eventually hk hj hjk M hdev] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hn_le : (n : ℝ) ≤ (2 * (k : ℝ) / j) * (nprefix M j hjk n : ℝ) := by
    rw [show (n : ℝ) = (2 * (k : ℝ) / j) * (((j : ℝ) / (2 * k)) * (n : ℝ)) by
      field_simp [hj_ne, hk_ne]]
    gcongr
  exact (Real.sqrt_le_sqrt hn_le).trans_eq (Real.sqrt_mul (by positivity) _)

/-- Via `eq_3_3_count_shift_repaired`, every prefix count satisfies
`Mprefix M j hjk n c - nprefix M j hjk n / j = O(√(nprefix M j hjk n))`. -/
theorem Mprefix_sub_div_isBigO_sqrt_nprefix {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (M : ℕ → Fin k → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c = n)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    ∀ c : Fin j,
      (fun n ↦ (Mprefix M j hjk n c : ℝ) - (nprefix M j hjk n : ℝ) / j) =O[atTop]
        (fun n ↦ Real.sqrt (nprefix M j hjk n : ℝ)) := by
  obtain ⟨C, hC, N₀, hN₀⟩ := uniform_bigO_bound (fun c n ↦ (M n c : ℝ) - (n : ℝ) / k)
    (fun n ↦ Real.sqrt n) (fun _ ↦ Real.sqrt_nonneg _) hdev
  intro c
  refine (Asymptotics.isBigO_iff.mpr ⟨(1 + (k : ℝ) / j) * C,
    eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩).trans
    (sqrt_isBigO_sqrt_nprefix hk hj hjk M hdev)
  let w (d : Fin k) : ℝ := (M n d : ℝ) - (n : ℝ) / k
  have hw : ∑ d : Fin k, w d = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show ∑ d : Fin k, (M n d : ℝ) = n from by exact_mod_cast hsum n,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hk).ne', sub_self]
  have hshift := (eq_3_3_count_shift_repaired hj hjk (M n) w (n : ℝ) (fun d ↦ by simp [w]) hw).1 c
  have heq : (Mprefix M j hjk n c : ℝ) - (nprefix M j hjk n : ℝ) / j =
      w ⟨c.val, lt_of_lt_of_le c.isLt hjk⟩ +
        (1 / (j : ℝ)) * ∑ q ∈ (Finset.Ico j k).attach, w ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩ := by
    rw [Mprefix_apply, show (nprefix M j hjk n : ℝ) =
      ∑ i : Fin j, (M n ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩ : ℝ) by simp [nprefix_apply],
      hshift]; ring
  have htail : |∑ q ∈ (Finset.Ico j k).attach, w ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩| ≤
      (k : ℝ) * (C * Real.sqrt n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ hN₀ n hn _).trans ?_)
    rw [Finset.sum_const, Finset.card_attach, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k j)
      (mul_nonneg hC.le (Real.sqrt_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n), heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))]
  exact (add_le_add (hN₀ n hn _) (mul_le_mul_of_nonneg_left htail (by positivity))).trans_eq
    (by ring)

/-- For `j < k`, the next coordinate `M n ⟨j, hjk_lt⟩` satisfies
`M n ⟨j, hjk_lt⟩ - nprefix M j hjk_lt.le n / j = O(√(nprefix M j hjk_lt.le n))`. -/
theorem last_sub_div_isBigO_sqrt_nprefix {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk_lt : j < k)
    (M : ℕ → Fin k → ℕ) (hdev : ∀ c : Fin k,
      (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    (fun n ↦ (M n ⟨j, hjk_lt⟩ : ℝ) - (nprefix M j hjk_lt.le n : ℝ) / j) =O[atTop]
      (fun n ↦ Real.sqrt (nprefix M j hjk_lt.le n : ℝ)) := by
  have hj_ne : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  rw [show (fun n ↦ (M n ⟨j, hjk_lt⟩ : ℝ) - (nprefix M j hjk_lt.le n : ℝ) / j) =
      (fun n ↦ ((M n ⟨j, hjk_lt⟩ : ℝ) - (n : ℝ) / k) - (1 / (j : ℝ)) *
        ((nprefix M j hjk_lt.le n : ℝ) - (j : ℝ) * ((n : ℝ) / k))) from
      funext fun n ↦ by field_simp [hj_ne]; ring]
  exact ((hdev ⟨j, hjk_lt⟩).sub
    ((nprefix_sub_mul_div_isBigO hjk_lt.le M hdev).const_mul_left (1 / (j : ℝ)))).trans
    (sqrt_isBigO_sqrt_nprefix hk hj hjk_lt.le M hdev)

end PrefixCounts

/-! ### 2. Iterated Fixed-Count and Uniform Boosting Engine -/

section IteratedBoosting

private lemma tendsto_prob_one_of_nonpos {α : ℕ → Type*} {m : ∀ n, MeasurableSpace (α n)}
    (μ : ∀ n, Measure (α n)) [∀ n, IsProbabilityMeasure (μ n)]
    (g : ∀ n, α n → ℕ) {B : ℕ → ℝ} (hB : ∀ n, B n ≤ 0) :
    Tendsto (fun n ↦ (μ n).real {w | B n ≤ (g n w : ℝ)}) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have huniv : {w | B n ≤ (g n w : ℝ)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun w ↦ (hB n).trans (Nat.cast_nonneg _)
  rw [huniv, probReal_univ]

private lemma tendsto_prob_one_of_eventually_ge {α : ℕ → Type*}
    {m : ∀ n, MeasurableSpace (α n)} (μ : ∀ n, Measure (α n))
    [∀ n, IsProbabilityMeasure (μ n)] {S : ∀ n, Set (α n)}
    (h : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n in atTop, 1 - δ ≤ (μ n).real (S n)) :
    Tendsto (fun n ↦ (μ n).real (S n)) atTop (𝓝 1) :=
  Metric.tendsto_atTop.mpr fun δ hδ ↦
    (h (half_pos hδ)).exists_forall_of_atTop.imp fun _ hn n hn' ↦ by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hn n hn'], by linarith [measureReal_le_one (μ := μ n) (s := S n)]⟩

private lemma fixedCountWordMeasure_real_maxTwinLen_eq_of_eq {n₁ n₂ k : ℕ}
    (hN : n₁ = n₂) {M₁ M₂ : Fin k → ℕ} (hM : M₁ = M₂)
    (hsum₁ : ∑ c : Fin k, M₁ c = n₁) (hsum₂ : ∑ c : Fin k, M₂ c = n₂)
    (r : ℕ) {B₁ B₂ : ℝ} (hB : B₁ = B₂) :
    (fixedCountWordMeasure M₁ hsum₁).real {W | B₁ ≤ (maxTwinLen r W : ℝ)} =
      (fixedCountWordMeasure M₂ hsum₂).real {W | B₂ ≤ (maxTwinLen r W : ℝ)} := by
  subst hN; subst hM; subst hB; rfl

private abbrev StepBoostOK (k₀ k r : ℕ) (step : ℕ → ℝ) : Prop :=
  (∀ i, k₀ + 1 ≤ i → i ≤ k → 0 < step i) ∧
  (∀ j, k₀ ≤ j → j < k → ∀ {C₁ ε δ : ℝ}, 0 < C₁ → 0 < ε → 0 < δ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M' : Fin (j + 1) → ℕ)
      (hsum' : ∑ c : Fin (j + 1), M' c = n + M' (Fin.last j)),
      |(M' (Fin.last j) : ℝ) - (n : ℝ) / j| ≤ C₁ * Real.sqrt n →
      ∀ (lam : ℝ), 0 < lam →
        1 - δ / 2 ≤ (fixedCountWordMeasure (fun c ↦ M' c.castSucc)
          (sum_castSucc_of_sum_add M' hsum')).real
            {W' | lam * n ≤ (maxTwinLen r W' : ℝ)} →
        1 - δ ≤ (fixedCountWordMeasure M' hsum').real
          {W | step (j + 1) * (lam * j / (j + 1)) *
            ((n + M' (Fin.last j) : ℕ) : ℝ) * (1 - ε) ≤ (maxTwinLen r W : ℝ)})

private lemma iterated_fixedCount_boost_ev {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀)
    (step : ℕ → ℝ) (hstep : StepBoostOK k₀ k r step) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    (M : ℕ → Fin k → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c = n)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n)) :
    ∀ (d : ℕ) (hd : k₀ + d ≤ k) (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ →
      ∀ᶠ n in atTop, 1 - δ ≤ (fixedCountWordMeasure (Mprefix M (k₀ + d) hd n)
          (sum_Mprefix M (k₀ + d) hd n)).real
        {W | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) (k₀ + d), step i) *
          (lam₀ * (k₀ : ℝ) / ((k₀ + d : ℕ) : ℝ)) *
          (nprefix M (k₀ + d) hd n : ℝ) ≤ (maxTwinLen r W : ℝ)}
  | 0, hd, ε, δ, _hε, _hε1, hδ => by
    have hk₀ : 1 ≤ k₀ := by omega
    have hk : 1 ≤ k := by omega
    let Q (m : ℕ) : Set (Fin m → Fin k₀) := {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}
    have hQ : (fun m : ℕ ↦ (uniformWordMeasure m k₀ hk₀).real (Q m)ᶜ) =o[atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)) := by
      refine hbase.congr' (Eventually.of_forall fun m ↦ ?_) EventuallyEq.rfl
      have := isProbabilityMeasure_uniformWordMeasure (n := m) hk₀
      linarith [probReal_add_probReal_compl (μ := uniformWordMeasure m k₀ hk₀)
        (MeasurableSet.of_discrete (s := Q m))]
    obtain ⟨Cmax, hCmax, Nmax, hNmax⟩ := uniform_bigO_bound
      (fun c n ↦ (Mprefix M k₀ hd n c : ℝ) - (nprefix M k₀ hd n : ℝ) / k₀)
      (fun n ↦ Real.sqrt (nprefix M k₀ hd n : ℝ)) (fun _ ↦ Real.sqrt_nonneg _)
      (Mprefix_sub_div_isBigO_sqrt_nprefix hk hk₀ hd M hsum hdev)
    let Mthr : ℕ := max 1 (Nat.ceil (Real.exp (3 * (k₀ : ℝ) ^ 2 * Cmax ^ 2)))
    have hnp := tendsto_nprefix_atTop hk hk₀ hd M hdev
    filter_upwards [eventually_atTop.mpr ⟨Nmax, hNmax⟩,
      hnp.eventually (fixedCountWordMeasure_compl_tendsto_zero_of_uniform hk₀ Q hQ δ hδ),
      hnp.eventually (eventually_ge_atTop Mthr)] with n hn_dev hm₀ hm_thr
    let m := nprefix M k₀ hd n
    have hsqrt_le : Cmax * Real.sqrt (m : ℝ) ≤
        Real.sqrt (((m : ℝ) * Real.log (m : ℝ)) / (3 * (k₀ : ℝ) ^ 2)) := by
      rw [← Real.sqrt_sq hCmax.le, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity : (0 : ℝ) < 3 * k₀ ^ 2)).mpr ?_)
      have hlog : 3 * (k₀ : ℝ) ^ 2 * Cmax ^ 2 ≤ Real.log (m : ℝ) := by
        rw [← Real.log_exp (3 * (k₀ : ℝ) ^ 2 * Cmax ^ 2)]
        exact Real.log_le_log (Real.exp_pos _)
          ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm_thr))
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m))
    let μ := fixedCountWordMeasure (Mprefix M k₀ hd n) (sum_Mprefix M k₀ hd n)
    have _ := isProbabilityMeasure_fixedCountWordMeasure (Mprefix M k₀ hd n)
      (sum_Mprefix M k₀ hd n)
    have hcompl_le : μ.real (Q m)ᶜ ≤ δ :=
      hm₀ (Mprefix M k₀ hd n) (sum_Mprefix M k₀ hd n) fun c ↦ (hn_dev c).trans hsqrt_le
    have hsum1 := probReal_add_probReal_compl (μ := μ) (MeasurableSet.of_discrete (s := Q m))
    let S : Set (Fin (nprefix M (k₀ + 0) hd n) → Fin (k₀ + 0)) :=
      {W | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) (k₀ + 0), step i) *
        (lam₀ * (k₀ : ℝ) / ((k₀ + 0 : ℕ) : ℝ)) *
        (nprefix M (k₀ + 0) hd n : ℝ) ≤ (maxTwinLen r W : ℝ)}
    have hmono : μ.real (Q m) ≤ μ.real S :=
      measureReal_mono fun W (hW : lam₀ * m ≤ _) ↦ by
        dsimp only [S, Set.mem_ofPred_eq]
        rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty,
          show ((k₀ + 0 : ℕ) : ℝ) = k₀ by rw [Nat.add_zero], mul_one,
          mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hk₀).ne', mul_assoc]
        exact ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
          (one_mul _)).trans hW
    change 1 - δ ≤ μ.real S; linarith
  | d + 1, hd, ε, δ, hε, _hε1, hδ => by
    have hk : 1 ≤ k := by omega
    have hk₀ : 1 ≤ k₀ := by omega
    let j : ℕ := k₀ + d
    have hj_pos : 1 ≤ j := by omega
    have hj_lt : j < k := hd
    have hj_le : j ≤ k := hj_lt.le
    let ε₂ : ℝ := ε / 2
    have hε₂ : 0 < ε₂ := half_pos hε
    let P_d : ℝ := ∏ i ∈ Finset.Icc (k₀ + 1) (k₀ + d), step i
    have hPd_pos : 0 < P_d := Finset.prod_pos fun i hi ↦
      hstep.1 i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hj_le)
    let lam_step : ℝ := (1 - ε₂) * P_d * (lam₀ * (k₀ : ℝ) / ((k₀ + d : ℕ) : ℝ))
    have hlam_step : 0 < lam_step :=
      mul_pos (mul_pos (by dsimp [ε₂]; linarith) hPd_pos) (by positivity)
    have hih := iterated_fixedCount_boost_ev hr hrk₀ step hstep hlam₀ hbase M hsum hdev d
      hj_le ε₂ (δ / 2) hε₂ (by dsimp [ε₂]; linarith) (half_pos hδ)
    obtain ⟨C₁, hC₁, N₁, hN₁⟩ := uniform_bigO_bound
      (fun (_ : Unit) n ↦ (M n ⟨j, hj_lt⟩ : ℝ) - (nprefix M j hj_lt.le n : ℝ) / j)
      (fun n ↦ Real.sqrt (nprefix M j hj_lt.le n : ℝ)) (fun _ ↦ Real.sqrt_nonneg _)
      fun _ ↦ last_sub_div_isBigO_sqrt_nprefix hk hj_pos hj_lt M hdev
    obtain ⟨m₀, hm₀⟩ := hstep.2 j (by omega) hj_lt hC₁ hε₂ hδ
    filter_upwards [hih, eventually_atTop.mpr ⟨N₁, hN₁⟩,
      (tendsto_nprefix_atTop hk hj_pos hj_le M hdev).eventually (eventually_ge_atTop m₀)]
      with n hih_n hlast_n hm₀_n
    let M' : Fin (j + 1) → ℕ := Mprefix M (j + 1) hd n
    let m : ℕ := nprefix M j hj_le n
    have hsum' : ∑ c : Fin (j + 1), M' c = m + M' (Fin.last j) := by
      rw [sum_Mprefix, nprefix_succ_eq M j hd n]; rfl
    have hdev' : |(M' (Fin.last j) : ℝ) - (m : ℝ) / j| ≤ C₁ * Real.sqrt m := by
      simpa only [M', m, Mprefix_apply, Fin.val_last] using hlast_n ()
    have hih_n' : 1 - δ / 2 ≤ (fixedCountWordMeasure (fun c ↦ M' c.castSucc)
        (sum_castSucc_of_sum_add M' hsum')).real
        {W' | lam_step * (m : ℝ) ≤ (maxTwinLen r W' : ℝ)} := by
      rw [fixedCountWordMeasure_real_maxTwinLen_eq_of_eq rfl
        (by ext c; simp only [M', Mprefix_apply, Fin.val_castSucc])
        (sum_castSucc_of_sum_add M' hsum') (sum_Mprefix M j hj_le n) r rfl]
      exact hih_n
    have hstep_n := hm₀ m hm₀_n M' hsum' hdev' lam_step hlam_step hih_n'
    have hlen_eq : m + M' (Fin.last j) = nprefix M (k₀ + (d + 1)) hd n :=
      hsum'.symm.trans (sum_Mprefix M (k₀ + (d + 1)) hd n)
    let P_d1 : ℝ := ∏ i ∈ Finset.Icc (k₀ + 1) (k₀ + (d + 1)), step i
    have hcoeff_eq : step (j + 1) * (lam_step * (j : ℝ) / ((j : ℝ) + 1)) * (1 - ε₂) =
        (1 - ε₂) * (1 - ε₂) * P_d1 * (lam₀ * (k₀ : ℝ) / ((k₀ + (d + 1) : ℕ) : ℝ)) := by
      have hIcc : P_d1 = P_d * step (j + 1) := by
        dsimp only [P_d1, P_d]
        rw [show k₀ + (d + 1) = j + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
      rw [hIcc]; dsimp only [lam_step, j]
      have hj_ne : ((k₀ + d : ℕ) : ℝ) ≠ 0 := by positivity
      have hjp1_ne : ((k₀ + (d + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hj_ne hjp1_ne ⊢; field_simp [hj_ne, hjp1_ne]; ring
    have hbound_le : (1 - ε) * P_d1 * (lam₀ * (k₀ : ℝ) / ((k₀ + (d + 1) : ℕ) : ℝ)) *
        (nprefix M (k₀ + (d + 1)) hd n : ℝ) ≤
        step (j + 1) * (lam_step * (j : ℝ) / ((j : ℝ) + 1)) *
          ((m + M' (Fin.last j) : ℕ) : ℝ) * (1 - ε₂) := by
      rw [show ((m + M' (Fin.last j) : ℕ) : ℝ) = (nprefix M (k₀ + (d + 1)) hd n : ℝ) by
          exact_mod_cast hlen_eq,
        show ∀ a b c : ℝ, a * b * c * (1 - ε₂) = (a * b * (1 - ε₂)) * c from
          fun _ _ _ ↦ by ring, hcoeff_eq]
      have h12 : 1 - ε ≤ (1 - ε₂) * (1 - ε₂) := by dsimp [ε₂]; nlinarith [sq_nonneg ε]
      have hP_nn : 0 ≤ P_d1 := Finset.prod_nonneg fun i hi ↦
        (hstep.1 i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hd)).le
      have hR_nn : 0 ≤ P_d1 * (lam₀ * (k₀ : ℝ) / ((k₀ + (d + 1) : ℕ) : ℝ)) *
          (nprefix M (k₀ + (d + 1)) hd n : ℝ) := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h12 hR_nn
    have _ := isProbabilityMeasure_fixedCountWordMeasure
      (Mprefix M (k₀ + (d + 1)) hd n) (sum_Mprefix M (k₀ + (d + 1)) hd n)
    rw [fixedCountWordMeasure_real_maxTwinLen_eq_of_eq hlen_eq rfl hsum'
      (sum_Mprefix M (k₀ + (d + 1)) hd n) r rfl] at hstep_n
    exact hstep_n.trans (measureReal_mono fun W hW ↦ hbound_le.trans hW)

private lemma iterated_fixedCount_boost_aux {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀)
    (step : ℕ → ℝ) (hstep : StepBoostOK k₀ k r step) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    (M : ℕ → Fin k → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c = n)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n))
    (d : ℕ) (hd : k₀ + d ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (fixedCountWordMeasure (Mprefix M (k₀ + d) hd n)
        (sum_Mprefix M (k₀ + d) hd n)).real
      {W | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) (k₀ + d), step i) *
        (lam₀ * (k₀ : ℝ) / ((k₀ + d : ℕ) : ℝ)) *
        (nprefix M (k₀ + d) hd n : ℝ) ≤ (maxTwinLen r W : ℝ)}) atTop (𝓝 1) := by
  have _ := fun n ↦ isProbabilityMeasure_fixedCountWordMeasure (Mprefix M (k₀ + d) hd n)
    (sum_Mprefix M (k₀ + d) hd n)
  by_cases h1ε : 1 ≤ ε
  · exact tendsto_prob_one_of_nonpos (fun n ↦ fixedCountWordMeasure
      (Mprefix M (k₀ + d) hd n) (sum_Mprefix M (k₀ + d) hd n))
      (fun _ W ↦ maxTwinLen r W) fun n ↦ by
      have hP_nn : 0 ≤ ∏ i ∈ Finset.Icc (k₀ + 1) (k₀ + d), step i := Finset.prod_nonneg fun i hi ↦
        (hstep.1 i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hd)).le
      rw [mul_assoc, mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · push Not at h1ε
    exact tendsto_prob_one_of_eventually_ge _ fun {δ} hδ ↦
      iterated_fixedCount_boost_ev hr hrk₀ step hstep hlam₀ hbase M hsum hdev d hd ε δ hε h1ε hδ

private lemma round2_step_ok {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀) :
    StepBoostOK k₀ k r fun i ↦ (i : ℝ) ^ r / ((i : ℝ) ^ r - 1) := by
  refine ⟨fun i hi _ ↦ ?_, fun j hj _ C₁ ε δ hC₁ hε hδ ↦ ?_⟩
  · have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2 ≤ i)
    have hir : (2 : ℝ) ^ 2 ≤ (i : ℝ) ^ r :=
      (pow_le_pow_left₀ (by norm_num) hi2 2).trans (pow_le_pow_right₀ (by linarith) hr)
    exact div_pos (by positivity) (by linarith)
  · obtain ⟨n₀, hn₀⟩ := boosting_round2_uniform hr (hrk₀.trans hj) hC₁ hε hδ
    refine ⟨n₀, fun n hn M' hsum' hdev' lam hlam hW' ↦ ?_⟩
    have hj2 : (2 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ j + 1)
    have hjr : (2 : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ r :=
      (pow_le_pow_left₀ (by norm_num) hj2 2).trans (pow_le_pow_right₀ (by linarith) hr)
    have hstep_eq : 1 + 1 / (((j + 1 : ℝ) ^ r) - 1) =
        ((j + 1 : ℕ) : ℝ) ^ r / (((j + 1 : ℕ) : ℝ) ^ r - 1) := by
      have hden : ((j : ℝ) + 1) ^ r - 1 ≠ 0 := by linarith
      push_cast; field_simp [hden]; ring
    dsimp only; rw [← hstep_eq]; exact hn₀ n hn M' hsum' hdev' lam hlam hW'

private lemma simpler_step_ok {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀) :
    StepBoostOK k₀ k r fun i ↦ 1 + 1 / (i : ℝ) ^ r := by
  refine ⟨fun _ _ _ ↦ by positivity, fun j hj _ C₁ ε δ hC₁ hε hδ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := boosting_simpler_uniform hr (hrk₀.trans hj) hC₁ hε hδ
  exact ⟨n₀, fun n hn M' hsum' hdev' lam hlam hW' ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using hn₀ n hn M' hsum' hdev' lam hlam hW'⟩

/-- Iterated fixed-count boosting theorem (Section 3.3): starting from a `1 - o(m^{-k₀/2})`
uniform twin bound at alphabet size `k₀ ≥ r ≥ 2`, each prefix model
`W(n_{k₀ + d}; M₁, ..., M_{k₀ + d})` achieves the boosted twin length
`(1 - ε) * (∏_{i=k₀+1}^{k₀+d} i^r / (i^r - 1)) * (lam₀ k₀ / (k₀ + d)) * n_{k₀ + d}` a.a.s. -/
theorem iterated_fixedCount_boost {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀)
    (d : ℕ) (hd : k₀ + d ≤ k) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    (M : ℕ → Fin k → ℕ) (hsum : ∀ n, ∑ c : Fin k, M n c = n)
    (hdev : ∀ c : Fin k, (fun n ↦ (M n c : ℝ) - (n : ℝ) / k) =O[atTop] (fun n ↦ Real.sqrt n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (fixedCountWordMeasure (Mprefix M (k₀ + d) hd n)
        (sum_Mprefix M (k₀ + d) hd n)).real
      {W | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) (k₀ + d), (i : ℝ) ^ r / ((i : ℝ) ^ r - 1)) *
        (lam₀ * (k₀ : ℝ) / ((k₀ : ℝ) + (d : ℝ))) *
        (nprefix M (k₀ + d) hd n : ℝ) ≤ (maxTwinLen r W : ℝ)}) atTop (𝓝 1) := by
  simpa only [Nat.cast_add] using iterated_fixedCount_boost_aux hr hrk₀ _
    (round2_step_ok (k := k) hr hrk₀) hlam₀ hbase M hsum hdev d hd hε

private lemma iterated_uniform_boost_aux {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀) (hk₀k : k₀ ≤ k)
    (step : ℕ → ℝ) (hstep : StepBoostOK k₀ k r step) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) k, step i) *
        (lam₀ * (k₀ : ℝ) / (k : ℝ)) * (n : ℝ) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) := by
  refine uniformWordMeasure_tendsto_of_fixedCount (by omega : 1 ≤ k) _ fun M hsum hdev ↦ ?_
  have hdk : k₀ + (k - k₀) = k := Nat.add_sub_cancel' hk₀k
  have hmeq : ∀ {j : ℕ} (hjk : j = k) (hjj : j ≤ k) (n : ℕ),
      (fixedCountWordMeasure (Mprefix M j hjj n) (sum_Mprefix M j hjj n)).real
          {W | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) j, step i) *
            (lam₀ * (k₀ : ℝ) / (j : ℝ)) * (nprefix M j hjj n : ℝ) ≤ (maxTwinLen r W : ℝ)} =
        (fixedCountWordMeasure (M n) (hsum n)).real
          {w | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) k, step i) *
            (lam₀ * (k₀ : ℝ) / (k : ℝ)) * (n : ℝ) ≤ (maxTwinLen r w : ℝ)} := by
    intro j hjk hjj n; rcases hjk.symm with rfl
    exact fixedCountWordMeasure_real_maxTwinLen_eq_of_eq (nprefix_self M hsum n)
      (Mprefix_self M n) (sum_Mprefix M k hjj n) (hsum n) r (by rw [nprefix_self M hsum n])
  exact (iterated_fixedCount_boost_aux hr hrk₀ step hstep hlam₀ hbase
    M hsum hdev (k - k₀) hdk.le hε).congr fun n ↦ hmeq hdk hdk.le n

private lemma iterated_uniform_boost_aux_of_lt {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀)
    (hk₀k : k₀ ≤ k) (step : ℕ → ℝ) (hstep : StepBoostOK k₀ k r step) {lam₀ c_target : ℝ}
    (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    (hc : c_target < (∏ i ∈ Finset.Icc (k₀ + 1) k, step i) * (lam₀ * (k₀ : ℝ) / (k : ℝ))) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | c_target * (n : ℝ) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) := by
  have hk₀ : 1 ≤ k₀ := by omega
  have hprod : 0 < ∏ i ∈ Finset.Icc (k₀ + 1) k, step i :=
    Finset.prod_pos fun i hi ↦ hstep.1 i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  set C := (∏ i ∈ Finset.Icc (k₀ + 1) k, step i) * (lam₀ * (k₀ : ℝ) / (k : ℝ))
  have hC : 0 < C := mul_pos hprod (div_pos (mul_pos hlam₀ (Nat.cast_pos.mpr hk₀))
    (Nat.cast_pos.mpr (hk₀.trans hk₀k)))
  have h1 : ∀ n : ℕ, (1 - (C - c_target) / C) * (∏ i ∈ Finset.Icc (k₀ + 1) k, step i) *
      (lam₀ * (k₀ : ℝ) / (k : ℝ)) * (n : ℝ) = c_target * (n : ℝ) := fun n ↦ by
    have heq : (1 - (C - c_target) / C) * C = c_target := by field_simp [hC.ne']; ring
    rw [mul_assoc (1 - (C - c_target) / C), show (∏ i ∈ Finset.Icc (k₀ + 1) k, step i) *
      (lam₀ * (k₀ : ℝ) / (k : ℝ)) = C from rfl, heq]
  simpa only [h1] using iterated_uniform_boost_aux hr hrk₀ hk₀k step hstep hlam₀ hbase
    (div_pos (sub_pos.mpr hc) hC)

/-- **Iterated uniform boosting theorem**: for `2 ≤ r ≤ k₀ ≤ k`, a `1 - o(m^{-k₀/2})` uniform
bound `lam₀ * m ≤ maxTwinLen r w` at `k₀` boosts to `(1 - ε) * (∏_{i=k₀+1}^k i^r / (i^r - 1)) *
(lam₀ k₀ / k) * n ≤ maxTwinLen r w` a.a.s. under `W_k(n)`. -/
theorem iterated_uniform_boost {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀) (hk₀k : k₀ ≤ k)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) k, (i : ℝ) ^ r / ((i : ℝ) ^ r - 1)) *
        (lam₀ * (k₀ : ℝ) / (k : ℝ)) * (n : ℝ) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) :=
  iterated_uniform_boost_aux hr hrk₀ hk₀k _ (round2_step_ok (k := k) hr hrk₀) hlam₀ hbase hε

/-- Strictly-smaller-constant corollary of `iterated_uniform_boost`. -/
theorem iterated_uniform_boost_of_lt {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀) (hk₀k : k₀ ≤ k)
    {lam₀ c_target : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    (hc : c_target < (∏ i ∈ Finset.Icc (k₀ + 1) k, (i : ℝ) ^ r / ((i : ℝ) ^ r - 1)) *
      (lam₀ * (k₀ : ℝ) / (k : ℝ))) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | c_target * (n : ℝ) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) :=
  iterated_uniform_boost_aux_of_lt hr hrk₀ hk₀k _ (round2_step_ok hr hrk₀) hlam₀ hbase hc

/-- Iterated uniform boosting theorem using the simpler Remark 3.6 variant
(`boosting_simpler_uniform`), with cumulative factor `∏_{i=k₀+1}^k (1 + 1 / i^r)`. -/
theorem iterated_uniform_boost_simpler {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀) (hk₀k : k₀ ≤ k)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | (1 - ε) * (∏ i ∈ Finset.Icc (k₀ + 1) k, (1 + 1 / (i : ℝ) ^ r)) *
        (lam₀ * (k₀ : ℝ) / (k : ℝ)) * (n : ℝ) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) :=
  iterated_uniform_boost_aux hr hrk₀ hk₀k _ (simpler_step_ok hr hrk₀) hlam₀ hbase hε

/-- Strictly-smaller-constant corollary of `iterated_uniform_boost_simpler`. -/
theorem iterated_uniform_boost_simpler_of_lt {k₀ k r : ℕ} (hr : 2 ≤ r) (hrk₀ : r ≤ k₀)
    (hk₀k : k₀ ≤ k) {lam₀ c_target : ℝ} (hlam₀ : 0 < lam₀)
    (hbase : (fun m : ℕ ↦ 1 - (uniformWordMeasure m k₀ (by omega)).real
        {w | lam₀ * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(k₀ : ℝ) / 2)))
    (hc : c_target < (∏ i ∈ Finset.Icc (k₀ + 1) k, (1 + 1 / (i : ℝ) ^ r)) *
      (lam₀ * (k₀ : ℝ) / (k : ℝ))) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | c_target * (n : ℝ) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) :=
  iterated_uniform_boost_aux_of_lt hr hrk₀ hk₀k _ (simpler_step_ok hr hrk₀) hlam₀ hbase hc

end IteratedBoosting

/-! ### 3. Applications Independent of `s = 14` -/

section Applications

private lemma binary_interwining_hbase {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    (fun m : ℕ ↦ 1 - (uniformWordMeasure m r (by omega)).real
        {w | ((1 - ε) / (r : ℝ)) * (m : ℝ) ≤ (maxTwinLen r w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-(r : ℝ) / 2)) := by
  simpa only [show ∀ m : ℕ, (1 - ε) * ((m : ℝ) / (r : ℝ)) = ((1 - ε) / (r : ℝ)) * (m : ℝ)
    from fun m ↦ by ring] using interwining_linear_isLittleO (by omega) hr le_rfl hε

private lemma piProd_nonneg {r k : ℕ} (hr : 2 ≤ r) : 0 ≤ piProd r k := by
  rw [piProd_apply]; refine Finset.prod_nonneg fun i hi ↦ ?_
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hi).1; omega)
  have hir : (2 : ℝ) ^ 2 ≤ (i : ℝ) ^ r :=
    (pow_le_pow_left₀ (by norm_num) hi2 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
  exact div_nonneg (by positivity) (by linarith)

private lemma uniform_boost_from_interwining {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | (1 - ε) * piProd r k * ((n : ℝ) / k) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) := by
  have hk1 : 1 ≤ k := by omega
  have _ := fun n ↦ isProbabilityMeasure_uniformWordMeasure (n := n) hk1
  by_cases h1ε : 1 ≤ ε
  · exact tendsto_prob_one_of_nonpos (fun n ↦ uniformWordMeasure n k hk1)
      (fun _ w ↦ maxTwinLen r w) fun n ↦ by
      have hnn : 0 ≤ piProd r k * ((n : ℝ) / k) := mul_nonneg (piProd_nonneg hr) (by positivity)
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
  · push Not at h1ε
    let ε₂ : ℝ := ε / 2
    have hε₂ : 0 < ε₂ := half_pos hε
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hboost := iterated_uniform_boost (k₀ := r) (k := k) (r := r) hr le_rfl hrk
      (div_pos (by dsimp [ε₂]; linarith) hr_pos) (binary_interwining_hbase hr hε₂) hε₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hboost tendsto_const_nhds
      (fun n ↦ measureReal_mono fun w hw ↦ ?_) (fun _ ↦ measureReal_le_one)
    simp only [Set.mem_ofPred_eq] at hw ⊢; rw [← piProd_apply r k] at hw
    have h12 : 1 - ε ≤ (1 - ε₂) * (1 - ε₂) := by dsimp [ε₂]; nlinarith [sq_nonneg ε]
    have hnn : 0 ≤ piProd r k * ((n : ℝ) / k) := mul_nonneg (piProd_nonneg hr) (by positivity)
    have halg : (1 - ε₂) * piProd r k * ((1 - ε₂) / (r : ℝ) * (r : ℝ) / (k : ℝ)) * (n : ℝ) =
        ((1 - ε₂) * (1 - ε₂)) * (piProd r k * ((n : ℝ) / k)) := by field_simp [hr_pos.ne']
    rw [mul_assoc ((1 : ℝ) - ε)]
    exact (mul_le_mul_of_nonneg_right h12 hnn).trans (halg ▸ hw)

/-- **Example 3.7 (`\label{375}`, ternary case)**: `t(W_3(n)) ≥ (1 - ε) * 0.375 * n` a.a.s. -/
theorem example_375_ternary {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (uniformWordMeasure n 3 (by decide)).real
      {w | (1 - ε) * 0.375 * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)}) atTop (𝓝 1) := by
  have hprod : piProd 2 3 = 9 / 8 := by rw [piProd_apply]; norm_num
  simpa only [show ∀ n : ℕ, (1 - ε) * piProd 2 3 * ((n : ℝ) / (3 : ℕ)) =
    (1 - ε) * 0.375 * (n : ℝ) from fun n ↦ by rw [hprod]; push_cast; ring] using
    uniform_boost_from_interwining (r := 2) (k := 3) le_rfl (by decide) hε

/-- **Example 3.7 (`\label{375}`, decenary case)**:
`t(W_10(n)) ≥ (1 - ε) * (15 / 11) * (n / 10)` a.a.s. -/
theorem example_375_decenary {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (uniformWordMeasure n 10 (by decide)).real
      {w | (1 - ε) * (15 / 11 : ℝ) * ((n : ℝ) / 10) ≤ (maxTwinLen 2 w : ℝ)}) atTop (𝓝 1) := by
  have hprod : piProd 2 10 = 15 / 11 := by
    rw [piProd_apply, show Finset.Icc (3 : ℕ) 10 = {3, 4, 5, 6, 7, 8, 9, 10} by decide]; norm_num
  simpa only [show ∀ n : ℕ, (1 - ε) * piProd 2 10 * ((n : ℝ) / (10 : ℕ)) =
    (1 - ε) * (15 / 11 : ℝ) * ((n : ℝ) / 10) from fun n ↦ by rw [hprod]; push_cast; rfl] using
    uniform_boost_from_interwining (r := 2) (k := 10) le_rfl (by decide) hε

/-- **Example 3.7 (`\label{375}`, simpler variant at `k = 10`)**:
`t(W_10(n)) ≥ 1.337 * (n / 10)` a.a.s. -/
theorem example_375_decenary_simpler :
    Tendsto (fun n ↦ (uniformWordMeasure n 10 (by decide)).real
      {w | 1.337 * ((n : ℝ) / 10) ≤ (maxTwinLen 2 w : ℝ)}) atTop (𝓝 1) := by
  let P : ℝ := ∏ j ∈ Finset.Icc (3 : ℕ) 10, (1 + 1 / (j : ℝ) ^ 2)
  have hP_gt : 1.337 < P := simpler_iter_prod_eq_and_gt.2.1
  let ε₁ : ℝ := (P - 1.337) / (2 * P)
  have hP_pos : 0 < P := by linarith
  have hε₁_pos : 0 < ε₁ := div_pos (sub_pos.mpr hP_gt) (by positivity)
  have hε₁_lt : ε₁ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hmul : (1 - ε₁) * P = (P + 1.337) / 2 := by dsimp [ε₁]; field_simp [hP_pos.ne']; ring
  have hc_lt : (1.337 / 10 : ℝ) < (∏ i ∈ Finset.Icc (2 + 1 : ℕ) 10, (1 + 1 / (i : ℝ) ^ 2)) *
      (((1 - ε₁) / 2) * ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) := by
    rw [show (∏ i ∈ Finset.Icc (2 + 1 : ℕ) 10, (1 + 1 / (i : ℝ) ^ 2)) *
        (((1 - ε₁) / 2) * ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) = ((1 - ε₁) * P) / 10 by
      dsimp [P]; ring, hmul]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  simpa only [show ∀ n : ℕ, (1.337 / 10 : ℝ) * (n : ℝ) = 1.337 * ((n : ℝ) / 10) from
    fun _ ↦ by ring] using iterated_uniform_boost_simpler_of_lt (k₀ := 2) (k := 10) (r := 2)
      le_rfl le_rfl (by decide) (div_pos (by linarith) (by norm_num))
      (binary_interwining_hbase le_rfl hε₁_pos) hc_lt

/-- **Theorem 1.3 (`\label{main2}`, `ε`-slack form)**: for every `r ≥ 3`, `k > r`, and `ε > 0`,
`t^{(r)}(W_k(n)) ≥ (1 - ε) * piProd r k * (n / k)` holds a.a.s. -/
theorem theorem_main2 {r k : ℕ} (hr : 3 ≤ r) (hk : r < k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | (1 - ε) * piProd r k * ((n : ℝ) / k) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) :=
  uniform_boost_from_interwining (by omega) hk.le hε

private lemma exists_isLittleO_tendsto_of_forall_eps {k r : ℕ} (hk : 1 ≤ k) (L : ℕ → ℝ)
    (htend : ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (uniformWordMeasure n k hk).real
      {w | (1 - ε) * L n ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1)) :
    ∃ η : ℕ → ℝ, η =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      Tendsto (fun n ↦ (uniformWordMeasure n k hk).real
        {w | L n * (1 - η n) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) := by
  have h_ev (m : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 - 1 / ((m : ℝ) + 1) ≤
      (uniformWordMeasure n k hk).real
        {w | L n * (1 - 1 / ((m : ℝ) + 1)) ≤ (maxTwinLen r w : ℝ)} := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
      (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa only [mul_comm (L n)] using by linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hN n hn)).1]
  let thr (m : ℕ) : ℕ := (h_ev m).choose
  obtain ⟨T, hT_mono, hm_le_T, hthr_le_T⟩ : ∃ T : ℕ → ℕ,
      Monotone T ∧ (∀ m, m ≤ T m) ∧ (∀ m, thr m ≤ T m) := by
    let T₀ : ℕ → ℕ := Nat.rec (thr 0) fun m prev ↦ max (prev + 1) (thr (m + 1))
    have hT₀_succ (m : ℕ) : T₀ m < T₀ (m + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    refine ⟨T₀, monotone_nat_of_le_succ fun m ↦ (hT₀_succ m).le, fun m ↦ ?_, fun m ↦ ?_⟩
    · induction m with
      | zero => exact Nat.zero_le _
      | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hT₀_succ m))
    · cases m with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  let idx (n : ℕ) : ℕ := Nat.findGreatest (fun m ↦ T m ≤ n) n
  let η (n : ℕ) : ℝ := if T 0 ≤ n then 1 / ((idx n : ℝ) + 1) else 1
  have hη_spec (m n : ℕ) (hn : T m ≤ n) : 0 < η n ∧ η n ≤ 1 / ((m : ℝ) + 1) ∧
      1 - 1 / ((m : ℝ) + 1) ≤ (uniformWordMeasure n k hk).real
        {w | L n * (1 - η n) ≤ (maxTwinLen r w : ℝ)} := by
    have hT0 : T 0 ≤ n := (hT_mono (Nat.zero_le m)).trans hn
    have hidx_ge : m ≤ idx n :=
      Nat.le_findGreatest (P := fun j ↦ T j ≤ n) ((hm_le_T m).trans hn) hn
    have hT_idx : T (idx n) ≤ n :=
      Nat.findGreatest_spec (P := fun j ↦ T j ≤ n) (Nat.zero_le n) hT0
    have hη_eq : η n = 1 / ((idx n : ℝ) + 1) := ite_eq_left_iff.mpr fun h ↦ absurd hT0 h
    have hprob_idx := (h_ev (idx n)).choose_spec n ((hthr_le_T (idx n)).trans hT_idx)
    rw [← hη_eq] at hprob_idx
    exact ⟨by rw [hη_eq]; positivity, by rw [hη_eq]; gcongr,
      by linarith [show 1 / ((idx n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) by gcongr]⟩
  have _ := fun n ↦ isProbabilityMeasure_uniformWordMeasure (n := n) hk
  refine ⟨η, Asymptotics.isLittleO_iff.mpr fun s hs ↦ ?_,
    tendsto_prob_one_of_eventually_ge _ fun {s} hs ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs; refine eventually_atTop.mpr ⟨T m, fun n hn ↦ ?_⟩
    obtain ⟨hη0, hηm, _⟩ := hη_spec m n hn
    rw [Real.norm_eq_abs, abs_of_pos hη0, norm_one, mul_one]; exact hηm.trans hm.le
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs; refine eventually_atTop.mpr ⟨T m, fun n hn ↦ ?_⟩
    linarith [(hη_spec m n hn).2.2]

/-- **Theorem 1.3 (`\label{main2}`, `o(1)` sequence form)**: for every `r ≥ 3` and `k > r`,
there exists `η = o(1)` such that `t^{(r)}(W_k(n)) ≥ piProd r k * (n / k) * (1 - η n)` a.a.s. -/
theorem theorem_main2_isLittleO {r k : ℕ} (hr : 3 ≤ r) (hk : r < k) :
    ∃ η : ℕ → ℝ, η =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
        {w | piProd r k * ((n : ℝ) / k) * (1 - η n) ≤ (maxTwinLen r w : ℝ)}) atTop (𝓝 1) :=
  exists_isLittleO_tendsto_of_forall_eps (by omega) (fun n ↦ piProd r k * ((n : ℝ) / k))
    fun {ε} hε ↦ by simpa only [mul_assoc] using theorem_main2 hr hk hε

/-- **Telescoping identity for Theorem 1.2**: for all `k ≥ 3`,
`∏_{j=4}^k j^2 / (j^2 - 1) = 4k / (3(k + 1))`. -/
theorem piProd_two_eq {k : ℕ} (hk : 3 ≤ k) :
    ∏ j ∈ Finset.Icc (4 : ℕ) k, (j : ℝ) ^ 2 / ((j : ℝ) ^ 2 - 1) =
      4 * (k : ℝ) / (3 * ((k : ℝ) + 1)) := by
  induction k, hk using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty]; norm_num
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 4 ≤ k + 1), ih]
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) ^ 2 - 1 = (k : ℝ) * ((k : ℝ) + 2) by push_cast; ring]
    push_cast; field_simp [hk_ne, hk1_ne, hk2_ne]; ring

/-- **Deduction of Theorem 1.2 from the ternary `0.411` bound**:
given `1 - P(t^{(2)}(W_3(m)) ≥ 0.411 * m) = o(m^{-3/2})`, for every `k ≥ 3`,
`t^{(2)}(W_k(n)) ≥ (1.64 * k / (k + 1)) * (n / k)` holds a.a.s. -/
theorem theorem_main1_of_ternary {k : ℕ} (hk : 3 ≤ k)
    (htern : (fun m : ℕ ↦ 1 - (uniformWordMeasure m 3 (by decide)).real
        {w | 0.411 * (m : ℝ) ≤ (maxTwinLen 2 w : ℝ)}) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-3 / 2 : ℝ))) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | (1.64 * (k : ℝ) / ((k : ℝ) + 1)) * ((n : ℝ) / k) ≤ (maxTwinLen 2 w : ℝ)})
      atTop (𝓝 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hprod_val : (∏ i ∈ Finset.Icc (3 + 1 : ℕ) k, (i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - 1)) *
      ((0.411 : ℝ) * ((3 : ℕ) : ℝ) / (k : ℝ)) = 1.644 / ((k : ℝ) + 1) := by
    rw [show 3 + 1 = 4 by rfl, piProd_two_eq hk]
    push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
  have hc_lt : (1.64 * (k : ℝ) / ((k : ℝ) + 1)) / (k : ℝ) <
      (∏ i ∈ Finset.Icc (3 + 1 : ℕ) k, (i : ℝ) ^ 2 / ((i : ℝ) ^ 2 - 1)) *
        ((0.411 : ℝ) * ((3 : ℕ) : ℝ) / (k : ℝ)) := by
    rw [hprod_val, show (1.64 * (k : ℝ) / ((k : ℝ) + 1)) / (k : ℝ) = 1.64 / ((k : ℝ) + 1) by
      field_simp [hk_pos.ne', hk1_pos.ne']]
    exact div_lt_div_of_pos_right (by norm_num) hk1_pos
  simpa only [show ∀ n : ℕ, (1.64 * (k : ℝ) / ((k : ℝ) + 1)) / (k : ℝ) * (n : ℝ) =
    (1.64 * (k : ℝ) / ((k : ℝ) + 1)) * ((n : ℝ) / k) from fun _ ↦ by ring] using
    iterated_uniform_boost_of_lt (k₀ := 3) (k := k) (r := 2) le_rfl (by decide) hk (by norm_num)
      (by simpa only [show (-((3 : ℕ) : ℝ) / 2) = (-3 / 2 : ℝ) by norm_num] using htern) hc_lt

end Applications

end Papers.arxiv_2112_14197
