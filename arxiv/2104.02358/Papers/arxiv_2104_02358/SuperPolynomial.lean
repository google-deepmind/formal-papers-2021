module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enhui Shi, Hui Xu, "A dynamical argument
   for a Ramsey property", arXiv:2104.02358, https://arxiv.org/abs/2104.02358. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Enhui Shi and Hui Xu,
"A dynamical argument for a Ramsey property", arXiv:2104.02358 (v3),
https://arxiv.org/abs/2104.02358. Original paper copyright (c) 2021 Enhui Shi and Hui Xu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Algebra.Polynomial

/-!
# Super-Polynomial Sequences and Exponential Growth Comparison

This module develops the asymptotic growth definitions and lemmas of Enhui Shi and Hui Xu,
*A dynamical argument for a Ramsey property* (`arXiv:2104.02358v3`):

1. **Super-polynomial sequences (`IsSuperPolynomial`)**: definition, polynomial and monomial
   characterizations, positive-exponent `liminf` equivalence, and benchmark witnesses (`2 ^ n`
   vs `n ^ 2`).
2. **Exponential and quadratic-exponential divergence**: if $q(\lfloor \log n \rfloor + 1)$ (or
   $q(\log n)$ on $[0, \infty)$ when monotone) is super-polynomial, then
   $\liminf_{n \to \infty} |q(n)| / A^n = \infty$ for every $A > 0$; similarly, if
   $q(\lfloor \sqrt{\log n} \rfloor + 1)$ is super-polynomial, then
   $\liminf_{n \to \infty} |q(n)| / A^{n^2} = \infty$ for every $A > 0$.

## Main declarations

- `Papers.arxiv_2104_02358.IsSuperPolynomial`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_def`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_iff`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_iff_tendsto_atTop`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_iff_pow`,
  `Papers.arxiv_2104_02358.isSuperPolynomial_iff_liminf_pow_pos`
- `Papers.arxiv_2104_02358.isSuperPolynomial_two_pow`,
  `Papers.arxiv_2104_02358.not_isSuperPolynomial_sq`
- `Papers.arxiv_2104_02358.liminf_abs_div_pow_eq_top_of_isSuperPolynomial_log_floor`,
  `Papers.arxiv_2104_02358.liminf_div_pow_eq_top_of_isSuperPolynomial_log_floor`,
  `Papers.arxiv_2104_02358.liminf_div_pow_eq_top_of_monotoneOn_isSuperPolynomial_log`,
  `Papers.arxiv_2104_02358.liminf_abs_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor`,
  `Papers.arxiv_2104_02358.liminf_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor`

## Source correspondence

Source file: `main.tex` (`arXiv:2104.02358v3`):
- Section 1 (line 141): `IsSuperPolynomial`.
- Section 3 (lines 235–245, `\label{eq of q}` and quadratic-exponential growth):
  `liminf_abs_div_pow_eq_top_of_isSuperPolynomial_log_floor`,
  `liminf_div_pow_eq_top_of_isSuperPolynomial_log_floor`,
  `liminf_div_pow_eq_top_of_monotoneOn_isSuperPolynomial_log`,
  `liminf_abs_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor`,
  `liminf_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_02358

open Real
open scoped ENNReal

section SuperPolynomial

private lemma liminf_ofReal_eq_top_iff_tendsto_atTop {u : ℕ → ℝ} :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop = ⊤ ↔
      Filter.Tendsto u Filter.atTop Filter.atTop :=
  ⟨fun h ↦ ENNReal.tendsto_ofReal_nhds_top.mp (tendsto_of_le_liminf_of_limsup_le h.ge le_top),
    fun h ↦ (ENNReal.tendsto_ofReal_nhds_top.mpr h).liminf_eq⟩

/-- A sequence `f : ℕ → ℝ` is **super-polynomial** if for every nonzero real polynomial `g`,
`Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|f n| / |g.eval (n : ℝ)|)) Filter.atTop = ⊤`. -/
def IsSuperPolynomial (f : ℕ → ℝ) : Prop :=
  ∀ g : Polynomial ℝ, g ≠ 0 →
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|f n| / |g.eval (n : ℝ)|)) Filter.atTop = ⊤

lemma isSuperPolynomial_def (f : ℕ → ℝ) :
    IsSuperPolynomial f =
      (∀ g : Polynomial ℝ, g ≠ 0 →
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|f n| / |g.eval (n : ℝ)|))
          Filter.atTop = ⊤) := by
  rfl

@[simp, grind =]
lemma isSuperPolynomial_iff {f : ℕ → ℝ} :
    IsSuperPolynomial f ↔
      ∀ g : Polynomial ℝ, g ≠ 0 →
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|f n| / |g.eval (n : ℝ)|)) Filter.atTop = ⊤ := by
  rfl

/-- Characterization of `IsSuperPolynomial` via `Filter.Tendsto ... Filter.atTop`. -/
theorem isSuperPolynomial_iff_tendsto_atTop {f : ℕ → ℝ} :
    IsSuperPolynomial f ↔
      ∀ g : Polynomial ℝ, g ≠ 0 →
        Filter.Tendsto (fun n : ℕ ↦ |f n| / |g.eval (n : ℝ)|) Filter.atTop Filter.atTop := by
  simp only [isSuperPolynomial_iff, liminf_ofReal_eq_top_iff_tendsto_atTop]

private lemma eventually_abs_eval_pos_and_le_pow {g : Polynomial ℝ} (hg : g ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      0 < |g.eval (n : ℝ)| ∧ |g.eval (n : ℝ)| ≤ C * (n : ℝ) ^ g.natDegree := by
  let s := Finset.range (g.natDegree + 1)
  have hC : 0 < (∑ i ∈ s, |g.coeff i|) + 1 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ s) ↦ abs_nonneg (g.coeff i)]
  have hev_ne : ∀ᶠ n : ℕ in Filter.atTop, g.eval (n : ℝ) ≠ 0 := Nat.cofinite_eq_atTop ▸
    Nat.cast_injective.tendsto_cofinite.eventually (Polynomial.eventually_eval_ne_zero_cofinite hg)
  refine ⟨(∑ i ∈ s, |g.coeff i|) + 1, hC, ?_⟩
  filter_upwards [hev_ne, Filter.eventually_ge_atTop 1] with n hne hn1
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  refine ⟨abs_pos.mpr hne, ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ s, g.coeff i * (n : ℝ) ^ i|
      ≤ ∑ i ∈ s, |g.coeff i * (n : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |g.coeff i| * (n : ℝ) ^ g.natDegree := Finset.sum_le_sum fun i hi ↦ by
        rw [abs_mul, show |(n : ℝ) ^ i| = (n : ℝ) ^ i from abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hn1' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)
    _ = (∑ i ∈ s, |g.coeff i|) * (n : ℝ) ^ g.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ i ∈ s, |g.coeff i|) + 1) * (n : ℝ) ^ g.natDegree :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Monomial characterization of `IsSuperPolynomial`: `|f n| / (n : ℝ) ^ k → ∞` for all `k`. -/
theorem isSuperPolynomial_iff_pow {f : ℕ → ℝ} :
    IsSuperPolynomial f ↔
      ∀ k : ℕ, Filter.Tendsto (fun n : ℕ ↦ |f n| / (n : ℝ) ^ k) Filter.atTop Filter.atTop := by
  rw [isSuperPolynomial_iff_tendsto_atTop]
  refine ⟨fun hf k ↦ (hf _ (pow_ne_zero k Polynomial.X_ne_zero)).congr' ?_, fun hpow g hg ↦ ?_⟩
  · filter_upwards with n
    simp only [Polynomial.eval_pow, Polynomial.eval_X,
      show |(n : ℝ) ^ k| = (n : ℝ) ^ k from abs_of_nonneg (by positivity)]
  · obtain ⟨C, hC, hbound⟩ := eventually_abs_eval_pos_and_le_pow hg
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      ((hpow g.natDegree).const_mul_atTop (inv_pos.mpr hC))
    filter_upwards [hbound] with n ⟨hpos, hle⟩
    rw [inv_mul_eq_div, div_div, mul_comm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hpos hle

/-- Positive-exponent `liminf` characterization of `IsSuperPolynomial`. -/
theorem isSuperPolynomial_iff_liminf_pow_pos {f : ℕ → ℝ} :
    IsSuperPolynomial f ↔
      ∀ k : ℕ, 0 < k →
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|f n| / (n : ℝ) ^ k)) Filter.atTop = ⊤ := by
  simp only [liminf_ofReal_eq_top_iff_tendsto_atTop, isSuperPolynomial_iff_pow]
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (h 1 zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    simp only [pow_zero, div_one, pow_one]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hn1)
  · exact h k (Nat.pos_of_ne_zero hk0)

/-- Positive benchmark witness: `n ↦ (2 : ℝ) ^ n` is super-polynomial. -/
theorem isSuperPolynomial_two_pow : IsSuperPolynomial (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  rw [isSuperPolynomial_iff_pow]; intro k
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * log 2) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlog
  refine (((tendsto_exp_div_pow_atTop k).comp hlin).const_mul_atTop (pow_pos hlog k)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have h2n : exp ((n : ℝ) * log 2) = (2 : ℝ) ^ n := by
    rw [mul_comm, exp_mul, exp_log zero_lt_two, rpow_natCast]
  simp only [Function.comp_apply, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  rw [h2n, mul_pow, ← mul_div_assoc, mul_comm ((log 2) ^ k),
    mul_div_mul_right _ _ (pow_ne_zero k hlog.ne')]

/-- Negative benchmark witness: `n ↦ (n : ℝ) ^ 2` is not super-polynomial. -/
theorem not_isSuperPolynomial_sq : ¬ IsSuperPolynomial (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (isSuperPolynomial_iff_pow.mp h 2) 2
  have hval := hN (max N 1) (le_max_left N 1)
  have hpos : ((max N 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
    have : 1 ≤ max N 1 := le_max_right N 1; positivity
  rw [show |((max N 1 : ℕ) : ℝ) ^ 2| = ((max N 1 : ℕ) : ℝ) ^ 2 from
    abs_of_nonneg (by positivity), div_self hpos] at hval
  linarith

private lemma exp_add_one_lt_exp_succ (x : ℝ) (hx : 0 ≤ x) : exp x + 1 < exp (x + 1) := by
  have he1 : 2 < exp 1 := by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hex : 1 ≤ exp x := one_le_exp hx
  rw [exp_add]; nlinarith

private lemma exists_nat_pos_le_exp (A : ℝ) : ∃ d : ℕ, 1 ≤ d ∧ A ≤ exp d := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max A 1)
  have hd1 : 1 < d := Nat.one_lt_cast.mp ((le_max_right A 1).trans_lt hd)
  exact ⟨d, by omega, (le_max_left A 1).trans
    (hd.le.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))⟩

private lemma log_ceil_exp_bounds (m : ℕ) :
    (m : ℝ) ≤ log (⌈exp (m : ℝ)⌉₊ : ℝ) ∧ log (⌈exp (m : ℝ)⌉₊ : ℝ) < (m : ℝ) + 1 := by
  have hle : exp (m : ℝ) ≤ (⌈exp (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : 0 < (⌈exp (m : ℝ)⌉₊ : ℝ) := (exp_pos _).trans_le hle
  have hlt : (⌈exp (m : ℝ)⌉₊ : ℝ) < exp ((m : ℝ) + 1) :=
    (Nat.ceil_lt_add_one (exp_nonneg _)).trans (exp_add_one_lt_exp_succ _ (Nat.cast_nonneg m))
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← log_exp (m : ℝ)]
    exact log_le_log (exp_pos _) hle
  · conv_rhs => rw [← log_exp ((m : ℝ) + 1)]
    exact (log_lt_log_iff hpos (exp_pos _)).mpr hlt

private lemma pow_le_pow_of_exp_le {A B : ℝ} (hA : 0 ≤ A) {d p r m : ℕ} (hAd : A ≤ exp d)
    (hB : exp (m : ℝ) ≤ B) (hexp : d * p ≤ r * m) : A ^ p ≤ B ^ r := by
  calc A ^ p ≤ (exp d) ^ p := pow_le_pow_left₀ hA hAd p
    _ = exp ((d * p : ℕ) : ℝ) := by rw [← exp_nat_mul]; push_cast; ring_nf
    _ ≤ exp ((r * m : ℕ) : ℝ) := exp_le_exp.mpr (by exact_mod_cast hexp)
    _ = (exp (m : ℝ)) ^ r := by rw [← exp_nat_mul]; push_cast; ring_nf
    _ ≤ B ^ r := pow_le_pow_left₀ (exp_nonneg _) hB r

private lemma tendsto_ceil_exp_atTop {f : ℕ → ℕ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ ⌈exp (f n : ℝ)⌉₊) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hf M
  refine ⟨N, fun n hn ↦ ?_⟩
  have hM : (M : ℝ) ≤ (⌈exp (f n : ℝ)⌉₊ : ℝ) :=
    (Nat.cast_le.mpr (hN n hn)).trans
      (((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)).trans (Nat.le_ceil _))
  exact_mod_cast hM

/-- If `q : ℕ → ℝ` satisfies `IsSuperPolynomial (fun n : ℕ ↦ q (⌊Real.log (n : ℝ)⌋₊ + 1))`, then
for every `A > 0`, `Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|q n| / A ^ n)) Filter.atTop = ⊤`. -/
theorem liminf_abs_div_pow_eq_top_of_isSuperPolynomial_log_floor {q : ℕ → ℝ} {A : ℝ}
    (hq : IsSuperPolynomial (fun n : ℕ ↦ q (⌊log (n : ℝ)⌋₊ + 1))) (hA : 0 < A) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|q n| / A ^ n)) Filter.atTop = ⊤ := by
  rw [liminf_ofReal_eq_top_iff_tendsto_atTop]
  obtain ⟨d, _, hAd⟩ := exists_nat_pos_le_exp A
  let k : ℕ → ℕ := fun n ↦ ⌈exp ((n - 1 : ℕ) : ℝ)⌉₊
  have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop :=
    tendsto_ceil_exp_atTop (Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun _ hn ↦ by omega⟩)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((isSuperPolynomial_iff_pow.mp hq (2 * d)).comp hk_atTop)
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  obtain ⟨hlog_ge, hlog_lt⟩ := log_ceil_exp_bounds (n - 1)
  have hfloor : ⌊log (k n : ℝ)⌋₊ + 1 = n := by
    have hf : ⌊log (k n : ℝ)⌋₊ = n - 1 :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlog_ge)).mpr ⟨hlog_ge, hlog_lt⟩
    omega
  have hdn : d * n ≤ 2 * d * (n - 1) := by
    have : n ≤ 2 * (n - 1) := by omega
    nlinarith
  simp only [Function.comp_apply, hfloor]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hA n)
    (pow_le_pow_of_exp_le hA.le hAd (Nat.le_ceil _) hdn)

/-- Nonnegative specialization of `liminf_abs_div_pow_eq_top_of_isSuperPolynomial_log_floor`. -/
theorem liminf_div_pow_eq_top_of_isSuperPolynomial_log_floor {q : ℕ → ℝ} {A : ℝ}
    (hq_nonneg : ∀ n, 0 ≤ q n)
    (hq : IsSuperPolynomial (fun n : ℕ ↦ q (⌊log (n : ℝ)⌋₊ + 1))) (hA : 0 < A) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (q n / A ^ n)) Filter.atTop = ⊤ := by
  simpa only [abs_of_nonneg (hq_nonneg _)] using
    liminf_abs_div_pow_eq_top_of_isSuperPolynomial_log_floor hq hA

/-- If `q : ℝ → ℝ` is monotone on `[0, ∞)` and `fun n : ℕ ↦ q (Real.log (n : ℝ))` is
super-polynomial, then for every `A > 0`,
`Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (q (n : ℝ) / A ^ n)) Filter.atTop = ⊤`. -/
theorem liminf_div_pow_eq_top_of_monotoneOn_isSuperPolynomial_log {q : ℝ → ℝ} {A : ℝ}
    (hq_mono : MonotoneOn q (Set.Ici 0))
    (hq : IsSuperPolynomial (fun n : ℕ ↦ q (log (n : ℝ)))) (hA : 0 < A) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (q (n : ℝ) / A ^ n)) Filter.atTop = ⊤ := by
  rw [liminf_ofReal_eq_top_iff_tendsto_atTop]
  have hex_pos : ∃ x₀ : ℝ, 0 ≤ x₀ ∧ 0 < q x₀ := by
    by_contra! hle0
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (isSuperPolynomial_iff_pow.mp hq 0) (|q 0| + 1)
    let m : ℕ := max N 1
    have hlog_nn : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast le_max_right N 1)
    have hq_ge : q 0 ≤ q (log (m : ℝ)) := hq_mono le_rfl hlog_nn hlog_nn
    have habs : |q (log (m : ℝ))| ≤ |q 0| := by
      rw [abs_of_nonpos (hle0 _ hlog_nn), abs_of_nonpos (hle0 0 le_rfl)]; linarith
    have hbig := hN m (le_max_left N 1); simp only [pow_zero, div_one] at hbig; linarith
  obtain ⟨x₀, hx₀, hqx₀⟩ := hex_pos
  obtain ⟨d, _, hAd⟩ := exists_nat_pos_le_exp A
  let k : ℕ → ℕ := fun n ↦ ⌊exp (n : ℝ)⌋₊
  have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ Nat.le_floor <|
      (Nat.cast_le.mpr hn).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))⟩
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((isSuperPolynomial_iff_pow.mp hq (2 * d)).comp hk_atTop)
  filter_upwards [Filter.eventually_ge_atTop (max 2 (⌈x₀⌉₊ + 1))] with n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnx₀ : x₀ ≤ ((n - 1 : ℕ) : ℝ) := by
    have : ⌈x₀⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
    exact (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ n - 1))
  have hkn_gt : exp ((n - 1 : ℕ) : ℝ) < (k n : ℝ) := by
    have hlt1 := exp_add_one_lt_exp_succ ((n - 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast (show (n - 1) + 1 = n by omega)]
      at hlt1
    linarith [Nat.lt_floor_add_one (exp (n : ℝ))]
  have hkn_pos : 0 < (k n : ℝ) := (exp_pos _).trans hkn_gt
  have hlog_gt : ((n - 1 : ℕ) : ℝ) < log (k n : ℝ) := by
    rw [← log_exp ((n - 1 : ℕ) : ℝ)]; exact (log_lt_log_iff (exp_pos _) hkn_pos).mpr hkn_gt
  have hlog_le : log (k n : ℝ) ≤ (n : ℝ) := by
    rw [← log_exp (n : ℝ)]; exact log_le_log hkn_pos (Nat.floor_le (exp_nonneg _))
  have hlog_nn : 0 ≤ log (k n : ℝ) := hx₀.trans (hnx₀.trans hlog_gt.le)
  have hq_pos : 0 < q (log (k n : ℝ)) := hqx₀.trans_le (hq_mono hx₀ hlog_nn (hnx₀.trans hlog_gt.le))
  have hdn : d * n ≤ 2 * d * (n - 1) := by
    have : n ≤ 2 * (n - 1) := by omega
    nlinarith
  simp only [Function.comp_apply, abs_of_pos hq_pos]
  exact (div_le_div_of_nonneg_left hq_pos.le (pow_pos hA n)
    (pow_le_pow_of_exp_le hA.le hAd hkn_gt.le hdn)).trans
    (div_le_div_of_nonneg_right (hq_mono hlog_nn (Nat.cast_nonneg n) hlog_le) (pow_pos hA n).le)

/-- **Quadratic-exponential growth.** If `q : ℕ → ℝ` satisfies
`IsSuperPolynomial (fun n : ℕ ↦ q (⌊Real.sqrt (Real.log (n : ℝ))⌋₊ + 1))`, then for every `A > 0`,
`Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|q n| / A ^ (n ^ 2))) Filter.atTop = ⊤`. -/
theorem liminf_abs_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor {q : ℕ → ℝ} {A : ℝ}
    (hq : IsSuperPolynomial (fun n : ℕ ↦ q (⌊sqrt (log (n : ℝ))⌋₊ + 1))) (hA : 0 < A) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (|q n| / A ^ (n ^ 2))) Filter.atTop = ⊤ := by
  rw [liminf_ofReal_eq_top_iff_tendsto_atTop]
  obtain ⟨d, _, hAd⟩ := exists_nat_pos_le_exp A
  let k : ℕ → ℕ := fun n ↦ ⌈exp (((n - 1) ^ 2 : ℕ) : ℝ)⌉₊
  have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop :=
    tendsto_ceil_exp_atTop (Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun n hn ↦ by
      have : M ≤ n - 1 := by omega
      nlinarith⟩)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((isSuperPolynomial_iff_pow.mp hq (4 * d)).comp hk_atTop)
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hb := log_ceil_exp_bounds ((n - 1) ^ 2)
  have hlog_ge : (((n - 1) ^ 2 : ℕ) : ℝ) ≤ log (k n : ℝ) := hb.1
  have hsq_step : (((n - 1) ^ 2 : ℕ) : ℝ) + 1 ≤ ((n ^ 2 : ℕ) : ℝ) := by
    have : (n - 1) ^ 2 + 1 ≤ n ^ 2 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
      rw [Nat.add_sub_cancel_left]; nlinarith
    exact_mod_cast this
  have hsqrt_ge : ((n - 1 : ℕ) : ℝ) ≤ sqrt (log (k n : ℝ)) := by
    rw [← sqrt_sq (Nat.cast_nonneg (n - 1))]; exact sqrt_le_sqrt (by rwa [← Nat.cast_pow])
  have hsqrt_lt : sqrt (log (k n : ℝ)) < ((n - 1 : ℕ) : ℝ) + 1 := by
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast (show (n - 1) + 1 = n by omega),
      ← sqrt_sq (Nat.cast_nonneg n)]
    refine (sqrt_lt_sqrt_iff ((Nat.cast_nonneg _).trans hlog_ge)).mpr ?_
    rw [← Nat.cast_pow]; exact hb.2.trans_le hsq_step
  have hidx : ⌊sqrt (log (k n : ℝ))⌋₊ + 1 = n := by
    have hf : ⌊sqrt (log (k n : ℝ))⌋₊ = n - 1 :=
      (Nat.floor_eq_iff (sqrt_nonneg _)).mpr ⟨hsqrt_ge, hsqrt_lt⟩
    omega
  have hdn : d * n ^ 2 ≤ 4 * d * (n - 1) ^ 2 :=
    (Nat.mul_le_mul_left d (show n ^ 2 ≤ 4 * (n - 1) ^ 2 by
      have : n ≤ 2 * (n - 1) := by omega
      nlinarith)).trans_eq (by ring)
  simp only [Function.comp_apply, hidx]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hA (n ^ 2))
    (pow_le_pow_of_exp_le hA.le hAd (Nat.le_ceil _) hdn)

/-- Nonnegative specialization of
`liminf_abs_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor`. -/
theorem liminf_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor {q : ℕ → ℝ} {A : ℝ}
    (hq_nonneg : ∀ n, 0 ≤ q n)
    (hq : IsSuperPolynomial (fun n : ℕ ↦ q (⌊sqrt (log (n : ℝ))⌋₊ + 1))) (hA : 0 < A) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (q n / A ^ (n ^ 2))) Filter.atTop = ⊤ := by
  simpa only [abs_of_nonneg (hq_nonneg _)] using
    liminf_abs_div_pow_sq_eq_top_of_isSuperPolynomial_sqrt_log_floor hq hA

end SuperPolynomial

end Papers.arxiv_2104_02358

end
