module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02155.DrawDistributions

/-!
# Hypergeometric and Pólya Distributions via Conditioning Parallel Binomials

Probabilistic conditioning of parallel binomial and shifted negative binomial distributions for
Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`), covering Section 8.

## Main declarations

- **Fuzzy validity and probabilistic conditioning**:
  - `pmfValidity`: expected value `∑' x, ω x * p x` (`ω ⊨ p`) of a fuzzy predicate
    `p : X → ℝ≥0∞` under `ω : PMF X`, with `pmfValidity_le_one` and `pmfValidity_ne_top`.
  - `pmfCondPred`: updated distribution `ω|_p` assigning `(ω x * p x) / pmfValidity ω p` when
    `∀ x, p x ≤ 1` and `pmfValidity ω p ≠ 0`, with `pmfCondPred_apply`, `toReal_pmfCondPred_apply`,
    and `support_pmfCondPred`.
- **Tuple-multiset correspondence and sum predicate**:
  - `finEquivFun` and `ofFinTuple`: canonical additive equivalence `(Fin ℓ →₀ ℕ) ≃+ (Fin ℓ → ℕ)`
    identifying a tuple `(n₁, ..., n_ℓ)` with the multiset `∑ i, n i |i⟩`
    (`ofFinTuple_eq_sum_single`), preserving size (`degree_ofFinTuple`) and pointwise order
    (`ofFinTuple_le_iff`).
  - `sumPred`: indicator predicate `sum_K : (Fin ℓ → ℕ) → ℝ≥0∞` selecting tuples whose coordinates
    sum to `K`.
- **Hypergeometric distribution via parallel binomials**:
  - `validity_prodFinPMF_binomialPMF`: unconditional validity identity equating the validity of
    `sumPred K` on `⨂ i, binomialPMF (k i) r hr` to `binomialPMF (∑ i, k i) r hr K` for all
    `r ≤ 1` and `K : ℕ`.
  - `validity_prodFinPMF_binomialPMF_ne_zero_iff`, `validity_prodFinPMF_binomialPMF_ne_zero`, and
    `prodFinPMF_binomialPMF_validity_zero_endpoints`: exact non-vanishing characterization,
    interior positivity (`0 < r < 1`, `K ≤ ∑ i, k i`), and concrete endpoint witnesses (`r = 0`
    and `r = 1`).
  - `condPred_prodFinPMF_binomialPMF_apply_of_ne_zero`, `condPred_prodFinPMF_binomialPMF_apply`,
    `condPred_prodFinPMF_binomialPMF_map_ofFinTuple`, and
    `condPred_prodFinPMF_binomialPMF_example_four_six`: conditioning parallel binomials on
    `sumPred K` yields `hypergeometricPMF K (ofFinTuple k)`.
- **Pólya distribution via parallel negative binomials**:
  - `validity_prodFinPMF_negBinomialPMF`: validity identity equating the validity of `sumPred K`
    on `⨂ i, negBinomialPMF (k i) r hr0 hr1` to `negBinomialPMF (∑ i, k i) r hr0 hr1 K` for all
    `0 < r ≤ 1` and `K : ℕ`.
  - `validity_prodFinPMF_negBinomialPMF_ne_zero_iff`,
    `validity_prodFinPMF_negBinomialPMF_ne_zero`, and
    `prodFinPMF_negBinomialPMF_validity_zero_at_one`: exact non-vanishing characterization,
    interior positivity (`0 < r < 1`, `ofFinTuple k ≠ 0`, `∑ i, k i ≤ K`), and concrete `r = 1`
    vanishing witness.
  - `condPred_prodFinPMF_negBinomialPMF_apply_add_ite`,
    `condPred_prodFinPMF_negBinomialPMF_apply_add`,
    `condPred_prodFinPMF_negBinomialPMF_map_tsub`, and
    `condPred_prodFinPMF_negBinomialPMF_example_four_six`: conditioning parallel negative
    binomials on `sumPred K` at shifted tuples `k + n` yields
    `polyaPMF (K - ∑ i, k i) (ofFinTuple k)`.

## Source correspondence

- **Section 8, lines 3929--3941**:
  `pmfValidity`, `pmfValidity_le_one`, `pmfValidity_ne_top`, `pmfCondPred`,
  `pmfCondPred_apply`, `toReal_pmfCondPred_apply`, `support_pmfCondPred`.
- **Section 8, Equation `\label{SumPredEqn}` & lines 4050--4052**:
  `finEquivFun`, `ofFinTuple`, `ofFinTuple_eq_sum_single`, `sumPred`, `sumPred_le_one`.
- **Section 8, Proposition `\label{HypgeomViaBinomProp}`**:
  `validity_prodFinPMF_binomialPMF`, `validity_prodFinPMF_binomialPMF_ne_zero_iff`,
  `validity_prodFinPMF_binomialPMF_ne_zero`, `prodFinPMF_binomialPMF_validity_zero_endpoints`,
  `condPred_prodFinPMF_binomialPMF_apply_of_ne_zero`, `condPred_prodFinPMF_binomialPMF_apply`,
  `condPred_prodFinPMF_binomialPMF_map_ofFinTuple`,
  `condPred_prodFinPMF_binomialPMF_example_four_six`.
- **Section 8, Proposition `\label{PolyaViaNegbinomProp}`**:
  `validity_prodFinPMF_negBinomialPMF`, `validity_prodFinPMF_negBinomialPMF_ne_zero_iff`,
  `validity_prodFinPMF_negBinomialPMF_ne_zero`,
  `prodFinPMF_negBinomialPMF_validity_zero_at_one`,
  `condPred_prodFinPMF_negBinomialPMF_apply_add_ite`,
  `condPred_prodFinPMF_negBinomialPMF_apply_add`,
  `condPred_prodFinPMF_negBinomialPMF_map_tsub`,
  `condPred_prodFinPMF_negBinomialPMF_example_four_six`.

## Formalization Notes

- **Section 8, Proposition `\label{HypgeomViaBinomProp}` (line 3976)**: states that conditioning
  parallel binomials on `\mathsl{sum}_K` works for any `r ∈ [0, 1]`, cancelling
  `r^K (1 - r)^{(\sum_i k_i) - K}` on line 4038, whereas line 3932 defines `\omega|_p` only when
  `\omega \models p \neq 0`. While `validity_prodFinPMF_binomialPMF` holds for all `r ≤ 1` and
  `K : ℕ`, `prodFinPMF_binomialPMF_validity_zero_endpoints` shows on `ℓ = 2`, `k = ![1, 1]`,
  `K = 1` that `\omega \models \mathsl{sum}_1 = 0` at both `r = 0` and `r = 1`. Non-vanishing is
  characterized by `validity_prodFinPMF_binomialPMF_ne_zero_iff`, and the conditioned distribution
  identity is proved under `0 < r < 1` (as well as under general non-zero validity).
- **Section 8, Proposition `\label{PolyaViaNegbinomProp}` (lines 4065--4082)**: states `r ∈ [0, 1]`
  arbitrary without excluding the endpoints or an empty urn `\sum_i k_i = 0`. At `r = 0`,
  `negBinomialWeight_zero_eq_zero` shows the weights vanish everywhere whenever `k_i > 0`; at
  `r = 1`, `prodFinPMF_negBinomialPMF_validity_zero_at_one` shows on `ℓ = 2`, `k = ![1, 1]`,
  `K = 3` that `\omega \models \mathsl{sum}_3 = 0`; and
  `\polya[K - \sum_i k_i](\sum_i k_i |i\rangle)` requires a non-empty urn `ofFinTuple k ≠ 0`.
  Accordingly,
  `validity_prodFinPMF_negBinomialPMF` assumes `0 < r ≤ 1`, and the conditioning theorems assume
  `ofFinTuple k ≠ 0` and `0 < r < 1` (with exact validity characterization in
  `validity_prodFinPMF_negBinomialPMF_ne_zero_iff`).
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal Finset

noncomputable section

section Conditioning

variable {X : Type*}

/-- Expected value (fuzzy validity `ω ⊨ p`) of a predicate `p : X → ℝ≥0∞` under a discrete
probability distribution `ω : PMF X`, defined as `∑' x : X, ω x * p x`. -/
def pmfValidity (ω : PMF X) (p : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : X, ω x * p x

theorem pmfValidity_def (ω : PMF X) (p : X → ℝ≥0∞) :
    pmfValidity ω p = ∑' x : X, ω x * p x := by rfl

/-- When `p` takes values in `[0, 1]`, its validity `pmfValidity ω p` is at most `1`. -/
theorem pmfValidity_le_one {ω : PMF X} {p : X → ℝ≥0∞} (hp : ∀ x, p x ≤ 1) :
    pmfValidity ω p ≤ 1 := by
  rw [pmfValidity_def, ← ω.tsum_coe]
  exact tsum_le_tsum fun x ↦ mul_le_of_le_one_right zero_le (hp x)

/-- When `p` takes values in `[0, 1]`, its validity `pmfValidity ω p` is finite (`≠ ⊤`). -/
theorem pmfValidity_ne_top {ω : PMF X} {p : X → ℝ≥0∞} (hp : ∀ x, p x ≤ 1) :
    pmfValidity ω p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmfValidity_le_one hp)

/-- Normalization of the product weights `(ω x * p x) / pmfValidity ω p` when `∀ x, p x ≤ 1` and
`pmfValidity ω p ≠ 0`. -/
theorem hasSum_pmfCondPred {ω : PMF X} {p : X → ℝ≥0∞}
    (hp : ∀ x, p x ≤ 1) (hval : pmfValidity ω p ≠ 0) :
    HasSum (fun x : X ↦ (ω x * p x) / pmfValidity ω p) 1 := by
  simp_rw [div_eq_mul_inv]
  exact CompleteLattice.summable.hasSum_iff.mpr
    (ENNReal.tsum_mul_right.trans (ENNReal.mul_inv_cancel hval (pmfValidity_ne_top hp)))

/-- Probabilistic conditioning `ω|_p` of `ω : PMF X` on a `[0, 1]`-valued fuzzy predicate
`p : X → ℝ≥0∞` of non-zero validity `pmfValidity ω p ≠ 0`, assigning
`(ω x * p x) / pmfValidity ω p` to each `x : X`. -/
def pmfCondPred (ω : PMF X) (p : X → ℝ≥0∞) (hp : ∀ x, p x ≤ 1) (hval : pmfValidity ω p ≠ 0) :
    PMF X :=
  ⟨fun x ↦ (ω x * p x) / pmfValidity ω p, hasSum_pmfCondPred hp hval⟩

theorem pmfCondPred_def (ω : PMF X) (p : X → ℝ≥0∞) (hp : ∀ x, p x ≤ 1)
    (hval : pmfValidity ω p ≠ 0) :
    pmfCondPred ω p hp hval =
      ⟨fun x ↦ (ω x * p x) / pmfValidity ω p, hasSum_pmfCondPred hp hval⟩ := by rfl

@[simp, grind =]
theorem pmfCondPred_apply (ω : PMF X) (p : X → ℝ≥0∞) (hp : ∀ x, p x ≤ 1)
    (hval : pmfValidity ω p ≠ 0) (x : X) :
    pmfCondPred ω p hp hval x = (ω x * p x) / pmfValidity ω p := by
  rw [pmfCondPred_def]; rfl

/-- Real-valued pointwise evaluation of the conditioned distribution `pmfCondPred ω p hp hval`. -/
@[grind =]
theorem toReal_pmfCondPred_apply (ω : PMF X) (p : X → ℝ≥0∞) (hp : ∀ x, p x ≤ 1)
    (hval : pmfValidity ω p ≠ 0) (x : X) :
    (pmfCondPred ω p hp hval x).toReal =
      (ω x).toReal * (p x).toReal / (pmfValidity ω p).toReal := by
  rw [pmfCondPred_apply, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- The support of `pmfCondPred ω p hp hval` is the intersection of `ω.support` and
`Function.support p`. -/
@[simp]
theorem support_pmfCondPred (ω : PMF X) (p : X → ℝ≥0∞) (hp : ∀ x, p x ≤ 1)
    (hval : pmfValidity ω p ≠ 0) :
    (pmfCondPred ω p hp hval).support = ω.support ∩ Function.support p := by
  ext x
  simp [PMF.mem_support_iff, Function.mem_support, ENNReal.div_eq_zero_iff, pmfValidity_ne_top hp]

end Conditioning

section FinTuple

/-- Canonical additive equivalence between multisets `Fin ℓ →₀ ℕ` over `Fin ℓ` and length-`ℓ`
tuples `Fin ℓ → ℕ`. -/
def finEquivFun (ℓ : ℕ) : (Fin ℓ →₀ ℕ) ≃+ (Fin ℓ → ℕ) :=
  { Finsupp.equivFunOnFinite with
    map_add' := fun _ _ ↦ rfl }

theorem finEquivFun_def (ℓ : ℕ) :
    finEquivFun ℓ = { Finsupp.equivFunOnFinite with map_add' := fun _ _ ↦ rfl } := by rfl

@[simp, grind =]
theorem finEquivFun_apply {ℓ : ℕ} (φ : Fin ℓ →₀ ℕ) : finEquivFun ℓ φ = ⇑φ := by
  rw [finEquivFun_def]; rfl

/-- Multiset `∑ i : Fin ℓ, n i |i⟩` associated to a tuple `n : Fin ℓ → ℕ` via the inverse of
`finEquivFun ℓ`. -/
def ofFinTuple {ℓ : ℕ} (n : Fin ℓ → ℕ) : Fin ℓ →₀ ℕ := (finEquivFun ℓ).symm n

theorem ofFinTuple_def {ℓ : ℕ} (n : Fin ℓ → ℕ) : ofFinTuple n = (finEquivFun ℓ).symm n := by rfl

@[simp]
theorem finEquivFun_symm_apply {ℓ : ℕ} (n : Fin ℓ → ℕ) :
    (finEquivFun ℓ).symm n = ofFinTuple n := by rfl

@[simp, grind =]
theorem ofFinTuple_apply {ℓ : ℕ} (n : Fin ℓ → ℕ) (i : Fin ℓ) : ofFinTuple n i = n i :=
  congr_fun ((finEquivFun ℓ).apply_symm_apply n) i

@[simp]
theorem ofFinTuple_coe {ℓ : ℕ} (φ : Fin ℓ →₀ ℕ) : ofFinTuple (⇑φ) = φ :=
  (finEquivFun ℓ).symm_apply_apply φ

theorem coe_ofFinTuple {ℓ : ℕ} (n : Fin ℓ → ℕ) : ⇑(ofFinTuple n) = n :=
  (finEquivFun ℓ).apply_symm_apply n

theorem ofFinTuple_injective (ℓ : ℕ) : Function.Injective (@ofFinTuple ℓ) :=
  (finEquivFun ℓ).symm.injective

@[simp]
theorem ofFinTuple_zero (ℓ : ℕ) : ofFinTuple (0 : Fin ℓ → ℕ) = 0 := map_zero (finEquivFun ℓ).symm

theorem ofFinTuple_add {ℓ : ℕ} (m n : Fin ℓ → ℕ) :
    ofFinTuple (m + n) = ofFinTuple m + ofFinTuple n := map_add (finEquivFun ℓ).symm m n

/-- Expansion of `ofFinTuple n` as the formal multiset sum `∑ i : Fin ℓ, single i (n i)`. -/
theorem ofFinTuple_eq_sum_single {ℓ : ℕ} (n : Fin ℓ → ℕ) :
    ofFinTuple n = ∑ i : Fin ℓ, Finsupp.single i (n i) := by
  ext j; simp [Finset.sum_apply', Finsupp.single_apply]

@[simp, grind =]
theorem degree_ofFinTuple {ℓ : ℕ} (n : Fin ℓ → ℕ) : (ofFinTuple n).degree = ∑ i : Fin ℓ, n i := by
  rw [Finsupp.degree_eq_sum]; simp

@[simp]
theorem ofFinTuple_eq_zero_iff {ℓ : ℕ} {n : Fin ℓ → ℕ} : ofFinTuple n = 0 ↔ ∀ i, n i = 0 := by
  rw [← ofFinTuple_zero ℓ, (ofFinTuple_injective ℓ).eq_iff, funext_iff]; rfl

theorem ofFinTuple_ne_zero_iff_sum_pos {ℓ : ℕ} {n : Fin ℓ → ℕ} :
    ofFinTuple n ≠ 0 ↔ 0 < ∑ i : Fin ℓ, n i := by
  rw [ne_eq, ← Finsupp.degree_eq_zero_iff, degree_ofFinTuple, Nat.pos_iff_ne_zero]

@[simp]
theorem ofFinTuple_le_iff {ℓ : ℕ} {m n : Fin ℓ → ℕ} :
    ofFinTuple m ≤ ofFinTuple n ↔ ∀ i, m i ≤ n i := by
  simp [Finsupp.le_def]

end FinTuple

section SumPred

/-- Crisp `[0, 1]`-valued sum predicate `sum_K : (Fin ℓ → ℕ) → ℝ≥0∞` assigning `1` to tuples `n`
with `∑ i : Fin ℓ, n i = K` and `0` otherwise. -/
def sumPred {ℓ : ℕ} (K : ℕ) (n : Fin ℓ → ℕ) : ℝ≥0∞ :=
  if ∑ i : Fin ℓ, n i = K then 1 else 0

theorem sumPred_def {ℓ : ℕ} (K : ℕ) (n : Fin ℓ → ℕ) :
    sumPred K n = if ∑ i : Fin ℓ, n i = K then 1 else 0 := by rfl

@[simp]
theorem sumPred_apply_of_eq {ℓ : ℕ} {K : ℕ} {n : Fin ℓ → ℕ} (h : ∑ i : Fin ℓ, n i = K) :
    sumPred K n = 1 := by
  rw [sumPred_def]; exact ite_eq_left h

@[simp]
theorem sumPred_apply_of_ne {ℓ : ℕ} {K : ℕ} {n : Fin ℓ → ℕ} (h : ∑ i : Fin ℓ, n i ≠ K) :
    sumPred K n = 0 := by
  rw [sumPred_def]; exact ite_eq_right h

/-- The sum predicate `sumPred K` is bounded above by `1` on every tuple `n`. -/
theorem sumPred_le_one {ℓ : ℕ} (K : ℕ) (n : Fin ℓ → ℕ) : sumPred K n ≤ 1 := by
  rw [sumPred_def]
  split_ifs <;> simp

end SumPred

section HypergeometricViaBinomial

private lemma prodFinPMF_binomialPMF_apply {ℓ : ℕ} (k : Fin ℓ → ℕ) (r : ℝ≥0∞) (hr : r ≤ 1)
    (n : Fin ℓ → ℕ) :
    prodFinPMF (fun i ↦ binomialPMF (k i) r hr) n =
      (multisetChoose (ofFinTuple k) (ofFinTuple n) : ℝ≥0∞) *
        r ^ (∑ i : Fin ℓ, n i) * (1 - r) ^ ((∑ i : Fin ℓ, k i) - ∑ i : Fin ℓ, n i) := by
  rw [prodFinPMF_apply]
  by_cases hle : ofFinTuple n ≤ ofFinTuple k
  · have hle_pt : ∀ i, n i ≤ k i := ofFinTuple_le_iff.mp hle
    have htsub : ∑ i : Fin ℓ, (k i - n i) = (∑ i : Fin ℓ, k i) - ∑ i : Fin ℓ, n i := by
      have hadd : (∑ i : Fin ℓ, (k i - n i)) + ∑ i : Fin ℓ, n i = ∑ i : Fin ℓ, k i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_pt i)
      omega
    simp_rw [binomialPMF_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, htsub]
    rw [← Nat.cast_prod, multisetChoose_eq_prod_univ]
    simp
  · rw [multisetChoose_eq_zero_of_not_le hle, Nat.cast_zero, zero_mul, zero_mul]
    rw [ofFinTuple_le_iff, not_forall] at hle
    obtain ⟨i, hi⟩ := hle
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [binomialPMF_apply, Nat.choose_eq_zero_of_lt (not_le.mp hi), Nat.cast_zero,
      zero_mul, zero_mul]

/-- The validity of `sumPred K` in the parallel binomial product `⨂ i, binomialPMF (k i) r hr`
equals `binomialPMF (∑ i, k i) r hr K` for every `r ≤ 1` and every `K : ℕ`. -/
theorem validity_prodFinPMF_binomialPMF {ℓ : ℕ} (k : Fin ℓ → ℕ) (K : ℕ)
    (r : ℝ≥0∞) (hr : r ≤ 1) :
    pmfValidity (prodFinPMF (fun i ↦ binomialPMF (k i) r hr)) (sumPred K) =
      binomialPMF (∑ i : Fin ℓ, k i) r hr K := by
  rw [pmfValidity_def, ← (finEquivFun ℓ).toEquiv.tsum_eq]
  set υ : Fin ℓ →₀ ℕ := ofFinTuple k
  rw [tsum_eq_sum (s := drawsLeFinset K υ)]
  · have hcongr : ∑ φ ∈ drawsLeFinset K υ,
        prodFinPMF (fun i ↦ binomialPMF (k i) r hr) ((finEquivFun ℓ).toEquiv φ) *
          sumPred K ((finEquivFun ℓ).toEquiv φ) =
        ∑ φ ∈ drawsLeFinset K υ,
          (multisetChoose υ φ : ℝ≥0∞) *
            (r ^ K * (1 - r) ^ ((∑ i : Fin ℓ, k i) - K)) := by
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      have hdeg : φ.degree = K := (drawsLe_iff.mp (mem_drawsLeFinset_iff.mp hφ)).1
      have hsum : ∑ i : Fin ℓ, φ i = K := by rwa [← Finsupp.degree_eq_sum]
      change prodFinPMF (fun i ↦ binomialPMF (k i) r hr) (⇑φ) * sumPred K (⇑φ) = _
      rw [prodFinPMF_binomialPMF_apply, ofFinTuple_coe,
        sumPred_apply_of_eq hsum, mul_one, hsum, mul_assoc]
    rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, sum_drawsLeFinset_multisetChoose,
      degree_ofFinTuple, binomialPMF_apply, mul_assoc]
  · intro φ hφ
    rw [mem_drawsLeFinset_iff, drawsLe_iff] at hφ
    change prodFinPMF (fun i ↦ binomialPMF (k i) r hr) (⇑φ) * sumPred K (⇑φ) = 0
    by_cases hsum : ∑ i : Fin ℓ, φ i = K
    · have hdeg : φ.degree = K := by rwa [Finsupp.degree_eq_sum]
      have hnotle : ¬ φ ≤ υ := fun hle ↦ hφ ⟨hdeg, hle⟩
      rw [prodFinPMF_binomialPMF_apply, ofFinTuple_coe,
        multisetChoose_eq_zero_of_not_le hnotle]
      simp
    · rw [sumPred_apply_of_ne hsum, mul_zero]

/-- Exact characterization of when the conditioning predicate `sumPred K` has non-zero validity in
the parallel binomial product `⨂ i, binomialPMF (k i) r hr`. -/
theorem validity_prodFinPMF_binomialPMF_ne_zero_iff {ℓ : ℕ} (k : Fin ℓ → ℕ) (K : ℕ)
    (r : ℝ≥0∞) (hr : r ≤ 1) :
    pmfValidity (prodFinPMF (fun i ↦ binomialPMF (k i) r hr)) (sumPred K) ≠ 0 ↔
      K ≤ ∑ i : Fin ℓ, k i ∧ (K = 0 ∨ 0 < r) ∧ (K = ∑ i : Fin ℓ, k i ∨ r < 1) := by
  rw [validity_prodFinPMF_binomialPMF, binomialPMF_apply]
  set N := ∑ i : Fin ℓ, k i
  simp only [ne_eq, mul_eq_zero, Nat.cast_eq_zero, Nat.choose_eq_zero_iff, pow_eq_zero_iff',
    not_or, not_lt]
  refine ⟨fun ⟨⟨hK, hrK⟩, h1r⟩ ↦ ⟨hK, ?_, ?_⟩, fun ⟨hK, hrK, h1r⟩ ↦ ⟨⟨hK, ?_⟩, ?_⟩⟩
  · exact or_iff_not_imp_left.mpr fun hK0 ↦ pos_iff_ne_zero.mpr fun hr0 ↦ hrK ⟨hr0, hK0⟩
  · exact or_iff_not_imp_left.mpr fun hKN ↦
      tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr fun hsub0 ↦ h1r ⟨hsub0, by omega⟩)
  · rintro ⟨rfl, hK0⟩
    exact hrK.elim hK0 (lt_irrefl 0)
  · rintro ⟨hsub0, hNK⟩
    rcases h1r with rfl | hr1
    · exact hNK (Nat.sub_self N)
    · exact (tsub_pos_of_lt hr1).ne' hsub0

/-- For any draw size `K ≤ ∑ i, k i` and strict interior parameter `0 < r < 1`, the validity of
`sumPred K` in `⨂ i, binomialPMF (k i) r hr1.le` is strictly non-zero. -/
theorem validity_prodFinPMF_binomialPMF_ne_zero {ℓ : ℕ} (k : Fin ℓ → ℕ) {K : ℕ}
    (hK : K ≤ ∑ i : Fin ℓ, k i) {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    pmfValidity (prodFinPMF (fun i ↦ binomialPMF (k i) r hr1.le)) (sumPred K) ≠ 0 :=
  (validity_prodFinPMF_binomialPMF_ne_zero_iff k K r hr1.le).mpr ⟨hK, Or.inr hr0, Or.inr hr1⟩

/-- Concrete two-component counterexample (`ℓ = 2`, `k = ![1, 1]`, `K = 1 ≤ ∑ i, k i = 2`)
demonstrating that the validity of `sumPred 1` in `⨂ i, binomialPMF (k i) r _` vanishes at both
endpoints `r = 0` and `r = 1`. -/
theorem prodFinPMF_binomialPMF_validity_zero_endpoints :
    let k : Fin 2 → ℕ := ![1, 1]
    1 ≤ ∑ i : Fin 2, k i ∧
      pmfValidity (prodFinPMF (fun i ↦ binomialPMF (k i) 0 zero_le_one)) (sumPred 1) = 0 ∧
      pmfValidity (prodFinPMF (fun i ↦ binomialPMF (k i) 1 le_rfl)) (sumPred 1) = 0 := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · rw [validity_prodFinPMF_binomialPMF, binomialPMF_apply]
    simp
  · rw [validity_prodFinPMF_binomialPMF, binomialPMF_apply, Fin.sum_univ_two]
    simp

/-- Whenever `sumPred K` has non-zero validity in `⨂ i, binomialPMF (k i) r hr` (with `r ≤ 1` and
`K ≤ ∑ i, k i`), conditioning on `sumPred K` evaluates at `n : Fin ℓ → ℕ` to the multivariate
hypergeometric probability of `ofFinTuple n` from the urn `ofFinTuple k`. -/
theorem condPred_prodFinPMF_binomialPMF_apply_of_ne_zero {ℓ : ℕ} (k : Fin ℓ → ℕ) {K : ℕ}
    (hK : K ≤ ∑ i : Fin ℓ, k i) {r : ℝ≥0∞} (hr : r ≤ 1)
    (hval : pmfValidity (prodFinPMF (fun i ↦ binomialPMF (k i) r hr)) (sumPred K) ≠ 0)
    (n : Fin ℓ → ℕ) :
    pmfCondPred (prodFinPMF (fun i ↦ binomialPMF (k i) r hr)) (sumPred K)
        (sumPred_le_one K) hval n =
      hypergeometricPMF K (ofFinTuple k) (by simpa using hK) (ofFinTuple n) := by
  rw [pmfCondPred_apply, validity_prodFinPMF_binomialPMF, binomialPMF_apply,
    hypergeometricPMF_apply]
  simp_rw [degree_ofFinTuple]
  set c : ℝ≥0∞ := r ^ K * (1 - r) ^ ((∑ i : Fin ℓ, k i) - K)
  have hval' : ((∑ i : Fin ℓ, k i).choose K : ℝ≥0∞) * c ≠ 0 := by
    rwa [validity_prodFinPMF_binomialPMF, binomialPMF_apply, mul_assoc] at hval
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hval'
  have hc_top : c ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hr)) ?_
    exact ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  by_cases hsum : ∑ i : Fin ℓ, n i = K
  · rw [sumPred_apply_of_eq hsum, mul_one, ite_eq_left hsum, prodFinPMF_binomialPMF_apply, hsum,
      mul_assoc, mul_assoc]
    exact ENNReal.mul_div_mul_right _ _ hc0 hc_top
  · rw [sumPred_apply_of_ne hsum, mul_zero, ENNReal.zero_div, ite_eq_right hsum]

/-- Pointwise evaluation of parallel binomials conditioned on `sumPred K` for `K ≤ ∑ i, k i` and
`0 < r < 1`, recovering `hypergeometricPMF K (ofFinTuple k)` on `ofFinTuple n`. -/
theorem condPred_prodFinPMF_binomialPMF_apply {ℓ : ℕ} (k : Fin ℓ → ℕ) {K : ℕ}
    (hK : K ≤ ∑ i : Fin ℓ, k i) {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) (n : Fin ℓ → ℕ) :
    pmfCondPred (prodFinPMF (fun i ↦ binomialPMF (k i) r hr1.le)) (sumPred K)
        (sumPred_le_one K) (validity_prodFinPMF_binomialPMF_ne_zero k hK hr0 hr1) n =
      hypergeometricPMF K (ofFinTuple k) (by simpa using hK) (ofFinTuple n) :=
  condPred_prodFinPMF_binomialPMF_apply_of_ne_zero k hK hr1.le _ n

/-- Pushing forward the `sumPred K`-conditioned parallel binomial product along `ofFinTuple` yields
`hypergeometricPMF K (ofFinTuple k)` for `K ≤ ∑ i, k i` and `0 < r < 1`. -/
theorem condPred_prodFinPMF_binomialPMF_map_ofFinTuple {ℓ : ℕ} (k : Fin ℓ → ℕ) {K : ℕ}
    (hK : K ≤ ∑ i : Fin ℓ, k i) {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    (pmfCondPred (prodFinPMF (fun i ↦ binomialPMF (k i) r hr1.le)) (sumPred K)
        (sumPred_le_one K) (validity_prodFinPMF_binomialPMF_ne_zero k hK hr0 hr1)).map
        ofFinTuple =
      hypergeometricPMF K (ofFinTuple k) (by simpa using hK) := by
  classical
  ext φ
  rw [PMF.map_apply, tsum_eq_single (⇑φ)]
  · rw [ite_eq_left (ofFinTuple_coe φ).symm,
      condPred_prodFinPMF_binomialPMF_apply k hK hr0 hr1, ofFinTuple_coe]
  · intro n hn
    refine ite_eq_right fun h ↦ hn ?_
    simpa [coe_ofFinTuple] using congr_arg DFunLike.coe h.symm

/-- Non-degenerate two-colour benchmark (`k = ![4, 6]`, `K = 3`, `r = 1 / 2`) verifying that
conditioning `binomialPMF 4 (1 / 2) _ ⊗ binomialPMF 6 (1 / 2) _` on `sumPred 3` yields probability
`3 / 10` at `![2, 1]`. -/
theorem condPred_prodFinPMF_binomialPMF_example_four_six :
    let k : Fin 2 → ℕ := ![4, 6]
    pmfCondPred (prodFinPMF (fun i ↦ binomialPMF (k i) (1 / 2) (by norm_num))) (sumPred 3)
        (sumPred_le_one 3) (validity_prodFinPMF_binomialPMF_ne_zero k (by decide)
          (by norm_num) (by norm_num)) ![2, 1] = 3 / 10 := by
  dsimp only
  rw [condPred_prodFinPMF_binomialPMF_apply _ (by decide) (by norm_num) (by norm_num)]
  have hk : ofFinTuple (![4, 6] : Fin 2 → ℕ) = Finsupp.single 0 4 + Finsupp.single 1 6 := by
    ext i; fin_cases i <;> simp
  have hn : ofFinTuple (![2, 1] : Fin 2 → ℕ) = Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  simpa only [hk, hn] using hypergeometricPMF_example_four_six.2.1

end HypergeometricViaBinomial

section PolyaViaNegBinomial

private lemma prod_multichoose_eq_ite {ℓ : ℕ} (k n : Fin ℓ → ℕ)
    [Decidable ((ofFinTuple n).support ⊆ (ofFinTuple k).support)] :
    (∏ i : Fin ℓ, (k i).multichoose (n i)) =
      if (ofFinTuple n).support ⊆ (ofFinTuple k).support then
        multisetMultichoose (ofFinTuple k) (ofFinTuple n)
      else 0 := by
  split_ifs with hsub
  · rw [multisetMultichoose_def]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hki : k i = 0 := by simpa using Finsupp.notMem_support_iff.mp hi
    have hni : n i = 0 := by
      simpa using Finsupp.notMem_support_iff.mp (fun h ↦ hi (hsub h))
    simp [hki, hni]
  · obtain ⟨i, hi_n, hi_k⟩ := Finset.not_subset.mp hsub
    have hki : k i = 0 := by simpa using Finsupp.notMem_support_iff.mp hi_k
    have hni : n i ≠ 0 := by simpa using Finsupp.mem_support_iff.mp hi_n
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hni
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hki, hm]

private lemma prodFinPMF_negBinomialPMF_apply_add {ℓ : ℕ} (k n : Fin ℓ → ℕ)
    (r : ℝ≥0∞) (hr0 : 0 < r) (hr1 : r ≤ 1)
    [Decidable ((ofFinTuple n).support ⊆ (ofFinTuple k).support)] :
    prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1) (fun i ↦ k i + n i) =
      (if (ofFinTuple n).support ⊆ (ofFinTuple k).support then
        (multisetMultichoose (ofFinTuple k) (ofFinTuple n) : ℝ≥0∞)
      else 0) * r ^ (∑ i : Fin ℓ, k i) * (1 - r) ^ (∑ i : Fin ℓ, n i) := by
  rw [prodFinPMF_apply]
  simp_rw [negBinomialPMF_apply_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← Nat.cast_prod, prod_multichoose_eq_ite]
  split_ifs <;> simp

private lemma prodFinPMF_negBinomialPMF_eq_zero_of_not_le {ℓ : ℕ} {k m : Fin ℓ → ℕ}
    (h : ¬ ∀ i, k i ≤ m i) (r : ℝ≥0∞) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1) m = 0 := by
  rw [not_forall] at h
  obtain ⟨i, hi⟩ := h
  rw [prodFinPMF_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (negBinomialPMF_apply_of_lt (not_le.mp hi) r hr0 hr1)

/-- The validity of `sumPred K` in the parallel negative binomial product
`⨂ i, negBinomialPMF (k i) r hr0 hr1` equals `negBinomialPMF (∑ i, k i) r hr0 hr1 K` for every
`0 < r ≤ 1` and every `K : ℕ`. -/
theorem validity_prodFinPMF_negBinomialPMF {ℓ : ℕ} (k : Fin ℓ → ℕ) (K : ℕ)
    (r : ℝ≥0∞) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    pmfValidity (prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1)) (sumPred K) =
      negBinomialPMF (∑ i : Fin ℓ, k i) r hr0 hr1 K := by
  classical
  set M := ∑ i : Fin ℓ, k i
  by_cases hMK : M ≤ K
  · set D := K - M
    have hK_eq : K = M + D := (Nat.add_sub_of_le hMK).symm
    set υ : Fin ℓ →₀ ℕ := ofFinTuple k
    by_cases hυ : υ = 0
    · have hk0 : ∀ i, k i = 0 := ofFinTuple_eq_zero_iff.mp hυ
      have hM0 : M = 0 := Finset.sum_eq_zero fun i _ ↦ hk0 i
      rcases eq_or_ne K 0 with rfl | hK0
      · have hnb0 : negBinomialPMF 0 r hr0 hr1 0 = 1 := by
          simpa using negBinomialPMF_apply_add 0 0 r hr0 hr1
        rw [pmfValidity_def, tsum_eq_single 0]
        · simp [M, hM0, hk0, hnb0, prodFinPMF_apply]
        · intro m hm
          refine (congr_arg _ (sumPred_apply_of_ne fun hsum0 ↦ hm ?_)).trans (mul_zero _)
          ext i; exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK0
        rw [pmfValidity_def, show negBinomialPMF M r hr0 hr1 (d + 1) = 0 by
          rw [hM0, ← zero_add (d + 1), negBinomialPMF_apply_add]; simp]
        refine (tsum_congr fun m ↦ ?_).trans tsum_zero
        by_cases hsum : ∑ i : Fin ℓ, m i = d + 1
        · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, m i ≠ 0)
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
          have hp0 : prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1) m = 0 :=
            (prodFinPMF_apply _ m).trans <| Finset.prod_eq_zero (Finset.mem_univ i) <| by
              rw [hk0 i, hj, Nat.succ_eq_add_one, ← zero_add (j + 1), negBinomialPMF_apply_add]
              simp
          rw [hp0, zero_mul]
        · rw [sumPred_apply_of_ne hsum, mul_zero]
    · have hinj : Function.Injective (fun φ : Fin ℓ →₀ ℕ ↦ fun i ↦ k i + φ i) :=
        fun ⦃_ _⦄ h ↦ Finsupp.ext fun i ↦ add_left_cancel (congr_fun h i)
      let emb : (Fin ℓ →₀ ℕ) ↪ (Fin ℓ → ℕ) := ⟨fun φ i ↦ k i + φ i, hinj⟩
      rw [pmfValidity_def, tsum_eq_sum (s := (drawsSupp υ.support D).map emb)]
      · rw [Finset.sum_map]
        have hcongr : ∑ φ ∈ drawsSupp υ.support D,
            prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1) (emb φ) * sumPred K (emb φ) =
          ∑ φ ∈ drawsSupp υ.support D,
            (multisetMultichoose υ φ : ℝ≥0∞) * (r ^ M * (1 - r) ^ D) := by
          refine Finset.sum_congr rfl fun φ hφ ↦ ?_
          obtain ⟨hsub, hdeg⟩ := mem_drawsSupp_iff.mp hφ
          have hsum_φ : ∑ i : Fin ℓ, φ i = D := by rwa [← Finsupp.degree_eq_sum]
          have hsum_emb : ∑ i : Fin ℓ, emb φ i = K := by
            change ∑ i : Fin ℓ, (k i + φ i) = K
            rw [Finset.sum_add_distrib, hsum_φ, ← hK_eq]
          rw [sumPred_apply_of_eq hsum_emb, mul_one]
          change prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1) (fun i ↦ k i + φ i) = _
          rw [prodFinPMF_negBinomialPMF_apply_add, ofFinTuple_coe, ite_eq_left hsub,
            hsum_φ, mul_assoc]
        rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, sum_drawsSupp_multisetMultichoose hυ,
          degree_ofFinTuple, hK_eq, negBinomialPMF_apply_add, mul_assoc]
      · intro m hm
        by_cases hsum : ∑ i : Fin ℓ, m i = K
        · by_cases hle : ∀ i, k i ≤ m i
          · set n : Fin ℓ → ℕ := fun i ↦ m i - k i
            have hm_eq : m = fun i ↦ k i + n i := funext fun i ↦ (Nat.add_sub_of_le (hle i)).symm
            have hn_sum : ∑ i : Fin ℓ, n i = D := by
              have h1 : M + ∑ i : Fin ℓ, n i = K := by
                rw [← Finset.sum_add_distrib, ← hsum]
                exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hle i)
              omega
            have hnot_sub : ¬ (ofFinTuple n).support ⊆ υ.support := by
              intro hsub
              apply hm
              rw [Finset.mem_map]
              refine ⟨ofFinTuple n, mem_drawsSupp_iff.mpr
                ⟨hsub, by simp [hn_sum]⟩, ?_⟩
              funext i
              change k i + ofFinTuple n i = m i
              rw [ofFinTuple_apply, hm_eq]
            rw [hm_eq, prodFinPMF_negBinomialPMF_apply_add, ite_eq_right hnot_sub]
            simp
          · rw [prodFinPMF_negBinomialPMF_eq_zero_of_not_le hle, zero_mul]
        · rw [sumPred_apply_of_ne hsum, mul_zero]
  · have hlt : K < M := not_le.mp hMK
    rw [negBinomialPMF_apply_of_lt hlt, pmfValidity_def]
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    by_cases hsum : ∑ i : Fin ℓ, m i = K
    · have hnotle : ¬ ∀ i, k i ≤ m i := fun hle ↦ by
        have hM_le : M ≤ ∑ i : Fin ℓ, m i := Finset.sum_le_sum fun i _ ↦ hle i
        omega
      rw [prodFinPMF_negBinomialPMF_eq_zero_of_not_le hnotle, zero_mul]
    · rw [sumPred_apply_of_ne hsum, mul_zero]

/-- Exact characterization of when `sumPred K` has non-zero validity in the parallel negative
binomial product `⨂ i, negBinomialPMF (k i) r hr0 hr1` for `0 < r ≤ 1`. -/
theorem validity_prodFinPMF_negBinomialPMF_ne_zero_iff {ℓ : ℕ} (k : Fin ℓ → ℕ) (K : ℕ)
    (r : ℝ≥0∞) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    pmfValidity (prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1)) (sumPred K) ≠ 0 ↔
      ∑ i : Fin ℓ, k i ≤ K ∧
        (K = ∑ i : Fin ℓ, k i ∨ (ofFinTuple k ≠ 0 ∧ r < 1)) := by
  rw [validity_prodFinPMF_negBinomialPMF, negBinomialPMF_apply, ofFinTuple_ne_zero_iff_sum_pos]
  set M := ∑ i : Fin ℓ, k i
  by_cases hMK : M ≤ K
  · rw [ite_eq_left hMK]
    simp only [hMK, true_and, ne_eq, mul_eq_zero, Nat.cast_eq_zero, pow_eq_zero_iff', not_or]
    have hr_pow : ¬ (r = 0 ∧ M ≠ 0) := fun ⟨hr_eq, _⟩ ↦ hr0.ne' hr_eq
    simp only [hr_pow, not_false_eq_true, and_true]
    rcases eq_or_lt_of_le hMK with rfl | hlt
    · simp
    · have hKM_ne : K - M ≠ 0 := by omega
      have hKM_neq : K ≠ M := hlt.ne'
      simp only [hKM_neq, false_or, hKM_ne, not_false_eq_true, and_true]
      refine and_congr ?_ ⟨fun h ↦ tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr h),
        fun h ↦ (tsub_pos_of_lt h).ne'⟩
      rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        simp [← hM0]
      · simp only [hMpos, iff_true]
        rw [Nat.multichoose_eq]
        exact (Nat.choose_pos (by omega)).ne'
  · rw [ite_eq_right hMK]
    simp [hMK]

/-- For a non-empty urn `ofFinTuple k ≠ 0`, threshold `∑ i, k i ≤ K`, and interior parameter
`0 < r < 1`, the validity of `sumPred K` in `⨂ i, negBinomialPMF (k i) r hr0 hr1.le` is strictly
non-zero. -/
theorem validity_prodFinPMF_negBinomialPMF_ne_zero {ℓ : ℕ} {k : Fin ℓ → ℕ}
    (hurn : ofFinTuple k ≠ 0) {K : ℕ} (hK : ∑ i : Fin ℓ, k i ≤ K)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    pmfValidity (prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1.le)) (sumPred K) ≠ 0 :=
  (validity_prodFinPMF_negBinomialPMF_ne_zero_iff k K r hr0 hr1.le).mpr
    ⟨hK, Or.inr ⟨hurn, hr1⟩⟩

/-- Concrete two-component counterexample (`ℓ = 2`, `k = ![1, 1]`, `K = 3 ≥ ∑ i, k i = 2`)
demonstrating that at `r = 1`, the parallel negative binomial product assigns validity `0` to
`sumPred 3`. -/
theorem prodFinPMF_negBinomialPMF_validity_zero_at_one :
    let k : Fin 2 → ℕ := ![1, 1]
    ofFinTuple k ≠ 0 ∧ ∑ i : Fin 2, k i ≤ 3 ∧
      pmfValidity (prodFinPMF (fun i ↦ negBinomialPMF (k i) 1 zero_lt_one le_rfl))
        (sumPred 3) = 0 := by
  dsimp only
  refine ⟨by rw [ofFinTuple_ne_zero_iff_sum_pos]; decide, by decide, ?_⟩
  rw [validity_prodFinPMF_negBinomialPMF, Fin.sum_univ_two]
  change negBinomialPMF (2 : ℕ) 1 zero_lt_one le_rfl (2 + 1) = 0
  rw [negBinomialPMF_apply_add]
  simp

/-- Pointwise evaluation of parallel negative binomials conditioned on `sumPred K` at a shifted
tuple `fun i ↦ k i + n i` for `ofFinTuple k ≠ 0`, `∑ i, k i ≤ K`, and `0 < r < 1`, recovering
`polyaPMF (K - ∑ i, k i) (ofFinTuple k) hurn (ofFinTuple n)`. -/
theorem condPred_prodFinPMF_negBinomialPMF_apply_add {ℓ : ℕ} {k : Fin ℓ → ℕ}
    (hurn : ofFinTuple k ≠ 0) {K : ℕ} (hK : ∑ i : Fin ℓ, k i ≤ K)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) (n : Fin ℓ → ℕ) :
    pmfCondPred (prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1.le)) (sumPred K)
        (sumPred_le_one K) (validity_prodFinPMF_negBinomialPMF_ne_zero hurn hK hr0 hr1)
        (fun i ↦ k i + n i) =
      polyaPMF (K - ∑ i : Fin ℓ, k i) (ofFinTuple k) hurn (ofFinTuple n) := by
  classical
  set M := ∑ i : Fin ℓ, k i
  set D := K - M
  have hK_eq : K = M + D := (Nat.add_sub_of_le hK).symm
  rw [pmfCondPred_apply, validity_prodFinPMF_negBinomialPMF, polyaPMF_apply_subset]
  simp_rw [degree_ofFinTuple]
  change (prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1.le) (fun i ↦ k i + n i) *
      sumPred K (fun i ↦ k i + n i)) / negBinomialPMF M r hr0 hr1.le K = _
  rw [hK_eq, negBinomialPMF_apply_add]
  by_cases hsum : ∑ i : Fin ℓ, (k i + n i) = M + D
  · have hn_sum : ∑ i : Fin ℓ, n i = D := by
      rw [Finset.sum_add_distrib] at hsum
      omega
    rw [sumPred_apply_of_eq hsum, mul_one, prodFinPMF_negBinomialPMF_apply_add]
    simp only [hn_sum, and_true]
    set c : ℝ≥0∞ := r ^ M * (1 - r) ^ D
    have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero M hr0.ne')
      (pow_ne_zero D (tsub_pos_of_lt hr1).ne')
    have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ne_top_of_lt (hr1.trans ENNReal.one_lt_top)))
      (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
    split_ifs with hsub
    · rw [mul_assoc, mul_assoc]
      exact ENNReal.mul_div_mul_right _ _ hc0 hc_top
    · simp
  · have hn_ne : ∑ i : Fin ℓ, n i ≠ D := by
      intro hn_eq
      apply hsum
      rw [Finset.sum_add_distrib, hn_eq]
    have hnot : ¬ ((ofFinTuple n).support ⊆ (ofFinTuple k).support ∧
        ∑ i : Fin ℓ, n i = D) := fun h ↦ hn_ne h.2
    rw [sumPred_apply_of_ne hsum, mul_zero, ENNReal.zero_div, ite_eq_right hnot]

/-- Explicit case-split formulation of parallel negative binomial conditioning on `sumPred K` at
`fun i ↦ k i + n i`, matching the piecewise source statement (`= polyaPMF ...` when
`∑ i, (k i + n i) = K` and `0` otherwise). -/
theorem condPred_prodFinPMF_negBinomialPMF_apply_add_ite {ℓ : ℕ} {k : Fin ℓ → ℕ}
    (hurn : ofFinTuple k ≠ 0) {K : ℕ} (hK : ∑ i : Fin ℓ, k i ≤ K)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) (n : Fin ℓ → ℕ) :
    pmfCondPred (prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1.le)) (sumPred K)
        (sumPred_le_one K) (validity_prodFinPMF_negBinomialPMF_ne_zero hurn hK hr0 hr1)
        (fun i ↦ k i + n i) =
      if ∑ i : Fin ℓ, (k i + n i) = K then
        polyaPMF (K - ∑ i : Fin ℓ, k i) (ofFinTuple k) hurn (ofFinTuple n)
      else 0 := by
  rw [condPred_prodFinPMF_negBinomialPMF_apply_add hurn hK hr0 hr1]
  split_ifs with hsum
  · rfl
  · rw [polyaPMF_apply, degree_ofFinTuple]
    refine ite_eq_right fun ⟨_, hdeg⟩ ↦ hsum ?_
    rw [Finset.sum_add_distrib, hdeg]
    omega

/-- Pushing forward the `sumPred K`-conditioned parallel negative binomial distribution along
`fun m ↦ ofFinTuple (fun i ↦ m i - k i)` yields the multivariate Pólya distribution
`polyaPMF (K - ∑ i, k i) (ofFinTuple k) hurn`. -/
theorem condPred_prodFinPMF_negBinomialPMF_map_tsub {ℓ : ℕ} {k : Fin ℓ → ℕ}
    (hurn : ofFinTuple k ≠ 0) {K : ℕ} (hK : ∑ i : Fin ℓ, k i ≤ K)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    (pmfCondPred (prodFinPMF (fun i ↦ negBinomialPMF (k i) r hr0 hr1.le)) (sumPred K)
        (sumPred_le_one K) (validity_prodFinPMF_negBinomialPMF_ne_zero hurn hK hr0 hr1)).map
        (fun m ↦ ofFinTuple (fun i ↦ m i - k i)) =
      polyaPMF (K - ∑ i : Fin ℓ, k i) (ofFinTuple k) hurn := by
  classical
  ext φ
  rw [PMF.map_apply, tsum_eq_single (fun i ↦ k i + φ i)]
  · have hsub : (fun i ↦ k i + φ i - k i) = ⇑φ := funext fun i ↦ Nat.add_sub_cancel_left (k i) _
    rw [hsub, ite_eq_left (ofFinTuple_coe φ).symm,
      condPred_prodFinPMF_negBinomialPMF_apply_add hurn hK hr0 hr1, ofFinTuple_coe]
  · intro m hm
    by_cases hle : ∀ i, k i ≤ m i
    · refine ite_eq_right fun hφ ↦ hm ?_
      have hco := congr_arg DFunLike.coe hφ
      rw [coe_ofFinTuple] at hco
      funext i
      have hi : φ i = m i - k i := congr_fun hco i
      have hlei := hle i
      omega
    · split_ifs
      · rw [pmfCondPred_apply, prodFinPMF_negBinomialPMF_eq_zero_of_not_le hle, zero_mul,
          ENNReal.zero_div]
      · rfl

/-- Non-degenerate two-colour benchmark (`k = ![4, 6]`, `K = 13`, `r = 1 / 2`) verifying that
conditioning `negBinomialPMF 4 (1 / 2) _ _ ⊗ negBinomialPMF 6 (1 / 2) _ _` on `sumPred 13` at the
shifted tuple `fun i ↦ k i + ![2, 1] i` yields probability `3 / 11`. -/
theorem condPred_prodFinPMF_negBinomialPMF_example_four_six :
    let k : Fin 2 → ℕ := ![4, 6]
    let hurn : ofFinTuple k ≠ 0 := by
      rw [ofFinTuple_ne_zero_iff_sum_pos]; decide
    pmfCondPred (prodFinPMF (fun i ↦ negBinomialPMF (k i) (1 / 2) (by norm_num) (by norm_num)))
        (sumPred 13) (sumPred_le_one 13)
        (validity_prodFinPMF_negBinomialPMF_ne_zero hurn (by decide) (by norm_num) (by norm_num))
        (fun i ↦ k i + (![2, 1] : Fin 2 → ℕ) i) = 3 / 11 := by
  have hurn : ofFinTuple (![4, 6] : Fin 2 → ℕ) ≠ 0 := by
    rw [ofFinTuple_ne_zero_iff_sum_pos]; decide
  dsimp only
  rw [condPred_prodFinPMF_negBinomialPMF_apply_add hurn (by decide) (by norm_num) (by norm_num)]
  have hsum_k : (13 : ℕ) - ∑ i : Fin 2, (![4, 6] : Fin 2 → ℕ) i = 3 := by decide
  have hk : ofFinTuple (![4, 6] : Fin 2 → ℕ) = Finsupp.single 0 4 + Finsupp.single 1 6 := by
    ext i; fin_cases i <;> simp
  have hn : ofFinTuple (![2, 1] : Fin 2 → ℕ) = Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  simpa only [hsum_k, hk, hn] using polyaPMF_example_four_six.2.1

end PolyaViaNegBinomial

end

end Papers.arxiv_2110_02155
