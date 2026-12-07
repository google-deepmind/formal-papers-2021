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

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2110_02155.MultisetDraws
public import Papers.arxiv_2110_02155.ProductAndMMO

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Analytic.Binomial

/-!
# Multinomial, Binomial, and Negative Binomial Draw Distributions

Prefix multiset accumulation, multinomial and binomial distributions, Pascal-rule erratum
verification, and the shifted negative binomial distribution for Bart Jacobs, *Urns & Tubes*
(`arXiv:2110.02155v2`), covering Section 3.1, Section 4.1, and the
negative binomial distribution of Section 8.

## Main declarations

- **Pascal's rule discrepancy check**:
  - `pascal_rule_errata_counterexample`: concrete counterexample `(n, m) = (3, 1)` to the
    printed right-hand lower index alongside `n.choose m + n.choose (m + 1) =
    (n + 1).choose (m + 1)`.
- **Prefix accumulation**:
  - `accPrefix`: multiset accumulated by the strict prefix `(v 0, ..., v (i - 1))` of a tuple
    `v : Fin K → X` at `i : Fin K`, with `degree_accPrefix`, `accPrefix_cons_succ`,
    `accPrefix_castSucc_snoc`, `accPrefix_last_snoc`, `accPrefix_le_acc`,
    `tsub_accPrefix_ne_zero`, and `add_accPrefix_ne_zero`.
- **Multinomial and binomial distributions**:
  - `multinomialPMF`: `K`-draw multinomial distribution on `X →₀ ℕ` pushed forward from
    `iidPMF K ω` along `acc`, with `multinomialPMF_apply_eq_sum_accFiber_iidPMF`,
    `multinomialPMF_apply_eq_sum_accFiber`, `multinomialPMF_apply`,
    `multinomialPMF_apply_fintype`, `multinomialPMF_mapDomain`, and benchmark
    `multinomialPMF_example_three`.
  - `binaryPMF` and `binomialPMF`: two-point distribution on `Fin 2` and induced binomial
    distribution on `ℕ`, with `binomialPMF_apply`, `binomialPMF_apply_eq_multinomialPMF`,
    `binomialPMF_eq_map_multinomialPMF`, `toMeasure_binomialPMF_eq_binomial`, and
    `binomialPMF_eq_toPMF_binomial` linking to Mathlib's `ProbabilityTheory.binomial`.
- **Shifted negative binomial distribution**:
  - `negBinomialPMF`: countably supported distribution on `{m, m + 1, ...} ⊆ ℕ` with mass
    `m.multichoose i * s ^ m * (1 - s) ^ i` at `m + i`, together with
    `negBinomialPMF_apply_add`, `negBinomialPMF_apply_of_lt`, `negBinomialPMF_apply`, and
    `negBinomialWeight_zero_eq_zero`.

## Source correspondence

- **Section 3.1**:
  `pascal_rule_errata_counterexample`.
- **Section 4.1**:
  `multinomialPMF`, `multinomialPMF_apply`, `multinomialPMF_apply_fintype`,
  `multinomialPMF_apply_eq_sum_accFiber_iidPMF`, `multinomialPMF_apply_eq_sum_accFiber`,
  `multinomialPMF_mapDomain`, `multinomialPMF_example_three`, `binaryPMF`, `binomialPMF`,
  `binomialPMF_apply`, `binomialPMF_apply_eq_multinomialPMF`,
  `binomialPMF_eq_map_multinomialPMF`, `toMeasure_binomialPMF_eq_binomial`,
  `binomialPMF_eq_toPMF_binomial`.
- **Section 8**:
  `negBinomialPMF`, `negBinomialPMF_apply_add`, `negBinomialPMF_apply_of_lt`,
  `negBinomialPMF_apply`, `negBinomialWeight_zero_eq_zero`.

## Formalization Notes

- **Section 3.1, display `\label{PascalRuleEqn}`**: writes
  `\binom{n}{m} + \binom{n}{m+1} = \binom{n+1}{m}` with lower index `m` on the right-hand side
  in place of `m + 1`. `pascal_rule_errata_counterexample` records `(n, m) = (3, 1)` (`3 + 3 ≠ 4`)
  alongside the standard identity `n.choose m + n.choose (m + 1) = (n + 1).choose (m + 1)`.
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal NNReal Finset

section PascalErratum

/-- Concrete `(n, m) = (3, 1)` witness showing `3.choose 1 + 3.choose 2 ≠ 4.choose 1`, paired with
Pascal's identity `n.choose m + n.choose (m + 1) = (n + 1).choose (m + 1)`. -/
theorem pascal_rule_errata_counterexample :
    Nat.choose 3 1 + Nat.choose 3 2 ≠ Nat.choose 4 1 ∧
      ∀ n m : ℕ, n.choose m + n.choose (m + 1) = (n + 1).choose (m + 1) :=
  ⟨by decide, fun n m ↦ (Nat.choose_succ_succ n m).symm⟩

end PascalErratum

noncomputable section

section AccPrefix

variable {X : Type*}

/-- Prefix accumulator of a length-`K` tuple `v` up to index `i : Fin K`, forming the multiset of
the first `i.1` entries `v 0, ..., v (i - 1)`. -/
def accPrefix {K : ℕ} (v : Fin K → X) (i : Fin K) : X →₀ ℕ :=
  acc (fun j : Fin i.1 ↦ v (Fin.castLT j (lt_trans j.2 i.2)))

theorem accPrefix_def {K : ℕ} (v : Fin K → X) (i : Fin K) :
    accPrefix v i = acc (fun j : Fin i.1 ↦ v (Fin.castLT j (lt_trans j.2 i.2))) := by rfl

@[simp]
theorem degree_accPrefix {K : ℕ} (v : Fin K → X) (i : Fin K) :
    (accPrefix v i).degree = i.1 := by
  rw [accPrefix_def, degree_acc]

@[simp]
theorem accPrefix_zero {K : ℕ} (v : Fin (K + 1) → X) : accPrefix v 0 = 0 := by
  rw [accPrefix_def]; exact acc_zero _

/-- Prepending `x` via `Fin.cons` shifts the prefix accumulator at `i.succ` by `single x 1`. -/
theorem accPrefix_cons_succ {K : ℕ} (x : X) (v : Fin K → X) (i : Fin K) :
    accPrefix (Fin.cons x v) i.succ = Finsupp.single x 1 + accPrefix v i := by
  rw [accPrefix_def, accPrefix_def, ← acc_cons]
  congr 1; funext j; exact Fin.cases rfl (fun _ ↦ rfl) j

/-- Appending `x` via `Fin.snoc` leaves the prefix accumulator at `i.castSucc` unchanged. -/
theorem accPrefix_castSucc_snoc {K : ℕ} (v : Fin K → X) (x : X) (i : Fin K) :
    accPrefix (Fin.snoc v x) i.castSucc = accPrefix v i := by
  rw [accPrefix_def, accPrefix_def]; congr 1; funext j
  have heq : Fin.castLT j (lt_trans j.2 i.castSucc.2) =
      (Fin.castLT j (lt_trans j.2 i.2)).castSucc := by rfl
  rw [heq, Fin.snoc_castSucc]

/-- At the final index `Fin.last K`, the prefix accumulator of `Fin.snoc v x` recovers `acc v`. -/
theorem accPrefix_last_snoc {K : ℕ} (v : Fin K → X) (x : X) :
    accPrefix (Fin.snoc v x) (Fin.last K) = acc v := by
  rw [accPrefix_def]; congr 1; funext j
  have heq : Fin.castLT j (lt_trans j.2 (Fin.last K).2) = j.castSucc := by rfl
  rw [heq, Fin.snoc_castSucc]

/-- Every prefix multiset `accPrefix v i` is bounded above by the full multiset `acc v`. -/
theorem accPrefix_le_acc {K : ℕ} (v : Fin K → X) (i : Fin K) :
    accPrefix v i ≤ acc v := by
  rw [accPrefix_def, acc_def, acc_def, Finsupp.le_def]; intro x
  let emb : Fin i.1 ↪ Fin K :=
    ⟨fun j ↦ Fin.castLT j (lt_trans j.2 i.2),
      fun a b h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩
  rw [Finset.sum_apply', Finset.sum_apply',
    show (∑ j : Fin i.1, Finsupp.single (v (Fin.castLT j (lt_trans j.2 i.2))) 1 x) =
      ∑ k ∈ Finset.univ.map emb, Finsupp.single (v k) 1 x from
      (Finset.sum_map Finset.univ emb (fun k ↦ Finsupp.single (v k) 1 x)).symm]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Removing any strict prefix `accPrefix v i` (`i : Fin K`) from an urn `υ` of degree at least `K`
leaves a non-empty multiset. -/
theorem tsub_accPrefix_ne_zero {υ : X →₀ ℕ} {K : ℕ}
    (hK : K ≤ υ.degree) (v : Fin K → X) (i : Fin K) :
    υ - accPrefix v i ≠ 0 := by
  intro h
  have hle : υ ≤ accPrefix v i := fun x ↦ by
    have hx := DFunLike.congr_fun h x
    rwa [Finsupp.tsub_apply, Finsupp.coe_zero, Pi.zero_apply, Nat.sub_eq_zero_iff_le] at hx
  have hdeg : υ.degree ≤ (accPrefix v i).degree := by
    have hsum := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hle)
    rw [map_add] at hsum; omega
  rw [degree_accPrefix] at hdeg
  exact absurd (lt_of_le_of_lt (hK.trans hdeg) i.2) (lt_irrefl K)

/-- Adding any prefix `accPrefix v i` to a non-empty multiset `υ ≠ 0` preserves non-emptiness. -/
theorem add_accPrefix_ne_zero {υ : X →₀ ℕ} (hυ : υ ≠ 0) {K : ℕ}
    (v : Fin K → X) (i : Fin K) :
    υ + accPrefix v i ≠ 0 := by
  intro h; apply hυ; ext x
  have hx : υ x = 0 ∧ accPrefix v i x = 0 := by simpa using DFunLike.congr_fun h x
  exact hx.1

end AccPrefix

section MultinomialAndBinomial

/-- Multivariate multinomial distribution of draw size `K` from a colour distribution `ω : PMF X`,
defined as the pushforward of the `K`-fold product `iidPMF K ω` along `acc`. -/
def multinomialPMF {X : Type*} (K : ℕ) (ω : PMF X) : PMF (X →₀ ℕ) :=
  (iidPMF K ω).map acc

theorem multinomialPMF_def {X : Type*} (K : ℕ) (ω : PMF X) :
    multinomialPMF K ω = (iidPMF K ω).map acc := by rfl

/-- The multinomial probability of a draw `φ` equals the sum of `iidPMF K ω` over the
accumulation fiber `accFiber K φ`. -/
theorem multinomialPMF_apply_eq_sum_accFiber_iidPMF {X : Type*} (K : ℕ) (ω : PMF X)
    (φ : X →₀ ℕ) :
    multinomialPMF K ω φ = ∑ v ∈ accFiber K φ, iidPMF K ω v := by
  classical
  rw [multinomialPMF_def, PMF.map_apply]
  rw [tsum_eq_sum (s := accFiber K φ)]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact ite_eq_left (mem_accFiber_iff.mp hv).symm
  · intro v hv
    rw [mem_accFiber_iff] at hv
    exact ite_eq_right (Ne.symm hv)

/-- Sequence-level expansion of `multinomialPMF K ω φ` as a sum over `v ∈ accFiber K φ` of
coordinate probability products `∏ i, ω (v i)`. -/
theorem multinomialPMF_apply_eq_sum_accFiber {X : Type*} (K : ℕ) (ω : PMF X) (φ : X →₀ ℕ) :
    multinomialPMF K ω φ = ∑ v ∈ accFiber K φ, ∏ i : Fin K, ω (v i) := by
  simp_rw [multinomialPMF_apply_eq_sum_accFiber_iidPMF, iidPMF_apply]

private lemma prod_apply_eq_finsuppProd_acc {X : Type*} {M : Type*} [CommMonoid M]
    {K : ℕ} (f : X → M) (v : Fin K → X) :
    ∏ i : Fin K, f (v i) = (acc v).prod fun x k ↦ f x ^ k := by
  induction K with
  | zero => simp [acc_zero]
  | succ K ih =>
    rw [← Fin.cons_self_tail v, Fin.prod_univ_succ, acc_cons,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (by simp), pow_one, ← ih (Fin.tail v)]
    simp

@[simp, grind =]
theorem multinomialPMF_apply {X : Type*} (K : ℕ) (ω : PMF X) (φ : X →₀ ℕ) :
    multinomialPMF K ω φ =
      if φ.degree = K then (φ.multinomial : ℝ≥0∞) * φ.prod (fun x k ↦ ω x ^ k) else 0 := by
  rw [multinomialPMF_apply_eq_sum_accFiber]
  have hcongr : ∑ v ∈ accFiber K φ, (∏ i : Fin K, ω (v i)) =
      ∑ _v ∈ accFiber K φ, φ.prod (fun x k ↦ ω x ^ k) :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [prod_apply_eq_finsuppProd_acc, mem_accFiber_iff.mp hv]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_accFiber]
  split_ifs <;> simp

/-- Pointwise formula for `multinomialPMF K ω φ` on draws of size `φ.degree = K`. -/
theorem multinomialPMF_apply_of_degree_eq {X : Type*} (K : ℕ) (ω : PMF X) {φ : X →₀ ℕ}
    (h : φ.degree = K) :
    multinomialPMF K ω φ = (φ.multinomial : ℝ≥0∞) * φ.prod (fun x k ↦ ω x ^ k) := by
  rw [multinomialPMF_apply, ite_eq_left h]

/-- Outside degree `K`, `multinomialPMF K ω` assigns probability `0`. -/
theorem multinomialPMF_apply_of_degree_ne {X : Type*} (K : ℕ) (ω : PMF X) {φ : X →₀ ℕ}
    (h : φ.degree ≠ K) :
    multinomialPMF K ω φ = 0 := by
  rw [multinomialPMF_apply, ite_eq_right h]

/-- Over a finite colour type `X`, `multinomialPMF K ω φ` for `φ.degree = K` equals
`φ.multinomial * ∏ x : X, ω x ^ φ x`. -/
theorem multinomialPMF_apply_fintype {X : Type*} [Fintype X] (K : ℕ) (ω : PMF X) {φ : X →₀ ℕ}
    (h : φ.degree = K) :
    multinomialPMF K ω φ = (φ.multinomial : ℝ≥0∞) * ∏ x : X, ω x ^ φ x := by
  rw [multinomialPMF_apply_of_degree_eq K ω h, Finsupp.prod]
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]

@[grind =]
theorem toReal_multinomialPMF_apply {X : Type*} (K : ℕ) (ω : PMF X) (φ : X →₀ ℕ) :
    (multinomialPMF K ω φ).toReal =
      if φ.degree = K then (φ.multinomial : ℝ) * φ.prod (fun x k ↦ (ω x).toReal ^ k) else 0 := by
  rw [multinomialPMF_apply]
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Finsupp.prod, Finsupp.prod, ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_pow]
  · exact ENNReal.toReal_zero

/-- Real-valued pointwise formula for `multinomialPMF K ω φ` over a finite type `X` when
`φ.degree = K`. -/
theorem toReal_multinomialPMF_apply_fintype {X : Type*} [Fintype X] (K : ℕ) (ω : PMF X)
    {φ : X →₀ ℕ} (h : φ.degree = K) :
    (multinomialPMF K ω φ).toReal = (φ.multinomial : ℝ) * ∏ x : X, (ω x).toReal ^ φ x := by
  rw [multinomialPMF_apply_fintype K ω h, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_prod]
  simp_rw [ENNReal.toReal_pow]

private lemma iidPMF_map {X Y : Type*} (f : X → Y) (K : ℕ) (ω : PMF X) :
    (iidPMF K ω).map (fun v i ↦ f (v i)) = iidPMF K (ω.map f) := by
  induction K with
  | zero =>
    rw [iidPMF_zero, iidPMF_zero, PMF.pure_map]
    exact congr_arg PMF.pure (Subsingleton.elim _ _)
  | succ K ih =>
    rw [iidPMF_succ, iidPMF_succ, PMF.map_bind, PMF.bind_map]
    congr 1
    funext x
    dsimp only [Function.comp_def]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    refine congr_arg (fun g ↦ (iidPMF K ω).map g) ?_
    funext u i
    exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma mapDomain_acc {X Y : Type*} (f : X → Y) {K : ℕ} (v : Fin K → X) :
    Finsupp.mapDomain f (acc v) = acc (fun i ↦ f (v i)) := by
  induction K with
  | zero => simp [acc_zero]
  | succ K ih =>
    rw [← Fin.cons_self_tail v, acc_cons, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, ih]
    conv_rhs => rw [← Fin.cons_self_tail (fun i ↦ f (Fin.cons (v 0) (Fin.tail v) i)),
      acc_cons]
    rfl

/-- Naturality of `multinomialPMF` under pushforward along `f : X → Y`: mapping multiset draws by
`Finsupp.mapDomain f` coincides with `multinomialPMF K (ω.map f)`. -/
theorem multinomialPMF_mapDomain {X Y : Type*} (f : X → Y) (K : ℕ) (ω : PMF X) :
    (multinomialPMF K ω).map (Finsupp.mapDomain f) = multinomialPMF K (ω.map f) := by
  rw [multinomialPMF_def, multinomialPMF_def, PMF.map_comp, ← iidPMF_map f K ω, PMF.map_comp]
  congr 1
  funext v
  exact mapDomain_acc f v

/-- Binary probability mass function `r|0⟩ + (1 - r)|1⟩` on `Fin 2` for `r ≤ 1`. -/
def binaryPMF (r : ℝ≥0∞) (hr : r ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then r else 1 - r)
    (by rw [Fin.sum_univ_two]; exact add_tsub_cancel_of_le hr)

theorem binaryPMF_def (r : ℝ≥0∞) (hr : r ≤ 1) :
    binaryPMF r hr = PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then r else 1 - r)
      (by rw [Fin.sum_univ_two]; exact add_tsub_cancel_of_le hr) := by rfl

@[simp, grind =]
theorem binaryPMF_zero (r : ℝ≥0∞) (hr : r ≤ 1) : binaryPMF r hr 0 = r := by
  rw [binaryPMF_def]; rfl

@[simp, grind =]
theorem binaryPMF_one (r : ℝ≥0∞) (hr : r ≤ 1) : binaryPMF r hr 1 = 1 - r := by
  rw [binaryPMF_def]; rfl

theorem binaryPMF_apply (r : ℝ≥0∞) (hr : r ≤ 1) (i : Fin 2) :
    binaryPMF r hr i = if i = 0 then r else 1 - r := by
  rw [binaryPMF_def]; rfl

/-- Binomial distribution of `K` trials with parameter `r ≤ 1` on `ℕ`, constructed by projecting
`multinomialPMF K (binaryPMF r hr)` onto the multiplicity at `0 : Fin 2`. -/
def binomialPMF (K : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1) : PMF ℕ :=
  (multinomialPMF K (binaryPMF r hr)).map (fun φ ↦ φ 0)

/-- Realization of `binomialPMF K r hr` as the coordinate-`0` marginal of
`multinomialPMF K (binaryPMF r hr)`. -/
theorem binomialPMF_eq_map_multinomialPMF (K : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1) :
    binomialPMF K r hr = (multinomialPMF K (binaryPMF r hr)).map (fun φ ↦ φ 0) := by rfl

/-- For `k ≤ K`, `binomialPMF K r hr k` agrees with `multinomialPMF K (binaryPMF r hr)` evaluated
at the binary multiset `k|0⟩ + (K - k)|1⟩`. -/
theorem binomialPMF_apply_eq_multinomialPMF {K k : ℕ} (hk : k ≤ K) (r : ℝ≥0∞) (hr : r ≤ 1) :
    binomialPMF K r hr k =
      multinomialPMF K (binaryPMF r hr) (Finsupp.single 0 k + Finsupp.single 1 (K - k)) := by
  classical
  set φ₀ : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (K - k)
  rw [binomialPMF_eq_map_multinomialPMF, PMF.map_apply, tsum_eq_single φ₀]
  · have hφ₀ : φ₀ 0 = k := by simp [φ₀]
    exact ite_eq_left hφ₀.symm
  · intro φ hne
    by_cases hkφ : k = φ 0
    · rw [ite_eq_left hkφ]
      refine multinomialPMF_apply_of_degree_ne K _ fun hdeg ↦ hne ?_
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, ← hkφ] at hdeg
      ext i
      fin_cases i
      · simp [φ₀, hkφ]
      · simp [φ₀]; omega
    · exact ite_eq_right hkφ

@[simp, grind =]
theorem binomialPMF_apply (K : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1) (k : ℕ) :
    binomialPMF K r hr k = (K.choose k : ℝ≥0∞) * r ^ k * (1 - r) ^ (K - k) := by
  classical
  by_cases hk : k ≤ K
  · rw [binomialPMF_apply_eq_multinomialPMF hk r hr]
    set φ₀ : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (K - k)
    have hdeg : φ₀.degree = K := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      simp [φ₀]; omega
    have hmul : φ₀.multinomial = K.choose k := by
      have hfac : multisetFactorial φ₀ = k.factorial * (K - k).factorial := by
        rw [multisetFactorial_eq_prod_of_support_subset (Finset.subset_univ _),
          Fin.prod_univ_two]
        simp [φ₀]
      have h1 := multisetFactorial_mul_multinomial φ₀
      rw [hfac, hdeg, ← Nat.choose_mul_factorial_mul_factorial hk] at h1
      refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos k.factorial_pos (K - k).factorial_pos) ?_
      linarith
    rw [multinomialPMF_apply_fintype K (binaryPMF r hr) hdeg, Fin.prod_univ_two, hmul]
    simp [φ₀, mul_assoc]
  · have hlt : K < k := not_le.mp hk
    rw [binomialPMF_eq_map_multinomialPMF, PMF.map_apply, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, zero_mul, zero_mul]
    refine (tsum_congr fun φ ↦ ?_).trans tsum_zero
    split_ifs with hφ0
    · refine multinomialPMF_apply_of_degree_ne K _ ?_
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, ← hφ0]
      omega
    · rfl

@[grind =]
theorem toReal_binomialPMF_apply (K : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1) (k : ℕ) :
    (binomialPMF K r hr k).toReal =
      (K.choose k : ℝ) * r.toReal ^ k * (1 - r.toReal) ^ (K - k) := by
  rw [binomialPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hr ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Compatibility bridge identifying `(binomialPMF K (ENNReal.ofReal p) _).toMeasure` with
Mathlib's `ProbabilityTheory.binomial K p`. -/
theorem toMeasure_binomialPMF_eq_binomial (K : ℕ) (p : unitInterval) :
    (binomialPMF K (ENNReal.ofReal (p : ℝ))
      (ENNReal.ofReal_le_one.mpr p.2.2)).toMeasure =
      ProbabilityTheory.binomial K p := by
  rw [MeasureTheory.Measure.ext_iff_singleton]
  intro k
  rw [PMF.toMeasure_apply_singleton _ k (by simp), binomialPMF_apply,
    ProbabilityTheory.binomial_singleton]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hp0,
    ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2), ENNReal.ofReal_sub 1 hp0, ENNReal.ofReal_one]

/-- Compatibility bridge identifying `binomialPMF K (ENNReal.ofReal p) _` with the `PMF`
associated to Mathlib's `ProbabilityTheory.binomial K p`. -/
theorem binomialPMF_eq_toPMF_binomial (K : ℕ) (p : unitInterval) :
    binomialPMF K (ENNReal.ofReal (p : ℝ)) (ENNReal.ofReal_le_one.mpr p.2.2) =
      (ProbabilityTheory.binomial K p).toPMF :=
  (PMF.toMeasure_eq_iff_eq_toPMF _ (ProbabilityTheory.binomial K p)).mp
    (toMeasure_binomialPMF_eq_binomial K p)

/-- Concrete three-colour benchmark for `multinomialPMF 3 ω` with weights `(1/3, 1/2, 1/6)` on
`Fin 3`, evaluating the probability mass at all ten degree-`3` multisets. -/
theorem multinomialPMF_example_three :
    let ω : PMF (Fin 3) := PMF.ofFintype (![1 / 3, 1 / 2, 1 / 6] : Fin 3 → ℝ≥0∞)
      (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
          ENNReal.toReal_add (by simp) (by simp)]
        simp
        norm_num)
    multinomialPMF 3 ω (Finsupp.single 0 3) = 1 / 27 ∧
      multinomialPMF 3 ω (Finsupp.single 0 2 + Finsupp.single 1 1) = 1 / 6 ∧
      multinomialPMF 3 ω (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 / 4 ∧
      multinomialPMF 3 ω (Finsupp.single 1 3) = 1 / 8 ∧
      multinomialPMF 3 ω (Finsupp.single 0 2 + Finsupp.single 2 1) = 1 / 18 ∧
      multinomialPMF 3 ω (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
        1 / 6 ∧
      multinomialPMF 3 ω (Finsupp.single 1 2 + Finsupp.single 2 1) = 1 / 8 ∧
      multinomialPMF 3 ω (Finsupp.single 0 1 + Finsupp.single 2 2) = 1 / 36 ∧
      multinomialPMF 3 ω (Finsupp.single 1 1 + Finsupp.single 2 2) = 1 / 24 ∧
      multinomialPMF 3 ω (Finsupp.single 2 3) = 1 / 216 := by
  dsimp only
  set ω : PMF (Fin 3) := PMF.ofFintype (![1 / 3, 1 / 2, 1 / 6] : Fin 3 → ℝ≥0∞)
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      simp
      norm_num)
  have hω0 : (ω 0).toReal = 1 / 3 := by simp [ω]
  have hω1 : (ω 1).toReal = 1 / 2 := by simp [ω]
  have hω2 : (ω 2).toReal = 1 / 6 := by simp [ω]
  have heval : ∀ (φ : Fin 3 →₀ ℕ) (rhs : ℝ≥0∞), rhs ≠ ⊤ → φ.degree = 3 →
      ((6 / ((φ 0).factorial * (φ 1).factorial * (φ 2).factorial) : ℕ) : ℝ) *
        ((1 / 3 : ℝ) ^ φ 0 * (1 / 2 : ℝ) ^ φ 1 * (1 / 6 : ℝ) ^ φ 2) = rhs.toReal →
      multinomialPMF 3 ω φ = rhs := by
    intro φ rhs hrhs hdeg hval
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) hrhs).mp ?_
    rw [toReal_multinomialPMF_apply_fintype 3 ω hdeg,
      multinomial_eq_factorial_div_multisetFactorial, hdeg,
      multisetFactorial_eq_prod_of_support_subset (Finset.subset_univ _), Fin.prod_univ_three,
      Fin.prod_univ_three, hω0, hω1, hω2]
    simpa [Nat.factorial] using hval
  exact ⟨heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial]),
    heval _ _ (by simp) (by simp) (by simp; norm_num [Nat.factorial])⟩

end MultinomialAndBinomial

section NegBinomial

private lemma ring_multichoose_natCast_real (m i : ℕ) :
    Ring.multichoose (m : ℝ) i = (m.multichoose i : ℝ) := by
  induction m generalizing i with
  | zero => rcases i with _ | i <;> simp [Ring.multichoose_zero_succ]
  | succ m ihm =>
    induction i with
    | zero => simp
    | succ i ihi =>
      rw [Nat.cast_succ, Ring.multichoose_succ_succ, ihm (i + 1), ← Nat.cast_succ, ihi,
        Nat.multichoose_succ_succ, Nat.cast_add, add_comm]

private lemma hasSum_negBinomial_unshifted (m : ℕ) (s : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    HasSum (fun i : ℕ ↦ (m.multichoose i : ℝ≥0∞) * s ^ m * (1 - s) ^ i) 1 := by
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · rw [tsub_self]
    convert hasSum_single (f := fun i : ℕ ↦ (m.multichoose i : ℝ≥0∞) * 1 ^ m * 0 ^ i) 0
      (fun i hi ↦ ?_) using 1
    · simp
    · rcases i with _ | i
      · exact absurd rfl hi
      · simp
  · have hs_top : s ≠ ⊤ := ne_top_of_lt (hs_lt.trans ENNReal.one_lt_top)
    set s₀ : ℝ≥0 := s.toNNReal
    have hs_coe : (s₀ : ℝ≥0∞) = s := ENNReal.coe_toNNReal hs_top
    have hs₀_le : s₀ ≤ 1 := by exact_mod_cast hs_coe.symm ▸ hs1
    have hfun : (fun i : ℕ ↦ (m.multichoose i : ℝ≥0∞) * s ^ m * (1 - s) ^ i) =
        fun i : ℕ ↦ (((m.multichoose i : ℝ≥0) * s₀ ^ m * (1 - s₀) ^ i : ℝ≥0) : ℝ≥0∞) := by
      funext i; push_cast; rw [hs_coe]
    rw [hfun, ← ENNReal.coe_one, ENNReal.hasSum_coe, ← NNReal.hasSum_coe]
    set p : ℝ := (s₀ : ℝ)
    have hp0 : 0 < p := by
      have hs₀_pos : 0 < s₀ := by rwa [← ENNReal.coe_pos, hs_coe]
      exact_mod_cast hs₀_pos
    have hp1 : p < 1 := by
      have hs₀_lt : s₀ < 1 := by rwa [← ENNReal.coe_lt_coe, hs_coe, ENNReal.coe_one]
      exact_mod_cast hs₀_lt
    have habs : |1 - p| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hser :=
      (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (m : ℝ)) habs).mul_left (p ^ m)
    have hlim : p ^ m * (1 / (1 - (1 - p)) ^ (m : ℝ)) = (1 : ℝ) := by
      rw [sub_sub_cancel, Real.rpow_natCast]
      exact mul_one_div_cancel (pow_ne_zero m hp0.ne')
    rw [hlim] at hser
    have hcoe_sub : ((1 - s₀ : ℝ≥0) : ℝ) = 1 - p := NNReal.coe_sub hs₀_le
    refine hser.congr_fun fun i ↦ ?_
    push_cast; rw [hcoe_sub, ring_multichoose_natCast_real]; ring

/-- Normalization of the shifted negative binomial weights `(m.multichoose (k - m)) * s^m *
(1 - s)^(k - m)` over `{k : ℕ | m ≤ k}` for `0 < s ≤ 1`. -/
theorem hasSum_negBinomial (m : ℕ) (s : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    HasSum (fun k : ℕ ↦
      if m ≤ k then (m.multichoose (k - m) : ℝ≥0∞) * s ^ m * (1 - s) ^ (k - m) else 0) 1 := by
  have hinj : Function.Injective (fun i : ℕ ↦ m + i) := add_right_injective m
  rw [← hinj.hasSum_iff]
  · convert hasSum_negBinomial_unshifted m s hs0 hs1 using 1
    funext i; simp
  · intro k hk
    exact ite_eq_right (fun hle ↦ hk ⟨k - m, Nat.add_sub_of_le hle⟩)

/-- At `s = 0` and `m > 0`, the negative binomial formula vanishes everywhere, so `0 < s` is
necessary for normalization. -/
theorem negBinomialWeight_zero_eq_zero {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (if m ≤ k then (m.multichoose (k - m) : ℝ≥0∞) * (0 : ℝ≥0∞) ^ m * (1 - 0) ^ (k - m)
     else 0) = 0 := by
  split_ifs with hk
  · simp [hm.ne']
  · rfl

/-- Shifted negative binomial distribution on `{m, m + 1, ...} ⊆ ℕ` for `m : ℕ` and `0 < s ≤ 1`,
assigning probability `m.multichoose i * s ^ m * (1 - s) ^ i` to `m + i`. -/
def negBinomialPMF (m : ℕ) (s : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s ≤ 1) : PMF ℕ :=
  ⟨fun k ↦ if m ≤ k then (m.multichoose (k - m) : ℝ≥0∞) * s ^ m * (1 - s) ^ (k - m) else 0,
    hasSum_negBinomial m s hs0 hs1⟩

theorem negBinomialPMF_def (m : ℕ) (s : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    negBinomialPMF m s hs0 hs1 =
      ⟨fun k ↦ if m ≤ k then (m.multichoose (k - m) : ℝ≥0∞) * s ^ m * (1 - s) ^ (k - m) else 0,
        hasSum_negBinomial m s hs0 hs1⟩ := by rfl

/-- Pointwise evaluation of `negBinomialPMF m s hs0 hs1` at an arbitrary natural number `k`. -/
theorem negBinomialPMF_apply (m k : ℕ) (s : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    negBinomialPMF m s hs0 hs1 k =
      if m ≤ k then (m.multichoose (k - m) : ℝ≥0∞) * s ^ m * (1 - s) ^ (k - m) else 0 := by rfl

@[simp, grind =]
theorem negBinomialPMF_apply_add (m i : ℕ) (s : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    negBinomialPMF m s hs0 hs1 (m + i) = (m.multichoose i : ℝ≥0∞) * s ^ m * (1 - s) ^ i := by
  rw [negBinomialPMF_apply, ite_eq_left (Nat.le_add_right m i), Nat.add_sub_cancel_left]

@[simp]
theorem negBinomialPMF_apply_of_lt {m k : ℕ} (hk : k < m) (s : ℝ≥0∞) (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    negBinomialPMF m s hs0 hs1 k = 0 := by
  rw [negBinomialPMF_apply, ite_eq_right (not_le.mpr hk)]

@[grind =]
theorem toReal_negBinomialPMF_apply_add (m i : ℕ) (s : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (negBinomialPMF m s hs0 hs1 (m + i)).toReal =
      (m.multichoose i : ℝ) * s.toReal ^ m * (1 - s.toReal) ^ i := by
  rw [negBinomialPMF_apply_add, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hs1 ENNReal.one_ne_top,
    ENNReal.toReal_one]

end NegBinomial

end

end Papers.arxiv_2110_02155
