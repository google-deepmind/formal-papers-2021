module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changgui Zhang, "On the positive powers of
   $q$-analogs of Euler series", arXiv:2107.03536 (v1), https://arxiv.org/abs/2107.03536.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.Operator
public import Papers.arxiv_2107_03536.LagrangeIdentity

import Mathlib.Tactic.Ring

/-!
# General First-Order $q$-Difference Equations and Iterated Operators

Formalization of Section 4 of Changgui Zhang, *On the positive powers of
$q$-analogs of Euler series* (`arXiv:2107.03536v1`):

1. **Skew-rescaling operator (`negAlphaRescale`)**: the $R$-linear operator
   $(-\alpha \sigma_q)(f) = -\alpha \, f(q x)$ on formal Laurent series, its injectivity and
   $K$-vector-space automorphism structure for $\alpha \ne 0$, and its valuation shift
   $\nu_0((-\alpha \sigma_q)^k f) = k \nu_0(\alpha) + \nu_0(f)$.
2. **Auxiliary sequence (`betaSeq`) and equivalence (`betaSeq_ne_zero_iff_pairwise_ne`)**: the
   sequence $\beta_0 = 0$, $\beta_n = \sum_{k=0}^{n-1} (-\alpha \sigma_q)^k \beta$, the difference
   identity $\beta_j - \beta_\ell = (-\alpha \sigma_q)^\ell \beta_{j-\ell}$, and the equivalence
   between $\beta_j \ne 0$ ($0 < j \le n$) and pairwise distinctness of $\beta_0, \dots, \beta_n$.
3. **Valuation formulas (`order_betaSeq_of_order_ne_zero`) and non-vanishing criterion**: for
   nonzero $\alpha, \beta$ with $\nu_0(\alpha) \ne 0$, $\nu_0(\beta_n)$ equals $\nu_0(\beta)$ when
   $\nu_0(\alpha) > 0$ and $(n - 1)\nu_0(\alpha) + \nu_0(\beta)$ when $\nu_0(\alpha) < 0$,
   ensuring both conditions for every $n \ge 1$.
4. **General $n$-th order operator (`genIteratedQDiffOp`, `genQDiffOp`) and main identity
   (`genQDiffOp_apply_pow`)**: for $n \ge 1$, $\alpha \sigma_q f + f = \beta$, and
   $\beta_j \ne 0$ ($0 < j \le n$), $L_n^{\alpha,\beta}(f^n) = (-1)^{n(n-1)/2}$.

## Main declarations

* `Papers.arxiv_2107_03536.negAlphaRescale`,
  `Papers.arxiv_2107_03536.negAlphaRescaleLinearEquiv`: the skew-rescaling operator
  $-\alpha \sigma_q$ and its linear automorphism structure for $\alpha \ne 0$.
* `Papers.arxiv_2107_03536.betaSeq`, `Papers.arxiv_2107_03536.betaSeq_sub_eq`,
  `Papers.arxiv_2107_03536.betaSeq_ne_zero_iff_pairwise_ne`: the auxiliary sequence $\beta_n$,
  difference identity, and non-vanishing / pairwise-distinctness equivalence.
* `Papers.arxiv_2107_03536.order_betaSeq_of_order_ne_zero`,
  `Papers.arxiv_2107_03536.betaSeq_ne_zero_of_order_ne_zero`,
  `Papers.arxiv_2107_03536.betaSeq_pairwise_ne_of_order_ne_zero`: valuation formula for
  $\nu_0(\beta_n)$ and automatic satisfaction when $\nu_0(\alpha) \ne 0$.
* `Papers.arxiv_2107_03536.genIteratedQDiffOp`, `Papers.arxiv_2107_03536.genQDiffOp`,
  `Papers.arxiv_2107_03536.genDenomProd`: the generalized operator family
  $L_{n,k}^{\alpha,\beta}$, $L_n^{\alpha,\beta}$, and denominator products $A_{k;j}$.
* `Papers.arxiv_2107_03536.genIteratedQDiffOp_apply_pow`,
  `Papers.arxiv_2107_03536.genQDiffOp_apply_pow`: intermediate partial-fraction expansion and
  the generalized power identity $L_n^{\alpha,\beta}(f^n) = (-1)^{n(n-1)/2}$.

## Source correspondence

* `main.tex` (`arXiv:2107.03536v1`), Section 4:
  - Eq. (4.1), Eq. (4.2): `negAlphaRescale`, `betaSeq`.
  - Eq. (4.3): `betaSeq_sub_eq`.
  - Proposition 4.1: `betaSeq_ne_zero_iff_pairwise_ne`, `betaSeq_fin_injective`.
  - Valuation formula (Section 4, display following Proposition 4.1):
    `order_betaSeq_of_order_pos`, `order_betaSeq_of_order_neg`, `order_betaSeq_of_order_ne_zero`.
  - Remark 4.1: `betaSeq_ne_zero_of_order_ne_zero`, `betaSeq_pairwise_ne_of_order_ne_zero`,
    `betaSeq_injective_of_order_ne_zero`.
  - Eq. (4.5), Theorem 4.1: `genIteratedQDiffOp`,
    `genQDiffOp`, `genDenomProd`, `genIteratedQDiffOp_apply_pow`, `genQDiffOp_apply_pow`,
    `genQDiffOp_apply_pow_of_order_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03536

open Finset HahnSeries LaurentSeries QDifference TauCeti

section SkewOperator

variable {R : Type*} [CommRing R]

/-- The skew-rescaling operator $(-\alpha \sigma_q)(f) = -\alpha \, f(q x)$ on formal Laurent
series $R\llparenthesis X\rrparenthesis$. -/
noncomputable def negAlphaRescale (q : Rˣ) (α f : R⸨X⸩) : R⸨X⸩ :=
  -α * TauCeti.LaurentSeries.rescale q f

/-- Definitional unfolding of `negAlphaRescale`. -/
theorem negAlphaRescale_def (q : Rˣ) (α f : R⸨X⸩) :
    negAlphaRescale q α f = -α * TauCeti.LaurentSeries.rescale q f := by
  rfl

@[simp]
theorem negAlphaRescale_zero (q : Rˣ) (α : R⸨X⸩) : negAlphaRescale q α 0 = 0 := by
  rw [negAlphaRescale_def, map_zero, mul_zero]

theorem negAlphaRescale_add (q : Rˣ) (α f g : R⸨X⸩) :
    negAlphaRescale q α (f + g) = negAlphaRescale q α f + negAlphaRescale q α g := by
  simp only [negAlphaRescale_def, map_add, mul_add]

theorem negAlphaRescale_smul (q : Rˣ) (α : R⸨X⸩) (c : R) (f : R⸨X⸩) :
    negAlphaRescale q α (c • f) = c • negAlphaRescale q α f := by
  rw [negAlphaRescale_def, negAlphaRescale_def, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
    map_mul, AlgEquiv.commutes, TauCeti.laurentSeries_algebraMap_mul_eq_smul, mul_smul_comm]

theorem negAlphaRescale_sum {ι : Type*} (s : Finset ι) (q : Rˣ) (α : R⸨X⸩) (f : ι → R⸨X⸩) :
    negAlphaRescale q α (∑ i ∈ s, f i) = ∑ i ∈ s, negAlphaRescale q α (f i) := by
  simp only [negAlphaRescale_def, map_sum, Finset.mul_sum]

/-- Specialization of `negAlphaRescale` at $\alpha = x$ recovers multiplication by $-x$ composed
with rescaling. -/
theorem negAlphaRescale_single_one (q : Rˣ) (f : R⸨X⸩) :
    negAlphaRescale q (single (1 : ℤ) (1 : R)) f =
      single (1 : ℤ) (-1 : R) * TauCeti.LaurentSeries.rescale q f := by
  rw [negAlphaRescale_def, single_neg]

@[simp]
theorem negAlphaRescale_iterate_zero (q : Rˣ) (α : R⸨X⸩) (k : ℕ) :
    ((negAlphaRescale q α)^[k]) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, negAlphaRescale_zero]

theorem negAlphaRescale_iterate_sum {ι : Type*} (s : Finset ι) (q : Rˣ) (α : R⸨X⸩) (k : ℕ)
    (f : ι → R⸨X⸩) :
    ((negAlphaRescale q α)^[k]) (∑ i ∈ s, f i) =
      ∑ i ∈ s, ((negAlphaRescale q α)^[k]) (f i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, negAlphaRescale_sum]

/-- Over an integral domain, $-\alpha \sigma_q$ is injective whenever $\alpha \ne 0$. -/
theorem negAlphaRescale_injective [IsDomain R] (q : Rˣ) {α : R⸨X⸩} (hα : α ≠ 0) :
    Function.Injective (negAlphaRescale q α) := by
  intro f g h
  rw [negAlphaRescale_def, negAlphaRescale_def] at h
  exact (TauCeti.LaurentSeries.rescale q).injective (mul_left_cancel₀ (neg_ne_zero.mpr hα) h)

/-- Over an integral domain, every iterate $(-\alpha \sigma_q)^k$ is injective whenever
$\alpha \ne 0$. -/
theorem negAlphaRescale_iterate_injective [IsDomain R] (q : Rˣ) {α : R⸨X⸩} (hα : α ≠ 0) (k : ℕ) :
    Function.Injective ((negAlphaRescale q α)^[k]) :=
  (negAlphaRescale_injective q hα).iterate k

/-- Over an integral domain, every iterate $(-\alpha \sigma_q)^k f$ is nonzero when
$\alpha \ne 0$ and $f \ne 0$. -/
theorem negAlphaRescale_iterate_ne_zero [IsDomain R] (q : Rˣ) {α f : R⸨X⸩} (hα : α ≠ 0)
    (hf : f ≠ 0) (k : ℕ) : ((negAlphaRescale q α)^[k]) f ≠ 0 := fun h ↦
  hf (negAlphaRescale_iterate_injective q hα k (h.trans (negAlphaRescale_iterate_zero q α k).symm))

/-- Applying $-\alpha \sigma_q$ to a nonzero series shifts its integer order by $\nu_0(\alpha)$.
-/
theorem order_negAlphaRescale [IsDomain R] (q : Rˣ) {α f : R⸨X⸩} (hα : α ≠ 0) (hf : f ≠ 0) :
    (negAlphaRescale q α f).order = α.order + f.order := by
  have hrf : TauCeti.LaurentSeries.rescale q f ≠ 0 :=
    fun h ↦ hf ((TauCeti.LaurentSeries.rescale q).injective (by simpa using h))
  rw [negAlphaRescale_def, HahnSeries.order_mul (neg_ne_zero.mpr hα) hrf, HahnSeries.order_neg,
    TauCeti.LaurentSeries.order_rescale]

/-- Iterating $-\alpha \sigma_q$ $k$ times on a nonzero series shifts its integer order by
$k \, \nu_0(\alpha)$. -/
theorem order_negAlphaRescale_iterate [IsDomain R] (q : Rˣ) {α f : R⸨X⸩} (hα : α ≠ 0) (hf : f ≠ 0)
    (k : ℕ) : (((negAlphaRescale q α)^[k]) f).order = (k : ℤ) * α.order + f.order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      order_negAlphaRescale q hα (negAlphaRescale_iterate_ne_zero q hα hf k), ih]
    push_cast
    ring

/-- Over a field $K$, for nonzero $\alpha \in K\llparenthesis X\rrparenthesis$, the skew-rescaling
operator $-\alpha \sigma_q$ is a $K$-linear automorphism of $K\llparenthesis X\rrparenthesis$. -/
noncomputable def negAlphaRescaleLinearEquiv {K : Type*} [Field K] (q : Kˣ) {α : K⸨X⸩}
    (hα : α ≠ 0) : K⸨X⸩ ≃ₗ[K] K⸨X⸩ where
  toFun := negAlphaRescale q α
  map_add' := negAlphaRescale_add q α
  map_smul' := negAlphaRescale_smul q α
  invFun f := (TauCeti.LaurentSeries.rescale q).symm (-(α⁻¹ * f))
  left_inv f := by
    change (TauCeti.LaurentSeries.rescale q).symm
        (-(α⁻¹ * (-α * TauCeti.LaurentSeries.rescale q f))) = f
    rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hα, one_mul,
      AlgEquiv.symm_apply_apply]
  right_inv f := by
    rw [negAlphaRescale_def, AlgEquiv.apply_symm_apply, neg_mul, mul_neg, neg_neg, ← mul_assoc,
      mul_inv_cancel₀ hα, one_mul]

@[simp]
theorem negAlphaRescaleLinearEquiv_apply {K : Type*} [Field K] (q : Kˣ) {α : K⸨X⸩} (hα : α ≠ 0)
    (f : K⸨X⸩) : negAlphaRescaleLinearEquiv q hα f = negAlphaRescale q α f := by
  rfl

theorem negAlphaRescaleLinearEquiv_symm_apply {K : Type*} [Field K] (q : Kˣ) {α : K⸨X⸩}
    (hα : α ≠ 0) (f : K⸨X⸩) :
    (negAlphaRescaleLinearEquiv q hα).symm f =
      (TauCeti.LaurentSeries.rescale q).symm (-(α⁻¹ * f)) := by
  rfl

end SkewOperator

section BetaSequence

variable {R : Type*} [CommRing R]

/-- Auxiliary formal Laurent series sequence $\beta_0 = 0$,
$\beta_n = \sum_{k=0}^{n-1} (-\alpha \sigma_q)^k \beta$ attached to the equation
$\alpha \sigma_q y + y = \beta$. -/
noncomputable def betaSeq (q : Rˣ) (α β : R⸨X⸩) (n : ℕ) : R⸨X⸩ :=
  ∑ k ∈ range n, ((negAlphaRescale q α)^[k]) β

/-- Definitional unfolding of `betaSeq`. -/
theorem betaSeq_def (q : Rˣ) (α β : R⸨X⸩) (n : ℕ) :
    betaSeq q α β n = ∑ k ∈ range n, ((negAlphaRescale q α)^[k]) β := by
  rfl

@[simp]
theorem betaSeq_zero (q : Rˣ) (α β : R⸨X⸩) : betaSeq q α β 0 = 0 := by
  simp [betaSeq_def]

@[simp]
theorem betaSeq_one (q : Rˣ) (α β : R⸨X⸩) : betaSeq q α β 1 = β := by
  simp [betaSeq_def]

theorem betaSeq_succ (q : Rˣ) (α β : R⸨X⸩) (n : ℕ) :
    betaSeq q α β (n + 1) = betaSeq q α β n + ((negAlphaRescale q α)^[n]) β := by
  rw [betaSeq_def, betaSeq_def, sum_range_succ]

theorem betaSeq_two (q : Rˣ) (α β : R⸨X⸩) :
    betaSeq q α β 2 = β - α * TauCeti.LaurentSeries.rescale q β := by
  rw [betaSeq_succ, betaSeq_one, Function.iterate_one, negAlphaRescale_def, neg_mul,
    sub_eq_add_neg]

/-- One-step recurrence $\alpha \sigma_q(\beta_j) = \beta - \beta_{j+1}$. -/
theorem alpha_mul_rescale_betaSeq (q : Rˣ) (α β : R⸨X⸩) (j : ℕ) :
    α * TauCeti.LaurentSeries.rescale q (betaSeq q α β j) = β - betaSeq q α β (j + 1) := by
  have hstep : betaSeq q α β (j + 1) =
      β - α * TauCeti.LaurentSeries.rescale q (betaSeq q α β j) := by
    simp only [betaSeq_def, sum_range_succ', Function.iterate_zero_apply,
      Function.iterate_succ_apply', negAlphaRescale_def, map_sum, Finset.mul_sum]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_mul]
  rw [hstep, sub_sub_cancel]

/-- When $\alpha = 0$, every positive term of `betaSeq` equals $\beta$. -/
theorem betaSeq_zero_left (q : Rˣ) (β : R⸨X⸩) {n : ℕ} (hn : 1 ≤ n) :
    betaSeq q 0 β n = β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := alpha_mul_rescale_betaSeq q 0 β m
  rw [zero_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- Difference identity $\beta_j - \beta_\ell = (-\alpha \sigma_q)^\ell \beta_{j - \ell}$ for
$\ell \le j$. -/
theorem betaSeq_sub_eq (q : Rˣ) (α β : R⸨X⸩) {j l : ℕ} (hlj : l ≤ j) :
    betaSeq q α β j - betaSeq q α β l =
      ((negAlphaRescale q α)^[l]) (betaSeq q α β (j - l)) := by
  rw [betaSeq_def, betaSeq_def, ← Finset.sum_Ico_eq_sub _ hlj, betaSeq_def,
    negAlphaRescale_iterate_sum, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ Function.iterate_add_apply _ _ _ _

/-- For nonzero $\alpha$ over an integral domain and any bound $n$, non-vanishing of $\beta_j$
for $0 < j \le n$ is equivalent to pairwise distinctness of $\beta_0, \dots, \beta_n$. -/
theorem betaSeq_ne_zero_iff_pairwise_ne [IsDomain R] (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (n : ℕ) :
    (∀ j : ℕ, 0 < j → j ≤ n → betaSeq q α β j ≠ 0) ↔
      (∀ j l : ℕ, l < j → j ≤ n → betaSeq q α β j ≠ betaSeq q α β l) := by
  constructor
  · intro hne j l hlj hjn heq
    have hsub : betaSeq q α β j - betaSeq q α β l = 0 := sub_eq_zero.mpr heq
    rw [betaSeq_sub_eq q α β hlj.le] at hsub
    have hzero : betaSeq q α β (j - l) = 0 :=
      negAlphaRescale_iterate_injective q hα l
        (hsub.trans (negAlphaRescale_iterate_zero q α l).symm)
    exact hne (j - l) (by omega) (by omega) hzero
  · intro hpair j hj0 hjn
    have h := hpair j 0 hj0 hjn
    rwa [betaSeq_zero] at h

/-- Injectivity of $j \mapsto \beta_j$ on $\{0, \dots, n\}$ under the non-vanishing hypothesis. -/
theorem betaSeq_injOn [IsDomain R] (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) {n : ℕ}
    (hβ : ∀ j : ℕ, 0 < j → j ≤ n → betaSeq q α β j ≠ 0) :
    Set.InjOn (betaSeq q α β) (Set.Iic n) := by
  have hpair := (betaSeq_ne_zero_iff_pairwise_ne q hα n).mp hβ
  intro i hi j hj hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij.symm (hpair j i hlt hj)
  · rfl
  · exact absurd hij (hpair i j hgt hi)

/-- Injectivity of $j \mapsto \beta_j$ on $\mathrm{Fin}\,(n + 1)$ under the non-vanishing
hypothesis. -/
theorem betaSeq_fin_injective [IsDomain R] (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) {n : ℕ}
    (hβ : ∀ j : ℕ, 0 < j → j ≤ n → betaSeq q α β j ≠ 0) :
    Function.Injective (fun j : Fin (n + 1) ↦ betaSeq q α β (j : ℕ)) := fun i j hij ↦
  Fin.ext (betaSeq_injOn q hα hβ (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij)

end BetaSequence

section ValuationProperties

variable {R : Type*} [CommRing R] [IsDomain R]

/-- When $\nu_0(\alpha) > 0$, every positive term $\beta_n$ ($n > 0$) has `orderTop` equal to
$\nu_0(\beta)$. -/
theorem orderTop_betaSeq_of_order_pos (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpos : 0 < α.order) {n : ℕ} (hn : 0 < n) :
    (betaSeq q α β n).orderTop = (β.order : WithTop ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m with
  | zero => rw [betaSeq_one, HahnSeries.order_eq_orderTop_of_ne_zero hβ]
  | succ m ih =>
    rw [betaSeq_succ]
    have hterm_ord : (((negAlphaRescale q α)^[m + 1]) β).orderTop =
        ((((m + 1 : ℕ) : ℤ) * α.order + β.order : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (negAlphaRescale_iterate_ne_zero q hα hβ _),
        order_negAlphaRescale_iterate q hα hβ]
    have hlt :
        (betaSeq q α β (m + 1)).orderTop < (((negAlphaRescale q α)^[m + 1]) β).orderTop := by
      rw [ih, hterm_ord, WithTop.coe_lt_coe]
      have hmul : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) * α.order := mul_pos (by positivity) hpos
      omega
    rw [HahnSeries.orderTop_add_eq_left hlt, ih]

/-- When $\nu_0(\alpha) < 0$, every positive term $\beta_n$ ($n > 0$) has `orderTop` equal to
$(n - 1)\nu_0(\alpha) + \nu_0(\beta)$. -/
theorem orderTop_betaSeq_of_order_neg (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hneg : α.order < 0) {n : ℕ} (hn : 0 < n) :
    (betaSeq q α β n).orderTop = ((((n - 1 : ℕ) : ℤ) * α.order + β.order : ℤ) : WithTop ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.succ_sub_one]
  induction m with
  | zero =>
    rw [betaSeq_one, Nat.cast_zero, zero_mul, zero_add,
      HahnSeries.order_eq_orderTop_of_ne_zero hβ]
  | succ m ih =>
    rw [betaSeq_succ]
    have hterm_ord : (((negAlphaRescale q α)^[m + 1]) β).orderTop =
        ((((m + 1 : ℕ) : ℤ) * α.order + β.order : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (negAlphaRescale_iterate_ne_zero q hα hβ _),
        order_negAlphaRescale_iterate q hα hβ]
    have hlt :
        (((negAlphaRescale q α)^[m + 1]) β).orderTop < (betaSeq q α β (m + 1)).orderTop := by
      rw [ih, hterm_ord, WithTop.coe_lt_coe]
      push_cast
      linarith
    rw [HahnSeries.orderTop_add_eq_right hlt, hterm_ord]

/-- When $\nu_0(\alpha) > 0$, every positive term $\beta_n$ is nonzero. -/
theorem betaSeq_ne_zero_of_order_pos (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpos : 0 < α.order) {n : ℕ} (hn : 0 < n) : betaSeq q α β n ≠ 0 := by
  intro h
  have htop := orderTop_betaSeq_of_order_pos q hα hβ hpos hn
  rw [h, HahnSeries.orderTop_zero] at htop
  exact WithTop.top_ne_coe htop

/-- When $\nu_0(\alpha) > 0$, the valuation of $\beta_n$ ($n > 0$) equals $\nu_0(\beta)$. -/
theorem order_betaSeq_of_order_pos (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpos : 0 < α.order) {n : ℕ} (hn : 0 < n) : (betaSeq q α β n).order = β.order := by
  have htop := orderTop_betaSeq_of_order_pos q hα hβ hpos hn
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero
    (betaSeq_ne_zero_of_order_pos q hα hβ hpos hn)] at htop
  exact WithTop.coe_injective htop

/-- When $\nu_0(\alpha) < 0$, every positive term $\beta_n$ is nonzero. -/
theorem betaSeq_ne_zero_of_order_neg (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hneg : α.order < 0) {n : ℕ} (hn : 0 < n) : betaSeq q α β n ≠ 0 := by
  intro h
  have htop := orderTop_betaSeq_of_order_neg q hα hβ hneg hn
  rw [h, HahnSeries.orderTop_zero] at htop
  exact WithTop.top_ne_coe htop

/-- When $\nu_0(\alpha) < 0$, the valuation of $\beta_n$ ($n > 0$) equals
$(n - 1)\nu_0(\alpha) + \nu_0(\beta)$. -/
theorem order_betaSeq_of_order_neg (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hneg : α.order < 0) {n : ℕ} (hn : 0 < n) :
    (betaSeq q α β n).order = ((n - 1 : ℕ) : ℤ) * α.order + β.order := by
  have htop := orderTop_betaSeq_of_order_neg q hα hβ hneg hn
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero
    (betaSeq_ne_zero_of_order_neg q hα hβ hneg hn)] at htop
  exact WithTop.coe_injective htop

/-- Combined valuation formula for $\beta_n$ ($n > 0$) whenever $\alpha \ne 0$, $\beta \ne 0$, and
$\nu_0(\alpha) \ne 0$. -/
theorem order_betaSeq_of_order_ne_zero (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hord : α.order ≠ 0) {n : ℕ} (hn : 0 < n) :
    (betaSeq q α β n).order =
      if 0 < α.order then β.order else ((n - 1 : ℕ) : ℤ) * α.order + β.order := by
  split_ifs with hpos
  · exact order_betaSeq_of_order_pos q hα hβ hpos hn
  · exact order_betaSeq_of_order_neg q hα hβ (lt_of_le_of_ne (not_lt.mp hpos) hord) hn

/-- Non-vanishing of $\beta_n$ for every $n > 0$ whenever $\alpha \ne 0$, $\beta \ne 0$, and
$\nu_0(\alpha) \ne 0$. -/
theorem betaSeq_ne_zero_of_order_ne_zero (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hord : α.order ≠ 0) {n : ℕ} (hn : 0 < n) : betaSeq q α β n ≠ 0 := by
  rcases lt_or_gt_of_ne hord with hneg | hpos
  · exact betaSeq_ne_zero_of_order_neg q hα hβ hneg hn
  · exact betaSeq_ne_zero_of_order_pos q hα hβ hpos hn

/-- Pairwise distinctness of $\beta_j$ and $\beta_\ell$ for all $\ell < j$ whenever
$\alpha \ne 0$, $\beta \ne 0$, and $\nu_0(\alpha) \ne 0$. -/
theorem betaSeq_pairwise_ne_of_order_ne_zero (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hord : α.order ≠ 0) {j l : ℕ} (hlj : l < j) : betaSeq q α β j ≠ betaSeq q α β l :=
  (betaSeq_ne_zero_iff_pairwise_ne q hα j).mp
    (fun _ hm0 _ ↦ betaSeq_ne_zero_of_order_ne_zero q hα hβ hord hm0) j l hlj le_rfl

/-- Full injectivity of $n \mapsto \beta_n$ on $\mathbb{N}$ whenever $\alpha \ne 0$,
$\beta \ne 0$, and $\nu_0(\alpha) \ne 0$. -/
theorem betaSeq_injective_of_order_ne_zero (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hord : α.order ≠ 0) : Function.Injective (betaSeq q α β) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij.symm (betaSeq_pairwise_ne_of_order_ne_zero q hα hβ hord hlt)
  · rfl
  · exact absurd hij (betaSeq_pairwise_ne_of_order_ne_zero q hα hβ hord hgt)

/-- When $\alpha \ne 0$, $\beta \ne 0$, and $\nu_0(\alpha) \ne 0$, both the non-vanishing and
pairwise-distinctness conditions hold for every $n \in \mathbb{N}$. -/
theorem betaSeq_conditions_of_order_ne_zero (q : Rˣ) {α β : R⸨X⸩} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hord : α.order ≠ 0) (n : ℕ) :
    (∀ j : ℕ, 0 < j → j ≤ n → betaSeq q α β j ≠ 0) ∧
      (∀ j l : ℕ, l < j → j ≤ n → betaSeq q α β j ≠ betaSeq q α β l) :=
  ⟨fun _ hj0 _ ↦ betaSeq_ne_zero_of_order_ne_zero q hα hβ hord hj0,
    fun _ _ hlj _ ↦ betaSeq_pairwise_ne_of_order_ne_zero q hα hβ hord hlj⟩

end ValuationProperties

section GeneralIteratedOperators

variable {K : Type*} [Field K]

/-- Generalized iterated $q$-difference operator family $L_{n,k}^{\alpha,\beta}$ defined
recursively by $L_{n,0}^{\alpha,\beta} = 1$ and
$$L_{n,k+1}^{\alpha,\beta} = \frac{1}{\beta_{k+1}}
  \left(\alpha^{n-k}\sigma_q - (-1)^{n-k}\right) L_{n,k}^{\alpha,\beta}.$$ -/
noncomputable def genIteratedQDiffOp (q : Kˣ) (α β : K⸨X⸩) (n : ℕ) : ℕ → LaurentOp K q
  | 0 => 1
  | k + 1 =>
    (OreExtension.C (betaSeq q α β (k + 1))⁻¹ : LaurentOp K q) *
      ((OreExtension.C (α ^ (n - k)) : LaurentOp K q) * OreExtension.X -
        (OreExtension.C (algebraMap K K⸨X⸩ ((-1 : K) ^ (n - k))) : LaurentOp K q)) *
      genIteratedQDiffOp q α β n k

@[simp]
theorem genIteratedQDiffOp_zero (q : Kˣ) (α β : K⸨X⸩) (n : ℕ) :
    genIteratedQDiffOp q α β n 0 = 1 := by
  rfl

theorem genIteratedQDiffOp_succ (q : Kˣ) (α β : K⸨X⸩) (n k : ℕ) :
    genIteratedQDiffOp q α β n (k + 1) =
      (OreExtension.C (betaSeq q α β (k + 1))⁻¹ : LaurentOp K q) *
        ((OreExtension.C (α ^ (n - k)) : LaurentOp K q) * OreExtension.X -
          (OreExtension.C (algebraMap K K⸨X⸩ ((-1 : K) ^ (n - k))) : LaurentOp K q)) *
        genIteratedQDiffOp q α β n k := by
  rfl

theorem genIteratedQDiffOp_one (q : Kˣ) (α β : K⸨X⸩) (n : ℕ) :
    genIteratedQDiffOp q α β n 1 =
      (OreExtension.C β⁻¹ : LaurentOp K q) *
        ((OreExtension.C (α ^ n) : LaurentOp K q) * OreExtension.X -
          (OreExtension.C (algebraMap K K⸨X⸩ ((-1 : K) ^ n)) : LaurentOp K q)) := by
  simp [genIteratedQDiffOp_succ]

/-- The generalized $n$-th order $q$-difference operator
$L_n^{\alpha,\beta} = \frac{1}{\beta_n}(\alpha \sigma_q + 1)
\frac{1}{\beta_{n-1}}(\alpha^2 \sigma_q - 1) \cdots
\frac{1}{\beta_1}(\alpha^n \sigma_q - (-1)^n)$. -/
noncomputable def genQDiffOp (q : Kˣ) (α β : K⸨X⸩) (n : ℕ) : LaurentOp K q :=
  genIteratedQDiffOp q α β n n

/-- Definitional unfolding of `genQDiffOp`. -/
theorem genQDiffOp_def (q : Kˣ) (α β : K⸨X⸩) (n : ℕ) :
    genQDiffOp q α β n = genIteratedQDiffOp q α β n n := by
  rfl

/-- Explicit form of $L_1^{\alpha,\beta} = \beta^{-1}(\alpha \sigma_q + 1)$. -/
theorem genQDiffOp_one (q : Kˣ) (α β : K⸨X⸩) :
    genQDiffOp q α β 1 =
      (OreExtension.C β⁻¹ : LaurentOp K q) *
        ((OreExtension.C α : LaurentOp K q) * OreExtension.X + 1) := by
  rw [genQDiffOp_def, genIteratedQDiffOp_one, pow_one, pow_one, map_neg, map_one, map_neg,
    OreExtension.C_one, sub_neg_eq_add]

/-- Explicit form of $L_2^{\alpha,\beta} = \beta_2^{-1}(\alpha \sigma_q + 1)
\beta^{-1}(\alpha^2 \sigma_q - 1)$. -/
theorem genQDiffOp_two (q : Kˣ) (α β : K⸨X⸩) :
    genQDiffOp q α β 2 =
      (OreExtension.C (betaSeq q α β 2)⁻¹ : LaurentOp K q) *
        ((OreExtension.C α : LaurentOp K q) * OreExtension.X + 1) *
        ((OreExtension.C β⁻¹ : LaurentOp K q) *
          ((OreExtension.C (α ^ 2) : LaurentOp K q) * OreExtension.X - 1)) := by
  rw [genQDiffOp_def, genIteratedQDiffOp_succ, genIteratedQDiffOp_one]
  norm_num [OreExtension.C_one]

/-- Generalized denominator products
$A_{k;j} = \prod_{\ell \ne j,\, 0 \le \ell \le k}(\beta_j - \beta_\ell)$. -/
noncomputable def genDenomProd (q : Kˣ) (α β : K⸨X⸩) (k : ℕ) (j : Fin (k + 1)) : K⸨X⸩ :=
  nodeProd (fun i : Fin (k + 1) ↦ betaSeq q α β (i : ℕ)) j

/-- Definitional unfolding of `genDenomProd`. -/
theorem genDenomProd_def (q : Kˣ) (α β : K⸨X⸩) (k : ℕ) (j : Fin (k + 1)) :
    genDenomProd q α β k j = nodeProd (fun i : Fin (k + 1) ↦ betaSeq q α β (i : ℕ)) j := by
  rfl

@[simp]
theorem genDenomProd_zero (q : Kˣ) (α β : K⸨X⸩) (j : Fin 1) : genDenomProd q α β 0 j = 1 := by
  rw [genDenomProd_def]
  exact nodeProd_zero _ j

theorem genDenomProd_one_zero (q : Kˣ) (α β : K⸨X⸩) : genDenomProd q α β 1 0 = -β := by
  have herase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [genDenomProd_def, nodeProd_def, herase, prod_singleton]; simp

theorem genDenomProd_one_one (q : Kˣ) (α β : K⸨X⸩) : genDenomProd q α β 1 1 = β := by
  have herase : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [genDenomProd_def, nodeProd_def, herase, prod_singleton]; simp

/-- Non-vanishing of the generalized denominator products under $\alpha \ne 0$ and
$\beta_j \ne 0$ for $0 < j \le k$. -/
theorem genDenomProd_ne_zero (q : Kˣ) {α β : K⸨X⸩} (hα : α ≠ 0) {k : ℕ}
    (hβ : ∀ j : ℕ, 0 < j → j ≤ k → betaSeq q α β j ≠ 0) (j : Fin (k + 1)) :
    genDenomProd q α β k j ≠ 0 :=
  nodeProd_ne_zero (betaSeq_fin_injective q hα hβ) j

private lemma alpha_pow_mul_rescale_genDenomProd (q : Kˣ) (α β : K⸨X⸩) (k : ℕ) (j : Fin (k + 1))
    (hβj1 : betaSeq q α β ((j : ℕ) + 1) ≠ 0) :
    α ^ k * TauCeti.LaurentSeries.rescale q (genDenomProd q α β k j) =
      ((-1 : K) ^ k • (betaSeq q α β ((j : ℕ) + 1))⁻¹) * genDenomProd q α β (k + 1) j.succ := by
  have hcard : ((univ : Finset (Fin (k + 1))).erase j).card = k := by
    simp [card_erase_of_mem (mem_univ j)]
  have hprod_lhs :
      α ^ k * TauCeti.LaurentSeries.rescale q (genDenomProd q α β k j) =
        ∏ l ∈ (univ : Finset (Fin (k + 1))).erase j,
          (α * TauCeti.LaurentSeries.rescale q
            (betaSeq q α β (j : ℕ) - betaSeq q α β (l : ℕ))) := by
    rw [genDenomProd_def, nodeProd_def, map_prod,
      show α ^ k = ∏ _ ∈ (univ : Finset (Fin (k + 1))).erase j, α by rw [prod_const, hcard],
      ← prod_mul_distrib]
  have hfactor (l : Fin (k + 1)) :
      α * TauCeti.LaurentSeries.rescale q (betaSeq q α β (j : ℕ) - betaSeq q α β (l : ℕ)) =
        -(betaSeq q α β ((j : ℕ) + 1) - betaSeq q α β ((l : ℕ) + 1)) := by
    rw [map_sub, mul_sub, alpha_mul_rescale_betaSeq, alpha_mul_rescale_betaSeq]; ring
  rw [hprod_lhs]
  simp_rw [hfactor, prod_neg]
  rw [hcard]
  have h0_mem : (0 : Fin (k + 2)) ∈ (univ : Finset (Fin (k + 2))).erase j.succ :=
    mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, mem_univ 0⟩
  have hrhs_split :
      genDenomProd q α β (k + 1) j.succ =
        betaSeq q α β ((j : ℕ) + 1) *
          ∏ l ∈ (univ : Finset (Fin (k + 1))).erase j,
            (betaSeq q α β ((j : ℕ) + 1) - betaSeq q α β ((l : ℕ) + 1)) := by
    rw [genDenomProd_def, nodeProd_def, ← mul_prod_erase _ _ h0_mem]
    simp only [Fin.val_succ, Fin.val_zero, betaSeq_zero, sub_zero]
    congr 1
    have hmap : (univ : Finset (Fin (k + 1))).map (Fin.succAboveEmb (0 : Fin (k + 2))) =
        (univ : Finset (Fin (k + 2))).erase 0 := by
      ext x
      simp only [mem_map, mem_univ, Fin.succAboveEmb_apply, true_and, mem_erase, and_true]
      exact Fin.exists_succAbove_eq_iff
    have herase :
        ((univ : Finset (Fin (k + 2))).erase j.succ).erase 0 =
          ((univ : Finset (Fin (k + 1))).erase j).map (Fin.succAboveEmb (0 : Fin (k + 2))) := by
      rw [Finset.erase_right_comm, ← hmap]
      ext x
      simp only [mem_erase, mem_map, mem_univ, Fin.succAboveEmb_apply, true_and]
      constructor
      · rintro ⟨hxne, m, rfl⟩
        exact ⟨m, ⟨fun hmj ↦ hxne (congrArg _ hmj), trivial⟩, rfl⟩
      · rintro ⟨m, ⟨hmj, _⟩, rfl⟩
        exact ⟨fun h ↦ hmj (Fin.succAbove_right_injective h), m, rfl⟩
    rw [herase, Finset.prod_map]
    rfl
  rw [hrhs_split, smul_mul_assoc, ← mul_assoc, mul_comm _ (betaSeq q α β _), mul_assoc,
    ← mul_assoc (betaSeq q α β _), mul_inv_cancel₀ hβj1, one_mul,
    ← (algebraMap K K⸨X⸩).map_one, ← (algebraMap K K⸨X⸩).map_neg,
    ← (algebraMap K K⸨X⸩).map_pow, TauCeti.laurentSeries_algebraMap_mul_eq_smul]

private lemma genDenomProd_succ_castSucc (q : Kˣ) (α β : K⸨X⸩) (k : ℕ) (i : Fin (k + 1)) :
    genDenomProd q α β (k + 1) i.castSucc =
      (betaSeq q α β (i : ℕ) - betaSeq q α β (k + 1)) * genDenomProd q α β k i := by
  rw [genDenomProd_def, nodeProd_def, genDenomProd_def, nodeProd_def]
  have hlast_mem : Fin.last (k + 1) ∈ (univ : Finset (Fin (k + 2))).erase i.castSucc :=
    mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, mem_univ _⟩
  rw [← mul_prod_erase _ _ hlast_mem]
  simp only [Fin.val_castSucc, Fin.val_last]
  congr 1
  have herase :
      ((univ : Finset (Fin (k + 2))).erase i.castSucc).erase (Fin.last (k + 1)) =
        ((univ : Finset (Fin (k + 1))).erase i).map (Fin.castSuccEmb (n := k + 1)) := by
    rw [Finset.erase_right_comm]
    ext x
    simp only [mem_erase, mem_map, mem_univ, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hx_i, hx_last, _⟩
      refine ⟨x.castPred hx_last, ⟨fun h ↦ hx_i ?_, trivial⟩, Fin.castSucc_castPred x hx_last⟩
      have h1 := congrArg Fin.castSucc h
      rwa [Fin.castSucc_castPred x hx_last] at h1
    · rintro ⟨m, ⟨hm_i, _⟩, rfl⟩
      exact ⟨fun h ↦ hm_i (Fin.castSucc_injective _ h), Fin.castSucc_ne_last m, trivial⟩
  rw [herase, Finset.prod_map]
  rfl

private lemma sign_exp_succ_gen (n k : ℕ) (hk : k + 1 ≤ n) :
    (-1 : K) ^ ((k + 1) * (2 * n - (k + 1) + 1) / 2) =
      (-1 : K) ^ (n - k) * (-1 : K) ^ (k * (2 * n - k + 1) / 2) := by
  have hquad : (k + 1) * (2 * n - (k + 1) + 1) = 2 * (n - k) + k * (2 * n - k + 1) := by
    zify [show k ≤ n by omega, show k + 1 ≤ n by omega, show k + 1 ≤ 2 * n by omega,
      show k ≤ 2 * n by omega]
    ring
  rw [show (k + 1) * (2 * n - (k + 1) + 1) / 2 = (n - k) + k * (2 * n - k + 1) / 2 by omega,
    pow_add]

private lemma tri_nat_add_gen (k : ℕ) : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  have h : (k + 1) * k = 2 * k + k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Intermediate partial-fraction expansion for the generalized operator family: for
$\alpha \ne 0$, $\beta_j \ne 0$ ($0 < j \le n$), $\alpha \sigma_q f + f = \beta$, and
$1 \le k \le n$,
$$L_{n,k}^{\alpha,\beta}(f^n) = (-1)^{k(2n-k+1)/2}
  \sum_{j=0}^k \frac{1}{A_{k;j}}(f - \beta_j)^n.$$ -/
theorem genIteratedQDiffOp_apply_pow (q : Kˣ) {α β f : K⸨X⸩} (hα : α ≠ 0) {n k : ℕ}
    (hβ : ∀ j : ℕ, 0 < j → j ≤ n → betaSeq q α β j ≠ 0)
    (hf : α * TauCeti.LaurentSeries.rescale q f + f = β)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    apply q (genIteratedQDiffOp q α β n k) (f ^ n) =
      ((-1 : K) ^ (k * (2 * n - k + 1) / 2)) •
        ∑ j : Fin (k + 1), (genDenomProd q α β k j)⁻¹ * (f - betaSeq q α β (j : ℕ)) ^ n := by
  have hstep_f (j : ℕ) :
      α * TauCeti.LaurentSeries.rescale q (f - betaSeq q α β j) =
        -(f - betaSeq q α β (j + 1)) := by
    rw [map_sub, mul_sub, alpha_mul_rescale_betaSeq, eq_sub_of_add_eq hf]; ring
  have hneg_pow (g : K⸨X⸩) : (-g) ^ n = (-1 : K) ^ n • g ^ n := by
    have hsub : -g = algebraMap K K⸨X⸩ (-1 : K) * g := by
      rw [(algebraMap K K⸨X⸩).map_neg, (algebraMap K K⸨X⸩).map_one]; ring
    rw [hsub, mul_pow, ← (algebraMap K K⸨X⸩).map_pow,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul]
  have hres_smul (a : K) (x : K⸨X⸩) :
      TauCeti.LaurentSeries.rescale q (a • x) = a • TauCeti.LaurentSeries.rescale q x := by
    rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul, AlgEquiv.commutes,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul]
  induction k, hk1 using Nat.le_induction with
  | base =>
    rw [genIteratedQDiffOp_one, apply_mul, apply_C, apply_C_mul_X_sub]
    have hpow_n : α ^ n * TauCeti.LaurentSeries.rescale q (f ^ n) = (-1 : K) ^ n • (f - β) ^ n := by
      rw [map_pow, ← mul_pow, eq_sub_of_add_eq hf, show β - f = -(f - β) by ring, hneg_pow]
    rw [hpow_n, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, betaSeq_zero, betaSeq_one,
      genDenomProd_one_zero, genDenomProd_one_one, sub_zero,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul, show 1 * (2 * n - 1 + 1) / 2 = n by omega,
      inv_neg, neg_mul, ← smul_sub, mul_smul_comm]
    congr 1; ring
  | succ k hk1 ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hβ_k1 : betaSeq q α β (k + 1) ≠ 0 := hβ (k + 1) (by omega) hkn
    have hβ_le_k1 : ∀ j : ℕ, 0 < j → j ≤ k + 1 → betaSeq q α β j ≠ 0 :=
      fun j hj0 hjk ↦ hβ j hj0 (hjk.trans hkn)
    rw [genIteratedQDiffOp_succ, apply_mul, apply_mul, apply_C, apply_C_mul_X_sub, ih hkn',
      hres_smul, mul_smul_comm, mul_smul_comm, ← smul_sub, mul_smul_comm,
      sign_exp_succ_gen n k hkn, mul_comm ((-1 : K) ^ (n - k)), mul_smul]
    congr 1
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let B : Fin (k + 1) → K⸨X⸩ := fun j ↦
      (-1 : K) ^ (n - k) •
        (betaSeq q α β ((j : ℕ) + 1) * (genDenomProd q α β (k + 1) j.succ)⁻¹ *
          (f - betaSeq q α β ((j : ℕ) + 1)) ^ n)
    let Cterm : Fin (k + 1) → K⸨X⸩ := fun j ↦
      (-1 : K) ^ (n - k) •
        ((genDenomProd q α β k j)⁻¹ * (f - betaSeq q α β (j : ℕ)) ^ n)
    have hterm_eq :
        ∑ j : Fin (k + 1),
          (α ^ (n - k) *
              TauCeti.LaurentSeries.rescale q
                ((genDenomProd q α β k j)⁻¹ * (f - betaSeq q α β (j : ℕ)) ^ n) -
            algebraMap K K⸨X⸩ ((-1 : K) ^ (n - k)) *
              ((genDenomProd q α β k j)⁻¹ * (f - betaSeq q α β (j : ℕ)) ^ n)) =
        ∑ j : Fin (k + 1), (B j - Cterm j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      · have hβj1 : betaSeq q α β ((j : ℕ) + 1) ≠ 0 := hβ ((j : ℕ) + 1) (by omega) (by omega)
        have hα_split : α ^ (n - k) = (α ^ k)⁻¹ * α ^ n := by
          rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k hα), ← pow_add, Nat.add_sub_of_le hkn']
        have hdenom_inv :
            (α ^ k)⁻¹ * (TauCeti.LaurentSeries.rescale q (genDenomProd q α β k j))⁻¹ =
              (-1 : K) ^ k •
                (betaSeq q α β ((j : ℕ) + 1) * (genDenomProd q α β (k + 1) j.succ)⁻¹) := by
          rw [← mul_inv, alpha_pow_mul_rescale_genDenomProd q α β k j hβj1,
            ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, mul_inv, mul_inv, inv_inv,
            ← map_inv₀ (algebraMap K K⸨X⸩), ← inv_pow, inv_neg, inv_one,
            mul_assoc, TauCeti.laurentSeries_algebraMap_mul_eq_smul]
        have hstep_pow :
            α ^ n * TauCeti.LaurentSeries.rescale q ((f - betaSeq q α β (j : ℕ)) ^ n) =
              (-1 : K) ^ n • (f - betaSeq q α β ((j : ℕ) + 1)) ^ n := by
          rw [map_pow, ← mul_pow, hstep_f (j : ℕ), hneg_pow]
        calc α ^ (n - k) *
              TauCeti.LaurentSeries.rescale q
                ((genDenomProd q α β k j)⁻¹ * (f - betaSeq q α β (j : ℕ)) ^ n)
            = ((α ^ k)⁻¹ * (TauCeti.LaurentSeries.rescale q (genDenomProd q α β k j))⁻¹) *
                (α ^ n *
                  TauCeti.LaurentSeries.rescale q ((f - betaSeq q α β (j : ℕ)) ^ n)) := by
              rw [hα_split, map_mul, map_inv₀]; ring
          _ = ((-1 : K) ^ k * (-1 : K) ^ n) •
                (betaSeq q α β ((j : ℕ) + 1) * (genDenomProd q α β (k + 1) j.succ)⁻¹ *
                  (f - betaSeq q α β ((j : ℕ) + 1)) ^ n) := by
              rw [hdenom_inv, hstep_pow, smul_mul_smul_comm]
          _ = B j := by
              dsimp only [B]; congr 1
              rw [show (-1 : K) ^ n = (-1 : K) ^ k * (-1 : K) ^ (n - k) by
                    rw [← pow_add, Nat.add_sub_of_le hkn'],
                ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k), one_mul]
      · dsimp only [Cterm]
        rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul]
    rw [hterm_eq, Finset.sum_sub_distrib, Fin.sum_univ_castSucc (n := k) B,
      Fin.sum_univ_succ (n := k) Cterm, add_comm (Cterm 0), add_sub_add_comm,
      ← Finset.sum_sub_distrib]
    have hpair (j : Fin k) :
        B j.castSucc - Cterm j.succ =
          (-1 : K) ^ (n - k) •
            (betaSeq q α β (k + 1) *
              ((genDenomProd q α β (k + 1) j.castSucc.succ)⁻¹ *
                (f - betaSeq q α β ((j : ℕ) + 1)) ^ n)) := by
      dsimp only [B, Cterm]
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [← smul_sub]
      congr 1
      have hsub_ne : betaSeq q α β ((j : ℕ) + 1) - betaSeq q α β (k + 1) ≠ 0 := by
        have hpair_ne := (betaSeq_ne_zero_iff_pairwise_ne q hα (k + 1)).mp hβ_le_k1
        exact sub_ne_zero.mpr (hpair_ne (k + 1) ((j : ℕ) + 1) (by omega) le_rfl).symm
      have hsucc := genDenomProd_succ_castSucc q α β k j.succ
      simp only [Fin.castSucc_succ, Fin.val_succ] at hsucc
      have hinv_k :
          (genDenomProd q α β k j.succ)⁻¹ =
            (betaSeq q α β ((j : ℕ) + 1) - betaSeq q α β (k + 1)) *
              (genDenomProd q α β (k + 1) j.castSucc.succ)⁻¹ := by
        rw [hsucc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
      rw [hinv_k]; ring
    have hC0 : -Cterm 0 =
        (-1 : K) ^ (n - k) •
          (betaSeq q α β (k + 1) *
            ((genDenomProd q α β (k + 1) 0)⁻¹ * (f - betaSeq q α β 0) ^ n)) := by
      dsimp only [Cterm]
      rw [← smul_neg, Fin.val_zero]
      congr 1
      have hsucc0 := genDenomProd_succ_castSucc q α β k 0
      simp only [Fin.castSucc_zero, Fin.val_zero, betaSeq_zero, zero_sub] at hsucc0
      have hinv0 :
          -(genDenomProd q α β k 0)⁻¹ =
            betaSeq q α β (k + 1) * (genDenomProd q α β (k + 1) 0)⁻¹ := by
        rw [hsucc0, mul_inv, inv_neg, neg_mul, mul_neg, ← mul_assoc,
          mul_inv_cancel₀ hβ_k1, one_mul]
      rw [← neg_mul, hinv0]; ring
    have hBlast : B (Fin.last k) =
        (-1 : K) ^ (n - k) •
          (betaSeq q α β (k + 1) *
            ((genDenomProd q α β (k + 1) (Fin.last k).succ)⁻¹ *
              (f - betaSeq q α β (k + 1)) ^ n)) := by
      dsimp only [B]; simp only [Fin.val_last]; rw [mul_assoc]
    simp_rw [hpair]
    rw [sub_eq_add_neg, hC0, hBlast]
    have hrhs_split :
        ∑ j : Fin (k + 2), (genDenomProd q α β (k + 1) j)⁻¹ * (f - betaSeq q α β (j : ℕ)) ^ n =
          (∑ j : Fin k, (genDenomProd q α β (k + 1) j.castSucc.succ)⁻¹ *
              (f - betaSeq q α β ((j : ℕ) + 1)) ^ n) +
            ((genDenomProd q α β (k + 1) (Fin.last k).succ)⁻¹ * (f - betaSeq q α β (k + 1)) ^ n +
              (genDenomProd q α β (k + 1) 0)⁻¹ * (f - betaSeq q α β 0) ^ n) := by
      rw [Fin.sum_univ_succ, add_comm ((genDenomProd q α β (k + 1) 0)⁻¹ * _),
        Fin.sum_univ_castSucc (n := k), add_assoc]
      rfl
    rw [← Finset.smul_sum, ← smul_add, ← smul_add, ← Finset.mul_sum, ← mul_add, ← mul_add,
      ← hrhs_split, mul_smul_comm, ← mul_assoc, inv_mul_cancel₀ hβ_k1, one_mul]

private lemma sign_exp_zero_left_succ (n k : ℕ) (hk : k + 1 ≤ n) :
    (-1 : K) ^ ((k + 1) * (2 * n - (k + 1) + 3) / 2) =
      (-1 : K) ^ (n - k + 1) * (-1 : K) ^ (k * (2 * n - k + 3) / 2) := by
  have hquad : (k + 1) * (2 * n - (k + 1) + 3) = 2 * (n - k + 1) + k * (2 * n - k + 3) := by
    zify [show k ≤ n by omega, show k + 1 ≤ n by omega, show k + 1 ≤ 2 * n by omega,
      show k ≤ 2 * n by omega]
    ring
  rw [show (k + 1) * (2 * n - (k + 1) + 3) / 2 = (n - k + 1) + k * (2 * n - k + 3) / 2 by omega,
    pow_add]

private lemma genIteratedQDiffOp_apply_pow_zero_left (q : Kˣ) {β : K⸨X⸩} (hβ : β ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    apply q (genIteratedQDiffOp q 0 β n k) (β ^ n) =
      ((-1 : K) ^ (k * (2 * n - k + 3) / 2)) • β ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    rw [genIteratedQDiffOp_succ, apply_mul, apply_mul, apply_C, apply_C_mul_X_sub, ih hkn',
      betaSeq_zero_left q β (Nat.succ_pos k), zero_pow (by omega : n - k ≠ 0), zero_mul, zero_sub,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul, smul_smul, ← neg_smul, mul_smul_comm]
    have hpow_step : β⁻¹ * β ^ (n - k) = β ^ (n - (k + 1)) := by
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ', ← mul_assoc, inv_mul_cancel₀ hβ,
        one_mul]
    rw [hpow_step, sign_exp_zero_left_succ n k hkn, pow_succ', neg_one_mul, neg_mul]

/-- Generalized power identity: for any $n \ge 1$ and formal Laurent series
$\alpha, \beta, f \in K\llparenthesis X\rrparenthesis$ satisfying $\alpha \sigma_q f + f = \beta$
and $\beta_j \ne 0$ for all $0 < j \le n$,
$$L_n^{\alpha,\beta}(f^n) = (-1)^{n(n-1)/2}.$$ -/
theorem genQDiffOp_apply_pow (q : Kˣ) {α β f : K⸨X⸩} {n : ℕ} (hn : 1 ≤ n)
    (hf : α * TauCeti.LaurentSeries.rescale q f + f = β)
    (hβ : ∀ j : ℕ, 0 < j → j ≤ n → betaSeq q α β j ≠ 0) :
    apply q (genQDiffOp q α β n) (f ^ n) =
      algebraMap K K⸨X⸩ ((-1 : K) ^ (n * (n - 1) / 2)) := by
  rw [genQDiffOp_def]
  by_cases hα : α = 0
  · subst hα
    have hfβ : f = β := by simpa using hf
    have hβne : β ≠ 0 := by simpa only [betaSeq_one] using hβ 1 Nat.one_pos hn
    rw [hfβ, genIteratedQDiffOp_apply_pow_zero_left q hβne le_rfl, Nat.sub_self, pow_zero,
      ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, mul_one]
    congr 1
    have hmul : n * (2 * n - n + 3) = n * (n - 1) + 4 * n := by
      zify [show n ≤ 2 * n by omega, show 1 ≤ n by omega]; ring
    rw [show n * (2 * n - n + 3) / 2 = n * (n - 1) / 2 + 2 * n by omega, pow_add,
      Even.neg_one_pow (even_two_mul n), mul_one]
  · rw [genIteratedQDiffOp_apply_pow q hα hβ hf hn le_rfl]
    let nodes : Fin (n + 1) → K⸨X⸩ := fun j ↦ betaSeq q α β (j : ℕ)
    have hsym := sym_partial_fraction_eval (K := K⸨X⸩) (A := K⸨X⸩)
      (betaSeq_fin_injective q hα hβ) f
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at hsym
    change ((-1 : K) ^ (n * (2 * n - n + 1) / 2)) •
      ∑ j : Fin (n + 1), (nodeProd nodes j)⁻¹ * (f - nodes j) ^ n = _
    rw [hsym, ← (algebraMap K K⸨X⸩).map_one, ← (algebraMap K K⸨X⸩).map_neg,
      ← (algebraMap K K⸨X⸩).map_pow, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
      ← (algebraMap K K⸨X⸩).map_mul, ← pow_add]
    congr 1
    have hexp : n * (2 * n - n + 1) / 2 + n = n * (n - 1) / 2 + 2 * n := by
      rw [show 2 * n - n + 1 = n + 1 by omega, mul_comm n (n + 1), ← tri_nat_add_gen n]; ring
    rw [hexp, pow_add, Even.neg_one_pow (even_two_mul n), mul_one]

/-- Generalized power identity under the valuation non-vanishing criterion: when $\alpha \ne 0$,
$\beta \ne 0$, $\nu_0(\alpha) \ne 0$, and $\alpha \sigma_q f + f = \beta$, one has
$L_n^{\alpha,\beta}(f^n) = (-1)^{n(n-1)/2}$ for every $n \ge 1$. -/
theorem genQDiffOp_apply_pow_of_order_ne_zero (q : Kˣ) {α β f : K⸨X⸩} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hord : α.order ≠ 0)
    (hf : α * TauCeti.LaurentSeries.rescale q f + f = β) :
    apply q (genQDiffOp q α β n) (f ^ n) =
      algebraMap K K⸨X⸩ ((-1 : K) ^ (n * (n - 1) / 2)) :=
  genQDiffOp_apply_pow q hn hf fun _ hj0 _ ↦ betaSeq_ne_zero_of_order_ne_zero q hα hβ hord hj0

end GeneralIteratedOperators

end Papers.arxiv_2107_03536
