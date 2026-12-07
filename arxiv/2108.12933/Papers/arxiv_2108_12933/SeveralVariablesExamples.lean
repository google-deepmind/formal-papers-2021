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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2108_12933.SeveralVariablesDefs

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Papers.arxiv_2108_12933.SeveralVariablesCalculus

/-!
# Multivariate Polynomials and Rational Benchmarks for Higher-Order WLUD

This module proves that every multivariate polynomial over an ordered field `𝒩` is `WLUD^∞` on
any open set and constructs an explicit non-polynomial `WLUD^∞` multivariate rational benchmark
`F(x) = (1 - x₀ - x₁)⁻¹` on `{x : Fin 2 → 𝒩 | maxNorm x < 1 / 6}` under standard Lean axioms,
following Section 3 of Khodr Shamseddine, *On the analyticity of $\mathrm{WLUD}^\infty$
functions of one variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete
non-Archimedean valued field*, `arXiv:2108.12933v2`.

## Main declarations

* `MvPolynomial.isWLUDMvInftyOn`: every multivariate polynomial evaluation
  `x ↦ MvPolynomial.eval x P` is `WLUD^∞` on any open set `Ω`.
* `Nonarchimedean.rationalBenchmarkFun`, `Nonarchimedean.rationalBenchmarkDomain`: benchmark
  function `F(x) = (1 - x₀ - x₁)⁻¹` on `{x : Fin 2 → 𝒩 | maxNorm x < 1 / 6}`.
* `Nonarchimedean.rationalBenchmark_iterPartialDeriv`: exact formula
  `∂^l F(x) = j! * (1 - x₀ - x₁)⁻¹ ^ (j + 1)` on `rationalBenchmarkDomain`.
* `Nonarchimedean.rationalBenchmark_isWLUDMvOrderWithRadiusAt_of_mem`,
  `Nonarchimedean.rationalBenchmark_isWLUDMvOrderWithRadiusAt`,
  `Nonarchimedean.rationalBenchmark_isWLUDMvInftyOn`: explicit uniform radius witnesses and
  `WLUD^∞` regularity for `F`.

## Source correspondence

* Section 3, Definitions `` and `` (lines 382–406):
  multivariate polynomial inclusion in `WLUD^∞` and concrete non-polynomial `WLUD^∞` benchmark.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_12933

namespace Nonarchimedean

section MvPolynomialWLUD

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

private noncomputable def mvIterPDeriv {n : ℕ} :
    ∀ {j : ℕ}, (Fin j → Fin n) → MvPolynomial (Fin n) 𝒩 → MvPolynomial (Fin n) 𝒩
  | 0, _, P => P
  | j + 1, l, P => MvPolynomial.pderiv (l 0) (mvIterPDeriv (fun r : Fin j ↦ l r.succ) P)

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma hasPartialDerivAt_mvEval_monomial {n : ℕ} (s : Fin n →₀ ℕ) (c : 𝒩)
    (j : Fin n) (x₀ : Fin n → 𝒩) :
    HasPartialDerivAt j (fun x ↦ MvPolynomial.eval x (MvPolynomial.monomial s c))
      (MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.monomial s c))) x₀ := by
  classical
  have hfun : (fun x : Fin n → 𝒩 ↦ MvPolynomial.eval x (MvPolynomial.monomial s c)) =
      fun x ↦ (c * ∏ i ∈ Finset.univ.erase j, x i ^ s i) * x j ^ s j := by
    ext x
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hp : MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.monomial s c)) =
      (c * ∏ i ∈ Finset.univ.erase j, x₀ i ^ s i) * ((s j : 𝒩) * x₀ j ^ (s j - 1)) := by
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (by simp)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∏ i ∈ Finset.univ.erase j, x₀ i ^ ((s - Finsupp.single j (1 : ℕ)) i) =
        ∏ i ∈ Finset.univ.erase j, x₀ i ^ s i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
    rw [hrest, Finsupp.tsub_apply, Finsupp.single_eq_same]
    ring
  rw [hp]
  have hpow : ∀ m : ℕ, HasPartialDerivAt j (fun x ↦ x j ^ m) ((m : 𝒩) * x₀ j ^ (m - 1)) x₀ := by
    intro m
    induction m with
    | zero => simpa using hasPartialDerivAt_const j 1 x₀
    | succ m ih =>
      simp only [pow_succ, Nat.add_sub_cancel]
      have hid : HasPartialDerivAt j (fun x ↦ x j) 1 x₀ := by
        simpa using hasPartialDerivAt_coord j j x₀
      have hmul := ih.mul hid
      have hd : (m : 𝒩) * x₀ j ^ (m - 1) * x₀ j + x₀ j ^ m * 1 =
          ((m + 1 : ℕ) : 𝒩) * x₀ j ^ m := by
        cases m with
        | zero => simp
        | succ m =>
          have hpow1 : x₀ j ^ m * x₀ j = x₀ j ^ (m + 1) := by rw [pow_succ]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [mul_assoc, hpow1]
          ring
      rwa [hd] at hmul
  have h_const_eval : ∀ t : 𝒩,
      c * (∏ i ∈ Finset.univ.erase j, Function.update x₀ j (x₀ j + t) i ^ s i) =
        c * (∏ i ∈ Finset.univ.erase j, x₀ i ^ s i) := by
    intro t
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  intro ε hε
  let K : 𝒩 := |c * ∏ i ∈ Finset.univ.erase j, x₀ i ^ s i| + 1
  have hK : 0 < K := by positivity
  rcases hpow (s j) (ε / K) (div_pos hε hK) with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hev1 : (fun x ↦ MvPolynomial.eval x (MvPolynomial.monomial s c))
      (Function.update x₀ j (x₀ j + t)) =
      (c * ∏ i ∈ Finset.univ.erase j, Function.update x₀ j (x₀ j + t) i ^ s i) *
        Function.update x₀ j (x₀ j + t) j ^ s j := congr_fun hfun _
  have hev0 : (fun x ↦ MvPolynomial.eval x (MvPolynomial.monomial s c)) x₀ =
      (c * ∏ i ∈ Finset.univ.erase j, x₀ i ^ s i) * x₀ j ^ s j := congr_fun hfun _
  rw [hev1, hev0, h_const_eval t]
  set A := c * ∏ i ∈ Finset.univ.erase j, x₀ i ^ s i
  have h_id : A * Function.update x₀ j (x₀ j + t) j ^ s j - A * x₀ j ^ s j -
      A * ((s j : 𝒩) * x₀ j ^ (s j - 1)) * t =
      A * (Function.update x₀ j (x₀ j + t) j ^ s j - x₀ j ^ s j -
        (s j : 𝒩) * x₀ j ^ (s j - 1) * t) := by ring
  rw [h_id, abs_mul]
  have hA : |A| ≤ K := le_add_of_nonneg_right zero_le_one
  calc
    |A| * |Function.update x₀ j (x₀ j + t) j ^ s j - x₀ j ^ s j -
        (s j : 𝒩) * x₀ j ^ (s j - 1) * t|
      ≤ K * (ε / K * |t|) := mul_le_mul hA (hb t ht) (abs_nonneg _) hK.le
    _ = ε * |t| := by field_simp [hK.ne']

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma hasPartialDerivAt_mvEval {n : ℕ} (P : MvPolynomial (Fin n) 𝒩) (j : Fin n)
    (x₀ : Fin n → 𝒩) :
    HasPartialDerivAt j (fun x ↦ MvPolynomial.eval x P)
      (MvPolynomial.eval x₀ (MvPolynomial.pderiv j P)) x₀ := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simpa [map_add] using hP.add hQ
  | monomial s c =>
    exact hasPartialDerivAt_mvEval_monomial s c j x₀

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma partialDeriv_mvEval {n : ℕ} (P : MvPolynomial (Fin n) 𝒩) (j : Fin n) :
    partialDeriv j (fun x ↦ MvPolynomial.eval x P) =
      fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv j P) := by
  ext x
  exact (hasPartialDerivAt_mvEval P j x).partialDeriv_eq

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma iterPartialDeriv_mvEval {n j : ℕ} (l : Fin j → Fin n)
    (P : MvPolynomial (Fin n) 𝒩) :
    iterPartialDeriv l (fun x ↦ MvPolynomial.eval x P) =
      fun x ↦ MvPolynomial.eval x (mvIterPDeriv l P) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterPartialDeriv_succ, ih (fun r ↦ l r.succ), partialDeriv_mvEval]
    rfl

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma mvIterPDeriv_pderiv_comm {n j : ℕ} (s : Fin j → Fin n) (i : Fin n)
    (P : MvPolynomial (Fin n) 𝒩) :
    mvIterPDeriv s (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (mvIterPDeriv s P) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mvIterPDeriv]
    rw [ih (fun r ↦ s r.succ), MvPolynomial.pderiv_comm]

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma hasScalarFrechetDerivAt_const {n : ℕ} (c : 𝒩) (x₀ : Fin n → 𝒩) :
    HasScalarFrechetDerivAt (fun _ : Fin n → 𝒩 ↦ c) 0 x₀ := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
  simpa using mul_nonneg hε.le (maxNorm_nonneg (x - x₀))

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma hasScalarFrechetDerivAt_coord {n : ℕ} (i : Fin n) (x₀ : Fin n → 𝒩) :
    HasScalarFrechetDerivAt (fun x : Fin n → 𝒩 ↦ x i) (LinearMap.proj i) x₀ := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
  simpa [LinearMap.proj_apply] using mul_nonneg hε.le (maxNorm_nonneg (x - x₀))

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma hasScalarFrechetDerivAt_add {n : ℕ} {f g : (Fin n → 𝒩) → 𝒩}
    {Lf Lg : (Fin n → 𝒩) →ₗ[𝒩] 𝒩} {x₀ : Fin n → 𝒩}
    (hf : HasScalarFrechetDerivAt f Lf x₀) (hg : HasScalarFrechetDerivAt g Lg x₀) :
    HasScalarFrechetDerivAt (fun x ↦ f x + g x) (Lf + Lg) x₀ := by
  intro ε hε
  rcases hf (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁⟩
  rcases hg (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hid : f x + g x - (f x₀ + g x₀) - (Lf + Lg) (x - x₀) =
      (f x - f x₀ - Lf (x - x₀)) + (g x - g x₀ - Lg (x - x₀)) := by
    simp only [LinearMap.add_apply]; ring
  rw [hid]
  calc
    |(f x - f x₀ - Lf (x - x₀)) + (g x - g x₀ - Lg (x - x₀))|
      ≤ |f x - f x₀ - Lf (x - x₀)| + |g x - g x₀ - Lg (x - x₀)| := abs_add_le _ _
    _ ≤ ε / 2 * maxNorm (x - x₀) + ε / 2 * maxNorm (x - x₀) :=
      add_le_add (hb₁ x (hx.trans_le (min_le_left _ _)))
        (hb₂ x (hx.trans_le (min_le_right _ _)))
    _ = ε * maxNorm (x - x₀) := by ring

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma hasScalarFrechetDerivAt_mul {n : ℕ} {f g : (Fin n → 𝒩) → 𝒩}
    {Lf Lg : (Fin n → 𝒩) →ₗ[𝒩] 𝒩} {x₀ : Fin n → 𝒩}
    (hf : HasScalarFrechetDerivAt f Lf x₀) (hg : HasScalarFrechetDerivAt g Lg x₀) :
    HasScalarFrechetDerivAt (fun x ↦ f x * g x) (g x₀ • Lf + f x₀ • Lg) x₀ := by
  let Cf : 𝒩 := ∑ j : Fin n, |Lf (Pi.single j 1)|
  let Cg : 𝒩 := ∑ j : Fin n, |Lg (Pi.single j 1)|
  have hCf_nonneg : 0 ≤ Cf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCg_nonneg : 0 ≤ Cg := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCf1 : 0 < Cf + 1 := by linarith
  have hCg1 : 0 < Cg + 1 := by linarith
  have hBf : 0 < |f x₀| + 1 := by positivity
  have hBg : 0 < |g x₀| + 2 := by positivity
  have hLf_le : ∀ v : Fin n → 𝒩, |Lf v| ≤ Cf * maxNorm v := by
    intro v
    have h2' := abs_apply_le_maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lf) v) 0
    have h3' := maxNorm_linearMap_le (LinearMap.pi fun _ : Fin 1 ↦ Lf) v
    have hC : (∑ _ : Fin 1, ∑ j : Fin n,
        |(LinearMap.pi fun _ : Fin 1 ↦ Lf) (Pi.single j 1) 0|) = Cf := by simp [Cf]
    have h3'' : maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lf) v) ≤ Cf * maxNorm v := by
      simpa [hC] using h3'
    exact h2'.trans h3''
  have hLg_le : ∀ v : Fin n → 𝒩, |Lg v| ≤ Cg * maxNorm v := by
    intro v
    have h2' := abs_apply_le_maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lg) v) 0
    have h3' := maxNorm_linearMap_le (LinearMap.pi fun _ : Fin 1 ↦ Lg) v
    have hC : (∑ _ : Fin 1, ∑ j : Fin n,
        |(LinearMap.pi fun _ : Fin 1 ↦ Lg) (Pi.single j 1) 0|) = Cg := by simp [Cg]
    have h3'' : maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lg) v) ≤ Cg * maxNorm v := by
      simpa [hC] using h3'
    exact h2'.trans h3''
  intro ε hε
  rcases hf (ε / (3 * (|g x₀| + 2))) (div_pos hε (by positivity)) with ⟨δ₁, hδ₁, hb₁⟩
  rcases hg (ε / (3 * (|f x₀| + 1))) (div_pos hε (by positivity)) with ⟨δ₂, hδ₂, hb₂⟩
  rcases hg 1 zero_lt_one with ⟨δg₀, hδg₀, hbg₀⟩
  let η : 𝒩 := min 1 (ε / (3 * (Cf + 1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨min (min δ₁ δ₂) (min δg₀ (η / (Cg + 1))),
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδg₀ (div_pos hη hCg1)), fun y hy ↦ ?_⟩
  have hy₁ : maxNorm (y - x₀) < δ₁ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy₂ : maxNorm (y - x₀) < δ₂ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hyg₀ : maxNorm (y - x₀) < δg₀ := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyη : maxNorm (y - x₀) < η / (Cg + 1) :=
    hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hg_diff : |g y - g x₀| ≤ η := by
    have hdiff_g : |g y - g x₀| ≤ (Cg + 1) * maxNorm (y - x₀) := by
      have hsplit : g y - g x₀ = (g y - g x₀ - Lg (y - x₀)) + Lg (y - x₀) := by ring
      have htri : |g y - g x₀| ≤ |g y - g x₀ - Lg (y - x₀)| + |Lg (y - x₀)| := by
        conv_lhs => rw [hsplit]
        exact abs_add_le _ _
      calc
        |g y - g x₀| ≤ |g y - g x₀ - Lg (y - x₀)| + |Lg (y - x₀)| := htri
        _ ≤ 1 * maxNorm (y - x₀) + Cg * maxNorm (y - x₀) :=
          add_le_add (hbg₀ y hyg₀) (hLg_le (y - x₀))
        _ = (Cg + 1) * maxNorm (y - x₀) := by ring
    exact le_of_lt (by
      calc
        |g y - g x₀| ≤ (Cg + 1) * maxNorm (y - x₀) := hdiff_g
        _ < (Cg + 1) * (η / (Cg + 1)) := mul_lt_mul_of_pos_left hyη hCg1
        _ = η := mul_div_cancel₀ η hCg1.ne')
  have hgy : |g y| ≤ |g x₀| + 2 := by
    have h1' : |g y| ≤ |g x₀| + |g y - g x₀| := by
      simpa [add_comm] using abs_add_le (g x₀) (g y - g x₀)
    have hη1 : η ≤ 1 := min_le_left _ _
    linarith
  have hid : f y * g y - f x₀ * g x₀ - (g x₀ • Lf + f x₀ • Lg) (y - x₀) =
      (f y - f x₀ - Lf (y - x₀)) * g y + f x₀ * (g y - g x₀ - Lg (y - x₀)) +
        Lf (y - x₀) * (g y - g x₀) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hp1 : |(f y - f x₀ - Lf (y - x₀)) * g y| ≤ ε / 3 * maxNorm (y - x₀) := by
    rw [abs_mul]
    have hnn : 0 ≤ ε / (3 * (|g x₀| + 2)) * maxNorm (y - x₀) :=
      mul_nonneg (div_nonneg hε.le (by positivity)) (maxNorm_nonneg _)
    calc
      |f y - f x₀ - Lf (y - x₀)| * |g y|
        ≤ (ε / (3 * (|g x₀| + 2)) * maxNorm (y - x₀)) * (|g x₀| + 2) :=
          mul_le_mul (hb₁ y hy₁) hgy (abs_nonneg _) hnn
      _ = ε / 3 * maxNorm (y - x₀) := by field_simp [hBg.ne']
  have hp2 : |f x₀ * (g y - g x₀ - Lg (y - x₀))| ≤ ε / 3 * maxNorm (y - x₀) := by
    rw [abs_mul]
    calc
      |f x₀| * |g y - g x₀ - Lg (y - x₀)|
        ≤ (|f x₀| + 1) * (ε / (3 * (|f x₀| + 1)) * maxNorm (y - x₀)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (hb₂ y hy₂) (abs_nonneg _) hBf.le
      _ = ε / 3 * maxNorm (y - x₀) := by field_simp [hBf.ne']
  have hp3 : |Lf (y - x₀) * (g y - g x₀)| ≤ ε / 3 * maxNorm (y - x₀) := by
    rw [abs_mul]
    have hCf_le : Cf ≤ Cf + 1 := le_add_of_nonneg_right zero_le_one
    have hη_le : η ≤ ε / (3 * (Cf + 1)) := min_le_right _ _
    have hnn : 0 ≤ (Cf + 1) * maxNorm (y - x₀) := mul_nonneg hCf1.le (maxNorm_nonneg _)
    calc
      |Lf (y - x₀)| * |g y - g x₀|
        ≤ ((Cf + 1) * maxNorm (y - x₀)) * (ε / (3 * (Cf + 1))) :=
          mul_le_mul ((hLf_le (y - x₀)).trans (mul_le_mul_of_nonneg_right hCf_le
            (maxNorm_nonneg _))) (hg_diff.trans hη_le) (abs_nonneg _) hnn
      _ = ε / 3 * maxNorm (y - x₀) := by field_simp [hCf1.ne']
  rw [hid]
  calc
    |(f y - f x₀ - Lf (y - x₀)) * g y + f x₀ * (g y - g x₀ - Lg (y - x₀)) +
        Lf (y - x₀) * (g y - g x₀)|
      ≤ |(f y - f x₀ - Lf (y - x₀)) * g y + f x₀ * (g y - g x₀ - Lg (y - x₀))| +
          |Lf (y - x₀) * (g y - g x₀)| := abs_add_le _ _
    _ ≤ |(f y - f x₀ - Lf (y - x₀)) * g y| + |f x₀ * (g y - g x₀ - Lg (y - x₀))| +
          |Lf (y - x₀) * (g y - g x₀)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε / 3 * maxNorm (y - x₀) + ε / 3 * maxNorm (y - x₀) + ε / 3 * maxNorm (y - x₀) :=
      add_le_add (add_le_add hp1 hp2) hp3
    _ = ε * maxNorm (y - x₀) := by ring

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma isScalarFrechetDiffAt_mvEval {n : ℕ} (P : MvPolynomial (Fin n) 𝒩)
    (x₀ : Fin n → 𝒩) :
    IsScalarFrechetDiffAt (fun x ↦ MvPolynomial.eval x P) x₀ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, by simpa using hasScalarFrechetDerivAt_const c x₀⟩
  | add P Q hP hQ =>
    rcases hP with ⟨LP, hLP⟩
    rcases hQ with ⟨LQ, hLQ⟩
    exact ⟨LP + LQ, by simpa [map_add] using hasScalarFrechetDerivAt_add hLP hLQ⟩
  | mul_X P i hP =>
    rcases hP with ⟨LP, hLP⟩
    have hX := hasScalarFrechetDerivAt_coord i x₀
    exact ⟨_, by simpa [map_mul, MvPolynomial.eval_X] using hasScalarFrechetDerivAt_mul hLP hX⟩

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma hasMvIterDiffOn_mvEval {n k : ℕ} (P : MvPolynomial (Fin n) 𝒩)
    (Ω : Set (Fin n → 𝒩)) :
    HasMvIterDiffOn k (fun x ↦ MvPolynomial.eval x P) Ω := by
  induction k generalizing P with
  | zero => exact trivial
  | succ k ih =>
    rw [hasMvIterDiffOn_succ]
    refine ⟨fun x _ ↦ isScalarFrechetDiffAt_mvEval P x, fun l ↦ ?_⟩
    have hcongr : (fun x ↦ partialDeriv l (fun y ↦ MvPolynomial.eval y P) x) =
        fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv l P) :=
      partialDeriv_mvEval P l
    simpa only [hcongr] using ih (MvPolynomial.pderiv l P)

private noncomputable def linePoly {n : ℕ} (P : MvPolynomial (Fin n) 𝒩)
    (ξ v : Fin n → 𝒩) : Polynomial 𝒩 :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i ↦ Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) P

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_C {n : ℕ} (c : 𝒩) (ξ v : Fin n → 𝒩) :
    linePoly (MvPolynomial.C c) ξ v = Polynomial.C c := by
  simp [linePoly]

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_X {n : ℕ} (i : Fin n) (ξ v : Fin n → 𝒩) :
    linePoly (MvPolynomial.X i) ξ v = Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X := by
  simp [linePoly]

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_add {n : ℕ} (P Q : MvPolynomial (Fin n) 𝒩) (ξ v : Fin n → 𝒩) :
    linePoly (P + Q) ξ v = linePoly P ξ v + linePoly Q ξ v := by
  simp [linePoly]

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_mul {n : ℕ} (P Q : MvPolynomial (Fin n) 𝒩) (ξ v : Fin n → 𝒩) :
    linePoly (P * Q) ξ v = linePoly P ξ v * linePoly Q ξ v := by
  simp [linePoly]

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_eval_one {n : ℕ} (P : MvPolynomial (Fin n) 𝒩) (ξ v : Fin n → 𝒩) :
    (linePoly P ξ v).eval 1 = MvPolynomial.eval (ξ + v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linePoly_C]
  | add P Q hP hQ => simp [linePoly_add, hP, hQ]
  | mul_X P i hP => simp [linePoly_mul, linePoly_X, hP]

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_derivative {n : ℕ} (P : MvPolynomial (Fin n) 𝒩) (ξ v : Fin n → 𝒩) :
    Polynomial.derivative (linePoly P ξ v) =
      ∑ i : Fin n, Polynomial.C (v i) * linePoly (MvPolynomial.pderiv i P) ξ v := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [linePoly]
  | add P Q hP hQ =>
    simp only [linePoly_add, map_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P i hP =>
    simp only [linePoly_mul, linePoly_X, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_C, zero_add, Polynomial.derivative_X,
      mul_one, hP, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    simp only [Finset.sum_mul, linePoly_add, linePoly_mul, linePoly_X]
    have hsplit : (∑ j : Fin n, Polynomial.C (v j) *
        (linePoly (MvPolynomial.pderiv j P) ξ v *
          (Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) +
          linePoly P ξ v * linePoly (Pi.single (M := fun _ ↦ MvPolynomial (Fin n) 𝒩) j 1 i)
            ξ v)) =
        (∑ j : Fin n, Polynomial.C (v j) * linePoly (MvPolynomial.pderiv j P) ξ v *
          (Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X)) +
          linePoly P ξ v *
            (∑ j : Fin n, Polynomial.C (v j) *
              linePoly (Pi.single (M := fun _ ↦ MvPolynomial (Fin n) 𝒩) j 1 i) ξ v) := by
      have hterm : ∀ j : Fin n, Polynomial.C (v j) *
          (linePoly (MvPolynomial.pderiv j P) ξ v *
            (Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) +
            linePoly P ξ v * linePoly (Pi.single (M := fun _ ↦ MvPolynomial (Fin n) 𝒩) j 1 i)
              ξ v) =
          Polynomial.C (v j) * linePoly (MvPolynomial.pderiv j P) ξ v *
            (Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) +
          linePoly P ξ v * (Polynomial.C (v j) *
            linePoly (Pi.single (M := fun _ ↦ MvPolynomial (Fin n) 𝒩) j 1 i) ξ v) := fun j ↦ by
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit]
    have hsum_single : (∑ j : Fin n, Polynomial.C (v j) *
        linePoly (Pi.single (M := fun _ ↦ MvPolynomial (Fin n) 𝒩) j 1 i) ξ v) =
        Polynomial.C (v i) := by
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      · rw [Pi.single_eq_of_ne hji.symm]
        simp [linePoly]
      · rw [Pi.single_eq_same]
        simp [linePoly]
    rw [hsum_single, zero_mul, zero_add]

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_iterate_derivative_eval_zero {n j : ℕ} (P : MvPolynomial (Fin n) 𝒩)
    (ξ v : Fin n → 𝒩) :
    (Polynomial.derivative^[j] (linePoly P ξ v)).eval 0 =
      dirIterDeriv j (fun x ↦ MvPolynomial.eval x P) ξ v := by
  induction j generalizing P with
  | zero =>
    simp only [Function.iterate_zero, id_eq, dirIterDeriv_zero]
    induction P using MvPolynomial.induction_on with
    | C c => simp [linePoly_C]
    | add P Q hP hQ => simp [linePoly_add, hP, hQ]
    | mul_X P i hP => simp [linePoly_mul, linePoly_X, hP]
  | succ j ih =>
    rw [Function.iterate_succ_apply, linePoly_derivative, Polynomial.iterate_derivative_sum,
      Polynomial.eval_finsetSum]
    have hrec := dirIterDeriv_succ (𝒩 := 𝒩) (j := j) (Ω := Set.univ)
      (hasMvIterDiffOn_mvEval (k := j + 1) P Set.univ) (Set.mem_univ ξ) v
    rw [hrec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : Polynomial.eval 0 ((Polynomial.derivative^[j])
        (Polynomial.C (v i) * linePoly (MvPolynomial.pderiv i P) ξ v)) =
        v i * Polynomial.eval 0 ((Polynomial.derivative^[j])
          (linePoly (MvPolynomial.pderiv i P) ξ v)) := by
      rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hev, ih (MvPolynomial.pderiv i P)]
    congr 1
    rw [dirIterDeriv_def]
    have hsum : partialDeriv i (fun x ↦ ∑ s : Fin j → Fin n,
        iterPartialDeriv s (fun y ↦ MvPolynomial.eval y P) x * ∏ m : Fin j, v (s m)) ξ =
        ∑ s : Fin j → Fin n,
          partialDeriv i (fun x ↦ iterPartialDeriv s (fun y ↦ MvPolynomial.eval y P) x *
            ∏ m : Fin j, v (s m)) ξ := by
      refine partialDeriv_sum fun s _ ↦ ?_
      have hs := isPartialDiffAt_iterPartialDeriv (Nat.lt_succ_self j)
        (hasMvIterDiffOn_mvEval P Set.univ) s i (Set.mem_univ ξ)
      exact (hs.hasPartialDerivAt.mul_const (∏ m : Fin j, v (s m))).isPartialDiffAt
    have hfun : (fun x ↦ dirIterDeriv j (fun y ↦ MvPolynomial.eval y P) x v) =
        fun x ↦ ∑ s : Fin j → Fin n,
          iterPartialDeriv s (fun y ↦ MvPolynomial.eval y P) x * ∏ m : Fin j, v (s m) := by
      ext x; exact dirIterDeriv_def j _ x v
    rw [hfun, hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := isPartialDiffAt_iterPartialDeriv (Nat.lt_succ_self j)
      (hasMvIterDiffOn_mvEval P Set.univ) s i (Set.mem_univ ξ)
    rw [(hs.hasPartialDerivAt.mul_const (∏ m : Fin j, v (s m))).partialDeriv_eq]
    congr 1
    rw [iterPartialDeriv_mvEval, iterPartialDeriv_mvEval, partialDeriv_mvEval,
      mvIterPDeriv_pderiv_comm]

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma linePoly_degree_and_coeff_bound {n : ℕ} (P : MvPolynomial (Fin n) 𝒩)
    (B : 𝒩) (hB : 0 ≤ B) :
    ∃ (N : ℕ) (K : 𝒩), 0 ≤ K ∧
      ∀ ξ v : Fin n → 𝒩, maxNorm ξ ≤ B →
        (linePoly P ξ v).natDegree ≤ N ∧
        ∀ m : ℕ, |(linePoly P ξ v).coeff m| ≤ K * maxNorm v ^ m := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, |c|, abs_nonneg c, fun ξ v _ ↦ ⟨?_, fun m ↦ ?_⟩⟩
    · simp [linePoly_C]
    · cases m with
      | zero => simp [linePoly_C]
      | succ m =>
        simp only [linePoly_C, Polynomial.coeff_C_succ, abs_zero]
        exact mul_nonneg (abs_nonneg c) (pow_nonneg (maxNorm_nonneg v) _)
  | add P Q hP hQ =>
    rcases hP with ⟨NP, KP, hKP, hbP⟩
    rcases hQ with ⟨NQ, KQ, hKQ, hbQ⟩
    refine ⟨max NP NQ, KP + KQ, add_nonneg hKP hKQ, fun ξ v hξ ↦ ⟨?_, fun m ↦ ?_⟩⟩
    · rw [linePoly_add]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((hbP ξ v hξ).1.trans (le_max_left _ _)) ((hbQ ξ v hξ).1.trans (le_max_right _ _)))
    · rw [linePoly_add, Polynomial.coeff_add]
      exact (abs_add_le _ _).trans (by
        calc
          |(linePoly P ξ v).coeff m| + |(linePoly Q ξ v).coeff m|
            ≤ KP * maxNorm v ^ m + KQ * maxNorm v ^ m :=
              add_le_add ((hbP ξ v hξ).2 m) ((hbQ ξ v hξ).2 m)
          _ = (KP + KQ) * maxNorm v ^ m := by ring)
  | mul_X P i hP =>
    rcases hP with ⟨NP, KP, hKP, hbP⟩
    refine ⟨NP + 1, (B + 1) * KP, mul_nonneg (by linarith) hKP, fun ξ v hξ ↦ ⟨?_, fun m ↦ ?_⟩⟩
    · rw [linePoly_mul, linePoly_X]
      have hdeg1 : (Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      exact Polynomial.natDegree_mul_le.trans (add_le_add (hbP ξ v hξ).1 hdeg1)
    · rw [linePoly_mul, linePoly_X, mul_add, Polynomial.coeff_add,
        ← mul_assoc, Polynomial.coeff_mul_C]
      have hX_term : (linePoly P ξ v * Polynomial.C (v i) * Polynomial.X).coeff m =
          (if m = 0 then 0 else v i * (linePoly P ξ v).coeff (m - 1)) := by
        rw [mul_comm (linePoly P ξ v) (Polynomial.C (v i)), mul_assoc, Polynomial.coeff_C_mul]
        cases m with
        | zero => simp
        | succ m => simp
      rw [hX_term]
      have hξi : |ξ i| ≤ B := (abs_apply_le_maxNorm ξ i).trans hξ
      have hvi : |v i| ≤ maxNorm v := abs_apply_le_maxNorm v i
      cases m with
      | zero =>
        simp only [↓reduceIte, add_zero, abs_mul, pow_zero, mul_one]
        calc
          |(linePoly P ξ v).coeff 0| * |ξ i| ≤ (KP * maxNorm v ^ 0) * B :=
            mul_le_mul ((hbP ξ v hξ).2 0) hξi (abs_nonneg _) (mul_nonneg hKP (by positivity))
          _ = KP * B := by simp
          _ ≤ (B + 1) * KP := by nlinarith
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hnn_pow : 0 ≤ maxNorm v ^ (m + 1) := pow_nonneg (maxNorm_nonneg v) _
        calc
          |(linePoly P ξ v).coeff (m + 1) * ξ i + v i * (linePoly P ξ v).coeff m|
            ≤ |(linePoly P ξ v).coeff (m + 1) * ξ i| + |v i * (linePoly P ξ v).coeff m| :=
              abs_add_le _ _
          _ = |(linePoly P ξ v).coeff (m + 1)| * |ξ i| + |v i| * |(linePoly P ξ v).coeff m| := by
              rw [abs_mul, abs_mul]
          _ ≤ (KP * maxNorm v ^ (m + 1)) * B + maxNorm v * (KP * maxNorm v ^ m) :=
              add_le_add
                (mul_le_mul ((hbP ξ v hξ).2 (m + 1)) hξi (abs_nonneg _)
                  (mul_nonneg hKP hnn_pow))
                (mul_le_mul hvi ((hbP ξ v hξ).2 m) (abs_nonneg _) (maxNorm_nonneg v))
          _ = (B + 1) * KP * maxNorm v ^ (m + 1) := by rw [pow_succ]; ring

/-- Every multivariate polynomial evaluation `x ↦ MvPolynomial.eval x P` is `WLUD^∞` on any
open set `Ω`. -/
theorem MvPolynomial.isWLUDMvInftyOn {n : ℕ} (P : MvPolynomial (Fin n) 𝒩)
    {Ω : Set (Fin n → 𝒩)} (hΩ : IsOpen Ω) :
    IsWLUDMvInftyOn (fun x ↦ MvPolynomial.eval x P) Ω := by
  refine ⟨hΩ, fun x₀ hx₀ k ↦ ⟨hΩ, hx₀, Ω, hΩ, hx₀, le_rfl, hasMvIterDiffOn_mvEval P Ω, ?_⟩⟩
  rcases mem_nhds_pi_iff_exists_maxBall.mp (hΩ.mem_nhds hx₀) with ⟨δ₀, hδ₀, hball₀⟩
  have hnorm_x₀ : 0 ≤ maxNorm x₀ + 1 := add_nonneg (maxNorm_nonneg x₀) zero_le_one
  rcases linePoly_degree_and_coeff_bound P (maxNorm x₀ + 1) hnorm_x₀ with
    ⟨N, K, hK, hbound⟩
  intro ε hε
  let M : 𝒩 := ((N + 1 : ℕ) : 𝒩) * K + 1
  have hM : 0 < M := by positivity
  let δ : 𝒩 := min (min δ₀ (1 / 2)) (ε / (2 * M))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (by norm_num)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y hy ↦ hball₀ (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    fun ξ hξ η hη ↦ ?_⟩
  have hξ_norm : maxNorm ξ ≤ maxNorm x₀ + 1 := by
    have htr : maxNorm ξ ≤ maxNorm (ξ - x₀) + maxNorm x₀ := by
      have hid : ξ = (ξ - x₀) + x₀ := by abel
      conv_lhs => rw [hid]
      exact maxNorm_add_le _ _
    have hξhalf : maxNorm (ξ - x₀) < 1 / 2 :=
      hξ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hηξ_lt1 : maxNorm (η - ξ) < 1 := by
    have htr : maxNorm (η - ξ) ≤ maxNorm (η - x₀) + maxNorm (x₀ - ξ) :=
      maxNorm_sub_le η x₀ ξ
    rw [maxNorm_sub_comm x₀ ξ] at htr
    have h1 : maxNorm (η - x₀) < 1 / 2 :=
      hη.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : maxNorm (ξ - x₀) < 1 / 2 :=
      hξ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hηξ_ltε : maxNorm (η - ξ) < ε / M := by
    have htr : maxNorm (η - ξ) ≤ maxNorm (η - x₀) + maxNorm (x₀ - ξ) :=
      maxNorm_sub_le η x₀ ξ
    rw [maxNorm_sub_comm x₀ ξ] at htr
    have h1 : maxNorm (η - x₀) < ε / (2 * M) := hη.trans_le (min_le_right _ _)
    have h2 : maxNorm (ξ - x₀) < ε / (2 * M) := hξ.trans_le (min_le_right _ _)
    have hhalf : ε / (2 * M) + ε / (2 * M) = ε / M := by
      have : (2 : 𝒩) ≠ 0 := by norm_num
      field_simp [this, hM.ne']
      ring
    linarith
  set Q := linePoly P ξ (η - ξ)
  rcases hbound ξ (η - ξ) hξ_norm with ⟨hdeg, hcoeff⟩
  have h_eval1 : MvPolynomial.eval η P = Q.eval 1 := by
    rw [linePoly_eval_one, add_sub_cancel]
  have h_poly_sum : Q.eval 1 = ∑ m ∈ Finset.range (N + 1), Q.coeff m := by
    have h1 := Polynomial.eval_eq_sum_range' (x := (1 : 𝒩)) (Nat.lt_succ_of_le hdeg)
    simpa only [one_pow, mul_one] using h1
  have h_taylor_sum : mvTaylorPoly k (fun x ↦ MvPolynomial.eval x P) ξ η =
      ∑ m ∈ Finset.range (min (k + 1) (N + 1)), Q.coeff m := by
    have hcoeff_j : ∀ j : ℕ,
        (1 / (j.factorial : 𝒩)) *
            dirIterDeriv j (fun x ↦ MvPolynomial.eval x P) ξ (η - ξ) = Q.coeff j := by
      intro j
      rw [← linePoly_iterate_derivative_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
      have hj_ne : (j.factorial : 𝒩) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hj_ne]
      rfl
    rw [mvTaylorPoly_def]
    have h0 : MvPolynomial.eval ξ P = Q.coeff 0 := by
      have h0' := hcoeff_j 0
      simpa [dirIterDeriv_zero] using h0'
    rw [h0]
    have hsum_icc : (∑ j ∈ Finset.Icc 1 k, (1 / (j.factorial : 𝒩)) *
        dirIterDeriv j (fun x ↦ MvPolynomial.eval x P) ξ (η - ξ)) =
        ∑ j ∈ Finset.Icc 1 k, Q.coeff j :=
      Finset.sum_congr rfl fun j _ ↦ hcoeff_j j
    rw [hsum_icc]
    have hrange_split : Q.coeff 0 + ∑ j ∈ Finset.Icc 1 k, Q.coeff j =
        ∑ j ∈ Finset.range (k + 1), Q.coeff j := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.Ico_add_one_right_eq_Icc 1 k]
      exact (Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k) (f := fun j ↦ Q.coeff j)).symm
    rw [hrange_split]
    by_cases hkn : k + 1 ≤ N + 1
    · rw [min_eq_left hkn]
    · have hnk : N + 1 ≤ k + 1 := Nat.le_of_not_ge hkn
      rw [min_eq_right hnk]
      rw [← Finset.sum_subset (Finset.range_mono hnk)]
      intro m _ hm
      have hm_gt : N < m := by
        rw [Finset.mem_range, not_lt] at hm
        omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hm_gt)
  have h_diff : MvPolynomial.eval η P - mvTaylorPoly k (fun x ↦ MvPolynomial.eval x P) ξ η =
      ∑ m ∈ Finset.Ico (min (k + 1) (N + 1)) (N + 1), Q.coeff m := by
    rw [h_eval1, h_poly_sum, h_taylor_sum]
    have hsub := Finset.sum_range_add_sum_Ico Q.coeff (min_le_right (k + 1) (N + 1))
    linarith
  rw [h_diff]
  have hterm : ∀ m ∈ Finset.Ico (min (k + 1) (N + 1)) (N + 1),
      |Q.coeff m| ≤ K * maxNorm (η - ξ) ^ (k + 1) := by
    intro m hm
    have hm' := (Finset.mem_Ico.mp hm).1
    have hmk : k + 1 ≤ m := by
      by_cases hkn : k + 1 ≤ N + 1
      · rwa [min_eq_left hkn] at hm'
      · have hle1 : N + 1 ≤ m := by rwa [min_eq_right (Nat.le_of_not_ge hkn)] at hm'
        have hm2 := (Finset.mem_Ico.mp hm).2
        omega
    have hpow_le : maxNorm (η - ξ) ^ m ≤ maxNorm (η - ξ) ^ (k + 1) :=
      pow_le_pow_of_le_one (maxNorm_nonneg _) hηξ_lt1.le hmk
    exact (hcoeff m).trans (mul_le_mul_of_nonneg_left hpow_le hK)
  have hcard : (Finset.Ico (min (k + 1) (N + 1)) (N + 1)).card ≤ N + 1 := by
    rw [Nat.card_Ico]
    omega
  calc
    |∑ m ∈ Finset.Ico (min (k + 1) (N + 1)) (N + 1), Q.coeff m|
      ≤ ∑ m ∈ Finset.Ico (min (k + 1) (N + 1)) (N + 1), |Q.coeff m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Ico (min (k + 1) (N + 1)) (N + 1), K * maxNorm (η - ξ) ^ (k + 1) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico (min (k + 1) (N + 1)) (N + 1)).card : 𝒩) *
          (K * maxNorm (η - ξ) ^ (k + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1 : ℕ) : 𝒩) * (K * maxNorm (η - ξ) ^ (k + 1)) := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ?_
        exact mul_nonneg hK (pow_nonneg (maxNorm_nonneg _) _)
    _ = (((N + 1 : ℕ) : 𝒩) * K) * maxNorm (η - ξ) * maxNorm (η - ξ) ^ k := by
        rw [pow_succ']
        ring
    _ ≤ M * (ε / M) * maxNorm (η - ξ) ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (maxNorm_nonneg _) _)
        refine mul_le_mul (le_add_of_nonneg_right zero_le_one) hηξ_ltε.le
          (maxNorm_nonneg _) hM.le
    _ = ε * maxNorm (η - ξ) ^ k := by field_simp [hM.ne']

end MvPolynomialWLUD

/-! ### Multivariate rational benchmark -/

section RationalBenchmark

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- Benchmark rational function `F(x) = (1 - x₀ - x₁)⁻¹` on `Fin 2 → 𝒩`. -/
noncomputable def rationalBenchmarkFun (x : Fin 2 → 𝒩) : 𝒩 :=
  (1 - x 0 - x 1)⁻¹

/-- Open ball of radius `1 / 6` centered at the origin in `Fin 2 → 𝒩`. -/
def rationalBenchmarkDomain : Set (Fin 2 → 𝒩) :=
  {x : Fin 2 → 𝒩 | maxNorm x < 1 / 6}

omit [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
/-- Unfolding lemma for `rationalBenchmarkFun`. -/
theorem rationalBenchmarkFun_def (x : Fin 2 → 𝒩) :
    rationalBenchmarkFun x = (1 - x 0 - x 1)⁻¹ :=
  rfl

omit [IsStrictOrderedRing 𝒩] [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
/-- Unfolding lemma for `rationalBenchmarkDomain`. -/
theorem rationalBenchmarkDomain_def :
    (rationalBenchmarkDomain : Set (Fin 2 → 𝒩)) = {x : Fin 2 → 𝒩 | maxNorm x < 1 / 6} :=
  rfl

private lemma isOpen_rationalBenchmarkDomain :
    IsOpen (rationalBenchmarkDomain : Set (Fin 2 → 𝒩)) := by
  have h_eq : (rationalBenchmarkDomain : Set (Fin 2 → 𝒩)) = maxBall 0 (1 / 6) := by
    ext x
    simp [rationalBenchmarkDomain_def, mem_maxBall_iff]
  rw [h_eq]
  exact isOpen_maxBall 0 (1 / 6)

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma rationalBenchmark_denom_bounds {x : Fin 2 → 𝒩}
    (hx : x ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) :
    2 / 3 < 1 - x 0 - x 1 ∧ 1 - x 0 - x 1 < 4 / 3 := by
  have hx0 : |x 0| < 1 / 6 := (abs_apply_le_maxNorm x 0).trans_lt hx
  have hx1 : |x 1| < 1 / 6 := (abs_apply_le_maxNorm x 1).trans_lt hx
  rw [abs_lt] at hx0 hx1
  constructor <;> linarith

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma rationalBenchmark_inv_abs_le {x : Fin 2 → 𝒩}
    (hx : x ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) :
    |(1 - x 0 - x 1)⁻¹| < 3 / 2 := by
  have ⟨hlo, _⟩ := rationalBenchmark_denom_bounds hx
  have hpos : 0 < 1 - x 0 - x 1 := by linarith
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact (inv_lt_iff_one_lt_mul₀ hpos).mpr (by linarith)

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma rationalBenchmark_hasPartialDerivAt_pow (m : ℕ) (i : Fin 2)
    {x₀ : Fin 2 → 𝒩} (hx₀ : x₀ ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) :
    HasPartialDerivAt i (fun x ↦ (1 - x 0 - x 1)⁻¹ ^ (m + 1))
      (((m + 1 : ℕ) : 𝒩) * (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 2)) x₀ := by
  have hden₀ : 2 / 3 < 1 - x₀ 0 - x₀ 1 := (rationalBenchmark_denom_bounds hx₀).1
  have hpos₀ : 0 < 1 - x₀ 0 - x₀ 1 := by linarith
  have hinv_diff : HasPartialDerivAt i (fun x ↦ (1 - x 0 - x 1)⁻¹)
      ((1 - x₀ 0 - x₀ 1)⁻¹ ^ 2) x₀ := by
    intro ε hε
    let D₀ := 1 - x₀ 0 - x₀ 1
    let δ₀ : 𝒩 := min (1 / 3) (ε * (D₀ ^ 2 / 3))
    have hD₀3 : 0 < D₀ ^ 2 / 3 := div_pos (sq_pos_of_pos hpos₀) (by norm_num)
    have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (mul_pos hε hD₀3)
    refine ⟨δ₀, hδ₀, fun t ht ↦ ?_⟩
    have ht1 : |t| < 1 / 3 := ht.trans_le (min_le_left _ _)
    have ht2 : |t| < ε * (D₀ ^ 2 / 3) := ht.trans_le (min_le_right _ _)
    have h_upd : 1 - Function.update x₀ i (x₀ i + t) 0 -
        Function.update x₀ i (x₀ i + t) 1 = D₀ - t := by
      fin_cases i
      · simp [Function.update_self, Function.update_of_ne, D₀]; ring
      · simp [Function.update_self, Function.update_of_ne, D₀]; ring
    have hDt_pos : 0 < D₀ - t := by
      have h_abs := abs_lt.mp ht1
      linarith
    have hid : (D₀ - t)⁻¹ - D₀⁻¹ - D₀⁻¹ ^ 2 * t = t ^ 2 / (D₀ ^ 2 * (D₀ - t)) := by
      have hD₀_ne : D₀ ≠ 0 := hpos₀.ne'
      have hDt_ne : D₀ - t ≠ 0 := hDt_pos.ne'
      field_simp [hD₀_ne, hDt_ne]
      ring
    change |(1 - Function.update x₀ i (x₀ i + t) 0 -
        Function.update x₀ i (x₀ i + t) 1)⁻¹ - D₀⁻¹ - D₀⁻¹ ^ 2 * t| ≤ ε * |t|
    rw [h_upd, hid, abs_div, abs_sq, abs_of_pos (mul_pos (sq_pos_of_pos hpos₀) hDt_pos)]
    have hD_ge : D₀ ^ 2 / 3 ≤ D₀ ^ 2 * (D₀ - t) := by
      have h13 : 1 / 3 ≤ D₀ - t := by
        have h_abs := abs_lt.mp ht1
        linarith
      calc
        D₀ ^ 2 / 3 = D₀ ^ 2 * (1 / 3) := by ring
        _ ≤ D₀ ^ 2 * (D₀ - t) := mul_le_mul_of_nonneg_left h13 (sq_nonneg D₀)
    have hdiv_le : |t| ^ 2 / (D₀ ^ 2 * (D₀ - t)) ≤ |t| ^ 2 / (D₀ ^ 2 / 3) :=
      div_le_div_of_nonneg_left (sq_nonneg |t|) hD₀3 hD_ge
    calc
      t ^ 2 / (D₀ ^ 2 * (D₀ - t)) = |t| ^ 2 / (D₀ ^ 2 * (D₀ - t)) := by rw [sq_abs]
      _ ≤ |t| ^ 2 / (D₀ ^ 2 / 3) := hdiv_le
      _ = (|t| / (D₀ ^ 2 / 3)) * |t| := by rw [sq]; ring
      _ ≤ ε * |t| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
        exact (div_le_iff₀ hD₀3).mpr ht2.le
  induction m with
  | zero =>
    simpa [pow_one, pow_two] using hinv_diff
  | succ m ih =>
    have hpow_eq : (fun x : Fin 2 → 𝒩 ↦ (1 - x 0 - x 1)⁻¹ ^ (m + 2)) =
        fun x ↦ (1 - x 0 - x 1)⁻¹ ^ (m + 1) * (1 - x 0 - x 1)⁻¹ := by
      ext x; rw [pow_succ]
    rw [hpow_eq]
    have hmul := ih.mul hinv_diff
    have hcoef : ((m + 1 : ℕ) : 𝒩) * (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 2) * (1 - x₀ 0 - x₀ 1)⁻¹ +
        (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 1) * (1 - x₀ 0 - x₀ 1)⁻¹ ^ 2 =
        ((m + 2 : ℕ) : 𝒩) * (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 3) := by
      simp only [Nat.cast_add, Nat.cast_one]
      have h1 : (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 2) * (1 - x₀ 0 - x₀ 1)⁻¹ =
          (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 3) := (pow_succ _ _).symm
      have h2 : (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 1) * (1 - x₀ 0 - x₀ 1)⁻¹ ^ 2 =
          (1 - x₀ 0 - x₀ 1)⁻¹ ^ (m + 3) := by
        rw [← pow_add]
      rw [mul_assoc, h1, h2]
      ring
    rwa [hcoef] at hmul

/-- Iterated partial derivative formula for `F(x) = (1 - x₀ - x₁)⁻¹` on `maxNorm x < 1 / 6`:
`∂^l F(x) = j! * (1 - x₀ - x₁)⁻¹ ^ (j + 1)` for every `l : Fin j → Fin 2`. -/
theorem rationalBenchmark_iterPartialDeriv {j : ℕ} (l : Fin j → Fin 2)
    {x : Fin 2 → 𝒩} (hx : x ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) :
    iterPartialDeriv l rationalBenchmarkFun x =
      (j.factorial : 𝒩) * (1 - x 0 - x 1)⁻¹ ^ (j + 1) := by
  induction j generalizing x with
  | zero =>
    simp [iterPartialDeriv_zero, rationalBenchmarkFun_def]
  | succ j ih =>
    rw [iterPartialDeriv_succ]
    have h_eq : ∀ y ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩)),
        iterPartialDeriv (fun r : Fin j ↦ l r.succ) rationalBenchmarkFun y =
          (j.factorial : 𝒩) * (1 - y 0 - y 1)⁻¹ ^ (j + 1) :=
      fun y hy ↦ ih (fun r ↦ l r.succ) hy
    rw [partialDeriv_congr_of_isOpen isOpen_rationalBenchmarkDomain hx h_eq]
    have hpd : HasPartialDerivAt (l 0)
        (fun y ↦ (j.factorial : 𝒩) * (1 - y 0 - y 1)⁻¹ ^ (j + 1))
        ((j.factorial : 𝒩) * (((j + 1 : ℕ) : 𝒩) * (1 - x 0 - x 1)⁻¹ ^ (j + 2))) x :=
      (rationalBenchmark_hasPartialDerivAt_pow j (l 0) hx).smul (j.factorial : 𝒩)
    rw [hpd.partialDeriv_eq, Nat.factorial_succ, Nat.cast_mul]
    ring

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
private lemma rationalBenchmark_isScalarFrechetDiffAt_pow (m : ℕ)
    {x₀ : Fin 2 → 𝒩} (hx₀ : x₀ ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) :
    IsScalarFrechetDiffAt (fun x ↦ (1 - x 0 - x 1)⁻¹ ^ (m + 1)) x₀ := by
  have hden₀ : 2 / 3 < 1 - x₀ 0 - x₀ 1 := (rationalBenchmark_denom_bounds hx₀).1
  have hpos₀ : 0 < 1 - x₀ 0 - x₀ 1 := by linarith
  have hinv : IsScalarFrechetDiffAt (fun x : Fin 2 → 𝒩 ↦ (1 - x 0 - x 1)⁻¹) x₀ := by
    let D₀ := 1 - x₀ 0 - x₀ 1
    let L : (Fin 2 → 𝒩) →ₗ[𝒩] 𝒩 :=
      D₀⁻¹ ^ 2 • (LinearMap.proj (R := 𝒩) (φ := fun _ : Fin 2 ↦ 𝒩) 0 +
        LinearMap.proj (R := 𝒩) (φ := fun _ : Fin 2 ↦ 𝒩) 1)
    refine ⟨L, fun ε hε ↦ ?_⟩
    have hD₀12 : 0 < D₀ ^ 2 / 12 := div_pos (sq_pos_of_pos hpos₀) (by norm_num)
    have hD₀3 : 0 < D₀ ^ 2 / 3 := div_pos (sq_pos_of_pos hpos₀) (by norm_num)
    let δ : 𝒩 := min (1 / 6) (ε * (D₀ ^ 2 / 12))
    have hδ : 0 < δ := lt_min (by norm_num) (mul_pos hε hD₀12)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hx16 : maxNorm (x - x₀) < 1 / 6 := hx.trans_le (min_le_left _ _)
    have hx2 : maxNorm (x - x₀) < ε * (D₀ ^ 2 / 12) := hx.trans_le (min_le_right _ _)
    have hx0 : |x 0 - x₀ 0| ≤ maxNorm (x - x₀) := abs_apply_le_maxNorm (x - x₀) 0
    have hx1 : |x 1 - x₀ 1| ≤ maxNorm (x - x₀) := abs_apply_le_maxNorm (x - x₀) 1
    set s := (x 0 - x₀ 0) + (x 1 - x₀ 1)
    have hs_abs : |s| ≤ 2 * maxNorm (x - x₀) := by
      calc
        |s| ≤ |x 0 - x₀ 0| + |x 1 - x₀ 1| := abs_add_le _ _
        _ ≤ maxNorm (x - x₀) + maxNorm (x - x₀) := add_le_add hx0 hx1
        _ = 2 * maxNorm (x - x₀) := by ring
    have hs_lt : |s| < 1 / 3 := by linarith
    have hDx : 1 - x 0 - x 1 = D₀ - s := by dsimp [D₀, s]; ring
    have hDx_pos : 0 < D₀ - s := by
      have h_abs := abs_lt.mp hs_lt
      linarith
    have hL_val : L (x - x₀) = D₀⁻¹ ^ 2 * s := by
      simp only [L, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply,
        Pi.sub_apply, smul_eq_mul, s]
    have hid : (1 - x 0 - x 1)⁻¹ - (1 - x₀ 0 - x₀ 1)⁻¹ - L (x - x₀) =
        s ^ 2 / (D₀ ^ 2 * (D₀ - s)) := by
      rw [hDx, hL_val]
      change (D₀ - s)⁻¹ - D₀⁻¹ - D₀⁻¹ ^ 2 * s = s ^ 2 / (D₀ ^ 2 * (D₀ - s))
      have hD₀_ne : D₀ ≠ 0 := hpos₀.ne'
      have hDx_ne : D₀ - s ≠ 0 := hDx_pos.ne'
      field_simp [hD₀_ne, hDx_ne]
      ring
    rw [hid, abs_div, abs_sq, abs_of_pos (mul_pos (sq_pos_of_pos hpos₀) hDx_pos)]
    have hD_ge : D₀ ^ 2 / 3 ≤ D₀ ^ 2 * (D₀ - s) := by
      have h13 : 1 / 3 ≤ D₀ - s := by
        have h_abs := abs_lt.mp hs_lt
        linarith
      calc
        D₀ ^ 2 / 3 = D₀ ^ 2 * (1 / 3) := by ring
        _ ≤ D₀ ^ 2 * (D₀ - s) := mul_le_mul_of_nonneg_left h13 (sq_nonneg D₀)
    calc
      s ^ 2 / (D₀ ^ 2 * (D₀ - s)) = |s| ^ 2 / (D₀ ^ 2 * (D₀ - s)) := by rw [sq_abs]
      _ ≤ |s| ^ 2 / (D₀ ^ 2 / 3) :=
        div_le_div_of_nonneg_left (sq_nonneg |s|) hD₀3 hD_ge
      _ ≤ (2 * maxNorm (x - x₀)) ^ 2 / (D₀ ^ 2 / 3) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs_abs 2) hD₀3.le
      _ = (maxNorm (x - x₀) / (D₀ ^ 2 / 12)) * maxNorm (x - x₀) := by
        have h3 : (D₀ ^ 2 / 3) ≠ 0 := hD₀3.ne'
        have h12 : (D₀ ^ 2 / 12) ≠ 0 := hD₀12.ne'
        field_simp [h3, h12]
        ring
      _ ≤ ε * maxNorm (x - x₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (maxNorm_nonneg _)
        exact (div_le_iff₀ hD₀12).mpr hx2.le
  induction m with
  | zero => simpa [pow_one] using hinv
  | succ m ih =>
    rcases ih with ⟨L₁, hL₁⟩
    rcases hinv with ⟨L₂, hL₂⟩
    have hpow : (fun x : Fin 2 → 𝒩 ↦ (1 - x 0 - x 1)⁻¹ ^ (m + 2)) =
        fun x ↦ (1 - x 0 - x 1)⁻¹ ^ (m + 1) * (1 - x 0 - x 1)⁻¹ := by
      ext x; rw [pow_succ]
    rw [hpow]
    exact ⟨_, hasScalarFrechetDerivAt_mul hL₁ hL₂⟩

private lemma rationalBenchmark_hasMvIterDiffOn (k : ℕ) :
    HasMvIterDiffOn k (rationalBenchmarkFun : (Fin 2 → 𝒩) → 𝒩)
      rationalBenchmarkDomain := by
  have hgen : ∀ (m : ℕ) (k : ℕ) (c : 𝒩),
      HasMvIterDiffOn k (fun x : Fin 2 → 𝒩 ↦ c * (1 - x 0 - x 1)⁻¹ ^ (m + 1))
        rationalBenchmarkDomain := by
    intro m k
    induction k generalizing m with
    | zero => intro _; exact trivial
    | succ k ih =>
      intro c
      rw [hasMvIterDiffOn_succ]
      refine ⟨fun x hx ↦ ?_, fun l ↦ ?_⟩
      · rcases rationalBenchmark_isScalarFrechetDiffAt_pow m hx with ⟨L, hL⟩
        refine ⟨c • L, fun ε hε ↦ ?_⟩
        have hden : 0 < |c| + 1 := by positivity
        rcases hL (ε / (|c| + 1)) (div_pos hε hden) with ⟨δ, hδ, hb⟩
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        have hid : c * (1 - y 0 - y 1)⁻¹ ^ (m + 1) - c * (1 - x 0 - x 1)⁻¹ ^ (m + 1) -
            (c • L) (y - x) =
            c * ((1 - y 0 - y 1)⁻¹ ^ (m + 1) - (1 - x 0 - x 1)⁻¹ ^ (m + 1) - L (y - x)) := by
          simp only [LinearMap.smul_apply, smul_eq_mul]; ring
        rw [hid, abs_mul]
        calc
          |c| * |(1 - y 0 - y 1)⁻¹ ^ (m + 1) - (1 - x 0 - x 1)⁻¹ ^ (m + 1) - L (y - x)|
            ≤ (|c| + 1) * (ε / (|c| + 1) * maxNorm (y - x)) :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one) (hb y hy) (abs_nonneg _) hden.le
          _ = ε * maxNorm (y - x) := by field_simp [hden.ne']
      · have hpd : ∀ x ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩)),
            partialDeriv l (fun y ↦ c * (1 - y 0 - y 1)⁻¹ ^ (m + 1)) x =
              (c * ((m + 1 : ℕ) : 𝒩)) * (1 - x 0 - x 1)⁻¹ ^ (m + 2) := by
          intro x hx
          rw [partialDeriv_smul]
          rw [(rationalBenchmark_hasPartialDerivAt_pow m l hx).partialDeriv_eq]
          ring
        exact (ih (m + 1) (c * ((m + 1 : ℕ) : 𝒩))).congr_of_isOpen
          isOpen_rationalBenchmarkDomain fun x hx ↦ (hpd x hx).symm
  have h0 := hgen 0 k 1
  have hfun : (fun x : Fin 2 → 𝒩 ↦ (1 : 𝒩) * (1 - x 0 - x 1)⁻¹ ^ (0 + 1)) =
      rationalBenchmarkFun := by
    ext x
    simp [rationalBenchmarkFun_def]
  rwa [hfun] at h0

private lemma rationalBenchmark_mvTaylorPoly_eq {k : ℕ}
    {ξ η : Fin 2 → 𝒩} (hξ : ξ ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) :
    mvTaylorPoly k rationalBenchmarkFun ξ η =
      ∑ j ∈ Finset.range (k + 1),
        (1 - ξ 0 - ξ 1)⁻¹ ^ (j + 1) * ((η 0 - ξ 0) + (η 1 - ξ 1)) ^ j := by
  have hdir : ∀ j : ℕ,
      dirIterDeriv j rationalBenchmarkFun ξ (η - ξ) =
        (j.factorial : 𝒩) * (1 - ξ 0 - ξ 1)⁻¹ ^ (j + 1) *
          ((η 0 - ξ 0) + (η 1 - ξ 1)) ^ j := by
    intro j
    rw [dirIterDeriv_def]
    have hsum1 : (∑ l : Fin j → Fin 2,
        iterPartialDeriv l rationalBenchmarkFun ξ * ∏ m : Fin j, (η - ξ) (l m)) =
        (j.factorial : 𝒩) * (1 - ξ 0 - ξ 1)⁻¹ ^ (j + 1) *
          ∑ l : Fin j → Fin 2, ∏ m : Fin j, (η - ξ) (l m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [rationalBenchmark_iterPartialDeriv l hξ]
    rw [hsum1]
    congr 1
    have hprod_sum : (∑ l : Fin j → Fin 2, ∏ m : Fin j, (η - ξ) (l m)) =
        ∏ _ : Fin j, ∑ a : Fin 2, (η - ξ) a :=
      (Fintype.prod_sum (fun _ a ↦ (η - ξ) a)).symm
    rw [hprod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply]
  rw [mvTaylorPoly_def]
  have h0 : rationalBenchmarkFun ξ =
      (1 - ξ 0 - ξ 1)⁻¹ ^ (0 + 1) * ((η 0 - ξ 0) + (η 1 - ξ 1)) ^ 0 := by
    simp [rationalBenchmarkFun_def]
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      (1 / (j.factorial : 𝒩)) * dirIterDeriv j rationalBenchmarkFun ξ (η - ξ) =
        (1 - ξ 0 - ξ 1)⁻¹ ^ (j + 1) * ((η 0 - ξ 0) + (η 1 - ξ 1)) ^ j := by
    intro j _
    rw [hdir j]
    have hj_ne : (j.factorial : 𝒩) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj_ne]
  rw [h0, Finset.sum_congr rfl hterm, ← Nat.Ico_zero_eq_range,
    ← Finset.Ico_add_one_right_eq_Icc 1 k]
  exact (Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k)
    (f := fun j ↦ (1 - ξ 0 - ξ 1)⁻¹ ^ (j + 1) * ((η 0 - ξ 0) + (η 1 - ξ 1)) ^ j)).symm

private lemma rationalBenchmark_remainder_bound {k : ℕ}
    {ξ η : Fin 2 → 𝒩}
    (hξ : ξ ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩)))
    (hη : η ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) :
    |rationalBenchmarkFun η - mvTaylorPoly k rationalBenchmarkFun ξ η| ≤
      2 ^ (k + 1) * (3 / 2 : 𝒩) ^ (k + 2) * maxNorm (η - ξ) ^ (k + 1) := by
  let Dξ : 𝒩 := 1 - ξ 0 - ξ 1
  let Dη : 𝒩 := 1 - η 0 - η 1
  let s : 𝒩 := (η 0 - ξ 0) + (η 1 - ξ 1)
  have hDξ_pos : 0 < Dξ := by linarith [(rationalBenchmark_denom_bounds hξ).1]
  have hDη_pos : 0 < Dη := by linarith [(rationalBenchmark_denom_bounds hη).1]
  have hDη_eq : Dη = Dξ - s := by dsimp [Dη, Dξ, s]; ring
  have h_geom : Dη⁻¹ - ∑ j ∈ Finset.range (k + 1), Dξ⁻¹ ^ (j + 1) * s ^ j =
      (s * Dξ⁻¹) ^ (k + 1) * Dη⁻¹ := by
    have hmul : (Dξ - s) * ∑ j ∈ Finset.range (k + 1), Dξ⁻¹ ^ (j + 1) * s ^ j =
        1 - (s * Dξ⁻¹) ^ (k + 1) := by
      have h_id : ∀ j : ℕ, (Dξ - s) * (Dξ⁻¹ ^ (j + 1) * s ^ j) =
          (s * Dξ⁻¹) ^ j - (s * Dξ⁻¹) ^ (j + 1) := by
        intro j
        rw [sub_mul, pow_succ', pow_succ, mul_pow]
        have hDξ_ne : Dξ ≠ 0 := hDξ_pos.ne'
        field_simp [hDξ_ne]
      simp_rw [Finset.mul_sum, h_id]
      exact (Finset.sum_range_sub' (fun j ↦ (s * Dξ⁻¹) ^ j) (k + 1)).trans (by simp)
    have hDη_ne : Dη ≠ 0 := hDη_pos.ne'
    calc
      Dη⁻¹ - ∑ j ∈ Finset.range (k + 1), Dξ⁻¹ ^ (j + 1) * s ^ j
        = Dη⁻¹ * (1 - Dη * ∑ j ∈ Finset.range (k + 1), Dξ⁻¹ ^ (j + 1) * s ^ j) := by
          field_simp [hDη_ne]
      _ = Dη⁻¹ * (1 - (1 - (s * Dξ⁻¹) ^ (k + 1))) := by rw [hDη_eq, hmul]
      _ = (s * Dξ⁻¹) ^ (k + 1) * Dη⁻¹ := by ring
  rw [rationalBenchmark_mvTaylorPoly_eq hξ]
  change |Dη⁻¹ - ∑ j ∈ Finset.range (k + 1), Dξ⁻¹ ^ (j + 1) * s ^ j| ≤ _
  rw [h_geom, abs_mul, abs_pow, abs_mul]
  have hs_le : |s| ≤ 2 * maxNorm (η - ξ) := by
    have h0 : |η 0 - ξ 0| ≤ maxNorm (η - ξ) := abs_apply_le_maxNorm (η - ξ) 0
    have h1 : |η 1 - ξ 1| ≤ maxNorm (η - ξ) := abs_apply_le_maxNorm (η - ξ) 1
    calc
      |s| ≤ |η 0 - ξ 0| + |η 1 - ξ 1| := abs_add_le _ _
      _ ≤ maxNorm (η - ξ) + maxNorm (η - ξ) := add_le_add h0 h1
      _ = 2 * maxNorm (η - ξ) := by ring
  have hDξ_inv : |Dξ⁻¹| ≤ 3 / 2 := (rationalBenchmark_inv_abs_le hξ).le
  have hDη_inv : |Dη⁻¹| ≤ 3 / 2 := (rationalBenchmark_inv_abs_le hη).le
  have h_nn1 : 0 ≤ (2 * maxNorm (η - ξ) * (3 / 2 : 𝒩)) ^ (k + 1) :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (maxNorm_nonneg _)) (by norm_num)) _
  have h_nn2 : 0 ≤ 2 * maxNorm (η - ξ) := mul_nonneg (by norm_num) (maxNorm_nonneg _)
  have hprod_le : (|s| * |Dξ⁻¹|) ^ (k + 1) * |Dη⁻¹| ≤
      (2 * maxNorm (η - ξ) * (3 / 2)) ^ (k + 1) * (3 / 2) := by
    refine mul_le_mul ?_ hDη_inv (abs_nonneg _) h_nn1
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul hs_le hDξ_inv (abs_nonneg _) h_nn2) (k + 1)
  refine hprod_le.trans_eq ?_
  rw [mul_pow, mul_pow, show k + 2 = (k + 1) + 1 from rfl, pow_succ]
  ring

/-- For every order `k` and center `x₀` in `rationalBenchmarkDomain`, `F(x) = (1 - x₀ - x₁)⁻¹`
satisfies `WLUD^k` with explicit uniform radius. -/
theorem rationalBenchmark_isWLUDMvOrderWithRadiusAt_of_mem {x₀ : Fin 2 → 𝒩}
    (hx₀ : x₀ ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩))) {ε : 𝒩} (hε : 0 < ε) (k : ℕ) :
    ∃ δ : 𝒩, IsWLUDMvOrderWithRadiusAt k (rationalBenchmarkFun : (Fin 2 → 𝒩) → 𝒩)
      rationalBenchmarkDomain x₀ ε δ := by
  let r₀ : 𝒩 := 1 / 6 - maxNorm x₀
  have hr₀ : 0 < r₀ := sub_pos.mpr hx₀
  let C : 𝒩 := 2 ^ (k + 1) * (3 / 2 : 𝒩) ^ (k + 2)
  have hC : 0 < C := by positivity
  let δ : 𝒩 := min r₀ (ε / (2 * C))
  have hδ : 0 < δ := lt_min hr₀ (div_pos hε (by positivity))
  have hball_sub : maxBall x₀ δ ⊆ rationalBenchmarkDomain := by
    intro x hx
    rw [mem_maxBall_iff] at hx
    have htr : maxNorm x ≤ maxNorm (x - x₀) + maxNorm x₀ := by
      have hid : x = (x - x₀) + x₀ := by abel
      conv_lhs => rw [hid]
      exact maxNorm_add_le _ _
    have hx_r₀ : maxNorm (x - x₀) < r₀ := hx.trans_le (min_le_left _ _)
    have hr₀_eq : r₀ = 1 / 6 - maxNorm x₀ := rfl
    change maxNorm x < 1 / 6
    linarith
  refine ⟨δ, isOpen_rationalBenchmarkDomain, hx₀, hδ, hball_sub,
    (rationalBenchmark_hasMvIterDiffOn k).mono_set hball_sub, fun ξ hξ η hη ↦ ?_⟩
  have hrem := rationalBenchmark_remainder_bound (k := k) (hball_sub hξ) (hball_sub hη)
  have hηξ_le : maxNorm (η - ξ) < ε / C := by
    have htr : maxNorm (η - ξ) ≤ maxNorm (η - x₀) + maxNorm (x₀ - ξ) :=
      maxNorm_sub_le η x₀ ξ
    rw [maxNorm_sub_comm x₀ ξ] at htr
    have h1 : maxNorm (η - x₀) < ε / (2 * C) := hη.trans_le (min_le_right _ _)
    have h2 : maxNorm (ξ - x₀) < ε / (2 * C) := hξ.trans_le (min_le_right _ _)
    have hhalf : ε / (2 * C) + ε / (2 * C) = ε / C := by
      have : (2 : 𝒩) ≠ 0 := by norm_num
      field_simp [this, hC.ne']
      ring
    linarith
  calc
    |rationalBenchmarkFun η - mvTaylorPoly k rationalBenchmarkFun ξ η|
      ≤ C * maxNorm (η - ξ) ^ (k + 1) := hrem
    _ = C * maxNorm (η - ξ) * maxNorm (η - ξ) ^ k := by rw [pow_succ']; ring
    _ ≤ C * (ε / C) * maxNorm (η - ξ) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hηξ_le.le hC.le) (pow_nonneg (maxNorm_nonneg _) _)
    _ = ε * maxNorm (η - ξ) ^ k := by field_simp [hC.ne']

/-- Every order `k` has an explicit rational radius `1 / 3 ^ (k + 2)` witnessing `WLUD^k` at `0`
for `ε = 1` on `maxNorm x < 1 / 6`. Note that a linear denominator `3 * (k + 4)` fails already
at `k = 4` (for `η = (1/25, 1/25)` and `ξ = 0`, where the remainder ratio is `32 / 23 > 1`). -/
theorem rationalBenchmark_isWLUDMvOrderWithRadiusAt (k : ℕ) :
    IsWLUDMvOrderWithRadiusAt k (rationalBenchmarkFun : (Fin 2 → 𝒩) → 𝒩)
      rationalBenchmarkDomain 0 1 (1 / ((3 ^ (k + 2) : ℕ) : 𝒩)) := by
  let δ : 𝒩 := 1 / ((3 ^ (k + 2) : ℕ) : 𝒩)
  have hδ_pos : 0 < δ := by positivity
  have hpow9 : 9 ≤ 3 ^ (k + 2) := by
    have h1 : 3 ^ 2 ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h1
  have hδ_le_16 : δ ≤ 1 / 6 := by
    dsimp [δ]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h6 : (6 : ℕ) ≤ 3 ^ (k + 2) := by omega
    exact_mod_cast h6
  have h0_mem : (0 : Fin 2 → 𝒩) ∈ (rationalBenchmarkDomain : Set (Fin 2 → 𝒩)) := by
    change maxNorm (0 : Fin 2 → 𝒩) < 1 / 6
    rw [maxNorm_zero]
    norm_num
  have hball_sub : maxBall (0 : Fin 2 → 𝒩) δ ⊆ rationalBenchmarkDomain := by
    intro x hx
    rw [mem_maxBall_iff, sub_zero] at hx
    exact hx.trans_le hδ_le_16
  refine ⟨isOpen_rationalBenchmarkDomain, h0_mem, hδ_pos, hball_sub,
    (rationalBenchmark_hasMvIterDiffOn k).mono_set hball_sub, fun ξ hξ η hη ↦ ?_⟩
  have hrem := rationalBenchmark_remainder_bound (k := k) (hball_sub hξ) (hball_sub hη)
  have hηξ_le : maxNorm (η - ξ) ≤ 2 * δ := by
    have htr : maxNorm (η - ξ) ≤ maxNorm (η - 0) + maxNorm (0 - ξ) :=
      maxNorm_sub_le η 0 ξ
    rw [maxNorm_sub_comm 0 ξ] at htr
    have h1 : maxNorm (η - 0) < δ := mem_maxBall_iff.mp hη
    have h2 : maxNorm (ξ - 0) < δ := mem_maxBall_iff.mp hξ
    linarith
  have h_coef : 2 ^ (k + 1) * (3 / 2 : 𝒩) ^ (k + 2) * (2 * δ) = 1 := by
    dsimp [δ]
    rw [div_pow, show (2 : 𝒩) ^ (k + 1) * (3 ^ (k + 2) / 2 ^ (k + 2)) *
        (2 * (1 / ((3 ^ (k + 2) : ℕ) : 𝒩))) =
      ((2 ^ (k + 1) * 2) / 2 ^ (k + 2)) * ((3 : 𝒩) ^ (k + 2) / ((3 ^ (k + 2) : ℕ) : 𝒩)) by
        ring]
    have h2eq : (2 : 𝒩) ^ (k + 1) * 2 = 2 ^ (k + 2) := by rw [← pow_succ]
    have h3eq : ((3 ^ (k + 2) : ℕ) : 𝒩) = (3 : 𝒩) ^ (k + 2) := by push_cast; rfl
    rw [h2eq, h3eq, div_self (by positivity), div_self (by positivity), one_mul]
  calc
    |rationalBenchmarkFun η - mvTaylorPoly k rationalBenchmarkFun ξ η|
      ≤ 2 ^ (k + 1) * (3 / 2 : 𝒩) ^ (k + 2) * maxNorm (η - ξ) ^ (k + 1) := hrem
    _ = 2 ^ (k + 1) * (3 / 2 : 𝒩) ^ (k + 2) * maxNorm (η - ξ) * maxNorm (η - ξ) ^ k := by
        rw [pow_succ']; ring
    _ ≤ (2 ^ (k + 1) * (3 / 2 : 𝒩) ^ (k + 2) * (2 * δ)) * maxNorm (η - ξ) ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (maxNorm_nonneg _) _)
        exact mul_le_mul_of_nonneg_left hηξ_le (by positivity)
    _ = 1 * maxNorm (η - ξ) ^ k := by rw [h_coef]

/-- The benchmark rational function `F(x) = (1 - x₀ - x₁)⁻¹` is `WLUD^∞` on `maxNorm x < 1 / 6`. -/
theorem rationalBenchmark_isWLUDMvInftyOn :
    IsWLUDMvInftyOn (rationalBenchmarkFun : (Fin 2 → 𝒩) → 𝒩) rationalBenchmarkDomain := by
  refine ⟨isOpen_rationalBenchmarkDomain, fun x₀ hx₀ k ↦ ?_⟩
  refine ⟨isOpen_rationalBenchmarkDomain, hx₀, rationalBenchmarkDomain,
    isOpen_rationalBenchmarkDomain, hx₀, le_rfl, rationalBenchmark_hasMvIterDiffOn k,
    fun ε hε ↦ ?_⟩
  rcases rationalBenchmark_isWLUDMvOrderWithRadiusAt_of_mem hx₀ hε k with
    ⟨δ, _, _, hδ_pos, hball, _, hbound⟩
  exact ⟨δ, hδ_pos, hball, hbound⟩

end RationalBenchmark

end Nonarchimedean

end Papers.arxiv_2108_12933
