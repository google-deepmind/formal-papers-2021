module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.LargeDeviations.CramerRate
public import PaperLib.Probability.Percolation.BernoulliProduct

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Probabilistic Preliminaries: Chernoff, Bounded Differences, and BGW Progeny Tail Bounds

Formalization of Section 2.1 of Lyuben Lichev, *The giant component after percolation of product
graphs* (`arXiv:2103.07325v3`, `main.tex` lines 170–242) under
standard Lean axioms: additive and multiplicative binomial Chernoff bounds, McDiarmid's
bounded-differences concentration inequality, Bienaymé–Galton–Watson total progeny and Cramér
rate tail bounds, and the subcritical binomial rate function and progeny corollaries.

## Main declarations

- **Binomial Chernoff bounds (Lemma 2.1)**:
  `measureReal_ge_integral_add_binomial_le_exp`, `measureReal_le_integral_sub_binomial_le_exp`,
  `measureReal_binomial_chernoff_additive`, `measureReal_cast_binomial_chernoff_additive`,
  `measureReal_abs_sub_integral_ge_binomial_le_two_mul_exp`.
- **Bounded-differences concentration (Theorem 2.2)**:
  `measureReal_abs_sub_integral_ge_le_two_mul_exp`,
  `measureReal_abs_sub_integral_ge_le_two_mul_exp_fin`,
  `bernoulliProdMeasure_real_abs_sub_integral_ge_le_two_mul_exp`,
  `bernoulliHomMeasure_real_abs_sub_integral_ge_le_two_mul_exp`.
- **BGW total progeny and Cramér rate (Lemma 2.3)**:
  `gwTotalProgeny`, `gwCramerRate`, `bgwForestTail`,
  `gwTreeMeasure_le_gwTotalProgeny_le_exp`, `gwTreeMeasure_le_gwTotalProgeny_subcritical`,
  `exists_subcritical_bgw_counterexample_literal_size_lem`.
- **Subcritical binomial rate and progeny tails (Equation (2), Corollary 2.4)**:
  `binSubcritRate`, `binSubcritRate_eq`, `binSubcritRate_pos`,
  `tendsto_gwCramerRate_binomial_subcritical`,
  `gwTreeMeasure_real_le_gwTotalProgeny_binomial_asymptotic`,
  `exists_nat_gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp_div_two`.

## Source correspondence

- `main.tex` Section 2.1 (lines 170–242): Lemma 2.1, Theorem 2.2, Lemma 2.3,
  Equation (2), and Corollary 2.4.

## Formalization Notes

- **Lemma 2.3 (`main.tex` lines 205–214)**: the printed unshifted bound
  $\mathbb{P}(|V(T)| \ge k) \le \exp(-k h_\nu)$ does not hold at $k = 1$ when $h_\nu > 0$ and is
  strictly exceeded for every $k \ge 1$ on $\mathrm{Bin}(1, 1/2)$
  (`exists_subcritical_bgw_counterexample_literal_size_lem`). The sharp Kemperman–Dwass upper
  bound is $\exp(-(k - 1) h_\nu)$ (`gwTreeMeasure_le_gwTotalProgeny_subcritical`), which implies
  both display bounds of Corollary 2.4 with threshold $k_0 = 2$.
- **Equation (2) (`main.tex` lines 228–230)**: `binSubcritRate ε` formalizes the supremum
  $\phi(\varepsilon) = \sup_{\theta > 0}(\theta + 1 - \varepsilon - (1 - \varepsilon)\exp(\theta))$
  and evaluates explicitly to $-\varepsilon - \log(1 - \varepsilon) > 0$ (`binSubcritRate_eq`,
  `binSubcritRate_pos`).
-/

public section

namespace Papers.arxiv_2103_07325

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (s : Set α) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

/-! ### 1. Binomial Chernoff Tail Bounds -/

section BinomialChernoff
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma isProbabilityMeasure_of_hasLaw_binomial {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) : IsProbabilityMeasure P :=
  ⟨by rw [← preimage_univ (f := X), ← Measure.map_apply_of_aemeasurable hX.aemeasurable .univ,
    hX.map_eq, measure_univ]⟩

private lemma map_cast_binomial_eq_dirac_zero_of_mul_eq_zero {n : ℕ} {p : unitInterval}
    (h0 : (p : ℝ) * (n : ℝ) = 0) : Bin(ℝ, n, p) = Measure.dirac 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact map_cast_binomial_zero
  · have hp0 : (p : ℝ) = 0 := (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr hn.ne')
    rw [map_cast_binomial_eq_sum_dirac, Finset.sum_eq_single 0]
    · simp [hp0]
    · intro k _ hk0; simp [hp0, zero_pow hk0]
    · simp

/-- Additive upper-tail Chernoff inequality for `X ~ Bin(ℝ, n, p)` and any `t ≥ 0`. -/
theorem measureReal_ge_integral_add_binomial_le_exp {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | P[X] + t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (P[X] + t / 3))) := by
  have := isProbabilityMeasure_of_hasLaw_binomial hX
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa only [add_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, Real.exp_zero] using measureReal_le_one_of_prob P _
  have hm_eq : P[X] = (p : ℝ) * (n : ℝ) := integral_of_hasLaw_binomial hX
  rcases (mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)).eq_or_lt with hm0 | hm_pos
  · have hP0 : P {ω | P[X] + t ≤ X ω} = 0 := by
      rw [show {ω | P[X] + t ≤ X ω} = X ⁻¹' Ici (P[X] + t) from rfl,
        ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici, hX.map_eq,
        map_cast_binomial_eq_dirac_zero_of_mul_eq_zero hm0.symm, hm_eq, ← hm0, zero_add]
      simp [ht_pos.not_ge]
    rw [measureReal_def, hP0, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · have hraw := measureReal_ge_one_add_mul_le_exp_of_hasLaw_map_cast_binomial hX
      (div_nonneg ht hm_pos.le)
    have hthr : (1 + t / ((p : ℝ) * (n : ℝ))) * ((p : ℝ) * (n : ℝ)) = P[X] + t := by
      rw [hm_eq, add_mul, one_mul, div_mul_cancel₀ _ hm_pos.ne']
    have hexp : -((p : ℝ) * (n : ℝ)) * (t / ((p : ℝ) * (n : ℝ))) ^ 2 /
        (2 + 2 * (t / ((p : ℝ) * (n : ℝ))) / 3) = -t ^ 2 / (2 * (P[X] + t / 3)) := by
      have hp_ne : (p : ℝ) ≠ 0 := (pos_of_mul_pos_left hm_pos (Nat.cast_nonneg n)).ne'
      have hn_ne : (n : ℝ) ≠ 0 := (pos_of_mul_pos_right hm_pos (unitInterval.nonneg p)).ne'
      have hden : 2 + 2 * (t / ((p : ℝ) * (n : ℝ))) / 3 ≠ 0 := by positivity
      rw [hm_eq]; field_simp [hp_ne, hn_ne, hden]
    simpa only [hthr, hexp] using hraw

/-- Additive lower-tail Chernoff inequality for `X ~ Bin(ℝ, n, p)` and any `t ≥ 0`. -/
theorem measureReal_le_integral_sub_binomial_le_exp {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X ω ≤ P[X] - t} ≤ Real.exp (-t ^ 2 / (2 * P[X])) := by
  have := isProbabilityMeasure_of_hasLaw_binomial hX
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa only [sub_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, Real.exp_zero] using measureReal_le_one_of_prob P _
  have hm_eq : P[X] = (p : ℝ) * (n : ℝ) := integral_of_hasLaw_binomial hX
  rcases (mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)).eq_or_lt with hm0 | hm_pos
  · have hP0 : P {ω | X ω ≤ P[X] - t} = 0 := by
      rw [show {ω | X ω ≤ P[X] - t} = X ⁻¹' Iic (P[X] - t) from rfl,
        ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, hX.map_eq,
        map_cast_binomial_eq_dirac_zero_of_mul_eq_zero hm0.symm, hm_eq, ← hm0, zero_sub]
      simp [show ¬ ((0 : ℝ) ≤ -t) by linarith]
    rw [measureReal_def, hP0, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · have hraw := measureReal_le_one_sub_mul_le_exp_of_hasLaw_map_cast_binomial hX
      (div_nonneg ht hm_pos.le)
    have hthr : (1 - t / ((p : ℝ) * (n : ℝ))) * ((p : ℝ) * (n : ℝ)) = P[X] - t := by
      rw [hm_eq, sub_mul, one_mul, div_mul_cancel₀ _ hm_pos.ne']
    have hexp : -((p : ℝ) * (n : ℝ)) * (t / ((p : ℝ) * (n : ℝ))) ^ 2 / 2 =
        -t ^ 2 / (2 * P[X]) := by rw [hm_eq]; field_simp [hm_pos.ne']
    simpa only [hthr, hexp] using hraw

/-- Combined additive upper- and lower-tail Chernoff inequalities for `X ~ Bin(ℝ, n, p)`. -/
theorem measureReal_binomial_chernoff_additive {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | P[X] + t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (P[X] + t / 3))) ∧
      P.real {ω | X ω ≤ P[X] - t} ≤ Real.exp (-t ^ 2 / (2 * P[X])) :=
  ⟨measureReal_ge_integral_add_binomial_le_exp hX ht,
    measureReal_le_integral_sub_binomial_le_exp hX ht⟩

/-- Multiplicative lower-tail Chernoff inequality for `X ~ Bin(ℝ, n, p)` and `δ > 0`. -/
theorem measureReal_le_one_sub_mul_integral_binomial_le_exp {X : Ω → ℝ} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | X ω ≤ (1 - δ) * P[X]} ≤ Real.exp (-δ ^ 2 * P[X] / 2) := by
  rw [integral_of_hasLaw_binomial hX]
  exact (measureReal_le_one_sub_mul_le_exp_of_hasLaw_map_cast_binomial hX hδ.le).trans_eq
    (by congr 1; ring)

/-- Multiplicative upper-tail Chernoff inequality for `X ~ Bin(ℝ, n, p)` and `δ > 0`. -/
theorem measureReal_ge_one_add_mul_integral_binomial_le_exp {X : Ω → ℝ} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | (1 + δ) * P[X] ≤ X ω} ≤ Real.exp (-δ ^ 2 * P[X] / (2 + δ)) := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p; rw [integral_of_hasLaw_binomial hX]
  refine (measureReal_ge_one_add_mul_le_exp_of_hasLaw_map_cast_binomial hX hδ.le).trans
    (Real.exp_le_exp.mpr ?_)
  have hdiv : ((p : ℝ) * n) * δ ^ 2 / (2 + δ) ≤ ((p : ℝ) * n) * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith [show -δ ^ 2 * ((p : ℝ) * n) / (2 + δ) = -(((p : ℝ) * n) * δ ^ 2 / (2 + δ)) by ring,
    show -((p : ℝ) * n) * δ ^ 2 / (2 + 2 * δ / 3) = -(((p : ℝ) * n) * δ ^ 2 / (2 + 2 * δ / 3))
      by ring]

/-- Two-sided multiplicative Chernoff inequality for `X ~ Bin(ℝ, n, p)` and `δ ∈ (0, 1)`. -/
theorem measureReal_abs_sub_integral_ge_binomial_le_two_mul_exp {X : Ω → ℝ} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | δ * P[X] ≤ |X ω - P[X]|} ≤ 2 * Real.exp (-δ ^ 2 * P[X] / 3) := by
  have := isProbabilityMeasure_of_hasLaw_binomial hX
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hm_nn : 0 ≤ P[X] := by rw [integral_of_hasLaw_binomial hX]; positivity
  have hsub : {ω | δ * P[X] ≤ |X ω - P[X]|} ⊆
      {ω | X ω ≤ (1 - δ) * P[X]} ∪ {ω | (1 + δ) * P[X] ≤ X ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    rcases le_or_gt (X ω) P[X] with hle | hgt
    · left; rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hω; linarith
    · right; rw [abs_of_pos (sub_pos.mpr hgt)] at hω; linarith
  have h2 : Real.exp (-δ ^ 2 * P[X] / (2 + δ)) ≤ Real.exp (-δ ^ 2 * P[X] / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ δ ^ 2 * P[X])
      (by linarith : 0 < 2 + δ) (by linarith : 2 + δ ≤ 3)
    linarith [show -δ ^ 2 * P[X] / (2 + δ) = -(δ ^ 2 * P[X] / (2 + δ)) by ring,
      show -δ ^ 2 * P[X] / 3 = -(δ ^ 2 * P[X] / 3) by ring]
  have h1 : Real.exp (-δ ^ 2 * P[X] / 2) ≤ Real.exp (-δ ^ 2 * P[X] / 3) := by
    have : 0 ≤ δ ^ 2 * P[X] := by positivity
    exact Real.exp_le_exp.mpr (by linarith [show -δ ^ 2 * P[X] / 2 = -(δ ^ 2 * P[X] / 2) by ring,
      show -δ ^ 2 * P[X] / 3 = -(δ ^ 2 * P[X] / 3) by ring])
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add (measureReal_le_one_sub_mul_integral_binomial_le_exp hX hδ0)
      (measureReal_ge_one_add_mul_integral_binomial_le_exp hX hδ0)).trans
      ((add_le_add h1 h2).trans_eq (by ring)))

/-- Pushforward of `X ~ Bin(n, p)` under `Nat.cast` to `(fun ω ↦ (X ω : ℝ)) ~ Bin(ℝ, n, p)`. -/
theorem hasLaw_cast_binomial {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) P :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hX

/-- Combined additive Chernoff inequalities for a `ℕ`-valued binomial variable `X ~ Bin(n, p)`. -/
theorem measureReal_cast_binomial_chernoff_additive {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | P[fun ω' ↦ (X ω' : ℝ)] + t ≤ (X ω : ℝ)} ≤
        Real.exp (-t ^ 2 / (2 * (P[fun ω' ↦ (X ω' : ℝ)] + t / 3))) ∧
      P.real {ω | (X ω : ℝ) ≤ P[fun ω' ↦ (X ω' : ℝ)] - t} ≤
        Real.exp (-t ^ 2 / (2 * P[fun ω' ↦ (X ω' : ℝ)])) :=
  measureReal_binomial_chernoff_additive (hasLaw_cast_binomial hX) ht

/-- Two-sided multiplicative Chernoff inequality for `X ~ Bin(n, p)` and `δ ∈ (0, 1)`. -/
theorem measureReal_cast_abs_sub_integral_ge_binomial_le_two_mul_exp {X : Ω → ℕ} {n : ℕ}
    {p : unitInterval} (hX : HasLaw X Bin(n, p) P) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | δ * P[fun ω' ↦ (X ω' : ℝ)] ≤ |(X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)]|} ≤
      2 * Real.exp (-δ ^ 2 * P[fun ω' ↦ (X ω' : ℝ)] / 3) :=
  measureReal_abs_sub_integral_ge_binomial_le_two_mul_exp (hasLaw_cast_binomial hX) hδ0 hδ1

end BinomialChernoff

/-! ### 2. Bounded-Differences Concentration Inequality -/

section BoundedDifferencesAzuma

/-- Bounded-differences concentration inequality on a finite product measure `Measure.pi μ`. -/
theorem measureReal_abs_sub_integral_ge_le_two_mul_exp {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, c i ^ 2)) := by
  refine (hbd.measureReal_abs_sub_integral_ge_le μ hf ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)).eq_or_lt with h0 | hc
  · rw [← h0]; simp
  · have hdiv : t ^ 2 / (2 * ∑ i, c i ^ 2) ≤ t ^ 2 / ((∑ i, c i ^ 2) / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (half_pos hc) (by linarith)
    linarith [show -2 * t ^ 2 / ∑ i, c i ^ 2 = -(t ^ 2 / ((∑ i, c i ^ 2) / 2)) by ring,
      show -t ^ 2 / (2 * ∑ i, c i ^ 2) = -(t ^ 2 / (2 * ∑ i, c i ^ 2)) by ring]

/-- Bounded-differences concentration inequality for independent random variables
`(X i)_{i : Fin n}` on `(Ω, P)`. -/
theorem measureReal_abs_sub_integral_ge_le_two_mul_exp_fin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {Λ : Fin n → Type*}
    [∀ i, MeasurableSpace (Λ i)] {X : ∀ i : Fin n, Ω → Λ i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {f : (∀ i : Fin n, Λ i) → ℝ} (hf : Measurable f) {c : Fin n → ℝ}
    (hbd : ∀ (i : Fin n) (x : ∀ j : Fin n, Λ j) (x' : Λ i),
      |f x - f (Function.update x i x')| ≤ c i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i : Fin n, c i ^ 2)) := by
  let μ : ∀ i : Fin n, Measure (Λ i) := fun i ↦ P.map (X i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨by rw [Measure.map_apply (hX_meas i) .univ, preimage_univ, measure_univ]⟩
  let Φ : Ω → ∀ i : Fin n, Λ i := fun ω i ↦ X i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX_meas
  have hmap_pi : P.map Φ = Measure.pi μ :=
    hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable
  have hint_eq : ∫ ω', f (Φ ω') ∂P = ∫ y, f y ∂Measure.pi μ := by
    rw [← hmap_pi, integral_map hΦ_meas.aemeasurable hf.aestronglyMeasurable]
  have hbd' : HasBoundedDifferences f c :=
    (hasBoundedDifferences_iff_update (f := f) (c := c)).mpr fun i x y ↦ by
      rw [abs_sub_comm]; exact hbd i x y
  let E : Set (∀ i : Fin n, Λ i) := {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|}
  have hE_meas : MeasurableSet E := measurableSet_Ici.preimage ((hf.sub_const _).norm)
  have hprob : P.real (Φ ⁻¹' E) = (Measure.pi μ).real E := by
    rw [← hmap_pi, map_measureReal_apply hΦ_meas hE_meas]
  change P.real {ω | t ≤ |f (Φ ω) - ∫ ω', f (Φ ω') ∂P|} ≤ _; rw [hint_eq]
  exact hprob.trans_le (measureReal_abs_sub_integral_ge_le_two_mul_exp μ hf hbd' ht)

/-- Bounded-differences concentration inequality on `bernoulliProdMeasure p`. -/
theorem bernoulliProdMeasure_real_abs_sub_integral_ge_le_two_mul_exp {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliProdMeasure p).real {ω | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, c i ^ 2)) := by
  rw [bernoulliProdMeasure_eq_pi p]
  exact measureReal_abs_sub_integral_ge_le_two_mul_exp _
    (fun _ _ ↦ measurableSpace_pi_bool_eq_top (ι := ι) ▸ trivial) hbd ht

/-- Bounded-differences concentration inequality on `bernoulliHomMeasure ι p`. -/
theorem bernoulliHomMeasure_real_abs_sub_integral_ge_le_two_mul_exp {ι : Type*} [Fintype ι]
    (p : unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliHomMeasure ι p).real {ω | t ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure ι p|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, c i ^ 2)) :=
  bernoulliProdMeasure_real_abs_sub_integral_ge_le_two_mul_exp (fun _ ↦ p) hbd ht

end BoundedDifferencesAzuma

/-! ### 3. BGW Total Progeny, Cramér Rate, Counterexample Witness, and Tail Bounds -/

section BGWProgenyAndErratum

/-- Extended-natural total progeny `|V(T(ω))| = (ulamHarrisAliveSet ω).encard ∈ ℕ∞` of an
Ulam–Harris offspring configuration `ω`. -/
@[nolint defsWithUnderscore]
noncomputable def gwTotalProgeny (ω : List ℕ → ℕ) : ℕ∞ := (ulamHarrisAliveSet ω).encard

theorem gwTotalProgeny_def (ω : List ℕ → ℕ) : gwTotalProgeny ω = (ulamHarrisAliveSet ω).encard := by
  rfl

/-- Every Ulam–Harris tree contains at least its root, so `1 ≤ gwTotalProgeny ω`. -/
theorem one_le_gwTotalProgeny (ω : List ℕ → ℕ) : 1 ≤ gwTotalProgeny ω := by
  rw [gwTotalProgeny_def]
  exact Set.one_le_encard_iff_nonempty.mpr ⟨[], nil_mem_ulamHarrisAliveSet ω⟩

/-- Monotonicity of `gwTotalProgeny` with respect to pointwise order on offspring counts. -/
theorem gwTotalProgeny_mono {ω₁ ω₂ : List ℕ → ℕ} (hle : ω₁ ≤ ω₂) :
    gwTotalProgeny ω₁ ≤ gwTotalProgeny ω₂ := by
  rw [gwTotalProgeny_def, gwTotalProgeny_def]
  exact Set.encard_le_encard (ulamHarrisAliveSet_mono hle)

/-- Kőnig's lemma characterization of infinite total progeny `gwTotalProgeny ω = ⊤`. -/
theorem gwTotalProgeny_eq_top_iff (ω : List ℕ → ℕ) :
    gwTotalProgeny ω = ⊤ ↔ HasInfiniteUlamHarrisRay ω := by
  rw [gwTotalProgeny_def, Set.encard_eq_top_iff,
    hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet]

private lemma encard_biUnion_range {α : Type*} (S : ℕ → Set α) (n : ℕ)
    (hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint S) :
    (⋃ i ∈ Finset.range n, S i).encard = ∑ i ∈ Finset.range n, (S i).encard := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd_last : Disjoint (S n) (⋃ i ∈ Finset.range n, S i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self n)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
          (Finset.mem_range.mp hi).ne'
    simp only [Finset.range_add_one, Finset.mem_insert, iUnion_iUnion_eq_or_left]
    rw [Set.encard_union_eq hd_last,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ n)))),
      Finset.sum_insert Finset.notMem_range_self]

/-- Root-subtree decomposition of `gwTotalProgeny`. -/
theorem gwTotalProgeny_eq_one_add_sum_ulamHarrisShift (ω : List ℕ → ℕ) :
    gwTotalProgeny ω = 1 + ∑ i ∈ Finset.range (ω []), gwTotalProgeny (ulamHarrisShift [i] ω) := by
  let S : ℕ → Set (List ℕ) := fun i ↦ (List.cons i) '' ulamHarrisAliveSet (ulamHarrisShift [i] ω)
  have hpart : ulamHarrisAliveSet ω = insert [] (⋃ i ∈ Finset.range (ω []), S i) := by
    ext u; cases u with
    | nil => simp
    | cons i w =>
      simp only [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
        decide_eq_true_eq, mem_insert_iff, reduceCtorEq, false_or, mem_iUnion, Finset.mem_range,
        exists_prop, S, mem_image, List.cons.injEq]
      exact ⟨fun ⟨hi, hw⟩ ↦ ⟨i, hi, w, hw, rfl, rfl⟩,
        fun ⟨j, hj, v, hv, h1, h2⟩ ↦ ⟨h1 ▸ hj, h1 ▸ h2 ▸ hv⟩⟩
  have hdisj : (Finset.range (ω []) : Set ℕ).PairwiseDisjoint S := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ hij (List.cons.inj (h1.trans h2.symm)).1
  rw [gwTotalProgeny_def, hpart, Set.encard_insert_of_notMem (by simp [S]), add_comm,
    encard_biUnion_range S (ω []) hdisj]
  simp only [gwTotalProgeny_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (List.cons_injective (a := i)).encard_image _

private lemma ulamHarrisGenSize_eq_zero_of_le {ω : List ℕ → ℕ} {m n : ℕ}
    (hm : ulamHarrisGenSize ω m = 0) (hmn : m ≤ n) : ulamHarrisGenSize ω n = 0 := by
  induction hmn with
  | refl => exact hm
  | @step r _ ih =>
    rw [ulamHarrisGenSize_apply, Finset.card_eq_zero] at ih ⊢
    rw [ulamHarrisGenFinset_succ, ih, Finset.biUnion_empty]

private lemma ulamHarrisBallFinset_eq_alive_of_genSize_zero {ω : List ℕ → ℕ} {m : ℕ}
    (hm : ulamHarrisGenSize ω m = 0) :
    (ulamHarrisBallFinset ω m : Set (List ℕ)) = ulamHarrisAliveSet ω := by
  ext u; rw [Finset.mem_coe, mem_ulamHarrisBallFinset, mem_ulamHarrisAliveSet_iff]
  refine ⟨fun h ↦ h.2, fun hu ↦ ⟨?_, hu⟩⟩
  by_contra! hlt; have hz := ulamHarrisGenSize_eq_zero_of_le hm hlt.le
  rw [ulamHarrisGenSize_apply, Finset.card_eq_zero] at hz
  exact Finset.notMem_empty u (hz ▸ mem_ulamHarrisGenFinset.mpr ⟨rfl, hu⟩)

/-- Finite-ball characterization `(k : ℕ∞) ≤ gwTotalProgeny ω ↔ k ≤ ulamHarrisBallSize ω k`. -/
theorem le_gwTotalProgeny_iff_le_ulamHarrisBallSize (ω : List ℕ → ℕ) (k : ℕ) :
    (k : ℕ∞) ≤ gwTotalProgeny ω ↔ k ≤ ulamHarrisBallSize ω k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · by_cases hsurv : ∀ n ≤ k, 0 < ulamHarrisGenSize ω n
    · rw [ulamHarrisBallSize_eq_sum]
      exact (Nat.le_succ k).trans ((by simp : k + 1 = ∑ _n ∈ Finset.range (k + 1), 1).trans_le
        (Finset.sum_le_sum fun n hn ↦ hsurv n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))))
    · push Not at hsurv; rcases hsurv with ⟨m, hmk, hm0⟩
      have hball_m := ulamHarrisBallFinset_eq_alive_of_genSize_zero (Nat.eq_zero_of_le_zero hm0)
      have heq_k : (ulamHarrisBallFinset ω k : Set (List ℕ)) = ulamHarrisAliveSet ω :=
        Set.Subset.antisymm (fun _ hu ↦ (mem_ulamHarrisBallFinset.mp (Finset.mem_coe.mp hu)).2)
          (hball_m ▸ fun _ hu ↦ by
            rw [Finset.mem_coe, mem_ulamHarrisBallFinset] at hu ⊢; exact ⟨hu.1.trans hmk, hu.2⟩)
      rw [gwTotalProgeny_def, ← heq_k, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hk
      rwa [ulamHarrisBallSize_apply]
  · rw [gwTotalProgeny_def]
    exact (Nat.cast_le.mpr hk).trans ((Set.encard_coe_eq_coe_finsetCard _).symm.trans_le
      (Set.encard_le_encard fun _ hu ↦ (mem_ulamHarrisBallFinset.mp (Finset.mem_coe.mp hu)).2))

/-- Measurability of the upper tail event `{ω | (k : ℕ∞) ≤ gwTotalProgeny ω}`. -/
theorem measurableSet_le_gwTotalProgeny (k : ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | (k : ℕ∞) ≤ gwTotalProgeny ω} := by
  rw [show {ω : List ℕ → ℕ | (k : ℕ∞) ≤ gwTotalProgeny ω} =
      (fun ω ↦ ulamHarrisBallSize ω k) ⁻¹' Ici k by
    ext ω; simp [le_gwTotalProgeny_iff_le_ulamHarrisBallSize]]
  exact (measurable_ulamHarrisBallSize k) measurableSet_Ici

private lemma measurableSet_gwTotalProgeny_singleton (x : ℕ∞) :
    MeasurableSet (gwTotalProgeny ⁻¹' {x}) := by
  cases x with
  | top =>
    rw [show gwTotalProgeny ⁻¹' {(⊤ : ℕ∞)} = {ω | HasInfiniteUlamHarrisRay ω} by
      ext ω; simp [gwTotalProgeny_eq_top_iff]]
    exact measurableSet_hasInfiniteUlamHarrisRay
  | coe k =>
    rw [show gwTotalProgeny ⁻¹' {(k : ℕ∞)} =
        {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} \ {ω | ((k + 1 : ℕ) : ℕ∞) ≤ gwTotalProgeny ω} by
      ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq, not_le]
      cases h : gwTotalProgeny ω with | top => simp | coe m => norm_cast; omega]
    exact (measurableSet_le_gwTotalProgeny k).diff (measurableSet_le_gwTotalProgeny (k + 1))

/-- Measurability of `gwTotalProgeny : (List ℕ → ℕ) → ℕ∞`. -/
theorem measurable_gwTotalProgeny : Measurable gwTotalProgeny := fun s _ ↦ by
  rw [show gwTotalProgeny ⁻¹' s = ⋃ x ∈ s, gwTotalProgeny ⁻¹' {x} by ext; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦
    measurableSet_gwTotalProgeny_singleton x

/-- One-sided Cramér rate `gwCramerRate ν = cramerRatePos (fun k : ℕ ↦ (k : ℝ)) ν 1 ∈ ℝ≥0∞`
at level `1` of an offspring distribution `ν`. -/
@[nolint defsWithUnderscore]
noncomputable def gwCramerRate (ν : Measure ℕ) : ℝ≥0∞ := cramerRatePos (fun k : ℕ ↦ (k : ℝ)) ν 1

theorem gwCramerRate_def (ν : Measure ℕ) :
    gwCramerRate ν = cramerRatePos (fun k : ℕ ↦ (k : ℝ)) ν 1 := by rfl

/-- Supremum representation of `gwCramerRate ν` over strictly positive tilts `θ > 0`. -/
theorem gwCramerRate_eq_sSup_Ioi (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    gwCramerRate ν = sSup ((fun θ : ℝ ↦ ENNReal.ofReal
      (θ - Real.log (∫ k : ℕ, Real.exp (θ * (k : ℝ)) ∂ν))) ''
        (integrableExpSet (fun k : ℕ ↦ (k : ℝ)) ν ∩ Ioi 0)) := by
  rw [gwCramerRate_def, cramerRatePos_def]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨θ, ⟨hθ_int, hθ_nn⟩, rfl⟩
    rcases hθ_nn.eq_or_lt with rfl | hθ_pos
    · simp
    · exact le_sSup ⟨θ, ⟨hθ_int, hθ_pos⟩, by simp [cgf, mgf]⟩
  · rintro _ ⟨θ, ⟨hθ_int, hθ_pos⟩, rfl⟩
    exact le_sSup ⟨θ, ⟨hθ_int, hθ_pos.le⟩, by simp [cgf, mgf]⟩

/-- Any nonnegative exponential tilt `θ ≥ 0` bounds `gwCramerRate ν` from below. -/
theorem ofReal_sub_cgf_le_gwCramerRate {ν : Measure ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : Integrable (fun k : ℕ ↦ Real.exp (θ * (k : ℝ))) ν) :
    ENNReal.ofReal (θ - cgf (fun k : ℕ ↦ (k : ℝ)) ν θ) ≤ gwCramerRate ν := by
  simpa only [gwCramerRate_def, mul_one] using le_cramerRatePos_of_mem hθ hθ0 1

/-- Strict positivity of `gwCramerRate ν` under `∃ s > 1, Integrable (fun k ↦ s ^ k) ν` and
`offspringMean ν < 1`. -/
theorem gwCramerRate_pos_of_exists_gt_one_integrable_pow {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hs : ∃ s > (1 : ℝ), Integrable (fun k : ℕ ↦ s ^ k) ν) (hm : offspringMean ν < 1) :
    0 < gwCramerRate ν := by
  rcases hs with ⟨s, hs1, hs_int⟩
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun k : ℕ ↦ (k : ℝ)) ν) := by
    rw [mem_interior_integrableExpSet_zero_iff Measurable.of_discrete.aemeasurable]
    refine ⟨Real.log s, Real.log_pos hs1, ?_⟩
    convert hs_int using 1; ext k
    rw [abs_of_nonneg (Nat.cast_nonneg k), mul_comm, Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans hs1)]
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := integrable_of_mem_interior_integrableExpSet h0
  have hmean : (∫ k : ℕ, (k : ℝ) ∂ν) < 1 := by rwa [← offspringMean_def]
  rw [gwCramerRate_def, ← cramerRate_eq_cramerRatePos_of_ge hint hmean.le]
  exact cramerRate_pos_of_ne_integral h0 hmean.ne'

/-- Recursive probability `bgwForestTail ν m q` that `q` independent BGW(`ν`) trees have combined
total progeny at least `m`. -/
@[nolint defsWithUnderscore]
noncomputable def bgwForestTail (ν : Measure ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, q + 1 => ∫ r : ℕ, bgwForestTail ν m (q + r) ∂ν

@[simp, grind =] theorem bgwForestTail_zero_left (ν : Measure ℕ) (q : ℕ) :
    bgwForestTail ν 0 q = 1 := by rw [bgwForestTail]

@[simp, grind =] theorem bgwForestTail_succ_zero (ν : Measure ℕ) (m : ℕ) :
    bgwForestTail ν (m + 1) 0 = 0 := by rw [bgwForestTail]

@[simp, grind =] theorem bgwForestTail_succ_succ (ν : Measure ℕ) (m q : ℕ) :
    bgwForestTail ν (m + 1) (q + 1) = ∫ r : ℕ, bgwForestTail ν m (q + r) ∂ν := by
  rw [bgwForestTail]

/-- Values of `bgwForestTail ν m q` lie in `[0, 1]` for any probability measure `ν`. -/
theorem bgwForestTail_mem_Icc (ν : Measure ℕ) [IsProbabilityMeasure ν] (m q : ℕ) :
    bgwForestTail ν m q ∈ Icc (0 : ℝ) 1 := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rcases q with _ | q
    · simp
    · rw [bgwForestTail_succ_succ]; refine ⟨integral_nonneg fun r ↦ (ih (q + r)).1, ?_⟩
      have hint : Integrable (fun r : ℕ ↦ bgwForestTail ν m (q + r)) ν :=
        Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun r ↦ by
            rw [Real.norm_of_nonneg (ih (q + r)).1]; exact (ih (q + r)).2)
      exact (integral_mono hint (integrable_const 1) fun r ↦ (ih (q + r)).2).trans_eq (by simp)

private lemma integrable_bgwForestTail_add (ν : Measure ℕ) [IsProbabilityMeasure ν] (m q : ℕ) :
    Integrable (fun r : ℕ ↦ bgwForestTail ν m (q + r)) ν :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun r ↦ by
      have h := bgwForestTail_mem_Icc ν m (q + r); rw [Real.norm_of_nonneg h.1]; exact h.2)

/-- When `m ≤ q`, `q` trees already have at least `q ≥ m` roots, so `bgwForestTail ν m q = 1`. -/
theorem bgwForestTail_eq_one_of_le (ν : Measure ℕ) [IsProbabilityMeasure ν] {m q : ℕ}
    (hle : m ≤ q) : bgwForestTail ν m q = 1 := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rcases q with _ | q
    · omega
    · rw [bgwForestTail_succ_succ,
        show (fun r : ℕ ↦ bgwForestTail ν m (q + r)) = fun _ ↦ 1 from funext fun r ↦ ih (by omega)]
      simp

/-- Monotonicity of `bgwForestTail ν m` in the number of root trees. -/
theorem bgwForestTail_mono_right (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℕ) :
    Monotone (bgwForestTail ν m) := by
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro q₁ q₂ hq; rcases q₁ with _ | q₁
    · exact (bgwForestTail_mem_Icc ν (m + 1) q₂).1
    · rcases q₂ with _ | q₂
      · omega
      · rw [bgwForestTail_succ_succ, bgwForestTail_succ_succ]
        exact integral_mono (integrable_bgwForestTail_add ν m q₁)
          (integrable_bgwForestTail_add ν m q₂) fun r ↦ ih (by omega)

private def joinForest (q r : ℕ) (p : (ℕ → List ℕ → ℕ) × (Fin q → List ℕ → ℕ)) (j : Fin (q + r)) :
    List ℕ → ℕ := if hj : (j : ℕ) < q then p.2 ⟨(j : ℕ), hj⟩ else p.1 ((j : ℕ) - q)

private lemma measurable_joinForest (q r : ℕ) : Measurable (joinForest q r) :=
  measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : (j : ℕ) < q
    · let j' : Fin q := ⟨(j : ℕ), hj⟩
      rw [show (fun p ↦ joinForest q r p j) = fun p ↦ p.2 j' from
        funext fun p ↦ by simp [joinForest, hj, j']]
      exact (measurable_pi_apply j').comp measurable_snd
    · rw [show (fun p ↦ joinForest q r p j) = fun p ↦ p.1 ((j : ℕ) - q) from
        funext fun p ↦ by simp [joinForest, hj]]
      exact (measurable_pi_apply ((j : ℕ) - q)).comp measurable_fst

private lemma joinForest_map_eq_pi (ν : Measure ℕ) [IsProbabilityMeasure ν] (q r : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure ν)).prod
      (Measure.pi (fun _ : Fin q ↦ gwTreeMeasure ν))).map (joinForest q r) =
        Measure.pi (fun _ : Fin (q + r) ↦ gwTreeMeasure ν) := by
  refine (Measure.pi_eq fun C hC ↦ ?_).symm
  rw [Measure.map_apply (measurable_joinForest q r) (MeasurableSet.univ_pi hC)]
  let S_inf : Set (ℕ → List ℕ → ℕ) :=
    (↑(Finset.range r) : Set ℕ).pi fun i ↦ if hi : i < r then C ⟨q + i, by omega⟩ else Set.univ
  let S_fin : Set (Fin q → List ℕ → ℕ) := Set.univ.pi fun j : Fin q ↦ C ⟨j, by omega⟩
  have hpre : joinForest q r ⁻¹' (Set.univ.pi C) = S_inf ×ˢ S_fin := by
    ext ⟨sub, rest⟩
    simp only [mem_preimage, mem_prod, S_inf, S_fin, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
      mem_univ, forall_true_left, joinForest]
    refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun j ↦ by simpa [j.isLt] using h ⟨j, by omega⟩⟩,
      fun ⟨h1, h2⟩ ⟨k, hk⟩ ↦ ?_⟩
    · simp only [hi, ↓reduceDIte]; have hnot : ¬ (q + i < q) := by omega
      simpa [hnot, Nat.add_sub_cancel_left] using h ⟨q + i, by omega⟩
    · by_cases hkq : k < q
      · simpa [hkq] using h2 ⟨k, hkq⟩
      · have hkr : k - q < r := by omega
        have h1' := h1 (k - q) hkr; simp only [hkr, ↓reduceDIte] at h1'
        have heq : (⟨q + (k - q), by omega⟩ : Fin (q + r)) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        simpa [hkq, heq] using h1'
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi (fun _ : ℕ ↦ gwTreeMeasure ν)
    (fun i hi ↦ by simp only [Finset.mem_range.mp hi, ↓reduceDIte]; exact hC _), mul_comm]
  let e : Fin q ⊕ Fin r ≃ Fin (q + r) := finSumFinEquiv
  rw [← e.prod_comp (fun j : Fin (q + r) ↦ gwTreeMeasure ν (C j)), Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ rfl) ?_
  rw [← Fin.prod_univ_eq_prod_range
    (fun i ↦ gwTreeMeasure ν (if hi : i < r then C ⟨q + i, by omega⟩ else Set.univ)) r]
  exact Finset.prod_congr rfl fun i _ ↦ by dsimp [e]; simp only [i.isLt, ↓reduceDIte]; congr 2

private lemma measurableSet_sum_gwTotalProgeny {ι : Type*} (s : Finset ι) (m : ℕ) :
    MeasurableSet {ωs : ι → List ℕ → ℕ | (m : ℕ∞) ≤ ∑ j ∈ s, gwTotalProgeny (ωs j)} := by
  let S : Set (s → ℕ∞) := {f | (m : ℕ∞) ≤ ∑ j : s, f j}
  rw [show {ωs : ι → List ℕ → ℕ | (m : ℕ∞) ≤ ∑ j ∈ s, gwTotalProgeny (ωs j)} =
      ⋃ f ∈ S, ⋂ j : s, (fun ωs : ι → List ℕ → ℕ ↦ ωs j.1) ⁻¹' (gwTotalProgeny ⁻¹' {f j}) by
    ext ωs; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, mem_singleton_iff, S,
      ← Finset.sum_attach s (fun j ↦ gwTotalProgeny (ωs j))]
    exact ⟨fun h ↦ ⟨fun j ↦ gwTotalProgeny (ωs j.1), h, fun _ ↦ rfl⟩,
      fun ⟨f, hf, heq⟩ ↦ by simpa [heq] using hf⟩]
  exact MeasurableSet.biUnion (Set.to_countable S) fun f _ ↦ MeasurableSet.iInter fun j ↦
    (measurable_pi_apply j.1) (measurableSet_gwTotalProgeny_singleton (f j))

private lemma sum_joinForest_eq {α : Type*} [AddCommMonoid α] (f : (List ℕ → ℕ) → α) (q r : ℕ)
    (sub : ℕ → List ℕ → ℕ) (rest : Fin q → List ℕ → ℕ) :
    (∑ i ∈ Finset.range r, f (sub i)) + (∑ j : Fin q, f (rest j)) =
      ∑ j : Fin (q + r), f (joinForest q r (sub, rest) j) := by
  rw [add_comm]; let eqv : Fin q ⊕ Fin r ≃ Fin (q + r) := finSumFinEquiv
  rw [← eqv.sum_comp (fun j : Fin (q + r) ↦ f (joinForest q r (sub, rest) j)),
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [eqv, joinForest, j.isLt]) ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f (sub i)) r]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnot : ¬ (q + (i : ℕ) < q) := by omega
  simp [eqv, joinForest, hnot]

private lemma pi_gwTreeMeasure_real_sum_ge_eq_bgwForestTail (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (m q : ℕ) :
    (Measure.pi (fun _ : Fin q ↦ gwTreeMeasure ν)).real
      {ωs | (m : ℕ∞) ≤ ∑ j : Fin q, gwTotalProgeny (ωs j)} = bgwForestTail ν m q := by
  induction m generalizing q with
  | zero =>
    rw [show {ωs : Fin q → List ℕ → ℕ | ((0 : ℕ) : ℕ∞) ≤ ∑ j, gwTotalProgeny (ωs j)} = Set.univ by
      ext; simp, probReal_univ, bgwForestTail_zero_left]
  | succ m ih =>
    rcases q with _ | q
    · rw [show {ωs : Fin 0 → List ℕ → ℕ | ((m + 1 : ℕ) : ℕ∞) ≤ ∑ j, gwTotalProgeny (ωs j)} = ∅ by
        ext; simp, measureReal_empty, bgwForestTail_succ_zero]
    · let μT := gwTreeMeasure ν; let π_q := Measure.pi (fun _ : Fin q ↦ μT)
      let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ List ℕ → ℕ) 0).symm
      have hmp0 := (measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ μT) 0).symm
      let E1 : Set ((List ℕ → ℕ) × (Fin q → List ℕ → ℕ)) :=
        {p | ((m + 1 : ℕ) : ℕ∞) ≤ gwTotalProgeny p.1 + ∑ j : Fin q, gwTotalProgeny (p.2 j)}
      have hstep1 : (Measure.pi (fun _ : Fin (q + 1) ↦ μT)).real
          {ωs | ((m + 1 : ℕ) : ℕ∞) ≤ ∑ j : Fin (q + 1), gwTotalProgeny (ωs j)} =
            (μT.prod π_q).real E1 := by
        rw [← hmp0.map_eq, map_measureReal_apply e0.measurable
          (measurableSet_sum_gwTotalProgeny Finset.univ (m + 1))]
        congr 1; ext ⟨ω₀, ωs⟩; simp [e0, E1, Fin.sum_univ_succ]
      let rootSplit : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) :=
        fun ω ↦ (ω [], fun i ↦ ulamHarrisShift [i] ω)
      have hrs_meas : Measurable rootSplit := (measurable_pi_apply []).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i])
      let μ_inf := Measure.infinitePi (fun _ : ℕ ↦ μT)
      let E3 : Set (ℕ × ((ℕ → List ℕ → ℕ) × (Fin q → List ℕ → ℕ))) :=
        {z | (m : ℕ∞) ≤ (∑ i ∈ Finset.range z.1, gwTotalProgeny (z.2.1 i)) +
          ∑ j : Fin q, gwTotalProgeny (z.2.2 j)}
      have hE3_meas : MeasurableSet E3 := by
        rw [show E3 = ⋃ r : ℕ, ({r} : Set ℕ) ×ˢ
            (joinForest q r ⁻¹' {ωs | (m : ℕ∞) ≤ ∑ j : Fin (q + r), gwTotalProgeny (ωs j)}) by
          ext ⟨r, sub, rest⟩; simp [E3, sum_joinForest_eq gwTotalProgeny q r sub rest]]
        exact MeasurableSet.iUnion fun r ↦ (measurableSet_singleton r).prod
          ((measurable_joinForest q r) (measurableSet_sum_gwTotalProgeny Finset.univ m))
      let Φ : (List ℕ → ℕ) × (Fin q → List ℕ → ℕ) →
          ℕ × ((ℕ → List ℕ → ℕ) × (Fin q → List ℕ → ℕ)) :=
        MeasurableEquiv.prodAssoc ∘ Prod.map rootSplit id
      have hΦ_meas : Measurable Φ :=
        (MeasurableEquiv.prodAssoc).measurable.comp (hrs_meas.prodMap measurable_id)
      have hΦ_map : (μT.prod π_q).map Φ = ν.prod (μ_inf.prod π_q) := by
        dsimp only [Φ]
        rw [← Measure.map_map (MeasurableEquiv.prodAssoc).measurable
            (hrs_meas.prodMap measurable_id),
          ← Measure.map_prod_map _ _ hrs_meas measurable_id, Measure.map_id,
          gwTreeMeasure_map_root_shift ν,
          (MeasureTheory.measurePreserving_prodAssoc ν μ_inf π_q).map_eq]
      have hpre_E3 : Φ ⁻¹' E3 = E1 := by
        ext ⟨ω₀, ωs⟩
        change (m : ℕ∞) ≤ (∑ i ∈ Finset.range (ω₀ []), gwTotalProgeny (ulamHarrisShift [i] ω₀)) +
            ∑ j : Fin q, gwTotalProgeny (ωs j) ↔
          ((m + 1 : ℕ) : ℕ∞) ≤ gwTotalProgeny ω₀ + ∑ j : Fin q, gwTotalProgeny (ωs j)
        rw [gwTotalProgeny_eq_one_add_sum_ulamHarrisShift ω₀, add_assoc,
          show ((m + 1 : ℕ) : ℕ∞) = 1 + (m : ℕ∞) by push_cast; ring,
          ENat.add_le_add_iff_left ENat.one_ne_top]
      rw [hstep1, ← hpre_E3, ← map_measureReal_apply hΦ_meas hE3_meas, hΦ_map,
        bgwForestTail_succ_succ, measureReal_def, Measure.prod_apply hE3_meas]
      have hsec : ∀ r : ℕ, (μ_inf.prod π_q) (Prod.mk r ⁻¹' E3) =
          ENNReal.ofReal (bgwForestTail ν m (q + r)) := fun r ↦ by
        rw [← ih (q + r), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
          ← joinForest_map_eq_pi ν q r, Measure.map_apply (measurable_joinForest q r)
            (measurableSet_sum_gwTotalProgeny Finset.univ m)]
        congr 1; ext ⟨sub, rest⟩
        simp only [mem_preimage, E3, mem_ofPred_eq, sum_joinForest_eq gwTotalProgeny q r sub rest]
      simp_rw [hsec]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bgwForestTail_add ν m q)
          (Filter.Eventually.of_forall fun r ↦ (bgwForestTail_mem_Icc ν m (q + r)).1),
        ENNReal.toReal_ofReal (integral_nonneg fun r ↦ (bgwForestTail_mem_Icc ν m (q + r)).1)]

/-- Exact identification `(gwTreeMeasure ν).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} =
bgwForestTail ν k 1`. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_eq_bgwForestTail (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (k : ℕ) :
    (gwTreeMeasure ν).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} = bgwForestTail ν k 1 := by
  rw [← pi_gwTreeMeasure_real_sum_ge_eq_bgwForestTail ν k 1]
  have hmp := (measurePreserving_piUnique (fun _ : Fin 1 ↦ gwTreeMeasure ν)).symm
  rw [← hmp.map_eq, map_measureReal_apply (MeasurableEquiv.piUnique _).symm.measurable
    (measurableSet_sum_gwTotalProgeny Finset.univ k)]
  congr 1; ext ω; simp

private lemma bgwForestTail_le_exp_mgf {ν : Measure ℕ} [IsProbabilityMeasure ν] {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : Integrable (fun r : ℕ ↦ Real.exp (θ * (r : ℝ))) ν) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ q : ℕ, bgwForestTail ν m q ≤
      Real.exp (θ * ((q : ℝ) - (m : ℝ))) * (∫ r : ℕ, Real.exp (θ * (r : ℝ)) ∂ν) ^ (m - 1) := by
  intro m hm; induction m with
  | zero => omega
  | succ m ih =>
    intro q; set M : ℝ := ∫ r : ℕ, Real.exp (θ * (r : ℝ)) ∂ν
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
      rcases q with _ | q
      · rw [bgwForestTail_succ_zero]; exact (Real.exp_pos _).le
      · rw [bgwForestTail_eq_one_of_le ν (by omega)]
        exact Real.one_le_exp (mul_nonneg hθ0 (by push_cast; linarith))
    | succ m' =>
      rcases q with _ | q₀
      · rw [bgwForestTail_succ_zero]; exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hM_nn _)
      · rw [bgwForestTail_succ_succ]
        have hpt : ∀ r : ℕ, bgwForestTail ν (m' + 1) (q₀ + r) ≤
            (Real.exp (θ * (((q₀ + 1 : ℕ) : ℝ) - ((m' + 2 : ℕ) : ℝ))) * M ^ m') *
              Real.exp (θ * (r : ℝ)) := fun r ↦
          (ih (Nat.succ_pos m') (q₀ + r)).trans_eq (by
            simp only [Nat.add_sub_cancel]; rw [mul_right_comm, ← Real.exp_add]
            congr 2; push_cast; ring)
        refine (integral_mono (integrable_bgwForestTail_add ν (m' + 1) q₀)
          (hθ.const_mul _) hpt).trans_eq ?_
        rw [integral_const_mul]; simp only [Nat.add_sub_cancel]; ring

/-- Pointwise Kemperman–Dwass exponential tilt upper bound on BGW total progeny. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_le_exp_cgf {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : Integrable (fun r : ℕ ↦ Real.exp (θ * (r : ℝ))) ν) :
    (gwTreeMeasure ν).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
      Real.exp (-((k - 1 : ℕ) : ℝ) * (θ - cgf (fun r : ℕ ↦ (r : ℝ)) ν θ)) := by
  rw [gwTreeMeasure_real_le_gwTotalProgeny_eq_bgwForestTail]
  refine (bgwForestTail_le_exp_mgf hθ0 hθ hk 1).trans_eq ?_
  have hmgf_pos : 0 < ∫ r : ℕ, Real.exp (θ * (r : ℝ)) ∂ν :=
    zero_lt_one.trans_le ((by simp : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂ν).trans_le
      (integral_mono (integrable_const 1) hθ fun r ↦
        Real.one_le_exp (mul_nonneg hθ0 (Nat.cast_nonneg r))))
  rw [show ∫ r : ℕ, Real.exp (θ * (r : ℝ)) ∂ν = Real.exp (cgf (fun r : ℕ ↦ (r : ℝ)) ν θ) by
    rw [cgf, mgf, Real.exp_log hmgf_pos], ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
  rw [Nat.cast_one, show (1 : ℝ) - (k : ℝ) = -((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk]; ring]
  ring

/-- Real-valued BGW total-progeny tail bound for `ENNReal.ofReal r ≤ gwCramerRate ν`. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_le_exp_of_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : ENNReal.ofReal r ≤ gwCramerRate ν) :
    (gwTreeMeasure ν).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
      Real.exp (-((k - 1 : ℕ) : ℝ) * r) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  rcases le_or_gt r 0 with hr0 | hr_pos
  · exact (measureReal_le_one_of_prob _ _).trans
      (Real.one_le_exp (by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]))
  let E := {ω : List ℕ → ℕ | (k : ℕ∞) ≤ gwTotalProgeny ω}
  rcases (measureReal_nonneg : 0 ≤ (gwTreeMeasure ν).real E).eq_or_lt with hP0 | hP_pos
  · change (gwTreeMeasure ν).real E ≤ _; rw [← hP0]; exact (Real.exp_pos _).le
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsup : gwCramerRate ν ≤
      ENNReal.ofReal (-Real.log ((gwTreeMeasure ν).real E) / ((k - 1 : ℕ) : ℝ)) := by
    rw [gwCramerRate_def, cramerRatePos_def]; refine sSup_le ?_
    rintro _ ⟨θ, ⟨hθ_int, hθ0⟩, rfl⟩; refine ENNReal.ofReal_le_ofReal ?_
    have hb := (Real.log_le_log hP_pos
      (gwTreeMeasure_real_le_gwTotalProgeny_le_exp_cgf hk hθ0 hθ_int)).trans_eq (Real.log_exp _)
    rw [le_div_iff₀ hk1_pos]; simp only [mul_one]; linarith
  have hr_le : r ≤ -Real.log ((gwTreeMeasure ν).real E) / ((k - 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hP_pos.le (measureReal_le_one_of_prob _ _)))
        hk1_pos.le)).mp (hr.trans hsup)
  rw [le_div_iff₀ hk1_pos] at hr_le
  exact (Real.exp_log hP_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))

/-- Extended-real BGW total-progeny tail bound for every `k ≥ 1`. -/
theorem gwTreeMeasure_le_gwTotalProgeny_le_exp (ν : Measure ℕ) [IsProbabilityMeasure ν] {k : ℕ}
    (hk : 1 ≤ k) :
    gwTreeMeasure ν {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
      EReal.exp (-(((k - 1 : ℕ) : EReal) * (gwCramerRate ν : EReal))) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using prob_le_one
  let E := {ω : List ℕ → ℕ | (k : ℕ∞) ≤ gwTotalProgeny ω}
  by_cases htop : gwCramerRate ν = ⊤
  · by_cases hP0 : gwTreeMeasure ν E = 0
    · change gwTreeMeasure ν E ≤ _; rw [hP0]; exact bot_le
    have hP_pos : 0 < (gwTreeMeasure ν).real E := ENNReal.toReal_pos hP0 (measure_ne_top _ _)
    have h1 := gwTreeMeasure_real_le_gwTotalProgeny_le_exp_of_le hk
      (htop ▸ le_top : ENNReal.ofReal (1 - Real.log ((gwTreeMeasure ν).real E)) ≤ gwCramerRate ν)
    have hlog_np := Real.log_nonpos hP_pos.le (measureReal_le_one_of_prob _ _)
    have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlt : Real.exp (-((k - 1 : ℕ) : ℝ) * (1 - Real.log ((gwTreeMeasure ν).real E))) <
        (gwTreeMeasure ν).real E :=
      (Real.exp_lt_exp.mpr (by nlinarith)).trans_eq (Real.exp_log hP_pos)
    exact absurd (h1.trans_lt hlt) (lt_irrefl _)
  · have hreal := gwTreeMeasure_real_le_gwTotalProgeny_le_exp_of_le hk
      (le_of_eq (ENNReal.ofReal_toReal htop))
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gwTreeMeasure ν) E), ← ENNReal.ofReal_toReal htop,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.coe_natCast.symm,
      ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe, ← neg_mul]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Real-valued `.toReal` BGW total-progeny tail bound when `gwCramerRate ν ≠ ⊤`. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_le_exp_of_ne_top {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hfin : gwCramerRate ν ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (gwTreeMeasure ν).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
      Real.exp (-((k - 1 : ℕ) : ℝ) * (gwCramerRate ν).toReal) :=
  gwTreeMeasure_real_le_gwTotalProgeny_le_exp_of_le hk (le_of_eq (ENNReal.ofReal_toReal hfin))

/-- Subcritical BGW total-progeny exponential tail bound with strictly positive Cramér rate
under an exponential moment above `1`. -/
theorem gwTreeMeasure_le_gwTotalProgeny_subcritical (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hsub : offspringMean ν < 1) (hexp : ∃ s > (1 : ℝ), Integrable (fun k : ℕ ↦ s ^ k) ν)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < gwCramerRate ν ∧
      gwTreeMeasure ν {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
        EReal.exp (-(((k - 1 : ℕ) : EReal) * (gwCramerRate ν : EReal))) :=
  ⟨gwCramerRate_pos_of_exists_gt_one_integrable_pow hexp hsub,
    gwTreeMeasure_le_gwTotalProgeny_le_exp ν hk⟩

private lemma gwCramerRate_binomial_one_half :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    gwCramerRate Bin(1, half) = ENNReal.ofReal (Real.log 2) := by
  intro half
  have hber : Bin(ℝ, 1, half) = bernoulliMeasure (1 : ℝ) 0 half := by
    rw [binomial_one_eq_bernoulliMeasure,
      map_bernoulliMeasure' (1 : ℕ) 0 (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))) half]
    simp
  have hmap_id : IdentDistrib (fun k : ℕ ↦ (k : ℝ)) id Bin(1, half)
      (bernoulliMeasure (1 : ℝ) 0 half) :=
    ⟨Measurable.of_discrete.aemeasurable, measurable_id.aemeasurable,
      by rw [Measure.map_id]; exact hber⟩
  have hmean : (∫ x, x ∂bernoulliMeasure (1 : ℝ) 0 half) ≤ 1 := by
    have hm := integral_of_hasLaw_binomial (⟨measurable_id.aemeasurable,
      by rw [Measure.map_id, hber]⟩ : HasLaw (id : ℝ → ℝ) Bin(ℝ, 1, half)
        (bernoulliMeasure (1 : ℝ) 0 half))
    simp only [id_eq, half, Nat.cast_one, mul_one] at hm ⊢; linarith
  have hc := cramerRate_eq_cramerRatePos_of_ge (integrable_bernoulliMeasure _ _ _ _) hmean
  change cramerRate id (bernoulliMeasure (1 : ℝ) 0 half) 1 =
    cramerRatePos id (bernoulliMeasure (1 : ℝ) 0 half) 1 at hc
  rw [gwCramerRate_def, hmap_id.cramerRatePos_eq, ← hc,
    cramerRate_id_bernoulliMeasure_one (by norm_num [half] : (0 : ℝ) < (half : ℝ)),
    show ENNReal.log (ENNReal.ofReal (half : ℝ)) = ((-Real.log 2 : ℝ) : EReal) by
      rw [ENNReal.log_ofReal_of_pos (by norm_num [half])]; congr 1; simp [half],
    ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]

/-- Exact total-progeny tail `(1 / 2) ^ (k - 1)` on `Bin(1, 1/2)` for every `k ≥ 1`. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_binomial_one_half {k : ℕ} (hk : 1 ≤ k) :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (gwTreeMeasure Bin(1, half)).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} =
      (1 / 2 : ℝ) ^ (k - 1) := by
  intro half
  have htail : ∀ m : ℕ, bgwForestTail Bin(1, half) (m + 1) 1 = (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [bgwForestTail_succ_succ, integral_binomial,
        show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
      simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, tsub_zero, pow_one, one_mul,
        smul_eq_mul, Finset.sum_singleton, Nat.choose_self, tsub_self, zero_add]
      rw [ih, show (half : ℝ) = 1 / 2 from rfl]; norm_num; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gwTreeMeasure_real_le_gwTotalProgeny_eq_bgwForestTail, Nat.add_sub_cancel]
  exact htail m

/-- Subcritical BGW counterexample (`Bin(1, 1/2)`) showing that the unshifted bound
`exp (-k * h_ν)` is strictly exceeded for every `k ≥ 1`. -/
theorem exists_subcritical_bgw_counterexample_literal_size_lem :
    ∃ (ν : Measure ℕ) (_ : IsProbabilityMeasure ν),
      offspringMean ν < 1 ∧ (∃ s > (1 : ℝ), Integrable (fun m : ℕ ↦ s ^ m) ν) ∧
        gwCramerRate ν ≠ ⊤ ∧ ∀ k : ℕ, 1 ≤ k →
          Real.exp (-(k : ℝ) * (gwCramerRate ν).toReal) <
            (gwTreeMeasure ν).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨Bin(1, half), inferInstance, ?_, ⟨2, one_lt_two, integrable_binomial _⟩, ?_, ?_⟩
  · have hm := integral_of_hasLaw_binomial (hasLaw_cast_binomial (HasLaw.id (μ := Bin(1, half))))
    rw [offspringMean_def, show (∫ k : ℕ, (k : ℝ) ∂Bin(1, half)) = _ from hm]; norm_num [half]
  · rw [gwCramerRate_binomial_one_half]; exact ENNReal.ofReal_ne_top
  · intro k hk
    rw [gwTreeMeasure_real_le_gwTotalProgeny_binomial_one_half hk, gwCramerRate_binomial_one_half,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two), neg_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log zero_lt_two, ← inv_pow, one_div]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

end BGWProgenyAndErratum

/-! ### 4. Subcritical Binomial Rate Function and Progeny Corollaries -/

section SubcriticalBinomialProgeny

/-- Subcritical Poisson-limit rate function
`binSubcritRate ε = sSup ((fun θ ↦ θ + 1 - ε - (1 - ε) * exp θ) '' Ioi 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def binSubcritRate (ε : ℝ) : ℝ :=
  sSup ((fun θ : ℝ ↦ θ + 1 - ε - (1 - ε) * Real.exp θ) '' Ioi 0)

theorem binSubcritRate_def (ε : ℝ) :
    binSubcritRate ε = sSup ((fun θ : ℝ ↦ θ + 1 - ε - (1 - ε) * Real.exp θ) '' Ioi 0) := by rfl

private lemma binSubcritRate_term_le {ε : ℝ} (hε1 : ε < 1) (θ : ℝ) :
    θ + 1 - ε - (1 - ε) * Real.exp θ ≤ -ε - Real.log (1 - ε) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1; let θ₀ : ℝ := -Real.log (1 - ε)
  have hprod : (1 - ε) * Real.exp θ = Real.exp (θ - θ₀) := by
    rw [Real.exp_sub, show Real.exp θ₀ = (1 - ε)⁻¹ by
      dsimp [θ₀]; rw [Real.exp_neg, Real.exp_log h1ε_pos], div_inv_eq_mul, mul_comm]
  have hle := Real.add_one_le_exp (θ - θ₀); dsimp only [θ₀] at hprod hle; linarith

/-- Closed-form evaluation `binSubcritRate ε = -ε - log (1 - ε)` for `ε ∈ (0, 1)`. -/
theorem binSubcritRate_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    binSubcritRate ε = -ε - Real.log (1 - ε) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1; let θ₀ : ℝ := -Real.log (1 - ε)
  have hθ₀_pos : 0 < θ₀ := neg_pos.mpr (Real.log_neg h1ε_pos (by linarith))
  have hexp_θ₀ : (1 - ε) * Real.exp θ₀ = 1 := by
    dsimp only [θ₀]; rw [Real.exp_neg, Real.exp_log h1ε_pos, mul_inv_cancel₀ h1ε_pos.ne']
  rw [binSubcritRate_def]
  exact le_antisymm
    (csSup_le ⟨_, ⟨θ₀, hθ₀_pos, rfl⟩⟩ fun _ ⟨θ, _, h⟩ ↦ h ▸ binSubcritRate_term_le hε1 θ)
    (le_csSup ⟨-ε - Real.log (1 - ε), fun _ ⟨θ, _, h⟩ ↦ h ▸ binSubcritRate_term_le hε1 θ⟩
      ⟨θ₀, hθ₀_pos, by dsimp only [θ₀]; linarith [hexp_θ₀]⟩)

/-- Strict positivity `0 < binSubcritRate ε` for `ε ∈ (0, 1)`. -/
theorem binSubcritRate_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < binSubcritRate ε := by
  rw [binSubcritRate_eq hε0 hε1]; have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hlt := Real.add_one_lt_exp (Real.log_neg h1ε_pos (by linarith)).ne
  rw [Real.exp_log h1ε_pos] at hlt; linarith

/-- Uniform non-asymptotic Cramér rate lower bound for subcritical binomial laws. -/
theorem ofReal_binSubcritRate_le_gwCramerRate_binomial {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} {p : unitInterval} (hpn : (p : ℝ) * (n : ℝ) ≤ 1 - ε) :
    ENNReal.ofReal (binSubcritRate ε) ≤ gwCramerRate Bin(n, p) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1; let θ₀ : ℝ := -Real.log (1 - ε)
  have hθ₀_nn : 0 ≤ θ₀ := (neg_pos.mpr (Real.log_neg h1ε_pos (by linarith))).le
  have hexp_ge : 1 ≤ Real.exp θ₀ := Real.one_le_exp hθ₀_nn
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p; rw [binSubcritRate_eq hε0 hε1]
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (ofReal_sub_cgf_le_gwCramerRate hθ₀_nn (integrable_binomial _))
  rw [show cgf (fun k : ℕ ↦ (k : ℝ)) Bin(n, p) θ₀ =
      (n : ℝ) * Real.log (1 - (p : ℝ) + (p : ℝ) * Real.exp θ₀) by
    rw [cgf, ← mgf_id_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable,
      TauCeti.Probability.mgf_id_map_cast_binomial, Real.log_pow]]
  have hbase_pos : 0 < 1 - (p : ℝ) + (p : ℝ) * Real.exp θ₀ := by
    rw [show 1 - (p : ℝ) + (p : ℝ) * Real.exp θ₀ = 1 + (p : ℝ) * (Real.exp θ₀ - 1) by ring]
    nlinarith
  have hn_log : (n : ℝ) * Real.log (1 - (p : ℝ) + (p : ℝ) * Real.exp θ₀) ≤
      (1 - ε) * (Real.exp θ₀ - 1) :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hbase_pos])
      (Nat.cast_nonneg n)).trans ((by ring : (n : ℝ) * ((p : ℝ) * (Real.exp θ₀ - 1)) =
        ((p : ℝ) * (n : ℝ)) * (Real.exp θ₀ - 1)).trans_le
          (mul_le_mul_of_nonneg_right hpn (sub_nonneg.mpr hexp_ge)))
  have hexp_θ₀ : (1 - ε) * Real.exp θ₀ = 1 := by
    dsimp only [θ₀]; rw [Real.exp_neg, Real.exp_log h1ε_pos, mul_inv_cancel₀ h1ε_pos.ne']
  dsimp only [θ₀] at hn_log hexp_θ₀ ⊢; linarith

/-- Asymptotic convergence of the subcritical binomial BGW Cramér rate to `binSubcritRate ε`. -/
theorem tendsto_gwCramerRate_binomial_subcritical {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ gwCramerRate Bin(n, Set.projIcc 0 1 zero_le_one ((1 - ε) / (n : ℝ))))
      atTop (𝓝 (ENNReal.ofReal (binSubcritRate ε))) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  let p_of : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one ((1 - ε) / (n : ℝ))
  have hp_val : ∀ n : ℕ, 1 ≤ n → (p_of n : ℝ) = (1 - ε) / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨div_nonneg h1ε_pos.le hn_pos.le,
      (div_le_one hn_pos).mpr (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])⟩)
  have hupper_n : ∀ᶠ n : ℕ in atTop, gwCramerRate Bin(n, p_of n) ≤
      ENNReal.ofReal (binSubcritRate ε + ε / ((n : ℝ) - 1)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set m : ℝ := (n : ℝ) - 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hme_pos : 0 < m + ε := by positivity
    have hp_eq := hp_val n (by omega); rw [gwCramerRate_eq_sSup_Ioi]; refine sSup_le ?_
    rintro _ ⟨θ, ⟨_, _⟩, rfl⟩; refine ENNReal.ofReal_le_ofReal ?_
    rw [show ∫ k : ℕ, Real.exp (θ * (k : ℝ)) ∂Bin(n, p_of n) =
        (1 - (p_of n : ℝ) + (p_of n : ℝ) * Real.exp θ) ^ n by
      change mgf (Nat.cast : ℕ → ℝ) Bin(n, p_of n) θ = _
      rw [← mgf_id_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable,
        TauCeti.Probability.mgf_id_map_cast_binomial], Real.log_pow]
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (mul_pos h1ε_pos (Real.exp_pos θ))
      (div_pos hme_pos hm_pos) (by positivity : 0 ≤ 1 / (n : ℝ)) (by positivity : 0 ≤ m / (n : ℝ))
      (by dsimp [m]; field_simp [hn_pos.ne']; ring)
    simp only [smul_eq_mul, Real.log_mul h1ε_pos.ne' (Real.exp_pos θ).ne', Real.log_exp] at hconc
    rw [show 1 / (n : ℝ) * ((1 - ε) * Real.exp θ) + m / (n : ℝ) * ((m + ε) / m) =
        1 - (p_of n : ℝ) + (p_of n : ℝ) * Real.exp θ by
      rw [hp_eq]; have hm_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      dsimp [m]; field_simp [hn_pos.ne', hm_ne]; ring] at hconc
    have hn_hlog := mul_le_mul_of_nonneg_left hconc hn_pos.le
    have hmul_eq : (n : ℝ) * (1 / (n : ℝ) * (Real.log (1 - ε) + θ) +
        m / (n : ℝ) * Real.log ((m + ε) / m)) =
          Real.log (1 - ε) + θ + m * Real.log ((m + ε) / m) := by field_simp [hn_pos.ne']
    rw [hmul_eq] at hn_hlog
    have hinv := Real.log_le_sub_one_of_pos (div_pos hm_pos hme_pos)
    rw [← inv_div, Real.log_inv, inv_div] at hinv
    have hm_kl := mul_le_mul_of_nonneg_left (show ε / (m + ε) ≤ Real.log ((m + ε) / m) by
      linarith [show 1 - m / (m + ε) = ε / (m + ε) by field_simp [hme_pos.ne']; ring]) hm_pos.le
    have herr : ε - m * (ε / (m + ε)) ≤ ε / m := by
      rw [show ε - m * (ε / (m + ε)) = ε ^ 2 / (m + ε) by field_simp [hme_pos.ne']; ring,
        div_le_div_iff₀ hme_pos hm_pos]
      nlinarith [show ε ^ 2 ≤ ε by nlinarith]
    rw [binSubcritRate_eq hε0 hε1]; linarith
  have hlower_n : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (binSubcritRate ε) ≤
      gwCramerRate Bin(n, p_of n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ofReal_binSubcritRate_le_gwCramerRate_binomial hε0 hε1
      (by rw [hp_val n hn, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'])
  have htend_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (binSubcritRate ε + ε / ((n : ℝ) - 1)))
      atTop (𝓝 (ENNReal.ofReal (binSubcritRate ε))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa only [add_zero, ← sub_eq_add_neg] using tendsto_const_nhds (x := binSubcritRate ε).add
      (tendsto_const_nhds (x := ε).div_atTop
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs hlower_n hupper_n

/-- Non-asymptotic subcritical binomial BGW progeny tail bound for `k ≥ 1`. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} {p : unitInterval} (hpn : (p : ℝ) * (n : ℝ) ≤ 1 - ε) {k : ℕ} (hk : 1 ≤ k) :
    (gwTreeMeasure Bin(n, p)).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
      Real.exp (-((k - 1 : ℕ) : ℝ) * binSubcritRate ε) :=
  gwTreeMeasure_real_le_gwTotalProgeny_le_exp_of_le hk
    (ofReal_binSubcritRate_le_gwCramerRate_binomial hε0 hε1 hpn)

/-- Asymptotic `(1 + o(1)) k φ(ε)` total-progeny tail bound for subcritical binomial BGW trees
with offspring distribution `Bin(n, (1 - ε) / n)`. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_binomial_asymptotic {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
      (gwTreeMeasure Bin(n, Set.projIcc 0 1 zero_le_one ((1 - ε) / (n : ℝ)))).real
        {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
          Real.exp (-(1 + r k) * (k : ℝ) * binSubcritRate ε) := by
  refine ⟨fun k ↦ -(1 : ℝ) / (k : ℝ),
    tendsto_const_nhds (x := -(1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop, fun n k hn hk ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp_eq : (Set.projIcc 0 1 zero_le_one ((1 - ε) / (n : ℝ)) : ℝ) = (1 - ε) / (n : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨div_nonneg (sub_pos.mpr hε1).le hn_pos.le,
        (div_le_one hn_pos).mpr (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])⟩)
  refine (gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp hε0 hε1
    (by rw [hp_eq, div_mul_cancel₀ _ hn_pos.ne']) hk).trans_eq ?_
  congr 1; rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [hk_pos.ne']; ring

/-- Uniform half-rate subcritical binomial BGW progeny tail bound for `k ≥ 2`. -/
theorem gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp_div_two {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {n : ℕ} {p : unitInterval} (hpn : (p : ℝ) * (n : ℝ) ≤ 1 - ε) {k : ℕ}
    (hk : 2 ≤ k) :
    (gwTreeMeasure Bin(n, p)).real {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤
      Real.exp (-(k : ℝ) * binSubcritRate ε / 2) := by
  refine (gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp hε0 hε1 hpn (by omega)).trans
    (Real.exp_le_exp.mpr ?_)
  have hk_cast : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdiv : -(k : ℝ) * binSubcritRate ε / 2 = -((k : ℝ) / 2 * binSubcritRate ε) := by ring
  rw [hdiv, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hk_cast (binSubcritRate_pos hε0 hε1).le

/-- Existential threshold form of the subcritical binomial BGW progeny tail bound (`k₀ = 2`). -/
theorem exists_nat_gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp_div_two {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k₀ : ℕ, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃k : ℕ⦄, k₀ ≤ k →
      (gwTreeMeasure Bin(n, Set.projIcc 0 1 zero_le_one ((1 - ε) / (n : ℝ)))).real
        {ω | (k : ℕ∞) ≤ gwTotalProgeny ω} ≤ Real.exp (-(k : ℝ) * binSubcritRate ε / 2) := by
  refine ⟨2, fun n hn k hk ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_eq : (Set.projIcc 0 1 zero_le_one ((1 - ε) / (n : ℝ)) : ℝ) = (1 - ε) / (n : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨div_nonneg (sub_pos.mpr hε1).le hn_pos.le,
        (div_le_one hn_pos).mpr (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])⟩)
  exact gwTreeMeasure_real_le_gwTotalProgeny_binomial_le_exp_div_two hε0 hε1
    (by rw [hp_eq, div_mul_cancel₀ _ hn_pos.ne']) hk

end SubcriticalBinomialProgeny

end Papers.arxiv_2103_07325

end
