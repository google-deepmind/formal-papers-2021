module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiebke Bartolomaeus, Youness Boutaib,
   Sandra Nestler, Holger Rauhut, "Path classification by stochastic linear recurrent neural
   networks", arXiv:2108.03090 (v2), https://arxiv.org/abs/2108.03090, DOI:
   https://doi.org/10.1186/s13662-022-03686-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.MeanInequalities

/-!
# Rademacher Generalization Inequality and Analytic Contraction Helpers

High-probability empirical Rademacher complexity generalization bound for `[0, 1]`-valued
pointwise-separable function classes, together with the global Lipschitz bound for the standard
Gaussian cumulative distribution function and Rademacher / interval-integral $L^2$ inequalities.

## Main declarations

- `Papers.arxiv_2108_03090.rademacher_generalization_bound`: high-probability uniform
  generalization bound in terms of empirical Rademacher complexity.
- `Papers.arxiv_2108_03090.lipschitzWith_standardGaussianCDF`: global $(2\pi)^{-1/2}$-Lipschitz
  bound for `ProbabilityTheory.cdf (gaussianReal 0 1)`.
- `Papers.arxiv_2108_03090.expect_abs_sum_rademacher_le_sqrt`: $L^1$–$L^2$ Khintchine bound for
  Rademacher sign sums.
- `Papers.arxiv_2108_03090.expect_rademacher_sqrt_integral_norm_sq_le`: Rademacher–Jensen
  $L^2([0, T])$ norm bound for continuous `EuclideanSpace ℝ (Fin r)`-valued paths.
- `Papers.arxiv_2108_03090.abs_intervalIntegral_mul_le_sqrt_mul_sqrt`: interval-integral
  Cauchy–Schwarz inequality for continuous real functions.

## Source correspondence

Formalizes results from `arXiv:2108.03090v2` (`Section 3.2` and `Section 3.3`):
- `Theorem 3.7`: `Papers.arxiv_2108_03090.rademacher_generalization_bound`.
- `Theorem 3.8` (analytic & Rademacher contraction helpers):
  `Papers.arxiv_2108_03090.lipschitzWith_standardGaussianCDF`,
  `Papers.arxiv_2108_03090.expect_abs_sum_rademacher_le_sqrt`,
  `Papers.arxiv_2108_03090.expect_rademacher_sqrt_integral_norm_sq_le`,
  `Papers.arxiv_2108_03090.abs_intervalIntegral_mul_le_sqrt_mul_sqrt`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2108_03090

/-! ### Rademacher Orthogonality and Moment Helpers -/

private lemma univ_fin_units_eq {m : ℕ} (d₁ d₂ : DecidableEq (Fin m)) :
    @Finset.univ (Fin m → ℤˣ) (@Pi.instFintype (Fin m) (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (Fin m → ℤˣ) (@Pi.instFintype (Fin m) (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext
  simp

private lemma expect_sq_le_expect_sq_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (𝔼 i, f i) ^ 2 ≤ 𝔼 i, f i ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (by norm_num : (1 : ℝ) ≤ 2) (fun i _ ↦ hf i)
  simp only [Finset.card_univ, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two] at hpow
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
  nlinarith

private lemma expect_rademacher_mul_self_eq {m : ℕ} (i j : Fin m) :
    (𝔼 ε : Fin m → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hone : ∀ ε : Fin m → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [hone]
    exact Finset.expect_const Finset.univ_nonempty (1 : ℝ)
  · simp only [hij, ↓reduceIte]
    let flip : (Fin m → ℤˣ) ≃ (Fin m → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε i (-ε i)
        invFun := fun ε ↦ Function.update ε i (-ε i)
        left_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    have hneg : (𝔼 ε : Fin m → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        -𝔼 ε : Fin m → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv flip _ _ fun ε ↦ ?_
      simp [flip, Function.update_of_ne (Ne.symm hij)]
    linarith

private lemma expect_abs_sum_mul_rademacher_le {m : ℕ} (v : Fin m → ℝ) :
    (𝔼 ε : Fin m → ℤˣ, |∑ i : Fin m, ((ε i : ℤ) : ℝ) * v i|) ≤
      Real.sqrt (∑ i : Fin m, v i ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc (𝔼 ε : Fin m → ℤˣ, |∑ i : Fin m, ((ε i : ℤ) : ℝ) * v i|) ^ 2
      ≤ 𝔼 ε : Fin m → ℤˣ, |∑ i : Fin m, ((ε i : ℤ) : ℝ) * v i| ^ 2 :=
        expect_sq_le_expect_sq_of_nonneg fun _ ↦ abs_nonneg _
    _ = 𝔼 ε : Fin m → ℤˣ, (∑ i : Fin m, ((ε i : ℤ) : ℝ) * v i) ^ 2 :=
        Finset.expect_congr rfl fun _ _ ↦ sq_abs _
    _ = 𝔼 ε : Fin m → ℤˣ, ∑ i : Fin m, ∑ j : Fin m,
          (v i * v j) * (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
        refine Finset.expect_congr rfl fun ε _ ↦ ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ i : Fin m, ∑ j : Fin m,
          (v i * v j) * (𝔼 ε : Fin m → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_expect]
    _ = ∑ i : Fin m, v i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [expect_rademacher_mul_self_eq, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ]
        simp [sq]

/-- Khintchine $L^1$–$L^2$ bound for Rademacher sums: for every `m : ℕ`, the expected absolute
value of a sum of `m` independent Rademacher signs is at most `√m`. -/
theorem expect_abs_sum_rademacher_le_sqrt (m : ℕ) :
    (𝔼 ε : Fin m → ℤˣ, |∑ i : Fin m, ((ε i : ℤ) : ℝ)|) ≤ Real.sqrt m := by
  simpa using expect_abs_sum_mul_rademacher_le (fun _ : Fin m ↦ (1 : ℝ))

/-! ### Bounded Differences and Centering Helpers for Rademacher Generalization -/

private lemma abs_sub_le_one_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : |x - y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma abs_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) : |x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma hasBoundedDifferences_empiricalSupDiscrepancy {𝒵 : Type*} [MeasurableSpace 𝒵]
    (D : Measure 𝒵) [IsProbabilityMeasure D] {𝒢₀ : Set (𝒵 → ℝ)}
    (hmeas : ∀ g ∈ 𝒢₀, Measurable g) (hbdd : ∀ g ∈ 𝒢₀, ∀ z, g z ∈ Set.Icc 0 1) (m : ℕ) :
    HasBoundedDifferences (empiricalSupDiscrepancy D 𝒢₀ : (Fin m → 𝒵) → ℝ)
      (fun _ : Fin m ↦ (m : ℝ)⁻¹) := by
  rw [hasBoundedDifferences_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact fun i ↦ Fin.elim0 i
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    intro i Z Z' hZZ'
    have hint : ∀ g ∈ 𝒢₀, Integrable g D := fun g hg ↦
      Integrable.of_bound (hmeas g hg).aestronglyMeasurable 1
        (ae_of_all D fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_Icc (hbdd g hg z)))
    have hosc : ∀ g ∈ 𝒢₀, ∀ a b : 𝒵, |g a - g b| ≤ 1 := fun g hg a b ↦
      abs_sub_le_one_of_mem_Icc (hbdd g hg a) (hbdd g hg b)
    have hstep := abs_empiricalSupDiscrepancy_sub_le_of_osc D hint zero_le_one hosc hZZ'
    simpa [Fintype.card_fin] using hstep

private lemma abs_sSup_image_sub_le_of_nonempty {ι : Type*} {S : Set ι} (hS : S.Nonempty)
    {u v : ι → ℝ} {c : ℝ} (hu : BddAbove (u '' S)) (hv : BddAbove (v '' S))
    (hdiff : ∀ f ∈ S, |u f - v f| ≤ c) :
    |sSup (u '' S) - sSup (v '' S)| ≤ c := by
  refine abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (csSup_le (hS.image u) ?_),
     sub_le_iff_le_add.mpr (csSup_le (hS.image v) ?_)⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).1] : u f ≤ c + v f).trans
      (add_le_add_right (le_csSup hv ⟨f, hf, rfl⟩) c)
  · rintro _ ⟨f, hf, rfl⟩
    exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).2] : v f ≤ c + u f).trans
      (add_le_add_right (le_csSup hu ⟨f, hf, rfl⟩) c)

private lemma abs_avg_rademacher_sum_le {𝒵 : Type*} {m : ℕ} (hm : 0 < m)
    (ε : Fin m → ℤˣ) {g : 𝒵 → ℝ} (hg : ∀ z, |g z| ≤ 1) (Z : Fin m → 𝒵) :
    |(m : ℝ)⁻¹ * ∑ l : Fin m, ((ε l : ℤ) : ℝ) * g (Z l)| ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
  calc (m : ℝ)⁻¹ * |∑ l : Fin m, ((ε l : ℤ) : ℝ) * g (Z l)|
      ≤ (m : ℝ)⁻¹ * ∑ l : Fin m, |((ε l : ℤ) : ℝ) * g (Z l)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _l : Fin m, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_)
          (inv_nonneg.mpr hm_pos.le)
        rcases Int.units_eq_one_or (ε l) with h | h <;> simp [h, hg (Z l)]
    _ = 1 := by simp [hm_pos.ne']

private lemma hasBoundedDifferences_empiricalRademacherComplexity {𝒵 : Type*}
    {𝒢₀ : Set (𝒵 → ℝ)} (hbdd : ∀ g ∈ 𝒢₀, ∀ z, g z ∈ Set.Icc 0 1) (m : ℕ) :
    HasBoundedDifferences (empiricalRademacherComplexity 𝒢₀ : (Fin m → 𝒵) → ℝ)
      (fun _ : Fin m ↦ (m : ℝ)⁻¹) := by
  rw [hasBoundedDifferences_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact fun i ↦ Fin.elim0 i
  · intro i Z Z' hZZ'
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rcases 𝒢₀.eq_empty_or_nonempty with rfl | hne
    · simp [inv_nonneg.mpr hm_pos.le]
    · simp_rw [empiricalRademacherComplexity_def, Fintype.card_fin,
        univ_fin_units_eq (Classical.decEq (Fin m)) (instDecidableEqFin m)]
      have hpt : ∀ ε : Fin m → ℤˣ,
          |sSup ((fun g ↦ (m : ℝ)⁻¹ * ∑ l : Fin m, ((ε l : ℤ) : ℝ) * g (Z l)) '' 𝒢₀) -
           sSup ((fun g ↦ (m : ℝ)⁻¹ * ∑ l : Fin m, ((ε l : ℤ) : ℝ) * g (Z' l)) '' 𝒢₀)| ≤
            (m : ℝ)⁻¹ := fun ε ↦ by
        refine abs_sSup_image_sub_le_of_nonempty hne
          ⟨1, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans
            (abs_avg_rademacher_sum_le hm ε (fun z ↦ abs_le_one_of_mem_Icc (hbdd g hg z)) Z)⟩
          ⟨1, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans
            (abs_avg_rademacher_sum_le hm ε (fun z ↦ abs_le_one_of_mem_Icc (hbdd g hg z)) Z')⟩
          fun g hg ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single i (fun l _ hli ↦ by rw [hZZ' l hli, sub_self])
            (by simp),
          abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
        have hunit : |((ε i : ℤ) : ℝ) * g (Z i) - ((ε i : ℤ) : ℝ) * g (Z' i)| =
            |g (Z i) - g (Z' i)| := by
          rw [← mul_sub, abs_mul]
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
        rw [hunit]
        exact (mul_le_mul_of_nonneg_left
          (abs_sub_le_one_of_mem_Icc (hbdd g hg (Z i)) (hbdd g hg (Z' i)))
          (inv_nonneg.mpr hm_pos.le)).trans_eq (mul_one _)
      have hcard : (0 : ℝ) < Fintype.card (Fin m → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
      calc |𝔼 ε : Fin m → ℤˣ,
              sSup ((fun g ↦ (m : ℝ)⁻¹ * ∑ l, ((ε l : ℤ) : ℝ) * g (Z l)) '' 𝒢₀) -
            𝔼 ε : Fin m → ℤˣ,
              sSup ((fun g ↦ (m : ℝ)⁻¹ * ∑ l, ((ε l : ℤ) : ℝ) * g (Z' l)) '' 𝒢₀)|
          = |(∑ ε : Fin m → ℤˣ,
              (sSup ((fun g ↦ (m : ℝ)⁻¹ * ∑ l, ((ε l : ℤ) : ℝ) * g (Z l)) '' 𝒢₀) -
               sSup ((fun g ↦ (m : ℝ)⁻¹ * ∑ l, ((ε l : ℤ) : ℝ) * g (Z' l)) '' 𝒢₀))) /
              (Fintype.card (Fin m → ℤˣ) : ℝ)| := by
            rw [← Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card]
        _ ≤ (∑ _ε : Fin m → ℤˣ, (m : ℝ)⁻¹) / (Fintype.card (Fin m → ℤˣ) : ℝ) := by
            rw [abs_div, abs_of_pos hcard]
            exact div_le_div_of_nonneg_right
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ε _ ↦ hpt ε))
              hcard.le
        _ = (m : ℝ)⁻¹ := by
            rw [← Fintype.expect_eq_sum_div_card, Finset.expect_const Finset.univ_nonempty]

private lemma absEmpiricalRademacherComplexity_le_two_mul_add {𝒵 : Type*}
    {𝒢₀ : Set (𝒵 → ℝ)} {g₀ : 𝒵 → ℝ} (hg₀ : g₀ ∈ 𝒢₀)
    (hbdd : ∀ g ∈ 𝒢₀, ∀ z, g z ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m) (Z : Fin m → 𝒵) :
    absEmpiricalRademacherComplexity 𝒢₀ Z ≤
      2 * empiricalRademacherComplexity 𝒢₀ Z + (Real.sqrt m)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let rad : (Fin m → ℤˣ) → (𝒵 → ℝ) → ℝ := fun ε g ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * g (Z i)
  have hrad_sub : ∀ ε g, rad ε (fun z ↦ g z - g₀ z) = rad ε g - rad ε g₀ := fun ε g ↦ by
    simp only [rad, mul_sub, Finset.sum_sub_distrib]
  have hrad_neg : ∀ ε g, rad (-ε) g = -rad ε g := fun ε g ↦ by
    simp [rad, Finset.sum_neg_distrib, mul_neg]
  have hbd_g : ∀ ε, BddAbove ((fun g ↦ rad ε g) '' 𝒢₀) := fun ε ↦
    ⟨1, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans
      (abs_avg_rademacher_sum_le hm ε (fun z ↦ abs_le_one_of_mem_Icc (hbdd g hg z)) Z)⟩
  have hbd_sub : ∀ ε, BddAbove ((fun g ↦ rad ε (fun z ↦ g z - g₀ z)) '' 𝒢₀) := fun ε ↦
    ⟨1, fun _ ⟨g, hg, h⟩ ↦ h ▸ (le_abs_self _).trans
      (abs_avg_rademacher_sum_le hm ε
        (fun z ↦ abs_sub_le_one_of_mem_Icc (hbdd g hg z) (hbdd g₀ hg₀ z)) Z)⟩
  let U : (Fin m → ℤˣ) → ℝ := fun ε ↦ sSup ((fun g ↦ rad ε (fun z ↦ g z - g₀ z)) '' 𝒢₀)
  have hU_nn : ∀ ε, 0 ≤ U ε := fun ε ↦ by
    have hz : rad ε (fun z ↦ g₀ z - g₀ z) = 0 := by simp [rad]
    exact hz.symm.le.trans (le_csSup (hbd_sub ε) ⟨g₀, hg₀, rfl⟩)
  have hU_eq : ∀ ε, U ε = sSup ((fun g ↦ rad ε g) '' 𝒢₀) - rad ε g₀ := fun ε ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨g₀, hg₀⟩) ?_
      rintro _ ⟨g, hg, rfl⟩
      dsimp only
      rw [hrad_sub]
      exact sub_le_sub_right (le_csSup (hbd_g ε) ⟨g, hg, rfl⟩) (rad ε g₀)
    · rw [sub_le_iff_le_add]
      refine csSup_le (Set.Nonempty.image _ ⟨g₀, hg₀⟩) ?_
      rintro _ ⟨g, hg, rfl⟩
      dsimp only
      have hstep : rad ε g = rad ε (fun z ↦ g z - g₀ z) + rad ε g₀ := by
        rw [hrad_sub]; ring
      rw [hstep]
      exact add_le_add (le_csSup (hbd_sub ε) ⟨g, hg, rfl⟩) le_rfl
  have hpt : ∀ ε, sSup ((fun g ↦ |rad ε g|) '' 𝒢₀) ≤ U ε + U (-ε) + |rad ε g₀| := fun ε ↦ by
    refine csSup_le (Set.Nonempty.image _ ⟨g₀, hg₀⟩) ?_
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    have hsplit : rad ε g = rad ε (fun z ↦ g z - g₀ z) + rad ε g₀ := by
      rw [hrad_sub]; ring
    have habs_sub : |rad ε (fun z ↦ g z - g₀ z)| ≤ U ε + U (-ε) := by
      refine abs_le'.mpr ⟨?_, ?_⟩
      · exact (le_csSup (hbd_sub ε) ⟨g, hg, rfl⟩).trans (le_add_of_nonneg_right (hU_nn (-ε)))
      · have hneg' : -rad ε (fun z ↦ g z - g₀ z) = rad (-ε) (fun z ↦ g z - g₀ z) :=
          (hrad_neg ε (fun z ↦ g z - g₀ z)).symm
        rw [hneg']
        exact (le_csSup (hbd_sub (-ε)) ⟨g, hg, rfl⟩).trans (le_add_of_nonneg_left (hU_nn ε))
    calc |rad ε g| = |rad ε (fun z ↦ g z - g₀ z) + rad ε g₀| := by rw [hsplit]
      _ ≤ |rad ε (fun z ↦ g z - g₀ z)| + |rad ε g₀| := abs_add_le _ _
      _ ≤ U ε + U (-ε) + |rad ε g₀| := add_le_add habs_sub le_rfl
  have hexp_rad0 : (𝔼 ε : Fin m → ℤˣ, rad ε g₀) = 0 := by
    have hneg : (𝔼 ε : Fin m → ℤˣ, rad ε g₀) = -𝔼 ε : Fin m → ℤˣ, rad ε g₀ := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv (Equiv.neg (Fin m → ℤˣ)) _ _ fun ε ↦ ?_
      simp [hrad_neg]
    linarith
  have hexp_U : (𝔼 ε : Fin m → ℤˣ, U ε) = empiricalRademacherComplexity 𝒢₀ Z := by
    simp_rw [hU_eq, Finset.expect_sub_distrib, hexp_rad0, sub_zero,
      empiricalRademacherComplexity_def, Fintype.card_fin]
    congr 1
    exact univ_fin_units_eq (instDecidableEqFin m) (Classical.decEq (Fin m))
  have hexp_U_neg : (𝔼 ε : Fin m → ℤˣ, U (-ε)) = empiricalRademacherComplexity 𝒢₀ Z := by
    rw [← hexp_U]
    exact Fintype.expect_equiv (Equiv.neg (Fin m → ℤˣ)) _ _ fun _ ↦ rfl
  have hexp_abs_rad0 : (𝔼 ε : Fin m → ℤˣ, |rad ε g₀|) ≤ (Real.sqrt m)⁻¹ := by
    have hrew : (𝔼 ε : Fin m → ℤˣ, |rad ε g₀|) =
        (m : ℝ)⁻¹ * 𝔼 ε : Fin m → ℤˣ, |∑ i : Fin m, ((ε i : ℤ) : ℝ) * g₀ (Z i)| := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun ε _ ↦ ?_
      dsimp only [rad]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    have hsum_le : ∑ i : Fin m, g₀ (Z i) ^ 2 ≤ m := by
      calc ∑ i : Fin m, g₀ (Z i) ^ 2
          ≤ ∑ _i : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := hbdd g₀ hg₀ (Z i)
            nlinarith [hi.1, hi.2]
        _ = m := by simp
    have hsqrt_le : Real.sqrt (∑ i : Fin m, g₀ (Z i) ^ 2) ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt hsum_le
    have hle1 : (𝔼 ε : Fin m → ℤˣ, |rad ε g₀|) ≤ (m : ℝ)⁻¹ * Real.sqrt m := by
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        ((expect_abs_sum_mul_rademacher_le (fun i ↦ g₀ (Z i))).trans hsqrt_le)
        (inv_nonneg.mpr hm_pos.le)
    refine hle1.trans_eq ?_
    have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsm_ne]
    exact hsq
  have hexp_all := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin m → ℤˣ)))
    fun ε _ ↦ hpt ε
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, hexp_U, hexp_U_neg] at hexp_all
  have hlhs : absEmpiricalRademacherComplexity 𝒢₀ Z =
      𝔼 ε : Fin m → ℤˣ, sSup ((fun g ↦ |rad ε g|) '' 𝒢₀) := by
    simp_rw [absEmpiricalRademacherComplexity_def, Fintype.card_fin]
    congr 1
    exact univ_fin_units_eq (Classical.decEq (Fin m)) (instDecidableEqFin m)
  linarith

/-! ### Main Theorem: Rademacher Generalization Inequality -/

/-- Rademacher generalization inequality for `[0, 1]`-valued pointwise-separable measurable
function classes: for any probability measure `D` on `𝒵`, sample size `m > 0`, and confidence
parameter `δ > 0`, with probability at least `1 - δ` over an i.i.d. sample `Z : Fin m → 𝒵`,
the uniform empirical discrepancy `empiricalSupDiscrepancy D 𝒢 Z` is bounded by
`4 * empiricalRademacherComplexity 𝒢 Z + (2 + 5 * √(log (2 / δ) / 2)) / √m`. -/
theorem rademacher_generalization_bound {𝒵 : Type*} [MeasurableSpace 𝒵]
    (D : Measure 𝒵) [IsProbabilityMeasure D] (𝒢 : Set (𝒵 → ℝ))
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    (hbdd : ∀ g ∈ 𝒢, ∀ z, g z ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {Z : Fin m → 𝒵 | empiricalSupDiscrepancy D 𝒢 Z ≤
        4 * empiricalRademacherComplexity 𝒢 Z +
          (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} := by
  let μ : Measure (Fin m → 𝒵) := Measure.pi fun _ : Fin m ↦ D
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨g', hg'⟩
  · have hrhs_pos : 0 ≤ (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m := by
      positivity
    have huniv : {Z : Fin m → 𝒵 | empiricalSupDiscrepancy D ∅ Z ≤
        4 * empiricalRademacherComplexity (∅ : Set (𝒵 → ℝ)) Z +
          (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} = Set.univ := by
      ext Z
      simp only [Set.mem_ofPred_eq, empiricalSupDiscrepancy_empty,
        empiricalRademacherComplexity_empty, mul_zero, zero_add, Set.mem_univ, iff_true]
      exact hrhs_pos
    change 1 - δ ≤ μ.real _
    rw [huniv, probReal_univ]
    linarith
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  obtain ⟨u, hu, _⟩ := hlim g' hg'
  let g₀ : 𝒵 → ℝ := u 0
  have hg₀ : g₀ ∈ 𝒢₀ := hu 0
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
  have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, g z ∈ Set.Icc 0 1 := fun g hg z ↦ hbdd g (hsub hg) z
  have hbd_abs : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ 1 := fun g hg z ↦ abs_le_one_of_mem_Icc (hbdd g hg z)
  have hbd₀_abs : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ 1 := fun g hg z ↦ hbd_abs g (hsub hg) z
  let Δ : (Fin m → 𝒵) → ℝ := empiricalSupDiscrepancy D 𝒢₀
  let R : (Fin m → 𝒵) → ℝ := empiricalRademacherComplexity 𝒢₀
  have hΔ_meas : Measurable Δ := measurable_empiricalSupDiscrepancy D hcnt hm₀
  have hR_meas : Measurable R := measurable_empiricalRademacherComplexity hcnt hm₀
  have hΔ_bd : HasBoundedDifferences Δ (fun _ : Fin m ↦ (m : ℝ)⁻¹) :=
    hasBoundedDifferences_empiricalSupDiscrepancy D hm₀ hbd₀ m
  have hR_bd : HasBoundedDifferences R (fun _ : Fin m ↦ (m : ℝ)⁻¹) :=
    hasBoundedDifferences_empiricalRademacherComplexity hbd₀ m
  have hR_int : Integrable R μ := hR_bd.integrable _ hR_meas
  have hsym : ∫ Z, Δ Z ∂μ ≤ 2 * absPopulationRademacherComplexity (Fin m) D 𝒢₀ :=
    integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin m) D hcnt hm₀ zero_le_one hbd₀_abs
  have habs_rad_int : Integrable (absEmpiricalRademacherComplexity 𝒢₀ : (Fin m → 𝒵) → ℝ) μ :=
    integrable_absEmpiricalRademacherComplexity_of_bdd D hcnt hm₀ zero_le_one hbd₀_abs
  have hpop_rad : absPopulationRademacherComplexity (Fin m) D 𝒢₀ ≤
      2 * (∫ Z, R Z ∂μ) + (Real.sqrt m)⁻¹ := by
    rw [absPopulationRademacherComplexity_def]
    calc ∫ Z, absEmpiricalRademacherComplexity 𝒢₀ Z ∂μ
        ≤ ∫ Z, (2 * R Z + (Real.sqrt m)⁻¹) ∂μ :=
          integral_mono habs_rad_int ((hR_int.const_mul 2).add (integrable_const _))
            fun Z ↦ absEmpiricalRademacherComplexity_le_two_mul_add hg₀ hbd₀ hm Z
      _ = 2 * (∫ Z, R Z ∂μ) + (Real.sqrt m)⁻¹ := by
          rw [integral_add (hR_int.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
  have hE_ineq : ∫ Z, Δ Z ∂μ ≤ 4 * (∫ Z, R Z ∂μ) + 2 / Real.sqrt m := by
    have hmul : 2 * (Real.sqrt m)⁻¹ = 2 / Real.sqrt m := by ring
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  let t : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * (m : ℝ)))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hexp_eq : Real.exp (-2 * t ^ 2 / ∑ _ : Fin m, ((m : ℝ)⁻¹) ^ 2) = δ / 2 := by
    have hsum : (∑ _ : Fin m, ((m : ℝ)⁻¹) ^ 2) = (m : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
    have harg : -2 * t ^ 2 / (∑ _ : Fin m, ((m : ℝ)⁻¹) ^ 2) = -Real.log (2 / δ) := by
      rw [hsum]
      dsimp only [t]
      rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]
  have htail1 : μ.real {Z : Fin m → 𝒵 | t ≤ Δ Z - ∫ y, Δ y ∂μ} ≤ δ / 2 :=
    (hΔ_bd.measureReal_sub_integral_ge_le (fun _ ↦ D) hΔ_meas ht_nn).trans_eq hexp_eq
  have htail2 : μ.real {Z : Fin m → 𝒵 | t ≤ (∫ y, R y ∂μ) - R Z} ≤ δ / 2 := by
    have hneg_bd : HasBoundedDifferences (fun Z ↦ -R Z) (fun _ : Fin m ↦ (m : ℝ)⁻¹) := by
      simpa using hR_bd.neg
    have htail := (hneg_bd.measureReal_sub_integral_ge_le (fun _ ↦ D) hR_meas.neg ht_nn).trans_eq
      hexp_eq
    have hset_eq : {Z : Fin m → 𝒵 | t ≤ -R Z - ∫ y, -R y ∂μ} =
        {Z : Fin m → 𝒵 | t ≤ (∫ y, R y ∂μ) - R Z} := by
      ext Z
      simp only [Set.mem_ofPred_eq, integral_neg]
      constructor <;> intro h <;> linarith
    change μ.real {Z : Fin m → 𝒵 | t ≤ -R Z - ∫ y, -R y ∂μ} ≤ δ / 2 at htail
    rwa [hset_eq] at htail
  have ht_div : t = Real.sqrt (Real.log (2 / δ) / 2) / Real.sqrt m := by
    dsimp only [t]
    rw [show Real.log (2 / δ) / (2 * (m : ℝ)) = (Real.log (2 / δ) / 2) / (m : ℝ) by ring,
      Real.sqrt_div (div_nonneg hlog_nn zero_le_two) (m : ℝ)]
  have heq_disc : ∀ Z, empiricalSupDiscrepancy D 𝒢 Z = Δ Z :=
    empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin m) D hsub hmeas hbd_abs hlim
  have heq_rad : ∀ Z, empiricalRademacherComplexity 𝒢 Z = R Z :=
    empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbd_abs hlim
  let G : Set (Fin m → 𝒵) :=
    {Z : Fin m → 𝒵 | empiricalSupDiscrepancy D 𝒢 Z ≤
      4 * empiricalRademacherComplexity 𝒢 Z +
        (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m}
  let E₁ : Set (Fin m → 𝒵) := {Z : Fin m → 𝒵 | t ≤ Δ Z - ∫ y, Δ y ∂μ}
  let E₂ : Set (Fin m → 𝒵) := {Z : Fin m → 𝒵 | t ≤ (∫ y, R y ∂μ) - R Z}
  have huniv : Set.univ ⊆ G ∪ (E₁ ∪ E₂) := fun Z _ ↦ by
    by_cases h1 : Z ∈ E₁
    · exact Or.inr (Or.inl h1)
    by_cases h2 : Z ∈ E₂
    · exact Or.inr (Or.inr h2)
    refine Or.inl ?_
    dsimp only [E₁] at h1
    dsimp only [E₂] at h2
    rw [Set.mem_ofPred_eq, not_le] at h1 h2
    dsimp only [G]
    rw [Set.mem_ofPred_eq, heq_disc Z, heq_rad Z]
    have hrhs_eq : (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m =
        2 / Real.sqrt m + 5 * t := by
      rw [ht_div]
      ring
    rw [hrhs_eq]
    linarith
  have hunion : 1 ≤ μ.real G + (μ.real E₁ + μ.real E₂) := by
    calc (1 : ℝ) = μ.real Set.univ := (probReal_univ (μ := μ)).symm
      _ ≤ μ.real (G ∪ (E₁ ∪ E₂)) := measureReal_mono huniv
      _ ≤ μ.real G + μ.real (E₁ ∪ E₂) := measureReal_union_le G (E₁ ∪ E₂)
      _ ≤ μ.real G + (μ.real E₁ + μ.real E₂) :=
          add_le_add le_rfl (measureReal_union_le E₁ E₂)
  change 1 - δ ≤ μ.real G
  linarith

/-! ### Analytic and Rademacher Contraction Helpers -/

/-- The standard Gaussian cumulative distribution function `cdf (gaussianReal 0 1)` is
globally `(2 * π)⁻¹/²`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_standardGaussianCDF : ∀ a b : ℝ,
    |ProbabilityTheory.cdf (gaussianReal 0 1) a - ProbabilityTheory.cdf (gaussianReal 0 1) b| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * |a - b| := by
  intro a b
  have hdiff : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ gaussianQ x := fun x _ ↦
    (hasStrictDerivAt_gaussianQ x).hasDerivAt.differentiableAt
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv gaussianQ x‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
    fun x _ ↦ by
      rw [deriv_gaussianQ, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (Set.mem_univ b) (Set.mem_univ a)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hsub : ProbabilityTheory.cdf (gaussianReal 0 1) a -
      ProbabilityTheory.cdf (gaussianReal 0 1) b = -(gaussianQ a - gaussianQ b) := by
    rw [gaussianQ_eq_one_sub_cdf a, gaussianQ_eq_one_sub_cdf b]
    ring
  rw [hsub, abs_neg]
  exact hmvt

/-- Rademacher–Jensen $L^2$-norm bound for `EuclideanSpace ℝ (Fin r)`-valued continuous paths on
`[0, T]`: for `0 ≤ T`, the expected $L^2([0, T])$ norm of a Rademacher-signed combination of `m`
continuous paths is at most the square root of the sum of their squared $L^2([0, T])$ norms. -/
theorem expect_rademacher_sqrt_integral_norm_sq_le {m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x : Fin m → ℝ → EuclideanSpace ℝ (Fin r)) (hx : ∀ i, ContinuousOn (x i) (Set.Icc 0 T)) :
    (𝔼 ε : Fin m → ℤˣ,
      Real.sqrt (∫ s in (0 : ℝ)..T, ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • x i s‖ ^ 2)) ≤
      Real.sqrt (∑ i : Fin m, ∫ s in (0 : ℝ)..T, ‖x i s‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hint_inner : ∀ i j : Fin m, Integrable (fun s ↦ inner ℝ (x i s) (x j s)) μ :=
    fun i j ↦ ((hx i).inner (hx j)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsq_exp : ∀ ε : Fin m → ℤˣ,
      (Real.sqrt (∫ s in (0 : ℝ)..T, ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • x i s‖ ^ 2)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) *
          ∫ s in (0 : ℝ)..T, inner ℝ (x i s) (x j s) := fun ε ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • x i s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hnn]
    have hfun : (fun s ↦ ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • x i s‖ ^ 2) =
        fun s ↦ ∑ i : Fin m, ∑ j : Fin m,
          (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * inner ℝ (x i s) (x j s) := by
      ext s
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [intervalIntegral.integral_of_le hT]
    change (∫ s, ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • x i s‖ ^ 2 ∂μ) =
      ∑ i : Fin m, ∑ j : Fin m, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) *
        ∫ s, inner ℝ (x i s) (x j s) ∂μ
    rw [hfun, integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hint_inner i j).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_inner i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_const_mul _ _
  calc (𝔼 ε : Fin m → ℤˣ,
          Real.sqrt (∫ s in (0 : ℝ)..T, ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • x i s‖ ^ 2)) ^ 2
      ≤ 𝔼 ε : Fin m → ℤˣ,
          (Real.sqrt (∫ s in (0 : ℝ)..T, ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • x i s‖ ^ 2)) ^ 2 :=
        expect_sq_le_expect_sq_of_nonneg fun _ ↦ Real.sqrt_nonneg _
    _ = 𝔼 ε : Fin m → ℤˣ, ∑ i : Fin m, ∑ j : Fin m,
          (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) *
            ∫ s in (0 : ℝ)..T, inner ℝ (x i s) (x j s) :=
        Finset.expect_congr rfl fun ε _ ↦ hsq_exp ε
    _ = ∑ i : Fin m, ∑ j : Fin m,
          (𝔼 ε : Fin m → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) *
            ∫ s in (0 : ℝ)..T, inner ℝ (x i s) (x j s) := by
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.expect_mul]
    _ = ∑ i : Fin m, ∫ s in (0 : ℝ)..T, ‖x i s‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [expect_rademacher_mul_self_eq, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ]
        simp

/-- Interval-integral Cauchy–Schwarz inequality for continuous real-valued functions on `[a, b]`
with `a ≤ b`. -/
theorem abs_intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    |∫ s in a..b, f s * g s| ≤
      Real.sqrt (∫ s in a..b, (f s) ^ 2) * Real.sqrt (∫ s in a..b, (g s) ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hf_mem : MemLp f (ENNReal.ofReal 2) μ := by
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine MemLp.of_bound
      ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) Cf ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hCf s (Set.Ioc_subset_Icc_self hs)
  have hg_mem : MemLp g (ENNReal.ofReal 2) μ := by
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine MemLp.of_bound
      ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) Cg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hCg s (Set.Ioc_subset_Icc_self hs)
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf_mem hg_mem
  have hnorm_prod : (∫ s, ‖f s‖ * ‖g s‖ ∂μ) = ∫ s, ‖f s * g s‖ ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun s ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
  have hsq_f : (∫ s, ‖f s‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ s in a..b, (f s) ^ 2) := by
    rw [← Real.sqrt_eq_rpow, intervalIntegral.integral_of_le hab]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun s ↦ ?_)
    simp [Real.norm_eq_abs]
  have hsq_g : (∫ s, ‖g s‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ s in a..b, (g s) ^ 2) := by
    rw [← Real.sqrt_eq_rpow, intervalIntegral.integral_of_le hab]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun s ↦ ?_)
    simp [Real.norm_eq_abs]
  rw [intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  calc ‖∫ s, f s * g s ∂μ‖
      ≤ ∫ s, ‖f s * g s‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ s, ‖f s‖ * ‖g s‖ ∂μ := hnorm_prod.symm
    _ ≤ (∫ s, ‖f s‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ s, ‖g s‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hcs
    _ = Real.sqrt (∫ s in a..b, (f s) ^ 2) * Real.sqrt (∫ s in a..b, (g s) ^ 2) := by
        rw [hsq_f, hsq_g]

end Papers.arxiv_2108_03090
