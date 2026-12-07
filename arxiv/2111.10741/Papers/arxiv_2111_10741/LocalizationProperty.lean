module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10741.CosetLocalization
public import Papers.arxiv_2111_10741.DilationOperator

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Count
import Papers.arxiv_2111_10741.LittlewoodPaley
import Papers.arxiv_2111_10741.SobolevAndBesovEmbedding

/-!
# Localization Property in Besov Spaces over Local Fields (`Theorem 4.1`)

This module formalizes Section 4 (`Theorem 4.1`, `main.tex` lines 676--804) of
Ashraf and Jahan (`arXiv:2111.10741`) over a nonarchimedean local field $K$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2111_10741.coset_localization_besovENorm_bound`: the key coset-localization
  Besov estimate $\|( \| \mathbf{1}_{\mathfrak{P}^{k,i}} u \|_{B_{rt}^s(K)} )_{k \ge 0}\|_{\ell^r}
  \le c \|u\|_{B_{rt}^s(K)}$ (`Eq. (4.7)`, `main.tex` lines 744--795).
* `Papers.arxiv_2111_10741.localization_property_besovENorm`,
  `Papers.arxiv_2111_10741.localization_property_unshifted_besovENorm`,
  `Papers.arxiv_2111_10741.localization_property_besovNorm`: the localization theorem in
  $B_{rt}^s(K)$ (`Theorem 4.1`, `main.tex` lines 686--693).
* `Papers.arxiv_2111_10741.localization_property_padic_witness`: concrete joint non-vacuity
  witness on $\mathbb{Q}_2$.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 4` (`Eq. (4.7)`, lines 744--795):
    `coset_localization_besovENorm_bound`.
  - `Section 4` (`Theorem 4.1`, lines 686--693):
    `localization_property_besovENorm`, `localization_property_unshifted_besovENorm`,
    `localization_property_besovNorm`.

## Formalization Notes

* In `Section 4` (`Eq. (4.2)`, line 689), `Theorem 4.1` is stated for a single distribution $f$
  with $\mathrm{supp}\,f \subset \mathfrak{P}^i$ summed over all $k \in \mathbb{N}_0$, which
  diverges when $f \ne 0$ (`errata_unlocalized_dilation_series_counterexample` in
  `FrequencySeries.lean`); formalizing the localized pieces $u_{k,i} =
  \mathbf{1}_{\mathfrak{P}^{k,i}} u$ restores the intended localization bound.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Key Coset-Localization Besov Bound (`Eq. (4.7)`, `main.tex` lines 744--795) -/

section CosetLocalizationBound

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma eLpNorm_add_le_const_gen {α : Type*} [MeasurableSpace α] {E : Type*}
    [TopologicalSpace E] [ENormedAddCommMonoid E] [ContinuousAdd E]
    (ν : Measure α) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ c_tri : ℝ, 1 ≤ c_tri ∧ ∀ (f g : α → E),
      AEStronglyMeasurable f ν → AEStronglyMeasurable g ν →
      MeasureTheory.eLpNorm (f + g) p ν ≤
        ENNReal.ofReal c_tri *
          (MeasureTheory.eLpNorm f p ν + MeasureTheory.eLpNorm g p ν) := by
  by_cases hp1 : 1 ≤ p
  · refine ⟨1, le_rfl, fun f g _ _ ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    exact MeasureTheory.eLpNorm_add_le hp1
  · push Not at hp1
    have hp_top : p ≠ ⊤ := (lt_trans hp1 ENNReal.one_lt_top).ne
    let q : ℝ := p.toReal
    have hq0 : 0 < q := ENNReal.toReal_pos hp.ne' hp_top
    have hq1 : q ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal hp_top ENNReal.one_ne_top).mpr hp1.le
    refine ⟨(2 : ℝ) ^ (1 / q), Real.one_le_rpow (by norm_num) (by positivity), fun f g hf hg ↦ ?_⟩
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp_top (hf.add hg),
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp_top hf,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp_top hg]
    have hpt (x : α) : ‖(f + g) x‖ₑ ^ q ≤ ‖f x‖ₑ ^ q + ‖g x‖ₑ ^ q := by
      rw [Pi.add_apply]
      exact (ENNReal.rpow_le_rpow (eNorm_add_le (f x) (g x)) hq0.le).trans
        (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1)
    have hint_le : (∫⁻ x, ‖(f + g) x‖ₑ ^ q ∂ν) ≤
        2 * max (∫⁻ x, ‖f x‖ₑ ^ q ∂ν) (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) := by
      calc (∫⁻ x, ‖(f + g) x‖ₑ ^ q ∂ν)
        _ ≤ ∫⁻ x, (‖f x‖ₑ ^ q + ‖g x‖ₑ ^ q) ∂ν := lintegral_mono hpt
        _ = (∫⁻ x, ‖f x‖ₑ ^ q ∂ν) + (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) :=
            lintegral_add_left' (hf.eNorm.pow_const q) _
        _ ≤ max (∫⁻ x, ‖f x‖ₑ ^ q ∂ν) (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) +
              max (∫⁻ x, ‖f x‖ₑ ^ q ∂ν) (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (∫⁻ x, ‖f x‖ₑ ^ q ∂ν) (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) := (two_mul _).symm
    calc (∫⁻ x, ‖(f + g) x‖ₑ ^ q ∂ν) ^ (1 / q)
      _ ≤ (2 * max (∫⁻ x, ‖f x‖ₑ ^ q ∂ν) (∫⁻ x, ‖g x‖ₑ ^ q ∂ν)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) *
            max ((∫⁻ x, ‖f x‖ₑ ^ q ∂ν) ^ (1 / q)) ((∫⁻ x, ‖g x‖ₑ ^ q ∂ν) ^ (1 / q)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.ofReal_ofNat,
            ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
            Monotone.map_max (fun _ _ hab ↦ ENNReal.rpow_le_rpow hab (by positivity))]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) *
            ((∫⁻ x, ‖f x‖ₑ ^ q ∂ν) ^ (1 / q) + (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) ^ (1 / q)) :=
          mul_le_mul_right (max_le (le_add_right le_rfl) (le_add_left le_rfl)) _

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma eLpNorm_sum_range_le_gen {α : Type*} [MeasurableSpace α] {E : Type*}
    [TopologicalSpace E] [ENormedAddCommMonoid E] [ContinuousAdd E]
    (ν : Measure α) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ c_tri : ℝ, 1 ≤ c_tri ∧ ∀ (N : ℕ) (f : ℕ → α → E),
      (∀ l, AEStronglyMeasurable (f l) ν) →
      MeasureTheory.eLpNorm (∑ l ∈ Finset.range N, f l) p ν ≤
        ENNReal.ofReal (c_tri ^ N) *
          ∑ l ∈ Finset.range N, MeasureTheory.eLpNorm (f l) p ν := by
  obtain ⟨c_tri, hc1, hadd⟩ := eLpNorm_add_le_const_gen (E := E) ν hp
  have hc0 : 0 ≤ c_tri := by linarith
  refine ⟨c_tri, hc1, fun N f hf ↦ ?_⟩
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, MeasureTheory.eLpNorm_zero, mul_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ', ENNReal.ofReal_mul hc0]
    have hsum_meas : AEStronglyMeasurable (∑ l ∈ Finset.range N, f l) ν := by
      clear ih
      induction N with
      | zero => rw [Finset.sum_range_zero]; exact aestronglyMeasurable_zero
      | succ k ihk =>
        rw [Finset.sum_range_succ]
        exact ihk.add (hf k)
    calc MeasureTheory.eLpNorm ((∑ l ∈ Finset.range N, f l) + f N) p ν
      _ ≤ ENNReal.ofReal c_tri *
            (MeasureTheory.eLpNorm (∑ l ∈ Finset.range N, f l) p ν +
             MeasureTheory.eLpNorm (f N) p ν) :=
          hadd _ _ hsum_meas (hf N)
      _ ≤ ENNReal.ofReal c_tri *
            (ENNReal.ofReal (c_tri ^ N) *
              (∑ l ∈ Finset.range N, MeasureTheory.eLpNorm (f l) p ν) +
             MeasureTheory.eLpNorm (f N) p ν) :=
          mul_le_mul_right (add_le_add_left ih _) _
      _ ≤ ENNReal.ofReal c_tri *
            (ENNReal.ofReal (c_tri ^ N) *
              (∑ l ∈ Finset.range N, MeasureTheory.eLpNorm (f l) p ν) +
             ENNReal.ofReal (c_tri ^ N) *
              MeasureTheory.eLpNorm (f N) p ν) := by
          refine mul_le_mul_right (add_le_add_right ?_ _) _
          exact le_mul_of_one_le_left zero_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hc1))
      _ = ENNReal.ofReal c_tri * ENNReal.ofReal (c_tri ^ N) *
            ((∑ l ∈ Finset.range N, MeasureTheory.eLpNorm (f l) p ν) +
             MeasureTheory.eLpNorm (f N) p ν) := by ring

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma eLpNorm_const_mul_count (p : ℝ≥0∞) (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun k : ℕ ↦ c * f k) p Measure.count =
      c * MeasureTheory.eLpNorm f p Measure.count := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [MeasureTheory.eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm_exponent_zero Measurable.of_discrete.aestronglyMeasurable, mul_zero]
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
        MeasureTheory.eLpNormEssSup_count, MeasureTheory.eLpNormEssSup_count]
      simp only [eNorm_eq_self, ENNReal.mul_iSup]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
            Measurable.of_discrete.aestronglyMeasurable,
          MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
            Measurable.of_discrete.aestronglyMeasurable,
          lintegral_count, lintegral_count]
      simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma apply_le_eLpNorm_count {t : ℝ≥0∞} (ht : 0 < t) (a : ℕ → ℝ≥0∞) (l : ℕ) :
    a l ≤ MeasureTheory.eLpNorm a t Measure.count := by
  by_cases ht_top : t = ⊤
  · subst ht_top
    rw [MeasureTheory.eLpNorm_exponent_top (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable,
      MeasureTheory.eLpNormEssSup_count]
    simp only [eNorm_eq_self]
    exact le_iSup a l
  · have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht.ne' ht_top
    have h1 : a l = ((a l) ^ t.toReal) ^ (1 / t.toReal) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel ht_pos.ne', ENNReal.rpow_one]
    rw [h1, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal ht.ne' ht_top
          (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable, lintegral_count]
    simp only [eNorm_eq_self]
    exact ENNReal.rpow_le_rpow (le_tsum (fun m ↦ (a m) ^ t.toReal) l) (by positivity)

/-- **Key Coset-Localization Besov Bound (`Eq. (4.7)`, `main.tex` lines 744--795)**:
for every $0 < t \le r \le \infty$, $s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, uniformizer
$\mathfrak{p}$ of $K$, and $i \in \mathbb{Z}$, there exists $c > 0$ (independent of $u$) such
that for all $u \in S'(K)$,
$$\bigg(\sum_{k=0}^\infty \| \mathbf{1}_{\mathfrak{P}^{k,i}} u \|_{B_{rt}^s(K)}^r \bigg)^{1/r}
  \le c \| u \|_{B_{rt}^s(K)}.$$ -/
theorem coset_localization_besovENorm_bound (fc : FundamentalChar K) {s : ℝ} {r t : ℝ≥0∞}
    (ht : 0 < t) (htr : t ≤ r) (hs : sigmaCrit r < s) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : DistributionSpace K,
      MeasureTheory.eLpNorm
          (fun k : ℕ ↦ besovENorm fc s r t (cosetLocalize i (cosetReps ϖ hϖ i k) u))
          r Measure.count ≤
        ENNReal.ofReal c * besovENorm fc s r t u := by
  have hr : 0 < r := lt_of_lt_of_le ht htr
  have hs_pos : 0 < s := lt_of_le_of_lt (sigmaCrit_nonneg r) hs
  let μ := TauCeti.localAddHaar K
  let M : ℕ := (max i 0).toNat
  have hM_eq : (M : ℤ) = max i 0 := Int.toNat_of_nonneg (le_max_right i 0)
  let N_ov : ℕ := max 1 (Nat.card 𝓀[K] ^ (i - min i 0).toNat)
  have hN_pos : (0 : ℝ) < (N_ov : ℝ) := by
    dsimp only [N_ov]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  obtain ⟨c_tri_r_h, hc_tri_r_h1, hsum_r_h⟩ := eLpNorm_sum_range_le_gen (E := ℂ) μ hr
  obtain ⟨c_tri_r_c, hc_tri_r_c1, hsum_r_c⟩ :=
    eLpNorm_sum_range_le_gen (E := ℝ≥0∞) (Measure.count : Measure ℕ) hr
  obtain ⟨c_tri_t_c, hc_tri_t_c1, hsum_t_c⟩ :=
    eLpNorm_sum_range_le_gen (E := ℝ≥0∞) (Measure.count : Measure ℕ) ht
  obtain ⟨c_tri_t, hc_tri_t1, htri_t⟩ :=
    eLpNorm_add_le_const_gen (E := ℝ≥0∞) (Measure.count : Measure ℕ) ht
  let C_pair : ℝ :=
    (N_ov : ℝ) ^ invParam r *
      residueCard K ^ (s * (M : ℝ) + (M : ℝ) + (M : ℝ) * invParam r)
  have hC_pair_pos : 0 < C_pair :=
    mul_pos (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos (residueCard_pos K) _)
  let C_low_elem : ℝ :=
    c_tri_r_h ^ (M + 1) * c_tri_r_c ^ (M + 1) * ((M + 1 : ℕ) : ℝ) * C_pair
  have hC_low_elem_pos : 0 < C_low_elem := by
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    exact mul_pos (mul_pos (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _))
      hM1_pos) hC_pair_pos
  let C_low : ℝ := c_tri_t_c ^ (M + 1) * ((M + 1 : ℕ) : ℝ) * C_low_elem
  have hC_low_pos : 0 < C_low := by
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    exact mul_pos (mul_pos (pow_pos (by linarith) _) hM1_pos) hC_low_elem_pos
  let c : ℝ := c_tri_t * (1 + C_low)
  refine ⟨c, by dsimp only [c]; positivity, fun u ↦ ?_⟩
  let a : ℕ → ℕ → ℝ≥0∞ := fun k m ↦
    ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))) *
      MeasureTheory.eLpNorm (lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) u)) r μ
  let seq_u : ℕ → ℝ≥0∞ := fun l ↦
    ENNReal.ofReal (residueCard K ^ (s * (l : ℝ))) *
      MeasureTheory.eLpNorm (lpProjFn fc l u) r μ
  have hmink :
      MeasureTheory.eLpNorm
          (fun k : ℕ ↦ besovENorm fc s r t (cosetLocalize i (cosetReps ϖ hϖ i k) u))
          r Measure.count ≤
        MeasureTheory.eLpNorm
          (fun m : ℕ ↦ MeasureTheory.eLpNorm (fun k : ℕ ↦ a k m) r Measure.count)
          t Measure.count := by
    have heq :
        (fun k : ℕ ↦ besovENorm fc s r t (cosetLocalize i (cosetReps ϖ hϖ i k) u)) =
          fun k : ℕ ↦ MeasureTheory.eLpNorm (fun m : ℕ ↦ a k m) t Measure.count := by
      ext k; rw [besovENorm_def]
    rw [heq]; exact eLpNorm_eLpNorm_count_le ht htr a
  let hi : ℕ → ℝ≥0∞ := fun m ↦
    if M + 1 ≤ m then MeasureTheory.eLpNorm (fun k : ℕ ↦ a k m) r Measure.count else 0
  let lo : ℕ → ℝ≥0∞ := fun m ↦
    if m < M + 1 then MeasureTheory.eLpNorm (fun k : ℕ ↦ a k m) r Measure.count else 0
  have hdecomp :
      (fun m : ℕ ↦ MeasureTheory.eLpNorm (fun k : ℕ ↦ a k m) r Measure.count) = hi + lo := by
    ext m; simp only [Pi.add_apply, hi, lo]
    by_cases hm : M + 1 ≤ m
    · have hnot : ¬(m < M + 1) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, add_zero]
    · have hlt : m < M + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, zero_add]
  have hhi_le : MeasureTheory.eLpNorm hi t Measure.count ≤ besovENorm fc s r t u := by
    rw [besovENorm_def]
    refine MeasureTheory.eLpNorm_mono_eNorm
      (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable fun m ↦ ?_
    simp only [eNorm_eq_self, hi]
    by_cases hm : M + 1 ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
      have ha_eq : (fun k : ℕ ↦ a k m) = fun k : ℕ ↦
          ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))) *
            MeasureTheory.eLpNorm
              (fun x ↦ (cosetReps ϖ hϖ i k +ᵥ TauCeti.valuationBall K i).indicator
                (1 : K → ℂ) x * lpProjFn fc m u x) r μ := by
        ext k; dsimp only [a]; congr 2; ext x
        exact lpProjFn_cosetLocalize_high fc i (cosetReps ϖ hϖ i k) (by omega) u x
      rw [ha_eq, eLpNorm_const_mul_count r _]
      exact mul_le_mul_right
        (eLpNorm_coset_indicator_mul_count_le r hϖ i
          (continuous_lpProjFn fc m u).aestronglyMeasurable) _
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]; exact zero_le
  have hlo_single (m : ℕ) (hm : m < M + 1) :
      MeasureTheory.eLpNorm (fun k : ℕ ↦ a k m) r Measure.count ≤
        ENNReal.ofReal C_low_elem * besovENorm fc s r t u := by
    have hm_le : (m : ℤ) ≤ max i 0 := by omega
    let term_l : ℕ → ℕ → ℝ≥0∞ := fun l k ↦
      ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))) *
        MeasureTheory.eLpNorm
          (lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u))) r μ
    have hsum_k (k : ℕ) :
        a k m ≤ (∑ l ∈ Finset.range (M + 1),
          fun k' ↦ ENNReal.ofReal (c_tri_r_h ^ (M + 1)) * term_l l k') k := by
      rw [Finset.sum_apply]; dsimp only [a, term_l]
      have hfn_eq :
          lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) u) =
            ∑ l ∈ Finset.range (M + 1),
              lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u)) := by
        ext x; rw [Finset.sum_apply]
        exact lpProjFn_cosetLocalize_eq_sum_low fc i (cosetReps ϖ hϖ i k) hm_le u x
      rw [hfn_eq]
      refine (mul_le_mul_right
        (hsum_r_h (M + 1) _ fun l ↦
          (continuous_lpProjFn fc m _).aestronglyMeasurable) _).trans_eq ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpair_le (l : ℕ) (hl : l ∈ Finset.range (M + 1)) :
        MeasureTheory.eLpNorm (fun k : ℕ ↦ term_l l k) r Measure.count ≤
          ENNReal.ofReal C_pair * besovENorm fc s r t u := by
      have hl_le : l ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hm_le_nat : m ≤ M := Nat.lt_succ_iff.mp hm
      dsimp only [term_l]
      rw [eLpNorm_const_mul_count r _]
      have h1 := mul_le_mul_right
        (eLpNorm_lpProjFn_cosetLocalize_lpProjDist_count_le fc hr hϖ i m l u)
        (ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))))
      have hweight :
          ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))) *
            ENNReal.ofReal ((N_ov : ℝ) ^ invParam r *
              residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r)) ≤
            ENNReal.ofReal C_pair * ENNReal.ofReal (residueCard K ^ (s * (l : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [C_pair]
        have hq_pos : 0 < residueCard K := residueCard_pos K
        have hq_ge1 : 1 ≤ residueCard K := (one_lt_residueCard K).le
        have hsm : s * (m : ℝ) ≤ s * (M : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hm_le_nat) hs_pos.le
        have hml : (m : ℝ) + (l : ℝ) * invParam r ≤ (M : ℝ) + (M : ℝ) * invParam r := by
          have hmR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_le_nat
          have hlR : (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast hl_le
          have hinv0 : 0 ≤ invParam r := ENNReal.toReal_nonneg
          nlinarith
        calc residueCard K ^ (s * (m : ℝ)) *
              ((N_ov : ℝ) ^ invParam r * residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r))
          _ = (N_ov : ℝ) ^ invParam r *
                (residueCard K ^ (s * (m : ℝ)) *
                  residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r)) := by ring
          _ ≤ (N_ov : ℝ) ^ invParam r *
                (residueCard K ^ (s * (M : ℝ)) *
                  residueCard K ^ ((M : ℝ) + (M : ℝ) * invParam r)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq_ge1 hsm)
                  (Real.rpow_le_rpow_of_exponent_le hq_ge1 hml)
                  (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hq_pos.le _))
                (Real.rpow_nonneg hN_pos.le _)
          _ ≤ (N_ov : ℝ) ^ invParam r *
                (residueCard K ^ (s * (M : ℝ)) *
                  residueCard K ^ ((M : ℝ) + (M : ℝ) * invParam r)) *
                residueCard K ^ (s * (l : ℝ)) :=
              le_mul_of_one_le_right (by positivity)
                (Real.one_le_rpow hq_ge1 (mul_nonneg hs_pos.le (Nat.cast_nonneg l)))
          _ = (N_ov : ℝ) ^ invParam r *
                residueCard K ^ (s * (M : ℝ) + (M : ℝ) + (M : ℝ) * invParam r) *
                residueCard K ^ (s * (l : ℝ)) := by
              rw [← Real.rpow_add hq_pos]; congr 2; ring_nf
      have hseq_le : seq_u l ≤ besovENorm fc s r t u := by
        rw [besovENorm_def]; exact apply_le_eLpNorm_count ht seq_u l
      calc ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))) *
            MeasureTheory.eLpNorm
              (fun k : ℕ ↦ MeasureTheory.eLpNorm
                (lpProjFn fc m (cosetLocalize i (cosetReps ϖ hϖ i k) (lpProjDist fc l u))) r μ)
              r Measure.count
        _ ≤ ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))) *
              (ENNReal.ofReal ((N_ov : ℝ) ^ invParam r *
                  residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r)) *
                MeasureTheory.eLpNorm (lpProjFn fc l u) r μ) := h1
        _ = (ENNReal.ofReal (residueCard K ^ (s * (m : ℝ))) *
              ENNReal.ofReal ((N_ov : ℝ) ^ invParam r *
                  residueCard K ^ ((m : ℝ) + (l : ℝ) * invParam r))) *
              MeasureTheory.eLpNorm (lpProjFn fc l u) r μ := by ring
        _ ≤ (ENNReal.ofReal C_pair * ENNReal.ofReal (residueCard K ^ (s * (l : ℝ)))) *
              MeasureTheory.eLpNorm (lpProjFn fc l u) r μ :=
            mul_le_mul_left hweight _
        _ = ENNReal.ofReal C_pair * seq_u l := by dsimp only [seq_u]; ring
        _ ≤ ENNReal.ofReal C_pair * besovENorm fc s r t u := mul_le_mul_right hseq_le _
    calc MeasureTheory.eLpNorm (fun k : ℕ ↦ a k m) r Measure.count
      _ ≤ MeasureTheory.eLpNorm
            (∑ l ∈ Finset.range (M + 1),
              fun k : ℕ ↦ ENNReal.ofReal (c_tri_r_h ^ (M + 1)) * term_l l k)
            r Measure.count :=
          MeasureTheory.eLpNorm_mono_eNorm
            (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable
            fun k ↦ by simpa only [eNorm_eq_self] using hsum_k k
      _ ≤ ENNReal.ofReal (c_tri_r_c ^ (M + 1)) *
            ∑ l ∈ Finset.range (M + 1),
              MeasureTheory.eLpNorm
                (fun k : ℕ ↦ ENNReal.ofReal (c_tri_r_h ^ (M + 1)) * term_l l k)
                r Measure.count :=
          hsum_r_c (M + 1) _ fun _ ↦ Measurable.of_discrete.aestronglyMeasurable
      _ ≤ ENNReal.ofReal (c_tri_r_c ^ (M + 1)) *
            ∑ _l ∈ Finset.range (M + 1),
              (ENNReal.ofReal (c_tri_r_h ^ (M + 1)) *
                (ENNReal.ofReal C_pair * besovENorm fc s r t u)) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun l hl ↦ ?_) _
          rw [eLpNorm_const_mul_count r _]
          exact mul_le_mul_right (hpair_le l hl) _
      _ = ENNReal.ofReal C_low_elem * besovENorm fc s r t u := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [C_low_elem]
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hlo_le : MeasureTheory.eLpNorm lo t Measure.count ≤
      ENNReal.ofReal C_low * besovENorm fc s r t u := by
    let term_m : ℕ → ℕ → ℝ≥0∞ := fun m j ↦ if j = m then lo j else 0
    have hlo_sum : lo = ∑ m ∈ Finset.range (M + 1), term_m m := by
      ext j; rw [Finset.sum_apply]; dsimp only [lo, term_m]
      by_cases hj : j < M + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
          Finset.sum_eq_single j (fun m _ hmj ↦ by simp [hmj.symm])
            (fun hj_not ↦ (hj_not (Finset.mem_range.mpr hj)).elim)]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, Eq.comm]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hjm : j ≠ m := by have := Finset.mem_range.mp hm; omega
        simp [hjm]
    have hterm_m_le (m : ℕ) (hm : m ∈ Finset.range (M + 1)) :
        MeasureTheory.eLpNorm (term_m m) t Measure.count ≤
          ENNReal.ofReal C_low_elem * besovENorm fc s r t u := by
      have hm_lt : m < M + 1 := Finset.mem_range.mp hm
      have hfin_eq : term_m m = fun j : ℕ ↦ if j ∈ ({m} : Finset ℕ) then lo j else 0 := by
        ext j; simp [term_m]
      have hsingle : MeasureTheory.eLpNorm (term_m m) t Measure.count ≤ lo m := by
        rw [hfin_eq]
        calc MeasureTheory.eLpNorm (fun j : ℕ ↦ if j ∈ ({m} : Finset ℕ) then lo j else 0)
              t Measure.count
          _ ≤ ENNReal.ofReal ((({m} : Finset ℕ).card : ℝ) ^ invParam t) *
                ({m} : Finset ℕ).sup lo :=
              eLpNorm_count_finset_le_card_rpow ht ({m} : Finset ℕ) lo
          _ = lo m := by simp
      refine hsingle.trans ?_
      dsimp only [lo]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hm_lt).elim]
      exact hlo_single m hm_lt
    rw [hlo_sum]
    calc MeasureTheory.eLpNorm (∑ m ∈ Finset.range (M + 1), term_m m) t Measure.count
      _ ≤ ENNReal.ofReal (c_tri_t_c ^ (M + 1)) *
            ∑ m ∈ Finset.range (M + 1), MeasureTheory.eLpNorm (term_m m) t Measure.count :=
          hsum_t_c (M + 1) term_m fun _ ↦ Measurable.of_discrete.aestronglyMeasurable
      _ ≤ ENNReal.ofReal (c_tri_t_c ^ (M + 1)) *
            ∑ _m ∈ Finset.range (M + 1),
              (ENNReal.ofReal C_low_elem * besovENorm fc s r t u) :=
          mul_le_mul_right (Finset.sum_le_sum hterm_m_le) _
      _ = ENNReal.ofReal C_low * besovENorm fc s r t u := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [C_low]
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
            ← ENNReal.ofReal_mul (by positivity)]
  calc MeasureTheory.eLpNorm
        (fun k : ℕ ↦ besovENorm fc s r t (cosetLocalize i (cosetReps ϖ hϖ i k) u))
        r Measure.count
    _ ≤ MeasureTheory.eLpNorm
          (fun m : ℕ ↦ MeasureTheory.eLpNorm (fun k : ℕ ↦ a k m) r Measure.count)
          t Measure.count := hmink
    _ = MeasureTheory.eLpNorm (hi + lo) t Measure.count := by rw [hdecomp]
    _ ≤ ENNReal.ofReal c_tri_t *
          (MeasureTheory.eLpNorm hi t Measure.count +
           MeasureTheory.eLpNorm lo t Measure.count) :=
        htri_t hi lo Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable
    _ ≤ ENNReal.ofReal c_tri_t *
          (ENNReal.ofReal 1 * besovENorm fc s r t u +
           ENNReal.ofReal C_low * besovENorm fc s r t u) := by
        rw [ENNReal.ofReal_one, one_mul]
        exact mul_le_mul_right (add_le_add hhi_le hlo_le) _
    _ = ENNReal.ofReal c * besovENorm fc s r t u := by
        dsimp only [c]
        rw [← add_mul, ← mul_assoc,
          ← ENNReal.ofReal_add zero_le_one hC_low_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]

/-! ### Localization Property in $B_{rt}^s(K)$ (`Theorem 4.1`) -/

/-- **Theorem 4.1 (`main.tex` lines 686--693, extended Besov quasi-norm)**:
for every $0 < t \le r \le \infty$, $s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, uniformizer
$\mathfrak{p}$ of $K$, and scale $i \in \mathbb{Z}$, there exists $c > 0$ (independent of $j$,
$k$, and $u$) such that for all $j \in \mathbb{N}$ with $j \ge 1$ and all $u \in S'(K)$, the
localized translate-dilate pieces $u^j_{k,i} = T_j(\tau_{-z^{k,i}}(\mathbf{1}_{\mathfrak{P}^{k,i}}
u))$ satisfy
$$\bigg(\sum_{k=0}^\infty \| u^j_{k,i} \|_{B_{rt}^s(K)}^r \bigg)^{1/r}
  \le c\,j^{1/t}\,q^{j(s - 1/r)}\,\| u \|_{B_{rt}^s(K)}.$$ -/
theorem localization_property_besovENorm (fc : FundamentalChar K) {s : ℝ} {r t : ℝ≥0∞}
    (ht : 0 < t) (htr : t ≤ r) (hs : sigmaCrit r < s) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ), 1 ≤ j → ∀ u : DistributionSpace K,
      MeasureTheory.eLpNorm
          (fun k : ℕ ↦
            besovENorm fc s r t (localizedDilatePiece ϖ i (cosetReps ϖ hϖ i k) (j : ℤ) u))
          r Measure.count ≤
        ENNReal.ofReal
            (c * (j : ℝ) ^ invParam t * residueCard K ^ ((j : ℝ) * (s - invParam r))) *
          besovENorm fc s r t u := by
  have hr : 0 < r := lt_of_lt_of_le ht htr
  obtain ⟨c₁, hc₁, hdil⟩ := dilationOperator_besovENorm_bound fc hr ht hs hϖ
  obtain ⟨c₂, hc₂, hloc⟩ := coset_localization_besovENorm_bound fc ht htr hs hϖ i
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun j hj u ↦ ?_⟩
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  let M_j : ℝ := c₁ * (j : ℝ) ^ invParam t * residueCard K ^ ((j : ℝ) * (s - invParam r))
  have hM_j_nonneg : 0 ≤ M_j :=
    mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg hj_pos.le _))
      (Real.rpow_nonneg (residueCard_pos K).le _)
  have hterm (k : ℕ) :
      besovENorm fc s r t (localizedDilatePiece ϖ i (cosetReps ϖ hϖ i k) (j : ℤ) u) ≤
        ENNReal.ofReal M_j *
          besovENorm fc s r t (cosetLocalize i (cosetReps ϖ hϖ i k) u) := by
    rw [besovENorm_localizedDilatePiece_eq]
    exact hdil j hj (cosetLocalize i (cosetReps ϖ hϖ i k) u)
  calc MeasureTheory.eLpNorm
        (fun k : ℕ ↦
          besovENorm fc s r t (localizedDilatePiece ϖ i (cosetReps ϖ hϖ i k) (j : ℤ) u))
        r Measure.count
    _ ≤ MeasureTheory.eLpNorm
          (fun k : ℕ ↦
            ENNReal.ofReal M_j *
              besovENorm fc s r t (cosetLocalize i (cosetReps ϖ hϖ i k) u))
          r Measure.count :=
        MeasureTheory.eLpNorm_mono_eNorm
          (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable
          fun k ↦ by simpa only [eNorm_eq_self] using hterm k
    _ = ENNReal.ofReal M_j *
          MeasureTheory.eLpNorm
            (fun k : ℕ ↦ besovENorm fc s r t (cosetLocalize i (cosetReps ϖ hϖ i k) u))
            r Measure.count :=
        eLpNorm_const_mul_count r _ _
    _ ≤ ENNReal.ofReal M_j * (ENNReal.ofReal c₂ * besovENorm fc s r t u) :=
        mul_le_mul_right (hloc u) _
    _ = ENNReal.ofReal
          ((c₁ * c₂) * (j : ℝ) ^ invParam t * residueCard K ^ ((j : ℝ) * (s - invParam r))) *
          besovENorm fc s r t u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hM_j_nonneg]
        congr 2
        dsimp only [M_j]
        ring

/-- **Theorem 4.1 (unshifted dilated coset pieces)**: the unshifted dilated
coset-localized pieces $T_j(\mathbf{1}_{\mathfrak{P}^{k,i}} u)$, which have pairwise disjoint
supports $\mathfrak{p}^j \mathfrak{P}^{k,i}$ (`Section 4`, line 684), satisfy the same
localization inequality. -/
theorem localization_property_unshifted_besovENorm (fc : FundamentalChar K) {s : ℝ} {r t : ℝ≥0∞}
    (ht : 0 < t) (htr : t ≤ r) (hs : sigmaCrit r < s) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ), 1 ≤ j → ∀ u : DistributionSpace K,
      MeasureTheory.eLpNorm
          (fun k : ℕ ↦
            besovENorm fc s r t (dilateDist ϖ (j : ℤ) (cosetLocalize i (cosetReps ϖ hϖ i k) u)))
          r Measure.count ≤
        ENNReal.ofReal
            (c * (j : ℝ) ^ invParam t * residueCard K ^ ((j : ℝ) * (s - invParam r))) *
          besovENorm fc s r t u := by
  obtain ⟨c, hc, hbound⟩ := localization_property_besovENorm fc ht htr hs hϖ i
  refine ⟨c, hc, fun j hj u ↦ ?_⟩
  have heq :
      (fun k : ℕ ↦
        besovENorm fc s r t (dilateDist ϖ (j : ℤ) (cosetLocalize i (cosetReps ϖ hϖ i k) u))) =
      fun k : ℕ ↦
        besovENorm fc s r t (localizedDilatePiece ϖ i (cosetReps ϖ hϖ i k) (j : ℤ) u) := by
    ext k; exact (besovENorm_localizedDilatePiece_eq fc s r t ϖ i (cosetReps ϖ hϖ i k) j u).symm
  rw [heq]
  exact hbound j hj u

/-- **Theorem 4.1 (`main.tex` lines 686--693, real-valued Besov quasi-norm)**:
for every $0 < t \le r \le \infty$, $s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, uniformizer
$\mathfrak{p}$ of $K$, and scale $i \in \mathbb{Z}$, there exists $c > 0$ (independent of $j$,
$k$, and $u$) such that for all $j \in \mathbb{N}$ with $j \ge 1$ and all $u \in B_{rt}^s(K)$,
$$\bigg(\sum_{k=0}^\infty \| u^j_{k,i} \|_{B_{rt}^s(K)}^r \bigg)^{1/r}
  \le c\,j^{1/t}\,q^{j(s - 1/r)}\,\| u \|_{B_{rt}^s(K)}.$$ -/
theorem localization_property_besovNorm (fc : FundamentalChar K) {s : ℝ} {r t : ℝ≥0∞}
    (ht : 0 < t) (htr : t ≤ r) (hs : sigmaCrit r < s) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (i : ℤ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ), 1 ≤ j → ∀ u : DistributionSpace K,
      MemBesov fc s r t u →
        (MeasureTheory.eLpNorm
            (fun k : ℕ ↦
              besovENorm fc s r t (localizedDilatePiece ϖ i (cosetReps ϖ hϖ i k) (j : ℤ) u))
            r Measure.count).toReal ≤
          c * (j : ℝ) ^ invParam t * residueCard K ^ ((j : ℝ) * (s - invParam r)) *
            besovNorm fc s r t u := by
  obtain ⟨c, hc, hbound⟩ := localization_property_besovENorm fc ht htr hs hϖ i
  refine ⟨c, hc, fun j hj u hu ↦ ?_⟩
  rw [besovNorm_def]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_nonneg : 0 ≤ c * (j : ℝ) ^ invParam t *
      residueCard K ^ ((j : ℝ) * (s - invParam r)) :=
    mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hj_pos.le _))
      (Real.rpow_nonneg (residueCard_pos K).le _)
  have hrhs_ne_top :
      ENNReal.ofReal (c * (j : ℝ) ^ invParam t *
        residueCard K ^ ((j : ℝ) * (s - invParam r))) * besovENorm fc s r t u ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memBesov_def fc s r t u ▸ hu).ne
  calc (MeasureTheory.eLpNorm
          (fun k : ℕ ↦
            besovENorm fc s r t (localizedDilatePiece ϖ i (cosetReps ϖ hϖ i k) (j : ℤ) u))
          r Measure.count).toReal
    _ ≤ (ENNReal.ofReal (c * (j : ℝ) ^ invParam t *
          residueCard K ^ ((j : ℝ) * (s - invParam r))) * besovENorm fc s r t u).toReal :=
        ENNReal.toReal_mono hrhs_ne_top (hbound j hj u)
    _ = c * (j : ℝ) ^ invParam t * residueCard K ^ ((j : ℝ) * (s - invParam r)) *
          (besovENorm fc s r t u).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_nonneg]

end CosetLocalizationBound

/-! ### Joint Non-Vacuity Witness on $\mathbb{Q}_2$ -/

section NonVacuityWitness

/-- Local Borel measurable space instance on $\mathbb{Q}_2$. -/
noncomputable local instance instMeasurableSpacePadicTwoLoc : MeasurableSpace ℚ_[2] :=
  borel ℚ_[2]

/-- Local Borel space compatibility instance on $\mathbb{Q}_2$. -/
local instance instBorelSpacePadicTwoLoc : BorelSpace ℚ_[2] := ⟨rfl⟩

/-- **Joint Non-Vacuity Witness on $\mathbb{Q}_2$**: on the $2$-adic field $\mathbb{Q}_2$ with
uniformizer $\mathfrak{p} = 2$, conductor-$0$ fundamental additive character
`fundamentalCharPadic 2`, exponents $r = 2$, $t = 1$, $s = 1 > \sigma_2 = 0$, and the nontrivial
test-function distribution $u = \Lambda_{\mathbf{1}_{\mathbb{Z}_2}} \in B^1_{2,1}(\mathbb{Q}_2)$,
all hypotheses of `Theorem 3.1` and `Theorem 4.1` hold
simultaneously with $u \ne 0$ and $0 < \|u\|_{B^1_{2,1}(\mathbb{Q}_2)} < \infty$. -/
theorem localization_property_padic_witness :
    let fc := fundamentalCharPadic 2
    let ϖ := padicUniformizer 2
    let u : DistributionSpace ℚ_[2] :=
      ofLocallyIntegrable (canonicalDyadicElem ℚ_[2] 0).1
        ((TauCeti.mem_localSchwartz_iff.mp
          (canonicalDyadicElem ℚ_[2] 0).2).1.continuous.locallyIntegrable)
    TauCeti.normalizedValuation ℚ_[2] ϖ = .ofAdd 1 ∧
      sigmaCrit 2 < (1 : ℝ) ∧
      u ≠ 0 ∧
      MemBesov fc 1 2 1 u ∧
      0 < besovNorm fc 1 2 1 u ∧
      (∃ c₁ > 0, ∀ k : ℕ, 1 ≤ k →
        besovNorm fc 1 2 1 (dilateDist ϖ (k : ℤ) u) ≤
          c₁ * (k : ℝ) ^ invParam 1 * residueCard ℚ_[2] ^ ((k : ℝ) * (1 - invParam 2)) *
            besovNorm fc 1 2 1 u) ∧
      (∃ c₂ > 0, ∀ j : ℕ, 1 ≤ j →
        (MeasureTheory.eLpNorm
            (fun k : ℕ ↦
              besovENorm fc 1 2 1
                (localizedDilatePiece ϖ 0
                  (cosetReps ϖ (normalizedValuation_padicUniformizer 2) 0 k) (j : ℤ) u))
            2 Measure.count).toReal ≤
          c₂ * (j : ℝ) ^ invParam 1 * residueCard ℚ_[2] ^ ((j : ℝ) * (1 - invParam 2)) *
            besovNorm fc 1 2 1 u) := by
  intro fc ϖ u
  have hϖ : TauCeti.normalizedValuation ℚ_[2] ϖ = .ofAdd 1 :=
    normalizedValuation_padicUniformizer 2
  have hs : sigmaCrit 2 < (1 : ℝ) := by
    rw [sigmaCrit_def, invParam_def]
    have hle : (2 : ℝ≥0∞)⁻¹.toReal - 1 ≤ 0 := by
      rw [ENNReal.toReal_inv]
      norm_num
    rw [max_eq_right hle]
    exact zero_lt_one
  have hu_mem : MemBesov fc 1 2 1 u :=
    ofLocallyIntegrable_memBesov_of_mem_testSpace fc 1
      (by norm_num : (0 : ℝ≥0∞) < 1) (canonicalDyadicElem ℚ_[2] 0) _
  have hu_ne : u ≠ 0 := by
    intro h0
    have heval := LinearMap.congr_fun h0 (canonicalDyadicElem ℚ_[2] 0)
    rw [LinearMap.zero_apply, ofLocallyIntegrable_apply] at heval
    have hprod :
        (fun x : ℚ_[2] ↦
          (canonicalDyadicElem ℚ_[2] 0).1 x * (canonicalDyadicElem ℚ_[2] 0).1 x) =
          (TauCeti.valuationBall ℚ_[2] 0).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x
      rw [coe_canonicalDyadicElem, canonicalDyadic_zero]
      by_cases hx : x ∈ TauCeti.valuationBall ℚ_[2] 0
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
    rw [hprod, integral_indicator_const (1 : ℂ)
      ((isOpen_valuationBall (K := ℚ_[2]) 0).measurableSet),
      localAddHaar_real_valuationBall, neg_zero, zpow_zero,
      Complex.real_smul, Complex.ofReal_one, one_mul] at heval
    exact one_ne_zero heval
  have hnorm_pos : 0 < besovNorm fc 1 2 1 u := by
    rw [besovNorm_def]
    refine ENNReal.toReal_pos (fun hzero ↦ hu_ne ?_) (memBesov_def fc 1 2 1 u ▸ hu_mem).ne
    ext φ
    rw [LinearMap.zero_apply]
    have hlp_zero (j : ℕ) : lpProjFn fc j u = 0 := by
      rw [besovENorm_def] at hzero
      have hterm0 :
          ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * (j : ℝ))) *
            MeasureTheory.eLpNorm (lpProjFn fc j u) 2 (TauCeti.localAddHaar ℚ_[2]) = 0 := by
        have hle := apply_le_eLpNorm_count (by norm_num : (0 : ℝ≥0∞) < 1)
          (fun m : ℕ ↦ ENNReal.ofReal (residueCard ℚ_[2] ^ ((1 : ℝ) * (m : ℝ))) *
            MeasureTheory.eLpNorm (lpProjFn fc m u) 2 (TauCeti.localAddHaar ℚ_[2])) j
        rw [hzero, nonpos_iff_eq_zero] at hle
        exact hle
      rcases mul_eq_zero.mp hterm0 with hq0 | hlp0
      · exact False.elim ((ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos (residueCard_pos ℚ_[2]) _)).ne' hq0)
      · rw [MeasureTheory.eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at hlp0
        exact ((continuous_lpProjFn fc j u).ae_eq_iff_eq
          (TauCeti.localAddHaar ℚ_[2]) continuous_zero).mp hlp0
    have hdist_zero (j : ℕ) : lpProjDist fc j u = 0 := by
      ext ψ
      rw [LinearMap.zero_apply, ← lpProjFn_represents_lpProjDist, ofLocallyIntegrable_apply,
        hlp_zero j]
      simp
    have hlim := tendsto_partialSum_lpProjDist fc u φ
    have hlim0 : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (N + 1), lpProjDist fc j u) φ)
        atTop (𝓝 0) := by
      have hconst :
          (fun N : ℕ ↦ (∑ j ∈ Finset.range (N + 1), lpProjDist fc j u) φ) = fun _ ↦ 0 := by
        ext N; simp [hdist_zero]
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim0
  obtain ⟨c₁, hc₁, hdil⟩ := dilationOperator_besovNorm_bound fc
    (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num : (0 : ℝ≥0∞) < 1) hs hϖ
  obtain ⟨c₂, hc₂, hloc⟩ := localization_property_besovNorm fc
    (by norm_num : (0 : ℝ≥0∞) < 1) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hs hϖ 0
  exact ⟨hϖ, hs, hu_ne, hu_mem, hnorm_pos,
    ⟨c₁, hc₁, fun k hk ↦ hdil k hk u hu_mem⟩,
    ⟨c₂, hc₂, fun j hj ↦ hloc j hj u hu_mem⟩⟩

end NonVacuityWitness

end Papers.arxiv_2111_10741
