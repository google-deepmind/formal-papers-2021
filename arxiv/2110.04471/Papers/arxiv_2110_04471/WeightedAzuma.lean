module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlin Liu, Lifeng Lai, "Provably
   Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning",
   arXiv:2110.04471 (v2), https://arxiv.org/abs/2110.04471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.MaximalAzuma

/-!
# Weighted Predictable-Interval Azuma–Hoeffding Concentration Inequality

Establishes a two-sided Azuma–Hoeffding tail bound for martingale differences lying almost surely
in predictable intervals `[a k, b k]` with predictable width upper bounds `w k` satisfying
`∑ k < n, w k ^ 2 ≤ V` almost surely, used in the concentration analysis of LCB-H and UCB-H for
Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against
Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.measureReal_abs_sum_range_ge_le_of_predictable_Icc`:
  two-sided Azuma–Hoeffding bound for martingale differences with predictable interval widths.

## Source correspondence

- `RL_action_attack_final.tex:628-634, 820-840`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2110_04471

section WeightedAzuma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private def weightedExp (w D : ℕ → Ω → ℝ) (lam : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * (∑ k ∈ Finset.range m, D k ω) -
    (lam ^ 2 / 8) * (∑ k ∈ Finset.range m, w k ω ^ 2))

section WeightedHelpers

variable [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
  (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1)) {n : ℕ} {w a b D : ℕ → Ω → ℝ}
  (hw_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (w k))
  (hw_nn : ∀ k < n, ∀ᵐ ω ∂P, 0 ≤ w k ω)
  (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k))
  (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
  (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
  (hD_int : ∀ k < n, Integrable (D k) P)
  (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
  (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
  (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ w k ω)
  {V : ℝ} (hsumV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V)

include hFG hGF hw_meas hD_meas in
private lemma weightedExp_sm (lam : ℝ) {m : ℕ} (hm : m ≤ n) :
    StronglyMeasurable[𝒢 m] (weightedExp w D lam m) := by
  have hmD : StronglyMeasurable[𝒢 m] (fun ω ↦ ∑ k ∈ Finset.range m, D k ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hD_meas k ((Finset.mem_range.mp hk).trans_le hm)).mono
        ((ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans (hFG m))
  have hmW : StronglyMeasurable[𝒢 m] (fun ω ↦ ∑ k ∈ Finset.range m, w k ω ^ 2) :=
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      ((hw_meas k ((Finset.mem_range.mp hk).trans_le hm)).pow 2).mono
        (((hGF k).trans (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).trans (hFG m))
  exact Real.continuous_exp.comp_stronglyMeasurable
    ((hmD.const_mul lam).sub (hmW.const_mul (lam ^ 2 / 8)))

include hGF hw_nn ha hb hD_int hD_mean hD_Icc hwidth hsumV in
private lemma ae_abs_le_and_le_sqrtV {k : ℕ} (hk : k < n) :
    ∀ᵐ ω ∂P, |D k ω| ≤ w k ω ∧ w k ω ≤ Real.sqrt V := by
  have habs := (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero
    ((hGF k).trans (ℱ.le (k + 1))) (ha k hk) (hb k hk) (hD_int k hk) (hD_Icc k hk)
    (hwidth k hk) (hD_mean k hk)).2.2
  filter_upwards [habs, hw_nn k hk, hsumV] with ω hDω hw_nnω hVω
  refine ⟨hDω, ?_⟩
  have hsq : w k ω ^ 2 ≤ V :=
    (Finset.single_le_sum (f := fun j ↦ w j ω ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr hk)).trans hVω
  exact (Real.sqrt_sq hw_nnω).symm.le.trans (Real.sqrt_le_sqrt hsq)

include hFG hGF hw_meas hw_nn ha hb hD_meas hD_int hD_mean hD_Icc hwidth hsumV in
private lemma integrable_weightedExp (lam : ℝ) {m : ℕ} (hm : m ≤ n) :
    Integrable (weightedExp w D lam m) P := by
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, |D k ω| ≤ w k ω ∧ w k ω ≤ Real.sqrt V :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ae_abs_le_and_le_sqrtV
      hGF hw_nn ha hb hD_int hD_mean hD_Icc hwidth hsumV ((Finset.mem_range.mp hk).trans_le hm)
  refine Integrable.of_bound ((weightedExp_sm hFG hGF hw_meas hD_meas lam hm).mono
    ((hGF m).trans (ℱ.le (m + 1)))).aestronglyMeasurable (Real.exp (m * |lam| * Real.sqrt V)) ?_
  filter_upwards [hall] with ω hω
  rw [weightedExp, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hsumD : lam * (∑ k ∈ Finset.range m, D k ω) ≤ m * |lam| * Real.sqrt V := calc
    lam * (∑ k ∈ Finset.range m, D k ω)
        ≤ |lam| * |∑ k ∈ Finset.range m, D k ω| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |lam| * ∑ k ∈ Finset.range m, |D k ω| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg lam)
    _ ≤ |lam| * ∑ _ ∈ Finset.range m, Real.sqrt V :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k hk ↦ (hω k hk).1.trans (hω k hk).2) (abs_nonneg lam)
    _ = m * |lam| * Real.sqrt V := by simp; ring
  have hsumW : 0 ≤ (lam ^ 2 / 8) * (∑ k ∈ Finset.range m, w k ω ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  linarith

include hFG hGF hw_meas hw_nn ha hb hD_meas hD_int hD_mean hD_Icc hwidth hsumV in
private lemma integral_weightedExp_le_one (lam : ℝ) :
    ∀ m ≤ n, ∫ ω, weightedExp w D lam m ω ∂P ≤ 1 := by
  intro m hm
  induction m with
  | zero =>
    have h0 : weightedExp w D lam 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [weightedExp]
    rw [h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
  | succ k ih =>
    have hk : k < n := hm
    have hGm : 𝒢 k ≤ mΩ := (hGF k).trans (ℱ.le (k + 1))
    let W : Ω → ℝ := fun ω ↦ weightedExp w D lam k ω * Real.exp (-(lam ^ 2 / 8) * w k ω ^ 2)
    let G : Ω → ℝ := fun ω ↦ Real.exp (lam * D k ω)
    have hfact : weightedExp w D lam (k + 1) = W * G := by
      ext ω; simp only [weightedExp, W, G, Pi.mul_apply, Finset.sum_range_succ]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hW_sm : StronglyMeasurable[𝒢 k] W :=
      (weightedExp_sm hFG hGF hw_meas hD_meas lam hk.le).mul
        (Real.continuous_exp.comp_stronglyMeasurable (((hw_meas k hk).pow 2).const_mul _))
    have hG_int : Integrable G P := by
      refine Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
        (((hD_meas k hk).mono (ℱ.le (k + 1))).const_mul lam)).aestronglyMeasurable
        (Real.exp (|lam| * Real.sqrt V)) ?_
      filter_upwards [ae_abs_le_and_le_sqrtV hGF hw_nn ha hb hD_int hD_mean hD_Icc hwidth hsumV hk]
        with ω ⟨h1, h2⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (le_abs_self _).trans_eq (abs_mul _ _) |>.trans
        (mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg lam))
    have hpull : P[weightedExp w D lam (k + 1) | 𝒢 k] =ᵐ[P] W * P[G | 𝒢 k] :=
      hfact ▸ condExp_mul_of_stronglyMeasurable_left hW_sm (hfact ▸ integrable_weightedExp hFG hGF
        hw_meas hw_nn ha hb hD_meas hD_int hD_mean hD_Icc hwidth hsumV lam hm) hG_int
    have hce := ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable hGm
      (ha k hk) (hb k hk) (hD_int k hk) (hD_Icc k hk) (hwidth k hk) (hD_mean k hk) lam hG_int
    have hstep_ae : P[weightedExp w D lam (k + 1) | 𝒢 k] ≤ᵐ[P] weightedExp w D lam k := by
      filter_upwards [hpull, hce] with ω hp hce_ω
      rw [hp, Pi.mul_apply]
      have hW_nn : 0 ≤ W ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      calc W ω * P[G | 𝒢 k] ω
          ≤ W ω * Real.exp (w k ω ^ 2 * lam ^ 2 / 8) := mul_le_mul_of_nonneg_left hce_ω hW_nn
        _ = weightedExp w D lam k ω := by
            simp only [W, mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    have hint_mono := integral_mono_ae integrable_condExp (integrable_weightedExp hFG hGF hw_meas
      hw_nn ha hb hD_meas hD_int hD_mean hD_Icc hwidth hsumV lam hk.le) hstep_ae
    rw [integral_condExp hGm] at hint_mono
    exact hint_mono.trans (ih hk.le)

include hFG hGF hw_meas hw_nn ha hb hD_meas hD_int hD_mean hD_Icc hwidth hsumV in
private lemma measureReal_le_exp_neg_of_weighted (lam t : ℝ) {A : Set Ω}
    (hA : ∀ ω ∈ A, ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V →
      t ≤ lam * (∑ k ∈ Finset.range n, D k ω) -
        (lam ^ 2 / 8) * (∑ k ∈ Finset.range n, w k ω ^ 2)) :
    P.real A ≤ Real.exp (-t) := by
  let E : Ω → ℝ := weightedExp w D lam n
  let B : Set Ω := {ω | Real.exp t ≤ E ω}
  have hE_int := integrable_weightedExp hFG hGF hw_meas hw_nn ha hb hD_meas hD_int hD_mean
    hD_Icc hwidth hsumV lam le_rfl
  have hE_sm : StronglyMeasurable E :=
    (weightedExp_sm hFG hGF hw_meas hD_meas lam le_rfl).mono ((hGF n).trans (ℱ.le (n + 1)))
  have hmarkov : Real.exp t * P.real B ≤ ∫ ω, E ω ∂P := calc
    Real.exp t * P.real B = ∫ _ in B, Real.exp t ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in B, E ω ∂P := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P B))
        hE_int.integrableOn (measurableSet_le measurable_const hE_sm.measurable) fun _ hω ↦ hω
    _ ≤ ∫ ω, E ω ∂P := setIntegral_le_integral hE_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hB_le : P.real B ≤ Real.exp (-t) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t), mul_comm]
    exact hmarkov.trans (integral_weightedExp_le_one hFG hGF hw_meas hw_nn ha hb hD_meas hD_int
      hD_mean hD_Icc hwidth hsumV lam n le_rfl)
  have hsub : A ∩ {ω | ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V} ⊆ B :=
    fun ω ⟨hωA, hωV⟩ ↦ Real.exp_le_exp.mpr (hA ω hωA hωV)
  have hnull : P.real {ω | ¬ (∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V)} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp hsumV
  have hA_sub : A ⊆ (A ∩ {ω | ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V}) ∪
      {ω | ¬ (∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V)} := by
    intro ω hωA
    by_cases hV : ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V
    · exact Or.inl ⟨hωA, hV⟩
    · exact Or.inr hV
  calc P.real A
      ≤ P.real ((A ∩ {ω | ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V}) ∪
          {ω | ¬ (∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V)}) :=
        measureReal_mono hA_sub (measure_ne_top P _)
    _ ≤ P.real (A ∩ {ω | ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V}) +
          P.real {ω | ¬ (∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V)} := measureReal_union_le _ _
    _ = P.real (A ∩ {ω | ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V}) := by rw [hnull, add_zero]
    _ ≤ P.real B := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Real.exp (-t) := hB_le

end WeightedHelpers

/-- **Weighted predictable-interval Azuma–Hoeffding inequality**: if `(D k)` is centered given
`𝒢 k` (`ℱ k ≤ 𝒢 k ≤ ℱ (k + 1)`) and supported a.s. in a `𝒢 k`-measurable interval `[a k, b k]`
of width `b k - a k ≤ w k` (`0 ≤ w k` a.s., `w k` `𝒢 k`-measurable) with
`∑ k < n, w k ^ 2 ≤ V` a.s. (`0 < V`), then for every `0 ≤ η`,
`P.real {ω | η ≤ |∑ k ∈ Finset.range n, D k ω|} ≤ 2 * Real.exp (-2 * η ^ 2 / V)`. -/
theorem measureReal_abs_sum_range_ge_le_of_predictable_Icc
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    (hFG : ∀ k, ℱ k ≤ 𝒢 k) (hGF : ∀ k, 𝒢 k ≤ ℱ (k + 1)) {n : ℕ}
    {w a b D : ℕ → Ω → ℝ}
    (hw_meas : ∀ k < n, StronglyMeasurable[𝒢 k] (w k))
    (hw_nn : ∀ k < n, ∀ᵐ ω ∂P, 0 ≤ w k ω)
    (ha : ∀ k < n, StronglyMeasurable[𝒢 k] (a k))
    (hb : ∀ k < n, StronglyMeasurable[𝒢 k] (b k))
    (hD_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k < n, Integrable (D k) P)
    (hD_mean : ∀ k < n, P[D k | 𝒢 k] =ᵐ[P] 0)
    (hD_Icc : ∀ k < n, ∀ᵐ ω ∂P, D k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < n, ∀ᵐ ω ∂P, b k ω - a k ω ≤ w k ω)
    {V : ℝ} (hV : 0 < V)
    (hsumV : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range n, w k ω ^ 2 ≤ V)
    {η : ℝ} (hη : 0 ≤ η) :
    P.real {ω | η ≤ |∑ k ∈ Finset.range n, D k ω|} ≤ 2 * Real.exp (-2 * η ^ 2 / V) := by
  have hup := measureReal_le_exp_neg_of_weighted hFG hGF hw_meas hw_nn ha hb hD_meas hD_int hD_mean
    hD_Icc hwidth hsumV (4 * η / V) (2 * η ^ 2 / V)
    (A := {ω | η ≤ ∑ k ∈ Finset.range n, D k ω}) fun ω hD hW ↦ by
      simp only [Set.mem_ofPred_eq] at hD
      have h1 : (4 * η / V) * η ≤ (4 * η / V) * ∑ k ∈ Finset.range n, D k ω :=
        mul_le_mul_of_nonneg_left hD (div_nonneg (by positivity) hV.le)
      have h2 : ((4 * η / V) ^ 2 / 8) * ∑ k ∈ Finset.range n, w k ω ^ 2 ≤
          ((4 * η / V) ^ 2 / 8) * V :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      have h3 : (4 * η / V) * η - ((4 * η / V) ^ 2 / 8) * V = 2 * η ^ 2 / V := by
        field_simp [hV.ne']; ring
      linarith
  have hlo := measureReal_le_exp_neg_of_weighted hFG hGF hw_meas hw_nn ha hb hD_meas hD_int hD_mean
    hD_Icc hwidth hsumV (-(4 * η / V)) (2 * η ^ 2 / V)
    (A := {ω | ∑ k ∈ Finset.range n, D k ω ≤ -η}) fun ω hD hW ↦ by
      simp only [Set.mem_ofPred_eq] at hD
      have h1 : (4 * η / V) * η ≤ -(4 * η / V) * ∑ k ∈ Finset.range n, D k ω := by
        have hle := mul_le_mul_of_nonneg_left (show η ≤ -∑ k ∈ Finset.range n, D k ω by linarith)
          (show 0 ≤ 4 * η / V by positivity)
        linarith
      have h2 : ((-(4 * η / V)) ^ 2 / 8) * ∑ k ∈ Finset.range n, w k ω ^ 2 ≤
          ((4 * η / V) ^ 2 / 8) * V := by
        simpa only [neg_sq] using mul_le_mul_of_nonneg_left hW (by positivity)
      have h3 : (4 * η / V) * η - ((4 * η / V) ^ 2 / 8) * V = 2 * η ^ 2 / V := by
        field_simp [hV.ne']; ring
      linarith
  have hsub : {ω | η ≤ |∑ k ∈ Finset.range n, D k ω|} ⊆
      {ω | η ≤ ∑ k ∈ Finset.range n, D k ω} ∪ {ω | ∑ k ∈ Finset.range n, D k ω ≤ -η} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (show ∑ k ∈ Finset.range n, D k ω ≤ -η by linarith)
  have hcomb := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [show -2 * η ^ 2 / V = -(2 * η ^ 2 / V) by ring]
  linarith

end WeightedAzuma

end Papers.arxiv_2110_04471
