module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2102_07464.DynamicEquations

/-!
# Martingale Verification Theorems and Sharpness Counterexamples

This module formalizes Section 4.4 (Theorem 4.13) of Paul Dommel and
Alois Pichler, *Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`).

## Main declarations

- **Filtration step-to-multi-step induction**: `submartingale_of_step`, `martingale_of_step`.
- **Submartingale property (Theorem 4.13, forward part 1)**:
  `submartingale_valueProcessLittle_of_isTailDecomposable`,
  `submartingale_valueProcessBig_of_isTailDecomposable`.
- **Martingale characterization of optimality (Theorem 4.13, forward part 2)**:
  `martingale_valueProcessBig_and_valueProcessLittle_of_isOptimal`.
- **Converse verification theorem (Theorem 4.13, converse)**:
  `isOptimal_of_martingale_valueProcess` (for $T \ge 1$ and tail-decomposable $\mathcal{U}$).
- **Sharpness counterexamples (Theorem 4.13)**:
  `not_submartingale_valueProcessBig_of_not_isDecomposable` (Bernoulli two-policy counterexample
  showing $\boldsymbol{V}_t^U$ can fail the submartingale property without decomposability),
  `not_isOptimal_of_martingale_valueProcess_zero` ($T = 0$ Bernoulli counterexample showing the
  martingale converse fails without $1 \le T$).
- **Intended-domain witness**: `verification_witness_bernoulli` (unconditional non-degenerate
  $T = 1$ Bernoulli witness satisfying all hypotheses of Theorem 4.13, forward and converse).

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Section 4.4, Theorem 4.13).

## Implementation notes

In Theorem 4.13, the source states that both $\boldsymbol{v}_t^U$
and $\boldsymbol{V}_t^U$ are submartingales for any policy $u \in \mathcal{U}$ without assuming
decomposability of $\mathcal{U}$, and states the converse for $t = 0, \dots, T$ without
requiring $T \ge 1$. Under decomposability of $\mathcal{U}$, both processes are submartingales
(`submartingale_valueProcessLittle_of_isTailDecomposable`,
`submartingale_valueProcessBig_of_isTailDecomposable`), and for $T \ge 1$ the converse holds
(`isOptimal_of_martingale_valueProcess`). Without decomposability,
`not_submartingale_valueProcessBig_of_not_isDecomposable` gives a two-stage Bernoulli
counterexample with $\boldsymbol{V}_0^U = 1/2 > 0 = \mathbb{E}[\boldsymbol{V}_1^U \mid X_0]$;
when $T = 0$, `not_isOptimal_of_martingale_valueProcess_zero` constructs a non-optimal policy
whose value processes are trivially martingales on `Fin 1`. See `README.md`
(`## Formalization Notes`, Notes 5 and 7).
-/

public section

namespace Papers.arxiv_2102_07464

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

section FiltrationInduction

/-- A `Fin (T + 1)`-indexed integrable adapted process satisfying the one-step submartingale
inequality `f_t ≤ᵐ[P] P[f_{t+1} | ℱ_t]` for all `t + 1 ≤ T` is a `MeasureTheory.Submartingale`. -/
theorem submartingale_of_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration (Fin (T + 1)) mΩ}
    {f : Fin (T + 1) → Ω → ℝ} (hAdapt : StronglyAdapted ℱ f)
    (hInt : ∀ i : Fin (T + 1), Integrable (f i) P)
    (hStep : ∀ (t : ℕ) (ht1 : t + 1 ≤ T),
      f ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht1)⟩ ≤ᵐ[P]
        P[f ⟨t + 1, Nat.lt_succ_of_le ht1⟩ |
          ℱ ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht1)⟩]) :
    Submartingale f ℱ P := by
  refine ⟨hAdapt, fun i j hij ↦ ?_, hInt⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction k generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    exact ae_of_all P fun ω ↦
      le_of_eq (congrFun (condExp_of_stronglyMeasurable (ℱ.le i) (hAdapt i) (hInt i)) ω).symm
  | succ m ih =>
    have hj_pos : 1 ≤ j.1 := by omega
    let j' : Fin (T + 1) := ⟨j.1 - 1, by omega⟩
    have hij' : i ≤ j' := Fin.le_iff_val_le_val.mpr (by dsimp [j']; omega)
    have h1 := ih j' hij' (by dsimp [j']; omega)
    have ht1 : j'.1 + 1 ≤ T := by dsimp [j']; have := j.2; omega
    have hstep_j := hStep j'.1 ht1
    have hj'_eq : (⟨j'.1, Nat.lt_succ_of_le (Nat.le_of_succ_le ht1)⟩ : Fin (T + 1)) = j' :=
      Fin.ext rfl
    have hj_eq : (⟨j'.1 + 1, Nat.lt_succ_of_le ht1⟩ : Fin (T + 1)) = j :=
      Fin.ext (by dsimp [j']; omega)
    rw [hj'_eq, hj_eq] at hstep_j
    have hce := (condExp_mono (m := ℱ i) (hInt j') integrable_condExp hstep_j).trans
      (condExp_condExp_of_le (ℱ.mono hij') (ℱ.le j')).le
    exact h1.trans hce

/-- A `Fin (T + 1)`-indexed integrable adapted process satisfying the one-step martingale
identity `P[f_{t+1} | ℱ_t] =ᵐ[P] f_t` for all `t + 1 ≤ T` is a `MeasureTheory.Martingale`. -/
theorem martingale_of_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration (Fin (T + 1)) mΩ}
    {f : Fin (T + 1) → Ω → ℝ} (hAdapt : StronglyAdapted ℱ f)
    (hInt : ∀ i : Fin (T + 1), Integrable (f i) P)
    (hStep : ∀ (t : ℕ) (ht1 : t + 1 ≤ T),
      P[f ⟨t + 1, Nat.lt_succ_of_le ht1⟩ |
        ℱ ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht1)⟩] =ᵐ[P]
        f ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht1)⟩) :
    Martingale f ℱ P := by
  refine ⟨hAdapt, fun i j hij ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction k generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    exact ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le i) (hAdapt i) (hInt i)))
  | succ m ih =>
    have hj_pos : 1 ≤ j.1 := by omega
    let j' : Fin (T + 1) := ⟨j.1 - 1, by omega⟩
    have hij' : i ≤ j' := Fin.le_iff_val_le_val.mpr (by dsimp [j']; omega)
    have h1 := ih j' hij' (by dsimp [j']; omega)
    have ht1 : j'.1 + 1 ≤ T := by dsimp [j']; have := j.2; omega
    have hstep_j := hStep j'.1 ht1
    have hj'_eq : (⟨j'.1, Nat.lt_succ_of_le (Nat.le_of_succ_le ht1)⟩ : Fin (T + 1)) = j' :=
      Fin.ext rfl
    have hj_eq : (⟨j'.1 + 1, Nat.lt_succ_of_le ht1⟩ : Fin (T + 1)) = j :=
      Fin.ext (by dsimp [j']; omega)
    rw [hj'_eq, hj_eq] at hstep_j
    exact (condExp_condExp_of_le (ℱ.mono hij') (ℱ.le j')).symm.trans
      ((condExp_congr_ae hstep_j).trans h1)

end FiltrationInduction

section VerificationTheorems

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X)
  {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ B : ℝ}
  (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ)
  (hB : ∀ x u, B ≤ v x u)
  {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty)
  (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u)
  (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
    Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
  (hInt_eval : ∀ u' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u' (X ω))) P)

include hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt0 hInt_eval

/-- **Theorem 4.13 ( lower value submartingale under
decomposability)**: when `𝒰` is tail-decomposable, for any feasible nonanticipative policy
`u ∈ 𝒰`, the lower value process `t ↦ v_t^U` is a `MeasureTheory.Submartingale` with respect to
`processFiltration X hX` and `P`. -/
theorem submartingale_valueProcessLittle_of_isTailDecomposable
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    Submartingale
      (fun t : Fin (T + 1) ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
      (processFiltration X hX) P := by
  refine submartingale_of_step
    (fun t ↦ (measurable_valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2)
      ((h𝒰_na u hu).isNonanticipative_comp X)).stronglyMeasurable)
    (fun t ↦ integrable_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
      (Nat.lt_succ_iff.mp t.2) (hInt0 _ _) hu (hInt_eval u hu))
    (fun t ht1 ↦ ?_)
  have ht := Nat.le_of_succ_le ht1
  simp only [processFiltration_apply]
  have h1 := (thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt0
    hInt_eval h𝒰_decomp ht1 hu).symm.le
  have h2 := condExp_mono (m := processSigma X t ht)
    (integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt0 _ _) hu
      (hInt_eval u hu))
    (integrable_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt0 _ _) hu
      (hInt_eval u hu))
    (valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1
      (hInt0 _ _) hu)
  exact h1.trans h2

/-- **Theorem 4.13 ( upper value submartingale under
decomposability)**: when `𝒰` is tail-decomposable, for any feasible nonanticipative policy
`u ∈ 𝒰`, the upper value process `t ↦ V_t^U` is a `MeasureTheory.Submartingale` with respect to
`processFiltration X hX` and `P`. -/
theorem submartingale_valueProcessBig_of_isTailDecomposable
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    Submartingale
      (fun t : Fin (T + 1) ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
      (processFiltration X hX) P := by
  refine submartingale_of_step
    (fun t ↦ (measurable_valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2)
      ((h𝒰_na u hu).isNonanticipative_comp X)).stronglyMeasurable)
    (fun t ↦ integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
      (Nat.lt_succ_iff.mp t.2) (hInt0 _ _) hu (hInt_eval u hu))
    (fun t ht1 ↦ ?_)
  have ht := Nat.le_of_succ_le ht1
  simp only [processFiltration_apply]
  exact (valueProcessBig_ae_le_valueProcessLittle
      hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht (hInt0 _ _) hu).trans
    (thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt0
      hInt_eval h𝒰_decomp ht1 hu).symm.le

/-- **Theorem 4.13 ( forward optimality characterization)**: when `𝒰`
is tail-decomposable and `u ∈ 𝒰` minimizes `𝔼[v(X, u'(X))]` over `u' ∈ 𝒰`, both value processes
`t ↦ V_t^U` and `t ↦ v_t^U` are `MeasureTheory.Martingale`s with respect to
`processFiltration X hX` and `P`, and `V_t^U =ᵐ[P] v_t^U` at every stage `t ≤ T`. -/
theorem martingale_valueProcessBig_and_valueProcessLittle_of_isOptimal
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰)
    (hOpt : ∫ ω, v (X ω) (u (X ω)) ∂P =
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰) :
    Martingale
        (fun t : Fin (T + 1) ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
        (processFiltration X hX) P ∧
      Martingale
        (fun t : Fin (T + 1) ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
        (processFiltration X hX) P ∧
      ∀ (t : ℕ) (ht : t ≤ T),
        valueProcessBig P X v 𝒰 ht (u ∘ X) =ᵐ[P] valueProcessLittle P X v 𝒰 ht (u ∘ X) := by
  have hSubV := submartingale_valueProcessBig_of_isTailDecomposable hX hv_meas hv_hold hB
    h𝒰_ne h𝒰_na hInt0 hInt_eval h𝒰_decomp hu
  have hSubv := submartingale_valueProcessLittle_of_isTailDecomposable hX hv_meas hv_hold hB
    h𝒰_ne h𝒰_na hInt0 hInt_eval h𝒰_decomp hu
  have hterm : valueProcessLittle P X v 𝒰 le_rfl (u ∘ X) =ᵐ[P] fun ω ↦ v (X ω) (u (X ω)) :=
    valueProcessLittle_terminal hX hv_meas hv_hold h𝒰_ne
      (fun u' hu' ↦ (h𝒰_na u' hu').measurable) (hInt0 T le_rfl)
      (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB le_rfl 0 (hInt0 T le_rfl)) (u ∘ X)
  have hV0_int : ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P =
      ∫ ω, valueProcessLittle P X v 𝒰 le_rfl (u ∘ X) ω ∂P := by
    rw [integral_valueProcessBig_zero_eq_multistageFunctionalOptVal hX hv_meas hv_hold hB
      h𝒰_ne h𝒰_na hInt0 hInt_eval h𝒰_decomp hu, ← hOpt, ← integral_congr_ae hterm]
  have h_chain_le : ∀ (s : ℕ) (hs : s ≤ T),
      ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P ≤
        ∫ ω, valueProcessBig P X v 𝒰 hs (u ∘ X) ω ∂P ∧
      ∫ ω, valueProcessBig P X v 𝒰 hs (u ∘ X) ω ∂P ≤
        ∫ ω, valueProcessLittle P X v 𝒰 hs (u ∘ X) ω ∂P ∧
      ∫ ω, valueProcessLittle P X v 𝒰 hs (u ∘ X) ω ∂P ≤
        ∫ ω, valueProcessLittle P X v 𝒰 le_rfl (u ∘ X) ω ∂P := by
    intro s hs
    have hV0_le_Vs : ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P ≤
        ∫ ω, valueProcessBig P X v 𝒰 hs (u ∘ X) ω ∂P := by
      have h0s := hSubV.2.1 ⟨0, Nat.zero_lt_succ T⟩ ⟨s, Nat.lt_succ_of_le hs⟩
        (Fin.le_iff_val_le_val.mpr (Nat.zero_le s))
      have h1 := integral_mono_ae
        (integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na (Nat.zero_le T)
          (hInt0 _ _) hu (hInt_eval u hu))
        integrable_condExp h0s
      simp only [processFiltration_apply] at h1
      rwa [integral_condExp (processSigma_le X 0 (Nat.zero_le T) hX)] at h1
    have hVs_le_vs : ∫ ω, valueProcessBig P X v 𝒰 hs (u ∘ X) ω ∂P ≤
        ∫ ω, valueProcessLittle P X v 𝒰 hs (u ∘ X) ω ∂P :=
      integral_mono_ae
        (integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hs (hInt0 _ _) hu
          (hInt_eval u hu))
        (integrable_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hs (hInt0 _ _) hu
          (hInt_eval u hu))
        (valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hs
          (hInt0 _ _) hu)
    have hvs_le_vT : ∫ ω, valueProcessLittle P X v 𝒰 hs (u ∘ X) ω ∂P ≤
        ∫ ω, valueProcessLittle P X v 𝒰 le_rfl (u ∘ X) ω ∂P := by
      have hsT := hSubv.2.1 ⟨s, Nat.lt_succ_of_le hs⟩ ⟨T, Nat.lt_succ_self T⟩
        (Fin.le_iff_val_le_val.mpr hs)
      have h1 := integral_mono_ae
        (integrable_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hs (hInt0 _ _) hu
          (hInt_eval u hu))
        integrable_condExp hsT
      simp only [processFiltration_apply] at h1
      rwa [integral_condExp (processSigma_le X s hs hX)] at h1
    exact ⟨hV0_le_Vs, hVs_le_vs, hvs_le_vT⟩
  have hVv_eq : ∀ (s : ℕ) (hs : s ≤ T),
      valueProcessBig P X v 𝒰 hs (u ∘ X) =ᵐ[P] valueProcessLittle P X v 𝒰 hs (u ∘ X) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := h_chain_le s hs
    have hint_eq : ∫ ω, valueProcessBig P X v 𝒰 hs (u ∘ X) ω ∂P =
        ∫ ω, valueProcessLittle P X v 𝒰 hs (u ∘ X) ω ∂P := by linarith
    exact (integral_eq_iff_of_ae_le
      (integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hs (hInt0 _ _) hu
        (hInt_eval u hu))
      (integrable_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hs (hInt0 _ _) hu
        (hInt_eval u hu))
      (valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hs
        (hInt0 _ _) hu)).mp
      hint_eq
  have hMartV : Martingale
      (fun t : Fin (T + 1) ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
      (processFiltration X hX) P := by
    refine martingale_of_step hSubV.1 hSubV.2.2 fun t ht1 ↦ ?_
    have ht := Nat.le_of_succ_le ht1
    simp only [processFiltration_apply]
    exact (thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt0
      hInt_eval h𝒰_decomp ht1 hu).trans (hVv_eq t ht).symm
  have hMartv : Martingale
      (fun t : Fin (T + 1) ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
      (processFiltration X hX) P := by
    refine martingale_of_step hSubv.1 hSubv.2.2 fun t ht1 ↦ ?_
    have ht := Nat.le_of_succ_le ht1
    simp only [processFiltration_apply]
    have hce_Vv := condExp_congr_ae (m := processSigma X t ht) (hVv_eq (t + 1) ht1).symm
    exact hce_Vv.trans
      (thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt0
        hInt_eval h𝒰_decomp ht1 hu)
  exact ⟨hMartV, hMartv, hVv_eq⟩

/-- **Theorem 4.13 ( converse verification theorem)**: for `1 ≤ T`,
if `𝒰` is tail-decomposable and for a feasible policy `u ∈ 𝒰` both value processes `t ↦ V_t^U`
and `t ↦ v_t^U` are `MeasureTheory.Martingale`s with respect to `processFiltration X hX` and `P`,
then `u` is optimal for the multistage problem (Eq. (3.2)). -/
theorem isOptimal_of_martingale_valueProcess
    (hT : 1 ≤ T) (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰)
    (hMartV : Martingale
      (fun t : Fin (T + 1) ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
      (processFiltration X hX) P)
    (hMartv : Martingale
      (fun t : Fin (T + 1) ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
      (processFiltration X hX) P) :
    ∫ ω, v (X ω) (u (X ω)) ∂P =
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 := by
  have hterm : valueProcessLittle P X v 𝒰 le_rfl (u ∘ X) =ᵐ[P] fun ω ↦ v (X ω) (u (X ω)) :=
    valueProcessLittle_terminal hX hv_meas hv_hold h𝒰_ne
      (fun u' hu' ↦ (h𝒰_na u' hu').measurable) (hInt0 T le_rfl)
      (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB le_rfl 0 (hInt0 T le_rfl)) (u ∘ X)
  have hV0_eq_V1 : ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P =
      ∫ ω, valueProcessBig P X v 𝒰 hT (u ∘ X) ω ∂P := by
    have h01 := hMartV.2 ⟨0, Nat.zero_lt_succ T⟩ ⟨1, Nat.lt_succ_of_le hT⟩
      (Fin.le_iff_val_le_val.mpr (Nat.zero_le 1))
    simp only [processFiltration_apply] at h01
    rw [← integral_congr_ae h01, integral_condExp (processSigma_le X 0 (Nat.zero_le T) hX)]
  have hV1_eq_v0 : ∫ ω, valueProcessBig P X v 𝒰 hT (u ∘ X) ω ∂P =
      ∫ ω, valueProcessLittle P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P := by
    have hstep0 := thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt0
      hInt_eval h𝒰_decomp (t := 0) hT hu
    rw [← integral_congr_ae hstep0, integral_condExp (processSigma_le X 0 (Nat.zero_le T) hX)]
  have hv0_eq_vT : ∫ ω, valueProcessLittle P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P =
      ∫ ω, valueProcessLittle P X v 𝒰 le_rfl (u ∘ X) ω ∂P := by
    have h0T := hMartv.2 ⟨0, Nat.zero_lt_succ T⟩ ⟨T, Nat.lt_succ_self T⟩
      (Fin.le_iff_val_le_val.mpr (Nat.zero_le T))
    simp only [processFiltration_apply] at h0T
    rw [← integral_congr_ae h0T, integral_condExp (processSigma_le X 0 (Nat.zero_le T) hX)]
  rw [← integral_valueProcessBig_zero_eq_multistageFunctionalOptVal hX hv_meas hv_hold hB
    h𝒰_ne h𝒰_na hInt0 hInt_eval h𝒰_decomp hu, hV0_eq_V1, hV1_eq_v0, hv0_eq_vT,
    integral_congr_ae hterm]

end VerificationTheorems

section SharpnessAndWitness

private noncomputable def bernoulliMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance instIsProbabilityMeasureBernoulli : IsProbabilityMeasure bernoulliMeasure := by
  dsimp only [bernoulliMeasure]; infer_instance

private lemma bernoulliMeasure_singleton_ne_zero (b : Bool) : bernoulliMeasure {b} ≠ 0 := by
  cases b <;> simp [bernoulliMeasure, ← NNReal.coe_eq_zero]; norm_num

private lemma ae_eq_bernoulli_forall {P : Measure Bool} (hP_ne : ∀ b : Bool, P {b} ≠ 0)
    {f g : Bool → ℝ} (h : f =ᵐ[P] g) (b : Bool) :
    f b = g b := by
  by_contra hne
  have hsub : ({b} : Set Bool) ⊆ {b' | f b' ≠ g b'} := Set.singleton_subset_iff.mpr hne
  have hle : P {b} ≤ 0 := (measure_mono hsub).trans (ae_iff.mp h).le
  exact hP_ne b (le_antisymm hle bot_le)

private lemma integral_bernoulli (f : Bool → ℝ) :
    ∫ b, f b ∂bernoulliMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  dsimp only [bernoulliMeasure]
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

/-- Measurability of the two-stage Bernoulli observation process `b ↦ ![0, if b then 1 else 0]`. -/
theorem measurable_bernoulliProcess :
    Measurable (fun b : Bool ↦ (![0, if b then 1 else 0] : Fin 2 → ℝ)) :=
  measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_const
    · exact measurable_const.ite (measurableSet_singleton true) measurable_const

private theorem measurable_absRecourseCost :
    Measurable (Function.uncurry (fun x u : Fin 2 → ℝ ↦ |x 1 - u 1|)) :=
  continuous_abs.measurable.comp
    (((measurable_pi_apply 1).comp measurable_fst).sub
      ((measurable_pi_apply 1).comp measurable_snd))

private theorem isLocallyHolderInU_absRecourseCost :
    IsLocallyHolderInU (fun x u : Fin 2 → ℝ ↦ |x 1 - u 1|) 1 1 1 :=
  IsLocallyHolderInU.of_lipschitz zero_le_one fun x u₁ u₂ ↦ by
    rw [one_mul]
    calc |(|x 1 - u₁ 1| - |x 1 - u₂ 1|)|
        ≤ |(x 1 - u₁ 1) - (x 1 - u₂ 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |u₁ 1 - u₂ 1| := by
        rw [show (x 1 - u₁ 1) - (x 1 - u₂ 1) = u₂ 1 - u₁ 1 by ring, abs_sub_comm]
      _ ≤ dist u₁ u₂ := by
        simpa only [Real.dist_eq] using dist_le_pi_dist u₁ u₂ 1

private lemma bernoulli_nonanticipative :
    ∀ u ∈ ({0, fun _ ↦ fun _ ↦ 1} : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ))),
      IsNonanticipativePolicy u := by
  rintro u (rfl | rfl) t ht
  · exact ⟨fun _ ↦ 0, measurable_const, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ 1, measurable_const, fun _ ↦ rfl⟩

private lemma bernoulli_processSigma_one :
    processSigma (fun b : Bool ↦ (![0, if b then 1 else 0] : Fin 2 → ℝ)) 1 le_rfl = ⊤ := by
  let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
  refine eq_top_iff.mpr fun s _ ↦ ?_
  have hs_eq : s = ({b : Bool | X b 1 = 1} ∩ s) ∪ ({b : Bool | X b 1 = 0} ∩ s) := by
    ext b; cases b <;> simp [X]
  have hm_true : MeasurableSet[processSigma X 1 le_rfl] {b : Bool | X b 1 = 1} := by
    have heq : {b : Bool | X b 1 = 1} = (prefixVec 1 le_rfl ∘ X) ⁻¹' {x | x 1 = 1} := by
      ext b; simp [prefixVec_apply]
    rw [heq]
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨{x : Fin 2 → ℝ | x 1 = 1}, (measurable_pi_apply 1) (measurableSet_singleton 1), rfl⟩
  have hm_false : MeasurableSet[processSigma X 1 le_rfl] {b : Bool | X b 1 = 0} := by
    have heq : {b : Bool | X b 1 = 0} = (prefixVec 1 le_rfl ∘ X) ⁻¹' {x | x 1 = 0} := by
      ext b; simp [prefixVec_apply]
    rw [heq]
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨{x : Fin 2 → ℝ | x 1 = 0}, (measurable_pi_apply 1) (measurableSet_singleton 0), rfl⟩
  have hsub1 : ({b : Bool | X b 1 = 1} ∩ s) = ∅ ∨ ({b : Bool | X b 1 = 1} ∩ s) = {true} := by
    by_cases ht : true ∈ s
    · right; ext b; cases b <;> simp [X, ht]
    · left; ext b; cases b <;> simp [X, ht]
  have hsub0 : ({b : Bool | X b 1 = 0} ∩ s) = ∅ ∨ ({b : Bool | X b 1 = 0} ∩ s) = {false} := by
    by_cases hf : false ∈ s
    · right; ext b; cases b <;> simp [X, hf]
    · left; ext b; cases b <;> simp [X, hf]
  have h1_meas : MeasurableSet[processSigma X 1 le_rfl] ({b : Bool | X b 1 = 1} ∩ s) := by
    rcases hsub1 with h | h <;> rw [h]
    · exact @MeasurableSet.empty _ (processSigma X 1 le_rfl)
    · convert hm_true using 1; ext b; cases b <;> simp [X]
  have h0_meas : MeasurableSet[processSigma X 1 le_rfl] ({b : Bool | X b 1 = 0} ∩ s) := by
    rcases hsub0 with h | h <;> rw [h]
    · exact @MeasurableSet.empty _ (processSigma X 1 le_rfl)
    · convert hm_false using 1; ext b; cases b <;> simp [X]
  rw [hs_eq]
  exact h1_meas.union h0_meas

private lemma bernoulli_processSigma_zero :
    processSigma (fun b : Bool ↦ (![0, if b then 1 else 0] : Fin 2 → ℝ)) 0 (Nat.zero_le 1) = ⊥ := by
  let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
  refine le_antisymm ?_ bot_le
  rintro s ⟨t, _, rfl⟩
  change MeasurableSet[⊥] ((prefixVec 0 (Nat.zero_le 1) ∘ X) ⁻¹' t)
  by_cases h0 : (![0] : Fin 1 → ℝ) ∈ t
  · have huniv : (prefixVec 0 (Nat.zero_le 1) ∘ X) ⁻¹' t = Set.univ := by
      ext b
      have hp : prefixVec 0 (Nat.zero_le 1) (X b) = ![0] := by
        ext i; fin_cases i; simp [prefixVec_apply, X]
      simp [hp, h0]
    rw [huniv]; exact @MeasurableSet.univ _ ⊥
  · have hemp : (prefixVec 0 (Nat.zero_le 1) ∘ X) ⁻¹' t = ∅ := by
      ext b
      have hp : prefixVec 0 (Nat.zero_le 1) (X b) = ![0] := by
        ext i; fin_cases i; simp [prefixVec_apply, X]
      simp [hp, h0]
    rw [hemp]; exact @MeasurableSet.empty _ ⊥

private lemma bernoulli_valueProcessBig_one_eq_zero (P : Measure Bool) [IsProbabilityMeasure P]
    (hP_ne : ∀ b : Bool, P {b} ≠ 0) :
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ |x 1 - u 1|
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {0, fun _ ↦ fun _ ↦ 1}
    let u₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
    valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) = 0 := by
  intro X v 𝒰 u₀
  let u₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ 1
  have hu₀ : u₀ ∈ 𝒰 := Set.mem_insert u₀ {u₁}
  have hu₁ : u₁ ∈ 𝒰 := Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁)
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun x u ↦ abs_nonneg _
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := bernoulli_nonanticipative
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    ⟨fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ _ _ _ ↦ Integrable.of_finite,
      fun _ _ _ _ _ _ _ _ ↦ Integrable.of_finite⟩
  have hsig1 : processSigma X 1 le_rfl = ⊤ := bernoulli_processSigma_one
  have hm1 : processSigma X 1 le_rfl ≤ (inferInstance : MeasurableSpace Bool) :=
    processSigma_le X 1 le_rfl measurable_bernoulliProcess
  have heq1 := thm8_first_eq measurable_bernoulliProcess measurable_absRecourseCost
    isLocallyHolderInU_absRecourseCost hB ⟨u₀, hu₀⟩ h𝒰_na le_rfl (hInt.1 1 le_rfl) hu₀
  have hg1 := measurable_strictPrefix_policy (X := X) h𝒰_na le_rfl hu₀
  have hle_zero : ∀ u' ∈ 𝒰,
      (fun b ↦ stageLittleV P X v 𝒰 le_rfl
        (prefixVec 1 le_rfl (X b))
        (snocPrefix (strictPrefixVec 1 le_rfl ((u₀ ∘ X) b))
          (u' (X b) ⟨1, by omega⟩))) =ᵐ[P]
      fun b ↦ v (X b)
        (snocPrefix (strictPrefixVec 1 le_rfl (u₀ (X b)))
          (u' (X b) ⟨1, by omega⟩)) := by
    intro u' hu'
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun xPre ↦
      snocPrefix (strictPrefixVec 1 le_rfl (u₀ (concatPrefixSuffix le_rfl xPre 0)))
        (policyStageFun 1 le_rfl u' xPre)
    have hg_meas : Measurable g :=
      measurable_snocPrefix.comp
        (((measurable_pi_iff.mpr fun i : Fin 1 ↦
            measurable_pi_apply (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin 2)).comp
          ((measurable_prefixVec 1 le_rfl).comp
            ((h𝒰_na u₀ hu₀).measurable.comp (measurable_concatPrefixSuffix_left le_rfl 0)))).prodMk
          (measurable_policyStageFun (h𝒰_na u' hu') 1 le_rfl))
    have hg_eq (b : Bool) : g (prefixVec 1 le_rfl (X b)) =
        snocPrefix (strictPrefixVec 1 le_rfl (u₀ (X b))) (u' (X b) ⟨1, by omega⟩) := by
      dsimp only [g]
      rw [policyStageFun_comp_prefixVec (h𝒰_na u' hu') 1 le_rfl (X b)]
      congr 1
    have hsub := stageLittleV_comp_eq_familyEssInf measurable_bernoulliProcess
      measurable_absRecourseCost isLocallyHolderInU_absRecourseCost ⟨u₀, hu₀⟩ le_rfl
      (hInt.1 1 le_rfl)
      (exists_lowerBound_stageCondExpFun_of_bddBelow measurable_bernoulliProcess hB le_rfl 0
        (hInt.1 1 le_rfl))
      (fun w hw ↦ (h𝒰_na w hw).measurable) hg_meas (fun _ _ ↦ Integrable.of_finite)
    let target : Bool → ℝ := fun b ↦ v (X b)
      (snocPrefix (strictPrefixVec 1 le_rfl (u₀ (X b))) (u' (X b) ⟨1, by omega⟩))
    have htarget_meas : Measurable[processSigma X 1 le_rfl] target := by
      rw [hsig1]; exact Measurable.of_discrete
    have hconst : ∀ w ∈ 𝒰,
        P[fun b ↦ v (X b) (concatPrefixSuffix le_rfl (g (prefixVec 1 le_rfl (X b)))
            (suffixVec 1 le_rfl (w (X b)))) | processSigma X 1 le_rfl] =ᵐ[P] target := by
      intro w _
      have h_ae : (fun b ↦ v (X b) (concatPrefixSuffix le_rfl (g (prefixVec 1 le_rfl (X b)))
            (suffixVec 1 le_rfl (w (X b))))) =ᵐ[P] target := by
        refine ae_of_all P fun b ↦ ?_
        dsimp only [target]; rw [hg_eq b]; congr 1; ext i; fin_cases i <;>
          simp [concatPrefixSuffix_apply_le]
      exact (condExp_congr_ae h_ae).trans
        (ae_of_all P (congrFun (condExp_of_stronglyMeasurable hm1
          htarget_meas.stronglyMeasurable Integrable.of_finite)))
    have hfam := familyEssInf_congr_ae (μ := P.trim hm1)
      (⟨_, u₀, hu₀, rfl⟩ : {Z | ∃ u ∈ 𝒰, Z = P[fun b ↦ v (X b)
        (concatPrefixSuffix le_rfl (g (prefixVec 1 le_rfl (X b)))
          (suffixVec 1 le_rfl (u (X b)))) | processSigma X 1 le_rfl]}.Nonempty)
      ⟨target, Set.mem_singleton target⟩
      (by rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable.aemeasurable)
      (by rintro _ rfl; exact htarget_meas.aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by
        rintro _ ⟨w, _, rfl⟩
        exact ae_le_trim_condExp_const hm1 Integrable.of_finite fun _ ↦ hB _ _⟩
      (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨target, Set.mem_singleton target,
          (ae_le_trim_of_aemeasurable hm1 stronglyMeasurable_condExp.measurable.aemeasurable
            htarget_meas.aemeasurable (hconst w hw).le).antisymm
          (ae_le_trim_of_aemeasurable hm1 htarget_meas.aemeasurable
            stronglyMeasurable_condExp.measurable.aemeasurable (hconst w hw).symm.le)⟩)
      (by
        rintro _ rfl
        exact ⟨_, ⟨u₀, hu₀, rfl⟩,
          (ae_le_trim_of_aemeasurable hm1 htarget_meas.aemeasurable
            stronglyMeasurable_condExp.measurable.aemeasurable (hconst u₀ hu₀).symm.le).antisymm
          (ae_le_trim_of_aemeasurable hm1 stronglyMeasurable_condExp.measurable.aemeasurable
            htarget_meas.aemeasurable (hconst u₀ hu₀).le)⟩)
    have hsing := familyEssInf_singleton (μ := P.trim hm1) htarget_meas.aemeasurable
    filter_upwards [hsub, ae_eq_of_ae_eq_trim hfam, ae_eq_of_ae_eq_trim hsing] with b hb1 hb2 hb3
    change stageLittleV P X v 𝒰 le_rfl (prefixVec 1 le_rfl (X b))
      (snocPrefix (strictPrefixVec 1 le_rfl (u₀ (X b))) (u' (X b) ⟨1, by omega⟩)) = target b
    rw [← hg_eq b, hb1, hb2, hb3]
  have hlower : ∀ u' ∈ 𝒰,
      (fun _ : Bool ↦ (0 : ℝ)) ≤ᵐ[P.trim hm1]
        fun b ↦ stageLittleV P X v 𝒰 le_rfl (prefixVec 1 le_rfl (X b))
          (snocPrefix (strictPrefixVec 1 le_rfl ((u₀ ∘ X) b)) (u' (X b) ⟨1, by omega⟩)) :=
    fun u' hu' ↦ ae_le_trim_stageLittleV_snoc measurable_bernoulliProcess measurable_absRecourseCost
      isLocallyHolderInU_absRecourseCost hB ⟨u₀, hu₀⟩ h𝒰_na le_rfl (hInt.1 1 le_rfl) hg1 hu'
  have hV1_ae : valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) =ᵐ[P] 0 := by
    refine EventuallyLE.antisymm ?_ ?_
    · have hle_u0 := familyEssInf_ae_le (μ := P.trim hm1)
        (𝒰 := {Z | ∃ u' ∈ 𝒰, Z = fun b ↦ stageLittleV P X v 𝒰 le_rfl
          (prefixVec 1 le_rfl (X b))
          (snocPrefix (strictPrefixVec 1 le_rfl ((u₀ ∘ X) b)) (u' (X b) ⟨1, by omega⟩))})
        (by rintro _ ⟨u', hu', rfl⟩
            exact (measurable_stageLittleV_snoc_trim h𝒰_na le_rfl hg1 hu').aemeasurable)
        ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
        ⟨u₀, hu₀, rfl⟩
      have hle_u1 := familyEssInf_ae_le (μ := P.trim hm1)
        (𝒰 := {Z | ∃ u' ∈ 𝒰, Z = fun b ↦ stageLittleV P X v 𝒰 le_rfl
          (prefixVec 1 le_rfl (X b))
          (snocPrefix (strictPrefixVec 1 le_rfl ((u₀ ∘ X) b)) (u' (X b) ⟨1, by omega⟩))})
        (by rintro _ ⟨u', hu', rfl⟩
            exact (measurable_stageLittleV_snoc_trim h𝒰_na le_rfl hg1 hu').aemeasurable)
        ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
        ⟨u₁, hu₁, rfl⟩
      filter_upwards [heq1, ae_le_of_ae_le_trim hle_u0, ae_le_of_ae_le_trim hle_u1,
        hle_zero u₀ hu₀, hle_zero u₁ hu₁] with b hb hb0 hb1 h0 h1
      rw [hb]; cases b
      · exact hb0.trans (le_of_eq (h0.trans (by
          dsimp only [v, X]
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, snocPrefix_last]
          simp [u₀])))
      · exact hb1.trans (le_of_eq (h1.trans (by
          dsimp only [v, X]
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, snocPrefix_last]
          simp [u₁])))
    · have hge := ae_le_familyEssInf (μ := P.trim hm1)
        (⟨_, u₀, hu₀, rfl⟩ : {Z | ∃ u' ∈ 𝒰, Z = fun b ↦ stageLittleV P X v 𝒰 le_rfl
          (prefixVec 1 le_rfl (X b))
          (snocPrefix (strictPrefixVec 1 le_rfl ((u₀ ∘ X) b)) (u' (X b) ⟨1, by omega⟩))}.Nonempty)
        (by rintro _ ⟨u', hu', rfl⟩
            exact (measurable_stageLittleV_snoc_trim h𝒰_na le_rfl hg1 hu').aemeasurable)
        ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
        aemeasurable_const
        (by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu')
      exact (ae_le_of_ae_le_trim hge).trans heq1.symm.le
  ext b; exact ae_eq_bernoulli_forall hP_ne hV1_ae b

private lemma bernoulli_valueProcessBig_zero_eq_half (P : Measure Bool) [IsProbabilityMeasure P]
    (hP_ne : ∀ b : Bool, P {b} ≠ 0)
    (hP_int : ∀ f : Bool → ℝ, ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false) :
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ |x 1 - u 1|
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {0, fun _ ↦ fun _ ↦ 1}
    let u₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
    ∀ b : Bool, valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u₀ ∘ X) b = 1 / 2 := by
  intro X v 𝒰 u₀
  let u₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ 1
  have hu₀ : u₀ ∈ 𝒰 := Set.mem_insert u₀ {u₁}
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun x u ↦ abs_nonneg _
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := bernoulli_nonanticipative
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    ⟨fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ _ _ _ ↦ Integrable.of_finite,
      fun _ _ _ _ _ _ _ _ ↦ Integrable.of_finite⟩
  have hsig0 : processSigma X 0 (Nat.zero_le 1) = ⊥ := bernoulli_processSigma_zero
  have hm0 : processSigma X 0 (Nat.zero_le 1) ≤ (inferInstance : MeasurableSpace Bool) :=
    processSigma_le X 0 (Nat.zero_le 1) measurable_bernoulliProcess
  have heq0 := thm8_first_eq measurable_bernoulliProcess measurable_absRecourseCost
    isLocallyHolderInU_absRecourseCost hB ⟨u₀, hu₀⟩ h𝒰_na (Nat.zero_le 1)
    (hInt.1 0 (Nat.zero_le 1)) hu₀
  have hg0 := measurable_strictPrefix_policy (X := X) h𝒰_na (Nat.zero_le 1) hu₀
  have hval_half : ∀ u' ∈ 𝒰,
      (fun b ↦ stageLittleV P X v 𝒰 (Nat.zero_le 1) (prefixVec 0 (Nat.zero_le 1) (X b))
        (snocPrefix (strictPrefixVec 0 (Nat.zero_le 1) ((u₀ ∘ X) b))
          (u' (X b) ⟨0, by omega⟩))) =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
    intro u' hu'
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun xPre ↦
      snocPrefix
        (strictPrefixVec 0 (Nat.zero_le 1) (u₀ (concatPrefixSuffix (Nat.zero_le 1) xPre 0)))
        (policyStageFun 0 (Nat.zero_le 1) u' xPre)
    have hg_meas : Measurable g :=
      measurable_snocPrefix.comp
        (((measurable_pi_iff.mpr fun i : Fin 0 ↦
            measurable_pi_apply (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin 1)).comp
          ((measurable_prefixVec 0 (Nat.zero_le 1)).comp
            ((h𝒰_na u₀ hu₀).measurable.comp
              (measurable_concatPrefixSuffix_left (Nat.zero_le 1) 0)))).prodMk
          (measurable_policyStageFun (h𝒰_na u' hu') 0 (Nat.zero_le 1)))
    have hg_eq (b : Bool) : g (prefixVec 0 (Nat.zero_le 1) (X b)) =
        snocPrefix (strictPrefixVec 0 (Nat.zero_le 1) (u₀ (X b))) (u' (X b) ⟨0, by omega⟩) := by
      dsimp only [g]
      rw [policyStageFun_comp_prefixVec (h𝒰_na u' hu') 0 (Nat.zero_le 1) (X b)]
      congr 1
    have hsub := stageLittleV_comp_eq_familyEssInf measurable_bernoulliProcess
      measurable_absRecourseCost isLocallyHolderInU_absRecourseCost ⟨u₀, hu₀⟩ (Nat.zero_le 1)
      (hInt.1 0 (Nat.zero_le 1))
      (exists_lowerBound_stageCondExpFun_of_bddBelow measurable_bernoulliProcess hB
        (Nat.zero_le 1) 0 (hInt.1 0 (Nat.zero_le 1)))
      (fun w hw ↦ (h𝒰_na w hw).measurable) hg_meas (fun _ _ ↦ Integrable.of_finite)
    have hconst : ∀ w ∈ 𝒰,
        P[fun b ↦ v (X b) (concatPrefixSuffix (Nat.zero_le 1)
            (g (prefixVec 0 (Nat.zero_le 1) (X b))) (suffixVec 0 (Nat.zero_le 1) (w (X b)))) |
          processSigma X 0 (Nat.zero_le 1)] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
      intro w hw
      rw [hsig0]
      have hbot := condExp_bot (μ := P) (fun b' ↦
        v (X b') (concatPrefixSuffix (Nat.zero_le 1)
          (g (prefixVec 0 (Nat.zero_le 1) (X b'))) (suffixVec 0 (Nat.zero_le 1) (w (X b')))))
      refine ae_of_all P fun b ↦ ?_
      have hb_eq := congrFun hbot b
      rw [hb_eq, hP_int]
      rcases Set.mem_insert_iff.mp hw with rfl | h
      · simp [X, v, concatPrefixSuffix_apply_gt, suffixVec_apply]
      · rw [Set.mem_singleton_iff.mp h]
        simp [X, v, concatPrefixSuffix_apply_gt, suffixVec_apply]
    have hfam := familyEssInf_congr_ae (μ := P.trim hm0)
      (⟨_, u₀, hu₀, rfl⟩ : {Z | ∃ u ∈ 𝒰, Z = P[fun b ↦ v (X b)
        (concatPrefixSuffix (Nat.zero_le 1)
          (g (prefixVec 0 (Nat.zero_le 1) (X b))) (suffixVec 0 (Nat.zero_le 1) (u (X b)))) |
        processSigma X 0 (Nat.zero_le 1)]}.Nonempty)
      ⟨fun _ ↦ (1 / 2 : ℝ), Set.mem_singleton _⟩
      (by rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable.aemeasurable)
      (by rintro _ rfl; exact aemeasurable_const)
      ⟨fun _ ↦ 0, aemeasurable_const, by
        rintro _ ⟨w, _, rfl⟩
        exact ae_le_trim_condExp_const hm0 Integrable.of_finite fun _ ↦ hB _ _⟩
      (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨fun _ ↦ (1 / 2 : ℝ), Set.mem_singleton _,
          (ae_le_trim_of_aemeasurable hm0 stronglyMeasurable_condExp.measurable.aemeasurable
            aemeasurable_const (hconst w hw).le).antisymm
          (ae_le_trim_of_aemeasurable hm0 aemeasurable_const
            stronglyMeasurable_condExp.measurable.aemeasurable (hconst w hw).symm.le)⟩)
      (by
        rintro _ rfl
        exact ⟨_, ⟨u₀, hu₀, rfl⟩,
          (ae_le_trim_of_aemeasurable hm0 aemeasurable_const
            stronglyMeasurable_condExp.measurable.aemeasurable (hconst u₀ hu₀).symm.le).antisymm
          (ae_le_trim_of_aemeasurable hm0 stronglyMeasurable_condExp.measurable.aemeasurable
            aemeasurable_const (hconst u₀ hu₀).le)⟩)
    have hsing := familyEssInf_singleton (μ := P.trim hm0) (aemeasurable_const (b := (1 / 2 : ℝ)))
    filter_upwards [hsub, ae_eq_of_ae_eq_trim hfam, ae_eq_of_ae_eq_trim hsing] with b hb1 hb2 hb3
    change stageLittleV P X v 𝒰 (Nat.zero_le 1) (prefixVec 0 (Nat.zero_le 1) (X b))
      (snocPrefix (strictPrefixVec 0 (Nat.zero_le 1) (u₀ (X b))) (u' (X b) ⟨0, by omega⟩)) = _
    rw [← hg_eq b, hb1, hb2, hb3]
  have hlower : ∀ u' ∈ 𝒰,
      (fun _ : Bool ↦ (0 : ℝ)) ≤ᵐ[P.trim hm0]
        fun b ↦ stageLittleV P X v 𝒰 (Nat.zero_le 1) (prefixVec 0 (Nat.zero_le 1) (X b))
          (snocPrefix (strictPrefixVec 0 (Nat.zero_le 1) ((u₀ ∘ X) b)) (u' (X b) ⟨0, by omega⟩)) :=
    fun u' hu' ↦ ae_le_trim_stageLittleV_snoc measurable_bernoulliProcess measurable_absRecourseCost
      isLocallyHolderInU_absRecourseCost hB ⟨u₀, hu₀⟩ h𝒰_na (Nat.zero_le 1)
      (hInt.1 0 (Nat.zero_le 1)) hg0 hu'
  have hV0_ae : valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u₀ ∘ X) =ᵐ[P] fun _ ↦ 1 / 2 := by
    have hle_u0 := familyEssInf_ae_le (μ := P.trim hm0)
      (𝒰 := {Z | ∃ u' ∈ 𝒰, Z = fun b ↦ stageLittleV P X v 𝒰 (Nat.zero_le 1)
        (prefixVec 0 (Nat.zero_le 1) (X b))
        (snocPrefix (strictPrefixVec 0 (Nat.zero_le 1) ((u₀ ∘ X) b)) (u' (X b) ⟨0, by omega⟩))})
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na (Nat.zero_le 1) hg0 hu').aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
      ⟨u₀, hu₀, rfl⟩
    have hge := ae_le_familyEssInf (μ := P.trim hm0)
      (⟨_, u₀, hu₀, rfl⟩ : {Z | ∃ u' ∈ 𝒰, Z = fun b ↦ stageLittleV P X v 𝒰 (Nat.zero_le 1)
        (prefixVec 0 (Nat.zero_le 1) (X b))
        (snocPrefix (strictPrefixVec 0 (Nat.zero_le 1) ((u₀ ∘ X) b))
          (u' (X b) ⟨0, by omega⟩))}.Nonempty)
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na (Nat.zero_le 1) hg0 hu').aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
      aemeasurable_const
      (by
        rintro _ ⟨u', hu', rfl⟩
        exact ae_le_trim_of_aemeasurable hm0 aemeasurable_const
          (measurable_stageLittleV_snoc_trim h𝒰_na (Nat.zero_le 1) hg0 hu').aemeasurable
          (hval_half u' hu').symm.le)
    filter_upwards [heq0, ae_le_of_ae_le_trim hle_u0, ae_le_of_ae_le_trim hge,
      hval_half u₀ hu₀] with b hb hb_le hb_ge hu0_val
    rw [hb]
    exact le_antisymm (hb_le.trans hu0_val.le) hb_ge
  intro b; exact ae_eq_bernoulli_forall hP_ne hV0_ae b

private theorem not_submartingale_bernoulli_aux (P : Measure Bool) [IsProbabilityMeasure P]
    (hP_ne : ∀ b : Bool, P {b} ≠ 0)
    (hP_int : ∀ f : Bool → ℝ, ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false) :
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ |x 1 - u 1|
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {0, fun _ ↦ fun _ ↦ 1}
    let u₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
    (∀ x u, (0 : ℝ) ≤ v x u) ∧
    (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧
    (∀ b : Bool,
      P[valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) |
        processFiltration X measurable_bernoulliProcess ⟨0, by omega⟩] b <
      valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u₀ ∘ X) b) ∧
    ¬ Submartingale
      (fun t : Fin 2 ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u₀ ∘ X))
      (processFiltration X measurable_bernoulliProcess) P := by
  intro X v 𝒰 u₀
  have hV1_zero := bernoulli_valueProcessBig_one_eq_zero P hP_ne
  have hV0_half := bernoulli_valueProcessBig_zero_eq_half P hP_ne hP_int
  have hstrict : ∀ b : Bool,
      P[valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) |
        processFiltration X measurable_bernoulliProcess ⟨0, by omega⟩] b <
      valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u₀ ∘ X) b := by
    intro b
    rw [hV1_zero, condExp_zero, Pi.zero_apply, hV0_half b]
    norm_num
  refine ⟨fun x u ↦ abs_nonneg _, bernoulli_nonanticipative, hstrict, fun hSub ↦ ?_⟩
  have hle := hSub.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
  have hmem : ∀ᵐ b ∂P, b = true → False := by
    filter_upwards [hle] with b hb hbt
    subst hbt
    have hlt := hstrict true
    change valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u₀ ∘ X) true ≤
      P[valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) |
        processFiltration X measurable_bernoulliProcess ⟨0, by omega⟩] true at hb
    linarith
  have hcompl : P {a : Bool | ¬a = false} = 0 := ae_iff.mp (by
    filter_upwards [hmem] with b hb; simpa using hb)
  exact hP_ne true (by convert hcompl using 2; ext b; cases b <;> simp)

/-- **Sharpness counterexample for Theorem 4.13**:
for $T = 1$, $X_0 = 0$, $X_1 \sim \mathrm{Bernoulli}(1/2)$, $v(x, u) = |x_1 - u_1| \ge 0$, and the
non-decomposable two-policy set $\mathcal{U} = \{\mathbf{0}, \mathbf{1}\}$, the upper value
process satisfies $\boldsymbol{V}_0^U = 1/2 > 0 = \mathbb{E}[\boldsymbol{V}_1^U \mid X_0]$
everywhere, so $\boldsymbol{V}_t^U$ is **not** a submartingale without decomposability. -/
theorem not_submartingale_valueProcessBig_of_not_isDecomposable :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ |x 1 - u 1|
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {0, fun _ ↦ fun _ ↦ 1}
    let u₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := 0
    (∀ x u, (0 : ℝ) ≤ v x u) ∧
    (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧
    (∀ b : Bool,
      P[valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) |
        processFiltration X measurable_bernoulliProcess ⟨0, by omega⟩] b <
      valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u₀ ∘ X) b) ∧
    ¬ Submartingale
      (fun t : Fin 2 ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u₀ ∘ X))
      (processFiltration X measurable_bernoulliProcess) P :=
  not_submartingale_bernoulli_aux bernoulliMeasure
    bernoulliMeasure_singleton_ne_zero integral_bernoulli

/-- **Horizon counterexample for Theorem 4.13 ( converse)**:
when $T = 0$, $X_0 \sim \mathrm{Bernoulli}(1/2)$, $v(x, u) = |x_0 - u_0| \ge 0$, and
$\mathcal{U}$ consists of nonanticipative policies bounded in $[-1, 1]$ (which is
tail-decomposable), the constant policy $u_0 \equiv -1 \in \mathcal{U}$ has both value
processes $\boldsymbol{V}_t^{u_0}$ and $\boldsymbol{v}_t^{u_0}$ trivially martingales on the
singleton index set `Fin 1`, yet $\inf_{u \in \mathcal{U}} \mathbb{E}[v(X, u(X))] \le 1/2 <
3/2 = \mathbb{E}[v(X, u_0(X))]$, so $1 \le T$ cannot be omitted from
`isOptimal_of_martingale_valueProcess`. -/
theorem not_isOptimal_of_martingale_valueProcess_zero :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else 0
    let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x u ↦ |x 0 - u 0|
    let 𝒰 : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
      stagewisePolicies (T := 0) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
    let u₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ -1
    IsProbabilityMeasure P ∧
      Measurable X ∧
      X true ≠ X false ∧
      Measurable (Function.uncurry v) ∧
      IsLocallyHolderInU v 1 1 1 ∧
      (∀ x u, (0 : ℝ) ≤ v x u) ∧
      𝒰.Nonempty ∧
      (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧
      IsTailDecomposablePolicySet 𝒰 ∧
      HasIntegrableStageGluing P X v 𝒰 ∧
      u₀ ∈ 𝒰 ∧
      Martingale
        (fun t : Fin 1 ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u₀ ∘ X))
        (processFiltration X Measurable.of_discrete) P ∧
      Martingale
        (fun t : Fin 1 ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u₀ ∘ X))
        (processFiltration X Measurable.of_discrete) P ∧
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 <
        ∫ ω, v (X ω) (u₀ (X ω)) ∂P := by
  intro P X v 𝒰 u₀
  have hP : IsProbabilityMeasure P := instIsProbabilityMeasureBernoulli
  have hP_int : ∀ f : Bool → ℝ, ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false :=
    integral_bernoulli
  have hX : Measurable X := Measurable.of_discrete
  have hX_true : X true 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hX_false : X false 0 = 0 := ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h
  have hX_ne : X true ≠ X false := by
    intro h
    have h0 := congrFun h 0
    rw [hX_true, hX_false] at h0
    exact one_ne_zero h0
  have hv_meas : Measurable (Function.uncurry v) :=
    continuous_abs.measurable.comp
      (((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).sub
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd))
  have hv_hold : IsLocallyHolderInU v 1 1 1 :=
    IsLocallyHolderInU.of_lipschitz zero_le_one fun x u₁ u₂ ↦ by
      rw [one_mul]
      calc |(|x 0 - u₁ 0| - |x 0 - u₂ 0|)|
          ≤ |(x 0 - u₁ 0) - (x 0 - u₂ 0)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |u₁ 0 - u₂ 0| := by
          rw [show (x 0 - u₁ 0) - (x 0 - u₂ 0) = u₂ 0 - u₁ 0 by ring, abs_sub_comm]
        _ ≤ dist u₁ u₂ := by
          simpa only [Real.dist_eq] using dist_le_pi_dist u₁ u₂ 0
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun _ _ ↦ abs_nonneg _
  have hu₀ : u₀ ∈ 𝒰 :=
    ⟨fun _ _ ↦ ⟨fun _ ↦ -1, measurable_const, fun _ ↦ rfl⟩,
      fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have h0_mem : (0 : (Fin 1 → ℝ) → Fin 1 → ℝ) ∈ 𝒰 :=
    ⟨fun _ _ ↦ ⟨fun _ ↦ 0, measurable_const, fun _ ↦ rfl⟩,
      fun _ _ ↦ ⟨by norm_num, zero_le_one⟩⟩
  have h𝒰_ne : 𝒰.Nonempty := ⟨u₀, hu₀⟩
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := fun _ ⟨hna, _⟩ ↦ hna
  have h𝒰_decomp : IsTailDecomposablePolicySet 𝒰 :=
    isTailDecomposablePolicySet_stagewise (T := 0) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    ⟨fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ _ _ _ ↦ Integrable.of_finite,
      fun _ _ _ _ _ _ _ _ ↦ Integrable.of_finite⟩
  have hMartV : Martingale
      (fun t : Fin 1 ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u₀ ∘ X))
      (processFiltration X Measurable.of_discrete) P :=
    martingale_of_step
      (fun t ↦ (measurable_valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2)
        ((h𝒰_na u₀ hu₀).isNonanticipative_comp X)).stronglyMeasurable)
      (fun _ ↦ Integrable.of_finite)
      (fun t ht1 ↦ absurd ht1 (Nat.not_succ_le_zero t))
  have hMartv : Martingale
      (fun t : Fin 1 ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u₀ ∘ X))
      (processFiltration X Measurable.of_discrete) P :=
    martingale_of_step
      (fun t ↦ (measurable_valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2)
        ((h𝒰_na u₀ hu₀).isNonanticipative_comp X)).stronglyMeasurable)
      (fun _ ↦ Integrable.of_finite)
      (fun t ht1 ↦ absurd ht1 (Nat.not_succ_le_zero t))
  have hbdd : BddBelow ((fun u ↦ ∫ ω, Function.uncurry v (X ω, u (X ω)) ∂P) ''
      {u ∈ 𝒰 | IsNonanticipativePolicy u}) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact integral_nonneg fun ω ↦ hB _ _⟩
  have hOpt_le : multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 ≤ 1 / 2 := by
    have hle := multistageFunctionalOptVal_le P X (Function.uncurry v) 𝒰 hbdd h0_mem
      (h𝒰_na _ h0_mem)
    have h0_eval :
        ∫ ω, Function.uncurry v (X ω, (0 : (Fin 1 → ℝ) → Fin 1 → ℝ) (X ω)) ∂P = 1 / 2 := by
      rw [hP_int]
      dsimp only [Function.uncurry, v]
      rw [hX_true, hX_false]
      simp only [Pi.zero_apply]
      norm_num
    exact hle.trans_eq h0_eval
  have hu0_eval : ∫ ω, v (X ω) (u₀ (X ω)) ∂P = 3 / 2 := by
    rw [hP_int]
    dsimp only [v, u₀]
    rw [hX_true, hX_false]
    norm_num
  have hlt : multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 <
      ∫ ω, v (X ω) (u₀ (X ω)) ∂P := by linarith
  exact ⟨hP, hX, hX_ne, hv_meas, hv_hold, hB, h𝒰_ne, h𝒰_na, h𝒰_decomp, hInt, hu₀,
    hMartV, hMartv, hlt⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 4.13**:
for $T = 1$, $X_0 = 0$, $X_1 \sim \mathrm{Bernoulli}(1/2)$,
Lipschitz cost $v(x, u) = |x_1 - u_1| \ge 0$, tail-decomposable policy set
$\mathcal{U} = \{u \text{ nonanticipative} \mid u_t \in [-1, 1]\}$, and optimal policy
$u^\ast(x) = (0, \mathrm{clip}_{[-1, 1]}(x_1))$, all hypotheses of Theorem 4.13 hold jointly,
every $u \in \mathcal{U}$ produces `Submartingale` value processes $\boldsymbol{v}_t^u$ and
$\boldsymbol{V}_t^u$, both value processes at $u^\ast$ are `Martingale`s, and $u^\ast$ attains
the multistage optimal value. -/
theorem verification_witness_bernoulli :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ |x 1 - u 1|
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
      stagewisePolicies (T := 1) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
    let uStar : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![0, max (-1) (min 1 (x 1))]
    IsProbabilityMeasure P ∧
      Measurable X ∧
      X true ≠ X false ∧
      Measurable (Function.uncurry v) ∧
      IsLocallyHolderInU v 1 1 1 ∧
      (∀ x u, (0 : ℝ) ≤ v x u) ∧
      𝒰.Nonempty ∧
      (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧
      IsTailDecomposablePolicySet 𝒰 ∧
      HasIntegrableStageGluing P X v 𝒰 ∧
      uStar ∈ 𝒰 ∧
      (∀ u ∈ 𝒰,
        Submartingale
          (fun t : Fin 2 ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
          (processFiltration X measurable_bernoulliProcess) P) ∧
      (∀ u ∈ 𝒰,
        Submartingale
          (fun t : Fin 2 ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
          (processFiltration X measurable_bernoulliProcess) P) ∧
      Martingale
        (fun t : Fin 2 ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (uStar ∘ X))
        (processFiltration X measurable_bernoulliProcess) P ∧
      Martingale
        (fun t : Fin 2 ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (uStar ∘ X))
        (processFiltration X measurable_bernoulliProcess) P ∧
      ∫ ω, v (X ω) (uStar (X ω)) ∂P =
        multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 := by
  intro P X v 𝒰 uStar
  have hP : IsProbabilityMeasure P := instIsProbabilityMeasureBernoulli
  have hX_false : X false 1 = 0 := by
    dsimp only [X]
    rw [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h
  have hX_true : X true 1 = 1 := by
    dsimp only [X]
    rw [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hX_ne : X true ≠ X false := by
    intro h
    have h1 := congrFun h 1
    rw [hX_true, hX_false] at h1
    exact one_ne_zero h1
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun _ _ ↦ abs_nonneg _
  have huStar : uStar ∈ 𝒰 := by
    refine ⟨fun t ht ↦ ?_, fun t x ↦ ?_⟩
    · rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
      · exact ⟨fun _ ↦ 0, measurable_const, fun _ ↦ rfl⟩
      · refine ⟨fun y ↦ max (-1) (min 1 (y 1)), ?_, fun x ↦ by rw [prefixVec_self]; rfl⟩
        exact (continuous_const.max
          (continuous_const.min (continuous_apply (1 : Fin 2)))).measurable
    · fin_cases t
      · change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
        exact ⟨by norm_num, zero_le_one⟩
      · change max (-1 : ℝ) (min 1 (x 1)) ∈ Set.Icc (-1 : ℝ) 1
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h𝒰_ne : 𝒰.Nonempty := ⟨uStar, huStar⟩
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := fun _ ⟨hna, _⟩ ↦ hna
  have h𝒰_decomp : IsTailDecomposablePolicySet 𝒰 :=
    isTailDecomposablePolicySet_stagewise (T := 1) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    ⟨fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ _ _ _ ↦ Integrable.of_finite,
      fun _ _ _ _ _ _ _ _ ↦ Integrable.of_finite⟩
  have hv_uStar_zero : ∀ b : Bool, v (X b) (uStar (X b)) = 0 := by
    intro b
    cases b
    · dsimp only [v, uStar]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hX_false,
        min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), sub_self, abs_zero]
    · dsimp only [v, uStar]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hX_true,
        min_self, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), sub_self, abs_zero]
  have hInt_uStar : ∫ ω, v (X ω) (uStar (X ω)) ∂P = 0 := by
    rw [integral_congr_ae (ae_of_all P hv_uStar_zero), integral_zero]
  have hbdd : BddBelow ((fun u ↦ ∫ ω, Function.uncurry v (X ω, u (X ω)) ∂P) ''
      {u ∈ 𝒰 | IsNonanticipativePolicy u}) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact integral_nonneg fun ω ↦ hB _ _⟩
  have hOpt_eq : ∫ ω, v (X ω) (uStar (X ω)) ∂P =
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 :=
    le_antisymm
      (hInt_uStar.le.trans (le_multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 (c := 0)
        ⟨uStar, huStar, h𝒰_na uStar huStar⟩ fun u _ _ ↦ integral_nonneg fun ω ↦ hB _ _))
      (multistageFunctionalOptVal_le P X (Function.uncurry v) 𝒰 hbdd huStar
        (h𝒰_na uStar huStar))
  obtain ⟨hMartV, hMartv, -⟩ :=
    martingale_valueProcessBig_and_valueProcessLittle_of_isOptimal
      measurable_bernoulliProcess measurable_absRecourseCost
      isLocallyHolderInU_absRecourseCost hB h𝒰_ne h𝒰_na hInt.1
      (fun _ hu ↦ hInt.integrable_eval hu) h𝒰_decomp huStar hOpt_eq
  have hOpt_final : ∫ ω, v (X ω) (uStar (X ω)) ∂P =
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 :=
    isOptimal_of_martingale_valueProcess measurable_bernoulliProcess measurable_absRecourseCost
      isLocallyHolderInU_absRecourseCost hB h𝒰_ne h𝒰_na hInt.1
      (fun _ hu ↦ hInt.integrable_eval hu) le_rfl h𝒰_decomp huStar hMartV hMartv
  have hSubv : ∀ u ∈ 𝒰,
      Submartingale
        (fun t : Fin 2 ↦ valueProcessLittle P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
        (processFiltration X measurable_bernoulliProcess) P :=
    fun u hu ↦ submartingale_valueProcessLittle_of_isTailDecomposable
      measurable_bernoulliProcess measurable_absRecourseCost
      isLocallyHolderInU_absRecourseCost hB h𝒰_ne h𝒰_na hInt.1
      (fun _ hu' ↦ hInt.integrable_eval hu') h𝒰_decomp hu
  have hSubV : ∀ u ∈ 𝒰,
      Submartingale
        (fun t : Fin 2 ↦ valueProcessBig P X v 𝒰 (Nat.lt_succ_iff.mp t.2) (u ∘ X))
        (processFiltration X measurable_bernoulliProcess) P :=
    fun u hu ↦ submartingale_valueProcessBig_of_isTailDecomposable
      measurable_bernoulliProcess measurable_absRecourseCost
      isLocallyHolderInU_absRecourseCost hB h𝒰_ne h𝒰_na hInt.1
      (fun _ hu' ↦ hInt.integrable_eval hu') h𝒰_decomp hu
  exact ⟨hP, measurable_bernoulliProcess, hX_ne, measurable_absRecourseCost,
    isLocallyHolderInU_absRecourseCost, hB, h𝒰_ne, h𝒰_na, h𝒰_decomp, hInt, huStar,
    hSubv, hSubV, hMartV, hMartv, hOpt_final⟩

end SharpnessAndWitness

end

end Papers.arxiv_2102_07464
