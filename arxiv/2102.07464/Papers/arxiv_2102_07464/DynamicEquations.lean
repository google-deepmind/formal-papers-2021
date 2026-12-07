module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_07464.Interchangeability
public import Papers.arxiv_2102_07464.ValueProcessBounds

import Papers.arxiv_2102_07464.ConditionalEssInf

/-!
# Dynamic Equations Connecting Intermediate Value Processes

This module formalizes Section 4.3 (initial value identity Eq. (4.9), Theorem 4.9,
Corollary 4.11, and Remark 4.12) of Paul Dommel and Alois Pichler, *Foundations of Multistage
Stochastic Programming* (`arXiv:2102.07464v2`).

## Main declarations

- **Theorem 4.9 (Eq. (4.12))**:
  `thm8_second_le`, `thm8_second_eq_of_isTailDecomposable`.
- **Initial value relation (Eq. (4.9))**:
  `integral_valueProcessBig_zero_le_multistageFunctionalOptVal`,
  `integral_valueProcessBig_zero_eq_multistageFunctionalOptVal`,
  `stageBigV_zero_eq_multistageFunctionalOptVal`.
- **Corollary 4.11 & Remark 4.12 (Eq. (4.13))**:
  `corDynamic_bigV_le`, `corDynamic_bigV_eq_of_isTailDecomposable`,
  `corDynamic_littleV_le`, `corDynamic_littleV_eq_of_isTailDecomposable` (whose unconditional
  decoupled-tail inequalities align with the pathwise dynamic relations in Remark 4.12).

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Section 4.3):

- Eq. (4.9): `integral_valueProcessBig_zero_le_multistageFunctionalOptVal`,
  `integral_valueProcessBig_zero_eq_multistageFunctionalOptVal`,
  `stageBigV_zero_eq_multistageFunctionalOptVal`.
- Theorem 4.9 (Eq. (4.12)): `thm8_second_le`,
  `thm8_second_eq_of_isTailDecomposable`.
- Corollary 4.11 & Remark 4.12 (Eq. (4.13)):
  `corDynamic_bigV_le`, `corDynamic_bigV_eq_of_isTailDecomposable`, `corDynamic_littleV_le`,
  `corDynamic_littleV_eq_of_isTailDecomposable` (the decoupled-tail inequalities match the
  decoupled stagewise infima in Remark 4.12).

## Implementation notes

`corDynamic_bigV_le` and `corDynamic_littleV_le` formalize the unconditional decoupled-tail
inequalities (matching Remark 4.12), while `corDynamic_bigV_eq_of_isTailDecomposable` and
`corDynamic_littleV_eq_of_isTailDecomposable` establish the literal restricted-prefix equalities
under `IsTailDecomposablePolicySet 𝒰`. Under `IsTailDecomposablePolicySet 𝒰`, glued policies
automatically belong to `𝒰`, so all theorems with `IsTailDecomposablePolicySet 𝒰` (as well as
the initial value theorems at `t = 0`) require only zero-prefix integrability `hInt0` and policy
integrability `hInt_eval` rather than `HasIntegrableStageGluing` (which is retained only for
the non-decomposable inequalities `thm8_second_le`, `corDynamic_bigV_le`, and
`corDynamic_littleV_le`). See `README.md` (`## Formalization Notes`, Notes 4 and 7) and
`DynamicEquationsCounterexamples` for positive witnesses and sharpness counterexamples.
-/

public section

namespace Papers.arxiv_2102_07464

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma exists_tailGlue_snocPrefix {T : ℕ}
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰) {t : ℕ} (ht : t ≤ T)
    {u u' : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) (hu' : u' ∈ 𝒰) :
    ∃ w ∈ 𝒰, (∀ x, strictPrefixVec t ht (w x) = strictPrefixVec t ht (u x)) ∧
      ∀ x, prefixVec t ht (w x) =
        snocPrefix (strictPrefixVec t ht (u x)) (u' x ⟨t, Nat.lt_succ_of_le ht⟩) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · refine ⟨u', hu', fun _ ↦ Subsingleton.elim _ _, fun x ↦ ?_⟩
    ext i; rw [show i = Fin.last 0 from Fin.ext (Nat.lt_one_iff.mp i.2),
      prefixVec_apply, snocPrefix_last]; rfl
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
    have hs : s ≤ T := Nat.le_of_succ_le ht
    let w : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) := tailGluePolicy s hs ∅ u u'
    have hw : w ∈ 𝒰 :=
      h𝒰_decomp.1 s hs ∅ (@MeasurableSet.empty _ (processSigma id s hs)) u hu u' hu'
    refine ⟨w, hw, fun x ↦ ?_, fun x ↦ ?_⟩
    · ext i; dsimp only [w, strictPrefixVec_apply]
      rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
        concatPrefixSuffix_apply_le hs _ _ (Nat.lt_succ_iff.mp i.2), prefixVec_apply]
    · ext i; by_cases hi : i.1 = s + 1
      · have hi_eq : i = Fin.last (s + 1) := Fin.ext hi
        have hgt : s < (⟨(Fin.last (s + 1)).1, by simp [Fin.val_last]; omega⟩ :
            Fin (T + 1)).1 := by simp [Fin.val_last]
        rw [hi_eq, snocPrefix_last, prefixVec_apply]; dsimp only [w]
        rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
          concatPrefixSuffix_apply_gt hs _ _ hgt, suffixVec_apply]
        congr 1; exact Fin.ext (by dsimp [Fin.last]; omega)
      · have hi_lt : i.1 < s + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin (s + 1)).castSucc := rfl
        rw [hi_eq, snocPrefix_castSucc, strictPrefixVec_apply, prefixVec_apply]; dsimp only [w]
        rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
          concatPrefixSuffix_apply_le hs _ _ (Nat.lt_succ_iff.mp hi_lt), prefixVec_apply]; rfl

section DynamicEquations

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X)
  {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ B : ℝ}
  (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ)
  (hB : ∀ x u, B ≤ v x u)
  {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty)
  (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u)

private lemma familyEssInf_ae_eq_familyEssInf_trim {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {B : ℝ} {ℱ : Set (Ω → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_meas : ∀ Z ∈ ℱ, Measurable[m] Z)
    (hℱ_bdd : ∀ Z ∈ ℱ, (fun _ : Ω ↦ B) ≤ᵐ[P] Z) :
    familyEssInf P ℱ =ᵐ[P] familyEssInf (P.trim hm) ℱ := by
  have hℱ_measP : ∀ Z ∈ ℱ, AEMeasurable Z P := fun Z hZ ↦
    ((hℱ_meas Z hZ).mono hm le_rfl).aemeasurable
  have hℱ_measT : ∀ Z ∈ ℱ, AEMeasurable[m] Z (P.trim hm) := fun Z hZ ↦
    (hℱ_meas Z hZ).aemeasurable
  have hℱ_bddP : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ Z ∈ ℱ, L ≤ᵐ[P] Z :=
    ⟨fun _ ↦ B, aemeasurable_const, hℱ_bdd⟩
  have hℱ_bddT : ∃ L : Ω → ℝ, AEMeasurable[m] L (P.trim hm) ∧ ∀ Z ∈ ℱ, L ≤ᵐ[P] Z :=
    ⟨fun _ ↦ B, aemeasurable_const, hℱ_bdd⟩
  refine EventuallyLE.antisymm ?_ ?_
  · obtain ⟨seq, hseq_mem, _, hseq_tend⟩ :=
      exists_seq_runningMin_tendsto_ae_familyEssInf hℱ_ne hℱ_measP hℱ_bddP
    let r : ℕ → Ω → ℝ := fun n ω ↦
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ seq j ω)
    have hr_meas : ∀ n, Measurable[m] (r n) := by
      intro n; induction n with
      | zero =>
        rw [show r 0 = seq 0 from funext fun ω ↦ by simp [r]]
        exact hℱ_meas (seq 0) (hseq_mem 0)
      | succ k ih =>
        have hk : r (k + 1) = fun ω ↦ min (r k ω) (seq (k + 1) ω) := by
          ext ω; dsimp only [r]
          refine le_antisymm (le_min (Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le _
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
            (Finset.inf'_le _ (Finset.self_mem_range_succ (k + 1))))
            (Finset.le_inf' _ _ fun j hj ↦ ?_)
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
          · exact min_le_of_left_le (Finset.inf'_le _ (Finset.mem_range.mpr hlt))
          · exact min_le_right _ _
        rw [hk]; exact ih.min (hℱ_meas (seq (k + 1)) (hseq_mem (k + 1)))
    let f_lim : Ω → ℝ := fun ω ↦ liminf (fun n ↦ r n ω) atTop
    have h_eq_lim : familyEssInf P ℱ =ᵐ[P] f_lim :=
      hseq_tend.mono fun ω hω ↦ hω.liminf_eq.symm
    exact h_eq_lim.le.trans (ae_le_familyEssInf_trim hm hℱ_ne hℱ_measT hℱ_bddT
      (Measurable.liminf hr_meas).aemeasurable fun Z hZ ↦
        h_eq_lim.symm.le.trans (familyEssInf_ae_le hℱ_measP hℱ_bddP hZ))
  · exact ae_le_familyEssInf hℱ_ne hℱ_measP hℱ_bddP
      ((measurable_familyEssInf (P.trim hm) ℱ).mono hm le_rfl).aemeasurable
      (fun Z hZ ↦ familyEssInf_trim_ae_le hm hℱ_measT hℱ_bddT hZ)

include hX hv_meas hv_hold hB h𝒰_ne h𝒰_na

private lemma valueProcessBig_succ_ae_le_condExp_succ
    (hInt : HasIntegrableStageGluing P X v 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u u' : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) (hu' : u' ∈ 𝒰) :
    valueProcessBig P X v 𝒰 ht1 (u ∘ X) ≤ᵐ[P]
      P[fun ω ↦ v (X ω)
        (concatPrefixSuffix (Nat.le_of_succ_le ht1)
          (prefixVec t (Nat.le_of_succ_le ht1) (u (X ω)))
          (suffixVec t (Nat.le_of_succ_le ht1) (u' (X ω)))) |
        processSigma X (t + 1) ht1] := by
  have ht := Nat.le_of_succ_le ht1
  have hm1 := processSigma_le X (t + 1) ht1 hX
  let g : (Fin (t + 2) → ℝ) → (Fin (t + 2) → ℝ) := fun xPre ↦
    snocPrefix (strictPrefixVec (t + 1) ht1 (u (concatPrefixSuffix ht1 xPre 0)))
      (policyStageFun (t + 1) ht1 u' xPre)
  have hg_meas : Measurable g :=
    measurable_snocPrefix.comp
      (((measurable_pi_iff.mpr fun i : Fin (t + 1) ↦
          measurable_pi_apply (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (t + 2))).comp
        ((measurable_prefixVec (t + 1) ht1).comp
          ((h𝒰_na u hu).measurable.comp (measurable_concatPrefixSuffix_left ht1 0)))).prodMk
        (measurable_policyStageFun (h𝒰_na u' hu') (t + 1) ht1))
  have hg_eq (ω : Ω) :
      g (prefixVec (t + 1) ht1 (X ω)) =
        snocPrefix (strictPrefixVec (t + 1) ht1 (u (X ω)))
          (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩) := by
    dsimp only [g]
    rw [policyStageFun_comp_prefixVec (h𝒰_na u' hu') (t + 1) ht1 (X ω)]
    congr 1; ext i
    exact (congrFun (prefixVec_nonanticipative_eq (h𝒰_na u hu) (t + 1) ht1 (X ω))
      ⟨i.1, Nat.lt_succ_of_lt i.2⟩).symm
  have hsub := stageLittleV_comp_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht1 (hInt.1 (t + 1) ht1)
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht1 0 (hInt.1 (t + 1) ht1))
    (fun u'' hu'' ↦ (h𝒰_na u'' hu'').measurable) hg_meas
    (fun u'' hu'' ↦ by
      have heq : (fun ω ↦ v (X ω) (concatPrefixSuffix ht1
          (g (prefixVec (t + 1) ht1 (X ω))) (suffixVec (t + 1) ht1 (u'' (X ω))))) =
          fun ω ↦ v (X ω) (concatPrefixSuffix ht1
            (snocPrefix (strictPrefixVec (t + 1) ht1 (u (X ω)))
              (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))
            (suffixVec (t + 1) ht1 (u'' (X ω)))) := by
        ext ω; rw [hg_eq ω]
      rw [heq]; exact hInt.2.2 (t + 1) ht1 u hu u' hu' u'' hu'')
  have hmem : P[fun ω ↦ v (X ω) (concatPrefixSuffix ht (prefixVec t ht (u (X ω)))
      (suffixVec t ht (u' (X ω)))) | processSigma X (t + 1) ht1] ∈
      {Z | ∃ u'' ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (concatPrefixSuffix ht1
        (g (prefixVec (t + 1) ht1 (X ω))) (suffixVec (t + 1) ht1 (u'' (X ω)))) |
        processSigma X (t + 1) ht1]} := by
    refine ⟨u', hu', ?_⟩
    congr 1; ext ω; rw [hg_eq ω, triple_glue_eq_concat_succ ht1,
      concatPrefixSuffix_prefixVec_suffixVec]
  have hle_inner := familyEssInf_ae_le (μ := P.trim hm1)
    (by rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable.aemeasurable)
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨u'', hu'', rfl⟩
      have hInt_g : Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht1
          (g (prefixVec (t + 1) ht1 (X ω))) (suffixVec (t + 1) ht1 (u'' (X ω))))) P := by
        have heq : (fun ω ↦ v (X ω) (concatPrefixSuffix ht1
            (g (prefixVec (t + 1) ht1 (X ω))) (suffixVec (t + 1) ht1 (u'' (X ω))))) =
            fun ω ↦ v (X ω) (concatPrefixSuffix ht1
              (snocPrefix (strictPrefixVec (t + 1) ht1 (u (X ω)))
                (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))
              (suffixVec (t + 1) ht1 (u'' (X ω)))) := by
          ext ω; rw [hg_eq ω]
        rw [heq]; exact hInt.2.2 (t + 1) ht1 u hu u' hu' u'' hu''
      exact ae_le_trim_condExp_const hm1 hInt_g fun ω ↦ hB _ _⟩
    hmem
  have h1 := thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) hu
  have hg1 := measurable_strictPrefix_policy (X := X) h𝒰_na ht1 hu
  have hmem_outer : (fun ω ↦ stageLittleV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω))
      (g (prefixVec (t + 1) ht1 (X ω)))) ∈
      {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω))
        (snocPrefix (strictPrefixVec (t + 1) ht1 ((u ∘ X) ω))
          (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))} :=
    ⟨u', hu', funext fun ω ↦ by simp [hg_eq ω]⟩
  have hle_outer := familyEssInf_ae_le (μ := P.trim hm1)
    (by rintro _ ⟨w', hw', rfl⟩
        exact (measurable_stageLittleV_snoc_trim (P := P) (v := v) h𝒰_na ht1 hg1 hw').aemeasurable)
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨w', hw', rfl⟩
      exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _)
        hg1 hw'⟩
    hmem_outer
  exact h1.le.trans ((ae_le_of_ae_le_trim hle_outer).trans
    (hsub.le.trans (ae_le_of_ae_le_trim hle_inner)))

/-- **Theorem 4.9 second relation (Eq. (4.12), general inequality)**:
for any feasible nonanticipative policy `u ∈ 𝒰` (`U = u ∘ X`),
$\mathbb{E}[\boldsymbol{V}_{t+1}^U \mid X_{:t}] \le \boldsymbol{v}_t^U$ $P$-a.s. -/
theorem thm8_second_le (hInt : HasIntegrableStageGluing P X v 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    P[valueProcessBig P X v 𝒰 ht1 (u ∘ X) | processSigma X t (Nat.le_of_succ_le ht1)] ≤ᵐ[P]
      valueProcessLittle P X v 𝒰 (Nat.le_of_succ_le ht1) (u ∘ X) := by
  have ht := Nat.le_of_succ_le ht1
  have hm := processSigma_le X t ht hX
  have hm1 := processSigma_le X (t + 1) ht1 hX
  have hsub_le := processSigma_mono X (Nat.le_succ t) ht1
  have hV_int := integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _)
    hu (hInt.integrable_eval hu)
  let 𝒢 : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = P[fun ω ↦ v (X ω)
    (concatPrefixSuffix ht (prefixVec t ht ((u ∘ X) ω)) (suffixVec t ht (u' (X ω)))) |
    processSigma X t ht]}
  have hstep : ∀ Z ∈ 𝒢, P[valueProcessBig P X v 𝒰 ht1 (u ∘ X) | processSigma X t ht] ≤ᵐ[P] Z := by
    rintro _ ⟨u', hu', rfl⟩
    have h1 := condExp_mono (m := processSigma X t ht) hV_int integrable_condExp
      (valueProcessBig_succ_ae_le_condExp_succ hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt ht1 hu hu')
    exact h1.trans (condExp_condExp_of_le hsub_le hm1).le
  have h𝒢_ne : 𝒢.Nonempty := let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩
  have hle_trim := ae_le_familyEssInf (μ := P.trim hm) h𝒢_ne
    (by rintro _ ⟨_, _, rfl⟩
        exact stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨u', hu', rfl⟩
      exact ae_le_trim_condExp_const hm (hInt.2.1 t ht u hu u' hu') fun ω ↦ hB _ _⟩
    (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
    (by
      rintro _ ⟨u', hu', rfl⟩
      exact ae_le_trim_of_aemeasurable hm
        (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
        (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
        (hstep _ ⟨u', hu', rfl⟩))
  have heq := valueProcessLittle_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht (hInt.1 t ht)
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht 0 (hInt.1 t ht))
    (fun u' hu' ↦ (h𝒰_na u' hu').measurable)
    ((h𝒰_na u hu).isNonanticipative_comp X) (hInt.2.1 t ht u hu)
  exact (ae_le_of_ae_le_trim hle_trim).trans heq.symm.le

private lemma familyEssInf_trim_le_stageLittleV_comp
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    {s : ℕ} (hs : s ≤ T) {ℱ : Set (Ω → ℝ)}
    {g : (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ)} (hg_meas : Measurable g)
    (hInt_g : ∀ u'' ∈ 𝒰, Integrable (fun ω ↦ v (X ω)
      (concatPrefixSuffix hs (g (prefixVec s hs (X ω))) (suffixVec s hs (u'' (X ω))))) P)
    (hle : ∀ u'' ∈ 𝒰, familyEssInf (P.trim (processSigma_le X s hs hX)) ℱ ≤ᵐ[P]
      P[fun ω ↦ v (X ω) (concatPrefixSuffix hs (g (prefixVec s hs (X ω)))
        (suffixVec s hs (u'' (X ω)))) | processSigma X s hs]) :
    familyEssInf (P.trim (processSigma_le X s hs hX)) ℱ ≤ᵐ[P]
      fun ω ↦ stageLittleV P X v 𝒰 hs (prefixVec s hs (X ω)) (g (prefixVec s hs (X ω))) := by
  have hm := processSigma_le X s hs hX
  let 𝒢 : Set (Ω → ℝ) := {Z | ∃ u'' ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (concatPrefixSuffix hs
    (g (prefixVec s hs (X ω))) (suffixVec s hs (u'' (X ω)))) | processSigma X s hs]}
  have hsub := stageLittleV_comp_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne hs (hInt0 s hs)
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB hs 0 (hInt0 s hs))
    (fun w hw ↦ (h𝒰_na w hw).measurable) hg_meas hInt_g
  have hle_trim := ae_le_familyEssInf (μ := P.trim hm) (𝒰 := 𝒢)
    (let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩)
    (by rintro _ ⟨_, _, rfl⟩
        exact stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨u'', hu'', rfl⟩
      exact ae_le_trim_condExp_const hm (hInt_g u'' hu'') fun _ ↦ hB _ _⟩
    (measurable_familyEssInf (P.trim hm) ℱ).aemeasurable
    (by
      rintro _ ⟨u'', hu'', rfl⟩
      exact ae_le_trim_of_aemeasurable hm (measurable_familyEssInf (P.trim hm) ℱ).aemeasurable
        stronglyMeasurable_condExp.measurable.aemeasurable (hle u'' hu''))
  exact (ae_le_of_ae_le_trim hle_trim).trans hsub.symm.le

/-- **Theorem 4.9 second relation (Eq. (4.12), equality under
tail-decomposability)**: when `𝒰` is tail-decomposable,
$\mathbb{E}[\boldsymbol{V}_{t+1}^U \mid X_{:t}] = \boldsymbol{v}_t^U$ $P$-a.s. -/
theorem thm8_second_eq_of_isTailDecomposable
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    (hInt_eval : ∀ u' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u' (X ω))) P)
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    P[valueProcessBig P X v 𝒰 ht1 (u ∘ X) | processSigma X t (Nat.le_of_succ_le ht1)] =ᵐ[P]
      valueProcessLittle P X v 𝒰 (Nat.le_of_succ_le ht1) (u ∘ X) := by
  classical
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    hasIntegrableStageGluing_of_isTailDecomposable_of_zero h𝒰_decomp hInt0 hInt_eval
  have ht := Nat.le_of_succ_le ht1
  have hm := processSigma_le X t ht hX
  have hm1 := processSigma_le X (t + 1) ht1 hX
  have hsub_le := processSigma_mono X (Nat.le_succ t) ht1
  let ℱ₁ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = P[fun ω ↦ v (X ω)
    (concatPrefixSuffix ht (prefixVec t ht (u (X ω))) (suffixVec t ht (u' (X ω)))) |
    processSigma X (t + 1) ht1]}
  have hℱ₁_ne : ℱ₁.Nonempty := let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩
  have hℱ₁_meas : ∀ Z ∈ ℱ₁, Measurable[processSigma X (t + 1) ht1] Z := by
    rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable
  have hℱ₁_measP : ∀ Z ∈ ℱ₁, AEMeasurable Z P := fun Z hZ ↦
    ((hℱ₁_meas Z hZ).mono hm1 le_rfl).aemeasurable
  have hℱ₁_int : ∀ Z ∈ ℱ₁, Integrable Z P := by
    rintro _ ⟨_, _, rfl⟩; exact integrable_condExp
  have hℱ₁_bdd_all : ∀ Z ∈ ℱ₁, (fun _ : Ω ↦ B) ≤ᵐ[P] Z := by
    rintro _ ⟨u', hu', rfl⟩
    have h1 := condExp_mono (m := processSigma X (t + 1) ht1) (integrable_const B)
      (hInt.2.1 t ht u hu u' hu') (ae_of_all _ fun ω ↦ hB _ _)
    rwa [condExp_const hm1 B] at h1
  have hℱ₁_bddP : ∃ L : Ω → ℝ, Integrable L P ∧ ∀ Z ∈ ℱ₁, L ≤ᵐ[P] Z :=
    ⟨fun _ ↦ B, integrable_const B, hℱ₁_bdd_all⟩
  have hg1 := measurable_strictPrefix_policy (X := X) h𝒰_na ht1 hu
  have hV_ge_ess : familyEssInf P ℱ₁ ≤ᵐ[P] valueProcessBig P X v 𝒰 ht1 (u ∘ X) := by
    have heq := thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) hu
    let 𝒢₁ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht1
      (prefixVec (t + 1) ht1 (X ω)) (snocPrefix (strictPrefixVec (t + 1) ht1 ((u ∘ X) ω))
        (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))}
    have hle_trim := ae_le_familyEssInf (μ := P.trim hm1) (𝒰 := 𝒢₁)
      (let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩)
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na ht1 hg1 hu').aemeasurable)
      ⟨fun _ ↦ B, aemeasurable_const, by
        rintro _ ⟨u', hu', rfl⟩
        exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _)
          hg1 hu'⟩
      (measurable_familyEssInf (P.trim hm1) ℱ₁).aemeasurable
      (by
        rintro _ ⟨u', hu', rfl⟩
        let g : (Fin (t + 2) → ℝ) → (Fin (t + 2) → ℝ) := fun xPre ↦
          snocPrefix (strictPrefixVec (t + 1) ht1 (u (concatPrefixSuffix ht1 xPre 0)))
            (policyStageFun (t + 1) ht1 u' xPre)
        have hg_meas : Measurable g := measurable_snocPrefix.comp
          (((measurable_strictPrefixVec (t + 1) ht1).comp
            ((h𝒰_na u hu).measurable.comp (measurable_concatPrefixSuffix_left ht1 0))).prodMk
            (measurable_policyStageFun (h𝒰_na u' hu') (t + 1) ht1))
        have hg_eq (ω : Ω) : g (prefixVec (t + 1) ht1 (X ω)) =
            snocPrefix (strictPrefixVec (t + 1) ht1 ((u ∘ X) ω))
              (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩) := by
          dsimp only [g]; rw [policyStageFun_comp_prefixVec (h𝒰_na u' hu') (t + 1) ht1 (X ω)]
          congr 1; ext i
          exact (congrFun (prefixVec_nonanticipative_eq (h𝒰_na u hu) (t + 1) ht1 (X ω))
            ⟨i.1, Nat.lt_succ_of_lt i.2⟩).symm
        have h_ge_v := familyEssInf_trim_le_stageLittleV_comp hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
          hInt.1 ht1 hg_meas
          (fun u'' hu'' ↦ by
            simpa only [hg_eq, Function.comp_apply] using hInt.2.2 (t + 1) ht1 u hu u' hu' u'' hu'')
          (fun u'' hu'' ↦ by
            let w' := tailGluePolicy (t + 1) ht1 ∅ u' u''
            have hw' : w' ∈ 𝒰 := h𝒰_decomp.1 (t + 1) ht1 ∅
              (@MeasurableSet.empty _ (processSigma id (t + 1) ht1)) u' hu' u'' hu''
            have heq_ce : P[fun ω ↦ v (X ω) (concatPrefixSuffix ht (prefixVec t ht (u (X ω)))
                (suffixVec t ht (w' (X ω)))) | processSigma X (t + 1) ht1] =
                P[fun ω ↦ v (X ω) (concatPrefixSuffix ht1 (g (prefixVec (t + 1) ht1 (X ω)))
                  (suffixVec (t + 1) ht1 (u'' (X ω)))) | processSigma X (t + 1) ht1] := by
              congr 1; ext ω; rw [hg_eq ω, Function.comp_apply, triple_glue_eq_concat_succ ht1]
              dsimp only [w']; rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _)]
            rw [← heq_ce]
            exact familyEssInf_trim_ae_le hm1 (𝒰 := ℱ₁)
              (fun Z hZ ↦ (hℱ₁_meas Z hZ).aemeasurable)
              ⟨fun _ ↦ B, aemeasurable_const, hℱ₁_bdd_all⟩ ⟨w', hw', rfl⟩)
        refine ae_le_trim_of_aemeasurable hm1
          (measurable_familyEssInf (P.trim hm1) ℱ₁).aemeasurable
          (measurable_stageLittleV_snoc_trim h𝒰_na ht1 hg1 hu').aemeasurable ?_
        simpa only [hg_eq] using h_ge_v)
    exact (familyEssInf_ae_eq_familyEssInf_trim hm1 hℱ₁_ne hℱ₁_meas hℱ₁_bdd_all).le.trans
      ((ae_le_of_ae_le_trim hle_trim).trans heq.symm.le)
  have hdir : ∀ f₁ ∈ ℱ₁, ∀ f₂ ∈ ℱ₁, ∃ f₃ ∈ ℱ₁, f₃ ≤ᵐ[P] fun ω ↦ min (f₁ ω) (f₂ ω) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    let F₁ : Ω → ℝ := fun ω ↦
      v (X ω) (concatPrefixSuffix ht (prefixVec t ht (u (X ω))) (suffixVec t ht (u₁ (X ω))))
    let F₂ : Ω → ℝ := fun ω ↦
      v (X ω) (concatPrefixSuffix ht (prefixVec t ht (u (X ω))) (suffixVec t ht (u₂ (X ω))))
    let A : Set Ω :=
      {ω | P[F₁ | processSigma X (t + 1) ht1] ω ≤ P[F₂ | processSigma X (t + 1) ht1] ω}
    have hAm : MeasurableSet[processSigma X (t + 1) ht1] A :=
      measurableSet_le stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable
    let w₁ := tailGluePolicy t ht ∅ u u₁
    let w₂ := tailGluePolicy t ht ∅ u u₂
    have hw₁ : w₁ ∈ 𝒰 :=
      h𝒰_decomp.1 t ht ∅ (@MeasurableSet.empty _ (processSigma id t ht)) u hu u₁ hu₁
    have hw₂ : w₂ ∈ 𝒰 :=
      h𝒰_decomp.1 t ht ∅ (@MeasurableSet.empty _ (processSigma id t ht)) u hu u₂ hu₂
    have hpre_w : ∀ x, strictPrefixVec (t + 1) ht1 (w₁ x) = strictPrefixVec (t + 1) ht1 (w₂ x) := by
      intro x; ext i; dsimp only [w₁, w₂, strictPrefixVec_apply]
      rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
        tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
        concatPrefixSuffix_apply_le ht _ _ (Nat.lt_succ_iff.mp i.2),
        concatPrefixSuffix_apply_le ht _ _ (Nat.lt_succ_iff.mp i.2)]
    obtain ⟨u₃, hu₃, hA1, hA2⟩ :=
      h𝒰_decomp.exists_piecewise_comp_of_strictPrefix_eq X ht1 hAm hw₁ hw₂ hpre_w
    have hF3_eq : (fun ω ↦ v (X ω) (concatPrefixSuffix ht (prefixVec t ht (u (X ω)))
        (suffixVec t ht (u₃ (X ω))))) = A.piecewise F₁ F₂ := by
      ext ω; by_cases hω : ω ∈ A
      · simp only [Set.piecewise_eq_of_mem _ _ _ hω, F₁]; congr 2; rw [hA1 ω hω]; dsimp only [w₁]
        rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
          suffixVec_concatPrefixSuffix]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ hω, F₂]; congr 2; rw [hA2 ω hω]; dsimp only [w₂]
        rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
          suffixVec_concatPrefixSuffix]
    have hce_piece := condExp_piecewise_ae hm1 hAm (hInt.2.1 t ht u hu u₁ hu₁)
      (hInt.2.1 t ht u hu u₂ hu₂)
    refine ⟨_, ⟨u₃, hu₃, rfl⟩, ?_⟩
    rw [show (fun ω ↦ v (X ω) (concatPrefixSuffix ht (prefixVec t ht (u (X ω)))
      (suffixVec t ht (u₃ (X ω))))) = A.piecewise F₁ F₂ from hF3_eq]
    filter_upwards [hce_piece] with ω hω; rw [hω]
    by_cases hωA : ω ∈ A
    · simp only [Set.piecewise_eq_of_mem _ _ _ hωA]; exact le_min le_rfl hωA
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hωA]; exact le_min (le_of_not_ge hωA) le_rfl
  have h_inter := condExp_familyEssInf_eq_of_downwardDirected_ae P hm hℱ₁_ne hℱ₁_int hℱ₁_bddP hdir
  have h_ess_int : Integrable (familyEssInf P ℱ₁) P := by
    obtain ⟨u₀, hu₀⟩ := h𝒰_ne
    refine integrable_of_ae_le_between (measurable_familyEssInf P ℱ₁).aestronglyMeasurable
      (integrable_condExp : Integrable P[fun ω ↦ v (X ω)
        (concatPrefixSuffix ht (prefixVec t ht (u (X ω))) (suffixVec t ht (u₀ (X ω)))) |
        processSigma X (t + 1) ht1] P)
      (ae_le_familyEssInf hℱ₁_ne hℱ₁_measP ⟨fun _ ↦ B, aemeasurable_const, hℱ₁_bdd_all⟩
        aemeasurable_const hℱ₁_bdd_all)
      (familyEssInf_ae_le hℱ₁_measP ⟨fun _ ↦ B, aemeasurable_const, hℱ₁_bdd_all⟩ ⟨u₀, hu₀, rfl⟩)
  have hV_int := integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _)
    hu (hInt.integrable_eval hu)
  have h_ce_mono := condExp_mono (m := processSigma X t ht) h_ess_int hV_int hV_ge_ess
  let 𝒢₀ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = P[fun ω ↦ v (X ω)
    (concatPrefixSuffix ht (prefixVec t ht (u (X ω))) (suffixVec t ht (u' (X ω)))) |
    processSigma X t ht]}
  have h𝒢₀_bddTrim : ∃ L : Ω → ℝ, AEMeasurable L (P.trim hm) ∧ ∀ Z ∈ 𝒢₀, L ≤ᵐ[P.trim hm] Z :=
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨u', hu', rfl⟩
      exact ae_le_trim_condExp_const hm (hInt.2.1 t ht u hu u' hu') fun ω ↦ hB _ _⟩
  have h𝒢₀_le_img : familyEssInf (P.trim hm) 𝒢₀ ≤ᵐ[P]
      familyEssInf (P.trim hm) ((fun Z ↦ P[Z | processSigma X t ht]) '' ℱ₁) := by
    have htower (u' : (Fin (T + 1) → ℝ) → Fin (T + 1) → ℝ) :=
      condExp_condExp_of_le (μ := P) hsub_le hm1
        (f := fun ω ↦ v (X ω) (concatPrefixSuffix ht (prefixVec t ht (u (X ω)))
          (suffixVec t ht (u' (X ω)))))
    refine ae_le_of_ae_le_trim (ae_le_familyEssInf (μ := P.trim hm) (hℱ₁_ne.image _)
      (by rintro _ ⟨_, _, rfl⟩
          exact stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
      ⟨fun _ ↦ B, aemeasurable_const, by
        rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
        have hb := ae_le_trim_condExp_const hm (hInt.2.1 t ht u hu u' hu') fun ω ↦ hB _ _
        exact ae_le_trim_of_aemeasurable hm aemeasurable_const
          (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
          ((ae_le_of_ae_le_trim hb).trans (htower u').symm.le)⟩
      (measurable_familyEssInf (P.trim hm) 𝒢₀).aemeasurable
      (by
        rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
        refine ae_le_trim_of_aemeasurable hm (measurable_familyEssInf (P.trim hm) 𝒢₀).aemeasurable
          (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm)) ?_
        exact (ae_le_of_ae_le_trim (familyEssInf_ae_le
          (by rintro _ ⟨_, _, rfl⟩
              exact stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
          h𝒢₀_bddTrim ⟨u', hu', rfl⟩)).trans (htower u').symm.le))
  have heq_v := valueProcessLittle_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht (hInt.1 t ht)
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht 0 (hInt.1 t ht))
    (fun u' hu' ↦ (h𝒰_na u' hu').measurable)
    ((h𝒰_na u hu).isNonanticipative_comp X) (hInt.2.1 t ht u hu)
  have h_ge : valueProcessLittle P X v 𝒰 ht (u ∘ X) ≤ᵐ[P]
      P[valueProcessBig P X v 𝒰 ht1 (u ∘ X) | processSigma X t ht] :=
    heq_v.le.trans (h𝒢₀_le_img.trans (h_inter.symm.le.trans h_ce_mono))
  exact EventuallyLE.antisymm
    (thm8_second_le hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt ht1 hu) h_ge

/-- **Unconditional initial value inequality (Eq. (4.9))**: for any feasible policy
`u ∈ 𝒰` (`U = u ∘ X`), the expected initial value $\mathbb{E}[\boldsymbol{V}_0^U]$ is at most
`multistageFunctionalOptVal P X (Function.uncurry v) 𝒰`. -/
theorem integral_valueProcessBig_zero_le_multistageFunctionalOptVal
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    (hInt_eval : ∀ u' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u' (X ω))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P ≤
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 := by
  refine le_multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 ⟨u, hu, h𝒰_na u hu⟩ ?_
  intro u' hu' _
  have heq_u' : valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) =
      valueProcessBig P X v 𝒰 (Nat.zero_le T) (u' ∘ X) := by
    ext ω; simp only [valueProcessBig_def]; congr 1; exact Subsingleton.elim _ _
  have hV0_le_ce : valueProcessBig P X v 𝒰 (Nat.zero_le T) (u' ∘ X) ≤ᵐ[P]
      P[fun ω ↦ v (X ω) (u' (X ω)) | processSigma X 0 (Nat.zero_le T)] :=
    (valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
      (Nat.zero_le T) (hInt0 _ _) hu').trans
      (valueProcessLittle_ae_le_condExp hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
        (Nat.zero_le T) (hInt0 _ _) hu' (hInt_eval u' hu'))
  have h_int_le := integral_mono_ae
    (integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
      (Nat.zero_le T) (hInt0 _ _) hu' (hInt_eval u' hu'))
    integrable_condExp hV0_le_ce
  rw [integral_condExp (processSigma_le X 0 (Nat.zero_le T) hX)] at h_int_le
  change ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P ≤ ∫ ω, v (X ω) (u' (X ω)) ∂P
  rwa [heq_u']

/-- **Initial value identity (Eq. (4.9))**: when `𝒰` is tail-decomposable, the expected
initial value $\mathbb{E}[\boldsymbol{V}_0^U]$ equals the optimal value
`multistageFunctionalOptVal P X (Function.uncurry v) 𝒰` of the multistage problem. -/
theorem integral_valueProcessBig_zero_eq_multistageFunctionalOptVal
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    (hInt_eval : ∀ u' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u' (X ω))) P)
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P =
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 := by
  classical
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    hasIntegrableStageGluing_of_isTailDecomposable_of_zero h𝒰_decomp hInt0 hInt_eval
  have hm0 := processSigma_le X 0 (Nat.zero_le T) hX
  let ℱ₀ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (u' (X ω)) |
    processSigma X 0 (Nat.zero_le T)]}
  have hℱ₀_ne : ℱ₀.Nonempty := let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩
  have hℱ₀_meas : ∀ Z ∈ ℱ₀, Measurable[processSigma X 0 (Nat.zero_le T)] Z := by
    rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable
  have hℱ₀_measP : ∀ Z ∈ ℱ₀, AEMeasurable Z P := fun Z hZ ↦
    ((hℱ₀_meas Z hZ).mono hm0 le_rfl).aemeasurable
  have hℱ₀_int : ∀ Z ∈ ℱ₀, Integrable Z P := by
    rintro _ ⟨_, _, rfl⟩; exact integrable_condExp
  have hℱ₀_bdd_all : ∀ Z ∈ ℱ₀, (fun _ : Ω ↦ B) ≤ᵐ[P] Z := by
    rintro _ ⟨u', hu', rfl⟩
    have h1 := condExp_mono (m := processSigma X 0 (Nat.zero_le T)) (integrable_const B)
      (by simpa [concatPrefixSuffix_prefixVec_suffixVec] using
        hInt.2.1 0 (Nat.zero_le T) u' hu' u' hu') (ae_of_all _ fun ω ↦ hB _ _)
    rwa [condExp_const hm0 B] at h1
  have hℱ₀_bddP : ∃ L : Ω → ℝ, Integrable L P ∧ ∀ Z ∈ ℱ₀, L ≤ᵐ[P] Z :=
    ⟨fun _ ↦ B, integrable_const B, hℱ₀_bdd_all⟩
  have hV0_le_u' : ∀ u' ∈ 𝒰,
      valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ≤ᵐ[P]
        P[fun ω ↦ v (X ω) (u' (X ω)) | processSigma X 0 (Nat.zero_le T)] := by
    intro u' hu'
    have heq_u' : valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) =
        valueProcessBig P X v 𝒰 (Nat.zero_le T) (u' ∘ X) := by
      ext ω; simp only [valueProcessBig_def]; congr 1; exact Subsingleton.elim _ _
    rw [heq_u']
    exact (valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
      (Nat.zero_le T) (hInt.1 _ _) hu').trans
      (valueProcessLittle_ae_le_condExp hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
        (Nat.zero_le T) (hInt.1 _ _) hu' (hInt.integrable_eval hu'))
  have hV0_le_ess : valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ≤ᵐ[P] familyEssInf P ℱ₀ :=
    ae_le_familyEssInf hℱ₀_ne hℱ₀_measP ⟨fun _ ↦ B, aemeasurable_const, hℱ₀_bdd_all⟩
      ((measurable_valueProcessBig P X v 𝒰 (Nat.zero_le T)
        ((h𝒰_na u hu).isNonanticipative_comp X)).mono hm0 le_rfl).aemeasurable
      (by rintro _ ⟨u', hu', rfl⟩; exact hV0_le_u' u' hu')
  have hg0 := measurable_strictPrefix_policy (X := X) h𝒰_na (Nat.zero_le T) hu
  have hV0_ge_ess : familyEssInf P ℱ₀ ≤ᵐ[P] valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) := by
    have heq1 := thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na (Nat.zero_le T) (hInt.1 _ _) hu
    let 𝒢₀ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 (Nat.zero_le T)
      (prefixVec 0 (Nat.zero_le T) (X ω)) (snocPrefix (strictPrefixVec 0 (Nat.zero_le T)
        ((u ∘ X) ω)) (u' (X ω) ⟨0, Nat.zero_lt_succ T⟩))}
    have hle_trim := ae_le_familyEssInf (μ := P.trim hm0) (𝒰 := 𝒢₀)
      (let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩)
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na (Nat.zero_le T) hg0 hu').aemeasurable)
      ⟨fun _ ↦ B, aemeasurable_const, by
        rintro _ ⟨u', hu', rfl⟩
        exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
          (Nat.zero_le T) (hInt.1 _ _) hg0 hu'⟩
      (measurable_familyEssInf (P.trim hm0) ℱ₀).aemeasurable
      (by
        rintro _ ⟨u', hu', rfl⟩
        let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
          fun xPre ↦ snocPrefix 0 (policyStageFun 0 (Nat.zero_le T) u' xPre)
        have hg_meas : Measurable g := measurable_snocPrefix.comp
          (measurable_const.prodMk (measurable_policyStageFun (h𝒰_na u' hu') 0 (Nat.zero_le T)))
        have hg_eq (ω : Ω) :
            g (prefixVec 0 (Nat.zero_le T) (X ω)) = prefixVec 0 (Nat.zero_le T) (u' (X ω)) := by
          ext i; rw [show i = Fin.last 0 from Fin.ext (Nat.lt_one_iff.mp i.2)]; dsimp only [g]
          rw [snocPrefix_last, policyStageFun_comp_prefixVec (h𝒰_na u' hu'), prefixVec_apply]; rfl
        have h_ge_v := familyEssInf_trim_le_stageLittleV_comp hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
          hInt.1 (Nat.zero_le T) hg_meas
          (fun u'' hu'' ↦ by
            simpa only [hg_eq, Function.comp_apply] using
              hInt.2.1 0 (Nat.zero_le T) u' hu' u'' hu'')
          (fun u'' hu'' ↦ by
            let w' := tailGluePolicy 0 (Nat.zero_le T) ∅ u' u''
            have hw' : w' ∈ 𝒰 := h𝒰_decomp.1 0 (Nat.zero_le T) ∅
              (@MeasurableSet.empty _ (processSigma id 0 (Nat.zero_le T))) u' hu' u'' hu''
            have heq_ce : P[fun ω ↦ v (X ω) (w' (X ω)) | processSigma X 0 (Nat.zero_le T)] =
                P[fun ω ↦ v (X ω) (concatPrefixSuffix (Nat.zero_le T)
                  (g (prefixVec 0 (Nat.zero_le T) (X ω))) (suffixVec 0 (Nat.zero_le T)
                    (u'' (X ω)))) | processSigma X 0 (Nat.zero_le T)] := by
              congr 1; ext ω; rw [hg_eq ω]; dsimp only [w']
              rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _)]
            rw [← heq_ce]
            exact familyEssInf_trim_ae_le hm0 (𝒰 := ℱ₀)
              (fun Z hZ ↦ (hℱ₀_meas Z hZ).aemeasurable)
              ⟨fun _ ↦ B, aemeasurable_const, hℱ₀_bdd_all⟩ ⟨w', hw', rfl⟩)
        have hsnoc_eq (ω : Ω) : snocPrefix (strictPrefixVec 0 (Nat.zero_le T) ((u ∘ X) ω))
            (u' (X ω) ⟨0, Nat.zero_lt_succ T⟩) = g (prefixVec 0 (Nat.zero_le T) (X ω)) := by
          ext i; rw [show i = Fin.last 0 from Fin.ext (Nat.lt_one_iff.mp i.2)]; dsimp only [g]
          rw [snocPrefix_last, snocPrefix_last, policyStageFun_comp_prefixVec (h𝒰_na u' hu')]
        refine ae_le_trim_of_aemeasurable hm0
          (measurable_familyEssInf (P.trim hm0) ℱ₀).aemeasurable
          (measurable_stageLittleV_snoc_trim h𝒰_na (Nat.zero_le T) hg0 hu').aemeasurable ?_
        simpa only [hsnoc_eq] using h_ge_v)
    exact (familyEssInf_ae_eq_familyEssInf_trim hm0 hℱ₀_ne hℱ₀_meas hℱ₀_bdd_all).le.trans
      ((ae_le_of_ae_le_trim hle_trim).trans heq1.symm.le)
  have hV0_eq : valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) =ᵐ[P] familyEssInf P ℱ₀ :=
    EventuallyLE.antisymm hV0_le_ess hV0_ge_ess
  have hdir : ∀ f₁ ∈ ℱ₀, ∀ f₂ ∈ ℱ₀, ∃ f₃ ∈ ℱ₀, f₃ ≤ᵐ[P] fun ω ↦ min (f₁ ω) (f₂ ω) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    let F₁ : Ω → ℝ := fun ω ↦ v (X ω) (u₁ (X ω))
    let F₂ : Ω → ℝ := fun ω ↦ v (X ω) (u₂ (X ω))
    let A : Set Ω := {ω | P[F₁ | processSigma X 0 (Nat.zero_le T)] ω ≤
      P[F₂ | processSigma X 0 (Nat.zero_le T)] ω}
    have hAm : MeasurableSet[processSigma X 0 (Nat.zero_le T)] A :=
      measurableSet_le stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable
    obtain ⟨u₃, hu₃, hA1, hA2⟩ :=
      h𝒰_decomp.exists_piecewise_comp_of_strictPrefix_eq X (Nat.zero_le T) hAm hu₁ hu₂
        (fun _ ↦ Subsingleton.elim _ _)
    have hF3_eq : (fun ω ↦ v (X ω) (u₃ (X ω))) = A.piecewise F₁ F₂ := by
      ext ω; by_cases hω : ω ∈ A
      · simp only [Set.piecewise_eq_of_mem _ _ _ hω, F₁, hA1 ω hω]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ hω, F₂, hA2 ω hω]
    have hF1_int : Integrable F₁ P := by
      simpa [F₁, concatPrefixSuffix_prefixVec_suffixVec] using
        hInt.2.1 0 (Nat.zero_le T) u₁ hu₁ u₁ hu₁
    have hF2_int : Integrable F₂ P := by
      simpa [F₂, concatPrefixSuffix_prefixVec_suffixVec] using
        hInt.2.1 0 (Nat.zero_le T) u₂ hu₂ u₂ hu₂
    have hce_piece := condExp_piecewise_ae hm0 hAm hF1_int hF2_int
    refine ⟨_, ⟨u₃, hu₃, rfl⟩, ?_⟩
    rw [show (fun ω ↦ v (X ω) (u₃ (X ω))) = A.piecewise F₁ F₂ from hF3_eq]
    filter_upwards [hce_piece] with ω hω; rw [hω]
    by_cases hωA : ω ∈ A
    · simp only [Set.piecewise_eq_of_mem _ _ _ hωA]; exact le_min le_rfl hωA
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hωA]; exact le_min (le_of_not_ge hωA) le_rfl
  have h_bot := condExp_familyEssInf_eq_of_downwardDirected_ae P bot_le hℱ₀_ne hℱ₀_int hℱ₀_bddP hdir
  have h_int_eq : ∫ ω, valueProcessBig P X v 𝒰 (Nat.zero_le T) (u ∘ X) ω ∂P =
      ∫ ω, familyEssInf (P.trim bot_le) ((fun Z ↦ P[Z | ⊥]) '' ℱ₀) ω ∂P := by
    rw [integral_congr_ae hV0_eq, ← integral_condExp bot_le, integral_congr_ae h_bot]
  let 𝒢 := (fun Z ↦ P[Z | ⊥]) '' ℱ₀
  have h𝒢_const : ∀ u' ∈ 𝒰,
      P[P[fun ω ↦ v (X ω) (u' (X ω)) | processSigma X 0 (Nat.zero_le T)] | ⊥] =ᵐ[P]
        fun _ ↦ ∫ ω, v (X ω) (u' (X ω)) ∂P := by
    intro u' hu'
    refine (condExp_condExp_of_le (f := fun ω ↦ v (X ω) (u' (X ω))) bot_le hm0).trans ?_
    obtain ⟨c, hc⟩ := eq_const_of_measurable_bot
      (stronglyMeasurable_condExp (μ := P) (m := ⊥)
        (f := fun ω ↦ v (X ω) (u' (X ω)))).measurable
    have hc_val : c = ∫ ω, v (X ω) (u' (X ω)) ∂P := by
      have h1 : ∫ ω, P[fun ω' ↦ v (X ω') (u' (X ω')) | ⊥] ω ∂P = c := by simp [hc]
      rw [← h1, integral_condExp bot_le]
    exact ae_of_all _ fun ω ↦ by rw [congrFun hc ω, hc_val]
  have hB_le : ∀ u' ∈ 𝒰, B ≤ ∫ ω, v (X ω) (u' (X ω)) ∂P := fun u' hu' ↦ by
    have h1 := integral_mono (integrable_const B)
      (by simpa [concatPrefixSuffix_prefixVec_suffixVec] using
        hInt.2.1 0 (Nat.zero_le T) u' hu' u' hu') (fun ω ↦ hB _ _)
    rw [integral_const, probReal_univ, one_smul] at h1; exact h1
  have h𝒢_bddTrim : ∃ L : Ω → ℝ, AEMeasurable L (P.trim bot_le) ∧
      ∀ G ∈ 𝒢, L ≤ᵐ[P.trim bot_le] G :=
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
      refine ae_le_trim_of_aemeasurable bot_le aemeasurable_const
        (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim bot_le)) ?_
      filter_upwards [h𝒢_const u' hu'] with ω hω
      rw [hω]; exact hB_le u' hu'⟩
  have hbot_eq : ∀ ω, familyEssInf (P.trim bot_le) 𝒢 ω =
      sInf ((fun u' ↦ ∫ ω', v (X ω') (u' (X ω')) ∂P) '' 𝒰) := by
    have hbot := bot_familyLowerEnvelope_eq_const_sInf_essInf P (hℱ₀_ne.image _)
      ⟨B, by
        rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
        filter_upwards [h𝒢_const u' hu'] with ω hω
        rw [hω]; exact hB_le u' hu'⟩
      (measurable_familyEssInf (P.trim bot_le) 𝒢)
      (fun G hG ↦ ae_le_of_ae_le_trim (familyEssInf_ae_le
        (by rintro _ ⟨_, _, rfl⟩
            exact stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim bot_le))
        h𝒢_bddTrim hG))
      (fun Z hZ hZG ↦ by
        obtain ⟨z, rfl⟩ := eq_const_of_measurable_bot hZ
        refine ae_le_of_ae_le_trim (ae_le_familyEssInf (μ := P.trim bot_le) (hℱ₀_ne.image _)
          (by rintro _ ⟨_, _, rfl⟩
              exact stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim bot_le))
          h𝒢_bddTrim aemeasurable_const ?_)
        rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
        have hz_le : z ≤ ∫ ω', v (X ω') (u' (X ω')) ∂P := by
          have h := hZG _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩; dsimp only at h
          have hint1 := integral_mono_ae (integrable_const z) integrable_condExp h
          rw [integral_congr_ae (h𝒢_const u' hu')] at hint1; simpa using hint1
        exact ae_le_trim_of_aemeasurable bot_le aemeasurable_const
          (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim bot_le))
          (EventuallyLE.trans (ae_of_all _ fun _ ↦ hz_le) (h𝒢_const u' hu').symm.le))
    intro ω; rw [hbot ω]; congr 1; ext r; constructor
    · rintro ⟨_, ⟨_, ⟨u', hu', rfl⟩, rfl⟩, rfl⟩; dsimp only
      rw [essInf_congr_ae (h𝒢_const u' hu'), essInf_const _ (NeZero.ne P)]; exact ⟨u', hu', rfl⟩
    · rintro ⟨u', hu', rfl⟩; refine ⟨_, ⟨_, ⟨u', hu', rfl⟩, rfl⟩, ?_⟩; dsimp only
      rw [essInf_congr_ae (h𝒢_const u' hu'), essInf_const _ (NeZero.ne P)]
  rw [h_int_eq, integral_congr_ae (ae_of_all _ hbot_eq), integral_const]
  simp only [probReal_univ, one_smul, multistageFunctionalOptVal_def]
  congr 1; ext r; constructor
  · rintro ⟨u', hu', rfl⟩; exact ⟨u', ⟨hu', h𝒰_na u' hu'⟩, rfl⟩
  · rintro ⟨u', ⟨hu', _⟩, rfl⟩; exact ⟨u', hu', rfl⟩

/-- **Pointwise initial value identity (Eq. (4.9))**: when `𝒰` is tail-decomposable and
`X₀ = x₀` almost surely, the stage-`0` value function `V₀(x₀)` equals the optimal value
`multistageFunctionalOptVal P X (Function.uncurry v) 𝒰` of the multistage problem. -/
theorem stageBigV_zero_eq_multistageFunctionalOptVal
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    (hInt_eval : ∀ u' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u' (X ω))) P)
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    {x₀ : ℝ} (hX₀ : ∀ᵐ ω ∂P, X ω 0 = x₀) :
    stageBigV P X v 𝒰 (Nat.zero_le T) (fun _ ↦ x₀) 0 =
      multistageFunctionalOptVal P X (Function.uncurry v) 𝒰 := by
  have ⟨u₀, hu₀⟩ := h𝒰_ne
  rw [← integral_valueProcessBig_zero_eq_multistageFunctionalOptVal hX hv_meas hv_hold hB
    h𝒰_ne h𝒰_na hInt0 hInt_eval h𝒰_decomp hu₀]
  have hae : valueProcessBig P X v 𝒰 (Nat.zero_le T) (u₀ ∘ X) =ᵐ[P]
      fun _ ↦ stageBigV P X v 𝒰 (Nat.zero_le T) (fun _ ↦ x₀) 0 := by
    filter_upwards [hX₀] with ω hω
    simp only [valueProcessBig_def]
    congr 1
    · ext i; fin_cases i; exact hω
    · exact Subsingleton.elim _ _
  rw [integral_congr_ae hae, integral_const]
  simp

private lemma stageLittleV_comp_ae_le_condExp
    (hInt0_all : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    {s : ℕ} (hs : s ≤ T)
    {g : (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ)} (hg_meas : Measurable g)
    {u'' : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu'' : u'' ∈ 𝒰)
    (hInt_g : Integrable (fun ω ↦ v (X ω)
      (concatPrefixSuffix hs (g (prefixVec s hs (X ω))) (suffixVec s hs (u'' (X ω))))) P) :
    (fun ω ↦ stageLittleV P X v 𝒰 hs (prefixVec s hs (X ω)) (g (prefixVec s hs (X ω)))) ≤ᵐ[P]
      P[fun ω ↦ v (X ω) (concatPrefixSuffix hs (g (prefixVec s hs (X ω)))
        (suffixVec s hs (u'' (X ω)))) | processSigma X s hs] := by
  have hm_s := processSigma_le X s hs hX
  have h𝒰_meas : ∀ w ∈ 𝒰, Measurable w := fun w hw ↦ (h𝒰_na w hw).measurable
  have hInt0 := hInt0_all s hs
  have hL0 := exists_lowerBound_stageCondExpFun_of_bddBelow hX hB hs 0 hInt0
  let L : Ω → ℝ :=
    fun ω ↦ stageLittleV P X v 𝒰 hs (prefixVec s hs (X ω)) (g (prefixVec s hs (X ω)))
  let F : Ω → ℝ := fun ω ↦ v (X ω)
    (concatPrefixSuffix hs (g (prefixVec s hs (X ω))) (suffixVec s hs (u'' (X ω))))
  let R : Ω → ℝ := P[F | processSigma X s hs]
  have hL_meas : Measurable[processSigma X s hs] L :=
    ((measurable_stageLittleV P X v 𝒰 hs).comp (measurable_id.prodMk hg_meas)).comp
      ((isNonanticipative_self X).prefix_measurable s hs)
  have hR_meas : Measurable[processSigma X s hs] R := stronglyMeasurable_condExp.measurable
  have hae_hold_P := ae_comp_prefixVec_of_ae_prefixLaw hX hs
    (ae_forall_localHolder_stageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas hs hInt0 hL0)
  have hae_bdd_P := ae_comp_prefixVec_of_ae_prefixLaw hX hs
    (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne h𝒰_meas hs hInt0 hv_hold hB)
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat (Fin (s + 1) → ℚ)
  have hstep (k : ℕ) : ∀ᵐ ω ∂P, L ω ≤ R ω + 2 * C * (min δ (1 / ((k : ℝ) + 1))) ^ α := by
    let ε : ℝ := min δ (1 / ((k : ℝ) + 1))
    have hε_pos : 0 < ε := lt_min hv_hold.2.2.1 (by positivity)
    have hε_le : ε ≤ δ := min_le_left _ _
    let A : ℕ → Set Ω := fun n ↦ {ω | dist (g (prefixVec s hs (X ω))) (ratVec (q n)) ≤ ε}
    have hA_meas (n : ℕ) : MeasurableSet[processSigma X s hs] (A n) :=
      (((continuous_id.dist continuous_const).measurable.comp hg_meas).comp
        ((isNonanticipative_self X).prefix_measurable s hs)) measurableSet_Iic
    have hA_cov : ⋃ n, A n = Set.univ := by
      ext ω; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨r, hr_lim⟩ := exists_seq_ratVec_tendsto (g (prefixVec s hs (X ω)))
      obtain ⟨m, hm⟩ := (hr_lim.eventually (Metric.ball_mem_nhds _ hε_pos)).exists
      obtain ⟨n, hn⟩ := hq_surj (r m)
      exact ⟨n, by dsimp [A]; rw [hn, dist_comm]; exact (Metric.mem_ball.mp hm).le⟩
    let E : Set Ω := {ω | R ω + 2 * C * ε ^ α < L ω}
    have hE_m : MeasurableSet[processSigma X s hs] E :=
      (Measurable.prodMk (m := processSigma X s hs)
        (hR_meas.add measurable_const) hL_meas) measurableSet_lt'
    have hE_null : P E = 0 := by
      rw [show E = ⋃ n, E ∩ A n by rw [← inter_iUnion, hA_cov, inter_univ]]
      refine measure_iUnion_null fun n ↦ ?_
      let S := E ∩ A n; have hS_m := hE_m.inter (hA_meas n)
      let w₀ : Fin (s + 1) → ℝ := ratVec (q n)
      let Fq : Ω → ℝ := fun ω ↦ v (X ω) (concatPrefixSuffix hs w₀ (suffixVec s hs (u'' (X ω))))
      have hFq_int := integrable_concatPrefixSuffix_of_localHolder hX hv_meas hv_hold hs
        (h𝒰_na u'' hu'').measurable (hInt0 u'' hu'') w₀
      let Lq : Ω → ℝ := fun ω ↦ stageLittleV P X v 𝒰 hs (prefixVec s hs (X ω)) w₀
      let Rq : Ω → ℝ := P[Fq | processSigma X s hs]
      have hLq_le_Rq : Lq ≤ᵐ[P] Rq := by
        have h1 := stageLittleV_ae_eq_rawStageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas hs
          hInt0 hL0 w₀
        have h2 := (isFamilyEssInf_rawStageLittleV h𝒰_ne hs w₀
          (exists_lowerBound_stageCondExpFun_at_uPre hX hv_meas hv_hold h𝒰_meas hs
            hInt0 hL0 w₀)).ae_le ⟨u'', hu'', rfl⟩
        refine (ae_comp_prefixVec_of_ae_prefixLaw hX hs (h1.le.trans h2)).mono fun ω hω ↦ ?_
        simpa only [Lq, Rq, stageCondExpFun_comp_prefixVec, stageCondExpRV_def] using hω
      have hLq_int : Integrable Lq P := integrable_of_ae_le_between
        (((measurable_stageLittleV P X v 𝒰 hs).comp (measurable_id.prodMk measurable_const)).comp
          ((measurable_prefixVec s hs).comp hX)).aestronglyMeasurable
        integrable_condExp (hae_bdd_P.mono fun _ hx ↦ hx _) hLq_le_Rq
      have hL_int : IntegrableOn L S P := by
        refine (hLq_int.abs.add (integrable_const (C * ε ^ α))).integrableOn.mono'
          (hL_meas.mono hm_s le_rfl).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae hae_hold_P,
          (ae_restrict_iff' (hm_s _ hS_m)).mpr (ae_of_all _ inter_subset_right)] with ω hhold hωA
        rw [Real.norm_eq_abs, Pi.add_apply]; have hbd := hhold _ _ (hωA.trans hε_le)
        have hpow : C * dist (g (prefixVec s hs (X ω))) w₀ ^ α ≤ C * ε ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hωA hv_hold.1.le) hv_hold.2.1
        linarith [abs_sub_abs_le_abs_sub (L ω) (Lq ω)]
      have hR_on : IntegrableOn R S P := integrable_condExp.integrableOn
      have hsub_on := (hL_int.sub hR_on).sub (integrable_const (2 * C * ε ^ α)).integrableOn
      have hc_int : IntegrableOn (fun _ : Ω ↦ C * ε ^ α) S P := (integrable_const _).integrableOn
      have hc_eq : ∫ _ in S, (C * ε ^ α) ∂P = (C * ε ^ α) * P.real S := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h_F : ∫ ω in S, Fq ω ∂P - ∫ ω in S, F ω ∂P ≤ (C * ε ^ α) * P.real S := by
        rw [← integral_sub hFq_int.integrableOn hInt_g.integrableOn, ← hc_eq]
        refine setIntegral_mono_on (hFq_int.sub hInt_g).integrableOn hc_int (hm_s _ hS_m)
          fun ω hωS ↦ ?_
        have hd : dist (concatPrefixSuffix hs w₀ (suffixVec s hs (u'' (X ω))))
            (concatPrefixSuffix hs (g (prefixVec s hs (X ω))) (suffixVec s hs (u'' (X ω)))) ≤
            δ := by rw [dist_concatPrefixSuffix_left, dist_comm]; exact hωS.2.trans hε_le
        have hbd := hv_hold.2.2.2 (X ω) _ _ hd; rw [dist_concatPrefixSuffix_left, dist_comm] at hbd
        exact (le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hωS.2 hv_hold.1.le) hv_hold.2.1))
      have h_L : ∫ ω in S, L ω ∂P - ∫ ω in S, Lq ω ∂P ≤ (C * ε ^ α) * P.real S := by
        rw [← integral_sub hL_int hLq_int.integrableOn, ← hc_eq]
        refine setIntegral_mono_ae_restrict (hL_int.sub hLq_int.integrableOn) hc_int ?_
        filter_upwards [ae_restrict_of_ae hae_hold_P,
          (ae_restrict_iff' (hm_s _ hS_m)).mpr (ae_of_all _ inter_subset_right)] with ω hhold hωA
        exact (le_abs_self _).trans ((hhold _ _ (hωA.trans hε_le)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hωA hv_hold.1.le) hv_hold.2.1))
      have h_mid : ∫ ω in S, Lq ω ∂P ≤ ∫ ω in S, Fq ω ∂P :=
        (setIntegral_mono_ae_restrict hLq_int.integrableOn integrable_condExp.integrableOn
          (ae_restrict_of_ae hLq_le_Rq)).trans_eq (setIntegral_condExp hm_s hFq_int hS_m)
      have hint_le : ∫ ω in S, (L ω - R ω - 2 * C * ε ^ α) ∂P ≤ 0 := by
        have h1 : ∫ ω in S, (L ω - R ω - 2 * C * ε ^ α) ∂P =
            ∫ ω in S, (L ω - R ω) ∂P - ∫ _ in S, (2 * C * ε ^ α) ∂P :=
          integral_sub (show Integrable (fun ω ↦ L ω - R ω) (P.restrict S) from
            hL_int.sub hR_on) (integrable_const (2 * C * ε ^ α)).integrableOn
        have h2 : ∫ ω in S, (L ω - R ω) ∂P = ∫ ω in S, L ω ∂P - ∫ ω in S, R ω ∂P :=
          integral_sub hL_int hR_on
        have h3 : ∫ _ in S, (2 * C * ε ^ α) ∂P = 2 * (C * ε ^ α * P.real S) := by
          rw [setIntegral_const, smul_eq_mul]; ring
        rw [h1, h2, setIntegral_condExp hm_s hInt_g hS_m, h3]; linarith
      have hpos : ∀ ω ∈ S, 0 < L ω - R ω - 2 * C * ε ^ α :=
        fun ω hω ↦ by have hlt : R ω + 2 * C * ε ^ α < L ω := hω.1; linarith
      have hnn : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P.restrict S] fun ω ↦ L ω - R ω - 2 * C * ε ^ α :=
        (ae_restrict_iff' (hm_s _ hS_m)).mpr (ae_of_all _ fun ω hω ↦ (hpos ω hω).le)
      have hzero : ∫ ω in S, (L ω - R ω - 2 * C * ε ^ α) ∂P = 0 :=
        le_antisymm hint_le (setIntegral_nonneg (hm_s _ hS_m) fun ω hω ↦ (hpos ω hω).le)
      have hae_imp := (ae_restrict_iff' (hm_s _ hS_m)).mp
        ((integral_eq_zero_iff_of_nonneg_ae hnn hsub_on).mp hzero)
      exact measure_mono_null (fun ω hωS ↦ show ¬ (ω ∈ S → L ω - R ω - 2 * C * ε ^ α = 0) from
        fun h ↦ (hpos ω hωS).ne' (h hωS)) (ae_iff.mp hae_imp)
    exact ae_iff.mpr (by rwa [show {ω | ¬ L ω ≤ R ω + 2 * C * ε ^ α} = E by ext ω; simp [E]])
  have hlim : Tendsto (fun k : ℕ ↦ 2 * C * (min δ (1 / ((k : ℝ) + 1))) ^ α) atTop (𝓝 0) := by
    have hmin : Tendsto (fun k : ℕ ↦ min δ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun _ ↦ le_min hv_hold.2.2.1.le (by positivity)) (fun _ ↦ min_le_right _ _)
    simpa only [Real.zero_rpow hv_hold.1.ne', mul_zero] using
      tendsto_const_nhds.mul (hmin.rpow_const (Or.inr hv_hold.1.le))
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  exact ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add hlim)
    (Eventually.of_forall hω)

private lemma integrable_and_condExp_stageBigV_snoc_le
    (hInt : HasIntegrableStageGluing P X v 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u u' : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) (hu' : u' ∈ 𝒰) :
    let ht : t ≤ T := Nat.le_of_succ_le ht1
    let w : Ω → Fin (t + 1) → ℝ := fun ω ↦
      snocPrefix (strictPrefixVec t ht ((u ∘ X) ω)) (u' (X ω) ⟨t, Nat.lt_succ_of_le ht⟩)
    let V_u' : Ω → ℝ := fun ω ↦ stageBigV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω)) (w ω)
    Integrable V_u' P ∧
      P[V_u' | processSigma X t ht] ≤ᵐ[P]
        fun ω ↦ stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω)) (w ω) := by
  intro ht w V_u'
  have hm := processSigma_le X t ht hX; have hm1 := processSigma_le X (t + 1) ht1 hX
  have hsub_le := processSigma_mono X (Nat.le_succ t) ht1
  have h𝒰_meas : ∀ q ∈ 𝒰, Measurable q := fun q hq ↦ (h𝒰_na q hq).measurable
  let g : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) := fun xPre ↦
    snocPrefix (strictPrefixVec t ht (u (concatPrefixSuffix ht xPre 0)))
      (policyStageFun t ht u' xPre)
  have hg_meas : Measurable g := measurable_snocPrefix.comp (((measurable_strictPrefixVec t ht).comp
    ((h𝒰_na u hu).measurable.comp (measurable_concatPrefixSuffix_left ht 0))).prodMk
    (measurable_policyStageFun (h𝒰_na u' hu') t ht))
  have hg_eq (ω : Ω) : g (prefixVec t ht (X ω)) = w ω := by
    dsimp only [g, w]; rw [policyStageFun_comp_prefixVec (h𝒰_na u' hu') t ht (X ω)]
    congr 1; ext i; exact (congrFun (prefixVec_nonanticipative_eq (h𝒰_na u hu) t ht (X ω))
      ⟨i.1, Nat.lt_succ_of_lt i.2⟩).symm
  let g₁ : (Fin (t + 2) → ℝ) → (Fin (t + 1) → ℝ) :=
    fun xPre1 ↦ g (prefixVec t (Nat.le_succ t) xPre1)
  have hg₁_meas : Measurable g₁ := hg_meas.comp (measurable_prefixVec t (Nat.le_succ t))
  have hg₁_eq (ω : Ω) : g₁ (prefixVec (t + 1) ht1 (X ω)) = w ω := by
    rw [← hg_eq ω]; dsimp only [g₁]; rw [prefixVec_prefixVec (Nat.le_succ t) ht1 (X ω)]
  have hg₁_m : Measurable[processSigma X (t + 1) ht1]
      (fun ω ↦ g₁ (prefixVec (t + 1) ht1 (X ω))) := hg₁_meas.comp (comap_measurable _)
  have hbig := stageBigV_comp_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht1 (hInt.1 (t + 1) ht1)
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht1 0 (hInt.1 (t + 1) ht1)) h𝒰_na
    ⟨fun _ ↦ B, aemeasurable_const, fun _ _ ↦ (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
      h𝒰_meas ht1 (hInt.1 (t + 1) ht1) hv_hold hB).mono fun _ hx ↦ hx _⟩ hg₁_meas
  have hle_u'' : ∀ u'' ∈ 𝒰,
      V_u' ≤ᵐ[P] P[fun ω ↦ v (X ω) (concatPrefixSuffix ht (w ω) (suffixVec t ht (u'' (X ω)))) |
        processSigma X (t + 1) ht1] := by
    intro u'' hu''
    let g₂ : (Fin (t + 2) → ℝ) → (Fin (t + 2) → ℝ) :=
      fun xPre1 ↦ snocPrefix (g₁ xPre1) (policyStageFun (t + 1) ht1 u'' xPre1)
    have hg₂_meas : Measurable g₂ := measurable_snocPrefix.comp
      (hg₁_meas.prodMk (measurable_policyStageFun (h𝒰_na u'' hu'') (t + 1) ht1))
    have hg₂_eq (ω : Ω) : g₂ (prefixVec (t + 1) ht1 (X ω)) =
        snocPrefix (w ω) (u'' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩) := by
      dsimp only [g₂]; rw [hg₁_eq ω, policyStageFun_comp_prefixVec (h𝒰_na u'' hu'') (t + 1) ht1]
    have hconcat_eq (ω : Ω) : concatPrefixSuffix ht1 (g₂ (prefixVec (t + 1) ht1 (X ω)))
        (suffixVec (t + 1) ht1 (u'' (X ω))) =
        concatPrefixSuffix ht (w ω) (suffixVec t ht (u'' (X ω))) := by
      have ht_lt : t < T := Nat.lt_of_succ_le ht1
      rw [hg₂_eq ω, concatPrefixSuffix_snocPrefix ht_lt, suffixVec_eq_consSuffix ht_lt]
    have hInt_g₂ : Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht1
        (g₂ (prefixVec (t + 1) ht1 (X ω))) (suffixVec (t + 1) ht1 (u'' (X ω))))) P := by
      simp only [hconcat_eq]; dsimp only [w]; exact hInt.2.2 t ht u hu u' hu' u'' hu''
    let ℋ : Set (Ω → ℝ) := {Z | ∃ q ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht1
      (prefixVec (t + 1) ht1 (X ω)) (snocPrefix (g₁ (prefixVec (t + 1) ht1 (X ω)))
        (q (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))}
    have hfam_le := familyEssInf_ae_le (μ := P.trim hm1) (𝒰 := ℋ)
      (by rintro _ ⟨q, hq, rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na ht1 hg₁_m hq).aemeasurable)
      ⟨fun _ ↦ B, aemeasurable_const, by
        rintro _ ⟨q, hq, rfl⟩
        exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _)
          hg₁_m hq⟩
      ⟨u'', hu'', rfl⟩
    have h_V_le_v : V_u' ≤ᵐ[P] fun ω ↦ stageLittleV P X v 𝒰 ht1
        (prefixVec (t + 1) ht1 (X ω)) (g₂ (prefixVec (t + 1) ht1 (X ω))) := by
      filter_upwards [hbig, ae_le_of_ae_le_trim hfam_le] with ω h1 h2
      change stageBigV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω)) (w ω) ≤ _
      dsimp only [ℋ] at h2; rw [← hg₁_eq ω, h1]; simpa only [hg₂_eq ω, hg₁_eq ω] using h2
    have h_v_le_ce := stageLittleV_comp_ae_le_condExp hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt.1
      ht1 hg₂_meas hu'' hInt_g₂
    simp only [hconcat_eq] at h_v_le_ce; exact h_V_le_v.trans h_v_le_ce
  have hV_eq_g1 : V_u' = fun ω ↦ stageBigV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω))
      (g₁ (prefixVec (t + 1) ht1 (X ω))) := funext fun ω ↦ by rw [hg₁_eq ω]
  have hV_meas : Measurable V_u' := by
    rw [hV_eq_g1]
    exact (measurable_stageBigV P X v 𝒰 ht1).comp
      (((measurable_prefixVec (t + 1) ht1).comp hX).prodMk
        (hg₁_meas.comp ((measurable_prefixVec (t + 1) ht1).comp hX)))
  have hV_bdd : (fun _ : Ω ↦ B) ≤ᵐ[P] V_u' := (ae_comp_prefixVec_of_ae_prefixLaw hX ht1
    (ae_forall_bddBelow_stageBigV hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1
      (hInt.1 (t + 1) ht1))).mono fun _ hx ↦ hx _
  have hV_int : Integrable V_u' P := let ⟨u₀, hu₀⟩ := h𝒰_ne
    integrable_of_ae_le_between hV_meas.aestronglyMeasurable integrable_condExp
      hV_bdd (hle_u'' u₀ hu₀)
  have hInt_g : ∀ u'' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht
      (g (prefixVec t ht (X ω))) (suffixVec t ht (u'' (X ω))))) P := fun u'' hu'' ↦ by
    dsimp only [w] at *
    simpa only [hg_eq, Function.comp_apply] using hInt.2.2 t ht u hu u' hu' u'' hu''
  let 𝒢₀ : Set (Ω → ℝ) := {Z | ∃ u'' ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (concatPrefixSuffix ht
    (g (prefixVec t ht (X ω))) (suffixVec t ht (u'' (X ω)))) | processSigma X t ht]}
  have h_trim := ae_le_familyEssInf (μ := P.trim hm) (𝒰 := 𝒢₀)
    (let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩)
    (by rintro _ ⟨_, _, rfl⟩
        exact stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨u'', hu'', rfl⟩; exact ae_le_trim_condExp_const hm (hInt_g u'' hu'') fun _ ↦ hB _ _⟩
    (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
    (by
      rintro _ ⟨u'', hu'', rfl⟩
      have hce := (condExp_mono (m := processSigma X t ht) hV_int integrable_condExp
        (hle_u'' u'' hu'')).trans (condExp_condExp_of_le hsub_le hm1).le
      refine ae_le_trim_of_aemeasurable hm
        (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
        (stronglyMeasurable_condExp.measurable.aemeasurable (μ := P.trim hm))
        (by simpa only [hg_eq] using hce))
  have h_sub := stageLittleV_comp_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht (hInt.1 t ht)
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht 0 (hInt.1 t ht)) h𝒰_meas hg_meas hInt_g
  refine ⟨hV_int, (ae_le_of_ae_le_trim h_trim).trans ?_⟩
  filter_upwards [h_sub] with ω hω
  exact (hω.symm.trans (congrArg _ (hg_eq ω))).le

/-- **Corollary 4.11 ( decoupled-tail upper value bound)**: for any
feasible policy `u ∈ 𝒰` and stage `t` with `t + 1 ≤ T`,
`essInf_{u' ∈ 𝒰} 𝔼[V_{t+1}(X_{:t+1}, u_{:t-1}, u'_t(X_{:t})) | X_{:t}] ≤ V_t^U` almost surely. -/
theorem corDynamic_bigV_le (hInt : HasIntegrableStageGluing P X v 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    let ht : t ≤ T := Nat.le_of_succ_le ht1
    let ℱ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰,
      Z = P[fun ω ↦ stageBigV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω))
        (snocPrefix (strictPrefixVec t ht ((u ∘ X) ω))
          (u' (X ω) ⟨t, Nat.lt_succ_of_le ht⟩)) |
        processSigma X t ht]}
    familyEssInf P ℱ ≤ᵐ[P] valueProcessBig P X v 𝒰 ht (u ∘ X) := by
  intro ht ℱ
  have hm := processSigma_le X t ht hX
  have hℱ_ne : ℱ.Nonempty := ⟨_, u, hu, rfl⟩
  have hℱ_meas : ∀ Z ∈ ℱ, Measurable[processSigma X t ht] Z := by
    rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable
  have hℱ_bdd : ∀ Z ∈ ℱ, (fun _ : Ω ↦ B) ≤ᵐ[P] Z := by
    rintro _ ⟨u', hu', rfl⟩
    have hV_int := (integrable_and_condExp_stageBigV_snoc_le hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
      hInt ht1 hu hu').1
    have hV_bdd : (fun _ : Ω ↦ B) ≤ᵐ[P] fun ω ↦ stageBigV P X v 𝒰 ht1
        (prefixVec (t + 1) ht1 (X ω))
        (snocPrefix (strictPrefixVec t ht ((u ∘ X) ω)) (u' (X ω) ⟨t, Nat.lt_succ_of_le ht⟩)) :=
      (ae_comp_prefixVec_of_ae_prefixLaw hX ht1
        (ae_forall_bddBelow_stageBigV hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1
          (hInt.1 (t + 1) ht1))).mono fun _ hx ↦ hx _
    have h1 := condExp_mono (m := processSigma X t ht) (integrable_const B) hV_int hV_bdd
    rwa [condExp_const hm B] at h1
  have hℱ_trim := familyEssInf_ae_eq_familyEssInf_trim hm hℱ_ne hℱ_meas hℱ_bdd
  let 𝒢 : Set (Ω → ℝ) := {W | ∃ u' ∈ 𝒰, W = fun ω ↦
    stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω))
      (snocPrefix (strictPrefixVec t ht ((u ∘ X) ω)) (u' (X ω) ⟨t, Nat.lt_succ_of_le ht⟩))}
  have hg := measurable_strictPrefix_policy (X := X) h𝒰_na ht hu
  have hle_𝒢 : familyEssInf (P.trim hm) ℱ ≤ᵐ[P.trim hm] familyEssInf (P.trim hm) 𝒢 := by
    refine ae_le_familyEssInf (μ := P.trim hm) (𝒰 := 𝒢) ⟨_, u, hu, rfl⟩
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na ht hg hu').aemeasurable)
      ⟨fun _ ↦ B, aemeasurable_const, by
        rintro _ ⟨u', hu', rfl⟩
        exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht (hInt.1 _ _)
          hg hu'⟩
      (measurable_familyEssInf (P.trim hm) ℱ).aemeasurable
      (by
        rintro _ ⟨u', hu', rfl⟩
        have hF_le := familyEssInf_trim_ae_le hm (𝒰 := ℱ)
          (fun Z hZ ↦ (hℱ_meas Z hZ).aemeasurable)
          ⟨fun _ ↦ B, aemeasurable_const, hℱ_bdd⟩ ⟨u', hu', rfl⟩
        have h_ce_le := (integrable_and_condExp_stageBigV_snoc_le hX hv_meas hv_hold hB h𝒰_ne
          h𝒰_na hInt ht1 hu hu').2
        exact ae_le_trim_of_aemeasurable hm
          (measurable_familyEssInf (P.trim hm) ℱ).aemeasurable
          (measurable_stageLittleV_snoc_trim h𝒰_na ht hg hu').aemeasurable
          (hF_le.trans h_ce_le))
  exact hℱ_trim.le.trans ((ae_le_of_ae_le_trim hle_𝒢).trans
    (thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht (hInt.1 _ _) hu).symm.le)

omit hX hv_meas hv_hold hB h𝒰_ne h𝒰_na in
private lemma familyEssInf_ae_le_trim {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ℱ : Set (Ω → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_meas_trim : ∀ Z ∈ ℱ, AEMeasurable[m] Z (P.trim hm))
    (hL_trim : ∃ L : Ω → ℝ, AEMeasurable[m] L (P.trim hm) ∧ ∀ Z ∈ ℱ, L ≤ᵐ[P.trim hm] Z) :
    familyEssInf P ℱ ≤ᵐ[P] familyEssInf (P.trim hm) ℱ := by
  have hℱ_meas : ∀ Z ∈ ℱ, AEMeasurable Z P := fun Z hZ ↦
    ((hℱ_meas_trim Z hZ).measurable_mk.mono hm le_rfl).aemeasurable.congr
      (EventuallyEq.symm (ae_of_ae_trim (μ := P) hm (hℱ_meas_trim Z hZ).ae_eq_mk))
  obtain ⟨L, hL_m, hL_le⟩ := hL_trim
  have hL_P : ∃ L' : Ω → ℝ, AEMeasurable L' P ∧ ∀ Z ∈ ℱ, L' ≤ᵐ[P] Z :=
    ⟨hL_m.mk L, (hL_m.measurable_mk.mono hm le_rfl).aemeasurable, fun Z hZ ↦
      (EventuallyEq.symm (ae_of_ae_trim (μ := P) hm hL_m.ae_eq_mk)).le.trans
        (ae_le_of_ae_le_trim (hL_le Z hZ))⟩
  obtain ⟨f, hf_mem, _, hf_tend⟩ := exists_seq_runningMin_tendsto_ae_familyEssInf
    (μ := P.trim hm) hℱ_ne hℱ_meas_trim ⟨L, hL_m, hL_le⟩
  have hf_le : ∀ n, familyEssInf P ℱ ≤ᵐ[P]
      fun ω ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ f j ω) := by
    intro n; induction n with
    | zero => simpa using familyEssInf_ae_le hℱ_meas hL_P (hf_mem 0)
    | succ n ih =>
      filter_upwards [ih, familyEssInf_ae_le hℱ_meas hL_P (hf_mem (n + 1))] with ω h1 h2
      refine Finset.le_inf' _ _ fun j hj ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
      · exact h1.trans (Finset.inf'_le _ (Finset.mem_range.mpr hlt))
      · exact h2
  filter_upwards [ae_all_iff.mpr hf_le, ae_of_ae_trim (μ := P) hm hf_tend] with ω h1 h2
  exact ge_of_tendsto' h2 h1

/-- **Corollary 4.11 ( upper value equality under decomposability)**:
when `𝒰` is tail-decomposable,
`V_t^U = essInf_{u' ∈ 𝒰, u'_{:t-1} = u_{:t-1}} 𝔼[V_{t+1}^{U'} | X_{:t}]` almost surely. -/
theorem corDynamic_bigV_eq_of_isTailDecomposable
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    (hInt_eval : ∀ u' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u' (X ω))) P)
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    let ht : t ≤ T := Nat.le_of_succ_le ht1
    let ℱ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰,
      (∀ x, strictPrefixVec t ht (u' x) = strictPrefixVec t ht (u x)) ∧
      Z = P[valueProcessBig P X v 𝒰 ht1 (u' ∘ X) | processSigma X t ht]}
    valueProcessBig P X v 𝒰 ht (u ∘ X) =ᵐ[P] familyEssInf P ℱ := by
  intro ht ℱ
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    hasIntegrableStageGluing_of_isTailDecomposable_of_zero h𝒰_decomp hInt0 hInt_eval
  have hm := processSigma_le X t ht hX
  have hℱ_ne : ℱ.Nonempty := ⟨_, u, hu, fun _ ↦ rfl, rfl⟩
  have hℱ_meas : ∀ Z ∈ ℱ, AEMeasurable Z P := by
    rintro _ ⟨_, _, _, rfl⟩
    exact (stronglyMeasurable_condExp.measurable.mono hm le_rfl).aemeasurable
  have hℱ_meas_trim : ∀ Z ∈ ℱ, AEMeasurable[processSigma X t ht] Z (P.trim hm) := by
    rintro _ ⟨_, _, _, rfl⟩; exact stronglyMeasurable_condExp.measurable.aemeasurable
  have hℱ_bdd_all : ∀ Z ∈ ℱ, (fun _ : Ω ↦ B) ≤ᵐ[P] Z := by
    rintro _ ⟨u', hu', _, rfl⟩
    have h1 := condExp_mono (m := processSigma X t ht) (integrable_const B)
      (integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) hu'
        (hInt.integrable_eval hu'))
      (ae_valueProcessBig_ge hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) (u := u'))
    rwa [condExp_const hm B] at h1
  have hℱ_bdd : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ Z ∈ ℱ, L ≤ᵐ[P] Z :=
    ⟨fun _ ↦ B, aemeasurable_const, hℱ_bdd_all⟩
  have hℱ_bdd_trim : ∃ L : Ω → ℝ, AEMeasurable[processSigma X t ht] L (P.trim hm) ∧
      ∀ Z ∈ ℱ, L ≤ᵐ[P.trim hm] Z := ⟨fun _ ↦ B, aemeasurable_const, fun Z hZ ↦
    ae_le_trim_of_aemeasurable hm aemeasurable_const (hℱ_meas_trim Z hZ) (hℱ_bdd_all Z hZ)⟩
  have h_le : valueProcessBig P X v 𝒰 ht (u ∘ X) ≤ᵐ[P] familyEssInf P ℱ := by
    refine ae_le_familyEssInf hℱ_ne hℱ_meas hℱ_bdd ((measurable_valueProcessBig P X v 𝒰 ht
      ((h𝒰_na u hu).isNonanticipative_comp X)).mono hm le_rfl).aemeasurable ?_
    rintro _ ⟨u', hu', hpre, rfl⟩
    have hV_eq : valueProcessBig P X v 𝒰 ht (u ∘ X) = valueProcessBig P X v 𝒰 ht (u' ∘ X) := by
      ext ω; simp only [valueProcessBig_def, Function.comp_apply, hpre (X ω)]
    rw [hV_eq]
    exact (valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht
      (hInt.1 _ _) hu').trans (thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne
        h𝒰_na hInt0 hInt_eval h𝒰_decomp ht1 hu').symm.le
  have hg := measurable_strictPrefix_policy (X := X) h𝒰_na ht hu
  let 𝒢 : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht
    (prefixVec t ht (X ω))
    (snocPrefix (strictPrefixVec t ht ((u ∘ X) ω)) (u' (X ω) ⟨t, Nat.lt_succ_of_le ht⟩))}
  have hle_trim := ae_le_familyEssInf (μ := P.trim hm) (𝒰 := 𝒢) ⟨_, u, hu, rfl⟩
    (by rintro _ ⟨u', hu', rfl⟩
        exact (measurable_stageLittleV_snoc_trim (P := P) (v := v) h𝒰_na ht hg hu').aemeasurable)
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨u', hu', rfl⟩
      exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht (hInt.1 _ _)
        hg hu'⟩
    (measurable_familyEssInf (P.trim hm) ℱ).aemeasurable
    (by
      rintro _ ⟨u', hu', rfl⟩
      obtain ⟨w, hw, hw_pre, hw_eq⟩ := exists_tailGlue_snocPrefix h𝒰_decomp ht hu hu'
      have hw_stage : ∀ ω, stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω))
          (snocPrefix (strictPrefixVec t ht ((u ∘ X) ω)) (u' (X ω) ⟨t, Nat.lt_succ_of_le ht⟩)) =
          valueProcessLittle P X v 𝒰 ht (w ∘ X) ω := fun ω ↦ by
        simp only [valueProcessLittle_def, Function.comp_apply, hw_eq (X ω)]
      have hce_eq := (thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
        hInt0 hInt_eval h𝒰_decomp ht1 hw).symm
      refine ae_le_trim_of_aemeasurable hm (measurable_familyEssInf (P.trim hm) ℱ).aemeasurable
        (measurable_stageLittleV_snoc_trim (P := P) (v := v) h𝒰_na ht hg hu').aemeasurable ?_
      exact (familyEssInf_trim_ae_le hm hℱ_meas_trim ⟨fun _ ↦ B, aemeasurable_const, hℱ_bdd_all⟩
        ⟨w, hw, hw_pre, rfl⟩).trans
        (hce_eq.symm.le.trans (ae_of_all (μ := P) fun ω ↦ (hw_stage ω).symm.le)))
  have h_ge : familyEssInf P ℱ ≤ᵐ[P] valueProcessBig P X v 𝒰 ht (u ∘ X) :=
    (familyEssInf_ae_le_trim (P := P) hm hℱ_ne hℱ_meas_trim hℱ_bdd_trim).trans
      ((ae_le_of_ae_le_trim hle_trim).trans
        (thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht (hInt.1 _ _) hu).symm.le)
  exact EventuallyLE.antisymm h_le h_ge

/-- **Corollary 4.11 ( decoupled-tail lower value bound)**: for any
feasible policy `u ∈ 𝒰` and stage `t` with `t + 1 ≤ T`,
`𝔼[essInf_{u' ∈ 𝒰} v_{t+1}(X_{:t+1}, u_{:t}, u'_{t+1}(X_{:t+1})) | X_{:t}] ≤ v_t^U` almost
surely. -/
theorem corDynamic_littleV_le (hInt : HasIntegrableStageGluing P X v 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    let ht : t ≤ T := Nat.le_of_succ_le ht1
    let ℱ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰,
      Z = fun ω ↦ stageLittleV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω))
        (snocPrefix (prefixVec t ht ((u ∘ X) ω))
          (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))}
    P[familyEssInf P ℱ | processSigma X t ht] ≤ᵐ[P]
      valueProcessLittle P X v 𝒰 ht (u ∘ X) := by
  intro ht ℱ
  have hm1 := processSigma_le X (t + 1) ht1 hX
  have hg1 := measurable_strictPrefix_policy (X := X) h𝒰_na ht1 hu
  have hℱ_eq : ℱ = {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht1
      (prefixVec (t + 1) ht1 (X ω)) (snocPrefix (strictPrefixVec (t + 1) ht1 ((u ∘ X) ω))
        (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))} := rfl
  have hℱ_ne : ℱ.Nonempty := ⟨_, u, hu, rfl⟩
  have hℱ_meas : ∀ Z ∈ ℱ, Measurable[processSigma X (t + 1) ht1] Z := by
    rw [hℱ_eq]; rintro _ ⟨u', hu', rfl⟩
    exact measurable_stageLittleV_snoc_trim h𝒰_na ht1 hg1 hu'
  have hℱ_bdd : ∀ Z ∈ ℱ, (fun _ : Ω ↦ B) ≤ᵐ[P] Z := by
    rw [hℱ_eq]; rintro _ ⟨u', hu', rfl⟩
    exact ae_le_of_ae_le_trim (ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na
      ht1 (hInt.1 _ _) hg1 hu')
  have h_trim := familyEssInf_ae_eq_familyEssInf_trim hm1 hℱ_ne hℱ_meas hℱ_bdd
  have h1 := thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) hu
  rw [← hℱ_eq] at h1
  exact (condExp_congr_ae (h_trim.trans h1.symm)).le.trans
    (thm8_second_le hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt ht1 hu)

/-- **Corollary 4.11 ( lower value equality under decomposability)**:
when `𝒰` is tail-decomposable, equality holds in the dynamic relation for `v_t^U`. -/
theorem corDynamic_littleV_eq_of_isTailDecomposable
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u' (X ω))))) P)
    (hInt_eval : ∀ u' ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u' (X ω))) P)
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰) {t : ℕ} (ht1 : t + 1 ≤ T)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    let ht : t ≤ T := Nat.le_of_succ_le ht1
    let ℱ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰,
      (∀ x, prefixVec t ht (u' x) = prefixVec t ht (u x)) ∧
      Z = valueProcessLittle P X v 𝒰 ht1 (u' ∘ X)}
    valueProcessLittle P X v 𝒰 ht (u ∘ X) =ᵐ[P]
      P[familyEssInf P ℱ | processSigma X t ht] := by
  intro ht ℱ
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    hasIntegrableStageGluing_of_isTailDecomposable_of_zero h𝒰_decomp hInt0 hInt_eval
  have hm := processSigma_le X t ht hX; have hm1 := processSigma_le X (t + 1) ht1 hX
  have hℱ_ne : ℱ.Nonempty := ⟨_, u, hu, fun _ ↦ rfl, rfl⟩
  have hℱ_meas : ∀ Z ∈ ℱ, AEMeasurable Z P := by
    rintro _ ⟨u', hu', _, rfl⟩
    exact ((measurable_valueProcessLittle P X v 𝒰 ht1
      ((h𝒰_na u' hu').isNonanticipative_comp X)).mono hm1 le_rfl).aemeasurable
  have hℱ_meas_trim : ∀ Z ∈ ℱ, AEMeasurable[processSigma X (t + 1) ht1] Z (P.trim hm1) := by
    rintro _ ⟨u', hu', _, rfl⟩
    exact (measurable_valueProcessLittle P X v 𝒰 ht1
      ((h𝒰_na u' hu').isNonanticipative_comp X)).aemeasurable
  have hℱ_bdd_all : ∀ Z ∈ ℱ, (fun _ : Ω ↦ B) ≤ᵐ[P] Z := by
    rintro _ ⟨u', _, _, rfl⟩
    exact ae_valueProcessLittle_ge hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) (u := u')
  have hℱ_bdd : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ Z ∈ ℱ, L ≤ᵐ[P] Z :=
    ⟨fun _ ↦ B, aemeasurable_const, hℱ_bdd_all⟩
  have hℱ_bdd_trim : ∃ L : Ω → ℝ, AEMeasurable[processSigma X (t + 1) ht1] L (P.trim hm1) ∧
      ∀ Z ∈ ℱ, L ≤ᵐ[P.trim hm1] Z := ⟨fun _ ↦ B, aemeasurable_const, fun Z hZ ↦
    ae_le_trim_of_aemeasurable hm1 aemeasurable_const (hℱ_meas_trim Z hZ) (hℱ_bdd_all Z hZ)⟩
  have hess_int : Integrable (familyEssInf P ℱ) P :=
    integrable_of_ae_le_between (measurable_familyEssInf P ℱ).aestronglyMeasurable
      (integrable_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) hu
        (hInt.integrable_eval hu))
      (ae_le_familyEssInf hℱ_ne hℱ_meas hℱ_bdd aemeasurable_const hℱ_bdd_all)
      (familyEssInf_ae_le hℱ_meas hℱ_bdd ⟨u, hu, fun _ ↦ rfl, rfl⟩)
  have hg1 := measurable_strictPrefix_policy (X := X) h𝒰_na ht1 hu
  have hess_le_V : familyEssInf P ℱ ≤ᵐ[P] valueProcessBig P X v 𝒰 ht1 (u ∘ X) := by
    let 𝒢₁ : Set (Ω → ℝ) := {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht1
      (prefixVec (t + 1) ht1 (X ω)) (snocPrefix (strictPrefixVec (t + 1) ht1 ((u ∘ X) ω))
        (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩))}
    have hle_trim := ae_le_familyEssInf (μ := P.trim hm1) (𝒰 := 𝒢₁) ⟨_, u, hu, rfl⟩
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim
            (P := P) (v := v) h𝒰_na ht1 hg1 hu').aemeasurable)
      ⟨fun _ ↦ B, aemeasurable_const, by
        rintro _ ⟨u', hu', rfl⟩
        exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _)
          hg1 hu'⟩
      (measurable_familyEssInf (P.trim hm1) ℱ).aemeasurable
      (by
        rintro _ ⟨u', hu', rfl⟩
        obtain ⟨w, hw, hw_pre, hw_eq⟩ := exists_tailGlue_snocPrefix h𝒰_decomp ht1 hu hu'
        have hw_stage : ∀ ω, stageLittleV P X v 𝒰 ht1 (prefixVec (t + 1) ht1 (X ω))
            (snocPrefix (strictPrefixVec (t + 1) ht1 ((u ∘ X) ω))
              (u' (X ω) ⟨t + 1, Nat.lt_succ_of_le ht1⟩)) =
            valueProcessLittle P X v 𝒰 ht1 (w ∘ X) ω := fun ω ↦ by
          simp only [valueProcessLittle_def, Function.comp_apply, hw_eq (X ω)]
        refine ae_le_trim_of_aemeasurable hm1 (measurable_familyEssInf (P.trim hm1) ℱ).aemeasurable
          (measurable_stageLittleV_snoc_trim (P := P) (v := v) h𝒰_na ht1 hg1 hu').aemeasurable ?_
        exact (familyEssInf_trim_ae_le hm1 hℱ_meas_trim ⟨fun _ ↦ B, aemeasurable_const, hℱ_bdd_all⟩
          ⟨w, hw, hw_pre, rfl⟩).trans (ae_of_all (μ := P) fun ω ↦ (hw_stage ω).symm.le))
    exact (familyEssInf_ae_le_trim (P := P) hm1 hℱ_ne hℱ_meas_trim hℱ_bdd_trim).trans
      ((ae_le_of_ae_le_trim hle_trim).trans
        (thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _) hu).symm.le)
  have hV_le_ess : valueProcessBig P X v 𝒰 ht1 (u ∘ X) ≤ᵐ[P] familyEssInf P ℱ := by
    refine ae_le_familyEssInf hℱ_ne hℱ_meas hℱ_bdd ((measurable_valueProcessBig P X v 𝒰 ht1
      ((h𝒰_na u hu).isNonanticipative_comp X)).mono hm1 le_rfl).aemeasurable ?_
    rintro _ ⟨u', hu', hpre, rfl⟩
    have hV_eq : valueProcessBig P X v 𝒰 ht1 (u ∘ X) = valueProcessBig P X v 𝒰 ht1 (u' ∘ X) := by
      ext ω; simp only [valueProcessBig_def, Function.comp_apply]; congr 1; ext i
      simp only [strictPrefixVec_apply]
      have hpi := congrFun (hpre (X ω)) ⟨i.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp i.2)⟩
      simpa only [prefixVec_apply] using hpi.symm
    rw [hV_eq]
    exact valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1
      (hInt.1 _ _) hu'
  have hV_int := integrable_valueProcessBig hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 _ _)
    hu (hInt.integrable_eval hu)
  have hce_eq := EventuallyLE.antisymm
    (condExp_mono (m := processSigma X t ht) hV_int hess_int hV_le_ess)
    (condExp_mono (m := processSigma X t ht) hess_int hV_int hess_le_V)
  exact (thm8_second_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt0 hInt_eval
    h𝒰_decomp ht1 hu).symm.trans hce_eq

end DynamicEquations

end

end Papers.arxiv_2102_07464
