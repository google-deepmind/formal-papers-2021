module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_07464.ValueProcesses

/-!
# Stage-Gluing Integrability, Diagram Bounds, and Value Process Integrability

This module formalizes the stage-gluing integrability condition, the upper bound from Figure 2
(Figure 2), the first identity of Theorem 4.9 (Eq. (4.11)),
and uniform lower bounds and Bochner integrability for the general value processes
$\boldsymbol{v}_t^U$ and $\boldsymbol{V}_t^U$ of Paul Dommel and Alois Pichler,
*Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`, Sections 4.2–4.3).

## Main declarations

- **Stage-gluing integrability**: `HasIntegrableStageGluing`,
  `HasIntegrableStageGluing.integrable_eval`,
  `hasIntegrableStageGluing_of_isTailDecomposable_of_zero`,
  `hasIntegrableStageGluing_of_isTailDecomposable`,
  `hasIntegrableStageGluing_of_integrable_norm_isTailDecomposable`,
  `hasIntegrableStageGluing_of_bdd_isTailDecomposable`.
- **Figure 2 & Theorem 4.9 (Eq. (4.11))**:
  `valueProcessLittle_ae_le_condExp`, `thm8_first_eq`,
  `valueProcessBig_ae_le_valueProcessLittle`.
- **Lower bounds & integrability**: `ae_forall_bddBelow_stageBigV`,
  `ae_valueProcessLittle_ge`, `ae_valueProcessBig_ge`,
  `integrable_valueProcessLittle`, `integrable_valueProcessBig`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Sections 4.2–4.3):

- Figure 2: `valueProcessLittle_ae_le_condExp`.
- Theorem 4.9 (Eq. (4.11)): `thm8_first_eq`,
  `valueProcessBig_ae_le_valueProcessLittle`.
-/

public section

namespace Papers.arxiv_2102_07464

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

section StageGluing

/-- Standing integrability for glued stage trajectories of `v` over `𝒰`: substituting zero
prefixes, two-policy prefix/suffix gluings, or three-policy stage-`s` gluings yields `P`-integrable
objectives. -/
@[expose]
def HasIntegrableStageGluing {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (P : Measure Ω)
    (X : Ω → Fin (T + 1) → ℝ) (v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ)
    (𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))) : Prop :=
  (∀ (s : ℕ) (hs : s ≤ T) (u : _) (_ : u ∈ 𝒰),
    Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u (X ω))))) P) ∧
  (∀ (s : ℕ) (hs : s ≤ T) (u : _) (_ : u ∈ 𝒰) (u' : _) (_ : u' ∈ 𝒰),
    Integrable (fun ω ↦
      v (X ω) (concatPrefixSuffix hs (prefixVec s hs (u (X ω))) (suffixVec s hs (u' (X ω))))) P) ∧
  (∀ (s : ℕ) (hs : s ≤ T) (u : _) (_ : u ∈ 𝒰) (u' : _) (_ : u' ∈ 𝒰) (u'' : _) (_ : u'' ∈ 𝒰),
    Integrable (fun ω ↦
      v (X ω) (concatPrefixSuffix hs
        (snocPrefix (strictPrefixVec s hs (u (X ω))) (u' (X ω) ⟨s, Nat.lt_succ_of_le hs⟩))
        (suffixVec s hs (u'' (X ω))))) P)

/-- Any policy in `𝒰` has a `P`-integrable objective under `HasIntegrableStageGluing`. -/
theorem HasIntegrableStageGluing.integrable_eval {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} {X : Ω → Fin (T + 1) → ℝ}
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ}
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (hInt : HasIntegrableStageGluing P X v 𝒰)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    Integrable (fun ω ↦ v (X ω) (u (X ω))) P := by
  simpa only [concatPrefixSuffix_prefixVec_suffixVec] using
    hInt.2.1 0 (Nat.zero_le T) u hu u hu

private lemma integrable_two_and_three_policy_gluing_of_isTailDecomposable
    {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} {X : Ω → Fin (T + 1) → ℝ}
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ}
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    (∀ (s : ℕ) (hs : s ≤ T) (u : _) (_ : u ∈ 𝒰) (u' : _) (_ : u' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω)
        (concatPrefixSuffix hs (prefixVec s hs (u (X ω))) (suffixVec s hs (u' (X ω))))) P) ∧
    (∀ (s : ℕ) (hs : s ≤ T) (u : _) (_ : u ∈ 𝒰) (u' : _) (_ : u' ∈ 𝒰) (u'' : _) (_ : u'' ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs
        (snocPrefix (strictPrefixVec s hs (u (X ω))) (u' (X ω) ⟨s, Nat.lt_succ_of_le hs⟩))
        (suffixVec s hs (u'' (X ω))))) P) := by
  have h2 : ∀ (s : ℕ) (hs : s ≤ T) (u : _) (_ : u ∈ 𝒰) (u' : _) (_ : u' ∈ 𝒰), Integrable
      (fun ω ↦
        v (X ω) (concatPrefixSuffix hs (prefixVec s hs (u (X ω))) (suffixVec s hs (u' (X ω)))))
      P := fun s hs u hu u' hu' ↦ by
    have hmem : tailGluePolicy s hs ∅ u u' ∈ 𝒰 :=
      h𝒰_decomp.1 s hs ∅ (@MeasurableSet.empty _ (processSigma id s hs)) u hu u' hu'
    have heq : (fun ω ↦ v (X ω) (concatPrefixSuffix hs (prefixVec s hs (u (X ω)))
        (suffixVec s hs (u' (X ω))))) =
        fun ω ↦ v (X ω) (tailGluePolicy s hs ∅ u u' (X ω)) := by
      ext ω; rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _)]
    rw [heq]; exact hInt _ hmem
  refine ⟨h2, fun s hs u hu u' hu' u'' hu'' ↦ ?_⟩
  cases s with
  | zero =>
    have heq : (fun ω ↦ v (X ω) (concatPrefixSuffix hs
        (snocPrefix (strictPrefixVec 0 hs (u (X ω))) (u' (X ω) ⟨0, Nat.lt_succ_of_le hs⟩))
        (suffixVec 0 hs (u'' (X ω))))) =
        fun ω ↦ v (X ω) (concatPrefixSuffix hs (prefixVec 0 hs (u' (X ω)))
          (suffixVec 0 hs (u'' (X ω)))) := by
      ext ω; congr 2; ext i; fin_cases i
      change snocPrefix (strictPrefixVec 0 hs (u (X ω))) (u' (X ω) ⟨0, _⟩) (Fin.last 0) =
        prefixVec 0 hs (u' (X ω)) (Fin.last 0)
      rw [snocPrefix_last, prefixVec_apply]; rfl
    rw [heq]; exact h2 0 hs u' hu' u'' hu''
  | succ m =>
    have hm : m ≤ T := Nat.le_of_succ_le hs
    let w : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) := tailGluePolicy m hm ∅ u u'
    have hw : w ∈ 𝒰 :=
      h𝒰_decomp.1 m hm ∅ (@MeasurableSet.empty _ (processSigma id m hm)) u hu u' hu'
    have heq : (fun ω ↦ v (X ω) (concatPrefixSuffix hs
        (snocPrefix (strictPrefixVec (m + 1) hs (u (X ω)))
          (u' (X ω) ⟨m + 1, Nat.lt_succ_of_le hs⟩))
        (suffixVec (m + 1) hs (u'' (X ω))))) =
        fun ω ↦ v (X ω) (concatPrefixSuffix hs (prefixVec (m + 1) hs (w (X ω)))
          (suffixVec (m + 1) hs (u'' (X ω)))) := by
      ext ω; congr 2; ext i
      by_cases hi : i.1 < m + 1
      · have hcast : (⟨i.1, hi⟩ : Fin (m + 1)).castSucc = i := Fin.ext rfl
        rw [← hcast, snocPrefix_castSucc, strictPrefixVec_apply, prefixVec_apply]
        have hle : i.1 ≤ m := Nat.lt_succ_iff.mp hi
        dsimp only [w]
        rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
          concatPrefixSuffix_apply_le hm _ _ hle, prefixVec_apply]
        rfl
      · have hi_eq : i.1 = m + 1 := by have := i.2; omega
        have hlast : i = Fin.last (m + 1) := Fin.ext hi_eq
        subst hlast
        have hgt : m < (⟨(Fin.last (m + 1)).1, by omega⟩ : Fin (T + 1)).1 := by
          dsimp [Fin.last]; omega
        rw [snocPrefix_last, prefixVec_apply]
        dsimp only [w]
        rw [tailGluePolicy_apply_of_notMem _ _ _ _ _ (Set.notMem_empty _),
          concatPrefixSuffix_apply_gt hm _ _ hgt, suffixVec_apply]
        congr 1; ext; dsimp [Fin.last]; omega
    rw [heq]; exact h2 (m + 1) hs w hw u'' hu''

/-- Under tail-decomposability of `𝒰`, `HasIntegrableStageGluing` reduces to zero-prefix
integrability `hInt0` together with integrability of every policy in `𝒰`. -/
theorem hasIntegrableStageGluing_of_isTailDecomposable_of_zero {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ} {P : Measure Ω} {X : Ω → Fin (T + 1) → ℝ}
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ}
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    (hInt0 : ∀ (s : ℕ) (hs : s ≤ T) (u : _) (_ : u ∈ 𝒰),
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u (X ω))))) P)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    HasIntegrableStageGluing P X v 𝒰 :=
  ⟨hInt0, integrable_two_and_three_policy_gluing_of_isTailDecomposable h𝒰_decomp hInt⟩

/-- Under tail-decomposability of `𝒰` and `0 ∈ 𝒰`, `HasIntegrableStageGluing` holds whenever every
policy in `𝒰` has a `P`-integrable objective. -/
theorem hasIntegrableStageGluing_of_isTailDecomposable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} {X : Ω → Fin (T + 1) → ℝ}
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ}
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰)
    (h0 : (0 : (Fin (T + 1) → ℝ) → Fin (T + 1) → ℝ) ∈ 𝒰)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    HasIntegrableStageGluing P X v 𝒰 := by
  obtain ⟨h2, h3⟩ := integrable_two_and_three_policy_gluing_of_isTailDecomposable h𝒰_decomp hInt
  refine ⟨fun s hs u hu ↦ ?_, h2, h3⟩
  have h0' : (fun ω ↦ v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u (X ω))))) =
      fun ω ↦ v (X ω) (concatPrefixSuffix hs (prefixVec s hs ((0 : (Fin (T + 1) → ℝ) →
        Fin (T + 1) → ℝ) (X ω))) (suffixVec s hs (u (X ω)))) := rfl
  rw [h0']; exact h2 s hs 0 h0 u hu

/-- Under tail-decomposability of `𝒰`, local Hölder continuity of `v`, and existence of an
$L^1$-norm integrable policy `u₀ ∈ 𝒰`, `HasIntegrableStageGluing` holds whenever every policy in
`𝒰` is measurable and has a `P`-integrable objective. -/
theorem hasIntegrableStageGluing_of_integrable_norm_isTailDecomposable {Ω : Type*}
    [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X)
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ)
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (u₀ : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)) (hu₀ : u₀ ∈ 𝒰)
    (hu₀_norm : Integrable (fun ω ↦ ‖u₀ (X ω)‖) P)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    HasIntegrableStageGluing P X v 𝒰 := by
  obtain ⟨h2, h3⟩ := integrable_two_and_three_policy_gluing_of_isTailDecomposable h𝒰_decomp hInt
  refine ⟨fun s hs u hu ↦ ?_, h2, h3⟩
  have hmeas : Measurable (fun ω ↦
      v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u (X ω))))) :=
    hv_meas.comp (hX.prodMk ((measurable_concatPrefixSuffix_right hs 0).comp
      ((measurable_suffixVec s hs).comp ((h𝒰_meas u hu).comp hX))))
  let K : ℝ := C * δ ^ α
  have hK_nonneg : 0 ≤ K := mul_nonneg hv_hold.2.1 (Real.rpow_nonneg hv_hold.2.2.1.le _)
  have hdom : Integrable (fun ω ↦ |v (X ω) (concatPrefixSuffix hs
      (prefixVec s hs (u₀ (X ω))) (suffixVec s hs (u (X ω))))| +
      (‖u₀ (X ω)‖ / δ + 2) * K) P :=
    (h2 s hs u₀ hu₀ u hu).abs.add (((hu₀_norm.div_const δ).add (integrable_const 2)).mul_const K)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hbd := localHolder_chain_bound_pi
    (f := fun w ↦ v (X ω) (concatPrefixSuffix hs w (suffixVec s hs (u (X ω)))))
    hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 (fun w₁ w₂ hw ↦ by
      have hw' : dist (concatPrefixSuffix hs w₁ (suffixVec s hs (u (X ω))))
          (concatPrefixSuffix hs w₂ (suffixVec s hs (u (X ω)))) ≤ δ := by
        rwa [dist_concatPrefixSuffix_left]
      simpa only [dist_concatPrefixSuffix_left] using hv_hold.2.2.2 (X ω) _ _ hw')
    0 (prefixVec s hs (u₀ (X ω)))
  have hdist_le : dist (0 : Fin (s + 1) → ℝ) (prefixVec s hs (u₀ (X ω))) ≤ ‖u₀ (X ω)‖ := by
    rw [dist_pi_le_iff (norm_nonneg _)]
    intro i
    rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, prefixVec_apply]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u₀ (X ω)) ⟨i.1, by omega⟩
  have hceil : ((⌈dist (0 : Fin (s + 1) → ℝ) (prefixVec s hs (u₀ (X ω))) / δ⌉₊ + 1 : ℕ) : ℝ) ≤
      ‖u₀ (X ω)‖ / δ + 2 := by
    have h1 := Nat.ceil_lt_add_one
      (div_nonneg dist_nonneg hv_hold.2.2.1.le :
        0 ≤ dist (0 : Fin (s + 1) → ℝ) (prefixVec s hs (u₀ (X ω))) / δ)
    have h2' : dist (0 : Fin (s + 1) → ℝ) (prefixVec s hs (u₀ (X ω))) / δ ≤ ‖u₀ (X ω)‖ / δ :=
      div_le_div_of_nonneg_right hdist_le hv_hold.2.2.1.le
    push_cast
    linarith
  have hM_le : ((⌈dist (0 : Fin (s + 1) → ℝ) (prefixVec s hs (u₀ (X ω))) / δ⌉₊ + 1 : ℕ) : ℝ) * K ≤
      (‖u₀ (X ω)‖ / δ + 2) * K :=
    mul_le_mul_of_nonneg_right hceil hK_nonneg
  linarith [abs_sub_abs_le_abs_sub
    (v (X ω) (concatPrefixSuffix hs 0 (suffixVec s hs (u (X ω)))))
    (v (X ω) (concatPrefixSuffix hs (prefixVec s hs (u₀ (X ω))) (suffixVec s hs (u (X ω)))))]

/-- Under tail-decomposability of `𝒰`, local Hölder continuity of `v`, and existence of a
uniformly bounded policy `u₀ ∈ 𝒰`, `HasIntegrableStageGluing` holds whenever every policy in `𝒰`
is measurable and has a `P`-integrable objective. -/
theorem hasIntegrableStageGluing_of_bdd_isTailDecomposable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X)
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ)
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_decomp : IsTailDecomposablePolicySet 𝒰) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (u₀ : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)) (hu₀ : u₀ ∈ 𝒰) (R : ℝ)
    (hu₀_bdd : ∀ x i, |u₀ x i| ≤ R)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    HasIntegrableStageGluing P X v 𝒰 := by
  have hR_nonneg : 0 ≤ R :=
    (abs_nonneg (u₀ 0 ⟨0, Nat.zero_lt_succ T⟩)).trans (hu₀_bdd 0 ⟨0, Nat.zero_lt_succ T⟩)
  refine hasIntegrableStageGluing_of_integrable_norm_isTailDecomposable hX hv_meas hv_hold
    h𝒰_decomp h𝒰_meas u₀ hu₀ ?_ hInt
  refine (integrable_const R).mono' ((h𝒰_meas u₀ hu₀).comp hX).norm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg hR_nonneg]
  intro i
  rw [Real.norm_eq_abs]
  exact hu₀_bdd (X ω) i

/-- Substituting `u` up to stage `t` and `x` from `t + 1` onward matches appending `x_{t+1}` to
`strictPrefixVec (t + 1) ht1 u`. -/
lemma snocPrefix_strictPrefixVec_eq_prefixVec_concat {T t : ℕ} (ht1 : t + 1 ≤ T)
    (u x : Fin (T + 1) → ℝ) :
    snocPrefix (strictPrefixVec (t + 1) ht1 u) (x ⟨t + 1, Nat.lt_succ_of_le ht1⟩) =
      prefixVec (t + 1) ht1
        (concatPrefixSuffix (Nat.le_of_succ_le ht1)
          (prefixVec t (Nat.le_of_succ_le ht1) u)
          (suffixVec t (Nat.le_of_succ_le ht1) x)) := by
  ext i
  by_cases hi : i.1 ≤ t
  · have hi_lt : i.1 < t + 1 := Nat.lt_succ_of_le hi
    have hcast : (⟨i.1, hi_lt⟩ : Fin (t + 1)).castSucc = i := Fin.ext rfl
    rw [← hcast, snocPrefix_castSucc, strictPrefixVec_apply, prefixVec_apply,
      concatPrefixSuffix_apply_le (Nat.le_of_succ_le ht1) _ _ hi, prefixVec_apply]
    rfl
  · have hi_eq : i.1 = t + 1 := by have := i.2; omega
    have hlast : i = Fin.last (t + 1) := Fin.ext hi_eq
    subst hlast
    rw [snocPrefix_last, prefixVec_apply,
      concatPrefixSuffix_apply_gt (Nat.le_of_succ_le ht1) _ _ (Nat.lt_succ_self t),
      suffixVec_apply]
    congr 1; ext; dsimp [Fin.last]; omega

/-- Three-policy gluing at `t + 1` decomposes into a stage-`t` gluing of `u` with a
stage-`(t + 1)` gluing of `u'` and `u''`. -/
lemma triple_glue_eq_concat_succ {T t : ℕ} (ht1 : t + 1 ≤ T)
    (u u' u'' : Fin (T + 1) → ℝ) :
    concatPrefixSuffix ht1
      (snocPrefix (strictPrefixVec (t + 1) ht1 u) (u' ⟨t + 1, Nat.lt_succ_of_le ht1⟩))
      (suffixVec (t + 1) ht1 u'') =
    concatPrefixSuffix (Nat.le_of_succ_le ht1)
      (prefixVec t (Nat.le_of_succ_le ht1) u)
      (suffixVec t (Nat.le_of_succ_le ht1)
        (concatPrefixSuffix ht1 (prefixVec (t + 1) ht1 u')
          (suffixVec (t + 1) ht1 u''))) := by
  have ht := Nat.le_of_succ_le ht1
  ext i
  by_cases hi : i.1 ≤ t
  · have hi_lt : i.1 < t + 1 := Nat.lt_succ_of_le hi
    have hcast : (⟨i.1, hi_lt⟩ : Fin (t + 1)).castSucc =
        (⟨i.1, Nat.lt_succ_of_le (hi.trans (Nat.le_succ t))⟩ : Fin (t + 2)) := Fin.ext rfl
    rw [concatPrefixSuffix_apply_le ht1 _ _ (hi.trans (Nat.le_succ t)), ← hcast,
      snocPrefix_castSucc, strictPrefixVec_apply,
      concatPrefixSuffix_apply_le ht _ _ hi, prefixVec_apply]
  · by_cases hi1 : i.1 = t + 1
    · have hi_eq : i = ⟨t + 1, Nat.lt_succ_of_le ht1⟩ := Fin.ext hi1
      subst hi_eq
      rw [concatPrefixSuffix_apply_le ht1 _ _ le_rfl]
      have hidx : (⟨t + 1, Nat.lt_succ_of_le (le_rfl : t + 1 ≤ t + 1)⟩ : Fin (t + 2)) =
          Fin.last (t + 1) := Fin.ext rfl
      rw [hidx, snocPrefix_last, concatPrefixSuffix_apply_gt ht _ _ (Nat.lt_succ_self t),
        suffixVec_apply]
      have hidx2 : (⟨t + 1 + ↑(⟨t + 1 - (t + 1), by omega⟩ : Fin (T - t)), by omega⟩ :
          Fin (T + 1)) = ⟨t + 1, Nat.lt_succ_of_le ht1⟩ := by
        ext; dsimp; omega
      rw [hidx2, concatPrefixSuffix_apply_le ht1 _ _ le_rfl, prefixVec_apply]
    · have hgt1 : t + 1 < i.1 := by omega
      have hgt : t < i.1 := by omega
      rw [concatPrefixSuffix_apply_gt ht1 _ _ hgt1, suffixVec_apply,
        concatPrefixSuffix_apply_gt ht _ _ hgt, suffixVec_apply]
      have hidx2 : (⟨t + 1 + ↑(⟨i.1 - (t + 1), by omega⟩ : Fin (T - t)), by omega⟩ :
          Fin (T + 1)) = i := by
        ext; dsimp; omega
      rw [hidx2, concatPrefixSuffix_apply_gt ht1 _ _ hgt1, suffixVec_apply]

/-- Conditional expectation commutes with `m`-measurable indicator splittings. -/
lemma condExp_piecewise_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {A : Set Ω} (hA : MeasurableSet[m] A)
    [DecidablePred (· ∈ A)] {f₁ f₂ : Ω → ℝ} (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P) :
    P[A.piecewise f₁ f₂ | m] =ᵐ[P] A.piecewise P[f₁ | m] P[f₂ | m] := by
  have hAn : NullMeasurableSet A P := (hm A hA).nullMeasurableSet
  have hpiece_int : Integrable (A.piecewise f₁ f₂) P :=
    Integrable.piecewise hAn hf₁.integrableOn hf₂.integrableOn
  have hce_int : Integrable (A.piecewise P[f₁ | m] P[f₂ | m]) P :=
    Integrable.piecewise hAn integrable_condExp.integrableOn integrable_condExp.integrableOn
  have hpiece_sm : StronglyMeasurable[m] (A.piecewise P[f₁ | m] P[f₂ | m]) :=
    stronglyMeasurable_condExp.piecewise hA stronglyMeasurable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hpiece_int
    (fun _ _ _ ↦ hce_int.integrableOn)
    (fun s hs _ ↦ ?_) hpiece_sm.aestronglyMeasurable).symm
  have h1 : ∫ ω in s, A.piecewise P[f₁ | m] P[f₂ | m] ω ∂P =
      (∫ ω in s ∩ A, P[f₁ | m] ω ∂P) + ∫ ω in s \ A, P[f₂ | m] ω ∂P := by
    rw [← integral_add_compl (hm A hA) hce_int.integrableOn,
      Measure.restrict_restrict (hm A hA), Measure.restrict_restrict (hm A hA).compl,
      inter_comm A s, inter_comm Aᶜ s, Set.sdiff_eq]
    congr 1
    · refine setIntegral_congr_fun (hm _ (hs.inter hA)) fun ω hω ↦ ?_
      simp [Set.piecewise_eq_of_mem _ _ _ hω.2]
    · refine setIntegral_congr_fun (hm _ (hs.inter hA.compl)) fun ω hω ↦ ?_
      simp [Set.piecewise_eq_of_notMem _ _ _ hω.2]
  have h2 : ∫ ω in s, A.piecewise f₁ f₂ ω ∂P =
      (∫ ω in s ∩ A, f₁ ω ∂P) + ∫ ω in s \ A, f₂ ω ∂P := by
    rw [← integral_add_compl (hm A hA) hpiece_int.integrableOn,
      Measure.restrict_restrict (hm A hA), Measure.restrict_restrict (hm A hA).compl,
      inter_comm A s, inter_comm Aᶜ s, Set.sdiff_eq]
    congr 1
    · refine setIntegral_congr_fun (hm _ (hs.inter hA)) fun ω hω ↦ ?_
      simp [Set.piecewise_eq_of_mem _ _ _ hω.2]
    · refine setIntegral_congr_fun (hm _ (hs.inter hA.compl)) fun ω hω ↦ ?_
      simp [Set.piecewise_eq_of_notMem _ _ _ hω.2]
  rw [h1, h2, setIntegral_condExp hm hf₁ (hs.inter hA),
    setIntegral_condExp hm hf₂ (hs.diff hA)]

/-- A measurable function sandwiched `P`-a.e. between a constant `B` and an integrable function `g`
is `P`-integrable. -/
lemma integrable_of_ae_le_between {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} {B : ℝ} (hf_meas : AEStronglyMeasurable f P)
    (hg_int : Integrable g P) (hB : (fun _ : Ω ↦ B) ≤ᵐ[P] f) (hfg : f ≤ᵐ[P] g) :
    Integrable f P := by
  refine ((integrable_const |B|).add hg_int.norm).mono' hf_meas ?_
  filter_upwards [hB, hfg] with ω h1 h2
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le, Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · have hB0 := neg_abs_le B
    have hg0 := abs_nonneg (g ω)
    linarith
  · have hg1 := le_abs_self (g ω)
    have hB1 := abs_nonneg B
    linarith

/-- If `B ≤ f` everywhere and `f` is `P`-integrable, then `B ≤ P[f | m]` `(P.trim hm)`-a.e. -/
lemma ae_le_trim_condExp_const {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀) {B : ℝ} {f : Ω → ℝ}
    (hf_int : Integrable f P) (hB : ∀ ω, B ≤ f ω) :
    (fun _ : Ω ↦ B) ≤ᵐ[P.trim hm] P[f | m] := by
  have h1 := condExp_mono (m := m) (integrable_const B) hf_int (ae_of_all _ hB)
  rw [condExp_const hm B] at h1
  exact ae_le_trim_of_aemeasurable hm aemeasurable_const
    (stronglyMeasurable_condExp (μ := P) (m := m) (f := f).measurable.aemeasurable) h1

/-- A uniform lower bound `B ≤ v x u` yields a constant lower bound on `stageBigV`
simultaneously across all strict control prefixes, for `prefixLaw P X t ht`-a.e. `x`. -/
theorem ae_forall_bddBelow_stageBigV {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X)
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ B : ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ)
    (hB : ∀ x u, B ≤ v x u) {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u) {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u ∈ 𝒰,
      Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u (X ω))))) P) :
    ∀ᵐ x ∂prefixLaw P X t ht, ∀ w : Fin t → ℝ, B ≤ stageBigV P X v 𝒰 ht x w := by
  have hL0 := exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht 0 hInt0
  have hL1 : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧
      ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] fun x ↦
        stageLittleV P X v 𝒰 ht x (snocPrefix 0 (policyStageFun t ht u x)) :=
    ⟨fun _ ↦ B, aemeasurable_const, fun _ _ ↦
      (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
        (fun u hu ↦ (h𝒰_na u hu).measurable) ht hInt0 hv_hold hB).mono fun _ hx ↦ hx _⟩
  have h_rat : ∀ᵐ x ∂prefixLaw P X t ht, ∀ q : Fin t → ℚ,
      B ≤ stageBigV P X v 𝒰 ht x (ratVec q) := by
    rw [ae_all_iff]; intro q
    have hEssq := isFamilyEssInf_rawStageBigV h𝒰_ne h𝒰_na ht (ratVec q)
      (exists_lowerBound_stageLittleV_at_uPre hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1
        (ratVec q))
    have hBle := hEssq.le_ae aemeasurable_const fun _ ⟨u, _, hEq⟩ ↦ by
      rw [hEq]
      exact (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
        (fun u' hu' ↦ (h𝒰_na u' hu').measurable) ht hInt0 hv_hold hB).mono fun _ hx ↦ hx _
    filter_upwards [hBle, stageBigV_ae_eq_rawStageBigV hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0
      hL0 hL1 (ratVec q)] with x hbx hxeq
    exact hbx.trans_eq hxeq.symm
  filter_upwards [h_rat] with x hx w
  obtain ⟨r, hr_lim⟩ := exists_seq_ratVec_tendsto w
  exact ge_of_tendsto ((continuous_stageBigV P X v 𝒰 ht x).tendsto w |>.comp hr_lim)
    (Eventually.of_forall fun k ↦ hx (r k))

/-- Measurability of `x ↦ stageLittleV P X v 𝒰 ht (X_{:t} ω) (snocPrefix (g ω) (w (X ω)_t))`
with respect to `processSigma X t ht`. -/
lemma measurable_stageLittleV_snoc_trim {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} {X : Ω → Fin (T + 1) → ℝ}
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ}
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u) {t : ℕ} (ht : t ≤ T)
    {g : Ω → Fin t → ℝ} (hg : Measurable[processSigma X t ht] g)
    {w : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hw : w ∈ 𝒰) :
    Measurable[processSigma X t ht] (fun ω ↦
      stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω))
        (snocPrefix (g ω) (w (X ω) ⟨t, Nat.lt_succ_of_le ht⟩))) := by
  have hlast : Measurable[processSigma X t ht] (fun ω ↦ w (X ω) ⟨t, Nat.lt_succ_of_le ht⟩) := by
    have hcomp : (fun ω ↦ w (X ω) ⟨t, Nat.lt_succ_of_le ht⟩) =
        policyStageFun t ht w ∘ (fun ω ↦ prefixVec t ht (X ω)) :=
      funext fun ω ↦ (policyStageFun_comp_prefixVec (h𝒰_na w hw) t ht (X ω)).symm
    rw [hcomp]
    exact (measurable_policyStageFun (h𝒰_na w hw) t ht).comp (comap_measurable _)
  exact (measurable_stageLittleV P X v 𝒰 ht).comp (Measurable.prodMk (m := processSigma X t ht)
    ((isNonanticipative_self X).prefix_measurable t ht)
    (measurable_snocPrefix.comp (Measurable.prodMk (m := processSigma X t ht) hg hlast)))

/-- Uniform `(P.trim hm)`-a.e. lower bound `B` on `stageLittleV` evaluated at a stage-`t`
control extension. -/
lemma ae_le_trim_stageLittleV_snoc {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X)
    {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ B : ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ)
    (hB : ∀ x u, B ≤ v x u) {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u)
    {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {g : Ω → Fin t → ℝ} (hg : Measurable[processSigma X t ht] g)
    {w : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hw : w ∈ 𝒰) :
    (fun _ : Ω ↦ B) ≤ᵐ[P.trim (processSigma_le X t ht hX)] fun ω ↦
      stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω))
        (snocPrefix (g ω) (w (X ω) ⟨t, Nat.lt_succ_of_le ht⟩)) :=
  ae_le_trim_of_aemeasurable (processSigma_le X t ht hX) aemeasurable_const
    (measurable_stageLittleV_snoc_trim h𝒰_na ht hg hw).aemeasurable
    ((ae_comp_prefixVec_of_ae_prefixLaw hX ht
      (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
        (fun u' hu' ↦ (h𝒰_na u' hu').measurable) ht hInt0 hv_hold hB)).mono
      fun _ hx ↦ hx _)

/-- Measurability of `ω ↦ strictPrefixVec t ht ((u ∘ X) ω)` with respect to
`processSigma X t ht`. -/
lemma measurable_strictPrefix_policy {Ω : Type*} {T : ℕ}
    {X : Ω → Fin (T + 1) → ℝ}
    {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u) {t : ℕ} (ht : t ≤ T)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    Measurable[processSigma X t ht] (fun ω ↦ strictPrefixVec t ht ((u ∘ X) ω)) :=
  ((@measurable_pi_iff (Fin (t + 1) → ℝ) (Fin t) (fun _ ↦ ℝ) _ _ _).mpr
    fun i : Fin t ↦ measurable_pi_apply (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (t + 1))).comp
    (((h𝒰_na u hu).isNonanticipative_comp X).prefix_measurable t ht)

end StageGluing

section ValueProcessBounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X)
  {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ B : ℝ}
  (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ)
  (hB : ∀ x u, B ≤ v x u)
  {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty)
  (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u)

include hX hv_meas hv_hold hB h𝒰_ne h𝒰_na

/-- **Upper bound from Figure 2**: for any feasible nonanticipative policy
`u ∈ 𝒰` (`U = u ∘ X`), $\boldsymbol{v}_t^U \le \mathbb{E}[v(X, U) \mid X_{:t}]$ $P$-a.s. -/
theorem valueProcessLittle_ae_le_condExp {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰)
    (hInt_self : Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    valueProcessLittle P X v 𝒰 ht (u ∘ X) ≤ᵐ[P]
      P[fun ω ↦ v (X ω) (u (X ω)) | processSigma X t ht] := by
  let μ_t := prefixLaw P X t ht
  have h𝒰_meas : ∀ u' ∈ 𝒰, Measurable u' := fun u' hu' ↦ (h𝒰_na u' hu').measurable
  have hL0 := exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht 0 hInt0
  have hbd : ∀ w₁ w₂, dist w₁ w₂ ≤ δ → ∀ᵐ x ∂μ_t,
      |stageCondExpFun P X v ht w₁ u x - stageCondExpFun P X v ht w₂ u x| ≤
        C * dist w₁ w₂ ^ α :=
    fun _ _ hw ↦ stageCondExpFun_local_bound_ae hX hv_meas hv_hold ht (h𝒰_meas u hu)
      (hInt0 u hu) hw
  obtain ⟨h_u, hh_meas, hh_mod, hh_cont, hh_prop⟩ :=
    exists_measurable_locallyHolder_version_of_local_ae_bound μ_t
      hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 (fun w ↦ measurable_stageCondExpFun P X v ht w u) hbd
  have hh_hold : ∀ᵐ x ∂μ_t, ∀ w₁ w₂, dist w₁ w₂ ≤ δ →
      |h_u x w₁ - h_u x w₂| ≤ C * dist w₁ w₂ ^ α :=
    (hh_prop C α δ hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 hbd).2
  have hrat : ∀ᵐ x ∂μ_t, ∀ q : Fin (t + 1) → ℚ,
      stageLittleV P X v 𝒰 ht x (ratVec q) ≤ h_u x (ratVec q) := by
    rw [ae_all_iff]; intro q
    have h1 := stageLittleV_ae_eq_rawStageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht
      hInt0 hL0 (ratVec q)
    have h2 := (isFamilyEssInf_rawStageLittleV h𝒰_ne ht (ratVec q)
      (exists_lowerBound_stageCondExpFun_at_uPre hX hv_meas hv_hold h𝒰_meas ht hInt0 hL0
        (ratVec q))).ae_le ⟨u, hu, rfl⟩
    filter_upwards [h1, h2, hh_mod (ratVec q)] with x hx1 hx2 hx3
    exact hx1.le.trans (hx2.trans_eq hx3.symm)
  have hle_all : ∀ᵐ x ∂μ_t, ∀ w : Fin (t + 1) → ℝ, stageLittleV P X v 𝒰 ht x w ≤ h_u x w := by
    filter_upwards [hrat] with x hx w
    obtain ⟨r, hr_lim⟩ := exists_seq_ratVec_tendsto w
    exact le_of_tendsto_of_tendsto ((continuous_stageLittleV P X v 𝒰 ht x).tendsto w |>.comp
      hr_lim) ((hh_cont x).tendsto w |>.comp hr_lim) (Eventually.of_forall fun k ↦ hx (r k))
  let g : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) :=
    fun xPre ↦ prefixVec t ht (u (concatPrefixSuffix ht xPre 0))
  have hg_meas : Measurable g := (measurable_prefixVec t ht).comp
    ((h𝒰_na u hu).measurable.comp (measurable_concatPrefixSuffix_left ht 0))
  have hg_eq (ω : Ω) : prefixVec t ht (u (X ω)) = g (prefixVec t ht (X ω)) :=
    prefixVec_nonanticipative_eq (h𝒰_na u hu) t ht (X ω)
  have hF : (fun ω ↦ v (X ω) (concatPrefixSuffix ht (g (prefixVec t ht (X ω)))
      (suffixVec t ht (u (X ω))))) = fun ω ↦ v (X ω) (u (X ω)) := by
    ext ω; rw [← hg_eq, concatPrefixSuffix_prefixVec_suffixVec]
  have hInt_g : Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht (g (prefixVec t ht (X ω)))
      (suffixVec t ht (u (X ω))))) P := by
    rw [hF]; exact hInt_self
  have hsubst := stageCondExpFun_subst hX hv_meas hv_hold ht (h𝒰_meas u hu) (hInt0 u hu)
    hg_meas hInt_g hh_meas hh_mod hh_hold
  rw [hF] at hsubst
  filter_upwards [ae_comp_prefixVec_of_ae_prefixLaw hX ht hle_all, hsubst] with ω h1 h2
  rw [valueProcessLittle_def, Function.comp_apply, hg_eq]
  exact (h1 (g (prefixVec t ht (X ω)))).trans_eq h2

/-- **Theorem 4.9 first identity (Eq. (4.11))**: for any feasible policy
`u ∈ 𝒰` (`U = u ∘ X`), $\boldsymbol{V}_t^U$ equals the conditional essential infimum of
$v_t(X_{:t}, U_{:t-1}, \tilde{u}_t(X_{:t}))$ over $\tilde{u} \in \mathcal{U}$. -/
theorem thm8_first_eq {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    valueProcessBig P X v 𝒰 ht (u ∘ X) =ᵐ[P]
      familyEssInf (P.trim (processSigma_le X t ht hX))
        {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦
          stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω))
            (snocPrefix (strictPrefixVec t ht ((u ∘ X) ω))
              (u' (X ω) ⟨t, Nat.lt_succ_of_le ht⟩))} :=
  valueProcessBig_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht hInt0
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht 0 hInt0) h𝒰_na
    ⟨fun _ ↦ B, aemeasurable_const, fun _ _ ↦
      (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
        (fun w hw ↦ (h𝒰_na w hw).measurable) ht hInt0 hv_hold hB).mono fun _ hx ↦ hx _⟩
    ((h𝒰_na u hu).isNonanticipative_comp X)

/-- Almost-everywhere comparison $\boldsymbol{V}_t^U \le \boldsymbol{v}_t^U$ from Eq. (4.11).
-/
theorem valueProcessBig_ae_le_valueProcessLittle {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰) :
    valueProcessBig P X v 𝒰 ht (u ∘ X) ≤ᵐ[P] valueProcessLittle P X v 𝒰 ht (u ∘ X) := by
  have hm := processSigma_le X t ht hX
  have heq := thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0 hu
  have hg := measurable_strictPrefix_policy (X := X) h𝒰_na ht hu
  refine heq.le.trans (ae_le_of_ae_le_trim (μ := P) (hm := hm) ?_)
  exact familyEssInf_ae_le (μ := P.trim hm)
    (by rintro _ ⟨u', hu', rfl⟩
        exact (measurable_stageLittleV_snoc_trim (P := P) (v := v) h𝒰_na ht hg hu').aemeasurable)
    ⟨fun _ ↦ B, aemeasurable_const, by
      rintro _ ⟨u', hu', rfl⟩
      exact ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0 hg hu'⟩
    ⟨u, hu, funext fun ω ↦ by simp [valueProcessLittle_def]⟩

/-- Uniform `P`-almost-everywhere lower bound `B ≤ v_t^U`. -/
theorem ae_valueProcessLittle_ge {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} :
    (fun _ : Ω ↦ B) ≤ᵐ[P] valueProcessLittle P X v 𝒰 ht (u ∘ X) :=
  (ae_comp_prefixVec_of_ae_prefixLaw hX ht
    (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
      (fun u' hu' ↦ (h𝒰_na u' hu').measurable) ht hInt0 hv_hold hB)).mono
    fun _ hx ↦ hx _

/-- Uniform `P`-almost-everywhere lower bound `B ≤ V_t^U`. -/
theorem ae_valueProcessBig_ge {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} :
    (fun _ : Ω ↦ B) ≤ᵐ[P] valueProcessBig P X v 𝒰 ht (u ∘ X) :=
  (ae_comp_prefixVec_of_ae_prefixLaw hX ht
    (ae_forall_bddBelow_stageBigV hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0)).mono
    fun _ hx ↦ hx _

/-- Bochner integrability of $\boldsymbol{v}_t^U$ for any feasible nonanticipative policy `u ∈ 𝒰`.
-/
theorem integrable_valueProcessLittle {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰)
    (hInt_self : Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    Integrable (valueProcessLittle P X v 𝒰 ht (u ∘ X)) P := by
  have hm := processSigma_le X t ht hX
  have hmeas : Measurable (valueProcessLittle P X v 𝒰 ht (u ∘ X)) :=
    (measurable_valueProcessLittle P X v 𝒰 ht
      ((h𝒰_na u hu).isNonanticipative_comp X)).mono hm le_rfl
  exact integrable_of_ae_le_between hmeas.aestronglyMeasurable
    (integrable_condExp : Integrable P[fun ω ↦ v (X ω) (u (X ω)) | processSigma X t ht] P)
    (ae_valueProcessLittle_ge hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0)
    (valueProcessLittle_ae_le_condExp hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0 hu hInt_self)

/-- Bochner integrability of $\boldsymbol{V}_t^U$ for any feasible nonanticipative policy `u ∈ 𝒰`.
-/
theorem integrable_valueProcessBig {t : ℕ} (ht : t ≤ T)
    (hInt0 : ∀ u' ∈ 𝒰, Integrable
      (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u' (X ω))))) P)
    {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu : u ∈ 𝒰)
    (hInt_self : Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    Integrable (valueProcessBig P X v 𝒰 ht (u ∘ X)) P := by
  have hm := processSigma_le X t ht hX
  have hmeas : Measurable (valueProcessBig P X v 𝒰 ht (u ∘ X)) :=
    (measurable_valueProcessBig P X v 𝒰 ht
      ((h𝒰_na u hu).isNonanticipative_comp X)).mono hm le_rfl
  exact integrable_of_ae_le_between hmeas.aestronglyMeasurable
    (integrable_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0 hu hInt_self)
    (ae_valueProcessBig_ge hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0)
    (valueProcessBig_ae_le_valueProcessLittle hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht hInt0 hu)

end ValueProcessBounds

end

end Papers.arxiv_2102_07464
