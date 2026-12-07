module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10947.VaRLsmConsistency

/-!
# Constant-Initial-State Sample LSM Consistency (`arXiv:2101.10947v2`)

This module provides the constant-$S_0$ ($\mathcal{F}_0 = \{\emptyset, \Omega\}$) companions
to Theorem 1 and Theorem 3,
projecting onto $\mathcal{B}_{0,0} = \mathrm{span}\{1\}$ at $t = 0$ and onto $N$ basis functions
for $1 \le t$ via `idealLsmValueConstInit` and `lsmValueConstInit`, so that Gram-matrix
positive definiteness and basis-function $L^2$/measurability hypotheses are only required for
$1 \le t$.

## Main declarations

* `Papers.arxiv_2101_10947.tendstoInMeasure_condL2Norm_idealLsmValue_const_init`
* `Papers.arxiv_2101_10947.tendstoInMeasure_condL2Norm_idealLsmValue_var_const_init`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2101_10947

section ConstInitSampleConsistency

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma idealGramMatrix_zero_posDef (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) :
    (idealGramMatrix P Φt St 0).PosDef := by
  rw [Matrix.PosDef]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    rfl
  · intro v hv
    have hquad : (v.sum fun i xi ↦ v.sum fun j xj ↦
        star xi * idealGramMatrix P Φt St 0 i j * xj) = (v 0) ^ 2 := by
      rw [Finsupp.sum_eq_single 0
        (fun i _ hi ↦ by
          exfalso; exact hi (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2))))
        (fun _ ↦ by simp)]
      rw [Finsupp.sum_eq_single 0
        (fun j _ hj ↦ by
          exfalso; exact hj (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.2))))
        (fun _ ↦ by simp)]
      simp only [star_trivial, idealGramMatrix_apply, basisVec_zero, mul_one, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
      ring
    rw [hquad]
    have hv0 : v 0 ≠ 0 := by
      intro h0
      exact hv (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
    exact sq_pos_of_ne_zero hv0

private lemma basisVec_constInit_measurable {T d : ℕ} (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (N : ℕ)
    (hbasis_meas : ∀ (t : Fin T) (j : Fin (N + 1)), 1 ≤ t.val →
      Measurable (fun s : Fin d → ℝ ↦ basisVec (Φ t) N s j)) :
    ∀ (t : Fin T) (j : Fin ((if t.val = 0 then 0 else N) + 1)),
      Measurable (fun s : Fin d → ℝ ↦ basisVec (Φ t) (if t.val = 0 then 0 else N) s j) := by
  intro t
  generalize hm : (if t.val = 0 then 0 else N) = m
  by_cases ht0 : t.val = 0
  · have h0 : m = 0 := hm.symm.trans (ite_eq_left_iff.mpr fun h ↦ absurd ht0 h)
    subst h0
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp only [basisVec_zero]
    exact measurable_const
  · have hN : m = N := hm.symm.trans (ite_eq_right_iff.mpr fun h ↦ absurd h ht0)
    subst hN
    exact fun j ↦ hbasis_meas t j (Nat.one_le_iff_ne_zero.mpr ht0)

private lemma basisVec_constInit_inCondL2 {P : Measure Ω} [IsProbabilityMeasure P]
    {T d : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ) (N : ℕ)
    (hbasis_L2 : ∀ (t : Fin T) (j : Fin (N + 1)), 1 ≤ t.val →
      InCondL2 P (H t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j)) :
    ∀ (t : Fin T) (j : Fin ((if t.val = 0 then 0 else N) + 1)),
      InCondL2 P (H t.castSucc)
        (fun ω ↦ basisVec (Φ t) (if t.val = 0 then 0 else N) (S t.castSucc ω) j) := by
  intro t
  generalize hm : (if t.val = 0 then 0 else N) = m
  by_cases ht0 : t.val = 0
  · have h0 : m = 0 := hm.symm.trans (ite_eq_left_iff.mpr fun h ↦ absurd ht0 h)
    subst h0
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp only [basisVec_zero]
    exact ⟨aestronglyMeasurable_const, memLp_const 1⟩
  · have hN : m = N := hm.symm.trans (ite_eq_right_iff.mpr fun h ↦ absurd h ht0)
    subst hN
    exact fun j ↦ hbasis_L2 t j (Nat.one_le_iff_ne_zero.mpr ht0)

private lemma idealGramMatrix_constInit_posDef {P : Measure Ω} [IsProbabilityMeasure P]
    {T d : ℕ} (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ) (N : ℕ)
    (hgram_pos : ∀ t : Fin T, 1 ≤ t.val → (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef) :
    ∀ t : Fin T,
      (idealGramMatrix P (Φ t) (S t.castSucc) (if t.val = 0 then 0 else N)).PosDef := by
  intro t
  generalize hm : (if t.val = 0 then 0 else N) = m
  by_cases ht0 : t.val = 0
  · have h0 : m = 0 := hm.symm.trans (ite_eq_left_iff.mpr fun h ↦ absurd ht0 h)
    subst h0; exact idealGramMatrix_zero_posDef P (Φ t) (S t.castSucc)
  · have hN : m = N := hm.symm.trans (ite_eq_right_iff.mpr fun h ↦ absurd h ht0)
    subst hN; exact hgram_pos t (Nat.one_le_iff_ne_zero.mpr ht0)

private lemma idealLsmValueConstInit_eq_byStep (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    idealLsmValueConstInit P Φ S φ L N =
      idealLsmValueByStep P Φ S φ L (fun t ↦ if t.val = 0 then 0 else N) := by
  funext t
  induction t using Fin.reverseInduction with
  | last => rw [idealLsmValueConstInit_terminal, idealLsmValueByStep_terminal]
  | cast t ih => rw [idealLsmValueConstInit_step, idealLsmValueByStep_step, ih]

private lemma lsmValueConstInit_eq_byStep {T d M : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (D_sample : Fin T → Ω → Fin M → Fin d → ℝ)
    (evalSample : Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    lsmValueConstInit Φ S D_sample evalSample φ L N =
      lsmValueByStep Φ S D_sample evalSample φ L (fun t ↦ if t.val = 0 then 0 else N) := by
  funext t
  induction t using Fin.reverseInduction with
  | last => rw [lsmValueConstInit_terminal, lsmValueByStep_terminal]
  | cast t ih => funext ω; rw [lsmValueConstInit_step, lsmValueByStep_step, ih]

/-- **Theorem 1 (constant-$S_0$ companion)**:
when $S_0$ is deterministic ($\mathcal{F}_0 = \{\emptyset, \Omega\}$), projecting onto
$\mathcal{B}_{0,0} = \mathrm{span}\{1\}$ at $t = 0$ and onto $N$ basis functions for $1 \le t$ via
`idealLsmValueConstInit` and `lsmValueConstInit` yields convergence in probability as $M \to \infty$
requiring basis $L^2$/measurability and Gram-matrix positive definiteness only for `1 ≤ t`. -/
theorem tendstoInMeasure_condL2Norm_idealLsmValue_const_init {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (S_seq : ℕ → Ω → Fin (T + 1) → Fin d → ℝ)
    (evalSample : (M : ℕ) → Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ)
    (hindep_seq : iIndepFun S_seq P)
    (hident_seq : ∀ (i : ℕ) (t : Fin (T + 1)), IdentDistrib (fun ω ↦ S_seq i ω t) (S t) P P)
    (mH0 : MeasurableSpace Ω) (hmH0 : mH0 ≤ m0)
    (mFuture : Fin T → MeasurableSpace Ω) (hmFut : ∀ t : Fin T, mFuture t ≤ mH0)
    (hbasis_meas : ∀ (t : Fin T) (j : Fin (N + 1)), 1 ≤ t.val →
      Measurable (fun s : Fin d → ℝ ↦ basisVec (Φ t) N s j))
    (hbasis_L2 : ∀ (t : Fin T) (j : Fin (N + 1)), 1 ≤ t.val →
      InCondL2 P (H t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ t : Fin T, 1 ≤ t.val →
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hL : ∀ t : Fin T, InCondL2 P (H t.succ) (L t))
    (hφ_L2 : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (H t.succ) Z → InCondL2 P (H t.castSucc) (φ t Z))
    (hφ_cont : ∀ t : Fin T, IsL2Continuous P (H t.succ) mH0 (φ t))
    (hmarkov_ideal : ∀ t : Fin T, ∃ zt : (Fin d → ℝ) → ℝ,
      Measurable zt ∧
        φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) = fun ω ↦ zt (S t.castSucc ω))
    (hsample_meas : ∀ (M : ℕ) (t : Fin T) (j : Fin ((if t.val = 0 then 0 else N) + 1)),
      StronglyMeasurable[mH0]
        (fun ω ↦ sampleOlsBeta (Φ t) (if t.val = 0 then 0 else N) M
          (fun i : Fin M ↦ S_seq i ω t.castSucc)
          (fun i : Fin M ↦ evalSample M t ω i
            (φ t (L t + lsmValueConstInit Φ S (fun s ω' i' ↦ S_seq i' ω' s.castSucc)
              (evalSample M) φ L N t.succ))) j))
    (hsample_prod_L2 : ∀ (M : ℕ) (t : Fin T) (j : Fin ((if t.val = 0 then 0 else N) + 1)),
      InCondL2 P (H t.castSucc)
        (fun ω ↦ sampleOlsBeta (Φ t) (if t.val = 0 then 0 else N) M
          (fun i : Fin M ↦ S_seq i ω t.castSucc)
          (fun i : Fin M ↦ evalSample M t ω i
            (φ t (L t + lsmValueConstInit Φ S (fun s ω' i' ↦ S_seq i' ω' s.castSucc)
              (evalSample M) φ L N t.succ))) j *
          basisVec (Φ t) (if t.val = 0 then 0 else N) (S t.castSucc ω) j))
    (hcond_mom_step : ∀ (M : ℕ) (t : Fin T) (zt : (Fin d → ℝ) → ℝ),
      (φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) = fun ω ↦ zt (S t.castSucc ω)) →
      ∀ i : Fin M,
        MemLp (fun ω ↦ evalSample M t ω i
          (φ t (L t + lsmValueConstInit Φ S (fun s ω' k ↦ S_seq k ω' s.castSucc)
            (evalSample M) φ L N t.succ)) - zt (S_seq i ω t.castSucc)) 2 P ∧
        P[fun ω' ↦ (evalSample M t ω' i
          (φ t (L t + lsmValueConstInit Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
            (evalSample M) φ L N t.succ)) - zt (S_seq i ω' t.castSucc)) ^ 2 | mFuture t] =ᵐ[P]
          P[fun ω' ↦ (φ t (L t + lsmValueConstInit Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
            (evalSample M) φ L N t.succ) ω' -
            φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) ω') ^ 2 | mFuture t])
    (hZM_fut : ∀ (M : ℕ) (t : Fin T),
      P[fun ω' ↦ (φ t (L t + lsmValueConstInit Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
          (evalSample M) φ L N t.succ) ω' -
          φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) ω') ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (φ t (L t + lsmValueConstInit Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
          (evalSample M) φ L N t.succ) ω' -
          φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) ω') ^ 2 | mFuture t]) :
    ∀ t : Fin (T + 1),
      TendstoInMeasure P
        (fun M : ℕ ↦ condL2Norm P mH0
          (idealLsmValueConstInit P Φ S φ L N t -
            lsmValueConstInit Φ S (fun s ω i ↦ S_seq i ω s.castSucc) (evalSample M) φ L N t))
        atTop 0 := by
  simp_rw [idealLsmValueConstInit_eq_byStep, lsmValueConstInit_eq_byStep] at *
  exact tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue_byStep
    Φ S S_seq evalSample φ L (fun t ↦ if t.val = 0 then 0 else N) hindep_seq hident_seq mH0 hmH0
    mFuture hmFut (basisVec_constInit_measurable Φ N hbasis_meas)
    (basisVec_constInit_inCondL2 Φ S N hbasis_L2) (idealGramMatrix_constInit_posDef Φ S N hgram_pos)
    hL hφ_L2 hφ_cont hmarkov_ideal hsample_meas hsample_prod_L2 hcond_mom_step hZM_fut

/-- **Theorem 3 (constant-$S_0$ companion)**:
when $S_0$ is deterministic ($\mathcal{F}_0 = \{\emptyset, \Omega\}$), projecting onto
$\mathcal{B}_{0,0} = \mathrm{span}\{1\}$ at $t = 0$ and onto $N$ basis functions for $1 \le t$ via
`idealLsmValueConstInit` and `lsmValueConstInit` yields simulation convergence in probability for
$\phi_{t,\alpha}$ (`condCostOfCapitalVaR`) as $M \to \infty$, requiring basis
$L^2$/measurability and Gram-matrix positive definiteness only for `1 ≤ s`. -/
theorem tendstoInMeasure_condL2Norm_idealLsmValue_var_const_init {P : Measure Ω}
    [IsProbabilityMeasure P] {T d : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (S_seq : ℕ → Ω → Fin (T + 1) → Fin d → ℝ)
    (evalSample : (M : ℕ) → Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (N : ℕ)
    (hindep_seq : iIndepFun S_seq P)
    (hident_seq : ∀ (i : ℕ) (t : Fin (T + 1)), IdentDistrib (fun ω ↦ S_seq i ω t) (S t) P P)
    {mH0 : MeasurableSpace Ω}
    (hm0t : ∀ t : Fin T, mH0 ≤ H t.castSucc) (hH : ∀ t : Fin (T + 1), H t ≤ m0)
    (hmH0 : mH0 ≤ m0)
    (mFuture : Fin T → MeasurableSpace Ω) (hmFut : ∀ t : Fin T, mFuture t ≤ mH0)
    (hindep_SH0 : ∀ s : Fin T, Indep (MeasurableSpace.comap (S s.castSucc) inferInstance) mH0 P)
    (hS_meas : ∀ s : Fin T, @Measurable Ω _ m0 _ (S s.castSucc))
    (hL : ∀ t : Fin T, InCondL2 P (H t.succ) (L t))
    (hbasis_L2 : ∀ (s : Fin T) (j : Fin (N + 1)), 1 ≤ s.val →
      InCondL2 P (H s.castSucc) (fun ω ↦ basisVec (Φ s) N (S s.castSucc ω) j))
    (hbasis_meas : ∀ (s : Fin T) (j : Fin (N + 1)), 1 ≤ s.val →
      Measurable (fun x : Fin d → ℝ ↦ basisVec (Φ s) N x j))
    (hgram_pos : ∀ s : Fin T, 1 ≤ s.val → (idealGramMatrix P (Φ s) (S s.castSucc) N).PosDef)
    (hmarkov_ideal : ∀ t : Fin T, ∃ zt : (Fin d → ℝ) → ℝ,
      Measurable zt ∧
      condCostOfCapitalVaR P (H t.castSucc) (η t) α
        (L t + idealLsmValueConstInit P Φ S
          (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) =
        fun ω ↦ zt (S t.castSucc ω))
    (hsample_meas : ∀ (M : ℕ) (s : Fin T) (j : Fin ((if s.val = 0 then 0 else N) + 1)),
      StronglyMeasurable[mH0]
        (fun ω ↦ sampleOlsBeta (Φ s) (if s.val = 0 then 0 else N) M
          (fun i : Fin M ↦ S_seq i ω s.castSucc)
          (fun i ↦ evalSample M s ω i
            (condCostOfCapitalVaR P (H s.castSucc) (η s) α
              (L s + lsmValueConstInit Φ S (fun r ω' i' ↦ S_seq i' ω' r.castSucc) (evalSample M)
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N s.succ))) j))
    (hsample_prod_L2 : ∀ (M : ℕ) (s : Fin T) (j : Fin ((if s.val = 0 then 0 else N) + 1)),
      InCondL2 P (H s.castSucc)
        (fun ω ↦ sampleOlsBeta (Φ s) (if s.val = 0 then 0 else N) M
          (fun i : Fin M ↦ S_seq i ω s.castSucc)
          (fun i ↦ evalSample M s ω i
            (condCostOfCapitalVaR P (H s.castSucc) (η s) α
              (L s + lsmValueConstInit Φ S (fun r ω' i' ↦ S_seq i' ω' r.castSucc) (evalSample M)
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N s.succ))) j *
          basisVec (Φ s) (if s.val = 0 then 0 else N) (S s.castSucc ω) j))
    (hcond_mom_step : ∀ (M : ℕ) (t : Fin T) (zt : (Fin d → ℝ) → ℝ),
      (condCostOfCapitalVaR P (H t.castSucc) (η t) α
        (L t + idealLsmValueConstInit P Φ S
          (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) =
        fun ω ↦ zt (S t.castSucc ω)) →
      ∀ i : Fin M,
        MemLp (fun ω ↦ evalSample M t ω i
          (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValueConstInit Φ S (fun r ω' k ↦ S_seq k ω' r.castSucc)
              (evalSample M) (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ)) -
          zt (S_seq i ω t.castSucc)) 2 P ∧
        P[fun ω' ↦ (evalSample M t ω' i
          (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValueConstInit Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
              (evalSample M) (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ)) -
          zt (S_seq i ω' t.castSucc)) ^ 2 | mFuture t] =ᵐ[P]
          P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValueConstInit Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
              (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω' -
            condCostOfCapitalVaR P (H t.castSucc) (η t) α
              (L t + idealLsmValueConstInit P Φ S
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω') ^ 2 |
            mFuture t])
    (hZM_fut : ∀ (M : ℕ) (t : Fin T),
      P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
          (L t + lsmValueConstInit Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
            (evalSample M)
            (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω' -
          condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + idealLsmValueConstInit P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc)
                (η r) α) L N t.succ) ω') ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
          (L t + lsmValueConstInit Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
            (evalSample M)
            (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω' -
          condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + idealLsmValueConstInit P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω') ^ 2 |
          mFuture t])
    (hcont_all : ∀ (t : Fin T) (v : Fin (N + 1) → ℝ), ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(fun ω' ↦ L t ω' +
            if h : t.1 + 1 < T then
              ∑ j : Fin (N + 1), v j * basisVec (Φ ⟨t.1 + 1, h⟩) N (S t.succ ω') j
            else 0)) u ω)
        α) :
    ∀ t : Fin (T + 1),
      TendstoInMeasure P
        (fun M : ℕ ↦ condL2Norm P mH0
          (idealLsmValueConstInit P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t -
            lsmValueConstInit Φ S (fun r ω i ↦ S_seq i ω r.castSucc) (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t))
        atTop 0 := by
  simp_rw [idealLsmValueConstInit_eq_byStep, lsmValueConstInit_eq_byStep] at *
  refine tendstoInMeasure_condL2Norm_idealLsmValue_var_sub_lsmValue_byStep
    Φ S S_seq evalSample η hη hα L (fun t ↦ if t.val = 0 then 0 else N) hindep_seq hident_seq
    hm0t hH hmH0 mFuture hmFut hindep_SH0 hS_meas hL
    (basisVec_constInit_inCondL2 Φ S N hbasis_L2) (basisVec_constInit_measurable Φ N hbasis_meas)
    (idealGramMatrix_constInit_posDef Φ S N hgram_pos) hmarkov_ideal hsample_meas hsample_prod_L2
    hcond_mom_step hZM_fut fun t ht ↦ ?_
  have hne : (⟨t.1 + 1, ht⟩ : Fin T).val ≠ 0 := Nat.succ_ne_zero t.1
  have hif : (if (⟨t.1 + 1, ht⟩ : Fin T).val = 0 then 0 else N) = N :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hne
  intro v
  revert v
  rw [hif]
  intro v
  simpa [ht] using hcont_all t v

end ConstInitSampleConsistency

end Papers.arxiv_2101_10947
