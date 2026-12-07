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

public import Papers.arxiv_2101_10947.VaRConvergence

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Quantile

/-!
# Basis-Expansion LSM Consistency for Value-at-Risk (`arXiv:2101.10947v2`, Section 3.2)

This module formalizes Lemma 7 of Section 3.2 of Hampus Engsner,
*Least Squares Monte Carlo applied to Dynamic Monetary Utility Functions* (`arXiv:2101.10947v2`),
establishing $L^2(\mathbb{P})$ convergence (`tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue`)
and almost-sure $\mathcal{H}_0$-conditional $L^2$-norm convergence
(`tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae`) of the idealized (infinite-sample)
least-squares Monte Carlo value function $\widehat{V}_{N,t,\alpha}(L)$ to the true recursive
dynamic value $V_{t,\alpha}(L)$ as the basis dimension $N \to \infty$ under almost-sure quantile
continuity of the limit random variable at $u = \alpha$.

## Main declarations

* `Papers.arxiv_2101_10947.tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue`
* `Papers.arxiv_2101_10947.tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae`
* `Papers.arxiv_2101_10947.tendsto_condL2Norm_idealLsmValue_var_const_init`
* `Papers.arxiv_2101_10947.erratum_lem7_counterexample`

## Source correspondence

Source file: `HampusEngsner_20210412.tex` (`arXiv:2101.10947v2`):

* Lemma 7 (Section 3.2, lines 446–459; proof in Section 6, lines 956–980):
  `tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue`,
  `tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae`,
  `tendsto_condL2Norm_idealLsmValue_var_const_init`.

## Formalization notes

See `README.md` (`## Formalization Notes`) regarding the continuity assumption on the limit value
$V_{t+1,\alpha}(L)$ rather than the finite-$N$ projection $\widehat{V}_{N,t+1,\alpha}(L)$, and
`erratum_lem7_counterexample` below for a counterexample under finite-$N$ continuity alone.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2101_10947

section PrivateVaRBasisHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma integrable_sq_of_memLp_two_basis {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma memLp_finset_sum_basis {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma condL2Norm_ae_eq_const_of_inCondL2_basis {P : Measure Ω} [IsProbabilityMeasure P]
    {mG mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0) (hindep : Indep mG mH0 P)
    {Z : Ω → ℝ} (hZ : InCondL2 P mG Z) :
    condL2Norm P mH0 Z =ᵐ[P] fun _ ↦ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  let g : Ω → ℝ := hZ.1.mk Z
  have hZg : Z =ᵐ[P] g := hZ.1.ae_eq_mk
  have hind_g : Indep mH0 (MeasurableSpace.comap g inferInstance) P :=
    fun t1 t2 ht1 ⟨u, hu, htu⟩ ↦
      hindep.symm t1 t2 ht1 (htu ▸ hZ.1.stronglyMeasurable_mk.measurable hu)
  have hconst_g := condL2Norm_ae_eq_const_of_indep hmH0 (hZ.2.ae_eq hZg) hind_g
  have hsq_ae : (fun ω ↦ (Z ω) ^ 2) =ᵐ[P] fun ω ↦ (g ω) ^ 2 :=
    hZg.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hce_ae : P[fun ω ↦ (Z ω) ^ 2 | mH0] =ᵐ[P] P[fun ω ↦ (g ω) ^ 2 | mH0] :=
    condExp_congr_ae hsq_ae
  filter_upwards [hce_ae, hconst_g] with ω h1 h2
  rw [condL2Norm_apply, h1, ← condL2Norm_apply, h2, integral_congr_ae hsq_ae.symm]

private lemma basisVec_castSucc_var {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (M : ℕ)
    (s : Fin d → ℝ) (j : Fin (M + 1)) :
    basisVec Φt (M + 1) s j.castSucc = basisVec Φt M s j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change basisVec Φt (M + 1) s i.castSucc.succ = basisVec Φt M s i.succ
    simp [basisVec_succ]

private lemma linComb_basisVec_nested_var {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    {N0 N : ℕ} (hN : N0 ≤ N) (γ0 : Fin (N0 + 1) → ℝ) (s : Fin d → ℝ) :
    (∑ j : Fin (N + 1),
      (if h : j.val < N0 + 1 then γ0 ⟨j.val, h⟩ else 0) * basisVec Φt N s j) =
      ∑ j : Fin (N0 + 1), γ0 j * basisVec Φt N0 s j := by
  induction N, hN using Nat.le_induction with
  | base => exact Finset.sum_congr rfl fun j _ ↦ by simp only [j.isLt, ↓reduceDIte, Fin.eta]
  | succ m hle ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last (m + 1)).val < N0 + 1) := by simp only [Fin.val_last]; omega
    simp only [hlast, ↓reduceDIte, zero_mul, add_zero]
    rw [← ih]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castSucc, basisVec_castSucc_var]

private lemma idealGramMatrix_zero_var {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) :
    idealGramMatrix P Φt St 0 = 1 := by
  ext j k; fin_cases j; fin_cases k; simp [idealGramMatrix_apply, basisVec_zero]

private lemma idealProjection_zero_var {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (Z : Ω → ℝ) (ω : Ω) :
    idealProjection P Φt St 0 Z ω = ∫ ω', Z ω' ∂P := by
  simp [idealProjection_apply, idealBeta_def, idealGramMatrix_zero_var, idealCrossVec_apply,
    basisVec_zero]

private lemma ae_eq_const_of_inCondL2_bot_var {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : InCondL2 P ⊥ Z) : ∃ c : ℝ, Z =ᵐ[P] fun _ ↦ c := by
  let g : Ω → ℝ := hZ.1.mk Z
  have hg_sm : StronglyMeasurable[⊥] g := hZ.1.stronglyMeasurable_mk
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
    rw [measure_univ] at h0; exact one_ne_zero h0
  have huniv : g ⁻¹' {g ω₀} = Set.univ := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp
        (hg_sm.measurable (measurableSet_singleton (g ω₀))) with h0 | h1
    · exfalso; have hmem : ω₀ ∈ g ⁻¹' {g ω₀} := rfl; rw [h0] at hmem; exact hmem
    · exact h1
  refine ⟨g ω₀, hZ.1.ae_eq_mk.mono fun ω hω ↦ ?_⟩
  have hmem : ω ∈ g ⁻¹' {g ω₀} := huniv.symm ▸ Set.mem_univ ω
  exact hω.trans hmem

private lemma sq_integral_le_integral_sq_var {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  let c : ℝ := ∫ ω, f ω ∂P
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P := integrable_sq_of_memLp_two_basis hf
  have hvar : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω) ^ 2 - 2 * c * f ω + c ^ 2 :=
    funext fun _ ↦ by ring
  have hint12 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * c * f ω) P := hf2.sub (hf1.const_mul (2 * c))
  rw [hexp, integral_add hint12 (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const] at hvar
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hvar
  dsimp [c] at hvar; nlinarith

private lemma inCondL2_idealProjection_var {P : Measure Ω} {d : ℕ} {mF : MeasurableSpace Ω}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ) (Z : Ω → ℝ)
    (hbasis : ∀ j : Fin (N + 1), InCondL2 P mF (fun ω ↦ basisVec Φt N (St ω) j)) :
    InCondL2 P mF (idealProjection P Φt St N Z) := by
  refine ⟨?_, memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis j).2.const_mul _⟩
  have heq_proj : idealProjection P Φt St N Z =
      fun ω ↦ ∑ j : Fin (N + 1), idealBeta P Φt St N Z j * basisVec Φt N (St ω) j := by
    ext ω; exact idealProjection_apply _ _ _ _ _ ω
  rw [heq_proj]
  have hsum_asm : ∀ s : Finset (Fin (N + 1)),
      AEStronglyMeasurable[mF]
        (fun ω ↦ ∑ j ∈ s, idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert a s ha ih =>
      have hstep : (fun ω ↦ ∑ j ∈ insert a s,
            idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) =
          (fun ω ↦ idealBeta P Φt St N Z a * basisVec Φt N (St ω) a) +
          (fun ω ↦ ∑ j ∈ s, idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hstep]
      exact ((hbasis a).1.const_mul _).add ih
  exact hsum_asm Finset.univ

private lemma tendsto_integral_sq_idealProjection_var_step {P : Measure Ω} {d : ℕ}
    {mF : MeasurableSpace Ω}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (hbasis_L2 : ∀ (N : ℕ) (j : Fin (N + 1)), InCondL2 P mF (fun ω ↦ basisVec Φt N (St ω) j))
    (hgram_pos : ∀ N : ℕ, (idealGramMatrix P Φt St N).PosDef)
    (hdense : ∀ {Z : Ω → ℝ}, InCondL2 P mF Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j) ^ 2 ∂P < ε)
    {Y : Ω → ℝ} {Yn : ℕ → Ω → ℝ}
    (hY_in : InCondL2 P mF Y) (hYn_L2 : ∀ N : ℕ, MemLp (Yn N) 2 P)
    (hφ_L2_conv : Tendsto (fun N : ℕ ↦ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (idealProjection P Φt St N (Yn N) ω - Y ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, γ0, hγ0⟩ := hdense hY_in (ε / 8) (by linarith)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hφ_L2_conv (ε / 16) (by linarith)
  refine ⟨max N0 N1, fun N hN ↦ ?_⟩
  let γ : Fin (N + 1) → ℝ := fun j ↦ if h : j.val < N0 + 1 then γ0 ⟨j.val, h⟩ else 0
  have hγ : ∀ ω : Ω,
      (∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j) =
        ∑ j : Fin (N0 + 1), γ0 j * basisVec Φt N0 (St ω) j :=
    fun ω ↦ linComb_basisVec_nested_var Φt (le_of_max_le_left hN) γ0 (St ω)
  let Phat : Ω → ℝ := idealProjection P Φt St N (Yn N)
  let B : Ω → ℝ := fun ω ↦ ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j
  have hY_L2 : MemLp Y 2 P := hY_in.2
  have hB_L2 : MemLp B 2 P :=
    memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 N j).2.const_mul (γ j)
  have hPhat_L2 : MemLp Phat 2 P := (inCondL2_idealProjection_var Φt St N (Yn N) (hbasis_L2 N)).2
  have hproj_opt : ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P ≤ ∫ ω, (Yn N ω - B ω) ^ 2 ∂P :=
    integral_sq_sub_idealProjection_le (P := P) (Φt := Φt) (St := St) (N := N)
      (fun j ↦ (hbasis_L2 N j).2) (hYn_L2 N) (hgram_pos N) γ
  have hYn_B : ∫ ω, (Yn N ω - B ω) ^ 2 ∂P ≤
      2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
    have hpt : (fun ω ↦ (Yn N ω - B ω) ^ 2) ≤
        fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2 := fun ω ↦ by
      dsimp only; nlinarith [sq_nonneg ((Yn N ω - Y ω) - (Y ω - B ω))]
    calc ∫ ω, (Yn N ω - B ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2) ∂P :=
          integral_mono (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hB_L2))
            (((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2).add
             ((integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2)) hpt
      _ = 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
          have hint1 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
          have hint2 : Integrable (fun ω ↦ 2 * (Y ω - B ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hPhat_Y : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P ≤
      2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
    have hpt : (fun ω ↦ (Phat ω - Y ω) ^ 2) ≤
        fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2 := fun ω ↦ by
      dsimp only; nlinarith [sq_nonneg ((Phat ω - Yn N ω) - (Yn N ω - Y ω))]
    calc ∫ ω, (Phat ω - Y ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2) ∂P :=
          integral_mono (integrable_sq_of_memLp_two_basis (hPhat_L2.sub hY_L2))
            (((integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2).add
             ((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2)) hpt
      _ = 2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
          have hint1 : Integrable (fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2
          have hint2 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hYn_Y_lt : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P < ε / 16 := by
    have h1 := hN1 N (le_of_max_le_right hN)
    have hnonneg : 0 ≤ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    have hsymm : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P = ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := by
      congr 1; ext ω; simp only [Pi.sub_apply]; ring
    linarith
  have hY_B_lt : ∫ ω, (Y ω - B ω) ^ 2 ∂P < ε / 8 := by
    have heqB : ∀ ω, B ω = ∑ j : Fin (N0 + 1), γ0 j * basisVec Φt N0 (St ω) j := hγ
    simpa only [heqB] using hγ0
  have hPhat_Yn_eq : ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P = ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P := by
    congr 1; ext ω; ring
  have htotal : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P < ε := lt_of_le_of_lt hPhat_Y (by linarith)
  have hnonneg_tot : 0 ≤ ∫ ω, (Phat ω - Y ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_tot]
  exact htotal

end PrivateVaRBasisHelpers

section VaRLsmBasisConsistency

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Lemma 7**: for the conditional Value-at-Risk cost-of-capital
operator $\phi_{t,\alpha}$ (`condCostOfCapitalVaR`), if $\bigcup_{N \in \mathbb{N}}
\mathcal{B}_{t,N}$ is $L^2(\mathbb{P})$-dense in $L^2(\mathcal{F}_t)$ and
$u \mapsto \mathrm{VaR}_{t,u}(-(L_{t+1} + V_{t+1,\alpha}(L)))$ is a.s. continuous at $u = \alpha$
for each $t \in \{0, \dots, T-1\}$, then
$$\lim_{N\to\infty} \big\|\widehat{V}_{N,t,\alpha}(L) - V_{t,\alpha}(L)\big\|_2 = 0.$$ -/
theorem tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.succ) Z →
      InCondL2 P (F t.castSucc) (condCostOfCapitalVaR P (H t.castSucc) (η t) α Z))
    (hcont : ∀ t : Fin T, ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(L t + timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t.succ))
          u ω) α)
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)),
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ),
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      InCondL2 P (F t)
        (timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t) ∧
      (∀ N : ℕ, InCondL2 P (F t)
        (idealLsmValue P Φ S (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t)) ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, (idealLsmValue P Φ S (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t ω -
          timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  let φ : Fin T → (Ω → ℝ) → (Ω → ℝ) :=
    fun s Z ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α Z
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [timePhiValue_terminal]
    refine ⟨inCondL2_zero P (F (Fin.last T)), fun N ↦ ?_, ?_⟩
    · rw [idealLsmValue_terminal]
      exact inCondL2_zero P (F (Fin.last T))
    · simp [idealLsmValue_terminal]
  | cast t ih =>
    obtain ⟨hV_F, hVhat_F, htend_next⟩ := ih
    have hV_step : InCondL2 P (F t.castSucc) (timePhiValue φ L t.castSucc) := by
      rw [timePhiValue_step]
      exact hφ_markov t ((hL t).add hV_F)
    have hVhat_step :
        ∀ N : ℕ, InCondL2 P (F t.castSucc) (idealLsmValue P Φ S φ L N t.castSucc) := by
      intro N
      rw [idealLsmValue_step]
      refine ⟨?_, memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 t N j).2.const_mul _⟩
      have heq_proj :
          idealProjection P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) =
            fun ω ↦ ∑ j : Fin (N + 1),
              idealBeta P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
                basisVec (Φ t) N (S t.castSucc ω) j := by
        ext ω; exact idealProjection_apply _ _ _ _ _ ω
      rw [heq_proj]
      have hsum_asm : ∀ s : Finset (Fin (N + 1)),
          AEStronglyMeasurable[F t.castSucc] (fun ω ↦ ∑ j ∈ s,
            idealBeta P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
              basisVec (Φ t) N (S t.castSucc ω) j) P := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [aestronglyMeasurable_const]
        | @insert a s ha ih =>
          have hstep : (fun ω ↦ ∑ j ∈ insert a s,
              idealBeta P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
                basisVec (Φ t) N (S t.castSucc ω) j) =
              (fun ω ↦ idealBeta P (Φ t) (S t.castSucc) N
                (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) a *
                basisVec (Φ t) N (S t.castSucc ω) a) +
              (fun ω ↦ ∑ j ∈ s, idealBeta P (Φ t) (S t.castSucc) N
                (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
                basisVec (Φ t) N (S t.castSucc ω) j) := by
            ext ω; simp [Finset.sum_insert ha]
          rw [hstep]
          exact ((hbasis_L2 t N a).1.const_mul _).add ih
      exact hsum_asm Finset.univ
    refine ⟨hV_step, hVhat_step, ?_⟩
    let X : Ω → ℝ := L t + timePhiValue φ L t.succ
    let Xn : ℕ → Ω → ℝ := fun N ↦ L t + idealLsmValue P Φ S φ L N t.succ
    let Y : Ω → ℝ := φ t X
    let Yn : ℕ → Ω → ℝ := fun N ↦ φ t (Xn N)
    have hX_F : InCondL2 P (F t.succ) X := (hL t).add hV_F
    have hX_H : InCondL2 P (H t.succ) X := ⟨hX_F.1.mono (hFH t.succ), hX_F.2⟩
    have hXn_F : ∀ N : ℕ, InCondL2 P (F t.succ) (Xn N) := fun N ↦ (hL t).add (hVhat_F N)
    have hY_F : InCondL2 P (F t.castSucc) Y := hφ_markov t hX_F
    have hYn_F : ∀ N : ℕ, InCondL2 P (F t.castSucc) (Yn N) := fun N ↦ hφ_markov t (hXn_F N)
    have hX_L2 : MemLp X 2 P := hX_H.2
    have hXn_L2 : ∀ N : ℕ, MemLp (Xn N) 2 P := fun N ↦ (hXn_F N).2
    have hY_L2 : MemLp Y 2 P := hY_F.2
    have hYn_L2 : ∀ N : ℕ, MemLp (Yn N) 2 P := fun N ↦ (hYn_F N).2
    have hXn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, (Xn N ω - X ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have heq_diff : ∀ N : ℕ,
          (∫ ω, (Xn N ω - X ω) ^ 2 ∂P) =
            ∫ ω, (idealLsmValue P Φ S φ L N t.succ ω - timePhiValue φ L t.succ ω) ^ 2 ∂P := by
        intro N
        congr 1; ext ω
        simp only [X, Xn, Pi.add_apply]
        ring
      simp_rw [heq_diff]
      exact htend_next
    have hYn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hconv_raw := condCostOfCapitalVaR_tendsto_L2 P (hH t.castSucc) (hη t)
        hX_L2 hXn_L2 hXn_tend hα (hcont t)
      convert hconv_raw using 3 with N
      ext ω
      dsimp only [Y, Yn, φ, Pi.sub_apply]
      ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, γ0, hγ0⟩ := hdense t hY_F (ε / 8) (by linarith)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hYn_tend (ε / 16) (by linarith)
    refine ⟨max N0 N1, fun N hN ↦ ?_⟩
    let γ : Fin (N + 1) → ℝ := fun j ↦ if h : j.val < N0 + 1 then γ0 ⟨j.val, h⟩ else 0
    have hγ : ∀ ω : Ω,
        (∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) =
          ∑ j : Fin (N0 + 1), γ0 j * basisVec (Φ t) N0 (S t.castSucc ω) j :=
      fun ω ↦ linComb_basisVec_nested_var (Φ t) (le_of_max_le_left hN) γ0 (S t.castSucc ω)
    let Phat : Ω → ℝ := idealProjection P (Φ t) (S t.castSucc) N (Yn N)
    let B : Ω → ℝ := fun ω ↦ ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j
    have hB_L2 : MemLp B 2 P :=
      memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 t N j).2.const_mul (γ j)
    have hPhat_L2 : MemLp Phat 2 P := by
      have heq_p : Phat = fun ω ↦ ∑ j : Fin (N + 1),
          idealBeta P (Φ t) (S t.castSucc) N (Yn N) j * basisVec (Φ t) N (S t.castSucc ω) j := by
        ext ω; exact idealProjection_apply _ _ _ _ _ ω
      rw [heq_p]
      exact memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 t N j).2.const_mul _
    have hproj_opt : ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P ≤ ∫ ω, (Yn N ω - B ω) ^ 2 ∂P :=
      integral_sq_sub_idealProjection_le (P := P) (Φt := Φ t) (St := S t.castSucc) (N := N)
        (fun j ↦ (hbasis_L2 t N j).2) (hYn_L2 N) (hgram_pos t N) γ
    have hYn_B : ∫ ω, (Yn N ω - B ω) ^ 2 ∂P ≤
        2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
      have hpt : (fun ω ↦ (Yn N ω - B ω) ^ 2) ≤
          fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2 := by
        intro ω; dsimp only; nlinarith [sq_nonneg ((Yn N ω - Y ω) - (Y ω - B ω))]
      calc ∫ ω, (Yn N ω - B ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2) ∂P :=
            integral_mono (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hB_L2))
              (((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2).add
               ((integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2)) hpt
        _ = 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
            have hint1 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
            have hint2 : Integrable (fun ω ↦ 2 * (Y ω - B ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2
            rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    have hPhat_Y : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P ≤
        2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
      have hpt : (fun ω ↦ (Phat ω - Y ω) ^ 2) ≤
          fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2 := by
        intro ω; dsimp only; nlinarith [sq_nonneg ((Phat ω - Yn N ω) - (Yn N ω - Y ω))]
      calc ∫ ω, (Phat ω - Y ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2) ∂P :=
            integral_mono (integrable_sq_of_memLp_two_basis (hPhat_L2.sub hY_L2))
              (((integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2).add
               ((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2)) hpt
        _ = 2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
            have hint1 : Integrable (fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2
            have hint2 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
            rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    have hYn_Y_lt : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P < ε / 16 := by
      have h1 := hN1 N (le_of_max_le_right hN)
      have hnonneg : 0 ≤ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
      have hsymm : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P = ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := by
        congr 1; ext ω; simp only [Pi.sub_apply]; ring
      linarith
    have hY_B_lt : ∫ ω, (Y ω - B ω) ^ 2 ∂P < ε / 8 := by
      have heqB : ∀ ω, B ω = ∑ j : Fin (N0 + 1), γ0 j * basisVec (Φ t) N0 (S t.castSucc ω) j := hγ
      simpa only [Y, X, timePhiValue_step, heqB] using hγ0
    have hPhat_Yn_eq : ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P = ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P := by
      congr 1; ext ω; ring
    have htotal : ∫ ω, (idealLsmValue P Φ S φ L N t.castSucc ω -
        timePhiValue φ L t.castSucc ω) ^ 2 ∂P < ε := by
      rw [idealLsmValue_step, timePhiValue_step]
      exact lt_of_le_of_lt hPhat_Y (by linarith)
    have hnonneg_tot : 0 ≤ ∫ ω, (idealLsmValue P Φ S φ L N t.castSucc ω -
        timePhiValue φ L t.castSucc ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_tot]
    exact htotal

/-- **Lemma 7 (almost-sure $\mathcal{H}_0$-conditional $L^2$-norm form)**:
under the hypotheses of `tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue` together with
independence of `F t` from `mH0`, for every time step `t`, the $\mathcal{H}_0$-conditional
$L^2$-norm `‖\widehat{V}_{N,t,\alpha}(L) - V_{t,\alpha}(L)‖_2` converges to `0` almost surely as
`N → ∞`. -/
theorem tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω} {mH0 : MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0) (hmH0 : mH0 ≤ m0)
    (hindep_FH0 : ∀ t, Indep (F t) mH0 P)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.succ) Z →
      InCondL2 P (F t.castSucc) (condCostOfCapitalVaR P (H t.castSucc) (η t) α Z))
    (hcont : ∀ t : Fin T, ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(L t + timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t.succ))
          u ω) α)
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)),
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ),
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦
          condL2Norm P mH0
            (idealLsmValue P Φ S (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t -
              timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t) ω)
          atTop (𝓝 0) := by
  intro t
  obtain ⟨hV, hVhat, htend⟩ := tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue
    hFH hH Φ S η hη hα L hL hφ_markov hcont hbasis_L2 hgram_pos hdense t
  let φ : Fin T → (Ω → ℝ) → (Ω → ℝ) :=
    fun s Z ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α Z
  have hconst : ∀ N : ℕ,
      condL2Norm P mH0 (idealLsmValue P Φ S φ L N t - timePhiValue φ L t) =ᵐ[P]
        fun _ ↦ Real.sqrt (∫ ω, (idealLsmValue P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P) :=
    fun N ↦ condL2Norm_ae_eq_const_of_inCondL2_basis hmH0 (hindep_FH0 t) ((hVhat N).sub hV)
  have hlim :
      Tendsto
        (fun N : ℕ ↦ Real.sqrt (∫ ω, (idealLsmValue P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp htend
  filter_upwards [ae_all_iff.mpr hconst] with ω hω
  simpa only [φ, hω] using hlim

/-- **Lemma 7 (constant-$S_0$ / $\mathcal{F}_0 = \{\emptyset, \Omega\}$
case)**: when `F 0 = ⊥` (so `S_0` is deterministic and Gram invertibility and basis density are
only needed for `1 ≤ t`), projecting onto `span {1}` at `t = 0` and onto `N` basis functions for
`1 ≤ t` via `idealLsmValueConstInit` yields $L^2(\mathbb{P})$ convergence at every time step
`t : Fin (T + 1)`. -/
theorem tendsto_condL2Norm_idealLsmValue_var_const_init {P : Measure Ω} [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0) (hF0_bot : F 0 = ⊥)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.succ) Z →
      InCondL2 P (F t.castSucc) (condCostOfCapitalVaR P (H t.castSucc) (η t) α Z))
    (hcont : ∀ t : Fin T, ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(L t + timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t.succ))
          u ω) α)
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)), 1 ≤ t.val →
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ), 1 ≤ t.val →
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T), 1 ≤ t.val → ∀ {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      InCondL2 P (F t)
        (timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t) ∧
      (∀ N : ℕ, InCondL2 P (F t)
        (idealLsmValueConstInit P Φ S
          (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t)) ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, (idealLsmValueConstInit P Φ S
          (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t ω -
          timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  let φ : Fin T → (Ω → ℝ) → (Ω → ℝ) :=
    fun s Z ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α Z
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [timePhiValue_terminal]
    refine ⟨inCondL2_zero P (F (Fin.last T)), fun N ↦ ?_, ?_⟩
    · rw [idealLsmValueConstInit_terminal]
      exact inCondL2_zero P (F (Fin.last T))
    · simp [idealLsmValueConstInit_terminal]
  | cast t ih =>
    obtain ⟨hV_F, hVhat_F, htend_next⟩ := ih
    have hV_step : InCondL2 P (F t.castSucc) (timePhiValue φ L t.castSucc) := by
      rw [timePhiValue_step]
      exact hφ_markov t ((hL t).add hV_F)
    let X : Ω → ℝ := L t + timePhiValue φ L t.succ
    let Xn : ℕ → Ω → ℝ := fun N ↦ L t + idealLsmValueConstInit P Φ S φ L N t.succ
    let Y : Ω → ℝ := φ t X
    let Yn : ℕ → Ω → ℝ := fun N ↦ φ t (Xn N)
    have hX_F : InCondL2 P (F t.succ) X := (hL t).add hV_F
    have hX_H : InCondL2 P (H t.succ) X := ⟨hX_F.1.mono (hFH t.succ), hX_F.2⟩
    have hXn_F : ∀ N : ℕ, InCondL2 P (F t.succ) (Xn N) := fun N ↦ (hL t).add (hVhat_F N)
    have hX_L2 : MemLp X 2 P := hX_H.2
    have hXn_L2 : ∀ N : ℕ, MemLp (Xn N) 2 P := fun N ↦ (hXn_F N).2
    have hXn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, (Xn N ω - X ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have heq_diff : ∀ N : ℕ,
          (∫ ω, (Xn N ω - X ω) ^ 2 ∂P) =
            ∫ ω, (idealLsmValueConstInit P Φ S φ L N t.succ ω -
              timePhiValue φ L t.succ ω) ^ 2 ∂P := by
        intro N
        congr 1; ext ω
        simp only [X, Xn, Pi.add_apply]
        ring
      simp_rw [heq_diff]
      exact htend_next
    have hYn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hconv_raw := condCostOfCapitalVaR_tendsto_L2 P (hH t.castSucc) (hη t)
        hX_L2 hXn_L2 hXn_tend hα (hcont t)
      convert hconv_raw using 3 with N
      ext ω
      dsimp only [Y, Yn, φ, Pi.sub_apply]
      ring
    by_cases ht0 : t.val = 0
    · have hVhat_step : ∀ N : ℕ,
          InCondL2 P (F t.castSucc) (idealLsmValueConstInit P Φ S φ L N t.castSucc) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        have hconst : idealProjection P (Φ t) (S t.castSucc) 0
            (φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ)) =
            fun _ ↦ ∫ ω', φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) ω' ∂P := by
          ext ω; exact idealProjection_zero_var _ _ _ ω
        rw [hconst]
        exact ⟨aestronglyMeasurable_const, memLp_const _⟩
      refine ⟨hV_step, hVhat_step, ?_⟩
      have hcast0 : t.castSucc = 0 := Fin.ext (by simp [ht0])
      have hF_bot : F t.castSucc = ⊥ := by rw [hcast0, hF0_bot]
      have hV_bot : InCondL2 P ⊥ (timePhiValue φ L t.castSucc) := hF_bot ▸ hV_step
      obtain ⟨c, hc⟩ := ae_eq_const_of_inCondL2_bot_var hV_bot
      have hc_int : ∫ ω', timePhiValue φ L t.castSucc ω' ∂P = c := by
        rw [integral_congr_ae hc, integral_const]
        simp
      have hV_ae_int :
          timePhiValue φ L t.castSucc =ᵐ[P] fun _ ↦ ∫ ω', timePhiValue φ L t.castSucc ω' ∂P :=
        hc.mono fun ω hω ↦ hω.trans hc_int.symm
      have hbound : ∀ N : ℕ,
          ∫ ω, (idealLsmValueConstInit P Φ S φ L N t.castSucc ω -
              timePhiValue φ L t.castSucc ω) ^ 2 ∂P ≤
            ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := by
        intro N
        have hYn_L2 : MemLp (Yn N) 2 P := (hφ_markov t (hXn_F N)).2
        have hproj : ∀ ω, idealLsmValueConstInit P Φ S φ L N t.castSucc ω = ∫ ω', Yn N ω' ∂P := by
          intro ω
          rw [idealLsmValueConstInit_step]
          simp only [ht0, ↓reduceIte]
          exact idealProjection_zero_var _ _ _ ω
        have hY_eq : Y = timePhiValue φ L t.castSucc := (timePhiValue_step φ L t).symm
        have hae_sq :
            (fun ω ↦ (idealLsmValueConstInit P Φ S φ L N t.castSucc ω -
                timePhiValue φ L t.castSucc ω) ^ 2) =ᵐ[P]
              fun _ ↦ (∫ ω', (Y ω' - Yn N ω') ∂P) ^ 2 := by
          filter_upwards [hV_ae_int] with ω hω
          rw [hproj ω, hω, ← hY_eq,
            ← integral_sub (hYn_L2.integrable one_le_two)
              ((hY_eq ▸ hV_step.2).integrable one_le_two)]
          have hneg : (∫ ω', (Yn N ω' - Y ω') ∂P) = -∫ ω', (Y ω' - Yn N ω') ∂P := by
            rw [← integral_neg]; congr 1; ext ω'; ring
          rw [hneg, neg_sq]
        rw [integral_congr_ae hae_sq, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        have hV_L2 : MemLp Y 2 P := hY_eq ▸ hV_step.2
        simpa only [Pi.sub_apply] using sq_integral_le_integral_sq_var (hV_L2.sub hYn_L2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hYn_tend
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound
    · have ht_ge : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr ht0
      have hVhat_step : ∀ N : ℕ,
          InCondL2 P (F t.castSucc) (idealLsmValueConstInit P Φ S φ L N t.castSucc) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        exact inCondL2_idealProjection_var (Φ t) (S t.castSucc) N _
          (fun j ↦ hbasis_L2 t N j ht_ge)
      refine ⟨hV_step, hVhat_step, ?_⟩
      have hstep_eq : ∀ N : ℕ,
          idealLsmValueConstInit P Φ S φ L N t.castSucc =
            idealProjection P (Φ t) (S t.castSucc) N (Yn N) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        rfl
      have hY_eq : Y = timePhiValue φ L t.castSucc := (timePhiValue_step φ L t).symm
      have hY_in : InCondL2 P (F t.castSucc) Y := hφ_markov t hX_F
      have hYn_L2 : ∀ N : ℕ, MemLp (Yn N) 2 P := fun N ↦ (hφ_markov t (hXn_F N)).2
      change Tendsto (fun N : ℕ ↦
        ∫ ω, (idealLsmValueConstInit P Φ S φ L N t.castSucc ω -
          timePhiValue φ L t.castSucc ω) ^ 2 ∂P) atTop (𝓝 0)
      simp_rw [hstep_eq, ← hY_eq]
      exact tendsto_integral_sq_idealProjection_var_step (Φ t) (S t.castSucc)
        (fun N j ↦ hbasis_L2 t N j ht_ge) (fun N ↦ hgram_pos t N ht_ge)
        (hdense t ht_ge) hY_in hYn_L2 hYn_tend

end VaRLsmBasisConsistency

section ErratumLem7Counterexample

open scoped Polynomial

private noncomputable def lem7UnitMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasure_lem7UnitMeasure :
    IsProbabilityMeasure lem7UnitMeasure :=
  ⟨by rw [lem7UnitMeasure, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]⟩

private lemma lem7_ae_mem_Icc : ∀ᵐ ω ∂lem7UnitMeasure, ω ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma lem7_memLp_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 lem7UnitMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (lem7_ae_mem_Icc.mono fun ω hω ↦ hC ω hω)

private lemma lem7_integral_sub_one {h : ℝ → ℝ} :
    ∫ ω, h (1 - ω) ∂lem7UnitMeasure = ∫ ω, h ω ∂lem7UnitMeasure := by
  rw [lem7UnitMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left h 1, sub_zero, sub_self,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

private lemma lem7_measureReal_sub_one {S : Set ℝ} (hS : MeasurableSet S) :
    lem7UnitMeasure.real ((fun ω ↦ 1 - ω) ⁻¹' S) = lem7UnitMeasure.real S := by
  have hind : ((fun ω ↦ 1 - ω) ⁻¹' S).indicator (1 : ℝ → ℝ) =
      fun ω ↦ S.indicator (1 : ℝ → ℝ) (1 - ω) :=
    funext fun ω ↦ by by_cases h : (1 - ω) ∈ S <;> simp [h]
  have hpre : MeasurableSet ((fun ω : ℝ ↦ 1 - ω) ⁻¹' S) :=
    (measurable_const.sub measurable_id : Measurable fun ω : ℝ ↦ 1 - ω) hS
  rw [← integral_indicator_one hpre, hind, lem7_integral_sub_one, integral_indicator_one hS]

private lemma lem7_measure_eq_of_rat_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ q : ℚ, cdf μ (q : ℝ) = cdf ν (q : ℝ)) : μ = ν := by
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun z ↦ ?_)
  obtain ⟨u, hu⟩ := rat_seq_tendsto_nhdsWithin_Ioi z
  have hu' : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[≥] z) :=
    hu.mono_right (nhdsWithin_mono z Set.Ioi_subset_Ici_self)
  exact tendsto_nhds_unique (((cdf μ).right_continuous z).tendsto.comp hu')
    ((((cdf ν).right_continuous z).tendsto.comp hu').congr fun n ↦ (h (u n)).symm)

private lemma continuousOn_quantile_map_lem7 {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (Measure.map f lem7UnitMeasure).quantile (Set.Ioo (0 : ℝ) 1) := by
  let μ : Measure ℝ := Measure.map f lem7UnitMeasure
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine Measure.continuousOn_quantile μ fun x hx y hy hxy ↦ ?_
  have hx_pos : 0 < cdf μ x := hx.1
  have hy_lt : cdf μ y < 1 := hy.2
  have hex_a : ∃ a ∈ Set.Icc (0 : ℝ) 1, f a ≤ x := by
    by_contra hnone; push Not at hnone
    have hinter : f ⁻¹' Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hfx hω; exact (hnone ω hω).not_ge hfx
    have hcdf0 : cdf μ x = 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.map_apply hf.measurable measurableSet_Iic,
        lem7UnitMeasure, Measure.restrict_apply (hf.measurable measurableSet_Iic), hinter,
        measure_empty, ENNReal.toReal_zero]
    linarith
  have hex_b : ∃ b ∈ Set.Icc (0 : ℝ) 1, y < f b := by
    by_contra hnone; push Not at hnone
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ f ⁻¹' Set.Iic y := fun ω hω ↦ hnone ω hω
    have hcdf1 : cdf μ y = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.map_apply hf.measurable measurableSet_Iic,
        lem7UnitMeasure, Measure.restrict_apply (hf.measurable measurableSet_Iic),
        Set.inter_eq_self_of_subset_right hsub, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one]
    linarith
  obtain ⟨a, ha, hfa⟩ := hex_a; obtain ⟨b, hb, hfb⟩ := hex_b
  obtain ⟨c, hc_uIcc, hfc⟩ := intermediate_value_uIcc hf.continuousOn
    (Set.Icc_subset_uIcc (⟨by linarith, by linarith⟩ : (x + y) / 2 ∈ Set.Icc (f a) (f b)))
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ha hb hc_uIcc
  let U : Set ℝ := f ⁻¹' Set.Ioo x y
  have hU_open : IsOpen U := isOpen_Ioo.preimage hf
  have hne : (U ∩ Set.Ioo (0 : ℝ) 1).Nonempty :=
    (mem_closure_iff.mp (by rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])) U hU_open
      ⟨by linarith, by linarith⟩
  have hvol_pos : 0 < volume (U ∩ Set.Ioo (0 : ℝ) 1) :=
    (hU_open.inter isOpen_Ioo).measure_pos volume hne
  have hmeas_pos : 0 < μ (Set.Ioc x y) := by
    rw [Measure.map_apply hf.measurable measurableSet_Ioc, lem7UnitMeasure,
      Measure.restrict_apply (hf.measurable measurableSet_Ioc)]
    exact hvol_pos.trans_le (measure_mono fun ω ⟨h1, h2⟩ ↦
      ⟨⟨h1.1, h1.2.le⟩, Set.Ioo_subset_Icc_self h2⟩)
  have hreal_pos : 0 < μ.real (Set.Ioc x y) :=
    ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top μ _)
  rw [cdf_eq_real, cdf_eq_real, ← Set.Iic_union_Ioc_eq_Iic hxy.le,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  linarith

private lemma condLaw_eq_dirac_lem7 {Y : ℝ → ℝ} (hY : Measurable Y) :
    condLaw lem7UnitMeasure (inferInstance : MeasurableSpace ℝ) Y =ᵐ[lem7UnitMeasure]
      fun ω ↦ Measure.dirac (Y ω) := by
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂lem7UnitMeasure,
      cdf (condLaw lem7UnitMeasure inferInstance Y ω) (q : ℝ) =
        cdf (Measure.dirac (Y ω)) (q : ℝ) := by
    intro q
    have hdis := condDistrib_ae_eq_condExp (μ := lem7UnitMeasure) (mβ := inferInstance)
      measurable_id hY measurableSet_Iic (s := Set.Iic (q : ℝ))
    have hind_int : Integrable ((Y ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)))
        lem7UnitMeasure :=
      Integrable.of_bound
        (stronglyMeasurable_const.indicator (hY measurableSet_Iic)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by by_cases h : Y ω ≤ q <;> simp [h])
    have hce := condExp_of_aestronglyMeasurable' (μ := lem7UnitMeasure) (m := inferInstance)
      le_rfl (stronglyMeasurable_const.indicator (hY measurableSet_Iic)).aestronglyMeasurable
      hind_int
    filter_upwards [hdis, hce] with ω h1 h2
    simp only [MeasurableSpace.comap_id, id_eq] at h1
    rw [cdf_eq_real, cdf_eq_real, condLaw_def, h1, h2]
    by_cases h : Y ω ≤ q <;>
      simp [h, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  exact lem7_measure_eq_of_rat_cdf hω

private lemma condLaw_bot_ae_eq_map_lem7 {Y : ℝ → ℝ} (hY : Measurable Y) :
    condLaw lem7UnitMeasure ⊥ Y =ᵐ[lem7UnitMeasure] fun _ ↦ Measure.map Y lem7UnitMeasure := by
  have : IsProbabilityMeasure (Measure.map Y lem7UnitMeasure) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂lem7UnitMeasure,
      cdf (condLaw lem7UnitMeasure ⊥ Y ω) (q : ℝ) =
        cdf (Measure.map Y lem7UnitMeasure) (q : ℝ) := by
    intro q
    have hdis := condDistrib_ae_eq_condExp (μ := lem7UnitMeasure) (mβ := ⊥)
      (id_measurable_of_le bot_le) hY measurableSet_Iic (s := Set.Iic (q : ℝ))
    filter_upwards [hdis] with ω h1
    simp only [MeasurableSpace.comap_id, id_eq] at h1
    rw [cdf_eq_real, cdf_eq_real, condLaw_def, h1, condExp_bot]
    dsimp only
    rw [show ((Y ⁻¹' Set.Iic (q : ℝ)).indicator fun _ ↦ (1 : ℝ)) =
        (Y ⁻¹' Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) from rfl,
      integral_indicator_one (hY measurableSet_Iic), measureReal_def, measureReal_def,
      Measure.map_apply hY measurableSet_Iic]
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  exact lem7_measure_eq_of_rat_cdf hω

private lemma quantile_dirac_lem7 (c : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.dirac c).quantile u = c := by
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic]
    simp [hu.2.le]
  · by_contra hlt; push Not at hlt
    have hlt1 : ((Measure.dirac c).quantile u + c) / 2 < (Measure.dirac c).quantile u := by
      rw [Measure.lt_quantile_iff _ hu.1 hu.2, cdf_eq_real, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Iic]
      simp [show ¬ c ≤ ((Measure.dirac c).quantile u + c) / 2 by linarith, hu.1]
    linarith

private abbrev lem7Phi : ℕ → (Fin 1 → ℝ) → ℝ := fun k s ↦ (s 0) ^ (k + 1)

private lemma lem7_basisVec_eq (N : ℕ) (ω : ℝ) (j : Fin (N + 1)) :
    basisVec lem7Phi N (fun _ ↦ ω) j = ω ^ (j : ℕ) := by
  cases j using Fin.cases with
  | zero => simp [basisVec_zero]
  | succ i => simp [basisVec_succ, pow_succ']

private noncomputable def lem7ProjPoly (N : ℕ) (Z : ℝ → ℝ) : ℝ[X] :=
  ∑ j : Fin (N + 1), Polynomial.C (idealBeta lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N Z j) *
    Polynomial.X ^ (j : ℕ)

private lemma lem7_idealProjection_eq_poly (N : ℕ) (Z : ℝ → ℝ) (ω : ℝ) :
    idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N Z ω = (lem7ProjPoly N Z).eval ω := by
  dsimp [lem7ProjPoly]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, lem7_basisVec_eq]

private lemma lem7_idealProjection_continuous (N : ℕ) (Z : ℝ → ℝ) :
    Continuous (idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N Z) := by
  rw [show idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N Z =
    fun ω ↦ (lem7ProjPoly N Z).eval ω from funext (lem7_idealProjection_eq_poly N Z)]
  exact (lem7ProjPoly N Z).continuous

private lemma lem7_integral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 lem7UnitMeasure) :
    (∫ ω, ∑ i ∈ s, f i ω ∂lem7UnitMeasure) = ∑ i ∈ s, ∫ ω, f i ω ∂lem7UnitMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).integrable one_le_two
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) lem7UnitMeasure :=
      (memLp_finset_sum_basis s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).integrable one_le_two
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lem7_gram_posDef (N : ℕ) :
    (idealGramMatrix lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N).PosDef := by
  rw [Matrix.PosDef]
  refine ⟨by ext i j; simp [idealGramMatrix_apply, mul_comm], fun v hv ↦ ?_⟩
  let p : ℝ[X] := ∑ j : Fin (N + 1), Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hsum_coeff : ∀ (s : Finset (Fin (N + 1))) (k : ℕ),
      (∑ j ∈ s, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)).coeff k =
        ∑ j ∈ s, (Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)).coeff k := by
    intro s k; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  have hp_coeff : ∀ j : Fin (N + 1), p.coeff (j : ℕ) = v j := fun j ↦ by
    dsimp [p]; rw [hsum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext h.symm) hkj) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  have hp_ne : p ≠ 0 := fun hp0 ↦ hv (by ext j; simpa [hp0] using (hp_coeff j).symm)
  have hp_eval : ∀ ω : ℝ, p.eval ω = ∑ j : Fin (N + 1), v j * ω ^ (j : ℕ) := fun ω ↦ by
    dsimp [p]; rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.coe_evalRingHom]
  have hbasis_L2 : ∀ i j : Fin (N + 1),
      MemLp (fun ω ↦ ω ^ (i : ℕ) * ω ^ (j : ℕ)) 2 lem7UnitMeasure := fun i j ↦
    lem7_memLp_of_continuous ((continuous_pow _).mul (continuous_pow _))
  have hquad : (v.sum fun i xi ↦ v.sum fun j xj ↦
      star xi * idealGramMatrix lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N i j * xj) =
      ∫ ω, (p.eval ω) ^ 2 ∂lem7UnitMeasure := by
    rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
    conv_lhs => enter [2, i]; rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
    simp_rw [star_trivial, idealGramMatrix_apply, lem7_basisVec_eq]
    have hmul_eq : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        v i * (∫ ω, ω ^ (i : ℕ) * ω ^ (j : ℕ) ∂lem7UnitMeasure) * v j) =
        ∫ ω, (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (v i * v j) * (ω ^ (i : ℕ) * ω ^ (j : ℕ))) ∂lem7UnitMeasure := by
      rw [lem7_integral_sum _ fun i _ ↦ memLp_finset_sum_basis _ fun j _ ↦
        (hbasis_L2 i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lem7_integral_sum _ fun j _ ↦ (hbasis_L2 i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; ring
    rw [hmul_eq]; congr 1; ext ω
    rw [hp_eval ω, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  have hint_sq : Integrable (fun ω ↦ (p.eval ω) ^ 2) lem7UnitMeasure :=
    (lem7_memLp_of_continuous (p.continuous.pow 2)).integrable one_le_two
  obtain ⟨ω₀, hω₀_Ioo, hω₀_ne⟩ : ∃ ω ∈ Set.Ioo (0 : ℝ) 1, p.eval ω ≠ 0 := by
    obtain ⟨ω, hω1, hω2⟩ := (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finset
      p.roots.toFinset
    exact ⟨ω, hω1, fun h0 ↦ hω2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr h0))⟩
  have hU_pos : 0 < volume (Set.Ioo (0 : ℝ) 1 ∩ {ω | p.eval ω ≠ 0}) :=
    (isOpen_Ioo.inter (isOpen_ne_fun p.continuous continuous_const)).measure_pos volume
      ⟨ω₀, hω₀_Ioo, hω₀_ne⟩
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq, lem7UnitMeasure,
    Measure.restrict_apply' measurableSet_Icc]
  exact hU_pos.trans_le (measure_mono fun ω ⟨h1, h2⟩ ↦
    ⟨(sq_pos_of_ne_zero h2).ne', Set.Ioo_subset_Icc_self h1⟩)

private lemma lem7_poly_dense {Z : ℝ → ℝ} (hZ : MemLp Z 2 lem7UnitMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
      ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec lem7Phi N (fun _ ↦ ω) j) ^ 2
        ∂lem7UnitMeasure < ε := by
  obtain ⟨g, hg_int, hg_mem⟩ := (show MemLp Z (ENNReal.ofReal 2) lem7UnitMeasure by
    simpa using hZ).exists_boundedContinuous_integral_rpow_sub_le
      (p := 2) (by norm_num) (by linarith : 0 < ε / 8)
  have hsqrt_pos : 0 < Real.sqrt (ε / 8) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
    (Real.sqrt (ε / 8)) hsqrt_pos
  refine ⟨p.natDegree, fun j ↦ p.coeff j.val, ?_⟩
  have hp_eval : ∀ ω : ℝ, p.eval ω = ∑ j : Fin (p.natDegree + 1),
      p.coeff j.val * basisVec lem7Phi p.natDegree (fun _ ↦ ω) j := fun ω ↦ by
    simp_rw [lem7_basisVec_eq, Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hp_L2 : MemLp (fun ω ↦ p.eval ω) 2 lem7UnitMeasure := lem7_memLp_of_continuous p.continuous
  have hg_L2 : MemLp (fun ω ↦ g ω) 2 lem7UnitMeasure := by simpa using hg_mem
  have hZg_le : ∫ ω, (Z ω - g ω) ^ 2 ∂lem7UnitMeasure ≤ ε / 8 := by
    simpa [Real.norm_eq_abs, sq_abs] using hg_int
  have hgp_le : ∫ ω, (g ω - p.eval ω) ^ 2 ∂lem7UnitMeasure ≤ ε / 8 := by
    have hpt : (fun ω ↦ (g ω - p.eval ω) ^ 2) ≤ᵐ[lem7UnitMeasure] fun _ ↦ ε / 8 := by
      filter_upwards [lem7_ae_mem_Icc] with ω hω
      have hsq : |g ω - p.eval ω| ^ 2 ≤ (Real.sqrt (ε / 8)) ^ 2 := by
        rw [abs_sub_comm]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (abs_nonneg _), abs_of_pos hsqrt_pos]; exact (hp ω hω).le)
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    calc ∫ ω, (g ω - p.eval ω) ^ 2 ∂lem7UnitMeasure
        ≤ ∫ _ : ℝ, ε / 8 ∂lem7UnitMeasure := integral_mono_ae
          (integrable_sq_of_memLp_two_basis (hg_L2.sub hp_L2)) (integrable_const _) hpt
      _ = ε / 8 := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
            smul_eq_mul, one_mul]
  have hZp_le : ∫ ω, (Z ω - p.eval ω) ^ 2 ∂lem7UnitMeasure ≤
      2 * ∫ ω, (Z ω - g ω) ^ 2 ∂lem7UnitMeasure +
        2 * ∫ ω, (g ω - p.eval ω) ^ 2 ∂lem7UnitMeasure := by
    have h1 : Integrable (fun ω ↦ 2 * (Z ω - g ω) ^ 2) lem7UnitMeasure :=
      (integrable_sq_of_memLp_two_basis (hZ.sub hg_L2)).const_mul (2 : ℝ)
    have h2 : Integrable (fun ω ↦ 2 * (g ω - p.eval ω) ^ 2) lem7UnitMeasure :=
      (integrable_sq_of_memLp_two_basis (hg_L2.sub hp_L2)).const_mul (2 : ℝ)
    calc ∫ ω, (Z ω - p.eval ω) ^ 2 ∂lem7UnitMeasure
        ≤ ∫ ω, (2 * (Z ω - g ω) ^ 2 + 2 * (g ω - p.eval ω) ^ 2) ∂lem7UnitMeasure :=
          integral_mono (integrable_sq_of_memLp_two_basis (hZ.sub hp_L2)) (h1.add h2) fun ω ↦ by
            dsimp only; nlinarith [sq_nonneg ((Z ω - g ω) - (g ω - p.eval ω))]
      _ = 2 * ∫ ω, (Z ω - g ω) ^ 2 ∂lem7UnitMeasure +
          2 * ∫ ω, (g ω - p.eval ω) ^ 2 ∂lem7UnitMeasure := by
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  simp_rw [← hp_eval]; linarith

private lemma lem7_phi_one_ae_eq {Z : ℝ → ℝ} (hZ : MemLp Z 2 lem7UnitMeasure) :
    condCostOfCapitalVaR lem7UnitMeasure inferInstance (1 / 2) (1 / 2) Z =ᵐ[lem7UnitMeasure] Z := by
  let Z' : ℝ → ℝ := hZ.aestronglyMeasurable.mk Z
  have hZZ' : Z =ᵐ[lem7UnitMeasure] Z' := hZ.aestronglyMeasurable.ae_eq_mk
  have hlaw_eq : condLaw lem7UnitMeasure inferInstance Z =
      condLaw lem7UnitMeasure inferInstance Z' := condLaw_congr_ae _ _ hZZ'
  have hdirac := condLaw_eq_dirac_lem7 hZ.aestronglyMeasurable.measurable_mk
  have hvar_eq : condVaR lem7UnitMeasure inferInstance (-Z) (1 / 2) =ᵐ[lem7UnitMeasure] Z := by
    filter_upwards [hdirac, hZZ'] with ω hω hZω
    rw [condVaR_neg, condQuantile_def, hlaw_eq, hω,
      quantile_dirac_lem7 _ ⟨by norm_num, by norm_num⟩]
    exact hZω.symm
  have hmax_zero : (fun ω ↦ max (condVaR lem7UnitMeasure inferInstance (-Z) (1 / 2) ω - Z ω) 0)
      =ᵐ[lem7UnitMeasure] 0 := by
    filter_upwards [hvar_eq] with ω hω
    change max (condVaR lem7UnitMeasure inferInstance (-Z) (1 / 2) ω - Z ω) 0 = 0
    rw [hω, sub_self, max_self]
  have hce_zero : lem7UnitMeasure[fun ω' ↦
      max (condVaR lem7UnitMeasure inferInstance (-Z) (1 / 2) ω' - Z ω') 0 | inferInstance]
      =ᵐ[lem7UnitMeasure] 0 :=
    (condExp_congr_ae hmax_zero).trans (by simp)
  filter_upwards [hvar_eq, hce_zero] with ω h1 h2
  simp only [condCostOfCapitalVaR_def, h1, h2, Pi.zero_apply, mul_zero, sub_zero]

private noncomputable def lem7L1 (ω : ℝ) : ℝ := if ω < 1 / 2 then 0 else 10

private lemma lem7L1_meas : Measurable lem7L1 :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma lem7L1_L2 : MemLp lem7L1 2 lem7UnitMeasure :=
  MemLp.of_bound lem7L1_meas.aestronglyMeasurable 10 (ae_of_all _ fun ω ↦ by
    dsimp [lem7L1]; split_ifs <;> norm_num)

private lemma lem7_unit_inter_real {S : Set ℝ} (hS : MeasurableSet S) :
    lem7UnitMeasure.real S = lem7UnitMeasure.real (Set.Icc (0 : ℝ) 1 ∩ S) := by
  rw [lem7UnitMeasure, measureReal_def, measureReal_def, Measure.restrict_apply hS,
    Measure.restrict_apply (measurableSet_Icc.inter hS)]
  congr 2; ext ω; simp only [Set.mem_inter_iff]; tauto

private lemma lem7_idealProjection_symm (N : ℕ) :
    let fN : ℝ → ℝ := idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1
    ∀ ω ∈ Set.Icc (0 : ℝ) 1, fN ω = 10 - fN (1 - ω) := by
  intro fN
  let β : Fin (N + 1) → ℝ := idealBeta lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1
  let gN : ℝ → ℝ := fun ω ↦ 10 - fN (1 - ω)
  let q : ℝ[X] := Polynomial.C 10 -
    ∑ j : Fin (N + 1), Polynomial.C (β j) * (1 - Polynomial.X) ^ (j : ℕ)
  have hq_deg : q.natDegree ≤ N := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ Polynomial.natDegree_mul_le.trans ?_))
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1x : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_sub_le (1 : ℝ[X]) Polynomial.X
    nlinarith [Nat.le_of_lt_succ j.isLt]
  have hq_eval : ∀ ω : ℝ, q.eval ω = gN ω := fun ω ↦ by
    dsimp [q, gN, fN, β]
    rw [Polynomial.eval_sub, Polynomial.eval_C,
      ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, lem7_basisVec_eq]
  have hq_comb : ∀ ω : ℝ, gN ω =
      ∑ j : Fin (N + 1), q.coeff j.val * basisVec lem7Phi N (fun _ ↦ ω) j := fun ω ↦ by
    rw [← hq_eval ω, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg),
      ← Fin.sum_univ_eq_sum_range]
    simp_rw [lem7_basisVec_eq]
  have hf_cont := lem7_idealProjection_continuous N lem7L1
  have hg_cont : Continuous gN :=
    continuous_const.sub (hf_cont.comp (continuous_const.sub continuous_id))
  have hf_L2 := lem7_memLp_of_continuous hf_cont
  have hg_L2 := lem7_memLp_of_continuous hg_cont
  have hL1_symm : ∀ᵐ ω ∂lem7UnitMeasure, lem7L1 (1 - ω) = 10 - lem7L1 ω := by
    have hne : ∀ᵐ ω ∂lem7UnitMeasure, ω ≠ 1 / 2 := by
      rw [ae_iff, show {ω : ℝ | ¬ω ≠ 1 / 2} = {1 / 2} by ext; simp, lem7UnitMeasure,
        Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [hne] with ω hω
    dsimp [lem7L1]
    split_ifs with h1 h2 h2
    · exfalso; linarith
    · norm_num
    · norm_num
    · exfalso; exact hω (by linarith [not_lt.mp h1, not_lt.mp h2])
  have hLg_eq : ∫ ω, (lem7L1 ω - gN ω) ^ 2 ∂lem7UnitMeasure =
      ∫ ω, (lem7L1 ω - fN ω) ^ 2 ∂lem7UnitMeasure := by
    have hae : (fun ω ↦ (lem7L1 ω - gN ω) ^ 2) =ᵐ[lem7UnitMeasure]
        fun ω ↦ (lem7L1 (1 - ω) - fN (1 - ω)) ^ 2 :=
      hL1_symm.mono fun ω hω ↦ by dsimp [gN]; rw [hω]; ring
    rw [integral_congr_ae hae, lem7_integral_sub_one (h := fun ω ↦ (lem7L1 ω - fN ω) ^ 2)]
  let mN : ℝ → ℝ := (1 / 2 : ℝ) • (fN + gN)
  have hm_L2 : MemLp mN 2 lem7UnitMeasure := (hf_L2.add hg_L2).const_smul (1 / 2 : ℝ)
  have hm_opt : ∫ ω, (lem7L1 ω - fN ω) ^ 2 ∂lem7UnitMeasure ≤
      ∫ ω, (lem7L1 ω - mN ω) ^ 2 ∂lem7UnitMeasure := by
    have hbasis_L2 : ∀ j : Fin (N + 1),
        MemLp (fun ω ↦ basisVec lem7Phi N (fun _ ↦ ω) j) 2 lem7UnitMeasure := fun j ↦ by
      rw [show (fun ω ↦ basisVec lem7Phi N (fun _ ↦ ω) j) = fun ω : ℝ ↦ ω ^ (j : ℕ) from
        funext fun ω ↦ lem7_basisVec_eq N ω j]
      exact lem7_memLp_of_continuous (continuous_pow _)
    have hopt := integral_sq_sub_idealProjection_le (P := lem7UnitMeasure) (Φt := lem7Phi)
      (St := fun ω _ ↦ ω) (N := N) hbasis_L2 lem7L1_L2 (lem7_gram_posDef N)
      (fun j ↦ (β j + q.coeff j.val) / 2)
    refine hopt.trans_eq (congrArg (fun f : ℝ → ℝ ↦ ∫ ω, f ω ∂lem7UnitMeasure) (funext fun ω ↦ ?_))
    have hm_eq : mN ω = ∑ j : Fin (N + 1),
        ((β j + q.coeff j.val) / 2) * basisVec lem7Phi N (fun _ ↦ ω) j := by
      dsimp [mN, fN]
      rw [idealProjection_apply, hq_comb ω, ← Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; ext j; dsimp [β]; ring
    rw [hm_eq]
  have hpara : ∫ ω, (lem7L1 ω - mN ω) ^ 2 ∂lem7UnitMeasure +
      (1 / 4 : ℝ) * ∫ ω, (fN ω - gN ω) ^ 2 ∂lem7UnitMeasure =
      ∫ ω, (lem7L1 ω - fN ω) ^ 2 ∂lem7UnitMeasure := by
    have hid : (fun ω ↦ (lem7L1 ω - mN ω) ^ 2 + (1 / 4 : ℝ) * (fN ω - gN ω) ^ 2) =
        fun ω ↦ (1 / 2 : ℝ) * (lem7L1 ω - fN ω) ^ 2 + (1 / 2 : ℝ) * (lem7L1 ω - gN ω) ^ 2 := by
      ext ω; simp [mN]; ring
    have hI1 : Integrable (fun ω ↦ (lem7L1 ω - mN ω) ^ 2) lem7UnitMeasure :=
      integrable_sq_of_memLp_two_basis (lem7L1_L2.sub hm_L2)
    have hI2 : Integrable (fun ω ↦ (1 / 4 : ℝ) * (fN ω - gN ω) ^ 2) lem7UnitMeasure :=
      (integrable_sq_of_memLp_two_basis (hf_L2.sub hg_L2)).const_mul _
    have hI3 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (lem7L1 ω - fN ω) ^ 2) lem7UnitMeasure :=
      (integrable_sq_of_memLp_two_basis (lem7L1_L2.sub hf_L2)).const_mul _
    have hI4 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (lem7L1 ω - gN ω) ^ 2) lem7UnitMeasure :=
      (integrable_sq_of_memLp_two_basis (lem7L1_L2.sub hg_L2)).const_mul _
    rw [← integral_const_mul (1 / 4 : ℝ), ← integral_add hI1 hI2, hid, integral_add hI3 hI4,
      integral_const_mul, integral_const_mul, hLg_eq]; ring
  have hfg_zero : ∫ ω, (fN ω - gN ω) ^ 2 ∂lem7UnitMeasure = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  intro ω hω; by_contra hne
  let U : Set ℝ := {x | fN x ≠ gN x}
  obtain ⟨x₀, hx₀U, hx₀Ioo⟩ := (mem_closure_iff.mp (show ω ∈ closure (Set.Ioo (0 : ℝ) 1) by
    rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])) U (isOpen_ne_fun hf_cont hg_cont) hne
  have hU_pos : 0 < volume (U ∩ Set.Ioo (0 : ℝ) 1) :=
    ((isOpen_ne_fun hf_cont hg_cont).inter isOpen_Ioo).measure_pos volume ⟨x₀, hx₀U, hx₀Ioo⟩
  have hsupp_pos : 0 < ∫ ω, (fN ω - gN ω) ^ 2 ∂lem7UnitMeasure := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
      (show Integrable (fun ω ↦ (fN ω - gN ω) ^ 2) lem7UnitMeasure from
        integrable_sq_of_memLp_two_basis (hf_L2.sub hg_L2)),
      lem7UnitMeasure, Measure.restrict_apply' measurableSet_Icc]
    exact hU_pos.trans_le (measure_mono fun x ⟨hx1, hx2⟩ ↦
      ⟨(sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)).ne', Set.Ioo_subset_Icc_self hx2⟩)
  linarith

private lemma lem7_quantile_symm_eq_five {f : ℝ → ℝ} (hf : Continuous f)
    (hsymm : ∀ ω ∈ Set.Icc (0 : ℝ) 1, f ω = 10 - f (1 - ω)) :
    (Measure.map f lem7UnitMeasure).quantile (1 / 2) = 5 := by
  let μ : Measure ℝ := Measure.map f lem7UnitMeasure
  have hf_half : f (1 / 2) = 5 := by
    have h := hsymm (1 / 2) ⟨by norm_num, by norm_num⟩; norm_num at h; linarith
  have hcdf_eq : ∀ x : ℝ, cdf μ x = lem7UnitMeasure.real {ω | f ω ≤ x} := fun x ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hf.measurable measurableSet_Iic,
      ← measureReal_def]; rfl
  have hcdf_symm : ∀ x : ℝ, cdf μ x = lem7UnitMeasure.real {ω | 10 - x ≤ f ω} := fun x ↦ by
    rw [hcdf_eq x]
    change lem7UnitMeasure.real (f ⁻¹' Set.Iic x) = lem7UnitMeasure.real (f ⁻¹' Set.Ici (10 - x))
    rw [lem7_unit_inter_real (hf.measurable measurableSet_Iic),
      lem7_unit_inter_real (hf.measurable measurableSet_Ici),
      ← lem7_measureReal_sub_one (measurableSet_Icc.inter (hf.measurable measurableSet_Iic))]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, Set.mem_Ici]
    constructor
    · rintro ⟨⟨h0, h1'⟩, hle⟩
      have hs := hsymm (1 - ω) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at hs; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h0, h1'⟩, hge⟩
      have hs := hsymm ω ⟨h0, h1'⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num)]
    have h5 : cdf μ 5 = lem7UnitMeasure.real {ω | 5 ≤ f ω} := by
      simpa [show (10 : ℝ) - 5 = 5 by norm_num] using hcdf_symm 5
    have hle1 : (1 : ℝ) ≤ lem7UnitMeasure.real {ω | f ω ≤ 5} +
        lem7UnitMeasure.real {ω | 5 ≤ f ω} := by
      calc (1 : ℝ) = lem7UnitMeasure.real Set.univ := by
            rw [measureReal_def, measure_univ, ENNReal.toReal_one]
        _ = lem7UnitMeasure.real ({ω | f ω ≤ 5} ∪ {ω | 5 ≤ f ω}) := by
            congr 1; ext ω; simp [le_total]
        _ ≤ _ := measureReal_union_le _ _
    linarith [hcdf_eq 5]
  · by_contra hlt; push Not at hlt
    let x : ℝ := (μ.quantile (1 / 2) + 5) / 2
    have hx_lt5 : x < 5 := by dsimp [x]; linarith
    have hx_lt_q : x < μ.quantile (1 / 2) := by
      rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num)]
      let Mset : Set ℝ := {ω | x < f ω ∧ f ω < 10 - x}
      have hM_open : IsOpen Mset :=
        (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
      have hM_pos : 0 < volume (Mset ∩ Set.Ioo (0 : ℝ) 1) :=
        (hM_open.inter isOpen_Ioo).measure_pos volume
          ⟨1 / 2, ⟨by rw [hf_half]; linarith, by rw [hf_half]; linarith⟩, by norm_num, by norm_num⟩
      have hM_meas_pos : 0 < lem7UnitMeasure.real Mset := by
        rw [lem7UnitMeasure, measureReal_def, Measure.restrict_apply hM_open.measurableSet]
        exact ENNReal.toReal_pos (hM_pos.trans_le (measure_mono (Set.inter_subset_inter_right _
          Set.Ioo_subset_Icc_self))).ne'
          ((measure_mono Set.inter_subset_right).trans_lt (by simp [Real.volume_Icc])).ne
      have hdisj1 : Disjoint {ω | f ω ≤ x} Mset :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2.1
      have hdisj2 : Disjoint ({ω | f ω ≤ x} ∪ Mset) {ω | 10 - x ≤ f ω} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          have h2' : 10 - x ≤ f ω := h2
          rcases h1 with (h1 : f ω ≤ x) | h1 <;> [linarith; linarith [h1.1, h1.2]]
      have hsum_le : lem7UnitMeasure.real {ω | f ω ≤ x} + lem7UnitMeasure.real Mset +
          lem7UnitMeasure.real {ω | 10 - x ≤ f ω} ≤ 1 := by
        rw [← measureReal_union hdisj1 hM_open.measurableSet,
          ← measureReal_union hdisj2 (hf.measurable measurableSet_Ici)]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
          (by rw [measureReal_def, measure_univ, ENNReal.toReal_one])
      linarith [hcdf_eq x, hcdf_symm x]
    dsimp [x] at hx_lt_q; linarith

private lemma lem7_L1_quantile_half :
    (Measure.map lem7L1 lem7UnitMeasure).quantile (1 / 2) = 0 := by
  let μ : Measure ℝ := Measure.map lem7L1 lem7UnitMeasure
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real, measureReal_def,
      Measure.map_apply lem7L1_meas measurableSet_Iic, lem7UnitMeasure,
      Measure.restrict_apply (lem7L1_meas measurableSet_Iic)]
    have hpre : lem7L1 ⁻¹' Set.Iic (0 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
        Set.mem_Ico, lem7L1]
      constructor
      · rintro ⟨hle, h0, _⟩; refine ⟨h0, ?_⟩; by_contra hge; split_ifs at hle <;> linarith
      · rintro ⟨h0, hlt⟩; split_ifs <;> [exact ⟨le_rfl, h0, by linarith⟩; linarith]
    rw [hpre, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  · by_contra hlt; push Not at hlt
    have hlt_q : μ.quantile (1 / 2) / 2 < μ.quantile (1 / 2) := by
      rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num), cdf_eq_real, measureReal_def,
        Measure.map_apply lem7L1_meas measurableSet_Iic, lem7UnitMeasure,
        Measure.restrict_apply (lem7L1_meas measurableSet_Iic)]
      have hpre : lem7L1 ⁻¹' Set.Iic (μ.quantile (1 / 2) / 2) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false, not_and, lem7L1]
        intro hle _; split_ifs at hle <;> linarith
      rw [hpre, measure_empty, ENNReal.toReal_zero]; norm_num
    linarith

private lemma lem7_L1_max_tendsto :
    Tendsto (fun N : ℕ ↦
      ∫ ω', max (5 - idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω') 0
        ∂lem7UnitMeasure) atTop (𝓝 (5 / 2)) := by
  have hfN_tend : Tendsto (fun N : ℕ ↦
      ∫ ω, (idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω - lem7L1 ω) ^ 2
        ∂lem7UnitMeasure) atTop (𝓝 0) := by
    have hbas1 : ∀ N (j : Fin (N + 1)),
        MemLp (fun ω ↦ basisVec lem7Phi N (fun _ ↦ ω) j) 2 lem7UnitMeasure := fun N j ↦ by
      rw [show (fun ω ↦ basisVec lem7Phi N (fun _ ↦ ω) j) = fun ω : ℝ ↦ ω ^ (j : ℕ) from
        funext fun ω ↦ lem7_basisVec_eq N ω j]
      exact lem7_memLp_of_continuous (continuous_pow _)
    rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N0, γ0, hγ0⟩ := lem7_poly_dense lem7L1_L2 hε; refine ⟨N0, fun N hN ↦ ?_⟩
    let γ : Fin (N + 1) → ℝ := fun j ↦ if h : j.val < N0 + 1 then γ0 ⟨j.val, h⟩ else 0
    have hγ_eq : ∀ ω : ℝ, (∑ j : Fin (N + 1), γ j * basisVec lem7Phi N (fun _ ↦ ω) j) =
        ∑ j : Fin (N0 + 1), γ0 j * basisVec lem7Phi N0 (fun _ ↦ ω) j := fun ω ↦
      linComb_basisVec_nested_var lem7Phi hN γ0 (fun _ ↦ ω)
    have hopt := integral_sq_sub_idealProjection_le lem7Phi (fun ω _ ↦ ω) N
      (hbas1 N) lem7L1_L2 (lem7_gram_posDef N) γ
    have hsymm : (∫ ω,
        (idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω - lem7L1 ω) ^ 2
          ∂lem7UnitMeasure) =
        ∫ ω, (lem7L1 ω - idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω) ^ 2
          ∂lem7UnitMeasure := by congr 1; ext ω; ring
    have hle := hsymm.trans_lt (hopt.trans_lt (by simpa only [hγ_eq] using hγ0))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hL1_max_int : ∫ ω, max (5 - lem7L1 ω) 0 ∂lem7UnitMeasure = 5 / 2 := by
    have hset : (fun ω ↦ max (5 - lem7L1 ω) 0) =
        (Set.Iio (1 / 2 : ℝ)).indicator (fun _ ↦ (5 : ℝ)) := by
      ext ω; simp only [Set.indicator_apply, Set.mem_Iio, lem7L1]; split_ifs <;> norm_num
    rw [hset, integral_indicator_const (5 : ℝ) measurableSet_Iio, measureReal_def,
      lem7UnitMeasure, Measure.restrict_apply' measurableSet_Icc,
      show Set.Iio (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith [h.2]⟩⟩,
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  rw [← hL1_max_int]
  have hbound : ∀ N : ℕ,
      |∫ ω', max (5 - idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω') 0
          ∂lem7UnitMeasure - ∫ ω', max (5 - lem7L1 ω') 0 ∂lem7UnitMeasure| ≤
        Real.sqrt (∫ ω',
          (idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω' - lem7L1 ω') ^ 2
            ∂lem7UnitMeasure) := by
    intro N; let fN := idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1
    have hfN_L2 := lem7_memLp_of_continuous (lem7_idealProjection_continuous N lem7L1)
    have hint1 : Integrable (fun ω' ↦ max (5 - fN ω') 0) lem7UnitMeasure :=
      ((integrable_const (5 : ℝ)).sub (hfN_L2.integrable one_le_two)).pos_part
    have hint2 : Integrable (fun ω' ↦ max (5 - lem7L1 ω') 0) lem7UnitMeasure :=
      ((integrable_const (5 : ℝ)).sub (lem7L1_L2.integrable one_le_two)).pos_part
    rw [← integral_sub hint1 hint2]
    have hpt : ∀ ω' : ℝ,
        |max (5 - fN ω') 0 - max (5 - lem7L1 ω') 0| ≤ |fN ω' - lem7L1 ω'| := fun ω' ↦ by
      have h1 := le_abs_self (fN ω' - lem7L1 ω'); have h2 := neg_le_abs (fN ω' - lem7L1 ω')
      rcases le_or_gt (5 - fN ω') 0 with ha | ha <;> rcases le_or_gt (5 - lem7L1 ω') 0 with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb.le, zero_sub, abs_neg, abs_of_nonneg hb.le]; linarith
      · rw [max_eq_left ha.le, max_eq_right hb, sub_zero, abs_of_nonneg ha.le]; linarith
      · rw [max_eq_left ha.le, max_eq_left hb.le,
          show 5 - fN ω' - (5 - lem7L1 ω') = -(fN ω' - lem7L1 ω') by ring, abs_neg]
    have hdiff_L2 : MemLp (fun ω' ↦ fN ω' - lem7L1 ω') 2 lem7UnitMeasure := hfN_L2.sub lem7L1_L2
    calc |∫ ω', (max (5 - fN ω') 0 - max (5 - lem7L1 ω') 0) ∂lem7UnitMeasure|
        ≤ ∫ ω', |max (5 - fN ω') 0 - max (5 - lem7L1 ω') 0| ∂lem7UnitMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω', |fN ω' - lem7L1 ω'| ∂lem7UnitMeasure :=
          integral_mono (hint1.sub hint2).norm (hdiff_L2.norm.integrable one_le_two) hpt
      _ ≤ Real.sqrt (∫ ω', (fN ω' - lem7L1 ω') ^ 2 ∂lem7UnitMeasure) := by
          have hsq := sq_integral_le_integral_sq_var hdiff_L2.abs
          simp only [Pi.abs_apply, sq_abs] at hsq
          rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
  have hsqrt_tend : Tendsto (fun N : ℕ ↦ Real.sqrt (∫ ω',
      (idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω' - lem7L1 ω') ^ 2
        ∂lem7UnitMeasure)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hfN_tend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ by simpa [Real.norm_eq_abs] using hbound N)
    (hsqrt_tend.congr fun N ↦ by simp only [idealProjection_apply])

/-- **Counterexample to Lemma 7 under finite-$N$ quantile continuity
alone (`arXiv:2101.10947v2`, Section 3.2, line 453)**: on `Ω = ℝ` with the uniform distribution
`P = volume.restrict (Set.Icc 0 1)`, `T = 2`, `d = 1`, `F 0 = ⊥`, `F 1 = F 2 = ⊤`,
monomial basis `Φ _ j s = (s 0) ^ (j + 1)`, `S t ω _ = if t = 0 then 0 else ω`, `η _ = 1 / 2`,
`α = 1 / 2`, `L 0 = 0`, and `L 1 ω = if ω < 1 / 2 then 0 else 10`, all standing hypotheses of
`tendsto_condL2Norm_idealLsmValue_var_const_init` together with finite-$N$ almost-sure continuity
of $u \mapsto \mathrm{VaR}_{t,u}(-(L_{t+1} + \widehat{V}_{N,t+1,\alpha}(L)))$ at $u = \alpha$
hold for every `t : Fin 2` and `N : ℕ`, yet $\widehat{V}_{N,0,1/2}(L) \to 10/3 \ne 0 = V_{0,1/2}(L)$
in $L^2(\mathbb{P})$. -/
theorem erratum_lem7_counterexample :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let F : Fin 3 → MeasurableSpace ℝ := fun t ↦ if t = 0 then ⊥ else Real.measurableSpace
    let Φ : Fin 2 → ℕ → (Fin 1 → ℝ) → ℝ := fun _ j s ↦ (s 0) ^ (j + 1)
    let S : Fin 3 → ℝ → Fin 1 → ℝ := fun t ω _ ↦ if t = 0 then 0 else ω
    let η : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let α : ℝ := 1 / 2
    let L : Fin 2 → ℝ → ℝ := fun t ω ↦ if t = 0 then 0 else if ω < 1 / 2 then 0 else 10
    let φ : Fin 2 → (ℝ → ℝ) → (ℝ → ℝ) :=
      fun s Z ↦ condCostOfCapitalVaR P (F s.castSucc) (η s) α Z
    IsProbabilityMeasure P ∧
    F 0 = ⊥ ∧
    (∀ t : Fin 3, F t ≤ Real.measurableSpace) ∧
    (∀ t : Fin 2, 0 ≤ η t) ∧
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ t : Fin 2, InCondL2 P (F t.succ) (L t)) ∧
    (∀ (t : Fin 2) {Z : ℝ → ℝ}, InCondL2 P (F t.succ) Z → InCondL2 P (F t.castSucc) (φ t Z)) ∧
    (∀ (t : Fin 2) (N : ℕ) (j : Fin (N + 1)), 1 ≤ t.val →
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j)) ∧
    (∀ (t : Fin 2) (N : ℕ), 1 ≤ t.val → (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef) ∧
    (∀ (t : Fin 2), 1 ≤ t.val → ∀ {Z : ℝ → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) ∧
    (∀ (t : Fin 2) (N : ℕ), ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (F t.castSucc)
          (-(L t + idealLsmValueConstInit P Φ S φ L N t.succ)) u ω) α) ∧
    ¬ Tendsto (fun N : ℕ ↦
      ∫ ω, (idealLsmValueConstInit P Φ S φ L N 0 ω - timePhiValue φ L 0 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  intro P F Φ S η α L φ
  have hL_eq_zero : L 0 = 0 := by ext ω; simp [L]
  have hL_eq_one : L 1 = lem7L1 := by ext ω; simp [L, lem7L1]
  have hS1 : S 1 = fun ω _ ↦ ω := by ext ω i; simp [S]
  have hPhi1 : Φ 1 = lem7Phi := rfl
  have hF_le : ∀ t : Fin 3, F t ≤ Real.measurableSpace := fun t ↦ by
    fin_cases t <;> [exact bot_le; exact le_rfl; exact le_rfl]
  have hL_in : ∀ t : Fin 2, InCondL2 lem7UnitMeasure (F t.succ) (L t) := fun t ↦ by
    fin_cases t
    · change InCondL2 lem7UnitMeasure (F 1) (L 0); rw [hL_eq_zero]; exact inCondL2_zero _ _
    · change InCondL2 lem7UnitMeasure Real.measurableSpace (L 1); rw [hL_eq_one]
      exact ⟨lem7L1_meas.aestronglyMeasurable, lem7L1_L2⟩
  have hφ_markov : ∀ (t : Fin 2) {Z : ℝ → ℝ}, InCondL2 lem7UnitMeasure (F t.succ) Z →
      InCondL2 lem7UnitMeasure (F t.castSucc) (φ t Z) := fun t Z hZ ↦
    condCostOfCapitalVaR_inCondL2 lem7UnitMeasure (hF_le t.castSucc) (η t)
      hZ.2 ⟨by norm_num, by norm_num⟩
  have hbasis_L2 : ∀ (t : Fin 2) (N : ℕ) (j : Fin (N + 1)), 1 ≤ t.val →
      InCondL2 lem7UnitMeasure (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j) := by
    intro t N j ht; have ht1 : t = 1 := Fin.ext (by omega); subst ht1
    change InCondL2 lem7UnitMeasure Real.measurableSpace (fun ω ↦ basisVec (Φ 1) N (S 1 ω) j)
    rw [hS1, hPhi1, show (fun ω ↦ basisVec lem7Phi N (fun _ ↦ ω) j) = fun ω : ℝ ↦ ω ^ (j : ℕ) from
      funext fun ω ↦ lem7_basisVec_eq N ω j]
    exact ⟨(continuous_pow _).aestronglyMeasurable, lem7_memLp_of_continuous (continuous_pow _)⟩
  have hgram_pos : ∀ (t : Fin 2) (N : ℕ), 1 ≤ t.val →
      (idealGramMatrix lem7UnitMeasure (Φ t) (S t.castSucc) N).PosDef := by
    intro t N ht; have ht1 : t = 1 := Fin.ext (by omega); subst ht1
    change (idealGramMatrix lem7UnitMeasure (Φ 1) (S 1) N).PosDef
    rw [hS1, hPhi1]; exact lem7_gram_posDef N
  have hdense : ∀ (t : Fin 2), 1 ≤ t.val → ∀ {Z : ℝ → ℝ},
      InCondL2 lem7UnitMeasure (F t.castSucc) Z → ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2
          ∂lem7UnitMeasure < ε := by
    intro t ht Z hZ ε hε; have ht1 : t = 1 := Fin.ext (by omega); subst ht1
    rw [show (1 : Fin 2).castSucc = 1 by decide, hS1, hPhi1]; exact lem7_poly_dense hZ.2 hε
  have hφ1_L1 : φ 1 lem7L1 =ᵐ[lem7UnitMeasure] lem7L1 := by
    change condCostOfCapitalVaR lem7UnitMeasure Real.measurableSpace (1 / 2) (1 / 2) lem7L1
      =ᵐ[lem7UnitMeasure] lem7L1
    exact lem7_phi_one_ae_eq lem7L1_L2
  have hfN_eq : ∀ N : ℕ, idealLsmValueConstInit lem7UnitMeasure Φ S φ L N 1 =
      idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 := by
    intro N; change idealLsmValueConstInit lem7UnitMeasure Φ S φ L N (1 : Fin 2).castSucc = _
    rw [idealLsmValueConstInit_step]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
      show (1 : Fin 2).succ = Fin.last 2 by decide, idealLsmValueConstInit_terminal, add_zero,
      show (1 : Fin 2).castSucc = 1 by decide, hL_eq_one, hS1, hPhi1]
    have hbeta : idealBeta lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N (φ 1 lem7L1) =
        idealBeta lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 := by
      rw [idealBeta_def, idealBeta_def]; congr 1; ext j; simp only [idealCrossVec_apply]
      exact integral_congr_ae (hφ1_L1.mono fun ω hω ↦ by simp only [hω])
    ext ω; simp only [idealProjection_apply, hbeta]
  have hcont_finite : ∀ (t : Fin 2) (N : ℕ), ∀ᵐ ω ∂lem7UnitMeasure, ContinuousAt
      (fun u ↦ condVaR lem7UnitMeasure (F t.castSucc)
        (-(L t + idealLsmValueConstInit lem7UnitMeasure Φ S φ L N t.succ)) u ω) α := by
    intro t N; fin_cases t
    · change ∀ᵐ ω ∂lem7UnitMeasure, ContinuousAt (fun u ↦ condVaR lem7UnitMeasure ⊥
        (-(L 0 + idealLsmValueConstInit lem7UnitMeasure Φ S φ L N 1)) u ω) α
      rw [hL_eq_zero, zero_add, hfN_eq N]
      let fN := idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1
      have hfN_cont := lem7_idealProjection_continuous N lem7L1
      have hq_at : ContinuousAt (fun u ↦ (Measure.map fN lem7UnitMeasure).quantile (1 - u))
          (1 / 2) :=
        ((continuousOn_quantile_map_lem7 hfN_cont) (1 - 1 / 2)
          ⟨by norm_num, by norm_num⟩).continuousAt
          (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩) |>.comp
            (continuous_const.sub continuous_id).continuousAt
      filter_upwards [condLaw_bot_ae_eq_map_lem7 hfN_cont.measurable] with ω hω
      have hfun : (fun u ↦ condVaR lem7UnitMeasure ⊥ (-fN) u ω) =
          fun u ↦ (Measure.map fN lem7UnitMeasure).quantile (1 - u) := by
        ext u; rw [condVaR_neg, condQuantile_def, hω]
      rwa [hfun]
    · change ∀ᵐ ω ∂lem7UnitMeasure, ContinuousAt (fun u ↦ condVaR lem7UnitMeasure
        Real.measurableSpace (-(L 1 + idealLsmValueConstInit lem7UnitMeasure Φ S φ L N
          (Fin.last 2))) u ω) α
      rw [idealLsmValueConstInit_terminal, add_zero, hL_eq_one]
      filter_upwards [condLaw_eq_dirac_lem7 lem7L1_meas] with ω hω
      have hev : (fun u ↦ condVaR lem7UnitMeasure Real.measurableSpace (-lem7L1) u ω) =ᶠ[𝓝 (1 / 2)]
          fun _ ↦ lem7L1 ω := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)]
          with u hu
        rw [condVaR_neg, condQuantile_def, hω,
          quantile_dirac_lem7 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      exact continuousAt_const.congr hev.symm
  refine ⟨instIsProbabilityMeasure_lem7UnitMeasure, rfl, hF_le, fun _ ↦ by norm_num,
    ⟨by norm_num, by norm_num⟩, hL_in, hφ_markov, hbasis_L2, hgram_pos, hdense, hcont_finite, ?_⟩
  have hV1_ae : timePhiValue φ L 1 =ᵐ[lem7UnitMeasure] lem7L1 := by
    change timePhiValue φ L (1 : Fin 2).castSucc =ᵐ[lem7UnitMeasure] lem7L1
    rw [timePhiValue_step, show (1 : Fin 2).succ = Fin.last 2 by decide, timePhiValue_terminal,
      add_zero, hL_eq_one]
    exact hφ1_L1
  have hV0_ae : timePhiValue φ L 0 =ᵐ[lem7UnitMeasure] 0 := by
    change timePhiValue φ L (0 : Fin 2).castSucc =ᵐ[lem7UnitMeasure] 0
    rw [timePhiValue_step, hL_eq_zero, zero_add, show (0 : Fin 2).succ = 1 by decide]
    have hlaw_V1 := condLaw_congr_ae lem7UnitMeasure ⊥ hV1_ae
    have hvar0 : condVaR lem7UnitMeasure ⊥ (-(timePhiValue φ L 1)) (1 / 2) =ᵐ[lem7UnitMeasure]
        0 := by
      filter_upwards [condLaw_bot_ae_eq_map_lem7 lem7L1_meas] with ω hω
      rw [condVaR_neg, condQuantile_def, hlaw_V1, hω,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, lem7_L1_quantile_half]; rfl
    have hmax0 : (fun ω' ↦ max (condVaR lem7UnitMeasure ⊥ (-(timePhiValue φ L 1)) (1 / 2) ω' -
        timePhiValue φ L 1 ω') 0) =ᵐ[lem7UnitMeasure] 0 := by
      filter_upwards [hvar0, hV1_ae] with ω hω1 hω2
      dsimp only [Pi.zero_apply] at hω1 ⊢; rw [hω1, hω2]
      exact max_eq_right (by dsimp [lem7L1]; split_ifs <;> norm_num)
    have hce0 : lem7UnitMeasure[fun ω' ↦ max (condVaR lem7UnitMeasure ⊥ (-(timePhiValue φ L 1))
        (1 / 2) ω' - timePhiValue φ L 1 ω') 0 | ⊥] =ᵐ[lem7UnitMeasure] 0 :=
      (condExp_congr_ae hmax0).trans (EventuallyEq.of_eq condExp_zero)
    filter_upwards [hvar0, hce0] with ω h1 h2
    change condCostOfCapitalVaR lem7UnitMeasure ⊥ (1 / 2) (1 / 2) (timePhiValue φ L 1) ω = 0
    rw [condCostOfCapitalVaR_def, h1, h2]; simp
  have hVhat0_val : ∀ N : ℕ, idealLsmValueConstInit lem7UnitMeasure Φ S φ L N 0 =ᵐ[lem7UnitMeasure]
      fun _ ↦ 5 - (2 / 3 : ℝ) * ∫ ω',
        max (5 - idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω') 0
          ∂lem7UnitMeasure := by
    intro N; change idealLsmValueConstInit lem7UnitMeasure Φ S φ L N (0 : Fin 2).castSucc =ᵐ[_] _
    rw [idealLsmValueConstInit_step]
    simp only [Fin.val_zero, ↓reduceIte, show (0 : Fin 2).succ = 1 by decide, hfN_eq N,
      hL_eq_zero, zero_add]
    let fN := idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1
    have hfN_cont := lem7_idealProjection_continuous N lem7L1
    have hvar_fN : condVaR lem7UnitMeasure ⊥ (-fN) (1 / 2) =ᵐ[lem7UnitMeasure] fun _ ↦ (5 : ℝ) := by
      filter_upwards [condLaw_bot_ae_eq_map_lem7 hfN_cont.measurable] with ω hω
      rw [condVaR_neg, condQuantile_def, hω, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        lem7_quantile_symm_eq_five hfN_cont (lem7_idealProjection_symm N)]
    have hce_fN : lem7UnitMeasure[fun ω' ↦
        max (condVaR lem7UnitMeasure ⊥ (-fN) (1 / 2) ω' - fN ω') 0 | ⊥] =ᵐ[lem7UnitMeasure]
        fun _ ↦ ∫ ω', max (5 - fN ω') 0 ∂lem7UnitMeasure := by
      refine (condExp_congr_ae (hvar_fN.mono fun ω hω ↦ by dsimp only at hω; rw [hω])).trans ?_
      rw [condExp_bot]
    have hφ0_fN : φ 0 fN =ᵐ[lem7UnitMeasure]
        fun _ ↦ 5 - (2 / 3 : ℝ) * ∫ ω', max (5 - fN ω') 0 ∂lem7UnitMeasure := by
      filter_upwards [hvar_fN, hce_fN] with ω h1 h2
      change condCostOfCapitalVaR lem7UnitMeasure ⊥ (1 / 2) (1 / 2) fN ω = _
      rw [condCostOfCapitalVaR_def, h1, h2]; norm_num
    filter_upwards with ω
    rw [idealProjection_zero_var, integral_congr_ae hφ0_fN, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have heq : ∀ N : ℕ, (∫ ω, (idealLsmValueConstInit lem7UnitMeasure Φ S φ L N 0 ω -
      timePhiValue φ L 0 ω) ^ 2 ∂lem7UnitMeasure) = (5 - (2 / 3 : ℝ) * ∫ ω',
        max (5 - idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω') 0
          ∂lem7UnitMeasure) ^ 2 := fun N ↦ by
    have hae : (fun ω ↦ (idealLsmValueConstInit lem7UnitMeasure Φ S φ L N 0 ω -
        timePhiValue φ L 0 ω) ^ 2) =ᵐ[lem7UnitMeasure] fun _ ↦ (5 - (2 / 3 : ℝ) * ∫ ω',
          max (5 - idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω') 0
            ∂lem7UnitMeasure) ^ 2 :=
      (hVhat0_val N).mp (hV0_ae.mono fun ω h2 h1 ↦ by
        dsimp only; rw [h1, h2, Pi.zero_apply, sub_zero])
    rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hobj_tend : Tendsto (fun N : ℕ ↦ ∫ ω, (idealLsmValueConstInit lem7UnitMeasure Φ S φ L N 0 ω -
      timePhiValue φ L 0 ω) ^ 2 ∂lem7UnitMeasure) atTop (𝓝 ((10 / 3 : ℝ) ^ 2)) := by
    simp_rw [heq]
    have hlim : Tendsto (fun N : ℕ ↦ 5 - (2 / 3 : ℝ) * ∫ ω',
        max (5 - idealProjection lem7UnitMeasure lem7Phi (fun ω _ ↦ ω) N lem7L1 ω') 0
          ∂lem7UnitMeasure) atTop (𝓝 (10 / 3 : ℝ)) := by
      convert ((tendsto_const_nhds (x := (5 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul lem7_L1_max_tendsto)); norm_num
    exact (hlim.congr fun N ↦ by simp only [idealProjection_apply]).pow 2
  intro hzero
  have heq0 : ((10 / 3 : ℝ) ^ 2) = 0 := tendsto_nhds_unique hobj_tend hzero; norm_num at heq0

end ErratumLem7Counterexample

end Papers.arxiv_2101_10947
