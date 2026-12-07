module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01660.Defs
public import Papers.arxiv_2106_01660.ExploreThenCommit
public import Papers.arxiv_2106_01660.LeastSquares
public import Papers.arxiv_2106_01660.SphericalMoments
public import Papers.arxiv_2106_01660.WarmStart
public import Papers.arxiv_2106_01660.WarmStartSubspace
public import Papers.arxiv_2106_01660.WarmStartLoop

/-!
# Bandit Phase Retrieval: Warm-Start Stopping-Time and Alignment Guarantees

This module formalizes the warm-start inductive correctness proof, high-probability alignment
guarantee, expected stopping-time bound (``), and Stage-1 expected regret bound
from Sections 5–6 of *Bandit Phase Retrieval* (`arXiv:2106.01660v2`) under standard Lean axioms.

## Main declarations

- `warmOutputAction_align_of_not_badUpTo`: alignment $\langle \widehat{A}_w, \theta_\star
  \rangle^2 \ge r^2 / 64$ whenever $T(\omega) < n$ and $\omega \notin \mathrm{badNoiseUpTo}(r, T)$.
- `thm_warm_part1`, `thm_warm_part2`, `thm_warm`: expected stopping time
  $\mathbb{E}[T] \le C_{\mathrm{warm}} d^2 \log n \log d / r^4$ and high-probability guarantee
  $\mathbb{P}(T = n \lor \langle \widehat{A}_w, \theta_\star \rangle^2 \ge r^2 / 64) \ge 1 - 1 / n$.
- `warm_expected_regret_bound`, `stage1_warm_regret_le`: Section 6 Stage-1 warm-start regret bounds.

## Source correspondence

- `rank-1.tex`, Section 5 (``, lines 434–606) and
  Section 6 (lines 616–622).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Inductive Good-State Invariant and High-Probability Alignment (`` (2)) -/

private def IsWarmGoodLoop (r : ℝ) (d n : ℕ) (θ_star : EuclideanSpace ℝ (Fin d))
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) : Prop :=
  (st.2.1 ≠ [] → ∃ s : ℝ, IsWarmValidSet st.2.1.toFinset (warmEffTau r d) θ_star s) ∧
  (st.2.2 = true → st.1 < n → r ^ 2 / 16 ≤ warmListNormSqSum st.2.1 ∨ d ≤ st.2.1.length)

private lemma isWarmGoodLoop_step {d n t₀ : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : 2 ≤ d) (hn : 2 ≤ n) (ht₀ : t₀ ≤ n) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) {ω : PolicySeed d n × (Fin n → ℝ)}
    (hgood : ω ∉ badNoiseUpTo r t₀) {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (horth : IsWarmOrthoList (warmEffTau r d) st.2.1) (hst : IsWarmGoodLoop r d n θ_star st)
    (hnot_pre : st.2.2 = false → st.1 < n ∧ st.2.1.length < d ∧
      warmListNormSqSum st.2.1 < r ^ 2 / 16)
    (z : EuclideanSpace ℝ (Fin d))
    (hstep_le : (warmObsStep r d n st z (warmEnvBlockAvg r θ_star ω.2 st z)).1 ≤ t₀) :
    let st' := warmObsStep r d n st z (warmEnvBlockAvg r θ_star ω.2 st z)
    IsWarmGoodLoop r d n θ_star st' ∧
      (st.2.2 = false → z ∈ goodWarmSeedSet r θ_star st.2.1 →
        st'.2.2 = true ∨ st.2.1.length + 1 ≤ st'.2.1.length) := by
  classical
  intro st'
  have hd0 : 0 < d := by omega
  have hτ0 : 0 < warmEffTau r d := warmEffTau_pos hr0 hd0
  by_cases hpre : isWarmPreHalted r d n st
  · have hst' : st' = (st.1, st.2.1, true) := warmObsStep_of_pre hpre z _
    have hhalt_true : st.2.2 = true := by
      by_contra hnf
      have hf : st.2.2 = false := Bool.eq_false_iff.mpr hnf
      have hnp := hnot_pre hf
      rw [isWarmPreHalted_iff] at hpre
      rcases hpre with h1 | h1 | h1 | h1 | h1 | h1 <;>
        [exact hnf h1; linarith; omega; omega; omega; linarith]
    rw [hst']
    exact ⟨⟨hst.1, fun _ hlt ↦ hst.2 hhalt_true hlt⟩, fun hf _ ↦ by simp [hhalt_true] at hf⟩
  · have hf : st.2.2 = false := by
      by_contra hnf
      exact hpre (Or.inl (by cases h : st.2.2 <;> simp_all))
    have hnp := hnot_pre hf
    by_cases hover : n < st.1 + warmStageBatchLen r d n st.2.1.length
    · have hst' : st' = (n, st.2.1, true) := warmObsStep_of_over hpre hover z _
      rw [hst']
      exact ⟨⟨hst.1, fun _ hlt ↦ (lt_irrefl n hlt).elim⟩, fun _ _ ↦ Or.inl rfl⟩
    · push Not at hover
      have hfit_t0 : st.1 + warmStageBatchLen r d n st.2.1.length ≤ t₀ := by
        have h1 : st'.1 = st.1 + warmStageBatchLen r d n st.2.1.length :=
          warmObsStep_of_fit_round hpre hover z _
        linarith
      have hnoise := warmExtractBlockAvg_bound_of_not_badUpTo hr0 hr1 hd hn hnp.2.1 hfit_t0 ht₀
        hgood
      let v := warmSampleDir st.2.1 z
      let u := warmListNormalizedVec st.2.1
      let X_avg := warmEnvBlockAvg r θ_star ω.2 st z
      let c := warmObsCoeff st.2.1.length u v X_avg
      have hacc_and_valid :
          (isWarmAccepted r d v c →
            ∃ s : ℝ, IsWarmValidSet ((c • v) :: st.2.1).toFinset (warmEffTau r d) θ_star s) ∧
          (z ∈ goodWarmSeedSet r θ_star st.2.1 → isWarmAccepted r d v c) := by
        by_cases hk0 : st.2.1.length = 0
        · have hE_nil : st.2.1 = [] := List.eq_nil_of_length_eq_zero hk0
          have hc_eq : c = Real.sqrt (X_avg 0) := by
            simp only [c, warmObsCoeff_def, hk0, ↓reduceIte]
          have hX0_eq : X_avg 0 =
              ⟪v, θ_star⟫_ℝ ^ 2 + warmExtractBlockAvg r d n 0 st.1 ω.2 0 := by
            dsimp only [X_avg]
            rw [warmEnvBlockAvg_def]
            simp only [hk0, ↓reduceIte, v]
          have hη0_le : |warmExtractBlockAvg r d n 0 st.1 ω.2 0| ≤ warmEffTau r d ^ 2 / 2 :=
            hnoise.1 hk0
          have hX0_sub : |X_avg 0 - ⟪v, θ_star⟫_ℝ ^ 2| ≤ warmEffTau r d ^ 2 / 2 := by
            simpa [hX0_eq] using hη0_le
          refine ⟨fun hacc ↦ ?_, fun hseed ↦ ?_⟩
          · rw [isWarmAccepted_iff] at hacc
            have hv_sph : v ∈ euclideanSphere d 1 := norm_sphereProj_eq_one_of_half_le hacc.1
            have hc_sq : warmEffTau r d ^ 2 ≤ Real.sqrt (X_avg 0) ^ 2 := by
              rw [← hc_eq]; exact hacc.2
            have hX0_nonneg : 0 ≤ X_avg 0 := by
              by_contra hneg; push Not at hneg
              rw [Real.sqrt_eq_zero_of_nonpos hneg.le, zero_pow two_ne_zero] at hc_sq
              linarith [sq_pos_of_pos hτ0]
            have hX0_ge : warmEffTau r d ^ 2 ≤ X_avg 0 := by
              rwa [Real.sq_sqrt hX0_nonneg] at hc_sq
            have hbase := step3_warm_base_case hv_sph hX0_ge θ_star hX0_sub
            refine ⟨if 0 ≤ ⟪v, θ_star⟫_ℝ then 1 else -1, ?_⟩
            simpa [hE_nil, hc_eq] using hbase
          · rw [goodWarmSeedSet_def] at hseed
            have hseed' : 2 * warmEffTau r d ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2 := by
              simpa only [hE_nil, ↓reduceIte, Set.mem_ofPred_eq, v] using hseed
            have hv_ne : v ≠ 0 := fun h0 ↦ by
              rw [h0, inner_zero_left, zero_pow two_ne_zero] at hseed'
              linarith [sq_pos_of_pos hτ0]
            have hv_norm : ‖v‖ = 1 := by
              have hgz : gramSchmidtProj st.2.1 z ≠ 0 := fun h0 ↦
                hv_ne (by simp [v, warmSampleDir_def, h0, sphereProj_zero])
              exact mem_euclideanSphere_iff.mp
                (sphereProj_mem_euclideanSphere_of_ne_zero zero_le_one hgz)
            have hX0_ge : warmEffTau r d ^ 2 ≤ X_avg 0 := by
              have h1 := (abs_le.mp hX0_sub).1; linarith [sq_pos_of_pos hτ0]
            have hc_sq : warmEffTau r d ^ 2 ≤ c ^ 2 := by
              rw [hc_eq, Real.sq_sqrt ((sq_nonneg _).trans hX0_ge)]; exact hX0_ge
            rw [isWarmAccepted_iff]
            exact ⟨by linarith, hc_sq⟩
        · have hk_pos : 0 < st.2.1.length := Nat.pos_of_ne_zero hk0
          have hE_ne : st.2.1 ≠ [] := List.ne_nil_of_length_pos hk_pos
          rcases hst.1 hE_ne with ⟨s, hsE⟩
          have hbridge := list_toFinset_bridge horth
          have hcard : st.2.1.toFinset.card = st.2.1.length := hbridge.1
          have hcard_ge := card_mul_tau_sq_le_sum_norm_sq_of_isWarmValidSet hsE
          rw [hcard] at hcard_ge
          have hk_cast_pos : (0 : ℝ) < st.2.1.length := Nat.cast_pos.mpr hk_pos
          have hsum_pos : 0 < ∑ w ∈ st.2.1.toFinset, ‖w‖ ^ 2 := by
            linarith [show 0 < (st.2.1.length : ℝ) * warmEffTau r d ^ 2 by positivity]
          have hu_sph : u ∈ euclideanSphere d 1 := by
            dsimp only [u]; rw [hbridge.2.2.1]
            exact warmNormalizedVec_mem_euclideanSphere
              (warmSumVec_ne_zero_of_sum_norm_sq_pos hsE hsum_pos)
          have huv : ⟪u, v⟫_ℝ = 0 := horth.inner_warmListNormalizedVec_warmSampleDir z
          have hu_star :
              warmEffTau r d * Real.sqrt (st.2.1.length : ℝ) / 2 ≤ s * ⟪u, θ_star⟫_ℝ := by
            dsimp only [u]; rw [hbridge.2.2.1]
            have h1 := step1_signed_inner_warmNormalizedVec_ge hsE hsum_pos
            calc warmEffTau r d * Real.sqrt (st.2.1.length : ℝ) / 2
              _ = (1 / 2 : ℝ) * Real.sqrt ((st.2.1.length : ℝ) * warmEffTau r d ^ 2) := by
                rw [Real.sqrt_mul hk_cast_pos.le, Real.sqrt_sq hτ0.le]; ring
              _ ≤ (1 / 2 : ℝ) * Real.sqrt (∑ w ∈ st.2.1.toFinset, ‖w‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard_ge) (by positivity)
              _ ≤ s * ⟪warmNormalizedVec st.2.1.toFinset, θ_star⟫_ℝ := h1
          have hs_sq : s ^ 2 = 1 := sq_eq_one_of_sign hsE.1
          have hsθ_norm : ‖s • θ_star‖ ≤ 1 := by
            have : ‖s • θ_star‖ ^ 2 = r ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs_sq, one_mul,
                mem_euclideanSphere_iff.mp hθ]
            have : ‖s • θ_star‖ ^ 2 ≤ 1 ^ 2 := by nlinarith
            exact (abs_le_of_sq_le_sq' this zero_le_one).2
          have hu_sθ : 0 ≤ ⟪u, s • θ_star⟫_ℝ := by
            rw [real_inner_smul_right]
            exact (by positivity : 0 ≤ warmEffTau r d * Real.sqrt st.2.1.length / 2).trans hu_star
          have hX_sθ : ∀ b : Fin 3, X_avg b =
              ⟪warmBatchDesign 1 u v b, s • θ_star⟫_ℝ ^ 2 +
                warmExtractBlockAvg r d n st.2.1.length st.1 ω.2 b := fun b ↦ by
            dsimp only [X_avg]; rw [warmEnvBlockAvg_def]
            simp only [hk0, ↓reduceIte, u, v, real_inner_smul_right, mul_pow, hs_sq, one_mul]
          let θ_hat := warmSubspaceEstimator u v X_avg
          have hc_eq : c = ⟪v, θ_hat⟫_ℝ := by
            simp only [c, warmObsCoeff_def, hk0, ↓reduceIte, θ_hat]
          have herr_of_v :
              v ∈ euclideanSphere d 1 → |⟪v, s • θ_star - θ_hat⟫_ℝ| ≤ warmEffTau r d / 2 :=
            fun hv_sph ↦ by
              have hsub := warmSubspaceEstimator_error_le hu_sph hv_sph huv hsθ_norm hu_sθ hX_sθ
              have herr_bound :
                  ⟪warmPlusAction u v, s • θ_star - θ_hat⟫_ℝ ^ 2 *
                    ⟪warmPlusAction u v, s • θ_star + θ_hat⟫_ℝ ^ 2 +
                  ⟪warmMinusAction u v, s • θ_star - θ_hat⟫_ℝ ^ 2 *
                    ⟪warmMinusAction u v, s • θ_star + θ_hat⟫_ℝ ^ 2 +
                  ⟪v, s • θ_star - θ_hat⟫_ℝ ^ 2 * ⟪v, s • θ_star + θ_hat⟫_ℝ ^ 2 ≤
                  (warmBeta n / 8) / (warmIterBatchSize r d n st.2.1.length : ℝ) :=
                hsub.2.trans (hnoise.2 hk_pos)
              have hm_pos : (0 : ℝ) < warmIterBatchSize r d n st.2.1.length :=
                Nat.cast_pos.mpr (warmIterBatchSize_pos hr0 hd0 (by omega) hk_pos)
              have hr_eff : 0 < r / Real.sqrt 2 := div_pos hr0 (Real.sqrt_pos.mpr zero_lt_two)
              have hstep4 := (step4_eq_warm hr_eff hd0 hk_pos hm_pos u v θ_star θ_hat
                hu_star hsub.1 herr_bound).2
              have hm_ge : 128 * (d : ℝ) ^ 2 * (warmBeta n / 8) /
                  ((st.2.1.length : ℝ) * (r / Real.sqrt 2) ^ 4) ≤
                  (warmIterBatchSize r d n st.2.1.length : ℝ) := by
                have hrew : 128 * (d : ℝ) ^ 2 * (warmBeta n / 8) /
                    ((st.2.1.length : ℝ) * (r / Real.sqrt 2) ^ 4) =
                    64 * (d : ℝ) ^ 2 * warmBeta n / ((st.2.1.length : ℝ) * r ^ 4) := by
                  have : (r / Real.sqrt 2) ^ 4 = r ^ 4 / 4 := by
                    calc (r / Real.sqrt 2) ^ 4 = ((r / Real.sqrt 2) ^ 2) ^ 2 := by ring
                      _ = r ^ 4 / 4 := by rw [div_pow, Real.sq_sqrt zero_le_two]; ring
                  rw [this]; ring
                rw [hrew]; exact le_warmIterBatchSize r d n st.2.1.length
              have hsq := hstep4 hm_ge
              have hsq' : ⟪v, s • θ_star - θ_hat⟫_ℝ ^ 2 ≤ (warmEffTau r d / 2) ^ 2 := by
                rw [div_pow, warmEffTau_def]; norm_num; exact hsq
              rw [← sq_abs] at hsq'
              exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
          refine ⟨fun hacc ↦ ?_, fun hseed ↦ ?_⟩
          · rw [isWarmAccepted_iff] at hacc
            have hv_sph : v ∈ euclideanSphere d 1 := norm_sphereProj_eq_one_of_half_le hacc.1
            have herr := herr_of_v hv_sph
            have hstop : warmEffTau r d ≤ |⟪v, θ_hat⟫_ℝ| := by
              have h1 : warmEffTau r d ^ 2 ≤ |⟪v, θ_hat⟫_ℝ| ^ 2 := by
                rw [sq_abs, ← hc_eq]; exact hacc.2
              exact (abs_le_of_sq_le_sq' h1 (abs_nonneg _)).2
            have hv_orth : ∀ w ∈ st.2.1.toFinset, ⟪w, v⟫_ℝ = 0 := fun w hw ↦
              horth.inner_warmSampleDir_eq_zero z (List.mem_toFinset.mp hw)
            have hind := step4_warm_inductive_step hsE hv_sph hv_orth hstop herr
            exact ⟨s, by simpa [hc_eq] using hind⟩
          · rw [goodWarmSeedSet_def] at hseed
            have hseed' : (9 / 4 : ℝ) * warmEffTau r d ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2 := by
              simpa only [hE_ne, ↓reduceIte, Set.mem_ofPred_eq, v] using hseed
            have hv_ne : v ≠ 0 := fun h0 ↦ by
              rw [h0, inner_zero_left, zero_pow two_ne_zero] at hseed'
              linarith [sq_pos_of_pos hτ0]
            have hv_sph : v ∈ euclideanSphere d 1 := by
              have hgz : gramSchmidtProj st.2.1 z ≠ 0 := fun h0 ↦
                hv_ne (by simp [v, warmSampleDir_def, h0, sphereProj_zero])
              exact sphereProj_mem_euclideanSphere_of_ne_zero zero_le_one hgz
            have herr := herr_of_v hv_sph
            have hhalt := (step5_halt_of_good_sample hτ0.le hsE.1 hseed' herr).2
            rw [← hc_eq] at hhalt
            rw [isWarmAccepted_iff]
            exact ⟨by linarith [mem_euclideanSphere_iff.mp hv_sph], hhalt⟩
      by_cases hacc : isWarmAccepted r d v c
      · obtain ⟨hround, hE_eq, hhalt_iff⟩ := warmObsStep_of_acc hpre hover z X_avg hacc
        refine ⟨⟨fun _ ↦ ?_, fun hhalt hlt ↦ ?_⟩, fun _ _ ↦ Or.inr (by rw [hE_eq]; simp)⟩
        · rw [hE_eq]; exact hacc_and_valid.1 hacc
        · have hpost := hhalt_iff.mp hhalt
          rw [isWarmPostHalted_iff] at hpost
          rw [hE_eq]
          rw [hround] at hlt
          rcases hpost with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr h1
          · omega
      · have hrej : st' =
            (st.1 + warmStageBatchLen r d n st.2.1.length, st.2.1,
              decide (n ≤ st.1 + warmStageBatchLen r d n st.2.1.length)) :=
          warmObsStep_of_rej hpre hover z X_avg hacc
        refine ⟨⟨fun hne ↦ by rw [hrej]; exact hst.1 (by simpa [hrej] using hne),
          fun hhalt hlt ↦ ?_⟩, fun _ hseed ↦ (hacc (hacc_and_valid.2 hseed)).elim⟩
        rw [hrej] at hhalt hlt
        dsimp only at hhalt hlt
        have := of_decide_eq_true hhalt
        omega

private lemma isWarmGoodLoop_warmEnvStateAt_upTo {d n t₀ : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hd : 2 ≤ d) (hn : 2 ≤ n) (ht₀ : t₀ ≤ n)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r)
    {ω : PolicySeed d n × (Fin n → ℝ)} (hgood : ω ∉ badNoiseUpTo r t₀) :
    ∀ l : ℕ, (warmEnvStateAt r θ_star ω l).1 ≤ t₀ →
      IsWarmGoodLoop r d n θ_star (warmEnvStateAt r θ_star ω l) := by
  intro l hle
  induction l with
  | zero =>
    rw [warmEnvStateAt_zero]
    refine ⟨fun h ↦ (h rfl).elim, fun h _ ↦ ?_⟩
    have h1 := of_decide_eq_true h
    rcases h1 with h2 | h2 | h2 <;> [linarith; omega; omega]
  | succ l ih =>
    have hprev_le : (warmEnvStateAt r θ_star ω l).1 ≤ t₀ :=
      (warmEnvStateAt_succ_mono r θ_star ω l).1.trans hle
    have hnot : (warmEnvStateAt r θ_star ω l).2.2 = false →
        (warmEnvStateAt r θ_star ω l).1 < n ∧ (warmEnvStateAt r θ_star ω l).2.1.length < d ∧
        warmListNormSqSum (warmEnvStateAt r θ_star ω l).2.1 < r ^ 2 / 16 := fun hf ↦ by
      have h1 := warmEnvStateAt_not_halted (by omega) θ_star ω l hf
      exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
    rw [warmEnvStateAt_succ] at hle ⊢
    exact (isWarmGoodLoop_step hr0 hr1 hd hn ht₀ hθ hgood
      (isWarmOrthoList_warmEnvStateAt r θ_star ω l) (ih hprev_le) hnot _ hle).1

private lemma warmOutputAction_align_of_gs {d n : ℕ} {r : ℝ} (hr0 : 0 < r) (hd : 2 ≤ d)
    (hn : 2 ≤ n) {θ_star : EuclideanSpace ℝ (Fin d)} {ω : PolicySeed d n × (Fin n → ℝ)}
    (hlt : warmStoppingTime r d n θ_star ω < n)
    (hgs : IsWarmGoodLoop r d n θ_star (warmEnvStateAt r θ_star ω n)) :
    r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2 := by
  have hd0 : 0 < d := by omega
  have hhalt : (warmEnvStateAt r θ_star ω n).2.2 = true :=
    warmEnvStateAt_halted_at_n (by omega) θ_star ω
  have horth := isWarmOrthoList_warmEnvStateAt r θ_star ω n
  have hbridge := list_toFinset_bridge horth
  have hpost := hgs.2 hhalt hlt
  have hE_ne : (warmEnvStateAt r θ_star ω n).2.1 ≠ [] := by
    intro hnil
    rcases hpost with h1 | h1
    · rw [hnil, warmListNormSqSum_nil] at h1; linarith [sq_pos_of_pos hr0]
    · rw [hnil] at h1; change d ≤ 0 at h1; omega
  rcases hgs.1 hE_ne with ⟨s, hsE⟩
  have hsum_ge : r ^ 2 / 16 ≤ ∑ w ∈ (warmEnvStateAt r θ_star ω n).2.1.toFinset, ‖w‖ ^ 2 := by
    rcases hpost with h1 | h1
    · rwa [← hbridge.2.2.2]
    · have hcard_ge := card_mul_tau_sq_le_sum_norm_sq_of_isWarmValidSet hsE
      rw [hbridge.1, warmEffTau_sq] at hcard_ge
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
      have hlen_ge : (d : ℝ) ≤ ((warmEnvStateAt r θ_star ω n).2.1.length : ℝ) :=
        Nat.cast_le.mpr h1
      have h2 : r ^ 2 / 2 ≤
          ((warmEnvStateAt r θ_star ω n).2.1.length : ℝ) * (r ^ 2 / (2 * (d : ℝ))) := by
        calc r ^ 2 / 2 = (d : ℝ) * (r ^ 2 / (2 * (d : ℝ))) := by field_simp [hd_pos.ne']
          _ ≤ ((warmEnvStateAt r θ_star ω n).2.1.length : ℝ) * (r ^ 2 / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hlen_ge (by positivity)
      linarith [sq_pos_of_pos hr0]
  have hsum_pos : 0 < ∑ w ∈ (warmEnvStateAt r θ_star ω n).2.1.toFinset, ‖w‖ ^ 2 :=
    (by positivity : 0 < r ^ 2 / 16).trans_le hsum_ge
  have hvec_ne : (warmEnvStateAt r θ_star ω n).2.1.sum ≠ 0 := by
    rw [hbridge.2.1]; exact warmSumVec_ne_zero_of_sum_norm_sq_pos hsE hsum_pos
  have hout : warmOutputAction r d n θ_star ω =
      warmNormalizedVec (warmEnvStateAt r θ_star ω n).2.1.toFinset := by
    rw [warmOutputAction_def]; simp [hd0, hvec_ne, hbridge.2.2.1]
  rw [hout]
  have hstep1 := step1_inner_warmNormalizedVec_sq_ge hsE hsum_pos
  linarith

/-- Prefix-localized alignment guarantee: if $T(\omega) < n$ and $\omega \notin
\mathrm{badNoiseUpTo}(r, T(\omega))$, then $\langle \widehat{A}_w(\omega), \theta_\star
\rangle^2 \ge r^2 / 64$. -/
theorem warmOutputAction_align_of_not_badUpTo {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) {ω : PolicySeed d n × (Fin n → ℝ)}
    (hlt : warmStoppingTime r d n θ_star ω < n)
    (hgood : ω ∉ badNoiseUpTo r (warmStoppingTime r d n θ_star ω)) :
    r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2 :=
  warmOutputAction_align_of_gs hr0 hd hn hlt
    (isWarmGoodLoop_warmEnvStateAt_upTo hr0 hr1 hd hn hlt.le hθ hgood n le_rfl)

/-- High-probability correctness guarantee (`` part 2) for the warm-start phase. -/
theorem thm_warm_part2 {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) :
    1 - 1 / (n : ℝ) ≤
      (envMeasure d n).real
        {ω : PolicySeed d n × (Fin n → ℝ) |
          warmStoppingTime r d n θ_star ω = n ∨
            r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2} := by
  have hsub : (badNoiseSeqUnion r)ᶜ ⊆
      {ω : PolicySeed d n × (Fin n → ℝ) |
        warmStoppingTime r d n θ_star ω = n ∨
          r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2} := fun ω hgood ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hgood ⊢
    have hle : warmStoppingTime r d n θ_star ω ≤ n := warmStoppingTime_le r d n θ_star ω
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl heq
    · refine Or.inr (warmOutputAction_align_of_not_badUpTo hd hn hr0 hr1 hθ hlt ?_)
      exact fun hbad ↦ hgood (badNoiseUpTo_subset_badNoiseSeqUnion r _ hbad)
  have hcompl : 1 - 1 / (n : ℝ) ≤ (envMeasure d n).real (badNoiseSeqUnion r)ᶜ := by
    rw [measureReal_compl (measurableSet_badNoiseSeqUnion r), probReal_univ]
    linarith [measureReal_badNoiseSeqUnion_le hr0 hd hn]
  exact hcompl.trans (measureReal_mono hsub (measure_ne_top _ _))

/-! ### 2. Expected Stopping-Time Bound (`` (1)) and Stage-1 Regret -/

private lemma goodWarmSeedSet_measureReal_ge {d n : ℕ} {r : ℝ} (hr0 : 0 < r) (hd : 0 < d)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r)
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (horth : IsWarmOrthoList (warmEffTau r d) st.2.1)
    (hst : IsWarmGoodLoop r d n θ_star st) (hsum : warmListNormSqSum st.2.1 ≤ r ^ 2 / 16) :
    sphereAntiConcConst ≤ (stdGaussianVecMeasure d).real (goodWarmSeedSet r θ_star st.2.1) := by
  classical
  by_cases hE_nil : st.2.1 = []
  · have h1 := lem_sphere (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (Submodule.mem_top (x := θ_star))
    have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    have hsub_top : uniformSubspaceSphereMeasure d ⊤ = uniformSphereMeasure d 1 := by
      rw [uniformSubspaceSphereMeasure_def, uniformSphereMeasure_def]
      congr 1
      funext x
      rw [Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]
    have hθ_norm : ‖θ_star‖ = r := mem_euclideanSphere_iff.mp hθ
    rw [hsub_top, hfin, hθ_norm, uniformSphereMeasure_def] at h1
    have hmeas : MeasurableSet
        {X : EuclideanSpace ℝ (Fin d) | r ^ 2 / (d : ℝ) ≤ ⟪X, θ_star⟫_ℝ ^ 2} :=
      measurableSet_le measurable_const
        (((Continuous.inner continuous_id continuous_const).measurable).pow_const 2)
    rw [map_measureReal_apply (measurable_sphereProj d 1) hmeas] at h1
    refine h1.trans (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, goodWarmSeedSet_def, hE_nil, ↓reduceIte,
      warmSampleDir_def, gramSchmidtProj_nil] at hz ⊢
    have hrew : 2 * warmEffTau r d ^ 2 = r ^ 2 / (d : ℝ) := by
      rw [warmEffTau_sq_eq_half, mul_div_cancel₀ _ two_ne_zero, warmTau_sq]
    rwa [hrew]
  · rcases hst.1 hE_nil with ⟨s, hsE⟩
    have hE_ne : st.2.1.toFinset.Nonempty := by
      rcases List.exists_mem_of_ne_nil st.2.1 hE_nil with ⟨w, hw⟩
      exact ⟨w, List.mem_toFinset.mpr hw⟩
    have hbridge := list_toFinset_bridge horth
    have hsum_finset : ∑ w ∈ st.2.1.toFinset, ‖w‖ ^ 2 ≤ r ^ 2 / 16 := by
      rwa [← hbridge.2.2.2]
    have hanti := step5_sample_antiConc_eff hr0 hd hE_ne hθ hsE hsum_finset
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ (st.2.1.toFinset : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    change sphereAntiConcConst ≤ (uniformSubspaceSphereMeasure d V).real _ at hanti
    have hmeas_map : Measurable
        (fun z : EuclideanSpace ℝ (Fin d) ↦ sphereProj d 1 (V.starProjection z)) :=
      (measurable_sphereProj d 1).comp V.starProjection.continuous.measurable
    have hmeas_set : MeasurableSet
        {v : EuclideanSpace ℝ (Fin d) | (9 / 4 : ℝ) * warmTau r d ^ 2 ≤ ⟪v, θ_star⟫_ℝ ^ 2} :=
      measurableSet_le measurable_const
        (((Continuous.inner continuous_id continuous_const).measurable).pow_const 2)
    rw [uniformSubspaceSphereMeasure_def, map_measureReal_apply hmeas_map hmeas_set] at hanti
    refine hanti.trans (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, goodWarmSeedSet_def, hE_nil, ↓reduceIte]
      at hz ⊢
    have hle : (9 / 4 : ℝ) * warmEffTau r d ^ 2 ≤ (9 / 4 : ℝ) * warmTau r d ^ 2 := by
      rw [warmEffTau_sq_eq_half]; nlinarith [sq_nonneg (warmTau r d)]
    have hz' : (9 / 4 : ℝ) * warmTau r d ^ 2 ≤ ⟪warmSampleDir st.2.1 z, θ_star⟫_ℝ ^ 2 := by
      simpa only [warmSampleDir_def, horth.gramSchmidtProj_eq_starProjection z] using hz
    exact hle.trans hz'

private def updateSeedAt {d n : ℕ} (l : Fin n)
    (ω : PolicySeed d n × (Fin n → ℝ)) (z : EuclideanSpace ℝ (Fin d)) :
    PolicySeed d n × (Fin n → ℝ) :=
  ((Function.update ω.1.1 l z, ω.1.2), ω.2)

private lemma measurePreserving_updateSeedAt (d : ℕ) {n : ℕ} (l : Fin n) :
    MeasurePreserving
      (fun p : (PolicySeed d n × (Fin n → ℝ)) × EuclideanSpace ℝ (Fin d) ↦ updateSeedAt l p.1 p.2)
      ((envMeasure d n).prod (stdGaussianVecMeasure d)) (envMeasure d n) :=
  measurePreserving_prod_left_update
    (measurePreserving_prod_left_update (measurePreserving_update_pi (stdGaussianVecMeasure d) l))

private lemma warmEnvStateAt_updateSeedAt_of_le (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (l : Fin n)
    (ω : PolicySeed d n × (Fin n → ℝ)) (z : EuclideanSpace ℝ (Fin d)) :
    ∀ m ≤ l.val, warmEnvStateAt r θ_star (updateSeedAt l ω z) m = warmEnvStateAt r θ_star ω m
  | 0, _ => rfl
  | m + 1, hm => by
    have hml : m < n := Nat.lt_of_succ_le (hm.trans l.isLt.le)
    have hne : (⟨m, hml⟩ : Fin n) ≠ l := fun h ↦ by
      have : m = l.val := congrArg Fin.val h; omega
    rw [warmEnvStateAt_succ, warmEnvStateAt_succ,
      warmEnvStateAt_updateSeedAt_of_le r θ_star l ω z m (by omega)]
    have hseed : safeSeedAt (updateSeedAt l ω z).1.1 m = safeSeedAt ω.1.1 m := by
      rw [safeSeedAt_of_lt _ hml, safeSeedAt_of_lt _ hml]
      exact Function.update_of_ne hne z ω.1.1
    rw [hseed]
    rfl

private lemma warmEnvStateAt_updateSeedAt_succ (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (l : Fin n)
    (ω : PolicySeed d n × (Fin n → ℝ)) (z : EuclideanSpace ℝ (Fin d)) :
    warmEnvStateAt r θ_star (updateSeedAt l ω z) (l.val + 1) =
      let st := warmEnvStateAt r θ_star ω l.val
      warmObsStep r d n st z (warmEnvBlockAvg r θ_star ω.2 st z) := by
  rw [warmEnvStateAt_succ, warmEnvStateAt_updateSeedAt_of_le r θ_star l ω z l.val le_rfl]
  have hseed : safeSeedAt (updateSeedAt l ω z).1.1 l.val = z := by
    rw [safeSeedAt_of_lt _ l.isLt]
    exact Function.update_self l z ω.1.1
  rw [hseed]
  rfl

private def activeStageSet (r : ℝ) (d n : ℕ) (θ_star : EuclideanSpace ℝ (Fin d))
    (k l : ℕ) : Set (PolicySeed d n × (Fin n → ℝ)) :=
  {ω | ω ∉ badNoiseUpTo r n ∧ (warmEnvStateAt r θ_star ω l).2.2 = false ∧
    (warmEnvStateAt r θ_star ω l).2.1.length = k}

private def exitStageSet (r : ℝ) (d n : ℕ) (θ_star : EuclideanSpace ℝ (Fin d))
    (k l : ℕ) : Set (PolicySeed d n × (Fin n → ℝ)) :=
  activeStageSet r d n θ_star k l \ activeStageSet r d n θ_star k (l + 1)

private lemma measurableSet_activeStageSet (r : ℝ) (d n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (k l : ℕ) :
    MeasurableSet (activeStageSet r d n θ_star k l) := by
  have hst := isMeasurableWarmLoop_warmEnvStateAt r θ_star (n := n) l
  exact (measurableSet_badNoiseUpTo r n).compl.inter
    ((hst.2.2.1 (MeasurableSet.singleton false)).inter
      (hst.2.1 (MeasurableSet.singleton k)))

private lemma measurableSet_exitStageSet (r : ℝ) (d n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (k l : ℕ) :
    MeasurableSet (exitStageSet r d n θ_star k l) :=
  (measurableSet_activeStageSet r d n θ_star k l).diff
    (measurableSet_activeStageSet r d n θ_star k (l + 1))

private lemma pairwiseDisjoint_exitStageSet (r : ℝ) (d n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun l : Fin n ↦ exitStageSet r d n θ_star k l.val) := by
  have haux : ∀ {l₁ l₂ : ℕ}, l₁ < l₂ →
      Disjoint (exitStageSet r d n θ_star k l₁) (exitStageSet r d n θ_star k l₂) :=
    fun {l₁ l₂} hlt ↦ by
      rw [Set.disjoint_left]
      intro ω ⟨h1, hnot1⟩ ⟨h2, _⟩
      simp only [activeStageSet, Set.mem_ofPred_eq] at h1 hnot1 h2
      have hstep := warmEnvStateAt_succ_mono r θ_star ω l₁
      have hlen1 : k ≤ (warmEnvStateAt r θ_star ω (l₁ + 1)).2.1.length := by
        rw [← h1.2.2]; exact hstep.2.1
      have hmono := warmEnvStateAt_mono_ge r θ_star ω (show l₁ + 1 ≤ l₂ by omega)
      cases hhalt1 : (warmEnvStateAt r θ_star ω (l₁ + 1)).2.2
      · have hne : (warmEnvStateAt r θ_star ω (l₁ + 1)).2.1.length ≠ k := fun heq ↦
          hnot1 ⟨h1.1, hhalt1, heq⟩
        have := hmono.2.1; have := h2.2.2; omega
      · have := hmono.2.2 hhalt1; rw [this] at h2; exact Bool.false_ne_true h2.2.1.symm
  intro l₁ _ l₂ _ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux hlt
  · exact (haux hgt).symm

private lemma measureReal_exitStageSet_ge {d n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : 2 ≤ d) (hn : 2 ≤ n) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) (k : ℕ) (l : Fin n) :
    sphereAntiConcConst * (envMeasure d n).real (activeStageSet r d n θ_star k l.val) ≤
      (envMeasure d n).real (exitStageSet r d n θ_star k l.val) := by
  have hd0 : 0 < d := by omega
  let D := activeStageSet r d n θ_star k l.val
  let E := exitStageSet r d n θ_star k l.val
  have hD_meas : MeasurableSet D := measurableSet_activeStageSet r d n θ_star k l.val
  have hE_meas : MeasurableSet E := measurableSet_exitStageSet r d n θ_star k l.val
  have hmp := measurePreserving_updateSeedAt d l
  have hpre_eq : envMeasure d n E =
      ∫⁻ ω, stdGaussianVecMeasure d {z | updateSeedAt l ω z ∈ E} ∂(envMeasure d n) := by
    rw [← hmp.measure_preimage hE_meas.nullMeasurableSet,
      Measure.prod_apply (hmp.measurable hE_meas)]
    rfl
  have hslice_ge : ∀ ω : PolicySeed d n × (Fin n → ℝ),
      D.indicator (fun _ ↦ ENNReal.ofReal sphereAntiConcConst) ω ≤
        stdGaussianVecMeasure d {z | updateSeedAt l ω z ∈ E} := fun ω ↦ by
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω]
      have hω' : ω ∉ badNoiseUpTo r n ∧ (warmEnvStateAt r θ_star ω l.val).2.2 = false ∧
          (warmEnvStateAt r θ_star ω l.val).2.1.length = k := hω
      let st := warmEnvStateAt r θ_star ω l.val
      have horth : IsWarmOrthoList (warmEffTau r d) st.2.1 :=
        isWarmOrthoList_warmEnvStateAt r θ_star ω l.val
      have hgood_n : ω ∉ badNoiseUpTo r n := hω'.1
      have hgs : IsWarmGoodLoop r d n θ_star st :=
        isWarmGoodLoop_warmEnvStateAt_upTo hr0 hr1 hd hn le_rfl hθ hgood_n l.val
          (warmEnvStateAt_round_le r θ_star ω l.val)
      have hnot_pre : st.2.2 = false → st.1 < n ∧ st.2.1.length < d ∧
          warmListNormSqSum st.2.1 < r ^ 2 / 16 := fun hf ↦ by
        have h1 := warmEnvStateAt_not_halted (by omega) θ_star ω l.val hf
        exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
      have hnp := hnot_pre hω'.2.1
      have hsub : goodWarmSeedSet r θ_star st.2.1 ⊆ {z | updateSeedAt l ω z ∈ E} := fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, E, exitStageSet, activeStageSet, Set.mem_sdiff]
        have hbad_z : updateSeedAt l ω z ∉ badNoiseUpTo r n :=
          (mem_badNoiseUpTo_iff_of_agree_lt r n (ω₁ := ω) (ω₂ := updateSeedAt l ω z)
            (fun _ _ ↦ rfl)).not.mp hω'.1
        have hD_z : updateSeedAt l ω z ∉ badNoiseUpTo r n ∧
            (warmEnvStateAt r θ_star (updateSeedAt l ω z) l.val).2.2 = false ∧
            (warmEnvStateAt r θ_star (updateSeedAt l ω z) l.val).2.1.length = k := by
          rw [warmEnvStateAt_updateSeedAt_of_le r θ_star l ω z l.val le_rfl]
          exact ⟨hbad_z, hω'.2.1, hω'.2.2⟩
        refine ⟨hD_z, fun hnext ↦ ?_⟩
        rw [warmEnvStateAt_updateSeedAt_succ r θ_star l ω z] at hnext
        have hstep := (isWarmGoodLoop_step hr0 hr1 hd hn le_rfl hθ hgood_n horth hgs hnot_pre z
          (warmObsStep_round_le (warmEnvStateAt_round_le r θ_star ω l.val) _ _)).2
          hω'.2.1 hz
        dsimp only [st] at hstep hnext
        rcases hstep with h1 | h1
        · rw [h1] at hnext; exact Bool.false_ne_true hnext.2.1.symm
        · have := hω'.2.2; have := hnext.2.2; omega
      have hanti := goodWarmSeedSet_measureReal_ge hr0 hd0 hθ horth hgs hnp.2.2.le
      rw [measureReal_def] at hanti
      have hof := ENNReal.ofReal_le_ofReal hanti
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
      exact hof.trans (measure_mono hsub)
    · rw [Set.indicator_of_notMem hω]; exact bot_le
  have hlin := lintegral_mono (μ := envMeasure d n) hslice_ge
  rw [lintegral_indicator_const hD_meas, ← hpre_eq] at hlin
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal sphereAntiConcConst_pos.le] at hto
  exact hto

private lemma sum_measureReal_activeStageSet_le {d n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : 2 ≤ d) (hn : 2 ≤ n) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) (k : ℕ) :
    (∑ l : Fin n, (envMeasure d n).real (activeStageSet r d n θ_star k l.val)) ≤
      1 / sphereAntiConcConst := by
  have hc := sphereAntiConcConst_pos
  rw [le_div_iff₀ hc, mul_comm, Finset.mul_sum]
  calc (∑ l : Fin n, sphereAntiConcConst *
        (envMeasure d n).real (activeStageSet r d n θ_star k l.val))
    _ ≤ ∑ l : Fin n, (envMeasure d n).real (exitStageSet r d n θ_star k l.val) :=
      Finset.sum_le_sum fun l _ ↦ measureReal_exitStageSet_ge hr0 hr1 hd hn hθ k l
    _ = (envMeasure d n).real
          (⋃ l ∈ (Finset.univ : Finset (Fin n)), exitStageSet r d n θ_star k l.val) :=
      (measureReal_biUnion_finset (pairwiseDisjoint_exitStageSet r d n θ_star k)
        (fun l _ ↦ measurableSet_exitStageSet r d n θ_star k l.val)).symm
    _ ≤ 1 := measureReal_le_one

/-- Expected stopping-time upper bound (`` part 1):
$\mathbb{E}[T] \le C_{\mathrm{warm}} d^2 \log n \log d / r^4$. -/
theorem thm_warm_part1 {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) :
    (∫ ω : PolicySeed d n × (Fin n → ℝ),
        (warmStoppingTime r d n θ_star ω : ℝ) ∂(envMeasure d n)) ≤
      warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4 := by
  let μ := envMeasure d n
  let g : (PolicySeed d n × (Fin n → ℝ)) → ℝ := fun ω ↦
    (badNoiseUpTo r n).indicator (fun _ ↦ (n : ℝ)) ω +
      ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
        ∑ l : Fin n, (activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω
  have hpoint : ∀ ω : PolicySeed d n × (Fin n → ℝ),
      (warmStoppingTime r d n θ_star ω : ℝ) ≤ g ω := fun ω ↦ by
    dsimp only [g]
    by_cases hbad : ω ∈ badNoiseUpTo r n
    · rw [Set.indicator_of_mem hbad]
      have hle : (warmStoppingTime r d n θ_star ω : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (warmStoppingTime_le r d n θ_star ω)
      have hnonneg : 0 ≤ ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
          ∑ l : Fin n, (activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun l _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      linarith
    · rw [Set.indicator_of_notMem hbad, zero_add]
      have htele : ∀ m : ℕ, ((warmEnvStateAt r θ_star ω m).1 : ℝ) ≤
          ∑ l ∈ Finset.range m,
            (((warmEnvStateAt r θ_star ω (l + 1)).1 -
              (warmEnvStateAt r θ_star ω l).1 : ℕ) : ℝ) := fun m ↦ by
        induction m with
        | zero => rw [warmEnvStateAt_zero]; simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hmono := (warmEnvStateAt_succ_mono r θ_star ω m).1
          have hsub : ((warmEnvStateAt r θ_star ω (m + 1)).1 : ℝ) =
              ((warmEnvStateAt r θ_star ω m).1 : ℝ) +
              (((warmEnvStateAt r θ_star ω (m + 1)).1 -
                (warmEnvStateAt r θ_star ω m).1 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_sub_of_le hmono).symm
          linarith
      have hstep_le : ∀ l : Fin n,
          (((warmEnvStateAt r θ_star ω (l.val + 1)).1 -
            (warmEnvStateAt r θ_star ω l.val).1 : ℕ) : ℝ) ≤
          ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
            (activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω := fun l ↦ by
        have hmono := (warmEnvStateAt_succ_mono r θ_star ω l.val).2.2.2
        by_cases hact : (warmEnvStateAt r θ_star ω l.val).2.2 = false ∧
            (warmEnvStateAt r θ_star ω l.val).2.1.length < d
        · simp only [hact, and_self, ↓reduceIte] at hmono
          let k₀ : Fin d := ⟨(warmEnvStateAt r θ_star ω l.val).2.1.length, hact.2⟩
          have hmem : ω ∈ activeStageSet r d n θ_star k₀.val l.val := ⟨hbad, hact.1, rfl⟩
          calc (((warmEnvStateAt r θ_star ω (l.val + 1)).1 -
                (warmEnvStateAt r θ_star ω l.val).1 : ℕ) : ℝ)
            _ ≤ (warmStageBatchLen r d n k₀.val : ℝ) := Nat.cast_le.mpr hmono
            _ = (warmStageBatchLen r d n k₀.val : ℝ) *
                  (activeStageSet r d n θ_star k₀.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω := by
              rw [Set.indicator_of_mem hmem, mul_one]
            _ ≤ ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
                  (activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω :=
              Finset.single_le_sum
                (f := fun k : Fin d ↦ (warmStageBatchLen r d n k.val : ℝ) *
                  (activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω)
                (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
                  (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
                (Finset.mem_univ k₀)
        · simp only [hact, ↓reduceIte, Nat.le_zero] at hmono
          rw [hmono, Nat.cast_zero]
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      calc (warmStoppingTime r d n θ_star ω : ℝ)
        _ ≤ ∑ l ∈ Finset.range n,
              (((warmEnvStateAt r θ_star ω (l + 1)).1 -
                (warmEnvStateAt r θ_star ω l).1 : ℕ) : ℝ) := htele n
        _ = ∑ l : Fin n,
              (((warmEnvStateAt r θ_star ω (l.val + 1)).1 -
                (warmEnvStateAt r θ_star ω l.val).1 : ℕ) : ℝ) :=
          (Fin.sum_univ_eq_sum_range _ n).symm
        _ ≤ ∑ l : Fin n, ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
              (activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω :=
          Finset.sum_le_sum fun l _ ↦ hstep_le l
        _ = ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
              ∑ l : Fin n,
                (activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ)) ω := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  have hint_T : Integrable (fun ω ↦ (warmStoppingTime r d n θ_star ω : ℝ)) μ := by
    refine Integrable.of_bound
      ((measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp
        (measurable_warmStoppingTime r d n θ_star)).aestronglyMeasurable
      (n : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (warmStoppingTime_le r d n θ_star ω)
  have hint_ind : ∀ {S : Set (PolicySeed d n × (Fin n → ℝ))}, MeasurableSet S → ∀ c : ℝ,
      Integrable (S.indicator (fun _ ↦ c)) μ ∧
      (∫ ω, S.indicator (fun _ ↦ c) ω ∂μ) = μ.real S * c := fun {S} hS c ↦
    ⟨(integrable_const c).indicator hS, by rw [integral_indicator_const _ hS, smul_eq_mul]⟩
  have hint_act : ∀ k : Fin d, ∀ l : Fin n,
      Integrable ((activeStageSet r d n θ_star k.val l.val).indicator (fun _ ↦ (1 : ℝ))) μ :=
    fun k l ↦ (hint_ind (measurableSet_activeStageSet r d n θ_star k.val l.val) 1).1
  have hint_g : Integrable g μ :=
    (hint_ind (measurableSet_badNoiseUpTo r n) (n : ℝ)).1.add
      (integrable_finsetSum _ fun k _ ↦
        (integrable_finsetSum _ fun l _ ↦ hint_act k l).const_mul _)
  have hmono_int := integral_mono hint_T hint_g hpoint
  have hg_eval : (∫ ω, g ω ∂μ) =
      μ.real (badNoiseUpTo r n) * (n : ℝ) +
        ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
          ∑ l : Fin n, μ.real (activeStageSet r d n θ_star k.val l.val) := by
    dsimp only [g]
    rw [integral_add (hint_ind (measurableSet_badNoiseUpTo r n) (n : ℝ)).1
      (integrable_finsetSum _ fun k _ ↦
        (integrable_finsetSum _ fun l _ ↦ hint_act k l).const_mul _),
      (hint_ind (measurableSet_badNoiseUpTo r n) (n : ℝ)).2,
      integral_finsetSum _ fun k _ ↦
        (integrable_finsetSum _ fun l _ ↦ hint_act k l).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint_act k l]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(hint_ind (measurableSet_activeStageSet r d n θ_star k.val l.val) 1).2, mul_one]
  have hbad_le : μ.real (badNoiseUpTo r n) * (n : ℝ) ≤ 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsub_bad : μ.real (badNoiseUpTo r n) ≤ 1 / (n : ℝ) :=
      (measureReal_mono (badNoiseUpTo_subset_badNoiseSeqUnion r n)
        (measure_ne_top _ _)).trans (measureReal_badNoiseSeqUnion_le hr0 hd hn)
    calc μ.real (badNoiseUpTo r n) * (n : ℝ)
      _ ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hsub_bad hn_pos.le
      _ = 1 := one_div_mul_cancel hn_pos.ne'
  have hact_sum_le :
      (∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) *
        ∑ l : Fin n, μ.real (activeStageSet r d n θ_star k.val l.val)) ≤
      (1 / sphereAntiConcConst) * ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (1 / sphereAntiConcConst)]
    exact mul_le_mul_of_nonneg_left
      (sum_measureReal_activeStageSet_le hr0 hr1 hd hn hθ k.val) (Nat.cast_nonneg _)
  calc (∫ ω, (warmStoppingTime r d n θ_star ω : ℝ) ∂μ)
    _ ≤ ∫ ω, g ω ∂μ := hmono_int
    _ ≤ 1 + (1 / sphereAntiConcConst) * ∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) := by
      rw [hg_eval]; linarith
    _ ≤ warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4 :=
      sum_warmStageBatchLen_le hd hn hr0 hr1

/-- Combined warm-start guarantee (``): expected stopping-time bound and
high-probability alignment $\langle \widehat{A}_w, \theta_\star \rangle^2 \ge r^2 / 64$. -/
theorem thm_warm {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) :
    (∫ ω : PolicySeed d n × (Fin n → ℝ),
        (warmStoppingTime r d n θ_star ω : ℝ) ∂(envMeasure d n)) ≤
      warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4 ∧
    1 - 1 / (n : ℝ) ≤
      (envMeasure d n).real
        {ω : PolicySeed d n × (Fin n → ℝ) |
          warmStoppingTime r d n θ_star ω = n ∨
            r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2} :=
  ⟨thm_warm_part1 hd hn hr0 hr1 hθ, thm_warm_part2 hd hn hr0 hr1 hθ⟩

/-- Expected warm-start regret contribution bound $r^2 \, \mathbb{E}[T] \le C_{\mathrm{warm}} d^2
\log n \log d / r^2$ (`rank-1.tex` lines 618–620). -/
theorem warm_expected_regret_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ euclideanSphere d r) :
    r ^ 2 * (∫ ω : PolicySeed d n × (Fin n → ℝ),
        (warmStoppingTime r d n θ_star ω : ℝ) ∂(envMeasure d n)) ≤
      warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (thm_warm_part1 hd hn hr0 hr1 hθ) (sq_nonneg r)
  refine h1.trans_eq ?_
  have hr_ne : r ≠ 0 := hr0.ne'
  field_simp [hr_ne]

/-- Any policy satisfies the Stage-1 expected regret bound
$\mathbb{E}[\sum_{t < T} (\|\theta_\star\|^2 - \langle A_t, \theta_\star \rangle^2)] \le
C_{\mathrm{warm}} d^2 \log n \log d / r^2$. -/
theorem stage1_warm_regret_le {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) (π : Policy d n) :
    ∫ ω : PolicySeed d n × (Fin n → ℝ),
        (∑ t : Fin n, if t.val < warmStoppingTime r d n θ_star ω then
          ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0)
        ∂(envMeasure d n) ≤
      warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 2 := by
  have hnorm : ‖θ_star‖ = r := mem_euclideanSphere_iff.mp hθ
  have hint_lhs : Integrable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦
      ∑ t : Fin n, if t.val < warmStoppingTime r d n θ_star ω then
        ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0) (envMeasure d n) := by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    have hm1 : Measurable (fun ω ↦ if t.val < warmStoppingTime r d n θ_star ω then
        ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_warmStoppingTime r d n θ_star))
        (measurable_const.sub (((Continuous.inner continuous_id continuous_const).measurable.comp
          (measurable_playedAction π θ_star t)).pow_const 2)) measurable_const
    refine Integrable.of_bound hm1.aestronglyMeasurable (r ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hnonneg : 0 ≤ ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 :=
      sub_nonneg.mpr (inner_playedAction_sq_le π θ_star t ω)
    have hle : ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 ≤ r ^ 2 := by
      rw [hnorm]; linarith [sq_nonneg ⟪playedAction π θ_star t ω, θ_star⟫_ℝ]
    split_ifs
    · rw [Real.norm_of_nonneg hnonneg]; exact hle
    · rw [norm_zero]; exact sq_nonneg r
  have hint_rhs : Integrable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦
      r ^ 2 * (warmStoppingTime r d n θ_star ω : ℝ)) (envMeasure d n) := by
    refine Integrable.of_bound
      ((measurable_const.mul ((measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp
        (measurable_warmStoppingTime r d n θ_star))).aestronglyMeasurable)
      (r ^ 2 * (n : ℝ)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (warmStoppingTime_le r d n θ_star ω))
      (sq_nonneg r)
  have hpt : ∀ ω : PolicySeed d n × (Fin n → ℝ),
      (∑ t : Fin n, if t.val < warmStoppingTime r d n θ_star ω then
        ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0) ≤
      r ^ 2 * (warmStoppingTime r d n θ_star ω : ℝ) := fun ω ↦ by
    have h1 : ∀ t : Fin n,
        (if t.val < warmStoppingTime r d n θ_star ω then
          ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0) ≤
        if t.val < warmStoppingTime r d n θ_star ω then r ^ 2 else 0 := fun t ↦ by
      split_ifs
      · rw [hnorm]; linarith [sq_nonneg ⟪playedAction π θ_star t ω, θ_star⟫_ℝ]
      · exact le_rfl
    calc (∑ t : Fin n, if t.val < warmStoppingTime r d n θ_star ω then
          ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0)
      _ ≤ ∑ t : Fin n, (if t.val < warmStoppingTime r d n θ_star ω then r ^ 2 else 0) :=
        Finset.sum_le_sum fun t _ ↦ h1 t
      _ = ∑ k ∈ Finset.range n,
          (if k < warmStoppingTime r d n θ_star ω then r ^ 2 else 0) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ if k < warmStoppingTime r d n θ_star ω then r ^ 2 else 0)
          n
      _ = ((Finset.range n).filter (fun k ↦ k < warmStoppingTime r d n θ_star ω)).card * r ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (warmStoppingTime r d n θ_star ω : ℝ) * r ^ 2 := by
        have hfilt : (Finset.range n).filter (fun k ↦ k < warmStoppingTime r d n θ_star ω) =
            Finset.range (warmStoppingTime r d n θ_star ω) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          have hle := warmStoppingTime_le r d n θ_star ω
          omega
        rw [hfilt, Finset.card_range]
      _ = r ^ 2 * (warmStoppingTime r d n θ_star ω : ℝ) := by ring
  calc ∫ ω : PolicySeed d n × (Fin n → ℝ),
        (∑ t : Fin n, if t.val < warmStoppingTime r d n θ_star ω then
          ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0)
        ∂(envMeasure d n)
    _ ≤ ∫ ω, r ^ 2 * (warmStoppingTime r d n θ_star ω : ℝ) ∂(envMeasure d n) :=
      integral_mono hint_lhs hint_rhs hpt
    _ = r ^ 2 * ∫ ω, (warmStoppingTime r d n θ_star ω : ℝ) ∂(envMeasure d n) :=
      integral_const_mul _ _
    _ ≤ warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 2 :=
      warm_expected_regret_bound hd hn hr0 hr1 hθ

end Papers.arxiv_2106_01660
