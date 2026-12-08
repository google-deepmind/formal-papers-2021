module

public import Papers.arxiv_2112_12806.PicardContraction

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence, Uniqueness, and Past-Horizon Locality of the Discrete Model

Global well-posedness and a priori velocity bounds for the discrete Cucker–Smale system with
state-dependent propagation delay.

## Main declarations

* `velRadius_le_of_isDiscreteSolOn`, `inVelSpace_of_isDiscreteSolOn`,
  `velRadius_le_of_isDiscreteGlobalSol`: a priori maximum-speed bound `R_v(t) ≤ s`.
* `eqOn_of_isDiscreteSolOn_inVelSpace`, `eqOn_of_isDiscreteSolOn`: global uniqueness on `(-∞, T]`.
* `exists_discreteSolOn`, `existsUnique_globalDiscreteSol`, `globalDiscretePos`,
  `globalDiscreteVel`: global existence and uniqueness on `[0, ∞)`.
* `discreteSol_cutoffHorizon_bound`, `discreteSol_eq_of_ic_eqOn_cutoffHorizon`: finite past-horizon
  dependence on `[-S(T), 0]` (`\eqref{ST}`).

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2: `\eqref{ST}` (`discreteSol_cutoffHorizon_bound`,
  `discreteSol_eq_of_ic_eqOn_cutoffHorizon`), `\label{thm:ex}` (`existsUnique_globalDiscreteSol`).
* Section 3: `\label{lem:Rvbound}` (`velRadius_le_of_isDiscreteSolOn`) and the
  inductive continuation proof of `\label{thm:ex}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2112_12806

section APrioriBound

/-- A priori maximum-velocity bound: any discrete solution on `(-∞, T]`
starting from `v₀ ∈ V_s^0` satisfies `‖v i t‖ ≤ s` for all `i` and all `t ≤ T`. -/
theorem norm_vel_le_of_isDiscreteSolOn {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hv₀ : InVelSpace s 0 v₀)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) :
    ∀ i : Fin N, ∀ t ≤ T, ‖v i t‖ ≤ s := by
  intro i₀ t₀ ht₀
  by_cases ht₀_np : t₀ ≤ 0
  · rw [hsol.vel_eq_ic i₀ ht₀_np]; exact hv₀.norm_le i₀ ht₀_np
  have ht₀_pos : 0 < t₀ := not_le.mp ht₀_np
  have hN_pos : 0 < N := Fin.pos i₀
  have hbar : ∀ {ε : ℝ}, 0 < ε → ∀ u ∈ Icc 0 T, velRadius v u < s + ε * (1 + u) := by
    intro ε hε
    by_contra hnot
    push Not at hnot
    obtain ⟨u_bad, hu_bad_mem, hu_bad_ge⟩ := hnot
    let B : ℝ → ℝ := fun u ↦ s + ε * (1 + u)
    let K : Set ℝ := {u ∈ Icc 0 T | B u ≤ velRadius v u}
    have hR_cont : ContinuousOn (velRadius v) (Icc 0 T) :=
      velRadius_continuousOn fun k ↦ (hsol.continuousOn_vel k).mono Icc_subset_Iic_self
    have hB_cont : ContinuousOn B (Icc 0 T) :=
      continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
    have hK_closed : IsClosed K := by
      have heq : K = {u ∈ Icc 0 T | 0 ≤ velRadius v u - B u} := by
        ext u; simp only [K, mem_ofPred_eq, sub_nonneg]
      rw [heq]
      exact (hR_cont.sub hB_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hK_ne : K.Nonempty := ⟨u_bad, hu_bad_mem, hu_bad_ge⟩
    have hK_bdd : BddBelow K := ⟨0, fun _ h ↦ h.1.1⟩
    set u_star := sInf K
    have hu_mem : u_star ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
    have hR0 : velRadius v 0 ≤ s := (velRadius_le_iff v hs0).mpr fun k ↦ by
      rw [hsol.vel_eq_ic k le_rfl]; exact hv₀.norm_le k le_rfl
    have hu_pos : 0 < u_star := lt_of_le_of_ne hu_mem.1.1 fun h0 ↦ by
      have hge := hu_mem.2; rw [← h0] at hge; dsimp only [B] at hge; linarith
    have hlt_before : ∀ u ∈ Ico 0 u_star, velRadius v u < B u := fun u hu ↦ by
      by_contra hge
      exact hu.2.not_ge (csInf_le hK_bdd ⟨⟨hu.1, hu.2.le.trans hu_mem.1.2⟩, not_lt.mp hge⟩)
    have hR_eq : velRadius v u_star = B u_star := by
      refine le_antisymm ?_ hu_mem.2
      by_contra hgt
      have hdiff_pos : 0 < velRadius v u_star - B u_star := sub_pos.mpr (not_le.mp hgt)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (((hR_cont.sub hB_cont) u_star hu_mem.1).eventually (lt_mem_nhds hdiff_pos))
      let u₁ := max (u_star / 2) (u_star - δ / 2)
      have hu₁_lt : u₁ < u_star := max_lt (by linarith) (by linarith)
      have hu₁_Ico : u₁ ∈ Ico 0 u_star := ⟨(by positivity : 0 < u_star / 2).le.trans
        (le_max_left _ _), hu₁_lt⟩
      have hu₁_dist : dist u₁ u_star < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₁_lt)]
        linarith [le_max_right (u_star / 2) (u_star - δ / 2)]
      have hpos₁ : 0 < velRadius v u₁ - B u₁ :=
        hball ⟨hu₁_dist, ⟨hu₁_Ico.1, hu₁_lt.le.trans hu_mem.1.2⟩⟩
      linarith [hlt_before u₁ hu₁_Ico]
    have hB_pos : 0 < B u_star := by dsimp only [B]; positivity
    have hall_le : ∀ (j : Fin N) {r : ℝ}, r ≤ u_star → ‖v j r‖ ≤ B u_star := fun j {r} hr ↦ by
      by_cases hr0 : r ≤ 0
      · rw [hsol.vel_eq_ic j hr0]
        exact (hv₀.norm_le j hr0).trans (by dsimp only [B]; nlinarith)
      · rcases eq_or_lt_of_le hr with rfl | hlt
        · exact (norm_le_velRadius v u_star j).trans_eq hR_eq
        · exact (norm_le_velRadius v r j).trans ((hlt_before r ⟨(not_le.mp hr0).le, hlt⟩).le.trans
            (by dsimp only [B]; nlinarith))
    obtain ⟨i, hi_eq⟩ := exists_eq_velRadius hN_pos v u_star
    have hvi_eq : ‖v i u_star‖ = B u_star := hi_eq.symm.trans hR_eq
    obtain ⟨τ, hτ, hv_deriv⟩ := hsol.exists_delay
    let w : EuclideanSpace ℝ (Fin d) := (1 / ((N : ℝ) - 1)) • ∑ j : Fin N,
      ψ ‖x j (u_star - τ i j u_star) - x i u_star‖ • (v j (u_star - τ i j u_star) - v i u_star)
    have hinner_np : inner ℝ (v i u_star) w ≤ 0 := by
      rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
      · omega
      · dsimp only [w]
        have hsum : (∑ j : Fin 1,
            ψ ‖x j (u_star - τ i j u_star) - x i u_star‖ •
              (v j (u_star - τ i j u_star) - v i u_star)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hji : j = i := Subsingleton.elim j i
          subst hji
          have hτ0 : τ j j u_star = 0 :=
            ((hτ j j u_star hu_mem.1).2.2 0 le_rfl (stateDelayEq_self_zero c (x j) u_star)).symm
          simp [hτ0]
        rw [hsum, smul_zero, inner_zero_right]
      · have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
        have hN1 : 0 < (N : ℝ) - 1 := by linarith
        dsimp only [w]
        rw [real_inner_smul_right]
        refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hN1.le) ?_
        rw [inner_sum]
        refine Finset.sum_nonpos fun j _ ↦ ?_
        rw [real_inner_smul_right]
        refine mul_nonpos_of_nonneg_of_nonpos (hψ.nonneg (norm_nonneg _)) ?_
        have hret_le : u_star - τ i j u_star ≤ u_star := by
          linarith [(hτ i j u_star hu_mem.1).1]
        have hj_le : ‖v j (u_star - τ i j u_star)‖ ≤ ‖v i u_star‖ :=
          (hall_le j hret_le).trans_eq hvi_eq.symm
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have hcs := real_inner_le_norm (v i u_star) (v j (u_star - τ i j u_star))
        nlinarith [norm_nonneg (v i u_star)]
    have hder := hasDerivWithinAt_iff_tendsto.mp (hv_deriv i u_star hu_mem.1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hder.eventually (gt_mem_nhds (half_pos hε)))
    let η := min (u_star / 2) (min (δ / 2) (B u_star / (2 * (ε + 1))))
    have hη_pos : 0 < η :=
      lt_min (half_pos hu_pos) (lt_min (half_pos hδ) (div_pos hB_pos (by positivity)))
    let u := u_star - η
    have hu_lt : u < u_star := by dsimp only [u]; linarith
    have hu_Ico : u ∈ Ico 0 u_star := ⟨by
      dsimp only [u]; linarith [min_le_left (u_star / 2) (min (δ / 2) (B u_star / (2 * (ε + 1))))],
      hu_lt⟩
    have hu_dist : dist u u_star < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
      have hle : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [u]; linarith
    have hquot : ‖u - u_star‖⁻¹ * ‖v i u - v i u_star - (u - u_star) • w‖ < ε / 2 :=
      hball ⟨hu_dist, ⟨hu_Ico.1, hu_lt.le.trans hu_mem.1.2⟩⟩
    have hsub_eq : u - u_star = -η := by dsimp only [u]; ring
    have hnorm_sub : ‖u - u_star‖ = η := by
      rw [Real.norm_eq_abs, hsub_eq, abs_neg, abs_of_pos hη_pos]
    rw [hnorm_sub] at hquot
    have hrem : ‖v i u - v i u_star - (u - u_star) • w‖ < (ε / 2) * η := by
      have hm := mul_lt_mul_of_pos_left hquot hη_pos
      rwa [mul_inv_cancel_left₀ hη_pos.ne', mul_comm] at hm
    have hBu_pos : 0 < B u := by dsimp only [B]; linarith [hu_Ico.1, mul_nonneg hε.le hu_Ico.1]
    have hvu_lt : ‖v i u‖ < B u := (norm_le_velRadius v u i).trans_lt (hlt_before u hu_Ico)
    have hsq_lt : ‖v i u‖ ^ 2 < (B u) ^ 2 :=
      pow_lt_pow_left₀ hvu_lt (norm_nonneg _) (by norm_num)
    have hsq_id : ‖v i u‖ ^ 2 =
        ‖v i u_star‖ ^ 2 + 2 * inner ℝ (v i u_star) (v i u - v i u_star) +
          ‖v i u - v i u_star‖ ^ 2 := by
      have h := norm_add_sq_real (v i u_star) (v i u - v i u_star)
      rwa [add_sub_cancel] at h
    have hBu_eq : B u = B u_star - ε * η := by dsimp only [B, u]; ring
    let r_vec := v i u - v i u_star - (u - u_star) • w
    have hdecomp : inner ℝ (v i u_star) (v i u - v i u_star) =
        inner ℝ (v i u_star) r_vec - η * inner ℝ (v i u_star) w := by
      have hv_eq : v i u - v i u_star = r_vec + (-η) • w := by
        dsimp only [r_vec]; rw [← hsub_eq]; abel
      rw [hv_eq, inner_add_right, real_inner_smul_right]; ring
    have hcs_r : -(B u_star * ((ε / 2) * η)) ≤ inner ℝ (v i u_star) r_vec := by
      have h1 : |inner ℝ (v i u_star) r_vec| ≤ B u_star * ((ε / 2) * η) :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [hvi_eq]; exact mul_le_mul_of_nonneg_left hrem.le hB_pos.le)
      linarith [(abs_le.mp h1).1]
    have hη_bd : ε * η ≤ B u_star / 2 := by
      have hle : η ≤ B u_star / (2 * (ε + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ε + 1)
      have hcan : (ε + 1) * (B u_star / (2 * (ε + 1))) = B u_star / 2 := by
        field_simp [(by positivity : (0 : ℝ) < ε + 1).ne']
      rw [hcan] at hm
      nlinarith
    have hsq_nonneg : 0 ≤ ‖v i u - v i u_star‖ ^ 2 := sq_nonneg _
    have hw_nonneg : 0 ≤ -η * inner ℝ (v i u_star) w :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hinner_np
    rw [hsq_id, hvi_eq, hBu_eq, hdecomp] at hsq_lt
    nlinarith [mul_pos hε hη_pos, mul_pos hB_pos (mul_pos hε hη_pos)]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h1t : 0 < 1 + t₀ := by linarith
  have h := hbar (div_pos hδ h1t) t₀ ⟨ht₀_pos.le, ht₀⟩
  have hcan : δ / (1 + t₀) * (1 + t₀) = δ := div_mul_cancel₀ δ h1t.ne'
  exact ((norm_le_velRadius v t₀ i₀).trans h.le).trans_eq (by rw [hcan])

/-- Every discrete solution on `(-∞, T]` starting from `v₀ ∈ V_s^0` remains in `V_s^T`. -/
theorem inVelSpace_of_isDiscreteSolOn {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hv₀ : InVelSpace s 0 v₀)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) :
    InVelSpace s T v :=
  ⟨hsol.continuousOn_vel, norm_vel_le_of_isDiscreteSolOn hψ hs0 hv₀ hsol⟩

/-- Velocity-radius formulation `velRadius v t ≤ s` for local discrete solutions. -/
theorem velRadius_le_of_isDiscreteSolOn {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hv₀ : InVelSpace s 0 v₀)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) {t : ℝ} (ht : t ≤ T) :
    velRadius v t ≤ s :=
  (inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol).velRadius_le hs0 ht

/-- Velocity-radius bound `velRadius v t ≤ s` for all `t : ℝ` along global discrete solutions. -/
theorem velRadius_le_of_isDiscreteGlobalSol {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hv₀ : InVelSpace s 0 v₀)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (t : ℝ) :
    velRadius v t ≤ s := by
  let T := max t 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  exact velRadius_le_of_isDiscreteSolOn hψ hs0 hv₀ (hsol.solOn hT_pos) (le_max_left t 1)

/-- Global velocity-space membership `InVelSpace s T v` for global discrete solutions. -/
theorem inVelSpace_of_isDiscreteGlobalSol {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hv₀ : InVelSpace s 0 v₀)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) (T : ℝ) :
    InVelSpace s T v :=
  (inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀
    (hsol.solOn (lt_of_lt_of_le zero_lt_one (le_max_right T 1)))).mono_time (le_max_left T 1)

end APrioriBound

section TimeShiftAndGluing

private lemma hasDerivWithinAt_comp_add_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t₀ δ u : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : HasDerivWithinAt f f' (Icc 0 (t₀ + δ)) (t₀ + u)) :
    HasDerivWithinAt (fun y ↦ f (t₀ + y)) f' (Icc 0 δ) u := by
  rw [hasDerivWithinAt_iff_tendsto] at hf ⊢
  have hcont : Tendsto (fun y ↦ t₀ + y) (𝓝[Icc 0 δ] u) (𝓝[Icc 0 (t₀ + δ)] (t₀ + u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  refine (hf.comp hcont).congr fun y ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (t₀ + y) - (t₀ + u) = y - u by ring]

private lemma hasDerivWithinAt_comp_sub_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {T δ t : ℝ}
    (hf : HasDerivWithinAt f f' (Icc 0 δ) (t - T)) :
    HasDerivWithinAt (fun y ↦ f (y - T)) f' (Icc T (T + δ)) t := by
  rw [hasDerivWithinAt_iff_tendsto] at hf ⊢
  have hcont : Tendsto (fun y ↦ y - T) (𝓝[Icc T (T + δ)] t) (𝓝[Icc 0 δ] (t - T)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  refine (hf.comp hcont).congr fun y ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show (y - T) - (t - T) = y - t by ring]

private lemma hasDerivWithinAt_union_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b c₀ u : ℝ} (hab : a ≤ b) (hbc : b ≤ c₀)
    (h₁ : u ∈ Icc a b → HasDerivWithinAt f f' (Icc a b) u)
    (h₂ : u ∈ Icc b c₀ → HasDerivWithinAt f f' (Icc b c₀) u)
    (hu : u ∈ Icc a c₀) :
    HasDerivWithinAt f f' (Icc a c₀) u := by
  have hunion : Icc a c₀ = Icc a b ∪ Icc b c₀ :=
    Subset.antisymm (fun t ht ↦ (le_total t b).elim (fun h ↦ Or.inl ⟨ht.1, h⟩)
      (fun h ↦ Or.inr ⟨h, ht.2⟩))
      (union_subset (Icc_subset_Icc_right hbc) (Icc_subset_Icc_left hab))
  rcases lt_trichotomy u b with hlt | rfl | hgt
  · have hmem : Icc a b ∈ 𝓝[Icc a c₀] u :=
      Filter.mem_of_superset
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)) self_mem_nhdsWithin)
        fun y hy ↦ ⟨hy.2.1, (mem_Iio.mp hy.1).le⟩
    exact (h₁ ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
  · rw [hunion, hasDerivWithinAt_iff_tendsto, nhdsWithin_union, tendsto_sup]
    exact ⟨hasDerivWithinAt_iff_tendsto.mp (h₁ ⟨hab, le_rfl⟩),
      hasDerivWithinAt_iff_tendsto.mp (h₂ ⟨le_rfl, hbc⟩)⟩
  · have hmem : Icc b c₀ ∈ 𝓝[Icc a c₀] u :=
      Filter.mem_of_superset
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)) self_mem_nhdsWithin)
        fun y hy ↦ ⟨(mem_Ioi.mp hy.1).le, hy.2.2⟩
    exact (h₂ ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hmem

private lemma sol_pos_sub_eq_integral {N d : ℕ} {ψ : ℝ → ℝ} {c T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hic : IsCompatibleIC x₀ v₀) (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v)
    (i : Fin N) {a b : ℝ} (ha : a ≤ T) (hb : b ≤ T) :
    x i b - x i a = ∫ r in a..b, v i r := by
  have hfrom0 : ∀ {u : ℝ}, u ≤ T → x i u - x i 0 = ∫ r in (0 : ℝ)..u, v i r := fun {u} hu ↦ by
    by_cases hu0 : u ≤ 0
    · rw [hsol.pos_eq_ic i hu0, hsol.pos_eq_ic i le_rfl, hic.pos_eq i hu0, add_sub_cancel_left]
      exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_ge hu0] at hr; exact (hsol.vel_eq_ic i hr.2).symm
    · have hu_mem : u ∈ Icc 0 T := ⟨(not_le.mp hu0).le, hu⟩
      have hint_v : IntervalIntegrable (v i) volume 0 u :=
        ((hsol.continuousOn_vel i).mono (by
          rw [uIcc_of_le hu_mem.1]
          exact Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu))).intervalIntegrable
      exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu_mem.1
        ((hsol.continuousOn_pos i).mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu)))
        (fun r hr ↦ ((hsol.hasDerivWithinAt_pos i ⟨hr.1.le, hr.2.le.trans hu⟩).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hu))).hasDerivWithinAt) hint_v).symm
  have hint : ∀ {u : ℝ}, u ≤ T → IntervalIntegrable (v i) volume 0 u := fun {u} hu ↦
    ((hsol.continuousOn_vel i).mono (by
      rcases le_total 0 u with h | h
      · rw [uIcc_of_le h]; exact Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu)
      · rw [uIcc_of_ge h]; exact Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hT)
      )).intervalIntegrable
  rw [show x i b - x i a = (x i b - x i 0) - (x i a - x i 0) by abel,
    hfrom0 hb, hfrom0 ha]
  exact intervalIntegral.integral_interval_sub_left (hint hb) (hint ha)

private lemma shift_ic_compatible {N d : ℕ} {ψ : ℝ → ℝ} {c T t₀ : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    (hic : IsCompatibleIC x₀ v₀) (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) :
    IsCompatibleIC (fun i u ↦ x i (t₀ + u)) (fun i u ↦ v i (t₀ + u)) := by
  refine ⟨fun i ↦ (hsol.continuousOn_vel i).comp
      (continuous_const.add continuous_id).continuousOn
      (fun u hu ↦ by change t₀ + u ≤ T; linarith [mem_Iic.mp hu]),
    fun i u hu ↦ ?_⟩
  dsimp only
  have hsub := sol_pos_sub_eq_integral (ht₀.trans hT) hic hsol i hT
    (by linarith : t₀ + u ≤ T)
  have hcomp := intervalIntegral.integral_comp_add_left (a := 0) (b := u) (fun r ↦ v i r) t₀
  rw [add_zero] at hcomp ⊢
  rw [hcomp, ← hsub]
  abel

private lemma shift_isDiscreteSolOn {N d : ℕ} {ψ : ℝ → ℝ} {c t₀ δ : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (ht₀ : 0 ≤ t₀) (_hδ : 0 ≤ δ)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ (t₀ + δ) x v) :
    IsDiscreteSolOn ψ c (fun i u ↦ x i (t₀ + u)) (fun i u ↦ v i (t₀ + u)) δ
      (fun i u ↦ x i (t₀ + u)) (fun i u ↦ v i (t₀ + u)) := by
  refine ⟨fun _ _ _ ↦ ⟨rfl, rfl⟩,
    fun i ↦ (hsol.continuousOn_pos i).comp (continuous_const.add continuous_id).continuousOn
      (fun u hu ↦ by change t₀ + u ≤ t₀ + δ; linarith [mem_Iic.mp hu]),
    fun i ↦ (hsol.continuousOn_vel i).comp (continuous_const.add continuous_id).continuousOn
      (fun u hu ↦ by change t₀ + u ≤ t₀ + δ; linarith [mem_Iic.mp hu]),
    fun i u hu ↦ hasDerivWithinAt_comp_add_Icc ht₀
      (hsol.hasDerivWithinAt_pos i ⟨by linarith [hu.1], by linarith [hu.2]⟩), ?_⟩
  obtain ⟨τ, hτ, hv_deriv⟩ := hsol.exists_delay
  refine ⟨fun i j u ↦ τ i j (t₀ + u), fun i j u hu ↦ ?_, fun i u hu ↦ ?_⟩
  · have ht_mem : t₀ + u ∈ Icc 0 (t₀ + δ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hspec := hτ i j (t₀ + u) ht_mem
    have hst_iff : ∀ τ' : ℝ,
        stateDelayEq c (fun r ↦ x j (t₀ + r)) (x i (t₀ + u)) u τ' ↔
          stateDelayEq c (x j) (x i (t₀ + u)) (t₀ + u) τ' := fun τ' ↦ by
      rw [stateDelayEq_iff, stateDelayEq_iff, show t₀ + (u - τ') = t₀ + u - τ' by ring]
    exact ⟨hspec.1, (hst_iff _).mpr hspec.2.1,
      fun τ' hτ' hst ↦ hspec.2.2 τ' hτ' ((hst_iff τ').mp hst)⟩
  · have hd' := hasDerivWithinAt_comp_add_Icc ht₀
      (hv_deriv i (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    simpa only [show ∀ j, t₀ + u - τ i j (t₀ + u) = t₀ + (u - τ i j (t₀ + u)) from
      fun _ ↦ by ring] using hd'

private lemma isDiscreteSolOn_congr_Iic {N d : ℕ} {ψ : ℝ → ℝ} {c T : ℝ}
    {x₀ v₀ x₁ v₁ x₂ v₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x₁ v₁)
    (hx : ∀ i : Fin N, EqOn (x₁ i) (x₂ i) (Iic T))
    (hv : ∀ i : Fin N, EqOn (v₁ i) (v₂ i) (Iic T)) :
    IsDiscreteSolOn ψ c x₀ v₀ T x₂ v₂ := by
  refine ⟨fun i t ht ↦ ⟨(hx i (ht.trans hT)).symm.trans (hsol.pos_eq_ic i ht),
      (hv i (ht.trans hT)).symm.trans (hsol.vel_eq_ic i ht)⟩,
    fun i ↦ (hsol.continuousOn_pos i).congr fun t ht ↦ (hx i ht).symm,
    fun i ↦ (hsol.continuousOn_vel i).congr fun t ht ↦ (hv i ht).symm,
    fun i t ht ↦ ?_, ?_⟩
  · rw [← hv i ht.2]
    exact (hsol.hasDerivWithinAt_pos i ht).congr
      (fun u hu ↦ (hx i hu.2).symm) (hx i ht.2).symm
  · obtain ⟨τ, hτ, hv_deriv⟩ := hsol.exists_delay
    refine ⟨τ, fun i j t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · have hspec := hτ i j t ht
      have hst_iff : ∀ {τ' : ℝ}, 0 ≤ τ' →
          (stateDelayEq c (x₂ j) (x₂ i t) t τ' ↔ stateDelayEq c (x₁ j) (x₁ i t) t τ') :=
        fun {τ'} hτ' ↦ by
          have hret : t - τ' ≤ T := by linarith [ht.2]
          rw [stateDelayEq_iff, stateDelayEq_iff, hx i ht.2, hx j hret]
      exact ⟨hspec.1, (hst_iff hspec.1).mpr hspec.2.1,
        fun τ' hτ' hst ↦ hspec.2.2 τ' hτ' ((hst_iff hτ').mp hst)⟩
    · have hd := (hv_deriv i t ht).congr (fun u hu ↦ (hv i hu.2).symm) (hv i ht.2).symm
      refine hd.congr_deriv (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
      have hret : t - τ i j t ≤ T := by linarith [(hτ i j t ht).1, ht.2]
      rw [hx j hret, hx i ht.2, hv j hret, hv i ht.2]

/-- Global uniqueness of discrete solutions in `InVelSpace m' T` (`0 ≤ m' < c`) on `(-∞, T]`. -/
theorem eqOn_of_isDiscreteSolOn_inVelSpace {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c m' T : ℝ}
    {x₀ v₀ x₁ v₁ x₂ v₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hm'0 : 0 ≤ m') (hm'c : m' < c)
    (hic : IsCompatibleIC x₀ v₀)
    (hsol₁ : IsDiscreteSolOn ψ c x₀ v₀ T x₁ v₁) (hv₁ : InVelSpace m' T v₁)
    (hsol₂ : IsDiscreteSolOn ψ c x₀ v₀ T x₂ v₂) (hv₂ : InVelSpace m' T v₂) :
    ∀ i : Fin N, EqOn (x₁ i) (x₂ i) (Iic T) ∧ EqOn (v₁ i) (v₂ i) (Iic T) := by
  let m := (m' + c) / 2
  have hm'm : m' < m := by dsimp only [m]; linarith
  have hmc : m < c := by dsimp only [m]; linarith
  let δ := localPicardTime m' m c Lψ
  have hδ_pos : 0 < δ := localPicardTime_pos hm'0 hm'm hmc hψ.nonneg_lip
  let tk : ℕ → ℝ := fun k ↦ min ((k : ℝ) * δ) T
  have hstep : ∀ k : ℕ, ∀ i : Fin N,
      EqOn (x₁ i) (x₂ i) (Iic (tk k)) ∧ EqOn (v₁ i) (v₂ i) (Iic (tk k)) := by
    intro k
    induction k with
    | zero =>
        have ht0 : tk 0 = 0 := by simp [tk, hT]
        rw [ht0]
        exact fun i ↦ ⟨fun u hu ↦ (hsol₁.pos_eq_ic i hu).trans (hsol₂.pos_eq_ic i hu).symm,
          fun u hu ↦ (hsol₁.vel_eq_ic i hu).trans (hsol₂.vel_eq_ic i hu).symm⟩
    | succ k ih =>
        set t₀ := tk k
        set t₁ := tk (k + 1)
        have ht₀_nn : 0 ≤ t₀ := le_min (by positivity) hT
        have ht₀₁ : t₀ ≤ t₁ := min_le_min_right T (by push_cast; linarith [hδ_pos.le])
        have ht₁_T : t₁ ≤ T := min_le_right _ _
        let d₀ := t₁ - t₀
        have hd₀_nn : 0 ≤ d₀ := sub_nonneg.mpr ht₀₁
        have hd₀_le : d₀ ≤ δ := by
          dsimp only [d₀, t₀, t₁, tk]
          rcases le_total ((k : ℝ) * δ) T with hle1 | hle1
          · rw [min_eq_left hle1]
            have hle2 : min (((k + 1 : ℕ) : ℝ) * δ) T ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_left _ _
            simp only [Nat.cast_add, Nat.cast_one] at hle2 ⊢; linarith
          · have hle2 : T ≤ ((k + 1 : ℕ) : ℝ) * δ :=
              hle1.trans (by push_cast; linarith [hδ_pos.le])
            rw [min_eq_right hle1, min_eq_right hle2, sub_self]; exact hδ_pos.le
        have heq_t₁ : t₀ + d₀ = t₁ := add_sub_cancel t₀ t₁
        have hs₁ := shift_isDiscreteSolOn ht₀_nn hd₀_nn
          (heq_t₁.symm ▸ hsol₁.mono_time ht₁_T)
        have hs₂_raw := shift_isDiscreteSolOn ht₀_nn hd₀_nn
          (heq_t₁.symm ▸ hsol₂.mono_time ht₁_T)
        have hic_sh : IsCompatibleIC (fun i u ↦ x₁ i (t₀ + u)) (fun i u ↦ v₁ i (t₀ + u)) :=
          shift_ic_compatible ht₀_nn (ht₀₁.trans ht₁_T) hic hsol₁
        have hv₀_sh : InVelSpace m' 0 (fun i u ↦ v₁ i (t₀ + u)) :=
          ⟨hic_sh.continuousOn_vel, fun i u hu ↦ hv₁.norm_le i (by linarith [ht₀₁.trans ht₁_T])⟩
        have hs₂ : IsDiscreteSolOn ψ c (fun i u ↦ x₁ i (t₀ + u)) (fun i u ↦ v₁ i (t₀ + u)) d₀
            (fun i u ↦ x₂ i (t₀ + u)) (fun i u ↦ v₂ i (t₀ + u)) := by
          refine ⟨fun i u hu ↦ ⟨((ih i).1 (by change t₀ + u ≤ t₀; linarith)).symm,
            ((ih i).2 (by change t₀ + u ≤ t₀; linarith)).symm⟩,
            hs₂_raw.2.1, hs₂_raw.2.2.1, hs₂_raw.2.2.2.1, hs₂_raw.2.2.2.2⟩
        have hv₁_sh : InVelSpace m d₀ (fun i u ↦ v₁ i (t₀ + u)) :=
          ⟨hs₁.continuousOn_vel, fun i u hu ↦
            (hv₁.norm_le i (by linarith [heq_t₁, ht₁_T])).trans hm'm.le⟩
        have hv₂_sh : InVelSpace m d₀ (fun i u ↦ v₂ i (t₀ + u)) :=
          ⟨hs₂.continuousOn_vel, fun i u hu ↦
            (hv₂.norm_le i (by linarith [heq_t₁, ht₁_T])).trans hm'm.le⟩
        have hloc := eqOn_of_isDiscreteSolOn_short hd₀_nn hd₀_le hψ hm'0 hm'm hmc
          hic_sh hv₀_sh hs₁ hv₁_sh hs₂ hv₂_sh
        intro i
        refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · have h := (hloc i).1 (show u - t₀ ≤ d₀ by dsimp only [d₀]; linarith [mem_Iic.mp hu])
          simpa only [add_sub_cancel] using h
        · have h := (hloc i).2 (show u - t₀ ≤ d₀ by dsimp only [d₀]; linarith [mem_Iic.mp hu])
          simpa only [add_sub_cancel] using h
  obtain ⟨K, hK⟩ := exists_nat_gt (T / δ)
  have hTK : T ≤ (K : ℝ) * δ := by linarith [(div_lt_iff₀ hδ_pos).mp hK]
  have hmin : tk K = T := min_eq_right hTK
  intro i
  simpa only [hmin] using hstep K i

/-- Unconditional global uniqueness on `(-∞, T]` for any two discrete solutions starting from
compatible initial data in `V_s^0` (`s < c`), combining `inVelSpace_of_isDiscreteSolOn` with
`eqOn_of_isDiscreteSolOn_inVelSpace`. -/
theorem eqOn_of_isDiscreteSolOn {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x₁ v₁ x₂ v₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hsol₁ : IsDiscreteSolOn ψ c x₀ v₀ T x₁ v₁)
    (hsol₂ : IsDiscreteSolOn ψ c x₀ v₀ T x₂ v₂) :
    ∀ i : Fin N, EqOn (x₁ i) (x₂ i) (Iic T) ∧ EqOn (v₁ i) (v₂ i) (Iic T) :=
  eqOn_of_isDiscreteSolOn_inVelSpace hT hψ hs0 hsc hic
    hsol₁ (inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol₁)
    hsol₂ (inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol₂)

private lemma extend_step_isDiscreteSolOn {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x₁ v₁ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hsol₁ : IsDiscreteSolOn ψ c x₀ v₀ T x₁ v₁) :
    let m := (s + c) / 2
    let δ := localPicardTime s m c Lψ
    ∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsDiscreteSolOn ψ c x₀ v₀ (T + δ) x v := by
  intro m δ
  have hsm : s < m := by dsimp only [m]; linarith
  have hmc : m < c := by dsimp only [m]; linarith
  have hδ_pos : 0 < δ := localPicardTime_pos hs0 hsm hmc hψ.nonneg_lip
  have hv₁ : InVelSpace s T v₁ := inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol₁
  have hic_sh : IsCompatibleIC (fun i u ↦ x₁ i (T + u)) (fun i u ↦ v₁ i (T + u)) :=
    shift_ic_compatible hT le_rfl hic hsol₁
  have hv₀_sh : InVelSpace s 0 (fun i u ↦ v₁ i (T + u)) :=
    ⟨hic_sh.continuousOn_vel, fun i u hu ↦ hv₁.norm_le i (by linarith)⟩
  obtain ⟨x₂, v₂, hsol₂, hv₂_m, _⟩ :=
    exists_localDiscreteSol hδ_pos.le le_rfl hψ hs0 hsm hmc hic_sh hv₀_sh
  let x : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ x₂ i (t - T)
  let v : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ v₂ i (t - T)
  have hx_eq₁ : ∀ i : Fin N, ∀ t ≤ T, x i t = x₁ i t := fun i t ht ↦ by
    dsimp only [x]
    rw [hsol₂.pos_eq_ic i (sub_nonpos.mpr ht), add_sub_cancel]
  have hv_eq₁ : ∀ i : Fin N, ∀ t ≤ T, v i t = v₁ i t := fun i t ht ↦ by
    dsimp only [v]
    rw [hsol₂.vel_eq_ic i (sub_nonpos.mpr ht), add_sub_cancel]
  have hx_cont : ∀ i : Fin N, ContinuousOn (x i) (Iic (T + δ)) := fun i ↦
    (hsol₂.continuousOn_pos i).comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ by change t - T ≤ δ; linarith [mem_Iic.mp ht]
  have hv_cont : ∀ i : Fin N, ContinuousOn (v i) (Iic (T + δ)) := fun i ↦
    (hsol₂.continuousOn_vel i).comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ by change t - T ≤ δ; linarith [mem_Iic.mp ht]
  have hx_deriv : ∀ i : Fin N, ∀ t ∈ Icc 0 (T + δ),
      HasDerivWithinAt (x i) (v i t) (Icc 0 (T + δ)) t := fun i t ht ↦ by
    refine hasDerivWithinAt_union_Icc hT (by linarith [hδ_pos.le]) (fun ht₁ ↦ ?_)
      (fun ht₂ ↦ ?_) ht
    · rw [hv_eq₁ i t ht₁.2]
      exact (hsol₁.hasDerivWithinAt_pos i ht₁).congr
        (fun u hu ↦ hx_eq₁ i u hu.2) (hx_eq₁ i t ht₁.2)
    · exact hasDerivWithinAt_comp_sub_Icc
        (hsol₂.hasDerivWithinAt_pos i ⟨sub_nonneg.mpr ht₂.1, by linarith [ht₂.2]⟩)
  have hv_m_all : ∀ k : Fin N, ∀ u ≤ T + δ, ‖v k u‖ ≤ m := fun k u hu ↦
    hv₂_m.norm_le k (by linarith)
  have hx_lip : ∀ k : Fin N, ∀ u ≤ T + δ, ∀ w ≤ T + δ, ‖x k u - x k w‖ ≤ m * |u - w| := fun k ↦
    norm_sub_le_of_ic_hasDerivWithinAt (by positivity)
      (fun u hu w hw ↦ by
        rw [hx_eq₁ k u (hu.trans hT), hx_eq₁ k w (hw.trans hT),
          hsol₁.pos_eq_ic k hu, hsol₁.pos_eq_ic k hw]
        exact (hic.norm_pos_sub_le hv₀ k hu hw).trans
          (mul_le_mul_of_nonneg_right hsm.le (abs_nonneg _)))
      (hx_deriv k) (fun u hu ↦ hv_m_all k u hu.2)
  refine ⟨x, v, fun i t ht ↦ ⟨(hx_eq₁ i t (ht.trans hT)).trans (hsol₁.pos_eq_ic i ht),
      (hv_eq₁ i t (ht.trans hT)).trans (hsol₁.vel_eq_ic i ht)⟩,
    hx_cont, hv_cont, hx_deriv, fun i j t ↦ delayTime c (x j) (x i t) t, ?_, ?_⟩
  · intro i j t ht
    have hlip_j : ∀ u ≤ t, ∀ w ≤ t, ‖x j u - x j w‖ ≤ m * |u - w| :=
      fun u hu w hw ↦ hx_lip j u (hu.trans ht.2) w (hw.trans ht.2)
    exact ⟨delayTime_nonneg _ _ _ _, stateDelayEq_delayTime _ hmc hlip_j,
      fun τ' hτ' hst ↦ eq_delayTime_of_stateDelayEq hmc hlip_j hτ' hst⟩
  · obtain ⟨τ₁, hτ₁, hv₁_deriv⟩ := hsol₁.exists_delay
    obtain ⟨τ₂, hτ₂, hv₂_deriv⟩ := hsol₂.exists_delay
    intro i t ht
    refine hasDerivWithinAt_union_Icc hT (by linarith [hδ_pos.le]) (fun ht₁ ↦ ?_)
      (fun ht₂ ↦ ?_) ht
    · have hd := (hv₁_deriv i t ht₁).congr
        (fun u hu ↦ hv_eq₁ i u hu.2) (hv_eq₁ i t ht₁.2)
      refine hd.congr_deriv (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
      have hlip_j : ∀ u ≤ t, ∀ w ≤ t, ‖x j u - x j w‖ ≤ m * |u - w| :=
        fun u hu w hw ↦ hx_lip j u (hu.trans ht.2) w (hw.trans ht.2)
      have hst₁ := (hτ₁ i j t ht₁).2.1
      have hret₁ : t - τ₁ i j t ≤ T := by linarith [(hτ₁ i j t ht₁).1, ht₁.2]
      rw [stateDelayEq_iff, ← hx_eq₁ i t ht₁.2, ← hx_eq₁ j (t - τ₁ i j t) hret₁] at hst₁
      have hτ_eq : τ₁ i j t = delayTime c (x j) (x i t) t :=
        eq_delayTime_of_stateDelayEq hmc hlip_j (hτ₁ i j t ht₁).1 hst₁
      dsimp only
      rw [← hτ_eq, hx_eq₁ j _ hret₁, hx_eq₁ i t ht₁.2, hv_eq₁ j _ hret₁, hv_eq₁ i t ht₁.2]
    · have ht₂_sub : t - T ∈ Icc 0 δ := ⟨sub_nonneg.mpr ht₂.1, by linarith [ht₂.2]⟩
      have hd' := hasDerivWithinAt_comp_sub_Icc (hv₂_deriv i (t - T) ht₂_sub)
      refine hd'.congr_deriv (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
      have hlip_j : ∀ u ≤ t, ∀ w ≤ t, ‖x j u - x j w‖ ≤ m * |u - w| :=
        fun u hu w hw ↦ hx_lip j u (hu.trans ht.2) w (hw.trans ht.2)
      have hst₂ := (hτ₂ i j (t - T) ht₂_sub).2.1
      have hst_x : stateDelayEq c (x j) (x i t) t (τ₂ i j (t - T)) := by
        rw [stateDelayEq_iff] at hst₂ ⊢
        simpa only [x, sub_right_comm] using hst₂
      have hτ_eq : τ₂ i j (t - T) = delayTime c (x j) (x i t) t :=
        eq_delayTime_of_stateDelayEq hmc hlip_j (hτ₂ i j (t - T) ht₂_sub).1 hst_x
      dsimp only [x, v]
      rw [← hτ_eq, show t - T - τ₂ i j (t - T) = t - τ₂ i j (t - T) - T by ring]

/-- Existence of a discrete Cucker–Smale solution on `(-∞, T]`. -/
theorem exists_discreteSolOn {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (T : ℝ)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    ∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsDiscreteSolOn ψ c x₀ v₀ T x v ∧ InVelSpace s T v ∧
        ∀ i : Fin N, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          ‖v i t₁ - v i t₂‖ ≤ 2 * s * |t₁ - t₂| := by
  let m := (s + c) / 2
  have hsm : s < m := by dsimp only [m]; linarith
  have hmc : m < c := by dsimp only [m]; linarith
  let δ := localPicardTime s m c Lψ
  have hδ_pos : 0 < δ := localPicardTime_pos hs0 hsm hmc hψ.nonneg_lip
  have hnat : ∀ k : ℕ, ∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsDiscreteSolOn ψ c x₀ v₀ (((k + 1 : ℕ) : ℝ) * δ) x v := by
    intro k
    induction k with
    | zero =>
        obtain ⟨x, v, hsol, _, _⟩ :=
          exists_localDiscreteSol hδ_pos.le le_rfl hψ hs0 hsm hmc hic hv₀
        exact ⟨x, v, by simpa using hsol⟩
    | succ k ih =>
        obtain ⟨x₁, v₁, hsol₁⟩ := ih
        obtain ⟨x, v, hsol⟩ := extend_step_isDiscreteSolOn (by positivity) hψ hs0 hsc hic hv₀ hsol₁
        refine ⟨x, v, ?_⟩
        have heq : (((k + 1 : ℕ) : ℝ) * δ) + δ = (((k + 1 + 1 : ℕ) : ℝ) * δ) := by
          push_cast; ring
        rwa [← heq]
  obtain ⟨K, hK⟩ := exists_nat_gt (T / δ)
  have hTK : T ≤ ((K + 1 : ℕ) : ℝ) * δ := by
    have hlt := (div_lt_iff₀ hδ_pos).mp hK
    push_cast; linarith
  obtain ⟨x, v, hsol_big⟩ := hnat K
  have hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v := hsol_big.mono_time hTK
  have hv : InVelSpace s T v := inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol
  exact ⟨x, v, hsol, hv, isDiscreteSolOn_vel_lip hψ hs0 hsol hv⟩

/-- Global existence and uniqueness of discrete Cucker–Smale trajectories on `ℝ`. -/
theorem existsUnique_globalDiscreteSol {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    ∃! p : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      IsDiscreteGlobalSol ψ c x₀ v₀ p.1 p.2 := by
  have hex : ∀ n : ℕ, ∃ p : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) ×
      (Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      IsDiscreteSolOn ψ c x₀ v₀ ((n : ℝ) + 1) p.1 p.2 := fun n ↦ by
    obtain ⟨x, v, hsol, _, _⟩ := exists_discreteSolOn ((n : ℝ) + 1) hψ hs0 hsc hic hv₀
    exact ⟨(x, v), hsol⟩
  choose P hP using hex
  have hcompat : ∀ {m n : ℕ}, m ≤ n → ∀ i : Fin N,
      EqOn ((P m).1 i) ((P n).1 i) (Iic ((m : ℝ) + 1)) ∧
        EqOn ((P m).2 i) ((P n).2 i) (Iic ((m : ℝ) + 1)) := fun {m n} hmn ↦
    eqOn_of_isDiscreteSolOn (by positivity) hψ hs0 hsc hic hv₀ (hP m)
      ((hP n).mono_time (by exact_mod_cast Nat.add_le_add_right hmn 1))
  let x : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ (P ⌊max t 0⌋₊).1 i t
  let v : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ (P ⌊max t 0⌋₊).2 i t
  have hglob : IsDiscreteGlobalSol ψ c x₀ v₀ x v := fun T hT ↦ by
    let M : ℕ := ⌊T⌋₊
    have hTM : T ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    refine isDiscreteSolOn_congr_Iic hT.le ((hP M).mono_time hTM) (fun i t ht ↦ ?_)
      (fun i t ht ↦ ?_)
    · have hle : ⌊max t 0⌋₊ ≤ M := Nat.floor_mono (max_le ht hT.le)
      have ht_le : t ≤ (⌊max t 0⌋₊ : ℝ) + 1 :=
        (le_max_left t 0).trans (Nat.lt_floor_add_one _).le
      exact ((hcompat hle i).1 ht_le).symm
    · have hle : ⌊max t 0⌋₊ ≤ M := Nat.floor_mono (max_le ht hT.le)
      have ht_le : t ≤ (⌊max t 0⌋₊ : ℝ) + 1 :=
        (le_max_left t 0).trans (Nat.lt_floor_add_one _).le
      exact ((hcompat hle i).2 ht_le).symm
  refine ⟨(x, v), hglob, fun p hp ↦ ?_⟩
  refine Prod.ext (funext fun i ↦ funext fun t ↦ ?_) (funext fun i ↦ funext fun t ↦ ?_)
  · let T := max t 0 + 1
    have hT : 0 < T := by positivity
    have htT : t ≤ T := by dsimp only [T]; linarith [le_max_left t 0]
    exact (eqOn_of_isDiscreteSolOn hT.le hψ hs0 hsc hic hv₀
      (hp.solOn hT) (hglob.solOn hT) i).1 htT
  · let T := max t 0 + 1
    have hT : 0 < T := by positivity
    have htT : t ≤ T := by dsimp only [T]; linarith [le_max_left t 0]
    exact (eqOn_of_isDiscreteSolOn hT.le hψ hs0 hsc hic hv₀
      (hp.solOn hT) (hglob.solOn hT) i).2 htT

/-- Canonical global position trajectory of the discrete delayed Cucker–Smale model. -/
noncomputable def globalDiscretePos {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
  (existsUnique_globalDiscreteSol hψ hs0 hsc hic hv₀).exists.choose.1

/-- Canonical global velocity trajectory of the discrete delayed Cucker–Smale model. -/
noncomputable def globalDiscreteVel {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    Fin N → ℝ → EuclideanSpace ℝ (Fin d) :=
  (existsUnique_globalDiscreteSol hψ hs0 hsc hic hv₀).exists.choose.2

/-- `(globalDiscretePos ..., globalDiscreteVel ...)` solves `IsDiscreteGlobalSol`. -/
theorem isDiscreteGlobalSol_globalDiscrete {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    IsDiscreteGlobalSol ψ c x₀ v₀
      (globalDiscretePos hψ hs0 hsc hic hv₀) (globalDiscreteVel hψ hs0 hsc hic hv₀) :=
  (existsUnique_globalDiscreteSol hψ hs0 hsc hic hv₀).exists.choose_spec

/-- Global `2s`-Lipschitz regularity of `globalDiscreteVel` on `[0, ∞)`. -/
theorem globalDiscreteVel_lip {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (i : Fin N) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ‖globalDiscreteVel hψ hs0 hsc hic hv₀ i t₁ -
        globalDiscreteVel hψ hs0 hsc hic hv₀ i t₂‖ ≤ 2 * s * |t₁ - t₂| := by
  let T := max (max t₁ t₂) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsol := (isDiscreteGlobalSol_globalDiscrete hψ hs0 hsc hic hv₀).solOn hT_pos
  have hv := inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol
  exact isDiscreteSolOn_vel_lip hψ hs0 hsol hv i
    t₁ ⟨ht₁, (le_max_left t₁ t₂).trans (le_max_left _ 1)⟩
    t₂ ⟨ht₂, (le_max_right t₁ t₂).trans (le_max_left _ 1)⟩

end TimeShiftAndGluing

section CutoffHorizonLocality

/-- Retarded evaluation times along any discrete solution on `[0, T]` never reach further into the
past than `-cutoffHorizon c s (posDiam x₀ 0) T` (`\eqref{ST}`). -/
theorem discreteSol_cutoffHorizon_bound {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v)
    (i j : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -cutoffHorizon c s (posDiam x₀ 0) T ≤ t - delayTime c (x j) (x i t) t := by
  have hv : InVelSpace s T v := inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol
  have hd0 : posDiam x 0 = posDiam x₀ 0 := by
    simp only [posDiam_def, fun k ↦ hsol.pos_eq_ic k le_rfl]
  rw [← hd0]
  exact sub_delayTime_ge_neg_cutoffHorizon_of_inVelSpace i j ht hsc (hv.mono_time ht.2)
    (fun k u hu w hw ↦ by
      rw [hsol.pos_eq_ic k hu, hsol.pos_eq_ic k hw]
      exact hic.norm_pos_sub_le hv₀ k hu hw)
    fun k u hu ↦ (hsol.hasDerivWithinAt_pos k (Icc_subset_Icc_right ht.2 hu)).mono
      (Icc_subset_Icc_right ht.2)

/-- Past-horizon locality (`\eqref{ST}`): if two compatible initial data in `V_s^0` have the same
positions at `t = 0` and identical velocities on `[-cutoffHorizon c s (posDiam x₀ 0) T, 0]`, then
their discrete solutions coincide on `[0, T]`. -/
theorem discreteSol_eq_of_ic_eqOn_cutoffHorizon {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x₀ v₀ x₀' v₀' x v x' v' : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hic' : IsCompatibleIC x₀' v₀') (hv₀' : InVelSpace s 0 v₀')
    (hx0_eq : ∀ i : Fin N, x₀ i 0 = x₀' i 0)
    (hv0_eq : ∀ i : Fin N, EqOn (v₀ i) (v₀' i) (Icc (-cutoffHorizon c s (posDiam x₀ 0) T) 0))
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v)
    (hsol' : IsDiscreteSolOn ψ c x₀' v₀' T x' v') :
    ∀ i : Fin N, EqOn (x i) (x' i) (Icc (-cutoffHorizon c s (posDiam x₀ 0) T) T) ∧
      EqOn (v i) (v' i) (Icc (-cutoffHorizon c s (posDiam x₀ 0) T) T) := by
  set S := cutoffHorizon c s (posDiam x₀ 0) T
  have hS_nn : 0 ≤ S := cutoffHorizon_nonneg hsc (posDiam_nonneg x₀ 0) hT
  have hx0_eqOn : ∀ i : Fin N, EqOn (x₀ i) (x₀' i) (Icc (-S) 0) := fun i u hu ↦ by
    rw [hic.pos_eq i hu.2, hic'.pos_eq i hu.2, hx0_eq i]
    exact congrArg (x₀' i 0 + ·) (intervalIntegral.integral_congr fun r hr ↦
      hv0_eq i (by rw [uIcc_of_ge hu.2] at hr; exact ⟨hu.1.trans hr.1, hr.2⟩))
  let x_mod : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ if t ≤ 0 then x₀' i t else x i t
  let v_mod : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ if t ≤ 0 then v₀' i t else v i t
  have hx_mod_ic : ∀ i : Fin N, ∀ u ≤ (0 : ℝ), x_mod i u = x₀' i u := fun i u hu ↦ by
    dsimp only [x_mod]; split_ifs; rfl
  have hv_mod_ic : ∀ i : Fin N, ∀ u ≤ (0 : ℝ), v_mod i u = v₀' i u := fun i u hu ↦ by
    dsimp only [v_mod]; split_ifs; rfl
  have hx_mod_pos : ∀ i : Fin N, EqOn (x_mod i) (x i) (Icc (-S) T) := fun i t ht ↦ by
    dsimp only [x_mod]
    split_ifs with h0
    · exact (hx0_eqOn i ⟨ht.1, h0⟩).symm.trans (hsol.pos_eq_ic i h0).symm
    · rfl
  have hv_mod_pos : ∀ i : Fin N, EqOn (v_mod i) (v i) (Icc (-S) T) := fun i t ht ↦ by
    dsimp only [v_mod]
    split_ifs with h0
    · exact (hv0_eq i ⟨ht.1, h0⟩).symm.trans (hsol.vel_eq_ic i h0).symm
    · rfl
  have hv : InVelSpace s T v := inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol
  have hx_lip : ∀ k : Fin N, ∀ u ≤ T, ∀ w ≤ T, ‖x k u - x k w‖ ≤ s * |u - w| := fun k ↦
    norm_sub_le_of_ic_hasDerivWithinAt hT
      (fun u hu w hw ↦ by
        rw [hsol.pos_eq_ic k hu, hsol.pos_eq_ic k hw]
        exact hic.norm_pos_sub_le hv₀ k hu hw)
      (fun u hu ↦ hsol.hasDerivWithinAt_pos k hu) (fun u hu ↦ hv.norm_le k hu.2)
  have hx_mod_lip : ∀ k : Fin N, ∀ u ≤ T, ∀ w ≤ T, ‖x_mod k u - x_mod k w‖ ≤ s * |u - w| :=
    fun k ↦ norm_sub_le_of_ic_hasDerivWithinAt hT
      (fun u hu w hw ↦ by
        rw [hx_mod_ic k u hu, hx_mod_ic k w hw]
        exact hic'.norm_pos_sub_le hv₀' k hu hw)
      (fun u hu ↦ ((hsol.hasDerivWithinAt_pos k hu).congr
        (fun r hr ↦ hx_mod_pos k ⟨by linarith [hS_nn, hr.1], hr.2⟩)
        (hx_mod_pos k ⟨by linarith [hS_nn, hu.1], hu.2⟩)).congr_deriv
        (hv_mod_pos k ⟨by linarith [hS_nn, hu.1], hu.2⟩).symm)
      fun u hu ↦ by
        rw [hv_mod_pos k ⟨by linarith [hS_nn, hu.1], hu.2⟩]
        exact hv.norm_le k hu.2
  have hsol_mod : IsDiscreteSolOn ψ c x₀' v₀' T x_mod v_mod := by
    have hx_mod_cont : ∀ i : Fin N, ContinuousOn (x_mod i) (Iic T) := fun i ↦ by
      have h1 : ContinuousOn (x_mod i) (Iic 0) :=
        (hic'.continuousOn_pos i).congr fun u hu ↦ hx_mod_ic i u hu
      have h2 : ContinuousOn (x_mod i) (Icc 0 T) :=
        ((hsol.continuousOn_pos i).mono Icc_subset_Iic_self).congr fun u hu ↦
          hx_mod_pos i ⟨by linarith [hS_nn, hu.1], hu.2⟩
      have hunion : Iic T = Iic 0 ∪ Icc 0 T :=
        Subset.antisymm (fun u hu ↦ (le_total u 0).elim Or.inl (fun h ↦ Or.inr ⟨h, hu⟩))
          (union_subset (Iic_subset_Iic.mpr hT) Icc_subset_Iic_self)
      rw [hunion]
      exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
    have hv_mod_cont : ∀ i : Fin N, ContinuousOn (v_mod i) (Iic T) := fun i ↦ by
      have h1 : ContinuousOn (v_mod i) (Iic 0) :=
        (hic'.continuousOn_vel i).congr fun u hu ↦ hv_mod_ic i u hu
      have h2 : ContinuousOn (v_mod i) (Icc 0 T) :=
        ((hsol.continuousOn_vel i).mono Icc_subset_Iic_self).congr fun u hu ↦
          hv_mod_pos i ⟨by linarith [hS_nn, hu.1], hu.2⟩
      have hunion : Iic T = Iic 0 ∪ Icc 0 T :=
        Subset.antisymm (fun u hu ↦ (le_total u 0).elim Or.inl (fun h ↦ Or.inr ⟨h, hu⟩))
          (union_subset (Iic_subset_Iic.mpr hT) Icc_subset_Iic_self)
      rw [hunion]
      exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
    refine ⟨fun i u hu ↦ ⟨hx_mod_ic i u hu, hv_mod_ic i u hu⟩, hx_mod_cont, hv_mod_cont,
      fun i u hu ↦ ((hsol.hasDerivWithinAt_pos i hu).congr
        (fun r hr ↦ hx_mod_pos i ⟨by linarith [hS_nn, hr.1], hr.2⟩)
        (hx_mod_pos i ⟨by linarith [hS_nn, hu.1], hu.2⟩)).congr_deriv
        (hv_mod_pos i ⟨by linarith [hS_nn, hu.1], hu.2⟩).symm,
      fun i j t ↦ delayTime c (x_mod j) (x_mod i t) t, ?_, ?_⟩
    · intro i j t ht
      have hlip_j := fun u (hu : u ≤ t) w (hw : w ≤ t) ↦
        hx_mod_lip j u (hu.trans ht.2) w (hw.trans ht.2)
      exact ⟨delayTime_nonneg _ _ _ _, stateDelayEq_delayTime _ hsc hlip_j,
        fun τ' hτ' hst ↦ eq_delayTime_of_stateDelayEq hsc hlip_j hτ' hst⟩
    · obtain ⟨τ, hτ, hv_deriv⟩ := hsol.exists_delay
      intro i t ht
      have ht_S : t ∈ Icc (-S) T := ⟨by linarith [hS_nn, ht.1], ht.2⟩
      have hd := (hv_deriv i t ht).congr
        (fun r hr ↦ hv_mod_pos i ⟨by linarith [hS_nn, hr.1], hr.2⟩) (hv_mod_pos i ht_S)
      refine hd.congr_deriv (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
      have hτ_eq_orig : τ i j t = delayTime c (x j) (x i t) t :=
        eq_delayTime_of_stateDelayEq hsc
          (fun u hu w hw ↦ hx_lip j u (hu.trans ht.2) w (hw.trans ht.2))
          (hτ i j t ht).1 (hτ i j t ht).2.1
      have hcut := discreteSol_cutoffHorizon_bound hψ hs0 hsc hic hv₀ hsol i j ht
      have hτ_congr : delayTime c (x j) (x i t) t = delayTime c (x_mod j) (x_mod i t) t := by
        rw [← hx_mod_pos i ht_S]
        exact delayTime_congr_on (a := -S) (x_mod i t) hsc
          (fun u hu w hw ↦ hx_lip j u (hu.trans ht.2) w (hw.trans ht.2))
          (fun u hu w hw ↦ hx_mod_lip j u (hu.trans ht.2) w (hw.trans ht.2))
          (fun u hu ↦ (hx_mod_pos j ⟨hu.1, hu.2.trans ht.2⟩).symm)
          (by rwa [hx_mod_pos i ht_S])
      have hret_mem : t - τ i j t ∈ Icc (-S) T :=
        ⟨by rwa [hτ_eq_orig], by linarith [(hτ i j t ht).1, ht.2]⟩
      dsimp only
      rw [← hτ_congr, ← hτ_eq_orig, ← hx_mod_pos j hret_mem, ← hx_mod_pos i ht_S,
        ← hv_mod_pos j hret_mem, ← hv_mod_pos i ht_S]
  have heq := eqOn_of_isDiscreteSolOn hT hψ hs0 hsc hic' hv₀' hsol_mod hsol'
  exact fun i ↦ ⟨fun u hu ↦ (hx_mod_pos i hu).symm.trans ((heq i).1 hu.2),
    fun u hu ↦ (hv_mod_pos i hu).symm.trans ((heq i).2 hu.2)⟩

end CutoffHorizonLocality

end Papers.arxiv_2112_12806
