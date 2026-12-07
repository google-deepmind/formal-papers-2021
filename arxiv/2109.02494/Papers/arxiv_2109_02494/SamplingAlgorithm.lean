module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.Algorithm

/-!
# Algorithm 1 and Numerical Sampling Reconstruction

Formalization of Section 4.3 (`algorithm:main`, `main.tex:1255-1365`) of Grohs–Liehr
(*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`) under standard Lean axioms:

- Algorithm 1 definitions (`algoModulusEst`, `IsAlgoDetectedPartition`, `algoOutput`,
  `AlgoReconstructsWithin`).
- Partition cardinality bounds `algoDetectedPartition_count_le` (all $J \ge 2$) and
  `algoDetectedPartition_count_le_of_odd` (odd $J$).
- **Repaired Theorem 4.9** (`thm_numerical_sampling_repaired`, replacing $\frac{4s}{r}$ by
  $\frac{4s}{r} + 1$) and the verbatim formula under odd $J$ and $r \le 4s$
  (`thm_numerical_sampling_odd_J`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-- Modulus-squared estimator
$F_{N,H}(t) = h \sum_{n=-N}^N \sum_{k=-H}^H \mathfrak{S}(n, k)
T_{(\beta/2)n}\widetilde{\varphi_0}(t) = \mathrm{approxConstant}(\sigma, \beta, h, N, H,
\mathfrak{S}, t)$. -/
def algoModulusEst (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (t : ℝ) : ℝ :=
  approxConstant σ β h N H samples t

theorem algoModulusEst_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) (t : ℝ) :
    algoModulusEst σ β h N H samples t = approxConstant σ β h N H samples t := by
  unfold algoModulusEst; rfl

/-- Predicate asserting that detected nodes $p_0 < \dots < p_{J-1} \in [-s, s]$ ($J \ge 2$)
satisfy $F(p_j) \ge \tilde{\gamma}$, $p_{j+1} - p_j \le \tilde{r}$, and
$p_{j+2} - p_j \ge \tilde{r}$ whenever $j + 2 < J$. -/
@[expose] def IsAlgoDetectedPartition (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    (r_tilde γ_tilde s : ℝ) {J : ℕ} (p : Fin J → ℝ) : Prop :=
  2 ≤ J ∧ StrictMono p ∧
    (∀ j : Fin J, p j ∈ Set.Icc (-s) s) ∧
    (∀ j : Fin J, γ_tilde ≤ algoModulusEst σ β h N H samples (p j)) ∧
    (∀ (j : ℕ) (hj : j + 1 < J), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r_tilde) ∧
    (∀ (j : ℕ) (hj : j + 2 < J), r_tilde ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩)

theorem isAlgoDetectedPartition_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    (r_tilde γ_tilde s : ℝ) {J : ℕ} (p : Fin J → ℝ) :
    IsAlgoDetectedPartition σ β h N H samples r_tilde γ_tilde s p =
      (2 ≤ J ∧ StrictMono p ∧
        (∀ j : Fin J, p j ∈ Set.Icc (-s) s) ∧
        (∀ j : Fin J, γ_tilde ≤ algoModulusEst σ β h N H samples (p j)) ∧
        (∀ (j : ℕ) (hj : j + 1 < J), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r_tilde) ∧
        (∀ (j : ℕ) (hj : j + 2 < J), r_tilde ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩)) := by
  unfold IsAlgoDetectedPartition; rfl

/-- Phase-reconstructed signal $\mathcal{R}(t)$ produced from the detected partition
$p_0 < \dots < p_{J-1}$, agreeing with `numericalApproxRoutine` on $[p_0, p_{J-1}]$
and vanishing outside. -/
def algoOutput (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) {J : ℕ} (p : Fin J → ℝ) (t : ℝ) : ℂ :=
  numericalApproxRoutine σ β h N H samples p t

theorem algoOutput_def (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) {J : ℕ} (p : Fin J → ℝ)
    (t : ℝ) :
    algoOutput σ β h N H samples p t = numericalApproxRoutine σ β h N H samples p t := by
  unfold algoOutput; rfl

/-- Quantitative reconstruction guarantee on detected nodes: the partition `p` satisfies
Condition **(P)** with threshold $\gamma$, and `algoOutput` achieves the quotient-distance
error bound on $[p_0, p_{J-1}]$. -/
def AlgoReconstructsWithin (σ β h γ ε L_bd : ℝ) (N H : ℕ) (η : ℤ → ℤ → ℝ)
    (f : ℝ → ℂ) {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) : Prop :=
  let samples := noisySpectrogram σ β h f η
  let I_p := Set.Icc (p ⟨0, by omega⟩) (p ⟨J - 1, by omega⟩)
  SatisfiesCondP f p γ ∧
    (∃ τ : ℂ, ‖τ‖ = 1 ∧
      linfNormOn I_p (fun t ↦ f t - τ * algoOutput σ β h N H samples p t) ≤
        32 * (max 1 (L_bd ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)) ∧
    (⨅ τ : {z : ℂ // ‖z‖ = 1},
      linfNormOn I_p (fun t ↦ f t - τ.1 * algoOutput σ β h N H samples p t)) ≤
      32 * (max 1 (L_bd ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)

theorem algoReconstructsWithin_def (σ β h γ ε L_bd : ℝ) (N H : ℕ) (η : ℤ → ℤ → ℝ)
    (f : ℝ → ℂ) {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) :
    AlgoReconstructsWithin σ β h γ ε L_bd N H η f hJ p =
      (let samples := noisySpectrogram σ β h f η
       let I_p := Set.Icc (p ⟨0, by omega⟩) (p ⟨J - 1, by omega⟩)
       SatisfiesCondP f p γ ∧
         (∃ τ : ℂ, ‖τ‖ = 1 ∧
           linfNormOn I_p (fun t ↦ f t - τ * algoOutput σ β h N H samples p t) ≤
             32 * (max 1 (L_bd ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)) ∧
         (⨅ τ : {z : ℂ // ‖z‖ = 1},
           linfNormOn I_p (fun t ↦ f t - τ.1 * algoOutput σ β h N H samples p t)) ≤
           32 * (max 1 (L_bd ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)) := by
  unfold AlgoReconstructsWithin; rfl

/-- Cardinality bound for a separated partition in $[-s, s]$: $p_{j+2} - p_j \ge r$ inside
$[-s, s]$ implies $J - 1 \le \frac{4s}{r} + 1$ for every $J \ge 2$ (sharp when $J$ is even). -/
theorem algoDetectedPartition_count_le {σ β h r γ_tilde s : ℝ} {N H J : ℕ}
    {samples : ℤ → ℤ → ℝ} {p : Fin J → ℝ} (hr : 0 < r)
    (hdet : IsAlgoDetectedPartition σ β h N H samples r γ_tilde s p) :
    ((J - 1 : ℕ) : ℝ) ≤ 4 * s / r + 1 := by
  obtain ⟨hJ2, hp_mono, hp_mem, _, _, hp_sep⟩ := hdet
  set K : ℕ := J - 1
  have hpair : ((K / 2 : ℕ) : ℝ) * r ≤ p ⟨2 * (K / 2), by omega⟩ - p ⟨0, by omega⟩ := by
    have haux : ∀ m : ℕ, (hm : 2 * m ≤ K) →
        (m : ℝ) * r ≤ p ⟨2 * m, by omega⟩ - p ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have h1 := ihm (by omega)
        have h2 := hp_sep (2 * m) (by omega)
        have hfin : (⟨2 * (m + 1), by omega⟩ : Fin J) = ⟨2 * m + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
    exact haux (K / 2) (Nat.mul_div_le K 2)
  have hspan : p ⟨2 * (K / 2), by omega⟩ - p ⟨0, by omega⟩ ≤ 2 * s := by
    linarith [(hp_mem ⟨2 * (K / 2), by omega⟩).2, (hp_mem ⟨0, by omega⟩).1]
  have hdiv : ((K / 2 : ℕ) : ℝ) ≤ 2 * s / r := (le_div_iff₀ hr).mpr (hpair.trans hspan)
  have hK_le : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
  have hmul : 2 * (2 * s / r) = 4 * s / r := by ring
  linarith [mul_le_mul_of_nonneg_left hdiv zero_le_two]

/-- When $J$ is odd, $K = J - 1$ is even so a separated partition in $[-s, s]$ satisfies the
tighter bound $J - 1 \le \frac{4s}{r}$. -/
theorem algoDetectedPartition_count_le_of_odd {σ β h r γ_tilde s : ℝ} {N H J : ℕ}
    {samples : ℤ → ℤ → ℝ} {p : Fin J → ℝ} (hr : 0 < r) (hodd : Odd J)
    (hdet : IsAlgoDetectedPartition σ β h N H samples r γ_tilde s p) :
    ((J - 1 : ℕ) : ℝ) ≤ 4 * s / r := by
  obtain ⟨hJ2, hp_mono, hp_mem, _, _, hp_sep⟩ := hdet
  obtain ⟨m, rfl⟩ := hodd
  have hpair : ∀ k : ℕ, (hk : k ≤ m) →
      (k : ℝ) * r ≤ p ⟨2 * k, by omega⟩ - p ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ihk =>
      intro hk
      have h1 := ihk (by omega)
      have h2 := hp_sep (2 * k) (by omega)
      have hfin : (⟨2 * (k + 1), by omega⟩ : Fin (2 * m + 1)) = ⟨2 * k + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  have hspan : p ⟨2 * m, by omega⟩ - p ⟨0, by omega⟩ ≤ 2 * s := by
    linarith [(hp_mem ⟨2 * m, by omega⟩).2, (hp_mem ⟨0, by omega⟩).1]
  have hm_le : (m : ℝ) ≤ 2 * s / r := (le_div_iff₀ hr).mpr ((hpair m le_rfl).trans hspan)
  have hcast : ((2 * m + 1 - 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
    rw [Nat.add_sub_cancel]; push_cast; ring
  rw [hcast]
  have hmul : 2 * (2 * s / r) = 4 * s / r := by ring
  linarith [mul_le_mul_of_nonneg_left hm_le zero_le_two]

private lemma numerical_sampling_core {σ β r γ s ε h D a b L_bd B : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    {η : ℤ → ℤ → ℝ} {N H J : ℕ} {p : Fin J → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hγ : 0 < γ) (hs : 0 < s) (hh : 0 < h)
    (hB_ge1 : 1 ≤ B) (hqual : IsQualitativeErrorBound σ β r D a b)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (hf_L : ∀ t : ℝ, ‖f t‖ ≤ L_bd) (hc_L : ∀ n : ℤ, ‖c n‖ ≤ L_bd)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * L_bd)))
    (hh_inv : σ * Real.log (4 * D * L_bd ^ 2 * B / ε + 1) ≤ 1 / h)
    (hH : (1 / h) * Real.sqrt ((1 / b) * Real.log (4 * D * L_bd ^ 2 * B / ε)) ≤ (H : ℝ))
    (hN_base : Nat.ceil (2 / β * (s + r / 2)) ≤ N)
    (hN : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * L_bd ^ 2 * B / ε) ≤ (N : ℝ))
    (hη : noiseOpNorm N H η ≤ ε / (4 * h * D * B))
    (hdet : IsAlgoDetectedPartition σ β h N H (noisySpectrogram σ β h f η) r (3 / 2 * γ ^ 2) s p)
    (hJ_le_B : ((J - 1 : ℕ) : ℝ) ≤ B) :
    AlgoReconstructsWithin σ β h γ ε L_bd N H η f hdet.1 p := by
  dsimp only [AlgoReconstructsWithin]
  obtain ⟨hJ2, hp_mono, hp_mem, hF_ge, hp_mesh, _⟩ := hdet
  set samples := noisySpectrogram σ β h f η
  set I_p := Set.Icc (p ⟨0, by omega⟩) (p ⟨J - 1, by omega⟩)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hL_pos : 0 < L_bd := by
    by_contra hL0
    have hL_le : L_bd ≤ 0 := le_of_not_gt hL0
    have hε_le := hε_hi.trans (min_le_right _ _)
    have hdiv_np : γ ^ 3 / (4 * L_bd) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (pow_nonneg hγ.le 3) (by linarith)
    linarith
  set δ : ℝ := ε / B
  have hδ_pos : 0 < δ := div_pos hε_pos hB_pos
  have hδ_le_ε : δ ≤ ε := div_le_self hε_pos.le hB_ge1
  have hQ_eq : 4 * D * L_bd ^ 2 / δ = 4 * D * L_bd ^ 2 * B / ε := by
    dsimp only [δ]; rw [div_div_eq_mul_div]
  obtain ⟨hD, _, _, _⟩ := (isQualitativeErrorBound_def σ β r D a b).mp hqual
  have hη' : noiseOpNorm N H η ≤ δ / (4 * h * D) :=
    hη.trans_eq (by dsimp only [δ]; field_simp [hB_pos.ne', hh.ne', hD.ne'])
  have hh_inv' : σ * Real.log (4 * D * L_bd ^ 2 / δ + 1) ≤ 1 / h := by rwa [hQ_eq]
  have hH' : (1 / h) * Real.sqrt ((1 / b) * Real.log (4 * D * L_bd ^ 2 / δ)) ≤ (H : ℝ) := by
    rwa [hQ_eq]
  have hN' : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * L_bd ^ 2 / δ) ≤ (N : ℝ) := by rwa [hQ_eq]
  have hgrid : ∀ {pt ω : ℝ}, pt ∈ Set.Icc (-s) s → ω ∈ Set.Icc 0 r →
      ‖tensorProd f ω (pt + ω) - dualApproxSum σ β h N H samples pt ω‖ ≤ δ := fun hpt hω ↦
    dualApproxSum_grid_error_le hσ hs hh hL_pos hδ_pos hqual hc_L hf hh_inv' hH' hN_base hN' hη'
      hpt hω
  have hδ_half_γ2 : δ ≤ γ ^ 2 / 2 := by
    have hsqrt8_gt : (2 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt zero_le_two).mpr (by norm_num)
    exact hδ_le_ε.trans ((hε_hi.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (sq_nonneg γ) zero_lt_two (by linarith)))
  have hcondP : SatisfiesCondP f p γ := by
    refine ⟨hJ2, hp_mono, hγ, fun j ↦ ?_⟩
    have herr0 := hgrid (hp_mem j) ⟨le_rfl, hr.le⟩
    rw [add_zero, tensorProd_zero, dualApproxSum_zero_eq_approxConstant hσ hβ h N H samples (p j),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at herr0
    have hFj : 3 / 2 * γ ^ 2 ≤ approxConstant σ β h N H samples (p j) := hF_ge j
    have hsq : γ ^ 2 ≤ ‖f (p j)‖ ^ 2 := by linarith [(abs_le.mp herr0).1, hδ_half_γ2]
    nlinarith [sq_nonneg (‖f (p j)‖ - γ), norm_nonneg (f (p j))]
  have hIp_ne : I_p.Nonempty := ⟨p ⟨0, by omega⟩, le_rfl, hp_mono.monotone (Nat.zero_le _)⟩
  have hNf_le_L : linfNormOn I_p f ≤ L_bd := linfNormOn_le hIp_ne fun t _ ↦ hf_L t
  have hNf_pos : 0 < linfNormOn I_p f :=
    lt_of_lt_of_le hγ ((hcondP.2.2.2 ⟨0, by omega⟩).trans
      (norm_le_linfNormOn ⟨L_bd, by rintro _ ⟨⟨t, _⟩, rfl⟩; exact hf_L t⟩
        ⟨le_rfl, hp_mono.monotone (Nat.zero_le _)⟩))
  have hε_hi_Ip : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * linfNormOn I_p f)) :=
    hε_hi.trans (min_le_min_left _
      (div_le_div_of_nonneg_left (pow_nonneg hγ.le 3) (by positivity) (by linarith)))
  have hE_δ : ∀ (j : ℕ) (hj : j + 1 < J), ∀ ω ∈ Set.Icc 0 (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩),
      approxErrorTerm σ β h N H samples f (p ⟨j, by omega⟩) ω ≤ δ := fun j hj ω hω ↦ by
    have hcj_pos : 0 < approxConstant σ β h N H samples (p ⟨j, by omega⟩) :=
      lt_of_lt_of_le (by positivity) (hF_ge ⟨j, by omega⟩)
    rw [approxErrorTerm_eq_of_pos hσ hβ h N H samples f hcj_pos ω]
    exact hgrid (hp_mem ⟨j, by omega⟩) ⟨hω.1, hω.2.trans (hp_mesh j hj)⟩
  obtain ⟨_, _, _, ⟨τ, hτ_norm, hτ_sup, _⟩, hinf_sup⟩ :=
    thm_abstract_bound_interval ⟨L_bd, hf_L⟩ hcondP hδ_pos (hδ_le_ε.trans hε_hi_Ip) hE_δ
  have hcancel : 32 * ((J - 1 : ℕ) : ℝ) * (max 1 (linfNormOn I_p f ^ 2) / min γ (γ ^ 5)) *
      (δ + δ ^ 2) ≤ 32 * (max 1 (L_bd ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by
    have hprod : ((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2) ≤ ε + ε ^ 2 := by
      have h1 : ((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2) ≤ B * (δ + δ ^ 2) :=
        mul_le_mul_of_nonneg_right hJ_le_B (by positivity)
      have heq : B * (δ + δ ^ 2) = ε + ε ^ 2 / B := by
        dsimp only [δ]; field_simp [hB_pos.ne']
      linarith [div_le_self (sq_nonneg ε) hB_ge1]
    have hmax_le : max 1 (linfNormOn I_p f ^ 2) ≤ max 1 (L_bd ^ 2) :=
      max_le_max_left 1 (pow_le_pow_left₀ (linfNormOn_nonneg _ _) hNf_le_L 2)
    have hG5 : 0 < min γ (γ ^ 5) := lt_min hγ (pow_pos hγ 5)
    calc 32 * ((J - 1 : ℕ) : ℝ) * (max 1 (linfNormOn I_p f ^ 2) / min γ (γ ^ 5)) * (δ + δ ^ 2)
        = 32 * (max 1 (linfNormOn I_p f ^ 2) / min γ (γ ^ 5)) *
            (((J - 1 : ℕ) : ℝ) * (δ + δ ^ 2)) := by ring
      _ ≤ 32 * (max 1 (L_bd ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmax_le hG5.le)
            (by norm_num)) hprod (by positivity) (by positivity)
  exact ⟨hcondP, ⟨τ, hτ_norm, hτ_sup.trans hcancel⟩, hinf_sup.trans hcancel⟩

/-- Unconditional numerical sampling bound: replacing the factor $\frac{4s}{r}$ in the grid-density
and noise bounds by $B = \frac{4s}{r} + 1$ ensures both Condition **(P)** (with parameter
$\gamma$) for the detected partition $p_0 < \dots < p_{J-1}$ and the quotient-distance $L^\infty$
error bound on $[p_0, p_{J-1}]$ for `algoOutput` unconditionally for all $r, \gamma, s > 0$ and all
partition sizes $J \ge 2$ (even or odd). -/
theorem thm_numerical_sampling_repaired {σ β r γ s ε h D a b L_bd : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    {η : ℤ → ℤ → ℝ} {N H J : ℕ} {p : Fin J → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hγ : 0 < γ) (hs : 0 < s) (hh : 0 < h)
    (hqual : IsQualitativeErrorBound σ β r D a b)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (hf_L : ∀ t : ℝ, ‖f t‖ ≤ L_bd) (hc_L : ∀ n : ℤ, ‖c n‖ ≤ L_bd)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * L_bd)))
    (hh_inv : σ * Real.log (4 * D * L_bd ^ 2 * (4 * s / r + 1) / ε + 1) ≤ 1 / h)
    (hH : (1 / h) *
      Real.sqrt ((1 / b) * Real.log (4 * D * L_bd ^ 2 * (4 * s / r + 1) / ε)) ≤ (H : ℝ))
    (hN_base : Nat.ceil (2 / β * (s + r / 2)) ≤ N)
    (hN : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * L_bd ^ 2 * (4 * s / r + 1) / ε) ≤ (N : ℝ))
    (hη : noiseOpNorm N H η ≤ ε / (4 * h * D * (4 * s / r + 1)))
    (hdet : IsAlgoDetectedPartition σ β h N H (noisySpectrogram σ β h f η) r (3 / 2 * γ ^ 2) s p) :
    AlgoReconstructsWithin σ β h γ ε L_bd N H η f hdet.1 p :=
  numerical_sampling_core hσ hβ hr hγ hs hh (by linarith [show 0 < 4 * s / r by positivity])
    hqual hf hf_L hc_L hε_pos hε_hi hh_inv hH hN_base hN hη hdet
    (algoDetectedPartition_count_le hr hdet)

/-- Numerical sampling reconstruction under odd $J$ and $r \le 4s$: when $r \le 4s$ and the
detected partition length $J$ is odd, $J - 1 \le \frac{4s}{r}$ holds, yielding both the
Condition **(P)** certificate and the $L^\infty$ error bound with constant
$\frac{16 \mathcal{D} \mathcal{L}^2 s}{\varepsilon r}$ and noise bound
$\|\eta\|_\infty \le \frac{\varepsilon r}{16 h \mathcal{D} s}$. -/
theorem thm_numerical_sampling_odd_J {σ β r γ s ε h D a b L_bd : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ}
    {η : ℤ → ℤ → ℝ} {N H J : ℕ} {p : Fin J → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hγ : 0 < γ) (hs : 0 < s) (hh : 0 < h)
    (hr_le : r ≤ 4 * s) (hodd : Odd J)
    (hqual : IsQualitativeErrorBound σ β r D a b)
    (hf : HasShiftExpansion ⊤ β (gaussianPhi σ) c f)
    (hf_L : ∀ t : ℝ, ‖f t‖ ≤ L_bd) (hc_L : ∀ n : ℤ, ‖c n‖ ≤ L_bd)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * L_bd)))
    (hh_inv : σ * Real.log (16 * D * L_bd ^ 2 * s / (ε * r) + 1) ≤ 1 / h)
    (hH : (1 / h) *
      Real.sqrt ((1 / b) * Real.log (16 * D * L_bd ^ 2 * s / (ε * r))) ≤ (H : ℝ))
    (hN_base : Nat.ceil (2 / β * (s + r / 2)) ≤ N)
    (hN : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (16 * D * L_bd ^ 2 * s / (ε * r)) ≤ (N : ℝ))
    (hη : noiseOpNorm N H η ≤ ε * r / (16 * h * D * s))
    (hdet : IsAlgoDetectedPartition σ β h N H (noisySpectrogram σ β h f η) r (3 / 2 * γ ^ 2) s p) :
    AlgoReconstructsWithin σ β h γ ε L_bd N H η f hdet.1 p := by
  obtain ⟨hD, _, _, _⟩ := (isQualitativeErrorBound_def σ β r D a b).mp hqual
  have hB_ge1 : 1 ≤ 4 * s / r := (one_le_div hr).mpr hr_le
  have harg : 4 * D * L_bd ^ 2 * (4 * s / r) / ε = 16 * D * L_bd ^ 2 * s / (ε * r) := by
    field_simp [hε_pos.ne', hr.ne']; ring
  have hη_eq : ε / (4 * h * D * (4 * s / r)) = ε * r / (16 * h * D * s) := by
    field_simp [hh.ne', hD.ne', hs.ne', hr.ne']; ring
  exact numerical_sampling_core hσ hβ hr hγ hs hh hB_ge1 hqual hf hf_L hc_L hε_pos hε_hi
    (by rwa [harg]) (by rwa [harg]) hN_base (by rwa [harg]) (by rwa [hη_eq]) hdet
    (algoDetectedPartition_count_le_of_odd hr hodd hdet)

end Papers.arxiv_2109_02494
end
