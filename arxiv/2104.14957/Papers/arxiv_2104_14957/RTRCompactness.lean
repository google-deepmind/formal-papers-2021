module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.Boundedness
public import Papers.arxiv_2104_14957.Hessian
public import Papers.arxiv_2104_14957.TCg

/-!
# RTR Trajectory Monotonicity, Coercivity, and Iterate Region Compactness

Establishes the trust-region radius invariants, single-step and multi-step monotone ascent of
$\hat{\mathcal{L}}_{\mathrm{pen}}$ along Algorithm 1 (`IsRTRSequence`), uniform positive spectral
lower bounds keeping covariance iterates inside $\mathbb{P}^{d+1}$, Dirichlet-penalty coercivity
for mixing-weight coordinates $\eta^t \in \mathbb{R}^{K-1}$, and compactness plus Riemannian norm
equivalence on bounded iterate regions (`Chapters/RNTR.tex`, Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2104_14957

open Filter Topology
open scoped Matrix

/-! ### Trust-Region Radius and Monotone Ascent (Algorithm 1) -/

section RTRTrajectory

/-- Along any `IsRTRSequence`, the trust-region radii satisfy `0 < deltaSeq t ≤ p.deltaBar` for
all iterations `t : ℕ`. -/
theorem deltaSeq_pos_of_isRTRSequence {d K m : ℕ} {p : RTRParams}
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq) :
    ∀ t : ℕ, 0 < deltaSeq t ∧ deltaSeq t ≤ p.deltaBar := by
  rcases hrtr with ⟨_, h0, hstep⟩
  have hdeltaBar_pos : 0 < p.deltaBar := lt_of_lt_of_le p.hdelta0 p.hdelta0_le
  intro t
  induction t with
  | zero =>
    rw [h0]
    exact ⟨p.hdelta0, p.hdelta0_le⟩
  | succ k ih =>
    rcases hstep k with ⟨_, _, _, _, hdelta_eq, _⟩
    rw [hdelta_eq]
    split_ifs <;> first
      | exact ih
      | exact ⟨mul_pos p.htau1_pos ih.1, by nlinarith [p.htau1_le, ih.1, ih.2]⟩
      | exact ⟨lt_min (mul_pos (by linarith [p.htau2_gt_one]) ih.1) hdeltaBar_pos,
          min_le_right _ _⟩

/-- Single-step monotone ascent $\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t) \le
\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^{t+1})$ along any `IsRTRSequence`. -/
theorem penalizedLogLik_step_le_of_isRTRSequence {d K m : ℕ} {p : RTRParams}
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq) (t : ℕ) :
    penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) ≤
      penalizedLogLik ρ β ζ Ψ x (SSeq (t + 1)) (ηSeq (t + 1)) := by
  have hdelta := (deltaSeq_pos_of_isRTRSequence hrtr t).1
  rcases hrtr with ⟨hcCauchy, _, hstep⟩
  rcases hstep t with ⟨_, _, _, hcauchy, _, hnext_eq⟩
  set g := riemGradPenalized ρ β ζ Ψ x (SSeq t) (ηSeq t)
  set negGS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -g.1 l
  set negGη : Fin (K - 1) → ℝ := fun r ↦ -g.2 r
  set h := riemHessPenalized β ζ Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
  set negHS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun l ↦ -h.1 l
  set negHη : Fin (K - 1) → ℝ := fun r ↦ -h.2 r
  set fCur := -penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t)
  set ms := rtrQuadModel fCur (SSeq t) negGS negHS (sSSeq t) negGη negHη (sηSeq t)
  set predRed := fCur - ms
  set nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
  set fNext := -penalizedLogLik ρ β ζ Ψ x nextCand.1 nextCand.2
  set rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
  have hpred_nonneg : 0 ≤ predRed := by
    have hnorm_nonneg : 0 ≤ riemNorm (SSeq t) negGS negGη := Real.sqrt_nonneg _
    have hhNorm_pos : 0 < riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) + 1 := by
      linarith [riemHessOpNorm_nonneg β ζ Ψ x (SSeq t) (ηSeq t)]
    have hmin_nonneg : 0 ≤ min (deltaSeq t)
        (riemNorm (SSeq t) negGS negGη /
          (riemHessOpNorm β ζ Ψ x (SSeq t) (ηSeq t) + 1)) :=
      le_min hdelta.le (div_nonneg hnorm_nonneg hhNorm_pos.le)
    exact le_trans (mul_nonneg (mul_nonneg hcCauchy.le hnorm_nonneg) hmin_nonneg) hcauchy
  by_cases hacc : p.rhoPrime < rhoT
  · have hrhoT_pos : 0 < rhoT := lt_trans p.hrhoPrime_pos hacc
    have hpred_ne : predRed ≠ 0 := by
      intro h0
      simp only [rhoT, h0, ↓reduceIte, lt_self_iff_false] at hrhoT_pos
    have hpred_pos : 0 < predRed := lt_of_le_of_ne hpred_nonneg (Ne.symm hpred_ne)
    have hdiv_pos : 0 < (fCur - fNext) / predRed := by
      simpa only [rhoT, hpred_ne, ↓reduceIte] using hrhoT_pos
    have hf_lt : fNext < fCur := sub_pos.mp ((div_pos_iff_of_pos_right hpred_pos).mp hdiv_pos)
    have hS_next : SSeq (t + 1) = nextCand.1 := by
      have := congrArg Prod.fst hnext_eq
      simpa only [hacc, ↓reduceIte] using this
    have hη_next : ηSeq (t + 1) = nextCand.2 := by
      have := congrArg Prod.snd hnext_eq
      simpa only [hacc, ↓reduceIte] using this
    rw [hS_next, hη_next]
    dsimp only [fCur, fNext] at hf_lt
    linarith
  · have hS_next : SSeq (t + 1) = SSeq t := by
      have := congrArg Prod.fst hnext_eq
      simpa only [hacc, ↓reduceIte] using this
    have hη_next : ηSeq (t + 1) = ηSeq t := by
      have := congrArg Prod.snd hnext_eq
      simpa only [hacc, ↓reduceIte] using this
    rw [hS_next, hη_next]

/-- Monotone ascent $\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^0) \le
\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t)$ for all `t : ℕ` (`Chapters/RNTR.tex`, eq. (12)). -/
theorem penalizedLogLik_mono_of_isRTRSequence {d K m : ℕ} {p : RTRParams}
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq) (t : ℕ) :
    penalizedLogLik ρ β ζ Ψ x (SSeq 0) (ηSeq 0) ≤
      penalizedLogLik ρ β ζ Ψ x (SSeq t) (ηSeq t) := by
  induction t with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (penalizedLogLik_step_le_of_isRTRSequence hrtr k)

/-- Multi-step monotone ascent $\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^a) \le
\hat{\mathcal{L}}_{\mathrm{pen}}(\theta^b)$ for `a ≤ b`. -/
theorem penalizedLogLik_mono_of_le_of_isRTRSequence {d K m : ℕ} {p : RTRParams}
    {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq)
    {a b : ℕ} (hab : a ≤ b) :
    penalizedLogLik ρ β ζ Ψ x (SSeq a) (ηSeq a) ≤
      penalizedLogLik ρ β ζ Ψ x (SSeq b) (ηSeq b) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans ih (penalizedLogLik_step_le_of_isRTRSequence hrtr k)

end RTRTrajectory

/-! ### Interior Spectral Bound and Softmax Coercivity -/

section InteriorAndCoercivity

private lemma exists_const_subseq_fin {K : ℕ} (f : ℕ → Fin K) :
    ∃ (j₀ : Fin K) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n : ℕ, f (φ n) = j₀ := by
  have hex : ∃ j₀ : Fin K, { n : ℕ | f n = j₀ }.Infinite := by
    by_contra hall
    have hfin : ∀ j : Fin K, { n : ℕ | f n = j }.Finite := fun j ↦
      Set.not_infinite.mp fun hinf ↦ hall ⟨j, hinf⟩
    have huniv : (Set.univ : Set ℕ) = ⋃ j : Fin K, { n : ℕ | f n = j } := by
      ext n; simp
    have hfin_univ : (Set.univ : Set ℕ).Finite := huniv ▸ Set.finite_iUnion hfin
    exact Set.infinite_univ hfin_univ
  obtain ⟨j₀, hj₀⟩ := hex
  choose n₀ hn₀ using hj₀.nonempty
  have hnext : ∀ m : ℕ, ∃ n > m, f n = j₀ := fun m ↦
    let ⟨n, hn, hm⟩ := hj₀.exists_gt m; ⟨n, hm, hn⟩
  let φ : ℕ → ℕ := Nat.rec n₀ (fun _ prev ↦ Classical.choose (hnext prev))
  refine ⟨j₀, φ, strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hnext (φ k))).1, ?_⟩
  intro n
  induction n with
  | zero => exact hn₀
  | succ k _ => exact (Classical.choose_spec (hnext (φ k))).2

/-- Interior spectral lower bound (`Chapters/RNTR.tex`, eq. (13)): along any RTR sequence for
$\hat{\mathcal{L}}_{\mathrm{pen}}$ with $K \ge 1$, $\Psi \succ 0$, $\rho, \beta > 0$, $\zeta \ge 0$,
there exists $C_l > 0$ such that $C_l \le \lambda_{\min}(S_j^t)$ for all $t \in \mathbb{N}$ and
$j \in \{1, \dots, K\}$. -/
theorem exists_minEigenvalue_lower_bound_of_isRTRSequence {d K m : ℕ} (hK : 1 ≤ K)
    {p : RTRParams} {ρ β ζ : ℝ} {Ψ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hΨ : Ψ.PosDef) (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 ≤ ζ)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {cCauchy : ℝ}
    {SSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ηSeq : ℕ → Fin (K - 1) → ℝ} {deltaSeq : ℕ → ℝ}
    {sSSeq : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {sηSeq : ℕ → Fin (K - 1) → ℝ}
    (hrtr : IsRTRSequence p ρ β ζ Ψ x cCauchy SSeq ηSeq deltaSeq sSSeq sηSeq) :
    ∃ C_l : ℝ, 0 < C_l ∧
      ∀ (t : ℕ) (j : Fin K),
        C_l ≤ Finset.univ.inf' Finset.univ_nonempty
          ((hrtr.2.2 t).1 j).isHermitian.eigenvalues := by
  have hS : ∀ t, IsReformulatedParam (SSeq t) := fun t ↦ (hrtr.2.2 t).1
  by_contra hno
  have hex : ∀ n : ℕ, ∃ (t : ℕ) (j : Fin K),
      Finset.univ.inf' Finset.univ_nonempty ((hS t j).isHermitian.eigenvalues) <
        1 / ((n : ℝ) + 1) := by
    intro n
    have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hall
    apply hno
    refine ⟨1 / ((n : ℝ) + 1), hc, fun t j ↦ ?_⟩
    by_contra hlt
    exact hall ⟨t, j, not_le.mp hlt⟩
  choose tSeq jSeq hltSeq using hex
  obtain ⟨j₀, φ, hφ_mono, hjφ⟩ := exists_const_subseq_fin jSeq
  let SSub : ℕ → Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun n ↦ SSeq (tSeq (φ n))
  let ηSub : ℕ → Fin (K - 1) → ℝ := fun n ↦ ηSeq (tSeq (φ n))
  have hSSub : ∀ n, IsReformulatedParam (SSub n) := fun n ↦ hS (tSeq (φ n))
  have heig_tendsto :
      Tendsto
        (fun n ↦ Finset.univ.inf' Finset.univ_nonempty
          ((hSSub n j₀).isHermitian.eigenvalues)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · exact le_of_lt ((Finset.lt_inf'_iff _).mpr fun i _ ↦
        (hSSub n j₀).eigenvalues_pos i)
    · have h1 := hltSeq (φ n)
      rw [hjφ n] at h1
      have h2 : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        have hle : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le n)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact le_trans h1.le h2
  have hatBot := tendsto_penalizedLogLik_atBot_of_minEigenvalue_tendsto_zero
    hK hΨ hρ hβ hζ x ηSub hSSub ⟨j₀, heig_tendsto⟩
  have hev := (tendsto_atBot.mp hatBot) (penalizedLogLik ρ β ζ Ψ x (SSeq 0) (ηSeq 0) - 1)
  obtain ⟨n, hn⟩ := hev.exists
  have hmono := penalizedLogLik_mono_of_isRTRSequence hrtr (tSeq (φ n))
  dsimp only [SSub, ηSub] at hn
  linarith

/-- Uniform box bound on $\eta \in \mathbb{R}^{K-1}$ whenever every softmax mixing weight
satisfies $\alpha_j(\eta) > \epsilon > 0$ (`Chapters/RNTR.tex`, eq. (10)). -/
theorem abs_eta_le_of_softmaxWeight_gt {K : ℕ} [NeZero K]
    {η : Fin (K - 1) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hα : ∀ j : Fin K, ε < softmaxWeight η j) :
    ∀ r : Fin (K - 1), |η r| ≤ |Real.log ε| := by
  intro r
  have hK2 : 2 ≤ K := by have := r.pos; omega
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  let rIdx : Fin K := ⟨r.1, by omega⟩
  have hlast_val : fullEta η lastIdx = 0 := by
    simp [fullEta_def, lastIdx]
  have hr_val : fullEta η rIdx = η r := by
    simp only [fullEta_def, rIdx]
    split_ifs with h
    · rfl
    · omega
  set Z : ℝ := ∑ k : Fin K, Real.exp (fullEta η k)
  have hZ_pos : 0 < Z := sum_exp_fullEta_pos η
  have hZ_ge_one : 1 ≤ Z := by
    have hmem : lastIdx ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
    have hle := Finset.single_le_sum (fun k _ ↦ (Real.exp_pos (fullEta η k)).le) hmem
    rw [hlast_val, Real.exp_zero] at hle
    exact hle
  have hα_last := hα lastIdx
  simp only [softmaxWeight_def, hlast_val, Real.exp_zero] at hα_last
  have hZ_lt_inv : Z < ε⁻¹ := by
    rw [one_div, lt_inv_comm₀ hε hZ_pos] at hα_last
    exact hα_last
  have hα_r := hα rIdx
  simp only [softmaxWeight_def, hr_val] at hα_r
  have hexp_lt : Real.exp (η r) < ε⁻¹ := by
    have h1 : Real.exp (η r) ≤ Z := by
      have hle := Finset.single_le_sum (fun k _ ↦ (Real.exp_pos (fullEta η k)).le)
        (Finset.mem_univ rIdx)
      rwa [hr_val] at hle
    exact lt_of_le_of_lt h1 hZ_lt_inv
  have hexp_gt : ε < Real.exp (η r) := by
    rw [lt_div_iff₀ hZ_pos] at hα_r
    nlinarith
  have hη_lt : η r < -Real.log ε := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp, Real.log_inv] at h
  have hη_gt : Real.log ε < η r := by
    have h := Real.log_lt_log hε hexp_gt
    rwa [Real.log_exp] at h
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log ε), hη_gt]
  · linarith [neg_abs_le (Real.log ε), hη_lt]

/-- Coercivity of the Dirichlet mixing-weight penalty $\varphi(\eta^{(n)}, \zeta) \to -\infty$
when at least one component weight $\alpha_{j_0}(\eta^{(n)}) \to 0$
(`Chapters/RNTR.tex`, eqs. (15)–(18)). -/
theorem tendsto_weightPenalty_atBot_of_softmaxWeight_tendsto_zero {K : ℕ} (hK : 1 ≤ K)
    {ζ : ℝ} (hζ : 0 < ζ) {ηSeq : ℕ → Fin (K - 1) → ℝ}
    (hα : ∃ j₀ : Fin K, Tendsto (fun n ↦ softmaxWeight (ηSeq n) j₀) atTop (𝓝 0)) :
    Tendsto (fun n ↦ weightPenalty ζ (ηSeq n)) atTop atBot := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨j₀, hj₀⟩ := hα
  have hpos : ∀ n, 0 < softmaxWeight (ηSeq n) j₀ := fun n ↦ softmaxWeight_pos (ηSeq n) j₀
  have hgt : Tendsto (fun n ↦ softmaxWeight (ηSeq n) j₀) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hj₀, Filter.Eventually.of_forall hpos⟩
  have hlog_atBot : Tendsto (fun n ↦ Real.log (softmaxWeight (ηSeq n) j₀)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hgt
  have hscaled : Tendsto (fun n ↦ ζ * Real.log (softmaxWeight (ηSeq n) j₀)) atTop atBot :=
    Filter.Tendsto.const_mul_atBot hζ hlog_atBot
  refine tendsto_atBot_mono (fun n ↦ ?_) hscaled
  have hsum_pos : 0 < ∑ k : Fin K, Real.exp (fullEta (ηSeq n) k) := sum_exp_fullEta_pos (ηSeq n)
  have hlog_sum :
      ∑ j : Fin K, Real.log (softmaxWeight (ηSeq n) j) =
      ∑ j : Fin K, fullEta (ηSeq n) j -
        (K : ℝ) * Real.log (∑ k : Fin K, Real.exp (fullEta (ηSeq n) k)) := by
    have hterm : ∀ j : Fin K,
        Real.log (softmaxWeight (ηSeq n) j) =
          fullEta (ηSeq n) j - Real.log (∑ k : Fin K, Real.exp (fullEta (ηSeq n) k)) := fun j ↦ by
      simp only [softmaxWeight_def]
      rw [Real.log_div (Real.exp_ne_zero _) hsum_pos.ne', Real.log_exp]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum_le : ∑ j : Fin K, Real.log (softmaxWeight (ηSeq n) j) ≤
      Real.log (softmaxWeight (ηSeq n) j₀) := by
    have hnonpos : ∀ j : Fin K, Real.log (softmaxWeight (ηSeq n) j) ≤ 0 := fun j ↦
      Real.log_nonpos (softmaxWeight_pos (ηSeq n) j).le (by
        rw [← sum_softmaxWeight_eq_one (ηSeq n)]
        exact Finset.single_le_sum (fun k _ ↦ (softmaxWeight_pos (ηSeq n) k).le)
          (Finset.mem_univ j))
    have hneg : -Real.log (softmaxWeight (ηSeq n) j₀) ≤
        ∑ j : Fin K, -Real.log (softmaxWeight (ηSeq n) j) :=
      Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (hnonpos j)) (Finset.mem_univ j₀)
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  simp only [weightPenalty_def]
  rw [← hlog_sum]
  exact mul_le_mul_of_nonneg_left hsum_le hζ.le

end InteriorAndCoercivity

/-! ### Compactness and Norm Equivalence on Bounded Iterate Regions -/

section CompactRegion

open scoped Matrix.Norms.Operator

/-- Spectral lower bound characterization for positive-definite real matrices:
$c \le \lambda_{\min}(S) \iff \forall v \in \mathbb{R}^n,\; c (v \cdot v) \le v \cdot (S v)$. -/
theorem minEigenvalue_ge_iff_quadratic_ge {n : ℕ} [NeZero n]
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (c : ℝ) :
    c ≤ Finset.univ.inf' Finset.univ_nonempty hS.isHermitian.eigenvalues ↔
      ∀ v : Fin n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v) := by
  set U : Matrix (Fin n) (Fin n) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set ev : Fin n → ℝ := hS.isHermitian.eigenvalues
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU_tr : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec : S = (U * Matrix.diagonal ev) * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hS.isHermitian.spectral_theorem
  have hquad : ∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = ∑ i : Fin n, ev i * ((star U *ᵥ v) i) ^ 2 := by
    intro v
    set w : Fin n → ℝ := star U *ᵥ v
    calc v ⬝ᵥ (S *ᵥ v)
        = v ⬝ᵥ (((U * Matrix.diagonal ev) * star U) *ᵥ v) := by rw [hspec]
      _ = v ⬝ᵥ ((U * Matrix.diagonal ev) *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal ev *ᵥ w)) := by rw [← Matrix.mulVec_mulVec]
      _ = (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal ev *ᵥ w) := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = w ⬝ᵥ (Matrix.diagonal ev *ᵥ w) := by rw [hU_tr]
      _ = ∑ i : Fin n, ev i * (w i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_sq : ∀ v : Fin n → ℝ, v ⬝ᵥ v = ∑ i : Fin n, ((star U *ᵥ v) i) ^ 2 := by
    intro v
    set w : Fin n → ℝ := star U *ᵥ v
    calc v ⬝ᵥ v = ((U * star U) *ᵥ v) ⬝ᵥ v := by rw [hU_mul_star, Matrix.one_mulVec]
      _ = (U *ᵥ w) ⬝ᵥ v := by rw [← Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ (U *ᵥ w) := dotProduct_comm _ _
      _ = (Uᵀ *ᵥ v) ⬝ᵥ w := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = w ⬝ᵥ w := by rw [hU_tr]
      _ = ∑ i : Fin n, (w i) ^ 2 := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro hc v
    rw [hquad v, hnorm_sq v, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (le_trans hc (Finset.inf'_le _ (Finset.mem_univ i)))
        (sq_nonneg _)
  · intro hquad_ge
    refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
    let ei : Fin n → ℝ := Pi.single i 1
    let vi : Fin n → ℝ := U *ᵥ ei
    have hwi : star U *ᵥ vi = ei := by
      simp only [vi, Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec]
    have hvi_norm : vi ⬝ᵥ vi = 1 := by
      rw [hnorm_sq vi, hwi]
      simp [ei, Pi.single_apply]
    have hvi_quad : vi ⬝ᵥ (S *ᵥ vi) = ev i := by
      rw [hquad vi, hwi]
      simp [ei, Pi.single_apply]
    have h := hquad_ge vi
    rw [hvi_norm, hvi_quad, mul_one] at h
    exact h

/-- Closed and bounded region of $(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ defined by
spectral lower bound $C_l$, norm upper bound $B_S$, and mixing-coordinate box bound $B_\eta$. -/
def rtrIterateRegion (d K : ℕ) (C_l B_S B_η : ℝ) :
    Set ((Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)) :=
  { θ | (∀ j : Fin K, (θ.1 j).IsSymm) ∧
        (∀ (j : Fin K) (v : Fin (d + 1) → ℝ), C_l * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((θ.1 j) *ᵥ v)) ∧
        (∀ j : Fin K, ‖θ.1 j‖ ≤ B_S) ∧
        (∀ r : Fin (K - 1), |θ.2 r| ≤ B_η) }

/-- Every point in `rtrIterateRegion d K C_l B_S B_η` with `0 < C_l` satisfies
`IsReformulatedParam θ.1`. -/
theorem isReformulatedParam_of_mem_rtrIterateRegion {d K : ℕ} {C_l B_S B_η : ℝ}
    (hCl : 0 < C_l)
    {θ : (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)}
    (hθ : θ ∈ rtrIterateRegion d K C_l B_S B_η) :
    IsReformulatedParam θ.1 := by
  rw [rtrIterateRegion, Set.mem_ofPred_eq] at hθ
  rcases hθ with ⟨hsymm, hquad, _, _⟩
  intro j
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm j, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  have hvv_pos : 0 < v ⬝ᵥ v := by
    simp only [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact lt_of_lt_of_le (mul_pos hCl hvv_pos) (hquad j v)

/-- `rtrIterateRegion d K C_l B_S B_η` is compact in the finite-dimensional product normed space. -/
theorem isCompact_rtrIterateRegion (d K : ℕ) (C_l B_S B_η : ℝ) :
    IsCompact (rtrIterateRegion d K C_l B_S B_η) := by
  let Ω := (Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) × (Fin (K - 1) → ℝ)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed (⋂ j : Fin K, { θ : Ω | (θ.1 j).IsSymm }) := by
      refine isClosed_iInter fun j ↦ ?_
      exact isClosed_eq
        (Continuous.matrix_transpose ((continuous_apply j).comp continuous_fst))
        ((continuous_apply j).comp continuous_fst)
    have h2 : IsClosed (⋂ j : Fin K, ⋂ v : Fin (d + 1) → ℝ,
        { θ : Ω | C_l * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((θ.1 j) *ᵥ v) }) := by
      refine isClosed_iInter fun j ↦ isClosed_iInter fun v ↦ ?_
      have hsum_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Ω → ℝ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
        intro ι _ s f hf
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have h1 := hf a (Finset.mem_insert_self a s)
          have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
          have hadd : Continuous (fun θ ↦ f a θ + ∑ i ∈ s, f i θ) := h1.add h2
          simpa only [Finset.sum_insert ha] using hadd
      have hcont : Continuous (fun θ : Ω ↦ v ⬝ᵥ ((θ.1 j) *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        refine hsum_cont Finset.univ _ fun a _ ↦ Continuous.mul continuous_const ?_
        refine hsum_cont Finset.univ _ fun b _ ↦ Continuous.mul ?_ continuous_const
        exact (continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_apply j).comp continuous_fst))
      exact isClosed_le continuous_const hcont
    have h3 : IsClosed (⋂ j : Fin K, { θ : Ω | ‖θ.1 j‖ ≤ B_S }) := by
      refine isClosed_iInter fun j ↦ ?_
      exact isClosed_le ((continuous_apply j).comp continuous_fst).norm continuous_const
    have h4 : IsClosed (⋂ r : Fin (K - 1), { θ : Ω | |θ.2 r| ≤ B_η }) := by
      refine isClosed_iInter fun r ↦ ?_
      exact isClosed_le ((continuous_apply r).comp continuous_snd).abs continuous_const
    have heq : rtrIterateRegion d K C_l B_S B_η =
        ((⋂ j : Fin K, { θ : Ω | (θ.1 j).IsSymm }) ∩
          (⋂ j : Fin K, ⋂ v : Fin (d + 1) → ℝ,
            { θ : Ω | C_l * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((θ.1 j) *ᵥ v) })) ∩
        (⋂ j : Fin K, { θ : Ω | ‖θ.1 j‖ ≤ B_S }) ∩
        (⋂ r : Fin (K - 1), { θ : Ω | |θ.2 r| ≤ B_η }) := by
      ext θ
      simp only [rtrIterateRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [heq]
    exact ((h1.inter h2).inter h3).inter h4
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨max (max B_S 0) (max B_η 0), fun θ hθ ↦ ?_⟩
    rw [rtrIterateRegion, Set.mem_ofPred_eq] at hθ
    rcases hθ with ⟨_, _, hS_le, hη_le⟩
    rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (le_max_right _ _))]
      intro j
      exact le_trans (hS_le j) (le_max_of_le_left (le_max_left _ _))
    · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_right (le_max_right _ _))]
      intro r
      rw [Real.norm_eq_abs]
      exact le_trans (hη_le r) (le_max_of_le_right (le_max_left _ _))

/-- Spectral sandwich between the affine-invariant inner product
$\mathrm{tr}(S^{-1} A S^{-1} A)$ and the Frobenius norm squared $\sum_{a,b} A_{ab}^2$
for symmetric $A$ and $S \succ 0$ with eigenvalues in $[C_l, B_{\mathrm{eig}}]$. -/
theorem spdInner_frobenius_sandwich {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {C_l B_eig : ℝ}
    (hCl_pos : 0 < C_l) (hBeig_pos : 0 < B_eig)
    (hCl_le : ∀ i : Fin n, C_l ≤ hS.isHermitian.eigenvalues i)
    (hBeig_ge : ∀ i : Fin n, hS.isHermitian.eigenvalues i ≤ B_eig)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    B_eig⁻¹ ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 ≤ spdInner S A A ∧
      spdInner S A A ≤ C_l⁻¹ ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set ev : Fin n → ℝ := hS.isHermitian.eigenvalues
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU_tr : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hstar_tr : (star U)ᵀ = U := by
    rw [← hU_tr, Matrix.transpose_transpose]
  have hspec : S = (U * Matrix.diagonal ev) * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hS.isHermitian.spectral_theorem
  have hSinv : S⁻¹ = (U * Matrix.diagonal (fun i ↦ (ev i)⁻¹)) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hspec]
    have hdiag : Matrix.diagonal ev * Matrix.diagonal (fun i ↦ (ev i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact mul_inv_cancel₀ (hS.eigenvalues_pos i).ne'
      · rfl
    calc ((U * Matrix.diagonal ev) * star U) *
          ((U * Matrix.diagonal (fun i ↦ (ev i)⁻¹)) * star U)
        = U * (Matrix.diagonal ev * (star U * U) * Matrix.diagonal (fun i ↦ (ev i)⁻¹)) *
            star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ev * Matrix.diagonal (fun i ↦ (ev i)⁻¹)) * star U := by
          rw [hU_star_mul, Matrix.mul_one]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hU_mul_star]
  set W : Matrix (Fin n) (Fin n) ℝ := star U * A * U
  have hW_symm : Wᵀ = W := by
    simp only [W, Matrix.transpose_mul, hA.eq, hU_tr, hstar_tr, Matrix.mul_assoc]
  have hspd_eq : spdInner S A A =
      ∑ a : Fin n, ∑ b : Fin n, (ev a)⁻¹ * (ev b)⁻¹ * (W a b) ^ 2 := by
    have htr : spdInner S A A =
        (Matrix.diagonal (fun i ↦ (ev i)⁻¹) * W *
          Matrix.diagonal (fun i ↦ (ev i)⁻¹) * W).trace := by
      simp only [spdInner_def, hSinv, W]
      calc (((U * Matrix.diagonal (fun i ↦ (ev i)⁻¹)) * star U) * A *
              ((U * Matrix.diagonal (fun i ↦ (ev i)⁻¹)) * star U) * A).trace
          = ((U * (Matrix.diagonal (fun i ↦ (ev i)⁻¹) * (star U * A * U) *
              Matrix.diagonal (fun i ↦ (ev i)⁻¹) * (star U * A)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i ↦ (ev i)⁻¹) * (star U * A * U) *
              Matrix.diagonal (fun i ↦ (ev i)⁻¹) * (star U * A)) * U).trace :=
            Matrix.trace_mul_comm U _
        _ = (Matrix.diagonal (fun i ↦ (ev i)⁻¹) * (star U * A * U) *
              Matrix.diagonal (fun i ↦ (ev i)⁻¹) * (star U * A * U)).trace := by
            simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, Finset.sum_ite_eq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hWba : W b a = W a b := congrFun (congrFun hW_symm a) b
    rw [hWba]
    ring
  have hfrob_eq : ∑ a : Fin n, ∑ b : Fin n, (W a b) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 := by
    have htrW : (Wᵀ * W).trace = ∑ a : Fin n, ∑ b : Fin n, (W a b) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hWba : W b a = W a b := congrFun (congrFun hW_symm a) b
      rw [hWba]; ring
    have htrA : (Aᵀ * A).trace = ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hAba : A b a = A a b := congrFun (congrFun hA.eq a) b
      rw [hAba]; ring
    rw [← htrW, ← htrA]
    calc (Wᵀ * W).trace = (W * W).trace := by rw [hW_symm]
      _ = ((star U * A * U) * (star U * A * U)).trace := rfl
      _ = ((star U * A * (U * star U) * A) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (star U * A * (U * star U) * A)).trace := Matrix.trace_mul_comm _ U
      _ = ((U * star U) * A * (U * star U) * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A * A).trace := by rw [hU_mul_star, Matrix.one_mul, Matrix.mul_one]
      _ = (Aᵀ * A).trace := by rw [hA.eq]
  rw [hspd_eq, ← hfrob_eq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun a _ ↦ ?_, Finset.sum_le_sum fun a _ ↦ ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have ha : B_eig⁻¹ ≤ (ev a)⁻¹ := inv_anti₀ (hS.eigenvalues_pos a) (hBeig_ge a)
    have hb : B_eig⁻¹ ≤ (ev b)⁻¹ := inv_anti₀ (hS.eigenvalues_pos b) (hBeig_ge b)
    have hprod : B_eig⁻¹ ^ 2 ≤ (ev a)⁻¹ * (ev b)⁻¹ := by
      nlinarith [inv_nonneg.mpr hBeig_pos.le]
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have ha : (ev a)⁻¹ ≤ C_l⁻¹ := inv_anti₀ hCl_pos (hCl_le a)
    have hb : (ev b)⁻¹ ≤ C_l⁻¹ := inv_anti₀ hCl_pos (hCl_le b)
    have hprod : (ev a)⁻¹ * (ev b)⁻¹ ≤ C_l⁻¹ ^ 2 := by
      nlinarith [inv_nonneg.mpr (hS.eigenvalues_pos a).le, inv_nonneg.mpr (hS.eigenvalues_pos b).le]
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)

/-- Uniform norm equivalence between the Riemannian tangent norm `riemNorm θ.1 ξS ξη` and the
ambient product norm `‖(ξS, ξη)‖` on `rtrIterateRegion d K C_l B_S B_η`. -/
theorem norm_equiv_on_rtrIterateRegion {d K : ℕ} (hK : 1 ≤ K)
    {C_l B_S B_η : ℝ} (hCl_pos : 0 < C_l) :
    ∃ (c_n C_n : ℝ), 0 < c_n ∧ 0 < C_n ∧
      ∀ θ ∈ rtrIterateRegion d K C_l B_S B_η,
        ∀ (ξS : Fin K → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ξη : Fin (K - 1) → ℝ),
          IsTangentVec ξS →
          c_n * ‖(ξS, ξη)‖ ≤ riemNorm θ.1 ξS ξη ∧ riemNorm θ.1 ξS ξη ≤ C_n * ‖(ξS, ξη)‖ := by
  have : NeZero K := ⟨by omega⟩
  set B_eig : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * max B_S 0 + 1
  have hBeig_pos : 0 < B_eig := by positivity
  let c₀ : ℝ := min (B_eig⁻¹ / ((d + 1 : ℕ) : ℝ)) 1
  let C₀ : ℝ := C_l⁻¹ * ((d + 1 : ℕ) : ℝ) * (K : ℝ) + (K : ℝ) + 1
  refine ⟨c₀, C₀, lt_min (div_pos (inv_pos.mpr hBeig_pos) (by positivity)) zero_lt_one,
    by positivity, ?_⟩
  intro θ hθ ξS ξη hξS
  have hθ_pd : IsReformulatedParam θ.1 := isReformulatedParam_of_mem_rtrIterateRegion hCl_pos hθ
  have hθ_eig_low : ∀ (j : Fin K) (i : Fin (d + 1)),
      C_l ≤ (hθ_pd j).isHermitian.eigenvalues i := fun j i ↦
    le_trans ((minEigenvalue_ge_iff_quadratic_ge (hθ_pd j) C_l).mpr (hθ.2.1 j))
      (Finset.inf'_le _ (Finset.mem_univ i))
  have hθ_eig_high : ∀ (j : Fin K) (i : Fin (d + 1)),
      (hθ_pd j).isHermitian.eigenvalues i ≤ B_eig := by
    intro j i
    let U := ((hθ_pd j).isHermitian.eigenvectorUnitary : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    let vi : Fin (d + 1) → ℝ := U *ᵥ Pi.single i 1
    have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self _
    have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self _
    have hU_tr : Uᵀ = star U := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hspec : θ.1 j = (U * Matrix.diagonal (hθ_pd j).isHermitian.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using (hθ_pd j).isHermitian.spectral_theorem
    have hwi : star U *ᵥ vi = Pi.single i 1 := by
      simp only [vi, Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec]
    have hvi_norm : vi ⬝ᵥ vi = 1 := by
      calc vi ⬝ᵥ vi = ((U * star U) *ᵥ vi) ⬝ᵥ vi := by rw [hU_mul_star, Matrix.one_mulVec]
        _ = (U *ᵥ (star U *ᵥ vi)) ⬝ᵥ vi := by rw [← Matrix.mulVec_mulVec]
        _ = vi ⬝ᵥ (U *ᵥ (star U *ᵥ vi)) := dotProduct_comm _ _
        _ = (star U *ᵥ vi) ⬝ᵥ (star U *ᵥ vi) := by
            rw [← hU_tr, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        _ = 1 := by rw [hwi]; simp
    have hvi_quad : vi ⬝ᵥ ((θ.1 j) *ᵥ vi) = (hθ_pd j).isHermitian.eigenvalues i := by
      have hmul1 : (θ.1 j) *ᵥ vi =
          U *ᵥ (Matrix.diagonal (hθ_pd j).isHermitian.eigenvalues *ᵥ (star U *ᵥ vi)) := by
        conv_lhs => rw [hspec]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc vi ⬝ᵥ ((θ.1 j) *ᵥ vi)
          = vi ⬝ᵥ (U *ᵥ (Matrix.diagonal (hθ_pd j).isHermitian.eigenvalues *ᵥ (star U *ᵥ vi))) := by
            rw [hmul1]
        _ = (star U *ᵥ vi) ⬝ᵥ
              (Matrix.diagonal (hθ_pd j).isHermitian.eigenvalues *ᵥ (star U *ᵥ vi)) := by
            rw [← hU_tr, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        _ = (hθ_pd j).isHermitian.eigenvalues i := by
            rw [hwi]; simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    have hentry_le : ∀ a b : Fin (d + 1), |θ.1 j a b| ≤ max B_S 0 := by
      intro a b
      have hb : ‖θ.1 j‖ ≤ B_S := hθ.2.2.1 j
      have heb : |θ.1 j a b| ≤ ‖θ.1 j *ᵥ Pi.single b 1‖ := by
        have h1 : (θ.1 j *ᵥ Pi.single b (1 : ℝ)) a = θ.1 j a b := by
          simp [Matrix.mulVec]
        rw [← h1]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ.1 j *ᵥ Pi.single b (1 : ℝ)) a
      have hop := Matrix.linfty_opNorm_mulVec (θ.1 j) (Pi.single b (1 : ℝ))
      have hsing : ‖(Pi.single b (1 : ℝ) : Fin (d + 1) → ℝ)‖ = 1 := by
        rw [Pi.norm_single, norm_one]
      rw [hsing, mul_one] at hop
      exact le_trans (le_trans heb (le_trans hop hb)) (le_max_left _ _)
    have hvi_entry : ∀ a : Fin (d + 1), (vi a) ^ 2 ≤ 1 := by
      intro a
      have hsum_vi : ∑ b : Fin (d + 1), (vi b) ^ 2 = 1 := by
        simp only [dotProduct, ← sq] at hvi_norm; exact hvi_norm
      have hle := Finset.single_le_sum (fun b _ ↦ sq_nonneg (vi b)) (Finset.mem_univ a)
      linarith
    have hquad_bound : vi ⬝ᵥ ((θ.1 j) *ᵥ vi) ≤ B_eig := by
      simp only [dotProduct, Matrix.mulVec]
      calc ∑ a : Fin (d + 1), vi a * ∑ b : Fin (d + 1), θ.1 j a b * vi b
          ≤ ∑ _a : Fin (d + 1), ∑ _b : Fin (d + 1), max B_S 0 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun b _ ↦ ?_
            have habs : vi a * (θ.1 j a b * vi b) ≤ |vi a| * (|θ.1 j a b| * |vi b|) := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
            have hvia : |vi a| ≤ 1 := by
              have := hvi_entry a; nlinarith [abs_nonneg (vi a), sq_abs (vi a)]
            have hvib : |vi b| ≤ 1 := by
              have := hvi_entry b; nlinarith [abs_nonneg (vi b), sq_abs (vi b)]
            have h1 : |θ.1 j a b| * |vi b| ≤ max B_S 0 * 1 :=
              mul_le_mul (hentry_le a b) hvib (abs_nonneg _) (le_max_right _ _)
            have h2 : |vi a| * (|θ.1 j a b| * |vi b|) ≤ 1 * (max B_S 0 * 1) :=
              mul_le_mul hvia h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
            linarith
        _ = ((d + 1 : ℕ) : ℝ) ^ 2 * max B_S 0 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ B_eig := by dsimp only [B_eig]; linarith
    linarith
  have hsand : ∀ j : Fin K,
      B_eig⁻¹ ^ 2 * ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (ξS j a b) ^ 2 ≤
        spdInner (θ.1 j) (ξS j) (ξS j) ∧
      spdInner (θ.1 j) (ξS j) (ξS j) ≤
        C_l⁻¹ ^ 2 * ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (ξS j a b) ^ 2 :=
    fun j ↦ spdInner_frobenius_sandwich (hθ_pd j) hCl_pos hBeig_pos
      (hθ_eig_low j) (hθ_eig_high j) (hξS j)
  constructor
  · have hc₀_nonneg : 0 ≤ c₀ := le_min (by positivity) zero_le_one
    rw [← Real.sqrt_sq (mul_nonneg hc₀_nonneg (norm_nonneg (ξS, ξη)))]
    refine Real.sqrt_le_sqrt ?_
    have hmax_sq : ‖(ξS, ξη)‖ ^ 2 = max (‖ξS‖ ^ 2) (‖ξη‖ ^ 2) := by
      rw [Prod.norm_def]
      rcases le_total ‖ξS‖ ‖ξη‖ with hle | hle
      · rw [max_eq_right hle, max_eq_right (sq_le_sq.mpr (by
          rwa [abs_of_nonneg (norm_nonneg ξS), abs_of_nonneg (norm_nonneg ξη)]))]
      · rw [max_eq_left hle, max_eq_left (sq_le_sq.mpr (by
          rwa [abs_of_nonneg (norm_nonneg ξS), abs_of_nonneg (norm_nonneg ξη)]))]
    rw [mul_pow, hmax_sq]
    have h1 : c₀ ^ 2 * ‖ξS‖ ^ 2 ≤ ∑ j : Fin K, spdInner (θ.1 j) (ξS j) (ξS j) := by
      obtain ⟨jMax, _, hjMax⟩ := Finset.exists_mem_eq_sup Finset.univ
        Finset.univ_nonempty (fun j : Fin K ↦ ‖ξS j‖₊)
      have hnorm_eq : ‖ξS‖ = ‖ξS jMax‖ := by
        rw [Pi.norm_def, hjMax, coe_nnNorm]
      rw [hnorm_eq]
      obtain ⟨aMax, _, haMax⟩ := Finset.exists_mem_eq_sup Finset.univ
        Finset.univ_nonempty (fun a : Fin (d + 1) ↦ ∑ b : Fin (d + 1), ‖ξS jMax a b‖₊)
      obtain ⟨bMax, _, hbMax⟩ := Finset.exists_mem_eq_sup Finset.univ
        Finset.univ_nonempty (fun b : Fin (d + 1) ↦ ‖ξS jMax aMax b‖₊)
      have hnorm_jMax_le : ‖ξS jMax‖ ≤ ((d + 1 : ℕ) : ℝ) * |ξS jMax aMax bMax| := by
        rw [Matrix.linfty_opNorm_def, haMax, NNReal.coe_sum]
        calc ∑ b : Fin (d + 1), (‖ξS jMax aMax b‖₊ : ℝ)
            ≤ ∑ _b : Fin (d + 1), |ξS jMax aMax bMax| := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              have hb_le : ‖ξS jMax aMax b‖₊ ≤ ‖ξS jMax aMax bMax‖₊ :=
                hbMax ▸ Finset.le_sup (f := fun b : Fin (d + 1) ↦ ‖ξS jMax aMax b‖₊)
                  (Finset.mem_univ b)
              simpa [coe_nnNorm, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hb_le)
          _ = ((d + 1 : ℕ) : ℝ) * |ξS jMax aMax bMax| := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hnorm_jMax_sq : ‖ξS jMax‖ ^ 2 ≤
          ((d + 1 : ℕ) : ℝ) ^ 2 * (ξS jMax aMax bMax) ^ 2 := by
        have hrhs_nonneg : 0 ≤ ((d + 1 : ℕ) : ℝ) * |ξS jMax aMax bMax| := by positivity
        have habs_le : abs ‖ξS jMax‖ ≤ abs (((d + 1 : ℕ) : ℝ) * |ξS jMax aMax bMax|) := by
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nonneg]
        simpa [mul_pow, sq_abs] using sq_le_sq.mpr habs_le
      have hsq_le_sum : (ξS jMax aMax bMax) ^ 2 ≤
          ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (ξS jMax a b) ^ 2 :=
        le_trans (Finset.single_le_sum (fun b _ ↦ sq_nonneg (ξS jMax aMax b))
          (Finset.mem_univ bMax))
          (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
            (Finset.mem_univ aMax))
      have hc₀_le : c₀ ^ 2 ≤ (B_eig⁻¹ / ((d + 1 : ℕ) : ℝ)) ^ 2 := by
        have : c₀ ≤ B_eig⁻¹ / ((d + 1 : ℕ) : ℝ) := min_le_left _ _
        nlinarith [div_nonneg (inv_nonneg.mpr hBeig_pos.le) (by positivity : (0 : ℝ) ≤ d + 1)]
      have hc₀_mul : c₀ ^ 2 * ‖ξS jMax‖ ^ 2 ≤
          B_eig⁻¹ ^ 2 * ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (ξS jMax a b) ^ 2 := by
        calc c₀ ^ 2 * ‖ξS jMax‖ ^ 2
            ≤ (B_eig⁻¹ / ((d + 1 : ℕ) : ℝ)) ^ 2 *
                (((d + 1 : ℕ) : ℝ) ^ 2 * (ξS jMax aMax bMax) ^ 2) :=
              mul_le_mul hc₀_le hnorm_jMax_sq (sq_nonneg _) (sq_nonneg _)
          _ = B_eig⁻¹ ^ 2 * (ξS jMax aMax bMax) ^ 2 := by
              have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hd_ne]
          _ ≤ B_eig⁻¹ ^ 2 * ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (ξS jMax a b) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le_sum (sq_nonneg _)
      have hj_le := (hsand jMax).1
      have hsum_le : spdInner (θ.1 jMax) (ξS jMax) (ξS jMax) ≤
          ∑ j : Fin K, spdInner (θ.1 j) (ξS j) (ξS j) :=
        Finset.single_le_sum (fun j _ ↦ spdInner_nonneg (hθ_pd j) (hξS j))
          (Finset.mem_univ jMax)
      linarith
    have h2 : c₀ ^ 2 * ‖ξη‖ ^ 2 ≤ ∑ r : Fin (K - 1), (ξη r) ^ 2 := by
      by_cases hKm : K - 1 = 0
      · have : ξη = 0 := funext fun r ↦ Fin.elim0 (hKm ▸ r)
        subst this; simp
      · obtain ⟨rMax, _, hrMax⟩ := Finset.exists_mem_eq_sup Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hKm⟩⟩)
          (fun r : Fin (K - 1) ↦ ‖ξη r‖₊)
        have hnorm_eq : ‖ξη‖ = |ξη rMax| := by
          rw [Pi.norm_def, hrMax, coe_nnNorm, Real.norm_eq_abs]
        rw [hnorm_eq, sq_abs]
        have hc₀_le : c₀ ^ 2 ≤ 1 := by
          have : c₀ ≤ 1 := min_le_right _ _
          nlinarith
        have hr_le : (ξη rMax) ^ 2 ≤ ∑ r : Fin (K - 1), (ξη r) ^ 2 :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg (ξη r)) (Finset.mem_univ rMax)
        nlinarith [sq_nonneg (ξη rMax)]
    have hmax_le : max (‖ξS‖ ^ 2) (‖ξη‖ ^ 2) ≤ ‖ξS‖ ^ 2 + ‖ξη‖ ^ 2 :=
      max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
    have hmul_max : c₀ ^ 2 * max (‖ξS‖ ^ 2) (‖ξη‖ ^ 2) ≤ c₀ ^ 2 * (‖ξS‖ ^ 2 + ‖ξη‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmax_le (sq_nonneg _)
    simp only [riemInner_def, ← sq]
    linarith
  · have hC₀_nonneg : 0 ≤ C₀ := by positivity
    rw [← Real.sqrt_sq (mul_nonneg hC₀_nonneg (norm_nonneg (ξS, ξη)))]
    refine Real.sqrt_le_sqrt ?_
    simp only [riemInner_def, ← sq]
    have h1 : ∑ j : Fin K, spdInner (θ.1 j) (ξS j) (ξS j) ≤
        (C_l⁻¹ * ((d + 1 : ℕ) : ℝ)) ^ 2 * (K : ℝ) * ‖(ξS, ξη)‖ ^ 2 := by
      calc ∑ j : Fin K, spdInner (θ.1 j) (ξS j) (ξS j)
          ≤ ∑ _j : Fin K,
              C_l⁻¹ ^ 2 * (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * ‖(ξS, ξη)‖ ^ 2)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine le_trans (hsand j).2 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            calc ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (ξS j a b) ^ 2
                ≤ ∑ _a : Fin (d + 1), ∑ _b : Fin (d + 1), ‖(ξS, ξη)‖ ^ 2 := by
                  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                  have hab : |ξS j a b| ≤ ‖(ξS, ξη)‖ := by
                    have heb : |ξS j a b| ≤ ‖ξS j *ᵥ Pi.single b 1‖ := by
                      have hrow : (ξS j *ᵥ Pi.single b (1 : ℝ)) a = ξS j a b := by
                        simp [Matrix.mulVec]
                      rw [← hrow]
                      simpa [Real.norm_eq_abs] using
                        norm_le_pi_norm (ξS j *ᵥ Pi.single b (1 : ℝ)) a
                    have hop := Matrix.linfty_opNorm_mulVec (ξS j) (Pi.single b (1 : ℝ))
                    have hsing : ‖(Pi.single b (1 : ℝ) : Fin (d + 1) → ℝ)‖ = 1 := by
                      rw [Pi.norm_single, norm_one]
                    rw [hsing, mul_one] at hop
                    have h3 : ‖ξS j‖ ≤ ‖ξS‖ := norm_le_pi_norm ξS j
                    have h4 : ‖ξS‖ ≤ ‖(ξS, ξη)‖ := le_max_left _ _
                    linarith
                  rw [← sq_abs]
                  exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (norm_nonneg _)])
              _ = ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * ‖(ξS, ξη)‖ ^ 2) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
        _ = (C_l⁻¹ * ((d + 1 : ℕ) : ℝ)) ^ 2 * (K : ℝ) * ‖(ξS, ξη)‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ r : Fin (K - 1), (ξη r) ^ 2 ≤ (K : ℝ) * ‖(ξS, ξη)‖ ^ 2 := by
      calc ∑ r : Fin (K - 1), (ξη r) ^ 2
          ≤ ∑ _r : Fin (K - 1), ‖(ξS, ξη)‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hr : |ξη r| ≤ ‖(ξS, ξη)‖ := by
              have h1 : |ξη r| ≤ ‖ξη‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm ξη r
              exact le_trans h1 (le_max_right _ _)
            rw [← sq_abs]
            exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (norm_nonneg _)])
        _ = ((K - 1 : ℕ) : ℝ) * ‖(ξS, ξη)‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * ‖(ξS, ξη)‖ ^ 2 := by
            have hKm_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
            exact mul_le_mul_of_nonneg_right hKm_le (sq_nonneg _)
    have hcoeff : (C_l⁻¹ * ((d + 1 : ℕ) : ℝ)) ^ 2 * (K : ℝ) + (K : ℝ) ≤ C₀ ^ 2 := by
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      set A : ℝ := C_l⁻¹ * ((d + 1 : ℕ) : ℝ) * (K : ℝ)
      have hA_nonneg : 0 ≤ A := by positivity
      have hA_sq : (C_l⁻¹ * ((d + 1 : ℕ) : ℝ)) ^ 2 * (K : ℝ) ≤ A ^ 2 := by
        have heq : A ^ 2 = (C_l⁻¹ * ((d + 1 : ℕ) : ℝ)) ^ 2 * (K : ℝ) * (K : ℝ) := by
          dsimp only [A]; ring
        rw [heq]
        nlinarith [sq_nonneg (C_l⁻¹ * ((d + 1 : ℕ) : ℝ))]
      have hC₀_eq : C₀ = A + (K : ℝ) + 1 := rfl
      rw [hC₀_eq]
      nlinarith [sq_nonneg (K : ℝ)]
    nlinarith [sq_nonneg ‖(ξS, ξη)‖]

end CompactRegion

end Papers.arxiv_2104_14957
