module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_01567.RL.TDLambda.Operators
/-! # On-Policy $\mathrm{TD}(\lambda)$: Finite-Sample MSE Convergence Bound
Finite-sample MSE bound for constant-step-size on-policy $\mathrm{TD}(\lambda)$
(`arXiv:2102.01567v4`, Theorem 3.4).
## Main declarations
* `tdLambda_lyapunov_decomp`, `tdLambdaConstC1`, `tdLambdaConstC2`,
  `norm_tdLambdaIterate_sub_le`, `norm_tdLambdaIterate_sub_init_le`,
  `tdLambda_drift_term1_le`, `tdLambda_drift_term3_le`, `tdLambda_drift_term4_le`,
  `tdLambda_drift_term5_le`, `tdLambda_drift_term6_le`, `integral_tdLambda_drift_term2_le`,
  `tdLambda_finite_sample_bound`.
## Source correspondence
`arXiv.tex` (`arXiv:2102.01567v4`): `\label{eq:TDlambda:composition}` (1829),
`\label{le:TDlambda1}` (1836), `\label{le:TDlambda}` (1917), `\label{thm:TDlambda}` (707).
## Formalization notes
* `\label{eq:TDlambda:composition}` (1833) and `\label{le:TDlambda}` (1922) write $2\alpha$ for
  $2\alpha^2$ in term (6); the quadratic bound holds for $\alpha \le 1$.
* `\label{le:TDlambda1}` (1840) omits expectation on $\|V_k - V_\pi\|_2^2$ and writes lag
  $t_\alpha(\mathcal{M}_S)+\tau$ for $k \ge 2\tau+t_\alpha(\mathcal{M}_S)$; restored as
  $t_\alpha(\mathcal{M}_S)+\tau+1$ for $k \ge t_\alpha(\mathcal{M}_S)+2\tau+1$. -/
@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal

section FiniteSample
variable {S A Ω : Type*}

private lemma p_Ioo {γ lam : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    γ * lam ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hγ.1 hlam.1, by nlinarith [hγ.1, hγ.2, hlam.1, hlam.2]⟩

/-- Six-term Euclidean Lyapunov expansion of $\|V_{k+1} - V_\pi\|_2^2$. -/
theorem tdLambda_lyapunov_decomp [Fintype S] (V_k V_π F_full F_trunc barF : EuclideanSpace ℝ S)
    (α : ℝ) :
    ‖(V_k + α • (F_trunc - V_k) + α • (F_full - F_trunc)) - V_π‖ ^ 2 =
      ‖V_k - V_π‖ ^ 2 + 2 * α * inner ℝ (V_k - V_π) (barF - V_k) +
        2 * α * inner ℝ (V_k - V_π) (F_trunc - barF) + α ^ 2 * ‖F_trunc - V_k‖ ^ 2 +
        α ^ 2 * ‖F_full - F_trunc‖ ^ 2 + 2 * α * inner ℝ (V_k - V_π) (F_full - F_trunc) +
        2 * α ^ 2 * inner ℝ (F_trunc - V_k) (F_full - F_trunc) := by
  rw [show (V_k + α • (F_trunc - V_k) + α • (F_full - F_trunc)) - V_π =
      ((V_k - V_π) + α • (F_trunc - V_k)) + α • (F_full - F_trunc) by abel,
    norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [show F_trunc - V_k = (barF - V_k) + (F_trunc - barF) by abel, inner_add_right]
  ring

/-- Initial-error constant $\tilde{c}_1 = (\|V_0 - V_\pi\|_2 + \|V_0\|_2 + 1)^2$. -/
noncomputable def tdLambdaConstC1 [Fintype S] (V₀ Vπ : EuclideanSpace ℝ S) : ℝ :=
  (‖V₀ - Vπ‖ + ‖V₀‖ + 1) ^ 2

/-- Stationary noise-variance constant $\tilde{c}_2 = 114 (4 \|V_\pi\|_2 + 1)^2$. -/
noncomputable def tdLambdaConstC2 [Fintype S] (Vπ : EuclideanSpace ℝ S) : ℝ :=
  114 * (4 * ‖Vπ‖ + 1) ^ 2

private abbrev Hist (S A : Type*) (k : ℕ) := (Fin (k + 1) → S) × (Fin k → A)

private def trajHist (S_ : ℕ → Ω → S) (A_ : ℕ → Ω → A) (k : ℕ) (ω : Ω) : Hist S A k :=
  (fun i ↦ S_ i.1 ω, fun i ↦ A_ i.1 ω)

private def histAt {j m : ℕ} (_ : j ≤ m) (x : Hist S A m) : Hist S A j :=
  (fun i ↦ x.1 ⟨i.1, by omega⟩, fun i ↦ x.2 ⟨i.1, by omega⟩)

private def fullWinOfHist {m : ℕ} (x : Hist S A (m + 1)) : (Fin (m + 1) → S) × A × S :=
  (fun i ↦ x.1 i.castSucc, x.2 (.last m), x.1 (.last (m + 1)))

private lemma meas_trajHist [MeasurableSpace S] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {P : S → A → S → ℝ} {π : Matrix S A ℝ} {𝒢 : Filtration ℕ mΩ} {S_ : ℕ → Ω → S}
    {A_ : ℕ → Ω → A} {μ : Measure Ω} (hT : IsMDPTrajectory P π 𝒢 S_ A_ μ) (k : ℕ) :
    Measurable[𝒢 k] (trajHist S_ A_ k) :=
  ((@measurable_pi_iff _ _ _ (𝒢 k) _ _).mpr fun (i : Fin (k + 1)) ↦
    (hT.1 i.1).mono (𝒢.mono (Nat.lt_succ_iff.mp i.2)) le_rfl).prodMk
    ((@measurable_pi_iff _ _ _ (𝒢 k) _ _).mpr fun (i : Fin k) ↦
      (hT.2.1 i.1).mono (𝒢.mono i.2) le_rfl)

private lemma sm_of_fin {H E : Type*} [Finite H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    [NormedAddCommGroup E] {ℱ : MeasurableSpace Ω} {Z : Ω → H} (hZ : Measurable[ℱ] Z)
    {f : Ω → E} (φ : H → E) (hf : ∀ ω, f ω = φ (Z ω)) : StronglyMeasurable[ℱ] f := by
  classical
  cases nonempty_fintype H
  rw [show f = ∑ x : H, fun ω ↦ ({x} : Set H).indicator (fun _ ↦ φ x) (Z ω) by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (Z ω)] <;>
      [simp [hf ω]; (intro _ _ h; simp [Ne.symm h]); simp]]
  exact stronglyMeasurable_sum univ fun x _ ↦
    (stronglyMeasurable_const.indicator (.of_discrete (s := {x}))).comp_measurable hZ

private lemma int_of_fin {H : Type*} [Finite H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → H}
    (hZ : Measurable Z) {f : Ω → ℝ} (φ : H → ℝ) (hf : ∀ ω, f ω = φ (Z ω)) :
    Integrable f μ := by
  classical
  cases nonempty_fintype H
  rw [show f = fun ω ↦ ∑ x : H, ({ω' | Z ω' = x}).indicator (fun _ ↦ φ x) ω by
    ext ω
    rw [Finset.sum_eq_single (Z ω)] <;>
      [simp [hf ω]; (intro _ _ h; simp [Ne.symm h]); simp]]
  exact integrable_finsetSum univ fun x _ ↦
    (integrable_const (φ x)).indicator (hZ (.of_discrete (s := {x})))

private lemma int_hist [Finite S] [Finite A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ}
    {π : Matrix S A ℝ} {𝒢 : Filtration ℕ mΩ} {S_ : ℕ → Ω → S} {A_ : ℕ → Ω → A} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_ A_ μ) (k : ℕ) (φ : Hist S A k → ℝ) :
    Integrable (fun ω ↦ φ (trajHist S_ A_ k ω)) μ :=
  int_of_fin ((meas_trajHist hT k).mono (𝒢.le k) le_rfl) φ fun _ ↦ rfl

private lemma int_le_aff {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {a b : ℝ}
    (hpt : ∀ ω, f ω ≤ a * g ω + b) : ∫ ω, f ω ∂μ ≤ a * (∫ ω, g ω ∂μ) + b := by
  refine (integral_mono hf ((hg.const_mul a).add (integrable_const b)) hpt).trans_eq ?_
  change ∫ ω, (a * g ω + b) ∂μ = a * (∫ ω, g ω ∂μ) + b
  rw [integral_add (hg.const_mul a) (integrable_const b), integral_const_mul, integral_const]
  simp [Measure.real_def]

private lemma geom_rec_le {e : ℕ → ℝ} {r b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : 0 ≤ b)
    (k₀ : ℕ) (hrec : ∀ m ≥ k₀, e (m + 1) ≤ r * e m + b) :
    ∀ d : ℕ, e (k₀ + d) ≤ r ^ d * e k₀ + b / (1 - r)
  | 0 => by simp [div_nonneg hb (sub_pos.mpr hr1).le]
  | d + 1 => by
    have := mul_le_mul_of_nonneg_left (geom_rec_le hr0 hr1 hb k₀ hrec d) hr0
    have := hrec (k₀ + d) (Nat.le_add_right k₀ d)
    have h3 : r * (r ^ d * e k₀ + b / (1 - r)) + b = r ^ (d + 1) * e k₀ + b / (1 - r) := by
      field_simp [(sub_pos.mpr hr1).ne']
      ring
    rw [← Nat.add_assoc]
    linarith

private lemma mid_norm_le {S : Type*} [Fintype S] (V_k V_k0 Vπ : EuclideanSpace ℝ S)
    (h : ‖V_k - V_k0‖ ≤ (3 / 5) * ‖V_k‖ + 1 / 5) :
    ‖V_k0 - Vπ‖ ≤ (8 / 5) * ‖V_k - Vπ‖ + (1 / 4) * (4 * ‖Vπ‖ + 1) := by
  have hvk := norm_add_le (V_k - Vπ) Vπ
  have ht := norm_sub_le_norm_sub_add_norm_sub V_k0 V_k Vπ
  rw [sub_add_cancel] at hvk
  rw [norm_sub_rev V_k0 V_k] at ht
  linarith [norm_nonneg V_k, norm_nonneg Vπ]

variable [Fintype S] [DecidableEq S]

private noncomputable def itHist (R : S → A → ℝ) (γ lam : ℝ) (α : ℕ → ℝ) (V₀ : EuclideanSpace ℝ S) :
    ∀ k : ℕ, Hist S A k → EuclideanSpace ℝ S
  | 0, _ => V₀
  | k + 1, x =>
    let Vk := itHist R γ lam α V₀ k (histAt (Nat.le_succ k) x)
    Vk + α k • (tdLambdaFullOp R γ lam k Vk (fullWinOfHist x) - Vk)

private lemma itHist_trajHist (R : S → A → ℝ) (γ lam : ℝ) (α : ℕ → ℝ) (S_ : ℕ → Ω → S)
    (A_ : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S) :
    ∀ (k : ℕ) (ω : Ω), itHist R γ lam α V₀ k (trajHist S_ A_ k ω) =
      tdLambdaIterate R γ lam α S_ A_ V₀ k ω
  | 0, _ => rfl
  | k + 1, ω => by
    simp only [itHist,
      show histAt (Nat.le_succ k) (trajHist S_ A_ (k + 1) ω) = trajHist S_ A_ k ω from rfl,
      itHist_trajHist R γ lam α S_ A_ V₀ k ω,
      show fullWinOfHist (trajHist S_ A_ (k + 1) ω) = trajFullWindow S_ A_ k ω from rfl,
      tdLambdaIterate_succ_eq_fullOp]

private lemma trunc_bds {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ lam : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (τ : ℕ)
    (V : EuclideanSpace ℝ S) (y : TraceWindow S A τ) :
    ‖tdLambdaTruncOp R γ lam τ V y‖ ≤ (3 * ‖V‖ + 1) / (1 - γ * lam) ∧
      ‖tdLambdaTruncOp R γ lam τ V y - V‖ ≤ (4 * ‖V‖ + 1) / (1 - γ * lam) := by
  have hρ := p_Ioo hγ hlam
  have h1 := norm_tdLambdaTruncOp_sub_le (R := R) hγ hlam τ V 0 y
  rw [sub_zero] at h1
  have h2 := norm_tdLambdaTruncOp_zero_le hR hγ hlam τ y
  have ht := norm_add_le (tdLambdaTruncOp R γ lam τ V y - tdLambdaTruncOp R γ lam τ 0 y)
    (tdLambdaTruncOp R γ lam τ 0 y)
  rw [sub_add_cancel] at ht
  have heq1 : 3 / (1 - γ * lam) * ‖V‖ + 1 / (1 - γ * lam) = (3 * ‖V‖ + 1) / (1 - γ * lam) := by
    ring
  have h3 : ‖tdLambdaTruncOp R γ lam τ V y‖ ≤ (3 * ‖V‖ + 1) / (1 - γ * lam) := by linarith
  have hle1 := le_mul_of_one_le_left (norm_nonneg V)
    (one_le_one_div (sub_pos.mpr hρ.2) (by linarith [hρ.1]))
  have heq2 : (3 * ‖V‖ + 1) / (1 - γ * lam) + (1 / (1 - γ * lam)) * ‖V‖ =
      (4 * ‖V‖ + 1) / (1 - γ * lam) := by ring
  exact ⟨h3, by linarith [norm_sub_le (tdLambdaTruncOp R γ lam τ V y) V]⟩

private lemma fwd_span {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ lam α : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 ≤ α)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S) {k₁ k₂ : ℕ}
    (hwin : α * ((k₂ - k₁ : ℕ) : ℝ) ≤ (1 - γ * lam) / 16) (ω : Ω) :
    let V := tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀
    let L := 4 * α / (1 - γ * lam)
    ∀ r ≤ k₂ - k₁, ‖V (k₁ + r) ω - V k₁ ω‖ ≤ (r : ℝ) * ((3 / 2) * L * ‖V k₁ ω‖ + L / 2) := by
  intro V L
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  have hLmeq : ((k₂ - k₁ : ℕ) : ℝ) * L = 4 * (α * ((k₂ - k₁ : ℕ) : ℝ)) / (1 - γ * lam) := by
    dsimp [L]; ring
  have hLm : ((k₂ - k₁ : ℕ) : ℝ) * L ≤ 1 / 4 := by
    rw [hLmeq, div_le_iff₀ hden]; linarith
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hrc : (r : ℝ) ≤ (k₂ - k₁ : ℕ) := by exact_mod_cast Nat.le_of_succ_le hr
    have hrL : (r : ℝ) * L ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hrc (by dsimp [L]; positivity)).trans hLm
    have hih := ih (Nat.le_of_succ_le hr)
    have htri := norm_add_le (V (k₁ + r) ω - V k₁ ω) (V k₁ ω)
    rw [sub_add_cancel] at htri
    have hst :
        ‖V (k₁ + r + 1) ω - V (k₁ + r) ω‖ ≤ α * (4 * ‖V (k₁ + r) ω‖ + 1) / (1 - γ * lam) := by
      change ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ (k₁ + r + 1) ω -
        tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ (k₁ + r) ω‖ ≤ _
      rw [tdLambdaIterate_succ_eq_fullOp, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα]
      exact (mul_le_mul_of_nonneg_left (trunc_bds hR hγ hlam (k₁ + r) _ _).2 hα).trans_eq (by ring)
    have hr0 : (r : ℝ) * ((3 / 2) * L * ‖V k₁ ω‖ + L / 2) ≤ (3 / 8) * ‖V k₁ ω‖ + 1 / 8 := by
      nlinarith [norm_nonneg (V k₁ ω), show (r : ℝ) * ((3 / 2) * L * ‖V k₁ ω‖ + L / 2) =
        (3 / 2) * ((r : ℝ) * L * ‖V k₁ ω‖) + (1 / 2) * ((r : ℝ) * L) by ring]
    have hvr : ‖V (k₁ + r) ω‖ ≤ (3 / 2) * ‖V k₁ ω‖ + 1 / 4 := by linarith [norm_nonneg (V k₁ ω)]
    have hstep : α * (4 * ‖V (k₁ + r) ω‖ + 1) / (1 - γ * lam) ≤ (3 / 2) * L * ‖V k₁ ω‖ + L / 2 := by
      rw [show α * (4 * ‖V (k₁ + r) ω‖ + 1) / (1 - γ * lam) = L * ‖V (k₁ + r) ω‖ + L / 4 by
        dsimp [L]; ring]
      nlinarith [show 0 ≤ L by dsimp [L]; positivity]
    rw [← Nat.add_assoc]
    push_cast
    linarith [norm_sub_le_norm_sub_add_norm_sub (V (k₁ + r + 1) ω) (V (k₁ + r) ω) (V k₁ ω)]

/-- Finite-window Euclidean drift bound for constant step size $\alpha$. -/
theorem norm_tdLambdaIterate_sub_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ lam : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : 0 ≤ α) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S)
    {k₁ k₂ k : ℕ} (hk₁ : k₁ ≤ k) (hk₂ : k ≤ k₂)
    (hwin : α * ((k₂ - k₁ : ℕ) : ℝ) ≤ (1 - γ * lam) / 16) (ω : Ω) :
    ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k ω -
        tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k₁ ω‖ ≤
      (4 * α * ((k₂ - k₁ : ℕ) : ℝ) / (1 - γ * lam)) *
        (4 * ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k₂ ω‖ + 1) ∧
    ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k₂ ω -
        tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k₁ ω‖ ≤
      (3 / 5) * ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k₂ ω‖ + 1 / 5 := by
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  let V := tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀
  let L := 4 * α / (1 - γ * lam)
  have hL0 : 0 ≤ L := by positivity
  have hLmeq : ((k₂ - k₁ : ℕ) : ℝ) * L = 4 * (α * ((k₂ - k₁ : ℕ) : ℝ)) / (1 - γ * lam) := by
    dsimp [L]; ring
  have hLm : ((k₂ - k₁ : ℕ) : ℝ) * L ≤ 1 / 4 := by
    rw [hLmeq, div_le_iff₀ hden]; linarith
  have hspan := fwd_span hR hγ hlam hα S_seq A_seq V₀ hwin ω
  have hfull := hspan (k₂ - k₁) le_rfl
  rw [Nat.add_sub_of_le (hk₁.trans hk₂)] at hfull
  have hk1_le : ‖V k₁ ω‖ ≤ ‖V k₂ ω‖ + ‖V k₂ ω - V k₁ ω‖ := by
    have ht := norm_add_le (V k₁ ω - V k₂ ω) (V k₂ ω)
    rwa [sub_add_cancel, norm_sub_rev, add_comm] at ht
  have hfull1 : ‖V k₂ ω - V k₁ ω‖ ≤ (3 / 8) * ‖V k₁ ω‖ + 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hLm (norm_nonneg (V k₁ ω))
    linarith [show ((k₂ - k₁ : ℕ) : ℝ) * ((3 / 2) * L * ‖V k₁ ω‖ + L / 2) =
      (3 / 2) * (((k₂ - k₁ : ℕ) : ℝ) * L * ‖V k₁ ω‖) + (1 / 2) * (((k₂ - k₁ : ℕ) : ℝ) * L) by
      ring]
  have hfull2 : ‖V k₂ ω - V k₁ ω‖ ≤ (3 / 5) * ‖V k₂ ω‖ + 1 / 5 := by linarith
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_add_of_le hk₁
  have hr_le : r ≤ k₂ - k₁ := by omega
  have hks := hspan r hr_le
  rw [← hr_eq] at hks
  refine ⟨?_, hfull2⟩
  have h1 := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ (k₂ - k₁ : ℕ) by exact_mod_cast hr_le)
    (show 0 ≤ (3 / 2) * L * ‖V k₁ ω‖ + L / 2 by positivity)
  have hbd : (3 / 2) * L * ‖V k₁ ω‖ + L / 2 ≤ L * (4 * ‖V k₂ ω‖ + 1) := by
    nlinarith [norm_nonneg (V k₂ ω)]
  exact hks.trans (h1.trans ((mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)).trans_eq
    (by dsimp [L]; ring)))

/-- Bound $\|V_k - V_0\|_2 \le \|V_0\|_2 + 1 / 4$ under small step size. -/
theorem norm_tdLambdaIterate_sub_init_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ lam : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : 0 ≤ α) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (V₀ : EuclideanSpace ℝ S) {k : ℕ}
    (hwin : α * (k : ℝ) ≤ (1 - γ * lam) / 16) (ω : Ω) :
    ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k ω - V₀‖ ≤ ‖V₀‖ + 1 / 4 := by
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  have hsp := fwd_span hR hγ hlam hα S_seq A_seq V₀ (k₁ := 0) (k₂ := k)
    (by simpa using hwin) ω k le_rfl
  simp only [Nat.zero_add, tdLambdaIterate_zero] at hsp
  have hLm : (k : ℝ) * (4 * α / (1 - γ * lam)) ≤ 1 / 4 := by
    rw [show (k : ℝ) * (4 * α / (1 - γ * lam)) = 4 * (α * (k : ℝ)) / (1 - γ * lam) by ring,
      div_le_iff₀ hden]
    linarith
  have := mul_le_mul_of_nonneg_right hLm (norm_nonneg V₀)
  linarith [norm_nonneg V₀,
    show (k : ℝ) * ((3 / 2) * (4 * α / (1 - γ * lam)) * ‖V₀‖ + 4 * α / (1 - γ * lam) / 2) =
      (3 / 2) * ((k : ℝ) * (4 * α / (1 - γ * lam)) * ‖V₀‖) +
        (1 / 2) * ((k : ℝ) * (4 * α / (1 - γ * lam))) by ring]

/-- Bound on drift term (1) in the Lyapunov expansion. -/
theorem tdLambda_drift_term1_le [Nonempty S] [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hErg : IsOnPolicyErgodic P π) (R : S → A → ℝ) {γ lam : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ} (hα : 0 ≤ α) (τ : ℕ) (V : EuclideanSpace ℝ S) :
    let Vπ := (WithLp.toLp 2 (mdpPolicyValue P R γ π) : EuclideanSpace ℝ S)
    let barF := expectedOp (tdLambdaTruncOp R γ lam τ)
      (traceWindowStationary P π (onPolicyStationary P π) τ) V
    2 * α * inner ℝ (V - Vπ) (barF - V) ≤
      -2 * α * (1 - tdLambdaContractionFactor P π γ lam τ) * ‖V - Vπ‖ ^ 2 := by
  intro Vπ barF
  have hcon := norm_expectedOp_tdLambdaTruncOp_sub_le hErg R hγ hlam τ V Vπ
  rw [expectedOp_tdLambdaTruncOp_mdpPolicyValue hErg R (lam := lam) hγ τ] at hcon
  rw [show barF - V = (barF - Vπ) - (V - Vπ) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : inner ℝ (V - Vπ) (barF - Vπ) ≤ tdLambdaContractionFactor P π γ lam τ * ‖V - Vπ‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hcon (norm_nonneg _)).trans_eq (by
      ring))
  nlinarith

omit [DecidableEq S] in
private lemma quad_bd (V Vπ : EuclideanSpace ℝ S) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * ‖V‖ + b) ^ 2 ≤ 2 * a ^ 2 * ‖V - Vπ‖ ^ 2 + 2 * (a * ‖Vπ‖ + b) ^ 2 := by
  have hv := norm_add_le (V - Vπ) Vπ
  rw [sub_add_cancel] at hv
  have h1 : a * ‖V‖ + b ≤ a * ‖V - Vπ‖ + (a * ‖Vπ‖ + b) := by nlinarith
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ a * ‖V‖ + b) h1 2,
    sq_nonneg (a * ‖V - Vπ‖ - (a * ‖Vπ‖ + b))]

/-- Bound on drift term (3) in the Lyapunov expansion. -/
theorem tdLambda_drift_term3_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ lam : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (α : ℝ)
    (τ : ℕ) (V Vπ : EuclideanSpace ℝ S) (y : TraceWindow S A τ) :
    α ^ 2 * ‖tdLambdaTruncOp R γ lam τ V y - V‖ ^ 2 ≤
      (32 * α ^ 2 / (1 - γ * lam) ^ 2) * ‖V - Vπ‖ ^ 2 +
        (2 * α ^ 2 / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (trunc_bds hR hγ hlam τ V y).2 2
  rw [div_pow] at h1
  have hsq : (4 * ‖V‖ + 1) ^ 2 ≤ 32 * ‖V - Vπ‖ ^ 2 + 2 * (4 * ‖Vπ‖ + 1) ^ 2 :=
    (quad_bd V Vπ 4 1 (by norm_num) zero_le_one).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right hsq (sq_nonneg _)))
    (sq_nonneg α)).trans_eq (by ring)

private lemma trunc_res_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ lam α : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {k τ : ℕ} (hτ : τ ≤ k)
    (hlevel : (γ * lam) ^ (τ + 1) ≤ α) (V : EuclideanSpace ℝ S)
    (y : (Fin (k + 1) → S) × A × S) :
    ‖tdLambdaFullOp R γ lam k V y - tdLambdaTruncOp R γ lam τ V (fullWindowSuffix hτ y)‖ ≤
      (α / (1 - γ * lam)) * (2 * ‖V‖ + 1) := by
  rw [norm_sub_rev]
  have h0 := norm_tdLambdaTruncOp_sub_tdLambdaFullOp_le hR hγ hlam hτ V y
  have h1 := div_le_div_of_nonneg_right hlevel (sub_pos.mpr (p_Ioo hγ hlam).2).le
  nlinarith [norm_nonneg V]

/-- Bound on truncation residual term (4) in the Lyapunov expansion. -/
theorem tdLambda_drift_term4_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ lam α : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {k τ : ℕ} (hτ : τ ≤ k) (hlevel : (γ * lam) ^ (τ + 1) ≤ α)
    (V Vπ : EuclideanSpace ℝ S) (y : (Fin (k + 1) → S) × A × S) :
    α ^ 2 *
        ‖tdLambdaFullOp R γ lam k V y - tdLambdaTruncOp R γ lam τ V (fullWindowSuffix hτ y)‖ ^ 2 ≤
      (8 * α ^ 2 / (1 - γ * lam) ^ 2) * ‖V - Vπ‖ ^ 2 +
        (2 * α ^ 2 / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  have hq := quad_bd V Vπ 2 1 zero_le_two zero_le_one
  have hsq : (2 * ‖V‖ + 1) ^ 2 ≤ 8 * ‖V - Vπ‖ ^ 2 + 2 * (4 * ‖Vπ‖ + 1) ^ 2 := by
    nlinarith [norm_nonneg Vπ]
  have hα4 : α ^ 4 ≤ α ^ 2 := calc
    α ^ 4 = α ^ 2 * α ^ 2 := by ring
    _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hα0 hα1) (sq_nonneg α)
    _ = α ^ 2 := mul_one _
  exact (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (trunc_res_le hR hγ hlam hτ hlevel V y) 2) (sq_nonneg α)).trans_eq
    (show _ = α ^ 4 * ((2 * ‖V‖ + 1) ^ 2 / (1 - γ * lam) ^ 2) by field_simp [hden.ne'])).trans
    (mul_le_mul hα4 (div_le_div_of_nonneg_right hsq (sq_nonneg _)) (by positivity)
      (sq_nonneg α))).trans_eq (by ring)

/-- Bound on truncation residual term (5) in the Lyapunov expansion. -/
theorem tdLambda_drift_term5_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ lam α : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα0 : 0 ≤ α)
    {k τ : ℕ} (hτ : τ ≤ k) (hlevel : (γ * lam) ^ (τ + 1) ≤ α) (V Vπ : EuclideanSpace ℝ S)
    (y : (Fin (k + 1) → S) × A × S) :
    2 * α * inner ℝ (V - Vπ)
        (tdLambdaFullOp R γ lam k V y - tdLambdaTruncOp R γ lam τ V (fullWindowSuffix hτ y)) ≤
      (16 * α ^ 2 / (1 - γ * lam)) * ‖V - Vπ‖ ^ 2 +
        (4 * α ^ 2 / (1 - γ * lam)) * (4 * ‖Vπ‖ + 1) ^ 2 := by
  have := sub_pos.mpr (p_Ioo hγ hlam).2
  have hv := norm_add_le (V - Vπ) Vπ
  rw [sub_add_cancel] at hv
  have hprod : 2 * ‖V - Vπ‖ * (2 * ‖V‖ + 1) ≤ 16 * ‖V - Vπ‖ ^ 2 + 4 * (4 * ‖Vπ‖ + 1) ^ 2 := by
    nlinarith [norm_nonneg V, norm_nonneg (V - Vπ), norm_nonneg Vπ,
      sq_nonneg (2 * ‖V - Vπ‖ - (4 * ‖Vπ‖ + 1))]
  have hcs := (real_inner_le_norm (V - Vπ) _).trans
    (mul_le_mul_of_nonneg_left (trunc_res_le hR hγ hlam hτ hlevel V y) (norm_nonneg (V - Vπ)))
  exact (((mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two hα0)).trans_eq
    (show _ = (α ^ 2 / (1 - γ * lam)) * (2 * ‖V - Vπ‖ * (2 * ‖V‖ + 1)) by ring)).trans
    (mul_le_mul_of_nonneg_left hprod (by positivity))).trans_eq (by ring)

/-- Bound on truncation residual term (6) in the Lyapunov expansion. -/
theorem tdLambda_drift_term6_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ lam α : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα1 : α ≤ 1)
    {k τ : ℕ} (hτ : τ ≤ k) (hlevel : (γ * lam) ^ (τ + 1) ≤ α) (V Vπ : EuclideanSpace ℝ S)
    (y : (Fin (k + 1) → S) × A × S) :
    2 * α ^ 2 * inner ℝ (tdLambdaTruncOp R γ lam τ V (fullWindowSuffix hτ y) - V)
        (tdLambdaFullOp R γ lam k V y - tdLambdaTruncOp R γ lam τ V (fullWindowSuffix hτ y)) ≤
      (64 * α ^ 2 / (1 - γ * lam) ^ 2) * ‖V - Vπ‖ ^ 2 +
        (4 * α ^ 2 / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  have hv := norm_add_le (V - Vπ) Vπ
  rw [sub_add_cancel] at hv
  have hprod :
      2 * (4 * ‖V‖ + 1) * (2 * ‖V‖ + 1) ≤ 64 * ‖V - Vπ‖ ^ 2 + 4 * (4 * ‖Vπ‖ + 1) ^ 2 := by
    nlinarith [norm_nonneg V, norm_nonneg (V - Vπ), norm_nonneg Vπ,
      sq_nonneg (4 * ‖V - Vπ‖ - (4 * ‖Vπ‖ + 1))]
  have hα3 : α ^ 3 ≤ α ^ 2 := calc
    α ^ 3 = α ^ 2 * α := by ring
    _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left hα1 (sq_nonneg α)
    _ = α ^ 2 := mul_one _
  exact (((mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul (trunc_bds hR hγ hlam τ V _).2 (trunc_res_le hR hγ hlam hτ hlevel V y)
      (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ 2 * α ^ 2)).trans_eq
    (show _ = α ^ 3 * ((2 * (4 * ‖V‖ + 1) * (2 * ‖V‖ + 1)) / (1 - γ * lam) ^ 2) by
      field_simp [hden.ne'])).trans
    (mul_le_mul hα3 (div_le_div_of_nonneg_right hprod (sq_nonneg _)) (by positivity)
      (sq_nonneg α))).trans_eq (by ring)

private lemma ce_tw_lag [Fintype A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [DecidableEq A] {mΩ : MeasurableSpace Ω}
    {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hP : IsMDPTransitionKernel P)
    (hπ : IsStochasticMatrix π) {𝒢 : Filtration ℕ mΩ} {S_ : ℕ → Ω → S} {A_ : ℕ → Ω → A}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_ A_ μ)
    {τ k t : ℕ} (hτk : τ + t ≤ k) {H₀ : Type*} [Finite H₀] [MeasurableSpace H₀]
    [DiscreteMeasurableSpace H₀] {Z₀ : Ω → H₀} (hZ₀ : Measurable[𝒢 (k - t + 1)] Z₀)
    (φ : H₀ → TraceWindow S A τ → ℝ) :
    let Y := trajTraceWindow S_ A_ τ
    Integrable (fun ω ↦ φ (Z₀ ω) (Y k ω)) μ ∧
      μ[fun ω ↦ φ (Z₀ ω) (Y k ω) | 𝒢 (k - t + 1)] =ᵐ[μ] fun ω ↦
        ∑ y₀ : TraceWindow S A τ,
          φ (Z₀ ω) y₀ * ((traceWindowMatrix P π τ ^ t) (Y (k - t) ω)) y₀ := by
  intro Y
  classical
  have hZk1 : @Measurable _ _ mΩ _ (trajHist S_ A_ (k + 1)) :=
    (meas_trajHist hT (k + 1)).mono (𝒢.le (k + 1)) le_rfl
  let k0 := k - t
  let m0 := k0 - τ
  have hm0 : m0 + τ = k0 := Nat.sub_add_cancel (by omega)
  have hm0t : m0 + t + τ = k := by omega
  have hF0 : filtrationShift 𝒢 (τ + 1) m0 = 𝒢 (k0 + 1) := by
    rw [filtrationShift_apply]; congr 1; omega
  let ind (y₀ : TraceWindow S A τ) (ω : Ω) := ({ω' | Y k ω' = y₀}).indicator (fun _ ↦ (1 : ℝ)) ω
  have hi (y₀ : TraceWindow S A τ) := int_of_fin (μ := μ) hZk1
    (fun x ↦ ({y₀} : Set _).indicator (fun _ ↦ (1 : ℝ))
      (fullWindowSuffix (by omega) (fullWinOfHist x)))
    fun _ ↦ rfl
  have ht (y₀) : Integrable (fun ω ↦ φ (Z₀ ω) y₀ * ind y₀ ω) μ :=
    int_of_fin ((hZ₀.mono (𝒢.le (k0 + 1)) le_rfl).prodMk hZk1)
      (fun p : H₀ × Hist S A (k + 1) ↦
        φ p.1 y₀ * ({y₀} : Set _).indicator (fun _ ↦ (1 : ℝ))
          (fullWindowSuffix (by omega) (fullWinOfHist p.2)))
      fun _ ↦ rfl
  have hint : Integrable (fun ω ↦ φ (Z₀ ω) (Y k ω)) μ :=
    (integrable_finsetSum univ fun y₀ _ ↦ ht y₀).congr (Eventually.of_forall fun ω ↦ by
      simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, ↓reduceIte])
  have hMC := isMarkovChain_trajTraceWindow hP hπ hT τ
  have hmul (y₀) : μ[fun ω ↦ φ (Z₀ ω) y₀ * ind y₀ ω | 𝒢 (k0 + 1)] =ᵐ[μ] fun ω ↦
      φ (Z₀ ω) y₀ * ((traceWindowMatrix P π τ ^ t) (Y k0 ω)) y₀ := by
    have hc := hMC.condExp_indicator_add m0 t (MeasurableSet.of_discrete (s := {y₀}))
    rw [hF0] at hc
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      ((sm_of_fin hZ₀ (fun z ↦ φ z y₀) fun _ ↦ rfl) : StronglyMeasurable[𝒢 (k0 + 1)] _)
      (ht y₀) (hi y₀), hc] with ω h1 h2
    rw [Pi.mul_apply] at h1
    change μ[(fun x ↦ φ (Z₀ x) y₀) * ind y₀ | 𝒢 (k - t + 1)] ω = _
    rw [h1]
    congr 1
    have h1' : ((fun ω' ↦ Y (m0 + t + τ) ω') ⁻¹' {y₀}).indicator (fun _ ↦ (1 : ℝ)) = ind y₀ := by
      ext ω'; simp [ind, Y, hm0t, Set.indicator_apply]
    have h2' : ((rowStochastic.toKernel
        (isStochasticMatrix_traceWindowMatrix hP hπ τ).toRowStochastic ^ t)
        (Y (m0 + τ) ω)).real {y₀} = ((traceWindowMatrix P π τ ^ t) (Y k0 ω)) y₀ := by
      dsimp only [Y]
      rw [hm0, ← rowStochastic.toKernel_pow, Measure.real_def,
        rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]
      exact (isStochasticMatrix_traceWindowMatrix hP hπ τ).coe_toRowStochastic_pow_apply t _ y₀
    rwa [h1', h2'] at h2
  refine ⟨hint, ?_⟩
  rw [show (fun ω ↦ φ (Z₀ ω) (Y k ω)) = ∑ y₀ : TraceWindow S A τ, fun ω ↦
      φ (Z₀ ω) y₀ * ind y₀ ω from funext fun ω ↦ by
    simp only [Finset.sum_apply, ind, Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]]
  filter_upwards [condExp_finsetSum (fun y₀ _ ↦ ht y₀) (𝒢 (k0 + 1)), ae_all_iff.mpr hmul]
    with ω hs h
  rw [hs, Finset.sum_apply]
  exact sum_congr rfl fun y₀ _ ↦ h y₀

private lemma t2_split [Nonempty S] [Fintype A] {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hErg : IsOnPolicyErgodic P π) {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1)
    {γ lam α : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (τ t : ℕ) (V_k V_k0 Vπ : EuclideanSpace ℝ S) (y : TraceWindow S A τ)
    (hd1 : ‖V_k - V_k0‖ ≤ (4 * α * (t : ℝ) / (1 - γ * lam)) * (4 * ‖V_k‖ + 1))
    (hd2 : ‖V_k - V_k0‖ ≤ (3 / 5) * ‖V_k‖ + 1 / 5) :
    let F := tdLambdaTruncOp R γ lam τ
    let barF := expectedOp F (traceWindowStationary P π (onPolicyStationary P π) τ)
    2 * α * inner ℝ (V_k - V_k0) (F V_k y - barF V_k) +
        2 * α * inner ℝ (V_k0 - Vπ) ((F V_k y - F V_k0 y) + (barF V_k0 - barF V_k)) ≤
      (592 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * ‖V_k - Vπ‖ ^ 2 +
        ((728 / 10 : ℝ) * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
  intro F barF
  obtain ⟨hρ0, hρ1⟩ := p_Ioo hγ hlam
  have hden := sub_pos.mpr hρ1
  let D := 1 - γ * lam
  let C := α ^ 2 * (t : ℝ) / D ^ 2
  let u := ‖V_k - Vπ‖
  let v := 4 * ‖Vπ‖ + 1
  have hvk := norm_add_le (V_k - Vπ) Vπ
  rw [sub_add_cancel] at hvk
  have hvk0 := mid_norm_le V_k V_k0 Vπ hd2
  have hμτ :=
    isProbDist_traceWindowStationary hErg.1 hErg.2.1 (isProbDist_onPolicyStationary hErg) τ
  have hbarF_bd : ‖barF V_k‖ ≤ (3 * ‖V_k‖ + 1) / D := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z, ‖traceWindowStationary P π (onPolicyStationary P π) τ z • F V_k z‖
        ≤ ∑ z, traceWindowStationary P π (onPolicyStationary P π) τ z *
            ((3 * ‖V_k‖ + 1) / D) := sum_le_sum fun z _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hμτ.nonneg z)]
          exact mul_le_mul_of_nonneg_left (trunc_bds hR hγ hlam τ V_k z).1 (hμτ.nonneg z)
      _ = (3 * ‖V_k‖ + 1) / D := by rw [← sum_mul, hμτ.sum_eq_one, one_mul]
  have hdiff_F : ‖F V_k y - barF V_k‖ ≤ (6 * ‖V_k‖ + 2) / D := by
    linarith [norm_sub_le (F V_k y) (barF V_k), (trunc_bds hR hγ hlam τ V_k y).1,
      show (3 * ‖V_k‖ + 1) / D + (3 * ‖V_k‖ + 1) / D = (6 * ‖V_k‖ + 2) / D by ring]
  have h1 : 2 * α * inner ℝ (V_k - V_k0) (F V_k y - barF V_k) ≤
      (8 * C) * ((4 * ‖V_k‖ + 1) * (6 * ‖V_k‖ + 2)) :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul hd1 hdiff_F (norm_nonneg _) (by positivity))) (by positivity)).trans_eq
      (by dsimp [C, D]; field_simp [hden.ne']; ring)
  have hlip4 : ‖(F V_k y - F V_k0 y) + (barF V_k0 - barF V_k)‖ ≤ (4 / D) * ‖V_k - V_k0‖ := by
    have hbc : ‖barF V_k0 - barF V_k‖ ≤ ‖V_k - V_k0‖ := by
      rw [norm_sub_rev V_k V_k0]
      have := (tdLambdaContractionFactor_mem_Ioo hErg hγ hlam τ).2
      nlinarith [norm_expectedOp_tdLambdaTruncOp_sub_le hErg R hγ hlam τ V_k0 V_k,
        norm_nonneg (V_k0 - V_k)]
    have := le_mul_of_one_le_left (norm_nonneg (V_k - V_k0))
      (one_le_one_div hden (by linarith [hρ0]))
    linarith [norm_add_le (F V_k y - F V_k0 y) (barF V_k0 - barF V_k),
      norm_tdLambdaTruncOp_sub_le (R := R) hγ hlam τ V_k V_k0 y,
      show (3 / D) * ‖V_k - V_k0‖ + (1 / D) * ‖V_k - V_k0‖ = (4 / D) * ‖V_k - V_k0‖ by ring]
  have h2 : 2 * α * inner ℝ (V_k0 - Vπ) ((F V_k y - F V_k0 y) + (barF V_k0 - barF V_k)) ≤
      (32 * C) * (((8 / 5) * u + (1 / 4) * v) * (4 * ‖V_k‖ + 1)) :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans (mul_le_mul hvk0
      (hlip4.trans (mul_le_mul_of_nonneg_left hd1 (by positivity))) (norm_nonneg _)
      (by change 0 ≤ (8 / 5) * u + (1 / 4) * v; dsimp [u, v]; positivity)))
      (by positivity)).trans_eq (by dsimp [C, D]; field_simp [hden.ne']; ring)
  have ha : 4 * ‖V_k‖ + 1 ≤ 4 * u + v := by dsimp [u, v]; linarith
  have hb : 6 * ‖V_k‖ + 2 ≤ 6 * u + 2 * v := by dsimp [u, v]; linarith [norm_nonneg Vπ]
  have := mul_le_mul ha hb (by positivity) (by positivity)
  have := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ (8 / 5) * u + (1 / 4) * v by dsimp [u, v]; positivity)
  have hqc := mul_le_mul_of_nonneg_left (show
    8 * ((4 * ‖V_k‖ + 1) * (6 * ‖V_k‖ + 2)) +
        32 * (((8 / 5) * u + (1 / 4) * v) * (4 * ‖V_k‖ + 1)) ≤
      592 * u ^ 2 + (728 / 10 : ℝ) * v ^ 2 by nlinarith [sq_nonneg (u - v / 2)])
    (by positivity : 0 ≤ C)
  have hcomb : (8 * C) * ((4 * ‖V_k‖ + 1) * (6 * ‖V_k‖ + 2)) +
      (32 * C) * (((8 / 5) * u + (1 / 4) * v) * (4 * ‖V_k‖ + 1)) =
      C * (8 * ((4 * ‖V_k‖ + 1) * (6 * ‖V_k‖ + 2)) +
        32 * (((8 / 5) * u + (1 / 4) * v) * (4 * ‖V_k‖ + 1))) := by ring
  have hrhs : C * (592 * u ^ 2 + (728 / 10 : ℝ) * v ^ 2) =
      (592 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * ‖V_k - Vπ‖ ^ 2 +
        ((728 / 10 : ℝ) * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
    dsimp only [C, D, u, v]; ring
  linarith

/-- Expected drift bound on term (2) for all $k \ge t_\alpha(\mathcal{M}_S) + 2\tau + 1$. -/
theorem integral_tdLambda_drift_term2_le [Nonempty S] [Fintype A] [Nonempty A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsOnPolicyErgodic P π)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ lam α : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (V₀ : EuclideanSpace ℝ S) (τ k : ℕ)
    (hk : (mdpPolicyTransitionMatrix P π).mixingTime (onPolicyStationary P π) α + 2 * τ + 1 ≤ k)
    (hwin : α * (((mdpPolicyTransitionMatrix P π).mixingTime
      (onPolicyStationary P π) α + τ + 1 : ℕ) : ℝ) ≤ (1 - γ * lam) / 16) :
    let V := tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀
    let Vπ := (WithLp.toLp 2 (mdpPolicyValue P R γ π) : EuclideanSpace ℝ S)
    let barF := expectedOp (tdLambdaTruncOp R γ lam τ)
      (traceWindowStationary P π (onPolicyStationary P π) τ)
    let t := (mdpPolicyTransitionMatrix P π).mixingTime (onPolicyStationary P π) α + τ + 1
    ∫ ω, 2 * α * inner ℝ (V k ω - Vπ)
        (tdLambdaTruncOp R γ lam τ (V k ω) (trajTraceWindow S_seq A_seq τ k ω) - barF (V k ω))
        ∂μ ≤
      (662 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (∫ ω, ‖V k ω - Vπ‖ ^ 2 ∂μ) +
        (102 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
  classical
  intro V Vπ barF t
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by dsimp only [t]; omega)
  let F := tdLambdaTruncOp R γ lam τ
  let Y := trajTraceWindow S_seq A_seq τ
  let μτ := traceWindowStationary P π (onPolicyStationary P π) τ
  have hPrim := (isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr ⟨hErg.2.2.1, hErg.2.2.2⟩
  have htv_t (y : TraceWindow S A τ) : tvDistVec (((traceWindowMatrix P π τ) ^ t) y) μτ ≤ α :=
    (tvDistVec_pow_row_le_maxTvDist _ _ _ y).trans <| by
      dsimp only [t, μτ]
      rw [maxTvDist_traceWindowMatrix_add hErg.1 hErg.2.1 _ τ]
      exact hPrim.maxTvDist_mixingTime_le
        (isStochasticMatrix_mdpPolicyTransitionMatrix hErg.1 hErg.2.1)
        (isStationaryMeasure_onPolicyStationary hErg) (isProbDist_onPolicyStationary hErg) hα
  let k0 := k - t
  have hτk : τ ≤ k := by omega
  have hdrift := norm_tdLambdaIterate_sub_le hR hγ hlam hα.le S_seq A_seq V₀ (Nat.sub_le k t)
    le_rfl (by rw [show k - k0 = t by omega]; exact hwin)
  let vkOf (x : Hist S A (k + 1)) := itHist R γ lam (fun _ ↦ α) V₀ k (histAt (Nat.le_succ k) x)
  let vk0Of (x : Hist S A (k + 1)) := itHist R γ lam (fun _ ↦ α) V₀ k0 (histAt (by omega) x)
  let ykOf (x : Hist S A (k + 1)) := fullWindowSuffix hτk (fullWinOfHist x)
  have hvkOf (ω) : vkOf (trajHist S_seq A_seq (k + 1) ω) = V k ω :=
    itHist_trajHist R γ lam _ S_seq A_seq V₀ k ω
  have hvk0Of (ω) : vk0Of (trajHist S_seq A_seq (k + 1) ω) = V k0 ω :=
    itHist_trajHist R γ lam _ S_seq A_seq V₀ k0 ω
  let φ8082 (x : Hist S A (k + 1)) :=
    2 * α * inner ℝ (vkOf x - vk0Of x) (F (vkOf x) (ykOf x) - barF (vkOf x)) +
      2 * α * inner ℝ (vk0Of x - Vπ)
        ((F (vkOf x) (ykOf x) - F (vk0Of x) (ykOf x)) + (barF (vk0Of x) - barF (vkOf x)))
  let T8082 (ω) := φ8082 (trajHist S_seq A_seq (k + 1) ω)
  have hsq_int : Integrable (fun ω ↦ ‖V k ω - Vπ‖ ^ 2) μ :=
    (int_hist hT (k + 1) fun x ↦ ‖vkOf x - Vπ‖ ^ 2).congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [hvkOf ω])
  have hT8082_int : Integrable T8082 μ := int_hist hT (k + 1) φ8082
  let φ (x : Hist S A k0) (y₀ : TraceWindow S A τ) :=
    2 * α * inner ℝ (itHist R γ lam (fun _ ↦ α) V₀ k0 x - Vπ)
      (F (itHist R γ lam (fun _ ↦ α) V₀ k0 x) y₀ - barF (itHist R γ lam (fun _ ↦ α) V₀ k0 x))
  obtain ⟨hT81_int, hce_sum⟩ := ce_tw_lag hErg.1 hErg.2.1 hT (τ := τ) (k := k) (t := t)
    (by omega) ((meas_trajHist hT k0).mono (𝒢.mono (Nat.le_succ k0)) le_rfl) φ
  have hT81_pt (ω : Ω) : (∑ y₀ : TraceWindow S A τ,
      φ (trajHist S_seq A_seq k0 ω) y₀ * ((traceWindowMatrix P π τ ^ t) (Y k0 ω)) y₀) ≤
      (70 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * ‖V k ω - Vπ‖ ^ 2 +
        ((292 / 10 : ℝ) * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
    let PYt := ((traceWindowMatrix P π τ) ^ t) (Y k0 ω)
    have hPYt_row :=
      ((isStochasticMatrix_traceWindowMatrix hErg.1 hErg.2.1 τ).pow t).row_sum (Y k0 ω)
    have hsum_eq : (∑ y₀, φ (trajHist S_seq A_seq k0 ω) y₀ * PYt y₀) =
        2 * α * inner ℝ (V k0 ω - Vπ) (∑ y₀, (PYt y₀ - μτ y₀) • F (V k0 ω) y₀) := by
      simp_rw [φ, itHist_trajHist R γ lam _ S_seq A_seq V₀ k0 ω]
      dsimp only [barF, F]
      rw [expectedOp_apply, sum_congr rfl fun y₀ _ ↦
        show (2 * α * inner ℝ (V k0 ω - Vπ) _) * PYt y₀ =
          2 * α * inner ℝ (V k0 ω - Vπ) (PYt y₀ • _) by rw [inner_smul_right]; ring,
        ← mul_sum, ← inner_sum]
      congr 2
      simp_rw [smul_sub, sub_smul, sum_sub_distrib]
      rw [← sum_smul, hPYt_row, one_smul]
    have htv_bd : ‖∑ y₀, (PYt y₀ - μτ y₀) • F (V k0 ω) y₀‖ ≤
        (2 * α / (1 - γ * lam)) * (3 * ‖V k0 ω‖ + 1) := by
      have h1 : ‖∑ y₀, (PYt y₀ - μτ y₀) • F (V k0 ω) y₀‖ ≤
          (∑ y₀, |PYt y₀ - μτ y₀|) * ((3 * ‖V k0 ω‖ + 1) / (1 - γ * lam)) := by
        rw [sum_mul]
        exact (norm_sum_le _ _).trans (sum_le_sum fun y₀ _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (trunc_bds hR hγ hlam τ _ _).1 (abs_nonneg _))
      have h2 : ∑ y₀, |PYt y₀ - μτ y₀| ≤ 2 * α := by
        rw [show ∑ y₀, |PYt y₀ - μτ y₀| = 2 * tvDistVec PYt μτ by rw [tvDistVec_apply]; ring]
        linarith [htv_t (Y k0 ω)]
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
    let u := ‖V k ω - Vπ‖
    let v := 4 * ‖Vπ‖ + 1
    obtain ⟨_, hd2⟩ := hdrift ω
    change ‖V k ω - V k0 ω‖ ≤ (3 / 5) * ‖V k ω‖ + 1 / 5 at hd2
    have hvk := norm_add_le (V k ω - Vπ) Vπ
    rw [sub_add_cancel] at hvk
    have hvk0_vπ := mid_norm_le (V k ω) (V k0 ω) Vπ hd2
    have hvk0 : ‖V k0 ω‖ ≤ (8 / 5) * ‖V k ω‖ + 1 / 5 := by
      have ht := norm_add_le (V k0 ω - V k ω) (V k ω)
      rw [sub_add_cancel, norm_sub_rev] at ht
      linarith
    have hprod81 : (3 * ‖V k0 ω‖ + 1) * ‖V k0 ω - Vπ‖ ≤
        (35 / 2 : ℝ) * u ^ 2 + (73 / 10 : ℝ) * v ^ 2 := by
      have := mul_le_mul (show 3 * ‖V k0 ω‖ + 1 ≤ 6 * u + 2 * v by
          dsimp [u, v]; linarith [norm_nonneg (V k ω - Vπ), norm_nonneg Vπ])
        hvk0_vπ (norm_nonneg _) (by dsimp [u, v]; positivity)
      nlinarith [sq_nonneg (u - v / 2)]
    have hρ0 := (p_Ioo hγ hlam).1
    have hc : 4 * α ^ 2 / (1 - γ * lam) ≤ 4 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2 := by
      rw [div_le_div_iff₀ hden (sq_pos_of_pos hden), sq]
      have := mul_le_mul_of_nonneg_right (show 1 - γ * lam ≤ (t : ℝ) by linarith) hden.le
      nlinarith [sq_nonneg α]
    rw [hsum_eq]
    exact (((mul_le_mul_of_nonneg_left ((real_inner_le_norm (V k0 ω - Vπ) _).trans
      (mul_le_mul_of_nonneg_left htv_bd (norm_nonneg _))) (by positivity)).trans_eq
      (show _ = (4 * α ^ 2 / (1 - γ * lam)) * ((3 * ‖V k0 ω‖ + 1) * ‖V k0 ω - Vπ‖) by ring)).trans
      (mul_le_mul hc hprod81 (mul_nonneg (by linarith [norm_nonneg (V k0 ω)]) (norm_nonneg _))
        (by positivity))).trans_eq (by ring)
  have hint_T81 : ∫ ω, φ (trajHist S_seq A_seq k0 ω) (Y k ω) ∂μ ≤
      (70 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (∫ ω, ‖V k ω - Vπ‖ ^ 2 ∂μ) +
        ((292 / 10 : ℝ) * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
    rw [← integral_condExp (𝒢.le (k0 + 1)), integral_congr_ae hce_sum]
    exact int_le_aff (integrable_condExp.congr hce_sum) hsq_int hT81_pt
  have hykOf (ω) : ykOf (trajHist S_seq A_seq (k + 1) ω) = Y k ω :=
    fullWindowSuffix_trajFullWindow S_seq A_seq hτk ω
  have hint_T8082 := int_le_aff hT8082_int hsq_int fun ω ↦ by
    obtain ⟨hd1, hd2⟩ := hdrift ω
    rw [show k - (k - t) = t by omega] at hd1
    dsimp only [T8082, φ8082]
    rw [hvkOf ω, hvk0Of ω, hykOf ω]
    exact t2_split hErg hR hγ hlam hα τ t (V k ω) (V k0 ω) Vπ (Y k ω) hd1 hd2
  rw [show (fun ω ↦ 2 * α * inner ℝ (V k ω - Vπ) (F (V k ω) (Y k ω) - barF (V k ω))) =
      fun ω ↦ T8082 ω + φ (trajHist S_seq A_seq k0 ω) (Y k ω) from funext fun ω ↦ by
    dsimp only [T8082, φ8082, φ]
    rw [hvkOf ω, hvk0Of ω, hykOf ω, itHist_trajHist R γ lam _ S_seq A_seq V₀ k0 ω]
    rw [show V k ω - Vπ = (V k ω - V k0 ω) + (V k0 ω - Vπ) by abel, inner_add_left]
    nth_rw 2 [show F (V k ω) (Y k ω) - barF (V k ω) =
      (F (V k0 ω) (Y k ω) - barF (V k0 ω)) +
        ((F (V k ω) (Y k ω) - F (V k0 ω) (Y k ω)) + (barF (V k0 ω) - barF (V k ω))) by abel]
    rw [inner_add_right]
    ring, integral_add hT8082_int hT81_int]
  exact (add_le_add hint_T8082 hint_T81).trans_eq (by ring)

private lemma res_sum_le {R : S → A → ℝ} (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ lam α : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {m τ t : ℕ} (hτ : τ ≤ m) (ht : 1 ≤ t) (hlevel : (γ * lam) ^ (τ + 1) ≤ α)
    (V Vπ : EuclideanSpace ℝ S) (y : (Fin (m + 1) → S) × A × S) :
    let yτ := fullWindowSuffix hτ y
    α ^ 2 * ‖tdLambdaTruncOp R γ lam τ V yτ - V‖ ^ 2 +
        α ^ 2 * ‖tdLambdaFullOp R γ lam m V y - tdLambdaTruncOp R γ lam τ V yτ‖ ^ 2 +
        2 * α * inner ℝ (V - Vπ) (tdLambdaFullOp R γ lam m V y - tdLambdaTruncOp R γ lam τ V yτ) +
        2 * α ^ 2 * inner ℝ (tdLambdaTruncOp R γ lam τ V yτ - V)
          (tdLambdaFullOp R γ lam m V y - tdLambdaTruncOp R γ lam τ V yτ) ≤
      (120 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * ‖V - Vπ‖ ^ 2 +
        (12 * α ^ 2 * (t : ℝ) / (1 - γ * lam) ^ 2) * (4 * ‖Vπ‖ + 1) ^ 2 := by
  intro yτ
  have hρ0 := (p_Ioo hγ hlam).1
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  let U := α ^ 2 * ‖V - Vπ‖ ^ 2
  let W := α ^ 2 * (4 * ‖Vπ‖ + 1) ^ 2
  let D := 1 - γ * lam
  have hU0 : 0 ≤ U := by positivity
  have hW0 : 0 ≤ W := by positivity
  have h346eq : 104 * (U * (1 / D ^ 2)) + 8 * (W * (1 / D ^ 2)) =
      (32 * α ^ 2 / D ^ 2 * ‖V - Vπ‖ ^ 2 + 2 * α ^ 2 / D ^ 2 * (4 * ‖Vπ‖ + 1) ^ 2) +
        (8 * α ^ 2 / D ^ 2 * ‖V - Vπ‖ ^ 2 + 2 * α ^ 2 / D ^ 2 * (4 * ‖Vπ‖ + 1) ^ 2) +
          (64 * α ^ 2 / D ^ 2 * ‖V - Vπ‖ ^ 2 + 4 * α ^ 2 / D ^ 2 * (4 * ‖Vπ‖ + 1) ^ 2) := by
    dsimp [U, W, D]; ring
  have h346 := (add_le_add (add_le_add (tdLambda_drift_term3_le hR hγ hlam α τ V Vπ yτ)
    (tdLambda_drift_term4_le hR hγ hlam hα0 hα1 hτ hlevel V Vπ y))
    (tdLambda_drift_term6_le hR hγ hlam hα1 hτ hlevel V Vπ y)).trans_eq h346eq.symm
  have h5eq : 16 * (U * (1 / D)) + 4 * (W * (1 / D)) =
      16 * α ^ 2 / D * ‖V - Vπ‖ ^ 2 + 4 * α ^ 2 / D * (4 * ‖Vπ‖ + 1) ^ 2 := by
    dsimp [U, W, D]; ring
  have h5 := (tdLambda_drift_term5_le hR hγ hlam hα0 hτ hlevel V Vπ y).trans_eq h5eq.symm
  have hDt : D ≤ (t : ℝ) := by dsimp [D]; linarith
  have hd : 1 / D ≤ (t : ℝ) / D ^ 2 := by
    rw [div_le_div_iff₀ hden (sq_pos_of_pos hden), one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hDt hden.le]
  have hs : 1 / D ^ 2 ≤ (t : ℝ) / D ^ 2 := div_le_div_of_nonneg_right ht1 (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hs hU0
  have h2 := mul_le_mul_of_nonneg_left hs hW0
  have h3 := mul_le_mul_of_nonneg_left hd hU0
  have h4 := mul_le_mul_of_nonneg_left hd hW0
  have hfin : 120 * (U * ((t : ℝ) / D ^ 2)) + 12 * (W * ((t : ℝ) / D ^ 2)) =
      120 * α ^ 2 * (t : ℝ) / D ^ 2 * ‖V - Vπ‖ ^ 2 +
        12 * α ^ 2 * (t : ℝ) / D ^ 2 * (4 * ‖Vπ‖ + 1) ^ 2 := by
    dsimp [U, W, D]; ring
  linarith

/-- Finite-sample MSE bound for constant-step-size on-policy $\mathrm{TD}(\lambda)$. -/
theorem tdLambda_finite_sample_bound [Nonempty S] [Fintype A] [Nonempty A] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hErg : IsOnPolicyErgodic P π)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ lam α : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (V₀ : EuclideanSpace ℝ S)
    (hstep : α * (((mdpPolicyTransitionMatrix P π).mixingTime (onPolicyStationary P π) α +
      2 * tdLambdaTruncLevel γ lam α + 1 : ℕ) : ℝ) ≤ (1 / 782) * (1 - tdLambdaContractionFactor
      P π γ lam (tdLambdaTruncLevel γ lam α)) * (1 - γ * lam) ^ 2)
    {k : ℕ} (hk : (mdpPolicyTransitionMatrix P π).mixingTime (onPolicyStationary P π) α +
      2 * tdLambdaTruncLevel γ lam α + 1 ≤ k) :
    let τ := tdLambdaTruncLevel γ lam α
    let t_α := (mdpPolicyTransitionMatrix P π).mixingTime (onPolicyStationary P π) α
    let β₄ := tdLambdaContractionFactor P π γ lam τ
    let Vπ := (WithLp.toLp 2 (mdpPolicyValue P R γ π) : EuclideanSpace ℝ S)
    ∫ ω, ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ‖ ^ 2 ∂μ ≤
      tdLambdaConstC1 V₀ Vπ * (1 - (1 - β₄) * α) ^ (k - (t_α + 2 * τ + 1)) +
        tdLambdaConstC2 Vπ * (α * ((t_α + τ + 1 : ℕ) : ℝ)) / ((1 - γ * lam) ^ 2 * (1 - β₄)) := by
  classical
  intro τ t_α β₄ Vπ
  have hden := sub_pos.mpr (p_Ioo hγ hlam).2
  have hβ := tdLambdaContractionFactor_mem_Ioo hErg hγ hlam τ
  have h1β0 : 0 < 1 - β₄ := sub_pos.mpr hβ.2
  have h1β1 : 1 - β₄ < 1 := by linarith [hβ.1]
  let k₀ := t_α + 2 * τ + 1
  let t := t_α + τ + 1
  let D := 1 - γ * lam
  let C := α ^ 2 * (t : ℝ) / D ^ 2
  let v := (4 * ‖Vπ‖ + 1) ^ 2
  let V := tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀
  let F := tdLambdaTruncOp R γ lam τ
  let Y := trajTraceWindow S_seq A_seq τ
  let barF := expectedOp F (traceWindowStationary P π (onPolicyStationary P π) τ)
  have hρ0 := (p_Ioo hγ hlam).1
  have hk0_pos : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (show 1 ≤ k₀ by omega)
  have ht_le_k0 : (t : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (show t ≤ k₀ by omega)
  have hden_sq : D ^ 2 ≤ D := by dsimp [D]; nlinarith [hden.le]
  have hαk0_win : α * (k₀ : ℝ) ≤ D / 16 := by nlinarith [sq_nonneg D]
  have hαt_win : α * (t : ℝ) ≤ D / 16 := by nlinarith [hα.le]
  have hα1 : α ≤ 1 := by nlinarith [hα.le]
  have hlevel := tdLambdaTruncLevel_spec hγ hlam hα
  let e (m : ℕ) := ∫ ω, ‖V m ω - Vπ‖ ^ 2 ∂μ
  have hinit : e k₀ ≤ tdLambdaConstC1 V₀ Vπ := by
    have hint0 : Integrable (fun ω ↦ ‖V k₀ ω - Vπ‖ ^ 2) μ :=
      (int_hist hT k₀ fun x ↦ ‖itHist R γ lam (fun _ ↦ α) V₀ k₀ x - Vπ‖ ^ 2).congr
        (Eventually.of_forall fun ω ↦ by dsimp only [V]; rw [itHist_trajHist])
    refine (integral_mono hint0 (integrable_const (tdLambdaConstC1 V₀ Vπ)) fun ω ↦ ?_).trans_eq
      (by simp [Measure.real_def])
    have h1 := norm_tdLambdaIterate_sub_init_le hR hγ hlam hα.le S_seq A_seq V₀ hαk0_win ω
    have ht := norm_add_le (V₀ - Vπ) (V k₀ ω - V₀)
    rw [sub_add_sub_cancel'] at ht
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hrec (m : ℕ) (hm : k₀ ≤ m) : e (m + 1) ≤ (1 - (1 - β₄) * α) * e m + 114 * C * v := by
    have hτm : τ ≤ m := by omega
    let Ffull := tdLambdaFullOp R γ lam m
    let Yf := trajFullWindow S_seq A_seq m
    let vmOf (x : Hist S A (m + 1)) := itHist R γ lam (fun _ ↦ α) V₀ m (histAt (Nat.le_succ m) x)
    let yτOf (x : Hist S A (m + 1)) := fullWindowSuffix hτm (fullWinOfHist x)
    let φ₀ (x : Hist S A (m + 1)) := ‖vmOf x - Vπ‖ ^ 2
    let φ₁ (x : Hist S A (m + 1)) := 2 * α * inner ℝ (vmOf x - Vπ) (barF (vmOf x) - vmOf x)
    let φ₂ (x : Hist S A (m + 1)) :=
      2 * α * inner ℝ (vmOf x - Vπ) (F (vmOf x) (yτOf x) - barF (vmOf x))
    let φ_res (x : Hist S A (m + 1)) :=
      α ^ 2 * ‖F (vmOf x) (yτOf x) - vmOf x‖ ^ 2 +
        α ^ 2 * ‖Ffull (vmOf x) (fullWinOfHist x) - F (vmOf x) (yτOf x)‖ ^ 2 +
        2 * α * inner ℝ (vmOf x - Vπ) (Ffull (vmOf x) (fullWinOfHist x) - F (vmOf x) (yτOf x)) +
        2 * α ^ 2 * inner ℝ (F (vmOf x) (yτOf x) - vmOf x)
          (Ffull (vmOf x) (fullWinOfHist x) - F (vmOf x) (yτOf x))
    let f₀ ω := φ₀ (trajHist S_seq A_seq (m + 1) ω)
    let f₁ ω := φ₁ (trajHist S_seq A_seq (m + 1) ω)
    let f₂ ω := φ₂ (trajHist S_seq A_seq (m + 1) ω)
    let f_res ω := φ_res (trajHist S_seq A_seq (m + 1) ω)
    have hvm (ω) : vmOf (trajHist S_seq A_seq (m + 1) ω) = V m ω :=
      itHist_trajHist R γ lam _ S_seq A_seq V₀ m ω
    have hyτ (ω) : yτOf (trajHist S_seq A_seq (m + 1) ω) = Y m ω :=
      fullWindowSuffix_trajFullWindow S_seq A_seq hτm ω
    have hyf (ω) : fullWinOfHist (trajHist S_seq A_seq (m + 1) ω) = Yf ω := rfl
    have hf0 (ω) : f₀ ω = ‖V m ω - Vπ‖ ^ 2 := by dsimp [f₀, φ₀]; rw [hvm ω]
    have hpt_eq : (fun ω ↦ ‖V (m + 1) ω - Vπ‖ ^ 2) = fun ω ↦ ((f₀ ω + f₁ ω) + f₂ ω) + f_res ω :=
      funext fun ω ↦ by
        have hup := tdLambdaIterate_succ_eq_truncOp_add R γ lam (fun _ ↦ α) S_seq A_seq V₀ τ m ω
        have hd := tdLambda_lyapunov_decomp (V m ω) Vπ (Ffull (V m ω) (Yf ω)) (F (V m ω) (Y m ω))
          (barF (V m ω)) α
        change ‖tdLambdaIterate R γ lam (fun _ ↦ α) S_seq A_seq V₀ (m + 1) ω - Vπ‖ ^ 2 = _
        rw [hup]
        dsimp only [f₀, f₁, f₂, f_res, φ₀, φ₁, φ₂, φ_res, V, F, Y, Ffull, Yf]
        rw [hvm ω, hyτ ω, hyf ω]
        exact hd.trans (by ring)
    have hi0 := int_hist hT (m + 1) φ₀
    have hi1 := int_hist hT (m + 1) φ₁
    have hi2 := int_hist hT (m + 1) φ₂
    have hi_res := int_hist hT (m + 1) φ_res
    change ∫ ω, ‖V (m + 1) ω - Vπ‖ ^ 2 ∂μ ≤
      (1 - (1 - β₄) * α) * (∫ ω, ‖V m ω - Vπ‖ ^ 2 ∂μ) + 114 * C * v
    rw [show (∫ ω, ‖V m ω - Vπ‖ ^ 2 ∂μ) = ∫ ω, f₀ ω ∂μ from
        integral_congr_ae (Eventually.of_forall fun ω ↦ (hf0 ω).symm),
      hpt_eq,
      show ∫ ω, (((f₀ ω + f₁ ω) + f₂ ω) + f_res ω) ∂μ =
          (∫ ω, f₀ ω ∂μ) + (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (∫ ω, f_res ω ∂μ) by
        have h1 := integral_add ((hi0.add hi1).add hi2) hi_res
        have h2 := integral_add (hi0.add hi1) hi2
        have h3 := integral_add hi0 hi1
        simp only [Pi.add_apply] at h1 h2 h3
        linarith]
    have hb1 : ∫ ω, f₁ ω ∂μ ≤ (-2 * α * (1 - β₄)) * ∫ ω, f₀ ω ∂μ :=
      (integral_mono hi1 (hi0.const_mul _) fun ω ↦ by
        dsimp only [f₁, φ₁]
        rw [hvm ω]
        exact (tdLambda_drift_term1_le hErg R hγ hlam hα.le τ (V m ω)).trans_eq
          (by dsimp only [φ₀]; rw [hvm ω])).trans_eq (integral_const_mul _ _)
    have hb2 : ∫ ω, f₂ ω ∂μ ≤ (662 * C) * (∫ ω, f₀ ω ∂μ) + 102 * C * v := by
      have hraw := integral_tdLambda_drift_term2_le hErg hT hR hγ hlam hα V₀ τ m hm hαt_win
      dsimp only [f₂, φ₂, C, D, v]
      simp_rw [hvm, hyτ, hf0]
      exact hraw.trans_eq (by ring)
    have hb_res : ∫ ω, f_res ω ∂μ ≤ (120 * C) * (∫ ω, f₀ ω ∂μ) + 12 * C * v :=
      int_le_aff hi_res hi0 fun ω ↦ by
        dsimp only [f_res, φ_res, C, D, v]
        rw [hvm ω, hyτ ω, hyf ω]
        exact (res_sum_le hR hγ hlam hα.le hα1 hτm (show 1 ≤ t by dsimp only [t]; omega) hlevel
          (V m ω) Vπ (Yf ω)).trans_eq (by dsimp only [φ₀]; rw [hvm ω]; ring)
    have hE0 : 0 ≤ ∫ ω, f₀ ω ∂μ := integral_nonneg fun ω ↦ by dsimp [f₀, φ₀]; positivity
    have h782 : 782 * C ≤ (1 - β₄) * α := by
      dsimp only [C]
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hden)]
      have : α * (t : ℝ) ≤ (1 / 782) * (1 - β₄) * D ^ 2 := by nlinarith
      nlinarith [sq_nonneg D]
    have := mul_le_mul_of_nonneg_right h782 hE0
    linarith
  have hr0 : 0 ≤ 1 - (1 - β₄) * α := by nlinarith
  have hr1 : 1 - (1 - β₄) * α < 1 := by nlinarith
  have hunroll := geom_rec_le (e := e) hr0 hr1 (by positivity) k₀ hrec (k - k₀)
  rw [Nat.add_sub_of_le hk] at hunroll
  have ht1 := (mul_le_mul_of_nonneg_left hinit (pow_nonneg hr0 (k - k₀))).trans_eq (mul_comm _ _)
  have ht2 : (114 * C * v) / (1 - (1 - (1 - β₄) * α)) =
      tdLambdaConstC2 Vπ * (α * (t : ℝ)) / (D ^ 2 * (1 - β₄)) := by
    dsimp [tdLambdaConstC2, C, D, v]
    field_simp [hden.ne', h1β0.ne', hα.ne']
    ring
  linarith

end FiniteSample
end Papers.arxiv_2102_01567
end
