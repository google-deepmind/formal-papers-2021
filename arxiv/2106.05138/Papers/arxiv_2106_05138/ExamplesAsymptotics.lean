module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05138.InitialSteps
public import Papers.arxiv_2106_05138.SelfSimilarPde

/-!
# Numerical Examples, Large-$m$ Asymptotics, and Complexity Comparison

Formalizes all formalizable mathematical content of Section 4
of Okrasińska-Płociniczak and Płociniczak (`arXiv:2106.05138v2`):

1. **Section 4.1 — Exact Constant Benchmark**: exact constant
   solution `constantBenchmarkSol`, evaluation at $(\gamma, m) = (0, 1)$, and zero numerical error
   of the second-order quadrature scheme with exact starting steps across the grid.
2. **Section 4.2 — Nonlinear Test Kernel**: continuity, two-sided $\sqrt{z - s}$ bounds with
   $K_- = 1/2$ and $K_+ = 1$, and convergence-threshold bounds $\mu_m \le 60 / (m + 1)$ yielding
   $\mu_m < 3$ for $m > 19$ and $\mu_m < 1$ for $m > 59$.
3. **Section 4.3 — Anomalous Diffusion Large-$m$ Asymptotics**: uniform-in-$m$ kernel ratio bounds
   $K_+ / V_- = O(1)$, $\mu_m = O(m^{-1})$ across Dirichlet, Neumann, and Robin boundary conditions,
   profile norm asymptotics $\|y\| = O((1 + m)^{1/m}) = O(1)$, left boundary and interior
   derivative decay $O((m + 1)^{-1})$, and wetting-front asymptotics $\eta^*_D \asymp m^{-1/2}$ and
   $\eta^*_N, \eta^*_R \asymp 1$.
4. **Section 4.4 — Temporal Complexity Comparison**: operation counts `volterraSchemeOps` and
   `fdL1SchemeOps`, tolerance-based complexity $O(\varepsilon^{-1})$ vs.
   $\Theta(\varepsilon^{-2/(2-\alpha)})$, and asymptotic speedup $\to 0$ as $\varepsilon \to 0^+$.

## Main declarations

* `Papers.arxiv_2106_05138.constantBenchmarkSol`,
  `Papers.arxiv_2106_05138.constantBenchmarkSol_gamma0_m1`,
  `Papers.arxiv_2106_05138.explicitVolterraSeq_unit_const_error_zero`: exact constant
  benchmark for Section 4.1.
* `Papers.arxiv_2106_05138.sec42Kernel`,
  `Papers.arxiv_2106_05138.continuousOn_sec42Kernel`,
  `Papers.arxiv_2106_05138.sec42Kernel_bounds`,
  `Papers.arxiv_2106_05138.sec42_mu_lt_one_large_m`: nonlinear test kernel and large-$m$
  convergence-threshold estimates for Section 4.2.
* `Papers.arxiv_2106_05138.pme_mu_asymptotics_dirichlet`,
  `Papers.arxiv_2106_05138.pme_mu_asymptotics_neumann`,
  `Papers.arxiv_2106_05138.pme_mu_asymptotics_robin`,
  `Papers.arxiv_2106_05138.pmeVolterraProfile_norm_asymptotics`,
  `Papers.arxiv_2106_05138.dirichletWettingFront_asymptotics`,
  `Papers.arxiv_2106_05138.derivWithin_pmeVolterraProfile_one_asymptotics`,
  `Papers.arxiv_2106_05138.neumannWettingFront_asymptotics`,
  `Papers.arxiv_2106_05138.robinWettingFront_asymptotics`: Section 4.3 large-$m$
  asymptotics.
* `Papers.arxiv_2106_05138.fdL1Weight`,
  `Papers.arxiv_2106_05138.sum_fdL1Weight`,
  `Papers.arxiv_2106_05138.scheme_history_sum_counts`,
  `Papers.arxiv_2106_05138.volterraSchemeOps`,
  `Papers.arxiv_2106_05138.fdL1SchemeOps`,
  `Papers.arxiv_2106_05138.volterraSchemeOps_bigO_inv_eps`,
  `Papers.arxiv_2106_05138.fdL1SchemeOps_theta_rpow`,
  `Papers.arxiv_2106_05138.volterra_asymptotically_faster_than_fdL1`: Section 4.4 L1 weights,
  history operation sums, temporal complexity bounds, and asymptotic speedup.

## Source correspondence

`arXiv:2106.05138v2` (`main3.tex`, Section 4):
* Section 4.1: `constantBenchmarkSol`,
  `constantBenchmarkSol_gamma0_m1`, `explicitVolterraSeq_unit_const_error_zero`.
* Section 4.2: `sec42Kernel`, `continuousOn_sec42Kernel`, `sec42Kernel_bounds`,
  `sec42_mu_lt_one_large_m`.
* Section 4.3: `pme_mu_asymptotics_dirichlet`, `pme_mu_asymptotics_neumann`,
  `pme_mu_asymptotics_robin`, `pmeVolterraProfile_norm_asymptotics`,
  `dirichletWettingFront_asymptotics`, `derivWithin_pmeVolterraProfile_one_asymptotics`,
  `neumannWettingFront_asymptotics`, `robinWettingFront_asymptotics`.
* Section 4.4: `fdL1Weight`, `sum_fdL1Weight`, `scheme_history_sum_counts`, `volterraSchemeOps`,
  `fdL1SchemeOps`, `volterraSchemeOps_bigO_inv_eps`, `fdL1SchemeOps_theta_rpow`,
  `volterra_asymptotically_faster_than_fdL1`.

## Formalization Notes

None (discrepancies in Sections 4.2 and 4.3 are recorded in `ErrataWitnesses`).
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped Topology

private lemma beta_antitone_right {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    ProbabilityTheory.beta a b₂ ≤ ProbabilityTheory.beta a b₁ := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb₂,
    ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb₁,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb₂⟩)
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb₁⟩)
    measurableSet_Ioo fun t ht ↦ ?_
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t1 : 1 - t < 1 := sub_lt_self 1 ht.1
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge h1t0 h1t1.le (by linarith))
    (Real.rpow_nonneg ht.1.le _)

/-! ### 1. Section 4.1 — Exact Constant Benchmark -/

/-- Exact constant benchmark solution $v(z) = (\beta(\gamma + 1, (\gamma + 1)/m + 1))^{1/m}$
of the peeled Volterra equation for the unit power kernel $K(z, s) = (z - s)^\gamma$. -/
noncomputable def constantBenchmarkSol (γ m : ℝ) : ℝ :=
  (powerVolterraBetaConst 1 γ m) ^ (1 / m)

/-- Definitional unfolding of `constantBenchmarkSol`. -/
lemma constantBenchmarkSol_def (γ m : ℝ) :
    constantBenchmarkSol γ m = (powerVolterraBetaConst 1 γ m) ^ (1 / m) := rfl

@[simp, grind =] theorem constantBenchmarkSol_apply (γ m : ℝ) :
    constantBenchmarkSol γ m = (powerVolterraBetaConst 1 γ m) ^ (1 / m) := rfl

/-- Exact evaluation `constantBenchmarkSol 0 1 = 1 / 2` at $\gamma = 0, m = 1$. -/
theorem constantBenchmarkSol_gamma0_m1 : constantBenchmarkSol 0 1 = 1 / 2 := by
  rw [constantBenchmarkSol_def, powerVolterraBetaConst_def]
  norm_num [ProbabilityTheory.beta_one_left, Real.rpow_one]

/-- Exact zero-error reproduction for the unit power kernel: for
$\gamma \ge 0$, $m > 0$, $N \ge 1$, and $K(z, s) = (z - s)^\gamma$, `constantBenchmarkSol γ m`
solves `IsPeeledVolterraSolOn K m γ 1`, is recovered identically by the starting-step
formulas, and has zero numerical error across all grid nodes $n \le N$. -/
theorem explicitVolterraSeq_unit_const_error_zero {γ m : ℝ} {N : ℕ}
    (hγ : 0 ≤ γ) (hm : 0 < m) (hN : 1 ≤ N) :
    let K : ℝ → ℝ → ℝ := fun z s ↦ (z - s) ^ γ
    let c := constantBenchmarkSol γ m
    IsPeeledVolterraSolOn K m γ 1 (fun _ ↦ c) ∧
      (gridStep N ^ (-γ) *
        ∫ σ in (0 : ℝ)..1, K (gridStep N) (gridStep N * σ) * σ ^ ((γ + 1) / m)) ^ (1 / m) = c ∧
      IsInitialStepOne K m γ (gridStep N) c c ∧
      ∀ n ≤ N, |c - explicitVolterraSeq m γ (secondOrderWeight K m γ N) N c c n| = 0 := by
  intro K c
  have hK_eq : (fun z s : ℝ ↦ (1 : ℝ) * (z - s) ^ γ) = K := by ext z s; simp [K]
  have hc_eq : c = (powerVolterraBetaConst 1 γ m) ^ (1 / m) := constantBenchmarkSol_def γ m
  have hsol : IsPeeledVolterraSolOn K m γ 1 (fun _ ↦ c) := by
    have hconst := isPeeledVolterraSolOn_const (K_val := 1) (γ := γ) (m := m) 1 zero_le_one hγ hm
    rwa [hK_eq, ← hc_eq] at hconst
  have h0 : (gridStep N ^ (-γ) *
      ∫ σ in (0 : ℝ)..1, K (gridStep N) (gridStep N * σ) * σ ^ ((γ + 1) / m)) ^ (1 / m) = c := by
    simpa [K, hc_eq] using initialStepZero_const_kernel (K_plus := 1) hγ hm (gridStep_pos hN)
  have h1 : IsInitialStepOne K m γ (gridStep N) c c := by
    have hs := isInitialStepOne_const_kernel one_pos hγ hm (gridStep_pos hN)
    rwa [hK_eq, ← hc_eq] at hs
  refine ⟨hsol, h0, h1, fun n hn ↦ ?_⟩
  have hex := explicitVolterraSeq_const_kernel one_pos hγ hm hN n hn
  rw [hK_eq, ← hc_eq] at hex; simp [hex]

/-! ### 2. Section 4.2 — Nonlinear Test Kernel -/

/-- Nonlinear test kernel $K(z, s) = \sqrt{z - s} / (1 + \sin^2 s)$. -/
noncomputable def sec42Kernel (z s : ℝ) : ℝ :=
  Real.sqrt (z - s) / (1 + (Real.sin s) ^ 2)

/-- Definitional unfolding of `sec42Kernel`. -/
lemma sec42Kernel_def (z s : ℝ) :
    sec42Kernel z s = Real.sqrt (z - s) / (1 + (Real.sin s) ^ 2) := rfl

@[simp, grind =] theorem sec42Kernel_apply (z s : ℝ) :
    sec42Kernel z s = Real.sqrt (z - s) / (1 + (Real.sin s) ^ 2) := rfl

/-- Joint continuity of `sec42Kernel` on $[0, 1] \times [0, 1]$. -/
theorem continuousOn_sec42Kernel :
    ContinuousOn (Function.uncurry sec42Kernel) (Icc 0 1 ×ˢ Icc 0 1) := by
  refine Continuous.continuousOn ?_
  exact (Real.continuous_sqrt.comp (continuous_fst.sub continuous_snd)).div
    (continuous_const.add ((Real.continuous_sin.comp continuous_snd).pow 2)) fun p ↦ by positivity

/-- Two-sided kernel bounds $\frac{1}{2} (z - s)^{1/2} \le K(z, s) \le 1 \cdot (z - s)^{1/2}$
for `sec42Kernel` on $0 \le s \le z \le 1$. -/
theorem sec42Kernel_bounds {z s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) z) :
    (1 / 2 : ℝ) * (z - s) ^ (1 / 2 : ℝ) ≤ sec42Kernel z s ∧
      sec42Kernel z s ≤ 1 * (z - s) ^ (1 / 2 : ℝ) := by
  have _ := hz.2
  have hzs : 0 ≤ z - s := sub_nonneg.mpr hs.2
  have hsin_le : (Real.sin s) ^ 2 ≤ 1 := by simpa using Real.sin_sq_le_one s
  have hsin_nn : 0 ≤ (Real.sin s) ^ 2 := sq_nonneg _
  have hinv_ge : (1 / 2 : ℝ) ≤ (1 + (Real.sin s) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; linarith
  have hinv_le : (1 + (Real.sin s) ^ 2)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by linarith))
  rw [sec42Kernel_def, Real.sqrt_eq_rpow (z - s),
    show (z - s) ^ (1 / 2 : ℝ) / (1 + Real.sin s ^ 2) =
      (1 + Real.sin s ^ 2)⁻¹ * (z - s) ^ (1 / 2 : ℝ) by ring]
  exact ⟨mul_le_mul_of_nonneg_right hinv_ge (Real.rpow_nonneg hzs _),
    mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hzs _)⟩

/-- Explicit large-$m$ convergence-threshold bounds for `sec42Kernel`: with
$V_-(m) = \frac{1}{2} \mathrm{powerVolterraBetaConst}(1/2, 1/2, m)$, for every $m \ge 3/2$ we have
$0 < V_-(m) < \mathrm{powerVolterraBetaConst}(1/2, 1/2, m)$ and
$\mu_m = \frac{4}{(m + 1) V_-(m)} \le \frac{60}{m + 1}$, giving $\mu_m < 3$ for $m > 19$
($m \ge 20$) and $\mu_m < 1$ for $m > 59$ ($m \ge 60$). -/
theorem sec42_mu_lt_one_large_m {m : ℝ} (hm : 3 / 2 ≤ m) :
    let V_minus := (1 / 2 : ℝ) * powerVolterraBetaConst (1 / 2) (1 / 2) m
    let μ_m := 4 * 1 / ((m + 1) * V_minus)
    0 < V_minus ∧ V_minus < powerVolterraBetaConst (1 / 2) (1 / 2) m ∧
      μ_m ≤ 60 / (m + 1) ∧ (19 < m → μ_m < 3) ∧ (59 < m → μ_m < 1) := by
  intro V_minus μ_m
  have hm0 : 0 < m := by linarith
  have hC_pos := powerVolterraBetaConst_pos (K_val := 1 / 2) (γ := 1 / 2) (by norm_num)
    (by norm_num) hm0
  have hbeta_32_2 : ProbabilityTheory.beta (3 / 2 : ℝ) 2 = 4 / 15 := by
    rw [ProbabilityTheory.beta_comm, show (2 : ℝ) = 1 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num),
      ProbabilityTheory.beta_one_left (by norm_num)]; norm_num
  have hbeta_ge : (4 / 15 : ℝ) ≤ ProbabilityTheory.beta (1 / 2 + 1) ((1 / 2 + 1) / m + 1) := by
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, ← hbeta_32_2]
    exact beta_antitone_right (by norm_num) (by positivity)
      (by linarith [(div_le_one hm0).mpr hm])
  have hVm_ge : (1 / 15 : ℝ) ≤ V_minus := by
    dsimp only [V_minus]; rw [powerVolterraBetaConst_def]; linarith
  have hmu_le : μ_m ≤ 60 / (m + 1) := by
    rw [show 60 / (m + 1) = 4 * 1 / ((m + 1) * (1 / 15 : ℝ)) by
      field_simp [show m + 1 ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (by linarith) (by norm_num : (0 : ℝ) < 1 / 15))
      (mul_le_mul_of_nonneg_left hVm_ge (by linarith))
  refine ⟨by dsimp [V_minus]; positivity, by dsimp [V_minus]; linarith, hmu_le,
    fun hm19 ↦ hmu_le.trans_lt (by rw [div_lt_iff₀ (by linarith)]; linarith),
    fun hm59 ↦ hmu_le.trans_lt (by rw [div_lt_iff₀ (by linarith)]; linarith)⟩

/-! ### 3. Section 4.3 — Anomalous Diffusion Large-$m$ Asymptotics -/

private def IsUniformPmeTuple (α : ℝ) (Q : SelfSimilarExponents) : Prop :=
  0 ≤ Q.a ∧ Q.a ≤ Q.b ∧ (1 / 2 : ℝ) * α ≤ Q.B ∧ Q.B ≤ α ∧ Q.b = Q.B ∧
    0 ≤ Q.A ∧ Q.A + 2 * Q.B ≤ 3 ∧ (1 / 2 : ℝ) ≤ Q.A + Q.B ∧ Q.A + Q.B ≤ 2

private lemma isUniformPmeTuple_dirichlet {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniformPmeTuple α (dirichletExponents α m) := by
  rw [IsUniformPmeTuple, dirichletExponents_a, dirichletExponents_b, dirichletExponents_A,
    dirichletExponents_B]
  exact ⟨le_rfl, by linarith, by linarith, by linarith, rfl, by linarith,
    by linarith, by linarith, by linarith⟩

private lemma isUniformPmeTuple_neumann {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 ≤ m) :
    IsUniformPmeTuple α (neumannExponents α m) := by
  have hm2 : 0 < m + 2 := by linarith
  have h1 : (1 / 2 : ℝ) ≤ (m + 1) / (m + 2) := by rw [le_div_iff₀ hm2]; linarith
  have h2 : (m + 1) / (m + 2) < 1 := (div_lt_one hm2).mpr (by linarith)
  have hB_lt : (m + 1) / (m + 2) * α < 1 := by nlinarith
  have hab : α / (m + 2) ≤ (m + 1) / (m + 2) * α := by
    rw [show (m + 1) / (m + 2) * α = (m + 1) * (α / (m + 2)) by ring]
    exact le_mul_of_one_le_left (div_nonneg hα0.le hm2.le) (by linarith)
  rw [IsUniformPmeTuple, neumannExponents_a, neumannExponents_b, neumannExponents_A,
    neumannExponents_B]
  refine ⟨div_nonneg hα0.le hm2.le, hab, mul_le_mul_of_nonneg_right h1 hα0.le,
    mul_le_of_le_one_left hα0.le h2.le, rfl, by linarith, ?_, by linarith, by linarith⟩
  linarith [mul_le_of_le_one_left hα0.le h2.le]

private lemma isUniformPmeTuple_robin {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 ≤ m) :
    IsUniformPmeTuple α (robinExponents α m) := by
  have hm0 : 0 < m := by linarith
  have hA_eq : 1 - (m - 1) / m * α = 1 - α + α / m := by field_simp [hm0.ne']; ring
  have hαm_pos : 0 < α / m := div_pos hα0 hm0
  have hαm_le : α / m ≤ α := div_le_self hα0.le hm
  rw [IsUniformPmeTuple, robinExponents_a, robinExponents_b, robinExponents_A, robinExponents_B]
  exact ⟨hαm_pos.le, hαm_le, by linarith, le_rfl, rfl, by linarith, by linarith,
    by linarith, by linarith⟩

private lemma isUniformPmeTuple_mem_canonical {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) {Q : SelfSimilarExponents}
    (hQ : Q ∈ ({dirichletExponents α m, neumannExponents α m, robinExponents α m} :
      Set SelfSimilarExponents)) :
    IsUniformPmeTuple α Q := by
  rcases hQ with rfl | rfl | rfl
  · exact isUniformPmeTuple_dirichlet hα0 hα1
  · exact isUniformPmeTuple_neumann hα0 hα1 hm
  · exact isUniformPmeTuple_robin hα0 hα1 hm

private lemma isUniformPmeTuple_basic {α m : ℝ} {Q : SelfSimilarExponents}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hQ : IsUniformPmeTuple α Q) :
    0 < m ∧ 0 ≤ Q.a ∧ Q.a ≤ 1 ∧ 0 < Q.b ∧ Q.b ≤ 1 ∧ 0 ≤ Q.A ∧ 0 < Q.B ∧ Q.a / Q.b ≤ 1 := by
  rcases hQ with ⟨ha, hab, hB_lo, hB_hi, hbB, hA, _, _, _⟩
  have hb0 : 0 < Q.b := by linarith [hbB, hB_lo, hα0]
  have hb1 : Q.b ≤ 1 := by linarith [hbB, hB_hi, hα1]
  exact ⟨by linarith, ha, hab.trans hb1, hb0, hb1, hA, by linarith [hB_lo, hα0],
    (div_le_one hb0).mpr hab⟩

private noncomputable def pmeMuStmt (α X : ℝ) (P : ℝ → SelfSimilarExponents) : Prop :=
  ∃ C_ratio > 0, ∃ C_mu > 0,
    (∀ m : ℝ, 1 ≤ m →
      let Q := P m
      let K_plus := pmeKernelUpperPaper α Q.b m Q.A Q.B X
      let V_minus := (1 / 2 : ℝ) *
        powerVolterraBetaConst (pmeKernelLowerPaper α Q.a Q.b m Q.B X) (1 - α) m
      let μ_m := 4 * K_plus / ((m + 1) * V_minus)
      0 < V_minus ∧
      V_minus < powerVolterraBetaConst (pmeKernelLowerPaper α Q.a Q.b m Q.B X) (1 - α) m ∧
      K_plus / V_minus ≤ C_ratio ∧ μ_m ≤ C_mu / (m + 1)) ∧
    ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∀ m : ℝ, m₀ ≤ m →
      let Q := P m
      let K_plus := pmeKernelUpperPaper α Q.b m Q.A Q.B X
      let V_minus := (1 / 2 : ℝ) *
        powerVolterraBetaConst (pmeKernelLowerPaper α Q.a Q.b m Q.B X) (1 - α) m
      4 * K_plus / ((m + 1) * V_minus) < 1 ∧ 4 * K_plus / ((m + 1) * V_minus) < 3

private lemma pme_mu_asymptotics_of_tuple {α X : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hX : X ∈ Ioo (0 : ℝ) 1) {P : ℝ → SelfSimilarExponents}
    (hP : ∀ m : ℝ, 1 ≤ m → IsUniformPmeTuple α (P m)) : pmeMuStmt α X P := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1X : 0 < 1 - X := sub_pos.mpr hX.2
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hbeta3 : 0 < ProbabilityTheory.beta (2 - α) 3 :=
    ProbabilityTheory.beta_pos (by linarith) (by norm_num)
  let c_K : ℝ := 3 * (2 / (α * (1 - X))) ^ (1 - α)
  let c_V : ℝ := (1 / 2 : ℝ) * ((α / 2) * (1 - X) ^ (3 : ℝ)) * ProbabilityTheory.beta (2 - α) 3
  have hc_K : 0 < c_K := by positivity
  have hc_V : 0 < c_V := by positivity
  let C_ratio : ℝ := c_K / c_V
  let C_mu : ℝ := 4 * C_ratio
  have hmain : ∀ m : ℝ, 1 ≤ m →
      let Q := P m
      let K_plus := pmeKernelUpperPaper α Q.b m Q.A Q.B X
      let V_minus := (1 / 2 : ℝ) *
        powerVolterraBetaConst (pmeKernelLowerPaper α Q.a Q.b m Q.B X) (1 - α) m
      0 < V_minus ∧
      V_minus < powerVolterraBetaConst (pmeKernelLowerPaper α Q.a Q.b m Q.B X) (1 - α) m ∧
      K_plus / V_minus ≤ C_ratio ∧ 4 * K_plus / ((m + 1) * V_minus) ≤ C_mu / (m + 1) := by
    intro m hm Q K_plus V_minus
    have hQ := hP m hm
    obtain ⟨hm0, _, _, hb0, _, _, hB0, hab1⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
    rcases hQ with ⟨_, _, hB_lo, _, hbB, _, hA2B, _, _⟩
    have hK_lo_pos := pmeKernelLowerPaper_pos (α := α) (a := Q.a) (b := Q.b) hα1 hm0 hB0 hX.2
    have hbeta_pos := powerVolterraBetaConst_pos hK_lo_pos h1α.le hm0
    have hVm_pos : 0 < V_minus := by dsimp only [V_minus]; positivity
    have hmG : 0 < (m + 1) / Real.Gamma (2 - α) := div_pos (by linarith) hG2
    have hKp_le : K_plus ≤ (m + 1) / Real.Gamma (2 - α) * c_K := by
      have harg_le : (1 / Q.b) / (1 - X) ≤ 2 / (α * (1 - X)) := by
        rw [div_div]
        have hden_ge : α * (1 - X) ≤ 2 * (Q.b * (1 - X)) := by
          linarith [mul_le_mul_of_nonneg_right (by linarith [hbB, hB_lo] : (1 / 2 : ℝ) * α ≤ Q.b)
            h1X.le]
        calc 1 / (Q.b * (1 - X)) = 2 / (2 * (Q.b * (1 - X))) := by field_simp [hb0.ne', h1X.ne']
          _ ≤ 2 / (α * (1 - X)) :=
              div_le_div_of_nonneg_left (by norm_num) (mul_pos hα0 h1X) hden_ge
      have hrpow_le := Real.rpow_le_rpow (by positivity) harg_le h1α.le
      dsimp only [K_plus, c_K]; rw [pmeKernelUpperPaper_def]
      calc (m + 1) / Real.Gamma (2 - α) * (Q.A + 2 * Q.B) * ((1 / Q.b) / (1 - X)) ^ (1 - α)
          ≤ (m + 1) / Real.Gamma (2 - α) * 3 * (2 / (α * (1 - X))) ^ (1 - α) := by gcongr
        _ = (m + 1) / Real.Gamma (2 - α) * (3 * (2 / (α * (1 - X))) ^ (1 - α)) := by ring
    have hVm_ge : (m + 1) / Real.Gamma (2 - α) * c_V ≤ V_minus := by
      have h1X_pow : (1 - X) ^ (3 : ℝ) ≤ (1 - X) ^ (Q.a / Q.b + 2) :=
        Real.rpow_le_rpow_of_exponent_ge h1X (by linarith [hX.1]) (by linarith)
      have h2pos : 0 < 2 - α := by linarith
      have hbeta_ge : ProbabilityTheory.beta (2 - α) 3 ≤
          ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1) := by
        rw [show 1 - α + 1 = 2 - α by ring]
        exact beta_antitone_right h2pos (add_pos (div_pos h2pos hm0) one_pos)
          (by linarith [div_le_self h2pos.le hm])
      dsimp only [V_minus, c_V]; rw [powerVolterraBetaConst_def, pmeKernelLowerPaper_def]
      calc (m + 1) / Real.Gamma (2 - α) *
            (1 / 2 * (α / 2 * (1 - X) ^ (3 : ℝ)) * ProbabilityTheory.beta (2 - α) 3)
          = 1 / 2 * ((m + 1) / Real.Gamma (2 - α) * (α / 2) * (1 - X) ^ (3 : ℝ) *
              ProbabilityTheory.beta (2 - α) 3) := by ring
        _ ≤ 1 / 2 * ((m + 1) / Real.Gamma (2 - α) * Q.B * (1 - X) ^ (Q.a / Q.b + 2) *
              ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1)) := by gcongr; linarith
    have hratio_le : K_plus / V_minus ≤ C_ratio := by
      rw [show C_ratio = ((m + 1) / Real.Gamma (2 - α) * c_K) /
          ((m + 1) / Real.Gamma (2 - α) * c_V) by dsimp [C_ratio]; field_simp [hmG.ne', hc_V.ne']]
      exact div_le_div₀ (by positivity) hKp_le (mul_pos hmG hc_V) hVm_ge
    refine ⟨hVm_pos, by dsimp [V_minus]; linarith, hratio_le, ?_⟩
    dsimp only [C_mu]
    rw [show 4 * K_plus / ((m + 1) * V_minus) = (4 * (K_plus / V_minus)) / (m + 1) by
      field_simp [hVm_pos.ne', (by linarith : m + 1 ≠ 0)]]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le (by norm_num))
      (by linarith)
  refine ⟨C_ratio, div_pos hc_K hc_V, C_mu, by positivity, hmain,
    max 1 C_mu, le_max_left _ _, fun m hm ↦ ?_⟩
  intro Q K_plus V_minus
  have hlt1 : 4 * K_plus / ((m + 1) * V_minus) < 1 :=
    (hmain m ((le_max_left 1 C_mu).trans hm)).2.2.2.trans_lt
      (by rw [div_lt_one (by linarith [(le_max_left 1 C_mu).trans hm])]
          linarith [(le_max_right 1 C_mu).trans hm])
  exact ⟨hlt1, hlt1.trans (by norm_num)⟩

/-- Large-$m$ asymptotic bounds on $K_+ / V_-$ and $\mu_m = O(m^{-1})$ for the Dirichlet
boundary condition. -/
theorem pme_mu_asymptotics_dirichlet {α X : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hX : X ∈ Ioo (0 : ℝ) 1) :
    ∃ C_ratio > 0, ∃ C_mu > 0,
      (∀ m : ℝ, 1 ≤ m →
        let P := dirichletExponents α m
        let K_plus := pmeKernelUpperPaper α P.b m P.A P.B X
        let V_minus := (1 / 2 : ℝ) *
          powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m
        let μ_m := 4 * K_plus / ((m + 1) * V_minus)
        0 < V_minus ∧
        V_minus < powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m ∧
        K_plus / V_minus ≤ C_ratio ∧ μ_m ≤ C_mu / (m + 1)) ∧
      ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∀ m : ℝ, m₀ ≤ m →
        let P := dirichletExponents α m
        let K_plus := pmeKernelUpperPaper α P.b m P.A P.B X
        let V_minus := (1 / 2 : ℝ) *
          powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m
        4 * K_plus / ((m + 1) * V_minus) < 1 ∧ 4 * K_plus / ((m + 1) * V_minus) < 3 :=
  pme_mu_asymptotics_of_tuple hα0 hα1 hX fun _ _ ↦ isUniformPmeTuple_dirichlet hα0 hα1

/-- Large-$m$ asymptotic bounds on $K_+ / V_-$ and $\mu_m = O(m^{-1})$ for the Neumann
boundary condition. -/
theorem pme_mu_asymptotics_neumann {α X : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hX : X ∈ Ioo (0 : ℝ) 1) :
    ∃ C_ratio > 0, ∃ C_mu > 0,
      (∀ m : ℝ, 1 ≤ m →
        let P := neumannExponents α m
        let K_plus := pmeKernelUpperPaper α P.b m P.A P.B X
        let V_minus := (1 / 2 : ℝ) *
          powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m
        let μ_m := 4 * K_plus / ((m + 1) * V_minus)
        0 < V_minus ∧
        V_minus < powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m ∧
        K_plus / V_minus ≤ C_ratio ∧ μ_m ≤ C_mu / (m + 1)) ∧
      ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∀ m : ℝ, m₀ ≤ m →
        let P := neumannExponents α m
        let K_plus := pmeKernelUpperPaper α P.b m P.A P.B X
        let V_minus := (1 / 2 : ℝ) *
          powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m
        4 * K_plus / ((m + 1) * V_minus) < 1 ∧ 4 * K_plus / ((m + 1) * V_minus) < 3 :=
  pme_mu_asymptotics_of_tuple hα0 hα1 hX fun _ hm ↦ isUniformPmeTuple_neumann hα0 hα1 hm

/-- Large-$m$ asymptotic bounds on $K_+ / V_-$ and $\mu_m = O(m^{-1})$ for the Robin
boundary condition. -/
theorem pme_mu_asymptotics_robin {α X : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hX : X ∈ Ioo (0 : ℝ) 1) :
    ∃ C_ratio > 0, ∃ C_mu > 0,
      (∀ m : ℝ, 1 ≤ m →
        let P := robinExponents α m
        let K_plus := pmeKernelUpperPaper α P.b m P.A P.B X
        let V_minus := (1 / 2 : ℝ) *
          powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m
        let μ_m := 4 * K_plus / ((m + 1) * V_minus)
        0 < V_minus ∧
        V_minus < powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m ∧
        K_plus / V_minus ≤ C_ratio ∧ μ_m ≤ C_mu / (m + 1)) ∧
      ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∀ m : ℝ, m₀ ≤ m →
        let P := robinExponents α m
        let K_plus := pmeKernelUpperPaper α P.b m P.A P.B X
        let V_minus := (1 / 2 : ℝ) *
          powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m
        4 * K_plus / ((m + 1) * V_minus) < 1 ∧ 4 * K_plus / ((m + 1) * V_minus) < 3 :=
  pme_mu_asymptotics_of_tuple hα0 hα1 hX fun _ hm ↦ isUniformPmeTuple_robin hα0 hα1 hm

private noncomputable def pmeCHalf (α : ℝ) : ℝ :=
  ((1 / Real.Gamma (2 - α)) * (α / 2) * (1 / 8)) * ProbabilityTheory.beta (2 - α) 3
private noncomputable def pmeCLo (α : ℝ) : ℝ := pmeCHalf α * (1 / 2 : ℝ) ^ (2 - α)
private noncomputable def pmeCHi (α : ℝ) : ℝ :=
  (3 * (2 / α) ^ (1 - α) / Real.Gamma (2 - α)) * (1 / (2 - α))
private noncomputable def pmeCY (α : ℝ) : ℝ := max 1 (pmeCHi α) * Real.exp 1
private noncomputable def pmeCYLo (α : ℝ) : ℝ := min 1 (pmeCLo α)

private lemma pmeConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < pmeCHalf α ∧ 0 < pmeCLo α ∧ 0 < pmeCHi α ∧ 0 < pmeCY α ∧ 0 < pmeCYLo α := by
  have h2α : 0 < 2 - α := by linarith
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
  have hb3 : 0 < ProbabilityTheory.beta (2 - α) 3 := ProbabilityTheory.beta_pos h2α (by norm_num)
  have h1 : 0 < pmeCHalf α := by rw [pmeCHalf]; positivity
  have h2 : 0 < pmeCLo α := by rw [pmeCLo]; positivity
  exact ⟨h1, h2, by rw [pmeCHi]; positivity, by rw [pmeCY]; positivity, lt_min one_pos h2⟩

private lemma pmeProfile_monotoneOn {α m : ℝ} {Q : SelfSimilarExponents}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hQ : IsUniformPmeTuple α Q) :
    MonotoneOn (pmeVolterraProfile α Q.a Q.b m Q.A Q.B) (Icc 0 1) := by
  obtain ⟨hm0, ha, _, hb0, hb1, hA, hB0, _⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm0 hA hB0
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hy.continuousOn ?_ ?_
  · intro z hz; rw [interior_Icc] at hz
    exact (hasDerivAt_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm0 hA hB0
      hz).differentiableAt.differentiableWithinAt
  · intro z hz; rw [interior_Icc] at hz
    exact (deriv_pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm0 hA hB0 hz).le

private lemma pmeProfile_norm_tuple {α m : ℝ} {Q : SelfSimilarExponents}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hQ : IsUniformPmeTuple α Q) :
    let y := pmeVolterraProfile α Q.a Q.b m Q.A Q.B
    (∀ z ∈ Icc (0 : ℝ) 1,
      y z ≤ (pmeCHi α * (m + 1)) ^ (1 / m) ∧ y z ≤ pmeCY α) ∧
    (∀ z ∈ Icc (0 : ℝ) (1 / 2),
      pmeCHalf α * (m + 1) * z ^ (2 - α) ≤ y z ^ m) ∧
    pmeCLo α * (m + 1) ≤ y 1 ^ m ∧ y 1 ^ m ≤ pmeCHi α * (m + 1) ∧
    pmeCYLo α ≤ y (1 / 2) ∧ pmeCYLo α ≤ y 1 ∧ y 1 ≤ pmeCY α := by
  intro y
  obtain ⟨hCh_pos, hClo_pos, hChi_pos, hCy_pos, hCylo_pos⟩ := pmeConst_pos hα0 hα1
  obtain ⟨hm0, ha, _, hb0, hb1, hA, hB0, hab1⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
  have hmono := pmeProfile_monotoneOn hα0 hα1 hm hQ
  rcases hQ with ⟨_, _, hB_lo, hB_hi, hbB, _, hA2B, _, _⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm0 hA hB0
  have hbeta_unif : powerVolterraBetaConst (pmeKernelUpperUnif α Q.b m Q.A Q.B) (1 - α) m ≤
      pmeCHi α * (m + 1) := by
    have hmax_le : max (1 : ℝ) Q.b⁻¹ ≤ 2 / α := by
      refine max_le ((le_div_iff₀ hα0).mpr (by linarith)) ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hb0 hα0]; linarith [hbB, hB_lo]
    have hmax_rpow : (max (1 : ℝ) Q.b⁻¹) ^ (1 - α) ≤ (2 / α) ^ (1 - α) :=
      Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 Q.b⁻¹)) hmax_le h1α.le
    have hbeta_le : ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1) ≤ 1 / (2 - α) := by
      have h1 : (1 : ℝ) ≤ (2 - α) / m + 1 := by
        linarith [show 0 ≤ (2 - α) / m by positivity]
      rw [show 1 - α + 1 = 2 - α by ring,
        ← ProbabilityTheory.beta_one_right (by linarith : 0 < 2 - α)]
      exact beta_antitone_right (by linarith) one_pos h1
    have hbeta_pos1 : 0 < ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1) :=
      ProbabilityTheory.beta_pos (by linarith) (add_pos (div_pos (by linarith) hm0) one_pos)
    have hbeta_nn : 0 ≤ ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1) := hbeta_pos1.le
    rw [powerVolterraBetaConst_def, pmeKernelUpperUnif_def, pmeCHi]
    calc ((m + 1) * (Q.A + 2 * Q.B) * (max 1 Q.b⁻¹) ^ (1 - α) / Real.Gamma (2 - α)) *
          ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1)
        ≤ ((m + 1) * 3 * (2 / α) ^ (1 - α) / Real.Gamma (2 - α)) * (1 / (2 - α)) := by gcongr
      _ = (3 * (2 / α) ^ (1 - α) / Real.Gamma (2 - α)) * (1 / (2 - α)) * (m + 1) := by ring
  have hrpow_cy : (pmeCHi α * (m + 1)) ^ (1 / m) ≤ pmeCY α := by
    have hlog : Real.log (m + 1) ≤ m := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < m + 1)]
    have hm1_exp : (m + 1) ^ (1 / m) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < m + 1),
        show Real.log (m + 1) * (1 / m) = Real.log (m + 1) / m by ring]
      exact Real.exp_le_exp.mpr ((div_le_one hm0).mpr hlog)
    have hmax1 : (max 1 (pmeCHi α)) ^ (1 / m) ≤ max 1 (pmeCHi α) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (le_max_left 1 (pmeCHi α)) (div_le_one_of_le₀ hm hm0.le)
    calc (pmeCHi α * (m + 1)) ^ (1 / m)
        ≤ (max 1 (pmeCHi α) * (m + 1)) ^ (1 / m) :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (by positivity)
      _ = (max 1 (pmeCHi α)) ^ (1 / m) * (m + 1) ^ (1 / m) :=
          Real.mul_rpow (zero_le_one.trans (le_max_left _ _)) (by linarith)
      _ ≤ pmeCY α := by rw [pmeCY]; gcongr
  have hz_upper : ∀ z ∈ Icc (0 : ℝ) 1,
      y z ≤ (pmeCHi α * (m + 1)) ^ (1 / m) ∧ y z ≤ pmeCY α := fun z hz ↦ by
    have h1 := pmeVolterraProfile_le_unif hα0.le hα1 ha hb0 hb1 hm0 hA hB0 z hz
    have hC_pos : 0 < powerVolterraBetaConst (pmeKernelUpperUnif α Q.b m Q.A Q.B) (1 - α) m :=
      powerVolterraBetaConst_pos (pmeKernelUpperUnif_pos hα1 hm0 (by linarith)) h1α.le hm0
    have h2 : y z ≤ (pmeCHi α * (m + 1)) ^ (1 / m) :=
      h1.trans ((mul_le_of_le_one_right (Real.rpow_nonneg hC_pos.le _)
        (Real.rpow_le_one hz.1 hz.2 (by positivity))).trans
        (Real.rpow_le_rpow hC_pos.le hbeta_unif (by positivity)))
    exact ⟨h2, h2.trans hrpow_cy⟩
  have hbeta_half : pmeCHalf α * (m + 1) ≤
      powerVolterraBetaConst (pmeKernelLowerPaper α Q.a Q.b m Q.B (1 / 2)) (1 - α) m := by
    have hpow_half : (1 / 2 : ℝ) ^ (3 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ (Q.a / Q.b + 2) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hb3_pos : 0 < ProbabilityTheory.beta (2 - α) 3 :=
      ProbabilityTheory.beta_pos h2α (by norm_num)
    have hb3_nn : 0 ≤ ProbabilityTheory.beta (2 - α) 3 := hb3_pos.le
    have hbeta_ge : ProbabilityTheory.beta (2 - α) 3 ≤
        ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1) := by
      have hle3 : (2 - α) / m + 1 ≤ 3 := by
        linarith [div_le_self h2α.le hm]
      rw [show 1 - α + 1 = 2 - α by ring]
      exact beta_antitone_right h2α (add_pos (div_pos h2α hm0) one_pos) hle3
    rw [powerVolterraBetaConst_def, pmeKernelLowerPaper_def, pmeCHalf]
    calc ((1 / Real.Gamma (2 - α)) * (α / 2) * (1 / 8)) * ProbabilityTheory.beta (2 - α) 3 *
          (m + 1)
        = (m + 1) / Real.Gamma (2 - α) * (α / 2) * ((1 / 2 : ℝ) ^ (3 : ℝ)) *
            ProbabilityTheory.beta (2 - α) 3 := by norm_num; ring
      _ ≤ (m + 1) / Real.Gamma (2 - α) * Q.B * (1 - 1 / 2 : ℝ) ^ (Q.a / Q.b + 2) *
            ProbabilityTheory.beta (1 - α + 1) ((1 - α + 1) / m + 1) := by
          gcongr; linarith
  have hz_lower : ∀ z ∈ Icc (0 : ℝ) (1 / 2),
      pmeCHalf α * (m + 1) * z ^ (2 - α) ≤ y z ^ m := fun z hz ↦ by
    have hbd := (pmeVolterraProfile_bounds_on_Icc hα0.le hα1 ha hb0 hb1 hm0 hA hB0 (1 / 2)
      ⟨by norm_num, by norm_num⟩ z hz).1
    have hC_pos : 0 < powerVolterraBetaConst
        (pmeKernelLowerPaper α Q.a Q.b m Q.B (1 / 2)) (1 - α) m :=
      powerVolterraBetaConst_pos (pmeKernelLowerPaper_pos hα1 hm0 hB0 (by norm_num)) h1α.le hm0
    have hpow_m := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg hz.1 _)) hbd hm0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg hz.1 _),
      ← Real.rpow_mul hC_pos.le, one_div_mul_cancel hm0.ne', Real.rpow_one,
      ← Real.rpow_mul hz.1, show (2 - α) / m * m = 2 - α by field_simp [hm0.ne']] at hpow_m
    exact (mul_le_mul_of_nonneg_right hbeta_half (Real.rpow_nonneg hz.1 _)).trans hpow_m
  have hy_half_pow : pmeCLo α * (m + 1) ≤ y (1 / 2) ^ m := by
    have heq : pmeCLo α * (m + 1) = pmeCHalf α * (m + 1) * (1 / 2 : ℝ) ^ (2 - α) := by
      rw [pmeCLo]; ring
    exact heq.trans_le (hz_lower (1 / 2) ⟨by norm_num, le_rfl⟩)
  have hy_half_lo : pmeCYLo α ≤ y (1 / 2) := by
    have hy_half_nn : 0 ≤ y (1 / 2) := hy.nonneg ⟨by norm_num, by norm_num⟩
    have hr := Real.rpow_le_rpow (by positivity) hy_half_pow (by positivity : 0 ≤ 1 / m)
    rw [← Real.rpow_mul hy_half_nn, mul_one_div_cancel hm0.ne', Real.rpow_one] at hr
    have h1 : pmeCYLo α ≤ pmeCLo α * (m + 1) := by
      have hmin : pmeCYLo α ≤ pmeCLo α := min_le_right _ _
      linarith [show pmeCLo α ≤ pmeCLo α * (m + 1) by nlinarith]
    have h2 : pmeCYLo α ≤ (pmeCYLo α) ^ (1 / m) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hCylo_pos
        (min_le_left _ _) (div_le_one_of_le₀ hm hm0.le)
    exact (h2.trans (Real.rpow_le_rpow hCylo_pos.le h1 (by positivity))).trans hr
  have hy1_ge_half : y (1 / 2) ≤ y 1 :=
    hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)
  have hy1_pow_lo : pmeCLo α * (m + 1) ≤ y 1 ^ m :=
    hy_half_pow.trans (Real.rpow_le_rpow (hy.nonneg ⟨by norm_num, by norm_num⟩) hy1_ge_half hm0.le)
  have hy1_pow_hi : y 1 ^ m ≤ pmeCHi α * (m + 1) := by
    have hr := Real.rpow_le_rpow (hy.nonneg ⟨zero_le_one, le_rfl⟩)
      (hz_upper 1 ⟨zero_le_one, le_rfl⟩).1 hm0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one] at hr
  exact ⟨hz_upper, hz_lower, hy1_pow_lo, hy1_pow_hi, hy_half_lo, hy_half_lo.trans hy1_ge_half,
    (hz_upper 1 ⟨zero_le_one, le_rfl⟩).2⟩

private lemma pmeConst_order {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    pmeCLo α ≤ pmeCHi α ∧ pmeCYLo α ≤ pmeCY α := by
  have h := pmeProfile_norm_tuple hα0 hα1 le_rfl (isUniformPmeTuple_dirichlet (m := 1) hα0 hα1)
  exact ⟨by linarith [h.2.2.1, h.2.2.2.1], by linarith [h.2.2.2.2.2.1, h.2.2.2.2.2.2]⟩

private noncomputable def pmeCGHi (α : ℝ) : ℝ :=
  pmeCY α * (2 / α) ^ (1 - α) / Real.Gamma (2 - α)

private noncomputable def pmeCGLo (α : ℝ) : ℝ :=
  (3 / 4 : ℝ) * pmeCYLo α * ((1 / 4 : ℝ) ^ (1 - α)) / Real.Gamma (2 - α)

private lemma pmeGConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < pmeCGLo α ∧ 0 < pmeCGHi α := by
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨_, _, _, hCy_pos, hCylo_pos⟩ := pmeConst_pos hα0 hα1
  exact ⟨by rw [pmeCGLo]; positivity, by rw [pmeCGHi]; positivity⟩

private lemma pmeGAlphaArg_mem {b s w : ℝ} (hb0 : 0 < b) (hs : s ∈ Icc (0 : ℝ) 1)
    (hw0 : (1 - s) ^ (1 / b) < w) :
    1 - w ^ (-b) * (1 - s) ∈ Icc (0 : ℝ) 1 := by
  have hw_pos : 0 < w := (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _).trans_lt hw0
  have hwb_pos : 0 < w ^ b := Real.rpow_pos_of_pos hw_pos _
  have hle_wb : 1 - s ≤ w ^ b := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hs.2) with h0s | hpos
    · rw [← h0s]; exact hwb_pos.le
    · have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hpos.le _) hw0 hb0
      rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hb0.ne', Real.rpow_one] at hr
      exact hr.le
  refine ⟨sub_nonneg.mpr ?_, sub_le_self 1 (mul_nonneg (Real.rpow_nonneg hw_pos.le _)
    (sub_nonneg.mpr hs.2))⟩
  rw [Real.rpow_neg hw_pos.le, inv_mul_le_one₀ hwb_pos]; exact hle_wb

private lemma pmeGAlpha_intervalIntegrable {α m s : ℝ} {Q : SelfSimilarExponents}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hQ : IsUniformPmeTuple α Q)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    let y := pmeVolterraProfile α Q.a Q.b m Q.A Q.B
    IntervalIntegrable (fun w ↦ (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s)))
      volume ((1 - s) ^ (1 / Q.b)) 1 := by
  intro y
  obtain ⟨hm0, ha, _, hb0, hb1, hA, hB0, _⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm0 hA hB0
  have hnorm := pmeProfile_norm_tuple hα0 hα1 hm hQ
  have hw0 : 0 ≤ (1 - s) ^ (1 / Q.b) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
  have hw1 : (1 - s) ^ (1 / Q.b) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hs.2) (sub_le_self 1 hs.1) (one_div_pos.mpr hb0).le
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (1 - (1 - s) ^ (1 / Q.b)) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h_pow : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (-α))
      volume ((1 - s) ^ (1 / Q.b)) 1 := by
    simpa [sub_self] using (h0.comp_sub_left 1).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw1] at h_pow ⊢
  refine (h_pow.const_mul (pmeCY α)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1 : ContinuousOn (fun w : ℝ ↦ (1 - w) ^ (-α)) (Ioo ((1 - s) ^ (1 / Q.b)) 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun w hw ↦
        Or.inl (sub_ne_zero.mpr hw.2.ne')
    have h2 : ContinuousOn (fun w : ℝ ↦ w ^ Q.a) (Ioo ((1 - s) ^ (1 / Q.b)) 1) :=
      continuousOn_id.rpow_const fun w hw ↦ Or.inl (hw0.trans_lt hw.1).ne'
    have hwb : ContinuousOn (fun w : ℝ ↦ w ^ (-Q.b)) (Ioo ((1 - s) ^ (1 / Q.b)) 1) :=
      continuousOn_id.rpow_const fun w hw ↦ Or.inl (hw0.trans_lt hw.1).ne'
    exact (h1.mul h2).mul (hy.continuousOn.comp
      (continuousOn_const.sub (hwb.mul continuousOn_const))
      fun w hw ↦ pmeGAlphaArg_mem hb0 hs hw.1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hw_pos : 0 < w := hw0.trans_lt hw.1
    have harg := pmeGAlphaArg_mem hb0 hs hw.1
    have hy_nn : 0 ≤ y (1 - w ^ (-Q.b) * (1 - s)) := hy.nonneg harg
    have h1w_nn : 0 ≤ (1 - w) ^ (-α) := Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h1w_nn
      (Real.rpow_nonneg hw_pos.le _)) hy_nn)]
    have hwa : w ^ Q.a ≤ 1 := Real.rpow_le_one hw_pos.le hw.2.le ha
    have hy_bd : y (1 - w ^ (-Q.b) * (1 - s)) ≤ pmeCY α := (hnorm.1 _ harg).2
    calc (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s))
        = (1 - w) ^ (-α) * (w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s))) := by ring
      _ ≤ (1 - w) ^ (-α) * (1 * pmeCY α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hwa hy_bd hy_nn zero_le_one) h1w_nn
      _ = pmeCY α * (1 - w) ^ (-α) := by ring

private lemma pmeFlux_bounds_tuple {α m : ℝ} {Q : SelfSimilarExponents}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 ≤ m) (hQ : IsUniformPmeTuple α Q) :
    let y := pmeVolterraProfile α Q.a Q.b m Q.A Q.B
    (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ gAlphaOp α Q.a Q.b y s ∧ gAlphaOp α Q.a Q.b y s ≤ pmeCGHi α) ∧
    (1 / 16 : ℝ) * pmeCGLo α ≤ (Q.A + Q.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α Q.a Q.b y s ∧
    (Q.A + Q.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α Q.a Q.b y s ≤ 2 * pmeCGHi α := by
  intro y
  obtain ⟨_, _, _, hCy_pos, hCylo_pos⟩ := pmeConst_pos hα0 hα1
  obtain ⟨hm0, ha, ha1, hb0, hb1, hA, hB0, _⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
  have hQ_copy := hQ
  rcases hQ with ⟨_, _, hB_lo, _, hbB, _, _, hAB_lo, hAB_hi⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hGamma2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm0 hA hB0
  have hnorm := pmeProfile_norm_tuple hα0 hα1 hm hQ_copy
  have hmono := pmeProfile_monotoneOn hα0 hα1 hm hQ_copy
  have hg_cont : ContinuousOn (gAlphaOp α Q.a Q.b y) (Icc 0 1) :=
    continuousOn_gAlphaOp hα1 (by linarith) hb0 hy.continuousOn
  have hg_upper : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ gAlphaOp α Q.a Q.b y s ∧ gAlphaOp α Q.a Q.b y s ≤ pmeCGHi α := fun s hs ↦ by
    refine ⟨gAlphaOp_nonneg hα1 hb0 hs fun w hw ↦ hy.nonneg hw, ?_⟩
    have hr := gAlphaOp_rpow_le (p := 0) (M := pmeCY α) hα1 ha hb0 le_rfl hCy_pos.le
      hs.1 hs.2 hy.continuousOn fun w hw ↦ by simpa using (hnorm.1 w hw).2
    have hmax_le : max (1 : ℝ) Q.b⁻¹ ≤ 2 / α := by
      refine max_le ((le_div_iff₀ hα0).mpr (by linarith)) ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hb0 hα0]; linarith [hbB, hB_lo]
    have hs_pow : s ^ (1 - α + 0) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by linarith)
    refine hr.trans ((mul_le_of_le_one_right (by positivity) hs_pow).trans ?_)
    rw [pmeCGHi]
    gcongr
  have hg_tail : ∀ s ∈ Icc (7 / 8 : ℝ) 1, pmeCGLo α ≤ gAlphaOp α Q.a Q.b y s := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hw_le_34 : (1 - s) ^ (1 / Q.b) ≤ 3 / 4 := by
      have h1b : 1 ≤ 1 / Q.b := (one_le_div hb0).mpr hb1
      have hpow : (1 - s) ^ (1 / Q.b) ≤ 1 - s := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (sub_nonneg.mpr hs.2) (by linarith [hs.1]) one_pos.le h1b
      linarith [hs.1]
    have hint_full := pmeGAlpha_intervalIntegrable hα0 hα1 hm hQ_copy hs_icc
    have hmem34 : (3 / 4 : ℝ) ∈ uIcc ((1 - s) ^ (1 / Q.b)) 1 := by
      rw [uIcc_of_le (hw_le_34.trans (by norm_num))]; exact ⟨hw_le_34, by norm_num⟩
    have hint_left : 0 ≤ ∫ w in ((1 - s) ^ (1 / Q.b))..(3 / 4),
        (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s)) := by
      rw [intervalIntegral.integral_of_le hw_le_34, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun w hw ↦ ?_
      have hw_pos : 0 < w := (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _).trans_lt hw.1
      have harg := pmeGAlphaArg_mem hb0 hs_icc hw.1
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hw.2]) _)
        (Real.rpow_nonneg hw_pos.le _)) (hy.nonneg harg)
    have h_pow34 : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (-α)) volume (3 / 4) 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (1 - 3 / 4 : ℝ) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa [sub_self] using (h0.comp_sub_left 1).symm
    have hpow34_int : ∫ w in (3 / 4 : ℝ)..1, (1 - w) ^ (-α) =
        (1 / 4 : ℝ) ^ (1 - α) / (1 - α) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α)) 1
        (a := (3 / 4 : ℝ)) (b := 1)
      rw [hc, sub_self, integral_rpow (Or.inl (by linarith)), show (-α + 1 : ℝ) = 1 - α by ring,
        Real.zero_rpow h1α.ne', sub_zero, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
    have hint_right : ((3 / 4 : ℝ) * pmeCYLo α) * ((1 / 4 : ℝ) ^ (1 - α) / (1 - α)) ≤
        ∫ w in (3 / 4 : ℝ)..1, (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s)) := by
      rw [← hpow34_int, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)).mp
          (h_pow34.const_mul ((3 / 4 : ℝ) * pmeCYLo α)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)).mp
          (hint_full.mono_set (uIcc_subset_uIcc hmem34 right_mem_uIcc)))
        measurableSet_Ioo fun w hw ↦ ?_
      have hw_pos : 0 < w := by linarith [hw.1]
      have harg := pmeGAlphaArg_mem hb0 hs_icc (lt_of_le_of_lt hw_le_34 hw.1)
      have hwb_ge : (3 / 4 : ℝ) ≤ w ^ Q.b := by
        have h1 : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ Q.b := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb1
        exact h1.trans (Real.rpow_le_rpow (by norm_num) hw.1.le hb0.le)
      have hwb_pos : 0 < w ^ Q.b := Real.rpow_pos_of_pos hw_pos _
      have hfrac_le : w ^ (-Q.b) * (1 - s) ≤ 1 / 2 := by
        rw [Real.rpow_neg hw_pos.le, inv_mul_eq_div, div_le_iff₀ hwb_pos]; linarith [hs.1, hwb_ge]
      have hy_arg_ge : pmeCYLo α ≤ y (1 - w ^ (-Q.b) * (1 - s)) :=
        hnorm.2.2.2.2.1.trans (hmono ⟨by norm_num, by norm_num⟩ harg (by linarith))
      have hwa_ge : (3 / 4 : ℝ) ≤ w ^ Q.a := by
        have h1 : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ Q.a := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha1
        exact h1.trans (Real.rpow_le_rpow (by norm_num) hw.1.le ha)
      have h1w_nn : 0 ≤ (1 - w) ^ (-α) := Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _
      calc (3 / 4 : ℝ) * pmeCYLo α * (1 - w) ^ (-α)
          = (1 - w) ^ (-α) * ((3 / 4 : ℝ) * pmeCYLo α) := by ring
        _ ≤ (1 - w) ^ (-α) * (w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hwa_ge hy_arg_ge hCylo_pos.le
              (Real.rpow_nonneg hw_pos.le _)) h1w_nn
        _ = (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s)) := by ring
    rw [gAlphaOp_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem34))
      (hint_full.mono_set (uIcc_subset_uIcc hmem34 right_mem_uIcc))]
    calc pmeCGLo α
        = (Real.Gamma (1 - α))⁻¹ *
            ((3 / 4 : ℝ) * pmeCYLo α * ((1 / 4 : ℝ) ^ (1 - α) / (1 - α))) := by
          rw [pmeCGLo, hGamma2]; field_simp [hG1.ne', h1α.ne']
      _ ≤ (Real.Gamma (1 - α))⁻¹ *
            (∫ w in (3 / 4 : ℝ)..1, (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s))) :=
          mul_le_mul_of_nonneg_left hint_right (inv_nonneg.mpr hG1.le)
      _ ≤ (Real.Gamma (1 - α))⁻¹ *
            ((∫ w in ((1 - s) ^ (1 / Q.b))..(3 / 4),
                (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s))) +
              ∫ w in (3 / 4 : ℝ)..1,
                (1 - w) ^ (-α) * w ^ Q.a * y (1 - w ^ (-Q.b) * (1 - s))) := by
          gcongr; linarith
  have hint_all : IntervalIntegrable (gAlphaOp α Q.a Q.b y) volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hmem78 : (7 / 8 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨by norm_num, by norm_num⟩
  have hint_078 : 0 ≤ ∫ s in (0 : ℝ)..(7 / 8), gAlphaOp α Q.a Q.b y s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
      (hg_upper s ⟨hs.1, hs.2.trans (by norm_num)⟩).1
  have hint_781 : (1 / 8 : ℝ) * pmeCGLo α ≤ ∫ s in (7 / 8 : ℝ)..1, gAlphaOp α Q.a Q.b y s := by
    have hmono_int := intervalIntegral.integral_mono_on (by norm_num : (7 / 8 : ℝ) ≤ 1)
      intervalIntegrable_const (hint_all.mono_set (uIcc_subset_uIcc hmem78 right_mem_uIcc))
      fun s hs ↦ hg_tail s hs
    simpa [intervalIntegral.integral_const, smul_eq_mul,
      show (1 - 7 / 8 : ℝ) = 1 / 8 by norm_num] using hmono_int
  have hint_lo : (1 / 8 : ℝ) * pmeCGLo α ≤ ∫ s in (0 : ℝ)..1, gAlphaOp α Q.a Q.b y s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem78))
      (hint_all.mono_set (uIcc_subset_uIcc hmem78 right_mem_uIcc))]
    linarith
  have hint_hi : ∫ s in (0 : ℝ)..1, gAlphaOp α Q.a Q.b y s ≤ pmeCGHi α := by
    have hmono_int := intervalIntegral.integral_mono_on zero_le_one hint_all
      intervalIntegrable_const fun s hs ↦ (hg_upper s hs).2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono_int
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, gAlphaOp α Q.a Q.b y s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ (hg_upper s hs).1
  have hCGLo_pos : 0 < pmeCGLo α := by rw [pmeCGLo]; positivity
  refine ⟨hg_upper, ?_, mul_le_mul hAB_hi hint_hi hint_nn (by norm_num)⟩
  rw [show (1 / 16 : ℝ) * pmeCGLo α = (1 / 2 : ℝ) * ((1 / 8 : ℝ) * pmeCGLo α) by ring]
  exact mul_le_mul hAB_lo hint_lo (by positivity) (by linarith)

private lemma pmeFlux_order {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (1 / 16 : ℝ) * pmeCGLo α ≤ 2 * pmeCGHi α := by
  have h := pmeFlux_bounds_tuple hα0 hα1 le_rfl (isUniformPmeTuple_dirichlet (m := 1) hα0 hα1)
  linarith [h.2.1, h.2.2]

/-- Uniform large-$m$ profile norm asymptotics across Dirichlet, Neumann, and Robin boundary
conditions: $\|y\|_\infty = O((1 + m)^{1/m}) = O(1)$, $y(1)^m \asymp m + 1$, and $y(1) \asymp 1$.
-/
theorem pmeVolterraProfile_norm_asymptotics {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c_lo > 0, ∃ C_hi ≥ c_lo, ∃ c_y > 0, ∃ C_y ≥ c_y,
      ∀ m : ℝ, 1 ≤ m →
        ∀ P ∈ ({dirichletExponents α m, neumannExponents α m, robinExponents α m} :
            Set SelfSimilarExponents),
          let y := pmeVolterraProfile α P.a P.b m P.A P.B
          (∀ z ∈ Icc (0 : ℝ) 1, y z ≤ (C_hi * (m + 1)) ^ (1 / m) ∧ y z ≤ C_y) ∧
          (c_lo * (m + 1) ≤ y 1 ^ m ∧ y 1 ^ m ≤ C_hi * (m + 1)) ∧
          (c_y ≤ y 1 ∧ y 1 ≤ C_y) := by
  obtain ⟨_, hClo_pos, _, hCy_pos, hCylo_pos⟩ := pmeConst_pos hα0 hα1
  obtain ⟨hord1, hord2⟩ := pmeConst_order hα0 hα1
  refine ⟨pmeCLo α, hClo_pos, pmeCHi α, hord1, pmeCYLo α, hCylo_pos, pmeCY α, hord2,
    fun m hm P hP ↦ ?_⟩
  have hn := pmeProfile_norm_tuple hα0 hα1 hm (isUniformPmeTuple_mem_canonical hα0 hα1 hm hP)
  exact ⟨hn.1, ⟨hn.2.2.1, hn.2.2.2.1⟩, ⟨hn.2.2.2.2.2.1, hn.2.2.2.2.2.2⟩⟩

/-- Large-$m$ Dirichlet wetting-front asymptotic $\eta^*_D \asymp (m + 1)^{-1/2}$
(`O(m^{-1/2})` as $m \to \infty$). -/
theorem dirichletWettingFront_asymptotics {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c_D > 0, ∃ C_D ≥ c_D, ∀ m : ℝ, 1 ≤ m →
      c_D / Real.sqrt (m + 1) ≤ dirichletWettingFront α m ∧
        dirichletWettingFront α m ≤ C_D / Real.sqrt (m + 1) := by
  obtain ⟨_, hClo_pos, hChi_pos, _, _⟩ := pmeConst_pos hα0 hα1
  have hord := (pmeConst_order hα0 hα1).1
  let c_D : ℝ := 1 / Real.sqrt (pmeCHi α)
  let C_D : ℝ := 1 / Real.sqrt (pmeCLo α)
  have hc_D : 0 < c_D := by positivity
  have hc_le : c_D ≤ C_D :=
    div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hClo_pos)
      (Real.sqrt_le_sqrt hord)
  refine ⟨c_D, hc_D, C_D, hc_le, fun m hm ↦ ?_⟩
  have hn := pmeProfile_norm_tuple hα0 hα1 hm (isUniformPmeTuple_dirichlet (m := m) hα0 hα1)
  have hlo : Real.sqrt (pmeCLo α) * Real.sqrt (m + 1) ≤
      Real.sqrt (pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b m
        (dirichletExponents α m).A (dirichletExponents α m).B 1 ^ m) := by
    rw [← Real.sqrt_mul hClo_pos.le]
    exact Real.sqrt_le_sqrt hn.2.2.1
  have hhi : Real.sqrt (pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b m
        (dirichletExponents α m).A (dirichletExponents α m).B 1 ^ m) ≤
      Real.sqrt (pmeCHi α) * Real.sqrt (m + 1) := by
    rw [← Real.sqrt_mul hChi_pos.le]
    exact Real.sqrt_le_sqrt hn.2.2.2.1
  have hm1_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsq_pos : 0 < Real.sqrt (pmeVolterraProfile α (dirichletExponents α m).a
      (dirichletExponents α m).b m (dirichletExponents α m).A (dirichletExponents α m).B 1 ^ m) :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hClo_pos) hm1_pos) hlo
  rw [dirichletWettingFront_def]
  constructor
  · calc c_D / Real.sqrt (m + 1)
        = 1 / (Real.sqrt (pmeCHi α) * Real.sqrt (m + 1)) := by dsimp only [c_D]; ring
      _ ≤ 1 / Real.sqrt (pmeVolterraProfile α (dirichletExponents α m).a
            (dirichletExponents α m).b m (dirichletExponents α m).A
            (dirichletExponents α m).B 1 ^ m) :=
          div_le_div_of_nonneg_left zero_le_one hsq_pos hhi
  · calc 1 / Real.sqrt (pmeVolterraProfile α (dirichletExponents α m).a
          (dirichletExponents α m).b m (dirichletExponents α m).A (dirichletExponents α m).B 1 ^ m)
        ≤ 1 / (Real.sqrt (pmeCLo α) * Real.sqrt (m + 1)) :=
          div_le_div_of_nonneg_left zero_le_one
            (mul_pos (Real.sqrt_pos.mpr hClo_pos) hm1_pos) hlo
      _ = C_D / Real.sqrt (m + 1) := by dsimp only [C_D]; ring

/-- Uniform large-$m$ decay $O((m + 1)^{-1})$ of the left boundary derivative $y'_-(1)$ and of
interior derivatives `deriv y z` on $(\delta, 1)$ across Dirichlet, Neumann, and Robin boundary
conditions. -/
theorem derivWithin_pmeVolterraProfile_one_asymptotics {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c_d > 0, ∃ C_d ≥ c_d,
      (∀ m : ℝ, 1 ≤ m →
        ∀ P ∈ ({dirichletExponents α m, neumannExponents α m, robinExponents α m} :
            Set SelfSimilarExponents),
          let y := pmeVolterraProfile α P.a P.b m P.A P.B
          let y'1 := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
          c_d / (m + 1) ≤ y'1 ∧ y'1 ≤ C_d / (m + 1)) ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C_δ > 0, ∀ m : ℝ, 1 ≤ m →
        ∀ P ∈ ({dirichletExponents α m, neumannExponents α m, robinExponents α m} :
            Set SelfSimilarExponents),
          ∀ z ∈ Ioo δ 1,
            |deriv (pmeVolterraProfile α P.a P.b m P.A P.B) z| ≤ C_δ / (m + 1) := by
  obtain ⟨hCh_pos, hClo_pos, hChi_pos, hCy_pos, hCylo_pos⟩ := pmeConst_pos hα0 hα1
  obtain ⟨hCG_lo, hCG_hi⟩ := pmeGConst_pos hα0 hα1
  let c_d : ℝ := ((1 / 16 : ℝ) * pmeCGLo α) / pmeCHi α
  let C_d : ℝ := (2 * pmeCGHi α) / pmeCLo α
  have hc_d : 0 < c_d := by positivity
  have hc_le : c_d ≤ C_d :=
    div_le_div₀ (by positivity) (pmeFlux_order hα0 hα1) hClo_pos (pmeConst_order hα0 hα1).1
  refine ⟨c_d, hc_d, C_d, hc_le, fun m hm P hP ↦ ?_, fun δ hδ ↦ ?_⟩
  · intro y y'1
    have hQ := isUniformPmeTuple_mem_canonical hα0 hα1 hm hP
    have hn := pmeProfile_norm_tuple hα0 hα1 hm hQ
    have hf := pmeFlux_bounds_tuple hα0 hα1 hm hQ
    have hy1_pos : 0 < y 1 := lt_of_lt_of_le hCylo_pos hn.2.2.2.2.2.1
    have hy1m_pos : 0 < y 1 ^ m := Real.rpow_pos_of_pos hy1_pos m
    have hnum_nn : 0 ≤ (P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s :=
      (by positivity : 0 ≤ (1 / 16 : ℝ) * pmeCGLo α).trans hf.2.1
    constructor
    · calc c_d / (m + 1)
          = ((1 / 16 : ℝ) * pmeCGLo α) / (pmeCHi α * (m + 1)) := by
            dsimp only [c_d]; field_simp [hChi_pos.ne', (by linarith : m + 1 ≠ 0)]
        _ ≤ ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m :=
            div_le_div₀ hnum_nn hf.2.1 hy1m_pos hn.2.2.2.1
    · calc ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
          ≤ (2 * pmeCGHi α) / (pmeCLo α * (m + 1)) :=
            div_le_div₀ (by positivity) hf.2.2 (mul_pos hClo_pos (by linarith)) hn.2.2.1
        _ = C_d / (m + 1) := by
            dsimp only [C_d]; field_simp [hClo_pos.ne', (by linarith : m + 1 ≠ 0)]
  · let X₀ : ℝ := min δ (1 / 2)
    have hX₀_pos : 0 < X₀ := lt_min hδ.1 (by norm_num)
    have hX₀_half : X₀ ≤ 1 / 2 := min_le_right _ _
    let C_δ : ℝ := (3 * pmeCGHi α) / (pmeCHalf α * X₀ ^ (2 - α))
    refine ⟨C_δ, by positivity, fun m hm P hP z hz ↦ ?_⟩
    have hQ := isUniformPmeTuple_mem_canonical hα0 hα1 hm hP
    obtain ⟨hm0, ha, _, hb0, hb1, hA, hB0, _⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
    have hQ_copy := hQ
    rcases hQ with ⟨_, _, _, _, _, _, hA2B, _, _⟩
    let y := pmeVolterraProfile α P.a P.b m P.A P.B
    have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm0 hA hB0
    have hn := pmeProfile_norm_tuple hα0 hα1 hm hQ_copy
    have hf := pmeFlux_bounds_tuple hα0 hα1 hm hQ_copy
    have hmono := pmeProfile_monotoneOn hα0 hα1 hm hQ_copy
    have hz01 : z ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1.trans hz.1, hz.2⟩
    have hd_pos := deriv_pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm0 hA hB0 hz01
    have hflux := pmeVolterraProfile_flux_eq hα0.le hα1 ha hb0 hb1 hm0 hA hB0 hz01
    have hg_cont : ContinuousOn (gAlphaOp α P.a P.b y) (Icc 0 1) :=
      continuousOn_gAlphaOp hα1 (by linarith) hb0 hy.continuousOn
    have hnum_le : P.B * (1 - z) * gAlphaOp α P.a P.b y z +
        (P.A + P.B) * ∫ s in (0 : ℝ)..z, gAlphaOp α P.a P.b y s ≤ 3 * pmeCGHi α := by
      have hg_z : 0 ≤ gAlphaOp α P.a P.b y z ∧ gAlphaOp α P.a P.b y z ≤ pmeCGHi α :=
        hf.1 z ⟨hz01.1.le, hz01.2.le⟩
      have h1 : P.B * (1 - z) * gAlphaOp α P.a P.b y z ≤ P.B * pmeCGHi α := by
        have h1z_le : 1 - z ≤ 1 := by linarith [hz01.1]
        have h1z_nn : 0 ≤ 1 - z := sub_nonneg.mpr hz01.2.le
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h1z_le hB0.le) hg_z.2 hg_z.1
          (by positivity)).trans_eq (by ring)
      have h2 : ∫ s in (0 : ℝ)..z, gAlphaOp α P.a P.b y s ≤ pmeCGHi α := by
        have hmono_int := intervalIntegral.integral_mono_on hz01.1.le
          ((hg_cont.mono (Icc_subset_Icc_right hz01.2.le)).intervalIntegrable_of_Icc hz01.1.le)
          (intervalIntegrable_const (μ := volume))
          fun s hs ↦ (hf.1 s ⟨hs.1, hs.2.trans hz01.2.le⟩).2
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono_int
        exact hmono_int.trans (mul_le_of_le_one_left hCG_hi.le hz01.2.le)
      calc P.B * (1 - z) * gAlphaOp α P.a P.b y z +
            (P.A + P.B) * ∫ s in (0 : ℝ)..z, gAlphaOp α P.a P.b y s
          ≤ P.B * pmeCGHi α + (P.A + P.B) * pmeCGHi α :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (add_nonneg hA hB0.le))
        _ = (P.A + 2 * P.B) * pmeCGHi α := by ring
        _ ≤ 3 * pmeCGHi α := mul_le_mul_of_nonneg_right hA2B hCG_hi.le
    have hyX₀_pow := hn.2.1 X₀ ⟨hX₀_pos.le, hX₀_half⟩
    have hyz_ge : y X₀ ≤ y z :=
      hmono ⟨hX₀_pos.le, hX₀_half.trans (by norm_num)⟩ ⟨hz01.1.le, hz01.2.le⟩
        ((min_le_left δ (1 / 2)).trans hz.1.le)
    have hyz_pow_ge : pmeCHalf α * (m + 1) * X₀ ^ (2 - α) ≤ y z ^ m :=
      hyX₀_pow.trans (Real.rpow_le_rpow
        (hy.nonneg ⟨hX₀_pos.le, hX₀_half.trans (by norm_num)⟩) hyz_ge hm0.le)
    have hyz_pos : 0 < y z := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm0 hA hB0 z
      ⟨hz01.1, hz01.2.le⟩
    rw [abs_of_pos hd_pos]
    calc deriv y z
        = (y z ^ m * deriv y z) / y z ^ m := by
          rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hyz_pos m).ne']
      _ ≤ (3 * pmeCGHi α) / (pmeCHalf α * (m + 1) * X₀ ^ (2 - α)) := by
          rw [hflux]
          exact div_le_div₀ (by positivity) hnum_le
            (mul_pos (mul_pos hCh_pos (by linarith)) (Real.rpow_pos_of_pos hX₀_pos _)) hyz_pow_ge
      _ = C_δ / (m + 1) := by
          dsimp only [C_δ]
          field_simp [hCh_pos.ne', (Real.rpow_pos_of_pos hX₀_pos (2 - α)).ne',
            (by linarith : m + 1 ≠ 0)]

/-- Large-$m$ Neumann wetting-front asymptotic $\eta^*_N \asymp 1$ ($O(1)$ and bounded away from
$0$). -/
theorem neumannWettingFront_asymptotics {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c_N > 0, ∃ C_N ≥ c_N, ∀ m : ℝ, 1 ≤ m →
      c_N ≤ neumannWettingFront α m ∧ neumannWettingFront α m ≤ C_N := by
  obtain ⟨hCGLo_pos, hCGHi_pos⟩ := pmeGConst_pos hα0 hα1
  let F_lo : ℝ := (1 / 16 : ℝ) * pmeCGLo α
  let F_hi : ℝ := 2 * pmeCGHi α
  have hFlo_pos : 0 < F_lo := by positivity
  have hFhi_pos : 0 < F_hi := by positivity
  let c_N : ℝ := min 1 (1 / F_hi)
  let C_N : ℝ := max 1 (1 / F_lo)
  refine ⟨c_N, lt_min one_pos (by positivity), C_N,
    (min_le_left 1 (1 / F_hi)).trans (le_max_left 1 (1 / F_lo)), fun m hm ↦ ?_⟩
  have hQ := isUniformPmeTuple_neumann hα0 hα1 hm
  have hf := pmeFlux_bounds_tuple hα0 hα1 hm hQ
  obtain ⟨hm0, ha, _, hb0, hb1, hA, hB0, _⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
  let P := neumannExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let F : ℝ := (P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s
  have hy1_pos : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm0 hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hF_pos : 0 < F := hFlo_pos.trans_le hf.2.1
  have hbase_eq : (m + 1) / ((m + 1) * y 1 ^ m * (F / y 1 ^ m)) = 1 / F := by
    field_simp [show m + 1 ≠ 0 by linarith, (Real.rpow_pos_of_pos hy1_pos m).ne', hF_pos.ne']
  have hexp_pos : 0 < m / (m + 2) := div_pos hm0 (by linarith)
  have hexp_le : m / (m + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [neumannWettingFront_def]
  dsimp only
  change c_N ≤ ((m + 1) / ((m + 1) * y 1 ^ m * (F / y 1 ^ m))) ^ (m / (m + 2)) ∧
    ((m + 1) / ((m + 1) * y 1 ^ m * (F / y 1 ^ m))) ^ (m / (m + 2)) ≤ C_N
  rw [hbase_eq]
  constructor
  · have h1 : c_N ≤ 1 / F := (min_le_right 1 (1 / F_hi)).trans
      (div_le_div_of_nonneg_left zero_le_one hF_pos hf.2.2)
    have h2 : c_N ≤ c_N ^ (m / (m + 2)) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (lt_min one_pos (by positivity)) (min_le_left _ _) hexp_le
    exact h2.trans (Real.rpow_le_rpow (lt_min one_pos (by positivity)).le h1 hexp_pos.le)
  · have h1 : 1 / F ≤ C_N := (div_le_div_of_nonneg_left zero_le_one hFlo_pos hf.2.1).trans
      (le_max_right 1 (1 / F_lo))
    have h2 : C_N ^ (m / (m + 2)) ≤ C_N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (le_max_left 1 (1 / F_lo)) hexp_le
    exact (Real.rpow_le_rpow (by positivity) h1 hexp_pos.le).trans h2

/-- Large-$m$ Robin wetting-front asymptotic $\eta^*_R \asymp 1$ ($O(1)$ and bounded away from $0$).
-/
theorem robinWettingFront_asymptotics {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c_R > 0, ∃ C_R ≥ c_R, ∀ m : ℝ, 1 ≤ m →
      c_R ≤ robinWettingFront α m ∧ robinWettingFront α m ≤ C_R := by
  obtain ⟨_, _, _, hCy_pos, hCylo_pos⟩ := pmeConst_pos hα0 hα1
  obtain ⟨hCGLo_pos, hCGHi_pos⟩ := pmeGConst_pos hα0 hα1
  let F_lo : ℝ := (1 / 16 : ℝ) * pmeCGLo α
  let F_hi : ℝ := 2 * pmeCGHi α
  let c_R : ℝ := pmeCYLo α / F_hi
  let C_R : ℝ := pmeCY α / F_lo
  have hFlo_pos : 0 < F_lo := by positivity
  have hFhi_pos : 0 < F_hi := by positivity
  refine ⟨c_R, div_pos hCylo_pos hFhi_pos, C_R,
    div_le_div₀ hCy_pos.le (pmeConst_order hα0 hα1).2 hFlo_pos (pmeFlux_order hα0 hα1),
    fun m hm ↦ ?_⟩
  have hQ := isUniformPmeTuple_robin hα0 hα1 hm
  have hn := pmeProfile_norm_tuple hα0 hα1 hm hQ
  have hf := pmeFlux_bounds_tuple hα0 hα1 hm hQ
  obtain ⟨hm0, ha, _, hb0, hb1, hA, hB0, _⟩ := isUniformPmeTuple_basic hα0 hα1 hm hQ
  let P := robinExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let F : ℝ := (P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s
  have hy1_pos : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm0 hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hF_lo : F_lo ≤ F := hf.2.1
  have hF_hi : F ≤ F_hi := hf.2.2
  have hF_pos : 0 < F := hFlo_pos.trans_le hF_lo
  have hy1_split : y 1 ^ m = y 1 * y 1 ^ (m - 1) := by
    conv_lhs => rw [show m = 1 + (m - 1) by ring]
    rw [Real.rpow_add hy1_pos, Real.rpow_one]
  have hfrac_eq : m / (m * y 1 ^ (m - 1) * (F / y 1 ^ m)) = y 1 / F := by
    rw [hy1_split]
    have hym1_pos : 0 < y 1 ^ (m - 1) := Real.rpow_pos_of_pos hy1_pos _
    field_simp [hm0.ne', hy1_pos.ne', hym1_pos.ne', hF_pos.ne']
  rw [robinWettingFront_def]
  dsimp only
  change c_R ≤ m / (m * y 1 ^ (m - 1) * (F / y 1 ^ m)) ∧
    m / (m * y 1 ^ (m - 1) * (F / y 1 ^ m)) ≤ C_R
  rw [hfrac_eq]
  exact ⟨div_le_div₀ (by positivity) hn.2.2.2.2.2.1 hF_pos hF_hi,
    div_le_div₀ hCy_pos.le hn.2.2.2.2.2.2 hFlo_pos hF_lo⟩

/-! ### 4. Section 4.4 — Temporal Complexity Comparison -/

/-- L1 time-fractional difference weight $a_{k,i} = (i - k + 2)^{1 - \alpha}
- 2 (i - k + 1)^{1 - \alpha} + (i - k)^{1 - \alpha}$, stated with real differences so no
`ℕ`-subtraction truncation occurs. -/
noncomputable def fdL1Weight (α : ℝ) (k i : ℕ) : ℝ :=
  ((i : ℝ) - (k : ℝ) + 2) ^ (1 - α) - 2 * ((i : ℝ) - (k : ℝ) + 1) ^ (1 - α) +
    ((i : ℝ) - (k : ℝ)) ^ (1 - α)

/-- Definitional unfolding of `fdL1Weight`. -/
lemma fdL1Weight_def (α : ℝ) (k i : ℕ) :
    fdL1Weight α k i =
      ((i : ℝ) - (k : ℝ) + 2) ^ (1 - α) - 2 * ((i : ℝ) - (k : ℝ) + 1) ^ (1 - α) +
        ((i : ℝ) - (k : ℝ)) ^ (1 - α) := rfl

@[simp, grind =] theorem fdL1Weight_apply (α : ℝ) (k i : ℕ) :
    fdL1Weight α k i =
      ((i : ℝ) - (k : ℝ) + 2) ^ (1 - α) - 2 * ((i : ℝ) - (k : ℝ) + 1) ^ (1 - α) +
        ((i : ℝ) - (k : ℝ)) ^ (1 - α) := rfl

/-- Exact telescoping identity $\sum_{k=1}^i a_{k,i} = (i + 1)^{1 - \alpha} - i^{1 - \alpha} - 1$
for the L1 weights when $\alpha < 1$. -/
theorem sum_fdL1Weight {α : ℝ} (hα1 : α < 1) (i : ℕ) :
    ∑ k ∈ Finset.Icc 1 i, fdL1Weight α k i =
      ((i : ℝ) + 1) ^ (1 - α) - (i : ℝ) ^ (1 - α) - 1 := by
  let b : ℕ → ℝ := fun l ↦ ((l : ℝ) + 1) ^ (1 - α) - (l : ℝ) ^ (1 - α)
  have hbij : ∑ k ∈ Finset.Icc 1 i, fdL1Weight α k i =
      ∑ l ∈ Finset.range i, (b (l + 1) - b l) := by
    refine Finset.sum_bij (fun k _ ↦ i - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun l hl ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_range] at hl
      exact ⟨i - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hk
      have hsub : ((i - k : ℕ) : ℝ) = (i : ℝ) - (k : ℝ) := Nat.cast_sub hk.2
      dsimp only [fdL1Weight, b]
      rw [Nat.cast_add, Nat.cast_one, hsub]
      ring
  rw [hbij, Finset.sum_range_sub (fun l ↦ b l) i]
  dsimp only [b]
  rw [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  ring

/-- Total number of off-diagonal Volterra weight evaluations $\sum_{n=1}^N n = N(N + 1) / 2$ across
steps $1 \le n \le N$, and total floating-point operations $\sum_{i=1}^N 2 i = N(N + 1)$ for the
L1 history dot products with $a_{k,i}$. -/
theorem scheme_history_sum_counts (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2) ∧
    (∑ i ∈ Finset.Icc 1 N, 2 * ((Finset.Icc 1 i).card : ℝ) = (N : ℝ) * ((N : ℝ) + 1)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have hcard : (Finset.Icc 1 (m + 1)).card = m + 1 := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, hcard, ih.1, ih.2]
    push_cast; constructor <;> ring

/-- Temporal operation count of the explicit Volterra quadrature scheme:
$(2 + c_I)\frac{N(N + 1)}{2} + N + 1 + 3 c_I + c_E$. -/
noncomputable def volterraSchemeOps (c_I c_E : ℝ) (N : ℕ) : ℝ :=
  (2 + c_I) * ((N : ℝ) * ((N : ℝ) + 1) / 2) + (N : ℝ) + 1 + 3 * c_I + c_E

/-- Definitional unfolding of `volterraSchemeOps`. -/
lemma volterraSchemeOps_def (c_I c_E : ℝ) (N : ℕ) :
    volterraSchemeOps c_I c_E N =
      (2 + c_I) * ((N : ℝ) * ((N : ℝ) + 1) / 2) + (N : ℝ) + 1 + 3 * c_I + c_E := rfl

@[simp, grind =] theorem volterraSchemeOps_apply (c_I c_E : ℝ) (N : ℕ) :
    volterraSchemeOps c_I c_E N =
      (2 + c_I) * ((N : ℝ) * ((N : ℝ) + 1) / 2) + (N : ℝ) + 1 + 3 * c_I + c_E := rfl

/-- Temporal operation count of the implicit finite-difference L1 scheme:
$N(N + 1) c_F + N (c_T N)$. -/
noncomputable def fdL1SchemeOps (c_F c_T : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * ((N : ℝ) + 1) * c_F + (N : ℝ) * (c_T * (N : ℝ))

/-- Definitional unfolding of `fdL1SchemeOps`. -/
lemma fdL1SchemeOps_def (c_F c_T : ℝ) (N : ℕ) :
    fdL1SchemeOps c_F c_T N =
      (N : ℝ) * ((N : ℝ) + 1) * c_F + (N : ℝ) * (c_T * (N : ℝ)) := rfl

@[simp, grind =] theorem fdL1SchemeOps_apply (c_F c_T : ℝ) (N : ℕ) :
    fdL1SchemeOps c_F c_T N =
      (N : ℝ) * ((N : ℝ) + 1) * c_F + (N : ℝ) * (c_T * (N : ℝ)) := rfl

private lemma volterraSchemeOps_le_quad {c_I c_E : ℝ} {N : ℕ}
    (hcI : 0 ≤ c_I) (hcE : 0 ≤ c_E) (hN : 1 ≤ N) :
    volterraSchemeOps c_I c_E N ≤ (4 + 4 * c_I + c_E) * (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [volterraSchemeOps_def]
  nlinarith [sq_nonneg ((N : ℝ) - 1)]

/-- $O(\varepsilon^{-1})$ temporal complexity of the Volterra quadrature scheme: for $C > 0$,
$c_I, c_E \ge 0$, there exists $K_V > 0$ such that for all $\varepsilon \in (0, 1]$ with
$N = \lceil \sqrt{C / \varepsilon} \rceil$, both $C / N^2 \le \varepsilon$ and
`volterraSchemeOps c_I c_E N ≤ K_V * ε⁻¹`. -/
theorem volterraSchemeOps_bigO_inv_eps {C c_I c_E : ℝ}
    (hC : 0 < C) (hcI : 0 ≤ c_I) (hcE : 0 ≤ c_E) :
    ∃ K_V > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      let N := Nat.ceil (Real.sqrt (C / ε))
      1 ≤ N ∧ C / (N : ℝ) ^ 2 ≤ ε ∧ volterraSchemeOps c_I c_E N ≤ K_V * ε⁻¹ := by
  let M : ℝ := max 1 (Real.sqrt C)
  have hM1 : 1 ≤ M := le_max_left _ _
  let K_V : ℝ := (4 + 4 * c_I + c_E) * (M + 1) ^ 2
  refine ⟨K_V, by positivity, fun ε hε ↦ ?_⟩
  intro N
  have hε0 : 0 < ε := hε.1
  have hsqrt_pos : 0 < Real.sqrt (C / ε) := Real.sqrt_pos.mpr (div_pos hC hε0)
  have hN_pos : 1 ≤ N := Nat.ceil_pos.mpr hsqrt_pos
  have hsq_ge : C / ε ≤ (N : ℝ) ^ 2 :=
    (Real.sq_sqrt (div_pos hC hε0).le).symm.trans_le
      (pow_le_pow_left₀ hsqrt_pos.le (Nat.le_ceil _) 2)
  have herr_le : C / (N : ℝ) ^ 2 ≤ ε :=
    (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).mpr
      ((div_le_iff₀ hε0).mp hsq_ge |>.trans_eq (mul_comm _ _))
  have hinv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε.2
  have hsqrt_inv_ge1 : 1 ≤ Real.sqrt ε⁻¹ := by
    rw [Real.le_sqrt zero_le_one (zero_le_one.trans hinv_ge1)]; simpa using hinv_ge1
  have hN_le : (N : ℝ) ≤ (M + 1) * Real.sqrt ε⁻¹ := by
    calc (N : ℝ) ≤ Real.sqrt C * Real.sqrt ε⁻¹ + 1 := by
          rw [← Real.sqrt_mul hC.le, ← div_eq_mul_inv]
          exact (Nat.ceil_lt_add_one hsqrt_pos.le).le
      _ ≤ M * Real.sqrt ε⁻¹ + 1 * Real.sqrt ε⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
            (by simpa using hsqrt_inv_ge1)
      _ = (M + 1) * Real.sqrt ε⁻¹ := by ring
  have hN2_le : (N : ℝ) ^ 2 ≤ (M + 1) ^ 2 * ε⁻¹ := by
    calc (N : ℝ) ^ 2 ≤ ((M + 1) * Real.sqrt ε⁻¹) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
      _ = (M + 1) ^ 2 * ε⁻¹ := by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hε0.le)]
  exact ⟨hN_pos, herr_le, (volterraSchemeOps_le_quad hcI hcE hN_pos).trans
    ((mul_le_mul_of_nonneg_left hN2_le (by positivity)).trans_eq (by dsimp [K_V]; ring))⟩

private lemma fdL1_grid_bounds {C T α ε : ℝ} (hC : 0 < C) (hT : 0 < T)
    (_hα0 : 0 < α) (hα1 : α < 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    let N_F := Nat.ceil (T * (C / ε) ^ (1 / (2 - α)))
    1 ≤ N_F ∧ C * (T / (N_F : ℝ)) ^ (2 - α) ≤ ε ∧
    T * C ^ (1 / (2 - α)) * ε ^ (-(1 / (2 - α))) ≤ (N_F : ℝ) ∧
    (N_F : ℝ) ≤ (max 1 (T * C ^ (1 / (2 - α))) + 1) * ε ^ (-(1 / (2 - α))) := by
  intro N_F
  have hε0 : 0 < ε := hε.1
  have h2α : 0 < 2 - α := by linarith
  have hbase_pos : 0 < T * (C / ε) ^ (1 / (2 - α)) :=
    mul_pos hT (Real.rpow_pos_of_pos (div_pos hC hε0) _)
  have hNF_pos : 1 ≤ N_F := Nat.ceil_pos.mpr hbase_pos
  have hNF_ge : T * (C / ε) ^ (1 / (2 - α)) ≤ (N_F : ℝ) := Nat.le_ceil _
  have hsplit : T * (C / ε) ^ (1 / (2 - α)) =
      T * C ^ (1 / (2 - α)) * ε ^ (-(1 / (2 - α))) := by
    rw [div_eq_mul_inv, Real.mul_rpow hC.le (inv_nonneg.mpr hε0.le),
      Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le, mul_assoc]
  have herr : C * (T / (N_F : ℝ)) ^ (2 - α) ≤ ε := by
    have hNF_rpos : 0 < (N_F : ℝ) := by exact_mod_cast hNF_pos
    have hdiv_le : T / (N_F : ℝ) ≤ ((C / ε) ^ (1 / (2 - α)))⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hNF_rpos (Real.rpow_pos_of_pos (div_pos hC hε0) _)]
      linarith
    have hrpow := Real.rpow_le_rpow (div_nonneg hT.le hNF_rpos.le) hdiv_le h2α.le
    rw [Real.inv_rpow (Real.rpow_nonneg (div_nonneg hC.le hε0.le) _),
      ← Real.rpow_mul (div_nonneg hC.le hε0.le), one_div_mul_cancel h2α.ne',
      Real.rpow_one, inv_div] at hrpow
    exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans_eq (mul_div_cancel₀ _ hC.ne')
  have hpow_ge1 : 1 ≤ ε ^ (-(1 / (2 - α))) := by
    rw [Real.rpow_neg hε0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
      (Real.rpow_le_one hε0.le hε.2 (one_div_pos.mpr h2α).le)
  have hNF_le : (N_F : ℝ) ≤ (max 1 (T * C ^ (1 / (2 - α))) + 1) * ε ^ (-(1 / (2 - α))) := by
    calc (N_F : ℝ) ≤ T * C ^ (1 / (2 - α)) * ε ^ (-(1 / (2 - α))) + 1 :=
          hsplit ▸ (Nat.ceil_lt_add_one hbase_pos.le).le
      _ ≤ max 1 (T * C ^ (1 / (2 - α))) * ε ^ (-(1 / (2 - α))) + 1 * ε ^ (-(1 / (2 - α))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε0.le _))
            (by simpa using hpow_ge1)
      _ = (max 1 (T * C ^ (1 / (2 - α))) + 1) * ε ^ (-(1 / (2 - α))) := by ring
  exact ⟨hNF_pos, herr, hsplit ▸ hNF_ge, hNF_le⟩

/-- $\Theta(\varepsilon^{-2/(2-\alpha)})$ temporal complexity of the implicit finite-difference L1
scheme. -/
theorem fdL1SchemeOps_theta_rpow {C T α c_F c_T : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hcF : 0 < c_F) (hcT : 0 ≤ c_T) :
    ∃ K_lo > 0, ∃ K_hi ≥ K_lo, ∀ ε ∈ Ioc (0 : ℝ) 1,
      let N_F := Nat.ceil (T * (C / ε) ^ (1 / (2 - α)))
      1 ≤ N_F ∧ C * (T / (N_F : ℝ)) ^ (2 - α) ≤ ε ∧
      K_lo * ε ^ (-(2 / (2 - α))) ≤ fdL1SchemeOps c_F c_T N_F ∧
      fdL1SchemeOps c_F c_T N_F ≤ K_hi * ε ^ (-(2 / (2 - α))) := by
  have h2α : 0 < 2 - α := by linarith
  let A : ℝ := T * C ^ (1 / (2 - α))
  have hA_pos : 0 < A := by positivity
  let B : ℝ := max 1 A + 1
  have hB_pos : 0 < B := by positivity
  let K_lo : ℝ := c_F * A ^ 2
  let K_hi : ℝ := (2 * c_F + c_T) * B ^ 2
  have hK_le : K_lo ≤ K_hi := mul_le_mul (by linarith)
    (pow_le_pow_left₀ hA_pos.le ((le_max_right 1 A).trans (by linarith)) 2)
    (sq_nonneg A) (by positivity)
  refine ⟨K_lo, by positivity, K_hi, hK_le, fun ε hε ↦ ?_⟩
  intro N_F
  obtain ⟨hNF_pos, herr, hNF_lo, hNF_hi⟩ := fdL1_grid_bounds hC hT hα0 hα1 hε
  have hε0 : 0 < ε := hε.1
  have hNF1 : (1 : ℝ) ≤ (N_F : ℝ) := by exact_mod_cast hNF_pos
  have hexp_sq : (ε ^ (-(1 / (2 - α)))) ^ 2 = ε ^ (-(2 / (2 - α))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; congr 1; push_cast; ring
  have hops_lo : K_lo * ε ^ (-(2 / (2 - α))) ≤ fdL1SchemeOps c_F c_T N_F := by
    have hquad_lo : c_F * (N_F : ℝ) ^ 2 ≤ fdL1SchemeOps c_F c_T N_F := by
      rw [fdL1SchemeOps_def]
      have hct_nn : 0 ≤ (N_F : ℝ) * (c_T * (N_F : ℝ)) := by positivity
      nlinarith
    exact (by dsimp [K_lo, A]; rw [← hexp_sq]; ring :
      K_lo * ε ^ (-(2 / (2 - α))) = c_F * (A * ε ^ (-(1 / (2 - α)))) ^ 2).trans_le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNF_lo 2) hcF.le).trans
        hquad_lo)
  have hops_hi : fdL1SchemeOps c_F c_T N_F ≤ K_hi * ε ^ (-(2 / (2 - α))) := by
    have hquad_hi : fdL1SchemeOps c_F c_T N_F ≤ (2 * c_F + c_T) * (N_F : ℝ) ^ 2 := by
      rw [fdL1SchemeOps_def]; nlinarith [sq_nonneg ((N_F : ℝ) - 1)]
    exact hquad_hi.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg N_F) hNF_hi 2) (by positivity)).trans_eq
      (by dsimp [K_hi]; rw [mul_pow, hexp_sq, mul_assoc]))
  exact ⟨hNF_pos, herr, hops_lo, hops_hi⟩

/-- Asymptotic temporal speedup of the Volterra quadrature scheme over the finite-difference L1
scheme as the prescribed tolerance $\varepsilon \to 0^+$: since $2 / (2 - \alpha) > 1$ for
$\alpha \in (0, 1)$, the complexity ratio tends to $0$. -/
theorem volterra_asymptotically_faster_than_fdL1 {C T α c_I c_E c_F c_T : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hcI : 0 ≤ c_I) (hcE : 0 ≤ c_E) (hcF : 0 < c_F) (hcT : 0 ≤ c_T) :
    let N_V : ℝ → ℕ := fun ε ↦ Nat.ceil (Real.sqrt (C / ε))
    let N_F : ℝ → ℕ := fun ε ↦ Nat.ceil (T * (C / ε) ^ (1 / (2 - α)))
    Tendsto (fun ε ↦ volterraSchemeOps c_I c_E (N_V ε) / fdL1SchemeOps c_F c_T (N_F ε))
      (𝓝[>] 0) (𝓝 0) := by
  intro N_V N_F
  obtain ⟨K_V, hKV, hV_bd⟩ := volterraSchemeOps_bigO_inv_eps hC hcI hcE
  obtain ⟨K_lo, hKlo, _, _, hF_bd⟩ := fdL1SchemeOps_theta_rpow hC hT hα0 hα1 hcF hcT
  have h2α : 0 < 2 - α := by linarith
  let p : ℝ := α / (2 - α)
  have hp : 0 < p := div_pos hα0 h2α
  have hrpow_lim : Tendsto (fun ε : ℝ ↦ (K_V / K_lo) * ε ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt (s := Ioi 0)
    simpa [Real.zero_rpow hp.ne', mul_zero] using hc.tendsto.const_mul (K_V / K_lo)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_lim ?_ ?_
  · filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds one_pos)] with ε hε
    have hV_nn : 0 ≤ volterraSchemeOps c_I c_E (N_V ε) := by rw [volterraSchemeOps_def]; positivity
    have hF_pos := lt_of_lt_of_le (mul_pos hKlo (Real.rpow_pos_of_pos hε.1 _))
      (hF_bd ε ⟨hε.1, hε.2.le⟩).2.2.1
    exact div_nonneg hV_nn hF_pos.le
  · filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds one_pos)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hexp_eq : ε⁻¹ / ε ^ (-(2 / (2 - α))) = ε ^ p := by
      rw [← Real.rpow_neg_one, ← Real.rpow_sub hε0]
      congr 1; dsimp [p]; field_simp [h2α.ne']; ring
    exact (div_le_div₀ (by positivity) (hV_bd ε ⟨hε0, hε.2.le⟩).2.2
      (mul_pos hKlo (Real.rpow_pos_of_pos hε0 _)) (hF_bd ε ⟨hε0, hε.2.le⟩).2.2.1).trans_eq
      (by rw [← hexp_eq]; ring)

end Papers.arxiv_2106_05138
