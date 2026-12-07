module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maor Siboni, Pavel Sasorov, Baruch Meerson,
   "Fluctuations of a swarm of Brownian bees", arXiv:2106.11619 (v2),
   https://arxiv.org/abs/2106.11619, DOI: https://doi.org/10.1103/PhysRevE.104.054131. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11619.Defs
public import Papers.arxiv_2106_11619.ModeKernels
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Stochastic Mode Amplitudes, $L^2(\mu)$ COM Process, and Two-Time Covariances

Defines the stochastic eigenmode amplitudes and partial sums for the linearized center of mass
$X(t)$ and swarm radius fluctuations $\delta\ell_b(t)$, $\delta\ell_d(t)$, $\delta\ell(t)$,
constructs $X(t)$ as the $L^2(\mu)$ limit of its eigenmode expansion, and proves the exact
double-sum two-time covariance formulas matching Eqs. `COM20`–`COM50` and `L30`–`L80` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.11619».comMode`, `Papers.«arxiv-2106.11619».comPartialSum`,
  `Papers.«arxiv-2106.11619».comProcess`: individual COM modes, $K$-mode partial sums, and their
  $L^2(\mu)$ limit $X(t)$ (Eqs. `COM10`, `COM30`).
- `Papers.«arxiv-2106.11619».covariance_comProcess_eq`: exact two-time COM covariance double
  series (Eqs. `COM20`, `COM40`, `COM50`).
- `Papers.«arxiv-2106.11619».radiusBranchMode`, `Papers.«arxiv-2106.11619».radiusDiffMode`,
  `Papers.«arxiv-2106.11619».radiusMode`: individual mode amplitudes for $\delta\ell_b(t)$,
  $\delta\ell_d(t)$, and $\delta\ell(t)$ (Eqs. `LIN170`, `L40`).
- `Papers.«arxiv-2106.11619».radiusBranchPartialSum`,
  `Papers.«arxiv-2106.11619».radiusDiffPartialSum`,
  `Papers.«arxiv-2106.11619».radiusPartialSum`: $K$-mode partial sums and their exact finite and
  $\tau \ne 0$ limiting two-time covariances (Eqs. `L30`–`L80`).

## Source correspondence

- `SSM_revision_final.tex` Eqs. `COM10`–`COM50` and `L30`–`L80`.
-/

public section

namespace Papers.arxiv_2106_11619

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-! ### Stochastic Mode Amplitudes and Partial Sums (Eqs. `COM30`, `L40`) -/

/-- Mode $n \ge 1$ contribution to the center-of-mass fluctuation $X(t)$ (Eq. `COM30`). -/
@[expose] noncomputable def comMode {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ)
    (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  η (comBranchKernel N n t) ω + χ (comDiffKernel N n t) ω

/-- Definitional formula for `comMode`. -/
lemma comMode_def {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    comMode η χ N n t ω = η (comBranchKernel N n t) ω + χ (comDiffKernel N n t) ω := rfl

/-- $K$-mode partial sum $\sum_{n=1}^K \mathrm{comMode}_n(t)$ of the COM fluctuation. -/
@[expose] noncomputable def comPartialSum {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ)
    (K : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range K, comMode η χ N (n + 1) t ω

/-- Definitional formula for `comPartialSum`. -/
lemma comPartialSum_def {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (K : ℕ) (t : ℝ)
    (ω : Ω) :
    comPartialSum η χ N K t ω = ∑ n ∈ Finset.range K, comMode η χ N (n + 1) t ω := rfl

/-- Mode $n \ge 1$ branching contribution to the swarm radius fluctuation $\delta\ell_b(t)$
(Eq. `L40`). -/
@[expose] noncomputable def radiusBranchMode {Ω : Type*} (η : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ)
    (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  η (radiusBranchKernel N n t) ω

/-- Definitional formula for `radiusBranchMode`. -/
lemma radiusBranchMode_def {Ω : Type*} (η : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (n : ℕ) (t : ℝ)
    (ω : Ω) :
    radiusBranchMode η N n t ω = η (radiusBranchKernel N n t) ω := rfl

/-- Mode $n \ge 1$ Brownian-diffusion contribution to the swarm radius fluctuation
$\delta\ell_d(t)$ (Eq. `L40`). -/
@[expose] noncomputable def radiusDiffMode {Ω : Type*} (χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ)
    (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  χ (radiusDiffKernel N n t) ω

/-- Definitional formula for `radiusDiffMode`. -/
lemma radiusDiffMode_def {Ω : Type*} (χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (n : ℕ) (t : ℝ)
    (ω : Ω) :
    radiusDiffMode χ N n t ω = χ (radiusDiffKernel N n t) ω := rfl

/-- Total mode $n \ge 1$ contribution to the swarm radius fluctuation $\delta\ell(t)$
(Eq. `LIN170`). -/
@[expose] noncomputable def radiusMode {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ)
    (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  radiusBranchMode η N n t ω + radiusDiffMode χ N n t ω

/-- Definitional formula for `radiusMode`. -/
lemma radiusMode_def {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    radiusMode η χ N n t ω = radiusBranchMode η N n t ω + radiusDiffMode χ N n t ω := rfl

/-- $K$-mode partial sum $\delta\ell_{b,K}(t)$ of the branching swarm radius fluctuation. -/
@[expose] noncomputable def radiusBranchPartialSum {Ω : Type*} (η : (ℝ × ℝ → ℝ) → Ω → ℝ)
    (N : ℝ) (K : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range K, radiusBranchMode η N (n + 1) t ω

/-- Definitional formula for `radiusBranchPartialSum`. -/
lemma radiusBranchPartialSum_def {Ω : Type*} (η : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (K : ℕ) (t : ℝ)
    (ω : Ω) :
    radiusBranchPartialSum η N K t ω =
      ∑ n ∈ Finset.range K, radiusBranchMode η N (n + 1) t ω := rfl

/-- $K$-mode partial sum $\delta\ell_{d,K}(t)$ of the diffusion swarm radius fluctuation. -/
@[expose] noncomputable def radiusDiffPartialSum {Ω : Type*} (χ : (ℝ × ℝ → ℝ) → Ω → ℝ)
    (N : ℝ) (K : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range K, radiusDiffMode χ N (n + 1) t ω

/-- Definitional formula for `radiusDiffPartialSum`. -/
lemma radiusDiffPartialSum_def {Ω : Type*} (χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (K : ℕ) (t : ℝ)
    (ω : Ω) :
    radiusDiffPartialSum χ N K t ω =
      ∑ n ∈ Finset.range K, radiusDiffMode χ N (n + 1) t ω := rfl

/-- $K$-mode partial sum $\delta\ell_K(t) = \delta\ell_{b,K}(t) + \delta\ell_{d,K}(t)$ of the
total swarm radius fluctuation. -/
@[expose] noncomputable def radiusPartialSum {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ)
    (K : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  radiusBranchPartialSum η N K t ω + radiusDiffPartialSum χ N K t ω

/-- Definitional formula for `radiusPartialSum`. -/
lemma radiusPartialSum_def {Ω : Type*} (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N : ℝ) (K : ℕ) (t : ℝ)
    (ω : Ω) :
    radiusPartialSum η χ N K t ω =
      radiusBranchPartialSum η N K t ω + radiusDiffPartialSum χ N K t ω := rfl

/-! ### Finset Moment & Covariance Helpers -/

private lemma memLp_two_finset_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (h0 : ∀ i ∈ s, ∫ ω, f i ω ∂μ = 0) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := (hf a (Finset.mem_insert_self a s)).integrable one_le_two
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      ((memLp_two_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).integrable
        one_le_two).congr (Filter.Eventually.of_forall fun ω ↦ Finset.sum_apply ω s f)
    rw [integral_add ha_int hs_int, h0 a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)), add_zero]

private lemma finset_sum_const_mul_double {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ι → ℝ) :
    ∑ n ∈ s, ∑ m ∈ s, c * f n m = c * ∑ n ∈ s, ∑ m ∈ s, f n m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]

private lemma finset_sum_const_mul_lag (K : ℕ) (c : ℝ) (H : ℕ → ℕ → ℝ)
    (hH : ∀ n m, H m n = H n m) (τ : ℝ) :
    ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
      c * (Real.exp (-(if 0 ≤ τ then eigenvalue (m + 1) else eigenvalue (n + 1)) * |0 - τ|) *
        H n m) =
      c * ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
        Real.exp (-eigenvalue (n + 1) * |τ|) * H n m := by
  rw [finset_sum_const_mul_double]
  by_cases hτ : 0 ≤ τ
  · simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ h), zero_sub, abs_neg]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hH m n]
  · have hlt : τ < 0 := lt_of_not_ge hτ
    simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt)), zero_sub, abs_neg]

private lemma covariance_finset_sum_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hg : MemLp g 2 μ) :
    cov[∑ i ∈ s, f i, g; μ] = ∑ i ∈ s, cov[f i, g; μ] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      covariance_add_left (hf a (Finset.mem_insert_self a s))
        (memLp_two_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hg,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma covariance_finset_sum_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ι : Type*} {f : Ω → ℝ} (s : Finset ι) {g : ι → Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ) :
    cov[f, ∑ i ∈ s, g i; μ] = ∑ i ∈ s, cov[f, g i; μ] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      covariance_add_right hf (hg a (Finset.mem_insert_self a s))
        (memLp_two_finset_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-! ### Center-of-Mass Modes, $L^2(\mu)$ Convergence, and Exact Covariances (`COM20`–`COM50`) -/

/-- Each COM mode belongs to $L^2(\mu)$. -/
lemma comMode_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (n : ℕ) (t : ℝ) :
    MemLp (comMode η χ N n t) 2 μ :=
  (hNoise.eta_whiteNoise.memLp_two _).add (hNoise.chi_whiteNoise.memLp_two _)

/-- Each COM mode has zero expectation $\mathbb{E}[\mathrm{comMode}_n(t)] = 0$. -/
theorem comMode_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    ∫ ω, comMode η χ N n t ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have h1 := (hNoise.eta_whiteNoise.memLp_two (comBranchKernel N n t)).integrable one_le_two
  have h2 := (hNoise.chi_whiteNoise.memLp_two (comDiffKernel N n t)).integrable one_le_two
  simp_rw [comMode_def]
  rw [integral_add h1 h2,
    hNoise.eta_whiteNoise.integral_eq_zero _ (comBranchKernel_memLp_two hn t),
    hNoise.chi_whiteNoise.integral_eq_zero _ (comDiffKernel_memLp_two hn t), add_zero]

/-- Exact single-pair covariance between COM modes $n$ and $m$ at times $t_1, t_2$. -/
theorem covariance_comMode_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (t₁ t₂ : ℝ) :
    cov[comMode η χ N n t₁, comMode η χ N m t₂; μ] =
      (1 / N) * (-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) *
        Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
        ((4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1) *
          (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hb₁ : MemLp (comBranchKernel N n t₁) 2 spaceTimeMeasure := comBranchKernel_memLp_two hn t₁
  have hb₂ : MemLp (comBranchKernel N m t₂) 2 spaceTimeMeasure := comBranchKernel_memLp_two hm t₂
  have hd₁ : MemLp (comDiffKernel N n t₁) 2 spaceTimeMeasure := comDiffKernel_memLp_two hn t₁
  have hd₂ : MemLp (comDiffKernel N m t₂) 2 spaceTimeMeasure := comDiffKernel_memLp_two hm t₂
  have hη₁ := hNoise.eta_whiteNoise.memLp_two (comBranchKernel N n t₁)
  have hη₂ := hNoise.eta_whiteNoise.memLp_two (comBranchKernel N m t₂)
  have hχ₁ := hNoise.chi_whiteNoise.memLp_two (comDiffKernel N n t₁)
  have hχ₂ := hNoise.chi_whiteNoise.memLp_two (comDiffKernel N m t₂)
  have hdef₁ : comMode η χ N n t₁ = η (comBranchKernel N n t₁) + χ (comDiffKernel N n t₁) := rfl
  have hdef₂ : comMode η χ N m t₂ = η (comBranchKernel N m t₂) + χ (comDiffKernel N m t₂) := rfl
  rw [hdef₁, hdef₂, covariance_add_left hη₁ hχ₁ (hη₂.add hχ₂),
    covariance_add_right hη₁ hη₂ hχ₂, covariance_add_right hχ₁ hη₂ hχ₂,
    hNoise.eta_whiteNoise.covariance_eq hb₁ hb₂,
    hNoise.cross_covariance_eq_zero hb₁ hd₂,
    covariance_comm, hNoise.cross_covariance_eq_zero hb₂ hd₁,
    hNoise.chi_whiteNoise.covariance_eq hd₁ hd₂,
    add_zero, zero_add]
  exact integral_comKernel_sum_spaceTime hN hn hm t₁ t₂

/-- $K$-mode COM partial sum belongs to $L^2(\mu)$. -/
lemma comPartialSum_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    MemLp (comPartialSum η χ N K t) 2 μ := by
  have heq : comPartialSum η χ N K t = ∑ n ∈ Finset.range K, comMode η χ N (n + 1) t := by
    ext ω; simp [comPartialSum_def]
  rw [heq]
  exact memLp_two_finset_sum _ fun n _ ↦ comMode_memLp_two hNoise N (n + 1) t

/-- $K$-mode COM partial sum has zero mean $\mathbb{E}[X_K(t)] = 0$. -/
theorem comPartialSum_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    ∫ ω, comPartialSum η χ N K t ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  simp_rw [comPartialSum_def]
  exact integral_finset_sum_zero (Finset.range K)
    (fun n _ ↦ comMode_memLp_two hNoise N (n + 1) t)
    (fun n _ ↦ comMode_integral_eq_zero hNoise N (Nat.succ_pos n) t)

/-- Exact finite-truncation COM two-time covariance (symmetrized to display
$\exp(-(4n^2 - 1)|\tau|)$ for all $\tau \in \mathbb{R}$, matching Eq. `COM50`). -/
theorem covariance_comPartialSum_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    (K : ℕ) (τ : ℝ) :
    cov[comPartialSum η χ N K 0, comPartialSum η χ N K τ; μ] =
      (1 / N) * ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
        (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-eigenvalue (n + 1) * |τ|) /
          ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
            (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have heq₀ : comPartialSum η χ N K 0 = ∑ n ∈ Finset.range K, comMode η χ N (n + 1) 0 := by
    ext ω; simp [comPartialSum_def]
  have heqτ : comPartialSum η χ N K τ = ∑ m ∈ Finset.range K, comMode η χ N (m + 1) τ := by
    ext ω; simp [comPartialSum_def]
  rw [heq₀, heqτ,
    covariance_finset_sum_left (Finset.range K)
      (fun n _ ↦ comMode_memLp_two hNoise N (n + 1) 0)
      (memLp_two_finset_sum (Finset.range K) fun m _ ↦ comMode_memLp_two hNoise N (m + 1) τ)]
  have hstep : ∀ n ∈ Finset.range K,
      cov[comMode η χ N (n + 1) 0, ∑ m ∈ Finset.range K, comMode η χ N (m + 1) τ; μ] =
        ∑ m ∈ Finset.range K, cov[comMode η χ N (n + 1) 0, comMode η χ N (m + 1) τ; μ] :=
    fun n _ ↦ covariance_finset_sum_right (Finset.range K)
      (comMode_memLp_two hNoise N (n + 1) 0)
      (fun m _ ↦ comMode_memLp_two hNoise N (m + 1) τ)
  rw [Finset.sum_congr rfl hstep]
  simp_rw [covariance_comMode_eq hNoise hN (Nat.succ_pos _) (Nat.succ_pos _) 0 τ]
  have hfactor : ∀ n m : ℕ,
      (1 / N) * (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-(if 0 ≤ τ then eigenvalue (m + 1) else eigenvalue (n + 1)) * |0 - τ|) /
        ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
          (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
          (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) =
      (1 / N) * (Real.exp (-(if 0 ≤ τ then eigenvalue (m + 1) else eigenvalue (n + 1)) * |0 - τ|) *
        (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) /
          ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
            (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1)))) :=
    fun _ _ ↦ by ring
  have hfactor_rhs : ∀ n m : ℕ,
      (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-eigenvalue (n + 1) * |τ|) /
        ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
          (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
          (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) =
      Real.exp (-eigenvalue (n + 1) * |τ|) *
        (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) /
          ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
            (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) :=
    fun _ _ ↦ by ring
  simp_rw [hfactor, hfactor_rhs]
  exact finset_sum_const_mul_lag K (1 / N) _ (fun _ _ ↦ by ring) τ

private noncomputable def comCovKernelVal (n m : ℕ) (τ : ℝ) : ℝ :=
  -16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
    Real.exp (-eigenvalue (n + 1) * |τ|) /
    ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
      (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
      (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))

private lemma abs_comCovKernelVal_diag_le (n : ℕ) (τ : ℝ) :
    |comCovKernelVal n n τ| ≤ 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hexp : Real.exp (-eigenvalue (n + 1) * |τ|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (eigenvalue_pos (Nat.succ_pos n)).le) (abs_nonneg _))
  have hval : comCovKernelVal n n τ =
      32 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-eigenvalue (n + 1) * |τ|) /
        ((16 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) * (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    dsimp [comCovKernelVal]
    have hden : (4 * (((n + 1 : ℕ) : ℝ) + (n + 1 : ℕ)) ^ 2 - 1) *
        (4 * (((n + 1 : ℕ) : ℝ) - (n + 1 : ℕ)) ^ 2 - 1) *
        (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) =
        -((16 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) * (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1)) := by ring
    rw [hden, div_neg]
    ring
  rw [hval]
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hpos_num : 0 < 32 * a ^ 2 * Real.exp (-eigenvalue (n + 1) * |τ|) := by positivity
  have hpos_den : 0 < (16 * a ^ 2 - 1) * (4 * a ^ 2 - 1) :=
    mul_pos (by nlinarith) (by nlinarith)
  rw [abs_of_pos (div_pos hpos_num hpos_den)]
  have h1 : 32 * a ^ 2 * Real.exp (-eigenvalue (n + 1) * |τ|) ≤ 32 * a ^ 2 := by nlinarith
  have h2 : 45 * a ^ 4 ≤ (16 * a ^ 2 - 1) * (4 * a ^ 2 - 1) := by
    nlinarith [sq_nonneg (a ^ 2 - 1)]
  rw [div_le_div_iff₀ hpos_den (by positivity)]
  nlinarith

private lemma abs_comCovKernelVal_offdiag_le {n m : ℕ} (hnm : n ≠ m) (τ : ℝ) :
    |comCovKernelVal n m τ| ≤
      (16 / 9 : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) * (1 / (((n : ℝ) - (m : ℝ)) ^ 2)) := by
  let a : ℝ := ((n + 1 : ℕ) : ℝ)
  let b : ℝ := ((m + 1 : ℕ) : ℝ)
  let d : ℝ := (n : ℝ) - (m : ℝ)
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (Nat.succ_pos m)
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
  have hd1 : 1 ≤ d ^ 2 := by
    have hz : ((n : ℤ) - (m : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    have hz1 : (1 : ℤ) ≤ ((n : ℤ) - (m : ℤ)) ^ 2 := by
      have habs : (1 : ℤ) ≤ |((n : ℤ) - (m : ℤ))| := Int.one_le_abs hz
      nlinarith [sq_abs ((n : ℤ) - (m : ℤ))]
    have hcast : (1 : ℝ) ≤ (((n : ℤ) - (m : ℤ)) ^ 2 : ℤ) := by exact_mod_cast hz1
    push_cast at hcast
    simpa [d] using hcast
  have hexp : Real.exp (-eigenvalue (n + 1) * |τ|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (eigenvalue_pos (Nat.succ_pos n)).le) (abs_nonneg _))
  have hnum : 16 * (a ^ 2 + b ^ 2) * Real.exp (-eigenvalue (n + 1) * |τ|) ≤
      16 * (a ^ 2 + b ^ 2) := by
    nlinarith [Real.exp_pos (-eigenvalue (n + 1) * |τ|)]
  have hden1 : 3 * a ^ 2 ≤ 4 * (a + b) ^ 2 - 1 := by nlinarith
  have hden2 : 3 * d ^ 2 ≤ 4 * (a - b) ^ 2 - 1 := by
    have hab : a - b = d := by dsimp [a, b, d]; push_cast; ring
    rw [hab]; nlinarith
  have hden3 : a ^ 2 + b ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 - 1 := by nlinarith
  have h3a_pos : 0 < 3 * a ^ 2 := by positivity
  have h3d_pos : 0 < 3 * d ^ 2 := by nlinarith
  have hab_sq_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have hden1_pos : 0 < 4 * (a + b) ^ 2 - 1 := lt_of_lt_of_le h3a_pos hden1
  have hden2_pos : 0 < 4 * (a - b) ^ 2 - 1 := lt_of_lt_of_le h3d_pos hden2
  have hden3_pos : 0 < 2 * a ^ 2 + 2 * b ^ 2 - 1 := lt_of_lt_of_le hab_sq_pos hden3
  have hden_pos : 0 < (4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1) *
      (2 * a ^ 2 + 2 * b ^ 2 - 1) :=
    mul_pos (mul_pos hden1_pos hden2_pos) hden3_pos
  have hnum_pos : 0 < 16 * (a ^ 2 + b ^ 2) * Real.exp (-eigenvalue (n + 1) * |τ|) := by
    positivity
  have hrew : comCovKernelVal n m τ =
      -(16 * (a ^ 2 + b ^ 2) * Real.exp (-eigenvalue (n + 1) * |τ|) /
        ((4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1) * (2 * a ^ 2 + 2 * b ^ 2 - 1))) := by
    dsimp [comCovKernelVal, a, b]
    ring
  rw [hrew, abs_neg, abs_of_pos (div_pos hnum_pos hden_pos)]
  have hbound1 : 16 * (a ^ 2 + b ^ 2) * Real.exp (-eigenvalue (n + 1) * |τ|) /
      ((4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1) * (2 * a ^ 2 + 2 * b ^ 2 - 1)) ≤
      (16 * (a ^ 2 + b ^ 2)) / ((3 * a ^ 2) * (3 * d ^ 2) * (a ^ 2 + b ^ 2)) := by
    refine div_le_div₀ (by positivity) hnum (mul_pos (mul_pos h3a_pos h3d_pos) hab_sq_pos) ?_
    exact mul_le_mul (mul_le_mul hden1 hden2 h3d_pos.le hden1_pos.le) hden3
      hab_sq_pos.le (mul_pos hden1_pos hden2_pos).le
  refine hbound1.trans_eq ?_
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := hab_sq_pos.ne'
  dsimp [a, d] at hab_ne ⊢
  have ha_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hab_ne, ha_ne, hd_ne]
  ring

private lemma row_majorant_bound (n : ℕ) (τ : ℝ) :
    (Summable fun m ↦ |comCovKernelVal n m τ|) ∧
      ∑' m : ℕ, |comCovKernelVal n m τ| ≤
        (1 + (32 / 9 : ℝ) * ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) *
          (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  let h : ℕ → ℝ := fun k ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)
  let maj : ℕ → ℝ := fun m ↦
    (if m = n then h n else 0) +
    (if n < m then (16 / 9 : ℝ) * h n * h (m - n - 1) else 0) +
    (if m < n then (16 / 9 : ℝ) * h n * h (n - m - 1) else 0)
  have hs1 : Summable (fun m : ℕ ↦ if m = n then h n else 0) :=
    (hasSum_ite_eq n (h n)).summable
  have hs2 : Summable (fun m : ℕ ↦ if n < m then (16 / 9 : ℝ) * h n * h (m - n - 1) else 0) := by
    have hshift : Summable (fun k : ℕ ↦ (16 / 9 : ℝ) * h n * h k) := hsum_inv.mul_left _
    refine (summable_nat_add_iff (n + 1)).mp ?_
    have heq : (fun k : ℕ ↦ if n < k + (n + 1) then (16 / 9 : ℝ) * h n *
        h (k + (n + 1) - n - 1) else 0) = fun k : ℕ ↦ (16 / 9 : ℝ) * h n * h k := by
      ext k
      have hlt : n < k + (n + 1) := by omega
      have hsub : k + (n + 1) - n - 1 = k := by omega
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hlt h'), hsub]
    rw [heq]
    exact hshift
  have hs3 : Summable (fun m : ℕ ↦ if m < n then (16 / 9 : ℝ) * h n * h (n - m - 1) else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt_of_ge hm)
  have hmaj_sum : Summable maj := (hs1.add hs2).add hs3
  have hle : ∀ m : ℕ, |comCovKernelVal n m τ| ≤ maj m := by
    intro m
    rcases lt_trichotomy n m with hlt | heq | hgt
    · have h1 := abs_comCovKernelVal_offdiag_le hlt.ne τ
      have hsub : ((m - n - 1 + 1 : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := by
        have h1' : m - n - 1 + 1 = m - n := by omega
        rw [h1', Nat.cast_sub hlt.le]
      have hmaj_eq : maj m = (16 / 9 : ℝ) * h n * h (m - n - 1) := by
        simp [maj, hlt.ne', hlt, not_lt_of_gt hlt]
      rw [hmaj_eq]
      dsimp [h]
      rw [hsub]
      have hsq : ((m : ℝ) - (n : ℝ)) ^ 2 = ((n : ℝ) - (m : ℝ)) ^ 2 := by ring
      rw [hsq]
      exact h1
    · subst heq
      have hmaj_eq : maj n = h n := by simp [maj]
      rw [hmaj_eq]
      exact abs_comCovKernelVal_diag_le n τ
    · have h1 := abs_comCovKernelVal_offdiag_le hgt.ne' τ
      have hsub : ((n - m - 1 + 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
        have h1' : n - m - 1 + 1 = n - m := by omega
        rw [h1', Nat.cast_sub hgt.le]
      have hmaj_eq : maj m = (16 / 9 : ℝ) * h n * h (n - m - 1) := by
        simp [maj, hgt.ne, hgt, not_lt_of_gt hgt]
      rw [hmaj_eq]
      dsimp [h]
      rw [hsub]
      exact h1
  have habs_sum : Summable fun m ↦ |comCovKernelVal n m τ| :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
  refine ⟨habs_sum, ?_⟩
  refine (habs_sum.tsum_le_tsum hle hmaj_sum).trans ?_
  dsimp [maj]
  rw [Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2, tsum_ite_eq]
  have hts2 : ∑' m : ℕ, (if n < m then (16 / 9 : ℝ) * h n * h (m - n - 1) else 0) =
      (16 / 9 : ℝ) * h n * ∑' k : ℕ, h k := by
    rw [← Summable.sum_add_tsum_nat_add (n + 1) hs2]
    have hzero : ∑ m ∈ Finset.range (n + 1),
        (if n < m then (16 / 9 : ℝ) * h n * h (m - n - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦
        ite_eq_right_iff.mpr fun h' ↦
          absurd h' (not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    have heq : (fun k : ℕ ↦ if n < k + (n + 1) then (16 / 9 : ℝ) * h n *
        h (k + (n + 1) - n - 1) else 0) = fun k : ℕ ↦ (16 / 9 : ℝ) * h n * h k := by
      ext k
      have hlt : n < k + (n + 1) := by omega
      have hsub : k + (n + 1) - n - 1 = k := by omega
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hlt h'), hsub]
    rw [hzero, zero_add, heq, tsum_mul_left]
  have hts3 : ∑' m : ℕ, (if m < n then (16 / 9 : ℝ) * h n * h (n - m - 1) else 0) ≤
      (16 / 9 : ℝ) * h n * ∑' k : ℕ, h k := by
    rw [tsum_eq_sum (s := Finset.range n) fun m hm ↦
      ite_eq_right_iff.mpr fun h' ↦ absurd h' (by simp only [Finset.mem_range] at hm; exact hm)]
    have hcongr : ∑ m ∈ Finset.range n,
        (if m < n then (16 / 9 : ℝ) * h n * h (n - m - 1) else 0) =
        (16 / 9 : ℝ) * h n * ∑ m ∈ Finset.range n, h (n - m - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      exact ite_eq_left_iff.mpr fun h' ↦ absurd (Finset.mem_range.mp hm) h'
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp [h]; positivity)
    have hinj : Set.InjOn (fun m ↦ n - m - 1) (Finset.range n) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
      dsimp only at heq
      omega
    calc ∑ m ∈ Finset.range n, h (n - m - 1)
        = ∑ k ∈ (Finset.range n).image (fun m ↦ n - m - 1), h k :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑' k : ℕ, h k := hsum_inv.sum_le_tsum _ fun _ _ ↦ by dsimp [h]; positivity
  linarith

/-- Absolute summability of the COM two-time covariance double series on `ℕ × ℕ` for all
$\tau \in \mathbb{R}$. -/
theorem summable_comCovSummand (τ : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      -16 * (((p.1 + 1 : ℕ) : ℝ) ^ 2 + ((p.2 + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-eigenvalue (p.1 + 1) * |τ|) /
        ((4 * (((p.1 + 1 : ℕ) : ℝ) + (p.2 + 1 : ℕ)) ^ 2 - 1) *
          (4 * (((p.1 + 1 : ℕ) : ℝ) - (p.2 + 1 : ℕ)) ^ 2 - 1) *
          (2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + 2 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
  change Summable (fun p : ℕ × ℕ ↦ comCovKernelVal p.1 p.2 τ)
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have habs : Summable (fun p : ℕ × ℕ ↦ |comCovKernelVal p.1 p.2 τ|) :=
    (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mpr
      ⟨fun n ↦ (row_majorant_bound n τ).1,
        (hsum_inv.mul_left _).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
          fun n ↦ (row_majorant_bound n τ).2⟩
  exact habs.of_abs

private lemma tendsto_square_sum_of_summable {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K, f (n, m))
      atTop (nhds (∑' n : ℕ, ∑' m : ℕ, f (n, m))) := by
  rw [← hf.tsum_prod]
  have hboxes : Tendsto (fun K : ℕ ↦ Finset.range K ×ˢ Finset.range K) atTop atTop := by
    rw [tendsto_atTop]
    intro s
    rw [eventually_atTop]
    let g : ℕ → ℕ := fun x ↦ x
    let K₀ : ℕ := (s.image Prod.fst ∪ s.image Prod.snd).sup g + 1
    refine ⟨K₀, fun K hK p hp ↦ ?_⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hp1 : p.1 ≤ (s.image Prod.fst ∪ s.image Prod.snd).sup g :=
      Finset.le_sup (f := g) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    have hp2 : p.2 ≤ (s.image Prod.fst ∪ s.image Prod.snd).sup g :=
      Finset.le_sup (f := g) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    exact ⟨by omega, by omega⟩
  have hcomp := hf.hasSum.comp hboxes
  refine hcomp.congr fun K ↦ ?_
  simp [Finset.sum_product]

private noncomputable def comPartialSumLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) : Lp ℝ 2 μ :=
  ∑ n ∈ Finset.range K,
    (comMode_memLp_two hNoise N (n + 1) t).toLp (comMode η χ N (n + 1) t)

private lemma comPartialSumLp_coeFn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    (comPartialSumLp hNoise N K t : Ω → ℝ) =ᵐ[μ] comPartialSum η χ N K t := by
  induction K with
  | zero =>
    have h0 : comPartialSumLp hNoise N 0 t = 0 := by simp [comPartialSumLp]
    rw [h0]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
    rw [hω]
    simp [comPartialSum_def]
  | succ K ih =>
    have hsucc : comPartialSumLp hNoise N (K + 1) t =
        comPartialSumLp hNoise N K t +
          (comMode_memLp_two hNoise N (K + 1) t).toLp (comMode η χ N (K + 1) t) := by
      simp [comPartialSumLp, Finset.sum_range_succ]
    rw [hsucc]
    filter_upwards [Lp.coeFn_add (comPartialSumLp hNoise N K t)
        ((comMode_memLp_two hNoise N (K + 1) t).toLp (comMode η χ N (K + 1) t)),
      ih, (comMode_memLp_two hNoise N (K + 1) t).coeFn_toLp] with ω hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]
    simp [comPartialSum_def, Finset.sum_range_succ]

private lemma exists_tendsto_comPartialSumLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ∃ L : Lp ℝ 2 μ, Tendsto (fun K ↦ comPartialSumLp hNoise N K t) atTop (nhds L) := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  let C : ℝ := (1 / N) * (1 + (32 / 9 : ℝ) * ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) ^ 2))
  have hC_nonneg : 0 ≤ C := by
    have hts : 0 ≤ ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) ^ 2) := tsum_nonneg fun _ ↦ by positivity
    dsimp [C]; positivity
  let bound : ℕ → ℝ := fun n ↦ C * (1 / (((n + 1 : ℕ) : ℝ) ^ 2))
  have hbound_sum : Summable bound := hsum_inv.mul_left C
  have hnorm_sq : ∀ K₁ K₂ : ℕ, K₁ ≤ K₂ →
      ‖comPartialSumLp hNoise N K₂ t - comPartialSumLp hNoise N K₁ t‖ ^ 2 ≤
        ∑ n ∈ Finset.Ico K₁ K₂, bound n := by
    intro K₁ K₂ hle
    have hae : ((comPartialSumLp hNoise N K₂ t - comPartialSumLp hNoise N K₁ t : Lp ℝ 2 μ) :
        Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ n ∈ Finset.Ico K₁ K₂, comMode η χ N (n + 1) t ω := by
      filter_upwards [Lp.coeFn_sub (comPartialSumLp hNoise N K₂ t) (comPartialSumLp hNoise N K₁ t),
        comPartialSumLp_coeFn hNoise N K₂ t, comPartialSumLp_coeFn hNoise N K₁ t] with ω hsub h2 h1
      rw [hsub, Pi.sub_apply, h2, h1]
      simp [comPartialSum_def, Finset.sum_Ico_eq_sub _ hle]
    have hsq_eq : ‖comPartialSumLp hNoise N K₂ t - comPartialSumLp hNoise N K₁ t‖ ^ 2 =
        ∫ ω, (∑ n ∈ Finset.Ico K₁ K₂, comMode η χ N (n + 1) t ω) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [RCLike.inner_apply, conj_trivial, hω, sq]
    rw [hsq_eq]
    have hlp_ico : MemLp (∑ n ∈ Finset.Ico K₁ K₂, comMode η χ N (n + 1) t) 2 μ :=
      memLp_two_finset_sum _ fun n _ ↦ comMode_memLp_two hNoise N (n + 1) t
    have hmean_ico : ∫ ω, (∑ n ∈ Finset.Ico K₁ K₂, comMode η χ N (n + 1) t ω) ∂μ = 0 :=
      integral_finset_sum_zero (Finset.Ico K₁ K₂)
        (fun n _ ↦ comMode_memLp_two hNoise N (n + 1) t)
        (fun n _ ↦ comMode_integral_eq_zero hNoise N (Nat.succ_pos n) t)
    have hcov_self : ∫ ω, (∑ n ∈ Finset.Ico K₁ K₂, comMode η χ N (n + 1) t ω) ^ 2 ∂μ =
        cov[∑ n ∈ Finset.Ico K₁ K₂, comMode η χ N (n + 1) t,
          ∑ m ∈ Finset.Ico K₁ K₂, comMode η χ N (m + 1) t; μ] := by
      rw [covariance_eq_sub hlp_ico hlp_ico]
      simp only [Finset.sum_apply, Pi.mul_apply, sq]
      rw [hmean_ico, zero_mul, sub_zero]
    rw [hcov_self, covariance_finset_sum_left (Finset.Ico K₁ K₂)
      (fun n _ ↦ comMode_memLp_two hNoise N (n + 1) t) hlp_ico]
    have hinner : ∀ n ∈ Finset.Ico K₁ K₂,
        cov[comMode η χ N (n + 1) t, ∑ m ∈ Finset.Ico K₁ K₂, comMode η χ N (m + 1) t; μ] =
          ∑ m ∈ Finset.Ico K₁ K₂, (1 / N) * comCovKernelVal n m 0 := by
      intro n _
      rw [covariance_finset_sum_right (Finset.Ico K₁ K₂)
        (comMode_memLp_two hNoise N (n + 1) t)
        (fun m _ ↦ comMode_memLp_two hNoise N (m + 1) t)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [covariance_comMode_eq hNoise hN (Nat.succ_pos n) (Nat.succ_pos m) t t]
      simp [comCovKernelVal]
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    calc ∑ m ∈ Finset.Ico K₁ K₂, (1 / N) * comCovKernelVal n m 0
        ≤ ∑ m ∈ Finset.Ico K₁ K₂, (1 / N) * |comCovKernelVal n m 0| :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = (1 / N) * ∑ m ∈ Finset.Ico K₁ K₂, |comCovKernelVal n m 0| := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / N) * ∑' m : ℕ, |comCovKernelVal n m 0| :=
          mul_le_mul_of_nonneg_left
            ((row_majorant_bound n 0).1.sum_le_tsum _ fun _ _ ↦ abs_nonneg _) (by positivity)
      _ ≤ bound n := by
          dsimp [bound, C]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (row_majorant_bound n 0).2 (by positivity)
  have hcauchy : CauchySeq (fun K ↦ comPartialSumLp hNoise N K t) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have ht : Tendsto (fun K ↦ ∑ n ∈ Finset.range K, bound n) atTop (nhds (∑' n, bound n)) :=
      hbound_sum.hasSum.tendsto_sum_nat
    have hcauchy_bound := Metric.cauchySeq_iff'.mp ht.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    rcases hcauchy_bound with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun K hK ↦ ?_⟩
    have hdist_sq :
        dist (comPartialSumLp hNoise N K t) (comPartialSumLp hNoise N N₀ t) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      refine (hnorm_sq N₀ K hK).trans_lt ?_
      have hsub : ∑ n ∈ Finset.Ico N₀ K, bound n =
          (∑ n ∈ Finset.range K, bound n) - ∑ n ∈ Finset.range N₀, bound n :=
        Finset.sum_Ico_eq_sub _ hK
      rw [hsub]
      have hlt := hN₀ K hK
      rw [Real.dist_eq] at hlt
      exact (le_abs_self _).trans_lt hlt
    nlinarith [dist_nonneg (x := comPartialSumLp hNoise N K t) (y := comPartialSumLp hNoise N N₀ t)]
  exact cauchySeq_tendsto_of_complete hcauchy

private noncomputable def comProcessLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N t : ℝ) : Lp ℝ 2 μ := by
  classical
  exact if h : IsIndependentSpaceTimeWhiteNoisePair μ η χ ∧ 0 < N then
    Classical.choose (exists_tendsto_comPartialSumLp h.1 h.2 t)
  else 0

private lemma tendsto_comPartialSumLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    Tendsto (fun K ↦ comPartialSumLp hNoise N K t) atTop
      (nhds (comProcessLp (μ := μ) η χ N t)) := by
  classical
  have hcond : IsIndependentSpaceTimeWhiteNoisePair μ η χ ∧ 0 < N := ⟨hNoise, hN⟩
  simp only [comProcessLp, hcond]
  exact Classical.choose_spec (exists_tendsto_comPartialSumLp hNoise hN t)

/-- Linearized center-of-mass stochastic process $X(t) = \sum_{n=1}^\infty \mathrm{comMode}_n(t)$
defined as the $L^2(\mu)$ limit of the mode partial sums (Eqs. `COM10`, `COM30`). -/
noncomputable def comProcess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N t : ℝ) : Ω → ℝ :=
  (comProcessLp (μ := μ) η χ N t : Ω → ℝ)

/-- $X(t)$ belongs to $L^2(\mu)$. -/
lemma comProcess_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) (N t : ℝ) :
    MemLp (comProcess (μ := μ) η χ N t) 2 μ :=
  Lp.memLp (comProcessLp (μ := μ) η χ N t)

/-- Mean-square convergence $\lim_{K \to \infty} \mathbb{E}[(X_K(t) - X(t))^2] = 0$. -/
theorem tendsto_comPartialSum_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    Tendsto (fun K : ℕ ↦
        ∫ ω, (comPartialSum η χ N K t ω - comProcess (μ := μ) η χ N t ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
  have hsub : Tendsto (fun K ↦ comPartialSumLp hNoise N K t - comProcessLp (μ := μ) η χ N t)
      atTop (nhds 0) := by
    simpa using (tendsto_comPartialSumLp hNoise hN t).sub_const (comProcessLp (μ := μ) η χ N t)
  have hnorm0 : Tendsto
      (fun K ↦ ‖comPartialSumLp hNoise N K t - comProcessLp (μ := μ) η χ N t‖ ^ 2)
      atTop (nhds 0) := by
    have hcont : Continuous (fun x : Lp ℝ 2 μ ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
    have h0 := (hcont.tendsto 0).comp hsub
    simpa only [Function.comp_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using h0
  refine hnorm0.congr fun K ↦ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (comPartialSumLp hNoise N K t) (comProcessLp (μ := μ) η χ N t),
    comPartialSumLp_coeFn hNoise N K t] with ω hsub_ω hK_ω
  rw [RCLike.inner_apply, conj_trivial, hsub_ω, Pi.sub_apply, hK_ω, comProcess, sq]

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, g ω ∂μ
  have h1 : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * g ω) μ :=
    hg.integrable_sq.sub ((hg.integrable one_le_two).const_mul _)
  have h2 : Integrable (fun _ : Ω ↦ m ^ 2) μ := integrable_const _
  have hnonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * m * g ω) + m ^ 2 :=
    funext fun ω ↦ by ring
  rw [hexp, integral_add h1 h2,
    integral_sub hg.integrable_sq ((hg.integrable one_le_two).const_mul _),
    integral_const_mul, integral_const] at hnonneg
  simp only [probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, g ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hnonneg
  dsimp [m] at hnonneg
  linarith

/-- Zero mean $\mathbb{E}[X(t)] = 0$ of the center-of-mass process. -/
theorem comProcess_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ∫ ω, comProcess (μ := μ) η χ N t ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hL2 := tendsto_comPartialSum_L2 hNoise hN t
  have hsq_bound : ∀ K : ℕ,
      (∫ ω, comProcess (μ := μ) η χ N t ω ∂μ) ^ 2 ≤
        ∫ ω, (comPartialSum η χ N K t ω - comProcess (μ := μ) η χ N t ω) ^ 2 ∂μ := by
    intro K
    have hdiff_lp :
        MemLp (fun ω ↦ comPartialSum η χ N K t ω - comProcess (μ := μ) η χ N t ω) 2 μ :=
      (comPartialSum_memLp_two hNoise N K t).sub (comProcess_memLp_two η χ N t)
    have hmean_diff : ∫ ω, (comPartialSum η χ N K t ω - comProcess (μ := μ) η χ N t ω) ∂μ =
        -(∫ ω, comProcess (μ := μ) η χ N t ω ∂μ) := by
      rw [integral_sub ((comPartialSum_memLp_two hNoise N K t).integrable one_le_two)
        ((comProcess_memLp_two η χ N t).integrable one_le_two),
        comPartialSum_integral_eq_zero hNoise N K t, zero_sub]
    have hcs := sq_integral_le_integral_sq hdiff_lp
    rw [hmean_diff, neg_sq] at hcs
    exact hcs
  have hzero : (∫ ω, comProcess (μ := μ) η χ N t ω ∂μ) ^ 2 = 0 :=
    le_antisymm (ge_of_tendsto' hL2 hsq_bound) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hzero

/-- Exact two-time covariance double series of the center-of-mass process $X(t)$
(Eqs. `COM20`, `COM40`, `COM50`):
$$\mathrm{cov}(X(0), X(\tau)) = \frac{1}{N} \sum_{n, m \ge 1}
\frac{-16 (n^2 + m^2) e^{-(4n^2 - 1)|\tau|}}{(4(n+m)^2 - 1)(4(n-m)^2 - 1)(2n^2 + 2m^2 - 1)}.$$ -/
theorem covariance_comProcess_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N) (τ : ℝ) :
    cov[comProcess (μ := μ) η χ N 0, comProcess (μ := μ) η χ N τ; μ] =
      (1 / N) * ∑' n : ℕ, ∑' m : ℕ,
        (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-eigenvalue (n + 1) * |τ|) /
          ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
            (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hinner_tendsto : Tendsto
      (fun K : ℕ ↦ inner ℝ (comPartialSumLp hNoise N K 0) (comPartialSumLp hNoise N K τ))
      atTop (nhds (inner ℝ (comProcessLp (μ := μ) η χ N 0) (comProcessLp (μ := μ) η χ N τ))) :=
    (tendsto_comPartialSumLp hNoise hN 0).inner (tendsto_comPartialSumLp hNoise hN τ)
  have hcov_tendsto : Tendsto
      (fun K : ℕ ↦ cov[comPartialSum η χ N K 0, comPartialSum η χ N K τ; μ])
      atTop (nhds (cov[comProcess (μ := μ) η χ N 0, comProcess (μ := μ) η χ N τ; μ])) := by
    have hlim_eq : inner ℝ (comProcessLp (μ := μ) η χ N 0) (comProcessLp (μ := μ) η χ N τ) =
        cov[comProcess (μ := μ) η χ N 0, comProcess (μ := μ) η χ N τ; μ] := by
      rw [L2.inner_def, covariance_eq_sub (comProcess_memLp_two η χ N 0)
        (comProcess_memLp_two η χ N τ), comProcess_integral_eq_zero hNoise hN 0,
        zero_mul, sub_zero]
      simp [comProcess, mul_comm]
    rw [← hlim_eq]
    refine hinner_tendsto.congr fun K ↦ ?_
    rw [L2.inner_def, covariance_eq_sub (comPartialSum_memLp_two hNoise N K 0)
      (comPartialSum_memLp_two hNoise N K τ), comPartialSum_integral_eq_zero hNoise N K 0,
      zero_mul, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [comPartialSumLp_coeFn hNoise N K 0, comPartialSumLp_coeFn hNoise N K τ]
      with ω h0 hτ
    simp [h0, hτ, mul_comm]
  have hseries_tendsto : Tendsto
      (fun K : ℕ ↦ (1 / N) * ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
        (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-eigenvalue (n + 1) * |τ|) /
          ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
            (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))))
      atTop (nhds ((1 / N) * ∑' n : ℕ, ∑' m : ℕ,
        (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-eigenvalue (n + 1) * |τ|) /
          ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
            (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))))) :=
    (tendsto_square_sum_of_summable (summable_comCovSummand τ)).const_mul (1 / N)
  have hcov_eq : (fun K : ℕ ↦ cov[comPartialSum η χ N K 0, comPartialSum η χ N K τ; μ]) =
      fun K : ℕ ↦ (1 / N) * ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
        (-16 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-eigenvalue (n + 1) * |τ|) /
          ((4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) *
            (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) *
            (2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) :=
    funext fun K ↦ covariance_comPartialSum_eq hNoise hN K τ
  rw [hcov_eq] at hcov_tendsto
  exact tendsto_nhds_unique hcov_tendsto hseries_tendsto

/-! ### Swarm Radius Mode Truncations and Two-Time Covariances (Eqs. `L30`–`L80`) -/

/-- Each branching swarm radius mode belongs to $L^2(\mu)$. -/
lemma radiusBranchMode_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (n : ℕ) (t : ℝ) :
    MemLp (radiusBranchMode η N n t) 2 μ :=
  hNoise.eta_whiteNoise.memLp_two _

/-- Each diffusion swarm radius mode belongs to $L^2(\mu)$. -/
lemma radiusDiffMode_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (n : ℕ) (t : ℝ) :
    MemLp (radiusDiffMode χ N n t) 2 μ :=
  hNoise.chi_whiteNoise.memLp_two _

/-- $K$-mode branching radius partial sum belongs to $L^2(\mu)$. -/
lemma radiusBranchPartialSum_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    MemLp (radiusBranchPartialSum η N K t) 2 μ := by
  have heq : radiusBranchPartialSum η N K t =
      ∑ n ∈ Finset.range K, radiusBranchMode η N (n + 1) t := by
    ext ω; simp [radiusBranchPartialSum_def]
  rw [heq]
  exact memLp_two_finset_sum _ fun n _ ↦ radiusBranchMode_memLp_two hNoise N (n + 1) t

/-- $K$-mode diffusion radius partial sum belongs to $L^2(\mu)$. -/
lemma radiusDiffPartialSum_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    MemLp (radiusDiffPartialSum χ N K t) 2 μ := by
  have heq : radiusDiffPartialSum χ N K t =
      ∑ n ∈ Finset.range K, radiusDiffMode χ N (n + 1) t := by
    ext ω; simp [radiusDiffPartialSum_def]
  rw [heq]
  exact memLp_two_finset_sum _ fun n _ ↦ radiusDiffMode_memLp_two hNoise N (n + 1) t

/-- Zero mean $\mathbb{E}[\delta\ell_K(t)] = 0$ (line 334). -/
theorem radiusPartialSum_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    ∫ ω, radiusPartialSum η χ N K t ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hb : ∫ ω, radiusBranchPartialSum η N K t ω ∂μ = 0 := by
    simp_rw [radiusBranchPartialSum_def]
    exact integral_finset_sum_zero (Finset.range K)
      (fun n _ ↦ radiusBranchMode_memLp_two hNoise N (n + 1) t)
      (fun n _ ↦ hNoise.eta_whiteNoise.integral_eq_zero _
        (radiusBranchKernel_memLp_two (Nat.succ_pos n) t))
  have hd : ∫ ω, radiusDiffPartialSum χ N K t ω ∂μ = 0 := by
    simp_rw [radiusDiffPartialSum_def]
    exact integral_finset_sum_zero (Finset.range K)
      (fun n _ ↦ radiusDiffMode_memLp_two hNoise N (n + 1) t)
      (fun n _ ↦ hNoise.chi_whiteNoise.integral_eq_zero _
        (radiusDiffKernel_memLp_two (Nat.succ_pos n) t))
  simp_rw [radiusPartialSum_def]
  rw [integral_add ((radiusBranchPartialSum_memLp_two hNoise N K t).integrable one_le_two)
    ((radiusDiffPartialSum_memLp_two hNoise N K t).integrable one_le_two), hb, hd, add_zero]

/-- Exact finite-truncation branching radius two-time covariance (Eqs. `L60`, `L80`). -/
theorem covariance_radiusBranchPartialSum_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    (K : ℕ) (τ : ℝ) :
    cov[radiusBranchPartialSum η N K 0, radiusBranchPartialSum η N K τ; μ] =
      (8 / (Real.pi ^ 2 * N)) * ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
        (Real.exp (-eigenvalue (n + 1) * |τ|) /
          (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (-(1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1)) -
          1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) +
          2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
          2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) + 2) := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have heq₀ : radiusBranchPartialSum η N K 0 =
      ∑ n ∈ Finset.range K, radiusBranchMode η N (n + 1) 0 := by
    ext ω; simp [radiusBranchPartialSum_def]
  have heqτ : radiusBranchPartialSum η N K τ =
      ∑ m ∈ Finset.range K, radiusBranchMode η N (m + 1) τ := by
    ext ω; simp [radiusBranchPartialSum_def]
  rw [heq₀, heqτ,
    covariance_finset_sum_left (Finset.range K)
      (fun n _ ↦ radiusBranchMode_memLp_two hNoise N (n + 1) 0)
      (memLp_two_finset_sum (Finset.range K)
        fun m _ ↦ radiusBranchMode_memLp_two hNoise N (m + 1) τ)]
  have hstep : ∀ n ∈ Finset.range K,
      cov[radiusBranchMode η N (n + 1) 0,
        ∑ m ∈ Finset.range K, radiusBranchMode η N (m + 1) τ; μ] =
      ∑ m ∈ Finset.range K,
        cov[radiusBranchMode η N (n + 1) 0, radiusBranchMode η N (m + 1) τ; μ] :=
    fun n _ ↦ covariance_finset_sum_right (Finset.range K)
      (radiusBranchMode_memLp_two hNoise N (n + 1) 0)
      (fun m _ ↦ radiusBranchMode_memLp_two hNoise N (m + 1) τ)
  rw [Finset.sum_congr rfl hstep]
  have hpair : ∀ n m : ℕ,
      cov[radiusBranchMode η N (n + 1) 0, radiusBranchMode η N (m + 1) τ; μ] =
        ∫ z, radiusBranchKernel N (n + 1) 0 z *
          radiusBranchKernel N (m + 1) τ z ∂spaceTimeMeasure :=
    fun n m ↦ hNoise.eta_whiteNoise.covariance_eq
      (radiusBranchKernel_memLp_two (Nat.succ_pos n) 0)
      (radiusBranchKernel_memLp_two (Nat.succ_pos m) τ)
  simp_rw [hpair,
    integral_radiusBranchKernel_mul_spaceTime hN (Nat.succ_pos _) (Nat.succ_pos _) 0 τ]
  have hfactor : ∀ n m : ℕ,
      (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-(if 0 ≤ τ then eigenvalue (m + 1) else eigenvalue (n + 1)) * |0 - τ|) /
          (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (-(1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1)) -
          1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) +
          2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
          2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) + 2) =
      (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-(if 0 ≤ τ then eigenvalue (m + 1) else eigenvalue (n + 1)) * |0 - τ|) *
          ((1 / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
            (-(1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1)) -
              1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) +
              2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
              2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) + 2))) :=
    fun _ _ ↦ by ring
  have hfactor_rhs : ∀ n m : ℕ,
      (Real.exp (-eigenvalue (n + 1) * |τ|) /
        (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (-(1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1)) -
          1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) +
          2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
          2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) + 2) =
      Real.exp (-eigenvalue (n + 1) * |τ|) *
        ((1 / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
          (-(1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1)) -
            1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) +
            2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
            2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) + 2)) :=
    fun _ _ ↦ by ring
  simp_rw [hfactor, hfactor_rhs]
  exact finset_sum_const_mul_lag K (8 / (Real.pi ^ 2 * N)) _ (fun _ _ ↦ by ring) τ

/-- Exact finite-truncation Brownian-diffusion radius two-time covariance (Eqs. `L60`, `L70`). -/
theorem covariance_radiusDiffPartialSum_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    (K : ℕ) (τ : ℝ) :
    cov[radiusDiffPartialSum χ N K 0, radiusDiffPartialSum χ N K τ; μ] =
      (8 / (Real.pi ^ 2 * N)) * ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
        (Real.exp (-eigenvalue (n + 1) * |τ|) /
          (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (8 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) -
            1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1))) := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have heq₀ : radiusDiffPartialSum χ N K 0 =
      ∑ n ∈ Finset.range K, radiusDiffMode χ N (n + 1) 0 := by
    ext ω; simp [radiusDiffPartialSum_def]
  have heqτ : radiusDiffPartialSum χ N K τ =
      ∑ m ∈ Finset.range K, radiusDiffMode χ N (m + 1) τ := by
    ext ω; simp [radiusDiffPartialSum_def]
  rw [heq₀, heqτ,
    covariance_finset_sum_left (Finset.range K)
      (fun n _ ↦ radiusDiffMode_memLp_two hNoise N (n + 1) 0)
      (memLp_two_finset_sum (Finset.range K)
        fun m _ ↦ radiusDiffMode_memLp_two hNoise N (m + 1) τ)]
  have hstep : ∀ n ∈ Finset.range K,
      cov[radiusDiffMode χ N (n + 1) 0,
        ∑ m ∈ Finset.range K, radiusDiffMode χ N (m + 1) τ; μ] =
      ∑ m ∈ Finset.range K,
        cov[radiusDiffMode χ N (n + 1) 0, radiusDiffMode χ N (m + 1) τ; μ] :=
    fun n _ ↦ covariance_finset_sum_right (Finset.range K)
      (radiusDiffMode_memLp_two hNoise N (n + 1) 0)
      (fun m _ ↦ radiusDiffMode_memLp_two hNoise N (m + 1) τ)
  rw [Finset.sum_congr rfl hstep]
  have hpair : ∀ n m : ℕ,
      cov[radiusDiffMode χ N (n + 1) 0, radiusDiffMode χ N (m + 1) τ; μ] =
        ∫ z, radiusDiffKernel N (n + 1) 0 z *
          radiusDiffKernel N (m + 1) τ z ∂spaceTimeMeasure :=
    fun n m ↦ hNoise.chi_whiteNoise.covariance_eq
      (radiusDiffKernel_memLp_two (Nat.succ_pos n) 0)
      (radiusDiffKernel_memLp_two (Nat.succ_pos m) τ)
  simp_rw [hpair,
    integral_radiusDiffKernel_mul_spaceTime hN (Nat.succ_pos _) (Nat.succ_pos _) 0 τ]
  have hfactor : ∀ n m : ℕ,
      (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-(if 0 ≤ τ then eigenvalue (m + 1) else eigenvalue (n + 1)) * |0 - τ|) /
          (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (8 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) -
            1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1))) =
      (8 / (Real.pi ^ 2 * N)) *
        (Real.exp (-(if 0 ≤ τ then eigenvalue (m + 1) else eigenvalue (n + 1)) * |0 - τ|) *
          ((1 / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
            (8 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
              (1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) -
                1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1))))) :=
    fun _ _ ↦ by ring
  have hfactor_rhs : ∀ n m : ℕ,
      (Real.exp (-eigenvalue (n + 1) * |τ|) /
        (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (8 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) -
            1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1))) =
      Real.exp (-eigenvalue (n + 1) * |τ|) *
        ((1 / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
          (8 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
            (1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) -
              1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1)))) :=
    fun _ _ ↦ by ring
  simp_rw [hfactor, hfactor_rhs]
  exact finset_sum_const_mul_lag K (8 / (Real.pi ^ 2 * N)) _ (fun _ _ ↦ by ring) τ

/-- Additive decomposition $g_{\ell,K}(\tau) = g_{\ell,K}^{(b)}(\tau) + g_{\ell,K}^{(d)}(\tau)$
(Eq. `L30`) from independence of $\eta$ and $\chi$. -/
theorem covariance_radiusPartialSum_eq_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (τ : ℝ) :
    cov[radiusPartialSum η χ N K 0, radiusPartialSum η χ N K τ; μ] =
      cov[radiusBranchPartialSum η N K 0, radiusBranchPartialSum η N K τ; μ] +
        cov[radiusDiffPartialSum χ N K 0, radiusDiffPartialSum χ N K τ; μ] := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hb₀ := radiusBranchPartialSum_memLp_two hNoise N K 0
  have hbτ := radiusBranchPartialSum_memLp_two hNoise N K τ
  have hd₀ := radiusDiffPartialSum_memLp_two hNoise N K 0
  have hdτ := radiusDiffPartialSum_memLp_two hNoise N K τ
  have hcross₁ : cov[radiusBranchPartialSum η N K 0, radiusDiffPartialSum χ N K τ; μ] = 0 := by
    have heq₀ : radiusBranchPartialSum η N K 0 =
        ∑ n ∈ Finset.range K, radiusBranchMode η N (n + 1) 0 := by
      ext ω; simp [radiusBranchPartialSum_def]
    have heqτ : radiusDiffPartialSum χ N K τ =
        ∑ m ∈ Finset.range K, radiusDiffMode χ N (m + 1) τ := by
      ext ω; simp [radiusDiffPartialSum_def]
    rw [heq₀, heqτ, covariance_finset_sum_left (Finset.range K)
      (fun n _ ↦ radiusBranchMode_memLp_two hNoise N (n + 1) 0)
      (memLp_two_finset_sum (Finset.range K) fun m _ ↦ radiusDiffMode_memLp_two hNoise N (m + 1) τ)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [covariance_finset_sum_right (Finset.range K)
      (radiusBranchMode_memLp_two hNoise N (n + 1) 0)
      (fun m _ ↦ radiusDiffMode_memLp_two hNoise N (m + 1) τ)]
    exact Finset.sum_eq_zero fun m _ ↦ hNoise.cross_covariance_eq_zero
      (radiusBranchKernel_memLp_two (Nat.succ_pos n) 0)
      (radiusDiffKernel_memLp_two (Nat.succ_pos m) τ)
  have hcross₂ : cov[radiusDiffPartialSum χ N K 0, radiusBranchPartialSum η N K τ; μ] = 0 := by
    rw [covariance_comm]
    have heq₀ : radiusBranchPartialSum η N K τ =
        ∑ n ∈ Finset.range K, radiusBranchMode η N (n + 1) τ := by
      ext ω; simp [radiusBranchPartialSum_def]
    have heqτ : radiusDiffPartialSum χ N K 0 =
        ∑ m ∈ Finset.range K, radiusDiffMode χ N (m + 1) 0 := by
      ext ω; simp [radiusDiffPartialSum_def]
    rw [heq₀, heqτ, covariance_finset_sum_left (Finset.range K)
      (fun n _ ↦ radiusBranchMode_memLp_two hNoise N (n + 1) τ)
      (memLp_two_finset_sum (Finset.range K) fun m _ ↦ radiusDiffMode_memLp_two hNoise N (m + 1) 0)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [covariance_finset_sum_right (Finset.range K)
      (radiusBranchMode_memLp_two hNoise N (n + 1) τ)
      (fun m _ ↦ radiusDiffMode_memLp_two hNoise N (m + 1) 0)]
    exact Finset.sum_eq_zero fun m _ ↦ hNoise.cross_covariance_eq_zero
      (radiusBranchKernel_memLp_two (Nat.succ_pos n) τ)
      (radiusDiffKernel_memLp_two (Nat.succ_pos m) 0)
  have hdef₀ : radiusPartialSum η χ N K 0 =
      radiusBranchPartialSum η N K 0 + radiusDiffPartialSum χ N K 0 := rfl
  have hdefτ : radiusPartialSum η χ N K τ =
      radiusBranchPartialSum η N K τ + radiusDiffPartialSum χ N K τ := rfl
  rw [hdef₀, hdefτ, covariance_add_left hb₀ hd₀ (hbτ.add hdτ),
    covariance_add_right hb₀ hbτ hdτ, covariance_add_right hd₀ hbτ hdτ,
    hcross₁, hcross₂, add_zero, zero_add]

private lemma exp_neg_eigenvalue_le_pow (n : ℕ) {τ : ℝ} (hτ : 0 ≤ |τ|) :
    Real.exp (-eigenvalue (n + 1) * |τ|) ≤ (Real.exp (-3 * |τ|)) ^ (n + 1) := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
  rw [eigenvalue_def]
  have h3 : (3 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith

private lemma summable_pow_mul_exp_neg_eigenvalue {τ : ℝ} (hτ : τ ≠ 0) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-eigenvalue (n + 1) * |τ|)) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  have hr : ‖Real.exp (-3 * |τ|)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hgeom : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-3 * |τ|)) ^ (n + 1)) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
    exact (summable_nat_add_iff 1).mpr h0
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  exact mul_le_mul_of_nonneg_left (exp_neg_eigenvalue_le_pow n (abs_nonneg τ)) (by positivity)

private noncomputable def radiusBranchFactor (a b : ℝ) : ℝ :=
  -(1 / (4 * (a + b) ^ 2 - 1)) - 1 / (4 * (a - b) ^ 2 - 1) +
    2 / (4 * a ^ 2 - 1) + 2 / (4 * b ^ 2 - 1) + 2

private noncomputable def radiusDiffFactor (a b : ℝ) : ℝ :=
  8 * a * b * (1 / (4 * (a + b) ^ 2 - 1) - 1 / (4 * (a - b) ^ 2 - 1))

private lemma abs_radiusBranchFactor_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdiff : a = b ∨ 1 ≤ |a - b|) :
    |radiusBranchFactor a b| ≤ 6 := by
  dsimp [radiusBranchFactor]
  have hd1 : (1 : ℝ) ≤ |4 * (a + b) ^ 2 - 1| := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hd2 : (1 : ℝ) ≤ |4 * (a - b) ^ 2 - 1| := by
    rcases hdiff with rfl | h1
    · norm_num
    · have hsq : 1 ≤ (a - b) ^ 2 := by nlinarith [sq_abs (a - b)]
      rw [abs_of_pos (by linarith)]; linarith
  have hd3 : (3 : ℝ) ≤ 4 * a ^ 2 - 1 := by nlinarith
  have hd4 : (3 : ℝ) ≤ 4 * b ^ 2 - 1 := by nlinarith
  have t1 : |1 / (4 * (a + b) ^ 2 - 1)| ≤ 1 := by
    rw [abs_div, abs_one]; exact div_le_one_of_le₀ hd1 (by positivity)
  have t2 : |1 / (4 * (a - b) ^ 2 - 1)| ≤ 1 := by
    rw [abs_div, abs_one]; exact div_le_one_of_le₀ hd2 (by positivity)
  have t3 : |2 / (4 * a ^ 2 - 1)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by linarith)]; linarith
  have t4 : |2 / (4 * b ^ 2 - 1)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by linarith)]; linarith
  have tri1 := abs_add_le (-(1 / (4 * (a + b) ^ 2 - 1)) - 1 / (4 * (a - b) ^ 2 - 1) +
    2 / (4 * a ^ 2 - 1) + 2 / (4 * b ^ 2 - 1)) 2
  have tri2 := abs_add_le (-(1 / (4 * (a + b) ^ 2 - 1)) - 1 / (4 * (a - b) ^ 2 - 1) +
    2 / (4 * a ^ 2 - 1)) (2 / (4 * b ^ 2 - 1))
  have tri3 := abs_add_le (-(1 / (4 * (a + b) ^ 2 - 1)) - 1 / (4 * (a - b) ^ 2 - 1))
    (2 / (4 * a ^ 2 - 1))
  have hsub_eq : -(1 / (4 * (a + b) ^ 2 - 1)) - 1 / (4 * (a - b) ^ 2 - 1) =
      -(1 / (4 * (a + b) ^ 2 - 1) + 1 / (4 * (a - b) ^ 2 - 1)) := by ring
  have tri4 : |-(1 / (4 * (a + b) ^ 2 - 1)) - 1 / (4 * (a - b) ^ 2 - 1)| ≤
      |1 / (4 * (a + b) ^ 2 - 1)| + |1 / (4 * (a - b) ^ 2 - 1)| := by
    rw [hsub_eq, abs_neg]
    exact abs_add_le _ _
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  linarith

private lemma abs_radiusDiffFactor_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdiff : a = b ∨ 1 ≤ |a - b|) :
    |radiusDiffFactor a b| ≤ (128 / 9 : ℝ) * a ^ 2 := by
  dsimp [radiusDiffFactor]
  rcases hdiff with rfl | h1
  · have heq : 8 * a * a * (1 / (4 * (a + a) ^ 2 - 1) - 1 / (4 * (a - a) ^ 2 - 1)) =
        8 * a ^ 2 * (1 / (16 * a ^ 2 - 1) + 1) := by ring
    have hden16 : 0 < 16 * a ^ 2 - 1 := by nlinarith
    rw [heq, abs_of_pos (by positivity)]
    have h15 : 1 / (16 * a ^ 2 - 1) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ hden16 (by norm_num)]; nlinarith
    nlinarith
  · have hsq : 1 ≤ (a - b) ^ 2 := by nlinarith [sq_abs (a - b)]
    have hden1 : 3 * b ^ 2 ≤ 4 * (a + b) ^ 2 - 1 := by nlinarith
    have hden2 : 3 ≤ 4 * (a - b) ^ 2 - 1 := by linarith
    have hden1_pos : 0 < 4 * (a + b) ^ 2 - 1 := by nlinarith
    have hden2_pos : 0 < 4 * (a - b) ^ 2 - 1 := by linarith
    have hid : 8 * a * b * (1 / (4 * (a + b) ^ 2 - 1) - 1 / (4 * (a - b) ^ 2 - 1)) =
        -(128 * a ^ 2 * b ^ 2 / ((4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1))) := by
      field_simp [hden1_pos.ne', hden2_pos.ne']
      ring
    have hprod_pos : 0 < (4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1) :=
      mul_pos hden1_pos hden2_pos
    have hrew_rhs : (128 / 9 : ℝ) * a ^ 2 = (128 * a ^ 2) / 9 := by ring
    rw [hid, abs_neg, abs_of_pos (div_pos (by positivity) hprod_pos), hrew_rhs,
      div_le_div_iff₀ hprod_pos (by norm_num)]
    have hprod_den : 9 * b ^ 2 ≤ (4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1) := by nlinarith
    nlinarith

private lemma nat_succ_eq_or_abs_sub_ge_one (n m : ℕ) :
    ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ∨
      1 ≤ |((n + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)| := by
  by_cases hnm : n = m
  · left; subst hnm; rfl
  · right
    have hz : ((n : ℤ) - (m : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    have hz1 : 1 ≤ |((n : ℤ) - (m : ℤ))| := Int.one_le_abs hz
    have hcast : (1 : ℝ) ≤ (|((n : ℤ) - (m : ℤ))| : ℤ) := by exact_mod_cast hz1
    push_cast at hcast ⊢
    simpa [add_sub_add_right_eq_sub] using hcast

private noncomputable def radiusBranchCovTerm (n m : ℕ) (τ : ℝ) : ℝ :=
  (Real.exp (-eigenvalue (n + 1) * |τ|) /
    (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
  radiusBranchFactor ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)

private noncomputable def radiusDiffCovTerm (n m : ℕ) (τ : ℝ) : ℝ :=
  (Real.exp (-eigenvalue (n + 1) * |τ|) /
    (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
  radiusDiffFactor ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)

private lemma abs_radiusBranchCovTerm_le (n m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    |(w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
      radiusBranchFactor ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)| ≤
      3 * w * (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
  have ha : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hb : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
  have hfac := abs_radiusBranchFactor_le ha hb (nat_succ_eq_or_abs_sub_ge_one n m)
  have hden_b : 2 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2 := by nlinarith
  have hden_b_pos : 0 < 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hden_pos : 0 < 4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2 :=
    lt_of_lt_of_le hden_b_pos hden_b
  have hdiv_nonneg : 0 ≤ w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2) :=
    div_nonneg hw hden_pos.le
  have hdiv_le : w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2) ≤
      w / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hw hden_b_pos hden_b
  rw [abs_mul, abs_of_nonneg hdiv_nonneg]
  calc (w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        |radiusBranchFactor ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)|
      ≤ (w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) * 6 :=
        mul_le_mul_of_nonneg_left hfac hdiv_nonneg
    _ ≤ (w / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * 6 :=
        mul_le_mul_of_nonneg_right hdiv_le (by norm_num)
    _ = 3 * w * (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by ring

private lemma abs_radiusDiffCovTerm_le (n m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    |(w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
      radiusDiffFactor ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)| ≤
      (64 / 9 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 * w) * (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
  have ha : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hb : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
  have hfac := abs_radiusDiffFactor_le ha hb (nat_succ_eq_or_abs_sub_ge_one n m)
  have hden_b : 2 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2 := by nlinarith
  have hden_b_pos : 0 < 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hden_pos : 0 < 4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2 :=
    lt_of_lt_of_le hden_b_pos hden_b
  have hdiv_nonneg : 0 ≤ w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2) :=
    div_nonneg hw hden_pos.le
  have hdiv_le : w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2) ≤
      w / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hw hden_b_pos hden_b
  rw [abs_mul, abs_of_nonneg hdiv_nonneg]
  calc (w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        |radiusDiffFactor ((n + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)|
      ≤ (w / (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
          ((128 / 9 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hfac hdiv_nonneg
    _ ≤ (w / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ((128 / 9 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv_le (by positivity)
    _ = (64 / 9 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 * w) * (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by ring

private lemma summable_prod_mul_of_nonneg {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ m, 0 ≤ g m)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))).mpr
    ⟨fun n ↦ hg.mul_left (f n), ?_⟩
  have heq : (fun n : ℕ ↦ ∑' m : ℕ, f n * g m) = fun n : ℕ ↦ (∑' m : ℕ, g m) * f n := by
    ext n; rw [tsum_mul_left, mul_comm]
  rw [heq]
  exact hf.mul_left (∑' m : ℕ, g m)

private lemma summable_radiusBranchCovTerm {τ : ℝ} (hτ : τ ≠ 0) :
    Summable (fun p : ℕ × ℕ ↦ radiusBranchCovTerm p.1 p.2 τ) := by
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hsum_exp : Summable (fun n : ℕ ↦ Real.exp (-eigenvalue (n + 1) * |τ|)) := by
    refine (summable_pow_mul_exp_neg_eigenvalue hτ).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
      nlinarith
    nlinarith [Real.exp_pos (-eigenvalue (n + 1) * |τ|)]
  have hmaj := summable_prod_mul_of_nonneg
    (fun n ↦ mul_nonneg (by norm_num) (Real.exp_pos (-eigenvalue (n + 1) * |τ|)).le)
    (fun m ↦ by positivity) (hsum_exp.mul_left 3) hsum_inv
  have hbound : ∀ p : ℕ × ℕ, |radiusBranchCovTerm p.1 p.2 τ| ≤
      3 * Real.exp (-eigenvalue (p.1 + 1) * |τ|) * (1 / (((p.2 + 1 : ℕ) : ℝ) ^ 2)) :=
    fun p ↦ abs_radiusBranchCovTerm_le p.1 p.2
      (Real.exp_pos (-eigenvalue (p.1 + 1) * |τ|)).le
  exact (hmaj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound).of_abs

private lemma summable_radiusDiffCovTerm {τ : ℝ} (hτ : τ ≠ 0) :
    Summable (fun p : ℕ × ℕ ↦ radiusDiffCovTerm p.1 p.2 τ) := by
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hmaj := summable_prod_mul_of_nonneg
    (fun n ↦ mul_nonneg (by norm_num)
      (mul_nonneg (sq_nonneg _) (Real.exp_pos (-eigenvalue (n + 1) * |τ|)).le))
    (fun m ↦ by positivity) ((summable_pow_mul_exp_neg_eigenvalue hτ).mul_left (64 / 9 : ℝ))
    hsum_inv
  have hbound : ∀ p : ℕ × ℕ, |radiusDiffCovTerm p.1 p.2 τ| ≤
      (64 / 9 : ℝ) * (((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-eigenvalue (p.1 + 1) * |τ|)) *
        (1 / (((p.2 + 1 : ℕ) : ℝ) ^ 2)) :=
    fun p ↦ abs_radiusDiffCovTerm_le p.1 p.2
      (Real.exp_pos (-eigenvalue (p.1 + 1) * |τ|)).le
  exact (hmaj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound).of_abs

/-- Convergence of the finite-truncation branching radius covariance as $K \to \infty$ for every
non-zero lag $\tau \ne 0$ (Eqs. `L60`, `L80`). -/
theorem tendsto_covariance_radiusBranchPartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun K : ℕ ↦ cov[radiusBranchPartialSum η N K 0, radiusBranchPartialSum η N K τ; μ])
      atTop (nhds ((8 / (Real.pi ^ 2 * N)) * ∑' n : ℕ, ∑' m : ℕ,
        (Real.exp (-eigenvalue (n + 1) * |τ|) /
          (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (-(1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1)) -
          1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) +
          2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
          2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) + 2))) := by
  have hcov_eq :
      (fun K : ℕ ↦ cov[radiusBranchPartialSum η N K 0, radiusBranchPartialSum η N K τ; μ]) =
      fun K : ℕ ↦ (8 / (Real.pi ^ 2 * N)) *
        ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K, radiusBranchCovTerm n m τ :=
    funext fun K ↦ covariance_radiusBranchPartialSum_eq hNoise hN K τ
  rw [hcov_eq]
  exact (tendsto_square_sum_of_summable (summable_radiusBranchCovTerm hτ)).const_mul
    (8 / (Real.pi ^ 2 * N))

/-- Convergence of the finite-truncation diffusion radius covariance as $K \to \infty$ for every
non-zero lag $\tau \ne 0$ (Eqs. `L60`, `L70`). -/
theorem tendsto_covariance_radiusDiffPartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun K : ℕ ↦ cov[radiusDiffPartialSum χ N K 0, radiusDiffPartialSum χ N K τ; μ])
      atTop (nhds ((8 / (Real.pi ^ 2 * N)) * ∑' n : ℕ, ∑' m : ℕ,
        (Real.exp (-eigenvalue (n + 1) * |τ|) /
          (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
        (8 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) -
            1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1))))) := by
  have hcov_eq :
      (fun K : ℕ ↦ cov[radiusDiffPartialSum χ N K 0, radiusDiffPartialSum χ N K τ; μ]) =
      fun K : ℕ ↦ (8 / (Real.pi ^ 2 * N)) *
        ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K, radiusDiffCovTerm n m τ :=
    funext fun K ↦ covariance_radiusDiffPartialSum_eq hNoise hN K τ
  rw [hcov_eq]
  exact (tendsto_square_sum_of_summable (summable_radiusDiffCovTerm hτ)).const_mul
    (8 / (Real.pi ^ 2 * N))

end Papers.arxiv_2106_11619
