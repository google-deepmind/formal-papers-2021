module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias C. Caro, Elies Gil-Fuster,
   Johannes Jakob Meyer, Jens Eisert, Ryan Sweke, "Encoding-dependent generalization bounds for
   parametrized quantum circuits", arXiv:2106.03880 (v3), https://arxiv.org/abs/2106.03880, DOI:
   https://doi.org/10.22331/q-2021-11-17-582. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03880.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quantum Circuit Fourier Expansions, Structural Risk Minimization, and GTP Class Inclusions

Formalization of sample complexity conversion, structural risk minimization (single- and
multi-hyperparameter union bounds), unitary channel spectral decompositions and generalized
trigonometric polynomial (GTP) representations of data-reuploading parametrized quantum circuits,
Parseval coefficient bounds on integer frequency spectra, and Bohr ergodic line-mean coefficient
bounds establishing the strengthened PQC-to-GTP inclusion unconditionally under standard Lean
axioms.

## Main declarations

- Statistical risk conversion and structural risk minimization:
  `generalizationGap_le_iff_trueRisk_le`, `generalizationGap_le_of_uniformBound`,
  `monotone_hypothesisClass_mem`, `exists_srm_minimizer`, `srm_forall_cand_trueRisk_le`,
  `srm_minimizer_trueRisk_le`, `trueRisk_le_min_two_bounds`, `trueRisk_le_inf_bounds`,
  `multiDim_srm_minimizer_trueRisk_le`.
- Unitarity, spectral channel modes, and PQC Fourier expansion:
  `EncodingGate.unitaryMat_mem_unitaryGroup`,
  `QuantumCircuitArchitecture.circuitUnitary_mem_unitaryGroup`,
  `QuantumCircuitArchitecture.norm_circuitState_eq_one`,
  `QuantumCircuitArchitecture.nonempty_index`, `EncodingGate.channelMode`,
  `EncodingGate.channel_eq_sum_channelMode`, `EncodingGate.conjTranspose_channelMode_any`,
  `EncodingGate.conjTranspose_channelMode`, `EncodingGate.trace_channel_mul_eq_complexGtp`,
  `EncodingGate.isConjSymmetricCoeff_trace_channelMode_mul`, `two_gate_channel_sumset_expansion`,
  `QuantumCircuitArchitecture.abs_expectationValue_le_opNorm`,
  `QuantumCircuitArchitecture.abs_pqcEval_le_opNorm`,
  `QuantumCircuitArchitecture.exists_gtp_pqcEval`,
  `QuantumCircuitArchitecture.pqcFunctionClass_subset_supBoundedGtpClass`.
- Parseval orthogonality and Bohr ergodic coefficient bounds:
  `setIntegral_inputCube_complexGtp_normSq`, `gtpCoeffL2Norm_eq_two_mul_sqrt`,
  `gtpCoeffL2Norm_le_two_mul_sqrt_sum`, `two_mul_sqrt_sum_norm_sq_eq`,
  `gtpCoeffL2Norm_le_two_mul_of_isIntegerSpectrum`,
  `supBoundedGtpClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum`,
  `strengthenedGtpClass_subset_l2BoundedGtpClass`, `norm_coeff_le_of_forall_norm_complexGtp_le`,
  `QuantumCircuitArchitecture.pqcFunctionClass_subset_strengthenedGtpClass`,
  `QuantumCircuitArchitecture.pqcFunctionClass_subset_l2BoundedGtpClass`,
  `QuantumCircuitArchitecture.pqcFunctionClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum`.

## Source correspondence

- `draft.tex` Section 2 (``, Eqs. ``, ``,
  ``, ``, L223–263) and Section 7
  (``, L1312–1322): sample complexity conversion, structural risk
  minimization, and multi-dimensional structural risk minimization union bounds.
- `draft.tex` Section 3 (``, Eqs. ``,
  ``, ``, L301–408):
  unitary evolution, single-gate spectral channel expansion, two-gate Minkowski sumset
  composition, full $L$-gate PQC GTP representation, and inclusion
  $\mathcal{F}_{\Theta, \mathcal{D}, M} \subseteq \mathcal{F}_{\Omega(\mathcal{D})}^B$.
- `draft.tex` Section 5 introduction (``, Eq. ``,
  Conjecture ``, L557–582): Parseval orthogonality on
  $[0, 2\pi)^d$, integer-spectrum inclusion $\mathcal{F}_\Omega^B \subseteq
  \mathcal{H}_\Omega^{2B}$, strengthened-class deduction $\tilde{\mathcal{F}}_\Omega^B \subseteq
  \mathcal{H}_\Omega^{2\sqrt{|\Omega|}B}$, and unconditional proof of
  $\mathcal{F}_{\Theta, \mathcal{D}, M} \subseteq \tilde{\mathcal{F}}_{\Omega(\mathcal{D})}^B$ via
  Bohr's ergodic line average.
-/

public section

namespace Papers.arxiv_2106_03880

open MeasureTheory
open scoped ENNReal NNReal Pointwise Matrix MatrixGroups Matrix.Norms.L2Operator
  BoundedContinuousFunction InnerProductSpace

/-! ### Sample Complexity Conversion and Structural Risk Minimization -/

/-- Pointwise equivalence between $R(h) - \hat{R}_S(h) \le g$ and $R(h) \le \hat{R}_S(h) + g$. -/
theorem generalizationGap_le_iff_trueRisk_le {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {m : ℕ} {P : Measure (𝒳 × 𝒴)} {S : Fin m → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ}
    {h : 𝒳 → 𝒴} {g : ℝ} :
    generalizationGap P S ℓ h ≤ g ↔ trueRisk P ℓ h ≤ empiricalRisk S ℓ h + g := by
  rw [generalizationGap_def, sub_le_iff_le_add']

/-- Uniform generalization bound conversion: if with probability at least $1 - \delta$ over
$S \sim P^m$ every $h \in \mathcal{F}$ satisfies $R(h) \le \hat{R}_S(h) + g$, and
$g \le \varepsilon$, then with probability at least $1 - \delta$ every $h \in \mathcal{F}$
satisfies both $R(h) - \hat{R}_S(h) \le g$ and $R(h) - \hat{R}_S(h) \le \varepsilon$. -/
theorem generalizationGap_le_of_uniformBound {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {m : ℕ} (P : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P]
    (ℓ : 𝒴 → 𝒴 → ℝ) (ℱ : Set (𝒳 → 𝒴)) {δ g ε : ℝ}
    (hbound : 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ h ∈ ℱ, trueRisk P ℓ h ≤ empiricalRisk S ℓ h + g})
    (hgε : g ≤ ε) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
        {S | ∀ h ∈ ℱ, generalizationGap P S ℓ h ≤ g} ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
        {S | ∀ h ∈ ℱ, generalizationGap P S ℓ h ≤ ε} := by
  have hEq : {S : Fin m → 𝒳 × 𝒴 | ∀ h ∈ ℱ, generalizationGap P S ℓ h ≤ g} =
      {S | ∀ h ∈ ℱ, trueRisk P ℓ h ≤ empiricalRisk S ℓ h + g} := by
    ext S; exact forall₂_congr fun _ _ ↦ generalizationGap_le_iff_trueRisk_le
  have hg : 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ h ∈ ℱ, generalizationGap P S ℓ h ≤ g} := hEq ▸ hbound
  exact ⟨hg, hg.trans (MeasureTheory.measureReal_mono fun _ hS h hh ↦ (hS h hh).trans hgε)⟩

/-- Monotonicity of candidate membership along a nested family of hypothesis classes
$k_1 \le k_2 \implies \mathcal{F}_{k_1} \subseteq \mathcal{F}_{k_2}$. -/
theorem monotone_hypothesisClass_mem {𝒳 𝒴 κ : Type*} [Preorder κ] {ℱ : κ → Set (𝒳 → 𝒴)}
    (hmono : Monotone ℱ) {k₁ k₂ : κ} (hk : k₁ ≤ k₂) {h : 𝒳 → 𝒴} (hh : h ∈ ℱ k₁) :
    h ∈ ℱ k₂ :=
  hmono hk hh

/-- Existence of a structural-risk-minimization selector $k_{\mathrm{opt}}(S) \in K$ minimizing
the penalized empirical risk $\hat{R}_S(h_k) + g(k)$ over a finite nonempty candidate set $K$. -/
theorem exists_srm_minimizer {𝒳 𝒴 κ : Type*} {m : ℕ} {K : Finset κ} (hK : K.Nonempty)
    (ℓ : 𝒴 → 𝒴 → ℝ) (cand : κ → 𝒳 → 𝒴) (g : κ → ℝ) :
    ∃ kOpt : (Fin m → 𝒳 × 𝒴) → κ, (∀ S, kOpt S ∈ K) ∧
      ∀ S, ∀ k ∈ K,
        empiricalRisk S ℓ (cand (kOpt S)) + g (kOpt S) ≤ empiricalRisk S ℓ (cand k) + g k := by
  choose kOpt hkOpt_mem hkOpt_min using fun S : Fin m → 𝒳 × 𝒴 ↦
    Finset.exists_min_image K (fun k ↦ empiricalRisk S ℓ (cand k) + g k) hK
  exact ⟨kOpt, hkOpt_mem, hkOpt_min⟩

private lemma measurableSet_single_trueRisk_le {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {m : ℕ} (P : Measure (𝒳 × 𝒴)) {ℓ : 𝒴 → 𝒴 → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {f : 𝒳 → 𝒴} (hf : Measurable f) (g : ℝ) :
    MeasurableSet {S : Fin m → 𝒳 × 𝒴 | trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g} := by
  have hcomp : Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ z.2 (f z.1)) :=
    hℓ.comp (measurable_snd.prodMk (hf.comp measurable_fst))
  have hemp : Measurable (fun S : Fin m → 𝒳 × 𝒴 ↦ empiricalRisk S ℓ f + g) := by
    simp_rw [empiricalRisk_def]
    exact (ProbabilityTheory.measurable_empiricalExpectation hcomp).add_const g
  exact hemp measurableSet_Ici

/-- Simultaneous structural-risk-minimization union bound: if $K$ is a finite nonempty
hyperparameter set, each candidate $h_k \in \mathcal{F}_k$ is measurable, $\ell$ is jointly
measurable, and each class $\mathcal{F}_k$ satisfies the uniform bound with confidence parameter
$\delta / |K|$, then with probability at least $1 - \delta$ over $S \sim P^m$ every $k \in K$
simultaneously satisfies $R(h_k) \le \hat{R}_S(h_k) + g(k)$. -/
theorem srm_forall_cand_trueRisk_le {𝒳 κ : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {K : Finset κ} (hK : K.Nonempty)
    (ℱ : κ → Set (𝒳 → ℝ)) (cand : κ → 𝒳 → ℝ) (hcand : ∀ k ∈ K, cand k ∈ ℱ k)
    (hcand_meas : ∀ k ∈ K, Measurable (cand k)) (g : κ → ℝ) {δ : ℝ}
    (hbound : ∀ k ∈ K, 1 - δ / (K.card : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ f ∈ ℱ k, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g k}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ k ∈ K, trueRisk P ℓ (cand k) ≤ empiricalRisk S ℓ (cand k) + g k} := by
  let Pn : Measure (Fin m → 𝒳 × ℝ) := Measure.pi fun _ : Fin m ↦ P
  let A : κ → Set (Fin m → 𝒳 × ℝ) :=
    fun k ↦ {S | trueRisk P ℓ (cand k) ≤ empiricalRisk S ℓ (cand k) + g k}
  have hA_meas : ∀ k ∈ K, MeasurableSet (A k) :=
    fun k hk ↦ measurableSet_single_trueRisk_le P hℓ (hcand_meas k hk) (g k)
  have hA_compl : ∀ k ∈ K, Pn.real (A k)ᶜ ≤ δ / (K.card : ℝ) := fun k hk ↦ by
    have hle : 1 - δ / (K.card : ℝ) ≤ Pn.real (A k) :=
      (hbound k hk).trans (MeasureTheory.measureReal_mono fun _ hS ↦ hS (cand k) (hcand k hk))
    rw [MeasureTheory.measureReal_compl (hA_meas k hk), probReal_univ]; linarith
  have hUnion_le : Pn.real (⋃ k ∈ K, (A k)ᶜ) ≤ δ := by
    have hcard_ne : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.card_pos.ne'
    calc Pn.real (⋃ k ∈ K, (A k)ᶜ)
      _ ≤ ∑ k ∈ K, Pn.real (A k)ᶜ := MeasureTheory.measureReal_biUnion_finset_le K (fun k ↦ (A k)ᶜ)
      _ ≤ ∑ _ ∈ K, δ / (K.card : ℝ) := Finset.sum_le_sum hA_compl
      _ = δ := by simp [mul_div_cancel₀ δ hcard_ne]
  have hEq : {S : Fin m → 𝒳 × ℝ |
      ∀ k ∈ K, trueRisk P ℓ (cand k) ≤ empiricalRisk S ℓ (cand k) + g k} = ⋂ k ∈ K, A k := by
    ext S; simp [A]
  have hcompl_eq : (⋂ k ∈ K, A k)ᶜ = ⋃ k ∈ K, (A k)ᶜ := by ext S; simp
  have hsum := MeasureTheory.measureReal_add_measureReal_compl
    (Finset.measurableSet_biInter K hA_meas) (μ := Pn)
  rw [hEq]; rw [probReal_univ, hcompl_eq] at hsum; linarith

/-- Structural risk minimization guarantee: any selector $k_{\mathrm{opt}}(S) \in K$ minimizing
$\hat{R}_S(h_k) + g(k)$ over $k \in K$ achieves $R(h_{k_{\mathrm{opt}}(S)}) \le \min_{k \in K}
(\hat{R}_S(h_k) + g(k))$ with probability at least $1 - \delta$ over $S \sim P^m$. -/
theorem srm_minimizer_trueRisk_le {𝒳 κ : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {K : Finset κ} (hK : K.Nonempty)
    (ℱ : κ → Set (𝒳 → ℝ)) (cand : κ → 𝒳 → ℝ) (hcand : ∀ k ∈ K, cand k ∈ ℱ k)
    (hcand_meas : ∀ k ∈ K, Measurable (cand k)) (g : κ → ℝ)
    {kOpt : (Fin m → 𝒳 × ℝ) → κ} (hkOpt_mem : ∀ S, kOpt S ∈ K)
    (hkOpt_min : ∀ S, ∀ k ∈ K,
      empiricalRisk S ℓ (cand (kOpt S)) + g (kOpt S) ≤ empiricalRisk S ℓ (cand k) + g k)
    {δ : ℝ}
    (hbound : ∀ k ∈ K, 1 - δ / (K.card : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ f ∈ ℱ k, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g k}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | trueRisk P ℓ (cand (kOpt S)) ≤
        K.inf' hK (fun k ↦ empiricalRisk S ℓ (cand k) + g k)} := by
  refine (srm_forall_cand_trueRisk_le P hℓ hK ℱ cand hcand hcand_meas g hbound).trans
    (MeasureTheory.measureReal_mono fun S hS ↦ ?_)
  rw [Set.mem_ofPred_eq, Finset.le_inf'_iff]
  exact fun k hk ↦ (hS (kOpt S) (hkOpt_mem S)).trans (hkOpt_min S k hk)

/-- Combining two uniform generalization bounds on $\mathcal{F}$ at confidence level $\delta / 2$
yields a uniform generalization bound with penalty $\min(g_1, g_2)$ at confidence level
$\delta$. -/
theorem trueRisk_le_min_two_bounds {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {m : ℕ} (P : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P] (ℓ : 𝒴 → 𝒴 → ℝ)
    (ℱ : Set (𝒳 → 𝒴)) {δ g₁ g₂ : ℝ}
    (h₁ : 1 - δ / 2 ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ h ∈ ℱ, trueRisk P ℓ h ≤ empiricalRisk S ℓ h + g₁})
    (h₂ : 1 - δ / 2 ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ h ∈ ℱ, trueRisk P ℓ h ≤ empiricalRisk S ℓ h + g₂}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ h ∈ ℱ, trueRisk P ℓ h ≤ empiricalRisk S ℓ h + min g₁ g₂} := by
  have hle_one : (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ h ∈ ℱ, trueRisk P ℓ h ≤ empiricalRisk S ℓ h + g₁} ≤ 1 := by simp
  rcases min_cases g₁ g₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> linarith

/-- Combining a finite nonempty family of uniform generalization bounds on $\mathcal{F}$ indexed
by $I$, each at confidence level $\delta / |I|$, yields a uniform generalization bound with
penalty $\inf_{i \in I} g_i$ at confidence level $\delta$. -/
theorem trueRisk_le_inf_bounds {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {m : ℕ} (P : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P] (ℓ : 𝒴 → 𝒴 → ℝ)
    (ℱ : Set (𝒳 → 𝒴)) {I : Finset ι} (hI : I.Nonempty) {δ : ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ I, 1 - δ / (I.card : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ f ∈ ℱ, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g i}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ f ∈ ℱ, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + I.inf' hI g} := by
  obtain ⟨i₀, hi₀, hinf⟩ := Finset.exists_mem_eq_inf' hI g
  have hi₀_bound := h i₀ hi₀
  have hle_one : (Measure.pi fun _ : Fin m ↦ P).real
      {S | ∀ f ∈ ℱ, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g i₀} ≤ 1 := by simp
  have hcard_one : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hI
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := by linarith
  have hδ_nonneg : 0 ≤ δ := by
    have hmul := mul_nonneg (by linarith : 0 ≤ δ / (I.card : ℝ)) hcard_pos.le
    rwa [div_mul_cancel₀ _ hcard_pos.ne'] at hmul
  have hdiv_le : δ / (I.card : ℝ) ≤ δ := div_le_self hδ_nonneg hcard_one
  rw [hinf]; linarith

/-- Multi-dimensional structural risk minimization over a product hyperparameter grid
$K_1 \times K_2$, combining two complementary generalization bounds via $\min(g_1, g_2)$. -/
theorem multiDim_srm_minimizer_trueRisk_le {𝒳 κ₁ κ₂ : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {K₁ : Finset κ₁} {K₂ : Finset κ₂}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (ℱ : κ₁ × κ₂ → Set (𝒳 → ℝ))
    (cand : κ₁ × κ₂ → 𝒳 → ℝ) (hcand : ∀ p ∈ K₁ ×ˢ K₂, cand p ∈ ℱ p)
    (hcand_meas : ∀ p ∈ K₁ ×ˢ K₂, Measurable (cand p)) (g₁ : κ₁ → ℝ) (g₂ : κ₂ → ℝ)
    {pOpt : (Fin m → 𝒳 × ℝ) → κ₁ × κ₂} (hpOpt_mem : ∀ S, pOpt S ∈ K₁ ×ˢ K₂)
    (hpOpt_min : ∀ S, ∀ p ∈ K₁ ×ˢ K₂,
      empiricalRisk S ℓ (cand (pOpt S)) + min (g₁ (pOpt S).1) (g₂ (pOpt S).2) ≤
        empiricalRisk S ℓ (cand p) + min (g₁ p.1) (g₂ p.2))
    {δ : ℝ}
    (hbound₁ : ∀ p ∈ K₁ ×ˢ K₂,
      1 - (δ / ((K₁ ×ˢ K₂).card : ℝ)) / 2 ≤ (Measure.pi fun _ : Fin m ↦ P).real
        {S | ∀ f ∈ ℱ p, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g₁ p.1})
    (hbound₂ : ∀ p ∈ K₁ ×ˢ K₂,
      1 - (δ / ((K₁ ×ˢ K₂).card : ℝ)) / 2 ≤ (Measure.pi fun _ : Fin m ↦ P).real
        {S | ∀ f ∈ ℱ p, trueRisk P ℓ f ≤ empiricalRisk S ℓ f + g₂ p.2}) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {S | trueRisk P ℓ (cand (pOpt S)) ≤
        (K₁ ×ˢ K₂).inf' (hK₁.product hK₂)
          (fun p ↦ empiricalRisk S ℓ (cand p) + min (g₁ p.1) (g₂ p.2))} :=
  srm_minimizer_trueRisk_le P hℓ (hK₁.product hK₂) ℱ cand hcand hcand_meas
    (fun p ↦ min (g₁ p.1) (g₂ p.2)) hpOpt_mem hpOpt_min fun p hp ↦
      trueRisk_le_min_two_bounds P ℓ (ℱ p) (hbound₁ p hp) (hbound₂ p hp)

/-! ### Unitarity, Spectral Channel Modes, and PQC Generalized Trigonometric Polynomials -/

/-- Every encoding gate $S(x) = \exp(-i x^{(\mathrm{coord})} H)$ implements a unitary matrix. -/
theorem EncodingGate.unitaryMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) :
    g.unitaryMat x ∈ Matrix.unitaryGroup ι ℂ := by
  rw [EncodingGate.unitaryMat_apply, Unitary.mem_iff, Matrix.star_eq_conjTranspose,
    ← Matrix.exp_conjTranspose]
  let A : Matrix ι ι ℂ := (-Complex.I * (x g.coord : ℂ)) • g.ham
  have hA : Aᴴ = -A := by
    simp only [A, Matrix.conjTranspose_smul, g.isHermitian.eq]
    rw [show star (-Complex.I * (x g.coord : ℂ)) = -(-Complex.I * (x g.coord : ℂ)) by
      simp [Complex.conj_ofReal], neg_smul]
  change NormedSpace.exp Aᴴ * NormedSpace.exp A = 1 ∧ NormedSpace.exp A * NormedSpace.exp Aᴴ = 1
  rw [hA, ← Matrix.exp_add_of_commute (-A) A (Commute.neg_left rfl),
    ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), neg_add_cancel, add_neg_cancel,
    NormedSpace.exp_zero]
  exact ⟨rfl, rfl⟩

/-- Every parametrized quantum circuit unitary $U_\theta(x)$ belongs to the unitary group. -/
theorem QuantumCircuitArchitecture.circuitUnitary_mem_unitaryGroup {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (θ : Θ)
    (x : Fin d → ℝ) : C.circuitUnitary θ x ∈ Matrix.unitaryGroup ι ℂ := by
  induction L with
  | zero => rw [C.circuitUnitary_zero]; exact (C.trainableUnitaries 0 θ).2
  | succ L ih =>
    rw [C.circuitUnitary_succ]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (C.trainableUnitaries (Fin.last (L + 1)) θ).2
        ((C.encodingGates (Fin.last L)).unitaryMat_mem_unitaryGroup x))
      (ih C.initPrefix)

private lemma inner_toEuclideanLin_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ⟪Matrix.toEuclideanLin U ψ, Matrix.toEuclideanLin U ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
  have hUstar : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin U (1 : Matrix ι ι ℂ) ψ
  rwa [Matrix.mul_one, hUstar, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
    LinearMap.id_apply, LinearMap.id_apply] at h

private lemma norm_toEuclideanLin_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have hsq : ‖Matrix.toEuclideanLin U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_toEuclideanLin_unitary hU ψ]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U ψ), norm_nonneg ψ]

/-- The post-circuit quantum state $U_\theta(x)|0\rangle$ has unit Euclidean norm for all $\theta$
and $x \in \mathbb{R}^d$. -/
theorem QuantumCircuitArchitecture.norm_circuitState_eq_one {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (θ : Θ)
    (x : Fin d → ℝ) :
    ‖Matrix.toEuclideanLin (C.circuitUnitary θ x) C.initialState‖ = 1 := by
  rw [norm_toEuclideanLin_unitary (C.circuitUnitary_mem_unitaryGroup θ x),
    C.isNormalized_initialState]

/-- Normalization $\||0\rangle\| = 1$ forces the Hilbert-space basis index type $\iota$ of any
`QuantumCircuitArchitecture` to be nonempty. -/
theorem QuantumCircuitArchitecture.nonempty_index {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) : Nonempty ι := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  have hnorm := C.isNormalized_initialState
  rw [Subsingleton.elim C.initialState 0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Spectral mode operator $\rho_\omega = \sum_{(k, l) : (\lambda_k - \lambda_l) e^{(i)} = \omega}
\langle \lambda_k | \rho | \lambda_l \rangle |\lambda_k\rangle\langle \lambda_l|$ of a single
encoding gate channel $\mathcal{S}(x)[\rho]$ at frequency $\omega \in \mathbb{R}^d$. -/
noncomputable def EncodingGate.channelMode {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (ρ : Matrix ι ι ℂ) (ω : Fin d → ℝ) : Matrix ι ι ℂ :=
  have := Classical.decEq (Fin d → ℝ)
  let U : Matrix ι ι ℂ := (g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ρTilde : Matrix ι ι ℂ := Uᴴ * ρ * U
  ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p ↦
      (Pi.single g.coord (g.isHermitian.eigenvalues p.1 - g.isHermitian.eigenvalues p.2) :
        Fin d → ℝ) = ω),
    U * Matrix.single p.1 p.2 (ρTilde p.1 p.2) * Uᴴ

/-- Definitional expansion of `EncodingGate.channelMode`. -/
theorem EncodingGate.channelMode_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (ρ : Matrix ι ι ℂ) (ω : Fin d → ℝ) :
    g.channelMode ρ ω =
      (have := Classical.decEq (Fin d → ℝ)
      let U : Matrix ι ι ℂ := (g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
      let ρTilde : Matrix ι ι ℂ := Uᴴ * ρ * U
      ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p ↦
          (Pi.single g.coord (g.isHermitian.eigenvalues p.1 - g.isHermitian.eigenvalues p.2) :
            Fin d → ℝ) = ω),
        U * Matrix.single p.1 p.2 (ρTilde p.1 p.2) * Uᴴ) := by rfl

private lemma EncodingGate.channel_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) (ρ : Matrix ι ι ℂ) :
    g.channel x ρ = g.unitaryMat x * ρ * (g.unitaryMat x)ᴴ :=
  congrFun (g.channel_def x) ρ

private lemma EncodingGate.unitaryMat_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) :
    let U : Matrix ι ι ℂ := (g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    g.unitaryMat x =
      U * Matrix.diagonal (fun k ↦
        Complex.exp (-Complex.I *
          ((g.isHermitian.eigenvalues k : ℂ) * (x g.coord : ℂ)))) * Uᴴ := by
  intro U
  let u : (Matrix ι ι ℂ)ˣ := Unitary.toUnits g.isHermitian.eigenvectorUnitary
  have hu : (u : Matrix ι ι ℂ) = U := rfl
  have hu_inv : (↑u⁻¹ : Matrix ι ι ℂ) = Uᴴ := rfl
  have hspec : g.ham = U * Matrix.diagonal (fun k ↦ (g.isHermitian.eigenvalues k : ℂ)) * Uᴴ :=
    g.isHermitian.spectral_theorem
  have hdiag : (-Complex.I * (x g.coord : ℂ)) •
      Matrix.diagonal (fun k ↦ (g.isHermitian.eigenvalues k : ℂ)) =
      Matrix.diagonal (fun k ↦
        -Complex.I * ((g.isHermitian.eigenvalues k : ℂ) * (x g.coord : ℂ))) := by
    ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring
  have hsmul : (-Complex.I * (x g.coord : ℂ)) • g.ham =
      (u : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦
        -Complex.I * ((g.isHermitian.eigenvalues k : ℂ) * (x g.coord : ℂ))) *
        (↑u⁻¹ : Matrix ι ι ℂ) := by
    refine (congrArg ((-Complex.I * (x g.coord : ℂ)) • ·) hspec).trans ?_
    rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, hdiag, hu, hu_inv]
  rw [EncodingGate.unitaryMat_apply, hsmul, Matrix.exp_units_conj, Matrix.exp_diagonal,
    Pi.exp_def, ← Complex.exp_eq_exp_ℂ, hu, hu_inv]

/-- Single-gate spectral channel expansion $\mathcal{S}(x)[\rho] = \sum_{\omega \in \Omega(H)}
e^{-i \omega \cdot x} \rho_\omega$. -/
theorem EncodingGate.channel_eq_sum_channelMode {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) (x : Fin d → ℝ) (ρ : Matrix ι ι ℂ) :
    g.channel x ρ =
      ∑ ω ∈ g.freqs, Complex.exp (-Complex.I * (freqDot ω x : ℂ)) • g.channelMode ρ ω := by
  classical
  have hdec : Classical.decEq (Fin d → ℝ) = (inferInstance : DecidableEq (Fin d → ℝ)) :=
    Subsingleton.elim _ _
  let U : Matrix ι ι ℂ := (g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := g.isHermitian.eigenvalues
  let ρTilde : Matrix ι ι ℂ := Uᴴ * ρ * U
  let d₁ : ι → ℂ := fun k ↦ Complex.exp (-Complex.I * ((ev k : ℂ) * (x g.coord : ℂ)))
  let d₂ : ι → ℂ := fun l ↦ Complex.exp (Complex.I * ((ev l : ℂ) * (x g.coord : ℂ)))
  have hS : g.unitaryMat x = U * Matrix.diagonal d₁ * Uᴴ := g.unitaryMat_spectral x
  have hSdag : (g.unitaryMat x)ᴴ = U * Matrix.diagonal d₂ * Uᴴ := by
    rw [hS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext l; simp only [Matrix.diagonal_apply, Pi.star_apply, d₁, d₂]
    split_ifs with h
    · subst h; rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    · rfl
  have hmid : g.channel x ρ = U * (Matrix.diagonal d₁ * ρTilde * Matrix.diagonal d₂) * Uᴴ := by
    rw [g.channel_eq_mul, hSdag, hS]; simp only [ρTilde, Matrix.mul_assoc]
  have hdiag : Matrix.diagonal d₁ * ρTilde * Matrix.diagonal d₂ =
      ∑ p : ι × ι, (d₁ p.1 * d₂ p.2) • Matrix.single p.1 p.2 (ρTilde p.1 p.2) := by
    ext k l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [Matrix.smul_apply, Matrix.single, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun a _ ha ↦ by simp [ha]) (by simp),
      Finset.sum_eq_single l (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp [mul_assoc, mul_left_comm, mul_comm]
  have hexp : ∀ p : ι × ι, d₁ p.1 * d₂ p.2 =
      Complex.exp (-Complex.I * (freqDot (Pi.single g.coord (ev p.1 - ev p.2)) x : ℂ)) :=
    fun p ↦ by rw [← Complex.exp_add, freqDot_single_left]; congr 1; push_cast; ring
  have hmaps : ∀ p ∈ (Finset.univ : Finset (ι × ι)),
      (Pi.single g.coord (ev p.1 - ev p.2) : Fin d → ℝ) ∈ g.freqs := fun p _ ↦
    g.mem_freqs_iff.mpr ⟨ev p.1 - ev p.2, mem_eigenvalueDiffs_iff.mpr ⟨p.1, p.2, rfl⟩, rfl⟩
  rw [hmid, hdiag, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hexp]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [EncodingGate.channelMode_def]; dsimp only; rw [hdec, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

private lemma conjTranspose_single_complex {ι : Type*} [DecidableEq ι] (k l : ι) (z : ℂ) :
    (Matrix.single k l z)ᴴ = Matrix.single l k (starRingEnd ℂ z) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, RCLike.star_def]
  by_cases h : k = b ∧ l = a
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h, show ¬(l = a ∧ k = b) from fun ⟨ha, hb⟩ ↦ h ⟨hb, ha⟩]

/-- General adjoint identity $(\mathcal{S}_\omega[\rho])^\dagger =
\mathcal{S}_{-\omega}[\rho^\dagger]$ for single-gate spectral modes. -/
theorem EncodingGate.conjTranspose_channelMode_any {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (g : EncodingGate ι d) (ρ : Matrix ι ι ℂ) (ω : Fin d → ℝ) :
    (g.channelMode ρ ω)ᴴ = g.channelMode ρᴴ (-ω) := by
  classical
  have hdec : Classical.decEq (Fin d → ℝ) = (inferInstance : DecidableEq (Fin d → ℝ)) :=
    Subsingleton.elim _ _
  rw [EncodingGate.channelMode_def, EncodingGate.channelMode_def]
  dsimp only; rw [hdec, Matrix.conjTranspose_sum]
  let ev : ι → ℝ := g.isHermitian.eigenvalues
  have hneg_ev : ∀ p : ι × ι, (Pi.single g.coord (ev p.2 - ev p.1) : Fin d → ℝ) =
      -Pi.single g.coord (ev p.1 - ev p.2) := fun p ↦ by
    ext j; simp only [Pi.neg_apply, Pi.single_apply]; split_ifs <;> ring
  refine Finset.sum_nbij Prod.swap ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Prod.fst_swap, Prod.snd_swap, hneg_ev p, hp]⟩)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨Prod.swap p, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Prod.fst_swap, Prod.snd_swap, hneg_ev p, hp, neg_neg]⟩),
      Prod.swap_swap p⟩
  · intro p _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_single_complex, Matrix.mul_assoc, Prod.fst_swap, Prod.snd_swap]
    congr 2; congr 1
    have hct : ((g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (ρ * (g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)))ᴴ =
        (g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (ρᴴ * (g.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hct, Matrix.conjTranspose_apply, RCLike.star_def]

/-- For a Hermitian operator $\rho$, the spectral channel modes satisfy
$\rho_\omega^\dagger = \rho_{-\omega}$. -/
theorem EncodingGate.conjTranspose_channelMode {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : EncodingGate ι d) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (ω : Fin d → ℝ) :
    (g.channelMode ρ ω)ᴴ = g.channelMode ρ (-ω) := by
  rw [g.conjTranspose_channelMode_any ρ ω, hρ.eq]

/-- Trace against an observable $M$ turns a single-gate channel evolution into a complex GTP
$\mathrm{Tr}\{\mathcal{S}(x)[\rho] M\} = \sum_{\omega \in \Omega(H)}
\mathrm{Tr}\{\rho_\omega M\} e^{-i \omega \cdot x}$. -/
theorem EncodingGate.trace_channel_mul_eq_complexGtp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (g : EncodingGate ι d) (x : Fin d → ℝ) (ρ M : Matrix ι ι ℂ) :
    Matrix.trace (g.channel x ρ * M) =
      complexGtp g.freqs (fun ω ↦ Matrix.trace (g.channelMode ρ ω * M)) x := by
  rw [g.channel_eq_sum_channelMode x ρ, Finset.sum_mul, Matrix.trace_sum, complexGtp_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_comm]

private lemma isConjSymmetricCoeff_trace_mul {ι : Type*} [Fintype ι] {d : ℕ}
    (Ω : Finset (Fin d → ℝ)) {mode : (Fin d → ℝ) → Matrix ι ι ℂ}
    (hmode : ∀ ω, (mode ω)ᴴ = mode (-ω)) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    IsConjSymmetricCoeff Ω (fun ω ↦ Matrix.trace (mode ω * M)) := by
  rw [isConjSymmetricCoeff_iff]; intro ω _
  have hconj : starRingEnd ℂ (Matrix.trace (mode ω * M)) = Matrix.trace ((mode ω * M)ᴴ) := by
    simpa [RCLike.star_def] using (Matrix.trace_conjTranspose (mode ω * M)).symm
  rw [hconj, Matrix.conjTranspose_mul, Matrix.trace_mul_comm, hmode ω, hM.eq]

/-- When both $\rho$ and $M$ are Hermitian, the Fourier coefficients
$c_\omega = \mathrm{Tr}\{\rho_\omega M\}$ satisfy $c_{-\omega} = \overline{c_\omega}$. -/
theorem EncodingGate.isConjSymmetricCoeff_trace_channelMode_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (g : EncodingGate ι d) {ρ M : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hM : M.IsHermitian) :
    IsConjSymmetricCoeff g.freqs (fun ω ↦ Matrix.trace (g.channelMode ρ ω * M)) :=
  isConjSymmetricCoeff_trace_mul g.freqs (g.conjTranspose_channelMode hρ) hM

private lemma neg_mem_iff_of_isSymmetricSpectrum {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hΩ : IsSymmetricSpectrum Ω) (ω : Fin d → ℝ) : -ω ∈ Ω ↔ ω ∈ Ω :=
  ⟨fun h ↦ neg_neg ω ▸ hΩ.neg_mem h, fun h ↦ hΩ.neg_mem h⟩

private lemma channel_sum_expansion_step {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    [DecidableEq (Fin d → ℝ)] (g : EncodingGate ι d) {Ω : Finset (Fin d → ℝ)}
    (hΩ_neg : ∀ ω, -ω ∈ Ω ↔ ω ∈ Ω) {σ : (Fin d → ℝ) → Matrix ι ι ℂ}
    {mode₀ : (Fin d → ℝ) → Matrix ι ι ℂ}
    (hσ : ∀ x, σ x = ∑ ω ∈ Ω, Complex.exp (-Complex.I * (freqDot ω x : ℂ)) • mode₀ ω)
    (hmode₀ : ∀ ω, (mode₀ ω)ᴴ = mode₀ (-ω)) :
    ∃ mode : (Fin d → ℝ) → Matrix ι ι ℂ, (∀ ω, (mode ω)ᴴ = mode (-ω)) ∧
      ∀ x : Fin d → ℝ,
        g.channel x (σ x) =
          ∑ ω ∈ Ω + g.freqs, Complex.exp (-Complex.I * (freqDot ω x : ℂ)) • mode ω := by
  by_cases hι : Nonempty ι
  · have hg_neg := neg_mem_iff_of_isSymmetricSpectrum g.isSymmetricSpectrum_freqs
    let mode : (Fin d → ℝ) → Matrix ι ι ℂ := fun ω ↦
      ∑ p ∈ (Ω ×ˢ g.freqs).filter (fun p ↦ p.1 + p.2 = ω), g.channelMode (mode₀ p.1) p.2
    refine ⟨mode, fun ω ↦ ?_, fun x ↦ ?_⟩
    · simp only [mode, Matrix.conjTranspose_sum]
      refine Finset.sum_nbij (fun p ↦ (-p.1, -p.2)) ?_ ?_ ?_ fun p _ ↦ by
        rw [g.conjTranspose_channelMode_any, hmode₀]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(hΩ_neg p.1).mpr hp.1.1, (hg_neg p.2).mpr hp.1.2⟩,
            by rw [← neg_add, hp.2]⟩)
      · exact fun _ _ _ _ hEq ↦ Prod.ext (neg_injective (Prod.ext_iff.mp hEq).1)
          (neg_injective (Prod.ext_iff.mp hEq).2)
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(-p.1, -p.2), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(hΩ_neg p.1).mpr hp.1.1, (hg_neg p.2).mpr hp.1.2⟩,
            by rw [← neg_add, hp.2, neg_neg]⟩), by simp⟩
    · have hlin : g.channel x (σ x) =
          ∑ ω₁ ∈ Ω, Complex.exp (-Complex.I * (freqDot ω₁ x : ℂ)) • g.channel x (mode₀ ω₁) := by
        rw [g.channel_eq_mul, hσ x, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω₁ _ ↦ by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← g.channel_eq_mul]
      rw [hlin]
      simp_rw [g.channel_eq_sum_channelMode x, Finset.smul_sum, smul_smul, ← Complex.exp_add]
      have hexp_add : ∀ ω₁ ω₂ : Fin d → ℝ,
          -Complex.I * (freqDot ω₁ x : ℂ) + -Complex.I * (freqDot ω₂ x : ℂ) =
            -Complex.I * (freqDot (ω₁ + ω₂) x : ℂ) := fun ω₁ ω₂ ↦ by
        rw [freqDot_add_left]; push_cast; ring
      simp_rw [hexp_add, ← Finset.sum_product']
      have hmaps : ∀ p ∈ Ω ×ˢ g.freqs, p.1 + p.2 ∈ Ω + g.freqs := fun p hp ↦
        Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [mode, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  · rw [not_nonempty_iff] at hι
    exact ⟨fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

/-- Two-gate Minkowski sumset composition: applying encoding gate $g_1$, an arbitrary trainable
unitary $W$, and encoding gate $g_2$ to a Hermitian operator $\rho$ yields a spectral expansion
supported on the Minkowski sumset $\Omega(H_1) + \Omega(H_2)$ with conjugate-symmetric modes. -/
theorem two_gate_channel_sumset_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    [DecidableEq (Fin d → ℝ)] (g₁ g₂ : EncodingGate ι d) (W : Matrix.unitaryGroup ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ∃ mode : (Fin d → ℝ) → Matrix ι ι ℂ, (∀ ω, (mode ω)ᴴ = mode (-ω)) ∧
      ∀ x : Fin d → ℝ,
        g₂.channel x ((W : Matrix ι ι ℂ) * g₁.channel x ρ * (W : Matrix ι ι ℂ)ᴴ) =
          ∑ ω ∈ g₁.freqs + g₂.freqs,
            Complex.exp (-Complex.I * (freqDot ω x : ℂ)) • mode ω := by
  by_cases hι : Nonempty ι
  · let mode₁ : (Fin d → ℝ) → Matrix ι ι ℂ :=
      fun ω ↦ (W : Matrix ι ι ℂ) * g₁.channelMode ρ ω * (W : Matrix ι ι ℂ)ᴴ
    have hσ : ∀ x : Fin d → ℝ,
        (W : Matrix ι ι ℂ) * g₁.channel x ρ * (W : Matrix ι ι ℂ)ᴴ =
          ∑ ω ∈ g₁.freqs, Complex.exp (-Complex.I * (freqDot ω x : ℂ)) • mode₁ ω := fun x ↦ by
      rw [g₁.channel_eq_sum_channelMode x ρ, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        simp [mode₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hmode₁ : ∀ ω, (mode₁ ω)ᴴ = mode₁ (-ω) := fun ω ↦ by
      simp [mode₁, Matrix.conjTranspose_mul, Matrix.mul_assoc, g₁.conjTranspose_channelMode hρ ω]
    exact channel_sum_expansion_step g₂
      (neg_mem_iff_of_isSymmetricSpectrum g₁.isSymmetricSpectrum_freqs) hσ hmode₁
  · rw [not_nonempty_iff] at hι
    exact ⟨fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

private noncomputable def pureStateMatrix {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun j i ↦ ψ j * starRingEnd ℂ (ψ i)

private lemma isHermitian_pureStateMatrix {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    (pureStateMatrix ψ).IsHermitian := by ext j i; simp [pureStateMatrix, mul_comm]

private lemma pureStateMatrix_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureStateMatrix (Matrix.toEuclideanLin U ψ) = U * pureStateMatrix ψ * Uᴴ := by
  ext j i
  have hval : ∀ k : ι, (Matrix.toEuclideanLin U ψ) k = ∑ a : ι, U k a * ψ a := fun k ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp only [pureStateMatrix, Matrix.of_apply, hval, map_sum, map_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_eq_trace_pureStateMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ⟪ψ, Matrix.toEuclideanLin M ψ⟫_ℂ = Matrix.trace (pureStateMatrix ψ * M) := by
  have hval : ∀ i : ι, (Matrix.toEuclideanLin M ψ) i = ∑ j : ι, M i j * ψ j := fun i ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  rw [PiLp.inner_apply, Matrix.trace]
  simp only [RCLike.inner_apply, hval, pureStateMatrix, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma foldl_density_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ℕ} [DecidableEq (Fin d → ℝ)] (L : ℕ) (gates : Fin L → EncodingGate ι d)
    (W₀ : Matrix ι ι ℂ) (W : Fin L → Matrix ι ι ℂ) {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.IsHermitian) :
    ∃ mode : (Fin d → ℝ) → Matrix ι ι ℂ, (∀ ω, (mode ω)ᴴ = mode (-ω)) ∧
      ∀ x : Fin d → ℝ,
        let U := Fin.foldl L (fun acc r ↦ W r * (gates r).unitaryMat x * acc) W₀
        U * ρ₀ * Uᴴ =
          ∑ ω ∈ ∑ r : Fin L, (gates r).freqs,
            Complex.exp (-Complex.I * (freqDot ω x : ℂ)) • mode ω := by
  induction L with
  | zero =>
    let σ₀ : Matrix ι ι ℂ := W₀ * ρ₀ * W₀ᴴ
    have hσ₀ : σ₀ᴴ = σ₀ := by simp [σ₀, Matrix.conjTranspose_mul, Matrix.mul_assoc, hρ₀.eq]
    refine ⟨fun ω ↦ if ω = 0 then σ₀ else 0, fun ω ↦ ?_, fun x ↦ ?_⟩
    · by_cases hω : ω = 0
      · subst hω; simp [hσ₀]
      · simp [hω, neg_ne_zero.mpr hω]
    · rw [show (∑ r : Fin 0, (gates r).freqs) = (0 : Finset (Fin d → ℝ)) by simp,
        ← Finset.singleton_zero, Finset.sum_singleton]
      simp [σ₀]
  | succ L ih =>
    obtain ⟨mode_prev, hmode_prev, hexp_prev⟩ :=
      ih (fun r ↦ gates r.castSucc) (fun r ↦ W r.castSucc)
    have hΩ_symm : IsSymmetricSpectrum (∑ r : Fin L, (gates r.castSucc).freqs) :=
      Finset.sum_induction _ IsSymmetricSpectrum (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        (IsSymmetricSpectrum.zero_finset d)
        (fun r _ ↦ (gates r.castSucc).isSymmetricSpectrum_freqs)
    obtain ⟨mode_mid, hmode_mid, hexp_mid⟩ := channel_sum_expansion_step (gates (Fin.last L))
      (neg_mem_iff_of_isSymmetricSpectrum hΩ_symm) hexp_prev hmode_prev
    let Wlast : Matrix ι ι ℂ := W (Fin.last L)
    refine ⟨fun ω ↦ Wlast * mode_mid ω * Wlastᴴ,
      fun ω ↦ by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hmode_mid ω], fun x ↦ ?_⟩
    dsimp only; rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    let Uprev :=
      Fin.foldl L (fun acc r ↦ W r.castSucc * (gates r.castSucc).unitaryMat x * acc) W₀
    have hunit : (Wlast * (gates (Fin.last L)).unitaryMat x * Uprev) * ρ₀ *
        (Wlast * (gates (Fin.last L)).unitaryMat x * Uprev)ᴴ =
        Wlast * (gates (Fin.last L)).channel x (Uprev * ρ₀ * Uprevᴴ) * Wlastᴴ := by
      rw [(gates (Fin.last L)).channel_eq_mul]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change (Wlast * (gates (Fin.last L)).unitaryMat x * Uprev) * ρ₀ *
        (Wlast * (gates (Fin.last L)).unitaryMat x * Uprev)ᴴ = _
    rw [hunit, hexp_mid x, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

private lemma circuit_density_expansion {Θ ι : Type*} [Fintype ι] [DecidableEq ι] {d L : ℕ}
    [DecidableEq (Fin d → ℝ)] (C : QuantumCircuitArchitecture Θ ι d L) (θ : Θ) :
    ∃ mode : (Fin d → ℝ) → Matrix ι ι ℂ, (∀ ω, (mode ω)ᴴ = mode (-ω)) ∧
      ∀ x : Fin d → ℝ,
        C.circuitUnitary θ x * pureStateMatrix C.initialState * (C.circuitUnitary θ x)ᴴ =
          ∑ ω ∈ ∑ r : Fin L, (C.encodingGates r).freqs,
            Complex.exp (-Complex.I * (freqDot ω x : ℂ)) • mode ω := by
  have : Nonempty ι := C.nonempty_index
  obtain ⟨mode, hmode, hexp⟩ := foldl_density_expansion L C.encodingGates
    (C.trainableUnitaries 0 θ : Matrix ι ι ℂ)
    (fun r ↦ (C.trainableUnitaries r.succ θ : Matrix ι ι ℂ))
    (isHermitian_pureStateMatrix C.initialState)
  exact ⟨mode, hmode, fun x ↦ by rw [C.circuitUnitary_def]; exact hexp x⟩

/-- The expectation value of any matrix $M$ on the circuit state $U_\theta(x)|0\rangle$ has
absolute value at most the spectral operator norm $\|M\|_\infty$ for every $x \in \mathbb{R}^d$.
-/
theorem QuantumCircuitArchitecture.abs_expectationValue_le_opNorm {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (M : Matrix ι ι ℂ)
    (θ : Θ) (x : Fin d → ℝ) :
    |QuantumInformation.expectationValue (Matrix.toEuclideanLin M)
      (Matrix.toEuclideanLin (C.circuitUnitary θ x) C.initialState)| ≤ ‖M‖ := by
  let ψ := Matrix.toEuclideanLin (C.circuitUnitary θ x) C.initialState
  have hψ : ‖ψ‖ = 1 := C.norm_circuitState_eq_one θ x
  have hmul : ‖Matrix.toEuclideanLin M ψ‖ ≤ ‖M‖ * ‖ψ‖ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℂ)]
    exact (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) ψ).trans_eq
      (congrArg (· * ‖ψ‖) (Matrix.l2_opNorm_toEuclideanCLM M))
  rw [QuantumInformation.expectationValue_apply]
  calc |(⟪ψ, Matrix.toEuclideanLin M ψ⟫_ℂ).re|
    _ ≤ ‖⟪ψ, Matrix.toEuclideanLin M ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖Matrix.toEuclideanLin M ψ‖ := norm_inner_le_norm ψ _
    _ ≤ ‖ψ‖ * (‖M‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left hmul (norm_nonneg ψ)
    _ = ‖M‖ := by rw [hψ, one_mul, mul_one]

/-- Every PQC prediction $f_\theta(x)$ satisfies $|f_\theta(x)| \le \|M\|_\infty$ across the
input domain $[0, 2\pi)^d$. -/
theorem QuantumCircuitArchitecture.abs_pqcEval_le_opNorm {Θ ι : Type*} [Fintype ι]
    [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) (M : Matrix ι ι ℂ)
    (θ : Θ) (x : InputDomain d) : |C.pqcEval M θ x| ≤ ‖M‖ := by
  rw [C.pqcEval_def]; exact C.abs_expectationValue_le_opNorm M θ x.1

/-- Generalized trigonometric polynomial representation of an $L$-gate data-reuploading PQC: for
every Hermitian observable $M$ and parameter $\theta$, there exist conjugate-symmetric Fourier
coefficients $c_\omega$ on $\Omega(\mathcal{D})$ matching the quantum expectation value across all
$x \in \mathbb{R}^d$ (and hence matching `pqcEval` on $[0, 2\pi)^d$). -/
theorem QuantumCircuitArchitecture.exists_gtp_pqcEval {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (θ : Θ) :
    ∃ c : (Fin d → ℝ) → ℂ, IsConjSymmetricCoeff C.strategy.accessibleFreqs c ∧
      (∀ x : Fin d → ℝ,
        QuantumInformation.expectationValue (Matrix.toEuclideanLin M)
          (Matrix.toEuclideanLin (C.circuitUnitary θ x) C.initialState) =
            complexGtpReal C.strategy.accessibleFreqs c x) ∧
      ∀ x : InputDomain d, C.pqcEval M θ x = complexGtpReal C.strategy.accessibleFreqs c x.1 := by
  classical
  obtain ⟨mode, hmode, hexp⟩ := circuit_density_expansion C θ
  let c : (Fin d → ℝ) → ℂ := fun ω ↦ Matrix.trace (mode ω * M)
  have hc : IsConjSymmetricCoeff C.strategy.accessibleFreqs c :=
    isConjSymmetricCoeff_trace_mul C.strategy.accessibleFreqs hmode hM
  have hEval : ∀ x : Fin d → ℝ,
      QuantumInformation.expectationValue (Matrix.toEuclideanLin M)
        (Matrix.toEuclideanLin (C.circuitUnitary θ x) C.initialState) =
          complexGtpReal C.strategy.accessibleFreqs c x := fun x ↦ by
    rw [QuantumInformation.expectationValue_apply, inner_toEuclideanLin_eq_trace_pureStateMatrix,
      pureStateMatrix_toEuclideanLin, hexp x, ← C.accessibleFreqs_strategy, Finset.sum_mul,
      Matrix.trace_sum, complexGtpReal_apply]
    congr 1; exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_comm]
  exact ⟨c, hc, hEval, fun x ↦ (congrFun (C.pqcEval_def M θ) x).trans (hEval x.1)⟩

/-- Inclusion $\mathcal{F}_{\Theta, \mathcal{D}, M} \subseteq \mathcal{F}_{\Omega(\mathcal{D})}^B$
for any PQC architecture and Hermitian observable $M$ with $\|M\|_\infty \le B$. -/
theorem QuantumCircuitArchitecture.pqcFunctionClass_subset_supBoundedGtpClass {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L)
    (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ} (hMB : ‖M‖ ≤ B) :
    C.pqcFunctionClass Θset M ⊆ supBoundedGtpClass C.strategy.accessibleFreqs B := by
  intro f hf
  obtain ⟨θ, _, rfl⟩ := C.mem_pqcFunctionClass_iff.mp hf
  obtain ⟨c, hc, _, hpqc⟩ := C.exists_gtp_pqcEval hM θ
  exact mem_supBoundedGtpClass_iff.mpr
    ⟨fun x ↦ (C.abs_pqcEval_le_opNorm M θ x).trans hMB, c, hc, hpqc⟩

/-! ### Parseval Orthogonality on Integer Spectra and Strengthened Bohr Coefficient Bounds -/

private lemma measurableSet_inputCube (d : ℕ) : MeasurableSet (inputCube d) := by
  rw [inputCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_inputCube_lt_top (d : ℕ) : volume (inputCube d) < ⊤ := by
  rw [inputCube_def, Real.volume_pi_Ico]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := integrable_finset_sum_complex μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegrable_finset_sum_complex {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfj := hf j (Finset.mem_insert_self j s)
    have hfs := intervalIntegrable_finset_sum_complex s
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hfj hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_inputCube_prod_complex {d : ℕ} (g : Fin d → ℝ → ℂ) :
    (∫ x in inputCube d, ∏ i : Fin d, g i (x i)) =
      ∏ i : Fin d, ∫ t in Set.Ico 0 (2 * Real.pi), g i t := by
  have hind : ∀ x : Fin d → ℝ, (inputCube d).indicator (fun y ↦ ∏ i : Fin d, g i (y i)) x =
      ∏ i : Fin d, (Set.Ico 0 (2 * Real.pi)).indicator (g i) (x i) := fun x ↦ by
    by_cases hx : x ∈ inputCube d
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (mem_inputCube_iff.mp hx i) (g i)).symm
    · rw [Set.indicator_of_notMem hx]
      have ⟨i₀, hi₀⟩ : ∃ i : Fin d, x i ∉ Set.Ico 0 (2 * Real.pi) := by
        by_contra hall; push Not at hall; exact hx (mem_inputCube_iff.mpr hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ (g i₀))).symm
  rw [← MeasureTheory.integral_indicator (measurableSet_inputCube d)]
  simp_rw [hind]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ MeasureTheory.integral_indicator measurableSet_Ico

private lemma setIntegral_Ico_exp_int (m : ℤ) :
    (∫ t in Set.Ico (0 : ℝ) (2 * Real.pi),
      Complex.exp ((-Complex.I * (m : ℂ)) * (t : ℂ))) =
        if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have ha : (-Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hexp : Complex.exp ((-Complex.I * (m : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (-Complex.I * (m : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
        ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [integral_exp_mul_complex ha, hexp]; simp

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrableOn_inputCube_exp {d : ℕ} (α : Fin d → ℝ) :
    IntegrableOn (fun x : Fin d → ℝ ↦ Complex.exp (-Complex.I * (freqDot α x : ℂ)))
      (inputCube d) := by
  have hfreq : Continuous (fun x : Fin d → ℝ ↦ freqDot α x) := by
    rw [show (fun x : Fin d → ℝ ↦ freqDot α x) = ∑ i : Fin d, fun x ↦ α i * x i by
      ext x; simp [freqDot_def]]
    exact Finset.sum_induction _ Continuous (fun _ _ h₁ h₂ ↦ h₁.add h₂) continuous_zero
      fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hcont : Continuous (fun x : Fin d → ℝ ↦ Complex.exp (-Complex.I * (freqDot α x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hfreq))
  exact Measure.integrableOn_of_bounded (volume_inputCube_lt_top d).ne hcont.aestronglyMeasurable
    (M := (1 : ℝ)) (Filter.Eventually.of_forall fun x ↦ (norm_exp_neg_I_mul_ofReal _).le)

/-- Parseval identity on $[0, 2\pi)^d$: for any integer frequency spectrum $\Omega \subseteq
\mathbb{Z}^d$, $(2\pi)^{-d} \int_{[0, 2\pi)^d} |f(x)|^2 \,\mathrm{d}x = \sum_{\omega \in \Omega}
|c_\omega|^2$. -/
theorem setIntegral_inputCube_complexGtp_normSq {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hInt : IsIntegerSpectrum Ω) (c : (Fin d → ℝ) → ℂ) :
    (2 * Real.pi)⁻¹ ^ d * ∫ x in inputCube d, ‖complexGtp Ω c x‖ ^ 2 =
      ∑ ω ∈ Ω, ‖c ω‖ ^ 2 := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpoint : ∀ x : Fin d → ℝ, ((‖complexGtp Ω c x‖ ^ 2 : ℝ) : ℂ) =
      ∑ ν ∈ Ω, ∑ ω ∈ Ω,
        (starRingEnd ℂ (c ν) * c ω) * Complex.exp (-Complex.I * (freqDot (ω - ν) x : ℂ)) := by
    intro x
    have hmul : ((‖complexGtp Ω c x‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (complexGtp Ω c x) * complexGtp Ω c x := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, complexGtp_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, show starRingEnd ℂ (-Complex.I * (freqDot ν x : ℂ)) =
      Complex.I * (freqDot ν x : ℂ) by simp [Complex.conj_ofReal]]
    have hexp : Complex.exp (Complex.I * (freqDot ν x : ℂ)) *
        Complex.exp (-Complex.I * (freqDot ω x : ℂ)) =
          Complex.exp (-Complex.I * (freqDot (ω - ν) x : ℂ)) := by
      rw [← Complex.exp_add, sub_eq_add_neg, freqDot_add_left, freqDot_neg_left]
      congr 1; push_cast; ring
    rw [mul_mul_mul_comm, hexp]
  have horth : ∀ ν ∈ Ω, ∀ ω ∈ Ω,
      (∫ x in inputCube d, Complex.exp (-Complex.I * (freqDot (ω - ν) x : ℂ))) =
        if ω = ν then ((2 * Real.pi : ℂ) ^ d) else 0 := fun ν hν ω hω ↦ by
    let g : Fin d → ℝ → ℂ :=
      fun i t ↦ Complex.exp ((-Complex.I * ((ω i - ν i : ℝ) : ℂ)) * (t : ℂ))
    have hprod : ∀ x : Fin d → ℝ,
        Complex.exp (-Complex.I * (freqDot (ω - ν) x : ℂ)) = ∏ i : Fin d, g i (x i) := fun x ↦ by
      simp only [g, ← Complex.exp_sum, freqDot_def]; congr 1; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.sub_apply]; ring
    simp_rw [hprod]; rw [setIntegral_inputCube_prod_complex g]
    by_cases hEq : ω = ν
    · subst hEq
      have h1 : (∫ _ in Set.Ico (0 : ℝ) (2 * Real.pi), (1 : ℂ)) = (2 * Real.pi : ℂ) := by
        simpa using setIntegral_Ico_exp_int 0
      simp [g, h1]
    · simp only [hEq, ↓reduceIte]
      have ⟨i₀, hi₀⟩ : ∃ i : Fin d, ω i ≠ ν i := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      obtain ⟨k₁, hk₁⟩ := isIntegerSpectrum_iff.mp hInt ω hω i₀
      obtain ⟨k₂, hk₂⟩ := isIntegerSpectrum_iff.mp hInt ν hν i₀
      have hk_ne : k₁ - k₂ ≠ 0 := fun hsub ↦ hi₀ (by rw [hk₁, hk₂, sub_eq_zero.mp hsub])
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp only [g, show ((ω i₀ - ν i₀ : ℝ) : ℂ) = ((k₁ - k₂ : ℤ) : ℂ) by
        rw [hk₁, hk₂]; push_cast; ring, setIntegral_Ico_exp_int (k₁ - k₂), hk_ne, ↓reduceIte]
  have hInt_complex : (∫ x in inputCube d, ((‖complexGtp Ω c x‖ ^ 2 : ℝ) : ℂ)) =
      ((2 * Real.pi : ℂ) ^ d) * ∑ ω ∈ Ω, (‖c ω‖ ^ 2 : ℂ) := by
    simp_rw [hpoint]
    rw [integral_finset_sum_complex _ Ω fun ν _ ↦ integrable_finset_sum_complex _ Ω fun ω _ ↦
      (integrableOn_inputCube_exp (ω - ν)).const_mul _]
    have hinner : ∀ ν ∈ Ω, (∫ x in inputCube d, ∑ ω ∈ Ω,
        (starRingEnd ℂ (c ν) * c ω) * Complex.exp (-Complex.I * (freqDot (ω - ν) x : ℂ))) =
          (‖c ν‖ ^ 2 : ℂ) * ((2 * Real.pi : ℂ) ^ d) := fun ν hν ↦ by
      rw [integral_finset_sum_complex _ Ω fun ω _ ↦
        (integrableOn_inputCube_exp (ω - ν)).const_mul _]
      have hterm : ∀ ω ∈ Ω, (∫ x in inputCube d,
          (starRingEnd ℂ (c ν) * c ω) * Complex.exp (-Complex.I * (freqDot (ω - ν) x : ℂ))) =
            if ω = ν then (‖c ν‖ ^ 2 : ℂ) * ((2 * Real.pi : ℂ) ^ d) else 0 := fun ω hω ↦ by
        rw [MeasureTheory.integral_const_mul, horth ν hν ω hω]
        split_ifs with hEq
        · subst hEq
          rw [mul_comm (starRingEnd ℂ (c ω)) (c ω), Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Ω ν]; simp [hν]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, mul_comm]
  have hInt_real :
      ∫ x in inputCube d, ‖complexGtp Ω c x‖ ^ 2 = (2 * Real.pi) ^ d * ∑ ω ∈ Ω, ‖c ω‖ ^ 2 := by
    apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
    simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sum] using hInt_complex
  rw [hInt_real, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpi_pos.ne', one_pow, one_mul]

/-- Relation between the real cosine-sine coefficient $\ell^2$-norm and the half-spectrum complex
coefficient norm under conjugate symmetry. -/
theorem gtpCoeffL2Norm_eq_two_mul_sqrt {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {c : (Fin d → ℝ) → ℂ} (hc : IsConjSymmetricCoeff Ω c) :
    gtpCoeffL2Norm Ωpos (2 * (c 0).re) (fun ω ↦ 2 * (c ω).re) (fun ω ↦ 2 * (c ω).im) =
      2 * √(‖c 0‖ ^ 2 + ∑ ω ∈ Ωpos, ‖c ω‖ ^ 2) := by
  have hc0_im : (c 0).im = 0 := by
    have h0 := isConjSymmetricCoeff_iff.mp hc 0 hHalf.isSymmetricSpectrum.zero_mem
    rw [neg_zero] at h0; exact Complex.conj_eq_iff_im.mp h0.symm
  have hc0_sq : (2 * (c 0).re) ^ 2 = 4 * ‖c 0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc0_im]; ring
  have hcω_sq : ∀ ω : Fin d → ℝ, (2 * (c ω).re) ^ 2 + (2 * (c ω).im) ^ 2 = 4 * ‖c ω‖ ^ 2 :=
    fun ω ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [gtpCoeffL2Norm_apply, hc0_sq]
  simp_rw [hcω_sq, ← Finset.mul_sum, ← mul_add]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Upper bound $2 \sqrt{\|c_0\|^2 + \sum_{\omega \in \Omega_+} \|c_\omega\|^2} \le
2 \sqrt{\sum_{\omega \in \Omega} \|c_\omega\|^2}$ over any half-spectrum. -/
theorem gtpCoeffL2Norm_le_two_mul_sqrt_sum {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (c : (Fin d → ℝ) → ℂ) :
    2 * √(‖c 0‖ ^ 2 + ∑ ω ∈ Ωpos, ‖c ω‖ ^ 2) ≤ 2 * √(∑ ω ∈ Ω, ‖c ω‖ ^ 2) := by
  classical
  obtain ⟨h0, h0not, hsub, _, _⟩ := isHalfSpectrum_iff.mp hHalf
  have hsum : ‖c 0‖ ^ 2 + ∑ ω ∈ Ωpos, ‖c ω‖ ^ 2 ≤ ∑ ω ∈ Ω, ‖c ω‖ ^ 2 := by
    rw [← Finset.sum_insert (f := fun ω ↦ ‖c ω‖ ^ 2) h0not]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨h0, hsub⟩)
      fun _ _ _ ↦ sq_nonneg _
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by norm_num)

/-- Parseval representation of $2 \sqrt{\sum_{\omega \in \Omega} |c_\omega|^2}$ in terms of the
$L^2([0, 2\pi)^d)$ norm of a real-valued GTP on an integer spectrum. -/
theorem two_mul_sqrt_sum_norm_sq_eq {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    (hSymm : IsSymmetricSpectrum Ω) (hInt : IsIntegerSpectrum Ω) {c : (Fin d → ℝ) → ℂ}
    (hc : IsConjSymmetricCoeff Ω c) :
    2 * √(∑ ω ∈ Ω, ‖c ω‖ ^ 2) =
      (2 / √((2 * Real.pi) ^ d)) * √(∫ x in inputCube d, |complexGtpReal Ω c x| ^ 2) := by
  have hnorm_eq : ∀ x : Fin d → ℝ, ‖complexGtp Ω c x‖ ^ 2 = |complexGtpReal Ω c x| ^ 2 :=
    fun x ↦ by rw [← ofReal_complexGtpReal hSymm hc x, Complex.norm_real, Real.norm_eq_abs]
  rw [← setIntegral_inputCube_complexGtp_normSq hInt c]
  simp_rw [hnorm_eq]
  rw [Real.sqrt_mul (by positivity), inv_pow, Real.sqrt_inv, div_eq_mul_inv, mul_assoc]

/-- Integer-spectrum Parseval bound on the real Fourier coefficient $\ell^2$-norm: when
$\Omega \subseteq \mathbb{Z}^d$ and $|f(x)| \le B$ on $[0, 2\pi)^d$, the real coefficient vector
has Euclidean norm at most $2B$. -/
theorem gtpCoeffL2Norm_le_two_mul_of_isIntegerSpectrum {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (hInt : IsIntegerSpectrum Ω) {c : (Fin d → ℝ) → ℂ}
    (hc : IsConjSymmetricCoeff Ω c) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ x ∈ inputCube d, |complexGtpReal Ω c x| ≤ B) :
    gtpCoeffL2Norm Ωpos (2 * (c 0).re) (fun ω ↦ 2 * (c ω).re) (fun ω ↦ 2 * (c ω).im) ≤
      2 * B := by
  have h0_int : IsIntegerSpectrum ({0} : Finset (Fin d → ℝ)) :=
    isIntegerSpectrum_iff.mpr fun ω hω _ ↦ ⟨0, by simp [Finset.mem_singleton.mp hω]⟩
  have h1_int : ∫ _ in inputCube d, (1 : ℝ) = (2 * Real.pi) ^ d := by
    have hp := setIntegral_inputCube_complexGtp_normSq h0_int (fun _ ↦ (1 : ℂ))
    simp only [complexGtp_apply, Finset.sum_singleton, one_mul, norm_exp_neg_I_mul_ofReal,
      one_pow, norm_one] at hp
    have hpi_ne : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := by positivity
    rw [inv_pow] at hp; exact ((inv_mul_eq_one₀ hpi_ne).mp hp).symm
  have hInt_le :
      ∫ x in inputCube d, |complexGtpReal Ω c x| ^ 2 ≤ (2 * Real.pi) ^ d * B ^ 2 := by
    calc ∫ x in inputCube d, |complexGtpReal Ω c x| ^ 2
      _ ≤ ∫ _ in inputCube d, B ^ 2 :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrableOn_const (volume_inputCube_lt_top d).ne)
          ((ae_restrict_mem (measurableSet_inputCube d)).mono fun x hx ↦ by
            nlinarith [hbdd x hx, abs_nonneg (complexGtpReal Ω c x)])
      _ = (∫ _ in inputCube d, (1 : ℝ)) * B ^ 2 := by simp [MeasureTheory.integral_const, mul_comm]
      _ = (2 * Real.pi) ^ d * B ^ 2 := by rw [h1_int]
  have hsqrt_pos : 0 < √((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr (by positivity)
  calc gtpCoeffL2Norm Ωpos (2 * (c 0).re) (fun ω ↦ 2 * (c ω).re) (fun ω ↦ 2 * (c ω).im)
    _ = 2 * √(‖c 0‖ ^ 2 + ∑ ω ∈ Ωpos, ‖c ω‖ ^ 2) := gtpCoeffL2Norm_eq_two_mul_sqrt hHalf hc
    _ ≤ 2 * √(∑ ω ∈ Ω, ‖c ω‖ ^ 2) := gtpCoeffL2Norm_le_two_mul_sqrt_sum hHalf c
    _ = (2 / √((2 * Real.pi) ^ d)) * √(∫ x in inputCube d, |complexGtpReal Ω c x| ^ 2) :=
      two_mul_sqrt_sum_norm_sq_eq hHalf.isSymmetricSpectrum hInt hc
    _ ≤ (2 / √((2 * Real.pi) ^ d)) * √((2 * Real.pi) ^ d * B ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hInt_le) (by positivity)
    _ = 2 * B := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB, ← mul_assoc,
        div_mul_cancel₀ 2 hsqrt_pos.ne']

/-- Parseval inclusion $\mathcal{F}_\Omega^B \subseteq \mathcal{H}_\Omega^{2B}$ for integer
frequency spectra $\Omega \subseteq \mathbb{Z}^d$. -/
theorem supBoundedGtpClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum {d : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hInt : IsIntegerSpectrum Ω)
    {B : ℝ} (hB : 0 ≤ B) :
    supBoundedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos (2 * B) := by
  intro f hf
  obtain ⟨hbdd, c, hc, hfEq⟩ := mem_supBoundedGtpClass_iff.mp hf
  rw [l2BoundedGtpClass_def]
  exact ⟨2 * (c 0).re, fun ω ↦ 2 * (c ω).re, fun ω ↦ 2 * (c ω).im,
    gtpCoeffL2Norm_le_two_mul_of_isIntegerSpectrum hHalf hInt hc hB
      (fun x hx ↦ by simpa [hfEq ⟨x, hx⟩] using hbdd ⟨x, hx⟩),
    fun x ↦ (hfEq x).trans (complexGtpReal_eq_realGtp hHalf hc x.1)⟩

/-- Inclusion $\tilde{\mathcal{F}}_\Omega^B \subseteq \mathcal{H}_\Omega^{2\sqrt{|\Omega|}B}$ from
the strengthened GTP class into the $\ell^2$-bounded coefficient class for arbitrary (not
necessarily integer) symmetric spectra. -/
theorem strengthenedGtpClass_subset_l2BoundedGtpClass {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) {B : ℝ} (hB : 0 ≤ B) :
    strengthenedGtpClass Ω B ⊆ l2BoundedGtpClass Ωpos (2 * √(Ω.card : ℝ) * B) := by
  intro f hf
  obtain ⟨_, c, hc, hcB, hfEq⟩ := mem_strengthenedGtpClass_iff.mp hf
  have hsum : ∑ ω ∈ Ω, ‖c ω‖ ^ 2 ≤ (Ω.card : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun ω hω ↦ by
      nlinarith [hcB ω hω, norm_nonneg (c ω)]).trans_eq (by simp)
  have hl2 : gtpCoeffL2Norm Ωpos (2 * (c 0).re) (fun ω ↦ 2 * (c ω).re) (fun ω ↦ 2 * (c ω).im) ≤
      2 * √(Ω.card : ℝ) * B :=
    calc gtpCoeffL2Norm Ωpos (2 * (c 0).re) (fun ω ↦ 2 * (c ω).re) (fun ω ↦ 2 * (c ω).im)
      _ = 2 * √(‖c 0‖ ^ 2 + ∑ ω ∈ Ωpos, ‖c ω‖ ^ 2) := gtpCoeffL2Norm_eq_two_mul_sqrt hHalf hc
      _ ≤ 2 * √(∑ ω ∈ Ω, ‖c ω‖ ^ 2) := gtpCoeffL2Norm_le_two_mul_sqrt_sum hHalf c
      _ ≤ 2 * √((Ω.card : ℝ) * B ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by norm_num)
      _ = 2 * √(Ω.card : ℝ) * B := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB, mul_assoc]
  rw [l2BoundedGtpClass_def]
  exact ⟨2 * (c 0).re, fun ω ↦ 2 * (c ω).re, fun ω ↦ 2 * (c ω).im, hl2,
    fun x ↦ (hfEq x).trans (complexGtpReal_eq_realGtp hHalf hc x.1)⟩

private lemma exists_separating_direction {d : ℕ} (S : Finset (Fin d → ℝ))
    (hS : ∀ u ∈ S, u ≠ 0) : ∃ v : Fin d → ℝ, ∀ u ∈ S, freqDot u v ≠ 0 := by
  classical
  induction d with
  | zero => exact ⟨0, fun u hu ↦ False.elim (hS u hu (Subsingleton.elim u 0))⟩
  | succ d ih =>
    let initVec : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun u i ↦ u i.castSucc
    let S₀ : Finset (Fin (d + 1) → ℝ) := S.filter (fun u ↦ u (Fin.last d) = 0)
    have hS₀ : ∀ w ∈ S₀.image initVec, w ≠ 0 := fun w hw hzero ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨huS, hulast⟩ := Finset.mem_filter.mp hu
      exact hS u huS (funext (Fin.lastCases hulast fun i ↦ congrFun hzero i))
    obtain ⟨v', hv'⟩ := ih (S₀.image initVec) hS₀
    let bad : Finset ℝ := (S.filter (fun u ↦ u (Fin.last d) ≠ 0)).image
      (fun u ↦ -freqDot (initVec u) v' / u (Fin.last d))
    let t : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 0
    have ht_notMem : t ∉ bad := fun ht ↦ by
      have hne : bad.Nonempty := ⟨t, ht⟩
      have hEq : t = bad.max' hne + 1 := by simp only [t, hne, ↓reduceDIte]
      linarith [Finset.le_max' bad t ht]
    refine ⟨Fin.snoc v' t, fun u hu hdot ↦ ?_⟩
    have hsplit : freqDot u (Fin.snoc v' t) = freqDot (initVec u) v' + u (Fin.last d) * t := by
      rw [freqDot_def, Fin.sum_univ_castSucc]; simp [initVec, freqDot_def]
    rw [hsplit] at hdot
    by_cases hlast : u (Fin.last d) = 0
    · rw [hlast, zero_mul, add_zero] at hdot
      exact hv' (initVec u)
        (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hlast⟩, rfl⟩) hdot
    · exact ht_notMem (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hlast⟩,
        ((eq_div_iff hlast).mpr (by linarith)).symm⟩)

/-- Bohr ergodic line-mean bound: if a complex generalized trigonometric polynomial satisfies
$|f(x)| \le B$ for every $x \in \mathbb{R}^d$, then every Fourier coefficient $c_{\omega_0}$
($\omega_0 \in \Omega$) satisfies $|c_{\omega_0}| \le B$. -/
theorem norm_coeff_le_of_forall_norm_complexGtp_le {d : ℕ} {Ω : Finset (Fin d → ℝ)}
    {c : (Fin d → ℝ) → ℂ} {B : ℝ} (hbound : ∀ x : Fin d → ℝ, ‖complexGtp Ω c x‖ ≤ B)
    {ω₀ : Fin d → ℝ} (hω₀ : ω₀ ∈ Ω) : ‖c ω₀‖ ≤ B := by
  classical
  let S : Finset (Fin d → ℝ) := (Ω.erase ω₀).image (fun ω ↦ ω - ω₀)
  obtain ⟨v, hv⟩ := exists_separating_direction S fun u hu ↦ by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hu
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hω).1
  have hv_ne : ∀ ω ∈ Ω.erase ω₀, freqDot (ω - ω₀) v ≠ 0 := fun ω hω ↦
    hv (ω - ω₀) (Finset.mem_image.mpr ⟨ω, hω, rfl⟩)
  let φ : ℝ → ℂ := fun t ↦
    complexGtp Ω c (t • v) * Complex.exp (Complex.I * ((freqDot ω₀ v * t : ℝ) : ℂ))
  have hφ_norm : ∀ t : ℝ, ‖φ t‖ ≤ B := fun t ↦ by
    simp only [φ, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hbound (t • v)
  have hφ_expand : ∀ t : ℝ,
      φ t = ∑ ω ∈ Ω, c ω * Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * (t : ℂ)) :=
    fun t ↦ by
      simp only [φ, complexGtp_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]; congr 2
      rw [freqDot_comm ω (t • v), freqDot_smul_left, freqDot_comm v ω, sub_eq_add_neg,
        freqDot_add_left, freqDot_neg_left]; push_cast; ring
  let Cerr : ℝ := ∑ ω ∈ Ω.erase ω₀, ‖c ω‖ / |freqDot (ω - ω₀) v|
  have hCerr_nonneg : 0 ≤ Cerr :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hT_bound : ∀ T : ℝ, 0 < T → ‖c ω₀‖ ≤ B + Cerr * T⁻¹ := fun T hT ↦ by
    let avg : ℂ := ((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, φ t
    have h2T_norm : ‖(((2 * T : ℝ) : ℂ))⁻¹‖ = (2 * T)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have havg_norm : ‖avg‖ ≤ B := by
      simp only [avg]; rw [norm_mul, h2T_norm]
      have hint_le : ‖∫ t in (-T)..T, φ t‖ ≤ B * (2 * T) := by
        simpa [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * T)] using
          (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hφ_norm t :
            ‖∫ t in (-T)..T, φ t‖ ≤ B * |T - -T|)
      exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by field_simp [hT.ne'])
    have havg_eq : avg - c ω₀ = ((2 * T : ℝ) : ℂ)⁻¹ * ∑ ω ∈ Ω.erase ω₀, c ω *
        ∫ t in (-T)..T, Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * (t : ℂ)) := by
      simp only [avg]; simp_rw [hφ_expand]
      have hint_each : ∀ ω ∈ Ω, IntervalIntegrable
          (fun t : ℝ ↦ c ω * Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * (t : ℂ)))
          volume (-T) T := fun ω _ ↦
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable (-T) T
      rw [intervalIntegral_finset_sum_complex Ω hint_each, ← Finset.add_sum_erase _ _ hω₀]
      simp only [intervalIntegral.integral_const_mul]
      have h0 : ∫ t in (-T)..T,
          Complex.exp ((-Complex.I * (freqDot (ω₀ - ω₀) v : ℂ)) * (t : ℂ)) =
            ((2 * T : ℝ) : ℂ) := by
        simp only [sub_self, freqDot_zero_left, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
        push_cast; ring
      have h2T_ne : ((2 * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [h0, mul_add, ← mul_assoc, mul_comm (((2 * T : ℝ) : ℂ)⁻¹) (c ω₀), mul_assoc,
        inv_mul_cancel₀ h2T_ne, mul_one, add_sub_cancel_left]
    have herr_norm : ‖avg - c ω₀‖ ≤ Cerr * T⁻¹ := by
      rw [havg_eq, norm_mul, h2T_norm]
      have hsum_le : ‖∑ ω ∈ Ω.erase ω₀, c ω * ∫ t in (-T)..T,
          Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * (t : ℂ))‖ ≤
            ∑ ω ∈ Ω.erase ω₀, 2 * (‖c ω‖ / |freqDot (ω - ω₀) v|) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω hω ↦ ?_)
        have ha : (-Complex.I * (freqDot (ω - ω₀) v : ℂ)) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (hv_ne ω hω))
        rw [integral_exp_mul_complex ha, norm_mul, norm_div]
        have ha_norm : ‖-Complex.I * (freqDot (ω - ω₀) v : ℂ)‖ = |freqDot (ω - ω₀) v| := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnum : ‖Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * (T : ℂ)) -
            Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
          have hn (s : ℝ) :
              ‖Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * (s : ℂ))‖ = 1 := by
            simpa [mul_assoc, Complex.ofReal_mul] using
              norm_exp_neg_I_mul_ofReal (freqDot (ω - ω₀) v * s)
          linarith [norm_sub_le (Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * (T : ℂ)))
            (Complex.exp ((-Complex.I * (freqDot (ω - ω₀) v : ℂ)) * ((-T : ℝ) : ℂ))),
            hn T, hn (-T)]
        rw [ha_norm]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg _))
          (norm_nonneg _)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (by rw [← Finset.mul_sum]; change (2 * T)⁻¹ * (2 * Cerr) = Cerr * T⁻¹; field_simp [hT.ne'])
    have htri : ‖c ω₀‖ ≤ ‖avg‖ + ‖avg - c ω₀‖ := by simpa using norm_sub_le avg (avg - c ω₀)
    linarith
  by_contra hgt; push Not at hgt
  let ε : ℝ := ‖c ω₀‖ - B
  have hε : 0 < ε := sub_pos.mpr hgt
  let T : ℝ := (Cerr + 1) / ε
  have hle := hT_bound T (div_pos (by linarith) hε)
  have hprod : Cerr * T⁻¹ < ε := by
    rw [show Cerr * T⁻¹ = Cerr * ε / (Cerr + 1) by simp only [T, inv_div]; ring,
      div_lt_iff₀ (by linarith)]
    linarith
  linarith

/-- Unconditional strengthened PQC-to-GTP inclusion $\mathcal{F}_{\Theta, \mathcal{D}, M}
\subseteq \tilde{\mathcal{F}}_{\Omega(\mathcal{D})}^B$ for every PQC architecture and Hermitian
observable $M$ satisfying $\|M\|_\infty \le B$. -/
theorem QuantumCircuitArchitecture.pqcFunctionClass_subset_strengthenedGtpClass {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L)
    (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ} (hMB : ‖M‖ ≤ B) :
    C.pqcFunctionClass Θset M ⊆ strengthenedGtpClass C.strategy.accessibleFreqs B := by
  have : Nonempty ι := C.nonempty_index
  have hSymm := C.strategy.isSymmetricSpectrum_accessibleFreqs
  intro f hf
  obtain ⟨θ, _, rfl⟩ := C.mem_pqcFunctionClass_iff.mp hf
  obtain ⟨c, hc, hEval, hpqc⟩ := C.exists_gtp_pqcEval hM θ
  have hnorm_all : ∀ x : Fin d → ℝ, ‖complexGtp C.strategy.accessibleFreqs c x‖ ≤ B := fun x ↦ by
    rw [← ofReal_complexGtpReal hSymm hc x, Complex.norm_real, Real.norm_eq_abs, ← hEval x]
    exact (C.abs_expectationValue_le_opNorm M θ x).trans hMB
  exact mem_strengthenedGtpClass_iff.mpr
    ⟨fun x ↦ (C.abs_pqcEval_le_opNorm M θ x).trans hMB, c, hc,
      fun _ hω ↦ norm_coeff_le_of_forall_norm_complexGtp_le hnorm_all hω, hpqc⟩

/-- Unconditional general-spectrum PQC inclusion $\mathcal{F}_{\Theta, \mathcal{D}, M} \subseteq
\mathcal{H}_{\Omega(\mathcal{D})}^{2 \sqrt{|\Omega(\mathcal{D})|} B}$ valid for arbitrary
(integer or non-integer) encoding spectra. -/
theorem QuantumCircuitArchitecture.pqcFunctionClass_subset_l2BoundedGtpClass {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] {d L : ℕ} (C : QuantumCircuitArchitecture Θ ι d L)
    (Θset : Set Θ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ} (hMB : ‖M‖ ≤ B)
    {Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum C.strategy.accessibleFreqs Ωpos) :
    C.pqcFunctionClass Θset M ⊆
      l2BoundedGtpClass Ωpos (2 * √(C.strategy.accessibleFreqs.card : ℝ) * B) :=
  (C.pqcFunctionClass_subset_strengthenedGtpClass Θset hM hMB).trans
    (strengthenedGtpClass_subset_l2BoundedGtpClass hHalf ((norm_nonneg M).trans hMB))

/-- Integer-spectrum PQC inclusion $\mathcal{F}_{\Theta, \mathcal{D}, M} \subseteq
\mathcal{H}_{\Omega(\mathcal{D})}^{2B}$ when $\Omega(\mathcal{D}) \subseteq \mathbb{Z}^d$. -/
theorem QuantumCircuitArchitecture.pqcFunctionClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum
    {Θ ι : Type*} [Fintype ι] [DecidableEq ι] {d L : ℕ}
    (C : QuantumCircuitArchitecture Θ ι d L) (Θset : Set Θ) {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) {B : ℝ} (hMB : ‖M‖ ≤ B) {Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum C.strategy.accessibleFreqs Ωpos)
    (hInt : IsIntegerSpectrum C.strategy.accessibleFreqs) :
    C.pqcFunctionClass Θset M ⊆ l2BoundedGtpClass Ωpos (2 * B) :=
  (C.pqcFunctionClass_subset_supBoundedGtpClass Θset hM hMB).trans
    (supBoundedGtpClass_subset_l2BoundedGtpClass_of_isIntegerSpectrum hHalf hInt
      ((norm_nonneg M).trans hMB))

end Papers.arxiv_2106_03880
