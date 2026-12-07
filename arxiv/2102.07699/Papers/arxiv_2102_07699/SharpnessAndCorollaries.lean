module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.Defs
public import Papers.arxiv_2102_07699.PotentialAndCumulants
public import Papers.arxiv_2102_07699.SectorPoisson
public import Papers.arxiv_2102_07699.MellinBounds
public import PaperLib.Analysis.Polynomial.Obrechkoff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Variance Lower Bounds, Quantitative CLT, and Littlewood--Offord Bound

This module assembles the unconditional main theorems of Michelen and Sahasrabudhe
(`arXiv:2102.07699`, *Discrete Analysis* 2022:13) under standard Lean axioms:

1. Unconditional variance–potential comparison (`lem_Var_and_phi`) and quantitative zero-free
   sector central limit theorem (`zero_free_sector_clt`).
2. Specialization of Obrechkoff's sector root bound (`thm_Os_thm`).
3. Sharper quantitative variance lower bound `thm_Var_lower_bound_sharper`, uniform variance
   lower bound `thm_Var_lower_bound`, and resolution of the linear-variance conjecture
   `conj_lin_var`.
4. Quantitative Gaussian flux bound (`cor_Gauss_flux`) and Littlewood--Offord point-concentration
   bound (`cor_LwO`).

## Main declarations

* `Papers.arxiv_2102_07699.variance_pos_of_pos_endpoints` — strict positivity of variance for
  bounded random variables supported at both endpoints $0$ and $n \geq 1$.
* `Papers.arxiv_2102_07699.lem_Var_and_phi` — unconditional lower bound
  $\mathrm{Var}(X) \geq c \gamma^{-2} \varphi_\gamma(1)$.
* `Papers.arxiv_2102_07699.zero_free_sector_clt` — unconditional quantitative Berry--Esseen CLT
  for random variables with zero-free generating polynomial in $S(\delta)$.
* `Papers.arxiv_2102_07699.thm_Os_thm` — Obrechkoff sector root-count bound for non-negative
  coefficient polynomials.
* `Papers.arxiv_2102_07699.thm_Var_lower_bound_sharper` — sharper variance lower bound
  $\mathrm{Var}(X) \geq c \max\{\varepsilon, \delta\} \delta^{-1} R^{-2\pi/\delta} n$.
* `Papers.arxiv_2102_07699.thm_Var_lower_bound` — main variance lower bound
  $\mathrm{Var}(X) \geq c R^{-2\pi/\delta} n$.
* `Papers.arxiv_2102_07699.conj_lin_var` — linear variance bound $\mathrm{Var}(X) \geq
  c_{R,\delta} n$ for fixed $\delta > 0$ and $R \geq 1$.
* `Papers.arxiv_2102_07699.cor_Gauss_flux` — quantitative Gaussian flux bound
  $|\mathbb{P}(X^* \leq t) - \Phi(t)| \leq c \delta^{-1} R^{\pi/\delta} n^{-1/2}$.
* `Papers.arxiv_2102_07699.cor_LwO` — Littlewood--Offord point-concentration bound
  $\mathbb{P}(X = y) \leq c \delta^{-1} R^{\pi/\delta} n^{-1/2}$.

## Source correspondence

Formalizes Lemma 6 (Section 3), Theorems 24 and 25 (Section 7), and Conjecture 1, Theorem 2,
Corollary 3, and Corollary 4 (Section 1.1) of Michelen and Sahasrabudhe, *Anti-concentration of
random variables from zero-free regions*, `arXiv:2102.07699` (*Discrete Analysis* 2022:13,
`DOI: 10.19086/da.38590`).

## Formalization notes

See also `README.md` (`## Formalization Notes`): Corollaries 3 and 4 (`michelen2022.tex:235, 254`)
include the explicit non-degeneracy guard `1 ≤ n` (`cor_Gauss_flux`, `cor_LwO`) to exclude the
degenerate $n = 0$ case where $\mathrm{Var}(X) = 0$ and $n^{-1/2}$ divides by zero.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Unconditional Variance–Potential Comparison, Sector CLT, and Obrechkoff Bound -/

/-- Positivity of the variance of any bounded random variable $X \in \{0, \ldots, n\}$
($n \geq 1$) with $\mathbb{P}(X = 0) > 0$ and $\mathbb{P}(X = n) > 0$. -/
theorem variance_pos_of_pos_endpoints {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n)
    (hp0 : 0 < μ.real {ω : Ω | X ω = 0}) (hpn : 0 < μ.real {ω : Ω | X ω = n}) :
    0 < ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  set Y : Ω → ℝ := fun ω ↦ (X ω : ℝ)
  have hY_meas : Measurable Y := Measurable.of_discrete.comp hX
  have hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ (n : ℝ) := by
    filter_upwards [hsupp] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr hω
  have hmem : MeasureTheory.MemLp Y 2 μ :=
    MeasureTheory.MemLp.of_bound hY_meas.aestronglyMeasurable (n : ℝ) hY_bdd
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable]
  set m : ℝ := ∫ ω : Ω, Y ω ∂μ
  have hsq_int : Integrable (fun ω : Ω ↦ (Y ω - m) ^ 2) μ :=
    (hmem.sub (MeasureTheory.memLp_const m)).integrable_sq
  have hset_lower : ∀ (k : ℕ) (S : Set Ω), MeasurableSet S →
      (∀ ω ∈ S, Y ω = (k : ℝ)) → ((k : ℝ) - m) ^ 2 * μ.real S ≤ ∫ ω : Ω, (Y ω - m) ^ 2 ∂μ :=
    fun k S hS hSk ↦ calc
      ((k : ℝ) - m) ^ 2 * μ.real S = ∫ _ in S, ((k : ℝ) - m) ^ 2 ∂μ := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ ω in S, (Y ω - m) ^ 2 ∂μ :=
          MeasureTheory.setIntegral_congr_fun hS fun ω hω ↦ by rw [hSk ω hω]
      _ ≤ ∫ ω : Ω, (Y ω - m) ^ 2 ∂μ :=
          MeasureTheory.setIntegral_le_integral hsq_int
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  by_cases hm0 : m = 0
  · have hge := hset_lower n {ω : Ω | X ω = n} (hX (measurableSet_singleton n))
      (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω; simp [Y, hω])
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < ((n : ℝ) - m) ^ 2 * μ.real {ω : Ω | X ω = n} := by
      rw [hm0, sub_zero]; exact mul_pos (sq_pos_of_pos hn_pos) hpn
    exact lt_of_lt_of_le hpos hge
  · have hge := hset_lower 0 {ω : Ω | X ω = 0} (hX (measurableSet_singleton 0))
      (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω; simp [Y, hω])
    simp only [Nat.cast_zero, zero_sub, neg_sq] at hge
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hm0) hp0) hge

private lemma isRotationallyDecreasingOn_logPotential {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ} {δ : ℝ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n)
    (hzero : ∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
      ζ ∉ symmSector δ) :
    IsRotationallyDecreasingOn (logPotential X μ n) (δ / 2) :=
  lem_decreasing
    (isWeaklyPositiveOnSector_logPotential X μ n (-δ) δ
      (fun z hz h0 ↦ hzero z h0 (by rw [symmSector_def]; exact hz)))
    (isSymmetricOnSector_logPotential X μ n (-δ) δ)
    (harmonicOnNhd_logPotential X μ n (fun z hz h0 ↦ hzero z h0 hz))
    (hasLogGrowthOnSector_logPotential hX hsupp (-δ) δ)

/-- Lemma 6 (Section 3): unconditional lower bound relating variance
to $\varphi_\gamma(1)$. For $\delta \in (0, \pi)$ and $\gamma \in (0, \delta / 2^6)$, if
$X \in \{0, \ldots, n\}$ has $\mathrm{Var}(X) > 0$ and $f_X$ has no zeros in $S(\delta)$, then
$\mathrm{Var}(X) \geq c \gamma^{-2} \varphi_\gamma(1)$ for an absolute constant $c > 0$. -/
theorem lem_Var_and_phi :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℕ} {n : ℕ} {δ γ : ℝ},
        Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
        0 < δ → δ < Real.pi → 0 < γ → γ < δ / 64 →
        0 < ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ →
        (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
          ζ ∉ symmSector δ) →
        c * γ ^ (-2 : ℤ) * phiGamma (logPotential X μ n) γ 1 ≤
          ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  obtain ⟨c, hc, hbound⟩ := lem_Var_and_phi_of_decreasing
  exact ⟨c, hc, fun hX hsupp hδ0 hδπ hγ0 hγδ hvar hzero ↦
    hbound hX hsupp hδ0 hδπ hγ0 hγδ hvar hzero
      (isRotationallyDecreasingOn_logPotential hX hsupp hzero)⟩

/-- Unconditional quantitative central limit theorem for random variables $X \in \{0, \ldots, n\}$
with $\mathrm{Var}(X) > 0$ whose generating polynomial has no zeros in $S(\delta)$ for
$\delta \in (0, \pi)$: $\sup_{t \in \mathbb{R}} |\mathbb{P}((X - \mu)\sigma^{-1} \leq t) -
\Phi(t)| \leq C \delta^{-1} \sigma^{-1}$. -/
theorem zero_free_sector_clt :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℕ} {n : ℕ} {δ : ℝ},
        Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) → 0 < δ → δ < Real.pi →
        0 < ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ →
        (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
          ζ ∉ symmSector δ) →
        ∀ t : ℝ,
          let m : ℝ := ∫ ω : Ω, (X ω : ℝ) ∂μ
          let σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
          |μ.real {ω : Ω | ((X ω : ℝ) - m) / σ ≤ t} -
            (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)| ≤ C * δ⁻¹ * σ⁻¹ := by
  obtain ⟨C, hC, hclt⟩ := zero_free_sector_clt_of_decreasing
  exact ⟨C, hC, fun hX hsupp hδ0 hδπ hvar hzero t ↦
    hclt hX hsupp hδ0 hδπ hvar hzero
      (isRotationallyDecreasingOn_logPotential hX hsupp hzero) t⟩

/-- Theorem 25 (Section 7): Obrechkoff's sector theorem for real
polynomials $f$ with non-negative coefficients and $f(0) \neq 0$. Both the distinct-root
cardinality and the multiplicity-counted root cardinality in $\{|\arg(\zeta)| \leq \alpha\}$ are
at most $(2\alpha / \pi) \deg(f)$ for all $\alpha \geq 0$. -/
theorem thm_Os_thm {f : ℝ[X]} (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0)
    {α : ℝ} (hα : 0 ≤ α) :
    (({ζ : ℂ | Polynomial.eval ζ (f.map (algebraMap ℝ ℂ)) = 0 ∧
        |Complex.arg ζ| ≤ α}.ncard : ℕ) : ℝ) ≤ 2 * α / Real.pi * (f.natDegree : ℝ) ∧
      ((((f.map (algebraMap ℝ ℂ)).roots.filter
        (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α)).card : ℕ) : ℝ) ≤
        2 * α / Real.pi * (f.natDegree : ℝ) :=
  ⟨Polynomial.ncard_roots_abs_arg_le_of_nonneg_coeff hcoeff h0 hα,
    Polynomial.card_roots_abs_arg_le_of_nonneg_coeff hcoeff h0 hα⟩

/-! ### Variance Lower Bounds, Quantitative CLT, and Littlewood--Offord Corollaries -/

private lemma multiset_eventually_all {α β : Type*} {l : Filter α} (m : Multiset β)
    (P : β → α → Prop) (hP : ∀ b ∈ m, ∀ᶠ x in l, P b x) :
    ∀ᶠ x in l, ∀ b ∈ m, P b x := by
  induction m using Multiset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hb ↦ absurd hb (Multiset.notMem_zero _)
  | @cons a s ih =>
      filter_upwards [hP a (Multiset.mem_cons_self a s),
        ih (fun b hb ↦ hP b (Multiset.mem_cons_of_mem hb))] with x hax hsx b hb
      rcases Multiset.mem_cons.mp hb with rfl | hbs
      · exact hax
      · exact hsx b hbs

private lemma multiset_sum_ite_const {α : Type*} (m : Multiset α) (p : α → Prop)
    [DecidablePred p] (c : ℝ) :
    (m.map fun a : α ↦ if p a then c else 0).sum = ((m.filter p).card : ℝ) * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      by_cases ha : p a
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos s ha,
          Multiset.card_cons, Nat.cast_add, Nat.cast_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd ha h), ih]
        ring
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg s ha,
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_add]
        exact ih

private lemma var_lower_of_tau_M_s {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ} {δ τ M s c_var c_phi : ℝ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (hc_var : 0 < c_var) (hc_phi : 0 < c_phi)
    (hVarPhi : ∀ {δ' γ' : ℝ}, 0 < δ' → δ' < Real.pi → 0 < γ' → γ' < δ' / 64 →
      (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
        ζ ∉ symmSector δ') →
      c_var * γ' ^ (-2 : ℤ) * phiGamma (logPotential X μ n) γ' 1 ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
    (hPhiH : ∀ {δ' M' s' : ℝ} {u : ℂ → ℝ}, 0 < δ' → δ' < Real.pi → 1 ≤ M' → 0 < s' → s' < 1 →
      IsWeaklyPositiveOnSector u (-δ') δ' → InnerProductSpace.HarmonicOnNhd u (symmSector δ') →
      HasLogGrowthOnSector u (-δ') δ' →
      c_phi * truncatedMellin u M' δ' s' / (δ' * M' ^ (2 * Real.pi / δ' + s')) ≤
        phiGamma u ((1 / 128 : ℝ) * δ') 1)
    (hroots : ∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
      δ ≤ |Complex.arg ζ|)
    (hτ0 : 0 < τ) (hτδ : τ < δ) (hδπ : δ ≤ Real.pi) (hM1 : 1 ≤ M) (hs0 : 0 < s) (hs1 : s < 1) :
    8192 * c_var * c_phi * τ ^ (-3 : ℝ) * M ^ (-(2 * Real.pi / τ + s)) *
      (((pgfPoly X μ n).map (algebraMap ℝ ℂ)).roots.map fun ζ : ℂ ↦
        ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))).sum ≤
      ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  have hτπ : τ < Real.pi := hτδ.trans_le hδπ
  have hzero_τ : ∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
      ζ ∉ symmSector τ := fun ζ hζ hmem ↦ by
    have hle := (mem_symmSector_iff.mp hmem).2; have hge := hroots ζ hζ; linarith
  have hvp := hVarPhi hτ0 hτπ (by positivity : 0 < τ / 128) (by linarith) hzero_τ
  have hphi := hPhiH hτ0 hτπ hM1 hs0 hs1
    (isWeaklyPositiveOnSector_logPotential X μ n (-τ) τ
      (fun z hz h0 ↦ hzero_τ z h0 (by rw [symmSector_def]; exact hz)))
    (harmonicOnNhd_logPotential X μ n (fun z hz h0 ↦ hzero_τ z h0 hz))
    (hasLogGrowthOnSector_logPotential hX hsupp (-τ) τ)
  rw [show (1 / 128 : ℝ) * τ = τ / 128 by ring] at hphi
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hcomb := (mul_le_mul_of_nonneg_left hphi
    (by positivity : 0 ≤ c_var * (τ / 128) ^ (-2 : ℤ))).trans hvp
  rw [lem_L_form hX hsupp hM1 τ s] at hcomb
  refine le_trans (le_of_eq ?_) hcomb
  have hτ_zpow : (τ / 128) ^ (-2 : ℤ) = 16384 * τ ^ (-2 : ℝ) := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, div_pow, inv_div,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ0.le, Real.rpow_natCast]; ring
  have hτ_3 : τ ^ (-3 : ℝ) = τ ^ (-2 : ℝ) * τ⁻¹ := by
    rw [show (-3 : ℝ) = (-2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hτ0, Real.rpow_neg_one]
  rw [hτ_zpow, hτ_3, Real.rpow_neg hM_pos.le]
  field_simp [hτ0.ne', (Real.rpow_pos_of_pos hM_pos (2 * Real.pi / τ + s)).ne']; ring

private lemma thm_Var_lower_bound_sharper_case1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ} {ε δ R c_var c_phi C₂ : ℝ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n)
    (hc_var : 0 < c_var) (hc_phi : 0 < c_phi) (hC₂ : 0 < C₂)
    (hVarPhi : ∀ {δ' γ' : ℝ}, 0 < δ' → δ' < Real.pi → 0 < γ' → γ' < δ' / 64 →
      (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
        ζ ∉ symmSector δ') →
      c_var * γ' ^ (-2 : ℤ) * phiGamma (logPotential X μ n) γ' 1 ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
    (hPhiH : ∀ {δ' M' s' : ℝ} {u : ℂ → ℝ}, 0 < δ' → δ' < Real.pi → 1 ≤ M' → 0 < s' → s' < 1 →
      IsWeaklyPositiveOnSector u (-δ') δ' → InnerProductSpace.HarmonicOnNhd u (symmSector δ') →
      HasLogGrowthOnSector u (-δ') δ' →
      c_phi * truncatedMellin u M' δ' s' / (δ' * M' ^ (2 * Real.pi / δ' + s')) ≤
        phiGamma u ((1 / 128 : ℝ) * δ') 1)
    (hLog2 : ∀ {α τ M : ℝ} {ζ : ℂ}, 0 < α → α < 1 → 0 < τ → τ < Real.pi → 0 < M →
      ζ ≠ 0 → (α * M)⁻¹ ≤ ‖ζ‖ → ‖ζ‖ ≤ α * M → τ < |Complex.arg ζ| →
      ∀ᶠ s : ℝ in 𝓝[>] 0, ‖ζ‖ ^ (-s) * (τ ^ 2 / 2 - C₂ * α ^ (1 - s)) ≤
        ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1)))
    (hcard : ((pgfPoly X μ n).map (algebraMap ℝ ℂ)).roots.card = n)
    (hε1 : ε < 1) (hδ_half : 1 / 2 < δ) (hδπ : δ ≤ Real.pi) (hR_ge : 1 + ε ≤ R) (hε0 : 0 < ε)
    (hroots : ∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
      δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) :
    let α : ℝ := min (1 / 4 : ℝ) ((1 / (32 * C₂)) ^ 2)
    (2048 * Real.pi⁻¹ * c_var * c_phi * α ^ (4 * Real.pi)) * max ε δ * δ⁻¹ *
      R ^ (-(2 * Real.pi / δ)) * (n : ℝ) ≤
      ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  intro α
  have hα0 : 0 < α := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hα1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hα_half : α ^ (1 / 2 : ℝ) ≤ 1 / (32 * C₂) := by
    calc α ^ (1 / 2 : ℝ) ≤ ((1 / (32 * C₂)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hα0.le (min_le_right _ _) (by norm_num)
      _ = 1 / (32 * C₂) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  set M : ℝ := α⁻¹ * R
  have hM1 : 1 ≤ M := by
    simpa [M] using mul_le_mul ((one_le_inv₀ hα0).mpr hα1.le) hR1 zero_le_one (by positivity)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hαM_eq : α * M = R := by simp [M, hα0.ne']
  set fℂ : ℂ[X] := (pgfPoly X μ n).map (algebraMap ℝ ℂ)
  have hδ0 : 0 < δ := (by norm_num : (0 : ℝ) < 1 / 2).trans hδ_half
  have htau_bound : ∀ τ : ℝ, 1 / 2 < τ → τ < δ →
      2048 * c_var * c_phi * τ⁻¹ * M ^ (-(2 * Real.pi / τ)) * (n : ℝ) ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
    intro τ hτ_half hτδ
    have hτ0 : 0 < τ := (by norm_num : (0 : ℝ) < 1 / 2).trans hτ_half
    have hτπ : τ < Real.pi := hτδ.trans_le hδπ
    have hall_ζ : ∀ ζ ∈ fℂ.roots, ∀ᶠ s : ℝ in 𝓝[>] 0,
        ‖ζ‖ ^ (-s) * (τ ^ 2 / 2 - C₂ * α ^ (1 - s)) ≤
          ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1)) := fun ζ hζ ↦ by
      have hr := hroots ζ (Polynomial.isRoot_of_mem_roots hζ)
      exact hLog2 hα0 hα1 hτ0 hτπ hM_pos (norm_pos_iff.mp ((inv_pos.mpr hR_pos).trans_le hr.2.1))
        (by rw [hαM_eq]; exact hr.2.1) (by rw [hαM_eq]; exact hr.2.2) (hτδ.trans_le hr.1)
    have hterm_all : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        ∀ ζ ∈ fℂ.roots, R ^ (-s) * (τ ^ 2 / 4) ≤
          ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
        multiset_eventually_all fℂ.roots _ hall_ζ] with s hs hsζ
      refine ⟨hs, fun ζ hζ ↦ ?_⟩
      have hr := hroots ζ (Polynomial.isRoot_of_mem_roots hζ)
      have hζ_norm_pos : 0 < ‖ζ‖ := (inv_pos.mpr hR_pos).trans_le hr.2.1
      have hα_s : C₂ * α ^ (1 - s) ≤ 1 / 32 := by
        have h1 : α ^ (1 - s) ≤ 1 / (32 * C₂) :=
          (Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by linarith [hs.2])).trans hα_half
        calc C₂ * α ^ (1 - s) ≤ C₂ * (1 / (32 * C₂)) := mul_le_mul_of_nonneg_left h1 hC₂.le
          _ = 1 / 32 := by field_simp [hC₂.ne']
      have hτ_sq : τ ^ 2 / 4 ≤ τ ^ 2 / 2 - C₂ * α ^ (1 - s) := by
        have : (1 / 4 : ℝ) < τ ^ 2 := by nlinarith
        linarith
      exact (mul_le_mul (Real.rpow_le_rpow_of_nonpos hζ_norm_pos hr.2.2 (by linarith [hs.1]))
        hτ_sq (by positivity) (Real.rpow_nonneg hζ_norm_pos.le _)).trans (hsζ ζ hζ)
    have hev_s : ∀ᶠ s : ℝ in 𝓝[>] 0,
        2048 * c_var * c_phi * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) * R ^ (-s) * (n : ℝ) ≤
          ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
      filter_upwards [hterm_all] with s ⟨hs, hsζ⟩
      have hconst : (n : ℝ) * (R ^ (-s) * (τ ^ 2 / 4)) =
          (fℂ.roots.map fun _ : ℂ ↦ R ^ (-s) * (τ ^ 2 / 4)).sum := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
      have hsum_ge := hconst ▸ Multiset.sum_map_le_sum_map _ _ hsζ
      have hvar_s := var_lower_of_tau_M_s hX hsupp hc_var hc_phi hVarPhi hPhiH
        (fun ζ hζ ↦ (hroots ζ hζ).1) hτ0 hτδ hδπ hM1 hs.1 (hs.2.trans (by norm_num))
      have hmul := (mul_le_mul_of_nonneg_left hsum_ge
        (by positivity : 0 ≤ 8192 * c_var * c_phi * τ ^ (-3 : ℝ) *
          M ^ (-(2 * Real.pi / τ + s)))).trans hvar_s
      refine le_trans (le_of_eq ?_) hmul
      have hτ_split : τ ^ (-3 : ℝ) * τ ^ 2 = τ⁻¹ := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ0,
          show (-3 : ℝ) + (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      calc 2048 * c_var * c_phi * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) * R ^ (-s) * (n : ℝ)
          = 8192 * c_var * c_phi * (τ ^ (-3 : ℝ) * τ ^ 2) *
              M ^ (-(2 * Real.pi / τ + s)) * R ^ (-s) * (n : ℝ) / 4 := by rw [hτ_split]; ring
        _ = 8192 * c_var * c_phi * τ ^ (-3 : ℝ) * M ^ (-(2 * Real.pi / τ + s)) *
              ((n : ℝ) * (R ^ (-s) * (τ ^ 2 / 4))) := by ring
    have hcont : ContinuousAt (fun s : ℝ ↦
        2048 * c_var * c_phi * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) * R ^ (-s) * (n : ℝ)) 0 :=
      (((continuousAt_const.mul (ContinuousAt.rpow continuousAt_const
        (continuousAt_const.add continuousAt_id).neg (Or.inl hM_pos.ne'))).mul
        (ContinuousAt.rpow continuousAt_const continuousAt_neg (Or.inl hR_pos.ne'))).mul
        continuousAt_const)
    have htend_s := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [add_zero, neg_zero, Real.rpow_zero, mul_one] at htend_s
    exact le_of_tendsto htend_s hev_s
  let τ_seq : ℕ → ℝ := fun k ↦ δ - (δ - 1 / 2) / ((k : ℝ) + 2)
  have hτ_seq_bounds : ∀ k : ℕ, 1 / 2 < τ_seq k ∧ τ_seq k < δ := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < (δ - 1 / 2) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    have hdiv_lt : (δ - 1 / 2) / ((k : ℝ) + 2) ≤ (δ - 1 / 2) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hk2
    exact ⟨by simp only [τ_seq]; linarith, by simp only [τ_seq]; linarith⟩
  have hτ_seq_tend : Tendsto τ_seq atTop (𝓝 δ) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa only [τ_seq, div_eq_mul_inv, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hstep_k : ∀ k : ℕ,
      (2048 * Real.pi⁻¹ * c_var * c_phi * α ^ (4 * Real.pi)) * max ε δ * δ⁻¹ *
        R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ) ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := fun k ↦ by
    obtain ⟨hτ_lo, hτ_hi⟩ := hτ_seq_bounds k
    have hτ0 : 0 < τ_seq k := (by norm_num : (0 : ℝ) < 1 / 2).trans hτ_lo
    have hM_split : M ^ (-(2 * Real.pi / τ_seq k)) =
        α ^ (2 * Real.pi / τ_seq k) * R ^ (-(2 * Real.pi / τ_seq k)) := by
      simp only [M]
      rw [Real.mul_rpow (inv_pos.mpr hα0).le hR_pos.le, Real.inv_rpow hα0.le,
        ← Real.rpow_neg hα0.le, neg_neg]
    have hα_pow : α ^ (4 * Real.pi) ≤ α ^ (2 * Real.pi / τ_seq k) :=
      Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le
        (by rw [div_le_iff₀ hτ0]; nlinarith [Real.pi_pos])
    have hmax_pi : Real.pi⁻¹ * max ε δ ≤ 1 := by
      have hmax_le : max ε δ ≤ Real.pi :=
        max_le (hε1.le.trans (by linarith [Real.pi_gt_three])) hδπ
      calc Real.pi⁻¹ * max ε δ ≤ Real.pi⁻¹ * Real.pi :=
            mul_le_mul_of_nonneg_left hmax_le (inv_pos.mpr Real.pi_pos).le
        _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'
    refine le_trans ?_ (htau_bound (τ_seq k) hτ_lo hτ_hi)
    rw [hM_split]
    calc (2048 * Real.pi⁻¹ * c_var * c_phi * α ^ (4 * Real.pi)) * max ε δ * δ⁻¹ *
          R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ)
        = (2048 * c_var * c_phi) * (Real.pi⁻¹ * max ε δ) * δ⁻¹ * α ^ (4 * Real.pi) *
            R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ) := by ring
      _ ≤ (2048 * c_var * c_phi) * 1 * (τ_seq k)⁻¹ * α ^ (2 * Real.pi / τ_seq k) *
            R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg hR_pos.le _)) (Nat.cast_nonneg _)
          refine mul_le_mul ?_ hα_pow (Real.rpow_nonneg hα0.le _) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmax_pi (by positivity))
            (inv_anti₀ hτ0 hτ_hi.le) (inv_pos.mpr hδ0).le (by positivity)
      _ = 2048 * c_var * c_phi * (τ_seq k)⁻¹ *
            (α ^ (2 * Real.pi / τ_seq k) * R ^ (-(2 * Real.pi / τ_seq k))) * (n : ℝ) := by ring
  have hcont_k : ContinuousAt (fun x : ℝ ↦ R ^ (-(2 * Real.pi / x))) δ :=
    ContinuousAt.rpow continuousAt_const ((continuousAt_const.div continuousAt_id hδ0.ne').neg)
      (Or.inl hR_pos.ne')
  exact le_of_tendsto ((tendsto_const_nhds.mul (hcont_k.tendsto.comp hτ_seq_tend)).mul
    tendsto_const_nhds) (Filter.Eventually.of_forall hstep_k)

private lemma thm_Var_lower_bound_sharper_case2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n : ℕ} {ε δ R c_var c_phi : ℝ}
    (hX : Measurable X) (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n) (hp0 : 0 < μ.real {ω : Ω | X ω = 0})
    (hc_var : 0 < c_var) (hc_phi : 0 < c_phi)
    (hVarPhi : ∀ {δ' γ' : ℝ}, 0 < δ' → δ' < Real.pi → 0 < γ' → γ' < δ' / 64 →
      (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
        ζ ∉ symmSector δ') →
      c_var * γ' ^ (-2 : ℤ) * phiGamma (logPotential X μ n) γ' 1 ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
    (hPhiH : ∀ {δ' M' s' : ℝ} {u : ℂ → ℝ}, 0 < δ' → δ' < Real.pi → 1 ≤ M' → 0 < s' → s' < 1 →
      IsWeaklyPositiveOnSector u (-δ') δ' → InnerProductSpace.HarmonicOnNhd u (symmSector δ') →
      HasLogGrowthOnSector u (-δ') δ' →
      c_phi * truncatedMellin u M' δ' s' / (δ' * M' ^ (2 * Real.pi / δ' + s')) ≤
        phiGamma u ((1 / 128 : ℝ) * δ') 1)
    (hMain1 : ∀ {ε' M' τ' : ℝ} {ζ : ℂ}, 0 < ε' → ε' < 1 / 2 → 1 + ε' ≤ M' →
      0 < τ' → τ' < Real.pi → ζ ≠ 0 → τ' < |Complex.arg ζ| → M'⁻¹ ≤ ‖ζ‖ → ‖ζ‖ ≤ M' →
      ∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ ∫ t in Set.Ioc (1 / M') M', logKernelRoot ζ τ' t * t ^ (-(s + 1)))
    (hcard : ((pgfPoly X μ n).map (algebraMap ℝ ℂ)).roots.card = n)
    (hdeg : (pgfPoly X μ n).natDegree = n)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hR_ge : 1 + ε ≤ R)
    (hroots : ∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
      δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) :
    ((1 / 6 : ℝ) * c_var * c_phi * Real.exp (-(4 * Real.pi))) * max ε δ * δ⁻¹ *
      R ^ (-(2 * Real.pi / δ)) * (n : ℝ) ≤
      ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  classical
  have hδπ : δ ≤ Real.pi := hδ_half.trans (by linarith [Real.pi_gt_three])
  set ε₁ : ℝ := (1 / 3 : ℝ) * max ε δ
  have hmax_pos : 0 < max ε δ := lt_max_of_lt_left hε0
  have hmax_lt1 : max ε δ < 1 := max_lt hε1 (by linarith)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_half : ε₁ < 1 / 2 := by simp only [ε₁]; linarith
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  set M : ℝ := (1 + δ) * R
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1d_ge1 : 1 ≤ 1 + δ := by linarith
  have hM_ge_R : R ≤ M := by simp only [M]; nlinarith
  have hM_ge_1d : 1 + δ ≤ M := by simp only [M]; nlinarith
  have hM_ge_max : 1 + max ε δ ≤ M := by
    rcases le_total ε δ with h | h
    · rw [max_eq_right h]; exact hM_ge_1d
    · rw [max_eq_left h]; exact hR_ge.trans hM_ge_R
  have hM_ge : 1 + ε₁ ≤ M := by
    have hε₁_le : ε₁ ≤ max ε δ := by simp only [ε₁]; linarith
    linarith
  have hM1 : 1 ≤ M := by linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  set fℂ : ℂ[X] := (pgfPoly X μ n).map (algebraMap ℝ ℂ)
  have hf_eval0_ne : (pgfPoly X μ n).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_pgfPoly_of_le X μ (Nat.zero_le n)]
    exact hp0.ne'
  have hos := (thm_Os_thm (coeff_pgfPoly_nonneg X μ n) hf_eval0_ne
    (by positivity : (0 : ℝ) ≤ Real.pi / 4)).2
  rw [hdeg] at hos
  have hos_half : ((fℂ.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ Real.pi / 4)).card : ℝ) ≤
      (n : ℝ) / 2 := by
    have hcoeff_eq : 2 * (Real.pi / 4) / Real.pi * (n : ℝ) = (n : ℝ) / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    exact hcoeff_eq ▸ hos
  have hcard_split :
      fℂ.roots.card = (fℂ.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ Real.pi / 4)).card +
        (fℂ.roots.filter (fun ζ : ℂ ↦ Real.pi / 4 < |Complex.arg ζ|)).card := by
    have hcard_eq := congrArg Multiset.card
      (Multiset.filter_add_not (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ Real.pi / 4) fℂ.roots)
    rw [Multiset.card_add] at hcard_eq
    simpa only [not_le] using hcard_eq.symm
  have hgt_card : (n : ℝ) / 2 ≤
      ((fℂ.roots.filter (fun ζ : ℂ ↦ Real.pi / 4 < |Complex.arg ζ|)).card : ℝ) := by
    have hcast : (n : ℝ) =
        ((fℂ.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ Real.pi / 4)).card : ℝ) +
        ((fℂ.roots.filter (fun ζ : ℂ ↦ Real.pi / 4 < |Complex.arg ζ|)).card : ℝ) := by
      exact_mod_cast hcard.symm.trans hcard_split
    linarith
  have htau_bound : ∀ τ : ℝ, δ / 2 < τ → τ < δ →
      (1 / 6 : ℝ) * c_var * c_phi * max ε δ * τ⁻¹ * M ^ (-(2 * Real.pi / τ)) * (n : ℝ) ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
    intro τ hτ_lo hτδ
    have hτ0 : 0 < τ := (half_pos hδ0).trans hτ_lo
    have hτ_half : τ ≤ 1 / 2 := hτδ.le.trans hδ_half
    have hτπ : τ < Real.pi := hτδ.trans_le hδπ
    have hall_ζ : ∀ ζ ∈ fℂ.roots, ∀ᶠ s : ℝ in 𝓝[>] 0,
        (if Real.pi / 4 < |Complex.arg ζ| then R ^ (-s) * (ε₁ * τ ^ 2 / 8192) else 0) ≤
          ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1)) := fun ζ hζ ↦ by
      have hr := hroots ζ (Polynomial.isRoot_of_mem_roots hζ)
      have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hR_pos).trans_le hr.2.1)
      have hζ_lo : M⁻¹ ≤ ‖ζ‖ := (inv_anti₀ hR_pos hM_ge_R).trans hr.2.1
      have hζ_hi : ‖ζ‖ ≤ M := hr.2.2.trans hM_ge_R
      by_cases hbig : Real.pi / 4 < |Complex.arg ζ|
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
          lem_mainLogBound_explicit hε₁_pos hε₁_half hM_ge hτ0 hτ_half hζ_ne
            hbig.le hζ_lo hζ_hi] with s hs hs_ge
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hbig h]
        have hζ_norm_pos : 0 < ‖ζ‖ := (inv_pos.mpr hR_pos).trans_le hr.2.1
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hζ_norm_pos hr.2.2 (by linarith [hs.1]))
          (by positivity)).trans hs_ge
      · filter_upwards [hMain1 hε₁_pos hε₁_half hM_ge hτ0 hτπ hζ_ne (hτδ.trans_le hr.1)
          hζ_lo hζ_hi] with s hs_nn
        rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hbig]
    have hterm_all : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ ζ ∈ fℂ.roots,
          (if Real.pi / 4 < |Complex.arg ζ| then R ^ (-s) * (ε₁ * τ ^ 2 / 8192) else 0) ≤
            ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
        multiset_eventually_all fℂ.roots _ hall_ζ] with s hs hsζ
      exact ⟨hs, hsζ⟩
    have hev_s : ∀ᶠ s : ℝ in 𝓝[>] 0,
        (1 / 6 : ℝ) * c_var * c_phi * max ε δ * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) *
          R ^ (-s) * (n : ℝ) ≤
          ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
      filter_upwards [hterm_all] with s ⟨hs, hsζ⟩
      have hsum_ge : (n : ℝ) / 2 * (R ^ (-s) * (ε₁ * τ ^ 2 / 8192)) ≤
          (fℂ.roots.map fun ζ : ℂ ↦
            ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))).sum := by
        calc (n : ℝ) / 2 * (R ^ (-s) * (ε₁ * τ ^ 2 / 8192))
            ≤ ((fℂ.roots.filter (fun ζ : ℂ ↦ Real.pi / 4 < |Complex.arg ζ|)).card : ℝ) *
                (R ^ (-s) * (ε₁ * τ ^ 2 / 8192)) :=
              mul_le_mul_of_nonneg_right hgt_card (by positivity)
          _ = (fℂ.roots.map fun ζ : ℂ ↦
                if Real.pi / 4 < |Complex.arg ζ|
                then R ^ (-s) * (ε₁ * τ ^ 2 / 8192) else 0).sum :=
              (multiset_sum_ite_const fℂ.roots
                (fun ζ : ℂ ↦ Real.pi / 4 < |Complex.arg ζ|) _).symm
          _ ≤ (fℂ.roots.map fun ζ : ℂ ↦
                ∫ t in Set.Ioc (1 / M) M, logKernelRoot ζ τ t * t ^ (-(s + 1))).sum :=
              Multiset.sum_map_le_sum_map _ _ hsζ
      have hvar_s := var_lower_of_tau_M_s hX hsupp hc_var hc_phi hVarPhi hPhiH
        (fun ζ hζ ↦ (hroots ζ hζ).1) hτ0 hτδ hδπ hM1 hs.1 hs.2
      have hmul := (mul_le_mul_of_nonneg_left hsum_ge
        (by positivity : 0 ≤ 8192 * c_var * c_phi * τ ^ (-3 : ℝ) *
          M ^ (-(2 * Real.pi / τ + s)))).trans hvar_s
      refine le_trans (le_of_eq ?_) hmul
      have hτ_split : τ ^ (-3 : ℝ) * τ ^ 2 = τ⁻¹ := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ0,
          show (-3 : ℝ) + (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      calc (1 / 6 : ℝ) * c_var * c_phi * max ε δ * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) *
            R ^ (-s) * (n : ℝ)
          = (1 / 6 : ℝ) * c_var * c_phi * (3 * ε₁) * (τ ^ (-3 : ℝ) * τ ^ 2) *
              M ^ (-(2 * Real.pi / τ + s)) * R ^ (-s) * (n : ℝ) := by
            rw [hτ_split]; simp only [ε₁]; ring
        _ = 8192 * c_var * c_phi * τ ^ (-3 : ℝ) * M ^ (-(2 * Real.pi / τ + s)) *
              ((n : ℝ) / 2 * (R ^ (-s) * (ε₁ * τ ^ 2 / 8192))) := by ring
    have hcont : ContinuousAt (fun s : ℝ ↦
        (1 / 6 : ℝ) * c_var * c_phi * max ε δ * τ⁻¹ * M ^ (-(2 * Real.pi / τ + s)) *
          R ^ (-s) * (n : ℝ)) 0 :=
      (((continuousAt_const.mul (ContinuousAt.rpow continuousAt_const
        (continuousAt_const.add continuousAt_id).neg (Or.inl hM_pos.ne'))).mul
        (ContinuousAt.rpow continuousAt_const continuousAt_neg (Or.inl hR_pos.ne'))).mul
        continuousAt_const)
    have htend_s := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [add_zero, neg_zero, Real.rpow_zero, mul_one] at htend_s
    exact le_of_tendsto htend_s hev_s
  let τ_seq : ℕ → ℝ := fun k ↦ δ * (1 - ((k : ℝ) + 4)⁻¹)
  have hτ_seq_bounds : ∀ k : ℕ, δ / 2 < τ_seq k ∧ τ_seq k < δ := fun k ↦ by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : 0 < ((k : ℝ) + 4)⁻¹ := by positivity
    have hinv_le : ((k : ℝ) + 4)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hk4
    exact ⟨by simp only [τ_seq]; nlinarith, by simp only [τ_seq]; nlinarith⟩
  have hτ_seq_tend : Tendsto τ_seq atTop (𝓝 δ) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
    simpa only [τ_seq, sub_zero, mul_one] using
      (tendsto_const_nhds (x := δ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hexp_bound : Real.exp (-(4 * Real.pi)) ≤ (1 + δ) ^ (-(4 * Real.pi / δ)) := by
    have h1 : (Real.exp δ) ^ (-(4 * Real.pi / δ)) ≤ (1 + δ) ^ (-(4 * Real.pi / δ)) :=
      Real.rpow_le_rpow_of_nonpos h1d_pos (by linarith [Real.add_one_le_exp δ])
        (neg_nonpos.mpr (by positivity))
    refine le_trans (le_of_eq ?_) h1
    rw [← Real.exp_mul]; congr 1; field_simp [hδ0.ne']
  have hstep_k : ∀ k : ℕ,
      ((1 / 6 : ℝ) * c_var * c_phi * Real.exp (-(4 * Real.pi))) * max ε δ * δ⁻¹ *
        R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ) ≤
        ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := fun k ↦ by
    obtain ⟨hτ_lo, hτ_hi⟩ := hτ_seq_bounds k
    have hτ0 : 0 < τ_seq k := (half_pos hδ0).trans hτ_lo
    have hM_split : M ^ (-(2 * Real.pi / τ_seq k)) =
        (1 + δ) ^ (-(2 * Real.pi / τ_seq k)) * R ^ (-(2 * Real.pi / τ_seq k)) := by
      simp only [M]; exact Real.mul_rpow h1d_pos.le hR_pos.le
    have h1d_pow : Real.exp (-(4 * Real.pi)) ≤ (1 + δ) ^ (-(2 * Real.pi / τ_seq k)) :=
      hexp_bound.trans (Real.rpow_le_rpow_of_exponent_le h1d_ge1 (by
        rw [neg_le_neg_iff, div_le_div_iff₀ hτ0 hδ0]; nlinarith [Real.pi_pos]))
    refine le_trans ?_ (htau_bound (τ_seq k) hτ_lo hτ_hi)
    rw [hM_split]
    calc ((1 / 6 : ℝ) * c_var * c_phi * Real.exp (-(4 * Real.pi))) * max ε δ * δ⁻¹ *
          R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ)
        = (1 / 6 : ℝ) * c_var * c_phi * max ε δ * δ⁻¹ * Real.exp (-(4 * Real.pi)) *
            R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ) := by ring
      _ ≤ (1 / 6 : ℝ) * c_var * c_phi * max ε δ * (τ_seq k)⁻¹ *
            (1 + δ) ^ (-(2 * Real.pi / τ_seq k)) *
            R ^ (-(2 * Real.pi / τ_seq k)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hτ0 hτ_hi.le) (by positivity))
              h1d_pow (Real.exp_pos _).le (by positivity))
            (Real.rpow_nonneg hR_pos.le _)) (Nat.cast_nonneg _)
      _ = (1 / 6 : ℝ) * c_var * c_phi * max ε δ * (τ_seq k)⁻¹ *
            ((1 + δ) ^ (-(2 * Real.pi / τ_seq k)) * R ^ (-(2 * Real.pi / τ_seq k))) *
            (n : ℝ) := by ring
  have hcont_k : ContinuousAt (fun x : ℝ ↦ R ^ (-(2 * Real.pi / x))) δ :=
    ContinuousAt.rpow continuousAt_const ((continuousAt_const.div continuousAt_id hδ0.ne').neg)
      (Or.inl hR_pos.ne')
  exact le_of_tendsto ((tendsto_const_nhds.mul (hcont_k.tendsto.comp hτ_seq_tend)).mul
    tendsto_const_nhds) (Filter.Eventually.of_forall hstep_k)

/-- Theorem 24 (Section 7): sharper quantitative
variance lower bound. There exists an absolute constant $c > 0$ such that for every random
variable $X \in \{0, \ldots, n\}$ with $\mathbb{P}(X = 0) > 0$, $\mathbb{P}(X = n) > 0$,
$\varepsilon \in (0, 1)$, $\delta > 0$, and $R \geq 1 + \varepsilon$, if all zeros $\zeta$ of
$f_X$ satisfy $|\arg(\zeta)| \geq \delta$ and $R^{-1} \leq \|\zeta\| \leq R$, then
$\mathrm{Var}(X) \geq c \max\{\varepsilon, \delta\} \delta^{-1} R^{-2\pi/\delta} n$. -/
theorem thm_Var_lower_bound_sharper :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℕ} {n : ℕ} {ε δ R : ℝ},
        Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
        0 < μ.real {ω : Ω | X ω = 0} → 0 < μ.real {ω : Ω | X ω = n} →
        0 < ε → ε < 1 → 0 < δ → 1 + ε ≤ R →
        (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
          δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) →
        c * max ε δ * δ⁻¹ * R ^ (-(2 * Real.pi / δ)) * (n : ℝ) ≤
          ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  obtain ⟨c_var, hc_var, hVarPhi⟩ := lem_Var_and_phi
  obtain ⟨c_phi, hc_phi, hPhiH⟩ := lem_phi_at_least_H_r (η := 1 / 128) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hLog2⟩ := lem_mainLogBound2
  obtain ⟨_, _, hMain1⟩ := lem_mainLogBound
  set α : ℝ := min (1 / 4 : ℝ) ((1 / (32 * C₂)) ^ 2)
  have hα0 : 0 < α := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  set c₁ : ℝ := 2048 * Real.pi⁻¹ * c_var * c_phi * α ^ (4 * Real.pi)
  set c₂ : ℝ := (1 / 6 : ℝ) * c_var * c_phi * Real.exp (-(4 * Real.pi))
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂,
    fun {Ω _ μ _ X n ε δ R} hX hsupp hp0 hpn hε0 hε1 hδ0 hR_ge hroots ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [Nat.cast_zero, mul_zero]
    exact ProbabilityTheory.variance_nonneg _ _
  · set fℂ : ℂ[X] := (pgfPoly X μ n).map (algebraMap ℝ ℂ)
    have hdeg : (pgfPoly X μ n).natDegree = n := natDegree_pgfPoly_eq hpn
    have hdeg_c : fℂ.natDegree = n :=
      (Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)) _).trans hdeg
    have hfℂ_ne : fℂ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_c; omega
    have hcard : fℂ.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hdeg_c
    have hdeg_pos : 0 < fℂ.degree := by
      rw [Polynomial.degree_eq_natDegree hfℂ_ne, hdeg_c]; exact Nat.cast_pos.mpr hn1
    obtain ⟨ζ₀, hζ₀⟩ := Complex.exists_root hdeg_pos
    have hδπ : δ ≤ Real.pi :=
      le_trans (hroots ζ₀ (Polynomial.IsRoot.def.mp hζ₀)).1 (Complex.abs_arg_le_pi ζ₀)
    have hvar : 0 < ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ :=
      variance_pos_of_pos_endpoints hn1 hX hsupp hp0 hpn
    have hR_pos : 0 < R := by linarith
    have hrest_nn : 0 ≤ max ε δ * δ⁻¹ * R ^ (-(2 * Real.pi / δ)) * (n : ℝ) := by
      have hmax_nn : 0 ≤ max ε δ := le_max_of_le_left hε0.le
      have hinv_nn : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ0).le
      have hRpow_nn : 0 ≤ R ^ (-(2 * Real.pi / δ)) := Real.rpow_nonneg hR_pos.le _
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      positivity
    have hVP : ∀ {δ' γ' : ℝ}, 0 < δ' → δ' < Real.pi → 0 < γ' → γ' < δ' / 64 →
        (∀ ζ : ℂ, Polynomial.eval ζ fℂ = 0 → ζ ∉ symmSector δ') →
        c_var * γ' ^ (-2 : ℤ) * phiGamma (logPotential X μ n) γ' 1 ≤
          ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ :=
      fun hδ'0 hδ'π hγ'0 hγ'δ hzero' ↦ hVarPhi hX hsupp hδ'0 hδ'π hγ'0 hγ'δ hvar hzero'
    rcases lt_or_ge (1 / 2 : ℝ) δ with hδ_big | hδ_small
    · have hc_le : min c₁ c₂ ≤ 2048 * Real.pi⁻¹ * c_var * c_phi * α ^ (4 * Real.pi) :=
        min_le_left _ _
      refine le_trans ?_ (thm_Var_lower_bound_sharper_case1 hX hsupp hc_var hc_phi hC₂
        hVP hPhiH hLog2 hcard hε1 hδ_big hδπ hR_ge hε0 hroots)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc_le hrest_nn
    · have hc_le : min c₁ c₂ ≤ (1 / 6 : ℝ) * c_var * c_phi * Real.exp (-(4 * Real.pi)) :=
        min_le_right _ _
      refine le_trans ?_ (thm_Var_lower_bound_sharper_case2 hX hsupp hp0 hc_var hc_phi
        hVP hPhiH (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦ (hMain1 h1 h2 h3 h4 h5 h6 h7 h8 h9).1)
        hcard hdeg hε0 hε1 hδ0 hδ_small hR_ge hroots)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc_le hrest_nn

/-- Theorem 2 (Section 1.1): main variance lower bound. There
exists an absolute constant $c > 0$ such that every random variable $X \in \{0, \ldots, n\}$ with
$\mathbb{P}(X = 0) > 0$, $\mathbb{P}(X = n) > 0$, $\delta > 0$, $R \geq 1$, and all roots
$\zeta$ of $f_X$ satisfying $|\arg(\zeta)| \geq \delta$ and $R^{-1} \leq \|\zeta\| \leq R$ obeys
$\mathrm{Var}(X) \geq c R^{-2\pi/\delta} n$. -/
theorem thm_Var_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℕ} {n : ℕ} {δ R : ℝ},
        Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
        0 < μ.real {ω : Ω | X ω = 0} → 0 < μ.real {ω : Ω | X ω = n} →
        0 < δ → 1 ≤ R →
        (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
          δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) →
        c * R ^ (-(2 * Real.pi / δ)) * (n : ℝ) ≤
          ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  obtain ⟨c₁, hc₁_pos, hsharp⟩ := thm_Var_lower_bound_sharper
  refine ⟨c₁ * Real.exp (-(1 / 2 : ℝ)), mul_pos hc₁_pos (Real.exp_pos _), ?_⟩
  intro Ω _ μ _ X n δ R hX hsupp hp0 hpn hδ0 hR1 hroots
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [Nat.cast_zero, mul_zero]; exact ProbabilityTheory.variance_nonneg _ _
  · set ε' : ℝ := min (1 / 2 : ℝ) (δ / (4 * Real.pi))
    have hε'_pos : 0 < ε' := lt_min (by norm_num) (by positivity)
    have hε'_lt1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set R' : ℝ := (1 + ε') * R
    have h1pε_pos : 0 < 1 + ε' := by linarith
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hR'_ge : 1 + ε' ≤ R' := by simp only [R']; nlinarith
    have hroots' : ∀ ζ : ℂ,
        Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
        δ ≤ |Complex.arg ζ| ∧ R'⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R' := fun ζ hζ ↦ by
      have hr := hroots ζ hζ
      have hR_le_R' : R ≤ R' := by simp only [R']; nlinarith
      exact ⟨hr.1, (inv_anti₀ hR_pos hR_le_R').trans hr.2.1, hr.2.2.trans hR_le_R'⟩
    have hmax_ge1 : 1 ≤ max ε' δ * δ⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hδ0]; exact le_max_right ε' δ
    have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ (1 + ε') ^ (-(2 * Real.pi / δ)) := by
      have h1 : (Real.exp ε') ^ (-(2 * Real.pi / δ)) ≤ (1 + ε') ^ (-(2 * Real.pi / δ)) :=
        Real.rpow_le_rpow_of_nonpos h1pε_pos (by linarith [Real.add_one_le_exp ε'])
          (neg_nonpos.mpr (by positivity))
      refine le_trans ?_ h1
      rw [← Real.exp_mul, Real.exp_le_exp]
      have hmul_le : ε' * (2 * Real.pi / δ) ≤ 1 / 2 := calc
        ε' * (2 * Real.pi / δ) ≤ (δ / (4 * Real.pi)) * (2 * Real.pi / δ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 1 / 2 := by field_simp [Real.pi_ne_zero, hδ0.ne']; ring
      linarith
    refine le_trans ?_ (hsharp hX hsupp hp0 hpn hε'_pos hε'_lt1 hδ0 hR'_ge hroots')
    rw [show R' ^ (-(2 * Real.pi / δ)) =
      (1 + ε') ^ (-(2 * Real.pi / δ)) * R ^ (-(2 * Real.pi / δ)) from
      Real.mul_rpow h1pε_pos.le hR_pos.le]
    calc (c₁ * Real.exp (-(1 / 2 : ℝ))) * R ^ (-(2 * Real.pi / δ)) * (n : ℝ)
        = c₁ * 1 * Real.exp (-(1 / 2 : ℝ)) * R ^ (-(2 * Real.pi / δ)) * (n : ℝ) := by ring
      _ ≤ c₁ * (max ε' δ * δ⁻¹) * (1 + ε') ^ (-(2 * Real.pi / δ)) *
            R ^ (-(2 * Real.pi / δ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hmax_ge1 hc₁_pos.le)
              hexp_ge (Real.exp_pos _).le (by positivity))
            (Real.rpow_nonneg hR_pos.le _)) (Nat.cast_nonneg _)
      _ = c₁ * max ε' δ * δ⁻¹ * ((1 + ε') ^ (-(2 * Real.pi / δ)) *
            R ^ (-(2 * Real.pi / δ))) * (n : ℝ) := by ring

/-- Conjecture 1 (Section 1.1): linear variance lower bound for fixed
$\delta > 0$ and $R \geq 1$. There exists $c_{R,\delta} > 0$ such that every random variable
$X \in \{0, \ldots, n\}$ with $\mathbb{P}(X = 0) > 0$, $\mathbb{P}(X = n) > 0$, and all roots
$\zeta$ of $f_X$ satisfying $|\arg(\zeta)| \geq \delta$ and $R^{-1} \leq \|\zeta\| \leq R$ obeys
$\mathrm{Var}(X) \geq c_{R,\delta} n$. -/
theorem conj_lin_var {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℕ} {n : ℕ},
        Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
        0 < μ.real {ω : Ω | X ω = 0} → 0 < μ.real {ω : Ω | X ω = n} →
        (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
          δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) →
        c * (n : ℝ) ≤ ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ := by
  obtain ⟨c₀, hc₀_pos, hbound⟩ := thm_Var_lower_bound
  exact ⟨c₀ * R ^ (-(2 * Real.pi / δ)),
    mul_pos hc₀_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _),
    fun hX hsupp hp0 hpn hroots ↦ hbound hX hsupp hp0 hpn hδ hR hroots⟩

/-- Corollary 3 (Section 1.1): quantitative Gaussian flux bound. There
is an absolute constant $c > 0$ such that for every random variable $X \in \{0, \ldots, n\}$
($n \geq 1$) with $\mathbb{P}(X = 0) > 0$, $\mathbb{P}(X = n) > 0$, and all roots $\zeta$ of
$f_X$ satisfying $|\arg(\zeta)| \geq \delta$ and $R^{-1} \leq \|\zeta\| \leq R$, the
standardized variable $X^* = (X - \mu)\sigma^{-1}$ satisfies
$\sup_{t \in \mathbb{R}} |\mathbb{P}(X^* \leq t) - \mathbb{P}(Z \leq t)| \leq c \delta^{-1}
R^{\pi/\delta} n^{-1/2}$. -/
theorem cor_Gauss_flux :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℕ} {n : ℕ} {δ R : ℝ},
        1 ≤ n → Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
        0 < μ.real {ω : Ω | X ω = 0} → 0 < μ.real {ω : Ω | X ω = n} →
        0 < δ → 1 ≤ R →
        (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
          δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) →
        ∀ t : ℝ,
          let m : ℝ := ∫ ω : Ω, (X ω : ℝ) ∂μ
          let σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
          |μ.real {ω : Ω | ((X ω : ℝ) - m) / σ ≤ t} -
            (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)| ≤
            c * δ⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hvar_bound⟩ := thm_Var_lower_bound
  obtain ⟨c₂, hc₂_pos, hclt_bound⟩ := zero_free_sector_clt
  refine ⟨2 * c₂ / Real.sqrt c₁,
    div_pos (mul_pos two_pos hc₂_pos) (Real.sqrt_pos.mpr hc₁_pos), ?_⟩
  intro Ω _ μ _ X n δ R hn hX hsupp hp0 hpn hδ0 hR1 hroots t
  set fℂ : ℂ[X] := (pgfPoly X μ n).map (algebraMap ℝ ℂ)
  have hdeg : fℂ.natDegree = n :=
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)) _).trans
      (natDegree_pgfPoly_eq hpn)
  have hdeg_pos : 0 < fℂ.degree := by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hdeg; omega), hdeg]
    exact Nat.cast_pos.mpr (by omega)
  obtain ⟨ζ₀, hζ₀⟩ := Complex.exists_root hdeg_pos
  have hδ_le_pi : δ ≤ Real.pi :=
    le_trans (hroots ζ₀ (Polynomial.IsRoot.def.mp hζ₀)).1 (Complex.abs_arg_le_pi ζ₀)
  set δ' : ℝ := min (δ / 2) (Real.pi / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ0) (half_pos Real.pi_pos)
  have hδ'_lt_pi : δ' < Real.pi := lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  have hδ'_inv_le : δ'⁻¹ ≤ 2 * δ⁻¹ := by
    rw [show 2 * δ⁻¹ = (δ / 2)⁻¹ by field_simp [hδ0.ne']]
    exact inv_anti₀ (half_pos hδ0) (le_min le_rfl (by linarith))
  have hzero_free' : ∀ ζ : ℂ, Polynomial.eval ζ fℂ = 0 → ζ ∉ symmSector δ' := fun ζ hζ hmem ↦ by
    have hle := (mem_symmSector_iff.mp hmem).2; have hge := (hroots ζ hζ).1
    have hlt_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
    linarith
  set V : ℝ := ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ
  have hV_ge : c₁ * R ^ (-(2 * Real.pi / δ)) * (n : ℝ) ≤ V :=
    hvar_bound hX hsupp hp0 hpn hδ0 hR1 hroots
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : 0 < V := lt_of_lt_of_le
    (mul_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hR_pos _)) hn_pos) hV_ge
  set σ : ℝ := Real.sqrt V
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV_pos
  have hR_split : R ^ (-(2 * Real.pi / δ)) = (R ^ (-(Real.pi / δ))) ^ 2 := by
    rw [← Real.rpow_natCast (R ^ (-(Real.pi / δ))) 2, ← Real.rpow_mul hR_pos.le]
    congr 1; push_cast; ring
  have hn_split : (n : ℝ) = ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast ((n : ℝ) ^ (-(-(1 / 2 : ℝ)))) 2,
      ← Real.rpow_mul hn_pos.le]
    rw [show -(-(1 / 2 : ℝ)) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
  have hlower_sq :
      (Real.sqrt c₁ * R ^ (-(Real.pi / δ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2 ≤ V := by
    calc (Real.sqrt c₁ * R ^ (-(Real.pi / δ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2
        = Real.sqrt c₁ ^ 2 * (R ^ (-(Real.pi / δ))) ^ 2 *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 := by ring
      _ = c₁ * R ^ (-(2 * Real.pi / δ)) * (n : ℝ) := by
          rw [Real.sq_sqrt hc₁_pos.le, ← hR_split, ← hn_split]
      _ ≤ V := hV_ge
  have hσ_ge :
      Real.sqrt c₁ * R ^ (-(Real.pi / δ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ σ := by
    have hnn : 0 ≤ Real.sqrt c₁ * R ^ (-(Real.pi / δ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
      positivity
    nlinarith [Real.sq_sqrt hV_pos.le]
  have hσ_inv_le : σ⁻¹ ≤ (Real.sqrt c₁)⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc σ⁻¹ ≤ (Real.sqrt c₁ * R ^ (-(Real.pi / δ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) hσ_ge
      _ = (Real.sqrt c₁)⁻¹ * (R ^ (-(Real.pi / δ)))⁻¹ * (((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹)⁻¹ := by
          rw [mul_inv, mul_inv]
      _ = (Real.sqrt c₁)⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg hR_pos.le, neg_neg, inv_inv]
  have hclt := hclt_bound hX hsupp hδ'_pos hδ'_lt_pi hV_pos hzero_free' t
  dsimp only at hclt ⊢
  calc |μ.real {ω : Ω | ((X ω : ℝ) - ∫ ω' : Ω, (X ω' : ℝ) ∂μ) / σ ≤ t} -
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)|
      ≤ c₂ * δ'⁻¹ * σ⁻¹ := hclt
    _ ≤ c₂ * (2 * δ⁻¹) * ((Real.sqrt c₁)⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδ'_inv_le hc₂_pos.le)
          hσ_inv_le (inv_nonneg.mpr hσ_pos.le) (by positivity)
    _ = (2 * c₂ / Real.sqrt c₁) * δ⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv]; ring

/-- Corollary 4 (Section 1.1): Littlewood--Offord point-concentration bound.
There exists an absolute constant $c > 0$ such that for every random variable
$X \in \{0, \ldots, n\}$ ($n \geq 1$) with $\mathbb{P}(X = 0) > 0$, $\mathbb{P}(X = n) > 0$, and
all roots $\zeta$ of $f_X$ satisfying $|\arg(\zeta)| \geq \delta$ and
$R^{-1} \leq \|\zeta\| \leq R$, we have
$\sup_{y \in \mathbb{R}} \mathbb{P}(X = y) \leq c \delta^{-1} R^{\pi/\delta} n^{-1/2}$. -/
theorem cor_LwO :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℕ} {n : ℕ} {δ R : ℝ},
        1 ≤ n → Measurable X → (∀ᵐ ω ∂μ, X ω ≤ n) →
        0 < μ.real {ω : Ω | X ω = 0} → 0 < μ.real {ω : Ω | X ω = n} →
        0 < δ → 1 ≤ R →
        (∀ ζ : ℂ, Polynomial.eval ζ ((pgfPoly X μ n).map (algebraMap ℝ ℂ)) = 0 →
          δ ≤ |Complex.arg ζ| ∧ R⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R) →
        ∀ y : ℝ, μ.real {ω : Ω | (X ω : ℝ) = y} ≤
            c * δ⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hgauss_bound⟩ := cor_Gauss_flux
  refine ⟨2 * c₀, mul_pos two_pos hc₀_pos, ?_⟩
  intro Ω _ μ _ X n δ R hn hX hsupp hp0 hpn hδ0 hR1 hroots y
  have hV_pos := variance_pos_of_pos_endpoints hn hX hsupp hp0 hpn
  set m : ℝ := ∫ ω : Ω, (X ω : ℝ) ∂μ
  set σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun ω : Ω ↦ (X ω : ℝ)) μ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV_pos
  set B : ℝ := c₀ * δ⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
  set ν : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hν_null : MeasureTheory.NullSingletonClass ν :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  set t₀ : ℝ := (y - m) / σ
  have hpt_eq : {ω : Ω | (X ω : ℝ) = y} = {ω : Ω | ((X ω : ℝ) - m) / σ = t₀} := by
    ext ω; simp only [Set.mem_ofPred_eq, t₀, div_left_inj₀ hσ_pos.ne', sub_left_inj]
  have hstep : ∀ k : ℕ, μ.real {ω : Ω | (X ω : ℝ) = y} ≤
      (ν.real (Set.Iic t₀) - ν.real (Set.Iic (t₀ - 1 / ((k : ℝ) + 1)))) + 2 * B := fun k ↦ by
    set a_k : ℝ := t₀ - 1 / ((k : ℝ) + 1)
    have ha_lt : a_k < t₀ := by
      simp only [a_k]
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    set S_eq : Set Ω := {ω : Ω | ((X ω : ℝ) - m) / σ = t₀}
    set S_le : Set Ω := {ω : Ω | ((X ω : ℝ) - m) / σ ≤ t₀}
    set S_ak : Set Ω := {ω : Ω | ((X ω : ℝ) - m) / σ ≤ a_k}
    have hmeas_std : Measurable (fun ω ↦ ((X ω : ℝ) - m) / σ) :=
      ((Measurable.of_discrete.comp hX).sub measurable_const).div_const σ
    have hsub1 : S_ak ⊆ S_le := fun _ hω ↦ le_trans hω ha_lt.le
    have hsub2 : S_eq ⊆ S_le \ S_ak := fun ω hω ↦ by
      simp only [S_eq, Set.mem_ofPred_eq] at hω
      exact ⟨by simp only [S_le, Set.mem_ofPred_eq, hω, le_rfl],
        by simp only [S_ak, Set.mem_ofPred_eq, hω, not_le]; exact ha_lt⟩
    have hdiff_eq : μ.real (S_le \ S_ak) = μ.real S_le - μ.real S_ak :=
      MeasureTheory.measureReal_sdiff hsub1 (hmeas_std measurableSet_Iic)
    have hmono : μ.real S_eq ≤ μ.real (S_le \ S_ak) := MeasureTheory.measureReal_mono hsub2
    have hb1 := abs_sub_le_iff.mp (hgauss_bound hn hX hsupp hp0 hpn hδ0 hR1 hroots t₀)
    have hb2 := abs_sub_le_iff.mp (hgauss_bound hn hX hsupp hp0 hpn hδ0 hR1 hroots a_k)
    rw [hpt_eq]; linarith [hb1.1, hb2.2]
  have hlim_zero :
      Tendsto (fun k : ℕ ↦ ν.real (Set.Iic t₀) - ν.real (Set.Iic (t₀ - 1 / ((k : ℝ) + 1))))
        atTop (𝓝 0) := by
    have hmono_seq : Monotone (fun k : ℕ ↦ Set.Iic (t₀ - 1 / ((k : ℝ) + 1))) :=
      fun i j hij x hx ↦ by
      simp only [Set.mem_Iic] at hx ⊢
      have h2 := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hij : (i : ℝ) + 1 ≤ (j : ℝ) + 1)
      linarith
    have hunion_eq : (⋃ k : ℕ, Set.Iic (t₀ - 1 / ((k : ℝ) + 1))) = Set.Iio t₀ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]; constructor
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · intro hx; obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t₀ - x)); refine ⟨k, ?_⟩
        have h1 : 1 < (k : ℝ) * (t₀ - x) := (div_lt_iff₀ (sub_pos.mpr hx)).mp hk
        have hinv : 1 / ((k : ℝ) + 1) ≤ t₀ - x := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; nlinarith
        linarith
    have htend_enn := MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hmono_seq
    have hIio_eq : ν (Set.Iio t₀) = ν (Set.Iic t₀) := calc
      ν (Set.Iio t₀) = ν (Set.Iio t₀) + ν {t₀} := by simp [measure_singleton]
      _ = ν (Set.Iio t₀ ∪ {t₀}) :=
          (MeasureTheory.measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl t₀))
            (measurableSet_singleton t₀)).symm
      _ = ν (Set.Iic t₀) := by rw [Set.Iio_union_right]
    rw [hunion_eq, hIio_eq] at htend_enn
    have htend_real := (ENNReal.tendsto_toReal (measure_ne_top ν (Set.Iic t₀))).comp htend_enn
    simpa [Measure.real, sub_self] using
      (tendsto_const_nhds (x := ν.real (Set.Iic t₀))).sub htend_real
  have hle_twoB : μ.real {ω : Ω | (X ω : ℝ) = y} ≤ 2 * B :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using hlim_zero.add_const (2 * B)) hstep
  calc μ.real {ω : Ω | (X ω : ℝ) = y} ≤ 2 * B := hle_twoB
    _ = 2 * c₀ * δ⁻¹ * R ^ (Real.pi / δ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by simp only [B]; ring

end Papers.arxiv_2102_07699

end

end
