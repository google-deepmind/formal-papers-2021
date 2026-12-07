module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10741.FourierAnalysis

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Support

/-!
# Littlewood--Paley Decomposition, $p$-Type Calculus at Order $0$, and $L^p$ Scaling

This module develops the Littlewood--Paley theory, zero-order $p$-type calculus, and $L^p$
scaling bounds of Ashraf and Jahan (`arXiv:2111.10741`, Section 2) over a nonarchimedean local
field $K$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_10741.pTypeDeriv_zero_eq_self`,
  `Papers.arxiv_2111_10741.pTypeIntegral_zero_eq_self`: $p$-type calculus at $\alpha = 0$.
* `Papers.arxiv_2111_10741.canonicalDyadic_scaling`,
  `Papers.arxiv_2111_10741.hasSum_canonicalDyadic`,
  `Papers.arxiv_2111_10741.norm_pTypeDeriv_invFourierTest_canonicalDyadic_le`: properties of the
  canonical dyadic partition (`Definition 2.8`).
* `Papers.arxiv_2111_10741.lpProjFn_represents_lpProjDist`,
  `Papers.arxiv_2111_10741.lpProjFn_ofLocallyIntegrable`,
  `Papers.arxiv_2111_10741.tendsto_partialSum_lpProjDist`: Littlewood--Paley representation and
  convergence (`Proposition 2.10`).
* `Papers.arxiv_2111_10741.eLpNorm_dilateFn`, `Papers.arxiv_2111_10741.eLpNorm_translateFn`,
  `Papers.arxiv_2111_10741.eLpNorm_count_finset_le_card_rpow`: unified `eLpNorm` scaling and
  finite-support $\ell^t$ bounds.

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 2.3` (`Remark 2.6`, lines 399--401): `pTypeDeriv_zero_eq_self`,
    `pTypeIntegral_zero_eq_self`.
  - `Section 2.4` (`Definition 2.8`, lines 429--443): `canonicalDyadic_scaling`,
    `canonicalDyadic_tsupport_zero`, `canonicalDyadic_tsupport_succ`, `hasSum_canonicalDyadic`,
    `norm_pTypeDeriv_invFourierTest_canonicalDyadic_le`.
  - `Section 2.4` (`Proposition 2.10`, lines 462--497): `lpProjFn_represents_lpProjDist`,
    `lpProjFn_ofLocallyIntegrable`, `tendsto_partialSum_lpProjDist`.

## Formalization Notes

* In `Section 2.4` (`Definition 2.8`, lines 420 and 442), the upper bound on
  $|(\widecheck{\phi}_j)^{\langle s \rangle}(x)|$ is printed with exponent $-j + js$ instead of
  $j + js$; `norm_pTypeDeriv_invFourierTest_canonicalDyadic_le` proves the sharp bound
  $q^{j + js}$.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Pointwise $p$-Type Calculus at $\alpha = 0$ (`Remark 2.6`) -/

section PTypeZero

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma pType_integrand_eq (fc : FundamentalChar K) (α : ℝ) (f : K → ℂ) (x ξ t : K) :
    ((japaneseBracket K ξ ^ α : ℝ) : ℂ) * f t * star (fc.χ (ξ * (t - x))) =
      (((japaneseBracket K ξ ^ α : ℝ) : ℂ) * fc.χ (x * ξ)) * (f t * star (fc.χ (ξ * t))) := by
  have hχ : star (fc.χ (ξ * (t - x))) = fc.χ (x * ξ) * star (fc.χ (ξ * t)) := by
    have h1 : fc.χ (ξ * (t - x)) = fc.χ (ξ * t) * star (fc.χ (x * ξ)) := by
      rw [show ξ * (t - x) = ξ * t + (-(x * ξ)) by ring,
        AddChar.map_add_eq_mul, fc.isSmoothUnitary.apply_neg]
    rw [h1, star_mul, star_star, mul_comm]
  rw [hχ]; ring

/-- At order $\alpha = 0$, every test function $\phi \in S(K)$ admits a pointwise $p$-type
derivative at every $x \in K$. -/
theorem hasPTypeDeriv_zero (fc : FundamentalChar K) {φ : K → ℂ} (hφ : φ ∈ TestSpace K) (x : K) :
    HasPTypeDeriv fc 0 φ x := by
  let μ := TauCeti.localAddHaar K
  have hφ_cont := (TauCeti.mem_localSchwartz_iff.mp hφ).1.continuous
  have hφ_supp := (TauCeti.mem_localSchwartz_iff.mp hφ).2
  have hinner (ξ : K) : Integrable (fun t ↦ φ t * star (fc.χ (ξ * t))) μ := by
    have hc : Continuous (fun t ↦ star (fc.χ (ξ * t))) :=
      continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id))
    exact (hφ_cont.mul hc).integrable_of_hasCompactSupport hφ_supp.mul_right
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · simp_rw [pType_integrand_eq]
    exact (hinner ξ).const_mul _
  · simp_rw [pType_integrand_eq fc 0, integral_const_mul, ← fourierTest_def, Real.rpow_zero,
      Complex.ofReal_one, one_mul, mul_comm (fc.χ (x * _))]
    have hF_mem := fourierTest_mem fc hφ
    have hF_cont := (TauCeti.mem_localSchwartz_iff.mp hF_mem).1.continuous
    have hF_supp := (TauCeti.mem_localSchwartz_iff.mp hF_mem).2
    have hc : Continuous (fun ξ ↦ fc.χ (x * ξ)) :=
      fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id)
    exact (hF_cont.mul hc).integrable_of_hasCompactSupport hF_supp.mul_right

/-- `Remark 2.6`: $\phi^{\langle 0 \rangle}(x) = \phi(x)$ for every $\phi \in S(K)$ and
$x \in K$. -/
theorem pTypeDeriv_zero_eq_self (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TestSpace K) (x : K) :
    pTypeDeriv fc 0 φ x = φ x := by
  rw [pTypeDeriv_def]
  simp_rw [pType_integrand_eq fc 0, integral_const_mul, ← fourierTest_def, Real.rpow_zero,
    Complex.ofReal_one, one_mul, mul_comm (fc.χ (x * _)), ← invFourierTest_def]
  exact congrFun (invFourierTest_fourierTest fc hφ) x

/-- At order $\alpha = 0$, every test function $\phi \in S(K)$ admits a pointwise $p$-type
integral at every $x \in K$. -/
theorem hasPTypeIntegral_zero (fc : FundamentalChar K) {φ : K → ℂ} (hφ : φ ∈ TestSpace K) (x : K) :
    HasPTypeIntegral fc 0 φ x := by
  change HasPTypeDeriv fc (-0) φ x
  rw [neg_zero]
  exact hasPTypeDeriv_zero fc hφ x

/-- `Remark 2.6`: $\phi_{\langle 0 \rangle}(x) = \phi(x)$ for every $\phi \in S(K)$ and
$x \in K$. -/
theorem pTypeIntegral_zero_eq_self (fc : FundamentalChar K) {φ : K → ℂ}
    (hφ : φ ∈ TestSpace K) (x : K) :
    pTypeIntegral fc 0 φ x = φ x := by
  rw [pTypeIntegral_def, neg_zero]
  exact pTypeDeriv_zero_eq_self fc hφ x

end PTypeZero

/-! ### Canonical Dyadic Partition Properties (`Definition 2.8`) -/

section CanonicalDyadicProperties

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma valuationBall_antitone : Antitone (TauCeti.valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
private lemma tsupport_indicator_one_subset {S : Set K} (hS : IsClosed S) :
    tsupport (S.indicator (1 : K → ℂ)) ⊆ S :=
  closure_minimal (fun x hx ↦ by
    by_contra hxS
    rw [Function.mem_support, Set.indicator_of_notMem hxS] at hx
    exact hx rfl) hS

/-- Scaling property of the canonical dyadic partition: for $j \ge 1$ and any uniformizer
$\mathfrak{p}$ ($v_K(\mathfrak{p}) = 1$), $\phi_j(\xi) = \phi_1(\mathfrak{p}^{j-1} \xi)$. -/
theorem canonicalDyadic_scaling {j : ℕ} (hj : 1 ≤ j) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (ξ : K) :
    canonicalDyadic K j ξ = canonicalDyadic K 1 (((ϖ ^ ((j : ℤ) - 1) : Kˣ) : K) * ξ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [canonicalDyadic_succ, canonicalDyadic_succ]
  have hmem : ξ ∈ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) ↔
      (((ϖ ^ (((n + 1 : ℕ) : ℤ) - 1) : Kˣ) : K) * ξ) ∈
        TauCeti.valuationSphere K (-((0 + 1 : ℕ) : ℤ)) := by
    rw [TauCeti.mem_valuationSphere_iff, TauCeti.mem_valuationSphere_iff, map_mul,
      TauCeti.normalizedValuationWithZero_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
      ← WithZero.exp_eq_coe_ofAdd]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [map_zero, mul_zero]
      exact ⟨fun h ↦ (WithZero.exp_ne_zero.symm h).elim,
        fun h ↦ (WithZero.exp_ne_zero.symm h).elim⟩
    · have hξ_exp : TauCeti.normalizedValuationWithZero K ξ =
          WithZero.exp (TauCeti.normalizedValuation K (Units.mk0 ξ hξ)).toAdd := by
        have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 ξ hξ)
        rw [Units.val_mk0] at hc
        rw [hc, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
      rw [hξ_exp, ← WithZero.exp_add, WithZero.exp_inj, WithZero.exp_inj]
      push_cast; omega
  by_cases hξs : ξ ∈ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))
  · rw [Set.indicator_of_mem hξs, Set.indicator_of_mem (hmem.mp hξs)]; rfl
  · rw [Set.indicator_of_notMem hξs, Set.indicator_of_notMem (mt hmem.mpr hξs)]

/-- Support containment for $\phi_0$:
$\mathrm{supp}\,\phi_0 \subseteq \{\xi \in K : |\xi|_K < q\}$. -/
theorem canonicalDyadic_tsupport_zero :
    tsupport (canonicalDyadic K 0) ⊆ {ξ : K | localAbs K ξ < residueCard K} := by
  rw [canonicalDyadic_zero]
  refine (tsupport_indicator_one_subset (isCompact_valuationBall (K := K) 0).isClosed).trans ?_
  intro ξ hξ
  rw [Set.mem_ofPred_eq, localAbs_def, residueCard_def]
  have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hξ
  rw [neg_zero, zpow_zero] at hle
  have hlt : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  exact lt_of_le_of_lt (by exact_mod_cast hle) hlt

/-- Support containment for $\phi_j$ ($j \ge 1$):
$\mathrm{supp}\,\phi_j \subseteq \{\xi \in K : q^{j-1} < |\xi|_K < q^{j+1}\}$. -/
theorem canonicalDyadic_tsupport_succ {j : ℕ} (hj : 1 ≤ j) :
    tsupport (canonicalDyadic K j) ⊆
      {ξ : K | residueCard K ^ ((j : ℤ) - 1) < localAbs K ξ ∧
        localAbs K ξ < residueCard K ^ ((j : ℤ) + 1)} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [canonicalDyadic_succ]
  have hs_closed : IsClosed (TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))) := by
    rw [TauCeti.valuationSphere_eq_sdiff]
    exact (isCompact_valuationBall _).isClosed.sdiff (isOpen_valuationBall _)
  refine (tsupport_indicator_one_subset hs_closed).trans ?_
  intro ξ hξ
  have habs := TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hξ
  rw [neg_neg] at habs
  have hq : 1 < residueCard K := one_lt_residueCard K
  have heq : localAbs K ξ = residueCard K ^ ((n + 1 : ℕ) : ℤ) := by
    rw [localAbs_def, habs, NNRat.cast_zpow, NNRat.cast_natCast, residueCard_def]
  rw [Set.mem_ofPred_eq, heq]
  exact ⟨zpow_lt_zpow_right₀ hq (by omega), zpow_lt_zpow_right₀ hq (by omega)⟩

/-- Pointwise partition of unity: $\sum_{j=0}^\infty \phi_j(\xi) = 1$ for every $\xi \in K$. -/
theorem hasSum_canonicalDyadic (ξ : K) :
    HasSum (fun j : ℕ ↦ canonicalDyadic K j ξ) 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · convert hasSum_single (0 : ℕ) (fun j hj ↦ ?_)
    · rw [canonicalDyadic_zero, Set.indicator_of_mem (TauCeti.zero_mem_valuationBall 0),
        Pi.one_apply]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [canonicalDyadic_succ, Set.indicator_of_notMem (TauCeti.zero_notMem_valuationSphere _)]
  · set k : ℤ := (TauCeti.normalizedValuation K (Units.mk0 ξ hξ)).toAdd
    have hξ_exp : TauCeti.normalizedValuationWithZero K ξ = WithZero.exp k := by
      have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 ξ hξ)
      rw [Units.val_mk0] at hc
      rw [hc, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    by_cases hk : 0 ≤ k
    · convert hasSum_single (0 : ℕ) (fun j hj ↦ ?_)
      · have h0 : ξ ∈ TauCeti.valuationBall K 0 :=
          Or.inr (hξ_exp ▸ WithZero.exp_le_exp.mpr hk)
        rw [canonicalDyadic_zero, Set.indicator_of_mem h0, Pi.one_apply]
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hnot : ξ ∉ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
          rw [TauCeti.mem_valuationSphere_iff, hξ_exp, WithZero.exp_inj]; omega
        rw [canonicalDyadic_succ, Set.indicator_of_notMem hnot]
    · push Not at hk
      set m : ℕ := (-k).toNat - 1
      have hm_eq : -((m + 1 : ℕ) : ℤ) = k := by
        have hnat : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        have hge1 : 1 ≤ (-k).toNat := by omega
        dsimp only [m]
        rw [Nat.sub_add_cancel hge1, hnat, neg_neg]
      convert hasSum_single (m + 1) (fun j hj ↦ ?_)
      · have hm_mem : ξ ∈ TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ)) := by
          rw [TauCeti.mem_valuationSphere_iff, hξ_exp, hm_eq]
        rw [canonicalDyadic_succ, Set.indicator_of_mem hm_mem, Pi.one_apply]
      · cases j with
        | zero =>
          have hnot0 : ξ ∉ TauCeti.valuationBall K 0 := by
            intro hmem0
            rcases hmem0 with rfl | hk0
            · exact hξ rfl
            · rw [hξ_exp, WithZero.exp_le_exp] at hk0; omega
          rw [canonicalDyadic_zero, Set.indicator_of_notMem hnot0]
        | succ n =>
          have hnotn : ξ ∉ TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
            rw [TauCeti.mem_valuationSphere_iff, hξ_exp, WithZero.exp_inj]
            intro heq; apply hj; congr 1; omega
          rw [canonicalDyadic_succ, Set.indicator_of_notMem hnotn]

section CanonicalDyadicPType

variable [MeasurableSpace K] [BorelSpace K]

private lemma pTypeDeriv_invFourierTest_eq (fc : FundamentalChar K) (s : ℝ)
    {φ : K → ℂ} (hφ : φ ∈ TestSpace K) (x : K) :
    HasPTypeDeriv fc s (invFourierTest fc φ) x ∧
      pTypeDeriv fc s (invFourierTest fc φ) x =
        ∫ ξ, ((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) * φ ξ
          ∂(TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  have hφ_inv := invFourierTest_mem fc hφ
  have hφ_inv_cont := (TauCeti.mem_localSchwartz_iff.mp hφ_inv).1.continuous
  have hφ_inv_supp := (TauCeti.mem_localSchwartz_iff.mp hφ_inv).2
  have hinner (ξ : K) :
      Integrable (fun t ↦ invFourierTest fc φ t * star (fc.χ (ξ * t))) μ := by
    have hc : Continuous (fun t ↦ star (fc.χ (ξ * t))) :=
      continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id))
    exact (hφ_inv_cont.mul hc).integrable_of_hasCompactSupport hφ_inv_supp.mul_right
  have houter_eq (ξ : K) :
      (∫ t, ((japaneseBracket K ξ ^ s : ℝ) : ℂ) * invFourierTest fc φ t *
        star (fc.χ (ξ * (t - x))) ∂μ) =
        ((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) * φ ξ := by
    simp_rw [pType_integrand_eq]
    rw [integral_const_mul, ← fourierTest_def, congrFun (fourierTest_invFourierTest fc hφ) ξ,
      mul_assoc]
  have hφ_cont := (TauCeti.mem_localSchwartz_iff.mp hφ).1.continuous
  have hφ_supp := (TauCeti.mem_localSchwartz_iff.mp hφ).2
  have hjb_cont : Continuous (fun ξ : K ↦ ((japaneseBracket K ξ ^ s : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    have habs_cont : Continuous (localAbs K) := by
      rw [continuous_iff_continuousAt]; intro ξ₀
      rcases eq_or_ne ξ₀ 0 with rfl | hξ₀
      · rw [ContinuousAt, localAbs_zero, Metric.tendsto_nhds]; intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_residueCard K))
        filter_upwards [(isOpen_valuationBall (K := K) (N : ℤ)).mem_nhds
          (TauCeti.zero_mem_valuationBall _)] with ξ hξ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (localAbs_nonneg K ξ)]
        have hle1 : localAbs K ξ ≤ residueCard K ^ (-(N : ℤ)) := by
          have hval : (TauCeti.normalizedAbsoluteValue K ξ : ℝ) ≤
              (((Nat.card 𝓀[K] : ℚ≥0) ^ (-(N : ℤ)) : ℚ≥0) : ℝ) := by
            exact_mod_cast TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hξ
          rw [localAbs_def, residueCard_def]
          simpa using hval
        rw [zpow_neg, zpow_natCast, ← inv_pow] at hle1
        exact lt_of_le_of_lt hle1 hN
      · set k := (TauCeti.normalizedValuation K (Units.mk0 ξ₀ hξ₀)).toAdd
        have hξ₀_ball : ξ₀ ∈ TauCeti.valuationSphere K k := by
          rw [TauCeti.mem_valuationSphere_iff]
          have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 ξ₀ hξ₀)
          rw [Units.val_mk0] at hc; rw [hc, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
        have hξ₀_abs := TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hξ₀_ball
        have hev : localAbs K =ᶠ[𝓝 ξ₀] fun _ ↦ localAbs K ξ₀ := by
          filter_upwards [((isOpen_valuationBall (k + 1)).vadd ξ₀).mem_nhds
            ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with ξ ⟨u, hu, hxu⟩
          have hξ_eq : ξ = ξ₀ + u := by
            have := hxu; dsimp only at this; rw [vadd_eq_add] at this; exact this.symm
          have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
            exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
          have hlt : TauCeti.normalizedAbsoluteValue K u < TauCeti.normalizedAbsoluteValue K ξ₀
              := by
            rw [hξ₀_abs]
            exact lt_of_le_of_lt (TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hu)
              (zpow_lt_zpow_right₀ hq1 (by omega))
          have hsum_abs : TauCeti.normalizedAbsoluteValue K (ξ₀ + u) =
              TauCeti.normalizedAbsoluteValue K ξ₀ := by
            refine le_antisymm ((TauCeti.isNonarchimedean_normalizedAbsoluteValue ξ₀ u).trans
              (max_le le_rfl hlt.le)) (not_lt.mp fun hlt2 ↦ ?_)
            have hle2 := TauCeti.isNonarchimedean_normalizedAbsoluteValue (ξ₀ + u) (-u)
            have hm1 : TauCeti.normalizedAbsoluteValue K (-1) = 1 :=
              NNRat.cast_injective
                (by simpa [localAbs_def] using (localAbs_neg K 1).trans (localAbs_one K))
            rw [add_neg_cancel_right, show (-u : K) = (-1 : K) * u by ring, map_mul,
              hm1, one_mul] at hle2
            exact not_lt_of_ge hle2 (max_lt hlt2 hlt)
          rw [hξ_eq, localAbs_def, localAbs_def, hsum_abs]
        exact hev.continuousAt
    exact (continuous_const.max habs_cont).rpow_const fun ξ ↦ Or.inl (japaneseBracket_pos K ξ).ne'
  have hχ_cont : Continuous (fun ξ : K ↦ fc.χ (x * ξ)) :=
    fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id)
  refine ⟨⟨fun ξ ↦ ?_, ?_⟩, ?_⟩
  · simp_rw [pType_integrand_eq fc s]; exact (hinner ξ).const_mul _
  · exact (((hjb_cont.mul hχ_cont).mul hφ_cont).integrable_of_hasCompactSupport
      hφ_supp.mul_left).congr (Filter.Eventually.of_forall fun ξ ↦ (houter_eq ξ).symm)
  · rw [pTypeDeriv_def]; congr 1; ext ξ; exact houter_eq ξ

/-- Pointwise $s$-order $p$-type differentiability of $\widecheck{\phi}_j$ for every
$s \in \mathbb{R}$, $j \in \mathbb{N}_0$, and $x \in K$. -/
theorem hasPTypeDeriv_invFourierTest_canonicalDyadic (fc : FundamentalChar K) (s : ℝ)
    (j : ℕ) (x : K) :
    HasPTypeDeriv fc s (invFourierTest fc (canonicalDyadic K j)) x :=
  (pTypeDeriv_invFourierTest_eq fc s (canonicalDyadic_mem_testSpace K j) x).1

/-- Pointwise $s$-order $p$-type derivative bound
$\|(\widecheck{\phi}_j)^{\langle s \rangle}(x)\| \le q^{j + js}$ for all $s \in \mathbb{R}$,
$j \in \mathbb{N}_0$, and $x \in K$. -/
theorem norm_pTypeDeriv_invFourierTest_canonicalDyadic_le (fc : FundamentalChar K) (s : ℝ)
    (j : ℕ) (x : K) :
    ‖pTypeDeriv fc s (invFourierTest fc (canonicalDyadic K j)) x‖ ≤
      residueCard K ^ ((j : ℝ) + (j : ℝ) * s) := by
  rw [(pTypeDeriv_invFourierTest_eq fc s (canonicalDyadic_mem_testSpace K j) x).2]
  let μ := TauCeti.localAddHaar K
  have hint_lhs : Integrable
      (fun ξ ↦ ‖((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) *
        canonicalDyadic K j ξ‖) μ := by
    have h := (pTypeDeriv_invFourierTest_eq fc s (canonicalDyadic_mem_testSpace K j) x).1.2.norm
    refine h.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    congr 1
    simp_rw [pType_integrand_eq]
    rw [integral_const_mul, ← fourierTest_def,
      congrFun (fourierTest_invFourierTest fc (canonicalDyadic_mem_testSpace K j)) ξ, mul_assoc]
  cases j with
  | zero =>
    have hpt (ξ : K) :
        ‖((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) * canonicalDyadic K 0 ξ‖ ≤
          (TauCeti.valuationBall K 0).indicator (fun _ ↦ (1 : ℝ)) ξ := by
      rw [canonicalDyadic_zero]
      by_cases hξ : ξ ∈ TauCeti.valuationBall K 0
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Pi.one_apply, mul_one,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (Real.rpow_nonneg (japaneseBracket_pos K ξ).le s),
          fc.isSmoothUnitary.2.1 (x * ξ), mul_one]
        have habs : localAbs K ξ ≤ 1 := by
          have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hξ
          rw [neg_zero, zpow_zero] at hle
          rw [localAbs_def]; exact_mod_cast hle
        have hjb : japaneseBracket K ξ = 1 := max_eq_left habs
        rw [hjb, Real.one_rpow]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero, norm_zero]
    have hint_rhs : Integrable ((TauCeti.valuationBall K 0).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrableOn_const (isCompact_valuationBall 0).measure_ne_top).integrable_indicator
        (isOpen_valuationBall 0).measurableSet
    calc ‖∫ ξ, ((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) *
            canonicalDyadic K 0 ξ ∂μ‖
      _ ≤ ∫ ξ, ‖((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) *
            canonicalDyadic K 0 ξ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, (TauCeti.valuationBall K 0).indicator (fun _ ↦ (1 : ℝ)) ξ ∂μ :=
            integral_mono hint_lhs hint_rhs hpt
      _ = 1 := by
            rw [integral_indicator_const _ (isOpen_valuationBall 0).measurableSet,
              smul_eq_mul, mul_one, localAddHaar_real_valuationBall, neg_zero, zpow_zero]
      _ = residueCard K ^ (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * s) := by simp
  | succ n =>
    set S := TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))
    have hS_meas : MeasurableSet S :=
      ((isOpen_valuationBall _).sdiff (isCompact_valuationBall _).isClosed).measurableSet.congr
        (TauCeti.valuationSphere_eq_sdiff _).symm
    have hS_sub : S ⊆ TauCeti.valuationBall K (-((n + 1 : ℕ) : ℤ)) := by
      dsimp only [S]
      rw [TauCeti.valuationSphere_eq_sdiff]
      exact Set.sdiff_subset
    have hS_fin : μ S ≠ ⊤ :=
      ne_top_of_le_ne_top
        ((isCompact_valuationBall (K := K) (-((n + 1 : ℕ) : ℤ))).measure_ne_top (μ := μ))
        (measure_mono hS_sub)
    have hpt (ξ : K) :
        ‖((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) * canonicalDyadic K (n + 1) ξ‖ ≤
          S.indicator (fun _ ↦ residueCard K ^ (((n + 1 : ℕ) : ℝ) * s)) ξ := by
      rw [canonicalDyadic_succ]
      by_cases hξ : ξ ∈ S
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, Pi.one_apply, mul_one,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (Real.rpow_nonneg (japaneseBracket_pos K ξ).le s),
          fc.isSmoothUnitary.2.1 (x * ξ), mul_one]
        have habs := TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hξ
        rw [neg_neg] at habs
        have habs_real : localAbs K ξ = residueCard K ^ ((n + 1 : ℕ) : ℝ) := by
          rw [localAbs_def, habs, NNRat.cast_zpow, NNRat.cast_natCast, residueCard_def,
            zpow_natCast, Real.rpow_natCast]
        have hge1 : 1 ≤ residueCard K ^ ((n + 1 : ℕ) : ℝ) :=
          Real.one_le_rpow (one_lt_residueCard K).le (Nat.cast_nonneg _)
        have hjb : japaneseBracket K ξ = residueCard K ^ ((n + 1 : ℕ) : ℝ) := by
          rw [japaneseBracket_def, habs_real, max_eq_right hge1]
        rw [hjb, ← Real.rpow_mul (residueCard_pos K).le]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, mul_zero, norm_zero]
    have hint_rhs : Integrable
        (S.indicator (fun _ ↦ residueCard K ^ (((n + 1 : ℕ) : ℝ) * s))) μ :=
      (integrableOn_const hS_fin).integrable_indicator hS_meas
    have hvol_le : μ.real S ≤ residueCard K ^ ((n + 1 : ℕ) : ℝ) := by
      have hmono := ENNReal.toReal_mono
        ((isCompact_valuationBall (K := K) (-((n + 1 : ℕ) : ℤ))).measure_ne_top (μ := μ))
        (measure_mono hS_sub)
      rw [← Measure.real, ← Measure.real, localAddHaar_real_valuationBall, neg_neg] at hmono
      exact_mod_cast hmono
    calc ‖∫ ξ, ((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) *
            canonicalDyadic K (n + 1) ξ ∂μ‖
      _ ≤ ∫ ξ, ‖((japaneseBracket K ξ ^ s : ℝ) : ℂ) * fc.χ (x * ξ) *
            canonicalDyadic K (n + 1) ξ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, S.indicator (fun _ ↦ residueCard K ^ (((n + 1 : ℕ) : ℝ) * s)) ξ ∂μ :=
            integral_mono hint_lhs hint_rhs hpt
      _ = μ.real S * residueCard K ^ (((n + 1 : ℕ) : ℝ) * s) := by
            rw [integral_indicator_const _ hS_meas, smul_eq_mul]
      _ ≤ residueCard K ^ ((n + 1 : ℕ) : ℝ) * residueCard K ^ (((n + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_right hvol_le (Real.rpow_nonneg (residueCard_pos K).le _)
      _ = residueCard K ^ (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * s) := by
            rw [← Real.rpow_add (residueCard_pos K)]

end CanonicalDyadicPType

end CanonicalDyadicProperties

/-! ### Littlewood--Paley Representation and Convergence (`Proposition 2.10`) -/

section LittlewoodPaley

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_valuationBall_subset_of_mem_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ m : ℤ, TauCeti.valuationBall K m ⊆ U := by
  let e : K ≃ₜ (Fin 1 → K) := (Homeomorph.funUnique (Fin 1) K).symm
  have hU1 : e.symm ⁻¹' U ∈ 𝓝 (0 : Fin 1 → K) := by
    refine e.symm.continuous.continuousAt.preimage_mem_nhds ?_
    simpa [e] using hU
  obtain ⟨m, hm⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hU1
  refine ⟨m, fun x hx ↦ ?_⟩
  have hx1 : e x ∈ TauCeti.localLatticeBox K 1 m :=
    TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx
  simpa [e] using hm hx1

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_valuationBall_invariant_of_mem_testSpace {φ : K → ℂ} (hφ : φ ∈ TestSpace K) :
    ∃ m : ℤ, ∀ (z : K) {u : K}, u ∈ TauCeti.valuationBall K m → φ (z + u) = φ z := by
  classical
  rcases TauCeti.mem_localSchwartz_iff.mp hφ with ⟨hφ_lc, hφ_supp⟩
  have hconst_nhds (z : K) : ∃ m : ℤ, ∀ u ∈ TauCeti.valuationBall K m, φ (z + u) = φ z := by
    have hev : {y : K | φ y = φ z} ∈ 𝓝 (z + 0) := by
      rw [add_zero]; exact hφ_lc.eventually_eq z
    have hcont : ContinuousAt (fun u : K ↦ z + u) 0 :=
      (continuous_const.add continuous_id).continuousAt
    obtain ⟨m, hm⟩ := exists_valuationBall_subset_of_mem_nhds_zero (hcont.preimage_mem_nhds hev)
    exact ⟨m, fun u hu ↦ hm hu⟩
  choose m hm using hconst_nhds
  obtain ⟨t₀, -, ht₀_cov⟩ := hφ_supp.isCompact.elim_nhds_subcover
    (fun z ↦ z +ᵥ TauCeti.valuationBall K (m z)) fun z _ ↦
    ((isOpen_valuationBall (m z)).vadd z).mem_nhds ⟨0, TauCeti.zero_mem_valuationBall _, add_zero z⟩
  let n : ℤ := (insert (0 : K) t₀).sup' (Finset.insert_nonempty _ t₀) m
  refine ⟨n, fun z {u} hu ↦ ?_⟩
  by_cases hz_cov : ∃ w ∈ t₀, z ∈ w +ᵥ TauCeti.valuationBall K (m w)
  · rcases hz_cov with ⟨w, hw, v, hv, rfl⟩
    have hu_mw : u ∈ TauCeti.valuationBall K (m w) :=
      valuationBall_antitone (Finset.le_sup' m (Finset.mem_insert_of_mem hw)) hu
    dsimp only; rw [vadd_eq_add, add_assoc]
    rw [hm w (v + u) (TauCeti.add_mem_valuationBall hv hu_mw), hm w v hv]
  · have hz0 : φ z = 0 := by_contra fun hfz ↦ by
      rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport φ hfz)) with ⟨w, hw, hzw⟩
      exact hz_cov ⟨w, hw, hzw⟩
    have hzu0 : φ (z + u) = 0 := by_contra fun hfzu ↦ by
      rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport φ hfzu)) with ⟨w, hw, v, hv, hwv⟩
      have hu_mw : u ∈ TauCeti.valuationBall K (m w) :=
        valuationBall_antitone (Finset.le_sup' m (Finset.mem_insert_of_mem hw)) hu
      refine hz_cov ⟨w, hw, v - u, ?_, ?_⟩
      · rw [sub_eq_add_neg]
        exact TauCeti.add_mem_valuationBall hv (TauCeti.neg_mem_valuationBall hu_mw)
      · dsimp only at hwv ⊢; rw [vadd_eq_add] at hwv ⊢
        calc w + (v - u) = (w + v) - u := by abel
          _ = (z + u) - u := by rw [hwv]
          _ = z := by abel
    rw [hzu0, hz0]

/-- The Littlewood--Paley function representative $(\Delta_j u)(x)$ is locally constant on $K$. -/
theorem isLocallyConstant_lpProjFn (fc : FundamentalChar K) (j : ℕ) (u : DistributionSpace K) :
    IsLocallyConstant (lpProjFn fc j u) := by
  obtain ⟨m, hm⟩ := exists_valuationBall_invariant_of_mem_testSpace
    (invFourierTestElem fc (canonicalDyadicElem K j)).2
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  filter_upwards [((isOpen_valuationBall m).vadd x₀).mem_nhds
    ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with x ⟨v, hv, hxv⟩
  have hx_eq : x = x₀ + v := by
    have := hxv; dsimp only at this; rw [vadd_eq_add] at this; exact this.symm
  rw [hx_eq]
  have heq : translateTest (x₀ + v) (invFourierTestElem fc (canonicalDyadicElem K j)) =
      translateTest x₀ (invFourierTestElem fc (canonicalDyadicElem K j)) := by
    ext t
    simp only [translateTest_apply]
    have hsub : t - (x₀ + v) = (t - x₀) + (-v) := by abel
    rw [hsub]
    exact hm (t - x₀) (TauCeti.neg_mem_valuationBall hv)
  rw [lpProjFn_def, lpProjFn_def, heq]

/-- Continuity of the Littlewood--Paley function representative $\Delta_j u$. -/
theorem continuous_lpProjFn (fc : FundamentalChar K) (j : ℕ) (u : DistributionSpace K) :
    Continuous (lpProjFn fc j u) :=
  (isLocallyConstant_lpProjFn fc j u).continuous

/-- Local integrability of the Littlewood--Paley function representative $\Delta_j u$. -/
theorem locallyIntegrable_lpProjFn (fc : FundamentalChar K) (j : ℕ) (u : DistributionSpace K) :
    LocallyIntegrable (lpProjFn fc j u) (TauCeti.localAddHaar K) :=
  (continuous_lpProjFn fc j u).locallyIntegrable

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_coset_representatives_valuationBall (C : Set K) (hC : IsCompact C) (m : ℤ) :
    ∃ s : Finset K,
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ TauCeti.valuationBall K m) (b +ᵥ TauCeti.valuationBall K m)) ∧
      C ⊆ ⋃ a ∈ s, (a +ᵥ TauCeti.valuationBall K m) := by
  classical
  let L := TauCeti.valuationBallAddSubgroup K m
  let q : K → K ⧸ L := QuotientAddGroup.mk
  have hL_open : IsOpen (L : Set K) := isOpen_valuationBall m
  have hdisc : DiscreteTopology (K ⧸ L) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : q '' (L : Set K) = {(0 : K ⧸ L)} := by
      ext y; simp only [mem_image, SetLike.mem_coe, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨0, L.zero_mem, rfl⟩⟩
    rw [← himg]; exact QuotientAddGroup.isOpenMap_coe _ hL_open
  have hfin_q : (q '' C).Finite := (hC.image continuous_quotient_mk').finite_of_discrete
  have hrep : ∀ c : K ⧸ L, ∃ a : K, q a = c := Quotient.exists_rep
  choose rep hrep_spec using hrep
  refine ⟨hfin_q.toFinset.image rep, fun a ha b hb hab ↦ ?_, fun x hxC ↦ ?_⟩
  · rw [Set.disjoint_left]; intro x hxa hxb
    rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
    rcases hxa with ⟨u, hu, hux⟩
    rcases hxb with ⟨v, hv, hvx⟩
    have hdiff : rep cb - rep ca ∈ L := by
      have hsub : rep cb - rep ca = u - v := by
        dsimp only at hux hvx; rw [vadd_eq_add] at hux hvx; linear_combination hvx - hux
      rw [hsub]; exact L.sub_mem hu hv
    have hcab : ca = cb := by
      rw [← hrep_spec ca, ← hrep_spec cb]
      refine QuotientAddGroup.eq.mpr ?_
      rwa [← sub_eq_neg_add]
    exact hab (congrArg rep hcab)
  · refine mem_iUnion₂.mpr ⟨rep (q x),
      Finset.mem_image_of_mem rep (hfin_q.mem_toFinset.mpr ⟨x, hxC, rfl⟩), ?_⟩
    have hdiff : -rep (q x) + x ∈ L := QuotientAddGroup.eq.mp (hrep_spec (q x))
    refine ⟨-rep (q x) + x, hdiff, ?_⟩
    dsimp only; rw [vadd_eq_add]; abel

/-- The smooth function `lpProjFn fc j u` represents the distribution `lpProjDist fc j u`:
$\langle \Lambda_{\Delta_j u}, \psi \rangle = \langle \Delta_j u, \psi \rangle$ for all
$\psi \in S(K)$. -/
theorem lpProjFn_represents_lpProjDist (fc : FundamentalChar K) (j : ℕ)
    (u : DistributionSpace K) :
    ofLocallyIntegrable (lpProjFn fc j u) (locallyIntegrable_lpProjFn fc j u) =
      lpProjDist fc j u := by
  ext ψ
  rw [ofLocallyIntegrable_apply, lpProjDist_apply]
  let μ := TauCeti.localAddHaar K
  let η : TestSpace K := invFourierTestElem fc (canonicalDyadicElem K j)
  obtain ⟨m₁, hm₁⟩ := exists_valuationBall_invariant_of_mem_testSpace η.2
  obtain ⟨m₂, hm₂⟩ := exists_valuationBall_invariant_of_mem_testSpace ψ.2
  let m : ℤ := max m₁ m₂
  have hm₁' : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m → η.1 (z + v) = η.1 z :=
    fun z {_} hv ↦ hm₁ z (valuationBall_antitone (le_max_left m₁ m₂) hv)
  have hm₂' : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m → ψ.1 (z + v) = ψ.1 z :=
    fun z {_} hv ↦ hm₂ z (valuationBall_antitone (le_max_right m₁ m₂) hv)
  obtain ⟨s, hdisj, hcov⟩ := exists_coset_representatives_valuationBall
    (tsupport ψ.1) (TauCeti.mem_localSchwartz_iff.mp ψ.2).2.isCompact m
  have hcoset_int (g : K → ℂ)
      (hg : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m → g (z + v) = g z) :
      ∫ x, g x * ψ.1 x ∂μ = ∑ a ∈ s, ((μ.real (TauCeti.valuationBall K m) : ℂ) * ψ.1 a) * g a := by
    have hpt (x : K) : g x * ψ.1 x =
        ∑ a ∈ s, (g a * ψ.1 a) *
          (a +ᵥ TauCeti.valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) x := by
      by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ TauCeti.valuationBall K m
      · rcases hxs with ⟨a, ha, hxa⟩
        rcases hxa with ⟨v, hv, hvx⟩
        have hx_eq : x = a + v := by
          have := hvx; dsimp only at this; rw [vadd_eq_add] at this; exact this.symm
        rw [hx_eq, hg a hv, hm₂' a hv, Finset.sum_eq_single a]
        · rw [Set.indicator_of_mem (⟨v, hv, rfl⟩ : a + v ∈ a +ᵥ TauCeti.valuationBall K m), mul_one]
        · intro b hb hba
          have hv_mem : a + v ∈ (a +ᵥ TauCeti.valuationBall K m : Set K) := ⟨v, hv, rfl⟩
          have hnot : a + v ∉ (b +ᵥ TauCeti.valuationBall K m : Set K) :=
            Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hv_mem
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro ha'; exact (ha' ha).elim
      · push Not at hxs
        have hψ0 : ψ.1 x = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ by
          rcases mem_iUnion₂.mp (hcov hx) with ⟨a, ha, hxa⟩; exact hxs a ha hxa
        rw [hψ0, mul_zero, Eq.comm]
        exact Finset.sum_eq_zero fun a ha ↦ by rw [Set.indicator_of_notMem (hxs a ha), mul_zero]
    have hint_term (a : K) (_ : a ∈ s) :
        Integrable (fun x ↦ (g a * ψ.1 a) *
          (a +ᵥ TauCeti.valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) x) μ :=
      Integrable.const_mul ((integrableOn_const
        ((isCompact_valuationBall m).vadd a).measure_ne_top).integrable_indicator
        ((isOpen_valuationBall m).vadd a).measurableSet) _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum s hint_term]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul,
      integral_indicator_const _ ((isOpen_valuationBall m).vadd a).measurableSet,
      Complex.real_smul, mul_one, measureReal_def, measure_vadd, ← measureReal_def]
    ring
  have hlhs : ∫ x, lpProjFn fc j u x * ψ.1 x ∂μ =
      u (∑ a ∈ s, ((μ.real (TauCeti.valuationBall K m) : ℂ) * ψ.1 a) • translateTest a η) := by
    have hinv_lp : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m →
        lpProjFn fc j u (z + v) = lpProjFn fc j u z := by
      intro z v hv
      have heq : translateTest (z + v) η = translateTest z η := by
        ext t; simp only [translateTest_apply]
        rw [show t - (z + v) = (t - z) + (-v) by abel]
        exact hm₁' (t - z) (TauCeti.neg_mem_valuationBall hv)
      rw [lpProjFn_def, lpProjFn_def, heq]
    rw [hcoset_int (lpProjFn fc j u) hinv_lp, _root_.map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul, lpProjFn_def]
  rw [hlhs]
  congr 1
  ext t
  rw [Submodule.coe_sum, Finset.sum_apply]
  have hrhs_sum :
      (∑ a ∈ s, (((μ.real (TauCeti.valuationBall K m) : ℂ) * ψ.1 a) • translateTest a η).1 t) =
        ∫ x, η.1 (t - x) * ψ.1 x ∂μ := by
    have hinv_η : ∀ (z : K) {v : K}, v ∈ TauCeti.valuationBall K m →
        η.1 (t - (z + v)) = η.1 (t - z) := by
      intro z v hv
      rw [show t - (z + v) = (t - z) + (-v) by abel]
      exact hm₁' (t - z) (TauCeti.neg_mem_valuationBall hv)
    rw [hcoset_int (fun x ↦ η.1 (t - x)) hinv_η]
    rfl
  rw [hrhs_sum, coe_fourierTestElem, fourierTest_def]
  simp_rw [mulLocallyConstantTest_apply, coe_invFourierTestElem, invFourierTest_def]
  have hint_expand :
      (∫ ξ, canonicalDyadic K j ξ * (∫ x, ψ.1 x * fc.χ (ξ * x) ∂μ) *
        star (fc.χ (t * ξ)) ∂μ) =
        ∫ ξ, ∫ x, canonicalDyadic K j ξ * (ψ.1 x * fc.χ (ξ * x)) *
          star (fc.χ (t * ξ)) ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_mul_const]
  rw [hint_expand]
  have hφ_int := (TauCeti.localSchwartz_integrable μ (canonicalDyadic_mem_testSpace K j)).norm
  have hψ_int := (TauCeti.localSchwartz_integrable μ ψ.2).norm
  have hφ_cont := (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K
              j)).1.continuous
  have hψ_cont := (TauCeti.mem_localSchwartz_iff.mp ψ.2).1.continuous
  have hχ1_cont : Continuous (fun p : K × K ↦ fc.χ (p.1 * p.2)) :=
    fc.isSmoothUnitary.1.comp (continuous_fst.mul continuous_snd)
  have hχ2_cont : Continuous (fun p : K × K ↦ star (fc.χ (t * p.1))) :=
    continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_fst))
  have hint_prod : Integrable
      (Function.uncurry fun ξ x ↦
        canonicalDyadic K j ξ * (ψ.1 x * fc.χ (ξ * x)) * star (fc.χ (t * ξ))) (μ.prod μ) := by
    refine (hφ_int.mul_prod hψ_int).mono'
      (((hφ_cont.comp continuous_fst).mul
        ((hψ_cont.comp continuous_snd).mul hχ1_cont)).mul hχ2_cont |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    have hunit2 : ‖star (fc.χ (t * p.1))‖ = 1 := by
      rw [norm_star]; exact fc.isSmoothUnitary.2.1 (t * p.1)
    rw [norm_mul, norm_mul, norm_mul, fc.isSmoothUnitary.2.1 (p.1 * p.2), hunit2, mul_one, mul_one]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hinner_eq :
      (∫ ξ, canonicalDyadic K j ξ * (ψ.1 x * fc.χ (ξ * x)) * star (fc.χ (t * ξ)) ∂μ) =
        ψ.1 x * invFourierTest fc (canonicalDyadic K j) (x - t) := by
    rw [invFourierTest_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hphase : fc.χ (ξ * x) * star (fc.χ (t * ξ)) = fc.χ ((x - t) * ξ) := by
      rw [← fc.isSmoothUnitary.apply_neg, ← AddChar.map_add_eq_mul]
      congr 1; ring
    calc canonicalDyadic K j ξ * (ψ.1 x * fc.χ (ξ * x)) * star (fc.χ (t * ξ))
      _ = ψ.1 x * (canonicalDyadic K j ξ * (fc.χ (ξ * x) * star (fc.χ (t * ξ)))) := by ring
      _ = ψ.1 x * (canonicalDyadic K j ξ * fc.χ ((x - t) * ξ)) := by rw [hphase]
  rw [hinner_eq]
  have hneg : x - t = -(t - x) := by abel
  rw [mul_comm, hneg, invFourierTest_canonicalDyadic_neg]
  rfl

/-- For a regular distribution $u = \Lambda_f$ ($f \in L^1_{\mathrm{loc}}(K)$),
$(\Delta_j u)(x) = \int_K f(t)\,\widecheck{\phi}_j(x - t)\,dt$. -/
theorem lpProjFn_ofLocallyIntegrable (fc : FundamentalChar K) (j : ℕ) {f : K → ℂ}
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K)) (x : K) :
    lpProjFn fc j (ofLocallyIntegrable f hf) x =
      ∫ t, f t * invFourierTest fc (canonicalDyadic K j) (x - t) ∂(TauCeti.localAddHaar K) := by
  rw [lpProjFn_def fc, ofLocallyIntegrable_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [translateTest_apply, coe_invFourierTestElem, coe_canonicalDyadicElem]
  have hneg : t - x = -(x - t) := by abel
  rw [hneg, invFourierTest_canonicalDyadic_neg fc]

/-- `Proposition 2.10`: weak-$*$ convergence $u = \sum_{j=0}^\infty \Delta_j u$ in $S'(K)$, i.e.,
$\sum_{j=0}^n \langle \Delta_j u, \psi \rangle \to \langle u, \psi \rangle$ as $n \to \infty$
for every $u \in S'(K)$ and $\psi \in S(K)$. -/
theorem tendsto_partialSum_lpProjDist (fc : FundamentalChar K) (u : DistributionSpace K)
    (ψ : TestSpace K) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), lpProjDist fc j u) ψ)
      atTop (𝓝 (u ψ)) := by
  let η : TestSpace K := invFourierTestElem fc ψ
  obtain ⟨t₀, -, ht₀_cov⟩ := (TauCeti.mem_localSchwartz_iff.mp η.2).2.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ TauCeti.valuationBall K 0) fun x _ ↦
    ((isOpen_valuationBall 0).vadd x).mem_nhds ⟨0, TauCeti.zero_mem_valuationBall _, add_zero x⟩
  have hex_N : ∃ N : ℕ, tsupport η.1 ⊆ TauCeti.valuationBall K (-(N : ℤ)) := by
    by_cases hne : t₀.Nonempty
    · have hex_k (x : K) : ∃ m : ℤ, x ∈ TauCeti.valuationBall K m := by
        rcases eq_or_ne x 0 with rfl | hx
        · exact ⟨0, TauCeti.zero_mem_valuationBall 0⟩
        · refine ⟨(TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd, Or.inr ?_⟩
          have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
          rw [Units.val_mk0] at hc; rw [hc, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
      choose mx hmx using hex_k
      let m_min : ℤ := t₀.inf' hne mx
      set N : ℕ := (-min 0 m_min).toNat
      refine ⟨N, fun ξ hξ ↦ ?_⟩
      rcases mem_iUnion₂.mp (ht₀_cov hξ) with ⟨x, hx, u, hu, rfl⟩
      dsimp only; rw [vadd_eq_add]
      have hx_ball : x ∈ TauCeti.valuationBall K (-(N : ℤ)) :=
        valuationBall_antitone (by dsimp only [N]; have := Finset.inf'_le mx hx; omega)
          (hmx x)
      have hu_ball : u ∈ TauCeti.valuationBall K (-(N : ℤ)) :=
        valuationBall_antitone (by dsimp only [N]; omega) hu
      exact TauCeti.add_mem_valuationBall hx_ball hu_ball
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨0, fun ξ hξ ↦ ?_⟩
      exfalso; simpa using ht₀_cov hξ
  obtain ⟨N, hN⟩ := hex_N
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hsum_apply :
      (∑ j ∈ Finset.range (n + 1), lpProjDist fc j u) ψ =
        ∑ j ∈ Finset.range (n + 1), lpProjDist fc j u ψ := by
    rw [LinearMap.sum_apply]
  rw [hsum_apply]
  have hsum_u :
      (∑ j ∈ Finset.range (n + 1), lpProjDist fc j u ψ) =
        u (∑ j ∈ Finset.range (n + 1),
          fourierTestElem fc (mulLocallyConstantTest
            (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j)).1 η)) := by
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lpProjDist_apply]
  rw [hsum_u]
  congr 1
  ext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  have hft_sum :
      (∑ j ∈ Finset.range (n + 1),
        (fourierTestElem fc (mulLocallyConstantTest
          (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j)).1 η)).1 x) =
        fourierTest fc (fun ξ ↦ (∑ j ∈ Finset.range (n + 1), canonicalDyadic K j ξ) * η.1 ξ) x := by
    simp only [coe_fourierTestElem, fourierTest_def, mulLocallyConstantTest_apply, Finset.sum_mul]
    rw [← integral_finsetSum]
    intro j _
    have hmem := TauCeti.mem_localSchwartz_iff.mp
      (mulLocallyConstantTest
        (TauCeti.mem_localSchwartz_iff.mp (canonicalDyadic_mem_testSpace K j)).1 η).2
    have hc : Continuous (fun ξ : K ↦ star (fc.χ (x * ξ))) :=
      continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id))
    exact (hmem.1.continuous.mul hc).integrable_of_hasCompactSupport hmem.2.mul_right
  rw [hft_sum]
  have hprod_eq :
      (fun ξ ↦ (∑ j ∈ Finset.range (n + 1), canonicalDyadic K j ξ) * η.1 ξ) = η.1 := by
    ext ξ
    by_cases hξ : ξ ∈ TauCeti.valuationBall K (-(N : ℤ))
    · have hsum_one : ∑ j ∈ Finset.range (n + 1), canonicalDyadic K j ξ = 1 := by
        have hhs := hasSum_canonicalDyadic ξ
        rw [← hhs.tsum_eq, tsum_eq_sum]
        intro j hj
        rw [Finset.mem_range, not_lt] at hj
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hnot_s : ξ ∉ TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ)) := by
          rw [TauCeti.valuationSphere_eq_sdiff, Set.mem_sdiff, not_and_or]
          right; push Not
          exact valuationBall_antitone (by omega) hξ
        rw [canonicalDyadic_succ, Set.indicator_of_notMem hnot_s]
      rw [hsum_one, one_mul]
    · have hη0 : η.1 ξ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hN h)
      rw [hη0, mul_zero]
  rw [hprod_eq]
  exact congrFun (fourierTest_invFourierTest fc ψ.2) x

end LittlewoodPaley

/-! ### Unified `eLpNorm` Scaling and Finite-Support $\ell^t$ Bounds ($0 < r, t \le \infty$) -/

section LpScaling

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Scaling of `MeasureTheory.eLpNorm` under the dilation operator
$(T_k f)(x) = f(\mathfrak{p}^{-k} x)$ for all $0 < r \le \infty$:
$\|T_k f\|_{L^r(K)} = q^{-k/r} \|f\|_{L^r(K)}$. -/
theorem eLpNorm_dilateFn (r : ℝ≥0∞) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (k : ℤ) (f : K → ℂ) :
    MeasureTheory.eLpNorm (dilateFn ϖ k f) r (TauCeti.localAddHaar K) =
      ENNReal.ofReal (residueCard K ^ (-(k : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm f r (TauCeti.localAddHaar K) := by
  let u : Kˣ := ϖ ^ (-k : ℤ)
  have hu_inv : u⁻¹ = ϖ ^ k := by dsimp only [u]; rw [← zpow_neg, neg_neg]
  let e : K ≃ₜ K := Homeomorph.mulLeft₀ (u : K) u.ne_zero
  have hcomp : dilateFn ϖ k f = f ∘ e := by ext x; rfl
  rw [hcomp, ← e.measurableEmbedding.eLpNorm_map_measure, map_mulLeft_localAddHaar u,
    MeasureTheory.eLpNorm_smul_measure_of_ne_zero]
  · rw [hu_inv, localAbs_zpow_uniformizer hϖ k, one_div, ← invParam_def,
      ENNReal.ofReal_rpow_of_pos (zpow_pos (residueCard_pos K) _),
      ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos K).le,
      smul_eq_mul, Int.cast_neg]
  · exact (ENNReal.ofReal_pos.mpr ((localAbs_pos K).mpr (u⁻¹).ne_zero)).ne'

/-- Translation invariance of `MeasureTheory.eLpNorm` on $(K, \mu_K)$ for all $0 < r \le \infty$. -/
theorem eLpNorm_translateFn (r : ℝ≥0∞) (h : K) (f : K → ℂ) :
    MeasureTheory.eLpNorm (fun x ↦ f (x - h)) r (TauCeti.localAddHaar K) =
      MeasureTheory.eLpNorm f r (TauCeti.localAddHaar K) := by
  let e : K ≃ₜ K := Homeomorph.subRight h
  change MeasureTheory.eLpNorm (f ∘ e) r (TauCeti.localAddHaar K) = _
  rw [← e.measurableEmbedding.eLpNorm_map_measure]
  congr 1
  exact map_sub_right_eq_self (TauCeti.localAddHaar K) h

/-- Finite-support $\ell^t$ bound for all $0 < t \le \infty$:
$\|(a_j \mathbf{1}_{j \in s})\|_{\ell^t} \le (\#s)^{1/t} \sup_{j \in s} a_j$. -/
theorem eLpNorm_count_finset_le_card_rpow {t : ℝ≥0∞} (ht : 0 < t) (s : Finset ℕ)
    (a : ℕ → ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun j : ℕ ↦ if j ∈ s then a j else 0) t Measure.count ≤
      ENNReal.ofReal ((s.card : ℝ) ^ invParam t) * s.sup a := by
  have hpt : ∀ j : ℕ,
      ‖if j ∈ s then a j else 0‖ₑ ≤ ‖(s : Set ℕ).indicator (fun _ ↦ s.sup a) j‖ₑ := by
    intro j
    rw [eNorm_eq_self, eNorm_eq_self]
    by_cases hj : j ∈ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), Set.indicator_of_mem hj]
      exact Finset.le_sup hj
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), Set.indicator_of_notMem hj]
  refine (MeasureTheory.eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable hpt).trans ?_
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp [invParam_def]
  · have hcount_ne : Measure.count (s : Set ℕ) ≠ 0 := by
      rw [Measure.count_apply_finset]; exact Nat.cast_ne_zero.mpr hs_ne.card_pos.ne'
    rw [MeasureTheory.eLpNorm_indicator_const' (s.measurableSet.nullMeasurableSet) hcount_ne ht.ne',
      eNorm_eq_self, Measure.count_apply_finset, one_div, ← ENNReal.toReal_inv, ← invParam_def,
      ← ENNReal.ofReal_natCast, invParam_def,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg, mul_comm]

end LpScaling

end Papers.arxiv_2111_10741
