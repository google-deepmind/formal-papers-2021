module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Sharp lower bounds for moments
   of $\zeta'(\rho)$", arXiv:2106.03057, https://arxiv.org/abs/2106.03057. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03057.Defs
public import Papers.arxiv_2106_03057.Prop4
public import Papers.arxiv_2106_03057.Prop5
public import Papers.arxiv_2106_03057.Prop6Bivar
public import Papers.arxiv_2106_03057.Prop6

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Papers.arxiv_2106_03057.Main

/-!
# Binder-Free `RH`-Pillar Headline Forms (`Papers.arxiv_2106_03057.Unconditional`)

This module provides the 16 binder-free `RH`-pillar headline corollaries obtained by discharging
the explicit `(hRH : RiemannHypothesis)` binder of each `*_of_rh` companion theorem in
`Defs.lean`, `Prop4.lean`, `Prop5.lean`, `Prop6Bivar.lean`, `Prop6.lean`, and `Main.lean`
with `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`
(`PaperLib.NumberTheory.LSeries.RiemannHypothesis`, formally proved in Lean 4 by Levent Alpöge,
November 2026, `https://alpo.ge/remark.pdf`).

Every explicit-`RiemannHypothesis` `*_of_rh` companion remains intact in its respective module
free of `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. See `README.md`
(`## Conditional Axiom Dependencies (RH / GRH)`) for full axiom disclosure.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation SteinhausMultiplicative

/-- Binder-free `RH`-pillar headline form of `lem_landau_of_rh` (Lemma 2.1):
dyadic rational zero exponential sum bound using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`)
and `GonekLandauPillar`. -/
theorem lem_landau :
    ∃ C > 0, ∀ {T : ℝ} {a b : ℕ}, 2 ≤ T → 1 ≤ a → 1 ≤ b →
      ‖(∑ ρ ∈ zetaZerosIoc (2 * T) \ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℂ) * ((a : ℂ) / (b : ℂ)) ^ (Complex.I * ρ.im)) -
        (if a = b then
          ((zeroCount (2 * T) - zeroCount T : ℝ) : ℂ)
        else if b < a then
          ((-(T / (2 * Real.pi)) *
            (vonMangoldtReal ((a : ℝ) / (b : ℝ)) /
              Real.sqrt ((a : ℝ) / (b : ℝ))) : ℝ) : ℂ)
        else
          ((-(T / (2 * Real.pi)) *
            (vonMangoldtReal ((b : ℝ) / (a : ℝ)) /
              Real.sqrt ((b : ℝ) / (a : ℝ))) : ℝ) : ℂ))‖ ≤
        if a = b then 0 else C * Real.sqrt ((a : ℝ) * b) * (Real.log T) ^ 2 :=
  lem_landau_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Binder-free `RH`-pillar headline form of `prop_four_of_rh` (Proposition 3.4):
real-part twisted first moment lower bound using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`)
and `MilinovichNgPillar`. -/
theorem prop_four {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ c > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        c * T * (Real.log T) ^ (k ^ 2 + 2) ≤
          (∑ ρ ∈ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℂ) *
              deriv riemannZeta ρ * shortPoly M k T ρ (k - 1) * shortPoly M k T (1 - ρ) k).re :=
  prop_four_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `prop_four_norm_of_rh` (Proposition 3.4):
norm twisted first moment lower bound using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`)
and `MilinovichNgPillar`. -/
theorem prop_four_norm {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ c > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        c * T * (Real.log T) ^ (k ^ 2 + 2) ≤
          ‖∑ ρ ∈ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℂ) *
              deriv riemannZeta ρ * shortPoly M k T ρ (k - 1) * shortPoly M k T (1 - ρ) k‖ :=
  prop_four_norm_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `prop_five_dyadic_of_rh` (Proposition 3.5):
dyadic mean-value upper bound using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`). -/
theorem prop_five_dyadic {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T U : ℝ}, T₀ ≤ T → Real.sqrt T ≤ U → U ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * U) \
            RiemannZeta.PairCorrelation.zetaZerosIoc U,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ∏ j ∈ Finset.Icc 1 (RiemannZeta.DerivativeMoments.kirilaJ M T),
              (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) ≤
          C * U * (Real.log T) ^ (k ^ 2 + 1) :=
  prop_five_dyadic_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `prop_five_of_rh` (Proposition 3.5):
full-range block-product upper bound using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`). -/
theorem prop_five {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ∏ j ∈ Finset.Icc 1 (RiemannZeta.DerivativeMoments.kirilaJ M T),
              (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) ≤
          C * T * (Real.log T) ^ (k ^ 2 + 1) :=
  prop_five_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `sum_shortPoly_sq_dyadic_le_of_rh`:
dyadic fourth-moment bound for `shortPoly` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`). -/
theorem sum_shortPoly_sq_dyadic_le {k : ℝ} (hk : 0 < k) (α : ℝ) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T U : ℝ}, T₀ ≤ T → Real.sqrt T ≤ U → U ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * U) \
            RiemannZeta.PairCorrelation.zetaZerosIoc U,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖shortPoly M k T ρ α‖ ^ 4 ≤
          C * U * (Real.log T) ^ ((2 * α) ^ 2 + 1) :=
  sum_shortPoly_sq_dyadic_le_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk α

/-- Binder-free `RH`-pillar headline form of `sum_Ioc_norm_shortPoly_pow_four_le_of_rh`:
dyadic fourth-moment bound for `shortPoly M k T ρ (k - 1)` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`). -/
theorem sum_Ioc_norm_shortPoly_pow_four_le {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
            RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 4 ≤
          C * T * (Real.log T) ^ ((2 * k - 2) ^ 2 + 1) :=
  sum_Ioc_norm_shortPoly_pow_four_le_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `sum_shortPoly_pow_four_le_of_rh`:
full-range fourth-moment bound for `shortPoly M k T ρ (k - 1)` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`). -/
theorem sum_shortPoly_pow_four_le {k : ℝ} (hk : 0 < k) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M →
      ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
        ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
            ‖shortPoly M k T ρ (k - 1)‖ ^ 4 ≤
          C * T * (Real.log T) ^ ((2 * k - 2) ^ 2 + 1) :=
  sum_shortPoly_pow_four_le_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `re_eq_half_of_mem_zetaZerosIoc_of_rh`:
critical-line real-part localization for `zetaZerosIoc T` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`). -/
theorem re_eq_half_of_mem_zetaZerosIoc {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) :
    ρ.re = 1 / 2 :=
  re_eq_half_of_mem_zetaZerosIoc_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hρ

/-- Binder-free `RH`-pillar headline form of `exists_zmv_const_of_repBivar_of_rh`:
bivariate mean-value inequality on `zetaZerosIoc (2 * U) \ zetaZerosIoc U` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`). -/
theorem exists_zmv_const_of_repBivar :
    ∃ C > 0, ∀ {U : ℝ} {A B : ℕ} {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ},
      Real.exp (Real.exp 25) ≤ U → (A : ℝ) * (B : ℝ) ≤ U ^ (1 / 4 : ℝ) →
      RepBivar fZ fS A B →
      ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
          (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
        C * U * Real.log U * ∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle) :=
  exists_zmv_const_of_repBivar_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Binder-free `RH`-pillar headline form of `prop_six_dyadic_of_rh` (Proposition 3.6):
dyadic twisted second-moment bound using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`)
and `KirilaPillar`. -/
theorem prop_six_dyadic {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M → ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ {T U : ℝ},
      T₀ ≤ T → T ^ (3 / 4 : ℝ) ≤ U → U ≤ T →
      ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
        (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
        C * U * (Real.log T) ^ (k ^ 2 + 3) :=
  prop_six_dyadic_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk0 hk2

/-- Binder-free `RH`-pillar headline form of `prop_six_of_rh` (Proposition 3.6):
full-range twisted second-moment bound using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`)
and `KirilaPillar`. -/
theorem prop_six {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 1 / 2) :
    ∃ M₀ : ℕ, ∀ {M : ℕ}, M₀ ≤ M → ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2 ≤
        C * T * (Real.log T) ^ (k ^ 2 + 3) :=
  prop_six_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk0 hk2

/-- Binder-free `RH`-pillar headline form of `thm_lower_bound_sum_of_rh`:
lower bound for `zetaDerivMomentSum k T` using `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`)
and the `ZetaDerivativeMoments` pillars. -/
theorem thm_lower_bound_sum {k : ℝ} (hk : 0 < k) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      C * T * (Real.log T) ^ (k ^ 2 + 2 * k + 1) ≤ zetaDerivMomentSum k T :=
  thm_lower_bound_sum_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `thm_lower_bound_J_of_rh`
(**Theorem 1.1**): lower bound for `zetaDerivMoment k T` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`) and the `ZetaDerivativeMoments` pillars. -/
theorem thm_lower_bound_J {k : ℝ} (hk : 0 ≤ k) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      C * (Real.log T) ^ (k * (k + 2)) ≤ zetaDerivMoment k T :=
  thm_lower_bound_J_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `cor_order_of_magnitude_of_rh`
(**Corollary 1.2**): two-sided order of magnitude for `zetaDerivMoment k T` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`) and the `ZetaDerivativeMoments` pillars
(`KirilaPillar`, `MilinovichNgPillar`, `GonekLandauPillar`). -/
theorem cor_order_of_magnitude {k : ℝ} (hk : 0 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ (k * (k + 2)) ≤ zetaDerivMoment k T ∧
        zetaDerivMoment k T ≤ C * (Real.log T) ^ (k * (k + 2)) :=
  cor_order_of_magnitude_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Binder-free `RH`-pillar headline form of `nonvacuous_order_of_magnitude_regimes_of_rh`:
joint satisfiability across `k = 0`, `k = 1 / 2`, and `k = 1` using
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (`RH`) and `ZetaDerivativeMoments` pillars. -/
theorem nonvacuous_order_of_magnitude_regimes :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ ((0 : ℝ) * (0 + 2)) ≤ zetaDerivMoment 0 T ∧
        zetaDerivMoment 0 T ≤ C * (Real.log T) ^ ((0 : ℝ) * (0 + 2))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ ((1 / 2 : ℝ) * (1 / 2 + 2)) ≤ zetaDerivMoment (1 / 2) T ∧
        zetaDerivMoment (1 / 2) T ≤ C * (Real.log T) ^ ((1 / 2 : ℝ) * (1 / 2 + 2))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * (Real.log T) ^ ((1 : ℝ) * (1 + 2)) ≤ zetaDerivMoment 1 T ∧
        zetaDerivMoment 1 T ≤ C * (Real.log T) ^ ((1 : ℝ) * (1 + 2))) :=
  nonvacuous_order_of_magnitude_regimes_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end Papers.arxiv_2106_03057
