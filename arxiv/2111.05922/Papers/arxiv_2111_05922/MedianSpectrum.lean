module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05922.Defs
public import PaperLib.Analysis.Asymptotics.GevreyBorel.AlienCalculus
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Median Resummation, Transseries Spectra, and Tunneling Matrix (arXiv:2111.05922v4)

Formalization of Sections V.B and VI of Kamata–Misumi–Sueishi–Ünsal, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **§VI: Alien derivatives, Stokes automorphisms, and median resummation (Eqs. (146)–(151))**:
   instantiation of `Asymptotics.VorosCycleAlgebra` for double-well (`N = 2`) and triple-well
   (`N = 3`), action of `𝔖^ν` via `Asymptotics.alienExpSeries_eq_oneAddRpowSeries`, and exact
   algebraic/complex/power-series median resummation identities transforming `dwFredholmDW` and
   `twFredholmDW` (and Airy determinants) into `dwFredholmEx` and `twFredholmEx`.
2. **§V.B & §VI: Exact trigonometric reductions and `ε = (-1)^q` cancellation**:
   trigonometric reductions of `dwFredholmDW`, `dwFredholmEx`, `twFredholmDW`, and `twFredholmEx`
   around the harmonic levels, and exact all-orders vanishing of the `ε = (-1)^q` branch of
   `twFredholmEx` for all `Bbar`.
3. **§V.B.1: Gamma–digamma removable singularity, instanton fading, and QES conditions**:
   proof that `Complex.digamma z / Complex.Gamma z → (-1)^(m + 1) * m!` as `z → -m`, fading of
   leading instanton amplitudes for `k < p` (DW), `k < q` with `k + q` odd (TW inner), and
   `2 * k + q ≤ -2` (TW outer), equivalence with Eq. (88), SUSY specialization, and QES level
   counting.
4. **§V.B & §VI: Transseries spectral shifts `δ(ℏ)` and discrepancy witnesses (Eqs. (73)–(85),
   (152)–(160))**: asymptotic expansions as `B₀ → 0` for quantized and unquantized double-well and
   all six triple-well regimes, Euler reflection equivalence with Eq. (78), and exact NLO
   comparison.
5. **§VI.B: Triple-well tunneling transfer matrix `δM` (Eqs. (161)–(164))**: characteristic
   polynomial, eigenpairs, orthogonality, linear independence, and unified eigenvector formula.

## Formalization Notes

* Eqs. (74) `\eqref{eq:deltaDW_pnonint}` and (153) `\eqref{eq:deltaDW_pnonint_ex}`: the quadratic
  Taylor term `4 * π^2 * cos (π * p) * δ^2` contributes `+π * cot (π * p) * δ₁^2` at order
  `O(𝔅₀^2)`, which is omitted in the printed NLO brackets.
* Eqs. (82) `\eqref{eq:TW_delta3_in_Bborel}` and (156) `\eqref{eq:TW_delta3_in_Aborel}`: omit the
  corresponding quadratic trigonometric term `+π * tan (π * (k - q) / 2) * δ₁^2` at `O(𝔅₀^2)`
  (and Eq. (82) omits `+ O(𝔅₀^3)`).
* Eq. (84) `\eqref{eq:TW_delta2_out_Bborel}`: prints `π` instead of `2 * π` in the denominator of
  the `O(𝔅₀)` bion shift (whereas Eq. (158) and inner-well Eq. (81) carry `2 * π`).
* Eqs. (85) `\eqref{eq:TW_delta3_out_Bborel}` and (160) `\eqref{eq:TW_delta3_out_Aborel}`: Eq. (160)
  omits the square on `Γ(-1 - 2 * k - q)` in the `O(𝔅₀^2)` coefficient, and both omit the
  quadratic trigonometric Taylor correction at `O(𝔅₀^2)`.
* Eq. (73) `\eqref{eq:deltaDW_pint}` and Eq. (152) `\eqref{eq:deltaDW_pint_ex}` in the `k < p`
  regime: the analytic continuation of `-Φ / (π * ℏ * Γ(1 + k - p))` equals one-half of the true
  nonzero root of `4 * sin (π * δ) * sin (π * (δ - p)) = B(δ)` (which splits as `δ = 0` and
  `δ = 2 * (analytic continuation)`, matching Eq. (78) at `p = 1, k = 0`), corresponding to the
  authors' factor-of-2 note at `SUSYexactWKB.tex` line 1101.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05922

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### §VI: Alien Derivatives, Stokes Automorphisms, and Median Resummation -/

section AlienAndMedianResummation

/-- Double-well Stokes automorphism `𝔖^ν` acting on `Asymptotics.VorosCycleAlgebra 𝕜 2`
(Eq. (148)). -/
def dwStokesAut (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    VorosCycleAlgebra 𝕜 2 →ₐ[𝕜] VorosCycleAlgebra 𝕜 2 :=
  vorosCycleStokesHom 𝕜 ν

/-- Definitional unfolding of `dwStokesAut`. -/
theorem dwStokesAut_def (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    dwStokesAut 𝕜 ν = vorosCycleStokesHom 𝕜 ν :=
  (rfl)

@[simp, grind =]
theorem dwStokesAut_apply (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) (f : VorosCycleAlgebra 𝕜 2) :
    dwStokesAut 𝕜 ν f = vorosCycleStokesHom 𝕜 ν f :=
  (rfl)

/-- Triple-well Stokes automorphism `𝔖^ν` acting on `Asymptotics.VorosCycleAlgebra 𝕜 3`
(Eq. (149)). -/
def twStokesAut (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    VorosCycleAlgebra 𝕜 3 →ₐ[𝕜] VorosCycleAlgebra 𝕜 3 :=
  vorosCycleStokesHom 𝕜 ν

/-- Definitional unfolding of `twStokesAut`. -/
theorem twStokesAut_def (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    twStokesAut 𝕜 ν = vorosCycleStokesHom 𝕜 ν :=
  (rfl)

@[simp, grind =]
theorem twStokesAut_apply (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) (f : VorosCycleAlgebra 𝕜 3) :
    twStokesAut 𝕜 ν f = vorosCycleStokesHom 𝕜 ν f :=
  (rfl)

/-- Double-well alien derivative and Stokes action on Voros cycles (Eq. (148)), proved via
`Asymptotics.alienExpSeries_eq_oneAddRpowSeries`. -/
theorem dwStokesAut_cycle_action (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (ν : 𝕜) (ℓ : Fin 2)
    {n : ℕ} (hn : 1 ≤ n) :
    vorosAlienDeriv 𝕜 ℓ n (vorosPertCycle 𝕜 ℓ) =
        ((-1 : 𝕜) ^ n / (n : 𝕜)) • (vorosPertCycle 𝕜 ℓ * vorosNonpertCycle 𝕜 ℓ ^ n) ∧
      vorosAlienDeriv 𝕜 ℓ n (vorosNonpertCycle 𝕜 ℓ) = 0 ∧
      dwStokesAut 𝕜 ν (vorosPertCycle 𝕜 ℓ) =
        vorosPertCycle 𝕜 ℓ * (alienExpSeries 𝕜 ν).subst (vorosNonpertCycle 𝕜 ℓ) ∧
      dwStokesAut 𝕜 ν (vorosPertCycle 𝕜 ℓ) =
        vorosPertCycle 𝕜 ℓ * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 ℓ) ∧
      dwStokesAut 𝕜 ν (vorosNonpertCycle 𝕜 ℓ) = vorosNonpertCycle 𝕜 ℓ := by
  refine ⟨vorosAlienDeriv_pertCycle_self 𝕜 hn ℓ, vorosAlienDeriv_nonpertCycle 𝕜 ℓ ℓ n, ?_, ?_, ?_⟩
  · rw [dwStokesAut_apply, vorosCycleStokesHom_pertCycle_eq_alienExp]
  · rw [dwStokesAut_apply, vorosCycleStokesHom_pertCycle]
  · rw [dwStokesAut_apply, vorosCycleStokesHom_nonpertCycle]

/-- Triple-well alien derivative and Stokes action on Voros cycles (Eq. (149)), proved via
`Asymptotics.alienExpSeries_eq_oneAddRpowSeries`. -/
theorem twStokesAut_cycle_action (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (ν : 𝕜) (ℓ : Fin 3)
    {n : ℕ} (hn : 1 ≤ n) :
    vorosAlienDeriv 𝕜 ℓ n (vorosPertCycle 𝕜 ℓ) =
        ((-1 : 𝕜) ^ n / (n : 𝕜)) • (vorosPertCycle 𝕜 ℓ * vorosNonpertCycle 𝕜 ℓ ^ n) ∧
      vorosAlienDeriv 𝕜 ℓ n (vorosNonpertCycle 𝕜 ℓ) = 0 ∧
      twStokesAut 𝕜 ν (vorosPertCycle 𝕜 ℓ) =
        vorosPertCycle 𝕜 ℓ * (alienExpSeries 𝕜 ν).subst (vorosNonpertCycle 𝕜 ℓ) ∧
      twStokesAut 𝕜 ν (vorosPertCycle 𝕜 ℓ) =
        vorosPertCycle 𝕜 ℓ * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 ℓ) ∧
      twStokesAut 𝕜 ν (vorosNonpertCycle 𝕜 ℓ) = vorosNonpertCycle 𝕜 ℓ := by
  refine ⟨vorosAlienDeriv_pertCycle_self 𝕜 hn ℓ, vorosAlienDeriv_nonpertCycle 𝕜 ℓ ℓ n, ?_, ?_, ?_⟩
  · rw [twStokesAut_apply, vorosCycleStokesHom_pertCycle_eq_alienExp]
  · rw [twStokesAut_apply, vorosCycleStokesHom_pertCycle]
  · rw [twStokesAut_apply, vorosCycleStokesHom_nonpertCycle]

/-- Double-well cycle reduction identifying `B₀ = B₁ = B` inside `VorosCycleAlgebra 𝕜 2`. -/
def dwCycleBReduceVec (𝕜 : Type*) [CommRing 𝕜] :
    (Fin 2 ⊕ Fin 2) → VorosCycleAlgebra 𝕜 2
  | Sum.inl ℓ => vorosPertCycle 𝕜 ℓ
  | Sum.inr _ => vorosNonpertCycle 𝕜 0

/-- Definitional unfolding of `dwCycleBReduceVec`. -/
theorem dwCycleBReduceVec_def (𝕜 : Type*) [CommRing 𝕜] :
    dwCycleBReduceVec 𝕜 = fun v ↦ match v with
      | Sum.inl ℓ => vorosPertCycle 𝕜 ℓ
      | Sum.inr _ => vorosNonpertCycle 𝕜 0 := (rfl)

/-- Substitutability of `dwCycleBReduceVec`. -/
theorem hasSubst_dwCycleBReduceVec (𝕜 : Type*) [CommRing 𝕜] :
    MvPowerSeries.HasSubst (dwCycleBReduceVec 𝕜) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  rw [dwCycleBReduceVec_def]; cases v <;> simp

/-- Reduced double-well Voros homomorphism setting `B₀ = B₁ = B`. -/
def dwCycleBReduceHom (𝕜 : Type*) [CommRing 𝕜] :
    VorosCycleAlgebra 𝕜 2 →ₐ[𝕜] VorosCycleAlgebra 𝕜 2 :=
  MvPowerSeries.substAlgHom (hasSubst_dwCycleBReduceVec 𝕜)

/-- Definitional unfolding of `dwCycleBReduceHom`. -/
theorem dwCycleBReduceHom_def (𝕜 : Type*) [CommRing 𝕜] :
    dwCycleBReduceHom 𝕜 = MvPowerSeries.substAlgHom (hasSubst_dwCycleBReduceVec 𝕜) := (rfl)

@[simp]
theorem dwCycleBReduceHom_pert (𝕜 : Type*) [CommRing 𝕜] (ℓ : Fin 2) :
    dwCycleBReduceHom 𝕜 (vorosPertCycle 𝕜 ℓ) = vorosPertCycle 𝕜 ℓ := by
  rw [dwCycleBReduceHom_def]; nth_rw 1 [vorosPertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, dwCycleBReduceVec_def]

@[simp]
theorem dwCycleBReduceHom_nonpert (𝕜 : Type*) [CommRing 𝕜] (ℓ : Fin 2) :
    dwCycleBReduceHom 𝕜 (vorosNonpertCycle 𝕜 ℓ) = vorosNonpertCycle 𝕜 0 := by
  rw [dwCycleBReduceHom_def]; nth_rw 1 [vorosNonpertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, dwCycleBReduceVec_def]

/-- Physical triple-well Stokes substitution vector `𝔖^ν` (Eq. (149)) sending
`A₁ ↦ A₁(1+B₁)^(-ν)`, `A₂ ↦ A₂(1+B₁)^(-ν)(1+B₂)^(-ν)`, `A₃ ↦ A₃(1+B₂)^(-ν)`, `B_ℓ ↦ B_ℓ`. -/
def twMedStokesVec (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    (Fin 3 ⊕ Fin 3) → VorosCycleAlgebra 𝕜 3
  | Sum.inl 0 => vorosPertCycle 𝕜 0 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 0)
  | Sum.inl 1 =>
      vorosPertCycle 𝕜 1 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 0) *
        (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 1)
  | Sum.inl 2 => vorosPertCycle 𝕜 2 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 1)
  | Sum.inr j => vorosNonpertCycle 𝕜 j

/-- Definitional unfolding of `twMedStokesVec`. -/
theorem twMedStokesVec_def (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    twMedStokesVec 𝕜 ν = fun v ↦ match v with
      | Sum.inl 0 =>
          vorosPertCycle 𝕜 0 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 0)
      | Sum.inl 1 =>
          vorosPertCycle 𝕜 1 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 0) *
            (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 1)
      | Sum.inl 2 =>
          vorosPertCycle 𝕜 2 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 1)
      | Sum.inr j => vorosNonpertCycle 𝕜 j := (rfl)

/-- Substitutability of `twMedStokesVec`. -/
theorem hasSubst_twMedStokesVec (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    MvPowerSeries.HasSubst (twMedStokesVec 𝕜 ν) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  rw [twMedStokesVec_def]
  cases v with
  | inl ℓ => fin_cases ℓ <;> simp
  | inr j => simp

/-- Triple-well physical Stokes automorphism `𝔖^ν` (Eq. (149)) on `VorosCycleAlgebra 𝕜 3`. -/
def twPhysStokesHom (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    VorosCycleAlgebra 𝕜 3 →ₐ[𝕜] VorosCycleAlgebra 𝕜 3 :=
  MvPowerSeries.substAlgHom (hasSubst_twMedStokesVec 𝕜 ν)

/-- Definitional unfolding of `twPhysStokesHom`. -/
theorem twPhysStokesHom_def (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    twPhysStokesHom 𝕜 ν = MvPowerSeries.substAlgHom (hasSubst_twMedStokesVec 𝕜 ν) := (rfl)

@[simp]
theorem twPhysStokesHom_pert_zero (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    twPhysStokesHom 𝕜 ν (vorosPertCycle 𝕜 0) =
      vorosPertCycle 𝕜 0 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 0) := by
  rw [twPhysStokesHom_def]; nth_rw 1 [vorosPertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, twMedStokesVec_def]

@[simp]
theorem twPhysStokesHom_pert_one (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    twPhysStokesHom 𝕜 ν (vorosPertCycle 𝕜 1) =
      vorosPertCycle 𝕜 1 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 0) *
        (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 1) := by
  rw [twPhysStokesHom_def]; nth_rw 1 [vorosPertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, twMedStokesVec_def]

@[simp]
theorem twPhysStokesHom_pert_two (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) :
    twPhysStokesHom 𝕜 ν (vorosPertCycle 𝕜 2) =
      vorosPertCycle 𝕜 2 * (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 1) := by
  rw [twPhysStokesHom_def]; nth_rw 1 [vorosPertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, twMedStokesVec_def]

@[simp]
theorem twPhysStokesHom_nonpert (𝕜 : Type*) [Field 𝕜] (ν : 𝕜) (j : Fin 3) :
    twPhysStokesHom 𝕜 ν (vorosNonpertCycle 𝕜 j) = vorosNonpertCycle 𝕜 j := by
  rw [twPhysStokesHom_def]; nth_rw 1 [vorosNonpertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, twMedStokesVec_def]

/-- Group composition law `𝔖^μ ∘ 𝔖^ν = 𝔖^{μ + ν}` for `twPhysStokesHom`. -/
theorem twPhysStokesHom_comp (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (μ ν : 𝕜) :
    (twPhysStokesHom 𝕜 μ).comp (twPhysStokesHom 𝕜 ν) = twPhysStokesHom 𝕜 (μ + ν) := by
  ext f
  rw [AlgHom.comp_apply, twPhysStokesHom_def, twPhysStokesHom_def, twPhysStokesHom_def,
    MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_twMedStokesVec 𝕜 ν)
      (hasSubst_twMedStokesVec 𝕜 μ)]
  have hsubst_fixed (j : Fin 3) (g : PowerSeries 𝕜) :
      twPhysStokesHom 𝕜 μ (g.subst (vorosNonpertCycle 𝕜 j)) = g.subst (vorosNonpertCycle 𝕜 j) := by
    have hu : MvPowerSeries.HasSubst (fun _ : Unit ↦ vorosNonpertCycle 𝕜 j) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_vorosNonpertCycle 𝕜 j
    rw [twPhysStokesHom_def, MvPowerSeries.substAlgHom_apply, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply hu (hasSubst_twMedStokesVec 𝕜 μ)]
    congr 1; ext _
    rw [← MvPowerSeries.substAlgHom_apply (hasSubst_twMedStokesVec 𝕜 μ), ← twPhysStokesHom_def,
      twPhysStokesHom_nonpert]
  have hmul (j : Fin 3) :
      (oneAddRpowSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 j) *
          (oneAddRpowSeries 𝕜 (-μ)).subst (vorosNonpertCycle 𝕜 j) =
        (oneAddRpowSeries 𝕜 (-(μ + ν))).subst (vorosNonpertCycle 𝕜 j) := by
    have hs : PowerSeries.HasSubst (vorosNonpertCycle 𝕜 j) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_vorosNonpertCycle 𝕜 j)
    rw [← PowerSeries.subst_mul hs, oneAddRpowSeries_add]; congr 2; ring
  have hvec :
      (fun v ↦ MvPowerSeries.subst (twMedStokesVec 𝕜 μ) (twMedStokesVec 𝕜 ν v)) =
        twMedStokesVec 𝕜 (μ + ν) := by
    funext v
    rw [← MvPowerSeries.substAlgHom_apply (hasSubst_twMedStokesVec 𝕜 μ), ← twPhysStokesHom_def]
    cases v with
    | inl ℓ =>
      rcases ℓ with ⟨_ | _ | _ | _, hℓ⟩
      · change twPhysStokesHom 𝕜 μ (twMedStokesVec 𝕜 ν (Sum.inl 0)) =
            twMedStokesVec 𝕜 (μ + ν) (Sum.inl 0)
        rw [twMedStokesVec_def, twMedStokesVec_def]; dsimp only
        rw [map_mul, twPhysStokesHom_pert_zero, hsubst_fixed 0, mul_assoc,
          mul_comm ((oneAddRpowSeries 𝕜 (-μ)).subst _), hmul 0]
      · change twPhysStokesHom 𝕜 μ (twMedStokesVec 𝕜 ν (Sum.inl 1)) =
            twMedStokesVec 𝕜 (μ + ν) (Sum.inl 1)
        rw [twMedStokesVec_def, twMedStokesVec_def]; dsimp only
        rw [map_mul, map_mul, twPhysStokesHom_pert_one, hsubst_fixed 0, hsubst_fixed 1]
        have hre : ∀ a b c d e : VorosCycleAlgebra 𝕜 3,
            a * b * c * d * e = a * (d * b) * (e * c) := fun _ _ _ _ _ ↦ by ring
        rw [hre, hmul 0, hmul 1]
      · change twPhysStokesHom 𝕜 μ (twMedStokesVec 𝕜 ν (Sum.inl 2)) =
            twMedStokesVec 𝕜 (μ + ν) (Sum.inl 2)
        rw [twMedStokesVec_def, twMedStokesVec_def]; dsimp only
        rw [map_mul, twPhysStokesHom_pert_two, hsubst_fixed 1, mul_assoc,
          mul_comm ((oneAddRpowSeries 𝕜 (-μ)).subst _), hmul 1]
      · omega
    | inr j =>
      change twPhysStokesHom 𝕜 μ (twMedStokesVec 𝕜 ν (Sum.inr j)) =
          twMedStokesVec 𝕜 (μ + ν) (Sum.inr j)
      rw [twMedStokesVec_def, twMedStokesVec_def]; dsimp only
      exact twPhysStokesHom_nonpert 𝕜 μ j
  rw [hvec]

/-- Identity law `𝔖^0 = id` for `twPhysStokesHom`. -/
@[simp]
theorem twPhysStokesHom_zero (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    twPhysStokesHom 𝕜 0 = AlgHom.id 𝕜 (VorosCycleAlgebra 𝕜 3) := by
  ext f
  rw [twPhysStokesHom_def, MvPowerSeries.substAlgHom_apply, AlgHom.id_apply]
  have h0 (j : Fin 3) : (oneAddRpowSeries 𝕜 (-0 : 𝕜)).subst (vorosNonpertCycle 𝕜 j) = 1 := by
    rw [neg_zero, oneAddRpowSeries_zero, ← (PowerSeries.C : 𝕜 →+* PowerSeries 𝕜).map_one,
      PowerSeries.subst_C, map_one]
  have hvec : twMedStokesVec 𝕜 0 = MvPowerSeries.X := by
    funext v; rw [twMedStokesVec_def]
    cases v with
    | inl ℓ =>
      fin_cases ℓ
      · dsimp only; rw [h0 0, mul_one, vorosPertCycle_def]; rfl
      · dsimp only; rw [h0 0, h0 1, mul_one, mul_one, vorosPertCycle_def]; rfl
      · dsimp only; rw [h0 1, mul_one, vorosPertCycle_def]; rfl
    | inr j => dsimp only; rw [vorosNonpertCycle_def]
  rw [hvec, MvPowerSeries.subst_self, id_eq]

/-- Resurgent invariance for the physical triple-well Stokes automorphism `twPhysStokesHom`. -/
theorem twPhys_resurgent_invariance (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {V : Type*}
    {SPlus SMinus : VorosCycleAlgebra 𝕜 3 → V}
    (hstokes : SPlus = SMinus ∘ twPhysStokesHom 𝕜 (1 : 𝕜))
    {DExact DPlus DMinus : VorosCycleAlgebra 𝕜 3}
    (hDPlus : DPlus = twPhysStokesHom 𝕜 (-(1 / 2 : 𝕜)) DExact)
    (hDMinus : DMinus = twPhysStokesHom 𝕜 (1 / 2 : 𝕜) DExact) :
    SPlus DPlus = SMinus DMinus ∧
      SPlus DPlus =
        medianResumOp SPlus (fun q : ℚ ↦ twPhysStokesHom 𝕜 (algebraMap ℚ 𝕜 q)) DExact := by
  refine resurgent_invariance
    (𝔖 := fun q : ℚ ↦ twPhysStokesHom 𝕜 (algebraMap ℚ 𝕜 q)) ?_ ?_ ?_ ?_
  · intro a b; ext f; rw [Function.comp_apply, map_add, ← twPhysStokesHom_comp, AlgHom.comp_apply]
  · simpa using hstokes
  · simpa using hDPlus
  · simpa using hDMinus

/-- Airy-level double-well median resummation (`±` branches) for `s^2 = 1 + B`, `s ≠ 0`. -/
theorem dwFredholmAiry_median_of_sq (sign : Bool) (A₁ A₂ B s : ℂ) (hA₂ : A₂ ≠ 0)
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 + B) :
    dwFredholmAiry sign (if sign then A₁ * s⁻¹ else A₁ * s)
        (if sign then A₂ * s⁻¹ else A₂ * s) B =
      1 + A₁ * A₂⁻¹ + (A₁ + A₂⁻¹) * s := by
  have hB : B = s ^ 2 - 1 := by linear_combination -hs
  cases sign <;> simp [dwFredholmAiry_apply, hB] <;> field_simp [hA₂, hs0] <;> ring

/-- Airy-level triple-well median resummation (`±` branches) for `s₁^2 = 1 + B₁`, `s₂^2 = 1 + B₂`
(Eq. (151)). -/
theorem twFredholmAiry_median_of_sq (sign : Bool) (A₁ A₂ A₃ B₁ B₂ s₁ s₂ : ℂ)
    (hA₂ : A₂ ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hs₁ : s₁ ^ 2 = 1 + B₁) (hs₂ : s₂ ^ 2 = 1 + B₂) :
    twFredholmAiry sign
        (if sign then A₁ * s₁⁻¹ else A₁ * s₁)
        (if sign then A₂ * s₁⁻¹ * s₂⁻¹ else A₂ * s₁ * s₂)
        (if sign then A₃ * s₂⁻¹ else A₃ * s₂) B₁ B₂ =
      A₂⁻¹ * (A₁ + s₁) * (A₃ + s₂) + (1 + A₁ * s₁) * (1 + A₃ * s₂) := by
  have hB₁ : B₁ = s₁ ^ 2 - 1 := by linear_combination -hs₁
  have hB₂ : B₂ = s₂ ^ 2 - 1 := by linear_combination -hs₂
  cases sign <;> simp [twFredholmAiry_apply, hB₁, hB₂] <;> field_simp [hA₂, hs₁0, hs₂0] <;> ring

private lemma cpow_half_sq (z : ℂ) (hz : z ≠ 0) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma cpow_half_ne_zero (z : ℂ) (hz : z ≠ 0) : z ^ ((1 : ℂ) / 2) ≠ 0 :=
  (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hz

/-- **Double-Well Exact Median Resummation (Algebraic Square Root)** (Eq. (150) `\eqref{MR_DW}`). -/
theorem dwFredholmDW_median_of_sq (sign : Bool) (p Abar Bbar s : ℂ) (hA : Abar ≠ 0)
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 + Bbar) :
    dwFredholmDW sign p (if sign then Abar * s⁻¹ else Abar * s) Bbar =
      1 + Complex.exp (-2 * Real.pi * Complex.I * p) +
        (Complex.exp (-Real.pi * Complex.I * p) * Abar +
          Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) * s := by
  have hexp : Complex.exp (-Real.pi * Complex.I * p) ^ 2 =
      Complex.exp (-2 * Real.pi * Complex.I * p) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hB : Bbar = s ^ 2 - 1 := by linear_combination -hs
  cases sign <;> simp only [dwFredholmDW_apply, Bool.false_eq_true, ↓reduceIte, hB] <;>
    rw [← hexp] <;> field_simp [hA, hs0] <;> ring

/-- **Double-Well Exact Median Resummation** (Eq. (150) `\eqref{MR_DW}`):
`𝔖^{± 1/2}[𝔇^{±}] = 𝔇_{\mathrm{ex}}` identically when `Abar ≠ 0` and `1 + Bbar ≠ 0`. -/
theorem dwFredholmDW_median (sign : Bool) (p Abar Bbar : ℂ) (hA : Abar ≠ 0) (hB : 1 + Bbar ≠ 0) :
    dwFredholmDW sign p
        (if sign then Abar * ((1 + Bbar) ^ ((1 : ℂ) / 2))⁻¹
         else Abar * (1 + Bbar) ^ ((1 : ℂ) / 2)) Bbar =
      dwFredholmEx p Abar Bbar := by
  rw [dwFredholmEx_apply]
  exact dwFredholmDW_median_of_sq sign p Abar Bbar ((1 + Bbar) ^ ((1 : ℂ) / 2)) hA
    (cpow_half_ne_zero _ hB) (cpow_half_sq _ hB)

/-- **Triple-Well Exact Median Resummation (Algebraic Square Root)** (Eq. (151) `\eqref{MR_TW}`). -/
theorem twFredholmDW_median_of_sq (sign : Bool) (p Abar Bbar s : ℂ) (hA : Abar ≠ 0)
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 + Bbar) :
    twFredholmDW sign p (if sign then Abar * s⁻¹ else Abar * s) Bbar =
      (twCycleA 1 p Abar)⁻¹ * (twCycleA 0 p Abar + s) ^ 2 +
        (1 + twCycleA 0 p Abar * s) ^ 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hene : Complex.exp (Real.pi * Complex.I * p) ≠ 0 := Complex.exp_ne_zero _
  have hinv : (Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2)⁻¹ =
      Complex.exp (Real.pi * Complex.I * p) * Abar⁻¹ ^ 2 := by
    rw [mul_inv, show (-Real.pi : ℂ) * Complex.I * p = -(Real.pi * Complex.I * p) by ring,
      Complex.exp_neg, inv_inv, inv_pow]
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * p) =
      Complex.exp (Real.pi * Complex.I * p) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hB : Bbar = s ^ 2 - 1 := by linear_combination -hs
  simp only [twCycleA_apply, h01, ↓reduceIte, hinv]
  cases sign <;>
    simp only [twFredholmDW_apply, Bool.false_eq_true, ↓reduceIte, hB, hexp2] <;>
    field_simp [hA, hs0, hene] <;> ring

/-- **Triple-Well Exact Median Resummation** (Eq. (151) `\eqref{MR_TW}`):
`𝔖^{± 1/2}[𝔇^{±}] = 𝔇_{\mathrm{ex}}` identically when `Abar ≠ 0` and `1 + Bbar ≠ 0`. -/
theorem twFredholmDW_median (sign : Bool) (p Abar Bbar : ℂ) (hA : Abar ≠ 0) (hB : 1 + Bbar ≠ 0) :
    twFredholmDW sign p
        (if sign then Abar * ((1 + Bbar) ^ ((1 : ℂ) / 2))⁻¹
         else Abar * (1 + Bbar) ^ ((1 : ℂ) / 2)) Bbar =
      twFredholmEx p Abar Bbar := by
  rw [twFredholmEx_eq_cycle_form p Abar Bbar hA]
  exact twFredholmDW_median_of_sq sign p Abar Bbar ((1 + Bbar) ^ ((1 : ℂ) / 2)) hA
    (cpow_half_ne_zero _ hB) (cpow_half_sq _ hB)

/-- Formal `PowerSeries ℚ` median resummation identity via `Asymptotics.oneAddRpowSeries`. -/
theorem powerSeries_dwMedian_resum (e : PowerSeries ℚ) :
    let s := oneAddRpowSeries ℚ (1 / 2)
    let sinv := oneAddRpowSeries ℚ (-(1 / 2))
    (1 + e * sinv) * (1 + e * s) + e * sinv * PowerSeries.X = 1 + e ^ 2 + 2 * e * s := by
  intro s sinv
  have h1 : s * sinv = 1 := oneAddRpowSeries_mul_neg (1 / 2 : ℚ)
  have h2 : s ^ 2 = 1 + PowerSeries.X := oneAddRpowSeries_half_sq ℚ
  calc
    (1 + e * sinv) * (1 + e * s) + e * sinv * PowerSeries.X
      = 1 + e ^ 2 * (s * sinv) + e * (s + sinv * (1 + PowerSeries.X)) := by ring
    _ = 1 + e ^ 2 + e * (s + sinv * s ^ 2) := by rw [h1, mul_one, ← h2]
    _ = 1 + e ^ 2 + e * (s + s * (s * sinv)) := by ring
    _ = 1 + e ^ 2 + 2 * e * s := by rw [h1]; ring

end AlienAndMedianResummation

/-! ### §V.B & §VI: Exact Trigonometric Reductions and `ε = (-1)^q` Cancellation -/

section TrigReductionsAndCancellation

private lemma exp_two_pi_I_int (m : ℤ) : Complex.exp (2 * Real.pi * Complex.I * m) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * m = m * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exp_pi_I_int (m : ℤ) : Complex.exp (Real.pi * Complex.I * m) = (-1 : ℂ) ^ m := by
  rw [show (Real.pi : ℂ) * Complex.I * m = m * (Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma exp_neg_pi_I_nat (k : ℕ) :
    Complex.exp (-(Real.pi * Complex.I * (k : ℤ))) = (-1 : ℂ) ^ k := by
  rw [Complex.exp_neg, exp_pi_I_int, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma exp_neg_pi_I : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma exp_add_sub_cancel_mul (a B : ℂ) :
    Complex.exp a * (B * Complex.exp (-a)) = B := by
  rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

private lemma exp_neg_add_cancel_mul (a B : ℂ) :
    Complex.exp (-a) * (B * Complex.exp a) = B := by
  rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma one_sub_exp_neg_two_pi_I (z : ℂ) :
    1 - Complex.exp (-2 * Real.pi * Complex.I * z) =
      2 * Complex.I * Complex.sin (Real.pi * z) * Complex.exp (-Real.pi * Complex.I * z) := by
  rw [Complex.sin, show -(Real.pi * z) * Complex.I = -(Real.pi * z * Complex.I) by ring]
  have h1 : Complex.exp (Real.pi * z * Complex.I) * Complex.exp (-Real.pi * Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have h2 : Complex.exp (-(Real.pi * z * Complex.I)) * Complex.exp (-Real.pi * Complex.I * z) =
      Complex.exp (-2 * Real.pi * Complex.I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination -h1 + h2 -
    (Complex.exp (-(Real.pi * z * Complex.I)) - Complex.exp (Real.pi * z * Complex.I)) *
      Complex.exp (-Real.pi * Complex.I * z) * Complex.I_sq

private lemma one_sub_exp_two_pi_I (z : ℂ) :
    1 - Complex.exp (2 * Real.pi * Complex.I * z) =
      -2 * Complex.I * Complex.sin (Real.pi * z) * Complex.exp (Real.pi * Complex.I * z) := by
  rw [Complex.sin, show -(Real.pi * z) * Complex.I = -(Real.pi * z * Complex.I) by ring]
  have h1 :
      Complex.exp (-(Real.pi * z * Complex.I)) * Complex.exp (Real.pi * Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have h2 : Complex.exp (Real.pi * z * Complex.I) * Complex.exp (Real.pi * Complex.I * z) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination -h1 + h2 +
    (Complex.exp (-(Real.pi * z * Complex.I)) - Complex.exp (Real.pi * z * Complex.I)) *
      Complex.exp (Real.pi * Complex.I * z) * Complex.I_sq

private lemma one_add_exp_two_pi_I (z : ℂ) :
    1 + Complex.exp (2 * Real.pi * Complex.I * z) =
      2 * Complex.cos (Real.pi * z) * Complex.exp (Real.pi * Complex.I * z) := by
  rw [Complex.cos, show -(Real.pi * z) * Complex.I = -(Real.pi * z * Complex.I) by ring]
  have h1 :
      Complex.exp (-(Real.pi * z * Complex.I)) * Complex.exp (Real.pi * Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have h2 : Complex.exp (Real.pi * z * Complex.I) * Complex.exp (Real.pi * Complex.I * z) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination -h1 - h2

private lemma one_add_exp_neg_two_pi_I (z : ℂ) :
    1 + Complex.exp (-2 * Real.pi * Complex.I * z) =
      2 * Complex.cos (Real.pi * z) * Complex.exp (-Real.pi * Complex.I * z) := by
  rw [Complex.cos, show -(Real.pi * z) * Complex.I = -(Real.pi * z * Complex.I) by ring]
  have h1 : Complex.exp (Real.pi * z * Complex.I) * Complex.exp (-Real.pi * Complex.I * z) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have h2 : Complex.exp (-(Real.pi * z * Complex.I)) * Complex.exp (-Real.pi * Complex.I * z) =
      Complex.exp (-2 * Real.pi * Complex.I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination -h1 - h2

private lemma I_mul_eps_eq_exp {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Complex.I * ε = Complex.exp (Real.pi * Complex.I * ε / 2) := by
  rcases hε with rfl | rfl
  · rw [mul_one, show (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  · rw [mul_neg_one, show (Real.pi : ℂ) * Complex.I * -1 / 2 = -(Real.pi / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma neg_I_mul_eps_eq_exp {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    -(Complex.I * ε) = Complex.exp (-Real.pi * Complex.I * ε / 2) := by
  rcases hε with rfl | rfl
  · rw [mul_one, show -Real.pi * Complex.I * 1 / 2 = -(Real.pi / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · rw [mul_neg_one, neg_neg, show -Real.pi * Complex.I * -1 / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]

private lemma dw_shift_A1 (k : ℕ) (p δ : ℂ) :
    Complex.exp (-Real.pi * Complex.I * p) * dwAbarLeading (dwHarmonicEnergy true k p + δ) =
      -Complex.exp (-2 * Real.pi * Complex.I * δ) := by
  simp only [dwAbarLeading_apply, dwHarmonicEnergy_apply, ↓reduceIte, ← Complex.exp_add]
  rw [show -Real.pi * Complex.I * p +
      -2 * Real.pi * Complex.I * ((k : ℂ) + (1 + -p) / 2 + δ) =
      -(2 * Real.pi * Complex.I * (k : ℤ)) + -(Real.pi * Complex.I) +
        (-2 * Real.pi * Complex.I * δ) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg, exp_two_pi_I_int, inv_one,
    exp_neg_pi_I, one_mul, neg_one_mul]

private lemma dw_shift_A2 (k : ℕ) (p δ : ℂ) :
    Complex.exp (-Real.pi * Complex.I * p) *
        (dwAbarLeading (dwHarmonicEnergy true k p + δ))⁻¹ =
      -Complex.exp (2 * Real.pi * Complex.I * (δ - p)) := by
  simp only [dwAbarLeading_apply, dwHarmonicEnergy_apply, ↓reduceIte, ← Complex.exp_neg,
    ← Complex.exp_add]
  rw [show -Real.pi * Complex.I * p +
      -(-2 * Real.pi * Complex.I * ((k : ℂ) + (1 + -p) / 2 + δ)) =
      2 * Real.pi * Complex.I * (k : ℤ) + Real.pi * Complex.I +
        2 * Real.pi * Complex.I * (δ - p) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, exp_two_pi_I_int, Complex.exp_pi_mul_I, one_mul, neg_one_mul]

/-- **Double-Well Exact Trigonometric Reduction** (Eq. (69)). -/
theorem dwFredholmDW_trig_eq (sign : Bool) (k : ℕ) (p δ B : ℂ) :
    let E := dwHarmonicEnergy true k p + δ
    dwFredholmDW sign p (dwAbarLeading E) B =
      Complex.exp (-Real.pi * Complex.I * p) *
        (4 * Complex.sin (Real.pi * δ) * Complex.sin (Real.pi * (δ - p)) -
          B * Complex.exp ((if sign then 1 else -1) * Real.pi * Complex.I * (p - 2 * δ))) := by
  intro E
  have h1 : 1 + Complex.exp (-Real.pi * Complex.I * p) * dwAbarLeading E =
      2 * Complex.I * Complex.sin (Real.pi * δ) * Complex.exp (-Real.pi * Complex.I * δ) := by
    rw [dw_shift_A1, ← sub_eq_add_neg, one_sub_exp_neg_two_pi_I]
  have h2 : 1 + Complex.exp (-Real.pi * Complex.I * p) * (dwAbarLeading E)⁻¹ =
      -2 * Complex.I * Complex.sin (Real.pi * (δ - p)) *
        Complex.exp (Real.pi * Complex.I * (δ - p)) := by
    rw [dw_shift_A2, ← sub_eq_add_neg, one_sub_exp_two_pi_I]
  have hexp : Complex.exp (-Real.pi * Complex.I * δ) *
      Complex.exp (Real.pi * Complex.I * (δ - p)) = Complex.exp (-Real.pi * Complex.I * p) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [dwFredholmDW_apply, h1, h2]
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hA2 : Complex.exp (-Real.pi * Complex.I * p) * (dwAbarLeading E)⁻¹ =
        -Complex.exp (2 * Real.pi * Complex.I * (δ - p)) := dw_shift_A2 k p δ
    have hB : Complex.exp (-Real.pi * Complex.I * p) *
        (B * Complex.exp (-1 * Real.pi * Complex.I * (p - 2 * δ))) =
        B * Complex.exp (2 * Real.pi * Complex.I * (δ - p)) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    rw [hA2, mul_sub (Complex.exp (-Real.pi * Complex.I * p)), hB]
    linear_combination 4 * Complex.sin (Real.pi * δ) * Complex.sin (Real.pi * (δ - p)) *
      (hexp - Complex.exp (-Real.pi * Complex.I * δ) *
        Complex.exp (Real.pi * Complex.I * (δ - p)) * Complex.I_sq)
  · simp only [↓reduceIte]
    have hA1 : Complex.exp (-Real.pi * Complex.I * p) * dwAbarLeading E =
        -Complex.exp (-2 * Real.pi * Complex.I * δ) := dw_shift_A1 k p δ
    have hB : Complex.exp (-Real.pi * Complex.I * p) *
        (B * Complex.exp (1 * Real.pi * Complex.I * (p - 2 * δ))) =
        B * Complex.exp (-2 * Real.pi * Complex.I * δ) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    rw [hA1, mul_sub (Complex.exp (-Real.pi * Complex.I * p)), hB]
    linear_combination 4 * Complex.sin (Real.pi * δ) * Complex.sin (Real.pi * (δ - p)) *
      (hexp - Complex.exp (-Real.pi * Complex.I * δ) *
        Complex.exp (Real.pi * Complex.I * (δ - p)) * Complex.I_sq)

/-- **Double-Well Exact Quantization Equivalence** (Eq. (69)). -/
theorem dwFredholmDW_eq_zero_iff_trig (sign : Bool) (k : ℕ) (p δ B : ℂ) :
    dwFredholmDW sign p (dwAbarLeading (dwHarmonicEnergy true k p + δ)) B = 0 ↔
      4 * Complex.sin (Real.pi * δ) * Complex.sin (Real.pi * (δ - p)) -
        B * Complex.exp ((if sign then 1 else -1) * Real.pi * Complex.I * (p - 2 * δ)) = 0 := by
  rw [dwFredholmDW_trig_eq, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

/-- **Median-Resummed Double-Well Trigonometric Reduction** (Eq. (150)). -/
theorem dwFredholmEx_trig_eq (k : ℕ) (p δ B : ℂ) :
    let E := dwHarmonicEnergy true k p + δ
    dwFredholmEx p (dwAbarLeading E) B =
      2 * Complex.exp (-Real.pi * Complex.I * p) *
        (Complex.cos (Real.pi * p) -
          Complex.cos (Real.pi * (2 * δ - p)) * (1 + B) ^ ((1 : ℂ) / 2)) := by
  intro E
  have h1 := one_add_exp_neg_two_pi_I p
  have ha : Complex.exp (-Real.pi * Complex.I * p) *
      Complex.exp (Real.pi * (2 * δ - p) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * (δ - p)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hb : Complex.exp (-Real.pi * Complex.I * p) *
      Complex.exp (-(Real.pi * (2 * δ - p) * Complex.I)) =
      Complex.exp (-2 * Real.pi * Complex.I * δ) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [dwFredholmEx_apply, h1, dw_shift_A1, dw_shift_A2]; nth_rw 3 [Complex.cos]
  rw [show -(Real.pi * (2 * δ - p)) * Complex.I = -(Real.pi * (2 * δ - p) * Complex.I) by ring]
  linear_combination (ha + hb) * (1 + B) ^ ((1 : ℂ) / 2)

/-- Vanishing equivalence for `dwFredholmEx` at `E = dwHarmonicEnergy true k p + δ`. -/
theorem dwFredholmEx_eq_zero_iff_trig (k : ℕ) (p δ B : ℂ) :
    dwFredholmEx p (dwAbarLeading (dwHarmonicEnergy true k p + δ)) B = 0 ↔
      Complex.cos (Real.pi * (2 * δ - p)) * (1 + B) ^ ((1 : ℂ) / 2) =
        Complex.cos (Real.pi * p) := by
  rw [dwFredholmEx_trig_eq, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)), sub_eq_zero, eq_comm]

/-- Single `ε`-branch factor of `twFredholmDW` (Eq. (63) `\eqref{eq:QcondTW2}`). -/
def twFredholmDWFactor (sign : Bool) (ε p Abar Bbar : ℂ) : ℂ :=
  if sign then
    (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
      (1 + Complex.I * ε * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) + Bbar
  else
    (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) *
      (1 - Complex.I * ε * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) + Bbar

/-- Definitional unfolding of `twFredholmDWFactor`. -/
theorem twFredholmDWFactor_def :
    twFredholmDWFactor = fun (sign : Bool) ε p Abar Bbar ↦
      if sign then
        (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
          (1 + Complex.I * ε * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) + Bbar
      else
        (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) *
          (1 - Complex.I * ε * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) + Bbar := (rfl)

@[simp, grind =]
theorem twFredholmDWFactor_apply (sign : Bool) (ε p Abar Bbar : ℂ) :
    twFredholmDWFactor sign ε p Abar Bbar =
      if sign then
        (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
          (1 + Complex.I * ε * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) + Bbar
      else
        (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) *
          (1 - Complex.I * ε * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) + Bbar := (rfl)

/-- Product factorization of `twFredholmDW` via `twFredholmDWFactor` at `ε ∈ {-1, 1}`. -/
theorem twFredholmDW_eq_factor_mul (sign : Bool) (p Abar Bbar : ℂ) (hA : Abar ≠ 0) :
    twFredholmDW sign p Abar Bbar =
      (if sign then Complex.exp (2 * Real.pi * Complex.I * p) * Abar ^ 2
       else Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹) *
        (twFredholmDWFactor sign (-1) p Abar Bbar * twFredholmDWFactor sign 1 p Abar Bbar) := by
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, twFredholmDWFactor_apply]
    rw [twFredholmDW_false_eq_mul_prod p Abar Bbar hA]; ring
  · simp only [↓reduceIte, twFredholmDWFactor_apply]
    rw [twFredholmDW_true_eq_mul_prod p Abar Bbar hA]; ring

/-- **Triple-Well Inner-Vacuum Trigonometric Reduction** (Eq. (70)). -/
theorem twFredholmDWFactor_inner_trig_eq (sign : Bool) (k : ℕ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (p δ B : ℂ) :
    let E := twInnerHarmonicEnergy k p + δ
    twFredholmDWFactor sign ε p (dwAbarLeading E) B =
      (-1 : ℂ) ^ k *
        Complex.exp ((if sign then 1 else -1) *
          Real.pi * Complex.I * (1 / 2 - (3 * p - ε) / 4 + 2 * δ)) *
        (4 * Complex.cos (Real.pi * ((k : ℂ) / 2 + (1 - 3 * p) / 4 + δ)) *
            Complex.cos (Real.pi * ((k : ℂ) / 2 + (1 + ε) / 4 + δ)) +
          (-1 : ℂ) ^ k * B *
            Complex.exp ((if sign then -1 else 1) *
              Real.pi * Complex.I * (1 / 2 - (3 * p - ε) / 4 + 2 * δ))) := by
  intro E
  set θ₁ : ℂ := (k : ℂ) / 2 + (1 - 3 * p) / 4 + δ
  set θ₂ : ℂ := (k : ℂ) / 2 + (1 + ε) / 4 + δ
  set φ : ℂ := Real.pi * Complex.I * (1 / 2 - (3 * p - ε) / 4 + 2 * δ)
  have hsumθ : θ₁ + θ₂ = (k : ℤ) + (1 / 2 - (3 * p - ε) / 4 + 2 * δ) := by
    simp only [θ₁, θ₂, Int.cast_natCast]; ring
  have hksq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  cases sign
  · have ha1 : Complex.exp (Real.pi * Complex.I * p) * dwAbarLeading E =
        Complex.exp (-2 * Real.pi * Complex.I * θ₁) := by
      simp only [dwAbarLeading_apply, E, twInnerHarmonicEnergy_apply, ← Complex.exp_add]
      congr 1; simp only [θ₁]; ring
    have ha2 : -(Complex.I * ε) * Complex.exp (-Real.pi * Complex.I * p / 2) * dwAbarLeading E =
        Complex.exp (-2 * Real.pi * Complex.I * θ₂) := by
      simp only [dwAbarLeading_apply, E, twInnerHarmonicEnergy_apply]
      rw [neg_I_mul_eps_eq_exp hε, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [θ₂]; ring
    have hp : Complex.exp (-Real.pi * Complex.I * θ₁) *
        Complex.exp (-Real.pi * Complex.I * θ₂) = (-1 : ℂ) ^ k * Complex.exp (-φ) := by
      rw [← Complex.exp_add, show -Real.pi * Complex.I * θ₁ + -Real.pi * Complex.I * θ₂ =
          -(Real.pi * Complex.I * (k : ℤ)) + -φ by
        rw [show -Real.pi * Complex.I * θ₁ + -Real.pi * Complex.I * θ₂ =
          -Real.pi * Complex.I * (θ₁ + θ₂) by ring, hsumθ]; simp only [φ]; ring,
        Complex.exp_add, exp_neg_pi_I_nat]
    have hB : (-1 : ℂ) ^ k * Complex.exp (-φ) * ((-1 : ℂ) ^ k * B * Complex.exp φ) = B := by
      rw [show (-1 : ℂ) ^ k * Complex.exp (-φ) * ((-1 : ℂ) ^ k * B * Complex.exp φ) =
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (Complex.exp (-φ) * (B * Complex.exp φ)) by ring,
        hksq, one_mul, exp_neg_add_cancel_mul]
    have hφn : Complex.exp (-1 * Real.pi * Complex.I * (1 / 2 - (3 * p - ε) / 4 + 2 * δ)) =
        Complex.exp (-φ) := by congr 1; simp only [φ]; ring
    have hφp : Complex.exp (1 * Real.pi * Complex.I * (1 / 2 - (3 * p - ε) / 4 + 2 * δ)) =
        Complex.exp φ := by congr 1; simp only [φ]; ring
    simp only [twFredholmDWFactor_apply, Bool.false_eq_true, ↓reduceIte]
    rw [show 1 - Complex.I * ε * Complex.exp (-Real.pi * Complex.I * p / 2) * dwAbarLeading E =
        1 + -(Complex.I * ε) * Complex.exp (-Real.pi * Complex.I * p / 2) * dwAbarLeading E by ring,
      ha1, ha2, one_add_exp_neg_two_pi_I θ₁, one_add_exp_neg_two_pi_I θ₂, hφn, hφp,
      mul_add ((-1 : ℂ) ^ k * Complex.exp (-φ)), hB]
    linear_combination 4 * Complex.cos (Real.pi * θ₁) * Complex.cos (Real.pi * θ₂) * hp
  · have ha1 : Complex.exp (-Real.pi * Complex.I * p) * (dwAbarLeading E)⁻¹ =
        Complex.exp (2 * Real.pi * Complex.I * θ₁) := by
      simp only [dwAbarLeading_apply, E, twInnerHarmonicEnergy_apply, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1; simp only [θ₁]; ring
    have ha2 : Complex.I * ε * Complex.exp (Real.pi * Complex.I * p / 2) * (dwAbarLeading E)⁻¹ =
        Complex.exp (2 * Real.pi * Complex.I * θ₂) := by
      simp only [dwAbarLeading_apply, E, twInnerHarmonicEnergy_apply, ← Complex.exp_neg]
      rw [I_mul_eps_eq_exp hε, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [θ₂]; ring
    have hp : Complex.exp (Real.pi * Complex.I * θ₁) *
        Complex.exp (Real.pi * Complex.I * θ₂) = (-1 : ℂ) ^ k * Complex.exp φ := by
      rw [← Complex.exp_add, show Real.pi * Complex.I * θ₁ + Real.pi * Complex.I * θ₂ =
          Real.pi * Complex.I * (k : ℤ) + φ by
        rw [← mul_add, hsumθ]; simp only [φ]; ring,
        Complex.exp_add, exp_pi_I_int, zpow_natCast]
    have hB : (-1 : ℂ) ^ k * Complex.exp φ * ((-1 : ℂ) ^ k * B * Complex.exp (-φ)) = B := by
      rw [show (-1 : ℂ) ^ k * Complex.exp φ * ((-1 : ℂ) ^ k * B * Complex.exp (-φ)) =
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (Complex.exp φ * (B * Complex.exp (-φ))) by ring,
        hksq, one_mul, exp_add_sub_cancel_mul]
    have hφn : Complex.exp (-1 * Real.pi * Complex.I * (1 / 2 - (3 * p - ε) / 4 + 2 * δ)) =
        Complex.exp (-φ) := by congr 1; simp only [φ]; ring
    have hφp : Complex.exp (1 * Real.pi * Complex.I * (1 / 2 - (3 * p - ε) / 4 + 2 * δ)) =
        Complex.exp φ := by congr 1; simp only [φ]; ring
    simp only [twFredholmDWFactor_apply, ↓reduceIte]
    rw [ha1, ha2, one_add_exp_two_pi_I θ₁, one_add_exp_two_pi_I θ₂, hφp, hφn,
      mul_add ((-1 : ℂ) ^ k * Complex.exp φ), hB]
    linear_combination 4 * Complex.cos (Real.pi * θ₁) * Complex.cos (Real.pi * θ₂) * hp

/-- **Triple-Well Outer-Vacua Trigonometric Reduction** (Eq. (71)). -/
theorem twFredholmDWFactor_outer_trig_eq (sign : Bool) (k : ℕ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (p δ B : ℂ) :
    let E := twOuterHarmonicEnergy k p + δ
    twFredholmDWFactor sign ε p (dwAbarLeading E) B =
      -Complex.exp ((if sign then 1 else -1) *
          Real.pi * Complex.I * ((3 * p + ε) / 4 + 2 * δ)) *
        (4 * Complex.sin (Real.pi * δ) * Complex.sin (Real.pi * ((3 * p + ε) / 4 + δ)) -
          B * Complex.exp ((if sign then -1 else 1) *
            Real.pi * Complex.I * ((3 * p + ε) / 4 + 2 * δ))) := by
  intro E
  set θ₂ : ℂ := (3 * p + ε) / 4 + δ
  set φ : ℂ := Real.pi * Complex.I * ((3 * p + ε) / 4 + 2 * δ)
  cases sign
  · have ha1 : Complex.exp (Real.pi * Complex.I * p) * dwAbarLeading E =
        -Complex.exp (-2 * Real.pi * Complex.I * δ) := by
      simp only [dwAbarLeading_apply, E, twOuterHarmonicEnergy_apply, ← Complex.exp_add]
      rw [show Real.pi * Complex.I * p +
          -2 * Real.pi * Complex.I * ((k : ℂ) + (1 + p) / 2 + δ) =
          -(2 * Real.pi * Complex.I * (k : ℤ)) + -(Real.pi * Complex.I) +
            (-2 * Real.pi * Complex.I * δ) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_neg, exp_two_pi_I_int, inv_one,
        exp_neg_pi_I, one_mul, neg_one_mul]
    have ha2 : -(Complex.I * ε) * Complex.exp (-Real.pi * Complex.I * p / 2) * dwAbarLeading E =
        -Complex.exp (-2 * Real.pi * Complex.I * θ₂) := by
      simp only [dwAbarLeading_apply, E, twOuterHarmonicEnergy_apply]
      rw [neg_I_mul_eps_eq_exp hε, ← Complex.exp_add, ← Complex.exp_add,
        show -Real.pi * Complex.I * ε / 2 + -Real.pi * Complex.I * p / 2 +
          -2 * Real.pi * Complex.I * ((k : ℂ) + (1 + p) / 2 + δ) =
          -(2 * Real.pi * Complex.I * (k : ℤ)) + -(Real.pi * Complex.I) +
            (-2 * Real.pi * Complex.I * θ₂) by simp only [θ₂]; push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_neg, exp_two_pi_I_int, inv_one,
        exp_neg_pi_I, one_mul, neg_one_mul]
    have hp : Complex.exp (-Real.pi * Complex.I * δ) *
        Complex.exp (-Real.pi * Complex.I * θ₂) = Complex.exp (-φ) := by
      rw [← Complex.exp_add]; congr 1; simp only [θ₂, φ]; ring
    have hB : -Complex.exp (-φ) * (B * Complex.exp φ) = -B := by
      rw [neg_mul, exp_neg_add_cancel_mul]
    have hφn : Complex.exp (-1 * Real.pi * Complex.I * ((3 * p + ε) / 4 + 2 * δ)) =
        Complex.exp (-φ) := by congr 1; simp only [φ]; ring
    have hφp : Complex.exp (1 * Real.pi * Complex.I * ((3 * p + ε) / 4 + 2 * δ)) =
        Complex.exp φ := by congr 1; simp only [φ]; ring
    simp only [twFredholmDWFactor_apply, Bool.false_eq_true, ↓reduceIte]
    rw [show 1 - Complex.I * ε * Complex.exp (-Real.pi * Complex.I * p / 2) * dwAbarLeading E =
        1 + -(Complex.I * ε) * Complex.exp (-Real.pi * Complex.I * p / 2) * dwAbarLeading E by ring,
      ha1, ha2, ← sub_eq_add_neg, ← sub_eq_add_neg,
      one_sub_exp_neg_two_pi_I δ, one_sub_exp_neg_two_pi_I θ₂, hφn, hφp,
      mul_sub (-Complex.exp (-φ)), hB, sub_neg_eq_add]
    linear_combination 4 * Complex.sin (Real.pi * δ) * Complex.sin (Real.pi * θ₂) *
      (Complex.exp (-Real.pi * Complex.I * δ) * Complex.exp (-Real.pi * Complex.I * θ₂) *
        Complex.I_sq - hp)
  · have ha1 : Complex.exp (-Real.pi * Complex.I * p) * (dwAbarLeading E)⁻¹ =
        -Complex.exp (2 * Real.pi * Complex.I * δ) := by
      simp only [dwAbarLeading_apply, E, twOuterHarmonicEnergy_apply, ← Complex.exp_neg,
        ← Complex.exp_add]
      rw [show -Real.pi * Complex.I * p +
          -(-2 * Real.pi * Complex.I * ((k : ℂ) + (1 + p) / 2 + δ)) =
          2 * Real.pi * Complex.I * (k : ℤ) + Real.pi * Complex.I +
            2 * Real.pi * Complex.I * δ by push_cast; ring,
        Complex.exp_add, Complex.exp_add, exp_two_pi_I_int, Complex.exp_pi_mul_I, one_mul,
        neg_one_mul]
    have ha2 : Complex.I * ε * Complex.exp (Real.pi * Complex.I * p / 2) * (dwAbarLeading E)⁻¹ =
        -Complex.exp (2 * Real.pi * Complex.I * θ₂) := by
      simp only [dwAbarLeading_apply, E, twOuterHarmonicEnergy_apply, ← Complex.exp_neg]
      rw [I_mul_eps_eq_exp hε, ← Complex.exp_add, ← Complex.exp_add,
        show Real.pi * Complex.I * ε / 2 + Real.pi * Complex.I * p / 2 +
          -(-2 * Real.pi * Complex.I * ((k : ℂ) + (1 + p) / 2 + δ)) =
          2 * Real.pi * Complex.I * (k : ℤ) + Real.pi * Complex.I +
            2 * Real.pi * Complex.I * θ₂ by simp only [θ₂]; push_cast; ring,
        Complex.exp_add, Complex.exp_add, exp_two_pi_I_int, Complex.exp_pi_mul_I, one_mul,
        neg_one_mul]
    have hp : Complex.exp (Real.pi * Complex.I * δ) *
        Complex.exp (Real.pi * Complex.I * θ₂) = Complex.exp φ := by
      rw [← Complex.exp_add]; congr 1; simp only [θ₂, φ]; ring
    have hB : -Complex.exp φ * (B * Complex.exp (-φ)) = -B := by
      rw [neg_mul, exp_add_sub_cancel_mul]
    have hφn : Complex.exp (-1 * Real.pi * Complex.I * ((3 * p + ε) / 4 + 2 * δ)) =
        Complex.exp (-φ) := by congr 1; simp only [φ]; ring
    have hφp : Complex.exp (1 * Real.pi * Complex.I * ((3 * p + ε) / 4 + 2 * δ)) =
        Complex.exp φ := by congr 1; simp only [φ]; ring
    simp only [twFredholmDWFactor_apply, ↓reduceIte]
    rw [ha1, ha2, ← sub_eq_add_neg, ← sub_eq_add_neg,
      one_sub_exp_two_pi_I δ, one_sub_exp_two_pi_I θ₂, hφp, hφn,
      mul_sub (-Complex.exp φ), hB, sub_neg_eq_add]
    linear_combination 4 * Complex.sin (Real.pi * δ) * Complex.sin (Real.pi * θ₂) *
      (Complex.exp (Real.pi * Complex.I * δ) * Complex.exp (Real.pi * Complex.I * θ₂) *
        Complex.I_sq - hp)

/-- Single `ε`-branch factor of the median-resummed triple-well quantization function
`twFredholmEx` (Eq. (151) `\eqref{MR_TW}`). -/
def twFredholmExFactor (ε p Abar Bbar : ℂ) : ℂ :=
  Complex.exp (3 * Real.pi * Complex.I * p / 2) - Complex.I * ε +
    (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ -
      Complex.I * ε * Complex.exp (Real.pi * Complex.I * p) * Abar) *
      (1 + Bbar) ^ ((1 : ℂ) / 2)

/-- Definitional unfolding of `twFredholmExFactor`. -/
theorem twFredholmExFactor_def :
    twFredholmExFactor = fun ε p Abar Bbar ↦
      Complex.exp (3 * Real.pi * Complex.I * p / 2) - Complex.I * ε +
        (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ -
          Complex.I * ε * Complex.exp (Real.pi * Complex.I * p) * Abar) *
          (1 + Bbar) ^ ((1 : ℂ) / 2) := (rfl)

@[simp, grind =]
theorem twFredholmExFactor_apply (ε p Abar Bbar : ℂ) :
    twFredholmExFactor ε p Abar Bbar =
      Complex.exp (3 * Real.pi * Complex.I * p / 2) - Complex.I * ε +
        (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ -
          Complex.I * ε * Complex.exp (Real.pi * Complex.I * p) * Abar) *
          (1 + Bbar) ^ ((1 : ℂ) / 2) := (rfl)

/-- Product factorization of `twFredholmEx` via `twFredholmExFactor` at `ε = -1` and `ε = 1`. -/
theorem twFredholmEx_eq_factor_mul (p Abar Bbar : ℂ) :
    twFredholmEx p Abar Bbar =
      twFredholmExFactor (-1) p Abar Bbar * twFredholmExFactor 1 p Abar Bbar := by
  simp only [twFredholmEx_apply, twFredholmExFactor_apply]; ring_nf

/-- Outer-vacua trigonometric reduction of `twFredholmExFactor` at `p = twParamOfQ q`. -/
theorem twFredholmExFactor_outer_trig_eq (k : ℕ) (ε q δ B : ℂ) :
    let p := twParamOfQ q
    let E := twOuterHarmonicEnergy k p + δ
    twFredholmExFactor ε p (dwAbarLeading E) B =
      Complex.I * ((Complex.exp (Real.pi * Complex.I * q) - ε) -
        (Complex.exp (Real.pi * Complex.I * (q + 2 * δ)) -
          ε * Complex.exp (-2 * Real.pi * Complex.I * δ)) * (1 + B) ^ ((1 : ℂ) / 2)) := by
  intro p E
  have hp3 : Complex.exp (3 * Real.pi * Complex.I * p / 2) =
      Complex.I * Complex.exp (Real.pi * Complex.I * q) := by
    simp only [p, twParamOfQ_apply]
    rw [show 3 * Real.pi * Complex.I * ((2 * q + 1) / 3) / 2 =
        Real.pi / 2 * Complex.I + Real.pi * Complex.I * q by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hA1 : Complex.exp (Real.pi * Complex.I * p / 2) * (dwAbarLeading E)⁻¹ =
      -Complex.I * Complex.exp (Real.pi * Complex.I * (q + 2 * δ)) := by
    simp only [dwAbarLeading_apply, E, twOuterHarmonicEnergy_apply, p, twParamOfQ_apply,
      ← Complex.exp_neg, ← Complex.exp_add]
    rw [show Real.pi * Complex.I * ((2 * q + 1) / 3) / 2 +
        -(-2 * Real.pi * Complex.I * ((k : ℂ) + (1 + (2 * q + 1) / 3) / 2 + δ)) =
        (2 * Real.pi * Complex.I * (k : ℤ) + Real.pi * Complex.I + Real.pi / 2 * Complex.I) +
          Real.pi * Complex.I * (q + 2 * δ) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, exp_two_pi_I_int, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
    ring
  have hA2 : Complex.exp (Real.pi * Complex.I * p) * dwAbarLeading E =
      -Complex.exp (-2 * Real.pi * Complex.I * δ) := by
    simp only [dwAbarLeading_apply, E, twOuterHarmonicEnergy_apply, ← Complex.exp_add]
    rw [show Real.pi * Complex.I * p +
        -2 * Real.pi * Complex.I * ((k : ℂ) + (1 + p) / 2 + δ) =
        -(2 * Real.pi * Complex.I * (k : ℤ)) + -(Real.pi * Complex.I) +
          (-2 * Real.pi * Complex.I * δ) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg, exp_two_pi_I_int, inv_one,
      exp_neg_pi_I, one_mul, neg_one_mul]
  rw [twFredholmExFactor_apply, hp3, hA1, mul_assoc (Complex.I * ε), hA2]; ring

/-- Inner-vacuum trigonometric reduction of `twFredholmExFactor` at `p = twParamOfQ q`. -/
theorem twFredholmExFactor_inner_trig_eq (k : ℕ) (ε q δ B : ℂ) :
    let p := twParamOfQ q
    let E := twInnerHarmonicEnergy k p + δ
    twFredholmExFactor ε p (dwAbarLeading E) B =
      Complex.I * ((Complex.exp (Real.pi * Complex.I * q) - ε) +
        (-1 : ℂ) ^ k * (Complex.exp (2 * Real.pi * Complex.I * δ) -
          ε * Complex.exp (Real.pi * Complex.I * q - 2 * Real.pi * Complex.I * δ)) *
          (1 + B) ^ ((1 : ℂ) / 2)) := by
  intro p E
  have hp3 : Complex.exp (3 * Real.pi * Complex.I * p / 2) =
      Complex.I * Complex.exp (Real.pi * Complex.I * q) := by
    simp only [p, twParamOfQ_apply]
    rw [show 3 * Real.pi * Complex.I * ((2 * q + 1) / 3) / 2 =
        Real.pi / 2 * Complex.I + Real.pi * Complex.I * q by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have hA1 : Complex.exp (Real.pi * Complex.I * p / 2) * (dwAbarLeading E)⁻¹ =
      Complex.I * (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * δ) := by
    simp only [dwAbarLeading_apply, E, twInnerHarmonicEnergy_apply, ← Complex.exp_neg,
      ← Complex.exp_add]
    rw [show Real.pi * Complex.I * p / 2 +
        -(-2 * Real.pi * Complex.I * (1 / 2 * ((k : ℂ) + (1 - p) / 2) + δ)) =
        Real.pi / 2 * Complex.I + Real.pi * Complex.I * (k : ℤ) +
          2 * Real.pi * Complex.I * δ by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, exp_pi_I_int, zpow_natCast]
  have hA2 : Complex.exp (Real.pi * Complex.I * p) * dwAbarLeading E =
      (-1 : ℂ) ^ k * Complex.exp (Real.pi * Complex.I * q - 2 * Real.pi * Complex.I * δ) := by
    simp only [dwAbarLeading_apply, E, twInnerHarmonicEnergy_apply, p, twParamOfQ_apply,
      ← Complex.exp_add]
    rw [show Real.pi * Complex.I * ((2 * q + 1) / 3) +
        -2 * Real.pi * Complex.I * (1 / 2 * ((k : ℂ) + (1 - (2 * q + 1) / 3) / 2) + δ) =
        -(Real.pi * Complex.I * (k : ℤ)) +
          (Real.pi * Complex.I * q - 2 * Real.pi * Complex.I * δ) by push_cast; ring,
      Complex.exp_add, exp_neg_pi_I_nat]
  rw [twFredholmExFactor_apply, hp3, hA1, mul_assoc (Complex.I * ε), hA2]; ring

/-- **Exact Outer-Vacua `ε = (-1)^q` Cancellation** (Eq. (157) `\eqref{eq:TW_delta1_out_Aborel}`).
-/
theorem twFredholmExFactor_outer_cancel (k : ℕ) (q : ℤ) (B : ℂ) :
    twFredholmExFactor ((-1 : ℂ) ^ q) (twParamOfQ q)
        (dwAbarLeading (twOuterHarmonicEnergy k (twParamOfQ q))) B = 0 := by
  have h := twFredholmExFactor_outer_trig_eq k ((-1 : ℂ) ^ q) q 0 B
  simp only [add_zero, mul_zero, Complex.exp_zero, mul_one, exp_pi_I_int, sub_self,
    zero_mul] at h
  exact h

/-- All-orders vanishing of `twFredholmEx` at the outer harmonic level for `q : ℤ`. -/
theorem twFredholmEx_outer_vanish_all_B (k : ℕ) (q : ℤ) (B : ℂ) :
    twFredholmEx (twParamOfQ q) (dwAbarLeading (twOuterHarmonicEnergy k (twParamOfQ q))) B = 0 := by
  rw [twFredholmEx_eq_factor_mul]
  rcases Int.even_or_odd q with hq | hq
  · have h1 : (-1 : ℂ) ^ q = 1 := hq.neg_one_zpow
    rw [← h1, twFredholmExFactor_outer_cancel, mul_zero]
  · have h1 : (-1 : ℂ) ^ q = -1 := hq.neg_one_zpow
    rw [← h1, twFredholmExFactor_outer_cancel, zero_mul]

/-- **Exact Inner-Vacuum `ε = (-1)^q` Cancellation** (Eq. (154) `\eqref{eq:TW_delta1_in_Aborel}`).
-/
theorem twFredholmExFactor_inner_cancel (k : ℕ) (q : ℤ) (B : ℂ) :
    twFredholmExFactor ((-1 : ℂ) ^ q) (twParamOfQ q)
        (dwAbarLeading (twInnerHarmonicEnergy k (twParamOfQ q))) B = 0 := by
  have h := twFredholmExFactor_inner_trig_eq k ((-1 : ℂ) ^ q) q 0 B
  have hpow : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show q + q = 2 * q by ring, zpow_mul]; norm_num
  simp only [mul_zero, Complex.exp_zero, sub_zero, exp_pi_I_int, sub_self, hpow, zero_mul,
    add_zero] at h
  exact h

/-- All-orders vanishing of `twFredholmEx` at the inner harmonic level for `q : ℤ`. -/
theorem twFredholmEx_inner_vanish_all_B (k : ℕ) (q : ℤ) (B : ℂ) :
    twFredholmEx (twParamOfQ q) (dwAbarLeading (twInnerHarmonicEnergy k (twParamOfQ q))) B = 0 := by
  rw [twFredholmEx_eq_factor_mul]
  rcases Int.even_or_odd q with hq | hq
  · have h1 : (-1 : ℂ) ^ q = 1 := hq.neg_one_zpow
    rw [← h1, twFredholmExFactor_inner_cancel, mul_zero]
  · have h1 : (-1 : ℂ) ^ q = -1 := hq.neg_one_zpow
    rw [← h1, twFredholmExFactor_inner_cancel, zero_mul]

end TrigReductionsAndCancellation

/-! ### §V.B.1: Gamma–Digamma Limit, Instanton Fading, and QES Conditions -/

section GammaDigammaAndQES

private lemma gamma_inv_eq_zero_of_neg_nat {z : ℂ} (m : ℕ) (hm : z = -(m : ℂ)) :
    (Complex.Gamma z)⁻¹ = 0 := by
  rw [hm, Complex.Gamma_neg_nat_eq_zero, inv_zero]

private lemma re_lt_half_of_mem_ball_neg_nat {m : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (-(m : ℂ)) (1 / 2)) : z.re < 1 / 2 := by
  have h1 : (z - -(m : ℂ)).re ≤ ‖z - -(m : ℂ)‖ := Complex.re_le_norm _
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h2 : (z - -(m : ℂ)).re = z.re + (m : ℝ) := by simp
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Euler reflection identity for `(Complex.Gamma z)⁻¹` off positive integers. -/
theorem inv_Gamma_eq_Gamma_one_sub_mul_sin {z : ℂ} (hz : ∀ k : ℕ, z ≠ (k + 1 : ℕ)) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
  by_cases hm : ∃ m : ℕ, z = -(m : ℂ)
  · rcases hm with ⟨m, rfl⟩
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_neg, Complex.sin_neg,
      show (Real.pi : ℂ) * (m : ℂ) = (m : ℂ) * Real.pi by ring, Complex.sin_nat_mul_pi,
      neg_zero, mul_zero, zero_div]
  · push Not at hm
    have hΓ : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hm
    have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
      intro h0
      rw [Complex.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hzk : z = k := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (by linear_combination hk)
      rcases le_or_gt 1 k with hk1 | hk0
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
        exact hz n (by rw [hzk]; exact_mod_cast show k = (n + 1 : ℕ) by omega)
      · obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
        exact hm m (by rw [hzk]; exact_mod_cast show k = -(m : ℤ) by omega)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi) =
        1 := by
      rw [mul_div_assoc', ← mul_assoc, Complex.Gamma_mul_Gamma_one_sub z, div_mul_cancel₀ _ hsin,
        div_self hpi]
    exact eq_comm.mp (eq_inv_of_mul_eq_one_right h1)

/-- Derivative of `z ↦ (Complex.Gamma z)⁻¹` at the pole `-(m : ℂ)`. -/
theorem hasDerivAt_inv_Gamma_neg_natCast (m : ℕ) :
    HasDerivAt (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) ((-1 : ℂ) ^ m * (m.factorial : ℂ))
      (-(m : ℂ)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf_eq : f =ᶠ[𝓝 (-(m : ℂ))] fun z ↦ (Complex.Gamma z)⁻¹ := by
    have hU : Metric.ball (-(m : ℂ)) (1 / 2) ∈ 𝓝 (-(m : ℂ)) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hU] with z hz
    refine (inv_Gamma_eq_Gamma_one_sub_mul_sin fun k hzk ↦ ?_).symm
    have hr := re_lt_half_of_mem_ball_neg_nat hz
    rw [hzk] at hr
    have hk : ((k + 1 : ℕ) : ℂ).re = (k : ℝ) + 1 := by simp
    rw [hk] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ_diff : HasDerivAt (fun z : ℂ ↦ Complex.Gamma (1 - z))
      (-deriv Complex.Gamma (1 - -(m : ℂ))) (-(m : ℂ)) := by
    have hd := Complex.differentiableAt_Gamma (1 - -(m : ℂ)) fun k hk ↦ by
      have hr : (1 - -(m : ℂ)).re = 1 + (m : ℝ) := by simp
      rw [hk] at hr
      simp only [Complex.neg_re, Complex.natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    exact (hd.hasDerivAt.comp (-(m : ℂ)) ((hasDerivAt_id _).const_sub 1)).congr_deriv (by ring)
  have hsin_diff : HasDerivAt (fun z : ℂ ↦ Complex.sin (Real.pi * z))
      (Complex.cos (Real.pi * -(m : ℂ)) * Real.pi) (-(m : ℂ)) :=
    (Complex.hasDerivAt_sin _).comp (-(m : ℂ))
      (by simpa using (hasDerivAt_id _).const_mul (Real.pi : ℂ))
  have hf_deriv : HasDerivAt f ((-1 : ℂ) ^ m * (m.factorial : ℂ)) (-(m : ℂ)) := by
    refine ((hΓ_diff.mul hsin_diff).div_const (Real.pi : ℂ)).congr_deriv ?_
    have hsin0 : Complex.sin (Real.pi * -(m : ℂ)) = 0 := by
      rw [mul_neg, Complex.sin_neg, show (Real.pi : ℂ) * m = m * Real.pi by ring,
        Complex.sin_nat_mul_pi, neg_zero]
    have hcos : Complex.cos (Real.pi * -(m : ℂ)) = (-1 : ℂ) ^ m := by
      have hre : Real.cos (m * Real.pi) = (-1 : ℝ) ^ m := Real.cos_nat_mul_pi m
      rw [mul_neg, Complex.cos_neg,
        show (Real.pi : ℂ) * m = ((m * Real.pi : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, hre]
      push_cast; rfl
    have hΓm : Complex.Gamma (1 - -(m : ℂ)) = (m.factorial : ℂ) := by
      rw [sub_neg_eq_add, add_comm, Complex.Gamma_nat_eq_factorial]
    rw [hsin0, mul_zero, zero_add, hΓm, hcos]
    field_simp [hpi]
  exact hf_deriv.congr_of_eventuallyEq hf_eq.symm

/-- Removable singularity of `Complex.digamma z / Complex.Gamma z` at `-(m : ℂ)`. -/
theorem tendsto_digamma_div_Gamma_neg_natCast (m : ℕ) :
    Tendsto (fun z : ℂ ↦ Complex.digamma z / Complex.Gamma z) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ))) := by
  let f : ℂ → ℂ := fun z ↦ Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi
  let U : Set ℂ := Metric.ball (-(m : ℂ)) (1 / 2)
  have hU_mem : U ∈ 𝓝 (-(m : ℂ)) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have hf_eq : ∀ z ∈ U, f z = (Complex.Gamma z)⁻¹ := fun z hz ↦ by
    refine (inv_Gamma_eq_Gamma_one_sub_mul_sin fun k hzk ↦ ?_).symm
    have hr := re_lt_half_of_mem_ball_neg_nat hz
    rw [hzk] at hr
    have hk : ((k + 1 : ℕ) : ℂ).re = (k : ℝ) + 1 := by simp
    rw [hk] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf_diff : DifferentiableOn ℂ f U := by
    intro z hz
    refine (DifferentiableAt.div_const ?_ _).differentiableWithinAt
    refine DifferentiableAt.mul ?_ ((Complex.differentiable_sin _).comp z (by fun_prop))
    refine (Complex.differentiableAt_Gamma (1 - z) fun k hk ↦ ?_).comp z (by fun_prop)
    have hr := re_lt_half_of_mem_ball_neg_nat hz
    have hk_re : (1 - z).re = (-(k : ℂ)).re := congrArg Complex.re hk
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hk_re
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hAn : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd Metric.isOpen_ball
  have hcont : ContinuousAt (deriv f) (-(m : ℂ)) :=
    (hAn.deriv _ (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))).continuousAt
  have hdf_m : deriv f (-(m : ℂ)) = (-1 : ℂ) ^ m * (m.factorial : ℂ) := by
    have hev : f =ᶠ[𝓝 (-(m : ℂ))] fun z ↦ (Complex.Gamma z)⁻¹ := by
      filter_upwards [hU_mem] with z hz using hf_eq z hz
    rw [hev.deriv_eq]
    exact (hasDerivAt_inv_Gamma_neg_natCast m).deriv
  have hev_punct : (fun z : ℂ ↦ Complex.digamma z / Complex.Gamma z) =ᶠ[𝓝[≠] (-(m : ℂ))]
      fun z ↦ -deriv f z := by
    filter_upwards [nhdsWithin_le_nhds hU_mem, self_mem_nhdsWithin] with z hzU hzm
    have hz_nonneg : ∀ k : ℕ, z ≠ -(k : ℂ) := fun k hzk ↦ by
      rw [Metric.mem_ball, dist_eq_norm, hzk] at hzU
      by_cases hkm : k = m
      · exact hzm (by simp [hzk, hkm])
      · have hnorm : ‖-(k : ℂ) - -(m : ℂ)‖ = |(m : ℝ) - k| := by
          rw [show -(k : ℂ) - -(m : ℂ) = (((m : ℝ) - k : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs]
        have hge : (1 : ℝ) ≤ |(m : ℝ) - k| := by
          have : (m : ℤ) ≠ k := by omega
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
        linarith
    have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz_nonneg
    have hinv_d := (Complex.differentiableAt_Gamma z hz_nonneg).hasDerivAt.inv hΓne
    have hev_z : f =ᶠ[𝓝 z] fun w ↦ (Complex.Gamma w)⁻¹ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hzU] with w hw using hf_eq w hw
    rw [hev_z.deriv_eq]
    change z.digamma / Complex.Gamma z = -deriv (Complex.Gamma⁻¹) z
    rw [hinv_d.deriv, Complex.digamma_def, logDeriv_apply]
    field_simp [hΓne]
  have ht : Tendsto (fun z : ℂ ↦ -deriv f z) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ))) := by
    have hc : Tendsto (deriv f) (𝓝[≠] (-(m : ℂ))) (𝓝 (deriv f (-(m : ℂ)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hdf_m, pow_succ, mul_comm, mul_assoc] using hc.neg
  exact ht.congr' hev_punct.symm

/-- Real counterpart of `tendsto_digamma_div_Gamma_neg_natCast`. -/
theorem real_tendsto_digamma_div_Gamma_neg_natCast (m : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.digamma x / Real.Gamma x) (𝓝[≠] (-(m : ℝ)))
      (𝓝 ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))) := by
  have hofReal : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] (-(m : ℝ))) (𝓝[≠] (-(m : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx h ↦ ?_⟩
    · have hc : ContinuousAt Complex.ofReal (-(m : ℝ)) := Complex.continuous_ofReal.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact hx (Complex.ofReal_injective (by simpa using h))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_digamma_div_Gamma_neg_natCast m).comp hofReal)
  have hlim : ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ)).re =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) := by
    rw [show (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) =
        (((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hlim] at hre
  exact hre.congr fun x ↦ by
    simp [Complex.digamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div]

/-- Double-well instanton fading: `(Complex.Gamma (1 + k - p))⁻¹ = 0` for `p : ℤ` and `k < p`. -/
theorem dw_inv_Gamma_eq_zero_of_lt {p : ℤ} {k : ℕ} (hk : (k : ℤ) < p) :
    (Complex.Gamma (1 + (k : ℂ) - p))⁻¹ = 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p - 1 - k)
  refine gamma_inv_eq_zero_of_neg_nat m ?_
  exact_mod_cast show 1 + (k : ℤ) - p = -(m : ℤ) by omega

/-- Nonvanishing of `(Complex.Gamma (1 + k - p))⁻¹` for `p : ℤ` and `p ≤ k`. -/
theorem dw_inv_Gamma_ne_zero_of_le {p : ℤ} {k : ℕ} (hk : p ≤ (k : ℤ)) :
    (Complex.Gamma (1 + (k : ℂ) - p))⁻¹ ≠ 0 := by
  refine inv_ne_zero (Complex.Gamma_ne_zero fun m hm ↦ ?_)
  have hre := congrArg Complex.re hm
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.natCast_re,
    Complex.intCast_re, Complex.neg_re] at hre
  have : (1 : ℝ) + (k : ℝ) - (p : ℝ) ≥ 1 := by exact_mod_cast show 1 ≤ 1 + (k : ℤ) - p by omega
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Triple-well inner-vacuum instanton fading: `(Complex.Gamma (1 / 2 + (k - q) / 2))⁻¹ = 0` when
`k + q` is odd and `k < q`. -/
theorem twInner_inv_Gamma_eq_zero_of_lt {q : ℤ} {k : ℕ} (hodd : Odd ((k : ℤ) + q))
    (hk : (k : ℤ) < q) : (Complex.Gamma (1 / 2 + ((k : ℂ) - q) / 2))⁻¹ = 0 := by
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q - k - 1)
  refine gamma_inv_eq_zero_of_neg_nat (m / 2) ?_
  have hz : (1 : ℂ) + ((k : ℂ) - q) = -2 * ((m / 2 : ℕ) : ℂ) := by
    have hzi : (1 : ℤ) + ((k : ℤ) - q) = -2 * ((m / 2 : ℕ) : ℤ) := by omega
    have hzc : ((1 + ((k : ℤ) - q) : ℤ) : ℂ) = ((-2 * ((m / 2 : ℕ) : ℤ) : ℤ) : ℂ) :=
      congrArg Int.cast hzi
    push_cast at hzc
    exact hzc
  linear_combination (1 / 2 : ℂ) * hz

/-- Triple-well outer-vacua instanton fading: `(Complex.Gamma (2 + 2 * k + q))⁻¹ = 0` when
`2 * k + q ≤ -2`. -/
theorem twOuter_inv_Gamma_eq_zero_of_le {q : ℤ} {k : ℕ} (hle : 2 * (k : ℤ) + q ≤ -2) :
    (Complex.Gamma (2 + 2 * (k : ℂ) + q))⁻¹ = 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(2 + 2 * (k : ℤ) + q))
  refine gamma_inv_eq_zero_of_neg_nat m ?_
  exact_mod_cast show 2 + 2 * (k : ℤ) + q = -(m : ℤ) by omega

/-- Double-well QES condition (Eq. (88) `\eqref{eq:cond_QES}`): `p ∈ ℤ` and `k < |p|`. -/
def dwQESCond (k : ℕ) (p : ℝ) : Prop :=
  (∃ n : ℤ, p = n) ∧ (k : ℝ) < |p|

/-- Definitional unfolding of `dwQESCond`. -/
theorem dwQESCond_def (k : ℕ) (p : ℝ) :
    dwQESCond k p = ((∃ n : ℤ, p = n) ∧ (k : ℝ) < |p|) := (rfl)

@[simp, grind =]
theorem dwQESCond_iff (k : ℕ) (p : ℝ) :
    dwQESCond k p ↔ (∃ n : ℤ, p = n) ∧ (k : ℝ) < |p| := Iff.rfl

/-- Triple-well inner-vacuum QES condition (Eq. (88)): `q > 0` and `k - q ∈ 2ℤ_{≤ 0} - 1`. -/
def twInnerQESCond (k : ℕ) (q : ℤ) : Prop :=
  0 < q ∧ ∃ m : ℤ, m ≤ 0 ∧ (k : ℤ) - q = 2 * m - 1

/-- Definitional unfolding of `twInnerQESCond`. -/
theorem twInnerQESCond_def (k : ℕ) (q : ℤ) :
    twInnerQESCond k q = (0 < q ∧ ∃ m : ℤ, m ≤ 0 ∧ (k : ℤ) - q = 2 * m - 1) := (rfl)

@[simp, grind =]
theorem twInnerQESCond_iff (k : ℕ) (q : ℤ) :
    twInnerQESCond k q ↔ 0 < q ∧ ∃ m : ℤ, m ≤ 0 ∧ (k : ℤ) - q = 2 * m - 1 := Iff.rfl

/-- Triple-well outer-vacua QES condition (Eq. (88)): `q ≤ -2` and `2k + q ∈ 2ℤ_{≤ 0} - 2`. -/
def twOuterQESCond (k : ℕ) (q : ℤ) : Prop :=
  q ≤ -2 ∧ 2 * (k : ℤ) + q ≤ -2 ∧ Even (2 * (k : ℤ) + q)

/-- Definitional unfolding of `twOuterQESCond`. -/
theorem twOuterQESCond_def (k : ℕ) (q : ℤ) :
    twOuterQESCond k q = (q ≤ -2 ∧ 2 * (k : ℤ) + q ≤ -2 ∧ Even (2 * (k : ℤ) + q)) := (rfl)

@[simp, grind =]
theorem twOuterQESCond_iff (k : ℕ) (q : ℤ) :
    twOuterQESCond k q ↔ q ≤ -2 ∧ 2 * (k : ℤ) + q ≤ -2 ∧ Even (2 * (k : ℤ) + q) := Iff.rfl

/-- Equivalence of `dwQESCond` at integer `n` with Gamma-pole fading `(Γ(1 + k - |n|))⁻¹ = 0`. -/
theorem dwQESCond_iff_inv_Gamma_eq_zero {k : ℕ} {n : ℤ} :
    dwQESCond k n ↔ (Complex.Gamma (1 + (k : ℂ) - ((|n| : ℤ) : ℂ)))⁻¹ = 0 := by
  constructor
  · rintro ⟨_, hlt⟩
    exact dw_inv_Gamma_eq_zero_of_lt (by exact_mod_cast hlt : (k : ℤ) < |n|)
  · intro h0
    refine ⟨⟨n, rfl⟩, ?_⟩
    by_contra! hle
    exact dw_inv_Gamma_ne_zero_of_le (by exact_mod_cast hle : |n| ≤ (k : ℤ)) h0

/-- Equivalence of `twInnerQESCond` (`q ≥ 0`) with odd `k + q` and inner Gamma-pole fading. -/
theorem twInnerQESCond_iff_inv_Gamma_eq_zero {k : ℕ} {q : ℤ} (hq : 0 ≤ q) :
    twInnerQESCond k q ↔
      Odd ((k : ℤ) + q) ∧ (Complex.Gamma (1 / 2 + ((k : ℂ) - q) / 2))⁻¹ = 0 := by
  constructor
  · rintro ⟨_, m, hm, heq⟩
    have hodd : Odd ((k : ℤ) + q) := ⟨m + q - 1, by omega⟩
    exact ⟨hodd, twInner_inv_Gamma_eq_zero_of_lt hodd (by omega)⟩
  · rintro ⟨hodd, h0⟩
    obtain ⟨t, ht⟩ := hodd
    have hk : (k : ℤ) < q := by
      by_contra! hle
      have hpos : (1 : ℝ) / 2 ≤ (1 / 2 + ((k : ℂ) - q) / 2).re := by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.sub_re,
          Complex.natCast_re, Complex.intCast_re]
        have : (q : ℝ) ≤ k := by exact_mod_cast hle
        linarith
      exact (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by linarith))) h0
    refine ⟨by omega, t - q + 1, by omega, by omega⟩

/-- Equivalence of `twOuterQESCond` (even `q ≤ -2`) with outer Gamma-pole fading. -/
theorem twOuterQESCond_iff_inv_Gamma_eq_zero {k : ℕ} {q : ℤ} (hq : q ≤ -2) (heven : Even q) :
    twOuterQESCond k q ↔ (Complex.Gamma (2 + 2 * (k : ℂ) + q))⁻¹ = 0 := by
  constructor
  · rintro ⟨_, hle, _⟩
    exact twOuter_inv_Gamma_eq_zero_of_le hle
  · intro h0
    refine ⟨hq, ?_, ?_⟩
    · by_contra! hgt
      have hpos : 0 < (2 + 2 * (k : ℂ) + q).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.intCast_re]
        exact_mod_cast show (0 : ℤ) < 2 + 2 * (k : ℤ) + q by omega
      exact (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hpos)) h0
    · obtain ⟨r, rfl⟩ := heven
      exact ⟨(k : ℤ) + r, by ring⟩

/-- SUSY specialization `q = 1`: `twInnerQESCond k 1 ↔ k = 0`. -/
theorem twInnerQESCond_susy_one (k : ℕ) : twInnerQESCond k 1 ↔ k = 0 := by
  rw [twInnerQESCond_iff]
  constructor
  · rintro ⟨_, m, hm, heq⟩; omega
  · rintro rfl; exact ⟨by omega, 0, by omega, by ring⟩

/-- SUSY specialization `q = -2`: `twOuterQESCond k (-2) ↔ k = 0`. -/
theorem twOuterQESCond_susy_neg_two (k : ℕ) : twOuterQESCond k (-2) ↔ k = 0 := by
  rw [twOuterQESCond_iff]
  constructor
  · rintro ⟨_, hle, _⟩; omega
  · rintro rfl; exact ⟨by omega, by omega, ⟨-1, by ring⟩⟩

/-- For negative even `q ≤ 0`, the outer QES levels in each outer vacuum are precisely
`Finset.range (q.natAbs / 2)` (giving `q.natAbs / 2` per outer vacuum, or `2 * (q.natAbs / 2)`
convergent outer levels across left and right outer vacua, matching Fig. 5 and Eq. (88)). -/
theorem twOuterQESCount_card {q : ℤ} (hq : q ≤ 0) (heven : Even q) :
    ∃ S : Finset ℕ, S.card = q.natAbs / 2 ∧ ∀ k : ℕ, k ∈ S ↔ twOuterQESCond k q := by
  obtain ⟨r, rfl⟩ := heven
  refine ⟨Finset.range ((r + r).natAbs / 2), Finset.card_range _, fun k ↦ ?_⟩
  simp only [Finset.mem_range, twOuterQESCond_iff]
  constructor
  · intro hk; exact ⟨by omega, by omega, ⟨(k : ℤ) + r, by ring⟩⟩
  · rintro ⟨_, hle, _⟩; omega

end GammaDigammaAndQES

end Papers.arxiv_2111_05922
