module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2107_03481.Defs
public import Papers.arxiv_2107_03481.PeriodicShift

import all Papers.arxiv_2107_03481.Defs
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Partial Fréchet Derivatives of the Transport Cost Functional

Partial Fréchet differentiability of the transport cost functional `J` with respect to
coefficients, paths, and modes, sufficiency of uniform operator-norm boundedness, verification for
the periodic shift operator, and chain-rule differentiation for parameterized and polynomial paths
from Section 3 of Black–Schulze–Unger (`arXiv:2107.03481v2`), proved under standard Lean axioms.

## Main declarations

- `frechetDerivCoeff`, `frechetDerivMode`, `frechetDerivPath`: continuous linear maps representing
  the partial Fréchet derivatives `∂_α J`, `∂_φ J`, and `∂_p J`.
- `hasFDerivAt_costFunctional_coeff`, `hasFDerivAt_costFunctional_mode`,
  `hasFDerivAt_costFunctional_path`, `hasFDerivAt_costFunctional_partials`: partial Fréchet
  differentiability of `J` with respect to coefficients, modes, and paths.
- `memLp_top_transformedMode`, `transformedModesInL2_of_uniformlyOpNormBounded`,
  `memLp_mul_opNorm_of_uniformlyOpNormBounded`: automatic satisfaction of the `L^∞` and `L^2`
  integrability hypotheses under uniform operator-norm boundedness and dense embedding.
- `norm_periodicShiftOp_eq_one`, `periodicShiftOp_satisfies_gradient_assumptions`: exact unit
  operator norm and verification of all gradient hypotheses for the periodic shift semigroup.
- `hasFDerivAt_costFunctional_pathParam`, `polyScalarPath`, `polyPathParamL`,
  `hasFDerivAt_costFunctional_polyPathParam`: chain-rule differentiation along parameterized paths
  and finite-degree polynomial path subspaces.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Section 3 (`sec:mainResults`, L456–576),
  `thm:gradient`, equations `eqn:transformation:L2Linfty`, `eqn:frechet:coeff`,
  `eqn:frechet:path`, `eqn:frechet:mode`, Remark on uniform operator-norm boundedness (L549–555),
  and Remark `rem:pathParameterization` (L573–576).

## Formalization notes

- `DenseRange ι`, already a standing assumption on `Y ⊆ X` at L183, ensures strong measurability
  of `q ↦ ‖T_i(q)‖` in Remark 1 (L549–555).
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

universe u v

section Helpers

private lemma lp_norm_le_of_ae_norm_le_mul {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure ℝ}
    {u : Lp E 2 μ} {v : Lp F 2 μ} {C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ t ∂μ, ‖u t‖ ≤ C * ‖v t‖) :
    ‖u‖ ≤ C * ‖v‖ := by
  have hu_sq : ‖u‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂μ := (Lp.integral_norm_sq_eq_norm_sq u).symm
  have hv_sq : ‖v‖ ^ 2 = ∫ t, ‖v t‖ ^ 2 ∂μ := (Lp.integral_norm_sq_eq_norm_sq v).symm
  have hint_u : Integrable (fun t ↦ ‖u t‖ ^ 2) μ := (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hint_v : Integrable (fun t ↦ ‖v t‖ ^ 2) μ := (Lp.memLp v).integrable_norm_pow (by norm_num)
  have hle_ae : (fun t ↦ ‖u t‖ ^ 2) ≤ᵐ[μ] fun t ↦ C ^ 2 * ‖v t‖ ^ 2 := by
    filter_upwards [hae] with t ht
    calc ‖u t‖ ^ 2 ≤ (C * ‖v t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
      _ = C ^ 2 * ‖v t‖ ^ 2 := mul_pow C ‖v t‖ 2
  have hsq : ‖u‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hu_sq, mul_pow, hv_sq, ← integral_const_mul]
    exact integral_mono_ae hint_u (hint_v.const_mul (C ^ 2)) hle_ae
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg v))

private lemma ae_norm_le_toReal_eLpNorm_top {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {f : ℝ → E} (hf : MemLp f ⊤ μ) :
    ∀ᵐ t ∂μ, ‖f t‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have htop : eLpNormEssSup f μ = eLpNorm f ⊤ μ :=
    (eLpNorm_exponent_top hf.aestronglyMeasurable).symm
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with t ht
  rw [htop] at ht
  have hof : ENNReal.ofReal ‖f t‖ ≤ eLpNorm f ⊤ μ := by simpa using ht
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_lt_top.ne).mp hof

private lemma betaTerm_add_coeff {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a₁ a₂ : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y) :
    betaTerm hT ι T_op hL2 i (a₁ + a₂) p φ =
      betaTerm hT ι T_op hL2 i a₁ p φ + betaTerm hT ι T_op hL2 i a₂ p φ := by
  apply Lp.ext
  filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i (a₁ + a₂) p φ,
    betaTerm_apply_ae hT ι T_op hL2 i a₁ p φ,
    betaTerm_apply_ae hT ι T_op hL2 i a₂ p φ,
    Lp.coeFn_add a₁ a₂,
    Lp.coeFn_add (betaTerm hT ι T_op hL2 i a₁ p φ) (betaTerm hT ι T_op hL2 i a₂ p φ)]
    with t h12 h1 h2 ha hadd
  rw [h12, ha, Pi.add_apply, add_smul, hadd, Pi.add_apply, h1, h2]

private lemma betaTerm_smul_coeff {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (c : ℝ) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y) :
    betaTerm hT ι T_op hL2 i (c • a) p φ = c • betaTerm hT ι T_op hL2 i a p φ := by
  apply Lp.ext
  filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i (c • a) p φ,
    betaTerm_apply_ae hT ι T_op hL2 i a p φ,
    Lp.coeFn_smul c a,
    Lp.coeFn_smul c (betaTerm hT ι T_op hL2 i a p φ)] with t hca ha hc1 hc2
  rw [hca, hc1, Pi.smul_apply, smul_eq_mul, mul_smul, hc2, Pi.smul_apply, ha]

private lemma betaTerm_add_mode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ₁ φ₂ : Y) :
    betaTerm hT ι T_op hL2 i a p (φ₁ + φ₂) =
      betaTerm hT ι T_op hL2 i a p φ₁ + betaTerm hT ι T_op hL2 i a p φ₂ := by
  apply Lp.ext
  filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i a p (φ₁ + φ₂),
    betaTerm_apply_ae hT ι T_op hL2 i a p φ₁,
    betaTerm_apply_ae hT ι T_op hL2 i a p φ₂,
    Lp.coeFn_add (betaTerm hT ι T_op hL2 i a p φ₁) (betaTerm hT ι T_op hL2 i a p φ₂)]
    with t h12 h1 h2 hadd
  rw [h12, map_add, map_add, smul_add, hadd, Pi.add_apply, h1, h2]

private lemma betaTerm_smul_mode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (c : ℝ) (φ : Y) :
    betaTerm hT ι T_op hL2 i a p (c • φ) = c • betaTerm hT ι T_op hL2 i a p φ := by
  apply Lp.ext
  filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i a p (c • φ),
    betaTerm_apply_ae hT ι T_op hL2 i a p φ,
    Lp.coeFn_smul c (betaTerm hT ι T_op hL2 i a p φ)] with t hcφ hφ hc
  rw [hcφ, map_smul, map_smul, smul_comm, hc, Pi.smul_apply, hφ]

private lemma pathDerivTerm_add_path {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hD : TransformationDerivAssumption hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y)
    (g₁ g₂ : PathScalarSpace T) :
    pathDerivTerm hT ι T_op hD i a p φ (g₁ + g₂) =
      pathDerivTerm hT ι T_op hD i a p φ g₁ + pathDerivTerm hT ι T_op hD i a p φ g₂ := by
  apply Lp.ext
  filter_upwards [pathDerivTerm_apply_ae hT ι T_op hD i a p φ (g₁ + g₂),
    pathDerivTerm_apply_ae hT ι T_op hD i a p φ g₁,
    pathDerivTerm_apply_ae hT ι T_op hD i a p φ g₂,
    Lp.coeFn_add (pathDerivTerm hT ι T_op hD i a p φ g₁)
      (pathDerivTerm hT ι T_op hD i a p φ g₂)] with t h12 h1 h2 hadd
  rw [h12, pathRep_add, mul_add, add_smul, hadd, Pi.add_apply, h1, h2]

private lemma pathDerivTerm_smul_path {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hD : TransformationDerivAssumption hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y)
    (c : ℝ) (g : PathScalarSpace T) :
    pathDerivTerm hT ι T_op hD i a p φ (c • g) =
      c • pathDerivTerm hT ι T_op hD i a p φ g := by
  apply Lp.ext
  filter_upwards [pathDerivTerm_apply_ae hT ι T_op hD i a p φ (c • g),
    pathDerivTerm_apply_ae hT ι T_op hD i a p φ g,
    Lp.coeFn_smul c (pathDerivTerm hT ι T_op hD i a p φ g)] with t hcg hg hc
  rw [hcg, pathRep_smul, hc, Pi.smul_apply, hg, smul_smul]
  congr 1
  ring

private lemma norm_betaTerm_coeff_le {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (w : CombinedSpace Y r T)
    (hLinf : ∀ i : Fin r, MemLp
      (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)))
      ⊤ (volume.restrict (Ioo 0 T)))
    (d : CoeffSpace r T) (i : Fin r) :
    ‖betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖ ≤
      (eLpNorm (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i))) ⊤
        (volume.restrict (Ioo 0 T))).toReal * ‖d‖ := by
  set M := (eLpNorm (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i))) ⊤
    (volume.restrict (Ioo 0 T))).toReal
  have hle : ‖betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖ ≤
      M * ‖coeffComp d i‖ := by
    refine lp_norm_le_of_ae_norm_le_mul ENNReal.toReal_nonneg ?_
    filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i),
      ae_norm_le_toReal_eLpNorm_top (hLinf i)] with t hbt hbd
    rw [hbt, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  exact hle.trans (mul_le_mul_of_nonneg_left (norm_coeffComp_le d i) ENNReal.toReal_nonneg)

private lemma norm_betaTerm_mode_le {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (w : CombinedSpace Y r T)
    (hOpL2 : ∀ i : Fin r, MemLp
      (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
      2 (volume.restrict (Ioo 0 T)))
    (h : ModeSpace Y r) (i : Fin r) :
    ‖betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖ ≤
      (‖(hOpL2 i).toLp (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)‖ *
        ‖ι‖) * ‖h‖ := by
  let b := (hOpL2 i).toLp (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
  have hle : ‖betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖ ≤
      (‖ι‖ * ‖h i‖) * ‖b‖ := by
    refine lp_norm_le_of_ae_norm_le_mul (by positivity) ?_
    filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i),
      (hOpL2 i).coeFn_toLp] with t hbt hb
    rw [hbt, norm_smul, Real.norm_eq_abs, hb, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (norm_nonneg _)]
    calc |coeffComp w.1 i t| * ‖T_op i (pathRep hT (w.2.1 i) t) (ι (h i))‖
        ≤ |coeffComp w.1 i t| * (‖T_op i (pathRep hT (w.2.1 i) t)‖ * ‖ι (h i)‖) :=
          mul_le_mul_of_nonneg_left ((T_op i (pathRep hT (w.2.1 i) t)).le_opNorm _)
            (abs_nonneg _)
      _ ≤ |coeffComp w.1 i t| * (‖T_op i (pathRep hT (w.2.1 i) t)‖ * (‖ι‖ * ‖h i‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _)) (abs_nonneg _)
      _ = (‖ι‖ * ‖h i‖) * (|coeffComp w.1 i t| * ‖T_op i (pathRep hT (w.2.1 i) t)‖) := by ring
  calc ‖betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖
      ≤ (‖b‖ * ‖ι‖) * ‖h i‖ := by linarith
    _ ≤ (‖b‖ * ‖ι‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_left (norm_mode_apply_le h i) (by positivity)

private lemma norm_pathDerivTerm_le {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hD : TransformationDerivAssumption hT ι T_op)
    (w : CombinedSpace Y r T) (g : PathSpace r T) (i : Fin r) :
    ‖pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)‖ ≤
      (TauCeti.sobolevIntervalConst T *
        ‖(hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).toLp
          (fun t ↦ coeffComp w.1 i t •
            pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t))‖) * ‖g‖ := by
  let v := (hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).toLp
    (fun t ↦ coeffComp w.1 i t • pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t))
  have hγ : 0 ≤ TauCeti.sobolevIntervalConst T := TauCeti.sobolevIntervalConst_nonneg T
  have hle : ‖pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)‖ ≤
      (TauCeti.sobolevIntervalConst T * ‖g i‖) * ‖v‖ := by
    refine lp_norm_le_of_ae_norm_le_mul (by positivity) ?_
    filter_upwards [pathDerivTerm_apply_ae hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)
        (g i),
      (hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).coeFn_toLp] with t hpt hv
    rw [hpt, hv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc (|coeffComp w.1 i t| * |pathRep hT (g i) t|) *
          ‖pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t)‖
        = |pathRep hT (g i) t| *
          (|coeffComp w.1 i t| *
            ‖pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t)‖) := by ring
      _ ≤ (TauCeti.sobolevIntervalConst T * ‖g i‖) *
          (|coeffComp w.1 i t| *
            ‖pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t)‖) :=
        mul_le_mul_of_nonneg_right (abs_pathRep_le hT (g i) t) (by positivity)
  calc ‖pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)‖
      ≤ (TauCeti.sobolevIntervalConst T * ‖v‖) * ‖g i‖ := by linarith
    _ ≤ (TauCeti.sobolevIntervalConst T * ‖v‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_left (norm_path_apply_le g i) (by positivity)

private lemma half_norm_sub_sq_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z b b' : H) :
    (1 / 2 : ℝ) * ‖z - b'‖ ^ 2 - (1 / 2 : ℝ) * ‖z - b‖ ^ 2 =
      ⟪b - z, b' - b⟫_ℝ + (1 / 2 : ℝ) * ‖b' - b‖ ^ 2 := by
  have hb : ‖z - b‖ = ‖b - z‖ := norm_sub_rev z b
  have hb' : ‖z - b'‖ = ‖(b - z) + (b' - b)‖ := by
    rw [norm_sub_rev]
    congr 1
    abel
  rw [hb, hb', norm_add_sq_real]
  ring

private lemma hasFDerivAt_of_norm_sub_le_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {L : E →L[ℝ] ℝ} {x₀ : E} {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ h : E, |F (x₀ + h) - F x₀ - L h| ≤ K * ‖h‖ ^ 2) :
    HasFDerivAt F L x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ : 0 < c / (K + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hh_lt : ‖h‖ < c / (K + 1) := by simpa using hh
  have hKh : K * ‖h‖ ≤ c := by
    have h1 : (K + 1) * ‖h‖ ≤ c :=
      ((lt_div_iff₀' (by positivity : 0 < K + 1)).mp hh_lt).le
    linarith [norm_nonneg h]
  rw [Real.norm_eq_abs]
  calc |F (x₀ + h) - F x₀ - L h| ≤ K * ‖h‖ ^ 2 := hbound h
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hKh (norm_nonneg h)

end Helpers

section PartialDerivativeOperators

/-- Continuous linear functional representing the partial Fréchet derivative `∂_α J(α, p, φ)`
with respect to the coefficient variable. -/
noncomputable def frechetDerivCoeff {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (hLinf : ∀ i : Fin r, MemLp
      (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)))
      ⊤ (volume.restrict (Ioo 0 T))) :
    CoeffSpace r T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := dirDerivCoeff hT ι T_op hL2 z w
      map_add' := fun d₁ d₂ ↦ by
        simp only [dirDerivCoeff_def, coeffComp_add, betaTerm_add_coeff, inner_add_right,
          Finset.sum_add_distrib]
      map_smul' := fun c d ↦ by
        simp only [dirDerivCoeff_def, coeffComp_smul, betaTerm_smul_coeff, real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
    (‖betaMap hT ι T_op hL2 w - z‖ *
      ∑ i : Fin r, (eLpNorm (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i))) ⊤
        (volume.restrict (Ioo 0 T))).toReal)
    fun d ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, dirDerivCoeff_def]
      calc |∑ i : Fin r, ⟪betaMap hT ι T_op hL2 w - z,
              betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)⟫_ℝ|
          ≤ ∑ i : Fin r, |⟪betaMap hT ι T_op hL2 w - z,
              betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin r, ‖betaMap hT ι T_op hL2 w - z‖ *
              ‖betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖ :=
            Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
        _ ≤ ∑ i : Fin r, ‖betaMap hT ι T_op hL2 w - z‖ *
              ((eLpNorm (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i))) ⊤
                (volume.restrict (Ioo 0 T))).toReal * ‖d‖) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (norm_betaTerm_coeff_le hT ι T_op hL2 w hLinf d i) (norm_nonneg _)
        _ = (‖betaMap hT ι T_op hL2 w - z‖ *
              ∑ i : Fin r, (eLpNorm (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i))) ⊤
                (volume.restrict (Ioo 0 T))).toReal) * ‖d‖ := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]

/-- Evaluation of `frechetDerivCoeff` agrees with `dirDerivCoeff`. -/
@[simp]
theorem frechetDerivCoeff_apply {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (hLinf : ∀ i : Fin r, MemLp
      (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)))
      ⊤ (volume.restrict (Ioo 0 T)))
    (d : CoeffSpace r T) :
    frechetDerivCoeff hT ι T_op hL2 z w hLinf d = dirDerivCoeff hT ι T_op hL2 z w d := by
  rfl

/-- Continuous linear functional representing the partial Fréchet derivative `∂_φ J(α, p, φ)`
with respect to the mode variable. -/
noncomputable def frechetDerivMode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (hOpL2 : ∀ i : Fin r, MemLp
      (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
      2 (volume.restrict (Ioo 0 T))) :
    ModeSpace Y r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := dirDerivMode hT ι T_op hL2 z w
      map_add' := fun h₁ h₂ ↦ by
        simp only [dirDerivMode_def, WithLp.ofLp_add, Pi.add_apply, betaTerm_add_mode,
          inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun c h ↦ by
        simp only [dirDerivMode_def, WithLp.ofLp_smul, Pi.smul_apply, betaTerm_smul_mode,
          real_inner_smul_right, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
    (‖betaMap hT ι T_op hL2 w - z‖ *
      ∑ i : Fin r,
        (‖(hOpL2 i).toLp (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)‖ *
          ‖ι‖))
    fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, dirDerivMode_def]
      calc |∑ i : Fin r, ⟪betaMap hT ι T_op hL2 w - z,
              betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)⟫_ℝ|
          ≤ ∑ i : Fin r, |⟪betaMap hT ι T_op hL2 w - z,
              betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin r, ‖betaMap hT ι T_op hL2 w - z‖ *
              ‖betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖ :=
            Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
        _ ≤ ∑ i : Fin r, ‖betaMap hT ι T_op hL2 w - z‖ *
              ((‖(hOpL2 i).toLp
                (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)‖ * ‖ι‖) * ‖h‖) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (norm_betaTerm_mode_le hT ι T_op hL2 w hOpL2 h i) (norm_nonneg _)
        _ = (‖betaMap hT ι T_op hL2 w - z‖ *
              ∑ i : Fin r,
                (‖(hOpL2 i).toLp
                  (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)‖ * ‖ι‖)) *
              ‖h‖ := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]

/-- Evaluation of `frechetDerivMode` agrees with `dirDerivMode`. -/
@[simp]
theorem frechetDerivMode_apply {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (hOpL2 : ∀ i : Fin r, MemLp
      (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
      2 (volume.restrict (Ioo 0 T)))
    (h : ModeSpace Y r) :
    frechetDerivMode hT ι T_op hL2 z w hOpL2 h = dirDerivMode hT ι T_op hL2 z w h := by
  rfl

/-- Continuous linear functional representing the partial Fréchet derivative `∂_p J(α, p, φ)`
with respect to the path variable. -/
noncomputable def frechetDerivPath {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) :
    PathSpace r T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := dirDerivPath hT ι T_op hL2 hD z w
      map_add' := fun g₁ g₂ ↦ by
        simp only [dirDerivPath_def, WithLp.ofLp_add, Pi.add_apply, pathDerivTerm_add_path,
          inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        simp only [dirDerivPath_def, WithLp.ofLp_smul, Pi.smul_apply, pathDerivTerm_smul_path,
          real_inner_smul_right, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
    (‖betaMap hT ι T_op hL2 w - z‖ *
      ∑ i : Fin r,
        (TauCeti.sobolevIntervalConst T *
          ‖(hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).toLp
            (fun t ↦ coeffComp w.1 i t •
              pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t))‖))
    fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, dirDerivPath_def]
      calc |∑ i : Fin r, ⟪betaMap hT ι T_op hL2 w - z,
              pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)⟫_ℝ|
          ≤ ∑ i : Fin r, |⟪betaMap hT ι T_op hL2 w - z,
              pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin r, ‖betaMap hT ι T_op hL2 w - z‖ *
              ‖pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)‖ :=
            Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
        _ ≤ ∑ i : Fin r, ‖betaMap hT ι T_op hL2 w - z‖ *
              ((TauCeti.sobolevIntervalConst T *
                ‖(hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).toLp
                  (fun t ↦ coeffComp w.1 i t •
                    pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t))‖) * ‖g‖) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (norm_pathDerivTerm_le hT ι T_op hD w g i) (norm_nonneg _)
        _ = (‖betaMap hT ι T_op hL2 w - z‖ *
              ∑ i : Fin r,
                (TauCeti.sobolevIntervalConst T *
                  ‖(hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).toLp
                    (fun t ↦ coeffComp w.1 i t •
                      pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t))‖)) * ‖g‖ := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]

/-- Evaluation of `frechetDerivPath` agrees with `dirDerivPath`. -/
@[simp]
theorem frechetDerivPath_apply {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) (g : PathSpace r T) :
    frechetDerivPath hT ι T_op hL2 hD z w g = dirDerivPath hT ι T_op hL2 hD z w g := by
  rfl

end PartialDerivativeOperators

section GradientTheorem

/-- Continuous differentiability in `TransformationDerivAssumption` implies strong continuity of
`q ↦ T_i(q)(ι φ)`. -/
theorem TransformationDerivAssumption.continuous_apply {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} {hT : 0 < T} {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hD : TransformationDerivAssumption hT ι T_op) (i : Fin r) (φ : Y) :
    Continuous (fun q ↦ T_op i q (ι φ)) :=
  (hD.contDiff i φ).continuous

/-- Partial Fréchet differentiability of `J` with respect to the coefficient variable `α`. -/
theorem hasFDerivAt_costFunctional_coeff {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (hLinf : ∀ i : Fin r, MemLp
      (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)))
      ⊤ (volume.restrict (Ioo 0 T))) :
    HasFDerivAt (fun α : CoeffSpace r T ↦ costFunctional hT ι T_op hL2 z (α, w.2.1, w.2.2))
      (frechetDerivCoeff hT ι T_op hL2 z w hLinf) w.1 := by
  set C := ∑ i : Fin r, (eLpNorm (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i))) ⊤
    (volume.restrict (Ioo 0 T))).toReal
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  refine hasFDerivAt_of_norm_sub_le_sq (K := (1 / 2 : ℝ) * C ^ 2) (by positivity) fun d ↦ ?_
  have hdiff_beta : betaMap hT ι T_op hL2 (w.1 + d, w.2.1, w.2.2) - betaMap hT ι T_op hL2 w =
      ∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i) := by
    rw [betaMap_def, betaMap_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [coeffComp_add, betaTerm_add_coeff, add_sub_cancel_left]
  have hid : costFunctional hT ι T_op hL2 z (w.1 + d, w.2.1, w.2.2) -
        costFunctional hT ι T_op hL2 z w - frechetDerivCoeff hT ι T_op hL2 z w hLinf d =
      (1 / 2 : ℝ) *
        ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖ ^ 2 := by
    have hquad := half_norm_sub_sq_diff z (betaMap hT ι T_op hL2 w)
      (betaMap hT ι T_op hL2 (w.1 + d, w.2.1, w.2.2))
    rw [costFunctional_def, costFunctional_def, hquad, hdiff_beta, frechetDerivCoeff_apply,
      dirDerivCoeff_def, inner_sum]
    ring
  have hsum_le : ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖ ≤
      C * ‖d‖ := by
    calc ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖
        ≤ ∑ i : Fin r, ‖betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin r, (eLpNorm (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i))) ⊤
            (volume.restrict (Ioo 0 T))).toReal * ‖d‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_betaTerm_coeff_le hT ι T_op hL2 w hLinf d i
      _ = C * ‖d‖ := (Finset.sum_mul _ _ _).symm
  rw [hid, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) *
        ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp d i) (w.2.1 i) (w.2.2 i)‖ ^ 2
      ≤ (1 / 2 : ℝ) * (C * ‖d‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2) (by positivity)
    _ = ((1 / 2 : ℝ) * C ^ 2) * ‖d‖ ^ 2 := by ring

/-- Partial Fréchet differentiability of `J` with respect to the mode variable `φ`. -/
theorem hasFDerivAt_costFunctional_mode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (hOpL2 : ∀ i : Fin r, MemLp
      (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
      2 (volume.restrict (Ioo 0 T))) :
    HasFDerivAt (fun φ : ModeSpace Y r ↦ costFunctional hT ι T_op hL2 z (w.1, w.2.1, φ))
      (frechetDerivMode hT ι T_op hL2 z w hOpL2) w.2.2 := by
  set C := ∑ i : Fin r,
    (‖(hOpL2 i).toLp (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)‖ * ‖ι‖)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine hasFDerivAt_of_norm_sub_le_sq (K := (1 / 2 : ℝ) * C ^ 2) (by positivity) fun h ↦ ?_
  have hdiff_beta : betaMap hT ι T_op hL2 (w.1, w.2.1, w.2.2 + h) - betaMap hT ι T_op hL2 w =
      ∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i) := by
    rw [betaMap_def, betaMap_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.add_apply, betaTerm_add_mode, add_sub_cancel_left]
  have hid : costFunctional hT ι T_op hL2 z (w.1, w.2.1, w.2.2 + h) -
        costFunctional hT ι T_op hL2 z w - frechetDerivMode hT ι T_op hL2 z w hOpL2 h =
      (1 / 2 : ℝ) *
        ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖ ^ 2 := by
    have hquad := half_norm_sub_sq_diff z (betaMap hT ι T_op hL2 w)
      (betaMap hT ι T_op hL2 (w.1, w.2.1, w.2.2 + h))
    rw [costFunctional_def, costFunctional_def, hquad, hdiff_beta, frechetDerivMode_apply,
      dirDerivMode_def, inner_sum]
    ring
  have hsum_le : ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖ ≤
      C * ‖h‖ := by
    calc ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖
        ≤ ∑ i : Fin r, ‖betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin r,
            (‖(hOpL2 i).toLp
              (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)‖ * ‖ι‖) * ‖h‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_betaTerm_mode_le hT ι T_op hL2 w hOpL2 h i
      _ = C * ‖h‖ := (Finset.sum_mul _ _ _).symm
  rw [hid, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) *
        ‖∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (h i)‖ ^ 2
      ≤ (1 / 2 : ℝ) * (C * ‖h‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2) (by positivity)
    _ = ((1 / 2 : ℝ) * C ^ 2) * ‖h‖ ^ 2 := by ring

private lemma exists_finset_pos_lower_bound {κ : Type*} (s : Finset κ) (η : κ → ℝ)
    (hη : ∀ k ∈ s, 0 < η k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ s, δ ≤ η k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ₀, hδ₀, hle⟩ := ih fun k hk ↦ hη k (Finset.mem_insert_of_mem hk)
    refine ⟨min (η a) δ₀, lt_min (hη a (Finset.mem_insert_self a s)) hδ₀, fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle k hks)

private lemma exists_pathRemainder_norm_le {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (w : CombinedSpace Y r T) (i : Fin r) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : PathSpace r T, ‖g‖ < η →
      ‖(betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i) -
          betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)) -
        pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)‖ ≤
        (ε * TauCeti.sobolevIntervalConst T * ‖coeffComp w.1 i‖) * ‖g‖ := by
  let γ := TauCeti.sobolevIntervalConst T
  have hγ : 0 ≤ γ := TauCeti.sobolevIntervalConst_nonneg T
  let R := γ * ‖w.2.1 i‖ + γ
  let K := Set.Icc (-R) R
  let Φ : ℝ → X := fun q ↦ T_op i q (ι (w.2.2 i))
  have hΦ_diff : Differentiable ℝ Φ := (hD.contDiff i (w.2.2 i)).differentiable one_ne_zero
  have hΦ'_cont : Continuous (deriv Φ) := (hD.contDiff i (w.2.2 i)).continuous_deriv le_rfl
  have hunif : UniformContinuousOn (deriv Φ) K :=
    isCompact_Icc.uniformContinuousOn_of_continuous hΦ'_cont.continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  refine ⟨min 1 (δ / (γ + 1)), lt_min one_pos (by positivity), fun g hg ↦ ?_⟩
  have hg1 : ‖g‖ < 1 := hg.trans_le (min_le_left _ _)
  have hgδ : ‖g‖ < δ / (γ + 1) := hg.trans_le (min_le_right _ _)
  have hγg_lt : γ * ‖g‖ < δ := by
    have h1 : (γ + 1) * ‖g‖ < δ := (lt_div_iff₀' (by positivity : 0 < γ + 1)).mp hgδ
    linarith [norm_nonneg g]
  have hpt : ∀ t : ℝ,
      ‖Φ (pathRep hT (w.2.1 i + g i) t) - Φ (pathRep hT (w.2.1 i) t) -
        pathRep hT (g i) t • pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t)‖ ≤
        ε * γ * ‖g‖ := by
    intro t
    set q₀ := pathRep hT (w.2.1 i) t
    set s := pathRep hT (g i) t
    have hq₀ : |q₀| ≤ γ * ‖w.2.1 i‖ := abs_pathRep_le hT (w.2.1 i) t
    have hs_le : |s| ≤ γ * ‖g‖ :=
      (abs_pathRep_le hT (g i) t).trans (mul_le_mul_of_nonneg_left (norm_path_apply_le g i) hγ)
    have hs_γ : |s| ≤ γ := by nlinarith [hγ, hs_le, hg1.le]
    have hs_δ : |s| < δ := hs_le.trans_lt hγg_lt
    let J := Set.Icc (min q₀ (q₀ + s)) (max q₀ (q₀ + s))
    have hq₀_J : q₀ ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
    have hq₁_J : q₀ + s ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
    have hJ_sub : J ⊆ K := by
      intro q hq
      have h1 : -(γ * ‖w.2.1 i‖ + γ) ≤ min q₀ (q₀ + s) := by
        rcases abs_le.mp hq₀ with ⟨hq₀_l, _⟩
        rcases abs_le.mp hs_γ with ⟨hs_l, _⟩
        exact le_min (by linarith) (by linarith)
      have h2 : max q₀ (q₀ + s) ≤ γ * ‖w.2.1 i‖ + γ := by
        rcases abs_le.mp hq₀ with ⟨_, hq₀_u⟩
        rcases abs_le.mp hs_γ with ⟨_, hs_u⟩
        exact max_le (by linarith) (by linarith)
      exact ⟨h1.trans hq.1, hq.2.trans h2⟩
    have hderiv_J : ∀ q ∈ J, HasDerivWithinAt Φ (deriv Φ q) J q :=
      fun q _ ↦ (hΦ_diff q).hasDerivAt.hasDerivWithinAt
    have hbound_J : ∀ q ∈ J, ‖deriv Φ q - deriv Φ q₀‖ ≤ ε := by
      intro q hq
      have hdist : dist q q₀ < δ := by
        rw [Real.dist_eq]
        have hq_abs : |q - q₀| ≤ |s| := by
          rcases le_total 0 s with hs0 | hs0
          · have hmin : min q₀ (q₀ + s) = q₀ := min_eq_left (by linarith)
            have hmax : max q₀ (q₀ + s) = q₀ + s := max_eq_right (by linarith)
            rw [abs_of_nonneg hs0]
            exact abs_le.mpr ⟨by linarith [hq.1, hmin], by linarith [hq.2, hmax]⟩
          · have hmin : min q₀ (q₀ + s) = q₀ + s := min_eq_right (by linarith)
            have hmax : max q₀ (q₀ + s) = q₀ := max_eq_left (by linarith)
            rw [abs_of_nonpos hs0]
            exact abs_le.mpr ⟨by linarith [hq.1, hmin], by linarith [hq.2, hmax]⟩
        exact hq_abs.trans_lt hs_δ
      simpa [dist_eq_norm] using (hδ_uc q (hJ_sub hq) q₀ (hJ_sub hq₀_J) hdist).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le' hderiv_J hbound_J
      (convex_Icc _ _) hq₀_J hq₁_J
    have hrew : Φ (pathRep hT (w.2.1 i + g i) t) - Φ q₀ -
          s • pathDerivOp T_op ι i (w.2.2 i) q₀ =
        Φ (q₀ + s) - Φ q₀ - ((q₀ + s) - q₀) • deriv Φ q₀ := by
      rw [pathRep_add, add_sub_cancel_left, pathDerivOp_def]
    rw [hrew]
    calc ‖Φ (q₀ + s) - Φ q₀ - (q₀ + s - q₀) • deriv Φ q₀‖
        ≤ ε * ‖q₀ + s - q₀‖ := hmvt
      _ = ε * |s| := by rw [add_sub_cancel_left, Real.norm_eq_abs]
      _ ≤ ε * (γ * ‖g‖) := mul_le_mul_of_nonneg_left hs_le hε.le
      _ = ε * γ * ‖g‖ := by ring
  let rem := (betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i) -
      betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)) -
    pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)
  have hle : ‖rem‖ ≤ (ε * γ * ‖g‖) * ‖coeffComp w.1 i‖ := by
    refine lp_norm_le_of_ae_norm_le_mul (by positivity) ?_
    filter_upwards [Lp.coeFn_sub
        (betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i) -
          betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i))
        (pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)),
      Lp.coeFn_sub
        (betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i))
        (betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)),
      betaTerm_apply_ae hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i),
      betaTerm_apply_ae hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i),
      pathDerivTerm_apply_ae hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)]
      with t hsub1 hsub2 hb1 hb0 hpd
    have heq : rem t = coeffComp w.1 i t •
        (Φ (pathRep hT (w.2.1 i + g i) t) - Φ (pathRep hT (w.2.1 i) t) -
          pathRep hT (g i) t • pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t)) := by
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hb1, hb0, hpd, smul_sub, smul_sub, smul_smul]
    rw [heq, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpt t) (norm_nonneg _)
  calc ‖rem‖ ≤ (ε * γ * ‖g‖) * ‖coeffComp w.1 i‖ := hle
    _ = (ε * γ * ‖coeffComp w.1 i‖) * ‖g‖ := by ring

/-- Partial Fréchet differentiability of `J` with respect to the path variable `p`. -/
theorem hasFDerivAt_costFunctional_path {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T) :
    HasFDerivAt (fun p : PathSpace r T ↦ costFunctional hT ι T_op hL2 z (w.1, p, w.2.2))
      (frechetDerivPath hT ι T_op hL2 hD z w) w.2.1 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let u := betaMap hT ι T_op hL2 w - z
  let γ := TauCeti.sobolevIntervalConst T
  have hγ : 0 ≤ γ := TauCeti.sobolevIntervalConst_nonneg T
  let Sα := ∑ i : Fin r, γ * ‖coeffComp w.1 i‖
  have hSα : 0 ≤ Sα := Finset.sum_nonneg fun _ _ ↦ by positivity
  let CD := ∑ i : Fin r,
    (γ * ‖(hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).toLp
      (fun t ↦ coeffComp w.1 i t • pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t))‖)
  have hCD : 0 ≤ CD := Finset.sum_nonneg fun _ _ ↦ by positivity
  let ε := (c / 2) / ((‖u‖ + 1) * (Sα + 1))
  have hε : 0 < ε := by positivity
  have hex_ε : ∀ i : Fin r, ∃ η : ℝ, 0 < η ∧ ∀ g : PathSpace r T, ‖g‖ < η →
      ‖(betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i) -
          betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)) -
        pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)‖ ≤
        (ε * γ * ‖coeffComp w.1 i‖) * ‖g‖ :=
    fun i ↦ exists_pathRemainder_norm_le hT ι T_op hL2 hD w i hε
  have hex_1 : ∀ i : Fin r, ∃ η : ℝ, 0 < η ∧ ∀ g : PathSpace r T, ‖g‖ < η →
      ‖(betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i) -
          betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)) -
        pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)‖ ≤
        (1 * γ * ‖coeffComp w.1 i‖) * ‖g‖ :=
    fun i ↦ exists_pathRemainder_norm_le hT ι T_op hL2 hD w i one_pos
  obtain ⟨ηε, hηε, hηε_le⟩ :=
    exists_finset_pos_lower_bound Finset.univ (fun i ↦ (hex_ε i).choose)
      fun i _ ↦ (hex_ε i).choose_spec.1
  obtain ⟨η1, hη1, hη1_le⟩ :=
    exists_finset_pos_lower_bound Finset.univ (fun i ↦ (hex_1 i).choose)
      fun i _ ↦ (hex_1 i).choose_spec.1
  let ηq := (c / 2) / ((CD + Sα) ^ 2 + 1)
  have hηq : 0 < ηq := by positivity
  let η := min ηε (min η1 ηq)
  have hη : 0 < η := lt_min hηε (lt_min hη1 hηq)
  filter_upwards [Metric.ball_mem_nhds (0 : PathSpace r T) hη] with g hg
  have hg_norm : ‖g‖ < η := by simpa using hg
  have hg_ε : ‖g‖ < ηε := hg_norm.trans_le (min_le_left _ _)
  have hg_1 : ‖g‖ < η1 := hg_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hg_q : ‖g‖ < ηq := hg_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let δTerm : Fin r → DataSpace X T := fun i ↦
    betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i + g i) (w.2.2 i) -
      betaTerm hT ι T_op hL2 i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)
  let DTerm : Fin r → DataSpace X T := fun i ↦
    pathDerivTerm hT ι T_op hD i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i) (g i)
  let RTerm : Fin r → DataSpace X T := fun i ↦ δTerm i - DTerm i
  have hdiff_beta : betaMap hT ι T_op hL2 (w.1, w.2.1 + g, w.2.2) - betaMap hT ι T_op hL2 w =
      ∑ i : Fin r, δTerm i := by
    rw [betaMap_def, betaMap_def, ← Finset.sum_sub_distrib]
    rfl
  have hsplit : ∑ i : Fin r, δTerm i = (∑ i : Fin r, DTerm i) + ∑ i : Fin r, RTerm i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (add_sub_cancel _ _).symm
  have hid : costFunctional hT ι T_op hL2 z (w.1, w.2.1 + g, w.2.2) -
        costFunctional hT ι T_op hL2 z w - frechetDerivPath hT ι T_op hL2 hD z w g =
      ⟪u, ∑ i : Fin r, RTerm i⟫_ℝ + (1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2 := by
    have hquad := half_norm_sub_sq_diff z (betaMap hT ι T_op hL2 w)
      (betaMap hT ι T_op hL2 (w.1, w.2.1 + g, w.2.2))
    rw [costFunctional_def, costFunctional_def, hquad, hdiff_beta, frechetDerivPath_apply,
      dirDerivPath_def]
    have hinner : ⟪u, ∑ i : Fin r, δTerm i⟫_ℝ =
        (∑ i : Fin r, ⟪u, DTerm i⟫_ℝ) + ⟪u, ∑ i : Fin r, RTerm i⟫_ℝ := by
      rw [hsplit, inner_add_right, inner_sum]
    change ⟪u, ∑ i : Fin r, δTerm i⟫_ℝ + (1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2 -
        ∑ i : Fin r, ⟪u, DTerm i⟫_ℝ = _
    linarith
  have hR_ε : ‖∑ i : Fin r, RTerm i‖ ≤ (ε * Sα) * ‖g‖ := by
    calc ‖∑ i : Fin r, RTerm i‖ ≤ ∑ i : Fin r, ‖RTerm i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin r, (ε * γ * ‖coeffComp w.1 i‖) * ‖g‖ :=
          Finset.sum_le_sum fun i _ ↦
            (hex_ε i).choose_spec.2 g (hg_ε.trans_le (hηε_le i (Finset.mem_univ i)))
      _ = (∑ i : Fin r, ε * (γ * ‖coeffComp w.1 i‖)) * ‖g‖ := by
          simp_rw [mul_assoc (ε : ℝ) γ, ← Finset.sum_mul]
      _ = (ε * Sα) * ‖g‖ := by rw [← Finset.mul_sum]
  have hR_1 : ‖∑ i : Fin r, RTerm i‖ ≤ Sα * ‖g‖ := by
    calc ‖∑ i : Fin r, RTerm i‖ ≤ ∑ i : Fin r, ‖RTerm i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin r, (1 * γ * ‖coeffComp w.1 i‖) * ‖g‖ :=
          Finset.sum_le_sum fun i _ ↦
            (hex_1 i).choose_spec.2 g (hg_1.trans_le (hη1_le i (Finset.mem_univ i)))
      _ = Sα * ‖g‖ := by
          simp_rw [one_mul]
          exact (Finset.sum_mul _ _ _).symm
  have hD_le : ‖∑ i : Fin r, DTerm i‖ ≤ CD * ‖g‖ := by
    calc ‖∑ i : Fin r, DTerm i‖ ≤ ∑ i : Fin r, ‖DTerm i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin r,
            (γ * ‖(hD.deriv_memLp i (coeffComp w.1 i) (w.2.1 i) (w.2.2 i)).toLp
              (fun t ↦ coeffComp w.1 i t •
                pathDerivOp T_op ι i (w.2.2 i) (pathRep hT (w.2.1 i) t))‖) * ‖g‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_pathDerivTerm_le hT ι T_op hD w g i
      _ = CD * ‖g‖ := (Finset.sum_mul _ _ _).symm
  have hδ_le : ‖∑ i : Fin r, δTerm i‖ ≤ (CD + Sα) * ‖g‖ := by
    rw [hsplit]
    calc ‖(∑ i : Fin r, DTerm i) + ∑ i : Fin r, RTerm i‖
        ≤ ‖∑ i : Fin r, DTerm i‖ + ‖∑ i : Fin r, RTerm i‖ := norm_add_le _ _
      _ ≤ CD * ‖g‖ + Sα * ‖g‖ := add_le_add hD_le hR_1
      _ = (CD + Sα) * ‖g‖ := (add_mul _ _ _).symm
  have hterm1 : |⟪u, ∑ i : Fin r, RTerm i⟫_ℝ| ≤ (c / 2) * ‖g‖ := by
    have hcoeff : ‖u‖ * (ε * Sα) ≤ c / 2 := by
      have hnum : ‖u‖ * Sα ≤ (‖u‖ + 1) * (Sα + 1) :=
        mul_le_mul (by linarith) (by linarith) hSα (by positivity)
      calc ‖u‖ * (ε * Sα) = ε * (‖u‖ * Sα) := by ring
        _ ≤ ε * ((‖u‖ + 1) * (Sα + 1)) := mul_le_mul_of_nonneg_left hnum hε.le
        _ = c / 2 := div_mul_cancel₀ (c / 2) (by positivity)
    calc |⟪u, ∑ i : Fin r, RTerm i⟫_ℝ| ≤ ‖u‖ * ‖∑ i : Fin r, RTerm i‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * ((ε * Sα) * ‖g‖) := mul_le_mul_of_nonneg_left hR_ε (norm_nonneg u)
      _ = (‖u‖ * (ε * Sα)) * ‖g‖ := by ring
      _ ≤ (c / 2) * ‖g‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg g)
  have hterm2 : (1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2 ≤ (c / 2) * ‖g‖ := by
    have hq_le : (CD + Sα) ^ 2 * ‖g‖ ≤ c / 2 := by
      have h1 : ((CD + Sα) ^ 2 + 1) * ‖g‖ ≤ c / 2 :=
        ((lt_div_iff₀' (by positivity : 0 < (CD + Sα) ^ 2 + 1)).mp hg_q).le
      linarith [norm_nonneg g]
    calc (1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2
        ≤ ‖∑ i : Fin r, δTerm i‖ ^ 2 := by nlinarith [sq_nonneg ‖∑ i : Fin r, δTerm i‖]
      _ ≤ ((CD + Sα) * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ_le 2
      _ = ((CD + Sα) ^ 2 * ‖g‖) * ‖g‖ := by ring
      _ ≤ (c / 2) * ‖g‖ := mul_le_mul_of_nonneg_right hq_le (norm_nonneg g)
  rw [Real.norm_eq_abs, hid]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  calc |⟪u, ∑ i : Fin r, RTerm i⟫_ℝ + (1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2|
      ≤ |⟪u, ∑ i : Fin r, RTerm i⟫_ℝ| + |(1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2| :=
        abs_add_le _ _
    _ = |⟪u, ∑ i : Fin r, RTerm i⟫_ℝ| + (1 / 2 : ℝ) * ‖∑ i : Fin r, δTerm i‖ ^ 2 := by
        rw [abs_of_nonneg hnn]
    _ ≤ (c / 2) * ‖g‖ + (c / 2) * ‖g‖ := add_le_add hterm1 hterm2
    _ = c * ‖g‖ := by ring

/-- Combined partial Fréchet differentiability of `J` with respect to coefficients, paths, and
modes. -/
theorem hasFDerivAt_costFunctional_partials {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (hLinf : ∀ i : Fin r, MemLp
      (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)))
      ⊤ (volume.restrict (Ioo 0 T)))
    (hOpL2 : ∀ i : Fin r, MemLp
      (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
      2 (volume.restrict (Ioo 0 T))) :
    HasFDerivAt (fun α : CoeffSpace r T ↦ costFunctional hT ι T_op hL2 z (α, w.2.1, w.2.2))
        (frechetDerivCoeff hT ι T_op hL2 z w hLinf) w.1 ∧
      HasFDerivAt (fun p : PathSpace r T ↦ costFunctional hT ι T_op hL2 z (w.1, p, w.2.2))
        (frechetDerivPath hT ι T_op hL2 hD z w) w.2.1 ∧
      HasFDerivAt (fun φ : ModeSpace Y r ↦ costFunctional hT ι T_op hL2 z (w.1, w.2.1, φ))
        (frechetDerivMode hT ι T_op hL2 z w hOpL2) w.2.2 :=
  ⟨hasFDerivAt_costFunctional_coeff hT ι T_op hL2 z w hLinf,
    hasFDerivAt_costFunctional_path hT ι T_op hL2 hD z w,
    hasFDerivAt_costFunctional_mode hT ι T_op hL2 z w hOpL2⟩

end GradientTheorem

section UniformBoundedness

private lemma memLp_top_of_continuous_apply {X : Type u} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) {F : ℝ → X} (hF : Continuous F) (p : PathScalarSpace T) :
    MemLp (fun t ↦ F (pathRep hT p t)) ⊤ (volume.restrict (Ioo 0 T)) := by
  let g : Set.Icc 0 T → X := fun s ↦ F (TauCeti.W1p.intervalRepresentativeL hT p s)
  have hg_cont : Continuous g :=
    hF.comp (TauCeti.W1p.intervalRepresentativeL hT p).continuous
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  have hcont : Continuous (fun t ↦ F (pathRep hT p t)) := hF.comp (continuous_pathRep hT p)
  refine memLp_top_of_bound hcont.aestronglyMeasurable M (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [pathRep_def]
  exact hM (Set.projIcc 0 T hT.le t) (Set.mem_univ _)

/-- Under `TransformationAssumption`, every transformed mode `t ↦ T_i(p_i(t))(ι φ_i)` belongs
automatically to `L^∞(0, T; X)` by continuity along the compactly-valued `H^1` representative. -/
theorem memLp_top_transformedMode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hA : TransformationAssumption ι T_op)
    (w : CombinedSpace Y r T) (i : Fin r) :
    MemLp (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)))
      ⊤ (volume.restrict (Ioo 0 T)) :=
  memLp_top_of_continuous_apply hT (hA.continuous_apply i (w.2.2 i)) (w.2.1 i)

/-- Under `TransformationDerivAssumption`, every transformed mode `t ↦ T_i(p_i(t))(ι φ_i)`
belongs automatically to `L^∞(0, T; X)`. -/
theorem TransformationDerivAssumption.memLp_top_transformedMode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} {hT : 0 < T} {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hD : TransformationDerivAssumption hT ι T_op)
    (w : CombinedSpace Y r T) (i : Fin r) :
    MemLp (fun t ↦ T_op i (pathRep hT (w.2.1 i) t) (ι (w.2.2 i)))
      ⊤ (volume.restrict (Ioo 0 T)) :=
  memLp_top_of_continuous_apply hT (hD.continuous_apply i (w.2.2 i)) (w.2.1 i)

/-- Uniform operator-norm boundedness together with `TransformationAssumption` implies
`TransformedModesInL2`. -/
theorem transformedModesInL2_of_uniformlyOpNormBounded {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hA : TransformationAssumption ι T_op)
    (hU : UniformlyOpNormBounded T_op) :
    TransformedModesInL2 hT ι T_op := by
  refine ⟨fun i a p φ ↦ ?_⟩
  obtain ⟨M, hM⟩ := hU i
  have hcont : Continuous (fun t ↦ T_op i (pathRep hT p t) (ι φ)) :=
    (hA.continuous_apply i φ).comp (continuous_pathRep hT p)
  have hm : AEStronglyMeasurable (fun t ↦ a t • T_op i (pathRep hT p t) (ι φ))
      (volume.restrict (Ioo 0 T)) :=
    (Lp.aestronglyMeasurable a).smul hcont.aestronglyMeasurable
  refine (Lp.memLp a).of_le_mul (c := max M 0 * ‖ι φ‖) hm
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖T_op i (pathRep hT p t) (ι φ)‖
      ≤ ‖T_op i (pathRep hT p t)‖ * ‖ι φ‖ := (T_op i (pathRep hT p t)).le_opNorm _
    _ ≤ max M 0 * ‖ι φ‖ :=
        mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (norm_nonneg _)

private lemma continuous_apply_of_denseRange {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {ι : Y →L[ℝ] X} {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hA : TransformationAssumption ι T_op)
    (hdense : DenseRange ι)
    (hU : UniformlyOpNormBounded T_op)
    (i : Fin r) (x : X) :
    Continuous (fun q : ℝ ↦ T_op i q x) := by
  obtain ⟨M, hM⟩ := hU i
  let B := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hB_le : ∀ q : ℝ, ‖T_op i q‖ ≤ B := fun q ↦ (hM q).trans (le_max_left M 1)
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hφ_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense x) (ε / (3 * B)) (by positivity)
  have hφ_norm : ‖x - ι φ‖ < ε / (3 * B) := by simpa [dist_eq_norm] using hφ_dist
  obtain ⟨δ, hδ, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp (hA.continuous_apply i φ).continuousAt (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  have hmid : ‖T_op i q (ι φ) - T_op i q₀ (ι φ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδ_cont hq
  have hsplit : T_op i q x - T_op i q₀ x =
      T_op i q (x - ι φ) + (T_op i q (ι φ) - T_op i q₀ (ι φ)) - T_op i q₀ (x - ι φ) := by
    simp only [map_sub]
    abel
  have h1 : ‖T_op i q (x - ι φ)‖ < ε / 3 := by
    calc ‖T_op i q (x - ι φ)‖ ≤ ‖T_op i q‖ * ‖x - ι φ‖ := (T_op i q).le_opNorm _
      _ ≤ B * ‖x - ι φ‖ := mul_le_mul_of_nonneg_right (hB_le q) (norm_nonneg _)
      _ < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left hφ_norm hB_pos
      _ = ε / 3 := by field_simp [hB_pos.ne']
  have h2 : ‖T_op i q₀ (x - ι φ)‖ < ε / 3 := by
    calc ‖T_op i q₀ (x - ι φ)‖ ≤ ‖T_op i q₀‖ * ‖x - ι φ‖ := (T_op i q₀).le_opNorm _
      _ ≤ B * ‖x - ι φ‖ := mul_le_mul_of_nonneg_right (hB_le q₀) (norm_nonneg _)
      _ < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left hφ_norm hB_pos
      _ = ε / 3 := by field_simp [hB_pos.ne']
  rw [dist_eq_norm, hsplit]
  calc ‖T_op i q (x - ι φ) + (T_op i q (ι φ) - T_op i q₀ (ι φ)) - T_op i q₀ (x - ι φ)‖
      ≤ ‖T_op i q (x - ι φ) + (T_op i q (ι φ) - T_op i q₀ (ι φ))‖ +
          ‖T_op i q₀ (x - ι φ)‖ := norm_sub_le _ _
    _ ≤ ‖T_op i q (x - ι φ)‖ + ‖T_op i q (ι φ) - T_op i q₀ (ι φ)‖ +
          ‖T_op i q₀ (x - ι φ)‖ := add_le_add_left (norm_add_le _ _) _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma measurable_opNorm_of_continuous_apply {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : ℝ → (X →L[ℝ] X)} (hcont : ∀ x : X, Continuous (fun q : ℝ ↦ A q x)) :
    Measurable (fun q : ℝ ↦ ‖A q‖) := by
  refine LowerSemicontinuous.measurable ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq : (fun q : ℝ ↦ ‖A q‖) ⁻¹' Set.Ioi c =
      ⋃ v : {x : X // ‖x‖ ≤ 1}, {q : ℝ | c < ‖A q v.1‖} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hcq
      rcases lt_or_ge c 0 with hc | hc
      · exact ⟨⟨0, by simp⟩, by simpa using hc⟩
      · by_contra! hle
        have hop : ‖A q‖ ≤ c := (A q).opNorm_le_bound hc fun x ↦ by
          rcases eq_or_ne x 0 with rfl | hx
          · simp
          · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
            let y : X := ‖x‖⁻¹ • x
            have hy : ‖y‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnx]
            have hAy : ‖A q y‖ ≤ c := hle ⟨y, hy⟩
            have hx_eq : x = ‖x‖ • y := by
              simp [y, smul_smul, mul_inv_cancel₀ hnx]
            calc ‖A q x‖ = ‖A q (‖x‖ • y)‖ := by rw [← hx_eq]
              _ = ‖x‖ * ‖A q y‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_norm]
              _ ≤ c * ‖x‖ := by linarith [mul_le_mul_of_nonneg_left hAy (norm_nonneg x)]
        exact (not_le_of_gt hcq) hop
    · rintro ⟨v, hv⟩
      calc c < ‖A q v.1‖ := hv
        _ ≤ ‖A q‖ * ‖v.1‖ := (A q).le_opNorm v.1
        _ ≤ ‖A q‖ * 1 := mul_le_mul_of_nonneg_left v.2 (norm_nonneg _)
        _ = ‖A q‖ := mul_one _
  rw [heq]
  exact isOpen_iUnion fun v ↦ isOpen_lt continuous_const (hcont v.1).norm

/-- Under `TransformationAssumption`, dense embedding `DenseRange ι`, and
`UniformlyOpNormBounded`, `t ↦ α_i(t) ‖T_i(p_i(t))‖` belongs to `L^2(0, T)` for each `i`. -/
theorem memLp_mul_opNorm_of_uniformlyOpNormBounded {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) {ι : Y →L[ℝ] X}
    {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hA : TransformationAssumption ι T_op)
    (hdense : DenseRange ι)
    (hU : UniformlyOpNormBounded T_op)
    (w : CombinedSpace Y r T) (i : Fin r) :
    MemLp (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
      2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨M, hM⟩ := hU i
  have hmeas_op : Measurable (fun q : ℝ ↦ ‖T_op i q‖) :=
    measurable_opNorm_of_continuous_apply (continuous_apply_of_denseRange hA hdense hU i)
  have hmeas : Measurable (fun t : ℝ ↦ ‖T_op i (pathRep hT (w.2.1 i) t)‖) :=
    hmeas_op.comp (continuous_pathRep hT (w.2.1 i)).measurable
  have hm : AEStronglyMeasurable
      (fun t ↦ coeffComp w.1 i t * ‖T_op i (pathRep hT (w.2.1 i) t)‖)
      (volume.restrict (Ioo 0 T)) :=
    (Lp.aestronglyMeasurable (coeffComp w.1 i)).mul hmeas.aestronglyMeasurable
  refine (Lp.memLp (coeffComp w.1 i)).of_le_mul (c := max M 0) hm
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (abs_nonneg _)

/-- Exact operator norm `‖periodicShiftOp L hL r i q‖ = 1` on `L^2(0, L)` when `0 < L`. -/
theorem norm_periodicShiftOp_eq_one (L : ℝ) (hL : 0 < L) (r : ℕ) (i : Fin r) (q : ℝ) :
    ‖periodicShiftOp L hL r i q‖ = 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  let f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L)) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hf_sq : ‖f‖ ^ 2 = L := by
    rw [← Lp.integral_norm_sq_eq_norm_sq f]
    have hae : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 L)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx
      have hx' : f x = 1 := hx
      simp [hx']
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le]
  have hf_pos : 0 < ‖f‖ := by
    rcases eq_or_lt_of_le (norm_nonneg f) with h0 | hpos
    · exfalso
      rw [← h0, zero_pow two_ne_zero] at hf_sq
      linarith
    · exact hpos
  have hge : 1 ≤ ‖periodicShiftOp L hL r i q‖ := by
    have h1 : ‖f‖ ≤ ‖periodicShiftOp L hL r i q‖ * ‖f‖ := by
      calc ‖f‖ = ‖periodicShiftL L hL q f‖ := (norm_periodicShiftL L hL q f).symm
        _ = ‖periodicShiftOp L hL r i q f‖ := by rw [periodicShiftOp_apply]
        _ ≤ ‖periodicShiftOp L hL r i q‖ * ‖f‖ := (periodicShiftOp L hL r i q).le_opNorm f
    exact (le_mul_iff_one_le_left hf_pos).mp h1
  exact le_antisymm (norm_periodicShiftOp_le L hL r i q) hge

/-- The periodic shift operator family satisfies `TransformationAssumption`,
`TransformedModesInL2`, `TransformationDerivAssumption`, the `L^∞` transformed-mode condition, and
the `L^2` operator-norm condition. -/
theorem periodicShiftOp_satisfies_gradient_assumptions (L : ℝ) (hL : 0 < L) (r : ℕ)
    {T : ℝ} (hT : 0 < T) (w : CombinedSpace (H1Per L hL) r T) :
    TransformationAssumption (h1PerEmbed L hL) (periodicShiftOp L hL r) ∧
      TransformedModesInL2 hT (h1PerEmbed L hL) (periodicShiftOp L hL r) ∧
      TransformationDerivAssumption hT (h1PerEmbed L hL) (periodicShiftOp L hL r) ∧
      (∀ i : Fin r, MemLp
        (fun t ↦ periodicShiftOp L hL r i (pathRep hT (w.2.1 i) t) (h1PerEmbed L hL (w.2.2 i)))
        ⊤ (volume.restrict (Ioo 0 T))) ∧
      (∀ i : Fin r, MemLp
        (fun t ↦ coeffComp w.1 i t * ‖periodicShiftOp L hL r i (pathRep hT (w.2.1 i) t)‖)
        2 (volume.restrict (Ioo 0 T))) := by
  obtain ⟨hA, _, hL2, hD⟩ := periodicShift_satisfies_assumptions L hL r hT
  refine ⟨hA, hL2, hD, memLp_top_transformedMode hT hA w, fun i ↦ ?_⟩
  have heq : (fun t ↦ coeffComp w.1 i t * ‖periodicShiftOp L hL r i (pathRep hT (w.2.1 i) t)‖) =
      fun t ↦ coeffComp w.1 i t := by
    ext t
    rw [norm_periodicShiftOp_eq_one, mul_one]
  rw [heq]
  exact Lp.memLp (coeffComp w.1 i)

end UniformBoundedness

section PathParameterization

/-- Chain rule for the partial Fréchet derivative of `J` along a differentiable path
parameterization `Φ : E → PathSpace r T`. -/
theorem hasFDerivAt_costFunctional_pathParam {X : Type u} {Y : Type v} {E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    {Φ : E → PathSpace r T} {Φ' : E →L[ℝ] PathSpace r T} {θ : E}
    (hΦ : HasFDerivAt Φ Φ' θ) :
    HasFDerivAt (fun s : E ↦ costFunctional hT ι T_op hL2 z (w.1, Φ s, w.2.2))
      ((frechetDerivPath hT ι T_op hL2 hD z (w.1, Φ θ, w.2.2)).comp Φ') θ :=
  (hasFDerivAt_costFunctional_path hT ι T_op hL2 hD z (w.1, Φ θ, w.2.2)).comp θ hΦ

private lemma exists_poly_w1p (T : ℝ) (P : Polynomial ℝ) :
    ∃ u : PathScalarSpace T,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo 0 T)] (fun t ↦ P.eval t) ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Set.Ioo 0 T)]
        (fun t ↦ P.derivative.eval t) := by
  have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ P.eval t) := by
    have heq : (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.aeval t := by
      ext t
      simp
    rw [heq]
    exact P.contDiff_aeval 1
  obtain ⟨u, hv, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Set.Ioo 0 T, isOpen_Ioo⟩) (p := 2)
    isOpen_univ hcd.contDiffOn isCompact_Icc Set.Ioo_subset_Icc_self (Set.subset_univ _)
  refine ⟨u, hv, hg.trans (Filter.Eventually.of_forall fun t ↦ ?_)⟩
  simpa using (P.hasDerivAt t).hasGradientAt.gradient

/-- Scalar polynomial path `P ∈ H^1(0, T)` associated to `P : Polynomial ℝ`. -/
noncomputable def polyScalarPath (T : ℝ) (P : Polynomial ℝ) : PathScalarSpace T :=
  (exists_poly_w1p T P).choose

/-- Almost-everywhere value of `polyScalarPath T P` on `(0, T)`. -/
theorem value_polyScalarPath_ae (T : ℝ) (P : Polynomial ℝ) :
    (TauCeti.W1p.value (polyScalarPath T P) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ P.eval t :=
  (exists_poly_w1p T P).choose_spec.1

/-- Almost-everywhere weak gradient of `polyScalarPath T P` on `(0, T)`. -/
theorem gradient_polyScalarPath_ae (T : ℝ) (P : Polynomial ℝ) :
    (TauCeti.W1p.gradient (polyScalarPath T P) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ P.derivative.eval t :=
  (exists_poly_w1p T P).choose_spec.2

/-- Pointwise evaluation of the continuous representative `pathRep` of `polyScalarPath T P` on
`[0, T]` agrees with `P.eval`. -/
theorem pathRep_polyScalarPath {T : ℝ} (hT : 0 < T) (P : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    pathRep hT (polyScalarPath T P) t = P.eval t := by
  have hcont : Continuous (fun s : ℝ ↦ P.eval s) := by
    have heq : (fun s : ℝ ↦ P.eval s) = fun s : ℝ ↦ P.aeval s := by
      ext s
      simp
    rw [heq]
    exact (P.contDiff_aeval 1).continuous
  let wMap : C(Set.Icc 0 T, ℝ) := ⟨fun s : Set.Icc 0 T ↦ P.eval s.1,
    hcont.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hT (polyScalarPath T P) = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hT (polyScalarPath T P) wMap).mpr
    filter_upwards [value_polyScalarPath_ae T P, ae_restrict_mem measurableSet_Ioo]
      with s hs hsIoo
    rw [hs, Set.projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hsIoo)]
    rfl
  rw [pathRep_eq_intervalRepresentativeL hT (polyScalarPath T P) ht, hrep]
  rfl

private noncomputable def polyCoeffProjL (r d : ℕ) (i : Fin r) (m : Fin (d + 1)) :
    (Fin r → Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) m).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ Fin (d + 1) → ℝ) i)

/-- Continuous linear finite-degree polynomial path parameterization mapping coefficient tables
`c : Fin r → Fin (d + 1) → ℝ` to `(t ↦ ∑_{m=0}^d c_{i, m} t^m)_{i=1}^r ∈ H^1(0, T; ℝ^r)`. -/
noncomputable def polyPathParamL (T : ℝ) (r d : ℕ) :
    (Fin r → Fin (d + 1) → ℝ) →L[ℝ] PathSpace r T :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ PathScalarSpace T)).symm :
    (Fin r → PathScalarSpace T) →L[ℝ] PathSpace r T).comp
    (ContinuousLinearMap.pi fun i : Fin r ↦
      ∑ m : Fin (d + 1),
        (polyCoeffProjL r d i m).smulRight (polyScalarPath T (Polynomial.X ^ (m : ℕ))))

/-- Componentwise evaluation of `polyPathParamL`. -/
@[simp]
theorem polyPathParamL_apply (T : ℝ) (r d : ℕ) (c : Fin r → Fin (d + 1) → ℝ) (i : Fin r) :
    polyPathParamL T r d c i =
      ∑ m : Fin (d + 1), c i m • polyScalarPath T (Polynomial.X ^ (m : ℕ)) := by
  simp [polyPathParamL, polyCoeffProjL]

/-- Fréchet derivative of the cost functional `J` restricted to finite-degree polynomial paths via
the chain rule. -/
theorem hasFDerivAt_costFunctional_polyPathParam {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r d : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hD : TransformationDerivAssumption hT ι T_op)
    (z : DataSpace X T) (w : CombinedSpace Y r T)
    (c : Fin r → Fin (d + 1) → ℝ) :
    HasFDerivAt
      (fun s : Fin r → Fin (d + 1) → ℝ ↦
        costFunctional hT ι T_op hL2 z (w.1, polyPathParamL T r d s, w.2.2))
      ((frechetDerivPath hT ι T_op hL2 hD z
        (w.1, polyPathParamL T r d c, w.2.2)).comp (polyPathParamL T r d)) c :=
  hasFDerivAt_costFunctional_pathParam hT ι T_op hL2 hD z w (polyPathParamL T r d).hasFDerivAt

end PathParameterization

end Papers.arxiv_2107_03481
