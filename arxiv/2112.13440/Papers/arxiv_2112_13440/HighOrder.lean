module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2112_13440.VariationalSymmetry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Order Rund–Trautman Conservation Laws

Generalized $N$-th order and second-order Rund–Trautman / Noether–Bessel–Hagen conserved
charges, off-shell and on-shell conservation theorems, and a concrete joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2112_13440.conservedChargeHigh`,
  `Papers.arxiv_2112_13440.conservedCharge2`,
  `Papers.arxiv_2112_13440.conservedCharge2_eq_high`,
  `Papers.arxiv_2112_13440.hasDerivAt_conservedChargeHigh_offShell`,
  `Papers.arxiv_2112_13440.hasDerivAt_conservedChargeHigh_eq_zero`,
  `Papers.arxiv_2112_13440.conservedChargeHigh_const`,
  `Papers.arxiv_2112_13440.hasDerivAt_conservedCharge2_eq_zero`,
  `Papers.arxiv_2112_13440.conservedCharge2_const`,
  `Papers.arxiv_2112_13440.highOrder_nonvacuity_witness`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`):

* Section 2 (lines 107–111): Rund–Trautman conserved quantity  (line 109).
* Section 5 (lines 477–480): generalized $N$-th order conservation law (line 479).

## Formalization Notes

None in the conservation identities of Sections 2 and 5.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

/-! ### 1. Rund–Trautman / Noether–Bessel–Hagen Conservation Theorems -/

section Conservation

/-- Generalized $N$-th order Rund–Trautman / Noether–Bessel–Hagen conserved charge (eq. `(479)`):
`ζ L - ∑ i, ∑ k = 1..N, ∑ j = 1..k, (-1)^j (d^{k-j} w_i / dt^{k-j}) (d^{j-1}/dt^{j-1} ∂_k L) - G`.
-/
noncomputable def conservedChargeHigh (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin N → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  ζ (x t) t * L (jetVec N x t) t -
    (∑ i : Fin n, ∑ k : Fin N, ∑ j : Fin (k.1 + 1),
      (-1 : ℝ) ^ (j.1 + 1) *
        iteratedDeriv (k.1 - j.1) (fun s ↦ evoChar η ζ x s i) t *
        iteratedDeriv j.1 (fun s ↦ jetPartial L k.succ i (jetVec N x s) s) t) -
    G (jetTrunc N (jetVec N x t)) t

/-- Definitional unfolding of `conservedChargeHigh`. -/
theorem conservedChargeHigh_def (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin N → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    conservedChargeHigh N L η ζ G x t =
      ζ (x t) t * L (jetVec N x t) t -
        (∑ i : Fin n, ∑ k : Fin N, ∑ j : Fin (k.1 + 1),
          (-1 : ℝ) ^ (j.1 + 1) *
            iteratedDeriv (k.1 - j.1) (fun s ↦ evoChar η ζ x s i) t *
            iteratedDeriv j.1 (fun s ↦ jetPartial L k.succ i (jetVec N x s) s) t) -
        G (jetTrunc N (jetVec N x t)) t := (rfl)

/-- Explicit second-order Rund–Trautman conserved quantity (`N = 2`, eq. `(109)`):
`ζ L + ∑ i, [w_i (∂L/∂x'_i) + w'_i (∂L/∂x''_i) - w_i d/dt(∂L/∂x''_i)] - G`. -/
noncomputable def conservedCharge2 {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  ζ (x t) t * L (jetVec 2 x t) t +
    (∑ i : Fin n,
      (evoChar η ζ x t i * jetPartial L 1 i (jetVec 2 x t) t +
        deriv (fun s ↦ evoChar η ζ x s i) t * jetPartial L 2 i (jetVec 2 x t) t -
        evoChar η ζ x t i * deriv (fun s ↦ jetPartial L 2 i (jetVec 2 x s) s) t)) -
    G (jetTrunc 2 (jetVec 2 x t)) t

/-- Definitional unfolding of `conservedCharge2`. -/
theorem conservedCharge2_def {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    conservedCharge2 L η ζ G x t =
      ζ (x t) t * L (jetVec 2 x t) t +
        (∑ i : Fin n,
          (evoChar η ζ x t i * jetPartial L 1 i (jetVec 2 x t) t +
            deriv (fun s ↦ evoChar η ζ x s i) t * jetPartial L 2 i (jetVec 2 x t) t -
            evoChar η ζ x t i * deriv (fun s ↦ jetPartial L 2 i (jetVec 2 x s) s) t)) -
        G (jetTrunc 2 (jetVec 2 x t)) t := (rfl)

/-- The explicit second-order charge equals `conservedChargeHigh 2`. -/
theorem conservedCharge2_eq_high {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (ζ : (Fin n → ℝ) → ℝ → ℝ)
    (G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    conservedCharge2 L η ζ G x t = conservedChargeHigh 2 L η ζ G x t := by
  rw [conservedCharge2_def, conservedChargeHigh_def]
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd,
    Fin.sum_univ_one, Fin.sum_univ_two, Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero,
    iteratedDeriv_one, pow_one, pow_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

private lemma hasDerivAt_telescope_bracket {w P : ℝ → ℝ} {k : ℕ} {t : ℝ}
    (hw : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) w t)
    (hP : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) P t) :
    HasDerivAt
      (fun s ↦ ∑ j : Fin (k + 1),
        (-1 : ℝ) ^ (j.1 + 1) * iteratedDeriv (k - j.1) w s * iteratedDeriv j.1 P s)
      ((-1 : ℝ) ^ 1 * iteratedDeriv (k + 1) w t * P t +
        (-1 : ℝ) ^ (k + 1) * w t * iteratedDeriv (k + 1) P t) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ j : Fin (k + 1),
        (-1 : ℝ) ^ (j.1 + 1) * iteratedDeriv (k - j.1) w s * iteratedDeriv j.1 P s)
      (∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j.1 + 1) * iteratedDeriv (k - j.1 + 1) w t * iteratedDeriv j.1 P t +
          (-1 : ℝ) ^ (j.1 + 1) * iteratedDeriv (k - j.1) w t * iteratedDeriv (j.1 + 1) P t))
      t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hj1 : ((k - j.1 + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : k - j.1 + 1 ≤ k + 1)
    have hj2 : ((j.1 + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : j.1 + 1 ≤ k + 1)
    have dw : HasDerivAt (iteratedDeriv (k - j.1) w) (iteratedDeriv (k - j.1 + 1) w t) t := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_contDiffAt (hw.of_le hj1)).hasDerivAt
    have dP : HasDerivAt (iteratedDeriv j.1 P) (iteratedDeriv (j.1 + 1) P t) t := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_contDiffAt (hP.of_le hj2)).hasDerivAt
    have hd := (dw.const_mul ((-1 : ℝ) ^ (j.1 + 1))).mul dP
    refine hd.congr_deriv ?_
    ring
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
    (fun j ↦ (-1 : ℝ) ^ (j + 1) * iteratedDeriv (k - j + 1) w t * iteratedDeriv j P t),
    Fin.sum_univ_eq_sum_range
    (fun j ↦ (-1 : ℝ) ^ (j + 1) * iteratedDeriv (k - j) w t * iteratedDeriv (j + 1) P t)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero, pow_succ, pow_zero]
  have hcancel :
      (∑ x ∈ Finset.range k,
          (-1 : ℝ) ^ (x + 1 + 1) * iteratedDeriv (k - (x + 1) + 1) w t *
            iteratedDeriv (x + 1) P t) +
        (∑ x ∈ Finset.range k,
          (-1 : ℝ) ^ (x + 1) * iteratedDeriv (k - x) w t * iteratedDeriv (x + 1) P t) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have heq : k - (j + 1) + 1 = k - j := by omega
    rw [heq, pow_succ]
    ring
  simp only [pow_succ, mul_neg, mul_one, neg_neg, neg_mul] at hcancel ⊢
  linear_combination hcancel

/-- **Off-shell Rund–Trautman / Noether–Bessel–Hagen differential identity** (for arbitrary
order `N`): at any point `t` with sufficient regularity,
`d/dt conservedChargeHigh = variationalSymmetryLHS - dG/dt - ∑ i, evoChar_i * eulerLagrangeHigh_i`.
-/
theorem hasDerivAt_conservedChargeHigh_offShell {N n : ℕ}
    {L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin N → Fin n → ℝ) → ℝ → ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hL : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry L) (jetVec N x t, t))
    (hη : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (Function.uncurry (fun q s ↦ η q s))
      (x t, t))
    (hζ : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (Function.uncurry ζ) (x t, t))
    (hG : ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc N (jetVec N x t), t))
    (hx : ContDiffAt ℝ ((max 1 (2 * N) : ℕ) : WithTop ℕ∞) x t) :
    HasDerivAt (conservedChargeHigh N L η ζ G x)
      (variationalSymmetryLHS N L η ζ x t -
        deriv (fun s ↦ G (jetTrunc N (jetVec N x s)) s) t -
        ∑ i : Fin n, evoChar η ζ x t i * eulerLagrangeHigh N L x t i) t := by
  have hx1 : ContDiffAt ℝ 1 x t := hx.of_le (by exact_mod_cast le_max_left 1 (2 * N))
  have hxN1 : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) x t :=
    hx.of_le (by exact_mod_cast show N + 1 ≤ max 1 (2 * N) by omega)
  have hx2N : ContDiffAt ℝ ((2 * N : ℕ) : WithTop ℕ∞) x t :=
    hx.of_le (by exact_mod_cast le_max_right 1 (2 * N))
  have hxm : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) x t :=
    hx.of_le (by exact_mod_cast show max 1 N ≤ max 1 (2 * N) by omega)
  have hζ_cd : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (fun s ↦ ζ (x s) s) t :=
    hζ.comp₂ hxm contDiffAt_id
  have hζ_d : HasDerivAt (fun s ↦ ζ (x s) s) (deriv (fun s ↦ ζ (x s) s) t) t :=
    ((hζ_cd.of_le (by exact_mod_cast le_max_left 1 N)).differentiableAt one_ne_zero).hasDerivAt
  have hL_d : HasDerivAt (fun s ↦ L (jetVec N x s) s)
      (timePartial L (jetVec N x t) t + ∑ k : Fin (N + 1), ∑ i : Fin n,
        jetPartial L k i (jetVec N x t) t * iteratedDeriv ((k : ℕ) + 1) (fun s ↦ x s i) t) t :=
    hasDerivAt_jet_comp
      ((hL.of_le (by exact_mod_cast show 1 ≤ N + 1 by omega)).differentiableAt
        one_ne_zero).hasFDerivAt
      (hasDerivAt_jetVec hxN1)
  have hζL_d := hζ_d.mul hL_d
  have hG_d : HasDerivAt (fun s ↦ G (jetTrunc N (jetVec N x s)) s)
      (deriv (fun s ↦ G (jetTrunc N (jetVec N x s)) s) t) t :=
    ((hG.comp₂ (contDiffAt_jetTrunc_jetVec hxN1) contDiffAt_id).differentiableAt
      one_ne_zero).hasDerivAt
  have hJ_cd : ContDiffAt ℝ (N : WithTop ℕ∞) (jetVec N x) t :=
    contDiffAt_jetVec (N := N) (m := N) (by
      simpa only [show N + N = 2 * N by ring] using hx2N)
  have hbr_d : HasDerivAt
      (fun s ↦ ∑ i : Fin n, ∑ k : Fin N, ∑ j : Fin (k.1 + 1),
        (-1 : ℝ) ^ (j.1 + 1) *
          iteratedDeriv (k.1 - j.1) (fun r ↦ evoChar η ζ x r i) s *
          iteratedDeriv j.1 (fun r ↦ jetPartial L k.succ i (jetVec N x r) r) s)
      (∑ i : Fin n, ∑ k : Fin N,
        ((-1 : ℝ) ^ 1 * iteratedDeriv (k.1 + 1) (fun r ↦ evoChar η ζ x r i) t *
          jetPartial L k.succ i (jetVec N x t) t +
          (-1 : ℝ) ^ (k.1 + 1) * evoChar η ζ x t i *
            iteratedDeriv (k.1 + 1) (fun r ↦ jetPartial L k.succ i (jetVec N x r) r) t)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have hw_cd : ContDiffAt ℝ ((k.1 + 1 : ℕ) : WithTop ℕ∞) (fun r ↦ evoChar η ζ x r i) t := by
      have hηi_cd : ContDiffAt ℝ ((k.1 + 1 : ℕ) : WithTop ℕ∞) (fun r ↦ η (x r) r i) t := by
        have hcomp : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (fun r ↦ η (x r) r) t :=
          hη.comp₂ hxm contDiffAt_id
        have hproj : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (fun r ↦ η (x r) r i) t :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            i).contDiff.contDiffAt.comp t hcomp
        exact hproj.of_le (by exact_mod_cast show k.1 + 1 ≤ max 1 N by omega)
      have hdx_cd : ContDiffAt ℝ ((k.1 + 1 : ℕ) : WithTop ℕ∞) (deriv (fun r ↦ x r i)) t := by
        have hxi : ContDiffAt ℝ ((1 + (k.1 + 1) : ℕ) : WithTop ℕ∞) (fun r ↦ x r i) t :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp
            t hx).of_le (by exact_mod_cast show 1 + (k.1 + 1) ≤ max 1 (2 * N) by omega)
        simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_of_add hxi
      have hev : (fun r ↦ evoChar η ζ x r i) =
          fun r ↦ η (x r) r i - deriv (fun s ↦ x s i) r * ζ (x r) r :=
        funext fun r ↦ evoChar_def η ζ x r i
      rw [hev]
      exact hηi_cd.sub
        (hdx_cd.mul (hζ_cd.of_le (by exact_mod_cast show k.1 + 1 ≤ max 1 N by omega)))
    have hP_cd : ContDiffAt ℝ ((k.1 + 1 : ℕ) : WithTop ℕ∞)
        (fun r ↦ jetPartial L k.succ i (jetVec N x r) r) t := by
      have hjp := contDiffAt_jetPartial (m := N) hL k.succ i
      have hcomp := hjp.comp₂ hJ_cd contDiffAt_id
      exact hcomp.of_le (by exact_mod_cast show k.1 + 1 ≤ N by omega)
    simpa [iteratedDeriv_zero] using hasDerivAt_telescope_bracket hw_cd hP_cd
  have hfun_eq : conservedChargeHigh N L η ζ G x =
      fun s ↦ ζ (x s) s * L (jetVec N x s) s -
        (∑ i : Fin n, ∑ k : Fin N, ∑ j : Fin (k.1 + 1),
          (-1 : ℝ) ^ (j.1 + 1) *
            iteratedDeriv (k.1 - j.1) (fun r ↦ evoChar η ζ x r i) s *
            iteratedDeriv j.1 (fun r ↦ jetPartial L k.succ i (jetVec N x r) r) s) -
        G (jetTrunc N (jetVec N x s)) s :=
    funext fun s ↦ conservedChargeHigh_def N L η ζ G x s
  rw [hfun_eq]
  refine ((hζL_d.sub hbr_d).sub hG_d).congr_deriv ?_
  simp only [variationalSymmetryLHS_def, eulerLagrangeHigh_def]
  simp only [Finset.sum_add_distrib]
  have hrearrange :
      ζ (x t) t * ∑ k : Fin (N + 1), ∑ i : Fin n,
        jetPartial L k i (jetVec N x t) t * iteratedDeriv ((k : ℕ) + 1) (fun s ↦ x s i) t -
        ∑ i : Fin n, ∑ k : Fin N,
          ((-1 : ℝ) ^ 1 * iteratedDeriv (k.1 + 1) (fun r ↦ evoChar η ζ x r i) t *
            jetPartial L k.succ i (jetVec N x t) t +
            (-1 : ℝ) ^ (k.1 + 1) * evoChar η ζ x t i *
              iteratedDeriv (k.1 + 1) (fun r ↦ jetPartial L k.succ i (jetVec N x r) r) t) =
      (∑ i : Fin n, ∑ k : Fin (N + 1),
        jetPartial L k i (jetVec N x t) t * prolongationHigh (k : ℕ) η ζ x t i) -
        ∑ i : Fin n, ∑ k : Fin (N + 1),
          evoChar η ζ x t i *
            ((-1 : ℝ) ^ (k : ℕ) *
              iteratedDeriv (k : ℕ) (fun s ↦ jetPartial L k i (jetVec N x s) s) t) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k i ↦ jetPartial L k i (jetVec N x t) t *
        iteratedDeriv ((k : ℕ) + 1) (fun s ↦ x s i) t)]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_one, iteratedDeriv_zero, one_mul,
      prolongationHigh_zero]
    have hsplit : ∑ k : Fin N,
        (ζ (x t) t * (jetPartial L k.succ i (jetVec N x t) t *
            iteratedDeriv (k.1 + 1 + 1) (fun s ↦ x s i) t) -
          ((-1 : ℝ) * iteratedDeriv (k.1 + 1) (fun r ↦ evoChar η ζ x r i) t *
            jetPartial L k.succ i (jetVec N x t) t +
            (-1 : ℝ) ^ (k.1 + 1) * evoChar η ζ x t i *
              iteratedDeriv (k.1 + 1) (fun r ↦ jetPartial L k.succ i (jetVec N x r) r) t)) =
        ∑ k : Fin N,
          (jetPartial L k.succ i (jetVec N x t) t * prolongationHigh (k.1 + 1) η ζ x t i -
            evoChar η ζ x t i * ((-1 : ℝ) ^ (k.1 + 1) *
              iteratedDeriv (k.1 + 1) (fun s ↦ jetPartial L k.succ i (jetVec N x s) s) t)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [prolongationHigh_def]
      ring
    have hevo0 : evoChar η ζ x t i =
        η (x t) t i - iteratedDeriv 1 (fun s ↦ x s i) t * ζ (x t) t := by
      rw [evoChar_def, iteratedDeriv_one]
    have h1 : ζ (x t) t * ∑ k : Fin N, jetPartial L k.succ i (jetVec N x t) t *
          iteratedDeriv (k.1 + 1 + 1) (fun s ↦ x s i) t -
        (∑ k : Fin N, (-1 : ℝ) * iteratedDeriv (k.1 + 1) (fun r ↦ evoChar η ζ x r i) t *
            jetPartial L k.succ i (jetVec N x t) t +
          ∑ k : Fin N, (-1 : ℝ) ^ (k.1 + 1) * evoChar η ζ x t i *
            iteratedDeriv (k.1 + 1) (fun r ↦ jetPartial L k.succ i (jetVec N x r) r) t) =
        ∑ k : Fin N, jetPartial L k.succ i (jetVec N x t) t *
            prolongationHigh (k.1 + 1) η ζ x t i -
          ∑ k : Fin N, evoChar η ζ x t i * ((-1 : ℝ) ^ (k.1 + 1) *
            iteratedDeriv (k.1 + 1) (fun s ↦ jetPartial L k.succ i (jetVec N x s) s) t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hsplit,
        Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib]
    simp only [zero_add]
    linear_combination h1 + jetPartial L 0 i (jetVec N x t) t * hevo0
  have hevo_sum :
      (∑ i : Fin n, evoChar η ζ x t i * ∑ k : Fin (N + 1),
        (-1 : ℝ) ^ (k : ℕ) *
          iteratedDeriv (k : ℕ) (fun s ↦ jetPartial L k i (jetVec N x s) s) t) =
      ∑ i : Fin n, ∑ k : Fin (N + 1), evoChar η ζ x t i *
        ((-1 : ℝ) ^ (k : ℕ) *
          iteratedDeriv (k : ℕ) (fun s ↦ jetPartial L k i (jetVec N x s) s) t) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp only [Finset.sum_add_distrib] at hrearrange
  linear_combination hrearrange + hevo_sum

/-- **Generalized $N$-th order conservation theorem** (pointwise derivative, eq. `(479)`):
on any solution of the $N$-th order Euler–Lagrange equations and variational symmetry condition,
`d/dt (conservedChargeHigh) = 0`. -/
theorem hasDerivAt_conservedChargeHigh_eq_zero {N n : ℕ}
    {L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin N → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (ht : t ∈ I) (hEL : IsEulerLagrangeOn N L I x)
    (hSym : VariationalSymmetryCondHigh N L η ζ G I x)
    (hL : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry L) (jetVec N x t, t))
    (hη : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (Function.uncurry (fun q s ↦ η q s))
      (x t, t))
    (hζ : ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (Function.uncurry ζ) (x t, t))
    (hG : ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc N (jetVec N x t), t)) :
    HasDerivAt (conservedChargeHigh N L η ζ G x) 0 t := by
  have hEL' := (isEulerLagrangeOn_iff N L I x).mp hEL
  have hd := hasDerivAt_conservedChargeHigh_offShell hL hη hζ hG (hEL'.1 t ht)
  have h1 : variationalSymmetryLHS N L η ζ x t -
      deriv (fun s ↦ G (jetTrunc N (jetVec N x s)) s) t = 0 :=
    sub_eq_zero.mpr ((variationalSymmetryCondHigh_iff N L η ζ G I x).mp hSym t ht)
  have h2 : (∑ i : Fin n, evoChar η ζ x t i * eulerLagrangeHigh N L x t i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hEL'.2 t ht i, mul_zero]
  simpa [h1, h2] using hd

/-- **Generalized $N$-th order conservation theorem on a preconnected open interval**:
`conservedChargeHigh` is constant along any trajectory in `I` satisfying `IsEulerLagrangeOn`
and `VariationalSymmetryCondHigh`. -/
theorem conservedChargeHigh_const {N n : ℕ}
    {L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin N → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → (Fin n → ℝ)} (hEL : IsEulerLagrangeOn N L I x)
    (hSym : VariationalSymmetryCondHigh N L η ζ G I x)
    (hL : ∀ t ∈ I, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry L) (jetVec N x t, t))
    (hη : ∀ t ∈ I, ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞)
      (Function.uncurry (fun q s ↦ η q s)) (x t, t))
    (hζ : ∀ t ∈ I, ContDiffAt ℝ ((max 1 N : ℕ) : WithTop ℕ∞) (Function.uncurry ζ) (x t, t))
    (hG : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc N (jetVec N x t), t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    conservedChargeHigh N L η ζ G x t₁ = conservedChargeHigh N L η ζ G x t₂ := by
  refine hI.is_const_of_deriv_eq_zero hIc (fun t ht ↦ ?_) (fun t ht ↦ ?_) ht₁ ht₂
  · exact (hasDerivAt_conservedChargeHigh_eq_zero ht hEL hSym (hL t ht) (hη t ht) (hζ t ht)
      (hG t ht)).differentiableAt.differentiableWithinAt
  · exact (hasDerivAt_conservedChargeHigh_eq_zero ht hEL hSym (hL t ht) (hη t ht) (hζ t ht)
      (hG t ht)).deriv

/-- **Second-order Rund–Trautman conservation theorem** (pointwise derivative, eq. `(109)`). -/
theorem hasDerivAt_conservedCharge2_eq_zero {n : ℕ}
    {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (ht : t ∈ I) (hEL : IsEulerLagrange2On L I x)
    (hSym : VariationalSymmetryCond2 L η ζ G I x)
    (hL : ContDiffAt ℝ 3 (Function.uncurry L) (jetVec 2 x t, t))
    (hη : ∀ s ∈ I, ContDiffAt ℝ 2 (Function.uncurry (fun q r ↦ η q r)) (x s, s))
    (hζ : ∀ s ∈ I, ContDiffAt ℝ 2 (Function.uncurry ζ) (x s, s))
    (hG : ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc 2 (jetVec 2 x t), t)) :
    HasDerivAt (conservedCharge2 L η ζ G x) 0 t := by
  have hEL' : IsEulerLagrangeOn 2 L I x := (isEulerLagrange2On_iff_high L I x).mp hEL
  have hEL_reg := ((isEulerLagrangeOn_iff 2 L I x).mp hEL').1
  have hSym' : VariationalSymmetryCondHigh 2 L η ζ G I x :=
    (variationalSymmetryCond2_iff_high hη hζ fun s hs ↦ (hEL_reg s hs).of_le (by norm_num)).mp hSym
  have heq : conservedCharge2 L η ζ G x = conservedChargeHigh 2 L η ζ G x :=
    funext fun s ↦ conservedCharge2_eq_high L η ζ G x s
  rw [heq]
  exact hasDerivAt_conservedChargeHigh_eq_zero ht hEL' hSym' hL (hη t ht) (hζ t ht) hG

/-- **Second-order Rund–Trautman conservation theorem on a preconnected open interval** (eq.
`(109)`): `conservedCharge2` is constant along any `C⁴` Euler–Lagrange solution. -/
theorem conservedCharge2_const {n : ℕ}
    {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → (Fin n → ℝ)} (hEL : IsEulerLagrange2On L I x)
    (hSym : VariationalSymmetryCond2 L η ζ G I x)
    (hL : ∀ t ∈ I, ContDiffAt ℝ 3 (Function.uncurry L) (jetVec 2 x t, t))
    (hη : ∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry (fun q s ↦ η q s)) (x t, t))
    (hζ : ∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry ζ) (x t, t))
    (hG : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc 2 (jetVec 2 x t), t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    conservedCharge2 L η ζ G x t₁ = conservedCharge2 L η ζ G x t₂ := by
  rw [conservedCharge2_eq_high, conservedCharge2_eq_high]
  have hEL' : IsEulerLagrangeOn 2 L I x := (isEulerLagrange2On_iff_high L I x).mp hEL
  have hEL_reg := ((isEulerLagrangeOn_iff 2 L I x).mp hEL').1
  have hSym' : VariationalSymmetryCondHigh 2 L η ζ G I x :=
    (variationalSymmetryCond2_iff_high hη hζ fun s hs ↦ (hEL_reg s hs).of_le (by norm_num)).mp hSym
  exact conservedChargeHigh_const hI hIc hEL' hSym' hL hη hζ hG ht₁ ht₂

end Conservation

/-! ### 2. Joint Non-Vacuity Witness -/

section NonVacuity

private lemma hasFDerivAt_ho_witness (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    HasFDerivAt (Function.uncurry fun (K : Fin 3 → Fin 1 → ℝ) (_ : ℝ) ↦
        (K 2 0 ^ 2 - K 0 0 ^ 2) / 2)
      (J 2 0 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 2).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ))) -
        J 0 0 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ)))) (J, t) := by
  have hp2 : HasFDerivAt (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ p.1 2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 2).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ))) (J, t) :=
    ContinuousLinearMap.hasFDerivAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 2).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ)))
  have hp0 : HasFDerivAt (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ p.1 0 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ))) (J, t) :=
    ContinuousLinearMap.hasFDerivAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ)))
  have hsq2 : HasFDerivAt (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ (p.1 2 0) ^ 2)
      ((2 * J 2 0) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 2).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ)))) (J, t) := by
    convert (hp2.mul hp2) using 1
    · ext p; simp [sq]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp; ring
  have hsq0 : HasFDerivAt (fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦ (p.1 0 0) ^ 2)
      ((2 * J 0 0) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 1 → ℝ) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → Fin 1 → ℝ) ℝ)))) (J, t) := by
    convert (hp0.mul hp0) using 1
    · ext p; simp [sq]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp; ring
  convert ((hsq2.sub hsq0).const_mul ((2 : ℝ)⁻¹)) using 1
  · ext ⟨K, s⟩; simp [Function.uncurry]; ring
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp; ring

/-- **Joint non-vacuity witness** on the 1D higher-derivative harmonic oscillator
`L = (x''² - x²) / 2` along `x(t) = cos t`, with symmetry `η = sin t`, `ζ = 0`, and gauge
`G = -x' sin t + x cos t`: `IsEulerLagrange2On`, `VariationalSymmetryCond2`, and a nonzero
constant `conservedCharge2 = -2` hold simultaneously on `ℝ`. -/
theorem highOrder_nonvacuity_witness :
    let L : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ := fun J _ ↦ (J 2 0 ^ 2 - J 0 0 ^ 2) / 2
    let η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ t _ ↦ Real.sin t
    let ζ : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
    let G : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ := fun J t ↦ -J 1 0 * Real.sin t + J 0 0 * Real.cos t
    let x : ℝ → (Fin 1 → ℝ) := curve1D Real.cos
    IsEulerLagrange2On L Set.univ x ∧
      VariationalSymmetryCond2 L η ζ G Set.univ x ∧
      ∀ t : ℝ, conservedCharge2 L η ζ G x t = -2 := by
  intro L η ζ G x
  have hx_cd : ContDiff ℝ ⊤ x := by
    rw [show x = fun s (_ : Fin 1) ↦ Real.cos s from
      funext fun s ↦ funext fun i ↦ curve1D_apply Real.cos s i]
    exact contDiff_pi.2 fun _ ↦ Real.contDiff_cos
  have hcos1 : (fun s ↦ x s 0) = Real.cos := funext fun s ↦ curve1D_apply Real.cos s 0
  have hd_cos : ∀ t : ℝ, deriv Real.cos t = -Real.sin t := fun t ↦ by simp
  have hd2_cos : ∀ t : ℝ, iteratedDeriv 2 Real.cos t = -Real.cos t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv Real.cos = fun s ↦ -Real.sin s := funext hd_cos
    rw [hfun]; simp
  have hd3_cos : ∀ t : ℝ, iteratedDeriv 3 Real.cos t = Real.sin t := fun t ↦ by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv 2 Real.cos = fun s ↦ -Real.cos s := funext hd2_cos
    rw [hfun]; simp
  have hd4_cos : ∀ t : ℝ, iteratedDeriv 4 Real.cos t = Real.cos t := fun t ↦ by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv 3 Real.cos = fun s ↦ Real.sin s := funext hd3_cos
    rw [hfun]; simp
  have hjp0 : ∀ J t, jetPartial L 0 0 J t = -J 0 0 := fun J t ↦ by
    have h := hasFDerivAt_jetPartial_eq (hasFDerivAt_ho_witness J t) 0 0
    simpa [basisJet_apply] using h
  have hjp1 : ∀ J t, jetPartial L 1 0 J t = 0 := fun J t ↦ by
    have h := hasFDerivAt_jetPartial_eq (hasFDerivAt_ho_witness J t) 1 0
    simpa [basisJet_apply] using h
  have hjp2 : ∀ J t, jetPartial L 2 0 J t = J 2 0 := fun J t ↦ by
    have h := hasFDerivAt_jetPartial_eq (hasFDerivAt_ho_witness J t) 2 0
    simpa [basisJet_apply] using h
  have htp : ∀ J t, timePartial L J t = 0 := fun J t ↦ by
    have h := hasFDerivAt_timePartial_eq (hasFDerivAt_ho_witness J t)
    simpa using h
  have hEL : IsEulerLagrange2On L Set.univ x := by
    rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
    refine ⟨fun t _ ↦ (hx_cd.contDiffAt).of_le le_top, fun t _ i ↦ ?_⟩
    fin_cases i
    dsimp
    rw [← eulerLagrange2_eq_high, eulerLagrange2_def]
    have h0 : jetPartial L 0 0 (jetVec 2 x t) t = -Real.cos t := by
      rw [hjp0, jetVec_apply]; simp [hcos1]
    have h1 : deriv (fun s ↦ jetPartial L 1 0 (jetVec 2 x s) s) t = 0 := by
      have hfun : (fun s ↦ jetPartial L 1 0 (jetVec 2 x s) s) = 0 := funext fun s ↦ hjp1 _ s
      rw [hfun]; simp
    have h2 : iteratedDeriv 2 (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) t = Real.cos t := by
      have hfun : (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) = fun s ↦ -Real.cos s := by
        funext s; rw [hjp2, jetVec_apply]; simp [hcos1, hd2_cos]
      rw [hfun, iteratedDeriv_fun_neg, hd2_cos]; ring
    rw [h0, h1, h2]; ring
  have hSym : VariationalSymmetryCond2 L η ζ G Set.univ x := by
    rw [variationalSymmetryCond2_iff]
    intro t _
    rw [variationalSymmetryLHS2_def, Fin.sum_univ_one]
    have hηd : deriv (fun s ↦ η (x s) s 0) t = Real.cos t := by
      have hfun : (fun s ↦ η (x s) s 0) = Real.sin := rfl
      rw [hfun]; simp
    have hηdd : iteratedDeriv 2 (fun s ↦ η (x s) s 0) t = -Real.sin t := by
      have hfun : (fun s ↦ η (x s) s 0) = Real.sin := rfl
      rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv Real.sin = Real.cos := funext fun s ↦ by simp
      rw [hd, hd_cos]
    have hζd : deriv (fun s ↦ ζ (x s) s) t = 0 := by
      have hfun : (fun s ↦ ζ (x s) s) = 0 := rfl
      rw [hfun]; simp
    have hζdd : iteratedDeriv 2 (fun s ↦ ζ (x s) s) t = 0 := by
      have hfun : (fun s ↦ ζ (x s) s) = fun _ ↦ (0 : ℝ) := rfl
      rw [hfun, iteratedDeriv_const]
      simp
    have hG_eq : (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s) =
        fun s ↦ Real.sin s ^ 2 + Real.cos s ^ 2 := by
      funext s
      simp only [G, jetTrunc_apply, jetVec_apply, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, hcos1, hd_cos]
      ring
    have hG_d : deriv (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s) t = 0 := by
      have hconst : (fun s ↦ Real.sin s ^ 2 + Real.cos s ^ 2) = fun _ ↦ (1 : ℝ) :=
        funext Real.sin_sq_add_cos_sq
      rw [hG_eq, hconst]; simp
    rw [hjp0, hjp1, hjp2, htp, hηd, hηdd, hζd, hζdd, hG_d]
    simp only [jetVec_apply, Fin.val_zero, Fin.val_two, iteratedDeriv_zero, hcos1, hd2_cos]
    have hz : ζ (x t) t = 0 := rfl
    have hη0 : η (x t) t 0 = Real.sin t := rfl
    rw [hz, hη0]
    ring
  refine ⟨hEL, hSym, fun t ↦ ?_⟩
  rw [conservedCharge2_def, Fin.sum_univ_one]
  have hjp1_t : jetPartial L 1 0 (jetVec 2 x t) t = 0 := hjp1 _ t
  have hjp2_t : jetPartial L 2 0 (jetVec 2 x t) t = -Real.cos t := by
    rw [hjp2, jetVec_apply]; simp [hcos1, hd2_cos]
  have hd_jp2 : deriv (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) t = Real.sin t := by
    have hfun : (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) = fun s ↦ -Real.cos s := by
      funext s; rw [hjp2, jetVec_apply]; simp [hcos1, hd2_cos]
    rw [hfun]; simp
  have hevo_eq : (fun s ↦ evoChar η ζ x s 0) = Real.sin := by
    funext s; simp [evoChar_def, η, ζ]
  have hd_evo : deriv (fun s ↦ evoChar η ζ x s 0) t = Real.cos t := by
    rw [hevo_eq]; simp
  have hevo_t : evoChar η ζ x t 0 = Real.sin t := congrFun hevo_eq t
  have hGt : G (jetTrunc 2 (jetVec 2 x t)) t = Real.sin t ^ 2 + Real.cos t ^ 2 := by
    simp only [G, jetTrunc_apply, jetVec_apply, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, hcos1, hd_cos]
    ring
  have hz : ζ (x t) t = 0 := rfl
  rw [hz, zero_mul, zero_add, hjp1_t, hjp2_t, hd_jp2, hevo_t, hd_evo, hGt]
  linear_combination -2 * Real.sin_sq_add_cos_sq t

end NonVacuity


end Papers.arxiv_2112_13440
