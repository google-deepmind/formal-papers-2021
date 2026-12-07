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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Coordinate Jets, Partial Derivatives, and Higher-Order Euler–Lagrange Operators

Foundational jet-bundle coordinate maps on configuration space `Fin n → ℝ`, jet and spatial
partial derivatives, total time-derivative chain rules, regularity lemmas for `jetVec` and
`jetPartial`, the $N$-th order and second-order Euler–Lagrange operators, and 1D/2D coordinate
bridges.

## Main declarations

* Jets & partial derivatives: `Papers.arxiv_2112_13440.jetVec`,
  `Papers.arxiv_2112_13440.jetTrunc`, `Papers.arxiv_2112_13440.patchJet`,
  `Papers.arxiv_2112_13440.basisJet`, `Papers.arxiv_2112_13440.jetPartial`,
  `Papers.arxiv_2112_13440.timePartial`, `Papers.arxiv_2112_13440.spacePartial`,
  `Papers.arxiv_2112_13440.hasDerivAt_jet_comp`,
  `Papers.arxiv_2112_13440.hasDerivAt_space_comp`,
  `Papers.arxiv_2112_13440.contDiffAt_jetVec`, `Papers.arxiv_2112_13440.hasDerivAt_jetVec`,
  `Papers.arxiv_2112_13440.contDiffAt_jetTrunc_jetVec`,
  `Papers.arxiv_2112_13440.hasDerivAt_jetTrunc_jetVec`,
  `Papers.arxiv_2112_13440.contDiffAt_jetPartial`,
  `Papers.arxiv_2112_13440.contDiffAt_timePartial`.
* Euler–Lagrange operators: `Papers.arxiv_2112_13440.eulerLagrangeHigh`,
  `Papers.arxiv_2112_13440.eulerLagrange2`,
  `Papers.arxiv_2112_13440.eulerLagrange2_eq_high`,
  `Papers.arxiv_2112_13440.IsEulerLagrangeOn`, `Papers.arxiv_2112_13440.IsEulerLagrange2On`.
* 1D & 2D coordinate bridges: `Papers.arxiv_2112_13440.curve1D`,
  `Papers.arxiv_2112_13440.curve2D`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`):

* Section 2 (lines 70–75): second-order Lagrangian $L(\mathbf{x}, \dot{\mathbf{x}},
  \ddot{\mathbf{x}}; t)$ and Euler–Lagrange equation (line 74).
* Section 5 (lines 463–466): $N$-th order Lagrangian $L(\mathbf{x}, \dot{\mathbf{x}}, \dots,
  \mathbf{x}^{(N)}; t)$ (line 465).

## Formalization Notes

None in the jet-coordinate and Euler–Lagrange operator definitions of Sections 2 and 5.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

/-! ### 1. Coordinate Jets, Patching, and Basis Perturbations -/

section Jets

/-- Coordinate jet of order `N` of a curve `x : ℝ → (Fin n → ℝ)` at time `t`, storing
`x_i^{(k)}(t)` at index `(k, i)`. -/
noncomputable def jetVec (N : ℕ) {n : ℕ} (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    Fin (N + 1) → (Fin n → ℝ) :=
  fun k i ↦ iteratedDeriv (k : ℕ) (fun s ↦ x s i) t

/-- Definitional unfolding of `jetVec`. -/
theorem jetVec_def (N : ℕ) {n : ℕ} (x : ℝ → (Fin n → ℝ)) (t : ℝ) :
    jetVec N x t = fun (k : Fin (N + 1)) i ↦ iteratedDeriv (k : ℕ) (fun s ↦ x s i) t := (rfl)

/-- Pointwise evaluation formula for `jetVec`. -/
@[simp]
theorem jetVec_apply (N : ℕ) {n : ℕ} (x : ℝ → (Fin n → ℝ)) (t : ℝ)
    (k : Fin (N + 1)) (i : Fin n) :
    jetVec N x t k i = iteratedDeriv (k : ℕ) (fun s ↦ x s i) t := (rfl)

/-- Truncation of an order-`N` jet `Fin (N + 1) → Fin n → ℝ` to derivatives of order `< N`. -/
def jetTrunc (N : ℕ) {n : ℕ} (J : Fin (N + 1) → (Fin n → ℝ)) : Fin N → (Fin n → ℝ) :=
  fun k ↦ J k.castSucc

/-- Definitional unfolding of `jetTrunc`. -/
theorem jetTrunc_def (N : ℕ) {n : ℕ} (J : Fin (N + 1) → (Fin n → ℝ)) :
    jetTrunc N J = fun k ↦ J k.castSucc := (rfl)

/-- Pointwise evaluation formula for `jetTrunc`. -/
@[simp]
theorem jetTrunc_apply (N : ℕ) {n : ℕ} (J : Fin (N + 1) → (Fin n → ℝ))
    (k : Fin N) (i : Fin n) :
    jetTrunc N J k i = J k.castSucc i := (rfl)

/-- Single-coordinate perturbation of a jet tuple `J : Fin M → Fin n → ℝ` at `(k, i)` to `u`. -/
def patchJet {M n : ℕ} (J : Fin M → (Fin n → ℝ)) (k : Fin M) (i : Fin n) (u : ℝ) :
    Fin M → (Fin n → ℝ) :=
  fun k' i' ↦ if k' = k ∧ i' = i then u else J k' i'

/-- Definitional unfolding of `patchJet`. -/
theorem patchJet_def {M n : ℕ} (J : Fin M → (Fin n → ℝ)) (k : Fin M) (i : Fin n) (u : ℝ) :
    patchJet J k i u = fun k' i' ↦ if k' = k ∧ i' = i then u else J k' i' := (rfl)

/-- Pointwise evaluation formula for `patchJet`. -/
@[simp]
theorem patchJet_apply {M n : ℕ} (J : Fin M → (Fin n → ℝ)) (k : Fin M) (i : Fin n) (u : ℝ)
    (k' : Fin M) (i' : Fin n) :
    patchJet J k i u k' i' = if k' = k ∧ i' = i then u else J k' i' := (rfl)

/-- Unit basis vector in jet space `Fin M → Fin n → ℝ` supported at `(k, i)`. -/
def basisJet {M n : ℕ} (k : Fin M) (i : Fin n) : Fin M → (Fin n → ℝ) :=
  fun k' i' ↦ if k' = k ∧ i' = i then 1 else 0

/-- Definitional unfolding of `basisJet`. -/
theorem basisJet_def {M n : ℕ} (k : Fin M) (i : Fin n) :
    basisJet k i = fun k' i' ↦ if k' = k ∧ i' = i then 1 else 0 := (rfl)

/-- Pointwise evaluation formula for `basisJet`. -/
@[simp]
theorem basisJet_apply {M n : ℕ} (k : Fin M) (i : Fin n) (k' : Fin M) (i' : Fin n) :
    basisJet k i k' i' = if k' = k ∧ i' = i then 1 else 0 := (rfl)

/-- Patching a jet at `(k, i)` with its existing value `J k i` returns `J`. -/
@[simp]
theorem patchJet_self {M n : ℕ} (J : Fin M → (Fin n → ℝ)) (k : Fin M) (i : Fin n) :
    patchJet J k i (J k i) = J := by
  ext k' i'
  simp only [patchJet_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

/-- Updating `patchJet J k i` in `u` moves linearly along `basisJet k i`. -/
theorem patchJet_eq_add_smul {M n : ℕ} (J : Fin M → (Fin n → ℝ)) (k : Fin M) (i : Fin n)
    (u : ℝ) :
    patchJet J k i u = J + (u - J k i) • basisJet k i := by
  ext k' i'
  simp only [patchJet_apply, Pi.add_apply, Pi.smul_apply, basisJet_apply, smul_eq_mul]
  split_ifs with h
  · rw [h.1, h.2]; ring
  · ring

/-- Derivative of the single-coordinate slice `u ↦ patchJet J k i u`. -/
theorem hasDerivAt_patchJet {M n : ℕ} (J : Fin M → (Fin n → ℝ)) (k : Fin M) (i : Fin n)
    (u : ℝ) :
    HasDerivAt (patchJet J k i) (basisJet k i) u := by
  have hfun : patchJet J k i = fun v ↦ J + (v - J k i) • basisJet k i :=
    funext (patchJet_eq_add_smul J k i)
  rw [hfun]
  have h1 : HasDerivAt (fun v : ℝ ↦ v - J k i) 1 u := (hasDerivAt_id u).sub_const (J k i)
  simpa only [one_smul] using (h1.smul_const (basisJet k i)).const_add J

/-! ### 2. Partial Derivatives, Chain Rules, and Jet Regularity -/

/-- Partial derivative of `F : (Fin M → Fin n → ℝ) → ℝ → ℝ` with respect to the `(k, i)`
jet coordinate at `(J, t)`. -/
noncomputable def jetPartial {M n : ℕ} (F : (Fin M → Fin n → ℝ) → ℝ → ℝ)
    (k : Fin M) (i : Fin n) (J : Fin M → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  deriv (fun u : ℝ ↦ F (patchJet J k i u) t) (J k i)

/-- Definitional unfolding of `jetPartial`. -/
theorem jetPartial_def {M n : ℕ} (F : (Fin M → Fin n → ℝ) → ℝ → ℝ)
    (k : Fin M) (i : Fin n) (J : Fin M → (Fin n → ℝ)) (t : ℝ) :
    jetPartial F k i J t = deriv (fun u : ℝ ↦ F (patchJet J k i u) t) (J k i) := (rfl)

/-- Partial derivative of `F : (Fin M → Fin n → ℝ) → ℝ → ℝ` with respect to explicit time `t`
at `(J, t)`. -/
noncomputable def timePartial {M n : ℕ} (F : (Fin M → Fin n → ℝ) → ℝ → ℝ)
    (J : Fin M → (Fin n → ℝ)) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ F J s) t

/-- Definitional unfolding of `timePartial`. -/
theorem timePartial_def {M n : ℕ} (F : (Fin M → Fin n → ℝ) → ℝ → ℝ)
    (J : Fin M → (Fin n → ℝ)) (t : ℝ) :
    timePartial F J t = deriv (fun s : ℝ ↦ F J s) t := (rfl)

/-- Spatial partial derivative of a function `f : (Fin n → ℝ) → ℝ → ℝ` with respect to `x_i`. -/
noncomputable def spacePartial {n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  deriv (fun u : ℝ ↦ f (Function.update x i u) t) (x i)

/-- Definitional unfolding of `spacePartial`. -/
theorem spacePartial_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ) (i : Fin n)
    (x : Fin n → ℝ) (t : ℝ) :
    spacePartial f i x t = deriv (fun u : ℝ ↦ f (Function.update x i u) t) (x i) := (rfl)

private lemma patchSpace_eq_add_smul {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    Function.update x i u = x + (u - x i) • Pi.single i (1 : ℝ) := by
  classical
  ext i'
  by_cases hi : i' = i
  · subst hi; simp
  · simp [hi]

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) u := by
  have hfun : Function.update x i = fun v ↦ x + (v - x i) • Pi.single i (1 : ℝ) :=
    funext (patchSpace_eq_add_smul x i)
  rw [hfun]
  have h1 : HasDerivAt (fun v : ℝ ↦ v - x i) 1 u := (hasDerivAt_id u).sub_const (x i)
  simpa only [one_smul] using (h1.smul_const (Pi.single i (1 : ℝ))).const_add x

private lemma space_decomp {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
  classical
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private lemma jet_decomp {M n : ℕ} (v : Fin M → (Fin n → ℝ)) :
    v = ∑ k : Fin M, ∑ i : Fin n, v k i • basisJet k i := by
  ext k i
  simp only [Finset.sum_apply, Pi.smul_apply, basisJet_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k
    (fun k' _ hk' ↦ Finset.sum_eq_zero fun i' _ ↦ by simp [hk'.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  rw [Finset.sum_eq_single i
    (fun i' _ hi' ↦ by simp [hi'.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- A Fréchet derivative of `Function.uncurry F` at `(J, t)` determines `jetPartial F k i J t`
via evaluation on `(basisJet k i, 0)`. -/
theorem hasFDerivAt_jetPartial_eq {M n : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {D : (Fin M → Fin n → ℝ) × ℝ →L[ℝ] ℝ} {J : Fin M → (Fin n → ℝ)} {t : ℝ}
    (hF : HasFDerivAt (Function.uncurry F) D (J, t)) (k : Fin M) (i : Fin n) :
    jetPartial F k i J t = D (basisJet k i, 0) := by
  have hcomp : HasDerivAt (fun u : ℝ ↦ F (patchJet J k i u) t)
      (D (basisJet k i, 0)) (J k i) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (patchJet J k i u, t))
        (basisJet k i, (0 : ℝ)) (J k i) :=
      (hasDerivAt_patchJet J k i (J k i)).prodMk (hasDerivAt_const (J k i) t)
    have hF' : HasFDerivAt (Function.uncurry F) D (patchJet J k i (J k i), t) := by
      simpa [patchJet_self] using hF
    exact hF'.comp_hasDerivAt (J k i) h1
  rw [jetPartial_def]
  exact hcomp.deriv

/-- A Fréchet derivative of `Function.uncurry F` at `(J, t)` determines `timePartial F J t`
via evaluation on `(0, 1)`. -/
theorem hasFDerivAt_timePartial_eq {M n : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {D : (Fin M → Fin n → ℝ) × ℝ →L[ℝ] ℝ} {J : Fin M → (Fin n → ℝ)} {t : ℝ}
    (hF : HasFDerivAt (Function.uncurry F) D (J, t)) :
    timePartial F J t = D (0, 1) := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ F J s) (D (0, 1)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (J, s)) ((0 : Fin M → Fin n → ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t J).prodMk (hasDerivAt_id' t)
    exact hF.comp_hasDerivAt t h1
  rw [timePartial_def]
  exact hcomp.deriv

/-- Total time derivative chain rule for `s ↦ F (J s) s` when `F` is Fréchet differentiable at
`(J t, t)` and `J` is differentiable at `t`. -/
theorem hasDerivAt_jet_comp {M n : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {D : (Fin M → Fin n → ℝ) × ℝ →L[ℝ] ℝ} {J : ℝ → Fin M → (Fin n → ℝ)}
    {J' : Fin M → (Fin n → ℝ)} {t : ℝ}
    (hF : HasFDerivAt (Function.uncurry F) D (J t, t))
    (hJ : HasDerivAt J J' t) :
    HasDerivAt (fun s ↦ F (J s) s)
      (timePartial F (J t) t +
        ∑ k : Fin M, ∑ i : Fin n, jetPartial F k i (J t) t * J' k i) t := by
  have hc : HasDerivAt (fun s ↦ F (J s) s) (D (J', 1)) t :=
    hF.comp_hasDerivAt (f := fun s ↦ (J s, s)) t (hJ.prodMk (hasDerivAt_id' t))
  refine hc.congr_deriv ?_
  have hsplit : (J', (1 : ℝ)) = (0, 1) + ∑ k : Fin M, ∑ i : Fin n,
      J' k i • (basisJet k i, (0 : ℝ)) := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using jet_decomp J'
    · simp [Prod.snd_sum]
  rw [hsplit, map_add, map_sum, hasFDerivAt_timePartial_eq hF]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, hasFDerivAt_jetPartial_eq hF k i, mul_comm]

/-- A Fréchet derivative of `Function.uncurry f` at `(x, t)` determines `spacePartial f i x t`. -/
theorem hasFDerivAt_spacePartial_eq {n : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ}
    {D : (Fin n → ℝ) × ℝ →L[ℝ] ℝ} {x : Fin n → ℝ} {t : ℝ}
    (hf : HasFDerivAt (Function.uncurry f) D (x, t)) (i : Fin n) :
    spacePartial f i x t = D (Pi.single i (1 : ℝ), 0) := by
  have hcomp : HasDerivAt (fun u : ℝ ↦ f (Function.update x i u) t)
      (D (Pi.single i (1 : ℝ), 0)) (x i) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (Function.update x i u, t))
        (Pi.single i (1 : ℝ), (0 : ℝ)) (x i) :=
      (hasDerivAt_update x i (x i)).prodMk (hasDerivAt_const (x i) t)
    have hf' : HasFDerivAt (Function.uncurry f) D (Function.update x i (x i), t) := by
      simpa [Function.update_eq_self] using hf
    exact hf'.comp_hasDerivAt (x i) h1
  rw [spacePartial_def]
  exact hcomp.deriv

/-- Total time derivative chain rule for `s ↦ f (x s) s` on configuration space `Fin n → ℝ`. -/
theorem hasDerivAt_space_comp {n : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ}
    {D : (Fin n → ℝ) × ℝ →L[ℝ] ℝ} {x : ℝ → (Fin n → ℝ)} {x' : Fin n → ℝ} {t : ℝ}
    (hf : HasFDerivAt (Function.uncurry f) D (x t, t)) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ f (x s) s)
      (deriv (fun s ↦ f (x t) s) t + ∑ i : Fin n, spacePartial f i (x t) t * x' i) t := by
  have hc : HasDerivAt (fun s ↦ f (x s) s) (D (x', 1)) t :=
    hf.comp_hasDerivAt (f := fun s ↦ (x s, s)) t (hx.prodMk (hasDerivAt_id' t))
  have ht : deriv (fun s ↦ f (x t) s) t = D (0, 1) := by
    have hcomp : HasDerivAt (fun s ↦ f (x t) s) (D (0, 1)) t :=
      hf.comp_hasDerivAt t ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_id' t))
    exact hcomp.deriv
  refine hc.congr_deriv ?_
  have hsplit : (x', (1 : ℝ)) = (0, 1) + ∑ i : Fin n, x' i • (Pi.single i (1 : ℝ), (0 : ℝ)) := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using space_decomp x'
    · simp [Prod.snd_sum]
  rw [hsplit, map_add, map_sum, ht]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, hasFDerivAt_spacePartial_eq hf i, mul_comm]

/-- Helper: `ContDiffAt ℝ (k + m) f t` implies `ContDiffAt ℝ m (iteratedDeriv k f) t`. -/
theorem contDiffAt_iteratedDeriv_of_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k m : ℕ} {f : ℝ → F} {t : ℝ}
    (hf : ContDiffAt ℝ ((k + m : ℕ) : WithTop ℕ∞) f t) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t := by
  have hk : ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedFDeriv ℝ k f) t := by
    refine hf.iteratedFDeriv_right ?_
    exact_mod_cast (by omega : m + k ≤ k + m)
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) F).symm.toContinuousLinearEquiv
    ).toContinuousLinearMap.contDiff.contDiffAt.comp t hk

/-- Helper: `ContDiffAt ℝ (k + 1) f t` implies `DifferentiableAt ℝ (iteratedDeriv k f) t`. -/
theorem differentiableAt_iteratedDeriv_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {f : ℝ → F} {t : ℝ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f t) :
    DifferentiableAt ℝ (iteratedDeriv k f) t :=
  (contDiffAt_iteratedDeriv_of_add (k := k) (m := 1) hf).differentiableAt one_ne_zero

/-- Regularity helper: `s ↦ jetVec N x s` is `C^m` at `t` whenever `x` is `C^(N + m)` at `t`. -/
theorem contDiffAt_jetVec {N m : ℕ} {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : ContDiffAt ℝ ((N + m : ℕ) : WithTop ℕ∞) x t) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (jetVec N x) t := by
  refine contDiffAt_pi.2 fun k ↦ contDiffAt_pi.2 fun i ↦ ?_
  have hxi : ContDiffAt ℝ ((N + m : ℕ) : WithTop ℕ∞) (fun s ↦ x s i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp t hx
  have hle : (((k : ℕ) + m : ℕ) : WithTop ℕ∞) ≤ ((N + m : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ k.isLt) m
  exact (contDiffAt_iteratedDeriv_of_add (hxi.of_le hle)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ jetVec_apply N x s k i)

/-- Differentiability of `s ↦ jetVec N x s` with derivative `fun k i ↦ x_i^{(k+1)}(t)`
when `x` is `C^(N + 1)` at `t`. -/
theorem hasDerivAt_jetVec {N : ℕ} {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) x t) :
    HasDerivAt (jetVec N x)
      (fun k i ↦ iteratedDeriv ((k : ℕ) + 1) (fun s ↦ x s i) t) t := by
  refine hasDerivAt_pi.2 fun k ↦ hasDerivAt_pi.2 fun i ↦ ?_
  have hxi : ContDiffAt ℝ (((k : ℕ) + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ x s i) t := by
    have hcomp : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ x s i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp t hx
    exact hcomp.of_le (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ k.isLt) 1)
  have hdiff : DifferentiableAt ℝ (iteratedDeriv (k : ℕ) (fun s ↦ x s i)) t :=
    differentiableAt_iteratedDeriv_of_contDiffAt hxi
  simpa [iteratedDeriv_succ, jetVec_apply] using hdiff.hasDerivAt

/-- Regularity helper: `s ↦ jetTrunc N (jetVec N x s)` is `C^m` at `t` when `x` is
`C^(N + m)`. -/
theorem contDiffAt_jetTrunc_jetVec {N m : ℕ} {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : ContDiffAt ℝ ((N + m : ℕ) : WithTop ℕ∞) x t) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (fun s ↦ jetTrunc N (jetVec N x s)) t := by
  refine contDiffAt_pi.2 fun k ↦ ?_
  have heq : (fun s ↦ jetTrunc N (jetVec N x s) k) = fun s ↦ jetVec N x s k.castSucc := by
    funext s; ext i; simp [jetTrunc_apply]
  rw [heq]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ (Fin n → ℝ))
    k.castSucc).contDiff.contDiffAt.comp t (contDiffAt_jetVec hx))

/-- Differentiability of `s ↦ jetTrunc N (jetVec N x s)` when `x` is `C^(N + 1)` at `t`. -/
theorem hasDerivAt_jetTrunc_jetVec {N : ℕ} {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) x t) :
    HasDerivAt (fun s ↦ jetTrunc N (jetVec N x s))
      (fun k i ↦ iteratedDeriv ((k : ℕ) + 1) (fun s ↦ x s i) t) t := by
  refine hasDerivAt_pi.2 fun k ↦ ?_
  have heq : (fun s ↦ jetTrunc N (jetVec N x s) k) = fun s ↦ jetVec N x s k.castSucc := by
    funext s; ext i; simp [jetTrunc_apply]
  rw [heq]
  exact hasDerivAt_pi.1 (hasDerivAt_jetVec hx) k.castSucc

/-- Regularity of `Function.uncurry (jetPartial F k i)` when `Function.uncurry F` is
`C^(m + 1)` at `(J, t)`. -/
theorem contDiffAt_jetPartial {M n m : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {J : Fin M → (Fin n → ℝ)} {t : ℝ}
    (hF : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) (J, t))
    (k : Fin M) (i : Fin n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (jetPartial F k i)) (J, t) := by
  have h1 : ContDiffAt ℝ (m : WithTop ℕ∞) (fderiv ℝ (Function.uncurry F)) (J, t) :=
    hF.fderiv_right (m := (m : WithTop ℕ∞)) (by exact_mod_cast (by omega : m + 1 ≤ m + 1))
  have hclm : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin M → Fin n → ℝ) × ℝ ↦ fderiv ℝ (Function.uncurry F) p (basisJet k i, 0))
      (J, t) :=
    h1.clm_apply contDiffAt_const
  refine hclm.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p in 𝓝 (J, t),
      DifferentiableAt ℝ (Function.uncurry F) p :=
    (hF.eventually (by simp)).mono fun p hp ↦
      (hp.of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))).differentiableAt one_ne_zero
  filter_upwards [hev] with p hp
  rcases p with ⟨J', t'⟩
  exact hasFDerivAt_jetPartial_eq hp.hasFDerivAt k i

/-- Regularity of `Function.uncurry (timePartial F)` when `Function.uncurry F` is
`C^(m + 1)` at `(J, t)`. -/
theorem contDiffAt_timePartial {M n m : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ}
    {J : Fin M → (Fin n → ℝ)} {t : ℝ}
    (hF : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry F) (J, t)) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (timePartial F)) (J, t) := by
  have h1 : ContDiffAt ℝ (m : WithTop ℕ∞) (fderiv ℝ (Function.uncurry F)) (J, t) :=
    hF.fderiv_right (m := (m : WithTop ℕ∞)) (by exact_mod_cast (by omega : m + 1 ≤ m + 1))
  have hclm : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin M → Fin n → ℝ) × ℝ ↦ fderiv ℝ (Function.uncurry F) p (0, 1)) (J, t) :=
    h1.clm_apply contDiffAt_const
  refine hclm.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p in 𝓝 (J, t),
      DifferentiableAt ℝ (Function.uncurry F) p :=
    (hF.eventually (by simp)).mono fun p hp ↦
      (hp.of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))).differentiableAt one_ne_zero
  filter_upwards [hev] with p hp
  rcases p with ⟨J', t'⟩
  exact hasFDerivAt_timePartial_eq hp.hasFDerivAt

end Jets

/-! ### 3. Higher-Order and Second-Order Euler–Lagrange Operators -/

section EulerLagrange

/-- The $N$-th order Euler–Lagrange expression for `L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ`
along `x : ℝ → (Fin n → ℝ)` at time `t` and coordinate index `i : Fin n`:
`∑ k = 0..N, (-1)^k d^k/dt^k (∂L / ∂x_i^{(k)})`. -/
noncomputable def eulerLagrangeHigh (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) *
    iteratedDeriv (k : ℕ) (fun s ↦ jetPartial L k i (jetVec N x s) s) t

/-- Definitional unfolding of `eulerLagrangeHigh`. -/
theorem eulerLagrangeHigh_def (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) :
    eulerLagrangeHigh N L x t i = ∑ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) *
      iteratedDeriv (k : ℕ) (fun s ↦ jetPartial L k i (jetVec N x s) s) t := (rfl)

/-- The explicit second-order Euler–Lagrange expression (`N = 2`):
`∂L/∂x_i - d/dt (∂L/∂x'_i) + d²/dt² (∂L/∂x''_i)`. -/
noncomputable def eulerLagrange2 {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) : ℝ :=
  jetPartial L 0 i (jetVec 2 x t) t -
    deriv (fun s ↦ jetPartial L 1 i (jetVec 2 x s) s) t +
    iteratedDeriv 2 (fun s ↦ jetPartial L 2 i (jetVec 2 x s) s) t

/-- Definitional unfolding of `eulerLagrange2`. -/
theorem eulerLagrange2_def {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) :
    eulerLagrange2 L x t i =
      jetPartial L 0 i (jetVec 2 x t) t -
        deriv (fun s ↦ jetPartial L 1 i (jetVec 2 x s) s) t +
        iteratedDeriv 2 (fun s ↦ jetPartial L 2 i (jetVec 2 x s) s) t := (rfl)

/-- The second-order Euler–Lagrange expression equals `eulerLagrangeHigh 2`. -/
theorem eulerLagrange2_eq_high {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ) (x : ℝ → (Fin n → ℝ)) (t : ℝ) (i : Fin n) :
    eulerLagrange2 L x t i = eulerLagrangeHigh 2 L x t i := by
  rw [eulerLagrange2_def, eulerLagrangeHigh_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_succ,
    iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Predicate stating that `x : ℝ → (Fin n → ℝ)` is a sufficiently regular solution of the $N$-th
order Euler–Lagrange equations for `L` on `I ⊆ ℝ`. -/
def IsEulerLagrangeOn (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  (∀ t ∈ I, ContDiffAt ℝ ((max 1 (2 * N) : ℕ) : WithTop ℕ∞) x t) ∧
    ∀ t ∈ I, ∀ i : Fin n, eulerLagrangeHigh N L x t i = 0

/-- Characterization of `IsEulerLagrangeOn`. -/
@[simp]
theorem isEulerLagrangeOn_iff (N : ℕ) {n : ℕ}
    (L : (Fin (N + 1) → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) :
    IsEulerLagrangeOn N L I x ↔
      (∀ t ∈ I, ContDiffAt ℝ ((max 1 (2 * N) : ℕ) : WithTop ℕ∞) x t) ∧
        ∀ t ∈ I, ∀ i : Fin n, eulerLagrangeHigh N L x t i = 0 := Iff.rfl

/-- Predicate stating that `x : ℝ → (Fin n → ℝ)` is a `C^4` solution of the second-order
Euler–Lagrange equations for `L` on `I ⊆ ℝ`. -/
def IsEulerLagrange2On {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  (∀ t ∈ I, ContDiffAt ℝ 4 x t) ∧ ∀ t ∈ I, ∀ i : Fin n, eulerLagrange2 L x t i = 0

/-- Equivalence between `IsEulerLagrange2On` and `IsEulerLagrangeOn 2`. -/
@[simp]
theorem isEulerLagrange2On_iff_high {n : ℕ}
    (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ) (I : Set ℝ) (x : ℝ → (Fin n → ℝ)) :
    IsEulerLagrange2On L I x ↔ IsEulerLagrangeOn 2 L I x := by
  simp [IsEulerLagrange2On, isEulerLagrangeOn_iff, eulerLagrange2_eq_high]

end EulerLagrange

/-! ### 4. One-Dimensional and Two-Dimensional Coordinate Bridges -/

section CoordBridges

/-- Lift a scalar trajectory `x : ℝ → ℝ` to configuration space `Fin 1 → ℝ`. -/
def curve1D (x : ℝ → ℝ) (t : ℝ) : Fin 1 → ℝ := fun _ ↦ x t

/-- Definitional unfolding of `curve1D`. -/
theorem curve1D_def (x : ℝ → ℝ) : curve1D x = fun t _ ↦ x t := (rfl)

/-- Pointwise evaluation of `curve1D`. -/
@[simp]
theorem curve1D_apply (x : ℝ → ℝ) (t : ℝ) (i : Fin 1) : curve1D x t i = x t := (rfl)

/-- Regularity bridge for `curve1D`. -/
theorem contDiffAt_curve1D {m : WithTop ℕ∞} {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ m x t) :
    ContDiffAt ℝ m (curve1D x) t := by
  rw [curve1D_def]
  exact contDiffAt_pi.2 fun _ ↦ hx

/-- Pair two scalar trajectories `x, y : ℝ → ℝ` into configuration space `Fin 2 → ℝ`. -/
def curve2D (x y : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ := ![x t, y t]

/-- Definitional unfolding of `curve2D`. -/
theorem curve2D_def (x y : ℝ → ℝ) : curve2D x y = fun t ↦ ![x t, y t] := (rfl)

/-- Zero-th component evaluation of `curve2D`. -/
@[simp]
theorem curve2D_apply_zero (x y : ℝ → ℝ) (t : ℝ) : curve2D x y t 0 = x t := (rfl)

/-- First component evaluation of `curve2D`. -/
@[simp]
theorem curve2D_apply_one (x y : ℝ → ℝ) (t : ℝ) : curve2D x y t 1 = y t := (rfl)

/-- Regularity bridge for `curve2D`. -/
theorem contDiffAt_curve2D {m : WithTop ℕ∞} {x y : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ m x t) (hy : ContDiffAt ℝ m y t) :
    ContDiffAt ℝ m (curve2D x y) t := by
  rw [curve2D_def]
  refine contDiffAt_pi.2 fun i ↦ ?_
  fin_cases i
  · simpa using hx
  · simpa using hy

end CoordBridges

end Papers.arxiv_2112_13440
