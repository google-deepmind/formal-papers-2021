module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Paulusch, Sebastian Schlütter,
   "Taylor Expansion of homogeneous functions", arXiv:2107.06526 (v4),
   https://arxiv.org/abs/2107.06526. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Order Differentials, Taylor Polynomials, and Positive Homogeneity

This module defines the basic objects used in Joachim Paulusch and Sebastian Schlütter,
"Taylor Expansion of homogeneous functions" (`arXiv:2107.06526v4`):

* `Papers.arxiv_2107_06526.directionalDiff`: the `m`-th directional differential
  `d^m f(x; t) = D^m f(x)(t, ..., t)`, together with its coordinate expansion in the standard
  orthonormal basis of `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2107_06526.partialIteratedDeriv`: the `m`-th iterated partial derivative
  `D_{k_1 ... k_m} f(x)` along standard basis vectors of `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2107_06526.taylorPoly`: the `m`-th order Taylor polynomial
  `T^{(m)} f(a; b - a) = f(a) + ∑_{k=1}^m (1 / k!) d^k f(a; b - a)`, along with its indexed
  sum form from `k = 0` to `m` and its identification with the one-dimensional Taylor polynomial
  along the affine line `s ↦ a + s • (b - a)`.
* `Papers.arxiv_2107_06526.PosHomogeneousOn`: positive homogeneity of integer degree `d` on a
  domain `U`, i.e. `f (r • x) = r ^ d * f x` for all `x ∈ U` and `r > 0` with `r • x ∈ U`.

## Main declarations

* `Papers.arxiv_2107_06526.directionalDiff`
* `Papers.arxiv_2107_06526.partialIteratedDeriv`
* `Papers.arxiv_2107_06526.directionalDiff_eq_sum_partialIteratedDeriv`
* `Papers.arxiv_2107_06526.taylorPoly`
* `Papers.arxiv_2107_06526.taylorPoly_eq_sum_range`
* `Papers.arxiv_2107_06526.taylorPoly_eq_taylorWithinEval`
* `Papers.arxiv_2107_06526.PosHomogeneousOn`
* `Papers.arxiv_2107_06526.PosHomogeneousOn.pow`

## Source correspondence

* `main.tex` (arXiv:2107.06526v4), displays (1)–(2) and Footnote 1.
-/

public section

open scoped Nat Topology

namespace Papers.arxiv_2107_06526

section DirectionalDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `m`-th directional differential `d^m f(x; t) = D^m f(x)(t, ..., t)` of a scalar function
`f : E → ℝ` at `x` in direction `t`. -/
@[expose] noncomputable def directionalDiff (m : ℕ) (f : E → ℝ) (x t : E) : ℝ :=
  iteratedFDeriv ℝ m f x fun _ : Fin m ↦ t

theorem directionalDiff_def (m : ℕ) (f : E → ℝ) (x t : E) :
    directionalDiff m f x t = iteratedFDeriv ℝ m f x fun _ : Fin m ↦ t :=
  rfl

@[simp]
theorem directionalDiff_zero (f : E → ℝ) (x t : E) :
    directionalDiff 0 f x t = f x :=
  iteratedFDeriv_zero_apply _

@[simp]
theorem directionalDiff_one (f : E → ℝ) (x t : E) :
    directionalDiff 1 f x t = fderiv ℝ f x t := by
  simp [directionalDiff, iteratedFDeriv_one_apply]

@[simp]
theorem directionalDiff_zero_dir {m : ℕ} (hm : 0 < m) (f : E → ℝ) (x : E) :
    directionalDiff m f x 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [directionalDiff_def]
  exact (iteratedFDeriv ℝ (k + 1) f x).map_coord_zero (0 : Fin (k + 1)) rfl

/-- The `m`-th iterated partial derivative `D_{k_1 ... k_m} f(x)` of
`f : EuclideanSpace ℝ (Fin n) → ℝ` along the standard orthonormal basis vectors indexed by
`k : Fin m → Fin n`. -/
@[expose] noncomputable def partialIteratedDeriv {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m → Fin n) : ℝ :=
  iteratedFDeriv ℝ m f x fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ (k i)

theorem partialIteratedDeriv_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m → Fin n) :
    partialIteratedDeriv f x k =
      iteratedFDeriv ℝ m f x fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ (k i) :=
  rfl

/-- Coordinate expansion of the `m`-th directional differential on `EuclideanSpace ℝ (Fin n)`
in the standard basis: `d^m f(x; t) = ∑_{k : Fin m → Fin n} D_k f(x) ∏_i t_{k_i}`. -/
theorem directionalDiff_eq_sum_partialIteratedDeriv {n : ℕ} (m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x t : EuclideanSpace ℝ (Fin n)) :
    directionalDiff m f x t =
      ∑ k : Fin m → Fin n, partialIteratedDeriv f x k * ∏ i : Fin m, t (k i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have ht : t = ∑ j : Fin n, t j • b j := by
    simpa [b, EuclideanSpace.basisFun_repr] using (b.sum_repr t).symm
  rw [directionalDiff_def]
  conv_lhs => rw [ht]
  rw [(iteratedFDeriv ℝ m f x).map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(iteratedFDeriv ℝ m f x).map_smul_univ, smul_eq_mul, mul_comm, partialIteratedDeriv_def]

end DirectionalDiff

section TaylorPoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `m`-th order Taylor polynomial
`T^{(m)} f(a; b - a) = f(a) + ∑_{k=1}^m (1 / k!) d^k f(a; b - a)` for `f(b)` expanded at `a`. -/
@[expose] noncomputable def taylorPoly (m : ℕ) (f : E → ℝ) (a b : E) : ℝ :=
  f a + ∑ k ∈ Finset.Icc 1 m, (k ! : ℝ)⁻¹ * directionalDiff k f a (b - a)

theorem taylorPoly_def (m : ℕ) (f : E → ℝ) (a b : E) :
    taylorPoly m f a b =
      f a + ∑ k ∈ Finset.Icc 1 m, (k ! : ℝ)⁻¹ * directionalDiff k f a (b - a) :=
  rfl

@[simp]
theorem taylorPoly_zero (f : E → ℝ) (a b : E) :
    taylorPoly 0 f a b = f a := by
  simp [taylorPoly]

/-- Writing the `m`-th order Taylor polynomial as a single sum over `k ∈ Finset.range (m + 1)`. -/
theorem taylorPoly_eq_sum_range (m : ℕ) (f : E → ℝ) (a b : E) :
    taylorPoly m f a b =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ * directionalDiff k f a (b - a) := by
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [taylorPoly_def, hrange, Finset.sum_insert (by simp), Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, directionalDiff_zero]

@[simp]
theorem taylorPoly_succ (m : ℕ) (f : E → ℝ) (a b : E) :
    taylorPoly (m + 1) f a b =
      taylorPoly m f a b + ((m + 1)! : ℝ)⁻¹ * directionalDiff (m + 1) f a (b - a) := by
  simp [taylorPoly_eq_sum_range, Finset.sum_range_succ]

@[simp]
theorem taylorPoly_self (m : ℕ) (f : E → ℝ) (a : E) :
    taylorPoly m f a a = f a := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

private lemma iteratedDeriv_line_zero :
    ∀ (k : ℕ) {g : E → ℝ} {x v : E}, ContDiffAt ℝ k g x →
      iteratedDeriv k (fun s : ℝ ↦ g (x + s • v)) 0 = iteratedFDeriv ℝ k g x fun _ : Fin k ↦ v
  | 0, g, x, v, _ => by
    simp [iteratedDeriv_zero]
  | k + 1, g, x, v, hg => by
    have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
      (hg.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have hcont : Filter.Tendsto (fun s : ℝ ↦ x + s • v) (𝓝 0) (𝓝 x) := by
      have h1 : ContinuousAt (fun s : ℝ ↦ x + s • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul (continuousAt_const (y := v)))
      simpa using h1.tendsto
    have hderiv_ev : deriv (fun s : ℝ ↦ g (x + s • v)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ fderiv ℝ g (x + s • v) v := by
      filter_upwards [hcont.eventually hdiff] with s hs
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add x
      exact (hs.hasFDerivAt.comp_hasDerivAt s hline).deriv
    have hfd : ContDiffAt ℝ k (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
    have hfg : ContDiffAt ℝ k (fun y : E ↦ fderiv ℝ g y v) x :=
      hfd.clm_apply contDiffAt_const
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k, iteratedDeriv_line_zero k hfg,
      iteratedFDeriv_succ_apply_right]
    have happ : (fun y : E ↦ fderiv ℝ g y v) =
        (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ g := rfl
    rw [happ, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hfd le_rfl]
    rfl

/-- Identification of `taylorPoly m f a b` with the one-dimensional Taylor polynomial
`taylorWithinEval (fun s : ℝ ↦ f (a + s • (b - a))) m Set.univ 0 1` when `f` is `C^m` on an
open set containing `a`. -/
theorem taylorPoly_eq_taylorWithinEval {U : Set E} (hU : IsOpen U) {m : ℕ} {f : E → ℝ}
    (hf : ContDiffOn ℝ m f U) {a : E} (ha : a ∈ U) (b : E) :
    taylorPoly m f a b =
      taylorWithinEval (fun s : ℝ ↦ f (a + s • (b - a))) m Set.univ 0 1 := by
  rw [taylorPoly_eq_sum_range, taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfa : ContDiffAt ℝ k f a := (hf.contDiffAt (hU.mem_nhds ha)).of_le (by exact_mod_cast hk_le)
  rw [iteratedDerivWithin_univ, iteratedDeriv_line_zero k hfa, directionalDiff_def]
  simp [smul_eq_mul]

end TaylorPoly

section PosHomogeneous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is positively homogeneous of degree `d : ℕ` on `U : Set E` if
`f (r • x) = r ^ d * f x` for every `x ∈ U` and every `r > 0` such that `r • x ∈ U`. -/
def PosHomogeneousOn (d : ℕ) (f : E → ℝ) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ r : ℝ, 0 < r → r • x ∈ U → f (r • x) = r ^ d * f x

theorem posHomogeneousOn_iff (d : ℕ) (f : E → ℝ) (U : Set E) :
    PosHomogeneousOn d f U ↔
      ∀ x ∈ U, ∀ r : ℝ, 0 < r → r • x ∈ U → f (r • x) = r ^ d * f x :=
  Iff.rfl

/-- If `f` is positively homogeneous of degree `1` on `U`, then `x ↦ f x ^ m` is positively
homogeneous of degree `m` on `U`. -/
theorem PosHomogeneousOn.pow {f : E → ℝ} {U : Set E} (hf : PosHomogeneousOn 1 f U) (m : ℕ) :
    PosHomogeneousOn m (fun x ↦ f x ^ m) U := by
  intro x hx r hr hrx
  dsimp only
  rw [hf x hx r hr hrx, pow_one, mul_pow]

end PosHomogeneous

end Papers.arxiv_2107_06526
