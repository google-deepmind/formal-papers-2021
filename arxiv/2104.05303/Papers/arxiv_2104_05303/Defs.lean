module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinchin Drema, Nipen Saikia, "Arithmetic
   Properties For $(r,s)$-Regular Partition Functions With Distinct Parts", arXiv:2104.05303 (v2),
   https://arxiv.org/abs/2104.05303. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Generating Series, Theta Functions, and Congruences for $(r, s)$-Regular Distinct Partitions

Foundational definitions, formal power series generating-function identities, Ramanujan
theta-function specializations, and coefficientwise congruence algebra in Lean with standard axioms
for Rinchin Drema and Nipen Saikia, *"Arithmetic Properties For $(r,s)$-Regular Partition Functions
With Distinct Parts"* (`arXiv:2104.05303v2`).

## Main declarations

* `Papers.arxiv_2104_05303.eulerProd`: dilated Euler infinite products
  $f_k = (X^k; X^k)_\infty \in R\llbracket X \rrbracket$, together with unit/`Ring.inverse`
  transfer helpers (`map_ringInverse_of_isUnit`, `ringInverse_mul_rev`, `ringInverse_pow`,
  `isUnit_prod`), ring-homomorphism, dilation, infinite-product, dissection, and sign-rescaling
  (`X ↦ -X`) laws.
* `Papers.arxiv_2104_05303.lRegularPartitions`, `Papers.arxiv_2104_05303.lRegularCount`,
  `Papers.arxiv_2104_05303.lRegularSeries`: $\ell$-regular partitions $b_\ell(n)$ and their
  generating function $f_\ell / f_1$.
* `Papers.arxiv_2104_05303.regDistinctPartitions`, `Papers.arxiv_2104_05303.regDistinctCount`,
  `Papers.arxiv_2104_05303.regDistinctSeries`: $(r, s)$-regular partitions into distinct parts
  $a_{r, s}(n)$, decidability of generalized pentagonal numbers, benchmarks $a_{2, 5}(8) = 1$ and
  $a_{2, 5}(13) = 2$, the coprime generating-function identity, and specializations to
  $(r, s) \in \{(2, 5), (2, 7), (4, 5), (4, 9)\}$.
* `Papers.arxiv_2104_05303.ramanujanTheta`: Ramanujan's general bilateral theta series $f(a, b)$,
  Jacobi triple product representation, specializations to $\varphi(X)$, $\psi(X)$, and $f(-X)$,
  and explicit counterexamples witnessing the one-sided summation typos in Section 2.
* `Papers.arxiv_2104_05303.SeriesModEq`: coefficientwise congruence of integral formal power
  series modulo $m$, bridges to $(\mathbb{Z}/m\mathbb{Z})\llbracket X \rrbracket$, modulus doubling,
  and the Frobenius congruence $f_t^{2m} \equiv f_{2t}^m \pmod{2}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.05303v2`, Sections 1–2):

* Section 1 (`\eqref{pngeni}`, `\eqref{9}`, definition of $f_k$):
  `eulerProd`, `eulerProd_eq_tprod`, `partitionSeries_mul_eulerProd_one`,
  `partitionSeries_eq_ringInverse_eulerProd_one`.
* Section 1 (`\eqref{lregularintro}`, lines 87–89):
  `lRegularPartitions`, `lRegularCount`, `lRegularSeries`, `lRegularSeries_mul_eulerProd_one`,
  `lRegularSeries_eq_eulerProd`.
* Section 1 (`\eqref{eq1}`, lines 92–95) and Section 3–6 specializations (`\eqref{s1}`,
  `\eqref{s20}`, `\eqref{s29}`, `\eqref{s36}`):
  `regDistinctPartitions`, `regDistinctCount`, `regDistinctSeries`,
  `regDistinctCount_two_five_thirteen`, `regDistinctCount_two_five_eight`,
  `hasProd_regDistinctSeries`, `regDistinctSeries_mul_tprod_eq_tprod`,
  `regDistinctSeries_eq_tprod_mul_inverse`, `regDistinctSeries_mul_eulerProd`,
  `regDistinctSeries_eq_eulerProd`, `regDistinctSeries_two_five`, `regDistinctSeries_two_seven`,
  `regDistinctSeries_four_five`, `regDistinctSeries_four_nine`.
* Section 2 (`\eqref{eq2}`, `\eqref{e0}`, `\eqref{l1}`, `\eqref{l2}`, `\eqref{h20}`):
  `ramanujanTheta`, `hasSum_ramanujanTheta`, `ramanujanTheta_eq_tsum`, `ramanujanTheta_eq_tprod`,
  `ramanujanPhi_eq_ramanujanTheta`, `ramanujanPhi_eq_eulerProd`, `ramanujanPsi_eq_ramanujanTheta`,
  `ramanujanPsi_eq_eulerProd`, `signedTriangularSeries_eq_eulerProd`,
  `eulerProd_one_eq_ramanujanTheta`, `hasSum_eulerProd_one`.
* Section 2 (`\eqref{y7}`, lines 286–289):
  `SeriesModEq`, `seriesModEq_iff_map_zmod`, `seriesModEq_two_mul_of_mod_two`,
  `sq_eq_expand_two_zmod_two`, `eulerProd_zmod_two_sq`, `eulerProd_zmod_two_pow_two_mul`,
  `eulerProd_pow_two_mul_mod_two`.

## Formalization Notes

In `arXiv:2104.05303v2`, Section 2 (Preliminaries) contains two typographical lower-summation-limit
omissions in displayed theta-series identities (where $\sum_{n=0}^\infty$ is written instead of the
bilateral sum $\sum_{n=-\infty}^\infty$):

1. In equation (2.2) (`\eqref{e0}`, line 219), $\phi(q) := f(q, q)$ is written as
   $\sum_{n=0}^\infty q^{n^2}$. Since $f(q, q) = \sum_{n=-\infty}^\infty q^{n^2}$, the $[q^1]$
   coefficient of $f(q, q)$ is $2$ whereas the $[q^1]$ coefficient of $\sum_{n=0}^\infty q^{n^2}$ is
   $1$; see `oneSidedPhiSeries`, `hasSum_oneSidedPhiSeries`, `errata_eq_2_2_one_sided_ne`, and
   `errata_eq_2_2_tsum_ne`.
2. In equation (2.4) (`\eqref{l2}`, line 227), $f(-q) := f(-q, -q^2) = (q; q)_\infty = f_1$ is
   written as $\sum_{n=0}^\infty (-1)^n q^{n(3n-1)/2}$. By Euler's pentagonal number theorem, the
   summation runs over all $n \in \mathbb{Z}$; at $q^2$ ($n = -1$, $(-1)(-4)/2 = 2$), $[q^2] f_1 =
   -1$ whereas $\sum_{n=0}^\infty (-1)^n q^{n(3n-1)/2}$ has $[q^2]$ coefficient $0$; see
   `oneSidedPentagonalSeries`, `hasSum_oneSidedPentagonalSeries`, `errata_eq_2_4_one_sided_ne`, and
   `errata_eq_2_4_tsum_ne`. Correspondingly, in Theorem 1.1 (`\eqref{e2}`) and Theorem 1.7
   (`\eqref{i5}`), "pentagonal number" refers to generalized pentagonal numbers $k(3k-1)/2$ with
   $k \in \mathbb{Z}$, witnessed at $n = 2$ where $a_{2,5}(8) = 1$
   (`two_mem_range_pentagonal_and_not_nat`).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2104_05303

/-! ### 1. Unit-Inverse Helpers and Dilated Euler Products $f_k = (X^k; X^k)_\infty$ -/

section UnitInverse

/-- If `x` is a unit in a commutative ring and `x * y = 1`, then `y = Ring.inverse x`. -/
theorem eq_ringInverse_of_mul_eq_one {M : Type*} [CommRing M] {x y : M}
    (hx : IsUnit x) (h : x * y = 1) : y = Ring.inverse x := by
  calc y = Ring.inverse x * x * y := by rw [Ring.inverse_mul_cancel x hx, one_mul]
    _ = Ring.inverse x * (x * y) := by ring
    _ = Ring.inverse x := by rw [h, mul_one]

/-- If `b` is a unit in a commutative ring and `a * b = c`, then `a = c * Ring.inverse b`. -/
theorem eq_mul_ringInverse_of_mul_eq {M : Type*} [CommRing M] {a b c : M}
    (hb : IsUnit b) (h : a * b = c) : a = c * Ring.inverse b := by
  calc a = a * (b * Ring.inverse b) := by rw [Ring.mul_inverse_cancel b hb, mul_one]
    _ = a * b * Ring.inverse b := by ring
    _ = c * Ring.inverse b := by rw [h]

private theorem isUnit_ringInverse {M : Type*} [CommRing M] {u : M} (hu : IsUnit u) :
    IsUnit (Ring.inverse u) :=
  IsUnit.of_mul_eq_one u (Ring.inverse_mul_cancel u hu)

/-- Double `Ring.inverse` of a unit recovers the unit. -/
theorem ringInverse_ringInverse {M : Type*} [CommRing M] {u : M} (hu : IsUnit u) :
    Ring.inverse (Ring.inverse u) = u :=
  (eq_ringInverse_of_mul_eq_one (isUnit_ringInverse hu) (Ring.inverse_mul_cancel u hu)).symm

/-- Multiplicativity of `Ring.inverse` on units in a commutative ring. -/
theorem ringInverse_mul {M : Type*} [CommRing M] {a b : M} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  symm; refine eq_ringInverse_of_mul_eq_one (ha.mul hb) ?_
  calc a * b * (Ring.inverse a * Ring.inverse b)
      = a * Ring.inverse a * (b * Ring.inverse b) := by ring
    _ = 1 := by rw [Ring.mul_inverse_cancel a ha, Ring.mul_inverse_cancel b hb, one_mul]

/-- Reversed multiplicativity of `Ring.inverse` on units in a commutative ring. -/
theorem ringInverse_mul_rev {M : Type*} [CommRing M] {a b : M} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  rw [ringInverse_mul ha hb, mul_comm]

/-- Power compatibility of `Ring.inverse` on a unit in a commutative ring. -/
theorem ringInverse_pow {M : Type*} [CommRing M] {u : M} (hu : IsUnit u) (m : ℕ) :
    Ring.inverse (u ^ m) = Ring.inverse u ^ m := by
  symm; refine eq_ringInverse_of_mul_eq_one (hu.pow m) ?_
  rw [← mul_pow, Ring.mul_inverse_cancel u hu, one_pow]

/-- Finite products of units in a commutative ring are units. -/
theorem isUnit_prod {ι M : Type*} [CommRing M] {s : Finset ι} {f : ι → M}
    (hf : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `Ring.inverse` distributes over finite products of units in a commutative ring. -/
theorem ringInverse_prod {ι M : Type*} [CommRing M] {s : Finset ι} {f : ι → M}
    (hf : ∀ i ∈ s, IsUnit (f i)) :
    Ring.inverse (∏ i ∈ s, f i) = ∏ i ∈ s, Ring.inverse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_u : IsUnit (f a) := hf a (Finset.mem_insert_self a t)
    have ht_u : ∀ i ∈ t, IsUnit (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ringInverse_mul ha_u (isUnit_prod ht_u), ih ht_u]

/-- Any ring homomorphism between commutative rings commutes with `Ring.inverse` on units. -/
theorem ringHom_map_ringInverse_of_isUnit {M N : Type*} [CommRing M] [CommRing N]
    (ψ : M →+* N) {u : M} (hu : IsUnit u) :
    ψ (Ring.inverse u) = Ring.inverse (ψ u) :=
  eq_ringInverse_of_mul_eq_one (ψ.isUnit_map hu)
    (by rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one])

/-- Coefficientwise ring homomorphisms `PowerSeries.map φ` commute with `Ring.inverse` on units. -/
theorem map_ringInverse_of_isUnit {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {u : R⟦X⟧} (hu : IsUnit u) :
    PowerSeries.map φ (Ring.inverse u) = Ring.inverse (PowerSeries.map φ u) :=
  ringHom_map_ringInverse_of_isUnit (PowerSeries.map φ) hu

/-- Dilation `PowerSeries.expand` commutes with `Ring.inverse` on units. -/
theorem expand_ringInverse_of_isUnit {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    {u : R⟦X⟧} (hu : IsUnit u) :
    PowerSeries.expand m hm (Ring.inverse u) = Ring.inverse (PowerSeries.expand m hm u) :=
  ringHom_map_ringInverse_of_isUnit (PowerSeries.expand m hm).toRingHom hu

/-- Variable rescaling `PowerSeries.rescale` commutes with `Ring.inverse` on units. -/
theorem rescale_ringInverse_of_isUnit {R : Type*} [CommRing R] (a : R)
    {u : R⟦X⟧} (hu : IsUnit u) :
    PowerSeries.rescale a (Ring.inverse u) = Ring.inverse (PowerSeries.rescale a u) :=
  ringHom_map_ringInverse_of_isUnit (PowerSeries.rescale a) hu

end UnitInverse

section EulerProd

/-- The dilated Euler formal power series $f_k = (X^k; X^k)_\infty = \prod_{n=1}^\infty (1 -
X^{kn})$ in $R\llbracket X \rrbracket$ for $k \ge 1$, extended by $0$ at $k = 0$. -/
noncomputable def eulerProd (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  if hk : k = 0 then 0 else PowerSeries.expand k hk (PowerSeries.pentagonalSeries R)

/-- Definitional unfolding of `eulerProd`. -/
theorem eulerProd_def (R : Type*) [CommRing R] (k : ℕ) :
    eulerProd R k =
      if hk : k = 0 then 0 else PowerSeries.expand k hk (PowerSeries.pentagonalSeries R) := by
  rfl

/-- At index `0`, `eulerProd R 0` vanishes by convention. -/
@[simp] theorem eulerProd_zero (R : Type*) [CommRing R] : eulerProd R 0 = 0 := by
  simp [eulerProd_def]

/-- For `k ≠ 0`, `eulerProd R k` is `PowerSeries.expand k` of `PowerSeries.pentagonalSeries R`. -/
theorem eulerProd_of_ne_zero (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    eulerProd R k = PowerSeries.expand k hk (PowerSeries.pentagonalSeries R) := by
  simp [eulerProd_def, hk]

/-- At index `1`, `eulerProd R 1` is Euler's pentagonal power series `(X; X)_∞`. -/
@[simp] theorem eulerProd_one (R : Type*) [CommRing R] :
    eulerProd R 1 = PowerSeries.pentagonalSeries R := by
  rw [eulerProd_of_ne_zero R one_ne_zero, PowerSeries.expand_one_apply]

/-- For every `k ≠ 0`, the constant coefficient of `eulerProd R k` is `1`. -/
@[simp] theorem constantCoeff_eulerProd (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.constantCoeff (eulerProd R k) = 1 := by
  rw [eulerProd_of_ne_zero R hk, PowerSeries.constantCoeff_expand,
    PowerSeries.constantCoeff_pentagonalSeries]

/-- For every `k ≠ 0`, `eulerProd R k` is a unit in `R⟦X⟧`. -/
theorem isUnit_eulerProd (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (eulerProd R k) := by
  rw [eulerProd_of_ne_zero R hk]; exact PowerSeries.isUnit_expand_pentagonalSeries R hk

/-- Right multiplicative inverse cancellation for `eulerProd R k` when `k ≠ 0`. -/
@[simp] theorem eulerProd_mul_ringInverse (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    eulerProd R k * Ring.inverse (eulerProd R k) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_eulerProd R hk)

/-- Left multiplicative inverse cancellation for `eulerProd R k` when `k ≠ 0`. -/
@[simp] theorem ringInverse_mul_eulerProd (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    Ring.inverse (eulerProd R k) * eulerProd R k = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_eulerProd R hk)

/-- For every `k ≠ 0`, `Ring.inverse (eulerProd R k)` is a unit in `R⟦X⟧`. -/
theorem isUnit_ringInverse_eulerProd (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (Ring.inverse (eulerProd R k)) :=
  isUnit_ringInverse (isUnit_eulerProd R hk)

/-- Coefficient of `X ^ (k * n)` in `eulerProd R k` for `k ≠ 0`. -/
theorem coeff_eulerProd_mul (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    PowerSeries.coeff (k * n) (eulerProd R k) =
      PowerSeries.coeff n (PowerSeries.pentagonalSeries R) := by
  rw [eulerProd_of_ne_zero R hk, PowerSeries.coeff_expand_mul]

/-- Coefficients of `eulerProd R k` at indices not divisible by `k` vanish. -/
theorem coeff_eulerProd_of_not_dvd (R : Type*) [CommRing R] {k n : ℕ}
    (hk : k ≠ 0) (h : ¬ k ∣ n) : PowerSeries.coeff n (eulerProd R k) = 0 := by
  rw [eulerProd_of_ne_zero R hk]; exact PowerSeries.coeff_expand_of_not_dvd k hk _ h

/-- Coefficient of `eulerProd R k` at a dilated pentagonal exponent `k * pentagonal m`. -/
@[simp] theorem coeff_eulerProd_mul_pentagonal (R : Type*) [CommRing R]
    {k : ℕ} (hk : k ≠ 0) (m : ℤ) :
    PowerSeries.coeff (k * pentagonal m) (eulerProd R k) = m.negOnePow := by
  rw [coeff_eulerProd_mul R hk, PowerSeries.coeff_pentagonalSeries_pentagonal]

/-- `(k, 0)`-dissection of `eulerProd R k` recovers `eulerProd R 1`. -/
@[simp] theorem dissect_eulerProd_zero (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.dissect k 0 (eulerProd R k) = eulerProd R 1 := by
  rw [eulerProd_of_ne_zero R hk, PowerSeries.dissect_expand_zero, eulerProd_one]

/-- `(k, r)`-dissection of `eulerProd R k` vanishes for `0 < r < k`. -/
@[simp] theorem dissect_eulerProd_of_pos_of_lt (R : Type*) [CommRing R] {k r : ℕ}
    (hk : k ≠ 0) (hr0 : 0 < r) (hrk : r < k) :
    PowerSeries.dissect k r (eulerProd R k) = 0 := by
  rw [eulerProd_of_ne_zero R hk]; exact PowerSeries.dissect_expand_of_pos_of_lt hk hr0 hrk _

private theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  ext n; by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨m, rfl⟩ := hn; simp [PowerSeries.coeff_pentagonalSeries_pentagonal]
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn]

/-- Ring homomorphisms map `eulerProd R k` to `eulerProd S k`. -/
@[simp] theorem map_eulerProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (eulerProd R k) = eulerProd S k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [eulerProd_of_ne_zero R hk, eulerProd_of_ne_zero S hk, PowerSeries.map_expand,
      map_pentagonalSeries]

/-- Expanding `eulerProd R k` by a nonzero factor `m` yields `eulerProd R (m * k)`. -/
@[simp] theorem expand_eulerProd (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    PowerSeries.expand m hm (eulerProd R k) = eulerProd R (m * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [eulerProd_of_ne_zero R hk, eulerProd_of_ne_zero R (mul_ne_zero hm hk),
      PowerSeries.expand_mul]

/-- Infinite product convergence of `∏_{n ≥ 0} (1 - X^{k(n+1)})` to `eulerProd R k`. -/
theorem hasProd_eulerProd (R : Type*) [CommRing R] [TopologicalSpace R] {k : ℕ} (hk : k ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1))) (eulerProd R k) := by
  rw [eulerProd_of_ne_zero R hk]
  refine (PowerSeries.hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) k hk).congr_fun fun n ↦ ?_
  rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]

/-- Infinite product representation `eulerProd R k = ∏' n : ℕ, (1 - X ^ (k * (n + 1)))` for
`k ≠ 0`. -/
theorem eulerProd_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : k ≠ 0) :
    eulerProd R k = ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1))) := by
  rw [eulerProd_of_ne_zero R hk, PowerSeries.expand_pentagonalSeries_eq_tprod hk]

/-- Dilated Euler difference-of-squares product `(-X^k; X^k)_∞ * f_k = f_{2k}` for `k ≠ 0`. -/
theorem tprod_one_add_X_pow_mul_eulerProd (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : k ≠ 0) :
    (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1)))) * eulerProd R k =
      eulerProd R (2 * k) := by
  have hmul : Multipliable fun n : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1) :=
    (PowerSeries.multipliable_one_add_mul_pow (PowerSeries.X : R⟦X⟧)
      (PowerSeries.constantCoeff_X (R := R))).congr fun n ↦ by rw [← pow_succ']
  have h := congrArg (PowerSeries.expand k hk)
    (PowerSeries.tprod_one_add_succ_mul_pentagonalSeries (R := R))
  rw [map_mul, PowerSeries.expand_tprod hmul k hk, ← eulerProd_of_ne_zero R hk,
    ← eulerProd_of_ne_zero R (NeZero.ne 2), expand_eulerProd, Nat.mul_comm k 2] at h
  refine Eq.trans ?_ h; congr 1; congr 1; funext n
  rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]

private theorem rescale_expand {R : Type*} [CommRing R] (a : R) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.rescale a (PowerSeries.expand k hk f) =
      PowerSeries.expand k hk (PowerSeries.rescale (a ^ k) f) := by
  ext n; by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_rescale, pow_mul]
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand_of_not_dvd k hk _ hd,
      PowerSeries.coeff_expand_of_not_dvd k hk _ hd, mul_zero]

/-- Sign-rescaling (`X ↦ -X`) fixes `eulerProd R k` whenever `k` is even. -/
@[simp]
theorem rescale_neg_one_eulerProd_even (R : Type*) [CommRing R] {k : ℕ} (hk : Even k) :
    PowerSeries.rescale (-1 : R) (eulerProd R k) = eulerProd R k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [eulerProd_of_ne_zero R hk0, rescale_expand, hk.neg_one_pow]; ext n; simp

private theorem rescale_neg_one_pentagonalSeries_mul (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (PowerSeries.pentagonalSeries R) *
        PowerSeries.pentagonalSeries R *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 3 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)
  set E4 := PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R)
  have h1 : PowerSeries.rescale (-1 : R) (PowerSeries.pentagonalSeries R) =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * E2 :=
    (PowerSeries.tprod_one_add_odd_mul_expand_two (R := R)).symm
  have h2 : PowerSeries.pentagonalSeries R =
      (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * E2 :=
    (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)).symm
  calc
    PowerSeries.rescale (-1 : R) (PowerSeries.pentagonalSeries R) *
        PowerSeries.pentagonalSeries R * E4
      = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * E2) *
          ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * E2) * E4 := by
        rw [h1]; congr 2
    _ = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * E4) * E2 ^ 2 := by ring
    _ = E2 ^ 3 := by
        rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd,
          PowerSeries.tprod_one_sub_four_add_two_mul_expand_four]; ring

/-- Sign-rescaling (`X ↦ -X`) product law `f_k(-X) * f_k(X) * f_{4k}(X) = f_{2k}(X)^3` for odd
`k`. -/
theorem rescale_neg_one_eulerProd_odd_mul (R : Type*) [CommRing R] {k : ℕ}
    (hk0 : k ≠ 0) (hk : Odd k) :
    PowerSeries.rescale (-1 : R) (eulerProd R k) * eulerProd R k * eulerProd R (4 * k) =
      eulerProd R (2 * k) ^ 3 := by
  have h := congrArg (PowerSeries.expand k hk0) (rescale_neg_one_pentagonalSeries_mul R)
  rw [map_mul, map_mul, map_pow] at h
  have hL1 : PowerSeries.rescale (-1 : R) (eulerProd R k) =
      PowerSeries.expand k hk0 (PowerSeries.rescale (-1 : R) (PowerSeries.pentagonalSeries R)) := by
    rw [eulerProd_of_ne_zero R hk0, rescale_expand, hk.neg_one_pow]
  have hL4 : eulerProd R (4 * k) =
      PowerSeries.expand k hk0
        (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R)) := by
    rw [← eulerProd_of_ne_zero R (NeZero.ne 4), expand_eulerProd, Nat.mul_comm]
  have hR2 : eulerProd R (2 * k) =
      PowerSeries.expand k hk0
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) := by
    rw [← eulerProd_of_ne_zero R (NeZero.ne 2), expand_eulerProd, Nat.mul_comm]
  rw [hL1, hL4, hR2, eulerProd_of_ne_zero R hk0]
  exact h

end EulerProd

/-! ### 2. Introductory Partition Generating Functions: $p(n)$ and $\ell$-Regular Partitions -/

section IntroPartitions

/-- Multiplicative generating-function identity `(∑ p(n) X^n) * f_1 = 1`. -/
theorem partitionSeries_mul_eulerProd_one (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R * eulerProd R 1 = 1 := by
  rw [eulerProd_one]; exact Nat.Partition.partitionSeries_mul_pentagonalSeries R

/-- Quotient generating-function identity `∑ p(n) X^n = f_1⁻¹`. -/
theorem partitionSeries_eq_ringInverse_eulerProd_one (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R = Ring.inverse (eulerProd R 1) :=
  eq_ringInverse_of_mul_eq_one (isUnit_eulerProd R one_ne_zero)
    (by rw [mul_comm, partitionSeries_mul_eulerProd_one])

/-- The finite set of $\ell$-regular partitions of $n$ (no part divisible by $\ell$). -/
def lRegularPartitions (ℓ n : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n (¬ ℓ ∣ ·)

/-- Definitional unfolding of `lRegularPartitions`. -/
theorem lRegularPartitions_def (ℓ n : ℕ) :
    lRegularPartitions ℓ n = Nat.Partition.restricted n (¬ ℓ ∣ ·) := by rfl

/-- Membership characterization for `lRegularPartitions ℓ n`. -/
@[simp]
theorem mem_lRegularPartitions_iff {ℓ n : ℕ} {p : n.Partition} :
    p ∈ lRegularPartitions ℓ n ↔ ∀ x ∈ p.parts, ¬ ℓ ∣ x := by
  simp [lRegularPartitions_def, Nat.Partition.restricted]

/-- The number $b_\ell(n)$ of $\ell$-regular partitions of $n$. -/
def lRegularCount (ℓ n : ℕ) : ℕ := #(lRegularPartitions ℓ n)

/-- Definitional unfolding of `lRegularCount`. -/
theorem lRegularCount_def (ℓ n : ℕ) : lRegularCount ℓ n = #(lRegularPartitions ℓ n) := by rfl

/-- For every `ℓ`, there is a unique $\ell$-regular partition of `0`. -/
@[simp]
theorem lRegularCount_zero (ℓ : ℕ) : lRegularCount ℓ 0 = 1 := by
  rw [lRegularCount_def]
  have huniv : lRegularPartitions ℓ 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun p ↦ by simp
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- Ordinary formal power series generating function $\sum_{n=0}^\infty b_\ell(n) X^n$. -/
noncomputable def lRegularSeries (R : Type*) [Semiring R] (ℓ : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (lRegularCount ℓ n : R)

/-- Definitional unfolding of `lRegularSeries`. -/
theorem lRegularSeries_def (R : Type*) [Semiring R] (ℓ : ℕ) :
    lRegularSeries R ℓ = PowerSeries.mk fun n ↦ (lRegularCount ℓ n : R) := by rfl

/-- Coefficient extraction for `lRegularSeries R ℓ`. -/
@[simp]
theorem coeff_lRegularSeries (R : Type*) [Semiring R] (ℓ n : ℕ) :
    PowerSeries.coeff n (lRegularSeries R ℓ) = (lRegularCount ℓ n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `lRegularSeries R ℓ` is `1`. -/
@[simp]
theorem constantCoeff_lRegularSeries (R : Type*) [Semiring R] (ℓ : ℕ) :
    PowerSeries.constantCoeff (lRegularSeries R ℓ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lRegularSeries, lRegularCount_zero,
    Nat.cast_one]

/-- Coefficientwise semiring homomorphisms commute with `lRegularSeries`. -/
@[simp]
theorem map_lRegularSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (ℓ : ℕ) :
    PowerSeries.map φ (lRegularSeries R ℓ) = lRegularSeries S ℓ := by ext n; simp

private theorem lRegularSeries_int_mul_eulerProd_one {ℓ : ℕ} (hℓ : 0 < ℓ) :
    lRegularSeries ℤ ℓ * eulerProd ℤ 1 = eulerProd ℤ ℓ := by
  have h1 : lRegularSeries ℤ ℓ =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.countRestricted n ℓ) : ℤ) := by
    simpa [lRegularSeries_def, lRegularCount_def, lRegularPartitions_def] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_powerSeriesMk_card_countRestricted ℤ hℓ
  rw [h1, Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod ℤ hℓ,
    eulerProd_one, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ,
    eulerProd_eq_tprod ℤ hℓ.ne',
    ← (Nat.Partition.multipliable_powerSeriesMk_card_countRestricted ℤ ℓ).tprod_mul
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ).multipliable]
  refine tprod_congr fun i ↦ ?_
  simpa only [one_mul, ← pow_mul, Nat.mul_comm (i + 1) ℓ] using
    geom_sum_mul_neg ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ℓ

/-- Multiplicative generating-function identity `(∑ b_ℓ(n) X^n) * f_1 = f_ℓ` for `0 < ℓ`. -/
theorem lRegularSeries_mul_eulerProd_one (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    lRegularSeries R ℓ * eulerProd R 1 = eulerProd R ℓ := by
  simpa only [map_mul, map_lRegularSeries, map_eulerProd] using
    congrArg (PowerSeries.map (Int.castRingHom R)) (lRegularSeries_int_mul_eulerProd_one hℓ)

/-- Quotient generating-function identity `∑ b_ℓ(n) X^n = f_ℓ * f_1⁻¹` for `0 < ℓ`. -/
theorem lRegularSeries_eq_eulerProd (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    lRegularSeries R ℓ = eulerProd R ℓ * Ring.inverse (eulerProd R 1) :=
  eq_mul_ringInverse_of_mul_eq (isUnit_eulerProd R one_ne_zero)
    (lRegularSeries_mul_eulerProd_one R hℓ)

end IntroPartitions

/-! ### 3. $(r, s)$-Regular Partitions into Distinct Parts and Generating Series -/

section RegDistinctPartitions

/-- The finite set of $(r, s)$-regular partitions of $n$ into distinct parts. -/
def regDistinctPartitions (r s n : ℕ) : Finset n.Partition :=
  {p ∈ Nat.Partition.distincts n | ∀ x ∈ p.parts, ¬ r ∣ x ∧ ¬ s ∣ x}

/-- Definitional unfolding of `regDistinctPartitions`. -/
theorem regDistinctPartitions_def (r s n : ℕ) :
    regDistinctPartitions r s n =
      {p ∈ Nat.Partition.distincts n | ∀ x ∈ p.parts, ¬ r ∣ x ∧ ¬ s ∣ x} := by rfl

/-- Membership characterization for `regDistinctPartitions r s n`. -/
@[simp]
theorem mem_regDistinctPartitions_iff {r s n : ℕ} {p : n.Partition} :
    p ∈ regDistinctPartitions r s n ↔
      p.parts.Nodup ∧ ∀ x ∈ p.parts, ¬ r ∣ x ∧ ¬ s ∣ x := by
  simp [regDistinctPartitions_def, Nat.Partition.distincts]

/-- Symmetry of `regDistinctPartitions` in `(r, s)`. -/
theorem regDistinctPartitions_comm (r s n : ℕ) :
    regDistinctPartitions r s n = regDistinctPartitions s r n := by ext p; simp [and_comm]

/-- The number $a_{r, s}(n)$ of $(r, s)$-regular partitions of $n$ into distinct parts. -/
def regDistinctCount (r s n : ℕ) : ℕ := #(regDistinctPartitions r s n)

/-- Definitional unfolding of `regDistinctCount`. -/
theorem regDistinctCount_def (r s n : ℕ) :
    regDistinctCount r s n = #(regDistinctPartitions r s n) := by rfl

/-- For all `r` and `s`, $a_{r, s}(0) = 1$. -/
@[simp]
theorem regDistinctCount_zero (r s : ℕ) : regDistinctCount r s 0 = 1 := by
  rw [regDistinctCount_def]
  have huniv : regDistinctPartitions r s 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun p ↦ by simp
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- Symmetry $a_{r, s}(n) = a_{s, r}(n)$ in `(r, s)`. -/
theorem regDistinctCount_comm (r s n : ℕ) :
    regDistinctCount r s n = regDistinctCount s r n := by
  rw [regDistinctCount_def, regDistinctPartitions_comm, ← regDistinctCount_def]

/-- Ordinary formal power series generating function $\sum_{n=0}^\infty a_{r, s}(n) X^n$. -/
noncomputable def regDistinctSeries (R : Type*) [Semiring R] (r s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (regDistinctCount r s n : R)

/-- Definitional unfolding of `regDistinctSeries`. -/
theorem regDistinctSeries_def (R : Type*) [Semiring R] (r s : ℕ) :
    regDistinctSeries R r s = PowerSeries.mk fun n ↦ (regDistinctCount r s n : R) := by rfl

/-- Coefficient extraction for `regDistinctSeries R r s`. -/
@[simp]
theorem coeff_regDistinctSeries (R : Type*) [Semiring R] (r s n : ℕ) :
    PowerSeries.coeff n (regDistinctSeries R r s) = (regDistinctCount r s n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `regDistinctSeries R r s` is `1`. -/
@[simp]
theorem constantCoeff_regDistinctSeries (R : Type*) [Semiring R] (r s : ℕ) :
    PowerSeries.constantCoeff (regDistinctSeries R r s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_regDistinctSeries,
    regDistinctCount_zero, Nat.cast_one]

/-- Coefficientwise semiring homomorphisms commute with `regDistinctSeries`. -/
@[simp]
theorem map_regDistinctSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (r s : ℕ) :
    PowerSeries.map φ (regDistinctSeries R r s) = regDistinctSeries S r s := by ext n; simp

/-- Symmetry of `regDistinctSeries` in `(r, s)`. -/
theorem regDistinctSeries_comm (R : Type*) [Semiring R] (r s : ℕ) :
    regDistinctSeries R r s = regDistinctSeries R s r := by ext n; simp [regDistinctCount_comm]

private theorem multiset_sum_val_eq_sum (S : Finset ℕ) : S.val.sum = ∑ x ∈ S, x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.sum_cons, Finset.sum_insert ha, ih]

/-- Subset-sum counting formula for `regDistinctCount r s n`. -/
theorem card_regDistinctPartitions_eq_card_powerset (r s n : ℕ) :
    regDistinctCount r s n =
      #(((Finset.Icc 1 n).filter fun x ↦ ¬ r ∣ x ∧ ¬ s ∣ x).powerset.filter
        fun S ↦ ∑ x ∈ S, x = n) := by
  rw [regDistinctCount_def]
  refine Finset.card_bij (fun p _ ↦ p.parts.toFinset) ?_ ?_ ?_
  · intro p hp
    rw [mem_regDistinctPartitions_iff] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩, hp.2 x hx⟩
    · rw [← multiset_sum_val_eq_sum, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hp.1, p.parts_sum]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_regDistinctPartitions_iff] at hp₁ hp₂
    ext1
    rw [← Multiset.dedup_eq_self.mpr hp₁.1, ← Multiset.dedup_eq_self.mpr hp₂.1,
      ← Multiset.toFinset_val, ← Multiset.toFinset_val, heq]
  · intro S hS
    obtain ⟨hpow, hsum⟩ := Finset.mem_filter.mp hS
    have hpos : ∀ {x : ℕ}, x ∈ S.val → 0 < x := fun hx ↦
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hpow hx)).1).1
    have hsum' : S.val.sum = n := (multiset_sum_val_eq_sum S).trans hsum
    let q : n.Partition := ⟨S.val, hpos, hsum'⟩
    refine ⟨q, ?_, by simp [q]⟩
    rw [mem_regDistinctPartitions_iff]
    exact ⟨S.nodup, fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_powerset.mp hpow hx)).2⟩

/-- Benchmark evaluation $a_{2, 5}(8) = 1$, corresponding to $8 = 7 + 1$. -/
theorem regDistinctCount_two_five_eight : regDistinctCount 2 5 8 = 1 := by
  rw [card_regDistinctPartitions_eq_card_powerset]; decide

/-- Benchmark evaluation $a_{2, 5}(13) = 2$, corresponding to $13$ and $9 + 3 + 1$. -/
theorem regDistinctCount_two_five_thirteen : regDistinctCount 2 5 13 = 2 := by
  rw [card_regDistinctPartitions_eq_card_powerset]; decide

/-- Bounded interval characterization of generalized pentagonal numbers. -/
theorem mem_range_pentagonal_iff_mem_Icc (n : ℕ) :
    n ∈ Set.range pentagonal ↔
      ∃ k ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), pentagonal k = n := by
  refine ⟨?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rintro ⟨k, rfl⟩
  have ⟨h1, h2⟩ := neg_le_and_le_of_pentagonal_le (le_rfl : pentagonal k ≤ pentagonal k)
  exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- Constructive decidability of membership in `Set.range pentagonal`. -/
scoped instance decidableMemRangePentagonal (n : ℕ) : Decidable (n ∈ Set.range pentagonal) :=
  decidable_of_iff (∃ k ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), pentagonal k = n)
    (mem_range_pentagonal_iff_mem_Icc n).symm

/-- Infinite product expansion of `regDistinctSeries R r s` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_regDistinctSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r s : ℕ) :
    HasProd
      (fun i : ℕ ↦
        if ¬ r ∣ i + 1 ∧ ¬ s ∣ i + 1 then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1)
      (regDistinctSeries R r s) := by
  let f : ℕ → ℕ → R := fun i c ↦ if (¬ r ∣ i ∧ ¬ s ∣ i) ∧ c = 1 then 1 else 0
  convert Nat.Partition.hasProd_genFun f using 1
  · funext i
    rw [tsum_eq_single 0 fun j hj ↦ by simp [f, hj]]
    simp only [f, Nat.zero_add, and_true, mul_one]; split_ifs <;> simp
  · ext n
    have hflt : regDistinctPartitions r s n =
        Finset.univ.filter fun p ↦ p.parts.Nodup ∧ ∀ x ∈ p.parts, ¬ r ∣ x ∧ ¬ s ∣ x := by
      ext p; simp
    rw [coeff_regDistinctSeries, Nat.Partition.coeff_genFun, regDistinctCount_def, hflt,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finsupp.prod,
      Multiset.toFinsupp_support, Multiset.toFinsupp_apply, f, Finset.prod_boole,
      Multiset.mem_toFinset]
    refine if_congr ?_ rfl rfl
    rw [Multiset.nodup_iff_count_le_one]
    constructor
    · intro ⟨hnodup, hdiv⟩ x hx
      have hpos : 1 ≤ p.parts.count x := Multiset.one_le_count_iff_mem.mpr hx
      have hle : p.parts.count x ≤ 1 := hnodup x
      exact ⟨hdiv x hx, by omega⟩
    · intro h
      refine ⟨fun x ↦ ?_, fun x hx ↦ (h x hx).1⟩
      by_cases hx : x ∈ p.parts
      · exact (h x hx).2.le
      · rw [Multiset.count_eq_zero_of_notMem hx]; omega

private theorem dvd_ite_one_add_X_pow {R : Type*} [CommRing R] (P : ℕ → Prop) [DecidablePred P] :
    ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        (if P i then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1) - 1 := fun d ↦
  ⟨d, fun i hi ↦ by
    split_ifs
    · rw [add_sub_cancel_left]; exact pow_dvd_pow _ (Nat.succ_le_succ hi)
    · simp⟩

private theorem tprod_ite_dvd_one_add_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 0 < k) :
    (∏' i : ℕ, if k ∣ i + 1 then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1))) := by
  nontriviality R
  refine tprod_eq_tprod_of_ne_one_bij (fun n ↦ k * (n.val + 1) - 1) ?_ ?_ ?_
  · intro a b h
    dsimp only at h
    have ha : 1 ≤ k * (a.val + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hb : 1 ≤ k * (b.val + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hm : k * (a.val + 1) = k * (b.val + 1) := by omega
    exact Subtype.ext (Nat.add_right_cancel (Nat.mul_left_cancel hk hm))
  · intro i hi
    rw [Function.mem_mulSupport] at hi
    have hdvd : k ∣ i + 1 := by by_contra hnd; exact hi (by simp [hnd])
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m ≠ 0 := by rintro rfl; omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hne1 : (1 + (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1))) ≠ 1 := by
      intro heq
      have hc := congrArg (PowerSeries.coeff (k * (n + 1))) heq
      have hpos : k * (n + 1) ≠ 0 := by positivity
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow, hpos] at hc
    refine ⟨⟨n, Function.mem_mulSupport.mpr hne1⟩, ?_⟩
    dsimp only; rw [Nat.succ_eq_add_one] at hm; omega
  · intro n
    have h1 : k * (n.val + 1) - 1 + 1 = k * (n.val + 1) := by
      have : 1 ≤ k * (n.val + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    simp [h1]

/-- Multiplicative infinite-product generating-function identity for coprime $(r, s)$-regular
distinct partitions:
`A_{r, s}(X) * (-X^r; X^r)_∞ * (-X^s; X^s)_∞ = (-X; X)_∞ * (-X^{rs}; X^{rs})_∞`. -/
theorem regDistinctSeries_mul_tprod_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s) :
    regDistinctSeries R r s *
        ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (r * (n + 1)))) *
          (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (s * (n + 1))))) =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (r * s * (n + 1)))) := by
  have hd_prod : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        (if r ∣ i + 1 then 1 + PowerSeries.X ^ (i + 1) else 1) *
          (if s ∣ i + 1 then 1 + PowerSeries.X ^ (i + 1) else 1) - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      by_cases h1 : r ∣ i + 1 <;> by_cases h2 : s ∣ i + 1 <;> simp only [h1, h2, ↓reduceIte]
      · rw [show (1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1)) * (1 + PowerSeries.X ^ (i + 1)) - 1 =
          PowerSeries.X ^ (i + 1) * (2 + PowerSeries.X ^ (i + 1)) by ring]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.succ_le_succ hi)) _
      · rw [mul_one, add_sub_cancel_left]; exact pow_dvd_pow _ (Nat.succ_le_succ hi)
      · rw [one_mul, add_sub_cancel_left]; exact pow_dvd_pow _ (Nat.succ_le_succ hi)
      · simp⟩
  rw [← (hasProd_regDistinctSeries R r s).tprod_eq,
    ← tprod_ite_dvd_one_add_X_pow (R := R) hr,
    ← tprod_ite_dvd_one_add_X_pow (R := R) hs,
    ← tprod_ite_dvd_one_add_X_pow (R := R) (Nat.mul_pos hr hs),
    PowerSeries.tprod_mul_tprod (dvd_ite_one_add_X_pow fun i ↦ r ∣ i + 1)
      (dvd_ite_one_add_X_pow fun i ↦ s ∣ i + 1),
    PowerSeries.tprod_mul_tprod (dvd_ite_one_add_X_pow fun i ↦ ¬ r ∣ i + 1 ∧ ¬ s ∣ i + 1) hd_prod,
    PowerSeries.tprod_mul_tprod
      (by simpa using dvd_ite_one_add_X_pow (R := R) fun _ ↦ True)
      (dvd_ite_one_add_X_pow fun i ↦ r * s ∣ i + 1)]
  refine tprod_congr fun i ↦ ?_
  have hrs : r * s ∣ i + 1 ↔ r ∣ i + 1 ∧ s ∣ i + 1 :=
    ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
     fun ⟨h1, h2⟩ ↦ hc.mul_dvd_of_dvd_of_dvd h1 h2⟩
  by_cases hr' : r ∣ i + 1 <;> by_cases hs' : s ∣ i + 1 <;> simp [hrs, hr', hs']

private theorem isUnit_tprod_one_add_X_pow_mul (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 0 < k) :
    IsUnit (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1)))) := by
  have heq : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1)))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ k * ((PowerSeries.X : R⟦X⟧) ^ k) ^ n) := by
    congr 1; funext n; rw [← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [heq]
  have hcc : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ k) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hk.ne']
  exact PowerSeries.isUnit_tprod_one_add_mul_pow hcc hcc

/-- Quotient infinite-product generating-function identity for coprime $(r, s)$-regular distinct
partitions. -/
theorem regDistinctSeries_eq_tprod_mul_inverse (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s) :
    regDistinctSeries R r s =
      ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (r * s * (n + 1))))) *
        Ring.inverse
          ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (r * (n + 1)))) *
            (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (s * (n + 1))))) :=
  eq_mul_ringInverse_of_mul_eq
    ((isUnit_tprod_one_add_X_pow_mul R hr).mul (isUnit_tprod_one_add_X_pow_mul R hs))
    (regDistinctSeries_mul_tprod_eq_tprod R hr hs hc)

/-- Characteristic-free multiplicative `eulerProd` identity for coprime $(r, s)$-regular distinct
partitions: `A_{r, s}(X) * (f_1 * f_{2r} * f_{2s} * f_{rs}) = f_2 * f_r * f_s * f_{2rs}`. -/
theorem regDistinctSeries_mul_eulerProd (R : Type*) [CommRing R]
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s) :
    regDistinctSeries R r s *
        (eulerProd R 1 * eulerProd R (2 * r) * eulerProd R (2 * s) * eulerProd R (r * s)) =
      eulerProd R 2 * eulerProd R r * eulerProd R s * eulerProd R (2 * r * s) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := tprod_one_add_X_pow_mul_eulerProd R one_ne_zero
  rw [Nat.mul_one] at h1; simp only [one_mul] at h1
  have hr2 := tprod_one_add_X_pow_mul_eulerProd R hr.ne'
  have hs2 := tprod_one_add_X_pow_mul_eulerProd R hs.ne'
  have hrs2 := tprod_one_add_X_pow_mul_eulerProd R (Nat.mul_pos hr hs).ne'
  rw [← Nat.mul_assoc 2 r s] at hrs2
  calc
    regDistinctSeries R r s *
        (eulerProd R 1 * eulerProd R (2 * r) * eulerProd R (2 * s) * eulerProd R (r * s))
      = (regDistinctSeries R r s *
          ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (r * (n + 1)))) *
            (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (s * (n + 1)))))) *
          (eulerProd R 1 * eulerProd R r * eulerProd R s * eulerProd R (r * s)) := by
        rw [← hr2, ← hs2]; ring
    _ = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1))) * eulerProd R 1) *
          eulerProd R r * eulerProd R s *
          ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (r * s * (n + 1)))) *
            eulerProd R (r * s)) := by
        rw [regDistinctSeries_mul_tprod_eq_tprod R hr hs hc]; ring
    _ = eulerProd R 2 * eulerProd R r * eulerProd R s * eulerProd R (2 * r * s) := by
        rw [h1, hrs2]

/-- Characteristic-free `Ring.inverse` quotient `eulerProd` identity for coprime $(r, s)$-regular
distinct partitions over any commutative ring. -/
theorem regDistinctSeries_eq_eulerProd (R : Type*) [CommRing R]
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s) :
    regDistinctSeries R r s =
      eulerProd R 2 * eulerProd R r * eulerProd R s * eulerProd R (2 * r * s) *
        Ring.inverse
          (eulerProd R 1 * eulerProd R (2 * r) * eulerProd R (2 * s) * eulerProd R (r * s)) :=
  eq_mul_ringInverse_of_mul_eq
    ((((isUnit_eulerProd R one_ne_zero).mul (isUnit_eulerProd R (by positivity))).mul
      (isUnit_eulerProd R (by positivity))).mul (isUnit_eulerProd R (by positivity)))
    (regDistinctSeries_mul_eulerProd R hr hs hc)

/-- Multiplicative specialization for $(2, 5)$-regular distinct partitions:
`A_{2, 5}(X) * (f_1 * f_4 * f_{10}^2) = f_2^2 * f_5 * f_{20}`. -/
theorem regDistinctSeries_two_five_mul (R : Type*) [CommRing R] :
    regDistinctSeries R 2 5 * (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 2) =
      eulerProd R 2 ^ 2 * eulerProd R 5 * eulerProd R 20 := by
  have h : regDistinctSeries R 2 5 *
      (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 * eulerProd R 10) =
      eulerProd R 2 * eulerProd R 2 * eulerProd R 5 * eulerProd R 20 :=
    regDistinctSeries_mul_eulerProd R (by decide) (by decide) (by decide)
  calc regDistinctSeries R 2 5 * (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 2)
      = regDistinctSeries R 2 5 *
          (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 * eulerProd R 10) := by ring
    _ = eulerProd R 2 * eulerProd R 2 * eulerProd R 5 * eulerProd R 20 := h
    _ = eulerProd R 2 ^ 2 * eulerProd R 5 * eulerProd R 20 := by ring

/-- Quotient specialization for $(2, 5)$-regular distinct partitions. -/
theorem regDistinctSeries_two_five (R : Type*) [CommRing R] :
    regDistinctSeries R 2 5 =
      eulerProd R 2 ^ 2 * eulerProd R 5 * eulerProd R 20 *
        Ring.inverse (eulerProd R 1 * eulerProd R 4 * eulerProd R 10 ^ 2) :=
  eq_mul_ringInverse_of_mul_eq
    (((isUnit_eulerProd R one_ne_zero).mul (isUnit_eulerProd R (by decide))).mul
      ((isUnit_eulerProd R (by decide)).pow 2))
    (regDistinctSeries_two_five_mul R)

/-- Multiplicative specialization for $(2, 7)$-regular distinct partitions:
`A_{2, 7}(X) * (f_1 * f_4 * f_{14}^2) = f_2^2 * f_7 * f_{28}`. -/
theorem regDistinctSeries_two_seven_mul (R : Type*) [CommRing R] :
    regDistinctSeries R 2 7 * (eulerProd R 1 * eulerProd R 4 * eulerProd R 14 ^ 2) =
      eulerProd R 2 ^ 2 * eulerProd R 7 * eulerProd R 28 := by
  have h : regDistinctSeries R 2 7 *
      (eulerProd R 1 * eulerProd R 4 * eulerProd R 14 * eulerProd R 14) =
      eulerProd R 2 * eulerProd R 2 * eulerProd R 7 * eulerProd R 28 :=
    regDistinctSeries_mul_eulerProd R (by decide) (by decide) (by decide)
  calc regDistinctSeries R 2 7 * (eulerProd R 1 * eulerProd R 4 * eulerProd R 14 ^ 2)
      = regDistinctSeries R 2 7 *
          (eulerProd R 1 * eulerProd R 4 * eulerProd R 14 * eulerProd R 14) := by ring
    _ = eulerProd R 2 * eulerProd R 2 * eulerProd R 7 * eulerProd R 28 := h
    _ = eulerProd R 2 ^ 2 * eulerProd R 7 * eulerProd R 28 := by ring

/-- Quotient specialization for $(2, 7)$-regular distinct partitions. -/
theorem regDistinctSeries_two_seven (R : Type*) [CommRing R] :
    regDistinctSeries R 2 7 =
      eulerProd R 2 ^ 2 * eulerProd R 7 * eulerProd R 28 *
        Ring.inverse (eulerProd R 1 * eulerProd R 4 * eulerProd R 14 ^ 2) :=
  eq_mul_ringInverse_of_mul_eq
    (((isUnit_eulerProd R one_ne_zero).mul (isUnit_eulerProd R (by decide))).mul
      ((isUnit_eulerProd R (by decide)).pow 2))
    (regDistinctSeries_two_seven_mul R)

/-- Multiplicative specialization for $(4, 5)$-regular distinct partitions:
`A_{4, 5}(X) * (f_1 * f_8 * f_{10} * f_{20}) = f_2 * f_4 * f_5 * f_{40}`. -/
theorem regDistinctSeries_four_five_mul (R : Type*) [CommRing R] :
    regDistinctSeries R 4 5 *
        (eulerProd R 1 * eulerProd R 8 * eulerProd R 10 * eulerProd R 20) =
      eulerProd R 2 * eulerProd R 4 * eulerProd R 5 * eulerProd R 40 :=
  regDistinctSeries_mul_eulerProd R (by decide) (by decide) (by decide)

/-- Quotient specialization for $(4, 5)$-regular distinct partitions. -/
theorem regDistinctSeries_four_five (R : Type*) [CommRing R] :
    regDistinctSeries R 4 5 =
      eulerProd R 2 * eulerProd R 4 * eulerProd R 5 * eulerProd R 40 *
        Ring.inverse (eulerProd R 1 * eulerProd R 8 * eulerProd R 10 * eulerProd R 20) :=
  eq_mul_ringInverse_of_mul_eq
    ((((isUnit_eulerProd R one_ne_zero).mul (isUnit_eulerProd R (by decide))).mul
      (isUnit_eulerProd R (by decide))).mul (isUnit_eulerProd R (by decide)))
    (regDistinctSeries_four_five_mul R)

/-- Multiplicative specialization for $(4, 9)$-regular distinct partitions:
`A_{4, 9}(X) * (f_1 * f_8 * f_{18} * f_{36}) = f_2 * f_4 * f_9 * f_{72}`. -/
theorem regDistinctSeries_four_nine_mul (R : Type*) [CommRing R] :
    regDistinctSeries R 4 9 *
        (eulerProd R 1 * eulerProd R 8 * eulerProd R 18 * eulerProd R 36) =
      eulerProd R 2 * eulerProd R 4 * eulerProd R 9 * eulerProd R 72 :=
  regDistinctSeries_mul_eulerProd R (by decide) (by decide) (by decide)

/-- Quotient specialization for $(4, 9)$-regular distinct partitions. -/
theorem regDistinctSeries_four_nine (R : Type*) [CommRing R] :
    regDistinctSeries R 4 9 =
      eulerProd R 2 * eulerProd R 4 * eulerProd R 9 * eulerProd R 72 *
        Ring.inverse (eulerProd R 1 * eulerProd R 8 * eulerProd R 18 * eulerProd R 36) :=
  eq_mul_ringInverse_of_mul_eq
    ((((isUnit_eulerProd R one_ne_zero).mul (isUnit_eulerProd R (by decide))).mul
      (isUnit_eulerProd R (by decide))).mul (isUnit_eulerProd R (by decide)))
    (regDistinctSeries_four_nine_mul R)

end RegDistinctPartitions

/-! ### 4. Ramanujan's General Theta Function, Specializations, and Errata Witnesses -/

section RamanujanTheta

/-- Ramanujan's general bilateral theta series
$f(a, b) = \sum_{k \in \mathbb{Z}} a^{k(k+1)/2} b^{k(k-1)/2} \in R\llbracket X \rrbracket$. -/
noncomputable def ramanujanTheta {R : Type*} [CommRing R] (a b : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, QAnalogue.jacobiTerm a b k)

/-- Definitional unfolding of `ramanujanTheta`. -/
theorem ramanujanTheta_def {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    ramanujanTheta a b =
      PowerSeries.mk fun n ↦
        PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, QAnalogue.jacobiTerm a b k) := by
  rfl

/-- Coefficient extraction for `ramanujanTheta a b`. -/
@[simp]
theorem coeff_ramanujanTheta {R : Type*} [CommRing R] (a b : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (ramanujanTheta a b) =
      PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, QAnalogue.jacobiTerm a b k) :=
  PowerSeries.coeff_mk n _

/-- Symmetry `f(a, b) = f(b, a)` of Ramanujan's general theta function. -/
theorem ramanujanTheta_comm {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    ramanujanTheta a b = ramanujanTheta b a := by
  ext n; rw [coeff_ramanujanTheta, coeff_ramanujanTheta]; congr 1
  refine Finset.sum_nbij' Neg.neg Neg.neg ?_ ?_ (fun k _ ↦ neg_neg k) (fun k _ ↦ neg_neg k)
    fun k _ ↦ (QAnalogue.jacobiTerm_neg b a k).symm
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega

/-- Coefficientwise ring homomorphisms commute with `ramanujanTheta`. -/
@[simp]
theorem map_ramanujanTheta {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b : R⟦X⟧) :
    PowerSeries.map φ (ramanujanTheta a b) =
      ramanujanTheta (PowerSeries.map φ a) (PowerSeries.map φ b) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_ramanujanTheta, coeff_ramanujanTheta,
    ← PowerSeries.coeff_map, map_sum]
  exact congrArg _
    (Finset.sum_congr rfl fun k _ ↦ QAnalogue.map_jacobiTerm (PowerSeries.map φ) a b k)

/-- Bilateral series convergence `HasSum (QAnalogue.jacobiTerm a b) (ramanujanTheta a b)`. -/
theorem hasSum_ramanujanTheta {R : Type*} [CommRing R] [TopologicalSpace R] {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    HasSum (QAnalogue.jacobiTerm a b) (ramanujanTheta a b) :=
  PowerSeries.hasSum_jacobiTerm ha hb

/-- Bilateral `tsum` representation `ramanujanTheta a b = ∑' k : ℤ, QAnalogue.jacobiTerm a b k`. -/
theorem ramanujanTheta_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    ramanujanTheta a b = ∑' k : ℤ, QAnalogue.jacobiTerm a b k :=
  (hasSum_ramanujanTheta ha hb).tsum_eq.symm

/-- Jacobi's triple product identity `f(a, b) = (-a; ab)_∞ * (-b; ab)_∞ * (ab; ab)_∞`. -/
theorem ramanujanTheta_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    ramanujanTheta a b =
      (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) *
        (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) := by
  rw [ramanujanTheta_eq_tsum ha hb, ← PowerSeries.jacobi_triple_product ha hb]; ring

/-- Dilation `PowerSeries.expand` commutes with `ramanujanTheta` when `a` and `b` have zero
constant term. -/
theorem expand_ramanujanTheta {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.expand m hm (ramanujanTheta a b) =
      ramanujanTheta (PowerSeries.expand m hm a) (PowerSeries.expand m hm b) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have ha' : PowerSeries.constantCoeff (PowerSeries.expand m hm a) = 0 := by simp [ha]
  have hb' : PowerSeries.constantCoeff (PowerSeries.expand m hm b) = 0 := by simp [hb]
  rw [ramanujanTheta_eq_tsum ha hb, ramanujanTheta_eq_tsum ha' hb',
    PowerSeries.expand_tsum (PowerSeries.summable_jacobiTerm ha hb) m hm]
  exact tsum_congr fun k ↦ QAnalogue.map_jacobiTerm (PowerSeries.expand m hm).toRingHom a b k

/-- Ramanujan's theta series `PowerSeries.ramanujanPhi R` equals `ramanujanTheta X X`. -/
theorem ramanujanPhi_eq_ramanujanTheta (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPhi R = ramanujanTheta (PowerSeries.X : R⟦X⟧) PowerSeries.X := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [PowerSeries.ramanujanPhi_eq_tprod,
    ramanujanTheta_eq_tprod (PowerSeries.constantCoeff_X (R := R))
      (PowerSeries.constantCoeff_X (R := R)),
    ← sq, PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 2)]
  congr 2
  · congr 1; funext n; rw [← sq, ← pow_mul, ← pow_succ']
  · funext n; rw [← sq, ← pow_mul]

/-- Multiplicative `eulerProd` representation `φ(X) * f_1^2 * f_4^2 = f_2^5`. -/
theorem ramanujanPhi_mul_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPhi R * eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2 =
      eulerProd R 2 ^ 5 := by
  simpa only [eulerProd_one, eulerProd_of_ne_zero R (NeZero.ne 4),
    eulerProd_of_ne_zero R (NeZero.ne 2)] using
    PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)

/-- Quotient `eulerProd` representation `φ(X) = f_2^5 * (f_1^2 * f_4^2)⁻¹`. -/
theorem ramanujanPhi_eq_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPhi R =
      eulerProd R 2 ^ 5 * Ring.inverse (eulerProd R 1 ^ 2 * eulerProd R 4 ^ 2) :=
  eq_mul_ringInverse_of_mul_eq
    (((isUnit_eulerProd R one_ne_zero).pow 2).mul ((isUnit_eulerProd R (NeZero.ne 4)).pow 2))
    (by rw [← mul_assoc, ramanujanPhi_mul_eulerProd])

/-- Gauss's multiplicative alternating-theta identity `φ(-X) * f_2 = f_1^2`. -/
theorem rescale_neg_one_ramanujanPhi_mul_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (PowerSeries.ramanujanPhi R) * eulerProd R 2 =
      eulerProd R 1 ^ 2 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, eulerProd_of_ne_zero R (NeZero.ne 2),
    eulerProd_one,
    show (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) =
      ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) ^ 2 by ring,
    PowerSeries.tprod_one_sub_odd_mul_expand_two]

/-- Gauss's quotient alternating-theta identity `φ(-X) = f_1^2 * f_2⁻¹`. -/
theorem rescale_neg_one_ramanujanPhi_eq_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (PowerSeries.ramanujanPhi R) =
      eulerProd R 1 ^ 2 * Ring.inverse (eulerProd R 2) :=
  eq_mul_ringInverse_of_mul_eq (isUnit_eulerProd R (NeZero.ne 2))
    (rescale_neg_one_ramanujanPhi_mul_eulerProd R)

/-- Ramanujan's theta series `PowerSeries.ramanujanPsi R` equals `ramanujanTheta X (X ^ 3)`. -/
theorem ramanujanPsi_eq_ramanujanTheta (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPsi R =
      ramanujanTheta (PowerSeries.X : R⟦X⟧) ((PowerSeries.X : R⟦X⟧) ^ 3) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hc3 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ 3) = 0 := by simp
  rw [PowerSeries.ramanujanPsi_eq_tprod,
    ramanujanTheta_eq_tprod (PowerSeries.constantCoeff_X (R := R)) hc3,
    show (PowerSeries.X : R⟦X⟧) * (PowerSeries.X : R⟦X⟧) ^ 3 = PowerSeries.X ^ 4 by ring,
    PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 4)]
  congr 1
  · congr 1
    · congr 1; funext n; rw [← pow_mul, ← pow_succ']
    · congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 3]
  · congr 1; funext n; rw [← pow_mul]

/-- Multiplicative `eulerProd` representation `ψ(X) * f_1 = f_2^2`. -/
theorem ramanujanPsi_mul_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPsi R * eulerProd R 1 = eulerProd R 2 ^ 2 := by
  rw [mul_comm, eulerProd_one, eulerProd_of_ne_zero R (NeZero.ne 2)]
  exact PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := R)

/-- Quotient `eulerProd` representation `ψ(X) = f_2^2 * f_1⁻¹`. -/
theorem ramanujanPsi_eq_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.ramanujanPsi R = eulerProd R 2 ^ 2 * Ring.inverse (eulerProd R 1) :=
  eq_mul_ringInverse_of_mul_eq (isUnit_eulerProd R one_ne_zero) (ramanujanPsi_mul_eulerProd R)

/-- Multiplicative `eulerProd` representation `signedTriangularSeries R * f_2 = f_1 * f_4`. -/
theorem signedTriangularSeries_mul_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.signedTriangularSeries R * eulerProd R 2 =
      eulerProd R 1 * eulerProd R 4 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [PowerSeries.signedTriangularSeries_eq_tprod_odd_mul_expand_four,
    eulerProd_of_ne_zero R (NeZero.ne 2), eulerProd_one, eulerProd_of_ne_zero R (NeZero.ne 4),
    show (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) =
      ((∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) by ring,
    PowerSeries.tprod_one_sub_odd_mul_expand_two]

/-- Quotient `eulerProd` representation `signedTriangularSeries R = f_1 * f_4 * f_2⁻¹`. -/
theorem signedTriangularSeries_eq_eulerProd (R : Type*) [CommRing R] :
    PowerSeries.signedTriangularSeries R =
      eulerProd R 1 * eulerProd R 4 * Ring.inverse (eulerProd R 2) :=
  eq_mul_ringInverse_of_mul_eq (isUnit_eulerProd R (NeZero.ne 2))
    (signedTriangularSeries_mul_eulerProd R)

/-- Euler's pentagonal series `f_1` as Ramanujan's theta series `f(-X, -X^2)`. -/
theorem eulerProd_one_eq_ramanujanTheta (R : Type*) [CommRing R] :
    eulerProd R 1 =
      ramanujanTheta (-PowerSeries.X : R⟦X⟧) (-(PowerSeries.X : R⟦X⟧) ^ 2) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [eulerProd_one, ramanujanTheta_eq_tprod (by simp) (by simp),
    ← PowerSeries.tprod_one_sub_mod_three_mul_expand_three (R := R),
    show (-PowerSeries.X : R⟦X⟧) * -(PowerSeries.X : R⟦X⟧) ^ 2 = PowerSeries.X ^ 3 by ring,
    PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 3)]
  congr 1
  · congr 1
    · congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
    · congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]
  · congr 1; funext n; rw [← pow_mul]

/-- Repaired bilateral Euler pentagonal series expansion
`HasSum (fun n : ℤ ↦ (-1)^n • X ^ pentagonal n) (eulerProd R 1)`. -/
theorem hasSum_eulerProd_one (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ n.negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal n)
      (eulerProd R 1) := by
  rw [eulerProd_one]
  refine (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R).congr_fun fun n ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]

/-- Repaired bilateral `tsum` expansion `eulerProd R 1 = ∑' n : ℤ, (-1)^n • X ^ pentagonal n`. -/
theorem eulerProd_one_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    eulerProd R 1 = ∑' n : ℤ, n.negOnePow • (PowerSeries.X : R⟦X⟧) ^ pentagonal n :=
  (hasSum_eulerProd_one R).tsum_eq.symm

/-! #### Source Discrepancy Counterexamples -/

/-- One-sided square-exponent series $\sum_{n=0}^\infty X^{n^2} \in R\llbracket X \rrbracket$. -/
noncomputable def oneSidedPhiSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ if Nat.sqrt m ^ 2 = m then 1 else 0

/-- Definitional unfolding of `oneSidedPhiSeries`. -/
theorem oneSidedPhiSeries_def (R : Type*) [Semiring R] :
    oneSidedPhiSeries R = PowerSeries.mk fun m ↦ if Nat.sqrt m ^ 2 = m then 1 else 0 := by rfl

/-- Coefficient extraction for `oneSidedPhiSeries R`. -/
@[simp]
theorem coeff_oneSidedPhiSeries (R : Type*) [Semiring R] (m : ℕ) :
    PowerSeries.coeff m (oneSidedPhiSeries R) = if Nat.sqrt m ^ 2 = m then 1 else 0 :=
  PowerSeries.coeff_mk m _

/-- Series convergence `HasSum (fun n : ℕ ↦ X ^ (n ^ 2)) (oneSidedPhiSeries R)`. -/
theorem hasSum_oneSidedPhiSeries (R : Type*) [Semiring R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ (n ^ 2)) (oneSidedPhiSeries R) := by
  have hinj : Function.Injective fun n : ℕ ↦ n ^ 2 := Nat.pow_left_injective two_ne_zero
  have hcomp : (fun n : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ (n ^ 2)) =
      (fun m : ℕ ↦ PowerSeries.C (PowerSeries.coeff m (oneSidedPhiSeries R)) *
        (PowerSeries.X : R⟦X⟧) ^ m) ∘ (fun n : ℕ ↦ n ^ 2) := by
    funext n
    have hsq : Nat.sqrt (n ^ 2) ^ 2 = n ^ 2 := by rw [sq n, Nat.sqrt_eq, ← sq n]
    simp only [Function.comp_apply, coeff_oneSidedPhiSeries, hsq, ↓reduceIte, map_one, one_mul]
  rw [hcomp, hinj.hasSum_iff fun m hm ↦ by
    have hnsq : Nat.sqrt m ^ 2 ≠ m := fun h ↦ hm ⟨Nat.sqrt m, h⟩
    simp [hnsq]]
  simpa only [PowerSeries.monomial_eq_C_mul_X_pow] using
    (oneSidedPhiSeries R).hasSum_of_monomials_self

/-- `tsum` bridge `oneSidedPhiSeries R = ∑' n : ℕ, X ^ (n ^ 2)`. -/
theorem oneSidedPhiSeries_eq_tsum (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    oneSidedPhiSeries R = ∑' n : ℕ, (PowerSeries.X : R⟦X⟧) ^ (n ^ 2) :=
  (hasSum_oneSidedPhiSeries R).tsum_eq.symm

/-- Counterexample to the one-sided summation $\sum_{n=0}^\infty q^{n^2}$ for $\phi(q) = f(q, q)$:
at degree $1$, $[X^1]\,\varphi(X) = 2$ whereas $[X^1]\,\mathrm{oneSidedPhiSeries} = 1$. -/
theorem errata_eq_2_2_one_sided_ne :
    PowerSeries.coeff 1 (PowerSeries.ramanujanPhi ℤ) = 2 ∧
      PowerSeries.coeff 1 (oneSidedPhiSeries ℤ) = 1 ∧
      PowerSeries.ramanujanPhi ℤ ≠ oneSidedPhiSeries ℤ := by
  have hphi : PowerSeries.coeff 1 (PowerSeries.ramanujanPhi ℤ) = 2 := by
    simpa using PowerSeries.coeff_ramanujanPhi_sq ℤ one_ne_zero
  have hone : PowerSeries.coeff 1 (oneSidedPhiSeries ℤ) = 1 := by simp [coeff_oneSidedPhiSeries]
  exact ⟨hphi, hone, fun h ↦ by have := congrArg (PowerSeries.coeff 1) h; omega⟩

/-- Topological `tsum` form of `errata_eq_2_2_one_sided_ne` in `ℤ⟦X⟧`. -/
theorem errata_eq_2_2_tsum_ne :
    PowerSeries.coeff 1 (PowerSeries.ramanujanPhi ℤ) = 2 ∧
      PowerSeries.coeff 1 (∑' n : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (n ^ 2)) = 1 ∧
      PowerSeries.ramanujanPhi ℤ ≠ ∑' n : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (n ^ 2) := by
  rw [← oneSidedPhiSeries_eq_tsum ℤ]; exact errata_eq_2_2_one_sided_ne

private theorem pentagonal_neg_one_eq_two : pentagonal (-1) = 2 := by
  rw [pentagonal_def]; decide

private theorem nat_pentagonal_eq (n : ℕ) : n * (3 * n - 1) / 2 = pentagonal (n : ℤ) := by
  rcases n with _ | m
  · simp only [Nat.cast_zero]; have h := two_mul_natCast_pentagonal 0; omega
  · have h := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ)
    have hcast : ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) =
        (((m + 1) * (3 * (m + 1) - 1) : ℕ) : ℤ) := by
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; push_cast; ring
    rw [hcast] at h; omega

private theorem nat_pentagonal_injective : Function.Injective fun n : ℕ ↦ n * (3 * n - 1) / 2 := by
  intro a b h; dsimp only at h
  rw [nat_pentagonal_eq, nat_pentagonal_eq, pentagonal_inj] at h; exact Int.ofNat.inj h

private theorem le_nat_pentagonal (n : ℕ) : n ≤ n * (3 * n - 1) / 2 := by
  rw [nat_pentagonal_eq]
  have ⟨_, h⟩ := neg_le_and_le_of_pentagonal_le (le_rfl : pentagonal (n : ℤ) ≤ pentagonal (n : ℤ))
  exact Int.ofNat_le.mp h

/-- One-sided pentagonal power series $\sum_{n=0}^\infty (-1)^n X^{n(3n-1)/2} \in R\llbracket X
\rrbracket$. -/
noncomputable def oneSidedPentagonalSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ (Finset.range (m + 1)).filter (fun n ↦ n * (3 * n - 1) / 2 = m), (-1 : R) ^ n

/-- Definitional unfolding of `oneSidedPentagonalSeries`. -/
theorem oneSidedPentagonalSeries_def (R : Type*) [CommRing R] :
    oneSidedPentagonalSeries R =
      PowerSeries.mk fun m ↦
        ∑ n ∈ (Finset.range (m + 1)).filter (fun n ↦ n * (3 * n - 1) / 2 = m), (-1 : R) ^ n := by
  rfl

/-- Coefficient extraction for `oneSidedPentagonalSeries R`. -/
theorem coeff_oneSidedPentagonalSeries (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (oneSidedPentagonalSeries R) =
      ∑ n ∈ (Finset.range (m + 1)).filter (fun n ↦ n * (3 * n - 1) / 2 = m), (-1 : R) ^ n :=
  PowerSeries.coeff_mk m _

/-- Coefficient of `oneSidedPentagonalSeries R` at `k * (3 * k - 1) / 2` is `(-1) ^ k`. -/
@[simp] theorem coeff_oneSidedPentagonalSeries_nat (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.coeff (k * (3 * k - 1) / 2) (oneSidedPentagonalSeries R) = (-1 : R) ^ k := by
  rw [coeff_oneSidedPentagonalSeries]
  have hsing : ((Finset.range (k * (3 * k - 1) / 2 + 1)).filter
      fun n ↦ n * (3 * n - 1) / 2 = k * (3 * k - 1) / 2) = {k} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ nat_pentagonal_injective h, fun h ↦ ?_⟩
    subst h; exact ⟨Nat.lt_succ_of_le (le_nat_pentagonal n), rfl⟩
  rw [hsing, Finset.sum_singleton]

/-- Series convergence `HasSum (fun n : ℕ ↦ (-1)^n • X^{n(3n-1)/2}) (oneSidedPentagonalSeries R)`.
-/
theorem hasSum_oneSidedPentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (-1 : R) ^ n • (PowerSeries.X : R⟦X⟧) ^ (n * (3 * n - 1) / 2))
      (oneSidedPentagonalSeries R) := by
  have hcomp : (fun n : ℕ ↦ (-1 : R) ^ n • (PowerSeries.X : R⟦X⟧) ^ (n * (3 * n - 1) / 2)) =
      (fun m : ℕ ↦ PowerSeries.C (PowerSeries.coeff m (oneSidedPentagonalSeries R)) *
        (PowerSeries.X : R⟦X⟧) ^ m) ∘ (fun n : ℕ ↦ n * (3 * n - 1) / 2) := by
    funext n
    rw [Function.comp_apply, coeff_oneSidedPentagonalSeries_nat, PowerSeries.smul_eq_C_mul]
  rw [hcomp, nat_pentagonal_injective.hasSum_iff fun m hm ↦ by
    have hempty : ((Finset.range (m + 1)).filter fun n ↦ n * (3 * n - 1) / 2 = m) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun n _ hn ↦ hm ⟨n, hn⟩
    simp [coeff_oneSidedPentagonalSeries, hempty]]
  simpa only [PowerSeries.monomial_eq_C_mul_X_pow] using
    (oneSidedPentagonalSeries R).hasSum_of_monomials_self

/-- `tsum` bridge `oneSidedPentagonalSeries R = ∑' n : ℕ, (-1)^n • X^{n(3n-1)/2}`. -/
theorem oneSidedPentagonalSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    oneSidedPentagonalSeries R =
      ∑' n : ℕ, (-1 : R) ^ n • (PowerSeries.X : R⟦X⟧) ^ (n * (3 * n - 1) / 2) :=
  (hasSum_oneSidedPentagonalSeries R).tsum_eq.symm

/-- Counterexample to the one-sided summation $\sum_{n=0}^\infty (-1)^n q^{n(3n-1)/2}$ for $f_1 =
(q; q)_\infty$: at degree $2$, $[X^2]\,f_1 = -1$ whereas $[X^2]\,\mathrm{oneSidedPentagonalSeries}
= 0$. -/
theorem errata_eq_2_4_one_sided_ne :
    PowerSeries.coeff 2 (eulerProd ℤ 1) = -1 ∧
      PowerSeries.coeff 2 (oneSidedPentagonalSeries ℤ) = 0 ∧
      eulerProd ℤ 1 ≠ oneSidedPentagonalSeries ℤ := by
  have hf1 : PowerSeries.coeff 2 (eulerProd ℤ 1) = -1 := by
    rw [eulerProd_one, ← pentagonal_neg_one_eq_two, PowerSeries.coeff_pentagonalSeries_pentagonal]
    decide
  have hone : PowerSeries.coeff 2 (oneSidedPentagonalSeries ℤ) = 0 := by
    rw [coeff_oneSidedPentagonalSeries]; decide
  exact ⟨hf1, hone, fun h ↦ by have := congrArg (PowerSeries.coeff 2) h; omega⟩

/-- Topological `tsum` form of `errata_eq_2_4_one_sided_ne` in `ℤ⟦X⟧`. -/
theorem errata_eq_2_4_tsum_ne :
    PowerSeries.coeff 2 (eulerProd ℤ 1) = -1 ∧
      PowerSeries.coeff 2
        (∑' n : ℕ, (-1 : ℤ) ^ n • (PowerSeries.X : ℤ⟦X⟧) ^ (n * (3 * n - 1) / 2)) = 0 ∧
      eulerProd ℤ 1 ≠
        ∑' n : ℕ, (-1 : ℤ) ^ n • (PowerSeries.X : ℤ⟦X⟧) ^ (n * (3 * n - 1) / 2) := by
  have hsum : HasSum (fun n : ℕ ↦ (-1 : ℤ) ^ n • (PowerSeries.X : ℤ⟦X⟧) ^ (n * (3 * n - 1) / 2))
      (oneSidedPentagonalSeries ℤ) :=
    (hasSum_oneSidedPentagonalSeries ℤ).congr_fun fun n ↦ by
      rw [zsmul_eq_mul, PowerSeries.smul_eq_C_mul]; simp
  rw [hsum.tsum_eq]; exact errata_eq_2_4_one_sided_ne

/-- Generalized pentagonal witness at `n = 2`: `2 = pentagonal (-1) ∈ Set.range pentagonal` and
`a_{2, 5}(4 * 2) % 2 = 1`, whereas `n * (3 * n - 1) / 2 ≠ 2` for every `n : ℕ`. -/
theorem two_mem_range_pentagonal_and_not_nat :
    2 ∈ Set.range pentagonal ∧
      (∀ n : ℕ, n * (3 * n - 1) / 2 ≠ 2) ∧
      regDistinctCount 2 5 (4 * 2) % 2 = 1 := by
  refine ⟨⟨-1, pentagonal_neg_one_eq_two⟩, fun n hn ↦ ?_, ?_⟩
  · rw [nat_pentagonal_eq, ← pentagonal_neg_one_eq_two, pentagonal_inj] at hn; omega
  · rw [show 4 * 2 = 8 from rfl, regDistinctCount_two_five_eight]

end RamanujanTheta

/-! ### 5. Coefficientwise Congruences (`SeriesModEq`), `(ZMod m)⟦X⟧` Bridges, and Frobenius -/

section SeriesModEq

/-- Coefficientwise congruence modulo `m` between integral formal power series `f, g : ℤ⟦X⟧`. -/
def SeriesModEq (m : ℕ) (f g : ℤ⟦X⟧) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n f ≡ PowerSeries.coeff n g [ZMOD (m : ℤ)]

/-- Definitional unfolding of `SeriesModEq`. -/
theorem seriesModEq_def (m : ℕ) (f g : ℤ⟦X⟧) :
    SeriesModEq m f g ↔ ∀ n : ℕ, PowerSeries.coeff n f ≡ PowerSeries.coeff n g [ZMOD (m : ℤ)] := by
  rfl

/-- Extracting the `n`-th coefficient congruence from `SeriesModEq m f g`. -/
theorem SeriesModEq.coeff {m : ℕ} {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) (n : ℕ) :
    PowerSeries.coeff n f ≡ PowerSeries.coeff n g [ZMOD (m : ℤ)] := h n

/-- Reflexivity of `SeriesModEq m`. -/
@[refl] theorem SeriesModEq.refl (m : ℕ) (f : ℤ⟦X⟧) : SeriesModEq m f f := fun _ ↦ Int.ModEq.refl _

/-- Equality of formal power series implies `SeriesModEq m`. -/
theorem SeriesModEq.of_eq {m : ℕ} {f g : ℤ⟦X⟧} (h : f = g) : SeriesModEq m f g :=
  h ▸ SeriesModEq.refl m f

/-- Symmetry of `SeriesModEq m`. -/
@[symm] theorem SeriesModEq.symm {m : ℕ} {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) : SeriesModEq m g f :=
  fun n ↦ (h n).symm

/-- Transitivity of `SeriesModEq m`. -/
@[trans] theorem SeriesModEq.trans {m : ℕ} {f g k : ℤ⟦X⟧}
    (h₁ : SeriesModEq m f g) (h₂ : SeriesModEq m g k) : SeriesModEq m f k :=
  fun n ↦ (h₁ n).trans (h₂ n)

/-- `Trans` instance enabling `calc` chains with `SeriesModEq m`. -/
instance instTransSeriesModEq (m : ℕ) :
    Trans (SeriesModEq m) (SeriesModEq m) (SeriesModEq m) := ⟨SeriesModEq.trans⟩

/-- Coarsening the modulus along `d ∣ m` preserves `SeriesModEq`. -/
theorem SeriesModEq.of_dvd {m d : ℕ} (hd : d ∣ m) {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) :
    SeriesModEq d f g :=
  fun n ↦ Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) (h n)

/-- Equivalence between `SeriesModEq m f g` in `ℤ⟦X⟧` and equality of reductions in `(ZMod m)⟦X⟧`.
-/
theorem seriesModEq_iff_map_zmod (m : ℕ) (f g : ℤ⟦X⟧) :
    SeriesModEq m f g ↔
      PowerSeries.map (Int.castRingHom (ZMod m)) f =
        PowerSeries.map (Int.castRingHom (ZMod m)) g := by
  rw [PowerSeries.ext_iff, seriesModEq_def]
  exact forall_congr' fun n ↦ by
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]

/-- Addition preserves `SeriesModEq m`. -/
theorem SeriesModEq.add {m : ℕ} {f₁ g₁ f₂ g₂ : ℤ⟦X⟧}
    (h₁ : SeriesModEq m f₁ g₁) (h₂ : SeriesModEq m f₂ g₂) : SeriesModEq m (f₁ + f₂) (g₁ + g₂) := by
  rw [seriesModEq_iff_map_zmod] at h₁ h₂ ⊢; simp [map_add, h₁, h₂]

/-- Negation preserves `SeriesModEq m`. -/
theorem SeriesModEq.neg {m : ℕ} {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) : SeriesModEq m (-f) (-g) := by
  rw [seriesModEq_iff_map_zmod] at h ⊢; simp [map_neg, h]

/-- Subtraction preserves `SeriesModEq m`. -/
theorem SeriesModEq.sub {m : ℕ} {f₁ g₁ f₂ g₂ : ℤ⟦X⟧}
    (h₁ : SeriesModEq m f₁ g₁) (h₂ : SeriesModEq m f₂ g₂) : SeriesModEq m (f₁ - f₂) (g₁ - g₂) := by
  rw [seriesModEq_iff_map_zmod] at h₁ h₂ ⊢; simp [map_sub, h₁, h₂]

/-- Multiplication preserves `SeriesModEq m`. -/
theorem SeriesModEq.mul {m : ℕ} {f₁ g₁ f₂ g₂ : ℤ⟦X⟧}
    (h₁ : SeriesModEq m f₁ g₁) (h₂ : SeriesModEq m f₂ g₂) : SeriesModEq m (f₁ * f₂) (g₁ * g₂) := by
  rw [seriesModEq_iff_map_zmod] at h₁ h₂ ⊢; simp [map_mul, h₁, h₂]

/-- Exponentiation preserves `SeriesModEq m`. -/
theorem SeriesModEq.pow {m : ℕ} {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) (k : ℕ) :
    SeriesModEq m (f ^ k) (g ^ k) := by
  rw [seriesModEq_iff_map_zmod] at h ⊢; simp [map_pow, h]

/-- Finite summation preserves `SeriesModEq m`. -/
theorem SeriesModEq.sum {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → ℤ⟦X⟧}
    (h : ∀ i ∈ s, SeriesModEq m (f i) (g i)) : SeriesModEq m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [seriesModEq_iff_map_zmod, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (seriesModEq_iff_map_zmod m _ _).mp (h i hi)

/-- `Ring.inverse` on units in `ℤ⟦X⟧` preserves `SeriesModEq m`. -/
theorem SeriesModEq.ringInverse {m : ℕ} {f g : ℤ⟦X⟧}
    (hf : IsUnit f) (hg : IsUnit g) (h : SeriesModEq m f g) :
    SeriesModEq m (Ring.inverse f) (Ring.inverse g) := by
  rw [seriesModEq_iff_map_zmod] at h ⊢
  rw [map_ringInverse_of_isUnit _ hf, map_ringInverse_of_isUnit _ hg, h]

/-- Dilation `PowerSeries.expand` preserves `SeriesModEq m`. -/
theorem SeriesModEq.expand {m k : ℕ} (hk : k ≠ 0) {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) :
    SeriesModEq m (PowerSeries.expand k hk f) (PowerSeries.expand k hk g) := by
  rw [seriesModEq_iff_map_zmod] at h ⊢; rw [PowerSeries.map_expand, PowerSeries.map_expand, h]

/-- Arithmetic-progression dissection `PowerSeries.dissect` preserves `SeriesModEq m`. -/
theorem SeriesModEq.dissect {m : ℕ} (k r : ℕ) {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) :
    SeriesModEq m (PowerSeries.dissect k r f) (PowerSeries.dissect k r g) :=
  fun n ↦ by simpa only [PowerSeries.coeff_dissect] using h (k * n + r)

/-- Variable rescaling `PowerSeries.rescale` preserves `SeriesModEq m`. -/
theorem SeriesModEq.rescale {m : ℕ} (a : ℤ) {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) :
    SeriesModEq m (PowerSeries.rescale a f) (PowerSeries.rescale a g) :=
  fun n ↦ by simp only [PowerSeries.coeff_rescale]; exact (Int.ModEq.refl (a ^ n)).mul (h n)

/-- Scaling both series and the modulus by `2`: if `f ≡ g (mod m)`, then `2 * f ≡ 2 * g (mod 2m)`.
-/
theorem seriesModEq_two_mul_of_mod_two {m : ℕ} {f g : ℤ⟦X⟧} (h : SeriesModEq m f g) :
    SeriesModEq (2 * m) (2 * f) (2 * g) := fun n ↦ by
  have hdvd : (m : ℤ) ∣ PowerSeries.coeff n g - PowerSeries.coeff n f := Int.modEq_iff_dvd.mp (h n)
  rw [Int.modEq_iff_dvd, Nat.cast_mul, Nat.cast_ofNat]
  have hc : ∀ u : ℤ⟦X⟧, PowerSeries.coeff n (2 * u) = 2 * PowerSeries.coeff n u := fun u ↦ by
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul]
  rw [hc, hc, ← mul_sub]; exact mul_dvd_mul_left (2 : ℤ) hdvd

/-- A congruence modulo `2` lifts upon multiplying by `2` to a congruence modulo `4`. -/
theorem seriesModEq_four_of_two {f g : ℤ⟦X⟧} (h : SeriesModEq 2 f g) :
    SeriesModEq 4 (2 * f) (2 * g) := seriesModEq_two_mul_of_mod_two h

/-- Modulo `2`, negation is the identity on `ℤ⟦X⟧`. -/
theorem seriesModEq_two_neg_self (f : ℤ⟦X⟧) : SeriesModEq 2 (-f) f := fun n ↦ by
  rw [map_neg, Int.modEq_iff_dvd]; exact ⟨PowerSeries.coeff n f, by ring⟩

/-- Modulo `2`, subtraction agrees with addition on `ℤ⟦X⟧`. -/
theorem seriesModEq_two_sub_eq_add (f g : ℤ⟦X⟧) : SeriesModEq 2 (f - g) (f + g) := by
  rw [sub_eq_add_neg]; exact (SeriesModEq.refl 2 f).add (seriesModEq_two_neg_self g)

/-- Modulo `2`, any multiple `2 * f` is congruent to `0`. -/
theorem seriesModEq_two_two_mul_zero (f : ℤ⟦X⟧) : SeriesModEq 2 (2 * f) 0 := by
  simpa using seriesModEq_two_mul_of_mod_two (m := 1) (f := f) (g := 0) (fun _ ↦ Int.modEq_one)

/-- Modulo `4`, `-(2 * f) ≡ 2 * f`. -/
theorem seriesModEq_four_neg_two_mul (f : ℤ⟦X⟧) : SeriesModEq 4 (-(2 * f)) (2 * f) := by
  simpa using seriesModEq_four_of_two (seriesModEq_two_neg_self f)

private theorem zmod_two_frobenius_eq_id : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by
  ext x; fin_cases x <;> rfl

/-- Squaring identity `f ^ 2 = expand 2 f` in `(ZMod 2)⟦X⟧`. -/
theorem sq_eq_expand_two_zmod_two (f : (ZMod 2)⟦X⟧) :
    f ^ 2 = PowerSeries.expand 2 (NeZero.ne 2) f := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← PowerSeries.map_frobenius_expand 2 (NeZero.ne 2) (f := f), zmod_two_frobenius_eq_id,
    PowerSeries.map_id]; rfl

/-- Modulo-`2` squaring congruence `f ^ 2 ≡ expand 2 f (mod 2)` in `ℤ⟦X⟧`. -/
theorem seriesModEq_two_sq_expand (f : ℤ⟦X⟧) :
    SeriesModEq 2 (f ^ 2) (PowerSeries.expand 2 (NeZero.ne 2) f) := by
  rw [seriesModEq_iff_map_zmod, map_pow, sq_eq_expand_two_zmod_two, PowerSeries.map_expand]

/-- Squaring law `eulerProd (ZMod 2) t ^ 2 = eulerProd (ZMod 2) (2 * t)` in `(ZMod 2)⟦X⟧`. -/
@[simp] theorem eulerProd_zmod_two_sq (t : ℕ) :
    eulerProd (ZMod 2) t ^ 2 = eulerProd (ZMod 2) (2 * t) := by
  rw [sq_eq_expand_two_zmod_two, expand_eulerProd]

/-- Even-power law `eulerProd (ZMod 2) t ^ (2 * m) = eulerProd (ZMod 2) (2 * t) ^ m` in
`(ZMod 2)⟦X⟧`. -/
theorem eulerProd_zmod_two_pow_two_mul (t m : ℕ) :
    eulerProd (ZMod 2) t ^ (2 * m) = eulerProd (ZMod 2) (2 * t) ^ m := by
  rw [pow_mul, eulerProd_zmod_two_sq]

/-- Unguarded modulo-`2` squaring congruence `f_t^2 ≡ f_{2t} (mod 2)` for all `t : ℕ`. -/
theorem eulerProd_sq_mod_two (t : ℕ) : SeriesModEq 2 (eulerProd ℤ t ^ 2) (eulerProd ℤ (2 * t)) := by
  rw [seriesModEq_iff_map_zmod, map_pow, map_eulerProd, map_eulerProd, eulerProd_zmod_two_sq]

/-- Unguarded modulo-`2` even-power congruence `f_t^{2m} ≡ f_{2t}^m (mod 2)` for all `t m : ℕ`. -/
theorem eulerProd_pow_two_mul_mod_two_all (t m : ℕ) :
    SeriesModEq 2 (eulerProd ℤ t ^ (2 * m)) (eulerProd ℤ (2 * t) ^ m) := by
  rw [seriesModEq_iff_map_zmod, map_pow, map_pow, map_eulerProd, map_eulerProd,
    eulerProd_zmod_two_pow_two_mul]

/-- Modulo-`2` Euler-product congruence $f_t^{2m} \equiv f_{2t}^m \pmod{2}$ for positive integers
$t, m \ge 1$. -/
theorem eulerProd_pow_two_mul_mod_two {t m : ℕ} (ht : 0 < t) (hm : 0 < m) :
    SeriesModEq 2 (eulerProd ℤ t ^ (2 * m)) (eulerProd ℤ (2 * t) ^ m) := by
  have hbase : SeriesModEq 2 (eulerProd ℤ t ^ 2) (eulerProd ℤ (2 * t)) := by
    rw [seriesModEq_iff_map_zmod, map_pow, map_eulerProd, map_eulerProd,
      eulerProd_of_ne_zero (ZMod 2) ht.ne',
      eulerProd_of_ne_zero (ZMod 2) (mul_ne_zero two_ne_zero ht.ne'),
      sq_eq_expand_two_zmod_two, PowerSeries.expand_mul]
  refine Nat.le_induction ?_ ?_ m (Nat.succ_le_of_lt hm)
  · simpa using hbase
  · intro k _ ih; rw [Nat.mul_succ, pow_add, pow_succ]; exact ih.mul hbase

end SeriesModEq

end Papers.arxiv_2104_05303
