module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril and Sergey Kirgizov,
   "Lattice paths with a first return decomposition constrained by the maximal height of a
   pattern", arXiv:2110.02831 (v1), https://arxiv.org/abs/2110.02831. Original paper copyright
   (c) 2021 Jean-Luc Baril and Sergey Kirgizov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Motzkin

/-!
# Combinatorial Generating Series and the Anchored Nonlinear Möbius Recurrence

This module formalizes Section 1 (combinatorial classes, statistics, fiber generating series, and
coefficientwise / product-topology convergence) and Section 2 (the anchored nonlinear recurrence,
its Möbius linearization, quadratic limit equation, and closed-form formal square-root solution) of
Jean-Luc Baril and Sergey Kirgizov, *Lattice paths with a first return decomposition constrained by
the maximal height of a pattern* (`arXiv:2110.02831v2`).

Given an integer anchor `r : ℕ`, parameters `p, q`, and a sequence `(A_k)_{k ≥ 0}` satisfying
$$A_k = p \, A_{k-1} \Bigl(q + \sum_{i=0}^k A_i\Bigr) \qquad (k \ge r + 1),$$
with partial sums $B_k = \sum_{i=0}^k A_i$, anchor term $u = A_r$, and pre-anchor sum
$v = B_r - A_r = \sum_{i=0}^{r-1} A_i$, the sequence $(B_k)_{k \ge r}$ satisfies a cleared
first-order Möbius recurrence $(c + d B_{k-1}) B_k = a + b B_{k-1}$ whenever $1 - A_k p$ is regular
for $k \ge r$. Passing to the limit $S = \lim_{k \to \infty} B_k$ yields the quadratic functional
equation $d S^2 + (c - b) S - a = 0$, and in `R⟦X⟧` with `constantCoeff p = 0` and `2` invertible in
`R`, selects the canonical formal square-root branch
$2 d S = -(c - b) - \sqrt{(c - b)^2 + 4 d a}$.

## Main declarations

- **Section 1 — Partial sums, combinatorial classes, statistics, and generating series**:
  - `partialSeriesSum`, `partialSeriesSum_zero`, `partialSeriesSum_succ`,
    `partialSeriesSum_sub_pred`, `partialSeriesSum_sub_last`: finite partial sums
    $B_k = \sum_{i=0}^k A_i$.
  - `classSeries`, `statFiberSeries`: ordinary generating series of a combinatorial class
    `(α, ℓ)` with finite size fibers and its statistic fibers `s a = k`.
  - `exists_coeff_statFiberSeries_eq_zero_and_partialSeriesSum_eq`,
    `tendsto_partialSeriesSum_statFiberSeries`, `hasSum_statFiberSeries`: coefficientwise
    stabilization and convergence $A(X) = \lim_{k \to \infty} B_k(X) = \sum_{k \ge 0} A_k(X)$ in
    `PowerSeries.WithPiTopology` for any topological space structure on `R`.
- **Section 2 — Anchored nonlinear recurrence, Möbius linearization, and radical solver**:
  - `IsAnchoredMobiusRecurrence`, `IsAnchoredMobiusRecurrence.eq_of_isRegular`,
    `anchoredRecurrenceSol`, `eq_of_isAnchoredMobiusRecurrence`,
    `existsUnique_isAnchoredMobiusRecurrence`: recurrence predicate, canonical `R⟦X⟧` constructor
    for `constantCoeff p = 0`, and uniqueness.
  - `mobiusA`, `mobiusB`, `mobiusC`, `mobiusD`, `mobius_step_identity`: the four Möbius
    coefficients $a, b, c, d$ and universal polynomial step identity.
  - `mobius_recurrence_cleared`, `partialSeriesSum_eq_div`, `partialSeriesSum_eq_mul_invOfUnit`,
    `partialSeriesSum_eq_mul_ringInverse`: cleared-denominator, field-fraction, and `PowerSeries`
    unit-inverse forms of $B_k = (a + b B_{k-1}) / (c + d B_{k-1})$.
  - `mobius_quadratic_eq_zero_of_tendsto`, `eval_mobius_quadratic_eq_zero_of_tendsto`,
    `mobius_quadratic_eq_zero_of_hasSum`, `mobius_quadratic_eq_zero`,
    `eval_mobius_quadratic_eq_zero`: topological and purely algebraic formal-power-series forms of
    $d S^2 + (c - b) S - a = 0$.
  - `mobiusDiscriminant`, `two_mul_mobiusD_mul_eq_of_quadratic_eq_zero`,
    `two_mul_mobiusD_mul_eq_sub_posSqrt`, `two_mul_mobiusD_mul_classSeries_eq_sub_posSqrt`:
    discriminant $\Delta$, constant term `1`, and closed-form `PowerSeries.posSqrt` solver.
  - `heightConstrainedDyckSeries`, `anchoredLimitSeries_heightConstrainedDyckSeries`,
    `eq_motzkinSeries_of_heightConstrainedDyck`: concrete non-degenerate specialization
    (`r = 0, p = X, q = 0, D_0 = 1`) recovering `PowerSeries.motzkinSeries R`.

## Source correspondence

- `arXiv:2110.02831v2`:
  - Section 1 (combinatorial classes $\mathcal{A}$, statistics $s : \mathcal{A} \to \mathbb{N}$,
    generating series $A(x)$ and $A_k(x)$, partial sums $B_k(x)$): `partialSeriesSum`,
    `classSeries`, `statFiberSeries`,
    `exists_coeff_statFiberSeries_eq_zero_and_partialSeriesSum_eq`,
    `tendsto_partialSeriesSum_statFiberSeries`, `hasSum_statFiberSeries`.
  - Section 1, Eq. `` (height-constrained Dyck recurrence
    $D_k = x D_{k-1} \sum_{i=0}^k D_i$, $D_0 = 1$, Motzkin generating series):
    `heightConstrainedDyckSeries`, `anchoredLimitSeries_heightConstrainedDyckSeries`,
    `eq_motzkinSeries_of_heightConstrainedDyck`, `hasSum_heightConstrainedDyckSeries`.
  - Section 1, Eq. `` (general anchored recurrence):
    `IsAnchoredMobiusRecurrence`, `anchoredRecurrenceSol`, `eq_of_isAnchoredMobiusRecurrence`,
    `existsUnique_isAnchoredMobiusRecurrence`.
  - Section 2, Theorem ``, Eq. ``, Eq. ``:
    `mobiusA`, `mobiusB`, `mobiusC`, `mobiusD`, `mobius_step_identity`, `mobius_recurrence_cleared`,
    `partialSeriesSum_eq_div`, `isUnit_one_sub_mul_of_constantCoeff_eq_zero`, `isUnit_mobius_denom`,
    `partialSeriesSum_eq_mul_invOfUnit`, `partialSeriesSum_eq_mul_ringInverse`,
    `mobius_quadratic_eq_zero_of_tendsto`, `eval_mobius_quadratic_eq_zero_of_tendsto`,
    `mobius_quadratic_eq_zero_of_hasSum`, `eval_mobius_quadratic_eq_zero_of_hasSum`,
    `mobius_quadratic_eq_zero`, `eval_mobius_quadratic_eq_zero`, `mobiusDiscriminant`,
    `constantCoeff_mobiusDiscriminant`, `two_mul_mobiusD_mul_eq_sub_posSqrt`,
    `two_mul_mobiusD_mul_classSeries_eq_sub_posSqrt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02831

open PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Finite partial sums, anchored Möbius recurrence, and general algebraic linearization -/

section PartialSeriesSumMonoid

variable {R : Type*} [AddCommMonoid R]

/-- The finite partial sum $B_k = \sum_{i=0}^k A_i$ of a sequence `A : ℕ → R` in an additive
commutative monoid `R`. -/
def partialSeriesSum (A : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), A i

/-- Definitional unfolding of `partialSeriesSum`. -/
theorem partialSeriesSum_def (A : ℕ → R) (k : ℕ) :
    partialSeriesSum A k = ∑ i ∈ Finset.range (k + 1), A i := rfl

/-- At `k = 0`, `partialSeriesSum A 0` equals `A 0`. -/
@[simp, grind =]
theorem partialSeriesSum_zero (A : ℕ → R) : partialSeriesSum A 0 = A 0 := by
  simp [partialSeriesSum]

/-- Successor recurrence `partialSeriesSum A (k + 1) = partialSeriesSum A k + A (k + 1)`. -/
@[simp, grind =]
theorem partialSeriesSum_succ (A : ℕ → R) (k : ℕ) :
    partialSeriesSum A (k + 1) = partialSeriesSum A k + A (k + 1) := by
  rw [partialSeriesSum, Finset.sum_range_succ, ← partialSeriesSum]

/-- Additive monoid homomorphisms commute with `partialSeriesSum`. -/
theorem map_partialSeriesSum {S : Type*} [AddCommMonoid S] {F : Type*} [FunLike F R S]
    [AddMonoidHomClass F R S] (f : F) (A : ℕ → R) (k : ℕ) :
    f (partialSeriesSum A k) = partialSeriesSum (fun i ↦ f (A i)) k :=
  map_sum f A (Finset.range (k + 1))

/-- Congruence of `partialSeriesSum` under pointwise agreement on `i ≤ k`. -/
theorem partialSeriesSum_congr {A₁ A₂ : ℕ → R} {k : ℕ} (h : ∀ i ≤ k, A₁ i = A₂ i) :
    partialSeriesSum A₁ k = partialSeriesSum A₂ k :=
  Finset.sum_congr rfl fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

end PartialSeriesSumMonoid

section PartialSeriesSumGroup

variable {R : Type*} [AddCommGroup R]

/-- Consecutive partial sums satisfy `partialSeriesSum A k - partialSeriesSum A (k - 1) = A k`
whenever `k ≥ 1`. -/
@[simp, grind =]
theorem partialSeriesSum_sub_pred (A : ℕ → R) {k : ℕ} (hk : k ≥ 1) :
    partialSeriesSum A k - partialSeriesSum A (k - 1) = A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

/-- Subtracting the anchor term `A r` from `partialSeriesSum A r` recovers the pre-anchor sum
$\sum_{i=0}^{r-1} A_i$. -/
theorem partialSeriesSum_sub_last (A : ℕ → R) (r : ℕ) :
    partialSeriesSum A r - A r = ∑ i ∈ Finset.range r, A i := by
  rw [partialSeriesSum_def, Finset.sum_range_succ, add_sub_cancel_right]

end PartialSeriesSumGroup

section RecurrenceSemiring

variable {R : Type*} [Semiring R]

/-- Predicate asserting that `A : ℕ → R` satisfies the nonlinear first-return recurrence
`A k = p * A (k - 1) * (q + partialSeriesSum A k)` for every `k ≥ r + 1`. -/
def IsAnchoredMobiusRecurrence (r : ℕ) (p q : R) (A : ℕ → R) : Prop :=
  ∀ k ≥ r + 1, A k = p * A (k - 1) * (q + partialSeriesSum A k)

/-- Definitional unfolding of `IsAnchoredMobiusRecurrence`. -/
theorem isAnchoredMobiusRecurrence_def (r : ℕ) (p q : R) (A : ℕ → R) :
    IsAnchoredMobiusRecurrence r p q A =
      ∀ k ≥ r + 1, A k = p * A (k - 1) * (q + partialSeriesSum A k) := rfl

/-- Characterization of `IsAnchoredMobiusRecurrence` for `k ≥ r + 1`. -/
@[grind =]
theorem isAnchoredMobiusRecurrence_iff {r : ℕ} {p q : R} {A : ℕ → R} :
    IsAnchoredMobiusRecurrence r p q A ↔
      ∀ k ≥ r + 1, A k = p * A (k - 1) * (q + partialSeriesSum A k) := Iff.rfl

/-- Shifted index characterization of `IsAnchoredMobiusRecurrence` in terms of
`k ≥ r`. -/
theorem isAnchoredMobiusRecurrence_iff_succ {r : ℕ} {p q : R} {A : ℕ → R} :
    IsAnchoredMobiusRecurrence r p q A ↔
      ∀ k ≥ r, A (k + 1) = p * A k * (q + partialSeriesSum A (k + 1)) := by
  constructor
  · intro h k hk
    exact h (k + 1) (Nat.add_le_add_right hk 1)
  · intro h k hk
    cases k with
    | zero => omega
    | succ m => simpa using h m (by omega)

/-- Elimination step for `IsAnchoredMobiusRecurrence` at `k ≥ r + 1`. -/
theorem IsAnchoredMobiusRecurrence.apply {r : ℕ} {p q : R} {A : ℕ → R}
    (h : IsAnchoredMobiusRecurrence r p q A) {k : ℕ} (hk : k ≥ r + 1) :
    A k = p * A (k - 1) * (q + partialSeriesSum A k) :=
  h k hk

/-- Elimination step for `IsAnchoredMobiusRecurrence` at `k + 1` for `k ≥ r`. -/
theorem IsAnchoredMobiusRecurrence.apply_succ {r : ℕ} {p q : R} {A : ℕ → R}
    (h : IsAnchoredMobiusRecurrence r p q A) {k : ℕ} (hk : k ≥ r) :
    A (k + 1) = p * A k * (q + partialSeriesSum A (k + 1)) :=
  isAnchoredMobiusRecurrence_iff_succ.mp h k hk

/-- Semiring homomorphisms preserve `IsAnchoredMobiusRecurrence`. -/
theorem IsAnchoredMobiusRecurrence.map {S : Type*} [Semiring S] (φ : R →+* S)
    {r : ℕ} {p q : R} {A : ℕ → R} (h : IsAnchoredMobiusRecurrence r p q A) :
    IsAnchoredMobiusRecurrence r (φ p) (φ q) (fun k ↦ φ (A k)) := by
  intro k hk
  have hk' := congrArg φ (h k hk)
  simpa [map_partialSeriesSum] using hk'

end RecurrenceSemiring

section MobiusCommRing

variable {R : Type*} [CommRing R]

/-- First Möbius numerator coefficient $a = p^2 q v (q + u + v) - p q u - u - v$. -/
def mobiusA (p q u v : R) : R :=
  p ^ 2 * q * v * (q + u + v) - p * q * u - u - v

/-- Definitional unfolding of `mobiusA`. -/
theorem mobiusA_def (p q u v : R) :
    mobiusA p q u v = p ^ 2 * q * v * (q + u + v) - p * q * u - u - v := rfl

/-- Evaluation of `mobiusA` at `p = 0`. -/
@[simp, grind =]
theorem mobiusA_zero_left (q u v : R) : mobiusA 0 q u v = -u - v := by
  simp [mobiusA]

/-- Ring homomorphisms preserve `mobiusA`. -/
@[simp]
theorem map_mobiusA {S : Type*} [CommRing S] (φ : R →+* S) (p q u v : R) :
    φ (mobiusA p q u v) = mobiusA (φ p) (φ q) (φ u) (φ v) := by
  simp [mobiusA]

/-- Second Möbius numerator coefficient $b = -p (p q + 1) (q + v + u)$. -/
def mobiusB (p q u v : R) : R :=
  -p * (p * q + 1) * (q + v + u)

/-- Definitional unfolding of `mobiusB`. -/
theorem mobiusB_def (p q u v : R) :
    mobiusB p q u v = -p * (p * q + 1) * (q + v + u) := rfl

/-- Evaluation of `mobiusB` at `p = 0`. -/
@[simp, grind =]
theorem mobiusB_zero_left (q u v : R) : mobiusB 0 q u v = 0 := by
  simp [mobiusB]

/-- Ring homomorphisms preserve `mobiusB`. -/
@[simp]
theorem map_mobiusB {S : Type*} [CommRing S] (φ : R →+* S) (p q u v : R) :
    φ (mobiusB p q u v) = mobiusB (φ p) (φ q) (φ u) (φ v) := by
  simp [mobiusB]

/-- First Möbius denominator coefficient $c = -p^2 v (q + u + v) - q p - p v - 1$. -/
def mobiusC (p q u v : R) : R :=
  -p ^ 2 * v * (q + u + v) - q * p - p * v - 1

/-- Definitional unfolding of `mobiusC`. -/
theorem mobiusC_def (p q u v : R) :
    mobiusC p q u v = -p ^ 2 * v * (q + u + v) - q * p - p * v - 1 := rfl

/-- Evaluation of `mobiusC` at `p = 0`. -/
@[simp, grind =]
theorem mobiusC_zero_left (q u v : R) : mobiusC 0 q u v = -1 := by
  simp [mobiusC]

/-- Ring homomorphisms preserve `mobiusC`. -/
@[simp]
theorem map_mobiusC {S : Type*} [CommRing S] (φ : R →+* S) (p q u v : R) :
    φ (mobiusC p q u v) = mobiusC (φ p) (φ q) (φ u) (φ v) := by
  simp [mobiusC]

/-- Second Möbius denominator coefficient $d = p^2 (q + v + u)$. -/
def mobiusD (p q u v : R) : R :=
  p ^ 2 * (q + v + u)

/-- Definitional unfolding of `mobiusD`. -/
theorem mobiusD_def (p q u v : R) :
    mobiusD p q u v = p ^ 2 * (q + v + u) := rfl

/-- Evaluation of `mobiusD` at `p = 0`. -/
@[simp, grind =]
theorem mobiusD_zero_left (q u v : R) : mobiusD 0 q u v = 0 := by
  simp [mobiusD]

/-- Ring homomorphisms preserve `mobiusD`. -/
@[simp]
theorem map_mobiusD {S : Type*} [CommRing S] (φ : R →+* S) (p q u v : R) :
    φ (mobiusD p q u v) = mobiusD (φ p) (φ q) (φ u) (φ v) := by
  simp [mobiusD]

/-- Cleared-denominator step relation `(1 - A k * p) * partialSeriesSum A (k + 1) =
partialSeriesSum A k + p * q * A k` for any sequence satisfying
`IsAnchoredMobiusRecurrence r p q A` and `k ≥ r`. -/
theorem IsAnchoredMobiusRecurrence.one_sub_mul_partialSeriesSum_succ
    {r : ℕ} {p q : R} {A : ℕ → R} (hrec : IsAnchoredMobiusRecurrence r p q A)
    {k : ℕ} (hk : k ≥ r) :
    (1 - A k * p) * partialSeriesSum A (k + 1) = partialSeriesSum A k + p * q * A k := by
  have hstep := hrec.apply_succ hk
  have hsum : partialSeriesSum A (k + 1) = partialSeriesSum A k + A (k + 1) :=
    partialSeriesSum_succ A k
  linear_combination hstep + hsum

/-- Uniqueness of solutions to `IsAnchoredMobiusRecurrence r p q` over any commutative ring `R`
under regularity of `1 - A₁ k * p` for `k ≥ r`. -/
theorem IsAnchoredMobiusRecurrence.eq_of_isRegular
    {r : ℕ} {p q : R} {A₁ A₂ : ℕ → R}
    (h₁ : IsAnchoredMobiusRecurrence r p q A₁)
    (h₂ : IsAnchoredMobiusRecurrence r p q A₂)
    (hreg : ∀ k ≥ r, IsRegular (1 - A₁ k * p))
    (hinit : ∀ i ≤ r, A₁ i = A₂ i) :
    A₁ = A₂ := by
  funext n
  induction n using Nat.strong_induction_on with | _ n ih =>
  by_cases hnr : n ≤ r
  · exact hinit n hnr
  · push Not at hnr
    cases n with
    | zero => omega
    | succ k =>
      have hkr : k ≥ r := by omega
      have hak : A₁ k = A₂ k := ih k (Nat.lt_succ_self k)
      have hbk : partialSeriesSum A₁ k = partialSeriesSum A₂ k :=
        partialSeriesSum_congr fun i hi ↦ ih i (Nat.lt_succ_of_le hi)
      have heq₁ : (1 - A₁ k * p) * A₁ (k + 1) = p * A₁ k * (q + partialSeriesSum A₁ k) := by
        have hs₁ := h₁.apply_succ hkr
        rw [partialSeriesSum_succ] at hs₁
        linear_combination hs₁
      have heq₂ : (1 - A₁ k * p) * A₂ (k + 1) = p * A₁ k * (q + partialSeriesSum A₁ k) := by
        have hs₂ := h₂.apply_succ hkr
        rw [partialSeriesSum_succ, ← hak, ← hbk] at hs₂
        linear_combination hs₂
      exact (hreg k hkr).left (heq₁.trans heq₂.symm)

/-- Universal polynomial step identity propagating the cleared Möbius relation from `(S, T)` to
`(T, U)` over any commutative ring `R`. -/
theorem mobius_step_identity (p q u v S T : R) :
    (mobiusC p q u v + mobiusD p q u v * T) * (T + p * q * (T - S)) -
        (mobiusA p q u v + mobiusB p q u v * T) * (1 - p * (T - S)) =
      (mobiusC p q u v + mobiusD p q u v * S) * T -
        (mobiusA p q u v + mobiusB p q u v * S) := by
  rw [mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def]
  ring

/-- Cleared-denominator Möbius recurrence for partial sums: over any commutative ring `R`, if
`IsAnchoredMobiusRecurrence r p q A` holds and `1 - A k * p` is regular for all `k ≥ r`, then
`(c + d * B_{k-1}) * B_k = a + b * B_{k-1}` for every `k ≥ r + 1`, where `u = A r` and
`v = B_r - A r`. -/
theorem mobius_recurrence_cleared {r : ℕ} {p q : R} {A : ℕ → R}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hreg : ∀ k ≥ r, IsRegular (1 - A k * p))
    {k : ℕ} (hk : k ≥ r + 1) :
    (mobiusC p q (A r) (partialSeriesSum A r - A r) +
        mobiusD p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1)) *
      partialSeriesSum A k =
    mobiusA p q (A r) (partialSeriesSum A r - A r) +
      mobiusB p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    have hstep := hrec.one_sub_mul_partialSeriesSum_succ (le_refl r)
    have hbr : partialSeriesSum A r - A r + A r = partialSeriesSum A r :=
      sub_add_cancel (partialSeriesSum A r) (A r)
    rw [Nat.add_zero, Nat.add_sub_cancel]
    rw [mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def]
    linear_combination -(1 + p * (q + partialSeriesSum A r)) * hstep -
      (p ^ 2 * (q + (partialSeriesSum A r - A r) + A r) * partialSeriesSum A (r + 1) +
        p * (p * q + 1) * (q + (partialSeriesSum A r - A r) + A r)) * hbr
  | succ m ih =>
    let u : R := A r
    let v : R := partialSeriesSum A r - A r
    let n : ℕ := r + 1 + m
    have hnr : n ≥ r := by omega
    have hn1 : n ≥ 1 := by omega
    have hstep : (1 - A n * p) * partialSeriesSum A (n + 1) =
        partialSeriesSum A n + p * q * A n :=
      hrec.one_sub_mul_partialSeriesSum_succ hnr
    have hdiff : partialSeriesSum A n - partialSeriesSum A (n - 1) = A n :=
      partialSeriesSum_sub_pred A hn1
    have hid := mobius_step_identity p q u v (partialSeriesSum A (n - 1)) (partialSeriesSum A n)
    have hprev :
        (mobiusC p q u v + mobiusD p q u v * partialSeriesSum A (n - 1)) * partialSeriesSum A n -
          (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A (n - 1)) = 0 :=
      sub_eq_zero.mpr (ih (by omega))
    have hmul_zero :
        (1 - A n * p) *
          ((mobiusC p q u v + mobiusD p q u v * partialSeriesSum A n) *
              partialSeriesSum A (n + 1) -
            (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A n)) = 0 := by
      rw [hdiff] at hid
      linear_combination
        (mobiusC p q u v + mobiusD p q u v * partialSeriesSum A n) * hstep + hid + hprev
    have hzero :
        (mobiusC p q u v + mobiusD p q u v * partialSeriesSum A n) *
            partialSeriesSum A (n + 1) -
          (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A n) = 0 :=
      (hreg n hnr).left (hmul_zero.trans (mul_zero _).symm)
    have hidx : r + 1 + (m + 1) = n + 1 := by omega
    rw [hidx, Nat.add_sub_cancel]
    exact sub_eq_zero.mp hzero

end MobiusCommRing

section MobiusField

variable {K : Type*} [Field K]

/-- Fractional Möbius recurrence over a field `K`: if `IsAnchoredMobiusRecurrence r p q A` holds,
`1 - A j * p ≠ 0` for all `j ≥ r`, `k ≥ r + 1`, and the denominator `c + d * B_{k-1}` is nonzero,
then `B_k = (a + b * B_{k-1}) / (c + d * B_{k-1})`. -/
theorem partialSeriesSum_eq_div {r : ℕ} {p q : K} {A : ℕ → K}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hreg : ∀ j ≥ r, 1 - A j * p ≠ 0)
    {k : ℕ} (hk : k ≥ r + 1)
    (hden : mobiusC p q (A r) (partialSeriesSum A r - A r) +
      mobiusD p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1) ≠ 0) :
    partialSeriesSum A k =
      (mobiusA p q (A r) (partialSeriesSum A r - A r) +
        mobiusB p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1)) /
      (mobiusC p q (A r) (partialSeriesSum A r - A r) +
        mobiusD p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1)) := by
  have hcleared := mobius_recurrence_cleared hrec
    (fun j hj ↦ (hreg j hj).isUnit.isRegular) hk
  rw [eq_div_iff hden, mul_comm]
  exact hcleared

end MobiusField

section MobiusTopologicalLimit

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- Quadratic limit equation in any Hausdorff topological commutative ring `R`: if `A` satisfies
`IsAnchoredMobiusRecurrence r p q A`, `1 - A k * p` is regular for `k ≥ r`, and `partialSeriesSum A`
tends to `S`, then `d * S ^ 2 + (c - b) * S - a = 0`. -/
theorem mobius_quadratic_eq_zero_of_tendsto {r : ℕ} {p q S : R} {A : ℕ → R}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hreg : ∀ k ≥ r, IsRegular (1 - A k * p))
    (hlim : Filter.Tendsto (partialSeriesSum A) Filter.atTop (nhds S)) :
    mobiusD p q (A r) (partialSeriesSum A r - A r) * S ^ 2 +
      (mobiusC p q (A r) (partialSeriesSum A r - A r) -
        mobiusB p q (A r) (partialSeriesSum A r - A r)) * S -
      mobiusA p q (A r) (partialSeriesSum A r - A r) = 0 := by
  let u : R := A r
  let v : R := partialSeriesSum A r - A r
  have hlim₀ : Filter.Tendsto (fun m ↦ partialSeriesSum A (m + r)) Filter.atTop (nhds S) :=
    hlim.comp (Filter.tendsto_add_atTop_nat r)
  have hlim₁ : Filter.Tendsto (fun m ↦ partialSeriesSum A (m + (r + 1))) Filter.atTop (nhds S) :=
    hlim.comp (Filter.tendsto_add_atTop_nat (r + 1))
  have hseq_tendsto :
      Filter.Tendsto
        (fun m ↦
          (mobiusC p q u v + mobiusD p q u v * partialSeriesSum A (m + r)) *
              partialSeriesSum A (m + (r + 1)) -
            (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A (m + r)))
        Filter.atTop
        (nhds ((mobiusC p q u v + mobiusD p q u v * S) * S -
          (mobiusA p q u v + mobiusB p q u v * S))) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hlim₀)).mul hlim₁).sub
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim₀))
  have hseq_zero :
      (fun m : ℕ ↦
        (mobiusC p q u v + mobiusD p q u v * partialSeriesSum A (m + r)) *
            partialSeriesSum A (m + (r + 1)) -
          (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A (m + r))) =
      fun _ ↦ 0 := by
    funext m
    have hc := mobius_recurrence_cleared hrec hreg (k := m + (r + 1)) (by omega)
    have hsub : m + (r + 1) - 1 = m + r := by omega
    rw [hsub] at hc
    exact sub_eq_zero.mpr hc
  rw [hseq_zero] at hseq_tendsto
  have hlim_eq : (mobiusC p q u v + mobiusD p q u v * S) * S -
      (mobiusA p q u v + mobiusB p q u v * S) = 0 :=
    tendsto_nhds_unique hseq_tendsto tendsto_const_nhds
  linear_combination hlim_eq

/-- Polynomial evaluation form of `mobius_quadratic_eq_zero_of_tendsto`: `S` is a root of the
quadratic polynomial `C d * X ^ 2 + C (c - b) * X - C a`. -/
theorem eval_mobius_quadratic_eq_zero_of_tendsto {r : ℕ} {p q S : R} {A : ℕ → R}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hreg : ∀ k ≥ r, IsRegular (1 - A k * p))
    (hlim : Filter.Tendsto (partialSeriesSum A) Filter.atTop (nhds S)) :
    (Polynomial.C (mobiusD p q (A r) (partialSeriesSum A r - A r)) * Polynomial.X ^ 2 +
      Polynomial.C (mobiusC p q (A r) (partialSeriesSum A r - A r) -
        mobiusB p q (A r) (partialSeriesSum A r - A r)) * Polynomial.X -
      Polynomial.C (mobiusA p q (A r) (partialSeriesSum A r - A r))).eval S = 0 := by
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  exact mobius_quadratic_eq_zero_of_tendsto hrec hreg hlim

/-- Quadratic limit equation under `HasSum A S` in a Hausdorff topological commutative ring `R`. -/
theorem mobius_quadratic_eq_zero_of_hasSum {r : ℕ} {p q S : R} {A : ℕ → R}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hreg : ∀ k ≥ r, IsRegular (1 - A k * p))
    (hsum : HasSum A S) :
    mobiusD p q (A r) (partialSeriesSum A r - A r) * S ^ 2 +
      (mobiusC p q (A r) (partialSeriesSum A r - A r) -
        mobiusB p q (A r) (partialSeriesSum A r - A r)) * S -
      mobiusA p q (A r) (partialSeriesSum A r - A r) = 0 :=
  mobius_quadratic_eq_zero_of_tendsto hrec hreg
    (hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))

/-- Polynomial evaluation form of `mobius_quadratic_eq_zero_of_hasSum`. -/
theorem eval_mobius_quadratic_eq_zero_of_hasSum {r : ℕ} {p q S : R} {A : ℕ → R}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hreg : ∀ k ≥ r, IsRegular (1 - A k * p))
    (hsum : HasSum A S) :
    (Polynomial.C (mobiusD p q (A r) (partialSeriesSum A r - A r)) * Polynomial.X ^ 2 +
      Polynomial.C (mobiusC p q (A r) (partialSeriesSum A r - A r) -
        mobiusB p q (A r) (partialSeriesSum A r - A r)) * Polynomial.X -
      Polynomial.C (mobiusA p q (A r) (partialSeriesSum A r - A r))).eval S = 0 := by
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  exact mobius_quadratic_eq_zero_of_hasSum hrec hreg hsum

end MobiusTopologicalLimit

/-! ### Combinatorial generating series, formal-power-series Möbius solver, and radical branch -/

section CombinatorialSeries

variable {α : Type*}

/-- Ordinary generating series $A(X) = \sum_{n \ge 0} |\ell^{-1}(n)| X^n \in R\llbracket X
\rrbracket$ of a combinatorial class `(α, ℓ)` with finite size fibers over a semiring `R`. -/
noncomputable def classSeries (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) : R⟦X⟧ :=
  mk fun n ↦ ((hfin n).toFinset.card : R)

/-- Definitional unfolding of `classSeries`. -/
theorem classSeries_def (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) :
    classSeries R ℓ hfin = mk fun n ↦ ((hfin n).toFinset.card : R) := rfl

/-- The `n`-th coefficient of `classSeries R ℓ hfin` is the cast of the cardinality of
the size-`n` fiber `{a : α | ℓ a = n}`. -/
@[simp, grind =]
theorem coeff_classSeries (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (n : ℕ) :
    coeff n (classSeries R ℓ hfin) = ((hfin n).toFinset.card : R) :=
  coeff_mk n _

/-- The constant coefficient of `classSeries R ℓ hfin` counts objects of size `0`. -/
@[simp]
theorem constantCoeff_classSeries (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) :
    constantCoeff (classSeries R ℓ hfin) = ((hfin 0).toFinset.card : R) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_classSeries]

/-- Semiring homomorphisms preserve `classSeries`. -/
@[simp]
theorem map_classSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) :
    map φ (classSeries R ℓ hfin) = classSeries S ℓ hfin := by
  ext n
  simp

/-- Ordinary generating series $A_k(X) = \sum_{a \in \mathcal{A},\, s(a) = k} X^{\ell(a)} \in
R\llbracket X \rrbracket$ of the `k`-th fiber of a statistic `s : α → ℕ` on a combinatorial class
`(α, ℓ)`. -/
noncomputable def statFiberSeries (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (k : ℕ) : R⟦X⟧ :=
  mk fun n ↦
    (((hfin n).subset (fun _ ha ↦ ha.1) : {a : α | ℓ a = n ∧ s a = k}.Finite).toFinset.card : R)

/-- Definitional unfolding of `statFiberSeries`. -/
theorem statFiberSeries_def (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (k : ℕ) :
    statFiberSeries R ℓ hfin s k =
      mk fun n ↦
        (((hfin n).subset (fun _ ha ↦ ha.1) :
          {a : α | ℓ a = n ∧ s a = k}.Finite).toFinset.card : R) := rfl

private lemma statFiber_toFinset_eq_filter {ℓ : α → ℕ}
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (k n : ℕ)
    (hfk : {a : α | ℓ a = n ∧ s a = k}.Finite) :
    hfk.toFinset = ((hfin n).toFinset).filter (fun a ↦ s a = k) := by
  ext a
  simp

/-- The `n`-th coefficient of `statFiberSeries R ℓ hfin s k` counts elements of the
size-`n` fiber with statistic value `s a = k`. -/
@[simp, grind =]
theorem coeff_statFiberSeries (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (k n : ℕ) :
    coeff n (statFiberSeries R ℓ hfin s k) =
      ((((hfin n).toFinset).filter (fun a ↦ s a = k)).card : R) := by
  rw [statFiberSeries_def, coeff_mk, statFiber_toFinset_eq_filter hfin s k n]

/-- Proof-irrelevant fiber-finiteness formula for `coeff n (statFiberSeries R ℓ hfin s k)`. -/
theorem coeff_statFiberSeries_eq_toFinset_card (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (k n : ℕ)
    (hfk : {a : α | ℓ a = n ∧ s a = k}.Finite) :
    coeff n (statFiberSeries R ℓ hfin s k) = (hfk.toFinset.card : R) := by
  rw [coeff_statFiberSeries, statFiber_toFinset_eq_filter hfin s k n hfk]

/-- Semiring homomorphisms preserve `statFiberSeries`. -/
@[simp]
theorem map_statFiberSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (k : ℕ) :
    map φ (statFiberSeries R ℓ hfin s k) = statFiberSeries S ℓ hfin s k := by
  ext n
  simp

/-- Coefficient extraction commutes with `partialSeriesSum`. -/
@[simp]
theorem coeff_partialSeriesSum {R : Type*} [Semiring R] (A : ℕ → R⟦X⟧) (k n : ℕ) :
    coeff n (partialSeriesSum A k) = ∑ i ∈ Finset.range (k + 1), coeff n (A i) :=
  map_sum (coeff n) A (Finset.range (k + 1))

/-- For any `n : ℕ` and `k > ((hfin n).toFinset).sup s`, the `n`-th coefficient of
`statFiberSeries R ℓ hfin s k` vanishes. -/
theorem coeff_statFiberSeries_eq_zero_of_gt_sup (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) {n k : ℕ}
    (hk : ((hfin n).toFinset).sup s < k) :
    coeff n (statFiberSeries R ℓ hfin s k) = 0 := by
  rw [coeff_statFiberSeries]
  have hempty : ((hfin n).toFinset).filter (fun a ↦ s a = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha hsa
    have hle : s a ≤ ((hfin n).toFinset).sup s := Finset.le_sup ha
    omega
  simp [hempty]

/-- For any `n : ℕ` and `k ≥ ((hfin n).toFinset).sup s`, the `n`-th coefficient of the partial sum
`partialSeriesSum (statFiberSeries R ℓ hfin s) k` equals `coeff n (classSeries R ℓ hfin)`. -/
theorem coeff_partialSeriesSum_statFiberSeries_eq_of_ge_sup (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) {n k : ℕ}
    (hk : ((hfin n).toFinset).sup s ≤ k) :
    coeff n (partialSeriesSum (statFiberSeries R ℓ hfin s) k) =
      coeff n (classSeries R ℓ hfin) := by
  rw [coeff_partialSeriesSum, coeff_classSeries]
  have hcard : ((hfin n).toFinset).card =
      ∑ i ∈ Finset.range (k + 1), (((hfin n).toFinset).filter (fun a ↦ s a = i)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun a ha ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_range]
    have hle : s a ≤ ((hfin n).toFinset).sup s := Finset.le_sup ha
    omega
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_statFiberSeries]

/-- Coefficientwise eventual vanishing of `statFiberSeries` and stabilization of its partial sums to
`classSeries`: for every `n : ℕ`, there exists `K : ℕ` such that for all `k ≥ K`,
`coeff n (statFiberSeries R ℓ hfin s k) = 0` and
`coeff n (partialSeriesSum (statFiberSeries R ℓ hfin s) k) = coeff n (classSeries R ℓ hfin)`. -/
theorem exists_coeff_statFiberSeries_eq_zero_and_partialSeriesSum_eq
    (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (n : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      coeff n (statFiberSeries R ℓ hfin s k) = 0 ∧
      coeff n (partialSeriesSum (statFiberSeries R ℓ hfin s) k) =
        coeff n (classSeries R ℓ hfin) :=
  ⟨((hfin n).toFinset).sup s + 1, fun _ hk ↦
    ⟨coeff_statFiberSeries_eq_zero_of_gt_sup R ℓ hfin s (by omega),
      coeff_partialSeriesSum_statFiberSeries_eq_of_ge_sup R ℓ hfin s (by omega)⟩⟩

/-- For every degree `n : ℕ`, `coeff n (statFiberSeries R ℓ hfin s k)` vanishes for sufficiently
large `k`. -/
theorem exists_coeff_statFiberSeries_eq_zero (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (n : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, coeff n (statFiberSeries R ℓ hfin s k) = 0 :=
  ⟨((hfin n).toFinset).sup s + 1, fun _ hk ↦
    coeff_statFiberSeries_eq_zero_of_gt_sup R ℓ hfin s (by omega)⟩

/-- For every degree `n : ℕ`, `coeff n (partialSeriesSum (statFiberSeries R ℓ hfin s) k)` equals
`coeff n (classSeries R ℓ hfin)` for sufficiently large `k`. -/
theorem exists_coeff_partialSeriesSum_statFiberSeries_eq (R : Type*) [Semiring R] (ℓ : α → ℕ)
    (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) (n : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      coeff n (partialSeriesSum (statFiberSeries R ℓ hfin s) k) =
        coeff n (classSeries R ℓ hfin) :=
  ⟨((hfin n).toFinset).sup s, fun _ hk ↦
    coeff_partialSeriesSum_statFiberSeries_eq_of_ge_sup R ℓ hfin s hk⟩

/-- In the coefficientwise product topology `PowerSeries.WithPiTopology` (for any topological space
structure on `R`), the partial sums `B_k = partialSeriesSum (statFiberSeries R ℓ hfin s) k`
converge to `classSeries R ℓ hfin` as `k → ∞`. -/
theorem tendsto_partialSeriesSum_statFiberSeries (R : Type*) [Semiring R] [TopologicalSpace R]
    (ℓ : α → ℕ) (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) :
    Filter.Tendsto (partialSeriesSum (statFiberSeries R ℓ hfin s))
      Filter.atTop (nhds (classSeries R ℓ hfin)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  exact tendsto_atTop_of_eventually_const fun k (hk : ((hfin n).toFinset).sup s ≤ k) ↦
    coeff_partialSeriesSum_statFiberSeries_eq_of_ge_sup R ℓ hfin s hk

/-- In the coefficientwise product topology `PowerSeries.WithPiTopology` (for any topological space
structure on `R`), the infinite series $\sum_{k \ge 0} A_k(X)$ of statistic-fiber generating series
has sum `classSeries R ℓ hfin`. -/
theorem hasSum_statFiberSeries (R : Type*) [Semiring R] [TopologicalSpace R]
    (ℓ : α → ℕ) (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite) (s : α → ℕ) :
    HasSum (statFiberSeries R ℓ hfin s) (classSeries R ℓ hfin) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let K : ℕ := ((hfin n).toFinset).sup s
  have hfin_supp : ∀ k ∉ Finset.range (K + 1), coeff n (statFiberSeries R ℓ hfin s k) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact coeff_statFiberSeries_eq_zero_of_gt_sup R ℓ hfin s (by omega)
  have hsum_eq : ∑ i ∈ Finset.range (K + 1), coeff n (statFiberSeries R ℓ hfin s i) =
      coeff n (classSeries R ℓ hfin) := by
    rw [← coeff_partialSeriesSum]
    exact coeff_partialSeriesSum_statFiberSeries_eq_of_ge_sup R ℓ hfin s (le_refl K)
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hfin_supp

end CombinatorialSeries

section AnchoredPowerSeries

variable {R : Type*} [CommRing R]

/-- Whenever `constantCoeff p = 0`, `1 - A k * p` is a unit in `R⟦X⟧` for every `k : ℕ`. -/
theorem isUnit_one_sub_mul_of_constantCoeff_eq_zero {p : R⟦X⟧} (hp : constantCoeff p = 0)
    (A : ℕ → R⟦X⟧) (k : ℕ) : IsUnit (1 - A k * p) :=
  isUnit_iff_constantCoeff.mpr (by simp [hp])

/-- Canonical solution sequence `(A_k)_{k ≥ 0}` in `R⟦X⟧` to the anchored nonlinear recurrence
`A_k = p * A_{k-1} * (q + partialSeriesSum A k)` (`k ≥ r + 1`) with initial values `uInit i` for
`i ≤ r` when `constantCoeff p = 0`. -/
noncomputable def anchoredRecurrenceSol (r : ℕ) (p q : R⟦X⟧)
    (uInit : ℕ → R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => uInit 0
  | k + 1 =>
    if k + 1 ≤ r then uInit (k + 1)
    else
      let Ak := anchoredRecurrenceSol r p q uInit k
      let Bk := ∑ i ∈ (Finset.range (k + 1)).attach, anchoredRecurrenceSol r p q uInit i.1
      p * Ak * (q + Bk) * invOfUnit (1 - Ak * p) 1
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · exact Finset.mem_range.mp i.2

/-- On anchor indices `i ≤ r`, `anchoredRecurrenceSol r p q uInit i` agrees with `uInit i`. -/
@[simp, grind =]
theorem anchoredRecurrenceSol_of_le (r : ℕ) (p q : R⟦X⟧)
    (uInit : ℕ → R⟦X⟧) {i : ℕ} (hi : i ≤ r) :
    anchoredRecurrenceSol r p q uInit i = uInit i := by
  cases i with
  | zero => rw [anchoredRecurrenceSol]
  | succ k => rw [anchoredRecurrenceSol, ite_eq_left hi]

/-- Explicit step formula for `anchoredRecurrenceSol` at `k + 1` when `k ≥ r`. -/
theorem anchoredRecurrenceSol_succ_of_ge (r : ℕ) (p q : R⟦X⟧)
    (uInit : ℕ → R⟦X⟧) {k : ℕ} (hk : k ≥ r) :
    anchoredRecurrenceSol r p q uInit (k + 1) =
      p * anchoredRecurrenceSol r p q uInit k *
        (q + partialSeriesSum (anchoredRecurrenceSol r p q uInit) k) *
        invOfUnit (1 - anchoredRecurrenceSol r p q uInit k * p) 1 := by
  have hnot : ¬ k + 1 ≤ r := by omega
  rw [anchoredRecurrenceSol, ite_eq_right hnot]
  dsimp only
  rw [Finset.sum_attach (Finset.range (k + 1))
    (fun i ↦ anchoredRecurrenceSol r p q uInit i), ← partialSeriesSum_def]

/-- `anchoredRecurrenceSol r p q uInit` satisfies `IsAnchoredMobiusRecurrence r p q` whenever
`constantCoeff p = 0`. -/
@[simp, grind =]
theorem isAnchoredMobiusRecurrence_anchoredRecurrenceSol (r : ℕ) (p q : R⟦X⟧)
    (hp : constantCoeff p = 0) (uInit : ℕ → R⟦X⟧) :
    IsAnchoredMobiusRecurrence r p q (anchoredRecurrenceSol r p q uInit) := by
  rw [isAnchoredMobiusRecurrence_iff_succ]
  intro k hk
  let S := anchoredRecurrenceSol r p q uInit
  have hstep : S (k + 1) =
      p * S k * (q + partialSeriesSum S k) * invOfUnit (1 - S k * p) 1 :=
    anchoredRecurrenceSol_succ_of_ge r p q uInit hk
  have hc : constantCoeff (1 - S k * p) = ((1 : Rˣ) : R) := by
    simp [hp]
  have hmul : S (k + 1) * (1 - S k * p) = p * S k * (q + partialSeriesSum S k) := by
    calc
      S (k + 1) * (1 - S k * p)
          = p * S k * (q + partialSeriesSum S k) *
              (invOfUnit (1 - S k * p) 1 * (1 - S k * p)) := by
            rw [hstep]; ring
      _ = p * S k * (q + partialSeriesSum S k) := by
            rw [invOfUnit_mul _ 1 hc, mul_one]
  change S (k + 1) = p * S k * (q + partialSeriesSum S (k + 1))
  rw [partialSeriesSum_succ]
  linear_combination hmul

/-- Uniqueness of solutions in `R⟦X⟧` to `IsAnchoredMobiusRecurrence r p q` with
`constantCoeff p = 0` and matching initial conditions on `i ≤ r`. -/
theorem eq_of_isAnchoredMobiusRecurrence {r : ℕ} {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    {A₁ A₂ : ℕ → R⟦X⟧}
    (h₁ : IsAnchoredMobiusRecurrence r p q A₁)
    (h₂ : IsAnchoredMobiusRecurrence r p q A₂)
    (hinit : ∀ i ≤ r, A₁ i = A₂ i) :
    A₁ = A₂ :=
  h₁.eq_of_isRegular h₂
    (fun k _ ↦ (isUnit_one_sub_mul_of_constantCoeff_eq_zero hp A₁ k).isRegular) hinit

/-- Any sequence `A : ℕ → R⟦X⟧` agreeing with `uInit` on `i ≤ r` and satisfying
`IsAnchoredMobiusRecurrence r p q A` with `constantCoeff p = 0` equals
`anchoredRecurrenceSol r p q uInit`. -/
theorem eq_anchoredRecurrenceSol_of_isAnchoredMobiusRecurrence {r : ℕ} {p q : R⟦X⟧}
    (hp : constantCoeff p = 0) {uInit A : ℕ → R⟦X⟧}
    (hinit : ∀ i ≤ r, A i = uInit i)
    (hrec : IsAnchoredMobiusRecurrence r p q A) :
    A = anchoredRecurrenceSol r p q uInit :=
  eq_of_isAnchoredMobiusRecurrence hp hrec
    (isAnchoredMobiusRecurrence_anchoredRecurrenceSol r p q hp uInit)
    fun i hi ↦ (hinit i hi).trans (anchoredRecurrenceSol_of_le r p q uInit hi).symm

/-- Existence and uniqueness of the solution `A : ℕ → R⟦X⟧` to `IsAnchoredMobiusRecurrence r p q`
with prescribed anchor values `uInit i` (`i ≤ r`) when `constantCoeff p = 0`. -/
theorem existsUnique_isAnchoredMobiusRecurrence (r : ℕ) {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    (uInit : ℕ → R⟦X⟧) :
    ∃! A : ℕ → R⟦X⟧, (∀ i ≤ r, A i = uInit i) ∧ IsAnchoredMobiusRecurrence r p q A :=
  ⟨anchoredRecurrenceSol r p q uInit,
    ⟨fun _ hi ↦ anchoredRecurrenceSol_of_le r p q uInit hi,
      isAnchoredMobiusRecurrence_anchoredRecurrenceSol r p q hp uInit⟩,
    fun _ ⟨hinit, hrec⟩ ↦ eq_anchoredRecurrenceSol_of_isAnchoredMobiusRecurrence hp hinit hrec⟩

/-- $X$-adic divisibility bound: if `constantCoeff p = 0` and `IsAnchoredMobiusRecurrence r p q A`,
then `X ^ (k - r) ∣ A k` for all `k ≥ r + 1`. -/
theorem X_pow_dvd_of_isAnchoredMobiusRecurrence {r : ℕ} {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    {A : ℕ → R⟦X⟧} (hrec : IsAnchoredMobiusRecurrence r p q A) {k : ℕ} (hk : k ≥ r + 1) :
    (X : R⟦X⟧) ^ (k - r) ∣ A k := by
  obtain ⟨p₁, rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    have hs := hrec.apply_succ (le_refl r)
    have hsub : r + 1 + 0 - r = 1 := by omega
    rw [hsub, Nat.add_zero, pow_one, hs]
    exact ⟨p₁ * A r * (q + partialSeriesSum A (r + 1)), by ring⟩
  | succ m ih =>
    have hsub₀ : r + 1 + m - r = m + 1 := by omega
    rw [hsub₀] at ih
    obtain ⟨g, hg⟩ := ih
    have hs := hrec.apply_succ (k := r + 1 + m) (by omega)
    have hsub₁ : r + 1 + (m + 1) - r = m + 1 + 1 := by omega
    have hidx : r + 1 + (m + 1) = r + 1 + m + 1 := by omega
    rw [hsub₁, hidx, hs, hg]
    exact ⟨p₁ * g * (q + partialSeriesSum A (r + 1 + m + 1)), by ring⟩

/-- Eventual coefficient vanishing: if `constantCoeff p = 0` and
`IsAnchoredMobiusRecurrence r p q A`, then `coeff n (A k) = 0` for all `k ≥ r + n + 1`. -/
theorem coeff_eq_zero_of_isAnchoredMobiusRecurrence {r : ℕ} {p q : R⟦X⟧}
    (hp : constantCoeff p = 0) {A : ℕ → R⟦X⟧} (hrec : IsAnchoredMobiusRecurrence r p q A)
    {n k : ℕ} (hk : k ≥ r + n + 1) :
    coeff n (A k) = 0 := by
  obtain ⟨g, hg⟩ := X_pow_dvd_of_isAnchoredMobiusRecurrence hp hrec (k := k) (by omega)
  rw [hg, coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Canonical formal limit series $\sum_{k \ge 0} A_k(X)$ associated to an anchored sequence
`A : ℕ → R⟦X⟧` at anchor `r`, extracted via `coeff n = coeff n (partialSeriesSum A (r + n))`. -/
noncomputable def anchoredLimitSeries (r : ℕ) (A : ℕ → R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n (partialSeriesSum A (r + n))

/-- Definitional unfolding of `anchoredLimitSeries`. -/
theorem anchoredLimitSeries_def (r : ℕ) (A : ℕ → R⟦X⟧) :
    anchoredLimitSeries r A = mk fun n ↦ coeff n (partialSeriesSum A (r + n)) := rfl

/-- The `n`-th coefficient of `anchoredLimitSeries r A` equals
`coeff n (partialSeriesSum A (r + n))`. -/
@[simp, grind =]
theorem coeff_anchoredLimitSeries (r : ℕ) (A : ℕ → R⟦X⟧) (n : ℕ) :
    coeff n (anchoredLimitSeries r A) = coeff n (partialSeriesSum A (r + n)) :=
  coeff_mk n _

/-- Whenever `constantCoeff p = 0` and `IsAnchoredMobiusRecurrence r p q A`, the degree-`n`
coefficient of `partialSeriesSum A k` stabilizes to `coeff n (anchoredLimitSeries r A)` for every
`k ≥ r + n`. -/
theorem coeff_partialSeriesSum_eq_coeff_anchoredLimitSeries {r : ℕ} {p q : R⟦X⟧}
    (hp : constantCoeff p = 0) {A : ℕ → R⟦X⟧} (hrec : IsAnchoredMobiusRecurrence r p q A)
    {n k : ℕ} (hk : k ≥ r + n) :
    coeff n (partialSeriesSum A k) = coeff n (anchoredLimitSeries r A) := by
  rw [coeff_anchoredLimitSeries]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, partialSeriesSum_succ, map_add,
      coeff_eq_zero_of_isAnchoredMobiusRecurrence hp hrec (by omega), add_zero, ih]

/-- In `PowerSeries.WithPiTopology` (for any topological space structure on `R`), if
`constantCoeff p = 0` and `IsAnchoredMobiusRecurrence r p q A`, then `partialSeriesSum A` converges
to `anchoredLimitSeries r A`. -/
theorem tendsto_partialSeriesSum_anchoredLimitSeries [TopologicalSpace R]
    {r : ℕ} {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    {A : ℕ → R⟦X⟧} (hrec : IsAnchoredMobiusRecurrence r p q A) :
    Filter.Tendsto (partialSeriesSum A) Filter.atTop (nhds (anchoredLimitSeries r A)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  exact tendsto_atTop_of_eventually_const fun k (hk : r + n ≤ k) ↦
    coeff_partialSeriesSum_eq_coeff_anchoredLimitSeries hp hrec hk

/-- In `PowerSeries.WithPiTopology` (for any topological space structure on `R`), if
`constantCoeff p = 0` and `IsAnchoredMobiusRecurrence r p q A`, then
`HasSum A (anchoredLimitSeries r A)`. -/
theorem hasSum_anchoredLimitSeries [TopologicalSpace R]
    {r : ℕ} {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    {A : ℕ → R⟦X⟧} (hrec : IsAnchoredMobiusRecurrence r p q A) :
    HasSum A (anchoredLimitSeries r A) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hsupp : ∀ k ∉ Finset.range (r + n + 1), coeff n (A k) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact coeff_eq_zero_of_isAnchoredMobiusRecurrence hp hrec hk
  rw [coeff_anchoredLimitSeries, coeff_partialSeriesSum]
  exact hasSum_sum_of_ne_finset_zero hsupp

/-- When `constantCoeff p = 0`, the Möbius denominator `mobiusC p q u v + mobiusD p q u v * S`
has constant coefficient `-1` for every `S : R⟦X⟧`. -/
theorem constantCoeff_mobius_denom {p : R⟦X⟧} (hp : constantCoeff p = 0)
    (q u v S : R⟦X⟧) :
    constantCoeff (mobiusC p q u v + mobiusD p q u v * S) = -1 := by
  simp [hp]

/-- When `constantCoeff p = 0`, the Möbius denominator `mobiusC p q u v + mobiusD p q u v * S`
is unconditionally a unit in `R⟦X⟧` for every `S : R⟦X⟧`. -/
theorem isUnit_mobius_denom {p : R⟦X⟧} (hp : constantCoeff p = 0) (q u v S : R⟦X⟧) :
    IsUnit (mobiusC p q u v + mobiusD p q u v * S) :=
  isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_mobius_denom hp]
    exact isUnit_one.neg

/-- `invOfUnit` form of the Möbius recurrence in `R⟦X⟧`: when `constantCoeff p = 0` and
`IsAnchoredMobiusRecurrence r p q A`, `partialSeriesSum A k` equals `(a + b * B_{k-1}) *
invOfUnit (c + d * B_{k-1}) (-1)` for every `k ≥ r + 1`, with no extra denominator hypotheses. -/
theorem partialSeriesSum_eq_mul_invOfUnit {r : ℕ} {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    {A : ℕ → R⟦X⟧} (hrec : IsAnchoredMobiusRecurrence r p q A) {k : ℕ} (hk : k ≥ r + 1) :
    partialSeriesSum A k =
      (mobiusA p q (A r) (partialSeriesSum A r - A r) +
        mobiusB p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1)) *
      invOfUnit
        (mobiusC p q (A r) (partialSeriesSum A r - A r) +
          mobiusD p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1))
        (-1) := by
  let u := A r
  let v := partialSeriesSum A r - A r
  let den := mobiusC p q u v + mobiusD p q u v * partialSeriesSum A (k - 1)
  have hcleared : den * partialSeriesSum A k =
      mobiusA p q u v + mobiusB p q u v * partialSeriesSum A (k - 1) :=
    mobius_recurrence_cleared hrec
      (fun j _ ↦ (isUnit_one_sub_mul_of_constantCoeff_eq_zero hp A j).isRegular) hk
  have hcden : constantCoeff den = ↑(-1 : Rˣ) := by
    simpa [den] using constantCoeff_mobius_denom hp q u v (partialSeriesSum A (k - 1))
  calc
    partialSeriesSum A k = partialSeriesSum A k * (den * invOfUnit den (-1)) := by
      rw [mul_invOfUnit den (-1) hcden, mul_one]
    _ = (den * partialSeriesSum A k) * invOfUnit den (-1) := by ring
    _ = (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A (k - 1)) *
          invOfUnit den (-1) := by rw [hcleared]

/-- `Ring.inverse` form of the Möbius recurrence in `R⟦X⟧`: when `constantCoeff p = 0` and
`IsAnchoredMobiusRecurrence r p q A`, `partialSeriesSum A k` equals `(a + b * B_{k-1}) *
Ring.inverse (c + d * B_{k-1})` for every `k ≥ r + 1`. -/
theorem partialSeriesSum_eq_mul_ringInverse {r : ℕ} {p q : R⟦X⟧} (hp : constantCoeff p = 0)
    {A : ℕ → R⟦X⟧} (hrec : IsAnchoredMobiusRecurrence r p q A) {k : ℕ} (hk : k ≥ r + 1) :
    partialSeriesSum A k =
      (mobiusA p q (A r) (partialSeriesSum A r - A r) +
        mobiusB p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1)) *
      Ring.inverse
        (mobiusC p q (A r) (partialSeriesSum A r - A r) +
          mobiusD p q (A r) (partialSeriesSum A r - A r) * partialSeriesSum A (k - 1)) := by
  let u := A r
  let v := partialSeriesSum A r - A r
  let den := mobiusC p q u v + mobiusD p q u v * partialSeriesSum A (k - 1)
  have hcden : constantCoeff den = ↑(-1 : Rˣ) := by
    simpa [den] using constantCoeff_mobius_denom hp q u v (partialSeriesSum A (k - 1))
  have hunit : IsUnit den := isUnit_mobius_denom hp q u v (partialSeriesSum A (k - 1))
  have hinv_eq : Ring.inverse den = invOfUnit den (-1) := by
    calc
      Ring.inverse den = Ring.inverse den * (den * invOfUnit den (-1)) := by
        rw [mul_invOfUnit den (-1) hcden, mul_one]
      _ = (Ring.inverse den * den) * invOfUnit den (-1) := by ring
      _ = invOfUnit den (-1) := by rw [Ring.inverse_mul_cancel den hunit, one_mul]
  rw [partialSeriesSum_eq_mul_invOfUnit hp hrec hk, ← hinv_eq]

private lemma coeff_mul_congr_of_le {f₁ f₂ g₁ g₂ : R⟦X⟧} {n : ℕ}
    (hf : ∀ i ≤ n, coeff i f₁ = coeff i f₂)
    (hg : ∀ i ≤ n, coeff i g₁ = coeff i g₂) :
    coeff n (f₁ * g₁) = coeff n (f₂ * g₂) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_eq := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-- Purely algebraic quadratic limit equation in `R⟦X⟧` (requiring no topological structure on `R`):
if `IsAnchoredMobiusRecurrence r p q A`, `constantCoeff p = 0`, and the coefficients of
`partialSeriesSum A k` eventually stabilize to `coeff n S` for each `n : ℕ`, then
`d * S ^ 2 + (c - b) * S - a = 0`. -/
theorem mobius_quadratic_eq_zero {r : ℕ} {p q S : R⟦X⟧}
    (hp : constantCoeff p = 0) {A : ℕ → R⟦X⟧}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hstab : ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, coeff n (partialSeriesSum A k) = coeff n S) :
    mobiusD p q (A r) (partialSeriesSum A r - A r) * S ^ 2 +
      (mobiusC p q (A r) (partialSeriesSum A r - A r) -
        mobiusB p q (A r) (partialSeriesSum A r - A r)) * S -
      mobiusA p q (A r) (partialSeriesSum A r - A r) = 0 := by
  let u := A r
  let v := partialSeriesSum A r - A r
  suffices hzero :
      (mobiusC p q u v + mobiusD p q u v * S) * S -
        (mobiusA p q u v + mobiusB p q u v * S) = 0 by
    linear_combination hzero
  ext n
  classical
  let K : ℕ := (Finset.range (n + 1)).sup (fun m ↦ (hstab m).choose) + r + 1
  have hk : K ≥ r + 1 := by omega
  have hB₀ : ∀ i ≤ n, coeff i (partialSeriesSum A (K - 1)) = coeff i S := by
    intro i hi
    have hle : (hstab i).choose ≤ (Finset.range (n + 1)).sup (fun m ↦ (hstab m).choose) :=
      Finset.le_sup (f := fun m ↦ (hstab m).choose) (Finset.mem_range.mpr (by omega))
    exact (hstab i).choose_spec (K - 1) (by omega)
  have hB₁ : ∀ i ≤ n, coeff i (partialSeriesSum A K) = coeff i S := by
    intro i hi
    have hle : (hstab i).choose ≤ (Finset.range (n + 1)).sup (fun m ↦ (hstab m).choose) :=
      Finset.le_sup (f := fun m ↦ (hstab m).choose) (Finset.mem_range.mpr (by omega))
    exact (hstab i).choose_spec K (by omega)
  have hcleared :
      (mobiusC p q u v + mobiusD p q u v * partialSeriesSum A (K - 1)) *
          partialSeriesSum A K -
        (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A (K - 1)) = 0 :=
    sub_eq_zero.mpr <| mobius_recurrence_cleared hrec
      (fun j _ ↦ (isUnit_one_sub_mul_of_constantCoeff_eq_zero hp A j).isRegular) hk
  have hterm₁ :
      coeff n ((mobiusC p q u v + mobiusD p q u v * partialSeriesSum A (K - 1)) *
          partialSeriesSum A K) =
        coeff n ((mobiusC p q u v + mobiusD p q u v * S) * S) := by
    refine coeff_mul_congr_of_le (fun i hi ↦ ?_) hB₁
    rw [map_add, map_add, coeff_mul_congr_of_le (fun _ _ ↦ rfl) fun j hj ↦ hB₀ j (by omega)]
  have hterm₂ :
      coeff n (mobiusA p q u v + mobiusB p q u v * partialSeriesSum A (K - 1)) =
        coeff n (mobiusA p q u v + mobiusB p q u v * S) := by
    rw [map_add, map_add, coeff_mul_congr_of_le (fun _ _ ↦ rfl) hB₀]
  have hc₀ := congrArg (coeff n) hcleared
  rw [map_sub, hterm₁, hterm₂, ← map_sub] at hc₀
  exact hc₀

/-- Purely algebraic polynomial evaluation form of `mobius_quadratic_eq_zero`. -/
theorem eval_mobius_quadratic_eq_zero {r : ℕ} {p q S : R⟦X⟧}
    (hp : constantCoeff p = 0) {A : ℕ → R⟦X⟧}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hstab : ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, coeff n (partialSeriesSum A k) = coeff n S) :
    (Polynomial.C (mobiusD p q (A r) (partialSeriesSum A r - A r)) * Polynomial.X ^ 2 +
      Polynomial.C (mobiusC p q (A r) (partialSeriesSum A r - A r) -
        mobiusB p q (A r) (partialSeriesSum A r - A r)) * Polynomial.X -
      Polynomial.C (mobiusA p q (A r) (partialSeriesSum A r - A r))).eval S = 0 := by
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  exact mobius_quadratic_eq_zero hp hrec hstab

/-- The canonical limit `anchoredLimitSeries r A` of any anchored recurrence in `R⟦X⟧` with
`constantCoeff p = 0` satisfies the Möbius quadratic equation `d * S ^ 2 + (c - b) * S - a = 0`. -/
theorem anchoredLimitSeries_mobius_quadratic_eq_zero {r : ℕ} {p q : R⟦X⟧}
    (hp : constantCoeff p = 0) {A : ℕ → R⟦X⟧}
    (hrec : IsAnchoredMobiusRecurrence r p q A) :
    mobiusD p q (A r) (partialSeriesSum A r - A r) * anchoredLimitSeries r A ^ 2 +
      (mobiusC p q (A r) (partialSeriesSum A r - A r) -
        mobiusB p q (A r) (partialSeriesSum A r - A r)) * anchoredLimitSeries r A -
      mobiusA p q (A r) (partialSeriesSum A r - A r) = 0 :=
  mobius_quadratic_eq_zero hp hrec fun n ↦
    ⟨r + n, fun _ hk ↦ coeff_partialSeriesSum_eq_coeff_anchoredLimitSeries hp hrec hk⟩

/-- End-to-end quadratic equation for `classSeries`: if the statistic-fiber generating series
`statFiberSeries R ℓ hfin s` of a combinatorial class satisfies `IsAnchoredMobiusRecurrence r p q`
with `constantCoeff p = 0`, then `classSeries R ℓ hfin` solves `d * A^2 + (c - b) * A - a = 0`. -/
theorem classSeries_mobius_quadratic_eq_zero {α : Type*} {r : ℕ} {p q : R⟦X⟧}
    (hp : constantCoeff p = 0) (ℓ : α → ℕ) (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite)
    (s : α → ℕ) (hrec : IsAnchoredMobiusRecurrence r p q (statFiberSeries R ℓ hfin s)) :
    mobiusD p q (statFiberSeries R ℓ hfin s r)
        (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r) *
        classSeries R ℓ hfin ^ 2 +
      (mobiusC p q (statFiberSeries R ℓ hfin s r)
          (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r) -
        mobiusB p q (statFiberSeries R ℓ hfin s r)
          (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r)) *
        classSeries R ℓ hfin -
      mobiusA p q (statFiberSeries R ℓ hfin s r)
        (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r) = 0 :=
  mobius_quadratic_eq_zero hp hrec (exists_coeff_partialSeriesSum_statFiberSeries_eq R ℓ hfin s)

end AnchoredPowerSeries

section RadicalSolver

/-- Quadratic discriminant $\Delta = (c - b)^2 + 4 d a \in R\llbracket X \rrbracket$ of the Möbius
limit equation $d S^2 + (c - b) S - a = 0$. -/
noncomputable def mobiusDiscriminant {R : Type*} [CommRing R] (p q u v : R⟦X⟧) : R⟦X⟧ :=
  (mobiusC p q u v - mobiusB p q u v) ^ 2 + 4 * mobiusD p q u v * mobiusA p q u v

/-- Definitional unfolding of `mobiusDiscriminant`. -/
theorem mobiusDiscriminant_def {R : Type*} [CommRing R] (p q u v : R⟦X⟧) :
    mobiusDiscriminant p q u v =
      (mobiusC p q u v - mobiusB p q u v) ^ 2 + 4 * mobiusD p q u v * mobiusA p q u v := rfl

/-- Ring homomorphisms on coefficients preserve `mobiusDiscriminant`. -/
@[simp]
theorem map_mobiusDiscriminant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p q u v : R⟦X⟧) :
    map φ (mobiusDiscriminant p q u v) =
      mobiusDiscriminant (map φ p) (map φ q) (map φ u) (map φ v) := by
  simp [mobiusDiscriminant, map_ofNat]

/-- Whenever `constantCoeff p = 0`, `constantCoeff (mobiusDiscriminant p q u v) = 1`. -/
theorem constantCoeff_mobiusDiscriminant {R : Type*} [CommRing R] {p : R⟦X⟧}
    (hp : constantCoeff p = 0) (q u v : R⟦X⟧) :
    constantCoeff (mobiusDiscriminant p q u v) = 1 := by
  simp [mobiusDiscriminant, hp]

/-- Whenever `constantCoeff p = 0`, `-(mobiusC p q u v - mobiusB p q u v) - 2 * mobiusD p q u v * S`
has constant coefficient `1` for every `S : R⟦X⟧`. -/
theorem constantCoeff_neg_mobiusC_sub_mobiusB_sub_two_mul_mobiusD {R : Type*} [CommRing R]
    {p : R⟦X⟧} (hp : constantCoeff p = 0) (q u v S : R⟦X⟧) :
    constantCoeff (-(mobiusC p q u v - mobiusB p q u v) - 2 * mobiusD p q u v * S) = 1 := by
  simp [hp]

/-- Completing the square for the Möbius quadratic equation over any commutative ring `R`: if
`d * S ^ 2 + (c - b) * S - a = 0`, then
`(-(c - b) - 2 * d * S) ^ 2 = mobiusDiscriminant p q u v`. -/
theorem sq_neg_mobiusC_sub_mobiusB_sub_two_mul_mobiusD {R : Type*} [CommRing R]
    {p q u v S : R⟦X⟧}
    (hquad : mobiusD p q u v * S ^ 2 + (mobiusC p q u v - mobiusB p q u v) * S -
      mobiusA p q u v = 0) :
    (-(mobiusC p q u v - mobiusB p q u v) - 2 * mobiusD p q u v * S) ^ 2 =
      mobiusDiscriminant p q u v := by
  rw [mobiusDiscriminant_def]
  linear_combination 4 * mobiusD p q u v * hquad

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Closed-form formal square-root solution for any root `S : R⟦X⟧` of the Möbius quadratic equation
when `constantCoeff p = 0` and `2` is invertible in `R`:
`2 * d * S = -(c - b) - posSqrt (mobiusDiscriminant p q u v)`. -/
theorem two_mul_mobiusD_mul_eq_of_quadratic_eq_zero {p q u v S : R⟦X⟧}
    (hp : constantCoeff p = 0)
    (hquad : mobiusD p q u v * S ^ 2 + (mobiusC p q u v - mobiusB p q u v) * S -
      mobiusA p q u v = 0) :
    2 * mobiusD p q u v * S =
      -(mobiusC p q u v - mobiusB p q u v) - posSqrt (mobiusDiscriminant p q u v) := by
  have hsqrt : -(mobiusC p q u v - mobiusB p q u v) - 2 * mobiusD p q u v * S =
      posSqrt (mobiusDiscriminant p q u v) :=
    eq_posSqrt_of_sq_eq (constantCoeff_neg_mobiusC_sub_mobiusB_sub_two_mul_mobiusD hp q u v S)
      (sq_neg_mobiusC_sub_mobiusB_sub_two_mul_mobiusD hquad)
  linear_combination -hsqrt

/-- Closed-form radical solver for `IsAnchoredMobiusRecurrence` in `R⟦X⟧` over a commutative ring
`R` in which `2` is invertible: if `constantCoeff p = 0` and `partialSeriesSum A` stabilizes
coefficientwise to `S`, then `2 * d * S = -(c - b) - posSqrt (mobiusDiscriminant p q u v)`. -/
theorem two_mul_mobiusD_mul_eq_sub_posSqrt {r : ℕ} {p q S : R⟦X⟧}
    (hp : constantCoeff p = 0) {A : ℕ → R⟦X⟧}
    (hrec : IsAnchoredMobiusRecurrence r p q A)
    (hstab : ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, coeff n (partialSeriesSum A k) = coeff n S) :
    2 * mobiusD p q (A r) (partialSeriesSum A r - A r) * S =
      -(mobiusC p q (A r) (partialSeriesSum A r - A r) -
          mobiusB p q (A r) (partialSeriesSum A r - A r)) -
        posSqrt (mobiusDiscriminant p q (A r) (partialSeriesSum A r - A r)) :=
  two_mul_mobiusD_mul_eq_of_quadratic_eq_zero hp (mobius_quadratic_eq_zero hp hrec hstab)

/-- Closed-form radical formula for `anchoredLimitSeries r A` when `constantCoeff p = 0` and `2` is
invertible in `R`. -/
theorem two_mul_mobiusD_mul_anchoredLimitSeries_eq_sub_posSqrt {r : ℕ} {p q : R⟦X⟧}
    (hp : constantCoeff p = 0) {A : ℕ → R⟦X⟧}
    (hrec : IsAnchoredMobiusRecurrence r p q A) :
    2 * mobiusD p q (A r) (partialSeriesSum A r - A r) * anchoredLimitSeries r A =
      -(mobiusC p q (A r) (partialSeriesSum A r - A r) -
          mobiusB p q (A r) (partialSeriesSum A r - A r)) -
        posSqrt (mobiusDiscriminant p q (A r) (partialSeriesSum A r - A r)) :=
  two_mul_mobiusD_mul_eq_of_quadratic_eq_zero hp
    (anchoredLimitSeries_mobius_quadratic_eq_zero hp hrec)

/-- End-to-end closed-form radical solver for `classSeries R ℓ hfin` when its statistic-fiber series
`statFiberSeries R ℓ hfin s` satisfies `IsAnchoredMobiusRecurrence r p q` with `constantCoeff p = 0`
and `2` invertible in `R`. -/
theorem two_mul_mobiusD_mul_classSeries_eq_sub_posSqrt {α : Type*} {r : ℕ} {p q : R⟦X⟧}
    (hp : constantCoeff p = 0) (ℓ : α → ℕ) (hfin : ∀ n : ℕ, {a : α | ℓ a = n}.Finite)
    (s : α → ℕ) (hrec : IsAnchoredMobiusRecurrence r p q (statFiberSeries R ℓ hfin s)) :
    2 * mobiusD p q (statFiberSeries R ℓ hfin s r)
        (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r) *
        classSeries R ℓ hfin =
      -(mobiusC p q (statFiberSeries R ℓ hfin s r)
            (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r) -
          mobiusB p q (statFiberSeries R ℓ hfin s r)
            (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r)) -
        posSqrt
          (mobiusDiscriminant p q (statFiberSeries R ℓ hfin s r)
            (partialSeriesSum (statFiberSeries R ℓ hfin s) r - statFiberSeries R ℓ hfin s r)) :=
  two_mul_mobiusD_mul_eq_of_quadratic_eq_zero hp
    (classSeries_mobius_quadratic_eq_zero hp ℓ hfin s hrec)

end RadicalSolver

section MotzkinSpecialization

/-- Canonical height-sliced generating series sequence `(D_k)_{k ≥ 0}` in `R⟦X⟧` satisfying
$D_0(X) = 1$ and $D_k(X) = X D_{k-1}(X) \sum_{i=0}^k D_i(X)$ for $k \ge 1$
(`r = 0, p = X, q = 0`). -/
noncomputable def heightConstrainedDyckSeries (R : Type*) [CommRing R] : ℕ → R⟦X⟧ :=
  anchoredRecurrenceSol 0 X 0 (fun _ ↦ 1)

/-- Definitional unfolding of `heightConstrainedDyckSeries`. -/
theorem heightConstrainedDyckSeries_def (R : Type*) [CommRing R] :
    heightConstrainedDyckSeries R = anchoredRecurrenceSol 0 X 0 (fun _ ↦ 1) := rfl

/-- Initial value `heightConstrainedDyckSeries R 0 = 1`. -/
@[simp, grind =]
theorem heightConstrainedDyckSeries_zero (R : Type*) [CommRing R] :
    heightConstrainedDyckSeries R 0 = 1 :=
  anchoredRecurrenceSol_of_le 0 X 0 (fun _ ↦ 1) (le_refl 0)

/-- `heightConstrainedDyckSeries R` satisfies `IsAnchoredMobiusRecurrence 0 X 0`. -/
@[simp, grind =]
theorem isAnchoredMobiusRecurrence_heightConstrainedDyckSeries (R : Type*) [CommRing R] :
    IsAnchoredMobiusRecurrence 0 X 0 (heightConstrainedDyckSeries R) :=
  isAnchoredMobiusRecurrence_anchoredRecurrenceSol 0 X 0 constantCoeff_X (fun _ ↦ 1)

/-- At `(p, q, u, v) = (X, 0, 1, 0)`, `mobiusDiscriminant` recovers `motzkinDiscriminant R`
($1 - 2X - 3X^2$). -/
@[simp]
theorem mobiusDiscriminant_X_zero_one_zero (R : Type*) [CommRing R] :
    mobiusDiscriminant (X : R⟦X⟧) 0 1 0 = motzkinDiscriminant R := by
  rw [mobiusDiscriminant_def, mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def,
    motzkinDiscriminant_def]
  ring

/-- Intended-domain specialization (`r = 0, p = X, q = 0, A 0 = 1`): any formal power series `S`
to which the partial sums of an anchored recurrence `IsAnchoredMobiusRecurrence 0 X 0 A` with
`A 0 = 1` stabilize satisfies the Motzkin quadratic equation `X ^ 2 * S ^ 2 + (X - 1) * S + 1 = 0`
and therefore equals `motzkinSeries R`. -/
theorem eq_motzkinSeries_of_heightConstrainedDyck {R : Type*} [CommRing R]
    {A : ℕ → R⟦X⟧} {S : R⟦X⟧}
    (hrec : IsAnchoredMobiusRecurrence 0 X 0 A)
    (h0 : A 0 = 1)
    (hstab : ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, coeff n (partialSeriesSum A k) = coeff n S) :
    X ^ 2 * S ^ 2 + (X - 1) * S + 1 = 0 ∧ S = motzkinSeries R := by
  have hquad := mobius_quadratic_eq_zero constantCoeff_X hrec hstab
  rw [partialSeriesSum_zero, sub_self, h0, mobiusA_def, mobiusB_def, mobiusC_def,
    mobiusD_def] at hquad
  have hm : X ^ 2 * S ^ 2 + (X - 1) * S + 1 = 0 := by
    linear_combination hquad
  refine ⟨hm, eq_motzkinSeries_iff.mpr ?_⟩
  linear_combination hm

/-- The canonical limit of `heightConstrainedDyckSeries R` equals `motzkinSeries R` over every
commutative ring `R`. -/
@[simp]
theorem anchoredLimitSeries_heightConstrainedDyckSeries (R : Type*) [CommRing R] :
    anchoredLimitSeries 0 (heightConstrainedDyckSeries R) = motzkinSeries R :=
  (eq_motzkinSeries_of_heightConstrainedDyck
    (isAnchoredMobiusRecurrence_heightConstrainedDyckSeries R)
    (heightConstrainedDyckSeries_zero R)
    fun n ↦ ⟨0 + n, fun _ hk ↦ coeff_partialSeriesSum_eq_coeff_anchoredLimitSeries
      constantCoeff_X (isAnchoredMobiusRecurrence_heightConstrainedDyckSeries R) hk⟩).2

/-- In `PowerSeries.WithPiTopology` (for any topological space structure on `R`), the infinite sum
of `heightConstrainedDyckSeries R` equals `motzkinSeries R`. -/
theorem hasSum_heightConstrainedDyckSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (heightConstrainedDyckSeries R) (motzkinSeries R) := by
  rw [← anchoredLimitSeries_heightConstrainedDyckSeries R]
  exact hasSum_anchoredLimitSeries constantCoeff_X
    (isAnchoredMobiusRecurrence_heightConstrainedDyckSeries R)

/-- In `PowerSeries.WithPiTopology` (for any topological space structure on `R`), the partial sums
of `heightConstrainedDyckSeries R` converge to `motzkinSeries R`. -/
theorem tendsto_partialSeriesSum_heightConstrainedDyckSeries
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    Filter.Tendsto (partialSeriesSum (heightConstrainedDyckSeries R))
      Filter.atTop (nhds (motzkinSeries R)) := by
  rw [← anchoredLimitSeries_heightConstrainedDyckSeries R]
  exact tendsto_partialSeriesSum_anchoredLimitSeries constantCoeff_X
    (isAnchoredMobiusRecurrence_heightConstrainedDyckSeries R)

end MotzkinSpecialization

end Papers.arxiv_2110_02831
