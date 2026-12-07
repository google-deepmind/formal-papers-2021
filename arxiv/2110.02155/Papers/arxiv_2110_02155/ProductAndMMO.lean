module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Frequentist Learning, Product Distributions, and Markov Models with Output

Discrete probability normalization (`flrnPMF`), finite product distributions, and Kleisli
iterations of Markov models with output for Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`),
covering Section 3.2 and the iteration equations of Section 5.

## Main declarations

- **Frequentist learning (`flrnPMF`)**:
  - `sum_support_div_degree`: normalized multiplicities `(υ x : ℝ≥0∞) / υ.degree` sum to `1`.
  - `flrnPMF`: empirical normalization of a nonzero multiset `υ : X →₀ ℕ` into a `PMF X`, with
    `flrnPMF_apply`, `toReal_flrnPMF_apply`, and `support_flrnPMF`.
- **Product distributions on `PMF`**:
  - `prodPMFPair`: binary tensor product `ω ⊗ ρ : PMF (X × Y)`.
  - `iidPMF`: `K`-fold i.i.d. product distribution `ω^K : PMF (Fin K → X)` with `iidPMF_snoc`.
  - `prodFinPMF`: indexed product distribution on `Fin ℓ → α`.
- **Markov models with output (`mmoIter`)**:
  - `mmoIter`: Kleisli iteration `c^n : Y → PMF (Y ⊕ X)` of `c : Y → PMF (Y ⊕ X)`, together with
    step equations `mmoIter_succ_inl`, `mmoIter_succ_inr`, composition law `mmoIter_add`, and
    cumulative output expansion `mmoIter_succ_inr_eq_sum_range`.

## Source correspondence

- **Section 3.2**:
  `flrnPMF`, `prodPMFPair`, `iidPMF`, `prodFinPMF`.
- **Section 5**:
  `mmoIter`, `mmoIter_succ_inl`, `mmoIter_succ_inr`, `mmoIter_add`,
  `mmoIter_succ_inr_eq_sum_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal Finset

noncomputable section

section FrequentistLearning

variable {X : Type*}

/-- The normalized multiplicities `(υ x : ℝ≥0∞) / υ.degree` of a nonzero multiset `υ` sum to `1`
over `υ.support`. -/
theorem sum_support_div_degree {υ : X →₀ ℕ} (hυ : υ ≠ 0) :
    ∑ x ∈ υ.support, (υ x : ℝ≥0∞) / (υ.degree : ℝ≥0∞) = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : ∑ x ∈ υ.support, (υ x : ℝ≥0∞) = (υ.degree : ℝ≥0∞) := by
    rw [Finsupp.degree_apply, Nat.cast_sum]
  have hdeg_ne : (υ.degree : ℝ≥0∞) ≠ 0 := by
    simpa [Finsupp.degree_eq_zero_iff] using hυ
  rw [hsum]
  exact ENNReal.mul_inv_cancel hdeg_ne (ENNReal.natCast_ne_top υ.degree)

/-- Frequentist learning (`Flrn`): normalizes a nonzero multiset `υ` into the discrete probability
distribution assigning probability `υ x / υ.degree` to each `x : X`. -/
def flrnPMF (υ : X →₀ ℕ) (hυ : υ ≠ 0) : PMF X :=
  PMF.ofFinset (fun x ↦ (υ x : ℝ≥0∞) / (υ.degree : ℝ≥0∞)) υ.support
    (sum_support_div_degree hυ)
    (fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx])

theorem flrnPMF_def (υ : X →₀ ℕ) (hυ : υ ≠ 0) :
    flrnPMF υ hυ = PMF.ofFinset (fun x ↦ (υ x : ℝ≥0∞) / (υ.degree : ℝ≥0∞)) υ.support
      (sum_support_div_degree hυ) (fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]) := by rfl

@[simp, grind =]
theorem flrnPMF_apply (υ : X →₀ ℕ) (hυ : υ ≠ 0) (x : X) :
    flrnPMF υ hυ x = (υ x : ℝ≥0∞) / (υ.degree : ℝ≥0∞) := by rfl

@[grind =]
theorem toReal_flrnPMF_apply (υ : X →₀ ℕ) (hυ : υ ≠ 0) (x : X) :
    (flrnPMF υ hυ x).toReal = (υ x : ℝ) / (υ.degree : ℝ) := by
  rw [flrnPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

@[simp]
theorem support_flrnPMF (υ : X →₀ ℕ) (hυ : υ ≠ 0) :
    (flrnPMF υ hυ).support = (υ.support : Set X) := by
  ext x
  have hdeg_ne : (υ.degree : ℝ≥0∞) ≠ 0 := by simpa [Finsupp.degree_eq_zero_iff] using hυ
  simp [ENNReal.div_eq_zero_iff, ENNReal.natCast_ne_top]

end FrequentistLearning

section ProductPMFs

/-- Parallel tensor product `ω ⊗ ρ` of two discrete probability distributions as a joint
distribution on `X × Y`. -/
def prodPMFPair {X Y : Type*} (ω : PMF X) (ρ : PMF Y) : PMF (X × Y) :=
  ω.bind fun x ↦ ρ.map (x, ·)

theorem prodPMFPair_def {X Y : Type*} (ω : PMF X) (ρ : PMF Y) :
    prodPMFPair ω ρ = ω.bind fun x ↦ ρ.map (x, ·) := by rfl

@[simp, grind =]
theorem prodPMFPair_apply {X Y : Type*} (ω : PMF X) (ρ : PMF Y) (p : X × Y) :
    prodPMFPair ω ρ p = ω p.1 * ρ p.2 := by
  classical
  rw [prodPMFPair_def, PMF.bind_apply, tsum_eq_single p.1]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single p.2]
    · simp
    · intro y hy; simp [Prod.ext_iff, Ne.symm hy]
  · intro x hx
    have hzero : (ρ.map (x, ·)) p = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun y ↦ ?_).trans tsum_zero
      simp [Prod.ext_iff, Ne.symm hx]
    rw [hzero, mul_zero]

@[grind =]
theorem toReal_prodPMFPair_apply {X Y : Type*} (ω : PMF X) (ρ : PMF Y) (p : X × Y) :
    (prodPMFPair ω ρ p).toReal = (ω p.1).toReal * (ρ p.2).toReal := by
  rw [prodPMFPair_apply, ENNReal.toReal_mul]

private lemma map_cons_apply {α : Type*} {K : ℕ} [DecidableEq α]
    (q : PMF (Fin K → α)) (a : α) (v : Fin (K + 1) → α) :
    (q.map (Fin.cons a)) v = if v 0 = a then q (Fin.tail v) else 0 := by
  rw [PMF.map_apply]
  split_ifs with hv0
  · rw [tsum_eq_single (Fin.tail v)]
    · exact ite_eq_left (by rw [← hv0, Fin.cons_self_tail])
    · intro u hu
      have hne : v ≠ Fin.cons a u := fun h ↦ hu (by simpa using congr_arg Fin.tail h.symm)
      simp [hne]
  · refine (tsum_congr fun u ↦ ?_).trans tsum_zero
    have hne : v ≠ Fin.cons a u := fun h ↦ hv0 (by simpa using congr_fun h 0)
    simp [hne]

/-- The `K`-fold independent identically distributed product distribution `ω^K` on `Fin K → X`. -/
def iidPMF {X : Type*} : (K : ℕ) → PMF X → PMF (Fin K → X)
  | 0, _ => PMF.pure Fin.elim0
  | K + 1, ω => ω.bind fun x ↦ (iidPMF K ω).map (Fin.cons x)

theorem iidPMF_zero {X : Type*} (ω : PMF X) : iidPMF 0 ω = PMF.pure Fin.elim0 := by rfl

theorem iidPMF_succ {X : Type*} (K : ℕ) (ω : PMF X) :
    iidPMF (K + 1) ω = ω.bind fun x ↦ (iidPMF K ω).map (Fin.cons x) := by rfl

@[simp, grind =]
theorem iidPMF_apply {X : Type*} {K : ℕ} (ω : PMF X) (v : Fin K → X) :
    iidPMF K ω v = ∏ i : Fin K, ω (v i) := by
  classical
  induction K with
  | zero => simp [iidPMF_zero, Subsingleton.elim v Fin.elim0]
  | succ K ih =>
    rw [iidPMF_succ, PMF.bind_apply]
    simp_rw [map_cons_apply]
    rw [tsum_eq_single (v 0)]
    · simp [ih, Fin.prod_univ_succ, Fin.tail]
    · intro x hx; simp [Ne.symm hx]

@[grind =]
theorem toReal_iidPMF_apply {X : Type*} {K : ℕ} (ω : PMF X) (v : Fin K → X) :
    (iidPMF K ω v).toReal = ∏ i : Fin K, (ω (v i)).toReal := by
  rw [iidPMF_apply, ENNReal.toReal_prod]

/-- Right-append (`Fin.snoc`) recursion for the `K`-fold product distribution `iidPMF`. -/
theorem iidPMF_snoc {X : Type*} (K : ℕ) (ω : PMF X) :
    iidPMF (K + 1) ω = (iidPMF K ω).bind fun v ↦ ω.map (Fin.snoc v) := by
  classical
  ext w
  rw [iidPMF_apply, Fin.prod_univ_castSucc, PMF.bind_apply, tsum_eq_single (Fin.init w)]
  · rw [iidPMF_apply, PMF.map_apply, tsum_eq_single (w (Fin.last K))]
    · have hw : w = Fin.snoc (Fin.init w) (w (Fin.last K)) := (Fin.snoc_init_self w).symm
      simp [← hw, Fin.init]
    · intro x hx
      have hne : w ≠ Fin.snoc (Fin.init w) x := fun h ↦
        hx (by simpa using (congr_fun h (Fin.last K)).symm)
      simp [hne]
  · intro v hv
    have hzero : (ω.map (Fin.snoc v)) w = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun x ↦ ?_).trans tsum_zero
      have hne : w ≠ Fin.snoc v x := fun h ↦ hv (by simpa using (congr_arg Fin.init h).symm)
      simp [hne]
    rw [hzero, mul_zero]

/-- Product distribution on `Fin ℓ → α` formed from an indexed family `P : Fin ℓ → PMF α` of
independent coordinate distributions. -/
def prodFinPMF {α : Type*} : {ℓ : ℕ} → (Fin ℓ → PMF α) → PMF (Fin ℓ → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, P => (P 0).bind fun a ↦ (prodFinPMF (fun i ↦ P i.succ)).map (Fin.cons a)

theorem prodFinPMF_zero {α : Type*} (P : Fin 0 → PMF α) :
    prodFinPMF P = PMF.pure Fin.elim0 := by rfl

theorem prodFinPMF_succ {α : Type*} {ℓ : ℕ} (P : Fin (ℓ + 1) → PMF α) :
    prodFinPMF P = (P 0).bind fun a ↦ (prodFinPMF (fun i ↦ P i.succ)).map (Fin.cons a) := by rfl

@[simp, grind =]
theorem prodFinPMF_apply {α : Type*} {ℓ : ℕ} (P : Fin ℓ → PMF α) (v : Fin ℓ → α) :
    prodFinPMF P v = ∏ i : Fin ℓ, P i (v i) := by
  classical
  induction ℓ with
  | zero => simp [prodFinPMF_zero, Subsingleton.elim v Fin.elim0]
  | succ ℓ ih =>
    rw [prodFinPMF_succ, PMF.bind_apply]
    simp_rw [map_cons_apply]
    rw [tsum_eq_single (v 0)]
    · simp [ih, Fin.prod_univ_succ, Fin.tail]
    · intro a ha; simp [Ne.symm ha]

@[grind =]
theorem toReal_prodFinPMF_apply {α : Type*} {ℓ : ℕ} (P : Fin ℓ → PMF α) (v : Fin ℓ → α) :
    (prodFinPMF P v).toReal = ∏ i : Fin ℓ, (P i (v i)).toReal := by
  rw [prodFinPMF_apply, ENNReal.toReal_prod]

end ProductPMFs

section MarkovModelsWithOutput

/-- The `n`-fold Kleisli iteration `c^n : Y → PMF (Y ⊕ X)` of a Markov model with output
`c : Y → PMF (Y ⊕ X)`, halting upon emitting an output in `X` and continuing from positions in
`Y`. -/
def mmoIter {Y X : Type*} (c : Y → PMF (Y ⊕ X)) : ℕ → Y → PMF (Y ⊕ X)
  | 0, y => PMF.pure (Sum.inl y)
  | n + 1, y => (c y).bind (Sum.elim (mmoIter c n) (fun x ↦ PMF.pure (Sum.inr x)))

theorem mmoIter_zero {Y X : Type*} (c : Y → PMF (Y ⊕ X)) (y : Y) :
    mmoIter c 0 y = PMF.pure (Sum.inl y) := by rfl

theorem mmoIter_succ {Y X : Type*} (c : Y → PMF (Y ⊕ X)) (n : ℕ) (y : Y) :
    mmoIter c (n + 1) y =
      (c y).bind (Sum.elim (mmoIter c n) (fun x ↦ PMF.pure (Sum.inr x))) := by rfl

@[simp]
theorem mmoIter_zero_inl {Y X : Type*} (c : Y → PMF (Y ⊕ X)) (y y' : Y) [Decidable (y' = y)] :
    mmoIter c 0 y (Sum.inl y') = if y' = y then 1 else 0 := by
  classical simp [mmoIter_zero]

@[simp]
theorem mmoIter_zero_inr {Y X : Type*} (c : Y → PMF (Y ⊕ X)) (y : Y) (x : X) :
    mmoIter c 0 y (Sum.inr x) = 0 := by simp [mmoIter_zero]

/-- Transition probability formula at step `n + 1` on state components `Sum.inl y''`. -/
theorem mmoIter_succ_inl {Y X : Type*} (c : Y → PMF (Y ⊕ X)) (n : ℕ) (y y'' : Y) :
    mmoIter c (n + 1) y (Sum.inl y'') =
      ∑' y' : Y, c y (Sum.inl y') * mmoIter c n y' (Sum.inl y'') := by
  rw [mmoIter_succ, PMF.bind_apply,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp

/-- Output probability formula at step `n + 1` on output components `Sum.inr x`. -/
theorem mmoIter_succ_inr {Y X : Type*} (c : Y → PMF (Y ⊕ X)) (n : ℕ) (y : Y) (x : X) :
    mmoIter c (n + 1) y (Sum.inr x) =
      (∑' y' : Y, c y (Sum.inl y') * mmoIter c n y' (Sum.inr x)) + c y (Sum.inr x) := by
  classical
  rw [mmoIter_succ, PMF.bind_apply,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  congr 1
  simp only [Sum.elim_inr]
  rw [tsum_eq_single x]
  · simp
  · intro x' hx'; simp [Ne.symm hx']

/-- Addition law `c^(m + n) = c^m ⟫= [c^n, pure ∘ inr]` for Kleisli iterations of a Markov model
with output. -/
theorem mmoIter_add {Y X : Type*} (c : Y → PMF (Y ⊕ X)) (m n : ℕ) (y : Y) :
    mmoIter c (m + n) y =
      (mmoIter c m y).bind (Sum.elim (mmoIter c n) (fun x ↦ PMF.pure (Sum.inr x))) := by
  induction m generalizing y with
  | zero => simp [mmoIter_zero]
  | succ m ih =>
    rw [Nat.succ_add, mmoIter_succ, mmoIter_succ, PMF.bind_bind]
    congr 1
    funext z; rcases z with y' | x
    · exact ih y'
    · simp

/-- Cumulative output expansion: the probability of outputting `x` within `n + 1` transitions
equals the sum over `k ∈ range (n + 1)` of reaching an intermediate state `y'` at step `k` and
emitting `x` on step `k + 1`. -/
theorem mmoIter_succ_inr_eq_sum_range {Y X : Type*} (c : Y → PMF (Y ⊕ X))
    (n : ℕ) (y : Y) (x : X) :
    mmoIter c (n + 1) y (Sum.inr x) =
      ∑ k ∈ Finset.range (n + 1), ∑' y' : Y, mmoIter c k y (Sum.inl y') * c y' (Sum.inr x) := by
  classical
  have h1 : ∀ y₀ : Y, mmoIter c 1 y₀ (Sum.inr x) = c y₀ (Sum.inr x) := fun y₀ ↦ by
    rw [mmoIter_succ_inr]; simp
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, h1 y, tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy']
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, mmoIter_add c (n + 1) 1 y, PMF.bind_apply,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, Finset.sum_range_succ,
      ← ih]
    have hinr : (∑' x' : X, mmoIter c (n + 1) y (Sum.inr x') *
        PMF.pure (Sum.inr x' : Y ⊕ X) (Sum.inr x)) = mmoIter c (n + 1) y (Sum.inr x) := by
      rw [tsum_eq_single x]
      · simp
      · intro x' hx'; simp [Ne.symm hx']
    simp only [Sum.elim_inl, Sum.elim_inr, h1, hinr, add_comm]

end MarkovModelsWithOutput

end

end Papers.arxiv_2110_02155
