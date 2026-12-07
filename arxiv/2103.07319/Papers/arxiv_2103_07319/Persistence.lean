module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond John Higham, Henry-Louis de
   Kergorlay, "Epidemics on Hypergraphs: Spectral Thresholds for Extinction", arXiv:2103.07319
   (v1), https://arxiv.org/abs/2103.07319, DOI: https://doi.org/10.1098/rspa.2021.0232. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07319.ExactStochasticModel

import PaperLib.LinearAlgebra.Matrix.Metzler

/-!
# Exponential-Time Persistence Lower Bound for Hypergraph SIS Epidemics

Formalizes Section 8.2 Theorem 8.5 (`main.tex`, lines 1346–1354) from Higham and
de Kergorlay (`arXiv:2103.07319v1`) under standard Lean axioms.

## Formalization Notes
In Theorem 8.5 (`main.tex`, l. 1346–1354), `⌊r^{-m+1}⌋ / (2m)`
omits `δ` in the denominator (`⌊r^{-m+1}⌋ / (2 m δ)`) and requires a non-zero initial
infection condition (`1 - ν₀(zeroState)`).
-/

public section

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2103_07319
attribute [local instance] instFintypeHypergraphEdgeSet

/-! ### 1. Birth–Death CTMC on `Fin (m + 1)` -/
section BirthDeathGenerator

private def birthRate (m : ℕ) (γ : ℝ) (k : Fin (m + 1)) : ℝ :=
  if 1 ≤ k.1 then if k.1 < m then (k.1 : ℝ) * γ else 0 else 0

private def deathRate (m : ℕ) (δ : ℝ) (k : Fin (m + 1)) : ℝ :=
  if 1 ≤ k.1 then (k.1 : ℝ) * δ else 0

private lemma sum_ite_eq_mul {N : ℕ} (a : ℕ) (c : ℝ) (h : Fin N → ℝ) :
    (∑ j : Fin N, if j.1 = a then c * h j else 0) =
      if ha : a < N then c * h ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [sum_eq_single ⟨a, ha⟩ (fun j _ hj ↦ by simp [Fin.ext_iff.ne.mp hj]) (by simp)]; simp
  · exact sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ a by omega]

private lemma sum_ite_succ_mul {N : ℕ} {a : ℕ} (ha : a ≤ N) (c : ℝ) (h : Fin N → ℝ) :
    (∑ j : Fin N, if j.1 + 1 = a then c * h j else 0) =
      if h1 : 1 ≤ a then c * h ⟨a - 1, by omega⟩ else 0 := by
  split_ifs with h1
  · rw [sum_eq_single ⟨a - 1, by omega⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun e ↦ absurd (Fin.ext (by omega : j.1 = a - 1)) hj)
      (by simp)]; simp [show a - 1 + 1 = a by omega]
  · exact sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ a by omega]

/-- Birth–death Markov generator matrix on `{0, ..., m}` with upward rate `k γ` (`1 ≤ k < m`),
downward rate `k δ` (`1 ≤ k`), and absorbing state `0`. -/
def birthDeathGenerator (m : ℕ) (γ δ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k j ↦
    (if j = k then -(birthRate m γ k + deathRate m δ k) else 0) +
    (if j.1 = k.1 + 1 then birthRate m γ k else 0) +
    (if j.1 + 1 = k.1 then deathRate m δ k else 0)

/-- Entrywise formula for `birthDeathGenerator m γ δ`. -/
@[simp] theorem birthDeathGenerator_apply (m : ℕ) (γ δ : ℝ) (k j : Fin (m + 1)) :
    birthDeathGenerator m γ δ k j =
      (if j = k then -((if 1 ≤ k.1 ∧ k.1 < m then (k.1 : ℝ) * γ else 0) +
        (if 1 ≤ k.1 then (k.1 : ℝ) * δ else 0)) else 0) +
      (if j.1 = k.1 + 1 then (if 1 ≤ k.1 ∧ k.1 < m then (k.1 : ℝ) * γ else 0) else 0) +
      (if j.1 + 1 = k.1 then (if 1 ≤ k.1 then (k.1 : ℝ) * δ else 0) else 0) := by
  dsimp only [birthDeathGenerator, Matrix.of_apply, birthRate, deathRate]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The birth–death generator is a valid Markov generator whenever `γ ≥ 0` and `δ ≥ 0`. -/
theorem birthDeathGenerator_isMarkovGenerator {m : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    (birthDeathGenerator m γ δ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨(Matrix.isMetzler_iff).mpr fun k j hkj ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [birthDeathGenerator, Matrix.of_apply, birthRate, deathRate]
    simp only [hkj.symm, ↓reduceIte, zero_add]
    exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · simp only [birthDeathGenerator, Matrix.of_apply, sum_add_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte]
    have h1 := sum_ite_eq_mul (N := m + 1) (k.1 + 1) (birthRate m γ k) (fun _ ↦ (1 : ℝ))
    have h2 := sum_ite_succ_mul (Nat.le_of_lt k.2) (deathRate m δ k) (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1 h2; rw [h1, h2]
    have hk := k.2; dsimp only [birthRate, deathRate]
    by_cases hk1 : 1 ≤ k.1 <;> by_cases hkm : k.1 < m <;>
      simp [hk1, hkm, show k.1 + 1 < m + 1 ↔ k.1 < m by omega]

/-- Action of `birthDeathGenerator m γ δ` on `g : Fin (m + 1) → ℝ`. -/
theorem birthDeathGenerator_mulVec (m : ℕ) (γ δ : ℝ) (g : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) :
    (birthDeathGenerator m γ δ *ᵥ g) k =
      (if h : 1 ≤ k.1 ∧ k.1 < m then
        (k.1 : ℝ) * γ * (g ⟨k.1 + 1, by omega⟩ - g k) else 0) +
      (if h : 1 ≤ k.1 then (k.1 : ℝ) * δ * (g ⟨k.1 - 1, by omega⟩ - g k) else 0) := by
  simp only [birthDeathGenerator, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    sum_ite_eq_mul, sum_ite_succ_mul (Nat.le_of_lt k.2)]
  have hk := k.2; dsimp only [birthRate, deathRate]
  by_cases hk1 : 1 ≤ k.1 <;> by_cases hkm : k.1 < m <;>
    simp [hk1, hkm, show k.1 + 1 < m + 1 ↔ k.1 < m by omega] <;> ring

end BirthDeathGenerator

/-! ### 2. Semigroup Monotonicity and Sub-Eigenfunction Evolution -/
section SemigroupProperties

private lemma hasDerivAt_exp_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) (s : ℝ) (k : n) :
    HasDerivAt (fun r ↦ (NormedSpace.exp (r • M) *ᵥ v) k)
      ((M *ᵥ (NormedSpace.exp (s • M) *ᵥ v)) k) s := by
  refine (HasDerivAt.fun_sum (u := univ) fun j _ ↦
    (Matrix.hasDerivAt_exp_smul_const_apply M s k j).mul_const (v j)).congr_deriv ?_
  rw [Matrix.exp_smul_mul_self M s]
  simpa [Matrix.mulVec, dotProduct] using
    (congrFun (Matrix.mulVec_mulVec v M (NormedSpace.exp (s • M))) k).symm

private def diffBirthDeathMatrix (m : ℕ) (γ δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    (if j = i then
      -(birthRate m γ ⟨i.1, by omega⟩ + deathRate m δ ⟨i.1 + 1, by omega⟩) else 0) +
    (if j.1 = i.1 + 1 then birthRate m γ ⟨i.1 + 1, by omega⟩ else 0) +
    (if j.1 + 1 = i.1 then deathRate m δ ⟨i.1, by omega⟩ else 0)

private lemma birthDeathGenerator_mulVec_diff (m : ℕ) (γ δ : ℝ) (f : Fin (m + 1) → ℝ)
    (i : Fin m) :
    (birthDeathGenerator m γ δ *ᵥ f) ⟨i.1 + 1, by omega⟩ -
      (birthDeathGenerator m γ δ *ᵥ f) ⟨i.1, by omega⟩ =
      (diffBirthDeathMatrix m γ δ *ᵥ
        fun k : Fin m ↦ f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩) i := by
  rw [birthDeathGenerator_mulVec, birthDeathGenerator_mulVec]
  simp only [diffBirthDeathMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    sum_ite_eq_mul, sum_ite_succ_mul (Nat.le_of_lt i.2)]
  have hi := i.2; dsimp only [birthRate, deathRate]
  by_cases hi1 : 1 ≤ i.1 <;> by_cases him : i.1 + 1 < m <;>
    (simp [hi1, him, show i.1 < m by omega]; ring)

/-- The birth–death semigroup `exp (t • Q_Z)` preserves monotonicity on `Fin (m + 1)`. -/
theorem birthDeathGenerator_exp_smul_monotone {m : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {g : Fin (m + 1) → ℝ} (hg : Monotone g) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (NormedSpace.exp (t • birthDeathGenerator m γ δ) *ᵥ g) := by
  let Q := birthDeathGenerator m γ δ; let D := diffBirthDeathMatrix m γ δ
  let d : ℝ → Fin m → ℝ := fun s i ↦
    (NormedSpace.exp (s • Q) *ᵥ g) ⟨i.1 + 1, by omega⟩ -
    (NormedSpace.exp (s • Q) *ᵥ g) ⟨i.1, by omega⟩
  have hd_nonneg (i : Fin m) : 0 ≤ d t i := by
    let φ : ℝ → ℝ := fun s ↦ (NormedSpace.exp ((t - s) • D) *ᵥ d s) i
    have hφ_deriv (s : ℝ) : HasDerivAt φ 0 s := by
      have hd_deriv (j : Fin m) : HasDerivAt (fun r ↦ d r j) ((D *ᵥ d s) j) s :=
        ((hasDerivAt_exp_smul_mulVec Q g s ⟨j.1 + 1, by omega⟩).sub
          (hasDerivAt_exp_smul_mulVec Q g s ⟨j.1, by omega⟩)).congr_deriv
          (birthDeathGenerator_mulVec_diff m γ δ (NormedSpace.exp (s • Q) *ᵥ g) j)
      have hsum : HasDerivAt (fun r ↦ ∑ j : Fin m, NormedSpace.exp ((t - r) • D) i j * d r j)
          (∑ j : Fin m, (-((NormedSpace.exp ((t - s) • D) * D) i j) * d s j +
            NormedSpace.exp ((t - s) • D) i j * (D *ᵥ d s) j)) s :=
        HasDerivAt.fun_sum (u := univ) fun j _ ↦
          ((HasDerivAt.comp s (Matrix.hasDerivAt_exp_smul_const_apply D (t - s) i j)
            (by simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s))).congr_deriv
            (by ring)).mul (hd_deriv j)
      have hassoc : ∑ j : Fin m, (NormedSpace.exp ((t - s) • D) * D) i j * d s j =
          ∑ j : Fin m, NormedSpace.exp ((t - s) • D) i j * (D *ᵥ d s) j := by
        simpa [Matrix.mulVec, dotProduct] using
          (congrFun (Matrix.mulVec_mulVec (d s) (NormedSpace.exp ((t - s) • D)) D) i).symm
      exact hsum.congr_deriv (by
        simp only [neg_mul, sum_add_distrib, sum_neg_distrib, hassoc, neg_add_cancel])
    have hD : D.IsMetzler := (Matrix.isMetzler_iff).mpr fun a b hab ↦ by
      dsimp only [D, diffBirthDeathMatrix, Matrix.of_apply, birthRate, deathRate]
      simp only [hab.symm, ↓reduceIte, zero_add]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    rw [show d t i = (NormedSpace.exp (t • D) *ᵥ d 0) i by
      simpa [φ] using is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
        (fun s ↦ (hφ_deriv s).deriv) t 0]
    refine (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg D).mp hD t ht (d 0) (fun j ↦ ?_) i
    simp only [d, zero_smul, exp_zero, Matrix.one_mulVec]
    exact sub_nonneg.mpr (hg (Fin.mk_le_mk.mpr (Nat.le_succ j.1)))
  intro a b hab
  have hle : ∀ (k : ℕ) (hk : k < m + 1), a.1 ≤ k →
      (NormedSpace.exp (t • Q) *ᵥ g) a ≤ (NormedSpace.exp (t • Q) *ᵥ g) ⟨k, hk⟩ := by
    intro k hk hak; induction k, hak using Nat.le_induction with
    | base => rw [show (⟨a.1, hk⟩ : Fin (m + 1)) = a from Fin.ext rfl]
    | succ k hak ih => exact (ih (by omega)).trans (sub_nonneg.mp (hd_nonneg ⟨k, by omega⟩))
  exact hle b.1 b.2 hab

private lemma subeigenfunction_exp_smul_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsMarkovGenerator) (c : ℝ) {u : n → ℝ}
    (hsub : ∀ k, -(c * u k) ≤ (Q *ᵥ u) k) (t : ℝ) (ht : 0 ≤ t) (k : n) :
    Real.exp (-(c * t)) * u k ≤ (NormedSpace.exp (t • Q) *ᵥ u) k := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (NormedSpace.exp (s • Q) *ᵥ u) k
  have hφ_deriv (s : ℝ) : HasDerivAt φ
      (Real.exp (c * s) * (NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ u + c • u)) k) s := by
    refine ((by simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp :
      HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s).mul
      (hasDerivAt_exp_smul_mulVec Q u s k)).congr_deriv ?_
    have hcomm : (Q *ᵥ (NormedSpace.exp (s • Q) *ᵥ u)) k =
        (NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ u)) k := by
      simpa [Matrix.mulVec_mulVec] using
        congrFun (congrArg (· *ᵥ u) (Matrix.exp_smul_mul_self Q s).symm) k
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hcomm]; ring
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hφ_deriv s).deriv]
        refine mul_nonneg (Real.exp_pos _).le (sum_nonneg fun j _ ↦ mul_nonneg
          ((Matrix.isStochasticMatrix_exp_smul hQ hs.le).nonneg k j) ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hsub j])
  have hle : u k ≤ φ t := by simpa [φ] using hmono (le_refl (0 : ℝ)) ht ht
  calc Real.exp (-(c * t)) * u k ≤ Real.exp (-(c * t)) * φ t :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = (NormedSpace.exp (t • Q) *ᵥ u) k := by
        dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end SemigroupProperties

/-! ### 3. Harmonic Sub-Solution for the Birth–Death Chain -/
section HarmonicSubsolution

private noncomputable def harmonicSubsolution (m : ℕ) (r : ℝ) (k : Fin (m + 1)) : ℝ :=
  (1 - r ^ k.1) / (1 - r ^ m)

private lemma harmonicSubsolution_monotone {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : Monotone (harmonicSubsolution m r) :=
  fun _ _ hab ↦ div_le_div_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_of_le_one hr0.le hr1.le hab) 1)
    (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).le

private lemma harmonicSubsolution_bounds {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    harmonicSubsolution m r 0 = 0 ∧
      ∀ k : Fin (m + 1), 0 ≤ harmonicSubsolution m r k ∧ harmonicSubsolution m r k ≤ 1 := by
  have h0 : harmonicSubsolution m r 0 = 0 := by simp [harmonicSubsolution]
  have hmono := harmonicSubsolution_monotone hm hr0 hr1
  have hden : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  refine ⟨h0, fun k ↦ ⟨by simpa [h0] using hmono (Fin.zero_le k), ?_⟩⟩
  exact (hmono (show k ≤ ⟨m, Nat.lt_succ_self m⟩ from Nat.lt_succ_iff.mp k.2)).trans_eq
    (by simp [harmonicSubsolution, div_self hden.ne'])

private lemma harmonicSubsolution_subeigenfunction {m : ℕ} (hm : 1 ≤ m) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hr1 : δ / γ < 1) (k : Fin (m + 1)) :
    let r := δ / γ; let α := (1 - r) * r ^ (m - 1) / (1 - r ^ m);
    -((α * (m : ℝ) * δ) * harmonicSubsolution m r k) ≤
      (birthDeathGenerator m γ δ *ᵥ harmonicSubsolution m r) k := by
  intro r α
  have hr0 : 0 < r := div_pos hδ hγ
  have hden : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have hα_nn : 0 ≤ α :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0.le _)) hden.le
  obtain ⟨h0, hb⟩ := harmonicSubsolution_bounds hm hr0 hr1
  rw [birthDeathGenerator_mulVec]
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk1
  · obtain rfl : k = 0 := Fin.ext hk0; simp [h0]
  · have hk1' : 1 ≤ k.1 := hk1
    by_cases hkm : k.1 < m
    · have hzero : (if h : 1 ≤ k.1 ∧ k.1 < m then (k.1 : ℝ) * γ *
          (harmonicSubsolution m r ⟨k.1 + 1, by omega⟩ - harmonicSubsolution m r k) else 0) +
          (if h : 1 ≤ k.1 then (k.1 : ℝ) * δ *
            (harmonicSubsolution m r ⟨k.1 - 1, by omega⟩ - harmonicSubsolution m r k) else 0) =
          0 := by
        simp only [hk1', hkm, and_self, ↓reduceDIte]; dsimp only [harmonicSubsolution]
        have hpow_k : r ^ k.1 = r ^ (k.1 - 1) * r := by
          conv_lhs => rw [show k.1 = (k.1 - 1) + 1 by omega, pow_succ]
        rw [(div_mul_cancel₀ δ hγ.ne').symm, pow_succ, hpow_k]
        dsimp only [r]; field_simp [hden.ne', hγ.ne']; ring
      rw [hzero]; exact neg_nonpos.mpr
        (mul_nonneg (mul_nonneg (mul_nonneg hα_nn (Nat.cast_nonneg m)) hδ.le) (hb k).1)
    · have hk := k.2; obtain rfl : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
      have hum : harmonicSubsolution m r ⟨m, Nat.lt_succ_self m⟩ = 1 := by
        simp [harmonicSubsolution, div_self hden.ne']
      simp only [hm, lt_irrefl, and_false, ↓reduceDIte, hum, mul_one]
      dsimp only [harmonicSubsolution, α]
      have hpow_m : r ^ m = r ^ (m - 1) * r := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      exact le_of_eq (by field_simp [hden.ne']; rw [hpow_m]; ring)

private lemma harmonicSubsolution_time_lower_bound {m : ℕ} (hm : 1 ≤ m) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hr1 : δ / γ < 1) {k : Fin (m + 1)} (hk : 1 ≤ k.1) :
    let r := δ / γ; let t := (Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ) * δ);
    Real.exp (-1 / 2) * ((1 - r) / (1 - r ^ m)) ≤
      (NormedSpace.exp (t • birthDeathGenerator m γ δ) *ᵥ harmonicSubsolution m r) k := by
  intro r t
  have hr0 : 0 < r := div_pos hδ hγ
  have hden : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (1 - r) * r ^ (m - 1) / (1 - r ^ m)
  have hsub := subeigenfunction_exp_smul_le
    (birthDeathGenerator_isMarkovGenerator hγ.le hδ.le) (α * (m : ℝ) * δ)
    (harmonicSubsolution_subeigenfunction hm hγ hδ hr1) t
    (div_nonneg (Nat.cast_nonneg _) (by positivity)) k
  have hfrac_le : (1 - r) / (1 - r ^ m) ≤ 1 :=
    (div_le_one hden).mpr (sub_le_sub_left (by simpa using pow_le_pow_of_le_one hr0.le hr1.le hm) 1)
  have hfrac_nn : 0 ≤ (1 - r) / (1 - r ^ m) := div_nonneg (sub_nonneg.mpr hr1.le) hden.le
  have hpow_pos : 0 < r ^ (m - 1) := pow_pos hr0 (m - 1)
  have hfloor_le : r ^ (m - 1) * (Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr hpow_pos.le))
      hpow_pos.le).trans_eq (mul_inv_cancel₀ hpow_pos.ne')
  have hexp_arg : -1 / 2 ≤ -((α * (m : ℝ) * δ) * t) := by
    rw [show (α * (m : ℝ) * δ) * t = (1 / 2 : ℝ) * ((1 - r) / (1 - r ^ m)) *
      (r ^ (m - 1) * (Nat.floor ((r ^ (m - 1))⁻¹) : ℝ)) by
      dsimp only [α, t]; field_simp [hden.ne', hm_pos.ne', hδ.ne']]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hfrac_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hfloor_le (mul_nonneg hpow_pos.le (Nat.cast_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1 / 2 * 1)]
  have hu_ge : (1 - r) / (1 - r ^ m) ≤ harmonicSubsolution m r k := by
    rw [show (1 - r) / (1 - r ^ m) = harmonicSubsolution m r ⟨1, by omega⟩ by
      simp [harmonicSubsolution]]
    exact harmonicSubsolution_monotone hm hr0 hr1 (show (⟨1, by omega⟩ : Fin (m + 1)) ≤ k from hk)
  exact (mul_le_mul (Real.exp_le_exp.mpr hexp_arg) hu_ge hfrac_nn (Real.exp_pos _).le).trans hsub

end HarmonicSubsolution

/-! ### 4. Generator Comparison and Duhamel Semigroup Domination -/
section GeneratorComparison

private def infectedClamp {V : Type*} [Fintype V] (m : ℕ) (x : V → Bool) : Fin (m + 1) :=
  ⟨min (infectedCount x) m, by omega⟩

private lemma infectedClamp_zeroState {V : Type*} [Fintype V] (m : ℕ) :
    infectedClamp m (zeroState : V → Bool) = 0 := by ext; simp [infectedClamp, infectedCount_def]

private lemma infectedCount_update {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → Bool) (i : V) :
    (x i = true → infectedCount (Function.update x i (!x i)) = infectedCount x - 1) ∧
    (x i = false → infectedCount (Function.update x i (!x i)) = infectedCount x + 1) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [infectedCount_def, infectedCount_def, show univ.filter
      (fun j ↦ Function.update x i (!x i) j = true) = (univ.filter (fun j ↦ x j = true)).erase i
      from by ext j; by_cases hji : j = i <;> simp [hji, hx]]
    exact card_erase_of_mem (mem_filter.mpr ⟨mem_univ i, hx⟩)
  · rw [infectedCount_def, infectedCount_def, show univ.filter
      (fun j ↦ Function.update x i (!x i) j = true) = insert i (univ.filter (fun j ↦ x j = true))
      from by ext j; by_cases hji : j = i <;> simp [hji, hx]]
    exact card_insert_of_notMem (by simp [hx])

private lemma sum_susceptible_infectionRate_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (hemax : 2 ≤ maxEdgeSize H) {β : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ}
    (hf_nn : ∀ r ≥ 0, 0 ≤ f r) (hconc : ConcaveOn ℝ (Set.Ici 0) f) {x : V → Bool}
    (hx1 : 1 ≤ infectedCount x) (hxm : infectedCount x ≤ Fintype.card V / 2) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let γ := β * (f M / M) * cheegerConstant H m;
    (infectedCount x : ℝ) * γ ≤
      ∑ i ∈ univ.filter (fun j ↦ x j = false), infectionRate H β f x i := by
  intro m M γ
  let S : Finset V := univ.filter (fun j ↦ x j = false)
  have hSc_card : Sᶜ.card = infectedCount x := by
    rw [show Sᶜ = univ.filter (fun j ↦ x j = true) by
      ext j; simp only [S, mem_compl, mem_filter, mem_univ, true_and]; cases x j <;> simp,
      infectedCount_def]
  have hM_pos : 0 < M := sub_pos.mpr (by exact_mod_cast (by omega : 1 < maxEdgeSize H))
  have hsum_eq : ∑ i ∈ S, infectionRate H β f x i = β * boundaryInfectionRate H f S := by
    simp only [infectionRate_apply, boundaryInfectionRate_apply, Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun h _ ↦ ?_
    rw [show (∑ j : V, stateIndicator x j * incidenceMatrix H j h) = ∑ j ∈ Sᶜ, incidenceMatrix H j h
      by rw [← sum_add_sum_compl S, sum_eq_zero (fun j hj ↦ by
        simp [stateIndicator_apply, (mem_filter.mp hj).2]), zero_add]
         exact sum_congr rfl fun j hj ↦ by
           simp [stateIndicator_apply, (by simpa [S] using hj : x j = true)]]
  have hE_le : (f M / M) * boundaryInfectionRate H id S ≤ boundaryInfectionRate H f S := by
    simp only [boundaryInfectionRate_apply, id_eq]; rw [Finset.mul_sum]
    refine sum_le_sum fun i hi ↦ ?_; rw [Finset.mul_sum]; refine sum_le_sum fun h _ ↦ ?_
    by_cases hih : i ∈ (h : Set V)
    · have hih1 : incidenceMatrix H i h = 1 := by classical simp [incidenceMatrix_apply, hih]
      rw [hih1, one_mul, one_mul]; set z := ∑ j ∈ Sᶜ, incidenceMatrix H j h
      have ha : 0 ≤ 1 - z / M := sub_nonneg.mpr
        ((div_le_one hM_pos).mpr (card_compl_inter_edge_le_maxEdgeSize_sub_one H S hi hih))
      have hcv := hconc.2 (le_refl (0 : ℝ)) hM_pos.le ha
        (div_nonneg (sum_nonneg fun j _ ↦ incidenceMatrix_nonneg H j h) hM_pos.le) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hM_pos.ne'] at hcv
      linarith [mul_nonneg ha (hf_nn 0 le_rfl), show f M / M * z = z / M * f M by ring]
    · have hih0 : incidenceMatrix H i h = 0 := by classical simp [incidenceMatrix_apply, hih]
      simp [hih0]
  have hsym : boundaryInfectionRate H id S = boundaryInfectionRate H id Sᶜ :=
    calc boundaryInfectionRate H id S
        = ∑ i ∈ S, ∑ j ∈ Sᶜ, cooccurrenceMatrix H i j := boundaryInfectionRate_id_eq_cut H S
      _ = ∑ j ∈ Sᶜ, ∑ i ∈ S, cooccurrenceMatrix H i j := sum_comm
      _ = ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜᶜ, cooccurrenceMatrix H i j := by
          rw [compl_compl]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
            by simpa using (congrFun (congrFun (cooccurrenceMatrix_transpose H) j) i).symm
      _ = boundaryInfectionRate H id Sᶜ := (boundaryInfectionRate_id_eq_cut H Sᶜ).symm
  have hcheeger : (infectedCount x : ℝ) * cheegerConstant H m ≤
      boundaryInfectionRate H id Sᶜ := by
    have hle := csInf_le (cheegerFunctional_bddBelow H m (fun _ hx ↦ hx))
      ⟨Sᶜ, by omega, by omega, rfl⟩
    change sInf {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ m ∧
      r = boundaryInfectionRate H id S / (S.card : ℝ)} ≤
      boundaryInfectionRate H id Sᶜ / (Sᶜ.card : ℝ) at hle
    rw [← cheegerFunctional_def, ← cheegerConstant_def] at hle
    have hcard_pos : (0 : ℝ) < (Sᶜ.card : ℝ) := by exact_mod_cast (by omega : 0 < Sᶜ.card)
    rwa [le_div_iff₀ hcard_pos, mul_comm, hSc_card] at hle
  calc (infectedCount x : ℝ) * γ
      = (β * (f M / M)) * ((infectedCount x : ℝ) * cheegerConstant H m) := by dsimp only [γ]; ring
    _ ≤ (β * (f M / M)) * boundaryInfectionRate H id S := mul_le_mul_of_nonneg_left
          (hsym ▸ hcheeger) (mul_nonneg hβ (div_nonneg (hf_nn M hM_pos.le) hM_pos.le))
    _ ≤ β * boundaryInfectionRate H f S := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hE_le hβ
    _ = ∑ i ∈ S, infectionRate H β f x i := hsum_eq.symm

private lemma birthDeathGenerator_mulVec_le_sisGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) (hemax : 2 ≤ maxEdgeSize H)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {f : ℝ → ℝ} (hf_nn : ∀ r ≥ 0, 0 ≤ f r)
    (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    {g : Fin (Fintype.card V / 2 + 1) → ℝ} (hg : Monotone g) (x : V → Bool) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let γ := β * (f M / M) * cheegerConstant H m;
    (birthDeathGenerator m γ δ *ᵥ g) (infectedClamp m x) ≤
      (sisGenerator H β δ f *ᵥ (g ∘ infectedClamp m)) x := by
  intro m M γ
  have hm1 : 1 ≤ m := Nat.div_pos hcard (by decide)
  let S : Finset V := univ.filter (fun j ↦ x j = false)
  have hSc_eq : Sᶜ = univ.filter (fun j ↦ x j = true) := by
    ext j; simp only [S, mem_compl, mem_filter, mem_univ, true_and]; cases x j <;> simp
  have hsis : (sisGenerator H β δ f *ᵥ (g ∘ infectedClamp m)) x =
      (infectedCount x : ℝ) * δ *
        (g ⟨min (infectedCount x - 1) m, by omega⟩ - g (infectedClamp m x)) +
      (∑ i ∈ S, infectionRate H β f x i) *
        (g ⟨min (infectedCount x + 1) m, by omega⟩ - g (infectedClamp m x)) := by
    rw [sisGenerator_def, sisGeneratorOfRates_mulVec, ← sum_add_sum_compl S]
    have hS_part : ∑ i ∈ S, (if x i then δ else infectionRate H β f x i) *
        ((g ∘ infectedClamp m) (Function.update x i (!x i)) - (g ∘ infectedClamp m) x) =
        (∑ i ∈ S, infectionRate H β f x i) *
          (g ⟨min (infectedCount x + 1) m, by omega⟩ - g (infectedClamp m x)) := by
      rw [sum_mul]; refine sum_congr rfl fun i hi ↦ ?_
      have hxf : x i = false := (mem_filter.mp hi).2
      have hcnt := (infectedCount_update x i).2 hxf; simp only [hxf, Bool.not_false] at hcnt
      simp only [Function.comp_apply, hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        infectedClamp, hcnt]
    have hSc_part : ∑ i ∈ Sᶜ, (if x i then δ else infectionRate H β f x i) *
        ((g ∘ infectedClamp m) (Function.update x i (!x i)) - (g ∘ infectedClamp m) x) =
        (infectedCount x : ℝ) * δ *
          (g ⟨min (infectedCount x - 1) m, by omega⟩ - g (infectedClamp m x)) := by
      have hcongr : ∀ i ∈ Sᶜ, (if x i then δ else infectionRate H β f x i) *
          ((g ∘ infectedClamp m) (Function.update x i (!x i)) - (g ∘ infectedClamp m) x) =
          δ * (g ⟨min (infectedCount x - 1) m, by omega⟩ - g (infectedClamp m x)) := by
        intro i hi; have hxt : x i = true := by simpa [S] using hi
        have hcnt := (infectedCount_update x i).1 hxt; simp only [hxt, Bool.not_true] at hcnt
        simp only [Function.comp_apply, hxt, ↓reduceIte, Bool.not_true, infectedClamp, hcnt]
      rw [sum_congr rfl hcongr, sum_const, hSc_eq, ← infectedCount_def, nsmul_eq_mul]; ring
    linarith
  rw [hsis, birthDeathGenerator_mulVec]
  rcases Nat.eq_zero_or_pos (infectedCount x) with hk0 | hk1
  · rw [show infectedClamp m x = 0 from Fin.ext (by simp [infectedClamp, hk0]),
      show (⟨min (infectedCount x + 1) m, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ from
        Fin.ext (by simp [hk0]; omega), show (infectedCount x : ℝ) = 0 by simp [hk0]]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    rw [show ((if h : 1 ≤ 0 ∧ 0 < m then (0 : ℝ) else 0) +
      (if h : 1 ≤ 0 then (0 : ℝ) else 0)) = 0 by simp]
    exact mul_nonneg (sum_nonneg fun i _ ↦ infectionRate_nonneg H hβ hf_nn x i)
      (sub_nonneg.mpr (hg (Fin.zero_le _)))
  · let km : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hm1' : 1 ≤ km.1 := hm1; have hnlt : ¬ km.1 < m := lt_irrefl m
    rcases lt_trichotomy (infectedCount x) m with hkm | hkm_eq | hmk
    · let k : Fin (m + 1) := ⟨infectedCount x, by omega⟩
      have hk1' : 1 ≤ k.1 := hk1; have hkm' : k.1 < m := hkm
      rw [show infectedClamp m x = k from Fin.ext (by simp [infectedClamp, k]; omega),
        show (⟨min (infectedCount x + 1) m, by omega⟩ : Fin (m + 1)) =
          ⟨k.1 + 1, by omega⟩ from Fin.ext (by simp [k]; omega),
        show (⟨min (infectedCount x - 1) m, by omega⟩ : Fin (m + 1)) =
          ⟨k.1 - 1, by omega⟩ from Fin.ext (by simp [k]; omega)]
      simp only [hk1', hkm', and_self, ↓reduceDIte]
      have hrate := sum_susceptible_infectionRate_ge H hemax hβ hf_nn hconc hk1 hkm.le
      have hdiff_nn : 0 ≤ g ⟨k.1 + 1, by omega⟩ - g k :=
        sub_nonneg.mpr (hg (Fin.mk_le_mk.mpr (Nat.le_succ k.1)))
      nlinarith
    · rw [show infectedClamp m x = km from Fin.ext (by simp [infectedClamp, km, hkm_eq]),
        show (⟨min (infectedCount x + 1) m, by omega⟩ : Fin (m + 1)) = km from
          Fin.ext (by simp [km, hkm_eq]),
        show (⟨min (infectedCount x - 1) m, by omega⟩ : Fin (m + 1)) =
          ⟨m - 1, by omega⟩ from Fin.ext (by simp [hkm_eq]),
        show (infectedCount x : ℝ) = m by simp [hkm_eq]]
      simp only [km, hm1', hnlt, and_false, ↓reduceDIte, sub_self, mul_zero, zero_add, add_zero]
      exact le_rfl
    · rw [show infectedClamp m x = km from Fin.ext (by simp [infectedClamp, km]; omega),
        show (⟨min (infectedCount x + 1) m, by omega⟩ : Fin (m + 1)) = km from
          Fin.ext (by simp [km]; omega),
        show (⟨min (infectedCount x - 1) m, by omega⟩ : Fin (m + 1)) = km from
          Fin.ext (by simp [km]; omega)]
      simp only [km, hm1', hnlt, and_false, ↓reduceDIte, sub_self, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg m) hδ)
        (sub_nonpos.mpr (hg (Fin.mk_le_mk.mpr (Nat.sub_le m 1))))

private lemma exp_smul_birthDeathGenerator_le_sisGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) (hemax : 2 ≤ maxEdgeSize H)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {f : ℝ → ℝ} (hf_nn : ∀ r ≥ 0, 0 ≤ f r)
    (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    {u : Fin (Fintype.card V / 2 + 1) → ℝ} (hu : Monotone u) {t : ℝ} (ht : 0 ≤ t)
    (x : V → Bool) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let γ := β * (f M / M) * cheegerConstant H m;
    (NormedSpace.exp (t • birthDeathGenerator m γ δ) *ᵥ u) (infectedClamp m x) ≤
      (NormedSpace.exp (t • sisGenerator H β δ f) *ᵥ (u ∘ infectedClamp m)) x := by
  intro m M γ
  have hm1 : 1 ≤ m := Nat.div_pos hcard (by decide)
  have hM_pos : 0 < M := sub_pos.mpr (by exact_mod_cast (by omega : 1 < maxEdgeSize H))
  have hcheeger_nn : 0 ≤ cheegerConstant H m := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (n := 1)
      (by rw [card_univ]; omega)
    rw [cheegerConstant_def, cheegerFunctional_def]
    exact le_csInf ⟨_, S, by omega, by omega, rfl⟩ (by
      rintro r ⟨T, -, -, rfl⟩
      exact div_nonneg (boundaryInfectionRate_nonneg H (fun _ h ↦ h) T) (Nat.cast_nonneg _))
  have hγ_nn : 0 ≤ γ :=
    mul_nonneg (mul_nonneg hβ (div_nonneg (hf_nn M hM_pos.le) hM_pos.le)) hcheeger_nn
  let Q_bd := birthDeathGenerator m γ δ; let Q_sis := sisGenerator H β δ f
  have hQ_sis : Q_sis.IsMarkovGenerator := isMarkovGenerator_sisGenerator H hβ hδ hf_nn
  let g : ℝ → Fin (m + 1) → ℝ := fun r ↦ NormedSpace.exp (r • Q_bd) *ᵥ u
  have hg_deriv (r : ℝ) (k : Fin (m + 1)) :
      HasDerivAt (fun s ↦ g (t - s) k) (-((Q_bd *ᵥ g (t - r)) k)) r := by
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin (m + 1), NormedSpace.exp ((t - s) • Q_bd) k j * u j)
        (∑ j : Fin (m + 1), -((NormedSpace.exp ((t - r) • Q_bd) * Q_bd) k j) * u j) r :=
      HasDerivAt.fun_sum (u := univ) fun j _ ↦
        ((HasDerivAt.comp r (Matrix.hasDerivAt_exp_smul_const_apply Q_bd (t - r) k j)
          (by simpa using (hasDerivAt_const r t).fun_sub (hasDerivAt_id r))).congr_deriv
          (by ring)).mul_const (u j)
    refine hsum.congr_deriv ?_; rw [Matrix.exp_smul_mul_self Q_bd (t - r)]
    simp only [g, neg_mul, sum_neg_distrib, Matrix.mulVec, dotProduct]
    exact congrArg Neg.neg
      (congrFun (Matrix.mulVec_mulVec u Q_bd (NormedSpace.exp ((t - r) • Q_bd))) k).symm
  let w : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • Q_sis) *ᵥ (g (t - s) ∘ infectedClamp m)) x
  have hw_deriv (s : ℝ) : HasDerivAt w
      (∑ z : V → Bool, NormedSpace.exp (s • Q_sis) x z *
        ((Q_sis *ᵥ (g (t - s) ∘ infectedClamp m)) z -
          (Q_bd *ᵥ g (t - s)) (infectedClamp m z))) s := by
    have hsum : HasDerivAt
        (fun r ↦ ∑ y : V → Bool, NormedSpace.exp (r • Q_sis) x y * g (t - r) (infectedClamp m y))
        (∑ y : V → Bool,
          ((NormedSpace.exp (s • Q_sis) * Q_sis) x y * g (t - s) (infectedClamp m y) +
            NormedSpace.exp (s • Q_sis) x y * (-((Q_bd *ᵥ g (t - s)) (infectedClamp m y))))) s :=
      HasDerivAt.fun_sum (u := univ) fun y _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply Q_sis s x y).mul (hg_deriv s (infectedClamp m y))
    refine hsum.congr_deriv ?_
    have hassoc : ∑ y : V → Bool,
        (NormedSpace.exp (s • Q_sis) * Q_sis) x y * g (t - s) (infectedClamp m y) =
        ∑ z : V → Bool,
          NormedSpace.exp (s • Q_sis) x z * (Q_sis *ᵥ (g (t - s) ∘ infectedClamp m)) z := by
      simpa [Matrix.mulVec, dotProduct] using
        (congrFun (Matrix.mulVec_mulVec (g (t - s) ∘ infectedClamp m)
          (NormedSpace.exp (s • Q_sis)) Q_sis) x).symm
    rw [sum_add_distrib, hassoc]
    simp only [mul_neg, sum_neg_distrib, ← sub_eq_add_neg, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ ↦ (mul_sub _ _ _).symm
  have hw_mono : MonotoneOn w (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hw_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hw_deriv s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hw_deriv s).deriv]
        refine sum_nonneg fun z _ ↦ mul_nonneg
          ((Matrix.isStochasticMatrix_exp_smul hQ_sis hs.1.le).nonneg x z) (sub_nonneg.mpr ?_)
        exact birthDeathGenerator_mulVec_le_sisGenerator H hcard hemax hβ hδ hf_nn hconc
          (birthDeathGenerator_exp_smul_monotone hγ_nn hδ hu (sub_nonneg.mpr hs.2.le)) z)
  simpa [w, g] using hw_mono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht

end GeneratorComparison

/-! ### 5. Public Main Theorems (Theorem 8.5, `main.tex:1346–1354`) -/
section Section8_2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under the spectral condition of Theorem 8.5, `η(ℋ, m) > 0` and
`r = (e_max - 1) δ / (f(e_max - 1) β η(ℋ, m)) ∈ (0, 1)`. -/
theorem persistence_ratio_lt_one (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V)
    (hemax : 2 ≤ maxEdgeSize H) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hfM : 0 < f ((maxEdgeSize H : ℝ) - 1))
    (hspec : (2 * (((maxEdgeSize H : ℝ) - 1) / f ((maxEdgeSize H : ℝ) - 1))) * (δ / β) <
      algebraicConnectivity (cooccurrenceMatrix_isHermitian H) hcard) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let r := (M * δ) / (f M * β * cheegerConstant H m);
    0 < cheegerConstant H m ∧ 0 < r ∧ r < 1 := by
  intro m M r
  have hM : 0 < M := sub_pos.mpr (by exact_mod_cast (by omega : 1 < maxEdgeSize H))
  have hch := cheeger_inequality H hcard
  have hlt : 2 * ((M * δ) / (f M * β)) < 2 * cheegerConstant H m := by
    have : 2 * ((M * δ) / (f M * β)) = (2 * (M / f M)) * (δ / β) := by ring
    linarith
  have hpos : 0 < 2 * ((M * δ) / (f M * β)) := by positivity
  have hη : 0 < cheegerConstant H m := by linarith
  refine ⟨hη, by dsimp only [r]; positivity, ?_⟩
  rw [show r = ((M * δ) / (f M * β)) / cheegerConstant H m by dsimp only [r]; ring, div_lt_one hη]
  linarith

section MainPersistenceBounds

variable (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) (hemax : 2 ≤ maxEdgeSize H)
  {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ x ≥ 0, 0 ≤ f x)
  (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hfM : 0 < f ((maxEdgeSize H : ℝ) - 1))
  (hspec : (2 * (((maxEdgeSize H : ℝ) - 1) / f ((maxEdgeSize H : ℝ) - 1))) * (δ / β) <
    algebraicConnectivity (cooccurrenceMatrix_isHermitian H) hcard)
  {Λ : ℝ} (hΛ : 0 < Λ) (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ f) x ≤ Λ)

include hcard hemax hβ hδ hf0 hf_nn hconc hfM hspec hΛ hbdd

/-- Exponential-time persistence lower bound (Theorem 8.5, `main.tex:1346–1354`) for any
initial distribution `ν₀`:
`(1 - ν₀(0)) (1 - r) / e ≤ ℙ(τ > ⌊r^{-(m-1)}⌋ / (2 m δ))`. -/
theorem persistence_extinctionTime_lower_bound_of_initialDist
    {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let r := (M * δ) / (f M * β * cheegerConstant H m);
    (1 - ν₀ zeroState) * ((1 - r) / Real.exp 1) ≤
      (sisMeasure ν₀ Λ).real
        {p | ENNReal.ofReal ((Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ) * δ)) <
          extinctionTime (sisGenerator H β δ f) Λ p} := by
  intro m M r
  obtain ⟨hν_nn, hν_sum⟩ := (isInitialDist_def ν₀).mp hν
  obtain ⟨hη_pos, hr_pos, hr_lt⟩ := persistence_ratio_lt_one H hcard hemax hβ hδ hfM hspec
  have hm1 : 1 ≤ m := Nat.div_pos hcard (by decide)
  have hM_pos : 0 < M := sub_pos.mpr (by exact_mod_cast (by omega : 1 < maxEdgeSize H))
  let γ := β * (f M / M) * cheegerConstant H m
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hr_eq : r = δ / γ := by
    dsimp only [r, γ]; field_simp [hM_pos.ne', hfM.ne', hβ.ne', hη_pos.ne']
  let t : ℝ := (Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ) * δ)
  have ht_nn : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (by positivity)
  let Q_sis := sisGenerator H β δ f
  have hQ_sis : Q_sis.IsMarkovGenerator := isMarkovGenerator_sisGenerator H hβ.le hδ.le hf_nn
  have hzero_row : ∀ y, Q_sis zeroState y = 0 := fun y ↦ by
    dsimp only [Q_sis]; rw [sisGenerator_def]
    exact sisGeneratorOfRates_zero_row δ (infectionRate_zeroState H β hf0) y
  rw [sisMeasure_real_nonExtinction_eq hQ_sis hΛ hbdd hν hzero_row ht_nn,
    sisMeasure_real_infectedCount_pos_eq hQ_sis hΛ hbdd hν ht_nn]
  let u := harmonicSubsolution m r
  obtain ⟨hu0, hu_bdd⟩ := harmonicSubsolution_bounds hm1 hr_pos hr_lt
  let C : ℝ := Real.exp (-1 / 2) * ((1 - r) / (1 - r ^ m))
  have hrow_ge : ∀ x₀ : V → Bool, (if x₀ ≠ zeroState then C else 0) ≤
      ∑ y : V → Bool, if y ≠ zeroState then NormedSpace.exp (t • Q_sis) x₀ y else 0 := by
    intro x₀; by_cases hx₀ : x₀ = zeroState
    · subst hx₀; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact sum_nonneg fun y _ ↦ by
        by_cases hy : y = zeroState <;>
          simp [hy, (Matrix.isStochasticMatrix_exp_smul hQ_sis ht_nn).nonneg zeroState y]
    · simp only [ne_eq, hx₀, not_false_eq_true, ↓reduceIte]
      have hx_clamp : 1 ≤ (infectedClamp m x₀).1 := by
        have hpos := (infectedCount_pos_iff_ne_zeroState x₀).mpr hx₀
        simp only [infectedClamp]; omega
      have h1 := harmonicSubsolution_time_lower_bound hm1 hγ_pos hδ (hr_eq ▸ hr_lt) hx_clamp
      have h2 := exp_smul_birthDeathGenerator_le_sisGenerator H hcard hemax hβ.le hδ.le
        hf_nn hconc (harmonicSubsolution_monotone hm1 hr_pos hr_lt) ht_nn x₀
      have h3 : (NormedSpace.exp (t • Q_sis) *ᵥ (u ∘ infectedClamp m)) x₀ ≤
          ∑ y : V → Bool, if y ≠ zeroState then NormedSpace.exp (t • Q_sis) x₀ y else 0 := by
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
        refine sum_le_sum fun y _ ↦ ?_
        by_cases hy : y = zeroState
        · subst hy; dsimp only [u]; rw [infectedClamp_zeroState, hu0, mul_zero]; simp
        · simp only [ne_eq, hy, not_false_eq_true, ↓reduceIte]
          exact mul_le_of_le_one_right
            ((Matrix.isStochasticMatrix_exp_smul hQ_sis ht_nn).nonneg x₀ y)
            (hu_bdd (infectedClamp m y)).2
      rw [← hr_eq] at h1; exact h1.trans (h2.trans h3)
  have hsum_lhs : ∑ x₀ : V → Bool, ν₀ x₀ * (if x₀ ≠ zeroState then C else 0) =
      (1 - ν₀ zeroState) * C := by
    rw [← add_sum_erase univ _ (mem_univ zeroState)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
    have herase : ∑ x₀ ∈ univ.erase zeroState, ν₀ x₀ * (if x₀ ≠ zeroState then C else 0) =
        (∑ x₀ ∈ univ.erase zeroState, ν₀ x₀) * C := by
      rw [sum_mul]; exact sum_congr rfl fun x₀ hx₀ ↦ by simp [(mem_erase.mp hx₀).1]
    rw [herase, show ∑ x₀ ∈ univ.erase zeroState, ν₀ x₀ = 1 - ν₀ zeroState by
      linarith [add_sum_erase univ ν₀ (mem_univ zeroState)]]
  have hden : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt (by omega))
  have hr1_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr_lt.le
  have hconst : (1 - r) / Real.exp 1 ≤ C := by
    rw [div_eq_mul_inv, mul_comm (1 - r) (Real.exp 1)⁻¹]
    exact mul_le_mul (by rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by norm_num))
      ((le_div_iff₀ hden).mpr (mul_le_of_le_one_right hr1_nn
        (sub_le_self 1 (pow_nonneg hr_pos.le m)))) hr1_nn (Real.exp_pos _).le
  have h1ν_nn : 0 ≤ 1 - ν₀ zeroState :=
    sub_nonneg.mpr ((single_le_sum (fun x _ ↦ hν_nn x) (mem_univ zeroState)).trans_eq hν_sum)
  calc (1 - ν₀ zeroState) * ((1 - r) / Real.exp 1)
      ≤ (1 - ν₀ zeroState) * C := mul_le_mul_of_nonneg_left hconst h1ν_nn
    _ = ∑ x₀ : V → Bool, ν₀ x₀ * (if x₀ ≠ zeroState then C else 0) := hsum_lhs.symm
    _ ≤ ∑ x₀ : V → Bool, ν₀ x₀ *
          ∑ y : V → Bool, if y ≠ zeroState then NormedSpace.exp (t • Q_sis) x₀ y else 0 :=
        sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left (hrow_ge x₀) (hν_nn x₀)

/-- Theorem 8.5 for any initial distribution `ν₀` supported on non-zero states
(`ν₀(zeroState) = 0`). -/
theorem persistence_extinctionTime_lower_bound_nonzero
    {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀) (hzero : ν₀ zeroState = 0) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let r := (M * δ) / (f M * β * cheegerConstant H m);
    (1 - r) / Real.exp 1 ≤
      (sisMeasure ν₀ Λ).real
        {p | ENNReal.ofReal ((Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ) * δ)) <
          extinctionTime (sisGenerator H β δ f) Λ p} := by
  simpa [hzero] using persistence_extinctionTime_lower_bound_of_initialDist H hcard hemax
    hβ hδ hf0 hf_nn hconc hfM hspec hΛ hbdd hν

/-- Theorem 8.5 for any deterministic initial configuration `x₀` with at least one infected node
(`0 < infectedCount x₀`). -/
theorem persistence_extinctionTime_lower_bound_dirac
    {x₀ : V → Bool} (hx₀ : 0 < infectedCount x₀) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let r := (M * δ) / (f M * β * cheegerConstant H m);
    let ν₀ : (V → Bool) → ℝ := fun y ↦ if y = x₀ then 1 else 0;
    (1 - r) / Real.exp 1 ≤
      (sisMeasure ν₀ Λ).real
        {p | ENNReal.ofReal ((Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ) * δ)) <
          extinctionTime (sisGenerator H β δ f) Λ p} := by
  intro m M r ν₀
  have hν : IsInitialDist ν₀ := (isInitialDist_def ν₀).mpr
    ⟨fun y ↦ by dsimp only [ν₀]; split_ifs <;> norm_num, by simp [ν₀]⟩
  have hne : zeroState ≠ x₀ := ((infectedCount_pos_iff_ne_zeroState x₀).mp hx₀).symm
  exact persistence_extinctionTime_lower_bound_nonzero H hcard hemax hβ hδ hf0 hf_nn hconc hfM
    hspec hΛ hbdd hν (ite_eq_right_iff.mpr fun h ↦ absurd h hne)

/-- Theorem 8.5 for an i.i.d. Bernoulli(`i₀`) initial product distribution. -/
theorem persistence_extinctionTime_lower_bound_bernoulli
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) :
    let m := Fintype.card V / 2; let M := (maxEdgeSize H : ℝ) - 1;
    let r := (M * δ) / (f M * β * cheegerConstant H m);
    (1 - (1 - i₀) ^ Fintype.card V) * ((1 - r) / Real.exp 1) ≤
      (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | ENNReal.ofReal ((Nat.floor ((r ^ (m - 1))⁻¹) : ℝ) / (2 * (m : ℝ) * δ)) <
          extinctionTime (sisGenerator H β δ f) Λ p} := by
  have hzero : bernoulliProductDist (V := V) i₀ zeroState = (1 - i₀) ^ Fintype.card V := by
    simp [bernoulliProductDist_apply, zeroState_apply]
  simpa [hzero] using persistence_extinctionTime_lower_bound_of_initialDist H hcard hemax
    hβ hδ hf0 hf_nn hconc hfM hspec hΛ hbdd (isInitialDist_bernoulliProductDist hi₀)

end MainPersistenceBounds
end Section8_2

end Papers.arxiv_2103_07319
