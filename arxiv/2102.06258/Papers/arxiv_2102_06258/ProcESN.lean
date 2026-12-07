module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06258.Defs

/-!
# Procedure 1 Echo State Property and Closed-Form State Representation

This module formalizes the exact state representation, Echo State Property (ESP), and linear
readout identities of the random ESN initialisation construction (Procedure 1) from Section 2 of
*Using Echo State Networks to Approximate Value Functions for Control* (`arXiv:2102.06258v2`),
proved under standard Lean axioms.

## Main declarations

- `shiftMatrix_mulVec`, `inputEmbedMatrix_mulVec`, `shiftMatrix_mulVec_pastWindowVec_add`,
  `shiftMatrix_mulVec_pastWindowVec_shift`: exact action of the delay-shift matrix `S` and
  input-injection matrix `c` on finite past-window vectors.
- `procHalfState`, `procFullState`: closed-form half-state and full sign-doubled ReLU state of
  Procedure 1.
- `procESN_hasCausalESP`, `procESN_hasDelayedESP`, `esnFunctional_procESN_eq`,
  `delayedReservoirFunctional_procESN_eq`: exact causal and delayed ESP for every realisation of
  Procedure 1 weights, with closed-form reservoir functionals, causality, continuity, and
  measurability.
- `procNeuronReadout`, `exists_readout_eq_reluRidgeNet`, `exists_readout_coord`: linear readout
  representations of arbitrary ReLU ridge superpositions and past-window coordinates.
- `pastSeqMap`, `embedPast`, `measurable_past_of_isCausalFunctional`: past-coordinate projection
  and factorization of causal measurable functionals through `pastSigmaAlgebra d`.

## Source correspondence

- `main.tex:396-473` (``): Procedure 1 block matrices, closed-form state,
  and ESP (`procHalfState`, `procFullState`, `procESN_hasCausalESP`, `esnFunctional_procESN_eq`).

## Formalization notes

See `Papers/arxiv_2102_06258/README.md` (`## Formalization Notes`) regarding the state-update
indexing convention in Definition 2.1 (`x_{k+1} = F(x_k, z_k)` vs. the causal convention
`x_k = F(x_{k-1}, z_k)`). Both `procESN_hasCausalESP` and `procESN_hasDelayedESP` are proved here.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Matrix Uniformity

namespace Papers.arxiv_2102_06258

public section

/-! ### Delay-shift and input-injection matrix identities -/

/-- The delay-shift matrix `S` maps `p` to `0` on lag `t = 0` and shifts lag `t - 1` to lag `t`
for `t ≥ 1`. -/
theorem shiftMatrix_mulVec (d T₀ : ℕ) (p : Fin (d * (T₀ + 1)) → ℝ)
    (t : Fin (T₀ + 1)) (j : Fin d) :
    (shiftMatrix d T₀ *ᵥ p) (windowEquiv d T₀ (t, j)) =
      if h : (t : ℕ) = 0 then 0
      else p (windowEquiv d T₀ (⟨(t : ℕ) - 1, by omega⟩, j)) := by
  rw [Matrix.mulVec, dotProduct, ← (windowEquiv d T₀).sum_comp]
  rcases t with ⟨_ | m, hm⟩
  · simp only [↓reduceDIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [shiftMatrix_apply_windowEquiv]
    simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single (⟨m, by omega⟩, j)]
    · rw [shiftMatrix_apply_windowEquiv]
      simp
    · intro c _ hne
      rw [shiftMatrix_apply_windowEquiv]
      have hnot : ¬ (m + 1 = (c.1 : ℕ) + 1 ∧ j = c.2) := by
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext (Fin.ext (by
          have : m = (c.1 : ℕ) := by omega
          exact this.symm)) h2.symm
      simp only [hnot, ↓reduceIte, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- The input-injection matrix `c` places the input vector `v ∈ ℝ^d` in lag `t = 0` and `0` in
all strictly earlier lags `t ≥ 1`. -/
theorem inputEmbedMatrix_mulVec (d T₀ : ℕ) (v : Fin d → ℝ)
    (t : Fin (T₀ + 1)) (j : Fin d) :
    (inputEmbedMatrix d T₀ *ᵥ v) (windowEquiv d T₀ (t, j)) =
      if (t : ℕ) = 0 then v j else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases ht : (t : ℕ) = 0
  · simp only [ht, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · rw [inputEmbedMatrix_apply_windowEquiv]
      simp [ht]
    · intro i _ hi
      rw [inputEmbedMatrix_apply_windowEquiv]
      simp [hi.symm]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inputEmbedMatrix_apply_windowEquiv]
    simp [ht]

/-- Exact one-step past-window recursion at time `0`:
`S *ᵥ pastWindow(T⁻¹ z) + c *ᵥ z₀ = pastWindow(z)`. -/
theorem shiftMatrix_mulVec_pastWindowVec_add (d T₀ : ℕ) (z : SeqSpace d) :
    shiftMatrix d T₀ *ᵥ (pastWindowVec d T₀ ((timeShift d).symm z)).ofLp +
        inputEmbedMatrix d T₀ *ᵥ (z 0).ofLp =
      (pastWindowVec d T₀ z).ofLp := by
  ext idx
  obtain ⟨⟨t, j⟩, rfl⟩ := (windowEquiv d T₀).surjective idx
  simp only [Pi.add_apply, shiftMatrix_mulVec, inputEmbedMatrix_mulVec]
  rcases t with ⟨_ | m, hm⟩
  · simp [pastWindowVec_apply_windowEquiv]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte, add_zero,
      Nat.add_sub_cancel]
    have h1 :
        (pastWindowVec d T₀ ((timeShift d).symm z)).ofLp
            (windowEquiv d T₀ (⟨m, by omega⟩, j)) =
          ((timeShift d).symm z) (-(m : ℤ)) j :=
      pastWindowVec_apply_windowEquiv d T₀ ((timeShift d).symm z) ⟨m, by omega⟩ j
    have h2 :
        (pastWindowVec d T₀ z).ofLp (windowEquiv d T₀ (⟨m + 1, hm⟩, j)) =
          z (-((m + 1 : ℕ) : ℤ)) j :=
      pastWindowVec_apply_windowEquiv d T₀ z ⟨m + 1, hm⟩ j
    rw [h1, h2, timeShift_symm_apply]
    exact congrArg (fun a : ℤ ↦ z a j) (by push_cast; ring)

/-- Exact one-step past-window recursion at arbitrary time `k : ℤ`:
`S *ᵥ pastWindow(T^{k-1} z) + c *ᵥ z_k = pastWindow(T^k z)`. -/
theorem shiftMatrix_mulVec_pastWindowVec_shift (d T₀ : ℕ) (z : SeqSpace d) (k : ℤ) :
    shiftMatrix d T₀ *ᵥ (pastWindowVec d T₀ ((timeShift d ^ (k - 1)) z)).ofLp +
        inputEmbedMatrix d T₀ *ᵥ (z k).ofLp =
      (pastWindowVec d T₀ ((timeShift d ^ k) z)).ofLp := by
  have h := shiftMatrix_mulVec_pastWindowVec_add d T₀ ((timeShift d ^ k) z)
  have hsymm : (timeShift d).symm ((timeShift d ^ k) z) = (timeShift d ^ (k - 1)) z := by
    ext m j
    simp only [timeShift_symm_apply, timeShift_zpow_apply]
    exact congrArg (fun a : ℤ ↦ z a j) (by ring)
  have h0 : ((timeShift d ^ k) z) 0 = z k := by
    simp [timeShift_zpow_apply]
  simpa [hsymm, h0] using h

private lemma weightRowMatrix_mulVec {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (p : Fin (d * (T₀ + 1)) → ℝ) (q : Fin N) :
    (weightRowMatrix a *ᵥ p) q = inner ℝ (a q) (WithLp.toLp 2 p) := by
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [weightRowMatrix_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma barA_mulVec_apply_inl {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (y : Fin (halfDim d N T₀) → ℝ) (p : Fin (d * (T₀ + 1))) :
    (barA d N T₀ a *ᵥ y) (halfEquiv d N T₀ (Sum.inl p)) =
      (shiftMatrix d T₀ *ᵥ fun r ↦ y (halfEquiv d N T₀ (Sum.inl r))) p := by
  rw [Matrix.mulVec, dotProduct, ← (halfEquiv d N T₀).sum_comp, Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct]

private lemma barA_mulVec_apply_inr {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (y : Fin (halfDim d N T₀) → ℝ) (q : Fin N) :
    (barA d N T₀ a *ᵥ y) (halfEquiv d N T₀ (Sum.inr q)) =
      (weightRowMatrix a *ᵥ (shiftMatrix d T₀ *ᵥ fun r ↦ y (halfEquiv d N T₀ (Sum.inl r)))) q := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, ← (halfEquiv d N T₀).sum_comp,
    Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct]

private lemma barC_mulVec_apply_inl {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (v : Fin d → ℝ) (p : Fin (d * (T₀ + 1))) :
    (barC d N T₀ a *ᵥ v) (halfEquiv d N T₀ (Sum.inl p)) =
      (inputEmbedMatrix d T₀ *ᵥ v) p := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [barC_apply_inl]

private lemma barC_mulVec_apply_inr {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (v : Fin d → ℝ) (q : Fin N) :
    (barC d N T₀ a *ᵥ v) (halfEquiv d N T₀ (Sum.inr q)) =
      (weightRowMatrix a *ᵥ (inputEmbedMatrix d T₀ *ᵥ v)) q := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [barC_apply_inr]

private lemma procA_mulVec_apply_inl {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (x : Fin (esnDim d N T₀) → ℝ) (r : Fin (halfDim d N T₀)) :
    (procA d N T₀ a *ᵥ x) (doubleEquiv (halfDim d N T₀) (Sum.inl r)) =
      (barA d N T₀ a *ᵥ fun q ↦
        x (doubleEquiv (halfDim d N T₀) (Sum.inl q)) -
          x (doubleEquiv (halfDim d N T₀) (Sum.inr q))) r := by
  rw [Matrix.mulVec, dotProduct, ← (doubleEquiv (halfDim d N T₀)).sum_comp, Fintype.sum_sum_type]
  simp only [procA_apply_inl_inl, procA_apply_inl_inr, neg_mul, Finset.sum_neg_distrib,
    Matrix.mulVec, dotProduct, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma procA_mulVec_apply_inr {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (x : Fin (esnDim d N T₀) → ℝ) (r : Fin (halfDim d N T₀)) :
    (procA d N T₀ a *ᵥ x) (doubleEquiv (halfDim d N T₀) (Sum.inr r)) =
      -(barA d N T₀ a *ᵥ fun q ↦
        x (doubleEquiv (halfDim d N T₀) (Sum.inl q)) -
          x (doubleEquiv (halfDim d N T₀) (Sum.inr q))) r := by
  rw [Matrix.mulVec, dotProduct, ← (doubleEquiv (halfDim d N T₀)).sum_comp, Fintype.sum_sum_type]
  simp only [procA_apply_inr_inl, procA_apply_inr_inr, neg_mul, Finset.sum_neg_distrib,
    Matrix.mulVec, dotProduct]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma procC_mulVec_apply_inl {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (v : Fin d → ℝ) (r : Fin (halfDim d N T₀)) :
    (procC d N T₀ a *ᵥ v) (doubleEquiv (halfDim d N T₀) (Sum.inl r)) =
      (barC d N T₀ a *ᵥ v) r := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [procC_apply_inl]

private lemma procC_mulVec_apply_inr {d N T₀ : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1))))
    (v : Fin d → ℝ) (r : Fin (halfDim d N T₀)) :
    (procC d N T₀ a *ᵥ v) (doubleEquiv (halfDim d N T₀) (Sum.inr r)) =
      -(barC d N T₀ a *ᵥ v) r := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [procC_apply_inr, neg_mul]

/-! ### Closed-form Procedure 1 state and Echo State Property -/

/-- Closed-form half-state `y(z) = (pastWindow(z), ⟨A_q, pastWindow(z)⟩ + ζ_q)` of Procedure 1
before sign doubling and ReLU activation. -/
noncomputable def procHalfState (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d) :
    EuclideanSpace ℝ (Fin (halfDim d N T₀)) :=
  WithLp.toLp 2 fun r ↦
    Sum.elim (fun p ↦ pastWindowVec d T₀ z p)
      (fun q ↦ inner ℝ (a q) (pastWindowVec d T₀ z) + ζ q)
      ((halfEquiv d N T₀).symm r)

/-- Definitional equation for `procHalfState`. -/
theorem procHalfState_def (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d) :
    procHalfState d N T₀ a ζ z =
      WithLp.toLp 2 fun r ↦
        Sum.elim (fun p ↦ pastWindowVec d T₀ z p)
          (fun q ↦ inner ℝ (a q) (pastWindowVec d T₀ z) + ζ q)
          ((halfEquiv d N T₀).symm r) := by rfl

@[simp]
lemma procHalfState_apply_inl (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d)
    (p : Fin (d * (T₀ + 1))) :
    procHalfState d N T₀ a ζ z (halfEquiv d N T₀ (Sum.inl p)) = pastWindowVec d T₀ z p := by
  simp [procHalfState_def]

@[simp]
lemma procHalfState_apply_inr (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d)
    (q : Fin N) :
    procHalfState d N T₀ a ζ z (halfEquiv d N T₀ (Sum.inr q)) =
      inner ℝ (a q) (pastWindowVec d T₀ z) + ζ q := by
  simp [procHalfState_def]

/-- Closed-form sign-doubled ReLU reservoir state `(σ(y(z)), σ(-y(z)))` of Procedure 1. -/
noncomputable def procFullState (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d) :
    EuclideanSpace ℝ (Fin (esnDim d N T₀)) :=
  WithLp.toLp 2 fun r ↦
    Sum.elim (fun p ↦ Real.relu (procHalfState d N T₀ a ζ z p))
      (fun p ↦ Real.relu (-(procHalfState d N T₀ a ζ z p)))
      ((doubleEquiv (halfDim d N T₀)).symm r)

/-- Definitional equation for `procFullState`. -/
theorem procFullState_def (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d) :
    procFullState d N T₀ a ζ z =
      WithLp.toLp 2 fun r ↦
        Sum.elim (fun p ↦ Real.relu (procHalfState d N T₀ a ζ z p))
          (fun p ↦ Real.relu (-(procHalfState d N T₀ a ζ z p)))
          ((doubleEquiv (halfDim d N T₀)).symm r) := by rfl

@[simp]
lemma procFullState_apply_inl (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d)
    (r : Fin (halfDim d N T₀)) :
    procFullState d N T₀ a ζ z (doubleEquiv (halfDim d N T₀) (Sum.inl r)) =
      Real.relu (procHalfState d N T₀ a ζ z r) := by
  simp [procFullState_def]

@[simp]
lemma procFullState_apply_inr (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d)
    (r : Fin (halfDim d N T₀)) :
    procFullState d N T₀ a ζ z (doubleEquiv (halfDim d N T₀) (Sum.inr r)) =
      Real.relu (-(procHalfState d N T₀ a ζ z r)) := by
  simp [procFullState_def]

private lemma barA_barC_barZeta_procHalfState (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ)
    (z : SeqSpace d) (k : ℤ) (r : Fin (halfDim d N T₀)) :
    (barA d N T₀ a *ᵥ (procHalfState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)).ofLp) r +
        (barC d N T₀ a *ᵥ (z k).ofLp) r + barZeta d N T₀ ζ r =
      procHalfState d N T₀ a ζ ((timeShift d ^ k) z) r := by
  obtain ⟨s, rfl⟩ := (halfEquiv d N T₀).surjective r
  have htop :
      (fun p ↦ (procHalfState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)).ofLp
          (halfEquiv d N T₀ (Sum.inl p))) =
        (pastWindowVec d T₀ ((timeShift d ^ (k - 1)) z)).ofLp := by
    ext p
    exact procHalfState_apply_inl d N T₀ a ζ ((timeShift d ^ (k - 1)) z) p
  have hrec := shiftMatrix_mulVec_pastWindowVec_shift d T₀ z k
  cases s with
  | inl p =>
    rw [barA_mulVec_apply_inl, barC_mulVec_apply_inl, barZeta_apply_inl, add_zero, htop,
      procHalfState_apply_inl]
    exact congr_fun hrec p
  | inr q =>
    rw [barA_mulVec_apply_inr, barC_mulVec_apply_inr, barZeta_apply_inr, htop,
      procHalfState_apply_inr, ← Pi.add_apply, ← Matrix.mulVec_add, hrec, weightRowMatrix_mulVec]

private lemma procFullState_update_eq (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ)
    (z : SeqSpace d) (k : ℤ) :
    procFullState d N T₀ a ζ ((timeShift d ^ k) z) =
      (procESNParams d N T₀ a ζ).update
        (procFullState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)) (z k) := by
  have hdiff :
      (fun q ↦ (procFullState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)).ofLp
            (doubleEquiv (halfDim d N T₀) (Sum.inl q)) -
          (procFullState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)).ofLp
            (doubleEquiv (halfDim d N T₀) (Sum.inr q))) =
        (procHalfState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)).ofLp := by
    ext q
    rw [procFullState_apply_inl, procFullState_apply_inr, Real.relu_sub_relu_neg]
  ext idx
  obtain ⟨s, rfl⟩ := (doubleEquiv (halfDim d N T₀)).surjective idx
  rw [ESNParams.update_apply, procESNParams_A, procESNParams_C, procESNParams_zeta]
  cases s with
  | inl r =>
    rw [procFullState_apply_inl, procA_mulVec_apply_inl, procC_mulVec_apply_inl,
      procZeta_apply_inl, hdiff, barA_barC_barZeta_procHalfState]
  | inr r =>
    rw [procFullState_apply_inr, procA_mulVec_apply_inr, procC_mulVec_apply_inr,
      procZeta_apply_inr, hdiff]
    have hneg :
        -(barA d N T₀ a *ᵥ (procHalfState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)).ofLp) r +
            -(barC d N T₀ a *ᵥ (z k).ofLp) r + -barZeta d N T₀ ζ r =
          -((barA d N T₀ a *ᵥ (procHalfState d N T₀ a ζ ((timeShift d ^ (k - 1)) z)).ofLp) r +
            (barC d N T₀ a *ᵥ (z k).ofLp) r + barZeta d N T₀ ζ r) := by ring
    rw [hneg, barA_barC_barZeta_procHalfState]

/-- Every ESN constructed by Procedure 1 satisfies the causal Echo State Property. -/
theorem procESN_hasCausalESP (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    HasCausalESP (procESNParams d N T₀ a ζ).update := by
  rw [hasCausalESP_iff]
  intro z
  refine ⟨fun k ↦ procFullState d N T₀ a ζ ((timeShift d ^ k) z),
    fun k ↦ procFullState_update_eq d N T₀ a ζ z k, ?_⟩
  intro x hx
  let y : ℤ → Fin (halfDim d N T₀) → ℝ := fun k r ↦
    x k (doubleEquiv (halfDim d N T₀) (Sum.inl r)) -
      x k (doubleEquiv (halfDim d N T₀) (Sum.inr r))
  have hx_inl : ∀ (k : ℤ) (r : Fin (halfDim d N T₀)),
      x k (doubleEquiv (halfDim d N T₀) (Sum.inl r)) =
        Real.relu ((barA d N T₀ a *ᵥ y (k - 1)) r +
          (barC d N T₀ a *ᵥ (z k).ofLp) r + barZeta d N T₀ ζ r) := by
    intro k r
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin (esnDim d N T₀)) ↦
      v (doubleEquiv (halfDim d N T₀) (Sum.inl r))) (hx k)
    simpa [ESNParams.update_apply, procA_mulVec_apply_inl, procC_mulVec_apply_inl,
      procZeta_apply_inl, y] using h
  have hx_inr : ∀ (k : ℤ) (r : Fin (halfDim d N T₀)),
      x k (doubleEquiv (halfDim d N T₀) (Sum.inr r)) =
        Real.relu (-((barA d N T₀ a *ᵥ y (k - 1)) r +
          (barC d N T₀ a *ᵥ (z k).ofLp) r + barZeta d N T₀ ζ r)) := by
    intro k r
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin (esnDim d N T₀)) ↦
      v (doubleEquiv (halfDim d N T₀) (Sum.inr r))) (hx k)
    have hneg :
        -(barA d N T₀ a *ᵥ y (k - 1)) r + -(barC d N T₀ a *ᵥ (z k).ofLp) r +
            -barZeta d N T₀ ζ r =
          -((barA d N T₀ a *ᵥ y (k - 1)) r + (barC d N T₀ a *ᵥ (z k).ofLp) r +
            barZeta d N T₀ ζ r) := by ring
    simpa [ESNParams.update_apply, procA_mulVec_apply_inr, procC_mulVec_apply_inr,
      procZeta_apply_inr, y, hneg] using h
  have hy_eq : ∀ (k : ℤ) (r : Fin (halfDim d N T₀)),
      y k r = (barA d N T₀ a *ᵥ y (k - 1)) r + (barC d N T₀ a *ᵥ (z k).ofLp) r +
        barZeta d N T₀ ζ r := by
    intro k r
    change x k (doubleEquiv (halfDim d N T₀) (Sum.inl r)) -
      x k (doubleEquiv (halfDim d N T₀) (Sum.inr r)) = _
    rw [hx_inl k r, hx_inr k r, Real.relu_sub_relu_neg]
  let p : ℤ → Fin (d * (T₀ + 1)) → ℝ := fun k idx ↦ y k (halfEquiv d N T₀ (Sum.inl idx))
  have hp_rec : ∀ (k : ℤ) (idx : Fin (d * (T₀ + 1))),
      p k idx = (shiftMatrix d T₀ *ᵥ p (k - 1)) idx +
        (inputEmbedMatrix d T₀ *ᵥ (z k).ofLp) idx := by
    intro k idx
    have h := hy_eq k (halfEquiv d N T₀ (Sum.inl idx))
    simpa [p, barA_mulVec_apply_inl, barC_mulVec_apply_inl, barZeta_apply_inl] using h
  have hp_coord : ∀ (n : ℕ) (hn : n < T₀ + 1) (j : Fin d) (k : ℤ),
      p k (windowEquiv d T₀ (⟨n, hn⟩, j)) = z (k - (n : ℤ)) j := by
    intro n
    induction n with
    | zero =>
      intro hn j k
      rw [hp_rec, shiftMatrix_mulVec, inputEmbedMatrix_mulVec]
      simp
    | succ m ih =>
      intro hm j k
      rw [hp_rec, shiftMatrix_mulVec, inputEmbedMatrix_mulVec]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte, add_zero,
        Nat.add_sub_cancel]
      rw [ih (by omega) j (k - 1)]
      exact congrArg (fun a : ℤ ↦ z a j) (by push_cast; ring)
  have hp_eq : ∀ k : ℤ, p k = (pastWindowVec d T₀ ((timeShift d ^ k) z)).ofLp := by
    intro k
    ext idx
    obtain ⟨⟨⟨n, hn⟩, j⟩, rfl⟩ := (windowEquiv d T₀).surjective idx
    rw [hp_coord n hn j k]
    have hpw := pastWindowVec_apply_windowEquiv d T₀ ((timeShift d ^ k) z) ⟨n, hn⟩ j
    change z (k - (n : ℤ)) j =
      pastWindowVec d T₀ ((timeShift d ^ k) z) (windowEquiv d T₀ (⟨n, hn⟩, j))
    rw [hpw, timeShift_zpow_apply]
    exact congrArg (fun a : ℤ ↦ z a j) (by ring)
  have hw_eq : ∀ (k : ℤ) (r : Fin (halfDim d N T₀)),
      (barA d N T₀ a *ᵥ y (k - 1)) r + (barC d N T₀ a *ᵥ (z k).ofLp) r + barZeta d N T₀ ζ r =
        procHalfState d N T₀ a ζ ((timeShift d ^ k) z) r := by
    intro k r
    obtain ⟨s, rfl⟩ := (halfEquiv d N T₀).surjective r
    cases s with
    | inl idx =>
      rw [← hy_eq k (halfEquiv d N T₀ (Sum.inl idx)), procHalfState_apply_inl]
      exact congr_fun (hp_eq k) idx
    | inr q =>
      rw [barA_mulVec_apply_inr, barC_mulVec_apply_inr, barZeta_apply_inr, procHalfState_apply_inr]
      change (weightRowMatrix a *ᵥ (shiftMatrix d T₀ *ᵥ p (k - 1))) q +
          (weightRowMatrix a *ᵥ (inputEmbedMatrix d T₀ *ᵥ (z k).ofLp)) q + ζ q = _
      rw [← Pi.add_apply, ← Matrix.mulVec_add, hp_eq (k - 1),
        shiftMatrix_mulVec_pastWindowVec_shift d T₀ z k, weightRowMatrix_mulVec]
  funext k
  ext idx
  obtain ⟨s, rfl⟩ := (doubleEquiv (halfDim d N T₀)).surjective idx
  cases s with
  | inl r => rw [hx_inl k r, hw_eq k r, procFullState_apply_inl]
  | inr r => rw [hx_inr k r, hw_eq k r, procFullState_apply_inr]

/-- Exact closed-form causal reservoir filter of Procedure 1. -/
theorem causalReservoirFilter_procESN_eq (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ)
    (z : SeqSpace d) (k : ℤ) :
    causalReservoirFilter (procESN_hasCausalESP d N T₀ a ζ) z k =
      procFullState d N T₀ a ζ ((timeShift d ^ k) z) := by
  have huniq := causalReservoirFilter_unique (procESN_hasCausalESP d N T₀ a ζ) (z := z)
    (x := fun m ↦ procFullState d N T₀ a ζ ((timeShift d ^ m) z))
    (fun m ↦ procFullState_update_eq d N T₀ a ζ z m)
  exact (congr_fun huniq k).symm

/-- Exact closed-form ESN reservoir functional `H^{A,C,ζ} = procFullState` for Procedure 1. -/
theorem esnFunctional_procESN_eq (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    esnFunctional (procESNParams d N T₀ a ζ) (procESN_hasCausalESP d N T₀ a ζ) =
      procFullState d N T₀ a ζ := by
  ext z idx
  rw [esnFunctional_def, causalReservoirFunctional_apply, causalReservoirFilter_procESN_eq]
  simp

/-- Every ESN constructed by Procedure 1 also satisfies the delayed Echo State Property. -/
theorem procESN_hasDelayedESP (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    HasDelayedESP (procESNParams d N T₀ a ζ).update :=
  hasCausalESP_iff_hasDelayedESP.mp (procESN_hasCausalESP d N T₀ a ζ)

/-- Exact closed-form delayed reservoir functional of Procedure 1 (shifted by `T⁻¹`). -/
theorem delayedReservoirFunctional_procESN_eq (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (z : SeqSpace d) :
    delayedReservoirFunctional (procESN_hasDelayedESP d N T₀ a ζ) z =
      procFullState d N T₀ a ζ ((timeShift d).symm z) := by
  rw [delayedReservoirFunctional_apply,
    delayedReservoirFilter_eq_causal (procESN_hasCausalESP d N T₀ a ζ) z,
    causalReservoirFilter_procESN_eq]
  simp

/-- The closed-form state `procFullState` is a causal functional of the input sequence. -/
theorem isCausalFunctional_procFullState (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    IsCausalFunctional (procFullState d N T₀ a ζ) := by
  rw [isCausalFunctional_iff]
  intro z y hzy
  have hpw : pastWindowVec d T₀ z = pastWindowVec d T₀ y := by
    ext idx
    obtain ⟨⟨t, j⟩, rfl⟩ := (windowEquiv d T₀).surjective idx
    rw [pastWindowVec_apply_windowEquiv, pastWindowVec_apply_windowEquiv]
    have hk : -(t : ℤ) ≤ 0 := by omega
    rw [hzy (-(t : ℤ)) hk]
  have hhalf : procHalfState d N T₀ a ζ z = procHalfState d N T₀ a ζ y := by
    ext r
    obtain ⟨s, rfl⟩ := (halfEquiv d N T₀).surjective r
    cases s with
    | inl p => rw [procHalfState_apply_inl, procHalfState_apply_inl, hpw]
    | inr q => rw [procHalfState_apply_inr, procHalfState_apply_inr, hpw]
  ext idx
  obtain ⟨s, rfl⟩ := (doubleEquiv (halfDim d N T₀)).surjective idx
  cases s with
  | inl r => rw [procFullState_apply_inl, procFullState_apply_inl, hhalf]
  | inr r => rw [procFullState_apply_inr, procFullState_apply_inr, hhalf]

/-- The Procedure 1 ESN reservoir functional is causal. -/
theorem isCausalFunctional_procESN (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    IsCausalFunctional
      (esnFunctional (procESNParams d N T₀ a ζ) (procESN_hasCausalESP d N T₀ a ζ)) := by
  rw [esnFunctional_procESN_eq]
  exact isCausalFunctional_procFullState d N T₀ a ζ

/-- Joint continuity of `procHalfState` in the random weights `(a, ζ)` and input sequence `z`. -/
theorem continuous_procHalfState_joint (d N T₀ : ℕ) :
    Continuous (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦
      procHalfState d N T₀ p.1.1 p.1.2 p.2) := by
  have hpw : Continuous (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦
      pastWindowVec d T₀ p.2) :=
    (continuous_pastWindowVec d T₀).comp continuous_snd
  have hpi : Continuous (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦
      fun r : Fin (halfDim d N T₀) ↦ procHalfState d N T₀ p.1.1 p.1.2 p.2 r) := by
    refine continuous_pi fun r ↦ ?_
    obtain ⟨s, rfl⟩ := (halfEquiv d N T₀).surjective r
    cases s with
    | inl idx =>
      exact ((PiLp.continuous_apply 2 _ idx).comp hpw).congr fun p ↦
        (procHalfState_apply_inl d N T₀ p.1.1 p.1.2 p.2 idx).symm
    | inr q =>
      have ha : Continuous (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦ p.1.1 q) :=
        (continuous_apply q).comp (continuous_fst.comp continuous_fst)
      have hζ : Continuous (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦ p.1.2 q) :=
        (continuous_apply q).comp (continuous_snd.comp continuous_fst)
      exact ((ha.inner hpw).add hζ).congr fun p ↦
        (procHalfState_apply_inr d N T₀ p.1.1 p.1.2 p.2 q).symm
  refine ((PiLp.continuous_toLp 2 _).comp hpi).congr fun p ↦ ?_
  ext r; rfl

/-- Joint continuity of `procFullState` in the random weights `(a, ζ)` and input sequence `z`. -/
theorem continuous_procFullState_joint (d N T₀ : ℕ) :
    Continuous (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦
      procFullState d N T₀ p.1.1 p.1.2 p.2) := by
  have hhalf := continuous_procHalfState_joint d N T₀
  have hpi : Continuous (fun p : ProcSampleSpace d N T₀ × SeqSpace d ↦
      fun idx : Fin (esnDim d N T₀) ↦ procFullState d N T₀ p.1.1 p.1.2 p.2 idx) := by
    refine continuous_pi fun idx ↦ ?_
    obtain ⟨s, rfl⟩ := (doubleEquiv (halfDim d N T₀)).surjective idx
    cases s with
    | inl r =>
      exact (Real.continuous_relu.comp ((PiLp.continuous_apply 2 _ r).comp hhalf)).congr fun p ↦
        (procFullState_apply_inl d N T₀ p.1.1 p.1.2 p.2 r).symm
    | inr r =>
      exact (Real.continuous_relu.comp (((PiLp.continuous_apply 2 _ r).comp hhalf).neg)).congr
        fun p ↦ (procFullState_apply_inr d N T₀ p.1.1 p.1.2 p.2 r).symm
  refine ((PiLp.continuous_toLp 2 _).comp hpi).congr fun p ↦ ?_
  ext idx; rfl

/-- Continuity of `procFullState d N T₀ a ζ` as a map on `(ℝ^d)^ℤ`. -/
theorem continuous_procFullState (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    Continuous (procFullState d N T₀ a ζ) := by
  have hpair : Continuous (fun z : SeqSpace d ↦ ((a, ζ), z)) :=
    continuous_const.prodMk continuous_id
  exact (continuous_procFullState_joint d N T₀).comp hpair

/-- Borel measurability of `procFullState d N T₀ a ζ`. -/
theorem measurable_procFullState (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    Measurable (procFullState d N T₀ a ζ) :=
  (continuous_procFullState d N T₀ a ζ).measurable

/-- `procFullState d N T₀ a ζ` is measurable with respect to the past σ-algebra `ℱ₀`. -/
theorem measurable_past_procFullState (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) :
    Measurable[pastSigmaAlgebra d] (procFullState d N T₀ a ζ) := by
  have hhalf : Measurable[pastSigmaAlgebra d] (procHalfState d N T₀ a ζ) := by
    have hpi : Measurable[pastSigmaAlgebra d]
        (fun z : SeqSpace d ↦ fun r : Fin (halfDim d N T₀) ↦ procHalfState d N T₀ a ζ z r) := by
      refine (@measurable_pi_iff _ _ _ (pastSigmaAlgebra d) _ _).mpr fun r ↦ ?_
      obtain ⟨s, rfl⟩ := (halfEquiv d N T₀).surjective r
      cases s with
      | inl idx =>
        have hfun : (fun z : SeqSpace d ↦
            procHalfState d N T₀ a ζ z (halfEquiv d N T₀ (Sum.inl idx))) =
            (fun v : EuclideanSpace ℝ (Fin (d * (T₀ + 1))) ↦ v idx) ∘ pastWindowVec d T₀ := by
          ext z; exact procHalfState_apply_inl d N T₀ a ζ z idx
        rw [hfun]
        exact (PiLp.continuous_apply 2 _ idx).measurable.comp (measurable_past_pastWindowVec d T₀)
      | inr q =>
        have hfun : (fun z : SeqSpace d ↦
            procHalfState d N T₀ a ζ z (halfEquiv d N T₀ (Sum.inr q))) =
            (fun v : EuclideanSpace ℝ (Fin (d * (T₀ + 1))) ↦ inner ℝ (a q) v + ζ q) ∘
              pastWindowVec d T₀ := by
          ext z; exact procHalfState_apply_inr d N T₀ a ζ z q
        rw [hfun]
        exact ((continuous_const.inner continuous_id).add continuous_const).measurable.comp
          (measurable_past_pastWindowVec d T₀)
    have heq : procHalfState d N T₀ a ζ =
        WithLp.toLp 2 ∘ fun z r ↦ procHalfState d N T₀ a ζ z r := by
      ext z r; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).measurable.comp hpi
  have hpi : Measurable[pastSigmaAlgebra d]
      (fun z : SeqSpace d ↦ fun idx : Fin (esnDim d N T₀) ↦ procFullState d N T₀ a ζ z idx) := by
    refine (@measurable_pi_iff _ _ _ (pastSigmaAlgebra d) _ _).mpr fun idx ↦ ?_
    obtain ⟨s, rfl⟩ := (doubleEquiv (halfDim d N T₀)).surjective idx
    cases s with
    | inl r =>
      have hfun : (fun z : SeqSpace d ↦
            procFullState d N T₀ a ζ z (doubleEquiv (halfDim d N T₀) (Sum.inl r))) =
          (fun y : EuclideanSpace ℝ (Fin (halfDim d N T₀)) ↦ Real.relu (y r)) ∘
            procHalfState d N T₀ a ζ := by
        ext z; exact procFullState_apply_inl d N T₀ a ζ z r
      rw [hfun]
      exact (Real.continuous_relu.comp (PiLp.continuous_apply 2 _ r)).measurable.comp hhalf
    | inr r =>
      have hfun : (fun z : SeqSpace d ↦
            procFullState d N T₀ a ζ z (doubleEquiv (halfDim d N T₀) (Sum.inr r))) =
          (fun y : EuclideanSpace ℝ (Fin (halfDim d N T₀)) ↦ Real.relu (-(y r))) ∘
            procHalfState d N T₀ a ζ := by
        ext z; exact procFullState_apply_inr d N T₀ a ζ z r
      rw [hfun]
      exact (Real.continuous_relu.comp ((PiLp.continuous_apply 2 _ r).neg)).measurable.comp hhalf
  have heq : procFullState d N T₀ a ζ =
      WithLp.toLp 2 ∘ fun z idx ↦ procFullState d N T₀ a ζ z idx := by
    ext z idx; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).measurable.comp hpi

/-! ### Linear readouts for ReLU ridge superpositions and past coordinates -/

/-- Linear readout vector supported on the `N` positive ReLU neuron coordinates
`doubleEquiv (Sum.inl (halfEquiv (Sum.inr i)))` with weights `c i`. -/
def procNeuronReadout (d N T₀ : ℕ) (c : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (esnDim d N T₀)) :=
  WithLp.toLp 2 fun idx ↦
    match (doubleEquiv (halfDim d N T₀)).symm idx with
    | Sum.inl r => match (halfEquiv d N T₀).symm r with | Sum.inr i => c i | Sum.inl _ => 0
    | Sum.inr _ => 0

/-- Definitional equation for `procNeuronReadout`. -/
theorem procNeuronReadout_def (d N T₀ : ℕ) (c : Fin N → ℝ) :
    procNeuronReadout d N T₀ c =
      WithLp.toLp 2 fun idx ↦
        match (doubleEquiv (halfDim d N T₀)).symm idx with
        | Sum.inl r => match (halfEquiv d N T₀).symm r with | Sum.inr i => c i | Sum.inl _ => 0
        | Sum.inr _ => 0 := by rfl

@[simp]
lemma procNeuronReadout_apply_inl_inr (d N T₀ : ℕ) (c : Fin N → ℝ) (i : Fin N) :
    procNeuronReadout d N T₀ c
        (doubleEquiv (halfDim d N T₀) (Sum.inl (halfEquiv d N T₀ (Sum.inr i)))) = c i := by
  simp [procNeuronReadout_def]

@[simp]
lemma procNeuronReadout_apply_inl_inl (d N T₀ : ℕ) (c : Fin N → ℝ) (p : Fin (d * (T₀ + 1))) :
    procNeuronReadout d N T₀ c
        (doubleEquiv (halfDim d N T₀) (Sum.inl (halfEquiv d N T₀ (Sum.inl p)))) = 0 := by
  simp [procNeuronReadout_def]

@[simp]
lemma procNeuronReadout_apply_inr (d N T₀ : ℕ) (c : Fin N → ℝ) (r : Fin (halfDim d N T₀)) :
    procNeuronReadout d N T₀ c (doubleEquiv (halfDim d N T₀) (Sum.inr r)) = 0 := by
  simp [procNeuronReadout_def]

/-- Continuity of `procNeuronReadout d N T₀` in the coefficient vector `c : Fin N → ℝ`. -/
theorem continuous_procNeuronReadout (d N T₀ : ℕ) :
    Continuous (procNeuronReadout d N T₀) := by
  have hpi : Continuous (fun c : Fin N → ℝ ↦
      fun idx : Fin (esnDim d N T₀) ↦ procNeuronReadout d N T₀ c idx) := by
    refine continuous_pi fun idx ↦ ?_
    obtain ⟨s1, rfl⟩ := (doubleEquiv (halfDim d N T₀)).surjective idx
    cases s1 with
    | inr r =>
      exact (continuous_const (y := (0 : ℝ))).congr fun c ↦
        (procNeuronReadout_apply_inr d N T₀ c r).symm
    | inl r =>
      obtain ⟨s2, rfl⟩ := (halfEquiv d N T₀).surjective r
      cases s2 with
      | inl p =>
        exact (continuous_const (y := (0 : ℝ))).congr fun c ↦
          (procNeuronReadout_apply_inl_inl d N T₀ c p).symm
      | inr i =>
        exact (continuous_apply i).congr fun c ↦
          (procNeuronReadout_apply_inl_inr d N T₀ c i).symm
  refine ((PiLp.continuous_toLp 2 _).comp hpi).congr fun c ↦ ?_
  ext idx; rfl

/-- Squared Euclidean norm of `procNeuronReadout d N T₀ c` equals `∑ i, (c i) ^ 2`. -/
theorem norm_sq_procNeuronReadout (d N T₀ : ℕ) (c : Fin N → ℝ) :
    ‖procNeuronReadout d N T₀ c‖ ^ 2 = ∑ i : Fin N, (c i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← (doubleEquiv (halfDim d N T₀)).sum_comp, Fintype.sum_sum_type]
  simp only [procNeuronReadout_apply_inr, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
    add_zero, ← (halfEquiv d N T₀).sum_comp, Fintype.sum_sum_type,
    procNeuronReadout_apply_inl_inl, procNeuronReadout_apply_inl_inr, zero_add, Real.norm_eq_abs,
    sq_abs]

/-- The Procedure 1 ESN paired with `procNeuronReadout d N T₀ c` computes the exact shallow ReLU
ridge superposition `∑ i, c i * relu (⟨a i, pastWindow z⟩ + ζ i)`. -/
theorem esnOutputFunctional_procNeuronReadout (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ)
    (c : Fin N → ℝ) (z : SeqSpace d) :
    esnOutputFunctional (procESNParams d N T₀ a ζ) (procESN_hasCausalESP d N T₀ a ζ)
        (procNeuronReadout d N T₀ c) z =
      ∑ i : Fin N, c i * Real.relu (inner ℝ (a i) (pastWindowVec d T₀ z) + ζ i) := by
  rw [esnOutputFunctional_apply, esnFunctional_procESN_eq, PiLp.inner_apply,
    ← (doubleEquiv (halfDim d N T₀)).sum_comp, Fintype.sum_sum_type]
  simp only [procNeuronReadout_apply_inr, RCLike.inner_apply, conj_trivial, mul_zero,
    Finset.sum_const_zero, add_zero, ← (halfEquiv d N T₀).sum_comp, Fintype.sum_sum_type,
    procNeuronReadout_apply_inl_inl, procNeuronReadout_apply_inl_inr, zero_add,
    procFullState_apply_inl, procHalfState_apply_inr]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every shallow ReLU ridge combination of the `N` Procedure 1 neurons is realized by a linear
readout `W` with `‖W‖ ^ 2 = ∑ i, (c i) ^ 2`. -/
theorem exists_readout_eq_reluRidgeNet (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ) (c : Fin N → ℝ) :
    ∃ W : EuclideanSpace ℝ (Fin (esnDim d N T₀)),
      ‖W‖ ^ 2 = ∑ i : Fin N, (c i) ^ 2 ∧
      ∀ z : SeqSpace d,
        esnOutputFunctional (procESNParams d N T₀ a ζ) (procESN_hasCausalESP d N T₀ a ζ) W z =
          ∑ i : Fin N, c i * Real.relu (inner ℝ (a i) (pastWindowVec d T₀ z) + ζ i) :=
  ⟨procNeuronReadout d N T₀ c, norm_sq_procNeuronReadout d N T₀ c,
    esnOutputFunctional_procNeuronReadout d N T₀ a ζ c⟩

/-- Every coordinate `z (-t) j` within the lag window `0 ≤ t ≤ T₀` is realized exactly by a linear
readout `W` of the Procedure 1 ESN (via `relu(x) - relu(-x) = x`). -/
theorem exists_readout_coord (d N T₀ : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin (d * (T₀ + 1)))) (ζ : Fin N → ℝ)
    (t : Fin (T₀ + 1)) (j : Fin d) :
    ∃ W : EuclideanSpace ℝ (Fin (esnDim d N T₀)),
      ∀ z : SeqSpace d,
        esnOutputFunctional (procESNParams d N T₀ a ζ) (procESN_hasCausalESP d N T₀ a ζ) W z =
          z (-(t : ℤ)) j := by
  let r₀ : Fin (halfDim d N T₀) := halfEquiv d N T₀ (Sum.inl (windowEquiv d T₀ (t, j)))
  let W : EuclideanSpace ℝ (Fin (esnDim d N T₀)) :=
    EuclideanSpace.single (doubleEquiv (halfDim d N T₀) (Sum.inl r₀)) (1 : ℝ) -
      EuclideanSpace.single (doubleEquiv (halfDim d N T₀) (Sum.inr r₀)) (1 : ℝ)
  refine ⟨W, fun z ↦ ?_⟩
  rw [esnOutputFunctional_apply, esnFunctional_procESN_eq, inner_sub_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul, procFullState_apply_inl, procFullState_apply_inr,
    Real.relu_sub_relu_neg, r₀, procHalfState_apply_inl, pastWindowVec_apply_windowEquiv]

/-! ### Past-sequence projection and factorization of causal functionals -/

/-- Projection from bi-infinite sequences `(ℝ^d)^ℤ` to past-indexed sequences `ℕ → ℝ^d` via
`n ↦ z (-n)`. -/
def pastSeqMap (d : ℕ) (z : SeqSpace d) : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ z (-(n : ℤ))

/-- Definitional equation for `pastSeqMap`. -/
theorem pastSeqMap_def (d : ℕ) : pastSeqMap d = fun z n ↦ z (-(n : ℤ)) := by rfl

@[simp]
lemma pastSeqMap_apply (d : ℕ) (z : SeqSpace d) (n : ℕ) :
    pastSeqMap d z n = z (-(n : ℤ)) := by rfl

/-- Right inverse embedding `ℕ → ℝ^d` into `(ℝ^d)^ℤ` by zero-padding strictly positive times. -/
def embedPast (d : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin d)) : SeqSpace d :=
  fun k ↦ if k ≤ 0 then u (-k).toNat else 0

/-- Definitional equation for `embedPast`. -/
theorem embedPast_def (d : ℕ) :
    embedPast d = fun u k ↦ if k ≤ 0 then u (-k).toNat else 0 := by rfl

@[simp]
lemma embedPast_apply (d : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℤ) :
    embedPast d u k = if k ≤ 0 then u (-k).toNat else 0 := by rfl

/-- `pastSeqMap d` is continuous. -/
theorem continuous_pastSeqMap (d : ℕ) : Continuous (pastSeqMap d) :=
  continuous_pi fun n ↦ continuous_apply (-(n : ℤ))

/-- `pastSeqMap d` is measurable. -/
theorem measurable_pastSeqMap (d : ℕ) : Measurable (pastSeqMap d) :=
  (continuous_pastSeqMap d).measurable

/-- `pastSeqMap d` is measurable with respect to `pastSigmaAlgebra d`. -/
theorem measurable_past_pastSeqMap (d : ℕ) :
    Measurable[pastSigmaAlgebra d] (pastSeqMap d) :=
  (@measurable_pi_iff _ _ _ (pastSigmaAlgebra d) _ _).mpr fun n ↦
    measurable_past_eval d (by omega : -(n : ℤ) ≤ 0)

/-- `embedPast d` is continuous. -/
theorem continuous_embedPast (d : ℕ) : Continuous (embedPast d) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k ≤ 0
  · exact (continuous_apply (-k).toNat).congr fun u ↦ by simp [hk]
  · exact (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))).congr fun u ↦ by simp [hk]

/-- `embedPast d` is measurable. -/
theorem measurable_embedPast (d : ℕ) : Measurable (embedPast d) :=
  (continuous_embedPast d).measurable

/-- Every causal functional factors through `pastSeqMap d` via `embedPast d`. -/
theorem isCausalFunctional_comp_embedPast_pastSeqMap {d : ℕ} {E : Type*}
    {R : SeqSpace d → E} (hR : IsCausalFunctional R) (z : SeqSpace d) :
    R (embedPast d (pastSeqMap d z)) = R z := by
  apply isCausalFunctional_iff.mp hR
  intro k hk
  simp only [embedPast_apply, hk, ↓reduceIte, pastSeqMap_apply]
  congr 1; omega

/-- Every Borel-measurable causal functional is measurable with respect to `pastSigmaAlgebra d`. -/
theorem measurable_past_of_isCausalFunctional {d : ℕ} {E : Type*} [MeasurableSpace E]
    {R : SeqSpace d → E} (hR_causal : IsCausalFunctional R) (hR_meas : Measurable R) :
    Measurable[pastSigmaAlgebra d] R := by
  have hcomp : R = (R ∘ embedPast d) ∘ pastSeqMap d := by
    ext z; exact (isCausalFunctional_comp_embedPast_pastSeqMap hR_causal z).symm
  rw [hcomp]
  exact (hR_meas.comp (measurable_embedPast d)).comp (measurable_past_pastSeqMap d)


end

end Papers.arxiv_2102_06258
